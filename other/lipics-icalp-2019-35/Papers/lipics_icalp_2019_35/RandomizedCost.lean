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
public import Papers.lipics_icalp_2019_35.RandomizedSim

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Computability.CommunicationComplexity.DensityRestoringPartition
import Papers.lipics_icalp_2019_35.CouplingAux
import Papers.lipics_icalp_2019_35.DensityMachinery
import Papers.lipics_icalp_2019_35.DeterministicLifting
import Papers.lipics_icalp_2019_35.FourierBadness

/-!
# Expected Query Complexity of the Randomized Simulation

This module formalizes Section 4.3 of Chattopadhyay, Filmus, Koroth, Meir, and Pitassi,
*Query-To-Communication Lifting for BPP Using Inner Product* (ICALP 2019), bounding the expected
query complexity of `restoreLoop`, `simStep`, and `simTree` via the deficiency potential function:

1. `stateDeficiency`, `deficiency_symm`, `stateDeficiency_nonneg`, `stateDeficiency_initState`,
   `minEntropy_projPMF_sdiff_ge_of_fixed`, and `minEntropy_projPMF_sdiff_ge`.
2. `expectedPotential_restoreLoop_le`: one call to `restoreLoop` increases the expected potential
   `0.05 * b * cost + Δ` by at most `3`.
3. `expectedPotential_simStep_le`: one simulated communication bit (`simStep`) increases the
   expected potential by at most `4`.
4. `expectedPotential_simTree_le` and `expectedCostPMF_simTree_le`: the full simulation `simTree`
   on `P` from `initState n b` makes at most `80 * P.depth / b` expected queries on every input `z`.
-/

public section

namespace Papers.lipics_icalp_2019_35

open Cslib Cslib.BitString Cslib.Probability
open scoped BigOperators Cslib.Probability.PMF ENNReal Finset

/-! ### 1. Potential function and min-entropy restriction bounds -/

/-- Deficiency potential of an optional simulation state (zero on aborted `none` branches). -/
@[expose] noncomputable def stateDeficiency {n b : ℕ} (opt : Option (SimState n b)) : ℝ :=
  match opt with
  | none => 0
  | some st =>
      deficiency st.ρ (PMF.uniformOfFinset st.𝒳 st.h𝒳) (PMF.uniformOfFinset st.𝒴 st.h𝒴)

@[simp] theorem stateDeficiency_none {n b : ℕ} :
    stateDeficiency (none : Option (SimState n b)) = 0 := rfl

private theorem deficiency_eq {n b : ℕ} (ρ : Restriction n)
    (X Y : PMF (Fin n → BitString b)) :
    deficiency ρ X Y =
      2 * (b : ℝ) * ((freeCoords ρ).card : ℝ) -
        PMF.minEntropy (projPMF X (freeCoords ρ)) -
        PMF.minEntropy (projPMF Y (freeCoords ρ)) :=
  rfl

private theorem expectedCostPMF_eq {ι γ : Type*} (μ : PMF (DecisionTree ι γ)) (z : ι → Bool) :
    expectedCostPMF μ z = ∑' u, (μ u).toReal * (u.cost z : ℝ) :=
  rfl

private theorem tailProb_eq {n b : ℕ} {F : Finset (Fin n)}
    (pieces : List (ProjDensityPiece n b F)) (𝒳' : Finset (Fin n → BitString b))
    (i : Fin pieces.length) :
    tailProb pieces 𝒳' i =
      (∑ j : Fin pieces.length with i ≤ j, ((pieces[j]).part.card : ℝ)) / (𝒳'.card : ℝ) :=
  rfl

/-- Deficiency is symmetric in the two distributions. -/
theorem deficiency_symm {n b : ℕ} (ρ : Restriction n) (X Y : PMF (Fin n → BitString b)) :
    deficiency ρ X Y = deficiency ρ Y X := by
  rw [deficiency_eq, deficiency_eq]; ring

private theorem stateDeficiency_mkSimState {n b : ℕ} (swapped : Bool) (ρ : Restriction n)
    (𝒳 𝒴 : Finset (Fin n → BitString b)) (h𝒳 : 𝒳.Nonempty) (h𝒴 : 𝒴.Nonempty)
    (hX : IsDeltaDenseOn b 0.9 (freeCoords ρ) (PMF.uniformOfFinset 𝒳 h𝒳))
    (hY : IsDeltaDenseOn b 0.9 (freeCoords ρ) (PMF.uniformOfFinset 𝒴 h𝒴))
    (hfix : ∀ x ∈ 𝒳, ∀ y ∈ 𝒴, ∀ i ∈ fixCoords ρ, ∀ v : Bool,
      ρ i = some v → innerProdGadget b (x i) (y i) = v) :
    stateDeficiency (some (mkSimState swapped ρ 𝒳 𝒴 h𝒳 h𝒴 hX hY hfix)) =
      deficiency ρ (PMF.uniformOfFinset 𝒳 h𝒳) (PMF.uniformOfFinset 𝒴 h𝒴) := by
  cases swapped
  · rfl
  · exact deficiency_symm ρ _ _

/-- The state deficiency potential is always nonnegative. -/
theorem stateDeficiency_nonneg {n b : ℕ} (opt : Option (SimState n b)) :
    0 ≤ stateDeficiency opt := by
  cases opt with
  | none => exact le_rfl
  | some st => exact deficiency_nonneg st.ρ _ _

/-- The initial simulation state has zero deficiency. -/
theorem stateDeficiency_initState (n b : ℕ) :
    stateDeficiency (some (initState n b)) = 0 := by
  have hfree : freeCoords (PartialAssignment.empty : Restriction n) = Finset.univ :=
    PartialAssignment.free_empty
  have hU :
      PMF.uniformOfFinset (Finset.univ : Finset (Fin n → BitString b)) Finset.univ_nonempty =
        PMF.uniformOfFintype (Fin n → BitString b) := rfl
  have hcard : Fintype.card (↥(Finset.univ : Finset (Fin n)) → BitString b) = 2 ^ (b * n) := by
    simp [BitString, Fintype.card_fin, Fintype.card_bool, ← pow_mul]
  have hH_ge : (b : ℝ) * (n : ℝ) ≤
      PMF.minEntropy (projPMF (PMF.uniformOfFinset (Finset.univ : Finset (Fin n → BitString b))
        Finset.univ_nonempty) Finset.univ) := by
    rw [Cslib.Probability.PMF.le_minEntropy_iff]
    intro α
    have hproj : projPMF (PMF.uniformOfFintype (Fin n → BitString b)) Finset.univ =
        PMF.uniformOfFintype (↥(Finset.univ : Finset (Fin n)) → BitString b) :=
      Cslib.Probability.PMF.uniformOfFintype_pi_map_restrict Finset.univ
    rw [hU, hproj, Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, hcard, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
      ← Real.rpow_neg (by norm_num)]
    push_cast; exact le_rfl
  have hH_le :
      PMF.minEntropy (projPMF (PMF.uniformOfFinset (Finset.univ : Finset (Fin n → BitString b))
        Finset.univ_nonempty) Finset.univ) ≤ (b : ℝ) * (n : ℝ) := by
    have hle := Cslib.Probability.PMF.minEntropy_le_logb_card
      (projPMF (PMF.uniformOfFinset (Finset.univ : Finset (Fin n → BitString b))
        Finset.univ_nonempty) Finset.univ)
    rw [hcard, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow] at hle
    simpa [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), Nat.cast_mul] using hle
  have hH_eq :
      PMF.minEntropy (projPMF (PMF.uniformOfFinset (Finset.univ : Finset (Fin n → BitString b))
        Finset.univ_nonempty) Finset.univ) = (b : ℝ) * (n : ℝ) :=
    le_antisymm hH_le hH_ge
  change deficiency PartialAssignment.empty
    (PMF.uniformOfFinset Finset.univ Finset.univ_nonempty)
    (PMF.uniformOfFinset Finset.univ Finset.univ_nonempty) = 0
  rw [deficiency_eq, hfree, Finset.card_univ, Fintype.card_fin, hH_eq]
  ring

/-- Dropping coordinates `I` on which a flat set `𝒳` is constant does not decrease the
projected min-entropy `H_∞(X_F)`. -/
theorem minEntropy_projPMF_sdiff_ge_of_fixed {n b : ℕ} {F I : Finset (Fin n)}
    {𝒳 : Finset (Fin n → BitString b)} (h𝒳 : 𝒳.Nonempty) {α : Fin n → BitString b}
    (hα : ∀ x ∈ 𝒳, ∀ j ∈ I, x j = α j) :
    PMF.minEntropy (projPMF (PMF.uniformOfFinset 𝒳 h𝒳) F) ≤
      PMF.minEntropy (projPMF (PMF.uniformOfFinset 𝒳 h𝒳) (F \ I)) := by
  classical
  rw [Cslib.Probability.PMF.le_minEntropy_iff]
  intro β
  let β' : F → BitString b := fun j =>
    if h : j.1 ∈ I then α j.1 else β ⟨j.1, Finset.mem_sdiff.mpr ⟨j.2, h⟩⟩
  have hsub :
      (𝒳.filter fun x => (F \ I).restrict x = β) ⊆ 𝒳.filter fun x => F.restrict x = β' := by
    intro x hx
    obtain ⟨hx𝒳, hxβ⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨hx𝒳, ?_⟩
    funext j
    simp only [Finset.restrict, β']
    by_cases hj : j.1 ∈ I
    · simp only [hj, ↓reduceDIte]; exact hα x hx𝒳 j.1 hj
    · simp only [hj, ↓reduceDIte]
      exact congrFun hxβ ⟨j.1, Finset.mem_sdiff.mpr ⟨j.2, hj⟩⟩
  rw [projPMF_uniformOfFinset_toReal]
  calc (#(𝒳.filter fun x => (F \ I).restrict x = β) : ℝ) / (𝒳.card : ℝ)
      ≤ (#(𝒳.filter fun x => F.restrict x = β') : ℝ) / (𝒳.card : ℝ) := by
        gcongr
    _ = (projPMF (PMF.uniformOfFinset 𝒳 h𝒳) F β').toReal :=
        (projPMF_uniformOfFinset_toReal 𝒳 h𝒳 F β').symm
    _ ≤ (2 : ℝ) ^ (-PMF.minEntropy (projPMF (PMF.uniformOfFinset 𝒳 h𝒳) F)) :=
        Cslib.Probability.PMF.toReal_apply_le_rpow_neg_minEntropy _ β'

/-- Dropping `|I|` coordinates (`I ⊆ F`) decreases the projected min-entropy by at most
`b * |I|`. -/
theorem minEntropy_projPMF_sdiff_ge {n b : ℕ} {F I : Finset (Fin n)} (hI : I ⊆ F)
    (Y : PMF (Fin n → BitString b)) :
    PMF.minEntropy (projPMF Y F) - (b : ℝ) * (I.card : ℝ) ≤
      PMF.minEntropy (projPMF Y (F \ I)) := by
  classical
  rw [Cslib.Probability.PMF.le_minEntropy_iff]
  intro β
  let combine : (I → BitString b) → (F → BitString b) := fun γ j =>
    if h : j.1 ∈ I then γ ⟨j.1, h⟩ else β ⟨j.1, Finset.mem_sdiff.mpr ⟨j.2, h⟩⟩
  have hdecomp :
      (projPMF Y (F \ I) β).toReal =
        ∑ γ : I → BitString b, (projPMF Y F (combine γ)).toReal := by
    rw [projPMF_apply_toReal, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    have hterm (γ : I → BitString b) :
        (projPMF Y F (combine γ)).toReal =
          ∑ y : Fin n → BitString b, if F.restrict y = combine γ then (Y y).toReal else 0 := by
      rw [projPMF_apply_toReal, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
      refine Finset.sum_congr rfl fun y _ => by simp
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : (F \ I).restrict y = β
    · have hiff (γ : I → BitString b) : F.restrict y = combine γ ↔ I.restrict y = γ := by
        constructor
        · intro h; funext j
          have hj := congrFun h ⟨j.1, hI j.2⟩
          simpa [Finset.restrict, combine, j.2] using hj
        · intro h; funext j
          simp only [Finset.restrict, combine]
          by_cases hj : j.1 ∈ I
          · simp only [hj, ↓reduceDIte]; exact congrFun h ⟨j.1, hj⟩
          · simp only [hj, ↓reduceDIte]
            exact congrFun hy ⟨j.1, Finset.mem_sdiff.mpr ⟨j.2, hj⟩⟩
      simp only [Set.mem_ofPred_eq, hy, ↓reduceIte]
      simp_rw [hiff]
      simp
    · have hnone (γ : I → BitString b) : F.restrict y ≠ combine γ := by
        intro h; apply hy; funext j
        have hjF : j.1 ∈ F := (Finset.mem_sdiff.mp j.2).1
        have hjI : j.1 ∉ I := (Finset.mem_sdiff.mp j.2).2
        have hval := congrFun h ⟨j.1, hjF⟩
        simpa [Finset.restrict, combine, hjI] using hval
      simp [hy, hnone]
  rw [hdecomp]
  have hcard : (Fintype.card (I → BitString b) : ℝ) = (2 : ℝ) ^ ((b : ℝ) * (I.card : ℝ)) := by
    have hnat : Fintype.card (I → BitString b) = 2 ^ (b * I.card) := by
      simp [BitString, Fintype.card_fin, Fintype.card_bool, ← pow_mul]
    rw [hnat, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]; push_cast; rfl
  calc ∑ γ : I → BitString b, (projPMF Y F (combine γ)).toReal
      ≤ ∑ _γ : I → BitString b, (2 : ℝ) ^ (-PMF.minEntropy (projPMF Y F)) :=
        Finset.sum_le_sum fun γ _ =>
          Cslib.Probability.PMF.toReal_apply_le_rpow_neg_minEntropy _ (combine γ)
    _ = (Fintype.card (I → BitString b) : ℝ) * (2 : ℝ) ^ (-PMF.minEntropy (projPMF Y F)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = (2 : ℝ) ^ (-(PMF.minEntropy (projPMF Y F) - (b : ℝ) * (I.card : ℝ))) := by
        rw [hcard, ← Real.rpow_add (by norm_num)]; congr 1; ring

private theorem minEntropy_projPMF_subset_ge {n b : ℕ} (F : Finset (Fin n))
    {S S' : Finset (Fin n → BitString b)} (hS : S.Nonempty) (hS' : S'.Nonempty)
    (hsub : S' ⊆ S) {p : ℝ} (hp : 0 < p) (hmass : p ≤ (S'.card : ℝ) / (S.card : ℝ)) :
    PMF.minEntropy (projPMF (PMF.uniformOfFinset S hS) F) - Real.logb 2 (1 / p) ≤
      PMF.minEntropy (projPMF (PMF.uniformOfFinset S' hS') F) := by
  classical
  have hS_pos : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hS
  have hpS : p * (S.card : ℝ) ≤ S'.card := (le_div_iff₀ hS_pos).mp hmass
  rw [Cslib.Probability.PMF.le_minEntropy_iff]
  intro β
  rw [projPMF_uniformOfFinset_toReal]
  have hfib : (#(S'.filter fun x => F.restrict x = β) : ℝ) ≤
      #(S.filter fun x => F.restrict x = β) := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hsub)
  have hbound : (#(S.filter fun x => F.restrict x = β) : ℝ) / (S.card : ℝ) ≤
      (2 : ℝ) ^ (-PMF.minEntropy (projPMF (PMF.uniformOfFinset S hS) F)) := by
    rw [← projPMF_uniformOfFinset_toReal]
    exact Cslib.Probability.PMF.toReal_apply_le_rpow_neg_minEntropy _ β
  have hrpow :
      (2 : ℝ) ^ (-(PMF.minEntropy (projPMF (PMF.uniformOfFinset S hS) F) - Real.logb 2 (1 / p))) =
        (2 : ℝ) ^ (-PMF.minEntropy (projPMF (PMF.uniformOfFinset S hS) F)) / p := by
    rw [show -(PMF.minEntropy (projPMF (PMF.uniformOfFinset S hS) F) - Real.logb 2 (1 / p)) =
        -PMF.minEntropy (projPMF (PMF.uniformOfFinset S hS) F) + Real.logb 2 (1 / p) by ring,
      Real.rpow_add two_pos,
      Real.rpow_logb two_pos (by norm_num) (one_div_pos.mpr hp), mul_one_div]
  calc (#(S'.filter fun x => F.restrict x = β) : ℝ) / (S'.card : ℝ)
      ≤ (#(S.filter fun x => F.restrict x = β) : ℝ) / (p * (S.card : ℝ)) :=
        div_le_div₀ (by positivity) hfib (mul_pos hp hS_pos) hpS
    _ = ((#(S.filter fun x => F.restrict x = β) : ℝ) / (S.card : ℝ)) / p := by field_simp
    _ ≤ (2 : ℝ) ^ (-PMF.minEntropy (projPMF (PMF.uniformOfFinset S hS) F)) / p :=
        div_le_div_of_nonneg_right hbound hp.le
    _ = (2 : ℝ) ^ (-(PMF.minEntropy (projPMF (PMF.uniformOfFinset S hS) F) -
          Real.logb 2 (1 / p))) := hrpow.symm

/-! ### 2. `bindTreePMF` potential helper and `restoreLoop` potential bound -/

private theorem tsum_pure_toReal_mul {α : Type*} (a : α) (f : α → ℝ) :
    ∑' x, (PMF.pure a x).toReal * f x = f a := by
  rw [tsum_eq_single a]
  · simp
  · intro x hx; simp [PMF.pure_apply, hx]

private theorem tsum_bindTreePMF_potential {ι α β : Type*} (t : DecisionTree ι (Option α))
    (k : α → PMF (DecisionTree ι (Option β))) (hk : ∀ a, (k a).support.Finite)
    (z : ι → Bool) (c : ℝ) (f : Option β → ℝ) (hf0 : f none = 0) :
    ∑' u, (bindTreePMF t k u).toReal * (c * (u.cost z : ℝ) + f (u.eval z)) =
      c * (t.cost z : ℝ) +
        match t.eval z with
        | none => 0
        | some a => ∑' u, (k a u).toReal * (c * (u.cost z : ℝ) + f (u.eval z)) := by
  classical
  set μ := bindTreePMF t k
  have hfin : μ.support.Finite := bindTreePMF_support_finite t k hk
  have hsplit :
      ∑' u, (μ u).toReal * (c * (u.cost z : ℝ) + f (u.eval z)) =
        c * expectedCostPMF μ z + ∑' u, (μ u).toReal * f (u.eval z) := by
    rw [tsum_toReal_mul_of_finite μ hfin,
      tsum_toReal_mul_of_finite μ hfin (fun u => f (u.eval z))]
    have hcost : c * expectedCostPMF μ z =
        ∑ u ∈ hfin.toFinset, (μ u).toReal * (c * (u.cost z : ℝ)) := by
      rw [expectedCostPMF_eq, tsum_toReal_mul_of_finite μ hfin (fun u => (u.cost z : ℝ)),
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ => by ring
    rw [hcost, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ => by ring
  rw [hsplit, expectedCostPMF_bindTreePMF t k hk z]
  have heval :
      ∑' u, (μ u).toReal * f (u.eval z) =
        match t.eval z with
        | none => 0
        | some a => ∑' u, (k a u).toReal * f (u.eval z) := by
    rw [← tsum_map_toReal_mul μ hfin (·.eval z) f, bindTreePMF_map_eval t k z]
    cases t.eval z with
    | none => rw [tsum_pure_toReal_mul, hf0]
    | some a => exact tsum_map_toReal_mul (k a) (hk a) (·.eval z) f
  rw [heval]
  cases ht : t.eval z with
  | none => ring
  | some a =>
    have hcomb :
        c * expectedCostPMF (k a) z + ∑' u, (k a u).toReal * f (u.eval z) =
          ∑' u, (k a u).toReal * (c * (u.cost z : ℝ) + f (u.eval z)) := by
      rw [expectedCostPMF_eq, tsum_toReal_mul_of_finite (k a) (hk a) (fun u => (u.cost z : ℝ)),
        tsum_toReal_mul_of_finite (k a) (hk a) (fun u => f (u.eval z)),
        tsum_toReal_mul_of_finite (k a) (hk a) (fun u => c * (u.cost z : ℝ) + f (u.eval z)),
        Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ => by ring
    rw [mul_add, add_assoc, hcomb]

private theorem inv_log_two_le_two : (Real.log 2)⁻¹ ≤ 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  rw [one_div, Real.log_inv] at h
  have hpos : (0 : ℝ) < Real.log 2 := by linarith
  rw [inv_le_iff_one_le_mul₀ hpos]; linarith

private theorem hb_ge_40000 {n b : ℕ} (hn : 2 ≤ n)
    (hb : (40000 : ℝ) * Real.logb 2 n ≤ (b : ℝ)) : (40000 : ℝ) ≤ (b : ℝ) := by
  have hlog : (1 : ℝ) ≤ Real.logb 2 n := by
    rw [← Real.logb_self_eq_one (b := (2 : ℝ)) (by norm_num)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)
  linarith

private theorem piece_branch_nonempty_bound {n b : ℕ} (hn : 2 ≤ n)
    (hb : (40000 : ℝ) * Real.logb 2 n ≤ (b : ℝ)) (ρ : Restriction n)
    {𝒳' 𝒴 : Finset (Fin n → BitString b)} (h𝒳' : 𝒳'.Nonempty) (h𝒴 : 𝒴.Nonempty)
    (hnotbad : ∀ x ∈ 𝒳', ¬ IsEtaBadOn (0.9 / 2.01) (freeCoords ρ) (PMF.uniformOfFinset 𝒴 h𝒴) x)
    {pieces : List (ProjDensityPiece n b (freeCoords ρ))}
    (hpieces : IsProjDensityPartition (freeCoords ρ) 𝒳' pieces)
    (i : Fin pieces.length) (hI_ne : (pieces[i]).coords.Nonempty)
    (z_I : (pieces[i]).coords → Bool)
    {𝒴' : Finset (Fin n → BitString b)} (h𝒴' : 𝒴'.Nonempty)
    (h𝒴'_eq : 𝒴' = 𝒴.filter (fun y =>
      ∀ j : (pieces[i]).coords, innerProdGadget b ((pieces[i]).assign j.1) (y j.1) = z_I j)) :
    let ρ' := ρ.assign (pieces[i]).coords
      (fun j => if h : j ∈ (pieces[i]).coords then z_I ⟨j, h⟩ else false)
    (0.05 : ℝ) * (b : ℝ) * ((pieces[i]).coords.card : ℝ) +
        deficiency ρ' (PMF.uniformOfFinset 𝒴' h𝒴')
          (PMF.uniformOfFinset (pieces[i]).part (hpieces.part_nonempty i)) + 3 ≤
      deficiency ρ (PMF.uniformOfFinset 𝒳' h𝒳') (PMF.uniformOfFinset 𝒴 h𝒴) +
        Real.logb 2 (1 / tailProb pieces 𝒳' i) := by
  classical
  intro ρ'
  let I := (pieces[i]).coords
  have hI_sub : I ⊆ freeCoords ρ := hpieces.coords_subset i
  have hfree : freeCoords ρ' = freeCoords ρ \ I := PartialAssignment.free_assign ρ I _
  have hcard_sdiff : ((freeCoords ρ \ I).card : ℝ) = ((freeCoords ρ).card : ℝ) - (I.card : ℝ) := by
    have hnat : (freeCoords ρ \ I).card + I.card = (freeCoords ρ).card :=
      Finset.card_sdiff_add_card_eq_card hI_sub
    have hreal : ((freeCoords ρ \ I).card : ℝ) + (I.card : ℝ) = ((freeCoords ρ).card : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hX_ent :
      PMF.minEntropy (projPMF (PMF.uniformOfFinset 𝒳' h𝒳') (freeCoords ρ)) -
          0.9 * (b : ℝ) * (I.card : ℝ) - Real.logb 2 (1 / tailProb pieces 𝒳' i) ≤
        PMF.minEntropy (projPMF (PMF.uniformOfFinset (pieces[i]).part
          (hpieces.part_nonempty i)) (freeCoords ρ \ I)) :=
    (hpieces.proj_minEntropy_ge h𝒳' i).trans
      (minEntropy_projPMF_sdiff_ge_of_fixed (hpieces.part_nonempty i)
        (hpieces.fixed_on_coords i))
  have hY_ent :
      PMF.minEntropy (projPMF (PMF.uniformOfFinset 𝒴 h𝒴) (freeCoords ρ)) -
          (b : ℝ) * (I.card : ℝ) - ((I.card : ℝ) + 1) ≤
        PMF.minEntropy (projPMF (PMF.uniformOfFinset 𝒴' h𝒴') (freeCoords ρ \ I)) := by
    obtain ⟨x₀, hx₀⟩ := hpieces.part_nonempty i
    have hnb := hnotbad x₀ (hpieces.part_subset i hx₀)
    rw [isEtaBadOn_iff] at hnb; push Not at hnb
    have hprob := (hnb I hI_sub z_I).1
    have hEv : gadgetEvent I x₀ z_I =
        {y | ∀ j : I, innerProdGadget b ((pieces[i]).assign j.1) (y j.1) = z_I j} := by
      ext y; change (∀ j : I, _) ↔ (∀ j : I, _)
      refine forall_congr' fun j => ?_
      rw [hpieces.fixed_on_coords i x₀ hx₀ j.1 j.2]
    rw [hEv, Cslib.Probability.PMF.toOuterMeasure_uniformOfFinset_toReal] at hprob
    have hmass : (2 : ℝ) ^ (-((I.card : ℝ) + 1)) ≤ (𝒴'.card : ℝ) / (𝒴.card : ℝ) := by
      rw [h𝒴'_eq]; exact hprob
    have hY_F := minEntropy_projPMF_subset_ge (freeCoords ρ) h𝒴 h𝒴'
      (h𝒴'_eq ▸ Finset.filter_subset _ _) (by positivity) hmass
    have hlog : Real.logb 2 (1 / (2 : ℝ) ^ (-((I.card : ℝ) + 1))) = (I.card : ℝ) + 1 := by
      rw [one_div, ← Real.rpow_neg (by norm_num), neg_neg,
        Real.logb_rpow (by norm_num) (by norm_num)]
    rw [hlog] at hY_F
    have hY_sdiff := minEntropy_projPMF_sdiff_ge hI_sub (PMF.uniformOfFinset 𝒴' h𝒴')
    linarith
  have hb_ge := hb_ge_40000 hn hb
  have hI_ge : (1 : ℝ) ≤ (I.card : ℝ) := by exact_mod_cast hI_ne.card_pos
  rw [deficiency_symm ρ', deficiency_eq, deficiency_eq, hfree, hcard_sdiff]
  nlinarith

private theorem deficiency_step1_le {n b : ℕ} (ρ : Restriction n)
    {𝒳 𝒳' 𝒴 : Finset (Fin n → BitString b)} (h𝒳 : 𝒳.Nonempty) (h𝒳' : 𝒳'.Nonempty)
    (h𝒴 : 𝒴.Nonempty) (hsub : 𝒳' ⊆ 𝒳) (hhalf : (𝒳.card : ℝ) / 2 ≤ 𝒳'.card) :
    deficiency ρ (PMF.uniformOfFinset 𝒳' h𝒳') (PMF.uniformOfFinset 𝒴 h𝒴) ≤
      deficiency ρ (PMF.uniformOfFinset 𝒳 h𝒳) (PMF.uniformOfFinset 𝒴 h𝒴) + 1 := by
  have h𝒳_pos : (0 : ℝ) < 𝒳.card := by exact_mod_cast Finset.card_pos.mpr h𝒳
  have hmass : (1 / 2 : ℝ) ≤ (𝒳'.card : ℝ) / (𝒳.card : ℝ) := by
    rw [le_div_iff₀ h𝒳_pos]; linarith
  have hX'_ent := minEntropy_projPMF_subset_ge (freeCoords ρ) h𝒳 h𝒳' hsub
    (by norm_num : (0 : ℝ) < 1 / 2) hmass
  have hlog2 : Real.logb 2 (1 / (1 / 2 : ℝ)) = 1 := by
    norm_num [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  rw [hlog2] at hX'_ent
  rw [deficiency_eq, deficiency_eq]; linarith

/-- Potential bound for `restoreLoop`: the expected weighted query cost plus resulting deficiency
is at most the initial deficiency plus `3`. -/
theorem expectedPotential_restoreLoop_le {n b : ℕ} (hn : 2 ≤ n)
    (hb : (40000 : ℝ) * Real.logb 2 n ≤ (b : ℝ)) (τ_tail : ℝ)
    (swapped : Bool) (ρ : Restriction n)
    (𝒳 𝒴 : Finset (Fin n → BitString b))
    (h𝒳 : 𝒳.Nonempty) (h𝒴 : 𝒴.Nonempty)
    (hX : IsDeltaDenseOn b 0.44 (freeCoords ρ) (PMF.uniformOfFinset 𝒳 h𝒳))
    (hY : IsDeltaDenseOn b 0.9 (freeCoords ρ) (PMF.uniformOfFinset 𝒴 h𝒴))
    (hfix : ∀ x ∈ 𝒳, ∀ y ∈ 𝒴, ∀ i ∈ fixCoords ρ, ∀ v : Bool,
      ρ i = some v → innerProdGadget b (x i) (y i) = v)
    (z : Fin n → Bool) :
    ∑' t, (restoreLoop hn hb τ_tail swapped ρ 𝒳 𝒴 h𝒳 h𝒴 hX hY hfix t).toReal *
        ((0.05 : ℝ) * (b : ℝ) * (t.cost z : ℝ) + stateDeficiency (t.eval z)) ≤
      deficiency ρ (PMF.uniformOfFinset 𝒳 h𝒳) (PMF.uniformOfFinset 𝒴 h𝒴) + 3 := by
  classical
  fun_induction restoreLoop hn hb τ_tail swapped ρ 𝒳 𝒴 h𝒳 h𝒴 hX hY hfix with
  | case1 swapped ρ 𝒳 𝒴 h𝒳 h𝒴 _hX hY _hfix _badPred 𝒳' hstep1 h𝒳' h𝒳'_sub hfix' hdenseX =>
    have hΔ := deficiency_step1_le ρ h𝒳 h𝒳' h𝒴 h𝒳'_sub hstep1.choose_spec.1
    rw [tsum_pure_toReal_mul, DecisionTree.cost_leaf, DecisionTree.eval_leaf,
      stateDeficiency_mkSimState]
    simp only [Nat.cast_zero, mul_zero, zero_add]
    linarith
  | case2 swapped ρ 𝒳 𝒴 h𝒳 h𝒴 _hX hY hfix badPred 𝒳' hstep1 h𝒳' h𝒳'_sub _hfix' _hdenseX
      pieces hpieces hlen piecePMF ih =>
    have hΔ_step1 := deficiency_step1_le ρ h𝒳 h𝒳' h𝒴 h𝒳'_sub hstep1.choose_spec.1
    have hpiece_fin : piecePMF.support.Finite := Set.finite_univ.subset (Set.subset_univ _)
    let p : Fin pieces.length → ℝ := fun i => ((pieces[i]).part.card : ℝ) / (𝒳'.card : ℝ)
    have h𝒳'_pos : (0 : ℝ) < 𝒳'.card := by exact_mod_cast Finset.card_pos.mpr h𝒳'
    have hpmf_eq (i : Fin pieces.length) : (piecePMF i).toReal = p i := by
      rw [← _root_.PMF.toOuterMeasure_apply_singleton, _root_.PMF.toOuterMeasure_map_apply,
        Cslib.Probability.PMF.toOuterMeasure_uniformOfFinset_toReal]
      have hfilt :
          𝒳'.filter (fun x => x ∈ pieceOf pieces hlen ⁻¹' {i}) = (pieces[i]).part := by
        ext x; simp only [Finset.mem_filter, Set.mem_preimage, Set.mem_singleton_iff]
        exact ⟨fun ⟨hx, hEq⟩ => (pieceOf_eq_iff hpieces hlen hx i).mp hEq,
          fun hx => ⟨hpieces.part_subset i hx,
            (pieceOf_eq_iff hpieces hlen (hpieces.part_subset i hx) i).mpr hx⟩⟩
      simp only [p, hfilt]
    have hp_pos (i : Fin pieces.length) : 0 < p i :=
      div_pos (by exact_mod_cast Finset.card_pos.mpr (hpieces.part_nonempty i)) h𝒳'_pos
    have hp_sum : ∑ i : Fin pieces.length, p i = 1 := by
      have h := Cslib.Probability.PMF.sum_toReal piecePMF
      simpa [hpmf_eq] using h
    have htail_eq (i : Fin pieces.length) :
        tailProb pieces 𝒳' i = ∑ j : Fin pieces.length with i ≤ j, p j := by
      rw [tailProb_eq, Finset.sum_div]
    have htail_pos (i : Fin pieces.length) : 0 < tailProb pieces 𝒳' i := by
      rw [htail_eq]
      exact lt_of_lt_of_le (hp_pos i) (Finset.single_le_sum (fun j _ => (hp_pos j).le)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩))
    have htail_le_one (i : Fin pieces.length) : tailProb pieces 𝒳' i ≤ 1 := by
      rw [htail_eq, ← hp_sum]
      exact Finset.sum_le_univ_sum_of_nonneg fun j => (hp_pos j).le
    have htail_bound :
        ∑ i : Fin pieces.length, p i * Real.logb 2 (1 / tailProb pieces 𝒳' i) ≤ 2 := by
      simp_rw [htail_eq]
      exact (PaperLib.CommunicationComplexity.sum_mul_logb_inv_tail_le p
        (fun i => (hp_pos i).le) hp_sum).trans inv_log_two_le_two
    have hrhs :
        ∑ i : Fin pieces.length, p i *
            (deficiency ρ (PMF.uniformOfFinset 𝒳' h𝒳') (PMF.uniformOfFinset 𝒴 h𝒴) +
              Real.logb 2 (1 / tailProb pieces 𝒳' i)) ≤
          deficiency ρ (PMF.uniformOfFinset 𝒳 h𝒳) (PMF.uniformOfFinset 𝒴 h𝒴) + 3 := by
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, hp_sum, one_mul]
      linarith
    rw [tsum_bind_toReal_mul piecePMF _ hpiece_fin ?_, tsum_fintype]
    · refine (Finset.sum_le_sum fun i _ => ?_).trans hrhs
      rw [hpmf_eq i]
      refine mul_le_mul_of_nonneg_left ?_ (hp_pos i).le
      dsimp only
      split_ifs with htail
      · rw [tsum_pure_toReal_mul, DecisionTree.cost_leaf, DecisionTree.eval_leaf,
          stateDeficiency_none]
        simp only [Nat.cast_zero, mul_zero, add_zero]
        have hΔ0 := deficiency_nonneg ρ (PMF.uniformOfFinset 𝒳' h𝒳') (PMF.uniformOfFinset 𝒴 h𝒴)
        have hlog0 : 0 ≤ Real.logb 2 (1 / tailProb pieces 𝒳' i) :=
          Real.logb_nonneg (by norm_num) (one_le_one_div (htail_pos i) (htail_le_one i))
        linarith
      · rw [tsum_bindTreePMF_potential _ _ ?_ z ((0.05 : ℝ) * (b : ℝ))
          stateDeficiency stateDeficiency_none, cost_graftQueryTree, eval_graftQueryTree]
        · dsimp only
          set z_I := (pieces[i]).coords.restrict z
          have hnotbad : ∀ x ∈ 𝒳',
              ¬ IsEtaBadOn (0.9 / 2.01) (freeCoords ρ) (PMF.uniformOfFinset 𝒴 h𝒴) x :=
            fun x hx => (Finset.mem_filter.mp hx).2
          let hp := restorePieceProps ρ h𝒳'_sub h𝒴 hY hfix hnotbad hpieces i z_I
          let ρ' := ρ.assign (pieces[i]).coords
            (fun j => if h : j ∈ (pieces[i]).coords then z_I ⟨j, h⟩ else false)
          let 𝒴' := 𝒴.filter (fun y =>
            ∀ j : (pieces[i]).coords,
              innerProdGadget b ((pieces[i]).assign j.1) (y j.1) = z_I j)
          by_cases hI0 : (pieces[i]).coords = ∅
          · have hfree' : freeCoords ρ' = freeCoords ρ := by
              rw [show freeCoords ρ' = freeCoords ρ \ (pieces[i]).coords from
                PartialAssignment.free_assign ρ _ _, hI0, Finset.sdiff_empty]
            have h𝒴'_eq : 𝒴' = 𝒴 := by
              ext y; simp only [𝒴', Finset.mem_filter, and_iff_left_iff_imp]
              intro _ j; exact False.elim (Finset.notMem_empty j.1 (hI0 ▸ j.2))
            have hY'_pmf : PMF.uniformOfFinset 𝒴' hp.choose = PMF.uniformOfFinset 𝒴 h𝒴 := by
              congr 1
            have hdenseY :
                IsDeltaDenseOn b 0.9 (freeCoords ρ') (PMF.uniformOfFinset 𝒴' hp.choose) := by
              rw [hY'_pmf, hfree']; exact hY
            split_ifs with hdenseY'
            · rw [tsum_pure_toReal_mul, DecisionTree.cost_leaf, DecisionTree.eval_leaf,
                stateDeficiency_mkSimState, deficiency_symm]
              have hX_ent :
                  PMF.minEntropy (projPMF (PMF.uniformOfFinset 𝒳' h𝒳') (freeCoords ρ)) -
                      Real.logb 2 (1 / tailProb pieces 𝒳' i) ≤
                    PMF.minEntropy (projPMF (PMF.uniformOfFinset (pieces[i]).part
                      (hpieces.part_nonempty i)) (freeCoords ρ)) := by
                have h := hpieces.proj_minEntropy_ge h𝒳' i
                simp only [hI0, Finset.card_empty, Nat.cast_zero, mul_zero, sub_zero] at h
                exact h
              have hdef' :
                  deficiency ρ'
                      (PMF.uniformOfFinset (pieces[i]).part (hpieces.part_nonempty i))
                      (PMF.uniformOfFinset 𝒴' hp.choose) =
                    2 * (b : ℝ) * ((freeCoords ρ).card : ℝ) -
                      PMF.minEntropy (projPMF (PMF.uniformOfFinset (pieces[i]).part
                        (hpieces.part_nonempty i)) (freeCoords ρ)) -
                      PMF.minEntropy (projPMF (PMF.uniformOfFinset 𝒴 h𝒴) (freeCoords ρ)) := by
                rw [deficiency_eq, hY'_pmf, hfree']
              rw [show deficiency _ _ _ = _ from hdef', hI0, Finset.card_empty, Nat.cast_zero,
                mul_zero, zero_add, zero_add, deficiency_eq]
              linarith
            · exact absurd hdenseY hdenseY'
          · have hI_ne : (pieces[i]).coords.Nonempty := Finset.nonempty_iff_ne_empty.mpr hI0
            have hstep := piece_branch_nonempty_bound hn hb ρ h𝒳' h𝒴 hnotbad hpieces i hI_ne z_I
              hp.choose rfl
            split_ifs with hdenseY
            · rw [tsum_pure_toReal_mul, DecisionTree.cost_leaf, DecisionTree.eval_leaf,
                stateDeficiency_mkSimState]
              simp only [Nat.cast_zero, mul_zero, zero_add]
              linarith
            · have hrec := ih i z_I hdenseY
              linarith
        · intro z_I; split_ifs
          · simp
          · exact restoreLoop_support_finite hn hb τ_tail _ _ _ _ _ _ _ _ _
    · intro i _; dsimp only; split_ifs
      · simp
      · refine bindTreePMF_support_finite _ _ fun z_I => ?_
        split_ifs
        · simp
        · exact restoreLoop_support_finite hn hb τ_tail _ _ _ _ _ _ _ _ _

/-! ### 3. Potential bound for `simStep` -/

private theorem cost_map {ι α β : Type*} (f : α → β) (t : DecisionTree ι α) (z : ι → Bool) :
    (t.map f).cost z = t.cost z := by
  induction t with
  | leaf a => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [DecisionTree.map, DecisionTree.cost_node]
    cases z i <;> simp [ih₀, ih₁]

private theorem stateDeficiency_option_map_pair {n b : ℕ} (bit : Bool)
    (opt : Option (SimState n b)) :
    (match Option.map (bit, ·) opt with
      | none => 0
      | some (_, st') => stateDeficiency (some st')) = stateDeficiency opt := by
  cases opt <;> rfl

private theorem expectedPotential_bitStep_le {n b : ℕ} (hn : 2 ≤ n)
    (hb : (40000 : ℝ) * Real.logb 2 n ≤ (b : ℝ))
    (τ_bit τ_tail : ℝ) (hτ_bit : (2 : ℝ) ^ (-(0.46 : ℝ) * (b : ℝ)) ≤ τ_bit)
    (swapped : Bool) (ρ : Restriction n)
    (speaker other : Finset (Fin n → BitString b))
    (hspeaker : speaker.Nonempty) (hother : other.Nonempty)
    (hsp_dense : IsDeltaDenseOn b 0.9 (freeCoords ρ) (PMF.uniformOfFinset speaker hspeaker))
    (hoth_dense : IsDeltaDenseOn b 0.9 (freeCoords ρ) (PMF.uniformOfFinset other hother))
    (hfix : ∀ x ∈ speaker, ∀ y ∈ other, ∀ i ∈ fixCoords ρ, ∀ v : Bool,
      ρ i = some v → innerProdGadget b (x i) (y i) = v)
    (send : (Fin n → BitString b) → Bool) (z : Fin n → Bool) :
    let bitPMF : PMF Bool := (PMF.uniformOfFinset speaker hspeaker).map send
    ∑' t, ((bitPMF.bind fun bit =>
        if hbit : (bitPMF bit).toReal < τ_bit then PMF.pure (.leaf none)
        else
          let hfb := filter_bit_nonempty_and_dense hτ_bit (freeCoords ρ) hspeaker hsp_dense
            send bit (not_lt.mp hbit)
          let speaker' := speaker.filter (fun s => send s = bit)
          let hfix' : ∀ x ∈ speaker', ∀ y ∈ other, ∀ i ∈ fixCoords ρ, ∀ v : Bool,
              ρ i = some v → innerProdGadget b (x i) (y i) = v :=
            fun x hx y hy => hfix x (Finset.mem_filter.mp hx).1 y hy
          (restoreLoop hn hb τ_tail swapped ρ speaker' other hfb.choose hother
            hfb.choose_spec hoth_dense hfix').map (DecisionTree.map (Option.map (bit,
              ·)))) t).toReal *
        ((0.05 : ℝ) * (b : ℝ) * (t.cost z : ℝ) +
          match t.eval z with | none => 0 | some (_, st') => stateDeficiency (some st')) ≤
      deficiency ρ (PMF.uniformOfFinset speaker hspeaker) (PMF.uniformOfFinset other hother) +
        4 := by
  classical
  intro bitPMF
  have hbit_fin : bitPMF.support.Finite := Set.finite_univ.subset (Set.subset_univ _)
  have hbit_mass (bit : Bool) :
      (bitPMF bit).toReal =
        ((speaker.filter fun s => send s = bit).card : ℝ) / (speaker.card : ℝ) := by
    rw [← _root_.PMF.toOuterMeasure_apply_singleton, _root_.PMF.toOuterMeasure_map_apply,
      Cslib.Probability.PMF.toOuterMeasure_uniformOfFinset_toReal]
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
  have hbin :
      (∑ bit : Bool, if (bitPMF bit).toReal = 0 then 0
        else (bitPMF bit).toReal * Real.logb 2 (1 / (bitPMF bit).toReal)) ≤ 1 := by
    rw [Fintype.sum_bool]
    set pT := (bitPMF true).toReal
    set pF := (bitPMF false).toReal
    have hpT : 0 ≤ pT := ENNReal.toReal_nonneg
    have hpF : 0 ≤ pF := ENNReal.toReal_nonneg
    have hsum1 : pT + pF = 1 := by
      have h := Cslib.Probability.PMF.sum_toReal bitPMF
      rwa [Fintype.sum_bool] at h
    have hbin' := PaperLib.CommunicationComplexity.binary_partition_logb_le_one
      hpT hpF (by linarith)
    have hite (q : ℝ) : (if q = 0 then 0 else q * Real.logb 2 (1 / q)) =
        q * Real.logb 2 (1 / q) := by
      by_cases h : q = 0 <;> simp [h]
    rw [hite, hite]
    simpa [hsum1, div_one] using hbin'
  have hrhs :
      ∑ bit : Bool, ((bitPMF bit).toReal *
          (deficiency ρ (PMF.uniformOfFinset speaker hspeaker)
            (PMF.uniformOfFinset other hother) + 3) +
          if (bitPMF bit).toReal = 0 then 0
          else (bitPMF bit).toReal * Real.logb 2 (1 / (bitPMF bit).toReal)) ≤
        deficiency ρ (PMF.uniformOfFinset speaker hspeaker)
          (PMF.uniformOfFinset other hother) + 4 := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal bitPMF, one_mul]
    linarith
  rw [tsum_bind_toReal_mul bitPMF _ hbit_fin ?_, tsum_fintype]
  · refine (Finset.sum_le_sum fun bit _ => ?_).trans hrhs
    dsimp only
    by_cases hbit : (bitPMF bit).toReal < τ_bit
    · simp only [hbit, ↓reduceDIte]
      rw [tsum_pure_toReal_mul, DecisionTree.cost_leaf, DecisionTree.eval_leaf]
      simp only [Nat.cast_zero, mul_zero, add_zero]
      have hΔ0 := deficiency_nonneg ρ (PMF.uniformOfFinset speaker hspeaker)
        (PMF.uniformOfFinset other hother)
      have hp0 : 0 ≤ (bitPMF bit).toReal := ENNReal.toReal_nonneg
      have hp1 : (bitPMF bit).toReal ≤ 1 := by
        rw [hbit_mass]
        exact div_le_one_of_le₀
          (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _))
          (Nat.cast_nonneg _)
      have hterm0 : 0 ≤ (bitPMF bit).toReal *
          (deficiency ρ (PMF.uniformOfFinset speaker hspeaker)
            (PMF.uniformOfFinset other hother) + 3) := by positivity
      have hent0 : 0 ≤ if (bitPMF bit).toReal = 0 then 0
          else (bitPMF bit).toReal * Real.logb 2 (1 / (bitPMF bit).toReal) := by
        split_ifs with h0
        · exact le_rfl
        · have hp_pos : 0 < (bitPMF bit).toReal := lt_of_le_of_ne hp0 (Ne.symm h0)
          exact mul_nonneg hp0 (Real.logb_nonneg (by norm_num) (one_le_one_div hp_pos hp1))
      linarith
    · simp only [hbit, ↓reduceDIte]
      have hτ_pos : 0 < τ_bit := lt_of_lt_of_le (by positivity) hτ_bit
      have hp_pos : 0 < (bitPMF bit).toReal := lt_of_lt_of_le hτ_pos (not_lt.mp hbit)
      simp only [hp_pos.ne', ↓reduceIte]
      let hfb := filter_bit_nonempty_and_dense hτ_bit (freeCoords ρ) hspeaker hsp_dense
        send bit (not_lt.mp hbit)
      let speaker' := speaker.filter (fun s => send s = bit)
      let hfix' : ∀ x ∈ speaker', ∀ y ∈ other, ∀ i ∈ fixCoords ρ, ∀ v : Bool,
          ρ i = some v → innerProdGadget b (x i) (y i) = v :=
        fun x hx y hy => hfix x (Finset.mem_filter.mp hx).1 y hy
      rw [tsum_map_toReal_mul _ (restoreLoop_support_finite hn hb τ_tail _ _ _ _ _ _ _ _ _)]
      have hcongr :
          (∑' u, (restoreLoop hn hb τ_tail swapped ρ speaker' other hfb.choose hother
              hfb.choose_spec hoth_dense hfix' u).toReal *
            ((0.05 : ℝ) * (b : ℝ) * ((u.map (Option.map (bit, ·))).cost z : ℝ) +
              match (u.map (Option.map (bit, ·))).eval z with
              | none => 0
              | some (_, st') => stateDeficiency (some st'))) =
            ∑' u, (restoreLoop hn hb τ_tail swapped ρ speaker' other hfb.choose hother
              hfb.choose_spec hoth_dense hfix' u).toReal *
              ((0.05 : ℝ) * (b : ℝ) * (u.cost z : ℝ) + stateDeficiency (u.eval z)) := by
        refine tsum_congr fun u => ?_
        rw [cost_map, DecisionTree.eval_map, stateDeficiency_option_map_pair]
      rw [hcongr]
      have hloop := expectedPotential_restoreLoop_le hn hb τ_tail swapped ρ speaker' other
        hfb.choose hother hfb.choose_spec hoth_dense hfix' z
      have hsub_ent := minEntropy_projPMF_subset_ge (freeCoords ρ) hspeaker hfb.choose
        (Finset.filter_subset _ _) hp_pos (le_of_eq (hbit_mass bit))
      have hΔ_le :
          deficiency ρ (PMF.uniformOfFinset speaker' hfb.choose)
            (PMF.uniformOfFinset other hother) ≤
            deficiency ρ (PMF.uniformOfFinset speaker hspeaker)
              (PMF.uniformOfFinset other hother) + Real.logb 2 (1 / (bitPMF bit).toReal) := by
        rw [deficiency_eq, deficiency_eq]; linarith
      have hinner_le :
          ∑' u, (restoreLoop hn hb τ_tail swapped ρ speaker' other hfb.choose hother
              hfb.choose_spec hoth_dense hfix' u).toReal *
            ((0.05 : ℝ) * (b : ℝ) * (u.cost z : ℝ) + stateDeficiency (u.eval z)) ≤
            (deficiency ρ (PMF.uniformOfFinset speaker hspeaker)
              (PMF.uniformOfFinset other hother) + 3) +
              Real.logb 2 (1 / (bitPMF bit).toReal) := by
        linarith
      calc (bitPMF bit).toReal *
            ∑' u, (restoreLoop hn hb τ_tail swapped ρ speaker' other hfb.choose hother
                hfb.choose_spec hoth_dense hfix' u).toReal *
              ((0.05 : ℝ) * (b : ℝ) * (u.cost z : ℝ) + stateDeficiency (u.eval z))
          ≤ (bitPMF bit).toReal *
              ((deficiency ρ (PMF.uniformOfFinset speaker hspeaker)
                (PMF.uniformOfFinset other hother) + 3) +
                Real.logb 2 (1 / (bitPMF bit).toReal)) :=
            mul_le_mul_of_nonneg_left hinner_le hp_pos.le
        _ = (bitPMF bit).toReal *
              (deficiency ρ (PMF.uniformOfFinset speaker hspeaker)
                (PMF.uniformOfFinset other hother) + 3) +
              (bitPMF bit).toReal * Real.logb 2 (1 / (bitPMF bit).toReal) := by ring
  · intro bit _; dsimp only; split_ifs
    · simp
    · rw [PMF.support_map]
      exact (restoreLoop_support_finite hn hb τ_tail _ _ _ _ _ _ _ _ _).image _

/-- Potential bound for one simulated communication bit (`simStep`): expected potential increases
by at most `4`. -/
theorem expectedPotential_simStep_le {n b : ℕ} (hn : 2 ≤ n)
    (hb : (40000 : ℝ) * Real.logb 2 n ≤ (b : ℝ))
    (τ_bit τ_tail : ℝ) (hτ_bit : (2 : ℝ) ^ (-(0.46 : ℝ) * (b : ℝ)) ≤ τ_bit)
    (aliceSpeaks : Bool) (sendX : (Fin n → BitString b) → Bool)
    (sendY : (Fin n → BitString b) → Bool) (st : SimState n b) (z : Fin n → Bool) :
    ∑' t, (simStep hn hb τ_bit τ_tail hτ_bit aliceSpeaks sendX sendY st t).toReal *
        ((0.05 : ℝ) * (b : ℝ) * (t.cost z : ℝ) +
          match t.eval z with | none => 0 | some (_, st') => stateDeficiency (some st')) ≤
      stateDeficiency (some st) + 4 := by
  classical
  cases aliceSpeaks
  · have h := expectedPotential_bitStep_le hn hb τ_bit τ_tail hτ_bit true st.ρ st.𝒴 st.𝒳 st.h𝒴
      st.h𝒳 st.hStruct.Y_dense st.hStruct.X_dense (simStep_dir_hfix false st) sendY z
    rw [deficiency_symm] at h
    exact h
  · exact expectedPotential_bitStep_le hn hb τ_bit τ_tail hτ_bit false st.ρ st.𝒳 st.𝒴 st.h𝒳
      st.h𝒴 st.hStruct.X_dense st.hStruct.Y_dense (simStep_dir_hfix true st) sendX z

/-! ### 4. Potential and expected query-cost bounds for `simTree` -/

private theorem simStep_tree_bound {n b : ℕ} {O : Type*} (hn : 2 ≤ n)
    (hb : (40000 : ℝ) * Real.logb 2 n ≤ (b : ℝ))
    (τ_bit τ_tail : ℝ) (hτ_bit : (2 : ℝ) ^ (-(0.46 : ℝ) * (b : ℝ)) ≤ τ_bit)
    (aliceSpeaks : Bool) (sendX sendY : (Fin n → BitString b) → Bool)
    (p₀ p₁ : Communication.Protocol (Fin n → BitString b) (Fin n → BitString b) O)
    (st : SimState n b) (z : Fin n → Bool)
    (ih₀ : ∀ st', (0.05 : ℝ) * (b : ℝ) *
      expectedCostPMF (simTree hn hb τ_bit τ_tail hτ_bit p₀ st') z ≤
      stateDeficiency (some st') + 4 * (p₀.depth : ℝ))
    (ih₁ : ∀ st', (0.05 : ℝ) * (b : ℝ) *
      expectedCostPMF (simTree hn hb τ_bit τ_tail hτ_bit p₁ st') z ≤
      stateDeficiency (some st') + 4 * (p₁.depth : ℝ)) :
    (0.05 : ℝ) * (b : ℝ) *
      expectedCostPMF ((simStep hn hb τ_bit τ_tail hτ_bit aliceSpeaks sendX sendY st).bind fun t =>
        bindTreePMF t fun (bit, st') =>
          match bit with
          | false => simTree hn hb τ_bit τ_tail hτ_bit p₀ st'
          | true => simTree hn hb τ_bit τ_tail hτ_bit p₁ st') z ≤
      stateDeficiency (some st) + 4 * ((max p₀.depth p₁.depth + 1 : ℕ) : ℝ) := by
  classical
  set μ := simStep hn hb τ_bit τ_tail hτ_bit aliceSpeaks sendX sendY st
  let k : Bool × SimState n b → PMF (DecisionTree (Fin n) (Option O)) := fun p =>
    match p.1 with
    | false => simTree hn hb τ_bit τ_tail hτ_bit p₀ p.2
    | true => simTree hn hb τ_bit τ_tail hτ_bit p₁ p.2
  have hμ_fin : μ.support.Finite :=
    simStep_support_finite hn hb τ_bit τ_tail hτ_bit aliceSpeaks sendX sendY st
  have hk_fin : ∀ p, (k p).support.Finite := fun (bit, st') => by
    cases bit <;> exact simTree_support_finite hn hb τ_bit τ_tail hτ_bit _ st'
  have hbind_fin : ∀ t ∈ μ.support, (bindTreePMF t k).support.Finite := fun t _ =>
    bindTreePMF_support_finite t k hk_fin
  have hexp :
      (0.05 : ℝ) * (b : ℝ) * expectedCostPMF (μ.bind fun t => bindTreePMF t k) z =
        ∑ t ∈ hμ_fin.toFinset, (μ t).toReal *
          ((0.05 : ℝ) * (b : ℝ) * (t.cost z : ℝ) +
            match t.eval z with
            | none => 0
            | some p => (0.05 : ℝ) * (b : ℝ) * expectedCostPMF (k p) z) := by
    rw [expectedCostPMF_eq, tsum_bind_toReal_mul μ _ hμ_fin hbind_fin,
      tsum_toReal_mul_of_finite μ hμ_fin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    change (0.05 : ℝ) * (b : ℝ) * ((μ t).toReal * expectedCostPMF (bindTreePMF t k) z) = _
    rw [expectedCostPMF_bindTreePMF t k hk_fin z]
    cases t.eval z <;> ring
  rw [hexp]
  have hpt (t : DecisionTree (Fin n) (Option (Bool × SimState n b))) :
      (0.05 : ℝ) * (b : ℝ) * (t.cost z : ℝ) +
        (match t.eval z with
          | none => 0
          | some p => (0.05 : ℝ) * (b : ℝ) * expectedCostPMF (k p) z) ≤
        ((0.05 : ℝ) * (b : ℝ) * (t.cost z : ℝ) +
          match t.eval z with | none => 0 | some (_, st') => stateDeficiency (some st')) +
        4 * ((max p₀.depth p₁.depth : ℕ) : ℝ) := by
    cases t.eval z with
    | none =>
      linarith
    | some p =>
      rcases p with ⟨bit, st'⟩
      cases bit with
      | false =>
        have hle : (p₀.depth : ℝ) ≤ (max p₀.depth p₁.depth : ℕ) := by
          exact_mod_cast le_max_left p₀.depth p₁.depth
        linarith [ih₀ st']
      | true =>
        have hle : (p₁.depth : ℝ) ≤ (max p₀.depth p₁.depth : ℕ) := by
          exact_mod_cast le_max_right p₀.depth p₁.depth
        linarith [ih₁ st']
  have hsum_le :
      ∑ t ∈ hμ_fin.toFinset, (μ t).toReal *
          ((0.05 : ℝ) * (b : ℝ) * (t.cost z : ℝ) +
            match t.eval z with
            | none => 0
            | some p => (0.05 : ℝ) * (b : ℝ) * expectedCostPMF (k p) z) ≤
        (∑ t ∈ hμ_fin.toFinset, (μ t).toReal *
          ((0.05 : ℝ) * (b : ℝ) * (t.cost z : ℝ) +
            match t.eval z with | none => 0 | some (_, st') => stateDeficiency (some st'))) +
          4 * ((max p₀.depth p₁.depth : ℕ) : ℝ) := by
    have hsum1 : ∑ t ∈ hμ_fin.toFinset, (μ t).toReal = 1 := by
      have h1 : (∑' t, (μ t).toReal) = ∑ t ∈ hμ_fin.toFinset, (μ t).toReal :=
        tsum_eq_sum fun t ht => by
          rw [Set.Finite.mem_toFinset, PMF.mem_support_iff, not_not] at ht; simp [ht]
      rw [← h1]; exact Cslib.Probability.PMF.tsum_toReal μ
    calc ∑ t ∈ hμ_fin.toFinset, (μ t).toReal *
            ((0.05 : ℝ) * (b : ℝ) * (t.cost z : ℝ) +
              match t.eval z with
              | none => 0
              | some p => (0.05 : ℝ) * (b : ℝ) * expectedCostPMF (k p) z)
        ≤ ∑ t ∈ hμ_fin.toFinset, (μ t).toReal *
            (((0.05 : ℝ) * (b : ℝ) * (t.cost z : ℝ) +
              match t.eval z with | none => 0 | some (_, st') => stateDeficiency (some st')) +
              4 * ((max p₀.depth p₁.depth : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hpt t) ENNReal.toReal_nonneg
      _ = (∑ t ∈ hμ_fin.toFinset, (μ t).toReal *
            ((0.05 : ℝ) * (b : ℝ) * (t.cost z : ℝ) +
              match t.eval z with | none => 0 | some (_, st') => stateDeficiency (some st'))) +
            (∑ t ∈ hμ_fin.toFinset, (μ t).toReal) * (4 * ((max p₀.depth p₁.depth : ℕ) : ℝ)) := by
          simp_rw [mul_add]; rw [Finset.sum_add_distrib, Finset.sum_mul]
      _ = _ := by rw [hsum1, one_mul]
  have hstep :
      (∑ t ∈ hμ_fin.toFinset, (μ t).toReal *
        ((0.05 : ℝ) * (b : ℝ) * (t.cost z : ℝ) +
          match t.eval z with | none => 0 | some (_, st') => stateDeficiency (some st'))) ≤
        stateDeficiency (some st) + 4 := by
    rw [← tsum_toReal_mul_of_finite μ hμ_fin]
    exact expectedPotential_simStep_le hn hb τ_bit τ_tail hτ_bit aliceSpeaks sendX sendY st z
  have hcast : ((max p₀.depth p₁.depth + 1 : ℕ) : ℝ) = ((max p₀.depth p₁.depth : ℕ) : ℝ) + 1 :=
    Nat.cast_succ _
  rw [hcast]
  linarith

/-- Potential bound for the full randomized simulation `simTree`:
`0.05 * b * E[cost(T, z)] ≤ stateDeficiency (some st) + 4 * P.depth`. -/
theorem expectedPotential_simTree_le {n b : ℕ} {O : Type*} (hn : 2 ≤ n)
    (hb : (40000 : ℝ) * Real.logb 2 n ≤ (b : ℝ))
    (τ_bit τ_tail : ℝ) (hτ_bit : (2 : ℝ) ^ (-(0.46 : ℝ) * (b : ℝ)) ≤ τ_bit)
    (P : Communication.Protocol (Fin n → BitString b) (Fin n → BitString b) O)
    (st : SimState n b) (z : Fin n → Bool) :
    (0.05 : ℝ) * (b : ℝ) * expectedCostPMF (simTree hn hb τ_bit τ_tail hτ_bit P st) z ≤
      stateDeficiency (some st) + 4 * (P.depth : ℝ) := by
  induction P generalizing st with
  | output o =>
    rw [simTree_output, expectedCostPMF_eq, tsum_pure_toReal_mul, DecisionTree.cost_leaf]
    simp only [Nat.cast_zero, mul_zero, Communication.Protocol.depth, add_zero]
    exact stateDeficiency_nonneg (some st)
  | alice sendX p₀ p₁ ih₀ ih₁ =>
    rw [simTree_alice, Communication.Protocol.depth]
    exact simStep_tree_bound hn hb τ_bit τ_tail hτ_bit true sendX (fun _ => false) p₀ p₁ st z
      ih₀ ih₁
  | bob sendY p₀ p₁ ih₀ ih₁ =>
    rw [simTree_bob, Communication.Protocol.depth]
    exact simStep_tree_bound hn hb τ_bit τ_tail hτ_bit false (fun _ => false) sendY p₀ p₁ st z
      ih₀ ih₁

/-- Expected query complexity bound (Section 4.3): starting from `initState n b`, `simTree` makes
at most `80 * P.depth / b` expected queries on every input `z`. -/
theorem expectedCostPMF_simTree_le {n b : ℕ} {O : Type*} (hn : 2 ≤ n)
    (hb : (40000 : ℝ) * Real.logb 2 n ≤ (b : ℝ))
    (τ_bit τ_tail : ℝ) (hτ_bit : (2 : ℝ) ^ (-(0.46 : ℝ) * (b : ℝ)) ≤ τ_bit)
    (P : Communication.Protocol (Fin n → BitString b) (Fin n → BitString b) O)
    (z : Fin n → Bool) :
    expectedCostPMF (simTree hn hb τ_bit τ_tail hτ_bit P (initState n b)) z ≤
      80 * (P.depth : ℝ) / (b : ℝ) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := lt_of_lt_of_le (by norm_num) (hb_ge_40000 hn hb)
  have hpot := expectedPotential_simTree_le hn hb τ_bit τ_tail hτ_bit P (initState n b) z
  rw [stateDeficiency_initState, zero_add] at hpot
  rw [le_div_iff₀ hb_pos]
  linarith

end Papers.lipics_icalp_2019_35

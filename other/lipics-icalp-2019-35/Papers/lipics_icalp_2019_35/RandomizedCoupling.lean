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

public import CslibFrontier.Computability.Communication.Randomized
public import Papers.lipics_icalp_2019_35.Defs
public import Papers.lipics_icalp_2019_35.CouplingAux
public import Papers.lipics_icalp_2019_35.RandomizedSim
public import Papers.lipics_icalp_2019_35.RandomizedCouplingAux

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Randomized Coupling and Correctness (Section 4.2)

This module formalizes Section 4.2 of Chattopadhyay, Filmus, Koroth, Meir, and Pitassi,
*Query-To-Communication Lifting for BPP Using Inner Product* (ICALP 2019):

1. `restoreLoop_coupling`: coupling the inner density-restoration loop `restoreLoop` with the
   uniform distribution on `G⁻¹(z) ∩ (𝒳_A × 𝒴_B)`.
2. `simStep_coupling` and Lemma 15 (`lem_15_coupling_step`, `lem_15_conditional_uniform`):
   single-bit coupling step with `6 / n²` bad-event increment at the paper's thresholds
   `τ_bit = 1 / n²` and `τ_tail = 1 / n³`.
3. `simTree_coupling` and `simTree_errorProb_le`: inductive coupling of the full protocol
   simulation `simTree` and its distributional error bound.
-/

public section

namespace Papers.lipics_icalp_2019_35

open Cslib Cslib.BitString Cslib.Probability
open scoped BigOperators Cslib.Probability.PMF ENNReal Finset

/-! ### 1. Coupling the inner density-restoration loop (`restoreLoop_coupling`) -/

private theorem restoreLoop_case2_combine {n b : ℕ} (hn : 2 ≤ n)
    (hb : (40000 : ℝ) * Real.logb 2 n ≤ (b : ℝ)) {τ_tail : ℝ} (hτ_tail : 0 ≤ τ_tail)
    (swapped : Bool) (ρ : Restriction n)
    (𝒳 𝒴 : Finset (Fin n → BitString b)) (hcard_ge1 : 1 ≤ (freeCoords ρ).card)
    (z : Fin n → Bool)
    (hPre : (gadgetPreimage (if swapped then 𝒴 else 𝒳) (if swapped then 𝒳 else 𝒴) z).Nonempty)
    (𝒳' : Finset (Fin n → BitString b)) (h𝒳' : 𝒳'.Nonempty)
    (pieces : List (ProjDensityPiece n b (freeCoords ρ))) (hlen : 0 < pieces.length)
    (γ₂ : PMF (Bool × Fin pieces.length × Pair n b))
    (hγ₂_fst : γ₂.map (fun ω => ω.2.1) = (PMF.uniformOfFinset 𝒳' h𝒳').map (pieceOf pieces hlen))
    (hγ₂_snd : γ₂.map (fun ω => ω.2.2) =
      PMF.uniformOfFinset
        (gadgetPreimage (if swapped then 𝒴 else 𝒳) (if swapped then 𝒳 else 𝒴) z) hPre)
    (hγ₂_bad_le : (γ₂.toOuterMeasure {ω | ω.1 = true}).toReal ≤
      3 * (2 : ℝ) ^ (-((0.01 : ℝ) * b)) + τ_tail)
    (hγ₂_supp : ∀ i p, γ₂ (false, i, p) ≠ 0 →
      ¬ tailProb pieces 𝒳' i < τ_tail ∧ (gadgetPreimage (pieces[i]).part 𝒴 z).Nonempty)
    (hγ₂_fib : ∀ i (hi : ¬ tailProb pieces 𝒳' i < τ_tail ∧
        (gadgetPreimage (pieces[i]).part 𝒴 z).Nonempty) p,
      γ₂ (false, i, p) =
        γ₂.toOuterMeasure {ω | ω.1 = false ∧ ω.2.1 = i} *
          ((PMF.uniformOfFinset (gadgetPreimage (pieces[i]).part 𝒴 z) hi.2).map
            (swapIf swapped)) p)
    (μ₂ : Fin pieces.length → PMF (Option (SimState n b)))
    (hκ_ex : ∀ i (hi : ¬ tailProb pieces 𝒳' i < τ_tail ∧
        (gadgetPreimage (pieces[i]).part 𝒴 z).Nonempty),
      ∃ κ : PMF (Bool × Option (SimState n b) × Pair n b),
        κ.map (fun ω => ω.2.1) = μ₂ i ∧
        κ.map (fun ω => ω.2.2) =
          (PMF.uniformOfFinset (gadgetPreimage (pieces[i]).part 𝒴 z) hi.2).map (swapIf swapped) ∧
        (κ.toOuterMeasure {ω | ω.1 = true}).toReal ≤
          (((freeCoords ρ).card - 1 : ℕ) : ℝ) * (3 * (2 : ℝ) ^ (-((0.01 : ℝ) * b)) + τ_tail) ∧
        (∀ p, κ (false, none, p) = 0) ∧
        (∀ st' p, κ (false, some st', p) ≠ 0 →
          IsConsistent st'.ρ z ∧
          st'.𝒳 ⊆ (if swapped then 𝒴 else 𝒳) ∧
          st'.𝒴 ⊆ (if swapped then 𝒳 else 𝒴)) ∧
        (∀ st' (hz' : IsConsistent st'.ρ z) p, κ (false, some st', p) =
          κ.toOuterMeasure {ω | ω.1 = false ∧ ω.2.1 = some st'} *
            PMF.uniformOfFinset (gadgetPreimage st'.𝒳 st'.𝒴 z)
              (statePreimageNonempty hn hb st' z hz') p)) :
    ∃ γ : PMF (Bool × Option (SimState n b) × Pair n b),
      γ.map (fun ω => ω.2.1) =
        ((PMF.uniformOfFinset 𝒳' h𝒳').map (pieceOf pieces hlen)).bind μ₂ ∧
      γ.map (fun ω => ω.2.2) =
        PMF.uniformOfFinset
          (gadgetPreimage (if swapped then 𝒴 else 𝒳) (if swapped then 𝒳 else 𝒴) z) hPre ∧
      (γ.toOuterMeasure {ω | ω.1 = true}).toReal ≤
        ((freeCoords ρ).card : ℝ) * (3 * (2 : ℝ) ^ (-((0.01 : ℝ) * b)) + τ_tail) ∧
      (∀ p, γ (false, none, p) = 0) ∧
      (∀ st' p, γ (false, some st', p) ≠ 0 →
        IsConsistent st'.ρ z ∧
        st'.𝒳 ⊆ (if swapped then 𝒴 else 𝒳) ∧
        st'.𝒴 ⊆ (if swapped then 𝒳 else 𝒴)) ∧
      (∀ st' (hz' : IsConsistent st'.ρ z) p, γ (false, some st', p) =
        γ.toOuterMeasure {ω | ω.1 = false ∧ ω.2.1 = some st'} *
          PMF.uniformOfFinset (gadgetPreimage st'.𝒳 st'.𝒴 z)
            (statePreimageNonempty hn hb st' z hz') p) := by
  classical
  let P_good : Fin pieces.length → Prop :=
    fun i => ¬ tailProb pieces 𝒳' i < τ_tail ∧ (gadgetPreimage (pieces[i]).part 𝒴 z).Nonempty
  let fiber₂ : ∀ i, P_good i → PMF (Pair n b) := fun i hi =>
    (PMF.uniformOfFinset (gadgetPreimage (pieces[i]).part 𝒴 z) hi.2).map (swapIf swapped)
  let κ : ∀ i, P_good i → PMF (Bool × Option (SimState n b) × Pair n b) :=
    fun i hi => (hκ_ex i hi).choose
  obtain ⟨γ, hγ_fst, hγ_snd, hγ_bad, hγ_form⟩ :=
    coupleBind_exists γ₂ P_good fiber₂ hγ₂_supp hγ₂_fib μ₂ (by positivity) κ
      (fun i hi => (hκ_ex i hi).choose_spec.1) (fun i hi => (hκ_ex i hi).choose_spec.2.1)
      (fun i hi => (hκ_ex i hi).choose_spec.2.2.1)
  let P_st : Option (SimState n b) → Prop :=
    fun opt => match opt with | none => False | some s => IsConsistent s.ρ z
  let fib_st : ∀ opt, P_st opt → PMF (Pair n b) := fun opt hopt =>
    match opt, hopt with
    | some s, hs =>
      PMF.uniformOfFinset (gadgetPreimage s.𝒳 s.𝒴 z) (statePreimageNonempty hn hb s z hs)
  obtain ⟨hγ_ne, _, hγ_uf⟩ := uniformFiber_of_tsum_formula hγ_form P_st fib_st
    (fun i hi opt q hne => by
      cases opt with
      | none => exact absurd ((hκ_ex i hi).choose_spec.2.2.2.1 q) hne
      | some s => exact ((hκ_ex i hi).choose_spec.2.2.2.2.1 s q hne).1)
    (fun i hi opt hopt q => by
      cases opt with
      | none => exact False.elim hopt
      | some s => exact (hκ_ex i hi).choose_spec.2.2.2.2.2 s hopt q)
  refine ⟨γ, ?_, ?_, ?_, ?_, ?_, fun st' hz' p => hγ_uf (some st') hz' p⟩
  · rw [hγ_fst, hγ₂_fst]
  · rw [hγ_snd, hγ₂_snd]
  · have hcast : (((freeCoords ρ).card - 1 : ℕ) : ℝ) = ((freeCoords ρ).card : ℝ) - 1 := by
      rw [Nat.cast_sub hcard_ge1, Nat.cast_one]
    rw [hcast] at hγ_bad; linarith
  · intro p; by_contra hne
    obtain ⟨i, hi, hκne⟩ := hγ_ne none p hne
    exact hκne ((hκ_ex i hi).choose_spec.2.2.2.1 p)
  · intro st' p hne
    obtain ⟨i, hi, hκne⟩ := hγ_ne (some st') p hne
    exact (hκ_ex i hi).choose_spec.2.2.2.2.1 st' p hκne

/-- Coupling for the inner density-restoration loop `restoreLoop` (Section 4.2):
the output of `restoreLoop` evaluated at `z` couples with `Unif(G⁻¹(z) ∩ (𝒳_A × 𝒴_B))`
with bad-event probability at most `|free(ρ)| · (3 · 2^{-0.01 b} + τ_tail)`, preserving
rectangle containment and uniform fibers on the good event `ω.1 = false`. -/
theorem restoreLoop_coupling {n b : ℕ} (hn : 2 ≤ n)
    (hb : (40000 : ℝ) * Real.logb 2 n ≤ (b : ℝ)) {τ_tail : ℝ} (hτ_tail : 0 ≤ τ_tail)
    (swapped : Bool) (ρ : Restriction n)
    (𝒳 𝒴 : Finset (Fin n → BitString b))
    (h𝒳 : 𝒳.Nonempty) (h𝒴 : 𝒴.Nonempty)
    (hX : IsDeltaDenseOn b 0.44 (freeCoords ρ) (PMF.uniformOfFinset 𝒳 h𝒳))
    (hY : IsDeltaDenseOn b 0.9 (freeCoords ρ) (PMF.uniformOfFinset 𝒴 h𝒴))
    (hfix : ∀ x ∈ 𝒳, ∀ y ∈ 𝒴, ∀ i ∈ fixCoords ρ, ∀ v : Bool,
      ρ i = some v → innerProdGadget b (x i) (y i) = v)
    (z : Fin n → Bool) (hz : IsConsistent ρ z)
    (hPre : (gadgetPreimage (if swapped then 𝒴 else 𝒳)
      (if swapped then 𝒳 else 𝒴) z).Nonempty := by
      cases swapped
      · exact gadgetPreimage_nonempty_of_sum_dense hn hb 𝒳 𝒴 h𝒳 h𝒴 ρ (by norm_num) hX hY hfix z hz
      · exact gadgetPreimage_nonempty_of_sum_dense hn hb 𝒴 𝒳 h𝒴 h𝒳 ρ (by norm_num) hY hX
          (fun y hy x hx i hi v hv => by
            rw [innerProdGadget_apply, dotProduct_comm, ← innerProdGadget_apply]
            exact hfix x hx y hy i hi v hv) z hz) :
    ∃ γ : PMF (Bool × Option (SimState n b) × Pair n b),
      γ.map (fun ω => ω.2.1) =
        (restoreLoop hn hb τ_tail swapped ρ 𝒳 𝒴 h𝒳 h𝒴 hX hY hfix).map (·.eval z) ∧
      γ.map (fun ω => ω.2.2) =
        PMF.uniformOfFinset
          (gadgetPreimage (if swapped then 𝒴 else 𝒳) (if swapped then 𝒳 else 𝒴) z) hPre ∧
      (γ.toOuterMeasure {ω | ω.1 = true}).toReal ≤
        ((freeCoords ρ).card : ℝ) * (3 * (2 : ℝ) ^ (-((0.01 : ℝ) * b)) + τ_tail) ∧
      (∀ p, γ (false, none, p) = 0) ∧
      (∀ st' p, γ (false, some st', p) ≠ 0 →
        IsConsistent st'.ρ z ∧
        st'.𝒳 ⊆ (if swapped then 𝒴 else 𝒳) ∧
        st'.𝒴 ⊆ (if swapped then 𝒳 else 𝒴)) ∧
      (∀ st' (hz' : IsConsistent st'.ρ z) p, γ (false, some st', p) =
        γ.toOuterMeasure {ω | ω.1 = false ∧ ω.2.1 = some st'} *
          PMF.uniformOfFinset (gadgetPreimage st'.𝒳 st'.𝒴 z)
            (statePreimageNonempty hn hb st' z hz') p) := by
  classical
  revert hPre
  fun_induction restoreLoop hn hb τ_tail swapped ρ 𝒳 𝒴 h𝒳 h𝒴 hX hY hfix with
  | case1 swapped ρ 𝒳 𝒴 h𝒳 h𝒴 hX hY hfix _badPred 𝒳' hstep1 h𝒳' _h𝒳'_sub hfix' hdenseX =>
    intro hPre
    obtain ⟨γ, h1, h2, h3, h4, h5, h6⟩ := restoreLoop_case1_coupling hn hb hτ_tail swapped ρ h𝒳 h𝒴
      hX hY hfix z hz hPre (fun _ => Finset.mem_filter) h𝒳' hstep1.choose_spec.2.1 hdenseX hfix'
    exact ⟨γ, by simpa [PMF.pure_map, DecisionTree.eval_leaf] using h1, h2, h3, h4, h5, h6⟩
  | case2 swapped ρ 𝒳 𝒴 h𝒳 h𝒴 hX hY hfix badPred 𝒳' hstep1 h𝒳' h𝒳'_sub hfix' hdenseX
      pieces hpieces hlen piecePMF ih =>
    intro hPre
    have hcard_ge1 : 1 ≤ (freeCoords ρ).card := by
      refine Finset.card_pos.mpr ?_
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      exact hdenseX (hempty ▸ isDeltaDenseOn_empty' _)
    obtain ⟨γ₂, hγ₂_fst, hγ₂_snd, hγ₂_bad_le, hγ₂_supp, hγ₂_fib⟩ :=
      restoreLoop_case2_prefix_coupling hn hb hτ_tail swapped ρ h𝒳 h𝒴 hX hY hfix z hz hPre
        (fun _ => Finset.mem_filter) h𝒳' hstep1.choose_spec.2.1 hstep1.choose_spec.2.2 hfix'
        hpieces hlen
    rw [PMF.map_bind]
    refine restoreLoop_case2_combine hn hb hτ_tail swapped ρ 𝒳 𝒴 hcard_ge1 z hPre 𝒳' h𝒳' pieces
      hlen γ₂ hγ₂_fst hγ₂_snd hγ₂_bad_le hγ₂_supp hγ₂_fib _ ?_
    intro i hi
    have hnot_tail : ¬ tailProb pieces 𝒳' i < τ_tail := hi.1
    set z_I : (pieces[i]).coords → Bool := (pieces[i]).coords.restrict z
    have hnotbad : ∀ x ∈ 𝒳', ¬ IsEtaBadOn (0.9 / 2.01) (freeCoords ρ)
        (PMF.uniformOfFinset 𝒴 h𝒴) x := fun x hx => (Finset.mem_filter.mp hx).2
    set hp := restorePieceProps ρ h𝒳'_sub h𝒴 hY hfix hnotbad hpieces i z_I
    set ρ' := ρ.assign (pieces[i]).coords
      (fun j => if h : j ∈ (pieces[i]).coords then z_I ⟨j, h⟩ else false)
    set 𝒴' := 𝒴.filter (fun y =>
      ∀ j : (pieces[i]).coords,
        innerProdGadget b ((pieces[i]).assign j.1) (y j.1) = z_I j)
    have hz' : IsConsistent ρ' z := isConsistent_assign_restrict hz (pieces[i]).coords
    have hpre_eq : gadgetPreimage (pieces[i]).part 𝒴 z =
        gadgetPreimage (pieces[i]).part 𝒴' z :=
      gadgetPreimage_eq_filter_of_fixed (hpieces.fixed_on_coords i) z
    have h𝒴'_sub : 𝒴' ⊆ 𝒴 := Finset.filter_subset _ _
    have hpart_sub : (pieces[i]).part ⊆ 𝒳 := (hpieces.part_subset i).trans h𝒳'_sub
    have hPre_AB' : (gadgetPreimage (if !swapped then (pieces[i]).part else 𝒴')
        (if !swapped then 𝒴' else (pieces[i]).part) z).Nonempty := by
      have hne' : (gadgetPreimage (pieces[i]).part 𝒴' z).Nonempty := hpre_eq ▸ hi.2
      cases swapped
      · simpa using hne'
      · obtain ⟨⟨x, y⟩, hxy⟩ := hne'
        refine ⟨(y, x), ?_⟩; rw [mem_gadgetPreimage] at hxy ⊢
        refine ⟨hxy.2.1, hxy.1, ?_⟩
        rw [← hxy.2.2]; funext j; simp [gadgetN_apply, dotProduct_comm]
    let fiber₂_i : PMF (Pair n b) :=
      (PMF.uniformOfFinset (gadgetPreimage (pieces[i]).part 𝒴 z) hi.2).map (swapIf swapped)
    have hfib_eq_AB' : fiber₂_i =
        PMF.uniformOfFinset (gadgetPreimage (if !swapped then (pieces[i]).part else 𝒴')
          (if !swapped then 𝒴' else (pieces[i]).part) z) hPre_AB' := by
      dsimp only [fiber₂_i]
      have h1 : PMF.uniformOfFinset (gadgetPreimage (pieces[i]).part 𝒴 z) hi.2 =
          PMF.uniformOfFinset (gadgetPreimage (pieces[i]).part 𝒴' z) (hpre_eq ▸ hi.2) := by
        congr 1
      rw [h1]
      have h2 := uniformOfFinset_gadgetPreimage_map_swapIf swapped (pieces[i]).part 𝒴' z
        (hpre_eq ▸ hi.2) (by cases swapped <;> simpa using hPre_AB')
      cases swapped <;> simpa using h2
    by_cases hdenseY : IsDeltaDenseOn b 0.9 (freeCoords ρ') (PMF.uniformOfFinset 𝒴' hp.choose)
    · set st' : SimState n b := mkSimState (!swapped) ρ' 𝒴' (pieces[i]).part hp.choose
        (hpieces.part_nonempty i) hdenseY hp.choose_spec.2.1 hp.choose_spec.2.2.1
      have hst'_ρ : st'.ρ = ρ' := by cases swapped <;> rfl
      have hst'_𝒳 : st'.𝒳 = if !swapped then (pieces[i]).part else 𝒴' := by cases swapped <;> rfl
      have hst'_𝒴 : st'.𝒴 = if !swapped then 𝒴' else (pieces[i]).part := by cases swapped <;> rfl
      have hUeq : fiber₂_i = PMF.uniformOfFinset (gadgetPreimage st'.𝒳 st'.𝒴 z)
          (statePreimageNonempty hn hb st' z (hst'_ρ ▸ hz')) := by
        rw [hfib_eq_AB']; congr 1; rw [hst'_𝒳, hst'_𝒴]
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
        pure_state_coupling hn hb z st' (hst'_ρ ▸ hz') fiber₂_i hUeq
      refine ⟨fiber₂_i.map fun p => (false, some st', p), ?_, h2, ?_, h4, ?_, h6⟩
      · simp only [hnot_tail, ↓reduceDIte, bindTreePMF_map_eval, eval_graftQueryTree]
        split_ifs
        · rw [PMF.pure_map, DecisionTree.eval_leaf]; exact h1
        · contradiction
      · rw [h3]; positivity
      · intro st'' p hne
        have hst := h5 st'' p hne; subst st''
        refine ⟨hst'_ρ ▸ hz', ?_, ?_⟩
        · cases swapped
          · rw [hst'_𝒳]; simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, hpart_sub]
          · rw [hst'_𝒳]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, h𝒴'_sub]
        · cases swapped
          · rw [hst'_𝒴]; simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, h𝒴'_sub]
          · rw [hst'_𝒴]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpart_sub]
    · have hlt : (freeCoords ρ').card < (freeCoords ρ).card := hp.choose_spec.2.2.2 hdenseY
      have hle_sub : ((freeCoords ρ').card : ℝ) ≤ (((freeCoords ρ).card - 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_sub_one_of_lt hlt
      obtain ⟨κ, hκ_fst, hκ_snd, hκ_bad, hκ_none, hκ_sub, hκ_fib⟩ :=
        ih i z_I hdenseY hz' hPre_AB'
      refine ⟨κ, ?_, ?_, ?_, hκ_none, ?_, hκ_fib⟩
      · simp only [hnot_tail, ↓reduceDIte, bindTreePMF_map_eval, eval_graftQueryTree]
        split_ifs
        · contradiction
        · exact hκ_fst
      · change _ = fiber₂_i; rw [hfib_eq_AB']; exact hκ_snd
      · exact hκ_bad.trans (mul_le_mul_of_nonneg_right hle_sub (by positivity))
      · intro st' p hne
        obtain ⟨hz'', hxsub, hysub⟩ := hκ_sub st' p hne
        refine ⟨hz'', ?_, ?_⟩
        · cases swapped
          · exact hxsub.trans hpart_sub
          · exact hxsub.trans h𝒴'_sub
        · cases swapped
          · exact hysub.trans h𝒴'_sub
          · exact hysub.trans hpart_sub

/-! ### 2. Single-step coupling (`simStep_coupling`) and Lemma 15 (`lem_15_coupling_step`) -/

private theorem bitPMF_lt_le (bitPMF : PMF Bool) {τ_bit : ℝ}
    (hτ_nonneg : 0 ≤ τ_bit) (hτ_half : τ_bit ≤ 1 / 2) :
    (bitPMF.toOuterMeasure {bit | (bitPMF bit).toReal < τ_bit}).toReal ≤ τ_bit := by
  classical
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  have hsum1 : (bitPMF false).toReal + (bitPMF true).toReal = 1 := by
    have h := Cslib.Probability.PMF.sum_toReal bitPMF
    simpa [Fintype.sum_bool, add_comm] using h
  rw [Fintype.sum_bool]
  by_cases hf : (bitPMF false).toReal < τ_bit <;> by_cases ht : (bitPMF true).toReal < τ_bit
  · linarith
  · simp only [Set.mem_ofPred_eq, hf, ht, ↓reduceIte, zero_add]; linarith
  · simp only [Set.mem_ofPred_eq, hf, ht, ↓reduceIte, add_zero]; linarith
  · simp only [Set.mem_ofPred_eq, hf, ht, ↓reduceIte, add_zero]; exact hτ_nonneg

/-- Coupling for a single communication-bit step `simStep` (Section 4.2). -/
theorem simStep_coupling {n b : ℕ} (hn : 2 ≤ n)
    (hb : (40000 : ℝ) * Real.logb 2 n ≤ (b : ℝ))
    {τ_bit τ_tail : ℝ} (hτ_bit_half : τ_bit ≤ 1 / 2) (hτ_tail : 0 ≤ τ_tail)
    (hτ_bit : (2 : ℝ) ^ (-(0.46 : ℝ) * (b : ℝ)) ≤ τ_bit)
    (aliceSpeaks : Bool) (sendX : (Fin n → BitString b) → Bool)
    (sendY : (Fin n → BitString b) → Bool)
    (st : SimState n b) (z : Fin n → Bool) (hz : IsConsistent st.ρ z)
    (hPre : (gadgetPreimage st.𝒳 st.𝒴 z).Nonempty :=
      statePreimageNonempty hn hb st z hz) :
    ∃ γ : PMF (Bool × Option (Bool × SimState n b) × Pair n b),
      γ.map (fun ω => ω.2.1) =
        (simStep hn hb τ_bit τ_tail hτ_bit aliceSpeaks sendX sendY st).map (·.eval z) ∧
      γ.map (fun ω => ω.2.2) = PMF.uniformOfFinset (gadgetPreimage st.𝒳 st.𝒴 z) hPre ∧
      (γ.toOuterMeasure {ω | ω.1 = true}).toReal ≤
        (2 : ℝ) ^ (-((0.01 : ℝ) * b)) + τ_bit +
          (n : ℝ) * (3 * (2 : ℝ) ^ (-((0.01 : ℝ) * b)) + τ_tail) ∧
      (∀ p, γ (false, none, p) = 0) ∧
      (∀ bit st' p, γ (false, some (bit, st'), p) ≠ 0 →
        IsConsistent st'.ρ z ∧
        bit = (if aliceSpeaks then sendX p.1 else sendY p.2) ∧
        (if aliceSpeaks then ∀ x ∈ st'.𝒳, sendX x = bit else ∀ y ∈ st'.𝒴, sendY y = bit) ∧
        st'.𝒳 ⊆ st.𝒳 ∧ st'.𝒴 ⊆ st.𝒴) ∧
      (∀ bit st' (hz' : IsConsistent st'.ρ z) p, γ (false, some (bit, st'), p) =
        γ.toOuterMeasure {ω | ω.1 = false ∧ ω.2.1 = some (bit, st')} *
          PMF.uniformOfFinset (gadgetPreimage st'.𝒳 st'.𝒴 z)
            (statePreimageNonempty hn hb st' z hz') p) := by
  classical
  have hτ_bit_nonneg : 0 ≤ τ_bit := le_trans (by positivity) hτ_bit
  let speaker := if aliceSpeaks then st.𝒳 else st.𝒴
  let other := if aliceSpeaks then st.𝒴 else st.𝒳
  let hspeaker : speaker.Nonempty := if h : aliceSpeaks then by simpa [speaker, h] using st.h𝒳
    else by simpa [speaker, h] using st.h𝒴
  let hother : other.Nonempty := if h : aliceSpeaks then by simpa [other, h] using st.h𝒴
    else by simpa [other, h] using st.h𝒳
  let send := if aliceSpeaks then sendX else sendY
  let bitPMF : PMF Bool := (PMF.uniformOfFinset speaker hspeaker).map send
  let sendPair : Pair n b → Bool := fun p => if aliceSpeaks then sendX p.1 else sendY p.2
  let badBit : Bool → Prop := fun bit => (bitPMF bit).toReal < τ_bit
  obtain ⟨γ_bit, hbit_fst, hbit_snd, hbit_bad, hbit_supp, hbit_fib⟩ :=
    partition_maximal_coupling bitPMF (gadgetPreimage st.𝒳 st.𝒴 z) hPre sendPair badBit
  have hbit_bad_le : (γ_bit.toOuterMeasure {ω | ω.1 = true}).toReal ≤
      (2 : ℝ) ^ (-((0.01 : ℝ) * b)) + τ_bit := by
    have hfix_st : ∀ x ∈ st.𝒳, ∀ y ∈ st.𝒴, ∀ i ∈ fixCoords st.ρ, ∀ v : Bool,
        st.ρ i = some v → innerProdGadget b (x i) (y i) = v :=
      fun x hx y hy => st.hStruct.fixed_eq x
        ((Cslib.Probability.PMF.mem_support_uniformOfFinset_iff _ _).mpr hx) y
        ((Cslib.Probability.PMF.mem_support_uniformOfFinset_iff _ _).mpr hy)
    have hmarg := uniformMarginals_dist_le_rpow_of_sum_dense hn hb st.𝒳 st.𝒴 st.h𝒳 st.h𝒴 st.ρ
      (by norm_num) st.hStruct.X_dense st.hStruct.Y_dense hfix_st z hz hPre
    have hdist_le :
        dist bitPMF ((PMF.uniformOfFinset (gadgetPreimage st.𝒳 st.𝒴 z) hPre).map sendPair) ≤
          (2 : ℝ) ^ (-((0.01 : ℝ) * b)) := by
      cases aliceSpeaks
      · have hmap_eq : (PMF.uniformOfFinset (gadgetPreimage st.𝒳 st.𝒴 z) hPre).map sendPair =
            ((PMF.uniformOfFinset (gadgetPreimage st.𝒳 st.𝒴 z) hPre).map Prod.snd).map sendY := by
          rw [PMF.map_comp]; rfl
        have hbit_eq : bitPMF = (PMF.uniformOfFinset st.𝒴 st.h𝒴).map sendY := rfl
        rw [hmap_eq, hbit_eq]
        have hdp := Cslib.Probability.PMF.dist_map_le (PMF.uniformOfFinset st.𝒴 st.h𝒴)
          ((PMF.uniformOfFinset (gadgetPreimage st.𝒳 st.𝒴 z) hPre).map Prod.snd) sendY
        have hm := hmarg.2; rw [dist_comm] at hm; exact hdp.trans hm
      · have hmap_eq : (PMF.uniformOfFinset (gadgetPreimage st.𝒳 st.𝒴 z) hPre).map sendPair =
            ((PMF.uniformOfFinset (gadgetPreimage st.𝒳 st.𝒴 z) hPre).map Prod.fst).map sendX := by
          rw [PMF.map_comp]; rfl
        have hbit_eq : bitPMF = (PMF.uniformOfFinset st.𝒳 st.h𝒳).map sendX := rfl
        rw [hmap_eq, hbit_eq]
        have hdp := Cslib.Probability.PMF.dist_map_le (PMF.uniformOfFinset st.𝒳 st.h𝒳)
          ((PMF.uniformOfFinset (gadgetPreimage st.𝒳 st.𝒴 z) hPre).map Prod.fst) sendX
        have hm := hmarg.1; rw [dist_comm] at hm; exact hdp.trans hm
    have hlt_le : (bitPMF.toOuterMeasure {bit | badBit bit}).toReal ≤ τ_bit :=
      bitPMF_lt_le bitPMF hτ_bit_nonneg hτ_bit_half
    linarith
  let P_bit : Bool → Prop :=
    fun bit => ¬ badBit bit ∧
      ((gadgetPreimage st.𝒳 st.𝒴 z).filter fun p => sendPair p = bit).Nonempty
  let fib_bit : ∀ bit, P_bit bit → PMF (Pair n b) := fun bit hbit =>
    PMF.uniformOfFinset ((gadgetPreimage st.𝒳 st.𝒴 z).filter fun p => sendPair p = bit) hbit.2
  have hsp_dense : IsDeltaDenseOn b 0.9 (freeCoords st.ρ)
      (PMF.uniformOfFinset speaker hspeaker) := by
    cases aliceSpeaks
    · simpa [speaker] using st.hStruct.Y_dense
    · simpa [speaker] using st.hStruct.X_dense
  have hoth_dense : IsDeltaDenseOn b 0.9 (freeCoords st.ρ)
      (PMF.uniformOfFinset other hother) := by
    cases aliceSpeaks
    · simpa [other] using st.hStruct.X_dense
    · simpa [other] using st.hStruct.Y_dense
  let stepBranch : Bool → PMF (DecisionTree (Fin n) (Option (Bool × SimState n b))) := fun bit =>
    if hbit : (bitPMF bit).toReal < τ_bit then
      PMF.pure (.leaf none)
    else
      let hfb := filter_bit_nonempty_and_dense hτ_bit (freeCoords st.ρ) hspeaker hsp_dense send bit
        (not_lt.mp hbit)
      let speaker' := speaker.filter (fun s => send s = bit)
      let hfix' : ∀ x ∈ speaker', ∀ y ∈ other, ∀ i ∈ fixCoords st.ρ, ∀ v : Bool,
          st.ρ i = some v → innerProdGadget b (x i) (y i) = v := fun x hx y hy =>
        simStep_dir_hfix aliceSpeaks st x (Finset.mem_filter.mp hx).1 y hy
      (restoreLoop hn hb τ_tail (!aliceSpeaks) st.ρ speaker' other hfb.choose hother
        hfb.choose_spec hoth_dense hfix').map (DecisionTree.map (Option.map (bit, ·)))
  have hsimStep_def : simStep hn hb τ_bit τ_tail hτ_bit aliceSpeaks sendX sendY st =
      bitPMF.bind stepBranch := rfl
  rw [hsimStep_def, PMF.map_bind]
  have hκ_ex : ∀ bit (hbit : P_bit bit),
      ∃ κ : PMF (Bool × Option (Bool × SimState n b) × Pair n b),
        κ.map (fun ω => ω.2.1) = (stepBranch bit).map (·.eval z) ∧
        κ.map (fun ω => ω.2.2) = fib_bit bit hbit ∧
        (κ.toOuterMeasure {ω | ω.1 = true}).toReal ≤
          (n : ℝ) * (3 * (2 : ℝ) ^ (-((0.01 : ℝ) * b)) + τ_tail) ∧
        (∀ p, κ (false, none, p) = 0) ∧
        (∀ b' st' p, κ (false, some (b', st'), p) ≠ 0 →
          IsConsistent st'.ρ z ∧
          b' = (if aliceSpeaks then sendX p.1 else sendY p.2) ∧
          (if aliceSpeaks then ∀ x ∈ st'.𝒳, sendX x = b' else ∀ y ∈ st'.𝒴, sendY y = b') ∧
          st'.𝒳 ⊆ st.𝒳 ∧ st'.𝒴 ⊆ st.𝒴) ∧
        (∀ b' st' (hz' : IsConsistent st'.ρ z) p, κ (false, some (b', st'), p) =
          κ.toOuterMeasure {ω | ω.1 = false ∧ ω.2.1 = some (b', st')} *
            PMF.uniformOfFinset (gadgetPreimage st'.𝒳 st'.𝒴 z)
              (statePreimageNonempty hn hb st' z hz') p) := by
    intro bit hbit
    have hnot : ¬ (bitPMF bit).toReal < τ_bit := hbit.1
    set hfb := filter_bit_nonempty_and_dense hτ_bit (freeCoords st.ρ) hspeaker hsp_dense send bit
      (not_lt.mp hnot)
    set speaker' := speaker.filter (fun s => send s = bit)
    have hfix' : ∀ x ∈ speaker', ∀ y ∈ other, ∀ i ∈ fixCoords st.ρ, ∀ v : Bool,
        st.ρ i = some v → innerProdGadget b (x i) (y i) = v := fun x hx y hy =>
      simStep_dir_hfix aliceSpeaks st x (Finset.mem_filter.mp hx).1 y hy
    have hpre_eq :
        ((gadgetPreimage st.𝒳 st.𝒴 z).filter fun p => sendPair p = bit) =
          gadgetPreimage (if !aliceSpeaks then other else speaker')
            (if !aliceSpeaks then speaker' else other) z := by
      cases aliceSpeaks
      · ext ⟨x, y⟩
        simp only [Finset.mem_filter, mem_gadgetPreimage, sendPair, Bool.false_eq_true, ↓reduceIte,
          Bool.not_false, other, speaker', speaker, send]; tauto
      · ext ⟨x, y⟩
        simp only [Finset.mem_filter, mem_gadgetPreimage, sendPair, ↓reduceIte, Bool.not_true,
          Bool.false_eq_true, other, speaker', speaker, send]; tauto
    have hPre' : (gadgetPreimage (if !aliceSpeaks then other else speaker')
        (if !aliceSpeaks then speaker' else other) z).Nonempty := hpre_eq ▸ hbit.2
    obtain ⟨γ_loop, hloop_fst, hloop_snd, hloop_bad, hloop_none, hloop_sub, hloop_fib⟩ :=
      restoreLoop_coupling hn hb hτ_tail (!aliceSpeaks) st.ρ speaker' other hfb.choose hother
        hfb.choose_spec hoth_dense hfix' z hz hPre'
    let κ : PMF (Bool × Option (Bool × SimState n b) × Pair n b) :=
      γ_loop.map fun ω => (ω.1, ω.2.1.map (bit, ·), ω.2.2)
    have hκ_pt : ∀ b' st' p, κ (false, some (b', st'), p) =
        if b' = bit then γ_loop (false, some st', p) else 0 := by
      intro b' st' p
      by_cases hb' : b' = bit
      · subst b'
        simp only [↓reduceIte, κ, PMF.map_apply]
        rw [tsum_eq_single (false, some st', p)]
        · simp
        · intro ⟨fl, opt, q⟩ hne
          have heq : (false, some (bit, st'), p) ≠ (fl, opt.map (bit, ·), q) := by
            intro h
            have h1 : fl = false := (congrArg Prod.fst h).symm
            have h3 : q = p := (congrArg (fun w => w.2.2) h).symm
            have h2 : opt = some st' := by
              have hm := (congrArg (fun w => w.2.1) h).symm
              cases opt with
              | none => simp at hm
              | some s =>
                simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hm
                exact congrArg some hm.2
            exact hne (Prod.ext h1 (Prod.ext h2 h3))
          simp only [heq, ↓reduceIte]
      · simp only [hb', ↓reduceIte, κ, PMF.map_apply]
        exact tsum_eq_zero_iff.mpr fun ⟨fl, opt, q⟩ => by
          have heq : (false, some (b', st'), p) ≠ (fl, opt.map (bit, ·), q) := by
            intro h
            have hm := (congrArg (fun w => w.2.1) h).symm
            cases opt with
            | none => simp at hm
            | some s =>
              simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hm
              exact hb' hm.1.symm
          simp only [heq, ↓reduceIte]
    refine ⟨κ, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [stepBranch, hnot, ↓reduceDIte]
      have hcomp_eval :
          ((fun t : DecisionTree (Fin n) (Option (Bool × SimState n b)) => t.eval z) ∘
              DecisionTree.map (Option.map (bit, ·))) =
            (Option.map (bit, ·)) ∘ (fun t : DecisionTree (Fin n) (Option (SimState n b)) =>
              t.eval z) :=
        funext fun t => DecisionTree.eval_map (Option.map (bit, ·)) t z
      calc PMF.map (fun ω => ω.2.1) κ
          = PMF.map (Option.map (bit, ·)) (PMF.map (fun ω => ω.2.1) γ_loop) := by
              rw [PMF.map_comp, PMF.map_comp]; rfl
        _ = PMF.map (Option.map (bit, ·)) (PMF.map (fun x => x.eval z)
              (restoreLoop hn hb τ_tail (!aliceSpeaks) st.ρ speaker' other hfb.choose hother
                hfb.choose_spec hoth_dense hfix')) := by
              rw [hloop_fst]
        _ = PMF.map (fun t => t.eval z) (PMF.map (DecisionTree.map (Option.map (bit, ·)))
              (restoreLoop hn hb τ_tail (!aliceSpeaks) st.ρ speaker' other hfb.choose hother
                hfb.choose_spec hoth_dense hfix')) := by
              rw [PMF.map_comp, PMF.map_comp, hcomp_eval]
    · rw [PMF.map_comp]; change γ_loop.map (fun ω => ω.2.2) = fib_bit bit hbit
      rw [hloop_snd]; dsimp only [fib_bit]; congr 1; exact hpre_eq.symm
    · have hbad_eq : κ.toOuterMeasure {ω | ω.1 = true} = γ_loop.toOuterMeasure {ω | ω.1 =
      true} := by
        rw [PMF.toOuterMeasure_map_apply]; rfl
      rw [hbad_eq]
      have hfree_le : ((freeCoords st.ρ).card : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (Finset.card_le_univ (freeCoords st.ρ)).trans_eq (Fintype.card_fin n)
      exact hloop_bad.trans (mul_le_mul_of_nonneg_right hfree_le (by positivity))
    · intro p; rw [PMF.map_apply]
      refine tsum_eq_zero_iff.mpr fun ⟨fl, opt, q⟩ => ?_
      by_cases hfl : fl = false
      · subst fl; cases opt with
        | none => simp [hloop_none q]
        | some s => simp
      · simp [hfl]
    · intro b' st' p hne
      rw [hκ_pt b' st' p] at hne
      by_cases hb' : b' = bit
      · subst b'
        simp only [↓reduceIte] at hne
        obtain ⟨hz', hxsub, hysub⟩ := hloop_sub st' p hne
        have hp_mem : p ∈ gadgetPreimage st'.𝒳 st'.𝒴 z := by
          rw [hloop_fib st' hz' p, mul_ne_zero_iff] at hne
          by_contra hnotmem
          exact hne.2 (by simp [Cslib.Probability.PMF.uniformOfFinset_apply, hnotmem])
        rw [mem_gadgetPreimage] at hp_mem
        cases aliceSpeaks
        · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, other, speaker', speaker,
            send] at hxsub hysub
          have hsendY : ∀ y ∈ st'.𝒴, sendY y = bit :=
            fun y hy => (Finset.mem_filter.mp (hysub hy)).2
          exact ⟨hz', (hsendY p.2 hp_mem.2.1).symm, hsendY, hxsub,
            hysub.trans (Finset.filter_subset _ _)⟩
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, other, speaker', speaker,
            send] at hxsub hysub
          have hsendX : ∀ x ∈ st'.𝒳, sendX x = bit :=
            fun x hx => (Finset.mem_filter.mp (hxsub hx)).2
          exact ⟨hz', (hsendX p.1 hp_mem.1).symm, hsendX,
            hxsub.trans (Finset.filter_subset _ _), hysub⟩
      · simp [hb'] at hne
    · intro b' st' hz' p
      by_cases hb' : b' = bit
      · subst b'
        have hmul : ∀ q, κ (false, some (bit, st'), q) =
            γ_loop.toOuterMeasure {ω | ω.1 = false ∧ ω.2.1 = some st'} *
              PMF.uniformOfFinset (gadgetPreimage st'.𝒳 st'.𝒴 z)
                (statePreimageNonempty hn hb st' z hz') q := fun q => by
          rw [hκ_pt bit st' q]; simp only [↓reduceIte]; exact hloop_fib st' hz' q
        rw [fiberWeight_eq_of_mul κ (some (bit, st')) _ _ hmul]; exact hmul p
      · have h0 : ∀ q, κ (false, some (b', st'), q) = 0 := fun q => by
          rw [hκ_pt b' st' q]; simp only [hb', ↓reduceIte]
        rw [h0 p, fiberWeight_eq_tsum κ (some (b', st'))]; simp [h0]
  let κ : ∀ bit, P_bit bit → PMF (Bool × Option (Bool × SimState n b) × Pair n b) :=
    fun bit hbit => (hκ_ex bit hbit).choose
  obtain ⟨γ, hγ_fst, hγ_snd, hγ_bad, hγ_form⟩ :=
    coupleBind_exists γ_bit P_bit fib_bit hbit_supp hbit_fib _ (by positivity) κ
      (fun bit hbit => (hκ_ex bit hbit).choose_spec.1)
      (fun bit hbit => (hκ_ex bit hbit).choose_spec.2.1)
      (fun bit hbit => (hκ_ex bit hbit).choose_spec.2.2.1)
  let P_bs : Option (Bool × SimState n b) → Prop :=
    fun opt => match opt with | none => False | some (_, s) => IsConsistent s.ρ z
  let fib_bs : ∀ opt, P_bs opt → PMF (Pair n b) := fun opt hopt =>
    match opt, hopt with
    | some (_, s), hs =>
      PMF.uniformOfFinset (gadgetPreimage s.𝒳 s.𝒴 z) (statePreimageNonempty hn hb s z hs)
  obtain ⟨hγ_ne, _, hγ_uf⟩ := uniformFiber_of_tsum_formula hγ_form P_bs fib_bs
    (fun b₀ hb₀ opt q hne => by
      cases opt with
      | none => exact absurd ((hκ_ex b₀ hb₀).choose_spec.2.2.2.1 q) hne
      | some bs => exact ((hκ_ex b₀ hb₀).choose_spec.2.2.2.2.1 bs.1 bs.2 q hne).1)
    (fun b₀ hb₀ opt hopt q => by
      cases opt with
      | none => exact False.elim hopt
      | some bs => exact (hκ_ex b₀ hb₀).choose_spec.2.2.2.2.2 bs.1 bs.2 hopt q)
  refine ⟨γ, ?_, ?_, ?_, ?_, ?_, fun bit st' hz' p => hγ_uf (some (bit, st')) hz' p⟩
  · rw [hγ_fst, hbit_fst]
  · rw [hγ_snd, hbit_snd]
  · linarith
  · intro p; by_contra hne
    obtain ⟨b₀, hb₀, hκne⟩ := hγ_ne none p hne
    exact hκne ((hκ_ex b₀ hb₀).choose_spec.2.2.2.1 p)
  · intro bit st' p hne
    obtain ⟨b₀, hb₀, hκne⟩ := hγ_ne (some (bit, st')) p hne
    exact (hκ_ex b₀ hb₀).choose_spec.2.2.2.2.1 bit st' p hκne

/-- Lemma 15 (`lem:15`): Single-iteration coupling step at the paper's thresholds
`τ_bit = 1 / n²` and `τ_tail = 1 / n³`. Given any valid coupling `γ_t` up to iteration `t` whose
good event `ω.1 = false` has uniform fibers on `G⁻¹(z) ∩ (st.𝒳 × st.𝒴)`, there exists an extended
coupling `γ_{t+1}` for one `simStep` preserving the evolved simulation marginal and `(X', Y')`
marginal such that:
1. `Pr[E_{t+1}] ≤ Pr[E_t] + 6 / n²`, and
2. on `¬E_{t+1}`, the output is `some (bit, st')` with `IsConsistent st'.ρ z`, `bit` matching the
   speaker's message on `(X', Y')`, and uniform fibers on `G⁻¹(z) ∩ (st'.𝒳 × st'.𝒴)`. -/
theorem lem_15_coupling_step {n b : ℕ} (hn : 2 ≤ n)
    (hb : (40000 : ℝ) * Real.logb 2 n ≤ (b : ℝ))
    (aliceSpeaks : Bool) (sendX : (Fin n → BitString b) → Bool)
    (sendY : (Fin n → BitString b) → Bool)
    (z : Fin n → Bool)
    (γ_t : PMF (Bool × Option (SimState n b) × Pair n b))
    (hnone_t : ∀ p, γ_t (false, none, p) = 0)
    (hsupp_t : ∀ st p, γ_t (false, some st, p) ≠ 0 → IsConsistent st.ρ z)
    (hfib_t : ∀ st (hz : IsConsistent st.ρ z) p, γ_t (false, some st, p) =
      γ_t.toOuterMeasure {ω | ω.1 = false ∧ ω.2.1 = some st} *
        PMF.uniformOfFinset (gadgetPreimage st.𝒳 st.𝒴 z)
          (statePreimageNonempty hn hb st z hz) p) :
    ∃ γ_next : PMF (Bool × Option (Bool × SimState n b) × Pair n b),
      γ_next.map (fun ω => ω.2.1) =
        (γ_t.map (fun ω => ω.2.1)).bind (fun opt =>
          match opt with
          | none => PMF.pure none
          | some st =>
              (simStep hn hb (1 / (n : ℝ) ^ 2) (1 / (n : ℝ) ^ 3)
                (rpow_neg_046_mul_le_inv_sq hn hb) aliceSpeaks sendX sendY st).map (·.eval z)) ∧
      γ_next.map (fun ω => ω.2.2) = γ_t.map (fun ω => ω.2.2) ∧
      (γ_next.toOuterMeasure {ω | ω.1 = true}).toReal ≤
        (γ_t.toOuterMeasure {ω | ω.1 = true}).toReal + 6 / (n : ℝ) ^ 2 ∧
      (∀ p, γ_next (false, none, p) = 0) ∧
      (∀ bit st' p, γ_next (false, some (bit, st'), p) ≠ 0 →
        IsConsistent st'.ρ z ∧
        bit = (if aliceSpeaks then sendX p.1 else sendY p.2)) ∧
      (∀ bit st' (hz' : IsConsistent st'.ρ z) p, γ_next (false, some (bit, st'), p) =
        γ_next.toOuterMeasure {ω | ω.1 = false ∧ ω.2.1 = some (bit, st')} *
          PMF.uniformOfFinset (gadgetPreimage st'.𝒳 st'.𝒴 z)
            (statePreimageNonempty hn hb st' z hz') p) := by
  classical
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hτ_bit_half : (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hτ_tail : (0 : ℝ) ≤ 1 / (n : ℝ) ^ 3 := by positivity
  have hstep_num :
      (2 : ℝ) ^ (-((0.01 : ℝ) * b)) + 1 / (n : ℝ) ^ 2 +
        (n : ℝ) * (3 * (2 : ℝ) ^ (-((0.01 : ℝ) * b)) + 1 / (n : ℝ) ^ 3) ≤
          6 / (n : ℝ) ^ 2 := by
    have h001 := rpow_neg_001_mul_le_inv_cube hn hb
    have hinv_le : (1 : ℝ) / (n : ℝ) ^ 3 ≤ 1 / (n : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have hcancel : (n : ℝ) * (3 * (1 / (n : ℝ) ^ 3) + 1 / (n : ℝ) ^ 3) = 4 / (n : ℝ) ^ 2 := by
      have hn0 : (n : ℝ) ≠ 0 := by linarith
      field_simp; ring
    have hmul : (n : ℝ) * (3 * (2 : ℝ) ^ (-((0.01 : ℝ) * b)) + 1 / (n : ℝ) ^ 3) ≤
        (n : ℝ) * (3 * (1 / (n : ℝ) ^ 3) + 1 / (n : ℝ) ^ 3) := by gcongr
    have h6 : (1 : ℝ) / (n : ℝ) ^ 2 + 1 / (n : ℝ) ^ 2 + 4 / (n : ℝ) ^ 2 = 6 / (n : ℝ) ^ 2 := by
      ring
    linarith
  let P₁ : Option (SimState n b) → Prop :=
    fun opt => match opt with | none => False | some st => IsConsistent st.ρ z
  let fiber₁ : ∀ opt, P₁ opt → PMF (Pair n b) := fun opt hopt =>
    match opt, hopt with
    | some st, hst =>
      PMF.uniformOfFinset (gadgetPreimage st.𝒳 st.𝒴 z) (statePreimageNonempty hn hb st z hst)
  let μ₂ : Option (SimState n b) → PMF (Option (Bool × SimState n b)) := fun opt =>
    match opt with
    | none => PMF.pure none
    | some st =>
        (simStep hn hb (1 / (n : ℝ) ^ 2) (1 / (n : ℝ) ^ 3)
          (rpow_neg_046_mul_le_inv_sq hn hb) aliceSpeaks sendX sendY st).map (·.eval z)
  have hκ_ex : ∀ opt (hopt : P₁ opt),
      ∃ κ : PMF (Bool × Option (Bool × SimState n b) × Pair n b),
        κ.map (fun ω => ω.2.1) = μ₂ opt ∧
        κ.map (fun ω => ω.2.2) = fiber₁ opt hopt ∧
        (κ.toOuterMeasure {ω | ω.1 = true}).toReal ≤ 6 / (n : ℝ) ^ 2 ∧
        (∀ p, κ (false, none, p) = 0) ∧
        (∀ bit st' p, κ (false, some (bit, st'), p) ≠ 0 →
          IsConsistent st'.ρ z ∧ bit = (if aliceSpeaks then sendX p.1 else sendY p.2)) ∧
        (∀ bit st' (hz' : IsConsistent st'.ρ z) p, κ (false, some (bit, st'), p) =
          κ.toOuterMeasure {ω | ω.1 = false ∧ ω.2.1 = some (bit, st')} *
            PMF.uniformOfFinset (gadgetPreimage st'.𝒳 st'.𝒴 z)
              (statePreimageNonempty hn hb st' z hz') p) := by
    intro opt hopt
    cases opt with
    | none => exact False.elim hopt
    | some st =>
      obtain ⟨κ, h1, h2, h3, h4, h5, h6⟩ :=
        simStep_coupling hn hb hτ_bit_half hτ_tail (rpow_neg_046_mul_le_inv_sq hn hb)
          aliceSpeaks sendX sendY st z hopt
      exact ⟨κ, h1, h2, h3.trans hstep_num, h4,
        fun bit st' p hne => ⟨(h5 bit st' p hne).1, (h5 bit st' p hne).2.1⟩, h6⟩
  let κ : ∀ opt, P₁ opt → PMF (Bool × Option (Bool × SimState n b) × Pair n b) :=
    fun opt hopt => (hκ_ex opt hopt).choose
  obtain ⟨γ_next, hfst, hsnd, hbad, hform⟩ :=
    coupleBind_exists γ_t P₁ fiber₁
      (fun opt p hne => by
        cases opt with
        | none => exact absurd (hnone_t p) hne
        | some st => exact hsupp_t st p hne)
      (fun opt hopt p => by
        cases opt with
        | none => exact False.elim hopt
        | some st => exact hfib_t st hopt p)
      μ₂ (by positivity) κ (fun opt hopt => (hκ_ex opt hopt).choose_spec.1)
      (fun opt hopt => (hκ_ex opt hopt).choose_spec.2.1)
      (fun opt hopt => (hκ_ex opt hopt).choose_spec.2.2.1)
  let P₂ : Option (Bool × SimState n b) → Prop :=
    fun opt => match opt with | none => False | some (_, s) => IsConsistent s.ρ z
  let fiber₂ : ∀ opt, P₂ opt → PMF (Pair n b) := fun opt hopt =>
    match opt, hopt with
    | some (_, s), hs =>
      PMF.uniformOfFinset (gadgetPreimage s.𝒳 s.𝒴 z) (statePreimageNonempty hn hb s z hs)
  obtain ⟨hne_ex, _, huf⟩ := uniformFiber_of_tsum_formula hform P₂ fiber₂
    (fun opt hopt opt' q hne => by
      cases opt' with
      | none => exact absurd ((hκ_ex opt hopt).choose_spec.2.2.2.1 q) hne
      | some bs => exact ((hκ_ex opt hopt).choose_spec.2.2.2.2.1 bs.1 bs.2 q hne).1)
    (fun opt hopt opt' hopt' q => by
      cases opt' with
      | none => exact False.elim hopt'
      | some bs => exact (hκ_ex opt hopt).choose_spec.2.2.2.2.2 bs.1 bs.2 hopt' q)
  refine ⟨γ_next, hfst, hsnd, hbad, ?_, ?_, fun bit st' hz' p => huf (some (bit, st')) hz' p⟩
  · intro p; by_contra hne
    obtain ⟨opt, hopt, hκne⟩ := hne_ex none p hne
    exact hκne ((hκ_ex opt hopt).choose_spec.2.2.2.1 p)
  · intro bit st' p hne
    obtain ⟨opt, hopt, hκne⟩ := hne_ex (some (bit, st')) p hne
    exact (hκ_ex opt hopt).choose_spec.2.2.2.2.1 bit st' p hκne

/-- Explicit conditional uniformity corollary for Lemma 15: conditioned on `¬E_{t+1}` and the
simulation producing `(bit, st')` (whenever that event has positive mass), `(X', Y')` is distributed
uniformly on `G⁻¹(z) ∩ (st'.𝒳 × st'.𝒴)`. -/
theorem lem_15_conditional_uniform {n b : ℕ} (hn : 2 ≤ n)
    (hb : (40000 : ℝ) * Real.logb 2 n ≤ (b : ℝ))
    (z : Fin n → Bool)
    (γ_next : PMF (Bool × Option (Bool × SimState n b) × Pair n b))
    (hsupp : ∀ bit st' p, γ_next (false, some (bit, st'), p) ≠ 0 → IsConsistent st'.ρ z)
    (hfib : ∀ bit st' (hz' : IsConsistent st'.ρ z) p, γ_next (false, some (bit, st'), p) =
      γ_next.toOuterMeasure {ω | ω.1 = false ∧ ω.2.1 = some (bit, st')} *
        PMF.uniformOfFinset (gadgetPreimage st'.𝒳 st'.𝒴 z)
          (statePreimageNonempty hn hb st' z hz') p)
    (bit : Bool) (st' : SimState n b)
    (hpos : ∃ ω ∈ {ω : Bool × Option (Bool × SimState n b) × Pair n b |
      ω.1 = false ∧ ω.2.1 = some (bit, st')}, ω ∈ γ_next.support) :
    ∃ hz' : IsConsistent st'.ρ z,
      (γ_next.filter {ω | ω.1 = false ∧ ω.2.1 = some (bit, st')} hpos).map (fun ω => ω.2.2) =
        PMF.uniformOfFinset (gadgetPreimage st'.𝒳 st'.𝒴 z)
          (statePreimageNonempty hn hb st' z hz') := by
  have hz' : IsConsistent st'.ρ z := by
    obtain ⟨⟨fl, opt, p⟩, ⟨hfl, hopt⟩, hmem⟩ := hpos
    dsimp only at hfl hopt
    subst hfl; subst hopt
    exact hsupp bit st' p ((PMF.mem_support_iff γ_next _).mp hmem)
  exact ⟨hz', filter_map_snd_eq_of_uniformFiber γ_next (bit, st')
    (PMF.uniformOfFinset (gadgetPreimage st'.𝒳 st'.𝒴 z) (statePreimageNonempty hn hb st' z hz'))
    (hfib bit st' hz') hpos⟩

/-! ### 3. Full protocol coupling (`simTree_coupling`) and error bound (`simTree_errorProb_le`) -/

private theorem simTree_step_coupling {n b : ℕ} {O : Type*} (hn : 2 ≤ n)
    (hb : (40000 : ℝ) * Real.logb 2 n ≤ (b : ℝ))
    {τ_bit τ_tail : ℝ} (hτ_bit_half : τ_bit ≤ 1 / 2) (hτ_tail : 0 ≤ τ_tail)
    (hτ_bit : (2 : ℝ) ^ (-(0.46 : ℝ) * (b : ℝ)) ≤ τ_bit)
    (aliceSpeaks : Bool) (sendX sendY : (Fin n → BitString b) → Bool)
    (P p₀ p₁ : Communication.Protocol (Fin n → BitString b) (Fin n → BitString b) O)
    (st : SimState n b) (z : Fin n → Bool) (hz : IsConsistent st.ρ z)
    (hPre : (gadgetPreimage st.𝒳 st.𝒴 z).Nonempty)
    (hsim : simTree hn hb τ_bit τ_tail hτ_bit P st =
      (simStep hn hb τ_bit τ_tail hτ_bit aliceSpeaks sendX sendY st).bind fun t =>
        bindTreePMF t fun (bit, st') =>
          match bit with
          | false => simTree hn hb τ_bit τ_tail hτ_bit p₀ st'
          | true => simTree hn hb τ_bit τ_tail hτ_bit p₁ st')
    (hdepth : P.depth = max p₀.depth p₁.depth + 1)
    (hrun : ∀ (p : Pair n b) (bit : Bool),
      (if aliceSpeaks then sendX p.1 else sendY p.2) = bit →
      P.run p.1 p.2 = match bit with | false => p₀.run p.1 p.2 | true => p₁.run p.1 p.2)
    (ih₀ : ∀ (st' : SimState n b) (_hz' : IsConsistent st'.ρ z)
      (hPre' : (gadgetPreimage st'.𝒳 st'.𝒴 z).Nonempty),
      ∃ γ : PMF (Bool × Option O × Pair n b),
        γ.map (fun ω => ω.2.1) = (simTree hn hb τ_bit τ_tail hτ_bit p₀ st').map (·.eval z) ∧
        γ.map (fun ω => ω.2.2) = PMF.uniformOfFinset (gadgetPreimage st'.𝒳 st'.𝒴 z) hPre' ∧
        (γ.toOuterMeasure {ω | ω.1 = true}).toReal ≤
          (p₀.depth : ℝ) * ((2 : ℝ) ^ (-((0.01 : ℝ) * b)) + τ_bit +
            (n : ℝ) * (3 * (2 : ℝ) ^ (-((0.01 : ℝ) * b)) + τ_tail)) ∧
        (∀ opt p, γ (false, opt, p) ≠ 0 →
          opt = some (p₀.run p.1 p.2) ∧ p ∈ gadgetPreimage st'.𝒳 st'.𝒴 z))
    (ih₁ : ∀ (st' : SimState n b) (_hz' : IsConsistent st'.ρ z)
      (hPre' : (gadgetPreimage st'.𝒳 st'.𝒴 z).Nonempty),
      ∃ γ : PMF (Bool × Option O × Pair n b),
        γ.map (fun ω => ω.2.1) = (simTree hn hb τ_bit τ_tail hτ_bit p₁ st').map (·.eval z) ∧
        γ.map (fun ω => ω.2.2) = PMF.uniformOfFinset (gadgetPreimage st'.𝒳 st'.𝒴 z) hPre' ∧
        (γ.toOuterMeasure {ω | ω.1 = true}).toReal ≤
          (p₁.depth : ℝ) * ((2 : ℝ) ^ (-((0.01 : ℝ) * b)) + τ_bit +
            (n : ℝ) * (3 * (2 : ℝ) ^ (-((0.01 : ℝ) * b)) + τ_tail)) ∧
        (∀ opt p, γ (false, opt, p) ≠ 0 →
          opt = some (p₁.run p.1 p.2) ∧ p ∈ gadgetPreimage st'.𝒳 st'.𝒴 z)) :
    ∃ γ : PMF (Bool × Option O × Pair n b),
      γ.map (fun ω => ω.2.1) = (simTree hn hb τ_bit τ_tail hτ_bit P st).map (·.eval z) ∧
      γ.map (fun ω => ω.2.2) = PMF.uniformOfFinset (gadgetPreimage st.𝒳 st.𝒴 z) hPre ∧
      (γ.toOuterMeasure {ω | ω.1 = true}).toReal ≤
        (P.depth : ℝ) * ((2 : ℝ) ^ (-((0.01 : ℝ) * b)) + τ_bit +
          (n : ℝ) * (3 * (2 : ℝ) ^ (-((0.01 : ℝ) * b)) + τ_tail)) ∧
      (∀ opt p, γ (false, opt, p) ≠ 0 →
        opt = some (P.run p.1 p.2) ∧ p ∈ gadgetPreimage st.𝒳 st.𝒴 z) := by
  classical
  have hτ_bit_nonneg : 0 ≤ τ_bit := le_trans (by positivity) hτ_bit
  set ε_step : ℝ := (2 : ℝ) ^ (-((0.01 : ℝ) * b)) + τ_bit +
    (n : ℝ) * (3 * (2 : ℝ) ^ (-((0.01 : ℝ) * b)) + τ_tail)
  have hε_nonneg : 0 ≤ ε_step := by positivity
  obtain ⟨γ₁, h1_fst, h1_snd, h1_bad, h1_none, h1_inv, h1_fib⟩ :=
    simStep_coupling hn hb hτ_bit_half hτ_tail hτ_bit aliceSpeaks sendX sendY st z hz hPre
  have h1_bad' : (γ₁.toOuterMeasure {ω | ω.1 = true}).toReal ≤ ε_step := h1_bad
  let P₁ : Option (Bool × SimState n b) → Prop :=
    fun opt => match opt with
      | none => False
      | some (bit, st') => IsConsistent st'.ρ z ∧
          (if aliceSpeaks then ∀ x ∈ st'.𝒳, sendX x = bit else ∀ y ∈ st'.𝒴, sendY y = bit) ∧
          st'.𝒳 ⊆ st.𝒳 ∧ st'.𝒴 ⊆ st.𝒴
  let fiber₁ : ∀ opt, P₁ opt → PMF (Pair n b) := fun opt hopt =>
    match opt, hopt with
    | some (_, st'), h =>
      PMF.uniformOfFinset (gadgetPreimage st'.𝒳 st'.𝒴 z) (statePreimageNonempty hn hb st' z h.1)
  let μ₂ : Option (Bool × SimState n b) → PMF (Option O) := fun opt =>
    match opt with
    | none => PMF.pure none
    | some (bit, st') =>
        (match bit with
        | false => simTree hn hb τ_bit τ_tail hτ_bit p₀ st'
        | true => simTree hn hb τ_bit τ_tail hτ_bit p₁ st').map
          (fun t : DecisionTree (Fin n) (Option O) => t.eval z)
  have hκ_ex : ∀ opt (hopt : P₁ opt),
      ∃ κ : PMF (Bool × Option O × Pair n b),
        κ.map (fun ω => ω.2.1) = μ₂ opt ∧
        κ.map (fun ω => ω.2.2) = fiber₁ opt hopt ∧
        (κ.toOuterMeasure {ω | ω.1 = true}).toReal ≤ ((max p₀.depth p₁.depth : ℕ) : ℝ) * ε_step ∧
        (∀ o p, κ (false, o, p) ≠ 0 →
          o = some (P.run p.1 p.2) ∧ p ∈ gadgetPreimage st.𝒳 st.𝒴 z) := by
    intro opt hopt
    cases opt with
    | none => exact False.elim hopt
    | some bs =>
      rcases bs with ⟨bit, st'⟩
      rcases hopt with ⟨hz', hsend, hxsub, hysub⟩
      have hsend_p : ∀ p ∈ gadgetPreimage st'.𝒳 st'.𝒴 z,
          (if aliceSpeaks then sendX p.1 else sendY p.2) = bit := by
        intro p hp; rw [mem_gadgetPreimage] at hp
        cases aliceSpeaks
        · simp only [Bool.false_eq_true, ↓reduceIte] at hsend ⊢; exact hsend p.2 hp.2.1
        · simp only [↓reduceIte] at hsend ⊢; exact hsend p.1 hp.1
      cases bit with
      | false =>
        obtain ⟨κ, hκ1, hκ2, hκ3, hκ4⟩ := ih₀ st' hz' (statePreimageNonempty hn hb st' z hz')
        refine ⟨κ, hκ1, hκ2, ?_, ?_⟩
        · have hle : (p₀.depth : ℝ) ≤ ((max p₀.depth p₁.depth : ℕ) : ℝ) := by
            exact_mod_cast le_max_left p₀.depth p₁.depth
          exact hκ3.trans (mul_le_mul_of_nonneg_right hle hε_nonneg)
        · intro o p hne
          obtain ⟨ho, hp⟩ := hκ4 o p hne
          have hsp := hsend_p p hp; rw [mem_gadgetPreimage] at hp
          exact ⟨ho.trans (by rw [hrun p false hsp]),
            mem_gadgetPreimage.mpr ⟨hxsub hp.1, hysub hp.2.1, hp.2.2⟩⟩
      | true =>
        obtain ⟨κ, hκ1, hκ2, hκ3, hκ4⟩ := ih₁ st' hz' (statePreimageNonempty hn hb st' z hz')
        refine ⟨κ, hκ1, hκ2, ?_, ?_⟩
        · have hle : (p₁.depth : ℝ) ≤ ((max p₀.depth p₁.depth : ℕ) : ℝ) := by
            exact_mod_cast le_max_right p₀.depth p₁.depth
          exact hκ3.trans (mul_le_mul_of_nonneg_right hle hε_nonneg)
        · intro o p hne
          obtain ⟨ho, hp⟩ := hκ4 o p hne
          have hsp := hsend_p p hp; rw [mem_gadgetPreimage] at hp
          exact ⟨ho.trans (by rw [hrun p true hsp]),
            mem_gadgetPreimage.mpr ⟨hxsub hp.1, hysub hp.2.1, hp.2.2⟩⟩
  let κ : ∀ opt, P₁ opt → PMF (Bool × Option O × Pair n b) :=
    fun opt hopt => (hκ_ex opt hopt).choose
  obtain ⟨γ, hγ_fst, hγ_snd, hγ_bad, hγ_form⟩ :=
    coupleBind_exists γ₁ P₁ fiber₁
      (fun opt p hne => by
        cases opt with
        | none => exact absurd (h1_none p) hne
        | some bs =>
          have h := h1_inv bs.1 bs.2 p hne
          exact ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩)
      (fun opt hopt p => by
        cases opt with
        | none => exact False.elim hopt
        | some bs => exact h1_fib bs.1 bs.2 hopt.1 p)
      μ₂ (by positivity) κ (fun opt hopt => (hκ_ex opt hopt).choose_spec.1)
      (fun opt hopt => (hκ_ex opt hopt).choose_spec.2.1)
      (fun opt hopt => (hκ_ex opt hopt).choose_spec.2.2.1)
  refine ⟨γ, ?_, ?_, ?_, ?_⟩
  · rw [hγ_fst, h1_fst, hsim, PMF.map_bind, PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun t => ?_)
    rw [bindTreePMF_map_eval]
    change μ₂ (t.eval z) = _
    cases t.eval z with
    | none => rfl
    | some bs => rcases bs with ⟨bit, st'⟩; cases bit <;> rfl
  · rw [hγ_snd, h1_snd]
  · rw [hdepth, Nat.cast_add, Nat.cast_one]; linarith
  · intro o p hne
    rw [hγ_form o p] at hne
    have hex : ∃ opt : Option (Bool × SimState n b), (if hopt : P₁ opt then
        γ₁.toOuterMeasure {ω | ω.1 = false ∧ ω.2.1 = opt} * κ opt hopt (false, o, p)
      else 0) ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (tsum_eq_zero_iff.mpr hall)
    obtain ⟨opt, hopt_ne⟩ := hex
    by_cases hopt : P₁ opt
    · simp only [hopt, ↓reduceDIte, mul_ne_zero_iff] at hopt_ne
      exact (hκ_ex opt hopt).choose_spec.2.2.2 o p hopt_ne.2
    · simp [hopt] at hopt_ne

/-- Coupling the full protocol simulation `simTree` evaluated at `z` with the uniform distribution
on `G⁻¹(z) ∩ (st.𝒳 × st.𝒴)`, losing at most `P.depth · ε_step` in bad-event probability and
matching `P.run X' Y'` on the good event `ω.1 = false`. -/
theorem simTree_coupling {n b : ℕ} {O : Type*} (hn : 2 ≤ n)
    (hb : (40000 : ℝ) * Real.logb 2 n ≤ (b : ℝ))
    {τ_bit τ_tail : ℝ} (hτ_bit_half : τ_bit ≤ 1 / 2) (hτ_tail : 0 ≤ τ_tail)
    (hτ_bit : (2 : ℝ) ^ (-(0.46 : ℝ) * (b : ℝ)) ≤ τ_bit)
    (P : Communication.Protocol (Fin n → BitString b) (Fin n → BitString b) O)
    (st : SimState n b) (z : Fin n → Bool) (hz : IsConsistent st.ρ z)
    (hPre : (gadgetPreimage st.𝒳 st.𝒴 z).Nonempty :=
      statePreimageNonempty hn hb st z hz) :
    ∃ γ : PMF (Bool × Option O × Pair n b),
      γ.map (fun ω => ω.2.1) =
        (simTree hn hb τ_bit τ_tail hτ_bit P st).map (·.eval z) ∧
      γ.map (fun ω => ω.2.2) = PMF.uniformOfFinset (gadgetPreimage st.𝒳 st.𝒴 z) hPre ∧
      (γ.toOuterMeasure {ω | ω.1 = true}).toReal ≤
        (P.depth : ℝ) * ((2 : ℝ) ^ (-((0.01 : ℝ) * b)) + τ_bit +
          (n : ℝ) * (3 * (2 : ℝ) ^ (-((0.01 : ℝ) * b)) + τ_tail)) ∧
      (∀ opt p, γ (false, opt, p) ≠ 0 →
        opt = some (P.run p.1 p.2) ∧ p ∈ gadgetPreimage st.𝒳 st.𝒴 z) := by
  classical
  induction P generalizing st with
  | output o =>
    set U := PMF.uniformOfFinset (gadgetPreimage st.𝒳 st.𝒴 z) hPre
    let γ : PMF (Bool × Option O × Pair n b) := U.map fun p => (false, some o, p)
    refine ⟨γ, ?_, ?_, ?_, ?_⟩
    · rw [simTree_output, PMF.pure_map, DecisionTree.eval_leaf, PMF.map_comp]
      exact PMF.map_const U (some o)
    · rw [PMF.map_comp]; exact PMF.map_id U
    · rw [PMF.toOuterMeasure_map_apply]
      have hempty : (fun p : Pair n b => (false, some o, p)) ⁻¹' {ω | ω.1 = true} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun _ => by simp
      rw [hempty, MeasureTheory.measure_empty, ENNReal.toReal_zero,
        Communication.Protocol.depth_output, Nat.cast_zero, zero_mul]
    · intro opt p hne
      by_contra hnot
      apply hne
      rw [PMF.map_apply]
      refine tsum_eq_zero_iff.mpr fun q => ?_
      split_ifs with heq
      · have hopt : opt = some o := congrArg (fun w => w.2.1) heq
        have hpq : p = q := congrArg (fun w => w.2.2) heq
        subst hpq
        by_cases hmem : p ∈ gadgetPreimage st.𝒳 st.𝒴 z
        · exact False.elim
            (hnot ⟨hopt.trans (by simp [Communication.Protocol.run_output]), hmem⟩)
        · simp [U, Cslib.Probability.PMF.uniformOfFinset_apply, hmem]
      · rfl
  | alice sendX p₀ p₁ ih₀ ih₁ =>
    exact simTree_step_coupling hn hb hτ_bit_half hτ_tail hτ_bit true sendX (fun _ => false)
      (.alice sendX p₀ p₁) p₀ p₁ st z hz hPre
      (simTree_alice hn hb τ_bit τ_tail hτ_bit sendX p₀ p₁ st)
      (Communication.Protocol.depth_alice sendX p₀ p₁)
      (fun p bit hb' => by
        simp only [↓reduceIte] at hb'
        rw [Communication.Protocol.run_alice, hb']; cases bit <;> rfl)
      ih₀ ih₁
  | bob sendY p₀ p₁ ih₀ ih₁ =>
    exact simTree_step_coupling hn hb hτ_bit_half hτ_tail hτ_bit false (fun _ => false) sendY
      (.bob sendY p₀ p₁) p₀ p₁ st z hz hPre
      (simTree_bob hn hb τ_bit τ_tail hτ_bit sendY p₀ p₁ st)
      (Communication.Protocol.depth_bob sendY p₀ p₁)
      (fun p bit hb' => by
        simp only [Bool.false_eq_true, ↓reduceIte] at hb'
        rw [Communication.Protocol.run_bob, hb']; cases bit <;> rfl)
      ih₀ ih₁

/-- Distributional error bound for `simTree` starting from `initState n b` on input `z`. -/
theorem simTree_errorProb_le {n b : ℕ} {O : Type*} (hn : 2 ≤ n)
    (hb : (40000 : ℝ) * Real.logb 2 n ≤ (b : ℝ))
    {τ_bit τ_tail : ℝ} (hτ_bit_half : τ_bit ≤ 1 / 2) (hτ_tail : 0 ≤ τ_tail)
    (hτ_bit : (2 : ℝ) ^ (-(0.46 : ℝ) * (b : ℝ)) ≤ τ_bit)
    (S : SearchProblem n O)
    (P : Communication.Protocol (Fin n → BitString b) (Fin n → BitString b) O)
    (z : Fin n → Bool)
    (hPre : (gadgetPreimage Finset.univ Finset.univ z).Nonempty :=
      statePreimageNonempty hn hb (initState n b) z
        (isConsistent_iff.mpr fun _ _ h => by simp at h)) :
    (((simTree hn hb τ_bit τ_tail hτ_bit P (initState n b)).map (·.eval z)).toOuterMeasure
      {opt | match opt with | none => True | some o => ¬ S z o}).toReal ≤
        P.distributionalError
          (PMF.uniformOfFinset (gadgetPreimage Finset.univ Finset.univ z) hPre)
          (composeGadget S) +
        (P.depth : ℝ) * ((2 : ℝ) ^ (-((0.01 : ℝ) * b)) + τ_bit +
          (n : ℝ) * (3 * (2 : ℝ) ^ (-((0.01 : ℝ) * b)) + τ_tail)) := by
  have hz : IsConsistent (initState n b).ρ z := isConsistent_iff.mpr fun _ _ h => by simp at h
  obtain ⟨γ, hfst, hsnd, hbad, hgood⟩ :=
    simTree_coupling hn hb hτ_bit_half hτ_tail hτ_bit P (initState n b) z hz hPre
  set ErrSim : Set (Option O) := {opt | match opt with | none => True | some o => ¬ S z o}
  set ErrP : Set (Pair n b) := {p | ¬ composeGadget S p.1 p.2 (P.run p.1 p.2)}
  have hle_enn :
      γ.toOuterMeasure {ω | ω.2.1 ∈ ErrSim} ≤
        γ.toOuterMeasure ({ω | ω.2.2 ∈ ErrP} ∪ {ω | ω.1 = true}) := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
    refine tsum_le_tsum fun ω => ?_
    by_cases hmem : ω.2.1 ∈ ErrSim
    · rw [Set.indicator_of_mem (show ω ∈ {ω | ω.2.1 ∈ ErrSim} from hmem)]
      by_cases h0 : γ ω = 0
      · rw [h0]; exact bot_le
      · rcases ω with ⟨flag, opt, p⟩
        cases flag with
        | true =>
          rw [Set.indicator_of_mem
            (show (true, opt, p) ∈ {ω | ω.2.2 ∈ ErrP} ∪ {ω | ω.1 = true} from Or.inr rfl)]
        | false =>
          obtain ⟨hopt, hp⟩ := hgood opt p h0
          rw [mem_gadgetPreimage] at hp
          have hnotS : ¬ S z (P.run p.1 p.2) := by simpa [ErrSim, hopt] using hmem
          have hmemP : p ∈ ErrP := fun h => hnotS (hp.2.2 ▸ h)
          rw [Set.indicator_of_mem
            (show (false, opt, p) ∈ {ω | ω.2.2 ∈ ErrP} ∪ {ω | ω.1 = true} from Or.inl hmemP)]
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | ω.2.1 ∈ ErrSim} from hmem)]; exact bot_le
  have hsim_eq :
      ((simTree hn hb τ_bit τ_tail hτ_bit P (initState n b)).map (·.eval z)).toOuterMeasure
        ErrSim = γ.toOuterMeasure {ω | ω.2.1 ∈ ErrSim} := by
    rw [← hfst, PMF.toOuterMeasure_map_apply]; rfl
  have hP_eq :
      P.distributionalError
          (PMF.uniformOfFinset (gadgetPreimage Finset.univ Finset.univ z) hPre)
          (composeGadget S) =
        (γ.toOuterMeasure {ω | ω.2.2 ∈ ErrP}).toReal := by
    have hsnd' : γ.map (fun ω => ω.2.2) =
        PMF.uniformOfFinset (gadgetPreimage Finset.univ Finset.univ z) hPre := hsnd
    rw [← hsnd', Communication.Protocol.distributionalError, Cslib.Probability.PMF.errorProb,
      PMF.toOuterMeasure_map_apply]
    rfl
  rw [hsim_eq, hP_eq]
  have hne := Cslib.Probability.PMF.toOuterMeasure_ne_top γ
    ({ω | ω.2.2 ∈ ErrP} ∪ {ω | ω.1 = true})
  calc (γ.toOuterMeasure {ω | ω.2.1 ∈ ErrSim}).toReal
      ≤ (γ.toOuterMeasure ({ω | ω.2.2 ∈ ErrP} ∪ {ω | ω.1 = true})).toReal :=
        ENNReal.toReal_mono hne hle_enn
    _ ≤ (γ.toOuterMeasure {ω | ω.2.2 ∈ ErrP}).toReal +
          (γ.toOuterMeasure {ω | ω.1 = true}).toReal :=
        toOuterMeasure_union_toReal_le γ _ _
    _ ≤ (γ.toOuterMeasure {ω | ω.2.2 ∈ ErrP}).toReal +
          (P.depth : ℝ) * ((2 : ℝ) ^ (-((0.01 : ℝ) * b)) + τ_bit +
            (n : ℝ) * (3 * (2 : ℝ) ^ (-((0.01 : ℝ) * b)) + τ_tail)) := by
        gcongr

end Papers.lipics_icalp_2019_35

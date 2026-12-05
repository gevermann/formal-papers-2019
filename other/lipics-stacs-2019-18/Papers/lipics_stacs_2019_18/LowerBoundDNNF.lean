module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florent Capelli and Stefan Mengel, "Tractable
   QBF by Knowledge Compilation", lipics-stacs-2019-18, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2019.18. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.NNF.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.lipics_stacs_2019_18.OBDD
public import Papers.lipics_stacs_2019_18.Preliminaries

import CslibFrontier.Computability.Circuit.NNF.Rectangle
import CslibFrontier.Foundations.Combinatorics.Expander.Existence
import CslibFrontier.Foundations.Combinatorics.Expander.Power
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.lipics_stacs_2019_18.ExpanderCycleSpace

/-!
# Necessity of Complete OBDD Width (Lemma 13)

This module formalizes **Lemma 13** of `lipics-stacs-2019-18`: for every `n`, there exists a
non-complete OBDD (`WeakOBDD`) `D` in `O(n)` variables of `weakWidth ≤ 3` and a set `Z` of
selector variables such that every decomposable NNF (`Cslib.Circuits.NNF` with `IsDecomposable`)
computing `¬ ∃ Z D` has size `2 ^ Ω(n)`.

The proof is completely unconditional under standard Lean axioms:
1. `cnfToWeakOBDD`: given any CNF `φ` whose clauses have strictly increasing variable indices and
   where each variable occurs in at most `w` clauses, constructs a `WeakOBDD` of
   `weakWidth ≤ max 1 w` computing `F'(z, x)` with `∀ z, F'(z, x) ↔ φ.eval x` (including the
   terminal all-true branch `⋀ z_j` matching Figure 5 of the paper).
2. Binary cycle-space rank bounds and expander component estimates (`ExpanderCycleSpace`) give a
   `2 ^ (n / 51)` balanced-rectangle lower bound for the variable-split Tseitin CNF of a constant-
   degree `RotationMap` spectral expander (`G.spectralExpansion ≤ 1 / 200`), in which every
   variable appears in at most `3` clauses.
3. Combining with `Cslib.Circuits.NNF.exists_isCover` yields **Lemma 13**
   (`lemma13_weakWidth_obdd_dnnf_lowerBound`).
-/

public section

namespace Papers.lipics_stacs_2019_18

open Cslib Cslib.Logic.PL Cslib.Circuits Cslib.Communication.MultiPartition Cslib.RotationMap

/-! ### Section 1: Weak-Width OBDD from Bounded-Occurrence CNF -/

section CNFToWeakOBDD

/-- A CNF over `Fin V` is `StrictSorted` if each clause lists literals in strictly increasing
variable order (hence with no duplicate variables). -/
def CNF.StrictSorted {V : ℕ} (φ : CNF (Fin V)) : Prop :=
  ∀ cl ∈ φ, (cl.map Prod.fst).Pairwise (· < ·)

/-- Number of clauses of `φ` in which variable `v` occurs. -/
def CNF.varOccurrences {V : ℕ} (φ : CNF (Fin V)) (v : Fin V) : ℕ :=
  (Finset.univ.filter fun i : Fin φ.length => ∃ b : Bool, (v, b) ∈ φ[i]).card

private abbrev CNFNode {V : ℕ} (φ : CNF (Fin V)) : Type :=
  Fin φ.length ⊕ (Σ i : Fin φ.length, Fin φ[i].length)

private noncomputable def cnfENode {V : ℕ} (φ : CNF (Fin V)) :
    CNFNode φ ≃ Fin (Fintype.card (CNFNode φ)) :=
  Fintype.equivFin (CNFNode φ)

/-- Builds a `WeakOBDD` over `Fin φ.length ⊕ Fin V` (selector variables `z` followed by formula
variables `x`) computing `(⋁_i (¬z_i ∧ (⋀_{j<i} z_j) ∧ C_i(x))) ∨ (⋀_j z_j)`, matching Figure 5
of `lipics-stacs-2019-18`. -/
noncomputable def cnfToWeakOBDD {V : ℕ} (φ : CNF (Fin V)) (hsort : CNF.StrictSorted φ) :
    WeakOBDD (Fin φ.length ⊕ Fin V) where
  len := φ.length + V
  ord := finSumFinEquiv.symm.toEmbedding
  nodes := Fintype.card (CNFNode φ)
  start := if h : 0 < φ.length then .inl (cnfENode φ (.inl ⟨0, h⟩)) else .inr true
  nodeVar u :=
    match (cnfENode φ).symm u with
    | .inl i => finSumFinEquiv (.inl i)
    | .inr ⟨i, q⟩ => finSumFinEquiv (.inr φ[i][q].1)
  child u b :=
    match (cnfENode φ).symm u, b with
    | .inl i, true =>
        if h : i.val + 1 < φ.length then .inl (cnfENode φ (.inl ⟨i.val + 1, h⟩)) else .inr true
    | .inl i, false =>
        if h : 0 < φ[i].length then .inl (cnfENode φ (.inr ⟨i, ⟨0, h⟩⟩)) else .inr false
    | .inr ⟨i, q⟩, b =>
        if b = φ[i][q].2 then .inr true
        else if h : q.val + 1 < φ[i].length then .inl (cnfENode φ (.inr ⟨i, ⟨q.val + 1, h⟩⟩))
        else .inr false
  acyclic u b v h := by
    cases hu : (cnfENode φ).symm u with
    | inl i =>
      cases b
      · rw [hu] at h; dsimp only at h
        by_cases h0 : 0 < φ[i].length
        · rw [dite_eq_left h0] at h
          have hv : (cnfENode φ).symm v = .inr ⟨i, ⟨0, h0⟩⟩ := by
            have := Sum.inl.inj h; subst this; exact (cnfENode φ).symm_apply_apply _
          simp only [hv, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
            Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
          omega
        · rw [dite_eq_right h0] at h; cases h
      · rw [hu] at h; dsimp only at h
        by_cases h1 : i.val + 1 < φ.length
        · rw [dite_eq_left h1] at h
          have hv : (cnfENode φ).symm v = .inl ⟨i.val + 1, h1⟩ := by
            have := Sum.inl.inj h; subst this; exact (cnfENode φ).symm_apply_apply _
          simp only [hv, finSumFinEquiv_apply_left, Fin.lt_def, Fin.val_castAdd]
          omega
        · rw [dite_eq_right h1] at h; cases h
    | inr iq =>
      rcases iq with ⟨i, q⟩
      rw [hu] at h; dsimp only at h
      by_cases hb : b = φ[i][q].2
      · rw [ite_eq_left hb] at h; cases h
      · rw [ite_eq_right hb] at h
        by_cases hq : q.val + 1 < φ[i].length
        · rw [dite_eq_left hq] at h
          have hv : (cnfENode φ).symm v = .inr ⟨i, ⟨q.val + 1, hq⟩⟩ := by
            have := Sum.inl.inj h; subst this; exact (cnfENode φ).symm_apply_apply _
          simp only [hv, finSumFinEquiv_apply_right, Fin.lt_def, Fin.val_natAdd]
          have hpw := List.pairwise_iff_getElem.mp (hsort φ[i] (List.getElem_mem i.2))
          have hlt := hpw q.val (q.val + 1) (by simp) (by simpa using hq) (by omega)
          simp only [List.getElem_map] at hlt
          exact Nat.add_lt_add_left hlt φ.length
        · rw [dite_eq_right hq] at h; cases h

private noncomputable def cnfNodeEquiv {V : ℕ} (φ : CNF (Fin V)) (hsort : CNF.StrictSorted φ) :
    CNFNode φ ≃ Fin (cnfToWeakOBDD φ hsort).nodes :=
  cnfENode φ

private theorem cnfToWeakOBDD_ord_nodeVar_inl {V : ℕ} (φ : CNF (Fin V)) (hsort : CNF.StrictSorted φ)
    (i : Fin φ.length) :
    (cnfToWeakOBDD φ hsort).ord ((cnfToWeakOBDD φ hsort).nodeVar (cnfNodeEquiv φ hsort (.inl i))) =
      .inl i := by
  unfold cnfToWeakOBDD cnfNodeEquiv; dsimp only
  rw [(cnfENode φ).symm_apply_apply]; exact finSumFinEquiv.symm_apply_apply _

private theorem cnfToWeakOBDD_ord_nodeVar_inr {V : ℕ} (φ : CNF (Fin V)) (hsort : CNF.StrictSorted φ)
    (i : Fin φ.length) (q : Fin φ[i].length) :
    (cnfToWeakOBDD φ hsort).ord
        ((cnfToWeakOBDD φ hsort).nodeVar (cnfNodeEquiv φ hsort (.inr ⟨i, q⟩))) =
      .inr φ[i][q].1 := by
  unfold cnfToWeakOBDD cnfNodeEquiv; dsimp only
  rw [(cnfENode φ).symm_apply_apply]; exact finSumFinEquiv.symm_apply_apply _

private theorem cnfToWeakOBDD_child_inl {V : ℕ} (φ : CNF (Fin V)) (hsort : CNF.StrictSorted φ)
    (i : Fin φ.length) (b : Bool) :
    (cnfToWeakOBDD φ hsort).child (cnfNodeEquiv φ hsort (.inl i)) b =
      if b then
        if h : i.val + 1 < φ.length then .inl (cnfNodeEquiv φ hsort (.inl ⟨i.val + 1, h⟩))
        else .inr true
      else
        if h : 0 < φ[i].length then .inl (cnfNodeEquiv φ hsort (.inr ⟨i, ⟨0, h⟩⟩))
        else .inr false := by
  unfold cnfToWeakOBDD cnfNodeEquiv; dsimp only
  rw [(cnfENode φ).symm_apply_apply]; cases b <;> rfl

private theorem cnfToWeakOBDD_child_inr {V : ℕ} (φ : CNF (Fin V)) (hsort : CNF.StrictSorted φ)
    (i : Fin φ.length) (q : Fin φ[i].length) (b : Bool) :
    (cnfToWeakOBDD φ hsort).child (cnfNodeEquiv φ hsort (.inr ⟨i, q⟩)) b =
      if b = φ[i][q].2 then .inr true
      else if h : q.val + 1 < φ[i].length then
        .inl (cnfNodeEquiv φ hsort (.inr ⟨i, ⟨q.val + 1, h⟩⟩))
      else .inr false := by
  unfold cnfToWeakOBDD cnfNodeEquiv; dsimp only
  rw [(cnfENode φ).symm_apply_apply]

/-- Weak width of `cnfToWeakOBDD φ` is at most `max 1 w` when every variable appears in at most
`w` clauses of `φ`. -/
theorem weakWidth_cnfToWeakOBDD_le {V : ℕ} (φ : CNF (Fin V)) (hsort : CNF.StrictSorted φ)
    {w : ℕ} (hocc : ∀ v : Fin V, CNF.varOccurrences φ v ≤ w) :
    (cnfToWeakOBDD φ hsort).weakWidth ≤ max 1 w := by
  classical
  rw [WeakOBDD.weakWidth_eq]
  rw [Finset.sup_le_iff]
  intro idx _
  rw [WeakOBDD.layerCount_eq]
  let eNode := cnfNodeEquiv φ hsort
  have hnv_inl : ∀ (u : Fin (cnfToWeakOBDD φ hsort).nodes) (j : Fin φ.length),
      eNode.symm u = .inl j →
        (cnfToWeakOBDD φ hsort).ord ((cnfToWeakOBDD φ hsort).nodeVar u) = .inl j := by
    intro u j hj
    have hu : u = eNode (.inl j) := (eNode.apply_symm_apply u).symm.trans (congrArg eNode hj)
    rw [hu]; exact cnfToWeakOBDD_ord_nodeVar_inl φ hsort j
  have hnv_inr : ∀ (u : Fin (cnfToWeakOBDD φ hsort).nodes) (i : Fin φ.length) (q : Fin φ[i].length),
      eNode.symm u = .inr ⟨i, q⟩ →
        (cnfToWeakOBDD φ hsort).ord ((cnfToWeakOBDD φ hsort).nodeVar u) = .inr φ[i][q].1 := by
    intro u i q hq
    have hu : u = eNode (.inr ⟨i, q⟩) := (eNode.apply_symm_apply u).symm.trans (congrArg eNode hq)
    rw [hu]; exact cnfToWeakOBDD_ord_nodeVar_inr φ hsort i q
  cases hidx : (cnfToWeakOBDD φ hsort).ord idx with
  | inl i =>
    have hsub : (Finset.univ.filter fun u => (cnfToWeakOBDD φ hsort).nodeVar u = idx) ⊆
        {eNode (.inl i)} := by
      intro u hu
      rw [Finset.mem_singleton]
      have hvar : (cnfToWeakOBDD φ hsort).ord ((cnfToWeakOBDD φ hsort).nodeVar u) = .inl i :=
        (congrArg (cnfToWeakOBDD φ hsort).ord (Finset.mem_filter.mp hu).2).trans hidx
      cases he : eNode.symm u with
      | inl j =>
        have hj : j = i := Sum.inl.inj ((hnv_inl u j he).symm.trans hvar)
        subst hj; exact (eNode.apply_symm_apply u).symm.trans (congrArg eNode he)
      | inr jq =>
        exact absurd ((hnv_inr u jq.1 jq.2 he).symm.trans hvar) (by simp)
    exact (Finset.card_le_card hsub).trans (by rw [Finset.card_singleton]; exact le_max_left 1 w)
  | inr v =>
    let S := Finset.univ.filter fun u => (cnfToWeakOBDD φ hsort).nodeVar u = idx
    let T := Finset.univ.filter fun i : Fin φ.length => ∃ b : Bool, (v, b) ∈ φ[i]
    have hcard : S.card ≤ T.card := by
      refine Finset.card_le_card_of_injOn
        (fun u => match eNode.symm u with | .inl i => i | .inr ⟨i, _⟩ => i) ?_ ?_
      · intro u hu
        have hvar : (cnfToWeakOBDD φ hsort).ord ((cnfToWeakOBDD φ hsort).nodeVar u) = .inr v :=
          (congrArg (cnfToWeakOBDD φ hsort).ord
            (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2).trans hidx
        cases he : eNode.symm u with
        | inl j => exact absurd ((hnv_inl u j he).symm.trans hvar) (by simp)
        | inr jq =>
          rcases jq with ⟨i, q⟩
          have hv : φ[i][q].1 = v := Sum.inr.inj ((hnv_inr u i q he).symm.trans hvar)
          rw [Finset.mem_coe]
          simp only [T, he, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨φ[i][q].2, by rw [← hv]; exact List.getElem_mem q.2⟩
      · intro u₁ hu₁ u₂ hu₂ heq
        have hv1 : (cnfToWeakOBDD φ hsort).ord ((cnfToWeakOBDD φ hsort).nodeVar u₁) = .inr v :=
          (congrArg (cnfToWeakOBDD φ hsort).ord
            (Finset.mem_filter.mp (Finset.mem_coe.mp hu₁)).2).trans hidx
        have hv2 : (cnfToWeakOBDD φ hsort).ord ((cnfToWeakOBDD φ hsort).nodeVar u₂) = .inr v :=
          (congrArg (cnfToWeakOBDD φ hsort).ord
            (Finset.mem_filter.mp (Finset.mem_coe.mp hu₂)).2).trans hidx
        cases he1 : eNode.symm u₁ with
        | inl j => exact absurd ((hnv_inl u₁ j he1).symm.trans hv1) (by simp)
        | inr jq1 =>
          rcases jq1 with ⟨i₁, q₁⟩
          cases he2 : eNode.symm u₂ with
          | inl j => exact absurd ((hnv_inl u₂ j he2).symm.trans hv2) (by simp)
          | inr jq2 =>
            rcases jq2 with ⟨i₂, q₂⟩
            dsimp only at heq; rw [he1, he2] at heq; dsimp only at heq; subst heq
            have h1 : φ[i₁][q₁].1 = v := Sum.inr.inj ((hnv_inr u₁ i₁ q₁ he1).symm.trans hv1)
            have h2 : φ[i₁][q₂].1 = v := Sum.inr.inj ((hnv_inr u₂ i₁ q₂ he2).symm.trans hv2)
            have hpw := List.pairwise_iff_getElem.mp (hsort φ[i₁] (List.getElem_mem i₁.2))
            have hq_eq : q₁ = q₂ := by
              apply Fin.ext; by_contra hne
              rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
              · have := hpw q₁.val q₂.val (by simp) (by simp) hlt
                simp only [List.getElem_map] at this; exact Nat.lt_irrefl _ (h2 ▸ h1 ▸ this)
              · have := hpw q₂.val q₁.val (by simp) (by simp) hgt
                simp only [List.getElem_map] at this; exact Nat.lt_irrefl _ (h1 ▸ h2 ▸ this)
            subst hq_eq; exact eNode.symm.injective (he1.trans he2.symm)
    exact hcard.trans ((hocc v).trans (le_max_right 1 w))

/-- Universal quantification over the selector variables of `cnfToWeakOBDD φ` is equivalent to
`φ.eval`. -/
theorem forall_eval_cnfToWeakOBDD_iff {V : ℕ} (φ : CNF (Fin V)) (hsort : CNF.StrictSorted φ)
    (x : Fin V → Bool) :
    (∀ z : Fin φ.length → Bool, (cnfToWeakOBDD φ hsort).eval (Sum.elim z x) = true) ↔
      φ.eval x = true := by
  let B := cnfToWeakOBDD φ hsort
  let eNode := cnfNodeEquiv φ hsort
  have hvar_inl := cnfToWeakOBDD_ord_nodeVar_inl φ hsort
  have hvar_inr := cnfToWeakOBDD_ord_nodeVar_inr φ hsort
  have hch_inl := cnfToWeakOBDD_child_inl φ hsort
  have hch_inr := cnfToWeakOBDD_child_inr φ hsort
  have hclause : ∀ (z : Fin φ.length → Bool) (i : Fin φ.length) (q : Fin φ[i].length),
      B.evalFrom (Sum.elim z x) (eNode (.inr ⟨i, q⟩)) = true ↔
        ∃ r : Fin φ[i].length, q.val ≤ r.val ∧ x φ[i][r].1 = φ[i][r].2 := by
    intro z i ⟨q, hq⟩
    induction hd : φ[i].length - q generalizing q with
    | zero => omega
    | succ d ih =>
      let qf : Fin φ[i].length := ⟨q, hq⟩
      rw [WeakOBDD.evalFrom_eq, hvar_inr i qf, Sum.elim_inr, hch_inr i qf]
      by_cases hsat : x φ[i][qf].1 = φ[i][qf].2
      · rw [ite_eq_left hsat]
        simp only [true_iff]
        exact ⟨qf, le_rfl, hsat⟩
      · rw [ite_eq_right hsat]
        by_cases hq1 : q + 1 < φ[i].length
        · rw [dite_eq_left hq1]; dsimp only
          refine (ih (q + 1) hq1 (by omega)).trans ⟨fun ⟨r, hle, hr⟩ =>
            ⟨r, by have : q + 1 ≤ r.val := hle; omega, hr⟩, fun ⟨r, hle, hr⟩ => ?_⟩
          have hle' : q ≤ r.val := hle
          by_cases hEq : r.val = q
          · have hrf : r = qf := Fin.ext hEq; subst hrf; exact absurd hr hsat
          · exact ⟨r, show q + 1 ≤ r.val by omega, hr⟩
        · rw [dite_eq_right hq1]
          simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
          intro r hle hr
          have hle' : q ≤ r.val := hle; have hlt' : r.val < φ[i].length := r.isLt
          have hrf : r = qf := Fin.ext (show r.val = q by omega); subst hrf; exact hsat hr
  have hclause0 : ∀ (z : Fin φ.length → Bool) (i : Fin φ.length),
      (match (if h : 0 < φ[i].length then .inl (eNode (.inr ⟨i, ⟨0, h⟩⟩)) else .inr false :
          Sum (Fin B.nodes) Bool) with
        | .inr b => b
        | .inl v => B.evalFrom (Sum.elim z x) v) = true ↔ φ[i].eval x = true := by
    intro z i
    rw [Clause.eval_eq_true_iff]
    by_cases h0 : 0 < φ[i].length
    · rw [dite_eq_left h0]
      dsimp only
      simp only [hclause z i ⟨0, h0⟩, Nat.zero_le, true_and]
      constructor
      · rintro ⟨r, hr⟩; exact ⟨φ[i][r], List.getElem_mem r.2, hr⟩
      · rintro ⟨lit, hmem, hsat⟩
        obtain ⟨r, hr_lt, rfl⟩ := List.getElem_of_mem hmem
        exact ⟨⟨r, hr_lt⟩, hsat⟩
    · rw [dite_eq_right h0]
      simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
      intro lit hmem
      exact absurd (List.length_pos_of_mem hmem) h0
  have hspine_step : ∀ (z : Fin φ.length → Bool) (i : Fin φ.length),
      B.evalFrom (Sum.elim z x) (eNode (.inl i)) =
        if z i then
          match (if h : i.val + 1 < φ.length then .inl (eNode (.inl ⟨i.val + 1, h⟩))
            else .inr true : Sum (Fin B.nodes) Bool) with
          | .inr b => b
          | .inl v => B.evalFrom (Sum.elim z x) v
        else
          match (if h : 0 < φ[i].length then .inl (eNode (.inr ⟨i, ⟨0, h⟩⟩))
            else .inr false : Sum (Fin B.nodes) Bool) with
          | .inr b => b
          | .inl v => B.evalFrom (Sum.elim z x) v := by
    intro z i
    rw [WeakOBDD.evalFrom_eq, hvar_inl i, Sum.elim_inl, hch_inl i (z i)]
    cases z i <;> simp only [↓reduceIte, Bool.false_eq_true] <;> split_ifs <;> rfl
  have heval_start : ∀ z : Fin φ.length → Bool,
      B.eval (Sum.elim z x) =
        match (if h : 0 < φ.length then .inl (eNode (.inl ⟨0, h⟩)) else .inr true :
            Sum (Fin B.nodes) Bool) with
        | .inr b => b
        | .inl v => B.evalFrom (Sum.elim z x) v := by
    intro z; rw [WeakOBDD.eval_eq]
    have hst : B.start = if h : 0 < φ.length then .inl (eNode (.inl ⟨0, h⟩)) else .inr true := rfl
    rw [hst]; split_ifs <;> rfl
  constructor
  · intro hall
    rw [CNF.eval_eq_true_iff]
    intro cl hcl
    obtain ⟨i, hi_lt, rfl⟩ := List.getElem_of_mem hcl
    let z : Fin φ.length → Bool := fun j => decide (j.val < i)
    have hwalk : ∀ (k : ℕ) (hk : k ≤ i),
        B.eval (Sum.elim z x) = B.evalFrom (Sum.elim z x) (eNode (.inl ⟨k, by omega⟩)) := by
      intro k hk
      induction k with
      | zero =>
        have hpos : 0 < φ.length := by omega
        rw [heval_start z, dite_eq_left hpos]
      | succ k ih =>
        rw [ih (by omega), hspine_step z ⟨k, by omega⟩]
        have hzk : z ⟨k, by omega⟩ = true := decide_eq_true (show k < i by omega)
        simp only [hzk, ↓reduceIte, dite_eq_left (show k + 1 < φ.length by omega)]
    have hev := hall z
    rw [hwalk i le_rfl, hspine_step z ⟨i, hi_lt⟩] at hev
    have hzi : z ⟨i, hi_lt⟩ = false := decide_eq_false (Nat.lt_irrefl i)
    simp only [hzi, Bool.false_eq_true, ↓reduceIte] at hev
    exact (hclause0 z ⟨i, hi_lt⟩).mp hev
  · intro hφ z
    rw [CNF.eval_eq_true_iff] at hφ
    have hdown : ∀ (d : ℕ) (i : Fin φ.length), φ.length - i.val = d →
        B.evalFrom (Sum.elim z x) (eNode (.inl i)) = true := by
      intro d
      induction d with
      | zero => intro i hi; have := i.isLt; omega
      | succ d ih =>
        intro i hi
        rw [hspine_step z i]
        cases hzi : z i
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact (hclause0 z i).mpr (hφ φ[i] (List.getElem_mem i.2))
        · simp only [↓reduceIte]
          by_cases h1 : i.val + 1 < φ.length
          · rw [dite_eq_left h1]
            exact ih ⟨i.val + 1, h1⟩ (by dsimp only; omega)
          · rw [dite_eq_right h1]
    by_cases h0 : 0 < φ.length
    · change B.eval (Sum.elim z x) = true
      rw [heval_start z, dite_eq_left h0]
      exact hdown φ.length ⟨0, h0⟩ (by simp)
    · change B.eval (Sum.elim z x) = true
      rw [heval_start z, dite_eq_right h0]

end CNFToWeakOBDD

/-! ### Section 2: Variable-Split Tseitin CNF on a Rotation-Map Expander -/

section SplitTseitin

private def incEdges {n : ℕ} {D : Type*} [Fintype D] [DecidableEq D]
    (G : RotationMap (Fin n) D) (v : Fin n) : Finset (nonLoopEdges G) :=
  Finset.univ.filter fun e : nonLoopEdges G => v ∈ G.edgeEnds e.1

private theorem card_incEdges_eq {n : ℕ} {D : Type*} [Fintype D] [DecidableEq D]
    (G : RotationMap (Fin n) D) (v : Fin n) :
    (incEdges G v).card = ((nonLoopEdges G).filter fun e => v ∈ G.edgeEnds e).card := by
  classical
  refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
  · intro e he
    exact Finset.mem_filter.mpr ⟨e.2, (Finset.mem_filter.mp he).2⟩
  · intro _ _ _ _ h; exact Subtype.ext h
  · intro e he
    obtain ⟨heNL, hv⟩ := Finset.mem_filter.mp he
    exact ⟨⟨e, heNL⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩

private theorem card_incEdges_le {n : ℕ} {D : Type*} [Fintype D] [DecidableEq D]
    (G : RotationMap (Fin n) D) (v : Fin n) :
    (incEdges G v).card ≤ Fintype.card D := by
  rw [card_incEdges_eq]
  have hEq : ((nonLoopEdges G).filter fun e => v ∈ G.edgeEnds e) =
      Multigraph.incidence G.edgeEnds v := by
    ext e
    simp only [Finset.mem_filter, mem_nonLoopEdges,
      Multigraph.mem_incidence, and_comm]
  rw [hEq]
  exact G.card_incidence_edgeEnds_le v

private theorem card_oddMasks_eq {α : Type*} [Fintype α] [DecidableEq α] {d : ℕ}
    (hd : 1 ≤ d) (hcard : Fintype.card α = d) :
    (Finset.univ.filter fun f : α → Bool =>
      Odd (Finset.univ.filter fun a : α => f a = true).card).card = 2 ^ (d - 1) := by
  classical
  have hne : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  let a₀ : α := Classical.arbitrary α
  let flip : (α → Bool) → (α → Bool) := fun f a => if a = a₀ then !f a else f a
  have hflip_inv : Function.Involutive flip := fun f => by
    funext a; by_cases h : a = a₀ <;> simp [flip, h]
  have hflip_odd : ∀ f : α → Bool,
      Odd (Finset.univ.filter fun a : α => flip f a = true).card ↔
        ¬ Odd (Finset.univ.filter fun a : α => f a = true).card := by
    intro f
    let S := Finset.univ.filter fun a : α => f a = true
    let T := Finset.univ.filter fun a : α => flip f a = true
    change Odd T.card ↔ ¬ Odd S.card
    by_cases hf : f a₀ = true
    · have hS : a₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩
      have hT : T = S.erase a₀ := by
        ext a
        simp only [T, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, flip]
        by_cases ha : a = a₀
        · subst ha; simp [hf]
        · simp [ha]
      rw [hT, Finset.card_erase_of_mem hS]
      have hpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨a₀, hS⟩
      rw [Nat.not_odd_iff_even]
      cases hsc : S.card with
      | zero => omega
      | succ m => simp [Nat.odd_iff, Nat.even_iff]; omega
    · have hS : a₀ ∉ S := by simp [S, hf]
      have hT : T = insert a₀ S := by
        ext a
        simp only [T, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, flip]
        by_cases ha : a = a₀
        · subst ha; cases h0 : f a₀ <;> simp_all
        · simp [ha]
      rw [hT, Finset.card_insert_of_notMem hS, Nat.not_odd_iff_even]
      simp [Nat.odd_iff, Nat.even_iff]; omega
  let S_odd := Finset.univ.filter fun f : α → Bool =>
    Odd (Finset.univ.filter fun a : α => f a = true).card
  let S_even := Finset.univ.filter fun f : α → Bool =>
    ¬ Odd (Finset.univ.filter fun a : α => f a = true).card
  have hEq_card : S_odd.card = S_even.card := by
    refine Finset.card_bij (fun f _ => flip f) ?_ ?_ ?_
    · intro f hf
      simp only [S_odd, S_even, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      rw [hflip_odd]; exact not_not.mpr hf
    · intro f₁ _ f₂ _ h; exact hflip_inv.injective h
    · intro g hg
      refine ⟨flip g, ?_, hflip_inv g⟩
      simp only [S_odd, S_even, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      exact (hflip_odd g).mpr hg
  have htot := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (α → Bool)))
    (p := fun f : α → Bool => Odd (Finset.univ.filter fun a : α => f a = true).card)
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, hcard] at htot
  have h2 : 2 ^ d = 2 * 2 ^ (d - 1) := by
    cases d with
    | zero => omega
    | succ m => simp [pow_succ, Nat.mul_comm]
  change S_odd.card + S_even.card = 2 ^ d at htot
  change S_odd.card = 2 ^ (d - 1)
  omega

/-- Endpoint side bit `0` or `1` of vertex `v` on a non-loop edge `e` incident to `v`. -/
private noncomputable def edgeSide {n : ℕ} {D : Type*} [Fintype D] [DecidableEq D]
    (G : RotationMap (Fin n) D) (v : Fin n) (e : incEdges G v) : Fin 2 :=
  let hv : v ∈ G.edgeEnds e.1.1 := (Finset.mem_filter.mp e.2).2
  if v < Sym2.Mem.other hv then ⟨0, by omega⟩ else ⟨1, by omega⟩

private theorem edgeSide_ne_other {n : ℕ} {D : Type*} [Fintype D] [DecidableEq D]
    (G : RotationMap (Fin n) D) {v₁ v₂ : Fin n} (hne : v₁ ≠ v₂)
    {e₁ : incEdges G v₁} {e₂ : incEdges G v₂} (heq : e₁.1 = e₂.1) :
    edgeSide G v₁ e₁ ≠ edgeSide G v₂ e₂ := by
  have hv1 : v₁ ∈ G.edgeEnds e₁.1.1 := (Finset.mem_filter.mp e₁.2).2
  have hv2 : v₂ ∈ G.edgeEnds e₂.1.1 := (Finset.mem_filter.mp e₂.2).2
  have hspec1 : s(v₁, Sym2.Mem.other hv1) = G.edgeEnds e₁.1.1 := Sym2.other_spec hv1
  have hspec2 : s(v₂, Sym2.Mem.other hv2) = G.edgeEnds e₂.1.1 := Sym2.other_spec hv2
  have hsym : s(v₁, Sym2.Mem.other hv1) = s(v₂, Sym2.Mem.other hv2) :=
    hspec1.trans ((congrArg (fun e : nonLoopEdges G => G.edgeEnds e.1) heq).trans hspec2.symm)
  rw [Sym2.eq_iff] at hsym
  rcases hsym with ⟨h, _⟩ | ⟨h1, h2⟩
  · exact absurd h hne
  · have ho1 : Sym2.Mem.other (Finset.mem_filter.mp e₁.2).2 = v₂ := h2
    have ho2 : Sym2.Mem.other (Finset.mem_filter.mp e₂.2).2 = v₁ := h1.symm
    unfold edgeSide
    dsimp only
    rw [ho1, ho2]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hnot : ¬ (v₂ < v₁) := not_lt.mpr hlt.le
      simp [hlt, hnot]
    · have hnot : ¬ (v₁ < v₂) := not_lt.mpr hgt.le
      simp [hgt, hnot]

private noncomputable def splitEdgeEquiv {n : ℕ} {D : Type*} [Fintype D] [DecidableEq D]
    (G : RotationMap (Fin n) D) : nonLoopEdges G ≃ Fin (nonLoopEdges G).card :=
  (Fintype.equivFin (nonLoopEdges G)).trans (finCongr (Fintype.card_coe _))

private def splitCopyEquiv (d : ℕ) :
    (Fin 2 × Fin (2 ^ (d - 1))) ≃ Fin (2 * 2 ^ (d - 1)) :=
  finProdFinEquiv

private noncomputable def splitVarEquiv {n : ℕ} {D : Type*} [Fintype D] [DecidableEq D]
    (G : RotationMap (Fin n) D) :
    nonLoopEdges G × (Fin 2 × Fin (2 ^ (Fintype.card D - 1))) ≃
      Fin ((nonLoopEdges G).card * (2 * 2 ^ (Fintype.card D - 1))) :=
  (Equiv.prodCongr (splitEdgeEquiv G) (splitCopyEquiv (Fintype.card D))).trans finProdFinEquiv

private def oddMasksSet {n : ℕ} {D : Type*} [Fintype D] [DecidableEq D]
    (G : RotationMap (Fin n) D) (v : Fin n) : Finset (incEdges G v → Bool) :=
  Finset.univ.filter fun f => Odd (Finset.univ.filter fun e : incEdges G v => f e = true).card

private noncomputable def splitMaskEquiv {n : ℕ} {D : Type*} [Fintype D] [DecidableEq D]
    (G : RotationMap (Fin n) D) (hdeg2 : ∀ v : Fin n, 2 ≤ (incEdges G v).card) (v : Fin n) :
    Fin (2 ^ ((incEdges G v).card - 1)) ≃ oddMasksSet G v :=
  ((Fintype.equivFin (oddMasksSet G v)).trans
    (finCongr (by
      rw [Fintype.card_coe]
      exact card_oddMasks_eq (by have := hdeg2 v; omega) (Fintype.card_coe _)))).symm

private def sortLitClause {V : ℕ} (L : List (Literal (Fin V))) : Clause (Fin V) :=
  L.mergeSort (fun a b => decide (a.1.val ≤ b.1.val))

private noncomputable def rawParityClause {n : ℕ} {D : Type*} [Fintype D] [DecidableEq D]
    (G : RotationMap (Fin n) D) (hdeg2 : ∀ v : Fin n, 2 ≤ (incEdges G v).card)
    (v : Fin n) (k : Fin (2 ^ ((incEdges G v).card - 1))) :
    List (Literal (Fin ((nonLoopEdges G).card * (2 * 2 ^ (Fintype.card D - 1))))) :=
  let hle : 2 ^ ((incEdges G v).card - 1) ≤ 2 ^ (Fintype.card D - 1) :=
    Nat.pow_le_pow_right (by omega) (Nat.sub_le_sub_right (card_incEdges_le G v) 1)
  let mask : incEdges G v → Bool := (splitMaskEquiv G hdeg2 v k).1
  (Finset.univ : Finset (incEdges G v)).toList.map fun e =>
    (splitVarEquiv G (e.1, (edgeSide G v e, Fin.castLE hle k)), !mask e)

private noncomputable def splitParityClauses {n : ℕ} {D : Type*} [Fintype D] [DecidableEq D]
    (G : RotationMap (Fin n) D) (hdeg2 : ∀ v : Fin n, 2 ≤ (incEdges G v).card) :
    CNF (Fin ((nonLoopEdges G).card * (2 * 2 ^ (Fintype.card D - 1)))) :=
  (List.finRange n).flatMap fun v =>
    (List.finRange (2 ^ ((incEdges G v).card - 1))).map fun k =>
      sortLitClause (rawParityClause G hdeg2 v k)

private noncomputable def splitCycleClause {n : ℕ} {D : Type*} [Fintype D] [DecidableEq D]
    (G : RotationMap (Fin n) D) (ei : Fin (nonLoopEdges G).card)
    (j : Fin (2 * 2 ^ (Fintype.card D - 1))) :
    Clause (Fin ((nonLoopEdges G).card * (2 * 2 ^ (Fintype.card D - 1)))) :=
  let t := 2 * 2 ^ (Fintype.card D - 1)
  have ht_pos : 0 < t := Nat.mul_pos (by omega) (Nat.two_pow_pos _)
  let e := (splitEdgeEquiv G).symm ei
  let j' : Fin t := ⟨(j.val + 1) % t, Nat.mod_lt _ ht_pos⟩
  let v₁ := splitVarEquiv G (e, (splitCopyEquiv (Fintype.card D)).symm j)
  let v₂ := splitVarEquiv G (e, (splitCopyEquiv (Fintype.card D)).symm j')
  if v₁ < v₂ then [(v₁, false), (v₂, true)] else [(v₂, true), (v₁, false)]

private noncomputable def splitCycleClauses {n : ℕ} {D : Type*} [Fintype D] [DecidableEq D]
    (G : RotationMap (Fin n) D) :
    CNF (Fin ((nonLoopEdges G).card * (2 * 2 ^ (Fintype.card D - 1)))) :=
  ((List.finRange (nonLoopEdges G).card).product
    (List.finRange (2 * 2 ^ (Fintype.card D - 1)))).map fun (ei, j) => splitCycleClause G ei j

/-- Variable-split Tseitin CNF of `nonLoopEdges G`: each non-loop edge is replicated
`2 * 2 ^ (|D| - 1)` times so that every variable appears in at most `3` clauses, clauses are
strictly sorted, and models correspond bijectively to `ker (boundaryMap G (nonLoopEdges G))`. -/
private noncomputable def splitTseitinCNF {n : ℕ} {D : Type*} [Fintype D] [DecidableEq D]
    (G : RotationMap (Fin n) D) (hdeg2 : ∀ v : Fin n, 2 ≤ (incEdges G v).card) :
    CNF (Fin ((nonLoopEdges G).card * (2 * 2 ^ (Fintype.card D - 1)))) :=
  splitParityClauses G hdeg2 ++ splitCycleClauses G

private theorem sortLitClause_perm {V : ℕ} (L : List (Literal (Fin V))) :
    (sortLitClause L).Perm L :=
  List.mergeSort_perm L _

private theorem sortLitClause_strict {V : ℕ} (L : List (Literal (Fin V)))
    (hnd : (L.map Prod.fst).Nodup) : ((sortLitClause L).map Prod.fst).Pairwise (· < ·) := by
  have hpw_le : (sortLitClause L).Pairwise (fun a b => a.1.val ≤ b.1.val) := by
    have := List.pairwise_mergeSort
      (le := fun a b : Literal (Fin V) => decide (a.1.val ≤ b.1.val))
      (fun a b c hab hbc => by simp only [decide_eq_true_eq] at hab hbc ⊢; omega)
      (fun a b => by by_cases h : a.1.val ≤ b.1.val <;> simp [h]; omega) L
    exact this.imp fun h => of_decide_eq_true h
  have hnd' : ((sortLitClause L).map Prod.fst).Nodup :=
    ((sortLitClause_perm L).map Prod.fst).nodup_iff.mpr hnd
  rw [List.pairwise_map]
  have hpw_ne : (sortLitClause L).Pairwise (fun a b => a.1 ≠ b.1) := by
    rwa [List.nodup_iff_pairwise_ne, List.pairwise_map] at hnd'
  exact (hpw_le.and hpw_ne).imp fun ⟨hle, hne⟩ =>
    lt_of_le_of_ne hle hne

private theorem splitTseitin_strictSorted {n : ℕ} {D : Type*} [Fintype D] [DecidableEq D]
    (G : RotationMap (Fin n) D) (hD : 2 ≤ Fintype.card D)
    (hdeg2 : ∀ v : Fin n, 2 ≤ (incEdges G v).card) :
    CNF.StrictSorted (splitTseitinCNF G hdeg2) := by
  let t := 2 * 2 ^ (Fintype.card D - 1)
  have ht_ge : 4 ≤ t := by
    have h2 : 2 ≤ 2 ^ (Fintype.card D - 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (Fintype.card D - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have ht_pos : 0 < t := by omega
  intro cl hcl
  rcases List.mem_append.mp hcl with hp | hc
  · rw [splitParityClauses, List.mem_flatMap] at hp
    obtain ⟨v, -, hclv⟩ := hp
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hclv
    refine sortLitClause_strict _ ?_
    dsimp only [rawParityClause]
    rw [List.map_map]
    refine List.Nodup.map ?_ (Finset.nodup_toList _)
    intro e₁ e₂ hEq
    exact Subtype.ext (Prod.mk.inj ((splitVarEquiv G).injective hEq)).1
  · obtain ⟨⟨ei, j⟩, -, rfl⟩ := List.mem_map.mp hc
    let e := (splitEdgeEquiv G).symm ei
    let j' : Fin t := ⟨(j.val + 1) % t, Nat.mod_lt _ ht_pos⟩
    have hj_ne : j ≠ j' := by
      intro hEq
      have hval := congrArg Fin.val hEq
      dsimp only [j'] at hval
      by_cases hjlt : j.val + 1 < t
      · rw [Nat.mod_eq_of_lt hjlt] at hval; omega
      · have hjmax : j.val + 1 = t := by omega
        rw [hjmax, Nat.mod_self] at hval; omega
    have hv_ne : splitVarEquiv G (e, (splitCopyEquiv (Fintype.card D)).symm j) ≠
        splitVarEquiv G (e, (splitCopyEquiv (Fintype.card D)).symm j') := fun h =>
      hj_ne ((splitCopyEquiv (Fintype.card D)).symm.injective
        (Prod.mk.inj ((splitVarEquiv G).injective h)).2)
    unfold splitCycleClause
    dsimp only
    by_cases hlt : splitVarEquiv G (e, (splitCopyEquiv (Fintype.card D)).symm j) <
        splitVarEquiv G (e, (splitCopyEquiv (Fintype.card D)).symm j')
    · rw [ite_eq_left hlt]
      simp only [List.map_cons, List.map_nil, List.pairwise_cons, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq, IsEmpty.forall_iff, implies_true,
        List.Pairwise.nil, and_self, and_true]
      exact hlt
    · rw [ite_eq_right hlt]
      have hgt : splitVarEquiv G (e, (splitCopyEquiv (Fintype.card D)).symm j') <
          splitVarEquiv G (e, (splitCopyEquiv (Fintype.card D)).symm j) :=
        lt_of_le_of_ne (not_lt.mp hlt) hv_ne.symm
      simp only [List.map_cons, List.map_nil, List.pairwise_cons, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq, IsEmpty.forall_iff, implies_true,
        List.Pairwise.nil, and_self, and_true]
      exact hgt

private theorem splitTseitin_length_le {n : ℕ} {D : Type*} [Fintype D] [DecidableEq D]
    (G : RotationMap (Fin n) D) (hdeg2 : ∀ v : Fin n, 2 ≤ (incEdges G v).card) :
    (splitTseitinCNF G hdeg2).length ≤ n * 2 ^ (Fintype.card D - 1) +
      (nonLoopEdges G).card * (2 * 2 ^ (Fintype.card D - 1)) := by
  rw [splitTseitinCNF, List.length_append]
  have hc_len : (splitCycleClauses G).length =
      (nonLoopEdges G).card * (2 * 2 ^ (Fintype.card D - 1)) := by
    simp [splitCycleClauses, List.product, List.length_flatMap, List.sum_replicate]
  have hp_len : (splitParityClauses G hdeg2).length ≤ n * 2 ^ (Fintype.card D - 1) := by
    simp only [splitParityClauses, List.length_flatMap, List.length_map, List.length_finRange]
    calc ((List.finRange n).map fun v => 2 ^ ((incEdges G v).card - 1)).sum
        ≤ ((List.finRange n).map fun _ => 2 ^ (Fintype.card D - 1)).sum := by
          have hle_sum : ∀ (L : List (Fin n)) (f g : Fin n → ℕ),
              (∀ v, f v ≤ g v) → (L.map f).sum ≤ (L.map g).sum := by
            intro L f g hfg
            induction L with
            | nil => simp
            | cons a L ih =>
              simp only [List.map_cons, List.sum_cons]; exact Nat.add_le_add (hfg a) ih
          exact hle_sum _ _ _ fun v =>
            Nat.pow_le_pow_right (by omega) (Nat.sub_le_sub_right (card_incEdges_le G v) 1)
      _ = n * 2 ^ (Fintype.card D - 1) := by simp [List.sum_replicate]
  omega

private theorem splitTseitin_varOccurrences_le {n : ℕ} {D : Type*} [Fintype D] [DecidableEq D]
    (G : RotationMap (Fin n) D) (_hD : 2 ≤ Fintype.card D)
    (hdeg2 : ∀ v : Fin n, 2 ≤ (incEdges G v).card)
    (var : Fin ((nonLoopEdges G).card * (2 * 2 ^ (Fintype.card D - 1)))) :
    CNF.varOccurrences (splitTseitinCNF G hdeg2) var ≤ 3 := by
  let E := nonLoopEdges G
  let mE := E.card
  let d := Fintype.card D
  let t := 2 * 2 ^ (d - 1)
  have ht_pos : 0 < t := Nat.mul_pos (by omega) (Nat.two_pow_pos _)
  let eE := splitEdgeEquiv G
  let eCopy := splitCopyEquiv d
  let eVar := splitVarEquiv G
  let p := eVar.symm var
  let e₀ := p.1
  let side₀ := p.2.1
  let k₀ := p.2.2
  let j₀ := eCopy (side₀, k₀)
  have hvar_eq : var = eVar (e₀, (side₀, k₀)) := by
    have : (e₀, (side₀, k₀)) = eVar.symm var := rfl
    rw [this, eVar.apply_symm_apply]
  let parityClauses := splitParityClauses G hdeg2
  let cycleClauses := splitCycleClauses G
  let φ := splitTseitinCNF G hdeg2
  let S_all := Finset.univ.filter fun i : Fin φ.length => ∃ b : Bool, (var, b) ∈ φ[i]
  let S_par := S_all.filter fun i => i.val < parityClauses.length
  let S_cyc := S_all.filter fun i => ¬ (i.val < parityClauses.length)
  have hsplit : S_all.card = S_par.card + S_cyc.card :=
    (Finset.card_filter_add_card_filter_not _).symm
  let parPairs : List (Σ v : Fin n, Fin (2 ^ ((incEdges G v).card - 1))) :=
    (List.finRange n).flatMap fun v =>
      (List.finRange (2 ^ ((incEdges G v).card - 1))).map fun k => ⟨v, k⟩
  have hpar_eq : parityClauses =
      parPairs.map fun vk => sortLitClause (rawParityClause G hdeg2 vk.1 vk.2) := by
    simp only [parityClauses, splitParityClauses, parPairs, List.map_flatMap, List.map_map]
    rfl
  have hpar_nodup : parPairs.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun v _ => (List.nodup_finRange _).map (fun _ _ h => eq_of_heq (Sigma.mk.inj h).2), ?_⟩
    exact (List.nodup_finRange n).imp_of_mem fun {v₁ v₂} _ _ hne x hx1 hx2 => by
      obtain ⟨k₁, -, rfl⟩ := List.mem_map.mp hx1
      obtain ⟨k₂, -, hEq⟩ := List.mem_map.mp hx2
      exact hne (Sigma.mk.inj hEq).1.symm
  have hpar_le : S_par.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro i₁ hi₁ i₂ hi₂
    simp only [S_par, S_all, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    have hget : ∀ (i : Fin φ.length) (hi : i.val < parityClauses.length),
        (∃ b, (var, b) ∈ φ[i]) →
        let vk := parPairs[i.val]'(by simpa [hpar_eq] using hi)
        ∃ e : incEdges G vk.1, e.1 = e₀ ∧ edgeSide G vk.1 e = side₀ ∧ vk.2.val = k₀.val := by
      intro i hi ⟨b, hmem⟩
      have hcl_eq : φ[i] = parityClauses[i.val]'hi := List.getElem_append_left hi
      rw [hcl_eq] at hmem
      simp only [hpar_eq, List.getElem_map] at hmem
      have hmem_raw := (sortLitClause_perm _).mem_iff.mp hmem
      obtain ⟨e, -, he_eq⟩ := List.mem_map.mp hmem_raw
      have hv_eq := (Prod.mk.inj he_eq).1
      rw [hvar_eq] at hv_eq
      have hinj := eVar.injective hv_eq
      have h1 := (Prod.mk.inj hinj).1
      have h2 := Prod.mk.inj (Prod.mk.inj hinj).2
      exact ⟨e, h1, h2.1, congrArg Fin.val h2.2⟩
    obtain ⟨e₁, he1, hs1, hk1⟩ := hget i₁ hi₁.2 hi₁.1
    obtain ⟨e₂, he2, hs2, hk2⟩ := hget i₂ hi₂.2 hi₂.1
    let vk₁ := parPairs[i₁.val]'(by simpa [hpar_eq] using hi₁.2)
    let vk₂ := parPairs[i₂.val]'(by simpa [hpar_eq] using hi₂.2)
    have hv12 : vk₁.1 = vk₂.1 := by
      by_contra hne
      exact edgeSide_ne_other G hne (he1.trans he2.symm) (hs1.trans hs2.symm)
    have hvk_eq : vk₁ = vk₂ := by
      have hsig : ∀ (a b : (v : Fin n) × Fin (2 ^ ((incEdges G v).card - 1))),
          a.1 = b.1 → a.2.val = b.2.val → a = b := by
        rintro ⟨v₁, k₁⟩ ⟨v₂, k₂⟩ rfl h; congr 1; exact Fin.ext h
      exact hsig vk₁ vk₂ hv12 (hk1.trans hk2.symm)
    exact Fin.ext ((List.Nodup.getElem_inj_iff hpar_nodup).mp hvk_eq)
  have hcyc_le : S_cyc.card ≤ 2 := by
    let ei₀ := eE e₀
    let jprev : Fin t := ⟨(j₀.val + t - 1) % t, Nat.mod_lt _ ht_pos⟩
    let prodList := (List.finRange mE).product (List.finRange t)
    have hlen_cyc : cycleClauses.length = prodList.length := List.length_map _
    have hlen_φ : φ.length = parityClauses.length + cycleClauses.length := List.length_append ..
    let idxMap : Fin φ.length → Fin mE × Fin t := fun i =>
      if h : parityClauses.length ≤ i.val then
        prodList[i.val - parityClauses.length]'(by have := i.2; omega)
      else (ei₀, j₀)
    have hsub : S_cyc.image idxMap ⊆ {(ei₀, j₀), (ei₀, jprev)} := by
      intro q hq
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
      simp only [S_cyc, S_all, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
      obtain ⟨⟨b, hmem⟩, hge⟩ := hi
      dsimp only [idxMap]
      rw [dite_eq_left hge]
      have hcl_eq : φ[i] = cycleClauses[i.val - parityClauses.length]'(by have := i.2; omega) :=
        List.getElem_append_right hge
      rw [hcl_eq] at hmem
      simp only [cycleClauses, splitCycleClauses, List.getElem_map] at hmem
      let pair := prodList[i.val - parityClauses.length]'(by have := i.2; omega)
      change (var, b) ∈ splitCycleClause G pair.1 pair.2 at hmem
      unfold splitCycleClause at hmem
      dsimp only at hmem
      have hvar_in : var = eVar (eE.symm pair.1, eCopy.symm pair.2) ∨
          var = eVar (eE.symm pair.1, eCopy.symm ⟨(pair.2.val + 1) % t, Nat.mod_lt _ ht_pos⟩) := by
        split_ifs at hmem <;> simp only [List.mem_cons, List.not_mem_nil, or_false,
          Prod.mk.injEq] at hmem
        · rcases hmem with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact .inl h; exact .inr h]
        · rcases hmem with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact .inr h; exact .inl h]
      rw [Finset.mem_insert, Finset.mem_singleton]
      rcases hvar_in with h | h
      · rw [hvar_eq] at h
        have hinj := Prod.mk.inj (eVar.injective h)
        left
        refine Prod.ext ?_ ?_
        · exact (eE.apply_symm_apply pair.1).symm.trans (congrArg eE hinj.1.symm)
        · exact (eCopy.apply_symm_apply pair.2).symm.trans (congrArg eCopy hinj.2.symm)
      · rw [hvar_eq] at h
        have hinj := Prod.mk.inj (eVar.injective h)
        right
        refine Prod.ext ?_ ?_
        · exact (eE.apply_symm_apply pair.1).symm.trans (congrArg eE hinj.1.symm)
        · have hmod : (pair.2.val + 1) % t = j₀.val := by
            have := (eCopy.apply_symm_apply
              ⟨(pair.2.val + 1) % t, Nat.mod_lt _ ht_pos⟩).symm.trans
              (congrArg eCopy hinj.2.symm)
            exact congrArg Fin.val this
          apply Fin.ext
          change pair.2.val = (j₀.val + t - 1) % t
          rw [← hmod]
          have hp2 : pair.2.val < t := pair.2.2
          by_cases hlt : pair.2.val + 1 < t
          · rw [Nat.mod_eq_of_lt hlt]
            have h1 : pair.2.val + 1 + t - 1 = pair.2.val + t := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hp2]
          · have hmax : pair.2.val + 1 = t := by omega
            rw [hmax, Nat.mod_self]
            have h1 : 0 + t - 1 = t - 1 := by omega
            rw [h1, Nat.mod_eq_of_lt (by omega)]; omega
    have hinj_cyc : Set.InjOn idxMap S_cyc := by
      intro i₁ hi₁ i₂ hi₂ hEq
      have h1 : parityClauses.length ≤ i₁.val := not_lt.mp (Finset.mem_filter.mp hi₁).2
      have h2 : parityClauses.length ≤ i₂.val := not_lt.mp (Finset.mem_filter.mp hi₂).2
      dsimp only [idxMap] at hEq
      rw [dite_eq_left h1, dite_eq_left h2] at hEq
      have hnd_prod : prodList.Nodup :=
        (List.nodup_finRange mE).product (List.nodup_finRange t)
      have hsub_eq := (List.Nodup.getElem_inj_iff hnd_prod).mp hEq
      exact Fin.ext (by omega)
    calc S_cyc.card
        = (S_cyc.image idxMap).card := (Finset.card_image_of_injOn hinj_cyc).symm
      _ ≤ ({(ei₀, j₀), (ei₀, jprev)} : Finset _).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two
  change S_all.card ≤ 3
  omega

private theorem splitTseitin_eval_iff {n : ℕ} {D : Type*} [Fintype D] [DecidableEq D]
    (G : RotationMap (Fin n) D) (hdeg2 : ∀ v : Fin n, 2 ≤ (incEdges G v).card)
    (σ : Fin ((nonLoopEdges G).card * (2 * 2 ^ (Fintype.card D - 1))) → Bool) :
    (splitTseitinCNF G hdeg2).eval σ = true ↔
      (∀ e c₁ c₂, σ (splitVarEquiv G (e, c₁)) = σ (splitVarEquiv G (e, c₂))) ∧
      boundaryMap G (nonLoopEdges G)
        (fun e => if σ (splitVarEquiv G (e, (⟨0, by omega⟩, ⟨0, Nat.two_pow_pos _⟩)))
          then 1 else 0) = 0 := by
  let E := nonLoopEdges G
  let d := Fintype.card D
  let t := 2 * 2 ^ (d - 1)
  have ht_pos : 0 < t := Nat.mul_pos (by omega) (Nat.two_pow_pos _)
  let eE := splitEdgeEquiv G
  let eCopy := splitCopyEquiv d
  let eVar := splitVarEquiv G
  rw [splitTseitinCNF, CNF.eval_eq_true_iff]
  have hcyc_iff : (∀ cl ∈ splitCycleClauses G, cl.eval σ = true) ↔
      (∀ e c₁ c₂, σ (eVar (e, c₁)) = σ (eVar (e, c₂))) := by
    constructor
    · intro hcyc e c₁ c₂
      have hstep : ∀ j : Fin t,
          σ (eVar (e, eCopy.symm j)) = true →
          σ (eVar (e, eCopy.symm ⟨(j.val + 1) % t, Nat.mod_lt _ ht_pos⟩)) = true := by
        intro j hj
        have hmem : splitCycleClause G (eE e) j ∈ splitCycleClauses G :=
          List.mem_map.mpr ⟨(eE e, j),
            List.mem_product.mpr ⟨List.mem_finRange _, List.mem_finRange _⟩, rfl⟩
        have hev := (Clause.eval_eq_true_iff σ _).mp (hcyc _ hmem)
        obtain ⟨lit, hlit, hsat⟩ := hev
        unfold splitCycleClause at hlit
        dsimp only at hlit
        simp only [eE, Equiv.symm_apply_apply] at hlit
        split_ifs at hlit <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hlit
        · rcases hlit with rfl | rfl
          · exact Bool.noConfusion (hj.symm.trans hsat)
          · exact hsat
        · rcases hlit with rfl | rfl
          · exact hsat
          · exact Bool.noConfusion (hj.symm.trans hsat)
      have hreach : ∀ (s : ℕ) (j : Fin t),
          σ (eVar (e, eCopy.symm j)) = true →
          σ (eVar (e, eCopy.symm ⟨(j.val + s) % t, Nat.mod_lt _ ht_pos⟩)) = true := by
        intro s
        induction s with
        | zero => intro j hj; simpa [Nat.mod_eq_of_lt j.2] using hj
        | succ s ih =>
          intro j hj
          have h1 := hstep ⟨(j.val + s) % t, Nat.mod_lt _ ht_pos⟩ (ih j hj)
          have hmod : ((j.val + s) % t + 1) % t = (j.val + (s + 1)) % t := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
          have hf : (⟨((j.val + s) % t + 1) % t, Nat.mod_lt _ ht_pos⟩ : Fin t) =
              ⟨(j.val + (s + 1)) % t, Nat.mod_lt _ ht_pos⟩ := Fin.ext hmod
          rwa [hf] at h1
      have hdir : ∀ a b : Fin 2 × Fin (2 ^ (d - 1)),
          σ (eVar (e, a)) = true → σ (eVar (e, b)) = true := by
        intro a b ha
        let ja := eCopy a
        let jb := eCopy b
        let s := (jb.val + t - ja.val) % t
        have h1 := hreach s ja (by simpa [ja] using ha)
        have hmod : (ja.val + s) % t = jb.val := by
          dsimp only [s]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have hsum : ja.val + (jb.val + t - ja.val) = jb.val + t := by omega
          rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt jb.2]
        have hf : (⟨(ja.val + s) % t, Nat.mod_lt _ ht_pos⟩ : Fin t) = jb := Fin.ext hmod
        rw [hf] at h1
        simpa [jb] using h1
      rw [Bool.eq_iff_iff]
      exact ⟨hdir c₁ c₂, hdir c₂ c₁⟩
    · intro hconst cl hcl
      obtain ⟨⟨ei, j⟩, -, rfl⟩ := List.mem_map.mp hcl
      rw [Clause.eval_eq_true_iff]
      unfold splitCycleClause
      dsimp only
      have hEq := hconst (eE.symm ei) (eCopy.symm j)
        (eCopy.symm ⟨(j.val + 1) % t, Nat.mod_lt _ ht_pos⟩)
      split_ifs <;> cases hval : σ (eVar (eE.symm ei, eCopy.symm j))
      · exact ⟨_, List.mem_cons_self .., hval⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), hEq.symm.trans hval⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), hval⟩
      · exact ⟨_, List.mem_cons_self .., hEq.symm.trans hval⟩
  have hpar_iff : (∀ e c₁ c₂, σ (eVar (e, c₁)) = σ (eVar (e, c₂))) →
      ((∀ cl ∈ splitParityClauses G hdeg2, cl.eval σ = true) ↔
        boundaryMap G E
          (fun e => if σ (eVar (e, (⟨0, by omega⟩, ⟨0, Nat.two_pow_pos _⟩))) then 1 else 0) =
          0) := by
    intro hconst
    let y : E → Bool := fun e =>
      σ (eVar (e, (⟨0, by omega⟩, ⟨0, Nat.two_pow_pos _⟩)))
    have hpar_v : ∀ v : Fin n,
        (∀ k : Fin (2 ^ ((incEdges G v).card - 1)),
            (sortLitClause (rawParityClause G hdeg2 v k)).eval σ = true) ↔
          boundaryMap G E (fun e => if y e then 1 else 0) v = 0 := by
      intro v
      let fv : incEdges G v → Bool := fun e => y e.1
      have hsum_eq : boundaryMap G E (fun e => if y e then 1 else 0) v =
          ((Finset.univ.filter fun e : incEdges G v => fv e = true).card : ZMod 2) := by
        simp only [boundaryMap_apply]
        have h1 : (∑ e : E, if v ∈ G.edgeEnds e.1 then (if y e then (1 : ZMod 2) else 0) else 0) =
            ∑ e : incEdges G v, if fv e = true then (1 : ZMod 2) else 0 := by
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun e he => ⟨e, he⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro _ _ _ _ h; exact congrArg Subtype.val h
          · intro e _; exact ⟨e.1, e.2, rfl⟩
          · intro _ _; rfl
        rw [h1, Finset.sum_boole]
      have hzero_iff : boundaryMap G E (fun e => if y e then 1 else 0) v = 0 ↔
          ¬ Odd (Finset.univ.filter fun e : incEdges G v => fv e = true).card := by
        rw [hsum_eq, ZMod.natCast_eq_zero_iff, Nat.not_odd_iff_even, even_iff_two_dvd]
      rw [hzero_iff]
      constructor
      · intro hall hodd
        let k := (splitMaskEquiv G hdeg2 v).symm
          ⟨fv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hodd⟩⟩
        have hev := hall k
        rw [Clause.eval_eq_true_iff] at hev
        obtain ⟨lit, hlit, hsat⟩ := hev
        have hmem_raw := (sortLitClause_perm _).mem_iff.mp hlit
        obtain ⟨e, -, rfl⟩ := List.mem_map.mp hmem_raw
        dsimp only at hsat
        rw [hconst _ _ (⟨0, by omega⟩, ⟨0, Nat.two_pow_pos _⟩)] at hsat
        have hmask : (splitMaskEquiv G hdeg2 v k).1 = fv :=
          congrArg Subtype.val ((splitMaskEquiv G hdeg2 v).apply_symm_apply _)
        rw [hmask] at hsat
        change fv e = !fv e at hsat
        cases hfv : fv e <;> simp [hfv] at hsat
      · intro hnotodd k
        rw [Clause.eval_eq_true_iff]
        have hne : fv ≠ (splitMaskEquiv G hdeg2 v k).1 := fun hEq =>
          hnotodd (hEq ▸ (Finset.mem_filter.mp (splitMaskEquiv G hdeg2 v k).2).2)
        have hex : ∃ e : incEdges G v, fv e ≠ (splitMaskEquiv G hdeg2 v k).1 e := by
          by_contra hall; push Not at hall; exact hne (funext hall)
        obtain ⟨e, he⟩ := hex
        let hle : 2 ^ ((incEdges G v).card - 1) ≤ 2 ^ (d - 1) :=
          Nat.pow_le_pow_right (by omega) (Nat.sub_le_sub_right (card_incEdges_le G v) 1)
        refine ⟨(eVar (e.1, (edgeSide G v e, Fin.castLE hle k)),
            !(splitMaskEquiv G hdeg2 v k).1 e),
          (sortLitClause_perm _).mem_iff.mpr
            (List.mem_map.mpr ⟨e, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩), ?_⟩
        dsimp only
        rw [hconst e.1 _ (⟨0, by omega⟩, ⟨0, Nat.two_pow_pos _⟩)]
        change fv e = !(splitMaskEquiv G hdeg2 v k).1 e
        cases h1 : fv e <;> cases h2 : (splitMaskEquiv G hdeg2 v k).1 e <;> simp [h1, h2] at he ⊢
    constructor
    · intro hpar
      funext v
      exact (hpar_v v).mp fun k => hpar _ (List.mem_flatMap.mpr ⟨v, List.mem_finRange v,
        List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩⟩)
    · intro hker cl hcl
      obtain ⟨v, -, hclv⟩ := List.mem_flatMap.mp hcl
      obtain ⟨k, -, rfl⟩ := List.mem_map.mp hclv
      exact (hpar_v v).mpr (congrFun hker v) k
  constructor
  · intro hall
    have hcyc : ∀ cl ∈ splitCycleClauses G, cl.eval σ = true := fun cl hcl =>
      hall cl (List.mem_append_right _ hcl)
    have hconst := hcyc_iff.mp hcyc
    exact ⟨hconst, (hpar_iff hconst).mp fun cl hcl => hall cl (List.mem_append_left _ hcl)⟩
  · rintro ⟨hconst, hker⟩ cl hcl
    rcases List.mem_append.mp hcl with hp | hc
    · exact (hpar_iff hconst).mpr hker cl hp
    · exact hcyc_iff.mpr hconst cl hc

private theorem card_subset_le_mul_copies {n : ℕ} {D : Type*} [Fintype D] [DecidableEq D]
    (G : RotationMap (Fin n) D)
    {Y : Finset (Fin ((nonLoopEdges G).card * (2 * 2 ^ (Fintype.card D - 1))))}
    {S : Finset G.edges}
    (hY : ∀ var ∈ Y, ((splitVarEquiv G).symm var).1.1 ∈ S) :
    Y.card ≤ S.card * (2 * 2 ^ (Fintype.card D - 1)) := by
  let eVar := splitVarEquiv G
  let eCopy := splitCopyEquiv (Fintype.card D)
  let t := 2 * 2 ^ (Fintype.card D - 1)
  have hsub : Y ⊆ S.biUnion fun e =>
      Finset.univ.filter fun var => (eVar.symm var).1.1 = e := by
    intro var hvar
    exact Finset.mem_biUnion.mpr ⟨(eVar.symm var).1.1, hY var hvar,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  calc Y.card
      ≤ (S.biUnion fun e => Finset.univ.filter fun var => (eVar.symm var).1.1 = e).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ e ∈ S, (Finset.univ.filter fun var => (eVar.symm var).1.1 = e).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ S, t := Finset.sum_le_sum fun e _ => by
        refine (Finset.card_le_card_of_injOn (fun var => eCopy (eVar.symm var).2)
          (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) ?_).trans (by simp [t])
        intro v₁ hv₁ v₂ hv₂ hEq
        have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hv₁)).2
        have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hv₂)).2
        exact eVar.symm.injective (Prod.ext (Subtype.ext (h1.trans h2.symm)) (eCopy.injective hEq))
    _ = S.card * t := by rw [Finset.sum_const, smul_eq_mul]

private theorem splitTseitin_model_card {n : ℕ} {D : Type*} [Fintype D] [DecidableEq D]
    (G : RotationMap (Fin n) D) (hdeg2 : ∀ v : Fin n, 2 ≤ (incEdges G v).card) :
    (Finset.univ.filter fun σ => (splitTseitinCNF G hdeg2).eval σ = true).card =
      Fintype.card {x : nonLoopEdges G → ZMod 2 // boundaryMap G (nonLoopEdges G) x = 0} := by
  let eVar := splitVarEquiv G
  have heval := splitTseitin_eval_iff G hdeg2
  let c₀ : Fin 2 × Fin (2 ^ (Fintype.card D - 1)) := (⟨0, by omega⟩, ⟨0, Nat.two_pow_pos _⟩)
  rw [Fintype.card_subtype]
  refine Finset.card_bij
    (fun σ _ => fun e : nonLoopEdges G => if σ (eVar (e, c₀)) then (1 : ZMod 2) else 0) ?_ ?_ ?_
  · intro σ hσ
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((heval σ).mp (Finset.mem_filter.mp hσ).2).2⟩
  · intro σ₁ hσ₁ σ₂ hσ₂ hEq
    have h1 := (heval σ₁).mp (Finset.mem_filter.mp hσ₁).2
    have h2 := (heval σ₂).mp (Finset.mem_filter.mp hσ₂).2
    funext var
    obtain ⟨⟨e, c⟩, rfl⟩ := eVar.surjective var
    rw [h1.1 e c c₀, h2.1 e c c₀]
    have hval := congrFun hEq e
    cases b1 : σ₁ (eVar (e, c₀)) <;> cases b2 : σ₂ (eVar (e, c₀)) <;>
      simp only [b1, b2, Bool.false_eq_true, ↓reduceIte] at hval ⊢
    all_goals exact absurd hval (by decide)
  · intro x hx
    let σ : Fin ((nonLoopEdges G).card * (2 * 2 ^ (Fintype.card D - 1))) → Bool :=
      fun var => decide (x (eVar.symm var).1 = 1)
    have hfn : (fun e : nonLoopEdges G =>
        if σ (eVar (e, c₀)) = true then (1 : ZMod 2) else 0) = x := by
      funext e
      simp only [σ, eVar.symm_apply_apply]
      have h01 : x e = 0 ∨ x e = 1 := by
        rcases x e with ⟨v, hv⟩; interval_cases v <;> [left; right] <;> rfl
      rcases h01 with h | h <;> rw [h] <;> decide
    refine ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (heval σ).mpr ⟨?_, ?_⟩⟩, hfn⟩
    · intro e c₁ c₂; simp [σ, eVar]
    · rw [hfn]; exact (Finset.mem_filter.mp hx).2

private theorem splitTseitin_expander_gap {n : ℕ} {D : Type*} [Fintype D] [DecidableEq D]
    (G : RotationMap (Fin n) D) (hn : 10000 ≤ n) (hD : 14400 ≤ Fintype.card D)
    (hlam : G.spectralExpansion ≤ 1 / 200)
    (X : Finset (Fin ((nonLoopEdges G).card * (2 * 2 ^ (Fintype.card D - 1)))))
    (hXbal : (nonLoopEdges G).card * (2 * 2 ^ (Fintype.card D - 1)) ≤ 3 * X.card ∧
      (nonLoopEdges G).card * (2 * 2 ^ (Fintype.card D - 1)) ≤ 3 * Xᶜ.card)
    (EA EB : Finset G.edges) (hEA_sub : EA ⊆ nonLoopEdges G) (hEB_sub : EB ⊆ nonLoopEdges G)
    (hEA_all : ∀ e ∈ EA, ∀ he : e ∈ nonLoopEdges G,
      ∀ c, splitVarEquiv G (⟨e, he⟩, c) ∈ X)
    (hEB_all : ∀ e ∈ EB, ∀ he : e ∈ nonLoopEdges G,
      ∀ c, splitVarEquiv G (⟨e, he⟩, c) ∉ X) :
    (n : ℝ) / 51 + ((n - 1 : ℕ) : ℝ) ≤
      (((nonLoopEdges G \ (EA ∪ EB)).card : ℕ) : ℝ) +
      ((n - Fintype.card (edgeSubgraph G EA).ConnectedComponent : ℕ) : ℝ) +
      ((n - Fintype.card (edgeSubgraph G EB).ConnectedComponent : ℕ) : ℝ) := by
  let E := nonLoopEdges G
  let Esplit := E \ (EA ∪ EB)
  let t := 2 * 2 ^ (Fintype.card D - 1)
  let cA := Fintype.card (edgeSubgraph G EA).ConnectedComponent
  let cB := Fintype.card (edgeSubgraph G EB).ConnectedComponent
  by_cases hsp : 2 * n ≤ Esplit.card
  · have : (2 * n : ℝ) ≤ (Esplit.card : ℝ) := by exact_mod_cast hsp
    have h1 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    linarith [Nat.cast_nonneg (α := ℝ) (n - cA), Nat.cast_nonneg (α := ℝ) (n - cB)]
  · push Not at hsp
    have ht_pos : 0 < t := Nat.mul_pos (by omega) (Nat.two_pow_pos _)
    have hbal_of : ∀ (Y : Finset (Fin (E.card * t))) (S : Finset G.edges),
        E.card * t ≤ 3 * Y.card → Y.card ≤ (S.card + Esplit.card) * t →
        E.card ≤ 3 * S.card + 6 * n := fun Y S hY1 hY2 => by
      have h2 : E.card * t ≤ (3 * (S.card + Esplit.card)) * t :=
        hY1.trans ((Nat.mul_le_mul_left 3 hY2).trans (by ring_nf; exact le_rfl))
      have h3 := Nat.le_of_mul_le_mul_right h2 ht_pos; omega
    have hX_le : X.card ≤ (EA.card + Esplit.card) * t :=
      (card_subset_le_mul_copies G (Y := X) (S := EA ∪ Esplit) fun var hvar => by
        by_contra hnot
        have heB : ((splitVarEquiv G).symm var).1.1 ∈ EB := by
          by_contra hnotB
          exact hnot (Finset.mem_union_right _ (Finset.mem_sdiff.mpr
            ⟨((splitVarEquiv G).symm var).1.2, fun h => (Finset.mem_union.mp h).elim
              (fun hA => hnot (Finset.mem_union_left _ hA)) hnotB⟩))
        exact hEB_all _ heB _ _ (((splitVarEquiv G).apply_symm_apply var).symm ▸ hvar)).trans
        (Nat.mul_le_mul_right t (Finset.card_union_le _ _))
    have hXc_le : Xᶜ.card ≤ (EB.card + Esplit.card) * t :=
      (card_subset_le_mul_copies G (Y := Xᶜ) (S := EB ∪ Esplit) fun var hvar => by
        by_contra hnot
        have heA : ((splitVarEquiv G).symm var).1.1 ∈ EA := by
          by_contra hnotA
          exact hnot (Finset.mem_union_right _ (Finset.mem_sdiff.mpr
            ⟨((splitVarEquiv G).symm var).1.2, fun h => (Finset.mem_union.mp h).elim
              hnotA (fun hB => hnot (Finset.mem_union_left _ hB))⟩))
        exact (Finset.mem_compl.mp hvar)
          (((splitVarEquiv G).apply_symm_apply var).symm ▸ hEA_all _ heA _ _) ).trans
        (Nat.mul_le_mul_right t (Finset.card_union_le _ _))
    have hcA_le : 51 * cA ≤ 25 * n :=
      card_components_le_of_expander G hn hD hlam EA hEA_sub (hbal_of X EA hXbal.1 hX_le)
    have hcB_le : 51 * cB ≤ 25 * n :=
      card_components_le_of_expander G hn hD hlam EB hEB_sub (hbal_of Xᶜ EB hXbal.2 hXc_le)
    have h1 : (51 : ℝ) * (cA : ℝ) ≤ (25 : ℝ) * (n : ℝ) := by exact_mod_cast hcA_le
    have h2 : (51 : ℝ) * (cB : ℝ) ≤ (25 : ℝ) * (n : ℝ) := by exact_mod_cast hcB_le
    rw [Nat.cast_sub (by omega : cA ≤ n), Nat.cast_sub (by omega : cB ≤ n),
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    linarith [Nat.cast_nonneg (α := ℝ) Esplit.card]

private theorem balancedRectangle_card_le_ker_prod {n : ℕ} {D : Type*} [Fintype D] [DecidableEq D]
    (G : RotationMap (Fin n) D) (hdeg2 : ∀ v : Fin n, 2 ≤ (incEdges G v).card)
    {R : Set (Fin ((nonLoopEdges G).card * (2 * 2 ^ (Fintype.card D - 1))) → Bool)}
    [DecidablePred (· ∈ R)]
    (X : Finset (Fin ((nonLoopEdges G).card * (2 * 2 ^ (Fintype.card D - 1)))))
    (σ₀ : Fin ((nonLoopEdges G).card * (2 * 2 ^ (Fintype.card D - 1))) → Bool)
    (hσ₀ : σ₀ ∈ R) (hmix : ∀ σ₁ ∈ R, ∀ σ₂ ∈ R, X.piecewise σ₁ σ₂ ∈ R)
    (hsub : R ⊆ (splitTseitinCNF G hdeg2).eval ⁻¹' {true}) :
    let E := nonLoopEdges G
    let eVar := splitVarEquiv G
    let EA := E.filter fun e => ∃ he : e ∈ E, ∀ c, eVar (⟨e, he⟩, c) ∈ X
    let EB := E.filter fun e => ∃ he : e ∈ E, ∀ c, eVar (⟨e, he⟩, c) ∉ X
    (Finset.univ.filter fun σ => σ ∈ R).card ≤
      Fintype.card {x : EA → ZMod 2 // boundaryMap G EA x = 0} *
        Fintype.card {x : EB → ZMod 2 // boundaryMap G EB x = 0} := by
  intro E eVar EA EB
  let d := Fintype.card D
  let c₀ : Fin 2 × Fin (2 ^ (d - 1)) := (⟨0, by omega⟩, ⟨0, Nat.two_pow_pos _⟩)
  have heval := splitTseitin_eval_iff G hdeg2
  have hEA_sub : EA ⊆ E := Finset.filter_subset _ _
  have hEB_sub : EB ⊆ E := Finset.filter_subset _ _
  let Esplit : Finset G.edges := E \ (EA ∪ EB)
  let toZ2 (b : Bool) : ZMod 2 := if b then 1 else 0
  have htoZ2_xor : ∀ b₁ b₂ b₀ : Bool,
      toZ2 (xor b₁ b₀) = toZ2 (xor b₂ b₀) → b₁ = b₂ := by decide
  have htoZ2_sub : ∀ b₁ b₀ : Bool, toZ2 b₁ - toZ2 b₀ = toZ2 (xor b₁ b₀) := by decide
  let diffX (σ : Fin (E.card * (2 * 2 ^ (d - 1))) → Bool) : EA → ZMod 2 := fun e =>
    toZ2 (xor (σ (eVar (⟨e.1, hEA_sub e.2⟩, c₀))) (σ₀ (eVar (⟨e.1, hEA_sub e.2⟩, c₀))))
  let diffY (σ : Fin (E.card * (2 * 2 ^ (d - 1))) → Bool) : EB → ZMod 2 := fun e =>
    toZ2 (xor (σ (eVar (⟨e.1, hEB_sub e.2⟩, c₀))) (σ₀ (eVar (⟨e.1, hEB_sub e.2⟩, c₀))))
  have hsplit_frozen : ∀ σ ∈ R, ∀ e : E, e.1 ∈ Esplit →
      σ (eVar (e, c₀)) = σ₀ (eVar (e, c₀)) := by
    intro σ hσ e he
    have hnotA : e.1 ∉ EA := fun h => (Finset.mem_sdiff.mp he).2 (Finset.mem_union_left _ h)
    have hnotB : e.1 ∉ EB := fun h => (Finset.mem_sdiff.mp he).2 (Finset.mem_union_right _ h)
    have hexA : ∃ cA, eVar (e, cA) ∈ X := by
      by_contra hall; push Not at hall; exact hnotB (Finset.mem_filter.mpr ⟨e.2, e.2, hall⟩)
    have hexB : ∃ cB, eVar (e, cB) ∉ X := by
      by_contra hall; push Not at hall; exact hnotA (Finset.mem_filter.mpr ⟨e.2, e.2, hall⟩)
    obtain ⟨cA, hcA⟩ := hexA; obtain ⟨cB, hcB⟩ := hexB
    have hmix_sat := (heval (X.piecewise σ σ₀)).mp (hsub (hmix σ hσ σ₀ hσ₀))
    have hσ_sat := (heval σ).mp (hsub hσ)
    have hσ0_sat := (heval σ₀).mp (hsub hσ₀)
    have h1 := Finset.piecewise_eq_of_mem X σ σ₀ hcA
    have h2 := Finset.piecewise_eq_of_notMem X σ σ₀ hcB
    rw [hσ_sat.1 e c₀ cA, ← h1, hmix_sat.1 e cA cB, h2, hσ0_sat.1 e cB c₀]
  have hdiff_ker : ∀ (S : Finset G.edges) (hS : S ⊆ E)
      (σ σ' : Fin (E.card * (2 * 2 ^ (d - 1))) → Bool),
      σ' ∈ R → (∀ e : E, e.1 ∈ S → σ' (eVar (e, c₀)) = σ (eVar (e, c₀))) →
      (∀ e : E, e.1 ∉ S → σ' (eVar (e, c₀)) = σ₀ (eVar (e, c₀))) →
      boundaryMap G S (fun e =>
        toZ2 (xor (σ (eVar (⟨e.1, hS e.2⟩, c₀))) (σ₀ (eVar (⟨e.1, hS e.2⟩, c₀))))) = 0 := by
    intro S hS σ σ' hσ' hIn hOut
    have hσ'_sat := (heval σ').mp (hsub hσ')
    have hσ0_sat := (heval σ₀).mp (hsub hσ₀)
    have hsub0 : boundaryMap G E
        (fun e => toZ2 (σ' (eVar (e, c₀))) - toZ2 (σ₀ (eVar (e, c₀)))) = 0 := by
      rw [show (fun e => toZ2 (σ' (eVar (e, c₀))) - toZ2 (σ₀ (eVar (e, c₀)))) =
          (fun e => toZ2 (σ' (eVar (e, c₀)))) - (fun e => toZ2 (σ₀ (eVar (e, c₀)))) from rfl,
        map_sub, hσ'_sat.2, hσ0_sat.2, sub_self]
    funext v
    rw [← congrFun hsub0 v]
    simp only [boundaryMap_apply]
    symm
    rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun e : E => e.1 ∈ S) (Finset.subset_univ _)]
    · refine Finset.sum_bij (fun e he => ⟨e.1, (Finset.mem_filter.mp he).2⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
        (fun e _ => ⟨⟨e.1, hS e.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩, rfl⟩)
        fun e he => ?_
      rw [hIn e (Finset.mem_filter.mp he).2]
      split_ifs
      · exact htoZ2_sub _ _
      · rfl
    · intro e _ hnotS
      rw [hOut e (by simpa using hnotS)]; simp
  have hdiffX_ker : ∀ σ ∈ R, boundaryMap G EA (diffX σ) = 0 := fun σ hσ =>
    hdiff_ker EA hEA_sub σ (X.piecewise σ σ₀) (hmix σ hσ σ₀ hσ₀)
      (fun e heA => Finset.piecewise_eq_of_mem _ _ _ ((Finset.mem_filter.mp heA).2.2 c₀))
      (fun e hnotA => by
        have hexB : ∃ cB, eVar (e, cB) ∉ X := by
          by_contra hall; push Not at hall; exact hnotA (Finset.mem_filter.mpr ⟨e.2, e.2, hall⟩)
        obtain ⟨cB, hcB⟩ := hexB
        rw [((heval (X.piecewise σ σ₀)).mp (hsub (hmix σ hσ σ₀ hσ₀))).1 e c₀ cB,
          Finset.piecewise_eq_of_notMem _ _ _ hcB, ((heval σ₀).mp (hsub hσ₀)).1 e cB c₀])
  have hdiffY_ker : ∀ σ ∈ R, boundaryMap G EB (diffY σ) = 0 := fun σ hσ =>
    hdiff_ker EB hEB_sub σ (X.piecewise σ₀ σ) (hmix σ₀ hσ₀ σ hσ)
      (fun e heB => Finset.piecewise_eq_of_notMem _ _ _ ((Finset.mem_filter.mp heB).2.2 c₀))
      (fun e hnotB => by
        have hexA : ∃ cA, eVar (e, cA) ∈ X := by
          by_contra hall; push Not at hall; exact hnotB (Finset.mem_filter.mpr ⟨e.2, e.2, hall⟩)
        obtain ⟨cA, hcA⟩ := hexA
        rw [((heval (X.piecewise σ₀ σ)).mp (hsub (hmix σ₀ hσ₀ σ hσ))).1 e c₀ cA,
          Finset.piecewise_eq_of_mem _ _ _ hcA, ((heval σ₀).mp (hsub hσ₀)).1 e cA c₀])
  rw [← Fintype.card_prod]
  let f : (Fin (E.card * (2 * 2 ^ (d - 1))) → Bool) →
      {x : EA → ZMod 2 // boundaryMap G EA x = 0} ×
      {x : EB → ZMod 2 // boundaryMap G EB x = 0} :=
    fun σ =>
      if h : σ ∈ R then (⟨diffX σ, hdiffX_ker σ h⟩, ⟨diffY σ, hdiffY_ker σ h⟩)
      else (⟨0, map_zero _⟩, ⟨0, map_zero _⟩)
  refine (Finset.card_le_card_of_injOn f
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) ?_).trans (by simp)
  intro σ₁ h1 σ₂ h2 hEq
  have hR1 : σ₁ ∈ R := (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2
  have hR2 : σ₂ ∈ R := (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2
  simp only [f, dite_eq_left hR1, dite_eq_left hR2] at hEq
  have hXeq := congrArg (fun p => p.1.1) hEq
  have hYeq := congrArg (fun p => p.2.1) hEq
  have hs1 := (heval σ₁).mp (hsub hR1)
  have hs2 := (heval σ₂).mp (hsub hR2)
  funext var
  obtain ⟨⟨e, c⟩, rfl⟩ := eVar.surjective var
  rw [hs1.1 e c c₀, hs2.1 e c c₀]
  by_cases heA : e.1 ∈ EA
  · exact htoZ2_xor _ _ _ (congrFun hXeq ⟨e.1, heA⟩)
  · by_cases heB : e.1 ∈ EB
    · exact htoZ2_xor _ _ _ (congrFun hYeq ⟨e.1, heB⟩)
    · have heS : e.1 ∈ Esplit := Finset.mem_sdiff.mpr ⟨e.2, by simp [heA, heB]⟩
      rw [hsplit_frozen σ₁ hR1 e heS, hsplit_frozen σ₂ hR2 e heS]

/-- Every balanced rectangle inside `(splitTseitinCNF G).eval ⁻¹' {true}` covers at most a
`2 ^ (-n / 51)` fraction of the models of `splitTseitinCNF G`. -/
private theorem balancedRectangle_card_le_splitTseitin {n : ℕ} {D : Type*} [Fintype D]
    [DecidableEq D] (G : RotationMap (Fin n) D) (hn : 10000 ≤ n) (hD : 14400 ≤ Fintype.card D)
    (hlam : G.spectralExpansion ≤ 1 / 200)
    (hdeg2 : ∀ v : Fin n, 2 ≤ (incEdges G v).card)
    {R : Set (Fin ((nonLoopEdges G).card * (2 * 2 ^ (Fintype.card D - 1))) → Bool)}
    [DecidablePred (· ∈ R)]
    (hR : IsBalancedRectangle R)
    (hsub : R ⊆ (splitTseitinCNF G hdeg2).eval ⁻¹' {true}) :
    ((Finset.univ.filter fun σ => σ ∈ R).card : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 51) ≤
      ((Finset.univ.filter fun σ => (splitTseitinCNF G hdeg2).eval σ = true).card : ℝ) := by
  let E := nonLoopEdges G
  let mE := E.card
  let d := Fintype.card D
  let t := 2 * 2 ^ (d - 1)
  let φ := splitTseitinCNF G hdeg2
  let eVar := splitVarEquiv G
  let c₀ : Fin 2 × Fin (2 ^ (d - 1)) := (⟨0, by omega⟩, ⟨0, Nat.two_pow_pos _⟩)
  let RFin := Finset.univ.filter fun σ : Fin (mE * t) → Bool => σ ∈ R
  let MFin := Finset.univ.filter fun σ : Fin (mE * t) → Bool => φ.eval σ = true
  have hM_card : MFin.card = Fintype.card {x : E → ZMod 2 // boundaryMap G E x = 0} :=
    splitTseitin_model_card G hdeg2
  change (RFin.card : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 51) ≤ (MFin.card : ℝ)
  by_cases hR_empty : RFin = ∅
  · rw [hR_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    exact Nat.cast_nonneg _
  obtain ⟨σ₀, hσ₀_mem⟩ := Finset.nonempty_iff_ne_empty.mpr hR_empty
  have hσ₀ : σ₀ ∈ R := (Finset.mem_filter.mp hσ₀_mem).2
  obtain ⟨X, hXbal, Aset, Bset, hReq⟩ := hR
  have hmix : ∀ σ₁ ∈ R, ∀ σ₂ ∈ R, X.piecewise σ₁ σ₂ ∈ R := by
    intro σ₁ h1 σ₂ h2
    rw [hReq] at h1 h2 ⊢
    refine ⟨?_, ?_⟩
    · convert h1.1 using 1; funext ⟨v, hv⟩; simp [Finset.piecewise_eq_of_mem _ _ _ hv]
    · convert h2.2 using 1; funext ⟨v, hv⟩
      have hnv : v ∉ X := hv
      simp [Finset.piecewise_eq_of_notMem _ _ _ hnv]
  let EA : Finset G.edges :=
    E.filter fun e => ∃ he : e ∈ E, ∀ c : Fin 2 × Fin (2 ^ (d - 1)), eVar (⟨e, he⟩, c) ∈ X
  let EB : Finset G.edges :=
    E.filter fun e => ∃ he : e ∈ E, ∀ c : Fin 2 × Fin (2 ^ (d - 1)), eVar (⟨e, he⟩, c) ∉ X
  have hEA_sub : EA ⊆ E := Finset.filter_subset _ _
  have hEB_sub : EB ⊆ E := Finset.filter_subset _ _
  have hdisj_AB : Disjoint EA EB := Finset.disjoint_left.mpr fun e hA hB =>
    (Finset.mem_filter.mp hB).2.2 c₀ ((Finset.mem_filter.mp hA).2.2 c₀)
  let Esplit : Finset G.edges := E \ (EA ∪ EB)
  have hcard_E : mE = EA.card + EB.card + Esplit.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.union_subset hEA_sub hEB_sub)
    rw [Finset.card_union_of_disjoint hdisj_AB] at h1; change E.card = _ + (E \ _).card; omega
  let kA := Fintype.card {x : EA → ZMod 2 // boundaryMap G EA x = 0}
  let kB := Fintype.card {x : EB → ZMod 2 // boundaryMap G EB x = 0}
  let cA := Fintype.card (edgeSubgraph G EA).ConnectedComponent
  let cB := Fintype.card (edgeSubgraph G EB).ConnectedComponent
  have hR_le_prod : RFin.card ≤ kA * kB :=
    balancedRectangle_card_le_ker_prod G hdeg2 X σ₀ hσ₀ hmix hsub
  have hkA := card_ker_boundary_le G EA
  have hkB := card_ker_boundary_le G EB
  have hkE := card_ker_boundary_ge (G := G) (S := E) Finset.Subset.rfl (by simp; omega)
  simp only [Fintype.card_fin] at hkA hkB hkE
  have hgap : (n : ℝ) / 51 + ((n - 1 : ℕ) : ℝ) ≤
      (Esplit.card : ℝ) + ((n - cA : ℕ) : ℝ) + ((n - cB : ℕ) : ℝ) :=
    splitTseitin_expander_gap G hn hD hlam X (by simpa [IsBalanced, Fintype.card_fin] using hXbal)
      EA EB hEA_sub hEB_sub
      (fun e heA _ c => (Finset.mem_filter.mp heA).2.2 c)
      (fun e heB _ c => (Finset.mem_filter.mp heB).2.2 c)
  have hpow_le : (RFin.card : ℝ) * (2 : ℝ) ^ ((n - cA : ℕ) + (n - cB : ℕ) + Esplit.card : ℝ) ≤
      (2 : ℝ) ^ (mE : ℝ) := by
    have hnat : RFin.card * 2 ^ ((n - cA) + (n - cB) + Esplit.card) ≤ 2 ^ mE := by
      calc RFin.card * 2 ^ ((n - cA) + (n - cB) + Esplit.card)
          ≤ (kA * kB) * (2 ^ (n - cA) * 2 ^ (n - cB) * 2 ^ Esplit.card) := by
            rw [pow_add, pow_add]; exact Nat.mul_le_mul_right _ hR_le_prod
        _ = (kA * 2 ^ (n - cA)) * (kB * 2 ^ (n - cB)) * 2 ^ Esplit.card := by ring
        _ ≤ 2 ^ EA.card * 2 ^ EB.card * 2 ^ Esplit.card :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul hkA hkB)
        _ = 2 ^ mE := by rw [← pow_add, ← pow_add, ← hcard_E]
    have hreal : (RFin.card : ℝ) * ((2 : ℝ) ^ ((n - cA) + (n - cB) + Esplit.card)) ≤
        (2 : ℝ) ^ mE := by exact_mod_cast hnat
    have hpow_eq : (2 : ℝ) ^ ((n - cA : ℕ) + (n - cB : ℕ) + Esplit.card : ℝ) =
        (2 : ℝ) ^ ((n - cA) + (n - cB) + Esplit.card) := by
      rw [← Real.rpow_natCast, Nat.cast_add, Nat.cast_add]
    rw [hpow_eq, Real.rpow_natCast]; exact hreal
  have hM_ge : (2 : ℝ) ^ (mE : ℝ) ≤ (2 : ℝ) ^ ((n - 1 : ℕ) : ℝ) * (MFin.card : ℝ) := by
    rw [hM_card, Real.rpow_natCast, Real.rpow_natCast]; exact_mod_cast hkE
  have hstep : (RFin.card : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 51 + ((n - 1 : ℕ) : ℝ)) ≤
      (2 : ℝ) ^ ((n - 1 : ℕ) : ℝ) * (MFin.card : ℝ) :=
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hgap]))
      (Nat.cast_nonneg _)).trans (hpow_le.trans hM_ge)
  rw [Real.rpow_add (by norm_num), ← mul_assoc, mul_comm ((2 : ℝ) ^ ((n - 1 : ℕ) : ℝ))] at hstep
  exact le_of_mul_le_mul_right hstep (Real.rpow_pos_of_pos (by norm_num) _)

/-- Any decomposable NNF (`DNNF`) computing `splitTseitinCNF G` has size at least
`2 ^ (n / 51)`. -/
private theorem dnnf_size_ge_splitTseitin {n : ℕ} {D : Type*} [Fintype D] [DecidableEq D]
    (G : RotationMap (Fin n) D) (hn : 10000 ≤ n) (hD : 14400 ≤ Fintype.card D)
    (hlam : G.spectralExpansion ≤ 1 / 200)
    (hdeg2 : ∀ v : Fin n, 2 ≤ (incEdges G v).card)
    {N : Type*} [Fintype N]
    (C : NNF (Fin ((nonLoopEdges G).card * (2 * 2 ^ (Fintype.card D - 1)))) N)
    (hdec : C.IsDecomposable)
    (hfun : ∀ x, C.toFun x = (splitTseitinCNF G hdeg2).eval x) :
    (2 : ℝ) ^ ((n : ℝ) / 51) ≤ (C.size : ℝ) := by
  classical
  let mE := (nonLoopEdges G).card
  let t := 2 * 2 ^ (Fintype.card D - 1)
  have h2_edges : 2 ≤ mE := by
    have hlb := (expander_nonLoop_bounds G hn hD hlam).2
    have hn_r : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hD_r : (14400 : ℝ) ≤ (Fintype.card D : ℝ) := by exact_mod_cast hD
    have hm_r : (2 : ℝ) ≤ (mE : ℝ) := by nlinarith
    exact_mod_cast hm_r
  have h2_vars : 2 ≤ Fintype.card (Fin (mE * t)) := by
    simp only [Fintype.card_fin]
    have ht : 1 ≤ t := Nat.mul_pos (by omega) (Nat.two_pow_pos _)
    nlinarith
  obtain ⟨R, hRbal, hRunion⟩ := C.exists_isCover hdec h2_vars
  let MFin := Finset.univ.filter fun σ : Fin (mE * t) → Bool =>
    (splitTseitinCNF G hdeg2).eval σ = true
  have hM_pos : 0 < MFin.card := by
    refine Finset.card_pos.mpr ⟨fun _ => false, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    exact (splitTseitin_eval_iff G hdeg2 _).mpr
      ⟨fun _ _ _ => rfl, by funext v; simp [boundaryMap_apply]⟩
  have hcov_card : MFin.card ≤ ∑ i : Fin C.size, (Finset.univ.filter fun σ => σ ∈ R i).card := by
    have hsub : MFin ⊆ Finset.univ.biUnion (fun i : Fin C.size =>
        Finset.univ.filter fun σ => σ ∈ R i) := by
      intro σ hσ
      have h1 : σ ∈ C.toFun ⁻¹' {true} := by
        simp only [Set.mem_preimage, Set.mem_singleton_iff, hfun]
        exact (Finset.mem_filter.mp hσ).2
      rw [← hRunion, Set.mem_iUnion] at h1
      obtain ⟨i, hi⟩ := h1
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hsum_le : ((MFin.card : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 51)) ≤
      (C.size : ℝ) * (MFin.card : ℝ) := by
    calc (MFin.card : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 51)
        ≤ (∑ i : Fin C.size, ((Finset.univ.filter fun σ => σ ∈ R i).card : ℝ)) *
            (2 : ℝ) ^ ((n : ℝ) / 51) := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by norm_num) _)
          exact_mod_cast hcov_card
      _ = ∑ i : Fin C.size,
            ((Finset.univ.filter fun σ => σ ∈ R i).card : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 51) :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ _i : Fin C.size, (MFin.card : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hsub_i : R i ⊆ (splitTseitinCNF G hdeg2).eval ⁻¹' {true} := by
            intro σ hσ
            have h1 : σ ∈ C.toFun ⁻¹' {true} := hRunion ▸ Set.mem_iUnion.mpr ⟨i, hσ⟩
            simpa [hfun] using h1
          exact balancedRectangle_card_le_splitTseitin G hn hD hlam hdeg2 (hRbal i) hsub_i
      _ = (C.size : ℝ) * (MFin.card : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hM_real : (0 : ℝ) < (MFin.card : ℝ) := by exact_mod_cast hM_pos
  nlinarith

end SplitTseitin

/-! ### Section 3: Lemma 13 — Exponential DNNF Lower Bound for `¬ ∃ Z D` of Weak Width 3 -/

section Lemma13

/-- **Lemma 13 (Weak Width Does Not Suffice)**:
there exist absolute constants `K ≥ 1` and `c > 0` such that for every `n : ℕ`, there exist
`m, V : ℕ` with `m + V ≤ K * (n + 1)` and a `WeakOBDD` `D` over `Fin m ⊕ Fin V` (with selector
variables `Z = Fin m` and free variables `Fin V`) of `weakWidth ≤ 3` such that every decomposable
NNF (`DNNF`) computing `x ↦ !decide (∃ z : Fin m → Bool, D.eval (Sum.elim z x) = true)`
(i.e. `¬ ∃ Z D`) has size at least `2 ^ (c * n)`. -/
theorem lemma13_weakWidth_obdd_dnnf_lowerBound :
    ∃ (K : ℕ) (c : ℝ), 1 ≤ K ∧ 0 < c ∧
      ∀ n : ℕ, ∃ (m V : ℕ) (D : WeakOBDD (Fin m ⊕ Fin V)),
        m + V ≤ K * (n + 1) ∧
        D.weakWidth ≤ 3 ∧
        ∀ {N : Type*} [Fintype N] (C : NNF (Fin V) N),
          C.IsDecomposable →
          (∀ x : Fin V → Bool,
            C.toFun x = !decide (∃ z : Fin m → Bool, D.eval (Sum.elim z x) = true)) →
          (2 : ℝ) ^ (c * (n : ℝ)) ≤ (C.size : ℝ) := by
  classical
  obtain ⟨texp, -, hDcard, hexp⟩ := exists_expander_pow_params
  let D := Fin texp → Fin 120
  let d := Fintype.card D
  let tcopy := 2 * 2 ^ (d - 1)
  let mult := 2 ^ (d - 1) + d * tcopy
  let K := 10000 * mult
  let c : ℝ := 1 / 51
  refine ⟨K, c, ?_, by norm_num, fun n => ?_⟩
  · have h1 : 1 ≤ 2 ^ (d - 1) := Nat.one_le_two_pow
    change 1 ≤ 10000 * (2 ^ (d - 1) + d * tcopy)
    omega
  · let nv := max n 10000
    have hnv_ge : 10000 ≤ nv := le_max_right n 10000
    have hnv_le : nv ≤ 10000 * (n + 1) := by omega
    let G : RotationMap (Fin nv) D := (Cslib.RotationMap.expander (Fin nv)).pow texp
    have hD2 : 2 ≤ Fintype.card D := by change 2 ≤ Fintype.card (Fin texp → Fin 120); omega
    have hlam : G.spectralExpansion ≤ 1 / 200 := hexp nv
    have hdeg2 : ∀ v : Fin nv, 2 ≤ (incEdges G v).card := fun v => by
      rw [card_incEdges_eq]
      exact (expander_nonLoop_bounds G hnv_ge hDcard hlam).1 v
    let φ := splitTseitinCNF G hdeg2
    have hsort := splitTseitin_strictSorted G hD2 hdeg2
    have hocc := splitTseitin_varOccurrences_le G hD2 hdeg2
    have hlen := splitTseitin_length_le G hdeg2
    let B := cnfToWeakOBDD φ hsort
    let D_obdd := B.neg
    refine ⟨φ.length, (nonLoopEdges G).card * tcopy, D_obdd, ?_, ?_, ?_⟩
    · have h2E : 2 * (nonLoopEdges G).card ≤ nv * d := by
        have htot := two_mul_card_nonLoopEdges_add_loops G
        change 2 * (nonLoopEdges G).card ≤ nv * Fintype.card D
        omega
      calc φ.length + (nonLoopEdges G).card * tcopy
          ≤ (nv * 2 ^ (d - 1) + (nonLoopEdges G).card * tcopy) + (nonLoopEdges G).card * tcopy :=
            Nat.add_le_add_right hlen _
        _ = nv * 2 ^ (d - 1) + (2 * (nonLoopEdges G).card) * tcopy := by ring
        _ ≤ nv * 2 ^ (d - 1) + (nv * d) * tcopy :=
            Nat.add_le_add_left (Nat.mul_le_mul_right tcopy h2E) _
        _ = mult * nv := by simp only [mult]; ring
        _ ≤ mult * (10000 * (n + 1)) := Nat.mul_le_mul_left mult hnv_le
        _ = K * (n + 1) := by simp only [K]; ring
    · rw [WeakOBDD.weakWidth_neg]
      exact (weakWidth_cnfToWeakOBDD_le φ hsort hocc).trans (by norm_num)
    · intro N _ C hdec hfun
      have hfun_φ : ∀ x, C.toFun x = φ.eval x := by
        intro x
        rw [hfun x, Bool.eq_iff_iff, Bool.not_eq_true', decide_eq_false_iff_not,
          ← forall_eval_cnfToWeakOBDD_iff φ hsort x]
        simp [D_obdd, B, WeakOBDD.eval_neg]
      have hlb := dnnf_size_ge_splitTseitin G hnv_ge hDcard hlam hdeg2 C hdec hfun_φ
      have hexp_le : c * (n : ℝ) ≤ (nv : ℝ) / 51 := by
        have hnnv : (n : ℝ) ≤ (nv : ℝ) := by exact_mod_cast le_max_left n 10000
        simp only [c]; linarith
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le).trans hlb

end Lemma13

end Papers.lipics_stacs_2019_18

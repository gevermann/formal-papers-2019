module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Gauwin, Anca Muscholl, Michael
   Raskin, "Minimization of visibly pushdown automata is NP-complete", arXiv:1907.09563,
   https://arxiv.org/abs/1907.09563, DOI: https://doi.org/10.23638/LMCS-16(1:14)2020. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.NP.Witness
public import Papers.arxiv_1907_09563.FinVPA
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Deterministic VPA Equivalence and `MinVPA ∈ NP`

Formalizes the polynomial-time equivalence test for deterministic visibly pushdown automata
(Alur–Madhusudan 2004, cited in the proof of Theorem `th:min` of arXiv:1907.09563) and proves
unconditionally under standard Lean axioms that `MinVPA ∈ NP`:

1. Abstract characterization of VPA non-emptiness via well-nested matched-call summary pairs
   (`VPA.WellNestedReach`) and call-plus-summary state reachability (`VPA.StateReach`).
2. Executable polynomial-time fixed-point algorithm `dvpaEquivBool` deciding language equivalence
   of two well-formed `FinDVPA`s over a common visibly pushdown alphabet via their completed
   symmetric-difference product VPA.
3. `MinVPA_mem_NP : MinVPA ∈ Cslib.Complexity.NP encMinVPA`, combining `dvpaEquivBool` with the
   `C.numStates ≤ N` padding shortcut and the `|Q| · |Σ_c|` stack-alphabet bound.
-/

public section

namespace Papers.arxiv_1907_09563

open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Part 1: Abstract VPA emptiness via well-nested summaries -/

namespace VPA

variable {αc αr αl Q Γ : Type*}

/-- Well-nested (same-stack) reachability relation on states of a VPA. -/
public inductive WellNestedReach (M : VPA αc αr αl Q Γ) : Q → Q → Prop
  | refl (p : Q) : M.WellNestedReach p p
  | internal {p q : Q} {a : αl} : M.intTrans p a q → M.WellNestedReach p q
  | trans {p r q : Q} : M.WellNestedReach p r → M.WellNestedReach r q → M.WellNestedReach p q
  | callRet {p p' q' q : Q} {c : αc} {r : αr} {γ : Γ} :
      M.callTrans p c p' γ → M.WellNestedReach p' q' → M.retTrans q' r γ q →
      M.WellNestedReach p q

/-- Arbitrary-stack state reachability: reflexive-transitive closure of well-nested summaries and
unmatched call transitions. -/
public inductive StateReach (M : VPA αc αr αl Q Γ) : Q → Q → Prop
  | refl (p : Q) : M.StateReach p p
  | wellNested {p r q : Q} :
      M.WellNestedReach p r → M.StateReach r q → M.StateReach p q
  | call {p p' q : Q} {c : αc} {γ : Γ} :
      M.callTrans p c p' γ → M.StateReach p' q → M.StateReach p q

public theorem WellNestedReach.exists_run {M : VPA αc αr αl Q Γ} {p q : Q}
    (h : M.WellNestedReach p q) :
    ∃ w, M.Run ⟨p, []⟩ w ⟨q, []⟩ := by
  induction h with
  | refl p => exact ⟨[], Run.nil _⟩
  | internal htr => exact ⟨[.internal _], Run.cons ⟨htr, rfl⟩ (Run.nil _)⟩
  | trans _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨u, hu⟩
    rcases ih₂ with ⟨v, hv⟩
    exact ⟨u ++ v, hu.trans hv⟩
  | @callRet p p' q' q c r γ hc _ hr ih =>
    rcases ih with ⟨u, hu⟩
    have hu' : M.Run ⟨p', [γ]⟩ u ⟨q', [γ]⟩ := by
      simpa using hu.append_stack (τ := [γ])
    have hstep1 : M.Step ⟨p, []⟩ (.call c) ⟨p', [γ]⟩ := ⟨γ, hc, rfl⟩
    have hstep2 : M.Step ⟨q', [γ]⟩ (.ret r) ⟨q, []⟩ := ⟨γ, rfl, hr⟩
    exact ⟨.call c :: (u ++ [.ret r]),
      Run.cons hstep1 (hu'.trans (Run.cons hstep2 (Run.nil _)))⟩

public theorem StateReach.exists_run {M : VPA αc αr αl Q Γ} {p q : Q}
    (h : M.StateReach p q) :
    ∃ w σ, M.Run ⟨p, []⟩ w ⟨q, σ⟩ := by
  induction h with
  | refl p => exact ⟨[], [], Run.nil _⟩
  | wellNested hwn _ ih =>
    rcases hwn.exists_run with ⟨u, hu⟩
    rcases ih with ⟨v, σ, hv⟩
    exact ⟨u ++ v, σ, hu.trans hv⟩
  | @call p p' q c γ hc _ ih =>
    rcases ih with ⟨v, σ, hv⟩
    have hv' : M.Run ⟨p', [γ]⟩ v ⟨q, σ ++ [γ]⟩ := by
      simpa using hv.append_stack (τ := [γ])
    exact ⟨.call c :: v, σ ++ [γ], Run.cons ⟨γ, hc, rfl⟩ hv'⟩

/-- Either a run starting above a bottom symbol `γ` never pops `γ`, or it decomposes at the first
return popping `γ`. -/
private lemma split_or_stay_above {M : VPA αc αr αl Q Γ} :
    ∀ (u : List (VPSymbol αc αr αl)) (p' : Q) (σ₀ : List Γ) (γ : Γ) (q : Q) (σ : List Γ),
      M.Run ⟨p', σ₀ ++ [γ]⟩ u ⟨q, σ⟩ →
      (∃ σ₁, σ = σ₁ ++ [γ] ∧ M.Run ⟨p', σ₀⟩ u ⟨q, σ₁⟩) ∨
      (∃ u₁ u₂ q' r q₁, u = u₁ ++ .ret r :: u₂ ∧
        M.Run ⟨p', σ₀⟩ u₁ ⟨q', []⟩ ∧ M.retTrans q' r γ q₁ ∧ M.Run ⟨q₁, []⟩ u₂ ⟨q, σ⟩)
  | [], p', σ₀, γ, q, σ, hrun => by
    cases hrun
    exact Or.inl ⟨σ₀, rfl, Run.nil _⟩
  | a :: u, p', σ₀, γ, q, σ, hrun => by
    cases hrun with
    | @cons _ c₂ _ _ _ hstep hrest =>
      rcases c₂ with ⟨p₂, σ₂⟩
      cases a with
      | call c =>
        rcases hstep with ⟨γ', hc, rfl⟩
        have hrest' : M.Run ⟨p₂, (γ' :: σ₀) ++ [γ]⟩ u ⟨q, σ⟩ := hrest
        rcases split_or_stay_above u p₂ (γ' :: σ₀) γ q σ hrest' with
          ⟨σ₁, rfl, hr⟩ | ⟨u₁, u₂, q', r, q₁, rfl, hr₁, hret, hr₂⟩
        · exact Or.inl ⟨σ₁, rfl, Run.cons ⟨γ', hc, rfl⟩ hr⟩
        · exact Or.inr ⟨.call c :: u₁, u₂, q', r, q₁, rfl,
            Run.cons ⟨γ', hc, rfl⟩ hr₁, hret, hr₂⟩
      | internal x =>
        rcases hstep with ⟨hi, rfl⟩
        rcases split_or_stay_above u p₂ σ₀ γ q σ hrest with
          ⟨σ₁, rfl, hr⟩ | ⟨u₁, u₂, q', r, q₁, rfl, hr₁, hret, hr₂⟩
        · exact Or.inl ⟨σ₁, rfl, Run.cons ⟨hi, rfl⟩ hr⟩
        · exact Or.inr ⟨.internal x :: u₁, u₂, q', r, q₁, rfl,
            Run.cons ⟨hi, rfl⟩ hr₁, hret, hr₂⟩
      | ret r =>
        rcases hstep with ⟨γ', hstack, hret⟩
        cases σ₀ with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at hstack
          rcases hstack with ⟨rfl, rfl⟩
          exact Or.inr ⟨[], u, p', r, p₂, rfl, Run.nil _, hret, hrest⟩
        | cons γ₀ σ₀' =>
          simp only [List.cons_append, List.cons.injEq] at hstack
          rcases hstack with ⟨rfl, rfl⟩
          rcases split_or_stay_above u p₂ σ₀' γ q σ hrest with
            ⟨σ₁, rfl, hr⟩ | ⟨u₁, u₂, q', r', q₁, rfl, hr₁, hret', hr₂⟩
          · exact Or.inl ⟨σ₁, rfl, Run.cons ⟨γ₀, rfl, hret⟩ hr⟩
          · exact Or.inr ⟨.ret r :: u₁, u₂, q', r', q₁, rfl,
              Run.cons ⟨γ₀, rfl, hret⟩ hr₁, hret', hr₂⟩

public theorem wellNestedReach_of_run_nil {M : VPA αc αr αl Q Γ} {p q : Q}
    {w : List (VPSymbol αc αr αl)} (hrun : M.Run ⟨p, []⟩ w ⟨q, []⟩) :
    M.WellNestedReach p q := by
  suffices h : ∀ n, ∀ (p q : Q) (w : List (VPSymbol αc αr αl)),
      w.length ≤ n → M.Run ⟨p, []⟩ w ⟨q, []⟩ → M.WellNestedReach p q from
    h w.length p q w le_rfl hrun
  intro n
  induction n with
  | zero =>
    intro p q w hlen hr
    cases w with
    | nil => cases hr; exact WellNestedReach.refl _
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro p q w hlen hr
    cases w with
    | nil => cases hr; exact WellNestedReach.refl _
    | cons a w' =>
      cases hr with
      | @cons _ c₂ _ _ _ hstep hrest =>
        rcases c₂ with ⟨p₂, σ₂⟩
        cases a with
        | internal x =>
          rcases hstep with ⟨hi, rfl⟩
          exact WellNestedReach.trans (WellNestedReach.internal hi)
            (ih p₂ q w' (by simpa using hlen) hrest)
        | ret r =>
          rcases hstep with ⟨γ, hnil, -⟩
          cases hnil
        | call c =>
          rcases hstep with ⟨γ, hc, rfl⟩
          rcases split_or_stay_above w' p₂ [] γ q [] hrest with
            ⟨σ₁, hnil, -⟩ | ⟨u₁, u₂, q', r, q₁, rfl, hr₁, hret, hr₂⟩
          · simp at hnil
          · have hlen₁ : u₁.length ≤ n := by
              simp only [List.length_cons, List.length_append] at hlen
              omega
            have hlen₂ : u₂.length ≤ n := by
              simp only [List.length_cons, List.length_append] at hlen
              omega
            have hwn₁ := ih p₂ q' u₁ hlen₁ hr₁
            have hwn₂ := ih q₁ q u₂ hlen₂ hr₂
            exact WellNestedReach.trans (WellNestedReach.callRet hc hwn₁ hret) hwn₂

public theorem stateReach_of_run {M : VPA αc αr αl Q Γ} {p q : Q} {σ : List Γ}
    {w : List (VPSymbol αc αr αl)} (hrun : M.Run ⟨p, []⟩ w ⟨q, σ⟩) :
    M.StateReach p q := by
  suffices h : ∀ n, ∀ (p q : Q) (σ : List Γ) (w : List (VPSymbol αc αr αl)),
      w.length ≤ n → M.Run ⟨p, []⟩ w ⟨q, σ⟩ → M.StateReach p q from
    h w.length p q σ w le_rfl hrun
  intro n
  induction n with
  | zero =>
    intro p q σ w hlen hr
    cases w with
    | nil => cases hr; exact StateReach.refl _
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro p q σ w hlen hr
    cases w with
    | nil => cases hr; exact StateReach.refl _
    | cons a w' =>
      cases hr with
      | @cons _ c₂ _ _ _ hstep hrest =>
        rcases c₂ with ⟨p₂, σ₂⟩
        cases a with
        | internal x =>
          rcases hstep with ⟨hi, rfl⟩
          exact StateReach.wellNested (WellNestedReach.internal hi)
            (ih p₂ q σ w' (by simpa using hlen) hrest)
        | ret r =>
          rcases hstep with ⟨γ, hnil, -⟩
          cases hnil
        | call c =>
          rcases hstep with ⟨γ, hc, rfl⟩
          rcases split_or_stay_above w' p₂ [] γ q σ hrest with
            ⟨σ₁, _, hr₁⟩ | ⟨u₁, u₂, q', r, q₁, rfl, hr₁, hret, hr₂⟩
          · exact StateReach.call hc (ih p₂ q σ₁ w' (by simpa using hlen) hr₁)
          · have hwn₁ : M.WellNestedReach p₂ q' := wellNestedReach_of_run_nil hr₁
            have hlen₂ : u₂.length ≤ n := by
              simp only [List.length_cons, List.length_append] at hlen
              omega
            exact StateReach.wellNested (WellNestedReach.callRet hc hwn₁ hret)
              (ih q₁ q σ u₂ hlen₂ hr₂)

public theorem stateReach_iff_exists_run {M : VPA αc αr αl Q Γ} {p q : Q} :
    M.StateReach p q ↔ ∃ w σ, M.Run ⟨p, []⟩ w ⟨q, σ⟩ :=
  ⟨StateReach.exists_run, fun ⟨_, _, h⟩ => stateReach_of_run h⟩

public theorem language_eq_zero_iff (M : VPA αc αr αl Q Γ) :
    M.language = 0 ↔ ∀ q₀ ∈ M.init, ∀ qf ∈ M.accept, ¬ M.StateReach q₀ qf := by
  constructor
  · intro hempty q₀ hq₀ qf hqf hreach
    obtain ⟨w, σ, hrun⟩ := hreach.exists_run
    have hw : w ∈ M.language := ⟨q₀, hq₀, qf, hqf, σ, hrun⟩
    rw [hempty] at hw
    exact Set.notMem_empty w hw
  · intro hno
    ext w
    change w ∈ M.language ↔ False
    rw [iff_false]
    rintro ⟨q₀, hq₀, qf, hqf, σ, hrun⟩
    exact hno q₀ hq₀ qf hqf (stateReach_of_run hrun)

end VPA

/-! ### Part 2: General monotone fixed-point lemma on fixed-length `List Bool` -/

private lemma monotone_bool_iter_fixpoint (L : ℕ) (step : List Bool → List Bool)
    (hmono : ∀ t₁ t₂, (∀ i < L, t₁.getD i false = true → t₂.getD i false = true) →
      ∀ i < L, (step t₁).getD i false = true → (step t₂).getD i false = true)
    (hinc : ∀ t i, i < L → t.getD i false = true → (step t).getD i false = true)
    (init : List Bool) :
    ∀ i < L, (step (step^[L] init)).getD i false = true → (step^[L] init).getD i false = true := by
  have hmono_iter : ∀ n t₁ t₂,
      (∀ i < L, t₁.getD i false = true → t₂.getD i false = true) →
      ∀ i < L, (step^[n] t₁).getD i false = true → (step^[n] t₂).getD i false = true := by
    intro n
    induction n with
    | zero => intro t₁ t₂ hle i hi h; exact hle i hi h
    | succ n ih =>
      intro t₁ t₂ hle i hi h
      rw [Function.iterate_succ_apply'] at h ⊢
      exact hmono _ _ (ih t₁ t₂ hle) i hi h
  have hstab : ∀ k, (∀ i < L, (step (step^[k] init)).getD i false = true →
        (step^[k] init).getD i false = true) →
      ∀ m, k ≤ m → ∀ i < L, (step (step^[m] init)).getD i false = true →
        (step^[m] init).getD i false = true := by
    intro k hk m hkm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
    induction d with
    | zero => simpa using hk
    | succ d ih =>
      have hprev := ih (Nat.le_add_right k d)
      intro i hi hstep
      have hsucc : step^[k + (d + 1)] init = step (step^[k + d] init) := by
        rw [← Nat.add_assoc, Function.iterate_succ_apply']
      rw [hsucc] at hstep ⊢
      exact hmono _ _ hprev i hi hstep
  by_contra hnot
  push Not at hnot
  have hstrict : ∀ k ≤ L, ∃ i < L,
      (step (step^[k] init)).getD i false = true ∧ (step^[k] init).getD i false = false := by
    intro k hk
    by_contra hno
    push Not at hno
    have hfix : ∀ i < L, (step (step^[k] init)).getD i false = true →
        (step^[k] init).getD i false = true := by
      intro i hi ht
      cases hb : (step^[k] init).getD i false
      · exact (hno i hi ht hb).elim
      · rfl
    rcases hnot with ⟨i, hi, h1, h2⟩
    exact h2 (hstab k hfix L hk i hi h1)
  let cnt : List Bool → ℕ := fun t => ((Finset.range L).filter fun i => t.getD i false = true).card
  have hcnt_step : ∀ k ≤ L, cnt (step^[k] init) + 1 ≤ cnt (step^[k + 1] init) := by
    intro k hk
    obtain ⟨i₀, hi₀, h1, h2⟩ := hstrict k hk
    have hsub : ((Finset.range L).filter fun i => (step^[k] init).getD i false = true) ⊂
        ((Finset.range L).filter fun i => (step^[k + 1] init).getD i false = true) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨i₀, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_range, Function.iterate_succ_apply']
          exact ⟨hi₀, h1⟩
        · simp only [Finset.mem_filter, Finset.mem_range, not_and]
          intro _ ht
          rw [h2] at ht
          cases ht
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_range, Function.iterate_succ_apply'] at hi ⊢
        exact ⟨hi.1, hinc _ i hi.1 hi.2⟩
    exact Finset.card_lt_card hsub
  have hcnt_ge : ∀ k ≤ L + 1, k ≤ cnt (step^[k] init) := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := hcnt_step k (by omega)
      omega
  have hle : cnt (step^[L + 1] init) ≤ L := by
    calc cnt (step^[L + 1] init) ≤ (Finset.range L).card := Finset.card_filter_le _ _
      _ = L := Finset.card_range L
  have hge := hcnt_ge (L + 1) le_rfl
  omega

private lemma monotone_bool_iter_ge_init (L : ℕ) (step : List Bool → List Bool)
    (hinc : ∀ t i, i < L → t.getD i false = true → (step t).getD i false = true)
    (init : List Bool) (n i : ℕ) (hi : i < L) (h : init.getD i false = true) :
    (step^[n] init).getD i false = true := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact hinc _ i hi ih

/-! ### Part 3: Executable polynomial-time DVPA equivalence checker -/

/-- Completed internal transition test for `C : FinDVPA` on completed states `s, s' ≤ C.numStates`
(where `C.numStates` encodes the dead state `none`). -/
@[expose]
public def compIntEq (C : FinDVPA) (s a s' : ℕ) : Bool :=
  if s < C.numStates then
    if s' < C.numStates then
      C.intTrans.any fun t => decide (t.1 = s) && decide (t.2.1 = a) && decide (t.2.2 = s')
    else
      decide (s' = C.numStates) &&
        !(C.intTrans.any fun t => decide (t.1 = s) && decide (t.2.1 = a))
  else
    decide (s = C.numStates) && decide (s' = C.numStates)

/-- Completed call-step test: `∃ g, C.complete.callTrans p c = some (p', g)`. -/
@[expose]
public def compCallEq (C : FinDVPA) (p c p' : ℕ) : Bool :=
  if p < C.numStates then
    if p' < C.numStates then
      C.callTrans.any fun t => decide (t.1 = p) && decide (t.2.1 = c) && decide (t.2.2.1 = p')
    else
      decide (p' = C.numStates) &&
        !(C.callTrans.any fun t => decide (t.1 = p) && decide (t.2.1 = c))
  else
    decide (p = C.numStates) && decide (p' = C.numStates)

/-- Completed matched call-return test: `∃ g, C.complete.callTrans p c = some (p', g) ∧
C.complete.retTrans q' r g = some q`. -/
@[expose]
public def compCallRetEq (C : FinDVPA) (p c p' q' r q : ℕ) : Bool :=
  (C.callTrans.any fun t =>
    decide (t.1 = p) && decide (t.2.1 = c) && decide (t.2.2.1 = p') &&
    if q' < C.numStates then
      if q < C.numStates then
        C.retTrans.any fun u =>
          decide (u.1 = q') && decide (u.2.1 = r) &&
          decide (u.2.2.1 = t.2.2.2) && decide (u.2.2.2 = q)
      else
        decide (q = C.numStates) &&
          !(C.retTrans.any fun u =>
            decide (u.1 = q') && decide (u.2.1 = r) && decide (u.2.2.1 = t.2.2.2))
    else
      decide (q' = C.numStates) && decide (q = C.numStates)) ||
  (decide (p' = C.numStates) && decide (q = C.numStates) &&
    (decide (p = C.numStates) ||
      (decide (p < C.numStates) &&
        !(C.callTrans.any fun t => decide (t.1 = p) && decide (t.2.1 = c)))))

/-- Completed accepting state test for `C : FinDVPA`. -/
@[expose]
public def compAcc (C : FinDVPA) (s : ℕ) : Bool :=
  decide (s < C.numStates) && C.accept.any fun q => decide (q = s)

/-- One monotone closure step for well-nested reachability of `symmDiff C₁ C₂`, represented as a
flat `List Bool` of length `S * S` where `S = (C₁.numStates + 1) * (C₂.numStates + 1)`. -/
@[expose]
public def summaryStep (p : FinDVPA × FinDVPA) (tbl : List Bool) : List Bool :=
  let C₁ := p.1
  let C₂ := p.2
  let S₁ := C₁.numStates + 1
  let S₂ := C₂.numStates + 1
  let S := S₁ * S₂
  (List.range (S * S)).map fun idx =>
    let u := idx / S
    let v := idx % S
    tbl.getD idx false ||
    decide (u = v) ||
    ((List.range C₁.numInt).any fun a =>
      compIntEq C₁ (u / S₂) a (v / S₂) && compIntEq C₂ (u % S₂) a (v % S₂)) ||
    ((List.range S).any fun r =>
      tbl.getD (u * S + r) false && tbl.getD (r * S + v) false) ||
    ((List.range C₁.numCall).any fun c =>
      (List.range C₁.numRet).any fun r =>
        (List.range S).any fun u' =>
          (List.range S).any fun v' =>
            tbl.getD (u' * S + v') false &&
            compCallRetEq C₁ (u / S₂) c (u' / S₂) (v' / S₂) r (v / S₂) &&
            compCallRetEq C₂ (u % S₂) c (u' % S₂) (v' % S₂) r (v % S₂))

/-- Least fixed point of `summaryStep` computed in `S * S` iterations. -/
@[expose]
public def summaryClosure (p : FinDVPA × FinDVPA) : List Bool :=
  let S := (p.1.numStates + 1) * (p.2.numStates + 1)
  (summaryStep p)^[S * S] (List.replicate (S * S) false)

/-- One monotone step for state reachability of `symmDiff C₁ C₂` from its initial pair. -/
@[expose]
public def reachStep (par : (FinDVPA × FinDVPA) × List Bool) (reach : List Bool) : List Bool :=
  let C₁ := par.1.1
  let C₂ := par.1.2
  let sumTbl := par.2
  let S₁ := C₁.numStates + 1
  let S₂ := C₂.numStates + 1
  let S := S₁ * S₂
  (List.range S).map fun v =>
    reach.getD v false ||
    (decide (v / S₂ = C₁.init) && decide (v % S₂ = C₂.init)) ||
    ((List.range S).any fun u =>
      reach.getD u false &&
      (sumTbl.getD (u * S + v) false ||
        (List.range C₁.numCall).any fun c =>
          compCallEq C₁ (u / S₂) c (v / S₂) && compCallEq C₂ (u % S₂) c (v % S₂)))

/-- Least fixed point of `reachStep` computed in `S` iterations. -/
@[expose]
public def reachClosure (p : FinDVPA × FinDVPA) : List Bool :=
  let S := (p.1.numStates + 1) * (p.2.numStates + 1)
  (reachStep (p, summaryClosure p))^[S] (List.replicate S false)

/-- Executable polynomial-time equivalence test for two well-formed `FinDVPA`s over the same
visibly pushdown alphabet. -/
@[expose]
public def dvpaEquivBool (C₁ C₂ : FinDVPA) : Bool :=
  let S₁ := C₁.numStates + 1
  let S₂ := C₂.numStates + 1
  let S := S₁ * S₂
  let reach := reachClosure (C₁, C₂)
  !((List.range S).any fun v =>
    reach.getD v false && (compAcc C₁ (v / S₂) != compAcc C₂ (v % S₂)))

/-- Length of `summaryStep` output table is always `((|Q₁|+1)(|Q₂|+1))²`. -/
public theorem length_summaryStep (p : FinDVPA × FinDVPA) (tbl : List Bool) :
    (summaryStep p tbl).length =
      ((p.1.numStates + 1) * (p.2.numStates + 1)) *
        ((p.1.numStates + 1) * (p.2.numStates + 1)) := by
  simp [summaryStep]

/-- Length of `reachStep` output table is always `(|Q₁|+1)(|Q₂|+1)`. -/
public theorem length_reachStep (par : (FinDVPA × FinDVPA) × List Bool) (reach : List Bool) :
    (reachStep par reach).length = (par.1.1.numStates + 1) * (par.1.2.numStates + 1) := by
  simp [reachStep]

/-! ### Correctness of `dvpaEquivBool` -/

/-- Decode a natural number `s ≤ n` as `Option (Fin n)` (`n` maps to `none`). -/
private def natToOptFin (n s : ℕ) : Option (Fin n) :=
  if h : s < n then some ⟨s, h⟩ else none

private abbrev optFinToNat {n : ℕ} : Option (Fin n) → ℕ
  | some q => q.val
  | none => n

private lemma optFinToNat_lt {n : ℕ} (o : Option (Fin n)) : optFinToNat o < n + 1 := by
  cases o with
  | none => simp only [optFinToNat]; omega
  | some q => simp only [optFinToNat]; have := q.isLt; omega

private lemma natToOptFin_optFinToNat {n : ℕ} (o : Option (Fin n)) :
    natToOptFin n (optFinToNat o) = o := by
  cases o with
  | none => simp [natToOptFin, optFinToNat]
  | some q => simp [natToOptFin, optFinToNat, q.isLt]

private lemma optFinToNat_natToOptFin {n s : ℕ} (hs : s < n + 1) :
    optFinToNat (natToOptFin n s) = s := by
  unfold natToOptFin
  split_ifs with h
  · rfl
  · simp [optFinToNat]; omega

private lemma mul_add_div_right (a b d : ℕ) (hb : b < d) : (a * d + b) / d = a := by
  have hd : 0 < d := by omega
  rw [Nat.mul_comm a d, Nat.mul_add_div hd, Nat.div_eq_of_lt hb, Nat.add_zero]

private lemma mul_add_mod_right (a b d : ℕ) (hb : b < d) : (a * d + b) % d = b := by
  rw [Nat.mul_comm a d, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]

private lemma mul_add_lt_mul {a b d : ℕ} (ha : a < d) (hb : b < d) : a * d + b < d * d := by
  nlinarith

private lemma fin_eqRec_val {m n : ℕ} (h : m = n) (a : Fin m) : (h ▸ a : Fin n).val = a.val := by
  cases h; rfl

private lemma toDVPA_intTrans_eq_some_iff {C : FinDVPA} (h : C.WellFormed)
    (q q' : Fin C.numStates) (a : Fin C.numInt) :
    (C.toDVPA h).intTrans q a = some q' ↔ (q.val, a.val, q'.val) ∈ C.intTrans :=
  FinDVPA.toDVPA_intTrans_eq_some_iff h q a q'

private lemma toDVPA_intTrans_eq_none_iff {C : FinDVPA} (h : C.WellFormed)
    (q : Fin C.numStates) (a : Fin C.numInt) :
    (C.toDVPA h).intTrans q a = none ↔
      ∀ t ∈ C.intTrans, ¬ (t.1 = q.val ∧ t.2.1 = a.val) := by
  constructor
  · rintro hnone ⟨x, y, z⟩ ht ⟨rfl, rfl⟩
    have hb := h.intTrans_bounds ht
    have hsome := (toDVPA_intTrans_eq_some_iff h q ⟨z, hb.2.2⟩ a).2 ht
    rw [hnone] at hsome
    cases hsome
  · intro hno
    cases htr : (C.toDVPA h).intTrans q a with
    | none => rfl
    | some q' =>
      have hm := (toDVPA_intTrans_eq_some_iff h q q' a).1 htr
      exact (hno _ hm ⟨rfl, rfl⟩).elim

private lemma toDVPA_callTrans_eq_some_iff {C : FinDVPA} (h : C.WellFormed)
    (q q' : Fin C.numStates) (c : Fin C.numCall) (γ : Fin C.numStack) :
    (C.toDVPA h).callTrans q c = some (q', γ) ↔
      (q.val, c.val, q'.val, γ.val) ∈ C.callTrans :=
  FinDVPA.toDVPA_callTrans_eq_some_iff h q c q' γ

private lemma toDVPA_callTrans_eq_none_iff {C : FinDVPA} (h : C.WellFormed)
    (q : Fin C.numStates) (c : Fin C.numCall) :
    (C.toDVPA h).callTrans q c = none ↔
      ∀ t ∈ C.callTrans, ¬ (t.1 = q.val ∧ t.2.1 = c.val) := by
  constructor
  · rintro hnone ⟨x, y, z, w⟩ ht ⟨rfl, rfl⟩
    have hb := h.callTrans_bounds ht
    have hsome := (toDVPA_callTrans_eq_some_iff h q ⟨z, hb.2.2.1⟩ c ⟨w, hb.2.2.2⟩).2 ht
    rw [hnone] at hsome
    cases hsome
  · intro hno
    cases htr : (C.toDVPA h).callTrans q c with
    | none => rfl
    | some p =>
      have hm := (toDVPA_callTrans_eq_some_iff h q p.1 c p.2).1 htr
      exact (hno _ hm ⟨rfl, rfl⟩).elim

private lemma toDVPA_retTrans_eq_some_iff {C : FinDVPA} (h : C.WellFormed)
    (q q' : Fin C.numStates) (r : Fin C.numRet) (γ : Fin C.numStack) :
    (C.toDVPA h).retTrans q r γ = some q' ↔
      (q.val, r.val, γ.val, q'.val) ∈ C.retTrans :=
  FinDVPA.toDVPA_retTrans_eq_some_iff h q r γ q'

private lemma toDVPA_retTrans_eq_none_iff {C : FinDVPA} (h : C.WellFormed)
    (q : Fin C.numStates) (r : Fin C.numRet) (γ : Fin C.numStack) :
    (C.toDVPA h).retTrans q r γ = none ↔
      ∀ t ∈ C.retTrans, ¬ (t.1 = q.val ∧ t.2.1 = r.val ∧ t.2.2.1 = γ.val) := by
  constructor
  · rintro hnone ⟨x, y, z, w⟩ ht ⟨rfl, rfl, rfl⟩
    have hb := h.retTrans_bounds ht
    have hsome := (toDVPA_retTrans_eq_some_iff h q ⟨w, hb.2.2.2⟩ r γ).2 ht
    rw [hnone] at hsome
    cases hsome
  · intro hno
    cases htr : (C.toDVPA h).retTrans q r γ with
    | none => rfl
    | some q' =>
      have hm := (toDVPA_retTrans_eq_some_iff h q q' r γ).1 htr
      exact (hno _ hm ⟨rfl, rfl, rfl⟩).elim

private lemma toDVPAOf_complete_intTrans {C : FinDVPA} (h : C.WellFormed) {nc nr nl : ℕ}
    (hc : C.numCall = nc) (hr : C.numRet = nr) (hl : C.numInt = nl)
    (o : Option (Fin C.numStates)) (a : Fin nl) :
    (C.toDVPAOf h hc hr hl).complete.intTrans o a =
      (C.toDVPA h).complete.intTrans o (hl ▸ a) := by
  cases hc; cases hr; cases hl; rfl

private lemma toDVPAOf_complete_callTrans {C : FinDVPA} (h : C.WellFormed) {nc nr nl : ℕ}
    (hc : C.numCall = nc) (hr : C.numRet = nr) (hl : C.numInt = nl)
    (o : Option (Fin C.numStates)) (c : Fin nc) :
    (C.toDVPAOf h hc hr hl).complete.callTrans o c =
      (C.toDVPA h).complete.callTrans o (hc ▸ c) := by
  cases hc; cases hr; cases hl; rfl

private lemma toDVPAOf_complete_retTrans {C : FinDVPA} (h : C.WellFormed) {nc nr nl : ℕ}
    (hc : C.numCall = nc) (hr : C.numRet = nr) (hl : C.numInt = nl)
    (o : Option (Fin C.numStates)) (r : Fin nr) (g : Option (Fin C.numStack)) :
    (C.toDVPAOf h hc hr hl).complete.retTrans o r g =
      (C.toDVPA h).complete.retTrans o (hr ▸ r) g := by
  cases hc; cases hr; cases hl; rfl

private lemma toDVPAOf_complete_accept {C : FinDVPA} (h : C.WellFormed) {nc nr nl : ℕ}
    (hc : C.numCall = nc) (hr : C.numRet = nr) (hl : C.numInt = nl)
    (o : Option (Fin C.numStates)) :
    (C.toDVPAOf h hc hr hl).complete.accept o ↔ (C.toDVPA h).complete.accept o := by
  cases hc; cases hr; cases hl; rfl

private lemma toDVPAOf_init {C : FinDVPA} (h : C.WellFormed) {nc nr nl : ℕ}
    (hc : C.numCall = nc) (hr : C.numRet = nr) (hl : C.numInt = nl) :
    (C.toDVPAOf h hc hr hl).init = ⟨C.init, h.init_lt⟩ := by
  cases hc; cases hr; cases hl; rfl

private lemma compAcc_iff {C : FinDVPA} (h : C.WellFormed) (o : Option (Fin C.numStates)) :
    compAcc C (optFinToNat o) = true ↔ (C.toDVPA h).complete.accept o := by
  cases o with
  | none => simp [compAcc, optFinToNat, DVPA.complete_accept_none]
  | some q =>
    simp [compAcc, optFinToNat, q.isLt, DVPA.complete_accept_some, FinDVPA.toDVPA_accept,
      List.any_eq_true]

private lemma compIntEq_iff {C : FinDVPA} (h : C.WellFormed)
    (o o' : Option (Fin C.numStates)) (a : Fin C.numInt) :
    compIntEq C (optFinToNat o) a.val (optFinToNat o') = true ↔
      (C.toDVPA h).complete.intTrans o a = some o' := by
  cases o with
  | none =>
    cases o' with
    | none => simp [compIntEq, optFinToNat, DVPA.complete_intTrans_none]
    | some q' =>
      have hlt := q'.isLt
      simp [compIntEq, optFinToNat, DVPA.complete_intTrans_none, Nat.ne_of_lt hlt]
  | some q =>
    simp only [compIntEq, optFinToNat, q.isLt, ite_true, DVPA.complete_intTrans_some]
    cases o' with
    | none =>
      simp only [lt_self_iff_false, ite_false, decide_true, Bool.true_and, Bool.not_eq_true',
        List.any_eq_false, Bool.and_eq_true, decide_eq_true_eq]
      cases htr : (C.toDVPA h).intTrans q a with
      | none =>
        simp only [iff_true]
        exact (toDVPA_intTrans_eq_none_iff h q a).1 htr
      | some q' =>
        simp only [Option.some.injEq, reduceCtorEq, iff_false, not_forall, not_not]
        exact ⟨(q.val, a.val, q'.val), (toDVPA_intTrans_eq_some_iff h q q' a).1 htr, rfl, rfl⟩
    | some q' =>
      simp only [q'.isLt, ite_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      cases htr : (C.toDVPA h).intTrans q a with
      | none =>
        simp only [Option.some.injEq, reduceCtorEq, iff_false, not_exists, not_and]
        intro t ht h12 _
        exact (toDVPA_intTrans_eq_none_iff h q a).1 htr t ht h12
      | some q'' =>
        simp only [Option.some.injEq]
        have hmem := (toDVPA_intTrans_eq_some_iff h q q'' a).1 htr
        constructor
        · rintro ⟨⟨x, y, z⟩, ht, ⟨rfl, rfl⟩, rfl⟩
          exact Fin.ext (h.intTrans_det hmem ht)
        · intro heq
          subst heq
          exact ⟨(q.val, a.val, q''.val), hmem, ⟨rfl, rfl⟩, rfl⟩

private lemma compCallEq_iff {C : FinDVPA} (h : C.WellFormed)
    (o o' : Option (Fin C.numStates)) (c : Fin C.numCall) :
    compCallEq C (optFinToNat o) c.val (optFinToNat o') = true ↔
      ∃ g, (C.toDVPA h).complete.callTrans o c = some (o', g) := by
  cases o with
  | none =>
    cases o' with
    | none => simp [compCallEq, optFinToNat, DVPA.complete_callTrans_none]
    | some q' =>
      have hlt := q'.isLt
      simp [compCallEq, optFinToNat, DVPA.complete_callTrans_none, Nat.ne_of_lt hlt]
  | some q =>
    simp only [compCallEq, optFinToNat, q.isLt, ite_true, DVPA.complete_callTrans_some]
    cases o' with
    | none =>
      simp only [lt_self_iff_false, ite_false, decide_true, Bool.true_and, Bool.not_eq_true',
        List.any_eq_false, Bool.and_eq_true, decide_eq_true_eq]
      cases htr : (C.toDVPA h).callTrans q c with
      | none =>
        simp only [Option.some.injEq, Prod.mk.injEq, true_and, exists_eq', iff_true]
        exact (toDVPA_callTrans_eq_none_iff h q c).1 htr
      | some p =>
        simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq, false_and, exists_false,
          iff_false, not_forall, not_not]
        exact ⟨(q.val, c.val, p.1.val, p.2.val),
          (toDVPA_callTrans_eq_some_iff h q p.1 c p.2).1 htr, rfl, rfl⟩
    | some q' =>
      simp only [q'.isLt, ite_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      cases htr : (C.toDVPA h).callTrans q c with
      | none =>
        simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq, false_and, exists_false,
          iff_false, not_exists, not_and]
        intro t ht h12 _
        exact (toDVPA_callTrans_eq_none_iff h q c).1 htr t ht h12
      | some p =>
        rcases p with ⟨q'', γ⟩
        simp only [Option.some.injEq, Prod.mk.injEq]
        have hmem := (toDVPA_callTrans_eq_some_iff h q q'' c γ).1 htr
        constructor
        · rintro ⟨⟨x, y, z, w⟩, ht, ⟨rfl, rfl⟩, rfl⟩
          exact ⟨some γ, Fin.ext (h.callTrans_det hmem ht).1, rfl⟩
        · rintro ⟨_, heq, -⟩
          subst heq
          exact ⟨(q.val, c.val, q''.val, γ.val), hmem, ⟨rfl, rfl⟩, rfl⟩

private lemma compCallRetEq_iff {C : FinDVPA} (h : C.WellFormed)
    (p p' q' q : Option (Fin C.numStates)) (c : Fin C.numCall) (r : Fin C.numRet) :
    compCallRetEq C (optFinToNat p) c.val (optFinToNat p') (optFinToNat q') r.val
      (optFinToNat q) = true ↔
      ∃ g, (C.toDVPA h).complete.callTrans p c = some (p', g) ∧
        (C.toDVPA h).complete.retTrans q' r g = some q := by
  unfold compCallRetEq
  rw [Bool.or_eq_true]
  cases p with
  | none =>
    have hno : ∀ t ∈ C.callTrans, t.1 ≠ C.numStates := by
      intro t ht heq
      have := (h.callTrans_bounds ht).1
      omega
    have hleft : (C.callTrans.any fun t =>
        decide (t.1 = C.numStates) && decide (t.2.1 = c.val) &&
        decide (t.2.2.1 = optFinToNat p') &&
        if optFinToNat q' < C.numStates then
          if optFinToNat q < C.numStates then
            C.retTrans.any fun u =>
              decide (u.1 = optFinToNat q') && decide (u.2.1 = r.val) &&
              decide (u.2.2.1 = t.2.2.2) && decide (u.2.2.2 = optFinToNat q)
          else
            decide (optFinToNat q = C.numStates) &&
              !(C.retTrans.any fun u =>
                decide (u.1 = optFinToNat q') && decide (u.2.1 = r.val) &&
                decide (u.2.2.1 = t.2.2.2))
        else
          decide (optFinToNat q' = C.numStates) &&
            decide (optFinToNat q = C.numStates)) = false := by
      rw [List.any_eq_false]
      intro t ht
      simp [hno t ht]
    rw [hleft]
    simp only [optFinToNat, Bool.false_eq_true, false_or, Bool.and_eq_true,
      Bool.or_eq_true, decide_eq_true_eq, true_or, and_true, DVPA.complete_callTrans_none]
    cases p' with
    | none =>
      cases q with
      | none => simp [DVPA.complete_retTrans_opt_none]
      | some qv => simp [DVPA.complete_retTrans_opt_none, Nat.ne_of_lt qv.isLt]
    | some pv =>
      simp [Nat.ne_of_lt pv.isLt]
  | some pv =>
    cases htr : (C.toDVPA h).callTrans pv c with
    | none =>
      have hno := (toDVPA_callTrans_eq_none_iff h pv c).1 htr
      have hleft : (C.callTrans.any fun t =>
          decide (t.1 = pv.val) && decide (t.2.1 = c.val) &&
          decide (t.2.2.1 = optFinToNat p') &&
          if optFinToNat q' < C.numStates then
            if optFinToNat q < C.numStates then
              C.retTrans.any fun u =>
                decide (u.1 = optFinToNat q') && decide (u.2.1 = r.val) &&
                decide (u.2.2.1 = t.2.2.2) && decide (u.2.2.2 = optFinToNat q)
            else
              decide (optFinToNat q = C.numStates) &&
                !(C.retTrans.any fun u =>
                  decide (u.1 = optFinToNat q') && decide (u.2.1 = r.val) &&
                  decide (u.2.2.1 = t.2.2.2))
          else
            decide (optFinToNat q' = C.numStates) &&
              decide (optFinToNat q = C.numStates)) = false := by
        rw [List.any_eq_false]
        intro t ht
        by_cases h1 : t.1 = pv.val
        · by_cases h2 : t.2.1 = c.val
          · exact (hno t ht ⟨h1, h2⟩).elim
          · simp [h2]
        · simp [h1]
      have hnotany : (!(C.callTrans.any fun t =>
          decide (t.1 = pv.val) && decide (t.2.1 = c.val))) = true := by
        rw [Bool.not_eq_true', List.any_eq_false]
        intro t ht
        by_cases h1 : t.1 = pv.val
        · by_cases h2 : t.2.1 = c.val
          · exact (hno t ht ⟨h1, h2⟩).elim
          · simp [h2]
        · simp [h1]
      rw [hleft, hnotany]
      simp only [optFinToNat, Bool.false_eq_true, false_or, Bool.and_eq_true,
        Bool.or_eq_true, decide_eq_true_eq, pv.isLt, and_true, or_true,
        DVPA.complete_callTrans_some, htr]
      cases p' with
      | none =>
        cases q with
        | none => simp [DVPA.complete_retTrans_opt_none]
        | some qv => simp [DVPA.complete_retTrans_opt_none, Nat.ne_of_lt qv.isLt]
      | some p'v => simp [Nat.ne_of_lt p'v.isLt]
    | some pg =>
      rcases pg with ⟨p₀, γ⟩
      have hmem := (toDVPA_callTrans_eq_some_iff h pv p₀ c γ).1 htr
      have hany : (C.callTrans.any fun t =>
          decide (t.1 = pv.val) && decide (t.2.1 = c.val)) = true :=
        List.any_eq_true.2 ⟨(pv.val, c.val, p₀.val, γ.val), hmem, by simp⟩
      have hright : (decide (optFinToNat p' = C.numStates) &&
          decide (optFinToNat q = C.numStates) &&
          (decide (pv.val = C.numStates) || (decide (pv.val < C.numStates) &&
            !(C.callTrans.any fun t =>
              decide (t.1 = pv.val) && decide (t.2.1 = c.val))))) = false := by
        simp [hany, Nat.ne_of_lt pv.isLt]
      rw [hright]
      simp only [optFinToNat, Bool.false_eq_true, or_false, DVPA.complete_callTrans_some, htr]
      rw [List.any_eq_true]
      constructor
      · rintro ⟨⟨x, y, z, w⟩, ht, hcond⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        rcases hcond with ⟨⟨⟨hx, hy⟩, hp'⟩, hretc⟩
        subst hx; subst hy
        obtain ⟨hz, hw⟩ := h.callTrans_det hmem ht
        subst hz; subst hw
        have hp'eq : p' = some p₀ := by
          cases p' with
          | none => dsimp only at hp'; have := p₀.isLt; omega
          | some p'v => exact congrArg some (Fin.ext hp'.symm)
        subst hp'eq
        refine ⟨some γ, rfl, ?_⟩
        cases q' with
        | none =>
          simp only [lt_self_iff_false, ite_false, Bool.and_eq_true,
            decide_eq_true_eq, true_and] at hretc
          cases q with
          | none => exact DVPA.complete_retTrans_none _ _ _
          | some qv => dsimp only at hretc; have := qv.isLt; omega
        | some q'v =>
          simp only [q'v.isLt, ite_true] at hretc
          cases q with
          | none =>
            simp only [lt_self_iff_false, ite_false, decide_true, Bool.true_and,
              Bool.not_eq_true', List.any_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hretc
            have hnone : (C.toDVPA h).retTrans q'v r γ = none := by
              rw [toDVPA_retTrans_eq_none_iff]
              rintro u hu ⟨h1, h2, h3⟩
              exact hretc u hu ⟨⟨h1, h2⟩, h3⟩
            simp [DVPA.complete_retTrans_some_some, hnone]
          | some qv =>
            simp only [qv.isLt, ite_true, List.any_eq_true, Bool.and_eq_true,
              decide_eq_true_eq] at hretc
            rcases hretc with ⟨⟨a₁, a₂, a₃, a₄⟩, hu, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩
            dsimp only at h1 h2 h3 h4
            subst h1; subst h2; subst h3; subst h4
            have hrtr := (toDVPA_retTrans_eq_some_iff h q'v qv r γ).2 hu
            simp [DVPA.complete_retTrans_some_some, hrtr]
      · rintro ⟨g, hcall, hret⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at hcall
        rcases hcall with ⟨hp'eq, hgeq⟩
        subst hp'eq; subst hgeq
        refine ⟨(pv.val, c.val, p₀.val, γ.val), hmem, ?_⟩
        simp only [decide_true, Bool.and_self, Bool.true_and]
        cases q' with
        | none =>
          rw [DVPA.complete_retTrans_none] at hret
          simp only [Option.some.injEq] at hret
          subst hret
          simp
        | some q'v =>
          rw [DVPA.complete_retTrans_some_some] at hret
          simp only [q'v.isLt, ite_true]
          cases hrt : (C.toDVPA h).retTrans q'v r γ with
          | none =>
            simp only [hrt, Option.some.injEq] at hret
            subst hret
            simp only [lt_self_iff_false, ite_false, decide_true, Bool.true_and,
              Bool.not_eq_true', List.any_eq_false, Bool.and_eq_true, decide_eq_true_eq]
            rintro u hu ⟨⟨h1, h2⟩, h3⟩
            exact (toDVPA_retTrans_eq_none_iff h q'v r γ).1 hrt u hu ⟨h1, h2, h3⟩
          | some q'' =>
            simp only [hrt, Option.some.injEq] at hret
            subst hret
            have hrm := (toDVPA_retTrans_eq_some_iff h q'v q'' r γ).1 hrt
            simp only [q''.isLt, ite_true, List.any_eq_true, Bool.and_eq_true,
              decide_eq_true_eq]
            exact ⟨(q'v.val, r.val, γ.val, q''.val), hrm, ⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩

private abbrev prodDec (C₁ C₂ : FinDVPA) (idx : ℕ) :
    Option (Fin C₁.numStates) × Option (Fin C₂.numStates) :=
  (natToOptFin C₁.numStates (idx / (C₂.numStates + 1)),
   natToOptFin C₂.numStates (idx % (C₂.numStates + 1)))

private abbrev prodEnc (C₁ C₂ : FinDVPA)
    (p : Option (Fin C₁.numStates) × Option (Fin C₂.numStates)) : ℕ :=
  optFinToNat p.1 * (C₂.numStates + 1) + optFinToNat p.2

private lemma prodEnc_lt (C₁ C₂ : FinDVPA)
    (p : Option (Fin C₁.numStates) × Option (Fin C₂.numStates)) :
    prodEnc C₁ C₂ p < (C₁.numStates + 1) * (C₂.numStates + 1) := by
  have h1 := optFinToNat_lt p.1
  have h2 := optFinToNat_lt p.2
  dsimp only [prodEnc]
  nlinarith

private lemma summaryStep_getD_iff (C₁ C₂ : FinDVPA) (tbl : List Bool) (idx : ℕ)
    (hidx : idx < ((C₁.numStates + 1) * (C₂.numStates + 1)) *
      ((C₁.numStates + 1) * (C₂.numStates + 1))) :
    (summaryStep (C₁, C₂) tbl).getD idx false = true ↔
      tbl.getD idx false = true ∨
      idx / ((C₁.numStates + 1) * (C₂.numStates + 1)) =
        idx % ((C₁.numStates + 1) * (C₂.numStates + 1)) ∨
      (∃ a : Fin C₁.numInt,
        compIntEq C₁ (idx / ((C₁.numStates + 1) * (C₂.numStates + 1)) / (C₂.numStates + 1))
          a.val (idx % ((C₁.numStates + 1) * (C₂.numStates + 1)) / (C₂.numStates + 1)) = true ∧
        compIntEq C₂ (idx / ((C₁.numStates + 1) * (C₂.numStates + 1)) % (C₂.numStates + 1))
          a.val (idx % ((C₁.numStates + 1) * (C₂.numStates + 1)) % (C₂.numStates + 1)) = true) ∨
      (∃ r < (C₁.numStates + 1) * (C₂.numStates + 1),
        tbl.getD (idx / ((C₁.numStates + 1) * (C₂.numStates + 1)) *
          ((C₁.numStates + 1) * (C₂.numStates + 1)) + r) false = true ∧
        tbl.getD (r * ((C₁.numStates + 1) * (C₂.numStates + 1)) +
          idx % ((C₁.numStates + 1) * (C₂.numStates + 1))) false = true) ∨
      (∃ (c : Fin C₁.numCall) (r : Fin C₁.numRet),
        ∃ u' < (C₁.numStates + 1) * (C₂.numStates + 1),
        ∃ v' < (C₁.numStates + 1) * (C₂.numStates + 1),
          tbl.getD (u' * ((C₁.numStates + 1) * (C₂.numStates + 1)) + v') false = true ∧
          compCallRetEq C₁ (idx / ((C₁.numStates + 1) * (C₂.numStates + 1)) / (C₂.numStates + 1))
            c.val (u' / (C₂.numStates + 1)) (v' / (C₂.numStates + 1)) r.val
            (idx % ((C₁.numStates + 1) * (C₂.numStates + 1)) / (C₂.numStates + 1)) = true ∧
          compCallRetEq C₂ (idx / ((C₁.numStates + 1) * (C₂.numStates + 1)) % (C₂.numStates + 1))
            c.val (u' % (C₂.numStates + 1)) (v' % (C₂.numStates + 1)) r.val
            (idx % ((C₁.numStates + 1) * (C₂.numStates + 1)) % (C₂.numStates + 1)) = true) := by
  unfold summaryStep
  rw [List.getD_eq_getElem _ _ (by simpa using hidx)]
  simp only [List.getElem_map, List.getElem_range, Bool.or_eq_true, decide_eq_true_eq,
    List.any_eq_true, List.mem_range, Bool.and_eq_true, Fin.exists_iff, and_assoc, or_assoc,
    exists_prop]

private lemma summaryClosure_sound {C₁ C₂ : FinDVPA} (h₁ : C₁.WellFormed) (h₂ : C₂.WellFormed)
    (hc : C₂.numCall = C₁.numCall) (hr : C₂.numRet = C₁.numRet) (hl : C₂.numInt = C₁.numInt) :
    let D₁ := C₁.toDVPA h₁
    let D₂ := C₂.toDVPAOf h₂ hc hr hl
    let S := (C₁.numStates + 1) * (C₂.numStates + 1)
    ∀ n idx, idx < S * S →
      ((summaryStep (C₁, C₂))^[n] (List.replicate (S * S) false)).getD idx false = true →
      (DVPA.symmDiff D₁ D₂).toVPA.WellNestedReach
        (prodDec C₁ C₂ (idx / S)) (prodDec C₁ C₂ (idx % S)) := by
  intro D₁ D₂ S n
  have hS₁ : 0 < C₁.numStates + 1 := Nat.succ_pos _
  have hS₂ : 0 < C₂.numStates + 1 := Nat.succ_pos _
  have hS : 0 < S := Nat.mul_pos hS₁ hS₂
  have hD₂_eq := toDVPAOf_complete_intTrans h₂ hc hr hl
  have hD₂_call := toDVPAOf_complete_callTrans h₂ hc hr hl
  have hD₂_ret := toDVPAOf_complete_retTrans h₂ hc hr hl
  induction n with
  | zero =>
    intro idx hidx h
    rw [Function.iterate_zero_apply, List.getD_eq_getElem _ _ (by simp [hidx])] at h
    simp at h
  | succ n ih =>
    intro idx hidx h
    rw [Function.iterate_succ_apply', summaryStep_getD_iff C₁ C₂ _ idx hidx] at h
    have hu_lt : idx / S < S := Nat.div_lt_of_lt_mul hidx
    have hv_lt : idx % S < S := Nat.mod_lt idx hS
    rcases h with h | h | ⟨a, h1, h2⟩ | ⟨r, hr', h1, h2⟩ |
        ⟨c, r, u', hu', v', hv', ht, h1, h2⟩
    · exact ih idx hidx h
    · rw [h]; exact VPA.WellNestedReach.refl _
    · have h1' : D₁.complete.intTrans (prodDec C₁ C₂ (idx / S)).1 a =
          some (prodDec C₁ C₂ (idx % S)).1 := by
        rw [← compIntEq_iff h₁]
        have hq1 : idx / S / (C₂.numStates + 1) < C₁.numStates + 1 :=
          Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hq2 : idx % S / (C₂.numStates + 1) < C₁.numStates + 1 :=
          Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        dsimp only [prodDec]
        rw [optFinToNat_natToOptFin hq1, optFinToNat_natToOptFin hq2]
        exact h1
      have h2' : D₂.complete.intTrans (prodDec C₁ C₂ (idx / S)).2 a =
          some (prodDec C₁ C₂ (idx % S)).2 := by
        rw [hD₂_eq, ← compIntEq_iff h₂]
        have hr1 : idx / S % (C₂.numStates + 1) < C₂.numStates + 1 := Nat.mod_lt _ hS₂
        have hr2 : idx % S % (C₂.numStates + 1) < C₂.numStates + 1 := Nat.mod_lt _ hS₂
        dsimp only [prodDec]
        rw [optFinToNat_natToOptFin hr1, optFinToNat_natToOptFin hr2, fin_eqRec_val hl.symm a]
        exact h2
      exact VPA.WellNestedReach.internal (a := a) (by
        change (DVPA.symmDiff D₁ D₂).intTrans (prodDec C₁ C₂ (idx / S)) a =
          some (prodDec C₁ C₂ (idx % S))
        simp [DVPA.symmDiff_intTrans, h1', h2'])
    · have hi1 : idx / S * S + r < S * S := mul_add_lt_mul hu_lt hr'
      have hi2 : r * S + idx % S < S * S := mul_add_lt_mul hr' hv_lt
      have hw1 := ih _ hi1 h1
      have hw2 := ih _ hi2 h2
      rw [mul_add_div_right _ _ S hr', mul_add_mod_right _ _ S hr'] at hw1
      rw [mul_add_div_right _ _ S hv_lt, mul_add_mod_right _ _ S hv_lt] at hw2
      exact VPA.WellNestedReach.trans hw1 hw2
    · have hit : u' * S + v' < S * S := mul_add_lt_mul hu' hv'
      have hwn := ih _ hit ht
      rw [mul_add_div_right _ _ S hv', mul_add_mod_right _ _ S hv'] at hwn
      have h1' : ∃ g₁, D₁.complete.callTrans (prodDec C₁ C₂ (idx / S)).1 c =
            some ((prodDec C₁ C₂ u').1, g₁) ∧
          D₁.complete.retTrans (prodDec C₁ C₂ v').1 r g₁ = some (prodDec C₁ C₂ (idx % S)).1 := by
        rw [← compCallRetEq_iff h₁]
        have hq1 : idx / S / (C₂.numStates + 1) < C₁.numStates + 1 :=
          Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hq2 : u' / (C₂.numStates + 1) < C₁.numStates + 1 :=
          Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hq3 : v' / (C₂.numStates + 1) < C₁.numStates + 1 :=
          Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hq4 : idx % S / (C₂.numStates + 1) < C₁.numStates + 1 :=
          Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        dsimp only [prodDec]
        rw [optFinToNat_natToOptFin hq1, optFinToNat_natToOptFin hq2,
          optFinToNat_natToOptFin hq3, optFinToNat_natToOptFin hq4]
        exact h1
      have h2' : ∃ g₂, D₂.complete.callTrans (prodDec C₁ C₂ (idx / S)).2 c =
            some ((prodDec C₁ C₂ u').2, g₂) ∧
          D₂.complete.retTrans (prodDec C₁ C₂ v').2 r g₂ = some (prodDec C₁ C₂ (idx % S)).2 := by
        change ∃ g₂, (C₂.toDVPAOf h₂ hc hr hl).complete.callTrans _ c = _ ∧
          (C₂.toDVPAOf h₂ hc hr hl).complete.retTrans _ r g₂ = _
        simp only [hD₂_call, hD₂_ret]
        rw [← compCallRetEq_iff h₂]
        have hr1 : idx / S % (C₂.numStates + 1) < C₂.numStates + 1 := Nat.mod_lt _ hS₂
        have hr2 : u' % (C₂.numStates + 1) < C₂.numStates + 1 := Nat.mod_lt _ hS₂
        have hr3 : v' % (C₂.numStates + 1) < C₂.numStates + 1 := Nat.mod_lt _ hS₂
        have hr4 : idx % S % (C₂.numStates + 1) < C₂.numStates + 1 := Nat.mod_lt _ hS₂
        rw [optFinToNat_natToOptFin hr1, optFinToNat_natToOptFin hr2,
          optFinToNat_natToOptFin hr3, optFinToNat_natToOptFin hr4,
          fin_eqRec_val hc.symm c, fin_eqRec_val hr.symm r]
        exact h2
      rcases h1' with ⟨g₁, hc1, hr1⟩
      rcases h2' with ⟨g₂, hc2, hr2⟩
      exact VPA.WellNestedReach.callRet (c := c) (r := r) (γ := (g₁, g₂))
        (by
          change (DVPA.symmDiff D₁ D₂).callTrans _ c = _
          simp [DVPA.symmDiff_callTrans, hc1, hc2])
        hwn
        (by
          change (DVPA.symmDiff D₁ D₂).retTrans _ r _ = _
          simp [DVPA.symmDiff_retTrans, hr1, hr2])

private lemma summaryClosure_complete {C₁ C₂ : FinDVPA} (h₁ : C₁.WellFormed) (h₂ : C₂.WellFormed)
    (hc : C₂.numCall = C₁.numCall) (hr : C₂.numRet = C₁.numRet) (hl : C₂.numInt = C₁.numInt) :
    let D₁ := C₁.toDVPA h₁
    let D₂ := C₂.toDVPAOf h₂ hc hr hl
    let S := (C₁.numStates + 1) * (C₂.numStates + 1)
    ∀ p q, (DVPA.symmDiff D₁ D₂).toVPA.WellNestedReach p q →
      (summaryClosure (C₁, C₂)).getD (prodEnc C₁ C₂ p * S + prodEnc C₁ C₂ q) false = true := by
  intro D₁ D₂ S
  have hS : 0 < S := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hD₂_eq := toDVPAOf_complete_intTrans h₂ hc hr hl
  have hD₂_call := toDVPAOf_complete_callTrans h₂ hc hr hl
  have hD₂_ret := toDVPAOf_complete_retTrans h₂ hc hr hl
  have hsum_mono : ∀ t₁ t₂,
      (∀ i < S * S, t₁.getD i false = true → t₂.getD i false = true) →
      ∀ i < S * S, (summaryStep (C₁, C₂) t₁).getD i false = true →
        (summaryStep (C₁, C₂) t₂).getD i false = true := by
    intro t₁ t₂ hle i hi h
    rw [summaryStep_getD_iff C₁ C₂ t₁ i hi] at h
    rw [summaryStep_getD_iff C₁ C₂ t₂ i hi]
    rcases h with h | h | h | ⟨r, hr', h1, h2⟩ | ⟨c, r, u', hu', v', hv', ht, h1, h2⟩
    · exact Or.inl (hle i hi h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · have hu_lt : i / S < S := Nat.div_lt_of_lt_mul hi
      have hv_lt : i % S < S := Nat.mod_lt i hS
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨r, hr',
        hle _ (mul_add_lt_mul hu_lt hr') h1, hle _ (mul_add_lt_mul hr' hv_lt) h2⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨c, r, u', hu', v', hv',
        hle _ (mul_add_lt_mul hu' hv') ht, h1, h2⟩)))
  have hsum_inc : ∀ t i, i < S * S → t.getD i false = true →
      (summaryStep (C₁, C₂) t).getD i false = true :=
    fun t i hi h => (summaryStep_getD_iff C₁ C₂ t i hi).2 (Or.inl h)
  have hsum_fix := monotone_bool_iter_fixpoint (S * S) (summaryStep (C₁, C₂)) hsum_mono hsum_inc
    (List.replicate (S * S) false)
  intro p q hwn
  induction hwn with
  | refl p =>
    have hi : prodEnc C₁ C₂ p * S + prodEnc C₁ C₂ p < S * S :=
      mul_add_lt_mul (prodEnc_lt C₁ C₂ p) (prodEnc_lt C₁ C₂ p)
    apply hsum_fix _ hi
    rw [summaryStep_getD_iff C₁ C₂ _ _ hi]
    refine Or.inr (Or.inl ?_)
    rw [mul_add_div_right _ _ S (prodEnc_lt C₁ C₂ p), mul_add_mod_right _ _ S (prodEnc_lt C₁ C₂ p)]
  | @internal p q a htr =>
    have hi : prodEnc C₁ C₂ p * S + prodEnc C₁ C₂ q < S * S :=
      mul_add_lt_mul (prodEnc_lt C₁ C₂ p) (prodEnc_lt C₁ C₂ q)
    apply hsum_fix _ hi
    rw [summaryStep_getD_iff C₁ C₂ _ _ hi]
    refine Or.inr (Or.inr (Or.inl ⟨a, ?_, ?_⟩))
    · change (DVPA.symmDiff D₁ D₂).intTrans p a = some q at htr
      rw [DVPA.symmDiff_intTrans] at htr
      cases h1 : D₁.complete.intTrans p.1 a with
      | none => simp [h1] at htr
      | some q₁ =>
        cases h2 : D₂.complete.intTrans p.2 a with
        | none => simp [h1, h2] at htr
        | some q₂ =>
          simp only [h1, h2, Option.some.injEq] at htr
          have hq₁ : q₁ = q.1 := congrArg Prod.fst htr
          subst hq₁
          rw [mul_add_div_right _ _ S (prodEnc_lt C₁ C₂ q),
            mul_add_mod_right _ _ S (prodEnc_lt C₁ C₂ q)]
          have hd : ∀ x, prodEnc C₁ C₂ x / (C₂.numStates + 1) = optFinToNat x.1 := fun x =>
            mul_add_div_right _ _ (C₂.numStates + 1) (optFinToNat_lt x.2)
          rw [hd p, hd q]
          exact (compIntEq_iff h₁ p.1 q.1 a).2 h1
    · change (DVPA.symmDiff D₁ D₂).intTrans p a = some q at htr
      rw [DVPA.symmDiff_intTrans] at htr
      cases h1 : D₁.complete.intTrans p.1 a with
      | none => simp [h1] at htr
      | some q₁ =>
        cases h2 : D₂.complete.intTrans p.2 a with
        | none => simp [h1, h2] at htr
        | some q₂ =>
          simp only [h1, h2, Option.some.injEq] at htr
          have hq₂ : q₂ = q.2 := congrArg Prod.snd htr
          subst hq₂
          rw [mul_add_div_right _ _ S (prodEnc_lt C₁ C₂ q),
            mul_add_mod_right _ _ S (prodEnc_lt C₁ C₂ q)]
          have hm : ∀ x, prodEnc C₁ C₂ x % (C₂.numStates + 1) = optFinToNat x.2 := fun x =>
            mul_add_mod_right _ _ (C₂.numStates + 1) (optFinToNat_lt x.2)
          rw [hm p, hm q]
          rw [hD₂_eq] at h2
          rw [← fin_eqRec_val hl.symm a]
          exact (compIntEq_iff h₂ p.2 q.2 (hl ▸ a)).2 h2
  | @trans p r q _ _ ih₁ ih₂ =>
    have hi : prodEnc C₁ C₂ p * S + prodEnc C₁ C₂ q < S * S :=
      mul_add_lt_mul (prodEnc_lt C₁ C₂ p) (prodEnc_lt C₁ C₂ q)
    apply hsum_fix _ hi
    rw [summaryStep_getD_iff C₁ C₂ _ _ hi]
    refine Or.inr (Or.inr (Or.inr (Or.inl ⟨prodEnc C₁ C₂ r, prodEnc_lt C₁ C₂ r, ?_, ?_⟩)))
    · rwa [mul_add_div_right _ _ S (prodEnc_lt C₁ C₂ q)]
    · rwa [mul_add_mod_right _ _ S (prodEnc_lt C₁ C₂ q)]
  | @callRet p p' q' q c r g hct _ hrt ih =>
    have hi : prodEnc C₁ C₂ p * S + prodEnc C₁ C₂ q < S * S :=
      mul_add_lt_mul (prodEnc_lt C₁ C₂ p) (prodEnc_lt C₁ C₂ q)
    apply hsum_fix _ hi
    rw [summaryStep_getD_iff C₁ C₂ _ _ hi]
    refine Or.inr (Or.inr (Or.inr (Or.inr ⟨c, r, prodEnc C₁ C₂ p', prodEnc_lt C₁ C₂ p',
      prodEnc C₁ C₂ q', prodEnc_lt C₁ C₂ q', ih, ?_, ?_⟩)))
    · change (DVPA.symmDiff D₁ D₂).callTrans p c = some (p', g) at hct
      change (DVPA.symmDiff D₁ D₂).retTrans q' r g = some q at hrt
      rw [DVPA.symmDiff_callTrans] at hct
      rw [DVPA.symmDiff_retTrans] at hrt
      cases hc1 : D₁.complete.callTrans p.1 c with
      | none => simp [hc1] at hct
      | some pg₁ =>
        cases hc2 : D₂.complete.callTrans p.2 c with
        | none => simp [hc1, hc2] at hct
        | some pg₂ =>
          simp only [hc1, hc2, Option.some.injEq, Prod.mk.injEq] at hct
          cases hr1 : D₁.complete.retTrans q'.1 r g.1 with
          | none => simp [hr1] at hrt
          | some r₁ =>
            cases hr2 : D₂.complete.retTrans q'.2 r g.2 with
            | none => simp [hr1, hr2] at hrt
            | some r₂ =>
              simp only [hr1, hr2, Option.some.injEq] at hrt
              have hp'1 : pg₁.1 = p'.1 := congrArg Prod.fst hct.1
              have hg1 : pg₁.2 = g.1 := congrArg Prod.fst hct.2
              have hq1 : r₁ = q.1 := congrArg Prod.fst hrt
              rw [mul_add_div_right _ _ S (prodEnc_lt C₁ C₂ q),
                mul_add_mod_right _ _ S (prodEnc_lt C₁ C₂ q)]
              have hd : ∀ x, prodEnc C₁ C₂ x / (C₂.numStates + 1) = optFinToNat x.1 := fun x =>
                mul_add_div_right _ _ (C₂.numStates + 1) (optFinToNat_lt x.2)
              rw [hd p, hd p', hd q', hd q]
              exact (compCallRetEq_iff h₁ p.1 p'.1 q'.1 q.1 c r).2
                ⟨g.1, by rw [hc1, ← hp'1, ← hg1], by rw [hr1, hq1]⟩
    · change (DVPA.symmDiff D₁ D₂).callTrans p c = some (p', g) at hct
      change (DVPA.symmDiff D₁ D₂).retTrans q' r g = some q at hrt
      rw [DVPA.symmDiff_callTrans] at hct
      rw [DVPA.symmDiff_retTrans] at hrt
      cases hc1 : D₁.complete.callTrans p.1 c with
      | none => simp [hc1] at hct
      | some pg₁ =>
        cases hc2 : D₂.complete.callTrans p.2 c with
        | none => simp [hc1, hc2] at hct
        | some pg₂ =>
          simp only [hc1, hc2, Option.some.injEq, Prod.mk.injEq] at hct
          cases hr1 : D₁.complete.retTrans q'.1 r g.1 with
          | none => simp [hr1] at hrt
          | some r₁ =>
            cases hr2 : D₂.complete.retTrans q'.2 r g.2 with
            | none => simp [hr1, hr2] at hrt
            | some r₂ =>
              simp only [hr1, hr2, Option.some.injEq] at hrt
              have hp'2 : pg₂.1 = p'.2 := congrArg Prod.snd hct.1
              have hg2 : pg₂.2 = g.2 := congrArg Prod.snd hct.2
              have hq2 : r₂ = q.2 := congrArg Prod.snd hrt
              rw [mul_add_div_right _ _ S (prodEnc_lt C₁ C₂ q),
                mul_add_mod_right _ _ S (prodEnc_lt C₁ C₂ q)]
              have hm : ∀ x, prodEnc C₁ C₂ x % (C₂.numStates + 1) = optFinToNat x.2 := fun x =>
                mul_add_mod_right _ _ (C₂.numStates + 1) (optFinToNat_lt x.2)
              rw [hm p, hm p', hm q', hm q]
              rw [hD₂_call] at hc2
              rw [hD₂_ret] at hr2
              rw [← fin_eqRec_val hc.symm c, ← fin_eqRec_val hr.symm r]
              exact (compCallRetEq_iff h₂ p.2 p'.2 q'.2 q.2 (hc ▸ c) (hr ▸ r)).2
                ⟨g.2, by rw [hc2, ← hp'2, ← hg2], by rw [hr2, hq2]⟩

private lemma reachStep_getD_iff (C₁ C₂ : FinDVPA) (tbl : List Bool) (v : ℕ)
    (hv : v < (C₁.numStates + 1) * (C₂.numStates + 1)) :
    (reachStep ((C₁, C₂), summaryClosure (C₁, C₂)) tbl).getD v false = true ↔
      tbl.getD v false = true ∨
      (v / (C₂.numStates + 1) = C₁.init ∧ v % (C₂.numStates + 1) = C₂.init) ∨
      (∃ u < (C₁.numStates + 1) * (C₂.numStates + 1), tbl.getD u false = true ∧
        ((summaryClosure (C₁, C₂)).getD
            (u * ((C₁.numStates + 1) * (C₂.numStates + 1)) + v) false = true ∨
          ∃ c : Fin C₁.numCall,
            compCallEq C₁ (u / (C₂.numStates + 1)) c.val (v / (C₂.numStates + 1)) = true ∧
            compCallEq C₂ (u % (C₂.numStates + 1)) c.val (v % (C₂.numStates + 1)) = true)) := by
  unfold reachStep
  rw [List.getD_eq_getElem _ _ (by simpa using hv)]
  simp only [List.getElem_map, List.getElem_range, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, List.any_eq_true, List.mem_range, Fin.exists_iff, or_assoc, exists_prop]

/-- Main equivalence theorem for `dvpaEquivBool`: on well-formed `FinDVPA`s over a common alphabet,
`dvpaEquivBool C₁ C₂ = true` iff `C₁` and `C₂` accept the exact same language. -/
public theorem dvpaEquivBool_eq_true_iff {C₁ C₂ : FinDVPA} (h₁ : C₁.WellFormed) (h₂ : C₂.WellFormed)
    (hc : C₂.numCall = C₁.numCall) (hr : C₂.numRet = C₁.numRet) (hl : C₂.numInt = C₁.numInt) :
    dvpaEquivBool C₁ C₂ = true ↔
      (C₁.toDVPA h₁).language = (C₂.toDVPAOf h₂ hc hr hl).language := by
  let D₁ := C₁.toDVPA h₁
  let D₂ := C₂.toDVPAOf h₂ hc hr hl
  let M := (DVPA.symmDiff D₁ D₂).toVPA
  rw [← DVPA.symmDiff_language_empty_iff D₁ D₂]
  change dvpaEquivBool C₁ C₂ = true ↔ M.language = 0
  rw [VPA.language_eq_zero_iff]
  set S₁ := C₁.numStates + 1
  set S₂ := C₂.numStates + 1
  set S := S₁ * S₂
  have hS₂ : 0 < S₂ := Nat.succ_pos _
  have hD₂_call := toDVPAOf_complete_callTrans h₂ hc hr hl
  have hD₂_acc := toDVPAOf_complete_accept h₂ hc hr hl
  have hsum_sound := summaryClosure_sound h₁ h₂ hc hr hl
  have hsum_complete := summaryClosure_complete h₁ h₂ hc hr hl
  let initP : Option (Fin C₁.numStates) × Option (Fin C₂.numStates) :=
    (some ⟨C₁.init, h₁.init_lt⟩, some ⟨C₂.init, h₂.init_lt⟩)
  have hinit_eq : (DVPA.symmDiff D₁ D₂).init = initP := by
    rw [DVPA.symmDiff_init]
    simp only [initP, D₁, D₂, FinDVPA.toDVPA_init, toDVPAOf_init h₂ hc hr hl]
  have hreach_mono : ∀ t₁ t₂,
      (∀ i < S, t₁.getD i false = true → t₂.getD i false = true) →
      ∀ i < S, (reachStep ((C₁, C₂), summaryClosure (C₁, C₂)) t₁).getD i false = true →
        (reachStep ((C₁, C₂), summaryClosure (C₁, C₂)) t₂).getD i false = true := by
    intro t₁ t₂ hle i hi h
    rw [reachStep_getD_iff C₁ C₂ t₁ i hi] at h
    rw [reachStep_getD_iff C₁ C₂ t₂ i hi]
    rcases h with h | h | ⟨u, hu, ht, hstep⟩
    · exact Or.inl (hle i hi h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨u, hu, hle u hu ht, hstep⟩)
  have hreach_inc : ∀ t i, i < S → t.getD i false = true →
      (reachStep ((C₁, C₂), summaryClosure (C₁, C₂)) t).getD i false = true :=
    fun t i hi h => (reachStep_getD_iff C₁ C₂ t i hi).2 (Or.inl h)
  have hreach_trans : ∀ {p r q}, M.StateReach p r → M.StateReach r q → M.StateReach p q := by
    intro p r q h1 h2
    induction h1 with
    | refl _ => exact h2
    | wellNested hwn _ ih => exact VPA.StateReach.wellNested hwn (ih h2)
    | call hc _ ih => exact VPA.StateReach.call hc (ih h2)
  have hreach_sound : ∀ n v, v < S →
      ((reachStep ((C₁, C₂), summaryClosure (C₁, C₂)))^[n] (List.replicate S false)).getD v false =
        true → M.StateReach initP (prodDec C₁ C₂ v) := by
    intro n
    induction n with
    | zero =>
      intro v hv h
      rw [Function.iterate_zero_apply, List.getD_eq_getElem _ _ (by simp [hv])] at h
      simp at h
    | succ n ih =>
      intro v hv h
      rw [Function.iterate_succ_apply', reachStep_getD_iff C₁ C₂ _ v hv] at h
      rcases h with h | ⟨h1, h2⟩ | ⟨u, hu, ht, hstep⟩
      · exact ih v hv h
      · have hdv : prodDec C₁ C₂ v = initP := by
          simp [prodDec, initP, h1, h2, natToOptFin, h₁.init_lt, h₂.init_lt]
        rw [hdv]
        exact VPA.StateReach.refl _
      · have hpre := ih u hu ht
        rcases hstep with hsum | ⟨c, h1, h2⟩
        · have hi : u * S + v < S * S := mul_add_lt_mul hu hv
          have hwn := hsum_sound (S * S) (u * S + v) hi hsum
          rw [mul_add_div_right _ _ S hv, mul_add_mod_right _ _ S hv] at hwn
          exact hreach_trans hpre (VPA.StateReach.wellNested hwn (VPA.StateReach.refl _))
        · have hq1 : u / (C₂.numStates + 1) < C₁.numStates + 1 :=
            Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
          have hq2 : v / (C₂.numStates + 1) < C₁.numStates + 1 :=
            Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
          have hr1 : u % (C₂.numStates + 1) < C₂.numStates + 1 := Nat.mod_lt _ hS₂
          have hr2 : v % (C₂.numStates + 1) < C₂.numStates + 1 := Nat.mod_lt _ hS₂
          have hc1 : ∃ g₁, D₁.complete.callTrans (prodDec C₁ C₂ u).1 c =
              some ((prodDec C₁ C₂ v).1, g₁) := by
            rw [← compCallEq_iff h₁]
            dsimp only [prodDec]
            rw [optFinToNat_natToOptFin hq1, optFinToNat_natToOptFin hq2]
            exact h1
          have hc2 : ∃ g₂, D₂.complete.callTrans (prodDec C₁ C₂ u).2 c =
              some ((prodDec C₁ C₂ v).2, g₂) := by
            rw [hD₂_call, ← compCallEq_iff h₂]
            dsimp only [prodDec]
            rw [optFinToNat_natToOptFin hr1, optFinToNat_natToOptFin hr2, fin_eqRec_val hc.symm c]
            exact h2
          rcases hc1 with ⟨g₁, hc1⟩
          rcases hc2 with ⟨g₂, hc2⟩
          exact hreach_trans hpre (VPA.StateReach.call (c := c) (γ := (g₁, g₂))
            (by change (DVPA.symmDiff D₁ D₂).callTrans _ c = _
                simp [DVPA.symmDiff_callTrans, hc1, hc2])
            (VPA.StateReach.refl _))
  have hreach_fix := monotone_bool_iter_fixpoint S
    (reachStep ((C₁, C₂), summaryClosure (C₁, C₂))) hreach_mono hreach_inc (List.replicate S false)
  have hreach_init : (reachClosure (C₁, C₂)).getD (prodEnc C₁ C₂ initP) false = true := by
    apply hreach_fix _ (prodEnc_lt C₁ C₂ initP)
    rw [reachStep_getD_iff C₁ C₂ _ _ (prodEnc_lt C₁ C₂ initP)]
    have hlt₂ : C₂.init < C₂.numStates + 1 := Nat.lt_succ_of_lt h₂.init_lt
    refine Or.inr (Or.inl ⟨?_, ?_⟩)
    · exact mul_add_div_right _ _ (C₂.numStates + 1) hlt₂
    · exact mul_add_mod_right _ _ (C₂.numStates + 1) hlt₂
  have hreach_step_complete : ∀ p q,
      (reachClosure (C₁, C₂)).getD (prodEnc C₁ C₂ p) false = true →
      M.StateReach p q →
      (reachClosure (C₁, C₂)).getD (prodEnc C₁ C₂ q) false = true := by
    intro p q hp hsr
    induction hsr with
    | refl _ => exact hp
    | @wellNested p r q hwn _ ih =>
      apply ih
      apply hreach_fix _ (prodEnc_lt C₁ C₂ r)
      rw [reachStep_getD_iff C₁ C₂ _ _ (prodEnc_lt C₁ C₂ r)]
      exact Or.inr (Or.inr ⟨prodEnc C₁ C₂ p, prodEnc_lt C₁ C₂ p, hp,
        Or.inl (hsum_complete p r hwn)⟩)
    | @call p p' q c g hct _ ih =>
      apply ih
      apply hreach_fix _ (prodEnc_lt C₁ C₂ p')
      rw [reachStep_getD_iff C₁ C₂ _ _ (prodEnc_lt C₁ C₂ p')]
      refine Or.inr (Or.inr ⟨prodEnc C₁ C₂ p, prodEnc_lt C₁ C₂ p, hp, Or.inr ⟨c, ?_, ?_⟩⟩)
      · change (DVPA.symmDiff D₁ D₂).callTrans p c = some (p', g) at hct
        rw [DVPA.symmDiff_callTrans] at hct
        cases hc1 : D₁.complete.callTrans p.1 c with
        | none => simp [hc1] at hct
        | some pg₁ =>
          rcases pg₁ with ⟨p₁, g₁⟩
          cases hc2 : D₂.complete.callTrans p.2 c with
          | none => simp [hc1, hc2] at hct
          | some pg₂ =>
            simp only [hc1, hc2, Option.some.injEq, Prod.mk.injEq] at hct
            have hp'1 : p₁ = p'.1 := congrArg Prod.fst hct.1
            have hd : ∀ x, prodEnc C₁ C₂ x / S₂ = optFinToNat x.1 := fun x =>
              mul_add_div_right _ _ S₂ (optFinToNat_lt x.2)
            rw [hd p, hd p']
            exact (compCallEq_iff h₁ p.1 p'.1 c).2 ⟨g₁, by rw [hc1, hp'1]⟩
      · change (DVPA.symmDiff D₁ D₂).callTrans p c = some (p', g) at hct
        rw [DVPA.symmDiff_callTrans] at hct
        cases hc1 : D₁.complete.callTrans p.1 c with
        | none => simp [hc1] at hct
        | some pg₁ =>
          cases hc2 : D₂.complete.callTrans p.2 c with
          | none => simp [hc1, hc2] at hct
          | some pg₂ =>
            rcases pg₂ with ⟨p₂, g₂⟩
            simp only [hc1, hc2, Option.some.injEq, Prod.mk.injEq] at hct
            have hp'2 : p₂ = p'.2 := congrArg Prod.snd hct.1
            have hm : ∀ x, prodEnc C₁ C₂ x % S₂ = optFinToNat x.2 := fun x =>
              mul_add_mod_right _ _ S₂ (optFinToNat_lt x.2)
            rw [hm p, hm p']
            rw [hD₂_call] at hc2
            rw [← fin_eqRec_val hc.symm c]
            exact (compCallEq_iff h₂ p.2 p'.2 (hc ▸ c)).2 ⟨g₂, by rw [hc2, hp'2]⟩
  -- Combine soundness and completeness for `dvpaEquivBool`.
  unfold dvpaEquivBool
  simp only [Bool.not_eq_true', List.any_eq_false, List.mem_range, Bool.and_eq_true, bne_iff_ne,
    not_and]
  constructor
  · intro hno q₀ hq₀ qf hqf hreach
    have hq₀' : q₀ = initP := by
      have : q₀ = (DVPA.symmDiff D₁ D₂).init := hq₀
      rw [this, hinit_eq]
    subst hq₀'
    have hrc : (reachClosure (C₁, C₂)).getD (prodEnc C₁ C₂ qf) false = true :=
      hreach_step_complete initP qf hreach_init hreach
    have hacc_eq : compAcc C₁ (prodEnc C₁ C₂ qf / S₂) = compAcc C₂ (prodEnc C₁ C₂ qf % S₂) :=
      not_ne_iff.1 (hno (prodEnc C₁ C₂ qf) (prodEnc_lt C₁ C₂ qf) hrc)
    have hd : prodEnc C₁ C₂ qf / S₂ = optFinToNat qf.1 :=
      mul_add_div_right _ _ S₂ (optFinToNat_lt qf.2)
    have hm : prodEnc C₁ C₂ qf % S₂ = optFinToNat qf.2 :=
      mul_add_mod_right _ _ S₂ (optFinToNat_lt qf.2)
    rw [hd, hm] at hacc_eq
    have hneq : ¬ (D₁.complete.accept qf.1 ↔ D₂.complete.accept qf.2) := hqf
    apply hneq
    rw [hD₂_acc, ← compAcc_iff h₁, ← compAcc_iff h₂, hacc_eq]
  · intro hno v hv hrc hne
    have hsr : M.StateReach initP (prodDec C₁ C₂ v) := hreach_sound S v hv hrc
    have hq1 : v / (C₂.numStates + 1) < C₁.numStates + 1 :=
      Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hr1 : v % (C₂.numStates + 1) < C₂.numStates + 1 := Nat.mod_lt _ hS₂
    have hacc1 : compAcc C₁ (v / (C₂.numStates + 1)) = true ↔
        D₁.complete.accept (prodDec C₁ C₂ v).1 := by
      have h := compAcc_iff h₁ (prodDec C₁ C₂ v).1
      dsimp only [prodDec] at h ⊢
      rwa [optFinToNat_natToOptFin hq1] at h
    have hacc2 : compAcc C₂ (v % (C₂.numStates + 1)) = true ↔
        D₂.complete.accept (prodDec C₁ C₂ v).2 := by
      rw [hD₂_acc]
      have h := compAcc_iff h₂ (prodDec C₁ C₂ v).2
      dsimp only [prodDec] at h ⊢
      rwa [optFinToNat_natToOptFin hr1] at h
    have hqf : prodDec C₁ C₂ v ∈ M.accept := by
      change ¬ (D₁.complete.accept (prodDec C₁ C₂ v).1 ↔ D₂.complete.accept (prodDec C₁ C₂ v).2)
      rw [← hacc1, ← hacc2]
      intro hiff
      apply hne
      cases hb1 : compAcc C₁ (v / (C₂.numStates + 1)) <;>
        cases hb2 : compAcc C₂ (v % (C₂.numStates + 1)) <;> simp_all
    exact hno initP (by change initP = (DVPA.symmDiff D₁ D₂).init; exact hinit_eq.symm)
      (prodDec C₁ C₂ v) hqf hsr


end Papers.arxiv_1907_09563

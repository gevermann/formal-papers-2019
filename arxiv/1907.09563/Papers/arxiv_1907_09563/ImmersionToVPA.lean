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

public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_1907_09563.FinVPA
public import Papers.arxiv_1907_09563.Immersion
public import Papers.arxiv_1907_09563.MinVPANP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Reduction from `MinImmersion` to `MinVPA`

Formalizes Proposition `prop:MinImmersion-to-MinVPA` (Section 2.2, `main.tex:447-497`) of
Gauwin–Muscholl–Raskin (`arXiv:1907.09563`):

* Given regular languages `L₁, …, L_n` over an internal alphabet `α`, an immersion of size `k ≥ 1`
  exists if and only if a deterministic VPA of size `k + 2` exists for the visibly pushdown
  language `K = ⋃_{i=1}^n c_i L_i r` (`immersion_iff_dvpa`).
* The concrete construction `minImmersionToMinVPA : MinImmersionInstance → FinDVPA × ℕ` is
  polynomial-time computable and preserves membership, yielding
  `prop_minImmersion_to_minVPA : PolyTimeReducible encMinImmersion encMinVPA MinImmersion MinVPA`.
* Combining with `MinVPA_mem_NP` yields `MinImmersion_mem_NP : MinImmersion ∈ NP encMinImmersion`.
-/

public section

namespace Papers.arxiv_1907_09563

open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Part 1: Abstract `k ↔ k + 2` equivalence (`prop:MinImmersion-to-MinVPA`) -/

/-- The visibly pushdown language `K = ⋃_{i=1}^n c_i L_i r` associated with a family of languages
`Ls : Fin n → Language α`, with call alphabet `Fin n`, singleton return alphabet `Fin 1`, and
internal alphabet `α`. -/
@[expose]
public def immersionToVPALang {α : Type*} {n : ℕ} (Ls : Fin n → Language α) :
    Language (VPSymbol (Fin n) (Fin 1) α) :=
  { w | ∃ (i : Fin n) (u : List α),
      u ∈ Ls i ∧ w = VPSymbol.call i :: (u.map VPSymbol.internal ++ [VPSymbol.ret 0]) }

private lemma dvpa_evalFrom_int_stack {αc αr αl Q Γ : Type*}
    (C : DVPA αc αr αl Q Γ) (q : Q) (stk : List Γ) (u : List αl) :
    ∀ {q' stk'}, C.evalFrom ⟨q, stk⟩ (u.map VPSymbol.internal) = some ⟨q', stk'⟩ →
      stk' = stk ∧ ∀ stk₂, C.evalFrom ⟨q, stk₂⟩ (u.map VPSymbol.internal) = some ⟨q', stk₂⟩ := by
  induction u generalizing q with
  | nil =>
    intro q' stk' h
    simp only [List.map_nil, DVPA.evalFrom_nil, Option.some.injEq, VPAConfig.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, fun _ => rfl⟩
  | cons a u ih =>
    intro q' stk' h
    simp only [List.map_cons, DVPA.evalFrom_cons, DVPA.step_internal] at h
    cases htr : C.intTrans q a with
    | none => simp [htr] at h
    | some q₁ =>
      simp only [htr, Option.map_some, Option.bind_some] at h
      obtain ⟨hstk, hall⟩ := ih q₁ h
      refine ⟨hstk, fun stk₂ => ?_⟩
      simp only [List.map_cons, DVPA.evalFrom_cons, DVPA.step_internal, htr, Option.map_some,
        Option.bind_some]
      exact hall stk₂

/-- Forward construction: an immersion of size `k` yields a deterministic VPA of size `k + 2`
accepting `K = ⋃_i c_i L_i r`. -/
@[expose]
public noncomputable def immersionToDVPA {α : Type*} {n k : ℕ} {Ls : Fin n → Language α}
    (I : Immersion Ls (Fin k)) : DVPA (Fin n) (Fin 1) α (Fin (k + 2)) (Fin n) := by
  classical
  exact
    { init := ⟨0, by omega⟩
      accept q := q.val = 1
      callTrans q i :=
        if q.val = 0 then some (⟨(I.sub i).init.val + 2, by omega⟩, i) else none
      retTrans q _ i :=
        if h : 2 ≤ q.val then
          if ⟨q.val - 2, by omega⟩ ∈ (I.sub i).accept then some ⟨1, by omega⟩ else none
        else none
      intTrans q a :=
        if h : 2 ≤ q.val then
          (I.graph.step ⟨q.val - 2, by omega⟩ a).map fun q' => ⟨q'.val + 2, by omega⟩
        else none }

private lemma immersionToDVPA_evalFrom_final {α : Type*} {n k : ℕ} {Ls : Fin n → Language α}
    (I : Immersion Ls (Fin k)) (stk : List (Fin n)) (w : List (VPSymbol (Fin n) (Fin 1) α)) :
    (∃ c, (immersionToDVPA I).evalFrom ⟨⟨1, by omega⟩, stk⟩ w = some c ∧
      (immersionToDVPA I).accept c.state) ↔ w = [] := by
  cases w with
  | nil =>
    simp [DVPA.evalFrom_nil, immersionToDVPA]
  | cons s rest =>
    simp only [reduceCtorEq, iff_false, not_exists, not_and]
    intro c h
    cases s with
    | call i => simp [DVPA.evalFrom_cons, DVPA.step_call, immersionToDVPA] at h
    | ret r =>
      cases stk with
      | nil => simp [DVPA.evalFrom_cons, DVPA.step_ret_nil] at h
      | cons g stk' => simp [DVPA.evalFrom_cons, DVPA.step_ret_cons, immersionToDVPA] at h
    | internal a => simp [DVPA.evalFrom_cons, DVPA.step_internal, immersionToDVPA] at h

private lemma immersionToDVPA_evalFrom_body {α : Type*} {n k : ℕ} {Ls : Fin n → Language α}
    (I : Immersion Ls (Fin k)) (i : Fin n) :
    ∀ (rest : List (VPSymbol (Fin n) (Fin 1) α)) (q : Fin k),
      (∃ c, (immersionToDVPA I).evalFrom ⟨⟨q.val + 2, by omega⟩, [i]⟩ rest = some c ∧
        (immersionToDVPA I).accept c.state) ↔
      ∃ u : List α, rest = u.map VPSymbol.internal ++ [VPSymbol.ret 0] ∧
        ∃ q', I.graph.evalFrom q u = some q' ∧ q' ∈ (I.sub i).accept := by
  intro rest
  induction rest with
  | nil =>
    intro q
    constructor
    · rintro ⟨c, h, hr⟩
      simp only [DVPA.evalFrom_nil, Option.some.injEq] at h
      subst h
      simp only [immersionToDVPA] at hr
      omega
    · rintro ⟨u, hu, -⟩
      have := congrArg List.length hu
      simp at this
  | cons s rest ih =>
    intro q
    cases s with
    | call j =>
      constructor
      · rintro ⟨c, h, -⟩
        simp [DVPA.evalFrom_cons, DVPA.step_call, immersionToDVPA] at h
      · rintro ⟨u, hu, -⟩
        cases u <;> simp at hu
    | ret r =>
      have hr0 : r = 0 := Subsingleton.elim r 0
      subst hr0
      constructor
      · rintro ⟨c, h, hacc⟩
        simp only [DVPA.evalFrom_cons, DVPA.step_ret_cons, immersionToDVPA,
          show 2 ≤ q.val + 2 by omega, ↓reduceDIte, Nat.add_sub_cancel] at h
        split_ifs at h with hq
        · simp only [Option.map_some, Option.bind_some] at h
          have hnil : rest = [] :=
            (immersionToDVPA_evalFrom_final I [] rest).1 ⟨c, h, hacc⟩
          subst hnil
          exact ⟨[], rfl, q, rfl, hq⟩
        · simp at h
      · rintro ⟨u, hu, q', hq', hacc'⟩
        cases u with
        | nil =>
          simp only [List.map_nil, List.nil_append, List.cons.injEq, true_and] at hu
          subst hu
          simp only [TransitionGraph.evalFrom_nil, Option.some.injEq] at hq'
          subst hq'
          refine ⟨⟨⟨1, by omega⟩, []⟩, ?_, rfl⟩
          simp [DVPA.evalFrom_cons, DVPA.evalFrom_nil, DVPA.step_ret_cons, immersionToDVPA, hacc']
        | cons a u' => simp at hu
    | internal a =>
      constructor
      · rintro ⟨c, h, hacc⟩
        simp only [DVPA.evalFrom_cons, DVPA.step_internal, immersionToDVPA,
          show 2 ≤ q.val + 2 by omega, ↓reduceDIte, Nat.add_sub_cancel] at h
        cases hst : I.graph.step q a with
        | none => simp [hst] at h
        | some q₁ =>
          simp only [hst, Option.map_some, Option.bind_some] at h
          obtain ⟨u, rfl, q', hq', hacc'⟩ := (ih q₁).1 ⟨c, h, hacc⟩
          exact ⟨a :: u, rfl, q', by simp [TransitionGraph.evalFrom_cons, hst, hq'], hacc'⟩
      · rintro ⟨u, hu, q', hq', hacc'⟩
        cases u with
        | nil => simp at hu
        | cons a' u' =>
          simp only [List.map_cons, List.cons_append, List.cons.injEq,
            VPSymbol.internal.injEq] at hu
          rcases hu with ⟨rfl, rfl⟩
          simp only [TransitionGraph.evalFrom_cons] at hq'
          cases hst : I.graph.step q a with
          | none => simp [hst] at hq'
          | some q₁ =>
            simp only [hst, Option.bind_some] at hq'
            obtain ⟨c, hev, hacc⟩ := (ih q₁).2 ⟨u', rfl, q', hq', hacc'⟩
            refine ⟨c, ?_, hacc⟩
            have hstep : (immersionToDVPA I).step ⟨⟨q.val + 2, by omega⟩, [i]⟩
                (VPSymbol.internal a) = some ⟨⟨q₁.val + 2, by omega⟩, [i]⟩ := by
              simp [DVPA.step_internal, immersionToDVPA, hst]
            rw [DVPA.evalFrom_cons, hstep, Option.bind_some]
            exact hev

/-- The deterministic VPA built from an immersion `I` accepts `K = ⋃_i c_i L_i r`. -/
public theorem immersionToDVPA_language {α : Type*} {n k : ℕ} {Ls : Fin n → Language α}
    (I : Immersion Ls (Fin k)) :
    (immersionToDVPA I).language = immersionToVPALang Ls := by
  ext w
  rw [DVPA.mem_language_iff]
  change (∃ c, (immersionToDVPA I).evalFrom ⟨(immersionToDVPA I).init, []⟩ w = some c ∧
      (immersionToDVPA I).accept c.state) ↔
    ∃ (i : Fin n) (u : List α),
      u ∈ Ls i ∧ w = VPSymbol.call i :: (u.map VPSymbol.internal ++ [VPSymbol.ret 0])
  cases w with
  | nil =>
    constructor
    · rintro ⟨c, h, hacc⟩
      simp only [DVPA.evalFrom_nil, Option.some.injEq] at h
      subst h
      simp [immersionToDVPA] at hacc
    · rintro ⟨i, u, -, h⟩
      simp at h
  | cons s rest =>
    cases s with
    | call i =>
      have hstep : (immersionToDVPA I).step ⟨(immersionToDVPA I).init, []⟩ (VPSymbol.call i) =
          some ⟨⟨(I.sub i).init.val + 2, by omega⟩, [i]⟩ := by
        simp [DVPA.step_call, immersionToDVPA]
      rw [DVPA.evalFrom_cons, hstep, Option.bind_some]
      rw [immersionToDVPA_evalFrom_body I i rest (I.sub i).init]
      constructor
      · rintro ⟨u, rfl, q', hq', hacc⟩
        refine ⟨i, u, ?_, rfl⟩
        rw [← I.accepts i]
        exact ⟨q', hq', hacc⟩
      · rintro ⟨j, u, hu, heq⟩
        simp only [List.cons.injEq, VPSymbol.call.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        rw [← I.accepts i] at hu
        rcases hu with ⟨q', hq', hacc⟩
        exact ⟨u, rfl, q', hq', hacc⟩
    | ret r =>
      constructor
      · rintro ⟨c, h, -⟩
        simp [DVPA.evalFrom_cons, DVPA.step_ret_nil] at h
      · rintro ⟨i, u, -, h⟩
        simp at h
    | internal a =>
      constructor
      · rintro ⟨c, h, -⟩
        simp [DVPA.evalFrom_cons, DVPA.step_internal, immersionToDVPA] at h
      · rintro ⟨i, u, -, h⟩
        simp at h

/-- Converse of Proposition `prop:MinImmersion-to-MinVPA`: if `k ≥ 1` and a deterministic VPA of
size `k + 2` accepts `K = ⋃_i c_i L_i r`, then an immersion of size `k` exists for `Ls`. -/
public theorem immersion_of_dvpa {α : Type*} {n k : ℕ} (hk : 0 < k)
    {Ls : Fin n → Language α} {Γ : Type*}
    (C : DVPA (Fin n) (Fin 1) α (Fin (k + 2)) Γ)
    (hlang : C.language = immersionToVPALang Ls) :
    Nonempty (Immersion Ls (Fin k)) := by
  classical
  by_cases hempty : ∀ (i : Fin n) (u : List α), u ∉ Ls i
  · refine ⟨{ graph := ⟨fun _ _ => none⟩, sub := fun _ => ⟨⟨0, hk⟩, ∅⟩, accepts := ?_ }⟩
    intro i
    ext u
    rw [SubDFA.mem_language_iff]
    simp [hempty i u]
  · push Not at hempty
    obtain ⟨j₀, u₀, hu₀⟩ := hempty
    let w₀ : List (VPSymbol (Fin n) (Fin 1) α) :=
      VPSymbol.call j₀ :: (u₀.map VPSymbol.internal ++ [VPSymbol.ret 0])
    have hw₀_mem : w₀ ∈ C.language := by
      rw [hlang]
      exact ⟨j₀, u₀, hu₀, rfl⟩
    rw [DVPA.mem_language_iff] at hw₀_mem
    obtain ⟨⟨qf, stkf⟩, hw₀_ev, hqf_acc⟩ := hw₀_mem
    have hinit_not_acc : ¬ C.accept C.init := by
      intro hacc
      have hnil : ([] : List (VPSymbol (Fin n) (Fin 1) α)) ∈ C.language :=
        (DVPA.mem_language_iff C []).2 ⟨⟨C.init, []⟩, rfl, hacc⟩
      rw [hlang] at hnil
      rcases hnil with ⟨i, u, -, h⟩
      simp at h
    have hinit_ne_qf : C.init ≠ qf := fun h => hinit_not_acc (h ▸ hqf_acc)
    -- Extract the call/internal/return trace of `w₀` and show it works on any bottom stack `stk`.
    have hw₀_trace : ∀ stk : List Γ, C.evalFrom ⟨C.init, stk⟩ w₀ = some ⟨qf, stk⟩ ∧
        ∃ qj₀ γj₀, C.callTrans C.init j₀ = some (qj₀, γj₀) := by
      have hw₀_ev' := hw₀_ev
      simp only [w₀, DVPA.evalFrom_cons, DVPA.step_call] at hw₀_ev'
      cases hcj : C.callTrans C.init j₀ with
      | none => simp [hcj] at hw₀_ev'
      | some p =>
        rcases p with ⟨qj₀, γj₀⟩
        simp only [hcj, Option.map_some, Option.bind_some] at hw₀_ev'
        rw [DVPA.evalFrom_append] at hw₀_ev'
        cases hint : C.evalFrom ⟨qj₀, [γj₀]⟩ (u₀.map VPSymbol.internal) with
        | none => simp [hint] at hw₀_ev'
        | some pmid =>
          rcases pmid with ⟨qmid, stkmid⟩
          simp only [hint, Option.bind_some] at hw₀_ev'
          obtain ⟨rfl, hint_all⟩ := dvpa_evalFrom_int_stack C qj₀ [γj₀] u₀ hint
          simp only [DVPA.evalFrom_cons, DVPA.evalFrom_nil, DVPA.step_ret_cons] at hw₀_ev'
          cases hret : C.retTrans qmid 0 γj₀ with
          | none => simp [hret] at hw₀_ev'
          | some qf' =>
            simp only [hret, Option.map_some, Option.bind_some, Option.some.injEq,
              VPAConfig.mk.injEq] at hw₀_ev'
            rcases hw₀_ev' with ⟨rfl, rfl⟩
            intro stk
            refine ⟨?_, qj₀, γj₀, rfl⟩
            simp only [w₀, DVPA.evalFrom_cons, DVPA.step_call, hcj, Option.map_some,
              Option.bind_some]
            rw [DVPA.evalFrom_append, hint_all (γj₀ :: stk), Option.bind_some]
            simp [DVPA.evalFrom_cons, DVPA.evalFrom_nil, DVPA.step_ret_cons, hret]
    -- Every state reached after `call i :: u.map internal` is neither `C.init` nor accepting.
    have hreach_good : ∀ (i : Fin n) (u : List α) (q : Fin (k + 2)) (stk : List Γ),
        C.evalFrom ⟨C.init, []⟩ (VPSymbol.call i :: u.map VPSymbol.internal) = some ⟨q, stk⟩ →
        q ≠ C.init ∧ ¬ C.accept q := by
      intro i u q stk hq
      constructor
      · intro heq
        subst heq
        have hcat : ((VPSymbol.call i :: u.map VPSymbol.internal) ++ w₀) ∈ C.language := by
          rw [DVPA.mem_language_iff]
          refine ⟨⟨qf, stk⟩, ?_, hqf_acc⟩
          rw [DVPA.evalFrom_append, hq, Option.bind_some]
          exact (hw₀_trace stk).1
        rw [hlang] at hcat
        rcases hcat with ⟨i', u', -, hcat_eq⟩
        simp only [List.cons_append, List.cons.injEq, VPSymbol.call.injEq] at hcat_eq
        have hcall_mem : VPSymbol.call j₀ ∈ u.map VPSymbol.internal ++ w₀ := by
          simp [w₀]
        rw [hcat_eq.2] at hcall_mem
        simp only [List.mem_append, List.mem_map, List.mem_singleton, reduceCtorEq, and_false,
          exists_false, or_self] at hcall_mem
      · intro hacc
        have hmem : (VPSymbol.call i :: u.map VPSymbol.internal) ∈ C.language :=
          (DVPA.mem_language_iff C _).2 ⟨⟨q, stk⟩, hq, hacc⟩
        rw [hlang] at hmem
        rcases hmem with ⟨i', u', -, heq⟩
        simp only [List.cons.injEq, VPSymbol.call.injEq] at heq
        have hret_mem :
            (VPSymbol.ret 0 : VPSymbol (Fin n) (Fin 1) α) ∈
              u'.map VPSymbol.internal ++ [VPSymbol.ret 0] := by
          simp
        rw [← heq.2] at hret_mem
        simp only [List.mem_map, reduceCtorEq, and_false, exists_false] at hret_mem
    -- Restrict state space to `Q_A = { q // q ≠ C.init ∧ ¬ C.accept q }`.
    let Q_A := { q : Fin (k + 2) // q ≠ C.init ∧ ¬ C.accept q }
    obtain ⟨qj₀, γj₀, hcj₀⟩ := (hw₀_trace []).2
    have hqj₀_good : qj₀ ≠ C.init ∧ ¬ C.accept qj₀ :=
      hreach_good j₀ [] qj₀ [γj₀]
        (by simp [DVPA.evalFrom_cons, DVPA.evalFrom_nil, DVPA.step_call, hcj₀])
    let fallback : Q_A := ⟨qj₀, hqj₀_good⟩
    -- Bound `Fintype.card Q_A ≤ k`.
    have hcard : Fintype.card Q_A ≤ k := by
      let f : Q_A ⊕ Bool → Fin (k + 2) := fun x =>
        match x with
        | Sum.inl q => q.val
        | Sum.inr false => C.init
        | Sum.inr true => qf
      have hf : Function.Injective f := by
        intro x y hxy
        cases x with
        | inl q₁ =>
          cases y with
          | inl q₂ => exact congrArg Sum.inl (Subtype.ext hxy)
          | inr b =>
            cases b
            · exact (q₁.property.1 hxy).elim
            · dsimp only [f] at hxy
              exact (q₁.property.2 (hxy ▸ hqf_acc)).elim
        | inr b₁ =>
          cases y with
          | inl q₂ =>
            cases b₁
            · exact (q₂.property.1 hxy.symm).elim
            · dsimp only [f] at hxy
              exact (q₂.property.2 (hxy.symm ▸ hqf_acc)).elim
          | inr b₂ =>
            cases b₁ <;> cases b₂
            · rfl
            · exact (hinit_ne_qf hxy).elim
            · exact (hinit_ne_qf hxy.symm).elim
            · rfl
      have hle := Fintype.card_le_of_injective f hf
      simp only [Fintype.card_sum, Fintype.card_bool, Fintype.card_fin] at hle
      omega
    -- Build transition graph on `Q_A`.
    let G : TransitionGraph α Q_A :=
      ⟨fun q a =>
        (C.intTrans q.val a).bind fun q' =>
          if h : q' ≠ C.init ∧ ¬ C.accept q' then some ⟨q', h⟩ else none⟩
    -- Key tracking lemma for each `i` with `C.callTrans C.init i = some (qi, γi)`.
    have heval_track : ∀ (i : Fin n) (qi : Fin (k + 2)) (γi : Γ)
        (hci : C.callTrans C.init i = some (qi, γi))
        (hqi : qi ≠ C.init ∧ ¬ C.accept qi) (u : List α) (q' : Q_A),
        G.evalFrom ⟨qi, hqi⟩ u = some q' ↔
          C.evalFrom ⟨C.init, []⟩ (VPSymbol.call i :: u.map VPSymbol.internal) =
            some ⟨q'.val, [γi]⟩ := by
      intro i qi γi hci hqi u
      induction u using List.reverseRecOn with
      | nil =>
        intro q'
        simp only [TransitionGraph.evalFrom_nil, List.map_nil, DVPA.evalFrom_cons,
          DVPA.evalFrom_nil, DVPA.step_call, hci, Option.map_some, Option.bind_some,
          Option.some.injEq, VPAConfig.mk.injEq, and_true]
        exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
      | append_singleton u a ih =>
        intro q'
        rw [TransitionGraph.evalFrom_append]
        have hmap :
            (u ++ [a]).map (VPSymbol.internal : α → VPSymbol (Fin n) (Fin 1) α) =
              u.map VPSymbol.internal ++ [VPSymbol.internal a] := by simp
        rw [hmap, ← List.cons_append, DVPA.evalFrom_append]
        constructor
        · intro h
          cases h1 : G.evalFrom ⟨qi, hqi⟩ u with
          | none => simp [h1] at h
          | some q₁ =>
            simp only [h1, Option.bind_some, TransitionGraph.evalFrom_cons,
              TransitionGraph.evalFrom_nil] at h
            have h1' := (ih q₁).1 h1
            rw [h1', Option.bind_some]
            simp only [G, Option.bind_eq_some_iff] at h
            rcases h with ⟨q₂, ⟨a₁, htr, hif⟩, hq2⟩
            cases hq2
            split_ifs at hif with hgood
            · cases hif
              simp [DVPA.evalFrom_cons, DVPA.evalFrom_nil, DVPA.step_internal, htr]
        · intro h
          cases h1 : C.evalFrom ⟨C.init, []⟩ (VPSymbol.call i :: u.map VPSymbol.internal) with
          | none => simp [h1] at h
          | some p₁ =>
            rcases p₁ with ⟨q₁, stk₁⟩
            simp only [h1, Option.bind_some] at h
            have hstk₁ : stk₁ = [γi] := by
              have h1' := h1
              simp only [DVPA.evalFrom_cons, DVPA.step_call, hci, Option.map_some,
                Option.bind_some] at h1'
              exact (dvpa_evalFrom_int_stack C qi [γi] u h1').1
            subst hstk₁
            have hq₁_good := hreach_good i u q₁ [γi] h1
            have hG1 : G.evalFrom ⟨qi, hqi⟩ u = some ⟨q₁, hq₁_good⟩ := (ih ⟨q₁, hq₁_good⟩).2 h1
            rw [hG1, Option.bind_some]
            simp only [DVPA.evalFrom_cons, DVPA.evalFrom_nil, DVPA.step_internal] at h
            cases htr : C.intTrans q₁ a with
            | none => simp [htr] at h
            | some q₂ =>
              simp only [htr, Option.map_some, Option.bind_some, Option.some.injEq,
                VPAConfig.mk.injEq] at h
              rcases h with ⟨rfl, -⟩
              simp [TransitionGraph.evalFrom_cons, TransitionGraph.evalFrom_nil, G, htr,
                q'.property]
    -- Define the sub-DFAs on `Q_A`.
    let sub : Fin n → SubDFA G := fun i =>
      match hci : C.callTrans C.init i with
      | none => ⟨fallback, ∅⟩
      | some (qi, γi) =>
        ⟨⟨qi, hreach_good i [] qi [γi]
            (by simp [DVPA.evalFrom_cons, DVPA.evalFrom_nil, DVPA.step_call, hci])⟩,
         { q : Q_A | ∃ qf', C.retTrans q.val 0 γi = some qf' ∧ C.accept qf' }⟩
    have hI_QA : Immersion Ls Q_A := {
      graph := G
      sub := sub
      accepts := by
        intro i
        ext u
        rw [SubDFA.mem_language_iff]
        cases hci : C.callTrans C.init i with
        | none =>
          have hsub : sub i = ⟨fallback, ∅⟩ := by dsimp only [sub]; split <;> simp_all
          rw [hsub]
          simp only [Set.mem_empty_iff_false, and_false, exists_false, false_iff]
          intro hu
          have hmem :
              (VPSymbol.call i :: (u.map VPSymbol.internal ++ [VPSymbol.ret 0])) ∈ C.language := by
            rw [hlang]
            exact ⟨i, u, hu, rfl⟩
          rw [DVPA.mem_language_iff] at hmem
          rcases hmem with ⟨c, hev, -⟩
          simp [DVPA.evalFrom_cons, DVPA.step_call, hci] at hev
        | some p =>
          rcases p with ⟨qi, γi⟩
          have hqi : qi ≠ C.init ∧ ¬ C.accept qi :=
            hreach_good i [] qi [γi]
              (by simp [DVPA.evalFrom_cons, DVPA.evalFrom_nil, DVPA.step_call, hci])
          have hsub : sub i = ⟨⟨qi, hqi⟩,
              { q : Q_A | ∃ qf', C.retTrans q.val 0 γi = some qf' ∧ C.accept qf' }⟩ := by
            dsimp only [sub]; split <;> simp_all
          rw [hsub]
          have hmem_iff : u ∈ Ls i ↔
              (VPSymbol.call i :: (u.map VPSymbol.internal ++ [VPSymbol.ret 0])) ∈ C.language := by
            rw [hlang]
            constructor
            · intro hu
              exact ⟨i, u, hu, rfl⟩
            · rintro ⟨i', u', hu', heq⟩
              simp only [List.cons.injEq, VPSymbol.call.injEq] at heq
              rcases heq with ⟨rfl, htail⟩
              have hu_eq : u = u' := by
                have hlen := congrArg List.length htail
                simp only [List.length_append, List.length_map, List.length_singleton] at hlen
                have hmap_eq : u.map VPSymbol.internal = u'.map VPSymbol.internal :=
                  List.append_inj_left htail (by simp; omega)
                exact List.map_injective_iff.2 (fun _ _ h => VPSymbol.internal.inj h) hmap_eq
              exact hu_eq ▸ hu'
          rw [hmem_iff, DVPA.mem_language_iff]
          rw [← List.cons_append, DVPA.evalFrom_append]
          constructor
          · rintro ⟨q', hq', qf', hret, hacc⟩
            have hev1 := (heval_track i qi γi hci hqi u q').1 hq'
            refine ⟨⟨qf', []⟩, ?_, hacc⟩
            rw [hev1, Option.bind_some]
            simp [DVPA.evalFrom_cons, DVPA.evalFrom_nil, DVPA.step_ret_cons, hret]
          · rintro ⟨⟨qf', stk'⟩, hev, hacc⟩
            cases h1 : C.evalFrom ⟨C.init, []⟩ (VPSymbol.call i :: u.map VPSymbol.internal) with
            | none => simp [h1] at hev
            | some p₁ =>
              rcases p₁ with ⟨q₁, stk₁⟩
              simp only [h1, Option.bind_some] at hev
              have hstk₁ : stk₁ = [γi] := by
                have h1' := h1
                simp only [DVPA.evalFrom_cons, DVPA.step_call, hci, Option.map_some,
                  Option.bind_some] at h1'
                exact (dvpa_evalFrom_int_stack C qi [γi] u h1').1
              subst hstk₁
              have hq₁ := hreach_good i u q₁ [γi] h1
              simp only [DVPA.evalFrom_cons, DVPA.evalFrom_nil, DVPA.step_ret_cons] at hev
              cases hret : C.retTrans q₁ 0 γi with
              | none => simp [hret] at hev
              | some q₂ =>
                simp only [hret, Option.map_some, Option.bind_some, Option.some.injEq,
                  VPAConfig.mk.injEq] at hev
                rcases hev with ⟨rfl, rfl⟩
                exact ⟨⟨q₁, hq₁⟩, (heval_track i qi γi hci hqi u ⟨q₁, hq₁⟩).2 h1,
                  q₂, hret, hacc⟩
    }
    exact ⟨(hI_QA.reindex (Fintype.equivFin Q_A)).pad hcard⟩

/-- Core equivalence of Proposition `prop:MinImmersion-to-MinVPA`: for `k ≥ 1`, an immersion of
size `k` exists for `Ls` iff a deterministic VPA of size `k + 2` exists for `⋃_i c_i L_i r`. -/
public theorem immersion_iff_dvpa {α : Type*} {n k : ℕ} (hk : 0 < k)
    (Ls : Fin n → Language α) :
    Nonempty (Immersion Ls (Fin k)) ↔
      ∃ (Γ : Type) (_ : Fintype Γ) (C : DVPA (Fin n) (Fin 1) α (Fin (k + 2)) Γ),
        C.language = immersionToVPALang Ls := by
  constructor
  · rintro ⟨I⟩
    exact ⟨Fin n, inferInstance, immersionToDVPA I, immersionToDVPA_language I⟩
  · rintro ⟨_, _, C, hlang⟩
    exact immersion_of_dvpa hk C hlang

/-! ### Part 2: Concrete polynomial-time reduction `MinImmersion ≤_p MinVPA` -/

/-- Total number of states across a list of `FinDFA`s. -/
@[expose]
public def sumStates (ds : List FinDFA) : ℕ :=
  ds.foldl (fun acc A => acc + A.numStates) 0

private lemma sumStates_nil : sumStates [] = 0 := rfl

private lemma sumStates_cons (A : FinDFA) (ds : List FinDFA) :
    sumStates (A :: ds) = A.numStates + sumStates ds := by
  unfold sumStates
  have aux : ∀ (l : List FinDFA) (acc : ℕ),
      l.foldl (fun a B => a + B.numStates) acc = acc + l.foldl (fun a B => a + B.numStates) 0 := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons B l ih =>
      intro acc
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (acc + B.numStates), ih B.numStates]
      omega
  simp only [List.foldl_cons, Nat.zero_add]
  exact aux ds A.numStates

private lemma sumStates_append (l₁ l₂ : List FinDFA) :
    sumStates (l₁ ++ l₂) = sumStates l₁ + sumStates l₂ := by
  induction l₁ with
  | nil => simp [sumStates_nil]
  | cons A l₁ ih => simp [sumStates_cons, ih, Nat.add_assoc]

/-- State offset of the `i`-th DFA in the disjoint-union VPA (after `q₀ = 0` and `q_f = 1`). -/
@[expose]
public def dfaOffset (ds : List FinDFA) (i : ℕ) : ℕ :=
  2 + sumStates (ds.take i)

private lemma dfaOffset_add_lt {ds : List FinDFA} {i : ℕ} (hi : i < ds.length)
    {q : ℕ} (hq : q < ds[i].numStates) :
    dfaOffset ds i + q < 2 + sumStates ds := by
  unfold dfaOffset
  have hsplit : ds = ds.take i ++ ds[i] :: ds.drop (i + 1) := by
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  have hsum : sumStates ds =
      sumStates (ds.take i) + ds[i].numStates + sumStates (ds.drop (i + 1)) := by
    conv_lhs => rw [hsplit]
    rw [sumStates_append, sumStates_cons]
    omega
  omega

private lemma dfaOffset_disjoint {ds : List FinDFA} {i j : ℕ}
    (hi : i < ds.length) (hj : j < ds.length)
    {q₁ q₂ : ℕ} (hq₁ : q₁ < ds[i].numStates) (hq₂ : q₂ < ds[j].numStates)
    (heq : dfaOffset ds i + q₁ = dfaOffset ds j + q₂) :
    i = j ∧ q₁ = q₂ := by
  have hlt : ∀ {a b : ℕ} (ha : a < ds.length) (hb : b < ds.length), a < b →
      dfaOffset ds a + ds[a].numStates ≤ dfaOffset ds b := by
    intro a b ha hb hab
    unfold dfaOffset
    have htake : ds.take b = ds.take a ++ (ds.drop a).take (b - a) := by
      have := List.take_add (l := ds) (i := a) (j := b - a)
      rw [show a + (b - a) = b by omega] at this
      exact this
    have hdrop : (ds.drop a).take (b - a) = ds[a] :: (ds.drop (a + 1)).take (b - a - 1) := by
      cases hba : b - a with
      | zero => omega
      | succ k =>
        rw [List.drop_eq_getElem_cons ha]
        exact List.take_succ_cons
    rw [htake, hdrop, sumStates_append, sumStates_cons]
    omega
  rcases lt_trichotomy i j with hij | rfl | hji
  · have := hlt hi hj hij; omega
  · exact ⟨rfl, by omega⟩
  · have := hlt hj hi hji; omega

/-- Disjoint-union deterministic VPA for `K = ⋃_{i=1}^n c_i L(A_i) r` built directly from the
input DFAs `x.dfas`, with states `0` (`q₀`), `1` (`q_f`), and shifted copies of each `A_i`. -/
@[expose]
public def disjointUnionDVPA (x : MinImmersionInstance) : FinDVPA where
  numCall := x.dfas.length
  numRet := 1
  numInt := x.numAlpha
  numStates := 2 + sumStates x.dfas
  numStack := x.dfas.length
  init := 0
  accept := [1]
  callTrans := x.dfas.zipIdx.map fun p => (0, p.2, dfaOffset x.dfas p.2 + p.1.init, p.2)
  retTrans := x.dfas.zipIdx.flatMap fun p =>
    p.1.accept.map fun q => (dfaOffset x.dfas p.2 + q, 0, p.2, 1)
  intTrans := x.dfas.zipIdx.flatMap fun p =>
    p.1.trans.map fun t => (dfaOffset x.dfas p.2 + t.1, t.2.1, dfaOffset x.dfas p.2 + t.2.2)

private lemma mem_zipIdx_iff {α : Type*} {l : List α} {p : α × ℕ} :
    p ∈ l.zipIdx ↔ ∃ h : p.2 < l.length, l[p.2] = p.1 := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, heq⟩
    simp only [List.length_zipIdx] at hi
    simp only [List.getElem_zipIdx, Nat.zero_add] at heq
    have hi2 : i = p.2 := congrArg Prod.snd heq
    subst hi2
    exact ⟨hi, congrArg Prod.fst heq⟩
  · rintro ⟨h, heq⟩
    exact ⟨p.2, by simpa using h, by simp [heq]⟩

/-- The disjoint-union VPA of a well-formed `MinImmersionInstance` is well-formed. -/
public theorem disjointUnionDVPA_wellFormed {x : MinImmersionInstance} (hx : x.WellFormed) :
    (disjointUnionDVPA x).WellFormed := by
  refine FinDVPA.wellFormed_of (by simp [disjointUnionDVPA]) (by simp [disjointUnionDVPA])
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro q hq
    simp only [disjointUnionDVPA, List.mem_singleton] at hq
    subst hq
    dsimp [disjointUnionDVPA]
    omega
  · intro t ht
    simp only [disjointUnionDVPA, List.mem_map] at ht
    rcases ht with ⟨⟨A, i⟩, hmem, rfl⟩
    obtain ⟨hi, hAi⟩ := mem_zipIdx_iff.1 hmem
    have hwf : x.dfas[i].WellFormed := hx.getElem_wellFormed ⟨i, hi⟩
    have hinit : A.init < x.dfas[i].numStates := hAi ▸ hwf.init_lt
    exact ⟨by simp [disjointUnionDVPA], hi, dfaOffset_add_lt hi hinit, hi⟩
  · intro t ht
    simp only [disjointUnionDVPA, List.mem_flatMap, List.mem_map] at ht
    rcases ht with ⟨⟨A, i⟩, hmem, q, hq, rfl⟩
    obtain ⟨hi, hAi⟩ := mem_zipIdx_iff.1 hmem
    have hwf : x.dfas[i].WellFormed := hx.getElem_wellFormed ⟨i, hi⟩
    have hqlt : q < x.dfas[i].numStates := hwf.accept_bounds (hAi.symm ▸ hq)
    exact ⟨dfaOffset_add_lt hi hqlt, by simp [disjointUnionDVPA], hi,
      by dsimp [disjointUnionDVPA]; omega⟩
  · intro t ht
    simp only [disjointUnionDVPA, List.mem_flatMap, List.mem_map] at ht
    rcases ht with ⟨⟨A, i⟩, hmem, tr, htr, rfl⟩
    obtain ⟨hi, hAi⟩ := mem_zipIdx_iff.1 hmem
    have hwf : x.dfas[i].WellFormed := hx.getElem_wellFormed ⟨i, hi⟩
    have hna : x.dfas[i].numAlpha = x.numAlpha := hx.getElem_numAlpha ⟨i, hi⟩
    have hb := hwf.trans_bounds (hAi.symm ▸ htr)
    dsimp only [disjointUnionDVPA]
    exact ⟨dfaOffset_add_lt hi hb.1, hna ▸ hb.2.1, dfaOffset_add_lt hi hb.2.2⟩
  · intro t₁ ht₁ t₂ ht₂ h1 h2
    simp only [disjointUnionDVPA, List.mem_map] at ht₁ ht₂
    rcases ht₁ with ⟨⟨A₁, i₁⟩, hm₁, rfl⟩
    rcases ht₂ with ⟨⟨A₂, i₂⟩, hm₂, rfl⟩
    obtain ⟨hi₁, hA₁⟩ := mem_zipIdx_iff.1 hm₁
    obtain ⟨hi₂, hA₂⟩ := mem_zipIdx_iff.1 hm₂
    dsimp only at h2
    subst h2
    have hA : A₁ = A₂ := hA₁.symm.trans hA₂
    subst hA
    exact ⟨rfl, rfl⟩
  · intro t₁ ht₁ t₂ ht₂ _ _ _
    simp only [disjointUnionDVPA, List.mem_flatMap, List.mem_map] at ht₁ ht₂
    rcases ht₁ with ⟨_, _, _, _, rfl⟩
    rcases ht₂ with ⟨_, _, _, _, rfl⟩
    rfl
  · intro t₁ ht₁ t₂ ht₂ h1 h2
    simp only [disjointUnionDVPA, List.mem_flatMap, List.mem_map] at ht₁ ht₂
    rcases ht₁ with ⟨⟨A₁, i₁⟩, hm₁, tr₁, htr₁, rfl⟩
    rcases ht₂ with ⟨⟨A₂, i₂⟩, hm₂, tr₂, htr₂, rfl⟩
    obtain ⟨hi₁, hA₁⟩ := mem_zipIdx_iff.1 hm₁
    obtain ⟨hi₂, hA₂⟩ := mem_zipIdx_iff.1 hm₂
    have hwf₁ := hx.getElem_wellFormed ⟨i₁, hi₁⟩
    have hwf₂ := hx.getElem_wellFormed ⟨i₂, hi₂⟩
    have hb₁ := hwf₁.trans_bounds (hA₁.symm ▸ htr₁)
    have hb₂ := hwf₂.trans_bounds (hA₂.symm ▸ htr₂)
    obtain ⟨rfl, hqeq⟩ := dfaOffset_disjoint hi₁ hi₂ hb₁.1 hb₂.1 h1
    have hA : A₁ = A₂ := hA₁.symm.trans hA₂
    subst hA
    have htr₁' : (tr₁.1, tr₁.2.1, tr₁.2.2) ∈ x.dfas[i₁].trans := hA₁.symm ▸ htr₁
    have htr₂' : (tr₁.1, tr₁.2.1, tr₂.2.2) ∈ x.dfas[i₁].trans := by
      dsimp only at h2
      rw [hqeq, h2]
      exact hA₁.symm ▸ htr₂
    have hdet := hwf₁.trans_det htr₁' htr₂'
    simp [hdet]

/-- The disjoint-union VPA of `x` accepts exactly `immersionToVPALang (x.languages hx)`. -/
public theorem disjointUnionDVPA_language {x : MinImmersionInstance} (hx : x.WellFormed) :
    ((disjointUnionDVPA x).toDVPA (disjointUnionDVPA_wellFormed hx)).language =
      immersionToVPALang (x.languages hx) := by
  let hwfC : (disjointUnionDVPA x).WellFormed := disjointUnionDVPA_wellFormed hx
  let C : DVPA (Fin x.dfas.length) (Fin 1) (Fin x.numAlpha)
      (Fin (2 + sumStates x.dfas)) (Fin x.dfas.length) :=
    (disjointUnionDVPA x).toDVPA hwfC
  have hcall : ∀ (q : Fin (2 + sumStates x.dfas)) (i : Fin x.dfas.length),
      C.callTrans q i =
        if q.val = 0 then
          some (⟨dfaOffset x.dfas i.val + x.dfas[i.val].init,
            dfaOffset_add_lt i.isLt (hx.getElem_wellFormed i).init_lt⟩, i)
        else none := by
    intro q i
    cases htr : C.callTrans q i with
    | none =>
      split_ifs with hq0
      · have hmem : (0, i.val, dfaOffset x.dfas i.val + x.dfas[i.val].init, i.val) ∈
            (disjointUnionDVPA x).callTrans := by
          simp only [disjointUnionDVPA, List.mem_map]
          exact ⟨(x.dfas[i.val], i.val), mem_zipIdx_iff.2 ⟨i.isLt, rfl⟩, rfl⟩
        have hsome := (FinDVPA.toDVPA_callTrans_eq_some_iff hwfC q i
          ⟨dfaOffset x.dfas i.val + x.dfas[i.val].init,
            dfaOffset_add_lt i.isLt (hx.getElem_wellFormed i).init_lt⟩ i).2 (hq0 ▸ hmem)
        change C.callTrans q i = _ at hsome
        rw [htr] at hsome; cases hsome
      · rfl
    | some p =>
      rcases p with ⟨q', γ⟩
      have hmem := (FinDVPA.toDVPA_callTrans_eq_some_iff hwfC q i q' γ).1 htr
      simp only [disjointUnionDVPA, List.mem_map] at hmem
      rcases hmem with ⟨⟨A, j⟩, hjm, heq⟩
      obtain ⟨hj, hAj⟩ := mem_zipIdx_iff.1 hjm
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨hq0, hj_eq, hq', hγ⟩
      have hji : j = i.val := hj_eq
      subst hji
      rw [ite_eq_left hq0.symm]
      have hAinit : A.init = x.dfas[i.val].init := congrArg FinDFA.init hAj.symm
      exact congrArg some (Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext hγ.symm))
  have hint_shift : ∀ (i : Fin x.dfas.length) (q : Fin x.dfas[i.val].numStates)
      (a : Fin x.numAlpha),
      C.intTrans ⟨dfaOffset x.dfas i.val + q.val, dfaOffset_add_lt i.isLt q.isLt⟩ a =
        ((x.dfas[i.val].toTransitionGraph (hx.getElem_wellFormed i)).step q
          (Fin.cast (hx.getElem_numAlpha i).symm a)).map
          fun q' => ⟨dfaOffset x.dfas i.val + q'.val, dfaOffset_add_lt i.isLt q'.isLt⟩ := by
    intro i q a
    have hwf_i := hx.getElem_wellFormed i
    cases htr : C.intTrans ⟨dfaOffset x.dfas i.val + q.val, dfaOffset_add_lt i.isLt q.isLt⟩ a with
    | none =>
      cases hA : (x.dfas[i.val].toTransitionGraph hwf_i).step q
          (Fin.cast (hx.getElem_numAlpha i).symm a) with
      | none => rfl
      | some qA =>
        have htrA := (FinDFA.toTransitionGraph_step_eq_some_iff hwf_i q _ qA).1 hA
        rw [Fin.val_cast] at htrA
        have hmem : (dfaOffset x.dfas i.val + q.val, a.val, dfaOffset x.dfas i.val + qA.val) ∈
            (disjointUnionDVPA x).intTrans := by
          simp only [disjointUnionDVPA, List.mem_flatMap, List.mem_map]
          exact ⟨(x.dfas[i.val], i.val), mem_zipIdx_iff.2 ⟨i.isLt, rfl⟩,
            (q.val, a.val, qA.val), htrA, rfl⟩
        have hsome := (FinDVPA.toDVPA_intTrans_eq_some_iff hwfC
          ⟨dfaOffset x.dfas i.val + q.val, dfaOffset_add_lt i.isLt q.isLt⟩ a
          ⟨dfaOffset x.dfas i.val + qA.val, dfaOffset_add_lt i.isLt qA.isLt⟩).2 hmem
        exact absurd (htr.symm.trans hsome) (by simp)
    | some q' =>
      have hmem := (FinDVPA.toDVPA_intTrans_eq_some_iff hwfC
        ⟨dfaOffset x.dfas i.val + q.val, dfaOffset_add_lt i.isLt q.isLt⟩ a q').1 htr
      simp only [disjointUnionDVPA, List.mem_flatMap, List.mem_map] at hmem
      rcases hmem with ⟨⟨A, j⟩, hjm, tr, htrA, heq⟩
      obtain ⟨hj, hAj⟩ := mem_zipIdx_iff.1 hjm
      have hwf_j := hx.getElem_wellFormed ⟨j, hj⟩
      have hb := hwf_j.trans_bounds (hAj.symm ▸ htrA)
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, hqeq⟩ := dfaOffset_disjoint hj i.isLt hb.1 q.isLt heq.1
      have htr' : (q.val, a.val, tr.2.2) ∈ x.dfas[i.val].trans := by
        rw [← hqeq, ← heq.2.1]; exact hAj.symm ▸ htrA
      have hA : (x.dfas[i.val].toTransitionGraph hwf_i).step q
          (Fin.cast (hx.getElem_numAlpha i).symm a) = some ⟨tr.2.2, hb.2.2⟩ :=
        (FinDFA.toTransitionGraph_step_eq_some_iff hwf_i q
          (Fin.cast (hx.getElem_numAlpha i).symm a) ⟨tr.2.2, hb.2.2⟩).2 (by simpa using htr')
      rw [hA, Option.map_some]
      exact congrArg some (Fin.ext heq.2.2.symm)
  have hret_shift : ∀ (i : Fin x.dfas.length) (q : Fin x.dfas[i.val].numStates),
      C.retTrans ⟨dfaOffset x.dfas i.val + q.val, dfaOffset_add_lt i.isLt q.isLt⟩ 0 i =
        if q.val ∈ x.dfas[i.val].accept then some ⟨1, by omega⟩ else none := by
    intro i q
    let r0Fin : Fin (disjointUnionDVPA x).numRet := ⟨0, Nat.zero_lt_one⟩
    let q1Fin : Fin (disjointUnionDVPA x).numStates := ⟨1, by dsimp [disjointUnionDVPA]; omega⟩
    cases htr : C.retTrans
        ⟨dfaOffset x.dfas i.val + q.val, dfaOffset_add_lt i.isLt q.isLt⟩ 0 i with
    | none =>
      split_ifs with hacc
      · have hmem : (dfaOffset x.dfas i.val + q.val, 0, i.val, 1) ∈
            (disjointUnionDVPA x).retTrans := by
          simp only [disjointUnionDVPA, List.mem_flatMap, List.mem_map]
          exact ⟨(x.dfas[i.val], i.val), mem_zipIdx_iff.2 ⟨i.isLt, rfl⟩, q.val, hacc, rfl⟩
        have hsome := (FinDVPA.toDVPA_retTrans_eq_some_iff hwfC
          ⟨dfaOffset x.dfas i.val + q.val, dfaOffset_add_lt i.isLt q.isLt⟩ r0Fin i q1Fin).2 hmem
        exact absurd (htr.symm.trans hsome) (by simp)
      · rfl
    | some q' =>
      have hmem := (FinDVPA.toDVPA_retTrans_eq_some_iff hwfC
        ⟨dfaOffset x.dfas i.val + q.val, dfaOffset_add_lt i.isLt q.isLt⟩ r0Fin i q').1 htr
      simp only [disjointUnionDVPA, List.mem_flatMap, List.mem_map] at hmem
      rcases hmem with ⟨⟨A, j⟩, hjm, qa, hqa, heq⟩
      obtain ⟨hj, hAj⟩ := mem_zipIdx_iff.1 hjm
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨hqeq, -, rfl, hq'1⟩
      have hqeq' : qa = q.val := by omega
      have hacc : q.val ∈ x.dfas[i.val].accept := hqeq' ▸ hAj.symm ▸ hqa
      rw [ite_eq_left hacc]
      exact congrArg some (Fin.ext hq'1.symm)
  have hfinal_dead : ∀ (stk : List (Fin x.dfas.length))
      (w : List (VPSymbol (Fin x.dfas.length) (Fin 1) (Fin x.numAlpha))),
      (∃ c, C.evalFrom ⟨⟨1, by omega⟩, stk⟩ w = some c ∧ C.accept c.state) ↔ w = [] := by
    intro stk w
    cases w with
    | nil =>
      simp only [DVPA.evalFrom_nil, Option.some.injEq, exists_eq_left', iff_true]
      change (1 : ℕ) ∈ (disjointUnionDVPA x).accept
      simp [disjointUnionDVPA]
    | cons s rest =>
      simp only [reduceCtorEq, iff_false, not_exists, not_and]
      intro c h
      cases s with
      | call j =>
        simp only [DVPA.evalFrom_cons, DVPA.step_call, hcall, one_ne_zero, ↓reduceIte] at h
        cases h
      | ret r0 =>
        cases stk with
        | nil => simp [DVPA.evalFrom_cons, DVPA.step_ret_nil] at h
        | cons g stk' =>
          simp only [DVPA.evalFrom_cons, DVPA.step_ret_cons] at h
          have hnone : C.retTrans ⟨1, by omega⟩ r0 g = none := by
            let q1Fin : Fin (disjointUnionDVPA x).numStates :=
              ⟨1, by dsimp [disjointUnionDVPA]; omega⟩
            cases htr : C.retTrans ⟨1, by omega⟩ r0 g with
            | none => rfl
            | some q' =>
              have hmem := (FinDVPA.toDVPA_retTrans_eq_some_iff hwfC q1Fin r0 g q').1 htr
              simp only [disjointUnionDVPA, List.mem_flatMap, List.mem_map] at hmem
              rcases hmem with ⟨_, _, _, _, heq⟩
              have h1 := congrArg Prod.fst heq
              dsimp only [dfaOffset, q1Fin] at h1
              omega
          simp [hnone] at h
      | internal a =>
        simp only [DVPA.evalFrom_cons, DVPA.step_internal] at h
        have hnone : C.intTrans ⟨1, by omega⟩ a = none := by
          let q1Fin : Fin (disjointUnionDVPA x).numStates :=
            ⟨1, by dsimp [disjointUnionDVPA]; omega⟩
          cases htr : C.intTrans ⟨1, by omega⟩ a with
          | none => rfl
          | some q' =>
            have hmem := (FinDVPA.toDVPA_intTrans_eq_some_iff hwfC q1Fin a q').1 htr
            simp only [disjointUnionDVPA, List.mem_flatMap, List.mem_map] at hmem
            rcases hmem with ⟨_, _, _, _, heq⟩
            have h1 := congrArg Prod.fst heq
            dsimp only [dfaOffset, q1Fin] at h1
            omega
        simp [hnone] at h
  have hbody : ∀ (i : Fin x.dfas.length)
      (rest : List (VPSymbol (Fin x.dfas.length) (Fin 1) (Fin x.numAlpha)))
      (q : Fin x.dfas[i.val].numStates),
      (∃ c, C.evalFrom ⟨⟨dfaOffset x.dfas i.val + q.val, dfaOffset_add_lt i.isLt q.isLt⟩, [i]⟩
          rest = some c ∧ C.accept c.state) ↔
        ∃ u : List (Fin x.numAlpha), rest = u.map VPSymbol.internal ++ [VPSymbol.ret 0] ∧
          ∃ q' : Fin x.dfas[i.val].numStates,
            (x.dfas[i.val].toTransitionGraph (hx.getElem_wellFormed i)).evalFrom q
              (u.map (Fin.cast (hx.getElem_numAlpha i).symm)) = some q' ∧
            q'.val ∈ x.dfas[i.val].accept := by
    intro i rest
    induction rest with
    | nil =>
      intro q
      constructor
      · rintro ⟨c, h, hacc⟩
        simp only [DVPA.evalFrom_nil, Option.some.injEq] at h
        subst h
        change dfaOffset x.dfas i.val + q.val ∈ (disjointUnionDVPA x).accept at hacc
        simp only [disjointUnionDVPA, List.mem_singleton, dfaOffset] at hacc
        omega
      · rintro ⟨u, hu, -⟩
        have := congrArg List.length hu
        simp at this
    | cons s rest ih =>
      intro q
      cases s with
      | call j =>
        constructor
        · rintro ⟨c, h, -⟩
          simp only [DVPA.evalFrom_cons, DVPA.step_call, hcall] at h
          have hne : dfaOffset x.dfas i.val ≠ 0 := by unfold dfaOffset; omega
          simp [hne] at h
        · rintro ⟨u, hu, -⟩
          cases u <;> simp at hu
      | ret r0 =>
        have hr0 : r0 = 0 := Subsingleton.elim r0 0
        subst hr0
        constructor
        · rintro ⟨c, h, hacc⟩
          simp only [DVPA.evalFrom_cons, DVPA.step_ret_cons, hret_shift] at h
          split_ifs at h with hqacc
          · simp only [Option.map_some, Option.bind_some] at h
            have hnil : rest = [] := (hfinal_dead [] rest).1 ⟨c, h, hacc⟩
            subst hnil
            exact ⟨[], rfl, q, rfl, hqacc⟩
          · simp at h
        · rintro ⟨u, hu, q', hq', hqacc⟩
          cases u with
          | nil =>
            simp only [List.map_nil, List.nil_append, List.cons.injEq, true_and] at hu
            subst hu
            simp only [List.map_nil, TransitionGraph.evalFrom_nil, Option.some.injEq] at hq'
            subst hq'
            refine ⟨⟨⟨1, by omega⟩, []⟩, ?_,
              by change (1 : ℕ) ∈ (disjointUnionDVPA x).accept; simp [disjointUnionDVPA]⟩
            simp [DVPA.evalFrom_cons, DVPA.evalFrom_nil, DVPA.step_ret_cons, hret_shift, hqacc]
          | cons a u' => simp at hu
      | internal a =>
        constructor
        · rintro ⟨c, h, hacc⟩
          simp only [DVPA.evalFrom_cons, DVPA.step_internal, hint_shift] at h
          cases hst : (x.dfas[i.val].toTransitionGraph (hx.getElem_wellFormed i)).step q
              (Fin.cast (hx.getElem_numAlpha i).symm a) with
          | none => simp [hst] at h
          | some q₁ =>
            simp only [hst, Option.map_some, Option.bind_some] at h
            obtain ⟨u, rfl, q', hq', hqacc⟩ := (ih q₁).1 ⟨c, h, hacc⟩
            exact ⟨a :: u, rfl, q', by simp [TransitionGraph.evalFrom_cons, hst, hq'], hqacc⟩
        · rintro ⟨u, hu, q', hq', hqacc⟩
          cases u with
          | nil => simp at hu
          | cons a' u' =>
            simp only [List.map_cons, List.cons_append, List.cons.injEq,
              VPSymbol.internal.injEq] at hu
            rcases hu with ⟨rfl, rfl⟩
            simp only [List.map_cons, TransitionGraph.evalFrom_cons] at hq'
            cases hst : (x.dfas[i.val].toTransitionGraph (hx.getElem_wellFormed i)).step q
                (Fin.cast (hx.getElem_numAlpha i).symm a) with
            | none => simp [hst] at hq'
            | some q₁ =>
              simp only [hst, Option.bind_some] at hq'
              obtain ⟨c, hev, hacc⟩ := (ih q₁).2 ⟨u', rfl, q', hq', hqacc⟩
              refine ⟨c, ?_, hacc⟩
              simp [DVPA.evalFrom_cons, DVPA.step_internal, hint_shift, hst, hev]
  -- Finish by matching words against `immersionToVPALang (x.languages hx)`.
  change C.language = immersionToVPALang (x.languages hx)
  ext w
  rw [DVPA.mem_language_iff]
  change (∃ c, C.evalFrom ⟨C.init, []⟩ w = some c ∧ C.accept c.state) ↔
    ∃ (i : Fin x.dfas.length) (u : List (Fin x.numAlpha)),
      u ∈ x.languages hx i ∧
      w = VPSymbol.call i :: (u.map VPSymbol.internal ++ [VPSymbol.ret 0])
  cases w with
  | nil =>
    constructor
    · rintro ⟨c, h, hacc⟩
      simp only [DVPA.evalFrom_nil, Option.some.injEq] at h
      subst h
      change (0 : ℕ) ∈ (disjointUnionDVPA x).accept at hacc
      simp [disjointUnionDVPA] at hacc
    · rintro ⟨i, u, -, h⟩; simp at h
  | cons s rest =>
    cases s with
    | call i =>
      have hinit0 : C.init = ⟨0, by omega⟩ := rfl
      rw [hinit0]
      simp only [DVPA.evalFrom_cons, DVPA.step_call, hcall, ↓reduceIte, Option.map_some,
        Option.bind_some]
      rw [hbody i rest ⟨x.dfas[i.val].init, (hx.getElem_wellFormed i).init_lt⟩]
      have hlang_i : ∀ u : List (Fin x.numAlpha),
          u ∈ x.languages hx i ↔
            ∃ q' : Fin x.dfas[i.val].numStates,
              (x.dfas[i.val].toTransitionGraph (hx.getElem_wellFormed i)).evalFrom
                ⟨x.dfas[i.val].init, (hx.getElem_wellFormed i).init_lt⟩
                (u.map (Fin.cast (hx.getElem_numAlpha i).symm)) = some q' ∧
              q'.val ∈ x.dfas[i.val].accept := by
        intro u
        rw [MinImmersionInstance.languages_apply, FinDFA.mem_languageOf_iff]
        rfl
      constructor
      · rintro ⟨u, rfl, q', hq', hqacc⟩
        exact ⟨i, u, (hlang_i u).2 ⟨q', hq', hqacc⟩, rfl⟩
      · rintro ⟨j, u, hu, heq⟩
        simp only [List.cons.injEq, VPSymbol.call.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        exact ⟨u, rfl, (hlang_i u).1 hu⟩
    | ret r0 =>
      constructor
      · rintro ⟨c, h, -⟩; simp [DVPA.evalFrom_cons, DVPA.step_ret_nil] at h
      · rintro ⟨i, u, -, h⟩; simp at h
    | internal a =>
      constructor
      · rintro ⟨c, h, -⟩
        simp only [DVPA.evalFrom_cons, DVPA.step_internal] at h
        have hnone : C.intTrans C.init a = none := by
          cases htr : C.intTrans C.init a with
          | none => rfl
          | some q' =>
            have hmem := (FinDVPA.toDVPA_intTrans_eq_some_iff hwfC C.init a q').1 htr
            simp only [disjointUnionDVPA, List.mem_flatMap, List.mem_map] at hmem
            rcases hmem with ⟨_, _, _, _, heq⟩
            have h1 := congrArg Prod.fst heq
            dsimp only [dfaOffset] at h1
            have hinit0 : C.init.val = 0 := rfl
            omega
        simp [hnone] at h
      · rintro ⟨i, u, -, h⟩; simp at h

/-- Canonical trivial YES instance of `MinVPA`: 1-state empty DVPA with target bound `1`. -/
@[expose]
public def trivialYesVPA : FinDVPA × ℕ :=
  ({ numCall := 0, numRet := 0, numInt := 0, numStates := 1, numStack := 0,
     init := 0, accept := [], callTrans := [], retTrans := [], intTrans := [] }, 1)

/-- Canonical trivial NO instance of `MinVPA`: 1-state empty DVPA with target bound `0`. -/
@[expose]
public def trivialNoVPA : FinDVPA × ℕ :=
  ({ numCall := 0, numRet := 0, numInt := 0, numStates := 1, numStack := 0,
     init := 0, accept := [], callTrans := [], retTrans := [], intTrans := [] }, 0)

private lemma trivialYesVPA_mem : trivialYesVPA ∈ MinVPA := by
  have hwf : trivialYesVPA.1.WellFormed := rfl
  exact mem_MinVPA_of_numStates_le hwf le_rfl

private lemma trivialNoVPA_not_mem : trivialNoVPA ∉ MinVPA := by
  rintro ⟨_, _, _, C', -⟩
  exact Fin.elim0 C'.init

/-- The polynomial-time many-one reduction from `MinImmersion` to `MinVPA`
(Proposition `prop:MinImmersion-to-MinVPA`). -/
@[expose]
public def minImmersionToMinVPA (x : MinImmersionInstance) : FinDVPA × ℕ :=
  if !x.wellFormedBool then trivialNoVPA
  else if x.dfas.isEmpty then trivialYesVPA
  else if decide (x.bound = 0) then trivialNoVPA
  else (disjointUnionDVPA x, x.bound + 2)

/-- Correctness of `minImmersionToMinVPA`: `x ∈ MinImmersion ↔ minImmersionToMinVPA x ∈ MinVPA`. -/
public theorem mem_MinImmersion_iff_minImmersionToMinVPA (x : MinImmersionInstance) :
    x ∈ MinImmersion ↔ minImmersionToMinVPA x ∈ MinVPA := by
  unfold minImmersionToMinVPA
  by_cases hwf : x.wellFormedBool = true
  · have hx : x.WellFormed := hwf
    simp only [hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hds : x.dfas with
    | nil =>
      simp only [List.isEmpty_nil, ↓reduceIte, trivialYesVPA_mem, iff_true]
      have hlen0 : x.dfas.length = 0 := by simp [hds]
      refine ⟨hx, 0, Nat.zero_le _, ⟨{
        graph := ⟨fun q => Fin.elim0 q⟩
        sub := fun i => Fin.elim0 (hlen0 ▸ i)
        accepts := fun i => Fin.elim0 (hlen0 ▸ i)
      }⟩⟩
    | cons A rest =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      by_cases hb0 : x.bound = 0
      · simp only [hb0, decide_true, ↓reduceIte, trivialNoVPA_not_mem, iff_false]
        intro hmem
        obtain ⟨_, k, hk0, ⟨I⟩⟩ := hmem
        have hk : k = 0 := by omega
        subst hk
        have hlen : 0 < x.dfas.length := by simp [hds]
        exact Fin.elim0 (I.sub ⟨0, hlen⟩).init
      · simp only [hb0, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hpos : 0 < x.bound := Nat.pos_of_ne_zero hb0
        have hwfC : (disjointUnionDVPA x).WellFormed := disjointUnionDVPA_wellFormed hx
        have hlangC : ((disjointUnionDVPA x).toDVPA hwfC).language =
            immersionToVPALang (x.languages hx) := disjointUnionDVPA_language hx
        constructor
        · intro hmem
          obtain ⟨_, k, hkb, ⟨I⟩⟩ := hmem
          have Ipad : Immersion (x.languages hx) (Fin x.bound) := I.pad hkb
          obtain ⟨Γ, hΓ, C', hlang'⟩ := (immersion_iff_dvpa hpos (x.languages hx)).1 ⟨Ipad⟩
          exact ⟨hwfC, Γ, hΓ, C', hlang'.trans hlangC.symm⟩
        · intro hmem
          obtain ⟨_, Γ, hΓ, C', hlang'⟩ := hmem
          obtain ⟨I⟩ := (immersion_iff_dvpa hpos (x.languages hx)).2
            ⟨Γ, hΓ, C', hlang'.trans hlangC⟩
          exact ⟨hx, x.bound, le_rfl, ⟨I⟩⟩
  · have hwfF : x.wellFormedBool = false := Bool.eq_false_iff.2 hwf
    simp only [hwfF, Bool.not_false, ↓reduceIte, trivialNoVPA_not_mem, iff_false]
    rintro ⟨hx, -⟩
    exact hwf hx

/-! ### Part 3: Polynomial-time computability of `minImmersionToMinVPA` -/

private lemma sumStates_le_length_encList (ds : List FinDFA) :
    sumStates ds ≤ (encList FinDFA.encFinDFA ds).length := by
  induction ds with
  | nil => simp [sumStates_nil]
  | cons A ds ih =>
    rw [sumStates_cons, encList_cons, List.length_append, length_frame]
    have hA := FinDFA.numStates_le_length_encFinDFA A
    omega

private theorem computableInPolyTime_sumStates :
    ComputableInPolyTime sumStates (encList FinDFA.encFinDFA) encUnary := by
  have hstep : ComputableInPolyTime (fun p : ℕ × FinDFA => p.1 + p.2.numStates)
      (encPair encUnary FinDFA.encFinDFA) encUnary :=
    unary_add.comp ((fst encUnary FinDFA.encFinDFA).prod
      (FinDFA.computableInPolyTime_numStates (snd encUnary FinDFA.encFinDFA)))
  refine foldl' (encA := FinDFA.encFinDFA) (encL := encList FinDFA.encFinDFA) (encB := encUnary)
    (list := id) (step := fun acc A => acc + A.numStates)
    id' (const 0) hstep (B := fun ds => (encList FinDFA.encFinDFA ds).length) .self ?_
  intro ds i _
  simp only [encUnary_apply, List.length_replicate]
  exact (sumStates_le_length_encList (ds.take i)).trans
    (length_encList_take_le FinDFA.encFinDFA ds i)

private theorem computableInPolyTime_dfaOffset :
    ComputableInPolyTime (fun p : List FinDFA × ℕ => dfaOffset p.1 p.2)
      (encPair (encList FinDFA.encFinDFA) encUnary) encUnary := by
  unfold dfaOffset
  exact unary_add.comp ((const 2).prod
    (computableInPolyTime_sumStates.comp
      (listTakeWithInput (fst (encList FinDFA.encFinDFA) encUnary)
        (snd (encList FinDFA.encFinDFA) encUnary))))

private theorem computableInPolyTime_disjointUnionDVPA :
    ComputableInPolyTime disjointUnionDVPA encMinImmersion FinDVPA.encFinDVPA := by
  have hid := ComputableInPolyTime.id' (encIn := encMinImmersion)
  have hna := computableInPolyTime_minImmersion_numAlpha hid
  have hds := computableInPolyTime_minImmersion_dfas hid
  have hlen : ComputableInPolyTime (fun x : MinImmersionInstance => x.dfas.length)
      encMinImmersion encUnary := (length_list FinDFA.encFinDFA).comp hds
  have hns : ComputableInPolyTime (fun x : MinImmersionInstance => 2 + sumStates x.dfas)
      encMinImmersion encUnary :=
    unary_add.comp ((const 2).prod (computableInPolyTime_sumStates.comp hds))
  have hzip : ComputableInPolyTime (fun x : MinImmersionInstance => x.dfas.zipIdx)
      encMinImmersion (encList (encPair FinDFA.encFinDFA encUnary)) :=
    (zipIdx FinDFA.encFinDFA).comp hds
  let E := encPair encMinImmersion (encPair FinDFA.encFinDFA encUnary)
  have hxE : ComputableInPolyTime (fun p : MinImmersionInstance × (FinDFA × ℕ) => p.1)
      E encMinImmersion := fst _ _
  have hAE : ComputableInPolyTime (fun p : MinImmersionInstance × (FinDFA × ℕ) => p.2.1)
      E FinDFA.encFinDFA := (snd _ _).fst'
  have hiE : ComputableInPolyTime (fun p : MinImmersionInstance × (FinDFA × ℕ) => p.2.2)
      E encUnary := (snd _ _).snd'
  have hiEB : ComputableInPolyTime (fun p : MinImmersionInstance × (FinDFA × ℕ) => p.2.2)
      E encNat := unary_to_binary.comp hiE
  have hoffE : ComputableInPolyTime
      (fun p : MinImmersionInstance × (FinDFA × ℕ) => dfaOffset p.1.dfas p.2.2) E encNat :=
    unary_to_binary.comp (computableInPolyTime_dfaOffset.comp ((hds.comp hxE).prod hiE))
  have hcall :
      ComputableInPolyTime (fun x : MinImmersionInstance => (disjointUnionDVPA x).callTrans)
      encMinImmersion (encList FinDVPA.encNat4) := by
    refine mapWithInput hzip ?_
    have hinit := FinDFA.computableInPolyTime_init hAE
    have hdst := binary_add' hoffE hinit
    exact (const 0).prod (hiEB.prod (hdst.prod hiEB))
  have hret : ComputableInPolyTime (fun x : MinImmersionInstance => (disjointUnionDVPA x).retTrans)
      encMinImmersion (encList FinDVPA.encNat4) := by
    refine flatMapWithInput hzip ?_
    refine mapWithInput (FinDFA.computableInPolyTime_accept hAE) ?_
    have hp := fst E encNat
    have hq := snd E encNat
    have hsrc := binary_add' (hoffE.comp hp) hq
    exact hsrc.prod ((const 0).prod ((hiEB.comp hp).prod (const 1)))
  have hint : ComputableInPolyTime (fun x : MinImmersionInstance => (disjointUnionDVPA x).intTrans)
      encMinImmersion (encList FinDVPA.encNat3') := by
    refine flatMapWithInput hzip ?_
    refine mapWithInput (FinDFA.computableInPolyTime_trans hAE) ?_
    have hp := fst E FinDFA.encTriple
    have ht := snd E FinDFA.encTriple
    have hsrc := binary_add' (hoffE.comp hp) ht.fst'
    have hdst := binary_add' (hoffE.comp hp) ht.snd'.snd'
    exact hsrc.prod (ht.snd'.fst'.prod hdst)
  exact FinDVPA.computableInPolyTime_mk hlen (const 1) hna hns hlen (const 0) (const [1])
    hcall hret hint

/-- `minImmersionToMinVPA` is computable in polynomial time. -/
public theorem computableInPolyTime_minImmersionToMinVPA :
    ComputableInPolyTime minImmersionToMinVPA encMinImmersion encMinVPA := by
  unfold minImmersionToMinVPA
  have hid := ComputableInPolyTime.id' (encIn := encMinImmersion)
  have hna := computableInPolyTime_minImmersion_numAlpha hid
  have hnaB : ComputableInPolyTime (fun x : MinImmersionInstance => x.numAlpha)
      encMinImmersion encNat := unary_to_binary.comp hna
  have hds := computableInPolyTime_minImmersion_dfas hid
  have hb := computableInPolyTime_minImmersion_bound hid
  have hwf : ComputableInPolyTime (fun x : MinImmersionInstance => x.wellFormedBool)
      encMinImmersion encBool := by
    refine allWithInput hds ?_
    have hx := fst encMinImmersion FinDFA.encFinDFA
    have hA := snd encMinImmersion FinDFA.encFinDFA
    exact bool_and' (FinDFA.computableInPolyTime_wellFormedBool.comp hA)
      (decide_eq' (unary_to_binary.comp (FinDFA.computableInPolyTime_numAlpha hA))
        (hnaB.comp hx))
  have hempty : ComputableInPolyTime (fun x : MinImmersionInstance => x.dfas.isEmpty)
      encMinImmersion encBool := (listIsEmpty' FinDFA.encFinDFA).comp hds
  have hb0 : ComputableInPolyTime (fun x : MinImmersionInstance => decide (x.bound = 0))
      encMinImmersion encBool := decide_eq' hb (const 0)
  have hb2 : ComputableInPolyTime (fun x : MinImmersionInstance => x.bound + 2)
      encMinImmersion encNat := binary_add' hb (const 2)
  exact ite_decide (bool_not.comp hwf) (const trivialNoVPA)
    (ite_decide hempty (const trivialYesVPA)
      (ite_decide hb0 (const trivialNoVPA) (computableInPolyTime_disjointUnionDVPA.prod hb2)))

/-- Proposition `prop:MinImmersion-to-MinVPA` (`main.tex:447-497`): `MinImmersion` reduces in
polynomial time to `MinVPA`. -/
public theorem prop_minImmersion_to_minVPA :
    Cslib.Complexity.PolyTimeReducible encMinImmersion encMinVPA MinImmersion MinVPA :=
  ⟨minImmersionToMinVPA, computableInPolyTime_minImmersionToMinVPA,
    mem_MinImmersion_iff_minImmersionToMinVPA⟩

/-- `MinImmersion` belongs to `NP` (Section 3, `main.tex:503`). -/
public theorem MinImmersion_mem_NP :
    MinImmersion ∈ Cslib.Complexity.NP encMinImmersion :=
  prop_minImmersion_to_minVPA.mem_NP MinVPA_mem_NP

end Papers.arxiv_1907_09563

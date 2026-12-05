module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paola Quaglia, "Walking on SR-automata to
   detect grammar ambiguity", arXiv:1902.02439v1, https://arxiv.org/abs/1902.02439v1. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Basic
public import Papers.arxiv_1902_02439.SRAutomaton

/-!
# Ambiguity Characterization, Approximate Transition Relations, and Detection Strategy

This module formalizes Section 4 of Paola Quaglia, *Walking on SR-automata to detect grammar
ambiguity* (`arXiv:1902.02439`):

* Conflicting execution steps (`main.tex:1134-1145`): `StepsInConflict`.
* Theorem 4.1 (`th:ambiguity`, `main.tex:1151-1180`): exact characterization of grammar ambiguity
  in terms of diverging conflicting SR-automaton executions.
* Determinism corollary (`main.tex:687-688`): every grammar with a deterministic LR parsing table
  is unambiguous.
* Definition 4.2 (approximate transition relations, `main.tex:1237-1249`): `StrongShift`,
  `StrongReduce`, `StrongReduceStar`, `WeakStep`, `SRAutomaton.weakLTS` (using `Cslib.LTS`),
  and `WeakWord` (using `Cslib.LTS.MTr`).
* Over-approximation soundness (`main.tex:723-725`), conflict-path decomposition for Equations (1)
  (`eq:rr`) and (2) (`eq:sr`), and soundness of the guessing/validation ambiguity detection
  strategy (`main.tex:1271-1419`).

## Main definitions

* `Papers.arxiv_1902_02439.StepsInConflict`: two execution steps from `C` in conflict on `x`.
* `Papers.arxiv_1902_02439.StrongShift`, `StrongReduce`, `StrongReduceStar`, `WeakStep`,
  `SRAutomaton.weakLTS`, `WeakWord`: approximate transition relations of Definition 4.2.
* `Papers.arxiv_1902_02439.SRAutomaton.approxLanguage`: language accepted by the approximate
  LTS (`P_I ↦*_{w$} P_F`).
* `Papers.arxiv_1902_02439.guess`, `Validates`: guessing and validation primitives of Section 4.

## Main results

* `Papers.arxiv_1902_02439.theorem_ambiguity`: Theorem 4.1 (`th:ambiguity`).
* `Papers.arxiv_1902_02439.not_isAmbiguous_of_isDeterministic`: deterministic parsing table
  implies unambiguity.
* `Papers.arxiv_1902_02439.weakWord_of_sraExecStar`,
  `Papers.arxiv_1902_02439.language_le_approxLanguage`: approximate automaton over-approximates
  `ℒ(𝒮) = ℒ(𝒢)`.
* `Papers.arxiv_1902_02439.rrConflict_path_decomp`,
  `Papers.arxiv_1902_02439.srConflict_path_decomp`: path decomposition matching Equations (1)
  and (2).
* `Papers.arxiv_1902_02439.isAmbiguous_of_validated_rr`,
  `Papers.arxiv_1902_02439.isAmbiguous_of_validated_sr`: soundness of the guessing/validation
  strategy.
-/

public section

namespace Papers.arxiv_1902_02439

variable {T : Type*} {g : ContextFreeGrammar T} {Q : Type*}

section AmbiguityTheorem

/-- Two execution steps `c ⇝ c₁` and `c ⇝ c₂` from configuration `c = ⟨h, s, w, t⟩`
are in conflict on `x ∈ T ∪ {$}` (`arXiv:1902.02439`, Section 4, `main.tex:1134-1145`). -/
inductive StepsInConflict (table : ParsingTable g Q) :
    SRConfig g Q → SRConfig g Q → SRConfig g Q → Option T → Prop
  /-- Scenario (i): r/r conflict — both steps are inferred by rule `(R)` on `[x]` with
  distinct productions `r₁ ≠ r₂`. -/
  | rr {h : Option (Option T)} {s s₁' s₂' : List Q} {P R₁ R₂ Q₁ Q₂ : Q} {x : Option T}
      {r₁ r₂ : ContextFreeRule T g.NT} {w : List (Option T)}
      {t : List (ContextFreeRule T g.NT)}
      (hconf : HasConflict table P x)
      (htop : s.head? = some P)
      (hne : r₁ ≠ r₂)
      (htrans₁ : table.toSRAutomaton.tauSR P (.prospective x R₁ r₁) = some Q₁)
      (hpop₁ : s₁' = s.drop r₁.output.length)
      (htop₁' : s₁'.head? = some R₁)
      (htrans₂ : table.toSRAutomaton.tauSR P (.prospective x R₂ r₂) = some Q₂)
      (hpop₂ : s₂' = s.drop r₂.output.length)
      (htop₂' : s₂'.head? = some R₂)
      (hprosp : h = none ∨ h = some x) :
      StepsInConflict table ⟨h, s, w, t⟩
        ⟨some x, Q₁ :: s₁', w, r₁ :: t⟩
        ⟨some x, Q₂ :: s₂', w, r₂ :: t⟩ x
  /-- Scenario (ii), shift vs. reduce: s/r conflict on `x`. -/
  | sr {h : Option (Option T)} {s s' : List Q} {P R Q₁ Q₂ : Q} {x : Option T}
      {r : ContextFreeRule T g.NT} {w : List (Option T)}
      {t : List (ContextFreeRule T g.NT)}
      (hconf : HasConflict table P x)
      (htop : s.head? = some P)
      (htrans₁ : table.toSRAutomaton.tauSR P (.concrete x) = some Q₁)
      (htrans₂ : table.toSRAutomaton.tauSR P (.prospective x R r) = some Q₂)
      (hpop : s' = s.drop r.output.length)
      (htop' : s'.head? = some R)
      (hprosp : h = none ∨ h = some x) :
      StepsInConflict table ⟨h, s, w, t⟩
        ⟨none, Q₁ :: s, w ++ [x], t⟩
        ⟨some x, Q₂ :: s', w, r :: t⟩ x
  /-- Scenario (ii), reduce vs. shift: symmetric s/r conflict on `x`. -/
  | rs {h : Option (Option T)} {s s' : List Q} {P R Q₁ Q₂ : Q} {x : Option T}
      {r : ContextFreeRule T g.NT} {w : List (Option T)}
      {t : List (ContextFreeRule T g.NT)}
      (hconf : HasConflict table P x)
      (htop : s.head? = some P)
      (htrans₁ : table.toSRAutomaton.tauSR P (.prospective x R r) = some Q₁)
      (hpop : s' = s.drop r.output.length)
      (htop' : s'.head? = some R)
      (htrans₂ : table.toSRAutomaton.tauSR P (.concrete x) = some Q₂)
      (hprosp : h = none ∨ h = some x) :
      StepsInConflict table ⟨h, s, w, t⟩
        ⟨some x, Q₁ :: s', w, r :: t⟩
        ⟨none, Q₂ :: s, w ++ [x], t⟩ x

/-- Every `StepsInConflict` witnesses a conflict in the parsing table at the top state of `c`. -/
theorem StepsInConflict.hasConflict {table : ParsingTable g Q}
    {c c₁ c₂ : SRConfig g Q} {x : Option T} (h : StepsInConflict table c c₁ c₂ x) :
    ∃ P, c.stateStack.head? = some P ∧ HasConflict table P x := by
  cases h with
  | rr hconf htop _ _ _ _ _ _ _ _ => exact ⟨_, htop, hconf⟩
  | sr hconf htop _ _ _ _ _ => exact ⟨_, htop, hconf⟩
  | rs hconf htop _ _ _ _ _ => exact ⟨_, htop, hconf⟩

/-- The first branch of `StepsInConflict` is a valid `SRAExecStep`. -/
theorem StepsInConflict.step_left {table : ParsingTable g Q}
    {c c₁ c₂ : SRConfig g Q} {x : Option T} (h : StepsInConflict table c c₁ c₂ x) :
    SRAExecStep table.toSRAutomaton c c₁ := by
  cases h with
  | rr _ htop _ htrans₁ hpop₁ htop₁' _ _ _ hprosp =>
    exact .reduce htop htrans₁ hpop₁ htop₁' hprosp
  | sr _ htop htrans₁ _ _ _ hprosp =>
    exact .shift htop htrans₁ hprosp
  | rs _ htop htrans₁ hpop htop' _ hprosp =>
    exact .reduce htop htrans₁ hpop htop' hprosp

/-- The second branch of `StepsInConflict` is a valid `SRAExecStep`. -/
theorem StepsInConflict.step_right {table : ParsingTable g Q}
    {c c₁ c₂ : SRConfig g Q} {x : Option T} (h : StepsInConflict table c c₁ c₂ x) :
    SRAExecStep table.toSRAutomaton c c₂ := by
  cases h with
  | rr _ htop _ _ _ _ htrans₂ hpop₂ htop₂' hprosp =>
    exact .reduce htop htrans₂ hpop₂ htop₂' hprosp
  | sr _ htop _ htrans₂ hpop htop' hprosp =>
    exact .reduce htop htrans₂ hpop htop' hprosp
  | rs _ htop _ _ _ htrans₂ hprosp =>
    exact .shift htop htrans₂ hprosp

/-- No non-empty execution can leave the word unchanged while terminating with
`prospective = none`. -/
private theorem sraExecStar_eq_of_same_word_prospective_none {table : ParsingTable g Q}
    {c₁ c₂ : SRConfig g Q}
    (h : SRAExecStar table.toSRAutomaton c₁ c₂)
    (hword : c₁.word = c₂.word)
    (hprosp₂ : c₂.prospective = none) :
    c₁ = c₂ := by
  cases h using Relation.ReflTransGen.head_induction_on with
  | refl => rfl
  | head hstep hrest =>
    exfalso
    cases hstep with
    | @shift _ _ _ _ x w _ _ _ _ =>
      obtain ⟨rem, hrem⟩ := SRAExecStar.exists_append_word hrest
      have hl := congrArg List.length (hword.trans hrem)
      simp only [List.length_append, List.length_singleton] at hl
      omega
    | @reduce _ _ _ _ _ _ x _ w _ _ _ _ _ _ =>
      have hcompat₂ : ProspectiveCompat c₂.prospective [] :=
        (prospectiveCompat_iff _ _).mpr (fun _ hc ↦ by rw [hprosp₂] at hc; cases hc)
      obtain ⟨rem, hrem, hcompat, _⟩ :=
        sraExecStar_to_srParseSteps (rem₂ := []) hrest hcompat₂
      obtain ⟨rem', hrem'⟩ := (prospectiveCompat_iff _ _).mp hcompat x rfl
      simp only [List.append_nil] at hrem'
      rw [hrem'] at hrem
      have hl := congrArg List.length (hword.trans hrem)
      simp only [List.length_append, List.length_cons] at hl
      omega

private theorem shift_step_symbol_eq_head {table : ParsingTable g Q}
    {s : List Q} {x : Option T} {w : List (Option T)} {t : List (ContextFreeRule T g.NT)}
    {c₂ : SRConfig g Q} {rem : List (Option T)}
    (hrest : SRAExecStar table.toSRAutomaton ⟨none, s, w ++ [x], t⟩ c₂)
    (hword : c₂.word = w ++ rem) :
    ∃ rem', rem = x :: rem' := by
  obtain ⟨rem', hrem'⟩ := SRAExecStar.exists_append_word hrest
  have h1 : w ++ rem = w ++ (x :: rem') := by
    simpa [List.append_assoc] using hword.symm.trans hrem'
  exact ⟨rem', List.append_cancel_left h1⟩

private theorem reduce_step_symbol_eq_head {table : ParsingTable g Q}
    {s : List Q} {x : Option T} {w : List (Option T)} {t : List (ContextFreeRule T g.NT)}
    {c₂ : SRConfig g Q} {rem : List (Option T)}
    (hrest : SRAExecStar table.toSRAutomaton ⟨some x, s, w, t⟩ c₂)
    (hprosp₂ : c₂.prospective = none)
    (hword : c₂.word = w ++ rem) :
    ∃ rem', rem = x :: rem' := by
  have hcompat₂ : ProspectiveCompat c₂.prospective [] :=
    (prospectiveCompat_iff _ _).mpr (fun _ hc ↦ by rw [hprosp₂] at hc; cases hc)
  obtain ⟨rem₁, hrem₁, hcompat, _⟩ :=
    sraExecStar_to_srParseSteps (rem₂ := []) hrest hcompat₂
  obtain ⟨rem', hrem'⟩ := (prospectiveCompat_iff _ _).mp hcompat x rfl
  simp only [List.append_nil] at hrem'
  have h1 : w ++ rem = w ++ rem₁ := hword.symm.trans hrem₁
  exact ⟨rem', (List.append_cancel_left h1).trans hrem'⟩

/-- Core divergence lemma for Theorem 4.1 (`→`): two executions from the same configuration `c`
reaching the same final word `u_fin` with `prospective = none` and distinct production stacks
`t₁ ≠ t₂` must diverge at some configuration `c_div` on conflicting steps. -/
private theorem exists_conflict_divergence {table : ParsingTable g Q}
    {c : SRConfig g Q} {s₁ s₂ : List Q} {u_fin : List (Option T)}
    {t₁ t₂ : List (ContextFreeRule T g.NT)}
    (h₁ : SRAExecStar table.toSRAutomaton c ⟨none, s₁, u_fin, t₁⟩)
    (h₂ : SRAExecStar table.toSRAutomaton c ⟨none, s₂, u_fin, t₂⟩)
    (hne : t₁ ≠ t₂) :
    ∃ (c_div c' c'' : SRConfig g Q) (x : Option T),
      SRAExecStar table.toSRAutomaton c c_div ∧
      SRAExecStep table.toSRAutomaton c_div c' ∧
      SRAExecStar table.toSRAutomaton c' ⟨none, s₁, u_fin, t₁⟩ ∧
      SRAExecStep table.toSRAutomaton c_div c'' ∧
      SRAExecStar table.toSRAutomaton c'' ⟨none, s₂, u_fin, t₂⟩ ∧
      StepsInConflict table c_div c' c'' x := by
  generalize hfin₁ : (⟨none, s₁, u_fin, t₁⟩ : SRConfig g Q) = c_fin₁ at h₁
  induction h₁ using Relation.ReflTransGen.head_induction_on with
  | refl =>
    subst hfin₁
    have heq := sraExecStar_eq_of_same_word_prospective_none h₂ rfl rfl
    exact absurd (SRConfig.mk.inj heq).2.2.2 hne
  | @head c₀ c₁_mid hstep₁ hrest₁ ih =>
    cases h₂ using Relation.ReflTransGen.head_induction_on with
    | refl =>
      have hfull₁ : SRAExecStar table.toSRAutomaton ⟨none, s₂, u_fin, t₂⟩ ⟨none, s₁, u_fin, t₁⟩ :=
        hfin₁ ▸ Relation.ReflTransGen.head hstep₁ hrest₁
      have heq := sraExecStar_eq_of_same_word_prospective_none hfull₁ rfl rfl
      exact absurd (SRConfig.mk.inj heq).2.2.2.symm hne
    | @head _ c₂_mid hstep₂ hrest₂ =>
      obtain ⟨rem, hrem⟩ :=
        SRAExecStar.exists_append_word (Relation.ReflTransGen.head hstep₂ hrest₂)
      have hrem₁ : c_fin₁.word = c₀.word ++ rem := by rw [← hfin₁]; exact hrem
      have hprosp_fin₁ : c_fin₁.prospective = none := by rw [← hfin₁]
      cases hstep₁ with
      | @shift h₀ s P Q₁ x₁ w t htop₁ htrans₁ hprosp₁ =>
        obtain ⟨rem₁', hrem_eq₁⟩ := shift_step_symbol_eq_head hrest₁ hrem₁
        cases hstep₂ with
        | @shift _ _ P₂ Q₂ x₂ _ _ htop₂ htrans₂ hprosp₂ =>
          obtain ⟨rem₂', hrem_eq₂⟩ := shift_step_symbol_eq_head hrest₂ hrem
          have hx_eq : x₁ = x₂ := (List.cons.inj (hrem_eq₁.symm.trans hrem_eq₂)).1
          subst hx_eq
          rw [htop₁, Option.some.injEq] at htop₂
          subst htop₂
          rw [htrans₁, Option.some.injEq] at htrans₂
          subst htrans₂
          obtain ⟨c_div, c', c'', x, hp, hs₁, hr₁, hs₂, hr₂, hconf⟩ := ih hrest₂
          exact ⟨c_div, c', c'', x,
            Relation.ReflTransGen.head (SRAExecStep.shift htop₁ htrans₁ hprosp₁) hp,
            hs₁, hr₁, hs₂, hr₂, hconf⟩
        | @reduce _ _ s₂' P₂ R₂ Q₂ x₂ r₂ _ _ htop₂ htrans₂ hpop₂ htop₂' hprosp₂ =>
          obtain ⟨rem₂', hrem_eq₂⟩ := reduce_step_symbol_eq_head hrest₂ rfl hrem
          have hx_eq : x₁ = x₂ := (List.cons.inj (hrem_eq₁.symm.trans hrem_eq₂)).1
          subst hx_eq
          rw [htop₁, Option.some.injEq] at htop₂
          subst htop₂
          obtain ⟨hla₂, _, _⟩ :=
            table.toSRAutomaton_tauSR_prospective_eq_some_iff.mp htrans₂
          have hconf : HasConflict table P x₁ :=
            (hasConflict_iff table P x₁).mpr (Or.inl ((hasSRConflict_iff table P x₁).mpr
              ⟨by simp [← ParsingTable.toSRAutomaton_tauSR_concrete, htrans₁], ⟨r₂, hla₂⟩⟩))
          exact ⟨⟨h₀, s, w, t⟩, ⟨none, Q₁ :: s, w ++ [x₁], t⟩, ⟨some x₁, Q₂ :: s₂', w, r₂ :: t⟩,
            x₁, .refl,
            .shift htop₁ htrans₁ hprosp₁, hfin₁ ▸ hrest₁,
            .reduce htop₁ htrans₂ hpop₂ htop₂' hprosp₁, hrest₂,
            .sr hconf htop₁ htrans₁ htrans₂ hpop₂ htop₂' hprosp₁⟩
      | @reduce h₀ s s₁' P R₁ Q₁ x₁ r₁ w t htop₁ htrans₁ hpop₁ htop₁' hprosp₁ =>
        obtain ⟨rem₁', hrem_eq₁⟩ := reduce_step_symbol_eq_head hrest₁ hprosp_fin₁ hrem₁
        cases hstep₂ with
        | @shift _ _ P₂ Q₂ x₂ _ _ htop₂ htrans₂ hprosp₂ =>
          obtain ⟨rem₂', hrem_eq₂⟩ := shift_step_symbol_eq_head hrest₂ hrem
          have hx_eq : x₁ = x₂ := (List.cons.inj (hrem_eq₁.symm.trans hrem_eq₂)).1
          subst hx_eq
          rw [htop₁, Option.some.injEq] at htop₂
          subst htop₂
          obtain ⟨hla₁, _, _⟩ :=
            table.toSRAutomaton_tauSR_prospective_eq_some_iff.mp htrans₁
          have hconf : HasConflict table P x₁ :=
            (hasConflict_iff table P x₁).mpr (Or.inl ((hasSRConflict_iff table P x₁).mpr
              ⟨by simp [← ParsingTable.toSRAutomaton_tauSR_concrete, htrans₂], ⟨r₁, hla₁⟩⟩))
          exact ⟨⟨h₀, s, w, t⟩, ⟨some x₁, Q₁ :: s₁', w, r₁ :: t⟩, ⟨none, Q₂ :: s, w ++ [x₁], t⟩,
            x₁, .refl,
            .reduce htop₁ htrans₁ hpop₁ htop₁' hprosp₁, hfin₁ ▸ hrest₁,
            .shift htop₁ htrans₂ hprosp₁, hrest₂,
            .rs hconf htop₁ htrans₁ hpop₁ htop₁' htrans₂ hprosp₁⟩
        | @reduce _ _ s₂' P₂ R₂ Q₂ x₂ r₂ _ _ htop₂ htrans₂ hpop₂ htop₂' hprosp₂ =>
          obtain ⟨rem₂', hrem_eq₂⟩ := reduce_step_symbol_eq_head hrest₂ rfl hrem
          have hx_eq : x₁ = x₂ := (List.cons.inj (hrem_eq₁.symm.trans hrem_eq₂)).1
          subst hx_eq
          rw [htop₁, Option.some.injEq] at htop₂
          subst htop₂
          classical
          by_cases hreq : r₁ = r₂
          · subst hreq
            rw [← hpop₁] at hpop₂
            subst hpop₂
            rw [htop₁', Option.some.injEq] at htop₂'
            subst htop₂'
            rw [htrans₁, Option.some.injEq] at htrans₂
            subst htrans₂
            obtain ⟨c_div, c', c'', x, hp, hs₁, hr₁, hs₂, hr₂, hconf⟩ := ih hrest₂
            exact ⟨c_div, c', c'', x,
              Relation.ReflTransGen.head
                (SRAExecStep.reduce htop₁ htrans₁ hpop₁ htop₁' hprosp₁) hp,
              hs₁, hr₁, hs₂, hr₂, hconf⟩
          · obtain ⟨hla₁, _, _⟩ :=
              table.toSRAutomaton_tauSR_prospective_eq_some_iff.mp htrans₁
            obtain ⟨hla₂, _, _⟩ :=
              table.toSRAutomaton_tauSR_prospective_eq_some_iff.mp htrans₂
            have hconf : HasConflict table P x₁ :=
              (hasConflict_iff table P x₁).mpr (Or.inr ((hasRRConflict_iff table P x₁).mpr
                ⟨r₁, r₂, hreq, hla₁, hla₂⟩))
            exact ⟨⟨h₀, s, w, t⟩, ⟨some x₁, Q₁ :: s₁', w, r₁ :: t⟩,
              ⟨some x₁, Q₂ :: s₂', w, r₂ :: t⟩, x₁, .refl,
              .reduce htop₁ htrans₁ hpop₁ htop₁' hprosp₁, hfin₁ ▸ hrest₁,
              .reduce htop₁ htrans₂ hpop₂ htop₂' hprosp₁, hrest₂,
              .rr hconf htop₁ hreq htrans₁ hpop₁ htop₁' htrans₂ hpop₂ htop₂' hprosp₁⟩

/-- Helper for the s/r case of Theorem 4.1 (`←`): if an accepting pair diverges by shift vs.
reduce from a reachable configuration `c`, the final production stacks differ. -/
private theorem prodStack_ne_of_sr_branch {table : ParsingTable g Q}
    {w : List T} {h₀ : Option (Option T)} {s s' s₁ s₂ : List Q}
    {P R Q₁ Q₂ : Q} {x : Option T} {r : ContextFreeRule T g.NT}
    {w_pref : List (Option T)} {t t₁ t₂ : List (ContextFreeRule T g.NT)}
    (hpref : SRAExecStar table.toSRAutomaton (initConfig table.toSRAutomaton) ⟨h₀, s, w_pref, t⟩)
    (htop : s.head? = some P)
    (htrans₁ : table.toSRAutomaton.tauSR P (.concrete x) = some Q₁)
    (htrans₂ : table.toSRAutomaton.tauSR P (.prospective x R r) = some Q₂)
    (hpop : s' = s.drop r.output.length)
    (htop' : s'.head? = some R)
    (hprosp : h₀ = none ∨ h₀ = some x)
    (hbranch₁ : SRAExecStar table.toSRAutomaton ⟨none, Q₁ :: s, w_pref ++ [x], t⟩
      ⟨none, s₁, w.map some ++ [none], t₁⟩)
    (hbranch₂ : SRAExecStar table.toSRAutomaton ⟨some x, Q₂ :: s', w_pref, r :: t⟩
      ⟨none, s₂, w.map some ++ [none], t₂⟩) :
    t₁ ≠ t₂ := by
  have hnone_compat : ProspectiveCompat (T := T) none [] :=
    (prospectiveCompat_iff _ _).mpr (fun _ hc ↦ by cases hc)
  obtain ⟨rem₁, hword₁, _, hsr₁⟩ :=
    sraExecStar_to_srParseSteps (rem₂ := []) hbranch₁ hnone_compat
  obtain ⟨rem₂, hword₂, hcompat₂, hsr₂⟩ :=
    sraExecStar_to_srParseSteps (rem₂ := []) hbranch₂ hnone_compat
  simp only [List.append_nil] at hcompat₂ hsr₁ hsr₂
  have hrem_eq : rem₂ = x :: rem₁ := by
    have h1 : w_pref ++ rem₂ = w_pref ++ (x :: rem₁) := by
      simpa [List.append_assoc] using hword₂.symm.trans hword₁
    exact List.append_cancel_left h1
  have hcompat_c : ProspectiveCompat h₀ (x :: rem₁) :=
    (prospectiveCompat_iff _ _).mpr fun y hy ↦ by
      rcases hprosp with hnone | hsome
      · rw [hnone] at hy
        cases hy
      · rw [hsome, Option.some.injEq] at hy
        subst hy
        exact ⟨rem₁, rfl⟩
  obtain ⟨rem₀, hword₀, _, hsr₀⟩ :=
    sraExecStar_to_srParseSteps (rem₂ := x :: rem₁) hpref hcompat_c
  simp only [initConfig_word, List.nil_append] at hword₀
  simp only [initConfig_stateStack, initConfig_prodStack, ParsingTable.toSRAutomaton_init] at hsr₀
  have hfull_word : w.map some ++ [none] = rem₀ ++ (x :: rem₁) := by
    rw [← hword₀]
    simpa [List.append_assoc] using hword₁
  have hcle : rem₀.length ≤ w.length := by
    have hl := congrArg List.length hfull_word
    simp only [List.length_append, List.length_cons, List.length_map, List.length_nil] at hl
    omega
  have hu_eq : (w.drop rem₀.length).map some ++ [none] = x :: rem₁ := by
    have hdrop := congrArg (List.drop rem₀.length) hfull_word
    rw [List.drop_left, List.drop_append_of_le_length (by simpa using hcle),
      ← List.map_drop] at hdrop
    exact hdrop
  rw [← hfull_word] at hsr₀
  obtain ⟨γ, hstack⟩ := srParseSteps_stackMatches_of_unread (hu_eq ▸ hsr₀)
  cases s with
  | nil => simp at htop
  | cons P' rest =>
    simp only [List.head?_cons, Option.some.injEq] at htop
    subst htop
    rw [ParsingTable.toSRAutomaton_tauSR_concrete] at htrans₁
    obtain ⟨hla, _, hgoto⟩ :=
      table.toSRAutomaton_tauSR_prospective_eq_some_iff.mp htrans₂
    rw [hrem_eq] at hsr₂
    exact srParseSteps_shift_reduce_ne hstack rfl hu_eq htrans₁ hla hpop htop' hgoto hsr₁ hsr₂

/-- **Theorem 4.1 (`th:ambiguity`, `main.tex:1151-1180`)**:
A context-free grammar `𝒢` is ambiguous iff there exists `w ∈ T*` and two accepting executions
of its SR-automaton `𝒮` for `w$` that share a common prefix to a configuration `C`, then diverge
on two steps `C ⇝ C'` and `C ⇝ C''` that are in conflict on some symbol `x ∈ T ∪ {$}`. -/
theorem theorem_ambiguity (table : ParsingTable g Q) :
    IsAmbiguous g ↔
      ∃ (w : List T) (s₁ s₂ : List Q) (t₁ t₂ : List (ContextFreeRule T g.NT))
        (C C' C'' : SRConfig g Q) (x : Option T),
        SRAExecStar table.toSRAutomaton (initConfig table.toSRAutomaton) C ∧
        SRAExecStep table.toSRAutomaton C C' ∧
        SRAExecStar table.toSRAutomaton C' ⟨none, s₁, w.map some ++ [none], t₁⟩ ∧
        SRAExecStep table.toSRAutomaton C C'' ∧
        SRAExecStar table.toSRAutomaton C'' ⟨none, s₂, w.map some ++ [none], t₂⟩ ∧
        StepsInConflict table C C' C'' x := by
  constructor
  · intro hamb
    rcases (isAmbiguous_iff g).mp hamb with ⟨w, t₁, t₂, hne, hderiv₁, hderiv₂⟩
    obtain ⟨s₁, hexec₁⟩ := theorem_tableAndSR_forward table w t₁ (srParseAccepts_complete hderiv₁)
    obtain ⟨s₂, hexec₂⟩ := theorem_tableAndSR_forward table w t₂ (srParseAccepts_complete hderiv₂)
    obtain ⟨C, C', C'', x, hpref, hs₁, hr₁, hs₂, hr₂, hconf⟩ :=
      exists_conflict_divergence hexec₁ hexec₂ hne
    exact ⟨w, s₁, s₂, t₁, t₂, C, C', C'', x, hpref, hs₁, hr₁, hs₂, hr₂, hconf⟩
  · rintro ⟨w, s₁, s₂, t₁, t₂, C, C', C'', x, hpref, hs₁, hr₁, hs₂, hr₂, hconf⟩
    have hacc₁ : SRAExecStar table.toSRAutomaton (initConfig table.toSRAutomaton)
        ⟨none, s₁, w.map some ++ [none], t₁⟩ :=
      hpref.trans (Relation.ReflTransGen.head hs₁ hr₁)
    have hacc₂ : SRAExecStar table.toSRAutomaton (initConfig table.toSRAutomaton)
        ⟨none, s₂, w.map some ++ [none], t₂⟩ :=
      hpref.trans (Relation.ReflTransGen.head hs₂ hr₂)
    have hderiv₁ := sraExecStar_accept_rightmostDeriv table hacc₁
    have hderiv₂ := sraExecStar_accept_rightmostDeriv table hacc₂
    have hne : t₁ ≠ t₂ := by
      cases hconf with
      | @rr _ _ _ _ _ _ _ _ _ _ r₁ r₂ _ t _ _ hne_r _ _ _ _ _ _ _ =>
        obtain ⟨p₁, hp₁⟩ := SRAExecStar.exists_prefix_prodStack hr₁
        obtain ⟨p₂, hp₂⟩ := SRAExecStar.exists_prefix_prodStack hr₂
        intro heq
        have h1 : (p₁ ++ [r₁]) ++ t = (p₂ ++ [r₂]) ++ t := by
          simpa [List.append_assoc] using hp₁.symm.trans (heq.trans hp₂)
        have h2 := List.append_inj_left' h1 rfl
        exact hne_r (List.singleton_injective (List.append_inj_right' h2 (by simp)))
      | sr _ htop htrans₁ htrans₂ hpop htop' hprosp =>
        exact prodStack_ne_of_sr_branch hpref htop htrans₁ htrans₂ hpop htop' hprosp hr₁ hr₂
      | rs _ htop htrans₁ hpop htop' htrans₂ hprosp =>
        exact (prodStack_ne_of_sr_branch hpref htop htrans₂ htrans₁ hpop htop' hprosp hr₂ hr₁).symm
    exact (isAmbiguous_iff g).mpr ⟨w, t₁, t₂, hne, hderiv₁, hderiv₂⟩

/-- **Deterministic parsing table implies unambiguity (`main.tex:687-688`)**:
If an LR parsing table `(𝒜, ℒ𝒜)` of `𝒢` is deterministic (conflict-free), then `𝒢` is
unambiguous. -/
theorem not_isAmbiguous_of_isDeterministic (table : ParsingTable g Q)
    (hdet : IsDeterministic table) : ¬ IsAmbiguous g := by
  intro hamb
  obtain ⟨_, _, _, _, _, _, _, _, x, _, _, _, _, _, hconf⟩ :=
    (theorem_ambiguity table).mp hamb
  obtain ⟨P, _, hP⟩ := hconf.hasConflict
  exact (isDeterministic_iff table).mp hdet P x hP

end AmbiguityTheorem

section ApproximateTransitionRelations

/-- Strong concrete transition `P —x→ Q'` (`arXiv:1902.02439`, Definition 4.2, `main.tex:1242`):
`P —x→ Q'` iff `τ_sr(P, x) = Q'`. -/
def StrongShift (S : SRAutomaton g Q) (P : Q) (x : Option T) (Q' : Q) : Prop :=
  S.tauSR P (.concrete x) = some Q'

/-- Strong prospective transition `P —[x]→ Q'` (`arXiv:1902.02439`, Definition 4.2,
`main.tex:1243-1244`): `P —[x]→ Q'` iff `τ_sr(P, [x] : R : p) = Q'` for some `R` and `p`. -/
def StrongReduce (S : SRAutomaton g Q) (P : Q) (x : Option T) (Q' : Q) : Prop :=
  ∃ (R : Q) (r : ContextFreeRule T g.NT), S.tauSR P (.prospective x R r) = some Q'

/-- Reflexive-transitive closure `P —[x]→* Q'` of strong prospective transitions on `[x]`. -/
abbrev StrongReduceStar (S : SRAutomaton g Q) (x : Option T) : Q → Q → Prop :=
  Relation.ReflTransGen (fun P Q' ↦ StrongReduce S P x Q')

/-- Weak single-symbol transition `P =x⇒ Q'` (`arXiv:1902.02439`, Definition 4.2,
`main.tex:1246`): `P —[x]→* P'` followed by `P' —x→ Q'`. -/
def WeakStep (S : SRAutomaton g Q) (P : Q) (x : Option T) (Q' : Q) : Prop :=
  ∃ P', StrongReduceStar S x P P' ∧ StrongShift S P' x Q'

/-- The approximate labelled transition system `(𝒬, T ∪ {$}, =x⇒)` of an SR-automaton, packaged
as an upstream `Cslib.LTS` (`Cslib.Foundations.Semantics.LTS.Basic`). -/
def SRAutomaton.weakLTS (S : SRAutomaton g Q) : Cslib.LTS Q (Option T) where
  Tr := WeakStep S

/-- Weak multi-symbol transition `P ↦_w Q'` (`arXiv:1902.02439`, Definition 4.2,
`main.tex:1247-1248`), realized directly via `Cslib.LTS.MTr`. -/
abbrev WeakWord (S : SRAutomaton g Q) (P : Q) (w : List (Option T)) (Q' : Q) : Prop :=
  S.weakLTS.MTr P w Q'

/-- Approximate language accepted by the forgetful LTS of `S`: words `w ∈ T*` with
`P_I ↦_{w$} P_F`. -/
def SRAutomaton.approxLanguage (S : SRAutomaton g Q) : Language T :=
  { w | WeakWord S S.init (w.map some ++ [none]) S.final }

/-- Characterization of `StrongShift`. -/
theorem strongShift_iff {S : SRAutomaton g Q} {P Q' : Q} {x : Option T} :
    StrongShift S P x Q' ↔ S.tauSR P (.concrete x) = some Q' :=
  Iff.rfl

/-- Characterization of `StrongReduce`. -/
theorem strongReduce_iff {S : SRAutomaton g Q} {P Q' : Q} {x : Option T} :
    StrongReduce S P x Q' ↔
      ∃ (R : Q) (r : ContextFreeRule T g.NT), S.tauSR P (.prospective x R r) = some Q' :=
  Iff.rfl

/-- Characterization of `WeakStep`. -/
theorem weakStep_iff {S : SRAutomaton g Q} {P Q' : Q} {x : Option T} :
    WeakStep S P x Q' ↔ ∃ P', StrongReduceStar S x P P' ∧ StrongShift S P' x Q' :=
  Iff.rfl

/-- Characterization of `S.weakLTS.Tr`. -/
theorem SRAutomaton.weakLTS_tr_iff (S : SRAutomaton g Q) {P Q' : Q} {x : Option T} :
    S.weakLTS.Tr P x Q' ↔ WeakStep S P x Q' :=
  Iff.rfl

/-- Prepending a strong prospective step `P —[x]→ P₁` to a weak step `P₁ =x⇒ Q'` gives
`P =x⇒ Q'`. -/
theorem WeakStep.of_strongReduce {S : SRAutomaton g Q} {P P₁ Q' : Q} {x : Option T}
    (hred : StrongReduce S P x P₁) (hweak : WeakStep S P₁ x Q') :
    WeakStep S P x Q' := by
  rcases hweak with ⟨P₂, hstar, hshift⟩
  exact ⟨P₂, Relation.ReflTransGen.head hred hstar, hshift⟩

/-- Over-approximation lemma: every SR-automaton execution `c₁ ⇝* c₂` terminating with
`c₂.prospective = none` projects to a `WeakWord` path between the top states of `c₁` and `c₂`
spelling the word delta `v`. -/
theorem weakWord_of_sraExecStar {S : SRAutomaton g Q} {c₁ c₂ : SRConfig g Q}
    {P Q' : Q} {v : List (Option T)}
    (h : SRAExecStar S c₁ c₂)
    (hprosp₂ : c₂.prospective = none)
    (htop₁ : c₁.stateStack.head? = some P)
    (htop₂ : c₂.stateStack.head? = some Q')
    (hword : c₂.word = c₁.word ++ v) :
    WeakWord S P v Q' ∧ ∀ x, c₁.prospective = some x → ∃ v', v = x :: v' := by
  induction h using Relation.ReflTransGen.head_induction_on generalizing P v with
  | refl =>
    have hv : v = [] := (List.append_right_eq_self.mp hword.symm)
    subst hv
    rw [htop₁, Option.some.injEq] at htop₂
    subst htop₂
    refine ⟨Cslib.LTS.MTr.refl, fun x hx ↦ ?_⟩
    rw [hprosp₂] at hx
    cases hx
  | head hstep hrest ih =>
    cases hstep with
    | @shift h₀ s P₀ Q_mid x w t htop₀ htrans hprosp =>
      simp only at htop₁ hword
      rw [htop₀, Option.some.injEq] at htop₁
      subst htop₁
      obtain ⟨rem', hrem'⟩ := SRAExecStar.exists_append_word hrest
      have hv_eq : v = x :: rem' := by
        have h1 : w ++ v = w ++ (x :: rem') := by
          simpa [List.append_assoc] using hword.symm.trans hrem'
        exact List.append_cancel_left h1
      subst hv_eq
      obtain ⟨hweak_rest, _⟩ := ih rfl hrem'
      have hws : S.weakLTS.Tr P₀ x Q_mid := ⟨P₀, .refl, htrans⟩
      refine ⟨Cslib.LTS.MTr.stepL hws hweak_rest, fun y hy ↦ ?_⟩
      rcases hprosp with hnone | hsome
      · rw [hnone] at hy
        cases hy
      · rw [hsome, Option.some.injEq] at hy
        subst hy
        exact ⟨rem', rfl⟩
    | @reduce h₀ s s' P₀ R Q_mid x r w t htop₀ htrans _ _ hprosp =>
      simp only at htop₁ hword
      rw [htop₀, Option.some.injEq] at htop₁
      subst htop₁
      obtain ⟨hweak_rest, hcompat_mid⟩ := ih rfl hword
      obtain ⟨v', hv'⟩ := hcompat_mid x rfl
      subst hv'
      have hcons := (Cslib.LTS.MTr.cons_iff (lts := S.weakLTS)).mp hweak_rest
      obtain ⟨Q₁, hws₁, hrest_w⟩ := hcons
      have hred : StrongReduce S P₀ x Q_mid := ⟨R, r, htrans⟩
      have hws : S.weakLTS.Tr P₀ x Q₁ := WeakStep.of_strongReduce hred hws₁
      refine ⟨Cslib.LTS.MTr.stepL hws hrest_w, fun y hy ↦ ?_⟩
      rcases hprosp with hnone | hsome
      · rw [hnone] at hy
        cases hy
      · rw [hsome, Option.some.injEq] at hy
        subst hy
        exact ⟨v', rfl⟩

/-- **Over-approximation theorem (`main.tex:723-725`)**:
The approximate LTS of `table.toSRAutomaton` accepts a superset of `ℒ(𝒮) = ℒ(𝒢)`. -/
theorem language_le_approxLanguage (table : ParsingTable g Q) :
    table.toSRAutomaton.language ≤ table.toSRAutomaton.approxLanguage := by
  intro w hw
  rcases (SRAutomaton.mem_language_iff table.toSRAutomaton w).mp hw with ⟨s, t, hexec⟩
  have hfin : s.head? = some table.toSRAutomaton.final := by
    rw [ParsingTable.toSRAutomaton_final]
    exact sraExecStar_accept_top_eq_final table hexec
  exact (weakWord_of_sraExecStar hexec rfl (initConfig_head?_stateStack _) hfin
    (v := w.map some ++ [none]) (by simp)).1

/-- The approximate LTS of `table.toSRAutomaton` accepts a superset of `g.language`. -/
theorem grammar_language_le_approxLanguage (table : ParsingTable g Q) :
    g.language ≤ table.toSRAutomaton.approxLanguage := by
  rw [← corollary_tableAndSR table]
  exact language_le_approxLanguage table

/-- Decompose any execution `c₁ ⇝* c₂` at its very last `(S)`-step: `P₁ ↦_{w₁} R —[x]→* P₂`. -/
theorem prefix_path_decomp {S : SRAutomaton g Q} {c₁ c₂ : SRConfig g Q}
    {P₁ P₂ : Q} {x : Option T}
    (h : SRAExecStar S c₁ c₂)
    (hprosp₂ : c₂.prospective = none ∨ c₂.prospective = some x)
    (htop₁ : c₁.stateStack.head? = some P₁)
    (htop₂ : c₂.stateStack.head? = some P₂) :
    ∃ (R : Q) (w₁ : List (Option T)),
      c₂.word = c₁.word ++ w₁ ∧
      WeakWord S P₁ w₁ R ∧
      StrongReduceStar S x R P₂ := by
  induction h generalizing P₂ with
  | refl =>
    rw [htop₁, Option.some.injEq] at htop₂
    subst htop₂
    exact ⟨P₁, [], by simp, Cslib.LTS.MTr.refl, .refl⟩
  | tail hprev hstep ih =>
    cases hstep with
    | @shift h_mid s_mid P_mid Q_mid y w_mid t_mid htop_mid htrans hprosp_mid =>
      simp only at htop₂
      rw [List.head?_cons, Option.some.injEq] at htop₂
      subst htop₂
      have hfull := hprev.tail (SRAExecStep.shift htop_mid htrans hprosp_mid)
      obtain ⟨w₁, hw₁⟩ := SRAExecStar.exists_append_word hfull
      exact ⟨Q_mid, w₁, hw₁, (weakWord_of_sraExecStar hfull rfl htop₁ rfl hw₁).1, .refl⟩
    | @reduce h_mid s_mid s' P_mid R_open Q_mid y r w_mid t_mid
        htop_mid htrans _ _ hprosp_mid =>
      simp only at hprosp₂ htop₂
      rw [List.head?_cons, Option.some.injEq] at htop₂
      subst htop₂
      have hy : y = x := by
        rcases hprosp₂ with hnone | hsome
        · cases hnone
        · exact Option.some.inj hsome
      subst hy
      obtain ⟨R, w₁, hw₁, hweak, hredStar⟩ := ih hprosp_mid htop_mid
      exact ⟨R, w₁, hw₁, hweak, hredStar.tail ⟨R_open, r, htrans⟩⟩

/-- **Equation (1) (`eq:rr`, `main.tex:1293-1314`)**:
Every r/r-conflicting accepting execution pair projects onto a pair of approximate paths
`P_I ↦_{w₁} R —[x]→* P —[x]→ Z_i =x⇒ Q_i ↦_{w₂$} P_F` (`i = 1, 2`). -/
theorem rrConflict_path_decomp {table : ParsingTable g Q}
    {w : List T} {h₀ : Option (Option T)} {s s₁' s₂' s₁ s₂ : List Q}
    {P R₁ R₂ Z₁ Z₂ : Q} {x : Option T}
    {r₁ r₂ : ContextFreeRule T g.NT} {w_pref : List (Option T)}
    {t t₁ t₂ : List (ContextFreeRule T g.NT)}
    (hpref : SRAExecStar table.toSRAutomaton (initConfig table.toSRAutomaton) ⟨h₀, s, w_pref, t⟩)
    (htop : s.head? = some P)
    (htrans₁ : table.toSRAutomaton.tauSR P (.prospective x R₁ r₁) = some Z₁)
    (htrans₂ : table.toSRAutomaton.tauSR P (.prospective x R₂ r₂) = some Z₂)
    (hprosp : h₀ = none ∨ h₀ = some x)
    (hbranch₁ : SRAExecStar table.toSRAutomaton ⟨some x, Z₁ :: s₁', w_pref, r₁ :: t⟩
      ⟨none, s₁, w.map some ++ [none], t₁⟩)
    (hbranch₂ : SRAExecStar table.toSRAutomaton ⟨some x, Z₂ :: s₂', w_pref, r₂ :: t⟩
      ⟨none, s₂, w.map some ++ [none], t₂⟩)
    (hpop₁ : s₁' = s.drop r₁.output.length)
    (htop₁' : s₁'.head? = some R₁)
    (hpop₂ : s₂' = s.drop r₂.output.length)
    (htop₂' : s₂'.head? = some R₂) :
    ∃ (R Q₁ Q₂ : Q) (w_rest : List (Option T)),
      w.map some ++ [none] = w_pref ++ x :: w_rest ∧
      WeakWord table.toSRAutomaton table.automaton.init w_pref R ∧
      StrongReduceStar table.toSRAutomaton x R P ∧
      StrongReduce table.toSRAutomaton P x Z₁ ∧
      WeakStep table.toSRAutomaton Z₁ x Q₁ ∧
      WeakWord table.toSRAutomaton Q₁ w_rest table.automaton.final ∧
      StrongReduce table.toSRAutomaton P x Z₂ ∧
      WeakStep table.toSRAutomaton Z₂ x Q₂ ∧
      WeakWord table.toSRAutomaton Q₂ w_rest table.automaton.final := by
  obtain ⟨R, w₁, hw₁, hweak_pref, hred_pref⟩ :=
    prefix_path_decomp hpref hprosp (initConfig_head?_stateStack _) htop
  rw [ParsingTable.toSRAutomaton_init] at hweak_pref
  simp only [initConfig_word, List.nil_append] at hw₁
  subst hw₁
  have hacc₁ : SRAExecStar table.toSRAutomaton (initConfig table.toSRAutomaton)
      ⟨none, s₁, w.map some ++ [none], t₁⟩ :=
    hpref.trans (Relation.ReflTransGen.head (.reduce htop htrans₁ hpop₁ htop₁' hprosp) hbranch₁)
  have hacc₂ : SRAExecStar table.toSRAutomaton (initConfig table.toSRAutomaton)
      ⟨none, s₂, w.map some ++ [none], t₂⟩ :=
    hpref.trans (Relation.ReflTransGen.head (.reduce htop htrans₂ hpop₂ htop₂' hprosp) hbranch₂)
  have hfin₁ := sraExecStar_accept_top_eq_final table hacc₁
  have hfin₂ := sraExecStar_accept_top_eq_final table hacc₂
  obtain ⟨v, hv⟩ := SRAExecStar.exists_append_word hbranch₁
  obtain ⟨hweak₁, hcompat₁⟩ := weakWord_of_sraExecStar hbranch₁ rfl rfl hfin₁ hv
  obtain ⟨hweak₂, _⟩ := weakWord_of_sraExecStar hbranch₂ rfl rfl hfin₂ hv
  obtain ⟨w_rest, rfl⟩ := hcompat₁ x rfl
  obtain ⟨Q₁, hstep₁, htail₁⟩ := (Cslib.LTS.MTr.cons_iff (lts := table.toSRAutomaton.weakLTS)).mp
    hweak₁
  obtain ⟨Q₂, hstep₂, htail₂⟩ := (Cslib.LTS.MTr.cons_iff (lts := table.toSRAutomaton.weakLTS)).mp
    hweak₂
  exact ⟨R, Q₁, Q₂, w_rest, hv, hweak_pref, hred_pref,
    ⟨R₁, r₁, htrans₁⟩, hstep₁, htail₁,
    ⟨R₂, r₂, htrans₂⟩, hstep₂, htail₂⟩

/-- **Equation (2) (`eq:sr`, `main.tex:1392-1410`)**:
Every s/r-conflicting accepting execution pair projects onto a pair of approximate paths
`P_I ↦_{w₁} R —[x]→* P —x→ Q₁ ↦_{w₂$} P_F` and
`P_I ↦_{w₁} R —[x]→* P —[x]→ Z =x⇒ Q₂ ↦_{w₂$} P_F`. -/
theorem srConflict_path_decomp {table : ParsingTable g Q}
    {w : List T} {h₀ : Option (Option T)} {s s' s₁ s₂ : List Q}
    {P R_open Q₁ Z : Q} {x : Option T}
    {r : ContextFreeRule T g.NT} {w_pref : List (Option T)}
    {t t₁ t₂ : List (ContextFreeRule T g.NT)}
    (hpref : SRAExecStar table.toSRAutomaton (initConfig table.toSRAutomaton) ⟨h₀, s, w_pref, t⟩)
    (htop : s.head? = some P)
    (htrans₁ : table.toSRAutomaton.tauSR P (.concrete x) = some Q₁)
    (htrans₂ : table.toSRAutomaton.tauSR P (.prospective x R_open r) = some Z)
    (hprosp : h₀ = none ∨ h₀ = some x)
    (hbranch₁ : SRAExecStar table.toSRAutomaton ⟨none, Q₁ :: s, w_pref ++ [x], t⟩
      ⟨none, s₁, w.map some ++ [none], t₁⟩)
    (hbranch₂ : SRAExecStar table.toSRAutomaton ⟨some x, Z :: s', w_pref, r :: t⟩
      ⟨none, s₂, w.map some ++ [none], t₂⟩)
    (hpop : s' = s.drop r.output.length)
    (htop' : s'.head? = some R_open) :
    ∃ (R Q₂ : Q) (w_rest : List (Option T)),
      w.map some ++ [none] = w_pref ++ x :: w_rest ∧
      WeakWord table.toSRAutomaton table.automaton.init w_pref R ∧
      StrongReduceStar table.toSRAutomaton x R P ∧
      StrongShift table.toSRAutomaton P x Q₁ ∧
      WeakWord table.toSRAutomaton Q₁ w_rest table.automaton.final ∧
      StrongReduce table.toSRAutomaton P x Z ∧
      WeakStep table.toSRAutomaton Z x Q₂ ∧
      WeakWord table.toSRAutomaton Q₂ w_rest table.automaton.final := by
  obtain ⟨R, w₁, hw₁, hweak_pref, hred_pref⟩ :=
    prefix_path_decomp hpref hprosp (initConfig_head?_stateStack _) htop
  rw [ParsingTable.toSRAutomaton_init] at hweak_pref
  simp only [initConfig_word, List.nil_append] at hw₁
  subst hw₁
  have hacc₁ : SRAExecStar table.toSRAutomaton (initConfig table.toSRAutomaton)
      ⟨none, s₁, w.map some ++ [none], t₁⟩ :=
    hpref.trans (Relation.ReflTransGen.head (.shift htop htrans₁ hprosp) hbranch₁)
  have hacc₂ : SRAExecStar table.toSRAutomaton (initConfig table.toSRAutomaton)
      ⟨none, s₂, w.map some ++ [none], t₂⟩ :=
    hpref.trans (Relation.ReflTransGen.head (.reduce htop htrans₂ hpop htop' hprosp) hbranch₂)
  have hfin₁ := sraExecStar_accept_top_eq_final table hacc₁
  have hfin₂ := sraExecStar_accept_top_eq_final table hacc₂
  obtain ⟨w_rest, hw_rest⟩ := SRAExecStar.exists_append_word hbranch₁
  have hfull : w.map some ++ [none] = w_pref ++ x :: w_rest := by
    simpa [List.append_assoc] using hw_rest
  obtain ⟨hweak₁, _⟩ := weakWord_of_sraExecStar hbranch₁ rfl rfl hfin₁ hw_rest
  obtain ⟨hweak₂, _⟩ := weakWord_of_sraExecStar hbranch₂ rfl rfl hfin₂ hfull
  obtain ⟨Q₂, hstep₂, htail₂⟩ := (Cslib.LTS.MTr.cons_iff (lts := table.toSRAutomaton.weakLTS)).mp
    hweak₂
  exact ⟨R, Q₂, w_rest, hfull, hweak_pref, hred_pref, htrans₁, hweak₁,
    ⟨R_open, r, htrans₂⟩, hstep₂, htail₂⟩

end ApproximateTransitionRelations

section GuessingAndValidation

/-- The `guess(P, Q', l)` set (`arXiv:1902.02439`, Section 4, `main.tex:1271-1273`):
all words `w ∈ (T ∪ {$})*` of length strictly less than `l` such that `P ↦_w Q'`. -/
def guess (S : SRAutomaton g Q) (P Q' : Q) (l : ℕ) : Set (List (Option T)) :=
  { w | w.length < l ∧ WeakWord S P w Q' }

/-- Characterization of membership in `guess`. -/
theorem mem_guess_iff {S : SRAutomaton g Q} {P Q' : Q} {l : ℕ} {w : List (Option T)} :
    w ∈ guess S P Q' l ↔ w.length < l ∧ WeakWord S P w Q' :=
  Iff.rfl

/-- The validation relation (`arXiv:1902.02439`, Section 4, `main.tex:1274-1279`):
`Validates S c w P c'` holds when there is an execution `c ⇝* c'` terminating with `P` at the
top of `c'.stateStack`, prospective trace `none`, and word `c.word ++ w`. -/
def Validates (S : SRAutomaton g Q) (c : SRConfig g Q) (w : List (Option T))
    (P : Q) (c' : SRConfig g Q) : Prop :=
  SRAExecStar S c c' ∧
  c'.stateStack.head? = some P ∧
  c'.word = c.word ++ w ∧
  c'.prospective = none

/-- Characterization of `Validates`. -/
theorem validates_iff {S : SRAutomaton g Q} {c c' : SRConfig g Q} {w : List (Option T)} {P : Q} :
    Validates S c w P c' ↔
      SRAExecStar S c c' ∧
      c'.stateStack.head? = some P ∧
      c'.word = c.word ++ w ∧
      c'.prospective = none :=
  Iff.rfl

/-- Every validated execution from a configuration with top state `P₀` yields a word belonging
to `guess S P₀ P l` for any length bound `l > w.length`. -/
theorem mem_guess_of_validates {S : SRAutomaton g Q} {c c' : SRConfig g Q}
    {P₀ P : Q} {w : List (Option T)} {l : ℕ}
    (hval : Validates S c w P c')
    (htop₀ : c.stateStack.head? = some P₀)
    (hlen : w.length < l) :
    w ∈ guess S P₀ P l :=
  ⟨hlen, (weakWord_of_sraExecStar hval.1 hval.2.2.2 htop₀ hval.2.1 hval.2.2.1).1⟩

/-- **Soundness of the guessing-and-validation detection strategy (r/r conflict, Steps 1–3,
`main.tex:1322-1365`)**: if a validated prefix reaches a conflict configuration `C`, splits
across two conflicting steps on `[a]` that extend to configurations `C₁, C₂` with word
`w₁ ++ [a]`, and a suffix `w₂$` validates from both `C₁` and `C₂` to `P_F`, then `g` is
ambiguous. -/
theorem isAmbiguous_of_validated_rr (table : ParsingTable g Q)
    {w₁ w₂ : List T} {a : T} {R Q₁ Q₂ : Q}
    {C_R C C' C'' C₁ C₂ C_fin₁ C_fin₂ : SRConfig g Q}
    (hval_R : Validates table.toSRAutomaton (initConfig table.toSRAutomaton)
      (w₁.map some) R C_R)
    (hreach_P : SRAExecStar table.toSRAutomaton C_R C)
    (hconf : StepsInConflict table C C' C'' (some a))
    (hext₁ : Validates table.toSRAutomaton C' [some a] Q₁ C₁)
    (hext₂ : Validates table.toSRAutomaton C'' [some a] Q₂ C₂)
    (hval₁ : Validates table.toSRAutomaton C₁ (w₂.map some ++ [none]) table.automaton.final C_fin₁)
    (hval₂ : Validates table.toSRAutomaton C₂ (w₂.map some ++ [none]) table.automaton.final C_fin₂)
    (hword_C' : C'.word = w₁.map some)
    (hword_C'' : C''.word = w₁.map some) :
    IsAmbiguous g := by
  have hpref : SRAExecStar table.toSRAutomaton (initConfig table.toSRAutomaton) C :=
    hval_R.1.trans hreach_P
  have hbr₁ : SRAExecStar table.toSRAutomaton C' C_fin₁ := hext₁.1.trans hval₁.1
  have hbr₂ : SRAExecStar table.toSRAutomaton C'' C_fin₂ := hext₂.1.trans hval₂.1
  have hw_fin₁ : C_fin₁.word = (w₁ ++ a :: w₂).map some ++ [none] := by
    rw [hval₁.2.2.1, hext₁.2.2.1, hword_C']
    simp [List.append_assoc]
  have hw_fin₂ : C_fin₂.word = (w₁ ++ a :: w₂).map some ++ [none] := by
    rw [hval₂.2.2.1, hext₂.2.2.1, hword_C'']
    simp [List.append_assoc]
  have hc_eq₁ : C_fin₁ = ⟨none, C_fin₁.stateStack, (w₁ ++ a :: w₂).map some ++ [none],
      C_fin₁.prodStack⟩ := by
    ext <;> simp [hval₁.2.2.2, hw_fin₁]
  have hc_eq₂ : C_fin₂ = ⟨none, C_fin₂.stateStack, (w₁ ++ a :: w₂).map some ++ [none],
      C_fin₂.prodStack⟩ := by
    ext <;> simp [hval₂.2.2.2, hw_fin₂]
  exact (theorem_ambiguity table).mpr
    ⟨w₁ ++ a :: w₂, C_fin₁.stateStack, C_fin₂.stateStack, C_fin₁.prodStack, C_fin₂.prodStack,
      C, C', C'', some a, hpref, hconf.step_left, hc_eq₁ ▸ hbr₁, hconf.step_right, hc_eq₂ ▸ hbr₂,
      hconf⟩

/-- **Soundness of the guessing-and-validation detection strategy (s/r conflict,
`main.tex:1390-1419`)**: if a validated prefix reaches an s/r conflict configuration `C` on
terminal `a`, the shift branch lands directly at `C₁` (with word `w₁ ++ [a]`), the reduce branch
extends to `C₂` (with word `w₁ ++ [a]`), and a suffix `w₂$` validates from both `C₁` and `C₂` to
`P_F`, then `g` is ambiguous. -/
theorem isAmbiguous_of_validated_sr (table : ParsingTable g Q)
    {w₁ w₂ : List T} {a : T} {R Q₂ : Q}
    {C_R C C₁ C'' C₂ C_fin₁ C_fin₂ : SRConfig g Q}
    (hval_R : Validates table.toSRAutomaton (initConfig table.toSRAutomaton)
      (w₁.map some) R C_R)
    (hreach_P : SRAExecStar table.toSRAutomaton C_R C)
    (hconf : StepsInConflict table C C₁ C'' (some a))
    (hext₂ : Validates table.toSRAutomaton C'' [some a] Q₂ C₂)
    (hval₁ : Validates table.toSRAutomaton C₁ (w₂.map some ++ [none]) table.automaton.final C_fin₁)
    (hval₂ : Validates table.toSRAutomaton C₂ (w₂.map some ++ [none]) table.automaton.final C_fin₂)
    (hword_C₁ : C₁.word = w₁.map some ++ [some a])
    (hword_C'' : C''.word = w₁.map some) :
    IsAmbiguous g := by
  have hpref : SRAExecStar table.toSRAutomaton (initConfig table.toSRAutomaton) C :=
    hval_R.1.trans hreach_P
  have hbr₂ : SRAExecStar table.toSRAutomaton C'' C_fin₂ := hext₂.1.trans hval₂.1
  have hw_fin₁ : C_fin₁.word = (w₁ ++ a :: w₂).map some ++ [none] := by
    rw [hval₁.2.2.1, hword_C₁]
    simp [List.append_assoc]
  have hw_fin₂ : C_fin₂.word = (w₁ ++ a :: w₂).map some ++ [none] := by
    rw [hval₂.2.2.1, hext₂.2.2.1, hword_C'']
    simp [List.append_assoc]
  have hc_eq₁ : C_fin₁ = ⟨none, C_fin₁.stateStack, (w₁ ++ a :: w₂).map some ++ [none],
      C_fin₁.prodStack⟩ := by
    ext <;> simp [hval₁.2.2.2, hw_fin₁]
  have hc_eq₂ : C_fin₂ = ⟨none, C_fin₂.stateStack, (w₁ ++ a :: w₂).map some ++ [none],
      C_fin₂.prodStack⟩ := by
    ext <;> simp [hval₂.2.2.2, hw_fin₂]
  exact (theorem_ambiguity table).mpr
    ⟨w₁ ++ a :: w₂, C_fin₁.stateStack, C_fin₂.stateStack, C_fin₁.prodStack, C_fin₂.prodStack,
      C, C₁, C'', some a, hpref, hconf.step_left, hc_eq₁ ▸ hval₁.1, hconf.step_right,
      hc_eq₂ ▸ hbr₂, hconf⟩

end GuessingAndValidation

end Papers.arxiv_1902_02439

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

public import Papers.arxiv_1902_02439.ParsingTable

/-!
# SR-Automata, Execution Semantics, and Equivalence with Shift-Reduce Parsing

This module formalizes Section 3 of Paola Quaglia, *Walking on SR-automata to detect grammar
ambiguity* (`arXiv:1902.02439`):

* Definition 3.1 (`\SRauta: layout`, `main.tex:862-893`): `SRLabel`, `SRAutomaton`, and
  `ParsingTable.toSRAutomaton`.
* Definition 3.2 (`\SRauta: execution & language`, `main.tex:946-988`): `SRConfig`,
  `SRAExecStep`, `SRAExecStar`, and `SRAutomaton.language`.
* Theorem 3.3 (`th:tableAndSR`, `main.tex:1021-1043`): exact bidirectional correspondence between
  shift-reduce parsing on `(𝒜, ℒ𝒜)` and execution of the SR-automaton `𝒮`.
* Corollary 3.4 (`cor:tableAndSR`, `main.tex:1091-1096`): `ℒ(𝒮) = ℒ(𝒢)`.

## Main definitions

* `Papers.arxiv_1902_02439.SRLabel`: labels `(T ∪ {$}) ∪ ([T ∪ {$}] × 𝒬 × 𝒫)` of an
  SR-automaton.
* `Papers.arxiv_1902_02439.SRAutomaton`, `ParsingTable.toSRAutomaton`: the SR-automaton
  associated with an LR parsing table `(𝒜, ℒ𝒜)`.
* `Papers.arxiv_1902_02439.SRConfig`, `SRAExecStep`, `SRAExecStar`, `SRAutomaton.language`:
  execution relation `⇝` (rules `(S)` and `(R)`) and accepted language `ℒ(𝒮)`.

## Main results

* `Papers.arxiv_1902_02439.theorem_tableAndSR_forward`,
  `Papers.arxiv_1902_02439.theorem_tableAndSR_backward`,
  `Papers.arxiv_1902_02439.theorem_tableAndSR`: Theorem 3.3 (`th:tableAndSR`).
* `Papers.arxiv_1902_02439.corollary_tableAndSR`: Corollary 3.4 (`cor:tableAndSR`).
-/

public section

namespace Papers.arxiv_1902_02439

variable {T : Type*} {g : ContextFreeGrammar T} {Q : Type*}

/-- Edge labels of an SR-automaton (`arXiv:1902.02439`, Definition 3.1): either a concrete
symbol `x ∈ T ∪ {$}` or a prospective-reduction triple `[x] : R : (A → β)`. -/
inductive SRLabel (g : ContextFreeGrammar T) (Q : Type*) : Type _
  /-- Concrete shift symbol `x ∈ T ∪ {$}`. -/
  | concrete (x : Option T)
  /-- Prospective reduction label `[x] : R : r` in `[T ∪ {$}] × 𝒬 × 𝒫`. -/
  | prospective (x : Option T) (openingState : Q) (rule : ContextFreeRule T g.NT)

/-- An SR-automaton `(𝒬, (T ∪ {$}) ∪ ([T ∪ {$}] × 𝒬 × 𝒫), τ_sr, P_I, P_F)`
(`arXiv:1902.02439`, Definition 3.1). -/
structure SRAutomaton (g : ContextFreeGrammar T) (Q : Type*) where
  /-- Partial deterministic transition function `τ_sr`. -/
  tauSR : Q → SRLabel g Q → Option Q
  /-- Initial state `P_I`. -/
  init : Q
  /-- Final state `P_F`. -/
  final : Q

/-- Construct the SR-automaton for an LR parsing table `(𝒜, ℒ𝒜)` (`arXiv:1902.02439`,
Definition 3.1, `main.tex:862-893`). -/
noncomputable def ParsingTable.toSRAutomaton (table : ParsingTable g Q) : SRAutomaton g Q where
  tauSR P
    | .concrete x => table.automaton.step P (.terminal x)
    | .prospective x R r => by
        classical
        exact if x ∈ table.lookahead r P ∧ R ∈ table.automaton.opening r P then
          table.automaton.step R (.nonterminal r.input)
        else none
  init := table.automaton.init
  final := table.automaton.final

@[simp]
theorem ParsingTable.toSRAutomaton_init (table : ParsingTable g Q) :
    table.toSRAutomaton.init = table.automaton.init := by
  rfl

@[simp]
theorem ParsingTable.toSRAutomaton_final (table : ParsingTable g Q) :
    table.toSRAutomaton.final = table.automaton.final := by
  rfl

@[simp]
theorem ParsingTable.toSRAutomaton_tauSR_concrete (table : ParsingTable g Q)
    (P : Q) (x : Option T) :
    table.toSRAutomaton.tauSR P (.concrete x) = table.automaton.step P (.terminal x) := by
  rfl

/-- Characterization of prospective transitions of `table.toSRAutomaton`
(`arXiv:1902.02439`, Definition 3.1). -/
theorem ParsingTable.toSRAutomaton_tauSR_prospective_eq_some_iff (table : ParsingTable g Q)
    {P R Q' : Q} {x : Option T} {r : ContextFreeRule T g.NT} :
    table.toSRAutomaton.tauSR P (.prospective x R r) = some Q' ↔
      x ∈ table.lookahead r P ∧
      R ∈ table.automaton.opening r P ∧
      table.automaton.step R (.nonterminal r.input) = some Q' := by
  classical
  change (if x ∈ table.lookahead r P ∧ R ∈ table.automaton.opening r P then
    table.automaton.step R (.nonterminal r.input) else none) = some Q' ↔ _
  split_ifs with h
  · simp [h]
  · constructor
    · intro hne
      cases hne
    · rintro ⟨hla, hopen, _⟩
      exact absurd ⟨hla, hopen⟩ h

/-- Configuration `⟨h, s, z, t⟩` of an SR-automaton (`arXiv:1902.02439`, Section 3).
Stacks store their top element at the head of the list. -/
@[ext]
structure SRConfig (g : ContextFreeGrammar T) (Q : Type*) where
  /-- Prospective symbol trace `h ∈ {ε} ∪ [T ∪ {$}]` (`none` is `ε`, `some x` is `[x]`). -/
  prospective : Option (Option T)
  /-- State stack `s` (top of stack is `stateStack.head?`). -/
  stateStack : List Q
  /-- Constructed word `z ∈ (T ∪ {$})*`. -/
  word : List (Option T)
  /-- Production stack `t` (top of stack is `prodStack.head?`). -/
  prodStack : List (ContextFreeRule T g.NT)

/-- Initial SR-automaton configuration `⟨ε, [P_I], ε, []⟩`. -/
def initConfig (S : SRAutomaton g Q) : SRConfig g Q :=
  ⟨none, [S.init], [], []⟩

@[simp]
theorem initConfig_prospective (S : SRAutomaton g Q) : (initConfig S).prospective = none := by
  rfl

@[simp]
theorem initConfig_stateStack (S : SRAutomaton g Q) : (initConfig S).stateStack = [S.init] := by
  rfl

@[simp]
theorem initConfig_word (S : SRAutomaton g Q) : (initConfig S).word = [] := by
  rfl

@[simp]
theorem initConfig_prodStack (S : SRAutomaton g Q) : (initConfig S).prodStack = [] := by
  rfl

theorem initConfig_head?_stateStack (S : SRAutomaton g Q) :
    (initConfig S).stateStack.head? = some S.init := by
  rfl

/-- One-step execution relation `⇝` of an SR-automaton (`arXiv:1902.02439`, Definition 3.2,
`main.tex:959-987`). -/
inductive SRAExecStep (S : SRAutomaton g Q) : SRConfig g Q → SRConfig g Q → Prop
  /-- Rule `(S)` simulating a shift move on `x ∈ T ∪ {$}`. -/
  | shift {h : Option (Option T)} {s : List Q} {P Q' : Q} {x : Option T}
      {w : List (Option T)} {t : List (ContextFreeRule T g.NT)}
      (htop : s.head? = some P)
      (htrans : S.tauSR P (.concrete x) = some Q')
      (hprosp : h = none ∨ h = some x) :
      SRAExecStep S ⟨h, s, w, t⟩ ⟨none, Q' :: s, w ++ [x], t⟩
  /-- Rule `(R)` simulating a reduce move by `r` with prospective lookahead `[x]`. -/
  | reduce {h : Option (Option T)} {s s' : List Q} {P R Q' : Q} {x : Option T}
      {r : ContextFreeRule T g.NT} {w : List (Option T)} {t : List (ContextFreeRule T g.NT)}
      (htop : s.head? = some P)
      (htrans : S.tauSR P (.prospective x R r) = some Q')
      (hpop : s' = s.drop r.output.length)
      (htop' : s'.head? = some R)
      (hprosp : h = none ∨ h = some x) :
      SRAExecStep S ⟨h, s, w, t⟩ ⟨some x, Q' :: s', w, r :: t⟩

/-- Multi-step execution relation `⇝*` of an SR-automaton. -/
abbrev SRAExecStar (S : SRAutomaton g Q) : SRConfig g Q → SRConfig g Q → Prop :=
  Relation.ReflTransGen (SRAExecStep S)

/-- Language `ℒ(𝒮)` accepted by an SR-automaton (`arXiv:1902.02439`, Definition 3.2,
`main.tex:951-957`). -/
def SRAutomaton.language (S : SRAutomaton g Q) : Language T :=
  { w | ∃ s t, SRAExecStar S (initConfig S) ⟨none, s, w.map some ++ [none], t⟩ }

/-- Characterization of membership in `S.language`. -/
theorem SRAutomaton.mem_language_iff (S : SRAutomaton g Q) (w : List T) :
    w ∈ S.language ↔ ∃ s t, SRAExecStar S (initConfig S) ⟨none, s, w.map some ++ [none], t⟩ :=
  Iff.rfl

/-- Production stacks only grow by pushing during SR-automaton execution. -/
theorem SRAExecStar.exists_prefix_prodStack {S : SRAutomaton g Q}
    {c₁ c₂ : SRConfig g Q} (h : SRAExecStar S c₁ c₂) :
    ∃ p, c₂.prodStack = p ++ c₁.prodStack := by
  induction h with
  | refl => exact ⟨[], rfl⟩
  | tail _ hstep ih =>
    obtain ⟨p, hp⟩ := ih
    cases hstep with
    | shift _ _ _ => exact ⟨p, hp⟩
    | @reduce _ _ _ _ _ _ _ r _ _ _ _ _ _ _ =>
      exact ⟨r :: p, by simp only [List.cons_append]; exact congrArg (r :: ·) hp⟩

/-- Word components only grow by appending during SR-automaton execution. -/
theorem SRAExecStar.exists_append_word {S : SRAutomaton g Q}
    {c₁ c₂ : SRConfig g Q} (h : SRAExecStar S c₁ c₂) :
    ∃ rem, c₂.word = c₁.word ++ rem := by
  induction h with
  | refl => exact ⟨[], by simp⟩
  | tail _ hstep ih =>
    obtain ⟨rem, hrem⟩ := ih
    cases hstep with
    | @shift _ _ _ _ x _ _ _ _ _ =>
      exact ⟨rem ++ [x], by rw [← List.append_assoc]; exact congrArg (· ++ [x]) hrem⟩
    | reduce _ _ _ _ _ => exact ⟨rem, hrem⟩

/-- Compatibility between an SR-automaton prospective trace `h` and the remaining unread input
`inp` of the shift-reduce parser. -/
def ProspectiveCompat (h : Option (Option T)) (inp : List (Option T)) : Prop :=
  ∀ x, h = some x → ∃ inp', inp = x :: inp'

/-- Characterization of `ProspectiveCompat`. -/
theorem prospectiveCompat_iff (h : Option (Option T)) (inp : List (Option T)) :
    ProspectiveCompat h inp ↔ ∀ x, h = some x → ∃ inp', inp = x :: inp' :=
  Iff.rfl

/-- Generalized backward simulation: any SR-automaton execution `c₁ ⇝* c₂` whose final prospective
trace is compatible with `rem₂` lifts to a shift-reduce execution consuming the word delta `rem₁`
before `rem₂`, with `c₁.prospective` compatible with `rem₁ ++ rem₂`. -/
theorem sraExecStar_to_srParseSteps {table : ParsingTable g Q}
    {c₁ c₂ : SRConfig g Q} {rem₂ : List (Option T)}
    (h : SRAExecStar table.toSRAutomaton c₁ c₂)
    (hcompat₂ : ProspectiveCompat c₂.prospective rem₂) :
    ∃ rem₁, c₂.word = c₁.word ++ rem₁ ∧
      ProspectiveCompat c₁.prospective (rem₁ ++ rem₂) ∧
      SRParseSteps table ⟨c₁.stateStack, rem₁ ++ rem₂, c₁.prodStack⟩
        ⟨c₂.stateStack, rem₂, c₂.prodStack⟩ := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    exact ⟨[], by simp, by simpa using hcompat₂, .refl⟩
  | head hstep _ ih =>
    obtain ⟨rem_mid, hword_mid, hcompat_mid, hsteps_mid⟩ := ih
    cases hstep with
    | @shift h₀ s P Q' x w t htop htrans hprosp =>
      simp only at hword_mid hcompat_mid hsteps_mid ⊢
      refine ⟨x :: rem_mid, by simpa [List.append_assoc] using hword_mid, ?_, ?_⟩
      · intro y hy
        rcases hprosp with hnone | hsome
        · rw [hnone] at hy
          cases hy
        · rw [hsome, Option.some.injEq] at hy
          subst hy
          exact ⟨rem_mid ++ rem₂, rfl⟩
      · cases s with
        | nil => simp at htop
        | cons P' rest =>
          simp only [List.head?_cons, Option.some.injEq] at htop
          subst htop
          rw [ParsingTable.toSRAutomaton_tauSR_concrete] at htrans
          exact Relation.ReflTransGen.head (SRParseStep.shift htrans) hsteps_mid
    | @reduce h₀ s s' P R Q' x r w t htop htrans hpop htop' hprosp =>
      simp only at hword_mid hcompat_mid hsteps_mid ⊢
      obtain ⟨rem', hrem'⟩ := hcompat_mid x rfl
      obtain ⟨hla, _, hgoto⟩ :=
        table.toSRAutomaton_tauSR_prospective_eq_some_iff.mp htrans
      refine ⟨rem_mid, hword_mid, ?_, ?_⟩
      · intro y hy
        rcases hprosp with hnone | hsome
        · rw [hnone] at hy
          cases hy
        · rw [hsome, Option.some.injEq] at hy
          subst hy
          exact ⟨rem', hrem'⟩
      · rw [hrem'] at hsteps_mid ⊢
        exact Relation.ReflTransGen.head
          (SRParseStep.reduce htop hla hpop htop' hgoto) hsteps_mid

/-- Forward simulation invariant linking shift-reduce steps from `([P_I], w$, [])` to
SR-automaton steps from `⟨ε, [P_I], ε, []⟩`. -/
private theorem srParseSteps_to_sraExecStar_aux {table : ParsingTable g Q} {w : List T}
    {c : SRParseConfig g Q}
    (h : SRParseSteps table ⟨[table.automaton.init], w.map some ++ [none], []⟩ c) :
    ∃ (h_prosp : Option (Option T)) (consumed : List (Option T)),
      consumed ++ c.unread = w.map some ++ [none] ∧
      ProspectiveCompat h_prosp c.unread ∧
      SRAExecStar table.toSRAutomaton (initConfig table.toSRAutomaton)
        ⟨h_prosp, c.stateStack, consumed, c.prodStack⟩ ∧
      (∀ (u : List T), c.unread = u.map some ++ [none] →
        ∃ γ, StackMatches table.automaton c.stateStack (liftWord γ)) := by
  induction h with
  | refl =>
    refine ⟨none, [], rfl, (fun _ hc ↦ by cases hc), .refl, ?_⟩
    intro _ _
    exact ⟨[], .base⟩
  | tail hprev hstep ih =>
    obtain ⟨h_prosp, consumed, hsplit, hcompat, hexec, hmatch⟩ := ih
    cases hstep with
    | @shift P Q' rest x inp t htrans =>
      have hprosp_ok : h_prosp = none ∨ h_prosp = some x := by
        cases h_prosp with
        | none => exact Or.inl rfl
        | some y =>
          obtain ⟨_, hy⟩ := hcompat y rfl
          exact Or.inr (congrArg some (List.cons.inj hy).1.symm)
      have hsr_step : SRAExecStep table.toSRAutomaton
          ⟨h_prosp, P :: rest, consumed, t⟩
          ⟨none, Q' :: P :: rest, consumed ++ [x], t⟩ :=
        SRAExecStep.shift rfl htrans hprosp_ok
      refine ⟨none, consumed ++ [x], by simpa [List.append_assoc] using hsplit,
        (fun _ hc ↦ by cases hc), hexec.tail hsr_step, ?_⟩
      intro u hu
      dsimp only at hu
      exact srParseSteps_stackMatches_of_unread
        (hu ▸ hprev.tail (SRParseStep.shift htrans))
    | @reduce s s' P R Q' x inp r t htop hla hpop htop' hgoto =>
      have hprosp_ok : h_prosp = none ∨ h_prosp = some x := by
        cases h_prosp with
        | none => exact Or.inl rfl
        | some y =>
          obtain ⟨_, hy⟩ := hcompat y rfl
          exact Or.inr (congrArg some (List.cons.inj hy).1.symm)
      have hunread_form : ∃ u : List T, x :: inp = u.map some ++ [none] := by
        have hdrop : x :: inp = (w.map some ++ [none]).drop consumed.length := by
          rw [← hsplit, List.drop_left]
        have hcle : consumed.length ≤ w.length := by
          have hl := congrArg List.length hsplit
          simp only [List.length_append, List.length_cons, List.length_map,
            List.length_nil] at hl
          omega
        refine ⟨w.drop consumed.length, ?_⟩
        rw [hdrop, List.drop_append_of_le_length (by simpa using hcle), List.map_drop]
      obtain ⟨u, hu⟩ := hunread_form
      obtain ⟨γ, hstack⟩ := hmatch u hu
      obtain ⟨_, _, _, _, hopen⟩ := reduce_stack_split hstack htop hla hpop htop'
      have htau : table.toSRAutomaton.tauSR P (.prospective x R r) = some Q' :=
        table.toSRAutomaton_tauSR_prospective_eq_some_iff.mpr ⟨hla, hopen, hgoto⟩
      have hsr_step : SRAExecStep table.toSRAutomaton
          ⟨h_prosp, s, consumed, t⟩
          ⟨some x, Q' :: s', consumed, r :: t⟩ :=
        SRAExecStep.reduce htop htau hpop htop' hprosp_ok
      refine ⟨some x, consumed, hsplit, ?_, hexec.tail hsr_step, ?_⟩
      · intro y hy
        obtain rfl := Option.some.inj hy
        exact ⟨inp, rfl⟩
      · intro u' hu'
        dsimp only at hu'
        exact srParseSteps_stackMatches_of_unread
          (hu' ▸ hprev.tail (SRParseStep.reduce htop hla hpop htop' hgoto))

/-- **Theorem 3.3, part 1 (`th:tableAndSR`, `main.tex:1028-1034`)**:
If shift-reduce parsing of `w` on `(𝒜, ℒ𝒜)` succeeds and returns `t = tree(w)`, then for some
state stack `s`, `⟨ε, [P_I], ε, []⟩ ⇝* ⟨ε, s, w$, t⟩` in the SR-automaton `𝒮`. -/
theorem theorem_tableAndSR_forward (table : ParsingTable g Q) (w : List T)
    (t : List (ContextFreeRule T g.NT))
    (h : SRParseAccepts table w t) :
    ∃ s, SRAExecStar table.toSRAutomaton (initConfig table.toSRAutomaton)
      ⟨none, s, w.map some ++ [none], t⟩ := by
  rcases (srParseAccepts_iff table w t).mp h with ⟨s, hsteps⟩
  obtain ⟨h_prosp, consumed, hsplit, hcompat, hexec, _⟩ :=
    srParseSteps_to_sraExecStar_aux hsteps
  simp only [List.append_nil] at hsplit
  subst hsplit
  have hnone : h_prosp = none := by
    cases h_prosp with
    | none => rfl
    | some y =>
      obtain ⟨_, hy⟩ := hcompat y rfl
      cases hy
  subst hnone
  exact ⟨s, hexec⟩

/-- **Theorem 3.3, part 2 (`th:tableAndSR`, `main.tex:1035-1041`)**:
If `⟨ε, [P_I], ε, []⟩ ⇝* ⟨ε, s, w$, t⟩` in the SR-automaton `𝒮`, then for some local conflict
resolution, shift-reduce parsing of `w` on `(𝒜, ℒ𝒜)` succeeds and returns `tree(w) = t`. -/
theorem theorem_tableAndSR_backward (table : ParsingTable g Q) (w : List T)
    (s : List Q) (t : List (ContextFreeRule T g.NT))
    (h : SRAExecStar table.toSRAutomaton (initConfig table.toSRAutomaton)
      ⟨none, s, w.map some ++ [none], t⟩) :
    SRParseAccepts table w t := by
  obtain ⟨rem, hword, _, hsteps⟩ :=
    sraExecStar_to_srParseSteps (rem₂ := []) h (fun _ hc ↦ by cases hc)
  simp only [initConfig_word, List.nil_append] at hword
  simp only [initConfig_stateStack, initConfig_prodStack, List.append_nil,
    ParsingTable.toSRAutomaton_init] at hsteps
  rw [← hword] at hsteps
  exact (srParseAccepts_iff table w t).mpr ⟨s, hsteps⟩

/-- **Theorem 3.3 (`th:tableAndSR`, `main.tex:1021-1043`)**:
Combined bidirectional correspondence between shift-reduce parsing on `(𝒜, ℒ𝒜)` and
execution of its SR-automaton `𝒮`. -/
theorem theorem_tableAndSR (table : ParsingTable g Q) (w : List T)
    (t : List (ContextFreeRule T g.NT)) :
    SRParseAccepts table w t ↔
      ∃ s, SRAExecStar table.toSRAutomaton (initConfig table.toSRAutomaton)
        ⟨none, s, w.map some ++ [none], t⟩ :=
  ⟨theorem_tableAndSR_forward table w t,
    fun ⟨s, hs⟩ ↦ theorem_tableAndSR_backward table w s t hs⟩

/-- **Corollary 3.4 (`cor:tableAndSR`, `main.tex:1091-1096`)**:
The language accepted by the SR-automaton `𝒮` of a parsing table `(𝒜, ℒ𝒜)` of `𝒢` equals
the context-free language `ℒ(𝒢)`. -/
theorem corollary_tableAndSR (table : ParsingTable g Q) :
    table.toSRAutomaton.language = g.language := by
  ext w
  rw [SRAutomaton.mem_language_iff, mem_language_iff_exists_rightmostDeriv]
  constructor
  · rintro ⟨s, t, h⟩
    exact ⟨t, srParseAccepts_sound (theorem_tableAndSR_backward table w s t h)⟩
  · rintro ⟨t, ht⟩
    obtain ⟨s, hs⟩ := theorem_tableAndSR_forward table w t (srParseAccepts_complete ht)
    exact ⟨s, t, hs⟩

/-- Accepting SR-automaton executions always end with the final state `P_F` on top of the
state stack. -/
theorem sraExecStar_accept_top_eq_final (table : ParsingTable g Q) {w : List T}
    {s : List Q} {t : List (ContextFreeRule T g.NT)}
    (h : SRAExecStar table.toSRAutomaton (initConfig table.toSRAutomaton)
      ⟨none, s, w.map some ++ [none], t⟩) :
    s.head? = some table.automaton.final := by
  obtain ⟨rem, hword, _, hsteps⟩ :=
    sraExecStar_to_srParseSteps (rem₂ := []) h (fun _ hc ↦ by cases hc)
  simp only [initConfig_word, List.nil_append] at hword
  simp only [initConfig_stateStack, initConfig_prodStack, List.append_nil,
    ParsingTable.toSRAutomaton_init] at hsteps
  rw [← hword] at hsteps
  exact (srParseAccepts_sound_and_final hsteps).1

/-- Any SR-automaton execution ending at `⟨none, s_fin, w$, t_fin⟩` has `t_fin` equal to a
rightmost derivation of `w` in `g`. -/
theorem sraExecStar_accept_rightmostDeriv (table : ParsingTable g Q) {w : List T}
    {s : List Q} {t : List (ContextFreeRule T g.NT)}
    (h : SRAExecStar table.toSRAutomaton (initConfig table.toSRAutomaton)
      ⟨none, s, w.map some ++ [none], t⟩) :
    RightmostDeriv g [.nonterminal g.initial] (w.map Symbol.terminal) t :=
  srParseAccepts_sound (theorem_tableAndSR_backward table w s t h)

end Papers.arxiv_1902_02439

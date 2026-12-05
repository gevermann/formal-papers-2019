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

public import Papers.arxiv_1902_02439.Grammar

/-!
# LR Characteristic Automata, Parsing Tables, and Shift-Reduce Parsing

This module formalizes LR characteristic automata, lookahead functions, LR parsing tables
`(𝒜, ℒ𝒜)`, s/r and r/r conflicts, and the nondeterministic shift-reduce parsing algorithm of
Paola Quaglia, *Walking on SR-automata to detect grammar ambiguity* (`arXiv:1902.02439`,
Section 2).

## Main definitions

* `Papers.arxiv_1902_02439.LR0Item`, `LR0Closure`, `lr0Advance`: LR(0)-items of the augmented
  grammar `𝒢'`, item-set closure, and dot advancement.
* `Papers.arxiv_1902_02439.CharacteristicAutomaton`: characteristic automaton
  `𝒜 = (𝒬, V ∪ {$}, τ_c, P_I, P_F)` covering LR(0), SLR(1), LALR(1), and LR(1) uniformly.
* `Papers.arxiv_1902_02439.ParsingTable`: LR parsing table `(𝒜, ℒ𝒜)` with lookahead function
  `ℒ𝒜`.
* `Papers.arxiv_1902_02439.HasSRConflict`, `HasRRConflict`, `HasConflict`, `IsDeterministic`:
  shift/reduce conflicts, reduce/reduce conflicts, and deterministic parsing tables.
* `Papers.arxiv_1902_02439.SRParseConfig`, `SRParseStep`, `SRParseSteps`, `SRParseAccepts`:
  nondeterministic shift-reduce parsing over `(𝒜, ℒ𝒜)`.
* `Papers.arxiv_1902_02439.lr0ParsingTable`, `slr1ParsingTable`: canonical LR(0) and SLR(1)
  parsing tables constructed for every context-free grammar `g`.

## Main results

* `Papers.arxiv_1902_02439.CharacteristicAutomaton.mem_items_of_evalPath`: item-suffix invariant
  for every reachable state of a characteristic automaton.
* `Papers.arxiv_1902_02439.srParseAccepts_iff_rightmostDeriv`: soundness and completeness of
  nondeterministic shift-reduce parsing on any valid LR parsing table.
* `Papers.arxiv_1902_02439.srParseSteps_shift_reduce_ne`: any shift/reduce divergence from a
  reachable configuration produces distinct production stacks.
-/

public section

namespace Papers.arxiv_1902_02439

section LR0Items

variable {T : Type*}

/-- An LR(0)-item of the augmented grammar `𝒢'` of `g`. -/
inductive LR0Item (g : ContextFreeGrammar T) : Type _
  /-- Initial augmented item `S' → · S $`. -/
  | augStart
  /-- Mid augmented item `S' → S · $`. -/
  | augMid
  /-- Final augmented item `S' → S $ ·`. -/
  | augEnd
  /-- Grammar item `r.input → before · after` where `before ++ after = r.output`. -/
  | rule (r : ContextFreeRule T g.NT) (before after : List (Symbol T g.NT))
      (hr : r ∈ g.rules) (heq : before ++ after = r.output)

/-- Closure of a set of LR(0)-items under expanding nonterminals immediately following the dot. -/
inductive LR0Closure (g : ContextFreeGrammar T) (K : Set (LR0Item g)) : LR0Item g → Prop
  /-- Kernel items belong to the closure. -/
  | base {it : LR0Item g} (h : it ∈ K) : LR0Closure g K it
  /-- From `S' → · S $`, add `S → · β` for every `S`-production. -/
  | aug {r : ContextFreeRule T g.NT} (hr : r ∈ g.rules) (hinit : r.input = g.initial)
      (h : LR0Closure g K .augStart) :
      LR0Closure g K (.rule r [] r.output hr (List.nil_append _))
  /-- From `A → α · B γ`, add `B → · β` for every `B`-production. -/
  | step {r : ContextFreeRule T g.NT} {before : List (Symbol T g.NT)} {B : g.NT}
      {after : List (Symbol T g.NT)} {hr : r ∈ g.rules}
      {heq : before ++ Symbol.nonterminal B :: after = r.output}
      {r' : ContextFreeRule T g.NT} (hr' : r' ∈ g.rules) (hin : r'.input = B)
      (h : LR0Closure g K (.rule r before (.nonterminal B :: after) hr heq)) :
      LR0Closure g K (.rule r' [] r'.output hr' (List.nil_append _))

/-- Kernel items obtained by advancing the dot across symbol `X ∈ V ∪ {$}` from item set `I`. -/
def lr0Advance (g : ContextFreeGrammar T) (I : Set (LR0Item g)) (X : AugSym g) : Set (LR0Item g) :=
  { it |
    (X = .nonterminal g.initial ∧ it = .augMid ∧ LR0Item.augStart ∈ I) ∨
    (X = .terminal none ∧ it = .augEnd ∧ LR0Item.augMid ∈ I) ∨
    ∃ (r : ContextFreeRule T g.NT) (before : List (Symbol T g.NT)) (x : Symbol T g.NT)
      (after : List (Symbol T g.NT)) (hr : r ∈ g.rules)
      (heq : before ++ x :: after = r.output),
      X = liftSym x ∧
      it = .rule r (before ++ [x]) after hr (by simpa [List.append_assoc] using heq) ∧
      .rule r before (x :: after) hr heq ∈ I }

/-- Characterization of membership in `lr0Advance`. -/
theorem mem_lr0Advance_iff {g : ContextFreeGrammar T} {I : Set (LR0Item g)}
    {X : AugSym g} {it : LR0Item g} :
    it ∈ lr0Advance g I X ↔
      (X = .nonterminal g.initial ∧ it = .augMid ∧ LR0Item.augStart ∈ I) ∨
      (X = .terminal none ∧ it = .augEnd ∧ LR0Item.augMid ∈ I) ∨
      ∃ (r : ContextFreeRule T g.NT) (before : List (Symbol T g.NT)) (x : Symbol T g.NT)
        (after : List (Symbol T g.NT)) (hr : r ∈ g.rules)
        (heq : before ++ x :: after = r.output),
        X = liftSym x ∧
        it = .rule r (before ++ [x]) after hr (by simpa [List.append_assoc] using heq) ∧
        .rule r before (x :: after) hr heq ∈ I :=
  Iff.rfl

variable {g : ContextFreeGrammar T}

/-- Every item in `LR0Closure g K` is either in `K` or has dot at position `0`. -/
theorem LR0Closure.mem_or_dot_zero {K : Set (LR0Item g)} {it : LR0Item g}
    (h : LR0Closure g K it) :
    it ∈ K ∨ ∃ (r : ContextFreeRule T g.NT) (hr : r ∈ g.rules),
      it = .rule r [] r.output hr (List.nil_append _) := by
  cases h with
  | base hk => exact Or.inl hk
  | aug hr _ _ => exact Or.inr ⟨_, hr, rfl⟩
  | step hr' _ _ => exact Or.inr ⟨_, hr', rfl⟩

/-- `augStart` lies in `LR0Closure g K` iff it lies in `K`. -/
theorem LR0Closure.augStart_mem_iff {K : Set (LR0Item g)} :
    LR0Closure g K .augStart ↔ LR0Item.augStart ∈ K := by
  constructor
  · intro h; rcases h.mem_or_dot_zero with hk | ⟨_, _, hne⟩
    · exact hk
    · cases hne
  · exact .base

/-- `augMid` lies in `LR0Closure g K` iff it lies in `K`. -/
theorem LR0Closure.augMid_mem_iff {K : Set (LR0Item g)} :
    LR0Closure g K .augMid ↔ LR0Item.augMid ∈ K := by
  constructor
  · intro h; rcases h.mem_or_dot_zero with hk | ⟨_, _, hne⟩
    · exact hk
    · cases hne
  · exact .base

/-- `augEnd` lies in `LR0Closure g K` iff it lies in `K`. -/
theorem LR0Closure.augEnd_mem_iff {K : Set (LR0Item g)} :
    LR0Closure g K .augEnd ↔ LR0Item.augEnd ∈ K := by
  constructor
  · intro h; rcases h.mem_or_dot_zero with hk | ⟨_, _, hne⟩
    · exact hk
    · cases hne
  · exact .base

/-- The closure of `{S' → S $ ·}` is `{S' → S $ ·}`. -/
theorem LR0Closure.eq_singleton_augEnd :
    { it | LR0Closure g {LR0Item.augEnd} it } = {LR0Item.augEnd} := by
  ext it
  constructor
  · intro h
    induction h with
    | base hk => exact hk
    | aug _ _ _ ih =>
      have h' : LR0Item.augStart = LR0Item.augEnd := Set.mem_singleton_iff.mp ih
      cases h'
    | step _ _ _ ih =>
      have h' : LR0Item.rule _ _ _ _ _ = LR0Item.augEnd := Set.mem_singleton_iff.mp ih
      cases h'
  · exact .base

/-- `augStart` is never produced by `lr0Advance`. -/
theorem augStart_not_mem_lr0Advance {I : Set (LR0Item g)} {X : AugSym g} :
    LR0Item.augStart ∉ lr0Advance g I X := by
  rintro (⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, _, _, _, _, _, h, _⟩) <;> cases h

/-- Advancing across `$` produces only `augEnd`, and only when `augMid ∈ I`. -/
theorem mem_lr0Advance_eof_iff {I : Set (LR0Item g)} {it : LR0Item g} :
    it ∈ lr0Advance g I (.terminal none) ↔ it = .augEnd ∧ LR0Item.augMid ∈ I := by
  constructor
  · rintro (⟨hX, _, _⟩ | ⟨_, rfl, hmid⟩ | ⟨_, _, x, _, _, _, hX, _, _⟩)
    · cases hX
    · exact ⟨rfl, hmid⟩
    · exact absurd hX.symm (liftSym_ne_eof x)
  · rintro ⟨rfl, hmid⟩; exact Or.inr (Or.inl ⟨rfl, rfl, hmid⟩)

/-- Advancing from `{augEnd}` yields the empty set for every symbol `X`. -/
theorem lr0Advance_singleton_augEnd (X : AugSym g) :
    lr0Advance g {LR0Item.augEnd} X = ∅ := by
  ext it
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro (⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, _, _, _, _, h⟩) <;> cases h

/-- Advancing from the empty set of items yields `∅`. -/
theorem lr0Advance_empty (X : AugSym g) : lr0Advance g ∅ X = ∅ := by
  ext it
  simp only [mem_lr0Advance_iff, Set.mem_empty_iff_false, iff_false]
  rintro (⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, _, _, _, _, h⟩) <;> exact h

/-- `lr0Advance` distributes over `insert`. -/
theorem lr0Advance_insert (it₀ : LR0Item g) (I : Set (LR0Item g)) (X : AugSym g) :
    lr0Advance g (insert it₀ I) X = lr0Advance g {it₀} X ∪ lr0Advance g I X := by
  ext it
  simp only [Set.mem_union, mem_lr0Advance_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  grind

/-- Advancing from `{augStart}` across `X`. -/
theorem lr0Advance_singleton_augStart (X : AugSym g) [Decidable (X = .nonterminal g.initial)] :
    lr0Advance g {LR0Item.augStart} X =
      if X = .nonterminal g.initial then {LR0Item.augMid} else ∅ := by
  ext it
  split_ifs with hX
  · subst hX
    simp only [mem_lr0Advance_iff, Set.mem_singleton_iff, true_and, and_true]
    refine ⟨?_, Or.inl⟩
    rintro (h | ⟨h, _⟩ | ⟨_, _, _, _, _, _, _, _, h⟩) <;> first | exact h | cases h
  · simp only [mem_lr0Advance_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    rintro (⟨h, _, _⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, _, _, _, _, h⟩)
    · exact hX h
    · cases h
    · cases h

/-- Advancing from `{augMid}` across `X`. -/
theorem lr0Advance_singleton_augMid (X : AugSym g) [Decidable (X = .terminal none)] :
    lr0Advance g {LR0Item.augMid} X =
      if X = .terminal none then {LR0Item.augEnd} else ∅ := by
  ext it
  split_ifs with hX
  · subst hX
    simp only [mem_lr0Advance_iff, Set.mem_singleton_iff, true_and, and_true]
    refine ⟨?_, fun h ↦ Or.inr (Or.inl h)⟩
    rintro (⟨h, _⟩ | h | ⟨_, _, _, _, _, _, _, _, h⟩) <;> first | exact h | cases h
  · simp only [mem_lr0Advance_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    rintro (⟨_, _, h⟩ | ⟨h, _, _⟩ | ⟨_, _, _, _, _, _, _, _, h⟩)
    · cases h
    · exact hX h
    · cases h

/-- Advancing from a completed rule item `{A → β ·}` yields `∅`. -/
theorem lr0Advance_singleton_rule_nil {r : ContextFreeRule T g.NT}
    {before : List (Symbol T g.NT)} {hr : r ∈ g.rules} {heq : before ++ [] = r.output}
    (X : AugSym g) :
    lr0Advance g {LR0Item.rule r before [] hr heq} X = ∅ := by
  ext it
  simp only [mem_lr0Advance_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
  rintro (⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, _, _, _, _, h⟩) <;> cases h

/-- Advancing from a non-completed rule item `{A → before · y after}` across `X`. -/
theorem lr0Advance_singleton_rule_cons {r : ContextFreeRule T g.NT}
    {before : List (Symbol T g.NT)} {y : Symbol T g.NT} {after : List (Symbol T g.NT)}
    {hr : r ∈ g.rules} {heq : before ++ y :: after = r.output} (X : AugSym g)
    [Decidable (X = liftSym y)] :
    lr0Advance g {LR0Item.rule r before (y :: after) hr heq} X =
      if X = liftSym y then
        {LR0Item.rule r (before ++ [y]) after hr (by simpa [List.append_assoc] using heq)}
      else ∅ := by
  ext it
  split_ifs with hX
  · subst hX
    simp only [mem_lr0Advance_iff, Set.mem_singleton_iff]
    refine ⟨?_, fun h ↦ Or.inr (Or.inr ⟨r, before, y, after, hr, heq, rfl, h, rfl⟩)⟩
    rintro (⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, _, _, _, h1, h2⟩)
    · cases h
    · cases h
    · cases h2; exact h1
  · simp only [mem_lr0Advance_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    rintro (⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, _, _, h, _, h2⟩)
    · cases h
    · cases h
    · cases h2
      exact hX h

end LR0Items

section CharacteristicAutomaton

variable {T : Type*} {g : ContextFreeGrammar T}

/-- A characteristic automaton `𝒜 = (𝒬, V ∪ {$}, τ_c, P_I, P_F)` for the augmented grammar `𝒢'`
of `g` (`arXiv:1902.02439`, Section 2 and Definition 3.1). Each state carries its set of
LR(0)-items closed under `LR0Closure`, and transitions follow dot advancement; this captures
LR(0), SLR(1), LALR(1), and LR(1) characteristic automata uniformly. -/
structure CharacteristicAutomaton (g : ContextFreeGrammar T) (Q : Type*) where
  /-- Partial deterministic transition function `τ_c : Q × (V ∪ {$}) ⇀ Q`. -/
  step : Q → AugSym g → Option Q
  /-- Initial state `P_I`. -/
  init : Q
  /-- Final state `P_F`. -/
  final : Q
  /-- Underlying LR(0)-item set of each state. -/
  items : Q → Set (LR0Item g)
  /-- Initial state items equal `closure({S' → · S $})`. -/
  items_init : items init = { it | LR0Closure g {LR0Item.augStart} it }
  /-- Final state items equal `{S' → S $ ·}`. -/
  items_final : items final = {LR0Item.augEnd}
  /-- `τ_c(P, X)` is defined iff `P` contains an item with the dot before `X`. -/
  step_isSome_iff : ∀ P X, (step P X).isSome ↔ (lr0Advance g (items P) X).Nonempty
  /-- Transitioning on `X` moves to a state with items `closure(advance(items P, X))`. -/
  items_step : ∀ {P X Q'}, step P X = some Q' →
    items Q' = { it | LR0Closure g (lr0Advance g (items P) X) it }
  /-- Any `$`-transition lands in the unique final state `P_F`. -/
  step_eof_eq_final : ∀ {P Q'}, step P (.terminal none) = some Q' → Q' = final

namespace CharacteristicAutomaton

variable {Q : Type*}

/-- Follow transitions of `A` along a path `γ ∈ (V ∪ {$})*` starting at state `q`. -/
def evalPath (A : CharacteristicAutomaton g Q) : Q → List (AugSym g) → Option Q
  | q, [] => some q
  | q, X :: γ => (A.step q X).bind (fun q' ↦ evalPath A q' γ)

@[simp]
theorem evalPath_nil (A : CharacteristicAutomaton g Q) (q : Q) : A.evalPath q [] = some q := by
  rw [evalPath]

@[simp]
theorem evalPath_cons (A : CharacteristicAutomaton g Q) (q : Q) (X : AugSym g)
    (γ : List (AugSym g)) :
    A.evalPath q (X :: γ) = (A.step q X).bind (fun q' ↦ A.evalPath q' γ) := by
  rw [evalPath]

theorem evalPath_singleton (A : CharacteristicAutomaton g Q) (q : Q) (X : AugSym g) :
    A.evalPath q [X] = A.step q X := by
  rw [evalPath_cons]
  cases h : A.step q X <;> simp

@[simp]
theorem evalPath_append (A : CharacteristicAutomaton g Q) (q : Q) (γ₁ γ₂ : List (AugSym g)) :
    A.evalPath q (γ₁ ++ γ₂) = (A.evalPath q γ₁).bind (fun q' ↦ A.evalPath q' γ₂) := by
  induction γ₁ generalizing q with
  | nil => simp
  | cons X γ₁ ih =>
    rw [List.cons_append, evalPath_cons, evalPath_cons]
    cases h : A.step q X with
    | none => simp
    | some q' => simp [ih]

theorem evalPath_append_singleton (A : CharacteristicAutomaton g Q) (q : Q)
    (γ : List (AugSym g)) (X : AugSym g) :
    A.evalPath q (γ ++ [X]) = (A.evalPath q γ).bind (fun q' ↦ A.step q' X) := by
  simp [evalPath_append]

/-- The opening set `opening(A → β, P)` (`arXiv:1902.02439`, Definition 3.1):
`R ∈ A.opening r P` iff there is a path spelling `r.output` in `A` from `R` to `P`. -/
def opening (A : CharacteristicAutomaton g Q) (r : ContextFreeRule T g.NT) (P : Q) : Set Q :=
  { R | A.evalPath R (liftWord r.output) = some P }

/-- Characterization of membership in `A.opening r P`. -/
theorem mem_opening_iff (A : CharacteristicAutomaton g Q) {r : ContextFreeRule T g.NT}
    {P R : Q} :
    R ∈ A.opening r P ↔ A.evalPath R (liftWord r.output) = some P :=
  Iff.rfl

/-- Every reachable state of `A` is closed under `LR0Closure`. -/
theorem items_closed_of_evalPath (A : CharacteristicAutomaton g Q) {γ : List (AugSym g)} {P : Q}
    (h : A.evalPath A.init γ = some P) :
    ∀ {it}, LR0Closure g (A.items P) it → it ∈ A.items P := by
  have haux : ∀ {K : Set (LR0Item g)}, A.items P = { it | LR0Closure g K it } →
      ∀ {it}, LR0Closure g (A.items P) it → it ∈ A.items P := by
    intro K hK it hit
    rw [hK] at hit ⊢
    induction hit with
    | base h1 => exact h1
    | aug hr hinit _ ih => exact LR0Closure.aug hr hinit ih
    | step hr' hin _ ih => exact LR0Closure.step hr' hin ih
  induction γ using List.reverseRecOn generalizing P with
  | nil =>
    simp only [evalPath_nil, Option.some.injEq] at h
    subst h
    intro it hit
    exact haux A.items_init hit
  | append_singleton γ' X _ =>
    rw [evalPath_append_singleton] at h
    cases h' : A.evalPath A.init γ' with
    | none => simp [h'] at h
    | some P' =>
      simp only [h', Option.bind_some] at h
      intro it hit
      exact haux (A.items_step h) hit

/-- Fundamental LR item-suffix invariant: for any path `γ` from `P_I` to `P`,
1. `S' → · S $ ∈ P` iff `γ = []`,
2. `S' → S · $ ∈ P` implies `γ = [S]`,
3. `S' → S $ · ∈ P` implies `γ = [S, $]`,
4. `A → before · after ∈ P` implies `liftWord before` is a suffix of `γ`. -/
theorem mem_items_of_evalPath (A : CharacteristicAutomaton g Q) {γ : List (AugSym g)} {P : Q}
    (h : A.evalPath A.init γ = some P) :
    (LR0Item.augStart ∈ A.items P ↔ γ = []) ∧
    (LR0Item.augMid ∈ A.items P → γ = [.nonterminal g.initial]) ∧
    (LR0Item.augEnd ∈ A.items P → γ = [.nonterminal g.initial, .terminal none]) ∧
    (∀ (r : ContextFreeRule T g.NT) (before after : List (Symbol T g.NT))
      (hr : r ∈ g.rules) (heq : before ++ after = r.output),
      LR0Item.rule r before after hr heq ∈ A.items P → liftWord before <:+ γ) := by
  induction γ using List.reverseRecOn generalizing P with
  | nil =>
    simp only [evalPath_nil, Option.some.injEq] at h
    subst h
    rw [A.items_init]
    refine ⟨⟨fun _ ↦ rfl, fun _ ↦ .base rfl⟩, ?_, ?_, ?_⟩
    · intro hmid
      change LR0Closure g {LR0Item.augStart} .augMid at hmid
      rw [LR0Closure.augMid_mem_iff] at hmid
      cases hmid
    · intro hend
      change LR0Closure g {LR0Item.augStart} .augEnd at hend
      rw [LR0Closure.augEnd_mem_iff] at hend
      cases hend
    · intro r before after hr heq hmem
      rcases LR0Closure.mem_or_dot_zero hmem with hk | ⟨r', hr', h_eq⟩
      · cases hk
      · cases h_eq
        exact List.nil_suffix
  | append_singleton γ' X ih =>
    rw [evalPath_append_singleton] at h
    cases h' : A.evalPath A.init γ' with
    | none => simp [h'] at h
    | some P' =>
      simp only [h', Option.bind_some] at h
      obtain ⟨ihStart, ihMid, _, ihRule⟩ := ih h'
      have hP := A.items_step h
      refine ⟨?_, ?_, ?_, ?_⟩
      · constructor
        · intro hst
          rw [hP] at hst
          change LR0Closure g _ _ at hst
          rw [LR0Closure.augStart_mem_iff] at hst
          exact absurd hst augStart_not_mem_lr0Advance
        · intro hnil
          exact absurd hnil (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
      · intro hmid
        rw [hP] at hmid
        change LR0Closure g _ _ at hmid
        rw [LR0Closure.augMid_mem_iff] at hmid
        rcases hmid with ⟨rfl, _, hst⟩ | ⟨_, hne, _⟩ | ⟨_, _, _, _, _, _, _, hne, _⟩
        · obtain rfl := ihStart.mp hst
          rfl
        · cases hne
        · cases hne
      · intro hend
        rw [hP] at hend
        change LR0Closure g _ _ at hend
        rw [LR0Closure.augEnd_mem_iff] at hend
        rcases hend with ⟨_, hne, _⟩ | ⟨rfl, _, hmid⟩ | ⟨_, _, _, _, _, _, _, hne, _⟩
        · cases hne
        · obtain rfl := ihMid hmid
          rfl
        · cases hne
      · intro r before after hr heq hmem
        rw [hP] at hmem
        rcases LR0Closure.mem_or_dot_zero hmem with hk | ⟨r', hr', h_eq⟩
        · rcases hk with ⟨_, hne, _⟩ | ⟨_, hne, _⟩ |
            ⟨r₁, before₁, x₁, after₁, hr₁, heq₁, rfl, h_eq, hmem₁⟩
          · cases hne
          · cases hne
          · cases h_eq
            have hsuf := ihRule r before₁ (x₁ :: after) hr₁ heq₁ hmem₁
            rcases hsuf with ⟨pref, hpref⟩
            exact ⟨pref, by rw [liftWord_append, liftWord_cons, liftWord_nil, ← List.append_assoc,
              hpref]⟩
        · cases h_eq
          exact List.nil_suffix

/-- The final state `P_F` has no outgoing transitions in `A`. -/
theorem step_final_eq_none (A : CharacteristicAutomaton g Q) (X : AugSym g) :
    A.step A.final X = none := by
  by_contra hne
  have his : (A.step A.final X).isSome := Option.isSome_iff_ne_none.mpr hne
  have hnon := (A.step_isSome_iff A.final X).mp his
  rw [A.items_final, lr0Advance_singleton_augEnd] at hnon
  exact Set.not_nonempty_empty hnon

/-- A `$`-transition from a reachable state `P` exists only along the path `[S]`, and lands
in `A.final`. -/
theorem step_eof_of_evalPath (A : CharacteristicAutomaton g Q) {γ : List (AugSym g)} {P Q' : Q}
    (hγ : A.evalPath A.init γ = some P) (hstep : A.step P (.terminal none) = some Q') :
    γ = [.nonterminal g.initial] ∧ Q' = A.final := by
  have hnon := (A.step_isSome_iff P (.terminal none)).mp (by simp [hstep])
  rcases hnon with ⟨it, hit⟩
  have hmid : LR0Item.augMid ∈ A.items P := (mem_lr0Advance_eof_iff.mp hit).2
  exact ⟨(A.mem_items_of_evalPath hγ).2.1 hmid, A.step_eof_eq_final hstep⟩

/-- The augmented start path `[S, $]` always reaches `A.final` from `A.init`. -/
theorem evalPath_start_eof (A : CharacteristicAutomaton g Q) :
    A.evalPath A.init [.nonterminal g.initial, .terminal none] = some A.final := by
  have hst : LR0Item.augStart ∈ A.items A.init := by
    rw [A.items_init]
    exact .base rfl
  have hS_ne : (lr0Advance g (A.items A.init) (.nonterminal g.initial)).Nonempty :=
    ⟨.augMid, Or.inl ⟨rfl, rfl, hst⟩⟩
  obtain ⟨P_S, hP_S⟩ := Option.isSome_iff_exists.mp
    ((A.step_isSome_iff A.init (.nonterminal g.initial)).mpr hS_ne)
  have hmid : LR0Item.augMid ∈ A.items P_S := by
    rw [A.items_step hP_S]
    exact .base (Or.inl ⟨rfl, rfl, hst⟩)
  have heof_ne : (lr0Advance g (A.items P_S) (.terminal none)).Nonempty :=
    ⟨.augEnd, Or.inr (Or.inl ⟨rfl, rfl, hmid⟩)⟩
  obtain ⟨P_F, hP_F⟩ := Option.isSome_iff_exists.mp
    ((A.step_isSome_iff P_S (.terminal none)).mpr heof_ne)
  obtain rfl := A.step_eof_eq_final hP_F
  rw [evalPath_cons, hP_S, Option.bind_some, evalPath_singleton]
  exact hP_F

/-- Advancing an initial rule item `r.input → · r.output` in state `P₀` along any prefix `before`
of `r.output` reaches a state containing `r.input → before · after`. -/
theorem advance_rule_item (A : CharacteristicAutomaton g Q) {δ₀ : List (Symbol T g.NT)} {P₀ : Q}
    {r : ContextFreeRule T g.NT} (hr : r ∈ g.rules)
    (hP₀ : A.evalPath A.init (liftWord δ₀) = some P₀)
    (hit₀ : LR0Item.rule r [] r.output hr (List.nil_append _) ∈ A.items P₀)
    {before after : List (Symbol T g.NT)} (heq : before ++ after = r.output) :
    ∃ P, A.evalPath A.init (liftWord (δ₀ ++ before)) = some P ∧
      LR0Item.rule r before after hr heq ∈ A.items P := by
  induction before using List.reverseRecOn generalizing after with
  | nil =>
    have ha : after = r.output := by simpa using heq
    subst ha
    exact ⟨P₀, by simpa using hP₀, hit₀⟩
  | append_singleton before' y ih =>
    have heq' : before' ++ y :: after = r.output := by
      simpa [List.append_assoc] using heq
    obtain ⟨P', hP', hit'⟩ := ih heq'
    have hne : (lr0Advance g (A.items P') (liftSym y)).Nonempty :=
      ⟨.rule r (before' ++ [y]) after hr heq,
        Or.inr (Or.inr ⟨r, before', y, after, hr, heq', rfl, rfl, hit'⟩)⟩
    obtain ⟨P'', hstep⟩ := Option.isSome_iff_exists.mp
      ((A.step_isSome_iff P' (liftSym y)).mpr hne)
    refine ⟨P'', ?_, ?_⟩
    · rw [← List.append_assoc, liftWord_append, liftWord_cons, liftWord_nil,
        evalPath_append_singleton, hP', Option.bind_some]
      exact hstep
    · rw [A.items_step hstep]
      exact .base (Or.inr (Or.inr ⟨r, before', y, after, hr, heq', rfl, rfl, hit'⟩))

/-- Viable-prefix completeness at every nonterminal occurrence in a right sentential form:
if `[S] ⇒_rm* δ ++ [B] ++ rest`, then `A` reaches a state `P` along `δ` that has a `B`-transition
and contains `r.input → · r.output` for every `B`-production `r`. -/
theorem viable_prefix_nonterminal (A : CharacteristicAutomaton g Q)
    {α : List (Symbol T g.NT)} {t : List (ContextFreeRule T g.NT)}
    (hderiv : RightmostDeriv g [.nonterminal g.initial] α t) :
    ∀ {δ rest : List (Symbol T g.NT)} {B : g.NT},
      α = δ ++ [.nonterminal B] ++ rest →
      ∃ (P Q' : Q),
        A.evalPath A.init (liftWord δ) = some P ∧
        A.step P (.nonterminal B) = some Q' ∧
        (∀ r, (hr : r ∈ g.rules) → r.input = B →
          LR0Item.rule r [] r.output hr (List.nil_append _) ∈ A.items P) := by
  induction t using List.reverseRecOn generalizing α with
  | nil =>
    cases hderiv
    intro δ rest B hα
    cases δ with
    | nil =>
      simp only [List.nil_append, List.singleton_append, List.cons.injEq,
        Symbol.nonterminal.injEq] at hα
      obtain ⟨rfl, rfl⟩ := hα
      have hst : LR0Item.augStart ∈ A.items A.init := by
        rw [A.items_init]
        exact .base rfl
      have hne : (lr0Advance g (A.items A.init) (.nonterminal g.initial)).Nonempty :=
        ⟨.augMid, Or.inl ⟨rfl, rfl, hst⟩⟩
      obtain ⟨Q', hQ'⟩ := Option.isSome_iff_exists.mp
        ((A.step_isSome_iff A.init (.nonterminal g.initial)).mpr hne)
      refine ⟨A.init, Q', rfl, hQ', ?_⟩
      intro r hr hin
      rw [A.items_init]
      exact .aug hr hin (.base rfl)
    | cons y δ' =>
      have hlen := congrArg List.length hα
      simp only [List.length_append, List.length_cons] at hlen
      omega
  | append_singleton t' r₁ ih =>
    obtain ⟨mid, hmid, hlast⟩ := hderiv.split_append
    cases hlast with
    | cons hr₁ hstep hnil =>
      cases hnil
      rcases rightmostStep_iff.mp hstep with ⟨δ₁, u₁, rfl, hβ⟩
      intro δ rest B hα
      rw [hβ] at hα
      by_cases hlt : δ.length < δ₁.length
      · have htake := congrArg (List.take δ₁.length) hα
        have h1 : (δ₁ ++ r₁.output ++ u₁.map Symbol.terminal).take δ₁.length = δ₁ := by
          rw [List.append_assoc, List.take_left]
        rw [h1, List.append_assoc, List.take_append, List.take_of_length_le (by omega),
          List.singleton_append] at htake
        have hsub : δ₁.length - δ.length = (δ₁.length - (δ.length + 1)) + 1 := by omega
        rw [hsub, List.take_succ_cons] at htake
        exact ih hmid (δ := δ)
          (rest := rest.take (δ₁.length - (δ.length + 1)) ++
            [.nonterminal r₁.input] ++ u₁.map Symbol.terminal)
          (B := B) (by
            conv_lhs => rw [htake]
            simp [List.append_assoc])
      · by_cases hlt2 : δ.length < δ₁.length + r₁.output.length
        · have hδ₁_le : δ₁.length ≤ δ.length := Nat.le_of_not_lt hlt
          let before := δ.drop δ₁.length
          have hδ_eq : δ = δ₁ ++ before := by
            have htake := congrArg (List.take δ₁.length) hα
            have hL : (δ₁ ++ r₁.output ++ u₁.map Symbol.terminal).take δ₁.length = δ₁ := by
              rw [List.append_assoc, List.take_left]
            have hR : (δ ++ [Symbol.nonterminal B] ++ rest).take δ₁.length =
                δ.take δ₁.length := by
              rw [List.append_assoc, List.take_append_of_le_length hδ₁_le]
            rw [hL, hR] at htake
            calc δ = δ.take δ₁.length ++ δ.drop δ₁.length := (List.take_append_drop _ _).symm
              _ = δ₁ ++ before := by rw [← htake]
          have hdrop₁ := congrArg (List.drop δ₁.length) hα
          rw [List.append_assoc, List.drop_left] at hdrop₁
          rw [hδ_eq, List.append_assoc, List.append_assoc, List.drop_left] at hdrop₁
          have hblen : before.length + 1 ≤ r₁.output.length := by
            simp only [before, List.length_drop]
            omega
          let after := rest.take (r₁.output.length - (before.length + 1))
          have hr₁_eq : r₁.output = before ++ Symbol.nonterminal B :: after := by
            have htake2 := congrArg (List.take r₁.output.length) hdrop₁
            rw [List.take_left, List.take_append, List.take_of_length_le (by omega),
              List.singleton_append] at htake2
            have hsub : r₁.output.length - before.length =
                (r₁.output.length - (before.length + 1)) + 1 := by omega
            rw [hsub, List.take_succ_cons] at htake2
            exact htake2
          obtain ⟨P₁, _, hP₁, _, hclosed₁⟩ := ih hmid (δ := δ₁)
            (rest := u₁.map Symbol.terminal) (B := r₁.input) rfl
          have hit₁ : LR0Item.rule r₁ [] r₁.output hr₁ (List.nil_append _) ∈ A.items P₁ :=
            hclosed₁ r₁ hr₁ rfl
          obtain ⟨P, hP, hitP⟩ := A.advance_rule_item hr₁ hP₁ hit₁ hr₁_eq.symm
          have hne : (lr0Advance g (A.items P) (.nonterminal B)).Nonempty :=
            ⟨.rule r₁ (before ++ [.nonterminal B]) after hr₁
              (by simpa [List.append_assoc] using hr₁_eq.symm),
              Or.inr (Or.inr ⟨r₁, before, .nonterminal B, after, hr₁, hr₁_eq.symm, rfl, rfl,
                hitP⟩)⟩
          obtain ⟨Q', hQ'⟩ := Option.isSome_iff_exists.mp
            ((A.step_isSome_iff P (.nonterminal B)).mpr hne)
          refine ⟨P, Q', hδ_eq ▸ hP, hQ', ?_⟩
          intro r hr hin
          exact A.items_closed_of_evalPath hP (.step hr hin (.base hitP))
        · exfalso
          have hge : (δ₁ ++ r₁.output).length ≤ δ.length := by
            simp only [List.length_append]
            omega
          have hget := congrArg (fun l ↦ l[δ.length]?) hα
          have hR : (δ ++ [Symbol.nonterminal B] ++ rest)[δ.length]? =
              some (Symbol.nonterminal B) := by
            rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]
            simp
          have hL : (δ₁ ++ r₁.output ++ u₁.map Symbol.terminal)[δ.length]? =
              (u₁.map Symbol.terminal)[δ.length - (δ₁ ++ r₁.output).length]? :=
            List.getElem?_append_right hge
          rw [hL, hR, List.getElem?_map] at hget
          cases u₁[δ.length - (δ₁ ++ r₁.output).length]? <;> simp at hget

end CharacteristicAutomaton

end CharacteristicAutomaton

section ParsingTableAndShiftReduce

variable {T : Type*} {g : ContextFreeGrammar T}

/-- An LR parsing table `(𝒜, ℒ𝒜)` of a context-free grammar `g` (`arXiv:1902.02439`, Section 2),
consisting of a characteristic automaton `𝒜` and a lookahead function `ℒ𝒜`. -/
structure ParsingTable (g : ContextFreeGrammar T) (Q : Type*) where
  /-- Underlying characteristic automaton `𝒜`. -/
  automaton : CharacteristicAutomaton g Q
  /-- Lookahead function `ℒ𝒜(A → β, P) ⊆ T ∪ {$}` governing reduce entries. -/
  lookahead : ContextFreeRule T g.NT → Q → Set (Option T)
  /-- A reduce directive for `r` at `(P, x)` requires `r ∈ g.rules` and `r.input → r.output ·`
  in `P`. -/
  lookahead_mem_items : ∀ {r P x}, x ∈ lookahead r P →
    ∃ hr : r ∈ g.rules,
      LR0Item.rule r r.output [] hr (List.append_nil _) ∈ automaton.items P
  /-- Lookahead completeness: every valid LR(1) lookahead of a rightmost derivation step
  `[S] ⇒_rm* δ A u ⇒_rm δ β u` lies in `ℒ𝒜(A → β, P)` at the state `P` reached by `δ β`. -/
  lookahead_complete : ∀ {δ : List (Symbol T g.NT)} {A : g.NT} {u : List T}
      {r : ContextFreeRule T g.NT} {P : Q},
      RightmostDerives g [.nonterminal g.initial] (δ ++ [.nonterminal A] ++ u.map Symbol.terminal) →
      r ∈ g.rules → r.input = A →
      automaton.evalPath automaton.init (liftWord (δ ++ r.output)) = some P →
      nextLookahead u ∈ lookahead r P

variable {Q : Type*}

/-- State `P` has a shift/reduce (s/r) conflict on lookahead `x ∈ T ∪ {$}`
(`arXiv:1902.02439`, Section 2). -/
def HasSRConflict (table : ParsingTable g Q) (P : Q) (x : Option T) : Prop :=
  (table.automaton.step P (.terminal x)).isSome ∧ ∃ r, x ∈ table.lookahead r P

/-- State `P` has a reduce/reduce (r/r) conflict on lookahead `x ∈ T ∪ {$}`
(`arXiv:1902.02439`, Section 2). -/
def HasRRConflict (table : ParsingTable g Q) (P : Q) (x : Option T) : Prop :=
  ∃ r₁ r₂, r₁ ≠ r₂ ∧ x ∈ table.lookahead r₁ P ∧ x ∈ table.lookahead r₂ P

/-- State `P` has a conflict (either s/r or r/r) on lookahead `x ∈ T ∪ {$}`. -/
def HasConflict (table : ParsingTable g Q) (P : Q) (x : Option T) : Prop :=
  HasSRConflict table P x ∨ HasRRConflict table P x

/-- A parsing table is deterministic iff it has no s/r or r/r conflicts. -/
def IsDeterministic (table : ParsingTable g Q) : Prop :=
  ∀ P x, ¬ HasConflict table P x

/-- Characterization of `HasSRConflict`. -/
theorem hasSRConflict_iff (table : ParsingTable g Q) (P : Q) (x : Option T) :
    HasSRConflict table P x ↔
      (table.automaton.step P (.terminal x)).isSome ∧ ∃ r, x ∈ table.lookahead r P :=
  Iff.rfl

/-- Characterization of `HasRRConflict`. -/
theorem hasRRConflict_iff (table : ParsingTable g Q) (P : Q) (x : Option T) :
    HasRRConflict table P x ↔
      ∃ r₁ r₂, r₁ ≠ r₂ ∧ x ∈ table.lookahead r₁ P ∧ x ∈ table.lookahead r₂ P :=
  Iff.rfl

/-- Characterization of `HasConflict`. -/
theorem hasConflict_iff (table : ParsingTable g Q) (P : Q) (x : Option T) :
    HasConflict table P x ↔ HasSRConflict table P x ∨ HasRRConflict table P x :=
  Iff.rfl

/-- Characterization of `IsDeterministic`. -/
theorem isDeterministic_iff (table : ParsingTable g Q) :
    IsDeterministic table ↔ ∀ P x, ¬ HasConflict table P x :=
  Iff.rfl

/-- No reduce directive is enabled in the final state `P_F`. -/
theorem ParsingTable.not_mem_lookahead_final (table : ParsingTable g Q)
    (r : ContextFreeRule T g.NT) (x : Option T) :
    x ∉ table.lookahead r table.automaton.final := by
  intro hx
  obtain ⟨hr, hmem⟩ := table.lookahead_mem_items hx
  rw [table.automaton.items_final] at hmem
  cases hmem

/-- Configuration of the shift-reduce parsing algorithm on a parsing table `(𝒜, ℒ𝒜)`
(`arXiv:1902.02439`, Section 2). Stacks store their top element at the head of the list. -/
@[ext]
structure SRParseConfig (g : ContextFreeGrammar T) (Q : Type*) where
  /-- State stack (top of stack is `stateStack.head?`). -/
  stateStack : List Q
  /-- Remaining unread input symbols in `T ∪ {$}`. -/
  unread : List (Option T)
  /-- Production stack `tree(w)` recording reductions (top of stack is `prodStack.head?`). -/
  prodStack : List (ContextFreeRule T g.NT)

/-- Single move of the nondeterministic shift-reduce algorithm on parsing table `table`
(`arXiv:1902.02439`, Section 2). -/
inductive SRParseStep (table : ParsingTable g Q) :
    SRParseConfig g Q → SRParseConfig g Q → Prop
  /-- Shift move: consume the next input symbol `x` and push `τ_c(P, x)`. -/
  | shift {P Q' : Q} {rest : List Q} {x : Option T} {inp : List (Option T)}
      {t : List (ContextFreeRule T g.NT)}
      (hstep : table.automaton.step P (.terminal x) = some Q') :
      SRParseStep table ⟨P :: rest, x :: inp, t⟩ ⟨Q' :: P :: rest, inp, t⟩
  /-- Reduce move: pop `|r.output|` states, push goto state `τ_c(R, r.input)`, and push `r`. -/
  | reduce {s s' : List Q} {P R Q' : Q} {x : Option T} {inp : List (Option T)}
      {r : ContextFreeRule T g.NT} {t : List (ContextFreeRule T g.NT)}
      (htop : s.head? = some P)
      (hla : x ∈ table.lookahead r P)
      (hpop : s' = s.drop r.output.length)
      (htop' : s'.head? = some R)
      (hgoto : table.automaton.step R (.nonterminal r.input) = some Q') :
      SRParseStep table ⟨s, x :: inp, t⟩ ⟨Q' :: s', x :: inp, r :: t⟩

/-- Multi-step execution of the shift-reduce algorithm. -/
abbrev SRParseSteps (table : ParsingTable g Q) :
    SRParseConfig g Q → SRParseConfig g Q → Prop :=
  Relation.ReflTransGen (SRParseStep table)

/-- Successful parsing of `w ∈ T*` on `table` returning production stack `t = tree(w)`
(`arXiv:1902.02439`, Section 2 and Theorem 3.3). -/
def SRParseAccepts (table : ParsingTable g Q) (w : List T)
    (t : List (ContextFreeRule T g.NT)) : Prop :=
  ∃ s, SRParseSteps table ⟨[table.automaton.init], w.map some ++ [none], []⟩ ⟨s, [], t⟩

/-- Characterization of `SRParseAccepts`. -/
theorem srParseAccepts_iff (table : ParsingTable g Q) (w : List T)
    (t : List (ContextFreeRule T g.NT)) :
    SRParseAccepts table w t ↔
      ∃ s, SRParseSteps table ⟨[table.automaton.init], w.map some ++ [none], []⟩ ⟨s, [], t⟩ :=
  Iff.rfl

/-- Invariant linking a state stack `s` (head = top) to the grammar symbol string `γ`
(left-to-right, bottom-to-top) spelled along `A` from `A.init`. -/
inductive StackMatches (A : CharacteristicAutomaton g Q) :
    List Q → List (AugSym g) → Prop
  /-- Initial stack `[P_I]` spells the empty symbol string `[]`. -/
  | base : StackMatches A [A.init] []
  /-- Pushing `Q' = τ_c(P, X)` extends the spelled string by `X`. -/
  | push {s : List Q} {γ : List (AugSym g)} {P Q' : Q} {X : AugSym g}
      (hs : StackMatches A s γ) (htop : s.head? = some P) (hstep : A.step P X = some Q') :
      StackMatches A (Q' :: s) (γ ++ [X])

/-- A matching state stack has length `γ.length + 1`. -/
theorem StackMatches.length_eq {A : CharacteristicAutomaton g Q} {s : List Q}
    {γ : List (AugSym g)} (h : StackMatches A s γ) :
    s.length = γ.length + 1 := by
  induction h with
  | base => rfl
  | push _ _ _ ih => simp [ih]

/-- `A.evalPath A.init γ` equals the top of a matching state stack `s`. -/
theorem StackMatches.evalPath_eq_head {A : CharacteristicAutomaton g Q} {s : List Q}
    {γ : List (AugSym g)} (h : StackMatches A s γ) :
    A.evalPath A.init γ = s.head? := by
  induction h with
  | base => rfl
  | push _ htop hstep ih =>
    rw [CharacteristicAutomaton.evalPath_append_singleton, ih, htop, Option.bind_some]
    exact hstep

/-- Every matching state stack is nonempty with top equal to `A.evalPath A.init γ`. -/
theorem StackMatches.exists_head {A : CharacteristicAutomaton g Q} {s : List Q}
    {γ : List (AugSym g)} (h : StackMatches A s γ) :
    ∃ P, s.head? = some P ∧ A.evalPath A.init γ = some P := by
  cases h with
  | base => exact ⟨A.init, rfl, rfl⟩
  | push hs htop hstep =>
    refine ⟨_, rfl, ?_⟩
    rw [CharacteristicAutomaton.evalPath_append_singleton, hs.evalPath_eq_head, htop,
      Option.bind_some]
    exact hstep

/-- A matching stack exists for any path `γ` along `A` from `A.init`. -/
theorem exists_stackMatches_of_evalPath {A : CharacteristicAutomaton g Q}
    {γ : List (AugSym g)} {P : Q} (h : A.evalPath A.init γ = some P) :
    ∃ s, StackMatches A s γ ∧ s.head? = some P := by
  induction γ using List.reverseRecOn generalizing P with
  | nil =>
    simp only [CharacteristicAutomaton.evalPath_nil, Option.some.injEq] at h
    subst h
    exact ⟨[A.init], .base, rfl⟩
  | append_singleton γ' X ih =>
    rw [CharacteristicAutomaton.evalPath_append_singleton] at h
    cases h' : A.evalPath A.init γ' with
    | none => simp [h'] at h
    | some P' =>
      simp only [h', Option.bind_some] at h
      obtain ⟨s', hs', htop'⟩ := ih h'
      exact ⟨P :: s', .push hs' htop' h, rfl⟩

/-- Popping `γ₂.length` states from a stack matching `γ₁ ++ γ₂` leaves a stack matching `γ₁`,
and `γ₂` spells a path in `A` from the popped stack's top to the original stack's top. -/
theorem StackMatches.drop_append {A : CharacteristicAutomaton g Q} {s : List Q}
    {γ₁ γ₂ : List (AugSym g)} (h : StackMatches A s (γ₁ ++ γ₂)) :
    StackMatches A (s.drop γ₂.length) γ₁ ∧
      ∀ {P R : Q}, s.head? = some P → (s.drop γ₂.length).head? = some R →
        A.evalPath R γ₂ = some P := by
  induction γ₂ using List.reverseRecOn generalizing s with
  | nil =>
    simp only [List.append_nil, List.length_nil, List.drop_zero,
      CharacteristicAutomaton.evalPath_nil] at h ⊢
    refine ⟨h, fun hP hR ↦ ?_⟩
    rw [hP] at hR
    exact Option.some.inj hR ▸ rfl
  | append_singleton γ₂' X ih =>
    rw [← List.append_assoc] at h
    generalize hγ_all : (γ₁ ++ γ₂') ++ [X] = γ_all at h
    cases h with
    | base =>
      exact absurd hγ_all (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
    | push hs' htop' hstep' =>
      have hX := List.singleton_injective (List.append_inj_right' hγ_all (by simp))
      have hγ' := List.append_inj_left' hγ_all (by simp)
      subst hX hγ'
      obtain ⟨hdrop, hpath⟩ := ih hs'
      have hlen : (γ₂' ++ [X]).length = γ₂'.length + 1 := by simp
      rw [hlen, List.drop_succ_cons]
      refine ⟨hdrop, fun hP hR ↦ ?_⟩
      simp only [List.head?_cons, Option.some.injEq] at hP
      subst hP
      rw [CharacteristicAutomaton.evalPath_append_singleton, hpath htop' hR, Option.bind_some]
      exact hstep'

/-- Any two stacks matching the same path `γ` are equal (determinism of `A`). -/
theorem StackMatches.unique {A : CharacteristicAutomaton g Q} {s₁ s₂ : List Q}
    {γ : List (AugSym g)} (h₁ : StackMatches A s₁ γ) (h₂ : StackMatches A s₂ γ) :
    s₁ = s₂ := by
  induction h₁ generalizing s₂ with
  | base =>
    generalize hγ_nil : ([] : List (AugSym g)) = γ₀ at h₂
    cases h₂ with
    | base => rfl
    | push _ _ _ =>
      exact absurd hγ_nil (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)).symm
  | @push s₁' γ' P₁ Q₁ X₁ hs₁ htop₁ hstep₁ ih =>
    generalize hγ_eq : γ' ++ [X₁] = γ₀ at h₂
    cases h₂ with
    | base =>
      exact absurd hγ_eq (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
    | push hs₂ htop₂ hstep₂ =>
      have hX := List.singleton_injective (List.append_inj_right' hγ_eq (by simp))
      have hγ := List.append_inj_left' hγ_eq (by simp)
      subst hX hγ
      obtain rfl := ih hs₂
      rw [htop₁] at htop₂
      obtain rfl := Option.some.inj htop₂
      rw [hstep₁] at hstep₂
      obtain rfl := Option.some.inj hstep₂
      rfl

/-- Shared helper for a reduce move on a stack matching `liftWord γ`: splits `γ = γ₀ ++ r.output`,
shows `s.drop r.output.length` matches `liftWord γ₀`, and gives `R ∈ opening r P`. -/
theorem reduce_stack_split {table : ParsingTable g Q}
    {s s' : List Q} {γ : List (Symbol T g.NT)} {P R : Q} {x : Option T}
    {r : ContextFreeRule T g.NT}
    (hs : StackMatches table.automaton s (liftWord γ))
    (htop : s.head? = some P)
    (hla : x ∈ table.lookahead r P)
    (hpop : s' = s.drop r.output.length)
    (htop' : s'.head? = some R) :
    r ∈ g.rules ∧ ∃ (γ₀ : List (Symbol T g.NT)),
      γ = γ₀ ++ r.output ∧
      StackMatches table.automaton s' (liftWord γ₀) ∧
      R ∈ table.automaton.opening r P := by
  obtain ⟨hr, hit⟩ := table.lookahead_mem_items hla
  have hpath : table.automaton.evalPath table.automaton.init (liftWord γ) = some P := by
    rw [hs.evalPath_eq_head, htop]
  have hsuf := (table.automaton.mem_items_of_evalPath hpath).2.2.2 r r.output [] hr
    (List.append_nil _) hit
  rcases hsuf with ⟨pref, hpref⟩
  have hlen_le : r.output.length ≤ γ.length := by
    have h1 := congrArg List.length hpref
    simp only [List.length_append, liftWord_length] at h1
    omega
  let γ₀ := γ.take (γ.length - r.output.length)
  have hγ_eq : γ = γ₀ ++ r.output := by
    have hdrop_lift : liftWord (γ.drop (γ.length - r.output.length)) = liftWord r.output := by
      have h1 : (liftWord γ).drop (γ.length - r.output.length) =
          liftWord (γ.drop (γ.length - r.output.length)) :=
        liftWord_drop _ _
      rw [← h1, ← hpref]
      have hplen : pref.length = γ.length - r.output.length := by
        have hl := congrArg List.length hpref
        simp only [List.length_append, liftWord_length] at hl
        omega
      rw [← hplen, List.drop_left]
    have hdrop_eq : γ.drop (γ.length - r.output.length) = r.output :=
      liftWord_injective hdrop_lift
    calc γ = γ.take (γ.length - r.output.length) ++ γ.drop (γ.length - r.output.length) :=
        (List.take_append_drop _ _).symm
      _ = γ₀ ++ r.output := by rw [hdrop_eq]
  rw [hγ_eq, liftWord_append] at hs
  obtain ⟨hdrop_stack, hopen⟩ := hs.drop_append
  rw [liftWord_length] at hdrop_stack hopen
  rw [← hpop] at hdrop_stack hopen
  exact ⟨hr, γ₀, hγ_eq, hdrop_stack, hopen htop htop'⟩

/-- Two-phase invariant preserved by all shift-reduce moves starting from `([P_I], w$, [])`. -/
private def SRParseInv (table : ParsingTable g Q) (w : List T)
    (c : SRParseConfig g Q) : Prop :=
  (∃ (u : List T) (γ : List (Symbol T g.NT)),
    c.unread = u.map some ++ [none] ∧
    StackMatches table.automaton c.stateStack (liftWord γ) ∧
    RightmostDeriv g (γ ++ u.map Symbol.terminal) (w.map Symbol.terminal) c.prodStack) ∨
  (c.unread = [] ∧
    StackMatches table.automaton c.stateStack [.nonterminal g.initial, .terminal none] ∧
    c.stateStack.head? = some table.automaton.final ∧
    RightmostDeriv g [.nonterminal g.initial] (w.map Symbol.terminal) c.prodStack)

private theorem srParseInv_step {table : ParsingTable g Q} {w : List T}
    {c₁ c₂ : SRParseConfig g Q} (hinv : SRParseInv table w c₁) (hstep : SRParseStep table c₁ c₂) :
    SRParseInv table w c₂ := by
  rcases hinv with ⟨u, γ, hunread, hstack, hderiv⟩ | ⟨hunread, _, _, _⟩
  · cases hstep with
    | @shift P Q' rest x inp t htrans =>
      simp only at hunread hstack hderiv
      cases u with
      | nil =>
        simp only [List.map_nil, List.nil_append, List.cons.injEq] at hunread
        obtain ⟨rfl, rfl⟩ := hunread
        have hpath := hstack.evalPath_eq_head
        simp only [List.head?_cons] at hpath
        obtain ⟨hγ_eq, rfl⟩ := table.automaton.step_eof_of_evalPath hpath htrans
        have hγ_init : γ = [.nonterminal g.initial] :=
          liftWord_injective (by simpa using hγ_eq)
        subst hγ_init
        refine Or.inr ⟨rfl, ?_, rfl, by simpa using hderiv⟩
        have hpush := StackMatches.push hstack rfl htrans
        simpa using hpush
      | cons a u' =>
        simp only [List.map_cons, List.cons_append, List.cons.injEq] at hunread
        obtain ⟨rfl, rfl⟩ := hunread
        refine Or.inl ⟨u', γ ++ [.terminal a], rfl, ?_, ?_⟩
        · simpa [liftWord_append] using StackMatches.push hstack rfl htrans
        · simpa [List.append_assoc] using hderiv
    | @reduce s s' P R Q' x inp r t htop hla hpop htop' hgoto =>
      simp only at hunread hstack hderiv
      obtain ⟨hr, γ₀, hγ_eq, hdrop_stack, _⟩ :=
        reduce_stack_split hstack htop hla hpop htop'
      refine Or.inl ⟨u, γ₀ ++ [.nonterminal r.input], hunread, ?_, ?_⟩
      · simpa [liftWord_append] using StackMatches.push hdrop_stack htop' hgoto
      · rw [hγ_eq] at hderiv
        exact .cons hr (rightmostStep_iff.mpr ⟨γ₀, u, rfl, rfl⟩)
          (by simpa [List.append_assoc] using hderiv)
  · cases hstep <;> simp at hunread

private theorem srParseInv_of_steps {table : ParsingTable g Q} {w : List T}
    {c : SRParseConfig g Q}
    (h : SRParseSteps table ⟨[table.automaton.init], w.map some ++ [none], []⟩ c) :
    SRParseInv table w c := by
  induction h with
  | refl => exact Or.inl ⟨w, [], rfl, .base, .nil _⟩
  | tail _ hstep ih => exact srParseInv_step ih hstep

/-- Every reachable accepting configuration of `SRParseSteps` has `stateStack.head? = some final`
and `prodStack` equal to a valid rightmost derivation of `w`. -/
theorem srParseAccepts_sound_and_final {table : ParsingTable g Q} {w : List T}
    {s : List Q} {t : List (ContextFreeRule T g.NT)}
    (h : SRParseSteps table ⟨[table.automaton.init], w.map some ++ [none], []⟩ ⟨s, [], t⟩) :
    s.head? = some table.automaton.final ∧
      RightmostDeriv g [.nonterminal g.initial] (w.map Symbol.terminal) t := by
  rcases srParseInv_of_steps h with ⟨u, _, hunread, _, _⟩ | ⟨_, _, hfin, hderiv⟩
  · exact absurd hunread (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)).symm
  · exact ⟨hfin, hderiv⟩

/-- Soundness of shift-reduce parsing on any valid LR parsing table. -/
theorem srParseAccepts_sound {table : ParsingTable g Q} {w : List T}
    {t : List (ContextFreeRule T g.NT)} (h : SRParseAccepts table w t) :
    RightmostDeriv g [.nonterminal g.initial] (w.map Symbol.terminal) t :=
  let ⟨_, hs⟩ := h
  (srParseAccepts_sound_and_final hs).2

/-- Every reachable shift-reduce configuration before consuming `$` has a matching symbol stack
`liftWord γ`. -/
theorem srParseSteps_stackMatches_of_unread {table : ParsingTable g Q} {w : List T}
    {s : List Q} {u : List T} {t : List (ContextFreeRule T g.NT)}
    (h : SRParseSteps table ⟨[table.automaton.init], w.map some ++ [none], []⟩
      ⟨s, u.map some ++ [none], t⟩) :
    ∃ γ : List (Symbol T g.NT), StackMatches table.automaton s (liftWord γ) := by
  rcases srParseInv_of_steps h with ⟨_, γ, _, hstack, _⟩ | ⟨hunread, _, _, _⟩
  · exact ⟨γ, hstack⟩
  · exact absurd hunread (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))

/-- Shifting a terminal prefix `v` along `table.automaton` in the shift-reduce parser. -/
private theorem srParseSteps_shift_terminals {table : ParsingTable g Q}
    {s₁ : List Q} {γ : List (Symbol T g.NT)} {v u : List T}
    {t : List (ContextFreeRule T g.NT)} {P₂ : Q}
    (hs₁ : StackMatches table.automaton s₁ (liftWord γ))
    (hpath : table.automaton.evalPath table.automaton.init
      (liftWord (γ ++ v.map Symbol.terminal)) = some P₂) :
    ∃ s₂, StackMatches table.automaton s₂ (liftWord (γ ++ v.map Symbol.terminal)) ∧
      SRParseSteps table ⟨s₁, (v ++ u).map some ++ [none], t⟩
        ⟨s₂, u.map some ++ [none], t⟩ := by
  induction v generalizing s₁ γ with
  | nil =>
    exact ⟨s₁, by simpa using hs₁, .refl⟩
  | cons a v' ih =>
    have hsplit : liftWord (γ ++ (a :: v').map Symbol.terminal) =
        (liftWord γ ++ [.terminal (some a)]) ++ liftWord (v'.map Symbol.terminal) := by
      simp [liftWord_append, List.append_assoc]
    rw [hsplit, CharacteristicAutomaton.evalPath_append,
      CharacteristicAutomaton.evalPath_append_singleton, hs₁.evalPath_eq_head] at hpath
    obtain ⟨P₁, htop₁, _⟩ := hs₁.exists_head
    rw [htop₁, Option.bind_some] at hpath
    cases hstep : table.automaton.step P₁ (.terminal (some a)) with
    | none => simp [hstep] at hpath
    | some Q₁ =>
      simp only [hstep, Option.bind_some] at hpath
      cases s₁ with
      | nil => simp at htop₁
      | cons P₁' rest =>
        simp only [List.head?_cons, Option.some.injEq] at htop₁
        subst htop₁
        have hs' : StackMatches table.automaton (Q₁ :: P₁' :: rest)
            (liftWord (γ ++ [.terminal a])) := by
          simpa [liftWord_append] using StackMatches.push hs₁ rfl hstep
        have hpath' : table.automaton.evalPath table.automaton.init
            (liftWord ((γ ++ [.terminal a]) ++ v'.map Symbol.terminal)) = some P₂ := by
          rw [liftWord_append, CharacteristicAutomaton.evalPath_append, hs'.evalPath_eq_head]
          simpa using hpath
        obtain ⟨s₂, hs₂, hsteps⟩ := ih hs' hpath'
        refine ⟨s₂, by simpa [List.append_assoc] using hs₂, ?_⟩
        exact Relation.ReflTransGen.head (SRParseStep.shift hstep) (by simpa using hsteps)

/-- Completeness of shift-reduce parsing: every rightmost derivation `t` of `w` in `g` is
realized by a shift-reduce execution on `table`. -/
theorem srParseAccepts_complete {table : ParsingTable g Q} {w : List T}
    {t : List (ContextFreeRule T g.NT)}
    (h : RightmostDeriv g [.nonterminal g.initial] (w.map Symbol.terminal) t) :
    SRParseAccepts table w t := by
  have hmain : ∀ {t_top t_bot : List (ContextFreeRule T g.NT)} {α : List (Symbol T g.NT)},
      RightmostDeriv g [.nonterminal g.initial] α t_top →
      ∀ (γ : List (Symbol T g.NT)) (u : List T),
        (γ = [] ∨ ∃ γ' B, γ = γ' ++ [.nonterminal B]) →
        α = γ ++ u.map Symbol.terminal →
        ∀ s, StackMatches table.automaton s (liftWord γ) →
          ∃ s_fin, SRParseSteps table ⟨s, u.map some ++ [none], t_bot⟩
            ⟨s_fin, [], t_top ++ t_bot⟩ := by
    intro t_top
    induction t_top using List.reverseRecOn with
    | nil =>
      intro t_bot α htop γ u _ hα s hs
      cases htop
      cases u with
      | nil =>
        simp only [List.map_nil, List.append_nil] at hα
        subst hα
        obtain ⟨P_S, htopS, hpathS⟩ := hs.exists_head
        have heof := table.automaton.evalPath_start_eof
        rw [CharacteristicAutomaton.evalPath_cons] at heof
        have hstepS : table.automaton.step table.automaton.init (.nonterminal g.initial) =
            some P_S := by
          simpa using hpathS
        rw [hstepS, Option.bind_some, CharacteristicAutomaton.evalPath_singleton] at heof
        cases s with
        | nil => simp at htopS
        | cons P_S' rest =>
          simp only [List.head?_cons, Option.some.injEq] at htopS
          subst htopS
          exact ⟨table.automaton.final :: P_S' :: rest,
            Relation.ReflTransGen.single (SRParseStep.shift heof)⟩
      | cons a u' =>
        exfalso
        have hlen := congrArg List.length hα
        simp only [List.length_append, List.length_map, List.length_cons, List.length_nil] at hlen
        have hγ0 : γ = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hγ0
        simp at hα
    | append_singleton t' r ih =>
      intro t_bot α htop γ u hγ_nt hα s hs
      obtain ⟨mid, hmid, hlast⟩ := htop.split_append
      cases hlast with
      | cons hr hstep hnil =>
        cases hnil
        rcases rightmostStep_iff.mp hstep with ⟨δ, u₁, rfl, hα_eq⟩
        rw [hα_eq] at hα
        have hγ_le : γ.length ≤ (δ ++ r.output).length := by
          rcases hγ_nt with rfl | ⟨γ', B, rfl⟩
          · simp
          · by_contra hgt
            have hge : (δ ++ r.output).length ≤ γ'.length := by
              simp only [List.length_append, List.length_singleton] at hgt ⊢
              omega
            have hget := congrArg (fun l ↦ l[γ'.length]?) hα
            have hR : (γ' ++ [Symbol.nonterminal B] ++ u.map Symbol.terminal)[γ'.length]? =
                some (Symbol.nonterminal B) := by
              rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]
              simp
            have hL : (δ ++ r.output ++ u₁.map Symbol.terminal)[γ'.length]? =
                (u₁.map Symbol.terminal)[γ'.length - (δ ++ r.output).length]? :=
              List.getElem?_append_right hge
            rw [hL, hR, List.getElem?_map] at hget
            cases u₁[γ'.length - (δ ++ r.output).length]? <;> simp at hget
        let vLen := (δ ++ r.output).length - γ.length
        let v := u.take vLen
        have hu_eq : u = v ++ u₁ := by
          have hdrop := congrArg (List.drop (δ ++ r.output).length) hα
          rw [List.drop_left, List.drop_append, List.drop_eq_nil_of_le hγ_le,
            List.nil_append] at hdrop
          have hmap_eq : (u.drop vLen).map (Symbol.terminal (N := g.NT)) =
              u₁.map (Symbol.terminal (N := g.NT)) := by
            simpa [vLen, List.map_drop] using hdrop.symm
          have hu_drop : u.drop vLen = u₁ :=
            List.map_injective_iff.mpr (fun _ _ h ↦ Symbol.terminal.inj h) hmap_eq
          calc u = u.take vLen ++ u.drop vLen := (List.take_append_drop _ _).symm
            _ = v ++ u₁ := by rw [hu_drop]
        have hδr_eq : δ ++ r.output = γ ++ v.map Symbol.terminal := by
          have htake := congrArg (List.take (δ ++ r.output).length) hα
          rw [List.take_left, List.take_append, List.take_of_length_le hγ_le] at htake
          simpa [v, vLen, List.map_take] using htake
        obtain ⟨P_δ, Q_goto, hP_δ, hgoto, hclosed⟩ :=
          table.automaton.viable_prefix_nonterminal hmid (δ := δ)
            (rest := u₁.map Symbol.terminal) (B := r.input) rfl
        have hit₀ : LR0Item.rule r [] r.output hr (List.nil_append _) ∈
            table.automaton.items P_δ :=
          hclosed r hr rfl
        obtain ⟨P, hP, _⟩ :=
          table.automaton.advance_rule_item hr hP_δ hit₀ (List.append_nil _)
        have hpath_v : table.automaton.evalPath table.automaton.init
            (liftWord (γ ++ v.map Symbol.terminal)) = some P := by
          rw [← hδr_eq]
          exact hP
        obtain ⟨s_P, hs_P, hshift_steps⟩ :=
          srParseSteps_shift_terminals (u := u₁) (t := t_bot) hs hpath_v
        rw [← hδr_eq] at hs_P
        obtain ⟨P', htopP', hpathP'⟩ := hs_P.exists_head
        rw [hP, Option.some.injEq] at hpathP'
        subst hpathP'
        have hla : nextLookahead u₁ ∈ table.lookahead r P :=
          table.lookahead_complete (rightmostDerives_iff.mpr ⟨t', hmid⟩) hr rfl hP
        rw [liftWord_append] at hs_P
        obtain ⟨hs_drop, _⟩ := hs_P.drop_append
        rw [liftWord_length] at hs_drop
        obtain ⟨R, htopR, hpathR⟩ := hs_drop.exists_head
        rw [hP_δ, Option.some.injEq] at hpathR
        subst hpathR
        have hunread_split : ∃ x inp', u₁.map some ++ [none] = x :: inp' ∧
            x = nextLookahead u₁ := by
          cases u₁ with
          | nil => exact ⟨none, [], rfl, rfl⟩
          | cons a u₁' => exact ⟨some a, u₁'.map some ++ [none], rfl, rfl⟩
        obtain ⟨x, inp', hx_eq, rfl⟩ := hunread_split
        have hred_step : SRParseStep table ⟨s_P, u₁.map some ++ [none], t_bot⟩
            ⟨Q_goto :: s_P.drop r.output.length, u₁.map some ++ [none], r :: t_bot⟩ := by
          rw [hx_eq]
          exact SRParseStep.reduce htopP' hla rfl htopR hgoto
        have hs_next : StackMatches table.automaton (Q_goto :: s_P.drop r.output.length)
            (liftWord (δ ++ [.nonterminal r.input])) := by
          simpa [liftWord_append] using StackMatches.push hs_drop htopR hgoto
        obtain ⟨s_fin, hrest_steps⟩ :=
          ih (t_bot := r :: t_bot) hmid (δ ++ [.nonterminal r.input]) u₁
            (Or.inr ⟨δ, r.input, rfl⟩) rfl (Q_goto :: s_P.drop r.output.length) hs_next
        refine ⟨s_fin, ?_⟩
        rw [hu_eq]
        have hcomb := (hshift_steps.trans
          (Relation.ReflTransGen.single hred_step)).trans hrest_steps
        simpa [List.append_assoc] using hcomb
  obtain ⟨s_fin, hsteps⟩ := hmain (t_bot := []) h [] w (Or.inl rfl) (by simp)
    [table.automaton.init] .base
  exact ⟨s_fin, by simpa using hsteps⟩

/-- Full soundness and completeness of nondeterministic shift-reduce parsing on any valid
LR parsing table: `w` is parsed with production stack `t` iff `t` is a rightmost derivation
of `w` in `g`. -/
theorem srParseAccepts_iff_rightmostDeriv (table : ParsingTable g Q) (w : List T)
    (t : List (ContextFreeRule T g.NT)) :
    SRParseAccepts table w t ↔
      RightmostDeriv g [.nonterminal g.initial] (w.map Symbol.terminal) t :=
  ⟨srParseAccepts_sound, srParseAccepts_complete⟩

/-- Every step of `SRParseStep` only pushes onto `prodStack`, so `prodStack` grows as a suffix. -/
theorem SRParseSteps.exists_prefix_prodStack {table : ParsingTable g Q}
    {c₁ c₂ : SRParseConfig g Q} (h : SRParseSteps table c₁ c₂) :
    ∃ p, c₂.prodStack = p ++ c₁.prodStack := by
  induction h with
  | refl => exact ⟨[], rfl⟩
  | tail _ hstep ih =>
    obtain ⟨p, hp⟩ := ih
    cases hstep with
    | shift _ => exact ⟨p, hp⟩
    | @reduce _ _ _ _ _ _ _ r _ _ _ _ _ _ =>
      exact ⟨r :: p, by simp only [List.cons_append]; exact congrArg (r :: ·) hp⟩

/-- From an empty unread input `[]`, no further shift-reduce step is possible. -/
theorem SRParseSteps.eq_of_unread_nil {table : ParsingTable g Q}
    {s : List Q} {t : List (ContextFreeRule T g.NT)} {c : SRParseConfig g Q}
    (h : SRParseSteps table ⟨s, [], t⟩ c) : c = ⟨s, [], t⟩ := by
  cases h using Relation.ReflTransGen.head_induction_on with
  | refl => rfl
  | head hstep _ => cases hstep

/-- Suffix soundness invariant: if a stack matches `liftWord γ` and shift-reduce parsing finishes
reading `u$` with final production stack `t_fin`, then `t_fin = p ++ t` where `p` is a rightmost
derivation from `[S]` to `γ ++ u.map .terminal`. -/
theorem srParseSteps_suffix_rightmostDeriv {table : ParsingTable g Q}
    {s s_fin : List Q} {γ : List (Symbol T g.NT)} {u : List T}
    {t t_fin : List (ContextFreeRule T g.NT)}
    (hs : StackMatches table.automaton s (liftWord γ))
    (h : SRParseSteps table ⟨s, u.map some ++ [none], t⟩ ⟨s_fin, [], t_fin⟩) :
    ∃ p, t_fin = p ++ t ∧
      RightmostDeriv g [.nonterminal g.initial] (γ ++ u.map Symbol.terminal) p := by
  generalize hc₁ : (⟨s, u.map some ++ [none], t⟩ : SRParseConfig g Q) = c₁ at h
  generalize hc₂ : (⟨s_fin, [], t_fin⟩ : SRParseConfig g Q) = c₂ at h
  induction h using Relation.ReflTransGen.head_induction_on generalizing s γ u t with
  | refl =>
    have hun : u.map some ++ [none] = [] := (SRParseConfig.mk.inj (hc₁.trans hc₂.symm)).2.1
    exact absurd hun (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
  | head hstep hrest ih =>
    cases hstep with
    | @shift P Q' rest x inp t₀ htrans =>
      obtain ⟨rfl, hun, rfl⟩ := SRParseConfig.mk.inj hc₁
      cases u with
      | nil =>
        simp only [List.map_nil, List.nil_append, List.cons.injEq] at hun
        obtain ⟨rfl, rfl⟩ := hun
        have hpath := hs.evalPath_eq_head
        simp only [List.head?_cons] at hpath
        obtain ⟨hγ_eq, _⟩ := table.automaton.step_eof_of_evalPath hpath htrans
        have hγ_init : γ = [.nonterminal g.initial] :=
          liftWord_injective (by simpa using hγ_eq)
        subst hγ_init
        have heq := SRParseSteps.eq_of_unread_nil hrest
        have ht_eq : t_fin = t := (SRParseConfig.mk.inj (hc₂.trans heq)).2.2
        subst ht_eq
        exact ⟨[], rfl, .nil _⟩
      | cons a u' =>
        simp only [List.map_cons, List.cons_append, List.cons.injEq] at hun
        obtain ⟨rfl, rfl⟩ := hun
        have hs' : StackMatches table.automaton (Q' :: P :: rest)
            (liftWord (γ ++ [.terminal a])) := by
          simpa [liftWord_append] using StackMatches.push hs rfl htrans
        obtain ⟨p, hp, hderiv⟩ := ih hs' rfl
        exact ⟨p, hp, by simpa [List.append_assoc] using hderiv⟩
    | @reduce s₀ s' P R Q' x inp r t₀ htop hla hpop htop' hgoto =>
      obtain ⟨rfl, hun, rfl⟩ := SRParseConfig.mk.inj hc₁
      obtain ⟨hr, γ₀, hγ_eq, hdrop_stack, _⟩ :=
        reduce_stack_split hs htop hla hpop htop'
      have hs' : StackMatches table.automaton (Q' :: s')
          (liftWord (γ₀ ++ [.nonterminal r.input])) := by
        simpa [liftWord_append] using StackMatches.push hdrop_stack htop' hgoto
      obtain ⟨p', hp', hderiv'⟩ := ih hs' (by rw [hun])
      refine ⟨p' ++ [r], by simpa [List.append_assoc] using hp', ?_⟩
      rw [hγ_eq]
      have hstep' : RightmostStep r (γ₀ ++ [.nonterminal r.input] ++ u.map Symbol.terminal)
          (γ₀ ++ r.output ++ u.map Symbol.terminal) :=
        rightmostStep_iff.mpr ⟨γ₀, u, rfl, rfl⟩
      exact hderiv'.trans (.cons hr hstep' (.nil _))

/-- Helper: if a shift-reduce execution from `⟨s, u$, t⟩` to `⟨s_fin, [], t_fin⟩` has
`t_fin.length > t.length`, isolate its very first `reduce` step. -/
private theorem srParseSteps_first_reduce {table : ParsingTable g Q}
    {s s_fin : List Q} {γ : List (Symbol T g.NT)} {u : List T}
    {t t_fin : List (ContextFreeRule T g.NT)}
    (hs : StackMatches table.automaton s (liftWord γ))
    (h : SRParseSteps table ⟨s, u.map some ++ [none], t⟩ ⟨s_fin, [], t_fin⟩)
    (hgt : t.length < t_fin.length) :
    ∃ (u' : List T) (γ' : List (Symbol T g.NT)) (r : ContextFreeRule T g.NT)
      (p : List (ContextFreeRule T g.NT)),
      u'.length ≤ u.length ∧
      t_fin = p ++ r :: t ∧
      RightmostDeriv g [.nonterminal g.initial]
        (γ' ++ [.nonterminal r.input] ++ u'.map Symbol.terminal) p := by
  generalize hc₁ : (⟨s, u.map some ++ [none], t⟩ : SRParseConfig g Q) = c₁ at h
  generalize hc₂ : (⟨s_fin, [], t_fin⟩ : SRParseConfig g Q) = c₂ at h
  induction h using Relation.ReflTransGen.head_induction_on generalizing s γ u with
  | refl =>
    have ht_eq : t = t_fin := (SRParseConfig.mk.inj (hc₁.trans hc₂.symm)).2.2
    subst ht_eq
    omega
  | head hstep hrest ih =>
    cases hstep with
    | @shift P Q' rest x inp t₀ htrans =>
      obtain ⟨rfl, hun, rfl⟩ := SRParseConfig.mk.inj hc₁
      cases u with
      | nil =>
        simp only [List.map_nil, List.nil_append, List.cons.injEq] at hun
        obtain ⟨rfl, rfl⟩ := hun
        have heq := SRParseSteps.eq_of_unread_nil hrest
        have ht_eq : t_fin = t := (SRParseConfig.mk.inj (hc₂.trans heq)).2.2
        subst ht_eq
        omega
      | cons a u₁ =>
        simp only [List.map_cons, List.cons_append, List.cons.injEq] at hun
        obtain ⟨rfl, rfl⟩ := hun
        have hs' : StackMatches table.automaton (Q' :: P :: rest)
            (liftWord (γ ++ [.terminal a])) := by
          simpa [liftWord_append] using StackMatches.push hs rfl htrans
        obtain ⟨u', γ', r, p, hle, ht_eq, hderiv⟩ := ih hs' rfl
        exact ⟨u', γ', r, p, Nat.le_trans hle (Nat.le_succ _), ht_eq, hderiv⟩
    | @reduce s₀ s' P R Q' x inp r t₀ htop hla hpop htop' hgoto =>
      obtain ⟨rfl, hun, rfl⟩ := SRParseConfig.mk.inj hc₁
      obtain ⟨_, γ₀, _, hdrop_stack, _⟩ :=
        reduce_stack_split hs htop hla hpop htop'
      have hs' : StackMatches table.automaton (Q' :: s')
          (liftWord (γ₀ ++ [.nonterminal r.input])) := by
        simpa [liftWord_append] using StackMatches.push hdrop_stack htop' hgoto
      rw [← hun] at hrest
      rw [← hc₂] at hrest
      obtain ⟨p, hp, hderiv⟩ := srParseSteps_suffix_rightmostDeriv hs' hrest
      exact ⟨u, γ₀, r, p, Nat.le_refl _, hp, by simpa [List.append_assoc] using hderiv⟩

/-- Any shift/reduce divergence from a reachable configuration yields distinct production stacks
(`arXiv:1902.02439`, key s/r step in proof of Theorem 4.1). -/
theorem srParseSteps_shift_reduce_ne {table : ParsingTable g Q}
    {s s₁ s₂ : List Q} {γ : List (Symbol T g.NT)} {u : List T}
    {t t₁ t₂ : List (ContextFreeRule T g.NT)}
    {P Q₁ R Q₂ : Q} {rest s' : List Q} {x : Option T} {inp : List (Option T)}
    {r : ContextFreeRule T g.NT}
    (hs : StackMatches table.automaton s (liftWord γ))
    (hseq : s = P :: rest)
    (hinp : u.map some ++ [none] = x :: inp)
    (hshift : table.automaton.step P (.terminal x) = some Q₁)
    (hla : x ∈ table.lookahead r P)
    (hpop : s' = s.drop r.output.length)
    (htop' : s'.head? = some R)
    (hgoto : table.automaton.step R (.nonterminal r.input) = some Q₂)
    (hrun₁ : SRParseSteps table ⟨Q₁ :: P :: rest, inp, t⟩ ⟨s₁, [], t₁⟩)
    (hrun₂ : SRParseSteps table ⟨Q₂ :: s', x :: inp, r :: t⟩ ⟨s₂, [], t₂⟩) :
    t₁ ≠ t₂ := by
  intro heq
  cases u with
  | nil =>
    simp only [List.map_nil, List.nil_append, List.cons.injEq] at hinp
    obtain ⟨rfl, rfl⟩ := hinp
    have heq₁ := SRParseSteps.eq_of_unread_nil hrun₁
    have ht₁ : t₁ = t := (SRParseConfig.mk.inj heq₁).2.2
    obtain ⟨p₂, hp₂⟩ := SRParseSteps.exists_prefix_prodStack hrun₂
    have hlen := congrArg List.length (ht₁.symm.trans (heq.trans hp₂))
    simp only [List.length_append, List.length_cons] at hlen
    omega
  | cons a u' =>
    simp only [List.map_cons, List.cons_append, List.cons.injEq] at hinp
    obtain ⟨rfl, rfl⟩ := hinp
    subst hseq
    obtain ⟨_, γ₀, _, hdrop_stack, _⟩ :=
      reduce_stack_split hs rfl hla hpop htop'
    have hs₂' : StackMatches table.automaton (Q₂ :: s')
        (liftWord (γ₀ ++ [.nonterminal r.input])) := by
      simpa [liftWord_append] using StackMatches.push hdrop_stack htop' hgoto
    have hrun₂' : SRParseSteps table ⟨Q₂ :: s', (a :: u').map some ++ [none], r :: t⟩
        ⟨s₂, [], t₂⟩ := by
      simpa using hrun₂
    obtain ⟨p₂, hp₂, hderiv₂⟩ := srParseSteps_suffix_rightmostDeriv hs₂' hrun₂'
    have hgt : t.length < t₁.length := by
      rw [heq, hp₂]
      simp only [List.length_append, List.length_cons]
      omega
    have hs₁' : StackMatches table.automaton (Q₁ :: P :: rest)
        (liftWord (γ ++ [.terminal a])) := by
      simpa [liftWord_append] using StackMatches.push hs rfl hshift
    obtain ⟨u'', γ₁, r₁, p₁, hle, hp₁, hderiv₁⟩ :=
      srParseSteps_first_reduce hs₁' hrun₁ hgt
    have hpeq : p₁ ++ [r₁] = p₂ ++ [r] := by
      have h1 : (p₁ ++ [r₁]) ++ t = (p₂ ++ [r]) ++ t := by
        simpa [List.append_assoc] using hp₁.symm.trans (heq.trans hp₂)
      exact List.append_inj_left' h1 rfl
    have hp_eq : p₁ = p₂ := List.append_inj_left' hpeq (by simp)
    subst hp_eq
    have hderiv₂' : RightmostDeriv g [.nonterminal g.initial]
        (γ₀ ++ [.nonterminal r.input] ++ (a :: u').map Symbol.terminal) p₁ := by
      simpa [List.append_assoc] using hderiv₂
    have hsf_eq := hderiv₁.deterministic hderiv₂'
    obtain ⟨_, _, hu_eq⟩ := eq_of_append_nonterminal_terminal_eq hsf_eq
    have hlen_c := congrArg List.length hu_eq
    simp only [List.length_cons] at hlen_c
    omega

end ParsingTableAndShiftReduce

section CanonicalLR0AndSLR1

variable {T : Type*}

/-- Canonical LR(0) characteristic automaton constructed for any context-free grammar `g`,
with state space `Set (LR0Item g)`. -/
noncomputable def lr0CharacteristicAutomaton (g : ContextFreeGrammar T) :
    CharacteristicAutomaton g (Set (LR0Item g)) where
  step P X := by
    classical
    exact if (lr0Advance g P X).Nonempty then
      some { it | LR0Closure g (lr0Advance g P X) it }
    else none
  init := { it | LR0Closure g {LR0Item.augStart} it }
  final := {LR0Item.augEnd}
  items := id
  items_init := rfl
  items_final := rfl
  step_isSome_iff P X := by
    classical
    split_ifs with h <;> simp [h]
  items_step {P X Q'} hstep := by
    classical
    simp only [id_eq] at hstep ⊢
    split_ifs at hstep with h
    · exact (Option.some.inj hstep).symm
  step_eof_eq_final {P Q'} hstep := by
    classical
    split_ifs at hstep with h
    · obtain rfl := Option.some.inj hstep
      have hadv : lr0Advance g P (.terminal none) = {LR0Item.augEnd} := by
        rcases h with ⟨it₀, hit₀⟩
        have hmid := (mem_lr0Advance_eof_iff.mp hit₀).2
        ext it
        simp [mem_lr0Advance_eof_iff, hmid]
      rw [hadv]
      exact LR0Closure.eq_singleton_augEnd

/-- Canonical LR(0) parsing table for any context-free grammar `g`: every complete item
`r.input → r.output ·` in state `P` reduces on every lookahead `x ∈ T ∪ {$}`. -/
noncomputable def lr0ParsingTable (g : ContextFreeGrammar T) :
    ParsingTable g (Set (LR0Item g)) where
  automaton := lr0CharacteristicAutomaton g
  lookahead r P :=
    { _x | ∃ hr : r ∈ g.rules, LR0Item.rule r r.output [] hr (List.append_nil _) ∈ P }
  lookahead_mem_items hx := hx
  lookahead_complete {δ A u r P} hder hr hin hpath := by
    rcases rightmostDerives_iff.mp hder with ⟨t, ht⟩
    obtain ⟨P_δ, _, hP_δ, _, hclosed⟩ :=
      (lr0CharacteristicAutomaton g).viable_prefix_nonterminal ht
        (δ := δ) (rest := u.map Symbol.terminal) (B := A) rfl
    have hit₀ := hclosed r hr hin
    obtain ⟨P', hP', hit'⟩ :=
      (lr0CharacteristicAutomaton g).advance_rule_item hr hP_δ hit₀ (List.append_nil _)
    rw [hpath, Option.some.injEq] at hP'
    subst hP'
    exact ⟨hr, hit'⟩

/-- The `FOLLOW(A)` set of a nonterminal `A`: lookahead symbols `x ∈ T ∪ {$}` that can
immediately follow `A` in some right sentential form of `g`. -/
def FollowSet (g : ContextFreeGrammar T) (A : g.NT) : Set (Option T) :=
  { x | ∃ (δ : List (Symbol T g.NT)) (u : List T),
      RightmostDerives g [.nonterminal g.initial] (δ ++ [.nonterminal A] ++ u.map Symbol.terminal) ∧
      nextLookahead u = x }

/-- Canonical SLR(1) parsing table for any context-free grammar `g`: a complete item
`A → β ·` in state `P` reduces on `x ∈ FOLLOW(A)`. -/
noncomputable def slr1ParsingTable (g : ContextFreeGrammar T) :
    ParsingTable g (Set (LR0Item g)) where
  automaton := lr0CharacteristicAutomaton g
  lookahead r P :=
    { x | (∃ hr : r ∈ g.rules, LR0Item.rule r r.output [] hr (List.append_nil _) ∈ P) ∧
      x ∈ FollowSet g r.input }
  lookahead_mem_items hx := hx.1
  lookahead_complete {δ A u r P} hder hr hin hpath := by
    refine ⟨?_, ?_⟩
    · exact (lr0ParsingTable g).lookahead_complete hder hr hin hpath
    · subst hin
      exact ⟨δ, u, hder, rfl⟩

end CanonicalLR0AndSLR1

end Papers.arxiv_1902_02439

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

public import Papers.arxiv_1902_02439.Ambiguity
import Mathlib.Tactic.FinCases

/-!
# Worked Example `𝒢₁` and Deterministic Unambiguous Grammar Witness

This module formalizes:

1. The running ambiguous grammar `𝒢₁` (`E → E + E | a`) from Paola Quaglia, *Walking on
   SR-automata to detect grammar ambiguity* (`arXiv:1902.02439`, Figure 1, `main.tex:899-923`,
   and the Section 4 ambiguity-detection walkthrough, `main.tex:1423-1480`), including its exact
   6-state Bison parsing table, its SR-automaton, the s/r conflict on `+` in state `5`, the
   exact `GR`/`VR`/`VQs` validation trace for `a` and `a + a`, and the two accepting executions
   for `a + a + a $` proving `IsAmbiguous g1Grammar` via `isAmbiguous_of_validated_sr`.
2. A concrete non-regular unambiguous grammar `S → a S b | c` with a 7-state deterministic
   LR(0) parsing table, proving `¬ IsAmbiguous unambigGrammar` via
   `not_isAmbiguous_of_isDeterministic`.

## Main definitions

* `Papers.arxiv_1902_02439.G1Term`, `G1NT`, `g1P1`, `g1P2`, `g1Grammar`: grammar `𝒢₁`.
* `Papers.arxiv_1902_02439.g1ParsingTable`: the 6-state Bison parsing table of `𝒢₁` (Fig. 1).
* `Papers.arxiv_1902_02439.UnambigTerm`, `UnambigNT`, `unambigGrammar`,
  `unambigParsingTable`: non-regular unambiguous grammar `S → a S b | c` and its deterministic
  7-state LR(0) parsing table.

## Main results

* `Papers.arxiv_1902_02439.g1_hasSRConflict_5_plus`: s/r conflict on `+` in state `5`.
* `Papers.arxiv_1902_02439.g1_validates_a`, `g1_validates_a_plus_a`,
  `g1_accept_branch₁`, `g1_accept_branch₂`: exact Section 4 validation trace for `𝒢₁`.
* `Papers.arxiv_1902_02439.g1_isAmbiguous`: ambiguity of `𝒢₁` proved via
  `isAmbiguous_of_validated_sr` and Theorem 4.1.
* `Papers.arxiv_1902_02439.unambigParsingTable_isDeterministic`,
  `Papers.arxiv_1902_02439.unambigGrammar_not_isAmbiguous`: deterministic LR table witness
  and unambiguity of `S → a S b | c`.
-/

public section

namespace Papers.arxiv_1902_02439

section ExampleG1

/-- Terminal alphabet `{a, +}` of grammar `𝒢₁` (`main.tex:919-920`). -/
inductive G1Term : Type
  /-- Terminal `a`. -/
  | a
  /-- Terminal `+`. -/
  | plus
  deriving DecidableEq, Repr

/-- Nonterminal alphabet `{E}` of grammar `𝒢₁`. -/
inductive G1NT : Type
  /-- Start nonterminal `E`. -/
  | E
  deriving DecidableEq, Repr

/-- Production `p₁ : E → E + E` of `𝒢₁` (`main.tex:907`). -/
@[expose] def g1P1 : ContextFreeRule G1Term G1NT :=
  ⟨.E, [.nonterminal .E, .terminal .plus, .nonterminal .E]⟩

/-- Production `p₂ : E → a` of `𝒢₁` (`main.tex:908`). -/
@[expose] def g1P2 : ContextFreeRule G1Term G1NT :=
  ⟨.E, [.terminal .a]⟩

/-- Context-free grammar `𝒢₁ = ({E, a, +}, {a, +}, E, {E → E + E, E → a})` (`main.tex:919-920`). -/
abbrev g1Grammar : ContextFreeGrammar G1Term where
  NT := G1NT
  initial := .E
  rules := {g1P1, g1P2}

private theorem g1P1_mem : g1P1 ∈ g1Grammar.rules :=
  Finset.mem_insert_self g1P1 {g1P2}

private theorem g1P2_mem : g1P2 ∈ g1Grammar.rules :=
  Finset.mem_insert_of_mem (Finset.mem_singleton_self g1P2)

private theorem g1_rule_cases {r : ContextFreeRule G1Term G1NT} (hr : r ∈ g1Grammar.rules) :
    r = g1P1 ∨ r = g1P2 :=
  (Finset.mem_insert.mp hr).imp id Finset.mem_singleton.mp

private def g1ItP1_0 : LR0Item g1Grammar :=
  .rule g1P1 [] [.nonterminal .E, .terminal .plus, .nonterminal .E] g1P1_mem rfl

private def g1ItP1_1 : LR0Item g1Grammar :=
  .rule g1P1 [.nonterminal .E] [.terminal .plus, .nonterminal .E] g1P1_mem rfl

private def g1ItP1_2 : LR0Item g1Grammar :=
  .rule g1P1 [.nonterminal .E, .terminal .plus] [.nonterminal .E] g1P1_mem rfl

private def g1ItP1_3 : LR0Item g1Grammar :=
  .rule g1P1 g1P1.output [] g1P1_mem (List.append_nil _)

private def g1ItP2_0 : LR0Item g1Grammar :=
  .rule g1P2 [] [.terminal .a] g1P2_mem rfl

private def g1ItP2_1 : LR0Item g1Grammar :=
  .rule g1P2 g1P2.output [] g1P2_mem (List.append_nil _)

/-- Transition function `τ_c` of the 6-state Bison characteristic automaton of `𝒢₁`
(`main.tex:902-923`, states `0..5` with `P_I = 0` and `P_F = 3`). -/
def g1Step : Fin 6 → AugSym g1Grammar → Option (Fin 6)
  | 0, .terminal (some .a) => some 1
  | 0, .nonterminal .E => some 2
  | 2, .terminal none => some 3
  | 2, .terminal (some .plus) => some 4
  | 4, .terminal (some .a) => some 1
  | 4, .nonterminal .E => some 5
  | 5, .terminal (some .plus) => some 4
  | _, _ => none

/-- LR(0)-item sets of the 6 states of `𝒢₁`'s characteristic automaton. -/
def g1Items : Fin 6 → Set (LR0Item g1Grammar)
  | 0 => {.augStart, g1ItP1_0, g1ItP2_0}
  | 1 => {g1ItP2_1}
  | 2 => {.augMid, g1ItP1_1}
  | 3 => {.augEnd}
  | 4 => {g1ItP1_2, g1ItP1_0, g1ItP2_0}
  | 5 => {g1ItP1_3, g1ItP1_1}

private theorem g1_closure_start :
    { it | LR0Closure g1Grammar {LR0Item.augStart} it } = g1Items 0 := by
  ext it
  constructor
  · intro h
    induction h with
    | base hk => exact Or.inl hk
    | @aug r hr _ _ =>
      rcases g1_rule_cases hr with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    | @step _ _ _ _ _ _ r' hr' _ _ =>
      rcases g1_rule_cases hr' with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact LR0Closure.base rfl
    · exact LR0Closure.aug g1P1_mem rfl (LR0Closure.base rfl)
    · exact LR0Closure.aug g1P2_mem rfl (LR0Closure.base rfl)

private theorem g1_closure_no_nt {S : Set (LR0Item g1Grammar)}
    (hS : ∀ it ∈ S, it = g1ItP2_1 ∨ it = .augMid ∨ it = g1ItP1_1 ∨ it = g1ItP1_3 ∨ it = .augEnd) :
    { it | LR0Closure g1Grammar S it } = S := by
  ext it
  constructor
  · intro h
    induction h with
    | base hk => exact hk
    | aug _ _ _ ih =>
      rcases hS _ ih with h1 | h1 | h1 | h1 | h1 <;> cases h1
    | step _ _ _ ih =>
      rcases hS _ ih with h1 | h1 | h1 | h1 | h1 <;> cases h1
  · exact LR0Closure.base

private theorem g1_closure_p1_2 :
    { it | LR0Closure g1Grammar {g1ItP1_2} it } = g1Items 4 := by
  ext it
  constructor
  · intro h
    induction h with
    | base hk => exact Or.inl hk
    | @aug r hr _ _ =>
      rcases g1_rule_cases hr with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    | @step _ _ _ _ _ _ r' hr' _ _ =>
      rcases g1_rule_cases hr' with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  · have hbase : LR0Closure g1Grammar {g1ItP1_2} g1ItP1_2 := LR0Closure.base rfl
    rintro (rfl | rfl | rfl)
    · exact hbase
    · exact LR0Closure.step g1P1_mem rfl hbase
    · exact LR0Closure.step g1P2_mem rfl hbase

private theorem g1_adv_p1_0 (X : AugSym g1Grammar) [inst : Decidable (X = .nonterminal .E)] :
    lr0Advance g1Grammar {g1ItP1_0} X = if X = .nonterminal .E then {g1ItP1_1} else ∅ :=
  @lr0Advance_singleton_rule_cons _ g1Grammar g1P1 [] (.nonterminal .E)
    [.terminal .plus, .nonterminal .E] g1P1_mem rfl X inst

private theorem g1_adv_p1_1 (X : AugSym g1Grammar)
    [inst : Decidable (X = .terminal (some .plus))] :
    lr0Advance g1Grammar {g1ItP1_1} X = if X = .terminal (some .plus) then {g1ItP1_2} else ∅ :=
  @lr0Advance_singleton_rule_cons _ g1Grammar g1P1 [.nonterminal .E] (.terminal .plus)
    [.nonterminal .E] g1P1_mem rfl X inst

private theorem g1_adv_p1_2 (X : AugSym g1Grammar) [inst : Decidable (X = .nonterminal .E)] :
    lr0Advance g1Grammar {g1ItP1_2} X = if X = .nonterminal .E then {g1ItP1_3} else ∅ :=
  @lr0Advance_singleton_rule_cons _ g1Grammar g1P1 [.nonterminal .E, .terminal .plus]
    (.nonterminal .E) [] g1P1_mem rfl X inst

private theorem g1_adv_p1_3 (X : AugSym g1Grammar) :
    lr0Advance g1Grammar {g1ItP1_3} X = ∅ :=
  lr0Advance_singleton_rule_nil X

private theorem g1_adv_p2_0 (X : AugSym g1Grammar)
    [inst : Decidable (X = .terminal (some .a))] :
    lr0Advance g1Grammar {g1ItP2_0} X = if X = .terminal (some .a) then {g1ItP2_1} else ∅ :=
  @lr0Advance_singleton_rule_cons _ g1Grammar g1P2 [] (.terminal .a) [] g1P2_mem rfl X inst

private theorem g1_advance_eq (P : Fin 6) (X : AugSym g1Grammar) :
    lr0Advance g1Grammar (g1Items P) X =
      match P, X with
      | 0, .terminal (some .a) => {g1ItP2_1}
      | 0, .nonterminal .E => {.augMid, g1ItP1_1}
      | 2, .terminal none => {.augEnd}
      | 2, .terminal (some .plus) => {g1ItP1_2}
      | 4, .terminal (some .a) => {g1ItP2_1}
      | 4, .nonterminal .E => {g1ItP1_3, g1ItP1_1}
      | 5, .terminal (some .plus) => {g1ItP1_2}
      | _, _ => ∅ := by
  classical
  fin_cases P
  · dsimp only [g1Items]
    rw [lr0Advance_insert, lr0Advance_insert, lr0Advance_singleton_augStart,
      g1_adv_p1_0, g1_adv_p2_0]
    rcases X with (⟨⟩ | ⟨sym⟩) | ⟨nt⟩ <;> (try cases sym) <;> (try cases nt)
    all_goals simp [-Set.union_singleton, Set.singleton_union]
  · exact lr0Advance_singleton_rule_nil X
  · dsimp only [g1Items]
    rw [lr0Advance_insert, lr0Advance_singleton_augMid, g1_adv_p1_1]
    rcases X with (⟨⟩ | ⟨sym⟩) | ⟨nt⟩ <;> (try cases sym) <;> (try cases nt)
    all_goals simp
  · exact lr0Advance_singleton_augEnd X
  · dsimp only [g1Items]
    rw [lr0Advance_insert, lr0Advance_insert, g1_adv_p1_2, g1_adv_p1_0, g1_adv_p2_0]
    rcases X with (⟨⟩ | ⟨sym⟩) | ⟨nt⟩ <;> (try cases sym) <;> (try cases nt)
    all_goals simp [-Set.union_singleton, Set.singleton_union]
  · dsimp only [g1Items]
    rw [lr0Advance_insert, g1_adv_p1_3, g1_adv_p1_1]
    rcases X with (⟨⟩ | ⟨sym⟩) | ⟨nt⟩ <;> (try cases sym) <;> (try cases nt)
    all_goals simp

/-- The 6-state characteristic automaton of `𝒢₁` (`arXiv:1902.02439`, Fig. 1). -/
def g1CharacteristicAutomaton : CharacteristicAutomaton g1Grammar (Fin 6) where
  step := g1Step
  init := 0
  final := 3
  items := g1Items
  items_init := g1_closure_start.symm
  items_final := rfl
  step_isSome_iff P X := by
    rw [g1_advance_eq P X]
    fin_cases P <;> rcases X with (⟨⟩ | ⟨sym⟩) | ⟨nt⟩ <;> (try cases sym) <;> (try cases nt)
    all_goals simp [g1Step]
  items_step {P X Q'} hstep := by
    rw [g1_advance_eq P X]
    fin_cases P <;> rcases X with (⟨⟩ | ⟨sym⟩) | ⟨nt⟩ <;> (try cases sym) <;> (try cases nt)
    all_goals simp only [g1Step, reduceCtorEq] at hstep
    all_goals
      cases hstep
      first
      | exact LR0Closure.eq_singleton_augEnd.symm
      | exact g1_closure_p1_2.symm
      | (refine (g1_closure_no_nt ?_).symm; rintro _ rfl; simp)
      | (refine (g1_closure_no_nt ?_).symm; rintro _ (rfl | rfl) <;> simp)
  step_eof_eq_final {P Q'} hstep := by
    fin_cases P <;> simp [g1Step] at hstep
    exact hstep.symm

/-- Lookahead function `ℒ𝒜` of `𝒢₁` à la Bison (`main.tex:909-912`):
state `1` reduces `p₂` on `{+, $}`, and state `5` reduces `p₁` on `{+, $}`. -/
def g1Lookahead (r : ContextFreeRule G1Term G1NT) (P : Fin 6) : Set (Option G1Term) :=
  if (r = g1P2 ∧ P = 1) ∨ (r = g1P1 ∧ P = 5) then {some .plus, none} else ∅

/-- Invariant of all sentential forms derived from `[E]` in `𝒢₁`: every occurrence of `E` is
either at the end of the sentential form or immediately followed by `+`. -/
private def G1NoEBeforeA (α : List (Symbol G1Term G1NT)) : Prop :=
  ∀ i, α[i]? = some (.nonterminal .E) →
    α[i + 1]? = none ∨ α[i + 1]? = some (.terminal .plus)

private theorem g1_noEBeforeA_of_derives {α : List (Symbol G1Term G1NT)}
    {t : List (ContextFreeRule G1Term G1NT)}
    (h : RightmostDeriv g1Grammar [.nonterminal G1NT.E] α t) : G1NoEBeforeA α := by
  induction t using List.reverseRecOn generalizing α with
  | nil =>
    cases h
    intro i hi
    cases i with
    | zero => exact Or.inl rfl
    | succ i' => simp at hi
  | append_singleton t' r ih =>
    obtain ⟨mid, hmid, hlast⟩ := h.split_append
    cases hlast with
    | cons hr hstep hnil =>
      cases hnil
      have hinv := ih hmid
      rcases rightmostStep_iff.mp hstep with ⟨δ, u, rfl, rfl⟩
      have hnext : u = [] ∨ ∃ u', u = .plus :: u' := by
        have hE := hinv δ.length (by
          cases r.input
          rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]
          simp)
        cases u with
        | nil => exact Or.inl rfl
        | cons sym u' =>
          have hget : (δ ++ [Symbol.nonterminal r.input] ++
              (sym :: u').map Symbol.terminal)[δ.length + 1]? = some (.terminal sym) := by
            rw [List.getElem?_append_right (by simp)]
            simp
          rw [hget] at hE
          rcases hE with hnone | hplus
          · cases hnone
          · cases hplus
            exact Or.inr ⟨u', rfl⟩
      rcases g1_rule_cases hr with rfl | rfl
      · intro i hi
        by_cases h1 : i < δ.length
        · have hprev : (δ ++ [Symbol.nonterminal G1NT.E] ++ u.map Symbol.terminal)[i]? =
              some (.nonterminal .E) := by
            rw [List.append_assoc, List.getElem?_append_left h1] at hi ⊢
            exact hi
          have hres := hinv i hprev
          by_cases h2 : i + 1 < δ.length
          · rw [List.append_assoc, List.getElem?_append_left h2] at hres ⊢
            exact hres
          · exfalso
            have heq : i + 1 = δ.length := by omega
            rw [heq, List.append_assoc, List.getElem?_append_right (Nat.le_refl _)] at hres
            simp at hres
        · by_cases h2 : i = δ.length
          · subst h2
            right
            rw [List.append_assoc, List.getElem?_append_right (by omega)]
            have hsub : δ.length + 1 - δ.length = 1 := by omega
            rw [hsub]
            rfl
          · by_cases h3 : i = δ.length + 1
            · subst h3
              rw [List.append_assoc, List.getElem?_append_right (by omega)] at hi
              have hsub : δ.length + 1 - δ.length = 1 := by omega
              rw [hsub] at hi
              simp [g1P1] at hi
            · by_cases h4 : i = δ.length + 2
              · subst h4
                rw [List.getElem?_append_right (by simp [g1P1])]
                have hsub : δ.length + 2 + 1 - (δ ++ g1P1.output).length = 0 := by
                  simp [g1P1]
                rw [hsub]
                rcases hnext with rfl | ⟨u', rfl⟩
                · exact Or.inl rfl
                · exact Or.inr rfl
              · exfalso
                rw [List.getElem?_append_right (by simp [g1P1]; omega), List.getElem?_map] at hi
                cases u[i - (δ ++ g1P1.output).length]? <;> simp at hi
      · intro i hi
        by_cases h1 : i < δ.length
        · have hprev : (δ ++ [Symbol.nonterminal G1NT.E] ++ u.map Symbol.terminal)[i]? =
              some (.nonterminal .E) := by
            rw [List.append_assoc, List.getElem?_append_left h1] at hi ⊢
            exact hi
          have hres := hinv i hprev
          by_cases h2 : i + 1 < δ.length
          · rw [List.append_assoc, List.getElem?_append_left h2] at hres ⊢
            exact hres
          · exfalso
            have heq : i + 1 = δ.length := by omega
            rw [heq, List.append_assoc, List.getElem?_append_right (Nat.le_refl _)] at hres
            simp at hres
        · by_cases h2 : i = δ.length
          · subst h2
            rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _)] at hi
            simp [g1P2] at hi
          · exfalso
            rw [List.getElem?_append_right (by simp [g1P2]; omega), List.getElem?_map] at hi
            cases u[i - (δ ++ g1P2.output).length]? <;> simp at hi

/-- The 6-state Bison LALR(1)/SLR(1) parsing table of `𝒢₁` (`arXiv:1902.02439`, Figure 1). -/
def g1ParsingTable : ParsingTable g1Grammar (Fin 6) where
  automaton := g1CharacteristicAutomaton
  lookahead := g1Lookahead
  lookahead_mem_items {r P x} hx := by
    simp only [g1Lookahead] at hx
    split_ifs at hx with h
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨g1P2_mem, rfl⟩
      · exact ⟨g1P1_mem, Or.inl rfl⟩
    · exact False.elim hx
  lookahead_complete {δ A u r P} hder hr hin hpath := by
    rcases rightmostDerives_iff.mp hder with ⟨t, ht⟩
    have hinv := g1_noEBeforeA_of_derives ht
    cases A
    have hE := hinv δ.length (by
      rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]
      simp)
    have hnext : nextLookahead u ∈ ({some G1Term.plus, none} : Set (Option G1Term)) := by
      cases u with
      | nil => exact Or.inr rfl
      | cons sym u' =>
        have hget : (δ ++ [Symbol.nonterminal G1NT.E] ++
            (sym :: u').map Symbol.terminal)[δ.length + 1]? = some (.terminal sym) := by
          rw [List.getElem?_append_right (by simp)]
          simp
        rw [hget] at hE
        rcases hE with hnone | hplus
        · cases hnone
        · cases hplus
          exact Or.inl rfl
    obtain ⟨P_δ, _, hP_δ, _, hclosed⟩ :=
      g1CharacteristicAutomaton.viable_prefix_nonterminal ht
        (δ := δ) (rest := u.map Symbol.terminal) (B := G1NT.E) rfl
    have hit₀ := hclosed r hr hin
    obtain ⟨P', hP', hit'⟩ :=
      g1CharacteristicAutomaton.advance_rule_item hr hP_δ hit₀ (List.append_nil _)
    rw [hpath, Option.some.injEq] at hP'
    subst hP'
    rcases g1_rule_cases hr with rfl | rfl
    · have hP5 : P = 5 := by
        fin_cases P
        · rcases hit' with h | h | h <;> cases h
        · cases hit'
        · rcases hit' with h | h <;> cases h
        · cases hit'
        · rcases hit' with h | h | h <;> cases h
        · rfl
      subst hP5
      simpa [g1Lookahead] using hnext
    · have hP1 : P = 1 := by
        fin_cases P
        · rcases hit' with h | h | h <;> cases h
        · rfl
        · rcases hit' with h | h <;> cases h
        · cases hit'
        · rcases hit' with h | h | h <;> cases h
        · rcases hit' with h | h <;> cases h
      subst hP1
      simpa [g1Lookahead] using hnext

/-- State `5` of `g1ParsingTable` has an s/r conflict on `+` (`main.tex:1423-1425`). -/
theorem g1_hasSRConflict_5_plus : HasSRConflict g1ParsingTable 5 (some .plus) :=
  (hasSRConflict_iff g1ParsingTable 5 (some .plus)).mpr
    ⟨by rfl, ⟨g1P1, by simp [g1ParsingTable, g1Lookahead]⟩⟩

private theorem g1_tau_shift_0_a :
    g1ParsingTable.toSRAutomaton.tauSR 0 (.concrete (some .a)) = some 1 := by
  rw [ParsingTable.toSRAutomaton_tauSR_concrete]; rfl

private theorem g1_tau_shift_2_plus :
    g1ParsingTable.toSRAutomaton.tauSR 2 (.concrete (some .plus)) = some 4 := by
  rw [ParsingTable.toSRAutomaton_tauSR_concrete]; rfl

private theorem g1_tau_shift_2_eof :
    g1ParsingTable.toSRAutomaton.tauSR 2 (.concrete none) = some 3 := by
  rw [ParsingTable.toSRAutomaton_tauSR_concrete]; rfl

private theorem g1_tau_shift_4_a :
    g1ParsingTable.toSRAutomaton.tauSR 4 (.concrete (some .a)) = some 1 := by
  rw [ParsingTable.toSRAutomaton_tauSR_concrete]; rfl

private theorem g1_tau_shift_5_plus :
    g1ParsingTable.toSRAutomaton.tauSR 5 (.concrete (some .plus)) = some 4 := by
  rw [ParsingTable.toSRAutomaton_tauSR_concrete]; rfl

private theorem g1_tau_red_1_0_p2 (x : Option G1Term) (hx : x = some .plus ∨ x = none) :
    g1ParsingTable.toSRAutomaton.tauSR 1 (.prospective x 0 g1P2) = some 2 := by
  rw [ParsingTable.toSRAutomaton_tauSR_prospective_eq_some_iff]
  refine ⟨by simp [g1ParsingTable, g1Lookahead, hx], ?_, rfl⟩
  rw [CharacteristicAutomaton.mem_opening_iff]
  change g1CharacteristicAutomaton.evalPath 0 (liftWord [.terminal .a]) = some 1
  rw [liftWord_cons, liftWord_nil, liftSym_terminal]
  simp [g1CharacteristicAutomaton, g1Step]

private theorem g1_tau_red_1_4_p2 (x : Option G1Term) (hx : x = some .plus ∨ x = none) :
    g1ParsingTable.toSRAutomaton.tauSR 1 (.prospective x 4 g1P2) = some 5 := by
  rw [ParsingTable.toSRAutomaton_tauSR_prospective_eq_some_iff]
  refine ⟨by simp [g1ParsingTable, g1Lookahead, hx], ?_, rfl⟩
  rw [CharacteristicAutomaton.mem_opening_iff]
  change g1CharacteristicAutomaton.evalPath 4 (liftWord [.terminal .a]) = some 1
  rw [liftWord_cons, liftWord_nil, liftSym_terminal]
  simp [g1CharacteristicAutomaton, g1Step]

private theorem g1_tau_red_5_0_p1 (x : Option G1Term) (hx : x = some .plus ∨ x = none) :
    g1ParsingTable.toSRAutomaton.tauSR 5 (.prospective x 0 g1P1) = some 2 := by
  rw [ParsingTable.toSRAutomaton_tauSR_prospective_eq_some_iff]
  refine ⟨by simp [g1ParsingTable, g1Lookahead, hx], ?_, rfl⟩
  rw [CharacteristicAutomaton.mem_opening_iff]
  change g1CharacteristicAutomaton.evalPath 0
    (liftWord [.nonterminal .E, .terminal .plus, .nonterminal .E]) = some 5
  rw [liftWord_cons, liftWord_cons, liftWord_cons, liftWord_nil,
    liftSym_nonterminal, liftSym_terminal]
  simp [g1CharacteristicAutomaton, g1Step]

private theorem g1_tau_red_5_4_p1 (x : Option G1Term) (hx : x = some .plus ∨ x = none) :
    g1ParsingTable.toSRAutomaton.tauSR 5 (.prospective x 4 g1P1) = some 5 := by
  rw [ParsingTable.toSRAutomaton_tauSR_prospective_eq_some_iff]
  refine ⟨by simp [g1ParsingTable, g1Lookahead, hx], ?_, rfl⟩
  rw [CharacteristicAutomaton.mem_opening_iff]
  change g1CharacteristicAutomaton.evalPath 4
    (liftWord [.nonterminal .E, .terminal .plus, .nonterminal .E]) = some 5
  rw [liftWord_cons, liftWord_cons, liftWord_cons, liftWord_nil,
    liftSym_nonterminal, liftSym_terminal]
  simp [g1CharacteristicAutomaton, g1Step]

/-- Section 4 validation trace (`VR`, `main.tex:1434-1440`): `a` validates to
`⟨ε, [0, 1], a, []⟩` (head-top stack `[1, 0]`). -/
theorem g1_validates_a :
    Validates g1ParsingTable.toSRAutomaton (initConfig g1ParsingTable.toSRAutomaton)
      [some .a] 1 ⟨none, [1, 0], [some .a], []⟩ := by
  have hstep : SRAExecStep g1ParsingTable.toSRAutomaton
      ⟨none, [0], [], []⟩ ⟨none, [1, 0], [some .a], []⟩ :=
    SRAExecStep.shift rfl g1_tau_shift_0_a (Or.inl rfl)
  have hinit : initConfig g1ParsingTable.toSRAutomaton = ⟨none, [0], [], []⟩ := by
    ext <;> simp [g1ParsingTable, g1CharacteristicAutomaton]
  refine validates_iff.mpr ⟨hinit ▸ Relation.ReflTransGen.single hstep, rfl, ?_, rfl⟩
  simp

/-- Section 4 validation trace (`VR`, `main.tex:1441-1447`): `a + a` validates to
`⟨ε, [0, 2, 4, 1], a + a, [p₂]⟩` (head-top stack `[1, 4, 2, 0]`). -/
theorem g1_validates_a_plus_a :
    Validates g1ParsingTable.toSRAutomaton (initConfig g1ParsingTable.toSRAutomaton)
      [some .a, some .plus, some .a] 1
      ⟨none, [1, 4, 2, 0], [some .a, some .plus, some .a], [g1P2]⟩ := by
  have hinit : initConfig g1ParsingTable.toSRAutomaton = ⟨none, [0], [], []⟩ := by
    ext <;> simp [g1ParsingTable, g1CharacteristicAutomaton]
  have s1 : SRAExecStep g1ParsingTable.toSRAutomaton
      ⟨none, [0], [], []⟩ ⟨none, [1, 0], [some .a], []⟩ :=
    SRAExecStep.shift rfl g1_tau_shift_0_a (Or.inl rfl)
  have s2 := SRAExecStep.reduce (S := g1ParsingTable.toSRAutomaton)
    (s := [1, 0]) (w := [some .a]) (t := []) rfl
    (g1_tau_red_1_0_p2 (some .plus) (Or.inl rfl)) rfl rfl (Or.inl rfl)
  have s3 := SRAExecStep.shift (S := g1ParsingTable.toSRAutomaton)
    (s := [2, 0]) (w := [some .a]) (t := [g1P2]) rfl g1_tau_shift_2_plus (Or.inr rfl)
  have s4 := SRAExecStep.shift (S := g1ParsingTable.toSRAutomaton)
    (s := [4, 2, 0]) (w := [some .a, some .plus]) (t := [g1P2]) rfl g1_tau_shift_4_a (Or.inl rfl)
  refine validates_iff.mpr
    ⟨hinit ▸ (((Relation.ReflTransGen.single s1).tail s2).tail s3).tail s4, rfl, ?_, rfl⟩
  simp

/-- First accepting validation of `a$` from the `VQs` shift branch (`main.tex:1455, 1466-1470`):
produces `⟨ε, [0, 2, 3], a + a + a $, [p₂, p₂, p₂, p₁, p₁]⟩` (head-top `[p₁, p₁, p₂, p₂, p₂]`). -/
theorem g1_accept_branch₁ :
    Validates g1ParsingTable.toSRAutomaton
      ⟨none, [4, 5, 4, 2, 0], [some .a, some .plus, some .a, some .plus], [g1P2, g1P2]⟩
      [some .a, none] 3
      ⟨none, [3, 2, 0],
        [some .a, some .plus, some .a, some .plus, some .a, none],
        [g1P1, g1P1, g1P2, g1P2, g1P2]⟩ := by
  have s1 := SRAExecStep.shift (S := g1ParsingTable.toSRAutomaton)
    (s := [4, 5, 4, 2, 0]) (w := [some .a, some .plus, some .a, some .plus]) (t := [g1P2, g1P2])
    rfl g1_tau_shift_4_a (Or.inl rfl)
  have s2 := SRAExecStep.reduce (S := g1ParsingTable.toSRAutomaton)
    (s := [1, 4, 5, 4, 2, 0])
    (w := [some .a, some .plus, some .a, some .plus, some .a]) (t := [g1P2, g1P2])
    rfl (g1_tau_red_1_4_p2 none (Or.inr rfl)) rfl rfl (Or.inl rfl)
  have s3 := SRAExecStep.reduce (S := g1ParsingTable.toSRAutomaton)
    (s := [5, 4, 5, 4, 2, 0])
    (w := [some .a, some .plus, some .a, some .plus, some .a]) (t := [g1P2, g1P2, g1P2])
    rfl (g1_tau_red_5_4_p1 none (Or.inr rfl)) rfl rfl (Or.inr rfl)
  have s4 := SRAExecStep.reduce (S := g1ParsingTable.toSRAutomaton)
    (s := [5, 4, 2, 0])
    (w := [some .a, some .plus, some .a, some .plus, some .a]) (t := [g1P1, g1P2, g1P2, g1P2])
    rfl (g1_tau_red_5_0_p1 none (Or.inr rfl)) rfl rfl (Or.inr rfl)
  have s5 := SRAExecStep.shift (S := g1ParsingTable.toSRAutomaton)
    (s := [2, 0])
    (w := [some .a, some .plus, some .a, some .plus, some .a])
    (t := [g1P1, g1P1, g1P2, g1P2, g1P2])
    rfl g1_tau_shift_2_eof (Or.inr rfl)
  exact validates_iff.mpr
    ⟨((((Relation.ReflTransGen.single s1).tail s2).tail s3).tail s4).tail s5, rfl, rfl, rfl⟩

/-- Second accepting validation of `a$` from the `VQs` reduce branch (`main.tex:1456, 1472-1477`):
produces `⟨ε, [0, 2, 3], a + a + a $, [p₂, p₂, p₁, p₂, p₁]⟩` (head-top `[p₁, p₂, p₁, p₂, p₂]`). -/
theorem g1_accept_branch₂ :
    Validates g1ParsingTable.toSRAutomaton
      ⟨none, [4, 2, 0], [some .a, some .plus, some .a, some .plus], [g1P1, g1P2, g1P2]⟩
      [some .a, none] 3
      ⟨none, [3, 2, 0],
        [some .a, some .plus, some .a, some .plus, some .a, none],
        [g1P1, g1P2, g1P1, g1P2, g1P2]⟩ := by
  have s1 := SRAExecStep.shift (S := g1ParsingTable.toSRAutomaton)
    (s := [4, 2, 0]) (w := [some .a, some .plus, some .a, some .plus])
    (t := [g1P1, g1P2, g1P2])
    rfl g1_tau_shift_4_a (Or.inl rfl)
  have s2 := SRAExecStep.reduce (S := g1ParsingTable.toSRAutomaton)
    (s := [1, 4, 2, 0])
    (w := [some .a, some .plus, some .a, some .plus, some .a]) (t := [g1P1, g1P2, g1P2])
    rfl (g1_tau_red_1_4_p2 none (Or.inr rfl)) rfl rfl (Or.inl rfl)
  have s3 := SRAExecStep.reduce (S := g1ParsingTable.toSRAutomaton)
    (s := [5, 4, 2, 0])
    (w := [some .a, some .plus, some .a, some .plus, some .a]) (t := [g1P2, g1P1, g1P2, g1P2])
    rfl (g1_tau_red_5_0_p1 none (Or.inr rfl)) rfl rfl (Or.inr rfl)
  have s4 := SRAExecStep.shift (S := g1ParsingTable.toSRAutomaton)
    (s := [2, 0])
    (w := [some .a, some .plus, some .a, some .plus, some .a])
    (t := [g1P1, g1P2, g1P1, g1P2, g1P2])
    rfl g1_tau_shift_2_eof (Or.inr rfl)
  exact validates_iff.mpr
    ⟨(((Relation.ReflTransGen.single s1).tail s2).tail s3).tail s4, rfl, rfl, rfl⟩

/-- **Ambiguity of `𝒢₁` (`main.tex:1423-1480`)**: verified by replaying the paper's exact
guessing-and-validation strategy for the s/r conflict on `+` in state `5`, applied via
`isAmbiguous_of_validated_sr` and Theorem 4.1 (`th:ambiguity`). -/
theorem g1_isAmbiguous : IsAmbiguous g1Grammar := by
  have hreach_5 : SRAExecStar g1ParsingTable.toSRAutomaton
      ⟨none, [1, 4, 2, 0], [some .a, some .plus, some .a], [g1P2]⟩
      ⟨some (some .plus), [5, 4, 2, 0], [some .a, some .plus, some .a], [g1P2, g1P2]⟩ :=
    Relation.ReflTransGen.single (SRAExecStep.reduce rfl
      (g1_tau_red_1_4_p2 (some .plus) (Or.inl rfl)) rfl rfl (Or.inl rfl))
  have hconf : StepsInConflict g1ParsingTable
      ⟨some (some .plus), [5, 4, 2, 0], [some .a, some .plus, some .a], [g1P2, g1P2]⟩
      ⟨none, [4, 5, 4, 2, 0], [some .a, some .plus, some .a, some .plus], [g1P2, g1P2]⟩
      ⟨some (some .plus), [2, 0], [some .a, some .plus, some .a], [g1P1, g1P2, g1P2]⟩
      (some .plus) :=
    StepsInConflict.sr
      ((hasConflict_iff g1ParsingTable 5 (some .plus)).mpr (Or.inl g1_hasSRConflict_5_plus))
      rfl g1_tau_shift_5_plus (g1_tau_red_5_0_p1 (some .plus) (Or.inl rfl)) rfl rfl (Or.inr rfl)
  have hext₂ : Validates g1ParsingTable.toSRAutomaton
      ⟨some (some .plus), [2, 0], [some .a, some .plus, some .a], [g1P1, g1P2, g1P2]⟩
      [some .plus] 4
      ⟨none, [4, 2, 0], [some .a, some .plus, some .a, some .plus], [g1P1, g1P2, g1P2]⟩ :=
    validates_iff.mpr
      ⟨Relation.ReflTransGen.single (SRAExecStep.shift rfl g1_tau_shift_2_plus (Or.inr rfl)),
        rfl, rfl, rfl⟩
  exact isAmbiguous_of_validated_sr g1ParsingTable
    (w₁ := [.a, .plus, .a]) (w₂ := [.a]) (a := .plus)
    g1_validates_a_plus_a hreach_5 hconf hext₂ g1_accept_branch₁ g1_accept_branch₂ rfl rfl

end ExampleG1

section UnambiguousWitness

/-- Terminal alphabet `{a, b, c}` for the non-regular unambiguous witness grammar
`S → a S b | c`. -/
inductive UnambigTerm : Type
  /-- Opening terminal `a`. -/
  | a
  /-- Closing terminal `b`. -/
  | b
  /-- Center terminal `c`. -/
  | c
  deriving DecidableEq, Repr

/-- Nonterminal alphabet `{S}` for the unambiguous witness grammar. -/
inductive UnambigNT : Type
  /-- Start nonterminal `S`. -/
  | S
  deriving DecidableEq, Repr

/-- Production `S → a S b`. -/
@[expose] def unambigP1 : ContextFreeRule UnambigTerm UnambigNT :=
  ⟨.S, [.terminal .a, .nonterminal .S, .terminal .b]⟩

/-- Production `S → c`. -/
@[expose] def unambigP2 : ContextFreeRule UnambigTerm UnambigNT :=
  ⟨.S, [.terminal .c]⟩

/-- Non-regular unambiguous context-free grammar `S → a S b | c` generating `{a^n c b^n}`. -/
abbrev unambigGrammar : ContextFreeGrammar UnambigTerm where
  NT := UnambigNT
  initial := .S
  rules := {unambigP1, unambigP2}

private theorem unambigP1_mem : unambigP1 ∈ unambigGrammar.rules :=
  Finset.mem_insert_self unambigP1 {unambigP2}

private theorem unambigP2_mem : unambigP2 ∈ unambigGrammar.rules :=
  Finset.mem_insert_of_mem (Finset.mem_singleton_self unambigP2)

private theorem unambig_rule_cases {r : ContextFreeRule UnambigTerm UnambigNT}
    (hr : r ∈ unambigGrammar.rules) : r = unambigP1 ∨ r = unambigP2 :=
  (Finset.mem_insert.mp hr).imp id Finset.mem_singleton.mp

private def uItP1_0 : LR0Item unambigGrammar :=
  .rule unambigP1 [] [.terminal .a, .nonterminal .S, .terminal .b] unambigP1_mem rfl

private def uItP1_1 : LR0Item unambigGrammar :=
  .rule unambigP1 [.terminal .a] [.nonterminal .S, .terminal .b] unambigP1_mem rfl

private def uItP1_2 : LR0Item unambigGrammar :=
  .rule unambigP1 [.terminal .a, .nonterminal .S] [.terminal .b] unambigP1_mem rfl

private def uItP1_3 : LR0Item unambigGrammar :=
  .rule unambigP1 unambigP1.output [] unambigP1_mem (List.append_nil _)

private def uItP2_0 : LR0Item unambigGrammar :=
  .rule unambigP2 [] [.terminal .c] unambigP2_mem rfl

private def uItP2_1 : LR0Item unambigGrammar :=
  .rule unambigP2 unambigP2.output [] unambigP2_mem (List.append_nil _)

/-- Transition function of the 7-state LR(0) characteristic automaton of `S → a S b | c`. -/
def unambigStep : Fin 7 → AugSym unambigGrammar → Option (Fin 7)
  | 0, .nonterminal .S => some 1
  | 0, .terminal (some .a) => some 2
  | 0, .terminal (some .c) => some 3
  | 1, .terminal none => some 4
  | 2, .nonterminal .S => some 5
  | 2, .terminal (some .a) => some 2
  | 2, .terminal (some .c) => some 3
  | 5, .terminal (some .b) => some 6
  | _, _ => none

/-- LR(0)-item sets of the 7 states of `unambigGrammar`. -/
def unambigItems : Fin 7 → Set (LR0Item unambigGrammar)
  | 0 => {.augStart, uItP1_0, uItP2_0}
  | 1 => {.augMid}
  | 2 => {uItP1_1, uItP1_0, uItP2_0}
  | 3 => {uItP2_1}
  | 4 => {.augEnd}
  | 5 => {uItP1_2}
  | 6 => {uItP1_3}

private theorem unambig_closure_start :
    { it | LR0Closure unambigGrammar {LR0Item.augStart} it } = unambigItems 0 := by
  ext it
  constructor
  · intro h
    induction h with
    | base hk => exact Or.inl hk
    | @aug r hr _ _ =>
      rcases unambig_rule_cases hr with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    | @step _ _ _ _ _ _ r' hr' _ _ =>
      rcases unambig_rule_cases hr' with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact LR0Closure.base rfl
    · exact LR0Closure.aug unambigP1_mem rfl (LR0Closure.base rfl)
    · exact LR0Closure.aug unambigP2_mem rfl (LR0Closure.base rfl)

private theorem unambig_closure_p1_1 :
    { it | LR0Closure unambigGrammar {uItP1_1} it } = unambigItems 2 := by
  ext it
  constructor
  · intro h
    induction h with
    | base hk => exact Or.inl hk
    | @aug r hr _ _ =>
      rcases unambig_rule_cases hr with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    | @step _ _ _ _ _ _ r' hr' _ _ =>
      rcases unambig_rule_cases hr' with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  · have hbase : LR0Closure unambigGrammar {uItP1_1} uItP1_1 := LR0Closure.base rfl
    rintro (rfl | rfl | rfl)
    · exact hbase
    · exact LR0Closure.step unambigP1_mem rfl hbase
    · exact LR0Closure.step unambigP2_mem rfl hbase

private theorem unambig_closure_singleton {it₀ : LR0Item unambigGrammar}
    (hno : it₀ = .augMid ∨ it₀ = uItP2_1 ∨ it₀ = .augEnd ∨ it₀ = uItP1_2 ∨ it₀ = uItP1_3) :
    { it | LR0Closure unambigGrammar {it₀} it } = {it₀} := by
  ext it
  constructor
  · intro h
    induction h with
    | base hk => exact hk
    | aug _ _ _ ih =>
      have h1 : LR0Item.augStart = it₀ := Set.mem_singleton_iff.mp ih
      rcases hno with rfl | rfl | rfl | rfl | rfl <;> cases h1
    | step _ _ _ ih =>
      have h1 : LR0Item.rule _ _ _ _ _ = it₀ := Set.mem_singleton_iff.mp ih
      rcases hno with rfl | rfl | rfl | rfl | rfl <;> cases h1
  · exact LR0Closure.base

private theorem u_adv_p1_0 (X : AugSym unambigGrammar)
    [inst : Decidable (X = .terminal (some .a))] :
    lr0Advance unambigGrammar {uItP1_0} X = if X = .terminal (some .a) then {uItP1_1} else ∅ :=
  @lr0Advance_singleton_rule_cons _ unambigGrammar unambigP1 [] (.terminal .a)
    [.nonterminal .S, .terminal .b] unambigP1_mem rfl X inst

private theorem u_adv_p1_1 (X : AugSym unambigGrammar)
    [inst : Decidable (X = .nonterminal .S)] :
    lr0Advance unambigGrammar {uItP1_1} X = if X = .nonterminal .S then {uItP1_2} else ∅ :=
  @lr0Advance_singleton_rule_cons _ unambigGrammar unambigP1 [.terminal .a] (.nonterminal .S)
    [.terminal .b] unambigP1_mem rfl X inst

private theorem u_adv_p1_2 (X : AugSym unambigGrammar)
    [inst : Decidable (X = .terminal (some .b))] :
    lr0Advance unambigGrammar {uItP1_2} X = if X = .terminal (some .b) then {uItP1_3} else ∅ :=
  @lr0Advance_singleton_rule_cons _ unambigGrammar unambigP1 [.terminal .a, .nonterminal .S]
    (.terminal .b) [] unambigP1_mem rfl X inst

private theorem u_adv_p2_0 (X : AugSym unambigGrammar)
    [inst : Decidable (X = .terminal (some .c))] :
    lr0Advance unambigGrammar {uItP2_0} X = if X = .terminal (some .c) then {uItP2_1} else ∅ :=
  @lr0Advance_singleton_rule_cons _ unambigGrammar unambigP2 [] (.terminal .c) []
    unambigP2_mem rfl X inst

private theorem unambig_advance_eq (P : Fin 7) (X : AugSym unambigGrammar) :
    lr0Advance unambigGrammar (unambigItems P) X =
      match P, X with
      | 0, .nonterminal .S => {.augMid}
      | 0, .terminal (some .a) => {uItP1_1}
      | 0, .terminal (some .c) => {uItP2_1}
      | 1, .terminal none => {.augEnd}
      | 2, .nonterminal .S => {uItP1_2}
      | 2, .terminal (some .a) => {uItP1_1}
      | 2, .terminal (some .c) => {uItP2_1}
      | 5, .terminal (some .b) => {uItP1_3}
      | _, _ => ∅ := by
  classical
  fin_cases P
  · dsimp only [unambigItems]
    rw [lr0Advance_insert, lr0Advance_insert, lr0Advance_singleton_augStart,
      u_adv_p1_0, u_adv_p2_0]
    rcases X with (⟨⟩ | ⟨sym⟩) | ⟨nt⟩ <;> (try cases sym) <;> (try cases nt)
    all_goals simp
  · dsimp only [unambigItems]
    rw [lr0Advance_singleton_augMid]
    rcases X with (⟨⟩ | ⟨sym⟩) | ⟨nt⟩ <;> (try cases sym) <;> (try cases nt)
    all_goals simp
  · dsimp only [unambigItems]
    rw [lr0Advance_insert, lr0Advance_insert, u_adv_p1_1, u_adv_p1_0, u_adv_p2_0]
    rcases X with (⟨⟩ | ⟨sym⟩) | ⟨nt⟩ <;> (try cases sym) <;> (try cases nt)
    all_goals simp
  · exact lr0Advance_singleton_rule_nil X
  · exact lr0Advance_singleton_augEnd X
  · dsimp only [unambigItems]
    rw [u_adv_p1_2]
    rcases X with (⟨⟩ | ⟨sym⟩) | ⟨nt⟩ <;> (try cases sym) <;> (try cases nt)
    all_goals simp
  · exact lr0Advance_singleton_rule_nil X

/-- 7-state LR(0) characteristic automaton for `S → a S b | c`. -/
def unambigCharacteristicAutomaton : CharacteristicAutomaton unambigGrammar (Fin 7) where
  step := unambigStep
  init := 0
  final := 4
  items := unambigItems
  items_init := unambig_closure_start.symm
  items_final := rfl
  step_isSome_iff P X := by
    rw [unambig_advance_eq P X]
    fin_cases P <;> rcases X with (⟨⟩ | ⟨sym⟩) | ⟨nt⟩ <;> (try cases sym) <;> (try cases nt)
    all_goals simp [unambigStep]
  items_step {P X Q'} hstep := by
    rw [unambig_advance_eq P X]
    fin_cases P <;> rcases X with (⟨⟩ | ⟨sym⟩) | ⟨nt⟩ <;> (try cases sym) <;> (try cases nt)
    all_goals simp only [unambigStep, reduceCtorEq] at hstep
    all_goals
      cases hstep
      first
      | exact unambig_closure_p1_1.symm
      | exact (unambig_closure_singleton (by grind)).symm
  step_eof_eq_final {P Q'} hstep := by
    fin_cases P <;> simp [unambigStep] at hstep
    exact hstep.symm

/-- LR(0) lookahead function for `S → a S b | c`: state `3` reduces `S → c` and state `6`
reduces `S → a S b` on all lookaheads. -/
def unambigLookahead (r : ContextFreeRule UnambigTerm UnambigNT) (P : Fin 7) :
    Set (Option UnambigTerm) :=
  if (r = unambigP2 ∧ P = 3) ∨ (r = unambigP1 ∧ P = 6) then Set.univ else ∅

/-- Deterministic 7-state LR(0) parsing table for `S → a S b | c`. -/
def unambigParsingTable : ParsingTable unambigGrammar (Fin 7) where
  automaton := unambigCharacteristicAutomaton
  lookahead := unambigLookahead
  lookahead_mem_items {r P x} hx := by
    simp only [unambigLookahead] at hx
    split_ifs at hx with h
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨unambigP2_mem, rfl⟩
      · exact ⟨unambigP1_mem, rfl⟩
    · exact False.elim hx
  lookahead_complete {δ A u r P} hder hr hin hpath := by
    rcases rightmostDerives_iff.mp hder with ⟨t, ht⟩
    obtain ⟨P_δ, _, hP_δ, _, hclosed⟩ :=
      unambigCharacteristicAutomaton.viable_prefix_nonterminal ht
        (δ := δ) (rest := u.map Symbol.terminal) (B := A) rfl
    have hit₀ := hclosed r hr hin
    obtain ⟨P', hP', hit'⟩ :=
      unambigCharacteristicAutomaton.advance_rule_item hr hP_δ hit₀ (List.append_nil _)
    rw [hpath, Option.some.injEq] at hP'
    subst hP'
    rcases unambig_rule_cases hr with rfl | rfl
    · have hP6 : P = 6 := by
        fin_cases P
        · rcases hit' with h | h | h <;> cases h
        · cases hit'
        · rcases hit' with h | h | h <;> cases h
        · cases hit'
        · cases hit'
        · cases hit'
        · rfl
      subst hP6
      simp [unambigLookahead]
    · have hP3 : P = 3 := by
        fin_cases P
        · rcases hit' with h | h | h <;> cases h
        · cases hit'
        · rcases hit' with h | h | h <;> cases h
        · rfl
        · cases hit'
        · cases hit'
        · cases hit'
      subst hP3
      simp [unambigLookahead]

/-- The 7-state LR(0) parsing table for `S → a S b | c` is deterministic (conflict-free). -/
theorem unambigParsingTable_isDeterministic : IsDeterministic unambigParsingTable := by
  rw [isDeterministic_iff]
  intro P x hconf
  rw [hasConflict_iff, hasSRConflict_iff, hasRRConflict_iff] at hconf
  rcases hconf with ⟨hshift, r, hla⟩ | ⟨r₁, r₂, hne, hla₁, hla₂⟩
  · fin_cases P <;> simp only [unambigParsingTable, unambigLookahead] at hla
    · simp at hla
    · simp at hla
    · simp at hla
    · rcases x with _ | x <;> simp [unambigParsingTable, unambigCharacteristicAutomaton,
        unambigStep] at hshift
    · simp at hla
    · simp at hla
    · rcases x with _ | x <;> simp [unambigParsingTable, unambigCharacteristicAutomaton,
        unambigStep] at hshift
  · fin_cases P <;> simp only [unambigParsingTable, unambigLookahead] at hla₁ hla₂
    · simp at hla₁
    · simp at hla₁
    · simp at hla₁
    · split_ifs at hla₁ with h1
      · split_ifs at hla₂ with h2
        · rcases h1 with ⟨rfl, _⟩ | ⟨_, hne'⟩
          · rcases h2 with ⟨rfl, _⟩ | ⟨_, hne''⟩
            · exact hne rfl
            · exact absurd hne'' (by decide)
          · exact absurd hne' (by decide)
        · exact False.elim hla₂
      · exact False.elim hla₁
    · simp at hla₁
    · simp at hla₁
    · split_ifs at hla₁ with h1
      · split_ifs at hla₂ with h2
        · rcases h1 with ⟨_, hne'⟩ | ⟨rfl, _⟩
          · exact absurd hne' (by decide)
          · rcases h2 with ⟨_, hne''⟩ | ⟨rfl, _⟩
            · exact absurd hne'' (by decide)
            · exact hne rfl
        · exact False.elim hla₂
      · exact False.elim hla₁

/-- Unambiguity of the non-regular context-free grammar `S → a S b | c`, proved via
`not_isAmbiguous_of_isDeterministic`. -/
theorem unambigGrammar_not_isAmbiguous : ¬ IsAmbiguous unambigGrammar :=
  not_isAmbiguous_of_isDeterministic unambigParsingTable unambigParsingTable_isDeterministic

/-- Non-degenerate language membership witness: `a c b ∈ ℒ(𝒮)` for the SR-automaton of
`unambigParsingTable` (via Corollary 3.4). -/
theorem unambig_acb_mem_srLanguage :
    [UnambigTerm.a, .c, .b] ∈ unambigParsingTable.toSRAutomaton.language := by
  rw [corollary_tableAndSR unambigParsingTable, mem_language_iff_exists_rightmostDeriv]
  refine ⟨[unambigP1, unambigP2], ?_⟩
  refine .cons unambigP1_mem (rightmostStep_iff.mpr ⟨[], [], rfl, rfl⟩) ?_
  refine .cons unambigP2_mem (rightmostStep_iff.mpr ⟨[.terminal .a], [.b], rfl, rfl⟩) ?_
  exact .nil _

end UnambiguousWitness

end Papers.arxiv_1902_02439

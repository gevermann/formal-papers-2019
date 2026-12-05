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

public import Mathlib.Computability.ContextFreeGrammar

/-!
# Context-Free Grammar Derivations and Ambiguity

This module formalizes the grammar preliminaries of Paola Quaglia, *Walking on SR-automata to
detect grammar ambiguity* (`arXiv:1902.02439`, Section 2 and Section 4), built directly on
Mathlib's `ContextFreeGrammar`.

## Main definitions

* `Papers.arxiv_1902_02439.AugSym`: symbols of the augmented grammar alphabet `V ∪ {$}`,
  representing `$` as `Symbol.terminal none` and `a ∈ T` as `Symbol.terminal (some a)`.
* `Papers.arxiv_1902_02439.RightmostStep`, `RightmostDeriv`, `RightmostDerives`:
  rightmost derivation steps and production-indexed rightmost derivations.
* `Papers.arxiv_1902_02439.LeftmostStep`, `LeftmostDeriv`:
  leftmost derivation steps and production-indexed leftmost derivations.
* `Papers.arxiv_1902_02439.ParseTree`, `ParseForest`: concrete derivation trees and forests.
* `Papers.arxiv_1902_02439.IsAmbiguous`: a grammar is ambiguous iff some word in its language
  admits two distinct rightmost derivations.

## Main results

* `Papers.arxiv_1902_02439.RightmostDeriv.deterministic`: a production sequence uniquely
  determines the derived sentential form in a rightmost derivation.
* `Papers.arxiv_1902_02439.mem_language_iff_exists_rightmostDeriv`: a word belongs to
  `g.language` iff it has a rightmost derivation from the start symbol.
* `Papers.arxiv_1902_02439.isAmbiguous_iff_parseTree`,
  `Papers.arxiv_1902_02439.isAmbiguous_iff_leftmost`: ambiguity via distinct rightmost
  derivations is equivalent to ambiguity via distinct parse trees or distinct leftmost derivations.
-/

public section

namespace Papers.arxiv_1902_02439

section AugmentedSymbols

variable {T : Type*}

/-- Symbols of the augmented grammar alphabet `V ∪ {$}`, where `none` represents the fresh
endmarker `$` and `some a` represents a terminal `a : T`. -/
abbrev AugSym (g : ContextFreeGrammar T) := Symbol (Option T) g.NT

/-- Embed a grammar symbol of `V` into the augmented alphabet `V ∪ {$}`. -/
@[expose] def liftSym {g : ContextFreeGrammar T} : Symbol T g.NT → AugSym g
  | .terminal a => .terminal (some a)
  | .nonterminal A => .nonterminal A

/-- Embed a sentential form in `V*` into `(V ∪ {$})*`. -/
@[expose] def liftWord {g : ContextFreeGrammar T} (α : List (Symbol T g.NT)) : List (AugSym g) :=
  α.map liftSym

/-- The next lookahead symbol of a remaining terminal word `u ∈ T*` followed by `$`:
`some a` if `u = a :: u'`, and `none` (`$`) if `u = []`. -/
@[expose] def nextLookahead : List T → Option T
  | [] => none
  | a :: _ => some a

@[simp]
theorem liftSym_terminal {g : ContextFreeGrammar T} (a : T) :
    liftSym (g := g) (.terminal a) = .terminal (some a) :=
  rfl

@[simp]
theorem liftSym_nonterminal {g : ContextFreeGrammar T} (A : g.NT) :
    liftSym (g := g) (.nonterminal A) = .nonterminal A :=
  rfl

/-- `liftSym` is injective. -/
theorem liftSym_injective {g : ContextFreeGrammar T} :
    Function.Injective (liftSym (g := g)) := by
  intro x y h
  cases x <;> cases y <;> simp_all [liftSym]

@[simp]
theorem liftSym_ne_eof {g : ContextFreeGrammar T} (s : Symbol T g.NT) :
    liftSym s ≠ .terminal none := by
  cases s <;> simp [liftSym]

@[simp]
theorem liftWord_nil {g : ContextFreeGrammar T} :
    liftWord (g := g) [] = [] :=
  rfl

@[simp]
theorem liftWord_cons {g : ContextFreeGrammar T} (x : Symbol T g.NT) (α : List (Symbol T g.NT)) :
    liftWord (g := g) (x :: α) = liftSym x :: liftWord α :=
  rfl

@[simp]
theorem liftWord_append {g : ContextFreeGrammar T} (α β : List (Symbol T g.NT)) :
    liftWord (g := g) (α ++ β) = liftWord α ++ liftWord β :=
  List.map_append

@[simp]
theorem liftWord_length {g : ContextFreeGrammar T} (α : List (Symbol T g.NT)) :
    (liftWord (g := g) α).length = α.length :=
  List.length_map _

/-- `liftWord` commutes with `List.drop`. -/
theorem liftWord_drop {g : ContextFreeGrammar T} (n : ℕ) (α : List (Symbol T g.NT)) :
    (liftWord (g := g) α).drop n = liftWord (α.drop n) :=
  List.map_drop.symm

/-- `liftWord` is injective. -/
theorem liftWord_injective {g : ContextFreeGrammar T} :
    Function.Injective (liftWord (g := g)) :=
  List.map_injective_iff.mpr liftSym_injective

@[simp]
theorem liftWord_map_terminal {g : ContextFreeGrammar T} (w : List T) :
    liftWord (g := g) (w.map Symbol.terminal) = w.map (fun a ↦ Symbol.terminal (some a)) := by
  simp [liftWord, liftSym]

@[simp]
theorem nextLookahead_nil : nextLookahead ([] : List T) = none :=
  rfl

@[simp]
theorem nextLookahead_cons (a : T) (u : List T) : nextLookahead (a :: u) = some a :=
  rfl

end AugmentedSymbols

section RightmostAndLeftmost

variable {T N : Type*}

/-- A single rightmost derivation step applying rule `r`: `u = δ ++ [A] ++ w` rewrites to
`v = δ ++ r.output ++ w` where `w` consists solely of terminals. -/
def RightmostStep (r : ContextFreeRule T N) (u v : List (Symbol T N)) : Prop :=
  ∃ (δ : List (Symbol T N)) (w : List T),
    u = δ ++ [.nonterminal r.input] ++ w.map Symbol.terminal ∧
    v = δ ++ r.output ++ w.map Symbol.terminal

/-- A single leftmost derivation step applying rule `r`: `u = w ++ [A] ++ δ` rewrites to
`v = w ++ r.output ++ δ` where `w` consists solely of terminals. -/
def LeftmostStep (r : ContextFreeRule T N) (u v : List (Symbol T N)) : Prop :=
  ∃ (w : List T) (δ : List (Symbol T N)),
    u = w.map Symbol.terminal ++ [.nonterminal r.input] ++ δ ∧
    v = w.map Symbol.terminal ++ r.output ++ δ

/-- Characterization of a single rightmost derivation step. -/
theorem rightmostStep_iff {r : ContextFreeRule T N} {u v : List (Symbol T N)} :
    RightmostStep r u v ↔
      ∃ (δ : List (Symbol T N)) (w : List T),
        u = δ ++ [.nonterminal r.input] ++ w.map Symbol.terminal ∧
        v = δ ++ r.output ++ w.map Symbol.terminal :=
  Iff.rfl

/-- Characterization of a single leftmost derivation step. -/
theorem leftmostStep_iff {r : ContextFreeRule T N} {u v : List (Symbol T N)} :
    LeftmostStep r u v ↔
      ∃ (w : List T) (δ : List (Symbol T N)),
        u = w.map Symbol.terminal ++ [.nonterminal r.input] ++ δ ∧
        v = w.map Symbol.terminal ++ r.output ++ δ :=
  Iff.rfl

/-- Uniqueness of the rightmost nonterminal decomposition of a sentential form. -/
theorem eq_of_append_nonterminal_terminal_eq {δ₁ δ₂ : List (Symbol T N)} {A₁ A₂ : N}
    {w₁ w₂ : List T}
    (h : δ₁ ++ [.nonterminal A₁] ++ w₁.map Symbol.terminal =
      δ₂ ++ [.nonterminal A₂] ++ w₂.map Symbol.terminal) :
    δ₁ = δ₂ ∧ A₁ = A₂ ∧ w₁ = w₂ := by
  have hlen_eq : w₁.length = w₂.length := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hlen := congrArg List.length h
      simp only [List.length_append, List.length_singleton, List.length_map] at hlen
      have hget := congrArg (fun l ↦ l[δ₁.length]?) h
      have hL : (δ₁ ++ [.nonterminal A₁] ++ w₁.map Symbol.terminal)[δ₁.length]? =
          some (.nonterminal A₁) := by
        rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]
        simp
      have hge : (δ₂ ++ [Symbol.nonterminal A₂]).length ≤ δ₁.length := by
        simp only [List.length_append, List.length_singleton]
        omega
      have hR : (δ₂ ++ [Symbol.nonterminal A₂] ++ w₂.map Symbol.terminal)[δ₁.length]? =
          (w₂.map Symbol.terminal)[δ₁.length - (δ₂ ++ [Symbol.nonterminal A₂]).length]? :=
        List.getElem?_append_right hge
      rw [hL, hR, List.getElem?_map] at hget
      cases hget2 : w₂[δ₁.length - (δ₂ ++ [Symbol.nonterminal A₂]).length]? <;>
        simp at hget
    · have hlen := congrArg List.length h
      simp only [List.length_append, List.length_singleton, List.length_map] at hlen
      have hget := congrArg (fun l ↦ l[δ₂.length]?) h
      have hR : (δ₂ ++ [Symbol.nonterminal A₂] ++ w₂.map Symbol.terminal)[δ₂.length]? =
          some (Symbol.nonterminal A₂) := by
        rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]
        simp
      have hge : (δ₁ ++ [Symbol.nonterminal A₁]).length ≤ δ₂.length := by
        simp only [List.length_append, List.length_singleton]
        omega
      have hL : (δ₁ ++ [Symbol.nonterminal A₁] ++ w₁.map Symbol.terminal)[δ₂.length]? =
          (w₁.map Symbol.terminal)[δ₂.length - (δ₁ ++ [Symbol.nonterminal A₁]).length]? :=
        List.getElem?_append_right hge
      rw [hL, hR, List.getElem?_map] at hget
      cases hget2 : w₁[δ₂.length - (δ₁ ++ [Symbol.nonterminal A₁]).length]? <;>
        simp at hget
  have hlen_map : (w₁.map (Symbol.terminal (N := N))).length =
      (w₂.map (Symbol.terminal (N := N))).length := by
    simp [hlen_eq]
  have hsuf : w₁.map (Symbol.terminal (N := N)) = w₂.map (Symbol.terminal (N := N)) :=
    List.append_inj_right' h hlen_map
  have hpref : δ₁ ++ [Symbol.nonterminal A₁] = δ₂ ++ [Symbol.nonterminal A₂] :=
    List.append_inj_left' h hlen_map
  have hw : w₁ = w₂ := List.map_injective_iff.mpr (fun _ _ h ↦ Symbol.terminal.inj h) hsuf
  have hδ : δ₁ = δ₂ := List.append_inj_left' hpref (by simp)
  have hA : [Symbol.nonterminal (T := T) A₁] = [Symbol.nonterminal (T := T) A₂] :=
    List.append_inj_right' hpref (by simp)
  exact ⟨hδ, Symbol.nonterminal.inj (List.singleton_injective hA), hw⟩

/-- Uniqueness of the leftmost nonterminal decomposition of a sentential form. -/
theorem eq_of_terminal_nonterminal_append_eq {w₁ w₂ : List T} {A₁ A₂ : N}
    {δ₁ δ₂ : List (Symbol T N)}
    (h : w₁.map Symbol.terminal ++ [.nonterminal A₁] ++ δ₁ =
      w₂.map Symbol.terminal ++ [.nonterminal A₂] ++ δ₂) :
    w₁ = w₂ ∧ A₁ = A₂ ∧ δ₁ = δ₂ := by
  have hrev := congrArg List.reverse h
  simp only [List.reverse_append, List.reverse_singleton, ← List.map_reverse] at hrev
  rw [← List.append_assoc, ← List.append_assoc] at hrev
  have ⟨hδ, hA, hw⟩ := eq_of_append_nonterminal_terminal_eq hrev
  exact ⟨List.reverse_injective hw, hA, List.reverse_injective hδ⟩

/-- A rightmost step is uniquely determined by the rule and starting sentential form. -/
theorem RightmostStep.deterministic {r : ContextFreeRule T N} {u v₁ v₂ : List (Symbol T N)}
    (h₁ : RightmostStep r u v₁) (h₂ : RightmostStep r u v₂) : v₁ = v₂ := by
  rcases h₁ with ⟨δ₁, w₁, hu₁, rfl⟩
  rcases h₂ with ⟨δ₂, w₂, hu₂, rfl⟩
  obtain ⟨rfl, -, rfl⟩ := eq_of_append_nonterminal_terminal_eq (hu₁.symm.trans hu₂)
  rfl

/-- A leftmost step is uniquely determined by the rule and starting sentential form. -/
theorem LeftmostStep.deterministic {r : ContextFreeRule T N} {u v₁ v₂ : List (Symbol T N)}
    (h₁ : LeftmostStep r u v₁) (h₂ : LeftmostStep r u v₂) : v₁ = v₂ := by
  rcases h₁ with ⟨w₁, δ₁, hu₁, rfl⟩
  rcases h₂ with ⟨w₂, δ₂, hu₂, rfl⟩
  obtain ⟨rfl, -, rfl⟩ := eq_of_terminal_nonterminal_append_eq (hu₁.symm.trans hu₂)
  rfl

/-- Every rightmost step is a context-free rewrite step. -/
theorem RightmostStep.rewrites {r : ContextFreeRule T N} {u v : List (Symbol T N)}
    (h : RightmostStep r u v) : r.Rewrites u v := by
  rcases h with ⟨δ, w, rfl, rfl⟩
  exact ContextFreeRule.rewrites_of_exists_parts r δ (w.map Symbol.terminal)

/-- Every leftmost step is a context-free rewrite step. -/
theorem LeftmostStep.rewrites {r : ContextFreeRule T N} {u v : List (Symbol T N)}
    (h : LeftmostStep r u v) : r.Rewrites u v := by
  rcases h with ⟨w, δ, rfl, rfl⟩
  exact ContextFreeRule.rewrites_of_exists_parts r (w.map Symbol.terminal) δ

/-- Prepending any prefix preserves a rightmost step. -/
theorem RightmostStep.append_left {r : ContextFreeRule T N} {u v : List (Symbol T N)}
    (h : RightmostStep r u v) (p : List (Symbol T N)) :
    RightmostStep r (p ++ u) (p ++ v) := by
  rcases h with ⟨δ, w, rfl, rfl⟩
  exact ⟨p ++ δ, w, by simp [List.append_assoc], by simp [List.append_assoc]⟩

/-- Appending terminals on the right preserves a rightmost step. -/
theorem RightmostStep.append_right_terminal {r : ContextFreeRule T N} {u v : List (Symbol T N)}
    (h : RightmostStep r u v) (w' : List T) :
    RightmostStep r (u ++ w'.map Symbol.terminal) (v ++ w'.map Symbol.terminal) := by
  rcases h with ⟨δ, w, rfl, rfl⟩
  refine ⟨δ, w ++ w', ?_, ?_⟩ <;> simp [List.append_assoc]

/-- Appending any suffix preserves a leftmost step. -/
theorem LeftmostStep.append_right {r : ContextFreeRule T N} {u v : List (Symbol T N)}
    (h : LeftmostStep r u v) (q : List (Symbol T N)) :
    LeftmostStep r (u ++ q) (v ++ q) := by
  rcases h with ⟨w, δ, rfl, rfl⟩
  exact ⟨w, δ ++ q, by simp [List.append_assoc], by simp [List.append_assoc]⟩

/-- Prepending terminals on the left preserves a leftmost step. -/
theorem LeftmostStep.append_left_terminal {r : ContextFreeRule T N} {u v : List (Symbol T N)}
    (h : LeftmostStep r u v) (w' : List T) :
    LeftmostStep r (w'.map Symbol.terminal ++ u) (w'.map Symbol.terminal ++ v) := by
  rcases h with ⟨w, δ, rfl, rfl⟩
  refine ⟨w' ++ w, δ, ?_, ?_⟩ <;> simp [List.append_assoc]

/-- Rightmost derivation indexed by its sequence of productions (from start to target). -/
inductive RightmostDeriv (g : ContextFreeGrammar T) :
    List (Symbol T g.NT) → List (Symbol T g.NT) → List (ContextFreeRule T g.NT) → Prop
  /-- Zero-step derivation. -/
  | nil (u : List (Symbol T g.NT)) : RightmostDeriv g u u []
  /-- One rightmost step followed by a remaining rightmost derivation. -/
  | cons {r : ContextFreeRule T g.NT} {u v w : List (Symbol T g.NT)}
      {t : List (ContextFreeRule T g.NT)}
      (hr : r ∈ g.rules) (hstep : RightmostStep r u v) (hrest : RightmostDeriv g v w t) :
      RightmostDeriv g u w (r :: t)

/-- Unindexed rightmost derivability `u ⇒_rm* v`. -/
def RightmostDerives (g : ContextFreeGrammar T) (u v : List (Symbol T g.NT)) : Prop :=
  ∃ t, RightmostDeriv g u v t

/-- Characterization of unindexed rightmost derivability. -/
theorem rightmostDerives_iff {g : ContextFreeGrammar T} {u v : List (Symbol T g.NT)} :
    RightmostDerives g u v ↔ ∃ t, RightmostDeriv g u v t :=
  Iff.rfl

/-- Leftmost derivation indexed by its sequence of productions (from start to target). -/
inductive LeftmostDeriv (g : ContextFreeGrammar T) :
    List (Symbol T g.NT) → List (Symbol T g.NT) → List (ContextFreeRule T g.NT) → Prop
  /-- Zero-step derivation. -/
  | nil (u : List (Symbol T g.NT)) : LeftmostDeriv g u u []
  /-- One leftmost step followed by a remaining leftmost derivation. -/
  | cons {r : ContextFreeRule T g.NT} {u v w : List (Symbol T g.NT)}
      {t : List (ContextFreeRule T g.NT)}
      (hr : r ∈ g.rules) (hstep : LeftmostStep r u v) (hrest : LeftmostDeriv g v w t) :
      LeftmostDeriv g u w (r :: t)

variable {g : ContextFreeGrammar T}

/-- A rightmost derivation from `u` with production list `t` uniquely determines its result. -/
theorem RightmostDeriv.deterministic {u v₁ v₂ : List (Symbol T g.NT)}
    {t : List (ContextFreeRule T g.NT)}
    (h₁ : RightmostDeriv g u v₁ t) (h₂ : RightmostDeriv g u v₂ t) : v₁ = v₂ := by
  induction h₁ generalizing v₂ with
  | nil =>
    cases h₂
    rfl
  | cons hr hstep hrest ih =>
    cases h₂ with
    | cons _ hstep₂ hrest₂ =>
      obtain rfl := hstep.deterministic hstep₂
      exact ih hrest₂

/-- A leftmost derivation from `u` with production list `t` uniquely determines its result. -/
theorem LeftmostDeriv.deterministic {u v₁ v₂ : List (Symbol T g.NT)}
    {t : List (ContextFreeRule T g.NT)}
    (h₁ : LeftmostDeriv g u v₁ t) (h₂ : LeftmostDeriv g u v₂ t) : v₁ = v₂ := by
  induction h₁ generalizing v₂ with
  | nil =>
    cases h₂
    rfl
  | cons hr hstep hrest ih =>
    cases h₂ with
    | cons _ hstep₂ hrest₂ =>
      obtain rfl := hstep.deterministic hstep₂
      exact ih hrest₂

/-- Transitivity (concatenation) of production-indexed rightmost derivations. -/
theorem RightmostDeriv.trans {u v w : List (Symbol T g.NT)}
    {t₁ t₂ : List (ContextFreeRule T g.NT)}
    (h₁ : RightmostDeriv g u v t₁) (h₂ : RightmostDeriv g v w t₂) :
    RightmostDeriv g u w (t₁ ++ t₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons hr hstep _ ih => exact .cons hr hstep (ih h₂)

/-- Splitting a rightmost derivation at an append boundary of its production list. -/
theorem RightmostDeriv.split_append {u w : List (Symbol T g.NT)}
    {t₁ t₂ : List (ContextFreeRule T g.NT)}
    (h : RightmostDeriv g u w (t₁ ++ t₂)) :
    ∃ v, RightmostDeriv g u v t₁ ∧ RightmostDeriv g v w t₂ := by
  induction t₁ generalizing u with
  | nil => exact ⟨u, .nil u, h⟩
  | cons r t₁ ih =>
    cases h with
    | cons hr hstep hrest =>
      obtain ⟨v, hv₁, hv₂⟩ := ih hrest
      exact ⟨v, .cons hr hstep hv₁, hv₂⟩

/-- Every rightmost derivation is a Mathlib `ContextFreeGrammar.Derives`. -/
theorem RightmostDeriv.derives {u v : List (Symbol T g.NT)} {t : List (ContextFreeRule T g.NT)}
    (h : RightmostDeriv g u v t) : g.Derives u v := by
  induction h with
  | nil => exact .refl _
  | cons hr hstep _ ih =>
    exact ContextFreeGrammar.Produces.trans_derives ⟨_, hr, hstep.rewrites⟩ ih

/-- Every leftmost derivation is a Mathlib `ContextFreeGrammar.Derives`. -/
theorem LeftmostDeriv.derives {u v : List (Symbol T g.NT)} {t : List (ContextFreeRule T g.NT)}
    (h : LeftmostDeriv g u v t) : g.Derives u v := by
  induction h with
  | nil => exact .refl _
  | cons hr hstep _ ih =>
    exact ContextFreeGrammar.Produces.trans_derives ⟨_, hr, hstep.rewrites⟩ ih

/-- Prepending any prefix preserves a rightmost derivation. -/
theorem RightmostDeriv.append_left {u v : List (Symbol T g.NT)} {t : List (ContextFreeRule T g.NT)}
    (h : RightmostDeriv g u v t) (p : List (Symbol T g.NT)) :
    RightmostDeriv g (p ++ u) (p ++ v) t := by
  induction h with
  | nil => exact .nil _
  | cons hr hstep _ ih => exact .cons hr (hstep.append_left p) ih

/-- Appending terminals on the right preserves a rightmost derivation. -/
theorem RightmostDeriv.append_right_terminal {u v : List (Symbol T g.NT)}
    {t : List (ContextFreeRule T g.NT)}
    (h : RightmostDeriv g u v t) (w' : List T) :
    RightmostDeriv g (u ++ w'.map Symbol.terminal) (v ++ w'.map Symbol.terminal) t := by
  induction h with
  | nil => exact .nil _
  | cons hr hstep _ ih => exact .cons hr (hstep.append_right_terminal w') ih

/-- Transitivity of production-indexed leftmost derivations. -/
theorem LeftmostDeriv.trans {u v w : List (Symbol T g.NT)}
    {t₁ t₂ : List (ContextFreeRule T g.NT)}
    (h₁ : LeftmostDeriv g u v t₁) (h₂ : LeftmostDeriv g v w t₂) :
    LeftmostDeriv g u w (t₁ ++ t₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons hr hstep _ ih => exact .cons hr hstep (ih h₂)

/-- Appending any suffix preserves a leftmost derivation. -/
theorem LeftmostDeriv.append_right {u v : List (Symbol T g.NT)} {t : List (ContextFreeRule T g.NT)}
    (h : LeftmostDeriv g u v t) (q : List (Symbol T g.NT)) :
    LeftmostDeriv g (u ++ q) (v ++ q) t := by
  induction h with
  | nil => exact .nil _
  | cons hr hstep _ ih => exact .cons hr (hstep.append_right q) ih

/-- Prepending terminals on the left preserves a leftmost derivation. -/
theorem LeftmostDeriv.append_left_terminal {u v : List (Symbol T g.NT)}
    {t : List (ContextFreeRule T g.NT)}
    (h : LeftmostDeriv g u v t) (w' : List T) :
    LeftmostDeriv g (w'.map Symbol.terminal ++ u) (w'.map Symbol.terminal ++ v) t := by
  induction h with
  | nil => exact .nil _
  | cons hr hstep _ ih => exact .cons hr (hstep.append_left_terminal w') ih

/-- A grammar is ambiguous iff there exists a terminal word with two distinct rightmost
derivations from the start symbol (`arXiv:1902.02439`, Section 4). -/
def IsAmbiguous (g : ContextFreeGrammar T) : Prop :=
  ∃ (w : List T) (t₁ t₂ : List (ContextFreeRule T g.NT)),
    t₁ ≠ t₂ ∧
    RightmostDeriv g [.nonterminal g.initial] (w.map Symbol.terminal) t₁ ∧
    RightmostDeriv g [.nonterminal g.initial] (w.map Symbol.terminal) t₂

/-- Characterization of `IsAmbiguous`. -/
theorem isAmbiguous_iff (g : ContextFreeGrammar T) :
    IsAmbiguous g ↔
      ∃ (w : List T) (t₁ t₂ : List (ContextFreeRule T g.NT)),
        t₁ ≠ t₂ ∧
        RightmostDeriv g [.nonterminal g.initial] (w.map Symbol.terminal) t₁ ∧
        RightmostDeriv g [.nonterminal g.initial] (w.map Symbol.terminal) t₂ :=
  Iff.rfl

end RightmostAndLeftmost

section ParseTrees

variable {T : Type*}

mutual
  /-- Concrete derivation tree rooted at a symbol `s` of `g`. -/
  inductive ParseTree (g : ContextFreeGrammar T) : Symbol T g.NT → Type _
    /-- Leaf carrying a terminal symbol `a`. -/
    | leaf (a : T) : ParseTree g (.terminal a)
    /-- Internal node applying production `r ∈ g.rules` to a forest matching `r.output`. -/
    | node (r : ContextFreeRule T g.NT) (hr : r ∈ g.rules)
        (children : ParseForest g r.output) :
        ParseTree g (.nonterminal r.input)

  /-- Concrete derivation forest matching a sentential form `α` of `g`. -/
  inductive ParseForest (g : ContextFreeGrammar T) : List (Symbol T g.NT) → Type _
    /-- Empty forest for `[]`. -/
    | nil : ParseForest g []
    /-- Consing a tree onto a forest. -/
    | cons {s : Symbol T g.NT} {α : List (Symbol T g.NT)}
        (hd : ParseTree g s) (tl : ParseForest g α) :
        ParseForest g (s :: α)
end

variable {g : ContextFreeGrammar T}

mutual
  /-- Terminal frontier (yield) of a parse tree. -/
  def ParseTree.yield : {s : Symbol T g.NT} → ParseTree g s → List T
    | _, .leaf a => [a]
    | _, .node _ _ children => children.yield

  /-- Terminal frontier (yield) of a parse forest. -/
  def ParseForest.yield : {α : List (Symbol T g.NT)} → ParseForest g α → List T
    | _, .nil => []
    | _, .cons hd tl => hd.yield ++ tl.yield
end

mutual
  /-- Rightmost production sequence (reverse post-order traversal) of a parse tree. -/
  def ParseTree.rightmostProds : {s : Symbol T g.NT} → ParseTree g s →
      List (ContextFreeRule T g.NT)
    | _, .leaf _ => []
    | _, .node r _ children => r :: children.rightmostProds

  /-- Rightmost production sequence of a parse forest (right-to-left over children). -/
  def ParseForest.rightmostProds : {α : List (Symbol T g.NT)} → ParseForest g α →
      List (ContextFreeRule T g.NT)
    | _, .nil => []
    | _, .cons hd tl => tl.rightmostProds ++ hd.rightmostProds
end

mutual
  /-- Leftmost production sequence (pre-order traversal) of a parse tree. -/
  def ParseTree.leftmostProds : {s : Symbol T g.NT} → ParseTree g s →
      List (ContextFreeRule T g.NT)
    | _, .leaf _ => []
    | _, .node r _ children => r :: children.leftmostProds

  /-- Leftmost production sequence of a parse forest (left-to-right over children). -/
  def ParseForest.leftmostProds : {α : List (Symbol T g.NT)} → ParseForest g α →
      List (ContextFreeRule T g.NT)
    | _, .nil => []
    | _, .cons hd tl => hd.leftmostProds ++ tl.leftmostProds
end

/-- Concatenate two parse forests. -/
def ParseForest.append {α β : List (Symbol T g.NT)}
    (f₁ : ParseForest g α) (f₂ : ParseForest g β) : ParseForest g (α ++ β) :=
  match f₁ with
  | .nil => f₂
  | .cons hd tl => .cons hd (tl.append f₂)

/-- Split a parse forest along an append decomposition of its root sentential form. -/
def ParseForest.split : {α β : List (Symbol T g.NT)} → ParseForest g (α ++ β) →
    ParseForest g α × ParseForest g β
  | [], _, f => (.nil, f)
  | _ :: _, _, .cons hd tl =>
      let (f₁, f₂) := tl.split
      (.cons hd f₁, f₂)

/-- Canonical leaf-only forest for a terminal string. -/
def ParseForest.ofTerminals : (w : List T) → ParseForest g (w.map Symbol.terminal)
  | [] => .nil
  | a :: w => .cons (.leaf a) (ofTerminals w)

@[simp]
theorem ParseForest.yield_append : {α β : List (Symbol T g.NT)} →
    (f₁ : ParseForest g α) → (f₂ : ParseForest g β) →
    (f₁.append f₂).yield = f₁.yield ++ f₂.yield
  | _, _, .nil, _ => rfl
  | _, _, .cons hd tl, f₂ => by
      simp [ParseForest.append, ParseForest.yield, yield_append tl f₂, List.append_assoc]

@[simp]
theorem ParseForest.rightmostProds_append : {α β : List (Symbol T g.NT)} →
    (f₁ : ParseForest g α) → (f₂ : ParseForest g β) →
    (f₁.append f₂).rightmostProds = f₂.rightmostProds ++ f₁.rightmostProds
  | _, _, .nil, _ => by simp [ParseForest.append, ParseForest.rightmostProds]
  | _, _, .cons hd tl, f₂ => by
      simp [ParseForest.append, ParseForest.rightmostProds, rightmostProds_append tl f₂,
        List.append_assoc]

@[simp]
theorem ParseForest.leftmostProds_append : {α β : List (Symbol T g.NT)} →
    (f₁ : ParseForest g α) → (f₂ : ParseForest g β) →
    (f₁.append f₂).leftmostProds = f₁.leftmostProds ++ f₂.leftmostProds
  | _, _, .nil, _ => rfl
  | _, _, .cons hd tl, f₂ => by
      simp [ParseForest.append, ParseForest.leftmostProds, leftmostProds_append tl f₂,
        List.append_assoc]

@[simp]
theorem ParseForest.append_split {α β : List (Symbol T g.NT)} (f : ParseForest g (α ++ β)) :
    f.split.1.append f.split.2 = f := by
  induction α with
  | nil => rfl
  | cons x α ih =>
    cases f with
    | cons hd tl => simp [ParseForest.split, ParseForest.append, ih tl]

@[simp]
theorem ParseForest.yield_ofTerminals (w : List T) :
    (ParseForest.ofTerminals (g := g) w).yield = w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [ParseForest.ofTerminals, ParseForest.yield, ParseTree.yield, ih]

@[simp]
theorem ParseForest.rightmostProds_ofTerminals (w : List T) :
    (ParseForest.ofTerminals (g := g) w).rightmostProds = [] := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp [ParseForest.ofTerminals, ParseForest.rightmostProds, ParseTree.rightmostProds, ih]

@[simp]
theorem ParseForest.leftmostProds_ofTerminals (w : List T) :
    (ParseForest.ofTerminals (g := g) w).leftmostProds = [] := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp [ParseForest.ofTerminals, ParseForest.leftmostProds, ParseTree.leftmostProds, ih]

theorem ParseForest.eq_ofTerminals {w : List T} (f : ParseForest g (w.map Symbol.terminal)) :
    f = ParseForest.ofTerminals w := by
  induction w with
  | nil =>
    cases f
    rfl
  | cons a w ih =>
    cases f with
    | cons hd tl =>
      cases hd
      simp [ParseForest.ofTerminals, ih tl]

mutual
  /-- Every parse tree induces a valid rightmost derivation of its yield. -/
  theorem ParseTree.rightmostDeriv : {s : Symbol T g.NT} → (pt : ParseTree g s) →
      RightmostDeriv g [s] (pt.yield.map Symbol.terminal) pt.rightmostProds
    | _, .leaf a => .nil [.terminal a]
    | _, .node r hr children =>
        .cons hr ⟨[], [], by simp, by simp⟩ children.rightmostDeriv

  /-- Every parse forest induces a valid rightmost derivation of its yield. -/
  theorem ParseForest.rightmostDeriv : {α : List (Symbol T g.NT)} → (pf : ParseForest g α) →
      RightmostDeriv g α (pf.yield.map Symbol.terminal) pf.rightmostProds
    | _, .nil => .nil []
    | _, .cons (s := s) (α := α) hd tl => by
        have h1 : RightmostDeriv g (s :: α) ([s] ++ tl.yield.map Symbol.terminal)
            tl.rightmostProds := by
          simpa using tl.rightmostDeriv.append_left [s]
        have h2 : RightmostDeriv g ([s] ++ tl.yield.map Symbol.terminal)
            (hd.yield.map Symbol.terminal ++ tl.yield.map Symbol.terminal)
            hd.rightmostProds :=
          hd.rightmostDeriv.append_right_terminal tl.yield
        simpa [ParseForest.rightmostProds, ParseForest.yield, List.map_append] using h1.trans h2
end

mutual
  /-- Every parse tree induces a valid leftmost derivation of its yield. -/
  theorem ParseTree.leftmostDeriv : {s : Symbol T g.NT} → (pt : ParseTree g s) →
      LeftmostDeriv g [s] (pt.yield.map Symbol.terminal) pt.leftmostProds
    | _, .leaf a => .nil [.terminal a]
    | _, .node r hr children =>
        .cons hr ⟨[], [], by simp, by simp⟩ children.leftmostDeriv

  /-- Every parse forest induces a valid leftmost derivation of its yield. -/
  theorem ParseForest.leftmostDeriv : {α : List (Symbol T g.NT)} → (pf : ParseForest g α) →
      LeftmostDeriv g α (pf.yield.map Symbol.terminal) pf.leftmostProds
    | _, .nil => .nil []
    | _, .cons (s := s) (α := α) hd tl => by
        have hhd : LeftmostDeriv g (s :: α) (hd.yield.map Symbol.terminal ++ α)
            hd.leftmostProds := by
          simpa using hd.leftmostDeriv.append_right α
        have htl : LeftmostDeriv g (hd.yield.map Symbol.terminal ++ α)
            (hd.yield.map Symbol.terminal ++ tl.yield.map Symbol.terminal)
            tl.leftmostProds :=
          tl.leftmostDeriv.append_left_terminal hd.yield
        simpa [ParseForest.leftmostProds, ParseForest.yield, List.map_append] using hhd.trans htl
end

mutual
  private theorem parseTree_rightmostProds_append_inj :
      {s₁ s₂ : Symbol T g.NT} → (hs : s₁ = s₂) →
      {pt₁ : ParseTree g s₁} → {pt₂ : ParseTree g s₂} →
      {rest₁ rest₂ : List (ContextFreeRule T g.NT)} →
      pt₁.rightmostProds ++ rest₁ = pt₂.rightmostProds ++ rest₂ →
      HEq pt₁ pt₂ ∧ rest₁ = rest₂
    | _, _, hs, .leaf _, .leaf _, _, _, h => by
        cases hs
        exact ⟨HEq.rfl, h⟩
    | _, _, hs, .leaf _, .node _ _ _, _, _, _ => by cases hs
    | _, _, hs, .node _ _ _, .leaf _, _, _, _ => by cases hs
    | _, _, _, .node r₁ _ c₁, .node r₂ _ c₂, _, _, h => by
        simp only [ParseTree.rightmostProds, List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, hrest⟩ := h
        obtain ⟨rfl, rfl⟩ := parseForest_rightmostProds_append_inj hrest
        exact ⟨HEq.rfl, rfl⟩

  private theorem parseForest_rightmostProds_append_inj :
      {α : List (Symbol T g.NT)} → {pf₁ pf₂ : ParseForest g α} →
      {rest₁ rest₂ : List (ContextFreeRule T g.NT)} →
      pf₁.rightmostProds ++ rest₁ = pf₂.rightmostProds ++ rest₂ →
      pf₁ = pf₂ ∧ rest₁ = rest₂
    | _, .nil, .nil, _, _, h => ⟨rfl, h⟩
    | _, .cons hd₁ tl₁, .cons hd₂ tl₂, _, _, h => by
        simp only [ParseForest.rightmostProds, List.append_assoc] at h
        obtain ⟨rfl, hhd⟩ := parseForest_rightmostProds_append_inj h
        obtain ⟨hhdeq, rfl⟩ := parseTree_rightmostProds_append_inj rfl hhd
        cases eq_of_heq hhdeq
        exact ⟨rfl, rfl⟩
end

mutual
  private theorem parseTree_leftmostProds_append_inj :
      {s₁ s₂ : Symbol T g.NT} → (hs : s₁ = s₂) →
      {pt₁ : ParseTree g s₁} → {pt₂ : ParseTree g s₂} →
      {rest₁ rest₂ : List (ContextFreeRule T g.NT)} →
      pt₁.leftmostProds ++ rest₁ = pt₂.leftmostProds ++ rest₂ →
      HEq pt₁ pt₂ ∧ rest₁ = rest₂
    | _, _, hs, .leaf _, .leaf _, _, _, h => by
        cases hs
        exact ⟨HEq.rfl, h⟩
    | _, _, hs, .leaf _, .node _ _ _, _, _, _ => by cases hs
    | _, _, hs, .node _ _ _, .leaf _, _, _, _ => by cases hs
    | _, _, _, .node r₁ _ c₁, .node r₂ _ c₂, _, _, h => by
        simp only [ParseTree.leftmostProds, List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, hrest⟩ := h
        obtain ⟨rfl, rfl⟩ := parseForest_leftmostProds_append_inj hrest
        exact ⟨HEq.rfl, rfl⟩

  private theorem parseForest_leftmostProds_append_inj :
      {α : List (Symbol T g.NT)} → {pf₁ pf₂ : ParseForest g α} →
      {rest₁ rest₂ : List (ContextFreeRule T g.NT)} →
      pf₁.leftmostProds ++ rest₁ = pf₂.leftmostProds ++ rest₂ →
      pf₁ = pf₂ ∧ rest₁ = rest₂
    | _, .nil, .nil, _, _, h => ⟨rfl, h⟩
    | _, .cons hd₁ tl₁, .cons hd₂ tl₂, _, _, h => by
        simp only [ParseForest.leftmostProds, List.append_assoc] at h
        obtain ⟨hhdeq, htl⟩ := parseTree_leftmostProds_append_inj rfl h
        cases eq_of_heq hhdeq
        obtain ⟨rfl, rfl⟩ := parseForest_leftmostProds_append_inj htl
        exact ⟨rfl, rfl⟩
end

/-- `ParseTree.rightmostProds` is injective on parse trees with the same root symbol. -/
theorem ParseTree.rightmostProds_injective {s : Symbol T g.NT} {pt₁ pt₂ : ParseTree g s}
    (h : pt₁.rightmostProds = pt₂.rightmostProds) : pt₁ = pt₂ :=
  eq_of_heq (parseTree_rightmostProds_append_inj rfl (rest₁ := []) (rest₂ := [])
    (by simpa using h)).1

/-- `ParseTree.leftmostProds` is injective on parse trees with the same root symbol. -/
theorem ParseTree.leftmostProds_injective {s : Symbol T g.NT} {pt₁ pt₂ : ParseTree g s}
    (h : pt₁.leftmostProds = pt₂.leftmostProds) : pt₁ = pt₂ :=
  eq_of_heq (parseTree_leftmostProds_append_inj rfl (rest₁ := []) (rest₂ := [])
    (by simpa using h)).1

/-- Splitting a parse forest for `p ++ r.output ++ q` into three subforests and collapsing
`r.output` into a single `ParseTree.node r` preserves the yield. -/
private lemma parseForest_splice_rule {p q : List (Symbol T g.NT)} {r : ContextFreeRule T g.NT}
    (hr : r ∈ g.rules) (pf : ParseForest g (p ++ r.output ++ q)) :
    ∃ (pf₁ : ParseForest g p) (pf₂ : ParseForest g r.output) (pf₃ : ParseForest g q),
      (pf₁.append pf₂).append pf₃ = pf ∧
      ((pf₁.append (.cons (.node r hr pf₂) .nil)).append pf₃).yield = pf.yield := by
  let pf₁₂ := pf.split.1
  let pf₃ := pf.split.2
  let pf₁ := pf₁₂.split.1
  let pf₂ := pf₁₂.split.2
  have hsplit : (pf₁.append pf₂).append pf₃ = pf := by
    simp [pf₁, pf₂, pf₁₂, pf₃, ParseForest.append_split]
  refine ⟨pf₁, pf₂, pf₃, hsplit, ?_⟩
  have hy : pf.yield = (pf₁.yield ++ pf₂.yield) ++ pf₃.yield := by
    rw [← hsplit]
    simp [ParseForest.yield_append]
  simpa [ParseForest.yield_append, ParseForest.yield, ParseTree.yield] using hy.symm

/-- Every Mathlib derivation `g.Derives α (w.map .terminal)` yields a parse forest
with yield `w`. -/
theorem exists_parseForest_of_derives {α : List (Symbol T g.NT)} {w : List T}
    (h : g.Derives α (w.map Symbol.terminal)) :
    ∃ pf : ParseForest g α, pf.yield = w := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨ParseForest.ofTerminals w, ParseForest.yield_ofTerminals w⟩
  | head hprod _ ih =>
    obtain ⟨pf, hpf⟩ := ih
    rcases hprod with ⟨r, hr, hrw⟩
    rcases hrw.exists_parts with ⟨p, q, rfl, hmid⟩
    subst hmid
    obtain ⟨pf₁, pf₂, pf₃, _, hyield⟩ := parseForest_splice_rule hr pf
    exact ⟨(pf₁.append (.cons (.node r hr pf₂) .nil)).append pf₃, hyield.trans hpf⟩

/-- Every rightmost derivation to a terminal word comes from a parse forest with exact
`yield` and `rightmostProds`. -/
theorem exists_parseForest_of_rightmostDeriv {α : List (Symbol T g.NT)} {w : List T}
    {t : List (ContextFreeRule T g.NT)}
    (h : RightmostDeriv g α (w.map Symbol.terminal) t) :
    ∃ pf : ParseForest g α, pf.yield = w ∧ pf.rightmostProds = t := by
  generalize hβ : w.map Symbol.terminal = β at h
  induction h with
  | nil =>
    subst hβ
    exact ⟨ParseForest.ofTerminals w, ParseForest.yield_ofTerminals w,
      ParseForest.rightmostProds_ofTerminals w⟩
  | cons hr hstep _ ih =>
    obtain ⟨pf, hy, hp⟩ := ih hβ
    rcases hstep with ⟨δ, u, rfl, hmid⟩
    subst hmid
    obtain ⟨pf₁, pf₂, pf₃, hsplit, hyield⟩ := parseForest_splice_rule hr pf
    have hpf₃ : pf₃.rightmostProds = [] := by
      rw [ParseForest.eq_ofTerminals pf₃]
      exact ParseForest.rightmostProds_ofTerminals u
    refine ⟨(pf₁.append (.cons (.node _ hr pf₂) .nil)).append pf₃, hyield.trans hy, ?_⟩
    have hp' : pf.rightmostProds = pf₃.rightmostProds ++ (pf₂.rightmostProds ++
        pf₁.rightmostProds) := by
      rw [← hsplit]
      simp [ParseForest.rightmostProds_append]
    simp [ParseForest.rightmostProds_append, ParseForest.rightmostProds,
      ParseTree.rightmostProds, hpf₃, ← hp, hp']

/-- Every leftmost derivation to a terminal word comes from a parse forest with exact
`yield` and `leftmostProds`. -/
theorem exists_parseForest_of_leftmostDeriv {α : List (Symbol T g.NT)} {w : List T}
    {t : List (ContextFreeRule T g.NT)}
    (h : LeftmostDeriv g α (w.map Symbol.terminal) t) :
    ∃ pf : ParseForest g α, pf.yield = w ∧ pf.leftmostProds = t := by
  generalize hβ : w.map Symbol.terminal = β at h
  induction h with
  | nil =>
    subst hβ
    exact ⟨ParseForest.ofTerminals w, ParseForest.yield_ofTerminals w,
      ParseForest.leftmostProds_ofTerminals w⟩
  | cons hr hstep _ ih =>
    obtain ⟨pf, hy, hp⟩ := ih hβ
    rcases hstep with ⟨u, δ, rfl, hmid⟩
    subst hmid
    obtain ⟨pf₁, pf₂, pf₃, hsplit, hyield⟩ := parseForest_splice_rule hr pf
    have hpf₁ : pf₁.leftmostProds = [] := by
      rw [ParseForest.eq_ofTerminals pf₁]
      exact ParseForest.leftmostProds_ofTerminals u
    refine ⟨(pf₁.append (.cons (.node _ hr pf₂) .nil)).append pf₃, hyield.trans hy, ?_⟩
    have hp' : pf.leftmostProds = (pf₁.leftmostProds ++ pf₂.leftmostProds) ++
        pf₃.leftmostProds := by
      rw [← hsplit]
      simp [ParseForest.leftmostProds_append]
    simp [ParseForest.leftmostProds_append, ParseForest.leftmostProds,
      ParseTree.leftmostProds, hpf₁, ← hp, hp']

/-- A word belongs to `g.language` iff it admits a rightmost derivation from `g.initial`. -/
theorem mem_language_iff_exists_rightmostDeriv (g : ContextFreeGrammar T) (w : List T) :
    w ∈ g.language ↔ ∃ t, RightmostDeriv g [.nonterminal g.initial] (w.map Symbol.terminal) t := by
  constructor
  · intro hw
    rw [ContextFreeGrammar.mem_language_iff] at hw
    obtain ⟨pf, hpf⟩ := exists_parseForest_of_derives hw
    exact ⟨pf.rightmostProds, hpf ▸ pf.rightmostDeriv⟩
  · rintro ⟨t, ht⟩
    rw [ContextFreeGrammar.mem_language_iff]
    exact ht.derives

/-- A word belongs to `g.language` iff it admits a leftmost derivation from `g.initial`. -/
theorem mem_language_iff_exists_leftmostDeriv (g : ContextFreeGrammar T) (w : List T) :
    w ∈ g.language ↔ ∃ t, LeftmostDeriv g [.nonterminal g.initial] (w.map Symbol.terminal) t := by
  constructor
  · intro hw
    rw [ContextFreeGrammar.mem_language_iff] at hw
    obtain ⟨pf, hpf⟩ := exists_parseForest_of_derives hw
    exact ⟨pf.leftmostProds, hpf ▸ pf.leftmostDeriv⟩
  · rintro ⟨t, ht⟩
    rw [ContextFreeGrammar.mem_language_iff]
    exact ht.derives

/-- Ambiguity via distinct rightmost derivations is equivalent to having two distinct parse trees
with the same terminal yield. -/
theorem isAmbiguous_iff_parseTree (g : ContextFreeGrammar T) :
    IsAmbiguous g ↔
      ∃ (w : List T) (pt₁ pt₂ : ParseTree g (.nonterminal g.initial)),
        pt₁ ≠ pt₂ ∧ pt₁.yield = w ∧ pt₂.yield = w := by
  constructor
  · rintro ⟨w, t₁, t₂, hne, h₁, h₂⟩
    obtain ⟨pf₁, hy₁, hp₁⟩ := exists_parseForest_of_rightmostDeriv h₁
    obtain ⟨pf₂, hy₂, hp₂⟩ := exists_parseForest_of_rightmostDeriv h₂
    cases pf₁ with
    | cons pt₁ tl₁ =>
      cases tl₁
      cases pf₂ with
      | cons pt₂ tl₂ =>
        cases tl₂
        refine ⟨w, pt₁, pt₂, ?_, ?_, ?_⟩
        · intro heq
          subst heq
          exact hne (hp₁.symm.trans hp₂)
        · simpa [ParseForest.yield] using hy₁
        · simpa [ParseForest.yield] using hy₂
  · rintro ⟨w, pt₁, pt₂, hne, hy₁, hy₂⟩
    refine ⟨w, pt₁.rightmostProds, pt₂.rightmostProds, ?_, ?_, ?_⟩
    · intro heq
      exact hne (ParseTree.rightmostProds_injective heq)
    · simpa [hy₁] using pt₁.rightmostDeriv
    · simpa [hy₂] using pt₂.rightmostDeriv

/-- Ambiguity via distinct rightmost derivations is equivalent to ambiguity via distinct leftmost
derivations (`arXiv:1902.02439`, Section 4). -/
theorem isAmbiguous_iff_leftmost (g : ContextFreeGrammar T) :
    IsAmbiguous g ↔
      ∃ (w : List T) (t₁ t₂ : List (ContextFreeRule T g.NT)),
        t₁ ≠ t₂ ∧
        LeftmostDeriv g [.nonterminal g.initial] (w.map Symbol.terminal) t₁ ∧
        LeftmostDeriv g [.nonterminal g.initial] (w.map Symbol.terminal) t₂ := by
  rw [isAmbiguous_iff_parseTree]
  constructor
  · rintro ⟨w, pt₁, pt₂, hne, hy₁, hy₂⟩
    refine ⟨w, pt₁.leftmostProds, pt₂.leftmostProds, ?_, ?_, ?_⟩
    · intro heq
      exact hne (ParseTree.leftmostProds_injective heq)
    · simpa [hy₁] using pt₁.leftmostDeriv
    · simpa [hy₂] using pt₂.leftmostDeriv
  · rintro ⟨w, t₁, t₂, hne, h₁, h₂⟩
    obtain ⟨pf₁, hy₁, hp₁⟩ := exists_parseForest_of_leftmostDeriv h₁
    obtain ⟨pf₂, hy₂, hp₂⟩ := exists_parseForest_of_leftmostDeriv h₂
    cases pf₁ with
    | cons pt₁ tl₁ =>
      cases tl₁
      cases pf₂ with
      | cons pt₂ tl₂ =>
        cases tl₂
        refine ⟨w, pt₁, pt₂, ?_, ?_, ?_⟩
        · intro heq
          subst heq
          exact hne (hp₁.symm.trans hp₂)
        · simpa [ParseForest.yield] using hy₁
        · simpa [ParseForest.yield] using hy₂

end ParseTrees

end Papers.arxiv_1902_02439

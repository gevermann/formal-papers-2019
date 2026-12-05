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

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import Mathlib.Computability.DFA
public import Mathlib.Data.Fintype.Card
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Tactic.Linarith

/-!
# Deterministic Transition Graphs, Sub-DFAs, Immersions, and `MinImmersion`

Formalizes Section 2.2 of Gauwin–Muscholl–Raskin (arXiv:1907.09563): finite deterministic
partial transition graphs `⟨Q, Σ, →⟩`, sub-DFAs `⟨Q, Σ, →, q₀, F⟩` (and their dead-state
completion to Mathlib's `DFA`), immersions for families of regular languages `L₁, …, L_n`,
minimal immersions, the Figure 1 example (`L₁ = a⁺`, `L₂ = a*b`) illustrating non-uniqueness
of minimal immersions, and the decision problem `MinImmersion`.
-/

public section

namespace Papers.arxiv_1907_09563

open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Deterministic partial transition graphs, sub-DFAs, and immersions -/

/-- A deterministic partial transition graph `⟨Q, Σ, →⟩` with partial transition function
`Q × Σ ⇀ Q`. -/
@[ext]
public structure TransitionGraph (α Q : Type*) where
  /-- Partial deterministic transition function `step q a`. -/
  step : Q → α → Option Q

namespace TransitionGraph

variable {α Q Q' : Type*}

/-- Evaluate a word `w` from state `q` in a deterministic partial transition graph. -/
@[expose]
public def evalFrom (A : TransitionGraph α Q) : Q → List α → Option Q
  | q, [] => some q
  | q, a :: w => (A.step q a).bind fun q' => A.evalFrom q' w

public theorem evalFrom_nil (A : TransitionGraph α Q) (q : Q) :
    A.evalFrom q [] = some q := rfl

public theorem evalFrom_cons (A : TransitionGraph α Q) (q : Q) (a : α) (w : List α) :
    A.evalFrom q (a :: w) = (A.step q a).bind fun q' => A.evalFrom q' w := rfl

public theorem evalFrom_append (A : TransitionGraph α Q) (q : Q) (u v : List α) :
    A.evalFrom q (u ++ v) = (A.evalFrom q u).bind fun q' => A.evalFrom q' v := by
  induction u generalizing q with
  | nil => simp [evalFrom]
  | cons a u ih =>
    simp only [List.cons_append, evalFrom]
    cases A.step q a with
    | none => rfl
    | some q' => exact ih q'

/-- Complete a partial transition graph equipped with `(q₀, F)` into a total Mathlib `DFA` by
adjoining a dead state `none : Option Q` (Section 2.2, p. 5). -/
@[expose]
public def toDFA (A : TransitionGraph α Q) (q₀ : Q) (F : Set Q) : DFA α (Option Q) where
  step
    | some q, a => A.step q a
    | none, _ => none
  start := some q₀
  accept := some '' F

private lemma toDFA_evalFrom_none (A : TransitionGraph α Q) (q₀ : Q) (F : Set Q) (w : List α) :
    (A.toDFA q₀ F).evalFrom none w = none := by
  induction w with
  | nil => rfl
  | cons a w ih => simpa [DFA.evalFrom, toDFA] using ih

public theorem toDFA_evalFrom_some (A : TransitionGraph α Q) (q₀ : Q) (F : Set Q)
    (q : Q) (w : List α) :
    (A.toDFA q₀ F).evalFrom (some q) w = A.evalFrom q w := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
    change (A.toDFA q₀ F).evalFrom (A.step q a) w = (A.step q a).bind fun q' => A.evalFrom q' w
    cases A.step q a with
    | none => exact toDFA_evalFrom_none A q₀ F w
    | some q' => exact ih q'

/-- Transport a transition graph along a bijection `e : Q ≃ Q'`. -/
@[expose]
public def reindex (e : Q ≃ Q') (A : TransitionGraph α Q) : TransitionGraph α Q' where
  step q' a := (A.step (e.symm q') a).map e

public theorem reindex_evalFrom (e : Q ≃ Q') (A : TransitionGraph α Q) (q : Q) (w : List α) :
    (A.reindex e).evalFrom (e q) w = (A.evalFrom q w).map e := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
    rw [evalFrom, evalFrom]
    have hst : (A.reindex e).step (e q) a = (A.step q a).map e := by
      simp [reindex]
    rw [hst]
    cases A.step q a with
    | none => rfl
    | some q' => simpa using ih q'

end TransitionGraph

/-- A sub-DFA `⟨Q, Σ, →, q₀, F⟩` of a deterministic partial transition graph `A`. -/
@[ext]
public structure SubDFA {α Q : Type*} (A : TransitionGraph α Q) where
  /-- Initial state `q₀ ∈ Q`. -/
  init : Q
  /-- Set of final states `F ⊆ Q`. -/
  accept : Set Q

namespace SubDFA

variable {α Q : Type*} {A : TransitionGraph α Q}

/-- The language accepted by a sub-DFA of `A`. -/
@[expose]
public def language (B : SubDFA A) : Language α :=
  { w | ∃ q, A.evalFrom B.init w = some q ∧ q ∈ B.accept }

public theorem mem_language_iff (B : SubDFA A) (w : List α) :
    w ∈ B.language ↔ ∃ q, A.evalFrom B.init w = some q ∧ q ∈ B.accept := Iff.rfl

/-- Equivalence with the dead-state completed Mathlib `DFA`. -/
public theorem toDFA_accepts (B : SubDFA A) :
    (A.toDFA B.init B.accept).accepts = B.language := by
  ext w
  rw [DFA.mem_accepts, DFA.eval]
  change (A.toDFA B.init B.accept).evalFrom (some B.init) w ∈ some '' B.accept ↔ w ∈ B.language
  rw [TransitionGraph.toDFA_evalFrom_some, mem_language_iff, Set.mem_image]
  constructor
  · rintro ⟨q, hq, hev⟩
    exact ⟨q, hev.symm, hq⟩
  · rintro ⟨q, hev, hq⟩
    exact ⟨q, hq, hev.symm⟩

end SubDFA

/-- An immersion of size `|Q|` for languages `L₁, …, L_n`: a deterministic transition graph on
state space `Q` together with `n` sub-DFAs accepting `L₁, …, L_n`. -/
public structure Immersion {α : Type*} {n : ℕ} (Ls : Fin n → Language α) (Q : Type*) where
  /-- Shared deterministic transition graph `A`. -/
  graph : TransitionGraph α Q
  /-- Sub-DFAs `B₁, …, B_n` of `A`. -/
  sub : Fin n → SubDFA graph
  /-- Each `B_i` accepts `L_i`. -/
  accepts : ∀ i, (sub i).language = Ls i

namespace Immersion

variable {α : Type*} {n : ℕ} {Ls : Fin n → Language α}

/-- Transport an immersion along a bijection `e : Q ≃ Q'`. -/
@[expose]
public def reindex {Q Q' : Type*} (e : Q ≃ Q') (I : Immersion Ls Q) : Immersion Ls Q' where
  graph := I.graph.reindex e
  sub i := ⟨e (I.sub i).init, e '' (I.sub i).accept⟩
  accepts i := by
    rw [← I.accepts i]
    ext w
    simp only [SubDFA.mem_language_iff, TransitionGraph.reindex_evalFrom, Option.map_eq_some_iff,
      Set.mem_image]
    constructor
    · rintro ⟨_, ⟨q, hev, rfl⟩, q', hq', heq⟩
      have := e.injective heq
      subst this
      exact ⟨q', hev, hq'⟩
    · rintro ⟨q, hev, hq⟩
      exact ⟨e q, ⟨q, hev, rfl⟩, q, hq, rfl⟩

/-- Pad an immersion on `Fin k` to `Fin N` (`k ≤ N`) by adding unreachable isolated states. -/
@[expose]
public def pad {k N : ℕ} (hkN : k ≤ N) (I : Immersion Ls (Fin k)) : Immersion Ls (Fin N) where
  graph :=
    { step q a :=
        if h : q.val < k then
          (I.graph.step ⟨q.val, h⟩ a).map (Fin.castLE hkN)
        else none }
  sub i :=
    { init := Fin.castLE hkN (I.sub i).init
      accept := Fin.castLE hkN '' (I.sub i).accept }
  accepts i := by
    rw [← I.accepts i]
    ext w
    have hev : ∀ (q : Fin k) (u : List α),
        TransitionGraph.evalFrom
          ⟨fun s a => if h : s.val < k then
            (I.graph.step ⟨s.val, h⟩ a).map (Fin.castLE hkN) else none⟩
          (Fin.castLE hkN q) u = (I.graph.evalFrom q u).map (Fin.castLE hkN) := by
      intro q u
      induction u generalizing q with
      | nil => rfl
      | cons a u ih =>
        simp only [TransitionGraph.evalFrom, Fin.val_castLE, q.isLt, dite_true, Fin.eta]
        cases I.graph.step q a with
        | none => rfl
        | some q' => simpa using ih q'
    simp only [SubDFA.mem_language_iff, hev, Option.map_eq_some_iff, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨q, h1, rfl⟩, q', hq', heq⟩
      have : q' = q := Fin.castLE_injective hkN heq
      subst this
      exact ⟨q', h1, hq'⟩
    · rintro ⟨q, h1, hq⟩
      exact ⟨Fin.castLE hkN q, ⟨q, h1, rfl⟩, q, hq, rfl⟩

end Immersion

/-- An immersion `I` on a finite state space `Q` is minimal for `Ls` if no immersion for `Ls` has
strictly fewer states. -/
@[expose]
public def IsMinimalImmersion {α : Type*} {n : ℕ} (Ls : Fin n → Language α)
    {Q : Type*} [Fintype Q] (_I : Immersion Ls Q) : Prop :=
  ∀ k : ℕ, Nonempty (Immersion Ls (Fin k)) → Fintype.card Q ≤ k

public theorem IsMinimalImmersion.card_le {α : Type*} {n : ℕ} {Ls : Fin n → Language α}
    {Q Q' : Type*} [Fintype Q] [Fintype Q'] {I : Immersion Ls Q}
    (hmin : IsMinimalImmersion Ls I) (I' : Immersion Ls Q') :
    Fintype.card Q ≤ Fintype.card Q' :=
  hmin (Fintype.card Q') ⟨I'.reindex (Fintype.equivFin Q')⟩

public theorem exists_minimal_immersion_of_exists {α : Type*} {n : ℕ} {Ls : Fin n → Language α}
    {N : ℕ} (h : ∃ k ≤ N, Nonempty (Immersion Ls (Fin k))) :
    ∃ k ≤ N, ∃ I : Immersion Ls (Fin k), IsMinimalImmersion Ls I := by
  classical
  have hex : ∃ k, Nonempty (Immersion Ls (Fin k)) := by
    rcases h with ⟨k, -, hI⟩
    exact ⟨k, hI⟩
  let k₀ := Nat.find hex
  obtain ⟨I₀⟩ := Nat.find_spec hex
  rcases h with ⟨k, hkN, hI⟩
  have hk₀_le : k₀ ≤ k := Nat.find_min' hex hI
  refine ⟨k₀, hk₀_le.trans hkN, I₀, fun m hm => ?_⟩
  rw [Fintype.card_fin]
  exact Nat.find_min' hex hm

/-! ### Figure 1 example: `L₁ = a⁺` and `L₂ = a*b` (Section 2.2, p. 5–6) -/

/-- `L₁ = a⁺` over `Bool` (`false = a`, `true = b`). -/
@[expose]
public def fig1L1 : Language Bool :=
  { w | ∃ k : ℕ, w = List.replicate (k + 1) false }

/-- `L₂ = a*b` over `Bool` (`false = a`, `true = b`). -/
@[expose]
public def fig1L2 : Language Bool :=
  { w | ∃ k : ℕ, w = List.replicate k false ++ [true] }

/-- Language pair `(L₁, L₂) = (a⁺, a*b)` from Figure 1. -/
@[expose]
public def fig1Langs : Fin 2 → Language Bool
  | ⟨0, _⟩ => fig1L1
  | ⟨1, _⟩ => fig1L2

/-- Helper transition graph for Figure 1a. -/
@[expose]
public def fig1Graph4 : TransitionGraph Bool (Fin 4) where
  step
    | ⟨0, _⟩, false => some ⟨1, by omega⟩
    | ⟨1, _⟩, false => some ⟨1, by omega⟩
    | ⟨2, _⟩, false => some ⟨2, by omega⟩
    | ⟨2, _⟩, true => some ⟨3, by omega⟩
    | _, _ => none

/-- Figure 1a: disjoint-union immersion of size 4 for `a⁺` and `a*b`. -/
@[expose]
public def fig1Immersion4 : Immersion fig1Langs (Fin 4) where
  graph := fig1Graph4
  sub
    | ⟨0, _⟩ => ⟨⟨0, by omega⟩, {⟨1, by omega⟩}⟩
    | ⟨1, _⟩ => ⟨⟨2, by omega⟩, {⟨3, by omega⟩}⟩
  accepts i := by
    fin_cases i
    · ext w
      simp only [SubDFA.mem_language_iff, fig1Langs, fig1L1, Set.mem_singleton_iff]
      have h1 : ∀ u : List Bool,
          (∃ q, fig1Graph4.evalFrom ⟨1, by omega⟩ u = some q ∧ q = ⟨1, by omega⟩) ↔
          ∃ k, u = List.replicate k false := by
        intro u
        induction u with
        | nil => exact ⟨fun _ => ⟨0, rfl⟩, fun _ => ⟨⟨1, by omega⟩, rfl, rfl⟩⟩
        | cons a u ih =>
          cases a with
          | false =>
            have hstep : fig1Graph4.evalFrom ⟨1, by omega⟩ (false :: u) =
                fig1Graph4.evalFrom ⟨1, by omega⟩ u := rfl
            rw [hstep, ih]
            constructor
            · rintro ⟨k, rfl⟩; exact ⟨k + 1, rfl⟩
            · rintro ⟨k, hk⟩
              cases k with
              | zero => cases hk
              | succ k => cases hk; exact ⟨k, rfl⟩
          | true =>
            have hstep : fig1Graph4.evalFrom ⟨1, by omega⟩ (true :: u) = none := rfl
            rw [hstep]
            simp only [reduceCtorEq, false_and, exists_false, false_iff, not_exists]
            intro k hk
            cases k with
            | zero => cases hk
            | succ k => simp [List.replicate_succ] at hk
      cases w with
      | nil =>
        change (∃ q, fig1Graph4.evalFrom ⟨0, by omega⟩ [] = some q ∧ q = ⟨1, by omega⟩) ↔
          ∃ k, [] = List.replicate (k + 1) false
        simp [TransitionGraph.evalFrom]
      | cons a u =>
        cases a with
        | false =>
          change (∃ q, fig1Graph4.evalFrom ⟨1, by omega⟩ u = some q ∧ q = ⟨1, by omega⟩) ↔
            ∃ k, false :: u = List.replicate (k + 1) false
          rw [h1 u]
          simp [List.replicate_succ]
        | true =>
          change (∃ q, (none : Option (Fin 4)) = some q ∧ q = ⟨1, by omega⟩) ↔
            ∃ k, true :: u = List.replicate (k + 1) false
          simp [List.replicate_succ]
    · ext w
      change (∃ q, fig1Graph4.evalFrom ⟨2, by omega⟩ w = some q ∧ q = ⟨3, by omega⟩) ↔
        ∃ k, w = List.replicate k false ++ [true]
      induction w with
      | nil =>
        constructor
        · rintro ⟨q, hq, rfl⟩
          cases hq
        · rintro ⟨k, hk⟩
          have := congrArg List.length hk
          simp at this
      | cons a u ih =>
        cases a with
        | false =>
          have hstep : fig1Graph4.evalFrom ⟨2, by omega⟩ (false :: u) =
              fig1Graph4.evalFrom ⟨2, by omega⟩ u := rfl
          rw [hstep, ih]
          constructor
          · rintro ⟨k, rfl⟩; exact ⟨k + 1, rfl⟩
          · rintro ⟨k, hk⟩
            cases k with
            | zero => simp at hk
            | succ k =>
              simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at hk
              exact ⟨k, hk⟩
        | true =>
          cases u with
          | nil =>
            have hstep : fig1Graph4.evalFrom ⟨2, by omega⟩ [true] = some ⟨3, by omega⟩ := rfl
            rw [hstep]
            exact ⟨fun _ => ⟨0, rfl⟩, fun _ => ⟨⟨3, by omega⟩, rfl, rfl⟩⟩
          | cons b u' =>
            have hstep : fig1Graph4.evalFrom ⟨2, by omega⟩ (true :: b :: u') = none := by
              cases b <;> rfl
            rw [hstep]
            simp only [reduceCtorEq, false_and, exists_false, false_iff, not_exists]
            intro k hk
            cases k with
            | zero => simp at hk
            | succ k => simp [List.replicate_succ] at hk

/-- Helper transition graph for Figure 1b. -/
@[expose]
public def fig1Graph3a : TransitionGraph Bool (Fin 3) where
  step
    | ⟨0, _⟩, false => some ⟨1, by omega⟩
    | ⟨1, _⟩, false => some ⟨1, by omega⟩
    | ⟨1, _⟩, true => some ⟨2, by omega⟩
    | _, _ => none

/-- Figure 1b: minimal immersion of size 3 obtained by merging states 2 and 3. -/
@[expose]
public def fig1Immersion3a : Immersion fig1Langs (Fin 3) where
  graph := fig1Graph3a
  sub
    | ⟨0, _⟩ => ⟨⟨0, by omega⟩, {⟨1, by omega⟩}⟩
    | ⟨1, _⟩ => ⟨⟨1, by omega⟩, {⟨2, by omega⟩}⟩
  accepts i := by
    have h1_1 : ∀ u : List Bool,
        (∃ q, fig1Graph3a.evalFrom ⟨1, by omega⟩ u = some q ∧ q = ⟨1, by omega⟩) ↔
        ∃ k, u = List.replicate k false := by
      intro u
      induction u with
      | nil => exact ⟨fun _ => ⟨0, rfl⟩, fun _ => ⟨⟨1, by omega⟩, rfl, rfl⟩⟩
      | cons a u ih =>
        cases a with
        | false =>
          have hstep : fig1Graph3a.evalFrom ⟨1, by omega⟩ (false :: u) =
              fig1Graph3a.evalFrom ⟨1, by omega⟩ u := rfl
          rw [hstep, ih]
          constructor
          · rintro ⟨k, rfl⟩; exact ⟨k + 1, rfl⟩
          · rintro ⟨k, hk⟩
            cases k with
            | zero => cases hk
            | succ k => cases hk; exact ⟨k, rfl⟩
        | true =>
          cases u with
          | nil =>
            have hstep : fig1Graph3a.evalFrom ⟨1, by omega⟩ [true] = some ⟨2, by omega⟩ := rfl
            rw [hstep]
            simp only [Option.some.injEq, exists_eq_left', Fin.mk.injEq, OfNat.ofNat_ne_one,
              false_iff, not_exists]
            intro k hk
            cases k with
            | zero => cases hk
            | succ k => simp [List.replicate_succ] at hk
          | cons b u' =>
            have hstep : fig1Graph3a.evalFrom ⟨1, by omega⟩ (true :: b :: u') = none := by
              cases b <;> rfl
            rw [hstep]
            simp only [reduceCtorEq, false_and, exists_false, false_iff, not_exists]
            intro k hk
            cases k with
            | zero => cases hk
            | succ k => simp [List.replicate_succ] at hk
    fin_cases i
    · ext w
      cases w with
      | nil =>
        change (∃ q, fig1Graph3a.evalFrom ⟨0, by omega⟩ [] = some q ∧ q = ⟨1, by omega⟩) ↔
          ∃ k, [] = List.replicate (k + 1) false
        simp [TransitionGraph.evalFrom]
      | cons a u =>
        cases a with
        | false =>
          change (∃ q, fig1Graph3a.evalFrom ⟨1, by omega⟩ u = some q ∧ q = ⟨1, by omega⟩) ↔
            ∃ k, false :: u = List.replicate (k + 1) false
          rw [h1_1 u]
          simp [List.replicate_succ]
        | true =>
          change (∃ q, (none : Option (Fin 3)) = some q ∧ q = ⟨1, by omega⟩) ↔
            ∃ k, true :: u = List.replicate (k + 1) false
          simp [List.replicate_succ]
    · ext w
      change (∃ q, fig1Graph3a.evalFrom ⟨1, by omega⟩ w = some q ∧ q = ⟨2, by omega⟩) ↔
        ∃ k, w = List.replicate k false ++ [true]
      induction w with
      | nil =>
        simp only [TransitionGraph.evalFrom, Option.some.injEq, exists_eq_left', Fin.mk.injEq,
          OfNat.one_ne_ofNat, false_iff, not_exists]
        intro k hk
        have := congrArg List.length hk
        simp at this
      | cons a u ih =>
        cases a with
        | false =>
          have hstep : fig1Graph3a.evalFrom ⟨1, by omega⟩ (false :: u) =
              fig1Graph3a.evalFrom ⟨1, by omega⟩ u := rfl
          rw [hstep, ih]
          constructor
          · rintro ⟨k, rfl⟩; exact ⟨k + 1, rfl⟩
          · rintro ⟨k, hk⟩
            cases k with
            | zero => simp at hk
            | succ k =>
              simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at hk
              exact ⟨k, hk⟩
        | true =>
          cases u with
          | nil =>
            have hstep : fig1Graph3a.evalFrom ⟨1, by omega⟩ [true] = some ⟨2, by omega⟩ := rfl
            rw [hstep]
            exact ⟨fun _ => ⟨0, rfl⟩, fun _ => ⟨⟨2, by omega⟩, rfl, rfl⟩⟩
          | cons b u' =>
            have hstep : fig1Graph3a.evalFrom ⟨1, by omega⟩ (true :: b :: u') = none := by
              cases b <;> rfl
            rw [hstep]
            simp only [reduceCtorEq, false_and, exists_false, false_iff, not_exists]
            intro k hk
            cases k with
            | zero => simp at hk
            | succ k => simp [List.replicate_succ] at hk

/-- Helper transition graph for the second minimal immersion of Figure 1. -/
@[expose]
public def fig1Graph3b : TransitionGraph Bool (Fin 3) where
  step
    | ⟨0, _⟩, false => some ⟨1, by omega⟩
    | ⟨1, _⟩, false => some ⟨1, by omega⟩
    | ⟨2, _⟩, false => some ⟨2, by omega⟩
    | ⟨2, _⟩, true => some ⟨0, by omega⟩
    | _, _ => none

/-- Second minimal immersion of size 3 for `a⁺` and `a*b`, obtained by merging states 1 and 4
(Section 2.2, p. 6). -/
@[expose]
public def fig1Immersion3b : Immersion fig1Langs (Fin 3) where
  graph := fig1Graph3b
  sub
    | ⟨0, _⟩ => ⟨⟨0, by omega⟩, {⟨1, by omega⟩}⟩
    | ⟨1, _⟩ => ⟨⟨2, by omega⟩, {⟨0, by omega⟩}⟩
  accepts i := by
    have h1_1 : ∀ u : List Bool,
        (∃ q, fig1Graph3b.evalFrom ⟨1, by omega⟩ u = some q ∧ q = ⟨1, by omega⟩) ↔
        ∃ k, u = List.replicate k false := by
      intro u
      induction u with
      | nil => exact ⟨fun _ => ⟨0, rfl⟩, fun _ => ⟨⟨1, by omega⟩, rfl, rfl⟩⟩
      | cons a u ih =>
        cases a with
        | false =>
          have hstep : fig1Graph3b.evalFrom ⟨1, by omega⟩ (false :: u) =
              fig1Graph3b.evalFrom ⟨1, by omega⟩ u := rfl
          rw [hstep, ih]
          constructor
          · rintro ⟨k, rfl⟩; exact ⟨k + 1, rfl⟩
          · rintro ⟨k, hk⟩
            cases k with
            | zero => cases hk
            | succ k => cases hk; exact ⟨k, rfl⟩
        | true =>
          have hstep : fig1Graph3b.evalFrom ⟨1, by omega⟩ (true :: u) = none := rfl
          rw [hstep]
          simp only [reduceCtorEq, false_and, exists_false, false_iff, not_exists]
          intro k hk
          cases k with
          | zero => cases hk
          | succ k => simp [List.replicate_succ] at hk
    have h0_0 : ∀ u : List Bool, u ≠ [] →
        ¬ (∃ q, fig1Graph3b.evalFrom ⟨0, by omega⟩ u = some q ∧ q = ⟨0, by omega⟩) := by
      intro u hu
      cases u with
      | nil => exact (hu rfl).elim
      | cons a u' =>
        cases a with
        | true =>
          have hstep : fig1Graph3b.evalFrom ⟨0, by omega⟩ (true :: u') = none := rfl
          rintro ⟨q, hq, -⟩
          rw [hstep] at hq
          cases hq
        | false =>
          have hstep : fig1Graph3b.evalFrom ⟨0, by omega⟩ (false :: u') =
              fig1Graph3b.evalFrom ⟨1, by omega⟩ u' := rfl
          rw [hstep]
          rintro ⟨q, hq, rfl⟩
          have hst : ∀ v : List Bool, ∀ r,
              fig1Graph3b.evalFrom ⟨1, by omega⟩ v = some r → r = ⟨1, by omega⟩ := by
            intro v
            induction v with
            | nil => intro r hr; cases hr; rfl
            | cons b v' ih =>
              intro r hr
              cases b with
              | false => exact ih r hr
              | true =>
                have : fig1Graph3b.evalFrom ⟨1, by omega⟩ (true :: v') = none := rfl
                rw [this] at hr
                cases hr
          have := hst u' ⟨0, by omega⟩ hq
          cases this
    fin_cases i
    · ext w
      cases w with
      | nil =>
        change (∃ q, fig1Graph3b.evalFrom ⟨0, by omega⟩ [] = some q ∧ q = ⟨1, by omega⟩) ↔
          ∃ k, [] = List.replicate (k + 1) false
        simp [TransitionGraph.evalFrom]
      | cons a u =>
        cases a with
        | false =>
          change (∃ q, fig1Graph3b.evalFrom ⟨1, by omega⟩ u = some q ∧ q = ⟨1, by omega⟩) ↔
            ∃ k, false :: u = List.replicate (k + 1) false
          rw [h1_1 u]
          simp [List.replicate_succ]
        | true =>
          change (∃ q, (none : Option (Fin 3)) = some q ∧ q = ⟨1, by omega⟩) ↔
            ∃ k, true :: u = List.replicate (k + 1) false
          simp [List.replicate_succ]
    · ext w
      change (∃ q, fig1Graph3b.evalFrom ⟨2, by omega⟩ w = some q ∧ q = ⟨0, by omega⟩) ↔
        ∃ k, w = List.replicate k false ++ [true]
      induction w with
      | nil =>
        simp only [TransitionGraph.evalFrom, Option.some.injEq, exists_eq_left', Fin.mk.injEq,
          OfNat.ofNat_ne_zero, false_iff, not_exists]
        intro k hk
        have := congrArg List.length hk
        simp at this
      | cons a u ih =>
        cases a with
        | false =>
          have hstep : fig1Graph3b.evalFrom ⟨2, by omega⟩ (false :: u) =
              fig1Graph3b.evalFrom ⟨2, by omega⟩ u := rfl
          rw [hstep, ih]
          constructor
          · rintro ⟨k, rfl⟩; exact ⟨k + 1, rfl⟩
          · rintro ⟨k, hk⟩
            cases k with
            | zero => simp at hk
            | succ k =>
              simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at hk
              exact ⟨k, hk⟩
        | true =>
          cases u with
          | nil =>
            have hstep : fig1Graph3b.evalFrom ⟨2, by omega⟩ [true] = some ⟨0, by omega⟩ := rfl
            rw [hstep]
            exact ⟨fun _ => ⟨0, rfl⟩, fun _ => ⟨⟨0, by omega⟩, rfl, rfl⟩⟩
          | cons b u' =>
            have hstep : fig1Graph3b.evalFrom ⟨2, by omega⟩ (true :: b :: u') =
                fig1Graph3b.evalFrom ⟨0, by omega⟩ (b :: u') := rfl
            rw [hstep]
            constructor
            · intro h
              exact (h0_0 (b :: u') (by simp) h).elim
            · rintro ⟨k, hk⟩
              cases k with
              | zero => simp at hk
              | succ k => simp [List.replicate_succ] at hk

/-- No immersion for `(a⁺, a*b)` has fewer than 3 states (Section 2.2, p. 6). -/
public theorem fig1_no_immersion_le_two {k : ℕ} (hk : k ≤ 2) :
    IsEmpty (Immersion fig1Langs (Fin k)) := by
  refine ⟨fun I => ?_⟩
  let q₀ := (I.sub 0).init
  have ha1 : [false] ∈ (I.sub 0).language := by
    rw [I.accepts 0]; exact ⟨0, rfl⟩
  have hnil1 : [] ∉ (I.sub 0).language := by
    rw [I.accepts 0]
    rintro ⟨m, hm⟩
    simp [List.replicate_succ] at hm
  rcases ha1 with ⟨q₁, hq₁, hq₁acc⟩
  have hstep0 : I.graph.step q₀ false = some q₁ := by
    simpa [TransitionGraph.evalFrom] using hq₁
  have hq0_ne_q1 : q₀ ≠ q₁ := by
    intro h
    apply hnil1
    refine ⟨q₀, rfl, h ▸ hq₁acc⟩
  have hk2 : k = 2 := by
    have hcard : 2 ≤ Fintype.card (Fin k) := by
      have : ({q₀, q₁} : Finset (Fin k)).card = 2 := Finset.card_pair hq0_ne_q1
      rw [← this]
      exact Finset.card_le_univ _
    simp only [Fintype.card_fin] at hcard
    omega
  have ha2 : [false, false] ∈ (I.sub 0).language := by
    rw [I.accepts 0]; exact ⟨1, rfl⟩
  rcases ha2 with ⟨q₂, hq₂, hq₂acc⟩
  have hstep1 : I.graph.step q₁ false = some q₂ := by
    have hq2' : (I.graph.step q₀ false).bind (fun q' => I.graph.step q' false) = some q₂ := by
      simpa [TransitionGraph.evalFrom] using hq₂
    simpa [hstep0] using hq2'
  have hq₂_ne_q₀ : q₂ ≠ q₀ := by
    intro h
    apply hnil1
    exact ⟨q₀, rfl, h ▸ hq₂acc⟩
  have htwo : ∀ x : Fin k, x = q₀ ∨ x = q₁ := by
    intro x
    by_contra h
    push Not at h
    have h3 : ({x, q₀, q₁} : Finset (Fin k)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hq0_ne_q1]
      simp [h.1, h.2]
    have hle : ({x, q₀, q₁} : Finset (Fin k)).card ≤ Fintype.card (Fin k) := Finset.card_le_univ _
    rw [h3, Fintype.card_fin, hk2] at hle
    omega
  have hq₂_eq : q₂ = q₁ := (htwo q₂).resolve_left hq₂_ne_q₀
  rw [hq₂_eq] at hstep1
  let p₀ := (I.sub 1).init
  have hb : [true] ∈ (I.sub 1).language := by
    rw [I.accepts 1]; exact ⟨0, rfl⟩
  have hnil2 : [] ∉ (I.sub 1).language := by
    rw [I.accepts 1]
    rintro ⟨m, hm⟩
    have := congrArg List.length hm
    simp at this
  have ha_not2 : [false] ∉ (I.sub 1).language := by
    rw [I.accepts 1]
    rintro ⟨m, hm⟩
    cases m with
    | zero => simp at hm
    | succ m =>
      have := congrArg List.length hm
      simp at this
  rcases hb with ⟨p₁, hp₁, hp₁acc⟩
  have hpstep : I.graph.step p₀ true = some p₁ := by
    simpa [TransitionGraph.evalFrom] using hp₁
  have hp₀_ne_p₁ : p₀ ≠ p₁ := by
    intro h
    apply hnil2
    exact ⟨p₀, rfl, h ▸ hp₁acc⟩
  rcases htwo p₀ with hp₀ | hp₀
  · have hp₁_eq : p₁ = q₁ := (htwo p₁).resolve_left (by rw [← hp₀]; exact hp₀_ne_p₁.symm)
    apply ha_not2
    refine ⟨q₁, ?_, hp₁_eq ▸ hp₁acc⟩
    change I.graph.evalFrom p₀ [false] = some q₁
    simp [TransitionGraph.evalFrom, hp₀, hstep0]
  · have hp₁_eq : p₁ = q₀ := (htwo p₁).resolve_right (by rw [← hp₀]; exact hp₀_ne_p₁.symm)
    have hbab : [true, false, true] ∈ (I.sub 1).language := by
      refine ⟨p₁, ?_, hp₁acc⟩
      change I.graph.evalFrom p₀ [true, false, true] = some p₁
      simp [TransitionGraph.evalFrom, hpstep, hp₁_eq, hstep0, ← hp₀]
    rw [I.accepts 1] at hbab
    rcases hbab with ⟨m, hm⟩
    cases m with
    | zero => simp at hm
    | succ m => simp [List.replicate_succ] at hm

/-- Both `fig1Immersion3a` and `fig1Immersion3b` are minimal immersions for `(a⁺, a*b)`, and
their underlying transition graphs are non-isomorphic. -/
public theorem fig1Immersion3a_isMinimal : IsMinimalImmersion fig1Langs fig1Immersion3a := by
  intro k ⟨I⟩
  simp only [Fintype.card_fin]
  by_contra hk
  exact (fig1_no_immersion_le_two (by omega)).false I

public theorem fig1Immersion3b_isMinimal : IsMinimalImmersion fig1Langs fig1Immersion3b := by
  intro k ⟨I⟩
  simp only [Fintype.card_fin]
  by_contra hk
  exact (fig1_no_immersion_le_two (by omega)).false I

public theorem fig1Immersion3a_not_iso_3b :
    ¬ ∃ e : Fin 3 ≃ Fin 3, fig1Immersion3a.graph.reindex e = fig1Immersion3b.graph := by
  rintro ⟨e, he⟩
  have h1 := congrFun (congrFun (congrArg TransitionGraph.step he) (e 1)) false
  have h2 := congrFun (congrFun (congrArg TransitionGraph.step he) (e 1)) true
  simp only [TransitionGraph.reindex, Equiv.symm_apply_apply] at h1 h2
  have ha : fig1Graph3b.step (e 1) false = some (e 1) := by
    have hs : fig1Graph3a.step 1 false = some 1 := rfl
    simpa [fig1Immersion3a, fig1Immersion3b, hs] using h1.symm
  have hb : fig1Graph3b.step (e 1) true = some (e 2) := by
    have hs : fig1Graph3a.step 1 true = some 2 := rfl
    simpa [fig1Immersion3a, fig1Immersion3b, hs] using h2.symm
  rcases eq_or_ne (e 1) 0 with h0 | h0
  · rw [h0] at hb; cases hb
  · rcases eq_or_ne (e 1) 1 with h1' | h1'
    · rw [h1'] at hb; cases hb
    · have h2' : e 1 = 2 := by omega
      have h0step := congrFun (congrFun (congrArg TransitionGraph.step he) (e 0)) false
      simp only [TransitionGraph.reindex, Equiv.symm_apply_apply] at h0step
      have h0a : fig1Graph3b.step (e 0) false = some 2 := by
        have hs : fig1Graph3a.step 0 false = some 1 := rfl
        rw [← h2']
        simpa [fig1Immersion3a, fig1Immersion3b, hs] using h0step.symm
      have h0_ne_2 : e 0 ≠ 2 := by
        rw [← h2']
        exact fun h => by have := e.injective h; omega
      rcases eq_or_ne (e 0) 0 with he0 | he0
      · rw [he0] at h0a; cases h0a
      · rcases eq_or_ne (e 0) 1 with he1 | he1
        · rw [he1] at h0a; cases h0a
        · exact h0_ne_2 (by omega)

/-! ### Finite DFA encoding and the `MinImmersion` problem (Section 2.2, p. 6) -/

/-- Concrete finite partial DFA representation for complexity statements. -/
@[ext]
public structure FinDFA where
  /-- Alphabet size `|Σ|`. -/
  numAlpha : ℕ
  /-- State count `|Q|`. -/
  numStates : ℕ
  /-- Initial state index `q₀ < numStates`. -/
  init : ℕ
  /-- Accepting state indices. -/
  accept : List ℕ
  /-- Partial deterministic transition table `(q, a, q')`. -/
  trans : List (ℕ × ℕ × ℕ)
  deriving DecidableEq, Repr, Inhabited

namespace FinDFA

/-- Executable well-formedness check for a `FinDFA`. -/
@[expose]
public def wellFormedBool (A : FinDFA) : Bool :=
  decide (0 < A.numStates) &&
  decide (A.init < A.numStates) &&
  (A.accept.all fun q => decide (q < A.numStates)) &&
  (A.trans.all fun t =>
    decide (t.1 < A.numStates) && decide (t.2.1 < A.numAlpha) &&
    decide (t.2.2 < A.numStates)) &&
  (A.trans.all fun t₁ => A.trans.all fun t₂ =>
    !(decide (t₁.1 = t₂.1) && decide (t₁.2.1 = t₂.2.1)) || decide (t₁.2.2 = t₂.2.2))

/-- Propositional well-formedness of a `FinDFA`. -/
@[expose]
public def WellFormed (A : FinDFA) : Prop :=
  A.wellFormedBool = true

public theorem WellFormed.numStates_pos {A : FinDFA} (h : A.WellFormed) : 0 < A.numStates := by
  unfold WellFormed wellFormedBool at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1

public theorem WellFormed.init_lt {A : FinDFA} (h : A.WellFormed) : A.init < A.numStates := by
  unfold WellFormed wellFormedBool at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.2

public theorem WellFormed.accept_bounds {A : FinDFA} (h : A.WellFormed)
    {q : ℕ} (hq : q ∈ A.accept) : q < A.numStates := by
  unfold WellFormed wellFormedBool at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h.1.1.2 q hq

public theorem WellFormed.trans_bounds {A : FinDFA} (h : A.WellFormed)
    {q a q' : ℕ} (ht : (q, a, q') ∈ A.trans) :
    q < A.numStates ∧ a < A.numAlpha ∧ q' < A.numStates := by
  unfold WellFormed wellFormedBool at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  have h1 := h.1.2 _ ht
  exact ⟨h1.1.1, h1.1.2, h1.2⟩

public theorem WellFormed.trans_det {A : FinDFA} (h : A.WellFormed)
    {q a q₁ q₂ : ℕ} (h₁ : (q, a, q₁) ∈ A.trans) (h₂ : (q, a, q₂) ∈ A.trans) :
    q₁ = q₂ := by
  unfold WellFormed wellFormedBool at h
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_true_eq] at h
  rcases h.2 _ h₁ _ h₂ with (hne | hne) | heq
  · exact (hne rfl).elim
  · exact (hne rfl).elim
  · exact heq

/-- Lookup helper for transitions of a `FinDFA`. -/
@[expose]
public def lookupTrans (A : FinDFA) (q a : ℕ) : Option ℕ :=
  (A.trans.find? fun t => decide (t.1 = q) && decide (t.2.1 = a)).map fun t => t.2.2

public theorem lookupTrans_eq_some_iff {A : FinDFA} (h : A.WellFormed) {q a q' : ℕ} :
    A.lookupTrans q a = some q' ↔ (q, a, q') ∈ A.trans := by
  simp only [lookupTrans, Option.map_eq_some_iff, List.find?_eq_some_iff_append]
  constructor
  · rintro ⟨⟨x, y, z⟩, ⟨hcond, xs, ys, happ, -⟩, hval⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    cases hval
    rcases hcond with ⟨rfl, rfl⟩
    rw [happ]
    simp
  · intro hmem
    obtain ⟨t, hfind⟩ : ∃ t, (A.trans.find? fun t =>
        decide (t.1 = q) && decide (t.2.1 = a)) = some t := by
      have hne : (A.trans.find? fun t =>
          decide (t.1 = q) && decide (t.2.1 = a)).isSome :=
        List.find?_isSome.2 ⟨(q, a, q'), hmem, by simp⟩
      exact Option.isSome_iff_exists.1 hne
    have hspec := List.find?_some hfind
    have htmem := List.mem_of_find?_eq_some hfind
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hspec
    rcases t with ⟨x, y, z⟩
    dsimp only at hspec
    rcases hspec with ⟨rfl, rfl⟩
    have := h.trans_det htmem hmem
    subst this
    exact ⟨(x, y, z), List.find?_eq_some_iff_append.1 hfind, rfl⟩

/-- Interpret a well-formed `FinDFA` as a `TransitionGraph` on `Fin A.numAlpha` and
`Fin A.numStates`. -/
@[expose]
public def toTransitionGraph (A : FinDFA) (h : A.WellFormed) :
    TransitionGraph (Fin A.numAlpha) (Fin A.numStates) where
  step q a :=
    match hq : A.lookupTrans q.val a.val with
    | some q' =>
      let hb := h.trans_bounds ((lookupTrans_eq_some_iff h).1 hq)
      some ⟨q', hb.2.2⟩
    | none => none

/-- Interpret a well-formed `FinDFA` as a `SubDFA` of its transition graph. -/
@[expose]
public def toSubDFA (A : FinDFA) (h : A.WellFormed) : SubDFA (A.toTransitionGraph h) where
  init := ⟨A.init, h.init_lt⟩
  accept := { q | q.val ∈ A.accept }

/-- Language of a well-formed `FinDFA` over alphabet `Fin na` (`A.numAlpha = na`). -/
@[expose]
public def languageOf (A : FinDFA) (h : A.WellFormed) {na : ℕ} (ha : A.numAlpha = na) :
    Language (Fin na) :=
  ha ▸ (A.toSubDFA h).language

public theorem wellFormed_of {A : FinDFA}
    (hns : 0 < A.numStates) (hinit : A.init < A.numStates)
    (hacc : ∀ q ∈ A.accept, q < A.numStates)
    (htr : ∀ t ∈ A.trans, t.1 < A.numStates ∧ t.2.1 < A.numAlpha ∧ t.2.2 < A.numStates)
    (hdet : ∀ t₁ ∈ A.trans, ∀ t₂ ∈ A.trans, t₁.1 = t₂.1 → t₁.2.1 = t₂.2.1 → t₁.2.2 = t₂.2.2) :
    A.WellFormed := by
  unfold WellFormed wellFormedBool
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_true_eq]
  refine ⟨⟨⟨⟨hns, hinit⟩, hacc⟩, fun t ht => ?_⟩, fun t₁ ht₁ t₂ ht₂ => ?_⟩
  · have h := htr t ht; exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩
  · by_cases h1 : t₁.1 = t₂.1
    · by_cases h2 : t₁.2.1 = t₂.2.1
      · exact Or.inr (hdet t₁ ht₁ t₂ ht₂ h1 h2)
      · exact Or.inl (Or.inr h2)
    · exact Or.inl (Or.inl h1)

public theorem toTransitionGraph_step_eq_some_iff {A : FinDFA} (h : A.WellFormed)
    (q : Fin A.numStates) (a : Fin A.numAlpha) (q' : Fin A.numStates) :
    (A.toTransitionGraph h).step q a = some q' ↔ (q.val, a.val, q'.val) ∈ A.trans := by
  dsimp only [toTransitionGraph]
  split
  · rename_i q₁ hq
    rw [Option.some.injEq, Fin.ext_iff]
    constructor
    · intro heq; subst heq; exact (lookupTrans_eq_some_iff h).1 hq
    · intro hmem
      have h1 := (lookupTrans_eq_some_iff h).1 hq
      exact h.trans_det h1 hmem
  · rename_i hq
    simp only [reduceCtorEq, false_iff]
    intro hmem
    have := (lookupTrans_eq_some_iff h).2 hmem
    rw [hq] at this; cases this

public theorem mem_languageOf_iff {A : FinDFA} (h : A.WellFormed) {na : ℕ}
    (ha : A.numAlpha = na) (w : List (Fin na)) :
    w ∈ A.languageOf h ha ↔
      ∃ q : Fin A.numStates,
        (A.toTransitionGraph h).evalFrom ⟨A.init, h.init_lt⟩ (w.map (Fin.cast ha.symm)) = some q ∧
        q.val ∈ A.accept := by
  subst ha
  simp only [languageOf, SubDFA.mem_language_iff, toSubDFA, Fin.cast_refl, List.map_id,
    Set.mem_ofPred_eq]

/-! ### Encoding of `FinDFA` -/

/-- Encoding of 3-tuples of binary natural numbers. -/
public abbrev encTriple : (ℕ × ℕ × ℕ) ↪ List Bool :=
  encPair encNat (encPair encNat encNat)

/-- Tuple type representing the fields of `FinDFA`. -/
public abbrev Fields : Type :=
  ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ × ℕ)

/-- Equivalence between `FinDFA` and its tuple of fields. -/
@[expose]
public def fieldsEquiv : FinDFA ≃ Fields where
  toFun A := (A.numAlpha, A.numStates, A.init, A.accept, A.trans)
  invFun t :=
    { numAlpha := t.1
      numStates := t.2.1
      init := t.2.2.1
      accept := t.2.2.2.1
      trans := t.2.2.2.2 }
  left_inv A := by cases A; rfl
  right_inv t := by rcases t with ⟨_, _, _, _, _⟩; rfl

/-- Encoding of `FinDFA.Fields`: alphabet and state counts in unary; initial state, accepting
states, and transitions in binary. -/
public abbrev encFields : Fields ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair encNat
    (encPair (encList encNat) (encList encTriple))))

/-- Canonical bit-string encoding of `FinDFA`. -/
@[expose]
public def encFinDFA : FinDFA ↪ List Bool :=
  fieldsEquiv.toEmbedding.trans encFields

public theorem encFinDFA_apply (A : FinDFA) :
    encFinDFA A = encFields (fieldsEquiv A) := rfl

public theorem numStates_le_length_encFinDFA (A : FinDFA) :
    A.numStates ≤ (encFinDFA A).length := by
  have hlen : (encFinDFA A).length =
      2 * A.numAlpha + 1 + (2 * A.numStates + 1 +
        (2 * (encNat A.init).length + 1 +
          (2 * (encList encNat A.accept).length + 1 +
            (encList encTriple A.trans).length))) := by
    simp [encFinDFA, fieldsEquiv, encUnary_apply]
  omega

private theorem computableInPolyTime_fieldsEquiv :
    ComputableInPolyTime fieldsEquiv encFinDFA encFields :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem computableInPolyTime_fieldsEquiv_symm :
    ComputableInPolyTime fieldsEquiv.symm encFields encFinDFA :=
  ComputableInPolyTime.of_eq fun _ => by simp [encFinDFA]

public theorem computableInPolyTime_numAlpha {α : Type} {enc : α ↪ List Bool} {f : α → FinDFA}
    (hf : ComputableInPolyTime f enc encFinDFA) :
    ComputableInPolyTime (fun x => (f x).numAlpha) enc encUnary :=
  (computableInPolyTime_fieldsEquiv.comp hf).fst'

public theorem computableInPolyTime_numStates {α : Type} {enc : α ↪ List Bool} {f : α → FinDFA}
    (hf : ComputableInPolyTime f enc encFinDFA) :
    ComputableInPolyTime (fun x => (f x).numStates) enc encUnary :=
  (computableInPolyTime_fieldsEquiv.comp hf).snd'.fst'

public theorem computableInPolyTime_init {α : Type} {enc : α ↪ List Bool} {f : α → FinDFA}
    (hf : ComputableInPolyTime f enc encFinDFA) :
    ComputableInPolyTime (fun x => (f x).init) enc encNat :=
  (computableInPolyTime_fieldsEquiv.comp hf).snd'.snd'.fst'

public theorem computableInPolyTime_accept {α : Type} {enc : α ↪ List Bool} {f : α → FinDFA}
    (hf : ComputableInPolyTime f enc encFinDFA) :
    ComputableInPolyTime (fun x => (f x).accept) enc (encList encNat) :=
  (computableInPolyTime_fieldsEquiv.comp hf).snd'.snd'.snd'.fst'

public theorem computableInPolyTime_trans {α : Type} {enc : α ↪ List Bool} {f : α → FinDFA}
    (hf : ComputableInPolyTime f enc encFinDFA) :
    ComputableInPolyTime (fun x => (f x).trans) enc (encList encTriple) :=
  (computableInPolyTime_fieldsEquiv.comp hf).snd'.snd'.snd'.snd'

public theorem computableInPolyTime_mk {α : Type} {enc : α ↪ List Bool}
    {na ns init : α → ℕ} {acc : α → List ℕ} {tr : α → List (ℕ × ℕ × ℕ)}
    (hna : ComputableInPolyTime na enc encUnary)
    (hns : ComputableInPolyTime ns enc encUnary)
    (hinit : ComputableInPolyTime init enc encNat)
    (hacc : ComputableInPolyTime acc enc (encList encNat))
    (htr : ComputableInPolyTime tr enc (encList encTriple)) :
    ComputableInPolyTime (fun x => FinDFA.mk (na x) (ns x) (init x) (acc x) (tr x))
      enc encFinDFA :=
  computableInPolyTime_fieldsEquiv_symm.comp
    (hna.prod (hns.prod (hinit.prod (hacc.prod htr))))

public theorem computableInPolyTime_wellFormedBool :
    ComputableInPolyTime wellFormedBool encFinDFA encBool := by
  have hid := ComputableInPolyTime.id' (encIn := encFinDFA)
  have hna := computableInPolyTime_numAlpha hid
  have hns := computableInPolyTime_numStates hid
  have hnaB : ComputableInPolyTime (fun A : FinDFA => A.numAlpha) encFinDFA encNat :=
    unary_to_binary.comp hna
  have hnsB : ComputableInPolyTime (fun A : FinDFA => A.numStates) encFinDFA encNat :=
    unary_to_binary.comp hns
  have hinit := computableInPolyTime_init hid
  have hacc := computableInPolyTime_accept hid
  have htr := computableInPolyTime_trans hid
  have h1 : ComputableInPolyTime (fun A : FinDFA => decide (0 < A.numStates))
      encFinDFA encBool := binary_pos.comp hnsB
  have h2 : ComputableInPolyTime (fun A : FinDFA => decide (A.init < A.numStates))
      encFinDFA encBool := binary_lt' hinit hnsB
  have h3 : ComputableInPolyTime
      (fun A : FinDFA => A.accept.all fun q => decide (q < A.numStates)) encFinDFA encBool :=
    allWithInput hacc (binary_lt' (snd encFinDFA encNat) (hnsB.comp (fst encFinDFA encNat)))
  have h4 : ComputableInPolyTime (fun A : FinDFA => A.trans.all fun t =>
      decide (t.1 < A.numStates) && decide (t.2.1 < A.numAlpha) &&
      decide (t.2.2 < A.numStates)) encFinDFA encBool := by
    refine allWithInput htr ?_
    have hA := fst encFinDFA encTriple
    have ht := snd encFinDFA encTriple
    exact bool_and' (bool_and'
      (binary_lt' ht.fst' (hnsB.comp hA))
      (binary_lt' ht.snd'.fst' (hnaB.comp hA)))
      (binary_lt' ht.snd'.snd' (hnsB.comp hA))
  have h5 : ComputableInPolyTime (fun A : FinDFA =>
      A.trans.all fun t₁ => A.trans.all fun t₂ =>
        !(decide (t₁.1 = t₂.1) && decide (t₁.2.1 = t₂.2.1)) ||
          decide (t₁.2.2 = t₂.2.2)) encFinDFA encBool := by
    refine allWithInput htr (allWithInput (htr.comp (fst encFinDFA encTriple)) ?_)
    have ht₁ := (fst (encPair encFinDFA encTriple) encTriple).snd'
    have ht₂ := snd (encPair encFinDFA encTriple) encTriple
    exact bool_or'
      (bool_not.comp (bool_and' (decide_eq' ht₁.fst' ht₂.fst')
        (decide_eq' ht₁.snd'.fst' ht₂.snd'.fst')))
      (decide_eq' ht₁.snd'.snd' ht₂.snd'.snd')
  exact bool_and' (bool_and' (bool_and' (bool_and' h1 h2) h3) h4) h5

end FinDFA

/-- An instance of `MinImmersion`: a common alphabet size `|Σ|`, a list of DFAs `A₁, …, A_n` over
`Fin |Σ|`, and a target state bound `N`. -/
@[ext]
public structure MinImmersionInstance where
  /-- Common alphabet size `|Σ|`. -/
  numAlpha : ℕ
  /-- Input DFAs `A₁, …, A_n`. -/
  dfas : List FinDFA
  /-- Upper bound `N` on immersion size. -/
  bound : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Equivalence between `MinImmersionInstance` and its field tuple. -/
@[expose]
public def minImmersionFieldsEquiv :
    MinImmersionInstance ≃ ℕ × List FinDFA × ℕ where
  toFun x := (x.numAlpha, x.dfas, x.bound)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv x := by cases x; rfl
  right_inv t := by rcases t with ⟨_, _, _⟩; rfl

/-- Canonical bit-string encoding of `MinImmersionInstance`: unary alphabet size, framed list of
DFAs, and binary size bound `N`. -/
@[expose]
public def encMinImmersion : MinImmersionInstance ↪ List Bool :=
  minImmersionFieldsEquiv.toEmbedding.trans
    (encPair encUnary (encPair (encList FinDFA.encFinDFA) encNat))

public theorem computableInPolyTime_minImmersion_numAlpha {α : Type} {enc : α ↪ List Bool}
    {f : α → MinImmersionInstance} (hf : ComputableInPolyTime f enc encMinImmersion) :
    ComputableInPolyTime (fun x => (f x).numAlpha) enc encUnary :=
  ((ComputableInPolyTime.of_eq (f := minImmersionFieldsEquiv) fun _ => rfl).comp hf).fst'

public theorem computableInPolyTime_minImmersion_dfas {α : Type} {enc : α ↪ List Bool}
    {f : α → MinImmersionInstance} (hf : ComputableInPolyTime f enc encMinImmersion) :
    ComputableInPolyTime (fun x => (f x).dfas) enc (encList FinDFA.encFinDFA) :=
  ((ComputableInPolyTime.of_eq (f := minImmersionFieldsEquiv) fun _ => rfl).comp hf).snd'.fst'

public theorem computableInPolyTime_minImmersion_bound {α : Type} {enc : α ↪ List Bool}
    {f : α → MinImmersionInstance} (hf : ComputableInPolyTime f enc encMinImmersion) :
    ComputableInPolyTime (fun x => (f x).bound) enc encNat :=
  ((ComputableInPolyTime.of_eq (f := minImmersionFieldsEquiv) fun _ => rfl).comp hf).snd'.snd'

public theorem computableInPolyTime_minImmersion_mk {α : Type} {enc : α ↪ List Bool}
    {na b : α → ℕ} {ds : α → List FinDFA}
    (hna : ComputableInPolyTime na enc encUnary)
    (hds : ComputableInPolyTime ds enc (encList FinDFA.encFinDFA))
    (hb : ComputableInPolyTime b enc encNat) :
    ComputableInPolyTime (fun x => MinImmersionInstance.mk (na x) (ds x) (b x))
      enc encMinImmersion := by
  have hsymm : ComputableInPolyTime minImmersionFieldsEquiv.symm
      (encPair encUnary (encPair (encList FinDFA.encFinDFA) encNat)) encMinImmersion :=
    ComputableInPolyTime.of_eq fun _ => by simp [encMinImmersion]
  exact hsymm.comp (hna.prod (hds.prod hb))

/-- Well-formedness of a `MinImmersionInstance`: every DFA is well-formed over the shared alphabet
`Fin numAlpha`. -/
@[expose]
public def MinImmersionInstance.wellFormedBool (x : MinImmersionInstance) : Bool :=
  x.dfas.all fun A => A.wellFormedBool && decide (A.numAlpha = x.numAlpha)

/-- Propositional well-formedness of a `MinImmersionInstance`. -/
@[expose]
public def MinImmersionInstance.WellFormed (x : MinImmersionInstance) : Prop :=
  x.wellFormedBool = true

public theorem MinImmersionInstance.WellFormed.getElem_wellFormed {x : MinImmersionInstance}
    (h : x.WellFormed) (i : Fin x.dfas.length) : x.dfas[i].WellFormed := by
  unfold WellFormed wellFormedBool at h
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  exact (h x.dfas[i] (List.getElem_mem i.isLt)).1

public theorem MinImmersionInstance.WellFormed.getElem_numAlpha {x : MinImmersionInstance}
    (h : x.WellFormed) (i : Fin x.dfas.length) : x.dfas[i].numAlpha = x.numAlpha := by
  unfold WellFormed wellFormedBool at h
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  exact (h x.dfas[i] (List.getElem_mem i.isLt)).2

/-- The family of languages `L(A₁), …, L(A_n)` of a well-formed `MinImmersionInstance`. -/
@[expose]
public def MinImmersionInstance.languages (x : MinImmersionInstance) (h : x.WellFormed) :
    Fin x.dfas.length → Language (Fin x.numAlpha) :=
  fun i => x.dfas[i].languageOf (h.getElem_wellFormed i) (h.getElem_numAlpha i)

/-- The decision problem `MinImmersion` (Gauwin–Muscholl–Raskin, Section 2.2): given DFAs
`A₁, …, A_n` over a common alphabet and an integer `N`, does there exist an immersion of size at
most `N` for `L(A₁), …, L(A_n)`? -/
@[expose]
public def MinImmersion : Set MinImmersionInstance :=
  { x | ∃ (h : x.WellFormed) (k : ℕ), k ≤ x.bound ∧
      Nonempty (Immersion (x.languages h) (Fin k)) }

public theorem MinImmersionInstance.wellFormed_iff {x : MinImmersionInstance} :
    x.WellFormed ↔ ∀ A ∈ x.dfas, A.WellFormed ∧ A.numAlpha = x.numAlpha := by
  unfold WellFormed wellFormedBool
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  rfl

public theorem MinImmersionInstance.languages_apply (x : MinImmersionInstance) (h : x.WellFormed)
    (i : Fin x.dfas.length) :
    x.languages h i = x.dfas[i].languageOf (h.getElem_wellFormed i) (h.getElem_numAlpha i) := rfl

public theorem mem_MinImmersion_iff (x : MinImmersionInstance) :
    x ∈ MinImmersion ↔
      ∃ (h : x.WellFormed) (k : ℕ), k ≤ x.bound ∧
        Nonempty (Immersion (x.languages h) (Fin k)) := Iff.rfl

end Papers.arxiv_1907_09563

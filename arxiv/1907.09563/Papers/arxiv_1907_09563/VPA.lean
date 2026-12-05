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

public import Mathlib.Computability.Language
public import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod

/-!
# Visibly Pushdown Automata

Formalizes the abstract definitions of Section 2.1 of Gauwin–Muscholl–Raskin (arXiv:1907.09563):
visibly pushdown alphabets `Σ_c ⊎ Σ_r ⊎ Σ_ℓ`, visibly pushdown automata (`VPA`), deterministic
visibly pushdown automata (`DVPA`), configurations and runs (without requiring an empty final
stack), state padding, the stack-alphabet size bound `|Q| · |Σ_c|` (Chervet–Walukiewicz 2007),
dead-state completion, and the symmetric-difference product VPA.
-/

public section

namespace Papers.arxiv_1907_09563

/-! ### Visibly pushdown alphabets and automata -/

/-- A symbol of a visibly pushdown alphabet `Σ_c ⊎ Σ_r ⊎ Σ_ℓ`, partitioned into call, return, and
internal symbols. -/
public inductive VPSymbol (αc αr αl : Type*) where
  /-- A call symbol in `Σ_c` (pushes onto the stack). -/
  | call : αc → VPSymbol αc αr αl
  /-- A return symbol in `Σ_r` (pops from the stack). -/
  | ret : αr → VPSymbol αc αr αl
  /-- An internal symbol in `Σ_ℓ` (leaves the stack unchanged). -/
  | internal : αl → VPSymbol αc αr αl
  deriving DecidableEq, Repr

/-- A configuration `(q, σ)` of a visibly pushdown automaton, where the head of `σ` is the top
of the stack. -/
@[ext]
public structure VPAConfig (Q Γ : Type*) where
  /-- Current control state. -/
  state : Q
  /-- Current stack contents, top-first (`γ :: σ` represents pushing `γ` onto `σ`). -/
  stack : List Γ
  deriving DecidableEq, Repr

/-- A visibly pushdown automaton `⟨Σ̂, Q, I, F, Γ, Δ⟩` with call, return, and internal transition
relations. -/
public structure VPA (αc αr αl Q Γ : Type*) where
  /-- Set of initial states `I ⊆ Q`. -/
  init : Set Q
  /-- Set of accepting (final) states `F ⊆ Q`. -/
  accept : Set Q
  /-- Call transitions `Δ_c ⊆ Q × Σ_c × Q × Γ`. -/
  callTrans : Q → αc → Q → Γ → Prop
  /-- Return transitions `Δ_r ⊆ Q × Σ_r × Γ × Q`. -/
  retTrans : Q → αr → Γ → Q → Prop
  /-- Internal transitions `Δ_ℓ ⊆ Q × Σ_ℓ × Q`. -/
  intTrans : Q → αl → Q → Prop

namespace VPA

variable {αc αr αl Q Γ : Type*}

/-- Single-step configuration transition relation `(q, σ) —a→ (q', σ')`. -/
@[expose]
public def Step (M : VPA αc αr αl Q Γ) :
    VPAConfig Q Γ → VPSymbol αc αr αl → VPAConfig Q Γ → Prop
  | ⟨q, σ⟩, .call a, ⟨q', σ'⟩ => ∃ γ, M.callTrans q a q' γ ∧ σ' = γ :: σ
  | ⟨q, σ⟩, .ret a, ⟨q', σ'⟩ => ∃ γ, σ = γ :: σ' ∧ M.retTrans q a γ q'
  | ⟨q, σ⟩, .internal a, ⟨q', σ'⟩ => M.intTrans q a q' ∧ σ' = σ

/-- Multi-step run relation on words over `VPSymbol αc αr αl`. -/
public inductive Run (M : VPA αc αr αl Q Γ) :
    VPAConfig Q Γ → List (VPSymbol αc αr αl) → VPAConfig Q Γ → Prop
  | nil (c : VPAConfig Q Γ) : M.Run c [] c
  | cons {c₁ c₂ c₃ : VPAConfig Q Γ} {a : VPSymbol αc αr αl} {w : List (VPSymbol αc αr αl)} :
      M.Step c₁ a c₂ → M.Run c₂ w c₃ → M.Run c₁ (a :: w) c₃

/-- The language accepted by a VPA: words `u` admitting a run from `(q₀, ε)` with `q₀ ∈ I` to
`(q_f, σ)` with `q_f ∈ F` and arbitrary final stack `σ ∈ Γ*`. -/
@[expose]
public def language (M : VPA αc αr αl Q Γ) : Language (VPSymbol αc αr αl) :=
  { w | ∃ q₀ ∈ M.init, ∃ qf ∈ M.accept, ∃ σ, M.Run ⟨q₀, []⟩ w ⟨qf, σ⟩ }

/-- Determinism of a VPA: a unique initial state and functional call, return, and internal
transition relations. -/
@[expose]
public def IsDeterministic (M : VPA αc αr αl Q Γ) : Prop :=
  (∃! q₀, q₀ ∈ M.init) ∧
  (∀ q a q₁ γ₁ q₂ γ₂, M.callTrans q a q₁ γ₁ → M.callTrans q a q₂ γ₂ → q₁ = q₂ ∧ γ₁ = γ₂) ∧
  (∀ q a γ q₁ q₂, M.retTrans q a γ q₁ → M.retTrans q a γ q₂ → q₁ = q₂) ∧
  (∀ q a q₁ q₂, M.intTrans q a q₁ → M.intTrans q a q₂ → q₁ = q₂)

public theorem Run.trans {M : VPA αc αr αl Q Γ} {c₁ c₂ c₃ : VPAConfig Q Γ}
    {u v : List (VPSymbol αc αr αl)} (h₁ : M.Run c₁ u c₂) (h₂ : M.Run c₂ v c₃) :
    M.Run c₁ (u ++ v) c₃ := by
  induction h₁ with
  | nil _ => simpa using h₂
  | cons hstep _ ih => exact Run.cons hstep (ih h₂)

public theorem Run.split_append {M : VPA αc αr αl Q Γ} {c₁ c₃ : VPAConfig Q Γ}
    {u v : List (VPSymbol αc αr αl)} (h : M.Run c₁ (u ++ v) c₃) :
    ∃ c₂, M.Run c₁ u c₂ ∧ M.Run c₂ v c₃ := by
  induction u generalizing c₁ with
  | nil => exact ⟨c₁, Run.nil c₁, h⟩
  | cons a u ih =>
    cases h with
    | cons hstep hrest =>
      obtain ⟨c₂, hu, hv⟩ := ih hrest
      exact ⟨c₂, Run.cons hstep hu, hv⟩

public theorem Step.append_stack {M : VPA αc αr αl Q Γ} {q q' : Q} {σ σ' τ : List Γ}
    {a : VPSymbol αc αr αl} (h : M.Step ⟨q, σ⟩ a ⟨q', σ'⟩) :
    M.Step ⟨q, σ ++ τ⟩ a ⟨q', σ' ++ τ⟩ := by
  cases a with
  | call c =>
    rcases h with ⟨γ, htr, rfl⟩
    exact ⟨γ, htr, rfl⟩
  | ret r =>
    rcases h with ⟨γ, rfl, htr⟩
    exact ⟨γ, rfl, htr⟩
  | internal x =>
    rcases h with ⟨htr, rfl⟩
    exact ⟨htr, rfl⟩

public theorem Run.append_stack {M : VPA αc αr αl Q Γ} {q q' : Q} {σ σ' τ : List Γ}
    {w : List (VPSymbol αc αr αl)} (h : M.Run ⟨q, σ⟩ w ⟨q', σ'⟩) :
    M.Run ⟨q, σ ++ τ⟩ w ⟨q', σ' ++ τ⟩ := by
  generalize hc₁ : (⟨q, σ⟩ : VPAConfig Q Γ) = c₁ at h
  generalize hc₂ : (⟨q', σ'⟩ : VPAConfig Q Γ) = c₂ at h
  induction h generalizing q σ q' σ' with
  | nil _ =>
    cases hc₁
    cases hc₂
    exact Run.nil _
  | @cons c₁ c₂ c₃ a w hstep _ ih =>
    cases hc₁
    cases hc₂
    rcases c₂ with ⟨q₂, σ₂⟩
    exact Run.cons (Step.append_stack hstep) (ih rfl rfl)

end VPA

/-! ### Deterministic visibly pushdown automata -/

/-- A deterministic visibly pushdown automaton with partial transition functions. -/
public structure DVPA (αc αr αl Q Γ : Type*) where
  /-- Unique initial state `q₀ ∈ Q`. -/
  init : Q
  /-- Accepting state predicate `F ⊆ Q`. -/
  accept : Q → Prop
  /-- Partial call transition function `Q × Σ_c ⇀ Q × Γ`. -/
  callTrans : Q → αc → Option (Q × Γ)
  /-- Partial return transition function `Q × Σ_r × Γ ⇀ Q`. -/
  retTrans : Q → αr → Γ → Option Q
  /-- Partial internal transition function `Q × Σ_ℓ ⇀ Q`. -/
  intTrans : Q → αl → Option Q

namespace DVPA

variable {αc αr αl Q Γ : Type*}

/-- View a `DVPA` as a `VPA`. -/
@[expose]
public def toVPA (C : DVPA αc αr αl Q Γ) : VPA αc αr αl Q Γ where
  init := {C.init}
  accept := {q | C.accept q}
  callTrans q a q' γ := C.callTrans q a = some (q', γ)
  retTrans q a γ q' := C.retTrans q a γ = some q'
  intTrans q a q' := C.intTrans q a = some q'

public theorem toVPA_isDeterministic (C : DVPA αc αr αl Q Γ) :
    C.toVPA.IsDeterministic := by
  refine ⟨⟨C.init, rfl, fun _ h => h⟩, ?_, ?_, ?_⟩
  · intro q a q₁ γ₁ q₂ γ₂ h₁ h₂
    have h := h₁.symm.trans h₂
    cases h
    exact ⟨rfl, rfl⟩
  · intro q a γ q₁ q₂ h₁ h₂
    have h := h₁.symm.trans h₂
    cases h
    rfl
  · intro q a q₁ q₂ h₁ h₂
    have h := h₁.symm.trans h₂
    cases h
    rfl

/-- Single-step partial transition function of a `DVPA`. -/
@[expose]
public def step (C : DVPA αc αr αl Q Γ) :
    VPAConfig Q Γ → VPSymbol αc αr αl → Option (VPAConfig Q Γ)
  | ⟨q, σ⟩, .call a => (C.callTrans q a).map fun p => ⟨p.1, p.2 :: σ⟩
  | ⟨_, []⟩, .ret _ => none
  | ⟨q, γ :: σ⟩, .ret a => (C.retTrans q a γ).map fun q' => ⟨q', σ⟩
  | ⟨q, σ⟩, .internal a => (C.intTrans q a).map fun q' => ⟨q', σ⟩

/-- Multi-step partial run function of a `DVPA`. -/
@[expose]
public def evalFrom (C : DVPA αc αr αl Q Γ) :
    VPAConfig Q Γ → List (VPSymbol αc αr αl) → Option (VPAConfig Q Γ)
  | c, [] => some c
  | c, a :: w => (C.step c a).bind fun c' => C.evalFrom c' w

public theorem step_eq_some_iff (C : DVPA αc αr αl Q Γ)
    (c c' : VPAConfig Q Γ) (a : VPSymbol αc αr αl) :
    C.step c a = some c' ↔ C.toVPA.Step c a c' := by
  rcases c with ⟨q, σ⟩
  rcases c' with ⟨q', σ'⟩
  cases a with
  | call x =>
    simp only [step, Option.map_eq_some_iff, VPA.Step, toVPA]
    constructor
    · rintro ⟨⟨p₁, p₂⟩, htr, hcfg⟩
      cases hcfg
      exact ⟨p₂, htr, rfl⟩
    · rintro ⟨γ, htr, rfl⟩
      exact ⟨(q', γ), htr, rfl⟩
  | ret x =>
    cases σ with
    | nil => simp [step, VPA.Step]
    | cons γ σ₀ =>
      simp only [step, Option.map_eq_some_iff, VPA.Step, toVPA]
      constructor
      · rintro ⟨r, htr, hcfg⟩
        cases hcfg
        exact ⟨γ, rfl, htr⟩
      · rintro ⟨γ', hcons, htr⟩
        cases hcons
        exact ⟨q', htr, rfl⟩
  | internal x =>
    simp only [step, Option.map_eq_some_iff, VPA.Step, toVPA]
    constructor
    · rintro ⟨r, htr, hcfg⟩
      cases hcfg
      exact ⟨htr, rfl⟩
    · rintro ⟨htr, rfl⟩
      exact ⟨q', htr, rfl⟩

public theorem evalFrom_eq_some_iff (C : DVPA αc αr αl Q Γ)
    (c c' : VPAConfig Q Γ) (w : List (VPSymbol αc αr αl)) :
    C.evalFrom c w = some c' ↔ C.toVPA.Run c w c' := by
  induction w generalizing c with
  | nil =>
    constructor
    · intro h
      cases h
      exact VPA.Run.nil _
    · intro h
      cases h
      rfl
  | cons a w ih =>
    simp only [evalFrom, Option.bind_eq_some_iff]
    constructor
    · rintro ⟨c₂, hstep, hrest⟩
      exact VPA.Run.cons ((step_eq_some_iff C c c₂ a).1 hstep) ((ih c₂).1 hrest)
    · intro h
      cases h with
      | cons hstep hrest =>
        exact ⟨_, (step_eq_some_iff C c _ a).2 hstep, (ih _).2 hrest⟩

/-- Language accepted by a `DVPA`. -/
@[expose]
public def language (C : DVPA αc αr αl Q Γ) : Language (VPSymbol αc αr αl) :=
  C.toVPA.language

public theorem mem_language_iff (C : DVPA αc αr αl Q Γ) (w : List (VPSymbol αc αr αl)) :
    w ∈ C.language ↔ ∃ c, C.evalFrom ⟨C.init, []⟩ w = some c ∧ C.accept c.state := by
  simp only [language, VPA.language, Set.mem_ofPred_eq, toVPA, Set.mem_singleton_iff]
  constructor
  · rintro ⟨q₀, rfl, qf, hacc, σ, hrun⟩
    exact ⟨⟨qf, σ⟩, (evalFrom_eq_some_iff C _ _ w).2 hrun, hacc⟩
  · rintro ⟨⟨qf, σ⟩, heval, hacc⟩
    exact ⟨C.init, rfl, qf, hacc, σ, (evalFrom_eq_some_iff C _ _ w).1 heval⟩

public theorem evalFrom_nil (C : DVPA αc αr αl Q Γ) (c : VPAConfig Q Γ) :
    C.evalFrom c [] = some c := rfl

public theorem evalFrom_cons (C : DVPA αc αr αl Q Γ) (c : VPAConfig Q Γ)
    (a : VPSymbol αc αr αl) (w : List (VPSymbol αc αr αl)) :
    C.evalFrom c (a :: w) = (C.step c a).bind fun c' => C.evalFrom c' w := rfl

public theorem step_call (C : DVPA αc αr αl Q Γ) (q : Q) (σ : List Γ) (c : αc) :
    C.step ⟨q, σ⟩ (.call c) = (C.callTrans q c).map fun p => ⟨p.1, p.2 :: σ⟩ := rfl

public theorem step_ret_nil (C : DVPA αc αr αl Q Γ) (q : Q) (r : αr) :
    C.step ⟨q, []⟩ (.ret r) = none := rfl

public theorem step_ret_cons (C : DVPA αc αr αl Q Γ) (q : Q) (γ : Γ) (σ : List Γ) (r : αr) :
    C.step ⟨q, γ :: σ⟩ (.ret r) = (C.retTrans q r γ).map fun q' => ⟨q', σ⟩ := rfl

public theorem step_internal (C : DVPA αc αr αl Q Γ) (q : Q) (σ : List Γ) (a : αl) :
    C.step ⟨q, σ⟩ (.internal a) = (C.intTrans q a).map fun q' => ⟨q', σ⟩ := rfl

public theorem evalFrom_append (C : DVPA αc αr αl Q Γ) (c : VPAConfig Q Γ)
    (u v : List (VPSymbol αc αr αl)) :
    C.evalFrom c (u ++ v) = (C.evalFrom c u).bind fun c' => C.evalFrom c' v := by
  induction u generalizing c with
  | nil => simp [evalFrom]
  | cons a u ih =>
    simp only [List.cons_append, evalFrom]
    cases C.step c a with
    | none => simp
    | some c' => simp [ih c']

/-! ### Padding a `DVPA` to a larger state space -/

/-- Pad a `DVPA` on `Fin k` to `Fin N` (`k ≤ N`) by adding unreachable dead states. -/
@[expose]
public def pad {k N : ℕ} (hkN : k ≤ N) (C : DVPA αc αr αl (Fin k) Γ) :
    DVPA αc αr αl (Fin N) Γ where
  init := Fin.castLE hkN C.init
  accept q := if h : q.val < k then C.accept ⟨q.val, h⟩ else False
  callTrans q a :=
    if h : q.val < k then
      (C.callTrans ⟨q.val, h⟩ a).map fun p => (Fin.castLE hkN p.1, p.2)
    else none
  retTrans q a γ :=
    if h : q.val < k then
      (C.retTrans ⟨q.val, h⟩ a γ).map (Fin.castLE hkN)
    else none
  intTrans q a :=
    if h : q.val < k then
      (C.intTrans ⟨q.val, h⟩ a).map (Fin.castLE hkN)
    else none

private lemma pad_step {k N : ℕ} (hkN : k ≤ N) (C : DVPA αc αr αl (Fin k) Γ)
    (q : Fin k) (σ : List Γ) (a : VPSymbol αc αr αl) :
    (C.pad hkN).step ⟨Fin.castLE hkN q, σ⟩ a =
      (C.step ⟨q, σ⟩ a).map fun c => ⟨Fin.castLE hkN c.state, c.stack⟩ := by
  cases a with
  | call x =>
    simp only [step, pad, Fin.val_castLE, q.isLt, dite_true, Fin.eta]
    cases C.callTrans q x <;> rfl
  | ret x =>
    cases σ with
    | nil => rfl
    | cons γ σ₀ =>
      simp only [step, pad, Fin.val_castLE, q.isLt, dite_true, Fin.eta]
      cases C.retTrans q x γ <;> rfl
  | internal x =>
    simp only [step, pad, Fin.val_castLE, q.isLt, dite_true, Fin.eta]
    cases C.intTrans q x <;> rfl

private lemma pad_evalFrom {k N : ℕ} (hkN : k ≤ N) (C : DVPA αc αr αl (Fin k) Γ)
    (q : Fin k) (σ : List Γ) (w : List (VPSymbol αc αr αl)) :
    (C.pad hkN).evalFrom ⟨Fin.castLE hkN q, σ⟩ w =
      (C.evalFrom ⟨q, σ⟩ w).map fun c => ⟨Fin.castLE hkN c.state, c.stack⟩ := by
  induction w generalizing q σ with
  | nil => rfl
  | cons a w ih =>
    simp only [evalFrom, pad_step]
    cases C.step ⟨q, σ⟩ a with
    | none => rfl
    | some c' =>
      simp only [Option.map_some, Option.bind_some]
      exact ih c'.state c'.stack

public theorem pad_language {k N : ℕ} (hkN : k ≤ N) (C : DVPA αc αr αl (Fin k) Γ) :
    (C.pad hkN).language = C.language := by
  ext w
  rw [mem_language_iff, mem_language_iff]
  change (∃ c, (C.pad hkN).evalFrom ⟨Fin.castLE hkN C.init, []⟩ w = some c ∧
      (C.pad hkN).accept c.state) ↔ _
  rw [pad_evalFrom]
  simp only [Option.map_eq_some_iff]
  constructor
  · rintro ⟨c, ⟨c₀, heval, rfl⟩, hacc⟩
    have hacc' : C.accept c₀.state := by
      simpa [pad, c₀.state.isLt] using hacc
    exact ⟨c₀, heval, hacc'⟩
  · rintro ⟨c₀, heval, hacc⟩
    refine ⟨⟨Fin.castLE hkN c₀.state, c₀.stack⟩, ⟨c₀, heval, rfl⟩, ?_⟩
    simpa [pad, c₀.state.isLt] using hacc

/-! ### Stack-alphabet bound `|Q| · |Σ_c|` (Chervet–Walukiewicz 2007, Section 2.1) -/

/-- Replacing the stack alphabet `Γ` of a deterministic VPA by `Q × Σ_c` preserves its language
(Section 2.1, p. 4). -/
@[expose]
public def canonicalStack (C : DVPA αc αr αl Q Γ) : DVPA αc αr αl Q (Q × αc) where
  init := C.init
  accept := C.accept
  callTrans q c := (C.callTrans q c).map fun p => (p.1, (q, c))
  retTrans q r gc :=
    (C.callTrans gc.1 gc.2).bind fun p => C.retTrans q r p.2
  intTrans := C.intTrans

private def decodeStack (C : DVPA αc αr αl Q Γ) : List (Q × αc) → Option (List Γ)
  | [] => some []
  | (q, c) :: σ =>
    (C.callTrans q c).bind fun p => (decodeStack C σ).map (p.2 :: ·)

private lemma canonicalStack_evalFrom (C : DVPA αc αr αl Q Γ)
    (q : Q) (σ : List (Q × αc)) (τ : List Γ) (hσ : decodeStack C σ = some τ)
    (w : List (VPSymbol αc αr αl)) :
    (∃ c', C.canonicalStack.evalFrom ⟨q, σ⟩ w = some c' ∧
        ∃ τ', decodeStack C c'.stack = some τ' ∧
          C.evalFrom ⟨q, τ⟩ w = some ⟨c'.state, τ'⟩) ∨
      (C.canonicalStack.evalFrom ⟨q, σ⟩ w = none ∧ C.evalFrom ⟨q, τ⟩ w = none) := by
  induction w generalizing q σ τ with
  | nil =>
    exact Or.inl ⟨⟨q, σ⟩, rfl, τ, hσ, rfl⟩
  | cons a w ih =>
    simp only [evalFrom]
    cases a with
    | call x =>
      simp only [step, canonicalStack]
      cases htr : C.callTrans q x with
      | none => exact Or.inr ⟨rfl, rfl⟩
      | some p =>
        simp only [Option.map_some, Option.bind_some]
        have hdec : decodeStack C ((q, x) :: σ) = some (p.2 :: τ) := by
          simp [decodeStack, htr, hσ]
        exact ih p.1 ((q, x) :: σ) (p.2 :: τ) hdec
    | ret x =>
      cases σ with
      | nil =>
        simp only [decodeStack, Option.some.injEq] at hσ
        subst hσ
        exact Or.inr ⟨rfl, rfl⟩
      | cons gc σ₀ =>
        simp only [decodeStack, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hσ
        rcases hσ with ⟨p, hcall, τ₀, hdec₀, rfl⟩
        simp only [step, canonicalStack, hcall, Option.bind_some]
        cases hret : C.retTrans q x p.2 with
        | none => exact Or.inr ⟨rfl, rfl⟩
        | some q' =>
          simp only [Option.map_some, Option.bind_some]
          exact ih q' σ₀ τ₀ hdec₀
    | internal x =>
      simp only [step, canonicalStack]
      cases hint : C.intTrans q x with
      | none => exact Or.inr ⟨rfl, rfl⟩
      | some q' =>
        simp only [Option.map_some, Option.bind_some]
        exact ih q' σ τ hσ

public theorem canonicalStack_language (C : DVPA αc αr αl Q Γ) :
    C.canonicalStack.language = C.language := by
  ext w
  rw [mem_language_iff, mem_language_iff]
  change (∃ c, C.canonicalStack.evalFrom ⟨C.init, []⟩ w = some c ∧ C.accept c.state) ↔ _
  rcases canonicalStack_evalFrom C C.init [] [] rfl w with
    ⟨c', hc', τ', -, horig⟩ | ⟨hnone₁, hnone₂⟩
  · simp [hc', horig]
  · simp [hnone₁, hnone₂]

/-- Reindex the stack alphabet of a `DVPA` along an equivalence `e : Γ ≃ Γ'`. -/
@[expose]
public def reindexStack {Γ' : Type*} (e : Γ ≃ Γ') (C : DVPA αc αr αl Q Γ) :
    DVPA αc αr αl Q Γ' where
  init := C.init
  accept := C.accept
  callTrans q c := (C.callTrans q c).map fun p => (p.1, e p.2)
  retTrans q r g' := C.retTrans q r (e.symm g')
  intTrans := C.intTrans

private lemma reindexStack_evalFrom {Γ' : Type*} (e : Γ ≃ Γ') (C : DVPA αc αr αl Q Γ)
    (q : Q) (σ : List Γ) (w : List (VPSymbol αc αr αl)) :
    (C.reindexStack e).evalFrom ⟨q, σ.map e⟩ w =
      (C.evalFrom ⟨q, σ⟩ w).map fun c => ⟨c.state, c.stack.map e⟩ := by
  induction w generalizing q σ with
  | nil => rfl
  | cons a w ih =>
    cases a with
    | call c =>
      rw [evalFrom, evalFrom]
      have hst : (C.reindexStack e).step ⟨q, σ.map e⟩ (.call c) =
          (C.callTrans q c).map fun p => ⟨p.1, (p.2 :: σ).map e⟩ := by
        simp [step, reindexStack, Function.comp_def]
      rw [hst]
      simp only [step]
      cases C.callTrans q c with
      | none => rfl
      | some p => exact ih p.1 (p.2 :: σ)
    | ret r =>
      cases σ with
      | nil => simp [evalFrom, step]
      | cons g σ₀ =>
        rw [evalFrom, evalFrom]
        have hst : (C.reindexStack e).step ⟨q, (g :: σ₀).map e⟩ (.ret r) =
            (C.retTrans q r g).map fun q' => ⟨q', σ₀.map e⟩ := by
          simp [step, reindexStack]
        rw [hst]
        simp only [step]
        cases C.retTrans q r g with
        | none => rfl
        | some q' => exact ih q' σ₀
    | internal x =>
      rw [evalFrom, evalFrom]
      have hst : (C.reindexStack e).step ⟨q, σ.map e⟩ (.internal x) =
          (C.intTrans q x).map fun q' => ⟨q', σ.map e⟩ := by
        simp [step, reindexStack]
      rw [hst]
      simp only [step]
      cases C.intTrans q x with
      | none => rfl
      | some q' => exact ih q' σ

public theorem reindexStack_language {Γ' : Type*} (e : Γ ≃ Γ') (C : DVPA αc αr αl Q Γ) :
    (C.reindexStack e).language = C.language := by
  ext w
  rw [mem_language_iff, mem_language_iff]
  change (∃ c, (C.reindexStack e).evalFrom ⟨C.init, []⟩ w = some c ∧ C.accept c.state) ↔ _
  have h := reindexStack_evalFrom e C C.init [] w
  simp only [List.map_nil] at h
  rw [h]
  simp only [Option.map_eq_some_iff]
  constructor
  · rintro ⟨c, ⟨c₀, hev, rfl⟩, hacc⟩
    exact ⟨c₀, hev, hacc⟩
  · rintro ⟨c₀, hev, hacc⟩
    exact ⟨⟨c₀.state, c₀.stack.map e⟩, ⟨c₀, hev, rfl⟩, hacc⟩

/-! ### Dead-state completion and symmetric-difference product VPA -/

/-- Complete a `DVPA` with a single dead state `none : Option Q` and dead stack symbol
`none : Option Γ`. Return transitions on an empty stack remain undefined, matching the VPA
semantics. -/
@[expose]
public def complete (C : DVPA αc αr αl Q Γ) : DVPA αc αr αl (Option Q) (Option Γ) where
  init := some C.init
  accept
    | some q => C.accept q
    | none => False
  callTrans
    | some q, c =>
      match C.callTrans q c with
      | some (q', γ) => some (some q', some γ)
      | none => some (none, none)
    | none, _ => some (none, none)
  retTrans
    | some q, r, some γ =>
      match C.retTrans q r γ with
      | some q' => some (some q')
      | none => some none
    | _, _, _ => some none
  intTrans
    | some q, a =>
      match C.intTrans q a with
      | some q' => some (some q')
      | none => some none
    | none, _ => some none

public theorem complete_init (C : DVPA αc αr αl Q Γ) : C.complete.init = some C.init := rfl

public theorem complete_accept_some (C : DVPA αc αr αl Q Γ) (q : Q) :
    C.complete.accept (some q) = C.accept q := rfl

public theorem complete_accept_none (C : DVPA αc αr αl Q Γ) :
    C.complete.accept none = False := rfl

public theorem complete_callTrans_some (C : DVPA αc αr αl Q Γ) (q : Q) (c : αc) :
    C.complete.callTrans (some q) c =
      match C.callTrans q c with
      | some (q', γ) => some (some q', some γ)
      | none => some (none, none) := rfl

public theorem complete_callTrans_none (C : DVPA αc αr αl Q Γ) (c : αc) :
    C.complete.callTrans none c = some (none, none) := rfl

public theorem complete_retTrans_some_some (C : DVPA αc αr αl Q Γ) (q : Q) (r : αr) (γ : Γ) :
    C.complete.retTrans (some q) r (some γ) =
      match C.retTrans q r γ with
      | some q' => some (some q')
      | none => some none := rfl

public theorem complete_retTrans_some_none (C : DVPA αc αr αl Q Γ) (q : Q) (r : αr) :
    C.complete.retTrans (some q) r none = some none := rfl

public theorem complete_retTrans_none (C : DVPA αc αr αl Q Γ) (r : αr) (g : Option Γ) :
    C.complete.retTrans none r g = some none := rfl

public theorem complete_retTrans_opt_none (C : DVPA αc αr αl Q Γ) (q : Option Q) (r : αr) :
    C.complete.retTrans q r none = some none := by
  cases q <;> rfl

public theorem complete_intTrans_some (C : DVPA αc αr αl Q Γ) (q : Q) (a : αl) :
    C.complete.intTrans (some q) a =
      match C.intTrans q a with
      | some q' => some (some q')
      | none => some none := rfl

public theorem complete_intTrans_none (C : DVPA αc αr αl Q Γ) (a : αl) :
    C.complete.intTrans none a = some none := rfl

/-- Words whose prefixes never have more returns than calls (so a completed DVPA never blocks). -/
@[expose]
public def HasNoUnmatchedReturn : ℕ → List (VPSymbol αc αr αl) → Prop
  | _, [] => True
  | d, .call _ :: w => HasNoUnmatchedReturn (d + 1) w
  | 0, .ret _ :: _ => False
  | d + 1, .ret _ :: w => HasNoUnmatchedReturn d w
  | d, .internal _ :: w => HasNoUnmatchedReturn d w

private lemma complete_step_none_call (C : DVPA αc αr αl Q Γ) (σ : List (Option Γ)) (c : αc) :
    C.complete.step ⟨none, σ⟩ (.call c) = some ⟨none, none :: σ⟩ := rfl

private lemma complete_step_none_ret_nil (C : DVPA αc αr αl Q Γ) (r : αr) :
    C.complete.step ⟨none, []⟩ (.ret r) = none := rfl

private lemma complete_step_none_ret_cons (C : DVPA αc αr αl Q Γ) (g : Option Γ)
    (σ : List (Option Γ)) (r : αr) :
    C.complete.step ⟨none, g :: σ⟩ (.ret r) = some ⟨none, σ⟩ := rfl

private lemma complete_step_none_internal (C : DVPA αc αr αl Q Γ) (σ : List (Option Γ)) (x : αl) :
    C.complete.step ⟨none, σ⟩ (.internal x) = some ⟨none, σ⟩ := rfl

private lemma complete_evalFrom_none (C : DVPA αc αr αl Q Γ) (σ : List (Option Γ))
    (w : List (VPSymbol αc αr αl)) :
    (HasNoUnmatchedReturn σ.length w →
      ∃ σ', C.complete.evalFrom ⟨none, σ⟩ w = some ⟨none, σ'⟩) ∧
    (¬ HasNoUnmatchedReturn σ.length w → C.complete.evalFrom ⟨none, σ⟩ w = none) := by
  induction w generalizing σ with
  | nil =>
    exact ⟨fun _ => ⟨σ, rfl⟩, fun h => (h trivial).elim⟩
  | cons a w ih =>
    cases a with
    | call c =>
      have hlen : (none :: σ).length = σ.length + 1 := rfl
      rw [evalFrom, complete_step_none_call, Option.bind_some]
      simpa only [HasNoUnmatchedReturn, ← hlen] using ih (none :: σ)
    | ret r =>
      cases σ with
      | nil =>
        rw [evalFrom, complete_step_none_ret_nil]
        exact ⟨fun h => False.elim h, fun _ => rfl⟩
      | cons γ σ₀ =>
        rw [evalFrom, complete_step_none_ret_cons, Option.bind_some]
        simpa only [List.length_cons, HasNoUnmatchedReturn] using ih σ₀
    | internal x =>
      rw [evalFrom, complete_step_none_internal, Option.bind_some]
      simpa only [HasNoUnmatchedReturn] using ih σ

private lemma complete_evalFrom_some (C : DVPA αc αr αl Q Γ)
    (q : Q) (σ : List Γ) (w : List (VPSymbol αc αr αl)) :
    (∀ c', C.evalFrom ⟨q, σ⟩ w = some c' →
        C.complete.evalFrom ⟨some q, σ.map some⟩ w = some ⟨some c'.state, c'.stack.map some⟩ ∧
        HasNoUnmatchedReturn σ.length w) ∧
    (C.evalFrom ⟨q, σ⟩ w = none →
      (HasNoUnmatchedReturn σ.length w →
        ∃ σ', C.complete.evalFrom ⟨some q, σ.map some⟩ w = some ⟨none, σ'⟩) ∧
      (¬ HasNoUnmatchedReturn σ.length w →
        C.complete.evalFrom ⟨some q, σ.map some⟩ w = none)) := by
  induction w generalizing q σ with
  | nil =>
    refine ⟨fun c' h => ?_, fun h => by cases h⟩
    cases h
    exact ⟨rfl, trivial⟩
  | cons a w ih =>
    cases a with
    | call c =>
      rw [evalFrom, evalFrom]
      cases htr : C.callTrans q c with
      | none =>
        have hst1 : C.step ⟨q, σ⟩ (.call c) = none := by simp [step, htr]
        have hst2 : C.complete.step ⟨some q, σ.map some⟩ (.call c) =
            some ⟨none, none :: σ.map some⟩ := by simp [step, complete, htr]
        rw [hst1, hst2, Option.bind_none, Option.bind_some]
        refine ⟨fun _ h => (by cases h), fun _ => ?_⟩
        simpa only [HasNoUnmatchedReturn, List.length_cons, List.length_map] using
          complete_evalFrom_none C (none :: σ.map some) w
      | some p =>
        rcases p with ⟨q', γ⟩
        have hst1 : C.step ⟨q, σ⟩ (.call c) = some ⟨q', γ :: σ⟩ := by simp [step, htr]
        have hst2 : C.complete.step ⟨some q, σ.map some⟩ (.call c) =
            some ⟨some q', (γ :: σ).map some⟩ := by simp [step, complete, htr]
        rw [hst1, hst2, Option.bind_some, Option.bind_some]
        simpa only [HasNoUnmatchedReturn, List.length_cons] using ih q' (γ :: σ)
    | ret r =>
      cases σ with
      | nil =>
        rw [evalFrom, evalFrom]
        have hst1 : C.step ⟨q, []⟩ (.ret r) = none := rfl
        have hst2 : C.complete.step ⟨some q, ([] : List Γ).map some⟩ (.ret r) = none := rfl
        rw [hst1, hst2, Option.bind_none, Option.bind_none]
        exact ⟨fun _ h => (by cases h), fun _ => ⟨fun h => False.elim h, fun _ => rfl⟩⟩
      | cons γ σ₀ =>
        rw [evalFrom, evalFrom]
        cases htr : C.retTrans q r γ with
        | none =>
          have hst1 : C.step ⟨q, γ :: σ₀⟩ (.ret r) = none := by simp [step, htr]
          have hst2 : C.complete.step ⟨some q, (γ :: σ₀).map some⟩ (.ret r) =
              some ⟨none, σ₀.map some⟩ := by simp [step, complete, htr]
          rw [hst1, hst2, Option.bind_none, Option.bind_some]
          refine ⟨fun _ h => (by cases h), fun _ => ?_⟩
          simpa only [List.length_cons, HasNoUnmatchedReturn, List.length_map] using
            complete_evalFrom_none C (σ₀.map some) w
        | some q' =>
          have hst1 : C.step ⟨q, γ :: σ₀⟩ (.ret r) = some ⟨q', σ₀⟩ := by simp [step, htr]
          have hst2 : C.complete.step ⟨some q, (γ :: σ₀).map some⟩ (.ret r) =
              some ⟨some q', σ₀.map some⟩ := by simp [step, complete, htr]
          rw [hst1, hst2, Option.bind_some, Option.bind_some]
          simpa only [List.length_cons, HasNoUnmatchedReturn] using ih q' σ₀
    | internal x =>
      rw [evalFrom, evalFrom]
      cases htr : C.intTrans q x with
      | none =>
        have hst1 : C.step ⟨q, σ⟩ (.internal x) = none := by simp [step, htr]
        have hst2 : C.complete.step ⟨some q, σ.map some⟩ (.internal x) =
            some ⟨none, σ.map some⟩ := by simp [step, complete, htr]
        rw [hst1, hst2, Option.bind_none, Option.bind_some]
        refine ⟨fun _ h => (by cases h), fun _ => ?_⟩
        simpa only [HasNoUnmatchedReturn, List.length_map] using
          complete_evalFrom_none C (σ.map some) w
      | some q' =>
        have hst1 : C.step ⟨q, σ⟩ (.internal x) = some ⟨q', σ⟩ := by simp [step, htr]
        have hst2 : C.complete.step ⟨some q, σ.map some⟩ (.internal x) =
            some ⟨some q', σ.map some⟩ := by simp [step, complete, htr]
        rw [hst1, hst2, Option.bind_some, Option.bind_some]
        simpa only [HasNoUnmatchedReturn] using ih q' σ

public theorem complete_language (C : DVPA αc αr αl Q Γ) :
    C.complete.language = C.language := by
  ext w
  rw [mem_language_iff, mem_language_iff]
  change (∃ c, C.complete.evalFrom ⟨some C.init, []⟩ w = some c ∧ C.complete.accept c.state) ↔ _
  have h := complete_evalFrom_some C C.init [] w
  cases hev : C.evalFrom ⟨C.init, []⟩ w with
  | some c' =>
    have hc := (h.1 c' hev).1
    simp only [List.map_nil] at hc
    rw [hc]
    simp [complete]
  | none =>
    simp only [reduceCtorEq, false_and, exists_false, iff_false, not_exists, not_and]
    intro c hc
    by_cases hw : HasNoUnmatchedReturn 0 w
    · obtain ⟨σ', hnone⟩ := (h.2 hev).1 hw
      simp only [List.map_nil] at hnone
      have heq := hc.symm.trans hnone
      cases heq
      exact id
    · have hnone := (h.2 hev).2 hw
      simp only [List.map_nil] at hnone
      rw [hnone] at hc
      cases hc

public theorem complete_evalFrom_isSome_iff (C : DVPA αc αr αl Q Γ)
    (w : List (VPSymbol αc αr αl)) :
    (C.complete.evalFrom ⟨some C.init, []⟩ w).isSome ↔ HasNoUnmatchedReturn 0 w := by
  have h := complete_evalFrom_some C C.init [] w
  cases hev : C.evalFrom ⟨C.init, []⟩ w with
  | some c' =>
    obtain ⟨hc, hw⟩ := h.1 c' hev
    simp only [List.map_nil, List.length_nil] at hc hw
    simp [hc, hw]
  | none =>
    by_cases hw : HasNoUnmatchedReturn 0 w
    · obtain ⟨σ', hc⟩ := (h.2 hev).1 hw
      simp only [List.map_nil] at hc
      simp [hc, hw]
    · have hc := (h.2 hev).2 hw
      simp only [List.map_nil] at hc
      simp [hc, hw]

/-- Product of two completed `DVPA`s accepting the symmetric difference of their languages. -/
@[expose]
public def symmDiff {Q₁ Q₂ Γ₁ Γ₂ : Type*}
    (C₁ : DVPA αc αr αl Q₁ Γ₁) (C₂ : DVPA αc αr αl Q₂ Γ₂) :
    DVPA αc αr αl (Option Q₁ × Option Q₂) (Option Γ₁ × Option Γ₂) where
  init := (some C₁.init, some C₂.init)
  accept p := ¬ (C₁.complete.accept p.1 ↔ C₂.complete.accept p.2)
  callTrans p c :=
    match C₁.complete.callTrans p.1 c, C₂.complete.callTrans p.2 c with
    | some (q₁, g₁), some (q₂, g₂) => some ((q₁, q₂), (g₁, g₂))
    | _, _ => none
  retTrans p r g :=
    match C₁.complete.retTrans p.1 r g.1, C₂.complete.retTrans p.2 r g.2 with
    | some q₁, some q₂ => some (q₁, q₂)
    | _, _ => none
  intTrans p a :=
    match C₁.complete.intTrans p.1 a, C₂.complete.intTrans p.2 a with
    | some q₁, some q₂ => some (q₁, q₂)
    | _, _ => none

public theorem symmDiff_init {Q₁ Q₂ Γ₁ Γ₂ : Type*}
    (C₁ : DVPA αc αr αl Q₁ Γ₁) (C₂ : DVPA αc αr αl Q₂ Γ₂) :
    (symmDiff C₁ C₂).init = (some C₁.init, some C₂.init) := rfl

public theorem symmDiff_accept {Q₁ Q₂ Γ₁ Γ₂ : Type*}
    (C₁ : DVPA αc αr αl Q₁ Γ₁) (C₂ : DVPA αc αr αl Q₂ Γ₂) (p : Option Q₁ × Option Q₂) :
    (symmDiff C₁ C₂).accept p ↔ ¬ (C₁.complete.accept p.1 ↔ C₂.complete.accept p.2) := Iff.rfl

public theorem symmDiff_callTrans {Q₁ Q₂ Γ₁ Γ₂ : Type*}
    (C₁ : DVPA αc αr αl Q₁ Γ₁) (C₂ : DVPA αc αr αl Q₂ Γ₂) (p : Option Q₁ × Option Q₂) (c : αc) :
    (symmDiff C₁ C₂).callTrans p c =
      match C₁.complete.callTrans p.1 c, C₂.complete.callTrans p.2 c with
      | some (q₁, g₁), some (q₂, g₂) => some ((q₁, q₂), (g₁, g₂))
      | _, _ => none := rfl

public theorem symmDiff_retTrans {Q₁ Q₂ Γ₁ Γ₂ : Type*}
    (C₁ : DVPA αc αr αl Q₁ Γ₁) (C₂ : DVPA αc αr αl Q₂ Γ₂) (p : Option Q₁ × Option Q₂) (r : αr)
    (g : Option Γ₁ × Option Γ₂) :
    (symmDiff C₁ C₂).retTrans p r g =
      match C₁.complete.retTrans p.1 r g.1, C₂.complete.retTrans p.2 r g.2 with
      | some q₁, some q₂ => some (q₁, q₂)
      | _, _ => none := rfl

public theorem symmDiff_intTrans {Q₁ Q₂ Γ₁ Γ₂ : Type*}
    (C₁ : DVPA αc αr αl Q₁ Γ₁) (C₂ : DVPA αc αr αl Q₂ Γ₂) (p : Option Q₁ × Option Q₂) (a : αl) :
    (symmDiff C₁ C₂).intTrans p a =
      match C₁.complete.intTrans p.1 a, C₂.complete.intTrans p.2 a with
      | some q₁, some q₂ => some (q₁, q₂)
      | _, _ => none := rfl

private lemma symmDiff_evalFrom {Q₁ Q₂ Γ₁ Γ₂ : Type*}
    (C₁ : DVPA αc αr αl Q₁ Γ₁) (C₂ : DVPA αc αr αl Q₂ Γ₂)
    (s₁ : Option Q₁) (s₂ : Option Q₂) (σ₁ : List (Option Γ₁)) (σ₂ : List (Option Γ₂))
    (hlen : σ₁.length = σ₂.length) (w : List (VPSymbol αc αr αl)) :
    (symmDiff C₁ C₂).evalFrom ⟨(s₁, s₂), σ₁.zip σ₂⟩ w =
      match C₁.complete.evalFrom ⟨s₁, σ₁⟩ w, C₂.complete.evalFrom ⟨s₂, σ₂⟩ w with
      | some c₁, some c₂ => some ⟨(c₁.state, c₂.state), c₁.stack.zip c₂.stack⟩
      | _, _ => none := by
  induction w generalizing s₁ s₂ σ₁ σ₂ with
  | nil => rfl
  | cons a w ih =>
    cases a with
    | call c =>
      have h1 : ∃ q₁ g₁, C₁.complete.callTrans s₁ c = some (q₁, g₁) := by
        cases s₁ with
        | none => exact ⟨none, none, rfl⟩
        | some q =>
          simp only [complete]
          cases C₁.callTrans q c with
          | none => exact ⟨none, none, rfl⟩
          | some p => exact ⟨some p.1, some p.2, rfl⟩
      have h2 : ∃ q₂ g₂, C₂.complete.callTrans s₂ c = some (q₂, g₂) := by
        cases s₂ with
        | none => exact ⟨none, none, rfl⟩
        | some q =>
          simp only [complete]
          cases C₂.callTrans q c with
          | none => exact ⟨none, none, rfl⟩
          | some p => exact ⟨some p.1, some p.2, rfl⟩
      rcases h1 with ⟨q₁, g₁, h1⟩
      rcases h2 with ⟨q₂, g₂, h2⟩
      rw [evalFrom, evalFrom, evalFrom]
      have hst : (symmDiff C₁ C₂).step ⟨(s₁, s₂), σ₁.zip σ₂⟩ (.call c) =
          some ⟨(q₁, q₂), (g₁ :: σ₁).zip (g₂ :: σ₂)⟩ := by
        simp [step, symmDiff, h1, h2]
      have hst1 : C₁.complete.step ⟨s₁, σ₁⟩ (.call c) = some ⟨q₁, g₁ :: σ₁⟩ := by simp [step, h1]
      have hst2 : C₂.complete.step ⟨s₂, σ₂⟩ (.call c) = some ⟨q₂, g₂ :: σ₂⟩ := by simp [step, h2]
      rw [hst, hst1, hst2, Option.bind_some, Option.bind_some, Option.bind_some]
      exact ih q₁ q₂ (g₁ :: σ₁) (g₂ :: σ₂) (by simp [hlen])
    | ret r =>
      cases σ₁ with
      | nil =>
        cases σ₂ with
        | nil => simp [evalFrom, step]
        | cons _ _ => simp at hlen
      | cons g₁ σ₁' =>
        cases σ₂ with
        | nil => simp at hlen
        | cons g₂ σ₂' =>
          have h1 : ∃ q₁, C₁.complete.retTrans s₁ r g₁ = some q₁ := by
            cases s₁ with
            | none => exact ⟨none, rfl⟩
            | some q =>
              cases g₁ with
              | none => exact ⟨none, rfl⟩
              | some γ =>
                simp only [complete]
                cases C₁.retTrans q r γ with
                | none => exact ⟨none, rfl⟩
                | some q' => exact ⟨some q', rfl⟩
          have h2 : ∃ q₂, C₂.complete.retTrans s₂ r g₂ = some q₂ := by
            cases s₂ with
            | none => exact ⟨none, rfl⟩
            | some q =>
              cases g₂ with
              | none => exact ⟨none, rfl⟩
              | some γ =>
                simp only [complete]
                cases C₂.retTrans q r γ with
                | none => exact ⟨none, rfl⟩
                | some q' => exact ⟨some q', rfl⟩
          rcases h1 with ⟨q₁, h1⟩
          rcases h2 with ⟨q₂, h2⟩
          rw [evalFrom, evalFrom, evalFrom]
          have hst : (symmDiff C₁ C₂).step ⟨(s₁, s₂), (g₁ :: σ₁').zip (g₂ :: σ₂')⟩ (.ret r) =
              some ⟨(q₁, q₂), σ₁'.zip σ₂'⟩ := by
            simp [step, symmDiff, h1, h2]
          have hst1 : C₁.complete.step ⟨s₁, g₁ :: σ₁'⟩ (.ret r) = some ⟨q₁, σ₁'⟩ := by
            simp [step, h1]
          have hst2 : C₂.complete.step ⟨s₂, g₂ :: σ₂'⟩ (.ret r) = some ⟨q₂, σ₂'⟩ := by
            simp [step, h2]
          rw [hst, hst1, hst2, Option.bind_some, Option.bind_some, Option.bind_some]
          exact ih q₁ q₂ σ₁' σ₂' (by simpa using hlen)
    | internal x =>
      have h1 : ∃ q₁, C₁.complete.intTrans s₁ x = some q₁ := by
        cases s₁ with
        | none => exact ⟨none, rfl⟩
        | some q =>
          simp only [complete]
          cases C₁.intTrans q x with
          | none => exact ⟨none, rfl⟩
          | some q' => exact ⟨some q', rfl⟩
      have h2 : ∃ q₂, C₂.complete.intTrans s₂ x = some q₂ := by
        cases s₂ with
        | none => exact ⟨none, rfl⟩
        | some q =>
          simp only [complete]
          cases C₂.intTrans q x with
          | none => exact ⟨none, rfl⟩
          | some q' => exact ⟨some q', rfl⟩
      rcases h1 with ⟨q₁, h1⟩
      rcases h2 with ⟨q₂, h2⟩
      rw [evalFrom, evalFrom, evalFrom]
      have hst : (symmDiff C₁ C₂).step ⟨(s₁, s₂), σ₁.zip σ₂⟩ (.internal x) =
          some ⟨(q₁, q₂), σ₁.zip σ₂⟩ := by
        simp [step, symmDiff, h1, h2]
      have hst1 : C₁.complete.step ⟨s₁, σ₁⟩ (.internal x) = some ⟨q₁, σ₁⟩ := by simp [step, h1]
      have hst2 : C₂.complete.step ⟨s₂, σ₂⟩ (.internal x) = some ⟨q₂, σ₂⟩ := by simp [step, h2]
      rw [hst, hst1, hst2, Option.bind_some, Option.bind_some, Option.bind_some]
      exact ih q₁ q₂ σ₁ σ₂ hlen

public theorem symmDiff_language_empty_iff {Q₁ Q₂ Γ₁ Γ₂ : Type*}
    (C₁ : DVPA αc αr αl Q₁ Γ₁) (C₂ : DVPA αc αr αl Q₂ Γ₂) :
    (symmDiff C₁ C₂).language = 0 ↔ C₁.language = C₂.language := by
  rw [← complete_language C₁, ← complete_language C₂]
  constructor
  · intro hempty
    ext w
    have hw : w ∉ (symmDiff C₁ C₂).language := by
      rw [hempty]
      exact Set.notMem_empty w
    rw [mem_language_iff] at hw
    change ¬ ∃ c, (symmDiff C₁ C₂).evalFrom ⟨(some C₁.init, some C₂.init), []⟩ w = some c ∧
      ¬ (C₁.complete.accept c.state.1 ↔ C₂.complete.accept c.state.2) at hw
    push Not at hw
    have hprod := symmDiff_evalFrom C₁ C₂ (some C₁.init) (some C₂.init) [] [] rfl w
    simp only [List.zip_nil_right] at hprod
    have h1 := complete_evalFrom_isSome_iff C₁ w
    have h2 := complete_evalFrom_isSome_iff C₂ w
    cases he1 : C₁.complete.evalFrom ⟨some C₁.init, []⟩ w with
    | none =>
      have hnot : ¬ HasNoUnmatchedReturn 0 w := by simpa [he1] using h1
      have he2 : C₂.complete.evalFrom ⟨some C₂.init, []⟩ w = none := by
        cases h : C₂.complete.evalFrom ⟨some C₂.init, []⟩ w with
        | none => rfl
        | some _ => exact (hnot (h2.1 (by simp [h]))).elim
      rw [mem_language_iff, mem_language_iff]
      change (∃ c, C₁.complete.evalFrom ⟨some C₁.init, []⟩ w = some c ∧
          C₁.complete.accept c.state) ↔
        ∃ c, C₂.complete.evalFrom ⟨some C₂.init, []⟩ w = some c ∧ C₂.complete.accept c.state
      simp [he1, he2]
    | some c₁ =>
      have hok : HasNoUnmatchedReturn 0 w := h1.1 (by simp [he1])
      obtain ⟨c₂, he2⟩ := Option.isSome_iff_exists.1 (h2.2 hok)
      rw [he1, he2] at hprod
      have hiff := hw ⟨(c₁.state, c₂.state), c₁.stack.zip c₂.stack⟩ hprod
      rw [mem_language_iff, mem_language_iff]
      change (∃ c, C₁.complete.evalFrom ⟨some C₁.init, []⟩ w = some c ∧
          C₁.complete.accept c.state) ↔
        ∃ c, C₂.complete.evalFrom ⟨some C₂.init, []⟩ w = some c ∧ C₂.complete.accept c.state
      simp [he1, he2, hiff]
  · intro heq
    ext w
    change w ∈ (symmDiff C₁ C₂).language ↔ False
    rw [iff_false, mem_language_iff]
    change ¬ ∃ c, (symmDiff C₁ C₂).evalFrom ⟨(some C₁.init, some C₂.init), []⟩ w = some c ∧
      ¬ (C₁.complete.accept c.state.1 ↔ C₂.complete.accept c.state.2)
    rintro ⟨c, hc, hneq⟩
    have hprod := symmDiff_evalFrom C₁ C₂ (some C₁.init) (some C₂.init) [] [] rfl w
    simp only [List.zip_nil_right] at hprod
    rw [hprod] at hc
    cases he1 : C₁.complete.evalFrom ⟨some C₁.init, []⟩ w with
    | none => simp [he1] at hc
    | some c₁ =>
      cases he2 : C₂.complete.evalFrom ⟨some C₂.init, []⟩ w with
      | none => simp [he1, he2] at hc
      | some c₂ =>
        simp only [he1, he2, Option.some.injEq] at hc
        subst hc
        have hmem : w ∈ C₁.complete.language ↔ w ∈ C₂.complete.language := by rw [heq]
        rw [mem_language_iff, mem_language_iff] at hmem
        change (∃ c, C₁.complete.evalFrom ⟨some C₁.init, []⟩ w = some c ∧
            C₁.complete.accept c.state) ↔
          ∃ c, C₂.complete.evalFrom ⟨some C₂.init, []⟩ w = some c ∧
            C₂.complete.accept c.state at hmem
        simp only [he1, he2, Option.some.injEq, exists_eq_left'] at hmem
        exact hneq hmem

end DVPA

end Papers.arxiv_1907_09563

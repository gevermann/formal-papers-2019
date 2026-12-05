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
public import Papers.arxiv_1907_09563.VPA
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Foundations.Data.Nat.Bits
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite Encoding of Deterministic VPAs and the `MinVPA` Problem

Defines the concrete finite representation `FinDVPA`, its polynomial-time encoding `encFinDVPA`
and decoder `decoderFinDVPA`, its conversion to/from `DVPA`, encoding-length bounds for
canonical-stack normalization, and the `MinVPA` decision problem (Section 2.1 of
arXiv:1907.09563).
-/

public section

namespace Papers.arxiv_1907_09563

open Turing.MultiTapeTM ComputableInPolyTime

/-- Concrete finite representation of a deterministic visibly pushdown automaton for complexity
statements. -/
@[ext]
public structure FinDVPA where
  /-- Number of call symbols `|Σ_c|`. -/
  numCall : ℕ
  /-- Number of return symbols `|Σ_r|`. -/
  numRet : ℕ
  /-- Number of internal symbols `|Σ_ℓ|`. -/
  numInt : ℕ
  /-- Number of states `|Q|`. -/
  numStates : ℕ
  /-- Number of stack symbols `|Γ|`. -/
  numStack : ℕ
  /-- Initial state index `q₀ < numStates`. -/
  init : ℕ
  /-- List of accepting state indices. -/
  accept : List ℕ
  /-- Call transition table `(q, c, q', γ)`. -/
  callTrans : List (ℕ × ℕ × ℕ × ℕ)
  /-- Return transition table `(q, r, γ, q')`. -/
  retTrans : List (ℕ × ℕ × ℕ × ℕ)
  /-- Internal transition table `(q, a, q')`. -/
  intTrans : List (ℕ × ℕ × ℕ)
  deriving DecidableEq, Repr, Inhabited

namespace FinDVPA

/-- Executable well-formedness check for a `FinDVPA`: positive state count, all indices in bounds,
and deterministic transition tables. -/
@[expose]
public def wellFormedBool (C : FinDVPA) : Bool :=
  decide (0 < C.numStates) &&
  decide (C.init < C.numStates) &&
  (C.accept.all fun q => decide (q < C.numStates)) &&
  (C.callTrans.all fun t =>
    decide (t.1 < C.numStates) && decide (t.2.1 < C.numCall) &&
    decide (t.2.2.1 < C.numStates) && decide (t.2.2.2 < C.numStack)) &&
  (C.retTrans.all fun t =>
    decide (t.1 < C.numStates) && decide (t.2.1 < C.numRet) &&
    decide (t.2.2.1 < C.numStack) && decide (t.2.2.2 < C.numStates)) &&
  (C.intTrans.all fun t =>
    decide (t.1 < C.numStates) && decide (t.2.1 < C.numInt) &&
    decide (t.2.2 < C.numStates)) &&
  (C.callTrans.all fun t₁ => C.callTrans.all fun t₂ =>
    !(decide (t₁.1 = t₂.1) && decide (t₁.2.1 = t₂.2.1)) ||
      (decide (t₁.2.2.1 = t₂.2.2.1) && decide (t₁.2.2.2 = t₂.2.2.2))) &&
  (C.retTrans.all fun t₁ => C.retTrans.all fun t₂ =>
    !(decide (t₁.1 = t₂.1) && decide (t₁.2.1 = t₂.2.1) && decide (t₁.2.2.1 = t₂.2.2.1)) ||
      decide (t₁.2.2.2 = t₂.2.2.2)) &&
  (C.intTrans.all fun t₁ => C.intTrans.all fun t₂ =>
    !(decide (t₁.1 = t₂.1) && decide (t₁.2.1 = t₂.2.1)) || decide (t₁.2.2 = t₂.2.2))

/-- Propositional well-formedness of a `FinDVPA`. -/
@[expose]
public def WellFormed (C : FinDVPA) : Prop :=
  C.wellFormedBool = true

public theorem WellFormed.init_lt {C : FinDVPA} (h : C.WellFormed) : C.init < C.numStates := by
  unfold WellFormed wellFormedBool at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.1.1.1.2

public theorem WellFormed.numStates_pos {C : FinDVPA} (h : C.WellFormed) : 0 < C.numStates := by
  unfold WellFormed wellFormedBool at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.1.1.1.1

public theorem WellFormed.callTrans_bounds {C : FinDVPA} (h : C.WellFormed)
    {q c q' γ : ℕ} (ht : (q, c, q', γ) ∈ C.callTrans) :
    q < C.numStates ∧ c < C.numCall ∧ q' < C.numStates ∧ γ < C.numStack := by
  unfold WellFormed wellFormedBool at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  have h1 := h.1.1.1.1.1.2 _ ht
  exact ⟨h1.1.1.1, h1.1.1.2, h1.1.2, h1.2⟩

public theorem WellFormed.retTrans_bounds {C : FinDVPA} (h : C.WellFormed)
    {q r γ q' : ℕ} (ht : (q, r, γ, q') ∈ C.retTrans) :
    q < C.numStates ∧ r < C.numRet ∧ γ < C.numStack ∧ q' < C.numStates := by
  unfold WellFormed wellFormedBool at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  have h1 := h.1.1.1.1.2 _ ht
  exact ⟨h1.1.1.1, h1.1.1.2, h1.1.2, h1.2⟩

public theorem WellFormed.intTrans_bounds {C : FinDVPA} (h : C.WellFormed)
    {q a q' : ℕ} (ht : (q, a, q') ∈ C.intTrans) :
    q < C.numStates ∧ a < C.numInt ∧ q' < C.numStates := by
  unfold WellFormed wellFormedBool at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  have h1 := h.1.1.1.2 _ ht
  exact ⟨h1.1.1, h1.1.2, h1.2⟩

public theorem WellFormed.callTrans_det {C : FinDVPA} (h : C.WellFormed)
    {q c q₁ γ₁ q₂ γ₂ : ℕ}
    (h₁ : (q, c, q₁, γ₁) ∈ C.callTrans) (h₂ : (q, c, q₂, γ₂) ∈ C.callTrans) :
    q₁ = q₂ ∧ γ₁ = γ₂ := by
  unfold WellFormed wellFormedBool at h
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_true_eq] at h
  have hd := h.1.1.2 _ h₁ _ h₂
  rcases hd with (hne | hne) | heq
  · exact (hne rfl).elim
  · exact (hne rfl).elim
  · exact heq

public theorem WellFormed.retTrans_det {C : FinDVPA} (h : C.WellFormed)
    {q r γ q₁ q₂ : ℕ}
    (h₁ : (q, r, γ, q₁) ∈ C.retTrans) (h₂ : (q, r, γ, q₂) ∈ C.retTrans) :
    q₁ = q₂ := by
  unfold WellFormed wellFormedBool at h
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_true_eq] at h
  have hd := h.1.2 _ h₁ _ h₂
  rcases hd with ((hne | hne) | hne) | heq
  · exact (hne rfl).elim
  · exact (hne rfl).elim
  · exact (hne rfl).elim
  · exact heq

public theorem WellFormed.intTrans_det {C : FinDVPA} (h : C.WellFormed)
    {q a q₁ q₂ : ℕ}
    (h₁ : (q, a, q₁) ∈ C.intTrans) (h₂ : (q, a, q₂) ∈ C.intTrans) :
    q₁ = q₂ := by
  unfold WellFormed wellFormedBool at h
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_true_eq] at h
  have hd := h.2 _ h₁ _ h₂
  rcases hd with (hne | hne) | heq
  · exact (hne rfl).elim
  · exact (hne rfl).elim
  · exact heq

/-- Lookup helper for call transitions of a `FinDVPA`. -/
@[expose]
public def lookupCall (C : FinDVPA) (q c : ℕ) : Option (ℕ × ℕ) :=
  (C.callTrans.find? fun t => decide (t.1 = q) && decide (t.2.1 = c)).map fun t =>
    (t.2.2.1, t.2.2.2)

/-- Lookup helper for return transitions of a `FinDVPA`. -/
@[expose]
public def lookupRet (C : FinDVPA) (q r γ : ℕ) : Option ℕ :=
  (C.retTrans.find? fun t =>
    decide (t.1 = q) && decide (t.2.1 = r) && decide (t.2.2.1 = γ)).map fun t => t.2.2.2

/-- Lookup helper for internal transitions of a `FinDVPA`. -/
@[expose]
public def lookupInt (C : FinDVPA) (q a : ℕ) : Option ℕ :=
  (C.intTrans.find? fun t => decide (t.1 = q) && decide (t.2.1 = a)).map fun t => t.2.2

public theorem lookupCall_eq_some_iff {C : FinDVPA} (h : C.WellFormed) {q c q' γ : ℕ} :
    C.lookupCall q c = some (q', γ) ↔ (q, c, q', γ) ∈ C.callTrans := by
  simp only [lookupCall, Option.map_eq_some_iff, List.find?_eq_some_iff_append]
  constructor
  · rintro ⟨⟨a, b, d, e⟩, ⟨hcond, xs, ys, happ, -⟩, hpair⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    cases hpair
    rcases hcond with ⟨rfl, rfl⟩
    rw [happ]
    simp
  · intro hmem
    obtain ⟨t, hfind⟩ : ∃ t, (C.callTrans.find? fun t =>
        decide (t.1 = q) && decide (t.2.1 = c)) = some t := by
      have hne : (C.callTrans.find? fun t =>
          decide (t.1 = q) && decide (t.2.1 = c)).isSome :=
        List.find?_isSome.2 ⟨(q, c, q', γ), hmem, by simp⟩
      exact Option.isSome_iff_exists.1 hne
    have hspec := List.find?_some hfind
    have htmem := List.mem_of_find?_eq_some hfind
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hspec
    rcases t with ⟨a, b, d, e⟩
    dsimp only at hspec
    rcases hspec with ⟨rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := h.callTrans_det htmem hmem
    exact ⟨(a, b, d, e), List.find?_eq_some_iff_append.1 hfind, rfl⟩

public theorem lookupRet_eq_some_iff {C : FinDVPA} (h : C.WellFormed) {q r γ q' : ℕ} :
    C.lookupRet q r γ = some q' ↔ (q, r, γ, q') ∈ C.retTrans := by
  simp only [lookupRet, Option.map_eq_some_iff, List.find?_eq_some_iff_append]
  constructor
  · rintro ⟨⟨a, b, d, e⟩, ⟨hcond, xs, ys, happ, -⟩, hval⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    cases hval
    rcases hcond with ⟨⟨rfl, rfl⟩, rfl⟩
    rw [happ]
    simp
  · intro hmem
    obtain ⟨t, hfind⟩ : ∃ t, (C.retTrans.find? fun t =>
        decide (t.1 = q) && decide (t.2.1 = r) && decide (t.2.2.1 = γ)) = some t := by
      have hne : (C.retTrans.find? fun t =>
          decide (t.1 = q) && decide (t.2.1 = r) && decide (t.2.2.1 = γ)).isSome :=
        List.find?_isSome.2 ⟨(q, r, γ, q'), hmem, by simp⟩
      exact Option.isSome_iff_exists.1 hne
    have hspec := List.find?_some hfind
    have htmem := List.mem_of_find?_eq_some hfind
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hspec
    rcases t with ⟨a, b, d, e⟩
    dsimp only at hspec
    rcases hspec with ⟨⟨rfl, rfl⟩, rfl⟩
    have := h.retTrans_det htmem hmem
    subst this
    exact ⟨(a, b, d, e), List.find?_eq_some_iff_append.1 hfind, rfl⟩

public theorem lookupInt_eq_some_iff {C : FinDVPA} (h : C.WellFormed) {q a q' : ℕ} :
    C.lookupInt q a = some q' ↔ (q, a, q') ∈ C.intTrans := by
  simp only [lookupInt, Option.map_eq_some_iff, List.find?_eq_some_iff_append]
  constructor
  · rintro ⟨⟨x, y, z⟩, ⟨hcond, xs, ys, happ, -⟩, hval⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    cases hval
    rcases hcond with ⟨rfl, rfl⟩
    rw [happ]
    simp
  · intro hmem
    obtain ⟨t, hfind⟩ : ∃ t, (C.intTrans.find? fun t =>
        decide (t.1 = q) && decide (t.2.1 = a)) = some t := by
      have hne : (C.intTrans.find? fun t =>
          decide (t.1 = q) && decide (t.2.1 = a)).isSome :=
        List.find?_isSome.2 ⟨(q, a, q'), hmem, by simp⟩
      exact Option.isSome_iff_exists.1 hne
    have hspec := List.find?_some hfind
    have htmem := List.mem_of_find?_eq_some hfind
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hspec
    rcases t with ⟨x, y, z⟩
    dsimp only at hspec
    rcases hspec with ⟨rfl, rfl⟩
    have := h.intTrans_det htmem hmem
    subst this
    exact ⟨(x, y, z), List.find?_eq_some_iff_append.1 hfind, rfl⟩

/-- Interpret a well-formed `FinDVPA` as a mathematical `DVPA` on `Fin` carriers. -/
@[expose]
public def toDVPA (C : FinDVPA) (h : C.WellFormed) :
    DVPA (Fin C.numCall) (Fin C.numRet) (Fin C.numInt) (Fin C.numStates) (Fin C.numStack) where
  init := ⟨C.init, h.init_lt⟩
  accept q := q.val ∈ C.accept
  callTrans q c :=
    match hq : C.lookupCall q.val c.val with
    | some (q', γ) =>
      let hb := h.callTrans_bounds ((lookupCall_eq_some_iff h).1 hq)
      some (⟨q', hb.2.2.1⟩, ⟨γ, hb.2.2.2⟩)
    | none => none
  retTrans q r γ :=
    match hq : C.lookupRet q.val r.val γ.val with
    | some q' =>
      let hb := h.retTrans_bounds ((lookupRet_eq_some_iff h).1 hq)
      some ⟨q', hb.2.2.2⟩
    | none => none
  intTrans q a :=
    match hq : C.lookupInt q.val a.val with
    | some q' =>
      let hb := h.intTrans_bounds ((lookupInt_eq_some_iff h).1 hq)
      some ⟨q', hb.2.2⟩
    | none => none

public theorem wellFormed_of {C : FinDVPA}
    (hns : 0 < C.numStates) (hinit : C.init < C.numStates)
    (hacc : ∀ q ∈ C.accept, q < C.numStates)
    (hcallB : ∀ t ∈ C.callTrans,
      t.1 < C.numStates ∧ t.2.1 < C.numCall ∧ t.2.2.1 < C.numStates ∧ t.2.2.2 < C.numStack)
    (hretB : ∀ t ∈ C.retTrans,
      t.1 < C.numStates ∧ t.2.1 < C.numRet ∧ t.2.2.1 < C.numStack ∧ t.2.2.2 < C.numStates)
    (hintB : ∀ t ∈ C.intTrans, t.1 < C.numStates ∧ t.2.1 < C.numInt ∧ t.2.2 < C.numStates)
    (hcallD : ∀ t₁ ∈ C.callTrans, ∀ t₂ ∈ C.callTrans,
      t₁.1 = t₂.1 → t₁.2.1 = t₂.2.1 → t₁.2.2.1 = t₂.2.2.1 ∧ t₁.2.2.2 = t₂.2.2.2)
    (hretD : ∀ t₁ ∈ C.retTrans, ∀ t₂ ∈ C.retTrans,
      t₁.1 = t₂.1 → t₁.2.1 = t₂.2.1 → t₁.2.2.1 = t₂.2.2.1 → t₁.2.2.2 = t₂.2.2.2)
    (hintD : ∀ t₁ ∈ C.intTrans, ∀ t₂ ∈ C.intTrans,
      t₁.1 = t₂.1 → t₁.2.1 = t₂.2.1 → t₁.2.2 = t₂.2.2) :
    C.WellFormed := by
  unfold WellFormed wellFormedBool
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨hns, hinit⟩, hacc⟩, fun t ht => ?_⟩, fun t ht => ?_⟩, fun t ht => ?_⟩,
    fun t₁ ht₁ t₂ ht₂ => ?_⟩, fun t₁ ht₁ t₂ ht₂ => ?_⟩, fun t₁ ht₁ t₂ ht₂ => ?_⟩
  · have h := hcallB t ht; exact ⟨⟨⟨h.1, h.2.1⟩, h.2.2.1⟩, h.2.2.2⟩
  · have h := hretB t ht; exact ⟨⟨⟨h.1, h.2.1⟩, h.2.2.1⟩, h.2.2.2⟩
  · have h := hintB t ht; exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩
  · by_cases h1 : t₁.1 = t₂.1
    · by_cases h2 : t₁.2.1 = t₂.2.1
      · exact Or.inr (hcallD t₁ ht₁ t₂ ht₂ h1 h2)
      · exact Or.inl (Or.inr h2)
    · exact Or.inl (Or.inl h1)
  · by_cases h1 : t₁.1 = t₂.1
    · by_cases h2 : t₁.2.1 = t₂.2.1
      · by_cases h3 : t₁.2.2.1 = t₂.2.2.1
        · exact Or.inr (hretD t₁ ht₁ t₂ ht₂ h1 h2 h3)
        · exact Or.inl (Or.inr h3)
      · exact Or.inl (Or.inl (Or.inr h2))
    · exact Or.inl (Or.inl (Or.inl h1))
  · by_cases h1 : t₁.1 = t₂.1
    · by_cases h2 : t₁.2.1 = t₂.2.1
      · exact Or.inr (hintD t₁ ht₁ t₂ ht₂ h1 h2)
      · exact Or.inl (Or.inr h2)
    · exact Or.inl (Or.inl h1)

public theorem toDVPA_init (C : FinDVPA) (h : C.WellFormed) :
    (C.toDVPA h).init = ⟨C.init, h.init_lt⟩ := rfl

public theorem toDVPA_accept (C : FinDVPA) (h : C.WellFormed) (q : Fin C.numStates) :
    (C.toDVPA h).accept q ↔ q.val ∈ C.accept := Iff.rfl

public theorem toDVPA_callTrans_eq_some_iff {C : FinDVPA} (h : C.WellFormed)
    (q : Fin C.numStates) (c : Fin C.numCall) (q' : Fin C.numStates) (γ : Fin C.numStack) :
    (C.toDVPA h).callTrans q c = some (q', γ) ↔ (q.val, c.val, q'.val, γ.val) ∈ C.callTrans := by
  dsimp only [toDVPA]
  split
  · rename_i q₁ γ₁ hq
    rw [Option.some.injEq, Prod.mk.injEq, Fin.ext_iff, Fin.ext_iff]
    constructor
    · rintro ⟨rfl, rfl⟩; exact (lookupCall_eq_some_iff h).1 hq
    · intro hmem
      have h1 := (lookupCall_eq_some_iff h).1 hq
      exact h.callTrans_det h1 hmem
  · rename_i hq
    simp only [reduceCtorEq, false_iff]
    intro hmem
    have := (lookupCall_eq_some_iff h).2 hmem
    rw [hq] at this; cases this

public theorem toDVPA_retTrans_eq_some_iff {C : FinDVPA} (h : C.WellFormed)
    (q : Fin C.numStates) (r : Fin C.numRet) (γ : Fin C.numStack) (q' : Fin C.numStates) :
    (C.toDVPA h).retTrans q r γ = some q' ↔ (q.val, r.val, γ.val, q'.val) ∈ C.retTrans := by
  dsimp only [toDVPA]
  split
  · rename_i q₁ hq
    rw [Option.some.injEq, Fin.ext_iff]
    constructor
    · intro heq; subst heq; exact (lookupRet_eq_some_iff h).1 hq
    · intro hmem
      have h1 := (lookupRet_eq_some_iff h).1 hq
      exact h.retTrans_det h1 hmem
  · rename_i hq
    simp only [reduceCtorEq, false_iff]
    intro hmem
    have := (lookupRet_eq_some_iff h).2 hmem
    rw [hq] at this; cases this

public theorem toDVPA_intTrans_eq_some_iff {C : FinDVPA} (h : C.WellFormed)
    (q : Fin C.numStates) (a : Fin C.numInt) (q' : Fin C.numStates) :
    (C.toDVPA h).intTrans q a = some q' ↔ (q.val, a.val, q'.val) ∈ C.intTrans := by
  dsimp only [toDVPA]
  split
  · rename_i q₁ hq
    rw [Option.some.injEq, Fin.ext_iff]
    constructor
    · intro heq; subst heq; exact (lookupInt_eq_some_iff h).1 hq
    · intro hmem
      have h1 := (lookupInt_eq_some_iff h).1 hq
      exact h.intTrans_det h1 hmem
  · rename_i hq
    simp only [reduceCtorEq, false_iff]
    intro hmem
    have := (lookupInt_eq_some_iff h).2 hmem
    rw [hq] at this; cases this

/-- Construct a well-formed `FinDVPA` from any `DVPA` on `Fin` carriers. -/
@[expose]
public noncomputable def ofDVPA {nc nr nl ns ng : ℕ} (_hns : 0 < ns)
    (C : DVPA (Fin nc) (Fin nr) (Fin nl) (Fin ns) (Fin ng)) : FinDVPA := by
  classical
  exact
    { numCall := nc
      numRet := nr
      numInt := nl
      numStates := ns
      numStack := ng
      init := C.init.val
      accept := (List.finRange ns).filterMap fun q => if C.accept q then some q.val else none
      callTrans := (List.finRange ns).flatMap fun q =>
        (List.finRange nc).filterMap fun c =>
          (C.callTrans q c).map fun p => (q.val, c.val, p.1.val, p.2.val)
      retTrans := (List.finRange ns).flatMap fun q =>
        (List.finRange nr).flatMap fun r =>
          (List.finRange ng).filterMap fun g =>
            (C.retTrans q r g).map fun q' => (q.val, r.val, g.val, q'.val)
      intTrans := (List.finRange ns).flatMap fun q =>
        (List.finRange nl).filterMap fun a =>
          (C.intTrans q a).map fun q' => (q.val, a.val, q'.val) }

public theorem ofDVPA_wellFormed {nc nr nl ns ng : ℕ} (hns : 0 < ns)
    (C : DVPA (Fin nc) (Fin nr) (Fin nl) (Fin ns) (Fin ng)) :
    (ofDVPA hns C).WellFormed := by
  classical
  unfold WellFormed wellFormedBool ofDVPA
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_filterMap, List.mem_flatMap,
    List.mem_finRange, true_and, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not, decide_eq_true_eq, Option.map_eq_some_iff]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨hns, C.init.isLt⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rintro _ ⟨q, hq⟩
    split_ifs at hq
    cases hq; exact q.isLt
  · rintro _ ⟨q, c, p, -, rfl⟩
    exact ⟨⟨⟨q.isLt, c.isLt⟩, p.1.isLt⟩, p.2.isLt⟩
  · rintro _ ⟨q, r, g, q', -, rfl⟩
    exact ⟨⟨⟨q.isLt, r.isLt⟩, g.isLt⟩, q'.isLt⟩
  · rintro _ ⟨q, a, q', -, rfl⟩
    exact ⟨⟨q.isLt, a.isLt⟩, q'.isLt⟩
  · rintro _ ⟨q₁, c₁, p₁, hp₁, rfl⟩ _ ⟨q₂, c₂, p₂, hp₂, rfl⟩
    by_cases hq : q₁.val = q₂.val
    · by_cases hc : c₁.val = c₂.val
      · have hq' : q₁ = q₂ := Fin.ext hq
        have hc' : c₁ = c₂ := Fin.ext hc
        subst hq'; subst hc'
        have hp := hp₁.symm.trans hp₂
        cases hp
        exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl (Or.inr hc)
    · exact Or.inl (Or.inl hq)
  · rintro _ ⟨q₁, r₁, g₁, q₁', hp₁, rfl⟩ _ ⟨q₂, r₂, g₂, q₂', hp₂, rfl⟩
    by_cases hq : q₁.val = q₂.val
    · by_cases hr : r₁.val = r₂.val
      · by_cases hg : g₁.val = g₂.val
        · have hq' : q₁ = q₂ := Fin.ext hq
          have hr' : r₁ = r₂ := Fin.ext hr
          have hg' : g₁ = g₂ := Fin.ext hg
          subst hq'; subst hr'; subst hg'
          have hp := hp₁.symm.trans hp₂
          cases hp
          exact Or.inr rfl
        · exact Or.inl (Or.inr hg)
      · exact Or.inl (Or.inl (Or.inr hr))
    · exact Or.inl (Or.inl (Or.inl hq))
  · rintro _ ⟨q₁, a₁, q₁', hp₁, rfl⟩ _ ⟨q₂, a₂, q₂', hp₂, rfl⟩
    by_cases hq : q₁.val = q₂.val
    · by_cases ha : a₁.val = a₂.val
      · have hq' : q₁ = q₂ := Fin.ext hq
        have ha' : a₁ = a₂ := Fin.ext ha
        subst hq'; subst ha'
        have hp := hp₁.symm.trans hp₂
        cases hp
        exact Or.inr rfl
      · exact Or.inl (Or.inr ha)
    · exact Or.inl (Or.inl hq)

public theorem ofDVPA_toDVPA {nc nr nl ns ng : ℕ} (hns : 0 < ns)
    (C : DVPA (Fin nc) (Fin nr) (Fin nl) (Fin ns) (Fin ng)) :
    (ofDVPA hns C).toDVPA (ofDVPA_wellFormed hns C) = C := by
  classical
  have hwf := ofDVPA_wellFormed hns C
  cases C with
  | mk init accept callTrans retTrans intTrans =>
    dsimp only [toDVPA]
    congr 1
    · funext q
      apply propext
      simp only [ofDVPA, List.mem_filterMap, List.mem_finRange, true_and]
      constructor
      · rintro ⟨q', hq'⟩
        split_ifs at hq' with hacc
        have hval : q'.val = q.val := Option.some.inj hq'
        exact (Fin.ext hval) ▸ hacc
      · intro hacc
        exact ⟨q, by simp [hacc]⟩
    · funext q c
      split
      · rename_i q' γ hlook
        have hmem := (lookupCall_eq_some_iff hwf).1 hlook
        simp only [ofDVPA, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and,
          Option.map_eq_some_iff] at hmem
        rcases hmem with ⟨q₁, c₁, ⟨q₁', γ₁⟩, htr, heq⟩
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨hq1, hc1, hq1', hg1⟩
        have hq1e : q₁ = q := Fin.ext hq1
        have hc1e : c₁ = c := Fin.ext hc1
        subst hq1e; subst hc1e
        rw [htr]
        congr 1
        exact Prod.ext (Fin.ext hq1'.symm) (Fin.ext hg1.symm)
      · rename_i hlook
        symm
        cases htr : callTrans q c with
        | none => rfl
        | some p =>
          have hmem : (q.val, c.val, p.1.val, p.2.val) ∈ (ofDVPA hns
              ⟨init, accept, callTrans, retTrans, intTrans⟩).callTrans := by
            simp only [ofDVPA, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and,
              Option.map_eq_some_iff]
            exact ⟨q, c, p, htr, rfl⟩
          have hsome := (lookupCall_eq_some_iff hwf).2 hmem
          rw [hlook] at hsome
          cases hsome
    · funext q r γ
      split
      · rename_i q' hlook
        have hmem := (lookupRet_eq_some_iff hwf).1 hlook
        simp only [ofDVPA, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and,
          Option.map_eq_some_iff] at hmem
        rcases hmem with ⟨q₁, r₁, γ₁, q₁', htr, heq⟩
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨hq1, hr1, hg1, hq1'⟩
        have hq1e : q₁ = q := Fin.ext hq1
        have hr1e : r₁ = r := Fin.ext hr1
        have hg1e : γ₁ = γ := Fin.ext hg1
        subst hq1e; subst hr1e; subst hg1e
        rw [htr]
        congr 1
        exact Fin.ext hq1'.symm
      · rename_i hlook
        symm
        cases htr : retTrans q r γ with
        | none => rfl
        | some q' =>
          have hmem : (q.val, r.val, γ.val, q'.val) ∈ (ofDVPA hns
              ⟨init, accept, callTrans, retTrans, intTrans⟩).retTrans := by
            simp only [ofDVPA, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and,
              Option.map_eq_some_iff]
            exact ⟨q, r, γ, q', htr, rfl⟩
          have hsome := (lookupRet_eq_some_iff hwf).2 hmem
          rw [hlook] at hsome
          cases hsome
    · funext q a
      split
      · rename_i q' hlook
        have hmem := (lookupInt_eq_some_iff hwf).1 hlook
        simp only [ofDVPA, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and,
          Option.map_eq_some_iff] at hmem
        rcases hmem with ⟨q₁, a₁, q₁', htr, heq⟩
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨hq1, ha1, hq1'⟩
        have hq1e : q₁ = q := Fin.ext hq1
        have ha1e : a₁ = a := Fin.ext ha1
        subst hq1e; subst ha1e
        rw [htr]
        congr 1
        exact Fin.ext hq1'.symm
      · rename_i hlook
        symm
        cases htr : intTrans q a with
        | none => rfl
        | some q' =>
          have hmem : (q.val, a.val, q'.val) ∈ (ofDVPA hns
              ⟨init, accept, callTrans, retTrans, intTrans⟩).intTrans := by
            simp only [ofDVPA, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and,
              Option.map_eq_some_iff]
            exact ⟨q, a, q', htr, rfl⟩
          have hsome := (lookupInt_eq_some_iff hwf).2 hmem
          rw [hlook] at hsome
          cases hsome

/-! ### Encoding and Decoder for `FinDVPA` -/

/-- Encoding of 4-tuples of binary natural numbers. -/
public abbrev encNat4 : (ℕ × ℕ × ℕ × ℕ) ↪ List Bool :=
  encPair encNat (encPair encNat (encPair encNat encNat))

/-- Encoding of 3-tuples of binary natural numbers. -/
public abbrev encNat3' : (ℕ × ℕ × ℕ) ↪ List Bool :=
  encPair encNat (encPair encNat encNat)

/-- Tuple type representing the fields of `FinDVPA`. -/
public abbrev Fields : Type :=
  ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ ×
    List (ℕ × ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ)

/-- Equivalence between `FinDVPA` and its tuple of fields. -/
@[expose]
public def fieldsEquiv : FinDVPA ≃ Fields where
  toFun C := (C.numCall, C.numRet, C.numInt, C.numStates, C.numStack, C.init,
    C.accept, C.callTrans, C.retTrans, C.intTrans)
  invFun t :=
    { numCall := t.1
      numRet := t.2.1
      numInt := t.2.2.1
      numStates := t.2.2.2.1
      numStack := t.2.2.2.2.1
      init := t.2.2.2.2.2.1
      accept := t.2.2.2.2.2.2.1
      callTrans := t.2.2.2.2.2.2.2.1
      retTrans := t.2.2.2.2.2.2.2.2.1
      intTrans := t.2.2.2.2.2.2.2.2.2 }
  left_inv C := by cases C; rfl
  right_inv t := by rcases t with ⟨_, _, _, _, _, _, _, _, _, _⟩; rfl

/-- Encoding of `FinDVPA.Fields`: alphabet, state, and stack sizes in unary, indices and
transition tables in binary. -/
public abbrev encFields : Fields ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary
    (encPair encNat (encPair (encList encNat)
      (encPair (encList encNat4) (encPair (encList encNat4) (encList encNat3')))))))))

/-- Canonical bit-string encoding of `FinDVPA`. -/
@[expose]
public def encFinDVPA : FinDVPA ↪ List Bool :=
  fieldsEquiv.toEmbedding.trans encFields

public theorem encFinDVPA_apply (C : FinDVPA) :
    encFinDVPA C = encFields (fieldsEquiv C) := rfl

/-- Total polynomial-time decoder for `encFinDVPA`. -/
@[expose]
public def decoderFinDVPA : Decoder encFinDVPA :=
  let d4 : Decoder encNat4 :=
    Decoder.pair Decoder.nat (Decoder.pair Decoder.nat (Decoder.pair Decoder.nat Decoder.nat))
  let d3 : Decoder encNat3' :=
    Decoder.pair Decoder.nat (Decoder.pair Decoder.nat Decoder.nat)
  let df : Decoder encFields :=
    Decoder.pair Decoder.unary (Decoder.pair Decoder.unary (Decoder.pair Decoder.unary
      (Decoder.pair Decoder.unary (Decoder.pair Decoder.unary (Decoder.pair Decoder.nat
        (Decoder.pair (Decoder.list Decoder.nat)
          (Decoder.pair (Decoder.list d4) (Decoder.pair (Decoder.list d4) (Decoder.list d3)))))))))
  Decoder.map df fieldsEquiv.symm fieldsEquiv (fun C => fieldsEquiv.left_inv C) (fun _ => by
    simp [encFinDVPA])

private theorem computableInPolyTime_fieldsEquiv :
    ComputableInPolyTime fieldsEquiv encFinDVPA encFields :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem computableInPolyTime_fieldsEquiv_symm :
    ComputableInPolyTime fieldsEquiv.symm encFields encFinDVPA :=
  ComputableInPolyTime.of_eq fun _ => by simp [encFinDVPA]

public theorem computableInPolyTime_numCall {α : Type} {enc : α ↪ List Bool} {f : α → FinDVPA}
    (hf : ComputableInPolyTime f enc encFinDVPA) :
    ComputableInPolyTime (fun x => (f x).numCall) enc encUnary :=
  (computableInPolyTime_fieldsEquiv.comp hf).fst'

public theorem computableInPolyTime_numRet {α : Type} {enc : α ↪ List Bool} {f : α → FinDVPA}
    (hf : ComputableInPolyTime f enc encFinDVPA) :
    ComputableInPolyTime (fun x => (f x).numRet) enc encUnary :=
  (computableInPolyTime_fieldsEquiv.comp hf).snd'.fst'

public theorem computableInPolyTime_numInt {α : Type} {enc : α ↪ List Bool} {f : α → FinDVPA}
    (hf : ComputableInPolyTime f enc encFinDVPA) :
    ComputableInPolyTime (fun x => (f x).numInt) enc encUnary :=
  (computableInPolyTime_fieldsEquiv.comp hf).snd'.snd'.fst'

public theorem computableInPolyTime_numStates {α : Type} {enc : α ↪ List Bool} {f : α → FinDVPA}
    (hf : ComputableInPolyTime f enc encFinDVPA) :
    ComputableInPolyTime (fun x => (f x).numStates) enc encUnary :=
  (computableInPolyTime_fieldsEquiv.comp hf).snd'.snd'.snd'.fst'

public theorem computableInPolyTime_numStack {α : Type} {enc : α ↪ List Bool} {f : α → FinDVPA}
    (hf : ComputableInPolyTime f enc encFinDVPA) :
    ComputableInPolyTime (fun x => (f x).numStack) enc encUnary :=
  (computableInPolyTime_fieldsEquiv.comp hf).snd'.snd'.snd'.snd'.fst'

public theorem computableInPolyTime_init {α : Type} {enc : α ↪ List Bool} {f : α → FinDVPA}
    (hf : ComputableInPolyTime f enc encFinDVPA) :
    ComputableInPolyTime (fun x => (f x).init) enc encNat :=
  (computableInPolyTime_fieldsEquiv.comp hf).snd'.snd'.snd'.snd'.snd'.fst'

public theorem computableInPolyTime_accept {α : Type} {enc : α ↪ List Bool} {f : α → FinDVPA}
    (hf : ComputableInPolyTime f enc encFinDVPA) :
    ComputableInPolyTime (fun x => (f x).accept) enc (encList encNat) :=
  (computableInPolyTime_fieldsEquiv.comp hf).snd'.snd'.snd'.snd'.snd'.snd'.fst'

public theorem computableInPolyTime_callTrans {α : Type} {enc : α ↪ List Bool} {f : α → FinDVPA}
    (hf : ComputableInPolyTime f enc encFinDVPA) :
    ComputableInPolyTime (fun x => (f x).callTrans) enc (encList encNat4) :=
  (computableInPolyTime_fieldsEquiv.comp hf).snd'.snd'.snd'.snd'.snd'.snd'.snd'.fst'

public theorem computableInPolyTime_retTrans {α : Type} {enc : α ↪ List Bool} {f : α → FinDVPA}
    (hf : ComputableInPolyTime f enc encFinDVPA) :
    ComputableInPolyTime (fun x => (f x).retTrans) enc (encList encNat4) :=
  (computableInPolyTime_fieldsEquiv.comp hf).snd'.snd'.snd'.snd'.snd'.snd'.snd'.snd'.fst'

public theorem computableInPolyTime_intTrans {α : Type} {enc : α ↪ List Bool} {f : α → FinDVPA}
    (hf : ComputableInPolyTime f enc encFinDVPA) :
    ComputableInPolyTime (fun x => (f x).intTrans) enc (encList encNat3') :=
  (computableInPolyTime_fieldsEquiv.comp hf).snd'.snd'.snd'.snd'.snd'.snd'.snd'.snd'.snd'

public theorem computableInPolyTime_mk {α : Type} {enc : α ↪ List Bool}
    {nc nr nl ns ng init : α → ℕ} {acc : α → List ℕ}
    {ct rt : α → List (ℕ × ℕ × ℕ × ℕ)} {it : α → List (ℕ × ℕ × ℕ)}
    (hnc : ComputableInPolyTime nc enc encUnary)
    (hnr : ComputableInPolyTime nr enc encUnary)
    (hnl : ComputableInPolyTime nl enc encUnary)
    (hns : ComputableInPolyTime ns enc encUnary)
    (hng : ComputableInPolyTime ng enc encUnary)
    (hinit : ComputableInPolyTime init enc encNat)
    (hacc : ComputableInPolyTime acc enc (encList encNat))
    (hct : ComputableInPolyTime ct enc (encList encNat4))
    (hrt : ComputableInPolyTime rt enc (encList encNat4))
    (hit : ComputableInPolyTime it enc (encList encNat3')) :
    ComputableInPolyTime (fun x =>
      FinDVPA.mk (nc x) (nr x) (nl x) (ns x) (ng x) (init x) (acc x) (ct x) (rt x) (it x))
      enc encFinDVPA :=
  computableInPolyTime_fieldsEquiv_symm.comp
    (hnc.prod (hnr.prod (hnl.prod (hns.prod (hng.prod (hinit.prod
      (hacc.prod (hct.prod (hrt.prod hit)))))))))

public theorem numCall_le_length_encFinDVPA (C : FinDVPA) :
    C.numCall ≤ (encFinDVPA C).length := by
  simp only [encFinDVPA_apply, fieldsEquiv, Equiv.coe_fn_mk, length_encPair, encUnary_apply,
    List.length_replicate]
  omega

public theorem numRet_le_length_encFinDVPA (C : FinDVPA) :
    C.numRet ≤ (encFinDVPA C).length := by
  simp only [encFinDVPA_apply, fieldsEquiv, Equiv.coe_fn_mk, length_encPair, encUnary_apply,
    List.length_replicate]
  omega

public theorem numInt_le_length_encFinDVPA (C : FinDVPA) :
    C.numInt ≤ (encFinDVPA C).length := by
  simp only [encFinDVPA_apply, fieldsEquiv, Equiv.coe_fn_mk, length_encPair, encUnary_apply,
    List.length_replicate]
  omega

public theorem numStates_le_length_encFinDVPA (C : FinDVPA) :
    C.numStates ≤ (encFinDVPA C).length := by
  simp only [encFinDVPA_apply, fieldsEquiv, Equiv.coe_fn_mk, length_encPair, encUnary_apply,
    List.length_replicate]
  omega

public theorem computableInPolyTime_wellFormedBool :
    ComputableInPolyTime wellFormedBool encFinDVPA encBool := by
  have hid := ComputableInPolyTime.id' (encIn := encFinDVPA)
  have hnc := computableInPolyTime_numCall hid
  have hnr := computableInPolyTime_numRet hid
  have hnl := computableInPolyTime_numInt hid
  have hns := computableInPolyTime_numStates hid
  have hng := computableInPolyTime_numStack hid
  have hncB : ComputableInPolyTime (fun C : FinDVPA => C.numCall) encFinDVPA encNat :=
    unary_to_binary.comp hnc
  have hnrB : ComputableInPolyTime (fun C : FinDVPA => C.numRet) encFinDVPA encNat :=
    unary_to_binary.comp hnr
  have hnlB : ComputableInPolyTime (fun C : FinDVPA => C.numInt) encFinDVPA encNat :=
    unary_to_binary.comp hnl
  have hnsB : ComputableInPolyTime (fun C : FinDVPA => C.numStates) encFinDVPA encNat :=
    unary_to_binary.comp hns
  have hngB : ComputableInPolyTime (fun C : FinDVPA => C.numStack) encFinDVPA encNat :=
    unary_to_binary.comp hng
  have hinit := computableInPolyTime_init hid
  have hacc := computableInPolyTime_accept hid
  have hct := computableInPolyTime_callTrans hid
  have hrt := computableInPolyTime_retTrans hid
  have hit := computableInPolyTime_intTrans hid
  have h1 : ComputableInPolyTime (fun C : FinDVPA => decide (0 < C.numStates))
      encFinDVPA encBool := binary_pos.comp hnsB
  have h2 : ComputableInPolyTime (fun C : FinDVPA => decide (C.init < C.numStates))
      encFinDVPA encBool := binary_lt' hinit hnsB
  have h3 : ComputableInPolyTime
      (fun C : FinDVPA => C.accept.all fun q => decide (q < C.numStates)) encFinDVPA encBool :=
    allWithInput hacc (binary_lt' (snd encFinDVPA encNat) (hnsB.comp (fst encFinDVPA encNat)))
  have h4 : ComputableInPolyTime (fun C : FinDVPA => C.callTrans.all fun t =>
      decide (t.1 < C.numStates) && decide (t.2.1 < C.numCall) &&
      decide (t.2.2.1 < C.numStates) && decide (t.2.2.2 < C.numStack)) encFinDVPA encBool := by
    refine allWithInput hct ?_
    have hC := fst encFinDVPA encNat4
    have ht := snd encFinDVPA encNat4
    exact bool_and' (bool_and' (bool_and'
      (binary_lt' ht.fst' (hnsB.comp hC))
      (binary_lt' ht.snd'.fst' (hncB.comp hC)))
      (binary_lt' ht.snd'.snd'.fst' (hnsB.comp hC)))
      (binary_lt' ht.snd'.snd'.snd' (hngB.comp hC))
  have h5 : ComputableInPolyTime (fun C : FinDVPA => C.retTrans.all fun t =>
      decide (t.1 < C.numStates) && decide (t.2.1 < C.numRet) &&
      decide (t.2.2.1 < C.numStack) && decide (t.2.2.2 < C.numStates)) encFinDVPA encBool := by
    refine allWithInput hrt ?_
    have hC := fst encFinDVPA encNat4
    have ht := snd encFinDVPA encNat4
    exact bool_and' (bool_and' (bool_and'
      (binary_lt' ht.fst' (hnsB.comp hC))
      (binary_lt' ht.snd'.fst' (hnrB.comp hC)))
      (binary_lt' ht.snd'.snd'.fst' (hngB.comp hC)))
      (binary_lt' ht.snd'.snd'.snd' (hnsB.comp hC))
  have h6 : ComputableInPolyTime (fun C : FinDVPA => C.intTrans.all fun t =>
      decide (t.1 < C.numStates) && decide (t.2.1 < C.numInt) &&
      decide (t.2.2 < C.numStates)) encFinDVPA encBool := by
    refine allWithInput hit ?_
    have hC := fst encFinDVPA encNat3'
    have ht := snd encFinDVPA encNat3'
    exact bool_and' (bool_and'
      (binary_lt' ht.fst' (hnsB.comp hC))
      (binary_lt' ht.snd'.fst' (hnlB.comp hC)))
      (binary_lt' ht.snd'.snd' (hnsB.comp hC))
  have h7 : ComputableInPolyTime (fun C : FinDVPA =>
      C.callTrans.all fun t₁ => C.callTrans.all fun t₂ =>
        !(decide (t₁.1 = t₂.1) && decide (t₁.2.1 = t₂.2.1)) ||
          (decide (t₁.2.2.1 = t₂.2.2.1) && decide (t₁.2.2.2 = t₂.2.2.2))) encFinDVPA encBool := by
    refine allWithInput hct (allWithInput (hct.comp (fst encFinDVPA encNat4)) ?_)
    have ht₁ := (fst (encPair encFinDVPA encNat4) encNat4).snd'
    have ht₂ := snd (encPair encFinDVPA encNat4) encNat4
    exact bool_or'
      (bool_not.comp (bool_and' (decide_eq' ht₁.fst' ht₂.fst')
        (decide_eq' ht₁.snd'.fst' ht₂.snd'.fst')))
      (bool_and' (decide_eq' ht₁.snd'.snd'.fst' ht₂.snd'.snd'.fst')
        (decide_eq' ht₁.snd'.snd'.snd' ht₂.snd'.snd'.snd'))
  have h8 : ComputableInPolyTime (fun C : FinDVPA =>
      C.retTrans.all fun t₁ => C.retTrans.all fun t₂ =>
        !(decide (t₁.1 = t₂.1) && decide (t₁.2.1 = t₂.2.1) && decide (t₁.2.2.1 = t₂.2.2.1)) ||
          decide (t₁.2.2.2 = t₂.2.2.2)) encFinDVPA encBool := by
    refine allWithInput hrt (allWithInput (hrt.comp (fst encFinDVPA encNat4)) ?_)
    have ht₁ := (fst (encPair encFinDVPA encNat4) encNat4).snd'
    have ht₂ := snd (encPair encFinDVPA encNat4) encNat4
    exact bool_or'
      (bool_not.comp (bool_and' (bool_and' (decide_eq' ht₁.fst' ht₂.fst')
        (decide_eq' ht₁.snd'.fst' ht₂.snd'.fst'))
        (decide_eq' ht₁.snd'.snd'.fst' ht₂.snd'.snd'.fst')))
      (decide_eq' ht₁.snd'.snd'.snd' ht₂.snd'.snd'.snd')
  have h9 : ComputableInPolyTime (fun C : FinDVPA =>
      C.intTrans.all fun t₁ => C.intTrans.all fun t₂ =>
        !(decide (t₁.1 = t₂.1) && decide (t₁.2.1 = t₂.2.1)) ||
          decide (t₁.2.2 = t₂.2.2)) encFinDVPA encBool := by
    refine allWithInput hit (allWithInput (hit.comp (fst encFinDVPA encNat3')) ?_)
    have ht₁ := (fst (encPair encFinDVPA encNat3') encNat3').snd'
    have ht₂ := snd (encPair encFinDVPA encNat3') encNat3'
    exact bool_or'
      (bool_not.comp (bool_and' (decide_eq' ht₁.fst' ht₂.fst')
        (decide_eq' ht₁.snd'.fst' ht₂.snd'.fst')))
      (decide_eq' ht₁.snd'.snd' ht₂.snd'.snd')
  exact bool_and' (bool_and' (bool_and' (bool_and' (bool_and' (bool_and'
    (bool_and' (bool_and' h1 h2) h3) h4) h5) h6) h7) h8) h9

private lemma length_bits_le (n : ℕ) : n.bits.length ≤ n := by
  rw [Nat.size_eq_bits_len n]
  exact Nat.size_le_self n

/-- Encoding-length bound for `ofDVPA` in terms of its state, alphabet, and stack sizes. -/
public theorem length_encFinDVPA_ofDVPA_le {nc nr nl ns ng : ℕ} (hns : 0 < ns)
    (C : DVPA (Fin nc) (Fin nr) (Fin nl) (Fin ns) (Fin ng)) :
    let B := max (max nc nr) (max nl (max ns ng))
    let w := 2 * B + 1
    (encFinDVPA (ofDVPA hns C)).length ≤
      2 * (nc + nr + nl + ns + ng) + (2 * B + 1) +
        (ns + ns * nc + ns * nr * ng + ns * nl) * (16 * w + 8) + 20 := by
  classical
  dsimp only
  set B := max (max nc nr) (max nl (max ns ng))
  set w := 2 * B + 1
  have hnat : ∀ x : ℕ, x < B → (encNat x).length ≤ B := by
    intro x hx
    rw [encNat_apply]
    exact (length_bits_le x).trans hx.le
  have hnat4 : ∀ t : ℕ × ℕ × ℕ × ℕ,
      t.1 < B → t.2.1 < B → t.2.2.1 < B → t.2.2.2 < B →
      (encNat4 t).length ≤ 4 * w := by
    intro t h1 h2 h3 h4
    simp only [encNat4, length_encPair]
    have := hnat t.1 h1; have := hnat t.2.1 h2
    have := hnat t.2.2.1 h3; have := hnat t.2.2.2 h4
    omega
  have hnat3 : ∀ t : ℕ × ℕ × ℕ,
      t.1 < B → t.2.1 < B → t.2.2 < B →
      (encNat3' t).length ≤ 4 * w := by
    intro t h1 h2 h3
    simp only [encNat3', length_encPair]
    have := hnat t.1 h1; have := hnat t.2.1 h2; have := hnat t.2.2 h3
    omega
  set F := ofDVPA hns C
  have hF_nc : F.numCall = nc := rfl
  have hF_nr : F.numRet = nr := rfl
  have hF_nl : F.numInt = nl := rfl
  have hF_ns : F.numStates = ns := rfl
  have hF_ng : F.numStack = ng := rfl
  have hacc_len : F.accept.length ≤ ns := by
    simpa [F, ofDVPA] using List.length_filterMap_le (l := List.finRange ns)
      (fun q => if C.accept q then some q.val else none)
  have hct_len : F.callTrans.length ≤ ns * nc := by
    simp only [F, ofDVPA, List.length_flatMap]
    calc ((List.finRange ns).map fun q =>
          ((List.finRange nc).filterMap fun c =>
            (C.callTrans q c).map fun p => (q.val, c.val, p.1.val, p.2.val)).length).sum
        ≤ ((List.finRange ns).map fun _ => nc).sum := by
          apply List.sum_le_sum
          intro q _
          simpa using List.length_filterMap_le (l := List.finRange nc) _
      _ = ns * nc := by simp [List.sum_replicate]
  have hrt_len : F.retTrans.length ≤ ns * nr * ng := by
    simp only [F, ofDVPA, List.length_flatMap]
    calc ((List.finRange ns).map fun q =>
          ((List.finRange nr).map fun r =>
            ((List.finRange ng).filterMap fun g =>
              (C.retTrans q r g).map fun q' => (q.val, r.val, g.val, q'.val)).length).sum).sum
        ≤ ((List.finRange ns).map fun _ => nr * ng).sum := by
          apply List.sum_le_sum
          intro q _
          calc ((List.finRange nr).map fun r =>
                ((List.finRange ng).filterMap fun g =>
                  (C.retTrans q r g).map fun q' => (q.val, r.val, g.val, q'.val)).length).sum
              ≤ ((List.finRange nr).map fun _ => ng).sum := by
                apply List.sum_le_sum
                intro r _
                simpa using List.length_filterMap_le (l := List.finRange ng) _
            _ = nr * ng := by simp [List.sum_replicate]
      _ = ns * (nr * ng) := by simp [List.sum_replicate]
      _ = ns * nr * ng := by rw [Nat.mul_assoc]
  have hit_len : F.intTrans.length ≤ ns * nl := by
    simp only [F, ofDVPA, List.length_flatMap]
    calc ((List.finRange ns).map fun q =>
          ((List.finRange nl).filterMap fun a =>
            (C.intTrans q a).map fun q' => (q.val, a.val, q'.val)).length).sum
        ≤ ((List.finRange ns).map fun _ => nl).sum := by
          apply List.sum_le_sum
          intro q _
          simpa using List.length_filterMap_le (l := List.finRange nl) _
      _ = ns * nl := by simp [List.sum_replicate]
  have hwf : F.WellFormed := ofDVPA_wellFormed hns C
  have hacc_enc : (encList encNat F.accept).length ≤ ns * (2 * B + 1) := by
    have h1 : (encList encNat F.accept).length ≤ F.accept.length * (2 * B + 1) := by
      refine length_encList_le encNat _ (b := B) fun q hq => ?_
      unfold WellFormed wellFormedBool at hwf
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
      have hlt : q < ns := hF_ns ▸ hwf.1.1.1.1.1.1.2 q hq
      exact hnat q (lt_of_lt_of_le hlt (by omega))
    exact h1.trans (Nat.mul_le_mul_right _ hacc_len)
  have hct_enc : (encList encNat4 F.callTrans).length ≤ (ns * nc) * (8 * w + 1) := by
    have h1 : (encList encNat4 F.callTrans).length ≤ F.callTrans.length * (2 * (4 * w) + 1) := by
      refine length_encList_le encNat4 _ (b := 4 * w) fun t ht => ?_
      have hb := hwf.callTrans_bounds ht
      rw [hF_ns, hF_nc, hF_ng] at hb
      exact hnat4 t (lt_of_lt_of_le hb.1 (by omega)) (lt_of_lt_of_le hb.2.1 (by omega))
        (lt_of_lt_of_le hb.2.2.1 (by omega)) (lt_of_lt_of_le hb.2.2.2 (by omega))
    have h2 : 2 * (4 * w) + 1 = 8 * w + 1 := by ring
    rw [h2] at h1
    exact h1.trans (Nat.mul_le_mul_right _ hct_len)
  have hrt_enc : (encList encNat4 F.retTrans).length ≤ (ns * nr * ng) * (8 * w + 1) := by
    have h1 : (encList encNat4 F.retTrans).length ≤ F.retTrans.length * (2 * (4 * w) + 1) := by
      refine length_encList_le encNat4 _ (b := 4 * w) fun t ht => ?_
      have hb := hwf.retTrans_bounds ht
      rw [hF_ns, hF_nr, hF_ng] at hb
      exact hnat4 t (lt_of_lt_of_le hb.1 (by omega)) (lt_of_lt_of_le hb.2.1 (by omega))
        (lt_of_lt_of_le hb.2.2.1 (by omega)) (lt_of_lt_of_le hb.2.2.2 (by omega))
    have h2 : 2 * (4 * w) + 1 = 8 * w + 1 := by ring
    rw [h2] at h1
    exact h1.trans (Nat.mul_le_mul_right _ hrt_len)
  have hit_enc : (encList encNat3' F.intTrans).length ≤ (ns * nl) * (8 * w + 1) := by
    have h1 : (encList encNat3' F.intTrans).length ≤ F.intTrans.length * (2 * (4 * w) + 1) := by
      refine length_encList_le encNat3' _ (b := 4 * w) fun t ht => ?_
      have hb := hwf.intTrans_bounds ht
      rw [hF_ns, hF_nl] at hb
      exact hnat3 t (lt_of_lt_of_le hb.1 (by omega)) (lt_of_lt_of_le hb.2.1 (by omega))
        (lt_of_lt_of_le hb.2.2 (by omega))
    have h2 : 2 * (4 * w) + 1 = 8 * w + 1 := by ring
    rw [h2] at h1
    exact h1.trans (Nat.mul_le_mul_right _ hit_len)
  have hinit_enc : (encNat F.init).length ≤ B := by
    have hlt : F.init < ns := hF_ns ▸ hwf.init_lt
    exact hnat _ (lt_of_lt_of_le hlt (by omega))
  have hlen_eq : (encFinDVPA F).length =
      2 * nc + 1 + (2 * nr + 1 + (2 * nl + 1 + (2 * ns + 1 + (2 * ng + 1 +
      (2 * (encNat F.init).length + 1 +
        (2 * (encList encNat F.accept).length + 1 +
          (2 * (encList encNat4 F.callTrans).length + 1 +
            (2 * (encList encNat4 F.retTrans).length + 1 +
              (encList encNat3' F.intTrans).length)))))))) := by
    simp [encFinDVPA_apply, fieldsEquiv, encUnary_apply,
      hF_nc, hF_nr, hF_nl, hF_ns, hF_ng]
  rw [hlen_eq]
  have hw_eq : w = 2 * B + 1 := rfl
  have hmul_acc : 2 * (ns * (2 * B + 1)) ≤ ns * (16 * w + 8) := by
    have h1 : 2 * (2 * B + 1) ≤ 16 * w + 8 := by omega
    calc 2 * (ns * (2 * B + 1)) = ns * (2 * (2 * B + 1)) := by ring
      _ ≤ ns * (16 * w + 8) := Nat.mul_le_mul_left ns h1
  have hmul_ct : 2 * (ns * nc * (8 * w + 1)) ≤ (ns * nc) * (16 * w + 8) := by
    have h1 : 2 * (8 * w + 1) ≤ 16 * w + 8 := by omega
    calc 2 * (ns * nc * (8 * w + 1)) = (ns * nc) * (2 * (8 * w + 1)) := by ring
      _ ≤ (ns * nc) * (16 * w + 8) := Nat.mul_le_mul_left _ h1
  have hmul_rt : 2 * (ns * nr * ng * (8 * w + 1)) ≤ (ns * nr * ng) * (16 * w + 8) := by
    have h1 : 2 * (8 * w + 1) ≤ 16 * w + 8 := by omega
    calc 2 * (ns * nr * ng * (8 * w + 1)) = (ns * nr * ng) * (2 * (8 * w + 1)) := by ring
      _ ≤ (ns * nr * ng) * (16 * w + 8) := Nat.mul_le_mul_left _ h1
  have hmul_it : ns * nl * (8 * w + 1) ≤ (ns * nl) * (16 * w + 8) := by
    have h1 : 8 * w + 1 ≤ 16 * w + 8 := by omega
    exact Nat.mul_le_mul_left _ h1
  have hdist : (ns + ns * nc + ns * nr * ng + ns * nl) * (16 * w + 8) =
      ns * (16 * w + 8) + (ns * nc) * (16 * w + 8) +
        (ns * nr * ng) * (16 * w + 8) + (ns * nl) * (16 * w + 8) := by ring
  linarith

/-- Interpret a well-formed `FinDVPA` as a `DVPA` on target alphabet sizes `(nc, nr, nl)`. -/
@[expose]
public def toDVPAOf (C : FinDVPA) (h : C.WellFormed) {nc nr nl : ℕ}
    (hc : C.numCall = nc) (hr : C.numRet = nr) (hl : C.numInt = nl) :
    DVPA (Fin nc) (Fin nr) (Fin nl) (Fin C.numStates) (Fin C.numStack) :=
  hc ▸ hr ▸ hl ▸ C.toDVPA h

public theorem toDVPAOf_self (C : FinDVPA) (h : C.WellFormed) :
    C.toDVPAOf h rfl rfl rfl = C.toDVPA h := rfl

end FinDVPA

/-! ### The `MinVPA` decision problem (Section 2.1, p. 4) -/

/-- Canonical bit-string encoding of `MinVPA` instances `(C, N)`: finite deterministic VPA `C`
paired with binary target state count `N`. -/
public abbrev encMinVPA : (FinDVPA × ℕ) ↪ List Bool :=
  encPair FinDVPA.encFinDVPA encNat

/-- The decision problem `MinVPA` (Gauwin–Muscholl–Raskin, Section 2.1): given a deterministic
visibly pushdown automaton `C` and an integer `N`, does there exist a deterministic visibly
pushdown automaton `C'` with `N` states accepting the same language as `C`? -/
@[expose]
public def MinVPA : Set (FinDVPA × ℕ) :=
  { x | ∃ (hC : x.1.WellFormed) (Γ' : Type) (_ : Fintype Γ')
      (C' : DVPA (Fin x.1.numCall) (Fin x.1.numRet) (Fin x.1.numInt) (Fin x.2) Γ'),
      C'.language = (x.1.toDVPA hC).language }

/-- Exact state count `N` and upper bound `≤ N` are equivalent for `MinVPA` because any
deterministic VPA has at least one state and can be padded with unreachable dead states. -/
public theorem mem_MinVPA_iff_exists_le {C : FinDVPA} {N : ℕ} :
    (C, N) ∈ MinVPA ↔
      ∃ (hC : C.WellFormed) (k : ℕ) (_ : k ≤ N) (Γ' : Type) (_ : Fintype Γ')
        (C' : DVPA (Fin C.numCall) (Fin C.numRet) (Fin C.numInt) (Fin k) Γ'),
        C'.language = (C.toDVPA hC).language := by
  constructor
  · rintro ⟨hC, Γ', hΓ', C', hlang⟩
    exact ⟨hC, N, le_rfl, Γ', hΓ', C', hlang⟩
  · rintro ⟨hC, k, hkN, Γ', hΓ', C', hlang⟩
    exact ⟨hC, Γ', hΓ', C'.pad hkN, by rw [DVPA.pad_language, hlang]⟩

/-- Every `MinVPA` yes-instance admits a concrete `FinDVPA` witness with stack alphabet size
`N · |Σ_c|` (using `DVPA.canonicalStack`). -/
public theorem mem_MinVPA_iff_exists_finDVPA {C : FinDVPA} {N : ℕ} :
    (C, N) ∈ MinVPA ↔
      ∃ (hC : C.WellFormed) (C' : FinDVPA) (hC' : C'.WellFormed)
        (hc : C'.numCall = C.numCall) (hr : C'.numRet = C.numRet) (hl : C'.numInt = C.numInt),
        C'.numStates = N ∧ C'.numStack ≤ N * C.numCall ∧
        (C'.toDVPAOf hC' hc hr hl).language = (C.toDVPA hC).language := by
  constructor
  · rintro ⟨hC, Γ', _, C', hlang⟩
    have hN : 0 < N := Fin.pos C'.init
    let Ccan := C'.canonicalStack.reindexStack finProdFinEquiv
    let F := FinDVPA.ofDVPA hN Ccan
    have hF : F.WellFormed := FinDVPA.ofDVPA_wellFormed hN Ccan
    refine ⟨hC, F, hF, rfl, rfl, rfl, rfl, le_rfl, ?_⟩
    have h1 : (F.toDVPA hF).language = Ccan.language :=
      congrArg DVPA.language (FinDVPA.ofDVPA_toDVPA hN Ccan)
    have h2 : Ccan.language = C'.language := by
      dsimp only [Ccan]
      rw [DVPA.reindexStack_language, DVPA.canonicalStack_language]
    exact h1.trans (h2.trans hlang)
  · rintro ⟨hC, C', hC', hc, hr, hl, hN, -, hlang⟩
    cases hN
    exact ⟨hC, Fin C'.numStack, inferInstance, C'.toDVPAOf hC' hc hr hl, hlang⟩

/-- If `C` is well-formed and `C.numStates ≤ N`, then `(C, N) ∈ MinVPA` automatically by padding
`C` with unreachable states. -/
public theorem mem_MinVPA_of_numStates_le {C : FinDVPA} {N : ℕ}
    (hC : C.WellFormed) (hle : C.numStates ≤ N) : (C, N) ∈ MinVPA := by
  exact ⟨hC, Fin C.numStack, inferInstance, (C.toDVPA hC).pad hle, DVPA.pad_language hle _⟩

end Papers.arxiv_1907_09563

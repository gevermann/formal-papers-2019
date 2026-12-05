module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stasys Jukna and Andrzej Lingas, "Lower Bounds
   for DeMorgan Circuits of Bounded Negation Width", lipics-stacs-2019-41, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2019.41. Original paper copyright (c) Stasys Jukna and
   Andrzej Lingas, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Basic
public import Cslib.Computability.Circuit.Complexity
public import Cslib.Computability.Circuit.Depth
public import CslibFrontier.Computability.Circuit.Formula
public import CslibFrontier.Computability.Circuit.Monotone.Basic
public import CslibFrontier.Computability.Circuit.Monotone.Formula
public import Cslib.Foundations.Data.BitString
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# DeMorgan Circuits, Produced Terms, Prime Implicants, and Negation Width

This module formalizes the core definitions of Section 1 of Jukna and Lingas (STACS 2019),
built on top of `Cslib.Circuits.Circuit`, `Cslib.Circuits.Formula`, and
`Cslib.Circuits.Monotone.signature`:

- A **DeMorgan circuit** on `n` variables (with negations applied only to input variables) is
  represented as a circuit over `Cslib.Circuits.Monotone.signature` with `n + n` inputs, where
  `Fin.castAdd n i` is the positive literal `xᵢ` and `Fin.natAdd n i` is the negated literal `¬xᵢ`.
- A **term** is a pair `(pos, neg)` of finite sets of variables (`Finset (Fin n)`). Zero terms are
  those with `¬ Disjoint pos neg`.
- Definition 1.1: The set `T(C)` of terms syntactically produced by a DeMorgan circuit `C`
  (`producedTerms`) or formula `F` (`formulaProducedTerms`) is obtained by evaluating `C` or `F`
  under `termInterpretation`. By `Circuit.map_eval`, the OR of all terms in `T(C)` computes the
  exact Boolean function computed by `C`.
- Prime implicants `primeImplicants f` of a monotone Boolean function `f`, the classical DNF
  stripping property, Definition 1.2 (negation width), Definition 1.3 (average negation width),
  Definition 1.7 (`K`-approximation), and the complexity measures `C_w`, `C_+`, `L_w`, `L_+`,
  `D_w`, `D_+`.
-/

public section

namespace Papers.lipics_stacs_2019_41

open Cslib Cslib.Circuits

/-! ### Terms and Term Sets -/

/-- A syntactic conjunction of literals over `n` Boolean variables, storing the sets of positive
variables (`pos`) and negated variables (`neg`). Shortening (`x ∧ x = x`) is built into `Finset`,
while annihilation (`x ∧ ¬x = 0`) is not applied, so zero terms are retained. -/
@[ext]
structure Term (n : ℕ) where
  /-- Variables occurring positively in the term. -/
  pos : Finset (Fin n)
  /-- Variables occurring negated in the term. -/
  neg : Finset (Fin n)
  deriving DecidableEq

namespace Term

variable {n : ℕ}

/-- The empty term (logical constant `1`). -/
@[expose] def one : Term n := ⟨∅, ∅⟩

/-- A single positive literal `xᵢ`. -/
@[expose] def posLit (i : Fin n) : Term n := ⟨{i}, ∅⟩

/-- A single negated literal `¬xᵢ`. -/
@[expose] def negLit (i : Fin n) : Term n := ⟨∅, {i}⟩

/-- A positive term determined by a set `p` of positive variables. -/
@[expose] def ofPos (p : Finset (Fin n)) : Term n := ⟨p, ∅⟩

/-- Syntactic conjunction of two terms (union of positive and negated literal sets). -/
@[expose] def mul (t₁ t₂ : Term n) : Term n :=
  ⟨t₁.pos ∪ t₂.pos, t₁.neg ∪ t₂.neg⟩

/-- A term is nonzero iff no variable appears both positively and negatively. -/
@[expose] def IsNonzero (t : Term n) : Prop :=
  Disjoint t.pos t.neg

instance (t : Term n) : Decidable t.IsNonzero :=
  inferInstanceAs (Decidable (Disjoint t.pos t.neg))

/-- A term is zero iff some variable appears both positively and negatively. -/
@[expose] def IsZero (t : Term n) : Prop :=
  ¬ t.IsNonzero

/-- A term is positive iff it contains no negated variables. -/
@[expose] def IsPositive (t : Term n) : Prop :=
  t.neg = ∅

/-- The length (number of distinct literals) of a term. -/
@[expose] def length (t : Term n) : ℕ :=
  t.pos.card + t.neg.card

/-- The number of distinct negated variables in a term. -/
@[expose] def negCount (t : Term n) : ℕ :=
  t.neg.card

/-- A term `t` is an extension of a positive term `p` iff `t` is nonzero and `t.pos = p`. -/
@[expose] def IsExtensionOf (t : Term n) (p : Finset (Fin n)) : Prop :=
  t.IsNonzero ∧ t.pos = p

instance (t : Term n) (p : Finset (Fin n)) : Decidable (t.IsExtensionOf p) :=
  inferInstanceAs (Decidable (t.IsNonzero ∧ t.pos = p))

/-- Evaluate a term on a Boolean assignment `x : BitString n`. -/
@[expose] def eval (t : Term n) (x : BitString n) : Bool :=
  decide ((∀ i ∈ t.pos, x i = true) ∧ (∀ i ∈ t.neg, x i = false))

theorem one_pos : (one : Term n).pos = ∅ := rfl
theorem one_neg : (one : Term n).neg = ∅ := rfl
theorem posLit_pos (i : Fin n) : (posLit i).pos = {i} := rfl
theorem posLit_neg (i : Fin n) : (posLit i).neg = ∅ := rfl
theorem negLit_pos (i : Fin n) : (negLit i).pos = ∅ := rfl
theorem negLit_neg (i : Fin n) : (negLit i).neg = {i} := rfl
theorem ofPos_pos (p : Finset (Fin n)) : (ofPos p).pos = p := rfl
theorem ofPos_neg (p : Finset (Fin n)) : (ofPos p).neg = ∅ := rfl
theorem mul_pos (t₁ t₂ : Term n) : (t₁.mul t₂).pos = t₁.pos ∪ t₂.pos := rfl
theorem mul_neg (t₁ t₂ : Term n) : (t₁.mul t₂).neg = t₁.neg ∪ t₂.neg := rfl
theorem isNonzero_iff (t : Term n) : t.IsNonzero ↔ Disjoint t.pos t.neg := Iff.rfl
theorem negCount_eq (t : Term n) : t.negCount = t.neg.card := rfl
theorem eval_eq (t : Term n) (x : BitString n) :
    t.eval x = decide ((∀ i ∈ t.pos, x i = true) ∧ (∀ i ∈ t.neg, x i = false)) := rfl

@[simp] theorem eval_one (x : BitString n) : (one : Term n).eval x = true := by
  simp [one, eval]

@[simp] theorem eval_posLit (i : Fin n) (x : BitString n) : (posLit i).eval x = x i := by
  cases hx : x i <;> simp [posLit, eval, hx]

@[simp] theorem eval_negLit (i : Fin n) (x : BitString n) : (negLit i).eval x = !x i := by
  cases hx : x i <;> simp [negLit, eval, hx]

@[simp] theorem eval_ofPos (p : Finset (Fin n)) (x : BitString n) :
    (ofPos p).eval x = decide (∀ i ∈ p, x i = true) := by
  simp [ofPos, eval]

@[simp] theorem eval_mul (t₁ t₂ : Term n) (x : BitString n) :
    (t₁.mul t₂).eval x = (t₁.eval x && t₂.eval x) := by
  rw [Bool.eq_iff_iff]
  simp only [mul, eval, Bool.and_eq_true, decide_eq_true_eq, Finset.mem_union]
  constructor
  · rintro ⟨hp, hn⟩
    exact ⟨⟨fun i hi => hp i (Or.inl hi), fun i hi => hn i (Or.inl hi)⟩,
           ⟨fun i hi => hp i (Or.inr hi), fun i hi => hn i (Or.inr hi)⟩⟩
  · rintro ⟨⟨hp₁, hn₁⟩, ⟨hp₂, hn₂⟩⟩
    exact ⟨fun i hi => hi.elim (hp₁ i) (hp₂ i), fun i hi => hi.elim (hn₁ i) (hn₂ i)⟩

theorem eval_eq_false_of_isZero {t : Term n} (ht : t.IsZero) (x : BitString n) :
    t.eval x = false := by
  rw [Bool.eq_false_iff]
  intro h
  rw [eval, decide_eq_true_eq] at h
  apply ht
  rw [IsNonzero, Finset.disjoint_left]
  intro i hip hin
  have h1 := h.1 i hip
  have h2 := h.2 i hin
  rw [h1] at h2
  exact Bool.noConfusion h2

theorem isNonzero_of_eval_eq_true {t : Term n} {x : BitString n} (h : t.eval x = true) :
    t.IsNonzero := by
  by_contra h0
  rw [eval_eq_false_of_isZero h0 x] at h
  exact Bool.noConfusion h

theorem eval_le_eval_ofPos (t : Term n) (x : BitString n) :
    t.eval x ≤ (ofPos t.pos).eval x := by
  cases ht : t.eval x
  · exact Bool.false_le _
  · rw [eval, decide_eq_true_eq] at ht
    rw [eval_ofPos, decide_eq_true ht.1]

/-- The indicator assignment of a set `p` of variables (`true` on `p`, `false` outside `p`). -/
@[expose] def indicator (p : Finset (Fin n)) : BitString n :=
  fun i => decide (i ∈ p)

@[simp] theorem indicator_apply (p : Finset (Fin n)) (i : Fin n) :
    indicator p i = decide (i ∈ p) := rfl

theorem eval_indicator_of_isNonzero {t : Term n} (ht : t.IsNonzero) :
    t.eval (indicator t.pos) = true := by
  rw [eval, decide_eq_true_eq]
  refine ⟨fun i hi => by simp [hi], fun i hi => ?_⟩
  simp only [indicator, decide_eq_false_iff_not]
  exact Finset.disjoint_right.mp ht hi

theorem indicator_le_of_eval_ofPos {p : Finset (Fin n)} {x : BitString n}
    (h : (ofPos p).eval x = true) : indicator p ≤ x := by
  rw [eval_ofPos, decide_eq_true_eq] at h
  intro i
  by_cases hi : i ∈ p
  · simp [hi, h i hi]
  · simp [hi]

theorem eval_ofPos_indicator_iff (p q : Finset (Fin n)) :
    (ofPos p).eval (indicator q) = true ↔ p ⊆ q := by
  simp [eval_ofPos, Finset.subset_iff]

theorem eval_indicator_iff (t : Term n) (q : Finset (Fin n)) :
    t.eval (indicator q) = true ↔ t.pos ⊆ q ∧ Disjoint t.neg q := by
  simp [eval, Finset.subset_iff, Finset.disjoint_left]

end Term

/-- Product `S₁ * S₂` of two term sets: pairwise conjunctions of terms. -/
@[expose] def termMul {n : ℕ} (S₁ S₂ : Finset (Term n)) : Finset (Term n) :=
  S₁.biUnion fun t₁ => S₂.image fun t₂ => t₁.mul t₂

theorem mem_termMul {n : ℕ} {S₁ S₂ : Finset (Term n)} {t : Term n} :
    t ∈ termMul S₁ S₂ ↔ ∃ t₁ ∈ S₁, ∃ t₂ ∈ S₂, t₁.mul t₂ = t := by
  simp [termMul]

/-- Evaluate the disjunction (OR) of all terms in a set `S`. -/
@[expose] def evalTermSet {n : ℕ} (S : Finset (Term n)) (x : BitString n) : Bool :=
  decide (∃ t ∈ S, t.eval x = true)

theorem evalTermSet_eq {n : ℕ} (S : Finset (Term n)) (x : BitString n) :
    evalTermSet S x = decide (∃ t ∈ S, t.eval x = true) := rfl

@[simp] theorem evalTermSet_empty {n : ℕ} (x : BitString n) :
    evalTermSet (∅ : Finset (Term n)) x = false := by
  simp [evalTermSet]

@[simp] theorem evalTermSet_singleton {n : ℕ} (t : Term n) (x : BitString n) :
    evalTermSet ({t} : Finset (Term n)) x = t.eval x := by
  cases h : t.eval x <;> simp [evalTermSet, h]

@[simp] theorem evalTermSet_union {n : ℕ} (S₁ S₂ : Finset (Term n)) (x : BitString n) :
    evalTermSet (S₁ ∪ S₂) x = (evalTermSet S₁ x || evalTermSet S₂ x) := by
  rw [Bool.eq_iff_iff]
  simp only [evalTermSet, Bool.or_eq_true, decide_eq_true_eq, Finset.mem_union]
  constructor
  · rintro ⟨t, h1 | h2, ht⟩
    · exact Or.inl ⟨t, h1, ht⟩
    · exact Or.inr ⟨t, h2, ht⟩
  · rintro (⟨t, h1, ht⟩ | ⟨t, h2, ht⟩)
    · exact ⟨t, Or.inl h1, ht⟩
    · exact ⟨t, Or.inr h2, ht⟩

@[simp] theorem evalTermSet_termMul {n : ℕ} (S₁ S₂ : Finset (Term n)) (x : BitString n) :
    evalTermSet (termMul S₁ S₂) x = (evalTermSet S₁ x && evalTermSet S₂ x) := by
  rw [Bool.eq_iff_iff]
  simp only [evalTermSet, Bool.and_eq_true, decide_eq_true_eq, mem_termMul]
  constructor
  · rintro ⟨t, ⟨t₁, h1, t₂, h2, rfl⟩, ht⟩
    rw [Term.eval_mul, Bool.and_eq_true] at ht
    exact ⟨⟨t₁, h1, ht.1⟩, ⟨t₂, h2, ht.2⟩⟩
  · rintro ⟨⟨t₁, h1, ht₁⟩, ⟨t₂, h2, ht₂⟩⟩
    exact ⟨t₁.mul t₂, ⟨t₁, h1, t₂, h2, rfl⟩, by simp [ht₁, ht₂]⟩

theorem evalTermSet_mono {n : ℕ} {S₁ S₂ : Finset (Term n)} (h : S₁ ⊆ S₂) (x : BitString n) :
    evalTermSet S₁ x ≤ evalTermSet S₂ x := by
  cases hx : evalTermSet S₁ x
  · exact Bool.false_le _
  · rw [evalTermSet, decide_eq_true_eq] at hx
    obtain ⟨t, ht, htx⟩ := hx
    rw [evalTermSet, decide_eq_true ⟨t, h ht, htx⟩]

/-- Interpretation of `Monotone.signature` on term sets (Definition 1.1). -/
@[expose] def termInterpretation (n : ℕ) : Interpretation Monotone.signature (Finset (Term n))
  | .const false, _ => ∅
  | .const true, _ => {Term.one}
  | .and, args => termMul (args 0) (args 1)
  | .or, args => args 0 ∪ args 1

theorem termInterpretation_const_false (n : ℕ) (args : Fin 0 → Finset (Term n)) :
    termInterpretation n (.const false) args = ∅ := rfl

theorem termInterpretation_const_true (n : ℕ) (args : Fin 0 → Finset (Term n)) :
    termInterpretation n (.const true) args = {Term.one} := rfl

theorem termInterpretation_and (n : ℕ) (args : Fin 2 → Finset (Term n)) :
    termInterpretation n .and args = termMul (args 0) (args 1) := rfl

theorem termInterpretation_or (n : ℕ) (args : Fin 2 → Finset (Term n)) :
    termInterpretation n .or args = args 0 ∪ args 1 := rfl

/-- Evaluation of term sets at any fixed Boolean assignment `x` is a homomorphism from
`termInterpretation n` to `Monotone.interpretation`. -/
@[expose] def evalTermSetHom {n : ℕ} (x : BitString n) :
    Homomorphism (termInterpretation n) Monotone.interpretation where
  map S := evalTermSet S x
  homomorphic op args := by
    cases op with
    | const b => cases b <;> simp [termInterpretation]
    | and => simp [termInterpretation]
    | or => simp [termInterpretation]

theorem evalTermSetHom_map {n : ℕ} (x : BitString n) (S : Finset (Term n)) :
    (evalTermSetHom x).map S = evalTermSet S x := rfl

/-! ### DeMorgan Circuits and Formulas (Negations at Inputs Only) -/

/-- A DeMorgan circuit on `n` variables with `m` outputs (negations only on inputs):
inputs `0, ..., n - 1` are positive literals `xᵢ` and inputs `n, ..., 2n - 1` are negated
literals `¬xᵢ`. -/
abbrev DeMorganCircuit (n m : ℕ) : Type :=
  Circuit Monotone.signature (n + n) m

/-- A DeMorgan formula on `n` variables (negations only on inputs). -/
abbrev DeMorganFormula (n : ℕ) : Type :=
  Formula Monotone.signature (n + n)

/-- A monotone circuit on `n` variables with `m` outputs. -/
abbrev MonotoneCircuit (n m : ℕ) : Type :=
  Circuit Monotone.signature n m

/-- A monotone formula on `n` variables. -/
abbrev MonotoneFormula (n : ℕ) : Type :=
  Formula Monotone.signature n

/-- The dual-rail assignment `(x, ¬x)` on `n + n` literal inputs. -/
@[expose] def dualInput {n : ℕ} (x : BitString n) : BitString (n + n) :=
  Fin.addCases x (fun i => !x i)

theorem dualInput_eq {n : ℕ} (x : BitString n) :
    dualInput x = Fin.addCases x (fun i => !x i) := rfl

@[simp] theorem dualInput_castAdd {n : ℕ} (x : BitString n) (i : Fin n) :
    dualInput x (Fin.castAdd n i) = x i := by
  simp [dualInput]

theorem dualInput_natAdd {n : ℕ} (x : BitString n) (i : Fin n) :
    dualInput x (Fin.natAdd n i) = !x i := by
  rw [dualInput, Fin.addCases_right]

@[simp] theorem dualInput_addNat {n : ℕ} (x : BitString n) (i : Fin n) :
    dualInput x (i.addNat n) = !x i := by
  rw [← Fin.natAdd_eq_addNat, dualInput_natAdd]

/-- The singleton literal term sets for the `n + n` inputs of a DeMorgan circuit. -/
@[expose] def literalTerms (n : ℕ) : Fin (n + n) → Finset (Term n) :=
  Fin.addCases (fun i => {Term.posLit i}) (fun i => {Term.negLit i})

theorem literalTerms_eq (n : ℕ) :
    literalTerms n = Fin.addCases (fun i => {Term.posLit i}) (fun i => {Term.negLit i}) := rfl

theorem literalTerms_castAdd (n : ℕ) (i : Fin n) :
    literalTerms n (Fin.castAdd n i) = {Term.posLit i} := by
  simp [literalTerms]

theorem literalTerms_natAdd (n : ℕ) (i : Fin n) :
    literalTerms n (Fin.natAdd n i) = {Term.negLit i} := by
  rw [literalTerms, Fin.addCases_right]

/-- The singleton positive literal term sets for the `n` inputs of a monotone circuit. -/
@[expose] def posLiteralTerms (n : ℕ) : Fin n → Finset (Term n) :=
  fun i => {Term.posLit i}

theorem posLiteralTerms_apply (n : ℕ) (i : Fin n) :
    posLiteralTerms n i = {Term.posLit i} := rfl

@[simp] theorem evalTermSet_comp_literalTerms {n : ℕ} (x : BitString n) :
    (fun S => evalTermSet S x) ∘ literalTerms n = dualInput x := by
  funext k
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k
  · simp [literalTerms, dualInput]
  · simp only [Function.comp_apply, literalTerms, dualInput, Fin.addCases_right,
      evalTermSet_singleton, Term.eval_negLit]

@[simp] theorem evalTermSet_comp_posLiteralTerms {n : ℕ} (x : BitString n) :
    (fun S => evalTermSet S x) ∘ posLiteralTerms n = x := by
  funext i
  simp [posLiteralTerms]

/-- Evaluate a single-output DeMorgan circuit on `x : BitString n`. -/
@[expose] def DeMorganCircuit.evalBool {n : ℕ} (C : DeMorganCircuit n 1) (x : BitString n) : Bool :=
  C.eval Monotone.interpretation (dualInput x) 0

theorem DeMorganCircuit.evalBool_eq {n : ℕ} (C : DeMorganCircuit n 1) (x : BitString n) :
    C.evalBool x = C.eval Monotone.interpretation (dualInput x) 0 := rfl

/-- A single-output DeMorgan circuit computes `f : BooleanFunction n`. -/
@[expose] def DeMorganCircuit.ComputesBool {n : ℕ} (C : DeMorganCircuit n 1)
    (f : BooleanFunction n) : Prop :=
  ∀ x, C.evalBool x = f x

/-- Definition 1.1: The set `T(C)` of terms produced at output `j` of a DeMorgan circuit `C`. -/
@[expose] def DeMorganCircuit.producedTermsAt {n m : ℕ} (C : DeMorganCircuit n m) (j : Fin m) :
    Finset (Term n) :=
  C.eval (termInterpretation n) (literalTerms n) j

theorem DeMorganCircuit.producedTermsAt_eq {n m : ℕ} (C : DeMorganCircuit n m) (j : Fin m) :
    C.producedTermsAt j = C.eval (termInterpretation n) (literalTerms n) j := rfl

/-- Definition 1.1: The set `T(C)` of terms produced by a single-output DeMorgan circuit `C`. -/
@[expose] def DeMorganCircuit.producedTerms {n : ℕ} (C : DeMorganCircuit n 1) : Finset (Term n) :=
  C.producedTermsAt 0

theorem DeMorganCircuit.producedTerms_eq {n : ℕ} (C : DeMorganCircuit n 1) :
    C.producedTerms = C.producedTermsAt 0 := rfl

/-- Definition 1.1 for monotone circuits: the set `T(C)` of terms produced by a monotone circuit. -/
@[expose] def MonotoneCircuit.producedTerms {n : ℕ} (C : MonotoneCircuit n 1) : Finset (Term n) :=
  C.eval (termInterpretation n) (posLiteralTerms n) 0

theorem MonotoneCircuit.producedTerms_eq {n : ℕ} (C : MonotoneCircuit n 1) :
    C.producedTerms = C.eval (termInterpretation n) (posLiteralTerms n) 0 := rfl

/-- Definition 1.1 for DeMorgan formulas: the set `T(F)` of terms produced by `F`. -/
@[expose] def DeMorganFormula.producedTerms {n : ℕ} (F : DeMorganFormula n) : Finset (Term n) :=
  F.eval (termInterpretation n) (literalTerms n)

theorem DeMorganFormula.producedTerms_eq {n : ℕ} (F : DeMorganFormula n) :
    F.producedTerms = F.eval (termInterpretation n) (literalTerms n) := rfl

/-- Evaluate a DeMorgan formula on `x : BitString n`. -/
@[expose] def DeMorganFormula.evalBool {n : ℕ} (F : DeMorganFormula n) (x : BitString n) : Bool :=
  F.eval Monotone.interpretation (dualInput x)

theorem DeMorganFormula.evalBool_eq {n : ℕ} (F : DeMorganFormula n) (x : BitString n) :
    F.evalBool x = F.eval Monotone.interpretation (dualInput x) := rfl

/-- A DeMorgan formula computes `f : BooleanFunction n`. -/
@[expose] def DeMorganFormula.ComputesBool {n : ℕ} (F : DeMorganFormula n)
    (f : BooleanFunction n) : Prop :=
  ∀ x, F.evalBool x = f x

/-- The OR of all terms produced by a DeMorgan circuit `C` computes the same Boolean function
as `C` (Section 1.1). -/
theorem DeMorganCircuit.evalTermSet_producedTermsAt {n m : ℕ} (C : DeMorganCircuit n m)
    (j : Fin m) (x : BitString n) :
    evalTermSet (C.producedTermsAt j) x = C.eval Monotone.interpretation (dualInput x) j := by
  have h := congrFun (C.map_eval (evalTermSetHom x) (literalTerms n)) j
  simpa [producedTermsAt, evalTermSetHom] using h

/-- Single-output form of `evalTermSet_producedTermsAt`. -/
theorem DeMorganCircuit.evalTermSet_producedTerms {n : ℕ} (C : DeMorganCircuit n 1)
    (x : BitString n) :
    evalTermSet C.producedTerms x = C.evalBool x :=
  C.evalTermSet_producedTermsAt 0 x

/-- The OR of all terms produced by a monotone circuit `C` computes the same Boolean function
as `C`. -/
theorem MonotoneCircuit.evalTermSet_producedTerms {n : ℕ} (C : MonotoneCircuit n 1)
    (x : BitString n) :
    evalTermSet C.producedTerms x = C.eval Monotone.interpretation x 0 := by
  have h := congrFun (C.map_eval (evalTermSetHom x) (posLiteralTerms n)) 0
  simpa [producedTerms, evalTermSetHom] using h

/-- The OR of all terms produced by a DeMorgan formula `F` computes the same Boolean function
as `F`. -/
theorem DeMorganFormula.evalTermSet_producedTerms {n : ℕ} (F : DeMorganFormula n)
    (x : BitString n) :
    evalTermSet F.producedTerms x = F.evalBool x := by
  have h := F.map_eval (evalTermSetHom x) (literalTerms n)
  simpa [producedTerms, evalBool, evalTermSetHom] using h

/-- Converting a DeMorgan formula to a DeMorgan circuit preserves produced terms. -/
theorem DeMorganFormula.producedTerms_toCircuit {n : ℕ} (F : DeMorganFormula n) :
    DeMorganCircuit.producedTerms F.toCircuit = F.producedTerms := by
  simp [DeMorganCircuit.producedTerms, DeMorganCircuit.producedTermsAt,
    DeMorganFormula.producedTerms, Formula.eval_toCircuit]

/-! ### Prime Implicants and the DNF Stripping Property -/

/-- A positive term `p : Finset (Fin n)` is an implicant of `f` if `(ofPos p).eval ≤ f`. -/
@[expose] def IsPosImplicant {n : ℕ} (f : BooleanFunction n) (p : Finset (Fin n)) : Prop :=
  ∀ x, (Term.ofPos p).eval x = true → f x = true

instance {n : ℕ} (f : BooleanFunction n) (p : Finset (Fin n)) : Decidable (IsPosImplicant f p) :=
  inferInstanceAs (Decidable (∀ _, _))

/-- For monotone `f`, `p` is a positive implicant iff `f (indicator p) = true`. -/
theorem isPosImplicant_iff_indicator {n : ℕ} {f : BooleanFunction n} (hf : Monotone f)
    (p : Finset (Fin n)) :
    IsPosImplicant f p ↔ f (Term.indicator p) = true := by
  constructor
  · intro h
    exact h (Term.indicator p) (by rw [Term.eval_ofPos_indicator_iff])
  · intro h x hx
    exact Bool.eq_true_of_true_le (h ▸ hf (Term.indicator_le_of_eval_ofPos hx))

/-- A general term `t` is an implicant of `f` iff `t` is nonzero and `t.eval ≤ f`. -/
@[expose] def IsImplicant {n : ℕ} (f : BooleanFunction n) (t : Term n) : Prop :=
  t.IsNonzero ∧ ∀ x, t.eval x = true → f x = true

/-- A general term `t` is a prime implicant of `f` iff it is an implicant of `f` and removing any
positive or negated literal destroys the implicant property. -/
@[expose] def IsPrimeImplicant {n : ℕ} (f : BooleanFunction n) (t : Term n) : Prop :=
  IsImplicant f t ∧
    (∀ i ∈ t.pos, ¬ IsImplicant f ⟨t.pos.erase i, t.neg⟩) ∧
    (∀ i ∈ t.neg, ¬ IsImplicant f ⟨t.pos, t.neg.erase i⟩)

/-- Every prime implicant of a monotone Boolean function is positive (`t.neg = ∅`). -/
theorem isPositive_of_isPrimeImplicant {n : ℕ} {f : BooleanFunction n} (hf : Monotone f)
    {t : Term n} (ht : IsPrimeImplicant f t) : t.IsPositive := by
  by_contra hne
  obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  apply ht.2.2 i hi
  refine ⟨Disjoint.mono_right (Finset.erase_subset i t.neg) ht.1.1, fun x hx => ?_⟩
  have hpos : (Term.ofPos t.pos).eval x = true := by
    have := Term.eval_le_eval_ofPos ⟨t.pos, t.neg.erase i⟩ x
    rw [hx] at this
    exact Bool.eq_true_of_true_le this
  have hind : f (Term.indicator t.pos) = true :=
    ht.1.2 (Term.indicator t.pos) (Term.eval_indicator_of_isNonzero ht.1.1)
  exact Bool.eq_true_of_true_le (hind ▸ hf (Term.indicator_le_of_eval_ofPos hpos))

/-- The finite set `PI(f)` of prime implicants of a monotone Boolean function `f`, represented as
their sets of positive variables: minimal `p : Finset (Fin n)` with `f (indicator p) = true`. -/
@[expose] def primeImplicants {n : ℕ} (f : BooleanFunction n) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun p =>
    f (Term.indicator p) = true ∧ ∀ q ⊂ p, f (Term.indicator q) = false

theorem mem_primeImplicants {n : ℕ} {f : BooleanFunction n} {p : Finset (Fin n)} :
    p ∈ primeImplicants f ↔
      f (Term.indicator p) = true ∧ ∀ q ⊂ p, f (Term.indicator q) = false := by
  simp [primeImplicants]

/-- For a monotone Boolean function `f`, `p ∈ primeImplicants f` iff `Term.ofPos p` satisfies
`IsPrimeImplicant f`. -/
theorem mem_primeImplicants_iff_isPrimeImplicant {n : ℕ} {f : BooleanFunction n}
    (hf : Monotone f) (p : Finset (Fin n)) :
    p ∈ primeImplicants f ↔ IsPrimeImplicant f (Term.ofPos p) := by
  rw [mem_primeImplicants, IsPrimeImplicant, IsImplicant]
  constructor
  · rintro ⟨hp, hmin⟩
    refine ⟨⟨by simp [Term.ofPos, Term.IsNonzero], fun x hx => ?_⟩, ?_, by simp [Term.ofPos]⟩
    · exact Bool.eq_true_of_true_le
        (hp ▸ hf (Term.indicator_le_of_eval_ofPos (by simpa using hx)))
    · intro i hi himp
      have hsub : p.erase i ⊂ p := Finset.erase_ssubset hi
      have htr : f (Term.indicator (p.erase i)) = true :=
        himp.2 (Term.indicator (p.erase i)) (Term.eval_indicator_of_isNonzero himp.1)
      rw [hmin (p.erase i) hsub] at htr
      exact Bool.noConfusion htr
  · rintro ⟨⟨_, himp⟩, hmin, _⟩
    refine ⟨himp (Term.indicator p) (by rw [Term.eval_ofPos_indicator_iff]), fun q hqp => ?_⟩
    rw [Bool.eq_false_iff]
    intro hq
    obtain ⟨i, hip, hiq⟩ := Finset.exists_of_ssubset hqp
    apply hmin i hip
    refine ⟨by simp [Term.ofPos, Term.IsNonzero], fun x hx => ?_⟩
    have hqsub : q ⊆ p.erase i := Finset.subset_erase.mpr ⟨hqp.subset, hiq⟩
    have hqx : (Term.ofPos q).eval x = true := by
      rw [Term.eval_ofPos, decide_eq_true_eq]
      rw [Term.eval, decide_eq_true_eq] at hx
      exact fun j hj => hx.1 j (hqsub hj)
    exact Bool.eq_true_of_true_le (hq ▸ hf (Term.indicator_le_of_eval_ofPos hqx))

/-- Every input `x` with `f x = true` is covered by some prime implicant `p ∈ PI(f)`. -/
theorem exists_primeImplicant_eval_eq_true {n : ℕ} {f : BooleanFunction n}
    {x : BitString n} (hx : f x = true) :
    ∃ p ∈ primeImplicants f, (Term.ofPos p).eval x = true := by
  classical
  let s₀ : Finset (Fin n) := Finset.univ.filter fun i => x i = true
  have hs₀ : f (Term.indicator s₀) = true := by
    have heq : Term.indicator s₀ = x := by
      funext i
      cases hxi : x i <;> simp [s₀, Term.indicator, hxi]
    rwa [heq]
  have hsub : ∀ p : Finset (Fin n), f (Term.indicator p) = true →
      ∃ q ⊆ p, q ∈ primeImplicants f := by
    intro p
    induction p using Finset.strongInduction with
    | H p ih =>
      intro hp
      by_cases hmin : ∀ q ⊂ p, f (Term.indicator q) = false
      · exact ⟨p, Finset.Subset.rfl, mem_primeImplicants.mpr ⟨hp, hmin⟩⟩
      · push Not at hmin
        obtain ⟨q, hqp, hqt⟩ := hmin
        have hqt' : f (Term.indicator q) = true := Bool.eq_true_of_not_eq_false hqt
        obtain ⟨r, hrq, hrp⟩ := ih q hqp hqt'
        exact ⟨r, hrq.trans hqp.subset, hrp⟩
  obtain ⟨p, hps, hpi⟩ := hsub s₀ hs₀
  refine ⟨p, hpi, ?_⟩
  rw [Term.eval_ofPos, decide_eq_true_eq]
  intro i hi
  exact (Finset.mem_filter.mp (hps hi)).2

/-- Monotone DNF characterization: `f x = true` iff some prime implicant `p ∈ PI(f)` evaluates
to `true` on `x`. -/
theorem eval_eq_true_iff_exists_primeImplicant {n : ℕ} {f : BooleanFunction n} (hf : Monotone f)
    (x : BitString n) :
    f x = true ↔ ∃ p ∈ primeImplicants f, (Term.ofPos p).eval x = true := by
  constructor
  · exact exists_primeImplicant_eval_eq_true
  · rintro ⟨p, hp, hpx⟩
    rw [mem_primeImplicants] at hp
    exact Bool.eq_true_of_true_le (hp.1 ▸ hf (Term.indicator_le_of_eval_ofPos hpx))

/-- Stripping all zero terms and negated literals from any DNF computing a monotone Boolean
function `f` yields a monotone DNF still computing `f` (Section 1.1; Crama–Hammer Thm. 1.24). -/
theorem evalTermSet_strip_eq {n : ℕ} {f : BooleanFunction n} (hf : Monotone f)
    {S : Finset (Term n)} (hS : ∀ x, evalTermSet S x = f x) (x : BitString n) :
    evalTermSet ((S.filter Term.IsNonzero).image (fun t => Term.ofPos t.pos)) x = f x := by
  rw [Bool.eq_iff_iff]
  simp only [evalTermSet, decide_eq_true_eq, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨_, ⟨t, ⟨htS, htnz⟩, rfl⟩, htx⟩
    have hind : f (Term.indicator t.pos) = true := by
      rw [← hS]
      exact decide_eq_true ⟨t, htS, Term.eval_indicator_of_isNonzero htnz⟩
    exact Bool.eq_true_of_true_le (hind ▸ hf (Term.indicator_le_of_eval_ofPos htx))
  · intro hfx
    rw [← hS] at hfx
    rw [evalTermSet, decide_eq_true_eq] at hfx
    obtain ⟨t, htS, htx⟩ := hfx
    refine ⟨Term.ofPos t.pos, ⟨t, ⟨htS, Term.isNonzero_of_eval_eq_true htx⟩, rfl⟩, ?_⟩
    exact Bool.eq_true_of_true_le (htx ▸ Term.eval_le_eval_ofPos t x)

/-- For every prime implicant `p ∈ PI(f)` and every term set `S` computing `f`,
`S` contains a nonzero extension `t` of `p` (`t.pos = p` and `Disjoint t.pos t.neg`). -/
theorem exists_extension_of_evalTermSet {n : ℕ} {f : BooleanFunction n}
    {S : Finset (Term n)} (hS : ∀ x, evalTermSet S x = f x)
    {p : Finset (Fin n)} (hp : p ∈ primeImplicants f) :
    ∃ t ∈ S, t.IsExtensionOf p := by
  rw [mem_primeImplicants] at hp
  have h1 : evalTermSet S (Term.indicator p) = true := by rw [hS, hp.1]
  rw [evalTermSet, decide_eq_true_eq] at h1
  obtain ⟨t, htS, htval⟩ := h1
  have hnz : t.IsNonzero := Term.isNonzero_of_eval_eq_true htval
  have hsub : t.pos ⊆ p := (Term.eval_indicator_iff t p).mp htval |>.1
  have htr : f (Term.indicator t.pos) = true := by
    rw [← hS]
    exact decide_eq_true ⟨t, htS, Term.eval_indicator_of_isNonzero hnz⟩
  have heq : t.pos = p := by
    by_contra hne
    have hss : t.pos ⊂ p := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
    rw [hp.2 t.pos hss] at htr
    exact Bool.noConfusion htr
  exact ⟨t, htS, hnz, heq⟩

/-- Every prime implicant of `f` has an extension in `T(C)` for any DeMorgan circuit `C`
computing `f`. -/
theorem DeMorganCircuit.exists_extension {n : ℕ} {f : BooleanFunction n}
    {C : DeMorganCircuit n 1} (hC : C.ComputesBool f)
    {p : Finset (Fin n)} (hp : p ∈ primeImplicants f) :
    ∃ t ∈ C.producedTerms, t.IsExtensionOf p :=
  exists_extension_of_evalTermSet
    (fun x => by rw [C.evalTermSet_producedTerms, hC x]) hp

/-! ### Negation Width (Definitions 1.2 and 1.3) -/

/-- Definition 1.2: A DeMorgan circuit `C` computing a monotone Boolean function `f` has
negation width at most `w` if every prime implicant `p ∈ PI(f)` has an extension in `T(C)`
containing at most `w` negated variables. -/
@[expose] def DeMorganCircuit.HasNegWidth {n : ℕ} (C : DeMorganCircuit n 1)
    (f : BooleanFunction n) (w : ℕ) : Prop :=
  ∀ p ∈ primeImplicants f, ∃ t ∈ C.producedTerms, t.IsExtensionOf p ∧ t.negCount ≤ w

/-- Definition 1.2 for DeMorgan formulas. -/
@[expose] def DeMorganFormula.HasNegWidth {n : ℕ} (F : DeMorganFormula n)
    (f : BooleanFunction n) (w : ℕ) : Prop :=
  ∀ p ∈ primeImplicants f, ∃ t ∈ F.producedTerms, t.IsExtensionOf p ∧ t.negCount ≤ w

/-- Definition 1.2 for multi-output DeMorgan circuits: maximum negation width across outputs. -/
@[expose] def DeMorganCircuit.HasNegWidthMulti {n m : ℕ} (C : DeMorganCircuit n m)
    (f : Fin m → BooleanFunction n) (w : ℕ) : Prop :=
  ∀ j : Fin m, ∀ p ∈ primeImplicants (f j),
    ∃ t ∈ C.producedTermsAt j, t.IsExtensionOf p ∧ t.negCount ≤ w

theorem DeMorganFormula.hasNegWidth_toCircuit_iff {n : ℕ} (F : DeMorganFormula n)
    (f : BooleanFunction n) (w : ℕ) :
    DeMorganCircuit.HasNegWidth F.toCircuit f w ↔ F.HasNegWidth f w := by
  simp [DeMorganCircuit.HasNegWidth, DeMorganFormula.HasNegWidth, F.producedTerms_toCircuit]

/-- Minimum number of negated variables among extensions of `p` in a term set `S`
(or `0` if none exist). -/
private noncomputable def termSetPiNegWidth {n : ℕ} (S : Finset (Term n))
    (p : Finset (Fin n)) : ℕ :=
  let exts := S.filter fun t => t.IsExtensionOf p
  if h : exts.Nonempty then (exts.image Term.negCount).min' (h.image _) else 0

private theorem exists_extension_termSetPiNegWidth {n : ℕ} {S : Finset (Term n)}
    {p : Finset (Fin n)} {t₀ : Term n} (ht₀ : t₀ ∈ S) (hex₀ : t₀.IsExtensionOf p) :
    ∃ t ∈ S, t.IsExtensionOf p ∧ t.negCount = termSetPiNegWidth S p := by
  set exts := S.filter fun t => t.IsExtensionOf p with hexts
  have hne : exts.Nonempty := ⟨t₀, Finset.mem_filter.mpr ⟨ht₀, hex₀⟩⟩
  have hmem := Finset.min'_mem (exts.image Term.negCount) (hne.image _)
  rw [Finset.mem_image] at hmem
  obtain ⟨t, ht, htc⟩ := hmem
  rw [hexts, Finset.mem_filter] at ht
  refine ⟨t, ht.1, ht.2, ?_⟩
  simp only [termSetPiNegWidth, ← hexts, hne, ↓reduceDIte, htc]

private theorem termSetPiNegWidth_le_of_extension {n : ℕ} {S : Finset (Term n)}
    {p : Finset (Fin n)} {t : Term n} (ht : t ∈ S) (hext : t.IsExtensionOf p) :
    termSetPiNegWidth S p ≤ t.negCount := by
  set exts := S.filter fun t => t.IsExtensionOf p with hexts
  have hne : exts.Nonempty := ⟨t, Finset.mem_filter.mpr ⟨ht, hext⟩⟩
  simp only [termSetPiNegWidth, ← hexts, hne, ↓reduceDIte]
  exact Finset.min'_le _ _
    (Finset.mem_image.mpr ⟨t, hexts ▸ Finset.mem_filter.mpr ⟨ht, hext⟩, rfl⟩)

/-- Definition 1.3: The negation width of a prime implicant `p` in a DeMorgan circuit `C`
(the minimum number of negated variables in an extension of `p` in `T(C)`). Defined as `0`
if no extension exists (for monotone `f` computed by `C`, an extension always exists). -/
noncomputable def DeMorganCircuit.piNegWidth {n : ℕ} (C : DeMorganCircuit n 1)
    (p : Finset (Fin n)) : ℕ :=
  termSetPiNegWidth C.producedTerms p

theorem DeMorganCircuit.exists_extension_piNegWidth {n : ℕ} {f : BooleanFunction n}
    {C : DeMorganCircuit n 1} (hC : C.ComputesBool f)
    {p : Finset (Fin n)} (hp : p ∈ primeImplicants f) :
    ∃ t ∈ C.producedTerms, t.IsExtensionOf p ∧ t.negCount = C.piNegWidth p := by
  obtain ⟨t₀, ht₀, hex₀⟩ := C.exists_extension hC hp
  exact exists_extension_termSetPiNegWidth ht₀ hex₀

theorem DeMorganCircuit.piNegWidth_le_of_extension {n : ℕ} {C : DeMorganCircuit n 1}
    {p : Finset (Fin n)} {t : Term n} (ht : t ∈ C.producedTerms) (hext : t.IsExtensionOf p) :
    C.piNegWidth p ≤ t.negCount :=
  termSetPiNegWidth_le_of_extension ht hext

/-- A circuit has negation width at most `w` iff every prime implicant has `piNegWidth ≤ w`. -/
theorem DeMorganCircuit.hasNegWidth_iff_forall_piNegWidth_le {n : ℕ} {f : BooleanFunction n}
    {C : DeMorganCircuit n 1} (hC : C.ComputesBool f) (w : ℕ) :
    C.HasNegWidth f w ↔ ∀ p ∈ primeImplicants f, C.piNegWidth p ≤ w := by
  constructor
  · intro hw p hp
    obtain ⟨t, ht, hext, hle⟩ := hw p hp
    exact (C.piNegWidth_le_of_extension ht hext).trans hle
  · intro h p hp
    obtain ⟨t, ht, hext, heq⟩ := C.exists_extension_piNegWidth hC hp
    exact ⟨t, ht, hext, heq ▸ h p hp⟩

/-- Definition 1.3: The average negation width of a DeMorgan circuit `C` over all prime
implicants of `f`. -/
noncomputable def DeMorganCircuit.avgNegWidth {n : ℕ} (C : DeMorganCircuit n 1)
    (f : BooleanFunction n) : ℝ :=
  (∑ p ∈ primeImplicants f, (C.piNegWidth p : ℝ)) / ((primeImplicants f).card : ℝ)

theorem DeMorganCircuit.avgNegWidth_eq {n : ℕ} (C : DeMorganCircuit n 1) (f : BooleanFunction n) :
    C.avgNegWidth f =
      (∑ p ∈ primeImplicants f, (C.piNegWidth p : ℝ)) / ((primeImplicants f).card : ℝ) := by
  rfl

/-! ### Remarks and Sufficient Conditions for Negation Width (Section 1.1) -/

/-- Every prime implicant `p` of `f` has `piNegWidth C p ≤ n - p.card`. In particular, the
negation width of any DeMorgan circuit computing `f` is at most `n - m_min`. -/
theorem DeMorganCircuit.piNegWidth_le_sub_card {n : ℕ} {f : BooleanFunction n}
    {C : DeMorganCircuit n 1} (hC : C.ComputesBool f)
    {p : Finset (Fin n)} (hp : p ∈ primeImplicants f) :
    C.piNegWidth p ≤ n - p.card := by
  obtain ⟨t, _, ⟨hnz, hpos⟩, heq⟩ := C.exists_extension_piNegWidth hC hp
  rw [← heq, Term.negCount]
  have hsum : t.pos.card + t.neg.card ≤ n := by
    rw [← Finset.card_union_of_disjoint hnz]
    exact (Finset.card_le_univ _).trans (by simp)
  rw [hpos] at hsum
  omega

/-- Sufficient condition 3 (Section 1.1): if no nonzero term in `T(C)` has more than `w` negated
variables, then `C` has negation width at most `w`. -/
theorem DeMorganCircuit.hasNegWidth_of_forall_nonzero {n : ℕ} {f : BooleanFunction n}
    {C : DeMorganCircuit n 1} (hC : C.ComputesBool f) {w : ℕ}
    (h : ∀ t ∈ C.producedTerms, t.IsNonzero → t.negCount ≤ w) :
    C.HasNegWidth f w := by
  intro p hp
  obtain ⟨t, ht, hext⟩ := C.exists_extension hC hp
  exact ⟨t, ht, hext, h t ht hext.1⟩

/-- Every term produced at a wire uses only negated variables present in the circuit's input
support. -/
private theorem neg_subset_wireSupport {n g : ℕ} (P : Program Monotone.signature (n + n) g)
    (W : Wire (n + n) g) :
    ∀ t ∈ P.trace (termInterpretation n) (literalTerms n) W,
      ∀ i ∈ t.neg, Fin.natAdd n i ∈ P.wireSupport W := by
  induction P with
  | empty =>
    cases W with
    | input k =>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) k
      · intro t ht i hi
        simp only [Program.trace_input, literalTerms, Fin.addCases_left,
          Finset.mem_singleton] at ht
        subst ht
        simp [Term.posLit] at hi
      · intro t ht i hi
        simp only [Program.trace_input, literalTerms, Fin.addCases_right,
          Finset.mem_singleton] at ht
        subst ht
        simp only [Term.negLit, Finset.mem_singleton] at hi
        subst hi
        simp [Program.wireSupport]
    | gate j => exact j.elim0
  | gate p line ih =>
    cases W with
    | input k =>
      intro t ht i hi
      have h1 := ih (.input k) t (by simpa [Program.trace] using ht) i hi
      simpa [Program.wireSupport] using h1
    | gate j =>
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · intro t ht i hi
        rw [Program.trace_gate_last] at ht
        rcases line with ⟨op, ws⟩
        cases op with
        | const b =>
          cases b
          · simp [termInterpretation] at ht
          · simp only [termInterpretation, Finset.mem_singleton] at ht
            subst ht
            simp [Term.one] at hi
        | or =>
          simp only [termInterpretation, Finset.mem_union] at ht
          rw [Program.wireSupport_gate_last]
          rcases ht with ht | ht
          · exact Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, ih (ws 0) t ht i hi⟩
          · exact Finset.mem_biUnion.mpr ⟨1, Finset.mem_univ _, ih (ws 1) t ht i hi⟩
        | and =>
          simp only [termInterpretation, mem_termMul] at ht
          obtain ⟨t₁, ht₁, t₂, ht₂, rfl⟩ := ht
          simp only [Term.mul, Finset.mem_union] at hi
          rw [Program.wireSupport_gate_last]
          rcases hi with hi | hi
          · exact Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, ih (ws 0) t₁ ht₁ i hi⟩
          · exact Finset.mem_biUnion.mpr ⟨1, Finset.mem_univ _, ih (ws 1) t₂ ht₂ i hi⟩
      · intro t ht i hi
        have h1 := ih (.gate j') t (by simpa [Program.trace] using ht) i hi
        simpa [Program.wireSupport] using h1

/-- Sufficient condition 1 (Section 1.1): a DeMorgan circuit using at most `w` negated input
variables has negation width at most `w`. -/
theorem DeMorganCircuit.hasNegWidth_of_card_negSupport_le {n : ℕ} {f : BooleanFunction n}
    {C : DeMorganCircuit n 1} (hC : C.ComputesBool f) {w : ℕ}
    (hw : (Finset.univ.filter fun i : Fin n => Fin.natAdd n i ∈ C.inputSupport).card ≤ w) :
    C.HasNegWidth f w := by
  refine C.hasNegWidth_of_forall_nonzero hC fun t ht _ => ?_
  calc t.negCount
      ≤ (Finset.univ.filter fun i : Fin n => Fin.natAdd n i ∈ C.inputSupport).card := by
        refine Finset.card_le_card fun i hi => ?_
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, Circuit.mem_inputSupport.mpr ⟨0, ?_⟩⟩
        exact neg_subset_wireSupport C.program (C.outputs 0) t ht i hi
    _ ≤ w := hw

/-- Maximum number of AND gates on any path to each gate in a program over `Monotone.signature`. -/
def programAndDepths {m g : ℕ} : Program Monotone.signature m g → Fin g → ℕ
  | .empty => Fin.elim0
  | .gate p line =>
    Fin.snoc (programAndDepths p)
      (match line.op, line.wires with
      | .const _, _ => 0
      | .or, ws =>
        max (Wire.elim (fun _ => 0) (programAndDepths p) (ws 0))
            (Wire.elim (fun _ => 0) (programAndDepths p) (ws 1))
      | .and, ws =>
        max (Wire.elim (fun _ => 0) (programAndDepths p) (ws 0))
            (Wire.elim (fun _ => 0) (programAndDepths p) (ws 1)) + 1)

/-- Maximum number of AND gates on any path to wire `W`. -/
def wireAndDepth {m g : ℕ} (P : Program Monotone.signature m g) : Wire m g → ℕ :=
  Wire.elim (fun _ => 0) (programAndDepths P)

private theorem negCount_le_two_pow_wireAndDepth {n g : ℕ}
    (P : Program Monotone.signature (n + n) g) (W : Wire (n + n) g) :
    ∀ t ∈ P.trace (termInterpretation n) (literalTerms n) W,
      t.negCount ≤ 2 ^ wireAndDepth P W := by
  induction P with
  | empty =>
    cases W with
    | input k =>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) k
      · intro t ht
        simp only [Program.trace_input, literalTerms, Fin.addCases_left,
          Finset.mem_singleton] at ht
        subst ht
        simp [Term.negCount, Term.posLit, wireAndDepth]
      · intro t ht
        simp only [Program.trace_input, literalTerms, Fin.addCases_right,
          Finset.mem_singleton] at ht
        subst ht
        simp [Term.negCount, Term.negLit, wireAndDepth]
    | gate j => exact j.elim0
  | gate p line ih =>
    cases W with
    | input k =>
      intro t ht
      simpa [Program.trace, wireAndDepth] using ih (.input k) t (by simpa using ht)
    | gate j =>
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · intro t ht
        rw [Program.trace_gate_last] at ht
        simp only [wireAndDepth, Wire.elim_gate, programAndDepths, Fin.snoc_last]
        rcases line with ⟨op, ws⟩
        cases op with
        | const b =>
          cases b
          · simp [termInterpretation] at ht
          · simp only [termInterpretation, Finset.mem_singleton] at ht
            subst ht
            simp [Term.negCount, Term.one]
        | or =>
          simp only [termInterpretation, Finset.mem_union] at ht
          rcases ht with ht | ht
          · exact (ih (ws 0) t ht).trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
          · exact (ih (ws 1) t ht).trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
        | and =>
          simp only [termInterpretation, mem_termMul] at ht
          obtain ⟨t₁, ht₁, t₂, ht₂, rfl⟩ := ht
          have h1 := ih (ws 0) t₁ ht₁
          have h2 := ih (ws 1) t₂ ht₂
          have hm1 : 2 ^ wireAndDepth p (ws 0) ≤
              2 ^ max (wireAndDepth p (ws 0)) (wireAndDepth p (ws 1)) :=
            Nat.pow_le_pow_right (by omega) (le_max_left _ _)
          have hm2 : 2 ^ wireAndDepth p (ws 1) ≤
              2 ^ max (wireAndDepth p (ws 0)) (wireAndDepth p (ws 1)) :=
            Nat.pow_le_pow_right (by omega) (le_max_right _ _)
          calc (t₁.mul t₂).negCount
              ≤ t₁.negCount + t₂.negCount := Finset.card_union_le _ _
            _ ≤ 2 ^ max (wireAndDepth p (ws 0)) (wireAndDepth p (ws 1)) +
                2 ^ max (wireAndDepth p (ws 0)) (wireAndDepth p (ws 1)) := by omega
            _ = 2 ^ (max (wireAndDepth p (ws 0)) (wireAndDepth p (ws 1)) + 1) := by
                rw [pow_succ, Nat.mul_two]
      · intro t ht
        simpa [Program.trace, wireAndDepth, programAndDepths] using
          ih (.gate j') t (by simpa using ht)

/-- Sufficient condition 2 (Section 1.1): if no input-output path of `C` has more than
`⌊log₂ w⌋` AND gates (with `w ≥ 1`), then `C` has negation width at most `w`. -/
theorem DeMorganCircuit.hasNegWidth_of_andDepth_le_log {n : ℕ} {f : BooleanFunction n}
    {C : DeMorganCircuit n 1} (hC : C.ComputesBool f) {w : ℕ} (hw : 1 ≤ w)
    (hd : wireAndDepth C.program (C.outputs 0) ≤ Nat.log 2 w) :
    C.HasNegWidth f w := by
  refine C.hasNegWidth_of_forall_nonzero hC fun t ht _ => ?_
  calc t.negCount
      ≤ 2 ^ wireAndDepth C.program (C.outputs 0) :=
        negCount_le_two_pow_wireAndDepth C.program (C.outputs 0) t ht
    _ ≤ 2 ^ Nat.log 2 w := Nat.pow_le_pow_right (by omega) hd
    _ ≤ w := Nat.pow_log_le_self 2 (by omega)

/-! ### Definition 1.7 (`K`-Approximation) and Complexity Measures (Section 6) -/

/-- Definition 1.7: A monotone Boolean function `h` `K`-approximates a monotone Boolean function `f`
(for `K > 0`) if there is a subset `P' ⊆ PI(f)` of size at least `|PI(f)| / K` whose disjunction
`g` satisfies `g ≤ h ≤ f`. -/
@[expose] def KApprox {n : ℕ} (f h : BooleanFunction n) (K : ℝ) : Prop :=
  Monotone h ∧
    ∃ P' : Finset (Finset (Fin n)),
      P' ⊆ primeImplicants f ∧
      ((primeImplicants f).card : ℝ) / K ≤ (P'.card : ℝ) ∧
      (∀ x, evalTermSet (P'.image Term.ofPos) x ≤ h x) ∧
      (∀ x, h x ≤ f x)

/-- Minimum size `C_+(f)` of a monotone circuit computing `f` (in `ℕ∞`). -/
@[expose] noncomputable def minMonotoneSize {n : ℕ} (f : BooleanFunction n) : ℕ∞ :=
  ecomplexity Monotone.interpretation (single f)

/-- Minimum size `C_w(f)` of a DeMorgan circuit of negation width at most `w` computing `f`. -/
@[expose] noncomputable def minDeMorganSize {n : ℕ} (f : BooleanFunction n) (w : ℕ) : ℕ∞ :=
  ⨅ (C : DeMorganCircuit n 1) (_ : C.ComputesBool f) (_ : C.HasNegWidth f w), (C.size : ℕ∞)

theorem minDeMorganSize_eq {n : ℕ} (f : BooleanFunction n) (w : ℕ) :
    minDeMorganSize f w =
      ⨅ (C : DeMorganCircuit n 1) (_ : C.ComputesBool f) (_ : C.HasNegWidth f w), (C.size : ℕ∞) :=
  rfl

/-- Minimum depth `D_+(f)` of a monotone circuit computing `f`. -/
@[expose] noncomputable def minMonotoneDepth {n : ℕ} (f : BooleanFunction n) : ℕ∞ :=
  ⨅ (C : MonotoneCircuit n 1) (_ : C.Computes Monotone.interpretation (single f)),
    (C.depth : ℕ∞)

/-- Minimum depth `D_w(f)` of a DeMorgan circuit of negation width at most `w` computing `f`. -/
@[expose] noncomputable def minDeMorganDepth {n : ℕ} (f : BooleanFunction n) (w : ℕ) : ℕ∞ :=
  ⨅ (C : DeMorganCircuit n 1) (_ : C.ComputesBool f) (_ : C.HasNegWidth f w), (C.depth : ℕ∞)

theorem minDeMorganDepth_eq {n : ℕ} (f : BooleanFunction n) (w : ℕ) :
    minDeMorganDepth f w =
      ⨅ (C : DeMorganCircuit n 1) (_ : C.ComputesBool f) (_ : C.HasNegWidth f w), (C.depth : ℕ∞) :=
  rfl

/-- Minimum leaf size `L_+(f)` of a monotone formula computing `f`. -/
@[expose] noncomputable def minMonotoneFormulaSize {n : ℕ} (f : BooleanFunction n) : ℕ∞ :=
  ⨅ (F : MonotoneFormula n) (_ : F.Computes Monotone.interpretation f), (F.leafSize : ℕ∞)

/-- Minimum leaf size `L_w(f)` of a DeMorgan formula of negation width at most `w` computing `f`. -/
@[expose] noncomputable def minDeMorganFormulaSize {n : ℕ} (f : BooleanFunction n) (w : ℕ) : ℕ∞ :=
  ⨅ (F : DeMorganFormula n) (_ : F.ComputesBool f) (_ : F.HasNegWidth f w), (F.leafSize : ℕ∞)

theorem minDeMorganFormulaSize_eq {n : ℕ} (f : BooleanFunction n) (w : ℕ) :
    minDeMorganFormulaSize f w =
      ⨅ (F : DeMorganFormula n) (_ : F.ComputesBool f) (_ : F.HasNegWidth f w),
        (F.leafSize : ℕ∞) :=
  rfl

end Papers.lipics_stacs_2019_41

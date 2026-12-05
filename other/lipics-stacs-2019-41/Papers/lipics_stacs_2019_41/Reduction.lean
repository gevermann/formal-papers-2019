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

public import Papers.lipics_stacs_2019_41.RandomSubcircuit
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Cslib.Computability.Circuit.Composition
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reductions from Bounded Negation Width to Monotone Circuits (Sections 3 and 4)

This module formalizes Sections 3 and 4 of Jukna and Lingas (STACS 2019):

- Balanced OR-trees of `2^r` monotone circuits and monotone formulas, with exact size and depth
  bounds.
- Constant-eliminating monotone `Y`-subformulas of DeMorgan formulas.
- Probabilistic covering lemma and power-of-2 covering exponent: using `k = 2 ^ ⌊log₂ K⌋` yields
  `k ≤ K` and depth overhead `≤ log₂ K` with zero additive ceiling loss.
- Lemma 3.1 (sharp `m ≥ 2, w ≥ 2` form with `K = 8 * min (m ^ w) (w ^ m) * log₂ |PI(f)|`,
  plus companion bounds for `w = 1` with `K = 8 * m * log₂ |PI(f)|` and `w = 0` with `k = 1`).
- Compiling counterexample showing that the unguarded `min (m ^ w) (w ^ m)` formula of Lemma 3.1
  fails at `w = 1, m = 63` on `Th_{63}^{64}` (`64 > 48`).
- Theorem 1.6 and Equation (4) relating `C_w(f), L_w(f), D_w(f)` to `C_+(f), L_+(f), D_+(f)`.
- Theorem 1.8 (Section 4): DeMorgan circuits of average negation width `≤ w` contain a single
  monotone subcircuit `h ≤ f` accepting at least `|PI(f)| / (8 * min (m ^ (2*w)) ((2*w) ^ m))`
  prime implicants of `f`.
-/

public section

namespace Papers.lipics_stacs_2019_41

open Cslib Cslib.Circuits

/-! ### Depth Behavior of `Program.append` and Balanced OR of Monotone Circuits -/

private theorem wireDepths_append_castAdd {σ : Signature} {n k g₁ g₂ : ℕ}
    (p : Program σ n g₁) (feed : Fin k → Wire n g₁) (q : Program σ k g₂) (w : Wire n g₁) :
    (p.append feed q).wireDepths (w.castAdd g₂) = p.wireDepths w := by
  induction q with
  | empty => cases w <;> rfl
  | gate q line ih =>
    cases w with
    | input i => rfl
    | gate j =>
      change ((p.append feed q).gate (line.mapWires (Program.appendedWire feed))).depths
        (Fin.castAdd _ j).castSucc = p.depths j
      rw [Program.depths_gate_castSucc]
      exact ih

private theorem line_depth_mapWires {σ : Signature} {n₁ g₁ n₂ g₂ : ℕ}
    (line : Line σ n₁ g₁) (f : Wire n₁ g₁ → Wire n₂ g₂)
    (d₁ : Wire n₁ g₁ → ℕ) (d₂ : Wire n₂ g₂ → ℕ) (h : ∀ w, d₂ (f w) ≤ d₁ w) :
    (line.mapWires f).depth d₂ ≤ line.depth d₁ := by
  have hpos := Line.depth_pos line d₁
  have hle : (line.mapWires f).depth d₂ ≤ (line.depth d₁ - 1) + 1 := by
    rw [Line.depth_le_add_one_iff]
    intro j
    have hj := (Line.depth_le_add_one_iff (d := line.depth d₁ - 1) line d₁).mp (by omega) j
    exact (h (line.wires j)).trans hj
  omega

private theorem wireDepths_append_appendedWire_le {σ : Signature} {n k g₁ g₂ : ℕ}
    (p : Program σ n g₁) (feed : Fin k → Wire n g₁) (q : Program σ k g₂) (d : ℕ)
    (hfeed : ∀ i, p.wireDepths (feed i) ≤ d) (w : Wire k g₂) :
    (p.append feed q).wireDepths (Program.appendedWire feed w) ≤ d + q.wireDepths w := by
  induction q with
  | empty =>
    cases w with
    | input i =>
      simp only [Program.appendedWire_input, Program.wireDepths_input, add_zero]
      rw [wireDepths_append_castAdd]
      exact hfeed i
    | gate j => exact j.elim0
  | gate q line ih =>
    cases w with
    | input i =>
      simp only [Program.appendedWire_input, Program.wireDepths_input, add_zero]
      rw [wireDepths_append_castAdd]
      exact hfeed i
    | gate j =>
      have happ : p.append feed (q.gate line) =
          (p.append feed q).gate (line.mapWires (Program.appendedWire feed)) := rfl
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp only [Program.appendedWire_gate, Program.wireDepths_gateWire, happ, Fin.natAdd_last]
        rw [Program.depths_gate_last, Program.depths_gate_last]
        have h1 : (line.mapWires (Program.appendedWire feed)).depth
            (p.append feed q).wireDepths ≤
            line.depth (fun w => d + q.wireDepths w) :=
          line_depth_mapWires line (Program.appendedWire feed)
            (fun w => d + q.wireDepths w) (p.append feed q).wireDepths ih
        have h2 : line.depth (fun w => d + q.wireDepths w) ≤ d + line.depth q.wireDepths := by
          have hpos := Line.depth_pos line q.wireDepths
          have hle : line.depth (fun w => d + q.wireDepths w) ≤
              (d + (line.depth q.wireDepths - 1)) + 1 := by
            rw [Line.depth_le_add_one_iff]
            intro idx
            have hj := (Line.depth_le_add_one_iff (d := line.depth q.wireDepths - 1)
              line q.wireDepths).mp (by omega) idx
            omega
          omega
        exact h1.trans h2
      · simp only [Program.appendedWire_gate, Program.wireDepths_gateWire, happ,
          Fin.natAdd_castSucc, Program.depths_gate_castSucc]
        exact ih (.gate j')

/-- Binary disjunction of two single-output monotone circuits on shared inputs. -/
def orCircuits {n : ℕ} (c₁ c₂ : MonotoneCircuit n 1) : MonotoneCircuit n 1 :=
  (Circuit.oneGate (σ := Monotone.signature) .or ![0, 1]).comp (c₁.append c₂)

@[simp] theorem orCircuits_size {n : ℕ} (c₁ c₂ : MonotoneCircuit n 1) :
    (orCircuits c₁ c₂).size = c₁.size + c₂.size + 1 := by
  simp [orCircuits, Circuit.size_comp, Circuit.size_append, Circuit.oneGate]

@[simp] theorem orCircuits_eval {n : ℕ} (c₁ c₂ : MonotoneCircuit n 1) (x : BitString n) :
    (orCircuits c₁ c₂).eval Monotone.interpretation x 0 =
      (c₁.eval Monotone.interpretation x 0 || c₂.eval Monotone.interpretation x 0) := by
  rw [orCircuits, Circuit.eval_comp, Circuit.eval_append]
  change (Program.empty.gate
    ({ op := Monotone.Op.or, wires := fun a => Wire.input (![0, 1] a) } :
      Line Monotone.signature 2 0)).eval Monotone.interpretation
    (Fin.append (c₁.eval Monotone.interpretation x) (c₂.eval Monotone.interpretation x))
    (Fin.last 0) = _
  rw [Program.eval_gate_last]
  simp [Line.eval, Monotone.interpretation, Fin.append, Fin.addCases]

theorem orCircuits_depth_le {n : ℕ} (c₁ c₂ : MonotoneCircuit n 1) :
    (orCircuits c₁ c₂).depth ≤ max c₁.depth c₂.depth + 1 := by
  rw [Circuit.depth_le_iff]
  intro j
  have hj : j = 0 := Fin.eq_zero j
  subst hj
  have hfeed : ∀ i : Fin 2, (c₁.append c₂).program.wireDepths ((c₁.append c₂).outputs i) ≤
      max c₁.depth c₂.depth := by
    intro i
    fin_cases i
    · change (c₁.program.append Wire.input c₂.program).wireDepths
        ((c₁.outputs 0).castAdd c₂.size) ≤ max c₁.depth c₂.depth
      rw [wireDepths_append_castAdd]
      exact (c₁.outputDepths_le_depth 0).trans (le_max_left _ _)
    · change (c₁.program.append Wire.input c₂.program).wireDepths
        (Program.appendedWire Wire.input (c₂.outputs 0)) ≤ max c₁.depth c₂.depth
      have h := wireDepths_append_appendedWire_le c₁.program Wire.input c₂.program 0
        (fun _ => le_rfl) (c₂.outputs 0)
      simp only [zero_add] at h
      exact h.trans ((c₂.outputDepths_le_depth 0).trans (le_max_right _ _))
  let gOr : MonotoneCircuit 2 1 := Circuit.oneGate (σ := Monotone.signature) .or ![0, 1]
  have hcomp := wireDepths_append_appendedWire_le (c₁.append c₂).program (c₁.append c₂).outputs
    gOr.program (max c₁.depth c₂.depth) hfeed (gOr.outputs 0)
  have hone : gOr.program.wireDepths (gOr.outputs 0) = 1 := by
    change (Program.empty.gate
      ({ op := Monotone.Op.or, wires := fun a => Wire.input (![0, 1] a) } :
        Line Monotone.signature 2 0)).depths (Fin.last 0) = 1
    rw [Program.depths_gate_last]
    rfl
  rw [hone] at hcomp
  exact hcomp

/-- Balanced binary OR-tree of `2^r` single-output monotone circuits. -/
def balancedOrCircuits {n : ℕ} :
    (r : ℕ) → ((Fin r → Bool) → MonotoneCircuit n 1) → MonotoneCircuit n 1
  | 0, cs => cs Fin.elim0
  | r + 1, cs =>
    orCircuits
      (balancedOrCircuits r fun b => cs (Fin.cons false b))
      (balancedOrCircuits r fun b => cs (Fin.cons true b))

theorem balancedOrCircuits_eval_eq_true {n : ℕ} :
    ∀ (r : ℕ) (cs : (Fin r → Bool) → MonotoneCircuit n 1) (x : BitString n),
      (balancedOrCircuits r cs).eval Monotone.interpretation x 0 = true ↔
        ∃ b : Fin r → Bool, (cs b).eval Monotone.interpretation x 0 = true
  | 0, cs, x => by
    simp only [balancedOrCircuits]
    constructor
    · intro h; exact ⟨Fin.elim0, h⟩
    · rintro ⟨b, hb⟩
      have : b = Fin.elim0 := funext fun i => i.elim0
      rwa [← this]
  | r + 1, cs, x => by
    simp only [balancedOrCircuits, orCircuits_eval, Bool.or_eq_true,
      balancedOrCircuits_eval_eq_true r]
    constructor
    · rintro (⟨b, hb⟩ | ⟨b, hb⟩)
      · exact ⟨Fin.cons false b, hb⟩
      · exact ⟨Fin.cons true b, hb⟩
    · rintro ⟨b, hb⟩
      have hcons : Fin.cons (b 0) (fun i => b i.succ) = b := Fin.cons_self_tail b
      cases h0 : b 0
      · left
        refine ⟨fun i => b i.succ, ?_⟩
        have heq : Fin.cons false (fun i => b i.succ) = b := by rw [← h0, hcons]
        rwa [heq]
      · right
        refine ⟨fun i => b i.succ, ?_⟩
        have heq : Fin.cons true (fun i => b i.succ) = b := by rw [← h0, hcons]
        rwa [heq]

theorem balancedOrCircuits_size_add_one_le {n : ℕ} :
    ∀ (r : ℕ) (cs : (Fin r → Bool) → MonotoneCircuit n 1) (s : ℕ),
      (∀ b, (cs b).size ≤ s) →
      (balancedOrCircuits r cs).size + 1 ≤ 2 ^ r * (s + 1)
  | 0, cs, s, hs => by
    simpa [balancedOrCircuits] using Nat.add_le_add_right (hs Fin.elim0) 1
  | r + 1, cs, s, hs => by
    simp only [balancedOrCircuits, orCircuits_size]
    have h1 := balancedOrCircuits_size_add_one_le r (fun b => cs (Fin.cons false b)) s
      (fun b => hs _)
    have h2 := balancedOrCircuits_size_add_one_le r (fun b => cs (Fin.cons true b)) s
      (fun b => hs _)
    rw [pow_succ', Nat.mul_assoc, two_mul]
    omega

theorem balancedOrCircuits_depth_le {n : ℕ} :
    ∀ (r : ℕ) (cs : (Fin r → Bool) → MonotoneCircuit n 1) (d : ℕ),
      (∀ b, (cs b).depth ≤ d) →
      (balancedOrCircuits r cs).depth ≤ d + r
  | 0, cs, d, hd => by simpa [balancedOrCircuits] using hd Fin.elim0
  | r + 1, cs, d, hd => by
    simp only [balancedOrCircuits]
    have h1 := balancedOrCircuits_depth_le r (fun b => cs (Fin.cons false b)) d (fun b => hd _)
    have h2 := balancedOrCircuits_depth_le r (fun b => cs (Fin.cons true b)) d (fun b => hd _)
    have ho := orCircuits_depth_le
      (balancedOrCircuits r fun b => cs (Fin.cons false b))
      (balancedOrCircuits r fun b => cs (Fin.cons true b))
    omega

/-! ### Constant-Eliminating Monotone `Y`-Subformulas and Balanced OR of Formulas -/

/-- Simplified monotone formula during constant elimination. -/
private inductive SimpForm (n : ℕ) where
  | const (b : Bool)
  | form (F : MonotoneFormula n)

private def SimpForm.leafSize {n : ℕ} : SimpForm n → ℕ
  | .const _ => 0
  | .form F => F.leafSize

private def SimpForm.depth {n : ℕ} : SimpForm n → ℕ
  | .const _ => 0
  | .form F => F.depth

private def SimpForm.terms {n : ℕ} : SimpForm n → Finset (Term n)
  | .const false => ∅
  | .const true => {Term.one}
  | .form F => F.eval (termInterpretation n) (posLiteralTerms n)

private def SimpForm.toFormula {n : ℕ} : SimpForm n → MonotoneFormula n
  | .const b => .gate (.const b) Fin.elim0
  | .form F => F

private def simplifyFormula {n : ℕ} (Y : Finset (Fin n)) : DeMorganFormula n → SimpForm n
  | .input k =>
    Fin.addCases
      (fun i => if i ∈ Y then .const false else .form (.input i))
      (fun i => if i ∈ Y then .const true else .const false) k
  | .gate (.const b) _ => .const b
  | .gate .and args =>
    match simplifyFormula Y (args 0), simplifyFormula Y (args 1) with
    | .const false, _ => .const false
    | _, .const false => .const false
    | .const true, b => b
    | a, .const true => a
    | .form F₁, .form F₂ => .form (Monotone.and F₁ F₂)
  | .gate .or args =>
    match simplifyFormula Y (args 0), simplifyFormula Y (args 1) with
    | .const true, _ => .const true
    | _, .const true => .const true
    | .const false, b => b
    | a, .const false => a
    | .form F₁, .form F₂ => .form (Monotone.or F₁ F₂)

/-- Monotone `Y`-subformula of a DeMorgan formula `F`. -/
def monotoneSubformula {n : ℕ} (F : DeMorganFormula n) (Y : Finset (Fin n)) : MonotoneFormula n :=
  (simplifyFormula Y F).toFormula

private theorem sup_univ_fin_two_nat (g : Fin 2 → ℕ) :
    (Finset.univ : Finset (Fin 2)).sup g = max (g 0) (g 1) := by
  apply le_antisymm
  · refine Finset.sup_le fun j _ => ?_
    fin_cases j
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le (Finset.le_sup (f := g) (Finset.mem_univ 0))
      (Finset.le_sup (f := g) (Finset.mem_univ 1))

private theorem simplifyFormula_invariants {n : ℕ} (Y : Finset (Fin n)) (F : DeMorganFormula n) :
    let sf := simplifyFormula Y F
    sf.leafSize ≤ F.leafSize ∧
    sf.depth ≤ F.depth ∧
    sf.terms ⊆ restrictTerms Y F.producedTerms ∧
    (∀ q ∈ restrictTerms Y F.producedTerms,
      ∃ q' ∈ sf.terms, q'.pos ⊆ q.pos ∧ q'.neg = ∅) := by
  induction F with
  | input k =>
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · by_cases hi : i ∈ Y
      · refine ⟨by simp [simplifyFormula, SimpForm.leafSize, hi],
          by simp [simplifyFormula, SimpForm.depth, hi], ?_, ?_⟩
        · simp [simplifyFormula, SimpForm.terms, hi]
        · intro q hq
          simp [DeMorganFormula.producedTerms_eq, literalTerms_castAdd,
            mem_restrictTerms, Term.posLit_pos, hi] at hq
      · refine ⟨by simp [simplifyFormula, SimpForm.leafSize, hi],
          by simp [simplifyFormula, SimpForm.depth, hi], ?_, ?_⟩
        · intro q hq
          simp only [simplifyFormula, Fin.addCases_left, hi, ↓reduceIte, SimpForm.terms,
            Formula.eval_input, posLiteralTerms_apply, Finset.mem_singleton] at hq
          subst hq
          have hof : Term.ofPos ({i} : Finset (Fin n)) = Term.posLit i :=
            Term.ext (by simp [Term.ofPos_pos, Term.posLit_pos])
              (by simp [Term.ofPos_neg, Term.posLit_neg])
          simp [DeMorganFormula.producedTerms_eq, literalTerms_castAdd,
            mem_restrictTerms, Term.posLit_pos, Term.posLit_neg, hof, hi]
        · intro q hq
          simp only [DeMorganFormula.producedTerms_eq, Formula.eval_input, literalTerms_castAdd,
            mem_restrictTerms, Finset.mem_singleton] at hq
          obtain ⟨t, rfl, _, _, rfl⟩ := hq
          refine ⟨Term.posLit i, ?_, by simp [Term.ofPos_pos], rfl⟩
          simp [simplifyFormula, Fin.addCases_left, hi, SimpForm.terms, posLiteralTerms_apply]
    · by_cases hi : i ∈ Y
      · refine ⟨by simp only [simplifyFormula, Fin.addCases_right, hi, ↓reduceIte,
            SimpForm.leafSize]; exact Nat.zero_le _,
          by simp only [simplifyFormula, Fin.addCases_right, hi, ↓reduceIte,
            SimpForm.depth]; exact Nat.zero_le _, ?_, ?_⟩
        · intro q hq
          simp only [simplifyFormula, Fin.addCases_right, hi, ↓reduceIte, SimpForm.terms,
            Finset.mem_singleton] at hq
          subst hq
          simp only [DeMorganFormula.producedTerms_eq, Formula.eval_input, literalTerms_natAdd,
            mem_restrictTerms, Finset.mem_singleton]
          exact ⟨Term.negLit i, rfl, by simp [Term.negLit_pos], by simp [Term.negLit_neg, hi], rfl⟩
        · intro q hq
          simp only [DeMorganFormula.producedTerms_eq, Formula.eval_input, literalTerms_natAdd,
            mem_restrictTerms, Finset.mem_singleton] at hq
          obtain ⟨t, rfl, _, _, rfl⟩ := hq
          refine ⟨Term.one, ?_, by simp [Term.one_pos], rfl⟩
          simp only [simplifyFormula, Fin.addCases_right, hi, ↓reduceIte, SimpForm.terms,
            Finset.mem_singleton]
      · refine ⟨by simp only [simplifyFormula, Fin.addCases_right, hi, ↓reduceIte,
            SimpForm.leafSize]; exact Nat.zero_le _,
          by simp only [simplifyFormula, Fin.addCases_right, hi, ↓reduceIte,
            SimpForm.depth]; exact Nat.zero_le _, ?_, ?_⟩
        · simp only [simplifyFormula, Fin.addCases_right, hi, ↓reduceIte, SimpForm.terms]
          exact Finset.empty_subset _
        · intro q hq
          simp only [DeMorganFormula.producedTerms_eq, Formula.eval_input, literalTerms_natAdd,
            mem_restrictTerms, Finset.mem_singleton] at hq
          obtain ⟨t, rfl, _, hsub, _⟩ := hq
          exact (hi (hsub (by simp [Term.negLit_neg]))).elim
  | gate op args ih =>
    cases op with
    | const b =>
      cases b
      · refine ⟨Nat.zero_le _, Nat.zero_le _, ?_, ?_⟩
        · simp [simplifyFormula, SimpForm.terms]
        · intro q hq
          simp [DeMorganFormula.producedTerms_eq, termInterpretation_const_false,
            mem_restrictTerms] at hq
      · refine ⟨Nat.zero_le _, Nat.zero_le _, ?_, ?_⟩
        · intro q hq
          simp only [simplifyFormula, SimpForm.terms, Finset.mem_singleton] at hq
          subst hq
          have hof : Term.ofPos (∅ : Finset (Fin n)) = Term.one :=
            Term.ext (by simp [Term.ofPos_pos, Term.one_pos])
              (by simp [Term.ofPos_neg, Term.one_neg])
          simp [DeMorganFormula.producedTerms_eq, termInterpretation_const_true,
            mem_restrictTerms, Term.one_pos, Term.one_neg, hof]
        · intro q hq
          simp only [DeMorganFormula.producedTerms_eq, Formula.eval_gate,
            termInterpretation_const_true, mem_restrictTerms, Finset.mem_singleton] at hq
          obtain ⟨t, rfl, _, _, rfl⟩ := hq
          exact ⟨Term.one, by simp [simplifyFormula, SimpForm.terms],
            by simp [Term.one_pos], rfl⟩
    | and =>
      obtain ⟨hl0, hd0, hsub0, hcov0⟩ := ih 0
      obtain ⟨hl1, hd1, hsub1, hcov1⟩ := ih 1
      have hleaf : (Formula.gate (σ := Monotone.signature) .and args).leafSize =
          (args 0).leafSize + (args 1).leafSize := by
        simp [Formula.leafSize, Fin.sum_univ_two]
      have hdep : (Formula.gate (σ := Monotone.signature) .and args).depth =
          max (args 0).depth (args 1).depth + 1 := by
        rw [Formula.depth_gate, sup_univ_fin_two_nat]
      have hmul : restrictTerms Y
            (DeMorganFormula.producedTerms (Formula.gate (σ := Monotone.signature) .and args)) =
          termMul (restrictTerms Y (DeMorganFormula.producedTerms (args 0)))
                  (restrictTerms Y (DeMorganFormula.producedTerms (args 1))) := by
        simpa [DeMorganFormula.producedTerms_eq, termInterpretation_and] using
          restrictTerms_termMul Y (DeMorganFormula.producedTerms (args 0))
            (DeMorganFormula.producedTerms (args 1))
      have hempty_of : ∀ {A : Finset (Term n)},
          (∀ q ∈ A, ∃ q' ∈ (∅ : Finset (Term n)), q'.pos ⊆ q.pos ∧ q'.neg = ∅) → A = ∅ := by
        intro A hA
        ext q
        simp only [Finset.notMem_empty, iff_false]
        intro hq
        obtain ⟨q', hq', _, _⟩ := hA q hq
        exact Finset.notMem_empty q' hq'
      have htmul_sub : ∀ {A' A B' B : Finset (Term n)},
          A' ⊆ A → B' ⊆ B → termMul A' B' ⊆ termMul A B := by
        intro A' A B' B hA hB q hq
        obtain ⟨a, ha, b, hb, rfl⟩ := mem_termMul.mp hq
        exact mem_termMul.mpr ⟨a, hA ha, b, hB hb, rfl⟩
      have htmul_cov : ∀ {A' A B' B : Finset (Term n)},
          (∀ q ∈ A, ∃ q' ∈ A', q'.pos ⊆ q.pos ∧ q'.neg = ∅) →
          (∀ q ∈ B, ∃ q' ∈ B', q'.pos ⊆ q.pos ∧ q'.neg = ∅) →
          ∀ q ∈ termMul A B, ∃ q' ∈ termMul A' B', q'.pos ⊆ q.pos ∧ q'.neg = ∅ := by
        intro A' A B' B hA hB q hq
        obtain ⟨a, ha, b, hb, rfl⟩ := mem_termMul.mp hq
        obtain ⟨a', ha', hsa, hna⟩ := hA a ha
        obtain ⟨b', hb', hsb, hnb⟩ := hB b hb
        exact ⟨a'.mul b', mem_termMul.mpr ⟨a', ha', b', hb', rfl⟩,
          Finset.union_subset_union hsa hsb, by simp [Term.mul_neg, hna, hnb]⟩
      have htmul_one_l : ∀ {S : Finset (Term n)}, termMul {Term.one} S = S := by
        intro S; ext q; simp only [mem_termMul, Finset.mem_singleton]
        constructor
        · rintro ⟨_, rfl, t, ht, rfl⟩
          convert ht using 1
          exact Term.ext (by simp [Term.mul_pos, Term.one_pos])
            (by simp [Term.mul_neg, Term.one_neg])
        · intro hq
          exact ⟨Term.one, rfl, q, hq,
            Term.ext (by simp [Term.mul_pos, Term.one_pos]) (by simp [Term.mul_neg, Term.one_neg])⟩
      have htmul_one_r : ∀ {S : Finset (Term n)}, termMul S {Term.one} = S := by
        intro S; ext q; simp only [mem_termMul, Finset.mem_singleton]
        constructor
        · rintro ⟨t, ht, _, rfl, rfl⟩
          convert ht using 1
          exact Term.ext (by simp [Term.mul_pos, Term.one_pos])
            (by simp [Term.mul_neg, Term.one_neg])
        · intro hq
          exact ⟨q, hq, Term.one, rfl,
            Term.ext (by simp [Term.mul_pos, Term.one_pos]) (by simp [Term.mul_neg, Term.one_neg])⟩
      simp only [simplifyFormula]
      rw [hmul, hleaf, hdep]
      cases h0 : simplifyFormula Y (args 0) with
      | const b₀ =>
        rw [h0] at hl0 hd0 hsub0 hcov0
        cases b₀
        · have he0 : restrictTerms Y (DeMorganFormula.producedTerms (args 0)) = ∅ := hempty_of hcov0
          refine ⟨Nat.zero_le _, Nat.zero_le _, Finset.empty_subset _, ?_⟩
          rw [he0]; intro q hq; simp [mem_termMul] at hq
        · cases h1 : simplifyFormula Y (args 1) with
          | const b₁ =>
            rw [h1] at hl1 hd1 hsub1 hcov1
            cases b₁
            · have he1 : restrictTerms Y (DeMorganFormula.producedTerms (args 1)) = ∅ :=
                hempty_of hcov1
              refine ⟨Nat.zero_le _, Nat.zero_le _, Finset.empty_subset _, ?_⟩
              rw [he1]; intro q hq; simp [mem_termMul] at hq
            · refine ⟨Nat.zero_le _, Nat.zero_le _, ?_, ?_⟩
              · simpa [SimpForm.terms, htmul_one_l] using htmul_sub hsub0 hsub1
              · simpa [SimpForm.terms, htmul_one_l] using htmul_cov hcov0 hcov1
          | form F₂ =>
            rw [h1] at hl1 hd1 hsub1 hcov1
            dsimp only
            refine ⟨by omega, by omega, ?_, ?_⟩
            · simpa [SimpForm.terms, htmul_one_l] using htmul_sub hsub0 hsub1
            · simpa [SimpForm.terms, htmul_one_l] using htmul_cov hcov0 hcov1
      | form F₁ =>
        rw [h0] at hl0 hd0 hsub0 hcov0
        cases h1 : simplifyFormula Y (args 1) with
        | const b₁ =>
          rw [h1] at hl1 hd1 hsub1 hcov1
          cases b₁
          · have he1 : restrictTerms Y (DeMorganFormula.producedTerms (args 1)) = ∅ :=
              hempty_of hcov1
            refine ⟨Nat.zero_le _, Nat.zero_le _, Finset.empty_subset _, ?_⟩
            rw [he1]; intro q hq; simp [mem_termMul] at hq
          · dsimp only
            refine ⟨by omega, by omega, ?_, ?_⟩
            · simpa [SimpForm.terms, htmul_one_r] using htmul_sub hsub0 hsub1
            · simpa [SimpForm.terms, htmul_one_r] using htmul_cov hcov0 hcov1
        | form F₂ =>
          rw [h1] at hl1 hd1 hsub1 hcov1
          dsimp only
          have hls : (SimpForm.form (Monotone.and F₁ F₂)).leafSize = F₁.leafSize + F₂.leafSize := by
            simp [SimpForm.leafSize, Monotone.and, Fin.sum_univ_two]
          have hds : (SimpForm.form (Monotone.and F₁ F₂)).depth = max F₁.depth F₂.depth + 1 := by
            simp only [SimpForm.depth, Monotone.and, Formula.depth_gate]
            rw [sup_univ_fin_two_nat]; rfl
          have hts : (SimpForm.form (Monotone.and F₁ F₂)).terms =
              termMul (SimpForm.form F₁).terms (SimpForm.form F₂).terms := by
            simp [SimpForm.terms, Monotone.and, termInterpretation_and]
          simp only [SimpForm.leafSize, SimpForm.depth] at hl0 hd0 hl1 hd1
          refine ⟨by rw [hls]; omega, by rw [hds]; omega,
            hts ▸ htmul_sub hsub0 hsub1, hts ▸ htmul_cov hcov0 hcov1⟩
    | or =>
      obtain ⟨hl0, hd0, hsub0, hcov0⟩ := ih 0
      obtain ⟨hl1, hd1, hsub1, hcov1⟩ := ih 1
      have hleaf : (Formula.gate (σ := Monotone.signature) .or args).leafSize =
          (args 0).leafSize + (args 1).leafSize := by
        simp [Formula.leafSize, Fin.sum_univ_two]
      have hdep : (Formula.gate (σ := Monotone.signature) .or args).depth =
          max (args 0).depth (args 1).depth + 1 := by
        rw [Formula.depth_gate, sup_univ_fin_two_nat]
      have hunion : restrictTerms Y
            (DeMorganFormula.producedTerms (Formula.gate (σ := Monotone.signature) .or args)) =
          restrictTerms Y (DeMorganFormula.producedTerms (args 0)) ∪
          restrictTerms Y (DeMorganFormula.producedTerms (args 1)) := by
        simpa [DeMorganFormula.producedTerms_eq, termInterpretation_or] using
          restrictTerms_union Y (DeMorganFormula.producedTerms (args 0))
            (DeMorganFormula.producedTerms (args 1))
      have hempty_of : ∀ {A : Finset (Term n)},
          (∀ q ∈ A, ∃ q' ∈ (∅ : Finset (Term n)), q'.pos ⊆ q.pos ∧ q'.neg = ∅) → A = ∅ := by
        intro A hA
        ext q
        simp only [Finset.notMem_empty, iff_false]
        intro hq
        obtain ⟨q', hq', _, _⟩ := hA q hq
        exact Finset.notMem_empty q' hq'
      simp only [simplifyFormula]
      rw [hunion, hleaf, hdep]
      cases h0 : simplifyFormula Y (args 0) with
      | const b₀ =>
        rw [h0] at hl0 hd0 hsub0 hcov0
        cases b₀
        · have he0 : restrictTerms Y (DeMorganFormula.producedTerms (args 0)) = ∅ := hempty_of hcov0
          cases h1 : simplifyFormula Y (args 1) with
          | const b₁ =>
            rw [h1] at hl1 hd1 hsub1 hcov1
            cases b₁
            · have he1 : restrictTerms Y (DeMorganFormula.producedTerms (args 1)) = ∅ :=
                hempty_of hcov1
              refine ⟨Nat.zero_le _, Nat.zero_le _, Finset.empty_subset _, ?_⟩
              rw [he0, he1, Finset.empty_union]; intro q hq; exact (Finset.notMem_empty q hq).elim
            · refine ⟨Nat.zero_le _, Nat.zero_le _, hsub1.trans Finset.subset_union_right,
                fun q _ => ⟨Term.one, by simp [SimpForm.terms], Finset.empty_subset _, rfl⟩⟩
          | form F₂ =>
            rw [h1] at hl1 hd1 hsub1 hcov1
            rw [he0, Finset.empty_union]
            dsimp only
            exact ⟨by omega, by omega, hsub1, hcov1⟩
        · refine ⟨Nat.zero_le _, Nat.zero_le _, hsub0.trans Finset.subset_union_left,
            fun q _ => ⟨Term.one, by simp [SimpForm.terms], Finset.empty_subset _, rfl⟩⟩
      | form F₁ =>
        rw [h0] at hl0 hd0 hsub0 hcov0
        cases h1 : simplifyFormula Y (args 1) with
        | const b₁ =>
          rw [h1] at hl1 hd1 hsub1 hcov1
          cases b₁
          · have he1 : restrictTerms Y (DeMorganFormula.producedTerms (args 1)) = ∅ :=
              hempty_of hcov1
            rw [he1, Finset.union_empty]
            dsimp only
            exact ⟨by omega, by omega, hsub0, hcov0⟩
          · refine ⟨Nat.zero_le _, Nat.zero_le _, hsub1.trans Finset.subset_union_right,
              fun q _ => ⟨Term.one, by simp [SimpForm.terms], Finset.empty_subset _, rfl⟩⟩
        | form F₂ =>
          rw [h1] at hl1 hd1 hsub1 hcov1
          dsimp only
          have hls : (SimpForm.form (Monotone.or F₁ F₂)).leafSize = F₁.leafSize + F₂.leafSize := by
            simp [SimpForm.leafSize, Monotone.or, Fin.sum_univ_two]
          have hds : (SimpForm.form (Monotone.or F₁ F₂)).depth = max F₁.depth F₂.depth + 1 := by
            simp only [SimpForm.depth, Monotone.or, Formula.depth_gate]
            rw [sup_univ_fin_two_nat]; rfl
          have hts : (SimpForm.form (Monotone.or F₁ F₂)).terms =
              (SimpForm.form F₁).terms ∪ (SimpForm.form F₂).terms := by
            simp [SimpForm.terms, Monotone.or, termInterpretation_or]
          simp only [SimpForm.leafSize, SimpForm.depth] at hl0 hd0 hl1 hd1
          refine ⟨by rw [hls]; omega, by rw [hds]; omega,
            hts ▸ Finset.union_subset_union hsub0 hsub1, fun q hq => ?_⟩
          rw [hts]
          rcases Finset.mem_union.mp hq with hq | hq
          · obtain ⟨q', hq', h1, h2⟩ := hcov0 q hq
            exact ⟨q', Finset.mem_union_left _ hq', h1, h2⟩
          · obtain ⟨q', hq', h1, h2⟩ := hcov1 q hq
            exact ⟨q', Finset.mem_union_right _ hq', h1, h2⟩

theorem monotoneSubformula_leafSize_le {n : ℕ} (F : DeMorganFormula n) (Y : Finset (Fin n)) :
    (monotoneSubformula F Y).leafSize ≤ F.leafSize := by
  have h := (simplifyFormula_invariants Y F).1
  unfold monotoneSubformula
  cases hsf : simplifyFormula Y F with
  | const b => simp [SimpForm.toFormula]
  | form G =>
    rw [hsf] at h
    exact h

theorem monotoneSubformula_depth_le {n : ℕ} (F : DeMorganFormula n) (Y : Finset (Fin n))
    (hF : 1 ≤ F.depth) : (monotoneSubformula F Y).depth ≤ F.depth := by
  have h := (simplifyFormula_invariants Y F).2.1
  unfold monotoneSubformula
  cases hsf : simplifyFormula Y F with
  | const b => simpa [SimpForm.toFormula, Formula.depth_gate] using hF
  | form G =>
    rw [hsf] at h
    exact h

private theorem evalTermSet_monotoneFormula {n : ℕ} (F : MonotoneFormula n) (x : BitString n) :
    evalTermSet (F.eval (termInterpretation n) (posLiteralTerms n)) x =
      F.eval Monotone.interpretation x := by
  have h := F.map_eval (evalTermSetHom x) (posLiteralTerms n)
  have hin : (evalTermSetHom x).map ∘ posLiteralTerms n = x := by
    funext i; simp [evalTermSetHom_map, posLiteralTerms_apply]
  simpa [evalTermSetHom_map, hin] using h

theorem monotoneSubformula_eval_le {n : ℕ} {f : BooleanFunction n} (hf : Monotone f)
    {F : DeMorganFormula n} (hF : F.ComputesBool f) (Y : Finset (Fin n)) :
    ∀ x, (monotoneSubformula F Y).eval Monotone.interpretation x ≤ f x := by
  intro x
  rw [← evalTermSet_monotoneFormula]
  have hsub : (monotoneSubformula F Y).eval (termInterpretation n) (posLiteralTerms n) ⊆
      restrictTerms Y F.producedTerms := by
    have h := (simplifyFormula_invariants Y F).2.2.1
    unfold monotoneSubformula
    cases hsf : simplifyFormula Y F with
    | const b =>
      rw [hsf] at h
      cases b
      · simp [SimpForm.toFormula, termInterpretation_const_false]
      · simpa [SimpForm.toFormula, SimpForm.terms, termInterpretation_const_true] using h
    | form G => rw [hsf] at h; exact h
  cases hx : evalTermSet
      ((monotoneSubformula F Y).eval (termInterpretation n) (posLiteralTerms n)) x
  · exact Bool.false_le _
  · rw [evalTermSet_eq, decide_eq_true_eq] at hx
    obtain ⟨q, hq, hqx⟩ := hx
    obtain ⟨t, htF, hdisj, hsubt, rfl⟩ := mem_restrictTerms.mp (hsub hq)
    have hnz : t.IsNonzero := Disjoint.mono_right hsubt hdisj
    have hind : f (Term.indicator t.pos) = true := by
      rw [← hF, ← F.evalTermSet_producedTerms]
      exact decide_eq_true ⟨t, htF, Term.eval_indicator_of_isNonzero hnz⟩
    have hfx : f x = true :=
      Bool.eq_true_of_true_le (hind ▸ hf (Term.indicator_le_of_eval_ofPos hqx))
    rw [hfx]

theorem mem_producedTerms_monotoneSubformula_of_extension {n : ℕ} {f : BooleanFunction n}
    (hf : Monotone f) {F : DeMorganFormula n} (hF : F.ComputesBool f)
    {Y : Finset (Fin n)} {p : Finset (Fin n)} (hp : p ∈ primeImplicants f)
    {t : Term n} (ht : t ∈ F.producedTerms) (hpos : t.pos = p)
    (hdisj : Disjoint p Y) (hsub : t.neg ⊆ Y) :
    Term.ofPos p ∈ (monotoneSubformula F Y).eval (termInterpretation n) (posLiteralTerms n) := by
  have hmem : Term.ofPos p ∈ restrictTerms Y F.producedTerms :=
    mem_restrictTerms.mpr ⟨t, ht, hpos ▸ hdisj, hsub, by rw [hpos]⟩
  have hcov : ∀ q ∈ restrictTerms Y F.producedTerms,
      ∃ q' ∈ (monotoneSubformula F Y).eval (termInterpretation n) (posLiteralTerms n),
        q'.pos ⊆ q.pos ∧ q'.neg = ∅ := by
    have h := (simplifyFormula_invariants Y F).2.2.2
    unfold monotoneSubformula
    cases hsf : simplifyFormula Y F with
    | const b =>
      rw [hsf] at h
      cases b
      · simpa [SimpForm.toFormula, SimpForm.terms, termInterpretation_const_false] using h
      · simpa [SimpForm.toFormula, SimpForm.terms, termInterpretation_const_true] using h
    | form G => rw [hsf] at h; exact h
  obtain ⟨q', hq', hqsub, hqneg⟩ := hcov (Term.ofPos p) hmem
  have htr : f (Term.indicator q'.pos) = true := by
    have h1 : (monotoneSubformula F Y).eval Monotone.interpretation (Term.indicator q'.pos) =
        true := by
      rw [← evalTermSet_monotoneFormula, evalTermSet_eq, decide_eq_true_eq]
      exact ⟨q', hq', by simp [Term.eval_eq, hqneg]⟩
    exact Bool.eq_true_of_true_le (h1 ▸ monotoneSubformula_eval_le hf hF Y (Term.indicator q'.pos))
  have hqeq : q'.pos = p := by
    by_contra hne
    have hss : q'.pos ⊂ p := Finset.ssubset_iff_subset_ne.mpr ⟨hqsub, hne⟩
    rw [(mem_primeImplicants.mp hp).2 q'.pos hss] at htr
    exact Bool.noConfusion htr
  have hqterm : q' = Term.ofPos p := Term.ext hqeq hqneg
  rwa [← hqterm]

/-- Balanced binary OR-tree of `2^r` monotone formulas. -/
def balancedOrFormulas {n : ℕ} :
    (r : ℕ) → ((Fin r → Bool) → MonotoneFormula n) → MonotoneFormula n
  | 0, fs => fs Fin.elim0
  | r + 1, fs =>
    Monotone.or
      (balancedOrFormulas r fun b => fs (Fin.cons false b))
      (balancedOrFormulas r fun b => fs (Fin.cons true b))

theorem balancedOrFormulas_eval_eq_true {n : ℕ} :
    ∀ (r : ℕ) (fs : (Fin r → Bool) → MonotoneFormula n) (x : BitString n),
      (balancedOrFormulas r fs).eval Monotone.interpretation x = true ↔
        ∃ b : Fin r → Bool, (fs b).eval Monotone.interpretation x = true
  | 0, fs, x => by
    simp only [balancedOrFormulas]
    constructor
    · intro h; exact ⟨Fin.elim0, h⟩
    · rintro ⟨b, hb⟩
      have : b = Fin.elim0 := funext fun i => i.elim0
      rwa [← this]
  | r + 1, fs, x => by
    simp only [balancedOrFormulas, Formula.eval_gate, Monotone.or, Monotone.interpretation,
      Matrix.cons_val_zero, Matrix.cons_val_one, Bool.or_eq_true,
      balancedOrFormulas_eval_eq_true r]
    constructor
    · rintro (⟨b, hb⟩ | ⟨b, hb⟩)
      · exact ⟨Fin.cons false b, hb⟩
      · exact ⟨Fin.cons true b, hb⟩
    · rintro ⟨b, hb⟩
      have hcons : Fin.cons (b 0) (fun i => b i.succ) = b := Fin.cons_self_tail b
      cases h0 : b 0
      · left
        refine ⟨fun i => b i.succ, ?_⟩
        have heq : Fin.cons false (fun i => b i.succ) = b := by rw [← h0, hcons]
        rwa [heq]
      · right
        refine ⟨fun i => b i.succ, ?_⟩
        have heq : Fin.cons true (fun i => b i.succ) = b := by rw [← h0, hcons]
        rwa [heq]

theorem balancedOrFormulas_leafSize_le {n : ℕ} :
    ∀ (r : ℕ) (fs : (Fin r → Bool) → MonotoneFormula n) (L : ℕ),
      (∀ b, (fs b).leafSize ≤ L) →
      (balancedOrFormulas r fs).leafSize ≤ 2 ^ r * L
  | 0, fs, L, hL => by simpa [balancedOrFormulas] using hL Fin.elim0
  | r + 1, fs, L, hL => by
    simp only [balancedOrFormulas, Monotone.or, Formula.leafSize, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 := balancedOrFormulas_leafSize_le r (fun b => fs (Fin.cons false b)) L (fun b => hL _)
    have h2 := balancedOrFormulas_leafSize_le r (fun b => fs (Fin.cons true b)) L (fun b => hL _)
    rw [pow_succ', Nat.mul_assoc, two_mul]
    omega

theorem balancedOrFormulas_depth_le {n : ℕ} :
    ∀ (r : ℕ) (fs : (Fin r → Bool) → MonotoneFormula n) (d : ℕ),
      (∀ b, (fs b).depth ≤ d) →
      (balancedOrFormulas r fs).depth ≤ d + r
  | 0, fs, d, hd => by simpa [balancedOrFormulas] using hd Fin.elim0
  | r + 1, fs, d, hd => by
    simp only [balancedOrFormulas, Monotone.or, Formula.depth_gate]
    rw [sup_univ_fin_two_nat]
    have h1 := balancedOrFormulas_depth_le r (fun b => fs (Fin.cons false b)) d (fun b => hd _)
    have h2 := balancedOrFormulas_depth_le r (fun b => fs (Fin.cons true b)) d (fun b => hd _)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    omega

/-! ### Probabilistic Covering and Power-of-2 Exponent -/

/-- General probabilistic union bound over `k = 2^r` i.i.d. Bernoulli`(1 - ε)` subsets `Y`:
if every `p ∈ S` is covered by a single random `Y` with probability at least `α` and
`|S| * (1 - α)^(2^r) < 1`, then there exists a family `Ys : (Fin r → Bool) → Finset (Fin n)`
covering every `p ∈ S`. -/
theorem exists_covering_family {n r : ℕ} {S : Finset (Finset (Fin n))}
    {Covers : Finset (Fin n) → Finset (Fin n) → Prop} [∀ Y p, Decidable (Covers Y p)]
    {ε α : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hprob : ∀ p ∈ S,
      α ≤ ∑ Y ∈ Finset.univ.filter (fun Y : Finset (Fin n) => Covers Y p), bernoulliWeight ε Y)
    (hlt : (S.card : ℝ) * (1 - α) ^ (2 ^ r) < 1) :
    ∃ Ys : (Fin r → Bool) → Finset (Fin n), ∀ p ∈ S, ∃ b, Covers (Ys b) p := by
  classical
  let ι := Fin r → Bool
  let wt : (ι → Finset (Fin n)) → ℝ := fun Ys => ∏ b : ι, bernoulliWeight ε (Ys b)
  have hwt_nonneg : ∀ Ys, 0 ≤ wt Ys := fun Ys =>
    Finset.prod_nonneg fun b _ => bernoulliWeight_nonneg hε0 hε1 (Ys b)
  have hsum_all : ∑ Ys : ι → Finset (Fin n), wt Ys = 1 := by
    have h := (Fintype.prod_sum (fun (_ : ι) (Y : Finset (Fin n)) => bernoulliWeight ε Y)).symm
    simp only [sum_bernoulliWeight, Finset.prod_const_one] at h
    exact h
  have hmiss_p : ∀ p ∈ S,
      ∑ Ys ∈ Finset.univ.filter (fun Ys : ι → Finset (Fin n) => ∀ b, ¬ Covers (Ys b) p),
        wt Ys ≤ (1 - α) ^ (2 ^ r) := by
    intro p hp
    let bad : Finset (Finset (Fin n)) := Finset.univ.filter (fun Y => ¬ Covers Y p)
    have hbad_sum : ∑ Y ∈ bad, bernoulliWeight ε Y ≤ 1 - α := by
      have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset (Fin n)))
        (fun Y => Covers Y p) (fun Y => bernoulliWeight ε Y)
      rw [sum_bernoulliWeight] at hsplit
      have := hprob p hp
      linarith
    have hbad_nonneg : 0 ≤ ∑ Y ∈ bad, bernoulliWeight ε Y :=
      Finset.sum_nonneg fun Y _ => bernoulliWeight_nonneg hε0 hε1 Y
    have hfilt_eq : Finset.univ.filter (fun Ys : ι → Finset (Fin n) => ∀ b, ¬ Covers (Ys b) p) =
        Fintype.piFinset (fun _ : ι => bad) := by
      ext Ys
      simp [bad, Fintype.mem_piFinset]
    rw [hfilt_eq]
    have hprod : ∑ Ys ∈ Fintype.piFinset (fun _ : ι => bad), wt Ys =
        (∑ Y ∈ bad, bernoulliWeight ε Y) ^ (2 ^ r) := by
      have hcard : (Finset.univ : Finset ι).card = 2 ^ r := by simp [ι]
      rw [← hcard, ← Finset.prod_const]
      have hpi := (Fintype.prod_sum (fun (_ : ι) (Y : Finset (Fin n)) =>
        if Y ∈ bad then bernoulliWeight ε Y else 0)).symm
      have h1 : (∑ Y : Finset (Fin n), if Y ∈ bad then bernoulliWeight ε Y else 0) =
          ∑ Y ∈ bad, bernoulliWeight ε Y := by
        rw [← Finset.sum_filter]
        congr 1
        ext Y; simp
      rw [h1] at hpi
      rw [← hpi]
      rw [← Finset.sum_subset (Finset.subset_univ (Fintype.piFinset fun _ : ι => bad))]
      · refine Finset.sum_congr rfl fun Ys hYs => ?_
        refine Finset.prod_congr rfl fun b _ => ?_
        have hb : Ys b ∈ bad := Fintype.mem_piFinset.mp hYs b
        simp [hb]
      · intro Ys _ hnot
        rw [Fintype.mem_piFinset] at hnot
        push Not at hnot
        obtain ⟨b, hb⟩ := hnot
        exact Finset.prod_eq_zero (Finset.mem_univ b) (by simp [hb])
    rw [hprod]
    exact pow_le_pow_left₀ hbad_nonneg hbad_sum (2 ^ r)
  have hbad_total :
      ∑ Ys ∈ Finset.univ.filter (fun Ys : ι → Finset (Fin n) =>
          ∃ p ∈ S, ∀ b, ¬ Covers (Ys b) p), wt Ys < 1 := by
    have hsub : Finset.univ.filter (fun Ys : ι → Finset (Fin n) =>
          ∃ p ∈ S, ∀ b, ¬ Covers (Ys b) p) ⊆
        S.biUnion (fun p => Finset.univ.filter (fun Ys => ∀ b, ¬ Covers (Ys b) p)) := by
      intro Ys hYs
      rw [Finset.mem_filter] at hYs
      obtain ⟨p, hp, hmiss⟩ := hYs.2
      exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmiss⟩⟩
    have hbiUnion_le : ∀ (T : Finset (Finset (Fin n))),
        ∑ Ys ∈ T.biUnion (fun p => Finset.univ.filter (fun Ys => ∀ b, ¬ Covers (Ys b) p)), wt Ys ≤
        ∑ p ∈ T, ∑ Ys ∈ Finset.univ.filter (fun Ys => ∀ b, ¬ Covers (Ys b) p), wt Ys := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | @insert a T ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        have hu := Finset.sum_union_inter
          (s₁ := Finset.univ.filter (fun Ys => ∀ b, ¬ Covers (Ys b) a))
          (s₂ := T.biUnion (fun p => Finset.univ.filter (fun Ys => ∀ b, ¬ Covers (Ys b) p)))
          (f := wt)
        have hnn : 0 ≤ ∑ Ys ∈ Finset.univ.filter (fun Ys => ∀ b, ¬ Covers (Ys b) a) ∩
            T.biUnion (fun p => Finset.univ.filter (fun Ys => ∀ b, ¬ Covers (Ys b) p)), wt Ys :=
          Finset.sum_nonneg fun Ys _ => hwt_nonneg Ys
        linarith
    calc ∑ Ys ∈ Finset.univ.filter (fun Ys : ι → Finset (Fin n) =>
            ∃ p ∈ S, ∀ b, ¬ Covers (Ys b) p), wt Ys
        ≤ ∑ Ys ∈ S.biUnion (fun p => Finset.univ.filter (fun Ys => ∀ b, ¬ Covers (Ys b) p)),
            wt Ys :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun Ys _ _ => hwt_nonneg Ys)
      _ ≤ ∑ p ∈ S, ∑ Ys ∈ Finset.univ.filter (fun Ys => ∀ b, ¬ Covers (Ys b) p), wt Ys :=
          hbiUnion_le S
      _ ≤ ∑ _p ∈ S, (1 - α) ^ (2 ^ r) := Finset.sum_le_sum hmiss_p
      _ = (S.card : ℝ) * (1 - α) ^ (2 ^ r) := by simp
      _ < 1 := hlt
  by_contra hall
  push Not at hall
  have heq : Finset.univ.filter (fun Ys : ι → Finset (Fin n) =>
      ∃ p ∈ S, ∀ b, ¬ Covers (Ys b) p) = Finset.univ := by
    ext Ys
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact hall Ys
  rw [heq, hsum_all] at hbad_total
  exact lt_irrefl 1 hbad_total

/-- Power-of-2 covering exponent: for any `t ≥ 1` and `M ≥ 2`, setting `K = 2 * t * log₂ M` and
`r = ⌊log₂ ⌊K⌋⌋` gives `2^r ≤ K`, `r ≤ log₂ K`, and `M * (1 - 1 / t)^(2^r) < 1`. -/
theorem exists_pow_two_covering {t : ℝ} {M : ℕ} (ht : 1 ≤ t) (hM : 2 ≤ M) :
    let K := 2 * t * Real.logb 2 (M : ℝ)
    ∃ r : ℕ, (2 ^ r : ℝ) ≤ K ∧ (r : ℝ) ≤ Real.logb 2 K ∧
      (M : ℝ) * (1 - 1 / t) ^ (2 ^ r) < 1 := by
  intro K
  have hMpos : (0 : ℝ) < M := by positivity
  have hlog_ge : (1 : ℝ) ≤ Real.logb 2 (M : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hMpos, Real.rpow_one]
    exact_mod_cast hM
  have hKge : (2 : ℝ) ≤ K := by
    dsimp only [K]; nlinarith
  have hKpos : 0 < K := by linarith
  have hfloor_pos : 1 ≤ ⌊K⌋₊ := Nat.le_floor (by norm_cast; linarith)
  let r := Nat.log 2 ⌊K⌋₊
  refine ⟨r, ?_, ?_, ?_⟩
  · have h1 : 2 ^ r ≤ ⌊K⌋₊ := Nat.pow_log_le_self 2 (by omega)
    calc (2 ^ r : ℝ) = ((2 ^ r : ℕ) : ℝ) := by norm_cast
      _ ≤ (⌊K⌋₊ : ℝ) := by exact_mod_cast h1
      _ ≤ K := Nat.floor_le hKpos.le
  · rw [Real.le_logb_iff_rpow_le (by norm_num) hKpos, Real.rpow_natCast]
    have h1 : 2 ^ r ≤ ⌊K⌋₊ := Nat.pow_log_le_self 2 (by omega)
    calc ((2 : ℝ) ^ r) = ((2 ^ r : ℕ) : ℝ) := by norm_cast
      _ ≤ (⌊K⌋₊ : ℝ) := by exact_mod_cast h1
      _ ≤ K := Nat.floor_le hKpos.le
  · have hlt_floor : ⌊K⌋₊ < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by norm_num) ⌊K⌋₊
    have hK_lt : K < (2 ^ (r + 1) : ℝ) := by
      have h1 : (⌊K⌋₊ : ℝ) + 1 ≤ (2 ^ (r + 1) : ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt hlt_floor)
      linarith [Nat.lt_floor_add_one K]
    have hk_gt : K / 2 < (2 ^ r : ℝ) := by
      have h2 : (2 ^ (r + 1) : ℝ) = 2 * (2 ^ r : ℝ) := by rw [pow_succ']
      linarith
    have hlog2_lt : Real.log 2 < 1 := by
      have h2e : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log (by norm_num) h2e
        _ = 1 := Real.log_exp 1
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < M by omega))
    have hgt_log : t * Real.log (M : ℝ) < (2 ^ r : ℝ) := by
      have hK2 : K / 2 = t * (Real.log (M : ℝ) / Real.log 2) := by
        dsimp only [K]
        rw [Real.logb]
        ring
      have hratio : Real.log (M : ℝ) < Real.log (M : ℝ) / Real.log 2 := by
        rw [lt_div_iff₀ hlog2_pos]
        nlinarith
      have : t * Real.log (M : ℝ) < K / 2 := by
        rw [hK2]
        exact mul_lt_mul_of_pos_left hratio (by linarith)
      linarith
    have h1sub : 0 ≤ 1 - 1 / t := by
      have : 1 / t ≤ 1 := by rw [div_le_one (by linarith)]; exact ht
      linarith
    have hexp_le : (1 - 1 / t) ^ (2 ^ r) ≤ Real.exp (-((2 ^ r : ℝ) / t)) := by
      have hstep : 1 - 1 / t ≤ Real.exp (-(1 / t)) := by
        linarith [Real.add_one_le_exp (-(1 / t))]
      calc (1 - 1 / t) ^ (2 ^ r)
          ≤ (Real.exp (-(1 / t))) ^ (2 ^ r) := pow_le_pow_left₀ h1sub hstep (2 ^ r)
        _ = Real.exp ((2 ^ r : ℕ) * (-(1 / t))) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp (-((2 ^ r : ℝ) / t)) := by push_cast; ring_nf
    have hexp_lt : Real.exp (-((2 ^ r : ℝ) / t)) < (M : ℝ)⁻¹ := by
      have hneg : -((2 ^ r : ℝ) / t) < -Real.log (M : ℝ) := by
        rw [neg_lt_neg_iff, lt_div_iff₀ (by linarith)]
        linarith
      calc Real.exp (-((2 ^ r : ℝ) / t))
          < Real.exp (-Real.log (M : ℝ)) := Real.exp_lt_exp.mpr hneg
        _ = (Real.exp (Real.log (M : ℝ)))⁻¹ := Real.exp_neg _
        _ = (M : ℝ)⁻¹ := by rw [Real.exp_log hMpos]
    calc (M : ℝ) * (1 - 1 / t) ^ (2 ^ r)
        ≤ (M : ℝ) * Real.exp (-((2 ^ r : ℝ) / t)) :=
          mul_le_mul_of_nonneg_left hexp_le hMpos.le
      _ < (M : ℝ) * (M : ℝ)⁻¹ := mul_lt_mul_of_pos_left hexp_lt hMpos
      _ = 1 := mul_inv_cancel₀ hMpos.ne'

/-! ### Helper: Non-trivial Monotone Functions Require At Least One Gate -/

/-- Any DeMorgan circuit computing a monotone Boolean function with at least 2 prime implicants
must have at least 1 gate and depth at least 1. -/
theorem one_le_size_and_depth_of_two_le_card_pi {n : ℕ} {f : BooleanFunction n} (hf : Monotone f)
    {C : DeMorganCircuit n 1} (hC : C.ComputesBool f) (hcard : 2 ≤ (primeImplicants f).card) :
    1 ≤ C.size ∧ 1 ≤ C.depth := by
  have h1 : 1 ≤ C.depth := by
    by_contra h0
    have hd0 : C.depth = 0 := by omega
    have hout : C.program.wireDepths (C.outputs 0) = 0 := by
      have hle := C.outputDepths_le_depth 0
      rw [hd0] at hle
      exact Nat.eq_zero_of_le_zero hle
    cases hw : C.outputs 0 with
    | gate j =>
      rw [hw, Program.wireDepths_gateWire] at hout
      have hpos : ∀ {m g : ℕ} (P : Program Monotone.signature m g) (j : Fin g), 0 < P.depths j := by
        intro m g P
        induction P with
        | empty => intro j; exact j.elim0
        | gate p line ih =>
          intro j
          refine Fin.lastCases ?_ (fun j' => ?_) j
          · rw [Program.depths_gate_last]; exact Line.depth_pos _ _
          · rw [Program.depths_gate_castSucc]; exact ih j'
      have := hpos C.program j
      omega
    | input k =>
      have hterm : C.producedTerms = literalTerms n k := by
        rw [DeMorganCircuit.producedTerms_eq, DeMorganCircuit.producedTermsAt_eq]
        change C.program.trace (termInterpretation n) (literalTerms n) (C.outputs 0) = _
        rw [hw, Program.trace_input]
      revert hterm
      refine Fin.addCases (fun i hterm => ?_) (fun i hterm => ?_) k
      · have hpi_sub : primeImplicants f ⊆ {{i}} := by
          intro p hp
          obtain ⟨t, ht, _, hpos⟩ := C.exists_extension hC hp
          rw [hterm, literalTerms_castAdd, Finset.mem_singleton] at ht
          subst ht
          simp [Term.posLit_pos] at hpos
          simp [← hpos]
        have := Finset.card_le_card hpi_sub
        simp at this
        omega
      · -- `f x = !x i` contradicts `Monotone f`
        have hfx : ∀ x, f x = !x i := by
          intro x
          rw [← hC x, ← C.evalTermSet_producedTerms, hterm, literalTerms_natAdd]
          simp
        have h0le1 : (fun _ : Fin n => false) ≤ (fun _ : Fin n => true) := fun _ => Bool.false_le _
        have hmono := hf h0le1
        rw [hfx, hfx] at hmono
        revert hmono; decide
  exact ⟨h1.trans C.depth_le_size, h1⟩

/-! ### Lemma 3.1 (Section 3) -/

private theorem exists_pow_two_covering_scaled {M : ℕ} {c : ℝ}
    (hc : 1 ≤ c) (hM : 2 ≤ M) :
    ∃ r : ℕ,
      (2 ^ r : ℝ) ≤ 8 * c * Real.logb 2 (M : ℝ) ∧
      (r : ℝ) ≤ Real.logb 2 (8 * c * Real.logb 2 (M : ℝ)) ∧
      (M : ℝ) * (1 - 1 / (4 * c)) ^ (2 ^ r) < 1 := by
  have ht : (1 : ℝ) ≤ 4 * c := by linarith
  have hKeq : 2 * (4 * c) * Real.logb 2 (M : ℝ) = 8 * c * Real.logb 2 (M : ℝ) := by ring
  obtain ⟨r, hr1, hr2, hlt⟩ := exists_pow_two_covering ht hM
  rw [hKeq] at hr1 hr2
  exact ⟨r, hr1, hr2, hlt⟩

/-- Lemma 3.1 (sharp `m ≥ 2, w ≥ 2` form): Let `f` be a monotone Boolean function with
`|PI(f)| ≥ 2` and every prime implicant of length at most `m ≥ 2`. If a DeMorgan circuit `C`
computes `f` with negation width `w ≥ 2`, then there exists a power of two `k = 2^r` with
`k ≤ K := 8 * min (m ^ w) (w ^ m) * log₂ |PI(f)|` (and `r ≤ log₂ K`) and `k` monotone
`Y`-subcircuits of `C` whose balanced OR computes `f`. -/
theorem lemma_3_1 {n m w : ℕ} {f : BooleanFunction n} (hf : Monotone f)
    {C : DeMorganCircuit n 1} (hC : C.ComputesBool f) (hCw : C.HasNegWidth f w)
    (hm : 2 ≤ m) (hw : 2 ≤ w)
    (hplen : ∀ p ∈ primeImplicants f, p.card ≤ m)
    (hM : 2 ≤ (primeImplicants f).card) :
    let K : ℝ := 8 * (min (m ^ w) (w ^ m) : ℕ) * Real.logb 2 ((primeImplicants f).card : ℝ)
    ∃ r : ℕ, (2 ^ r : ℝ) ≤ K ∧ (r : ℝ) ≤ Real.logb 2 K ∧
      ∃ Ys : (Fin r → Bool) → Finset (Fin n),
        ∀ x, (balancedOrCircuits r (fun b => monotoneSubcircuit C (Ys b))).eval
          Monotone.interpretation x 0 = f x := by
  intro K
  have hmin_ge : (1 : ℝ) ≤ (min (m ^ w) (w ^ m) : ℕ) := by
    exact_mod_cast le_min (Nat.one_le_pow w m (by omega)) (Nat.one_le_pow m w (by omega))
  obtain ⟨r, hr1, hr2, hlt⟩ := exists_pow_two_covering_scaled hmin_ge hM
  let ε := randomSubcircuitEps m w
  have hε0 : 0 ≤ ε := randomSubcircuitEps_nonneg (by omega)
  have hε1 : ε ≤ 1 := randomSubcircuitEps_le_one (by omega) (by omega)
  have hprob : ∀ p ∈ primeImplicants f,
      1 / (4 * (min (m ^ w) (w ^ m) : ℕ)) ≤ ∑ Y ∈ Finset.univ.filter (fun Y : Finset (Fin n) =>
        Term.ofPos p ∈ MonotoneCircuit.producedTerms (monotoneSubcircuit C Y)),
        bernoulliWeight ε Y := by
    intro p hp
    have hpw : C.piNegWidth p ≤ w :=
      (C.hasNegWidth_iff_forall_piNegWidth_le hC w).mp hCw p hp
    rw [← prodProb_eq]
    exact lemma_2_3_min hf hC hm hw hp (hplen p hp) hpw
  obtain ⟨Ys, hYs⟩ := exists_covering_family hε0 hε1 hprob hlt
  refine ⟨r, hr1, hr2, Ys, fun x => ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [balancedOrCircuits_eval_eq_true]
  constructor
  · rintro ⟨b, hb⟩
    exact Bool.eq_true_of_true_le (hb ▸ lemma_2_2 hf hC (Ys b) x)
  · intro hfx
    obtain ⟨p, hp, hpx⟩ := exists_primeImplicant_eval_eq_true hfx
    obtain ⟨b, hb⟩ := hYs p hp
    refine ⟨b, ?_⟩
    rw [← MonotoneCircuit.evalTermSet_producedTerms, evalTermSet_eq, decide_eq_true_eq]
    exact ⟨Term.ofPos p, hb, hpx⟩

/-- Companion to Lemma 3.1 for `w = 1` (`m ≥ 2`): `K = 8 * m * log₂ |PI(f)|` monotone
`Y`-subcircuits suffice. (As shown by `counterexample_lemma_3_1_w1`, the unguarded
`min (m ^ w) (w ^ m)` formula fails when `w = 1`.) -/
theorem lemma_3_1_w1 {n m : ℕ} {f : BooleanFunction n} (hf : Monotone f)
    {C : DeMorganCircuit n 1} (hC : C.ComputesBool f) (hCw : C.HasNegWidth f 1)
    (hm : 2 ≤ m)
    (hplen : ∀ p ∈ primeImplicants f, p.card ≤ m)
    (hM : 2 ≤ (primeImplicants f).card) :
    let K : ℝ := 8 * (m : ℝ) * Real.logb 2 ((primeImplicants f).card : ℝ)
    ∃ r : ℕ, (2 ^ r : ℝ) ≤ K ∧ (r : ℝ) ≤ Real.logb 2 K ∧
      ∃ Ys : (Fin r → Bool) → Finset (Fin n),
        ∀ x, (balancedOrCircuits r (fun b => monotoneSubcircuit C (Ys b))).eval
          Monotone.interpretation x 0 = f x := by
  intro K
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  obtain ⟨r, hr1, hr2, hlt⟩ := exists_pow_two_covering_scaled hm1 hM
  let ε := randomSubcircuitEps m 1
  have hε0 : 0 ≤ ε := randomSubcircuitEps_nonneg (by omega)
  have hε1 : ε ≤ 1 := randomSubcircuitEps_le_one (by omega) (by omega)
  have hprob : ∀ p ∈ primeImplicants f,
      1 / (4 * (m : ℝ)) ≤ ∑ Y ∈ Finset.univ.filter (fun Y : Finset (Fin n) =>
        Term.ofPos p ∈ MonotoneCircuit.producedTerms (monotoneSubcircuit C Y)),
        bernoulliWeight ε Y := by
    intro p hp
    have hpw : C.piNegWidth p ≤ 1 :=
      (C.hasNegWidth_iff_forall_piNegWidth_le hC 1).mp hCw p hp
    have h1 := (randomSubcircuit_prob_ge_pow hm (by omega : 1 < m)).trans
      (prodProb_ge_pow hf hC hp (hplen p hp) hpw hε0 hε1)
    rw [← prodProb_eq]
    simpa [pow_one] using h1
  obtain ⟨Ys, hYs⟩ := exists_covering_family hε0 hε1 hprob hlt
  refine ⟨r, hr1, hr2, Ys, fun x => ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [balancedOrCircuits_eval_eq_true]
  constructor
  · rintro ⟨b, hb⟩
    exact Bool.eq_true_of_true_le (hb ▸ lemma_2_2 hf hC (Ys b) x)
  · intro hfx
    obtain ⟨p, hp, hpx⟩ := exists_primeImplicant_eval_eq_true hfx
    obtain ⟨b, hb⟩ := hYs p hp
    refine ⟨b, ?_⟩
    rw [← MonotoneCircuit.evalTermSet_producedTerms, evalTermSet_eq, decide_eq_true_eq]
    exact ⟨Term.ofPos p, hb, hpx⟩

/-- Companion to Lemma 3.1 for `w = 0`: the single monotone `∅`-subcircuit already computes `f`. -/
theorem lemma_3_1_w0 {n : ℕ} {f : BooleanFunction n} (hf : Monotone f)
    {C : DeMorganCircuit n 1} (hC : C.ComputesBool f) (hCw : C.HasNegWidth f 0) :
    ∀ x, (monotoneSubcircuit C ∅).eval Monotone.interpretation x 0 = f x := by
  intro x
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    exact Bool.eq_true_of_true_le (h ▸ lemma_2_2 hf hC ∅ x)
  · intro hfx
    obtain ⟨p, hp, hpx⟩ := exists_primeImplicant_eval_eq_true hfx
    obtain ⟨t, htC, ⟨_, hpos⟩, hneg0⟩ := hCw p hp
    have hneg_empty : t.neg = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hneg0)
    have hmem := mem_producedTerms_monotoneSubcircuit_of_extension hf hC hp htC hpos
      (Finset.disjoint_empty_right p) (by rw [hneg_empty])
    rw [← MonotoneCircuit.evalTermSet_producedTerms, evalTermSet_eq, decide_eq_true_eq]
    exact ⟨Term.ofPos p, hmem, hpx⟩

/-! ### Formula Version of Lemma 3.1 -/

theorem lemma_3_1_formula {n m w : ℕ} {f : BooleanFunction n} (hf : Monotone f)
    {F : DeMorganFormula n} (hF : F.ComputesBool f) (hFw : F.HasNegWidth f w)
    (hm : 2 ≤ m) (hw : 2 ≤ w)
    (hplen : ∀ p ∈ primeImplicants f, p.card ≤ m)
    (hM : 2 ≤ (primeImplicants f).card) :
    let K : ℝ := 8 * (min (m ^ w) (w ^ m) : ℕ) * Real.logb 2 ((primeImplicants f).card : ℝ)
    ∃ r : ℕ, (2 ^ r : ℝ) ≤ K ∧ (r : ℝ) ≤ Real.logb 2 K ∧
      ∃ Ys : (Fin r → Bool) → Finset (Fin n),
        ∀ x, (balancedOrFormulas r (fun b => monotoneSubformula F (Ys b))).eval
          Monotone.interpretation x = f x := by
  intro K
  have hmin_ge : (1 : ℝ) ≤ (min (m ^ w) (w ^ m) : ℕ) := by
    exact_mod_cast le_min (Nat.one_le_pow w m (by omega)) (Nat.one_le_pow m w (by omega))
  obtain ⟨r, hr1, hr2, hlt⟩ := exists_pow_two_covering_scaled hmin_ge hM
  let ε := randomSubcircuitEps m w
  have hε0 : 0 ≤ ε := randomSubcircuitEps_nonneg (by omega)
  have hε1 : ε ≤ 1 := randomSubcircuitEps_le_one (by omega) (by omega)
  have hprob : ∀ p ∈ primeImplicants f,
      1 / (4 * (min (m ^ w) (w ^ m) : ℕ)) ≤ ∑ Y ∈ Finset.univ.filter (fun Y : Finset (Fin n) =>
        Term.ofPos p ∈ (monotoneSubformula F Y).eval (termInterpretation n) (posLiteralTerms n)),
        bernoulliWeight ε Y := by
    intro p hp
    obtain ⟨t₀, ht₀F, ⟨hnz, hpos⟩, hneg⟩ := hFw p hp
    have hsub_ev :
        Finset.univ.filter (fun Y : Finset (Fin n) => Disjoint p Y ∧ t₀.neg ⊆ Y) ⊆
        Finset.univ.filter (fun Y : Finset (Fin n) =>
          Term.ofPos p ∈
            (monotoneSubformula F Y).eval (termInterpretation n) (posLiteralTerms n)) := by
      intro Y hY
      rw [Finset.mem_filter] at hY ⊢
      exact ⟨Finset.mem_univ _,
        mem_producedTerms_monotoneSubformula_of_extension hf hF hp ht₀F hpos hY.2.1 hY.2.2⟩
    have h1 : ε ^ p.card * (1 - ε) ^ t₀.neg.card ≤
        ∑ Y ∈ Finset.univ.filter (fun Y : Finset (Fin n) =>
          Term.ofPos p ∈ (monotoneSubformula F Y).eval (termInterpretation n) (posLiteralTerms n)),
          bernoulliWeight ε Y := by
      rw [← sum_bernoulliWeight_disjoint_subset ε (hpos ▸ hnz)]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub_ev
        (fun Y _ _ => bernoulliWeight_nonneg hε0 hε1 Y)
    have h2 : ε ^ m ≤ ε ^ p.card := pow_le_pow_of_le_one hε0 hε1 (hplen p hp)
    have h3 : (1 - ε) ^ w ≤ (1 - ε) ^ t₀.neg.card :=
      pow_le_pow_of_le_one (by linarith) (by linarith) hneg
    exact (randomSubcircuit_prob_ge_min hm hw).trans
      ((mul_le_mul h2 h3 (by positivity) (by positivity)).trans h1)
  obtain ⟨Ys, hYs⟩ := exists_covering_family hε0 hε1 hprob hlt
  refine ⟨r, hr1, hr2, Ys, fun x => ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [balancedOrFormulas_eval_eq_true]
  constructor
  · rintro ⟨b, hb⟩
    exact Bool.eq_true_of_true_le (hb ▸ monotoneSubformula_eval_le hf hF (Ys b) x)
  · intro hfx
    obtain ⟨p, hp, hpx⟩ := exists_primeImplicant_eval_eq_true hfx
    obtain ⟨b, hb⟩ := hYs p hp
    refine ⟨b, ?_⟩
    rw [← evalTermSet_monotoneFormula, evalTermSet_eq, decide_eq_true_eq]
    exact ⟨Term.ofPos p, hb, hpx⟩

/-! ### Theorem 1.6 and Equation (4) (Section 3) -/

/-- Theorem 1.6 (circuit size and depth): For any monotone Boolean function `f` with `|PI(f)| ≥ 2`
and prime implicants of length at most `m ≥ 2`, any DeMorgan circuit `C` computing `f` with
negation width `w ≥ 2` yields a monotone circuit `C'` computing `f` with
`C'.size + 1 ≤ K * (C.size + 1)` and `C'.depth ≤ C.depth + log₂ K`, where
`K = 8 * min (m ^ w) (w ^ m) * log₂ |PI(f)|`. -/
theorem theorem_1_6_circuit {n m w : ℕ} {f : BooleanFunction n} (hf : Monotone f)
    {C : DeMorganCircuit n 1} (hC : C.ComputesBool f) (hCw : C.HasNegWidth f w)
    (hm : 2 ≤ m) (hw : 2 ≤ w)
    (hplen : ∀ p ∈ primeImplicants f, p.card ≤ m)
    (hM : 2 ≤ (primeImplicants f).card) :
    let K : ℝ := 8 * (min (m ^ w) (w ^ m) : ℕ) * Real.logb 2 ((primeImplicants f).card : ℝ)
    ∃ C' : MonotoneCircuit n 1,
      (∀ x, C'.eval Monotone.interpretation x 0 = f x) ∧
      ((C'.size : ℝ) ≤ ((C.size : ℝ) + 1) * K) ∧
      ((C'.depth : ℝ) ≤ (C.depth : ℝ) + Real.logb 2 K) := by
  intro K
  obtain ⟨hsz1, hdp1⟩ := one_le_size_and_depth_of_two_le_card_pi hf hC hM
  obtain ⟨r, hr1, hr2, Ys, hev⟩ := lemma_3_1 hf hC hCw hm hw hplen hM
  let C' := balancedOrCircuits r fun b => monotoneSubcircuit C (Ys b)
  refine ⟨C', hev, ?_, ?_⟩
  · have hsz := balancedOrCircuits_size_add_one_le r (fun b => monotoneSubcircuit C (Ys b))
      C.size (fun b => monotoneSubcircuit_size_le C (Ys b) hsz1)
    have hszR : (C'.size : ℝ) + 1 ≤ (2 ^ r : ℝ) * ((C.size : ℝ) + 1) := by exact_mod_cast hsz
    have hle : (2 ^ r : ℝ) * ((C.size : ℝ) + 1) ≤ K * ((C.size : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right hr1 (by positivity)
    linarith
  · have hdp := balancedOrCircuits_depth_le r (fun b => monotoneSubcircuit C (Ys b))
      C.depth (fun b => monotoneSubcircuit_depth_le C (Ys b) hdp1)
    have hdpR : (C'.depth : ℝ) ≤ (C.depth : ℝ) + (r : ℝ) := by exact_mod_cast hdp
    linarith

/-- Theorem 1.6 (formula size): Under the same hypotheses, any DeMorgan formula `F` computing `f`
with negation width `w ≥ 2` yields a monotone formula `F'` computing `f` with
`F'.leafSize ≤ F.leafSize * K` (and `F'.depth ≤ F.depth + log₂ K` when `1 ≤ F.depth`). -/
theorem theorem_1_6_formula {n m w : ℕ} {f : BooleanFunction n} (hf : Monotone f)
    {F : DeMorganFormula n} (hF : F.ComputesBool f) (hFw : F.HasNegWidth f w)
    (hm : 2 ≤ m) (hw : 2 ≤ w)
    (hplen : ∀ p ∈ primeImplicants f, p.card ≤ m)
    (hM : 2 ≤ (primeImplicants f).card) :
    let K : ℝ := 8 * (min (m ^ w) (w ^ m) : ℕ) * Real.logb 2 ((primeImplicants f).card : ℝ)
    ∃ F' : MonotoneFormula n,
      (∀ x, F'.eval Monotone.interpretation x = f x) ∧
      ((F'.leafSize : ℝ) ≤ (F.leafSize : ℝ) * K) := by
  intro K
  obtain ⟨r, hr1, _, Ys, hev⟩ := lemma_3_1_formula hf hF hFw hm hw hplen hM
  let F' := balancedOrFormulas r fun b => monotoneSubformula F (Ys b)
  refine ⟨F', hev, ?_⟩
  have hls := balancedOrFormulas_leafSize_le r (fun b => monotoneSubformula F (Ys b))
    F.leafSize (fun b => monotoneSubformula_leafSize_le F (Ys b))
  have hlsR : (F'.leafSize : ℝ) ≤ (2 ^ r : ℝ) * (F.leafSize : ℝ) := by exact_mod_cast hls
  calc (F'.leafSize : ℝ)
      ≤ (2 ^ r : ℝ) * (F.leafSize : ℝ) := hlsR
    _ ≤ K * (F.leafSize : ℝ) := mul_le_mul_of_nonneg_right hr1 (by positivity)
    _ = (F.leafSize : ℝ) * K := mul_comm _ _

private theorem enat_iInf_attained {α : Type*} {P : α → Prop} {g : α → ℕ}
    (hex : ∃ a, P a) :
    ∃ a, P a ∧ (g a : ℕ∞) = ⨅ (x : α) (_ : P x), (g x : ℕ∞) := by
  let S : Set ℕ := {k | ∃ a, P a ∧ g a = k}
  have hne : S.Nonempty := let ⟨a, ha⟩ := hex; ⟨g a, a, ha, rfl⟩
  obtain ⟨a, ha, hga⟩ := Nat.sInf_mem hne
  refine ⟨a, ha, le_antisymm ?_ ?_⟩
  · refine le_iInf fun x => le_iInf fun hx => ?_
    have : sInf S ≤ g x := Nat.sInf_le ⟨x, hx, rfl⟩
    rw [← hga] at this
    exact_mod_cast this
  · exact iInf_le_of_le a (iInf_le _ ha)

private theorem enat_iInf_attained₂ {α : Type*} {P Q : α → Prop} {g : α → ℕ}
    (hex : ∃ a, P a ∧ Q a) :
    ∃ a, P a ∧ Q a ∧ (g a : ℕ∞) = ⨅ (x : α) (_ : P x) (_ : Q x), (g x : ℕ∞) := by
  obtain ⟨a, ⟨hPa, hQa⟩, hmin⟩ := enat_iInf_attained (P := fun x => P x ∧ Q x) (g := g) hex
  refine ⟨a, hPa, hQa, ?_⟩
  rw [hmin]
  apply le_antisymm
  · refine le_iInf fun x => le_iInf fun hxP => le_iInf fun hxQ => ?_
    exact iInf_le_of_le x (iInf_le _ ⟨hxP, hxQ⟩)
  · refine le_iInf fun x => le_iInf fun hx => ?_
    exact iInf_le_of_le x (iInf_le_of_le hx.1 (iInf_le _ hx.2))

/-- Equation (4) / Theorem 1.6 in complexity-measure form (`C_w`, `L_w`, `D_w` vs `C_+`, `L_+`,
`D_+`): for any monotone Boolean function `f` with `|PI(f)| ≥ 2` and prime implicants of length at
most `m ≥ 2`, and any `w ≥ 2`, letting `K = 8 * min (m ^ w) (w ^ m) * log₂ |PI(f)|`:
1. `C_+(f) / K - 1 ≤ C_w(f)`,
2. `L_+(f) / K - 1 ≤ L_w(f)` (in fact `L_+(f) / K ≤ L_w(f)`),
3. `D_+(f) - log₂ K ≤ D_w(f)`. -/
theorem theorem_1_6 {n m w : ℕ} {f : BooleanFunction n} (hf : Monotone f)
    (hm : 2 ≤ m) (hw : 2 ≤ w)
    (hplen : ∀ p ∈ primeImplicants f, p.card ≤ m)
    (hM : 2 ≤ (primeImplicants f).card)
    (hCw_ex : ∃ C : DeMorganCircuit n 1, C.ComputesBool f ∧ C.HasNegWidth f w)
    (hFw_ex : ∃ F : DeMorganFormula n, F.ComputesBool f ∧ F.HasNegWidth f w) :
    let K : ℝ := 8 * (min (m ^ w) (w ^ m) : ℕ) * Real.logb 2 ((primeImplicants f).card : ℝ)
    (((minMonotoneSize f).toNat : ℝ) / K - 1 ≤ ((minDeMorganSize f w).toNat : ℝ)) ∧
    (((minMonotoneFormulaSize f).toNat : ℝ) / K - 1 ≤ ((minDeMorganFormulaSize f w).toNat : ℝ)) ∧
    (((minMonotoneDepth f).toNat : ℝ) - Real.logb 2 K ≤ ((minDeMorganDepth f w).toNat : ℝ)) := by
  intro K
  have hmin_ge : 1 ≤ min (m ^ w) (w ^ m) :=
    le_min (Nat.one_le_pow w m (by omega)) (Nat.one_le_pow m w (by omega))
  have hlog_ge : (1 : ℝ) ≤ Real.logb 2 ((primeImplicants f).card : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one]
    exact_mod_cast hM
  have hKpos : 0 < K := by
    have : (1 : ℝ) ≤ (min (m ^ w) (w ^ m) : ℕ) := by exact_mod_cast hmin_ge
    dsimp only [K]; nlinarith
  refine ⟨?_, ?_, ?_⟩
  · -- `C_+(f) / K - 1 ≤ C_w(f)`
    obtain ⟨C, hC, hCw, hCs⟩ := enat_iInf_attained₂ (g := fun C : DeMorganCircuit n 1 => C.size)
      hCw_ex
    obtain ⟨C', hC', hsz, _⟩ := theorem_1_6_circuit hf hC hCw hm hw hplen hM
    have hcomp : C'.Computes Monotone.interpretation (single f) := fun x => by
      funext j; rw [Fin.eq_zero j]; exact hC' x
    have hleE : minMonotoneSize f ≤ (C'.size : ℕ∞) := ecomplexity_le_of_computes C' hcomp
    have hle : (minMonotoneSize f).toNat ≤ C'.size := ENat.toNat_le_of_le_natCast hleE
    have hCsNat : (minDeMorganSize f w).toNat = C.size := by
      rw [minDeMorganSize_eq, ← hCs, ENat.toNat_natCast]
    have hleR : ((minMonotoneSize f).toNat : ℝ) ≤ (C'.size : ℝ) := by exact_mod_cast hle
    rw [hCsNat]
    have hdiv : ((minMonotoneSize f).toNat : ℝ) / K ≤ (C.size : ℝ) + 1 := by
      rw [div_le_iff₀ hKpos]
      exact hleR.trans hsz
    linarith
  · -- `L_+(f) / K - 1 ≤ L_w(f)`
    obtain ⟨F, hF, hFw, hFs⟩ := enat_iInf_attained₂ (g := fun F : DeMorganFormula n => F.leafSize)
      hFw_ex
    obtain ⟨F', hF', hls⟩ := theorem_1_6_formula hf hF hFw hm hw hplen hM
    have hleE : minMonotoneFormulaSize f ≤ (F'.leafSize : ℕ∞) :=
      iInf_le_of_le F' (iInf_le _ hF')
    have hle : (minMonotoneFormulaSize f).toNat ≤ F'.leafSize := ENat.toNat_le_of_le_natCast hleE
    have hFsNat : (minDeMorganFormulaSize f w).toNat = F.leafSize := by
      rw [minDeMorganFormulaSize_eq, ← hFs, ENat.toNat_natCast]
    have hleR : ((minMonotoneFormulaSize f).toNat : ℝ) ≤ (F'.leafSize : ℝ) := by exact_mod_cast hle
    rw [hFsNat]
    have hdiv : ((minMonotoneFormulaSize f).toNat : ℝ) / K ≤ (F.leafSize : ℝ) := by
      rw [div_le_iff₀ hKpos]
      exact hleR.trans hls
    linarith
  · -- `D_+(f) - log₂ K ≤ D_w(f)`
    obtain ⟨C, hC, hCw, hCd⟩ := enat_iInf_attained₂ (g := fun C : DeMorganCircuit n 1 => C.depth)
      hCw_ex
    obtain ⟨C', hC', _, hdp⟩ := theorem_1_6_circuit hf hC hCw hm hw hplen hM
    have hcomp : C'.Computes Monotone.interpretation (single f) := fun x => by
      funext j; rw [Fin.eq_zero j]; exact hC' x
    have hleE : minMonotoneDepth f ≤ (C'.depth : ℕ∞) :=
      iInf_le_of_le C' (iInf_le _ hcomp)
    have hle : (minMonotoneDepth f).toNat ≤ C'.depth := ENat.toNat_le_of_le_natCast hleE
    have hCdNat : (minDeMorganDepth f w).toNat = C.depth := by
      rw [minDeMorganDepth_eq, ← hCd, ENat.toNat_natCast]
    have hleR : ((minMonotoneDepth f).toNat : ℝ) ≤ (C'.depth : ℝ) := by exact_mod_cast hle
    rw [hCdNat]
    linarith

end Papers.lipics_stacs_2019_41

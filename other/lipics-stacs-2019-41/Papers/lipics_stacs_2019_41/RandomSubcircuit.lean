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

public import Papers.lipics_stacs_2019_41.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random Monotone Subcircuits (Section 2)

This module formalizes Section 2 of Jukna and Lingas (STACS 2019):

- The monotone `Y`-subcircuit `monotoneSubcircuit C Y` of a DeMorgan circuit `C` for a subset
  `Y ⊆ Fin n`, obtained by setting `xᵢ ↦ 0, ¬xᵢ ↦ 1` for `i ∈ Y`, setting `¬xⱼ ↦ 0` for `j ∉ Y`,
  and eliminating constant gates via `0 ∧ u = 0`, `1 ∨ u = 1`, `0 ∨ u = u`, `1 ∧ u = u`.
- Size and depth preservation: constant elimination produces a simplified monotone circuit with
  at most `C.size` binary gates and depth at most `C.depth`.
- Example 2.1 verified on the concrete formula `(x₁ ∨ x₂ ∨ ¬x₃)(¬x₁ ∨ ¬x₂ ∨ x₅)(x₃ ∨ x₄ ∨ ¬x₅)`.
- Lemma 2.2: Every monotone `Y`-subcircuit computes a monotone function `h ≤ f`.
- Lemma 2.3: For a random `(m, w)`-subcircuit with `m ≥ 3` and `w ≥ 1`, any prime implicant `p`
  of length at most `m` and negation width at most `w` in `C` is produced with probability at
  least `1 / K`, where `K = 4 * m ^ w` for `w = 1, 2` and `K = 4 * min (m ^ w) (w ^ m)` for
  `w ≥ 3` (and in fact `K = 4 * min (m ^ w) (w ^ m)` holds for all `m ≥ 2, w ≥ 2`).
-/

public section

namespace Papers.lipics_stacs_2019_41

open Cslib Cslib.Circuits

/-! ### Constant-Eliminating Monotone `Y`-Subcircuits -/

/-- A simplified wire during constant elimination: either a Boolean constant or a wire in a
constant-free monotone program. -/
inductive SimpWire (n g : ℕ) where
  | const (b : Bool)
  | wire (w : Wire n g)

namespace SimpWire

variable {n g : ℕ}

/-- Lift a simplified wire when a new gate is appended to the program. -/
def castSucc : SimpWire n g → SimpWire n (g + 1)
  | .const b => .const b
  | .wire w => .wire w.castSucc

/-- Evaluate a simplified wire on a Boolean input `x` with respect to a monotone program `P`. -/
def eval (P : Program Monotone.signature n g) (x : BitString n) : SimpWire n g → Bool
  | .const b => b
  | .wire w => P.trace Monotone.interpretation x w

/-- Syntactic term set of a simplified wire with respect to a monotone program `P`. -/
def terms (P : Program Monotone.signature n g) : SimpWire n g → Finset (Term n)
  | .const false => ∅
  | .const true => {Term.one}
  | .wire w => P.trace (termInterpretation n) (posLiteralTerms n) w

/-- Depth of a simplified wire (`0` for constants and inputs). -/
def depth (P : Program Monotone.signature n g) : SimpWire n g → ℕ
  | .const _ => 0
  | .wire w => P.wireDepths w

@[simp] theorem eval_castSucc (P : Program Monotone.signature n g)
    (line : Line Monotone.signature n g) (x : BitString n) (sw : SimpWire n g) :
    sw.castSucc.eval (P.gate line) x = sw.eval P x := by
  cases sw with
  | const b => rfl
  | wire w => simp [castSucc, eval, Program.trace_gate_castSucc]

@[simp] theorem terms_castSucc (P : Program Monotone.signature n g)
    (line : Line Monotone.signature n g) (sw : SimpWire n g) :
    sw.castSucc.terms (P.gate line) = sw.terms P := by
  cases sw with
  | const b => cases b <;> rfl
  | wire w => simp [castSucc, terms, Program.trace_gate_castSucc]

@[simp] theorem depth_castSucc (P : Program Monotone.signature n g)
    (line : Line Monotone.signature n g) (sw : SimpWire n g) :
    sw.castSucc.depth (P.gate line) = sw.depth P := by
  cases sw with
  | const b => rfl
  | wire w => simp [castSucc, depth, Program.wireDepths_gate_castSucc]

theorem evalTermSet_terms (P : Program Monotone.signature n g) (sw : SimpWire n g)
    (x : BitString n) : evalTermSet (sw.terms P) x = sw.eval P x := by
  cases sw with
  | const b => cases b <;> simp [terms, eval]
  | wire w =>
    have h := congrFun (P.map_trace (evalTermSetHom x) (posLiteralTerms n)) w
    have hin : (evalTermSetHom x).map ∘ posLiteralTerms n = x := by
      funext i
      simp [evalTermSetHom_map, posLiteralTerms_apply]
    simpa [terms, eval, evalTermSetHom_map, hin] using h

end SimpWire

/-- State of the forward constant-elimination pass over a DeMorgan program of `k` gates. -/
structure SimpState (n k : ℕ) where
  /-- Number of surviving gates in the monotone program. -/
  gateCount : ℕ
  /-- The monotone program built so far. -/
  program : Program Monotone.signature n gateCount
  /-- Mapping from each wire of the original `k`-gate DeMorgan program to a simplified wire. -/
  wireMap : Wire (n + n) k → SimpWire n gateCount

/-- Extend `wireMap` to a new gate wire `Fin.last k` without adding any gate to `P'`. -/
def SimpState.pushNoGate {n k : ℕ} (st : SimpState n k) (out : SimpWire n st.gateCount) :
    SimpState n (k + 1) where
  gateCount := st.gateCount
  program := st.program
  wireMap
    | .input i => st.wireMap (.input i)
    | .gate j => Fin.lastCases out (fun j' => st.wireMap (.gate j')) j

/-- Append a new gate `line'` to `P'` and map `Fin.last k` to that new gate wire. -/
def SimpState.pushGate {n k : ℕ} (st : SimpState n k)
    (line' : Line Monotone.signature n st.gateCount) : SimpState n (k + 1) where
  gateCount := st.gateCount + 1
  program := st.program.gate line'
  wireMap
    | .input i => (st.wireMap (.input i)).castSucc
    | .gate j =>
      Fin.lastCases (.wire (.gate (Fin.last st.gateCount)))
        (fun j' => (st.wireMap (.gate j')).castSucc) j

/-- Initial simplified state for a subset `Y : Finset (Fin n)`:
`xᵢ ↦ 0` if `i ∈ Y`, `xᵢ ↦ xᵢ` if `i ∉ Y`, `¬xᵢ ↦ 1` if `i ∈ Y`, `¬xᵢ ↦ 0` if `i ∉ Y`. -/
def initSimpState {n : ℕ} (Y : Finset (Fin n)) : SimpState n 0 where
  gateCount := 0
  program := .empty
  wireMap
    | .input k =>
      Fin.addCases
        (fun i => if i ∈ Y then .const false else .wire (.input i))
        (fun i => if i ∈ Y then .const true else .const false) k
    | .gate j => j.elim0

/-- One step of constant elimination (Steps 1–3 of Section 2) for a single gate. -/
def stepSimpState {n k : ℕ} (st : SimpState n k)
    (line : Line Monotone.signature (n + n) k) : SimpState n (k + 1) :=
  match line.op, line.wires with
  | .const b, _ => st.pushNoGate (.const b)
  | .and, ws =>
    match st.wireMap (ws 0), st.wireMap (ws 1) with
    | .const false, _ => st.pushNoGate (.const false)
    | _, .const false => st.pushNoGate (.const false)
    | .const true, b => st.pushNoGate b
    | a, .const true => st.pushNoGate a
    | .wire w₁, .wire w₂ => st.pushGate ⟨.and, ![w₁, w₂]⟩
  | .or, ws =>
    match st.wireMap (ws 0), st.wireMap (ws 1) with
    | .const true, _ => st.pushNoGate (.const true)
    | _, .const true => st.pushNoGate (.const true)
    | .const false, b => st.pushNoGate b
    | a, .const false => st.pushNoGate a
    | .wire w₁, .wire w₂ => st.pushGate ⟨.or, ![w₁, w₂]⟩

/-- Run constant elimination across an entire DeMorgan program. -/
def simplifyProgram {n : ℕ} (Y : Finset (Fin n)) :
    ∀ {g : ℕ}, Program Monotone.signature (n + n) g → SimpState n g
  | _, .empty => initSimpState Y
  | _, .gate p line => stepSimpState (simplifyProgram Y p) line

/-- Terms of `S` that survive setting variables in `Y` to `0` and remaining negated literals to `0`:
`Disjoint t.pos Y ∧ t.neg ⊆ Y`, stripped to positive terms `Term.ofPos t.pos`. -/
@[expose] def restrictTerms {n : ℕ} (Y : Finset (Fin n)) (S : Finset (Term n)) :
    Finset (Term n) :=
  (S.filter fun t => Disjoint t.pos Y ∧ t.neg ⊆ Y).image fun t => Term.ofPos t.pos

theorem mem_restrictTerms {n : ℕ} {Y : Finset (Fin n)} {S : Finset (Term n)} {q : Term n} :
    q ∈ restrictTerms Y S ↔
      ∃ t ∈ S, Disjoint t.pos Y ∧ t.neg ⊆ Y ∧ Term.ofPos t.pos = q := by
  simp only [restrictTerms, Finset.mem_image, Finset.mem_filter, and_assoc]

theorem restrictTerms_union {n : ℕ} (Y : Finset (Fin n)) (S₁ S₂ : Finset (Term n)) :
    restrictTerms Y (S₁ ∪ S₂) = restrictTerms Y S₁ ∪ restrictTerms Y S₂ := by
  ext q
  simp only [mem_restrictTerms, Finset.mem_union]
  constructor
  · rintro ⟨t, h1 | h2, hd, hs, rfl⟩
    · exact Or.inl ⟨t, h1, hd, hs, rfl⟩
    · exact Or.inr ⟨t, h2, hd, hs, rfl⟩
  · rintro (⟨t, h1, hd, hs, rfl⟩ | ⟨t, h2, hd, hs, rfl⟩)
    · exact ⟨t, Or.inl h1, hd, hs, rfl⟩
    · exact ⟨t, Or.inr h2, hd, hs, rfl⟩

theorem restrictTerms_termMul {n : ℕ} (Y : Finset (Fin n)) (S₁ S₂ : Finset (Term n)) :
    restrictTerms Y (termMul S₁ S₂) = termMul (restrictTerms Y S₁) (restrictTerms Y S₂) := by
  ext q
  simp only [mem_restrictTerms, mem_termMul]
  constructor
  · rintro ⟨t, ⟨t₁, ht₁, t₂, ht₂, rfl⟩, hdisj, hsub, rfl⟩
    simp only [Term.mul_pos, Term.mul_neg, Finset.disjoint_union_left,
      Finset.union_subset_iff] at hdisj hsub
    refine ⟨Term.ofPos t₁.pos, ⟨t₁, ht₁, hdisj.1, hsub.1, rfl⟩,
            Term.ofPos t₂.pos, ⟨t₂, ht₂, hdisj.2, hsub.2, rfl⟩, ?_⟩
    exact Term.ext (by simp [Term.ofPos_pos, Term.mul_pos])
      (by simp [Term.ofPos_neg, Term.mul_neg])
  · rintro ⟨q₁, ⟨t₁, ht₁, hd₁, hs₁, rfl⟩, q₂, ⟨t₂, ht₂, hd₂, hs₂, rfl⟩, rfl⟩
    refine ⟨t₁.mul t₂, ⟨t₁, ht₁, t₂, ht₂, rfl⟩, ?_, ?_, ?_⟩
    · simp [Term.mul_pos, hd₁, hd₂]
    · simp [Term.mul_neg, Finset.union_subset_iff, hs₁, hs₂]
    · exact Term.ext (by simp [Term.ofPos_pos, Term.mul_pos])
        (by simp [Term.ofPos_neg, Term.mul_neg])

/-- A term set `T'` is a *weakening* of `T` (due to `1 ∨ u → 1` simplifications) if
`T' ⊆ T` and every term in `T` is subsumed by some positive term in `T'`. -/
private def TermsApprox {n : ℕ} (T' T : Finset (Term n)) : Prop :=
  T' ⊆ T ∧ ∀ q ∈ T, ∃ q' ∈ T', q'.pos ⊆ q.pos ∧ q'.neg = ∅

private theorem termsApprox_refl_pos {n : ℕ} {T : Finset (Term n)}
    (hpos : ∀ q ∈ T, q.neg = ∅) : TermsApprox T T :=
  ⟨Finset.Subset.rfl, fun q hq => ⟨q, hq, Finset.Subset.rfl, hpos q hq⟩⟩

private theorem termsApprox_restrict_pos {n : ℕ} (Y : Finset (Fin n)) (S : Finset (Term n)) :
    ∀ q ∈ restrictTerms Y S, q.neg = ∅ := by
  intro q hq
  obtain ⟨_, _, _, _, rfl⟩ := mem_restrictTerms.mp hq
  rfl

private theorem termsApprox_union {n : ℕ} {A' A B' B : Finset (Term n)}
    (hA : TermsApprox A' A) (hB : TermsApprox B' B) :
    TermsApprox (A' ∪ B') (A ∪ B) := by
  refine ⟨Finset.union_subset_union hA.1 hB.1, fun q hq => ?_⟩
  rcases Finset.mem_union.mp hq with hq | hq
  · obtain ⟨q', hq', hsub, hneg⟩ := hA.2 q hq
    exact ⟨q', Finset.mem_union_left _ hq', hsub, hneg⟩
  · obtain ⟨q', hq', hsub, hneg⟩ := hB.2 q hq
    exact ⟨q', Finset.mem_union_right _ hq', hsub, hneg⟩

private theorem termsApprox_termMul {n : ℕ} {A' A B' B : Finset (Term n)}
    (hA : TermsApprox A' A) (hB : TermsApprox B' B) :
    TermsApprox (termMul A' B') (termMul A B) := by
  constructor
  · intro q hq
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_termMul.mp hq
    exact mem_termMul.mpr ⟨a, hA.1 ha, b, hB.1 hb, rfl⟩
  · intro q hq
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_termMul.mp hq
    obtain ⟨a', ha', hsa, hna⟩ := hA.2 a ha
    obtain ⟨b', hb', hsb, hnb⟩ := hB.2 b hb
    refine ⟨a'.mul b', mem_termMul.mpr ⟨a', ha', b', hb', rfl⟩,
      Finset.union_subset_union hsa hsb, by simp [Term.mul_neg, hna, hnb]⟩

private theorem termsApprox_const_true_union {n : ℕ} {A B : Finset (Term n)}
    (hA : TermsApprox {Term.one} A) :
    TermsApprox {Term.one} (A ∪ B) := by
  refine ⟨hA.1.trans Finset.subset_union_left, fun q _ => ?_⟩
  exact ⟨Term.one, Finset.mem_singleton_self _, Finset.empty_subset _, rfl⟩

private theorem termsApprox_union_const_true {n : ℕ} {A B : Finset (Term n)}
    (hB : TermsApprox {Term.one} B) :
    TermsApprox {Term.one} (A ∪ B) := by
  refine ⟨hB.1.trans Finset.subset_union_right, fun q _ => ?_⟩
  exact ⟨Term.one, Finset.mem_singleton_self _, Finset.empty_subset _, rfl⟩

private theorem termsApprox_empty_iff {n : ℕ} {A : Finset (Term n)} :
    TermsApprox ∅ A ↔ A = ∅ := by
  constructor
  · intro ⟨_, h⟩
    ext q
    simp only [Finset.notMem_empty, iff_false]
    intro hq
    obtain ⟨q', hq', _, _⟩ := h q hq
    exact Finset.notMem_empty q' hq'
  · rintro rfl
    exact ⟨Finset.Subset.rfl, fun _ h => (Finset.notMem_empty _ h).elim⟩

private theorem termMul_one_left {n : ℕ} {S : Finset (Term n)} :
    termMul {Term.one} S = S := by
  ext q
  simp only [mem_termMul, Finset.mem_singleton]
  constructor
  · rintro ⟨_, rfl, t, ht, rfl⟩
    convert ht using 1
    exact Term.ext (by simp [Term.mul_pos, Term.one_pos]) (by simp [Term.mul_neg, Term.one_neg])
  · intro hq
    exact ⟨Term.one, rfl, q, hq,
      Term.ext (by simp [Term.mul_pos, Term.one_pos]) (by simp [Term.mul_neg, Term.one_neg])⟩

private theorem termMul_one_right {n : ℕ} {S : Finset (Term n)} :
    termMul S {Term.one} = S := by
  ext q
  simp only [mem_termMul, Finset.mem_singleton]
  constructor
  · rintro ⟨t, ht, _, rfl, rfl⟩
    convert ht using 1
    exact Term.ext (by simp [Term.mul_pos, Term.one_pos]) (by simp [Term.mul_neg, Term.one_neg])
  · intro hq
    exact ⟨q, hq, Term.one, rfl,
      Term.ext (by simp [Term.mul_pos, Term.one_pos]) (by simp [Term.mul_neg, Term.one_neg])⟩

private theorem termMul_empty_left {n : ℕ} (S : Finset (Term n)) :
    termMul ∅ S = ∅ := by
  ext q; simp [mem_termMul]

private theorem termMul_empty_right {n : ℕ} (S : Finset (Term n)) :
    termMul S ∅ = ∅ := by
  ext q; simp [mem_termMul]

private theorem simplifyProgram_invariants {n : ℕ} (Y : Finset (Fin n)) :
    ∀ {g : ℕ} (P : Program Monotone.signature (n + n) g),
      let st := simplifyProgram Y P
      st.gateCount ≤ g ∧
      (∀ W : Wire (n + n) g, (st.wireMap W).depth st.program ≤ P.wireDepths W) ∧
      (∀ W : Wire (n + n) g,
        TermsApprox ((st.wireMap W).terms st.program)
          (restrictTerms Y (P.trace (termInterpretation n) (literalTerms n) W))) := by
  intro g P
  induction P with
  | empty =>
    refine ⟨le_rfl, ?_, ?_⟩
    · intro W
      cases W with
      | input k =>
        refine Fin.addCases (fun i => ?_) (fun i => ?_) k
        · by_cases hi : i ∈ Y <;>
            simp [simplifyProgram, initSimpState, Fin.addCases_left, SimpWire.depth, hi]
        · by_cases hi : i ∈ Y
          · simp only [simplifyProgram, initSimpState, Fin.addCases_right, hi, ↓reduceIte,
              SimpWire.depth]
            exact Nat.zero_le _
          · simp only [simplifyProgram, initSimpState, Fin.addCases_right, hi, ↓reduceIte,
              SimpWire.depth]
            exact Nat.zero_le _
      | gate j => exact j.elim0
    · intro W
      cases W with
      | input k =>
        refine Fin.addCases (fun i => ?_) (fun i => ?_) k
        · by_cases hi : i ∈ Y
          · have hreq : restrictTerms Y ({Term.posLit i} : Finset (Term n)) = ∅ := by
              ext q
              simp [mem_restrictTerms, Term.posLit_pos, hi]
            simp only [simplifyProgram, initSimpState, Fin.addCases_left, hi, ↓reduceIte,
              SimpWire.terms, Program.trace_input, literalTerms_castAdd, hreq]
            exact (termsApprox_empty_iff (n := n) (A := ∅)).mpr rfl
          · have hreq : restrictTerms Y ({Term.posLit i} : Finset (Term n)) = {Term.posLit i} := by
              have hof : Term.ofPos ({i} : Finset (Fin n)) = Term.posLit i :=
                Term.ext (by simp [Term.ofPos_pos, Term.posLit_pos])
                  (by simp [Term.ofPos_neg, Term.posLit_neg])
              ext q
              simp [mem_restrictTerms, Term.posLit_pos, Term.posLit_neg, hof, hi, eq_comm]
            simp only [simplifyProgram, initSimpState, Fin.addCases_left, hi, ↓reduceIte,
              SimpWire.terms, Program.trace_input, literalTerms_castAdd, posLiteralTerms_apply,
              hreq]
            exact termsApprox_refl_pos (T := {Term.posLit i}) (by simp [Term.posLit_neg])
        · by_cases hi : i ∈ Y
          · have hreq : restrictTerms Y ({Term.negLit i} : Finset (Term n)) = {Term.one} := by
              have hof : Term.ofPos (∅ : Finset (Fin n)) = Term.one :=
                Term.ext (by simp [Term.ofPos_pos, Term.one_pos])
                  (by simp [Term.ofPos_neg, Term.one_neg])
              ext q
              simp [mem_restrictTerms, Term.negLit_pos, Term.negLit_neg, hof, hi, eq_comm]
            simp only [simplifyProgram, initSimpState, Fin.addCases_right, hi, ↓reduceIte,
              SimpWire.terms, Program.trace_input, literalTerms_natAdd, hreq]
            exact termsApprox_refl_pos (T := {Term.one}) (by simp [Term.one_neg])
          · have hreq : restrictTerms Y ({Term.negLit i} : Finset (Term n)) = ∅ := by
              ext q
              simp [mem_restrictTerms, Term.negLit_pos, Term.negLit_neg, hi]
            simp only [simplifyProgram, initSimpState, Fin.addCases_right, hi, ↓reduceIte,
              SimpWire.terms, Program.trace_input, literalTerms_natAdd, hreq]
            exact (termsApprox_empty_iff (n := n) (A := ∅)).mpr rfl
      | gate j => exact j.elim0
  | @gate k p line ih =>
    obtain ⟨hgc, hdep, htrm⟩ := ih
    set st := simplifyProgram Y p
    have hno : ∀ (out : SimpWire n st.gateCount),
        out.depth st.program ≤ line.depth p.wireDepths →
        TermsApprox (out.terms st.program)
          (restrictTerms Y (line.eval (termInterpretation n) (literalTerms n)
            (p.eval (termInterpretation n) (literalTerms n)))) →
        let st' := st.pushNoGate out
        st'.gateCount ≤ k + 1 ∧
        (∀ W, (st'.wireMap W).depth st'.program ≤ (p.gate line).wireDepths W) ∧
        (∀ W, TermsApprox ((st'.wireMap W).terms st'.program)
          (restrictTerms Y ((p.gate line).trace (termInterpretation n) (literalTerms n) W))) := by
      intro out houtd houtt
      refine ⟨by simp [SimpState.pushNoGate]; omega, ?_, ?_⟩
      · intro W
        cases W with
        | input i => simpa [SimpState.pushNoGate] using hdep (.input i)
        | gate j =>
          refine Fin.lastCases ?_ (fun j' => ?_) j
          · simpa [SimpState.pushNoGate] using houtd
          · simpa [SimpState.pushNoGate] using hdep (.gate j')
      · intro W
        cases W with
        | input i => simpa [SimpState.pushNoGate] using htrm (.input i)
        | gate j =>
          refine Fin.lastCases ?_ (fun j' => ?_) j
          · simpa [SimpState.pushNoGate, Program.trace_gate_last] using houtt
          · simpa [SimpState.pushNoGate] using htrm (.gate j')
    have hgate : ∀ (line' : Line Monotone.signature n st.gateCount),
        line'.depth st.program.wireDepths ≤ line.depth p.wireDepths →
        TermsApprox
          (line'.eval (termInterpretation n) (posLiteralTerms n)
            (st.program.eval (termInterpretation n) (posLiteralTerms n)))
          (restrictTerms Y (line.eval (termInterpretation n) (literalTerms n)
            (p.eval (termInterpretation n) (literalTerms n)))) →
        let st' := st.pushGate line'
        st'.gateCount ≤ k + 1 ∧
        (∀ W, (st'.wireMap W).depth st'.program ≤ (p.gate line).wireDepths W) ∧
        (∀ W, TermsApprox ((st'.wireMap W).terms st'.program)
          (restrictTerms Y ((p.gate line).trace (termInterpretation n) (literalTerms n) W))) := by
      intro line' hdgate htgate
      refine ⟨by simp [SimpState.pushGate]; omega, ?_, ?_⟩
      · intro W
        cases W with
        | input i =>
          simpa [SimpState.pushGate, SimpWire.depth_castSucc] using hdep (.input i)
        | gate j =>
          refine Fin.lastCases ?_ (fun j' => ?_) j
          · simp only [SimpState.pushGate, Fin.lastCases_last, SimpWire.depth,
              Program.wireDepths_gateWire, Program.depths_gate_last]
            exact hdgate
          · simpa [SimpState.pushGate, SimpWire.depth_castSucc] using hdep (.gate j')
      · intro W
        cases W with
        | input i =>
          simpa [SimpState.pushGate, SimpWire.terms_castSucc] using htrm (.input i)
        | gate j =>
          refine Fin.lastCases ?_ (fun j' => ?_) j
          · simpa [SimpState.pushGate, SimpWire.terms, Program.trace_gate_last] using htgate
          · simpa [SimpState.pushGate, SimpWire.terms_castSucc] using htrm (.gate j')
    rcases line with ⟨op, ws⟩
    cases op with
    | const b =>
      simp only [simplifyProgram, stepSimpState]
      refine hno (.const b) (Nat.zero_le _) ?_
      cases b
      · have hreq : restrictTerms Y (∅ : Finset (Term n)) = ∅ := by
          ext q; simp [mem_restrictTerms]
        simpa [SimpWire.terms, Line.eval, termInterpretation_const_false, hreq] using
          (termsApprox_empty_iff (n := n) (A := ∅)).mpr rfl
      · have hreq : restrictTerms Y ({Term.one} : Finset (Term n)) = {Term.one} := by
          have hof : Term.ofPos (∅ : Finset (Fin n)) = Term.one :=
            Term.ext (by simp [Term.ofPos_pos, Term.one_pos])
              (by simp [Term.ofPos_neg, Term.one_neg])
          ext q; simp [mem_restrictTerms, Term.one_pos, Term.one_neg, hof, eq_comm]
        simpa [SimpWire.terms, Line.eval, termInterpretation_const_true, hreq] using
          termsApprox_refl_pos (T := {Term.one}) (by simp [Term.one_neg])
    | and =>
      have hd0 : (st.wireMap (ws 0)).depth st.program <
          (Line.mk (σ := Monotone.signature) .and ws).depth p.wireDepths := by
        let L : Line Monotone.signature (n + n) k := ⟨.and, ws⟩
        have := hdep (ws 0)
        have hpos := Line.depth_pos L p.wireDepths
        have hle : p.wireDepths (ws 0) ≤ L.depth p.wireDepths - 1 :=
          (Line.depth_le_add_one_iff (d := L.depth p.wireDepths - 1)
            L p.wireDepths).mp (by omega) 0
        change _ < L.depth p.wireDepths; omega
      have hd1 : (st.wireMap (ws 1)).depth st.program <
          (Line.mk (σ := Monotone.signature) .and ws).depth p.wireDepths := by
        let L : Line Monotone.signature (n + n) k := ⟨.and, ws⟩
        have := hdep (ws 1)
        have hpos := Line.depth_pos L p.wireDepths
        have hle : p.wireDepths (ws 1) ≤ L.depth p.wireDepths - 1 :=
          (Line.depth_le_add_one_iff (d := L.depth p.wireDepths - 1)
            L p.wireDepths).mp (by omega) 1
        change _ < L.depth p.wireDepths; omega
      have ht0 := htrm (ws 0)
      have ht1 := htrm (ws 1)
      have hrmul : restrictTerms Y ((Line.mk (σ := Monotone.signature) .and ws).eval
            (termInterpretation n) (literalTerms n)
            (p.eval (termInterpretation n) (literalTerms n))) =
          termMul (restrictTerms Y (p.trace (termInterpretation n) (literalTerms n) (ws 0)))
                  (restrictTerms Y (p.trace (termInterpretation n) (literalTerms n) (ws 1))) := by
        simpa [Line.eval, Program.trace, termInterpretation_and] using restrictTerms_termMul Y _ _
      simp only [simplifyProgram, stepSimpState]
      cases h0 : st.wireMap (ws 0) with
      | const b₀ =>
        cases b₀
        · rw [h0] at ht0
          have hempty := termsApprox_empty_iff.mp ht0
          refine hno (.const false) (Nat.zero_le _) ?_
          rw [hrmul, hempty, termMul_empty_left]
          exact (termsApprox_empty_iff (n := n) (A := ∅)).mpr rfl
        · cases h1 : st.wireMap (ws 1) with
          | const b₁ =>
            cases b₁
            · rw [h1] at ht1
              have hempty := termsApprox_empty_iff.mp ht1
              refine hno (.const false) (Nat.zero_le _) ?_
              rw [hrmul, hempty, termMul_empty_right]
              exact (termsApprox_empty_iff (n := n) (A := ∅)).mpr rfl
            · rw [h0] at ht0; rw [h1] at ht1
              refine hno (.const true) (Nat.zero_le _) ?_
              rw [hrmul]
              simpa [SimpWire.terms, termMul_one_left] using termsApprox_termMul ht0 ht1
          | wire w₂ =>
            rw [h0] at ht0; rw [h1] at ht1 hd1
            refine hno (.wire w₂) (by omega) ?_
            rw [hrmul]
            simpa [SimpWire.terms, termMul_one_left] using termsApprox_termMul ht0 ht1
      | wire w₁ =>
        cases h1 : st.wireMap (ws 1) with
        | const b₁ =>
          cases b₁
          · rw [h1] at ht1
            have hempty := termsApprox_empty_iff.mp ht1
            refine hno (.const false) (Nat.zero_le _) ?_
            rw [hrmul, hempty, termMul_empty_right]
            exact (termsApprox_empty_iff (n := n) (A := ∅)).mpr rfl
          · rw [h0] at ht0 hd0; rw [h1] at ht1
            refine hno (.wire w₁) (by omega) ?_
            rw [hrmul]
            simpa [SimpWire.terms, termMul_one_right] using termsApprox_termMul ht0 ht1
        | wire w₂ =>
          rw [h0] at ht0 hd0; rw [h1] at ht1 hd1
          refine hgate ⟨.and, ![w₁, w₂]⟩ ?_ ?_
          · have hpos := Line.depth_pos (Line.mk (σ := Monotone.signature) .and ws) p.wireDepths
            have hle : (Line.mk (σ := Monotone.signature) .and ![w₁, w₂]).depth
                st.program.wireDepths ≤
                ((Line.mk (σ := Monotone.signature) .and ws).depth p.wireDepths - 1) + 1 := by
              rw [Line.depth_le_add_one_iff]
              intro idx
              simp only [SimpWire.depth] at hd0 hd1
              fin_cases idx <;> dsimp <;> omega
            omega
          · rw [hrmul]
            simpa [Line.eval, Program.trace, termInterpretation_and, SimpWire.terms] using
              termsApprox_termMul ht0 ht1
    | or =>
      have hd0 : (st.wireMap (ws 0)).depth st.program <
          (Line.mk (σ := Monotone.signature) .or ws).depth p.wireDepths := by
        let L : Line Monotone.signature (n + n) k := ⟨.or, ws⟩
        have := hdep (ws 0)
        have hpos := Line.depth_pos L p.wireDepths
        have hle : p.wireDepths (ws 0) ≤ L.depth p.wireDepths - 1 :=
          (Line.depth_le_add_one_iff (d := L.depth p.wireDepths - 1)
            L p.wireDepths).mp (by omega) 0
        change _ < L.depth p.wireDepths; omega
      have hd1 : (st.wireMap (ws 1)).depth st.program <
          (Line.mk (σ := Monotone.signature) .or ws).depth p.wireDepths := by
        let L : Line Monotone.signature (n + n) k := ⟨.or, ws⟩
        have := hdep (ws 1)
        have hpos := Line.depth_pos L p.wireDepths
        have hle : p.wireDepths (ws 1) ≤ L.depth p.wireDepths - 1 :=
          (Line.depth_le_add_one_iff (d := L.depth p.wireDepths - 1)
            L p.wireDepths).mp (by omega) 1
        change _ < L.depth p.wireDepths; omega
      have ht0 := htrm (ws 0)
      have ht1 := htrm (ws 1)
      have hrunion : restrictTerms Y ((Line.mk (σ := Monotone.signature) .or ws).eval
            (termInterpretation n) (literalTerms n)
            (p.eval (termInterpretation n) (literalTerms n))) =
          restrictTerms Y (p.trace (termInterpretation n) (literalTerms n) (ws 0)) ∪
          restrictTerms Y (p.trace (termInterpretation n) (literalTerms n) (ws 1)) := by
        simpa [Line.eval, Program.trace, termInterpretation_or] using restrictTerms_union Y _ _
      simp only [simplifyProgram, stepSimpState]
      cases h0 : st.wireMap (ws 0) with
      | const b₀ =>
        cases b₀
        · cases h1 : st.wireMap (ws 1) with
          | const b₁ =>
            cases b₁
            · rw [h0] at ht0; rw [h1] at ht1
              refine hno (.const false) (Nat.zero_le _) ?_
              rw [hrunion, termsApprox_empty_iff.mp ht0, termsApprox_empty_iff.mp ht1,
                Finset.empty_union]
              exact (termsApprox_empty_iff (n := n) (A := ∅)).mpr rfl
            · rw [h1] at ht1
              refine hno (.const true) (Nat.zero_le _) ?_
              rw [hrunion]
              exact termsApprox_union_const_true ht1
          | wire w₂ =>
            rw [h0] at ht0; rw [h1] at ht1 hd1
            refine hno (.wire w₂) (by omega) ?_
            rw [hrunion, termsApprox_empty_iff.mp ht0, Finset.empty_union]
            exact ht1
        · rw [h0] at ht0
          refine hno (.const true) (Nat.zero_le _) ?_
          rw [hrunion]
          exact termsApprox_const_true_union ht0
      | wire w₁ =>
        cases h1 : st.wireMap (ws 1) with
        | const b₁ =>
          cases b₁
          · rw [h0] at ht0 hd0; rw [h1] at ht1
            refine hno (.wire w₁) (by omega) ?_
            rw [hrunion, termsApprox_empty_iff.mp ht1, Finset.union_empty]
            exact ht0
          · rw [h1] at ht1
            refine hno (.const true) (Nat.zero_le _) ?_
            rw [hrunion]
            exact termsApprox_union_const_true ht1
        | wire w₂ =>
          rw [h0] at ht0 hd0; rw [h1] at ht1 hd1
          refine hgate ⟨.or, ![w₁, w₂]⟩ ?_ ?_
          · have hpos := Line.depth_pos (Line.mk (σ := Monotone.signature) .or ws) p.wireDepths
            have hle : (Line.mk (σ := Monotone.signature) .or ![w₁, w₂]).depth
                st.program.wireDepths ≤
                ((Line.mk (σ := Monotone.signature) .or ws).depth p.wireDepths - 1) + 1 := by
              rw [Line.depth_le_add_one_iff]
              intro idx
              simp only [SimpWire.depth] at hd0 hd1
              fin_cases idx <;> dsimp <;> omega
            omega
          · rw [hrunion]
            simpa [Line.eval, Program.trace, termInterpretation_or, SimpWire.terms] using
              termsApprox_union ht0 ht1

/-- The monotone `Y`-subcircuit of a DeMorgan circuit `C` (Section 2, Steps 1–3).
If constant elimination reduces the output to a constant `b`, we emit a single constant gate
`Circuit.oneGate (.const b) Fin.elim0`; otherwise we emit the constant-free simplified program. -/
def monotoneSubcircuit {n : ℕ} (C : DeMorganCircuit n 1) (Y : Finset (Fin n)) :
    MonotoneCircuit n 1 :=
  let st := simplifyProgram Y C.program
  match st.wireMap (C.outputs 0) with
  | .wire w => ⟨st.program, fun _ => w⟩
  | .const b => Circuit.oneGate (.const b) Fin.elim0

/-- The simplified output wire of `C` under `Y` (avoiding constant gates before combining). -/
def simplifiedSubcircuit {n : ℕ} (C : DeMorganCircuit n 1) (Y : Finset (Fin n)) :
    Σ g : ℕ, Program Monotone.signature n g × SimpWire n g :=
  let st := simplifyProgram Y C.program
  ⟨st.gateCount, st.program, st.wireMap (C.outputs 0)⟩

theorem monotoneSubcircuit_terms_approx {n : ℕ} (C : DeMorganCircuit n 1) (Y : Finset (Fin n)) :
    MonotoneCircuit.producedTerms (monotoneSubcircuit C Y) ⊆
      restrictTerms Y C.producedTerms ∧
    ∀ q ∈ restrictTerms Y C.producedTerms,
      ∃ q' ∈ MonotoneCircuit.producedTerms (monotoneSubcircuit C Y),
        q'.pos ⊆ q.pos ∧ q'.neg = ∅ := by
  have hinv := (simplifyProgram_invariants Y C.program).2.2 (C.outputs 0)
  unfold monotoneSubcircuit
  dsimp only
  cases h : (simplifyProgram Y C.program).wireMap (C.outputs 0) with
  | wire w =>
    rw [h] at hinv
    exact hinv
  | const b =>
    rw [h] at hinv
    cases b
    · have hconst : MonotoneCircuit.producedTerms (Circuit.oneGate (.const false) Fin.elim0 :
          MonotoneCircuit n 1) = ∅ := by
        exact Program.eval_gate_last _ _ _ _
      rw [hconst]
      exact hinv
    · have hconst : MonotoneCircuit.producedTerms (Circuit.oneGate (.const true) Fin.elim0 :
          MonotoneCircuit n 1) = {Term.one} := by
        exact Program.eval_gate_last _ _ _ _
      rw [hconst]
      exact hinv

/-- Every monotone `Y`-subcircuit has size at most `max 1 C.size` (and at most `C.size` whenever
`C.size ≥ 1` or the simplified output is non-constant). -/
theorem monotoneSubcircuit_size_le {n : ℕ} (C : DeMorganCircuit n 1) (Y : Finset (Fin n))
    (hC : 1 ≤ C.size) : (monotoneSubcircuit C Y).size ≤ C.size := by
  have hgc := (simplifyProgram_invariants Y C.program).1
  unfold monotoneSubcircuit
  dsimp only
  cases (simplifyProgram Y C.program).wireMap (C.outputs 0) with
  | wire w => exact hgc
  | const b => simpa [Circuit.oneGate] using hC

/-- Every monotone `Y`-subcircuit has depth at most `C.depth` whenever `1 ≤ C.depth`. -/
theorem monotoneSubcircuit_depth_le {n : ℕ} (C : DeMorganCircuit n 1) (Y : Finset (Fin n))
    (hC : 1 ≤ C.depth) : (monotoneSubcircuit C Y).depth ≤ C.depth := by
  have hdep := (simplifyProgram_invariants Y C.program).2.1 (C.outputs 0)
  have hout : C.program.wireDepths (C.outputs 0) ≤ C.depth := C.outputDepths_le_depth 0
  unfold monotoneSubcircuit
  dsimp only
  cases h : (simplifyProgram Y C.program).wireMap (C.outputs 0) with
  | wire w =>
    rw [h] at hdep
    rw [Circuit.depth_le_iff]
    intro j
    rw [Fin.eq_zero j]
    exact hdep.trans hout
  | const b =>
    rw [Circuit.depth_le_iff]
    intro j
    have hd : (Circuit.oneGate (.const b) Fin.elim0 : MonotoneCircuit n 1).outputDepths j = 1 := by
      have hj : j = 0 := Fin.eq_zero j
      subst hj
      exact Program.depths_gate_last _ _
    rw [hd]
    exact hC

/-- Every monotone `Y`-subcircuit computes a monotone Boolean function. -/
theorem monotoneSubcircuit_monotone {n : ℕ} (C : DeMorganCircuit n 1) (Y : Finset (Fin n)) :
    Monotone (fun x => (monotoneSubcircuit C Y).eval Monotone.interpretation x 0) := by
  intro x y hxy
  dsimp only
  rw [← MonotoneCircuit.evalTermSet_producedTerms, ← MonotoneCircuit.evalTermSet_producedTerms]
  cases hx : evalTermSet (MonotoneCircuit.producedTerms (monotoneSubcircuit C Y)) x
  · exact Bool.false_le _
  · rw [evalTermSet_eq, decide_eq_true_eq] at hx
    obtain ⟨q, hq, hqx⟩ := hx
    have hqneg : q.neg = ∅ :=
      termsApprox_restrict_pos Y C.producedTerms q ((monotoneSubcircuit_terms_approx C Y).1 hq)
    rw [evalTermSet_eq, decide_eq_true]
    refine ⟨q, hq, ?_⟩
    rw [Term.eval_eq, decide_eq_true_eq] at hqx ⊢
    refine ⟨fun i hi => Bool.eq_true_of_true_le ((hqx.1 i hi) ▸ hxy i),
      fun i hi => by rw [hqneg] at hi; exact (Finset.notMem_empty i hi).elim⟩

/-- Lemma 2.2: If a DeMorgan circuit `C` computes a monotone Boolean function `f`, then the
monotone Boolean function `h` computed by any monotone `Y`-subcircuit of `C` satisfies `h ≤ f`. -/
theorem lemma_2_2 {n : ℕ} {f : BooleanFunction n} (hf : Monotone f)
    {C : DeMorganCircuit n 1} (hC : C.ComputesBool f) (Y : Finset (Fin n)) :
    ∀ x, (monotoneSubcircuit C Y).eval Monotone.interpretation x 0 ≤ f x := by
  intro x
  rw [← MonotoneCircuit.evalTermSet_producedTerms]
  cases hx : evalTermSet (MonotoneCircuit.producedTerms (monotoneSubcircuit C Y)) x
  · exact Bool.false_le _
  · rw [evalTermSet_eq, decide_eq_true_eq] at hx
    obtain ⟨q, hq, hqx⟩ := hx
    have hqr := (monotoneSubcircuit_terms_approx C Y).1 hq
    obtain ⟨t, htC, hdisj, hsub, rfl⟩ := mem_restrictTerms.mp hqr
    have hnz : t.IsNonzero := Disjoint.mono_right hsub hdisj
    have hind : f (Term.indicator t.pos) = true := by
      rw [← hC, ← C.evalTermSet_producedTerms]
      exact decide_eq_true ⟨t, htC, Term.eval_indicator_of_isNonzero hnz⟩
    have hfx : f x = true :=
      Bool.eq_true_of_true_le (hind ▸ hf (Term.indicator_le_of_eval_ofPos hqx))
    rw [hfx]

/-- If a prime implicant `p ∈ PI(f)` has an extension `t ∈ T(C)` such that `Disjoint p Y` and
`t.neg ⊆ Y`, then `Term.ofPos p` is produced by `monotoneSubcircuit C Y`. -/
theorem mem_producedTerms_monotoneSubcircuit_of_extension {n : ℕ} {f : BooleanFunction n}
    (hf : Monotone f) {C : DeMorganCircuit n 1} (hC : C.ComputesBool f)
    {Y : Finset (Fin n)} {p : Finset (Fin n)} (hp : p ∈ primeImplicants f)
    {t : Term n} (ht : t ∈ C.producedTerms) (hpos : t.pos = p)
    (hdisj : Disjoint p Y) (hsub : t.neg ⊆ Y) :
    Term.ofPos p ∈ MonotoneCircuit.producedTerms (monotoneSubcircuit C Y) := by
  have hmem : Term.ofPos p ∈ restrictTerms Y C.producedTerms :=
    mem_restrictTerms.mpr ⟨t, ht, hpos ▸ hdisj, hsub, by rw [hpos]⟩
  obtain ⟨q', hq', hqsub, hqneg⟩ := (monotoneSubcircuit_terms_approx C Y).2 (Term.ofPos p) hmem
  have htr : f (Term.indicator q'.pos) = true := by
    have h1 : (monotoneSubcircuit C Y).eval Monotone.interpretation (Term.indicator q'.pos) 0 =
        true := by
      rw [← MonotoneCircuit.evalTermSet_producedTerms, evalTermSet_eq, decide_eq_true_eq]
      exact ⟨q', hq', by simp [Term.eval_eq, hqneg]⟩
    exact Bool.eq_true_of_true_le (h1 ▸ lemma_2_2 hf hC Y (Term.indicator q'.pos))
  have hqeq : q'.pos = p := by
    by_contra hne
    have hss : q'.pos ⊂ p := Finset.ssubset_iff_subset_ne.mpr ⟨hqsub, hne⟩
    rw [(mem_primeImplicants.mp hp).2 q'.pos hss] at htr
    exact Bool.noConfusion htr
  have hqterm : q' = Term.ofPos p := Term.ext hqeq hqneg
  rwa [← hqterm]

/-! ### Example 2.1 -/

/-- Example 2.1: Applying `Y = {x₁, x₄}` (0-indexed `{0, 3}`) to the formula
`(x₁ ∨ x₂ ∨ ¬x₃) ∧ (¬x₁ ∨ ¬x₂ ∨ x₅) ∧ (x₃ ∨ x₄ ∨ ¬x₅)` yields the monotone sub-formula `x₂ ∧ x₃`. -/
theorem example_2_1 :
    let pos (i : Fin 5) : DeMorganFormula 5 := .input (Fin.castAdd 5 i)
    let neg (i : Fin 5) : DeMorganFormula 5 := .input (Fin.natAdd 5 i)
    let F : DeMorganFormula 5 :=
      Monotone.and
        (Monotone.and (Monotone.or (Monotone.or (pos 0) (pos 1)) (neg 2))
                      (Monotone.or (Monotone.or (neg 0) (neg 1)) (pos 4)))
        (Monotone.or (Monotone.or (pos 2) (pos 3)) (neg 4))
    let Y : Finset (Fin 5) := {0, 3}
    ∀ x : BitString 5,
      (monotoneSubcircuit F.toCircuit Y).eval Monotone.interpretation x 0 = (x 1 && x 2) := by
  intro pos neg F Y x
  have h1 : ∀ a b c d e : Bool,
      (monotoneSubcircuit F.toCircuit Y).eval Monotone.interpretation ![a, b, c, d, e] 0 =
        (b && c) := by
    decide
  have hx : x = ![x 0, x 1, x 2, x 3, x 4] := by
    funext i
    fin_cases i <;> rfl
  rw [hx]
  exact h1 (x 0) (x 1) (x 2) (x 3) (x 4)

/-! ### Product Distribution and Lemma 2.3 -/

/-- Probability weight of a subset `Y ⊆ Fin n` when each variable is included independently with
probability `1 - ε` (and excluded with probability `ε`). -/
@[expose] def bernoulliWeight {n : ℕ} (ε : ℝ) (Y : Finset (Fin n)) : ℝ :=
  (1 - ε) ^ Y.card * ε ^ (n - Y.card)

theorem bernoulliWeight_nonneg {n : ℕ} {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (Y : Finset (Fin n)) :
    0 ≤ bernoulliWeight ε Y := by
  unfold bernoulliWeight
  have : 0 ≤ 1 - ε := by linarith
  positivity

private theorem sum_powerset_bernoulli {α : Type*} (ε : ℝ) (U : Finset α) :
    ∑ Z ∈ U.powerset, (1 - ε) ^ Z.card * ε ^ (U.card - Z.card) = 1 := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | insert a U ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have hcard : (insert a U).card = U.card + 1 := Finset.card_insert_of_notMem ha
      have h1 : ∑ Z ∈ U.powerset, (1 - ε) ^ Z.card * ε ^ ((insert a U).card - Z.card) =
          ε * ∑ Z ∈ U.powerset, (1 - ε) ^ Z.card * ε ^ (U.card - Z.card) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun Z hZ => ?_
        have hle : Z.card ≤ U.card := Finset.card_le_card (Finset.mem_powerset.mp hZ)
        have hsub : U.card + 1 - Z.card = (U.card - Z.card) + 1 := by omega
        rw [hcard, hsub, pow_succ]
        ring
      have h2 : ∑ Z ∈ U.powerset.image (insert a),
            (1 - ε) ^ Z.card * ε ^ ((insert a U).card - Z.card) =
          (1 - ε) * ∑ Z ∈ U.powerset, (1 - ε) ^ Z.card * ε ^ (U.card - Z.card) := by
        rw [Finset.sum_image, Finset.mul_sum]
        · refine Finset.sum_congr rfl fun Z hZ => ?_
          have haZ : a ∉ Z := fun h => ha (Finset.mem_powerset.mp hZ h)
          rw [Finset.card_insert_of_notMem haZ, hcard, Nat.add_sub_add_right, pow_succ]
          ring
        · intro Z₁ hZ₁ Z₂ hZ₂ heq
          have ha₁ : a ∉ Z₁ := fun h => ha (Finset.mem_powerset.mp hZ₁ h)
          have ha₂ : a ∉ Z₂ := fun h => ha (Finset.mem_powerset.mp hZ₂ h)
          have := congrArg (fun S => S.erase a) heq
          simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using this
      rw [h1, h2, ih]
      ring
    · rw [Finset.disjoint_left]
      intro Z hZ hZi
      obtain ⟨Z', _, rfl⟩ := Finset.mem_image.mp hZi
      exact ha (Finset.mem_powerset.mp hZ (Finset.mem_insert_self a Z'))

theorem sum_bernoulliWeight {n : ℕ} (ε : ℝ) :
    ∑ Y : Finset (Fin n), bernoulliWeight ε Y = 1 := by
  have h := sum_powerset_bernoulli ε (Finset.univ : Finset (Fin n))
  simpa [bernoulliWeight, Finset.powerset_univ] using h

/-- Exact probability of the event `Disjoint A Y ∧ B ⊆ Y` for disjoint sets `A, B ⊆ Fin n`:
equals `ε ^ A.card * (1 - ε) ^ B.card`. -/
theorem sum_bernoulliWeight_disjoint_subset {n : ℕ} (ε : ℝ) {A B : Finset (Fin n)}
    (hAB : Disjoint A B) :
    ∑ Y ∈ Finset.univ.filter (fun Y : Finset (Fin n) => Disjoint A Y ∧ B ⊆ Y),
        bernoulliWeight ε Y =
      ε ^ A.card * (1 - ε) ^ B.card := by
  let U : Finset (Fin n) := Finset.univ \ (A ∪ B)
  have hUcard : U.card + A.card + B.card = n := by
    have h1 : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint hAB
    have h2 : U.card = n - (A ∪ B).card := by
      simp [U, Finset.card_sdiff]
    have h3 : (A ∪ B).card ≤ n := (Finset.card_le_univ _).trans (by simp)
    omega
  have hfilt : Finset.univ.filter (fun Y : Finset (Fin n) => Disjoint A Y ∧ B ⊆ Y) =
      U.powerset.image (fun Z => B ∪ Z) := by
    ext Y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_powerset]
    constructor
    · rintro ⟨hAY, hBY⟩
      refine ⟨Y \ B, ?_, Finset.union_sdiff_of_subset hBY⟩
      intro i hi
      rw [Finset.mem_sdiff] at hi
      rw [Finset.mem_sdiff, Finset.mem_union]
      refine ⟨Finset.mem_univ _, ?_⟩
      rintro (hiA | hiB)
      · exact Finset.disjoint_left.mp hAY hiA hi.1
      · exact hi.2 hiB
    · rintro ⟨Z, hZU, rfl⟩
      refine ⟨Finset.disjoint_union_right.mpr ⟨hAB, ?_⟩, Finset.subset_union_left⟩
      rw [Finset.disjoint_left]
      intro i hiA hiZ
      have := Finset.mem_sdiff.mp (hZU hiZ)
      exact this.2 (Finset.mem_union_left B hiA)
  rw [hfilt, Finset.sum_image]
  · have hsum : ∑ Z ∈ U.powerset, bernoulliWeight ε (B ∪ Z) =
        ε ^ A.card * (1 - ε) ^ B.card *
          ∑ Z ∈ U.powerset, (1 - ε) ^ Z.card * ε ^ (U.card - Z.card) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun Z hZ => ?_
      have hZU : Z ⊆ U := Finset.mem_powerset.mp hZ
      have hBZ : Disjoint B Z := by
        rw [Finset.disjoint_left]
        intro i hiB hiZ
        exact (Finset.mem_sdiff.mp (hZU hiZ)).2 (Finset.mem_union_right A hiB)
      have hcard : (B ∪ Z).card = B.card + Z.card := Finset.card_union_of_disjoint hBZ
      have hZle : Z.card ≤ U.card := Finset.card_le_card hZU
      have hrem : n - (B ∪ Z).card = A.card + (U.card - Z.card) := by omega
      rw [bernoulliWeight, hrem, hcard, pow_add, pow_add]
      ring
    rw [hsum, sum_powerset_bernoulli, mul_one]
  · intro Z₁ hZ₁ Z₂ hZ₂ heq
    have hdisj₁ : Disjoint B Z₁ := by
      rw [Finset.disjoint_left]
      intro i hiB hiZ
      exact (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hZ₁ hiZ)).2 (Finset.mem_union_right A hiB)
    have hdisj₂ : Disjoint B Z₂ := by
      rw [Finset.disjoint_left]
      intro i hiB hiZ
      exact (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hZ₂ hiZ)).2 (Finset.mem_union_right A hiB)
    have := congrArg (fun S => S \ B) heq
    simpa [Finset.union_sdiff_cancel_left hdisj₁, Finset.union_sdiff_cancel_left hdisj₂] using this

/-- Elementary fact 1 (Lemma 2.3): `(1 - 1 / t)^t ≥ 1 / 4` for all integers `t ≥ 2`. -/
theorem quarter_le_one_sub_inv_pow {t : ℕ} (ht : 2 ≤ t) :
    (1 : ℝ) / 4 ≤ (1 - 1 / (t : ℝ)) ^ t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    refine ih.trans ?_
    have hk0 : (0 : ℝ) < k := by positivity
    have hk1 : (0 : ℝ) < k + 1 := by positivity
    have hkm : (0 : ℝ) < k - 1 := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have hpos : 0 < (1 - 1 / (k : ℝ)) ^ k := by
      have : 0 < 1 - 1 / (k : ℝ) := by
        rw [sub_pos, div_lt_one hk0]
        have : (2 : ℝ) ≤ k := by exact_mod_cast hk
        linarith
      positivity
    rw [← one_le_div hpos]
    have hratio : (1 - 1 / ((k + 1 : ℕ) : ℝ)) ^ (k + 1) / (1 - 1 / (k : ℝ)) ^ k =
        ((k : ℝ) / (k + 1)) * (1 + 1 / ((k : ℝ) ^ 2 - 1)) ^ k := by
      have h1 : 1 - 1 / ((k + 1 : ℕ) : ℝ) = (k : ℝ) / (k + 1) := by
        push_cast; field_simp; ring
      have h2 : 1 - 1 / (k : ℝ) = ((k : ℝ) - 1) / k := by
        field_simp
      have h3 : (k : ℝ) / (k + 1) / (((k : ℝ) - 1) / k) = 1 + 1 / ((k : ℝ) ^ 2 - 1) := by
        have hk2 : (k : ℝ) ^ 2 - 1 ≠ 0 := by
          have : (2 : ℝ) ≤ k := by exact_mod_cast hk
          nlinarith
        field_simp
        ring
      rw [h1, h2, pow_succ', mul_div_assoc, ← div_pow, h3]
    rw [hratio]
    have hbern : 1 + (k : ℝ) * (1 / ((k : ℝ) ^ 2 - 1)) ≤ (1 + 1 / ((k : ℝ) ^ 2 - 1)) ^ k := by
      have hge : (-2 : ℝ) ≤ 1 / ((k : ℝ) ^ 2 - 1) := by
        have : (0 : ℝ) ≤ 1 / ((k : ℝ) ^ 2 - 1) := by
          have : (2 : ℝ) ≤ k := by exact_mod_cast hk
          have : (0 : ℝ) < (k : ℝ) ^ 2 - 1 := by nlinarith
          positivity
        linarith
      exact one_add_mul_le_pow hge k
    have hstep : 1 + 1 / (k : ℝ) ≤ 1 + (k : ℝ) * (1 / ((k : ℝ) ^ 2 - 1)) := by
      have hk2 : (0 : ℝ) < (k : ℝ) ^ 2 - 1 := by
        have : (2 : ℝ) ≤ k := by exact_mod_cast hk
        nlinarith
      have : (k : ℝ) ^ 2 - 1 ≤ (k : ℝ) ^ 2 := by linarith
      rw [add_le_add_iff_left, mul_one_div, div_le_div_iff₀ hk0 hk2]
      nlinarith
    have hprod : ((k : ℝ) / (k + 1)) * (1 + 1 / (k : ℝ)) = 1 := by
      field_simp
    calc (1 : ℝ) = ((k : ℝ) / (k + 1)) * (1 + 1 / (k : ℝ)) := hprod.symm
      _ ≤ ((k : ℝ) / (k + 1)) * (1 + 1 / ((k : ℝ) ^ 2 - 1)) ^ k :=
        mul_le_mul_of_nonneg_left (hstep.trans hbern) (by positivity)

/-- Elementary fact 2 (Lemma 2.3): `s ^ t ≤ t ^ s` for all integers `3 ≤ t ≤ s`. -/
theorem pow_le_pow_swap {t s : ℕ} (ht : 3 ≤ t) (hts : t ≤ s) : s ^ t ≤ t ^ s := by
  induction s, hts using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    have hreal : (((k + 1 : ℕ) : ℝ) ^ t) ≤ ((t : ℝ) * (k : ℝ) ^ t) := by
      have hk_pos : 0 < k := by omega
      have hk0 : (0 : ℝ) < k := by exact_mod_cast hk_pos
      have htk : (t : ℝ) / k ≤ 1 := by
        rw [div_le_one hk0]
        exact_mod_cast hk
      have hexp : (1 + 1 / (k : ℝ)) ^ t ≤ (t : ℝ) := by
        have h1 : (1 + 1 / (k : ℝ)) ^ t ≤ (Real.exp (1 / (k : ℝ))) ^ t :=
          pow_le_pow_left₀ (by positivity)
            (by linarith [Real.add_one_le_exp (1 / (k : ℝ))]) t
        have h2 : (Real.exp (1 / (k : ℝ))) ^ t = Real.exp ((t : ℝ) / k) := by
          rw [← Real.exp_nat_mul]
          ring_nf
        have h3 : Real.exp ((t : ℝ) / k) ≤ Real.exp 1 := Real.exp_le_exp.mpr htk
        have h4 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        have h5 : (3 : ℝ) ≤ t := by exact_mod_cast ht
        linarith
      have heq : ((k + 1 : ℕ) : ℝ) ^ t = (1 + 1 / (k : ℝ)) ^ t * (k : ℝ) ^ t := by
        rw [← mul_pow]
        congr 1
        push_cast
        field_simp
      rw [heq]
      exact mul_le_mul_of_nonneg_right hexp (by positivity)
    have hnat : (k + 1) ^ t ≤ t * k ^ t := by exact_mod_cast hreal
    calc (k + 1) ^ t ≤ t * k ^ t := hnat
      _ ≤ t * t ^ k := Nat.mul_le_mul_left t ih
      _ = t ^ (k + 1) := by rw [pow_succ']

/-- The optimal inclusion-complement parameter `ε` for a random `(m, w)`-subcircuit (Section 2). -/
@[expose] noncomputable def randomSubcircuitEps (m w : ℕ) : ℝ :=
  if m ≤ w then 1 / (w : ℝ) else 1 - 1 / (m : ℝ)

theorem randomSubcircuitEps_nonneg {m w : ℕ} (hm : 1 ≤ m) :
    0 ≤ randomSubcircuitEps m w := by
  unfold randomSubcircuitEps
  split_ifs with h
  · positivity
  · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have : 1 / (m : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; exact hm1
    linarith

theorem randomSubcircuitEps_le_one {m w : ℕ} (hm : 1 ≤ m) (hw : 1 ≤ w) :
    randomSubcircuitEps m w ≤ 1 := by
  unfold randomSubcircuitEps
  split_ifs with h
  · have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast hw
    rw [div_le_one (by positivity)]; exact hw1
  · have : (0 : ℝ) ≤ 1 / (m : ℝ) := by positivity
    linarith

private theorem sq_le_two_pow {k : ℕ} (hk : 4 ≤ k) : k ^ 2 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h1 : (m + 1) ^ 2 ≤ 2 * m ^ 2 := by nlinarith
    have h2 : 2 * m ^ 2 ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
    have h3 : 2 * 2 ^ m = 2 ^ (m + 1) := (pow_succ' 2 m).symm
    exact (h1.trans h2).trans h3.le

/-- Core numerical inequality for Lemma 2.3: for `m ≥ 2` and `w ≥ 2`,
`ε ^ m * (1 - ε) ^ w ≥ 1 / (4 * min (m ^ w) (w ^ m))`. -/
theorem randomSubcircuit_prob_ge_min {m w : ℕ} (hm : 2 ≤ m) (hw : 2 ≤ w) :
    (1 : ℝ) / (4 * (min (m ^ w) (w ^ m) : ℕ)) ≤
      (randomSubcircuitEps m w) ^ m * (1 - randomSubcircuitEps m w) ^ w := by
  unfold randomSubcircuitEps
  split_ifs with hmw
  · have hq := quarter_le_one_sub_inv_pow hw
    by_cases hm3 : 3 ≤ m
    · have hswap : w ^ m ≤ m ^ w := pow_le_pow_swap hm3 hmw
      have hmin_eq : min (m ^ w) (w ^ m) = w ^ m := min_eq_right hswap
      rw [hmin_eq, Nat.cast_pow, one_div_pow]
      calc (1 : ℝ) / (4 * (w : ℝ) ^ m)
          = (1 / (w : ℝ) ^ m) * (1 / 4) := by ring
        _ ≤ (1 / (w : ℝ) ^ m) * (1 - 1 / (w : ℝ)) ^ w :=
          mul_le_mul_of_nonneg_left hq (by positivity)
    · obtain rfl : m = 2 := by omega
      by_cases hw4 : 4 ≤ w
      · have hmin_eq : min (2 ^ w) (w ^ 2) = w ^ 2 := min_eq_right (sq_le_two_pow hw4)
        rw [hmin_eq, Nat.cast_pow, one_div_pow]
        calc (1 : ℝ) / (4 * (w : ℝ) ^ 2)
            = (1 / (w : ℝ) ^ 2) * (1 / 4) := by ring
          _ ≤ (1 / (w : ℝ) ^ 2) * (1 - 1 / (w : ℝ)) ^ w :=
            mul_le_mul_of_nonneg_left hq (by positivity)
      · have hw23 : w = 2 ∨ w = 3 := by omega
        rcases hw23 with rfl | rfl <;> norm_num
  · have hwm : w ≤ m := by omega
    have hq := quarter_le_one_sub_inv_pow hm
    have hsub : 1 - (1 - 1 / (m : ℝ)) = 1 / (m : ℝ) := by ring
    rw [hsub]
    by_cases hw3 : 3 ≤ w
    · have hswap : m ^ w ≤ w ^ m := pow_le_pow_swap hw3 hwm
      have hmin_eq : min (m ^ w) (w ^ m) = m ^ w := min_eq_left hswap
      rw [hmin_eq, Nat.cast_pow, one_div_pow]
      calc (1 : ℝ) / (4 * (m : ℝ) ^ w)
          = (1 / 4) * (1 / (m : ℝ) ^ w) := by ring
        _ ≤ (1 - 1 / (m : ℝ)) ^ m * (1 / (m : ℝ) ^ w) :=
          mul_le_mul_of_nonneg_right hq (by positivity)
    · obtain rfl : w = 2 := by omega
      by_cases hm4 : 4 ≤ m
      · have hmin_eq : min (m ^ 2) (2 ^ m) = m ^ 2 := min_eq_left (sq_le_two_pow hm4)
        rw [hmin_eq, Nat.cast_pow, one_div_pow]
        calc (1 : ℝ) / (4 * (m : ℝ) ^ 2)
            = (1 / 4) * (1 / (m : ℝ) ^ 2) := by ring
          _ ≤ (1 - 1 / (m : ℝ)) ^ m * (1 / (m : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hq (by positivity)
      · obtain rfl : m = 3 := by omega
        norm_num

/-- Numerical inequality for `w < m` (including `w = 1, 2`):
`ε ^ m * (1 - ε) ^ w ≥ 1 / (4 * m ^ w)`. -/
theorem randomSubcircuit_prob_ge_pow {m w : ℕ} (hm : 2 ≤ m) (hwm : w < m) :
    (1 : ℝ) / (4 * ((m ^ w : ℕ) : ℝ)) ≤
      (randomSubcircuitEps m w) ^ m * (1 - randomSubcircuitEps m w) ^ w := by
  have hnot : ¬ m ≤ w := by omega
  simp only [randomSubcircuitEps, hnot, ↓reduceIte]
  have hsub : 1 - (1 - 1 / (m : ℝ)) = 1 / (m : ℝ) := by ring
  rw [hsub, one_div_pow, Nat.cast_pow]
  have hq := quarter_le_one_sub_inv_pow hm
  calc (1 : ℝ) / (4 * (m : ℝ) ^ w)
      = (1 / 4) * (1 / (m : ℝ) ^ w) := by ring
    _ ≤ (1 - 1 / (m : ℝ)) ^ m * (1 / (m : ℝ) ^ w) :=
      mul_le_mul_of_nonneg_right hq (by positivity)

/-- Probability that a prime implicant `p` is produced by a random monotone `Y`-subcircuit of `C`
under the Bernoulli`(1 - ε)` distribution. -/
noncomputable def prodProb {n : ℕ} (C : DeMorganCircuit n 1) (ε : ℝ) (p : Finset (Fin n)) : ℝ :=
  ∑ Y ∈ Finset.univ.filter
      (fun Y : Finset (Fin n) =>
        Term.ofPos p ∈ MonotoneCircuit.producedTerms (monotoneSubcircuit C Y)),
    bernoulliWeight ε Y

theorem prodProb_eq {n : ℕ} (C : DeMorganCircuit n 1) (ε : ℝ) (p : Finset (Fin n)) :
    prodProb C ε p =
      ∑ Y ∈ Finset.univ.filter
          (fun Y : Finset (Fin n) =>
            Term.ofPos p ∈ MonotoneCircuit.producedTerms (monotoneSubcircuit C Y)),
        bernoulliWeight ε Y := by
  rfl

/-- Generic lower bound on `prodProb`: if `p ∈ PI(f)` has length `≤ m` and negation width `≤ w`
in `C`, then `prodProb C ε p ≥ ε ^ m * (1 - ε) ^ w`. -/
theorem prodProb_ge_pow {n : ℕ} {f : BooleanFunction n} (hf : Monotone f)
    {C : DeMorganCircuit n 1} (hC : C.ComputesBool f)
    {p : Finset (Fin n)} (hp : p ∈ primeImplicants f)
    {m w : ℕ} (hpm : p.card ≤ m) (hpw : C.piNegWidth p ≤ w)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ε ^ m * (1 - ε) ^ w ≤ prodProb C ε p := by
  obtain ⟨t, htC, ⟨hnz, hpos⟩, htc⟩ := C.exists_extension_piNegWidth hC hp
  have htnw : t.neg.card ≤ w := by
    change t.negCount ≤ w
    rw [htc]
    exact hpw
  have hsub_ev :
      Finset.univ.filter (fun Y : Finset (Fin n) => Disjoint p Y ∧ t.neg ⊆ Y) ⊆
      Finset.univ.filter (fun Y : Finset (Fin n) =>
        Term.ofPos p ∈ MonotoneCircuit.producedTerms (monotoneSubcircuit C Y)) := by
    intro Y hY
    rw [Finset.mem_filter] at hY ⊢
    exact ⟨Finset.mem_univ _,
      mem_producedTerms_monotoneSubcircuit_of_extension hf hC hp htC hpos hY.2.1 hY.2.2⟩
  have h1 : ε ^ p.card * (1 - ε) ^ t.neg.card ≤ prodProb C ε p := by
    rw [← sum_bernoulliWeight_disjoint_subset ε (hpos ▸ hnz)]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub_ev
      (fun Y _ _ => bernoulliWeight_nonneg hε0 hε1 Y)
  have h2 : ε ^ m ≤ ε ^ p.card := pow_le_pow_of_le_one hε0 hε1 hpm
  have h3 : (1 - ε) ^ w ≤ (1 - ε) ^ t.neg.card :=
    pow_le_pow_of_le_one (by linarith) (by linarith) htnw
  exact (mul_le_mul h2 h3 (by positivity) (by positivity)).trans h1

/-- Lemma 2.3 (sharp form for `m ≥ 2, w ≥ 2`): if `p ∈ PI(f)` has length at most `m` and
negation width at most `w` in `C`, then a random `(m, w)`-subcircuit produces `p` with
probability at least `1 / (4 * min (m ^ w) (w ^ m))`. -/
theorem lemma_2_3_min {n : ℕ} {f : BooleanFunction n} (hf : Monotone f)
    {C : DeMorganCircuit n 1} (hC : C.ComputesBool f)
    {m w : ℕ} (hm : 2 ≤ m) (hw : 2 ≤ w)
    {p : Finset (Fin n)} (hp : p ∈ primeImplicants f)
    (hpm : p.card ≤ m) (hpw : C.piNegWidth p ≤ w) :
    (1 : ℝ) / (4 * (min (m ^ w) (w ^ m) : ℕ)) ≤ prodProb C (randomSubcircuitEps m w) p :=
  (randomSubcircuit_prob_ge_min hm hw).trans
    (prodProb_ge_pow hf hC hp hpm hpw
      (randomSubcircuitEps_nonneg (by omega))
      (randomSubcircuitEps_le_one (by omega) (by omega)))

/-- Lemma 2.3 (exact paper statement): for `m ≥ 3` and `w ≥ 1`, if a prime implicant `p` of `f`
has length at most `m` and negation width at most `w` in `C`, then a random `(m, w)`-subcircuit
produces `p` with probability at least `1 / K`, where `K = 4 * m ^ w` for `w = 1, 2` and
`K = 4 * min (m ^ w) (w ^ m)` for `w ≥ 3`. -/
theorem lemma_2_3 {n : ℕ} {f : BooleanFunction n} (hf : Monotone f)
    {C : DeMorganCircuit n 1} (hC : C.ComputesBool f)
    {m w : ℕ} (hm : 3 ≤ m) (hw : 1 ≤ w)
    {p : Finset (Fin n)} (hp : p ∈ primeImplicants f)
    (hpm : p.card ≤ m) (hpw : C.piNegWidth p ≤ w) :
    (1 : ℝ) / (if w ≤ 2 then (4 * (m ^ w : ℕ) : ℝ)
               else (4 * (min (m ^ w) (w ^ m) : ℕ) : ℝ)) ≤
      prodProb C (randomSubcircuitEps m w) p := by
  split_ifs with hw2
  · exact (randomSubcircuit_prob_ge_pow (by omega) (by omega)).trans
      (prodProb_ge_pow hf hC hp hpm hpw
        (randomSubcircuitEps_nonneg (by omega))
        (randomSubcircuitEps_le_one (by omega) hw))
  · exact lemma_2_3_min hf hC (by omega) (by omega) hp hpm hpw

end Papers.lipics_stacs_2019_41

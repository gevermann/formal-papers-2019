module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mrinal Kumar, Rafael Oliveira, and
   Ramprasad Saptharishi, "Towards Optimal Depth Reductions for Syntactically Multilinear
   Circuits", lipics-icalp-2019-78, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2019.78. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.lipics_icalp_2019_78.BalancedTerms
public import Papers.lipics_icalp_2019_78.CircuitTransform
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# Balancing Syntactically Multi-`k`-ic Circuits (Section 5, Theorem 20)

This module compiles the rank-ordered balanced frontier decompositions from `BalancedTerms` into
an alternating `SPCircuit` satisfying `IsGateBalanced`, proving Theorem 20 both for fan-in-2
arithmetic circuits (`theorem_20_arithCircuit`) and for general unbounded fan-in `SPCircuit`s
(`theorem_20_spCircuit`).
-/

public section

namespace Papers.lipics_icalp_2019_78

open Cslib.Circuits Cslib.Circuits.Arithmetic

universe u

variable {K : Type u} {n g : ℕ}

/-! ### Incremental `SPCircuit` compiler for Theorem 20 -/

/-- State of the balanced `SPCircuit` being built gate-by-gate for a right-heavy program `p`. -/
private structure BalState [CommSemiring K] (p : Program (arithSignature K) n g) (B : ℕ)
    (done : List (BalNode g)) where
  size : ℕ
  prog : Program (sigmaPiSignature K) n size
  constOne : Fin size
  gateOf : ∀ N ∈ done, Fin size
  hpoly_one : prog.trace (sigmaPiInterpretationWith K MvPolynomial.C) MvPolynomial.X
      (.gate constOne) = 1
  hvar_one : prog.trace (spVarInterpretation K n) (fun i => Pi.single i 1) (.gate constOne) = 0
  hnonmul_one : ∀ r, (prog.lines constOne).op ≠ .mul r
  hpoly : ∀ N (h : N ∈ done),
      prog.trace (sigmaPiInterpretationWith K MvPolynomial.C) MvPolynomial.X
        (.gate (gateOf N h)) = balNodePoly p N
  hvar : ∀ N (h : N ∈ done),
      prog.trace (spVarInterpretation K n) (fun i => Pi.single i 1)
        (.gate (gateOf N h)) = balNodeVar p N
  hnonmul : ∀ N (h : N ∈ done), ∀ r, (prog.lines (gateOf N h)).op ≠ .mul r
  hbal : IsGateBalanced (⟨prog, fun _ => .gate constOne⟩ : SPCircuit K n) B
  hvar_le : ∀ j : Fin size,
      prog.trace (spVarInterpretation K n) (fun i => Pi.single i 1) (.gate j) = 0 ∨
      ∃ N : BalNode g, ∀ i : Fin n,
        prog.trace (spVarInterpretation K n) (fun i => Pi.single i 1) (.gate j) i ≤
          balNodeVar p N i
  hsize : size ≤ 1 + done.length * (B + 1)
  hedge : prog.cost (sigmaPiSignature K).Arity ≤ done.length * (6 * B + 2)

private theorem isNonMulWire_castSucc {size : ℕ}
    {prog : Program (sigmaPiSignature K) n size} {line : Line (sigmaPiSignature K) n size}
    {out₁ : Wire n size} {out₂ : Wire n (size + 1)} {w : Wire n size}
    (hw : IsNonMulWire (⟨prog, fun _ => out₁⟩ : SPCircuit K n) w) :
    IsNonMulWire (⟨prog.gate line, fun _ => out₂⟩ : SPCircuit K n) w.castSucc := by
  intro h r heq
  cases w with
  | input i => cases heq
  | gate k =>
    cases Wire.gate.inj heq
    rw [Program.lines_gate_castSucc, Line.mapWires_op]
    exact hw k r rfl

private theorem line_wires_of_eq_mapWires {size : ℕ}
    {l₁ : Line (sigmaPiSignature K) n (size + 1)} {l₂ : Line (sigmaPiSignature K) n size}
    (hl : l₁ = l₂.mapWires Wire.Renaming.castSucc)
    (a : Fin ((sigmaPiSignature K).Arity l₁.op)) :
    l₁.wires a =
      (l₂.wires (by rw [hl, Line.mapWires_op] at a; exact a)).castSucc := by
  subst hl
  rfl

private theorem lines_gate_last_wires {size : ℕ} (prog : Program (sigmaPiSignature K) n size)
    (line : Line (sigmaPiSignature K) n size)
    (a : Fin ((sigmaPiSignature K).Arity ((prog.gate line).lines (Fin.last size)).op)) :
    ((prog.gate line).lines (Fin.last size)).wires a =
      (line.wires (by rw [Program.lines_gate_last, Line.mapWires_op] at a; exact a)).castSucc :=
  line_wires_of_eq_mapWires (Program.lines_gate_last prog line) a

private theorem lines_gate_castSucc_wires {size : ℕ} (prog : Program (sigmaPiSignature K) n size)
    (line : Line (sigmaPiSignature K) n size) (k : Fin size)
    (a : Fin ((sigmaPiSignature K).Arity ((prog.gate line).lines k.castSucc).op)) :
    ((prog.gate line).lines k.castSucc).wires a =
      ((prog.lines k).wires
        (by rw [Program.lines_gate_castSucc, Line.mapWires_op] at a; exact a)).castSucc :=
  line_wires_of_eq_mapWires (Program.lines_gate_castSucc prog line k) a

/-- Append a single line to an `IsGateBalanced` program while preserving `IsGateBalanced`. -/
private theorem isGateBalanced_gate {B size : ℕ}
    {prog : Program (sigmaPiSignature K) n size} {line : Line (sigmaPiSignature K) n size}
    {out₁ : Wire n size}
    (hbal : IsGateBalanced (⟨prog, fun _ => out₁⟩ : SPCircuit K n) B)
    (hadd_le : ∀ m c, line.op = .add m c → m ≤ B)
    (hmul_le : ∀ m, line.op = .mul m → m ≤ 5)
    (hmul_children : ∀ m, line.op = .mul m →
      ∀ a, IsNonMulWire (⟨prog, fun _ => out₁⟩ : SPCircuit K n) (line.wires a))
    (hadd_bal : 2 ≤ varNorm ((prog.gate line).trace (spVarInterpretation K n)
        (fun i => Pi.single i 1) (.gate (Fin.last size))) →
      ∀ m c, line.op = .add m c →
        ∀ a : Fin ((sigmaPiSignature K).Arity line.op),
          (2 * varNorm (prog.trace (spVarInterpretation K n) (fun i => Pi.single i 1)
              (line.wires a)) ≤
            varNorm ((prog.gate line).trace (spVarInterpretation K n)
              (fun i => Pi.single i 1) (.gate (Fin.last size))) ∧
            IsNonMulWire (⟨prog, fun _ => out₁⟩ : SPCircuit K n) (line.wires a)) ∨
          ∃ (h : Fin size) (r : ℕ),
            line.wires a = .gate h ∧
            (prog.lines h).op = .mul r ∧
            ∀ b, 2 * varNorm (prog.trace (spVarInterpretation K n) (fun i => Pi.single i 1)
                ((prog.lines h).wires b)) ≤
              varNorm ((prog.gate line).trace (spVarInterpretation K n)
                (fun i => Pi.single i 1) (.gate (Fin.last size)))) :
    IsGateBalanced (⟨prog.gate line, fun _ => out₁.castSucc⟩ : SPCircuit K n) B := by
  let C₁ : SPCircuit K n := ⟨prog, fun _ => out₁⟩
  let C₂ : SPCircuit K n := ⟨prog.gate line, fun _ => out₁.castSucc⟩
  have hvar_cast : ∀ w : Wire n size, spCircuitWireVar C₂ w.castSucc = spCircuitWireVar C₁ w := by
    intro w
    rw [spCircuitWireVar_eq_trace, spCircuitWireVar_eq_trace]
    exact Program.trace_gate_castSucc prog line _ _ w
  refine ⟨isNonMulWire_castSucc hbal.1, fun k m c hop => ?_, fun k m hop => ?_,
    fun k m hop a => ?_, fun k hk m c hop a => ?_⟩
  · induction k using Fin.lastCases with
    | last =>
      rw [Program.lines_gate_last, Line.mapWires_op] at hop
      exact hadd_le m c hop
    | cast k =>
      rw [Program.lines_gate_castSucc, Line.mapWires_op] at hop
      exact hbal.2.1 k m c hop
  · induction k using Fin.lastCases with
    | last =>
      rw [Program.lines_gate_last, Line.mapWires_op] at hop
      exact hmul_le m hop
    | cast k =>
      rw [Program.lines_gate_castSucc, Line.mapWires_op] at hop
      exact hbal.2.2.1 k m hop
  · induction k using Fin.lastCases with
    | last =>
      rw [Program.lines_gate_last, Line.mapWires_op] at hop
      rw [lines_gate_last_wires prog line a]
      exact isNonMulWire_castSucc (hmul_children m hop _)
    | cast k =>
      rw [Program.lines_gate_castSucc, Line.mapWires_op] at hop
      rw [lines_gate_castSucc_wires prog line k a]
      exact isNonMulWire_castSucc (hbal.2.2.2.1 k m hop _)
  · induction k using Fin.lastCases with
    | last =>
      rw [Program.lines_gate_last, Line.mapWires_op] at hop
      have hk' : 2 ≤ varNorm ((prog.gate line).trace (spVarInterpretation K n)
          (fun i => Pi.single i 1) (.gate (Fin.last size))) := by
        rwa [spCircuitWireVar_eq_trace] at hk
      rw [lines_gate_last_wires prog line a]
      rcases hadd_bal hk' m c hop _ with ⟨hle, hnm⟩ | ⟨h, r, hwa, hop_h, hchild⟩
      · left
        refine ⟨?_, isNonMulWire_castSucc hnm⟩
        rw [hvar_cast, spCircuitWireVar_eq_trace, spCircuitWireVar_eq_trace]
        exact hle
      · right
        refine ⟨h.castSucc, r, ?_, ?_, fun b => ?_⟩
        · rw [hwa]; rfl
        · rw [Program.lines_gate_castSucc, Line.mapWires_op]; exact hop_h
        · rw [lines_gate_castSucc_wires prog line h b, hvar_cast, spCircuitWireVar_eq_trace,
            spCircuitWireVar_eq_trace]
          exact hchild _
    | cast k =>
      rw [Program.lines_gate_castSucc, Line.mapWires_op] at hop
      have hk1 : 2 ≤ varNorm (spCircuitWireVar C₁ (.gate k)) := by
        simpa [← hvar_cast (.gate k)] using hk
      rw [lines_gate_castSucc_wires prog line k a]
      rcases hbal.2.2.2.2 k hk1 m c hop _ with ⟨hle, hnm⟩ | ⟨h, r, hwa, hop_h, hchild⟩
      · left
        refine ⟨?_, isNonMulWire_castSucc hnm⟩
        rw [hvar_cast,
          show (.gate k.castSucc : Wire n (size + 1)) = Wire.castSucc (.gate k) from rfl,
          hvar_cast]
        exact hle
      · right
        refine ⟨h.castSucc, r, ?_, ?_, fun b => ?_⟩
        · rw [hwa]; rfl
        · rw [Program.lines_gate_castSucc, Line.mapWires_op]; exact hop_h
        · rw [lines_gate_castSucc_wires prog line h b, hvar_cast,
            show (.gate k.castSucc : Wire n (size + 1)) = Wire.castSucc (.gate k) from rfl,
            hvar_cast]
          exact hchild _

/-- Append a batch of product gates (one per factor list in `terms`) to a balanced program `prog`,
preserving all prior gates, `IsGateBalanced`, and the degree-vector invariants. -/
private theorem append_mul_gates [CommSemiring K] {B size : ℕ}
    (p : Program (arithSignature K) n g) (N : BalNode g)
    (prog : Program (sigmaPiSignature K) n size) (out : Fin size)
    (hbal : IsGateBalanced (⟨prog, fun _ => .gate out⟩ : SPCircuit K n) B)
    (hvar_le : ∀ j : Fin size,
      prog.trace (spVarInterpretation K n) (fun i => Pi.single i 1) (.gate j) = 0 ∨
      ∃ N' : BalNode g, ∀ i : Fin n,
        prog.trace (spVarInterpretation K n) (fun i => Pi.single i 1) (.gate j) i ≤
          balNodeVar p N' i)
    (terms : List (List (Wire n size)))
    (hlen : ∀ fs ∈ terms, fs.length ≤ 5)
    (hnm : ∀ fs ∈ terms, ∀ w ∈ fs, IsNonMulWire (⟨prog, fun _ => .gate out⟩ : SPCircuit K n) w)
    (hsmall : ∀ fs ∈ terms, ∀ w ∈ fs,
      2 * varNorm (prog.trace (spVarInterpretation K n) (fun i => Pi.single i 1) w) ≤
        varNorm (balNodeVar p N))
    (hsum_le : ∀ fs ∈ terms, ∀ i : Fin n,
      (fs.map fun w => prog.trace (spVarInterpretation K n) (fun i => Pi.single i 1) w i).sum ≤
        balNodeVar p N i) :
    ∃ (prog' : Program (sigmaPiSignature K) n (size + terms.length))
      (mulGates : Fin terms.length → Fin (size + terms.length)),
      (∀ w : Wire n size,
        prog'.trace (sigmaPiInterpretationWith K MvPolynomial.C) MvPolynomial.X
          (wireCastLE (Nat.le_add_right size terms.length) w) =
        prog.trace (sigmaPiInterpretationWith K MvPolynomial.C) MvPolynomial.X w) ∧
      (∀ w : Wire n size,
        prog'.trace (spVarInterpretation K n) (fun i => Pi.single i 1)
          (wireCastLE (Nat.le_add_right size terms.length) w) =
        prog.trace (spVarInterpretation K n) (fun i => Pi.single i 1) w) ∧
      (∀ k : Fin size, ∀ r, (prog.lines k).op ≠ .mul r →
        (prog'.lines (k.castAdd terms.length)).op ≠ .mul r) ∧
      IsGateBalanced (⟨prog', fun _ => .gate (out.castAdd terms.length)⟩ : SPCircuit K n) B ∧
      (∀ j : Fin (size + terms.length),
        prog'.trace (spVarInterpretation K n) (fun i => Pi.single i 1) (.gate j) = 0 ∨
        ∃ N' : BalNode g, ∀ i : Fin n,
          prog'.trace (spVarInterpretation K n) (fun i => Pi.single i 1) (.gate j) i ≤
            balNodeVar p N' i) ∧
      (∀ a : Fin terms.length,
        (prog'.lines (mulGates a)).op = .mul terms[a.1].length ∧
        (∀ b : Fin ((sigmaPiSignature K).Arity (prog'.lines (mulGates a)).op),
          2 * varNorm (prog'.trace (spVarInterpretation K n) (fun i => Pi.single i 1)
            ((prog'.lines (mulGates a)).wires b)) ≤ varNorm (balNodeVar p N)) ∧
        prog'.trace (sigmaPiInterpretationWith K MvPolynomial.C) MvPolynomial.X
          (.gate (mulGates a)) =
          (terms[a.1].map (prog.trace (sigmaPiInterpretationWith K MvPolynomial.C)
            MvPolynomial.X)).prod ∧
        ∀ i : Fin n,
          prog'.trace (spVarInterpretation K n) (fun i => Pi.single i 1)
            (.gate (mulGates a)) i =
          (terms[a.1].map fun w =>
            prog.trace (spVarInterpretation K n) (fun i => Pi.single i 1) w i).sum) ∧
      prog'.cost (sigmaPiSignature K).Arity ≤ prog.cost (sigmaPiSignature K).Arity +
        5 * terms.length := by
  induction terms with
  | nil =>
    have hcast0 : ∀ w : Wire n size, wireCastLE (Nat.le_add_right size 0) w = w := fun w => by
      cases w with
      | input i => rfl
      | gate k => exact congrArg Wire.gate (Fin.ext rfl)
    refine ⟨prog, Fin.elim0, fun w => by rw [hcast0], fun w => by rw [hcast0],
      fun _ _ h => h, hbal, hvar_le, fun a => a.elim0, by simp⟩
  | cons fs rest ih =>
    obtain ⟨prog₁, mulGates₁, hpoly₁, hvar₁, hnm₁, hbal₁, hvar_le₁, hmul₁, hcost₁⟩ :=
      ih (fun f hf => hlen f (List.mem_cons_of_mem _ hf))
        (fun f hf => hnm f (List.mem_cons_of_mem _ hf))
        (fun f hf => hsmall f (List.mem_cons_of_mem _ hf))
        (fun f hf => hsum_le f (List.mem_cons_of_mem _ hf))
    let line : Line (sigmaPiSignature K) n (size + rest.length) :=
      ⟨.mul fs.length, fun b => wireCastLE (Nat.le_add_right size rest.length) fs[b.1]⟩
    let prog₂ : Program (sigmaPiSignature K) n (size + rest.length + 1) := prog₁.gate line
    let mulGates₂ : Fin (rest.length + 1) → Fin (size + rest.length + 1) :=
      Fin.cases (Fin.last (size + rest.length)) (fun a => (mulGates₁ a).castSucc)
    have hnm_fs : ∀ b : Fin fs.length,
        IsNonMulWire (⟨prog₁, fun _ => .gate (out.castAdd rest.length)⟩ : SPCircuit K n)
          (wireCastLE (Nat.le_add_right size rest.length) fs[b.1]) := by
      intro b
      have haux : ∀ w : Wire n size, w ∈ fs →
          IsNonMulWire (⟨prog₁, fun _ => .gate (out.castAdd rest.length)⟩ : SPCircuit K n)
            (wireCastLE (Nat.le_add_right size rest.length) w) := by
        intro w hw h r heq
        cases w with
        | input i => cases heq
        | gate k =>
          rw [wireCastLE_gate] at heq
          cases Wire.gate.inj heq
          exact hnm₁ k r (hnm fs (List.mem_cons_self) (.gate k) hw k r rfl)
      exact haux fs[b.1] (List.getElem_mem b.isLt)
    have hbal₂ : IsGateBalanced
        (⟨prog₂, fun _ => .gate (out.castAdd (rest.length + 1))⟩ : SPCircuit K n) B :=
      isGateBalanced_gate (line := line) hbal₁
        (fun _ _ h => by cases h)
        (fun m h => by cases h; exact hlen fs (List.mem_cons_self))
        (fun m h a => by cases h; exact hnm_fs a)
        (fun _ _ _ h => by cases h)
    have hlast_poly : prog₂.trace (sigmaPiInterpretationWith K MvPolynomial.C) MvPolynomial.X
        (.gate (Fin.last (size + rest.length))) =
        (fs.map (prog.trace (sigmaPiInterpretationWith K MvPolynomial.C) MvPolynomial.X)).prod := by
      rw [Program.trace_gate_last]
      dsimp only [line]
      rw [sigmaPiInterpretationWith_mul]
      have hcongr : (∏ j : Fin fs.length, prog₁.trace (sigmaPiInterpretationWith K MvPolynomial.C)
          MvPolynomial.X (wireCastLE (Nat.le_add_right size rest.length) fs[j.1])) =
          ∏ j : Fin fs.length, prog.trace (sigmaPiInterpretationWith K MvPolynomial.C)
            MvPolynomial.X fs[j.1] :=
        Finset.prod_congr rfl fun j _ => hpoly₁ fs[j.1]
      rw [hcongr, Fin.prod_univ_def]
      congr 1
      refine List.ext_getElem (by simp) fun i h₁ h₂ => by simp
    have hlast_var : ∀ i : Fin n,
        prog₂.trace (spVarInterpretation K n) (fun i => Pi.single i 1)
          (.gate (Fin.last (size + rest.length))) i =
        (fs.map fun w =>
          prog.trace (spVarInterpretation K n) (fun i => Pi.single i 1) w i).sum := by
      intro i
      rw [Program.trace_gate_last]
      dsimp only [line]
      rw [spVarInterpretation_mul]
      have hcongr : (∑ j : Fin fs.length, prog₁.trace (spVarInterpretation K n)
          (fun i => Pi.single i 1) (wireCastLE (Nat.le_add_right size rest.length) fs[j.1]) i) =
          ∑ j : Fin fs.length, prog.trace (spVarInterpretation K n)
            (fun i => Pi.single i 1) fs[j.1] i :=
        Finset.sum_congr rfl fun j _ => congrFun (hvar₁ fs[j.1]) i
      rw [hcongr, Fin.sum_univ_def]
      congr 1
      refine List.ext_getElem (by simp) fun j h₁ h₂ => by simp
    refine ⟨prog₂, mulGates₂, ?_, ?_, ?_, hbal₂, ?_, ?_, ?_⟩
    · intro w
      have hcast : wireCastLE (Nat.le_add_right size (rest.length + 1)) w =
          (wireCastLE (Nat.le_add_right size rest.length) w).castSucc := by
        cases w with
        | input i => rfl
        | gate k => exact congrArg Wire.gate (Fin.ext rfl)
      rw [hcast, Program.trace_gate_castSucc, hpoly₁]
    · intro w
      have hcast : wireCastLE (Nat.le_add_right size (rest.length + 1)) w =
          (wireCastLE (Nat.le_add_right size rest.length) w).castSucc := by
        cases w with
        | input i => rfl
        | gate k => exact congrArg Wire.gate (Fin.ext rfl)
      rw [hcast, Program.trace_gate_castSucc, hvar₁]
    · intro k r hne
      have hcast : k.castAdd (rest.length + 1) = (k.castAdd rest.length).castSucc := Fin.ext rfl
      change (prog₂.lines (k.castAdd (rest.length + 1))).op ≠ .mul r
      rw [hcast, Program.lines_gate_castSucc, Line.mapWires_op]
      exact hnm₁ k r hne
    · intro j
      induction j using Fin.lastCases with
      | last =>
        right
        refine ⟨N, fun i => ?_⟩
        change prog₂.trace (spVarInterpretation K n) (fun i => Pi.single i 1)
          (.gate (Fin.last (size + rest.length))) i ≤ _
        rw [hlast_var i]
        exact hsum_le fs (List.mem_cons_self) i
      | cast j =>
        change prog₂.trace (spVarInterpretation K n) (fun i => Pi.single i 1)
            (Wire.castSucc (.gate j)) = 0 ∨
          ∃ N, ∀ i, prog₂.trace (spVarInterpretation K n) (fun i => Pi.single i 1)
            (Wire.castSucc (.gate j)) i ≤ balNodeVar p N i
        dsimp only [prog₂]
        simp only [Program.trace_gate_castSucc]
        exact hvar_le₁ j
    · intro a
      refine Fin.cases ?_ (fun a' => ?_) a
      · refine ⟨by simp [mulGates₂, prog₂, line], fun b => ?_, hlast_poly, hlast_var⟩
        change 2 * varNorm (prog₂.trace (spVarInterpretation K n) (fun i => Pi.single i 1)
          ((prog₂.lines (Fin.last (size + rest.length))).wires b)) ≤ _
        rw [lines_gate_last_wires prog₁ line b, Program.trace_gate_castSucc]
        dsimp only [line]
        rw [hvar₁]
        exact hsmall fs (List.mem_cons_self) _ (List.getElem_mem _)
      · obtain ⟨hop', hch', hpo', hva'⟩ := hmul₁ a'
        refine ⟨?_, fun b => ?_, ?_, fun i => ?_⟩
        · simpa [mulGates₂, prog₂] using hop'
        · change 2 * varNorm (prog₂.trace (spVarInterpretation K n) (fun i => Pi.single i 1)
            ((prog₂.lines (mulGates₁ a').castSucc).wires b)) ≤ _
          rw [lines_gate_castSucc_wires prog₁ line (mulGates₁ a') b, Program.trace_gate_castSucc]
          exact hch' _
        · change prog₂.trace (sigmaPiInterpretationWith K MvPolynomial.C) MvPolynomial.X
            (Wire.castSucc (.gate (mulGates₁ a'))) = _
          rw [Program.trace_gate_castSucc]
          exact hpo'
        · change prog₂.trace (spVarInterpretation K n) (fun i => Pi.single i 1)
            (Wire.castSucc (.gate (mulGates₁ a'))) i = _
          rw [Program.trace_gate_castSucc]
          exact hva' i
    · change (prog₁.gate line).cost (sigmaPiSignature K).Arity ≤ _
      rw [Program.cost_gate]
      have hlen_fs := hlen fs (List.mem_cons_self)
      have hcost_eq : (sigmaPiSignature K).Arity line.op = fs.length := rfl
      rw [hcost_eq, List.length_cons]
      nlinarith

/-- Extend a `BalState` by one new virtual node `N`, assuming all nodes of strictly smaller
`balNodeRank` already appear in `done`. -/
private theorem extend_balState [CommSemiring K] {p : Program (arithSignature K) n g}
    (hrh : IsRightHeavy p) {B : ℕ} (hB : 3 * g ^ 2 + 3 * g + 2 ≤ B)
    {done : List (BalNode g)} (S : BalState p B done) (N : BalNode g)
    (hdeps : ∀ N' : BalNode g, balNodeRank p N' < balNodeRank p N → N' ∈ done) :
    Nonempty (BalState p B (N :: done)) := by
  classical
  have hsupp_N : ∀ m ∈ (balNodePoly p N).support, ∀ i : Fin n, m i ≤ balNodeVar p N i := by
    cases N with
    | inl k =>
      intro m hm i
      exact mem_support_wirePoly_le_wireVar p (.gate k) hm i
    | inr kj =>
      intro m hm i
      exact mem_support_gateQuotient_le_quotientVar p (.gate kj.1) (.gate kj.2) hm i
  by_cases h0 : varNorm (balNodeVar p N) = 0
  · -- Base case `|Var(N)| = 0`: emit a single constant gate.
    have hpoly_c := poly_eq_const_of_varNorm_eq_zero h0 hsupp_N
    have hvar0 : balNodeVar p N = 0 := varNorm_eq_zero_iff.mp h0
    let line : Line (sigmaPiSignature K) n S.size := ⟨.const ((balNodePoly p N).coeff 0), Fin.elim0⟩
    have hbal' : IsGateBalanced (⟨S.prog.gate line, fun _ => .gate S.constOne.castSucc⟩ :
        SPCircuit K n) B :=
      isGateBalanced_gate S.hbal (fun _ _ h => by cases h) (fun _ h => by cases h)
        (fun _ h => by cases h) (fun _ _ _ h => by cases h)
    refine ⟨⟨S.size + 1, S.prog.gate line, S.constOne.castSucc,
      fun M hM => if hMN : M = N then Fin.last S.size
        else (S.gateOf M ((List.mem_cons.mp hM).resolve_left hMN)).castSucc,
      ?_, ?_, ?_, ?_, ?_, ?_, hbal', ?_, ?_, ?_⟩⟩
    · rw [show (.gate S.constOne.castSucc : Wire n (S.size + 1)) =
        Wire.castSucc (.gate S.constOne) from rfl, Program.trace_gate_castSucc]
      exact S.hpoly_one
    · rw [show (.gate S.constOne.castSucc : Wire n (S.size + 1)) =
        Wire.castSucc (.gate S.constOne) from rfl, Program.trace_gate_castSucc]
      exact S.hvar_one
    · intro r; rw [Program.lines_gate_castSucc, Line.mapWires_op]; exact S.hnonmul_one r
    · intro M hM
      split_ifs with hMN
      · subst hMN; rw [Program.trace_gate_last]; exact hpoly_c.symm
      · rw [show (.gate (S.gateOf M _).castSucc : Wire n (S.size + 1)) =
          Wire.castSucc (.gate (S.gateOf M _)) from rfl, Program.trace_gate_castSucc]
        exact S.hpoly M _
    · intro M hM
      split_ifs with hMN
      · subst hMN; rw [Program.trace_gate_last]; simp [line, hvar0]
      · rw [show (.gate (S.gateOf M _).castSucc : Wire n (S.size + 1)) =
          Wire.castSucc (.gate (S.gateOf M _)) from rfl, Program.trace_gate_castSucc]
        exact S.hvar M _
    · intro M hM r
      split_ifs with hMN
      · rw [Program.lines_gate_last, Line.mapWires_op]; intro h; cases h
      · rw [Program.lines_gate_castSucc, Line.mapWires_op]; exact S.hnonmul M _ r
    · intro j
      induction j using Fin.lastCases with
      | last => left; rw [Program.trace_gate_last]; simp [line]
      | cast j =>
        change (S.prog.gate line).trace (spVarInterpretation K n) (fun i => Pi.single i 1)
            (Wire.castSucc (.gate j)) = 0 ∨
          ∃ N', ∀ i, (S.prog.gate line).trace (spVarInterpretation K n) (fun i => Pi.single i 1)
            (Wire.castSucc (.gate j)) i ≤ balNodeVar p N' i
        simp only [Program.trace_gate_castSucc]
        exact S.hvar_le j
    · simp only [List.length_cons]; have := S.hsize; nlinarith
    · rw [Program.cost_gate]
      have hcost_eq : (sigmaPiSignature K).Arity line.op = 0 := rfl
      rw [hcost_eq, List.length_cons]
      have := S.hedge
      nlinarith
  · by_cases h1 : varNorm (balNodeVar p N) = 1
    · -- Base case `|Var(N)| = 1`: emit one affine sum gate of fan-in 2 (zero product gates).
      obtain ⟨i₀, hi₀⟩ := exists_single_of_varNorm_eq_one h1
      have hpoly_aff := poly_eq_affine_of_varNorm_eq_one (i₀ := i₀) (hi₀ ▸ hsupp_N)
      let c₀ := (balNodePoly p N).coeff 0
      let c₁ := (balNodePoly p N).coeff (Finsupp.single i₀ 1)
      let line : Line (sigmaPiSignature K) n S.size :=
        ⟨.add 2 ![c₀, c₁], ![.gate S.constOne, .input i₀]⟩
      have hlast_var : (S.prog.gate line).trace (spVarInterpretation K n)
          (fun i => Pi.single i 1) (.gate (Fin.last S.size)) = balNodeVar p N := by
        funext i
        rw [Program.trace_gate_last, spVarInterpretation_add, hi₀]
        apply le_antisymm
        · refine Finset.sup_le fun j _ => ?_
          fin_cases j
          · simp [line, S.hvar_one]
          · simp [line]
        · exact le_trans (by simp [line])
            (Finset.le_sup (f := fun j : Fin 2 =>
              S.prog.trace (spVarInterpretation K n) (fun x => Pi.single x 1)
                (line.wires j) i) (Finset.mem_univ (1 : Fin 2)))
      have hbal' : IsGateBalanced (⟨S.prog.gate line, fun _ => .gate S.constOne.castSucc⟩ :
          SPCircuit K n) B :=
        isGateBalanced_gate S.hbal
          (fun m _ hop => by cases hop; omega)
          (fun _ h => by cases h)
          (fun _ h => by cases h)
          (fun hk => by rw [hlast_var, h1] at hk; omega)
      refine ⟨⟨S.size + 1, S.prog.gate line, S.constOne.castSucc,
        fun M hM => if hMN : M = N then Fin.last S.size
          else (S.gateOf M ((List.mem_cons.mp hM).resolve_left hMN)).castSucc,
        ?_, ?_, ?_, ?_, ?_, ?_, hbal', ?_, ?_, ?_⟩⟩
      · rw [show (.gate S.constOne.castSucc : Wire n (S.size + 1)) =
          Wire.castSucc (.gate S.constOne) from rfl, Program.trace_gate_castSucc]
        exact S.hpoly_one
      · rw [show (.gate S.constOne.castSucc : Wire n (S.size + 1)) =
          Wire.castSucc (.gate S.constOne) from rfl, Program.trace_gate_castSucc]
        exact S.hvar_one
      · intro r; rw [Program.lines_gate_castSucc, Line.mapWires_op]; exact S.hnonmul_one r
      · intro M hM
        split_ifs with hMN
        · subst hMN
          rw [Program.trace_gate_last]
          dsimp only [line]
          rw [sigmaPiInterpretationWith_add, Fin.sum_univ_two]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            S.hpoly_one, mul_one, Program.trace_input]
          exact hpoly_aff.symm
        · rw [show (.gate (S.gateOf M _).castSucc : Wire n (S.size + 1)) =
            Wire.castSucc (.gate (S.gateOf M _)) from rfl, Program.trace_gate_castSucc]
          exact S.hpoly M _
      · intro M hM
        split_ifs with hMN
        · subst hMN; exact hlast_var
        · rw [show (.gate (S.gateOf M _).castSucc : Wire n (S.size + 1)) =
            Wire.castSucc (.gate (S.gateOf M _)) from rfl, Program.trace_gate_castSucc]
          exact S.hvar M _
      · intro M hM r
        split_ifs with hMN
        · rw [Program.lines_gate_last, Line.mapWires_op]; intro h; cases h
        · rw [Program.lines_gate_castSucc, Line.mapWires_op]; exact S.hnonmul M _ r
      · intro j
        induction j using Fin.lastCases with
        | last => right; exact ⟨N, fun i => by rw [hlast_var]⟩
        | cast j =>
          change (S.prog.gate line).trace (spVarInterpretation K n) (fun i => Pi.single i 1)
              (Wire.castSucc (.gate j)) = 0 ∨
            ∃ N', ∀ i, (S.prog.gate line).trace (spVarInterpretation K n) (fun i => Pi.single i 1)
              (Wire.castSucc (.gate j)) i ≤ balNodeVar p N' i
          simp only [Program.trace_gate_castSucc]
          exact S.hvar_le j
      · simp only [List.length_cons]; have := S.hsize; nlinarith
      · rw [Program.cost_gate]
        have hcost_eq : (sigmaPiSignature K).Arity line.op = 2 := rfl
        rw [hcost_eq, List.length_cons]
        have := S.hedge
        nlinarith
    · -- Inductive case `|Var(N)| ≥ 2`: emit frontier product gates + 1 sum gate.
      have hge2 : 2 ≤ varNorm (balNodeVar p N) := by omega
      have hterms : ∃ terms : List (List (BalRef n g)),
          terms.length ≤ B ∧
          balNodePoly p N = (terms.map fun fs => (fs.map (balRefPoly p)).prod).sum ∧
          (∀ fs ∈ terms,
            fs.length ≤ 5 ∧
            (∀ i : Fin n, (fs.map fun r => balRefVar p r i).sum ≤ balNodeVar p N i) ∧
            (∀ r ∈ fs, 2 * varNorm (balRefVar p r) ≤ varNorm (balNodeVar p N))) ∧
          (∀ i : Fin n, ∃ fs ∈ terms, balNodeVar p N i ≤
            (fs.map fun r => balRefVar p r i).sum) := by
        cases N with
        | inl k =>
          obtain ⟨ts, hlen, hpo, hpr, hsu⟩ := exists_wire_balanced_terms p hrh k hge2
          exact ⟨ts, by nlinarith, hpo, fun fs hfs =>
            let ⟨hl, hv, hs⟩ := hpr fs hfs; ⟨by omega, hv, hs⟩, hsu⟩
        | inr kj =>
          obtain ⟨ts, hlen, hpo, hpr, hsu⟩ := exists_quotient_balanced_terms p hrh kj.1 kj.2 hge2
          exact ⟨ts, by omega, hpo, hpr, hsu⟩
      obtain ⟨terms, hterms_len, hterms_poly, hterms_props, hterms_sup⟩ := hterms
      let resolveRef : BalRef n g → Wire n S.size := fun r =>
        match r with
        | .inl i => .input i
        | .inr N' =>
          if hmem : N' ∈ done then .gate (S.gateOf N' hmem)
          else .gate S.constOne
      have hresolve_ok : ∀ r : BalRef n g,
          2 * varNorm (balRefVar p r) ≤ varNorm (balNodeVar p N) →
          S.prog.trace (sigmaPiInterpretationWith K MvPolynomial.C) MvPolynomial.X (resolveRef r) =
            balRefPoly p r ∧
          S.prog.trace (spVarInterpretation K n) (fun i => Pi.single i 1) (resolveRef r) =
            balRefVar p r ∧
          IsNonMulWire (⟨S.prog, fun _ => .gate S.constOne⟩ : SPCircuit K n) (resolveRef r) := by
        intro r hr
        cases r with
        | inl i =>
          refine ⟨rfl, rfl, fun h _ heq => by cases heq⟩
        | inr N' =>
          have hlt : balNodeRank p N' < balNodeRank p N :=
            balNodeRank_lt_of_two_mul_le p hge2 hr
          have hmem : N' ∈ done := hdeps N' hlt
          simp only [resolveRef, hmem, ↓reduceDIte]
          refine ⟨S.hpoly N' hmem, S.hvar N' hmem, fun h r' heq => ?_⟩
          cases Wire.gate.inj heq
          exact S.hnonmul N' hmem r'
      let wireTerms : List (List (Wire n S.size)) := terms.map (List.map resolveRef)
      obtain ⟨prog₁, mulGates, hpoly₁, hvar₁, hnm₁, hbal₁, hvar_le₁, hmul₁, hcost₁⟩ :=
        append_mul_gates p N S.prog S.constOne S.hbal S.hvar_le wireTerms
          (fun fs hfs => by
            obtain ⟨fs₀, hfs₀, rfl⟩ := List.mem_map.mp hfs
            simpa using (hterms_props fs₀ hfs₀).1)
          (fun fs hfs w hw => by
            obtain ⟨fs₀, hfs₀, rfl⟩ := List.mem_map.mp hfs
            obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hw
            exact (hresolve_ok r ((hterms_props fs₀ hfs₀).2.2 r hr)).2.2)
          (fun fs hfs w hw => by
            obtain ⟨fs₀, hfs₀, rfl⟩ := List.mem_map.mp hfs
            obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hw
            have hok := hresolve_ok r ((hterms_props fs₀ hfs₀).2.2 r hr)
            rw [hok.2.1]
            exact (hterms_props fs₀ hfs₀).2.2 r hr)
          (fun fs hfs i => by
            obtain ⟨fs₀, hfs₀, rfl⟩ := List.mem_map.mp hfs
            rw [List.map_map]
            have hcongr : (fs₀.map fun r => S.prog.trace (spVarInterpretation K n)
                (fun i => Pi.single i 1) (resolveRef r) i) =
                fs₀.map fun r => balRefVar p r i :=
              List.map_congr_left fun r hr =>
                congrFun (hresolve_ok r ((hterms_props fs₀ hfs₀).2.2 r hr)).2.1 i
            change (fs₀.map fun r => S.prog.trace (spVarInterpretation K n)
                (fun i => Pi.single i 1) (resolveRef r) i).sum ≤ _
            rw [hcongr]
            exact (hterms_props fs₀ hfs₀).2.1 i)
      let addLine : Line (sigmaPiSignature K) n (S.size + wireTerms.length) :=
        ⟨.add wireTerms.length (fun _ => 1), fun a => .gate (mulGates a)⟩
      let prog₂ := prog₁.gate addLine
      have hlast_poly : prog₂.trace (sigmaPiInterpretationWith K MvPolynomial.C) MvPolynomial.X
          (.gate (Fin.last (S.size + wireTerms.length))) = balNodePoly p N := by
        rw [Program.trace_gate_last]
        dsimp only [addLine]
        rw [sigmaPiInterpretationWith_add]
        simp only [map_one, one_mul]
        rw [Fin.sum_univ_def, hterms_poly]
        have hlen_eq : wireTerms.length = terms.length := List.length_map _
        have hlist : (List.finRange wireTerms.length).map (fun a =>
            prog₁.trace (sigmaPiInterpretationWith K MvPolynomial.C) MvPolynomial.X
              (.gate (mulGates a))) =
            terms.map fun fs => (fs.map (balRefPoly p)).prod := by
          refine List.ext_getElem (by simp [wireTerms]) fun a h₁ h₂ => ?_
          simp only [List.getElem_map, List.getElem_finRange]
          have ha_lt : a < terms.length := by simpa using h₂
          have hm := (hmul₁ (Fin.cast (by simp [wireTerms]) ⟨a, h₁⟩)).2.2.1
          change prog₁.trace (sigmaPiInterpretationWith K MvPolynomial.C) MvPolynomial.X
            (.gate (mulGates (Fin.cast (by simp [wireTerms]) ⟨a, h₁⟩))) = _
          rw [hm]
          have hwt : wireTerms[a]'(by simpa [wireTerms] using h₂) =
              terms[a].map resolveRef := by simp [wireTerms]
          change (wireTerms[a]'(by simpa [wireTerms] using h₂) |>.map _).prod = _
          rw [hwt, List.map_map]
          congr 1
          refine List.map_congr_left fun r hr => ?_
          exact (hresolve_ok r ((hterms_props terms[a] (List.getElem_mem _)).2.2 r hr)).1
        rw [hlist]
      have hlast_var : prog₂.trace (spVarInterpretation K n) (fun i => Pi.single i 1)
          (.gate (Fin.last (S.size + wireTerms.length))) = balNodeVar p N := by
        funext i
        rw [Program.trace_gate_last]
        dsimp only [addLine]
        rw [spVarInterpretation_add]
        apply le_antisymm
        · refine Finset.sup_le fun a _ => ?_
          have hm := (hmul₁ a).2.2.2 i
          rw [hm]
          have ha_lt : a.1 < terms.length := by simpa [wireTerms] using a.isLt
          have hwt : wireTerms[a.1] = terms[a.1].map resolveRef := by simp [wireTerms]
          rw [hwt, List.map_map]
          have hcongr : (terms[a.1].map fun r => S.prog.trace (spVarInterpretation K n)
              (fun x => Pi.single x 1) (resolveRef r) i) =
              terms[a.1].map fun r => balRefVar p r i :=
            List.map_congr_left fun r hr =>
              congrFun
                (hresolve_ok r ((hterms_props terms[a.1] (List.getElem_mem _)).2.2 r hr)).2.1 i
          change (terms[a.1].map fun r => S.prog.trace (spVarInterpretation K n)
              (fun x => Pi.single x 1) (resolveRef r) i).sum ≤ _
          rw [hcongr]
          exact (hterms_props terms[a.1] (List.getElem_mem _)).2.1 i
        · obtain ⟨fs₀, hfs₀, hge⟩ := hterms_sup i
          obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hfs₀
          let a : Fin wireTerms.length := ⟨idx, by simpa [wireTerms] using hidx⟩
          refine hge.trans ?_
          have hle_sup := Finset.le_sup (f := fun a' : Fin wireTerms.length =>
            prog₁.trace (spVarInterpretation K n) (fun x => Pi.single x 1)
              (.gate (mulGates a')) i) (Finset.mem_univ a)
          refine le_trans ?_ hle_sup
          rw [(hmul₁ a).2.2.2 i]
          have hwt : wireTerms[a.1] = terms[idx].map resolveRef := by simp [wireTerms, a]
          rw [hwt, List.map_map]
          have hcongr : (terms[idx].map fun r => S.prog.trace (spVarInterpretation K n)
              (fun x => Pi.single x 1) (resolveRef r) i) =
              terms[idx].map fun r => balRefVar p r i :=
            List.map_congr_left fun r hr =>
              congrFun
                (hresolve_ok r ((hterms_props terms[idx] (List.getElem_mem _)).2.2 r hr)).2.1 i
          change _ ≤ (terms[idx].map fun r => S.prog.trace (spVarInterpretation K n)
              (fun x => Pi.single x 1) (resolveRef r) i).sum
          rw [hcongr]
      have hbal₂ : IsGateBalanced
          (⟨prog₂, fun _ => .gate (S.constOne.castAdd wireTerms.length).castSucc⟩ :
            SPCircuit K n) B :=
        isGateBalanced_gate hbal₁
          (fun m _ hop => by cases hop; simpa [wireTerms] using hterms_len)
          (fun _ h => by cases h)
          (fun _ h => by cases h)
          (fun _ m c hop a => by
            cases hop
            right
            refine ⟨mulGates a, wireTerms[a.1].length, rfl, (hmul₁ a).1, fun b => ?_⟩
            rw [hlast_var]
            exact (hmul₁ a).2.1 b)
      refine ⟨⟨S.size + wireTerms.length + 1, prog₂,
        (S.constOne.castAdd wireTerms.length).castSucc,
        fun M hM => if hMN : M = N then Fin.last (S.size + wireTerms.length)
          else ((S.gateOf M ((List.mem_cons.mp hM).resolve_left hMN)).castAdd
            wireTerms.length).castSucc,
        ?_, ?_, ?_, ?_, ?_, ?_, hbal₂, ?_, ?_, ?_⟩⟩
      · rw [show (.gate (S.constOne.castAdd wireTerms.length).castSucc : Wire n _) =
          Wire.castSucc (wireCastLE (Nat.le_add_right S.size wireTerms.length) (.gate S.constOne))
          from rfl, Program.trace_gate_castSucc, hpoly₁, S.hpoly_one]
      · rw [show (.gate (S.constOne.castAdd wireTerms.length).castSucc : Wire n _) =
          Wire.castSucc (wireCastLE (Nat.le_add_right S.size wireTerms.length) (.gate S.constOne))
          from rfl, Program.trace_gate_castSucc, hvar₁, S.hvar_one]
      · intro r
        rw [Program.lines_gate_castSucc, Line.mapWires_op]
        exact hnm₁ S.constOne r (S.hnonmul_one r)
      · intro M hM
        split_ifs with hMN
        · subst hMN; exact hlast_poly
        · rw [show (.gate ((S.gateOf M _).castAdd wireTerms.length).castSucc : Wire n _) =
            Wire.castSucc (wireCastLE (Nat.le_add_right S.size wireTerms.length)
              (.gate (S.gateOf M _))) from rfl,
            Program.trace_gate_castSucc, hpoly₁, S.hpoly M _]
      · intro M hM
        split_ifs with hMN
        · subst hMN; exact hlast_var
        · rw [show (.gate ((S.gateOf M _).castAdd wireTerms.length).castSucc : Wire n _) =
            Wire.castSucc (wireCastLE (Nat.le_add_right S.size wireTerms.length)
              (.gate (S.gateOf M _))) from rfl,
            Program.trace_gate_castSucc, hvar₁, S.hvar M _]
      · intro M hM r
        split_ifs with hMN
        · rw [Program.lines_gate_last, Line.mapWires_op]; intro h; cases h
        · rw [Program.lines_gate_castSucc, Line.mapWires_op]
          exact hnm₁ (S.gateOf M _) r (S.hnonmul M _ r)
      · intro j
        induction j using Fin.lastCases with
        | last => right; exact ⟨N, fun i => by rw [hlast_var]⟩
        | cast j =>
          change prog₂.trace (spVarInterpretation K n) (fun i => Pi.single i 1)
              (Wire.castSucc (.gate j)) = 0 ∨
            ∃ N', ∀ i, prog₂.trace (spVarInterpretation K n) (fun i => Pi.single i 1)
              (Wire.castSucc (.gate j)) i ≤ balNodeVar p N' i
          dsimp only [prog₂]
          simp only [Program.trace_gate_castSucc]
          exact hvar_le₁ j
      · simp only [List.length_cons]
        have hlen_w : wireTerms.length ≤ B := by simpa [wireTerms] using hterms_len
        have := S.hsize
        nlinarith
      · rw [Program.cost_gate]
        have hcost_eq : (sigmaPiSignature K).Arity addLine.op = wireTerms.length := rfl
        rw [hcost_eq, List.length_cons]
        have hlen_w : wireTerms.length ≤ B := by simpa [wireTerms] using hterms_len
        have := S.hedge
        nlinarith

/-- **Theorem 20 (fan-in-2 circuits)**: every fan-in-2 arithmetic circuit `C` of size `g` admits an
equivalent alternating `SPCircuit` `C'` with addition fan-in `≤ 3 * g² + 3 * g + 2`, multiplication
fan-in `≤ 5`, satisfying `IsGateBalanced C' (3 * g² + 3 * g + 2)`, preserving syntactic
multi-`k`-icity and `Var(out)`, with `C'.size ≤ 1 + (g + g²) * (3 * g² + 3 * g + 3)` and
`spCircuitEdgeCount C' ≤ (g + g²) * (6 * (3 * g² + 3 * g + 2) + 2)`. -/
theorem theorem_20_arithCircuit [CommSemiring K] (C : Circuit (arithSignature K) n 1) :
    ∃ C' : SPCircuit K n,
      C'.polynomial = wirePoly C.program (C.outputs 0) ∧
      spCircuitVar C' = wireVar C.program (C.outputs 0) ∧
      (∀ k, ArithCircuitIsMultiKic C k → IsSyntacticallyMultiKic C' k) ∧
      IsGateBalanced C' (3 * C.size ^ 2 + 3 * C.size + 2) ∧
      C'.size ≤ 1 + (C.size + C.size ^ 2) * (3 * C.size ^ 2 + 3 * C.size + 3) ∧
      spCircuitEdgeCount C' ≤
        (C.size + C.size ^ 2) * (6 * (3 * C.size ^ 2 + 3 * C.size + 2) + 2) := by
  classical
  set g := C.size
  let p : Program (arithSignature K) n g := makeRightHeavy C.program
  have hrh : IsRightHeavy p := isRightHeavy_makeRightHeavy C.program
  set B := 3 * g ^ 2 + 3 * g + 2
  -- Build a topological list of all `g + g²` virtual nodes ordered by `balNodeRank p`.
  let R := Finset.univ.sup (balNodeRank p)
  let bucket : ℕ → List (BalNode g) := fun r =>
    (Finset.univ.filter fun N : BalNode g => balNodeRank p N = r).toList
  let orderedNodes : List (BalNode g) := (List.range (R + 1)).flatMap bucket
  have hord_mem : ∀ N : BalNode g, N ∈ orderedNodes := by
    intro N
    refine List.mem_flatMap.mpr ⟨balNodeRank p N, List.mem_range.mpr ?_, ?_⟩
    · have hle : balNodeRank p N ≤ R := Finset.le_sup (f := balNodeRank p) (Finset.mem_univ N)
      omega
    · simp [bucket]
  have hord_nodup : orderedNodes.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun r _ => Finset.nodup_toList _, ?_⟩
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij N hNi hNj
    simp only [List.getElem_range] at hNi hNj
    have h1 : balNodeRank p N = i := (Finset.mem_filter.mp (Finset.mem_toList.mp hNi)).2
    have h2 : balNodeRank p N = j := (Finset.mem_filter.mp (Finset.mem_toList.mp hNj)).2
    omega
  have hord_len : orderedNodes.length = g + g ^ 2 := by
    have hfin : orderedNodes.toFinset = Finset.univ := by
      ext N; simp [hord_mem N]
    have hcard := List.toFinset_card_of_nodup hord_nodup
    rw [hfin, Finset.card_univ] at hcard
    rw [← hcard]
    exact card_balNode g
  -- Initial `BalState` on `[]` containing only the shared `.const 1` gate.
  let prog₀ : Program (sigmaPiSignature K) n 1 :=
    Program.empty.gate ⟨.const 1, Fin.elim0⟩
  have hbal₀ : IsGateBalanced (⟨prog₀, fun _ => .gate 0⟩ : SPCircuit K n) B := by
    refine ⟨fun h r heq => ?_, fun k m c hop => ?_, fun k m hop => ?_,
      fun k m hop => ?_, fun k hk m c hop => ?_⟩
    · cases Wire.gate.inj heq
      rw [show (0 : Fin 1) = Fin.last 0 from rfl, Program.lines_gate_last, Line.mapWires_op]
      intro h'; cases h'
    · have hk0 : k = Fin.last 0 := Subsingleton.elim _ _
      subst hk0; rw [Program.lines_gate_last, Line.mapWires_op] at hop; cases hop
    · have hk0 : k = Fin.last 0 := Subsingleton.elim _ _
      subst hk0; rw [Program.lines_gate_last, Line.mapWires_op] at hop; cases hop
    · have hk0 : k = Fin.last 0 := Subsingleton.elim _ _
      subst hk0; rw [Program.lines_gate_last, Line.mapWires_op] at hop; cases hop
    · have hk0 : k = Fin.last 0 := Subsingleton.elim _ _
      subst hk0; rw [Program.lines_gate_last, Line.mapWires_op] at hop; cases hop
  let S₀ : BalState p B [] := {
    size := 1
    prog := prog₀
    constOne := 0
    gateOf := fun _ h => nomatch h
    hpoly_one := by
      rw [show (0 : Fin 1) = Fin.last 0 from rfl, Program.trace_gate_last]; simp
    hvar_one := by
      rw [show (0 : Fin 1) = Fin.last 0 from rfl, Program.trace_gate_last]; simp
    hnonmul_one := fun r => by
      rw [show (0 : Fin 1) = Fin.last 0 from rfl, Program.lines_gate_last, Line.mapWires_op]
      intro h; cases h
    hpoly := fun _ h => nomatch h
    hvar := fun _ h => nomatch h
    hnonmul := fun _ h => nomatch h
    hbal := hbal₀
    hvar_le := fun j => by
      have hj0 : j = Fin.last 0 := Fin.ext (by have := j.isLt; omega)
      subst hj0
      left
      rw [Program.trace_gate_last]; simp
    hsize := by simp
    hedge := by simp [prog₀, SigmaPiOp.arity]
  }
  -- Induct over prefixes of `orderedNodes` in reverse order (`foldl` style).
  have hord_mono : ∀ i j (hi : i < orderedNodes.length) (hj : j < orderedNodes.length),
      i < j → balNodeRank p orderedNodes[i] ≤ balNodeRank p orderedNodes[j] := by
    have hpair : orderedNodes.Pairwise fun a b => balNodeRank p a ≤ balNodeRank p b := by
      rw [List.pairwise_flatMap]
      refine ⟨fun r _ => ?_, ?_⟩
      · refine List.pairwise_of_forall_mem_list fun a ha b hb => ?_
        have h1 : balNodeRank p a = r := (Finset.mem_filter.mp (Finset.mem_toList.mp ha)).2
        have h2 : balNodeRank p b = r := (Finset.mem_filter.mp (Finset.mem_toList.mp hb)).2
        omega
      · refine List.Pairwise.imp (fun {r₁ r₂} hlt a ha b hb => ?_) List.pairwise_lt_range
        have h1 : balNodeRank p a = r₁ := (Finset.mem_filter.mp (Finset.mem_toList.mp ha)).2
        have h2 : balNodeRank p b = r₂ := (Finset.mem_filter.mp (Finset.mem_toList.mp hb)).2
        omega
    exact fun i j hi hj hij => (List.pairwise_iff_getElem.mp hpair) i j hi hj hij
  have hbuild : ∀ (pref rest : List (BalNode g)),
      orderedNodes = pref.reverse ++ rest → Nonempty (BalState p B pref) := by
    intro pref
    induction pref with
    | nil => intro _ _; exact ⟨S₀⟩
    | cons N pref ih =>
      intro rest heq
      have hprev : orderedNodes = pref.reverse ++ (N :: rest) := by
        simpa [List.reverse_cons, List.append_assoc] using heq
      obtain ⟨S⟩ := ih (N :: rest) hprev
      refine extend_balState hrh le_rfl S N fun N' hlt => ?_
      have hmem := hord_mem N'
      rw [hprev] at hmem
      rcases List.mem_append.mp hmem with hleft | hright
      · exact List.mem_reverse.mp hleft
      · exfalso
        obtain ⟨idx', hidx', hN'eq⟩ := List.getElem_of_mem hright
        have hN_idx : orderedNodes[pref.reverse.length]'(by
            rw [hprev, List.length_append, List.length_cons]; omega) = N := by
          simp [hprev]
        have hN'_idx : orderedNodes[pref.reverse.length + idx']'(by
            rw [hprev, List.length_append]; omega) = N' := by
          simp [hprev, hN'eq]
        rcases Nat.eq_zero_or_pos idx' with h0 | hpos
        · subst h0
          have hEq : N = N' := hN'eq
          subst hEq
          omega
        · have hle := hord_mono pref.reverse.length (pref.reverse.length + idx')
            (by rw [hprev, List.length_append, List.length_cons]; omega)
            (by rw [hprev, List.length_append]; omega) (by omega)
          rw [hN_idx, hN'_idx] at hle
          omega
  obtain ⟨S_fin⟩ := hbuild orderedNodes.reverse [] (by simp)
  have hmem_fin : ∀ N : BalNode g, N ∈ orderedNodes.reverse := fun N =>
    List.mem_reverse.mpr (hord_mem N)
  let outWire : Wire n S_fin.size :=
    match C.outputs 0 with
    | .input i => .input i
    | .gate k => .gate (S_fin.gateOf (.inl k) (hmem_fin (.inl k)))
  let C' : SPCircuit K n := ⟨S_fin.prog, fun _ => outWire⟩
  have hbal_out : IsGateBalanced C' B := by
    have hnm_out : IsNonMulWire C' outWire := by
      dsimp only [outWire]
      cases C.outputs 0 with
      | input i => intro _ _ heq; cases heq
      | gate k =>
        intro h r heq
        cases Wire.gate.inj heq
        exact S_fin.hnonmul (.inl k) (hmem_fin (.inl k)) r
    have hvar_C' : ∀ w : Wire n S_fin.size,
        spCircuitWireVar C' w =
          spCircuitWireVar (⟨S_fin.prog, fun _ => .gate S_fin.constOne⟩ : SPCircuit K n) w :=
      fun w => by simp only [spCircuitWireVar_eq_trace]; rfl
    refine ⟨hnm_out, S_fin.hbal.2.1, S_fin.hbal.2.2.1,
      fun k m hop a => S_fin.hbal.2.2.2.1 k m hop a,
      fun k hk m c hop a => ?_⟩
    have h := S_fin.hbal.2.2.2.2 k (by rwa [← hvar_C']) m c hop a
    rcases h with ⟨h1, h2⟩ | ⟨h', r, hw, hop', hch⟩
    · left
      exact ⟨by simpa only [← hvar_C'] using h1, h2⟩
    · right
      exact ⟨h', r, hw, hop', fun b => by simpa only [← hvar_C'] using hch b⟩
  have hpoly_out : C'.polynomial = wirePoly C.program (C.outputs 0) := by
    rw [← wirePoly_makeRightHeavy C.program (C.outputs 0)]
    change S_fin.prog.trace (sigmaPiInterpretationWith K MvPolynomial.C) MvPolynomial.X outWire = _
    dsimp only [outWire]
    cases h : C.outputs 0 with
    | input i => simp [wirePoly_input]
    | gate k => exact S_fin.hpoly (.inl k) (hmem_fin (.inl k))
  have hvar_out : spCircuitVar C' = wireVar C.program (C.outputs 0) := by
    rw [← wireVar_makeRightHeavy C.program (C.outputs 0), spCircuitVar_eq,
      spCircuitWireVar_eq_trace]
    change S_fin.prog.trace (spVarInterpretation K n) (fun i => Pi.single i 1) outWire = _
    dsimp only [outWire]
    cases h : C.outputs 0 with
    | input i => simp [wireVar_input]
    | gate k => exact S_fin.hvar (.inl k) (hmem_fin (.inl k))
  refine ⟨C', hpoly_out, hvar_out, ?_, hbal_out, ?_, ?_⟩
  · intro k_deg hmk
    have hmk_p : ArithProgramIsMultiKic p k_deg :=
      arithProgramIsMultiKic_makeRightHeavy hmk.program_multiKic
    refine isSyntacticallyMultiKic_mk (fun j i => ?_) (fun i => ?_)
    · rw [spCircuitWireVar_eq_trace]
      rcases S_fin.hvar_le j with hzero | ⟨N, hNle⟩
      · rw [hzero]; exact Nat.zero_le _
      · refine (hNle i).trans ?_
        cases N with
        | inl k' => exact hmk_p.gate_le k' i
        | inr kj =>
          exact (quotientVar_le_wireVar p (.gate kj.1) (.gate kj.2) i).trans
            (hmk_p.gate_le kj.1 i)
    · rw [hvar_out]
      exact hmk.out_le i
  · have h := S_fin.hsize
    rw [List.length_reverse, hord_len] at h
    exact h
  · rw [spCircuitEdgeCount_eq]
    have h := S_fin.hedge
    rw [List.length_reverse, hord_len] at h
    exact h

/-- **Theorem 20 (general `SPCircuit`)**: every unbounded fan-in `SPCircuit K n` of edge count
`s = spCircuitEdgeCount C` admits an equivalent alternating `SPCircuit` `C'` with addition fan-in
`≤ 92 * (s + 1)²`, multiplication fan-in `≤ 5`, satisfying `IsGateBalanced C' (92 * (s + 1)²)`,
preserving syntactic multi-`k`-icity and `spCircuitVar`, with `C'.size ≤ 2560 * (s + 1)⁴` and
`spCircuitEdgeCount C' ≤ 12800 * (s + 1)⁴`. -/
theorem theorem_20_spCircuit [CommSemiring K] (C : SPCircuit K n) :
    ∃ C' : SPCircuit K n,
      C'.polynomial = C.polynomial ∧
      spCircuitVar C' = spCircuitVar C ∧
      (∀ k, IsSyntacticallyMultiKic C k → IsSyntacticallyMultiKic C' k) ∧
      IsGateBalanced C' (92 * (spCircuitEdgeCount C + 1) ^ 2) ∧
      C'.size ≤ 2560 * (spCircuitEdgeCount C + 1) ^ 4 ∧
      spCircuitEdgeCount C' ≤ 12800 * (spCircuitEdgeCount C + 1) ^ 4 := by
  obtain ⟨C_bin, hpoly_bin, hvar_bin, hmk_bin, hsize_bin⟩ := exists_binarized_arithCircuit C
  obtain ⟨C', hpoly', hvar', hmk', hbal', hsize', hedge'⟩ := theorem_20_arithCircuit C_bin
  set s := spCircuitEdgeCount C
  set g := C_bin.size
  have hg : g ≤ 4 * s + 1 := hsize_bin
  have hB_le : 3 * g ^ 2 + 3 * g + 2 ≤ 92 * (s + 1) ^ 2 := by nlinarith
  have hbal_mono : IsGateBalanced C' (92 * (s + 1) ^ 2) :=
    ⟨hbal'.1, fun k m c hop => (hbal'.2.1 k m c hop).trans hB_le,
      hbal'.2.2.1, hbal'.2.2.2.1, hbal'.2.2.2.2⟩
  have hsz : C'.size ≤ 2560 * (s + 1) ^ 4 := by
    have h1 : g + 1 ≤ 4 * (s + 1) := by omega
    have h2 : 1 + (g + g ^ 2) * (3 * g ^ 2 + 3 * g + 3) ≤ 10 * (g + 1) ^ 4 := by nlinarith
    have h3 : (g + 1) ^ 4 ≤ (4 * (s + 1)) ^ 4 := Nat.pow_le_pow_left h1 4
    have h4 : (4 * (s + 1)) ^ 4 = 256 * (s + 1) ^ 4 := by ring
    omega
  have hed : spCircuitEdgeCount C' ≤ 12800 * (s + 1) ^ 4 := by
    have h1 : g + 1 ≤ 4 * (s + 1) := by omega
    have h2 : (g + g ^ 2) * (6 * (3 * g ^ 2 + 3 * g + 2) + 2) ≤ 50 * (g + 1) ^ 4 := by nlinarith
    have h3 : (g + 1) ^ 4 ≤ (4 * (s + 1)) ^ 4 := Nat.pow_le_pow_left h1 4
    have h4 : (4 * (s + 1)) ^ 4 = 256 * (s + 1) ^ 4 := by ring
    omega
  exact ⟨C', hpoly'.trans hpoly_bin, hvar'.trans hvar_bin,
    fun k hmk => hmk' k (hmk_bin k hmk), hbal_mono, hsz, hed⟩

end Papers.lipics_icalp_2019_78

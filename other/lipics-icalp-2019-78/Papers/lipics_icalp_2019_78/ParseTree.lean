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

public import CslibFrontier.Computability.Circuit.Arithmetic
public import CslibFrontier.Computability.Circuit.Arithmetic.VP
public import CslibFrontier.Computability.Circuit.Program
public import Papers.lipics_icalp_2019_78.MultilinearVar
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# Parse-Trees, `Var`, Gate Quotients, and Right-Heavy Circuits (Section 2)

This module formalizes Section 2 (Definitions 10, 11, 13, 17, Remark 12, Lemma 14, and
Observations 15–16) of Kumar, Oliveira, and Saptharishi,
*Towards Optimal Depth Reductions for Syntactically Multilinear Circuits*
(`lipics-icalp-2019-78`, DOI: `10.4230/LIPIcs.ICALP.2019.78`), on fan-in-2 arithmetic programs
`Program (arithSignature K) n g`.

## Main definitions

* `Papers.lipics_icalp_2019_78.ParseTree`, `Papers.lipics_icalp_2019_78.SnippedParseTree`:
  unfolded parse-trees and $v$-snipped parse-trees (Definition 10).
* `Papers.lipics_icalp_2019_78.wireVar`, `Papers.lipics_icalp_2019_78.quotientVar`:
  the $\mathrm{Var}(u)$ and $\mathrm{Var}(u : v)$ operators (Definition 11).
* `Papers.lipics_icalp_2019_78.gateQuotient`: the gate quotient $[u : v]$ (Definition 13).
* `Papers.lipics_icalp_2019_78.IsRightHeavy`, `Papers.lipics_icalp_2019_78.makeRightHeavy`:
  right-heavy normalization (Remark 12).

## Main results

* `Papers.lipics_icalp_2019_78.sum_parseTree_val_eq_wirePoly`,
  `Papers.lipics_icalp_2019_78.sum_snippedParseTree_val_eq_gateQuotient`: Lemma 14.
* `Papers.lipics_icalp_2019_78.wireVar_mul`, `Papers.lipics_icalp_2019_78.wireVar_add`,
  `Papers.lipics_icalp_2019_78.quotientVar_mul_of_rightReachable`,
  `Papers.lipics_icalp_2019_78.quotientVar_add_of_ne`: Observation 15.
* `Papers.lipics_icalp_2019_78.quotientVar_add_wireVar_le`,
  `Papers.lipics_icalp_2019_78.quotientVar_add_quotientVar_le`: Observation 16.
-/

public section

namespace Papers.lipics_icalp_2019_78

open Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial

universe u

variable {K : Type u} {n g : ℕ}

/-! ### Topological rank and binary-line helpers -/

/-- Topological rank of a wire in a program: inputs have rank `0`, and gate `k` has rank `k + 1`.
Every child wire of gate `k` has strictly smaller rank than `.gate k`. -/
def wireRank : Wire n g → ℕ
  | .input _ => 0
  | .gate k => k.1 + 1

/-- Every wire read by gate `k` has strictly smaller `wireRank` than `.gate k`. -/
theorem wireRank_lt_of_lines_wires (p : Program (arithSignature K) n g) (k : Fin g)
    (a : Fin ((p.lines k).op.arity)) :
    wireRank ((p.lines k).wires a) < wireRank (Wire.gate (inputCount := n) k) := by
  cases hw : (p.lines k).wires a with
  | input i => exact Nat.succ_pos k.1
  | gate j => exact Nat.succ_lt_succ (p.lt_of_lines_wires_eq_gate k a j hw)

/-- Every `Fin 2 → α` equals `![f 0, f 1]`. -/
theorem fin2_eq_vecCons {α : Type*} (f : Fin 2 → α) : f = ![f 0, f 1] := by
  funext i
  fin_cases i <;> rfl

/-- Every binary line `l` with `l.op = .add` equals `⟨.add, ![w₁, w₂]⟩`. -/
theorem line_eq_add_vec {l : Line (arithSignature K) n g} (h : l.op = .add) :
    ∃ w₁ w₂ : Wire n g, l = ⟨.add, ![w₁, w₂]⟩ := by
  cases l with
  | mk op wires =>
    simp only at h
    subst h
    exact ⟨wires 0, wires 1,
      congrArg (Line.mk (σ := arithSignature K) .add) (fin2_eq_vecCons wires)⟩

/-- Every binary line `l` with `l.op = .mul` equals `⟨.mul, ![w₁, w₂]⟩`. -/
theorem line_eq_mul_vec {l : Line (arithSignature K) n g} (h : l.op = .mul) :
    ∃ w₁ w₂ : Wire n g, l = ⟨.mul, ![w₁, w₂]⟩ := by
  cases l with
  | mk op wires =>
    simp only at h
    subst h
    exact ⟨wires 0, wires 1,
      congrArg (Line.mk (σ := arithSignature K) .mul) (fin2_eq_vecCons wires)⟩

/-- Injectivity of the child wires of a line with `.add` operation. -/
theorem line_add_inj {l : Line (arithSignature K) n g} {w₁ w₂ w₁' w₂' : Wire n g}
    (h₁ : l = ⟨.add, ![w₁, w₂]⟩) (h₂ : l = ⟨.add, ![w₁', w₂']⟩) :
    w₁ = w₁' ∧ w₂ = w₂' := by
  have heq : (![w₁, w₂] : Fin 2 → Wire n g) = ![w₁', w₂'] :=
    eq_of_heq (Line.mk.inj (h₁.symm.trans h₂)).2
  exact ⟨by simpa using congrFun heq 0, by simpa using congrFun heq 1⟩

/-- Injectivity of the child wires of a line with `.mul` operation. -/
theorem line_mul_inj {l : Line (arithSignature K) n g} {w₁ w₂ w₁' w₂' : Wire n g}
    (h₁ : l = ⟨.mul, ![w₁, w₂]⟩) (h₂ : l = ⟨.mul, ![w₁', w₂']⟩) :
    w₁ = w₁' ∧ w₂ = w₂' := by
  have heq : (![w₁, w₂] : Fin 2 → Wire n g) = ![w₁', w₂'] :=
    eq_of_heq (Line.mk.inj (h₁.symm.trans h₂)).2
  exact ⟨by simpa using congrFun heq 0, by simpa using congrFun heq 1⟩

/-- Left and right children of an addition gate have strictly smaller `wireRank`. -/
theorem wireRank_lt_of_line_add (p : Program (arithSignature K) n g) (k : Fin g)
    {w₁ w₂ : Wire n g} (h : p.lines k = ⟨.add, ![w₁, w₂]⟩) :
    wireRank w₁ < wireRank (Wire.gate (inputCount := n) k) ∧
      wireRank w₂ < wireRank (Wire.gate (inputCount := n) k) := by
  have hlt := wireRank_lt_of_lines_wires p k
  generalize p.lines k = l at hlt h
  subst h
  exact ⟨hlt 0, hlt 1⟩

/-- Left and right children of a multiplication gate have strictly smaller `wireRank`. -/
theorem wireRank_lt_of_line_mul (p : Program (arithSignature K) n g) (k : Fin g)
    {w₁ w₂ : Wire n g} (h : p.lines k = ⟨.mul, ![w₁, w₂]⟩) :
    wireRank w₁ < wireRank (Wire.gate (inputCount := n) k) ∧
      wireRank w₂ < wireRank (Wire.gate (inputCount := n) k) := by
  have hlt := wireRank_lt_of_lines_wires p k
  generalize p.lines k = l at hlt h
  subst h
  exact ⟨hlt 0, hlt 1⟩

/-- The formal polynomial computed at wire `u` of a fan-in-2 arithmetic program. -/
noncomputable def wirePoly [CommSemiring K] (p : Program (arithSignature K) n g)
    (u : Wire n g) : MvPolynomial (Fin n) K :=
  p.trace (arithInterpretationWith K MvPolynomial.C) MvPolynomial.X u

/-- `wirePoly` equals the program trace under `arithInterpretationWith`. -/
theorem wirePoly_eq_trace [CommSemiring K] (p : Program (arithSignature K) n g) (u : Wire n g) :
    wirePoly p u = p.trace (arithInterpretationWith K MvPolynomial.C) MvPolynomial.X u := by
  rfl

/-- An input wire computes its variable polynomial. -/
@[simp] theorem wirePoly_input [CommSemiring K] (p : Program (arithSignature K) n g)
    (i : Fin n) : wirePoly p (.input i) = MvPolynomial.X i := by
  rfl

/-- A constant gate computes its constant polynomial. -/
theorem wirePoly_const [CommSemiring K] (p : Program (arithSignature K) n g) (k : Fin g)
    (c : K) (h : (p.lines k).op = .const c) :
    wirePoly p (.gate k) = MvPolynomial.C c := by
  rw [wirePoly, p.trace_gate]
  generalize p.lines k = l at h ⊢
  rcases l with ⟨op, ws⟩
  dsimp only at h
  subst h
  rfl

/-- An addition gate computes the sum of its two children's polynomials. -/
theorem wirePoly_add [CommSemiring K] (p : Program (arithSignature K) n g) (k : Fin g)
    (w₁ w₂ : Wire n g) (h : p.lines k = ⟨.add, ![w₁, w₂]⟩) :
    wirePoly p (.gate k) = wirePoly p w₁ + wirePoly p w₂ := by
  rw [wirePoly, p.trace_gate, h]
  rfl

/-- A multiplication gate computes the product of its two children's polynomials. -/
theorem wirePoly_mul [CommSemiring K] (p : Program (arithSignature K) n g) (k : Fin g)
    (w₁ w₂ : Wire n g) (h : p.lines k = ⟨.mul, ![w₁, w₂]⟩) :
    wirePoly p (.gate k) = wirePoly p w₁ * wirePoly p w₂ := by
  rw [wirePoly, p.trace_gate, h]
  rfl

/-! ### Definition 10: Parse-trees and `v`-snipped parse-trees -/

/-- **Definition 10 (Parse-trees)**: an unfolded parse-tree rooted at wire `u` in a fan-in-2
arithmetic program `p`. -/
inductive ParseTree (p : Program (arithSignature K) n g) : Wire n g → Type u
  /-- Leaf labelled by variable `x_i`. -/
  | input (i : Fin n) : ParseTree p (.input i)
  /-- Leaf labelled by constant `c`. -/
  | const (k : Fin g) (c : K) (h : (p.lines k).op = .const c) : ParseTree p (.gate k)
  /-- Addition gate choosing its left child. -/
  | addLeft (k : Fin g) (w₁ w₂ : Wire n g) (h : p.lines k = ⟨.add, ![w₁, w₂]⟩)
      (t : ParseTree p w₁) : ParseTree p (.gate k)
  /-- Addition gate choosing its right child. -/
  | addRight (k : Fin g) (w₁ w₂ : Wire n g) (h : p.lines k = ⟨.add, ![w₁, w₂]⟩)
      (t : ParseTree p w₂) : ParseTree p (.gate k)
  /-- Multiplication gate taking both children. -/
  | mul (k : Fin g) (w₁ w₂ : Wire n g) (h : p.lines k = ⟨.mul, ![w₁, w₂]⟩)
      (t₁ : ParseTree p w₁) (t₂ : ParseTree p w₂) : ParseTree p (.gate k)

/-- **Definition 10 (`v`-snipped parse-trees)**: a parse-tree rooted at `u` with `v` on its
rightmost path, where `v` on the rightmost path is replaced by a leaf `1`. -/
inductive SnippedParseTree (p : Program (arithSignature K) n g) (v : Wire n g) :
    Wire n g → Type u
  /-- The snipped node `v` itself (replaced by leaf `1`). -/
  | here : SnippedParseTree p v v
  /-- Addition gate `k ≠ v` choosing its left child on the rightmost path. -/
  | addLeft (k : Fin g) (w₁ w₂ : Wire n g) (hne : Wire.gate k ≠ v)
      (h : p.lines k = ⟨.add, ![w₁, w₂]⟩)
      (t : SnippedParseTree p v w₁) : SnippedParseTree p v (.gate k)
  /-- Addition gate `k ≠ v` choosing its right child on the rightmost path. -/
  | addRight (k : Fin g) (w₁ w₂ : Wire n g) (hne : Wire.gate k ≠ v)
      (h : p.lines k = ⟨.add, ![w₁, w₂]⟩)
      (t : SnippedParseTree p v w₂) : SnippedParseTree p v (.gate k)
  /-- Multiplication gate `k ≠ v`: full parse-tree on the left child and `v`-snipped parse-tree
  on the right child. -/
  | mul (k : Fin g) (w₁ w₂ : Wire n g) (hne : Wire.gate k ≠ v)
      (h : p.lines k = ⟨.mul, ![w₁, w₂]⟩)
      (t₁ : ParseTree p w₁) (t₂ : SnippedParseTree p v w₂) : SnippedParseTree p v (.gate k)

/-- The monomial value of a parse-tree (Definition 10). -/
noncomputable def ParseTree.val [CommSemiring K] {p : Program (arithSignature K) n g} :
    {u : Wire n g} → ParseTree p u → MvPolynomial (Fin n) K
  | _, .input i => MvPolynomial.X i
  | _, .const _ c _ => MvPolynomial.C c
  | _, .addLeft _ _ _ _ t => t.val
  | _, .addRight _ _ _ _ t => t.val
  | _, .mul _ _ _ _ t₁ t₂ => t₁.val * t₂.val

/-- The formal variable-degree vector of a parse-tree. -/
@[expose] def ParseTree.degVec {p : Program (arithSignature K) n g} :
    {u : Wire n g} → ParseTree p u → (Fin n → ℕ)
  | _, .input i => Pi.single i 1
  | _, .const _ _ _ => 0
  | _, .addLeft _ _ _ _ t => t.degVec
  | _, .addRight _ _ _ _ t => t.degVec
  | _, .mul _ _ _ _ t₁ t₂ => t₁.degVec + t₂.degVec

/-- The monomial value of a `v`-snipped parse-tree (Definition 10). -/
noncomputable def SnippedParseTree.val [CommSemiring K] {p : Program (arithSignature K) n g}
    {v : Wire n g} : {u : Wire n g} → SnippedParseTree p v u → MvPolynomial (Fin n) K
  | _, .here => 1
  | _, .addLeft _ _ _ _ _ t => t.val
  | _, .addRight _ _ _ _ _ t => t.val
  | _, .mul _ _ _ _ _ t₁ t₂ => t₁.val * t₂.val

/-- The formal variable-degree vector of a `v`-snipped parse-tree. -/
@[expose] def SnippedParseTree.degVec {p : Program (arithSignature K) n g} {v : Wire n g} :
    {u : Wire n g} → SnippedParseTree p v u → (Fin n → ℕ)
  | _, .here => 0
  | _, .addLeft _ _ _ _ _ t => t.degVec
  | _, .addRight _ _ _ _ _ t => t.degVec
  | _, .mul _ _ _ _ _ t₁ t₂ => t₁.degVec + t₂.degVec

/-- Every monomial in the support of `T.val` is bounded by `T.degVec`. -/
theorem ParseTree.mem_support_val_le [CommSemiring K] {p : Program (arithSignature K) n g}
    {u : Wire n g} (T : ParseTree p u) {m : Fin n →₀ ℕ} (hm : m ∈ T.val.support) (i : Fin n) :
    m i ≤ T.degVec i := by
  induction T generalizing m with
  | input j =>
    have hm' := eq_single_of_mem_support_X hm
    subst hm'
    by_cases hij : i = j
    · subst hij; simp [ParseTree.degVec]
    · simp [ParseTree.degVec, Ne.symm hij]
  | const k c h =>
    have hm' := eq_zero_of_mem_support_C hm
    simp [hm', ParseTree.degVec]
  | addLeft _ _ _ _ _ ih => exact ih hm
  | addRight _ _ _ _ _ ih => exact ih hm
  | mul _ _ _ _ t₁ t₂ ih₁ ih₂ =>
    obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ :=
      Finset.mem_add.mp (MvPolynomial.support_mul t₁.val t₂.val hm)
    exact Nat.add_le_add (ih₁ hm₁) (ih₂ hm₂)

/-- Every monomial in the support of a snipped parse-tree's value is bounded by its `degVec`. -/
theorem SnippedParseTree.mem_support_val_le [CommSemiring K] {p : Program (arithSignature K) n g}
    {v u : Wire n g} (T : SnippedParseTree p v u) {m : Fin n →₀ ℕ} (hm : m ∈ T.val.support)
    (i : Fin n) : m i ≤ T.degVec i := by
  induction T generalizing m with
  | here =>
    have hm' : m = 0 := by
      have : (1 : MvPolynomial (Fin n) K) = MvPolynomial.C 1 := rfl
      rw [SnippedParseTree.val, this] at hm
      exact eq_zero_of_mem_support_C hm
    simp [hm', SnippedParseTree.degVec]
  | addLeft _ _ _ _ _ _ ih => exact ih hm
  | addRight _ _ _ _ _ _ ih => exact ih hm
  | mul _ _ _ _ _ t₁ t₂ ih₂ =>
    obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ :=
      Finset.mem_add.mp (MvPolynomial.support_mul t₁.val t₂.val hm)
    exact Nat.add_le_add (t₁.mem_support_val_le hm₁ i) (ih₂ hm₂)

/-- If a `v`-snipped parse-tree rooted at `u` exists, then `wireRank v ≤ wireRank u`. -/
theorem SnippedParseTree.wireRank_le {p : Program (arithSignature K) n g} {v u : Wire n g}
    (T : SnippedParseTree p v u) : wireRank v ≤ wireRank u := by
  induction T with
  | here => exact le_rfl
  | addLeft k w₁ w₂ _ h _ ih => exact ih.trans (wireRank_lt_of_line_add p k h).1.le
  | addRight k w₁ w₂ _ h _ ih => exact ih.trans (wireRank_lt_of_line_add p k h).2.le
  | mul k w₁ w₂ _ h _ _ ih => exact ih.trans (wireRank_lt_of_line_mul p k h).2.le

/-! ### Local structural equivalences and finiteness of parse-trees -/

private def parseTreeInputEquiv (p : Program (arithSignature K) n g) (i : Fin n) :
    ParseTree p (.input i) ≃ PUnit.{u + 1} where
  toFun _ := .unit
  invFun _ := .input i
  left_inv t := by cases t; rfl
  right_inv _ := rfl

private def parseTreeConstEquiv (p : Program (arithSignature K) n g) (k : Fin g) (c : K)
    (h : (p.lines k).op = .const c) : ParseTree p (.gate k) ≃ PUnit.{u + 1} where
  toFun _ := .unit
  invFun _ := .const k c h
  left_inv t := by
    cases t with
    | const _ c' h' =>
      have hc : c' = c := ArithOp.const.inj (h'.symm.trans h)
      subst hc; rfl
    | addLeft _ _ _ h' _ => rw [h'] at h; cases h
    | addRight _ _ _ h' _ => rw [h'] at h; cases h
    | mul _ _ _ h' _ _ => rw [h'] at h; cases h
  right_inv _ := rfl

private def parseTreeAddEquiv (p : Program (arithSignature K) n g) (k : Fin g)
    (w₁ w₂ : Wire n g) (h : p.lines k = ⟨.add, ![w₁, w₂]⟩) :
    ParseTree p (.gate k) ≃ ParseTree p w₁ ⊕ ParseTree p w₂ where
  toFun t := by
    cases t with
    | const _ _ hc => rw [h] at hc; cases hc
    | addLeft _ w₁' w₂' h' t₁ => exact .inl ((line_add_inj h' h).1 ▸ t₁)
    | addRight _ w₁' w₂' h' t₂ => exact .inr ((line_add_inj h' h).2 ▸ t₂)
    | mul _ _ _ hm _ _ => rw [h] at hm; cases hm
  invFun
    | .inl t₁ => .addLeft k w₁ w₂ h t₁
    | .inr t₂ => .addRight k w₁ w₂ h t₂
  left_inv t := by
    cases t with
    | const _ _ hc => rw [h] at hc; cases hc
    | addLeft _ w₁' w₂' h' t₁ => obtain ⟨rfl, rfl⟩ := line_add_inj h' h; rfl
    | addRight _ w₁' w₂' h' t₂ => obtain ⟨rfl, rfl⟩ := line_add_inj h' h; rfl
    | mul _ _ _ hm _ _ => rw [h] at hm; cases hm
  right_inv s := by cases s <;> rfl

private def parseTreeMulEquiv (p : Program (arithSignature K) n g) (k : Fin g)
    (w₁ w₂ : Wire n g) (h : p.lines k = ⟨.mul, ![w₁, w₂]⟩) :
    ParseTree p (.gate k) ≃ ParseTree p w₁ × ParseTree p w₂ where
  toFun t := by
    cases t with
    | const _ _ hc => rw [h] at hc; cases hc
    | addLeft _ _ _ ha _ => rw [h] at ha; cases ha
    | addRight _ _ _ ha _ => rw [h] at ha; cases ha
    | mul _ w₁' w₂' h' t₁ t₂ => exact ((line_mul_inj h' h).1 ▸ t₁, (line_mul_inj h' h).2 ▸ t₂)
  invFun pair := .mul k w₁ w₂ h pair.1 pair.2
  left_inv t := by
    cases t with
    | const _ _ hc => rw [h] at hc; cases hc
    | addLeft _ _ _ ha _ => rw [h] at ha; cases ha
    | addRight _ _ _ ha _ => rw [h] at ha; cases ha
    | mul _ w₁' w₂' h' t₁ t₂ => obtain ⟨rfl, rfl⟩ := line_mul_inj h' h; rfl
  right_inv pair := by cases pair; rfl

/-- Every wire has finitely many parse-trees. -/
@[instance_reducible]
noncomputable def parseTreeFintype (p : Program (arithSignature K) n g) (u : Wire n g) :
    Fintype (ParseTree p u) :=
  match u with
  | .input i => Fintype.ofEquiv PUnit (parseTreeInputEquiv p i).symm
  | .gate k =>
    match hl : p.lines k with
    | ⟨.const c, _⟩ => Fintype.ofEquiv PUnit (parseTreeConstEquiv p k c (by rw [hl])).symm
    | ⟨.add, ws⟩ =>
      have hline : p.lines k = ⟨.add, ![ws 0, ws 1]⟩ :=
        hl.trans (congrArg (Line.mk (σ := arithSignature K) .add) (fin2_eq_vecCons ws))
      have _ := (wireRank_lt_of_line_add p k hline).1
      have _ := (wireRank_lt_of_line_add p k hline).2
      let _ := parseTreeFintype p (ws 0)
      let _ := parseTreeFintype p (ws 1)
      Fintype.ofEquiv _ (parseTreeAddEquiv p k (ws 0) (ws 1) hline).symm
    | ⟨.mul, ws⟩ =>
      have hline : p.lines k = ⟨.mul, ![ws 0, ws 1]⟩ :=
        hl.trans (congrArg (Line.mk (σ := arithSignature K) .mul) (fin2_eq_vecCons ws))
      have _ := (wireRank_lt_of_line_mul p k hline).1
      have _ := (wireRank_lt_of_line_mul p k hline).2
      let _ := parseTreeFintype p (ws 0)
      let _ := parseTreeFintype p (ws 1)
      Fintype.ofEquiv _ (parseTreeMulEquiv p k (ws 0) (ws 1) hline).symm
termination_by wireRank u

/-- Every wire has at least one parse-tree. -/
theorem parseTree_nonempty (p : Program (arithSignature K) n g) (u : Wire n g) :
    Nonempty (ParseTree p u) := by
  have haux : ∀ r : ℕ, ∀ w : Wire n g, wireRank w = r → Nonempty (ParseTree p w) := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      intro w hr
      cases w with
      | input i => exact ⟨.input i⟩
      | gate k =>
        cases hop : (p.lines k).op with
        | const c => exact ⟨.const k c hop⟩
        | add =>
          obtain ⟨w₁, w₂, hline⟩ := line_eq_add_vec hop
          obtain ⟨t₁⟩ := ih _ (hr ▸ (wireRank_lt_of_line_add p k hline).1) w₁ rfl
          exact ⟨.addLeft k w₁ w₂ hline t₁⟩
        | mul =>
          obtain ⟨w₁, w₂, hline⟩ := line_eq_mul_vec hop
          have hlt := wireRank_lt_of_line_mul p k hline
          obtain ⟨t₁⟩ := ih _ (hr ▸ hlt.1) w₁ rfl
          obtain ⟨t₂⟩ := ih _ (hr ▸ hlt.2) w₂ rfl
          exact ⟨.mul k w₁ w₂ hline t₁ t₂⟩
  exact haux (wireRank u) u rfl

private def snippedSelfEquiv (p : Program (arithSignature K) n g) (v : Wire n g) :
    SnippedParseTree p v v ≃ PUnit.{u + 1} where
  toFun _ := .unit
  invFun _ := .here
  left_inv t := by
    cases t with
    | here => rfl
    | addLeft _ _ _ hne _ _ => exact absurd rfl hne
    | addRight _ _ _ hne _ _ => exact absurd rfl hne
    | mul _ _ _ hne _ _ _ => exact absurd rfl hne
  right_inv _ := rfl

private def snippedInputNeEquiv (p : Program (arithSignature K) n g) (v : Wire n g) (i : Fin n)
    (hne : Wire.input i ≠ v) : SnippedParseTree p v (.input i) ≃ PEmpty.{u + 1} where
  toFun t := by cases t; exact absurd rfl hne
  invFun e := e.elim
  left_inv t := by cases t; exact absurd rfl hne
  right_inv e := e.elim

private def snippedConstNeEquiv (p : Program (arithSignature K) n g) (v : Wire n g) (k : Fin g)
    (c : K) (hne : Wire.gate k ≠ v) (h : (p.lines k).op = .const c) :
    SnippedParseTree p v (.gate k) ≃ PEmpty.{u + 1} where
  toFun t := by
    cases t with
    | here => exact absurd rfl hne
    | addLeft _ _ _ _ h' _ => rw [h'] at h; cases h
    | addRight _ _ _ _ h' _ => rw [h'] at h; cases h
    | mul _ _ _ _ h' _ _ => rw [h'] at h; cases h
  invFun e := e.elim
  left_inv t := by
    cases t with
    | here => exact absurd rfl hne
    | addLeft _ _ _ _ h' _ => rw [h'] at h; cases h
    | addRight _ _ _ _ h' _ => rw [h'] at h; cases h
    | mul _ _ _ _ h' _ _ => rw [h'] at h; cases h
  right_inv e := e.elim

private def snippedAddNeEquiv (p : Program (arithSignature K) n g) (v : Wire n g) (k : Fin g)
    (w₁ w₂ : Wire n g) (hne : Wire.gate k ≠ v) (h : p.lines k = ⟨.add, ![w₁, w₂]⟩) :
    SnippedParseTree p v (.gate k) ≃ SnippedParseTree p v w₁ ⊕ SnippedParseTree p v w₂ where
  toFun t := by
    cases t with
    | here => exact absurd rfl hne
    | addLeft _ w₁' w₂' _ h' t₁ => exact .inl ((line_add_inj h' h).1 ▸ t₁)
    | addRight _ w₁' w₂' _ h' t₂ => exact .inr ((line_add_inj h' h).2 ▸ t₂)
    | mul _ _ _ _ hm _ _ => rw [h] at hm; cases hm
  invFun
    | .inl t₁ => .addLeft k w₁ w₂ hne h t₁
    | .inr t₂ => .addRight k w₁ w₂ hne h t₂
  left_inv t := by
    cases t with
    | here => exact absurd rfl hne
    | addLeft _ w₁' w₂' _ h' t₁ => obtain ⟨rfl, rfl⟩ := line_add_inj h' h; rfl
    | addRight _ w₁' w₂' _ h' t₂ => obtain ⟨rfl, rfl⟩ := line_add_inj h' h; rfl
    | mul _ _ _ _ hm _ _ => rw [h] at hm; cases hm
  right_inv s := by cases s <;> rfl

private def snippedMulNeEquiv (p : Program (arithSignature K) n g) (v : Wire n g) (k : Fin g)
    (w₁ w₂ : Wire n g) (hne : Wire.gate k ≠ v) (h : p.lines k = ⟨.mul, ![w₁, w₂]⟩) :
    SnippedParseTree p v (.gate k) ≃ ParseTree p w₁ × SnippedParseTree p v w₂ where
  toFun t := by
    cases t with
    | here => exact absurd rfl hne
    | addLeft _ _ _ _ ha _ => rw [h] at ha; cases ha
    | addRight _ _ _ _ ha _ => rw [h] at ha; cases ha
    | mul _ w₁' w₂' _ h' t₁ t₂ => exact ((line_mul_inj h' h).1 ▸ t₁, (line_mul_inj h' h).2 ▸ t₂)
  invFun pair := .mul k w₁ w₂ hne h pair.1 pair.2
  left_inv t := by
    cases t with
    | here => exact absurd rfl hne
    | addLeft _ _ _ _ ha _ => rw [h] at ha; cases ha
    | addRight _ _ _ _ ha _ => rw [h] at ha; cases ha
    | mul _ w₁' w₂' _ h' t₁ t₂ => obtain ⟨rfl, rfl⟩ := line_mul_inj h' h; rfl
  right_inv pair := by cases pair; rfl

/-- Every pair of wires has finitely many `v`-snipped parse-trees rooted at `u`. -/
@[instance_reducible]
noncomputable def snippedParseTreeFintype (p : Program (arithSignature K) n g)
    (v u : Wire n g) : Fintype (SnippedParseTree p v u) :=
  if hEq : u = v then
    hEq.symm ▸ Fintype.ofEquiv PUnit (snippedSelfEquiv p v).symm
  else
    match u, hEq with
    | .input i, hne => Fintype.ofEquiv PEmpty (snippedInputNeEquiv p v i hne).symm
    | .gate k, hne =>
      match hl : p.lines k with
      | ⟨.const c, _⟩ =>
        Fintype.ofEquiv PEmpty (snippedConstNeEquiv p v k c hne (by rw [hl])).symm
      | ⟨.add, ws⟩ =>
        have hline : p.lines k = ⟨.add, ![ws 0, ws 1]⟩ :=
          hl.trans (congrArg (Line.mk (σ := arithSignature K) .add) (fin2_eq_vecCons ws))
        have _ := (wireRank_lt_of_line_add p k hline).1
        have _ := (wireRank_lt_of_line_add p k hline).2
        let _ := snippedParseTreeFintype p v (ws 0)
        let _ := snippedParseTreeFintype p v (ws 1)
        Fintype.ofEquiv _ (snippedAddNeEquiv p v k (ws 0) (ws 1) hne hline).symm
      | ⟨.mul, ws⟩ =>
        have hline : p.lines k = ⟨.mul, ![ws 0, ws 1]⟩ :=
          hl.trans (congrArg (Line.mk (σ := arithSignature K) .mul) (fin2_eq_vecCons ws))
        have _ := (wireRank_lt_of_line_mul p k hline).2
        let _ := parseTreeFintype p (ws 0)
        let _ := snippedParseTreeFintype p v (ws 1)
        Fintype.ofEquiv _ (snippedMulNeEquiv p v k (ws 0) (ws 1) hne hline).symm
termination_by wireRank u

/-! ### Reachability and gluing of parse-trees -/

/-- Reachability along rightmost-path edges: `v` appears on the rightmost path of at least one
parse-tree rooted at `u`. -/
@[expose] def RightReachable (p : Program (arithSignature K) n g) (u v : Wire n g) : Prop :=
  Nonempty (SnippedParseTree p v u)

/-- Gluing a `w`-snipped parse-tree rooted at `u` with a parse-tree rooted at `w` gives a
parse-tree rooted at `u` (proof of Observation 16). -/
def SnippedParseTree.glue {p : Program (arithSignature K) n g} {w : Wire n g} :
    {u : Wire n g} → SnippedParseTree p w u → ParseTree p w → ParseTree p u
  | _, .here, t' => t'
  | _, .addLeft k w₁ w₂ _ h t, t' => .addLeft k w₁ w₂ h (t.glue t')
  | _, .addRight k w₁ w₂ _ h t, t' => .addRight k w₁ w₂ h (t.glue t')
  | _, .mul k w₁ w₂ _ h t₁ t₂, t' => .mul k w₁ w₂ h t₁ (t₂.glue t')

/-- Gluing adds formal degree vectors. -/
theorem SnippedParseTree.degVec_glue {p : Program (arithSignature K) n g} {w u : Wire n g}
    (T₁ : SnippedParseTree p w u) (T₂ : ParseTree p w) :
    (T₁.glue T₂).degVec = T₁.degVec + T₂.degVec := by
  induction T₁ with
  | here => simp [glue, SnippedParseTree.degVec]
  | addLeft _ _ _ _ _ _ ih => exact ih
  | addRight _ _ _ _ _ _ ih => exact ih
  | mul _ _ _ _ _ t₁ _ ih =>
    simp only [glue, ParseTree.degVec, SnippedParseTree.degVec, ih, add_assoc]

/-- Gluing a `w`-snipped parse-tree rooted at `u` with a `v`-snipped parse-tree rooted at `w` gives
a `v`-snipped parse-tree rooted at `u` (proof of Observation 16). -/
def SnippedParseTree.glueSnipped {p : Program (arithSignature K) n g} {v w : Wire n g} :
    {u : Wire n g} → SnippedParseTree p w u → SnippedParseTree p v w → SnippedParseTree p v u
  | _, .here, t' => t'
  | _, .addLeft k w₁ w₂ _ h t, t' =>
    have hlt := (wireRank_lt_of_line_add p k h).1
    have hne' : Wire.gate k ≠ v := fun heq => by
      have h1 := t'.wireRank_le
      have h2 := t.wireRank_le
      rw [← heq] at h1
      omega
    .addLeft k w₁ w₂ hne' h (t.glueSnipped t')
  | _, .addRight k w₁ w₂ _ h t, t' =>
    have hlt := (wireRank_lt_of_line_add p k h).2
    have hne' : Wire.gate k ≠ v := fun heq => by
      have h1 := t'.wireRank_le
      have h2 := t.wireRank_le
      rw [← heq] at h1
      omega
    .addRight k w₁ w₂ hne' h (t.glueSnipped t')
  | _, .mul k w₁ w₂ _ h t₁ t₂, t' =>
    have hlt := (wireRank_lt_of_line_mul p k h).2
    have hne' : Wire.gate k ≠ v := fun heq => by
      have h1 := t'.wireRank_le
      have h2 := t₂.wireRank_le
      rw [← heq] at h1
      omega
    .mul k w₁ w₂ hne' h t₁ (t₂.glueSnipped t')

/-- Gluing two snipped parse-trees adds their formal degree vectors. -/
theorem SnippedParseTree.degVec_glueSnipped {p : Program (arithSignature K) n g} {v w u : Wire n g}
    (T₁ : SnippedParseTree p w u) (T₂ : SnippedParseTree p v w) :
    (T₁.glueSnipped T₂).degVec = T₁.degVec + T₂.degVec := by
  induction T₁ with
  | here => simp [glueSnipped, SnippedParseTree.degVec]
  | addLeft _ _ _ _ _ _ ih => exact ih
  | addRight _ _ _ _ _ _ ih => exact ih
  | mul _ _ _ _ _ t₁ _ ih =>
    simp only [glueSnipped, SnippedParseTree.degVec, ih, add_assoc]

/-- `RightReachable` is reflexive. -/
theorem RightReachable.refl (p : Program (arithSignature K) n g) (u : Wire n g) :
    RightReachable p u u :=
  ⟨.here⟩

/-- `RightReachable` is transitive. -/
theorem RightReachable.trans {p : Program (arithSignature K) n g} {u w v : Wire n g}
    (h₁ : RightReachable p u w) (h₂ : RightReachable p w v) : RightReachable p u v :=
  let ⟨t₁⟩ := h₁
  let ⟨t₂⟩ := h₂
  ⟨t₁.glueSnipped t₂⟩

/-- No wire other than `.input i` is right-reachable from `.input i`. -/
theorem not_rightReachable_input_of_ne (p : Program (arithSignature K) n g) (i : Fin n)
    {v : Wire n g} (hne : Wire.input i ≠ v) : ¬ RightReachable p (.input i) v := by
  rintro ⟨T⟩
  cases T
  exact hne rfl

/-- No wire other than `.gate k` is right-reachable from a constant gate `k`. -/
theorem not_rightReachable_const_of_ne (p : Program (arithSignature K) n g) (k : Fin g)
    {v : Wire n g} {c : K} (hne : Wire.gate k ≠ v) (h : (p.lines k).op = .const c) :
    ¬ RightReachable p (.gate k) v := by
  rintro ⟨T⟩
  cases T with
  | here => exact hne rfl
  | addLeft _ _ _ _ h' _ => rw [h'] at h; cases h
  | addRight _ _ _ _ h' _ => rw [h'] at h; cases h
  | mul _ _ _ _ h' _ _ => rw [h'] at h; cases h

/-- Both children of an addition gate are right-reachable from the gate. -/
theorem rightReachable_add_children (p : Program (arithSignature K) n g) (k : Fin g)
    {w₁ w₂ : Wire n g} (h : p.lines k = ⟨.add, ![w₁, w₂]⟩) :
    RightReachable p (.gate k) w₁ ∧ RightReachable p (.gate k) w₂ := by
  have hlt := wireRank_lt_of_line_add p k h
  have hne₁ : Wire.gate k ≠ w₁ := fun heq => by rw [heq] at hlt; omega
  have hne₂ : Wire.gate k ≠ w₂ := fun heq => by rw [heq] at hlt; omega
  exact ⟨⟨.addLeft k w₁ w₂ hne₁ h .here⟩, ⟨.addRight k w₁ w₂ hne₂ h .here⟩⟩

/-- The right child of a multiplication gate is right-reachable from the gate. -/
theorem rightReachable_mul_right (p : Program (arithSignature K) n g) (k : Fin g)
    {w₁ w₂ : Wire n g} (h : p.lines k = ⟨.mul, ![w₁, w₂]⟩) :
    RightReachable p (.gate k) w₂ := by
  have hlt := (wireRank_lt_of_line_mul p k h).2
  have hne : Wire.gate k ≠ w₂ := fun heq => by rw [heq] at hlt; omega
  obtain ⟨t₁⟩ := parseTree_nonempty p w₁
  exact ⟨.mul k w₁ w₂ hne h t₁ .here⟩

/-! ### Definition 11 (`wireVar`, `quotientVar`), Definition 13 (`gateQuotient`), Lemma 14 -/

/-- **Definition 11 (`Var(u)`)**: coordinatewise maximum $x_i$-degree over all parse-trees rooted
at `u`. -/
noncomputable def wireVar (p : Program (arithSignature K) n g) (u : Wire n g) : Fin n → ℕ :=
  let _ := parseTreeFintype p u
  fun i => Finset.univ.sup fun T : ParseTree p u => T.degVec i

/-- **Definition 11 (`Var(u : v)`)**: coordinatewise maximum $x_i$-degree over all `v`-snipped
parse-trees rooted at `u`. -/
noncomputable def quotientVar (p : Program (arithSignature K) n g) (u v : Wire n g) : Fin n → ℕ :=
  let _ := snippedParseTreeFintype p v u
  fun i => Finset.univ.sup fun T : SnippedParseTree p v u => T.degVec i

/-- `wireVar p u i` is independent of the choice of `Fintype` instance. -/
theorem wireVar_eq_sup (p : Program (arithSignature K) n g) (u : Wire n g)
    [Fintype (ParseTree p u)] (i : Fin n) :
    wireVar p u i = Finset.univ.sup fun T : ParseTree p u => T.degVec i := by
  unfold wireVar
  exact congrArg (fun inst : Fintype (ParseTree p u) =>
    (@Finset.univ _ inst).sup fun T : ParseTree p u => T.degVec i) (Subsingleton.elim _ _)

/-- `quotientVar p u v i` is independent of the choice of `Fintype` instance. -/
theorem quotientVar_eq_sup (p : Program (arithSignature K) n g) (u v : Wire n g)
    [Fintype (SnippedParseTree p v u)] (i : Fin n) :
    quotientVar p u v i = Finset.univ.sup fun T : SnippedParseTree p v u => T.degVec i := by
  unfold quotientVar
  exact congrArg (fun inst : Fintype (SnippedParseTree p v u) =>
    (@Finset.univ _ inst).sup fun T : SnippedParseTree p v u => T.degVec i) (Subsingleton.elim _ _)

/-- Every parse-tree rooted at `u` has degree vector bounded by `wireVar p u`. -/
theorem ParseTree.degVec_le_wireVar {p : Program (arithSignature K) n g} {u : Wire n g}
    (T : ParseTree p u) : T.degVec ≤ wireVar p u := by
  let _ := parseTreeFintype p u
  intro i
  rw [wireVar_eq_sup]
  exact Finset.le_sup (f := fun T : ParseTree p u => T.degVec i) (Finset.mem_univ T)

/-- Every `v`-snipped parse-tree rooted at `u` has degree vector bounded by `quotientVar p u v`. -/
theorem SnippedParseTree.degVec_le_quotientVar {p : Program (arithSignature K) n g}
    {v u : Wire n g} (T : SnippedParseTree p v u) : T.degVec ≤ quotientVar p u v := by
  let _ := snippedParseTreeFintype p v u
  intro i
  rw [quotientVar_eq_sup]
  exact Finset.le_sup (f := fun T : SnippedParseTree p v u => T.degVec i) (Finset.mem_univ T)

/-- **Definition 13 (Gate Quotient `[u : v]`)**: defined inductively along the topological order
of the circuit. -/
noncomputable def gateQuotient [CommSemiring K] (p : Program (arithSignature K) n g)
    (u v : Wire n g) : MvPolynomial (Fin n) K :=
  if u = v then 1
  else
    match u with
    | .input _ => 0
    | .gate k =>
      match _h : p.lines k with
      | ⟨.const _, _⟩ => 0
      | ⟨.add, ws⟩ =>
        gateQuotient p (ws 0) v + gateQuotient p (ws 1) v
      | ⟨.mul, ws⟩ =>
        wirePoly p (ws 0) * gateQuotient p (ws 1) v
termination_by wireRank u
decreasing_by
  · exact (wireRank_lt_of_line_add p k (w₁ := ws 0) (w₂ := ws 1)
      (_h.trans (congrArg (Line.mk (σ := arithSignature K) .add) (fin2_eq_vecCons ws)))).1
  · exact (wireRank_lt_of_line_add p k (w₁ := ws 0) (w₂ := ws 1)
      (_h.trans (congrArg (Line.mk (σ := arithSignature K) .add) (fin2_eq_vecCons ws)))).2
  · exact (wireRank_lt_of_line_mul p k (w₁ := ws 0) (w₂ := ws 1)
      (_h.trans (congrArg (Line.mk (σ := arithSignature K) .mul) (fin2_eq_vecCons ws)))).2

/-- `[u : u] = 1` (Definition 13, clause 1). -/
@[simp] theorem gateQuotient_self [CommSemiring K] (p : Program (arithSignature K) n g)
    (u : Wire n g) : gateQuotient p u u = 1 := by
  rw [gateQuotient.eq_def]
  simp

/-- `[x_i : v] = 0` when `x_i ≠ v`. -/
theorem gateQuotient_input_of_ne [CommSemiring K] (p : Program (arithSignature K) n g)
    (i : Fin n) (v : Wire n g) (hne : Wire.input i ≠ v) :
    gateQuotient p (.input i) v = 0 := by
  rw [gateQuotient.eq_def]
  simp [hne]

/-- `[c : v] = 0` for a constant gate `k ≠ v`. -/
theorem gateQuotient_const_of_ne [CommSemiring K] (p : Program (arithSignature K) n g)
    (k : Fin g) (v : Wire n g) (c : K) (hne : Wire.gate k ≠ v)
    (h : (p.lines k).op = .const c) : gateQuotient p (.gate k) v = 0 := by
  rw [gateQuotient.eq_def]
  simp only [hne, ↓reduceIte]
  split
  · rfl
  · next ws h' => rw [h'] at h; cases h
  · next ws h' => rw [h'] at h; cases h

/-- `[u : v] = [u₁ : v] + [u₂ : v]` for an addition gate `u ≠ v` (Definition 13, clause 2). -/
theorem gateQuotient_add_of_ne [CommSemiring K] (p : Program (arithSignature K) n g)
    (k : Fin g) (v w₁ w₂ : Wire n g) (hne : Wire.gate k ≠ v)
    (h : p.lines k = ⟨.add, ![w₁, w₂]⟩) :
    gateQuotient p (.gate k) v = gateQuotient p w₁ v + gateQuotient p w₂ v := by
  rw [gateQuotient.eq_def]
  simp only [hne, ↓reduceIte]
  split
  · next c ws h' => rw [h] at h'; cases h'
  · next ws h' =>
    have hws : ws = ![w₁, w₂] := eq_of_heq (Line.mk.inj (h'.symm.trans h)).2
    simp [hws]
  · next ws h' => rw [h] at h'; cases h'

/-- `[u : v] = [u_L] · [u_R : v]` for a multiplication gate `u ≠ v` (Definition 13, clause 3). -/
theorem gateQuotient_mul_of_ne [CommSemiring K] (p : Program (arithSignature K) n g)
    (k : Fin g) (v w₁ w₂ : Wire n g) (hne : Wire.gate k ≠ v)
    (h : p.lines k = ⟨.mul, ![w₁, w₂]⟩) :
    gateQuotient p (.gate k) v = wirePoly p w₁ * gateQuotient p w₂ v := by
  rw [gateQuotient.eq_def]
  simp only [hne, ↓reduceIte]
  split
  · next c ws h' => rw [h] at h'; cases h'
  · next ws h' => rw [h] at h'; cases h'
  · next ws h' =>
    have hws : ws = ![w₁, w₂] := eq_of_heq (Line.mk.inj (h'.symm.trans h)).2
    simp [hws]

/-- **Lemma 14 (part 1)**: the polynomial `[u]` is the sum of values of all parse-trees rooted at
`u`. -/
theorem sum_parseTree_val_eq_wirePoly [CommSemiring K] (p : Program (arithSignature K) n g)
    (u : Wire n g) [Fintype (ParseTree p u)] :
    ∑ T : ParseTree p u, T.val = wirePoly p u := by
  have haux : ∀ r : ℕ, ∀ w : Wire n g, wireRank w = r →
      ∀ [Fintype (ParseTree p w)], ∑ T : ParseTree p w, T.val = wirePoly p w := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      intro w hr _
      cases w with
      | input i =>
        rw [Fintype.sum_equiv (parseTreeInputEquiv p i) _ (fun _ => MvPolynomial.X i)
          (fun t => by cases t; rfl)]
        simp
      | gate k =>
        cases hop : (p.lines k).op with
        | const c =>
          rw [Fintype.sum_equiv (parseTreeConstEquiv p k c hop) _ (fun _ => MvPolynomial.C c)
            (fun t => by
              cases t with
              | const _ c' h' =>
                have hc : c' = c := ArithOp.const.inj (h'.symm.trans hop)
                subst hc; rfl
              | addLeft _ _ _ h' _ => rw [h'] at hop; cases hop
              | addRight _ _ _ h' _ => rw [h'] at hop; cases hop
              | mul _ _ _ h' _ _ => rw [h'] at hop; cases hop)]
          simp [wirePoly_const p k c hop]
        | add =>
          obtain ⟨w₁, w₂, hline⟩ := line_eq_add_vec hop
          have hlt := wireRank_lt_of_line_add p k hline
          let _ := parseTreeFintype p w₁
          let _ := parseTreeFintype p w₂
          let e := parseTreeAddEquiv p k w₁ w₂ hline
          rw [Fintype.sum_equiv e _ (Sum.elim ParseTree.val ParseTree.val) (fun t => by
            cases t with
            | const _ _ hc => rw [hline] at hc; cases hc
            | addLeft _ w₁' w₂' h' t₁ =>
              obtain ⟨rfl, rfl⟩ := line_add_inj h' hline
              simp [e, parseTreeAddEquiv, ParseTree.val]
            | addRight _ w₁' w₂' h' t₂ =>
              obtain ⟨rfl, rfl⟩ := line_add_inj h' hline
              simp [e, parseTreeAddEquiv, ParseTree.val]
            | mul _ _ _ hm _ _ => rw [hline] at hm; cases hm)]
          rw [Fintype.sum_sum_type]
          simp only [Sum.elim_inl, Sum.elim_inr]
          rw [ih _ (hr ▸ hlt.1) w₁ rfl, ih _ (hr ▸ hlt.2) w₂ rfl,
            wirePoly_add p k w₁ w₂ hline]
        | mul =>
          obtain ⟨w₁, w₂, hline⟩ := line_eq_mul_vec hop
          have hlt := wireRank_lt_of_line_mul p k hline
          let _ := parseTreeFintype p w₁
          let _ := parseTreeFintype p w₂
          let e := parseTreeMulEquiv p k w₁ w₂ hline
          rw [Fintype.sum_equiv e _ (fun pair => pair.1.val * pair.2.val) (fun t => by
            cases t with
            | const _ _ hc => rw [hline] at hc; cases hc
            | addLeft _ _ _ ha _ => rw [hline] at ha; cases ha
            | addRight _ _ _ ha _ => rw [hline] at ha; cases ha
            | mul _ w₁' w₂' h' t₁ t₂ =>
              obtain ⟨rfl, rfl⟩ := line_mul_inj h' hline
              simp [e, parseTreeMulEquiv, ParseTree.val])]
          rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum, ih _ (hr ▸ hlt.1) w₁ rfl,
            ih _ (hr ▸ hlt.2) w₂ rfl, wirePoly_mul p k w₁ w₂ hline]
  exact haux (wireRank u) u rfl

/-- **Lemma 14 (part 2)**: the gate quotient `[u : v]` is the sum of values of all `v`-snipped
parse-trees rooted at `u`. -/
theorem sum_snippedParseTree_val_eq_gateQuotient [CommSemiring K]
    (p : Program (arithSignature K) n g) (u v : Wire n g) [Fintype (SnippedParseTree p v u)] :
    ∑ T : SnippedParseTree p v u, T.val = gateQuotient p u v := by
  have haux : ∀ r : ℕ, ∀ w : Wire n g, wireRank w = r →
      ∀ [Fintype (SnippedParseTree p v w)],
      ∑ T : SnippedParseTree p v w, T.val = gateQuotient p w v := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      intro w hr _
      by_cases hEq : w = v
      · subst hEq
        rw [Fintype.sum_equiv (snippedSelfEquiv p w) _ (fun _ => 1) (fun t => by
          cases t with
          | here => rfl
          | addLeft _ _ _ hne _ _ => exact absurd rfl hne
          | addRight _ _ _ hne _ _ => exact absurd rfl hne
          | mul _ _ _ hne _ _ _ => exact absurd rfl hne)]
        simp
      · cases w with
        | input i =>
          rw [Fintype.sum_equiv (snippedInputNeEquiv p v i hEq) _ (fun e => e.elim)
            (fun t => by cases t; exact absurd rfl hEq)]
          simp [gateQuotient_input_of_ne p i v hEq]
        | gate k =>
          cases hop : (p.lines k).op with
          | const c =>
            rw [Fintype.sum_equiv (snippedConstNeEquiv p v k c hEq hop) _ (fun e => e.elim)
              (fun t => by
                cases t with
                | here => exact absurd rfl hEq
                | addLeft _ _ _ _ h' _ => rw [h'] at hop; cases hop
                | addRight _ _ _ _ h' _ => rw [h'] at hop; cases hop
                | mul _ _ _ _ h' _ _ => rw [h'] at hop; cases hop)]
            simp [gateQuotient_const_of_ne p k v c hEq hop]
          | add =>
            obtain ⟨w₁, w₂, hline⟩ := line_eq_add_vec hop
            have hlt := wireRank_lt_of_line_add p k hline
            let _ := snippedParseTreeFintype p v w₁
            let _ := snippedParseTreeFintype p v w₂
            let e := snippedAddNeEquiv p v k w₁ w₂ hEq hline
            rw [Fintype.sum_equiv e _ (Sum.elim SnippedParseTree.val SnippedParseTree.val)
              (fun t => by
                cases t with
                | here => exact absurd rfl hEq
                | addLeft _ w₁' w₂' _ h' t₁ =>
                  obtain ⟨rfl, rfl⟩ := line_add_inj h' hline
                  simp [e, snippedAddNeEquiv, SnippedParseTree.val]
                | addRight _ w₁' w₂' _ h' t₂ =>
                  obtain ⟨rfl, rfl⟩ := line_add_inj h' hline
                  simp [e, snippedAddNeEquiv, SnippedParseTree.val]
                | mul _ _ _ _ hm _ _ => rw [hline] at hm; cases hm)]
            rw [Fintype.sum_sum_type]
            simp only [Sum.elim_inl, Sum.elim_inr]
            rw [ih _ (hr ▸ hlt.1) w₁ rfl, ih _ (hr ▸ hlt.2) w₂ rfl,
              gateQuotient_add_of_ne p k v w₁ w₂ hEq hline]
          | mul =>
            obtain ⟨w₁, w₂, hline⟩ := line_eq_mul_vec hop
            have hlt := wireRank_lt_of_line_mul p k hline
            let _ := parseTreeFintype p w₁
            let _ := snippedParseTreeFintype p v w₂
            let e := snippedMulNeEquiv p v k w₁ w₂ hEq hline
            rw [Fintype.sum_equiv e _ (fun pair => pair.1.val * pair.2.val) (fun t => by
              cases t with
              | here => exact absurd rfl hEq
              | addLeft _ _ _ _ ha _ => rw [hline] at ha; cases ha
              | addRight _ _ _ _ ha _ => rw [hline] at ha; cases ha
              | mul _ w₁' w₂' _ h' t₁ t₂ =>
                obtain ⟨rfl, rfl⟩ := line_mul_inj h' hline
                simp [e, snippedMulNeEquiv, SnippedParseTree.val])]
            rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum,
              sum_parseTree_val_eq_wirePoly p w₁, ih _ (hr ▸ hlt.2) w₂ rfl,
              gateQuotient_mul_of_ne p k v w₁ w₂ hEq hline]
  exact haux (wireRank u) u rfl

/-- If `v` is not right-reachable from `u`, then `[u : v] = 0` (Definition 13, clause 4). -/
theorem gateQuotient_eq_zero_of_not_rightReachable [CommSemiring K]
    (p : Program (arithSignature K) n g) {u v : Wire n g} (h : ¬ RightReachable p u v) :
    gateQuotient p u v = 0 := by
  let _ := snippedParseTreeFintype p v u
  rw [← sum_snippedParseTree_val_eq_gateQuotient p u v]
  have _ : IsEmpty (SnippedParseTree p v u) := not_nonempty_iff.mp h
  simp

/-- If `v` is not right-reachable from `u`, then `quotientVar p u v = 0`. -/
theorem quotientVar_eq_zero_of_not_rightReachable (p : Program (arithSignature K) n g)
    {u v : Wire n g} (h : ¬ RightReachable p u v) : quotientVar p u v = 0 := by
  let _ := snippedParseTreeFintype p v u
  funext i
  rw [quotientVar_eq_sup]
  have _ : IsEmpty (SnippedParseTree p v u) := not_nonempty_iff.mp h
  simp

/-- If `wireRank u < wireRank v`, then `v` is not right-reachable from `u`. -/
theorem not_rightReachable_of_wireRank_lt (p : Program (arithSignature K) n g) {u v : Wire n g}
    (h : wireRank u < wireRank v) : ¬ RightReachable p u v := by
  rintro ⟨T⟩
  have := T.wireRank_le
  omega

/-- Every monomial in the support of `[u]` is coordinatewise bounded by `wireVar p u`. -/
theorem mem_support_wirePoly_le_wireVar [CommSemiring K] (p : Program (arithSignature K) n g)
    (u : Wire n g) {m : Fin n →₀ ℕ} (hm : m ∈ (wirePoly p u).support) (i : Fin n) :
    m i ≤ wireVar p u i := by
  let _ := parseTreeFintype p u
  rw [← sum_parseTree_val_eq_wirePoly p u] at hm
  obtain ⟨T, -, hT⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
  exact (T.mem_support_val_le hT i).trans (T.degVec_le_wireVar i)

/-- Every monomial in the support of `[u : v]` is coordinatewise bounded by `quotientVar p u v`. -/
theorem mem_support_gateQuotient_le_quotientVar [CommSemiring K]
    (p : Program (arithSignature K) n g) (u v : Wire n g) {m : Fin n →₀ ℕ}
    (hm : m ∈ (gateQuotient p u v).support) (i : Fin n) :
    m i ≤ quotientVar p u v i := by
  let _ := snippedParseTreeFintype p v u
  rw [← sum_snippedParseTree_val_eq_gateQuotient p u v] at hm
  obtain ⟨T, -, hT⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
  exact (T.mem_support_val_le hT i).trans (T.degVec_le_quotientVar i)

/-! ### Observation 15 and Observation 16 -/

private theorem sup_univ_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (f : α → ℕ) (g : β → ℕ) (h : ∀ a, f a = g (e a)) :
    Finset.univ.sup f = Finset.univ.sup g := by
  apply le_antisymm
  · refine Finset.sup_le fun a _ => ?_
    rw [h a]
    exact Finset.le_sup (Finset.mem_univ (e a))
  · refine Finset.sup_le fun b _ => ?_
    have h' : g b = f (e.symm b) := by rw [h (e.symm b), e.apply_symm_apply]
    rw [h']
    exact Finset.le_sup (Finset.mem_univ (e.symm b))

private theorem sup_univ_sum {α β : Type*} [Fintype α] [Fintype β] (f : α → ℕ) (g : β → ℕ) :
    Finset.univ.sup (Sum.elim f g) = max (Finset.univ.sup f) (Finset.univ.sup g) := by
  apply le_antisymm
  · refine Finset.sup_le fun x _ => ?_
    cases x with
    | inl a => exact (Finset.le_sup (Finset.mem_univ a)).trans (le_max_left _ _)
    | inr b => exact (Finset.le_sup (Finset.mem_univ b)).trans (le_max_right _ _)
  · exact max_le
      (Finset.sup_le fun a _ =>
        (Finset.le_sup (f := Sum.elim f g) (Finset.mem_univ (Sum.inl a))))
      (Finset.sup_le fun b _ =>
        (Finset.le_sup (f := Sum.elim f g) (Finset.mem_univ (Sum.inr b))))

private theorem sup_univ_prod_add {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (f : α → ℕ) (g : β → ℕ) :
    Finset.univ.sup (fun x : α × β => f x.1 + g x.2) =
      Finset.univ.sup f + Finset.univ.sup g := by
  apply le_antisymm
  · refine Finset.sup_le fun x _ => Nat.add_le_add (Finset.le_sup (Finset.mem_univ x.1))
      (Finset.le_sup (Finset.mem_univ x.2))
  · obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty f
    obtain ⟨b, -, hb⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty g
    rw [ha, hb]
    exact Finset.le_sup (f := fun x : α × β => f x.1 + g x.2) (Finset.mem_univ (a, b))

/-- `Var(x_i) = e_i`. -/
@[simp] theorem wireVar_input (p : Program (arithSignature K) n g) (i : Fin n) :
    wireVar p (.input i) = Pi.single i 1 := by
  let _ := parseTreeFintype p (.input i)
  funext j
  rw [wireVar_eq_sup]
  rw [sup_univ_equiv (parseTreeInputEquiv p i) _ (fun _ => (Pi.single i 1 : Fin n → ℕ) j)
    (fun t => by cases t; rfl)]
  simp

/-- `Var(c) = 0` for a constant gate. -/
theorem wireVar_const (p : Program (arithSignature K) n g) (k : Fin g) (c : K)
    (h : (p.lines k).op = .const c) : wireVar p (.gate k) = 0 := by
  let _ := parseTreeFintype p (.gate k)
  funext j
  rw [wireVar_eq_sup]
  rw [sup_univ_equiv (parseTreeConstEquiv p k c h) _ (fun _ => 0) (fun t => by
    cases t with
    | const _ _ _ => rfl
    | addLeft _ _ _ h' _ => rw [h'] at h; cases h
    | addRight _ _ _ h' _ => rw [h'] at h; cases h
    | mul _ _ _ h' _ _ => rw [h'] at h; cases h)]
  simp

/-- **Observation 15 (bullet 3 for `Var`)**: at an addition gate `u = w₁ + w₂`,
`Var(u) = max(Var(w₁), Var(w₂))`. -/
theorem wireVar_add (p : Program (arithSignature K) n g) (k : Fin g) (w₁ w₂ : Wire n g)
    (h : p.lines k = ⟨.add, ![w₁, w₂]⟩) (i : Fin n) :
    wireVar p (.gate k) i = max (wireVar p w₁ i) (wireVar p w₂ i) := by
  let _ := parseTreeFintype p (.gate k)
  let _ := parseTreeFintype p w₁
  let _ := parseTreeFintype p w₂
  rw [wireVar_eq_sup, wireVar_eq_sup, wireVar_eq_sup]
  rw [sup_univ_equiv (parseTreeAddEquiv p k w₁ w₂ h) _
    (Sum.elim (fun t => t.degVec i) (fun t => t.degVec i)) (fun t => by
      cases t with
      | const _ _ hc => rw [h] at hc; cases hc
      | addLeft _ w₁' w₂' h' t₁ =>
        obtain ⟨rfl, rfl⟩ := line_add_inj h' h
        simp [parseTreeAddEquiv, ParseTree.degVec]
      | addRight _ w₁' w₂' h' t₂ =>
        obtain ⟨rfl, rfl⟩ := line_add_inj h' h
        simp [parseTreeAddEquiv, ParseTree.degVec]
      | mul _ _ _ hm _ _ => rw [h] at hm; cases hm)]
  exact sup_univ_sum _ _

/-- **Observation 15 (bullet 2 for `Var`)**: at a multiplication gate `u = w₁ × w₂`,
`Var(u) = Var(w₁) + Var(w₂)`. -/
theorem wireVar_mul (p : Program (arithSignature K) n g) (k : Fin g) (w₁ w₂ : Wire n g)
    (h : p.lines k = ⟨.mul, ![w₁, w₂]⟩) :
    wireVar p (.gate k) = wireVar p w₁ + wireVar p w₂ := by
  let _ := parseTreeFintype p (.gate k)
  let _ := parseTreeFintype p w₁
  let _ := parseTreeFintype p w₂
  have _ := parseTree_nonempty p w₁
  have _ := parseTree_nonempty p w₂
  funext i
  rw [Pi.add_apply, wireVar_eq_sup, wireVar_eq_sup, wireVar_eq_sup]
  rw [sup_univ_equiv (parseTreeMulEquiv p k w₁ w₂ h) _
    (fun pair => pair.1.degVec i + pair.2.degVec i) (fun t => by
      cases t with
      | const _ _ hc => rw [h] at hc; cases hc
      | addLeft _ _ _ ha _ => rw [h] at ha; cases ha
      | addRight _ _ _ ha _ => rw [h] at ha; cases ha
      | mul _ w₁' w₂' h' t₁ t₂ =>
        obtain ⟨rfl, rfl⟩ := line_mul_inj h' h
        simp [parseTreeMulEquiv, ParseTree.degVec])]
  exact sup_univ_prod_add (α := ParseTree p w₁) (β := ParseTree p w₂)
    (fun t => t.degVec i) (fun t => t.degVec i)

/-- **Observation 15 (bullet 1 for `Var`)**: `Var` is monotonically non-increasing from any gate
to any of its children. -/
theorem wireVar_child_le (p : Program (arithSignature K) n g) (k : Fin g)
    (a : Fin ((p.lines k).op.arity)) :
    wireVar p ((p.lines k).wires a) ≤ wireVar p (.gate k) := by
  have haux : ∀ (l : Line (arithSignature K) n g), p.lines k = l →
      ∀ (a : Fin l.op.arity), wireVar p (l.wires a) ≤ wireVar p (.gate k) := by
    rintro ⟨op, ws⟩ hl a
    cases op with
    | const c => exact a.elim0
    | add =>
      have hline : p.lines k = ⟨.add, ![ws 0, ws 1]⟩ :=
        hl.trans (congrArg (Line.mk (σ := arithSignature K) .add) (fin2_eq_vecCons ws))
      intro i
      rw [wireVar_add p k (ws 0) (ws 1) hline i]
      fin_cases a
      · exact le_max_left _ _
      · exact le_max_right _ _
    | mul =>
      have hline : p.lines k = ⟨.mul, ![ws 0, ws 1]⟩ :=
        hl.trans (congrArg (Line.mk (σ := arithSignature K) .mul) (fin2_eq_vecCons ws))
      intro i
      rw [wireVar_mul p k (ws 0) (ws 1) hline, Pi.add_apply]
      fin_cases a
      · exact Nat.le_add_right _ _
      · exact Nat.le_add_left _ _
  exact haux (p.lines k) rfl a

/-- `Var(v : v) = 0`. -/
@[simp] theorem quotientVar_self (p : Program (arithSignature K) n g) (v : Wire n g) :
    quotientVar p v v = 0 := by
  let _ := snippedParseTreeFintype p v v
  funext i
  rw [quotientVar_eq_sup]
  rw [sup_univ_equiv (snippedSelfEquiv p v) _ (fun _ => 0) (fun t => by
    cases t with
    | here => rfl
    | addLeft _ _ _ hne _ _ => exact absurd rfl hne
    | addRight _ _ _ hne _ _ => exact absurd rfl hne
    | mul _ _ _ hne _ _ _ => exact absurd rfl hne)]
  simp

/-- **Observation 15 (bullet 3 for `Var(u : v)`)**: at an addition gate `u = w₁ + w₂` with
`u ≠ v`, `Var(u : v) = max(Var(w₁ : v), Var(w₂ : v))`. -/
theorem quotientVar_add_of_ne (p : Program (arithSignature K) n g) (k : Fin g)
    (v w₁ w₂ : Wire n g) (hne : Wire.gate k ≠ v) (h : p.lines k = ⟨.add, ![w₁, w₂]⟩)
    (i : Fin n) :
    quotientVar p (.gate k) v i = max (quotientVar p w₁ v i) (quotientVar p w₂ v i) := by
  let _ := snippedParseTreeFintype p v (.gate k)
  let _ := snippedParseTreeFintype p v w₁
  let _ := snippedParseTreeFintype p v w₂
  rw [quotientVar_eq_sup, quotientVar_eq_sup, quotientVar_eq_sup]
  rw [sup_univ_equiv (snippedAddNeEquiv p v k w₁ w₂ hne h) _
    (Sum.elim (fun t => t.degVec i) (fun t => t.degVec i)) (fun t => by
      cases t with
      | here => exact absurd rfl hne
      | addLeft _ w₁' w₂' _ h' t₁ =>
        obtain ⟨rfl, rfl⟩ := line_add_inj h' h
        simp [snippedAddNeEquiv, SnippedParseTree.degVec]
      | addRight _ w₁' w₂' _ h' t₂ =>
        obtain ⟨rfl, rfl⟩ := line_add_inj h' h
        simp [snippedAddNeEquiv, SnippedParseTree.degVec]
      | mul _ _ _ _ hm _ _ => rw [h] at hm; cases hm)]
  exact sup_univ_sum _ _

/-- **Observation 15 (bullet 2 for `Var(u : v)`)**: at a multiplication gate `u = w₁ × w₂` with
`u ≠ v` and `RightReachable p w₂ v`, `Var(u : v) = Var(w₁) + Var(w₂ : v)`. -/
theorem quotientVar_mul_of_rightReachable (p : Program (arithSignature K) n g) (k : Fin g)
    (v w₁ w₂ : Wire n g) (hne : Wire.gate k ≠ v) (h : p.lines k = ⟨.mul, ![w₁, w₂]⟩)
    (hreach : RightReachable p w₂ v) :
    quotientVar p (.gate k) v = wireVar p w₁ + quotientVar p w₂ v := by
  let _ := snippedParseTreeFintype p v (.gate k)
  let _ := parseTreeFintype p w₁
  let _ := snippedParseTreeFintype p v w₂
  have _ := parseTree_nonempty p w₁
  have _ : Nonempty (SnippedParseTree p v w₂) := hreach
  funext i
  rw [Pi.add_apply, quotientVar_eq_sup, wireVar_eq_sup, quotientVar_eq_sup]
  rw [sup_univ_equiv (snippedMulNeEquiv p v k w₁ w₂ hne h) _
    (fun pair => pair.1.degVec i + pair.2.degVec i) (fun t => by
      cases t with
      | here => exact absurd rfl hne
      | addLeft _ _ _ _ ha _ => rw [h] at ha; cases ha
      | addRight _ _ _ _ ha _ => rw [h] at ha; cases ha
      | mul _ w₁' w₂' _ h' t₁ t₂ =>
        obtain ⟨rfl, rfl⟩ := line_mul_inj h' h
        simp [snippedMulNeEquiv, SnippedParseTree.degVec])]
  exact sup_univ_prod_add (α := ParseTree p w₁) (β := SnippedParseTree p v w₂)
    (fun t => t.degVec i) (fun t => t.degVec i)

/-- **Observation 15 (bullet 1 for `Var(u : v)` along rightmost-path edges)**: if `w` is
right-reachable from `u`, then `Var(w : v) ≤ Var(u : v)`. -/
theorem quotientVar_le_of_rightReachable (p : Program (arithSignature K) n g)
    {u w v : Wire n g} (h : RightReachable p u w) :
    quotientVar p w v ≤ quotientVar p u v := by
  obtain ⟨T₁⟩ := h
  intro i
  by_cases hreach : RightReachable p w v
  · obtain ⟨T₂⟩ := hreach
    let _ := snippedParseTreeFintype p v w
    have _ : Nonempty (SnippedParseTree p v w) := ⟨T₂⟩
    rw [quotientVar_eq_sup]
    refine Finset.sup_le fun T _ => ?_
    have hglue := (T₁.glueSnipped T).degVec_le_quotientVar i
    rw [T₁.degVec_glueSnipped T, Pi.add_apply] at hglue
    exact Nat.le_trans (Nat.le_add_left _ _) hglue
  · rw [quotientVar_eq_zero_of_not_rightReachable p hreach]
    exact Nat.zero_le _

/-- `Var` is monotonically non-increasing along rightmost-path reachability. -/
theorem wireVar_le_of_rightReachable (p : Program (arithSignature K) n g)
    {u w : Wire n g} (h : RightReachable p u w) :
    wireVar p w ≤ wireVar p u := by
  obtain ⟨T₁⟩ := h
  let _ := parseTreeFintype p w
  intro i
  rw [wireVar_eq_sup]
  refine Finset.sup_le fun T _ => ?_
  have hglue := (T₁.glue T).degVec_le_wireVar i
  rw [T₁.degVec_glue T, Pi.add_apply] at hglue
  exact Nat.le_trans (Nat.le_add_left _ _) hglue

/-- **Observation 16 (equation 1)**: if `w` appears on the rightmost path of some parse-tree
rooted at `u`, then `Var(u : w) + Var(w) ≤ Var(u)`. -/
theorem quotientVar_add_wireVar_le (p : Program (arithSignature K) n g) {u w : Wire n g}
    (h : RightReachable p u w) :
    quotientVar p u w + wireVar p w ≤ wireVar p u := by
  let _ := snippedParseTreeFintype p w u
  let _ := parseTreeFintype p w
  have _ : Nonempty (SnippedParseTree p w u) := h
  have _ := parseTree_nonempty p w
  intro i
  rw [Pi.add_apply, quotientVar_eq_sup, wireVar_eq_sup]
  obtain ⟨T₁, -, hT₁⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun T : SnippedParseTree p w u =>
      T.degVec i)
  obtain ⟨T₂, -, hT₂⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun T : ParseTree p w =>
      T.degVec i)
  rw [hT₁, hT₂]
  have hglue := (T₁.glue T₂).degVec_le_wireVar i
  rwa [T₁.degVec_glue T₂, Pi.add_apply] at hglue

/-- **Observation 16 (equation 2)**: if `w` appears on the rightmost path of some `v`-snipped
parse-tree rooted at `u`, then `Var(u : w) + Var(w : v) ≤ Var(u : v)`. -/
theorem quotientVar_add_quotientVar_le (p : Program (arithSignature K) n g) {u w v : Wire n g}
    (huw : RightReachable p u w) (hwv : RightReachable p w v) :
    quotientVar p u w + quotientVar p w v ≤ quotientVar p u v := by
  let _ := snippedParseTreeFintype p w u
  let _ := snippedParseTreeFintype p v w
  have _ : Nonempty (SnippedParseTree p w u) := huw
  have _ : Nonempty (SnippedParseTree p v w) := hwv
  intro i
  rw [Pi.add_apply, quotientVar_eq_sup, quotientVar_eq_sup]
  obtain ⟨T₁, -, hT₁⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun T : SnippedParseTree p w u =>
      T.degVec i)
  obtain ⟨T₂, -, hT₂⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun T : SnippedParseTree p v w =>
      T.degVec i)
  rw [hT₁, hT₂]
  have hglue := (T₁.glueSnipped T₂).degVec_le_quotientVar i
  rwa [T₁.degVec_glueSnipped T₂, Pi.add_apply] at hglue

/-! ### Definition 17 and Remark 12 (Right-Heavy Normalization) for fan-in-2 programs -/

/-- **Definition 17** for a fan-in-2 arithmetic program: every gate has formal degree at most `k`
in every variable. -/
def ArithProgramIsMultiKic (p : Program (arithSignature K) n g) (k : ℕ) : Prop :=
  ∀ j : Fin g, ∀ i : Fin n, wireVar p (.gate j) i ≤ k

/-- Constructor for `ArithProgramIsMultiKic`. -/
theorem arithProgramIsMultiKic_mk {p : Program (arithSignature K) n g} {k : ℕ}
    (h : ∀ j : Fin g, ∀ i : Fin n, wireVar p (.gate j) i ≤ k) :
    ArithProgramIsMultiKic p k :=
  h

/-- Every gate of a syntactically multi-`k`-ic fan-in-2 program has formal degree at most `k`. -/
theorem ArithProgramIsMultiKic.gate_le {p : Program (arithSignature K) n g} {k : ℕ}
    (hp : ArithProgramIsMultiKic p k) (j : Fin g) (i : Fin n) :
    wireVar p (.gate j) i ≤ k :=
  hp j i

/-- **Definition 17** for a fan-in-2 arithmetic circuit. -/
def ArithCircuitIsMultiKic (C : Circuit (arithSignature K) n 1) (k : ℕ) : Prop :=
  ArithProgramIsMultiKic C.program k ∧ ∀ i : Fin n, wireVar C.program (C.outputs 0) i ≤ k

/-- Constructor for `ArithCircuitIsMultiKic`. -/
theorem arithCircuitIsMultiKic_mk {C : Circuit (arithSignature K) n 1} {k : ℕ}
    (hp : ArithProgramIsMultiKic C.program k)
    (ho : ∀ i : Fin n, wireVar C.program (C.outputs 0) i ≤ k) :
    ArithCircuitIsMultiKic C k :=
  ⟨hp, ho⟩

/-- Program-level multi-`k`-icity extracted from `ArithCircuitIsMultiKic`. -/
theorem ArithCircuitIsMultiKic.program_multiKic {C : Circuit (arithSignature K) n 1} {k : ℕ}
    (hC : ArithCircuitIsMultiKic C k) : ArithProgramIsMultiKic C.program k :=
  hC.1

/-- Output-wire degree bound extracted from `ArithCircuitIsMultiKic`. -/
theorem ArithCircuitIsMultiKic.out_le {C : Circuit (arithSignature K) n 1} {k : ℕ}
    (hC : ArithCircuitIsMultiKic C k) (i : Fin n) :
    wireVar C.program (C.outputs 0) i ≤ k :=
  hC.2 i

/-- **Remark 12 (Right-heavy circuits)**: at every multiplication gate `w = w_L × w_R`, we have
`|Var(w_L)| ≤ |Var(w_R)|`. -/
@[expose] def IsRightHeavy (p : Program (arithSignature K) n g) : Prop :=
  ∀ (k : Fin g) (w₁ w₂ : Wire n g), p.lines k = ⟨.mul, ![w₁, w₂]⟩ →
    varNorm (wireVar p w₁) ≤ varNorm (wireVar p w₂)

/-- The formal variable-degree interpretation on `arithSignature K`. -/
def arithVarInterpretation (K : Type u) (n : ℕ) :
    Interpretation (arithSignature K) (Fin n → ℕ)
  | .add, xs => fun i => max (xs 0 i) (xs 1 i)
  | .mul, xs => fun i => xs 0 i + xs 1 i
  | .const _, _ => 0

/-- Addition gates take the coordinatewise maximum under `arithVarInterpretation`. -/
@[simp] theorem arithVarInterpretation_add (xs : Fin 2 → Fin n → ℕ) (i : Fin n) :
    arithVarInterpretation K n .add xs i = max (xs 0 i) (xs 1 i) := by
  rfl

/-- Multiplication gates take the coordinatewise sum under `arithVarInterpretation`. -/
@[simp] theorem arithVarInterpretation_mul (xs : Fin 2 → Fin n → ℕ) (i : Fin n) :
    arithVarInterpretation K n .mul xs i = xs 0 i + xs 1 i := by
  rfl

/-- Constant gates have zero formal degree vector under `arithVarInterpretation`. -/
@[simp] theorem arithVarInterpretation_const (a : K) (xs : Fin 0 → Fin n → ℕ) :
    arithVarInterpretation K n (.const a) xs = 0 := by
  rfl

/-- `wireVar p` equals the program trace under `arithVarInterpretation`. -/
theorem wireVar_eq_trace (p : Program (arithSignature K) n g) :
    wireVar p = p.trace (arithVarInterpretation K n) (fun i => Pi.single i 1) := by
  refine Program.eq_trace_of_forall_gate (fun i => wireVar_input p i) (fun k => ?_)
  cases hl : p.lines k with
  | mk op ws =>
    cases op with
    | const c =>
      rw [wireVar_const p k c (by rw [hl])]
      rfl
    | add =>
      have hline : p.lines k = ⟨.add, ![ws 0, ws 1]⟩ :=
        hl.trans (congrArg (Line.mk (σ := arithSignature K) .add) (fin2_eq_vecCons ws))
      funext i
      rw [wireVar_add p k (ws 0) (ws 1) hline i]
      rfl
    | mul =>
      have hline : p.lines k = ⟨.mul, ![ws 0, ws 1]⟩ :=
        hl.trans (congrArg (Line.mk (σ := arithSignature K) .mul) (fin2_eq_vecCons ws))
      rw [wireVar_mul p k (ws 0) (ws 1) hline]
      rfl

/-- Appending a gate preserves `wireVar` of all earlier wires. -/
theorem wireVar_gate_castSucc (p : Program (arithSignature K) n g)
    (line : Line (arithSignature K) n g) (w : Wire n g) :
    wireVar (p.gate line) w.castSucc = wireVar p w := by
  rw [wireVar_eq_trace, wireVar_eq_trace]
  exact Program.trace_gate_castSucc p line _ _ w

private noncomputable def orientLine (p : Program (arithSignature K) n g)
    (line : Line (arithSignature K) n g) : Line (arithSignature K) n g :=
  match line with
  | ⟨.mul, ws⟩ =>
    if varNorm (wireVar p (ws 1)) < varNorm (wireVar p (ws 0)) then
      ⟨.mul, ![ws 1, ws 0]⟩
    else
      ⟨.mul, ws⟩
  | l => l

/-- **Remark 12**: transform any fan-in-2 arithmetic program into a right-heavy program of the exact
same size computing the same polynomials with the same `wireVar` at every wire. -/
noncomputable def makeRightHeavy :
    {g : ℕ} → Program (arithSignature K) n g → Program (arithSignature K) n g
  | _, .empty => .empty
  | _, .gate p line =>
    let p' := makeRightHeavy p
    p'.gate (orientLine p' line)

/-- `makeRightHeavy` preserves `wireVar` at every wire. -/
theorem wireVar_makeRightHeavy (p : Program (arithSignature K) n g) (w : Wire n g) :
    wireVar (makeRightHeavy p) w = wireVar p w := by
  induction p with
  | empty =>
    cases w with
    | input i => rfl
    | gate k => exact k.elim0
  | @gate g p line ih =>
    induction w using Wire.lastCases with
    | castSucc w =>
      simp only [makeRightHeavy, wireVar_gate_castSucc, ih]
    | last =>
      rw [wireVar_eq_trace, wireVar_eq_trace]
      simp only [makeRightHeavy, Program.trace_gate_last]
      cases line with
      | mk op ws =>
        cases op with
        | const c => rfl
        | add =>
          dsimp only [orientLine, arithVarInterpretation]
          funext i
          have h0 := ih (ws 0)
          have h1 := ih (ws 1)
          rw [wireVar_eq_trace, wireVar_eq_trace] at h0 h1
          simp [h0, h1]
        | mul =>
          by_cases hcond :
              varNorm (wireVar (makeRightHeavy p) (ws 1)) <
                varNorm (wireVar (makeRightHeavy p) (ws 0))
          · have hor : orientLine (makeRightHeavy p) ⟨.mul, ws⟩ = ⟨.mul, ![ws 1, ws 0]⟩ := by
              simp [orientLine, hcond]
            rw [hor]
            dsimp only [arithVarInterpretation]
            funext i
            have h0 := ih (ws 0)
            have h1 := ih (ws 1)
            rw [wireVar_eq_trace, wireVar_eq_trace] at h0 h1
            simp [h0, h1, Nat.add_comm]
          · have hor : orientLine (makeRightHeavy p) ⟨.mul, ws⟩ = ⟨.mul, ws⟩ := by
              simp [orientLine, hcond]
            rw [hor]
            dsimp only [arithVarInterpretation]
            funext i
            have h0 := ih (ws 0)
            have h1 := ih (ws 1)
            rw [wireVar_eq_trace, wireVar_eq_trace] at h0 h1
            simp [h0, h1]

/-- `makeRightHeavy` preserves `wirePoly` at every wire. -/
theorem wirePoly_makeRightHeavy [CommSemiring K] (p : Program (arithSignature K) n g)
    (w : Wire n g) : wirePoly (makeRightHeavy p) w = wirePoly p w := by
  induction p with
  | empty =>
    cases w with
    | input i => rfl
    | gate k => exact k.elim0
  | @gate g p line ih =>
    induction w using Wire.lastCases with
    | castSucc w =>
      simp only [makeRightHeavy, wirePoly, Program.trace_gate_castSucc]
      exact ih w
    | last =>
      simp only [makeRightHeavy, wirePoly, Program.trace_gate_last]
      cases line with
      | mk op ws =>
        cases op with
        | const c => rfl
        | add =>
          dsimp only [orientLine, arithInterpretationWith]
          have h0 := ih (ws 0)
          have h1 := ih (ws 1)
          simp only [wirePoly] at h0 h1
          rw [h0, h1]
        | mul =>
          by_cases hcond :
              varNorm (wireVar (makeRightHeavy p) (ws 1)) <
                varNorm (wireVar (makeRightHeavy p) (ws 0))
          · have hor : orientLine (makeRightHeavy p) ⟨.mul, ws⟩ = ⟨.mul, ![ws 1, ws 0]⟩ := by
              simp [orientLine, hcond]
            rw [hor]
            dsimp only [arithInterpretationWith]
            have h0 := ih (ws 0)
            have h1 := ih (ws 1)
            simp only [wirePoly] at h0 h1
            simp [h0, h1, mul_comm]
          · have hor : orientLine (makeRightHeavy p) ⟨.mul, ws⟩ = ⟨.mul, ws⟩ := by
              simp [orientLine, hcond]
            rw [hor]
            dsimp only [arithInterpretationWith]
            have h0 := ih (ws 0)
            have h1 := ih (ws 1)
            simp only [wirePoly] at h0 h1
            rw [h0, h1]

/-- `makeRightHeavy p` is right-heavy. -/
theorem isRightHeavy_makeRightHeavy (p : Program (arithSignature K) n g) :
    IsRightHeavy (makeRightHeavy p) := by
  induction p with
  | empty => intro k; exact k.elim0
  | @gate g p line ih =>
    intro k w₁ w₂ hline
    induction k using Fin.lastCases with
    | cast k =>
      simp only [makeRightHeavy, Program.lines_gate_castSucc] at hline
      have hcast : ∀ (l : Line (arithSignature K) n g),
          l.mapWires Wire.Renaming.castSucc = ⟨.mul, ![w₁, w₂]⟩ →
          ∃ u₁ u₂ : Wire n g, l = ⟨.mul, ![u₁, u₂]⟩ ∧ u₁.castSucc = w₁ ∧ u₂.castSucc = w₂ := by
        intro l hl
        cases l with
        | mk op ws =>
          have hop : op = .mul := (Line.mk.inj hl).1
          subst hop
          have hws : Wire.Renaming.castSucc ∘ ws = ![w₁, w₂] := eq_of_heq (Line.mk.inj hl).2
          refine ⟨ws 0, ws 1,
            congrArg (Line.mk (σ := arithSignature K) .mul) (fin2_eq_vecCons ws), ?_, ?_⟩
          · simpa using congrFun hws 0
          · simpa using congrFun hws 1
      obtain ⟨u₁, u₂, hu, hw₁, hw₂⟩ := hcast _ hline
      subst hw₁; subst hw₂
      simp only [makeRightHeavy, wireVar_gate_castSucc]
      exact ih k u₁ u₂ hu
    | last =>
      simp only [makeRightHeavy, Program.lines_gate_last] at hline
      cases line with
      | mk op ws =>
        cases op with
        | const c => simp [orientLine, Line.mapWires] at hline
        | add => simp [orientLine, Line.mapWires] at hline
        | mul =>
          simp only [orientLine] at hline
          split_ifs at hline with hlt
          · have hws : Wire.Renaming.castSucc ∘ ![ws 1, ws 0] = ![w₁, w₂] :=
              eq_of_heq (Line.mk.inj hline).2
            have hw₁ : (ws 1).castSucc = w₁ := by simpa using congrFun hws 0
            have hw₂ : (ws 0).castSucc = w₂ := by simpa using congrFun hws 1
            subst hw₁; subst hw₂
            simp only [makeRightHeavy, wireVar_gate_castSucc]
            exact hlt.le
          · have hws : Wire.Renaming.castSucc ∘ ws = ![w₁, w₂] :=
              eq_of_heq (Line.mk.inj hline).2
            have hw₁ : (ws 0).castSucc = w₁ := by simpa using congrFun hws 0
            have hw₂ : (ws 1).castSucc = w₂ := by simpa using congrFun hws 1
            subst hw₁; subst hw₂
            simp only [makeRightHeavy, wireVar_gate_castSucc]
            omega

/-- `makeRightHeavy` preserves syntactic multi-`k`-icity. -/
theorem arithProgramIsMultiKic_makeRightHeavy {p : Program (arithSignature K) n g} {k : ℕ}
    (hp : ArithProgramIsMultiKic p k) : ArithProgramIsMultiKic (makeRightHeavy p) k := by
  intro j i
  rw [wireVar_makeRightHeavy]
  exact hp j i

end Papers.lipics_icalp_2019_78

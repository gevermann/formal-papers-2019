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

public import Cslib.Computability.Circuit.Simulation
public import Papers.lipics_icalp_2019_78.ParseTree
import CslibFrontier.Computability.Circuit.Simulation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort

/-!
# Circuit Transformations, Binarization, and Balanced-Circuit Predicates

This module provides the structural circuit transformations needed to connect unbounded fan-in
`SPCircuit`s with fan-in-2 `arithSignature` circuits and to feed balanced circuits into the
depth-reduction lemma (Lemma 21):

* `programOfLines`: a clean builder constructing a `Program σ n g` from a family of lines reading
  only inputs and strictly earlier gates.
* `spWirePoly`, `IsNonMulWire`, `IsProductBalanced`, `IsGateBalanced`, `HasBalancedStepOn`: wire
  polynomials and the two balancing notions (literal product-balancing and alternating sum-product
  balancing), together with a unified one-step expansion lemma valid for both.
* `exists_pruned_spCircuit` and `exists_binarized_arithCircuit`: pruning unreachable gates and
  simulating unbounded fan-in `SPCircuit`s by fan-in-2 `Circuit (arithSignature K) n 1`s of size
  at most `4 * spCircuitEdgeCount C + 1`, preserving both the computed polynomial and syntactic
  multi-`k`-icity.
-/

public section

namespace Papers.lipics_icalp_2019_78

open Cslib.Circuits Cslib.Circuits.Arithmetic

universe u

variable {K : Type u} {n g : ℕ}

/-! ### Program construction from indexed lines -/

/-- Widen a wire from `g₁` gates to `g₂` gates when `g₁ ≤ g₂`. -/
@[expose] def wireCastLE {n g₁ g₂ : ℕ} (h : g₁ ≤ g₂) : Wire n g₁ → Wire n g₂
  | .input i => .input i
  | .gate k => .gate (k.castLE h)

/-- `wireCastLE` fixes input wires. -/
@[simp] theorem wireCastLE_input {n g₁ g₂ : ℕ} (h : g₁ ≤ g₂) (i : Fin n) :
    wireCastLE h (.input i : Wire n g₁) = .input i := by
  rfl

/-- `wireCastLE` widens gate indices by `Fin.castLE`. -/
@[simp] theorem wireCastLE_gate {n g₁ g₂ : ℕ} (h : g₁ ≤ g₂) (k : Fin g₁) :
    wireCastLE h (.gate k : Wire n g₁) = .gate (k.castLE h) := by
  rfl

/-- Composing `wireCastLE` with `Wire.Renaming.castSucc` widens the bound by one. -/
theorem castSucc_comp_wireCastLE {n g₁ g₂ : ℕ} (h : g₁ ≤ g₂) (w : Wire n g₁) :
    Wire.Renaming.castSucc (wireCastLE h w) = wireCastLE (Nat.le_succ_of_le h) w := by
  cases w with
  | input i => rfl
  | gate k => rfl

/-- Build a `Program σ n g` from a family of lines where line `k` reads only inputs and gates
strictly preceding `k`. -/
def programOfLines {σ : Signature} {n : ℕ} :
    (g : ℕ) → (∀ k : Fin g, Line σ n k) → Program σ n g
  | 0, _ => .empty
  | g + 1, f => (programOfLines g fun k => f k.castSucc).gate (f (Fin.last g))

/-- The widened `k`-th line of `programOfLines g f` is `f k` widened by `wireCastLE`. -/
theorem programOfLines_lines {σ : Signature} {n : ℕ} :
    ∀ (g : ℕ) (f : ∀ k : Fin g, Line σ n k) (k : Fin g),
      (programOfLines g f).lines k = (f k).mapWires (wireCastLE (Nat.le_of_lt k.isLt))
  | 0, _, k => k.elim0
  | g + 1, f, k => by
    induction k using Fin.lastCases with
    | last =>
      rw [programOfLines, Program.lines_gate_last]
      refine Line.ext rfl (funext fun a => ?_)
      cases (f (Fin.last g)).wires a <;> rfl
    | cast k =>
      rw [programOfLines, Program.lines_gate_castSucc, programOfLines_lines g _ k]
      refine Line.ext rfl (funext fun a => ?_)
      exact castSucc_comp_wireCastLE (Nat.le_of_lt k.isLt) ((f k.castSucc).wires a)

/-- The operation of the `k`-th line of `programOfLines g f` is `(f k).op`. -/
@[simp] theorem programOfLines_lines_op {σ : Signature} {n g : ℕ}
    (f : ∀ k : Fin g, Line σ n k) (k : Fin g) :
    ((programOfLines g f).lines k).op = (f k).op := by
  rw [programOfLines_lines]
  rfl

/-- The cost of `programOfLines g f` is the sum of line costs. -/
theorem programOfLines_cost {σ : Signature} {n g : ℕ} (f : ∀ k : Fin g, Line σ n k)
    (cost : σ.Op → ℕ) :
    (programOfLines g f).cost cost = ∑ k : Fin g, cost (f k).op := by
  rw [Program.cost_eq_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [programOfLines_lines_op]

/-! ### Wire polynomials and balanced `SPCircuit` predicates -/

/-- The polynomial computed at wire `w` of an `SPCircuit`. -/
noncomputable def spWirePoly [CommSemiring K] (C : SPCircuit K n) (w : Wire n C.size) :
    MvPolynomial (Fin n) K :=
  C.program.trace (sigmaPiInterpretationWith K MvPolynomial.C) MvPolynomial.X w

/-- `spWirePoly` equals the program trace under `sigmaPiInterpretationWith`. -/
theorem spWirePoly_eq_trace [CommSemiring K] (C : SPCircuit K n) (w : Wire n C.size) :
    spWirePoly C w =
      C.program.trace (sigmaPiInterpretationWith K MvPolynomial.C) MvPolynomial.X w := by
  rfl

/-- The polynomial at the output wire of `C` is `C.polynomial`. -/
@[simp] theorem spWirePoly_output [CommSemiring K] (C : SPCircuit K n) :
    spWirePoly C (C.outputs 0) = C.polynomial := by
  rfl

/-- The polynomial at an input wire is the corresponding indeterminate. -/
@[simp] theorem spWirePoly_input [CommSemiring K] (C : SPCircuit K n) (i : Fin n) :
    spWirePoly C (.input i) = MvPolynomial.X i := by
  rfl

/-- Gate equation for `spWirePoly`. -/
theorem spWirePoly_gate [CommSemiring K] (C : SPCircuit K n) (k : Fin C.size) :
    spWirePoly C (.gate k) =
      sigmaPiInterpretationWith K MvPolynomial.C (C.program.lines k).op
        fun a => spWirePoly C ((C.program.lines k).wires a) :=
  C.program.trace_gate (sigmaPiInterpretationWith K MvPolynomial.C) MvPolynomial.X k

/-- Coordinatewise monotonicity of `spCircuitWireVar` along edges of an `SPCircuit`. -/
theorem spCircuitWireVar_child_le (C : SPCircuit K n) (k : Fin C.size)
    (a : Fin ((sigmaPiSignature K).Arity (C.program.lines k).op)) (i : Fin n) :
    spCircuitWireVar C ((C.program.lines k).wires a) i ≤ spCircuitWireVar C (.gate k) i := by
  rw [spCircuitWireVar_gate]
  generalize C.program.lines k = l at a ⊢
  rcases l with ⟨op, wires⟩
  cases op with
  | add m c =>
    rw [spVarInterpretation_add]
    exact Finset.le_sup (f := fun j => spCircuitWireVar C (wires j) i) (Finset.mem_univ a)
  | mul m =>
    rw [spVarInterpretation_mul]
    exact Finset.single_le_sum (f := fun j => spCircuitWireVar C (wires j) i)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
  | const v => exact a.elim0

/-- `varNorm` monotonicity along edges of an `SPCircuit`. -/
theorem varNorm_spCircuitWireVar_child_le (C : SPCircuit K n) (k : Fin C.size)
    (a : Fin ((sigmaPiSignature K).Arity (C.program.lines k).op)) :
    varNorm (spCircuitWireVar C ((C.program.lines k).wires a)) ≤
      varNorm (spCircuitWireVar C (.gate k)) :=
  varNorm_mono fun i => spCircuitWireVar_child_le C k a i

/-- **Literal product-balancing** (Theorem 20 bullet 3 / Lemma 21 hypothesis): every multiplication
gate `k` of `C` has fan-in at most `5` and every child `h` of `k` satisfies
`2 * |Var(h)| ≤ |Var(k)|`. -/
@[expose] def IsProductBalanced (C : SPCircuit K n) : Prop :=
  ∀ (k : Fin C.size) (m : ℕ), (C.program.lines k).op = .mul m →
    m ≤ 5 ∧
    ∀ a : Fin ((sigmaPiSignature K).Arity (C.program.lines k).op),
      2 * varNorm (spCircuitWireVar C ((C.program.lines k).wires a)) ≤
        varNorm (spCircuitWireVar C (.gate k))

/-- A wire of `C` is non-multiplicative if it is either an input, a constant gate, or a sum gate. -/
@[expose] def IsNonMulWire (C : SPCircuit K n) (w : Wire n C.size) : Prop :=
  ∀ (h : Fin C.size) (r : ℕ), w = .gate h → (C.program.lines h).op ≠ .mul r

/-- **Alternating sum-product balancing** (sharp Theorem 20 invariant): the output wire is
non-multiplicative, sum gates have fan-in at most `B`, product gates have fan-in at most `5` with
non-multiplicative children, and every sum gate `k` with `|Var(k)| ≥ 2` has every child `w` either
satisfying `2 * |Var(w)| ≤ |Var(k)|` (and non-multiplicative) or being a product gate `h` whose
children all satisfy `2 * |Var(w')| ≤ |Var(k)|`. -/
@[expose] def IsGateBalanced (C : SPCircuit K n) (B : ℕ) : Prop :=
  IsNonMulWire C (C.outputs 0) ∧
  (∀ k : Fin C.size, ∀ m c, (C.program.lines k).op = .add m c → m ≤ B) ∧
  (∀ k : Fin C.size, ∀ m, (C.program.lines k).op = .mul m → m ≤ 5) ∧
  (∀ k : Fin C.size, ∀ m, (C.program.lines k).op = .mul m →
    ∀ a, IsNonMulWire C ((C.program.lines k).wires a)) ∧
  (∀ k : Fin C.size, 2 ≤ varNorm (spCircuitWireVar C (.gate k)) →
    ∀ m c, (C.program.lines k).op = .add m c →
      ∀ a,
        (2 * varNorm (spCircuitWireVar C ((C.program.lines k).wires a)) ≤
            varNorm (spCircuitWireVar C (.gate k)) ∧
          IsNonMulWire C ((C.program.lines k).wires a)) ∨
        ∃ (h : Fin C.size) (r : ℕ),
          (C.program.lines k).wires a = .gate h ∧
          (C.program.lines h).op = .mul r ∧
          ∀ b, 2 * varNorm (spCircuitWireVar C ((C.program.lines h).wires b)) ≤
            varNorm (spCircuitWireVar C (.gate k)))

/-- One-step balanced sum-of-products expansion property on a closed family of wires `P` containing
the output wire (used by Lemma 21): every wire `w` with `P w` and `|Var(w)| ≥ 2` expands into a
sum of at most `B` scaled products of at most `5` wires `u` satisfying `P u` and
`2 * |Var(u)| ≤ |Var(w)|`, with factor degree vectors summing coordinatewise to at most
`Var(w)`. -/
@[expose] def HasBalancedStepOn [CommSemiring K] (C : SPCircuit K n) (P : Wire n C.size → Prop)
    (B : ℕ) : Prop :=
  P (C.outputs 0) ∧
  ∀ w : Wire n C.size, P w → 2 ≤ varNorm (spCircuitWireVar C w) →
    ∃ terms : List (K × List (Wire n C.size)),
      terms.length ≤ B ∧
      spWirePoly C w =
        (terms.map fun t => MvPolynomial.C t.1 * (t.2.map (spWirePoly C)).prod).sum ∧
      ∀ t ∈ terms,
        t.2.length ≤ 5 ∧
        (∀ i : Fin n, (t.2.map fun u => spCircuitWireVar C u i).sum ≤ spCircuitWireVar C w i) ∧
        (∀ u ∈ t.2, P u ∧ 2 * varNorm (spCircuitWireVar C u) ≤ varNorm (spCircuitWireVar C w))

private theorem list_prod_finRange {R : Type*} [CommMonoid R] {m : ℕ} (f : Fin m → R) :
    ((List.finRange m).map f).prod = ∏ j : Fin m, f j :=
  (Fin.prod_univ_def f).symm

private theorem list_sum_finRange {R : Type*} [AddCommMonoid R] {m : ℕ} (f : Fin m → R) :
    ((List.finRange m).map f).sum = ∑ j : Fin m, f j :=
  (Fin.sum_univ_def f).symm

private theorem line_wires_cast {σ : Signature} {n g : ℕ} {l : Line σ n g} {op : σ.Op}
    {ws : Fin (σ.Arity op) → Wire n g} (h : l = ⟨op, ws⟩) (a : Fin (σ.Arity op)) :
    l.wires (by rw [h]; exact a) = ws a := by
  subst h
  rfl

private theorem spCircuitWireVar_gate_mul_eq (C : SPCircuit K n) (h : Fin C.size) {r : ℕ}
    (hop : (C.program.lines h).op = .mul r) (i : Fin n) :
    ∑ b : Fin r, spCircuitWireVar C ((C.program.lines h).wires (by rw [hop]; exact b)) i =
      spCircuitWireVar C (.gate h) i := by
  rw [spCircuitWireVar_gate]
  generalize C.program.lines h = lh at hop ⊢
  rcases lh with ⟨oph, wh⟩
  dsimp only at hop
  subst hop
  simp

private def mulChildListLine {g : ℕ} (h : Fin g) (l : Line (sigmaPiSignature K) n g) :
    List (Wire n g) :=
  match l with
  | ⟨.mul r, wires⟩ => (List.finRange r).map wires
  | _ => [.gate h]

private def mulChildList (C : SPCircuit K n) (u : Wire n C.size) : List (Wire n C.size) :=
  match u with
  | .input i => [.input i]
  | .gate h => mulChildListLine h (C.program.lines h)

private theorem mulChildList_gate_mul (C : SPCircuit K n) (h : Fin C.size) {r : ℕ}
    (hop : (C.program.lines h).op = .mul r) :
    mulChildList C (.gate h) =
      (List.finRange r).map fun b => (C.program.lines h).wires (by rw [hop]; exact b) := by
  dsimp only [mulChildList]
  generalize C.program.lines h = lh at hop ⊢
  rcases lh with ⟨oph, wh⟩
  dsimp only at hop
  subst hop
  rfl

private theorem prod_mulChildList [CommSemiring K] (C : SPCircuit K n) (u : Wire n C.size) :
    ((mulChildList C u).map (spWirePoly C)).prod = spWirePoly C u := by
  cases u with
  | input i => simp [mulChildList]
  | gate h =>
    dsimp only [mulChildList]
    have haux : ∀ (l : Line (sigmaPiSignature K) n C.size), C.program.lines h = l →
        ((mulChildListLine h l).map (spWirePoly C)).prod = spWirePoly C (.gate h) := by
      rintro ⟨op, wires⟩ hline
      cases op with
      | const a => simp [mulChildListLine]
      | add m c => simp [mulChildListLine]
      | mul r =>
        simp only [mulChildListLine, List.map_map]
        rw [spWirePoly_gate, hline]
        exact list_prod_finRange fun b => spWirePoly C (wires b)
    exact haux (C.program.lines h) rfl

/-- An `IsGateBalanced C B` circuit satisfies `HasBalancedStepOn C (IsNonMulWire C) B`. -/
theorem IsGateBalanced.hasBalancedStepOn [CommSemiring K] {C : SPCircuit K n} {B : ℕ}
    (hbal : IsGateBalanced C B) : HasBalancedStepOn C (IsNonMulWire C) B := by
  classical
  refine ⟨hbal.1, fun w hnm hw => ?_⟩
  cases w with
  | input i =>
    have h1 : varNorm (spCircuitWireVar C (.input i)) = 1 := by simp
    omega
  | gate k =>
    have hk_bal := hbal.2.2.2.2 k hw
    have haux : ∀ (l : Line (sigmaPiSignature K) n C.size),
        C.program.lines k = l →
        ∃ terms : List (K × List (Wire n C.size)),
          terms.length ≤ B ∧
          spWirePoly C (.gate k) =
            (terms.map fun t => MvPolynomial.C t.1 * (t.2.map (spWirePoly C)).prod).sum ∧
          ∀ t ∈ terms,
            t.2.length ≤ 5 ∧
            (∀ i : Fin n, (t.2.map fun u => spCircuitWireVar C u i).sum ≤
              spCircuitWireVar C (.gate k) i) ∧
            (∀ u ∈ t.2, IsNonMulWire C u ∧ 2 * varNorm (spCircuitWireVar C u) ≤
              varNorm (spCircuitWireVar C (.gate k))) := by
      rintro ⟨op, wires⟩ hline
      cases op with
      | const a =>
        have h0 : varNorm (spCircuitWireVar C (.gate k)) = 0 := by
          rw [spCircuitWireVar_gate, hline, spVarInterpretation_const]
          simp
        omega
      | mul m =>
        exact absurd (by rw [hline]) (hnm k m rfl)
      | add m c =>
        have hmB : m ≤ B := hbal.2.1 k m c (by rw [hline])
        let factorList : Fin m → List (Wire n C.size) := fun a =>
          if 2 * varNorm (spCircuitWireVar C (wires a)) ≤
              varNorm (spCircuitWireVar C (.gate k)) ∧ IsNonMulWire C (wires a) then
            [wires a]
          else
            mulChildList C (wires a)
        refine ⟨(List.finRange m).map fun a => (c a, factorList a), ?_, ?_, ?_⟩
        · simpa using hmB
        · rw [spWirePoly_gate, hline]
          simp only [sigmaPiInterpretationWith_add, List.map_map]
          rw [← list_sum_finRange]
          congr 1
          refine List.map_congr_left fun a _ => ?_
          dsimp only [Function.comp_apply, factorList]
          split_ifs
          · simp
          · rw [prod_mulChildList]
        · intro t ht
          obtain ⟨a, -, rfl⟩ := List.mem_map.mp ht
          have hw_eq := line_wires_cast hline a
          dsimp only [factorList]
          split_ifs with hsmall
          · refine ⟨by simp, fun i => ?_, fun u hu => ?_⟩
            · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
              have hle := spCircuitWireVar_child_le C k (by rw [hline]; exact a) i
              rwa [hw_eq] at hle
            · simp only [List.mem_singleton] at hu
              subst hu
              exact ⟨hsmall.2, hsmall.1⟩
          · have hcase := hk_bal m c (by rw [hline]) (by rw [hline]; exact a)
            rw [hw_eq] at hcase
            rcases hcase with hle | ⟨h, r, hwa, hop_h, hchild⟩
            · exact absurd hle hsmall
            · have hr5 : r ≤ 5 := hbal.2.2.1 h r hop_h
              rw [hwa, mulChildList_gate_mul C h hop_h]
              refine ⟨by simpa using hr5, fun i => ?_, fun u hu => ?_⟩
              · rw [List.map_map]
                change ((List.finRange r).map fun b =>
                  spCircuitWireVar C ((C.program.lines h).wires
                    (by rw [hop_h]; exact b)) i).sum ≤ _
                rw [list_sum_finRange, spCircuitWireVar_gate_mul_eq C h hop_h i, ← hwa]
                have hle := spCircuitWireVar_child_le C k (by rw [hline]; exact a) i
                rwa [hw_eq] at hle
              · obtain ⟨b, -, rfl⟩ := List.mem_map.mp hu
                exact ⟨hbal.2.2.2.1 h r hop_h (by rw [hop_h]; exact b),
                  hchild (by rw [hop_h]; exact b)⟩
    exact haux (C.program.lines k) rfl

/-! ### Flattening consecutive sum gates for arbitrary `IsProductBalanced` circuits -/

private theorem sum_map_toList {α β : Type*} [AddCommMonoid β] (S : Finset α) (f : α → β) :
    (S.toList.map f).sum = ∑ u ∈ S, f u := by
  simp

/-- Direct wire-induction existence of a sum-flattened non-sum representation of any wire `w`. -/
private theorem exists_flat_sum_repr [CommSemiring K] (C : SPCircuit K n) (w : Wire n C.size) :
    ∃ (S : Finset (Wire n C.size)) (coeff : Wire n C.size → K),
      (∀ u ∈ S, u = w ∨ ∃ (k : Fin C.size) (a : Fin ((sigmaPiSignature K).Arity
          (C.program.lines k).op)), (C.program.lines k).wires a = u) ∧
      (∀ u ∈ S, ∀ (h : Fin C.size) (m : ℕ) (c : Fin m → K),
        u = .gate h → (C.program.lines h).op ≠ .add m c) ∧
      (∀ u ∈ S, ∀ i : Fin n, spCircuitWireVar C u i ≤ spCircuitWireVar C w i) ∧
      spWirePoly C w = ∑ u ∈ S, MvPolynomial.C (coeff u) * spWirePoly C u := by
  classical
  refine C.program.wire_induction
    (P := fun w =>
      ∃ (S : Finset (Wire n C.size)) (coeff : Wire n C.size → K),
        (∀ u ∈ S, u = w ∨ ∃ (k : Fin C.size) (a : Fin ((sigmaPiSignature K).Arity
            (C.program.lines k).op)), (C.program.lines k).wires a = u) ∧
        (∀ u ∈ S, ∀ (h : Fin C.size) (m : ℕ) (c : Fin m → K),
          u = .gate h → (C.program.lines h).op ≠ .add m c) ∧
        (∀ u ∈ S, ∀ i : Fin n, spCircuitWireVar C u i ≤ spCircuitWireVar C w i) ∧
        spWirePoly C w = ∑ u ∈ S, MvPolynomial.C (coeff u) * spWirePoly C u)
    (fun i => ?_) (fun k ih => ?_) w
  · refine ⟨{.input i}, fun _ => 1, fun u hu => Or.inl (Finset.mem_singleton.mp hu),
      fun u hu h _ _ heq => ?_, fun u hu _ => by rw [Finset.mem_singleton.mp hu], by simp⟩
    rw [Finset.mem_singleton.mp hu] at heq
    cases heq
  · have haux : ∀ (l : Line (sigmaPiSignature K) n C.size),
        C.program.lines k = l →
        (∀ a, ∃ (S : Finset (Wire n C.size)) (coeff : Wire n C.size → K),
          (∀ u ∈ S, u = l.wires a ∨ ∃ (k' : Fin C.size) (a' : Fin ((sigmaPiSignature K).Arity
              (C.program.lines k').op)), (C.program.lines k').wires a' = u) ∧
          (∀ u ∈ S, ∀ (h : Fin C.size) (m : ℕ) (c : Fin m → K),
            u = .gate h → (C.program.lines h).op ≠ .add m c) ∧
          (∀ u ∈ S, ∀ i : Fin n, spCircuitWireVar C u i ≤ spCircuitWireVar C (l.wires a) i) ∧
          spWirePoly C (l.wires a) = ∑ u ∈ S, MvPolynomial.C (coeff u) * spWirePoly C u) →
        ∃ (S : Finset (Wire n C.size)) (coeff : Wire n C.size → K),
          (∀ u ∈ S, u = .gate k ∨ ∃ (k' : Fin C.size) (a' : Fin ((sigmaPiSignature K).Arity
              (C.program.lines k').op)), (C.program.lines k').wires a' = u) ∧
          (∀ u ∈ S, ∀ (h : Fin C.size) (m : ℕ) (c : Fin m → K),
            u = .gate h → (C.program.lines h).op ≠ .add m c) ∧
          (∀ u ∈ S, ∀ i : Fin n, spCircuitWireVar C u i ≤ spCircuitWireVar C (.gate k) i) ∧
          spWirePoly C (.gate k) = ∑ u ∈ S, MvPolynomial.C (coeff u) * spWirePoly C u := by
      rintro ⟨op, wires⟩ hline ih'
      cases op with
      | const a =>
        refine ⟨{.gate k}, fun _ => 1, fun u hu => Or.inl (Finset.mem_singleton.mp hu),
          fun u hu h m c heq => ?_,
          fun u hu _ => (Finset.mem_singleton.mp hu) ▸ le_rfl, by simp⟩
        rw [Finset.mem_singleton.mp hu] at heq
        cases Wire.gate.inj heq
        rw [hline]; intro h'; cases h'
      | mul m =>
        refine ⟨{.gate k}, fun _ => 1, fun u hu => Or.inl (Finset.mem_singleton.mp hu),
          fun u hu h m' c heq => ?_,
          fun u hu _ => (Finset.mem_singleton.mp hu) ▸ le_rfl, by simp⟩
        rw [Finset.mem_singleton.mp hu] at heq
        cases Wire.gate.inj heq
        rw [hline]; intro h'; cases h'
      | add m c =>
        choose S coeff hS_reach hS_nonadd hS_var hS_poly using ih'
        refine ⟨Finset.univ.biUnion S,
          fun u => ∑ a : Fin m, if u ∈ S a then c a * coeff a u else 0,
          ?_, ?_, ?_, ?_⟩
        · intro u hu
          obtain ⟨a, -, hua⟩ := Finset.mem_biUnion.mp hu
          rcases hS_reach a u hua with rfl | hex
          · exact Or.inr ⟨k, by rw [hline]; exact a, line_wires_cast hline a⟩
          · exact Or.inr hex
        · intro u hu h m' c' heq
          obtain ⟨a, -, hua⟩ := Finset.mem_biUnion.mp hu
          exact hS_nonadd a u hua h m' c' heq
        · intro u hu i
          obtain ⟨a, -, hua⟩ := Finset.mem_biUnion.mp hu
          have h1 := hS_var a u hua i
          have h2 := spCircuitWireVar_child_le C k (by rw [hline]; exact a) i
          rw [line_wires_cast hline a] at h2
          exact h1.trans h2
        · have hgate : spWirePoly C (.gate k) = ∑ a : Fin m, MvPolynomial.C (c a) *
              spWirePoly C (wires a) := by
            rw [spWirePoly_gate, hline]; rfl
          rw [hgate]
          calc ∑ a : Fin m, MvPolynomial.C (c a) * spWirePoly C (wires a)
              = ∑ a : Fin m, ∑ u ∈ S a, MvPolynomial.C (c a * coeff a u) * spWirePoly C u := by
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [hS_poly a, Finset.mul_sum]
                refine Finset.sum_congr rfl fun u _ => by rw [map_mul, mul_assoc]
            _ = ∑ a : Fin m, ∑ u ∈ Finset.univ.biUnion S,
                  (if u ∈ S a then MvPolynomial.C (c a * coeff a u) * spWirePoly C u else 0) := by
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [← Finset.sum_filter]
                refine Finset.sum_congr ?_ (fun _ _ => rfl)
                ext u
                simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
                exact ⟨fun h => ⟨⟨a, h⟩, h⟩, fun h => h.2⟩
            _ = ∑ u ∈ Finset.univ.biUnion S,
                  ∑ a : Fin m,
                    (if u ∈ S a then MvPolynomial.C (c a * coeff a u) * spWirePoly C u else 0) :=
                Finset.sum_comm
            _ = ∑ u ∈ Finset.univ.biUnion S,
                  MvPolynomial.C (∑ a : Fin m, if u ∈ S a then c a * coeff a u else 0) *
                    spWirePoly C u := by
                refine Finset.sum_congr rfl fun u _ => ?_
                rw [map_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun a _ => ?_
                split_ifs <;> simp
    exact haux (C.program.lines k) rfl ih

/-- Any `IsProductBalanced C` circuit (without any alternation requirement) satisfies
`HasBalancedStepOn C (fun _ => True) (spCircuitEdgeCount C + 1)`. -/
theorem IsProductBalanced.hasBalancedStepOn [CommSemiring K] {C : SPCircuit K n}
    (hbal : IsProductBalanced C) :
    HasBalancedStepOn C (fun _ => True) (spCircuitEdgeCount C + 1) := by
  classical
  refine ⟨trivial, fun w _ hw => ?_⟩
  obtain ⟨S, coeff, hS_reach, hS_nonadd, hS_var, hS_poly⟩ := exists_flat_sum_repr C w
  have hS_card : S.card ≤ spCircuitEdgeCount C + 1 := by
    let allW : Finset (Wire n C.size) :=
      {w} ∪ Finset.univ.biUnion fun k : Fin C.size =>
        Finset.univ.image fun a => (C.program.lines k).wires a
    have hsub : S ⊆ allW := by
      intro u hu
      simp only [allW, Finset.mem_union, Finset.mem_singleton, Finset.mem_biUnion,
        Finset.mem_univ, true_and, Finset.mem_image]
      rcases hS_reach u hu with rfl | ⟨k, a, ha⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨k, a, ha⟩
    have hcard_allW : allW.card ≤ 1 + spCircuitEdgeCount C := by
      calc allW.card ≤ ({w} : Finset _).card +
              (Finset.univ.biUnion fun k : Fin C.size =>
                Finset.univ.image fun a => (C.program.lines k).wires a).card :=
            Finset.card_union_le _ _
        _ ≤ 1 + ∑ k : Fin C.size,
              (Finset.univ.image fun a => (C.program.lines k).wires a).card := by
            rw [Finset.card_singleton]
            exact Nat.add_le_add_left Finset.card_biUnion_le 1
        _ ≤ 1 + ∑ k : Fin C.size, (sigmaPiSignature K).Arity (C.program.lines k).op := by
            refine Nat.add_le_add_left (Finset.sum_le_sum fun k _ => ?_) 1
            simpa using Finset.card_image_le (f := (C.program.lines k).wires) (s := Finset.univ)
        _ = 1 + spCircuitEdgeCount C := by
            rw [spCircuitEdgeCount_eq, Program.cost_eq_sum]
    exact (Finset.card_le_card hsub).trans (by omega)
  refine ⟨S.toList.map fun u => (coeff u, mulChildList C u), ?_, ?_, ?_⟩
  · simpa using hS_card
  · rw [hS_poly, List.map_map, ← sum_map_toList S]
    congr 1
    refine List.map_congr_left fun u _ => ?_
    dsimp only [Function.comp_apply]
    rw [prod_mulChildList]
  · intro t ht
    obtain ⟨u, hu_list, rfl⟩ := List.mem_map.mp ht
    have hu : u ∈ S := Finset.mem_toList.mp hu_list
    cases u with
    | input i =>
      refine ⟨by simp [mulChildList], fun j => ?_, fun u' hu' => ⟨trivial, ?_⟩⟩
      · simp only [mulChildList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        exact hS_var (.input i) hu j
      · simp only [mulChildList, List.mem_singleton] at hu'
        subst hu'
        have h1 : varNorm (spCircuitWireVar C (.input i)) = 1 := by simp
        omega
    | gate h =>
      have hnonadd : ∀ m c, (C.program.lines h).op ≠ .add m c := fun m c =>
        hS_nonadd (.gate h) hu h m c rfl
      have haux : ∀ (l : Line (sigmaPiSignature K) n C.size),
          C.program.lines h = l →
          (∀ m c, l.op ≠ .add m c) →
          (mulChildList C (.gate h)).length ≤ 5 ∧
          (∀ i : Fin n, ((mulChildList C (.gate h)).map fun u' =>
            spCircuitWireVar C u' i).sum ≤ spCircuitWireVar C w i) ∧
          (∀ u' ∈ mulChildList C (.gate h),
            True ∧ 2 * varNorm (spCircuitWireVar C u') ≤ varNorm (spCircuitWireVar C w)) := by
        rintro ⟨op, wires⟩ hline hna
        cases op with
        | add m c => exact absurd rfl (hna m c)
        | const a =>
          have hmc : mulChildList C (.gate h) = [.gate h] := by
            dsimp only [mulChildList]; rw [hline]; rfl
          rw [hmc]
          refine ⟨by simp, fun i => ?_, fun u' hu' => ⟨trivial, ?_⟩⟩
          · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
            exact hS_var (.gate h) hu i
          · simp only [List.mem_singleton] at hu'
            subst hu'
            have h0 : varNorm (spCircuitWireVar C (.gate h)) = 0 := by
              rw [spCircuitWireVar_gate, hline, spVarInterpretation_const]; simp
            omega
        | mul r =>
          have hop_h : (C.program.lines h).op = .mul r := by rw [hline]
          obtain ⟨hr5, hpb⟩ := hbal h r hop_h
          rw [mulChildList_gate_mul C h hop_h]
          refine ⟨by simpa using hr5, fun i => ?_, fun u' hu' => ⟨trivial, ?_⟩⟩
          · rw [List.map_map]
            change ((List.finRange r).map fun b =>
              spCircuitWireVar C ((C.program.lines h).wires (by rw [hop_h]; exact b)) i).sum ≤ _
            rw [list_sum_finRange, spCircuitWireVar_gate_mul_eq C h hop_h i]
            exact hS_var (.gate h) hu i
          · obtain ⟨b, -, rfl⟩ := List.mem_map.mp hu'
            have h1 := hpb (by rw [hop_h]; exact b)
            have h2 : varNorm (spCircuitWireVar C (.gate h)) ≤ varNorm (spCircuitWireVar C w) :=
              varNorm_mono (hS_var (.gate h) hu)
            omega
      exact haux (C.program.lines h) rfl hnonadd

/-! ### Pruning unreachable gates of an `SPCircuit` -/

/-- Reachability from the output wire of an `SPCircuit`. -/
inductive SPReachable (p : Program (sigmaPiSignature K) n g) (root : Wire n g) :
    Wire n g → Prop
  | root : SPReachable p root root
  | step {k : Fin g} (a : Fin ((sigmaPiSignature K).Arity (p.lines k).op)) :
      SPReachable p root (.gate k) → SPReachable p root ((p.lines k).wires a)

private def liftPrunedWire {g : ℕ} (L : List (Fin g)) : Wire n L.length → Wire n g
  | .input x => .input x
  | .gate j => .gate L[j.1]

private theorem trace_eq_of_pruned {U : Type*} (C : SPCircuit K n) (L : List (Fin C.size))
    (linesFn : ∀ i : Fin L.length, Line (sigmaPiSignature K) n i.1)
    (out' : Wire n L.length)
    (hop : ∀ i : Fin L.length, (linesFn i).op = (C.program.lines L[i.1]).op)
    (hwires : ∀ (i : Fin L.length)
      (a : Fin ((sigmaPiSignature K).Arity (linesFn i).op)),
      liftPrunedWire L (wireCastLE (Nat.le_of_lt i.isLt) ((linesFn i).wires a)) =
      (C.program.lines L[i.1]).wires (hop i ▸ a))
    (hout : liftPrunedWire L out' = C.outputs 0)
    (I : Interpretation (sigmaPiSignature K) U) (x : Fin n → U) :
    (∀ i : Fin L.length,
      (programOfLines L.length linesFn).trace I x (.gate i) =
        C.program.trace I x (.gate L[i.1])) ∧
    (programOfLines L.length linesFn).trace I x out' =
      C.program.trace I x (C.outputs 0) := by
  let prog' := programOfLines L.length linesFn
  let v : Wire n L.length → U := Wire.elim x fun i => C.program.trace I x (.gate L[i.1])
  have hv_map : ∀ w : Wire n L.length, v w = C.program.trace I x (liftPrunedWire L w) :=
    fun w => by cases w <;> rfl
  have hv : v = prog'.trace I x := by
    refine Program.eq_trace_of_forall_gate (fun _ => rfl) fun i => ?_
    change C.program.trace I x (.gate L[i.1]) =
      I (prog'.lines i).op fun a => v ((prog'.lines i).wires a)
    rw [C.program.trace_gate]
    have hline_i : prog'.lines i = (linesFn i).mapWires (wireCastLE (Nat.le_of_lt i.isLt)) :=
      programOfLines_lines L.length linesFn i
    rw [hline_i]
    dsimp only [Line.mapWires_op, Line.mapWires_wires, Function.comp_apply]
    have hstep : ∀ (l₁ : Line (sigmaPiSignature K) n i.1) (l₂ : Line (sigmaPiSignature K) n C.size)
        (ho : l₁.op = l₂.op),
        (∀ a : Fin ((sigmaPiSignature K).Arity l₁.op),
          liftPrunedWire L (wireCastLE (Nat.le_of_lt i.isLt) (l₁.wires a)) = l₂.wires (ho ▸ a)) →
        I l₂.op (fun a => C.program.trace I x (l₂.wires a)) =
        I l₁.op (fun a => v (wireCastLE (Nat.le_of_lt i.isLt) (l₁.wires a))) := by
      rintro ⟨op₁, w₁⟩ ⟨op₂, w₂⟩ ho hw
      dsimp only at ho
      subst ho
      congr 1
      funext a
      rw [hv_map, hw a]
    exact hstep (linesFn i) (C.program.lines L[i.1]) (hop i) (hwires i)
  have hgate : ∀ i : Fin L.length, prog'.trace I x (.gate i) =
      C.program.trace I x (.gate L[i.1]) := fun i => (congrFun hv (.gate i)).symm
  refine ⟨hgate, ?_⟩
  rw [← congrFun hv out', hv_map out', hout]

/-- Prune unreachable gates from an `SPCircuit`, preserving its polynomial, variable-degree vector,
and syntactic multi-`k`-icity while ensuring `C'.size ≤ spCircuitEdgeCount C + 1`. -/
theorem exists_pruned_spCircuit [CommSemiring K] (C : SPCircuit K n) :
    ∃ C' : SPCircuit K n,
      C'.polynomial = C.polynomial ∧
      spCircuitVar C' = spCircuitVar C ∧
      (∀ k, IsSyntacticallyMultiKic C k → IsSyntacticallyMultiKic C' k) ∧
      spCircuitEdgeCount C' ≤ spCircuitEdgeCount C ∧
      C'.size ≤ spCircuitEdgeCount C + 1 := by
  classical
  let reachGates : Finset (Fin C.size) :=
    Finset.univ.filter fun k => SPReachable C.program (C.outputs 0) (.gate k)
  let L : List (Fin C.size) := reachGates.sort (· ≤ ·)
  have hL_nodup : L.Nodup := reachGates.sort_nodup (· ≤ ·)
  have hL_sorted : L.Pairwise (· < ·) := by
    have hp := reachGates.pairwise_sort (· ≤ ·)
    exact List.pairwise_iff_getElem.mpr fun i j hi hj hij => by
      have hle := (List.pairwise_iff_getElem.mp hp) i j hi hj hij
      have hne : L[i] ≠ L[j] := fun h => by
        have hinj := List.nodup_iff_injective_getElem.mp hL_nodup
        have heq := hinj (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) h
        exact absurd (congrArg Fin.val heq) (Nat.ne_of_lt hij)
      exact lt_of_le_of_ne hle hne
  have hL_mem : ∀ k : Fin C.size, k ∈ L ↔ k ∈ reachGates := fun k => reachGates.mem_sort (· ≤ ·)
  have hL_len : L.length = reachGates.card := reachGates.length_sort (· ≤ ·)
  have hreach_card : reachGates.card ≤ spCircuitEdgeCount C + 1 := by
    let allW : Finset (Wire n C.size) :=
      {C.outputs 0} ∪ Finset.univ.biUnion fun k : Fin C.size =>
        Finset.univ.image fun a => (C.program.lines k).wires a
    have hreach_mem : ∀ w : Wire n C.size,
        SPReachable C.program (C.outputs 0) w → w ∈ allW := by
      intro w hr
      simp only [allW, Finset.mem_union, Finset.mem_singleton, Finset.mem_biUnion,
        Finset.mem_univ, true_and, Finset.mem_image]
      cases hr with
      | root => exact Or.inl rfl
      | @step k a _ => exact Or.inr ⟨k, a, rfl⟩
    have hsub : reachGates.image (Wire.gate (inputCount := n)) ⊆ allW := by
      intro w hw
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hw
      exact hreach_mem (.gate j) (Finset.mem_filter.mp hj).2
    have hcard_img : reachGates.card =
        (reachGates.image (Wire.gate (inputCount := n))).card :=
      (Finset.card_image_of_injective _ fun _ _ h => Wire.gate.inj h).symm
    have hcard_allW : allW.card ≤ 1 + spCircuitEdgeCount C := by
      calc allW.card ≤ ({C.outputs 0} : Finset _).card +
              (Finset.univ.biUnion fun k : Fin C.size =>
                Finset.univ.image fun a => (C.program.lines k).wires a).card :=
            Finset.card_union_le _ _
        _ ≤ 1 + ∑ k : Fin C.size,
              (Finset.univ.image fun a => (C.program.lines k).wires a).card := by
            rw [Finset.card_singleton]
            exact Nat.add_le_add_left Finset.card_biUnion_le 1
        _ ≤ 1 + ∑ k : Fin C.size, (sigmaPiSignature K).Arity (C.program.lines k).op := by
            refine Nat.add_le_add_left (Finset.sum_le_sum fun k _ => ?_) 1
            simpa using Finset.card_image_le (f := (C.program.lines k).wires) (s := Finset.univ)
        _ = 1 + spCircuitEdgeCount C := by
            rw [spCircuitEdgeCount_eq, Program.cost_eq_sum]
    rw [hcard_img]
    exact (Finset.card_le_card hsub).trans (by omega)
  have hpos_of_mem : ∀ j ∈ reachGates, ∃ idx : Fin L.length, L[idx.1] = j := by
    intro j hj
    obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem ((hL_mem j).mpr hj)
    exact ⟨⟨idx, hidx⟩, heq⟩
  have hidx_lt : ∀ (i : Fin L.length) (j : Fin C.size), j ∈ reachGates → j < L[i.1] →
      ∃ idx : Fin i.1, L[idx.1] = j := by
    intro i j hj hlt
    obtain ⟨idx, heq⟩ := hpos_of_mem j hj
    have hidx_lt_i : idx.1 < i.1 := by
      by_contra hge
      push Not at hge
      rcases eq_or_lt_of_le hge with heqi | hgt
      · have : L[i.1] = j := by rw [← heq]; congr 1
        omega
      · have hgt' := (List.pairwise_iff_getElem.mp hL_sorted) i.1 idx.1 i.isLt idx.isLt hgt
        rw [heq] at hgt'
        exact not_lt_of_gt hgt' hlt
    exact ⟨⟨idx.1, hidx_lt_i⟩, heq⟩
  let mapWireAux : ∀ (i : Fin L.length) (w : Wire n C.size),
      (∀ j, w = .gate j → j ∈ reachGates ∧ j < L[i.1]) → Wire n i.1 := fun i w h =>
    match w with
    | .input x => .input x
    | .gate j => .gate (Classical.choose (hidx_lt i j (h j rfl).1 (h j rfl).2))
  let mapWire : ∀ (i : Fin L.length) (a : Fin ((sigmaPiSignature K).Arity
      (C.program.lines L[i.1]).op)), Wire n i.1 := fun i a =>
    mapWireAux i ((C.program.lines L[i.1]).wires a) fun j hw =>
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ j,
        hw ▸ SPReachable.step a
          (Finset.mem_filter.mp ((hL_mem _).mp (List.getElem_mem i.isLt))).2⟩,
       C.program.lt_of_lines_wires_eq_gate L[i.1] a j hw⟩
  let linesFn : ∀ i : Fin L.length, Line (sigmaPiSignature K) n i.1 := fun i =>
    ⟨(C.program.lines L[i.1]).op, mapWire i⟩
  let outAux : ∀ (w : Wire n C.size), (∀ j, w = .gate j → j ∈ reachGates) → Wire n L.length :=
    fun w h => match w with
    | .input x => .input x
    | .gate j => .gate (Classical.choose (hpos_of_mem j (h j rfl)))
  let out' : Wire n L.length :=
    outAux (C.outputs 0) fun j hw =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hw ▸ SPReachable.root⟩
  have hmapWireAux : ∀ (i : Fin L.length) (w : Wire n C.size)
      (h : ∀ j, w = .gate j → j ∈ reachGates ∧ j < L[i.1]),
      liftPrunedWire L (wireCastLE (Nat.le_of_lt i.isLt) (mapWireAux i w h)) = w := by
    intro i w h
    cases w with
    | input x => rfl
    | gate j =>
      exact congrArg Wire.gate (Classical.choose_spec (hidx_lt i j (h j rfl).1 (h j rfl).2))
  have hwires_ok : ∀ (i : Fin L.length) (a : Fin ((sigmaPiSignature K).Arity (linesFn i).op)),
      liftPrunedWire L (wireCastLE (Nat.le_of_lt i.isLt) ((linesFn i).wires a)) =
        (C.program.lines L[i.1]).wires a := fun i a => hmapWireAux i _ _
  have houtAux : ∀ (w : Wire n C.size) (h : ∀ j, w = .gate j → j ∈ reachGates),
      liftPrunedWire L (outAux w h) = w := by
    intro w h
    cases w with
    | input x => rfl
    | gate j => exact congrArg Wire.gate (Classical.choose_spec (hpos_of_mem j (h j rfl)))
  have hout_ok : liftPrunedWire L out' = C.outputs 0 := houtAux _ _
  let C' : SPCircuit K n := ⟨programOfLines L.length linesFn, fun _ => out'⟩
  have hpoly := trace_eq_of_pruned C L linesFn out' (fun _ => rfl) hwires_ok hout_ok
    (sigmaPiInterpretationWith K MvPolynomial.C) MvPolynomial.X
  have hvar := trace_eq_of_pruned C L linesFn out' (fun _ => rfl) hwires_ok hout_ok
    (spVarInterpretation K n) (fun i => Pi.single i 1)
  refine ⟨C', hpoly.2, ?_, ?_, ?_, ?_⟩
  · rw [spCircuitVar_eq, spCircuitVar_eq, spCircuitWireVar_eq_trace, spCircuitWireVar_eq_trace]
    exact hvar.2
  · intro k hmk
    refine isSyntacticallyMultiKic_mk (fun i j => ?_) (fun j => ?_)
    · rw [spCircuitWireVar_eq_trace]
      have hi : (programOfLines L.length linesFn).trace (spVarInterpretation K n)
          (fun x => Pi.single x 1) (.gate i) = spCircuitWireVar C (.gate L[i.1]) := by
        rw [spCircuitWireVar_eq_trace]; exact hvar.1 i
      exact (congrFun hi j) ▸ hmk.gate_le L[i.1] j
    · rw [spCircuitVar_eq, spCircuitWireVar_eq_trace]
      have ho : (programOfLines L.length linesFn).trace (spVarInterpretation K n)
          (fun x => Pi.single x 1) out' = spCircuitVar C := by
        rw [spCircuitVar_eq, spCircuitWireVar_eq_trace]; exact hvar.2
      exact (congrFun ho j) ▸ hmk.out_le j
  · rw [spCircuitEdgeCount_eq, spCircuitEdgeCount_eq]
    change (programOfLines L.length linesFn).cost (sigmaPiSignature K).Arity ≤ _
    rw [programOfLines_cost, Program.cost_eq_sum]
    have hsum : ∑ i : Fin L.length, (sigmaPiSignature K).Arity (linesFn i).op =
        ∑ k ∈ reachGates, (sigmaPiSignature K).Arity (C.program.lines k).op := by
      have hbij : Finset.univ.image (fun i : Fin L.length => L[i.1]) = reachGates := by
        ext k
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        rw [← hL_mem k]
        exact ⟨fun ⟨i, hi⟩ => hi ▸ List.getElem_mem i.isLt, fun hk => by
          obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hk
          exact ⟨⟨idx, hidx⟩, heq⟩⟩
      rw [← hbij, Finset.sum_image]
      intro i _ j _ hij
      exact (List.nodup_iff_injective_getElem.mp hL_nodup) hij
    rw [hsum]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  · change L.length ≤ spCircuitEdgeCount C + 1
    rw [hL_len]
    exact hreach_card

/-! ### Binarizing an `SPCircuit` into a fan-in-2 `arithSignature` circuit -/

private def binarizeProdList [CommSemiring K] {m : ℕ} :
    List (Formula (arithSignature K) m) → Formula (arithSignature K) m
  | [] => .gate (.const 1) Fin.elim0
  | [f] => f
  | f :: fs => .gate .mul ![f, binarizeProdList fs]

private def binarizeSumList [CommSemiring K] {m : ℕ} :
    List (Formula (arithSignature K) m) → Formula (arithSignature K) m
  | [] => .gate (.const 0) Fin.elim0
  | [f] => f
  | f :: fs => .gate .add ![f, binarizeSumList fs]

/-- Formula over `arithSignature K` simulating a single unbounded-fan-in `SigmaPiOp K`. -/
private def binarizeOpFormula [CommSemiring K] (op : SigmaPiOp K) :
    Formula (arithSignature K) op.arity :=
  match op with
  | .const a => .gate (.const a) Fin.elim0
  | .mul m => binarizeProdList ((List.finRange m).map Formula.input)
  | .add m c =>
    binarizeSumList ((List.finRange m).map fun j =>
      .gate .mul ![.gate (.const (c j)) Fin.elim0, .input j])

private theorem size_binarizeProdList [CommSemiring K] {m : ℕ}
    (fs : List (Formula (arithSignature K) m)) :
    (binarizeProdList fs).size ≤ (fs.map Formula.size).sum + fs.length + 1 := by
  induction fs with
  | nil => simp [binarizeProdList]
  | cons f fs ih =>
    cases fs with
    | nil => simp [binarizeProdList]; omega
    | cons f' fs' =>
      simp only [binarizeProdList, Formula.size_gate, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, List.map_cons, List.sum_cons,
        List.length_cons] at ih ⊢
      omega

private theorem size_binarizeSumList [CommSemiring K] {m : ℕ}
    (fs : List (Formula (arithSignature K) m)) :
    (binarizeSumList fs).size ≤ (fs.map Formula.size).sum + fs.length + 1 := by
  induction fs with
  | nil => simp [binarizeSumList]
  | cons f fs ih =>
    cases fs with
    | nil => simp [binarizeSumList]; omega
    | cons f' fs' =>
      simp only [binarizeSumList, Formula.size_gate, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, List.map_cons, List.sum_cons,
        List.length_cons] at ih ⊢
      omega

private theorem size_binarizeOpFormula [CommSemiring K] (op : SigmaPiOp K) :
    (binarizeOpFormula op).size ≤ 3 * op.arity + 1 := by
  cases op with
  | const a => simp [binarizeOpFormula]
  | mul m =>
    have h := size_binarizeProdList (K := K)
      ((List.finRange m).map (Formula.input (σ := arithSignature K) (n := m)))
    have h0 : (((List.finRange m).map
        (Formula.input (σ := arithSignature K) (n := m))).map Formula.size).sum = 0 := by
      refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hf
      rfl
    simp only [binarizeOpFormula, SigmaPiOp.arity]
    rw [h0, List.length_map, List.length_finRange] at h
    omega
  | add m c =>
    have h := size_binarizeSumList (K := K)
      ((List.finRange m).map fun j =>
        .gate .mul ![.gate (.const (c j)) Fin.elim0, .input j])
    have h2 : (((List.finRange m).map fun j =>
        Formula.gate (σ := arithSignature K) (n := m) .mul
          ![.gate (.const (c j)) Fin.elim0, .input j]).map Formula.size).sum = 2 * m := by
      rw [List.map_map]
      have hconst : ((List.finRange m).map (Formula.size ∘ fun j =>
          Formula.gate (σ := arithSignature K) (n := m) .mul
            ![.gate (.const (c j)) Fin.elim0, .input j])) = List.replicate m 2 := by
        refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
        simp [Formula.size_gate, Fin.sum_univ_two]
      rw [hconst, List.sum_replicate, smul_eq_mul]
      omega
    simp only [binarizeOpFormula, SigmaPiOp.arity]
    rw [h2, List.length_map, List.length_finRange] at h
    omega

private theorem eval_binarizeProdList_poly [CommSemiring K] {m : ℕ}
    (fs : List (Formula (arithSignature K) m)) (x : Fin m → MvPolynomial (Fin n) K) :
    (binarizeProdList fs).eval (arithInterpretationWith K MvPolynomial.C) x =
      (fs.map fun f => f.eval (arithInterpretationWith K MvPolynomial.C) x).prod := by
  induction fs with
  | nil => simp [binarizeProdList, arithInterpretationWith]
  | cons f fs ih =>
    cases fs with
    | nil => simp [binarizeProdList]
    | cons f' fs' =>
      simp only [binarizeProdList, Formula.eval_gate, arithInterpretationWith,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        List.map_cons, List.prod_cons] at ih ⊢
      rw [ih]

private theorem eval_binarizeSumList_poly [CommSemiring K] {m : ℕ}
    (fs : List (Formula (arithSignature K) m)) (x : Fin m → MvPolynomial (Fin n) K) :
    (binarizeSumList fs).eval (arithInterpretationWith K MvPolynomial.C) x =
      (fs.map fun f => f.eval (arithInterpretationWith K MvPolynomial.C) x).sum := by
  induction fs with
  | nil => simp [binarizeSumList, arithInterpretationWith]
  | cons f fs ih =>
    cases fs with
    | nil => simp [binarizeSumList]
    | cons f' fs' =>
      simp only [binarizeSumList, Formula.eval_gate, arithInterpretationWith,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]

private theorem eval_binarizeProdList_var [CommSemiring K] {m : ℕ}
    (fs : List (Formula (arithSignature K) m)) (x : Fin m → (Fin n → ℕ)) (i : Fin n) :
    (binarizeProdList fs).eval (arithVarInterpretation K n) x i =
      (fs.map fun f => f.eval (arithVarInterpretation K n) x i).sum := by
  induction fs with
  | nil => simp [binarizeProdList]
  | cons f fs ih =>
    cases fs with
    | nil => simp [binarizeProdList]
    | cons f' fs' =>
      simp only [binarizeProdList, Formula.eval_gate, arithVarInterpretation_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]

private theorem eval_binarizeSumList_var [CommSemiring K] {m : ℕ}
    (fs : List (Formula (arithSignature K) m)) (x : Fin m → (Fin n → ℕ)) (i : Fin n) :
    (binarizeSumList fs).eval (arithVarInterpretation K n) x i =
      fs.foldr (fun f acc => max (f.eval (arithVarInterpretation K n) x i) acc) 0 := by
  induction fs with
  | nil => simp [binarizeSumList]
  | cons f fs ih =>
    cases fs with
    | nil => simp [binarizeSumList]
    | cons f' fs' =>
      simp only [binarizeSumList, Formula.eval_gate, arithVarInterpretation_add,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        List.foldr_cons] at ih ⊢
      rw [ih]

private theorem list_foldr_max_eq_sup {α : Type*} [DecidableEq α] (l : List α) (f : α → ℕ) :
    l.foldr (fun a acc => max (f a) acc) 0 = l.toFinset.sup f := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp [List.foldr_cons, List.toFinset_cons, Finset.sup_insert, ih]

private theorem eval_binarizeOpFormula_poly [CommSemiring K] (op : SigmaPiOp K)
    (x : Fin op.arity → MvPolynomial (Fin n) K) :
    (binarizeOpFormula op).eval (arithInterpretationWith K MvPolynomial.C) x =
      sigmaPiInterpretationWith K MvPolynomial.C op x := by
  cases op with
  | const a => simp [binarizeOpFormula, arithInterpretationWith]
  | mul m =>
    rw [binarizeOpFormula, eval_binarizeProdList_poly, List.map_map]
    exact list_prod_finRange x
  | add m c =>
    rw [binarizeOpFormula, eval_binarizeSumList_poly, List.map_map]
    change ((List.finRange m).map fun j => MvPolynomial.C (c j) * x j).sum = _
    exact list_sum_finRange fun j => MvPolynomial.C (c j) * x j

private theorem eval_binarizeOpFormula_var [CommSemiring K] (op : SigmaPiOp K)
    (x : Fin op.arity → (Fin n → ℕ)) :
    (binarizeOpFormula op).eval (arithVarInterpretation K n) x =
      spVarInterpretation K n op x := by
  funext i
  cases op with
  | const a => simp [binarizeOpFormula]
  | mul m =>
    rw [binarizeOpFormula, eval_binarizeProdList_var, List.map_map, spVarInterpretation_mul]
    exact list_sum_finRange fun j => x j i
  | add m c =>
    rw [binarizeOpFormula, eval_binarizeSumList_var, spVarInterpretation_add]
    have hfold : ((List.finRange m).map fun j =>
        Formula.gate (σ := arithSignature K) (n := m) .mul
          ![.gate (.const (c j)) Fin.elim0, .input j]).foldr
        (fun f acc => max (f.eval (arithVarInterpretation K n) x i) acc) 0 =
        (List.finRange m).foldr (fun j acc => max (x j i) acc) 0 := by
      rw [List.foldr_map]
      refine congrArg (fun g => List.foldr g 0 (List.finRange m)) ?_
      funext j acc
      simp
    rw [hfold, list_foldr_max_eq_sup]
    have hfin : (List.finRange m).toFinset = Finset.univ := by
      ext j; simp
    rw [hfin]

private theorem subformula_var_le_root {m : ℕ} (F : Formula (arithSignature K) m)
    (x : Fin m → (Fin n → ℕ)) {k : ℕ}
    (hroot : ∀ i, F.eval (arithVarInterpretation K n) x i ≤ k) :
    ∀ g : Fin F.toCircuit.size, ∀ i : Fin n,
      F.toCircuit.program.trace (arithVarInterpretation K n) x (.gate g) i ≤ k := by
  have hclosed : ∀ G : Formula (arithSignature K) m,
      (∀ i, G.eval (arithVarInterpretation K n) x i ≤ k) →
      ∀ op args, G = .gate op args → ∀ j, ∀ i,
        (args j).eval (arithVarInterpretation K n) x i ≤ k := by
    intro G hG op args heq j i
    subst heq
    have hGi := hG i
    cases op with
    | const a => exact j.elim0
    | add =>
      simp only [Formula.eval_gate, arithVarInterpretation_add] at hGi
      fin_cases j
      · exact (le_max_left _ _).trans hGi
      · exact (le_max_right _ _).trans hGi
    | mul =>
      simp only [Formula.eval_gate, arithVarInterpretation_mul] at hGi
      fin_cases j
      · exact (Nat.le_add_right _ _).trans hGi
      · exact (Nat.le_add_left _ _).trans hGi
  intro g i
  have hsub := Formula.gateFormula_toCircuit_of_closed
    (fun G => ∀ i, G.eval (arithVarInterpretation K n) x i ≤ k)
    (fun op args j h => hclosed (.gate op args) h op args rfl j)
    hroot g i
  simpa using hsub

/-- **Binarization of `SPCircuit`**: every `SPCircuit K n` can be converted into a fan-in-2
arithmetic circuit `C_bin : Circuit (arithSignature K) n 1` of size at most
`4 * spCircuitEdgeCount C + 1` computing the same polynomial, with the same output degree vector,
and preserving syntactic multi-`k`-icity. -/
theorem exists_binarized_arithCircuit [CommSemiring K] (C : SPCircuit K n) :
    ∃ C_bin : Circuit (arithSignature K) n 1,
      wirePoly C_bin.program (C_bin.outputs 0) = C.polynomial ∧
      wireVar C_bin.program (C_bin.outputs 0) = spCircuitVar C ∧
      (∀ k, IsSyntacticallyMultiKic C k → ArithCircuitIsMultiKic C_bin k) ∧
      C_bin.size ≤ 4 * spCircuitEdgeCount C + 1 := by
  obtain ⟨Cp, hCp_poly, hCp_var, hCp_mk, hCp_edge, hCp_size⟩ := exists_pruned_spCircuit C
  let impl : ∀ op : SigmaPiOp K, Circuit (arithSignature K) op.arity 1 :=
    fun op => (binarizeOpFormula op).toCircuit
  let C_bin : Circuit (arithSignature K) n 1 :=
    ⟨Cp.program.simulateProgram impl, Cp.program.simulateRenaming impl ∘ Cp.outputs⟩
  have hpoly_impl : ∀ op, (impl op).Computes
      (arithInterpretationWith K (MvPolynomial.C (σ := Fin n)))
      (single (sigmaPiInterpretationWith K (MvPolynomial.C (σ := Fin n)) op)) := by
    intro op x
    funext i
    fin_cases i
    change (binarizeOpFormula op).toCircuit.eval
      (arithInterpretationWith K (MvPolynomial.C (σ := Fin n))) x 0 = _
    rw [Formula.eval_toCircuit]
    exact eval_binarizeOpFormula_poly op x
  have hvar_impl : ∀ op, (impl op).Computes (arithVarInterpretation K n)
      (single (spVarInterpretation K n op)) := by
    intro op x
    funext i
    fin_cases i
    change (binarizeOpFormula op).toCircuit.eval (arithVarInterpretation K n) x 0 = _
    rw [Formula.eval_toCircuit]
    exact eval_binarizeOpFormula_var op x
  have htrace_poly := Cp.program.trace_simulate impl hpoly_impl MvPolynomial.X
  have htrace_var := Cp.program.trace_simulate impl hvar_impl (fun i => Pi.single i 1)
  have hmulti_aux : ∀ {g : ℕ} (p : Program (sigmaPiSignature K) n g) (k : ℕ),
      (∀ j : Fin g, ∀ i : Fin n,
        p.trace (spVarInterpretation K n) (fun i => Pi.single i 1) (.gate j) i ≤ k) →
      ArithProgramIsMultiKic (p.simulateProgram impl) k := by
    intro g p k hp
    induction p with
    | empty => exact arithProgramIsMultiKic_mk fun j => j.elim0
    | @gate g q line ih =>
      have hq : ∀ j : Fin g, ∀ i : Fin n,
          q.trace (spVarInterpretation K n) (fun i => Pi.single i 1) (.gate j) i ≤ k := by
        intro j i
        simpa [Program.trace_gate_castSucc] using hp j.castSucc i
      have ihq := ih hq
      have hlast : ∀ i : Fin n,
          (q.gate line).trace (spVarInterpretation K n) (fun i => Pi.single i 1)
            (.gate (Fin.last g)) i ≤ k := hp (Fin.last g)
      refine arithProgramIsMultiKic_mk fun j i => ?_
      rw [wireVar_eq_trace]
      change ((q.simulateProgram impl).append (q.simulateRenaming impl ∘ line.wires)
        (impl line.op).program).trace (arithVarInterpretation K n)
          (fun i => Pi.single i 1) (.gate j) i ≤ k
      refine Fin.addCases (m := q.cost fun op => (impl op).size) (n := (impl line.op).size)
        (fun j₁ => ?_) (fun j₂ => ?_) j
      · have hcast := congrFun (Program.trace_append_castAdd (q.simulateProgram impl)
          (q.simulateRenaming impl ∘ line.wires) (arithVarInterpretation K n)
          (fun i => Pi.single i 1) (impl line.op).program (.gate j₁)) i
        rw [Wire.castAdd_gate] at hcast
        change ((q.simulateProgram impl).append (q.simulateRenaming impl ∘ line.wires)
          (impl line.op).program).trace (arithVarInterpretation K n)
            (fun i => Pi.single i 1) (.gate (Fin.castAdd (impl line.op).size j₁)) i ≤ k
        rw [hcast, ← wireVar_eq_trace]
        exact ihq.gate_le j₁ i
      · have happ := congrFun (Program.trace_append_appendedWire (q.simulateProgram impl)
          (q.simulateRenaming impl ∘ line.wires) (arithVarInterpretation K n)
          (fun i => Pi.single i 1) (impl line.op).program (.gate j₂)) i
        change ((q.simulateProgram impl).append (q.simulateRenaming impl ∘ line.wires)
          (impl line.op).program).trace (arithVarInterpretation K n)
            (fun i => Pi.single i 1)
            (Program.appendedWire (q.simulateRenaming impl ∘ line.wires) (.gate j₂)) i ≤ k
        rw [happ]
        have hfeed : (fun a => (q.simulateProgram impl).trace (arithVarInterpretation K n)
            (fun i => Pi.single i 1) ((q.simulateRenaming impl ∘ line.wires) a)) =
            fun a => q.trace (spVarInterpretation K n) (fun i => Pi.single i 1) (line.wires a) := by
          funext a
          exact congrFun (q.trace_simulate impl hvar_impl (fun i => Pi.single i 1)) (line.wires a)
        rw [hfeed]
        refine subformula_var_le_root (binarizeOpFormula line.op) _ (fun i' => ?_) j₂ i
        rw [eval_binarizeOpFormula_var]
        have hgl := q.trace_gate_last line (spVarInterpretation K n) (fun i => Pi.single i 1)
        exact (congrFun hgl i') ▸ hlast i'
  refine ⟨C_bin, ?_, ?_, ?_, ?_⟩
  · rw [← hCp_poly, wirePoly_eq_trace]
    exact congrFun htrace_poly (Cp.outputs 0)
  · rw [← hCp_var, spCircuitVar_eq, spCircuitWireVar_eq_trace, wireVar_eq_trace]
    exact congrFun htrace_var (Cp.outputs 0)
  · intro k hmk
    have hCp_mk' := hCp_mk k hmk
    refine arithCircuitIsMultiKic_mk
      (hmulti_aux Cp.program k fun j i => by
        rw [← spCircuitWireVar_eq_trace]
        exact hCp_mk'.gate_le j i)
      (fun i => ?_)
    rw [wireVar_eq_trace]
    have heq : C_bin.program.trace (arithVarInterpretation K n) (fun j => Pi.single j 1)
        (C_bin.outputs 0) = spCircuitVar Cp := by
      rw [spCircuitVar_eq, spCircuitWireVar_eq_trace]
      exact congrFun htrace_var (Cp.outputs 0)
    rw [congrFun heq i]
    exact hCp_mk'.out_le i
  · change Cp.program.cost (fun op => (binarizeOpFormula op).toCircuit.size) ≤ _
    have hle : Cp.program.cost (fun op => (binarizeOpFormula op).toCircuit.size) ≤
        Cp.program.cost (fun op => 3 * op.arity + 1) :=
      Cp.program.cost_mono fun op => by
        rw [Formula.size_toCircuit]
        exact size_binarizeOpFormula op
    have hcost : Cp.program.cost (fun op => 3 * op.arity + 1) =
        3 * spCircuitEdgeCount Cp + Cp.size := by
      rw [Program.cost_eq_sum, spCircuitEdgeCount_eq, Program.cost_eq_sum, Finset.sum_add_distrib,
        ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        mul_one]
    omega

end Papers.lipics_icalp_2019_78

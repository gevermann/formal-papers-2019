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

public import CslibFrontier.Computability.Circuit.Arithmetic.SPCircuit
public import Mathlib.Algebra.MvPolynomial.Basic
import CslibFrontier.Computability.Circuit.Program
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Formal Variable-Degree Vectors and Syntactically Multi-`k`-ic Circuits

This module formalizes Definition 1 (syntactically multilinear circuits), Definition 17
(syntactically multi-`k`-ic circuits), the $\ell_1$-norm $|\mathrm{Var}(\cdot)|$ of formal
degree vectors (Definition 11), and monomial support bounds on `Cslib`'s unbounded fan-in
arithmetic formulas (`SPFormula`) and circuits (`SPCircuit`).

## Main definitions

* `Papers.lipics_icalp_2019_78.varNorm`: the $\ell_1$-norm $|\mathbf{d}| = \sum_i d_i$.
* `Papers.lipics_icalp_2019_78.spVarInterpretation`,
  `Papers.lipics_icalp_2019_78.spFormulaVar`, `Papers.lipics_icalp_2019_78.spCircuitWireVar`,
  `Papers.lipics_icalp_2019_78.spCircuitVar`: formal variable-degree vectors on `SPFormula` and
  `SPCircuit`.
* `Papers.lipics_icalp_2019_78.spCircuitEdgeCount`: edge count (sum of fan-ins) of an
  `SPCircuit`.
* `Papers.lipics_icalp_2019_78.IsSyntacticallyMultilinear`,
  `Papers.lipics_icalp_2019_78.IsSyntacticallyMultiKic`: Definitions 1 and 17.

## Main results

* `Papers.lipics_icalp_2019_78.isSyntacticallyMultilinear_iff_multiKic_one`: equivalence of
  Definition 1 and Definition 17 for `k = 1`.
* `Papers.lipics_icalp_2019_78.varNorm_eq_card_wireSupport_of_multilinear`: for a syntactically
  multilinear circuit, $|\mathrm{Var}(w)|$ equals the number of distinct variables in the
  subcircuit rooted at `w`.
* `Papers.lipics_icalp_2019_78.mem_support_spCircuit_le_wireVar`: every monomial computed at a
  wire is coordinatewise bounded by `spCircuitWireVar`.
-/

public section

namespace Papers.lipics_icalp_2019_78

open Cslib.Circuits Cslib.Circuits.Arithmetic Function MvPolynomial

universe u

/-! ### Formal degree vectors and their $\ell_1$-norm -/

/-- The $\ell_1$-norm $|\mathbf{d}| = \sum_{i=1}^n d_i$ of a formal variable-degree vector
`d : Fin n → ℕ` (Definition 11). -/
@[expose] def varNorm {n : ℕ} (d : Fin n → ℕ) : ℕ :=
  ∑ i : Fin n, d i

/-- The norm of the zero degree vector is `0`. -/
@[simp] theorem varNorm_zero {n : ℕ} : varNorm (0 : Fin n → ℕ) = 0 := by
  simp [varNorm]

/-- The norm of a unit vector `Pi.single i 1` is `1`. -/
@[simp] theorem varNorm_single_one {n : ℕ} (i : Fin n) :
    varNorm (Pi.single i (1 : ℕ) : Fin n → ℕ) = 1 := by
  simp [varNorm]

/-- The norm is additive on degree vectors. -/
@[simp] theorem varNorm_add {n : ℕ} (d₁ d₂ : Fin n → ℕ) :
    varNorm (d₁ + d₂) = varNorm d₁ + varNorm d₂ := by
  simp [varNorm, Finset.sum_add_distrib]

/-- The norm is monotone under the coordinatewise order. -/
@[gcongr] theorem varNorm_mono {n : ℕ} {d₁ d₂ : Fin n → ℕ} (h : d₁ ≤ d₂) :
    varNorm d₁ ≤ varNorm d₂ :=
  Finset.sum_le_sum fun i _ => h i

/-- A vector with all entries at most `k` has norm at most `k * n`. -/
theorem varNorm_le_mul_of_le {n k : ℕ} {d : Fin n → ℕ} (h : ∀ i, d i ≤ k) :
    varNorm d ≤ k * n := by
  calc varNorm d ≤ ∑ _i : Fin n, k := Finset.sum_le_sum fun i _ => h i
    _ = k * n := by simp [Nat.mul_comm]

/-- A vector has zero norm if and only if it is the zero vector. -/
theorem varNorm_eq_zero_iff {n : ℕ} {d : Fin n → ℕ} : varNorm d = 0 ↔ d = 0 := by
  simp [varNorm, funext_iff]

/-- The norm of a constant degree vector `fun _ => c` is `n * c`. -/
theorem varNorm_const {n : ℕ} (c : ℕ) :
    varNorm (fun _ : Fin n => c) = n * c := by
  simp [varNorm]

/-- On `Fin 1`, the norm of `d` is its unique entry `d 0`. -/
theorem varNorm_fin_one (d : Fin 1 → ℕ) : varNorm d = d 0 := by
  simp [varNorm]

/-- The norm is additive over finite lists of degree vectors. -/
theorem varNorm_list_sum {α : Type*} {n : ℕ} (L : List α) (f : α → Fin n → ℕ) :
    (L.map fun a => varNorm (f a)).sum = varNorm (fun i => (L.map fun a => f a i).sum) := by
  induction L with
  | nil => simp [varNorm]
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [varNorm, varNorm, varNorm, Finset.sum_add_distrib]

/-! ### Helper lemmas for `MvPolynomial` monomial support -/

/-- Every exponent in the support of `X j` equals `Finsupp.single j 1`. -/
theorem eq_single_of_mem_support_X {K : Type u} [CommSemiring K] {n : ℕ}
    {j : Fin n} {m : Fin n →₀ ℕ} (hm : m ∈ (MvPolynomial.X j : MvPolynomial (Fin n) K).support) :
    m = Finsupp.single j 1 := by
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X] at hm
  by_contra hne
  exact hm (by simp [Ne.symm hne])

/-- Every exponent in the support of a constant polynomial `C a` is `0`. -/
theorem eq_zero_of_mem_support_C {K : Type u} [CommSemiring K] {n : ℕ}
    {a : K} {m : Fin n →₀ ℕ} (hm : m ∈ (MvPolynomial.C a : MvPolynomial (Fin n) K).support) :
    m = 0 := by
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hm
  by_contra hne
  exact hm (by simp [Ne.symm hne])

/-! ### Syntactic `Var`, multilinearity, and multi-`k`-icity on `SPFormula` and `SPCircuit` -/

section SPCircuitVar

variable {K : Type u} {n : ℕ}

/-- The formal variable-degree interpretation on `sigmaPiSignature K`: sum gates take
coordinatewise maxima, product gates take coordinatewise sums, and constants yield `0`. -/
def spVarInterpretation (K : Type u) (n : ℕ) :
    Interpretation (sigmaPiSignature K) (Fin n → ℕ)
  | .add _ _, xs => fun i => Finset.univ.sup fun j => xs j i
  | .mul _, xs => fun i => ∑ j, xs j i
  | .const _, _ => 0

/-- Sum gates take the coordinatewise maximum under `spVarInterpretation`. -/
@[simp] theorem spVarInterpretation_add {m : ℕ} (c : Fin m → K) (xs : Fin m → Fin n → ℕ)
    (i : Fin n) :
    spVarInterpretation K n (.add m c) xs i = Finset.univ.sup fun j => xs j i := by
  rfl

/-- Product gates take the coordinatewise sum under `spVarInterpretation`. -/
@[simp] theorem spVarInterpretation_mul {m : ℕ} (xs : Fin m → Fin n → ℕ) (i : Fin n) :
    spVarInterpretation K n (.mul m) xs i = ∑ j, xs j i := by
  rfl

/-- Constant gates have zero formal degree vector under `spVarInterpretation`. -/
@[simp] theorem spVarInterpretation_const (a : K) (xs : Fin 0 → Fin n → ℕ) :
    spVarInterpretation K n (.const a) xs = 0 := by
  rfl

/-- The formal variable-degree vector of an unbounded fan-in arithmetic formula. -/
def spFormulaVar (F : SPFormula K n) : Fin n → ℕ :=
  F.eval (spVarInterpretation K n) (fun i => Pi.single i 1)

/-- An input leaf has unit degree vector. -/
@[simp] theorem spFormulaVar_input (i : Fin n) :
    spFormulaVar (.input i : SPFormula K n) = Pi.single i 1 := by
  rfl

/-- A constant formula has zero degree vector. -/
@[simp] theorem spFormulaVar_const (a : K) :
    spFormulaVar (SPFormula.const a : SPFormula K n) = 0 := by
  rfl

/-- A sum gate formula takes the coordinatewise maximum of its children's degree vectors. -/
@[simp] theorem spFormulaVar_add {m : ℕ} (c : Fin m → K) (F : Fin m → SPFormula K n) (i : Fin n) :
    spFormulaVar (SPFormula.add c F) i = Finset.univ.sup fun j => spFormulaVar (F j) i := by
  rfl

/-- A product gate formula takes the coordinatewise sum of its children's degree vectors. -/
@[simp] theorem spFormulaVar_mul {m : ℕ} (F : Fin m → SPFormula K n) (i : Fin n) :
    spFormulaVar (SPFormula.mul F) i = ∑ j, spFormulaVar (F j) i := by
  rfl

/-- Syntactic multi-`k`-icity for an unbounded fan-in formula: every subformula has formal degree
at most `k` in each variable. -/
def SPFormulaIsMultiKic (F : SPFormula K n) (k : ℕ) : Prop :=
  match F with
  | .input i => ∀ j, (Pi.single i 1 : Fin n → ℕ) j ≤ k
  | .gate op args =>
    (∀ i, spFormulaVar (.gate op args) i ≤ k) ∧ ∀ j, SPFormulaIsMultiKic (args j) k

/-- A formula whose root formal degree vector is bounded by `k` in every coordinate is
syntactically multi-`k`-ic (since `spFormulaVar` is monotone toward the leaves). -/
theorem spFormulaIsMultiKic_of_root_le {F : SPFormula K n} {k : ℕ}
    (h : ∀ i, spFormulaVar F i ≤ k) : SPFormulaIsMultiKic F k := by
  induction F with
  | input i => exact h
  | gate op args ih =>
    refine ⟨h, fun j => ih j fun i => ?_⟩
    cases op with
    | add m c =>
      exact (Finset.le_sup (f := fun a => spFormulaVar (args a) i) (Finset.mem_univ j)).trans (h i)
    | mul m =>
      exact (Finset.single_le_sum (f := fun a => spFormulaVar (args a) i)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans (h i)
    | const a => exact j.elim0

/-- The formal variable-degree vector of every wire in an `SPCircuit`. -/
def spCircuitWireVar (C : SPCircuit K n) : Wire n C.size → (Fin n → ℕ) :=
  C.program.trace (spVarInterpretation K n) (fun i => Pi.single i 1)

/-- `spCircuitWireVar` agrees with the program trace under `spVarInterpretation`. -/
theorem spCircuitWireVar_eq_trace (C : SPCircuit K n) (w : Wire n C.size) :
    spCircuitWireVar C w =
      C.program.trace (spVarInterpretation K n) (fun i => Pi.single i 1) w := by
  rfl

/-- The formal variable-degree vector of an input wire is the unit basis vector. -/
@[simp] theorem spCircuitWireVar_input (C : SPCircuit K n) (i : Fin n) :
    spCircuitWireVar C (.input i) = Pi.single i 1 := by
  rfl

/-- The formal variable-degree vector of a gate wire equals `spVarInterpretation` on its
children. -/
theorem spCircuitWireVar_gate (C : SPCircuit K n) (k : Fin C.size) :
    spCircuitWireVar C (.gate k) =
      spVarInterpretation K n (C.program.lines k).op
        fun a => spCircuitWireVar C ((C.program.lines k).wires a) :=
  C.program.trace_gate (spVarInterpretation K n) (fun i => Pi.single i 1) k

/-- The formal variable-degree vector at the output of an `SPCircuit`. -/
def spCircuitVar (C : SPCircuit K n) : Fin n → ℕ :=
  spCircuitWireVar C (C.outputs 0)

/-- `spCircuitVar` is `spCircuitWireVar` at the output wire. -/
theorem spCircuitVar_eq (C : SPCircuit K n) :
    spCircuitVar C = spCircuitWireVar C (C.outputs 0) := by
  rfl

/-- The number of edges of an `SPCircuit` (sum of fan-ins of all gates). -/
def spCircuitEdgeCount (C : SPCircuit K n) : ℕ :=
  C.program.cost (sigmaPiSignature K).Arity

/-- `spCircuitEdgeCount` is the total operation arity cost of `C.program`. -/
theorem spCircuitEdgeCount_eq (C : SPCircuit K n) :
    spCircuitEdgeCount C = C.program.cost (sigmaPiSignature K).Arity := by
  rfl

/-- The edge count of a compiled formula is strictly less than its node count. -/
theorem spCircuitEdgeCount_toCircuit_lt (F : SPFormula K n) :
    spCircuitEdgeCount F.toCircuit < F.nodeCount := by
  rw [spCircuitEdgeCount, Formula.cost_toCircuit]
  have haux : ∀ G : SPFormula K n,
      G.cost (sigmaPiSignature K).Arity + 1 = G.nodeCount := by
    intro G
    induction G with
    | input i => simp
    | gate op args ih =>
      simp only [Formula.cost_gate, Formula.nodeCount_gate]
      have hsum : ∑ j, ((args j).cost (sigmaPiSignature K).Arity + 1) =
          ∑ j, (args j).nodeCount :=
        Finset.sum_congr rfl fun j _ => ih j
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one] at hsum
      change (∑ j, (args j).cost (sigmaPiSignature K).Arity) + (sigmaPiSignature K).Arity op + 1 =
        (∑ j, (args j).nodeCount) + 1
      omega
  have := haux F
  omega

/-- The gate count of a compiled formula is at most its node count. -/
theorem size_toCircuit_le_nodeCount (F : SPFormula K n) :
    F.toCircuit.size ≤ F.nodeCount := by
  rw [Formula.size_toCircuit, Formula.nodeCount]
  exact Nat.le_add_right _ _

/-- **Definition 17 (Syntactically multi-`k`-ic circuits)** on `SPCircuit`: every gate and the
output wire have formal degree at most `k` in every variable. -/
def IsSyntacticallyMultiKic (C : SPCircuit K n) (k : ℕ) : Prop :=
  (∀ g : Fin C.size, ∀ i : Fin n, spCircuitWireVar C (.gate g) i ≤ k) ∧
    (∀ i : Fin n, spCircuitVar C i ≤ k)

/-- Constructor for `IsSyntacticallyMultiKic`. -/
theorem isSyntacticallyMultiKic_mk {C : SPCircuit K n} {k : ℕ}
    (hg : ∀ g : Fin C.size, ∀ i : Fin n, spCircuitWireVar C (.gate g) i ≤ k)
    (ho : ∀ i : Fin n, spCircuitVar C i ≤ k) : IsSyntacticallyMultiKic C k :=
  ⟨hg, ho⟩

/-- Every gate of a syntactically multi-`k`-ic `SPCircuit` has formal degree at most `k`. -/
theorem IsSyntacticallyMultiKic.gate_le {C : SPCircuit K n} {k : ℕ}
    (hC : IsSyntacticallyMultiKic C k) (g : Fin C.size) (i : Fin n) :
    spCircuitWireVar C (.gate g) i ≤ k :=
  hC.1 g i

/-- The output wire of a syntactically multi-`k`-ic `SPCircuit` has formal degree at most `k`. -/
theorem IsSyntacticallyMultiKic.out_le {C : SPCircuit K n} {k : ℕ}
    (hC : IsSyntacticallyMultiKic C k) (i : Fin n) :
    spCircuitVar C i ≤ k :=
  hC.2 i

/-- For `k ≥ 1`, syntactic multi-`k`-icity holds on every wire (inputs and gates alike). -/
theorem IsSyntacticallyMultiKic.wire_le {C : SPCircuit K n} {k : ℕ}
    (hC : IsSyntacticallyMultiKic C k) (hk : 1 ≤ k) (w : Wire n C.size) (i : Fin n) :
    spCircuitWireVar C w i ≤ k := by
  cases w with
  | input j =>
    change (Pi.single j 1 : Fin n → ℕ) i ≤ k
    by_cases hij : i = j
    · subst hij; simpa using hk
    · simp [Pi.single_eq_of_ne hij]
  | gate g => exact hC.1 g i

/-- **Definition 1 (Syntactically multilinear circuits)** on `SPCircuit`: at every product gate,
the sets of variables appearing in the subcircuits rooted at its inputs are pairwise disjoint. -/
def IsSyntacticallyMultilinear (C : SPCircuit K n) : Prop :=
  ∀ (g : Fin C.size) (m : ℕ), (C.program.lines g).op = .mul m →
    Pairwise (Disjoint on fun a => C.program.wireSupport ((C.program.lines g).wires a))

/-- A variable lies in the syntactic input support of a wire if and only if its formal degree
coordinate at that wire is positive. -/
theorem mem_wireSupport_iff_pos_spCircuitWireVar (C : SPCircuit K n) (w : Wire n C.size)
    (i : Fin n) : i ∈ C.program.wireSupport w ↔ 0 < spCircuitWireVar C w i := by
  refine C.program.wire_induction
    (P := fun w => i ∈ C.program.wireSupport w ↔ 0 < spCircuitWireVar C w i)
    (fun j => ?_) (fun g ih => ?_) w
  · simp only [Program.wireSupport_input, Finset.mem_singleton, spCircuitWireVar,
      Program.trace_input]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  · change i ∈ C.program.trace (supportInterpretation _ n) (fun j => {j}) (.gate g) ↔
      0 < C.program.trace (spVarInterpretation K n) (fun j => Pi.single j 1) (.gate g) i
    rw [C.program.trace_gate, C.program.trace_gate]
    generalize C.program.lines g = l at ih ⊢
    rcases l with ⟨op, wires⟩
    cases op with
    | add m c =>
      simp only [supportInterpretation, spVarInterpretation, Finset.mem_biUnion, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨a, ha⟩
        have hpos : 0 < spCircuitWireVar C (wires a) i := (ih a).mp ha
        exact lt_of_lt_of_le hpos
          (Finset.le_sup (f := fun j => spCircuitWireVar C (wires j) i) (Finset.mem_univ a))
      · intro hpos
        by_contra hall
        push Not at hall
        have hzero : Finset.univ.sup (fun a => spCircuitWireVar C (wires a) i) ≤ 0 :=
          Finset.sup_le fun a _ =>
            (Nat.eq_zero_of_not_pos fun h => hall a ((ih a).mpr h)).le
        exact (not_le_of_gt hpos) hzero
    | mul m =>
      simp only [supportInterpretation, spVarInterpretation, Finset.mem_biUnion, Finset.mem_univ,
        true_and]
      rw [Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
      constructor
      · rintro ⟨a, ha⟩
        exact ⟨a, Finset.mem_univ a, (ih a).mp ha⟩
      · rintro ⟨a, -, ha⟩
        exact ⟨a, (ih a).mpr ha⟩
    | const a =>
      simp [supportInterpretation, spVarInterpretation]

/-- **Equivalence of Definition 1 and Definition 17 (`k = 1`)**: an `SPCircuit` is syntactically
multilinear if and only if it is syntactically multi-`1`-ic. -/
theorem isSyntacticallyMultilinear_iff_multiKic_one (C : SPCircuit K n) :
    IsSyntacticallyMultilinear C ↔ IsSyntacticallyMultiKic C 1 := by
  constructor
  · intro hml
    have hwire : ∀ w : Wire n C.size, ∀ i : Fin n, spCircuitWireVar C w i ≤ 1 := by
      intro w
      refine C.program.wire_induction
        (P := fun w => ∀ i, spCircuitWireVar C w i ≤ 1) (fun j i => ?_) (fun g ih i => ?_) w
      · change (Pi.single j 1 : Fin n → ℕ) i ≤ 1
        by_cases hij : i = j
        · subst hij; simp
        · simp [Pi.single_eq_of_ne hij]
      · change C.program.trace (spVarInterpretation K n) (fun j => Pi.single j 1) (.gate g) i ≤ 1
        rw [C.program.trace_gate]
        have hmlg := hml g
        generalize C.program.lines g = l at ih hmlg ⊢
        rcases l with ⟨op, wires⟩
        cases op with
        | add m c =>
          simp only [spVarInterpretation]
          exact Finset.sup_le fun a _ => ih a i
        | const a =>
          simp [spVarInterpretation]
        | mul m =>
          change ∑ a, spCircuitWireVar C (wires a) i ≤ 1
          have hdisj : Pairwise (Disjoint on fun a => C.program.wireSupport (wires a)) :=
            hmlg m rfl
          by_cases hex : ∃ a, 0 < spCircuitWireVar C (wires a) i
          · obtain ⟨a₀, ha₀⟩ := hex
            have hmem₀ : i ∈ C.program.wireSupport (wires a₀) :=
              (mem_wireSupport_iff_pos_spCircuitWireVar C _ i).mpr ha₀
            have hrest : ∀ a ∈ (Finset.univ : Finset (Fin m)), a ≠ a₀ →
                spCircuitWireVar C (wires a) i = 0 := by
              intro a _ hne
              by_contra hnz
              have hmem := (mem_wireSupport_iff_pos_spCircuitWireVar C _ i).mpr
                (Nat.pos_of_ne_zero hnz)
              exact Finset.disjoint_left.mp (hdisj hne) hmem hmem₀
            rw [Finset.sum_eq_single a₀ hrest (by simp)]
            exact ih a₀ i
          · push Not at hex
            have hzero : ∀ a, spCircuitWireVar C (wires a) i = 0 :=
              fun a => Nat.le_zero.mp (hex a)
            simp [hzero]
    exact ⟨fun g i => hwire (.gate g) i, fun i => hwire (C.outputs 0) i⟩
  · intro hmk g m hop a b hab
    change Disjoint (C.program.wireSupport ((C.program.lines g).wires a))
      (C.program.wireSupport ((C.program.lines g).wires b))
    rw [Finset.disjoint_left]
    intro i hia hib
    have ha : 1 ≤ spCircuitWireVar C ((C.program.lines g).wires a) i :=
      (mem_wireSupport_iff_pos_spCircuitWireVar C _ i).mp hia
    have hb : 1 ≤ spCircuitWireVar C ((C.program.lines g).wires b) i :=
      (mem_wireSupport_iff_pos_spCircuitWireVar C _ i).mp hib
    have hgate : spCircuitWireVar C (.gate g) i ≤ 1 := hmk.1 g i
    change C.program.trace (spVarInterpretation K n) (fun j => Pi.single j 1) (.gate g) i ≤ 1
      at hgate
    rw [C.program.trace_gate] at hgate
    have haux : ∀ (l : Line (sigmaPiSignature K) n C.size),
        l.op = .mul m →
        spVarInterpretation K n l.op
          (fun c => spCircuitWireVar C (l.wires c)) i ≤ 1 →
        ∀ a b : Fin ((sigmaPiSignature K).Arity l.op), a ≠ b →
          1 ≤ spCircuitWireVar C (l.wires a) i →
          1 ≤ spCircuitWireVar C (l.wires b) i → False := by
      rintro ⟨op, wires⟩ hop' hgate' a' b' hab' ha' hb'
      dsimp only at hop' ha' hb'
      subst hop'
      have hsum : ∑ c, spCircuitWireVar C (wires c) i ≤ 1 := hgate'
      have hpair : ({a', b'} : Finset _) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset (f := fun c => spCircuitWireVar C (wires c) i) hpair
      rw [Finset.sum_pair hab'] at hle
      omega
    exact haux (C.program.lines g) hop hgate a b hab ha hb

/-- **Remark in Definition 11**: for a syntactically multilinear circuit, $|\mathrm{Var}(w)|$
is precisely the number of distinct variables in the subcircuit rooted at `w`. -/
theorem varNorm_eq_card_wireSupport_of_multilinear {C : SPCircuit K n}
    (hC : IsSyntacticallyMultilinear C) (w : Wire n C.size) :
    varNorm (spCircuitWireVar C w) = (C.program.wireSupport w).card := by
  have hle : ∀ i, spCircuitWireVar C w i ≤ 1 :=
    ((isSyntacticallyMultilinear_iff_multiKic_one C).mp hC).wire_le le_rfl w
  rw [varNorm, Finset.card_eq_sum_ones,
    show C.program.wireSupport w = Finset.univ.filter (· ∈ C.program.wireSupport w) by simp,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ C.program.wireSupport w
  · simp only [hi, ↓reduceIte]
    have hpos := (mem_wireSupport_iff_pos_spCircuitWireVar C w i).mp hi
    have h1 := hle i
    omega
  · simp only [hi, ↓reduceIte]
    have hnp : ¬ 0 < spCircuitWireVar C w i :=
      mt (mem_wireSupport_iff_pos_spCircuitWireVar C w i).mpr hi
    omega

/-- The formal degree vector of a formula compiled to an `SPCircuit` matches the formula's degree
vector. -/
theorem spCircuitVar_toCircuit (F : SPFormula K n) :
    spCircuitVar F.toCircuit = spFormulaVar F :=
  F.eval_toCircuit (spVarInterpretation K n) (fun i => Pi.single i 1) 0

/-- Compiling a syntactically multi-`k`-ic formula produces a syntactically multi-`k`-ic
`SPCircuit`. -/
theorem isSyntacticallyMultiKic_toCircuit {F : SPFormula K n} {k : ℕ}
    (hF : SPFormulaIsMultiKic F k) : IsSyntacticallyMultiKic F.toCircuit k := by
  refine ⟨fun g i => ?_, fun i => ?_⟩
  · have hsub : SPFormulaIsMultiKic (F.toCircuit.program.gateFormula g) k :=
      Formula.gateFormula_toCircuit_of_closed (fun G => SPFormulaIsMultiKic G k)
        (fun op args j h => h.2 j) hF g
    have hval : spCircuitWireVar F.toCircuit (.gate g) =
        spFormulaVar (F.toCircuit.program.gateFormula g) := by
      simp [spCircuitWireVar, spFormulaVar]
    rw [hval]
    cases hgf : F.toCircuit.program.gateFormula g with
    | input j => rw [hgf] at hsub; exact hsub i
    | gate op args => rw [hgf] at hsub; exact hsub.1 i
  · rw [spCircuitVar_toCircuit]
    cases F with
    | input j => exact hF i
    | gate op args => exact hF.1 i

/-- Every monomial in the support of the polynomial computed at a wire of an `SPCircuit` is
coordinatewise bounded by `spCircuitWireVar`. -/
theorem mem_support_spCircuit_le_wireVar [CommSemiring K] (C : SPCircuit K n)
    (w : Wire n C.size) {m : Fin n →₀ ℕ}
    (hm : m ∈ (C.program.trace (sigmaPiInterpretationWith K MvPolynomial.C)
      MvPolynomial.X w).support) (i : Fin n) :
    m i ≤ spCircuitWireVar C w i := by
  have hall : ∀ w : Wire n C.size,
      ∀ m ∈ (C.program.trace (sigmaPiInterpretationWith K MvPolynomial.C)
        MvPolynomial.X w).support, m i ≤ spCircuitWireVar C w i := by
    intro w'
    refine C.program.wire_induction
      (P := fun w => ∀ m ∈ (C.program.trace (sigmaPiInterpretationWith K MvPolynomial.C)
        MvPolynomial.X w).support, m i ≤ spCircuitWireVar C w i)
      (fun j m hm => ?_) (fun g ih m hm => ?_) w'
    · simp only [Program.trace_input, spCircuitWireVar] at hm ⊢
      have hm' := eq_single_of_mem_support_X hm
      subst hm'
      by_cases hij : i = j
      · subst hij; simp
      · simp [Ne.symm hij]
    · change m ∈ (C.program.trace (sigmaPiInterpretationWith K MvPolynomial.C)
        MvPolynomial.X (.gate g)).support at hm
      change m i ≤ C.program.trace (spVarInterpretation K n)
        (fun j => Pi.single j 1) (.gate g) i
      rw [C.program.trace_gate] at hm ⊢
      generalize C.program.lines g = l at ih hm ⊢
      rcases l with ⟨op, wires⟩
      cases op with
      | const a =>
        simp only [sigmaPiInterpretationWith, spVarInterpretation] at hm ⊢
        simp [eq_zero_of_mem_support_C hm]
      | add r c =>
        simp only [sigmaPiInterpretationWith, spVarInterpretation] at hm ⊢
        obtain ⟨a, -, ha⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
        have hma : m ∈ (C.program.trace (sigmaPiInterpretationWith K MvPolynomial.C)
            MvPolynomial.X (wires a)).support := by
          obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ :=
            Finset.mem_add.mp (MvPolynomial.support_mul (MvPolynomial.C (c a)) _ ha)
          rw [eq_zero_of_mem_support_C hm₁, zero_add]
          exact hm₂
        exact (ih a m hma).trans
          (Finset.le_sup (f := fun j => spCircuitWireVar C (wires j) i) (Finset.mem_univ a))
      | mul r =>
        simp only [sigmaPiInterpretationWith, spVarInterpretation] at hm ⊢
        have hprod : ∀ (s : Finset (Fin r)) (f : Fin r → MvPolynomial (Fin n) K)
            (d : Fin r → ℕ), (∀ a ∈ s, ∀ m' ∈ (f a).support, m' i ≤ d a) →
            ∀ m' ∈ (∏ a ∈ s, f a).support, m' i ≤ ∑ a ∈ s, d a := by
          intro s f d hbd
          classical
          induction s using Finset.induction_on with
          | empty =>
            intro m' hm'
            simp only [Finset.prod_empty, Finset.sum_empty] at hm' ⊢
            have hm0 : m' = 0 := by
              have : (1 : MvPolynomial (Fin n) K) = MvPolynomial.C 1 := rfl
              rw [this] at hm'
              exact eq_zero_of_mem_support_C hm'
            simp [hm0]
          | insert a s ha ihs =>
            intro m' hm'
            rw [Finset.prod_insert ha] at hm'
            rw [Finset.sum_insert ha]
            obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ :=
              Finset.mem_add.mp (MvPolynomial.support_mul (f a) (∏ b ∈ s, f b) hm')
            exact Nat.add_le_add (hbd a (Finset.mem_insert_self a s) m₁ hm₁)
              (ihs (fun b hb => hbd b (Finset.mem_insert_of_mem hb)) m₂ hm₂)
        exact hprod Finset.univ _ _ (fun a _ m' hm' => ih a m' hm') m hm
  exact hall w m hm

end SPCircuitVar

end Papers.lipics_icalp_2019_78

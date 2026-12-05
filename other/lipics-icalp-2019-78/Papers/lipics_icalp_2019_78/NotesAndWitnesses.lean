module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mrinal Kumar, Rafael Oliveira, and Ramprasad
   Saptharishi, "Towards Optimal Depth Reductions for Syntactically Multilinear Circuits",
   lipics-icalp-2019-78, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2019.78. Original paper
   copyright (c) the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_icalp_2019_78.DepthReduction
public import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Joint Non-Vacuity Witnesses and Source-Discrepancy Counterexamples

This module provides two classes of kernel-checked witnesses under standard Lean axioms:

1. **Joint-hypothesis non-vacuity witnesses on non-degenerate intended-domain circuits over `ℚ`**:
   - a 3-variable syntactically multilinear `SPCircuit ℚ 3` computing `(X 0 + X 1) * X 2` (edge
     count `4`) inhabiting Theorems 7, 8, and 20 and Lemma 21,
   - a 3-variable syntactically multi-2-ic, non-multilinear `SPCircuit ℚ 3` computing
     `X 0 ^ 2 + X 1 * X 2` (edge count `6`) inhabiting Theorem 8 for `k = 2`,
   - a 3-variable right-heavy fan-in-2 arithmetic circuit inhabiting Lemma 19 (both frontier
     decompositions at `m = 2`) and Theorem 20,
   - an explicit `d n = n` growth-rate witness inhabiting the asymptotic degree hypothesis
     `d = ω(n / log n)` of Corollary 9.
2. **Case-1 source-discrepancy counterexamples** (documented collegially in `README.md`
   `## Formalization Notes`):
   - `counterexample_obs15_quotientVar`: shows that Observation 15's unguarded monotonicity and
     product-gate identity for `Var(u : v)` fail on left children of multiplication gates and when
     `v` is not right-reachable from the right child (or when `u = v`),
   - `counterexample_lemma19_eq1_m_eq_one`: shows that Lemma 19 equation (1) fails at `m = 1` on
     the right-heavy circuit `X 0 + 1` (explaining the sharp bound `2 ≤ m ≤ |Var(u)|`),
   - `counterexample_lemma19_eq2_without_quotientVar_hyp`: shows that Lemma 19 equation (2) fails
     when `|Var(v)| < m ≤ |Var(u)|` holds but `|Var(u : v)| < m` (explaining the sharp bound
     `1 ≤ m ≤ |Var(u : v)|`),
   - `counterexample_thm20_unweighted_product_balanced_neg_X`: shows that over `ℚ`, even with
     arbitrary field constants `.const a` allowed, no syntactically multilinear `IsProductBalanced`
     circuit with unweighted addition gates computes `-X 0` (explaining why edge scalars and the
     alternating invariant `IsGateBalanced` are genuinely required in Theorem 20).
-/

namespace Papers.lipics_icalp_2019_78

open Cslib.Circuits
open Cslib.Circuits.Arithmetic
open Filter

public section

/-! ### Non-degenerate intended-domain witness circuits over `ℚ` -/

/-- A 3-variable syntactically multilinear `SPCircuit ℚ 3` computing `(X 0 + X 1) * X 2` with
4 edges. -/
abbrev witnessMultilinearSP : SPCircuit ℚ 3 where
  size := 2
  program :=
    ((Program.empty : Program (sigmaPiSignature ℚ) 3 0).gate
      ⟨.add 2 ![1, 1], ![.input 0, .input 1]⟩).gate
      ⟨.mul 2, ![.gate 0, .input 2]⟩
  outputs := fun _ => .gate 1

/-- A 3-variable syntactically multi-2-ic (non-multilinear) `SPCircuit ℚ 3` computing
`X 0 * X 0 + X 1 * X 2` with 6 edges. -/
abbrev witnessMulti2icSP : SPCircuit ℚ 3 where
  size := 3
  program :=
    (((Program.empty : Program (sigmaPiSignature ℚ) 3 0).gate
      ⟨.mul 2, ![.input 0, .input 0]⟩).gate
      ⟨.mul 2, ![.input 1, .input 2]⟩).gate
      ⟨.add 2 ![1, 1], ![.gate 0, .gate 1]⟩
  outputs := fun _ => .gate 2

/-- A 3-variable right-heavy syntactically multilinear fan-in-2 arithmetic circuit over `ℚ`
computing `X 2 * (X 1 * (X 0 + 1))`. Gate 0 is `const 1`, gate 1 is `X 0 + gate 0`, gate 2 is
`X 1 * gate 1`, and gate 3 is `X 2 * gate 2`. -/
abbrev witnessRightHeavyArith : Circuit (arithSignature ℚ) 3 1 where
  size := 4
  program :=
    ((((Program.empty : Program (arithSignature ℚ) 3 0).gate
      ⟨.const 1, Fin.elim0⟩).gate
      ⟨.add, ![.input 0, .gate 0]⟩).gate
      ⟨.mul, ![.input 1, .gate 1]⟩).gate
      ⟨.mul, ![.input 2, .gate 2]⟩
  outputs := fun _ => .gate 3

private theorem witnessMultilinearSP_poly :
    witnessMultilinearSP.polynomial =
      (MvPolynomial.X 0 + MvPolynomial.X 1) * MvPolynomial.X 2 := by
  change witnessMultilinearSP.program.trace (sigmaPiInterpretationWith ℚ MvPolynomial.C)
    MvPolynomial.X (.gate (Fin.last 1)) = _
  dsimp only [witnessMultilinearSP]
  rw [Program.trace_gate_last]
  simp only [sigmaPiInterpretationWith_mul, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Program.trace_input]
  rw [show (Wire.gate (0 : Fin 1) : Wire 3 1) = .gate (Fin.last 0) from rfl,
    Program.trace_gate_last]
  simp [Fin.sum_univ_two]

private theorem witnessMultilinearSP_var_gate0 (i : Fin 3) :
    spCircuitWireVar witnessMultilinearSP (.gate 0) i =
      (if i = 0 ∨ i = 1 then 1 else 0) := by
  rw [spCircuitWireVar_eq_trace]
  dsimp only [witnessMultilinearSP]
  rw [show (Wire.gate (0 : Fin 2) : Wire 3 2) = Wire.castSucc (.gate (Fin.last 0)) from rfl,
    Program.trace_gate_castSucc, Program.trace_gate_last, spVarInterpretation_add]
  fin_cases i
  · exact le_antisymm
      (Finset.sup_le fun j _ => by fin_cases j <;> simp)
      (le_trans (by simp) (Finset.le_sup (f := fun j : Fin 2 =>
        Program.empty.trace (spVarInterpretation ℚ 3) (fun x => Pi.single x 1)
          (![Wire.input 0, Wire.input 1] j) 0) (Finset.mem_univ (0 : Fin 2))))
  · exact le_antisymm
      (Finset.sup_le fun j _ => by fin_cases j <;> simp)
      (le_trans (by simp) (Finset.le_sup (f := fun j : Fin 2 =>
        Program.empty.trace (spVarInterpretation ℚ 3) (fun x => Pi.single x 1)
          (![Wire.input 0, Wire.input 1] j) 1) (Finset.mem_univ (1 : Fin 2))))
  · exact le_antisymm
      (Finset.sup_le fun j _ => by fin_cases j <;> simp)
      (Nat.zero_le _)

private theorem witnessMultilinearSP_var_gate1 (i : Fin 3) :
    spCircuitWireVar witnessMultilinearSP (.gate 1) i = 1 := by
  rw [spCircuitWireVar_eq_trace]
  dsimp only [witnessMultilinearSP]
  rw [show (Wire.gate (1 : Fin 2) : Wire 3 2) = .gate (Fin.last 1) from rfl,
    Program.trace_gate_last, spVarInterpretation_mul, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Program.trace_input]
  have h0 : ((Program.empty : Program (sigmaPiSignature ℚ) 3 0).gate
      ⟨.add 2 ![1, 1], ![.input 0, .input 1]⟩).trace
      (spVarInterpretation ℚ 3) (fun x => Pi.single x 1) (.gate 0) i =
      spCircuitWireVar witnessMultilinearSP (.gate 0) i := by
    rw [spCircuitWireVar_eq_trace]
    exact (congrFun (Program.trace_gate_castSucc _ _ _ _ (.gate (0 : Fin 1))) i).symm
  rw [h0, witnessMultilinearSP_var_gate0]
  fin_cases i <;> simp

private theorem witnessMultilinearSP_ml : IsSyntacticallyMultilinear witnessMultilinearSP := by
  rw [isSyntacticallyMultilinear_iff_multiKic_one]
  refine isSyntacticallyMultiKic_mk (fun g i => ?_) (fun i => ?_)
  · fin_cases g
    · change spCircuitWireVar witnessMultilinearSP (.gate 0) i ≤ 1
      rw [witnessMultilinearSP_var_gate0]; split_ifs <;> omega
    · change spCircuitWireVar witnessMultilinearSP (.gate 1) i ≤ 1
      rw [witnessMultilinearSP_var_gate1]
  · rw [spCircuitVar_eq]
    change spCircuitWireVar witnessMultilinearSP (.gate 1) i ≤ 1
    rw [witnessMultilinearSP_var_gate1]

private theorem witnessMultilinearSP_edges : spCircuitEdgeCount witnessMultilinearSP = 4 := by
  rw [spCircuitEdgeCount_eq]
  simp [Program.cost_gate, Program.cost_empty, SigmaPiOp.arity]

private theorem witnessMultilinearSP_poly_ne_zero : witnessMultilinearSP.polynomial ≠ 0 := by
  rw [witnessMultilinearSP_poly]
  intro h
  have hev := congrArg (MvPolynomial.eval (fun _ : Fin 3 => (1 : ℚ))) h
  simp at hev

/-- Joint non-vacuity witness for **Theorem 7**, **Theorem 8**, **Theorem 20**, and **Lemma 21** on
the non-degenerate 3-variable syntactically multilinear circuit `witnessMultilinearSP` over `ℚ`. -/
theorem nonvacuity_theorems_7_8_20_and_lemma_21 :
    IsSyntacticallyMultilinear witnessMultilinearSP ∧
    witnessMultilinearSP.polynomial = (MvPolynomial.X 0 + MvPolynomial.X 1) * MvPolynomial.X 2 ∧
    witnessMultilinearSP.polynomial ≠ 0 ∧
    spCircuitEdgeCount witnessMultilinearSP = 4 ∧
    (∃ C₇ : SPCircuit ℚ 3,
      C₇.polynomial = witnessMultilinearSP.polynomial ∧
      C₇.productDepth ≤ 2 ∧
      IsSyntacticallyMultilinear C₇ ∧
      (C₇.size : ℝ) ≤ (4 : ℝ) ^ (2200 * Real.sqrt ((1 * 3 : ℝ) / Real.log 4))) ∧
    (∃ C₈ : SPCircuit ℚ 3,
      C₈.polynomial = witnessMultilinearSP.polynomial ∧
      C₈.productDepth ≤ 3 ∧
      IsSyntacticallyMultilinear C₈) ∧
    (∃ C₂₀ : SPCircuit ℚ 3,
      C₂₀.polynomial = witnessMultilinearSP.polynomial ∧
      IsSyntacticallyMultilinear C₂₀ ∧
      IsGateBalanced C₂₀ (92 * (4 + 1) ^ 2) ∧
      ∃ (topFanIn : ℕ) (coeffs : Fin topFanIn → ℚ) (mulFanIn : Fin topFanIn → ℕ)
        (factors : ∀ a : Fin topFanIn, Fin (mulFanIn a) → SPFormula ℚ 3),
        SPCircuit.polynomial
          (SPFormula.add coeffs fun a => SPFormula.mul (factors a)).toCircuit =
          witnessMultilinearSP.polynomial) := by
  have hml := witnessMultilinearSP_ml
  have hmk : IsSyntacticallyMultiKic witnessMultilinearSP 1 :=
    (isSyntacticallyMultilinear_iff_multiKic_one _).mp hml
  have hed := witnessMultilinearSP_edges
  obtain ⟨C₇, h7p, h7d, h7mk, h7s, _⟩ :=
    theorem_7_depth_four witnessMultilinearSP hmk (by omega : spCircuitEdgeCount _ ≤ 4) (by omega)
  obtain ⟨C₈, h8p, h8d, h8mk, _, _⟩ :=
    theorem_8_depth_reduction witnessMultilinearSP hmk (by omega : spCircuitEdgeCount _ ≤ 4)
      (by omega) (Δ := 3) (by omega)
  obtain ⟨C₂₀, h20p, _, h20mk, h20b, _, _⟩ := theorem_20_spCircuit witnessMultilinearSP
  rw [hed] at h20b
  obtain ⟨tf, co, mf, fac, h21p, _, _, _, _, _, _⟩ :=
    lemma_21_of_gateBalanced C₂₀ (by omega : 2 ≤ 92 * (4 + 1) ^ 2) (by omega : 1 ≤ 2)
      (h20mk 1 hmk) h20b
  refine ⟨hml, witnessMultilinearSP_poly, witnessMultilinearSP_poly_ne_zero, hed,
    ⟨C₇, h7p, h7d, (isSyntacticallyMultilinear_iff_multiKic_one C₇).mpr h7mk,
      by simpa using h7s⟩,
    ⟨C₈, h8p, h8d, (isSyntacticallyMultilinear_iff_multiKic_one C₈).mpr h8mk⟩,
    ⟨C₂₀, h20p, (isSyntacticallyMultilinear_iff_multiKic_one C₂₀).mpr (h20mk 1 hmk), h20b,
      tf, co, mf, fac, h21p.trans h20p⟩⟩

private theorem witnessMulti2icSP_var_gate0 (i : Fin 3) :
    spCircuitWireVar witnessMulti2icSP (.gate 0) i = if i = 0 then 2 else 0 := by
  rw [spCircuitWireVar_eq_trace]
  dsimp only [witnessMulti2icSP]
  rw [show (Wire.gate (0 : Fin 3) : Wire 3 3) =
      Wire.castSucc (Wire.castSucc (.gate (Fin.last 0))) from rfl,
    Program.trace_gate_castSucc, Program.trace_gate_castSucc, Program.trace_gate_last,
    spVarInterpretation_mul, Fin.sum_univ_two]
  fin_cases i <;> simp

private theorem witnessMulti2icSP_var_gate1 (i : Fin 3) :
    spCircuitWireVar witnessMulti2icSP (.gate 1) i = if i = 1 ∨ i = 2 then 1 else 0 := by
  rw [spCircuitWireVar_eq_trace]
  dsimp only [witnessMulti2icSP]
  rw [show (Wire.gate (1 : Fin 3) : Wire 3 3) = Wire.castSucc (.gate (Fin.last 1)) from rfl,
    Program.trace_gate_castSucc, Program.trace_gate_last, spVarInterpretation_mul, Fin.sum_univ_two]
  fin_cases i <;> simp

private theorem witnessMulti2icSP_var_gate2 (i : Fin 3) :
    spCircuitWireVar witnessMulti2icSP (.gate 2) i = if i = 0 then 2 else 1 := by
  rw [spCircuitWireVar_eq_trace]
  dsimp only [witnessMulti2icSP]
  rw [show (Wire.gate (2 : Fin 3) : Wire 3 3) = .gate (Fin.last 2) from rfl,
    Program.trace_gate_last, spVarInterpretation_add]
  let p2 : Program (sigmaPiSignature ℚ) 3 2 :=
    ((Program.empty : Program (sigmaPiSignature ℚ) 3 0).gate
      ⟨.mul 2, ![.input 0, .input 0]⟩).gate
      ⟨.mul 2, ![.input 1, .input 2]⟩
  let tv : Wire 3 2 → Fin 3 → ℕ :=
    p2.trace (spVarInterpretation ℚ 3) (fun y => Pi.single y 1)
  have h0 : ∀ x, tv (.gate 0) x = if x = 0 then 2 else 0 := fun x => by
    have h := (congrFun (Program.trace_gate_castSucc p2
      ⟨.add 2 ![1, 1], ![.gate 0, .gate 1]⟩ (spVarInterpretation ℚ 3) (fun y => Pi.single y 1)
      (.gate (0 : Fin 2))) x).symm
    have hw := witnessMulti2icSP_var_gate0 x
    rw [spCircuitWireVar_eq_trace] at hw
    exact h.trans hw
  have h1 : ∀ x, tv (.gate 1) x = if x = 1 ∨ x = 2 then 1 else 0 := fun x => by
    have h := (congrFun (Program.trace_gate_castSucc p2
      ⟨.add 2 ![1, 1], ![.gate 0, .gate 1]⟩ (spVarInterpretation ℚ 3) (fun y => Pi.single y 1)
      (.gate (1 : Fin 2))) x).symm
    have hw := witnessMulti2icSP_var_gate1 x
    rw [spCircuitWireVar_eq_trace] at hw
    exact h.trans hw
  change Finset.univ.sup (fun j : Fin 2 => tv (![Wire.gate 0, Wire.gate 1] j) i) = _
  fin_cases i
  · apply le_antisymm
    · refine Finset.sup_le fun j _ => ?_
      fin_cases j
      · change tv (.gate 0) 0 ≤ 2; rw [h0]; decide
      · change tv (.gate 1) 0 ≤ 2; rw [h1]; decide
    · exact le_trans (by change 2 ≤ tv (.gate 0) 0; rw [h0]; decide)
        (Finset.le_sup (f := fun j : Fin 2 => tv (![Wire.gate 0, Wire.gate 1] j) 0)
          (Finset.mem_univ (0 : Fin 2)))
  · apply le_antisymm
    · refine Finset.sup_le fun j _ => ?_
      fin_cases j
      · change tv (.gate 0) 1 ≤ 1; rw [h0]; decide
      · change tv (.gate 1) 1 ≤ 1; rw [h1]; decide
    · exact le_trans (by change 1 ≤ tv (.gate 1) 1; rw [h1]; decide)
        (Finset.le_sup (f := fun j : Fin 2 => tv (![Wire.gate 0, Wire.gate 1] j) 1)
          (Finset.mem_univ (1 : Fin 2)))
  · apply le_antisymm
    · refine Finset.sup_le fun j _ => ?_
      fin_cases j
      · change tv (.gate 0) 2 ≤ 1; rw [h0]; decide
      · change tv (.gate 1) 2 ≤ 1; rw [h1]; decide
    · exact le_trans (by change 1 ≤ tv (.gate 1) 2; rw [h1]; decide)
        (Finset.le_sup (f := fun j : Fin 2 => tv (![Wire.gate 0, Wire.gate 1] j) 2)
          (Finset.mem_univ (1 : Fin 2)))

/-- Joint non-vacuity witness for **Theorem 8** on a strictly multi-2-ic (non-multilinear)
3-variable circuit `witnessMulti2icSP` over `ℚ`. -/
theorem nonvacuity_theorem_8_multi2ic :
    IsSyntacticallyMultiKic witnessMulti2icSP 2 ∧
    ¬ IsSyntacticallyMultilinear witnessMulti2icSP ∧
    spCircuitEdgeCount witnessMulti2icSP = 6 ∧
    ∃ C' : SPCircuit ℚ 3,
      C'.polynomial = witnessMulti2icSP.polynomial ∧
      C'.productDepth ≤ 3 ∧
      IsSyntacticallyMultiKic C' 2 := by
  have hmk : IsSyntacticallyMultiKic witnessMulti2icSP 2 := by
    refine isSyntacticallyMultiKic_mk (fun g i => ?_) (fun i => ?_)
    · fin_cases g
      · change spCircuitWireVar witnessMulti2icSP (.gate 0) i ≤ 2
        rw [witnessMulti2icSP_var_gate0]; split_ifs <;> omega
      · change spCircuitWireVar witnessMulti2icSP (.gate 1) i ≤ 2
        rw [witnessMulti2icSP_var_gate1]; split_ifs <;> omega
      · change spCircuitWireVar witnessMulti2icSP (.gate 2) i ≤ 2
        rw [witnessMulti2icSP_var_gate2]; split_ifs <;> omega
    · rw [spCircuitVar_eq]
      change spCircuitWireVar witnessMulti2icSP (.gate 2) i ≤ 2
      rw [witnessMulti2icSP_var_gate2]; split_ifs <;> omega
  have hnotml : ¬ IsSyntacticallyMultilinear witnessMulti2icSP := by
    rw [isSyntacticallyMultilinear_iff_multiKic_one]
    intro h1
    have hle := h1.gate_le 0 0
    rw [witnessMulti2icSP_var_gate0] at hle
    simp at hle
  have hed : spCircuitEdgeCount witnessMulti2icSP = 6 := by
    rw [spCircuitEdgeCount_eq]
    simp [Program.cost_gate, Program.cost_empty, SigmaPiOp.arity]
  obtain ⟨C', hp, hd, hmk', _, _⟩ :=
    theorem_8_depth_reduction witnessMulti2icSP hmk (by omega : spCircuitEdgeCount _ ≤ 6)
      (by omega) (Δ := 3) (by omega)
  exact ⟨hmk, hnotml, hed, C', hp, hd, hmk'⟩

/-- Non-vacuity witness for the asymptotic degree-growth hypothesis `d = ω(n / log n)` of
**Corollary 9**, inhabited by `d n = n`. -/
theorem nonvacuity_corollary_9_degree_rate :
    Tendsto (fun n : ℕ => ((n : ℕ) : ℝ) / ((n : ℝ) / Real.log (n : ℝ))) atTop atTop := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine hlog.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  field_simp [hn_pos.ne']

/-- Joint non-vacuity witness for **Lemma 19** (both frontier decompositions at `m = 2`) and
**Theorem 20 (fan-in-2)** on `witnessRightHeavyArith` over `ℚ`. -/
theorem nonvacuity_lemma_19_and_theorem_20_arith :
    IsRightHeavy witnessRightHeavyArith.program ∧
    ArithCircuitIsMultiKic witnessRightHeavyArith 1 ∧
    varNorm (wireVar witnessRightHeavyArith.program (.gate 3)) = 3 ∧
    varNorm (quotientVar witnessRightHeavyArith.program (.gate 3) (.gate 0)) = 2 ∧
    RightReachable witnessRightHeavyArith.program (.gate 3) (.gate 0) ∧
    (∃ C' : SPCircuit ℚ 3,
      C'.polynomial = wirePoly witnessRightHeavyArith.program (witnessRightHeavyArith.outputs 0) ∧
      IsSyntacticallyMultilinear C' ∧
      IsGateBalanced C' (3 * 4 ^ 2 + 3 * 4 + 2)) := by
  let p := witnessRightHeavyArith.program
  have hl0 : p.lines 0 = ⟨.const 1, Fin.elim0⟩ := by
    dsimp only [p, witnessRightHeavyArith]
    rw [show (0 : Fin 4) = (((Fin.last 0).castSucc).castSucc).castSucc from rfl,
      Program.lines_gate_castSucc, Program.lines_gate_castSucc, Program.lines_gate_castSucc,
      Program.lines_gate_last]
    refine Line.ext rfl (funext fun a => a.elim0)
  have hl1 : p.lines 1 = ⟨.add, ![.input 0, .gate 0]⟩ := by
    dsimp only [p, witnessRightHeavyArith]
    rw [show (1 : Fin 4) = ((Fin.last 1).castSucc).castSucc from rfl,
      Program.lines_gate_castSucc, Program.lines_gate_castSucc, Program.lines_gate_last]
    refine Line.ext rfl (funext fun a => by fin_cases a <;> rfl)
  have hl2 : p.lines 2 = ⟨.mul, ![.input 1, .gate 1]⟩ := by
    dsimp only [p, witnessRightHeavyArith]
    rw [show (2 : Fin 4) = (Fin.last 2).castSucc from rfl,
      Program.lines_gate_castSucc, Program.lines_gate_last]
    refine Line.ext rfl (funext fun a => by fin_cases a <;> rfl)
  have hl3 : p.lines 3 = ⟨.mul, ![.input 2, .gate 2]⟩ := by
    dsimp only [p, witnessRightHeavyArith]
    rw [show (3 : Fin 4) = Fin.last 3 from rfl, Program.lines_gate_last]
    refine Line.ext rfl (funext fun a => by fin_cases a <;> rfl)
  have hw0 : wireVar p (.gate 0) = 0 := wireVar_const p 0 1 (by rw [hl0])
  have hw1 : wireVar p (.gate 1) = Pi.single 0 1 := by
    funext i
    rw [wireVar_add p 1 (.input 0) (.gate 0) hl1 i, wireVar_input, hw0]
    simp
  have hw2 : wireVar p (.gate 2) = Pi.single 1 1 + Pi.single 0 1 := by
    rw [wireVar_mul p 2 (.input 1) (.gate 1) hl2, wireVar_input, hw1]
  have hw3 : wireVar p (.gate 3) = fun _ => 1 := by
    funext i
    rw [wireVar_mul p 3 (.input 2) (.gate 2) hl3, Pi.add_apply, wireVar_input, hw2]
    fin_cases i <;> simp
  have hrh : IsRightHeavy p := by
    intro g w₁ w₂ hline
    fin_cases g
    · change p.lines 0 = _ at hline; rw [hl0] at hline; cases hline
    · change p.lines 1 = _ at hline; rw [hl1] at hline; cases hline
    · change p.lines 2 = _ at hline
      obtain ⟨rfl, rfl⟩ := line_mul_inj hline hl2
      rw [wireVar_input, hw1]
      simp
    · change p.lines 3 = _ at hline
      obtain ⟨rfl, rfl⟩ := line_mul_inj hline hl3
      rw [wireVar_input, hw2]
      simp
  have hmk : ArithCircuitIsMultiKic witnessRightHeavyArith 1 := by
    refine arithCircuitIsMultiKic_mk (arithProgramIsMultiKic_mk fun g i => ?_) fun i => ?_
    · fin_cases g
      · change wireVar p (.gate 0) i ≤ 1; rw [hw0]; simp
      · change wireVar p (.gate 1) i ≤ 1; rw [hw1]; fin_cases i <;> simp
      · change wireVar p (.gate 2) i ≤ 1; rw [hw2]; fin_cases i <;> simp
      · change wireVar p (.gate 3) i ≤ 1; rw [hw3]
    · change wireVar p (.gate 3) i ≤ 1
      rw [hw3]
  have hrr10 : RightReachable p (.gate 1) (.gate 0) :=
    (rightReachable_add_children p 1 hl1).2
  have hrr20 : RightReachable p (.gate 2) (.gate 0) :=
    (rightReachable_mul_right p 2 hl2).trans hrr10
  have hrr30 : RightReachable p (.gate 3) (.gate 0) :=
    (rightReachable_mul_right p 3 hl3).trans hrr20
  have hq10 : quotientVar p (.gate 1) (.gate 0) = 0 := by
    have hnot : ¬ RightReachable p (.input 0) (.gate 0) :=
      not_rightReachable_input_of_ne p 0 (by decide)
    funext i
    rw [quotientVar_add_of_ne p 1 (.gate 0) (.input 0) (.gate 0) (by decide) hl1 i,
      quotientVar_eq_zero_of_not_rightReachable p hnot, quotientVar_self]
    simp
  have hq20 : quotientVar p (.gate 2) (.gate 0) = Pi.single 1 1 := by
    rw [quotientVar_mul_of_rightReachable p 2 (.gate 0) (.input 1) (.gate 1) (by decide) hl2 hrr10,
      wireVar_input, hq10, add_zero]
  have hq30 : quotientVar p (.gate 3) (.gate 0) = Pi.single 2 1 + Pi.single 1 1 := by
    rw [quotientVar_mul_of_rightReachable p 3 (.gate 0) (.input 2) (.gate 2) (by decide) hl3 hrr20,
      wireVar_input, hq20]
  have hv3 : varNorm (wireVar p (.gate 3)) = 3 := by
    rw [hw3, varNorm_const]
  have hv30 : varNorm (quotientVar p (.gate 3) (.gate 0)) = 2 := by
    rw [hq30]; simp
  obtain ⟨C', hp', _, hmk', hbal', _, _⟩ := theorem_20_arithCircuit witnessRightHeavyArith
  exact ⟨hrh, hmk, hv3, hv30, hrr30, C', hp',
    (isSyntacticallyMultilinear_iff_multiKic_one C').mpr (hmk' 1 hmk), hbal'⟩

/-! ### Case-1 source-discrepancy counterexamples (`README.md ## Formalization Notes`) -/

/-- **Counterexample 1 (Observation 15, `paper.md:159-160`)**: on the 2-gate circuit over `ℚ`
with `gate 0 = X 0 * X 1` and `gate 1 = gate 0 * X 2`:
1. `gate 0` is a left child of `gate 1`, yet
   `quotientVar p (.gate 0) (.input 1) 0 = 1 > 0 = quotientVar p (.gate 1) (.input 1) 0`
   (refuting monotonicity of `Var(u : v)` along arbitrary ancestor-descendant edges),
2. `quotientVar p (.gate 1) (.input 1) ≠ wireVar p (.gate 0) + quotientVar p (.input 2) (.input 1)`
   (refuting the unguarded multiplication identity when `v` is not right-reachable from `u₂`),
3. `quotientVar p (.gate 1) (.gate 1) ≠ wireVar p (.gate 0) + quotientVar p (.input 2) (.gate 1)`
   (refuting the unguarded multiplication identity when `u = v`). -/
theorem counterexample_obs15_quotientVar :
    ∃ p : Program (arithSignature ℚ) 3 2,
      p.lines 0 = ⟨.mul, ![.input 0, .input 1]⟩ ∧
      p.lines 1 = ⟨.mul, ![.gate 0, .input 2]⟩ ∧
      ¬ (quotientVar p (.gate 0) (.input 1) 0 ≤ quotientVar p (.gate 1) (.input 1) 0) ∧
      quotientVar p (.gate 1) (.input 1) ≠
        wireVar p (.gate 0) + quotientVar p (.input 2) (.input 1) ∧
      quotientVar p (.gate 1) (.gate 1) ≠
        wireVar p (.gate 0) + quotientVar p (.input 2) (.gate 1) := by
  let p : Program (arithSignature ℚ) 3 2 :=
    ((Program.empty : Program (arithSignature ℚ) 3 0).gate
      ⟨.mul, ![.input 0, .input 1]⟩).gate ⟨.mul, ![.gate 0, .input 2]⟩
  have hl0 : p.lines 0 = ⟨.mul, ![.input 0, .input 1]⟩ := by
    dsimp only [p]
    rw [show (0 : Fin 2) = (Fin.last 0).castSucc from rfl,
      Program.lines_gate_castSucc, Program.lines_gate_last]
    refine Line.ext rfl (funext fun a => by fin_cases a <;> rfl)
  have hl1 : p.lines 1 = ⟨.mul, ![.gate 0, .input 2]⟩ := by
    dsimp only [p]
    rw [show (1 : Fin 2) = Fin.last 1 from rfl, Program.lines_gate_last]
    refine Line.ext rfl (funext fun a => by fin_cases a <;> rfl)
  have hnot_in2_in1 : ¬ RightReachable p (.input 2) (.input 1) :=
    not_rightReachable_input_of_ne p 2 (by decide)
  have hnot_g1_in1 : ¬ RightReachable p (.gate 1) (.input 1) := by
    intro ⟨T⟩
    cases T with
    | mul =>
      rename_i _ _ _ t₂ _ hline
      obtain ⟨_, rfl⟩ := line_mul_inj hline hl1
      exact hnot_in2_in1 ⟨t₂⟩
    | addLeft _ _ _ _ hline => rw [hl1] at hline; cases hline
    | addRight _ _ _ _ hline => rw [hl1] at hline; cases hline
  have hq01 : quotientVar p (.gate 0) (.input 1) = Pi.single 0 1 := by
    rw [quotientVar_mul_of_rightReachable p 0 (.input 1) (.input 0) (.input 1) (by decide) hl0
      (RightReachable.refl p (.input 1)), wireVar_input, quotientVar_self, add_zero]
  have hq11 : quotientVar p (.gate 1) (.input 1) = 0 :=
    quotientVar_eq_zero_of_not_rightReachable p hnot_g1_in1
  have hw0 : wireVar p (.gate 0) 0 = 1 := by
    rw [wireVar_mul p 0 (.input 0) (.input 1) hl0, Pi.add_apply]; simp
  refine ⟨p, hl0, hl1, ?_, ?_, ?_⟩
  · rw [hq01, hq11]; simp
  · intro heq
    have h0 := congrFun heq 0
    rw [hq11, Pi.add_apply, hw0] at h0
    simp only [Pi.zero_apply] at h0
    omega
  · intro heq
    have h0 := congrFun heq 0
    rw [quotientVar_self, Pi.add_apply, hw0] at h0
    simp only [Pi.zero_apply] at h0
    omega

/-- **Counterexample 2 (Lemma 19 equation (1) at `m = 1`, `paper.md:205-209`)**: on the 2-gate
right-heavy syntactically multilinear circuit `p` over `ℚ` computing `X 0 + 1` (with `gate 0 = 1`
and `gate 1 = X 0 + gate 0`), `|Var(gate 1)| = 1 ≥ 1 = m`, yet the frontier decomposition sum at
`m = 1` evaluates to `1 ≠ X 0 + 1 = [gate 1]`. -/
theorem counterexample_lemma19_eq1_m_eq_one :
    ∃ p : Program (arithSignature ℚ) 1 2,
      IsRightHeavy p ∧
      ArithProgramIsMultiKic p 1 ∧
      1 ≤ varNorm (wireVar p (.gate 1)) ∧
      wirePoly p (.gate 1) ≠
        (∑ w ∈ mulFrontier p 1,
          gateQuotient p (.gate 1) (.gate w) * wirePoly p (.gate w)) +
        (∑ kb ∈ addFrontier p 1,
          gateQuotient p (.gate 1) (.gate kb.1) *
            wirePoly p (gateChild p kb.1 kb.2)) := by
  let p : Program (arithSignature ℚ) 1 2 :=
    ((Program.empty : Program (arithSignature ℚ) 1 0).gate
      ⟨.const 1, Fin.elim0⟩).gate ⟨.add, ![.input 0, .gate 0]⟩
  have hl0 : p.lines 0 = ⟨.const 1, Fin.elim0⟩ := by
    dsimp only [p]
    rw [show (0 : Fin 2) = (Fin.last 0).castSucc from rfl,
      Program.lines_gate_castSucc, Program.lines_gate_last]
    refine Line.ext rfl (funext fun a => a.elim0)
  have hl1 : p.lines 1 = ⟨.add, ![.input 0, .gate 0]⟩ := by
    dsimp only [p]
    rw [show (1 : Fin 2) = Fin.last 1 from rfl, Program.lines_gate_last]
    refine Line.ext rfl (funext fun a => by fin_cases a <;> rfl)
  have hw0 : wireVar p (.gate 0) = 0 := wireVar_const p 0 1 (by rw [hl0])
  have hw1 : wireVar p (.gate 1) = Pi.single 0 1 := by
    funext i
    rw [wireVar_add p 1 (.input 0) (.gate 0) hl1 i, wireVar_input, hw0]
    simp
  have hrh : IsRightHeavy p := by
    intro g w₁ w₂ hline
    fin_cases g
    · change p.lines 0 = _ at hline; rw [hl0] at hline; cases hline
    · change p.lines 1 = _ at hline; rw [hl1] at hline; cases hline
  have hmk : ArithProgramIsMultiKic p 1 := by
    refine arithProgramIsMultiKic_mk fun g i => ?_
    fin_cases g
    · change wireVar p (.gate 0) i ≤ 1; rw [hw0]; simp
    · change wireVar p (.gate 1) i ≤ 1; rw [hw1]; fin_cases i; simp
  have hmul_empty : mulFrontier p 1 = ∅ := by
    ext g
    simp only [Finset.notMem_empty, iff_false]
    intro hg
    have hop := (mem_mulFrontier.mp hg).1
    fin_cases g
    · change (p.lines 0).op = _ at hop; rw [hl0] at hop; cases hop
    · change (p.lines 1).op = _ at hop; rw [hl1] at hop; cases hop
  have hadd_eq : addFrontier p 1 = {(1, 1)} := by
    ext ⟨g, b⟩
    simp only [mem_addFrontier, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨hop, _, hlt⟩
      fin_cases g
      · change (p.lines 0).op = _ at hop; rw [hl0] at hop; cases hop
      · refine ⟨rfl, ?_⟩
        fin_cases b
        · change varNorm (wireVar p (gateChild p 1 0)) < 1 at hlt
          rw [gateChild_add_zero hl1, wireVar_input] at hlt
          simp at hlt
        · rfl
    · rintro ⟨rfl, rfl⟩
      refine ⟨by rw [hl1], by rw [hw1]; simp, ?_⟩
      rw [gateChild_add_one hl1, hw0]
      simp
  have hp0 : wirePoly p (.gate 0) = 1 := by
    rw [wirePoly_const p 0 1 (by rw [hl0]), map_one]
  have hp1 : wirePoly p (.gate 1) = MvPolynomial.X 0 + 1 := by
    rw [wirePoly_add p 1 (.input 0) (.gate 0) hl1, wirePoly_input, hp0]
  refine ⟨p, hrh, hmk, by rw [hw1]; simp, ?_⟩
  rw [hmul_empty, hadd_eq, Finset.sum_empty, zero_add, Finset.sum_singleton, gateQuotient_self,
    one_mul, gateChild_add_one hl1, hp0, hp1]
  intro heq
  have hev := congrArg (MvPolynomial.eval (fun _ : Fin 1 => (1 : ℚ))) heq
  norm_num at hev

/-- **Counterexample 3 (Lemma 19 equation (2) without `|Var(u : v)| ≥ m`, `paper.md:205-212`)**:
on the 1-gate right-heavy syntactically multilinear circuit `p` over `ℚ` with
`gate 0 = X 1 * X 0`, taking `u = gate 0`, `v = input 0`, and `m = 2`: all hypotheses stated in
Lemma 19 hold (`|Var(v)| = 1 < 2 = m ≤ 2 = |Var(u)|` and `RightReachable p u v`), yet
`|Var(u : v)| = 1 < 2 = m` and the quotient frontier decomposition sum equals
`0 ≠ X 1 = [u : v]`. -/
theorem counterexample_lemma19_eq2_without_quotientVar_hyp :
    ∃ p : Program (arithSignature ℚ) 2 1,
      IsRightHeavy p ∧
      ArithProgramIsMultiKic p 1 ∧
      varNorm (wireVar p (.input 0)) < 2 ∧
      2 ≤ varNorm (wireVar p (.gate 0)) ∧
      RightReachable p (.gate 0) (.input 0) ∧
      gateQuotient p (.gate 0) (.input 0) ≠
        (∑ w ∈ mulQuotientFrontier p 2 (.input 0),
          gateQuotient p (.gate 0) (.gate w) * gateQuotient p (.gate w) (.input 0)) +
        (∑ kb ∈ addQuotientFrontier p 2 (.input 0),
          gateQuotient p (.gate 0) (.gate kb.1) *
            gateQuotient p (gateChild p kb.1 kb.2) (.input 0)) := by
  let p : Program (arithSignature ℚ) 2 1 :=
    (Program.empty : Program (arithSignature ℚ) 2 0).gate ⟨.mul, ![.input 1, .input 0]⟩
  have hl0 : p.lines 0 = ⟨.mul, ![.input 1, .input 0]⟩ := by
    dsimp only [p]
    rw [show (0 : Fin 1) = Fin.last 0 from rfl, Program.lines_gate_last]
    refine Line.ext rfl (funext fun a => by fin_cases a <;> rfl)
  have hw0 : wireVar p (.gate 0) = fun _ => 1 := by
    funext i
    rw [wireVar_mul p 0 (.input 1) (.input 0) hl0, Pi.add_apply]
    fin_cases i <;> simp
  have hrh : IsRightHeavy p := by
    intro g w₁ w₂ hline
    have hg0 : g = 0 := Subsingleton.elim _ _
    subst hg0
    obtain ⟨rfl, rfl⟩ := line_mul_inj hline hl0
    simp
  have hmk : ArithProgramIsMultiKic p 1 := by
    refine arithProgramIsMultiKic_mk fun g i => ?_
    have hg0 : g = 0 := Subsingleton.elim _ _
    subst hg0; rw [hw0]
  have hq0 : quotientVar p (.gate 0) (.input 0) = Pi.single 1 1 := by
    rw [quotientVar_mul_of_rightReachable p 0 (.input 0) (.input 1) (.input 0) (by decide) hl0
      (RightReachable.refl p (.input 0)), wireVar_input, quotientVar_self, add_zero]
  have hmul_empty : mulQuotientFrontier p 2 (.input 0) = ∅ := by
    ext g
    simp only [Finset.notMem_empty, iff_false]
    intro hg
    have hg0 : g = 0 := Subsingleton.elim _ _
    subst hg0
    have hge := (mem_mulQuotientFrontier.mp hg).2.1
    rw [hq0] at hge
    simp at hge
  have hadd_empty : addQuotientFrontier p 2 (.input 0) = ∅ := by
    ext ⟨g, b⟩
    simp only [Finset.notMem_empty, iff_false]
    intro hkb
    have hg0 : g = 0 := Subsingleton.elim _ _
    subst hg0
    have hop := (mem_addQuotientFrontier.mp hkb).1
    rw [hl0] at hop; cases hop
  have hgq : gateQuotient p (.gate 0) (.input 0) = MvPolynomial.X 1 := by
    rw [gateQuotient_mul_of_ne p 0 (.input 0) (.input 1) (.input 0) (by decide) hl0,
      wirePoly_input, gateQuotient_self, mul_one]
  refine ⟨p, hrh, hmk, by simp, by rw [hw0, varNorm_const],
    rightReachable_mul_right p 0 hl0, ?_⟩
  rw [hmul_empty, hadd_empty, Finset.sum_empty, Finset.sum_empty, add_zero, hgq]
  intro heq
  have hev := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (1 : ℚ))) heq
  norm_num at hev

/-- **Counterexample 4 (Theorem 20 bullet 3 without edge scalars, `paper.md:233` & §1)**: over `ℚ`,
even allowing arbitrary field constants `.const a`, no syntactically multilinear `IsProductBalanced`
circuit whose addition gates are unweighted (all weights `1`) can compute `-X 0`. Indeed, every
wire of such a circuit has a nonnegative integer `X 0`-coefficient. -/
theorem counterexample_thm20_unweighted_product_balanced_neg_X (C : SPCircuit ℚ 1)
    (hunw : ∀ (k : Fin C.size) (m : ℕ) (c : Fin m → ℚ),
      (C.program.lines k).op = .add m c → ∀ j, c j = 1)
    (hml : IsSyntacticallyMultilinear C)
    (hbal : IsProductBalanced C) :
    C.polynomial ≠ -(MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) := by
  have hmk : IsSyntacticallyMultiKic C 1 := (isSyntacticallyMultilinear_iff_multiKic_one C).mp hml
  have h0_ne_s : (0 : Fin 1 →₀ ℕ) ≠ Finsupp.single 0 1 := by
    intro h
    have h0 := Finsupp.ext_iff.mp h 0
    simp at h0
  have hnat_coeff : ∀ w : Wire 1 C.size,
      ∃ r : ℕ, (spWirePoly C w).coeff (Finsupp.single 0 1) = (r : ℚ) := by
    intro w
    refine C.program.wire_induction
      (P := fun w => ∃ r : ℕ, (spWirePoly C w).coeff (Finsupp.single 0 1) = (r : ℚ))
      (fun i => ?_) (fun k ih => ?_) w
    · have hi0 : i = 0 := Subsingleton.elim _ _
      subst hi0
      refine ⟨1, ?_⟩
      rw [spWirePoly_input]
      simp [MvPolynomial.coeff_X]
    · have haux : ∀ (l : Line (sigmaPiSignature ℚ) 1 C.size), C.program.lines k = l →
          (∀ a, ∃ r : ℕ, (spWirePoly C (l.wires a)).coeff (Finsupp.single 0 1) = (r : ℚ)) →
          ∃ r : ℕ, (spWirePoly C (.gate k)).coeff (Finsupp.single 0 1) = (r : ℚ) := by
        rintro ⟨op, wires⟩ hline hch
        cases op with
        | const a =>
          refine ⟨0, ?_⟩
          rw [spWirePoly_gate, hline]
          simp [MvPolynomial.coeff_C, h0_ne_s]
        | add m c =>
          have hc1 : ∀ j, c j = 1 := hunw k m c (by rw [hline])
          choose rs hrs using hch
          refine ⟨∑ j : Fin m, rs j, ?_⟩
          rw [spWirePoly_gate, hline, sigmaPiInterpretationWith_add, MvPolynomial.coeff_sum]
          push_cast
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hc1 j, map_one, one_mul, hrs j]
        | mul m =>
          have hbal_k := hbal k m (by rw [hline])
          have hnorm_le1 : varNorm (spCircuitWireVar C (.gate k)) ≤ 1 := by
            rw [varNorm_fin_one]
            exact hmk.gate_le k 0
          have hch_zero : ∀ a : Fin m, spCircuitWireVar C (wires a) 0 = 0 := by
            intro a
            have ha := hbal_k.2 (by rw [hline]; exact a)
            have hcast : (C.program.lines k).wires (by rw [hline]; exact a) = wires a := by
              generalize C.program.lines k = lk at hline ⊢; subst hline; rfl
            rw [hcast, varNorm_fin_one] at ha
            omega
          have hk_var0 : varNorm (spCircuitWireVar C (.gate k)) = 0 := by
            rw [varNorm_fin_one, spCircuitWireVar_gate, hline, spVarInterpretation_mul]
            exact Finset.sum_eq_zero fun a _ => hch_zero a
          have hconst := poly_eq_const_of_varNorm_eq_zero hk_var0
            (fun m' hm' => mem_support_spWirePoly_le_wireVar C (.gate k) hm')
          refine ⟨0, ?_⟩
          rw [hconst]
          simp [MvPolynomial.coeff_C, h0_ne_s]
      exact haux (C.program.lines k) rfl ih
  obtain ⟨r, hr⟩ := hnat_coeff (C.outputs 0)
  intro heq
  rw [spWirePoly_output, heq] at hr
  have hneg : (-(MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ)).coeff (Finsupp.single 0 1) = -1 := by
    simp [MvPolynomial.coeff_X]
  rw [hneg] at hr
  have hr0 : (0 : ℚ) ≤ (r : ℚ) := Nat.cast_nonneg r
  linarith

end

end Papers.lipics_icalp_2019_78

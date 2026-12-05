module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter J. Grabner, "Purity results for some
   arithmetically defined measures", arXiv:1908.09023 (v3), https://arxiv.org/abs/1908.09023.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1908_09023.Purity

/-!
# Minimal-Weight Signed Binary Carry Automata (`LSB_5` and `MSB_8`) and Optimality

This module formalizes the automata, Perron–Frobenius eigensystems, reversal bijection, and
minimal-weight signed binary optimality of Example 5 of Section 7 of Peter J. Grabner,
*Purity results for some arithmetically defined measures*, `arXiv:1908.09023v3`, under standard
Lean axioms:

1. **Automata `LSB_5` and `MSB_8` and primitivity**: explicit `5`-state LSB and `8`-state MSB
   deterministic carry automata over `{-1, 0, 1}`, with kernel-verified primitivity (`M_5^4 > 0`,
   `M_8^5 > 0`).
2. **Common Perron–Frobenius root and eigensystems**: exact characterization of the common Perron
   root `λ ∈ (2.17008, 2.17009)` satisfying `λ^3 - λ^2 - 3λ + 1 = 0`, together with explicit
   strictly positive left and right eigenvectors and inner products `4λ^2 + 2λ + 2` and
   `14λ^2 - 2`.
3. **Reverse-language bijection**: powerset subset simulation
   `msbSubsetState : Fin 8 → Finset (Fin 5)` proving
   `w ∈ recognizedLanguage lsbMinWeightAutomaton ↔`
   `w.reverse ∈ recognizedLanguage msbMinWeightAutomaton`.
4. **Minimal signed binary weight optimality**: characterization of `recognizedLanguage LSB_5` and
   `recognizedLanguage MSB_8` as precisely the words over `{-1, 0, 1}` minimizing Hamming weight
   `w(n) = ∑ |x_k|` for their represented integer `n`.

## Source correspondence

* Peter J. Grabner, *Purity results for some arithmetically defined measures*, `arXiv:1908.09023v3`,
  Section 7, Example 5 (`Sofic.tex`, lines 952–969 and Figure 4, lines 970–976).
-/

public section

open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal Matrix

namespace Papers.arxiv_1908_09023

/-! ### 1. Automata `LSB_5` and `MSB_8`, determinism, and primitivity -/

section CarryAutomata

private def signedBinaryAlphabet : Finset ℤ := {-1, 0, 1}

private def lsbEdgeLabel (e : Fin 5 × Fin 5) : ℤ :=
  match e with
  | (0, 0) => 0
  | (0, 1) => 1
  | (0, 2) => -1
  | (1, 0) => 0
  | (1, 3) => 1
  | (2, 0) => 0
  | (2, 4) => -1
  | (3, 1) => 0
  | (4, 2) => 0
  | _ => 0

private def lsbEdges : Finset (Fin 5 × Fin 5) :=
  {(0, 0), (0, 1), (0, 2), (1, 0), (1, 3), (2, 0), (2, 4), (3, 1), (4, 2)}

private theorem lsbEdgeLabel_mem (e : Fin 5 × Fin 5) :
    lsbEdgeLabel e ∈ signedBinaryAlphabet := by
  rcases e with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> decide

/-- The `5`-state least-significant-bit-first deterministic carry automaton `LSB_5` over
`{-1, 0, 1}` (`Sofic.tex`, Section 7, Example 5). -/
def lsbMinWeightAutomaton : LabeledAutomaton (Fin 5) where
  alphabet := signedBinaryAlphabet
  edges := lsbEdges
  label e := ⟨lsbEdgeLabel e.1, lsbEdgeLabel_mem e.1⟩
  initial := {0}
  terminal := Finset.univ

/-- The alphabet of `lsbMinWeightAutomaton` is `{-1, 0, 1}`. -/
@[simp, grind =]
theorem lsbMinWeightAutomaton_alphabet :
    lsbMinWeightAutomaton.alphabet = ({-1, 0, 1} : Finset ℤ) := by rfl

/-- The edge set of `lsbMinWeightAutomaton`. -/
theorem lsbMinWeightAutomaton_edges :
    lsbMinWeightAutomaton.edges =
      ({(0, 0), (0, 1), (0, 2), (1, 0), (1, 3), (2, 0), (2, 4), (3, 1), (4, 2)} :
        Finset (Fin 5 × Fin 5)) := by rfl

/-- The edge-labelling map of `lsbMinWeightAutomaton`. -/
theorem lsbMinWeightAutomaton_label (e : lsbMinWeightAutomaton.edges) :
    (lsbMinWeightAutomaton.label e : ℤ) =
      match e.1 with
      | (0, 0) => 0
      | (0, 1) => 1
      | (0, 2) => -1
      | (1, 0) => 0
      | (1, 3) => 1
      | (2, 0) => 0
      | (2, 4) => -1
      | (3, 1) => 0
      | (4, 2) => 0
      | _ => 0 := by rfl

/-- The initial state set of `lsbMinWeightAutomaton` is `{0}`. -/
@[simp, grind =]
theorem lsbMinWeightAutomaton_initial :
    lsbMinWeightAutomaton.initial = ({0} : Finset (Fin 5)) := by rfl

/-- The terminal state set of `lsbMinWeightAutomaton` is `Finset.univ`. -/
@[simp, grind =]
theorem lsbMinWeightAutomaton_terminal :
    lsbMinWeightAutomaton.terminal = (Finset.univ : Finset (Fin 5)) := by rfl

private theorem isDeterministic_lsb_edges :
    ∀ e₁ e₂ : lsbMinWeightAutomaton.edges,
      e₁.1.1 = e₂.1.1 →
      (lsbMinWeightAutomaton.label e₁ : ℤ) = (lsbMinWeightAutomaton.label e₂ : ℤ) → e₁ = e₂ := by
  decide

/-- `lsbMinWeightAutomaton` is deterministic. -/
theorem isDeterministicAutomaton_lsbMinWeightAutomaton :
    IsDeterministicAutomaton lsbMinWeightAutomaton := by
  rw [isDeterministicAutomaton_iff]
  refine ⟨by decide, fun v a e₁ e₂ hv₁ hv₂ ha₁ ha₂ ↦ ?_⟩
  exact isDeterministic_lsb_edges e₁ e₂ (hv₁.trans hv₂.symm) (ha₁.trans ha₂.symm)

private def lsbAdjMat : Matrix (Fin 5) (Fin 5) ℕ :=
  Matrix.of fun i j ↦ if (i, j) ∈ lsbEdges then 1 else 0

private theorem transitionMatrix_lsbMinWeightAutomaton :
    transitionMatrix lsbMinWeightAutomaton = lsbAdjMat := by
  ext i j
  rw [transitionMatrix_apply]
  rfl

private theorem lsbAdjMat_pow_four_pos : ∀ i j : Fin 5, 0 < (lsbAdjMat ^ 4) i j :=
  fun i j ↦ by fin_cases i <;> fin_cases j <;> decide

/-- The transition matrix of `lsbMinWeightAutomaton` is primitive (`M_5^4 > 0`). -/
theorem isPrimitive_lsbMinWeightAutomaton :
    (transitionMatrixReal lsbMinWeightAutomaton).IsPrimitive := by
  refine ⟨transitionMatrixReal_nonneg lsbMinWeightAutomaton, 4, by decide, fun i j ↦ ?_⟩
  rw [transitionMatrixReal_pow_apply, transitionMatrix_lsbMinWeightAutomaton, Nat.cast_pos]
  exact lsbAdjMat_pow_four_pos i j

private def msbEdgeLabel (e : Fin 8 × Fin 8) : ℤ :=
  match e with
  | (0, 0) => 0
  | (0, 1) => 1
  | (0, 2) => -1
  | (1, 3) => 0
  | (1, 4) => 1
  | (2, 6) => 0
  | (2, 5) => -1
  | (3, 0) => 0
  | (3, 1) => 1
  | (3, 5) => -1
  | (4, 7) => 0
  | (5, 7) => 0
  | (6, 0) => 0
  | (6, 4) => 1
  | (6, 2) => -1
  | (7, 0) => 0
  | (7, 4) => 1
  | (7, 5) => -1
  | _ => 0

private def msbEdges : Finset (Fin 8 × Fin 8) :=
  {(0, 0), (0, 1), (0, 2), (1, 3), (1, 4), (2, 6), (2, 5), (3, 0), (3, 1),
   (3, 5), (4, 7), (5, 7), (6, 0), (6, 4), (6, 2), (7, 0), (7, 4), (7, 5)}

private theorem msbEdgeLabel_mem (e : Fin 8 × Fin 8) :
    msbEdgeLabel e ∈ signedBinaryAlphabet := by
  rcases e with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> decide

/-- The `8`-state most-significant-bit-first deterministic carry automaton `MSB_8` over
`{-1, 0, 1}` (`Sofic.tex`, Section 7, Example 5). -/
def msbMinWeightAutomaton : LabeledAutomaton (Fin 8) where
  alphabet := signedBinaryAlphabet
  edges := msbEdges
  label e := ⟨msbEdgeLabel e.1, msbEdgeLabel_mem e.1⟩
  initial := {0}
  terminal := Finset.univ

/-- The alphabet of `msbMinWeightAutomaton` is `{-1, 0, 1}`. -/
@[simp, grind =]
theorem msbMinWeightAutomaton_alphabet :
    msbMinWeightAutomaton.alphabet = ({-1, 0, 1} : Finset ℤ) := by rfl

/-- The edge set of `msbMinWeightAutomaton`. -/
theorem msbMinWeightAutomaton_edges :
    msbMinWeightAutomaton.edges =
      ({(0, 0), (0, 1), (0, 2), (1, 3), (1, 4), (2, 6), (2, 5), (3, 0), (3, 1),
        (3, 5), (4, 7), (5, 7), (6, 0), (6, 4), (6, 2), (7, 0), (7, 4), (7, 5)} :
        Finset (Fin 8 × Fin 8)) := by rfl

/-- The edge-labelling map of `msbMinWeightAutomaton`. -/
theorem msbMinWeightAutomaton_label (e : msbMinWeightAutomaton.edges) :
    (msbMinWeightAutomaton.label e : ℤ) =
      match e.1 with
      | (0, 0) => 0
      | (0, 1) => 1
      | (0, 2) => -1
      | (1, 3) => 0
      | (1, 4) => 1
      | (2, 6) => 0
      | (2, 5) => -1
      | (3, 0) => 0
      | (3, 1) => 1
      | (3, 5) => -1
      | (4, 7) => 0
      | (5, 7) => 0
      | (6, 0) => 0
      | (6, 4) => 1
      | (6, 2) => -1
      | (7, 0) => 0
      | (7, 4) => 1
      | (7, 5) => -1
      | _ => 0 := by rfl

/-- The initial state set of `msbMinWeightAutomaton` is `{0}`. -/
@[simp, grind =]
theorem msbMinWeightAutomaton_initial :
    msbMinWeightAutomaton.initial = ({0} : Finset (Fin 8)) := by rfl

/-- The terminal state set of `msbMinWeightAutomaton` is `Finset.univ`. -/
@[simp, grind =]
theorem msbMinWeightAutomaton_terminal :
    msbMinWeightAutomaton.terminal = (Finset.univ : Finset (Fin 8)) := by rfl

private theorem isDeterministic_msb_edges :
    ∀ e₁ e₂ : msbMinWeightAutomaton.edges,
      e₁.1.1 = e₂.1.1 →
      (msbMinWeightAutomaton.label e₁ : ℤ) = (msbMinWeightAutomaton.label e₂ : ℤ) → e₁ = e₂ := by
  decide

/-- `msbMinWeightAutomaton` is deterministic. -/
theorem isDeterministicAutomaton_msbMinWeightAutomaton :
    IsDeterministicAutomaton msbMinWeightAutomaton := by
  rw [isDeterministicAutomaton_iff]
  refine ⟨by decide, fun v a e₁ e₂ hv₁ hv₂ ha₁ ha₂ ↦ ?_⟩
  exact isDeterministic_msb_edges e₁ e₂ (hv₁.trans hv₂.symm) (ha₁.trans ha₂.symm)

private def msbAdjMat : Matrix (Fin 8) (Fin 8) ℕ :=
  Matrix.of fun i j ↦ if (i, j) ∈ msbEdges then 1 else 0

private theorem transitionMatrix_msbMinWeightAutomaton :
    transitionMatrix msbMinWeightAutomaton = msbAdjMat := by
  ext i j
  rw [transitionMatrix_apply]
  rfl

private theorem msbAdjMat_pow_five_pos : ∀ i j : Fin 8, 0 < (msbAdjMat ^ 5) i j :=
  fun i j ↦ by fin_cases i <;> fin_cases j <;> decide

/-- The transition matrix of `msbMinWeightAutomaton` is primitive (`M_8^5 > 0`). -/
theorem isPrimitive_msbMinWeightAutomaton :
    (transitionMatrixReal msbMinWeightAutomaton).IsPrimitive := by
  refine ⟨transitionMatrixReal_nonneg msbMinWeightAutomaton, 5, by decide, fun i j ↦ ?_⟩
  rw [transitionMatrixReal_pow_apply, transitionMatrix_msbMinWeightAutomaton, Nat.cast_pos]
  exact msbAdjMat_pow_five_pos i j

end CarryAutomata

/-! ### 2. Common Perron–Frobenius root and explicit eigensystems -/

section PerronEigensystem

private def lsbRightVecOf (r : ℝ) : Fin 5 → ℝ := ![r ^ 2 - 1, r, r, 1, 1]

private theorem lsbRightVecOf_pos {r : ℝ} (hr : 1 < r) (i : Fin 5) :
    0 < lsbRightVecOf r i := by
  have hsq : 1 < r ^ 2 := by nlinarith
  fin_cases i <;> dsimp [lsbRightVecOf] <;> linarith

private theorem transitionMatrixReal_lsb_mulVec {r : ℝ}
    (hr : r ^ 3 - r ^ 2 - 3 * r + 1 = 0) :
    transitionMatrixReal lsbMinWeightAutomaton *ᵥ lsbRightVecOf r = r • lsbRightVecOf r := by
  ext i
  rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  simp only [transitionMatrixReal_apply, transitionMatrix_lsbMinWeightAutomaton]
  fin_cases i <;> simp [lsbRightVecOf, lsbAdjMat, lsbEdges, Fin.sum_univ_five] <;> linarith

private theorem exists_cubic_root_in_Icc :
    ∃ r ∈ Set.Icc ((217008 : ℝ) / 100000) (217009 / 100000),
      r ^ 3 - r ^ 2 - 3 * r + 1 = 0 := by
  let P : ℝ → ℝ := fun x ↦ x ^ 3 - x ^ 2 - 3 * x + 1
  have hcont : ContinuousOn P (Set.Icc ((217008 : ℝ) / 100000) (217009 / 100000)) := by
    fun_prop
  have hlo : P ((217008 : ℝ) / 100000) ≤ 0 := by dsimp [P]; norm_num
  have hhi : 0 ≤ P ((217009 : ℝ) / 100000) := by dsimp [P]; norm_num
  have hmem : (0 : ℝ) ∈ Set.Icc (P (217008 / 100000)) (P (217009 / 100000)) := ⟨hlo, hhi⟩
  exact intermediate_value_Icc (by norm_num) hcont hmem

/-- Sharp rational enclosure `2.17008 < λ < 2.17009` for `perronEigenvalue lsbMinWeightAutomaton`,
together with its defining cubic equation `λ^3 - λ^2 - 3λ + 1 = 0`. -/
theorem perronEigenvalue_lsbMinWeightAutomaton_cubic_and_bounds :
    let lam := perronEigenvalue lsbMinWeightAutomaton
    lam ^ 3 - lam ^ 2 - 3 * lam + 1 = 0 ∧
      (217008 : ℝ) / 100000 < lam ∧ lam < 217009 / 100000 := by
  obtain ⟨r, ⟨hr_lo, hr_hi⟩, hr_cubic⟩ := exists_cubic_root_in_Icc
  have hr1 : 1 < r := by linarith
  have hirr := isPrimitive_lsbMinWeightAutomaton.isIrreducible
  have hlam : r = perronEigenvalue lsbMinWeightAutomaton :=
    (eq_perronEigenvalue_of_mulVec_pos lsbMinWeightAutomaton hirr (lsbRightVecOf_pos hr1)
      (transitionMatrixReal_lsb_mulVec hr_cubic)).1
  subst hlam
  have hne_lo : perronEigenvalue lsbMinWeightAutomaton ≠ (217008 : ℝ) / 100000 := by
    intro h; rw [h] at hr_cubic; norm_num at hr_cubic
  have hne_hi : perronEigenvalue lsbMinWeightAutomaton ≠ (217009 : ℝ) / 100000 := by
    intro h; rw [h] at hr_cubic; norm_num at hr_cubic
  exact ⟨hr_cubic, lt_of_le_of_ne hr_lo hne_lo.symm, lt_of_le_of_ne hr_hi hne_hi⟩

/-- The Perron–Frobenius eigenvalue `λ` of `lsbMinWeightAutomaton` satisfies
`λ^3 - λ^2 - 3λ + 1 = 0`. -/
theorem perronEigenvalue_lsbMinWeightAutomaton_cubic :
    let lam := perronEigenvalue lsbMinWeightAutomaton
    lam ^ 3 - lam ^ 2 - 3 * lam + 1 = 0 :=
  perronEigenvalue_lsbMinWeightAutomaton_cubic_and_bounds.1

/-- Rational enclosure `217008 / 100000 < perronEigenvalue lsbMinWeightAutomaton < 217009 / 100000`.
-/
theorem perronEigenvalue_lsbMinWeightAutomaton_bounds :
    (217008 : ℝ) / 100000 < perronEigenvalue lsbMinWeightAutomaton ∧
      perronEigenvalue lsbMinWeightAutomaton < 217009 / 100000 :=
  perronEigenvalue_lsbMinWeightAutomaton_cubic_and_bounds.2

/-- `2 < perronEigenvalue lsbMinWeightAutomaton`. -/
theorem two_lt_perronEigenvalue_lsbMinWeightAutomaton :
    2 < perronEigenvalue lsbMinWeightAutomaton := by
  linarith [perronEigenvalue_lsbMinWeightAutomaton_bounds.1]

/-- `perronEigenvalue lsbMinWeightAutomaton < 5 / 2`. -/
theorem perronEigenvalue_lsbMinWeightAutomaton_lt_five_halves :
    perronEigenvalue lsbMinWeightAutomaton < 5 / 2 := by
  linarith [perronEigenvalue_lsbMinWeightAutomaton_bounds.2]

/-- Explicit right Perron eigenvector `![λ^2 - 1, λ, λ, 1, 1]` of `lsbMinWeightAutomaton`. -/
noncomputable def lsbRightPerronVec : Fin 5 → ℝ :=
  lsbRightVecOf (perronEigenvalue lsbMinWeightAutomaton)

/-- Definitional unfolding of `lsbRightPerronVec`. -/
theorem lsbRightPerronVec_def :
    let lam := perronEigenvalue lsbMinWeightAutomaton
    lsbRightPerronVec = ![lam ^ 2 - 1, lam, lam, 1, 1] := by rfl

/-- Explicit left Perron eigenvector `![λ^2 - 1, λ, λ, 1, 1]` of `lsbMinWeightAutomaton`. -/
noncomputable def lsbLeftPerronVec : Fin 5 → ℝ :=
  lsbRightVecOf (perronEigenvalue lsbMinWeightAutomaton)

/-- Definitional unfolding of `lsbLeftPerronVec`. -/
theorem lsbLeftPerronVec_def :
    let lam := perronEigenvalue lsbMinWeightAutomaton
    lsbLeftPerronVec = ![lam ^ 2 - 1, lam, lam, 1, 1] := by rfl

/-- Every coordinate of `lsbRightPerronVec` is strictly positive. -/
theorem lsbRightPerronVec_pos (i : Fin 5) : 0 < lsbRightPerronVec i :=
  lsbRightVecOf_pos (one_lt_two.trans two_lt_perronEigenvalue_lsbMinWeightAutomaton) i

/-- Every coordinate of `lsbLeftPerronVec` is strictly positive. -/
theorem lsbLeftPerronVec_pos (i : Fin 5) : 0 < lsbLeftPerronVec i :=
  lsbRightPerronVec_pos i

/-- `transitionMatrixReal lsbMinWeightAutomaton *ᵥ lsbRightPerronVec = λ • lsbRightPerronVec`. -/
theorem transitionMatrixReal_lsb_mulVec_lsbRightPerronVec :
    transitionMatrixReal lsbMinWeightAutomaton *ᵥ lsbRightPerronVec =
      perronEigenvalue lsbMinWeightAutomaton • lsbRightPerronVec :=
  transitionMatrixReal_lsb_mulVec perronEigenvalue_lsbMinWeightAutomaton_cubic

private theorem lsbAdjMat_transpose : lsbAdjMatᵀ = lsbAdjMat := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private theorem transitionMatrixReal_lsb :
    transitionMatrixReal lsbMinWeightAutomaton = lsbAdjMat.map Nat.cast := by
  rw [transitionMatrixReal_eq_map_cast, transitionMatrix_lsbMinWeightAutomaton]

/-- `lsbLeftPerronVec ᵥ* transitionMatrixReal lsbMinWeightAutomaton = λ • lsbLeftPerronVec`. -/
theorem lsbLeftPerronVec_vecMul_transitionMatrixReal_lsb :
    lsbLeftPerronVec ᵥ* transitionMatrixReal lsbMinWeightAutomaton =
      perronEigenvalue lsbMinWeightAutomaton • lsbLeftPerronVec := by
  have hT : (transitionMatrixReal lsbMinWeightAutomaton)ᵀ =
      transitionMatrixReal lsbMinWeightAutomaton := by
    rw [transitionMatrixReal_lsb, ← Matrix.transpose_map, lsbAdjMat_transpose]
  rw [← Matrix.mulVec_transpose, hT]
  exact transitionMatrixReal_lsb_mulVec_lsbRightPerronVec

/-- Explicit inner product `lsbLeftPerronVec ⬝ᵥ lsbRightPerronVec = 4λ^2 + 2λ + 2`. -/
theorem lsbLeftPerronVec_dotProduct_lsbRightPerronVec :
    let lam := perronEigenvalue lsbMinWeightAutomaton
    lsbLeftPerronVec ⬝ᵥ lsbRightPerronVec = 4 * lam ^ 2 + 2 * lam + 2 := by
  have hcub := perronEigenvalue_lsbMinWeightAutomaton_cubic
  simp only [lsbLeftPerronVec, lsbRightPerronVec, lsbRightVecOf, dotProduct, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero]
  linear_combination (perronEigenvalue lsbMinWeightAutomaton + 1) * hcub

/-- Explicit right Perron eigenvector of `msbMinWeightAutomaton`. -/
noncomputable def msbRightPerronVec : Fin 8 → ℝ :=
  let lam := perronEigenvalue lsbMinWeightAutomaton
  ![2 * (lam ^ 2 - 2), lam + 1, lam + 1, lam ^ 2 + lam - 2, 2, 2, lam ^ 2 + lam - 2, 2 * lam]

/-- Definitional unfolding of `msbRightPerronVec`. -/
theorem msbRightPerronVec_def :
    let lam := perronEigenvalue lsbMinWeightAutomaton
    msbRightPerronVec =
      ![2 * (lam ^ 2 - 2), lam + 1, lam + 1, lam ^ 2 + lam - 2, 2, 2,
        lam ^ 2 + lam - 2, 2 * lam] := by rfl

/-- Explicit left Perron eigenvector of `msbMinWeightAutomaton`. -/
noncomputable def msbLeftPerronVec : Fin 8 → ℝ :=
  let lam := perronEigenvalue lsbMinWeightAutomaton
  ![lam ^ 2 - 1, lam, lam, 1, lam ^ 2 - lam, lam ^ 2 - lam, 1, 2 * (lam - 1)]

/-- Definitional unfolding of `msbLeftPerronVec`. -/
theorem msbLeftPerronVec_def :
    let lam := perronEigenvalue lsbMinWeightAutomaton
    msbLeftPerronVec =
      ![lam ^ 2 - 1, lam, lam, 1, lam ^ 2 - lam, lam ^ 2 - lam, 1, 2 * (lam - 1)] := by rfl

/-- Every coordinate of `msbRightPerronVec` is strictly positive. -/
theorem msbRightPerronVec_pos (i : Fin 8) : 0 < msbRightPerronVec i := by
  have h2 := two_lt_perronEigenvalue_lsbMinWeightAutomaton
  have hsq : 4 < perronEigenvalue lsbMinWeightAutomaton ^ 2 := by nlinarith
  fin_cases i <;> dsimp [msbRightPerronVec] <;> linarith

/-- Every coordinate of `msbLeftPerronVec` is strictly positive. -/
theorem msbLeftPerronVec_pos (i : Fin 8) : 0 < msbLeftPerronVec i := by
  have h2 := two_lt_perronEigenvalue_lsbMinWeightAutomaton
  have hsq : perronEigenvalue lsbMinWeightAutomaton <
      perronEigenvalue lsbMinWeightAutomaton ^ 2 := by nlinarith
  fin_cases i <;> dsimp [msbLeftPerronVec] <;> linarith

/-- `transitionMatrixReal msbMinWeightAutomaton *ᵥ msbRightPerronVec = λ • msbRightPerronVec`. -/
theorem transitionMatrixReal_msb_mulVec_msbRightPerronVec :
    transitionMatrixReal msbMinWeightAutomaton *ᵥ msbRightPerronVec =
      perronEigenvalue lsbMinWeightAutomaton • msbRightPerronVec := by
  have hcub := perronEigenvalue_lsbMinWeightAutomaton_cubic
  ext i
  rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  simp only [transitionMatrixReal_apply, transitionMatrix_msbMinWeightAutomaton]
  fin_cases i <;>
    simp [msbRightPerronVec, msbAdjMat, msbEdges, Fin.sum_univ_eight] <;>
    linarith

/-- `msbLeftPerronVec ᵥ* transitionMatrixReal msbMinWeightAutomaton = λ • msbLeftPerronVec`. -/
theorem msbLeftPerronVec_vecMul_transitionMatrixReal_msb :
    msbLeftPerronVec ᵥ* transitionMatrixReal msbMinWeightAutomaton =
      perronEigenvalue lsbMinWeightAutomaton • msbLeftPerronVec := by
  have hcub := perronEigenvalue_lsbMinWeightAutomaton_cubic
  ext j
  rw [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul]
  simp only [transitionMatrixReal_apply, transitionMatrix_msbMinWeightAutomaton]
  fin_cases j <;>
    simp [msbLeftPerronVec, msbAdjMat, msbEdges, Fin.sum_univ_eight] <;>
    linarith

/-- `msbMinWeightAutomaton` and `lsbMinWeightAutomaton` share the exact same Perron–Frobenius
eigenvalue. -/
theorem perronEigenvalue_msbMinWeightAutomaton_eq :
    perronEigenvalue msbMinWeightAutomaton = perronEigenvalue lsbMinWeightAutomaton :=
  (eq_perronEigenvalue_of_mulVec_pos msbMinWeightAutomaton
    isPrimitive_msbMinWeightAutomaton.isIrreducible msbRightPerronVec_pos
    transitionMatrixReal_msb_mulVec_msbRightPerronVec).1.symm

/-- Explicit inner product `msbLeftPerronVec ⬝ᵥ msbRightPerronVec = 14λ^2 - 2`. -/
theorem msbLeftPerronVec_dotProduct_msbRightPerronVec :
    let lam := perronEigenvalue lsbMinWeightAutomaton
    msbLeftPerronVec ⬝ᵥ msbRightPerronVec = 14 * lam ^ 2 - 2 := by
  have hcub := perronEigenvalue_lsbMinWeightAutomaton_cubic
  simp only [msbLeftPerronVec, msbRightPerronVec, dotProduct, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero]
  linear_combination 2 * (perronEigenvalue lsbMinWeightAutomaton + 1) * hcub

end PerronEigensystem

/-! ### 3. Reverse-language bijection between `LSB_5` and `MSB_8` -/

section ReverseLanguage

private def HasWalkFrom {V : Type*} (A : LabeledAutomaton V) (T : Finset V) :
    V → List ℤ → Prop
  | u, [] => u ∈ T
  | u, a :: ws => ∃ (v : V) (h : (u, v) ∈ A.edges),
      (A.label ⟨(u, v), h⟩ : ℤ) = a ∧ HasWalkFrom A T v ws

private theorem HasWalkFrom.nonempty {V : Type*} {A : LabeledAutomaton V} {T : Finset V}
    {u : V} {w : List ℤ} (h : HasWalkFrom A T u w) : T.Nonempty := by
  induction w generalizing u with
  | nil => exact ⟨u, h⟩
  | cons _ _ ih =>
    obtain ⟨v, _, _, hv⟩ := h
    exact ih hv

private theorem hasWalkFrom_iff_exists_walk {V : Type*} (A : LabeledAutomaton V)
    (T : Finset V) (u : V) (w : List ℤ) (hw : w ≠ []) :
    HasWalkFrom A T u w ↔
      ∃ (p : List A.edges) (hp : p ≠ []),
        IsEdgeChain A p ∧ (p.head hp).1.1 = u ∧ (p.getLast hp).1.2 ∈ T ∧ walkWord A p = w := by
  induction w generalizing u with
  | nil => exact absurd rfl hw
  | cons a ws ih =>
    cases ws with
    | nil =>
      constructor
      · rintro ⟨v, hv, ha, hvT⟩
        let e : A.edges := ⟨(u, v), hv⟩
        exact ⟨[e], List.cons_ne_nil e [], isEdgeChain_singleton A e, rfl, hvT, by simp [e, ha]⟩
      · rintro ⟨p, hp, _, hhead, hlast, hword⟩
        cases p with
        | nil => exact absurd rfl hp
        | cons e rest =>
          cases rest with
          | nil =>
            simp only [List.head_cons, List.getLast_singleton, walkWord_singleton,
              List.cons.injEq, and_true] at hhead hlast hword
            have he : (u, e.1.2) ∈ A.edges := hhead ▸ e.2
            refine ⟨e.1.2, he, ?_, hlast⟩
            have he_eq : (⟨(u, e.1.2), he⟩ : A.edges) = e := Subtype.ext (Prod.ext hhead.symm rfl)
            rw [he_eq, hword]
          | cons _ _ => simp at hword
    | cons b bs =>
      have ih_b := fun v ↦ ih v (List.cons_ne_nil b bs)
      constructor
      · rintro ⟨v, hv, ha, hrest⟩
        obtain ⟨p, hp, hch, hhead, hlast, hword⟩ := (ih_b v).mp hrest
        let e : A.edges := ⟨(u, v), hv⟩
        have hp_ne : e :: p ≠ [] := List.cons_ne_nil e p
        have hch' : IsEdgeChain A (e :: p) := by
          cases p with
          | nil => exact absurd rfl hp
          | cons f fs => exact (isEdgeChain_cons_cons A e f fs).mpr ⟨hhead.symm, hch⟩
        refine ⟨e :: p, hp_ne, hch', rfl, ?_, by simp [e, ha, hword]⟩
        rw [List.getLast_cons hp]
        exact hlast
      · rintro ⟨p, hp, hch, hhead, hlast, hword⟩
        cases p with
        | nil => exact absurd rfl hp
        | cons e rest =>
          cases rest with
          | nil => simp at hword
          | cons f fs =>
            rw [List.head_cons] at hhead
            rw [walkWord_cons] at hword
            have hword_hd : (A.label e : ℤ) = a := (List.cons.inj hword).1
            have hword_tl : walkWord A (f :: fs) = b :: bs := (List.cons.inj hword).2
            rw [isEdgeChain_cons_cons] at hch
            have he : (u, f.1.1) ∈ A.edges := by
              have huv : (u, f.1.1) = e.1 := Prod.ext hhead.symm hch.1.symm
              exact huv ▸ e.2
            refine ⟨f.1.1, he, ?_, (ih_b f.1.1).mpr ?_⟩
            · have he_eq : (⟨(u, f.1.1), he⟩ : A.edges) = e :=
                Subtype.ext (Prod.ext hhead.symm hch.1.symm)
              rw [he_eq, hword_hd]
            · refine ⟨f :: fs, List.cons_ne_nil f fs, hch.2, rfl, ?_, hword_tl⟩
              rw [← List.getLast_cons (List.cons_ne_nil f fs)]
              exact hlast

private theorem mem_recognizedLanguage_iff_hasWalkFrom {V : Type*} [Fintype V]
    (A : LabeledAutomaton V) (q₀ : V) (hI : A.initial = {q₀}) (hT : A.terminal = Finset.univ)
    (w : List ℤ) :
    w ∈ recognizedLanguage A ↔ HasWalkFrom A Finset.univ q₀ w := by
  rcases eq_or_ne w [] with rfl | hw
  · simp [HasWalkFrom]
  · rw [mem_recognizedLanguage_iff, mem_recognizedWordsOfLen_iff A (List.length_pos_iff.mpr hw),
      hasWalkFrom_iff_exists_walk A Finset.univ q₀ w hw]
    constructor
    · rintro ⟨p, _, hacc, hword⟩
      obtain ⟨hp, hch, hi, ht⟩ := (isAcceptingWalk_iff A).mp hacc
      rw [hI, Finset.mem_singleton] at hi
      rw [hT] at ht
      exact ⟨p, hp, hch, hi, ht, hword⟩
    · rintro ⟨p, hp, hch, hi, ht, hword⟩
      refine ⟨p, ?_, (isAcceptingWalk_iff A).mpr ⟨hp, hch, ?_, ?_⟩, hword⟩
      · simpa [hword] using (length_walkWord A p).symm
      · rw [hI, Finset.mem_singleton]; exact hi
      · rw [hT]; exact ht

private theorem hasWalkFrom_append_singleton_iff {V : Type*} (A : LabeledAutomaton V)
    (pre : Finset V → ℤ → Finset V)
    (hpre : ∀ (S : Finset V) (a : ℤ) (u : V),
      u ∈ pre S a ↔ ∃ v ∈ S, ∃ h : (u, v) ∈ A.edges, (A.label ⟨(u, v), h⟩ : ℤ) = a)
    (S : Finset V) (a : ℤ) (u : V) (ws : List ℤ) :
    HasWalkFrom A S u (ws ++ [a]) ↔ HasWalkFrom A (pre S a) u ws := by
  induction ws generalizing u with
  | nil =>
    simp only [List.nil_append, HasWalkFrom, hpre]
    exact ⟨fun ⟨v, hv, ha, hvS⟩ ↦ ⟨v, hvS, hv, ha⟩, fun ⟨v, hvS, hv, ha⟩ ↦ ⟨v, hv, ha, hvS⟩⟩
  | cons b bs ih =>
    simp only [List.cons_append, HasWalkFrom]
    exact exists_congr fun v ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦ ih v

/-- Subset-construction state map sending each state of `msbMinWeightAutomaton` to the set of
states of `lsbMinWeightAutomaton` reachable backward along the corresponding prefix. -/
def msbSubsetState : Fin 8 → Finset (Fin 5) :=
  ![Finset.univ, {0, 1}, {0, 2}, {0, 1, 2, 3}, {0}, {0}, {0, 1, 2, 4}, {0, 1, 2}]

/-- Definitional unfolding of `msbSubsetState`. -/
theorem msbSubsetState_def :
    msbSubsetState =
      ![Finset.univ, {0, 1}, {0, 2}, {0, 1, 2, 3}, {0}, {0}, {0, 1, 2, 4}, {0, 1, 2}] := by
  rfl

private def lsbHasEdge (u v : Fin 5) : Bool :=
  match u.1, v.1 with
  | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 3 | 2, 0 | 2, 4 | 3, 1 | 4, 2 => true
  | _, _ => false

private def msbHasEdge (q q' : Fin 8) : Bool :=
  match q.1, q'.1 with
  | 0, 0 | 0, 1 | 0, 2 | 1, 3 | 1, 4 | 2, 6 | 2, 5 | 3, 0 | 3, 1
  | 3, 5 | 4, 7 | 5, 7 | 6, 0 | 6, 4 | 6, 2 | 7, 0 | 7, 4 | 7, 5 => true
  | _, _ => false

private def msbSubsetMem (q : Fin 8) (u : Fin 5) : Bool :=
  match q.1, u.1 with
  | 0, _ => true
  | 1, 0 | 1, 1 => true
  | 2, 0 | 2, 2 => true
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 => true
  | 4, 0 => true
  | 5, 0 => true
  | 6, 0 | 6, 1 | 6, 2 | 6, 4 => true
  | 7, 0 | 7, 1 | 7, 2 => true
  | _, _ => false

private theorem lsbHasEdge_iff (u v : Fin 5) : lsbHasEdge u v = true ↔ (u, v) ∈ lsbEdges := by
  fin_cases u <;> fin_cases v <;> decide

private theorem msbHasEdge_iff (q q' : Fin 8) : msbHasEdge q q' = true ↔ (q, q') ∈ msbEdges := by
  fin_cases q <;> fin_cases q' <;> decide

private theorem msbSubsetMem_iff (q : Fin 8) (u : Fin 5) :
    msbSubsetMem q u = true ↔ u ∈ msbSubsetState q := by
  fin_cases q <;> fin_cases u <;> decide

private def lsbPreimage (S : Finset (Fin 5)) (a : ℤ) : Finset (Fin 5) :=
  Finset.univ.filter fun u ↦ ∃ v ∈ S, (u, v) ∈ lsbEdges ∧ lsbEdgeLabel (u, v) = a

private theorem mem_lsbPreimage_iff (S : Finset (Fin 5)) (a : ℤ) (u : Fin 5) :
    u ∈ lsbPreimage S a ↔
      ∃ v ∈ S, ∃ h : (u, v) ∈ lsbMinWeightAutomaton.edges,
        (lsbMinWeightAutomaton.label ⟨(u, v), h⟩ : ℤ) = a := by
  simp [lsbPreimage, lsbMinWeightAutomaton]

private theorem zero_mem_msbSubsetState (q : Fin 8) : 0 ∈ msbSubsetState q := by
  fin_cases q <;> decide

private theorem msbSubsetState_step_bool :
    ∀ p : Fin 8 × Fin 8, msbHasEdge p.1 p.2 = true →
      ∀ u : Fin 5, msbSubsetMem p.2 u = true ↔
        ∃ v : Fin 5, msbSubsetMem p.1 v = true ∧ lsbHasEdge u v = true ∧
          lsbEdgeLabel (u, v) = msbEdgeLabel p := by
  decide

private theorem msbSubsetState_step (q q' : Fin 8) (hq' : (q, q') ∈ msbEdges) :
    msbSubsetState q' = lsbPreimage (msbSubsetState q) (msbEdgeLabel (q, q')) := by
  ext u
  rw [← msbSubsetMem_iff, msbSubsetState_step_bool (q, q') ((msbHasEdge_iff q q').mpr hq') u,
    lsbPreimage, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, msbSubsetMem_iff, lsbHasEdge_iff]

private def msbNextState (q : Fin 8) (a : ℤ) : Fin 8 :=
  match q.1, a with
  | 0, 0 => 0 | 0, 1 => 1 | 0, -1 => 2
  | 1, 0 => 3 | 1, 1 => 4
  | 2, 0 => 6 | 2, -1 => 5
  | 3, 0 => 0 | 3, 1 => 1 | 3, -1 => 5
  | 4, 0 => 7
  | 5, 0 => 7
  | 6, 0 => 0 | 6, 1 => 4 | 6, -1 => 2
  | 7, 0 => 0 | 7, 1 => 4 | 7, -1 => 5
  | _, _ => 0

private theorem msbSubsetState_pullback_bool :
    ∀ (q : Fin 8) (u v : Fin 5),
      msbSubsetMem q v = true → lsbHasEdge u v = true →
        let q' := msbNextState q (lsbEdgeLabel (u, v))
        msbHasEdge q q' = true ∧ msbEdgeLabel (q, q') = lsbEdgeLabel (u, v) := by
  decide

private theorem msbSubsetState_pullback (q : Fin 8) (u v : Fin 5)
    (hv : v ∈ msbSubsetState q) (huv : (u, v) ∈ lsbEdges) :
    ∃ q' : Fin 8, (q, q') ∈ msbEdges ∧ msbEdgeLabel (q, q') = lsbEdgeLabel (u, v) := by
  obtain ⟨h1, h2⟩ := msbSubsetState_pullback_bool q u v ((msbSubsetMem_iff q v).mpr hv)
    ((lsbHasEdge_iff u v).mpr huv)
  exact ⟨msbNextState q (lsbEdgeLabel (u, v)), (msbHasEdge_iff q _).mp h1, h2⟩

private theorem hasWalkFrom_msb_iff_hasWalkFrom_lsb (q : Fin 8) (r : List ℤ) :
    HasWalkFrom msbMinWeightAutomaton Finset.univ q r ↔
      HasWalkFrom lsbMinWeightAutomaton (msbSubsetState q) 0 r.reverse := by
  induction r generalizing q with
  | nil =>
    simp [HasWalkFrom, zero_mem_msbSubsetState q]
  | cons a rs ih =>
    rw [List.reverse_cons, hasWalkFrom_append_singleton_iff lsbMinWeightAutomaton lsbPreimage
      mem_lsbPreimage_iff]
    constructor
    · rintro ⟨q', hq', ha, hrest⟩
      change msbEdgeLabel (q, q') = a at ha
      have hsub := msbSubsetState_step q q' hq'
      rw [ha] at hsub
      rw [← hsub]
      exact (ih q').mp hrest
    · intro hwalk
      obtain ⟨u, hu⟩ := hwalk.nonempty
      obtain ⟨v, hv, huv, ha⟩ := (mem_lsbPreimage_iff (msbSubsetState q) a u).mp hu
      change (u, v) ∈ lsbEdges at huv
      change lsbEdgeLabel (u, v) = a at ha
      obtain ⟨q', hq', hlbl⟩ := msbSubsetState_pullback q u v hv huv
      have hsub := msbSubsetState_step q q' hq'
      rw [hlbl, ha] at hsub
      rw [← hsub] at hwalk
      exact ⟨q', hq', hlbl.trans ha, (ih q').mpr hwalk⟩

/-- Reversal bijection between the languages recognized by `lsbMinWeightAutomaton` and
`msbMinWeightAutomaton`: `w ∈ L(LSB_5) ↔ w.reverse ∈ L(MSB_8)`. -/
theorem mem_recognizedLanguage_lsb_iff_reverse_mem_msb (w : List ℤ) :
    w ∈ recognizedLanguage lsbMinWeightAutomaton ↔
      w.reverse ∈ recognizedLanguage msbMinWeightAutomaton := by
  have h0 := hasWalkFrom_msb_iff_hasWalkFrom_lsb 0 w.reverse
  rw [List.reverse_reverse] at h0
  rw [mem_recognizedLanguage_iff_hasWalkFrom lsbMinWeightAutomaton 0 rfl rfl,
    mem_recognizedLanguage_iff_hasWalkFrom msbMinWeightAutomaton 0 rfl rfl]
  exact h0.symm

/-- Reversal bijection between the languages recognized by `msbMinWeightAutomaton` and
`lsbMinWeightAutomaton`: `w ∈ L(MSB_8) ↔ w.reverse ∈ L(LSB_5)`. -/
theorem mem_recognizedLanguage_msb_iff_reverse_mem_lsb (w : List ℤ) :
    w ∈ recognizedLanguage msbMinWeightAutomaton ↔
      w.reverse ∈ recognizedLanguage lsbMinWeightAutomaton := by
  simpa using (mem_recognizedLanguage_lsb_iff_reverse_mem_msb w.reverse).symm

end ReverseLanguage

/-! ### 4. Minimal signed binary weight optimality (`Sofic.tex`, lines 956–964) -/

section MinimalSignedWeight

/-- Least-significant-bit-first signed binary integer value `∑ k, w_k 2^k`. -/
def signedWordValue (w : List ℤ) : ℤ :=
  ∑ k : Fin w.length, w[k.1] * 2 ^ (k : ℕ)

/-- Definitional unfolding of `signedWordValue`. -/
theorem signedWordValue_def (w : List ℤ) :
    signedWordValue w = ∑ k : Fin w.length, w[k.1] * 2 ^ (k : ℕ) := by rfl

/-- `signedWordValue` vanishes on the empty word. -/
@[simp, grind =]
theorem signedWordValue_nil : signedWordValue [] = 0 := by simp [signedWordValue_def]

/-- Consing a digit `a` shifts `signedWordValue` by `a + 2 * signedWordValue w`. -/
theorem signedWordValue_cons (a : ℤ) (w : List ℤ) :
    signedWordValue (a :: w) = a + 2 * signedWordValue w := by
  rw [signedWordValue_def]
  change (∑ k : Fin (w.length + 1), (a :: w)[k.1] * 2 ^ (k : ℕ)) = a + 2 * signedWordValue w
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, mul_one, List.getElem_cons_zero, Fin.val_succ,
    List.getElem_cons_succ, signedWordValue_def, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [pow_succ']
  ring

/-- Negating every digit negates `signedWordValue`. -/
theorem signedWordValue_map_neg (w : List ℤ) :
    signedWordValue (w.map (-·)) = -signedWordValue w := by
  induction w with
  | nil => simp
  | cons a ws ih => simp [signedWordValue_cons, ih]; ring

/-- Most-significant-bit-first signed binary integer value `∑ k, w_k 2^(|w|-1-k)`. -/
def msbWordValue (w : List ℤ) : ℤ :=
  ∑ k : Fin w.length, w[k.1] * 2 ^ (w.length - 1 - (k : ℕ))

/-- Definitional unfolding of `msbWordValue`. -/
theorem msbWordValue_def (w : List ℤ) :
    msbWordValue w = ∑ k : Fin w.length, w[k.1] * 2 ^ (w.length - 1 - (k : ℕ)) := by rfl

/-- `msbWordValue` vanishes on the empty word. -/
@[simp, grind =]
theorem msbWordValue_nil : msbWordValue [] = 0 := by simp [msbWordValue_def]

/-- `msbWordValue w` agrees with `signedWordValue w.reverse`. -/
theorem msbWordValue_eq_signedWordValue_reverse (w : List ℤ) :
    msbWordValue w = signedWordValue w.reverse := by
  rw [msbWordValue_def, signedWordValue_def]
  let f : ℕ → ℤ := fun k ↦ (w[k]?.getD 0) * 2 ^ (w.length - 1 - k)
  have h1 : (∑ k : Fin w.length, w[k.1] * 2 ^ (w.length - 1 - (k : ℕ))) =
      ∑ k ∈ Finset.range w.length, f k := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ by simp [f]
  have h2 : (∑ k : Fin w.reverse.length, w.reverse[k.1] * 2 ^ (k : ℕ)) =
      ∑ k ∈ Finset.range w.length, f (w.length - 1 - k) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Fintype.sum_equiv (finCongr List.length_reverse) _ _ fun k ↦ ?_
    have hk : k.1 < w.length := Nat.lt_of_lt_of_eq k.2 List.length_reverse
    have hsub : w.length - 1 - (w.length - 1 - k.1) = k.1 := by omega
    simp only [f, finCongr_apply, Fin.val_cast, List.getElem_reverse,
      List.getElem?_eq_getElem (by omega : w.length - 1 - k.1 < w.length),
      Option.getD_some, hsub]
  rw [h1, h2, Finset.sum_range_reflect f w.length]

/-- Hamming weight `∑ k, |w_k|` of a signed binary digit word. -/
def signedWordWeight (w : List ℤ) : ℕ :=
  ∑ k : Fin w.length, w[k.1].natAbs

/-- Definitional unfolding of `signedWordWeight`. -/
theorem signedWordWeight_def (w : List ℤ) :
    signedWordWeight w = ∑ k : Fin w.length, w[k.1].natAbs := by rfl

/-- `signedWordWeight` vanishes on the empty word. -/
@[simp, grind =]
theorem signedWordWeight_nil : signedWordWeight [] = 0 := by simp [signedWordWeight_def]

/-- Consing a digit adds `a.natAbs` to `signedWordWeight`. -/
theorem signedWordWeight_cons (a : ℤ) (w : List ℤ) :
    signedWordWeight (a :: w) = a.natAbs + signedWordWeight w := by
  rw [signedWordWeight_def]
  change (∑ k : Fin (w.length + 1), (a :: w)[k.1].natAbs) = a.natAbs + signedWordWeight w
  rw [Fin.sum_univ_succ]
  simp [signedWordWeight_def]

/-- Reversing a word preserves `signedWordWeight`. -/
theorem signedWordWeight_reverse (w : List ℤ) :
    signedWordWeight w.reverse = signedWordWeight w := by
  rw [signedWordWeight_def, signedWordWeight_def]
  let f : ℕ → ℕ := fun k ↦ (w[k]?.getD 0).natAbs
  have h1 : (∑ k : Fin w.reverse.length, w.reverse[k.1].natAbs) =
      ∑ k ∈ Finset.range w.length, f (w.length - 1 - k) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Fintype.sum_equiv (finCongr List.length_reverse) _ _ fun k ↦ ?_
    have hk : k.1 < w.length := Nat.lt_of_lt_of_eq k.2 List.length_reverse
    simp [f, finCongr_apply, Fin.val_cast, List.getElem_reverse,
      List.getElem?_eq_getElem (by omega : w.length - 1 - k.1 < w.length)]
  have h2 : (∑ k : Fin w.length, w[k.1].natAbs) = ∑ k ∈ Finset.range w.length, f k := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ by simp [f]
  rw [h1, h2, Finset.sum_range_reflect f w.length]

/-- Negating every digit preserves `signedWordWeight`. -/
theorem signedWordWeight_map_neg (w : List ℤ) :
    signedWordWeight (w.map (-·)) = signedWordWeight w := by
  induction w with
  | nil => simp
  | cons a ws ih => simp [signedWordWeight_cons, ih]

private theorem exists_signedWord_nat (m : ℕ) :
    ∃ w : List ℤ, (∀ a ∈ w, a ∈ signedBinaryAlphabet) ∧ signedWordValue w = (m : ℤ) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases eq_or_ne m 0 with rfl | hm
    · exact ⟨[], by simp, by simp⟩
    · obtain ⟨w, hw, hval⟩ := ih (m / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hm) (by omega))
      refine ⟨(m % 2 : ℤ) :: w, ?_, ?_⟩
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | haw
        · simp only [signedBinaryAlphabet, Finset.mem_insert, Finset.mem_singleton]
          omega
        · exact hw a haw
      · rw [signedWordValue_cons, hval]
        omega

private theorem neg_mem_signedBinaryAlphabet {a : ℤ} (ha : a ∈ signedBinaryAlphabet) :
    -a ∈ signedBinaryAlphabet := by
  simp only [signedBinaryAlphabet, Finset.mem_insert, Finset.mem_singleton] at ha ⊢
  omega

private theorem exists_signedWord_eq (n : ℤ) :
    ∃ w : List ℤ, (∀ a ∈ w, a ∈ signedBinaryAlphabet) ∧ signedWordValue w = n := by
  by_cases hn : 0 ≤ n
  · obtain ⟨w, hw, hval⟩ := exists_signedWord_nat n.natAbs
    exact ⟨w, hw, by rw [hval]; omega⟩
  · obtain ⟨w, hw, hval⟩ := exists_signedWord_nat n.natAbs
    refine ⟨w.map (-·), ?_, ?_⟩
    · intro a ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      exact neg_mem_signedBinaryAlphabet (hw b hb)
    · rw [signedWordValue_map_neg, hval]
      omega

/-- Minimal Hamming weight `w(n) = min ∑ |x_k|` over all signed binary expansions `n = ∑ x_k 2^k`
with digits `x_k ∈ {-1, 0, 1}`. -/
noncomputable def minSignedWeight (n : ℤ) : ℕ :=
  sInf {k : ℕ | ∃ w : List ℤ,
    (∀ a ∈ w, a ∈ ({-1, 0, 1} : Finset ℤ)) ∧ signedWordValue w = n ∧ signedWordWeight w = k}

/-- Definitional unfolding of `minSignedWeight`. -/
theorem minSignedWeight_def (n : ℤ) :
    minSignedWeight n =
      sInf {k : ℕ | ∃ w : List ℤ,
        (∀ a ∈ w, a ∈ ({-1, 0, 1} : Finset ℤ)) ∧
          signedWordValue w = n ∧ signedWordWeight w = k} := by
  rfl

private theorem exists_signedWord_weight_eq_minSignedWeight (n : ℤ) :
    ∃ w : List ℤ,
      (∀ a ∈ w, a ∈ signedBinaryAlphabet) ∧
        signedWordValue w = n ∧ signedWordWeight w = minSignedWeight n := by
  obtain ⟨w, hw, hval⟩ := exists_signedWord_eq n
  exact Nat.sInf_mem (s := {k : ℕ | ∃ u : List ℤ,
    (∀ a ∈ u, a ∈ ({-1, 0, 1} : Finset ℤ)) ∧
      signedWordValue u = n ∧ signedWordWeight u = k})
    ⟨signedWordWeight w, w, hw, hval, rfl⟩

/-- Every `{-1, 0, 1}` expansion of `signedWordValue w` has weight at least
`minSignedWeight (signedWordValue w)`. -/
theorem minSignedWeight_le_signedWordWeight {w : List ℤ}
    (hw : ∀ a ∈ w, a ∈ ({-1, 0, 1} : Finset ℤ)) :
    minSignedWeight (signedWordValue w) ≤ signedWordWeight w :=
  Nat.sInf_le ⟨w, hw, rfl, rfl⟩

/-- `minSignedWeight 0 = 0`. -/
@[simp, grind =]
theorem minSignedWeight_zero : minSignedWeight 0 = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨[], by simp, by simp, by simp⟩)

/-- `minSignedWeight (-n) = minSignedWeight n`. -/
@[simp, grind =]
theorem minSignedWeight_neg (n : ℤ) : minSignedWeight (-n) = minSignedWeight n := by
  suffices h : ∀ m : ℤ, minSignedWeight (-m) ≤ minSignedWeight m from
    le_antisymm (h n) (by simpa using h (-n))
  intro m
  obtain ⟨w, hw, hval, hwt⟩ := exists_signedWord_weight_eq_minSignedWeight m
  refine Nat.sInf_le ⟨w.map (-·), ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact neg_mem_signedBinaryAlphabet (hw b hb)
  · rw [signedWordValue_map_neg, hval]
  · rw [signedWordWeight_map_neg, hwt]

/-- `minSignedWeight 1 = 1`. -/
@[simp, grind =]
theorem minSignedWeight_one : minSignedWeight 1 = 1 := by
  refine le_antisymm (Nat.sInf_le ⟨[1], by decide, by simp [signedWordValue_cons],
    by simp [signedWordWeight_cons]⟩) ?_
  obtain ⟨w, _, hval, hwt⟩ := exists_signedWord_weight_eq_minSignedWeight 1
  rw [← hwt]
  cases w with
  | nil => simp at hval
  | cons a ws =>
    by_contra hlt
    have hw0 : signedWordWeight (a :: ws) = 0 := by omega
    have ha0 : a.natAbs = 0 := by rw [signedWordWeight_cons] at hw0; omega
    have hws0 : signedWordWeight ws = 0 := by rw [signedWordWeight_cons] at hw0; omega
    have hval0 : ∀ u : List ℤ, signedWordWeight u = 0 → signedWordValue u = 0 := by
      intro u hu
      induction u with
      | nil => simp
      | cons b bs ihu =>
        rw [signedWordWeight_cons] at hu
        rw [signedWordValue_cons, ihu (by omega), show b = 0 by omega]
        ring
    rw [signedWordValue_cons, show a = 0 by omega, hval0 ws hws0] at hval
    omega

/-- Doubling preserves minimal signed binary weight: `minSignedWeight (2 * m) = minSignedWeight m`.
-/
theorem minSignedWeight_two_mul (m : ℤ) :
    minSignedWeight (2 * m) = minSignedWeight m := by
  refine le_antisymm ?_ ?_
  · obtain ⟨w, hw, hval, hwt⟩ := exists_signedWord_weight_eq_minSignedWeight m
    refine Nat.sInf_le ⟨0 :: w, ?_, ?_, ?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | haw
      · decide
      · exact hw a haw
    · simp [signedWordValue_cons, hval]
    · simp [signedWordWeight_cons, hwt]
  · obtain ⟨w, hw, hval, hwt⟩ := exists_signedWord_weight_eq_minSignedWeight (2 * m)
    cases w with
    | nil =>
      simp only [signedWordValue_nil] at hval
      have hm : m = 0 := by omega
      simp [hm]
    | cons a ws =>
      rw [signedWordValue_cons] at hval
      have ha : a ∈ signedBinaryAlphabet := hw a (List.mem_cons_self ..)
      simp only [signedBinaryAlphabet, Finset.mem_insert, Finset.mem_singleton] at ha
      have ha0 : a = 0 := by omega
      have hws : signedWordValue ws = m := by omega
      have hle := minSignedWeight_le_signedWordWeight fun b hb ↦ hw b (List.mem_cons_of_mem a hb)
      rw [hws] at hle
      rw [← hwt, signedWordWeight_cons, ha0]
      omega

/-- Odd recurrence for minimal signed binary weight:
`minSignedWeight (2 * m + 1) = 1 + min (minSignedWeight m) (minSignedWeight (m + 1))`. -/
theorem minSignedWeight_two_mul_add_one (m : ℤ) :
    minSignedWeight (2 * m + 1) = 1 + min (minSignedWeight m) (minSignedWeight (m + 1)) := by
  refine le_antisymm ?_ ?_
  · rw [← Nat.add_min_add_left]
    refine le_min ?_ ?_
    · obtain ⟨w, hw, hval, hwt⟩ := exists_signedWord_weight_eq_minSignedWeight m
      refine Nat.sInf_le ⟨1 :: w, ?_, ?_, ?_⟩
      · intro a ha; rcases List.mem_cons.mp ha with rfl | haw <;> [decide; exact hw a haw]
      · simp [signedWordValue_cons, hval]; ring
      · simp [signedWordWeight_cons, hwt]
    · obtain ⟨w, hw, hval, hwt⟩ := exists_signedWord_weight_eq_minSignedWeight (m + 1)
      refine Nat.sInf_le ⟨(-1) :: w, ?_, ?_, ?_⟩
      · intro a ha; rcases List.mem_cons.mp ha with rfl | haw <;> [decide; exact hw a haw]
      · simp [signedWordValue_cons, hval]; ring
      · simp [signedWordWeight_cons, hwt]
  · obtain ⟨w, hw, hval, hwt⟩ := exists_signedWord_weight_eq_minSignedWeight (2 * m + 1)
    cases w with
    | nil => simp at hval; omega
    | cons a ws =>
      rw [signedWordValue_cons] at hval
      have ha := hw a (List.mem_cons_self ..)
      simp only [signedBinaryAlphabet, Finset.mem_insert, Finset.mem_singleton] at ha
      have hws_mem : ∀ b ∈ ws, b ∈ ({-1, 0, 1} : Finset ℤ) :=
        fun b hb ↦ hw b (List.mem_cons_of_mem a hb)
      have hle := minSignedWeight_le_signedWordWeight hws_mem
      rw [← hwt, signedWordWeight_cons]
      rcases ha with rfl | rfl | rfl
      · have hval_ws : signedWordValue ws = m + 1 := by omega
        rw [hval_ws] at hle
        have : min (minSignedWeight m) (minSignedWeight (m + 1)) ≤ minSignedWeight (m + 1) :=
          min_le_right _ _
        omega
      · omega
      · have hval_ws : signedWordValue ws = m := by omega
        rw [hval_ws] at hle
        have : min (minSignedWeight m) (minSignedWeight (m + 1)) ≤ minSignedWeight m :=
          min_le_left _ _
        omega

/-- Predecessor odd recurrence:
`minSignedWeight (2 * m - 1) = 1 + min (minSignedWeight m) (minSignedWeight (m - 1))`. -/
theorem minSignedWeight_two_mul_sub_one (m : ℤ) :
    minSignedWeight (2 * m - 1) = 1 + min (minSignedWeight m) (minSignedWeight (m - 1)) := by
  have heq : 2 * m - 1 = 2 * (m - 1) + 1 := by ring
  rw [heq, minSignedWeight_two_mul_add_one, show m - 1 + 1 = m by ring, min_comm]

private theorem minSignedWeight_lip_nat :
    ∀ n : ℕ,
      minSignedWeight ((n : ℤ) + 1) ≤ minSignedWeight (n : ℤ) + 1 ∧
        minSignedWeight (n : ℤ) ≤ minSignedWeight ((n : ℤ) + 1) + 1 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · obtain ⟨h1, h2⟩ := ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by omega))
      by_cases heven : n % 2 = 0
      · have hn_eq : (n : ℤ) = 2 * ((n / 2 : ℕ) : ℤ) := by omega
        rw [hn_eq, minSignedWeight_two_mul, minSignedWeight_two_mul_add_one]
        omega
      · have hn_eq : (n : ℤ) = 2 * ((n / 2 : ℕ) : ℤ) + 1 := by omega
        have hn1_eq : (n : ℤ) + 1 = 2 * (((n / 2 : ℕ) : ℤ) + 1) := by omega
        rw [hn1_eq, hn_eq, minSignedWeight_two_mul, minSignedWeight_two_mul_add_one]
        omega

/-- Incrementing `n` increases `minSignedWeight` by at most `1`. -/
theorem minSignedWeight_add_one_le (n : ℤ) :
    minSignedWeight (n + 1) ≤ minSignedWeight n + 1 := by
  by_cases hn : 0 ≤ n
  · have h := (minSignedWeight_lip_nat n.natAbs).1
    rwa [Int.natAbs_of_nonneg hn] at h
  · let k : ℕ := (-n - 1).natAbs
    have hn_eq : n = -((k : ℤ) + 1) := by dsimp [k]; omega
    rw [show n + 1 = -(k : ℤ) by dsimp [k]; omega, hn_eq, minSignedWeight_neg,
      minSignedWeight_neg]
    exact (minSignedWeight_lip_nat k).2

/-- Decrementing `n + 1` to `n` increases `minSignedWeight` by at most `1`. -/
theorem minSignedWeight_le_add_one (n : ℤ) :
    minSignedWeight n ≤ minSignedWeight (n + 1) + 1 := by
  by_cases hn : 0 ≤ n
  · have h := (minSignedWeight_lip_nat n.natAbs).2
    rwa [Int.natAbs_of_nonneg hn] at h
  · let k : ℕ := (-n - 1).natAbs
    have hn_eq : n = -((k : ℤ) + 1) := by dsimp [k]; omega
    rw [show n + 1 = -(k : ℤ) by dsimp [k]; omega, hn_eq, minSignedWeight_neg,
      minSignedWeight_neg]
    exact (minSignedWeight_lip_nat k).1

private def lsbStateCond : Fin 5 → ℤ → Prop
  | 0, _ => True
  | 1, n => minSignedWeight n ≤ minSignedWeight (n + 1)
  | 2, n => minSignedWeight n ≤ minSignedWeight (n - 1)
  | 3, n => minSignedWeight n + 1 = minSignedWeight (n + 1)
  | 4, n => minSignedWeight n + 1 = minSignedWeight (n - 1)

private theorem lsbStateCond_zero (q : Fin 5) : lsbStateCond q 0 := by
  fin_cases q <;> simp [lsbStateCond]

private theorem lsb_edge_cases :
    ∀ p : Fin 5 × Fin 5, p ∈ lsbEdges →
      (p.1 = 0 ∧ p.2 = 0 ∧ lsbEdgeLabel p = 0) ∨
      (p.1 = 0 ∧ p.2 = 1 ∧ lsbEdgeLabel p = 1) ∨
      (p.1 = 0 ∧ p.2 = 2 ∧ lsbEdgeLabel p = -1) ∨
      (p.1 = 1 ∧ p.2 = 0 ∧ lsbEdgeLabel p = 0) ∨
      (p.1 = 1 ∧ p.2 = 3 ∧ lsbEdgeLabel p = 1) ∨
      (p.1 = 2 ∧ p.2 = 0 ∧ lsbEdgeLabel p = 0) ∨
      (p.1 = 2 ∧ p.2 = 4 ∧ lsbEdgeLabel p = -1) ∨
      (p.1 = 3 ∧ p.2 = 1 ∧ lsbEdgeLabel p = 0) ∨
      (p.1 = 4 ∧ p.2 = 2 ∧ lsbEdgeLabel p = 0) := by
  decide

private theorem hasWalkFrom_lsb_iff_optimal (q : Fin 5) (w : List ℤ)
    (hw : ∀ a ∈ w, a ∈ signedBinaryAlphabet) :
    HasWalkFrom lsbMinWeightAutomaton Finset.univ q w ↔
      signedWordWeight w = minSignedWeight (signedWordValue w) ∧
        lsbStateCond q (signedWordValue w) := by
  induction w generalizing q with
  | nil => simp [HasWalkFrom, lsbStateCond_zero q]
  | cons a ws ih =>
    have ha : a ∈ signedBinaryAlphabet := hw a (List.mem_cons_self ..)
    have hws : ∀ b ∈ ws, b ∈ signedBinaryAlphabet :=
      fun b hb ↦ hw b (List.mem_cons_of_mem a hb)
    set m : ℤ := signedWordValue ws
    have hlip_p : minSignedWeight (m + 1) ≤ minSignedWeight m + 1 :=
      minSignedWeight_add_one_le m
    have hlip_m : minSignedWeight m ≤ minSignedWeight (m + 1) + 1 :=
      minSignedWeight_le_add_one m
    have hlip_mp : minSignedWeight m ≤ minSignedWeight (m - 1) + 1 := by
      simpa [sub_add_cancel] using minSignedWeight_add_one_le (m - 1)
    have hlip_pm : minSignedWeight (m - 1) ≤ minSignedWeight m + 1 := by
      simpa [sub_add_cancel] using minSignedWeight_le_add_one (m - 1)
    have ha_cases : a = -1 ∨ a = 0 ∨ a = 1 := by
      simp only [signedBinaryAlphabet, Finset.mem_insert, Finset.mem_singleton] at ha
      omega
    have hmin_ws : minSignedWeight m ≤ signedWordWeight ws :=
      minSignedWeight_le_signedWordWeight hws
    constructor
    · rintro ⟨q', hq', hlbl, hrest⟩
      obtain ⟨hwt, hcond⟩ := (ih q' hws).mp hrest
      have hlbl' : lsbEdgeLabel (q, q') = a := hlbl
      have hstep :
          signedWordWeight (a :: ws) = minSignedWeight (a + 2 * m) ∧
            lsbStateCond q (a + 2 * m) := by
        rcases lsb_edge_cases (q, q') hq' with
          ⟨rfl, rfl, hl⟩ | ⟨rfl, rfl, hl⟩ | ⟨rfl, rfl, hl⟩ |
          ⟨rfl, rfl, hl⟩ | ⟨rfl, rfl, hl⟩ | ⟨rfl, rfl, hl⟩ |
          ⟨rfl, rfl, hl⟩ | ⟨rfl, rfl, hl⟩ | ⟨rfl, rfl, hl⟩ <;>
        · rw [hl] at hlbl'
          subst hlbl'
          simp only [signedWordWeight_cons, lsbStateCond] at hcond ⊢
          try rw [show (0 : ℤ) + 2 * m = 2 * m by ring]
          try rw [show (1 : ℤ) + 2 * m = 2 * m + 1 by ring]
          try rw [show (-1 : ℤ) + 2 * m = 2 * m - 1 by ring]
          try rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring]
          try rw [show 2 * m - 1 - 1 = 2 * (m - 1) by ring]
          repeat rw [minSignedWeight_two_mul]
          repeat rw [minSignedWeight_two_mul_add_one]
          repeat rw [minSignedWeight_two_mul_sub_one]
          norm_num
          (try constructor) <;> omega
      simpa [signedWordValue_cons, m] using hstep
    · rintro ⟨hwt, hcond⟩
      rw [signedWordValue_cons] at hwt hcond
      rw [signedWordWeight_cons] at hwt
      change a.natAbs + signedWordWeight ws = minSignedWeight (a + 2 * m) at hwt
      change lsbStateCond q (a + 2 * m) at hcond
      have hwt_ws : signedWordWeight ws = minSignedWeight m := by
        rcases ha_cases with rfl | rfl | rfl
        · rw [show (-1 : ℤ) + 2 * m = 2 * m - 1 by ring, minSignedWeight_two_mul_sub_one] at hwt
          change 1 + signedWordWeight ws = _ at hwt
          omega
        · rw [zero_add, minSignedWeight_two_mul] at hwt
          change 0 + signedWordWeight ws = _ at hwt
          omega
        · rw [show (1 : ℤ) + 2 * m = 2 * m + 1 by ring, minSignedWeight_two_mul_add_one] at hwt
          change 1 + signedWordWeight ws = _ at hwt
          omega
      have hmk : ∀ (q' : Fin 5), (q, q') ∈ lsbEdges → lsbEdgeLabel (q, q') = a →
          lsbStateCond q' m → HasWalkFrom lsbMinWeightAutomaton Finset.univ q (a :: ws) := by
        intro q' hq' hlbl hq'cond
        exact ⟨q', hq', hlbl, (ih q' hws).mpr ⟨hwt_ws, hq'cond⟩⟩
      fin_cases q <;> rcases ha_cases with rfl | rfl | rfl
      all_goals
        dsimp only [lsbStateCond] at hcond
        try rw [show (-1 : ℤ) + 2 * m = 2 * m - 1 by ring] at hwt
        try rw [show (-1 : ℤ) + 2 * m = 2 * m - 1 by ring] at hcond
        try rw [show (0 : ℤ) + 2 * m = 2 * m by ring] at hwt
        try rw [show (0 : ℤ) + 2 * m = 2 * m by ring] at hcond
        try rw [show (1 : ℤ) + 2 * m = 2 * m + 1 by ring] at hwt
        try rw [show (1 : ℤ) + 2 * m = 2 * m + 1 by ring] at hcond
        try rw [show 2 * m - 1 - 1 = 2 * (m - 1) by ring] at hcond
        try rw [show 2 * m - 1 + 1 = 2 * m by ring] at hcond
        try rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring] at hcond
        try rw [show 2 * m + 1 - 1 = 2 * m by ring] at hcond
        repeat rw [minSignedWeight_two_mul] at hwt
        repeat rw [minSignedWeight_two_mul] at hcond
        repeat rw [minSignedWeight_two_mul_add_one] at hwt
        repeat rw [minSignedWeight_two_mul_add_one] at hcond
        repeat rw [minSignedWeight_two_mul_sub_one] at hwt
        repeat rw [minSignedWeight_two_mul_sub_one] at hcond
      · exact hmk 2 (by decide) rfl (by simp [lsbStateCond]; omega)
      · exact hmk 0 (by decide) rfl trivial
      · exact hmk 1 (by decide) rfl (by simp [lsbStateCond]; omega)
      · exfalso; omega
      · exact hmk 0 (by decide) rfl trivial
      · exact hmk 3 (by decide) rfl (by simp [lsbStateCond]; omega)
      · exact hmk 4 (by decide) rfl (by simp [lsbStateCond]; omega)
      · exact hmk 0 (by decide) rfl trivial
      · exfalso; omega
      · exfalso; omega
      · exact hmk 1 (by decide) rfl (by simp [lsbStateCond]; omega)
      · exfalso; omega
      · exfalso; omega
      · exact hmk 2 (by decide) rfl (by simp [lsbStateCond]; omega)
      · exfalso; omega

/-- **Minimal signed binary weight optimality for `LSB_5`** (`Sofic.tex`, lines 956–964): a word
`w : List ℤ` is recognized by `lsbMinWeightAutomaton` if and only if its letters lie in
`{-1, 0, 1}` and its Hamming weight equals `minSignedWeight (signedWordValue w)`. -/
theorem mem_recognizedLanguage_lsb_iff_signedWordWeight_eq_minSignedWeight (w : List ℤ) :
    w ∈ recognizedLanguage lsbMinWeightAutomaton ↔
      (∀ a ∈ w, a ∈ ({-1, 0, 1} : Finset ℤ)) ∧
        signedWordWeight w = minSignedWeight (signedWordValue w) := by
  constructor
  · intro hw
    have halph : ∀ a ∈ w, a ∈ signedBinaryAlphabet :=
      fun a ha ↦ mem_alphabet_of_mem_recognizedLanguage lsbMinWeightAutomaton hw ha
    rw [mem_recognizedLanguage_iff_hasWalkFrom lsbMinWeightAutomaton 0 rfl rfl,
      hasWalkFrom_lsb_iff_optimal 0 w halph] at hw
    exact ⟨halph, hw.1⟩
  · rintro ⟨hw, hopt⟩
    rw [mem_recognizedLanguage_iff_hasWalkFrom lsbMinWeightAutomaton 0 rfl rfl,
      hasWalkFrom_lsb_iff_optimal 0 w hw]
    exact ⟨hopt, trivial⟩

/-- **Minimal signed binary weight optimality for `MSB_8`** (`Sofic.tex`, lines 956–964): a word
`w : List ℤ` is recognized by `msbMinWeightAutomaton` if and only if its letters lie in
`{-1, 0, 1}` and its Hamming weight equals `minSignedWeight (msbWordValue w)`. -/
theorem mem_recognizedLanguage_msb_iff_signedWordWeight_eq_minSignedWeight (w : List ℤ) :
    w ∈ recognizedLanguage msbMinWeightAutomaton ↔
      (∀ a ∈ w, a ∈ ({-1, 0, 1} : Finset ℤ)) ∧
        signedWordWeight w = minSignedWeight (msbWordValue w) := by
  rw [mem_recognizedLanguage_msb_iff_reverse_mem_lsb,
    mem_recognizedLanguage_lsb_iff_signedWordWeight_eq_minSignedWeight,
    signedWordWeight_reverse, msbWordValue_eq_signedWordValue_reverse]
  simp_rw [List.mem_reverse]

end MinimalSignedWeight

end Papers.arxiv_1908_09023

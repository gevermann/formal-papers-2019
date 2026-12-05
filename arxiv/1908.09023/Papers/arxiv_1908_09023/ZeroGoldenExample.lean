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

public import Papers.arxiv_1908_09023.FourierTorus
public import Papers.arxiv_1908_09023.Purity

import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Worked Automaton Example 1: Golden-Ratio Zero-Expansion Automata and Atomic Masses

This module formalizes Example 1 of Section 7 of Peter J. Grabner,
*Purity results for some arithmetically defined measures*, `arXiv:1908.09023v3`, under standard
Lean axioms:

1. **Automaton definitions and Perron–Frobenius data (`zeroGoldenSubgraph`,
   `zeroGoldenCarrySCC`)**: primitive $5$-state automata over $\{-1, 0, 1\}$, right-resolving
   property of `zeroGoldenSubgraph`, and Perron–Frobenius eigenvalue $\gamma \in (1, 2)$
   satisfying $\gamma^3 = \gamma^2 + 2$.
2. **Exact cylinder partition and pure atomic masses**: $15$-cylinder decomposition of the
   one-sided shift into five pure atomic valuations $\{0, \pm 1, \pm \varphi^{-1}\}$, exact
   masses under both `initialErdosMeasure` and `erdosMeasure`, and impossibility of the quoted
   unequal `erdosMeasure` atom ratios on any irreducible automaton over $\{-1, 0, 1\}$.
3. **Carry-automaton discrepancy**: the $5$-periodic sequence `[1, -1, 0, -1, -1]` expands $0$ in
   base $\varphi$ and belongs to `oneSidedShift zeroGoldenCarrySCC` while lying outside
   `oneSidedShift zeroGoldenSubgraph`, and `perronEigenvalue zeroGoldenCarrySCC` strictly exceeds
   `perronEigenvalue zeroGoldenSubgraph`.

## Source correspondence

* Peter J. Grabner, *Purity results for some arithmetically defined measures*, `arXiv:1908.09023v3`,
  Section 7, Example 1 and Figure 1 (`Sofic.tex`, lines 876–900).

## Formalization Notes

* In `Sofic.tex` lines 880–886, the listed atom probabilities
  `γ⁻²`, `(γ⁻¹ - γ⁻²)/2`, and `γ⁻³` are those of `initialErdosMeasure` (`ν_I`, with uniform
  initial state set), whereas `erdosMeasure` (`ν`) assigns `γ³ / (γ³ + 4)` to `{0}` and
  `1 / (γ³ + 4)` to each of `{1}, {-1}, {φ⁻¹}, {-φ⁻¹}`. In fact, shift invariance forces
  `erdosMeasure A φ {1} = erdosMeasure A φ {φ⁻¹}` for every irreducible automaton `A` over
  `{-1, 0, 1}` whose valuation range is `{0, 1, -1, φ⁻¹, -φ⁻¹}`.
* In `Sofic.tex` Figure 1 (lines 896–898), the $5$-state subgraph `zeroGoldenSubgraph` omits the
  carry edges `(3, 1) ↦ 0` and `(4, 2) ↦ 0`; the periodic sequence `[1, -1, 0, -1, -1]` (repeated
  modulo `5`) expands `0` in base `φ` and is accepted by `zeroGoldenCarrySCC` (whose Perron root
  satisfies `γ_T³ = γ_T² + γ_T + 1` and strictly exceeds `γ`), but does not belong to
  `oneSidedShift zeroGoldenSubgraph`.
-/

public section

open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal Matrix

namespace Papers.arxiv_1908_09023

section ZeroGoldenExample

private def zeroGoldenAlphabet : Finset ℤ := {-1, 0, 1}

private def zeroGoldenSubgraphEdges : Finset (Fin 5 × Fin 5) :=
  {(0, 0), (0, 1), (0, 2), (1, 3), (2, 4), (3, 0), (4, 0)}

private def zeroGoldenSubgraphLabel (e : Fin 5 × Fin 5) : ℤ :=
  match e with
  | (0, 0) => 0
  | (0, 1) => -1
  | (0, 2) => 1
  | (1, 3) => 1
  | (2, 4) => -1
  | (3, 0) => 1
  | (4, 0) => -1
  | _ => 0

private theorem zeroGoldenSubgraphLabel_mem (e : Fin 5 × Fin 5) :
    zeroGoldenSubgraphLabel e ∈ zeroGoldenAlphabet := by
  rcases e with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> decide

/-- The $5$-state subgraph automaton `B_5` over `{-1, 0, 1}` with edges
`(0,0)↦0, (0,1)↦-1, (0,2)↦1, (1,3)↦1, (2,4)↦-1, (3,0)↦1, (4,0)↦-1`. -/
def zeroGoldenSubgraph : LabeledAutomaton (Fin 5) where
  alphabet := zeroGoldenAlphabet
  edges := zeroGoldenSubgraphEdges
  label e := ⟨zeroGoldenSubgraphLabel e.1, zeroGoldenSubgraphLabel_mem e.1⟩
  initial := Finset.univ
  terminal := Finset.univ

/-- The alphabet of `zeroGoldenSubgraph` is `{-1, 0, 1}`. -/
@[simp, grind =]
theorem zeroGoldenSubgraph_alphabet :
    zeroGoldenSubgraph.alphabet = ({-1, 0, 1} : Finset ℤ) := by rfl

/-- The edge set of `zeroGoldenSubgraph`. -/
theorem zeroGoldenSubgraph_edges :
    zeroGoldenSubgraph.edges =
      ({(0, 0), (0, 1), (0, 2), (1, 3), (2, 4), (3, 0), (4, 0)} :
        Finset (Fin 5 × Fin 5)) := by rfl

/-- The edge-labelling map of `zeroGoldenSubgraph`. -/
theorem zeroGoldenSubgraph_label (e : zeroGoldenSubgraph.edges) :
    (zeroGoldenSubgraph.label e : ℤ) =
      match e.1 with
      | (0, 0) => 0
      | (0, 1) => -1
      | (0, 2) => 1
      | (1, 3) => 1
      | (2, 4) => -1
      | (3, 0) => 1
      | (4, 0) => -1
      | _ => 0 := by rfl

/-- The initial state set of `zeroGoldenSubgraph` is `Finset.univ`. -/
@[simp, grind =]
theorem zeroGoldenSubgraph_initial :
    zeroGoldenSubgraph.initial = (Finset.univ : Finset (Fin 5)) := by rfl

/-- The terminal state set of `zeroGoldenSubgraph` is `Finset.univ`. -/
@[simp, grind =]
theorem zeroGoldenSubgraph_terminal :
    zeroGoldenSubgraph.terminal = (Finset.univ : Finset (Fin 5)) := by rfl

private def zeroGoldenCarrySCCEdges : Finset (Fin 5 × Fin 5) :=
  {(0, 0), (0, 1), (0, 2), (1, 3), (2, 4), (3, 0), (4, 0), (3, 1), (4, 2)}

private def zeroGoldenCarrySCCLabel (e : Fin 5 × Fin 5) : ℤ :=
  match e with
  | (0, 0) => 0
  | (0, 1) => -1
  | (0, 2) => 1
  | (1, 3) => 1
  | (2, 4) => -1
  | (3, 0) => 1
  | (4, 0) => -1
  | (3, 1) => 0
  | (4, 2) => 0
  | _ => 0

private theorem zeroGoldenCarrySCCLabel_mem (e : Fin 5 × Fin 5) :
    zeroGoldenCarrySCCLabel e ∈ zeroGoldenAlphabet := by
  rcases e with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> decide

/-- The full $5$-state strongly connected zero-carry automaton `M_9` over `{-1, 0, 1}` obtained by
adding carry edges `(3, 1) ↦ 0` and `(4, 2) ↦ 0` to `zeroGoldenSubgraph`. -/
def zeroGoldenCarrySCC : LabeledAutomaton (Fin 5) where
  alphabet := zeroGoldenAlphabet
  edges := zeroGoldenCarrySCCEdges
  label e := ⟨zeroGoldenCarrySCCLabel e.1, zeroGoldenCarrySCCLabel_mem e.1⟩
  initial := Finset.univ
  terminal := Finset.univ

/-- The alphabet of `zeroGoldenCarrySCC` is `{-1, 0, 1}`. -/
@[simp, grind =]
theorem zeroGoldenCarrySCC_alphabet :
    zeroGoldenCarrySCC.alphabet = ({-1, 0, 1} : Finset ℤ) := by rfl

/-- The edge set of `zeroGoldenCarrySCC`. -/
theorem zeroGoldenCarrySCC_edges :
    zeroGoldenCarrySCC.edges =
      ({(0, 0), (0, 1), (0, 2), (1, 3), (2, 4), (3, 0), (4, 0), (3, 1), (4, 2)} :
        Finset (Fin 5 × Fin 5)) := by rfl

/-- The edge-labelling map of `zeroGoldenCarrySCC`. -/
theorem zeroGoldenCarrySCC_label (e : zeroGoldenCarrySCC.edges) :
    (zeroGoldenCarrySCC.label e : ℤ) =
      match e.1 with
      | (0, 0) => 0
      | (0, 1) => -1
      | (0, 2) => 1
      | (1, 3) => 1
      | (2, 4) => -1
      | (3, 0) => 1
      | (4, 0) => -1
      | (3, 1) => 0
      | (4, 2) => 0
      | _ => 0 := by rfl

/-- The initial state set of `zeroGoldenCarrySCC` is `Finset.univ`. -/
@[simp, grind =]
theorem zeroGoldenCarrySCC_initial :
    zeroGoldenCarrySCC.initial = (Finset.univ : Finset (Fin 5)) := by rfl

/-- The terminal state set of `zeroGoldenCarrySCC` is `Finset.univ`. -/
@[simp, grind =]
theorem zeroGoldenCarrySCC_terminal :
    zeroGoldenCarrySCC.terminal = (Finset.univ : Finset (Fin 5)) := by rfl

private theorem isRightResolving_zeroGoldenSubgraph_aux :
    ∀ e₁ e₂ : zeroGoldenSubgraph.edges,
      e₁.1.1 = e₂.1.1 →
      (zeroGoldenSubgraph.label e₁ : ℤ) = (zeroGoldenSubgraph.label e₂ : ℤ) → e₁ = e₂ := by
  decide

/-- `zeroGoldenSubgraph` is right-resolving: every vertex has distinct outgoing edge labels. -/
theorem isRightResolving_zeroGoldenSubgraph : IsRightResolving zeroGoldenSubgraph := by
  rw [isRightResolving_iff]
  intro v a e₁ e₂ hv₁ hv₂ ha₁ ha₂
  exact isRightResolving_zeroGoldenSubgraph_aux e₁ e₂ (hv₁.trans hv₂.symm) (ha₁.trans ha₂.symm)

private def zeroGoldenSubgraphAdjMat : Matrix (Fin 5) (Fin 5) ℕ :=
  Matrix.of fun i j ↦ if (i, j) ∈ zeroGoldenSubgraphEdges then 1 else 0

private theorem transitionMatrix_zeroGoldenSubgraph :
    transitionMatrix zeroGoldenSubgraph = zeroGoldenSubgraphAdjMat := by
  ext i j
  rw [transitionMatrix_apply]
  rfl

private theorem zeroGoldenSubgraphAdjMat_pow_four_pos :
    ∀ i j : Fin 5, 0 < (zeroGoldenSubgraphAdjMat ^ 4) i j :=
  fun i j ↦ by fin_cases i <;> fin_cases j <;> decide

/-- The transition matrix of `zeroGoldenSubgraph` is primitive (`M^4 > 0`). -/
theorem isPrimitive_zeroGoldenSubgraph :
    (transitionMatrixReal zeroGoldenSubgraph).IsPrimitive := by
  refine ⟨transitionMatrixReal_nonneg zeroGoldenSubgraph, 4, by decide, fun i j ↦ ?_⟩
  rw [transitionMatrixReal_pow_apply, transitionMatrix_zeroGoldenSubgraph, Nat.cast_pos]
  exact zeroGoldenSubgraphAdjMat_pow_four_pos i j

private def zeroGoldenCarrySCCAdjMat : Matrix (Fin 5) (Fin 5) ℕ :=
  Matrix.of fun i j ↦ if (i, j) ∈ zeroGoldenCarrySCCEdges then 1 else 0

private theorem transitionMatrix_zeroGoldenCarrySCC :
    transitionMatrix zeroGoldenCarrySCC = zeroGoldenCarrySCCAdjMat := by
  ext i j
  rw [transitionMatrix_apply]
  rfl

private theorem zeroGoldenCarrySCCAdjMat_pow_four_pos :
    ∀ i j : Fin 5, 0 < (zeroGoldenCarrySCCAdjMat ^ 4) i j :=
  fun i j ↦ by fin_cases i <;> fin_cases j <;> decide

/-- The transition matrix of `zeroGoldenCarrySCC` is primitive (`M_9^4 > 0`). -/
theorem isPrimitive_zeroGoldenCarrySCC :
    (transitionMatrixReal zeroGoldenCarrySCC).IsPrimitive := by
  refine ⟨transitionMatrixReal_nonneg zeroGoldenCarrySCC, 4, by decide, fun i j ↦ ?_⟩
  rw [transitionMatrixReal_pow_apply, transitionMatrix_zeroGoldenCarrySCC, Nat.cast_pos]
  exact zeroGoldenCarrySCCAdjMat_pow_four_pos i j

/-- There exists a real root `γ ∈ (1, 2)` of `γ^3 = γ^2 + 2`. -/
theorem exists_zeroGoldenPerronRoot :
    ∃ γ : ℝ, 1 < γ ∧ γ < 2 ∧ γ ^ 3 = γ ^ 2 + 2 := by
  let f : ℝ → ℝ := fun x ↦ x ^ 3 - x ^ 2 - 2
  have hf_cont : ContinuousOn f (Set.Icc 1 2) := by fun_prop
  have hmem : (0 : ℝ) ∈ Set.Icc (f 1) (f 2) := by dsimp [f]; norm_num
  obtain ⟨γ, ⟨h1, h2⟩, hroot⟩ := intermediate_value_Icc (by norm_num) hf_cont hmem
  have hcube : γ ^ 3 = γ ^ 2 + 2 := by dsimp [f] at hroot; linarith
  have hne1 : γ ≠ 1 := by intro h; rw [h] at hcube; norm_num at hcube
  have hne2 : γ ≠ 2 := by intro h; rw [h] at hcube; norm_num at hcube
  exact ⟨γ, lt_of_le_of_ne h1 hne1.symm, lt_of_le_of_ne h2 hne2, hcube⟩

private def zeroGoldenRightVec (γ : ℝ) (i : Fin 5) : ℝ :=
  match i.1 with | 0 => γ ^ 2 | 1 => 1 | 2 => 1 | 3 => γ | _ => γ

private def zeroGoldenLeftVec (γ : ℝ) (i : Fin 5) : ℝ :=
  match i.1 with | 0 => γ ^ 2 | 1 => γ | 2 => γ | 3 => 1 | _ => 1

private theorem zeroGoldenRightVec_pos {γ : ℝ} (hγ : 0 < γ) (i : Fin 5) :
    0 < zeroGoldenRightVec γ i := by
  fin_cases i <;> simp only [zeroGoldenRightVec] <;> positivity

private theorem transitionMatrixReal_zeroGoldenSubgraph_apply (a b : Fin 5) :
    transitionMatrixReal zeroGoldenSubgraph a b =
      if (a, b) ∈ zeroGoldenSubgraphEdges then 1 else 0 := by
  rw [transitionMatrixReal_apply, transitionMatrix_zeroGoldenSubgraph,
    zeroGoldenSubgraphAdjMat, Matrix.of_apply]
  split_ifs <;> norm_num

private theorem transitionMatrixReal_zeroGoldenSubgraph_mulVec {γ : ℝ}
    (hγ : γ ^ 3 = γ ^ 2 + 2) :
    transitionMatrixReal zeroGoldenSubgraph *ᵥ zeroGoldenRightVec γ =
      γ • zeroGoldenRightVec γ := by
  ext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_five, Pi.smul_apply, smul_eq_mul]
  simp_rw [transitionMatrixReal_zeroGoldenSubgraph_apply]
  fin_cases i <;>
    simp [zeroGoldenSubgraphEdges, zeroGoldenRightVec] <;>
    nlinarith [hγ]

private theorem vecMul_transitionMatrixReal_zeroGoldenSubgraph {γ : ℝ}
    (hγ : γ ^ 3 = γ ^ 2 + 2) :
    zeroGoldenLeftVec γ ᵥ* transitionMatrixReal zeroGoldenSubgraph =
      γ • zeroGoldenLeftVec γ := by
  ext j
  rw [Matrix.vecMul, dotProduct, Fin.sum_univ_five, Pi.smul_apply, smul_eq_mul]
  simp_rw [transitionMatrixReal_zeroGoldenSubgraph_apply]
  fin_cases j <;>
    simp [zeroGoldenSubgraphEdges, zeroGoldenLeftVec] <;>
    nlinarith [hγ]

/-- Any `γ > 1` satisfying `γ^3 = γ^2 + 2` equals `perronEigenvalue zeroGoldenSubgraph`. -/
theorem perronEigenvalue_zeroGoldenSubgraph_eq {γ : ℝ} (hγ1 : 1 < γ)
    (hγ_eq : γ ^ 3 = γ ^ 2 + 2) :
    perronEigenvalue zeroGoldenSubgraph = γ :=
  (eq_perronEigenvalue_of_mulVec_pos zeroGoldenSubgraph
    isPrimitive_zeroGoldenSubgraph.isIrreducible
    (zeroGoldenRightVec_pos (zero_lt_one.trans hγ1))
    (transitionMatrixReal_zeroGoldenSubgraph_mulVec hγ_eq)).1.symm

/-- The Perron eigenvalue of `zeroGoldenSubgraph` satisfies `1 < γ < 2` and `γ^3 = γ^2 + 2`. -/
theorem perronEigenvalue_zeroGoldenSubgraph_spec :
    let γ := perronEigenvalue zeroGoldenSubgraph
    1 < γ ∧ γ < 2 ∧ γ ^ 3 = γ ^ 2 + 2 := by
  obtain ⟨γ, hγ1, hγ2, hγ_eq⟩ := exists_zeroGoldenPerronRoot
  rw [perronEigenvalue_zeroGoldenSubgraph_eq hγ1 hγ_eq]
  exact ⟨hγ1, hγ2, hγ_eq⟩

/-- `perronEigenvalue zeroGoldenSubgraph` satisfies `γ^3 = γ^2 + 2`. -/
theorem perronEigenvalue_zeroGoldenSubgraph_cube :
    perronEigenvalue zeroGoldenSubgraph ^ 3 = perronEigenvalue zeroGoldenSubgraph ^ 2 + 2 :=
  perronEigenvalue_zeroGoldenSubgraph_spec.2.2

/-- `1 < perronEigenvalue zeroGoldenSubgraph`. -/
theorem one_lt_perronEigenvalue_zeroGoldenSubgraph :
    1 < perronEigenvalue zeroGoldenSubgraph :=
  perronEigenvalue_zeroGoldenSubgraph_spec.1

/-- `perronEigenvalue zeroGoldenSubgraph < 2`. -/
theorem perronEigenvalue_zeroGoldenSubgraph_lt_two :
    perronEigenvalue zeroGoldenSubgraph < 2 :=
  perronEigenvalue_zeroGoldenSubgraph_spec.2.1

private theorem initialVec_dotProduct_zeroGoldenRightVec {γ : ℝ} (hγ : γ ^ 3 = γ ^ 2 + 2) :
    initialVec zeroGoldenSubgraph ⬝ᵥ zeroGoldenRightVec γ = γ ^ 4 := by
  rw [dotProduct, Fin.sum_univ_five]
  have hiv : ∀ i : Fin 5, initialVec zeroGoldenSubgraph i = 1 := fun i ↦ by
    rw [initialVec_apply, zeroGoldenSubgraph_initial]
    exact ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ i) h
  simp_rw [hiv, one_mul]
  simp only [zeroGoldenRightVec, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.one_mod,
    Nat.mod_eq_of_lt (by decide : 2 < 5), Nat.mod_eq_of_lt (by decide : 3 < 5),
    Nat.mod_eq_of_lt (by decide : 4 < 5)]
  calc γ ^ 2 + 1 + 1 + γ + γ = (γ ^ 2 + 2) + 2 * γ := by ring
    _ = γ ^ 3 + 2 * γ := by rw [hγ]
    _ = γ * (γ ^ 2 + 2) := by ring
    _ = γ * γ ^ 3 := by rw [hγ]
    _ = γ ^ 4 := by ring

private theorem zeroGoldenLeftVec_dotProduct_zeroGoldenRightVec {γ : ℝ} :
    zeroGoldenLeftVec γ ⬝ᵥ zeroGoldenRightVec γ = γ * (γ ^ 3 + 4) := by
  rw [dotProduct, Fin.sum_univ_five]
  simp [zeroGoldenLeftVec, zeroGoldenRightVec]
  ring

private noncomputable def zeroGoldenCoboundary (i : Fin 5) : ℝ :=
  match i.1 with
  | 0 => 0
  | 1 => 1
  | 2 => -1
  | 3 => Real.goldenRatio⁻¹
  | _ => -Real.goldenRatio⁻¹

private theorem zeroGolden_coboundary_edge (e : zeroGoldenSubgraph.edges) :
    (zeroGoldenSubgraph.label e : ℝ) =
      Real.goldenRatio * zeroGoldenCoboundary e.1.1 - zeroGoldenCoboundary e.1.2 := by
  have hphi_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hphi_inv : Real.goldenRatio * Real.goldenRatio⁻¹ = 1 := mul_inv_cancel₀ hphi_pos.ne'
  have hphi_sub : Real.goldenRatio - Real.goldenRatio⁻¹ = 1 := by
    have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
    have hmul : Real.goldenRatio * (Real.goldenRatio - Real.goldenRatio⁻¹) =
        Real.goldenRatio := by
      rw [mul_sub, hphi_inv, ← sq, hsq, add_sub_cancel_right]
    exact mul_left_cancel₀ hphi_pos.ne' (by simpa using hmul)
  have hmem : e.1 = (0, 0) ∨ e.1 = (0, 1) ∨ e.1 = (0, 2) ∨ e.1 = (1, 3) ∨
      e.1 = (2, 4) ∨ e.1 = (3, 0) ∨ e.1 = (4, 0) :=
    (by decide : ∀ x ∈ zeroGoldenSubgraphEdges, x = (0, 0) ∨ x = (0, 1) ∨ x = (0, 2) ∨
      x = (1, 3) ∨ x = (2, 4) ∨ x = (3, 0) ∨ x = (4, 0)) e.1 e.2
  change ((zeroGoldenSubgraphLabel e.1 : ℤ) : ℝ) = _
  rcases hmem with h | h | h | h | h | h | h <;>
    · simp only [h, zeroGoldenSubgraphLabel, zeroGoldenCoboundary, Fin.isValue,
        Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.one_mod, Nat.mod_eq_of_lt (by decide : 2 < 5),
        Nat.mod_eq_of_lt (by decide : 3 < 5), Nat.mod_eq_of_lt (by decide : 4 < 5),
        Int.cast_zero, Int.cast_neg, Int.cast_one]
      linarith [hphi_inv, hphi_sub]

private theorem phiPlus_eq_zeroGoldenCoboundary (x : oneSidedShift zeroGoldenSubgraph)
    (e : ℕ → zeroGoldenSubgraph.edges) (hchain : ∀ k : ℕ, (e k).1.2 = (e (k + 1)).1.1)
    (hlbl : ∀ k : ℕ, x.1 k = (zeroGoldenSubgraph.label (e k) : ℤ)) :
    phiPlus zeroGoldenSubgraph Real.goldenRatio x = zeroGoldenCoboundary (e 0).1.1 := by
  have hphi1 : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have hphi0 : Real.goldenRatio ≠ 0 := (zero_lt_one.trans hphi1).ne'
  have hpart : ∀ N : ℕ,
      (∑ k ∈ Finset.range N, (x.1 k : ℝ) / Real.goldenRatio ^ (k + 1)) =
        zeroGoldenCoboundary (e 0).1.1 -
          zeroGoldenCoboundary (e N).1.1 / Real.goldenRatio ^ N := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, hlbl N, zeroGolden_coboundary_edge (e N), hchain N, pow_succ]
      field_simp
      ring
  have htend_sum :
      Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (x.1 k : ℝ) / Real.goldenRatio ^ (k + 1))
        atTop (nhds (phiPlus zeroGoldenSubgraph Real.goldenRatio x)) := by
    rw [phiPlus_def]
    exact (summable_phiPlus zeroGoldenSubgraph hphi1 x).hasSum.tendsto_sum_nat
  have hbound : ∀ N : ℕ, |zeroGoldenCoboundary (e N).1.1| ≤ 1 := fun N ↦ by
    have hinv1 : Real.goldenRatio⁻¹ ≤ 1 := by
      rw [inv_le_one_iff₀]; exact Or.inr hphi1.le
    have hinv0 : 0 ≤ Real.goldenRatio⁻¹ := inv_nonneg.mpr (zero_lt_one.trans hphi1).le
    generalize hv : (e N).1.1 = v
    fin_cases v <;>
      · dsimp [zeroGoldenCoboundary]
        simp only [abs_zero, zero_le_one, abs_one, le_refl, abs_neg, abs_of_nonneg hinv0, hinv1]
  have hrem_zero :
      Tendsto (fun N : ℕ ↦ zeroGoldenCoboundary (e N).1.1 / Real.goldenRatio ^ N)
        atTop (nhds 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero (fun N ↦ norm_nonneg _) (fun N ↦ ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (zero_lt_one.trans hphi1).le)
        (inv_lt_one_of_one_lt₀ hphi1))
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos (zero_lt_one.trans hphi1) N),
      div_eq_mul_inv, ← inv_pow]
    exact mul_le_of_le_one_left
      (pow_nonneg (inv_nonneg.mpr (zero_lt_one.trans hphi1).le) N) (hbound N)
  have htend_rhs :
      Tendsto (fun N : ℕ ↦
          zeroGoldenCoboundary (e 0).1.1 -
            zeroGoldenCoboundary (e N).1.1 / Real.goldenRatio ^ N)
        atTop (nhds (zeroGoldenCoboundary (e 0).1.1 - 0)) :=
    tendsto_const_nhds.sub hrem_zero
  rw [sub_zero] at htend_rhs
  exact tendsto_nhds_unique htend_sum (htend_rhs.congr fun N ↦ (hpart N).symm)

private def zeroGoldenWords : Fin 5 → Finset (List ℤ)
  | 0 => {[0], [-1, 1, 1], [1, -1, -1]}
  | 1 => {[1, 1, 0], [1, 1, 1], [1, 1, -1, 1]}
  | 2 => {[-1, -1, 0], [-1, -1, -1], [-1, -1, 1, -1]}
  | 3 => {[1, 0], [1, -1, 1], [1, 1, -1, -1]}
  | 4 => {[-1, 0], [-1, 1, -1], [-1, -1, 1, 1]}

private theorem mem_oneSidedCylinder_of_prefix {V : Type*} (A : LabeledAutomaton V)
    {w : List ℤ} {x : oneSidedShift A} (h : ∀ i (hi : i < w.length), x.1 i = w[i]) :
    x ∈ oneSidedCylinder A w :=
  (mem_oneSidedCylinder_iff A).mpr h

private theorem zeroGolden_edges_from_0 (e : zeroGoldenSubgraph.edges) (h : e.1.1 = 0) :
    e.1 = (0, 0) ∨ e.1 = (0, 1) ∨ e.1 = (0, 2) := by revert e h; decide

private theorem zeroGolden_edges_from_1 (e : zeroGoldenSubgraph.edges) (h : e.1.1 = 1) :
    e.1 = (1, 3) := by revert e h; decide

private theorem zeroGolden_edges_from_2 (e : zeroGoldenSubgraph.edges) (h : e.1.1 = 2) :
    e.1 = (2, 4) := by revert e h; decide

private theorem zeroGolden_edges_from_3 (e : zeroGoldenSubgraph.edges) (h : e.1.1 = 3) :
    e.1 = (3, 0) := by revert e h; decide

private theorem zeroGolden_edges_from_4 (e : zeroGoldenSubgraph.edges) (h : e.1.1 = 4) :
    e.1 = (4, 0) := by revert e h; decide

private theorem mem_cyl1 {x : oneSidedShift zeroGoldenSubgraph} {a : ℤ} (h0 : x.1 0 = a) :
    x ∈ oneSidedCylinder zeroGoldenSubgraph [a] :=
  mem_oneSidedCylinder_of_prefix _ fun i hi ↦ by
    simp only [List.length_cons, List.length_nil] at hi; interval_cases i; exact h0

private theorem mem_cyl2 {x : oneSidedShift zeroGoldenSubgraph} {a b : ℤ}
    (h0 : x.1 0 = a) (h1 : x.1 1 = b) : x ∈ oneSidedCylinder zeroGoldenSubgraph [a, b] :=
  mem_oneSidedCylinder_of_prefix _ fun i hi ↦ by
    simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> assumption

private theorem mem_cyl3 {x : oneSidedShift zeroGoldenSubgraph} {a b c : ℤ}
    (h0 : x.1 0 = a) (h1 : x.1 1 = b) (h2 : x.1 2 = c) :
    x ∈ oneSidedCylinder zeroGoldenSubgraph [a, b, c] :=
  mem_oneSidedCylinder_of_prefix _ fun i hi ↦ by
    simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> assumption

private theorem mem_cyl4 {x : oneSidedShift zeroGoldenSubgraph} {a b c d : ℤ}
    (h0 : x.1 0 = a) (h1 : x.1 1 = b) (h2 : x.1 2 = c) (h3 : x.1 3 = d) :
    x ∈ oneSidedCylinder zeroGoldenSubgraph [a, b, c, d] :=
  mem_oneSidedCylinder_of_prefix _ fun i hi ↦ by
    simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> assumption

private theorem zeroGolden_exists_cylinder (x : oneSidedShift zeroGoldenSubgraph) :
    ∃ i : Fin 5,
      (∃ w ∈ zeroGoldenWords i, x ∈ oneSidedCylinder zeroGoldenSubgraph w) ∧
        phiPlus zeroGoldenSubgraph Real.goldenRatio x = zeroGoldenCoboundary i := by
  obtain ⟨e, hchain, hlbl⟩ := (mem_oneSidedShift_iff zeroGoldenSubgraph).mp x.2
  have hphi := phiPlus_eq_zeroGoldenCoboundary x e hchain hlbl
  have hlbl_eq : ∀ k : ℕ,
      (zeroGoldenSubgraph.label (e k) : ℤ) = zeroGoldenSubgraphLabel (e k).1 := fun _ ↦ rfl
  have h012 : ∀ (k : ℕ), (e k).1.1 = 0 →
      (x.1 k = 0 ∧ (e (k + 1)).1.1 = 0) ∨
      (x.1 k = -1 ∧ x.1 (k + 1) = 1 ∧ x.1 (k + 2) = 1 ∧ (e (k + 3)).1.1 = 0) ∨
      (x.1 k = 1 ∧ x.1 (k + 1) = -1 ∧ x.1 (k + 2) = -1 ∧ (e (k + 3)).1.1 = 0) := by
    intro k hk
    rcases zeroGolden_edges_from_0 (e k) hk with h00 | h01 | h02
    · left
      exact ⟨by rw [hlbl k, hlbl_eq, h00]; rfl, by rw [← hchain k, h00]⟩
    · right; left
      have h13 := zeroGolden_edges_from_1 (e (k + 1)) (by rw [← hchain k, h01])
      have h30 := zeroGolden_edges_from_3 (e (k + 2)) (by rw [← hchain (k + 1), h13])
      refine ⟨by rw [hlbl k, hlbl_eq, h01]; rfl, by rw [hlbl (k + 1), hlbl_eq, h13]; rfl,
        by rw [hlbl (k + 2), hlbl_eq, h30]; rfl, by rw [← hchain (k + 2), h30]⟩
    · right; right
      have h24 := zeroGolden_edges_from_2 (e (k + 1)) (by rw [← hchain k, h02])
      have h40 := zeroGolden_edges_from_4 (e (k + 2)) (by rw [← hchain (k + 1), h24])
      refine ⟨by rw [hlbl k, hlbl_eq, h02]; rfl, by rw [hlbl (k + 1), hlbl_eq, h24]; rfl,
        by rw [hlbl (k + 2), hlbl_eq, h40]; rfl, by rw [← hchain (k + 2), h40]⟩
  generalize hv : (e 0).1.1 = v at hphi ⊢
  fin_cases v
  · refine ⟨0, ?_, hphi⟩
    rcases h012 0 hv with ⟨hx0, _⟩ | ⟨hx0, hx1, hx2, _⟩ | ⟨hx0, hx1, hx2, _⟩
    · exact ⟨[0], by simp [zeroGoldenWords], mem_cyl1 hx0⟩
    · exact ⟨[-1, 1, 1], by simp [zeroGoldenWords], mem_cyl3 hx0 hx1 hx2⟩
    · exact ⟨[1, -1, -1], by simp [zeroGoldenWords], mem_cyl3 hx0 hx1 hx2⟩
  · refine ⟨1, ?_, hphi⟩
    have h13 := zeroGolden_edges_from_1 (e 0) hv
    have h30 := zeroGolden_edges_from_3 (e 1) (by rw [← hchain 0, h13])
    have hx0 : x.1 0 = 1 := by rw [hlbl 0, hlbl_eq, h13]; rfl
    have hx1 : x.1 1 = 1 := by rw [hlbl 1, hlbl_eq, h30]; rfl
    rcases zeroGolden_edges_from_0 (e 2) (by rw [← hchain 1, h30]) with h20 | h21 | h22
    · exact ⟨[1, 1, 0], by simp [zeroGoldenWords],
        mem_cyl3 hx0 hx1 (by rw [hlbl 2, hlbl_eq, h20]; rfl)⟩
    · have h31 := zeroGolden_edges_from_1 (e 3) (by rw [← hchain 2, h21])
      exact ⟨[1, 1, -1, 1], by simp [zeroGoldenWords],
        mem_cyl4 hx0 hx1 (by rw [hlbl 2, hlbl_eq, h21]; rfl) (by rw [hlbl 3, hlbl_eq, h31]; rfl)⟩
    · exact ⟨[1, 1, 1], by simp [zeroGoldenWords],
        mem_cyl3 hx0 hx1 (by rw [hlbl 2, hlbl_eq, h22]; rfl)⟩
  · refine ⟨2, ?_, hphi⟩
    have h24 := zeroGolden_edges_from_2 (e 0) hv
    have h40 := zeroGolden_edges_from_4 (e 1) (by rw [← hchain 0, h24])
    have hx0 : x.1 0 = -1 := by rw [hlbl 0, hlbl_eq, h24]; rfl
    have hx1 : x.1 1 = -1 := by rw [hlbl 1, hlbl_eq, h40]; rfl
    rcases zeroGolden_edges_from_0 (e 2) (by rw [← hchain 1, h40]) with h20 | h21 | h22
    · exact ⟨[-1, -1, 0], by simp [zeroGoldenWords],
        mem_cyl3 hx0 hx1 (by rw [hlbl 2, hlbl_eq, h20]; rfl)⟩
    · exact ⟨[-1, -1, -1], by simp [zeroGoldenWords],
        mem_cyl3 hx0 hx1 (by rw [hlbl 2, hlbl_eq, h21]; rfl)⟩
    · have h32 := zeroGolden_edges_from_2 (e 3) (by rw [← hchain 2, h22])
      exact ⟨[-1, -1, 1, -1], by simp [zeroGoldenWords],
        mem_cyl4 hx0 hx1 (by rw [hlbl 2, hlbl_eq, h22]; rfl) (by rw [hlbl 3, hlbl_eq, h32]; rfl)⟩
  · refine ⟨3, ?_, hphi⟩
    have h30 := zeroGolden_edges_from_3 (e 0) hv
    have hx0 : x.1 0 = 1 := by rw [hlbl 0, hlbl_eq, h30]; rfl
    rcases h012 1 (by rw [← hchain 0, h30]) with ⟨hx1, _⟩ | ⟨hx1, hx2, _, _⟩ | ⟨hx1, hx2, hx3, _⟩
    · exact ⟨[1, 0], by simp [zeroGoldenWords], mem_cyl2 hx0 hx1⟩
    · exact ⟨[1, -1, 1], by simp [zeroGoldenWords], mem_cyl3 hx0 hx1 hx2⟩
    · exact ⟨[1, 1, -1, -1], by simp [zeroGoldenWords], mem_cyl4 hx0 hx1 hx2 hx3⟩
  · refine ⟨4, ?_, hphi⟩
    have h40 := zeroGolden_edges_from_4 (e 0) hv
    have hx0 : x.1 0 = -1 := by rw [hlbl 0, hlbl_eq, h40]; rfl
    rcases h012 1 (by rw [← hchain 0, h40]) with ⟨hx1, _⟩ | ⟨hx1, hx2, hx3, _⟩ | ⟨hx1, hx2, _, _⟩
    · exact ⟨[-1, 0], by simp [zeroGoldenWords], mem_cyl2 hx0 hx1⟩
    · exact ⟨[-1, -1, 1, 1], by simp [zeroGoldenWords], mem_cyl4 hx0 hx1 hx2 hx3⟩
    · exact ⟨[-1, 1, -1], by simp [zeroGoldenWords], mem_cyl3 hx0 hx1 hx2⟩

private def wordsPrefixIncompatible (w₁ w₂ : List ℤ) : Bool :=
  (List.range (min w₁.length w₂.length)).any fun k ↦ decide (w₁[k]! ≠ w₂[k]!)

private theorem zeroGoldenWords_incompatible :
    ∀ (i₁ i₂ : Fin 5), ∀ w₁ ∈ zeroGoldenWords i₁, ∀ w₂ ∈ zeroGoldenWords i₂,
      w₁ ≠ w₂ → wordsPrefixIncompatible w₁ w₂ = true := by
  decide

private theorem zeroGoldenWords_disjoint_distinct_groups :
    ∀ (i₁ i₂ : Fin 5), i₁ ≠ i₂ →
      ∀ w₁ ∈ zeroGoldenWords i₁, ∀ w₂ ∈ zeroGoldenWords i₂, w₁ ≠ w₂ := by
  decide

private theorem disjoint_oneSidedCylinder_of_incompatible {V : Type*} (A : LabeledAutomaton V)
    {w₁ w₂ : List ℤ} (h : wordsPrefixIncompatible w₁ w₂ = true) :
    Disjoint (oneSidedCylinder A w₁) (oneSidedCylinder A w₂) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  rw [wordsPrefixIncompatible, List.any_eq_true] at h
  rcases h with ⟨k, hk_mem, hk_ne⟩
  rw [List.mem_range, lt_min_iff] at hk_mem
  rw [decide_eq_true_eq] at hk_ne
  have h1 := (mem_oneSidedCylinder_iff A).mp hx₁ k hk_mem.1
  have h2 := (mem_oneSidedCylinder_iff A).mp hx₂ k hk_mem.2
  have heq1 : w₁[k]! = w₁[k]'(hk_mem.1) := getElem!_pos w₁ k hk_mem.1
  have heq2 : w₂[k]! = w₂[k]'(hk_mem.2) := getElem!_pos w₂ k hk_mem.2
  exact hk_ne (by rw [heq1, heq2, ← h1, ← h2])

private theorem zeroGoldenCoboundary_injective : Function.Injective zeroGoldenCoboundary := by
  have hphi1 : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have hinv_pos : 0 < Real.goldenRatio⁻¹ := inv_pos.mpr (zero_lt_one.trans hphi1)
  have hinv_lt : Real.goldenRatio⁻¹ < 1 := inv_lt_one_of_one_lt₀ hphi1
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp only [zeroGoldenCoboundary] at hij <;>
    first | rfl | linarith [hinv_pos, hinv_lt]

private theorem preimage_phiPlus_zeroGoldenSubgraph (i : Fin 5) :
    (phiPlus zeroGoldenSubgraph Real.goldenRatio) ⁻¹' {zeroGoldenCoboundary i} =
      ⋃ w ∈ zeroGoldenWords i, oneSidedCylinder zeroGoldenSubgraph w := by
  ext x
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, exists_prop]
  obtain ⟨j, ⟨w₀, hw₀, hxw₀⟩, hj_eq⟩ := zeroGolden_exists_cylinder x
  constructor
  · intro hphi_eq
    have hij : j = i := zeroGoldenCoboundary_injective (hj_eq.symm.trans hphi_eq)
    subst hij
    exact ⟨w₀, hw₀, hxw₀⟩
  · rintro ⟨w, hw, hxw⟩
    by_contra hne
    have hij : j ≠ i := fun h ↦ hne (h ▸ hj_eq)
    have hw_ne : w₀ ≠ w := zeroGoldenWords_disjoint_distinct_groups j i hij w₀ hw₀ w hw
    exact Set.disjoint_left.mp
      (disjoint_oneSidedCylinder_of_incompatible zeroGoldenSubgraph
        (zeroGoldenWords_incompatible j i w₀ hw₀ w hw hw_ne))
      hxw₀ hxw

private def zeroGoldenWitnessSeq (i : Fin 5) (k : ℕ) : zeroGoldenSubgraph.edges :=
  match i, k with
  | 0, _ => ⟨(0, 0), by rw [zeroGoldenSubgraph_edges]; decide⟩
  | 1, 0 => ⟨(1, 3), by rw [zeroGoldenSubgraph_edges]; decide⟩
  | 1, 1 => ⟨(3, 0), by rw [zeroGoldenSubgraph_edges]; decide⟩
  | 1, _ => ⟨(0, 0), by rw [zeroGoldenSubgraph_edges]; decide⟩
  | 2, 0 => ⟨(2, 4), by rw [zeroGoldenSubgraph_edges]; decide⟩
  | 2, 1 => ⟨(4, 0), by rw [zeroGoldenSubgraph_edges]; decide⟩
  | 2, _ => ⟨(0, 0), by rw [zeroGoldenSubgraph_edges]; decide⟩
  | 3, 0 => ⟨(3, 0), by rw [zeroGoldenSubgraph_edges]; decide⟩
  | 3, _ => ⟨(0, 0), by rw [zeroGoldenSubgraph_edges]; decide⟩
  | 4, 0 => ⟨(4, 0), by rw [zeroGoldenSubgraph_edges]; decide⟩
  | 4, _ => ⟨(0, 0), by rw [zeroGoldenSubgraph_edges]; decide⟩

private def zeroGoldenWitnessWord : Fin 5 → List ℤ
  | 0 => [0]
  | 1 => [1, 1, 0]
  | 2 => [-1, -1, 0]
  | 3 => [1, 0]
  | 4 => [-1, 0]

private theorem zeroGoldenWitnessWord_mem (i : Fin 5) :
    zeroGoldenWitnessWord i ∈ zeroGoldenWords i := by
  fin_cases i <;> decide

private theorem zeroGoldenWitnessSeq_chain (i : Fin 5) (k : ℕ) :
    (zeroGoldenWitnessSeq i k).1.2 = (zeroGoldenWitnessSeq i (k + 1)).1.1 := by
  fin_cases i <;> rcases k with _ | _ | k <;> rfl

/-- The exact image of `phiPlus zeroGoldenSubgraph Real.goldenRatio` is
`{0, 1, -1, Real.goldenRatio⁻¹, -Real.goldenRatio⁻¹}`. -/
theorem range_phiPlus_zeroGoldenSubgraph :
    Set.range (phiPlus zeroGoldenSubgraph Real.goldenRatio) =
      {0, 1, -1, Real.goldenRatio⁻¹, -Real.goldenRatio⁻¹} := by
  ext y
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨i, _, hi⟩ := zeroGolden_exists_cylinder x
    fin_cases i <;> simp [zeroGoldenCoboundary] at hi <;> simp [hi]
  · intro hy
    have hex : ∀ i : Fin 5,
        ∃ x, phiPlus zeroGoldenSubgraph Real.goldenRatio x = zeroGoldenCoboundary i := by
      intro i
      let x : oneSidedShift zeroGoldenSubgraph :=
        ⟨fun k ↦ (zeroGoldenSubgraph.label (zeroGoldenWitnessSeq i k) : ℤ),
          (mem_oneSidedShift_iff zeroGoldenSubgraph).mpr
            ⟨zeroGoldenWitnessSeq i, zeroGoldenWitnessSeq_chain i, fun _ ↦ rfl⟩⟩
      have hcyl : x ∈ oneSidedCylinder zeroGoldenSubgraph (zeroGoldenWitnessWord i) :=
        mem_oneSidedCylinder_of_prefix zeroGoldenSubgraph fun k hk ↦ by
          fin_cases i <;>
            simp only [zeroGoldenWitnessWord, List.length_cons, List.length_nil] at hk ⊢ <;>
            · interval_cases k <;> rfl
      have hmem : x ∈ (phiPlus zeroGoldenSubgraph Real.goldenRatio) ⁻¹'
          {zeroGoldenCoboundary i} := by
        rw [preimage_phiPlus_zeroGoldenSubgraph i]
        exact Set.mem_biUnion (zeroGoldenWitnessWord_mem i) hcyl
      exact ⟨x, by simpa using hmem⟩
    rcases hy with rfl | rfl | rfl | rfl | rfl
    · exact hex 0
    · exact hex 1
    · exact hex 2
    · exact hex 3
    · exact hex 4

/-- Both `erdosMeasure` and `initialErdosMeasure` of `zeroGoldenSubgraph` at base
`Real.goldenRatio` are purely atomic measures. -/
theorem isPureAtomicMeasure_erdosMeasure_zeroGoldenSubgraph :
    IsPureAtomicMeasure (erdosMeasure zeroGoldenSubgraph Real.goldenRatio) ∧
      IsPureAtomicMeasure (initialErdosMeasure zeroGoldenSubgraph Real.goldenRatio) := by
  have hfin : (Set.range (phiPlus zeroGoldenSubgraph Real.goldenRatio)).Finite := by
    rw [range_phiPlus_zeroGoldenSubgraph]
    simp
  have hpure := purity_and_atom_bound_erdosMeasure zeroGoldenSubgraph
    isPrimitive_zeroGoldenSubgraph ⟨0, by simp⟩ TauCeti.isPisot_goldenRatio
  have h1 : IsPureAtomicMeasure (erdosMeasure zeroGoldenSubgraph Real.goldenRatio) := by
    rcases range_phiPlus_finite_or_perfect_and_erdosMeasure zeroGoldenSubgraph
        isPrimitive_zeroGoldenSubgraph TauCeti.isPisot_goldenRatio with
      ⟨_, hat⟩ | ⟨_, hunc, _⟩
    · exact hat
    · exact absurd hfin.countable hunc
  have _ : IsProbabilityMeasure (initialErdosMeasure zeroGoldenSubgraph Real.goldenRatio) :=
    isProbabilityMeasure_initialErdosMeasure zeroGoldenSubgraph
      isPrimitive_zeroGoldenSubgraph.isIrreducible ⟨0, by simp⟩ Real.one_lt_goldenRatio
  have h2 : IsPureAtomicMeasure (initialErdosMeasure zeroGoldenSubgraph Real.goldenRatio) := by
    refine hpure.2.1.isPureAtomicMeasure_of_exists_atom ?_
    have hsub : {x : ℝ | initialErdosMeasure zeroGoldenSubgraph Real.goldenRatio {x} ≠ 0} ⊆
        Set.range (phiPlus zeroGoldenSubgraph Real.goldenRatio) := fun x hx ↦ by
      by_contra hnot
      have h0 : erdosMeasure zeroGoldenSubgraph Real.goldenRatio {x} = 0 := by
        rw [erdosMeasure_def, Measure.map_apply (measurable_phiPlus _ Real.one_lt_goldenRatio)
          (measurableSet_singleton x)]
        have hemp : (phiPlus zeroGoldenSubgraph Real.goldenRatio) ⁻¹' {x} = ∅ := by
          ext z
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
          intro h
          exact hnot ⟨z, h⟩
        simp [hemp]
      exact hx (absolutelyContinuous_initialErdosMeasure_erdosMeasure zeroGoldenSubgraph
        isPrimitive_zeroGoldenSubgraph.isIrreducible ⟨0, by simp⟩ Real.one_lt_goldenRatio h0)
    by_contra! hall
    have _ : NullSingletonClass (initialErdosMeasure zeroGoldenSubgraph Real.goldenRatio) :=
      ⟨fun x ↦ hall x⟩
    have hcount :
        initialErdosMeasure zeroGoldenSubgraph Real.goldenRatio
          (Set.range (phiPlus zeroGoldenSubgraph Real.goldenRatio)) = 0 :=
      hfin.countable.measure_zero _
    have hcompl :
        initialErdosMeasure zeroGoldenSubgraph Real.goldenRatio
          (Set.range (phiPlus zeroGoldenSubgraph Real.goldenRatio))ᶜ = 0 :=
      absolutelyContinuous_initialErdosMeasure_erdosMeasure zeroGoldenSubgraph
        isPrimitive_zeroGoldenSubgraph.isIrreducible ⟨0, by simp⟩ Real.one_lt_goldenRatio (by
          have hr1 := erdosMeasure_range_phiPlus_eq_one zeroGoldenSubgraph
            isPrimitive_zeroGoldenSubgraph.isIrreducible Real.one_lt_goldenRatio
          have _ := isProbabilityMeasure_erdosMeasure zeroGoldenSubgraph
            isPrimitive_zeroGoldenSubgraph.isIrreducible Real.one_lt_goldenRatio
          rw [measure_compl (isCompact_range_phiPlus zeroGoldenSubgraph
            Real.one_lt_goldenRatio).isClosed.measurableSet (measure_ne_top _ _),
            measure_univ, hr1, tsub_self])
    have huniv : initialErdosMeasure zeroGoldenSubgraph Real.goldenRatio Set.univ = 0 := by
      rw [← Set.union_compl_self (Set.range (phiPlus zeroGoldenSubgraph Real.goldenRatio))]
      exact le_antisymm ((measure_union_le _ _).trans (by rw [hcount, hcompl, add_zero])) bot_le
    rw [measure_univ] at huniv
    exact one_ne_zero huniv
  exact ⟨h1, h2⟩

private theorem inclInitial_preimage_oneSidedCylinder {V : Type*} (A : LabeledAutomaton V)
    (w : List ℤ) :
    (inclInitial A) ⁻¹' (oneSidedCylinder A w) = initialCylinder A w := by
  ext x
  rw [Set.mem_preimage, mem_oneSidedCylinder_iff, mem_initialCylinder_iff]
  simp_rw [coe_inclInitial_apply]

private theorem preimage_phiInitial_zeroGoldenSubgraph (i : Fin 5) :
    (phiInitial zeroGoldenSubgraph Real.goldenRatio) ⁻¹' {zeroGoldenCoboundary i} =
      ⋃ w ∈ zeroGoldenWords i, initialCylinder zeroGoldenSubgraph w := by
  rw [phiInitial_eq_phiPlus_comp_inclInitial, Set.preimage_comp,
    preimage_phiPlus_zeroGoldenSubgraph, Set.preimage_iUnion₂]
  refine Set.iUnion₂_congr fun w _ ↦ inclInitial_preimage_oneSidedCylinder _ w

private theorem zeroGolden_wordMatrix_eval (w : List ℤ) (a b : Fin 5) :
    wordMatrix zeroGoldenSubgraph w a b =
      match w with
      | [] => if a = b then 1 else 0
      | c :: cs =>
        ∑ m : Fin 5,
          (if (a, m) ∈ zeroGoldenSubgraphEdges ∧ zeroGoldenSubgraphLabel (a, m) = c
            then 1 else 0) * wordMatrix zeroGoldenSubgraph cs m b := by
  cases w with
  | nil => simp [wordMatrix_nil, Matrix.one_apply]
  | cons c cs =>
    rw [wordMatrix_cons, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    congr 1
    rw [letterMatrix_apply]
    by_cases h1 : (a, m) ∈ zeroGoldenSubgraph.edges
    · have h1' : (a, m) ∈ zeroGoldenSubgraphEdges := h1
      by_cases h2 : zeroGoldenSubgraphLabel (a, m) = c
      · have h2' : (zeroGoldenSubgraph.label ⟨(a, m), h1⟩ : ℤ) = c := h2
        simp [h1, h1', h2, h2']
      · have h2' : (zeroGoldenSubgraph.label ⟨(a, m), h1⟩ : ℤ) ≠ c := h2
        simp [h1, h1', h2, h2']
    · have h1' : (a, m) ∉ zeroGoldenSubgraphEdges := h1
      simp [h1, h1']

private theorem sum_disjoint_finset_cylinders {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {ι : Type*} (s : Finset ι) (f : ι → Set Ω) (hf_m : ∀ w ∈ s, MeasurableSet (f w))
    (hf_d : (s : Set ι).PairwiseDisjoint f) :
    μ (⋃ w ∈ s, f w) = ∑ w ∈ s, μ (f w) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hdisj : Disjoint (f a) (⋃ w ∈ t, f w) := by
      rw [Set.disjoint_iUnion₂_right]
      intro w hw
      exact hf_d (Finset.mem_coe.mpr (Finset.mem_insert_self a t))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hw))
        (fun h ↦ ha (h ▸ hw))
    have hmU : MeasurableSet (⋃ w ∈ t, f w) :=
      Finset.measurableSet_biUnion t fun w hw ↦ hf_m w (Finset.mem_insert_of_mem hw)
    rw [measure_union hdisj hmU,
      ih (fun w hw ↦ hf_m w (Finset.mem_insert_of_mem hw))
        (hf_d.subset (by simp))]

private theorem wordMatrixReal_zeroGoldenSubgraph_eval (w : List ℤ) (v : Fin 5 → ℝ) :
    (initialVec zeroGoldenSubgraph ᵥ* wordMatrixReal zeroGoldenSubgraph w) ⬝ᵥ v =
      ∑ a : Fin 5, ∑ b : Fin 5, (wordMatrix zeroGoldenSubgraph w a b : ℝ) * v b := by
  dsimp only [dotProduct, Matrix.vecMul]
  simp_rw [Finset.sum_mul, initialVec_apply, zeroGoldenSubgraph_initial, Finset.mem_univ,
    ite_true, one_mul, wordMatrixReal_apply]
  exact Finset.sum_comm

private theorem zeroGolden_left_wordMatrixReal_eval (u v : Fin 5 → ℝ) (w : List ℤ) :
    (u ᵥ* wordMatrixReal zeroGoldenSubgraph w) ⬝ᵥ v =
      ∑ a : Fin 5, ∑ b : Fin 5, u a * (wordMatrix zeroGoldenSubgraph w a b : ℝ) * v b := by
  dsimp only [dotProduct, Matrix.vecMul]
  simp_rw [Finset.sum_mul, wordMatrixReal_apply]
  exact Finset.sum_comm

private def wordMatRec : List ℤ → Fin 5 → Fin 5 → ℕ
  | [], a, b => if a = b then 1 else 0
  | c :: cs, a, b =>
    ∑ m : Fin 5,
      (if (a, m) ∈ zeroGoldenSubgraphEdges ∧ zeroGoldenSubgraphLabel (a, m) = c then 1 else 0) *
        wordMatRec cs m b

private theorem wordMatrix_zeroGoldenSubgraph_eq_wordMatRec (w : List ℤ) (a b : Fin 5) :
    wordMatrix zeroGoldenSubgraph w a b = wordMatRec w a b := by
  induction w generalizing a b with
  | nil => simp [wordMatRec, wordMatrix_nil, Matrix.one_apply]
  | cons c cs ih =>
    rw [zeroGolden_wordMatrix_eval, wordMatRec]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [ih]

private def wordEndPair : List ℤ → Fin 5 × Fin 5
  | [0] => (0, 0) | [-1, 1, 1] => (0, 0) | [1, -1, -1] => (0, 0)
  | [1, 1, 0] => (1, 0) | [1, 1, 1] => (1, 2) | [1, 1, -1, 1] => (1, 3)
  | [-1, -1, 0] => (2, 0) | [-1, -1, -1] => (2, 1) | [-1, -1, 1, -1] => (2, 4)
  | [1, 0] => (3, 0) | [1, -1, 1] => (3, 3) | [1, 1, -1, -1] => (3, 0)
  | [-1, 0] => (4, 0) | [-1, 1, -1] => (4, 4) | [-1, -1, 1, 1] => (4, 0)
  | _ => (0, 0)

private theorem wordMatRec_eq_ite :
    ∀ i : Fin 5, ∀ w ∈ zeroGoldenWords i, ∀ a b : Fin 5,
      wordMatRec w a b = if (a, b) = wordEndPair w then 1 else 0 := by
  decide

private theorem sum_wordMatRec_eq {i : Fin 5} {w : List ℤ} (hw : w ∈ zeroGoldenWords i)
    (u v : Fin 5 → ℝ) :
    (∑ a : Fin 5, ∑ b : Fin 5, u a * (wordMatRec w a b : ℝ) * v b) =
      u (wordEndPair w).1 * v (wordEndPair w).2 := by
  simp_rw [wordMatRec_eq_ite i w hw]
  rw [← Fintype.sum_prod_type']
  rw [Finset.sum_eq_single (wordEndPair w)]
  · simp
  · intro p _ hp; simp [hp]
  · intro hnot; exact absurd (Finset.mem_univ (wordEndPair w)) hnot

private theorem sum_wordMatRec_ones {i : Fin 5} {w : List ℤ} (hw : w ∈ zeroGoldenWords i)
    (v : Fin 5 → ℝ) :
    (∑ a : Fin 5, ∑ b : Fin 5, (wordMatRec w a b : ℝ) * v b) = v (wordEndPair w).2 := by
  simpa using sum_wordMatRec_eq hw (fun _ ↦ 1) v

private theorem initial_sum_eval {γ : ℝ} (hγ0 : γ ≠ 0) (hγ_cube : γ ^ 3 = γ ^ 2 + 2)
    (i : Fin 5) :
    (∑ w ∈ zeroGoldenWords i,
        γ⁻¹ ^ w.length * (zeroGoldenRightVec γ (wordEndPair w).2 / γ ^ 4)) =
      match i with
      | 0 => γ⁻¹ ^ 2
      | 1 => (γ⁻¹ - γ⁻¹ ^ 2) / 2
      | 2 => (γ⁻¹ - γ⁻¹ ^ 2) / 2
      | 3 => γ⁻¹ ^ 3
      | 4 => γ⁻¹ ^ 3 := by
  fin_cases i <;>
    · dsimp only [zeroGoldenWords]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [wordEndPair, zeroGoldenRightVec, Fin.isValue, Fin.coe_ofNat_eq_mod,
        Nat.zero_mod, Nat.one_mod, Nat.mod_eq_of_lt (by decide : 2 < 5),
        Nat.mod_eq_of_lt (by decide : 3 < 5), Nat.mod_eq_of_lt (by decide : 4 < 5),
        List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd]
      field_simp
      first
        | linear_combination -hγ_cube
        | linear_combination -(γ ^ 3 + 2) * hγ_cube

private theorem initialErdosMeasure_zeroGoldenSubgraph_atom (i : Fin 5) :
    initialErdosMeasure zeroGoldenSubgraph Real.goldenRatio {zeroGoldenCoboundary i} =
      ENNReal.ofReal
        (match i with
        | 0 => (perronEigenvalue zeroGoldenSubgraph)⁻¹ ^ 2
        | 1 => ((perronEigenvalue zeroGoldenSubgraph)⁻¹ -
            (perronEigenvalue zeroGoldenSubgraph)⁻¹ ^ 2) / 2
        | 2 => ((perronEigenvalue zeroGoldenSubgraph)⁻¹ -
            (perronEigenvalue zeroGoldenSubgraph)⁻¹ ^ 2) / 2
        | 3 => (perronEigenvalue zeroGoldenSubgraph)⁻¹ ^ 3
        | 4 => (perronEigenvalue zeroGoldenSubgraph)⁻¹ ^ 3) := by
  let γ := perronEigenvalue zeroGoldenSubgraph
  have hγ1 : 1 < γ := one_lt_perronEigenvalue_zeroGoldenSubgraph
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ1
  have hγ_cube : γ ^ 3 = γ ^ 2 + 2 := perronEigenvalue_zeroGoldenSubgraph_cube
  have hirr := isPrimitive_zeroGoldenSubgraph.isIrreducible
  have hI : zeroGoldenSubgraph.initial.Nonempty := ⟨0, by simp⟩
  let vR := zeroGoldenRightVec γ
  have hvR_pos := zeroGoldenRightVec_pos hγ_pos
  have hvR_eig := transitionMatrixReal_zeroGoldenSubgraph_mulVec hγ_cube
  have hiv_dot : initialVec zeroGoldenSubgraph ⬝ᵥ vR = γ ^ 4 :=
    initialVec_dotProduct_zeroGoldenRightVec hγ_cube
  rw [initialErdosMeasure_def, Measure.map_apply (measurable_phiInitial _ Real.one_lt_goldenRatio)
      (measurableSet_singleton _), preimage_phiInitial_zeroGoldenSubgraph]
  have hdisj : (zeroGoldenWords i : Set (List ℤ)).PairwiseDisjoint
      (initialCylinder zeroGoldenSubgraph) := by
    intro w₁ hw₁ w₂ hw₂ hne
    change Disjoint (initialCylinder zeroGoldenSubgraph w₁) (initialCylinder zeroGoldenSubgraph w₂)
    rw [← inclInitial_preimage_oneSidedCylinder, ← inclInitial_preimage_oneSidedCylinder]
    exact (disjoint_oneSidedCylinder_of_incompatible zeroGoldenSubgraph
      (zeroGoldenWords_incompatible i i w₁ hw₁ w₂ hw₂ hne)).preimage _
  rw [sum_disjoint_finset_cylinders _ _ _ (fun w _ ↦ measurableSet_initialCylinder _ w) hdisj]
  have hcyl : ∀ w : List ℤ,
      initialMeasure zeroGoldenSubgraph (initialCylinder zeroGoldenSubgraph w) =
        ENNReal.ofReal (γ⁻¹ ^ w.length *
          ((initialVec zeroGoldenSubgraph ᵥ* wordMatrixReal zeroGoldenSubgraph w) ⬝ᵥ vR /
            (initialVec zeroGoldenSubgraph ⬝ᵥ vR))) := fun w ↦
    (initialMeasure_initialCylinder zeroGoldenSubgraph hirr hI w).trans <| congrArg ENNReal.ofReal
      (by rw [vecMul_div_dotProduct_eq_of_right_eigenvec zeroGoldenSubgraph hirr hvR_pos hvR_eig])
  simp_rw [hcyl]
  have hnn : ∀ w : List ℤ,
      0 ≤ γ⁻¹ ^ w.length *
        ((initialVec zeroGoldenSubgraph ᵥ* wordMatrixReal zeroGoldenSubgraph w) ⬝ᵥ vR /
          (initialVec zeroGoldenSubgraph ⬝ᵥ vR)) := fun w ↦ by
    refine mul_nonneg (pow_nonneg (inv_nonneg.mpr hγ_pos.le) _)
      (div_nonneg ?_ (dotProduct_nonneg_of_nonneg (fun _ ↦ by simp [initialVec_apply])
        (fun j ↦ (hvR_pos j).le)))
    rw [wordMatrixReal_zeroGoldenSubgraph_eval]
    exact Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦
      mul_nonneg (Nat.cast_nonneg _) (hvR_pos b).le
  rw [← ENNReal.ofReal_sum_of_nonneg fun w _ ↦ hnn w]
  congr 1
  simp_rw [wordMatrixReal_zeroGoldenSubgraph_eval, wordMatrix_zeroGoldenSubgraph_eq_wordMatRec,
    hiv_dot]
  have hsum_eq :
      (∑ w ∈ zeroGoldenWords i,
          γ⁻¹ ^ w.length *
            ((∑ a : Fin 5, ∑ b : Fin 5, (wordMatRec w a b : ℝ) * vR b) / γ ^ 4)) =
        ∑ w ∈ zeroGoldenWords i, γ⁻¹ ^ w.length * (vR (wordEndPair w).2 / γ ^ 4) :=
    Finset.sum_congr rfl fun w hw ↦ by rw [sum_wordMatRec_ones (Finset.mem_coe.mp hw) vR]
  rw [hsum_eq]
  exact initial_sum_eval hγ_pos.ne' hγ_cube i

/-- Exact `initialErdosMeasure` mass of `{0}` for `zeroGoldenSubgraph`: `γ⁻¹ ^ 2`. -/
theorem initialErdosMeasure_zeroGoldenSubgraph_singleton_zero :
    initialErdosMeasure zeroGoldenSubgraph Real.goldenRatio {0} =
      ENNReal.ofReal ((perronEigenvalue zeroGoldenSubgraph)⁻¹ ^ 2) :=
  initialErdosMeasure_zeroGoldenSubgraph_atom 0

/-- Exact `initialErdosMeasure` mass of `{1}` for `zeroGoldenSubgraph`:
`(γ⁻¹ - γ⁻¹ ^ 2) / 2`. -/
theorem initialErdosMeasure_zeroGoldenSubgraph_singleton_one :
    initialErdosMeasure zeroGoldenSubgraph Real.goldenRatio {1} =
      ENNReal.ofReal (((perronEigenvalue zeroGoldenSubgraph)⁻¹ -
        (perronEigenvalue zeroGoldenSubgraph)⁻¹ ^ 2) / 2) :=
  initialErdosMeasure_zeroGoldenSubgraph_atom 1

/-- Exact `initialErdosMeasure` mass of `{-1}` for `zeroGoldenSubgraph`:
`(γ⁻¹ - γ⁻¹ ^ 2) / 2`. -/
theorem initialErdosMeasure_zeroGoldenSubgraph_singleton_neg_one :
    initialErdosMeasure zeroGoldenSubgraph Real.goldenRatio {-1} =
      ENNReal.ofReal (((perronEigenvalue zeroGoldenSubgraph)⁻¹ -
        (perronEigenvalue zeroGoldenSubgraph)⁻¹ ^ 2) / 2) :=
  initialErdosMeasure_zeroGoldenSubgraph_atom 2

/-- Exact `initialErdosMeasure` mass of `{φ⁻¹}` for `zeroGoldenSubgraph`: `γ⁻¹ ^ 3`. -/
theorem initialErdosMeasure_zeroGoldenSubgraph_singleton_inv_goldenRatio :
    initialErdosMeasure zeroGoldenSubgraph Real.goldenRatio {Real.goldenRatio⁻¹} =
      ENNReal.ofReal ((perronEigenvalue zeroGoldenSubgraph)⁻¹ ^ 3) :=
  initialErdosMeasure_zeroGoldenSubgraph_atom 3

/-- Exact `initialErdosMeasure` mass of `{-φ⁻¹}` for `zeroGoldenSubgraph`: `γ⁻¹ ^ 3`. -/
theorem initialErdosMeasure_zeroGoldenSubgraph_singleton_neg_inv_goldenRatio :
    initialErdosMeasure zeroGoldenSubgraph Real.goldenRatio {-Real.goldenRatio⁻¹} =
      ENNReal.ofReal ((perronEigenvalue zeroGoldenSubgraph)⁻¹ ^ 3) :=
  initialErdosMeasure_zeroGoldenSubgraph_atom 4

private theorem erdos_sum_eval {γ : ℝ} (hγ0 : γ ≠ 0) (hden : γ ^ 3 + 4 ≠ 0)
    (hγ_cube : γ ^ 3 = γ ^ 2 + 2) (i : Fin 5) :
    (γ * (γ ^ 3 + 4))⁻¹ *
        ∑ w ∈ zeroGoldenWords i,
          γ⁻¹ ^ w.length *
            (zeroGoldenLeftVec γ (wordEndPair w).1 * zeroGoldenRightVec γ (wordEndPair w).2) =
      match i with | 0 => γ ^ 3 / (γ ^ 3 + 4) | _ => 1 / (γ ^ 3 + 4) := by
  fin_cases i <;>
    · dsimp only [zeroGoldenWords]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [wordEndPair, zeroGoldenRightVec, zeroGoldenLeftVec, Fin.zero_eta, Fin.isValue,
        Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.one_mod, Nat.mod_eq_of_lt (by decide : 2 < 5),
        Nat.mod_eq_of_lt (by decide : 3 < 5), Nat.mod_eq_of_lt (by decide : 4 < 5),
        List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd]
      field_simp
      linear_combination -hγ_cube

private theorem erdosMeasure_zeroGoldenSubgraph_atom (i : Fin 5) :
    erdosMeasure zeroGoldenSubgraph Real.goldenRatio {zeroGoldenCoboundary i} =
      ENNReal.ofReal
        (match i with
        | 0 => perronEigenvalue zeroGoldenSubgraph ^ 3 /
            (perronEigenvalue zeroGoldenSubgraph ^ 3 + 4)
        | _ => 1 / (perronEigenvalue zeroGoldenSubgraph ^ 3 + 4)) := by
  let γ := perronEigenvalue zeroGoldenSubgraph
  have hγ1 : 1 < γ := one_lt_perronEigenvalue_zeroGoldenSubgraph
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ1
  have hγ_cube : γ ^ 3 = γ ^ 2 + 2 := perronEigenvalue_zeroGoldenSubgraph_cube
  have hirr := isPrimitive_zeroGoldenSubgraph.isIrreducible
  let vR := zeroGoldenRightVec γ
  let u₀ := zeroGoldenLeftVec γ
  have hvR_pos := zeroGoldenRightVec_pos hγ_pos
  have hvR_eig := transitionMatrixReal_zeroGoldenSubgraph_mulVec hγ_cube
  have hu_eig := vecMul_transitionMatrixReal_zeroGoldenSubgraph hγ_cube
  let c : ℝ := u₀ ⬝ᵥ vR
  have hc_eq : c = γ * (γ ^ 3 + 4) := zeroGoldenLeftVec_dotProduct_zeroGoldenRightVec
  have hc_pos : 0 < c := by rw [hc_eq]; positivity
  let u : Fin 5 → ℝ := c⁻¹ • u₀
  have hu_eig' : u ᵥ* transitionMatrixReal zeroGoldenSubgraph = γ • u := by
    dsimp [u]; rw [Matrix.smul_vecMul, hu_eig, smul_comm]
  have huv : u ⬝ᵥ vR = 1 := by
    dsimp [u]; rw [smul_dotProduct, smul_eq_mul, inv_mul_cancel₀ hc_pos.ne']
  rw [erdosMeasure_def, Measure.map_apply (measurable_phiPlus _ Real.one_lt_goldenRatio)
      (measurableSet_singleton _), preimage_phiPlus_zeroGoldenSubgraph]
  have hdisj : (zeroGoldenWords i : Set (List ℤ)).PairwiseDisjoint
      (oneSidedCylinder zeroGoldenSubgraph) := fun w₁ hw₁ w₂ hw₂ hne ↦
    disjoint_oneSidedCylinder_of_incompatible zeroGoldenSubgraph
      (zeroGoldenWords_incompatible i i w₁ hw₁ w₂ hw₂ hne)
  rw [sum_disjoint_finset_cylinders _ _ _ (fun w _ ↦ measurableSet_oneSidedCylinder _ w) hdisj]
  have hcyl : ∀ w : List ℤ,
      parryMeasure zeroGoldenSubgraph (oneSidedCylinder zeroGoldenSubgraph w) =
        ENNReal.ofReal (γ⁻¹ ^ w.length *
          (c⁻¹ * ((u₀ ᵥ* wordMatrixReal zeroGoldenSubgraph w) ⬝ᵥ vR))) := fun w ↦ by
    rw [parryMeasure_oneSidedCylinder zeroGoldenSubgraph hirr w,
      ← vecMul_dotProduct_eq_of_perron_pair zeroGoldenSubgraph hirr hvR_pos hvR_eig hu_eig' huv]
    dsimp [u]; rw [Matrix.smul_vecMul, smul_dotProduct, smul_eq_mul]
  simp_rw [hcyl]
  have hu₀_nn : ∀ a : Fin 5, 0 ≤ u₀ a := fun a ↦ by
    fin_cases a <;> simp only [u₀, zeroGoldenLeftVec] <;> positivity
  have hnn : ∀ w : List ℤ,
      0 ≤ γ⁻¹ ^ w.length * (c⁻¹ * ((u₀ ᵥ* wordMatrixReal zeroGoldenSubgraph w) ⬝ᵥ vR)) :=
    fun w ↦ by
      refine mul_nonneg (pow_nonneg (inv_nonneg.mpr hγ_pos.le) _)
        (mul_nonneg (inv_nonneg.mpr hc_pos.le) ?_)
      rw [zeroGolden_left_wordMatrixReal_eval]
      exact Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦
        mul_nonneg (mul_nonneg (hu₀_nn a) (Nat.cast_nonneg _)) (hvR_pos b).le
  rw [← ENNReal.ofReal_sum_of_nonneg fun w _ ↦ hnn w]
  congr 1
  simp_rw [zeroGolden_left_wordMatrixReal_eval, wordMatrix_zeroGoldenSubgraph_eq_wordMatRec, hc_eq]
  have hsum_eq :
      (∑ w ∈ zeroGoldenWords i,
          γ⁻¹ ^ w.length *
            ((γ * (γ ^ 3 + 4))⁻¹ *
              ∑ a : Fin 5, ∑ b : Fin 5, u₀ a * (wordMatRec w a b : ℝ) * vR b)) =
        (γ * (γ ^ 3 + 4))⁻¹ *
          ∑ w ∈ zeroGoldenWords i,
            γ⁻¹ ^ w.length * (u₀ (wordEndPair w).1 * vR (wordEndPair w).2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun w hw ↦ by
      rw [sum_wordMatRec_eq (Finset.mem_coe.mp hw) u₀ vR]; ring
  rw [hsum_eq]
  exact erdos_sum_eval hγ_pos.ne' (by positivity) hγ_cube i

/-- Exact `erdosMeasure` mass of `{0}` for `zeroGoldenSubgraph`: `γ^3 / (γ^3 + 4)`. -/
theorem erdosMeasure_zeroGoldenSubgraph_singleton_zero :
    erdosMeasure zeroGoldenSubgraph Real.goldenRatio {0} =
      ENNReal.ofReal (perronEigenvalue zeroGoldenSubgraph ^ 3 /
        (perronEigenvalue zeroGoldenSubgraph ^ 3 + 4)) :=
  erdosMeasure_zeroGoldenSubgraph_atom 0

/-- Exact `erdosMeasure` mass of `{1}` for `zeroGoldenSubgraph`: `1 / (γ^3 + 4)`. -/
theorem erdosMeasure_zeroGoldenSubgraph_singleton_one :
    erdosMeasure zeroGoldenSubgraph Real.goldenRatio {1} =
      ENNReal.ofReal (1 / (perronEigenvalue zeroGoldenSubgraph ^ 3 + 4)) :=
  erdosMeasure_zeroGoldenSubgraph_atom 1

/-- Exact `erdosMeasure` mass of `{-1}` for `zeroGoldenSubgraph`: `1 / (γ^3 + 4)`. -/
theorem erdosMeasure_zeroGoldenSubgraph_singleton_neg_one :
    erdosMeasure zeroGoldenSubgraph Real.goldenRatio {-1} =
      ENNReal.ofReal (1 / (perronEigenvalue zeroGoldenSubgraph ^ 3 + 4)) :=
  erdosMeasure_zeroGoldenSubgraph_atom 2

/-- Exact `erdosMeasure` mass of `{φ⁻¹}` for `zeroGoldenSubgraph`: `1 / (γ^3 + 4)`. -/
theorem erdosMeasure_zeroGoldenSubgraph_singleton_inv_goldenRatio :
    erdosMeasure zeroGoldenSubgraph Real.goldenRatio {Real.goldenRatio⁻¹} =
      ENNReal.ofReal (1 / (perronEigenvalue zeroGoldenSubgraph ^ 3 + 4)) :=
  erdosMeasure_zeroGoldenSubgraph_atom 3

/-- Exact `erdosMeasure` mass of `{-φ⁻¹}` for `zeroGoldenSubgraph`: `1 / (γ^3 + 4)`. -/
theorem erdosMeasure_zeroGoldenSubgraph_singleton_neg_inv_goldenRatio :
    erdosMeasure zeroGoldenSubgraph Real.goldenRatio {-Real.goldenRatio⁻¹} =
      ENNReal.ofReal (1 / (perronEigenvalue zeroGoldenSubgraph ^ 3 + 4)) :=
  erdosMeasure_zeroGoldenSubgraph_atom 4

/-- Erratum to Example 1: for `zeroGoldenSubgraph`, the stationary Erdős measure `erdosMeasure`
assigns `γ³ / (γ³ + 4)` to `{0}`, which is strictly not equal to `γ⁻²` (the mass assigned by
`initialErdosMeasure`). -/
theorem erdosMeasure_zeroGoldenSubgraph_singleton_zero_ne :
    erdosMeasure zeroGoldenSubgraph Real.goldenRatio {0} ≠
      ENNReal.ofReal ((perronEigenvalue zeroGoldenSubgraph)⁻¹ ^ 2) := by
  let γ := perronEigenvalue zeroGoldenSubgraph
  have hγ1 : 1 < γ := one_lt_perronEigenvalue_zeroGoldenSubgraph
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ1
  have hγ_cube : γ ^ 3 = γ ^ 2 + 2 := perronEigenvalue_zeroGoldenSubgraph_cube
  rw [erdosMeasure_zeroGoldenSubgraph_singleton_zero]
  intro heq
  have hreal : γ ^ 3 / (γ ^ 3 + 4) = γ⁻¹ ^ 2 :=
    (ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)).mp heq
  have hγ_ne : γ ≠ 0 := hγ_pos.ne'
  have hden : γ ^ 3 + 4 ≠ 0 := by positivity
  have hpoly : γ ^ 5 - γ ^ 3 - 4 = 0 := by field_simp at hreal; linarith
  have hfac : γ ^ 5 - γ ^ 3 - 4 = (γ ^ 3 - γ ^ 2 - 2) * (γ ^ 2 + γ) +
      2 * (γ - 1) * (γ + 2) := by ring
  rw [hfac, show γ ^ 3 - γ ^ 2 - 2 = 0 by linarith, zero_mul, zero_add] at hpoly
  nlinarith

/-- Erratum to Example 1: for any irreducible automaton `A` over `{-1, 0, 1}` whose valuation map
`phiPlus A φ` has exact range `{0, 1, -1, φ⁻¹, -φ⁻¹}`, shift invariance of `parryMeasure A` forces
`erdosMeasure A φ {1} = erdosMeasure A φ {φ⁻¹}` (so no irreducible automaton over `{-1, 0, 1}` with
this five-point range can realize unequal `ν({1}) ≠ ν({φ⁻¹})` probabilities). -/
theorem forall_erdosMeasure_phi_atom_ratios_impossibility
    {V : Type*} [Fintype V] [Nonempty V] (A : LabeledAutomaton V)
    (hirr : (transitionMatrixReal A).IsIrreducible)
    (halph : A.alphabet ⊆ ({-1, 0, 1} : Finset ℤ))
    (hrange : Set.range (phiPlus A Real.goldenRatio) =
      {0, 1, -1, Real.goldenRatio⁻¹, -Real.goldenRatio⁻¹}) :
    erdosMeasure A Real.goldenRatio {1} =
      erdosMeasure A Real.goldenRatio {Real.goldenRatio⁻¹} := by
  let φ := Real.goldenRatio
  have hphi1 : 1 < φ := Real.one_lt_goldenRatio
  have hphi_lt : φ < 2 := Real.goldenRatio_lt_two
  have hphi_sq : φ ^ 2 = φ + 1 := Real.goldenRatio_sq
  have hphi_pos : 0 < φ := zero_lt_one.trans hphi1
  have hinv_eq : φ⁻¹ = φ - 1 := by
    have hmul : φ * φ⁻¹ = 1 := mul_inv_cancel₀ hphi_pos.ne'
    nlinarith
  have h2phi : 3 < 2 * φ := by nlinarith
  have hpre : (phiPlus A φ) ⁻¹' {1} =
      (shiftPlus A) ⁻¹' ((phiPlus A φ) ⁻¹' {φ⁻¹}) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    have hx0_mem : x.1 0 ∈ ({-1, 0, 1} : Finset ℤ) :=
      halph (mem_alphabet_of_mem_oneSidedShift A x.2 0)
    have hsh := phiPlus_shiftPlus A hphi1 x
    have hmem_sh : phiPlus A φ (shiftPlus A x) ∈ ({0, 1, -1, φ⁻¹, -φ⁻¹} : Set ℝ) := by
      rw [← hrange]; exact ⟨shiftPlus A x, rfl⟩
    have hmem_x : phiPlus A φ x ∈ ({0, 1, -1, φ⁻¹, -φ⁻¹} : Set ℝ) := by
      rw [← hrange]; exact ⟨x, rfl⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx0_mem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem_sh hmem_x
    constructor
    · intro hx1
      rw [hx1, mul_one] at hsh
      rcases hx0_mem with h0 | h0 | h0
      · exfalso; rw [h0] at hsh; push_cast at hsh; rw [hsh] at hmem_sh
        rcases hmem_sh with h | h | h | h | h <;> linarith [hinv_eq]
      · exfalso; rw [h0] at hsh; push_cast at hsh; rw [hsh] at hmem_sh
        rcases hmem_sh with h | h | h | h | h <;> linarith [hinv_eq]
      · rw [h0] at hsh; push_cast at hsh; linarith [hinv_eq]
    · intro hsh1
      rw [hsh1] at hsh
      rcases hx0_mem with h0 | h0 | h0
      · exfalso; rw [h0] at hsh
        have hx_val : phiPlus A φ x = 3 - 2 * φ := by
          have h1 : φ * phiPlus A φ x = φ - 2 := by push_cast at hsh; linarith [hinv_eq]
          have h2 : φ * (3 - 2 * φ) = φ - 2 := by linear_combination -2 * hphi_sq
          exact mul_left_cancel₀ hphi_pos.ne' (h1.trans h2.symm)
        rw [hx_val] at hmem_x
        rcases hmem_x with h | h | h | h | h <;> linarith [hinv_eq]
      · exfalso; rw [h0] at hsh
        have hx_val : phiPlus A φ x = 2 - φ := by
          have h1 : φ * phiPlus A φ x = φ - 1 := by push_cast at hsh; linarith [hinv_eq]
          have h2 : φ * (2 - φ) = φ - 1 := by linear_combination -hphi_sq
          exact mul_left_cancel₀ hphi_pos.ne' (h1.trans h2.symm)
        rw [hx_val] at hmem_x
        rcases hmem_x with h | h | h | h | h <;> linarith [hinv_eq]
      · rw [h0] at hsh
        have h1 : φ * phiPlus A φ x = φ := by push_cast at hsh; linarith [hinv_eq]
        exact mul_left_cancel₀ hphi_pos.ne' (by simpa using h1)
  have hm2 : MeasurableSet ((phiPlus A φ) ⁻¹' {φ⁻¹}) :=
    (measurable_phiPlus A hphi1) (measurableSet_singleton φ⁻¹)
  rw [erdosMeasure_def, Measure.map_apply (measurable_phiPlus A hphi1) (measurableSet_singleton 1),
    Measure.map_apply (measurable_phiPlus A hphi1) (measurableSet_singleton φ⁻¹), hpre]
  exact (measurePreserving_shiftPlus A hirr).measure_preimage hm2.nullMeasurableSet

/-- The $5$-periodic sequence `[1, -1, 0, -1, -1]` modulo `5`, which expands `0` in base `φ` and
is recognized by `zeroGoldenCarrySCC` while lying outside `oneSidedShift zeroGoldenSubgraph`. -/
def zeroGoldenCounterSeq (n : ℕ) : ℤ :=
  ![1, -1, 0, -1, -1] ⟨n % 5, Nat.mod_lt n (by decide)⟩

/-- Definitional unfolding of `zeroGoldenCounterSeq`. -/
theorem zeroGoldenCounterSeq_def (n : ℕ) :
    zeroGoldenCounterSeq n = ![1, -1, 0, -1, -1] ⟨n % 5, Nat.mod_lt n (by decide)⟩ := by rfl

private theorem phiLang_zeroGoldenCounterWord {φ : ℝ} (hphi_ne : φ ≠ 0)
    (hphi_sq : φ ^ 2 = φ + 1) : phiLang φ [1, -1, 0, -1, -1] = 0 := by
  have h3 : φ ^ 3 = 2 * φ + 1 := by linear_combination (φ + 1) * hphi_sq
  have h4 : φ ^ 4 = 3 * φ + 2 := by linear_combination φ * h3 + 2 * hphi_sq
  rw [phiLang_cons hphi_ne, phiLang_cons hphi_ne, phiLang_cons hphi_ne,
    phiLang_cons hphi_ne, phiLang_singleton]
  push_cast
  have hcalc : (1 : ℝ) / φ + (-1 / φ + (0 / φ + (-1 / φ + -1 / φ / φ) / φ) / φ) / φ =
      (φ ^ 4 - φ ^ 3 - φ - 1) / φ ^ 5 := by field_simp; ring
  rw [hcalc, h4, h3]; ring

/-- The finite word `[1, -1, 0, -1, -1]` belongs to `zeroExpansionWords {-1, 0, 1} φ`. -/
theorem zeroGoldenCounterWord_mem_zeroExpansionWords :
    ([1, -1, 0, -1, -1] : List ℤ) ∈
      zeroExpansionWords ({-1, 0, 1} : Finset ℤ) Real.goldenRatio := by
  rw [mem_zeroExpansionWords_iff]
  exact ⟨by decide, phiLang_zeroGoldenCounterWord Real.goldenRatio_pos.ne' Real.goldenRatio_sq⟩

private theorem zeroGoldenCounterSeq_mod (n : ℕ) :
    zeroGoldenCounterSeq n =
      if n % 5 = 0 then 1 else if n % 5 = 1 then -1 else if n % 5 = 2 then 0 else -1 := by
  have h5 : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  rcases h5 with h | h | h | h | h <;> simp [zeroGoldenCounterSeq, h]

/-- `zeroGoldenCounterSeq` belongs to `zeroExpansionShift {-1, 0, 1} Real.goldenRatio`. -/
theorem zeroGoldenCounterSeq_mem_zeroExpansionShift :
    zeroGoldenCounterSeq ∈ zeroExpansionShift ({-1, 0, 1} : Finset ℤ) Real.goldenRatio := by
  rw [mem_zeroExpansionShift_iff]
  have hphi1 : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have hphi_pos : 0 < Real.goldenRatio := zero_lt_one.trans hphi1
  have halph : ∀ n : ℕ, zeroGoldenCounterSeq n ∈ ({-1, 0, 1} : Finset ℤ) := fun n ↦ by
    rw [zeroGoldenCounterSeq_mod]; split_ifs <;> decide
  refine ⟨halph, ?_⟩
  have hsumm : Summable fun n : ℕ ↦ (zeroGoldenCounterSeq n : ℝ) / Real.goldenRatio ^ (n + 1) := by
    refine Summable.of_norm_bounded (g := fun n : ℕ ↦ (Real.goldenRatio⁻¹) ^ n)
      (summable_geometric_of_lt_one (inv_nonneg.mpr hphi_pos.le) (inv_lt_one_of_one_lt₀ hphi1))
      fun n ↦ ?_
    have hle1 : |(zeroGoldenCounterSeq n : ℝ)| ≤ 1 := by
      have hm := halph n
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h <;> simp [h]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hphi_pos _)]
    calc |(zeroGoldenCounterSeq n : ℝ)| / Real.goldenRatio ^ (n + 1)
        ≤ 1 / Real.goldenRatio ^ (n + 1) :=
          div_le_div_of_nonneg_right hle1 (pow_nonneg hphi_pos.le _)
      _ ≤ 1 / Real.goldenRatio ^ n :=
          one_div_le_one_div_of_le (pow_pos hphi_pos n)
            (pow_le_pow_right₀ hphi1.le (Nat.le_succ n))
      _ = (Real.goldenRatio⁻¹) ^ n := by rw [one_div, inv_pow]
  have h5_zero : ∀ k : ℕ,
      (∑ i ∈ Finset.range 5,
        (zeroGoldenCounterSeq (5 * k + i) : ℝ) / Real.goldenRatio ^ (5 * k + i + 1)) = 0 := by
    intro k
    have hper : ∀ i : ℕ, zeroGoldenCounterSeq (5 * k + i) = zeroGoldenCounterSeq i := fun i ↦ by
      simp [zeroGoldenCounterSeq]
    have hblock :
        (∑ i ∈ Finset.range 5,
          (zeroGoldenCounterSeq (5 * k + i) : ℝ) / Real.goldenRatio ^ (5 * k + i + 1)) =
        (Real.goldenRatio ^ (5 * k))⁻¹ * phiLang Real.goldenRatio [1, -1, 0, -1, -1] := by
      rw [phiLang_def, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hper]
      have hv : zeroGoldenCounterSeq i = ([1, -1, 0, -1, -1] : List ℤ)[i.1] := by
        fin_cases i <;> rfl
      rw [hv]
      fin_cases i <;> simp [pow_succ, div_eq_mul_inv] <;> ring
    have hw := zeroGoldenCounterWord_mem_zeroExpansionWords
    rw [mem_zeroExpansionWords_iff] at hw
    rw [hblock, hw.2, mul_zero]
  have hsubseq :
      Tendsto (fun m : ℕ ↦ ∑ n ∈ Finset.range (5 * m),
          (zeroGoldenCounterSeq n : ℝ) / Real.goldenRatio ^ (n + 1)) atTop (nhds 0) := by
    have hsum_zero : ∀ m : ℕ,
        (∑ n ∈ Finset.range (5 * m),
          (zeroGoldenCounterSeq n : ℝ) / Real.goldenRatio ^ (n + 1)) = 0 := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih => rw [Nat.mul_succ, Finset.sum_range_add, ih, zero_add, h5_zero m]
    simp_rw [hsum_zero]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique
    (hsumm.hasSum.tendsto_sum_nat.comp
      (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩ :
        Tendsto (fun m : ℕ ↦ 5 * m) atTop atTop))
    hsubseq

private def zeroGoldenCounterCycle : Fin 5 → zeroGoldenCarrySCC.edges := ![
  ⟨(0, 2), by rw [zeroGoldenCarrySCC_edges]; decide⟩,
  ⟨(2, 4), by rw [zeroGoldenCarrySCC_edges]; decide⟩,
  ⟨(4, 2), by rw [zeroGoldenCarrySCC_edges]; decide⟩,
  ⟨(2, 4), by rw [zeroGoldenCarrySCC_edges]; decide⟩,
  ⟨(4, 0), by rw [zeroGoldenCarrySCC_edges]; decide⟩]

/-- `zeroGoldenCounterSeq` belongs to `oneSidedShift zeroGoldenCarrySCC`. -/
theorem zeroGoldenCounterSeq_mem_oneSidedShift_carrySCC :
    zeroGoldenCounterSeq ∈ oneSidedShift zeroGoldenCarrySCC := by
  rw [mem_oneSidedShift_iff]
  refine ⟨fun n ↦ zeroGoldenCounterCycle ⟨n % 5, Nat.mod_lt n (by decide)⟩, ?_, ?_⟩
  · intro n
    have hnext : (n + 1) % 5 = (n % 5 + 1) % 5 := by omega
    have h5 : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
    rcases h5 with h | h | h | h | h <;> simp [hnext, h, zeroGoldenCounterCycle]
  · intro n
    have h5 : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
    rcases h5 with h | h | h | h | h <;>
      · simp [zeroGoldenCounterSeq, zeroGoldenCounterCycle, h]; rfl

/-- `zeroGoldenCounterSeq` does not belong to `oneSidedShift zeroGoldenSubgraph`. -/
theorem zeroGoldenCounterSeq_notMem_oneSidedShift_subgraph :
    zeroGoldenCounterSeq ∉ oneSidedShift zeroGoldenSubgraph := by
  intro hmem
  obtain ⟨e, hchain, hlbl⟩ := (mem_oneSidedShift_iff zeroGoldenSubgraph).mp hmem
  have h2 : (zeroGoldenSubgraph.label (e 2) : ℤ) = 0 := by rw [← hlbl 2]; decide
  have he2 : (e 2).1 = (0, 0) :=
    (by decide : ∀ ed : zeroGoldenSubgraph.edges,
      (zeroGoldenSubgraph.label ed : ℤ) = 0 → ed.1 = (0, 0)) (e 2) h2
  have he1 : (e 1).1 = (4, 0) :=
    (by decide : ∀ ed : zeroGoldenSubgraph.edges,
      ed.1.2 = 0 → (zeroGoldenSubgraph.label ed : ℤ) = -1 → ed.1 = (4, 0))
      (e 1) (by rw [hchain 1, he2]) (by rw [← hlbl 1]; decide)
  exact (by decide : ∀ ed : zeroGoldenSubgraph.edges,
    ed.1.2 = 4 → (zeroGoldenSubgraph.label ed : ℤ) = 1 → False)
    (e 0) (by rw [hchain 0, he1]) (by rw [← hlbl 0]; decide)

private theorem exists_zeroGoldenCarrySCCPerronRoot :
    ∃ γT : ℝ, 1 < γT ∧ γT < 2 ∧ γT ^ 3 = γT ^ 2 + γT + 1 := by
  let f : ℝ → ℝ := fun x ↦ x ^ 3 - x ^ 2 - x - 1
  have hf_cont : ContinuousOn f (Set.Icc 1 2) := by fun_prop
  have hmem : (0 : ℝ) ∈ Set.Icc (f 1) (f 2) := by dsimp [f]; norm_num
  obtain ⟨γT, ⟨h1, h2⟩, hroot⟩ := intermediate_value_Icc (by norm_num) hf_cont hmem
  have hcube : γT ^ 3 = γT ^ 2 + γT + 1 := by dsimp [f] at hroot; linarith
  have hne1 : γT ≠ 1 := by intro h; rw [h] at hcube; norm_num at hcube
  have hne2 : γT ≠ 2 := by intro h; rw [h] at hcube; norm_num at hcube
  exact ⟨γT, lt_of_le_of_ne h1 hne1.symm, lt_of_le_of_ne h2 hne2, hcube⟩

private theorem transitionMatrixReal_zeroGoldenCarrySCC_apply (a b : Fin 5) :
    transitionMatrixReal zeroGoldenCarrySCC a b =
      if (a, b) ∈ zeroGoldenCarrySCCEdges then 1 else 0 := by
  rw [transitionMatrixReal_apply, transitionMatrix_zeroGoldenCarrySCC,
    zeroGoldenCarrySCCAdjMat, Matrix.of_apply]
  split_ifs <;> norm_num

/-- The Perron eigenvalue of `zeroGoldenCarrySCC` satisfies `γ_T^3 = γ_T^2 + γ_T + 1` and
strictly exceeds `perronEigenvalue zeroGoldenSubgraph`. -/
theorem perronEigenvalue_zeroGoldenSubgraph_lt_carrySCC :
    perronEigenvalue zeroGoldenCarrySCC ^ 3 =
        perronEigenvalue zeroGoldenCarrySCC ^ 2 + perronEigenvalue zeroGoldenCarrySCC + 1 ∧
      perronEigenvalue zeroGoldenSubgraph < perronEigenvalue zeroGoldenCarrySCC := by
  obtain ⟨γT, hγT1, _, hγT_eq⟩ := exists_zeroGoldenCarrySCCPerronRoot
  let v : Fin 5 → ℝ := fun i ↦
    match i.1 with | 0 => γT ^ 2 - 1 | 1 => 1 | 2 => 1 | 3 => γT | _ => γT
  have hv_pos : ∀ i : Fin 5, 0 < v i := fun i ↦ by
    fin_cases i <;> simp only [v] <;> nlinarith [hγT1]
  have hv_eig : transitionMatrixReal zeroGoldenCarrySCC *ᵥ v = γT • v := by
    ext i
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_five, Pi.smul_apply, smul_eq_mul]
    simp_rw [transitionMatrixReal_zeroGoldenCarrySCC_apply]
    fin_cases i <;> simp [zeroGoldenCarrySCCEdges, v] <;> linarith [hγT_eq]
  have hperron : perronEigenvalue zeroGoldenCarrySCC = γT :=
    (eq_perronEigenvalue_of_mulVec_pos zeroGoldenCarrySCC
      isPrimitive_zeroGoldenCarrySCC.isIrreducible hv_pos hv_eig).1.symm
  rw [hperron]
  refine ⟨hγT_eq, ?_⟩
  let γ := perronEigenvalue zeroGoldenSubgraph
  have hγ1 : 1 < γ := one_lt_perronEigenvalue_zeroGoldenSubgraph
  have hγ_cube : γ ^ 3 = γ ^ 2 + 2 := perronEigenvalue_zeroGoldenSubgraph_cube
  by_contra hle
  push Not at hle
  have hdiff1 : γT ^ 2 * (γT - 1) = γT + 1 := by linear_combination hγT_eq
  have hdiff2 : γ ^ 2 * (γ - 1) = 2 := by linear_combination hγ_cube
  have hmono : γT ^ 2 * (γT - 1) ≤ γ ^ 2 * (γ - 1) := by
    have hsq : γT ^ 2 ≤ γ ^ 2 := by nlinarith
    have hm1 : 0 < γT - 1 := by linarith
    have hm2 : γT - 1 ≤ γ - 1 := by linarith
    exact mul_le_mul hsq hm2 hm1.le (by positivity)
  linarith

end ZeroGoldenExample

end Papers.arxiv_1908_09023

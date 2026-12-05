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
public import Papers.arxiv_1908_09023.ZeroGoldenExample

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Worked Automaton Example 4: Base-$\varphi^2$ Measure on Digits $\{0, 1, 2\}$

This module formalizes Example 4 of Section 7 of Peter J. Grabner,
*Purity results for some arithmetically defined measures*, `arXiv:1908.09023v3`, under standard
Lean axioms (and publicly re-exports `Papers.arxiv_1908_09023.ZeroGoldenExample` for Example 1):

1. **Automaton and Perron–Frobenius data (`basePhiSqAutomaton`)**: deterministic primitive $3$-state
   automaton over $\{0, 1, 2\}$ with Perron eigenvalue $\lambda = \varphi^2$ and positive
   eigenvectors $[\varphi, \varphi, 1]^{\mathsf{T}}$ and $[\varphi, 1, \varphi]$.
2. **Non-atomicity (`NullSingletonClass`)**: distinct cycle values at state $0$ imply both
   `erdosMeasure basePhiSqAutomaton φ` and `initialErdosMeasure basePhiSqAutomaton φ` are atomless.
3. **Self-similarity and torus limit**: $\widehat{\nu}(\varphi) = \widehat{\nu}(1)$,
   $\deg(\varphi) = 2$, and convergence of $\widehat{\nu}(\varphi^n)$ to $\widehat{\psi}(1, 0)$
   along `goldenModeOne`.
4. **Interval verification, numerical discrepancy, and pure singular continuity**: eigenvector
   contraction and Lucas reduction with `decide`-verified $10^8$-scaled Taylor arithmetic show
   $\widehat{\nu}(1)$ lies within $5\times 10^{-4}$ of $0.0608424 + 0.0208583 i$ while
   $\mathrm{Re}\,\widehat{\psi}(1, 0) > 0.0015$, proving $\widehat{\psi}(1, 0) \neq 0$,
   $\widehat{\psi}(1, 0) \neq \widehat{\nu}(1)$, failure of absolute continuity, and pure singular
   continuity of both measures.

## Source correspondence

* Peter J. Grabner, *Purity results for some arithmetically defined measures*, `arXiv:1908.09023v3`,
  Section 7, Example 4 and Figure 3 (`Sofic.tex`, lines 934–951).

## Formalization Notes

* In `Sofic.tex` lines 939–944 (equation at line 942), the stated numerical value
  $0.0608424\ldots + 0.0208583\ldots i$ is $\widehat{\nu}(1) = \widehat{\nu}(\varphi)$ rather than
  $\lim_{n\to\infty}\widehat{\nu}(\varphi^n)$: our interval computation shows $\widehat{\nu}(1)$
  lies within $5\times 10^{-4}$ of $0.0608424 + 0.0208583 i$, while
  $\mathrm{Re}\,\lim_{n\to\infty}\widehat{\nu}(\varphi^n) \in (0.0018, 0.0032)$ is strictly
  positive ($> 0.0015$) and strictly smaller than $\mathrm{Re}\,\widehat{\nu}(1) > 0.06$. Thus the
  torus Fourier coefficient still does not vanish and Grabner's singularity conclusion stands.
-/

public section

open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal Matrix

namespace Papers.arxiv_1908_09023

section BasePhiSqExample

/-! ### 1. Automaton definition, determinism, and primitivity -/

private def basePhiSqAlphabet : Finset ℤ := {0, 1, 2}
private def basePhiSqEdges : Finset (Fin 3 × Fin 3) :=
  {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 2)}

private def basePhiSqLabel (e : Fin 3 × Fin 3) : ℤ :=
  match e with
  | (0, 0) => 0 | (0, 1) => 1 | (0, 2) => 2
  | (1, 0) => 0 | (1, 1) => 1 | (1, 2) => 2
  | (2, 0) => 0 | (2, 2) => 1 | _ => 0

private theorem basePhiSqLabel_mem (e : Fin 3 × Fin 3) : basePhiSqLabel e ∈ basePhiSqAlphabet := by
  rcases e with ⟨i, j⟩; fin_cases i <;> fin_cases j <;> decide

/-- The $3$-state automaton `Q_3` recognizing base-`φ^2` expansions over `{0, 1, 2}` with
initial state `0` and edges `(0,0)↦0, (0,1)↦1, (0,2)↦2, (1,0)↦0, (1,1)↦1, (1,2)↦2, (2,0)↦0,
(2,2)↦1`. -/
def basePhiSqAutomaton : LabeledAutomaton (Fin 3) where
  alphabet := basePhiSqAlphabet
  edges := basePhiSqEdges
  label e := ⟨basePhiSqLabel e.1, basePhiSqLabel_mem e.1⟩
  initial := {0}
  terminal := Finset.univ

/-- The alphabet of `basePhiSqAutomaton` is `{0, 1, 2}`. -/
@[simp, grind =] theorem basePhiSqAutomaton_alphabet :
    basePhiSqAutomaton.alphabet = ({0, 1, 2} : Finset ℤ) := by rfl

/-- The edge set of `basePhiSqAutomaton`. -/
theorem basePhiSqAutomaton_edges :
    basePhiSqAutomaton.edges =
      ({(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 2)} :
        Finset (Fin 3 × Fin 3)) := by rfl

/-- The edge-labelling map of `basePhiSqAutomaton`. -/
theorem basePhiSqAutomaton_label (e : basePhiSqAutomaton.edges) :
    (basePhiSqAutomaton.label e : ℤ) =
      match e.1 with
      | (0, 0) => 0 | (0, 1) => 1 | (0, 2) => 2
      | (1, 0) => 0 | (1, 1) => 1 | (1, 2) => 2
      | (2, 0) => 0 | (2, 2) => 1 | _ => 0 := by rfl

/-- The initial state set of `basePhiSqAutomaton` is `{0}`. -/
@[simp, grind =] theorem basePhiSqAutomaton_initial :
    basePhiSqAutomaton.initial = ({0} : Finset (Fin 3)) := by rfl

/-- The terminal state set of `basePhiSqAutomaton` is `Finset.univ`. -/
@[simp, grind =] theorem basePhiSqAutomaton_terminal :
    basePhiSqAutomaton.terminal = (Finset.univ : Finset (Fin 3)) := by rfl

private theorem isRightResolving_basePhiSqAutomaton_aux :
    ∀ e₁ e₂ : basePhiSqAutomaton.edges, e₁.1.1 = e₂.1.1 →
      (basePhiSqAutomaton.label e₁ : ℤ) = (basePhiSqAutomaton.label e₂ : ℤ) → e₁ = e₂ := by decide

/-- `basePhiSqAutomaton` is deterministic (`|I| = 1` and right-resolving). -/
theorem isDeterministicAutomaton_basePhiSqAutomaton :
    IsDeterministicAutomaton basePhiSqAutomaton := by
  rw [isDeterministicAutomaton_iff]
  refine ⟨by rw [basePhiSqAutomaton_initial, Finset.card_singleton], fun v a e₁ e₂ h₁ h₂ a₁ a₂ ↦ ?_⟩
  exact isRightResolving_basePhiSqAutomaton_aux e₁ e₂ (h₁.trans h₂.symm) (a₁.trans a₂.symm)

private def basePhiSqAdjMat : Matrix (Fin 3) (Fin 3) ℕ :=
  Matrix.of fun i j ↦ if (i, j) ∈ basePhiSqEdges then 1 else 0

private theorem transitionMatrix_basePhiSqAutomaton :
    transitionMatrix basePhiSqAutomaton = basePhiSqAdjMat := by
  ext i j; rw [transitionMatrix_apply]; rfl

private theorem basePhiSqAdjMat_pow_two_pos : ∀ i j : Fin 3, 0 < (basePhiSqAdjMat ^ 2) i j :=
  fun i j ↦ by fin_cases i <;> fin_cases j <;> decide

/-- The transition matrix of `basePhiSqAutomaton` is primitive (`M^2 > 0`). -/
theorem isPrimitive_basePhiSqAutomaton : (transitionMatrixReal basePhiSqAutomaton).IsPrimitive := by
  refine ⟨transitionMatrixReal_nonneg basePhiSqAutomaton, 2, by decide, fun i j ↦ ?_⟩
  rw [transitionMatrixReal_pow_apply, transitionMatrix_basePhiSqAutomaton, Nat.cast_pos]
  exact basePhiSqAdjMat_pow_two_pos i j

/-! ### 2. Perron spectral data and non-atomicity -/

/-- Explicit positive right Perron eigenvector `[φ, φ, 1]` of `basePhiSqAutomaton` for `φ^2`. -/
noncomputable def basePhiSqRightVec : Fin 3 → ℝ := ![Real.goldenRatio, Real.goldenRatio, 1]

/-- Definitional unfolding of `basePhiSqRightVec`. -/
theorem basePhiSqRightVec_def :
    basePhiSqRightVec = ![Real.goldenRatio, Real.goldenRatio, 1] := by rfl

/-- Coordinatewise evaluation of `basePhiSqRightVec`. -/
@[simp, grind =] theorem basePhiSqRightVec_apply (i : Fin 3) :
    basePhiSqRightVec i = if i = 2 then 1 else Real.goldenRatio := by fin_cases i <;> rfl

/-- Explicit positive left Perron eigenvector `[φ, 1, φ]` of `basePhiSqAutomaton` for `φ^2`. -/
noncomputable def basePhiSqLeftVec : Fin 3 → ℝ := ![Real.goldenRatio, 1, Real.goldenRatio]

/-- Definitional unfolding of `basePhiSqLeftVec`. -/
theorem basePhiSqLeftVec_def :
    basePhiSqLeftVec = ![Real.goldenRatio, 1, Real.goldenRatio] := by rfl

/-- Coordinatewise evaluation of `basePhiSqLeftVec`. -/
@[simp, grind =] theorem basePhiSqLeftVec_apply (i : Fin 3) :
    basePhiSqLeftVec i = if i = 1 then 1 else Real.goldenRatio := by fin_cases i <;> rfl

private theorem basePhiSqRightVec_pos (i : Fin 3) : 0 < basePhiSqRightVec i := by
  fin_cases i <;> [exact Real.goldenRatio_pos; exact Real.goldenRatio_pos; exact zero_lt_one]

private theorem basePhiSqLeftVec_pos (i : Fin 3) : 0 < basePhiSqLeftVec i := by
  fin_cases i <;> [exact Real.goldenRatio_pos; exact zero_lt_one; exact Real.goldenRatio_pos]

private theorem mem_basePhiSqEdges_iff (i j : Fin 3) :
    (i, j) ∈ basePhiSqEdges ↔ ¬ (i = 2 ∧ j = 1) := by revert i j; decide

private theorem tmReal_eval (a b : Fin 3) :
    transitionMatrixReal basePhiSqAutomaton a b = match a.1, b.1 with | 2, 1 => 0 | _, _ => 1 := by
  rw [transitionMatrixReal_apply, transitionMatrix_basePhiSqAutomaton,
    basePhiSqAdjMat, Matrix.of_apply]
  simp only [mem_basePhiSqEdges_iff]; fin_cases a <;> fin_cases b <;> simp

private theorem goldenRatio_cube : Real.goldenRatio ^ 3 = 2 * Real.goldenRatio + 1 := by
  linear_combination (Real.goldenRatio + 1) * Real.goldenRatio_sq

private theorem transitionMatrixReal_basePhiSqAutomaton_mulVec :
    transitionMatrixReal basePhiSqAutomaton *ᵥ basePhiSqRightVec =
      (Real.goldenRatio ^ 2) • basePhiSqRightVec := by
  have hsq := Real.goldenRatio_sq; have hcube := goldenRatio_cube
  ext i; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
    simp only [tmReal_eval, basePhiSqRightVec_apply, Fin.isValue, Fin.reduceEq, Fin.val_zero,
      Fin.val_one, Fin.val_two, ↓reduceIte, zero_mul, one_mul, add_zero] <;> nlinarith [hsq, hcube]

private theorem vecMul_transitionMatrixReal_basePhiSqAutomaton :
    basePhiSqLeftVec ᵥ* transitionMatrixReal basePhiSqAutomaton =
      (Real.goldenRatio ^ 2) • basePhiSqLeftVec := by
  have hsq := Real.goldenRatio_sq; have hcube := goldenRatio_cube
  ext j; rw [Matrix.vecMul, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]
  rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
    simp only [tmReal_eval, basePhiSqLeftVec_apply, Fin.isValue, Fin.reduceEq, Fin.val_zero,
      Fin.val_one, Fin.val_two, ↓reduceIte, mul_zero, mul_one, add_zero] <;> nlinarith [hsq, hcube]

private theorem basePhiSqLeftVec_dotProduct_basePhiSqRightVec :
    basePhiSqLeftVec ⬝ᵥ basePhiSqRightVec = 3 * Real.goldenRatio + 1 := by
  rw [dotProduct, Fin.sum_univ_three]
  simp only [basePhiSqLeftVec_apply, basePhiSqRightVec_apply, Fin.isValue, Fin.reduceEq,
    ↓reduceIte, one_mul, mul_one]; linear_combination Real.goldenRatio_sq

/-- The Perron–Frobenius eigenvalue of `basePhiSqAutomaton` is `φ ^ 2`. -/
theorem perronEigenvalue_basePhiSqAutomaton_eq :
    perronEigenvalue basePhiSqAutomaton = Real.goldenRatio ^ 2 :=
  (eq_perronEigenvalue_of_mulVec_pos basePhiSqAutomaton
    isPrimitive_basePhiSqAutomaton.isIrreducible
    basePhiSqRightVec_pos transitionMatrixReal_basePhiSqAutomaton_mulVec).1.symm

/-- The stationary Erdős measure `erdosMeasure basePhiSqAutomaton φ` is atomless. -/
theorem nullSingletonClass_erdosMeasure_basePhiSqAutomaton :
    NullSingletonClass (erdosMeasure basePhiSqAutomaton Real.goldenRatio) := by
  let e00 : basePhiSqAutomaton.edges := ⟨(0, 0), by rw [basePhiSqAutomaton_edges]; decide⟩
  let e01 : basePhiSqAutomaton.edges := ⟨(0, 1), by rw [basePhiSqAutomaton_edges]; decide⟩
  let e10 : basePhiSqAutomaton.edges := ⟨(1, 0), by rw [basePhiSqAutomaton_edges]; decide⟩
  have hc1 : IsCycleAt basePhiSqAutomaton 0 [e00] :=
    isCycleAt_iff.mpr ⟨List.cons_ne_nil _ _, isEdgeChain_singleton _ _, rfl, rfl⟩
  have hc2 : IsCycleAt basePhiSqAutomaton 0 [e01, e10] := isCycleAt_iff.mpr
    ⟨List.cons_ne_nil _ _, (isEdgeChain_cons_cons _ _ _ _).mpr ⟨rfl, isEdgeChain_singleton _ _⟩,
      rfl, rfl⟩
  have hval1 : cycleValue basePhiSqAutomaton Real.goldenRatio [e00] = 0 := by
    rw [cycleValue_def, walkWord_singleton,
      show (basePhiSqAutomaton.label e00 : ℤ) = 0 from rfl, phiLang_singleton]; simp
  have hval2_pos : 0 < cycleValue basePhiSqAutomaton Real.goldenRatio [e01, e10] := by
    have : 0 < 1 - (Real.goldenRatio ^ 2)⁻¹ :=
      sub_pos.mpr (inv_lt_one_of_one_lt₀ (one_lt_pow₀ Real.one_lt_goldenRatio (by decide)))
    rw [cycleValue_def, walkWord_cons, walkWord_singleton, List.length_cons,
      List.length_singleton, show (basePhiSqAutomaton.label e01 : ℤ) = 1 from rfl,
      show (basePhiSqAutomaton.label e10 : ℤ) = 0 from rfl,
      phiLang_cons Real.goldenRatio_pos.ne', phiLang_singleton]
    simp only [Int.cast_one, Int.cast_zero, zero_div, add_zero]; positivity
  rcases range_phiPlus_finite_or_perfect_and_erdosMeasure basePhiSqAutomaton
      isPrimitive_basePhiSqAutomaton TauCeti.isPisot_goldenRatio with ⟨hfin, _⟩ | ⟨_, _, hnull⟩
  · exfalso; obtain ⟨c, hc⟩ := (range_phiPlus_finite_iff_forall_cycleValue_eq basePhiSqAutomaton
      isPrimitive_basePhiSqAutomaton Real.one_lt_goldenRatio).mp hfin 0
    have heq := (hc [e00] hc1).trans (hc [e01, e10] hc2).symm
    exact hval2_pos.ne' (hval1 ▸ heq.symm)
  · exact hnull

/-- The initial-state Erdős measure `initialErdosMeasure basePhiSqAutomaton φ` is atomless. -/
theorem nullSingletonClass_initialErdosMeasure_basePhiSqAutomaton :
    NullSingletonClass (initialErdosMeasure basePhiSqAutomaton Real.goldenRatio) := by
  have hac := absolutelyContinuous_initialErdosMeasure_erdosMeasure basePhiSqAutomaton
    isPrimitive_basePhiSqAutomaton.isIrreducible ⟨0, by simp⟩ Real.one_lt_goldenRatio
  have := nullSingletonClass_erdosMeasure_basePhiSqAutomaton
  exact ⟨fun x ↦ hac (measure_singleton x)⟩

/-! ### 3. Self-similarity, Pisot degree, torus mode, and asymptotic Fourier limit -/

private theorem vecMul_weightedMatrix_zero_of_eig {V : Type*} [Fintype V] [Nonempty V]
    (A : LabeledAutomaton V) (hirr : (transitionMatrixReal A).IsIrreducible) {u : V → ℝ}
    (hu : u ᵥ* transitionMatrixReal A = perronEigenvalue A • u) :
    (fun i ↦ (u i : ℂ)) ᵥ* weightedMatrix A 0 = fun i ↦ (u i : ℂ) := by
  have hlamC : (perronEigenvalue A : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (perronEigenvalue_pos A hirr).ne'
  ext j; rw [Matrix.vecMul, dotProduct, weightedMatrix_zero]
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  simp_rw [mul_left_comm _ ((perronEigenvalue A : ℂ)⁻¹)]; rw [← Finset.mul_sum]
  have hsum : (∑ i : V, (u i : ℂ) * (transitionMatrix A i j : ℂ)) =
      (perronEigenvalue A : ℂ) * (u j : ℂ) := by
    have hr := congrFun hu j; rw [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul] at hr
    simpa only [Complex.ofReal_sum, Complex.ofReal_mul, transitionMatrixReal_apply,
      Complex.ofReal_natCast] using congrArg (Complex.ofReal : ℝ → ℂ) hr
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ hlamC, one_mul]

/-- Self-similarity identity: `ν̂(φ) = ν̂(1)` for `erdosMeasure basePhiSqAutomaton φ`. -/
theorem measureFourier_erdosMeasure_basePhiSqAutomaton_goldenRatio :
    measureFourier (erdosMeasure basePhiSqAutomaton Real.goldenRatio) Real.goldenRatio =
      measureFourier (erdosMeasure basePhiSqAutomaton Real.goldenRatio) 1 := by
  have hprim := isPrimitive_basePhiSqAutomaton; have hphi1 := Real.one_lt_goldenRatio
  rw [measureFourier_erdosMeasure_eq_infiniteWeightedProduct basePhiSqAutomaton hprim hphi1,
    measureFourier_erdosMeasure_eq_infiniteWeightedProduct basePhiSqAutomaton hprim hphi1]
  have hmul : infiniteWeightedProduct basePhiSqAutomaton Real.goldenRatio Real.goldenRatio =
      weightedMatrix basePhiSqAutomaton 0 *
        infiniteWeightedProduct basePhiSqAutomaton Real.goldenRatio 1 := by
    have h1 : weightedMatrix basePhiSqAutomaton 1 = weightedMatrix basePhiSqAutomaton 0 := by
      simpa using weightedMatrix_add_int basePhiSqAutomaton 0 1
    simpa [h1] using infiniteWeightedProduct_mul_self basePhiSqAutomaton hprim hphi1 1
  rw [hmul, ← Matrix.vecMul_vecMul, vecMul_weightedMatrix_zero_of_eig basePhiSqAutomaton
    hprim.isIrreducible (vecMul_leftPerronVec basePhiSqAutomaton hprim.isIrreducible)]

/-- The algebraic degree `[ℚ(φ) : ℚ]` of the golden ratio is `2`. -/
theorem pisotDegree_goldenRatio : pisotDegree Real.goldenRatio = 2 := by
  rw [pisotDegree_def]; let P : Polynomial ℚ := Polynomial.X ^ 2 - Polynomial.X - 1
  have haeval : Polynomial.aeval Real.goldenRatio P = 0 := by
    simp only [P, map_sub, map_pow, Polynomial.aeval_X, map_one]; linarith [Real.goldenRatio_sq]
  have hP_ne : P ≠ 0 := fun h ↦ by have h0 := congrArg (Polynomial.eval 0) h; norm_num [P] at h0
  have hdeg_le : (minpoly ℚ Real.goldenRatio).natDegree ≤ 2 :=
    (Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ Real.goldenRatio haeval) hP_ne).trans
      (by dsimp only [P]; compute_degree!)
  have hdeg_ge : 2 ≤ (minpoly ℚ Real.goldenRatio).natDegree :=
    (minpoly.two_le_natDegree_iff TauCeti.isPisot_goldenRatio.isIntegral.tower_top).mpr
      fun ⟨q, hq⟩ ↦ Real.goldenRatio_irrational ⟨q, hq⟩
  omega

/-- The fundamental torus Fourier frequency `(1, 0) : Fin (pisotDegree φ) → ℤ`. -/
def goldenModeOne : Fin (pisotDegree Real.goldenRatio) → ℤ := fun q ↦ if q.1 = 0 then 1 else 0

/-- Definitional unfolding of `goldenModeOne`. -/
theorem goldenModeOne_def :
    goldenModeOne = fun q : Fin (pisotDegree Real.goldenRatio) ↦ if q.1 = 0 then 1 else 0 := by rfl

/-- Coordinatewise evaluation of `goldenModeOne`. -/
@[simp, grind =] theorem goldenModeOne_apply (q : Fin (pisotDegree Real.goldenRatio)) :
    goldenModeOne q = if q.1 = 0 then 1 else 0 := by rfl

/-- `goldenModeOne` is a nonzero torus frequency. -/
theorem goldenModeOne_ne_zero : goldenModeOne ≠ 0 := fun h ↦ by
  have h0 := congrFun h ⟨0, pisotDegree_pos TauCeti.isPisot_goldenRatio⟩; simp at h0

/-- Identification of `goldenModeOne` with `![1, 0]` via `finCongr pisotDegree_goldenRatio`. -/
theorem goldenModeOne_eq_comp_finCongr :
    goldenModeOne = (![1, 0] : Fin 2 → ℤ) ∘ finCongr pisotDegree_goldenRatio := by
  ext q; simp only [goldenModeOne_apply, Function.comp_apply, finCongr_apply]
  have h10 : ∀ j : Fin 2, (![1, 0] : Fin 2 → ℤ) j = if j.1 = 0 then 1 else 0 :=
    fun j ↦ by fin_cases j <;> rfl
  simp only [h10, Fin.val_cast]

/-- Evaluating `pisotLinearComb Real.goldenRatio` at `goldenModeOne` gives `1`. -/
theorem pisotLinearComb_goldenRatio_goldenModeOne :
    pisotLinearComb Real.goldenRatio goldenModeOne = 1 := by
  rw [pisotLinearComb_def, Fintype.sum_equiv (finCongr pisotDegree_goldenRatio)
    (fun q : Fin (pisotDegree Real.goldenRatio) ↦
      (goldenModeOne q : ℝ) * Real.goldenRatio ^ q.1)
    (fun q : Fin 2 ↦ ((if q.1 = 0 then (1 : ℤ) else 0 : ℤ) : ℝ) * Real.goldenRatio ^ q.1)
    fun _ ↦ by simp [goldenModeOne_apply], Fin.sum_univ_two]; norm_num

/-- Convergence of `ν̂(φ^n)` as `n → ∞` to the torus Fourier coefficient at `goldenModeOne`. -/
theorem tendsto_measureFourier_erdosMeasure_basePhiSqAutomaton_pow :
    Tendsto
      (fun n : ℕ ↦
        measureFourier (erdosMeasure basePhiSqAutomaton Real.goldenRatio) (Real.goldenRatio ^ n))
      atTop (nhds (torusFourierCoeff
        (torusMeasure basePhiSqAutomaton TauCeti.isPisot_goldenRatio) goldenModeOne)) := by
  simpa [pisotLinearComb_goldenRatio_goldenModeOne] using
    tendsto_measureFourier_erdosMeasure_pisotLinearComb_mul_pow basePhiSqAutomaton
      isPrimitive_basePhiSqAutomaton.isIrreducible TauCeti.isPisot_goldenRatio goldenModeOne

/-! ### 4. Right-eigenvector contraction, Lucas reduction, and analytic tail bounds -/

private noncomputable def phiRightVecC : Fin 3 → ℂ := fun i ↦ (basePhiSqRightVec i : ℂ)
private noncomputable def phiLeftUnitVec : Fin 3 → ℝ :=
  (3 * Real.goldenRatio + 1)⁻¹ • basePhiSqLeftVec
private noncomputable def phiLeftUnitVecC : Fin 3 → ℂ := fun i ↦ (phiLeftUnitVec i : ℂ)

private theorem phiLeftUnitVec_pos (i : Fin 3) : 0 < phiLeftUnitVec i :=
  mul_pos (inv_pos.mpr (by linarith [Real.goldenRatio_pos])) (basePhiSqLeftVec_pos i)

private theorem vecMul_transitionMatrixReal_phiLeftUnitVec :
    phiLeftUnitVec ᵥ* transitionMatrixReal basePhiSqAutomaton =
      (Real.goldenRatio ^ 2) • phiLeftUnitVec := by
  dsimp [phiLeftUnitVec]
  rw [Matrix.smul_vecMul, vecMul_transitionMatrixReal_basePhiSqAutomaton, smul_comm]

private theorem phiLeftUnitVec_dotProduct_rightVec : phiLeftUnitVec ⬝ᵥ basePhiSqRightVec = 1 := by
  dsimp [phiLeftUnitVec]
  rw [smul_dotProduct, smul_eq_mul, basePhiSqLeftVec_dotProduct_basePhiSqRightVec]
  exact inv_mul_cancel₀ (by linarith [Real.goldenRatio_pos])

private theorem measureFourier_basePhiSq_eq_phiLeftUnitVec_dotProduct (t : ℝ) :
    measureFourier (erdosMeasure basePhiSqAutomaton Real.goldenRatio) t =
      phiLeftUnitVecC ⬝ᵥ
        (infiniteWeightedProduct basePhiSqAutomaton Real.goldenRatio t *ᵥ phiRightVecC) := by
  have hprim := isPrimitive_basePhiSqAutomaton
  rw [measureFourier_erdosMeasure_eq_infiniteWeightedProduct basePhiSqAutomaton hprim
    Real.one_lt_goldenRatio, ← vecMul_dotProduct_complex_eq_of_perron_pair basePhiSqAutomaton
      hprim.isIrreducible basePhiSqRightVec_pos transitionMatrixReal_basePhiSqAutomaton_mulVec
      vecMul_transitionMatrixReal_phiLeftUnitVec phiLeftUnitVec_dotProduct_rightVec
      (infiniteWeightedProduct basePhiSqAutomaton Real.goldenRatio t), Matrix.dotProduct_mulVec]
  rfl

private theorem norm_phiLeftUnitVecC_dotProduct_le {c : ℝ} {z : Fin 3 → ℂ}
    (hz : ∀ i, ‖z i‖ ≤ c * basePhiSqRightVec i) : ‖phiLeftUnitVecC ⬝ᵥ z‖ ≤ c := by
  have h1 : ∑ i, ‖phiLeftUnitVecC i * z i‖ ≤
      ∑ i, phiLeftUnitVec i * (c * basePhiSqRightVec i) := Finset.sum_le_sum fun i _ ↦ by
    rw [norm_mul, phiLeftUnitVecC, Complex.norm_real,
      Real.norm_of_nonneg (phiLeftUnitVec_pos i).le]
    exact mul_le_mul_of_nonneg_left (hz i) (phiLeftUnitVec_pos i).le
  rw [dotProduct]; refine (norm_sum_le _ _).trans (h1.trans_eq ?_)
  conv_rhs => rw [← mul_one c, ← phiLeftUnitVec_dotProduct_rightVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem inv_sq_mul_transition_mulVec_rightVec (i : Fin 3) :
    Real.goldenRatio⁻¹ ^ 2 *
        (∑ j : Fin 3, transitionMatrixReal basePhiSqAutomaton i j * basePhiSqRightVec j) =
      basePhiSqRightVec i := by
  have hi := congrFun transitionMatrixReal_basePhiSqAutomaton_mulVec i
  rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hi
  rw [hi, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero 2 Real.goldenRatio_pos.ne')]

private theorem norm_weightedMatrix_basePhiSq_apply_le (t : ℝ) (i j : Fin 3) :
    ‖weightedMatrix basePhiSqAutomaton t i j‖ ≤
      Real.goldenRatio⁻¹ ^ 2 * transitionMatrixReal basePhiSqAutomaton i j := by
  have h := norm_weightedMatrix_apply_le basePhiSqAutomaton t i j
  rwa [perronEigenvalue_basePhiSqAutomaton_eq, ← inv_pow,
    abs_of_nonneg (pow_nonneg (inv_nonneg.mpr Real.goldenRatio_pos.le) 2)] at h

private theorem norm_weightedMatrix_basePhiSq_sub_zero_apply_le (s : ℝ) (i j : Fin 3) :
    ‖(weightedMatrix basePhiSqAutomaton s - weightedMatrix basePhiSqAutomaton 0) i j‖ ≤
      4 * Real.pi * |s| *
        (Real.goldenRatio⁻¹ ^ 2 * transitionMatrixReal basePhiSqAutomaton i j) := by
  have hdiff : (weightedMatrix basePhiSqAutomaton s - weightedMatrix basePhiSqAutomaton 0) i j =
      ((perronEigenvalue basePhiSqAutomaton : ℂ)⁻¹) * ∑ a ∈ basePhiSqAutomaton.alphabet,
        (Complex.exp (((-2 * Real.pi * (a : ℝ) * s : ℝ) : ℂ) * Complex.I) - 1) *
          (letterMatrix basePhiSqAutomaton a i j : ℂ) := by
    simp only [Matrix.sub_apply, weightedMatrix_def, Matrix.smul_apply, Matrix.sum_apply,
      Matrix.map_apply, smul_eq_mul, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [show -2 * (Real.pi : ℂ) * Complex.I * a * s =
      ((-2 * Real.pi * a * s : ℝ) : ℂ) * Complex.I by push_cast; ring]; simp [sub_mul]
  rw [hdiff, norm_mul, ← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs,
    perronEigenvalue_basePhiSqAutomaton_eq, ← inv_pow,
    abs_of_nonneg (pow_nonneg (inv_nonneg.mpr Real.goldenRatio_pos.le) 2)]
  have halph : ∀ a ∈ basePhiSqAutomaton.alphabet,
      ‖(Complex.exp (((-2 * Real.pi * (a : ℝ) * s : ℝ) : ℂ) * Complex.I) - 1) *
          (letterMatrix basePhiSqAutomaton a i j : ℂ)‖ ≤
        4 * Real.pi * |s| * letterMatrix basePhiSqAutomaton a i j := fun a ha ↦ by
    rw [norm_mul, Complex.norm_natCast]; refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have hexp : ‖Complex.exp (((-2 * Real.pi * (a : ℝ) * s : ℝ) : ℂ) * Complex.I) - 1‖ ≤
        |-2 * Real.pi * a * s| := by
      rw [mul_comm _ Complex.I, ← Real.norm_eq_abs]; exact Real.norm_exp_I_mul_ofReal_sub_one_le
    have ha2 : |(a : ℝ)| ≤ 2 := by
      simp only [basePhiSqAutomaton_alphabet, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl <;> norm_num
    refine hexp.trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_two, abs_of_pos Real.pi_pos]
    exact mul_le_mul_of_nonneg_right (by nlinarith [Real.pi_pos]) (abs_nonneg s)
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum halph))
    (by positivity)).trans_eq ?_
  rw [← Finset.mul_sum, transitionMatrixReal_def, Matrix.sum_apply]
  simp_rw [letterMatrixReal_apply]; ring

private theorem matrix_mulVec_norm_le_of_entry_le (M : Matrix (Fin 3) (Fin 3) ℂ) {a c : ℝ}
    (ha : 0 ≤ a)
    (hM : ∀ i j,
      ‖M i j‖ ≤ a * (Real.goldenRatio⁻¹ ^ 2 * transitionMatrixReal basePhiSqAutomaton i j))
    {z : Fin 3 → ℂ} (hz : ∀ j, ‖z j‖ ≤ c * basePhiSqRightVec j) (i : Fin 3) :
    ‖(M *ᵥ z) i‖ ≤ a * c * basePhiSqRightVec i := by
  have h1 : ∑ j, ‖M i j * z j‖ ≤ ∑ j, a * (Real.goldenRatio⁻¹ ^ 2 *
      transitionMatrixReal basePhiSqAutomaton i j) * (c * basePhiSqRightVec j) :=
    Finset.sum_le_sum fun j _ ↦ by
      rw [norm_mul]; exact mul_le_mul (hM i j) (hz j) (norm_nonneg _)
        (mul_nonneg ha (mul_nonneg (pow_nonneg (inv_nonneg.mpr Real.goldenRatio_pos.le) 2)
          (transitionMatrixReal_nonneg basePhiSqAutomaton i j)))
  rw [Matrix.mulVec, dotProduct]; refine (norm_sum_le _ _).trans (h1.trans_eq ?_)
  rw [← inv_sq_mul_transition_mulVec_rightVec i, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem weightedMatrix_basePhiSq_mulVec_norm_le {c : ℝ} {z : Fin 3 → ℂ}
    (hz : ∀ j, ‖z j‖ ≤ c * basePhiSqRightVec j) (t : ℝ) (i : Fin 3) :
    ‖(weightedMatrix basePhiSqAutomaton t *ᵥ z) i‖ ≤ c * basePhiSqRightVec i := by
  simpa using matrix_mulVec_norm_le_of_entry_le (weightedMatrix basePhiSqAutomaton t) (c := c)
    zero_le_one (fun i j ↦ by simpa using norm_weightedMatrix_basePhiSq_apply_le t i j) hz i

private theorem weightedMatrix_sub_zero_mulVec_norm_le {z : Fin 3 → ℂ}
    (hz : ∀ j, ‖z j‖ ≤ basePhiSqRightVec j) (s : ℝ) (i : Fin 3) :
    ‖((weightedMatrix basePhiSqAutomaton s - weightedMatrix basePhiSqAutomaton 0) *ᵥ z) i‖ ≤
      4 * Real.pi * |s| * basePhiSqRightVec i := by
  have := Real.pi_pos
  simpa using matrix_mulVec_norm_le_of_entry_le
    (weightedMatrix basePhiSqAutomaton s - weightedMatrix basePhiSqAutomaton 0) (c := 1)
    (by positivity) (norm_weightedMatrix_basePhiSq_sub_zero_apply_le s)
    (fun j ↦ by simpa using hz j) i

private theorem weightedMatrix_zero_mulVec_rightVec :
    weightedMatrix basePhiSqAutomaton 0 *ᵥ phiRightVecC = phiRightVecC := by
  have hlam : ((Real.goldenRatio ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 Real.goldenRatio_pos.ne')
  ext i; rw [Matrix.mulVec, dotProduct, weightedMatrix_zero, perronEigenvalue_basePhiSqAutomaton_eq]
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, mul_assoc]; rw [← Finset.mul_sum]
  have hsum : (∑ j : Fin 3, (transitionMatrix basePhiSqAutomaton i j : ℂ) * phiRightVecC j) =
      ((Real.goldenRatio ^ 2 : ℝ) : ℂ) * phiRightVecC i := by
    have hi := congrFun transitionMatrixReal_basePhiSqAutomaton_mulVec i
    rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hi
    simpa only [Complex.ofReal_sum, Complex.ofReal_mul, transitionMatrixReal_apply,
      Complex.ofReal_natCast, phiRightVecC] using congrArg (Complex.ofReal : ℝ → ℂ) hi
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ hlam, one_mul]

private theorem vecMul_weightedMatrix_zero_leftUnitVec :
    phiLeftUnitVecC ᵥ* weightedMatrix basePhiSqAutomaton 0 = phiLeftUnitVecC :=
  vecMul_weightedMatrix_zero_of_eig basePhiSqAutomaton isPrimitive_basePhiSqAutomaton.isIrreducible
    (perronEigenvalue_basePhiSqAutomaton_eq.symm ▸ vecMul_transitionMatrixReal_phiLeftUnitVec)

private theorem geom_sum_inv_goldenRatio_le (m : ℕ) :
    ∑ r ∈ Finset.range m, Real.goldenRatio⁻¹ ^ r ≤ Real.goldenRatio ^ 2 := by
  have hq0 : 0 ≤ Real.goldenRatio⁻¹ := inv_nonneg.mpr Real.goldenRatio_pos.le
  have hq1 : Real.goldenRatio⁻¹ < 1 := inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio
  have hsub : 1 - Real.goldenRatio⁻¹ = Real.goldenRatio⁻¹ ^ 2 := by
    nlinarith [Real.goldenRatio_sq, Real.inv_goldenRatio, Real.goldenRatio_add_goldenConj]
  rw [geom_sum_eq hq1.ne, ← neg_sub 1 (Real.goldenRatio⁻¹ ^ m), ← neg_sub 1 Real.goldenRatio⁻¹,
    neg_div_neg_eq, hsub]
  exact (div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hq0 m))
    (pow_nonneg hq0 2)).trans_eq (by rw [inv_pow, one_div, inv_inv])

private theorem four_pi_geom_sum_le (a b m : ℕ) (hba : b + 2 = a) :
    (∑ r ∈ Finset.range m, 4 * Real.pi * Real.goldenRatio⁻¹ ^ (a + r)) ≤
      4 * Real.pi * Real.goldenRatio⁻¹ ^ b := by
  simp_rw [pow_add, ← mul_assoc, ← Finset.mul_sum]
  have h1 : Real.goldenRatio⁻¹ ^ (b + 2) * Real.goldenRatio ^ 2 = Real.goldenRatio⁻¹ ^ b := by
    rw [pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ Real.goldenRatio_pos.ne', one_pow, mul_one]
  exact (mul_le_mul_of_nonneg_left (geom_sum_inv_goldenRatio_le m)
    (by have := Real.pi_pos.le; positivity)).trans_eq (by rw [← hba, mul_assoc, h1])

private noncomputable def tailProd (K : ℕ) : ℕ → Matrix (Fin 3) (Fin 3) ℂ
  | 0 => 1
  | m + 1 =>
    tailProd K m * weightedMatrix basePhiSqAutomaton (Real.goldenRatio ^ (-((K + m : ℕ) + 1 : ℤ)))

private theorem partialWeightedProduct_add (K m : ℕ) :
    partialWeightedProduct basePhiSqAutomaton Real.goldenRatio 1 (K + m) =
      partialWeightedProduct basePhiSqAutomaton Real.goldenRatio 1 K * tailProd K m := by
  induction m with
  | zero => simp [tailProd]
  | succ m ih => rw [← Nat.add_assoc, partialWeightedProduct_succ, mul_one, ih, tailProd, mul_assoc]

private theorem norm_tailProd_mulVec_le {c : ℝ} {z : Fin 3 → ℂ}
    (hz : ∀ j, ‖z j‖ ≤ c * basePhiSqRightVec j) (K m : ℕ) (i : Fin 3) :
    ‖(tailProd K m *ᵥ z) i‖ ≤ c * basePhiSqRightVec i := by
  induction m generalizing z with
  | zero => simpa [tailProd] using hz i
  | succ m ih =>
    rw [tailProd, ← Matrix.mulVec_mulVec]; exact ih (weightedMatrix_basePhiSq_mulVec_norm_le hz _)

private theorem norm_partialWeightedProduct_mulVec_le {c : ℝ} {z : Fin 3 → ℂ}
    (hz : ∀ j, ‖z j‖ ≤ c * basePhiSqRightVec j) (K : ℕ) (i : Fin 3) :
    ‖(partialWeightedProduct basePhiSqAutomaton Real.goldenRatio 1 K *ᵥ z) i‖ ≤
      c * basePhiSqRightVec i := by
  have h0 := partialWeightedProduct_add 0 K
  simp only [zero_add, partialWeightedProduct_zero, Matrix.one_mul] at h0
  rw [h0]; exact norm_tailProd_mulVec_le hz 0 K i

private theorem norm_phiRightVecC (i : Fin 3) : ‖phiRightVecC i‖ = basePhiSqRightVec i := by
  dsimp [phiRightVecC]; rw [Complex.norm_real, Real.norm_of_nonneg (basePhiSqRightVec_pos i).le]

private theorem norm_tailProd_sub_self_mulVec_le {K : ℕ} (hK : 1 ≤ K) (m : ℕ) (i : Fin 3) :
    ‖(tailProd K m *ᵥ phiRightVecC - phiRightVecC) i‖ ≤
      4 * Real.pi * Real.goldenRatio⁻¹ ^ (K - 1) * basePhiSqRightVec i := by
  have hsum_le : ∀ m i, ‖(tailProd K m *ᵥ phiRightVecC - phiRightVecC) i‖ ≤
      (∑ r ∈ Finset.range m, 4 * Real.pi * Real.goldenRatio⁻¹ ^ ((K + 1) + r)) *
        basePhiSqRightVec i := by
    intro m; induction m with
    | zero => intro i; simp [tailProd]
    | succ m ih =>
      intro i; let s : ℝ := Real.goldenRatio ^ (-((K + m : ℕ) + 1 : ℤ))
      have hs_abs : |s| = Real.goldenRatio⁻¹ ^ (K + m + 1) := by
        dsimp only [s]; rw [← Nat.cast_one, ← Nat.cast_add, zpow_neg, zpow_natCast, ← inv_pow,
          abs_of_nonneg (pow_nonneg (inv_nonneg.mpr Real.goldenRatio_pos.le) _)]
      have hdecomp : tailProd K (m + 1) *ᵥ phiRightVecC - phiRightVecC =
          tailProd K m *ᵥ (weightedMatrix basePhiSqAutomaton s *ᵥ phiRightVecC - phiRightVecC) +
            (tailProd K m *ᵥ phiRightVecC - phiRightVecC) := by
        simp only [tailProd, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub]; abel
      have hstep : ∀ j, ‖(weightedMatrix basePhiSqAutomaton s *ᵥ phiRightVecC - phiRightVecC) j‖ ≤
          (4 * Real.pi * Real.goldenRatio⁻¹ ^ ((K + 1) + m)) * basePhiSqRightVec j := fun j ↦ by
        rw [show weightedMatrix basePhiSqAutomaton s *ᵥ phiRightVecC - phiRightVecC =
            (weightedMatrix basePhiSqAutomaton s - weightedMatrix basePhiSqAutomaton 0) *ᵥ
              phiRightVecC by rw [Matrix.sub_mulVec, weightedMatrix_zero_mulVec_rightVec],
          show (K + 1) + m = K + m + 1 by omega]
        simpa [hs_abs] using weightedMatrix_sub_zero_mulVec_norm_le
          (fun l ↦ (norm_phiRightVecC l).le) s j
      rw [hdecomp, Pi.add_apply]
      exact (norm_add_le _ _).trans ((add_le_add (norm_tailProd_mulVec_le hstep K m i)
        (ih i)).trans_eq (by rw [Finset.sum_range_succ, add_mul, add_comm]))
  exact (hsum_le m i).trans (mul_le_mul_of_nonneg_right
    (four_pi_geom_sum_le (K + 1) (K - 1) m (by omega)) (basePhiSqRightVec_pos i).le)

private theorem norm_infiniteWeightedProduct_one_sub_partial_mulVec_le {K : ℕ} (hK : 1 ≤ K)
    (i : Fin 3) :
    ‖((infiniteWeightedProduct basePhiSqAutomaton Real.goldenRatio 1 -
          partialWeightedProduct basePhiSqAutomaton Real.goldenRatio 1 K) *ᵥ phiRightVecC) i‖ ≤
      4 * Real.pi * Real.goldenRatio⁻¹ ^ (K - 1) * basePhiSqRightVec i := by
  have hcont : Continuous (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦
      ‖((M - partialWeightedProduct basePhiSqAutomaton Real.goldenRatio 1 K) *ᵥ
        phiRightVecC) i‖) := continuous_norm.comp ((continuous_apply i).comp
    ((continuous_id.sub continuous_const).matrix_mulVec continuous_const))
  have hprod : Tendsto
      (fun m ↦ partialWeightedProduct basePhiSqAutomaton Real.goldenRatio 1 (K + m)) atTop
      (nhds (infiniteWeightedProduct basePhiSqAutomaton Real.goldenRatio 1)) := by
    simpa only [Function.comp_def, Nat.add_comm K] using
      (tendsto_partialWeightedProduct basePhiSqAutomaton isPrimitive_basePhiSqAutomaton
        Real.one_lt_goldenRatio 1).comp (tendsto_add_atTop_nat K)
  refine le_of_tendsto (hcont.continuousAt.tendsto.comp hprod) (Filter.Eventually.of_forall
    fun m ↦ ?_)
  dsimp only [Function.comp_def]
  rw [Matrix.sub_mulVec, partialWeightedProduct_add, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_sub]
  exact norm_partialWeightedProduct_mulVec_le (norm_tailProd_sub_self_mulVec_le hK m) K i

private theorem norm_measureFourier_one_sub_partial_le {K : ℕ} (hK : 1 ≤ K) :
    ‖measureFourier (erdosMeasure basePhiSqAutomaton Real.goldenRatio) 1 -
        phiLeftUnitVecC ⬝ᵥ
          (partialWeightedProduct basePhiSqAutomaton Real.goldenRatio 1 K *ᵥ phiRightVecC)‖ ≤
      4 * Real.pi * Real.goldenRatio⁻¹ ^ (K - 1) := by
  rw [measureFourier_basePhiSq_eq_phiLeftUnitVec_dotProduct 1, ← dotProduct_sub,
    ← Matrix.sub_mulVec]
  exact norm_phiLeftUnitVecC_dotProduct_le
    (norm_infiniteWeightedProduct_one_sub_partial_mulVec_le hK)

private def lucasInt : ℕ → ℤ
  | 0 => 2 | 1 => 1 | n + 2 => lucasInt (n + 1) + lucasInt n

private theorem goldenRatio_pow_add_neg_inv_pow (n : ℕ) :
    Real.goldenRatio ^ n + (-Real.goldenRatio⁻¹) ^ n = (lucasInt n : ℝ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [lucasInt]; norm_num
  | one => simp only [pow_one, lucasInt, Int.cast_one]
           linarith [Real.inv_goldenRatio, Real.goldenRatio_add_goldenConj]
  | more k ih0 ih1 =>
    rw [show Real.goldenRatio ^ (k + 2) = Real.goldenRatio ^ (k + 1) + Real.goldenRatio ^ k by
        linear_combination Real.goldenRatio ^ k * Real.goldenRatio_sq,
      show (-Real.goldenRatio⁻¹) ^ (k + 2) =
          (-Real.goldenRatio⁻¹) ^ (k + 1) + (-Real.goldenRatio⁻¹) ^ k by
        rw [Real.inv_goldenRatio, neg_neg]
        linear_combination Real.goldenConj ^ k * Real.goldenConj_sq, lucasInt, Int.cast_add]
    linarith

private theorem goldenRatio_pow_eq_neg_inv_add_lucas (j : ℕ) :
    Real.goldenRatio ^ j = (-1 : ℝ) ^ (j + 1) * Real.goldenRatio⁻¹ ^ j + (lucasInt j : ℝ) := by
  have h := goldenRatio_pow_add_neg_inv_pow j
  have hneg : -(-Real.goldenRatio⁻¹) ^ j = (-1 : ℝ) ^ (j + 1) * Real.goldenRatio⁻¹ ^ j := by
    rw [neg_eq_neg_one_mul (Real.goldenRatio⁻¹), mul_pow, pow_succ']; ring
  linarith

private theorem weightedMatrix_goldenRatio_pow (j : ℕ) :
    weightedMatrix basePhiSqAutomaton (Real.goldenRatio ^ j) =
      weightedMatrix basePhiSqAutomaton ((-1 : ℝ) ^ (j + 1) * Real.goldenRatio⁻¹ ^ j) := by
  rw [goldenRatio_pow_eq_neg_inv_add_lucas, weightedMatrix_add_int]

private noncomputable def phiPowerLeft : ℕ → Matrix (Fin 3) (Fin 3) ℂ
  | 0 => 1
  | n + 1 => weightedMatrix basePhiSqAutomaton (Real.goldenRatio ^ n) * phiPowerLeft n

private noncomputable def tailPhiPowerLeft (N : ℕ) : ℕ → Matrix (Fin 3) (Fin 3) ℂ
  | 0 => 1
  | d + 1 => weightedMatrix basePhiSqAutomaton (Real.goldenRatio ^ (N + d)) * tailPhiPowerLeft N d

private theorem infiniteWeightedProduct_goldenRatio_pow (n : ℕ) :
    infiniteWeightedProduct basePhiSqAutomaton Real.goldenRatio (Real.goldenRatio ^ n) =
      phiPowerLeft n * infiniteWeightedProduct basePhiSqAutomaton Real.goldenRatio 1 := by
  induction n with
  | zero => simp [phiPowerLeft]
  | succ n ih =>
    rw [pow_succ', infiniteWeightedProduct_mul_self basePhiSqAutomaton
      isPrimitive_basePhiSqAutomaton Real.one_lt_goldenRatio, ih, phiPowerLeft, mul_assoc]

private theorem phiPowerLeft_add (N d : ℕ) :
    phiPowerLeft (N + d) = tailPhiPowerLeft N d * phiPowerLeft N := by
  induction d with
  | zero => simp [tailPhiPowerLeft]
  | succ d ih => rw [← Nat.add_assoc, phiPowerLeft, ih, tailPhiPowerLeft, mul_assoc]

private theorem norm_phiPowerLeft_mulVec_le {c : ℝ} {z : Fin 3 → ℂ}
    (hz : ∀ j, ‖z j‖ ≤ c * basePhiSqRightVec j) (N : ℕ) (i : Fin 3) :
    ‖(phiPowerLeft N *ᵥ z) i‖ ≤ c * basePhiSqRightVec i := by
  induction N generalizing i with
  | zero => simpa [phiPowerLeft] using hz i
  | succ N ih =>
    rw [phiPowerLeft, ← Matrix.mulVec_mulVec]; exact weightedMatrix_basePhiSq_mulVec_norm_le ih _ i

private theorem norm_tailPhiPowerLeft_mulVec_le {z : Fin 3 → ℂ}
    (hz : ∀ j, ‖z j‖ ≤ basePhiSqRightVec j) (N d : ℕ) (i : Fin 3) :
    ‖(tailPhiPowerLeft N d *ᵥ z) i‖ ≤ basePhiSqRightVec i := by
  induction d generalizing i with
  | zero => simpa [tailPhiPowerLeft] using hz i
  | succ d ih =>
    rw [tailPhiPowerLeft, ← Matrix.mulVec_mulVec]
    simpa only [one_mul] using
      weightedMatrix_basePhiSq_mulVec_norm_le (c := 1) (fun j ↦ by simpa using ih j) _ i

private theorem norm_infiniteWeightedProduct_one_mulVec_rightVec_le (i : Fin 3) :
    ‖(infiniteWeightedProduct basePhiSqAutomaton Real.goldenRatio 1 *ᵥ phiRightVecC) i‖ ≤
      basePhiSqRightVec i := by
  have hcont : Continuous (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ ‖(M *ᵥ phiRightVecC) i‖) :=
    continuous_norm.comp ((continuous_apply i).comp (continuous_id.matrix_mulVec continuous_const))
  refine le_of_tendsto (hcont.continuousAt.tendsto.comp (tendsto_partialWeightedProduct
    basePhiSqAutomaton isPrimitive_basePhiSqAutomaton Real.one_lt_goldenRatio 1))
    (Filter.Eventually.of_forall fun m ↦ ?_)
  simpa [norm_phiRightVecC] using
    norm_partialWeightedProduct_mulVec_le (c := 1) (fun j ↦ by simp [norm_phiRightVecC]) m i

private theorem norm_torusFourierCoeff_sub_approx_le {N K : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K) :
    ‖torusFourierCoeff (torusMeasure basePhiSqAutomaton TauCeti.isPisot_goldenRatio)
          goldenModeOne -
        phiLeftUnitVecC ⬝ᵥ
          (phiPowerLeft N *ᵥ
            (partialWeightedProduct basePhiSqAutomaton Real.goldenRatio 1 K *ᵥ phiRightVecC))‖ ≤
      4 * Real.pi * (Real.goldenRatio⁻¹ ^ (N - 2) + Real.goldenRatio⁻¹ ^ (K - 1)) := by
  let Pinf := infiniteWeightedProduct basePhiSqAutomaton Real.goldenRatio 1
  let PK := partialWeightedProduct basePhiSqAutomaton Real.goldenRatio 1 K
  let approx : ℂ := phiLeftUnitVecC ⬝ᵥ (phiPowerLeft N *ᵥ (PK *ᵥ phiRightVecC))
  let mid : ℂ := phiLeftUnitVecC ⬝ᵥ (phiPowerLeft N *ᵥ (Pinf *ᵥ phiRightVecC))
  have hpart1 : ∀ d : ℕ,
      ‖phiLeftUnitVecC ⬝ᵥ (phiPowerLeft (N + d) *ᵥ (Pinf *ᵥ phiRightVecC)) - mid‖ ≤
        4 * Real.pi * Real.goldenRatio⁻¹ ^ (N - 2) := fun d ↦ by
    let z0 : Fin 3 → ℂ := phiPowerLeft N *ᵥ (Pinf *ᵥ phiRightVecC)
    have hz0 : ∀ j, ‖z0 j‖ ≤ basePhiSqRightVec j := fun j ↦ by
      simpa using norm_phiPowerLeft_mulVec_le (c := 1)
        (fun l ↦ by simpa using norm_infiniteWeightedProduct_one_mulVec_rightVec_le l) N j
    let f : ℕ → ℂ := fun r ↦ phiLeftUnitVecC ⬝ᵥ (tailPhiPowerLeft N r *ᵥ z0)
    have hsum_step : ‖f d - f 0‖ ≤
        ∑ r ∈ Finset.range d, 4 * Real.pi * Real.goldenRatio⁻¹ ^ (N + r) := by
      induction d with
      | zero => simp
      | succ d ih =>
        let s : ℝ := (-1 : ℝ) ^ (N + d + 1) * Real.goldenRatio⁻¹ ^ (N + d)
        have hdiff_eq : f (d + 1) - f d = phiLeftUnitVecC ⬝ᵥ ((weightedMatrix basePhiSqAutomaton s -
              weightedMatrix basePhiSqAutomaton 0) *ᵥ (tailPhiPowerLeft N d *ᵥ z0)) := by
          dsimp only [f, s]; rw [tailPhiPowerLeft, ← Matrix.mulVec_mulVec,
            weightedMatrix_goldenRatio_pow, Matrix.sub_mulVec, dotProduct_sub]
          congr 1; conv_rhs => rw [Matrix.dotProduct_mulVec, vecMul_weightedMatrix_zero_leftUnitVec]
        have hs_abs : |s| = Real.goldenRatio⁻¹ ^ (N + d) := by
          dsimp only [s]; rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_nonneg (pow_nonneg (inv_nonneg.mpr Real.goldenRatio_pos.le) _)]
        have hstep := norm_phiLeftUnitVecC_dotProduct_le
          (weightedMatrix_sub_zero_mulVec_norm_le (norm_tailPhiPowerLeft_mulVec_le hz0 N d) s)
        rw [hs_abs, ← hdiff_eq] at hstep; rw [Finset.sum_range_succ]
        exact (norm_sub_le_norm_sub_add_norm_sub (f (d + 1)) (f d) (f 0)).trans
          ((add_le_add hstep ih).trans_eq (add_comm _ _))
    dsimp only [f, tailPhiPowerLeft] at hsum_step; rw [Matrix.one_mulVec] at hsum_step
    dsimp only [z0, mid]; rw [phiPowerLeft_add, ← Matrix.mulVec_mulVec]
    exact hsum_step.trans (four_pi_geom_sum_le N (N - 2) d (by omega))
  have hpart2 : ‖mid - approx‖ ≤ 4 * Real.pi * Real.goldenRatio⁻¹ ^ (K - 1) := by
    dsimp only [mid, approx, Pinf, PK]; rw [← dotProduct_sub, ← Matrix.mulVec_sub]
    exact norm_phiLeftUnitVecC_dotProduct_le (norm_phiPowerLeft_mulVec_le (fun j ↦ by
      simpa [Matrix.sub_mulVec] using
        norm_infiniteWeightedProduct_one_sub_partial_mulVec_le hK j) N)
  refine le_of_tendsto ((tendsto_measureFourier_erdosMeasure_basePhiSqAutomaton_pow.comp
    (tendsto_add_atTop_nat N)).sub_const approx).norm (Filter.Eventually.of_forall fun d ↦ ?_)
  dsimp only [Function.comp_def]
  rw [Nat.add_comm d N,
    measureFourier_basePhiSq_eq_phiLeftUnitVec_dotProduct (Real.goldenRatio ^ (N + d)),
    infiniteWeightedProduct_goldenRatio_pow, ← Matrix.mulVec_mulVec]
  exact (norm_sub_le_norm_sub_add_norm_sub _ mid approx).trans (by linarith [hpart1 d, hpart2])

/-! ### 5. Scaled integer Taylor interval arithmetic and `decide` verification -/

private def S8 : ℤ := 100000000
private def S15 : ℤ := 1000000000000000
private abbrev IV : Type := ℤ × ℤ
private abbrev CV : Type := IV × IV
private abbrev CV2 : Type := CV × CV

private def InIV (x : ℝ) (I : IV) : Prop :=
  (I.1 : ℝ) ≤ x * (S8 : ℝ) ∧ x * (S8 : ℝ) ≤ (I.2 : ℝ)
private def InCV (z : ℂ) (C : CV) : Prop := InIV z.re C.1 ∧ InIV z.im C.2
private def InCV2 (w : Fin 3 → ℂ) (B : CV2) : Prop :=
  InCV (w 0) B.1 ∧ InCV (w 1) B.1 ∧ InCV (w 2) B.2

private theorem int_div_le {a b : ℤ} (hb : 0 < b) : ((a / b : ℤ) : ℝ) ≤ (a : ℝ) / (b : ℝ) :=
  (le_div_iff₀ (Int.cast_pos.mpr hb)).mpr (by exact_mod_cast Int.ediv_mul_le a hb.ne')

private theorem le_int_cdiv {a b : ℤ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((-((-a) / b) : ℤ) : ℝ) := by
  have h : a ≤ -((-a) / b) * b := by have := Int.ediv_mul_le (-a) hb.ne'; linarith
  exact (div_le_iff₀ (Int.cast_pos.mpr hb)).mpr (by exact_mod_cast h)

private def ivAdd (I J : IV) : IV := (I.1 + J.1, I.2 + J.2)
private def ivSub (I J : IV) : IV := (I.1 - J.2, I.2 - J.1)
private def ivNeg (I : IV) : IV := (-I.2, -I.1)
private def ivDivNat (I : IV) (n : ℕ) : IV := (I.1 / (n : ℤ), -((-I.2) / (n : ℤ)))
private def ivMul (I J : IV) : IV :=
  let p1 := I.1 * J.1; let p2 := I.1 * J.2; let p3 := I.2 * J.1; let p4 := I.2 * J.2
  (min (min p1 p2) (min p3 p4) / S8, -((-max (max p1 p2) (max p3 p4)) / S8))

private theorem ivAdd_sound {x y : ℝ} {I J : IV} (hx : InIV x I) (hy : InIV y J) :
    InIV (x + y) (ivAdd I J) := by
  dsimp [InIV, ivAdd]; push_cast; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
private theorem ivSub_sound {x y : ℝ} {I J : IV} (hx : InIV x I) (hy : InIV y J) :
    InIV (x - y) (ivSub I J) := by
  dsimp [InIV, ivSub]; push_cast; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
private theorem ivNeg_sound {x : ℝ} {I : IV} (hx : InIV x I) : InIV (-x) (ivNeg I) := by
  dsimp [InIV, ivNeg]; push_cast; constructor <;> linarith [hx.1, hx.2]

private theorem ivDivNat_sound {x : ℝ} {I : IV} (n : ℕ) (hn : 0 < n) (hx : InIV x I) :
    InIV (x / (n : ℝ)) (ivDivNat I n) := by
  dsimp [InIV, ivDivNat]
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn; have hnz : (0 : ℤ) < n := Int.natCast_pos.mpr hn
  rw [show x / (n : ℝ) * S8 = x * S8 / n by ring]
  exact ⟨(int_div_le hnz).trans (by simpa using div_le_div_of_nonneg_right hx.1 hnr.le),
    (div_le_div_of_nonneg_right hx.2 hnr.le).trans (by simpa using le_int_cdiv hnz)⟩

private theorem mul_between {z u v w : ℝ} (hu : u ≤ w ∧ w ≤ v) :
    min (z * u) (z * v) ≤ z * w ∧ z * w ≤ max (z * u) (z * v) := by
  rcases le_total 0 z with hz | hz
  · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_left hu.1 hz),
      le_max_of_le_right (mul_le_mul_of_nonneg_left hu.2 hz)⟩
  · exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_left hu.2 hz),
      le_max_of_le_left (mul_le_mul_of_nonpos_left hu.1 hz)⟩

private theorem ivMul_sound {x y : ℝ} {I J : IV} (hx : InIV x I) (hy : InIV y J) :
    InIV (x * y) (ivMul I J) := by
  have hxy := mul_between (z := y * S8) hx; simp_rw [mul_comm (y * S8)] at hxy
  have ha := mul_between (z := (I.1 : ℝ)) hy; have hb := mul_between (z := (I.2 : ℝ)) hy
  have hS8 : (0 : ℤ) < S8 := by decide
  have hprod : (x * S8) * (y * S8) / S8 = x * y * S8 := by field_simp
  dsimp [InIV, ivMul]; refine ⟨(int_div_le hS8).trans ?_, le_trans ?_ (le_int_cdiv hS8)⟩
  · rw [← hprod]; push_cast
    exact div_le_div_of_nonneg_right ((min_le_min ha.1 hb.1).trans hxy.1) (Int.cast_pos.mpr hS8).le
  · rw [← hprod]; push_cast
    exact div_le_div_of_nonneg_right (hxy.2.trans (max_le_max ha.2 hb.2)) (Int.cast_pos.mpr hS8).le

private def cAdd (z w : CV) : CV := (ivAdd z.1 w.1, ivAdd z.2 w.2)
private def cConj (z : CV) : CV := (z.1, ivNeg z.2)
private def cScaleReal (r : IV) (z : CV) : CV := (ivMul r z.1, ivMul r z.2)
private def cMul (z w : CV) : CV :=
  (ivSub (ivMul z.1 w.1) (ivMul z.2 w.2), ivAdd (ivMul z.1 w.2) (ivMul z.2 w.1))

private theorem cAdd_sound {z w : ℂ} {A B : CV} (hz : InCV z A) (hw : InCV w B) :
    InCV (z + w) (cAdd A B) := ⟨ivAdd_sound hz.1 hw.1, ivAdd_sound hz.2 hw.2⟩
private theorem cConj_sound {z : ℂ} {A : CV} (hz : InCV z A) :
    InCV (starRingEnd ℂ z) (cConj A) := by
  dsimp [InCV, cConj]; exact ⟨by simpa using hz.1, by simpa using ivNeg_sound hz.2⟩
private theorem cScaleReal_sound {r : ℝ} {z : ℂ} {R : IV} {A : CV}
    (hr : InIV r R) (hz : InCV z A) : InCV ((r : ℂ) * z) (cScaleReal R A) := by
  dsimp [InCV, cScaleReal]
  exact ⟨by simpa using ivMul_sound hr hz.1, by simpa using ivMul_sound hr hz.2⟩
private theorem cMul_sound {z w : ℂ} {A B : CV} (hz : InCV z A) (hw : InCV w B) :
    InCV (z * w) (cMul A B) :=
  ⟨by rw [Complex.mul_re]; exact ivSub_sound (ivMul_sound hz.1 hw.1) (ivMul_sound hz.2 hw.2),
   by rw [Complex.mul_im]; exact ivAdd_sound (ivMul_sound hz.1 hw.2) (ivMul_sound hz.2 hw.1)⟩

private def phiLo15 : ℤ := 1618033988749894
private def phiHi15 : ℤ := 1618033988749895
private def piLo15 : ℤ := 3141592653589793
private def piHi15 : ℤ := 3141592653589794

private theorem goldenRatio_bounds15 :
    (phiLo15 : ℝ) / S15 ≤ Real.goldenRatio ∧ Real.goldenRatio ≤ (phiHi15 : ℝ) / S15 := by
  have hsq := Real.goldenRatio_sq; have h1 := Real.one_lt_goldenRatio
  have hlo : ((phiLo15 : ℝ) / S15) ^ 2 ≤ (phiLo15 : ℝ) / S15 + 1 := by norm_num [phiLo15, S15]
  have hhi : (phiHi15 : ℝ) / S15 + 1 ≤ ((phiHi15 : ℝ) / S15) ^ 2 := by norm_num [phiHi15, S15]
  have hlo_p : (0 : ℝ) < (phiLo15 : ℝ) / S15 + Real.goldenRatio - 1 := by
    norm_num [phiLo15, S15]; linarith
  have hhi_p : (0 : ℝ) < Real.goldenRatio + (phiHi15 : ℝ) / S15 - 1 := by
    norm_num [phiHi15, S15]; linarith
  exact ⟨by nlinarith, by nlinarith⟩

private theorem pi_bounds15 :
    (piLo15 : ℝ) / S15 ≤ Real.pi ∧ Real.pi ≤ (piHi15 : ℝ) / S15 := by
  norm_num [piLo15, piHi15, S15]; constructor <;> linarith [Real.pi_gt_d20, Real.pi_lt_d20]

private theorem inv_goldenRatio_le_bound : Real.goldenRatio⁻¹ ≤ 0.618034 := by
  have hb := goldenRatio_bounds15; norm_num [phiHi15, S15] at hb
  linarith [hb.2, Real.inv_goldenRatio, Real.goldenRatio_add_goldenConj]

private theorem pi_le_bound : Real.pi ≤ 3.141593 := by
  have hpi := pi_bounds15; norm_num [piHi15, S15] at hpi; linarith [hpi.2]

private def phiIv : IV := (161803398, 161803399)
private def lamInvIv : IV := (38196601, 38196602)
private def dotInvIv : IV := (17082039, 17082040)

private theorem inIV_goldenRatio : InIV Real.goldenRatio phiIv := by
  have hb := goldenRatio_bounds15
  norm_num [InIV, phiIv, phiLo15, phiHi15, S8, S15] at hb ⊢; constructor <;> linarith

private theorem inIV_inv_sq_goldenRatio : InIV (Real.goldenRatio⁻¹ ^ 2) lamInvIv := by
  have hb := goldenRatio_bounds15
  have heq : Real.goldenRatio⁻¹ ^ 2 = 2 - Real.goldenRatio := by
    nlinarith [Real.goldenRatio_sq, Real.inv_goldenRatio, Real.goldenRatio_add_goldenConj]
  rw [heq]; norm_num [InIV, lamInvIv, phiLo15, phiHi15, S8, S15] at hb ⊢; constructor <;> linarith

private theorem inIV_dotInv : InIV ((3 * Real.goldenRatio + 1)⁻¹) dotInvIv := by
  have hb := goldenRatio_bounds15
  have hden_lo : 0 < 3 * ((phiLo15 : ℝ) / S15) + 1 := by norm_num [phiLo15, S15]
  have hden_hi : 0 < 3 * ((phiHi15 : ℝ) / S15) + 1 := by norm_num [phiHi15, S15]
  have hden_phi : 0 < 3 * Real.goldenRatio + 1 := by linarith [Real.goldenRatio_pos]
  have hinv_lo := (inv_le_inv₀ hden_hi hden_phi).mpr (by linarith [hb.2])
  have hinv_hi := (inv_le_inv₀ hden_phi hden_lo).mpr (by linarith [hb.1])
  norm_num [InIV, dotInvIv, phiLo15, phiHi15, S8, S15] at hinv_lo hinv_hi ⊢
  constructor <;> linarith

private def fibPair : ℕ → ℤ × ℤ
  | 0 => (0, 1)
  | n + 1 => let p := fibPair n; (p.2, p.1 + p.2)

private def fibTab : ℕ → ℤ × ℤ
  | 0 => (0, 1) | 1 => (1, 1) | 2 => (1, 2) | 3 => (2, 3) | 4 => (3, 5) | 5 => (5, 8)
  | 6 => (8, 13) | 7 => (13, 21) | 8 => (21, 34) | 9 => (34, 55) | 10 => (55, 89)
  | 11 => (89, 144) | 12 => (144, 233) | 13 => (233, 377) | 14 => (377, 610)
  | 15 => (610, 987) | 16 => (987, 1597) | 17 => (1597, 2584) | 18 => (2584, 4181)
  | 19 => (4181, 6765) | 20 => (6765, 10946) | 21 => (10946, 17711) | 22 => (17711, 28657)
  | 23 => (28657, 46368) | 24 => (46368, 75025) | _ => (0, 0)

private theorem fibTab_succ :
    ∀ k : Fin 24, fibTab (k.1 + 1) = let p := fibTab k.1; (p.2, p.1 + p.2) := by decide

private theorem fibTab_eq_fibPair {m : ℕ} (hm : m ≤ 24) : fibTab m = fibPair m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hk := fibTab_succ ⟨m, hm⟩; dsimp only at hk; rw [hk, ih (Nat.le_of_succ_le hm), fibPair]

private theorem inv_goldenRatio_pow_eq_fibPair (m : ℕ) :
    Real.goldenRatio⁻¹ ^ m =
      (-1 : ℝ) ^ m * ((fibPair m).2 - Real.goldenRatio * (fibPair m).1) := by
  induction m with
  | zero => simp [fibPair]
  | succ m ih =>
    have hstep : Real.goldenRatio⁻¹ * ((fibPair m).2 - Real.goldenRatio * (fibPair m).1) =
        -((fibPair (m + 1)).2 - Real.goldenRatio * (fibPair (m + 1)).1) := by
      have hinv : Real.goldenRatio⁻¹ = Real.goldenRatio - 1 := by
        linarith [Real.inv_goldenRatio, Real.goldenRatio_add_goldenConj]
      dsimp only [fibPair]; push_cast
      rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ Real.goldenRatio_pos.ne', one_mul, hinv]; ring
    rw [pow_succ', ih, pow_succ' (-1 : ℝ) m]; linear_combination (-1 : ℝ) ^ m * hstep

private def dLo (m : ℕ) : ℤ :=
  let p := fibTab m
  if m % 2 = 0 then p.2 * S15 - phiHi15 * p.1 else phiLo15 * p.1 - p.2 * S15
private def dHi (m : ℕ) : ℤ :=
  let p := fibTab m
  if m % 2 = 0 then p.2 * S15 - phiLo15 * p.1 else phiHi15 * p.1 - p.2 * S15
private def thetaIv (m : ℕ) : IV :=
  let den := 8 * S15 * S15
  (piLo15 * dLo m * S8 / den, -((-(piHi15 * dHi m * S8)) / den))

private theorem dLo_nonneg_of_le24 : ∀ k : Fin 24, 0 ≤ dLo (k.1 + 1) := by decide
private theorem fibTab_fst_nonneg : ∀ k : Fin 25, 0 ≤ (fibTab k.1).1 := by decide

private theorem d_bounds {m : ℕ} (hm : m ≤ 24) :
    (dLo m : ℝ) ≤ Real.goldenRatio⁻¹ ^ m * S15 ∧
      Real.goldenRatio⁻¹ ^ m * S15 ≤ dHi m := by
  have hb := goldenRatio_bounds15
  have hfib := inv_goldenRatio_pow_eq_fibPair m; rw [← fibTab_eq_fibPair hm] at hfib
  have ha_nn : (0 : ℝ) ≤ (fibTab m).1 :=
    Int.cast_nonneg (fibTab_fst_nonneg ⟨m, Nat.lt_succ_of_le hm⟩)
  have hS15 : (0 : ℝ) < S15 := by norm_num [S15]
  have hphi_mul_lo := mul_le_mul_of_nonneg_right ((div_le_iff₀ hS15).mp hb.1) ha_nn
  have hphi_mul_hi := mul_le_mul_of_nonneg_right ((le_div_iff₀ hS15).mp hb.2) ha_nn
  rw [hfib]; by_cases heven : m % 2 = 0 <;> simp only [dLo, dHi, heven, ↓reduceIte]
  · rw [(Nat.even_iff.mpr heven).neg_one_pow, one_mul]; push_cast; constructor <;> linarith
  · rw [(Nat.odd_iff.mpr (by omega)).neg_one_pow]; push_cast; constructor <;> linarith

private theorem inIV_theta {m : ℕ} (hm1 : 1 ≤ m) (hm24 : m ≤ 24) :
    InIV (Real.pi * Real.goldenRatio⁻¹ ^ m / 8) (thetaIv m) := by
  have hd := d_bounds hm24; have hpi := pi_bounds15
  have hd_nn : (0 : ℝ) ≤ dLo m := Int.cast_nonneg <| by
    have hk := dLo_nonneg_of_le24 ⟨m - 1, by omega⟩; rwa [show m - 1 + 1 = m by omega] at hk
  have hS15 : (0 : ℝ) < S15 := Int.cast_pos.mpr (by decide)
  have hpi_lo : (piLo15 : ℝ) ≤ Real.pi * S15 := (div_le_iff₀ hS15).mp hpi.1
  have hpi_hi : Real.pi * S15 ≤ piHi15 := (le_div_iff₀ hS15).mp hpi.2
  have hden : (0 : ℤ) < 8 * S15 * S15 := by decide
  have heq : Real.pi * Real.goldenRatio⁻¹ ^ m / 8 * S8 =
      (Real.pi * S15) * (Real.goldenRatio⁻¹ ^ m * S15) * S8 / ((8 * S15 * S15 : ℤ) : ℝ) := by
    have := hS15.ne'; push_cast; field_simp
  have hcast : ((8 * S15 * S15 : ℤ) : ℝ) = 8 * (S15 : ℝ) * S15 := by push_cast; rfl
  dsimp [InIV, thetaIv]; rw [heq]
  refine ⟨(int_div_le hden).trans ?_, le_trans ?_ (le_int_cdiv hden)⟩ <;> [push_cast; push_cast]
    <;> rw [← hcast]
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul hpi_lo hd.1 hd_nn
      ((Int.cast_nonneg (by decide : (0 : ℤ) ≤ piLo15)).trans hpi_lo))
      (Int.cast_pos.mpr (by decide : (0 : ℤ) < S8)).le) (Int.cast_pos.mpr hden).le
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul hpi_hi hd.2
      (by have := Real.goldenRatio_pos.le; positivity)
      (((Int.cast_nonneg (by decide : (0 : ℤ) ≤ piLo15)).trans hpi_lo).trans hpi_hi))
      (Int.cast_pos.mpr (by decide : (0 : ℤ) < S8)).le) (Int.cast_pos.mpr hden).le

private def expNegITaylor (th : IV) : CV :=
  let t1 := th; let t2 := ivMul t1 t1; let t3 := ivMul t2 t1; let t4 := ivMul t2 t2
  let t5 := ivMul t4 t1; let t6 := ivMul t3 t3; let t7 := ivMul t6 t1
  let re := ivSub (ivAdd (S8, S8) (ivDivNat t4 24)) (ivAdd (ivDivNat t2 2) (ivDivNat t6 720))
  let im := ivSub (ivAdd (ivDivNat t3 6) (ivDivNat t7 5040)) (ivAdd t1 (ivDivNat t5 120))
  ((re.1 - 1, re.2 + 1), (im.1 - 1, im.2 + 1))

private def zPosRaw (m : ℕ) : CV :=
  let z0 := expNegITaylor (thetaIv m)
  let z1 := cMul z0 z0; let z2 := cMul z1 z1; let z3 := cMul z2 z2; cMul z3 z3

private theorem taylor7_sum_re_im (θ : ℝ) :
    (∑ k ∈ Finset.range 8, ((-(θ : ℂ) * Complex.I) ^ k / (k.factorial : ℂ))).re =
        (1 + θ ^ 4 / 24) - (θ ^ 2 / 2 + θ ^ 6 / 720) ∧
      (∑ k ∈ Finset.range 8, ((-(θ : ℂ) * Complex.I) ^ k / (k.factorial : ℂ))).im =
        (θ ^ 3 / 6 + θ ^ 7 / 5040) - (θ + θ ^ 5 / 120) := by
  let z : ℂ := -(θ : ℂ) * Complex.I
  have hz2 : z ^ 2 = -(θ : ℂ) ^ 2 := by
    dsimp [z]; linear_combination ((θ : ℂ) ^ 2) * Complex.I_sq
  have hz3 : z ^ 3 = (θ : ℂ) ^ 3 * Complex.I := by rw [pow_succ, hz2]; dsimp [z]; ring
  have hz4 : z ^ 4 = (θ : ℂ) ^ 4 := by rw [show 4 = 2 + 2 by rfl, pow_add, hz2]; ring
  have hz5 : z ^ 5 = -(θ : ℂ) ^ 5 * Complex.I := by rw [pow_succ, hz4]; dsimp [z]; ring
  have hz6 : z ^ 6 = -(θ : ℂ) ^ 6 := by rw [show 6 = 4 + 2 by rfl, pow_add, hz4, hz2]; ring
  have hz7 : z ^ 7 = (θ : ℂ) ^ 7 * Complex.I := by rw [pow_succ, hz6]; dsimp [z]; ring
  have hsum : (∑ k ∈ Finset.range 8, z ^ k / (k.factorial : ℂ)) =
      (((1 + θ ^ 4 / 24) - (θ ^ 2 / 2 + θ ^ 6 / 720) : ℝ) : ℂ) +
        (((θ ^ 3 / 6 + θ ^ 7 / 5040) - (θ + θ ^ 5 / 120) : ℝ) : ℂ) * Complex.I := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      hz2, hz3, hz4, hz5, hz6, hz7]; norm_num [Nat.factorial]; dsimp [z]; ring
  change (∑ k ∈ Finset.range 8, z ^ k / (k.factorial : ℂ)).re = _ ∧ _
  rw [hsum]; constructor <;> simp only [Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;> ring

private theorem expNegITaylor_sound {θ : ℝ} {th : IV} (hθ0 : 0 ≤ θ) (hθ4 : θ ≤ 1 / 4)
    (hth : InIV θ th) : InCV (Complex.exp (-(θ : ℂ) * Complex.I)) (expNegITaylor th) := by
  have hnorm_x : ‖-(θ : ℂ) * Complex.I‖ = θ := by
    rw [norm_mul, norm_neg, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg hθ0]
  have hS8_pos : (0 : ℝ) < (S8 : ℝ) := by norm_num [S8]
  have herr_S8 : ‖Complex.exp (-(θ : ℂ) * Complex.I) -
      ∑ k ∈ Finset.range 8, (-(θ : ℂ) * Complex.I) ^ k / (k.factorial : ℂ)‖ * (S8 : ℝ) ≤ 1 := by
    have hexp := Complex.exp_bound' (show ‖-(θ : ℂ) * Complex.I‖ / (Nat.succ 8 : ℕ) ≤ 1 / 2 by
      rw [hnorm_x]; norm_num; linarith)
    have herr_lt : θ ^ 8 / (Nat.factorial 8 : ℝ) * 2 < (S8 : ℝ)⁻¹ :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ hθ0 hθ4 8) (Nat.cast_nonneg _)) zero_le_two)
        (by norm_num [S8, Nat.factorial])
    rw [hnorm_x] at hexp
    exact (mul_le_mul_of_nonneg_right (hexp.trans herr_lt.le) hS8_pos.le).trans
      (inv_mul_cancel₀ hS8_pos.ne').le
  have hS7 := taylor7_sum_re_im θ
  have hre_err : |(Complex.exp (-(θ : ℂ) * Complex.I)).re -
      ((1 + θ ^ 4 / 24) - (θ ^ 2 / 2 + θ ^ 6 / 720))| * (S8 : ℝ) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by
      rw [← hS7.1, ← Complex.sub_re]; exact Complex.abs_re_le_norm _) hS8_pos.le).trans herr_S8
  have him_err : |(Complex.exp (-(θ : ℂ) * Complex.I)).im -
      ((θ ^ 3 / 6 + θ ^ 7 / 5040) - (θ + θ ^ 5 / 120))| * (S8 : ℝ) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by
      rw [← hS7.2, ← Complex.sub_im]; exact Complex.abs_im_le_norm _) hS8_pos.le).trans herr_S8
  have h1 : InIV (1 : ℝ) (S8, S8) := by dsimp [InIV]; norm_num [S8]
  have ht2 : InIV (θ ^ 2) _ := (sq θ) ▸ ivMul_sound hth hth
  have ht3 : InIV (θ ^ 3) _ := (show θ ^ 3 = θ ^ 2 * θ by ring) ▸ ivMul_sound ht2 hth
  have ht4 : InIV (θ ^ 4) _ := (show θ ^ 4 = θ ^ 2 * θ ^ 2 by ring) ▸ ivMul_sound ht2 ht2
  have ht5 : InIV (θ ^ 5) _ := (show θ ^ 5 = θ ^ 4 * θ by ring) ▸ ivMul_sound ht4 hth
  have ht6 : InIV (θ ^ 6) _ := (show θ ^ 6 = θ ^ 3 * θ ^ 3 by ring) ▸ ivMul_sound ht3 ht3
  have ht7 : InIV (θ ^ 7) _ := (show θ ^ 7 = θ ^ 6 * θ by ring) ▸ ivMul_sound ht6 hth
  have hre_iv := ivSub_sound (ivAdd_sound h1 (ivDivNat_sound 24 (by decide) ht4))
    (ivAdd_sound (ivDivNat_sound 2 (by decide) ht2) (ivDivNat_sound 720 (by decide) ht6))
  have him_iv := ivSub_sound
    (ivAdd_sound (ivDivNat_sound 6 (by decide) ht3) (ivDivNat_sound 5040 (by decide) ht7))
    (ivAdd_sound hth (ivDivNat_sound 120 (by decide) ht5))
  rw [← abs_of_nonneg hS8_pos.le, ← abs_mul, sub_mul, abs_le] at hre_err him_err
  dsimp [InCV, InIV, expNegITaylor] at hre_iv him_iv ⊢; push_cast
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [hre_iv.1, hre_iv.2, him_iv.1, him_iv.2]

private theorem zPosRaw_sound (m : ℕ) (hm1 : 1 ≤ m) (hm24 : m ≤ 24) :
    InCV (Complex.exp (-2 * Real.pi * Complex.I * (Real.goldenRatio⁻¹ ^ m : ℂ)))
      (zPosRaw m) := by
  let θ : ℝ := Real.pi * Real.goldenRatio⁻¹ ^ m / 8
  have hθ0 : 0 ≤ θ := by have := Real.pi_pos.le; have := Real.goldenRatio_pos.le; positivity
  have hθ4 : θ ≤ 1 / 4 := by
    have hpow_le : Real.goldenRatio⁻¹ ^ m ≤ Real.goldenRatio⁻¹ := by
      simpa using pow_le_pow_of_le_one (inv_nonneg.mpr Real.goldenRatio_pos.le)
        (inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio).le hm1
    have hmul := mul_le_mul pi_le_bound (hpow_le.trans inv_goldenRatio_le_bound)
      (pow_nonneg (inv_nonneg.mpr Real.goldenRatio_pos.le) m) (by norm_num)
    dsimp only [θ]; linarith
  have h0 := expNegITaylor_sound hθ0 hθ4 (inIV_theta hm1 hm24)
  have h1 := cMul_sound h0 h0; have h2 := cMul_sound h1 h1
  have h3 := cMul_sound h2 h2; have h4 := cMul_sound h3 h3
  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add] at h4
  let a : ℂ := -(θ : ℂ) * Complex.I
  have hexp : a + a + (a + a) + (a + a + (a + a)) + (a + a + (a + a) + (a + a + (a + a))) =
      -2 * Real.pi * Complex.I * (Real.goldenRatio⁻¹ ^ m : ℂ) := by
    dsimp only [a, θ]; push_cast; ring
  rwa [show -(θ : ℂ) * Complex.I = a from rfl, hexp] at h4

private def zPosAt (m : ℕ) : CV :=
  match m with
  | 1 => ((-73737038, -73736725), (67548876, 67549188))
  | 2 => ((-73737038, -73736751), (-67549180, -67548894))
  | 3 => ((8742452, 8742726), (-99617226, -99616950))
  | 4 => ((60843770, 60843985), (-79360172, -79359948))
  | 5 => ((84375429, 84375606), (-53672896, -53672712))
  | 6 => ((93932032, 93932190), (-34303936, -34303766))
  | 7 => ((97667509, 97667638), (-21472012, -21471870))
  | 8 => ((99106881, 99107007), (-13334766, -13334632))
  | 9 => ((99658517, 99658634), (-8256570, -8256436))
  | 10 => ((99869491, 99869606), (-5106468, -5106328))
  | 11 => ((99950114, 99950228), (-3156832, -3156704))
  | 12 => ((99980916, 99981027), (-1951248, -1951122))
  | 13 => ((99992679, 99992792), (-1205992, -1205864))
  | 14 => ((99997183, 99997293), (-745372, -745246))
  | 15 => ((99998883, 99998993), (-460688, -460562))
  | 16 => ((99999547, 99999653), (-284752, -284610))
  | 17 => ((99999798, 99999908), (-176012, -175858))
  | 18 => ((99999890, 100000000), (-108814, -108658))
  | 19 => ((99999922, 100000032), (-67278, -67122))
  | 20 => ((99999931, 100000041), (-41614, -41458))
  | 21 => ((99999936, 100000046), (-25742, -25586))
  | 22 => ((99999937, 100000047), (-15934, -15778))
  | 23 => ((99999937, 100000047), (-9870, -9714))
  | 24 => ((99999937, 100000047), (-6126, -5970))
  | _ => ((S8, S8), (0, 0))

private theorem zPosAt_eq_1_6 : ∀ k : Fin 6, zPosAt (k.1 + 1) = zPosRaw (k.1 + 1) := by decide
private theorem zPosAt_eq_7_12 : ∀ k : Fin 6, zPosAt (k.1 + 7) = zPosRaw (k.1 + 7) := by decide
private theorem zPosAt_eq_13_18 : ∀ k : Fin 6, zPosAt (k.1 + 13) = zPosRaw (k.1 + 13) := by decide
private theorem zPosAt_eq_19_24 : ∀ k : Fin 6, zPosAt (k.1 + 19) = zPosRaw (k.1 + 19) := by decide

private theorem zPosAt_eq_zPosRaw {m : ℕ} (hm1 : 1 ≤ m) (hm24 : m ≤ 24) : zPosAt m = zPosRaw m := by
  rcases (show m ≤ 6 ∨ (7 ≤ m ∧ m ≤ 12) ∨ (13 ≤ m ∧ m ≤ 18) ∨ (19 ≤ m ∧ m ≤ 24) by omega)
    with h | h | h | h
  · simpa [show m - 1 + 1 = m by omega] using zPosAt_eq_1_6 ⟨m - 1, by omega⟩
  · simpa [show m - 7 + 7 = m by omega] using zPosAt_eq_7_12 ⟨m - 7, by omega⟩
  · simpa [show m - 13 + 13 = m by omega] using zPosAt_eq_13_18 ⟨m - 13, by omega⟩
  · simpa [show m - 19 + 19 = m by omega] using zPosAt_eq_19_24 ⟨m - 19, by omega⟩

private def wStep2 (e : CV) (w : CV2) : CV2 :=
  let e2 := cMul e e
  (cScaleReal lamInvIv (cAdd w.1 (cAdd (cMul e w.1) (cMul e2 w.2))),
   cScaleReal lamInvIv (cAdd w.1 (cMul e w.2)))

private def basePhiSqEdgeOpt (i j : Fin 3) : Option ℤ :=
  match i.1, j.1 with
  | 0, 0 => some 0 | 0, 1 => some 1 | 0, 2 => some 2
  | 1, 0 => some 0 | 1, 1 => some 1 | 1, 2 => some 2
  | 2, 0 => some 0 | 2, 2 => some 1 | _, _ => none

private theorem basePhiSqEdgeOpt_eq (i j : Fin 3) :
    (if h : (i, j) ∈ basePhiSqAutomaton.edges then
      some (basePhiSqAutomaton.label ⟨(i, j), h⟩ : ℤ) else none) = basePhiSqEdgeOpt i j := by
  simp only [basePhiSqAutomaton_label, basePhiSqAutomaton_edges]; revert i j; decide

private theorem weightedMatrix_basePhiSq_apply (t : ℝ) (i j : Fin 3) :
    let e : ℂ := Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ))
    weightedMatrix basePhiSqAutomaton t i j = ((Real.goldenRatio⁻¹ ^ 2 : ℝ) : ℂ) *
      match basePhiSqEdgeOpt i j with | some 0 => 1 | some 1 => e | some 2 => e * e | _ => 0 := by
  have hlam : ((perronEigenvalue basePhiSqAutomaton : ℂ)⁻¹) =
      ((Real.goldenRatio⁻¹ ^ 2 : ℝ) : ℂ) := by
    rw [perronEigenvalue_basePhiSqAutomaton_eq]; push_cast; rw [inv_pow]
  rw [weightedMatrix_def, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, hlam]; congr 1
  rw [basePhiSqAutomaton_alphabet, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, letterMatrix_apply,
    ← basePhiSqEdgeOpt_eq i j]
  by_cases hij : (i, j) ∈ basePhiSqAutomaton.edges
  · simp only [hij, ↓reduceDIte]
    have hmem : (basePhiSqAutomaton.label ⟨(i, j), hij⟩ : ℤ) ∈ ({0, 1, 2} : Finset ℤ) :=
      (basePhiSqAutomaton.label ⟨(i, j), hij⟩).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with hl | hl | hl <;> [norm_num [hl]; norm_num [hl];
      (norm_num [hl]; rw [← Complex.exp_add]; congr 1; ring)]
  · simp [hij]

private theorem weightedMatrix_basePhiSq_mulVec_eval (t : ℝ) (w : Fin 3 → ℂ) :
    let e : ℂ := Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ))
    (weightedMatrix basePhiSqAutomaton t *ᵥ w) 0 =
        ((Real.goldenRatio⁻¹ ^ 2 : ℝ) : ℂ) * (w 0 + (e * w 1 + (e * e) * w 2)) ∧
      (weightedMatrix basePhiSqAutomaton t *ᵥ w) 1 =
        ((Real.goldenRatio⁻¹ ^ 2 : ℝ) : ℂ) * (w 0 + (e * w 1 + (e * e) * w 2)) ∧
      (weightedMatrix basePhiSqAutomaton t *ᵥ w) 2 =
        ((Real.goldenRatio⁻¹ ^ 2 : ℝ) : ℂ) * (w 0 + e * w 2) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      simp only [weightedMatrix_basePhiSq_apply, basePhiSqEdgeOpt, Fin.val_zero,
        Fin.val_one, Fin.val_two]; ring

private theorem wStep2_sound {t : ℝ} {e : CV} {w : Fin 3 → ℂ} {B : CV2}
    (he : InCV (Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ))) e) (hw : InCV2 w B) :
    InCV2 (weightedMatrix basePhiSqAutomaton t *ᵥ w) (wStep2 e B) := by
  have hev := weightedMatrix_basePhiSq_mulVec_eval t w
  have hr0 := cScaleReal_sound inIV_inv_sq_goldenRatio
    (cAdd_sound hw.1 (cAdd_sound (cMul_sound he hw.2.1) (cMul_sound (cMul_sound he he) hw.2.2)))
  have hr2 := cScaleReal_sound inIV_inv_sq_goldenRatio (cAdd_sound hw.1 (cMul_sound he hw.2.2))
  exact ⟨by rwa [hev.1], by rwa [hev.2.1], by rwa [hev.2.2]⟩

private def vRIv2 : CV2 := ((phiIv, (0, 0)), ((S8, S8), (0, 0)))

private theorem inCV2_phiRightVecC : InCV2 phiRightVecC vRIv2 := by
  have h1 : InIV (1 : ℝ) (S8, S8) := by dsimp [InIV]; norm_num [S8]
  have h0 : InIV (0 : ℝ) (0, 0) := by dsimp [InIV]; norm_num
  dsimp [InCV2, InCV, vRIv2, phiRightVecC]
  simp only [basePhiSqRightVec_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  exact ⟨⟨inIV_goldenRatio, h0⟩, ⟨inIV_goldenRatio, h0⟩, ⟨h1, h0⟩⟩

private def pFoldStep (m : ℕ) (w : CV2) : CV2 := wStep2 (zPosAt m) w

private theorem inCV2_partialWeightedProduct_one_mulVec {K : ℕ} (hK : K ≤ 24)
    {w : Fin 3 → ℂ} {B : CV2} (hw : InCV2 w B) :
    InCV2 (partialWeightedProduct basePhiSqAutomaton Real.goldenRatio 1 K *ᵥ w)
      (((List.range K).map (· + 1)).foldr pFoldStep B) := by
  induction K generalizing w B with
  | zero => simpa using hw
  | succ K ih =>
    have he_in : InCV (Complex.exp (-2 * Real.pi * Complex.I *
        ((Real.goldenRatio ^ (-((K : ℕ) + 1 : ℤ)) * 1 : ℝ) : ℂ))) (zPosAt (K + 1)) := by
      rw [mul_one, show -((K : ℕ) + 1 : ℤ) = -(↑(K + 1) : ℤ) by push_cast; rfl,
        zpow_neg, zpow_natCast, ← inv_pow, zPosAt_eq_zPosRaw (Nat.succ_pos K) hK]
      simpa using zPosRaw_sound (K + 1) (Nat.succ_pos K) hK
    rw [partialWeightedProduct_succ, ← Matrix.mulVec_mulVec, List.range_succ, List.map_append,
      List.map_singleton, List.foldr_append]
    exact ih (Nat.le_of_succ_le hK) (wStep2_sound he_in hw)

private def zPowAt (j : ℕ) : CV :=
  if j = 0 then ((S8, S8), (0, 0)) else if j % 2 = 1 then zPosAt j else cConj (zPosAt j)

private def lFoldStep (B : CV2) (j : ℕ) : CV2 := wStep2 (zPowAt j) B

private theorem inCV_exp_goldenRatio_pow {j : ℕ} (hj : j < 24) :
    InCV (Complex.exp (-2 * Real.pi * Complex.I * ((Real.goldenRatio ^ j : ℝ) : ℂ)))
      (zPowAt j) := by
  by_cases hj0 : j = 0
  · subst hj0; rw [pow_zero, Complex.ofReal_one, mul_one,
      show (-2 : ℂ) * Real.pi * Complex.I = ((-1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
        push_cast; ring, Complex.exp_int_mul_two_pi_mul_I]
    dsimp [zPowAt, InCV, InIV]; norm_num [S8]
  · have hm1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
    have he_luc : Complex.exp (-2 * Real.pi * Complex.I * ((Real.goldenRatio ^ j : ℝ) : ℂ)) =
        Complex.exp (-2 * Real.pi * Complex.I *
          (((-1 : ℝ) ^ (j + 1) * Real.goldenRatio⁻¹ ^ j : ℝ) : ℂ)) := by
      rw [goldenRatio_pow_eq_neg_inv_add_lucas]; push_cast; rw [mul_add, Complex.exp_add,
        show -2 * (Real.pi : ℂ) * Complex.I * (lucasInt j : ℂ) =
          ((-lucasInt j : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
        Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [he_luc]; simp only [zPowAt, hj0, ↓reduceIte, zPosAt_eq_zPosRaw hm1 hj.le]
    by_cases hodd : j % 2 = 1
    · simp only [hodd, ↓reduceIte]
      rw [(Nat.even_iff.mpr (by omega) : Even (j + 1)).neg_one_pow, one_mul]
      simpa using zPosRaw_sound j hm1 hj.le
    · simp only [hodd, ↓reduceIte]
      rw [(Nat.odd_iff.mpr (by omega) : Odd (j + 1)).neg_one_pow, neg_one_mul]
      have hconj : Complex.exp (-2 * Real.pi * Complex.I * ((-Real.goldenRatio⁻¹ ^ j : ℝ) : ℂ)) =
          starRingEnd ℂ
            (Complex.exp (-2 * Real.pi * Complex.I * ((Real.goldenRatio⁻¹ ^ j : ℝ) : ℂ))) := by
        rw [← Complex.exp_conj]; congr 1
        simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
          Complex.ofReal_neg]; ring
      rw [hconj]; exact cConj_sound (by simpa using zPosRaw_sound j hm1 hj.le)

private theorem inCV2_phiPowerLeft_mulVec {N : ℕ} (hN : N ≤ 24)
    {w : Fin 3 → ℂ} {B : CV2} (hw : InCV2 w B) :
    InCV2 (phiPowerLeft N *ᵥ w) ((List.range N).foldl lFoldStep B) := by
  induction N with
  | zero => simpa [phiPowerLeft] using hw
  | succ N ih =>
    rw [phiPowerLeft, ← Matrix.mulVec_mulVec, List.range_succ, List.foldl_append, List.foldl_cons,
      List.foldl_nil]
    exact wStep2_sound (inCV_exp_goldenRatio_pow hN) (ih (Nat.le_of_lt hN))

private def dotLeftUnitCV2 (B : CV2) : CV :=
  cScaleReal dotInvIv (cAdd (cScaleReal phiIv B.1) (cAdd B.1 (cScaleReal phiIv B.2)))

private theorem dotLeftUnitCV2_sound {w : Fin 3 → ℂ} {B : CV2} (hw : InCV2 w B) :
    InCV (phiLeftUnitVecC ⬝ᵥ w) (dotLeftUnitCV2 B) := by
  have hdot : phiLeftUnitVecC ⬝ᵥ w = ((3 * Real.goldenRatio + 1)⁻¹ : ℝ) *
      ((Real.goldenRatio : ℂ) * w 0 + (w 1 + (Real.goldenRatio : ℂ) * w 2)) := by
    rw [dotProduct, Fin.sum_univ_three]; dsimp [phiLeftUnitVecC, phiLeftUnitVec]
    simp only [basePhiSqLeftVec_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      mul_one, Complex.ofReal_mul, Complex.ofReal_inv]; ring
  rw [hdot]
  exact cScaleReal_sound inIV_dotInv (cAdd_sound (cScaleReal_sound inIV_goldenRatio hw.1)
    (cAdd_sound hw.2.1 (cScaleReal_sound inIV_goldenRatio hw.2.2)))

private def p20V : CV2 :=
  (((161803067, 161803639), (-73508, -72720)), ((99999835, 100000127), (-32070, -31671)))
private def p16V : CV2 :=
  (((161801666, 161802785), (-569362, -567828)), ((99999290, 99999919), (-260545, -259683)))
private def p12V : CV2 :=
  (((161746198, 161747905), (-3965358, -3963172)), ((99980617, 99981600), (-1825102, -1823830)))
private def p8V : CV2 :=
  (((159152459, 159155131), (-27057031, -27053890)), ((99107635, 99109141), (-12503487, -12501686)))
private def p4V : CV2 :=
  (((58241066, 58247377), (-133023781, -133017387)), ((61858554, 61861936), (-72243412, -72239920)))
private def p0V : CV2 :=
  (((10440110, 10452405), (13897958, 13910254)), ((5106384, 5113701), (-14952764, -14945446)))

private def l4V : CV2 :=
  (((817577, 835532), (-602949, -584993)), ((349534, 360206), (336888, 347559)))
private def l8V : CV2 :=
  (((382437, 416741), (-174580, -140278)), ((247954, 267449), (-87232, -67737)))
private def l12V : CV2 :=
  (((385689, 426488), (-147867, -107067)), ((239606, 264366), (-88150, -63391)))
private def l16V : CV2 :=
  (((386346, 428264), (-144213, -102295)), ((238947, 264780), (-88649, -62816)))
private def l20V : CV2 :=
  (((386440, 428536), (-143689, -101592)), ((238858, 264864), (-88735, -62728)))
private def l24V : CV2 :=
  (((386449, 428582), (-143620, -101482)), ((238842, 264880), (-88752, -62711)))

private theorem pStep20 : ([21, 22, 23, 24] : List ℕ).foldr pFoldStep vRIv2 = p20V := by decide
private theorem pStep16 : ([17, 18, 19, 20] : List ℕ).foldr pFoldStep p20V = p16V := by decide
private theorem pStep12 : ([13, 14, 15, 16] : List ℕ).foldr pFoldStep p16V = p12V := by decide
private theorem pStep8 : ([9, 10, 11, 12] : List ℕ).foldr pFoldStep p12V = p8V := by decide
private theorem pStep4 : ([5, 6, 7, 8] : List ℕ).foldr pFoldStep p8V = p4V := by decide
private theorem pStep0 : ([1, 2, 3, 4] : List ℕ).foldr pFoldStep p4V = p0V := by decide

private theorem lStep4 : ([0, 1, 2, 3] : List ℕ).foldl lFoldStep p0V = l4V := by decide
private theorem lStep8 : ([4, 5, 6, 7] : List ℕ).foldl lFoldStep l4V = l8V := by decide
private theorem lStep12 : ([8, 9, 10, 11] : List ℕ).foldl lFoldStep l8V = l12V := by decide
private theorem lStep16 : ([12, 13, 14, 15] : List ℕ).foldl lFoldStep l12V = l16V := by decide
private theorem lStep20 : ([16, 17, 18, 19] : List ℕ).foldl lFoldStep l16V = l20V := by decide
private theorem lStep24 : ([20, 21, 22, 23] : List ℕ).foldl lFoldStep l20V = l24V := by decide

private theorem p24Fold_eq : ((List.range 24).map (· + 1)).foldr pFoldStep vRIv2 = p0V := by
  rw [show (List.range 24).map (· + 1) = [1, 2, 3, 4] ++ ([5, 6, 7, 8] ++ ([9, 10, 11, 12] ++
    ([13, 14, 15, 16] ++ ([17, 18, 19, 20] ++ [21, 22, 23, 24])))) by decide]
  simp only [List.foldr_append, pStep20, pStep16, pStep12, pStep8, pStep4, pStep0]

private theorem l24Fold_eq : (List.range 24).foldl lFoldStep p0V = l24V := by
  rw [show List.range 24 = [0, 1, 2, 3] ++ [4, 5, 6, 7] ++ [8, 9, 10, 11] ++
    [12, 13, 14, 15] ++ [16, 17, 18, 19] ++ [20, 21, 22, 23] by decide]
  simp only [List.foldl_append, lStep4, lStep8, lStep12, lStep16, lStep20, lStep24]

private theorem nuBox_eq :
    dotLeftUnitCV2 p0V = ((6080328, 6087851), (2082513, 2090036)) := by decide
private theorem psiBox_eq :
    dotLeftUnitCV2 l24V = ((238839, 264879), (-88760, -62716)) := by decide

private theorem inv_goldenRatio_pow_le_bound (k : ℕ) :
    Real.goldenRatio⁻¹ ^ k ≤ (0.618034 : ℝ) ^ k :=
  pow_le_pow_left₀ (inv_nonneg.mpr Real.goldenRatio_pos.le) inv_goldenRatio_le_bound k

private theorem four_pi_inv_goldenRatio_pow23_lt :
    4 * Real.pi * Real.goldenRatio⁻¹ ^ 23 < 197 / 1000000 :=
  (mul_le_mul (mul_le_mul_of_nonneg_left pi_le_bound zero_le_four)
    (inv_goldenRatio_pow_le_bound 23)
    (pow_nonneg (inv_nonneg.mpr Real.goldenRatio_pos.le) 23) (by norm_num)).trans_lt (by norm_num)

private theorem four_pi_inv_goldenRatio_pow22_add_pow23_lt :
    4 * Real.pi * (Real.goldenRatio⁻¹ ^ 22 + Real.goldenRatio⁻¹ ^ 23) < 514 / 1000000 :=
  (mul_le_mul (mul_le_mul_of_nonneg_left pi_le_bound zero_le_four)
    (add_le_add (inv_goldenRatio_pow_le_bound 22) (inv_goldenRatio_pow_le_bound 23))
    (by have := Real.goldenRatio_pos.le; positivity) (by norm_num)).trans_lt (by norm_num)

/-! ### 6. Main Example 4 numerical bounds, discrepancy, and pure singular continuity -/

/-- Numerical verification (`Sofic.tex` line 942): `measureFourier (erdosMeasure basePhiSqAutomaton
φ) 1` lies within `5e-4` of `0.0608424 + 0.0208583 * I`. -/
theorem norm_measureFourier_erdosMeasure_basePhiSqAutomaton_one_sub_lt :
    ‖measureFourier (erdosMeasure basePhiSqAutomaton Real.goldenRatio) 1 -
        (0.0608424 + 0.0208583 * Complex.I)‖ < 5e-4 := by
  let approx := phiLeftUnitVecC ⬝ᵥ
    (partialWeightedProduct basePhiSqAutomaton Real.goldenRatio 1 24 *ᵥ phiRightVecC)
  have hbox : InCV approx ((6080328, 6087851), (2082513, 2090036)) := by
    have h := dotLeftUnitCV2_sound
      (inCV2_partialWeightedProduct_one_mulVec le_rfl inCV2_phiRightVecC)
    rwa [p24Fold_eq, nuBox_eq] at h
  rcases hbox with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩; norm_num [S8] at h1 h2 h3 h4
  have happrox : ‖approx - (0.0608424 + 0.0208583 * Complex.I)‖ ≤
      3912 / 100000000 + 4206 / 100000000 :=
    (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add (abs_le.mpr (by simp; constructor <;>
      linarith)) (abs_le.mpr (by simp; constructor <;> linarith)))
  have htail := (norm_measureFourier_one_sub_partial_le (K := 24) (by decide)).trans_lt
    four_pi_inv_goldenRatio_pow23_lt
  exact (norm_sub_le_norm_sub_add_norm_sub _ approx _).trans_lt (by linarith [happrox, htail])

private theorem torusFourierCoeff_goldenModeOne_re_bounds :
    238839 / 100000000 - 514 / 1000000 <
        (torusFourierCoeff (torusMeasure basePhiSqAutomaton TauCeti.isPisot_goldenRatio)
          goldenModeOne).re ∧
      (torusFourierCoeff (torusMeasure basePhiSqAutomaton TauCeti.isPisot_goldenRatio)
        goldenModeOne).re < 264879 / 100000000 + 514 / 1000000 := by
  let approxPsi := phiLeftUnitVecC ⬝ᵥ (phiPowerLeft 24 *ᵥ
    (partialWeightedProduct basePhiSqAutomaton Real.goldenRatio 1 24 *ᵥ phiRightVecC))
  have hbox : InCV approxPsi ((238839, 264879), (-88760, -62716)) := by
    have h1 := inCV2_partialWeightedProduct_one_mulVec le_rfl inCV2_phiRightVecC
    rw [p24Fold_eq] at h1
    have h2 := dotLeftUnitCV2_sound (inCV2_phiPowerLeft_mulVec le_rfl h1)
    rwa [l24Fold_eq, psiBox_eq] at h2
  have ⟨h1, h2⟩ := hbox.1; norm_num [S8] at h1 h2
  have hre_err : |(torusFourierCoeff (torusMeasure basePhiSqAutomaton TauCeti.isPisot_goldenRatio)
        goldenModeOne).re - approxPsi.re| < 514 / 1000000 := by
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans_lt ((norm_torusFourierCoeff_sub_approx_le (N := 24)
      (K := 24) (by decide) (by decide)).trans_lt four_pi_inv_goldenRatio_pow22_add_pow23_lt)
  rw [abs_lt] at hre_err; exact ⟨by linarith, by linarith⟩

/-- Lower bound on the real part of the asymptotic torus Fourier coefficient:
`0.0015 < (torusFourierCoeff (torusMeasure basePhiSqAutomaton τ) goldenModeOne).re`. -/
theorem re_torusFourierCoeff_torusMeasure_basePhiSqAutomaton_gt :
    (0.0015 : ℝ) <
      (torusFourierCoeff (torusMeasure basePhiSqAutomaton TauCeti.isPisot_goldenRatio)
        goldenModeOne).re := by
  linarith [torusFourierCoeff_goldenModeOne_re_bounds.1]

/-- The torus Fourier coefficient of `torusMeasure basePhiSqAutomaton τ` at `goldenModeOne` is
nonzero. -/
theorem torusFourierCoeff_torusMeasure_basePhiSqAutomaton_ne_zero :
    torusFourierCoeff (torusMeasure basePhiSqAutomaton TauCeti.isPisot_goldenRatio)
        goldenModeOne ≠ 0 := by
  intro h; have hgt := re_torusFourierCoeff_torusMeasure_basePhiSqAutomaton_gt
  rw [h, Complex.zero_re] at hgt; linarith

/-- Formalization note for Example 4 (`Sofic.tex` line 942): the asymptotic torus Fourier
coefficient `lim_{n→∞} ν̂(φ^n) = torusFourierCoeff (torusMeasure basePhiSqAutomaton τ)
goldenModeOne` is strictly not equal to `measureFourier (erdosMeasure basePhiSqAutomaton φ) 1`
(the value approximated by `0.0608424 + 0.0208583 * I`). -/
theorem torusFourierCoeff_torusMeasure_basePhiSqAutomaton_ne_one :
    torusFourierCoeff (torusMeasure basePhiSqAutomaton TauCeti.isPisot_goldenRatio)
        goldenModeOne ≠
      measureFourier (erdosMeasure basePhiSqAutomaton Real.goldenRatio) 1 := by
  have hnu_re : |(measureFourier (erdosMeasure basePhiSqAutomaton Real.goldenRatio) 1).re -
      0.0608424| < 5e-4 := by
    simpa [Complex.sub_re] using (Complex.abs_re_le_norm _).trans_lt
      norm_measureFourier_erdosMeasure_basePhiSqAutomaton_one_sub_lt
  intro heq; have hre_eq := congrArg Complex.re heq
  linarith [torusFourierCoeff_goldenModeOne_re_bounds.2, (abs_lt.mp hnu_re).1]

/-- By the Pisot–Rajchman criterion and nonvanishing of `torusFourierCoeff` at `goldenModeOne`,
`erdosMeasure basePhiSqAutomaton φ` is not absolutely continuous with respect to Lebesgue
measure. -/
theorem not_absolutelyContinuous_erdosMeasure_basePhiSqAutomaton :
    ¬ (erdosMeasure basePhiSqAutomaton Real.goldenRatio ≪ (volume : Measure ℝ)) := by
  intro hac
  have hvol := (torusMeasure_eq_volume_iff_absolutelyContinuous_erdosMeasure basePhiSqAutomaton
    isPrimitive_basePhiSqAutomaton.isIrreducible TauCeti.isPisot_goldenRatio).mpr hac
  refine torusFourierCoeff_torusMeasure_basePhiSqAutomaton_ne_zero ?_
  rw [hvol, torusFourierCoeff_volume, ite_eq_right_iff.mpr fun h ↦ absurd h goldenModeOne_ne_zero]

/-- The stationary Erdős measure `erdosMeasure basePhiSqAutomaton φ` is purely singular
continuous. -/
theorem isPureSingularContinuous_erdosMeasure_basePhiSqAutomaton :
    IsPureSingularContinuous (erdosMeasure basePhiSqAutomaton Real.goldenRatio) := by
  have := isProbabilityMeasure_erdosMeasure basePhiSqAutomaton
    isPrimitive_basePhiSqAutomaton.isIrreducible Real.one_lt_goldenRatio
  have := nullSingletonClass_erdosMeasure_basePhiSqAutomaton
  exact (isPureRealMeasure_erdosMeasure basePhiSqAutomaton isPrimitive_basePhiSqAutomaton
    Real.one_lt_goldenRatio).isPureSingularContinuous_of_noAtoms_of_not_absolutelyContinuous
    not_absolutelyContinuous_erdosMeasure_basePhiSqAutomaton

/-- The initial-state Erdős measure `initialErdosMeasure basePhiSqAutomaton φ` is purely
singular continuous. -/
theorem isPureSingularContinuous_initialErdosMeasure_basePhiSqAutomaton :
    IsPureSingularContinuous (initialErdosMeasure basePhiSqAutomaton Real.goldenRatio) := by
  have hac := absolutelyContinuous_initialErdosMeasure_erdosMeasure basePhiSqAutomaton
    isPrimitive_basePhiSqAutomaton.isIrreducible ⟨0, by simp⟩ Real.one_lt_goldenRatio
  have hsc := isPureSingularContinuous_erdosMeasure_basePhiSqAutomaton
  rw [isPureSingularContinuous_iff] at hsc ⊢
  exact ⟨hsc.1.mono_ac hac Measure.AbsolutelyContinuous.rfl,
    nullSingletonClass_initialErdosMeasure_basePhiSqAutomaton⟩

end BasePhiSqExample

end Papers.arxiv_1908_09023

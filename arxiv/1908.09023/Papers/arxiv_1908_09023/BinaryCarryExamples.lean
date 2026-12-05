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

public import Papers.arxiv_1908_09023.BinaryCarryLanguage
public import Papers.arxiv_1908_09023.FourierTorus

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.NumberTheory.Pisot.Basic

/-!
# Singularity and Fourier Non-Decay of Minimal-Weight Binary Carry Measures

This module completes the formalization of Example 5 of Section 7 of Peter J. Grabner,
*Purity results for some arithmetically defined measures*, `arXiv:1908.09023v3`, under standard
Lean axioms (`BinaryCarryLanguage.lean` formalizes the automata, Perron eigensystems, reversal
bijection, and minimal-weight optimality):

1. **Non-atomicity via cycle values**: distinct cycles at state `0` (`[0]` with `cycleValue = 0`
   versus `[1, 0]` with `cycleValue = 2 / 3` for `LSB_5`, and `[0]` versus `[1, 0, 0]` with
   `cycleValue = 4 / 7` for `MSB_8`) imply `NullSingletonClass` for both `erdosMeasure` and
   `initialErdosMeasure` at base `β = 2`.
2. **Dyadic `2^k` Fourier persistence and torus Fourier coefficients**: invariance
   `measureFourier (erdosMeasure A 2) (2 ^ k) = measureFourier (erdosMeasure A 2) 1`, convergence
   `measureFourier (initialErdosMeasure A 2) (2 ^ k) → measureFourier (erdosMeasure A 2) 1`,
   `pisotDegree 2 = 1`, and identification of the first Pisot torus Fourier coefficient
   `torusFourierCoeff (torusMeasure A _) (fun _ ↦ 1) = measureFourier (erdosMeasure A 2) 1`.
3. **Weighted-norm tail bound and `N = 8` interval verification**: a general right-eigenvector
   weighted-norm bound showing `‖W_{1..8}(1) tail error‖ ≤ 2π / 2^8 < 246 / 10000`, combined with
   half-angle trigonometric bounds and kernel-verified (`decide`) scaled integer interval arithmetic
   to prove `Re(measureFourier (erdosMeasure A 2) 1) < 0` and
   `Re(measureFourier (initialErdosMeasure A 2) 1) < 0` for both `LSB_5` and `MSB_8`.
4. **Pure singular continuity**: `IsPureSingularContinuous` of `erdosMeasure A 2` and
   `initialErdosMeasure A 2` for both `A = lsbMinWeightAutomaton` and `A = msbMinWeightAutomaton`.

## Source correspondence

* Peter J. Grabner, *Purity results for some arithmetically defined measures*, `arXiv:1908.09023v3`,
  Section 7, Example 5 (`Sofic.tex`, lines 967–969).
-/

public section

open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal Matrix

namespace Papers.arxiv_1908_09023

/-! ### 1. Non-atomicity via distinct cycle values at state `0` -/

section NonAtomicity

private theorem nullSingletonClass_of_cycleValue_ne {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (A : LabeledAutomaton V) (hprim : (transitionMatrixReal A).IsPrimitive)
    (hI : A.initial.Nonempty) {v : V} {p₁ p₂ : List A.edges}
    (hc₁ : IsCycleAt A v p₁) (hc₂ : IsCycleAt A v p₂)
    (hne : cycleValue A 2 p₁ ≠ cycleValue A 2 p₂) :
    NullSingletonClass (erdosMeasure A 2) ∧ NullSingletonClass (initialErdosMeasure A 2) := by
  have hirr := hprim.isIrreducible
  have hno : NullSingletonClass (erdosMeasure A 2) := by
    rcases range_phiPlus_finite_or_perfect_and_erdosMeasure A hprim (TauCeti.isPisot_ofNat 2) with
      ⟨hfin, _⟩ | ⟨_, _, hno⟩
    · obtain ⟨c, hc⟩ :=
        (range_phiPlus_finite_iff_forall_cycleValue_eq A hprim (by norm_num)).mp hfin v
      exact absurd ((hc p₁ hc₁).trans (hc p₂ hc₂).symm) hne
    · exact hno
  exact ⟨hno, ⟨fun x ↦ absolutelyContinuous_initialErdosMeasure_erdosMeasure A hirr hI
    (by norm_num : (1 : ℝ) < 2) (measure_singleton x)⟩⟩

private theorem isCycleAt_lsb_zero :
    ∃ (p₁ p₂ : List lsbMinWeightAutomaton.edges),
      IsCycleAt lsbMinWeightAutomaton 0 p₁ ∧ IsCycleAt lsbMinWeightAutomaton 0 p₂ ∧
      cycleValue lsbMinWeightAutomaton 2 p₁ ≠ cycleValue lsbMinWeightAutomaton 2 p₂ := by
  let e00 : lsbMinWeightAutomaton.edges := ⟨(0, 0), by rw [lsbMinWeightAutomaton_edges]; decide⟩
  let e01 : lsbMinWeightAutomaton.edges := ⟨(0, 1), by rw [lsbMinWeightAutomaton_edges]; decide⟩
  let e10 : lsbMinWeightAutomaton.edges := ⟨(1, 0), by rw [lsbMinWeightAutomaton_edges]; decide⟩
  refine ⟨[e00], [e01, e10], ?_, ?_, ?_⟩
  · rw [isCycleAt_iff]; exact ⟨List.cons_ne_nil _ _, isEdgeChain_singleton _ _, rfl, rfl⟩
  · rw [isCycleAt_iff]; exact ⟨List.cons_ne_nil _ _,
      (isEdgeChain_cons_cons _ _ _ _).mpr ⟨rfl, isEdgeChain_singleton _ _⟩, rfl, rfl⟩
  · have hw1 : walkWord lsbMinWeightAutomaton [e00] = [0] := by
      rw [walkWord_singleton, lsbMinWeightAutomaton_label]; rfl
    have hw2 : walkWord lsbMinWeightAutomaton [e01, e10] = [1, 0] := by
      rw [walkWord_cons, walkWord_singleton]; simp only [lsbMinWeightAutomaton_label]; rfl
    rw [cycleValue_def, cycleValue_def, hw1, hw2, phiLang_singleton, phiLang_cons (by norm_num),
      phiLang_singleton]; norm_num

private theorem isCycleAt_msb_zero :
    ∃ (p₁ p₂ : List msbMinWeightAutomaton.edges),
      IsCycleAt msbMinWeightAutomaton 0 p₁ ∧ IsCycleAt msbMinWeightAutomaton 0 p₂ ∧
      cycleValue msbMinWeightAutomaton 2 p₁ ≠ cycleValue msbMinWeightAutomaton 2 p₂ := by
  let e00 : msbMinWeightAutomaton.edges := ⟨(0, 0), by rw [msbMinWeightAutomaton_edges]; decide⟩
  let e01 : msbMinWeightAutomaton.edges := ⟨(0, 1), by rw [msbMinWeightAutomaton_edges]; decide⟩
  let e13 : msbMinWeightAutomaton.edges := ⟨(1, 3), by rw [msbMinWeightAutomaton_edges]; decide⟩
  let e30 : msbMinWeightAutomaton.edges := ⟨(3, 0), by rw [msbMinWeightAutomaton_edges]; decide⟩
  refine ⟨[e00], [e01, e13, e30], ?_, ?_, ?_⟩
  · rw [isCycleAt_iff]; exact ⟨List.cons_ne_nil _ _, isEdgeChain_singleton _ _, rfl, rfl⟩
  · rw [isCycleAt_iff]; exact ⟨List.cons_ne_nil _ _, (isEdgeChain_cons_cons _ _ _ _).mpr
      ⟨rfl, (isEdgeChain_cons_cons _ _ _ _).mpr ⟨rfl, isEdgeChain_singleton _ _⟩⟩, rfl, rfl⟩
  · have hw1 : walkWord msbMinWeightAutomaton [e00] = [0] := by
      rw [walkWord_singleton, msbMinWeightAutomaton_label]; rfl
    have hw2 : walkWord msbMinWeightAutomaton [e01, e13, e30] = [1, 0, 0] := by
      rw [walkWord_cons, walkWord_cons, walkWord_singleton]
      simp only [msbMinWeightAutomaton_label]; rfl
    rw [cycleValue_def, cycleValue_def, hw1, hw2, phiLang_singleton, phiLang_cons (by norm_num),
      phiLang_cons (by norm_num), phiLang_singleton]; norm_num

/-- `erdosMeasure lsbMinWeightAutomaton 2` has no atoms (`NullSingletonClass`). -/
theorem nullSingletonClass_erdosMeasure_lsbMinWeightAutomaton :
    NullSingletonClass (erdosMeasure lsbMinWeightAutomaton 2) :=
  let ⟨_, _, hc₁, hc₂, hne⟩ := isCycleAt_lsb_zero
  (nullSingletonClass_of_cycleValue_ne lsbMinWeightAutomaton
    isPrimitive_lsbMinWeightAutomaton ⟨0, by simp⟩ hc₁ hc₂ hne).1

/-- `initialErdosMeasure lsbMinWeightAutomaton 2` has no atoms (`NullSingletonClass`). -/
theorem nullSingletonClass_initialErdosMeasure_lsbMinWeightAutomaton :
    NullSingletonClass (initialErdosMeasure lsbMinWeightAutomaton 2) :=
  let ⟨_, _, hc₁, hc₂, hne⟩ := isCycleAt_lsb_zero
  (nullSingletonClass_of_cycleValue_ne lsbMinWeightAutomaton
    isPrimitive_lsbMinWeightAutomaton ⟨0, by simp⟩ hc₁ hc₂ hne).2

/-- `erdosMeasure msbMinWeightAutomaton 2` has no atoms (`NullSingletonClass`). -/
theorem nullSingletonClass_erdosMeasure_msbMinWeightAutomaton :
    NullSingletonClass (erdosMeasure msbMinWeightAutomaton 2) :=
  let ⟨_, _, hc₁, hc₂, hne⟩ := isCycleAt_msb_zero
  (nullSingletonClass_of_cycleValue_ne msbMinWeightAutomaton
    isPrimitive_msbMinWeightAutomaton ⟨0, by simp⟩ hc₁ hc₂ hne).1

/-- `initialErdosMeasure msbMinWeightAutomaton 2` has no atoms (`NullSingletonClass`). -/
theorem nullSingletonClass_initialErdosMeasure_msbMinWeightAutomaton :
    NullSingletonClass (initialErdosMeasure msbMinWeightAutomaton 2) :=
  let ⟨_, _, hc₁, hc₂, hne⟩ := isCycleAt_msb_zero
  (nullSingletonClass_of_cycleValue_ne msbMinWeightAutomaton
    isPrimitive_msbMinWeightAutomaton ⟨0, by simp⟩ hc₁ hc₂ hne).2

end NonAtomicity

/-! ### 2. Dyadic `2^k` Fourier persistence and torus Fourier coefficients -/

section DyadicPersistence

private theorem vecMul_weightedMatrix_zero_of_leftPerronVec {V : Type*} [Fintype V]
    [Nonempty V] (A : LabeledAutomaton V) (hirr : (transitionMatrixReal A).IsIrreducible) :
    (fun i ↦ (leftPerronVec A i : ℂ)) ᵥ* weightedMatrix A 0 =
      fun i ↦ (leftPerronVec A i : ℂ) := by
  have hlam : (perronEigenvalue A : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (perronEigenvalue_pos A hirr).ne'
  ext j
  rw [Matrix.vecMul, dotProduct, weightedMatrix_zero]
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  have hpull : (∑ i : V, (leftPerronVec A i : ℂ) *
      ((perronEigenvalue A : ℂ)⁻¹ * (transitionMatrix A i j : ℂ))) =
      (perronEigenvalue A : ℂ)⁻¹ *
        ∑ i : V, (leftPerronVec A i : ℂ) * (transitionMatrix A i j : ℂ) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hsum : (∑ i : V, (leftPerronVec A i : ℂ) * (transitionMatrix A i j : ℂ)) =
      (perronEigenvalue A : ℂ) * (leftPerronVec A j : ℂ) := by
    have hreal := congrFun (vecMul_leftPerronVec A hirr) j
    rw [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul] at hreal
    have hcast := congrArg (Complex.ofReal : ℝ → ℂ) hreal
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, transitionMatrixReal_apply,
      Complex.ofReal_natCast] at hcast
    exact hcast
  rw [hpull, hsum, ← mul_assoc, inv_mul_cancel₀ hlam, one_mul]

private theorem weightedMatrix_two_pow_eq_zero {V : Type*} [Fintype V]
    (A : LabeledAutomaton V) (k : ℕ) :
    weightedMatrix A ((2 : ℝ) ^ k) = weightedMatrix A 0 := by
  have hadd : (2 : ℝ) ^ k = 0 + (((2 ^ k : ℕ) : ℤ) : ℝ) := by push_cast; ring
  rw [hadd, weightedMatrix_add_int]

/-- Dyadic `2^k` invariance of the Fourier–Stieltjes transform of `erdosMeasure A 2` for any
primitive automaton `A` on a nonempty state set. -/
theorem measureFourier_erdosMeasure_two_pow {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (A : LabeledAutomaton V) (hprim : (transitionMatrixReal A).IsPrimitive) (k : ℕ) :
    measureFourier (erdosMeasure A 2) ((2 : ℝ) ^ k) = measureFourier (erdosMeasure A 2) 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', measureFourier_erdosMeasure_eq_infiniteWeightedProduct A hprim (by norm_num),
      infiniteWeightedProduct_mul_self A hprim (by norm_num),
      weightedMatrix_two_pow_eq_zero A k, ← Matrix.vecMul_vecMul,
      vecMul_weightedMatrix_zero_of_leftPerronVec A hprim.isIrreducible,
      ← measureFourier_erdosMeasure_eq_infiniteWeightedProduct A hprim (by norm_num)]
    exact ih

/-- Dyadic `2 ^ k` invariance of `measureFourier (erdosMeasure lsbMinWeightAutomaton 2)`. -/
theorem measureFourier_erdosMeasure_lsb_two_pow (k : ℕ) :
    measureFourier (erdosMeasure lsbMinWeightAutomaton 2) ((2 : ℝ) ^ k) =
      measureFourier (erdosMeasure lsbMinWeightAutomaton 2) 1 :=
  measureFourier_erdosMeasure_two_pow lsbMinWeightAutomaton isPrimitive_lsbMinWeightAutomaton k

/-- Dyadic `2 ^ k` invariance of `measureFourier (erdosMeasure msbMinWeightAutomaton 2)`. -/
theorem measureFourier_erdosMeasure_msb_two_pow (k : ℕ) :
    measureFourier (erdosMeasure msbMinWeightAutomaton 2) ((2 : ℝ) ^ k) =
      measureFourier (erdosMeasure msbMinWeightAutomaton 2) 1 :=
  measureFourier_erdosMeasure_two_pow msbMinWeightAutomaton isPrimitive_msbMinWeightAutomaton k

private theorem infiniteWeightedProduct_two_pow {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (A : LabeledAutomaton V) (hprim : (transitionMatrixReal A).IsPrimitive) (k : ℕ) :
    infiniteWeightedProduct A 2 ((2 : ℝ) ^ k) =
      weightedMatrix A 0 ^ k * infiniteWeightedProduct A 2 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', infiniteWeightedProduct_mul_self A hprim (by norm_num),
      weightedMatrix_two_pow_eq_zero A k, ih, ← mul_assoc, ← pow_succ']

private theorem weightedMatrix_zero_pow_entry {V : Type*} [Fintype V] [DecidableEq V]
    (A : LabeledAutomaton V) (k : ℕ) (i j : V) :
    (weightedMatrix A 0 ^ k) i j =
      (((perronEigenvalue A)⁻¹ ^ k * (transitionMatrixReal A ^ k) i j : ℝ) : ℂ) := by
  have h0 : weightedMatrix A 0 =
      (((perronEigenvalue A)⁻¹ • transitionMatrixReal A).map Complex.ofRealHom) := by
    ext u v; rw [weightedMatrix_zero]
    simp only [transitionMatrixReal_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      Complex.ofRealHom_eq_coe, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast]
  rw [h0, ← Matrix.map_pow, Matrix.map_apply, smul_pow, Matrix.smul_apply, smul_eq_mul]; rfl

/-- Asymptotic convergence `measureFourier (initialErdosMeasure A 2) (2 ^ k) →
measureFourier (erdosMeasure A 2) 1` for any primitive automaton `A` with nonempty initial set. -/
theorem tendsto_measureFourier_initialErdosMeasure_two_pow {V : Type*} [Fintype V] [DecidableEq V]
    (A : LabeledAutomaton V) (hprim : (transitionMatrixReal A).IsPrimitive)
    (hI : A.initial.Nonempty) :
    Tendsto (fun k : ℕ ↦ measureFourier (initialErdosMeasure A 2) ((2 : ℝ) ^ k))
      atTop (nhds (measureFourier (erdosMeasure A 2) 1)) := by
  let _ : Nonempty V := ⟨hI.choose⟩
  have hirr := hprim.isIrreducible
  let uC : V → ℂ := fun i ↦ (initialVec A i : ℂ)
  let vRC : V → ℂ := fun i ↦ (rightPerronVec A i : ℂ)
  let vLC : V → ℂ := fun i ↦ (leftPerronVec A i : ℂ)
  let P₁ : Matrix V V ℂ := infiniteWeightedProduct A 2 1
  let L : Matrix V V ℂ := Matrix.of fun i j ↦ vRC i * vLC j
  let c : ℂ := (initialVec A ⬝ᵥ rightPerronVec A : ℝ)
  have hc_ne : c ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (initialVec_dotProduct_rightPerronVec_pos A hirr hI).ne'
  have hW_lim : Tendsto (fun k : ℕ ↦ weightedMatrix A 0 ^ k) atTop (nhds L) := by
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    simp_rw [weightedMatrix_zero_pow_entry A _ i j, L, Matrix.of_apply, vRC, vLC,
      ← Complex.ofReal_mul]
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_perronEigenvalue_inv_pow_mul_transitionMatrixReal A hprim i j)
  have hcont : Continuous fun B : Matrix V V ℂ ↦ c⁻¹ * ((uC ᵥ* (B * P₁)) ⬝ᵥ vRC) :=
    continuous_const.mul ((continuous_const.matrix_vecMul
      (continuous_id.matrix_mul continuous_const)).dotProduct continuous_const)
  have hL_eval : c⁻¹ * ((uC ᵥ* (L * P₁)) ⬝ᵥ vRC) = measureFourier (erdosMeasure A 2) 1 := by
    have huL : uC ᵥ* L = c • vLC := by
      ext j
      simp only [Matrix.vecMul, dotProduct, L, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, c,
        uC, vRC, vLC, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [← Matrix.vecMul_vecMul, huL, Matrix.smul_vecMul, smul_dotProduct, smul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hc_ne, one_mul,
      measureFourier_erdosMeasure_eq_infiniteWeightedProduct A hprim (by norm_num) 1]
  refine (hL_eval ▸ hcont.continuousAt.tendsto.comp hW_lim).congr fun k ↦ ?_
  rw [measureFourier_initialErdosMeasure_eq_infiniteWeightedProduct A hprim hI (by norm_num),
    infiniteWeightedProduct_two_pow A hprim k]
  rfl

/-- The algebraic degree of `2` is `1`. -/
@[simp]
theorem pisotDegree_two : pisotDegree 2 = 1 := by
  rw [pisotDegree_def, show (2 : ℝ) = algebraMap ℚ ℝ (2 : ℚ) by norm_num,
    minpoly.eq_X_sub_C, Polynomial.natDegree_X_sub_C]

private theorem torusFourierCoeff_torusMeasure_two_one {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (A : LabeledAutomaton V) (hprim : (transitionMatrixReal A).IsPrimitive) :
    torusFourierCoeff (torusMeasure A (TauCeti.isPisot_ofNat 2))
        (fun _ : Fin (pisotDegree 2) ↦ 1) =
      measureFourier (erdosMeasure A 2) 1 := by
  have hlin : pisotLinearComb 2 (fun _ : Fin (pisotDegree 2) ↦ 1) = 1 := by
    rw [pisotLinearComb_def]
    have heq := Fintype.sum_equiv (finCongr pisotDegree_two)
      (fun q : Fin (pisotDegree 2) ↦ ((1 : ℤ) : ℝ) * (2 : ℝ) ^ (q : ℕ))
      (fun q : Fin 1 ↦ ((1 : ℤ) : ℝ) * (2 : ℝ) ^ (q : ℕ)) fun _ ↦ by
        simp only [finCongr_apply, Fin.val_cast]
    rw [heq]; simp
  have hlim := tendsto_measureFourier_erdosMeasure_pisotLinearComb_mul_pow A hprim.isIrreducible
    (TauCeti.isPisot_ofNat 2) (fun _ : Fin (pisotDegree 2) ↦ 1)
  simp_rw [hlin, one_mul, measureFourier_erdosMeasure_two_pow A hprim] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- First Pisot torus Fourier coefficient of `torusMeasure lsbMinWeightAutomaton _`. -/
theorem torusFourierCoeff_torusMeasure_lsb_one :
    torusFourierCoeff (torusMeasure lsbMinWeightAutomaton (TauCeti.isPisot_ofNat 2))
        (fun _ : Fin (pisotDegree 2) ↦ 1) =
      measureFourier (erdosMeasure lsbMinWeightAutomaton 2) 1 :=
  torusFourierCoeff_torusMeasure_two_one lsbMinWeightAutomaton isPrimitive_lsbMinWeightAutomaton

/-- First Pisot torus Fourier coefficient of `torusMeasure msbMinWeightAutomaton _`. -/
theorem torusFourierCoeff_torusMeasure_msb_one :
    torusFourierCoeff (torusMeasure msbMinWeightAutomaton (TauCeti.isPisot_ofNat 2))
        (fun _ : Fin (pisotDegree 2) ↦ 1) =
      measureFourier (erdosMeasure msbMinWeightAutomaton 2) 1 :=
  torusFourierCoeff_torusMeasure_two_one msbMinWeightAutomaton isPrimitive_msbMinWeightAutomaton

end DyadicPersistence

/-! ### 3. Weighted-norm tail bound for finite dyadic products -/

section TailBound

private noncomputable def tailProd {V : Type*} [Fintype V] [DecidableEq V]
    (A : LabeledAutomaton V) (β t : ℝ) (K : ℕ) : ℕ → Matrix V V ℂ
  | 0 => 1
  | m + 1 => tailProd A β t K m * weightedMatrix A (β ^ (-((K + m : ℕ) + 1 : ℤ)) * t)

private theorem partialWeightedProduct_add {V : Type*} [Fintype V] [DecidableEq V]
    (A : LabeledAutomaton V) (β t : ℝ) (K m : ℕ) :
    partialWeightedProduct A β t (K + m) =
      partialWeightedProduct A β t K * tailProd A β t K m := by
  induction m with
  | zero => simp [tailProd]
  | succ m ih => rw [← Nat.add_assoc, partialWeightedProduct_succ, ih, tailProd, mul_assoc]

private theorem norm_weightedMatrix_mulVec_le {V : Type*} [Fintype V] [Nonempty V]
    (A : LabeledAutomaton V) (hirr : (transitionMatrixReal A).IsIrreducible) {vR : V → ℝ}
    (hvR_pos : ∀ i, 0 < vR i)
    (hvR_eig : transitionMatrixReal A *ᵥ vR = perronEigenvalue A • vR)
    {C : ℝ} {y : V → ℂ} (hy : ∀ i, ‖y i‖ ≤ C * vR i) (t : ℝ) (i : V) :
    ‖(weightedMatrix A t *ᵥ y) i‖ ≤ C * vR i := by
  have hlam : 0 < perronEigenvalue A := perronEigenvalue_pos A hirr
  have hC : 0 ≤ C := by
    obtain ⟨i₀⟩ := ‹Nonempty V›
    exact nonneg_of_mul_nonneg_left ((norm_nonneg (y i₀)).trans (hy i₀)) (hvR_pos i₀)
  rw [Matrix.mulVec, dotProduct]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j : V, ‖weightedMatrix A t i j * y j‖
      ≤ ∑ j : V, ((perronEigenvalue A)⁻¹ * transitionMatrixReal A i j) * (C * vR j) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hW := norm_weightedMatrix_apply_le A t i j
        rw [abs_of_pos (inv_pos.mpr hlam)] at hW
        rw [norm_mul]
        exact mul_le_mul hW (hy j) (norm_nonneg _)
          (mul_nonneg (inv_nonneg.mpr hlam.le) (transitionMatrixReal_nonneg A i j))
    _ = C * (perronEigenvalue A)⁻¹ * ∑ j : V, transitionMatrixReal A i j * vR j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = C * vR i := by
        have hi := congrFun hvR_eig i
        rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hi
        rw [hi]; have hlam_ne : perronEigenvalue A ≠ 0 := hlam.ne'; field_simp

private noncomputable def unitStepMatrix {V : Type*}
    (A : LabeledAutomaton V) (t : ℝ) : Matrix V V ℂ :=
  ∑ a ∈ A.alphabet,
    Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (t : ℂ)) •
      (letterMatrix A a).map Nat.cast

private noncomputable def unitProd {V : Type*} [Fintype V] [DecidableEq V]
    (A : LabeledAutomaton V) (β t : ℝ) (N : ℕ) : Matrix V V ℂ :=
  (List.ofFn fun k : Fin N ↦ unitStepMatrix A (β ^ (-((k : ℕ) + 1 : ℤ)) * t)).prod

private theorem weightedMatrix_eq_smul_unitStepMatrix {V : Type*} [Fintype V]
    (A : LabeledAutomaton V) (t : ℝ) :
    weightedMatrix A t = ((perronEigenvalue A : ℂ)⁻¹) • unitStepMatrix A t := by
  rw [weightedMatrix_def, unitStepMatrix]

private theorem unitStepMatrix_apply {V : Type*} [DecidableEq V]
    (A : LabeledAutomaton V) (t : ℝ) (i j : V) :
    unitStepMatrix A t i j =
      if h : (i, j) ∈ A.edges then
        Complex.exp (-2 * Real.pi * Complex.I * ((A.label ⟨(i, j), h⟩ : ℤ) : ℂ) * (t : ℂ))
      else 0 := by
  rw [unitStepMatrix, Matrix.sum_apply]
  split_ifs with h
  · let a₀ : ℤ := (A.label ⟨(i, j), h⟩ : ℤ)
    have hite : ∀ a ∈ A.alphabet,
        (Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (t : ℂ)) •
          (letterMatrix A a).map Nat.cast) i j =
          if a₀ = a then
            Complex.exp (-2 * Real.pi * Complex.I * (a₀ : ℂ) * (t : ℂ)) else 0 := fun a _ ↦ by
      simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, letterMatrix_apply, h,
        ↓reduceDIte]
      by_cases ha : a₀ = a
      · rw [← ha]; simp [a₀]
      · have ha' : (A.label ⟨(i, j), h⟩ : ℤ) ≠ a := ha
        simp [a₀, ha']
    rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq]; simp [a₀, (A.label ⟨(i, j), h⟩).2]
  · exact Finset.sum_eq_zero fun a _ ↦ by
      simp [Matrix.smul_apply, Matrix.map_apply, letterMatrix_apply, h]

private theorem norm_weightedMatrix_sub_zero_apply_le_unit {V : Type*} [Fintype V]
    (A : LabeledAutomaton V) (hirr : (transitionMatrixReal A).IsIrreducible)
    (halph : ∀ a ∈ A.alphabet, |(a : ℝ)| ≤ 1) [Nonempty V] (s : ℝ) (i j : V) :
    ‖weightedMatrix A s i j - weightedMatrix A 0 i j‖ ≤
      (2 * Real.pi * |s|) * (perronEigenvalue A)⁻¹ * transitionMatrixReal A i j := by
  classical
  have hlam : 0 < perronEigenvalue A := perronEigenvalue_pos A hirr
  rw [weightedMatrix_eq_smul_unitStepMatrix, weightedMatrix_eq_smul_unitStepMatrix]
  simp only [Matrix.smul_apply, smul_eq_mul, ← mul_sub, unitStepMatrix_apply]
  by_cases hij : (i, j) ∈ A.edges
  · let a₀ : ℤ := (A.label ⟨(i, j), hij⟩ : ℤ)
    have harg : -2 * (Real.pi : ℂ) * Complex.I * (a₀ : ℂ) * (s : ℂ) =
        (((-2 * Real.pi * (a₀ : ℝ) * s : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    simp only [hij, ↓reduceDIte, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    rw [show (A.label ⟨(i, j), hij⟩ : ℤ) = a₀ from rfl, harg, norm_mul, ← Complex.ofReal_inv,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlam),
      show transitionMatrixReal A i j = 1 by
        simp [transitionMatrixReal_apply, transitionMatrix_apply, hij],
      mul_one, mul_comm (2 * Real.pi * |s|)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hlam.le)
    have hexp : ‖Complex.exp (((-2 * Real.pi * (a₀ : ℝ) * s : ℝ) : ℂ) * Complex.I) - 1‖ ≤
        |-2 * Real.pi * (a₀ : ℝ) * s| := by
      rw [mul_comm _ Complex.I, ← Real.norm_eq_abs]; exact Real.norm_exp_I_mul_ofReal_sub_one_le
    refine hexp.trans ?_
    rw [abs_mul, abs_mul, show |-2 * Real.pi| = 2 * Real.pi by
      rw [show (-2 : ℝ) * Real.pi = -(2 * Real.pi) by ring, abs_neg,
        abs_of_pos (mul_pos zero_lt_two Real.pi_pos)]]
    calc 2 * Real.pi * |(a₀ : ℝ)| * |s|
        ≤ 2 * Real.pi * 1 * |s| := by gcongr; exact halph a₀ (A.label ⟨(i, j), hij⟩).2
      _ = 2 * Real.pi * |s| := by ring
  · simp only [hij, ↓reduceDIte, sub_self, mul_zero, norm_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (inv_nonneg.mpr hlam.le))
      (transitionMatrixReal_nonneg A i j)

private theorem weightedMatrix_zero_mulVec_of_right {V : Type*} [Fintype V] [Nonempty V]
    (A : LabeledAutomaton V) (hirr : (transitionMatrixReal A).IsIrreducible) {vR : V → ℝ}
    (hvR_eig : transitionMatrixReal A *ᵥ vR = perronEigenvalue A • vR) :
    weightedMatrix A 0 *ᵥ (fun i ↦ (vR i : ℂ)) = fun i ↦ (vR i : ℂ) := by
  have hlam_ne : (perronEigenvalue A : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (perronEigenvalue_pos A hirr).ne'
  ext i
  rw [Matrix.mulVec, dotProduct, weightedMatrix_zero]
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  have hsum : (∑ j : V, (transitionMatrix A i j : ℂ) * (vR j : ℂ)) =
      (perronEigenvalue A : ℂ) * (vR i : ℂ) := by
    have hreal := congrFun hvR_eig i
    rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hreal
    have hcast := congrArg (Complex.ofReal : ℝ → ℂ) hreal
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, transitionMatrixReal_apply,
      Complex.ofReal_natCast] at hcast
    exact hcast
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ hlam_ne, one_mul]

private theorem norm_weightedMatrix_mulVec_sub_self_le {V : Type*} [Fintype V]
    [Nonempty V] (A : LabeledAutomaton V) (hirr : (transitionMatrixReal A).IsIrreducible)
    (halph : ∀ a ∈ A.alphabet, |(a : ℝ)| ≤ 1) {vR : V → ℝ} (hvR_pos : ∀ i, 0 < vR i)
    (hvR_eig : transitionMatrixReal A *ᵥ vR = perronEigenvalue A • vR) (s : ℝ) (i : V) :
    ‖(weightedMatrix A s *ᵥ (fun j ↦ (vR j : ℂ)) - fun j ↦ (vR j : ℂ)) i‖ ≤
      (2 * Real.pi * |s|) * vR i := by
  have hlam : 0 < perronEigenvalue A := perronEigenvalue_pos A hirr
  have hv0 := weightedMatrix_zero_mulVec_of_right A hirr hvR_eig
  have hsub : weightedMatrix A s *ᵥ (fun j ↦ (vR j : ℂ)) - (fun j ↦ (vR j : ℂ)) =
      (weightedMatrix A s - weightedMatrix A 0) *ᵥ (fun j ↦ (vR j : ℂ)) := by
    conv_lhs => arg 2; rw [← hv0]
    rw [Matrix.sub_mulVec]
  rw [hsub, Matrix.mulVec, dotProduct]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j : V, ‖(weightedMatrix A s - weightedMatrix A 0) i j * (vR j : ℂ)‖
      ≤ ∑ j : V, ((2 * Real.pi * |s|) * (perronEigenvalue A)⁻¹ * transitionMatrixReal A i j) *
          vR j := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hvR_pos j).le, Matrix.sub_apply]
        exact mul_le_mul_of_nonneg_right
          (norm_weightedMatrix_sub_zero_apply_le_unit A hirr halph s i j) (hvR_pos j).le
    _ = (2 * Real.pi * |s|) * (perronEigenvalue A)⁻¹ *
          ∑ j : V, transitionMatrixReal A i j * vR j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = (2 * Real.pi * |s|) * vR i := by
        have hi := congrFun hvR_eig i
        rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hi
        rw [hi]; have hlam_ne : perronEigenvalue A ≠ 0 := hlam.ne'; field_simp

private theorem norm_tailProd_mulVec_le {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (A : LabeledAutomaton V) (hirr : (transitionMatrixReal A).IsIrreducible) {vR : V → ℝ}
    (hvR_pos : ∀ i, 0 < vR i)
    (hvR_eig : transitionMatrixReal A *ᵥ vR = perronEigenvalue A • vR)
    {C : ℝ} {y : V → ℂ} (hy : ∀ i, ‖y i‖ ≤ C * vR i) (β t : ℝ) (K m : ℕ) (i : V) :
    ‖(tailProd A β t K m *ᵥ y) i‖ ≤ C * vR i := by
  induction m generalizing y with
  | zero => simpa [tailProd] using hy i
  | succ m ih =>
    rw [tailProd, ← Matrix.mulVec_mulVec]
    exact ih (fun j ↦ norm_weightedMatrix_mulVec_le A hirr hvR_pos hvR_eig hy _ j)

private theorem norm_partialWeightedProduct_mulVec_le {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (A : LabeledAutomaton V) (hirr : (transitionMatrixReal A).IsIrreducible)
    {vR : V → ℝ} (hvR_pos : ∀ i, 0 < vR i)
    (hvR_eig : transitionMatrixReal A *ᵥ vR = perronEigenvalue A • vR)
    {C : ℝ} {y : V → ℂ} (hy : ∀ i, ‖y i‖ ≤ C * vR i) (β t : ℝ) (K : ℕ) (i : V) :
    ‖(partialWeightedProduct A β t K *ᵥ y) i‖ ≤ C * vR i := by
  have h0 := partialWeightedProduct_add A β t 0 K
  simp only [zero_add, partialWeightedProduct_zero, Matrix.one_mul] at h0
  rw [h0]; exact norm_tailProd_mulVec_le A hirr hvR_pos hvR_eig hy β t 0 K i

private theorem norm_tailProd_sub_self_mulVec_le {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (A : LabeledAutomaton V) (hirr : (transitionMatrixReal A).IsIrreducible)
    (halph : ∀ a ∈ A.alphabet, |(a : ℝ)| ≤ 1) {vR : V → ℝ} (hvR_pos : ∀ i, 0 < vR i)
    (hvR_eig : transitionMatrixReal A *ᵥ vR = perronEigenvalue A • vR)
    (K m : ℕ) (i : V) :
    ‖(tailProd A 2 1 K m *ᵥ (fun j ↦ (vR j : ℂ)) - fun j ↦ (vR j : ℂ)) i‖ ≤
      (2 * Real.pi / (2 : ℝ) ^ K) * vR i := by
  let vRC : V → ℂ := fun j ↦ (vR j : ℂ)
  have hsum_le : ∀ m : ℕ, ∀ i : V, ‖(tailProd A 2 1 K m *ᵥ vRC - vRC) i‖ ≤
      (∑ r ∈ Finset.range m, 2 * Real.pi * ((2⁻¹ : ℝ) ^ (K + r + 1))) * vR i := by
    intro m; induction m with
    | zero => intro i; simp [tailProd]
    | succ m ih =>
      intro i
      let s : ℝ := (2 : ℝ) ^ (-((K + m : ℕ) + 1 : ℤ)) * 1
      have hs_abs : |s| = (2⁻¹ : ℝ) ^ (K + m + 1) := by
        have hexp : -(↑K + ↑m + 1 : ℤ) = -(((K + m + 1 : ℕ) : ℤ)) := by push_cast; ring
        dsimp [s]; rw [mul_one, hexp, zpow_neg, zpow_natCast, ← inv_pow,
          abs_of_nonneg (pow_nonneg (by norm_num) _)]
      have hdecomp : tailProd A 2 1 K (m + 1) *ᵥ vRC - vRC =
          tailProd A 2 1 K m *ᵥ (weightedMatrix A s *ᵥ vRC - vRC) +
            (tailProd A 2 1 K m *ᵥ vRC - vRC) := by
        simp only [tailProd, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub]; abel
      rw [hdecomp, Pi.add_apply]
      have hstep : ∀ j : V, ‖(weightedMatrix A s *ᵥ vRC - vRC) j‖ ≤
          (2 * Real.pi * (2⁻¹ : ℝ) ^ (K + m + 1)) * vR j := fun j ↦ by
        rw [← hs_abs]; exact norm_weightedMatrix_mulVec_sub_self_le A hirr halph hvR_pos hvR_eig s j
      refine (norm_add_le _ _).trans ((add_le_add
        (norm_tailProd_mulVec_le A hirr hvR_pos hvR_eig hstep 2 1 K m i) (ih i)).trans_eq ?_)
      rw [Finset.sum_range_succ, add_mul, add_comm]
  refine (hsum_le m i).trans (mul_le_mul_of_nonneg_right ?_ (hvR_pos i).le)
  have hfactor : (∑ r ∈ Finset.range m, 2 * Real.pi * (2⁻¹ : ℝ) ^ (K + r + 1)) =
      (2 * Real.pi * (2⁻¹ : ℝ) ^ (K + 1)) * ∑ r ∈ Finset.range m, (2⁻¹ : ℝ) ^ r := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [show K + r + 1 = (K + 1) + r by omega, pow_add]; ring
  have hgeom : (∑ r ∈ Finset.range m, (2⁻¹ : ℝ) ^ r) ≤ 2 := by
    rw [geom_sum_eq (by norm_num : (2⁻¹ : ℝ) ≠ 1)]
    have hp : 0 ≤ (2⁻¹ : ℝ) ^ m := pow_nonneg (by norm_num) m
    rw [show ((2⁻¹ : ℝ) ^ m - 1) / ((2⁻¹ : ℝ) - 1) = 2 - 2 * (2⁻¹ : ℝ) ^ m by ring]; linarith
  rw [hfactor]
  calc (2 * Real.pi * (2⁻¹ : ℝ) ^ (K + 1)) * ∑ r ∈ Finset.range m, (2⁻¹ : ℝ) ^ r
      ≤ (2 * Real.pi * (2⁻¹ : ℝ) ^ (K + 1)) * 2 := mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = 2 * Real.pi / (2 : ℝ) ^ K := by rw [pow_succ', inv_pow, div_eq_mul_inv]; ring

private theorem norm_div_dotProduct_infiniteWeightedProduct_sub_partial_le
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (A : LabeledAutomaton V) (hprim : (transitionMatrixReal A).IsPrimitive)
    (halph : ∀ a ∈ A.alphabet, |(a : ℝ)| ≤ 1) {vR : V → ℝ} (hvR_pos : ∀ i, 0 < vR i)
    (hvR_eig : transitionMatrixReal A *ᵥ vR = perronEigenvalue A • vR)
    {u : V → ℝ} (hu_nn : ∀ i, 0 ≤ u i) (hu_pos : 0 < u ⬝ᵥ vR) (K : ℕ) :
    let uC : V → ℂ := fun i ↦ (u i : ℂ); let vRC : V → ℂ := fun i ↦ (vR i : ℂ)
    ‖((uC ᵥ* infiniteWeightedProduct A 2 1) ⬝ᵥ vRC) / ((u ⬝ᵥ vR : ℝ) : ℂ) -
        ((uC ᵥ* partialWeightedProduct A 2 1 K) ⬝ᵥ vRC) / ((u ⬝ᵥ vR : ℝ) : ℂ)‖ ≤
      2 * Real.pi / (2 : ℝ) ^ K := by
  intro uC vRC; have hirr := hprim.isIrreducible
  have hfin : ∀ m : ℕ, ∀ i : V, ‖(partialWeightedProduct A 2 1 (K + m) *ᵥ vRC -
      partialWeightedProduct A 2 1 K *ᵥ vRC) i‖ ≤ (2 * Real.pi / (2 : ℝ) ^ K) * vR i := fun m i ↦ by
    rw [show partialWeightedProduct A 2 1 (K + m) *ᵥ vRC - partialWeightedProduct A 2 1 K *ᵥ vRC =
        partialWeightedProduct A 2 1 K *ᵥ (tailProd A 2 1 K m *ᵥ vRC - vRC) by
      rw [partialWeightedProduct_add, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub]]
    exact norm_partialWeightedProduct_mulVec_le A hirr hvR_pos hvR_eig
      (norm_tailProd_sub_self_mulVec_le A hirr halph hvR_pos hvR_eig K m) 2 1 K i
  have hlim : ∀ i : V,
      ‖(infiniteWeightedProduct A 2 1 *ᵥ vRC - partialWeightedProduct A 2 1 K *ᵥ vRC) i‖ ≤
        (2 * Real.pi / (2 : ℝ) ^ K) * vR i := fun i ↦ by
    have hP : Tendsto (fun m : ℕ ↦ partialWeightedProduct A 2 1 (K + m)) atTop
        (nhds (infiniteWeightedProduct A 2 1)) := by
      simp_rw [Nat.add_comm K]
      exact (tendsto_partialWeightedProduct A hprim (by norm_num) 1).comp (tendsto_add_atTop_nat K)
    have hcont : Continuous fun B : Matrix V V ℂ ↦
        ‖(B *ᵥ vRC - partialWeightedProduct A 2 1 K *ᵥ vRC) i‖ :=
      continuous_norm.comp ((continuous_apply i).comp
        ((continuous_id.matrix_mulVec continuous_const).sub continuous_const))
    exact le_of_tendsto (hcont.continuousAt.tendsto.comp hP) (Eventually.of_forall fun m ↦ hfin m i)
  have hnum : ‖((uC ᵥ* infiniteWeightedProduct A 2 1) ⬝ᵥ vRC) -
      ((uC ᵥ* partialWeightedProduct A 2 1 K) ⬝ᵥ vRC)‖ ≤
        (2 * Real.pi / (2 : ℝ) ^ K) * (u ⬝ᵥ vR) := by
    rw [← Matrix.dotProduct_mulVec, ← Matrix.dotProduct_mulVec, ← dotProduct_sub, dotProduct]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i : V, ‖uC i * (infiniteWeightedProduct A 2 1 *ᵥ vRC -
            partialWeightedProduct A 2 1 K *ᵥ vRC) i‖
        ≤ ∑ i : V, u i * ((2 * Real.pi / (2 : ℝ) ^ K) * vR i) :=
          Finset.sum_le_sum fun i _ ↦ by
            dsimp only [uC]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hu_nn i)]
            exact mul_le_mul_of_nonneg_left (hlim i) (hu_nn i)
      _ = (2 * Real.pi / (2 : ℝ) ^ K) * (u ⬝ᵥ vR) := by
          rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [← sub_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hu_pos.le]
  exact (div_le_div_of_nonneg_right hnum hu_pos.le).trans_eq (mul_div_cancel_right₀ _ hu_pos.ne')

private theorem partialWeightedProduct_eq_smul_unitProd {V : Type*} [Fintype V] [DecidableEq V]
    (A : LabeledAutomaton V) (β t : ℝ) (N : ℕ) :
    partialWeightedProduct A β t N = ((perronEigenvalue A : ℂ)⁻¹ ^ N) • unitProd A β t N := by
  induction N with
  | zero => simp [unitProd]
  | succ N ih =>
    rw [partialWeightedProduct_succ, ih, weightedMatrix_eq_smul_unitStepMatrix,
      smul_mul_smul_comm, ← pow_succ]
    simp only [unitProd, List.ofFn_succ', List.prod_concat]; rfl

private theorem re_div_dotProduct_infiniteWeightedProduct_lt_zero
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (A : LabeledAutomaton V) (hprim : (transitionMatrixReal A).IsPrimitive)
    (halph : ∀ a ∈ A.alphabet, |(a : ℝ)| ≤ 1) {vR : V → ℝ} (hvR_pos : ∀ i, 0 < vR i)
    (hvR_eig : transitionMatrixReal A *ᵥ vR = perronEigenvalue A • vR)
    {u : V → ℝ} (hu_nn : ∀ i, 0 ≤ u i) (hu_pos : 0 < u ⬝ᵥ vR)
    (hneg : (((fun i ↦ (u i : ℂ)) ᵥ* unitProd A 2 1 8) ⬝ᵥ (fun i ↦ (vR i : ℂ))).re * 10000 +
        246 * (perronEigenvalue A ^ 8 * (u ⬝ᵥ vR)) < 0) :
    let uC : V → ℂ := fun i ↦ (u i : ℂ); let vRC : V → ℂ := fun i ↦ (vR i : ℂ)
    ((((uC ᵥ* infiniteWeightedProduct A 2 1) ⬝ᵥ vRC) / ((u ⬝ᵥ vR : ℝ) : ℂ)).re) < 0 := by
  intro uC vRC
  have hlam : 0 < perronEigenvalue A := perronEigenvalue_pos A hprim.isIrreducible
  let z : ℂ := ((uC ᵥ* infiniteWeightedProduct A 2 1) ⬝ᵥ vRC) / ((u ⬝ᵥ vR : ℝ) : ℂ)
  let z8 : ℂ := ((uC ᵥ* partialWeightedProduct A 2 1 8) ⬝ᵥ vRC) / ((u ⬝ᵥ vR : ℝ) : ℂ)
  have herr := norm_div_dotProduct_infiniteWeightedProduct_sub_partial_le A hprim halph hvR_pos
    hvR_eig hu_nn hu_pos 8
  have hre_diff : z.re - z8.re ≤ 2 * Real.pi / (2 : ℝ) ^ 8 :=
    (le_abs_self _).trans ((Complex.sub_re z z8 ▸ Complex.abs_re_le_norm (z - z8)).trans herr)
  have hpi : 2 * Real.pi / (2 : ℝ) ^ 8 < (246 : ℝ) / 10000 := by linarith [Real.pi_lt_d4]
  let D : ℝ := perronEigenvalue A ^ 8 * (u ⬝ᵥ vR)
  have hD_pos : 0 < D := mul_pos (pow_pos hlam 8) hu_pos
  let w : ℂ := (uC ᵥ* unitProd A 2 1 8) ⬝ᵥ vRC
  have hz8_eq : z8 = ((D⁻¹ : ℝ) : ℂ) * w := by
    dsimp only [z8, D, w]
    rw [partialWeightedProduct_eq_smul_unitProd, Matrix.vecMul_smul, smul_dotProduct,
      smul_eq_mul, div_eq_mul_inv]
    simp only [inv_pow, mul_inv, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]; ring
  have hz8_re : z8.re = D⁻¹ * w.re := by rw [hz8_eq, Complex.re_ofReal_mul]
  have hz8_bound : z8.re + (246 : ℝ) / 10000 < 0 := by
    rw [hz8_re, show D⁻¹ * w.re + 246 / 10000 = (w.re * 10000 + 246 * D) / (10000 * D) by
      have hD_ne : D ≠ 0 := hD_pos.ne'; field_simp]
    exact div_neg_of_neg_of_pos hneg (by positivity)
  linarith

end TailBound

/-! ### 4. Half-angle trigonometric bounds and kernel-verified interval evaluation -/

section IntervalVerification

private def S : ℤ := 1000000

private abbrev IVal := ℤ × ℤ

private def inIVal (iv : IVal) (x : ℝ) : Prop :=
  (iv.1 : ℝ) ≤ x * (S : ℝ) ∧ x * (S : ℝ) ≤ (iv.2 : ℝ)

private theorem S_real_pos : (0 : ℝ) < (S : ℝ) := by norm_num [S]
private theorem S_ne_zero : S ≠ 0 := by decide
private def iadd (a b : IVal) : IVal := (a.1 + b.1, a.2 + b.2)
private def isub (a b : IVal) : IVal := (a.1 - b.2, a.2 - b.1)
private def ineg (a : IVal) : IVal := (-a.2, -a.1)
private def iconst (n : ℤ) : IVal := (n * S, n * S)

private def ismul (c : ℤ) (a : IVal) : IVal :=
  if 0 ≤ c then (c * a.1, c * a.2) else (c * a.2, c * a.1)

private def imul (a b : IVal) : IVal :=
  let lo := min (min (a.1 * b.1) (a.1 * b.2)) (min (a.2 * b.1) (a.2 * b.2))
  let hi := max (max (a.1 * b.1) (a.1 * b.2)) (max (a.2 * b.1) (a.2 * b.2))
  (lo / S, -((-hi) / S))

private theorem inIVal_iadd {a b : IVal} {x y : ℝ}
    (ha : inIVal a x) (hb : inIVal b y) : inIVal (iadd a b) (x + y) := by
  refine ⟨?_, ?_⟩ <;> dsimp [iadd] <;> push_cast <;> linarith [ha.1, ha.2, hb.1, hb.2]

private theorem inIVal_isub {a b : IVal} {x y : ℝ}
    (ha : inIVal a x) (hb : inIVal b y) : inIVal (isub a b) (x - y) := by
  refine ⟨?_, ?_⟩ <;> dsimp [isub] <;> push_cast <;> linarith [ha.1, ha.2, hb.1, hb.2]

private theorem inIVal_ineg {a : IVal} {x : ℝ}
    (ha : inIVal a x) : inIVal (ineg a) (-x) := by
  refine ⟨?_, ?_⟩ <;> dsimp [ineg] <;> push_cast <;> linarith [ha.1, ha.2]

private theorem inIVal_iconst (n : ℤ) {r : ℝ} (h : (n : ℝ) = r := by norm_num) :
    inIVal (iconst n) r := by
  rw [← h]; refine ⟨?_, ?_⟩ <;> dsimp [iconst] <;> push_cast <;> linarith

private theorem inIVal_ismul (c : ℤ) {a : IVal} {x : ℝ} (ha : inIVal a x) :
    inIVal (ismul c a) ((c : ℝ) * x) := by
  dsimp [ismul]; split_ifs with hc
  · have hcR : (0 : ℝ) ≤ (c : ℝ) := Int.cast_nonneg hc
    refine ⟨?_, ?_⟩ <;> push_cast <;> nlinarith [ha.1, ha.2]
  · have hcR : (c : ℝ) ≤ 0 := Int.cast_nonpos.mpr (le_of_not_ge hc)
    refine ⟨?_, ?_⟩ <;> push_cast <;> nlinarith [ha.1, ha.2]

private theorem inIVal_imul {a b : IVal} {x y : ℝ}
    (ha : inIVal a x) (hb : inIVal b y) : inIVal (imul a b) (x * y) := by
  let x' := x * (S : ℝ); let y' := y * (S : ℝ)
  let lo := min (min (a.1 * b.1) (a.1 * b.2)) (min (a.2 * b.1) (a.2 * b.2))
  let hi := max (max (a.1 * b.1) (a.1 * b.2)) (max (a.2 * b.1) (a.2 * b.2))
  have hlo : (lo : ℝ) ≤ x' * y' := by
    dsimp only [lo]; push_cast; simp only [min_le_iff]
    rcases le_total 0 y' with hy | hy
    · have h1 := mul_le_mul_of_nonneg_right ha.1 hy
      rcases le_total 0 (a.1 : ℝ) with h | h
      · exact Or.inl (Or.inl ((mul_le_mul_of_nonneg_left hb.1 h).trans h1))
      · exact Or.inl (Or.inr ((mul_le_mul_of_nonpos_left hb.2 h).trans h1))
    · have h1 := mul_le_mul_of_nonpos_right ha.2 hy
      rcases le_total 0 (a.2 : ℝ) with h | h
      · exact Or.inr (Or.inl ((mul_le_mul_of_nonneg_left hb.1 h).trans h1))
      · exact Or.inr (Or.inr ((mul_le_mul_of_nonpos_left hb.2 h).trans h1))
  have hhi : x' * y' ≤ (hi : ℝ) := by
    dsimp only [hi]; push_cast; simp only [le_max_iff]
    rcases le_total 0 y' with hy | hy
    · have h1 := mul_le_mul_of_nonneg_right ha.2 hy
      rcases le_total 0 (a.2 : ℝ) with h | h
      · exact Or.inr (Or.inr (h1.trans (mul_le_mul_of_nonneg_left hb.2 h)))
      · exact Or.inr (Or.inl (h1.trans (mul_le_mul_of_nonpos_left hb.1 h)))
    · have h1 := mul_le_mul_of_nonpos_right ha.1 hy
      rcases le_total 0 (a.1 : ℝ) with h | h
      · exact Or.inl (Or.inr (h1.trans (mul_le_mul_of_nonneg_left hb.2 h)))
      · exact Or.inl (Or.inl (h1.trans (mul_le_mul_of_nonpos_left hb.1 h)))
  have hdiv_lo : ((lo / S : ℤ) : ℝ) * (S : ℝ) ≤ (lo : ℝ) := by
    exact_mod_cast Int.ediv_mul_le lo S_ne_zero
  have hdiv_hi : (hi : ℝ) ≤ ((-((-hi) / S) : ℤ) : ℝ) * (S : ℝ) := by
    have hneg : ((-hi) / S) * S ≤ -hi := Int.ediv_mul_le (-hi) S_ne_zero
    exact_mod_cast (show hi ≤ -((-hi) / S) * S by linarith)
  have hxy : x' * y' = x * y * (S : ℝ) * (S : ℝ) := by dsimp [x', y']; ring
  exact ⟨le_of_mul_le_mul_right (hdiv_lo.trans (hlo.trans_eq hxy)) S_real_pos,
    le_of_mul_le_mul_right ((hxy ▸ hhi).trans hdiv_hi) S_real_pos⟩

private abbrev CVal := IVal × IVal
private def inCVal (c : CVal) (z : ℂ) : Prop := inIVal c.1 z.re ∧ inIVal c.2 z.im
private def cadd (u v : CVal) : CVal := (iadd u.1 v.1, iadd u.2 v.2)
private def cmul (u v : CVal) : CVal :=
  (isub (imul u.1 v.1) (imul u.2 v.2), iadd (imul u.1 v.2) (imul u.2 v.1))

private theorem inCVal_cadd {u v : CVal} {z w : ℂ}
    (hu : inCVal u z) (hv : inCVal v w) : inCVal (cadd u v) (z + w) :=
  ⟨inIVal_iadd hu.1 hv.1, inIVal_iadd hu.2 hv.2⟩

private theorem inCVal_cmul {u v : CVal} {z w : ℂ}
    (hu : inCVal u z) (hv : inCVal v w) : inCVal (cmul u v) (z * w) :=
  ⟨by rw [Complex.mul_re]; exact inIVal_isub (inIVal_imul hu.1 hv.1) (inIVal_imul hu.2 hv.2),
   by rw [Complex.mul_im]; exact inIVal_iadd (inIVal_imul hu.1 hv.2) (inIVal_imul hu.2 hv.1)⟩

private theorem inCVal_ofReal {iv : IVal} {r : ℝ} (h : inIVal iv r) :
    inCVal (iv, (0, 0)) (r : ℂ) := ⟨by simpa using h, by simp [inIVal]⟩

private theorem inIVal_cos_sin_half {θ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi)
    {a b c d u v : ℤ} (hcos : inIVal (a, b) (Real.cos θ))
    (hc0 : 0 ≤ c) (hd0 : 0 ≤ d) (hu0 : 0 ≤ u) (hv0 : 0 ≤ v)
    (hc_lo : 2 * c ^ 2 ≤ S * (a + S)) (hd_hi : S * (b + S) ≤ 2 * d ^ 2)
    (hu_lo : 2 * u ^ 2 ≤ S * (S - b)) (hv_hi : S * (S - a) ≤ 2 * v ^ 2) :
    inIVal (c, d) (Real.cos (θ / 2)) ∧ inIVal (u, v) (Real.sin (θ / 2)) := by
  have hcos_nn : 0 ≤ Real.cos (θ / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
  have hsin_nn : 0 ≤ Real.sin (θ / 2) := Real.sin_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hcos_dbl : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
    rw [← Real.cos_two_mul, show 2 * (θ / 2) = θ by ring]
  have hsin_dbl : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    rw [hcos_dbl, show Real.cos (θ / 2) ^ 2 = 1 - Real.sin (θ / 2) ^ 2 by
      linarith [Real.cos_sq_add_sin_sq (θ / 2)]]; ring
  let x : ℝ := Real.cos (θ / 2) * (S : ℝ); let y : ℝ := Real.sin (θ / 2) * (S : ℝ)
  have hx_nn : 0 ≤ x := mul_nonneg hcos_nn S_real_pos.le
  have hy_nn : 0 ≤ y := mul_nonneg hsin_nn S_real_pos.le
  have hx_sq : 2 * x ^ 2 = (S : ℝ) * (Real.cos θ * (S : ℝ) + (S : ℝ)) := by
    dsimp [x]; rw [hcos_dbl]; ring
  have hy_sq : 2 * y ^ 2 = (S : ℝ) * ((S : ℝ) - Real.cos θ * (S : ℝ)) := by
    dsimp [y]; rw [hsin_dbl]; ring
  have h1 : (2 : ℝ) * c ^ 2 ≤ S * (a + S) := by exact_mod_cast hc_lo
  have h2 : (S : ℝ) * (b + S) ≤ 2 * d ^ 2 := by exact_mod_cast hd_hi
  have h3 : (2 : ℝ) * u ^ 2 ≤ S * (S - b) := by exact_mod_cast hu_lo
  have h4 : (S : ℝ) * (S - a) ≤ 2 * v ^ 2 := by exact_mod_cast hv_hi
  have hcR : (0 : ℝ) ≤ c := Int.cast_nonneg hc0; have hdR : (0 : ℝ) ≤ d := Int.cast_nonneg hd0
  have huR : (0 : ℝ) ≤ u := Int.cast_nonneg hu0; have hvR : (0 : ℝ) ≤ v := Int.cast_nonneg hv0
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> by_contra hlt <;> push Not at hlt <;>
    nlinarith [hcos.1, hcos.2, S_real_pos]

private def csVal : Fin 8 → CVal
  | 0 => ((-S, -S), (0, 0))
  | 1 => ((0, 0), (S, S))
  | 2 => ((707106, 707107), (707106, 707107))
  | 3 => ((923879, 923880), (382683, 382684))
  | 4 => ((980785, 980786), (195089, 195092))
  | 5 => ((995184, 995185), (98015, 98018))
  | 6 => ((998795, 998796), (49066, 49072))
  | 7 => ((999698, 999699), (24535, 24546))

private theorem csVal_step_ok : ∀ j : Fin 6,
    let p := csVal ⟨j.1 + 1, by omega⟩; let q := csVal ⟨j.1 + 2, by omega⟩
    0 ≤ q.1.1 ∧ 0 ≤ q.1.2 ∧ 0 ≤ q.2.1 ∧ 0 ≤ q.2.2 ∧
      2 * q.1.1 ^ 2 ≤ S * (p.1.1 + S) ∧ S * (p.1.2 + S) ≤ 2 * q.1.2 ^ 2 ∧
      2 * q.2.1 ^ 2 ≤ S * (S - p.1.2) ∧ S * (S - p.1.1) ≤ 2 * q.2.2 ^ 2 := by
  decide

private theorem inIVal_csVal (k : Fin 8) :
    inIVal (csVal k).1 (Real.cos (Real.pi / (2 : ℝ) ^ (k : ℕ))) ∧
      inIVal (csVal k).2 (Real.sin (Real.pi / (2 : ℝ) ^ (k : ℕ))) := by
  have htail : ∀ j : ℕ, (hj : j ≤ 6) →
      inIVal (csVal ⟨j + 1, by omega⟩).1 (Real.cos (Real.pi / (2 : ℝ) ^ (j + 1))) ∧
        inIVal (csVal ⟨j + 1, by omega⟩).2 (Real.sin (Real.pi / (2 : ℝ) ^ (j + 1))) := by
    intro j; induction j with
    | zero =>
      intro _
      simp only [csVal, zero_add, pow_one, Real.cos_pi_div_two, Real.sin_pi_div_two, inIVal]
      norm_num [S]
    | succ j ih =>
      intro hj
      rcases csVal_step_ok ⟨j, by omega⟩ with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
      rw [show Real.pi / (2 : ℝ) ^ (j + 1 + 1) = (Real.pi / (2 : ℝ) ^ (j + 1)) / 2 by
        rw [pow_succ]; ring]
      exact inIVal_cos_sin_half (by positivity)
        (div_le_self Real.pi_pos.le (one_le_pow₀ (by norm_num)))
        (ih (by omega)).1 h1 h2 h3 h4 h5 h6 h7 h8
  cases k with | mk n hn =>
  rcases n with _ | m
  · simp only [csVal, pow_zero, div_one, Real.cos_pi, Real.sin_pi, inIVal]; norm_num [S]
  · exact htail m (by omega)

private theorem re_exp_ofReal_mul_I (θ : ℝ) :
    (Complex.exp ((θ : ℂ) * Complex.I)).re = Real.cos θ := by
  rw [Complex.exp_mul_I]; simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]

private theorem im_exp_ofReal_mul_I (θ : ℝ) :
    (Complex.exp ((θ : ℂ) * Complex.I)).im = Real.sin θ := by
  rw [Complex.exp_mul_I]; simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]

private theorem neg_two_pi_mul_dyadic (k : ℕ) :
    -2 * Real.pi * ((2 : ℝ) ^ (-((k : ℤ) + 1)) * 1) = -(Real.pi / (2 : ℝ) ^ k) := by
  have hexp : -((k : ℤ) + 1) = -(((k + 1 : ℕ) : ℤ)) := by push_cast; ring
  rw [mul_one, hexp, zpow_neg, zpow_natCast, pow_succ']; field_simp

private theorem unitProd_eight_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    (A : LabeledAutomaton V) (y : V → ℂ) :
    unitProd A 2 1 8 *ᵥ y =
      let st := fun k : ℕ ↦ unitStepMatrix A ((2 : ℝ) ^ (-((k : ℤ) + 1)) * 1)
      st 0 *ᵥ (st 1 *ᵥ (st 2 *ᵥ (st 3 *ᵥ (st 4 *ᵥ (st 5 *ᵥ (st 6 *ᵥ (st 7 *ᵥ y))))))) := by
  rw [unitProd]
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
    Fin.val_zero, Fin.val_succ, Nat.cast_zero, Nat.cast_add, Nat.cast_one, ← Matrix.mulVec_mulVec]
  rfl

private theorem unitStepMatrix_apply_eq_match {V : Type*} [DecidableEq V]
    (A : LabeledAutomaton V) (halph : ∀ a ∈ A.alphabet, a = -1 ∨ a = 0 ∨ a = 1)
    (opt : V → V → Option ℤ)
    (hopt : ∀ i j,
      (if h : (i, j) ∈ A.edges then some (A.label ⟨(i, j), h⟩ : ℤ) else none) = opt i j)
    (t : ℝ) (i j : V) :
    unitStepMatrix A t i j =
      match opt i j with
      | some 0 => 1
      | some 1 => Complex.exp (((-2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
      | some (-1) => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
      | _ => 0 := by
  rw [unitStepMatrix_apply]; have h := hopt i j
  by_cases hij : (i, j) ∈ A.edges
  · simp only [hij, ↓reduceDIte] at h ⊢; rw [← h]
    rcases halph _ (A.label ⟨(i, j), hij⟩).2 with hl | hl | hl
    · simp only [hl]; congr 1; push_cast; ring
    · simp [hl]
    · simp only [hl]; congr 1; push_cast; ring
  · simp only [hij, ↓reduceDIte] at h ⊢; rw [← h]

private def lsbEdgeOpt (i j : Fin 5) : Option ℤ :=
  match i.1, j.1 with
  | 0, 0 => some 0 | 0, 1 => some 1 | 0, 2 => some (-1)
  | 1, 0 => some 0 | 1, 3 => some 1 | 2, 0 => some 0 | 2, 4 => some (-1)
  | 3, 1 => some 0 | 4, 2 => some 0 | _, _ => none

private theorem lsbEdgeOpt_eq (i j : Fin 5) :
    (if h : (i, j) ∈ lsbMinWeightAutomaton.edges then
        some (lsbMinWeightAutomaton.label ⟨(i, j), h⟩ : ℤ) else none) = lsbEdgeOpt i j := by
  simp only [lsbMinWeightAutomaton_label, lsbMinWeightAutomaton_edges]; revert i j; decide

private theorem unitStepMatrix_lsb_mulVec (t : ℝ) (y : Fin 5 → ℂ) :
    let w₁ := Complex.exp (((-2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
    let wₙ := Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
    unitStepMatrix lsbMinWeightAutomaton t *ᵥ y =
      ![y 0 + w₁ * y 1 + wₙ * y 2, y 0 + w₁ * y 3, y 0 + wₙ * y 4, y 1, y 2] := by
  have halph : ∀ a ∈ lsbMinWeightAutomaton.alphabet, a = -1 ∨ a = 0 ∨ a = 1 := fun a ha ↦ by
    simp only [lsbMinWeightAutomaton_alphabet, Finset.mem_insert, Finset.mem_singleton] at ha; omega
  ext i; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_five]
  simp_rw [unitStepMatrix_apply_eq_match lsbMinWeightAutomaton halph lsbEdgeOpt lsbEdgeOpt_eq t i]
  fin_cases i <;> simp [lsbEdgeOpt]

private def msbEdgeOpt (i j : Fin 8) : Option ℤ :=
  match i.1, j.1 with
  | 0, 0 => some 0 | 0, 1 => some 1 | 0, 2 => some (-1)
  | 1, 3 => some 0 | 1, 4 => some 1 | 2, 6 => some 0 | 2, 5 => some (-1)
  | 3, 0 => some 0 | 3, 1 => some 1 | 3, 5 => some (-1) | 4, 7 => some 0 | 5, 7 => some 0
  | 6, 0 => some 0 | 6, 4 => some 1 | 6, 2 => some (-1)
  | 7, 0 => some 0 | 7, 4 => some 1 | 7, 5 => some (-1) | _, _ => none

private theorem msbEdgeOpt_eq (i j : Fin 8) :
    (if h : (i, j) ∈ msbMinWeightAutomaton.edges then
        some (msbMinWeightAutomaton.label ⟨(i, j), h⟩ : ℤ) else none) = msbEdgeOpt i j := by
  simp only [msbMinWeightAutomaton_label, msbMinWeightAutomaton_edges]; revert i j; decide

private theorem unitStepMatrix_msb_mulVec (t : ℝ) (y : Fin 8 → ℂ) :
    let w₁ := Complex.exp (((-2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
    let wₙ := Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
    unitStepMatrix msbMinWeightAutomaton t *ᵥ y =
      ![y 0 + w₁ * y 1 + wₙ * y 2, y 3 + w₁ * y 4, y 6 + wₙ * y 5,
        y 0 + w₁ * y 1 + wₙ * y 5, y 7, y 7,
        y 0 + w₁ * y 4 + wₙ * y 2, y 0 + w₁ * y 4 + wₙ * y 5] := by
  have halph : ∀ a ∈ msbMinWeightAutomaton.alphabet, a = -1 ∨ a = 0 ∨ a = 1 := fun a ha ↦ by
    simp only [msbMinWeightAutomaton_alphabet, Finset.mem_insert, Finset.mem_singleton] at ha; omega
  ext i; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
  simp_rw [unitStepMatrix_apply_eq_match msbMinWeightAutomaton halph msbEdgeOpt msbEdgeOpt_eq t i]
  fin_cases i <;> simp [msbEdgeOpt] <;> ring

private def wPosVal (k : Fin 8) : CVal := csVal k
private def wNegVal (k : Fin 8) : CVal := ((csVal k).1, ineg (csVal k).2)

private theorem inCVal_wPosVal (k : Fin 8) :
    inCVal (wPosVal k)
      (Complex.exp (((2 * Real.pi * ((2 : ℝ) ^ (-(((k : ℕ) : ℤ) + 1)) * 1) : ℝ) : ℂ) *
        Complex.I)) := by
  rw [show 2 * Real.pi * ((2 : ℝ) ^ (-(((k : ℕ) : ℤ) + 1)) * 1) =
    Real.pi / (2 : ℝ) ^ (k : ℕ) by linarith [neg_two_pi_mul_dyadic (k : ℕ)]]
  exact ⟨by rw [re_exp_ofReal_mul_I]; exact (inIVal_csVal k).1,
    by rw [im_exp_ofReal_mul_I]; exact (inIVal_csVal k).2⟩

private theorem inCVal_wNegVal (k : Fin 8) :
    inCVal (wNegVal k)
      (Complex.exp (((-2 * Real.pi * ((2 : ℝ) ^ (-(((k : ℕ) : ℤ) + 1)) * 1) : ℝ) : ℂ) *
        Complex.I)) := by
  rw [neg_two_pi_mul_dyadic]
  exact ⟨by rw [re_exp_ofReal_mul_I, Real.cos_neg]; exact (inIVal_csVal k).1,
    by rw [im_exp_ofReal_mul_I, Real.sin_neg]; exact inIVal_ineg (inIVal_csVal k).2⟩

private def lam_iv : IVal := (2170080, 2170090)
private def lam2_iv : IVal := imul lam_iv lam_iv
private def lam4_iv : IVal := imul lam2_iv lam2_iv
private def lam8_iv : IVal := imul lam4_iv lam4_iv

private theorem inIVal_lam : inIVal lam_iv (perronEigenvalue lsbMinWeightAutomaton) := by
  have h := perronEigenvalue_lsbMinWeightAutomaton_bounds
  refine ⟨?_, ?_⟩ <;> dsimp [lam_iv, S] <;> norm_num <;> linarith

private theorem inIVal_lam2 : inIVal lam2_iv (perronEigenvalue lsbMinWeightAutomaton ^ 2) := by
  rw [pow_two]; exact inIVal_imul inIVal_lam inIVal_lam

private theorem inIVal_lam8 : inIVal lam8_iv (perronEigenvalue lsbMinWeightAutomaton ^ 8) := by
  have h4 : inIVal lam4_iv (perronEigenvalue lsbMinWeightAutomaton ^ 4) := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add]; exact inIVal_imul inIVal_lam2 inIVal_lam2
  rw [show (8 : ℕ) = 4 + 4 by rfl, pow_add]; exact inIVal_imul h4 h4

private def idot : {n : ℕ} → (Fin n → IVal) → (Fin n → IVal) → IVal
  | 0, _, _ => (0, 0)
  | n + 1, a, b =>
      iadd (imul (a 0) (b 0)) (idot (fun i : Fin n ↦ a i.succ) (fun i : Fin n ↦ b i.succ))

private theorem inIVal_idot {n : ℕ} {a b : Fin n → IVal} {x y : Fin n → ℝ}
    (ha : ∀ i, inIVal (a i) (x i)) (hb : ∀ i, inIVal (b i) (y i)) :
    inIVal (idot a b) (x ⬝ᵥ y) := by
  induction n with
  | zero => simp [idot, inIVal]
  | succ n ih =>
    rw [dotProduct, Fin.sum_univ_succ]
    exact inIVal_iadd (inIVal_imul (ha 0) (hb 0)) (ih (fun i ↦ ha i.succ) (fun i ↦ hb i.succ))

private theorem re_ofReal_dotProduct {V : Type*} [Fintype V] (u : V → ℝ) (y : V → ℂ) :
    ((fun i ↦ (u i : ℂ)) ⬝ᵥ y).re = u ⬝ᵥ fun i ↦ (y i).re := by
  simp [dotProduct, Complex.re_sum]

private def initU_iv (n : ℕ) (i : Fin (n + 1)) : IVal :=
  if i = 0 then iconst 1 else iconst 0

private theorem inIVal_initU {n : ℕ} (A : LabeledAutomaton (Fin (n + 1)))
    (hI : A.initial = {0}) (i : Fin (n + 1)) :
    inIVal (initU_iv n i) (initialVec A i) := by
  simp only [initialVec_apply, hI, Finset.mem_singleton]
  dsimp [initU_iv]; split_ifs <;> [exact inIVal_iconst 1; exact inIVal_iconst 0]

private structure Vec5 where
  (v0 v1 v2 v3 v4 : CVal)
  deriving DecidableEq

private def inVec5 (v : Vec5) (y : Fin 5 → ℂ) : Prop :=
  inCVal v.v0 (y 0) ∧ inCVal v.v1 (y 1) ∧ inCVal v.v2 (y 2) ∧ inCVal v.v3 (y 3) ∧
    inCVal v.v4 (y 4)

private def vec5Re (v : Vec5) : Fin 5 → IVal := ![v.v0.1, v.v1.1, v.v2.1, v.v3.1, v.v4.1]

private theorem inIVal_vec5Re {v : Vec5} {y : Fin 5 → ℂ} (hv : inVec5 v y) (i : Fin 5) :
    inIVal (vec5Re v i) (y i).re := by
  rcases hv with ⟨h0, h1, h2, h3, h4⟩
  fin_cases i <;> [exact h0.1; exact h1.1; exact h2.1; exact h3.1; exact h4.1]

private def lsbStep (k : Fin 8) (v : Vec5) : Vec5 :=
  ⟨cadd (cadd v.v0 (cmul (wNegVal k) v.v1)) (cmul (wPosVal k) v.v2),
   cadd v.v0 (cmul (wNegVal k) v.v3), cadd v.v0 (cmul (wPosVal k) v.v4), v.v1, v.v2⟩

private theorem inVec5_lsbStep (k : Fin 8) {v : Vec5} {y : Fin 5 → ℂ} (hv : inVec5 v y) :
    inVec5 (lsbStep k v)
      (unitStepMatrix lsbMinWeightAutomaton ((2 : ℝ) ^ (-(((k : ℕ) : ℤ) + 1)) * 1) *ᵥ y) := by
  rw [unitStepMatrix_lsb_mulVec]; rcases hv with ⟨h0, h1, h2, h3, h4⟩
  exact ⟨inCVal_cadd (inCVal_cadd h0 (inCVal_cmul (inCVal_wNegVal k) h1))
      (inCVal_cmul (inCVal_wPosVal k) h2),
    inCVal_cadd h0 (inCVal_cmul (inCVal_wNegVal k) h3),
    inCVal_cadd h0 (inCVal_cmul (inCVal_wPosVal k) h4), h1, h2⟩

private def lsbVecR_iv : Fin 5 → IVal :=
  ![isub lam2_iv (iconst 1), lam_iv, lam_iv, iconst 1, iconst 1]

private theorem inIVal_lsbVecR (i : Fin 5) :
    inIVal (lsbVecR_iv i) (lsbRightPerronVec i) := by
  rw [lsbRightPerronVec_def]
  fin_cases i <;> first
    | exact inIVal_isub inIVal_lam2 (inIVal_iconst 1)
    | exact inIVal_lam | exact inIVal_iconst 1

private theorem inIVal_lsbVecL (i : Fin 5) :
    inIVal (lsbVecR_iv i) (lsbLeftPerronVec i) := by
  simpa [lsbLeftPerronVec_def, lsbRightPerronVec_def] using inIVal_lsbVecR i

private def lsbInitVec : Vec5 :=
  ⟨(lsbVecR_iv 0, (0, 0)), (lsbVecR_iv 1, (0, 0)), (lsbVecR_iv 2, (0, 0)),
   (lsbVecR_iv 3, (0, 0)), (lsbVecR_iv 4, (0, 0))⟩

private theorem inVec5_lsbInitVec :
    inVec5 lsbInitVec (fun i ↦ (lsbRightPerronVec i : ℂ)) :=
  ⟨inCVal_ofReal (inIVal_lsbVecR 0), inCVal_ofReal (inIVal_lsbVecR 1),
   inCVal_ofReal (inIVal_lsbVecR 2), inCVal_ofReal (inIVal_lsbVecR 3),
   inCVal_ofReal (inIVal_lsbVecR 4)⟩

private def lsbMid2 : Vec5 :=
  ⟨((17452225, 17452401), (-69, 69)), ((10215560, 10215643), (-106517, -106451)),
   ((10215560, 10215643), (106451, 106517)), ((4708945, 4708990), (-24546, -24535)),
   ((4708945, 4708990), (24535, 24546))⟩

private def lsbMid4 : Vec5 :=
  ⟨((80995889, 80996835), (-454, 454)), ((47762552, 47763038), (-2097637, -2097173)),
   ((47762552, 47763038), (2097173, 2097637)), ((22136085, 22136314), (-486063, -485894)),
   ((22136085, 22136314), (485894, 486063))⟩

private def lsbMid6 : Vec5 :=
  ⟨((298232675, 298238629), (-2945, 2945)), ((199933992, 199937019), (-35257953, -35254990)),
   ((199933992, 199937019), (35254990, 35257953)),
   ((101260944, 101262190), (-8920732, -8919556)), ((101260944, 101262190), (8919556, 8920732))⟩

private def lsbEnd : Vec5 :=
  ⟨((-350921377, -350895237), (-13108, 13108)), ((27779750, 27794657), (35249018, 35263925)),
   ((27779750, 27794657), (-35263925, -35249018)),
   ((289311943, 289319073), (-101265135, -101257999)),
   ((289311943, 289319073), (101257999, 101265135))⟩

private theorem lsbStep2_eq : lsbStep 6 (lsbStep 7 lsbInitVec) = lsbMid2 := by decide
private theorem lsbStep4_eq : lsbStep 4 (lsbStep 5 lsbMid2) = lsbMid4 := by decide
private theorem lsbStep6_eq : lsbStep 2 (lsbStep 3 lsbMid4) = lsbMid6 := by decide
private theorem lsbStep8_eq : lsbStep 0 (lsbStep 1 lsbMid6) = lsbEnd := by decide

private structure Vec8 where
  (v0 v1 v2 v3 v4 v5 v6 v7 : CVal)
  deriving DecidableEq

private def inVec8 (v : Vec8) (y : Fin 8 → ℂ) : Prop :=
  inCVal v.v0 (y 0) ∧ inCVal v.v1 (y 1) ∧ inCVal v.v2 (y 2) ∧ inCVal v.v3 (y 3) ∧
    inCVal v.v4 (y 4) ∧ inCVal v.v5 (y 5) ∧ inCVal v.v6 (y 6) ∧ inCVal v.v7 (y 7)

private def vec8Re (v : Vec8) : Fin 8 → IVal :=
  ![v.v0.1, v.v1.1, v.v2.1, v.v3.1, v.v4.1, v.v5.1, v.v6.1, v.v7.1]

private theorem inIVal_vec8Re {v : Vec8} {y : Fin 8 → ℂ} (hv : inVec8 v y) (i : Fin 8) :
    inIVal (vec8Re v i) (y i).re := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  fin_cases i <;>
    [exact h0.1; exact h1.1; exact h2.1; exact h3.1; exact h4.1; exact h5.1; exact h6.1; exact h7.1]

private def msbStep (k : Fin 8) (v : Vec8) : Vec8 :=
  ⟨cadd (cadd v.v0 (cmul (wNegVal k) v.v1)) (cmul (wPosVal k) v.v2),
   cadd v.v3 (cmul (wNegVal k) v.v4), cadd v.v6 (cmul (wPosVal k) v.v5),
   cadd (cadd v.v0 (cmul (wNegVal k) v.v1)) (cmul (wPosVal k) v.v5), v.v7, v.v7,
   cadd (cadd v.v0 (cmul (wNegVal k) v.v4)) (cmul (wPosVal k) v.v2),
   cadd (cadd v.v0 (cmul (wNegVal k) v.v4)) (cmul (wPosVal k) v.v5)⟩

private theorem inVec8_msbStep (k : Fin 8) {v : Vec8} {y : Fin 8 → ℂ} (hv : inVec8 v y) :
    inVec8 (msbStep k v)
      (unitStepMatrix msbMinWeightAutomaton ((2 : ℝ) ^ (-(((k : ℕ) : ℤ) + 1)) * 1) *ᵥ y) := by
  rw [unitStepMatrix_msb_mulVec]; rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  exact ⟨inCVal_cadd (inCVal_cadd h0 (inCVal_cmul (inCVal_wNegVal k) h1))
      (inCVal_cmul (inCVal_wPosVal k) h2),
    inCVal_cadd h3 (inCVal_cmul (inCVal_wNegVal k) h4),
    inCVal_cadd h6 (inCVal_cmul (inCVal_wPosVal k) h5),
    inCVal_cadd (inCVal_cadd h0 (inCVal_cmul (inCVal_wNegVal k) h1))
      (inCVal_cmul (inCVal_wPosVal k) h5), h7, h7,
    inCVal_cadd (inCVal_cadd h0 (inCVal_cmul (inCVal_wNegVal k) h4))
      (inCVal_cmul (inCVal_wPosVal k) h2),
    inCVal_cadd (inCVal_cadd h0 (inCVal_cmul (inCVal_wNegVal k) h4))
      (inCVal_cmul (inCVal_wPosVal k) h5)⟩

private def msbVecR_iv : Fin 8 → IVal :=
  ![ismul 2 (isub lam2_iv (iconst 2)), iadd lam_iv (iconst 1), iadd lam_iv (iconst 1),
    isub (iadd lam2_iv lam_iv) (iconst 2), iconst 2, iconst 2,
    isub (iadd lam2_iv lam_iv) (iconst 2), ismul 2 lam_iv]

private theorem inIVal_msbVecR (i : Fin 8) :
    inIVal (msbVecR_iv i) (msbRightPerronVec i) := by
  rw [msbRightPerronVec_def]
  fin_cases i <;> first
    | exact inIVal_ismul 2 (inIVal_isub inIVal_lam2 (inIVal_iconst 2))
    | exact inIVal_iadd inIVal_lam (inIVal_iconst 1)
    | exact inIVal_isub (inIVal_iadd inIVal_lam2 inIVal_lam) (inIVal_iconst 2)
    | exact inIVal_iconst 2 | exact inIVal_ismul 2 inIVal_lam

private def msbVecL_iv : Fin 8 → IVal :=
  ![isub lam2_iv (iconst 1), lam_iv, lam_iv, iconst 1, isub lam2_iv lam_iv,
    isub lam2_iv lam_iv, iconst 1, ismul 2 (isub lam_iv (iconst 1))]

private theorem inIVal_msbVecL (i : Fin 8) :
    inIVal (msbVecL_iv i) (msbLeftPerronVec i) := by
  rw [msbLeftPerronVec_def]
  fin_cases i <;> first
    | exact inIVal_isub inIVal_lam2 (inIVal_iconst 1) | exact inIVal_lam
    | exact inIVal_iconst 1 | exact inIVal_isub inIVal_lam2 inIVal_lam
    | exact inIVal_ismul 2 (inIVal_isub inIVal_lam (inIVal_iconst 1))

private def msbInitVec : Vec8 :=
  ⟨(msbVecR_iv 0, (0, 0)), (msbVecR_iv 1, (0, 0)), (msbVecR_iv 2, (0, 0)),
   (msbVecR_iv 3, (0, 0)), (msbVecR_iv 4, (0, 0)), (msbVecR_iv 5, (0, 0)),
   (msbVecR_iv 6, (0, 0)), (msbVecR_iv 7, (0, 0))⟩

private theorem inVec8_msbInitVec :
    inVec8 msbInitVec (fun i ↦ (msbRightPerronVec i : ℂ)) :=
  ⟨inCVal_ofReal (inIVal_msbVecR 0), inCVal_ofReal (inIVal_msbVecR 1),
   inCVal_ofReal (inIVal_msbVecR 2), inCVal_ofReal (inIVal_msbVecR 3),
   inCVal_ofReal (inIVal_msbVecR 4), inCVal_ofReal (inIVal_msbVecR 5),
   inCVal_ofReal (inIVal_msbVecR 6), inCVal_ofReal (inIVal_msbVecR 7)⟩

private def msbMid2 : Vec8 :=
  ⟨((25492786, 25493034), (-105, 105)), ((14921942, 14922071), (-241726, -241639)),
   ((14921942, 14922071), (241639, 241726)), ((22959692, 22959899), (-173672, -173502)),
   ((9417286, 9417378), (-22, 22)), ((9417286, 9417378), (-22, 22)),
   ((22959692, 22959899), (173502, 173672)), ((20426598, 20426764), (-65, 65))⟩

private def msbMid4 : Vec8 :=
  ⟨((118138346, 118139696), (-660, 660)), ((69725185, 69725907), (-4765450, -4764789)),
   ((69725185, 69725907), (4764789, 4765450)), ((106676036, 106677201), (-3398708, -3397574)),
   ((44236644, 44237108), (-187, 187)), ((44236644, 44237108), (-187, 187)),
   ((106676036, 106677201), (3397574, 3398708)), ((95213726, 95214706), (-474, 474))⟩

private def msbMid6 : Vec8 :=
  ⟨((423238840, 423247452), (-4258, 4258)), ((288927412, 288931838), (-81485237, -81480923)),
   ((288927412, 288931838), (81480923, 81485237)),
   ((400608425, 400615864), (-51381188, -51373845)),
   ((199876814, 199879400), (-1229, 1229)), ((199876814, 199879400), (-1229, 1229)),
   ((400608425, 400615864), (51373845, 51381188)), ((377978010, 377984276), (-3085, 3085))⟩

private def msbEnd : Vec8 :=
  ⟨((-540965820, -540928786), (-18613, 18613)),
   ((-36231902, -36210252), (-89062367, -89040669)),
   ((-36231902, -36210252), (89040669, 89062367)),
   ((-518333003, -518299600), (251238890, 251272357)),
   ((423236382, 423249910), (-6844, 6844)), ((423236382, 423249910), (-6844, 6844)),
   ((-518333003, -518299600), (-251272357, -251238890)),
   ((-495700186, -495670414), (-14854, 14854))⟩

private theorem msbStep2_eq : msbStep 6 (msbStep 7 msbInitVec) = msbMid2 := by decide
private theorem msbStep4_eq : msbStep 4 (msbStep 5 msbMid2) = msbMid4 := by decide
private theorem msbStep6_eq : msbStep 2 (msbStep 3 msbMid4) = msbMid6 := by decide
private theorem msbStep8_eq : msbStep 0 (msbStep 1 msbMid6) = msbEnd := by decide

private theorem margin_lt_zero {a b : IVal} {x y : ℝ}
    (ha : inIVal a x) (hb : inIVal b y) (hdec : a.2 * 10000 + 246 * b.2 < 0) :
    x * 10000 + 246 * y < 0 := by
  have hS := S_real_pos
  have hdecR : ((a.2 * 10000 + 246 * b.2 : ℤ) : ℝ) < 0 := by exact_mod_cast hdec
  push_cast at hdecR; nlinarith [ha.2, hb.2]

private theorem div_dotProduct_eq_perron_pair_complex {V : Type*} [Fintype V] [Nonempty V]
    (A : LabeledAutomaton V) (hirr : (transitionMatrixReal A).IsIrreducible)
    {r : ℝ} {u v : V → ℝ} (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    (hMv : transitionMatrixReal A *ᵥ v = r • v) (hMu : u ᵥ* transitionMatrixReal A = r • u)
    (B : Matrix V V ℂ) :
    (((fun i ↦ (u i : ℂ)) ᵥ* B) ⬝ᵥ (fun i ↦ (v i : ℂ))) / ((u ⬝ᵥ v : ℝ) : ℂ) =
      ((fun i ↦ (leftPerronVec A i : ℂ)) ᵥ* B) ⬝ᵥ (fun i ↦ (rightPerronVec A i : ℂ)) := by
  have huv_pos : 0 < u ⬝ᵥ v :=
    Finset.sum_pos (fun i _ ↦ mul_pos (hu i) (hv i)) Finset.univ_nonempty
  let u' : V → ℝ := (u ⬝ᵥ v)⁻¹ • u
  have hu'v : u' ⬝ᵥ v = 1 := by simp [u', smul_dotProduct, inv_mul_cancel₀ huv_pos.ne']
  have hMu' : u' ᵥ* transitionMatrixReal A = r • u' := by
    dsimp only [u']; rw [Matrix.smul_vecMul, hMu, smul_comm]
  have hperr := vecMul_dotProduct_complex_eq_of_perron_pair A hirr hv hMv hMu' hu'v B
  have hlhs : ((fun i ↦ (u' i : ℂ)) ᵥ* B) ⬝ᵥ (fun i ↦ (v i : ℂ)) =
      (((fun i ↦ (u i : ℂ)) ᵥ* B) ⬝ᵥ (fun i ↦ (v i : ℂ))) / ((u ⬝ᵥ v : ℝ) : ℂ) := by
    have hcast : (fun i ↦ (u' i : ℂ)) = ((u ⬝ᵥ v : ℝ) : ℂ)⁻¹ • fun i ↦ (u i : ℂ) := by
      ext i; simp [u']
    rw [hcast, Matrix.smul_vecMul, smul_dotProduct, smul_eq_mul, div_eq_inv_mul]
  rwa [hlhs] at hperr

private theorem initial_measureFourier_eq_div {V : Type*} [Fintype V] [DecidableEq V]
    (A : LabeledAutomaton V) (hprim : (transitionMatrixReal A).IsPrimitive)
    (hI : A.initial.Nonempty) {r : ℝ} {v : V → ℝ} (hv : ∀ i, 0 < v i)
    (hMv : transitionMatrixReal A *ᵥ v = r • v) :
    measureFourier (initialErdosMeasure A 2) 1 =
      (((fun i ↦ (initialVec A i : ℂ)) ᵥ* infiniteWeightedProduct A 2 1) ⬝ᵥ
          (fun i ↦ (v i : ℂ))) / ((initialVec A ⬝ᵥ v : ℝ) : ℂ) := by
  have hden : ∀ w : V → ℝ, ((initialVec A ⬝ᵥ w : ℝ) : ℂ) =
      (fun i ↦ (initialVec A i : ℂ)) ⬝ᵥ fun i ↦ (w i : ℂ) := fun w ↦ by
    simp only [dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]
  rw [measureFourier_initialErdosMeasure_eq_infiniteWeightedProduct A hprim hI (by norm_num) 1,
    ← div_eq_inv_mul, hden (rightPerronVec A), hden v]
  exact (vecMul_div_dotProduct_complex_eq_of_right_eigenvec A hprim.isIrreducible hv hMv _ _).symm

private theorem lsb_inVec5_end :
    inVec5 lsbEnd
      (unitProd lsbMinWeightAutomaton 2 1 8 *ᵥ fun j ↦ (lsbRightPerronVec j : ℂ)) := by
  rw [unitProd_eight_mulVec, ← lsbStep8_eq, ← lsbStep6_eq, ← lsbStep4_eq, ← lsbStep2_eq]
  exact inVec5_lsbStep 0 <| inVec5_lsbStep 1 <| inVec5_lsbStep 2 <| inVec5_lsbStep 3 <|
    inVec5_lsbStep 4 <| inVec5_lsbStep 5 <| inVec5_lsbStep 6 <|
      inVec5_lsbStep 7 inVec5_lsbInitVec

private theorem msb_inVec8_end :
    inVec8 msbEnd
      (unitProd msbMinWeightAutomaton 2 1 8 *ᵥ fun j ↦ (msbRightPerronVec j : ℂ)) := by
  rw [unitProd_eight_mulVec, ← msbStep8_eq, ← msbStep6_eq, ← msbStep4_eq, ← msbStep2_eq]
  exact inVec8_msbStep 0 <| inVec8_msbStep 1 <| inVec8_msbStep 2 <| inVec8_msbStep 3 <|
    inVec8_msbStep 4 <| inVec8_msbStep 5 <| inVec8_msbStep 6 <|
      inVec8_msbStep 7 inVec8_msbInitVec

private theorem signedBinary_abs_le_one {V : Type*} (A : LabeledAutomaton V)
    (hA : A.alphabet = {-1, 0, 1}) : ∀ a ∈ A.alphabet, |(a : ℝ)| ≤ 1 := fun a ha ↦ by
  rw [hA] at ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl <;> norm_num

private theorem erdosMeasure_re_lt_zero {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (A : LabeledAutomaton V) (hprim : (transitionMatrixReal A).IsPrimitive)
    (halph : ∀ a ∈ A.alphabet, |(a : ℝ)| ≤ 1) {vL vR : V → ℝ}
    (hvL_pos : ∀ i, 0 < vL i) (hvR_pos : ∀ i, 0 < vR i)
    (hMv : transitionMatrixReal A *ᵥ vR = perronEigenvalue A • vR)
    (hMu : vL ᵥ* transitionMatrixReal A = perronEigenvalue A • vL)
    (hneg : (vL ⬝ᵥ fun i ↦ ((unitProd A 2 1 8 *ᵥ fun j ↦ (vR j : ℂ)) i).re) * 10000 +
        246 * (perronEigenvalue A ^ 8 * (vL ⬝ᵥ vR)) < 0) :
    (measureFourier (erdosMeasure A 2) 1).re < 0 := by
  rw [measureFourier_erdosMeasure_eq_infiniteWeightedProduct A hprim (by norm_num) 1,
    ← div_dotProduct_eq_perron_pair_complex A hprim.isIrreducible hvL_pos hvR_pos hMv hMu]
  refine re_div_dotProduct_infiniteWeightedProduct_lt_zero A hprim halph hvR_pos hMv
    (fun i ↦ (hvL_pos i).le)
    (Finset.sum_pos (fun i _ ↦ mul_pos (hvL_pos i) (hvR_pos i)) Finset.univ_nonempty) ?_
  rwa [← Matrix.dotProduct_mulVec, re_ofReal_dotProduct]

private theorem initialErdosMeasure_re_lt_zero {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (A : LabeledAutomaton V) (hprim : (transitionMatrixReal A).IsPrimitive)
    (halph : ∀ a ∈ A.alphabet, |(a : ℝ)| ≤ 1) {vR : V → ℝ} (hvR_pos : ∀ i, 0 < vR i)
    (hMv : transitionMatrixReal A *ᵥ vR = perronEigenvalue A • vR) (i₀ : V) (hi₀ : i₀ ∈ A.initial)
    (hneg : (initialVec A ⬝ᵥ fun i ↦ ((unitProd A 2 1 8 *ᵥ fun j ↦ (vR j : ℂ)) i).re) * 10000 +
        246 * (perronEigenvalue A ^ 8 * (initialVec A ⬝ᵥ vR)) < 0) :
    (measureFourier (initialErdosMeasure A 2) 1).re < 0 := by
  rw [initial_measureFourier_eq_div A hprim ⟨i₀, hi₀⟩ hvR_pos hMv]
  refine re_div_dotProduct_infiniteWeightedProduct_lt_zero A hprim halph hvR_pos hMv
    (initialVec_nonneg A)
    (Finset.sum_pos' (fun i _ ↦ mul_nonneg (initialVec_nonneg A i) (hvR_pos i).le)
      ⟨i₀, Finset.mem_univ i₀, mul_pos (by simp [initialVec_apply, hi₀]) (hvR_pos i₀)⟩) ?_
  rwa [← Matrix.dotProduct_mulVec, re_ofReal_dotProduct]

/-- Strict negativity `Re(measureFourier (erdosMeasure lsbMinWeightAutomaton 2) 1) < 0`. -/
theorem re_measureFourier_erdosMeasure_lsb_one_lt_zero :
    (measureFourier (erdosMeasure lsbMinWeightAutomaton 2) 1).re < 0 :=
  erdosMeasure_re_lt_zero lsbMinWeightAutomaton isPrimitive_lsbMinWeightAutomaton
    (signedBinary_abs_le_one _ lsbMinWeightAutomaton_alphabet)
    lsbLeftPerronVec_pos lsbRightPerronVec_pos
    transitionMatrixReal_lsb_mulVec_lsbRightPerronVec
    lsbLeftPerronVec_vecMul_transitionMatrixReal_lsb
    (margin_lt_zero (inIVal_idot inIVal_lsbVecL (inIVal_vec5Re lsb_inVec5_end))
      (inIVal_imul inIVal_lam8 (inIVal_idot inIVal_lsbVecL inIVal_lsbVecR)) (by decide))

/-- Strict negativity `Re(measureFourier (initialErdosMeasure lsbMinWeightAutomaton 2) 1) < 0`. -/
theorem re_measureFourier_initialErdosMeasure_lsb_one_lt_zero :
    (measureFourier (initialErdosMeasure lsbMinWeightAutomaton 2) 1).re < 0 :=
  initialErdosMeasure_re_lt_zero lsbMinWeightAutomaton isPrimitive_lsbMinWeightAutomaton
    (signedBinary_abs_le_one _ lsbMinWeightAutomaton_alphabet) lsbRightPerronVec_pos
    transitionMatrixReal_lsb_mulVec_lsbRightPerronVec 0 (by simp)
    (margin_lt_zero
      (inIVal_idot (inIVal_initU lsbMinWeightAutomaton lsbMinWeightAutomaton_initial)
        (inIVal_vec5Re lsb_inVec5_end))
      (inIVal_imul inIVal_lam8
        (inIVal_idot (inIVal_initU lsbMinWeightAutomaton lsbMinWeightAutomaton_initial)
          inIVal_lsbVecR)) (by decide))

/-- Strict negativity `Re(measureFourier (erdosMeasure msbMinWeightAutomaton 2) 1) < 0`. -/
theorem re_measureFourier_erdosMeasure_msb_one_lt_zero :
    (measureFourier (erdosMeasure msbMinWeightAutomaton 2) 1).re < 0 := by
  have hlam := perronEigenvalue_msbMinWeightAutomaton_eq
  refine erdosMeasure_re_lt_zero msbMinWeightAutomaton isPrimitive_msbMinWeightAutomaton
    (signedBinary_abs_le_one _ msbMinWeightAutomaton_alphabet)
    msbLeftPerronVec_pos msbRightPerronVec_pos
    (hlam.symm ▸ transitionMatrixReal_msb_mulVec_msbRightPerronVec)
    (hlam.symm ▸ msbLeftPerronVec_vecMul_transitionMatrixReal_msb) ?_
  rw [hlam]
  exact margin_lt_zero (inIVal_idot inIVal_msbVecL (inIVal_vec8Re msb_inVec8_end))
    (inIVal_imul inIVal_lam8 (inIVal_idot inIVal_msbVecL inIVal_msbVecR)) (by decide)

/-- Strict negativity `Re(measureFourier (initialErdosMeasure msbMinWeightAutomaton 2) 1) < 0`. -/
theorem re_measureFourier_initialErdosMeasure_msb_one_lt_zero :
    (measureFourier (initialErdosMeasure msbMinWeightAutomaton 2) 1).re < 0 := by
  have hlam := perronEigenvalue_msbMinWeightAutomaton_eq
  refine initialErdosMeasure_re_lt_zero msbMinWeightAutomaton isPrimitive_msbMinWeightAutomaton
    (signedBinary_abs_le_one _ msbMinWeightAutomaton_alphabet) msbRightPerronVec_pos
    (hlam.symm ▸ transitionMatrixReal_msb_mulVec_msbRightPerronVec) 0 (by simp) ?_
  rw [hlam]
  exact margin_lt_zero
    (inIVal_idot (inIVal_initU msbMinWeightAutomaton msbMinWeightAutomaton_initial)
      (inIVal_vec8Re msb_inVec8_end))
    (inIVal_imul inIVal_lam8
      (inIVal_idot (inIVal_initU msbMinWeightAutomaton msbMinWeightAutomaton_initial)
        inIVal_msbVecR)) (by decide)

end IntervalVerification

/-! ### 5. Non-decay of dyadic Fourier transforms and pure singular continuity -/

section MainResults

/-- Non-vanishing of `measureFourier (erdosMeasure lsbMinWeightAutomaton 2)` along `2 ^ k`. -/
theorem measureFourier_erdosMeasure_lsb_two_pow_ne_zero (k : ℕ) :
    measureFourier (erdosMeasure lsbMinWeightAutomaton 2) ((2 : ℝ) ^ k) ≠ 0 := by
  rw [measureFourier_erdosMeasure_lsb_two_pow]
  exact fun h ↦ ne_of_lt re_measureFourier_erdosMeasure_lsb_one_lt_zero (by simp [h])

/-- Non-vanishing of `measureFourier (erdosMeasure msbMinWeightAutomaton 2)` along `2 ^ k`. -/
theorem measureFourier_erdosMeasure_msb_two_pow_ne_zero (k : ℕ) :
    measureFourier (erdosMeasure msbMinWeightAutomaton 2) ((2 : ℝ) ^ k) ≠ 0 := by
  rw [measureFourier_erdosMeasure_msb_two_pow]
  exact fun h ↦ ne_of_lt re_measureFourier_erdosMeasure_msb_one_lt_zero (by simp [h])

/-- Non-vanishing of the first Pisot torus Fourier coefficient for `lsbMinWeightAutomaton`. -/
theorem torusFourierCoeff_torusMeasure_lsb_one_ne_zero :
    torusFourierCoeff (torusMeasure lsbMinWeightAutomaton (TauCeti.isPisot_ofNat 2))
        (fun _ : Fin (pisotDegree 2) ↦ 1) ≠ 0 := by
  rw [torusFourierCoeff_torusMeasure_lsb_one]
  simpa using measureFourier_erdosMeasure_lsb_two_pow_ne_zero 0

/-- Non-vanishing of the first Pisot torus Fourier coefficient for `msbMinWeightAutomaton`. -/
theorem torusFourierCoeff_torusMeasure_msb_one_ne_zero :
    torusFourierCoeff (torusMeasure msbMinWeightAutomaton (TauCeti.isPisot_ofNat 2))
        (fun _ : Fin (pisotDegree 2) ↦ 1) ≠ 0 := by
  rw [torusFourierCoeff_torusMeasure_msb_one]
  simpa using measureFourier_erdosMeasure_msb_two_pow_ne_zero 0

private theorem isPureSingularContinuous_erdosMeasure_of_two_pow_ne_zero {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] (A : LabeledAutomaton V)
    (hprim : (transitionMatrixReal A).IsPrimitive)
    (hno : NullSingletonClass (erdosMeasure A 2))
    (hconst : ∀ k : ℕ, measureFourier (erdosMeasure A 2) ((2 : ℝ) ^ k) =
      measureFourier (erdosMeasure A 2) 1)
    (hne : measureFourier (erdosMeasure A 2) 1 ≠ 0) :
    IsPureSingularContinuous (erdosMeasure A 2) := by
  have _ : IsProbabilityMeasure (erdosMeasure A 2) :=
    isProbabilityMeasure_erdosMeasure A hprim.isIrreducible (by norm_num)
  refine (isPureRealMeasure_erdosMeasure A hprim (by norm_num))
    |>.isPureSingularContinuous_of_noAtoms_of_not_absolutelyContinuous fun hac ↦ ?_
  have hlim := (absolutelyContinuous_erdosMeasure_iff_forall_tendsto_measureFourier_zero A
    hprim.isIrreducible (TauCeti.isPisot_ofNat 2)).mp hac 1 (Subalgebra.one_mem _) one_ne_zero
  simp_rw [one_mul, hconst] at hlim
  exact hne (tendsto_nhds_unique tendsto_const_nhds hlim)

private theorem isPureSingularContinuous_initialErdosMeasure_of_erdosMeasure {V : Type*}
    [Fintype V] [DecidableEq V] (A : LabeledAutomaton V)
    (hprim : (transitionMatrixReal A).IsPrimitive) (hI : A.initial.Nonempty)
    (hsc : IsPureSingularContinuous (erdosMeasure A 2))
    (hno : NullSingletonClass (initialErdosMeasure A 2)) :
    IsPureSingularContinuous (initialErdosMeasure A 2) := by
  have hac := absolutelyContinuous_initialErdosMeasure_erdosMeasure A hprim.isIrreducible hI
    (by norm_num : (1 : ℝ) < 2)
  rw [isPureSingularContinuous_iff]
  exact ⟨(isPureSingularContinuous_iff.mp hsc).1.mono_ac hac .rfl, hno⟩

/-- **Pure singular continuity of the Parry–Erdős measure for `LSB_5`** (`Sofic.tex`, Section 7,
Example 5, lines 967–969): `erdosMeasure lsbMinWeightAutomaton 2` is purely singular continuous. -/
theorem isPureSingularContinuous_erdosMeasure_lsbMinWeightAutomaton :
    IsPureSingularContinuous (erdosMeasure lsbMinWeightAutomaton 2) :=
  isPureSingularContinuous_erdosMeasure_of_two_pow_ne_zero lsbMinWeightAutomaton
    isPrimitive_lsbMinWeightAutomaton nullSingletonClass_erdosMeasure_lsbMinWeightAutomaton
    measureFourier_erdosMeasure_lsb_two_pow
    (by simpa using measureFourier_erdosMeasure_lsb_two_pow_ne_zero 0)

/-- **Pure singular continuity of the initial-shift measure for `LSB_5`** (`Sofic.tex`, lines
967–969): `initialErdosMeasure lsbMinWeightAutomaton 2` is purely singular continuous. -/
theorem isPureSingularContinuous_initialErdosMeasure_lsbMinWeightAutomaton :
    IsPureSingularContinuous (initialErdosMeasure lsbMinWeightAutomaton 2) :=
  isPureSingularContinuous_initialErdosMeasure_of_erdosMeasure lsbMinWeightAutomaton
    isPrimitive_lsbMinWeightAutomaton ⟨0, by simp⟩
    isPureSingularContinuous_erdosMeasure_lsbMinWeightAutomaton
    nullSingletonClass_initialErdosMeasure_lsbMinWeightAutomaton

/-- **Pure singular continuity of the Parry–Erdős measure for `MSB_8`** (`Sofic.tex`, Section 7,
Example 5, lines 967–969): `erdosMeasure msbMinWeightAutomaton 2` is purely singular continuous. -/
theorem isPureSingularContinuous_erdosMeasure_msbMinWeightAutomaton :
    IsPureSingularContinuous (erdosMeasure msbMinWeightAutomaton 2) :=
  isPureSingularContinuous_erdosMeasure_of_two_pow_ne_zero msbMinWeightAutomaton
    isPrimitive_msbMinWeightAutomaton nullSingletonClass_erdosMeasure_msbMinWeightAutomaton
    measureFourier_erdosMeasure_msb_two_pow
    (by simpa using measureFourier_erdosMeasure_msb_two_pow_ne_zero 0)

/-- **Pure singular continuity of the initial-shift measure for `MSB_8`** (`Sofic.tex`, lines
967–969): `initialErdosMeasure msbMinWeightAutomaton 2` is purely singular continuous. -/
theorem isPureSingularContinuous_initialErdosMeasure_msbMinWeightAutomaton :
    IsPureSingularContinuous (initialErdosMeasure msbMinWeightAutomaton 2) :=
  isPureSingularContinuous_initialErdosMeasure_of_erdosMeasure msbMinWeightAutomaton
    isPrimitive_msbMinWeightAutomaton ⟨0, by simp⟩
    isPureSingularContinuous_erdosMeasure_msbMinWeightAutomaton
    nullSingletonClass_initialErdosMeasure_msbMinWeightAutomaton

end MainResults

end Papers.arxiv_1908_09023

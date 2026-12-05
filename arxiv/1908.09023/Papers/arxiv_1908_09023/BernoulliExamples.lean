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

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.NumberTheory.Real.GoldenRatio
import TauCeti.NumberTheory.Pisot.Basic

/-!
# Bernoulli Convolutions, Golden Mean Shift, and Four-Digit Base-2 Example

This module formalizes full-shift automata, Erdős's theorem on irrational Pisot Bernoulli
convolutions, and concrete shift-measure examples from Peter J. Grabner, *Purity results for some
arithmetically defined measures*, `arXiv:1908.09023v3`, under standard Lean axioms.

## Main declarations

* `fullShiftAutomaton`, `perronEigenvalue_fullShiftAutomaton`,
  `initialErdosMeasure_eq_erdosMeasure_fullShiftAutomaton`, `digitCharSum`,
  `tendsto_prod_digitCharSum_measureFourier_erdosMeasure`,
  `measureFourier_erdosMeasure_fullShiftAutomaton_mul`: full-shift automaton, measure equality,
  infinite Fourier product, and Fourier self-similarity.
* `bernoulliAutomaton`, `digitCharSum_bernoulli`,
  `isPureSingularContinuous_erdosMeasure_bernoulliAutomaton_of_isPisot_of_irrational`,
  `isPureSingularContinuous_initialErdosMeasure_bernoulliAutomaton_of_isPisot_of_irrational`,
  `isPureSingularContinuous_erdosMeasure_bernoulliAutomaton_goldenRatio`: Erdős's theorem on pure
  singular continuity of irrational Pisot Bernoulli convolutions (including `Real.goldenRatio`).
* `goldenMeanAutomaton`, `initialErdosMeasure_goldenMeanAutomaton_eq_volume_restrict`,
  `erdosMeasure_goldenMeanAutomaton_eq_withDensity`,
  `erdosMeasure_goldenMeanAutomaton_ne_volume_restrict`,
  `torusMeasure_goldenMeanAutomaton_eq_volume`: golden-mean shift initial uniform measure,
  piecewise-constant stationary density, and Haar equidistribution on the Pisot torus.
* `fourDigitAutomaton`, `fourDigitDensity`, `erdosMeasure_fourDigitAutomaton_eq_withDensity`,
  `initialErdosMeasure_fourDigitAutomaton_eq_erdosMeasure`,
  `torusMeasure_fourDigitAutomaton_eq_volume`: four-digit base-`2` tent density and torus Haar
  equidistribution.

## Source correspondence

* Peter J. Grabner, *Purity results for some arithmetically defined measures*, `arXiv:1908.09023v3`:
  Section 4 (`Sofic.tex`, lines 378–421), Section 6 Remark 2 (lines 750–762), Example 2 and
  Figure 2 (lines 901–916), and Example 3 (lines 917–933).

## Formalization Notes

* In `Sofic.tex` Example 2 (lines 907–908), for `goldenMeanAutomaton` with initial state `{0}` and
  base `φ = Real.goldenRatio`, `initialErdosMeasure` equals Lebesgue measure restricted to `[0, 1]`,
  whereas the stationary `erdosMeasure` has density `φ^3 / (φ^2 + 1)` on `[0, φ⁻¹]` and
  `φ^2 / (φ^2 + 1)` on `(φ⁻¹, 1]` and differs from `volume.restrict (Set.Icc 0 1)`
  (`erdosMeasure_goldenMeanAutomaton_ne_volume_restrict`).
-/

public section

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal Matrix Topology

namespace Papers.arxiv_1908_09023

/-! ### 1. Full-shift automata, product measures, and Fourier self-similarity -/

section FullShift

/-- Canonical finite automaton whose recognized one-sided shift is `digits^ℕ`. -/
def fullShiftAutomaton (digits : Finset ℤ) : LabeledAutomaton digits where
  alphabet := digits
  edges := Finset.univ
  label e := e.1.2
  initial := Finset.univ
  terminal := Finset.univ

/-- The alphabet of `fullShiftAutomaton digits` is `digits`. -/
@[simp] theorem fullShiftAutomaton_alphabet (digits : Finset ℤ) :
    (fullShiftAutomaton digits).alphabet = digits := by rfl

/-- The edge set of `fullShiftAutomaton digits` is `Finset.univ`. -/
@[simp] theorem fullShiftAutomaton_edges (digits : Finset ℤ) :
    (fullShiftAutomaton digits).edges = Finset.univ := by rfl

/-- The edge label on `fullShiftAutomaton digits` reads the target digit. -/
@[simp] theorem fullShiftAutomaton_label (digits : Finset ℤ)
    (e : (fullShiftAutomaton digits).edges) :
    ((fullShiftAutomaton digits).label e : ℤ) = (e.1.2 : ℤ) := by rfl

/-- All states of `fullShiftAutomaton digits` are initial. -/
@[simp] theorem fullShiftAutomaton_initial (digits : Finset ℤ) :
    (fullShiftAutomaton digits).initial = Finset.univ := by rfl

/-- All states of `fullShiftAutomaton digits` are terminal. -/
@[simp] theorem fullShiftAutomaton_terminal (digits : Finset ℤ) :
    (fullShiftAutomaton digits).terminal = Finset.univ := by rfl

/-- `fullShiftAutomaton digits` is right-resolving. -/
theorem isRightResolving_fullShiftAutomaton (digits : Finset ℤ) :
    IsRightResolving (fullShiftAutomaton digits) := by
  rw [isRightResolving_iff]; intro v a e₁ e₂ hv₁ hv₂ ha₁ ha₂
  exact Subtype.ext (Prod.ext (hv₁.trans hv₂.symm)
    (Subtype.ext (by simpa [fullShiftAutomaton_label] using ha₁.trans ha₂.symm)))

/-- `transitionMatrixReal (fullShiftAutomaton digits)` is primitive with exponent `1`. -/
theorem isPrimitive_fullShiftAutomaton (digits : Finset ℤ) :
    (transitionMatrixReal (fullShiftAutomaton digits)).IsPrimitive :=
  ⟨transitionMatrixReal_nonneg _, 1, Nat.zero_lt_one,
    fun i j ↦ by simp [transitionMatrix_apply, fullShiftAutomaton_edges]⟩

private theorem fullShift_mulVec_ones (digits : Finset ℤ) :
    transitionMatrixReal (fullShiftAutomaton digits) *ᵥ (fun _ ↦ (1 : ℝ)) =
      (digits.card : ℝ) • (fun _ ↦ 1) := by
  ext i; simp [Matrix.mulVec, dotProduct, transitionMatrix_apply, fullShiftAutomaton_edges]
private theorem fullShift_vecMul_inv (digits : Finset ℤ) :
    (fun _ : digits ↦ (digits.card : ℝ)⁻¹) ᵥ* transitionMatrixReal (fullShiftAutomaton digits) =
      (digits.card : ℝ) • (fun _ ↦ (digits.card : ℝ)⁻¹) := by
  ext j; simp [Matrix.vecMul, dotProduct, transitionMatrix_apply, fullShiftAutomaton_edges]
private theorem fullShift_dotProduct {digits : Finset ℤ} (hd : digits.Nonempty) :
    (fun _ : digits ↦ (digits.card : ℝ)⁻¹) ⬝ᵥ (fun _ ↦ (1 : ℝ)) = 1 := by
  simp [dotProduct, mul_inv_cancel₀ ((Nat.cast_ne_zero (R := ℝ)).mpr hd.card_pos.ne')]

/-- The Perron–Frobenius eigenvalue of `fullShiftAutomaton digits` is `digits.card`. -/
theorem perronEigenvalue_fullShiftAutomaton {digits : Finset ℤ} (hd : digits.Nonempty) :
    perronEigenvalue (fullShiftAutomaton digits) = digits.card := by
  let _ : Nonempty digits := hd.to_subtype; exact (eq_perronEigenvalue_of_mulVec_pos
    (fullShiftAutomaton digits) (isPrimitive_fullShiftAutomaton digits).isIrreducible
    (fun _ ↦ zero_lt_one) (fullShift_mulVec_ones digits)).1.symm

/-- Membership in `initialShift (fullShiftAutomaton digits)`. -/
theorem mem_initialShift_fullShiftAutomaton_iff (digits : Finset ℤ) {x : ℕ → ℤ} :
    x ∈ initialShift (fullShiftAutomaton digits) ↔ ∀ k : ℕ, x k ∈ digits := by
  rw [mem_initialShift_iff]; refine ⟨fun ⟨e, _, _, hlbl⟩ k ↦ ?_, fun hx ↦ ?_⟩
  · rw [hlbl k]; exact ((fullShiftAutomaton digits).label (e k)).2
  · exact ⟨fun k ↦ ⟨(⟨x (if k = 0 then 0 else k - 1), hx _⟩, ⟨x k, hx k⟩), by simp⟩,
      by simp, fun _ ↦ by simp, fun _ ↦ by simp⟩

/-- `initialShift (fullShiftAutomaton digits)` equals `{x : ℕ → ℤ | ∀ k, x k ∈ digits}`. -/
theorem initialShift_fullShiftAutomaton (digits : Finset ℤ) :
    initialShift (fullShiftAutomaton digits) = {x : ℕ → ℤ | ∀ k : ℕ, x k ∈ digits} :=
  Set.ext fun _ ↦ mem_initialShift_fullShiftAutomaton_iff digits

/-- Membership in `oneSidedShift (fullShiftAutomaton digits)`. -/
theorem mem_oneSidedShift_fullShiftAutomaton_iff (digits : Finset ℤ) {x : ℕ → ℤ} :
    x ∈ oneSidedShift (fullShiftAutomaton digits) ↔ ∀ k : ℕ, x k ∈ digits :=
  ⟨fun hx k ↦ mem_alphabet_of_mem_oneSidedShift _ hx k, fun hx ↦
    initialShift_subset_oneSidedShift _ ((mem_initialShift_fullShiftAutomaton_iff digits).mpr hx)⟩

/-- `oneSidedShift (fullShiftAutomaton digits)` equals `{x : ℕ → ℤ | ∀ k, x k ∈ digits}`. -/
theorem oneSidedShift_fullShiftAutomaton (digits : Finset ℤ) :
    oneSidedShift (fullShiftAutomaton digits) = {x : ℕ → ℤ | ∀ k : ℕ, x k ∈ digits} :=
  Set.ext fun _ ↦ mem_oneSidedShift_fullShiftAutomaton_iff digits

private theorem letterMatrixReal_fullShiftAutomaton_mulVec_ones {digits : Finset ℤ} {a : ℤ}
    (ha : a ∈ digits) :
    letterMatrixReal (fullShiftAutomaton digits) a *ᵥ (fun _ : digits ↦ (1 : ℝ)) =
      fun _ ↦ 1 := by
  ext i; simp only [Matrix.mulVec, dotProduct, letterMatrixReal_apply, letterMatrix_apply,
    fullShiftAutomaton_edges, Finset.mem_univ, fullShiftAutomaton_label, ↓reduceDIte, mul_one,
    Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [Finset.sum_eq_single (⟨a, ha⟩ : digits) (fun x _ hx ↦ ite_eq_right_iff.mpr fun h ↦
    absurd (Subtype.ext h) hx) (by simp), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
private theorem wordMatrixReal_fullShiftAutomaton_mulVec_ones {digits : Finset ℤ} {w : List ℤ}
    (hw : ∀ a ∈ w, a ∈ digits) :
    wordMatrixReal (fullShiftAutomaton digits) w *ᵥ (fun _ : digits ↦ (1 : ℝ)) =
      fun _ ↦ 1 := by
  induction w with | nil => simp | cons a ws ih =>
    rw [wordMatrixReal_cons, ← Matrix.mulVec_mulVec,
      ih fun b hb ↦ hw b (List.mem_cons_of_mem a hb)]
    exact letterMatrixReal_fullShiftAutomaton_mulVec_ones (hw a List.mem_cons_self)

/-- Exact cylinder measure for `parryMeasure (fullShiftAutomaton digits)`. -/
theorem parryMeasure_real_oneSidedCylinder_fullShiftAutomaton {digits : Finset ℤ}
    (hd : digits.Nonempty) (w : List ℤ) :
    (parryMeasure (fullShiftAutomaton digits)).real
        (oneSidedCylinder (fullShiftAutomaton digits) w) =
      if ∀ a ∈ w, a ∈ digits then (digits.card : ℝ)⁻¹ ^ w.length else 0 := by
  let A := fullShiftAutomaton digits; let _ : Nonempty digits := hd.to_subtype
  have hirr := (isPrimitive_fullShiftAutomaton digits).isIrreducible
  rw [parryMeasure_real_oneSidedCylinder A hirr w, perronEigenvalue_fullShiftAutomaton hd]
  split_ifs with hw
  · rw [← vecMul_dotProduct_eq_of_perron_pair A hirr (fun _ ↦ zero_lt_one)
      (fullShift_mulVec_ones digits) (fullShift_vecMul_inv digits) (fullShift_dotProduct hd),
      ← Matrix.dotProduct_mulVec, wordMatrixReal_fullShiftAutomaton_mulVec_ones hw,
      fullShift_dotProduct hd, mul_one]
  · push Not at hw; rw [wordMatrixReal_eq_zero_of_exists_not_mem_alphabet A
      (by simpa [A] using hw), Matrix.vecMul_zero, zero_dotProduct, mul_zero]

/-- Exact cylinder measure for `initialMeasure (fullShiftAutomaton digits)`. -/
theorem initialMeasure_real_initialCylinder_fullShiftAutomaton {digits : Finset ℤ}
    (hd : digits.Nonempty) (w : List ℤ) :
    (initialMeasure (fullShiftAutomaton digits)).real
        (initialCylinder (fullShiftAutomaton digits) w) =
      if ∀ a ∈ w, a ∈ digits then (digits.card : ℝ)⁻¹ ^ w.length else 0 := by
  let A := fullShiftAutomaton digits; let _ : Nonempty digits := hd.to_subtype
  have hirr := (isPrimitive_fullShiftAutomaton digits).isIrreducible
  rw [initialMeasure_real_initialCylinder A hirr ⟨⟨hd.choose, hd.choose_spec⟩, by simp [A]⟩ w,
    perronEigenvalue_fullShiftAutomaton hd]; split_ifs with hw
  · rw [← vecMul_div_dotProduct_eq_of_right_eigenvec A hirr (fun _ ↦ zero_lt_one)
      (fullShift_mulVec_ones digits), ← Matrix.dotProduct_mulVec,
      wordMatrixReal_fullShiftAutomaton_mulVec_ones hw,
      div_self (by simpa [A, dotProduct] using hd.ne_empty), mul_one]
  · push Not at hw; rw [wordMatrixReal_eq_zero_of_exists_not_mem_alphabet A
      (by simpa [A] using hw), Matrix.vecMul_zero, zero_dotProduct, zero_div, mul_zero]

/-- Pushing `initialMeasure (fullShiftAutomaton digits)` along `inclInitial` equals
`parryMeasure (fullShiftAutomaton digits)`. -/
theorem map_inclInitial_initialMeasure_fullShiftAutomaton {digits : Finset ℤ}
    (hd : digits.Nonempty) :
    (initialMeasure (fullShiftAutomaton digits)).map (inclInitial (fullShiftAutomaton digits)) =
      parryMeasure (fullShiftAutomaton digits) := by
  let A := fullShiftAutomaton digits; let _ : Nonempty digits := hd.to_subtype
  have hirr := (isPrimitive_fullShiftAutomaton digits).isIrreducible
  have _ := isProbabilityMeasure_initialMeasure A hirr ⟨⟨hd.choose, hd.choose_spec⟩, by simp [A]⟩
  have _ := isProbabilityMeasure_parryMeasure A hirr
  refine ext_of_generate_finite (Set.range (oneSidedCylinder A))
    (borel_eq_generateFrom_range_oneSidedCylinder A) (isPiSystem_range_oneSidedCylinder A)
    (fun s ⟨w, hw⟩ ↦ ?_) (by simp)
  rw [← hw, Measure.map_apply (measurable_inclInitial A) (measurableSet_oneSidedCylinder A w),
    preimage_inclInitial_oneSidedCylinder A w,
    ← ENNReal.ofReal_toReal (measure_ne_top (initialMeasure A) _),
    ← ENNReal.ofReal_toReal (measure_ne_top (parryMeasure A) _)]
  exact congrArg ENNReal.ofReal ((initialMeasure_real_initialCylinder_fullShiftAutomaton hd
    w).trans (parryMeasure_real_oneSidedCylinder_fullShiftAutomaton hd w).symm)

/-- For a full shift over a nonempty finite digit set, `initialErdosMeasure = erdosMeasure`. -/
theorem initialErdosMeasure_eq_erdosMeasure_fullShiftAutomaton {digits : Finset ℤ}
    (hd : digits.Nonempty) {β : ℝ} (hβ : 1 < β) :
    initialErdosMeasure (fullShiftAutomaton digits) β =
      erdosMeasure (fullShiftAutomaton digits) β := by
  rw [initialErdosMeasure_def, phiInitial_eq_phiPlus_comp_inclInitial,
    ← Measure.map_map (measurable_phiPlus _ hβ) (measurable_inclInitial _),
    map_inclInitial_initialMeasure_fullShiftAutomaton hd, erdosMeasure_def]

/-- Normalized exponential character sum `(1 / |digits|) ∑_{a ∈ digits} exp (-2π i a t)`. -/
noncomputable def digitCharSum (digits : Finset ℤ) (t : ℝ) : ℂ :=
  (digits.card : ℂ)⁻¹ * ∑ a ∈ digits, Complex.exp (-2 * ↑Real.pi * Complex.I * ↑a * ↑t)

/-- Definitional unfolding of `digitCharSum`. -/
theorem digitCharSum_def (digits : Finset ℤ) (t : ℝ) :
    digitCharSum digits t = (digits.card : ℂ)⁻¹ *
      ∑ a ∈ digits, Complex.exp (-2 * ↑Real.pi * Complex.I * ↑a * ↑t) := by rfl

private theorem weightedMatrix_fullShiftAutomaton_mulVec_ones {digits : Finset ℤ}
    (hd : digits.Nonempty) (t : ℝ) :
    weightedMatrix (fullShiftAutomaton digits) t *ᵥ (fun _ : digits ↦ (1 : ℂ)) =
      digitCharSum digits t • (fun _ ↦ 1) := by
  ext i; simp only [Pi.smul_apply, smul_eq_mul, mul_one, digitCharSum_def, weightedMatrix_def,
    perronEigenvalue_fullShiftAutomaton hd, fullShiftAutomaton_alphabet, Matrix.mulVec,
    dotProduct, Matrix.smul_apply, Matrix.sum_apply, Matrix.map_apply, ← Finset.mul_sum]
  congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hR := congrFun (letterMatrixReal_fullShiftAutomaton_mulVec_ones ha) i
  simp only [Matrix.mulVec, dotProduct, letterMatrixReal_apply, mul_one] at hR
  rw [← Finset.mul_sum, show (∑ x : digits, (letterMatrix (fullShiftAutomaton digits) a i x : ℂ))
    = 1 from by simpa using congrArg (Complex.ofRealHom : ℝ → ℂ) hR, mul_one]
private theorem partialWeightedProduct_fullShiftAutomaton_mulVec_ones {digits : Finset ℤ}
    (hd : digits.Nonempty) (β t : ℝ) (N : ℕ) :
    partialWeightedProduct (fullShiftAutomaton digits) β t N *ᵥ (fun _ : digits ↦ (1 : ℂ)) =
      (∏ k ∈ Finset.range N, digitCharSum digits (β ^ (-((k : ℕ) + 1 : ℤ)) * t)) •
        (fun _ ↦ 1) := by
  induction N with | zero => simp | succ N ih =>
    rw [partialWeightedProduct_succ, ← Matrix.mulVec_mulVec,
      weightedMatrix_fullShiftAutomaton_mulVec_ones hd, Matrix.mulVec_smul, ih, smul_smul,
      Finset.prod_range_succ, mul_comm]

/-- Infinite-product formula for the Fourier transform of `erdosMeasure` on a full shift. -/
theorem tendsto_prod_digitCharSum_measureFourier_erdosMeasure {digits : Finset ℤ}
    (hd : digits.Nonempty) {β : ℝ} (hβ : 1 < β) (t : ℝ) :
    Tendsto
      (fun N : ℕ ↦ ∏ k ∈ Finset.range N, digitCharSum digits (β ^ (-((k : ℕ) + 1 : ℤ)) * t))
      atTop (nhds (measureFourier (erdosMeasure (fullShiftAutomaton digits) β) t)) := by
  let A := fullShiftAutomaton digits; let _ : Nonempty digits := hd.to_subtype
  have hprim := isPrimitive_fullShiftAutomaton digits
  have huvC : (fun _ : digits ↦ (digits.card : ℂ)⁻¹) ⬝ᵥ (fun _ ↦ (1 : ℂ)) = 1 := by
    simpa [dotProduct] using congrArg (Complex.ofRealHom : ℝ → ℂ) (fullShift_dotProduct hd)
  simp_rw [show ∀ N, (∏ k ∈ Finset.range N, digitCharSum digits (β ^ (-((k : ℕ) + 1 : ℤ)) * t))
      = ((fun i ↦ (leftPerronVec A i : ℂ)) ᵥ* partialWeightedProduct A β t N) ⬝ᵥ
          (fun i ↦ (rightPerronVec A i : ℂ)) from fun N ↦ by
    rw [← vecMul_dotProduct_complex_eq_of_perron_pair A hprim.isIrreducible (fun _ ↦ zero_lt_one)
        (fullShift_mulVec_ones digits) (fullShift_vecMul_inv digits) (fullShift_dotProduct hd),
      ← Matrix.dotProduct_mulVec]
    simp only [Complex.ofReal_one, Complex.ofReal_inv, Complex.ofReal_natCast]
    rw [partialWeightedProduct_fullShiftAutomaton_mulVec_ones hd β t N, dotProduct_smul, huvC,
      smul_eq_mul, mul_one]]
  rw [measureFourier_erdosMeasure_eq_infiniteWeightedProduct A hprim hβ t]
  exact ((continuous_const.matrix_vecMul continuous_id).dotProduct
    continuous_const).continuousAt.tendsto.comp (tendsto_partialWeightedProduct A hprim hβ t)

/-- Self-similarity of the Fourier–Stieltjes transform of `erdosMeasure` on a full shift:
`measureFourier ν (β * t) = digitCharSum digits t * measureFourier ν t`. -/
theorem measureFourier_erdosMeasure_fullShiftAutomaton_mul {digits : Finset ℤ}
    (hd : digits.Nonempty) {β : ℝ} (hβ : 1 < β) (t : ℝ) :
    measureFourier (erdosMeasure (fullShiftAutomaton digits) β) (β * t) =
      digitCharSum digits t * measureFourier (erdosMeasure (fullShiftAutomaton digits) β) t := by
  have hβ0 : β ≠ 0 := (zero_lt_one.trans hβ).ne'
  have hlhs := (tendsto_prod_digitCharSum_measureFourier_erdosMeasure hd hβ (β * t)).comp
    (tendsto_add_atTop_nat 1)
  have hprod (N : ℕ) : (∏ k ∈ Finset.range (N + 1), digitCharSum digits
      (β ^ (-((k : ℕ) + 1 : ℤ)) * (β * t))) = digitCharSum digits t * ∏ k ∈ Finset.range N,
        digitCharSum digits (β ^ (-((k : ℕ) + 1 : ℤ)) * t) := by
    rw [Finset.prod_range_succ', mul_comm]
    simp only [CharP.cast_eq_zero, zero_add, zpow_neg_one, inv_mul_cancel_left₀ hβ0]
    refine congrArg _ (Finset.prod_congr rfl fun k _ ↦ congrArg (digitCharSum digits) (by
      rw [← mul_assoc, ← zpow_add_one₀ hβ0]; congr 2))
  exact tendsto_nhds_unique (by simpa only [Function.comp_def, hprod] using hlhs)
    ((tendsto_prod_digitCharSum_measureFourier_erdosMeasure hd hβ t).const_mul _)

end FullShift

/-! ### 2. Erdős's theorem for irrational Pisot Bernoulli convolutions -/

section BernoulliConvolutions

/-- The symmetric two-digit Bernoulli automaton on alphabet `{-1, 1}`. -/
def bernoulliAutomaton : LabeledAutomaton ({-1, 1} : Finset ℤ) := fullShiftAutomaton {-1, 1}

/-- Definitional unfolding of `bernoulliAutomaton`. -/
theorem bernoulliAutomaton_def : bernoulliAutomaton = fullShiftAutomaton {-1, 1} := by rfl

/-- On `{-1, 1}`, the digit character sum simplifies to `cos (2π t)`. -/
theorem digitCharSum_bernoulli (t : ℝ) :
    digitCharSum {-1, 1} t = (Real.cos (2 * Real.pi * t) : ℂ) := by
  have hne : (-1 : ℤ) ∉ ({1} : Finset ℤ) := by decide
  have hsum : (∑ a ∈ ({-1, 1} : Finset ℤ), Complex.exp (-2 * ↑Real.pi * Complex.I * ↑a * ↑t)) =
      Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) +
        Complex.exp (((-(2 * Real.pi * t) : ℝ) : ℂ) * Complex.I) := by
    rw [Finset.sum_insert hne, Finset.sum_singleton]; congr 1 <;> congr 1 <;> push_cast <;> ring
  rw [digitCharSum_def, Finset.card_insert_of_notMem hne, Finset.card_singleton, Nat.cast_two,
    hsum, Complex.exp_mul_I, Complex.exp_mul_I]; push_cast
  rw [Complex.cos_neg, Complex.sin_neg]; ring

/-- For any Pisot number `β`, the valuation range of `bernoulliAutomaton` is perfect and
uncountable, and `erdosMeasure bernoulliAutomaton β` assigns measure `0` to every singleton. -/
theorem perfect_and_nullSingletonClass_erdosMeasure_bernoulliAutomaton_of_isPisot
    {β : ℝ} (hβ : TauCeti.IsPisot β) :
    Perfect (Set.range (phiPlus bernoulliAutomaton β)) ∧
      ¬ (Set.range (phiPlus bernoulliAutomaton β)).Countable ∧
      NullSingletonClass (erdosMeasure bernoulliAutomaton β) := by
  have : Nonempty ({-1, 1} : Finset ℤ) := ⟨⟨1, by simp⟩⟩
  have hβ1 := hβ.one_lt; have hβ0 : 0 < β := zero_lt_one.trans hβ1
  have hprim : (transitionMatrixReal bernoulliAutomaton).IsPrimitive :=
    bernoulliAutomaton_def ▸ isPrimitive_fullShiftAutomaton {-1, 1}
  let v₁ : ({-1, 1} : Finset ℤ) := ⟨1, by simp⟩; let v₂ : ({-1, 1} : Finset ℤ) := ⟨-1, by simp⟩
  let p₁ : List bernoulliAutomaton.edges := [⟨(v₁, v₁), Finset.mem_univ _⟩]
  let p₂ : List bernoulliAutomaton.edges :=
    [⟨(v₁, v₂), Finset.mem_univ _⟩, ⟨(v₂, v₁), Finset.mem_univ _⟩]
  have hinv_pow n (hn : 0 < n) : 0 < (1 - (β ^ n)⁻¹)⁻¹ :=
    inv_pos.mpr (sub_pos.mpr (inv_lt_one_of_one_lt₀ (one_lt_pow₀ hβ1 hn.ne')))
  have hv₁ : 0 < cycleValue bernoulliAutomaton β p₁ := by
    rw [cycleValue_def, show walkWord bernoulliAutomaton p₁ = [1] by
      rw [walkWord_singleton]; rfl, phiLang_singleton]
    exact mul_pos (hinv_pow _ (by simp [p₁])) (by simpa using div_pos one_pos hβ0)
  have hv₂ : cycleValue bernoulliAutomaton β p₂ < 0 := by
    rw [cycleValue_def, show walkWord bernoulliAutomaton p₂ = [-1, 1] by
        rw [walkWord_cons, walkWord_singleton]; rfl, phiLang_cons hβ0.ne', phiLang_singleton,
      show ((-1 : ℤ) : ℝ) / β + ((1 : ℤ) : ℝ) / β / β = (1 - β) / β ^ 2 by
        push_cast; rw [pow_two]; field_simp; ring]
    exact mul_neg_of_pos_of_neg (hinv_pow _ (by simp [p₂]))
      (div_neg_of_neg_of_pos (sub_neg.mpr hβ1) (sq_pos_of_pos hβ0))
  refine (range_phiPlus_finite_or_perfect_and_erdosMeasure bernoulliAutomaton hprim hβ).resolve_left
    fun ⟨hfin, _⟩ ↦ ?_
  obtain ⟨c, hc⟩ :=
    (range_phiPlus_finite_iff_forall_cycleValue_eq bernoulliAutomaton hprim hβ1).mp hfin v₁
  exact (hv₂.trans hv₁).ne' ((hc p₁ (isCycleAt_iff.mpr ⟨List.cons_ne_nil _ _,
    isEdgeChain_singleton _ _, rfl, rfl⟩)).trans (hc p₂ (isCycleAt_iff.mpr ⟨List.cons_ne_nil _ _,
      (isEdgeChain_cons_cons _ _ _ _).mpr ⟨rfl, isEdgeChain_singleton _ _⟩, rfl, rfl⟩)).symm)

/-- If `β` is an irrational Pisot number, then `cos (2π β^j) ≠ 0` for all `j : ℤ`. -/
theorem cos_two_pi_mul_zpow_ne_zero_of_isPisot_of_irrational {β : ℝ}
    (hβ : TauCeti.IsPisot β) (hirr : Irrational β) (j : ℤ) :
    Real.cos (2 * Real.pi * β ^ j) ≠ 0 := by
  intro hcos; obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp hcos
  have h4 : 4 * β ^ j = (2 * k + 1 : ℤ) := by
    have hm := congrArg (· * (2 / Real.pi)) hk; field_simp [Real.pi_pos.ne'] at hm ⊢
    push_cast; linarith
  rcases eq_or_ne j 0 with rfl | hj
  · norm_num at h4; exact absurd (by exact_mod_cast h4 : (4 : ℤ) = 2 * k + 1) (by omega)
  let q : ℚ := (2 * k + 1 : ℚ) / 4; let n := j.natAbs; have hn_ne := Int.natAbs_ne_zero.mpr hj
  have hqj : β ^ j = (q : ℝ) := by push_cast [q] at h4 ⊢; linarith
  let r : ℚ := if 0 ≤ j then q else q⁻¹; have hrn : β ^ n = (r : ℝ) := by
    by_cases hnn : 0 ≤ j
    · rw [← zpow_natCast, show (n : ℤ) = j by omega, hqj]; simp [r, hnn]
    · rw [← zpow_natCast, show (n : ℤ) = -j by omega, zpow_neg, hqj]; simp [r, hnn]
  have hdeg_ge : 2 ≤ pisotDegree β := by
    by_contra hlt; have hle1 : (minpoly ℚ β).natDegree ≤ 1 := by rw [pisotDegree_def] at hlt; omega
    have hpos : 0 < (minpoly ℚ β).natDegree := pisotDegree_def β ▸ pisotDegree_pos hβ
    have hc1 : (minpoly ℚ β).coeff 1 = 1 := (show (1 : ℕ) = (minpoly ℚ β).natDegree by omega) ▸
      (minpoly.monic hβ.isIntegral.tower_top).leadingCoeff; have hm := minpoly.aeval ℚ β
    rw [Polynomial.eq_X_add_C_of_natDegree_le_one hle1, hc1, Polynomial.C_1, one_mul, map_add,
      Polynomial.aeval_X, Polynomial.aeval_C, eq_ratCast] at hm
    exact hirr.ne_rat (-(minpoly ℚ β).coeff 0) (by push_cast; linarith)
  obtain ⟨γ, hγ_e⟩ := Finset.card_pos.mp (Nat.lt_of_succ_le (by
    rw [Finset.card_erase_of_mem (ofReal_mem_pisotConjugates hβ), card_pisotConjugates hβ]; omega))
  have hγ_rt : Polynomial.aeval γ (minpoly ℚ β) = 0 := (Polynomial.mem_rootSet.mp
    (mem_pisotConjugates_iff.mp (Finset.mem_of_mem_erase hγ_e))).2
  obtain ⟨Q, hQ⟩ := minpoly.dvd ℚ β (by simp [hrn] : Polynomial.aeval β (Polynomial.X ^ n -
    Polynomial.C r) = 0)
  have hp : γ ^ n - (r : ℂ) = 0 := by simpa [hγ_rt] using congrArg (Polynomial.aeval γ) hQ
  have hγ_pow : ‖γ‖ ^ n = β ^ n := by
    rw [← norm_pow, sub_eq_zero.mp hp, ← Complex.ofReal_ratCast, ← hrn, Complex.norm_real,
      Real.norm_of_nonneg (pow_nonneg (zero_lt_one.trans hβ.one_lt).le n)]
  exact ((one_lt_pow₀ hβ.one_lt hn_ne).trans_eq hγ_pow.symm |>.trans (pow_lt_one₀ (norm_nonneg γ)
    (norm_lt_one_of_mem_pisotConjugates hβ (Finset.mem_of_mem_erase hγ_e)
      (Finset.ne_of_mem_erase hγ_e)) hn_ne)).false

private theorem one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1) : 1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction with | empty => simp | @insert x t hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have hxt i (hi : i ∈ t) := ha i (Finset.mem_insert_of_mem hi)
    have hxm := ha x (Finset.mem_insert_self x t)
    have hS : 0 ≤ ∑ i ∈ t, a i := Finset.sum_nonneg fun i hi ↦ (hxt i hi).1
    exact (show 1 - (a x + ∑ i ∈ t, a i) ≤ (1 - a x) * (1 - ∑ i ∈ t, a i) by nlinarith [hxm.1]
      ).trans (mul_le_mul_of_nonneg_left (ih hxt) (sub_nonneg.mpr hxm.2))
private theorem exists_pos_le_prod_abs_cos_of_summable {f : ℕ → ℝ}
    (hcos : ∀ n, Real.cos (f n) ≠ 0) (hs : Summable (fun n ↦ (f n) ^ 2 / 2)) :
    ∃ c : ℝ, 0 < c ∧ ∃ M : ℕ, ∀ N ≥ M, c ≤ ∏ n ∈ Finset.range N, |Real.cos (f n)| := by
  let u : ℕ → ℝ := fun n ↦ (f n) ^ 2 / 2; have hu_nn n : 0 ≤ u n := by positivity
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hs.hasSum.tendsto_sum_nat (1 / 2) (by norm_num)
  let P₀ : ℝ := ∏ n ∈ Finset.range M, |Real.cos (f n)|
  have hP₀ : 0 < P₀ := Finset.prod_pos fun n _ ↦ abs_pos.mpr (hcos n)
  refine ⟨P₀ / 2, half_pos hP₀, M, fun N hMN ↦ ?_⟩
  have hIco : ∑ n ∈ Finset.Ico M N, u n < 1 / 2 := by
    have h0 := hM M le_rfl; rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr
      (hs.sum_le_tsum (Finset.range M) fun n _ ↦ hu_nn n))] at h0
    linarith [Finset.sum_range_add_sum_Ico u hMN, hs.sum_le_tsum (Finset.range N) fun n _ ↦ hu_nn n]
  have hu_le n (hn : n ∈ Finset.Ico M N) : 0 ≤ u n ∧ u n ≤ 1 := ⟨hu_nn n,
    ((Finset.single_le_sum (fun k _ ↦ hu_nn k) hn).trans hIco.le).trans (by norm_num)⟩
  have hprod : 1 / 2 ≤ ∏ n ∈ Finset.Ico M N, |Real.cos (f n)| :=
    (le_trans (by linarith) (one_sub_sum_le_prod_one_sub (Finset.Ico M N) u hu_le)).trans
      (Finset.prod_le_prod₀ (fun n hn ↦ sub_nonneg.mpr (hu_le n hn).2)
        fun n _ ↦ (Real.one_sub_sq_div_two_le_cos (x := f n)).trans (le_abs_self _))
  rw [← Finset.prod_range_mul_prod_Ico (fun n ↦ |Real.cos (f n)|) hMN]
  change P₀ / 2 ≤ P₀ * ∏ n ∈ Finset.Ico M N, |Real.cos (f n)|; nlinarith [hP₀]

/-- At frequency `1`, `measureFourier (erdosMeasure bernoulliAutomaton β) 1 ≠ 0` for any
irrational Pisot number `β`. -/
theorem measureFourier_bernoulliAutomaton_one_ne_zero {β : ℝ} (hβ : TauCeti.IsPisot β)
    (hirr : Irrational β) : measureFourier (erdosMeasure bernoulliAutomaton β) 1 ≠ 0 := by
  have hβ1 := hβ.one_lt; have hβ0 : 0 < β := zero_lt_one.trans hβ1
  let f : ℕ → ℝ := fun k ↦ 2 * Real.pi * β ^ (-((k : ℕ) + 1 : ℤ))
  have hs : Summable (fun k ↦ (f k) ^ 2 / 2) := by
    simp_rw [show ∀ k : ℕ, (f k) ^ 2 / 2 = ((2 * Real.pi * β⁻¹) ^ 2 / 2) * ((β⁻¹) ^ 2) ^ k from
      fun k ↦ by dsimp only [f]; rw [show -((k : ℕ) + 1 : ℤ) = -1 + -(k : ℤ) by omega,
        zpow_add₀ hβ0.ne', zpow_neg_one, zpow_neg, zpow_natCast, inv_pow]; ring]
    exact (summable_geometric_of_lt_one (sq_nonneg _)
      (by nlinarith [inv_nonneg.mpr hβ0.le, inv_lt_one_of_one_lt₀ hβ1])).mul_left _
  obtain ⟨c, hc, M, hM⟩ := exists_pos_le_prod_abs_cos_of_summable
    (fun k ↦ cos_two_pi_mul_zpow_ne_zero_of_isPisot_of_irrational hβ hirr _) hs
  have htend := tendsto_prod_digitCharSum_measureFourier_erdosMeasure (digits := {-1, 1})
    ⟨1, by simp⟩ hβ1 1
  simp_rw [mul_one, digitCharSum_bernoulli, ← bernoulliAutomaton_def] at htend
  have hc_le := ge_of_tendsto (((continuous_norm.tendsto _).comp htend).congr fun N ↦ by
    simp only [Function.comp_def, Complex.norm_prod, Complex.norm_real, Real.norm_eq_abs])
    (eventually_atTop.mpr ⟨M, hM⟩); intro hz; rw [hz, norm_zero] at hc_le; linarith

/-- For any irrational Pisot number `β`, `measureFourier (erdosMeasure bernoulliAutomaton β) (β^k)`
does not converge to `0` as `k → ∞`. -/
theorem not_tendsto_measureFourier_bernoulliAutomaton_pow_zero {β : ℝ}
    (hβ : TauCeti.IsPisot β) (hirr : Irrational β) :
    ¬ Tendsto (fun k : ℕ ↦ measureFourier (erdosMeasure bernoulliAutomaton β) (β ^ k))
      atTop (nhds 0) := by
  have hβ1 := hβ.one_lt
  have hval_eq (k : ℕ) : measureFourier (erdosMeasure bernoulliAutomaton β) (β ^ k) =
      (∏ j ∈ Finset.range k, (Real.cos (2 * Real.pi * β ^ (j : ℤ)) : ℂ)) *
        measureFourier (erdosMeasure bernoulliAutomaton β) 1 := by
    induction k with | zero => simp | succ k ih =>
      rw [bernoulliAutomaton_def, pow_succ', measureFourier_erdosMeasure_fullShiftAutomaton_mul
          (digits := {-1, 1}) ⟨1, by simp⟩ hβ1, digitCharSum_bernoulli, ← bernoulliAutomaton_def,
        ih, Finset.prod_range_succ, zpow_natCast]; ring
  let f : ℕ → ℝ := fun j ↦ 2 * Real.pi * (β ^ j - (pisotPowerTrace β j : ℝ))
  have hcos_eq (j : ℕ) : Real.cos (2 * Real.pi * β ^ (j : ℤ)) = Real.cos (f j) := by
    rw [show 2 * Real.pi * β ^ (j : ℤ) = f j + (pisotPowerTrace β j : ℤ) * (2 * Real.pi) by
      dsimp only [f]; rw [zpow_natCast]; ring, Real.cos_add_int_mul_two_pi]
  obtain ⟨ρ, hρ, hρ_bound⟩ := exists_norm_le_of_mem_pisotConjugates hβ
  let C : ℝ := 2 * Real.pi * pisotDegree β; have hdiff_le (j : ℕ) : |f j| ≤ C * ρ ^ j := by
    have hsum_le : |β ^ j - (pisotPowerTrace β j : ℝ)| ≤ (pisotDegree β : ℝ) * ρ ^ j := by
      rw [show β ^ j - (pisotPowerTrace β j : ℝ) = -∑ γ ∈ (pisotConjugates β).erase (β : ℂ),
          (γ ^ j).re by linarith [pow_add_sum_erase_pisotConjugates_re hβ j], abs_neg]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun γ hγ ↦
        (Complex.abs_re_le_norm _).trans ((norm_pow γ j).trans_le (pow_le_pow_left₀ (norm_nonneg
          _) (hρ_bound γ (Finset.mem_of_mem_erase hγ) (Finset.ne_of_mem_erase hγ)) j))).trans
        ?_)
      rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast
        (Finset.card_erase_le.trans (card_pisotConjugates hβ).le)) (pow_nonneg hρ.1 j)
    dsimp only [f, C]; rw [abs_mul, abs_of_pos (mul_pos zero_lt_two Real.pi_pos)]
    linarith [mul_le_mul_of_nonneg_left hsum_le (mul_pos zero_lt_two Real.pi_pos).le]
  have hs : Summable (fun j ↦ (f j) ^ 2 / 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ ?_)
      ((summable_geometric_of_lt_one (sq_nonneg ρ) (by nlinarith [hρ.1, hρ.2])).mul_left
        (C ^ 2 / 2))
    have hsq : (C ^ 2 / 2) * (ρ ^ 2) ^ j = (C * ρ ^ j) ^ 2 / 2 := by
      rw [← pow_mul, mul_comm 2 j, pow_mul]; ring
    rw [hsq]; linarith [sq_abs (f j) ▸ pow_le_pow_left₀ (abs_nonneg _) (hdiff_le j) 2]
  obtain ⟨c, hc, M, hM⟩ := exists_pos_le_prod_abs_cos_of_summable (fun j ↦ by
    rw [← hcos_eq j]; exact cos_two_pi_mul_zpow_ne_zero_of_isPisot_of_irrational hβ hirr j) hs
  intro htend
  have hlb (k : ℕ) (hk : M ≤ k) : c * ‖measureFourier (erdosMeasure bernoulliAutomaton β) 1‖ ≤
      ‖measureFourier (erdosMeasure bernoulliAutomaton β) (β ^ k)‖ := by
    rw [hval_eq k, norm_mul, Complex.norm_prod, Finset.prod_congr rfl fun j _ ↦ by
      rw [hcos_eq j, Complex.norm_real, Real.norm_eq_abs]]
    exact mul_le_mul_of_nonneg_right (hM k hk) (norm_nonneg _)
  linarith [ge_of_tendsto (by simpa only [Function.comp_def, norm_zero] using
      (continuous_norm.tendsto 0).comp htend) (eventually_atTop.mpr ⟨M, hlb⟩),
    mul_pos hc (norm_pos_iff.mpr (measureFourier_bernoulliAutomaton_one_ne_zero hβ hirr))]

/-- **Erdős**: for every irrational Pisot number `β`, the Bernoulli convolution
`erdosMeasure bernoulliAutomaton β` is purely singular continuous. -/
theorem isPureSingularContinuous_erdosMeasure_bernoulliAutomaton_of_isPisot_of_irrational
    {β : ℝ} (hβ : TauCeti.IsPisot β) (hirr : Irrational β) :
    IsPureSingularContinuous (erdosMeasure bernoulliAutomaton β) := by
  have : Nonempty ({-1, 1} : Finset ℤ) := ⟨⟨1, by simp⟩⟩
  have hprim : (transitionMatrixReal bernoulliAutomaton).IsPrimitive :=
    bernoulliAutomaton_def ▸ isPrimitive_fullShiftAutomaton {-1, 1}
  have _ := isProbabilityMeasure_erdosMeasure bernoulliAutomaton hprim.isIrreducible hβ.one_lt
  have _ := (perfect_and_nullSingletonClass_erdosMeasure_bernoulliAutomaton_of_isPisot hβ).2.2
  refine (isPureRealMeasure_erdosMeasure bernoulliAutomaton hprim
    hβ.one_lt).isPureSingularContinuous_of_noAtoms_of_not_absolutelyContinuous fun hac ↦ ?_
  exact not_tendsto_measureFourier_bernoulliAutomaton_pow_zero hβ hirr (by
    simpa using (absolutelyContinuous_erdosMeasure_iff_forall_tendsto_measureFourier_zero
      bernoulliAutomaton hprim.isIrreducible hβ).mp hac 1 (one_mem _) one_ne_zero)

/-- The initial Bernoulli convolution `initialErdosMeasure bernoulliAutomaton β` is purely
singular continuous for any irrational Pisot number `β`. -/
theorem isPureSingularContinuous_initialErdosMeasure_bernoulliAutomaton_of_isPisot_of_irrational
    {β : ℝ} (hβ : TauCeti.IsPisot β) (hirr : Irrational β) :
    IsPureSingularContinuous (initialErdosMeasure bernoulliAutomaton β) := by
  rw [bernoulliAutomaton_def, initialErdosMeasure_eq_erdosMeasure_fullShiftAutomaton
    (digits := {-1, 1}) ⟨1, by simp⟩ hβ.one_lt, ← bernoulliAutomaton_def]
  exact isPureSingularContinuous_erdosMeasure_bernoulliAutomaton_of_isPisot_of_irrational hβ hirr

/-- The golden ratio `Real.goldenRatio = (1 + √5) / 2` is irrational. -/
theorem irrational_goldenRatio : Irrational Real.goldenRatio := by
  simpa [Real.goldenRatio] using
    ((by norm_num : Nat.Prime 5).irrational_sqrt.ratCast_add 1).div_ratCast (q := 2) (by norm_num)

/-- **Erdős**: the Bernoulli convolution at the golden ratio `Real.goldenRatio` is purely
singular continuous. -/
theorem isPureSingularContinuous_erdosMeasure_bernoulliAutomaton_goldenRatio :
    IsPureSingularContinuous (erdosMeasure bernoulliAutomaton Real.goldenRatio) :=
  isPureSingularContinuous_erdosMeasure_bernoulliAutomaton_of_isPisot_of_irrational
    TauCeti.isPisot_goldenRatio irrational_goldenRatio

end BernoulliConvolutions

/-! ### 3. Shared CDF contraction and interval measure helpers -/

private theorem bddAbove_abs_sub_unit {F G : ℝ → ℝ} (hF : ∀ t, 0 ≤ F t ∧ F t ≤ 1)
    (hG : ∀ t, 0 ≤ G t ∧ G t ≤ 1) : BddAbove (Set.range fun s : ℝ ↦ |F s - G s|) := ⟨1, by
  rintro _ ⟨s, rfl⟩; exact abs_le.mpr ⟨by linarith [hF s, hG s], by linarith [hF s, hG s]⟩⟩
private theorem measureReal_Iic_bounds (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    0 ≤ μ.real (Set.Iic t) ∧ μ.real (Set.Iic t) ≤ 1 :=
  ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ _)).trans_eq (by simp [Measure.real])⟩
private theorem measure_eq_of_Iic_contraction {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    {G : ℝ → ℝ} (hG : ∀ t, 0 ≤ G t ∧ G t ≤ 1) (hν : ∀ t, ν (Set.Iic t) = ENNReal.ofReal (G t))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hstep : ∀ t, |μ.real (Set.Iic t) - G t| ≤ r * ⨆ s : ℝ, |μ.real (Set.Iic s) - G s|) :
    μ = ν := by
  have hbdd := bddAbove_abs_sub_unit (measureReal_Iic_bounds μ) hG
  let D : ℝ := ⨆ s : ℝ, |μ.real (Set.Iic s) - G s|
  have hD0 : 0 ≤ D := le_trans (abs_nonneg _) (le_ciSup hbdd 0)
  have hD0' : D ≤ 0 := by nlinarith [Real.iSup_le hstep (mul_nonneg hr0 hD0), sub_pos.mpr hr1]
  refine Measure.ext_of_Iic _ _ fun t ↦ ?_
  rw [hν t, ← sub_eq_zero.mp (abs_nonpos_iff.mp ((le_ciSup hbdd t).trans_eq (le_antisymm hD0'
    hD0))), ← ENNReal.ofReal_toReal (measure_ne_top μ _)]; rfl
private theorem map_measureReal_Iic_eq_zero {α : Type*} [MeasurableSpace α] {μ₀ : Measure α}
    {φ : α → ℝ} (hm : Measurable φ) {a s : ℝ} (ha : ∀ x, a ≤ φ x) (hs : s < a) :
    (μ₀.map φ).real (Set.Iic s) = 0 := by
  rw [Measure.real, Measure.map_apply hm measurableSet_Iic, show φ ⁻¹' Set.Iic s = ∅ from
    Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ not_le_of_gt (hs.trans_le (ha x)) hx]; simp
private theorem map_measureReal_Iic_eq_one {α : Type*} [MeasurableSpace α] {μ₀ : Measure α}
    [IsProbabilityMeasure μ₀] {φ : α → ℝ} (hm : Measurable φ) {b s : ℝ}
    (hb : ∀ x, φ x ≤ b) (hs : b ≤ s) : (μ₀.map φ).real (Set.Iic s) = 1 := by
  rw [Measure.real, Measure.map_apply hm measurableSet_Iic, show φ ⁻¹' Set.Iic s = Set.univ from
    Set.eq_univ_iff_forall.mpr fun x ↦ (hb x).trans hs]; simp
private theorem preimage_affine_Iic {a : ℝ} (ha : 0 < a) (b t : ℝ) :
    (fun x : ℝ ↦ b + a * x) ⁻¹' Set.Iic t = Set.Iic ((t - b) / a) := by
  ext x; simp only [mem_preimage, mem_Iic, le_div_iff₀ ha]; constructor <;> intro <;> linarith
private theorem volume_restrict_Icc_Iic (a b t : ℝ) :
    ((volume : Measure ℝ).restrict (Set.Icc a b)) (Set.Iic t) =
      ENNReal.ofReal (max 0 (min t b - a)) := by
  rw [Measure.restrict_apply measurableSet_Iic, show Set.Iic t ∩ Set.Icc a b = Set.Icc a (min t b)
    by ext x; simp [le_min_iff]; tauto, Real.volume_Icc]; by_cases h : min t b ≤ a <;> simp [h]
private theorem clamp_le {a b x : ℝ} (h : x ≤ a) : max a (min x b) = a :=
  max_eq_left (min_le_of_left_le h)
private theorem clamp_Icc {a b x : ℝ} (ha : a ≤ x) (hb : x ≤ b) : max a (min x b) = x := by
  rw [min_eq_left hb, max_eq_right ha]
private theorem clamp_ge {a b x : ℝ} (hab : a ≤ b) (hb : b ≤ x) : max a (min x b) = b := by
  rw [min_eq_right hb, max_eq_right hab]
private theorem tsum_div_pow_shift {β : ℝ} {f g : ℕ → ℤ}
    (hg : Summable fun n ↦ (g n : ℝ) / β ^ (n + 1)) (hs : ∀ n, g (n + 1) = f n) :
    (∑' n : ℕ, (g n : ℝ) / β ^ (n + 1)) =
      (g 0 : ℝ) / β + β⁻¹ * ∑' n : ℕ, (f n : ℝ) / β ^ (n + 1) := by
  rw [hg.tsum_eq_zero_add, zero_add, pow_one, ← tsum_mul_left]; congr 1
  exact tsum_congr fun n ↦ by rw [hs, pow_succ', div_eq_inv_mul, div_eq_inv_mul, mul_inv]; ring

/-! ### 4. The golden-mean shift in base `φ`: initial vs. stationary Erdős measure -/

section GoldenMean

private theorem gm_cdf_rec {φ : ℝ} (hφ1 : 1 < φ) (hsq : φ ^ 2 = φ + 1) (t : ℝ) :
    max 0 (min t 1) =
      φ⁻¹ * max 0 (min (φ * t) 1) + φ⁻¹ ^ 2 * max 0 (min (φ ^ 2 * (t - φ⁻¹)) 1) := by
  have hφ0 := zero_lt_one.trans hφ1; have hinv1 := inv_lt_one_of_one_lt₀ hφ1
  have hmul_inv : φ * φ⁻¹ = 1 := mul_inv_cancel₀ hφ0.ne'
  have h1m : φ ^ 2 * (1 - φ⁻¹) = 1 := by field_simp [hφ0.ne']; linarith
  rcases le_or_gt t 0 with ht0 | ht0
  · rw [clamp_le ht0, clamp_le (by nlinarith), clamp_le (by nlinarith [inv_pos.mpr hφ0])]; ring
  rcases le_or_gt t φ⁻¹ with htφ | htφ
  · rw [clamp_Icc ht0.le (htφ.trans hinv1.le), clamp_Icc (by nlinarith)
      (by nlinarith : φ * t ≤ 1), clamp_le (by nlinarith [sq_nonneg φ])]; field_simp; ring
  rcases le_or_gt t 1 with ht1 | ht1
  · rw [clamp_Icc ht0.le ht1, clamp_ge zero_le_one (by nlinarith : 1 ≤ φ * t),
      clamp_Icc (by nlinarith [sq_nonneg φ]) (by nlinarith [sq_nonneg φ])]; field_simp; nlinarith
  rw [clamp_ge zero_le_one ht1.le, clamp_ge zero_le_one (by nlinarith : 1 ≤ φ * t),
    clamp_ge zero_le_one (by nlinarith [sq_nonneg φ])]; field_simp; linarith
private theorem gm_density_cdf_eq {φ : ℝ} (hφ1 : 1 < φ) (hsq : φ ^ 2 = φ + 1) (t : ℝ) :
    φ ^ 2 / (φ ^ 2 + 1) * max 0 (min (φ * t) 1) +
        (φ ^ 2 + 1)⁻¹ * max 0 (min (φ ^ 2 * (t - φ⁻¹)) 1) =
      φ ^ 3 / (φ ^ 2 + 1) * max 0 (min t φ⁻¹) +
        φ ^ 2 / (φ ^ 2 + 1) * max 0 (min t 1 - φ⁻¹) := by
  have hφ0 := zero_lt_one.trans hφ1; have hden : φ ^ 2 + 1 ≠ 0 := by positivity
  have hinv0 := inv_pos.mpr hφ0; have hinv1 := inv_lt_one_of_one_lt₀ hφ1
  have hmul_inv : φ * φ⁻¹ = 1 := mul_inv_cancel₀ hφ0.ne'
  have h1m : φ ^ 2 * (1 - φ⁻¹) = 1 := by field_simp [hφ0.ne']; linarith
  rcases le_or_gt t 0 with ht0 | ht0
  · simp [ht0, show φ * t ≤ 0 by nlinarith, show φ ^ 2 * (t - φ⁻¹) ≤ 0 by nlinarith,
      (min_le_left t 1).trans (ht0.trans hinv0.le)]
  rcases le_or_gt t φ⁻¹ with htφ | htφ
  · rw [clamp_Icc (by nlinarith) (by nlinarith : φ * t ≤ 1), clamp_le (by nlinarith [sq_nonneg φ]),
      clamp_Icc ht0.le htφ, max_eq_left (sub_nonpos.mpr ((min_le_left t 1).trans htφ))]
    field_simp; ring
  rcases le_or_gt t 1 with ht1 | ht1
  · rw [clamp_ge zero_le_one (by nlinarith : 1 ≤ φ * t), clamp_Icc (by nlinarith [sq_nonneg φ])
      (by nlinarith [sq_nonneg φ]), clamp_ge hinv0.le htφ.le, min_eq_left ht1,
      max_eq_right (sub_nonneg.mpr htφ.le)]; field_simp
  rw [clamp_ge zero_le_one (by nlinarith : 1 ≤ φ * t), clamp_ge zero_le_one
    (by nlinarith [sq_nonneg φ]), clamp_ge hinv0.le (hinv1.le.trans ht1.le),
    min_eq_right ht1.le, max_eq_right (sub_nonneg.mpr hinv1.le)]; field_simp; nlinarith [hsq]

/-- The golden-mean finite automaton on `Fin 2` recognizing `{0, 1}`-sequences with no two
consecutive `1`s. -/
def goldenMeanAutomaton : LabeledAutomaton (Fin 2) where
  alphabet := {0, 1}
  edges := {(0, 0), (0, 1), (1, 0)}
  label e := if e.1 = (0, 1) then ⟨1, by simp⟩ else ⟨0, by simp⟩
  initial := {0}
  terminal := Finset.univ

/-- The alphabet of `goldenMeanAutomaton` is `{0, 1}`. -/
@[simp] theorem goldenMeanAutomaton_alphabet : goldenMeanAutomaton.alphabet = {0, 1} := by rfl

/-- The edge set of `goldenMeanAutomaton` is `{(0, 0), (0, 1), (1, 0)}`. -/
@[simp] theorem goldenMeanAutomaton_edges :
    goldenMeanAutomaton.edges = {(0, 0), (0, 1), (1, 0)} := by rfl

/-- Edge labels on `goldenMeanAutomaton` equal `1` on `(0, 1)` and `0` otherwise. -/
@[simp] theorem goldenMeanAutomaton_label (e : goldenMeanAutomaton.edges) :
    ((goldenMeanAutomaton.label e) : ℤ) = if e.1 = (0, 1) then 1 else 0 := by
  dsimp [goldenMeanAutomaton]; split_ifs <;> rfl

/-- The initial state set of `goldenMeanAutomaton` is `{0}`. -/
@[simp] theorem goldenMeanAutomaton_initial : goldenMeanAutomaton.initial = {0} := by rfl

/-- All states of `goldenMeanAutomaton` are terminal. -/
@[simp] theorem goldenMeanAutomaton_terminal : goldenMeanAutomaton.terminal = Finset.univ := by rfl

/-- `goldenMeanAutomaton` is deterministic. -/
theorem isDeterministicAutomaton_goldenMeanAutomaton :
    IsDeterministicAutomaton goldenMeanAutomaton := by
  rw [isDeterministicAutomaton_iff]
  refine ⟨by simp, fun v a ⟨⟨i₁, j₁⟩, h₁⟩ ⟨⟨i₂, j₂⟩, h₂⟩ hv₁ hv₂ ha₁ ha₂ ↦ Subtype.ext ?_⟩
  simp only [goldenMeanAutomaton_edges, Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
  rcases h₁ with h₁ | h₁ | h₁ <;> rcases h₂ with h₂ | h₂ | h₂ <;> simp_all <;> omega

/-- `transitionMatrixReal goldenMeanAutomaton` is primitive with positivity exponent `2`. -/
theorem isPrimitive_goldenMeanAutomaton :
    (transitionMatrixReal goldenMeanAutomaton).IsPrimitive := by
  refine ⟨transitionMatrixReal_nonneg _, 2, by norm_num, fun i j ↦ ?_⟩
  rw [pow_two, Matrix.mul_apply]; fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_two, transitionMatrixReal_apply, transitionMatrix_apply]

private theorem transitionMatrix_gm_apply (i j : Fin 2) :
    transitionMatrix goldenMeanAutomaton i j = if i = 1 ∧ j = 1 then 0 else 1 := by
  fin_cases i <;> fin_cases j <;> simp [transitionMatrix_apply]
private theorem letterMatrix_gm0_apply (i j : Fin 2) : letterMatrix goldenMeanAutomaton 0 i j =
    if j = 0 then 1 else 0 := by fin_cases i <;> fin_cases j <;> simp [letterMatrix_apply]
private theorem letterMatrix_gm1_apply (i j : Fin 2) : letterMatrix goldenMeanAutomaton 1 i j =
    if i = 0 ∧ j = 1 then 1 else 0 := by fin_cases i <;> fin_cases j <;> simp [letterMatrix_apply]
private noncomputable def gmRightVec : Fin 2 → ℝ := fun i ↦ if i = 0 then Real.goldenRatio else 1
private noncomputable def gmLeftVec : Fin 2 → ℝ :=
  fun i ↦ (if i = 0 then Real.goldenRatio else 1) / (Real.goldenRatio ^ 2 + 1)
private theorem gmRightVec_pos (i : Fin 2) : 0 < gmRightVec i := by
  dsimp [gmRightVec]; split_ifs <;> [exact Real.goldenRatio_pos; exact one_pos]
private theorem mulVec_gmRightVec :
    transitionMatrixReal goldenMeanAutomaton *ᵥ gmRightVec = Real.goldenRatio • gmRightVec := by
  ext i; revert i; rw [Fin.forall_fin_two]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, transitionMatrixReal_apply,
    transitionMatrix_gm_apply, gmRightVec, Pi.smul_apply, smul_eq_mul, Fin.isValue, ↓reduceIte,
    one_ne_zero, zero_ne_one, Nat.cast_one, Nat.cast_zero, and_self, and_true, and_false]
  exact ⟨by linarith [Real.goldenRatio_sq], by ring⟩
private theorem vecMul_gmLeftVec :
    gmLeftVec ᵥ* transitionMatrixReal goldenMeanAutomaton = Real.goldenRatio • gmLeftVec := by
  ext j; revert j; rw [Fin.forall_fin_two]
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, transitionMatrixReal_apply,
    transitionMatrix_gm_apply, gmLeftVec, Pi.smul_apply, smul_eq_mul, Fin.isValue, ↓reduceIte,
    one_ne_zero, zero_ne_one, Nat.cast_one, Nat.cast_zero, and_true, and_false, mul_one, mul_zero,
    add_zero]; exact ⟨by rw [← add_div, ← Real.goldenRatio_sq]; ring, by ring⟩
private theorem gmLeftVec_dotProduct_gmRightVec : gmLeftVec ⬝ᵥ gmRightVec = 1 := by
  simp only [dotProduct, Fin.sum_univ_two, gmLeftVec, gmRightVec, Fin.isValue, ↓reduceIte,
    one_ne_zero]; rw [div_mul_eq_mul_div, ← sq, mul_one, ← add_div, div_self (by positivity)]

/-- The Perron–Frobenius eigenvalue of `goldenMeanAutomaton` is `Real.goldenRatio`. -/
theorem perronEigenvalue_goldenMeanAutomaton :
    perronEigenvalue goldenMeanAutomaton = Real.goldenRatio :=
  (eq_perronEigenvalue_of_mulVec_pos goldenMeanAutomaton
    isPrimitive_goldenMeanAutomaton.isIrreducible gmRightVec_pos mulVec_gmRightVec).1.symm

private theorem gm_oneSidedShift_forward {x : ℕ → ℤ}
    (hx : x ∈ oneSidedShift goldenMeanAutomaton) :
    (∀ k : ℕ, x k = 0 ∨ x k = 1) ∧ ∀ k : ℕ, ¬(x k = 1 ∧ x (k + 1) = 1) := by
  obtain ⟨e, hch, hlbl⟩ := (mem_oneSidedShift_iff _).mp hx
  have hmem : ∀ k, (e k).1 = (0, 0) ∨ (e k).1 = (0, 1) ∨ (e k).1 = (1, 0) := fun k ↦ by
    simpa [goldenMeanAutomaton_edges] using (e k).2
  refine ⟨fun k ↦ by rcases hmem k with h | h | h <;> simp [hlbl k, h], fun k ⟨hk, hk1⟩ ↦ ?_⟩
  have h01 : (e k).1 = (0, 1) := by rcases hmem k with h | h | h <;> simp_all
  have hnext := hch k; rw [h01] at hnext; rcases hmem (k + 1) with h | h | h <;> simp_all
private theorem gm_initialShift_backward {x : ℕ → ℤ}
    (hx : (∀ k : ℕ, x k = 0 ∨ x k = 1) ∧ ∀ k : ℕ, ¬(x k = 1 ∧ x (k + 1) = 1)) :
    x ∈ initialShift goldenMeanAutomaton := by
  rw [mem_initialShift_iff]; let s : ℕ → Fin 2 := Nat.rec 0 fun m _ ↦ if x m = 1 then 1 else 0
  refine ⟨fun k ↦ ⟨(s k, s (k + 1)), ?_⟩, by simp [s], fun _ ↦ rfl, fun k ↦ ?_⟩
  · cases k with | zero => dsimp [s]; split_ifs <;> simp | succ m =>
      dsimp [s]; by_cases hm : x m = 1
      · simp [hm, show x (m + 1) ≠ 1 from fun h ↦ hx.2 m ⟨hm, h⟩]
      · by_cases hm1 : x (m + 1) = 1 <;> simp [hm, hm1]
  · rw [goldenMeanAutomaton_label]; rcases hx.1 k with h0 | h1
    · simp [h0, show (s k, s (k + 1)) ≠ (0, 1) by simp [s, h0]]
    · have hsk : s k = 0 := by cases k with | zero => rfl | succ m =>
        simp [s, show x m ≠ 1 from fun hm ↦ hx.2 m ⟨hm, h1⟩]
      simp [h1, hsk, s]

/-- Membership in `initialShift goldenMeanAutomaton`. -/
theorem mem_initialShift_goldenMeanAutomaton_iff {x : ℕ → ℤ} :
    x ∈ initialShift goldenMeanAutomaton ↔
      (∀ k : ℕ, x k = 0 ∨ x k = 1) ∧ ∀ k : ℕ, ¬(x k = 1 ∧ x (k + 1) = 1) :=
  ⟨fun hx ↦ gm_oneSidedShift_forward (initialShift_subset_oneSidedShift _ hx),
    gm_initialShift_backward⟩

/-- `initialShift goldenMeanAutomaton` equals the golden-mean shift. -/
theorem initialShift_goldenMeanAutomaton :
    initialShift goldenMeanAutomaton =
      {x : ℕ → ℤ | (∀ k : ℕ, x k = 0 ∨ x k = 1) ∧ ∀ k : ℕ, ¬(x k = 1 ∧ x (k + 1) = 1)} :=
  Set.ext fun _ ↦ mem_initialShift_goldenMeanAutomaton_iff

/-- Membership in `oneSidedShift goldenMeanAutomaton`. -/
theorem mem_oneSidedShift_goldenMeanAutomaton_iff {x : ℕ → ℤ} :
    x ∈ oneSidedShift goldenMeanAutomaton ↔
      (∀ k : ℕ, x k = 0 ∨ x k = 1) ∧ ∀ k : ℕ, ¬(x k = 1 ∧ x (k + 1) = 1) :=
  ⟨gm_oneSidedShift_forward,
    fun hx ↦ initialShift_subset_oneSidedShift _ (gm_initialShift_backward hx)⟩

/-- `oneSidedShift goldenMeanAutomaton` equals the golden-mean shift. -/
theorem oneSidedShift_goldenMeanAutomaton :
    oneSidedShift goldenMeanAutomaton =
      {x : ℕ → ℤ | (∀ k : ℕ, x k = 0 ∨ x k = 1) ∧ ∀ k : ℕ, ¬(x k = 1 ∧ x (k + 1) = 1)} :=
  Set.ext fun _ ↦ mem_oneSidedShift_goldenMeanAutomaton_iff

/-- `initialShift goldenMeanAutomaton` coincides with `oneSidedShift goldenMeanAutomaton`. -/
theorem initialShift_goldenMeanAutomaton_eq_oneSidedShift :
    initialShift goldenMeanAutomaton = oneSidedShift goldenMeanAutomaton :=
  initialShift_goldenMeanAutomaton.trans oneSidedShift_goldenMeanAutomaton.symm

private theorem phiPlus_goldenMeanAutomaton_mem_Icc (x : oneSidedShift goldenMeanAutomaton) :
    phiPlus goldenMeanAutomaton Real.goldenRatio x ∈ Set.Icc 0 1 := by
  obtain ⟨hx01, hx11⟩ := mem_oneSidedShift_goldenMeanAutomaton_iff.mp x.2
  let φ := Real.goldenRatio; have hφ0 := Real.goldenRatio_pos; have hφ1 := Real.one_lt_goldenRatio
  have hnn (n : ℕ) : 0 ≤ (x.1 n : ℝ) / φ ^ (n + 1) :=
    div_nonneg (by rcases hx01 n with h | h <;> rw [h] <;> norm_num) (pow_nonneg hφ0.le _)
  refine ⟨by rw [phiPlus_def]; exact tsum_nonneg hnn, ?_⟩
  have heven : ∀ m : ℕ, ∑ i ∈ Finset.range (2 * m), (x.1 i : ℝ) / φ ^ (i + 1) ≤
      ∑ k ∈ Finset.range m, φ⁻¹ * (φ⁻¹ ^ 2) ^ k := fun m ↦ by
    induction m with | zero => simp | succ m ih =>
      rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      have hpair : (x.1 (2 * m) : ℝ) / φ ^ (2 * m + 1) +
          (x.1 (2 * m + 1) : ℝ) / φ ^ (2 * m + 2) ≤ φ⁻¹ * (φ⁻¹ ^ 2) ^ m := by
        rw [show φ⁻¹ * (φ⁻¹ ^ 2) ^ m = 1 / φ ^ (2 * m + 1) by
          rw [← pow_mul, ← pow_succ', inv_pow, one_div]]; rcases hx01 (2 * m) with h0 | h1
        · rw [h0, Int.cast_zero, zero_div, zero_add]
          exact (div_le_div_of_nonneg_right (by rcases hx01 (2 * m + 1) with h' | h' <;> rw [h'] <;>
            norm_num) (pow_nonneg hφ0.le _)).trans (one_div_le_one_div_of_le (pow_pos hφ0 _)
            (pow_le_pow_right₀ hφ1.le (by omega)))
        · rw [h1, (hx01 (2 * m + 1)).resolve_right fun h ↦ hx11 (2 * m) ⟨h1, h⟩]; simp
      linarith
  have hr1 : φ⁻¹ ^ 2 < 1 := by
    have := inv_lt_one_of_one_lt₀ hφ1; nlinarith [inv_nonneg.mpr hφ0.le]
  have hgeom := (summable_geometric_of_lt_one (sq_nonneg _) hr1).mul_left φ⁻¹
  rw [phiPlus_def]; refine le_of_tendsto (summable_phiPlus _ hφ1 x).hasSum.tendsto_sum_nat
    (Eventually.of_forall fun n ↦ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono
      (by omega)) fun i _ _ ↦ hnn i).trans ((heven n).trans ((hgeom.sum_le_tsum (Finset.range n)
      fun k _ ↦ by positivity).trans_eq ?_)))
  rw [tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg _) hr1, ← div_eq_mul_inv,
    div_eq_one_iff_eq (sub_ne_zero.mpr hr1.ne')]; refine mul_left_cancel₀ (sq_pos_of_pos hφ0).ne'
    (by rw [mul_sub, mul_one, inv_pow, mul_inv_cancel₀ (sq_pos_of_pos hφ0).ne', pow_two,
      mul_assoc, mul_inv_cancel₀ hφ0.ne', mul_one]; linarith [Real.goldenRatio_sq])
private def gmPrep0 (y : initialShift goldenMeanAutomaton) : initialShift goldenMeanAutomaton :=
  ⟨fun k ↦ if k = 0 then 0 else y.1 (k - 1),
    let ⟨h0, h1⟩ := mem_initialShift_goldenMeanAutomaton_iff.mp y.2
    mem_initialShift_goldenMeanAutomaton_iff.mpr
      ⟨fun k ↦ by cases k <;> simp [h0], fun k ↦ by cases k <;> simp [h1]⟩⟩
private def gmPrep10 (y : initialShift goldenMeanAutomaton) : initialShift goldenMeanAutomaton :=
  ⟨fun k ↦ if k = 0 then 1 else if k = 1 then 0 else y.1 (k - 2),
    let ⟨h0, h1⟩ := mem_initialShift_goldenMeanAutomaton_iff.mp y.2
    mem_initialShift_goldenMeanAutomaton_iff.mpr ⟨fun k ↦ by rcases k with _ | _ | m <;> simp [h0],
      fun k ↦ by rcases k with _ | _ | m <;> simp [h1]⟩⟩
private theorem continuous_gmPrep0 : Continuous gmPrep0 := Continuous.subtype_mk (continuous_pi
  fun | 0 => continuous_const | m + 1 => (continuous_apply m).comp continuous_subtype_val) _
private theorem continuous_gmPrep10 : Continuous gmPrep10 := Continuous.subtype_mk (continuous_pi
  fun | 0 | 1 => continuous_const | m + 2 => (continuous_apply m).comp continuous_subtype_val) _
private theorem preimage_gmPrep0_cons (a : ℤ) (w : List ℤ) :
    gmPrep0 ⁻¹' initialCylinder goldenMeanAutomaton (a :: w) =
      if a = 0 then initialCylinder goldenMeanAutomaton w else ∅ := by
  split_ifs with ha <;> ext y <;> simp only [mem_preimage, mem_initialCylinder_iff, gmPrep0]
  · subst ha; exact ⟨fun h i hi ↦
      (by simpa [List.getElem_cons_succ] using h (i + 1) (Nat.succ_lt_succ hi)),
      fun h i hi ↦ match i with | 0 => rfl | m + 1 => h m (by simpa using hi)⟩
  · simp only [mem_empty_iff_false, iff_false]; intro h; have h0 := h 0 (by simp); simp_all
private theorem preimage_gmPrep10_cons (w : List ℤ) :
    gmPrep10 ⁻¹' initialCylinder goldenMeanAutomaton (1 :: 0 :: w) =
      initialCylinder goldenMeanAutomaton w := by
  ext y; simp only [mem_preimage, mem_initialCylinder_iff, gmPrep10]
  refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
  · simpa [List.getElem_cons_succ] using h (i + 2) (Nat.succ_lt_succ (Nat.succ_lt_succ hi))
  · rcases i with _ | _ | m <;> [rfl; rfl; exact h m (by simpa using hi)]
private theorem preimage_gmPrep10_ne {a : ℤ} {w : List ℤ}
    (h : a ≠ 1 ∨ ∃ b w', w = b :: w' ∧ b ≠ 0) :
    gmPrep10 ⁻¹' initialCylinder goldenMeanAutomaton (a :: w) = ∅ := by
  ext y; simp only [mem_preimage, mem_initialCylinder_iff, gmPrep10, mem_empty_iff_false,
    iff_false]; intro hc; rcases h with ha | ⟨b, w', rfl, hb⟩
  · have h0 := hc 0 (by simp); simp [ha.symm] at h0
  · have h1 := hc 1 (by simp); simp [hb.symm] at h1
private theorem gm_initialCylinder_val (u : List ℤ) :
    initialMeasure goldenMeanAutomaton (initialCylinder goldenMeanAutomaton u) =
      ENNReal.ofReal (Real.goldenRatio⁻¹ ^ u.length *
        (((Real.goldenRatio⁻¹ • initialVec goldenMeanAutomaton) ᵥ*
            wordMatrixReal goldenMeanAutomaton u) ⬝ᵥ gmRightVec)) := by
  let A := goldenMeanAutomaton; have hirr := isPrimitive_goldenMeanAutomaton.isIrreducible
  have hdot0 : initialVec A ⬝ᵥ gmRightVec = Real.goldenRatio := by
    simp [dotProduct, Fin.sum_univ_two, initialVec_apply, gmRightVec, A]
  rw [initialMeasure_initialCylinder A hirr ⟨0, by simp [A]⟩ u,
    perronEigenvalue_goldenMeanAutomaton, ← vecMul_div_dotProduct_eq_of_right_eigenvec A hirr
      gmRightVec_pos mulVec_gmRightVec, hdot0, div_eq_inv_mul, Matrix.smul_vecMul,
    smul_dotProduct, smul_eq_mul]
private theorem gm_cylinder_measure_split {u : Fin 2 → ℝ} {c0 c1 : ℝ} (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1)
    (hu0 : u ᵥ* letterMatrixReal goldenMeanAutomaton 0 = c0 • initialVec goldenMeanAutomaton)
    (hu10 : (u ᵥ* letterMatrixReal goldenMeanAutomaton 1) ᵥ*
        letterMatrixReal goldenMeanAutomaton 0 = c1 • initialVec goldenMeanAutomaton)
    (hu1 : (u ᵥ* letterMatrixReal goldenMeanAutomaton 1) ⬝ᵥ gmRightVec = c1) (a : ℤ) (w' : List ℤ) :
    ENNReal.ofReal (Real.goldenRatio⁻¹ ^ (a :: w').length *
        ((u ᵥ* wordMatrixReal goldenMeanAutomaton (a :: w')) ⬝ᵥ gmRightVec)) =
      ENNReal.ofReal c0 * initialMeasure goldenMeanAutomaton
          (gmPrep0 ⁻¹' initialCylinder goldenMeanAutomaton (a :: w')) +
        ENNReal.ofReal (Real.goldenRatio⁻¹ * c1) * initialMeasure goldenMeanAutomaton
          (gmPrep10 ⁻¹' initialCylinder goldenMeanAutomaton (a :: w')) := by
  let A := goldenMeanAutomaton; have _ := isProbabilityMeasure_initialMeasure A
    isPrimitive_goldenMeanAutomaton.isIrreducible ⟨0, by simp [A]⟩
  have hM11 : letterMatrixReal A 1 * letterMatrixReal A 1 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, letterMatrix_gm1_apply, A]
  have hna : ∀ c : ℤ, c ≠ 0 → c ≠ 1 → c ∉ A.alphabet := fun c _ _ hc ↦ by simp [A] at hc; omega
  rcases (by omega : a = 0 ∨ a = 1 ∨ (a ≠ 0 ∧ a ≠ 1)) with rfl | rfl | ⟨ha0, ha1⟩
  · rw [preimage_gmPrep0_cons, ite_eq_left_iff.mpr (absurd rfl), preimage_gmPrep10_ne
      (Or.inl (by norm_num)), measure_empty, mul_zero, add_zero, gm_initialCylinder_val w',
      ← ENNReal.ofReal_mul hc0, List.length_cons, pow_succ', wordMatrixReal_cons,
      ← Matrix.vecMul_vecMul, hu0]
    simp only [Matrix.smul_vecMul, smul_dotProduct, smul_eq_mul]; congr 1; ring
  · rw [preimage_gmPrep0_cons, ite_eq_right_iff.mpr fun h ↦ absurd h one_ne_zero, measure_empty,
      mul_zero, zero_add]; cases w' with
    | nil => rw [show gmPrep10 ⁻¹' initialCylinder A [1] = Set.univ by ext y; simp [gmPrep10],
        measure_univ, mul_one, List.length_singleton, pow_one, wordMatrixReal_singleton, hu1]
    | cons b w'' =>
      by_cases hb0 : b = 0
      · subst hb0; rw [preimage_gmPrep10_cons, gm_initialCylinder_val w'', ← ENNReal.ofReal_mul
          (mul_nonneg (inv_nonneg.mpr Real.goldenRatio_pos.le) hc1), List.length_cons,
          List.length_cons, pow_succ', pow_succ', wordMatrixReal_cons, wordMatrixReal_cons,
          ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, hu10]
        simp only [Matrix.smul_vecMul, smul_dotProduct, smul_eq_mul]; congr 1; ring
      rw [preimage_gmPrep10_ne (Or.inr ⟨b, w'', rfl, hb0⟩), measure_empty, mul_zero]
      by_cases hb1 : b = 1
      · subst hb1; rw [wordMatrixReal_cons, wordMatrixReal_cons, ← Matrix.mul_assoc, hM11]; simp
      · rw [wordMatrixReal_eq_zero_of_exists_not_mem_alphabet A ⟨b, by simp, hna b hb0 hb1⟩]; simp
  · rw [preimage_gmPrep0_cons, ite_eq_right_iff.mpr fun h ↦ absurd h ha0, preimage_gmPrep10_ne
      (Or.inl ha1), wordMatrixReal_eq_zero_of_exists_not_mem_alphabet A ⟨a, by simp, hna a ha0 ha1⟩]
    simp
private theorem gm_initialMeasure_eq :
    initialMeasure goldenMeanAutomaton =
      ENNReal.ofReal Real.goldenRatio⁻¹ • (initialMeasure goldenMeanAutomaton).map gmPrep0 +
        ENNReal.ofReal (Real.goldenRatio⁻¹ ^ 2) •
          (initialMeasure goldenMeanAutomaton).map gmPrep10 := by
  let A := goldenMeanAutomaton; let φ := Real.goldenRatio; have hφ0 := Real.goldenRatio_pos
  have _ := isProbabilityMeasure_initialMeasure A isPrimitive_goldenMeanAutomaton.isIrreducible
    ⟨0, by simp [A]⟩
  have huniv : initialMeasure A Set.univ = (ENNReal.ofReal φ⁻¹ • (initialMeasure A).map gmPrep0 +
      ENNReal.ofReal (φ⁻¹ ^ 2) • (initialMeasure A).map gmPrep10) Set.univ := by
    simp only [add_apply, smul_apply, smul_eq_mul, Set.preimage_univ, measure_univ, mul_one,
      Measure.map_apply continuous_gmPrep0.measurable MeasurableSet.univ,
      Measure.map_apply continuous_gmPrep10.measurable MeasurableSet.univ]
    rw [← ENNReal.ofReal_add (inv_nonneg.mpr hφ0.le) (sq_nonneg _), show φ⁻¹ + φ⁻¹ ^ 2 =
      (φ + 1) / φ ^ 2 by field_simp, ← Real.goldenRatio_sq, div_self (sq_pos_of_pos hφ0).ne',
      ENNReal.ofReal_one]
  refine ext_of_generate_finite (Set.range (initialCylinder A))
    (borel_eq_generateFrom_range_initialCylinder A) (isPiSystem_range_initialCylinder A)
    (fun s ⟨w, hw⟩ ↦ ?_) huniv
  cases w with | nil => rw [← hw, initialCylinder_nil]; exact huniv | cons a w' =>
    rw [← hw, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.map_apply continuous_gmPrep0.measurable (measurableSet_initialCylinder A _),
      Measure.map_apply continuous_gmPrep10.measurable (measurableSet_initialCylinder A _)]
    have h0 : initialVec A ᵥ* letterMatrixReal A 0 = initialVec A := by ext j; fin_cases j <;>
      simp [Matrix.vecMul, dotProduct, initialVec_apply, letterMatrix_gm0_apply, A]
    have h10 : (initialVec A ᵥ* letterMatrixReal A 1) ᵥ* letterMatrixReal A 0 = initialVec A := by
      ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, initialVec_apply,
        letterMatrix_gm0_apply, letterMatrix_gm1_apply, A]
    have h1 : (initialVec A ᵥ* letterMatrixReal A 1) ⬝ᵥ gmRightVec = 1 := by simp [Matrix.vecMul,
      dotProduct, Fin.sum_univ_two, initialVec_apply, letterMatrix_gm1_apply, gmRightVec, A]
    rw [gm_initialCylinder_val, gm_cylinder_measure_split (inv_nonneg.mpr hφ0.le)
      (inv_nonneg.mpr hφ0.le) (by rw [Matrix.smul_vecMul, h0]) (by rw [Matrix.smul_vecMul,
      Matrix.smul_vecMul, h10]) (by rw [Matrix.smul_vecMul, smul_dotProduct, smul_eq_mul, h1,
      mul_one]), ← pow_two]
private theorem gm_parryMeasure_eq :
    parryMeasure goldenMeanAutomaton =
      ENNReal.ofReal (Real.goldenRatio ^ 2 / (Real.goldenRatio ^ 2 + 1)) •
          (initialMeasure goldenMeanAutomaton).map (inclInitial goldenMeanAutomaton ∘ gmPrep0) +
        ENNReal.ofReal ((Real.goldenRatio ^ 2 + 1)⁻¹) • (initialMeasure goldenMeanAutomaton).map
          (inclInitial goldenMeanAutomaton ∘ gmPrep10) := by
  let A := goldenMeanAutomaton; let φ := Real.goldenRatio
  have hirr := isPrimitive_goldenMeanAutomaton.isIrreducible
  have _ := isProbabilityMeasure_parryMeasure A hirr
  have _ := isProbabilityMeasure_initialMeasure A hirr ⟨0, by simp [A]⟩
  have hm0 := (measurable_inclInitial A).comp continuous_gmPrep0.measurable
  have hm10 := (measurable_inclInitial A).comp continuous_gmPrep10.measurable
  have huniv : parryMeasure A Set.univ = (ENNReal.ofReal (φ ^ 2 / (φ ^ 2 + 1)) •
      (initialMeasure A).map (inclInitial A ∘ gmPrep0) + ENNReal.ofReal ((φ ^ 2 + 1)⁻¹) •
        (initialMeasure A).map (inclInitial A ∘ gmPrep10)) Set.univ := by
    simp only [add_apply, smul_apply, smul_eq_mul, Measure.map_apply hm0 MeasurableSet.univ,
      Measure.map_apply hm10 MeasurableSet.univ, Set.preimage_univ, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), show φ ^ 2 / (φ ^ 2 + 1) +
      (φ ^ 2 + 1)⁻¹ = 1 by rw [← one_div, ← add_div, div_self (by positivity)], ENNReal.ofReal_one]
  refine ext_of_generate_finite (Set.range (oneSidedCylinder A))
    (borel_eq_generateFrom_range_oneSidedCylinder A) (isPiSystem_range_oneSidedCylinder A)
    (fun s ⟨w, hw⟩ ↦ ?_) huniv
  cases w with | nil => rw [← hw, oneSidedCylinder_nil]; exact huniv | cons a w' =>
    rw [← hw, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, Measure.map_apply hm0
      (measurableSet_oneSidedCylinder A _), Measure.map_apply hm10 (measurableSet_oneSidedCylinder
      A _), Set.preimage_comp, Set.preimage_comp, preimage_inclInitial_oneSidedCylinder]
    have hl0 : gmLeftVec ᵥ* letterMatrixReal A 0 = (φ ^ 2 / (φ ^ 2 + 1)) • initialVec A := by
      ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, gmLeftVec,
        initialVec_apply, letterMatrix_gm0_apply, A, φ, -one_div, ← add_div]
    have hl10 : (gmLeftVec ᵥ* letterMatrixReal A 1) ᵥ* letterMatrixReal A 0 =
        (φ / (φ ^ 2 + 1)) • initialVec A := by
      dsimp only [φ]; ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two,
        gmLeftVec, initialVec_apply, letterMatrix_gm0_apply, letterMatrix_gm1_apply, A]
    have h1 : (gmLeftVec ᵥ* letterMatrixReal A 1) ⬝ᵥ gmRightVec = φ / (φ ^ 2 + 1) := by
      dsimp only [φ]; simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, gmLeftVec,
        letterMatrix_gm1_apply, gmRightVec, A]
    rw [parryMeasure_oneSidedCylinder A hirr, perronEigenvalue_goldenMeanAutomaton,
      ← vecMul_dotProduct_eq_of_perron_pair A hirr gmRightVec_pos mulVec_gmRightVec
        vecMul_gmLeftVec gmLeftVec_dotProduct_gmRightVec, gm_cylinder_measure_split
        (by positivity) (by positivity) hl0 hl10 h1, show φ⁻¹ * (φ / (φ ^ 2 + 1)) = (φ ^ 2 + 1)⁻¹
          by field_simp [Real.goldenRatio_pos.ne']; exact div_self Real.goldenRatio_pos.ne']
private theorem phiInitial_gmPrep0 (y : initialShift goldenMeanAutomaton) :
    phiInitial goldenMeanAutomaton Real.goldenRatio (gmPrep0 y) =
      Real.goldenRatio⁻¹ * phiInitial goldenMeanAutomaton Real.goldenRatio y := by
  rw [phiInitial_def, phiInitial_def, tsum_div_pow_shift
    (summable_phiInitial _ Real.one_lt_goldenRatio _) fun _ ↦ rfl]; simp [gmPrep0]
private theorem phiInitial_gmPrep10 (y : initialShift goldenMeanAutomaton) :
    phiInitial goldenMeanAutomaton Real.goldenRatio (gmPrep10 y) = Real.goldenRatio⁻¹ +
      Real.goldenRatio⁻¹ ^ 2 * phiInitial goldenMeanAutomaton Real.goldenRatio y := by
  rw [phiInitial_def, tsum_div_pow_shift (f := (gmPrep0 y).1)
    (summable_phiInitial _ Real.one_lt_goldenRatio _) fun | 0 => rfl | _ + 1 => rfl,
    ← phiInitial_def, phiInitial_gmPrep0]; simp [gmPrep10]; ring
private theorem gm_map_phi_eq {α : Type*} [MeasurableSpace α] (c0 c1 : ℝ)
    (ι : initialShift goldenMeanAutomaton → α) (hι : Measurable ι)
    (φp : α → ℝ) (hφp : Measurable φp)
    (h0 : ∀ y, φp (ι (gmPrep0 y)) = Real.goldenRatio⁻¹ * phiInitial goldenMeanAutomaton
      Real.goldenRatio y) (h10 : ∀ y, φp (ι (gmPrep10 y)) = Real.goldenRatio⁻¹ +
      Real.goldenRatio⁻¹ ^ 2 * phiInitial goldenMeanAutomaton Real.goldenRatio y) :
    (ENNReal.ofReal c0 • (initialMeasure goldenMeanAutomaton).map (ι ∘ gmPrep0) +
      ENNReal.ofReal c1 • (initialMeasure goldenMeanAutomaton).map (ι ∘ gmPrep10)).map φp =
        ENNReal.ofReal c0 • (initialErdosMeasure goldenMeanAutomaton Real.goldenRatio).map
            (fun x ↦ Real.goldenRatio⁻¹ * x) + ENNReal.ofReal c1 •
          (initialErdosMeasure goldenMeanAutomaton Real.goldenRatio).map
            (fun x ↦ Real.goldenRatio⁻¹ + Real.goldenRatio⁻¹ ^ 2 * x) := by
  have hmI := measurable_phiInitial goldenMeanAutomaton Real.one_lt_goldenRatio
  rw [Measure.map_add _ _ hφp, Measure.map_smul _ hφp.aemeasurable,
    Measure.map_smul _ hφp.aemeasurable, initialErdosMeasure_def, Measure.map_map hφp (hι.comp
      continuous_gmPrep0.measurable), Measure.map_map hφp (hι.comp continuous_gmPrep10.measurable),
    Measure.map_map (by fun_prop) hmI, Measure.map_map (by fun_prop) hmI]
  congr 2 <;> [congr 1; congr 1] <;> ext y <;> [exact h0 y; exact h10 y]
private theorem gm_eval_Iic (c0 c1 : ℝ) (μ : Measure ℝ) (t : ℝ) :
    (ENNReal.ofReal c0 • μ.map (fun x : ℝ ↦ Real.goldenRatio⁻¹ * x) + ENNReal.ofReal c1 •
        μ.map (fun x : ℝ ↦ Real.goldenRatio⁻¹ + Real.goldenRatio⁻¹ ^ 2 * x)) (Set.Iic t) =
      ENNReal.ofReal c0 * μ (Set.Iic (Real.goldenRatio * t)) +
        ENNReal.ofReal c1 * μ (Set.Iic (Real.goldenRatio ^ 2 * (t - Real.goldenRatio⁻¹))) := by
  have hinv0 := inv_pos.mpr Real.goldenRatio_pos
  rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, Measure.map_apply (by fun_prop)
      measurableSet_Iic, Measure.map_apply (by fun_prop) measurableSet_Iic,
    show (fun x : ℝ ↦ Real.goldenRatio⁻¹ * x) ⁻¹' Set.Iic t = Set.Iic (Real.goldenRatio * t) by
      simpa only [zero_add, sub_zero, div_inv_eq_mul, mul_comm] using preimage_affine_Iic hinv0 0 t,
    show (fun x : ℝ ↦ Real.goldenRatio⁻¹ + Real.goldenRatio⁻¹ ^ 2 * x) ⁻¹' Set.Iic t =
        Set.Iic (Real.goldenRatio ^ 2 * (t - Real.goldenRatio⁻¹)) by
      rw [preimage_affine_Iic (pow_pos hinv0 2), inv_pow, div_inv_eq_mul, mul_comm]]

/-- For `goldenMeanAutomaton` and `β = Real.goldenRatio`, `initialErdosMeasure` equals Lebesgue
measure restricted to `[0, 1]`. -/
theorem initialErdosMeasure_goldenMeanAutomaton_eq_volume_restrict :
    initialErdosMeasure goldenMeanAutomaton Real.goldenRatio =
      (volume : Measure ℝ).restrict (Set.Icc 0 1) := by
  let A := goldenMeanAutomaton; let φ := Real.goldenRatio
  have hirr := isPrimitive_goldenMeanAutomaton.isIrreducible
  have hφ0 := Real.goldenRatio_pos; have hφ1 := Real.one_lt_goldenRatio
  have _ := isProbabilityMeasure_initialMeasure A hirr ⟨0, by simp [A]⟩
  have _ := isProbabilityMeasure_initialErdosMeasure A hirr ⟨0, by simp [A]⟩ hφ1
  have hmφ := measurable_phiInitial A hφ1
  have hmap_eq : initialErdosMeasure A φ = ENNReal.ofReal φ⁻¹ • (initialErdosMeasure A φ).map
      (fun x ↦ φ⁻¹ * x) + ENNReal.ofReal (φ⁻¹ ^ 2) • (initialErdosMeasure A φ).map
        (fun x ↦ φ⁻¹ + φ⁻¹ ^ 2 * x) := by
    nth_rw 1 [initialErdosMeasure_def, gm_initialMeasure_eq]
    exact gm_map_phi_eq _ _ id measurable_id (phiInitial A φ) hmφ
      phiInitial_gmPrep0 phiInitial_gmPrep10
  let F : ℝ → ℝ := fun t ↦ (initialErdosMeasure A φ).real (Set.Iic t)
  let G : ℝ → ℝ := fun t ↦ max 0 (min t 1)
  have hF_rec (t : ℝ) : F t = φ⁻¹ * F (φ * t) + φ⁻¹ ^ 2 * F (φ ^ 2 * (t - φ⁻¹)) := by
    have hto := congrArg ENNReal.toReal ((congrArg (fun μ : Measure ℝ ↦ μ (Set.Iic t))
      hmap_eq).trans (gm_eval_Iic φ⁻¹ (φ⁻¹ ^ 2) (initialErdosMeasure A φ) t))
    rwa [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)), ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hφ0.le),
      ENNReal.toReal_ofReal (sq_nonneg _)] at hto
  have hG_bounds : ∀ t, 0 ≤ G t ∧ G t ≤ 1 := fun _ ↦ ⟨le_max_left _ _, max_le zero_le_one
    (min_le_right _ _)⟩
  have hmem (y : initialShift A) : phiInitial A φ y ∈ Set.Icc 0 1 := by
    rw [← phiPlus_inclInitial]; exact phiPlus_goldenMeanAutomaton_mem_Icc (inclInitial A y)
  have hF0 {s : ℝ} (hs : s < 0) : F s = 0 := (congrArg (fun μ : Measure ℝ ↦ μ.real (Set.Iic s))
    (initialErdosMeasure_def A φ)).trans (map_measureReal_Iic_eq_zero hmφ (fun y ↦ (hmem y).1) hs)
  have hF1 {s : ℝ} (hs : 1 ≤ s) : F s = 1 := (congrArg (fun μ : Measure ℝ ↦ μ.real (Set.Iic s))
    (initialErdosMeasure_def A φ)).trans (map_measureReal_Iic_eq_one hmφ (fun y ↦ (hmem y).2) hs)
  have hbdd := bddAbove_abs_sub_unit (measureReal_Iic_bounds (initialErdosMeasure A φ)) hG_bounds
  refine measure_eq_of_Iic_contraction (r := φ⁻¹) hG_bounds (fun t ↦ by
    rw [volume_restrict_Icc_Iic, sub_zero]) (inv_nonneg.mpr hφ0.le) (inv_lt_one_of_one_lt₀ hφ1)
    fun t ↦ ?_; change |F t - G t| ≤ φ⁻¹ * ⨆ s : ℝ, |F s - G s|
  dsimp only [G]; rw [hF_rec t, gm_cdf_rec hφ1 Real.goldenRatio_sq t]; by_cases ht : t < φ⁻¹
  · have hs2 : φ ^ 2 * (t - φ⁻¹) < 0 := mul_neg_of_pos_of_neg (sq_pos_of_pos hφ0) (sub_neg.mpr ht)
    rw [hF0 hs2, clamp_le hs2.le, mul_zero, add_zero, add_zero, ← mul_sub, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr hφ0.le)]
    exact mul_le_mul_of_nonneg_left (le_ciSup hbdd (φ * t)) (inv_nonneg.mpr hφ0.le)
  · push Not at ht; have hs1 : 1 ≤ φ * t := by nlinarith [mul_inv_cancel₀ hφ0.ne']
    rw [hF1 hs1, clamp_ge zero_le_one hs1, show (φ⁻¹ * 1 + φ⁻¹ ^ 2 * F (φ ^ 2 * (t - φ⁻¹))) -
      (φ⁻¹ * 1 + φ⁻¹ ^ 2 * max 0 (min (φ ^ 2 * (t - φ⁻¹)) 1)) =
        φ⁻¹ ^ 2 * (F (φ ^ 2 * (t - φ⁻¹)) - G (φ ^ 2 * (t - φ⁻¹))) by ring,
      abs_mul, abs_of_nonneg (sq_nonneg _)]
    have hsq_le : φ⁻¹ ^ 2 ≤ φ⁻¹ := by nlinarith [inv_nonneg.mpr hφ0.le, inv_lt_one_of_one_lt₀ hφ1]
    exact (mul_le_mul_of_nonneg_left (le_ciSup hbdd _) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hsq_le (le_trans (abs_nonneg _) (le_ciSup hbdd 0)))

/-- For `goldenMeanAutomaton` with initial state `{0}` and `β = Real.goldenRatio`,
`erdosMeasure goldenMeanAutomaton Real.goldenRatio` has density `φ^3 / (φ^2 + 1)` on `[0, φ⁻¹]`
and `φ^2 / (φ^2 + 1)` on `(φ⁻¹, 1]` relative to `volume.restrict (Set.Icc 0 1)`. -/
theorem erdosMeasure_goldenMeanAutomaton_eq_withDensity :
    erdosMeasure goldenMeanAutomaton Real.goldenRatio =
      ((volume : Measure ℝ).restrict (Set.Icc 0 1)).withDensity
        (fun x ↦ ENNReal.ofReal (if x ≤ Real.goldenRatio⁻¹ then
          Real.goldenRatio ^ 3 / (Real.goldenRatio ^ 2 + 1)
          else Real.goldenRatio ^ 2 / (Real.goldenRatio ^ 2 + 1))) := by
  let A := goldenMeanAutomaton; let φ := Real.goldenRatio
  have hφ0 := Real.goldenRatio_pos; have hφ1 := Real.one_lt_goldenRatio
  have _ := isProbabilityMeasure_erdosMeasure A isPrimitive_goldenMeanAutomaton.isIrreducible hφ1
  have hmφ := measurable_phiPlus A hφ1
  have hmap_eq : erdosMeasure A φ = ENNReal.ofReal (φ ^ 2 / (φ ^ 2 + 1)) •
      ((volume : Measure ℝ).restrict (Set.Icc 0 1)).map (fun x ↦ φ⁻¹ * x) + ENNReal.ofReal
      ((φ ^ 2 + 1)⁻¹) • ((volume : Measure ℝ).restrict (Set.Icc 0 1)).map
        (fun x ↦ φ⁻¹ + φ⁻¹ ^ 2 * x) := by
    rw [erdosMeasure_def, gm_parryMeasure_eq, gm_map_phi_eq _ _ (inclInitial A)
      (measurable_inclInitial A) (phiPlus A φ) hmφ (fun y ↦ (phiPlus_inclInitial A φ _).trans
      (phiInitial_gmPrep0 y)) (fun y ↦ (phiPlus_inclInitial A φ _).trans (phiInitial_gmPrep10 y)),
      initialErdosMeasure_goldenMeanAutomaton_eq_volume_restrict]
  refine Measure.ext_of_Iic _ _ fun t ↦ ?_; have hinv1 := inv_lt_one_of_one_lt₀ hφ1
  have hlhs : erdosMeasure A φ (Set.Iic t) = ENNReal.ofReal (φ ^ 2 / (φ ^ 2 + 1) * max 0
      (min (φ * t) 1) + (φ ^ 2 + 1)⁻¹ * max 0 (min (φ ^ 2 * (t - φ⁻¹)) 1)) := by
    rw [congrArg (fun μ : Measure ℝ ↦ μ (Set.Iic t)) hmap_eq, gm_eval_Iic, volume_restrict_Icc_Iic,
      volume_restrict_Icc_Iic, sub_zero, sub_zero, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (mul_nonneg (by positivity)
      (le_max_left _ _)) (mul_nonneg (by positivity) (le_max_left _ _))]
  have h1 : (∫⁻ x in Set.Iic t ∩ Set.Icc 0 φ⁻¹, ENNReal.ofReal (if x ≤ φ⁻¹ then
      φ ^ 3 / (φ ^ 2 + 1) else φ ^ 2 / (φ ^ 2 + 1)) ∂volume) =
      ENNReal.ofReal (φ ^ 3 / (φ ^ 2 + 1)) * ENNReal.ofReal (max 0 (min t φ⁻¹)) := by
    rw [setLIntegral_congr_fun (measurableSet_Iic.inter measurableSet_Icc) (fun _ hx ↦ congrArg
      ENNReal.ofReal (ite_eq_left_iff.mpr fun h ↦ absurd hx.2.2 h)), setLIntegral_const,
      ← Measure.restrict_apply measurableSet_Iic, volume_restrict_Icc_Iic, sub_zero]
  have h2 : (∫⁻ x in Set.Iic t ∩ Set.Ioc φ⁻¹ 1, ENNReal.ofReal (if x ≤ φ⁻¹ then
      φ ^ 3 / (φ ^ 2 + 1) else φ ^ 2 / (φ ^ 2 + 1)) ∂volume) =
      ENNReal.ofReal (φ ^ 2 / (φ ^ 2 + 1)) * ENNReal.ofReal (max 0 (min t 1 - φ⁻¹)) := by
    rw [setLIntegral_congr_fun (measurableSet_Iic.inter measurableSet_Ioc) (fun _ hx ↦ congrArg
      ENNReal.ofReal (ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hx.2.1))),
      setLIntegral_const, show Set.Iic t ∩ Set.Ioc φ⁻¹ 1 = Set.Ioc φ⁻¹ (min t 1) from
        (by ext x; simp [le_min_iff]; tauto), Real.volume_Ioc]
    by_cases h : min t 1 ≤ φ⁻¹ <;> simp [h]
  rw [hlhs, withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    show Set.Iic t ∩ Set.Icc 0 1 = (Set.Iic t ∩ Set.Icc 0 φ⁻¹) ∪ (Set.Iic t ∩ Set.Ioc φ⁻¹ 1) by
      rw [← Set.inter_union_distrib_left, Set.Icc_union_Ioc_eq_Icc (inv_nonneg.mpr hφ0.le)
        hinv1.le], lintegral_union (A := Set.Iic t ∩ Set.Icc 0 φ⁻¹)
      (measurableSet_Iic.inter measurableSet_Ioc)
      (Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_le_of_gt hx2.2.1 hx1.2.2), h1, h2,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add
      (mul_nonneg (by positivity) (le_max_left _ _)) (mul_nonneg (by positivity)
        (le_max_left _ _)), gm_density_cdf_eq hφ1 Real.goldenRatio_sq t]

/-- For `goldenMeanAutomaton` and `β = Real.goldenRatio`, `erdosMeasure` is absolutely continuous
with respect to Lebesgue measure on `ℝ`. -/
theorem absolutelyContinuous_erdosMeasure_goldenMeanAutomaton :
    erdosMeasure goldenMeanAutomaton Real.goldenRatio ≪ (volume : Measure ℝ) := by
  rw [erdosMeasure_goldenMeanAutomaton_eq_withDensity]
  exact (withDensity_absolutelyContinuous _ _).trans
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)

/-- For `goldenMeanAutomaton` and `β = Real.goldenRatio`, `torusMeasure = volume`. -/
theorem torusMeasure_goldenMeanAutomaton_eq_volume :
    torusMeasure goldenMeanAutomaton TauCeti.isPisot_goldenRatio =
      (volume : Measure (UnitAddTorus (Fin (pisotDegree Real.goldenRatio)))) :=
  (torusMeasure_eq_volume_iff_absolutelyContinuous_erdosMeasure goldenMeanAutomaton
    isPrimitive_goldenMeanAutomaton.isIrreducible TauCeti.isPisot_goldenRatio).mpr
    absolutelyContinuous_erdosMeasure_goldenMeanAutomaton

/-- `erdosMeasure goldenMeanAutomaton Real.goldenRatio` is not equal to Lebesgue measure
restricted to `[0, 1]`. -/
theorem erdosMeasure_goldenMeanAutomaton_ne_volume_restrict :
    erdosMeasure goldenMeanAutomaton Real.goldenRatio ≠
      (volume : Measure ℝ).restrict (Set.Icc 0 1) := by
  intro heq; let φ := Real.goldenRatio; have hφ0 := Real.goldenRatio_pos
  have hinv0 := inv_pos.mpr hφ0; have hval := congrArg (fun μ : Measure ℝ ↦ μ (Set.Icc 0 φ⁻¹)) heq
  rw [erdosMeasure_goldenMeanAutomaton_eq_withDensity, withDensity_apply _ measurableSet_Icc,
    Measure.restrict_restrict measurableSet_Icc, Measure.restrict_apply measurableSet_Icc,
    Set.inter_eq_left.mpr (Set.Icc_subset_Icc_right (inv_lt_one_of_one_lt₀
      Real.one_lt_goldenRatio).le), setLIntegral_congr_fun measurableSet_Icc (fun _ hx ↦ congrArg
      ENNReal.ofReal (ite_eq_left_iff.mpr fun h ↦ absurd hx.2 h)), setLIntegral_const,
    Real.volume_Icc, sub_zero, ← ENNReal.ofReal_mul (by positivity),
    show φ ^ 3 / (φ ^ 2 + 1) * φ⁻¹ = φ ^ 2 / (φ ^ 2 + 1) by field_simp [hφ0.ne']] at hval
  have hlt : φ⁻¹ < φ ^ 2 / (φ ^ 2 + 1) := (lt_div_iff₀ (by positivity)).mpr (by
    have := mul_lt_mul_of_pos_left (by nlinarith [Real.goldenRatio_sq] : φ ^ 2 + 1 < φ ^ 2 * φ)
      hinv0; rwa [show φ⁻¹ * (φ ^ 2 * φ) = φ ^ 2 by field_simp [hφ0.ne']] at this)
  exact ((ENNReal.ofReal_lt_ofReal_iff (lt_trans hinv0 hlt)).mpr hlt).ne' hval

end GoldenMean

/-! ### 5. Four-digit base-`2` full shift -/

section FourDigit

/-- The four-digit full-shift automaton on alphabet `{0, 1, 2, 3}`. -/
def fourDigitAutomaton : LabeledAutomaton ({0, 1, 2, 3} : Finset ℤ) :=
  fullShiftAutomaton {0, 1, 2, 3}

/-- Definitional unfolding of `fourDigitAutomaton`. -/
theorem fourDigitAutomaton_def : fourDigitAutomaton = fullShiftAutomaton {0, 1, 2, 3} := by rfl

/-- Piecewise-linear tent density supported on `[0, 3]`. -/
noncomputable def fourDigitDensity (x : ℝ) : ℝ :=
  if 0 ≤ x ∧ x ≤ 1 then x / 2 else if 1 < x ∧ x ≤ 2 then 1 / 2
  else if 2 < x ∧ x ≤ 3 then (3 - x) / 2 else 0

/-- Definitional unfolding of `fourDigitDensity`. -/
theorem fourDigitDensity_def (x : ℝ) :
    fourDigitDensity x =
      if 0 ≤ x ∧ x ≤ 1 then x / 2 else if 1 < x ∧ x ≤ 2 then 1 / 2
      else if 2 < x ∧ x ≤ 3 then (3 - x) / 2 else 0 := by rfl

private theorem intervalIntegral_id (a b : ℝ) : ∫ x in a..b, x = (b ^ 2 - a ^ 2) / 2 := by
  have h := intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x) (a + b) (a := a) (b := b)
  rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable a b)
    ((by fun_prop : Continuous fun x : ℝ ↦ x).intervalIntegrable a b)] at h
  simp only [add_sub_cancel_right, add_sub_cancel_left, intervalIntegral.integral_const,
    smul_eq_mul] at h; linarith
private noncomputable def fourDigitCDF (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t ≤ 1 then t ^ 2 / 4 else if t ≤ 2 then (2 * t - 1) / 4
  else if t ≤ 3 then 1 - (3 - t) ^ 2 / 4 else 1
private theorem fourDigitCDF_le0 {t : ℝ} (ht : t ≤ 0) : fourDigitCDF t = 0 :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h
private theorem fourDigitCDF_01 {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    fourDigitCDF t = t ^ 2 / 4 := by dsimp only [fourDigitCDF]; split_ifs <;> nlinarith
private theorem fourDigitCDF_12 {t : ℝ} (h1 : 1 ≤ t) (h2 : t ≤ 2) :
    fourDigitCDF t = (2 * t - 1) / 4 := by dsimp only [fourDigitCDF]; split_ifs <;> nlinarith
private theorem fourDigitCDF_23 {t : ℝ} (h2 : 2 ≤ t) (h3 : t ≤ 3) :
    fourDigitCDF t = 1 - (3 - t) ^ 2 / 4 := by dsimp only [fourDigitCDF]; split_ifs <;> nlinarith
private theorem fourDigitCDF_ge3 {t : ℝ} (ht : 3 ≤ t) : fourDigitCDF t = 1 := by
  dsimp only [fourDigitCDF]; split_ifs <;> nlinarith
private theorem fourDigitCDF_bounds (t : ℝ) : 0 ≤ fourDigitCDF t ∧ fourDigitCDF t ≤ 1 := by
  dsimp only [fourDigitCDF]; split_ifs <;> constructor <;> nlinarith
private theorem fourDigitCDF_symm (t : ℝ) : fourDigitCDF (3 - t) = 1 - fourDigitCDF t := by
  dsimp only [fourDigitCDF]; split_ifs <;> nlinarith
private theorem fourDigitCDF_rec (t : ℝ) : fourDigitCDF t = 4⁻¹ * (fourDigitCDF (2 * t) +
    fourDigitCDF (2 * t - 1) + fourDigitCDF (2 * t - 2) + fourDigitCDF (2 * t - 3)) := by
  suffices h : ∀ s ≤ (3 / 2 : ℝ), fourDigitCDF s = 4⁻¹ * (fourDigitCDF (2 * s) +
      fourDigitCDF (2 * s - 1) + fourDigitCDF (2 * s - 2) + fourDigitCDF (2 * s - 3)) by
    rcases le_or_gt t (3 / 2) with ht | ht; · exact h t ht
    have hs := h (3 - t) (by linarith)
    rw [show 2 * (3 - t) - 3 = 3 - 2 * t by ring, show 2 * (3 - t) - 2 = 3 - (2 * t - 1) by ring,
      show 2 * (3 - t) - 1 = 3 - (2 * t - 2) by ring, show 2 * (3 - t) = 3 - (2 * t - 3) by ring]
      at hs
    simp_rw [fourDigitCDF_symm] at hs; linarith
  have z := @fourDigitCDF_le0; have o := @fourDigitCDF_01; have u := @fourDigitCDF_12
  intro s hs; rcases le_or_gt s 0 with h0 | h0
  · rw [z h0, z (by linarith), z (by linarith), z (by linarith), z (by linarith)]; ring
  rcases le_or_gt s (1 / 2) with h1 | h1
  · rw [o h0.le (by linarith), o (by linarith) (by linarith), z (by linarith), z (by linarith),
      z (by linarith)]; ring
  rcases le_or_gt s 1 with h1' | h1'
  · rw [o h0.le h1', u (by linarith) (by linarith), o (by linarith) (by linarith), z (by linarith),
      z (by linarith)]; ring
  rw [u h1'.le (hs.trans (by norm_num)), fourDigitCDF_23 (by linarith) (by linarith),
    u (by linarith) (by linarith), o (by linarith) (by linarith), z (by linarith)]; ring
private theorem lintegral_Iic_split {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ≥0∞) :
    ∫⁻ x in Set.Iic b, f x ∂volume =
      (∫⁻ x in Set.Iic a, f x ∂volume) + ∫⁻ x in Set.Ioc a b, f x ∂volume := by
  rw [← Set.Iic_union_Ioc_eq_Iic hab, lintegral_union measurableSet_Ioc
    (Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h2.1 h1)]
private theorem lintegral_Ioc_ofReal_eq {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Ioc a b, f x = g x) (hg : Continuous g) (hnn : ∀ x ∈ Set.Ioc a b, 0 ≤ g x) :
    ∫⁻ x in Set.Ioc a b, ENNReal.ofReal (f x) ∂volume = ENNReal.ofReal (∫ x in a..b, g x) := by
  rw [setLIntegral_congr_fun measurableSet_Ioc fun x hx ↦ congrArg ENNReal.ofReal (hf x hx),
    ← ofReal_integral_eq_lintegral_ofReal hg.integrableOn_Ioc
      (ae_restrict_of_forall_mem measurableSet_Ioc hnn), ← intervalIntegral.integral_of_le hab]
private theorem withDensity_fourDigitDensity_Iic (t : ℝ) :
    ((volume : Measure ℝ).withDensity (fun x ↦ ENNReal.ofReal (fourDigitDensity x))) (Set.Iic t) =
      ENNReal.ofReal (fourDigitCDF t) := by
  rw [withDensity_apply _ measurableSet_Iic]
  have hz (x : ℝ) (hx : x ≤ 0 ∨ 3 < x) : fourDigitDensity x = 0 := by
    dsimp only [fourDigitDensity]; split_ifs <;> rcases hx with h | h <;> linarith
  have hle0 (s : ℝ) (hs : s ≤ 0) : ∫⁻ x in Set.Iic s, ENNReal.ofReal (fourDigitDensity x)
      ∂volume = 0 := by simp [setLIntegral_congr_fun measurableSet_Iic fun x hx ↦
    congrArg ENNReal.ofReal (hz x (Or.inl (hx.trans hs)))]
  have h01 {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
      ∫⁻ x in Set.Ioc 0 b, ENNReal.ofReal (fourDigitDensity x) ∂volume =
        ENNReal.ofReal (b ^ 2 / 4) := by
    rw [lintegral_Ioc_ofReal_eq hb0 (fun x hx ↦ by rw [fourDigitDensity_def,
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨hx.1.le, hx.2.trans hb1⟩ h]) (by fun_prop)
      (fun _ hx ↦ div_nonneg hx.1.le zero_le_two), intervalIntegral.integral_div,
      intervalIntegral_id]; congr 1; ring
  have h12 {b : ℝ} (hb2 : b ≤ 2) : ∫⁻ x in Set.Ioc 1 b, ENNReal.ofReal (fourDigitDensity x)
      ∂volume = ENNReal.ofReal ((b - 1) / 2) := by
    rw [setLIntegral_congr_fun measurableSet_Ioc fun x hx ↦ congrArg ENNReal.ofReal (by
        rw [fourDigitDensity_def, ite_eq_right_iff.mpr fun h ↦ absurd h.2 (not_le_of_gt hx.1),
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨hx.1, hx.2.trans hb2⟩ h]), setLIntegral_const,
      Real.volume_Ioc, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]; congr 1; ring
  have h23 {b : ℝ} (hb2 : 2 ≤ b) (hb3 : b ≤ 3) :
      ∫⁻ x in Set.Ioc 2 b, ENNReal.ofReal (fourDigitDensity x) ∂volume =
        ENNReal.ofReal ((1 - (3 - b) ^ 2) / 4) := by
    rw [lintegral_Ioc_ofReal_eq hb2 (fun x hx ↦ by rw [fourDigitDensity_def,
        ite_eq_right_iff.mpr fun h ↦ absurd h.2 (not_le_of_gt (one_lt_two.trans hx.1)),
        ite_eq_right_iff.mpr fun h ↦ absurd h.2 (not_le_of_gt hx.1),
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨hx.1, hx.2.trans hb3⟩ h]) (by fun_prop)
      (fun _ hx ↦ div_nonneg (sub_nonneg.mpr (hx.2.trans hb3)) zero_le_two),
      intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_left
        (fun x : ℝ ↦ x) 3, intervalIntegral_id]; congr 1; ring
  have hIic1 : ∫⁻ x in Set.Iic 1, ENNReal.ofReal (fourDigitDensity x) ∂volume =
      ENNReal.ofReal (1 / 4) := by rw [lintegral_Iic_split zero_le_one, hle0 0 le_rfl,
    zero_add, h01 zero_le_one le_rfl]; norm_num
  have hIic2 : ∫⁻ x in Set.Iic 2, ENNReal.ofReal (fourDigitDensity x) ∂volume =
      ENNReal.ofReal (3 / 4) := by rw [lintegral_Iic_split (by norm_num : (1 : ℝ) ≤ 2),
    hIic1, h12 le_rfl, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  rcases le_or_gt t 0 with ht0 | ht0; · rw [fourDigitCDF_le0 ht0, hle0 t ht0, ENNReal.ofReal_zero]
  rcases le_or_gt t 1 with ht1 | ht1
  · rw [fourDigitCDF_01 ht0.le ht1, lintegral_Iic_split ht0.le, hle0 0 le_rfl, zero_add,
      h01 ht0.le ht1]
  rcases le_or_gt t 2 with ht2 | ht2
  · rw [fourDigitCDF_12 ht1.le ht2, lintegral_Iic_split ht1.le, hIic1, h12 ht2,
      ← ENNReal.ofReal_add (by norm_num) (div_nonneg (sub_nonneg.mpr ht1.le) zero_le_two)]
    congr 1; ring
  rcases le_or_gt t 3 with ht3 | ht3
  · rw [fourDigitCDF_23 ht2.le ht3, lintegral_Iic_split ht2.le, hIic2, h23 ht2.le ht3,
      ← ENNReal.ofReal_add (by norm_num) (div_nonneg (by nlinarith) (by norm_num))]; congr 1; ring
  rw [fourDigitCDF_ge3 ht3.le, lintegral_Iic_split ht3.le, lintegral_Iic_split (by norm_num :
      (2 : ℝ) ≤ 3), hIic2, h23 (by norm_num) le_rfl, ← ENNReal.ofReal_add (by norm_num)
      (by norm_num), setLIntegral_congr_fun measurableSet_Ioc fun x hx ↦
      congrArg ENNReal.ofReal (hz x (Or.inr hx.1))]; norm_num
private def fourDigitPrep (d : Fin 4) (x : oneSidedShift fourDigitAutomaton) :
    oneSidedShift fourDigitAutomaton :=
  ⟨fun k ↦ if k = 0 then (d : ℤ) else x.1 (k - 1), (mem_oneSidedShift_fullShiftAutomaton_iff _).mpr
    fun | 0 => by fin_cases d <;> simp
        | m + 1 => by simpa using (mem_oneSidedShift_fullShiftAutomaton_iff _).mp x.2 m⟩
private theorem continuous_fourDigitPrep (d : Fin 4) : Continuous (fourDigitPrep d) :=
  Continuous.subtype_mk (continuous_pi fun
    | 0 => continuous_const | m + 1 => (continuous_apply m).comp continuous_subtype_val) _
private theorem phiPlus_fourDigitPrep (d : Fin 4) (x : oneSidedShift fourDigitAutomaton) :
    phiPlus fourDigitAutomaton 2 (fourDigitPrep d x) =
      (d : ℝ) / 2 + 2⁻¹ * phiPlus fourDigitAutomaton 2 x := by
  rw [phiPlus_def, phiPlus_def]
  exact tsum_div_pow_shift (summable_phiPlus _ (by norm_num) _) fun _ ↦ rfl
private theorem parryMeasure_fourDigitAutomaton_eq :
    parryMeasure fourDigitAutomaton = Measure.sum fun d : Fin 4 ↦
      ENNReal.ofReal (4 : ℝ)⁻¹ • (parryMeasure fourDigitAutomaton).map (fourDigitPrep d) := by
  let A := fourDigitAutomaton; have : Nonempty ({0, 1, 2, 3} : Finset ℤ) := ⟨⟨0, by simp⟩⟩
  have hirr := (isPrimitive_fullShiftAutomaton ({0, 1, 2, 3} : Finset ℤ)).isIrreducible
  have _ := isProbabilityMeasure_parryMeasure A hirr
  have huniv : parryMeasure A Set.univ = (Measure.sum fun d : Fin 4 ↦
      ENNReal.ofReal (4 : ℝ)⁻¹ • (parryMeasure A).map (fourDigitPrep d)) Set.univ := by
    rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype, measure_univ]
    simp only [smul_apply, smul_eq_mul, Measure.map_apply (continuous_fourDigitPrep _).measurable
      MeasurableSet.univ, Set.preimage_univ, measure_univ, mul_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast 4,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg 4)]; norm_num
  refine ext_of_generate_finite (Set.range (oneSidedCylinder A))
    (borel_eq_generateFrom_range_oneSidedCylinder A) (isPiSystem_range_oneSidedCylinder A)
    (fun s ⟨w, hw⟩ ↦ ?_) huniv
  cases w with | nil => rw [← hw, oneSidedCylinder_nil]; exact huniv | cons a w' =>
    rw [← hw, Measure.sum_apply _ (measurableSet_oneSidedCylinder A _), tsum_fintype]
    have hpre (d : Fin 4) : fourDigitPrep d ⁻¹' oneSidedCylinder A (a :: w') =
        if (d : ℤ) = a then oneSidedCylinder A w' else ∅ := by
      split_ifs with h <;> ext x <;>
        simp only [mem_preimage, mem_oneSidedCylinder_iff, fourDigitPrep]
      · exact ⟨fun hc i hi ↦ (by
          simpa [List.getElem_cons_succ] using hc (i + 1) (Nat.succ_lt_succ hi)), fun hc i hi ↦
          match i with | 0 => by simpa using h | m + 1 => hc m (by simpa using hi)⟩
      · simp only [mem_empty_iff_false, iff_false]; intro hc; have h0 := hc 0 (by simp); simp_all
    simp_rw [smul_apply, smul_eq_mul, Measure.map_apply (continuous_fourDigitPrep _).measurable
      (measurableSet_oneSidedCylinder A _), hpre]
    have hsum_d : (∑ d : Fin 4, ENNReal.ofReal (4 : ℝ)⁻¹ *
        parryMeasure A (if (d : ℤ) = a then oneSidedCylinder A w' else ∅)) =
        if a ∈ ({0, 1, 2, 3} : Finset ℤ) then
          ENNReal.ofReal (4 : ℝ)⁻¹ * parryMeasure A (oneSidedCylinder A w') else 0 := by
      split_ifs with ha
      · rcases (by simpa using ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) with
          rfl | rfl | rfl | rfl <;> simp [Fin.sum_univ_four]
      · exact Finset.sum_eq_zero fun d _ ↦ by rw [ite_eq_right_iff.mpr fun h ↦
          absurd (by fin_cases d <;> simp [← h]) ha, measure_empty, mul_zero]
    have hcyl (u : List ℤ) : parryMeasure A (oneSidedCylinder A u) = if ∀ b ∈ u,
        b ∈ ({0, 1, 2, 3} : Finset ℤ) then ENNReal.ofReal ((4 : ℝ)⁻¹ ^ u.length) else 0 := by
      have hr : (parryMeasure A).real (oneSidedCylinder A u) = _ :=
        parryMeasure_real_oneSidedCylinder_fullShiftAutomaton ⟨0, by simp⟩ u
      rw [← ENNReal.ofReal_toReal (measure_ne_top (parryMeasure A) _), ← Measure.real_def, hr,
        show (({0, 1, 2, 3} : Finset ℤ).card : ℝ) = 4 by norm_num]; split_ifs <;> simp
    rw [hsum_d, hcyl (a :: w'), hcyl w']; simp only [List.forall_mem_cons]
    by_cases ha : a ∈ ({0, 1, 2, 3} : Finset ℤ)
    · by_cases hw' : ∀ b ∈ w', b ∈ ({0, 1, 2, 3} : Finset ℤ)
      · rw [ite_eq_left_iff.mpr (absurd ha), ite_eq_left_iff.mpr (absurd ⟨ha, hw'⟩),
          ite_eq_left_iff.mpr (absurd hw'), List.length_cons, pow_succ',
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4⁻¹)]
      · rw [ite_eq_left_iff.mpr (absurd ha), ite_eq_right_iff.mpr fun h ↦ absurd h.2 hw',
          ite_eq_right_iff.mpr fun h ↦ absurd h hw', mul_zero]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha, ite_eq_right_iff.mpr fun h ↦ absurd h.1 ha]
private theorem phiPlus_fourDigitAutomaton_mem_Icc (x : oneSidedShift fourDigitAutomaton) :
    phiPlus fourDigitAutomaton 2 x ∈ Set.Icc 0 3 := by
  have hx := (mem_oneSidedShift_fullShiftAutomaton_iff {0, 1, 2, 3}).mp x.2
  have hle3 (k : ℕ) : 0 ≤ (x.1 k : ℝ) ∧ (x.1 k : ℝ) ≤ 3 := by
    rcases (by simpa using hx k : x.1 k = 0 ∨ x.1 k = 1 ∨ x.1 k = 2 ∨ x.1 k = 3) with
      h | h | h | h <;> rw [h] <;> norm_num
  rw [phiPlus_def]; refine ⟨tsum_nonneg fun k ↦ div_nonneg (hle3 k).1 (by positivity), ?_⟩
  refine (Summable.tsum_le_tsum (fun k ↦ ?_) (summable_phiPlus fourDigitAutomaton
    (by norm_num : (1 : ℝ) < 2) x) ((summable_geometric_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num)
      (by norm_num)).mul_left (3 / 2 : ℝ))).trans_eq
    (by rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num)
  rw [pow_succ', div_eq_mul_inv, mul_inv, inv_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith [(hle3 k).2]) (by positivity)

/-- For `fourDigitAutomaton` and `β = 2`, `erdosMeasure fourDigitAutomaton 2` has Lebesgue
density `fourDigitDensity`. -/
theorem erdosMeasure_fourDigitAutomaton_eq_withDensity :
    erdosMeasure fourDigitAutomaton 2 =
      (volume : Measure ℝ).withDensity (fun x ↦ ENNReal.ofReal (fourDigitDensity x)) := by
  let A := fourDigitAutomaton; have : Nonempty ({0, 1, 2, 3} : Finset ℤ) := ⟨⟨0, by simp⟩⟩
  have hirr := (isPrimitive_fullShiftAutomaton ({0, 1, 2, 3} : Finset ℤ)).isIrreducible
  have _ := isProbabilityMeasure_parryMeasure A hirr
  have _ := isProbabilityMeasure_erdosMeasure A hirr (by norm_num : (1 : ℝ) < 2)
  have hmφ := measurable_phiPlus A (by norm_num : (1 : ℝ) < 2)
  let f : Fin 4 → ℝ → ℝ := fun d x ↦ (d : ℝ) / 2 + 2⁻¹ * x
  have hm (d : Fin 4) : Measurable (f d) := by fun_prop
  have hmap_eq : erdosMeasure A 2 = Measure.sum fun d : Fin 4 ↦
      ENNReal.ofReal (4 : ℝ)⁻¹ • (erdosMeasure A 2).map (f d) := by
    nth_rw 1 [erdosMeasure_def, parryMeasure_fourDigitAutomaton_eq,
      Measure.map_sum hmφ.aemeasurable]; refine congrArg Measure.sum (funext fun d ↦ ?_)
    rw [Measure.map_smul _ hmφ.aemeasurable, erdosMeasure_def, Measure.map_map hmφ
      (continuous_fourDigitPrep d).measurable, Measure.map_map (hm d) hmφ]
    congr 2; ext x; exact phiPlus_fourDigitPrep d x
  let F : ℝ → ℝ := fun t ↦ (erdosMeasure A 2).real (Set.Iic t)
  have hF_rec (t : ℝ) : F t =
      4⁻¹ * (F (2 * t) + F (2 * t - 1) + F (2 * t - 2) + F (2 * t - 3)) := by
    have hpre (d : Fin 4) : f d ⁻¹' Set.Iic t = Set.Iic (2 * t - d) := by
      dsimp only [f]; rw [preimage_affine_Iic (by norm_num : (0 : ℝ) < 2⁻¹)]; congr 1; ring
    have hto := congrArg (fun μ : Measure ℝ ↦ (μ (Set.Iic t)).toReal) hmap_eq
    rw [Measure.sum_apply _ measurableSet_Iic, tsum_fintype] at hto
    simp_rw [smul_apply, smul_eq_mul, Measure.map_apply (hm _) measurableSet_Iic, hpre] at hto
    rw [ENNReal.toReal_sum fun _ _ ↦
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)] at hto
    simp_rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 4⁻¹)] at hto
    dsimp only [F]; simp_rw [Measure.real_def]; rw [hto, Fin.sum_univ_four]; norm_num; ring
  have hbdd := bddAbove_abs_sub_unit (measureReal_Iic_bounds (erdosMeasure A 2)) fourDigitCDF_bounds
  refine measure_eq_of_Iic_contraction (r := (3 / 4 : ℝ)) fourDigitCDF_bounds
    withDensity_fourDigitDensity_Iic (by norm_num) (by norm_num) fun t ↦ ?_
  let δ : ℝ → ℝ := fun s ↦ F s - fourDigitCDF s; change |δ t| ≤ (3 / 4 : ℝ) * ⨆ s : ℝ, |δ s|
  have hδ0 (s : ℝ) (hs : s < 0) : δ s = 0 := by dsimp only [δ, F]; rw [erdosMeasure_def,
    map_measureReal_Iic_eq_zero hmφ (fun x ↦ (phiPlus_fourDigitAutomaton_mem_Icc x).1) hs,
    fourDigitCDF_le0 hs.le, sub_self]
  have hδ1 (s : ℝ) (hs : 3 ≤ s) : δ s = 0 := by dsimp only [δ, F]; rw [erdosMeasure_def,
    map_measureReal_Iic_eq_one hmφ (fun x ↦ (phiPlus_fourDigitAutomaton_mem_Icc x).2) hs,
    fourDigitCDF_ge3 hs, sub_self]
  rw [show δ t = 4⁻¹ * (δ (2 * t) + δ (2 * t - 1) + δ (2 * t - 2) + δ (2 * t - 3)) by
      dsimp only [δ]; rw [hF_rec t, fourDigitCDF_rec t]; ring,
    abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4⁻¹)]; rcases lt_or_ge t (3 / 2) with ht | ht
  · rw [hδ0 (2 * t - 3) (by linarith), add_zero]
    linarith [abs_add_le (δ (2 * t) + δ (2 * t - 1)) (δ (2 * t - 2)),
      abs_add_le (δ (2 * t)) (δ (2 * t - 1)), le_ciSup hbdd (2 * t),
      le_ciSup hbdd (2 * t - 1), le_ciSup hbdd (2 * t - 2)]
  · rw [hδ1 (2 * t) (by linarith), zero_add]
    linarith [abs_add_le (δ (2 * t - 1) + δ (2 * t - 2)) (δ (2 * t - 3)),
      abs_add_le (δ (2 * t - 1)) (δ (2 * t - 2)), le_ciSup hbdd (2 * t - 1),
      le_ciSup hbdd (2 * t - 2), le_ciSup hbdd (2 * t - 3)]

/-- For `fourDigitAutomaton` and `β = 2`, `initialErdosMeasure` coincides with `erdosMeasure`. -/
theorem initialErdosMeasure_fourDigitAutomaton_eq_erdosMeasure :
    initialErdosMeasure fourDigitAutomaton 2 = erdosMeasure fourDigitAutomaton 2 :=
  initialErdosMeasure_eq_erdosMeasure_fullShiftAutomaton (digits := {0, 1, 2, 3}) ⟨0, by simp⟩
    (by norm_num)

/-- For `fourDigitAutomaton` and `β = 2`, `erdosMeasure` is absolutely continuous with respect to
Lebesgue measure on `ℝ`. -/
theorem absolutelyContinuous_erdosMeasure_fourDigitAutomaton :
    erdosMeasure fourDigitAutomaton 2 ≪ (volume : Measure ℝ) := by
  rw [erdosMeasure_fourDigitAutomaton_eq_withDensity]; exact withDensity_absolutelyContinuous _ _

/-- For `fourDigitAutomaton` and `β = 2`, `torusMeasure = volume`. -/
theorem torusMeasure_fourDigitAutomaton_eq_volume :
    torusMeasure fourDigitAutomaton (TauCeti.isPisot_ofNat 2) =
      (volume : Measure (UnitAddTorus (Fin (pisotDegree (2 : ℝ))))) := by
  have : Nonempty ({0, 1, 2, 3} : Finset ℤ) := ⟨⟨0, by simp⟩⟩
  exact (torusMeasure_eq_volume_iff_absolutelyContinuous_erdosMeasure fourDigitAutomaton
    (isPrimitive_fullShiftAutomaton {0, 1, 2, 3}).isIrreducible (TauCeti.isPisot_ofNat 2)).mpr
    absolutelyContinuous_erdosMeasure_fourDigitAutomaton

end FourDigit

end Papers.arxiv_1908_09023

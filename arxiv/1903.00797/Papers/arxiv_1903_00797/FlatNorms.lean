module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoqian Gong, Matthias Kawski, "Weak
   Measure-Valued Solutions of a Nonlinear Hyperbolic Conservation Law", arXiv:1903.00797
   (2019-12-26 revision; journal version SIAM J. Math. Anal., 2021,
   DOI: https://doi.org/10.1137/19m1309109), https://arxiv.org/abs/1903.00797. Original preprint
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
public import TauCeti.MeasureTheory.VectorMeasure.ScalarIntegral

import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# Flat Norms and Weighted Seminorms on `[0, 1)` (`arXiv:1903.00797`, Section 4.4)

Develops the flat norm, the hat-weighted seminorm, Lipschitz indicator approximations for closed
and open subsets of `[0, 1)`, and the exit-weighted norm on finite signed Borel measures
`SignedMeasure (Ico (0 : ℝ) 1)` from Section 4.4 of Gong and Kawski (`arXiv:1903.00797`).

## Main declarations

All declarations live in `namespace Papers.arxiv_1903_00797`:
- **Test class and Dirac masses**: `flatTestSet`, `mem_flatTestSet_iff`, `zero_mem_flatTestSet`,
  `one_mem_flatTestSet`, `flatTestSet_nonempty`, `integrable_variation_of_mem_flatTestSet`,
  `integrable_mul_variation_of_mem_flatTestSet`, `signedDiracIco`, `integral_signedDiracIco`,
  `totalVariation_real_signedDiracIco`.
- **Flat norm**: `flatSeminorm`, `flatSeminorm_apply`, `le_flatSeminorm_of_mem_flatTestSet`,
  `flatSeminorm_le_iff`, `flatSeminorm_le_totalVariation`, `flatSeminorm_signedDiracIco`,
  `flatSeminorm_eq_zero_iff`.
- **Hat weight and seminorm `φ`**: `hatWeight`, `hatWeight_eq_min`, `lipschitzWith_hatWeight`,
  `lipschitzWith_two_mul_hatWeight`, `phiSeminorm`, `phiSeminorm_apply`,
  `phiSeminorm_signedDiracIco`, `phiSeminorm_signedDiracIco_zero`.
- **Lipschitz indicator approximations and exit-weighted norm `ψ`**:
  `exists_antitone_lipschitz_tendsto_indicator_isClosed`,
  `exists_monotone_lipschitz_tendsto_indicator_isOpen`, `exitWeight`, `psiSeminorm`,
  `psiSeminorm_eq_zero_iff`, `psiAddGroupNorm`, `psiAddGroupNorm_apply`,
  `psiSeminorm_signedDiracIco`, `psiSeminorm_twoDirac_eq`.

## Source correspondence

`JGMK-Dec24.tex` (Section 4.4, lines 1982–2300):
- Equation (4.24) (lines 1988–1992): `flatTestSet`.
- Equation (4.25) and Example 4.6 (lines 1993–2024): `signedDiracIco`, `flatSeminorm`,
  `flatSeminorm_signedDiracIco`, `flatSeminorm_eq_zero_iff`.
- Equations (4.26)–(4.27) and Lemma 4.8 (lines 2045–2078): `hatWeight`,
  `lipschitzWith_hatWeight`, `lipschitzWith_two_mul_hatWeight`, `phiSeminorm`,
  `phiSeminorm_signedDiracIco`, `phiSeminorm_signedDiracIco_zero`.
- Lemma 4.12 (lines 2200–2206): `exists_antitone_lipschitz_tendsto_indicator_isClosed`,
  `exists_monotone_lipschitz_tendsto_indicator_isOpen`.
- Equation (4.29), Theorem 4.13, and Example 4.14 (lines 2192–2272): `exitWeight`, `psiSeminorm`,
  `psiSeminorm_eq_zero_iff`, `psiAddGroupNorm`, `psiSeminorm_signedDiracIco`,
  `psiSeminorm_twoDirac_eq`.

## Implementation notes

All statements in this module follow Section 4.4 of `JGMK-Dec24.tex`; see `README.md`
(`## Formalization Notes`) for notes on other sections.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1903_00797

open ContinuousLinearMap Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### 1. Unit-bounded `1`-Lipschitz test functions and signed Dirac masses -/

/-- The class of test functions `f : Ico (0 : ℝ) 1 → ℝ` taking values in `[0, 1]` with Lipschitz
constant `1`. -/
def flatTestSet : Set (Ico (0 : ℝ) 1 → ℝ) :=
  {f | (∀ x, f x ∈ Icc (0 : ℝ) 1) ∧ LipschitzWith 1 f}

theorem flatTestSet_def :
    flatTestSet = {f : Ico (0 : ℝ) 1 → ℝ | (∀ x, f x ∈ Icc (0 : ℝ) 1) ∧ LipschitzWith 1 f} := rfl

@[simp, grind =] theorem mem_flatTestSet_iff {f : Ico (0 : ℝ) 1 → ℝ} :
    f ∈ flatTestSet ↔ (∀ x, f x ∈ Icc (0 : ℝ) 1) ∧ LipschitzWith 1 f := Iff.rfl

/-- Every function in `flatTestSet` is pointwise nonnegative on `[0, 1)`. -/
theorem nonneg_of_mem_flatTestSet {f : Ico (0 : ℝ) 1 → ℝ} (hf : f ∈ flatTestSet)
    (x : Ico (0 : ℝ) 1) : 0 ≤ f x := (hf.1 x).1

/-- Every function in `flatTestSet` is pointwise bounded above by `1` on `[0, 1)`. -/
theorem le_one_of_mem_flatTestSet {f : Ico (0 : ℝ) 1 → ℝ} (hf : f ∈ flatTestSet)
    (x : Ico (0 : ℝ) 1) : f x ≤ 1 := (hf.1 x).2

/-- Every function in `flatTestSet` has absolute value at most `1` on `[0, 1)`. -/
theorem abs_le_one_of_mem_flatTestSet {f : Ico (0 : ℝ) 1 → ℝ} (hf : f ∈ flatTestSet)
    (x : Ico (0 : ℝ) 1) : |f x| ≤ 1 :=
  abs_le.mpr ⟨by linarith [(hf.1 x).1], (hf.1 x).2⟩

/-- Every function in `flatTestSet` is `1`-Lipschitz on `[0, 1)`. -/
theorem lipschitzWith_of_mem_flatTestSet {f : Ico (0 : ℝ) 1 → ℝ} (hf : f ∈ flatTestSet) :
    LipschitzWith 1 f := hf.2

/-- Real-distance form of the `1`-Lipschitz bound for `f ∈ flatTestSet`. -/
theorem abs_sub_le_of_mem_flatTestSet {f : Ico (0 : ℝ) 1 → ℝ} (hf : f ∈ flatTestSet)
    (x y : Ico (0 : ℝ) 1) : |f x - f y| ≤ |(x : ℝ) - y| := by
  simpa [Real.dist_eq, Subtype.dist_eq] using hf.2.dist_le_mul x y

/-- Constant functions taking values in `[0, 1]` belong to `flatTestSet`. -/
theorem const_mem_flatTestSet {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    Function.const (Ico (0 : ℝ) 1) c ∈ flatTestSet :=
  ⟨fun _ ↦ hc, (LipschitzWith.const c).weaken zero_le_one⟩

/-- The zero function belongs to `flatTestSet`. -/
theorem zero_mem_flatTestSet : (0 : Ico (0 : ℝ) 1 → ℝ) ∈ flatTestSet :=
  const_mem_flatTestSet ⟨le_rfl, zero_le_one⟩

/-- The constant function `1` belongs to `flatTestSet`. -/
theorem one_mem_flatTestSet : (1 : Ico (0 : ℝ) 1 → ℝ) ∈ flatTestSet :=
  const_mem_flatTestSet ⟨zero_le_one, le_rfl⟩

/-- `flatTestSet` is closed under reflection `f ↦ 1 - f`. -/
theorem one_sub_mem_flatTestSet {f : Ico (0 : ℝ) 1 → ℝ} (hf : f ∈ flatTestSet) :
    (1 - f) ∈ flatTestSet := by
  refine ⟨fun x ↦ ⟨sub_nonneg.mpr (hf.1 x).2, sub_le_self 1 (hf.1 x).1⟩, ?_⟩
  rw [lipschitzWith_iff_dist_le_mul]; intro x y
  simp only [Pi.sub_apply, Pi.one_apply, NNReal.coe_one, one_mul, Real.dist_eq]
  rw [sub_sub_sub_cancel_left, abs_sub_comm]
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using hf.2.dist_le_mul x y

/-- The test class `flatTestSet` is nonempty. -/
theorem flatTestSet_nonempty : flatTestSet.Nonempty := ⟨0, zero_mem_flatTestSet⟩

/-- Every test function in `flatTestSet` is continuous. -/
theorem continuous_of_mem_flatTestSet {f : Ico (0 : ℝ) 1 → ℝ} (hf : f ∈ flatTestSet) :
    Continuous f := hf.2.continuous

/-- Every test function in `flatTestSet` is Borel measurable. -/
theorem measurable_of_mem_flatTestSet {f : Ico (0 : ℝ) 1 → ℝ} (hf : f ∈ flatTestSet) :
    Measurable f := hf.2.continuous.measurable

private lemma lipschitzWith_mul_of_nonneg_le {α : Type*} [PseudoMetricSpace α]
    {u v : α → ℝ} {Bu Bv : ℝ} {Lu Lv : ℝ≥0}
    (hu_nn : ∀ x, 0 ≤ u x) (hu_le : ∀ x, u x ≤ Bu) (hu_lip : LipschitzWith Lu u)
    (hv_nn : ∀ x, 0 ≤ v x) (hv_le : ∀ x, v x ≤ Bv) (hv_lip : LipschitzWith Lv v)
    (hBu : 0 ≤ Bu) (hBv : 0 ≤ Bv) :
    LipschitzWith (Lu * Bv.toNNReal + Bu.toNNReal * Lv) (fun x ↦ u x * v x) := by
  rw [lipschitzWith_iff_dist_le_mul]; intro x y
  simp only [NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal _ hBu, Real.coe_toNNReal _ hBv,
    Real.dist_eq]
  have h1 := hu_lip.dist_le_mul x y
  have h2 := hv_lip.dist_le_mul x y
  rw [Real.dist_eq] at h1 h2
  calc |u x * v x - u y * v y|
      = |(u x - u y) * v x + u y * (v x - v y)| := by ring_nf
    _ ≤ |(u x - u y) * v x| + |u y * (v x - v y)| := abs_add_le _ _
    _ = |u x - u y| * v x + u y * |v x - v y| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (hv_nn x), abs_of_nonneg (hu_nn y)]
    _ ≤ ((Lu : ℝ) * dist x y) * Bv + Bu * ((Lv : ℝ) * dist x y) := add_le_add
        (mul_le_mul h1 (hv_le x) (hv_nn x) (mul_nonneg Lu.coe_nonneg dist_nonneg))
        (mul_le_mul (hu_le y) h2 (abs_nonneg _) hBu)
    _ = ((Lu : ℝ) * Bv + Bu * (Lv : ℝ)) * dist x y := by ring

private lemma integrable_of_continuous_bdd {μ : Measure (Ico (0 : ℝ) 1)} [IsFiniteMeasure μ]
    {g : Ico (0 : ℝ) 1 → ℝ} (hg_cont : Continuous g) {C : ℝ} (hg_bdd : ∀ x, |g x| ≤ C) :
    Integrable g μ :=
  Integrable.of_bound hg_cont.aestronglyMeasurable C
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hg_bdd x)

/-- Every `f ∈ flatTestSet` is integrable against the variation of any signed measure on `[0, 1)`.
-/
theorem integrable_variation_of_mem_flatTestSet (ν : SignedMeasure (Ico (0 : ℝ) 1))
    {f : Ico (0 : ℝ) 1 → ℝ} (hf : f ∈ flatTestSet) :
    Integrable f ν.variation :=
  integrable_of_continuous_bdd hf.2.continuous (abs_le_one_of_mem_flatTestSet hf)

/-- For `f ∈ flatTestSet` and any bounded continuous weight `w`, the pointwise product `f * w` is
integrable against the variation of any signed measure on `[0, 1)`. -/
theorem integrable_mul_variation_of_mem_flatTestSet (ν : SignedMeasure (Ico (0 : ℝ) 1))
    {f w : Ico (0 : ℝ) 1 → ℝ} (hf : f ∈ flatTestSet) (hw_cont : Continuous w) {C : ℝ}
    (hw_bdd : ∀ x, |w x| ≤ C) :
    Integrable (fun x ↦ f x * w x) ν.variation := by
  refine integrable_of_continuous_bdd
    (show Continuous fun x ↦ f x * w x from hf.2.continuous.mul hw_cont) (C := C) fun x ↦ ?_
  rw [abs_mul]
  exact (mul_le_mul (abs_le_one_of_mem_flatTestSet hf x) (hw_bdd x)
    (abs_nonneg _) zero_le_one).trans_eq (one_mul C)

private lemma abs_integral_signed_le_mul_totalVariation (ν : SignedMeasure (Ico (0 : ℝ) 1))
    {g : Ico (0 : ℝ) 1 → ℝ} (hg_cont : Continuous g) {C : ℝ} (hg_bdd : ∀ x, |g x| ≤ C) :
    |∫ᵛ x, g x ∂[mul ℝ ℝ; ν]| ≤ C * ν.totalVariation.real univ := by
  have hgi : ν.Integrable g := integrable_of_continuous_bdd hg_cont hg_bdd
  have hbd (ρ : Measure (Ico (0 : ℝ) 1)) [IsFiniteMeasure ρ] : |∫ x, g x ∂ρ| ≤ C * ρ.real univ := by
    have h := norm_integral_le_of_norm_le_const (μ := ρ) (f := g) (C := C)
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hg_bdd x)
    rwa [Real.norm_eq_abs] at h
  have hsum : ν.toJordanDecomposition.posPart.real univ +
      ν.toJordanDecomposition.negPart.real univ = ν.totalVariation.real univ := by
    rw [← measureReal_add_apply, ← SignedMeasure.totalVariation]
  rw [VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart ν hgi]
  calc |∫ x, g x ∂ν.toJordanDecomposition.posPart - ∫ x, g x ∂ν.toJordanDecomposition.negPart|
      ≤ |∫ x, g x ∂ν.toJordanDecomposition.posPart| +
          |∫ x, g x ∂ν.toJordanDecomposition.negPart| := abs_sub _ _
    _ ≤ C * ν.toJordanDecomposition.posPart.real univ +
          C * ν.toJordanDecomposition.negPart.real univ := add_le_add (hbd _) (hbd _)
    _ = C * ν.totalVariation.real univ := by rw [← mul_add, hsum]

/-- The unit signed Dirac point mass on `[0, 1)` concentrated at `x`. -/
def signedDiracIco (x : Ico (0 : ℝ) 1) : SignedMeasure (Ico (0 : ℝ) 1) :=
  (Measure.dirac x).toSignedMeasure

theorem signedDiracIco_def (x : Ico (0 : ℝ) 1) :
    signedDiracIco x = (Measure.dirac x).toSignedMeasure := rfl

@[simp] theorem integral_signedDiracIco (x : Ico (0 : ℝ) 1) (g : Ico (0 : ℝ) 1 → ℝ) :
    ∫ᵛ y, g y ∂[mul ℝ ℝ; signedDiracIco x] = g x := by
  rw [signedDiracIco_def, VectorMeasure.integral_mul_toSignedMeasure, integral_dirac]

/-- Evaluation of `signedDiracIco x` on a measurable subset of `[0, 1)`. -/
theorem signedDiracIco_apply {x : Ico (0 : ℝ) 1} {s : Set (Ico (0 : ℝ) 1)}
    (hs : MeasurableSet s) : signedDiracIco x s = s.indicator 1 x := by
  rw [signedDiracIco_def, Measure.toSignedMeasure_apply_measurable hs, measureReal_def,
    Measure.dirac_apply' x hs]
  by_cases hx : x ∈ s <;> simp [hx]

@[simp] theorem totalVariation_real_signedDiracIco (x : Ico (0 : ℝ) 1) :
    (signedDiracIco x).totalVariation.real univ = 1 := by
  rw [signedDiracIco_def, SignedMeasure.totalVariation_eq_variation,
    Measure.variation_toSignedMeasure, measureReal_def, Measure.dirac_apply' x MeasurableSet.univ]
  simp

@[simp] theorem signedDiracIco_ne_zero (x : Ico (0 : ℝ) 1) : signedDiracIco x ≠ 0 := by
  intro h
  have h1 := congrArg (fun ν : SignedMeasure (Ico (0 : ℝ) 1) ↦ ν univ) h
  rw [signedDiracIco_apply MeasurableSet.univ, zero_apply] at h1
  simp at h1

/-! ### 2. Weighted flat-seminorm infrastructure and the flat norm -/

section WeightedHelper

private def weightedPairingSet (w : Ico (0 : ℝ) 1 → ℝ) (ν : SignedMeasure (Ico (0 : ℝ) 1)) :
    Set ℝ :=
  (fun f : Ico (0 : ℝ) 1 → ℝ ↦ |∫ᵛ x, f x * w x ∂[mul ℝ ℝ; ν]|) '' flatTestSet

private lemma abs_weightedPairing_le_totalVariation {w : Ico (0 : ℝ) 1 → ℝ} (hw_cont : Continuous w)
    (hw_bdd : ∀ x, |w x| ≤ 1) (ν : SignedMeasure (Ico (0 : ℝ) 1)) {f : Ico (0 : ℝ) 1 → ℝ}
    (hf : f ∈ flatTestSet) :
    |∫ᵛ x, f x * w x ∂[mul ℝ ℝ; ν]| ≤ ν.totalVariation.real univ := by
  have h := abs_integral_signed_le_mul_totalVariation ν
    (show Continuous fun x ↦ f x * w x from hf.2.continuous.mul hw_cont) (C := 1) fun x ↦ by
      rw [abs_mul]
      exact (mul_le_mul (abs_le_one_of_mem_flatTestSet hf x) (hw_bdd x)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  rwa [one_mul] at h

private lemma bddAbove_weightedPairingSet {w : Ico (0 : ℝ) 1 → ℝ} (hw_cont : Continuous w)
    (hw_bdd : ∀ x, |w x| ≤ 1) (ν : SignedMeasure (Ico (0 : ℝ) 1)) :
    BddAbove (weightedPairingSet w ν) := by
  refine ⟨ν.totalVariation.real univ, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  exact abs_weightedPairing_le_totalVariation hw_cont hw_bdd ν hf

private lemma weightedPairing_sSup_le_totalVariation {w : Ico (0 : ℝ) 1 → ℝ}
    (hw_cont : Continuous w) (hw_bdd : ∀ x, |w x| ≤ 1) (ν : SignedMeasure (Ico (0 : ℝ) 1)) :
    sSup (weightedPairingSet w ν) ≤ ν.totalVariation.real univ := by
  refine csSup_le (flatTestSet_nonempty.image _) ?_
  rintro _ ⟨f, hf, rfl⟩
  exact abs_weightedPairing_le_totalVariation hw_cont hw_bdd ν hf

private lemma weightedPairing_sSup_zero (w : Ico (0 : ℝ) 1 → ℝ) :
    sSup (weightedPairingSet w 0) = 0 := by
  have hset : weightedPairingSet w 0 = {0} := Subset.antisymm
    (by rintro _ ⟨f, _, rfl⟩; simp) (by rintro _ rfl; exact ⟨0, zero_mem_flatTestSet, by simp⟩)
  rw [hset, csSup_singleton]

private lemma weightedPairing_sSup_add_le {w : Ico (0 : ℝ) 1 → ℝ} (hw_cont : Continuous w)
    (hw_bdd : ∀ x, |w x| ≤ 1) (μ ν : SignedMeasure (Ico (0 : ℝ) 1)) :
    sSup (weightedPairingSet w (μ + ν)) ≤
      sSup (weightedPairingSet w μ) + sSup (weightedPairingSet w ν) := by
  refine csSup_le (flatTestSet_nonempty.image _) ?_
  rintro _ ⟨f, hf, rfl⟩; dsimp only
  rw [VectorMeasure.integral_add_vectorMeasure
    (integrable_mul_variation_of_mem_flatTestSet μ hf hw_cont hw_bdd)
    (integrable_mul_variation_of_mem_flatTestSet ν hf hw_cont hw_bdd)]
  exact (abs_add_le _ _).trans (add_le_add
    (le_csSup (bddAbove_weightedPairingSet hw_cont hw_bdd μ) ⟨f, hf, rfl⟩)
    (le_csSup (bddAbove_weightedPairingSet hw_cont hw_bdd ν) ⟨f, hf, rfl⟩))

private lemma weightedPairing_sSup_smul_le {w : Ico (0 : ℝ) 1 → ℝ} (hw_cont : Continuous w)
    (hw_bdd : ∀ x, |w x| ≤ 1) (r : ℝ) (ν : SignedMeasure (Ico (0 : ℝ) 1)) :
    sSup (weightedPairingSet w (r • ν)) ≤ ‖r‖ * sSup (weightedPairingSet w ν) := by
  refine csSup_le (flatTestSet_nonempty.image _) ?_
  rintro _ ⟨f, hf, rfl⟩; dsimp only
  rw [VectorMeasure.integral_smul_vectorMeasure_mul, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left
    (le_csSup (bddAbove_weightedPairingSet hw_cont hw_bdd ν) ⟨f, hf, rfl⟩) (abs_nonneg r)

private lemma weightedPairing_sSup_le_iff {w : Ico (0 : ℝ) 1 → ℝ} (hw_cont : Continuous w)
    (hw_bdd : ∀ x, |w x| ≤ 1) {ν : SignedMeasure (Ico (0 : ℝ) 1)} {C : ℝ} :
    sSup (weightedPairingSet w ν) ≤ C ↔
      ∀ f ∈ flatTestSet, |∫ᵛ x, f x * w x ∂[mul ℝ ℝ; ν]| ≤ C := by
  refine ⟨fun h f hf ↦ (le_csSup (bddAbove_weightedPairingSet hw_cont hw_bdd ν)
    ⟨f, hf, rfl⟩).trans h, fun h ↦ csSup_le (flatTestSet_nonempty.image _) ?_⟩
  rintro _ ⟨f, hf, rfl⟩; exact h f hf

private lemma weightedPairing_sSup_signedDiracIco {w : Ico (0 : ℝ) 1 → ℝ} (hw_cont : Continuous w)
    (hw_bdd : ∀ x, |w x| ≤ 1) {x : Ico (0 : ℝ) 1} (hwx : 0 ≤ w x) :
    sSup (weightedPairingSet w (signedDiracIco x)) = w x := by
  refine le_antisymm ((weightedPairing_sSup_le_iff hw_cont hw_bdd).mpr fun f hf ↦ ?_) ?_
  · rw [integral_signedDiracIco, abs_mul, abs_of_nonneg (nonneg_of_mem_flatTestSet hf x),
      abs_of_nonneg hwx]
    exact mul_le_of_le_one_left hwx (le_one_of_mem_flatTestSet hf x)
  · exact le_csSup (bddAbove_weightedPairingSet hw_cont hw_bdd _)
      ⟨1, one_mem_flatTestSet, by simp [abs_of_nonneg hwx]⟩

private lemma signedMeasure_eq_zero_of_forall_isClosed_eq {ν : SignedMeasure (Ico (0 : ℝ) 1)}
    (h : ∀ F : Set (Ico (0 : ℝ) 1), IsClosed F →
      ν.toJordanDecomposition.posPart F = ν.toJordanDecomposition.negPart F) :
    ν = 0 := by
  set j := ν.toJordanDecomposition
  have hj : j.posPart = j.negPart := by
    refine ext_of_generate_finite {F : Set (Ico (0 : ℝ) 1) | IsClosed F} ?_
      isPiSystem_isClosed (fun F hF ↦ h F hF) (h univ isClosed_univ)
    rw [BorelSpace.measurable_eq (α := Ico (0 : ℝ) 1), borel_eq_generateFrom_isClosed]
  calc ν = j.toSignedMeasure := ν.toSignedMeasure_toJordanDecomposition.symm
    _ = 0 := by simp [JordanDecomposition.toSignedMeasure, hj]

private lemma posPart_eq_negPart_of_integral_thickenedIndicator_eq
    {ν : SignedMeasure (Ico (0 : ℝ) 1)} {F : Set (Ico (0 : ℝ) 1)} (hF : IsClosed F)
    {δs : ℕ → ℝ} (hδ_pos : ∀ n, 0 < δs n) (hδ_lim : Tendsto δs atTop (𝓝 0))
    (hint : ∀ n, ∫ᵛ x, (thickenedIndicator (hδ_pos n) F x : ℝ) ∂[mul ℝ ℝ; ν] = 0) :
    ν.toJordanDecomposition.posPart F = ν.toJordanDecomposition.negPart F := by
  set j := ν.toJordanDecomposition
  have heq (n : ℕ) : ∫ x, (thickenedIndicator (hδ_pos n) F x : ℝ) ∂j.posPart =
      ∫ x, (thickenedIndicator (hδ_pos n) F x : ℝ) ∂j.negPart := by
    have hi : ν.Integrable (fun x ↦ (thickenedIndicator (hδ_pos n) F x : ℝ)) :=
      integrable_thickenedIndicator F (hδ_pos n)
    have h0 := hint n
    rwa [VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart ν hi,
      sub_eq_zero] at h0
  have hp := tendsto_integral_thickenedIndicator_of_isClosed j.posPart hF hδ_pos hδ_lim
  have hn := tendsto_integral_thickenedIndicator_of_isClosed j.negPart hF hδ_pos hδ_lim
  simp_rw [heq] at hp
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    (tendsto_nhds_unique hp hn)

private lemma lipschitzWith_coe_thickenedIndicator {δ : ℝ} (hδ : 0 < δ)
    (F : Set (Ico (0 : ℝ) 1)) :
    LipschitzWith δ.toNNReal⁻¹ (fun x ↦ (thickenedIndicator hδ F x : ℝ)) := by
  have h := NNReal.isometry_coe.lipschitzWith.comp (lipschitzWith_thickenedIndicator hδ F)
  rwa [one_mul] at h

private lemma scale_mem_flatTestSet {h : Ico (0 : ℝ) 1 → ℝ} {B : ℝ} {L : ℝ≥0}
    (hh_nn : ∀ x, 0 ≤ h x) (hh_bdd : ∀ x, h x ≤ B) (hh_lip : LipschitzWith L h) :
    ∃ c : ℝ, 0 < c ∧ (fun x ↦ c * h x) ∈ flatTestSet := by
  let M : ℝ := max (max B (L : ℝ)) 1
  have hMpos : 0 < M := zero_lt_one.trans_le (le_max_right _ _)
  have hBM : B ≤ M := (le_max_left B (L : ℝ)).trans (le_max_left _ 1)
  have hLM : (L : ℝ) ≤ M := (le_max_right B (L : ℝ)).trans (le_max_left _ 1)
  refine ⟨M⁻¹, inv_pos.mpr hMpos, ⟨fun x ↦ ⟨mul_nonneg (inv_nonneg.mpr hMpos.le) (hh_nn x),
    (mul_le_mul_of_nonneg_left ((hh_bdd x).trans hBM) (inv_nonneg.mpr hMpos.le)).trans_eq
      (inv_mul_cancel₀ hMpos.ne')⟩, ?_⟩⟩
  rw [lipschitzWith_iff_dist_le_mul]; intro x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  have hxy := hh_lip.dist_le_mul x y
  rw [Real.dist_eq] at hxy
  calc |M⁻¹ * h x - M⁻¹ * h y| = M⁻¹ * |h x - h y| := by
        rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hMpos)]
    _ ≤ M⁻¹ * ((L : ℝ) * dist x y) := mul_le_mul_of_nonneg_left hxy (inv_nonneg.mpr hMpos.le)
    _ ≤ (M⁻¹ * M) * dist x y := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hLM (inv_nonneg.mpr hMpos.le)) dist_nonneg
    _ = dist x y := by rw [inv_mul_cancel₀ hMpos.ne', one_mul]

end WeightedHelper

private lemma eq_weightedPairingSet_one (ν : SignedMeasure (Ico (0 : ℝ) 1)) :
    ((fun f : Ico (0 : ℝ) 1 → ℝ ↦ |∫ᵛ x, f x ∂[mul ℝ ℝ; ν]|) '' flatTestSet) =
      weightedPairingSet (fun _ ↦ 1) ν := by simp [weightedPairingSet]

private lemma abs_const_one_le_one : ∀ _ : Ico (0 : ℝ) 1, |(1 : ℝ)| ≤ 1 := fun _ ↦ by simp

/-- The flat norm on finite signed Borel measures on `[0, 1)`, defined as the supremum of
`|∫ f dν|` over `f ∈ flatTestSet`. -/
def flatSeminorm : Seminorm ℝ (SignedMeasure (Ico (0 : ℝ) 1)) :=
  Seminorm.ofSMulLE
    (fun ν ↦ sSup ((fun f : Ico (0 : ℝ) 1 → ℝ ↦ |∫ᵛ x, f x ∂[mul ℝ ℝ; ν]|) '' flatTestSet))
    (by rw [eq_weightedPairingSet_one, weightedPairing_sSup_zero])
    (fun μ ν ↦ by
      simpa only [eq_weightedPairingSet_one] using
        weightedPairing_sSup_add_le continuous_const abs_const_one_le_one μ ν)
    (fun r ν ↦ by
      simpa only [eq_weightedPairingSet_one] using
        weightedPairing_sSup_smul_le continuous_const abs_const_one_le_one r ν)

theorem flatSeminorm_apply (ν : SignedMeasure (Ico (0 : ℝ) 1)) :
    flatSeminorm ν =
      sSup ((fun f : Ico (0 : ℝ) 1 → ℝ ↦ |∫ᵛ x, f x ∂[mul ℝ ℝ; ν]|) '' flatTestSet) := rfl

/-- The set of pairings `{|∫ f dν| : f ∈ flatTestSet}` is bounded above. -/
theorem bddAbove_flatSeminorm_image (ν : SignedMeasure (Ico (0 : ℝ) 1)) :
    BddAbove ((fun f : Ico (0 : ℝ) 1 → ℝ ↦ |∫ᵛ x, f x ∂[mul ℝ ℝ; ν]|) '' flatTestSet) := by
  rw [eq_weightedPairingSet_one]
  exact bddAbove_weightedPairingSet continuous_const abs_const_one_le_one ν

/-- Every test function `f ∈ flatTestSet` bounds `flatSeminorm ν` from below. -/
theorem le_flatSeminorm_of_mem_flatTestSet (ν : SignedMeasure (Ico (0 : ℝ) 1))
    {f : Ico (0 : ℝ) 1 → ℝ} (hf : f ∈ flatTestSet) :
    |∫ᵛ x, f x ∂[mul ℝ ℝ; ν]| ≤ flatSeminorm ν :=
  le_csSup (bddAbove_flatSeminorm_image ν) ⟨f, hf, rfl⟩

/-- Upper-bound characterization of `flatSeminorm ν`. -/
theorem flatSeminorm_le_iff {ν : SignedMeasure (Ico (0 : ℝ) 1)} {C : ℝ} :
    flatSeminorm ν ≤ C ↔ ∀ f ∈ flatTestSet, |∫ᵛ x, f x ∂[mul ℝ ℝ; ν]| ≤ C := by
  rw [flatSeminorm_apply, eq_weightedPairingSet_one,
    weightedPairing_sSup_le_iff continuous_const abs_const_one_le_one]
  simp

/-- The flat norm is bounded above by the total variation `ν.totalVariation.real univ`. -/
theorem flatSeminorm_le_totalVariation (ν : SignedMeasure (Ico (0 : ℝ) 1)) :
    flatSeminorm ν ≤ ν.totalVariation.real univ := by
  rw [flatSeminorm_apply, eq_weightedPairingSet_one]
  exact weightedPairing_sSup_le_totalVariation continuous_const abs_const_one_le_one ν

@[simp] theorem flatSeminorm_signedDiracIco (x : Ico (0 : ℝ) 1) :
    flatSeminorm (signedDiracIco x) = 1 := by
  rw [flatSeminorm_apply, eq_weightedPairingSet_one]
  exact weightedPairing_sSup_signedDiracIco continuous_const abs_const_one_le_one zero_le_one

/-- The flat norm vanishes on a signed measure `ν` on `[0, 1)` if and only if `ν = 0`. -/
@[simp, grind =] theorem flatSeminorm_eq_zero_iff {ν : SignedMeasure (Ico (0 : ℝ) 1)} :
    flatSeminorm ν = 0 ↔ ν = 0 := by
  refine ⟨fun h0 ↦ signedMeasure_eq_zero_of_forall_isClosed_eq fun F hF ↦ ?_, fun h ↦ by simp [h]⟩
  have hδ_pos (n : ℕ) : (0 : ℝ) < (1 : ℝ) / (n + 1) := Nat.one_div_pos_of_nat
  refine posPart_eq_negPart_of_integral_thickenedIndicator_eq hF hδ_pos
    tendsto_one_div_add_atTop_nhds_zero_nat fun n ↦ ?_
  obtain ⟨c, hc_pos, hc_mem⟩ := scale_mem_flatTestSet (fun _ ↦ NNReal.coe_nonneg _)
    (fun x ↦ by exact_mod_cast thickenedIndicator_le_one (hδ_pos n) F x)
    (lipschitzWith_coe_thickenedIndicator (hδ_pos n) F)
  have hint := abs_nonpos_iff.mp ((le_flatSeminorm_of_mem_flatTestSet ν hc_mem).trans_eq h0)
  rw [VectorMeasure.integral_const_mul, mul_eq_zero] at hint
  exact hint.resolve_left hc_pos.ne'

/-! ### 3. The piecewise-linear hat function `h` and seminorm `φ` -/

/-- The piecewise-linear hat weight on `ℝ`, equal to `1 / 2 - |1 / 2 - x|` on `[0, 1)` and `0`
elsewhere. -/
def hatWeight (x : ℝ) : ℝ :=
  if x ∈ Ico (0 : ℝ) 1 then (1 : ℝ) / 2 - |(1 : ℝ) / 2 - x| else 0

theorem hatWeight_def (x : ℝ) :
    hatWeight x = if x ∈ Ico (0 : ℝ) 1 then (1 : ℝ) / 2 - |(1 : ℝ) / 2 - x| else 0 := rfl

/-- Formula for `hatWeight` on `[0, 1)`. -/
theorem hatWeight_of_mem_Ico {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    hatWeight x = (1 : ℝ) / 2 - |(1 : ℝ) / 2 - x| := by simp [hatWeight_def, hx]

/-- `hatWeight` vanishes outside `[0, 1)`. -/
theorem hatWeight_of_notMem_Ico {x : ℝ} (hx : x ∉ Ico (0 : ℝ) 1) : hatWeight x = 0 := by
  simp [hatWeight_def, hx]

/-- On `[0, 1)`, `hatWeight x` equals `min x (1 - x)`. -/
theorem hatWeight_eq_min {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) : hatWeight x = min x (1 - x) := by
  rw [hatWeight_of_mem_Ico hx]
  rcases le_total x ((1 : ℝ) / 2) with hle | hle
  · rw [abs_of_nonneg (by linarith), min_eq_left (by linarith)]; ring
  · rw [abs_of_nonpos (by linarith), min_eq_right (by linarith)]; ring

/-- On `[0, 1 / 2]`, `hatWeight x = x`. -/
theorem hatWeight_eq_self {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (1 / 2)) : hatWeight x = x := by
  rw [hatWeight_eq_min ⟨hx.1, by linarith [hx.2]⟩, min_eq_left (by linarith [hx.2])]

/-- On `[1 / 2, 1]`, `hatWeight x = 1 - x`. -/
theorem hatWeight_eq_one_sub {x : ℝ} (hx : x ∈ Icc ((1 : ℝ) / 2) 1) : hatWeight x = 1 - x := by
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · rw [hatWeight_of_notMem_Ico (by simp), sub_self]
  · rw [hatWeight_eq_min ⟨by linarith [hx.1], hlt⟩, min_eq_right (by linarith [hx.1])]

/-- `hatWeight` vanishes on `(-∞, 0]`. -/
theorem hatWeight_of_nonpos {x : ℝ} (hx : x ≤ 0) : hatWeight x = 0 := by
  rcases eq_or_lt_of_le hx with rfl | hlt
  · simp [hatWeight_def]
  · exact hatWeight_of_notMem_Ico fun h ↦ hlt.not_ge h.1

/-- `hatWeight` vanishes on `[1, ∞)`. -/
theorem hatWeight_of_one_le {x : ℝ} (hx : 1 ≤ x) : hatWeight x = 0 :=
  hatWeight_of_notMem_Ico fun h ↦ hx.not_gt h.2

@[simp] theorem hatWeight_zero : hatWeight 0 = 0 := hatWeight_of_nonpos le_rfl

@[simp] theorem hatWeight_one : hatWeight 1 = 0 := hatWeight_of_one_le le_rfl

/-- `hatWeight` is everywhere nonnegative on `ℝ`. -/
theorem hatWeight_nonneg (x : ℝ) : 0 ≤ hatWeight x := by
  by_cases hx : x ∈ Ico (0 : ℝ) 1
  · rw [hatWeight_eq_min hx]; exact le_min hx.1 (by linarith [hx.2])
  · rw [hatWeight_of_notMem_Ico hx]

/-- `hatWeight` is everywhere bounded above by `1 / 2`. -/
theorem hatWeight_le_half (x : ℝ) : hatWeight x ≤ 1 / 2 := by
  by_cases hx : x ∈ Ico (0 : ℝ) 1
  · rw [hatWeight_of_mem_Ico hx]; linarith [abs_nonneg ((1 : ℝ) / 2 - x)]
  · rw [hatWeight_of_notMem_Ico hx]; norm_num

/-- `hatWeight` is everywhere bounded above by `1`. -/
theorem hatWeight_le_one (x : ℝ) : hatWeight x ≤ 1 := (hatWeight_le_half x).trans (by norm_num)

/-- For `0 ≤ x`, `hatWeight x ≤ x`. -/
theorem hatWeight_le_self {x : ℝ} (hx : 0 ≤ x) : hatWeight x ≤ x := by
  by_cases hx1 : x < 1
  · rw [hatWeight_eq_min ⟨hx, hx1⟩]; exact min_le_left _ _
  · rw [hatWeight_of_one_le (not_lt.mp hx1)]; exact hx

/-- For `x ≤ 1`, `hatWeight x ≤ 1 - x`. -/
theorem hatWeight_le_one_sub {x : ℝ} (hx : x ≤ 1) : hatWeight x ≤ 1 - x := by
  by_cases hx0 : 0 ≤ x
  · rcases eq_or_lt_of_le hx with rfl | hlt
    · simp
    · rw [hatWeight_eq_min ⟨hx0, hlt⟩]; exact min_le_right _ _
  · rw [hatWeight_of_nonpos (not_le.mp hx0).le]; linarith

/-- `hatWeight` is antitone on `[1 / 2, ∞)`. -/
theorem antitoneOn_hatWeight_Ici : AntitoneOn hatWeight (Ici ((1 : ℝ) / 2)) := by
  intro x hx y hy hxy
  by_cases hy1 : y ≤ 1
  · rw [hatWeight_eq_one_sub ⟨hx, hxy.trans hy1⟩, hatWeight_eq_one_sub ⟨hy, hy1⟩]; linarith
  · rw [hatWeight_of_one_le (not_le.mp hy1).le]; exact hatWeight_nonneg x

private lemma hatWeight_eq_max (x : ℝ) :
    hatWeight x = max 0 ((1 : ℝ) / 2 - |(1 : ℝ) / 2 - x|) := by
  by_cases hx : x ∈ Ico (0 : ℝ) 1
  · rw [hatWeight_of_mem_Ico hx, max_eq_right]
    have hmin := hatWeight_eq_min hx
    rw [hatWeight_of_mem_Ico hx] at hmin
    rw [hmin]; exact le_min hx.1 (by linarith [hx.2])
  · rw [hatWeight_of_notMem_Ico hx, eq_comm, max_eq_left_iff]
    rw [mem_Ico, not_and_or, not_le, not_lt] at hx
    rcases hx with hx | hx
    · rw [abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonpos (by linarith)]; linarith

/-- `hatWeight` is globally `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_hatWeight : LipschitzWith 1 hatWeight := by
  rw [lipschitzWith_iff_dist_le_mul]; intro x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, hatWeight_eq_max]
  refine (abs_max_sub_max_le_max 0 ((1 : ℝ) / 2 - |(1 : ℝ) / 2 - x|) 0
    ((1 : ℝ) / 2 - |(1 : ℝ) / 2 - y|)).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
  calc |(1 : ℝ) / 2 - |(1 : ℝ) / 2 - x| - ((1 : ℝ) / 2 - |(1 : ℝ) / 2 - y|)|
      = |(|(1 : ℝ) / 2 - y| - |(1 : ℝ) / 2 - x|)| := by ring_nf
    _ ≤ |((1 : ℝ) / 2 - y) - ((1 : ℝ) / 2 - x)| := abs_abs_sub_abs_le _ _
    _ = |x - y| := by ring_nf

/-- `hatWeight` is continuous on `ℝ`. -/
theorem continuous_hatWeight : Continuous hatWeight := lipschitzWith_hatWeight.continuous

/-- For any `f ∈ flatTestSet`, the zero-extension of `f * hatWeight` from `[0, 1)` to `ℝ` takes
values in `[0, 1]`. -/
theorem dite_mul_hatWeight_mem_Icc {f : Ico (0 : ℝ) 1 → ℝ} (hf : f ∈ flatTestSet) (y : ℝ) :
    (if hy : y ∈ Ico (0 : ℝ) 1 then f ⟨y, hy⟩ * hatWeight y else 0) ∈ Icc (0 : ℝ) 1 := by
  split_ifs with hy
  · exact ⟨mul_nonneg (nonneg_of_mem_flatTestSet hf ⟨y, hy⟩) (hatWeight_nonneg y),
      (mul_le_mul (le_one_of_mem_flatTestSet hf ⟨y, hy⟩) (hatWeight_le_one y)
        (hatWeight_nonneg y) zero_le_one).trans_eq (one_mul 1)⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- The zero-extension of `f * hatWeight` vanishes on `(-∞, 0]`, in particular at `0`. -/
theorem dite_mul_hatWeight_eq_zero_of_nonpos (f : Ico (0 : ℝ) 1 → ℝ) {y : ℝ} (hy : y ≤ 0) :
    (if h : y ∈ Ico (0 : ℝ) 1 then f ⟨y, h⟩ * hatWeight y else 0) = 0 := by
  split_ifs with h
  · rw [hatWeight_of_nonpos hy, mul_zero]
  · rfl

/-- The zero-extension of `f * hatWeight` vanishes at `0`. -/
theorem dite_mul_hatWeight_zero (f : Ico (0 : ℝ) 1 → ℝ) :
    (if h : (0 : ℝ) ∈ Ico (0 : ℝ) 1 then f ⟨0, h⟩ * hatWeight 0 else 0) = 0 :=
  dite_mul_hatWeight_eq_zero_of_nonpos f le_rfl

/-- The zero-extension of `f * hatWeight` vanishes on `[1, ∞)`. -/
theorem dite_mul_hatWeight_eq_zero_of_mem_Ici (f : Ico (0 : ℝ) 1 → ℝ) {y : ℝ}
    (hy : y ∈ Ici (1 : ℝ)) :
    (if h : y ∈ Ico (0 : ℝ) 1 then f ⟨y, h⟩ * hatWeight y else 0) = 0 := by
  split_ifs with h
  · exact absurd h.2 hy.not_gt
  · rfl

/-- For every `f ∈ flatTestSet`, `x ↦ f x * hatWeight x` is `2`-Lipschitz on `[0, 1)`. -/
theorem lipschitzWith_two_mul_hatWeight {f : Ico (0 : ℝ) 1 → ℝ} (hf : f ∈ flatTestSet) :
    LipschitzWith 2 (fun x : Ico (0 : ℝ) 1 ↦ f x * hatWeight x) := by
  have hw : LipschitzWith 1 (fun x : Ico (0 : ℝ) 1 ↦ hatWeight x) :=
    lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ lipschitzWith_hatWeight.dist_le_mul x.1 y.1
  exact (lipschitzWith_mul_of_nonneg_le (nonneg_of_mem_flatTestSet hf)
    (le_one_of_mem_flatTestSet hf) hf.2 (fun x ↦ hatWeight_nonneg x) (fun x ↦ hatWeight_le_one x)
    hw zero_le_one zero_le_one).weaken (by norm_num)

/-- For every `f ∈ flatTestSet`, the zero-extended product
`y ↦ if hy : y ∈ Ico 0 1 then f ⟨y, hy⟩ * hatWeight y else 0` is globally `2`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_two_dite_mul_hatWeight {f : Ico (0 : ℝ) 1 → ℝ} (hf : f ∈ flatTestSet) :
    LipschitzWith 2
      (fun y : ℝ ↦ if hy : y ∈ Ico (0 : ℝ) 1 then f ⟨y, hy⟩ * hatWeight y else 0) := by
  let F : ℝ → ℝ := fun y ↦ if hy : y ∈ Ico (0 : ℝ) 1 then f ⟨y, hy⟩ * hatWeight y else 0
  have hF_le (y : ℝ) (hy : y ∈ Ico (0 : ℝ) 1) : F y ≤ hatWeight y := by
    simp only [F, hy, ↓reduceDIte]
    exact mul_le_of_le_one_left (hatWeight_nonneg y) (le_one_of_mem_flatTestSet hf ⟨y, hy⟩)
  have haux : ∀ x y : ℝ, x ≤ y → |F x - F y| ≤ 2 * (y - x) := by
    intro x y hxy
    by_cases hx : x ∈ Ico (0 : ℝ) 1
    · by_cases hy : y ∈ Ico (0 : ℝ) 1
      · simp only [F, hx, hy, ↓reduceDIte]
        have h := (lipschitzWith_two_mul_hatWeight hf).dist_le_mul ⟨x, hx⟩ ⟨y, hy⟩
        simpa only [NNReal.coe_ofNat, Real.dist_eq, Subtype.dist_eq,
          abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub] using h
      · have hy1 : 1 ≤ y := not_lt.mp fun hlt ↦ hy ⟨hx.1.trans hxy, hlt⟩
        rw [show F y = 0 from dite_mul_hatWeight_eq_zero_of_mem_Ici f hy1, sub_zero,
          abs_of_nonneg (dite_mul_hatWeight_mem_Icc hf x).1]
        linarith [(hF_le x hx).trans (hatWeight_le_one_sub hx.2.le)]
    · rw [mem_Ico, not_and_or, not_le, not_lt] at hx
      rcases hx with hx0 | hx1
      · rw [show F x = 0 from dite_mul_hatWeight_eq_zero_of_nonpos f hx0.le]
        by_cases hy : y ∈ Ico (0 : ℝ) 1
        · rw [zero_sub, abs_neg, abs_of_nonneg (dite_mul_hatWeight_mem_Icc hf y).1]
          linarith [(hF_le y hy).trans (hatWeight_le_self hy.1)]
        · have hFy : F y = 0 := (lt_or_ge y 0).elim
            (fun hy0 ↦ dite_mul_hatWeight_eq_zero_of_nonpos f hy0.le)
            (fun hy0 ↦ dite_mul_hatWeight_eq_zero_of_mem_Ici f (not_lt.mp fun hlt ↦ hy ⟨hy0, hlt⟩))
          rw [hFy, sub_self, abs_zero]; linarith
      · rw [show F x = 0 from dite_mul_hatWeight_eq_zero_of_mem_Ici f hx1,
          show F y = 0 from dite_mul_hatWeight_eq_zero_of_mem_Ici f (hx1.trans hxy),
          sub_self, abs_zero]; linarith
  rw [lipschitzWith_iff_dist_le_mul]; intro x y
  simp only [NNReal.coe_ofNat, Real.dist_eq]
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]; exact haux x y hxy
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hyx)]; exact haux y x hyx

private lemma continuous_hatWeight_Ico : Continuous (fun x : Ico (0 : ℝ) 1 ↦ hatWeight x) :=
  continuous_hatWeight.comp continuous_subtype_val

private lemma abs_hatWeight_Ico_le_one (x : Ico (0 : ℝ) 1) : |hatWeight x| ≤ 1 := by
  rw [abs_of_nonneg (hatWeight_nonneg x)]; exact hatWeight_le_one x

/-- The hat-weighted flat seminorm `φ` on finite signed Borel measures on `[0, 1)`, discounting
mass near both endpoints `0` and `1`. -/
def phiSeminorm : Seminorm ℝ (SignedMeasure (Ico (0 : ℝ) 1)) :=
  Seminorm.ofSMulLE (fun ν ↦
      sSup ((fun f : Ico (0 : ℝ) 1 → ℝ ↦ |∫ᵛ x, f x * hatWeight x ∂[mul ℝ ℝ; ν]|) '' flatTestSet))
    (by exact weightedPairing_sSup_zero _)
    (by exact weightedPairing_sSup_add_le continuous_hatWeight_Ico abs_hatWeight_Ico_le_one)
    (by exact weightedPairing_sSup_smul_le continuous_hatWeight_Ico abs_hatWeight_Ico_le_one)

theorem phiSeminorm_apply (ν : SignedMeasure (Ico (0 : ℝ) 1)) :
    phiSeminorm ν = sSup
      ((fun f : Ico (0 : ℝ) 1 → ℝ ↦ |∫ᵛ x, f x * hatWeight x ∂[mul ℝ ℝ; ν]|) '' flatTestSet) := rfl

/-- The set of hat-weighted pairings `{|∫ f h dν| : f ∈ flatTestSet}` is bounded above. -/
theorem bddAbove_phiSeminorm_image (ν : SignedMeasure (Ico (0 : ℝ) 1)) :
    BddAbove
      ((fun f : Ico (0 : ℝ) 1 → ℝ ↦ |∫ᵛ x, f x * hatWeight x ∂[mul ℝ ℝ; ν]|) '' flatTestSet) :=
  bddAbove_weightedPairingSet continuous_hatWeight_Ico abs_hatWeight_Ico_le_one ν

/-- Every test function `f ∈ flatTestSet` bounds `phiSeminorm ν` from below. -/
theorem le_phiSeminorm_of_mem_flatTestSet (ν : SignedMeasure (Ico (0 : ℝ) 1))
    {f : Ico (0 : ℝ) 1 → ℝ} (hf : f ∈ flatTestSet) :
    |∫ᵛ x, f x * hatWeight x ∂[mul ℝ ℝ; ν]| ≤ phiSeminorm ν :=
  le_csSup (bddAbove_phiSeminorm_image ν) ⟨f, hf, rfl⟩

/-- Upper-bound characterization of `phiSeminorm ν`. -/
theorem phiSeminorm_le_iff {ν : SignedMeasure (Ico (0 : ℝ) 1)} {C : ℝ} :
    phiSeminorm ν ≤ C ↔ ∀ f ∈ flatTestSet, |∫ᵛ x, f x * hatWeight x ∂[mul ℝ ℝ; ν]| ≤ C :=
  weightedPairing_sSup_le_iff continuous_hatWeight_Ico abs_hatWeight_Ico_le_one

/-- `phiSeminorm` is bounded above by the total variation `ν.totalVariation.real univ`. -/
theorem phiSeminorm_le_totalVariation (ν : SignedMeasure (Ico (0 : ℝ) 1)) :
    phiSeminorm ν ≤ ν.totalVariation.real univ :=
  weightedPairing_sSup_le_totalVariation continuous_hatWeight_Ico abs_hatWeight_Ico_le_one ν

@[simp] theorem phiSeminorm_signedDiracIco (x : Ico (0 : ℝ) 1) :
    phiSeminorm (signedDiracIco x) = hatWeight x :=
  weightedPairing_sSup_signedDiracIco continuous_hatWeight_Ico abs_hatWeight_Ico_le_one
    (hatWeight_nonneg x)

/-- The seminorm `phiSeminorm` vanishes on the unit Dirac mass at `0` (hence is not a norm). -/
theorem phiSeminorm_signedDiracIco_zero :
    phiSeminorm (signedDiracIco ⟨0, left_mem_Ico.mpr zero_lt_one⟩) = 0 := by simp

/-! ### 4. Lipschitz indicator approximations and the exit-weighted norm `ψ` -/

private def closedApproxSeq (C : Set (Ico (0 : ℝ) 1)) : ℕ → Ico (0 : ℝ) 1 → ℝ
  | 0, _ => 1
  | k + 1, x => (thickenedIndicator (Nat.one_div_pos_of_nat (n := k)) C x : ℝ)

/-- The indicator function of every closed subset `C` of `[0, 1)` is the pointwise limit of an
antitone sequence of `[0, 1]`-valued functions `f n` with Lipschitz constant `n`. -/
theorem exists_antitone_lipschitz_tendsto_indicator_isClosed {C : Set (Ico (0 : ℝ) 1)}
    (hC : IsClosed C) :
    ∃ f : ℕ → Ico (0 : ℝ) 1 → ℝ, Antitone f ∧ (∀ n x, f n x ∈ Icc (0 : ℝ) 1) ∧
      (∀ n : ℕ, LipschitzWith n (f n)) ∧
      ∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 (C.indicator 1 x)) := by
  have hδ_pos (k : ℕ) : (0 : ℝ) < (1 : ℝ) / (k + 1) := Nat.one_div_pos_of_nat
  refine ⟨closedApproxSeq C, antitone_nat_of_succ_le fun n x ↦ ?_, fun n x ↦ ?_, fun n ↦ ?_,
    fun x ↦ ?_⟩
  · cases n with
    | zero => exact NNReal.coe_le_one.mpr (thickenedIndicator_le_one (hδ_pos 0) C x)
    | succ k =>
      exact NNReal.coe_le_coe.mpr (thickenedIndicator_mono (hδ_pos (k + 1)) (hδ_pos k)
        (one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)) C x)
  · cases n with
    | zero => exact ⟨zero_le_one, le_rfl⟩
    | succ k =>
      exact ⟨NNReal.coe_nonneg _, NNReal.coe_le_one.mpr (thickenedIndicator_le_one (hδ_pos k) C x)⟩
  · cases n with
    | zero => rw [Nat.cast_zero]; exact LipschitzWith.const (α := Ico (0 : ℝ) 1) (1 : ℝ)
    | succ k =>
      refine (lipschitzWith_coe_thickenedIndicator (hδ_pos k) C).weaken ?_
      rw [← NNReal.coe_le_coe]; push_cast
      rw [Real.toNNReal_of_nonneg (hδ_pos k).le]; simp [one_div, inv_inv]
  · rw [← tendsto_add_atTop_iff_nat 1]
    have hlim := tendsto_pi_nhds.mp (thickenedIndicator_tendsto_indicator_closure hδ_pos
      tendsto_one_div_add_atTop_nhds_zero_nat C) x
    rw [hC.closure_eq] at hlim
    refine ((NNReal.continuous_coe.continuousAt.tendsto.comp hlim).congr'
      (.of_forall fun _ ↦ rfl)).trans_eq ?_
    by_cases hx : x ∈ C <;> simp [hx]

/-- The indicator function of every open subset `G` of `[0, 1)` is the pointwise limit of a
monotone sequence of `[0, 1]`-valued functions `f n` with Lipschitz constant `n`. -/
theorem exists_monotone_lipschitz_tendsto_indicator_isOpen {G : Set (Ico (0 : ℝ) 1)}
    (hG : IsOpen G) :
    ∃ f : ℕ → Ico (0 : ℝ) 1 → ℝ, Monotone f ∧ (∀ n x, f n x ∈ Icc (0 : ℝ) 1) ∧
      (∀ n : ℕ, LipschitzWith n (f n)) ∧
      ∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 (G.indicator 1 x)) := by
  obtain ⟨g, hg_anti, hg_mem, hg_lip, hg_lim⟩ :=
    exists_antitone_lipschitz_tendsto_indicator_isClosed hG.isClosed_compl
  refine ⟨fun n x ↦ 1 - g n x, fun m k hmk x ↦ sub_le_sub_left (hg_anti hmk x) 1,
    fun n x ↦ ⟨sub_nonneg.mpr (hg_mem n x).2, sub_le_self 1 (hg_mem n x).1⟩, fun n ↦ ?_,
    fun x ↦ ?_⟩
  · rw [lipschitzWith_iff_dist_le_mul]; intro x y
    simp only [Real.dist_eq]; rw [sub_sub_sub_cancel_left, abs_sub_comm]
    simpa only [Real.dist_eq] using (hg_lip n).dist_le_mul x y
  · convert (tendsto_const_nhds (x := (1 : ℝ))).sub (hg_lim x) using 2
    by_cases hx : x ∈ G <;> simp [hx]

/-- The linear exit-discounting weight `g(x) = 1 - x`. -/
def exitWeight (x : ℝ) : ℝ := 1 - x

theorem exitWeight_def (x : ℝ) : exitWeight x = 1 - x := rfl

@[simp] theorem exitWeight_zero : exitWeight 0 = 1 := by simp [exitWeight_def]

@[simp] theorem exitWeight_one : exitWeight 1 = 0 := by simp [exitWeight_def]

/-- `exitWeight` is strictly positive on `[0, 1)`. -/
theorem exitWeight_pos_of_mem_Ico {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) : 0 < exitWeight x := by
  rw [exitWeight_def]; linarith [hx.2]

/-- `exitWeight` takes values in `[0, 1]` on `[0, 1)`. -/
theorem exitWeight_mem_Icc_of_mem_Ico {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    exitWeight x ∈ Icc (0 : ℝ) 1 := by
  rw [exitWeight_def]; exact ⟨by linarith [hx.2], by linarith [hx.1]⟩

/-- `exitWeight` is `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_exitWeight : LipschitzWith 1 exitWeight := by
  rw [lipschitzWith_iff_dist_le_mul]; intro x y
  simp only [exitWeight_def, NNReal.coe_one, one_mul, Real.dist_eq]
  rw [sub_sub_sub_cancel_left, abs_sub_comm]

/-- `exitWeight` is continuous on `ℝ`. -/
theorem continuous_exitWeight : Continuous exitWeight := lipschitzWith_exitWeight.continuous

/-- For every `f ∈ flatTestSet`, `x ↦ f x * exitWeight x` is `2`-Lipschitz on `[0, 1)`. -/
theorem lipschitzWith_two_mul_exitWeight {f : Ico (0 : ℝ) 1 → ℝ} (hf : f ∈ flatTestSet) :
    LipschitzWith 2 (fun x : Ico (0 : ℝ) 1 ↦ f x * exitWeight x) := by
  have hw : LipschitzWith 1 (fun x : Ico (0 : ℝ) 1 ↦ exitWeight x) :=
    lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ lipschitzWith_exitWeight.dist_le_mul x.1 y.1
  exact (lipschitzWith_mul_of_nonneg_le (nonneg_of_mem_flatTestSet hf)
    (le_one_of_mem_flatTestSet hf) hf.2 (fun x ↦ (exitWeight_mem_Icc_of_mem_Ico x.2).1)
    (fun x ↦ (exitWeight_mem_Icc_of_mem_Ico x.2).2) hw zero_le_one zero_le_one).weaken (by norm_num)

private lemma continuous_exitWeight_Ico : Continuous (fun x : Ico (0 : ℝ) 1 ↦ exitWeight x) :=
  continuous_exitWeight.comp continuous_subtype_val

private lemma abs_exitWeight_Ico_le_one (x : Ico (0 : ℝ) 1) : |exitWeight x| ≤ 1 := by
  have hx := exitWeight_mem_Icc_of_mem_Ico x.2
  rw [abs_of_nonneg hx.1]; exact hx.2

/-- The exit-weighted flat seminorm `ψ` on finite signed Borel measures on `[0, 1)`, discounting
mass near the exit boundary `x = 1`. -/
def psiSeminorm : Seminorm ℝ (SignedMeasure (Ico (0 : ℝ) 1)) :=
  Seminorm.ofSMulLE (fun ν ↦ sSup
      ((fun f : Ico (0 : ℝ) 1 → ℝ ↦ |∫ᵛ x, f x * exitWeight x ∂[mul ℝ ℝ; ν]|) '' flatTestSet))
    (by exact weightedPairing_sSup_zero _)
    (by exact weightedPairing_sSup_add_le continuous_exitWeight_Ico abs_exitWeight_Ico_le_one)
    (by exact weightedPairing_sSup_smul_le continuous_exitWeight_Ico abs_exitWeight_Ico_le_one)

theorem psiSeminorm_apply (ν : SignedMeasure (Ico (0 : ℝ) 1)) :
    psiSeminorm ν = sSup
      ((fun f : Ico (0 : ℝ) 1 → ℝ ↦ |∫ᵛ x, f x * exitWeight x ∂[mul ℝ ℝ; ν]|) '' flatTestSet) := rfl

/-- The set of exit-weighted pairings `{|∫ f g dν| : f ∈ flatTestSet}` is bounded above. -/
theorem bddAbove_psiSeminorm_image (ν : SignedMeasure (Ico (0 : ℝ) 1)) :
    BddAbove
      ((fun f : Ico (0 : ℝ) 1 → ℝ ↦ |∫ᵛ x, f x * exitWeight x ∂[mul ℝ ℝ; ν]|) '' flatTestSet) :=
  bddAbove_weightedPairingSet continuous_exitWeight_Ico abs_exitWeight_Ico_le_one ν

/-- Every test function `f ∈ flatTestSet` bounds `psiSeminorm ν` from below. -/
theorem le_psiSeminorm_of_mem_flatTestSet (ν : SignedMeasure (Ico (0 : ℝ) 1))
    {f : Ico (0 : ℝ) 1 → ℝ} (hf : f ∈ flatTestSet) :
    |∫ᵛ x, f x * exitWeight x ∂[mul ℝ ℝ; ν]| ≤ psiSeminorm ν :=
  le_csSup (bddAbove_psiSeminorm_image ν) ⟨f, hf, rfl⟩

/-- Upper-bound characterization of `psiSeminorm ν`. -/
theorem psiSeminorm_le_iff {ν : SignedMeasure (Ico (0 : ℝ) 1)} {C : ℝ} :
    psiSeminorm ν ≤ C ↔ ∀ f ∈ flatTestSet, |∫ᵛ x, f x * exitWeight x ∂[mul ℝ ℝ; ν]| ≤ C :=
  weightedPairing_sSup_le_iff continuous_exitWeight_Ico abs_exitWeight_Ico_le_one

/-- `psiSeminorm` is bounded above by the total variation `ν.totalVariation.real univ`. -/
theorem psiSeminorm_le_totalVariation (ν : SignedMeasure (Ico (0 : ℝ) 1)) :
    psiSeminorm ν ≤ ν.totalVariation.real univ :=
  weightedPairing_sSup_le_totalVariation continuous_exitWeight_Ico abs_exitWeight_Ico_le_one ν

private lemma lipschitz_inv_max_exitWeight {ε : ℝ} (hε : 0 < ε) :
    LipschitzWith ((ε ^ 2)⁻¹).toNNReal (fun x : Ico (0 : ℝ) 1 ↦ (max ε (exitWeight x))⁻¹) := by
  rw [lipschitzWith_iff_dist_le_mul]; intro x y
  rw [Real.toNNReal_of_nonneg (by positivity)]
  simp only [Real.dist_eq, Subtype.dist_eq]
  set ux := max ε (exitWeight x); set uy := max ε (exitWeight y)
  have hux : ε ≤ ux := le_max_left _ _; have huy : ε ≤ uy := le_max_left _ _
  have hux0 : 0 < ux := hε.trans_le hux; have huy0 : 0 < uy := hε.trans_le huy
  have hdiff : |uy - ux| ≤ |(x : ℝ) - y| := by
    rw [abs_sub_comm]
    refine (abs_max_sub_max_le_max ε (exitWeight x) ε (exitWeight y)).trans ?_
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _), exitWeight_def, exitWeight_def,
      sub_sub_sub_cancel_left, abs_sub_comm]
  calc |ux⁻¹ - uy⁻¹| = |uy - ux| / (ux * uy) := by
        rw [inv_sub_inv hux0.ne' huy0.ne', abs_div, abs_of_pos (mul_pos hux0 huy0)]
    _ ≤ |(x : ℝ) - y| / (ux * uy) := div_le_div_of_nonneg_right hdiff (mul_pos hux0 huy0).le
    _ ≤ |(x : ℝ) - y| / ε ^ 2 := div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hε)
        (by rw [sq]; exact mul_le_mul hux huy hε.le hux0.le)
    _ = (ε ^ 2)⁻¹ * |(x : ℝ) - y| := div_eq_inv_mul _ _

/-- **Norm definiteness of `ψ`.** The exit-weighted seminorm `psiSeminorm` vanishes on a signed
measure `ν` on `[0, 1)` if and only if `ν = 0`. -/
@[simp, grind =] theorem psiSeminorm_eq_zero_iff {ν : SignedMeasure (Ico (0 : ℝ) 1)} :
    psiSeminorm ν = 0 ↔ ν = 0 := by
  refine ⟨fun hψ ↦ signedMeasure_eq_zero_of_forall_isClosed_eq fun F hF ↦ ?_, fun h ↦ by simp [h]⟩
  have hint_zero {h : Ico (0 : ℝ) 1 → ℝ} {B : ℝ} {L : ℝ≥0}
      (hh_nn : ∀ x, 0 ≤ h x) (hh_bdd : ∀ x, h x ≤ B) (hh_lip : LipschitzWith L h) :
      ∫ᵛ x, h x * exitWeight x ∂[mul ℝ ℝ; ν] = 0 := by
    obtain ⟨c, hc_pos, hc_mem⟩ := scale_mem_flatTestSet hh_nn hh_bdd hh_lip
    have h0 := abs_nonpos_iff.mp ((le_psiSeminorm_of_mem_flatTestSet ν hc_mem).trans_eq hψ)
    simp_rw [mul_assoc] at h0
    rw [VectorMeasure.integral_const_mul, mul_eq_zero] at h0
    exact h0.resolve_left hc_pos.ne'
  let Fseq : ℕ → Set (Ico (0 : ℝ) 1) :=
    fun k ↦ F ∩ {x : Ico (0 : ℝ) 1 | (x : ℝ) ≤ 1 - ((k : ℝ) + 2)⁻¹}
  have hFk_eq (k : ℕ) :
      ν.toJordanDecomposition.posPart (Fseq k) = ν.toJordanDecomposition.negPart (Fseq k) := by
    have hFk_closed : IsClosed (Fseq k) :=
      hF.inter (isClosed_le continuous_subtype_val continuous_const)
    let ε : ℝ := (2 * ((k : ℝ) + 2))⁻¹
    have hε : 0 < ε := by positivity
    let δs : ℕ → ℝ := fun n ↦ ε / (n + 1)
    have hδ_pos (n : ℕ) : 0 < δs n := by positivity
    have hδ_lim : Tendsto δs atTop (𝓝 0) := by
      simpa [δs, div_eq_mul_inv] using
        (tendsto_const_nhds (x := ε)).mul tendsto_one_div_add_atTop_nhds_zero_nat
    refine posPart_eq_negPart_of_integral_thickenedIndicator_eq hFk_closed hδ_pos hδ_lim fun n ↦ ?_
    let t : Ico (0 : ℝ) 1 → ℝ := fun x ↦ (thickenedIndicator (hδ_pos n) (Fseq k) x : ℝ)
    let q : Ico (0 : ℝ) 1 → ℝ := fun x ↦ (max ε (exitWeight x))⁻¹
    have ht_nn (x : Ico (0 : ℝ) 1) : 0 ≤ t x := NNReal.coe_nonneg _
    have ht_le (x : Ico (0 : ℝ) 1) : t x ≤ 1 := by
      exact_mod_cast thickenedIndicator_le_one (hδ_pos n) (Fseq k) x
    have hq_nn (x : Ico (0 : ℝ) 1) : 0 ≤ q x := inv_nonneg.mpr (hε.le.trans (le_max_left _ _))
    have hq_le (x : Ico (0 : ℝ) 1) : q x ≤ ε⁻¹ := inv_anti₀ hε (le_max_left _ _)
    have htq_lip := lipschitzWith_mul_of_nonneg_le ht_nn ht_le
      (lipschitzWith_coe_thickenedIndicator (hδ_pos n) (Fseq k))
      hq_nn hq_le (lipschitz_inv_max_exitWeight hε) zero_le_one (inv_nonneg.mpr hε.le)
    have hprod_eq (x : Ico (0 : ℝ) 1) : (t x * q x) * exitWeight x = t x := by
      by_cases hx : x ∈ Metric.thickening (δs n) (Fseq k)
      · obtain ⟨y, hyFk, hxy⟩ := Metric.mem_thickening_iff.mp hx
        have hδ_le : δs n ≤ ε := div_le_self hε.le (by linarith)
        have hxy' : (x : ℝ) - y < ε :=
          (le_abs_self _).trans_lt ((Subtype.dist_eq x y ▸ hxy).trans_le hδ_le)
        have hy_le : (y : ℝ) ≤ 1 - 2 * ε := by
          have h2ε : 2 * ε = ((k : ℝ) + 2)⁻¹ := by simp only [ε]; field_simp
          simpa [h2ε] using hyFk.2
        have hex_ge : ε ≤ exitWeight x := by rw [exitWeight_def]; linarith
        simp only [q, max_eq_right hex_ge, mul_assoc, inv_mul_cancel₀ (hε.trans_le hex_ge).ne',
          mul_one]
      · rw [show t x = 0 from congrArg NNReal.toReal
          (thickenedIndicator_zero (hδ_pos n) (Fseq k) hx), zero_mul, zero_mul]
    simpa only [hprod_eq] using hint_zero (fun x ↦ mul_nonneg (ht_nn x) (hq_nn x))
      (fun x ↦ (mul_le_mul (ht_le x) (hq_le x) (hq_nn x) zero_le_one).trans_eq (one_mul _))
      htq_lip
  have hmono : Monotone Fseq := by
    intro a b hab x hx; refine ⟨hx.1, ?_⟩
    change (x : ℝ) ≤ 1 - ((b : ℝ) + 2)⁻¹
    have hxa : (x : ℝ) ≤ 1 - ((a : ℝ) + 2)⁻¹ := hx.2
    have hinv : ((b : ℝ) + 2)⁻¹ ≤ ((a : ℝ) + 2)⁻¹ :=
      inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 2)
    linarith
  have hiUnion : (⋃ k, Fseq k) = F := by
    refine Subset.antisymm (iUnion_subset fun _ ↦ inter_subset_left) fun x hx ↦ ?_
    obtain ⟨k, hk⟩ := exists_nat_gt ((1 - (x : ℝ))⁻¹)
    refine mem_iUnion.mpr ⟨k, hx, ?_⟩
    change (x : ℝ) ≤ 1 - ((k : ℝ) + 2)⁻¹
    linarith [(inv_le_comm₀ (by positivity : (0 : ℝ) < (k : ℝ) + 2)
      (sub_pos.mpr x.2.2)).mpr (by linarith)]
  have hp := tendsto_measure_iUnion_atTop (μ := ν.toJordanDecomposition.posPart) hmono
  have hn := tendsto_measure_iUnion_atTop (μ := ν.toJordanDecomposition.negPart) hmono
  rw [hiUnion, show ν.toJordanDecomposition.posPart ∘ Fseq =
    ν.toJordanDecomposition.negPart ∘ Fseq from funext hFk_eq] at hp
  rw [hiUnion] at hn
  exact tendsto_nhds_unique hp hn

/-- The exit-weighted norm `ψ` bundled as an `AddGroupNorm` on `SignedMeasure (Ico (0 : ℝ) 1)`. -/
def psiAddGroupNorm : AddGroupNorm (SignedMeasure (Ico (0 : ℝ) 1)) where
  toAddGroupSeminorm := psiSeminorm.toAddGroupSeminorm
  eq_zero_of_map_eq_zero' _ h := psiSeminorm_eq_zero_iff.mp h

@[simp, grind =] theorem psiAddGroupNorm_apply (ν : SignedMeasure (Ico (0 : ℝ) 1)) :
    psiAddGroupNorm ν = psiSeminorm ν := rfl

@[simp] theorem psiSeminorm_signedDiracIco (x : Ico (0 : ℝ) 1) :
    psiSeminorm (signedDiracIco x) = 1 - x :=
  weightedPairing_sSup_signedDiracIco continuous_exitWeight_Ico abs_exitWeight_Ico_le_one
    (exitWeight_mem_Icc_of_mem_Ico x.2).1

/-- Explicit formula for `psiSeminorm` on a difference of two weighted Dirac masses on `[0, 1)`
with ordered locations `(a : ℝ) ≤ b` and ordered weights `1 ≤ m ≤ M`. -/
theorem psiSeminorm_twoDirac_eq {a b : Ico (0 : ℝ) 1} {m M : ℝ}
    (hab : (a : ℝ) ≤ b) (hm : 1 ≤ m) (hmM : m ≤ M) :
    psiSeminorm (M • signedDiracIco a - m • signedDiracIco b) =
      (M - m) * (1 - a) + m * (b - a) * (2 - b) := by
  let ν := M • signedDiracIco a - m • signedDiracIco b
  have ha0 : 0 ≤ (a : ℝ) := a.2.1; have hb1 : (b : ℝ) < 1 := b.2.2
  have ha1 : 0 ≤ 1 - (a : ℝ) := by linarith
  have hb1' : 0 ≤ 1 - (b : ℝ) := by linarith
  have hba0 : 0 ≤ (b : ℝ) - a := sub_nonneg.mpr hab
  have hm0 : 0 ≤ m := by linarith
  have hMm0 : 0 ≤ M - m := sub_nonneg.mpr hmM
  have hM0 : 0 ≤ M := hm0.trans hmM
  have hR0 : 0 ≤ (M - m) * (1 - (a : ℝ)) + m * ((b : ℝ) - a) * (2 - b) := by
    have : 0 ≤ 2 - (b : ℝ) := by linarith
    positivity
  have heval (f : Ico (0 : ℝ) 1 → ℝ) (hf : f ∈ flatTestSet) :
      ∫ᵛ x, f x * exitWeight x ∂[mul ℝ ℝ; ν] =
        M * (f a * (1 - a)) - m * (f b * (1 - b)) := by
    have hint := integrable_mul_variation_of_mem_flatTestSet (f := f) (w := fun x ↦ exitWeight x)
    rw [VectorMeasure.integral_sub_vectorMeasure
      (hint _ hf continuous_exitWeight_Ico abs_exitWeight_Ico_le_one)
      (hint _ hf continuous_exitWeight_Ico abs_exitWeight_Ico_le_one),
      VectorMeasure.integral_smul_vectorMeasure_mul, VectorMeasure.integral_smul_vectorMeasure_mul,
      integral_signedDiracIco, integral_signedDiracIco, exitWeight_def, exitWeight_def]
  refine le_antisymm (psiSeminorm_le_iff.mpr fun f hf ↦ ?_) ?_
  · rw [heval f hf, abs_le]
    have hu0 : 0 ≤ f a := nonneg_of_mem_flatTestSet hf a
    have hu1 : f a ≤ 1 := le_one_of_mem_flatTestSet hf a
    have hlip : |f a - f b| ≤ (b : ℝ) - a := by
      have h := abs_sub_le_of_mem_flatTestSet hf a b
      rwa [abs_sub_comm ((a : ℝ)), abs_of_nonneg hba0] at h
    obtain ⟨hlip1, hlip2⟩ := abs_sub_le_iff.mp hlip
    have hMab : 0 ≤ M * (1 - (a : ℝ)) - m * (1 - b) := by
      rw [show M * (1 - (a : ℝ)) - m * (1 - b) = (M - m) * (1 - a) + m * (b - a) by ring]
      positivity
    have h3 : 0 ≤ m * ((b : ℝ) - a) * 1 := by positivity
    have h4 : 0 ≤ (M - m) * (1 - (a : ℝ)) := by positivity
    refine ⟨?_, ?_⟩
    · rcases le_total (f b) ((b : ℝ) - a) with hvb | hvb
      · have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hvb hb1') hm0
        have h2 : 0 ≤ M * (f a * (1 - (a : ℝ))) := by positivity
        linarith
      · have h1 : M * ((f b - (b - a)) * (1 - (a : ℝ))) ≤ M * (f a * (1 - a)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) ha1) hM0
        have h2 := mul_nonneg hMab (sub_nonneg.mpr hvb)
        have hid : m * (f b * (1 - (b : ℝ))) - M * ((f b - (b - a)) * (1 - a)) =
            m * (b - a) * (1 - b) - (M * (1 - a) - m * (1 - b)) * (f b - (b - a)) := by ring
        linarith
    · have hp1 := mul_nonneg hMab (sub_nonneg.mpr hu1)
      have hp2 := mul_nonneg (mul_nonneg hm0 hb1') (show 0 ≤ (b : ℝ) - a - (f a - f b) by linarith)
      have hid : ((M - m) * (1 - (a : ℝ)) + m * (b - a) * (2 - b)) -
            (M * (f a * (1 - a)) - m * (f b * (1 - b))) =
          (M * (1 - a) - m * (1 - b)) * (1 - f a) +
            m * (1 - b) * ((b - a) - (f a - f b)) := by ring
      linarith
  · let f₀ : Ico (0 : ℝ) 1 → ℝ := fun x ↦ 1 - |(x : ℝ) - a|
    have hf₀ : f₀ ∈ flatTestSet := by
      refine ⟨fun x ↦ ⟨sub_nonneg.mpr (abs_le.mpr ⟨by linarith [x.2.1, a.2.2],
        by linarith [x.2.2, a.2.1]⟩), sub_le_self 1 (abs_nonneg _)⟩,
        lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_⟩
      simp only [f₀, NNReal.coe_one, one_mul, Real.dist_eq, Subtype.dist_eq]
      calc |1 - |(x : ℝ) - a| - (1 - |(y : ℝ) - a|)|
          = |(|(y : ℝ) - a| - |(x : ℝ) - a|)| := by ring_nf
        _ ≤ |((y : ℝ) - a) - ((x : ℝ) - a)| := abs_abs_sub_abs_le _ _
        _ = |(x : ℝ) - y| := by rw [sub_sub_sub_cancel_right, abs_sub_comm]
    have hval : ∫ᵛ x, f₀ x * exitWeight x ∂[mul ℝ ℝ; ν] =
        (M - m) * (1 - a) + m * (b - a) * (2 - b) := by
      rw [heval f₀ hf₀]; simp only [f₀, sub_self, abs_zero, sub_zero, abs_of_nonneg hba0]; ring
    have hle := le_psiSeminorm_of_mem_flatTestSet ν hf₀
    rwa [hval, abs_of_nonneg hR0] at hle

end Papers.arxiv_1903_00797

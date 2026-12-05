module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vishesh Jain, "Quantitative invertibility of random matrices: a combinatorial perspective",
arXiv:1908.11255v3 (2021-09-03), https://arxiv.org/abs/1908.11255, published in Discrete Analysis
2021:10 (doi:10.19086/da.27994, published 2021-09-06). Original paper copyright (c) 2019-2021
Vishesh Jain, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_1908_11255.Defs
public import Papers.arxiv_1908_11255.FourierAntiConc

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.Moments.Variance
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Formal Counterexamples and Non-Vacuity Witnesses

Formal disproofs (under standard Lean axioms only) of three localized discrepancies in Vishesh
Jain, *Quantitative invertibility of random matrices: a combinatorial perspective*
(`arXiv:1908.11255v3`), together with non-vacuity witnesses for centered unit-variance subgaussian
complex laws:

1. **Complex 2D covering** (`main.tex:782–783`, `1130–1131`): `fourPointComplexLaw` witnesses
   `lawLevyConc v μ (2 * r) = 4 * lawLevyConc v μ r`, refuting `ρ_{2R} ≤ 2 ρ_R` on `ℂ`.
2. **Missing Markov binomial factor** (`main.tex:707`): `threePointComplexLaw` refutes the
   single-vector Markov bound without `n.choose ⌊n^(1/10)⌋`.
3. **Literal Theorem 1.1 & Theorem 3.2** (`main.tex:270–278`, `548–555`):
   `stdRealGaussianComplexLaw` satisfies `P(s_n(N_n) ≤ η) > 1 / 2` for arbitrarily small `η > 0`
   at large `n`, refuting the literal inequalities when `α` is unconstrained relative to `C`.
-/

public section
noncomputable section

open Finset Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_1908_11255

open ProbabilityTheory

private lemma isIIDComplexMatrix_pi (μ : Measure ℂ) [IsProbabilityMeasure μ] (n : ℕ) :
    IsIIDComplexMatrix (fun ω : Fin n × Fin n → ℂ ↦ Matrix.of fun i j ↦ ω (i, j))
      μ (Measure.pi fun _ : Fin n × Fin n ↦ μ) := by
  rw [isIIDComplexMatrix_iff]
  exact ⟨fun i j ↦ measurable_pi_apply (i, j), iIndepFun_pi fun _ ↦ aemeasurable_id,
    fun i j ↦ ⟨(measurable_pi_apply (i, j)).aemeasurable,
      (measurePreserving_eval (fun _ : Fin n × Fin n ↦ μ) (i, j)).map_eq⟩⟩
private lemma lawLevyConc_basis_eq {n : ℕ} (hn : 0 < n) {μ : Measure ℂ} [IsProbabilityMeasure μ]
    (r : ℝ) :
    lawLevyConc (fun j : Fin n ↦ if j.1 = 0 then (1 : ℂ) else 0) μ r =
      ⨆ x : ℂ, μ.real {z : ℂ | ‖z - x‖ ≤ r} := by
  rw [lawLevyConc_def, complexLevyConc_def]; congr 1; funext x
  let i0 : Fin n := ⟨0, hn⟩
  have hset : {ω : Fin n → ℂ | ‖(∑ i : Fin n, (if i.1 = 0 then (1 : ℂ) else 0) * ω i) - x‖ ≤ r} =
      (Function.eval i0) ⁻¹' {z : ℂ | ‖z - x‖ ≤ r} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Function.eval]
    rw [Finset.sum_eq_single i0 (fun i _ hi ↦ by simp [show i.1 ≠ 0 from fun h ↦ hi (Fin.ext h)])
      (fun h ↦ absurd (Finset.mem_univ i0) h)]
    simp [i0]
  have hmeas : MeasurableSet {z : ℂ | ‖z - x‖ ≤ r} :=
    (isClosed_le (by fun_prop) continuous_const).measurableSet
  rw [hset, measureReal_def,
    (measurePreserving_eval (fun _ : Fin n ↦ μ) i0).measure_preimage hmeas.nullMeasurableSet,
    ← measureReal_def]

/-! ### 1. Complex 2D covering counterexample -/

section ComplexCoveringCounterexample

/-- Symmetric 4-point complex probability law uniformly supported on `{1, -1, i, -i}`. -/
def fourPointComplexLaw : Measure ℂ :=
  (1 / 4 : ℝ≥0∞) • (Measure.dirac (1 : ℂ) + Measure.dirac (-1 : ℂ) +
    Measure.dirac Complex.I + Measure.dirac (-Complex.I))

/-- Definitional expansion of `fourPointComplexLaw`. -/
theorem fourPointComplexLaw_def :
    fourPointComplexLaw = (1 / 4 : ℝ≥0∞) • (Measure.dirac (1 : ℂ) + Measure.dirac (-1 : ℂ) +
      Measure.dirac Complex.I + Measure.dirac (-Complex.I)) := by rfl

/-- `fourPointComplexLaw` is a probability measure on `ℂ`. -/
theorem fourPointComplexLaw_isProbability : IsProbabilityMeasure fourPointComplexLaw := by
  refine ⟨?_⟩; rw [fourPointComplexLaw_def]
  simp only [smul_apply, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, one_div]
  rw [show (1 : ℝ≥0∞) + 1 + 1 + 1 = 4 by norm_num,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
private lemma fourPointComplexLaw_apply_real {s : Set ℂ} (hs : MeasurableSet s) :
    fourPointComplexLaw.real s = (1 / 4 : ℝ) * (Set.indicator s (1 : ℂ → ℝ) 1 +
      Set.indicator s 1 (-1) + Set.indicator s 1 Complex.I + Set.indicator s 1 (-Complex.I)) := by
  rw [measureReal_def, fourPointComplexLaw_def]
  simp only [smul_apply, add_apply, Measure.dirac_apply' _ hs, smul_eq_mul, one_div,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  have hf : ∀ z : ℂ, Set.indicator s (1 : ℂ → ℝ≥0∞) z ≠ ⊤ := fun z ↦ by
    by_cases hz : z ∈ s <;> simp [hz]
  have hi : ∀ z : ℂ, (Set.indicator s (1 : ℂ → ℝ≥0∞) z).toReal = Set.indicator s (1 : ℂ → ℝ) z :=
    fun z ↦ by by_cases hz : z ∈ s <;> simp [hz]
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hf _, hf _⟩, hf _⟩)
      (hf _), ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hf _, hf _⟩) (hf _),
    ENNReal.toReal_add (hf _) (hf _)]
  simp only [hi]
private lemma integral_fourPointComplexLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℂ → E} (hf : Continuous f) :
    ∫ z, f z ∂fourPointComplexLaw = (1 / 4 : ℝ) • (f 1 + f (-1) + f Complex.I + f (-Complex.I)) :=
  by
  have hi : ∀ c : ℂ, Integrable f (Measure.dirac c) := fun _ ↦ integrable_dirac (by simp)
  rw [fourPointComplexLaw_def, integral_smul_measure,
    integral_add_measure (((hi 1).add_measure (hi (-1))).add_measure (hi Complex.I))
      (hi (-Complex.I)), integral_add_measure ((hi 1).add_measure (hi (-1))) (hi Complex.I),
    integral_add_measure (hi 1) (hi (-1))]
  simp only [integral_dirac' _ _ hf.stronglyMeasurable, one_div, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat]

/-- `fourPointComplexLaw` is a centered, unit-variance complex probability law. -/
theorem fourPointComplexLaw_isCenteredUnitVar :
    IsCenteredUnitVarComplexLaw fourPointComplexLaw := by
  rw [isCenteredUnitVarComplexLaw_def]
  have hi : ∀ c : ℂ, Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) (Measure.dirac c) :=
    fun _ ↦ integrable_dirac (by simp)
  refine ⟨fourPointComplexLaw_isProbability, ?_, ?_, ?_⟩
  · rw [fourPointComplexLaw_def]
    exact ((((hi 1).add_measure (hi (-1))).add_measure (hi Complex.I)).add_measure
      (hi (-Complex.I))).smul_measure (by simp)
  · rw [integral_fourPointComplexLaw (f := fun z : ℂ ↦ z) continuous_id,
      show (1 : ℂ) + (-1) + Complex.I + (-Complex.I) = 0 by ring, smul_zero]
  · rw [integral_fourPointComplexLaw (by fun_prop : Continuous fun z : ℂ ↦ ‖z‖ ^ 2)]
    simp only [norm_one, norm_neg, Complex.norm_I, one_pow, smul_eq_mul]; norm_num

/-- `fourPointComplexLaw` is `2`-subgaussian. -/
theorem fourPointComplexLaw_isSubgaussian : IsSubgaussianComplexLaw fourPointComplexLaw 2 := by
  have : IsProbabilityMeasure fourPointComplexLaw := fourPointComplexLaw_isProbability
  rw [isSubgaussianComplexLaw_iff]; refine ⟨by norm_num, fun t ht ↦ ?_⟩
  by_cases ht1 : 1 ≤ t
  · rw [fourPointComplexLaw_apply_real (isOpen_lt continuous_const continuous_norm).measurableSet]
    have hnot : ∀ z : ℂ, ‖z‖ = 1 → z ∉ {w : ℂ | t < ‖w‖} := fun z hz hmem ↦ by
      simp only [Set.mem_ofPred_eq, hz] at hmem; linarith
    simp only [Set.indicator_of_notMem (hnot 1 norm_one), Set.indicator_of_notMem (hnot (-1)
      (by simp)), Set.indicator_of_notMem (hnot Complex.I Complex.norm_I),
      Set.indicator_of_notMem (hnot (-Complex.I) (by simp)), add_zero, mul_zero]; positivity
  · push Not at ht1
    have hle1 : fourPointComplexLaw.real {z : ℂ | t < ‖z‖} ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    linarith [Real.add_one_le_exp (-t ^ 2 / 4), show t ^ 2 < 1 by nlinarith]

/-- Exact Lévy concentration values for `fourPointComplexLaw` at `r = 3 / 5` and `2 * r = 6 / 5`:
doubling the radius increases the concentration by a factor of `4` (from `1 / 4` to `1`). -/
theorem fourPointComplexLaw_levyConc_doubling_eq_four :
    lawLevyConc (fun _ : Fin 1 ↦ (1 : ℂ)) fourPointComplexLaw ((3 : ℝ) / 5) = 1 / 4 ∧
    lawLevyConc (fun _ : Fin 1 ↦ (1 : ℂ)) fourPointComplexLaw (2 * ((3 : ℝ) / 5)) = 1 := by
  have : IsProbabilityMeasure fourPointComplexLaw := fourPointComplexLaw_isProbability
  have h1 : (fun _ : Fin 1 ↦ (1 : ℂ)) = fun j : Fin 1 ↦ if j.1 = 0 then (1 : ℂ) else 0 := by
    ext j; fin_cases j; simp
  constructor
  · rw [h1, lawLevyConc_basis_eq one_pos]
    refine le_antisymm (ciSup_le fun x ↦ ?_) ?_
    · set B : Set ℂ := {z : ℂ | ‖z - x‖ ≤ (3 : ℝ) / 5}
      change fourPointComplexLaw.real B ≤ 1 / 4
      rw [fourPointComplexLaw_apply_real (isClosed_le (by fun_prop) continuous_const).measurableSet]
      have hd : ∀ a b : ℂ, 2 ≤ ‖a - b‖ ^ 2 → a ∈ B → b ∉ B := fun a b hsq haB hbB ↦ by
        have htri : ‖a - b‖ ≤ ‖a - x‖ + ‖b - x‖ := by
          simpa [sub_sub_sub_cancel_right] using norm_sub_le (a - x) (b - x)
        nlinarith [norm_nonneg (a - b), show ‖a - x‖ ≤ 3 / 5 from haB,
          show ‖b - x‖ ≤ 3 / 5 from hbB]
      have hsq : ∀ a b : ℂ, 2 ≤ (a - b).re ^ 2 + (a - b).im ^ 2 → a ∈ B → b ∉ B := fun a b h ↦
        hd a b (by rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith)
      by_cases h1 : (1 : ℂ) ∈ B
      · rw [Set.indicator_of_mem h1, Set.indicator_of_notMem (hsq 1 (-1) (by simp; norm_num) h1),
          Set.indicator_of_notMem (hsq 1 Complex.I (by simp; norm_num) h1),
          Set.indicator_of_notMem (hsq 1 (-Complex.I) (by simp; norm_num) h1)]; norm_num
      · by_cases h2 : (-1 : ℂ) ∈ B
        · rw [Set.indicator_of_notMem h1, Set.indicator_of_mem h2,
            Set.indicator_of_notMem (hsq (-1) Complex.I (by simp; norm_num) h2),
            Set.indicator_of_notMem (hsq (-1) (-Complex.I) (by simp; norm_num) h2)]; norm_num
        · by_cases h3 : Complex.I ∈ B
          · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, Set.indicator_of_mem h3,
              Set.indicator_of_notMem (hsq Complex.I (-Complex.I) (by simp; norm_num) h3)]; norm_num
          · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, Set.indicator_of_notMem h3]
            by_cases h4 : (-Complex.I) ∈ B <;>
              [rw [Set.indicator_of_mem h4]; rw [Set.indicator_of_notMem h4]] <;> norm_num
    · refine le_trans ?_ (le_ciSup ⟨1, Set.forall_mem_range.mpr fun _ ↦
        (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩ (1 : ℂ))
      rw [fourPointComplexLaw_apply_real (isClosed_le (by fun_prop) continuous_const).measurableSet]
      have hnn : ∀ c : ℂ, (0 : ℝ) ≤ Set.indicator {z : ℂ | ‖z - (1 : ℂ)‖ ≤ (3 : ℝ) / 5} 1 c :=
        fun c ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) c
      rw [Set.indicator_of_mem (show (1 : ℂ) ∈ {z : ℂ | ‖z - (1 : ℂ)‖ ≤ 3 / 5} by simp; norm_num)]
      simp only [Pi.one_apply]; linarith [hnn (-1), hnn Complex.I, hnn (-Complex.I)]
  · refine le_antisymm (lawLevyConc_le_one _ _ _) ?_
    rw [h1, lawLevyConc_basis_eq one_pos]
    refine le_trans ?_ (le_ciSup ⟨1, Set.forall_mem_range.mpr fun _ ↦
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩ (0 : ℂ))
    rw [fourPointComplexLaw_apply_real (isClosed_le (by fun_prop) continuous_const).measurableSet]
    have hin : ∀ z : ℂ, ‖z‖ = 1 → z ∈ {w : ℂ | ‖w - (0 : ℂ)‖ ≤ 2 * ((3 : ℝ) / 5)} := fun z hz ↦ by
      simp only [Set.mem_ofPred_eq, sub_zero, hz]; norm_num
    simp only [Set.indicator_of_mem (hin 1 norm_one), Set.indicator_of_mem (hin (-1) (by simp)),
      Set.indicator_of_mem (hin Complex.I Complex.norm_I),
      Set.indicator_of_mem (hin (-Complex.I) (by simp)), Pi.one_apply]; norm_num

/-- Counterexample refuting the 1D covering inequality `ρ_{2r} ≤ 2 ρ_r` for complex Lévy
concentration on centered unit-variance subgaussian complex laws. -/
theorem exists_lawLevyConc_two_mul_gt_two_mul :
    ∃ (μ : Measure ℂ), IsCenteredUnitVarComplexLaw μ ∧ IsSubgaussianComplexLaw μ 2 ∧
      ∃ (n : ℕ) (v : Fin n → ℂ) (r : ℝ),
        0 < r ∧ 2 * lawLevyConc v μ r < lawLevyConc v μ (2 * r) := by
  refine ⟨fourPointComplexLaw, fourPointComplexLaw_isCenteredUnitVar,
    fourPointComplexLaw_isSubgaussian, 1, fun _ ↦ 1, 3 / 5, by norm_num, ?_⟩
  rw [fourPointComplexLaw_levyConc_doubling_eq_four.1,
    fourPointComplexLaw_levyConc_doubling_eq_four.2]; norm_num

end ComplexCoveringCounterexample

/-! ### 2. Missing Markov binomial factor counterexample -/

section MarkovBinomialCounterexample

/-- Centered unit-variance 3-point complex law putting weight `3 / 4` at `0` and `1 / 8` each at
`2` and `-2`. -/
def threePointComplexLaw : Measure ℂ :=
  (3 / 4 : ℝ≥0∞) • Measure.dirac (0 : ℂ) +
    (1 / 8 : ℝ≥0∞) • (Measure.dirac (2 : ℂ) + Measure.dirac (-2 : ℂ))

/-- Definitional expansion of `threePointComplexLaw`. -/
theorem threePointComplexLaw_def :
    threePointComplexLaw = (3 / 4 : ℝ≥0∞) • Measure.dirac (0 : ℂ) +
      (1 / 8 : ℝ≥0∞) • (Measure.dirac (2 : ℂ) + Measure.dirac (-2 : ℂ)) := by rfl

/-- `threePointComplexLaw` is a probability measure on `ℂ`. -/
theorem threePointComplexLaw_isProbability : IsProbabilityMeasure threePointComplexLaw := by
  refine ⟨?_⟩; rw [threePointComplexLaw_def]
  simp only [add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  rw [show (3 / 4 : ℝ≥0∞) + (1 / 8 : ℝ≥0∞) * (1 + 1) =
      ENNReal.ofReal ((3 / 4 : ℝ) + (1 / 8 : ℝ) * (1 + 1)) by
    rw [ENNReal.ofReal_add (by norm_num) (by norm_num), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_add zero_le_one zero_le_one, ENNReal.ofReal_div_of_pos (by norm_num),
      ENNReal.ofReal_div_of_pos (by norm_num)]; simp,
    show (3 / 4 : ℝ) + (1 / 8 : ℝ) * (1 + 1) = 1 by norm_num, ENNReal.ofReal_one]
private lemma threePointComplexLaw_apply_real {s : Set ℂ} (hs : MeasurableSet s) :
    threePointComplexLaw.real s = (3 / 4 : ℝ) * Set.indicator s 1 0 +
      (1 / 8 : ℝ) * (Set.indicator s 1 2 + Set.indicator s 1 (-2)) := by
  rw [measureReal_def, threePointComplexLaw_def]
  simp only [add_apply, smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul]
  have hf : ∀ z : ℂ, Set.indicator s (1 : ℂ → ℝ≥0∞) z ≠ ⊤ := fun z ↦ by
    by_cases hz : z ∈ s <;> simp [hz]
  have hi : ∀ z : ℂ, (Set.indicator s (1 : ℂ → ℝ≥0∞) z).toReal = Set.indicator s (1 : ℂ → ℝ) z :=
    fun z ↦ by by_cases hz : z ∈ s <;> simp [hz]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (ENNReal.div_ne_top (by norm_num) (by norm_num))
      (hf _)) (ENNReal.mul_ne_top (ENNReal.div_ne_top (by norm_num) (by norm_num))
      (ENNReal.add_ne_top.mpr ⟨hf _, hf _⟩)), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_add (hf _) (hf _)]
  simp only [hi, ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_one]
private lemma integral_threePointComplexLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℂ → E} (hf : Continuous f) :
    ∫ z, f z ∂threePointComplexLaw = (3 / 4 : ℝ) • f 0 + (1 / 8 : ℝ) • (f 2 + f (-2)) := by
  have hi : ∀ c : ℂ, Integrable f (Measure.dirac c) := fun _ ↦ integrable_dirac (by simp)
  rw [threePointComplexLaw_def,
    integral_add_measure ((hi 0).smul_measure (ENNReal.div_ne_top (by norm_num) (by norm_num)))
      (((hi 2).add_measure (hi (-2))).smul_measure
        (ENNReal.div_ne_top (by norm_num) (by norm_num))),
    integral_smul_measure, integral_smul_measure, integral_add_measure (hi 2) (hi (-2))]
  simp only [integral_dirac' _ _ hf.stronglyMeasurable, ENNReal.toReal_div, ENNReal.toReal_ofNat,
    ENNReal.toReal_one]

/-- `threePointComplexLaw` is a centered, unit-variance complex probability law. -/
theorem threePointComplexLaw_isCenteredUnitVar :
    IsCenteredUnitVarComplexLaw threePointComplexLaw := by
  have hi : ∀ c : ℂ, Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) (Measure.dirac c) :=
    fun _ ↦ integrable_dirac (by simp)
  rw [isCenteredUnitVarComplexLaw_def]; refine ⟨threePointComplexLaw_isProbability, ?_, ?_, ?_⟩
  · rw [threePointComplexLaw_def]
    exact ((hi 0).smul_measure (ENNReal.div_ne_top (by norm_num) (by norm_num))).add_measure
      (((hi 2).add_measure (hi (-2))).smul_measure (ENNReal.div_ne_top (by norm_num) (by norm_num)))
  · rw [integral_threePointComplexLaw (f := fun z : ℂ ↦ z) continuous_id,
      show (2 : ℂ) + (-2) = 0 by ring, smul_zero, smul_zero, add_zero]
  · rw [integral_threePointComplexLaw (by fun_prop : Continuous fun z : ℂ ↦ ‖z‖ ^ 2)]
    simp only [norm_zero, norm_neg, Complex.norm_ofNat, smul_eq_mul]; norm_num

/-- `threePointComplexLaw` is `4`-subgaussian. -/
theorem threePointComplexLaw_isSubgaussian : IsSubgaussianComplexLaw threePointComplexLaw 4 := by
  have : IsProbabilityMeasure threePointComplexLaw := threePointComplexLaw_isProbability
  rw [isSubgaussianComplexLaw_iff]; refine ⟨by norm_num, fun t ht ↦ ?_⟩
  by_cases ht2 : 2 ≤ t
  · rw [threePointComplexLaw_apply_real (isOpen_lt continuous_const continuous_norm).measurableSet]
    have hnot : ∀ z : ℂ, ‖z‖ ≤ 2 → z ∉ {w : ℂ | t < ‖w‖} := fun z hz hmem ↦ by
      simp only [Set.mem_ofPred_eq] at hmem; linarith
    simp only [Set.indicator_of_notMem (hnot 0 (by simp)), Set.indicator_of_notMem (hnot 2
      (by simp)), Set.indicator_of_notMem (hnot (-2) (by simp)), add_zero, mul_zero]; positivity
  · push Not at ht2
    have hle1 : threePointComplexLaw.real {z : ℂ | t < ‖z‖} ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    rw [show (4 : ℝ) ^ 2 = 16 by norm_num]
    linarith [Real.add_one_le_exp (-t ^ 2 / 16), show t ^ 2 < 4 by nlinarith]
private lemma threePointComplexLaw_levyConc_basis {n : ℕ} (hn : 0 < n) :
    lawLevyConc (fun j : Fin n ↦ if j.1 = 0 then (1 : ℂ) else 0) threePointComplexLaw
        (3 * ((1 : ℝ) / 6)) = 3 / 4 := by
  have : IsProbabilityMeasure threePointComplexLaw := threePointComplexLaw_isProbability
  rw [show 3 * ((1 : ℝ) / 6) = 1 / 2 by norm_num, lawLevyConc_basis_eq hn]
  refine le_antisymm (ciSup_le fun x ↦ ?_) ?_
  · set B : Set ℂ := {z : ℂ | ‖z - x‖ ≤ (1 : ℝ) / 2}
    change threePointComplexLaw.real B ≤ 3 / 4
    rw [threePointComplexLaw_apply_real (isClosed_le (by fun_prop) continuous_const).measurableSet]
    have hdisj : ∀ a b : ℂ, 2 ≤ ‖a - b‖ → a ∈ B → b ∉ B := fun a b hab haB hbB ↦ by
      have htri : ‖a - b‖ ≤ ‖a - x‖ + ‖b - x‖ := by
        simpa [sub_sub_sub_cancel_right] using norm_sub_le (a - x) (b - x)
      linarith [show ‖a - x‖ ≤ 1 / 2 from haB, show ‖b - x‖ ≤ 1 / 2 from hbB]
    by_cases h0 : (0 : ℂ) ∈ B
    · rw [Set.indicator_of_mem h0, Set.indicator_of_notMem (hdisj 0 2 (by simp) h0),
        Set.indicator_of_notMem (hdisj 0 (-2) (by simp) h0)]; norm_num
    · by_cases h2 : (2 : ℂ) ∈ B
      · rw [Set.indicator_of_notMem h0, Set.indicator_of_mem h2,
          Set.indicator_of_notMem (hdisj 2 (-2) (by norm_num) h2)]; norm_num
      · rw [Set.indicator_of_notMem h0, Set.indicator_of_notMem h2]
        by_cases hm2 : (-2 : ℂ) ∈ B <;>
          [rw [Set.indicator_of_mem hm2]; rw [Set.indicator_of_notMem hm2]] <;> norm_num
  · refine le_trans ?_ (le_ciSup ⟨1, Set.forall_mem_range.mpr fun _ ↦
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩ (0 : ℂ))
    rw [threePointComplexLaw_apply_real (isClosed_le (by fun_prop) continuous_const).measurableSet]
    have hnn : ∀ c : ℂ, (0 : ℝ) ≤ Set.indicator {z : ℂ | ‖z - (0 : ℂ)‖ ≤ (1 : ℝ) / 2} 1 c :=
      fun c ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) c
    rw [Set.indicator_of_mem (show (0 : ℂ) ∈ {z : ℂ | ‖z - (0 : ℂ)‖ ≤ 1 / 2} by simp)]
    simp only [Pi.one_apply]; linarith [hnn 2, hnn (-2)]

/-- Concrete counterexample showing that without the binomial subset-selection factor
`n.choose ⌊n^(1/10)⌋`, the single-vector Markov bound fails on `threePointComplexLaw` at
`n = 2 ^ 41`, `M = 0`, `M₀ = 1 / 6`, and `v' = e₀`. -/
theorem threePointComplexLaw_markov_without_choose_gt :
    let n : ℕ := 2 ^ 41; let M : Matrix (Fin n) (Fin n) ℂ := 0; let M₀ : ℝ := 1 / 6
    let v' : Fin n → ℂ := fun j ↦ if j.1 = 0 then 1 else 0
    let P : Measure (Fin n × Fin n → ℂ) := Measure.pi fun _ : Fin n × Fin n ↦ threePointComplexLaw
    let N : (Fin n × Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ := fun ω i j ↦ ω (i, j)
    IsIIDComplexMatrix N threePointComplexLaw P ∧
    lawLevyConc v' threePointComplexLaw (3 * M₀) = 3 / 4 ∧
    (lawLevyConc v' threePointComplexLaw (3 * M₀)) ^ ((n : ℝ) - (n : ℝ) ^ ((1 : ℝ) / 10)) <
      P.real {ω | ‖WithLp.toLp 2 ((M + N ω) *ᵥ v')‖ ≤ 3 * M₀ * (n : ℝ) ^ ((1 : ℝ) / 20)} := by
  have : IsProbabilityMeasure threePointComplexLaw := threePointComplexLaw_isProbability
  intro n M M₀ v' P N
  have hn_lo : 2 ^ 40 ≤ n := by dsimp [n]; norm_num
  have hn_hi : n ≤ 2 ^ 41 := le_rfl
  clear_value n
  have : IsProbabilityMeasure P := Measure.pi.instIsProbabilityMeasure _
  have hn_pos : 0 < n := lt_of_lt_of_le (by positivity) hn_lo
  have hlevy : lawLevyConc v' threePointComplexLaw (3 * M₀) = 3 / 4 :=
    threePointComplexLaw_levyConc_basis hn_pos
  refine ⟨isIIDComplexMatrix_pi threePointComplexLaw n, hlevy, ?_⟩; rw [hlevy]
  let i0 : Fin n := ⟨0, hn_pos⟩
  have hcol_norm : ∀ ω : Fin n × Fin n → ℂ,
      ‖WithLp.toLp 2 ((M + N ω) *ᵥ v')‖ = Real.sqrt (∑ i : Fin n, ‖ω (i, i0)‖ ^ 2) := fun ω ↦ by
    rw [EuclideanSpace.norm_eq]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [WithLp.ofLp_toLp, show ((M + N ω) *ᵥ v') i = ω (i, i0) by
      rw [show M + N ω = N ω from zero_add (N ω)]; simp only [N, v', Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single i0 (fun j _ hj ↦ by simp [show j.1 ≠ 0 from fun h ↦ hj (Fin.ext h)])
        (fun h ↦ absurd (Finset.mem_univ i0) h)]; simp [i0]]
  have hthresh : (2 : ℝ) ≤ 3 * M₀ * (n : ℝ) ^ ((1 : ℝ) / 20) := by
    have h1 := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hn_lo : (2 : ℝ) ^ (40 : ℕ) ≤ n)
      (by norm_num : (0 : ℝ) ≤ 1 / 20)
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
      show (2 : ℝ) ^ (((40 : ℕ) : ℝ) * ((1 : ℝ) / 20)) = 4 by norm_num] at h1; dsimp [M₀]; linarith
  let colSet : (Fin n → Set ℂ) → Set (Fin n × Fin n → ℂ) :=
    fun S ↦ Set.univ.pi fun p : Fin n × Fin n ↦ if p.2 = i0 then S p.1 else Set.univ
  have hP_col : ∀ S : Fin n → Set ℂ,
      P.real (colSet S) = ∏ i : Fin n, threePointComplexLaw.real (S i) := fun S ↦ by
    rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Finset.prod_eq_single i0 (fun j _ hj ↦ by simp [hj])
      (fun h ↦ absurd (Finset.mem_univ i0) h)]; simp [measureReal_def]
  let E₀ : Set (Fin n × Fin n → ℂ) := colSet (fun _ ↦ {(0 : ℂ)})
  let E₁ : Fin n → Set (Fin n × Fin n → ℂ) :=
    fun k ↦ colSet (fun i ↦ if i = k then {(2 : ℂ), (-2 : ℂ)} else {(0 : ℂ)})
  have hE₁_meas : ∀ k : Fin n, MeasurableSet (E₁ k) := fun k ↦ by
    dsimp only [E₁, colSet]; refine MeasurableSet.univ_pi fun p ↦ ?_
    split_ifs <;> [exact (measurableSet_singleton _).insert _; exact measurableSet_singleton _;
      exact MeasurableSet.univ]
  have hE₀_sub : E₀ ⊆ {ω | ‖WithLp.toLp 2 ((M + N ω) *ᵥ v')‖ ≤
      3 * M₀ * (n : ℝ) ^ ((1 : ℝ) / 20)} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, hcol_norm,
      show ∀ i : Fin n, ω (i, i0) = 0 from fun i ↦ by simpa using hω (i, i0) (Set.mem_univ _),
      norm_zero, zero_pow two_ne_zero, Finset.sum_const_zero, Real.sqrt_zero]; linarith
  have hE₁_sub : ∀ k : Fin n, E₁ k ⊆ {ω | ‖WithLp.toLp 2 ((M + N ω) *ᵥ v')‖ ≤
      3 * M₀ * (n : ℝ) ^ ((1 : ℝ) / 20)} := fun k ω hω ↦ by
    simp only [Set.mem_ofPred_eq, hcol_norm]
    have hk : ω (k, i0) = 2 ∨ ω (k, i0) = -2 := by simpa using hω (k, i0) (Set.mem_univ _)
    have hsum : ∑ i : Fin n, ‖ω (i, i0)‖ ^ 2 = 4 := by
      rw [Finset.sum_eq_single k
        (fun i _ hi ↦ by simp [show ω (i, i0) = 0 by simpa [hi] using hω (i, i0) (Set.mem_univ _)])
        (fun h ↦ absurd (Finset.mem_univ k) h)]
      rcases hk with hk | hk <;> simp [hk] <;> norm_num
    rw [hsum, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; exact hthresh
  have hdisj_E₁ : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)) E₁ := by
    intro k₁ _ k₂ _ hne; change Disjoint (E₁ k₁) (E₁ k₂); rw [Set.disjoint_left]; intro ω h1 h2
    have ha : ω (k₁, i0) = 2 ∨ ω (k₁, i0) = -2 := by simpa using h1 (k₁, i0) (Set.mem_univ _)
    have hb : ω (k₁, i0) = 0 := by simpa [hne] using h2 (k₁, i0) (Set.mem_univ _)
    rcases ha with ha | ha <;> rw [hb] at ha <;> norm_num at ha
  have hdisj_01 : Disjoint E₀ (⋃ k ∈ (Finset.univ : Finset (Fin n)), E₁ k) := by
    rw [Set.disjoint_left]; intro ω h0 h1; rcases Set.mem_iUnion₂.mp h1 with ⟨k, _, hk⟩
    have ha : ω (k, i0) = 0 := by simpa using h0 (k, i0) (Set.mem_univ _)
    have hb : ω (k, i0) = 2 ∨ ω (k, i0) = -2 := by simpa using hk (k, i0) (Set.mem_univ _)
    rcases hb with hb | hb <;> rw [ha] at hb <;> norm_num at hb
  have hprob0 : threePointComplexLaw.real {(0 : ℂ)} = 3 / 4 := by
    rw [threePointComplexLaw_apply_real (measurableSet_singleton 0)]; simp
  have hprob2 : threePointComplexLaw.real {(2 : ℂ), (-2 : ℂ)} = 1 / 4 := by
    rw [threePointComplexLaw_apply_real ((measurableSet_singleton _).insert _),
      Set.indicator_of_notMem (by simp), Set.indicator_of_mem (by simp),
      Set.indicator_of_mem (by simp)]; norm_num
  have hP_E₀ : P.real E₀ = (3 / 4 : ℝ) ^ n :=
    (hP_col fun _ ↦ {(0 : ℂ)}).trans (by simp only [hprob0, Finset.prod_const, Finset.card_fin])
  have hP_E₁ : ∀ k : Fin n, P.real (E₁ k) = (3 / 4 : ℝ) ^ (n - 1) * (1 / 4) := fun k ↦
    (hP_col fun i ↦ if i = k then {(2 : ℂ), (-2 : ℂ)} else {(0 : ℂ)}).trans <| by
      rw [show (∏ i : Fin n, threePointComplexLaw.real
          (if i = k then {(2 : ℂ), (-2 : ℂ)} else {(0 : ℂ)})) =
          ∏ i : Fin n, if i = k then (1 / 4 : ℝ) else 3 / 4 from
        Finset.prod_congr rfl fun i _ ↦ by split_ifs <;> simp [hprob0, hprob2],
        Finset.prod_ite, Finset.filter_eq' Finset.univ k,
        show (Finset.univ.filter fun x : Fin n ↦ x ≠ k) = Finset.univ.erase k by
          ext x; simp [and_comm]]
      simp only [Finset.mem_univ, ↓reduceIte, Finset.prod_const, Finset.card_singleton, pow_one,
        Finset.card_erase_of_mem, Finset.card_fin, mul_comm]
  have hlower : (3 / 4 : ℝ) ^ n * (1 + (n : ℝ) / 3) ≤
      P.real {ω | ‖WithLp.toLp 2 ((M + N ω) *ᵥ v')‖ ≤ 3 * M₀ * (n : ℝ) ^ ((1 : ℝ) / 20)} := by
    have hpow : (3 / 4 : ℝ) ^ n = (3 / 4 : ℝ) ^ (n - 1) * (3 / 4) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn_pos, pow_succ]
    rw [show (3 / 4 : ℝ) ^ n * (1 + (n : ℝ) / 3) =
        (3 / 4 : ℝ) ^ n + (n : ℝ) * ((3 / 4 : ℝ) ^ (n - 1) * (1 / 4)) by rw [hpow]; ring]
    refine le_trans ?_ (measureReal_mono (Set.union_subset hE₀_sub
      (Set.iUnion₂_subset fun k (_ : k ∈ (Finset.univ : Finset (Fin n))) ↦ hE₁_sub k)))
    rw [measureReal_union hdisj_01 (Finset.measurableSet_biUnion _ fun k _ ↦ hE₁_meas k)
        (measure_ne_top P _) (measure_ne_top P _),
      measureReal_biUnion_finset hdisj_E₁ (fun k _ ↦ hE₁_meas k) (fun k _ ↦ measure_ne_top P _),
      hP_E₀]
    simp_rw [hP_E₁]; simp [Finset.sum_const, nsmul_eq_mul]
  have hlhs_le : ((3 : ℝ) / 4) ^ ((n : ℝ) - (n : ℝ) ^ ((1 : ℝ) / 10)) ≤
      (3 / 4 : ℝ) ^ n * (4 / 3 : ℝ) ^ (32 : ℕ) := by
    rw [Real.rpow_sub (by norm_num), Real.rpow_natCast, div_eq_mul_inv,
      ← Real.inv_rpow (by norm_num), show ((3 : ℝ) / 4)⁻¹ = 4 / 3 by norm_num]
    have h1 := Real.rpow_le_rpow (Nat.cast_nonneg n)
      (by exact_mod_cast hn_hi.trans (by norm_num) : (n : ℝ) ≤ (2 : ℝ) ^ (50 : ℕ))
      (by norm_num : (0 : ℝ) ≤ 1 / 10)
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
      show (2 : ℝ) ^ (((50 : ℕ) : ℝ) * ((1 : ℝ) / 10)) = 32 by norm_num] at h1
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
  have hnum : (4 / 3 : ℝ) ^ (32 : ℕ) < 1 + (n : ℝ) / 3 := by
    have hn_ge : (2 : ℝ) ^ (40 : ℕ) ≤ (n : ℝ) := by exact_mod_cast hn_lo
    linarith [show (4 / 3 : ℝ) ^ (32 : ℕ) < 1 + (2 : ℝ) ^ (40 : ℕ) / 3 by norm_num]
  linarith [mul_lt_mul_of_pos_left hnum (by positivity : (0 : ℝ) < (3 / 4 : ℝ) ^ n)]

/-- Refutation of the universal single-vector Markov bound without the binomial subset-selection
factor `n.choose ⌊n^(1/10)⌋`. -/
theorem not_single_vector_markov_without_choose :
    ¬ (∀ (μ : Measure ℂ) [IsProbabilityMeasure μ], IsCenteredUnitVarComplexLaw μ →
        (∃ C : ℝ, IsSubgaussianComplexLaw μ C) →
        ∀ (n : ℕ) [NeZero n] (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
          [IsProbabilityMeasure P] (N : Ω → Matrix (Fin n) (Fin n) ℂ),
          IsIIDComplexMatrix N μ P → ∀ (M : Matrix (Fin n) (Fin n) ℂ) (M₀ : ℝ), 0 < M₀ →
          ∀ (v' : Fin n → ℂ),
            P.real {ω | ‖WithLp.toLp 2 ((M + N ω) *ᵥ v')‖ ≤ 3 * M₀ * (n : ℝ) ^ ((1 : ℝ) / 20)} ≤
              (lawLevyConc v' μ (3 * M₀)) ^ ((n : ℝ) - (n : ℝ) ^ ((1 : ℝ) / 10))) := by
  intro hall
  have : IsProbabilityMeasure threePointComplexLaw := threePointComplexLaw_isProbability
  have : NeZero (2 ^ 41 : ℕ) := ⟨by positivity⟩
  obtain ⟨hIID, _, hgt⟩ := threePointComplexLaw_markov_without_choose_gt
  have hle := hall threePointComplexLaw threePointComplexLaw_isCenteredUnitVar
    ⟨4, threePointComplexLaw_isSubgaussian⟩ (2 ^ 41) (Fin (2 ^ 41) × Fin (2 ^ 41) → ℂ)
    (Measure.pi fun _ : Fin (2 ^ 41) × Fin (2 ^ 41) ↦ threePointComplexLaw)
    (fun ω i j ↦ ω (i, j)) hIID 0 (1 / 6) (by norm_num) (fun j ↦ if j.1 = 0 then 1 else 0)
  linarith

end MarkovBinomialCounterexample

/-! ### 3. Standard real Gaussian embedded in `ℂ` and literal smoothed-analysis disproofs -/

section GaussianSingularValueDisproof

/-- Standard real Gaussian law `N(0, 1)` embedded in `ℂ` along the real axis. -/
def stdRealGaussianComplexLaw : Measure ℂ :=
  (ProbabilityTheory.gaussianReal 0 1).map Complex.ofReal

/-- Definitional expansion of `stdRealGaussianComplexLaw`. -/
theorem stdRealGaussianComplexLaw_def :
    stdRealGaussianComplexLaw = (ProbabilityTheory.gaussianReal 0 1).map Complex.ofReal := by rfl

/-- `stdRealGaussianComplexLaw` is a probability measure on `ℂ`. -/
theorem stdRealGaussianComplexLaw_isProbability : IsProbabilityMeasure stdRealGaussianComplexLaw :=
  (Measure.isProbabilityMeasure_map_iff Complex.continuous_ofReal.measurable.aemeasurable).mpr
    inferInstance
private lemma gaussianReal_sq_integrable_and_integral :
    Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) ∧ ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
  refine ⟨by simpa [id] using (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq, ?_⟩
  have hvar : Var[id; gaussianReal 0 1] = 1 := by simp [variance_id_gaussianReal]
  rw [variance_of_integral_eq_zero aemeasurable_id integral_id_gaussianReal] at hvar
  simpa [id] using hvar

/-- `stdRealGaussianComplexLaw` is a centered, unit-variance complex probability law. -/
theorem stdRealGaussianComplexLaw_isCenteredUnitVar :
    IsCenteredUnitVarComplexLaw stdRealGaussianComplexLaw := by
  have hm : Measurable Complex.ofReal := Complex.continuous_ofReal.measurable
  have hns : AEStronglyMeasurable (fun z : ℂ ↦ ‖z‖ ^ 2) ((gaussianReal 0 1).map Complex.ofReal) :=
    (continuous_norm.pow 2).aestronglyMeasurable
  have hint_id : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable one_le_two
  rw [isCenteredUnitVarComplexLaw_def]; refine ⟨stdRealGaussianComplexLaw_isProbability, ?_, ?_, ?_⟩
  · rw [stdRealGaussianComplexLaw_def, integrable_map_measure hns hm.aemeasurable]
    simpa [Function.comp_def, Complex.norm_real, sq_abs] using
      gaussianReal_sq_integrable_and_integral.1
  · rw [stdRealGaussianComplexLaw_def,
      integral_map hm.aemeasurable (f := fun z : ℂ ↦ z) continuous_id.aestronglyMeasurable,
      show (fun x : ℝ ↦ (x : ℂ)) = fun x ↦ Complex.ofRealCLM x from rfl,
      Complex.ofRealCLM.integral_comp_comm hint_id]; simp [integral_id_gaussianReal]
  · rw [stdRealGaussianComplexLaw_def, integral_map hm.aemeasurable hns]
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact gaussianReal_sq_integrable_and_integral.2

/-- `stdRealGaussianComplexLaw` is `2`-subgaussian. -/
theorem stdRealGaussianComplexLaw_isSubgaussian :
    IsSubgaussianComplexLaw stdRealGaussianComplexLaw 2 := by
  have hsg : HasSubgaussianMGF (id : ℝ → ℝ) 1 (gaussianReal 0 1) :=
    { integrable_exp_mul := fun t ↦ by simpa [id] using integrable_exp_mul_gaussianReal t
      mgf_le := fun t ↦ by rw [mgf_id_gaussianReal]; simp }
  rw [isSubgaussianComplexLaw_iff]; refine ⟨by norm_num, fun t ht ↦ ?_⟩
  rw [stdRealGaussianComplexLaw_def, measureReal_def,
    Measure.map_apply Complex.continuous_ofReal.measurable
      (isOpen_lt continuous_const continuous_norm).measurableSet, ← measureReal_def]
  have hsub : Complex.ofReal ⁻¹' {z : ℂ | t < ‖z‖} ⊆ {x : ℝ | t ≤ x} ∪ {x : ℝ | t ≤ -x} := by
    intro x hx; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Complex.norm_real,
      Real.norm_eq_abs] at hx
    rcases lt_or_ge x 0 with hx0 | hx0
    · exact Or.inr (show t ≤ -x by rw [abs_of_neg hx0] at hx; linarith)
    · exact Or.inl (show t ≤ x by rw [abs_of_nonneg hx0] at hx; linarith)
  have h1 : (gaussianReal 0 1).real {x : ℝ | t ≤ x} ≤ Real.exp (-t ^ 2 / 2) := by
    simpa using hsg.measure_ge_le ht.le
  have h2 : (gaussianReal 0 1).real {x : ℝ | t ≤ -x} ≤ Real.exp (-t ^ 2 / 2) := by
    simpa using hsg.neg.measure_ge_le ht.le
  have hexp : Real.exp (-t ^ 2 / 2) ≤ Real.exp (-t ^ 2 / 4) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg t])
  rw [show (2 : ℝ) ^ 2 = 4 by norm_num]
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans (by linarith)

/-! #### 3a. Householder reflections and orthogonal invariance of standard Gaussian vectors -/

private def stdGaussianVec (m : ℕ) : Measure (Fin m → ℝ) :=
  Measure.pi fun _ : Fin m ↦ gaussianReal 0 1
private instance instIsProbStdGaussianVec (m : ℕ) : IsProbabilityMeasure (stdGaussianVec m) :=
  Measure.pi.instIsProbabilityMeasure _
private instance instSFiniteStdGaussianVec (m : ℕ) : SFinite (stdGaussianVec m) := inferInstance
private def stdGaussianMat (n : ℕ) : Measure (Matrix (Fin n) (Fin n) ℝ) :=
  Measure.pi fun _ : Fin n ↦ stdGaussianVec n
private instance instIsProbStdGaussianMat (n : ℕ) : IsProbabilityMeasure (stdGaussianMat n) :=
  Measure.pi.instIsProbabilityMeasure _
private instance instSFiniteStdGaussianMat (n : ℕ) : SFinite (stdGaussianMat n) := inferInstance
private lemma measurable_dotProduct {α : Type*} {m : ℕ} [MeasurableSpace α]
    {f g : α → Fin m → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a ↦ f a ⬝ᵥ g a) :=
  Finset.measurable_sum _ fun j _ ↦ ((measurable_pi_apply j).comp hf).mul
    ((measurable_pi_apply j).comp hg)
private def householderFun {m : ℕ} (u v : Fin m → ℝ) : Fin m → ℝ :=
  if u = 0 then v else v - ((2 / (u ⬝ᵥ u)) * (u ⬝ᵥ v)) • u
private lemma dotProduct_self_nonneg {m : ℕ} (x : Fin m → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
private lemma dotProduct_self_eq_zero_iff {m : ℕ} {x : Fin m → ℝ} : x ⬝ᵥ x = 0 ↔ x = 0 :=
  ⟨fun h ↦ funext fun i ↦ mul_self_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (x j)).mp h i
        (Finset.mem_univ i)), by rintro rfl; simp⟩
private lemma dotProduct_self_pos_iff {m : ℕ} {x : Fin m → ℝ} : 0 < x ⬝ᵥ x ↔ x ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (dotProduct_self_nonneg x), ne_comm]
  exact not_iff_not.mpr dotProduct_self_eq_zero_iff
private lemma householderFun_involutive {m : ℕ} (u v : Fin m → ℝ) :
    householderFun u (householderFun u v) = v := by
  dsimp only [householderFun]; split_ifs with hu
  · rfl
  · have hpos : u ⬝ᵥ u ≠ 0 := (dotProduct_self_pos_iff.mpr hu).ne'
    rw [show u ⬝ᵥ (v - ((2 / (u ⬝ᵥ u)) * (u ⬝ᵥ v)) • u) = -(u ⬝ᵥ v) by
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]; field_simp [hpos]; ring]
    ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
private lemma householderFun_dotProduct {m : ℕ} (u v w : Fin m → ℝ) :
    householderFun u v ⬝ᵥ householderFun u w = v ⬝ᵥ w := by
  dsimp only [householderFun]; split_ifs with hu
  · rfl
  · have hpos : u ⬝ᵥ u ≠ 0 := (dotProduct_self_pos_iff.mpr hu).ne'
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      dotProduct_comm v u]; field_simp [hpos]; ring
private def householderEquiv {m : ℕ} (u : Fin m → ℝ) : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ) where
  toFun := householderFun u; invFun := householderFun u
  left_inv := householderFun_involutive u; right_inv := householderFun_involutive u
  map_add' x y := by
    dsimp only [householderFun]; split_ifs
    · rfl
    · ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, dotProduct_add]
      ring
  map_smul' c x := by
    dsimp only [householderFun]; split_ifs
    · rfl
    · ext i; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, dotProduct_smul,
        RingHom.id_apply]; ring
private lemma abs_det_householderEquiv {m : ℕ} (u : Fin m → ℝ) :
    |LinearMap.det (householderEquiv u : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ))| = 1 := by
  have hsq : (LinearMap.det (householderEquiv u : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ))) ^ 2 = 1 := by
    rw [sq, ← LinearMap.det_comp,
      show (householderEquiv u : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)).comp
          (householderEquiv u : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)) = LinearMap.id from
        LinearMap.ext fun v ↦ householderFun_involutive u v, LinearMap.det_id]
  rcases sq_eq_one_iff.mp hsq with h | h <;> simp [h]
private lemma measurable_householderFun {m : ℕ} (u : Fin m → ℝ) : Measurable (householderFun u) :=
  (householderEquiv u).toLinearMap.continuous_of_finiteDimensional.measurable
private lemma measurable_householderFun_uncurry {m : ℕ} :
    Measurable (fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦ householderFun p.1 p.2) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  rw [show (fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦ householderFun p.1 p.2 i) =
      fun p ↦ if p ∈ {q : (Fin m → ℝ) × (Fin m → ℝ) | q.1 = 0} then p.2 i
        else p.2 i - ((2 / (p.1 ⬝ᵥ p.1)) * (p.1 ⬝ᵥ p.2)) * p.1 i from
      funext fun p ↦ by
        dsimp only [householderFun]; simp only [Set.mem_ofPred_eq]; split_ifs <;> simp]
  exact Measurable.ite (isClosed_eq continuous_fst continuous_const).measurableSet
    ((measurable_pi_apply i).comp measurable_snd)
    (((measurable_pi_apply i).comp measurable_snd).sub
      (((measurable_const.div (measurable_dotProduct measurable_fst measurable_fst)).mul
        (measurable_dotProduct measurable_fst measurable_snd)).mul
        ((measurable_pi_apply i).comp measurable_fst)))
private lemma measurePreserving_householder {m : ℕ} (u : Fin m → ℝ) :
    MeasurePreserving (householderFun u) (stdGaussianVec m) (stdGaussianVec m) := by
  have hdens : stdGaussianVec m =
      (volume : Measure (Fin m → ℝ)).withDensity (fun x ↦ ∏ i : Fin m, gaussianPDF 0 1 (x i)) := by
    have h1 : gaussianReal 0 1 = (volume : Measure ℝ).withDensity (gaussianPDF 0 1) :=
      gaussianReal_of_var_ne_zero 0 one_ne_zero
    have hsf : SigmaFinite ((volume : Measure ℝ).withDensity (gaussianPDF 0 1)) := by
      rw [← h1]; infer_instance
    dsimp only [stdGaussianVec]; simp_rw [h1]
    rw [@TauCeti.pi_withDensity (Fin m) _ (fun _ ↦ ℝ) _ (fun _ ↦ (volume : Measure ℝ)) _
      (fun _ ↦ gaussianPDF 0 1) (fun _ ↦ measurable_gaussianPDF 0 1) (fun _ ↦ hsf)]; rfl
  have hprod_eq : ∀ x : Fin m → ℝ,
      (∏ i : Fin m, gaussianPDF 0 1 (householderFun u x i)) =
        ∏ i : Fin m, gaussianPDF 0 1 (x i) := fun x ↦ by
    have hexpr : ∀ y : Fin m → ℝ, (∏ i : Fin m, gaussianPDF 0 1 (y i)) =
        ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ m * Real.exp (-(y ⬝ᵥ y) / 2)) := fun y ↦ by
      simp_rw [gaussianPDF_def, gaussianPDFReal_def]
      rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ by positivity]; congr 1
      simp only [NNReal.coe_one, mul_one, sub_zero, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_fin, ← Real.exp_sum]
      congr 2; simp only [dotProduct, ← Finset.sum_div, ← Finset.sum_neg_distrib, sq]
    rw [hexpr, hexpr, householderFun_dotProduct]
  have hvol : MeasurePreserving (householderFun u) (volume : Measure (Fin m → ℝ)) volume := by
    refine ⟨measurable_householderFun u, ?_⟩; ext s hs
    rw [Measure.map_apply (measurable_householderFun u) hs]
    have hpre := Measure.addHaar_preimage_linearEquiv (μ := (volume : Measure (Fin m → ℝ)))
      (householderEquiv u) s
    change volume (householderFun u ⁻¹' s) = _ at hpre
    rw [show (householderEquiv u).symm = householderEquiv u from rfl,
      abs_det_householderEquiv, ENNReal.ofReal_one, one_mul] at hpre; exact hpre
  refine ⟨measurable_householderFun u, ?_⟩; ext s hs
  rw [hdens, Measure.map_apply (measurable_householderFun u) hs,
    withDensity_apply _ (hs.preimage (measurable_householderFun u)), withDensity_apply _ hs]
  have hmeas_rho : Measurable (fun x : Fin m → ℝ ↦ ∏ i : Fin m, gaussianPDF 0 1 (x i)) :=
    Finset.measurable_prod _ fun i _ ↦ (measurable_gaussianPDF 0 1).comp (measurable_pi_apply i)
  exact (setLIntegral_congr_fun (hs.preimage (measurable_householderFun u))
      fun x _ ↦ (hprod_eq x).symm).trans <|
    ((setLIntegral_map hs hmeas_rho (measurable_householderFun u)).symm).trans (by rw [hvol.map_eq])
private def householderSign {m : ℕ} (x : Fin (m + 1) → ℝ) : ℝ :=
  if 0 ≤ x 0 then Real.sqrt (x ⬝ᵥ x) else -Real.sqrt (x ⬝ᵥ x)
private def householderVec {m : ℕ} (x : Fin (m + 1) → ℝ) : Fin (m + 1) → ℝ :=
  x + (householderSign x) • Pi.single 0 1
private lemma householderSign_sq {m : ℕ} (x : Fin (m + 1) → ℝ) :
    householderSign x ^ 2 = x ⬝ᵥ x := by
  dsimp only [householderSign]; split_ifs
  · exact Real.sq_sqrt (dotProduct_self_nonneg x)
  · rw [neg_sq]; exact Real.sq_sqrt (dotProduct_self_nonneg x)
private lemma householderFun_householderVec {m : ℕ} {x : Fin (m + 1) → ℝ} (hx : x ≠ 0) :
    householderFun (householderVec x) x = (-householderSign x) • Pi.single 0 1 := by
  have hx_pos : 0 < x ⬝ᵥ x := dotProduct_self_pos_iff.mpr hx
  have hsign_mul : 0 ≤ householderSign x * x 0 := by
    dsimp only [householderSign]; split_ifs with h0
    · exact mul_nonneg (Real.sqrt_nonneg _) h0
    · exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (Real.sqrt_nonneg _)) (not_le.mp h0).le
  let u := householderVec x
  have hu_dot_x : u ⬝ᵥ x = x ⬝ᵥ x + householderSign x * x 0 := by
    dsimp only [u, householderVec]
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul, single_dotProduct, one_mul]
  have hu_dot_u : u ⬝ᵥ u = 2 * (x ⬝ᵥ x + householderSign x * x 0) := by
    dsimp only [u, householderVec]
    rw [add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      single_dotProduct, dotProduct_single, single_dotProduct]
    simp only [Pi.single_eq_same, mul_one, one_mul]; rw [← sq, householderSign_sq]; ring
  have hu_ne : u ≠ 0 := dotProduct_self_pos_iff.mp (by linarith)
  have hratio : (2 / (u ⬝ᵥ u)) * (u ⬝ᵥ x) = 1 := by
    rw [hu_dot_x, hu_dot_u]; have hne : x ⬝ᵥ x + householderSign x * x 0 ≠ 0 := by linarith
    field_simp [hne]
  dsimp only [householderFun]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu_ne, hratio, one_smul]
  ext i; simp only [householderVec, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
private lemma measurable_householderSign {m : ℕ} : Measurable (householderSign (m := m)) :=
  Measurable.ite (isClosed_le continuous_const (continuous_apply 0)).measurableSet
    (measurable_dotProduct measurable_id measurable_id).sqrt
    (measurable_dotProduct measurable_id measurable_id).sqrt.neg
private lemma measurable_householderVec {m : ℕ} : Measurable (householderVec (m := m)) :=
  measurable_pi_iff.mpr fun i ↦
    (measurable_pi_apply i).add (measurable_householderSign.mul measurable_const)
private lemma map_dotProduct_unit_stdGaussianVec {m : ℕ} {u : Fin (m + 1) → ℝ} (hu : u ⬝ᵥ u = 1) :
    (stdGaussianVec (m + 1)).map (fun r ↦ r ⬝ᵥ u) = gaussianReal 0 1 := by
  have hH_mp := measurePreserving_householder (householderVec u)
  have hHu := householderFun_householderVec (dotProduct_self_pos_iff.mp (by linarith))
  have hs_sq : (-householderSign u) ^ 2 = 1 := by rw [neg_sq, householderSign_sq, hu]
  rw [show (fun r : Fin (m + 1) → ℝ ↦ r ⬝ᵥ u) =
      (fun t : ℝ ↦ (-householderSign u) * t) ∘ (Function.eval 0) ∘
        householderFun (householderVec u) by
      ext r; simp only [Function.comp_apply, Function.eval]
      rw [← householderFun_dotProduct (householderVec u) r u, hHu, dotProduct_smul,
        dotProduct_single, mul_one, smul_eq_mul, mul_comm],
    ← Measure.map_map (by fun_prop) ((measurable_pi_apply 0).comp hH_mp.measurable),
    ← Measure.map_map (measurable_pi_apply 0) hH_mp.measurable, hH_mp.map_eq]
  dsimp only [stdGaussianVec]
  rw [(measurePreserving_eval (fun _ : Fin (m + 1) ↦ gaussianReal 0 1) 0).map_eq]
  rcases sq_eq_one_iff.mp hs_sq with h1 | hm1
  · simp [h1]
  · simp only [hm1, neg_one_mul]; simpa using gaussianReal_map_neg (μ := 0) (v := 1)

/-! #### 3b. Inductive Bartlett–Householder vector, moments, and Chebyshev lower bound -/

private lemma measurePreserving_prod_fiber {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {μ : Measure α} {ν : Measure β} {ρ : Measure γ}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    {Φ : α → β → γ} (hΦ_meas : Measurable (Function.uncurry Φ))
    (hΦ_mp : ∀ a, MeasurePreserving (Φ a) ν ρ) :
    MeasurePreserving (fun p : α × β ↦ (p.1, Φ p.1 p.2)) (μ.prod ν) (μ.prod ρ) := by
  have hmeas : Measurable (fun p : α × β ↦ (p.1, Φ p.1 p.2)) := measurable_fst.prodMk hΦ_meas
  refine ⟨hmeas, ?_⟩; ext S hS
  rw [Measure.map_apply hmeas hS, Measure.prod_apply (hS.preimage hmeas), Measure.prod_apply hS]
  exact lintegral_congr fun a ↦
    (hΦ_mp a).measure_preimage (hS.preimage measurable_prodMk_left).nullMeasurableSet
private lemma measurePreserving_curry_pi {ι₁ ι₂ α : Type*} [Fintype ι₁] [Fintype ι₂]
    [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun f : ι₁ × ι₂ → α ↦ fun i j ↦ f (i, j))
      (Measure.pi fun _ : ι₁ × ι₂ ↦ μ) (Measure.pi fun _ : ι₁ ↦ Measure.pi fun _ : ι₂ ↦ μ) := by
  let e : (ι₁ × ι₂ → α) ≃ᵐ (ι₁ → ι₂ → α) :=
    { toEquiv := Equiv.curry ι₁ ι₂ α
      measurable_toFun := measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
        measurable_pi_apply (i, j)
      measurable_invFun := measurable_pi_iff.mpr fun p ↦
        (measurable_pi_apply p.2).comp (measurable_pi_apply p.1) }
  refine ⟨e.measurable, ?_⟩
  have hcur : Measure.map e.symm (Measure.pi fun _ : ι₁ ↦ Measure.pi fun _ : ι₂ ↦ μ) =
      Measure.pi fun _ : ι₁ × ι₂ ↦ μ := by
    refine (Measure.pi_eq fun t ht ↦ ?_).symm
    rw [Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi ht),
      show e.symm ⁻¹' Set.univ.pi t =
        Set.univ.pi fun i : ι₁ ↦ Set.univ.pi fun j : ι₂ ↦ t (i, j) by ext f; simp [e],
      Measure.pi_pi]
    simp_rw [Measure.pi_pi]; exact (Fintype.prod_prod_type fun p : ι₁ × ι₂ ↦ μ (t p)).symm
  change Measure.map e _ = _
  rw [← hcur, Measure.map_map e.measurable e.symm.measurable,
    show (e : (ι₁ × ι₂ → α) → ι₁ → ι₂ → α) ∘ e.symm = id from funext e.apply_symm_apply,
    Measure.map_id]
private lemma measurePreserving_uncurry_pi {ι₁ ι₂ α : Type*} [Fintype ι₁] [Fintype ι₂]
    [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun f : ι₁ → ι₂ → α ↦ fun p : ι₁ × ι₂ ↦ f p.1 p.2)
      (Measure.pi fun _ : ι₁ ↦ Measure.pi fun _ : ι₂ ↦ μ) (Measure.pi fun _ : ι₁ × ι₂ ↦ μ) := by
  have hcur := measurePreserving_curry_pi (ι₁ := ι₁) (ι₂ := ι₂) μ
  have hmeas : Measurable (fun f : ι₁ → ι₂ → α ↦ fun p : ι₁ × ι₂ ↦ f p.1 p.2) :=
    measurable_pi_iff.mpr fun p ↦ (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  exact ⟨hmeas, by rw [← hcur.map_eq, Measure.map_map hmeas hcur.measurable]; exact Measure.map_id⟩
private lemma measurePreserving_split_rect_cols (k : ℕ) :
    MeasurePreserving
      (fun B' : Fin k → Fin (k + 1) → ℝ ↦
        (fun j : Fin k ↦ B' j 0, fun j : Fin k ↦ fun i : Fin k ↦ B' j i.succ))
      (Measure.pi fun _ : Fin k ↦ stdGaussianVec (k + 1))
      ((stdGaussianVec k).prod (stdGaussianMat k)) := by
  let p : Fin k × Fin (k + 1) → Prop := fun x ↦ x.2 = 0
  let e₁ : {x : Fin k × Fin (k + 1) // p x} ≃ Fin k :=
    { toFun := fun x ↦ x.1.1, invFun := fun j ↦ ⟨(j, 0), rfl⟩,
      left_inv := fun x ↦ Subtype.ext (Prod.ext rfl x.2.symm), right_inv := fun _ ↦ rfl }
  let e₂ : {x : Fin k × Fin (k + 1) // ¬ p x} ≃ Fin k × Fin k :=
    { toFun := fun x ↦ (x.1.1, x.1.2.pred x.2),
      invFun := fun q ↦ ⟨(q.1, q.2.succ), Fin.succ_ne_zero q.2⟩,
      left_inv := fun x ↦ Subtype.ext (Prod.ext rfl (Fin.succ_pred x.1.2 x.2)),
      right_inv := fun q ↦ by simp }
  exact ((measurePreserving_piCongrLeft (fun _ : Fin k ↦ gaussianReal 0 1) e₁).prod
    ((measurePreserving_curry_pi (ι₁ := Fin k) (ι₂ := Fin k) (gaussianReal 0 1)).comp
      (measurePreserving_piCongrLeft (fun _ : Fin k × Fin k ↦ gaussianReal 0 1) e₂))).comp
    ((measurePreserving_piEquivPiSubtypeProd
      (μ := fun _ : Fin k × Fin (k + 1) ↦ gaussianReal 0 1) p).comp
      (measurePreserving_uncurry_pi (ι₁ := Fin k) (ι₂ := Fin (k + 1)) (gaussianReal 0 1)))
private lemma measurePreserving_householder_step (k : ℕ) :
    MeasurePreserving
      (fun C : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ ↦
        let c := C 0; let H := householderFun (householderVec c)
        (c, (fun j : Fin k ↦ H (C j.succ) 0,
          fun j : Fin k ↦ fun i : Fin k ↦ H (C j.succ) i.succ)))
      (stdGaussianMat (k + 1))
      ((stdGaussianVec (k + 1)).prod ((stdGaussianVec k).prod (stdGaussianMat k))) :=
  (((MeasurePreserving.id (stdGaussianVec (k + 1))).prod
    (measurePreserving_split_rect_cols k)).comp
    ((measurePreserving_prod_fiber
      (Φ := fun (c : Fin (k + 1) → ℝ) (B' : Fin k → Fin (k + 1) → ℝ) ↦
        fun j : Fin k ↦ householderFun (householderVec c) (B' j))
      (measurable_pi_iff.mpr fun j ↦ measurable_householderFun_uncurry.comp
        ((measurable_householderVec.comp measurable_fst).prodMk
          ((measurable_pi_apply j).comp measurable_snd)))
      (fun c ↦ measurePreserving_pi (fun _ : Fin k ↦ stdGaussianVec (k + 1))
        (fun _ : Fin k ↦ stdGaussianVec (k + 1))
        (fun _ ↦ measurePreserving_householder (householderVec c)))).comp
      (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ stdGaussianVec (k + 1)) 0)))
private def bartlettSubMat {k : ℕ} (C : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  fun j i ↦ householderFun (householderVec (C 0)) (C j.succ) i.succ
private def bartlettTopRow {k : ℕ} (C : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ) : Fin (k + 1) → ℝ :=
  fun j ↦ householderFun (householderVec (C 0)) (C j.succ) 0
private def bartlettVec : ∀ k : ℕ, Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ → (Fin (k + 1) → ℝ)
  | 0, C => fun _ ↦ (C 0 0)⁻¹
  | k + 1, C =>
    let v' := bartlettVec k (bartlettSubMat C)
    Fin.cons ((bartlettTopRow C ⬝ᵥ v') / householderSign (C 0)) v'
private def bartlettUnit (k : ℕ) (C : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) : Fin (k + 1) → ℝ :=
  let v := bartlettVec k C
  if v = 0 then Pi.single 0 1 else (Real.sqrt (v ⬝ᵥ v))⁻¹ • v
private def bartlettPivot : ∀ k : ℕ, Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ → ℝ
  | 0, C => C 0 0
  | k + 1, C => bartlettPivot k (bartlettSubMat C)
private def bartlettStep (m : ℕ) (p : ℝ × (Fin (m + 2) → ℝ)) : ℝ := 1 + p.1 ^ 2 / (p.2 ⬝ᵥ p.2)
private def bartlettStepLaw (m : ℕ) : Measure (ℝ × (Fin (m + 2) → ℝ)) :=
  (gaussianReal 0 1).prod (stdGaussianVec (m + 2))
private instance instIsProbBartlettStepLaw (m : ℕ) : IsProbabilityMeasure (bartlettStepLaw m) :=
  Measure.prod.instIsProbabilityMeasure _ _
private instance instSFiniteBartlettStepLaw (m : ℕ) : SFinite (bartlettStepLaw m) := inferInstance
private def bartlettTruncLog (m : ℕ) (p : ℝ × (Fin (m + 2) → ℝ)) : ℝ :=
  min (Real.log (bartlettStep m p)) (1 / ((m : ℝ) + 2))
private def bartlettTruncSum : ∀ k : ℕ, Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ → ℝ
  | 0, _ => 0
  | k + 1, C => bartlettTruncSum k (bartlettSubMat C) +
      bartlettTruncLog k (bartlettTopRow C ⬝ᵥ bartlettUnit k (bartlettSubMat C), C 0)
private def bartlettStepMap (k : ℕ) (C : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ × (ℝ × (Fin (k + 2) → ℝ)) :=
  (bartlettSubMat C, (bartlettTopRow C ⬝ᵥ bartlettUnit k (bartlettSubMat C), C 0))
private lemma measurable_bartlettSubMat {k : ℕ} : Measurable (bartlettSubMat (k := k)) :=
  measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun i ↦
    (measurable_pi_apply i.succ).comp (measurable_householderFun_uncurry.comp
      ((measurable_householderVec.comp (measurable_pi_apply 0)).prodMk
        (measurable_pi_apply j.succ)))
private lemma measurable_bartlettTopRow {k : ℕ} : Measurable (bartlettTopRow (k := k)) :=
  measurable_pi_iff.mpr fun j ↦
    (measurable_pi_apply 0).comp (measurable_householderFun_uncurry.comp
      ((measurable_householderVec.comp (measurable_pi_apply 0)).prodMk
        (measurable_pi_apply j.succ)))
private lemma measurable_bartlettPivot : ∀ k : ℕ, Measurable (bartlettPivot k)
  | 0 => (measurable_pi_apply 0).comp (measurable_pi_apply 0)
  | k + 1 => (measurable_bartlettPivot k).comp measurable_bartlettSubMat
private lemma measurable_bartlettVec : ∀ k : ℕ, Measurable (bartlettVec k)
  | 0 => measurable_pi_iff.mpr fun _ ↦ (measurable_bartlettPivot 0).inv
  | k + 1 => by
    have hv' := (measurable_bartlettVec k).comp (measurable_bartlettSubMat (k := k))
    refine measurable_pi_iff.mpr fun i ↦ Fin.cases ?_ (fun j ↦ (measurable_pi_apply j).comp hv') i
    exact (measurable_dotProduct measurable_bartlettTopRow hv').div
      (measurable_householderSign.comp (measurable_pi_apply 0))
private lemma bartlettUnit_dot {k : ℕ} (C : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) :
    bartlettUnit k C ⬝ᵥ bartlettUnit k C = 1 := by
  dsimp only [bartlettUnit]; split_ifs with h0
  · simp [dotProduct_single]
  · have hpos : 0 < bartlettVec k C ⬝ᵥ bartlettVec k C := dotProduct_self_pos_iff.mpr h0
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq,
      inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
private lemma measurable_bartlettUnit (k : ℕ) : Measurable (bartlettUnit k) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  rw [show (fun C : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ ↦ bartlettUnit k C i) =
      fun C ↦ if C ∈ {D : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ | bartlettVec k D = 0}
        then (Pi.single (0 : Fin (k + 1)) (1 : ℝ) : Fin (k + 1) → ℝ) i
        else (Real.sqrt (bartlettVec k C ⬝ᵥ bartlettVec k C))⁻¹ * bartlettVec k C i from
      funext fun C ↦ by
        dsimp only [bartlettUnit]; simp only [Set.mem_ofPred_eq]; split_ifs <;> simp]
  exact Measurable.ite ((measurableSet_singleton 0).preimage (measurable_bartlettVec k))
    measurable_const ((measurable_dotProduct (measurable_bartlettVec k)
      (measurable_bartlettVec k)).sqrt.inv.mul
      ((measurable_pi_apply i).comp (measurable_bartlettVec k)))
private lemma measurable_bartlettTruncLog (m : ℕ) : Measurable (bartlettTruncLog m) :=
  ((measurable_const.add ((measurable_fst.pow_const 2).div
    (measurable_dotProduct measurable_snd measurable_snd))).log).min measurable_const
private lemma bartlettTruncLog_bounds (m : ℕ) (p : ℝ × (Fin (m + 2) → ℝ)) :
    0 ≤ bartlettTruncLog m p ∧ bartlettTruncLog m p ≤ 1 / ((m : ℝ) + 2) :=
  ⟨le_min (Real.log_nonneg (by
      have := div_nonneg (sq_nonneg p.1) (dotProduct_self_nonneg p.2)
      dsimp only [bartlettStep]; linarith)) (by positivity), min_le_right _ _⟩
private lemma measurePreserving_bartlettStepMap (k : ℕ) :
    MeasurePreserving (bartlettStepMap k) (stdGaussianMat (k + 2))
      ((stdGaussianMat (k + 1)).prod (bartlettStepLaw k)) := by
  have hmp1 := ((Measure.measurePreserving_swap (μ := stdGaussianVec (k + 2))
      (ν := stdGaussianMat (k + 1))).prod (MeasurePreserving.id (stdGaussianVec (k + 1)))).comp
    ((measurePreserving_prodAssoc (stdGaussianVec (k + 2)) (stdGaussianMat (k + 1))
      (stdGaussianVec (k + 1))).symm.comp ((MeasurePreserving.id (stdGaussianVec (k + 2))).prod
      (Measure.measurePreserving_swap (μ := stdGaussianVec (k + 1)) (ν := stdGaussianMat (k + 1)))))
  have hmp2 : MeasurePreserving
      (fun q : (Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ × (Fin (k + 2) → ℝ)) × (Fin (k + 1) → ℝ) ↦
        (q.1, q.2 ⬝ᵥ bartlettUnit k q.1.1))
      (((stdGaussianMat (k + 1)).prod (stdGaussianVec (k + 2))).prod (stdGaussianVec (k + 1)))
      (((stdGaussianMat (k + 1)).prod (stdGaussianVec (k + 2))).prod (gaussianReal 0 1)) :=
    measurePreserving_prod_fiber
      (Φ := fun (a : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ × (Fin (k + 2) → ℝ))
          (r : Fin (k + 1) → ℝ) ↦ r ⬝ᵥ bartlettUnit k a.1)
      (measurable_dotProduct measurable_snd
        ((measurable_bartlettUnit k).comp (measurable_fst.comp measurable_fst)))
      (fun a ↦ ⟨measurable_dotProduct measurable_id measurable_const,
        map_dotProduct_unit_stdGaussianVec (bartlettUnit_dot a.1)⟩)
  exact (((MeasurePreserving.id (stdGaussianMat (k + 1))).prod
    (Measure.measurePreserving_swap (μ := stdGaussianVec (k + 2)) (ν := gaussianReal 0 1))).comp
    (measurePreserving_prodAssoc (stdGaussianMat (k + 1)) (stdGaussianVec (k + 2))
      (gaussianReal 0 1))).comp (hmp2.comp (hmp1.comp (measurePreserving_householder_step (k + 1))))
private lemma stdGaussianVec_ae_ne_zero (m : ℕ) : ∀ᵐ x ∂(stdGaussianVec (m + 1)), x ≠ 0 := by
  have h0 : (gaussianReal 0 1) {(0 : ℝ)} = 0 := by
    rw [gaussianReal_apply 0 one_ne_zero, lintegral_singleton]; simp
  rw [ae_iff]; simp only [ne_eq, Decidable.not_not]
  refine measure_mono_null (fun x hx ↦ by simp [Set.mem_ofPred_eq.mp hx] :
    {x : Fin (m + 1) → ℝ | x = 0} ⊆
      ((Function.eval (0 : Fin (m + 1))) : (Fin (m + 1) → ℝ) → ℝ) ⁻¹' {(0 : ℝ)}) ?_
  dsimp only [stdGaussianVec]
  rw [(measurePreserving_eval (fun _ : Fin (m + 1) ↦ gaussianReal 0 1)
    (0 : Fin (m + 1))).measure_preimage (measurableSet_singleton (0 : ℝ)).nullMeasurableSet, h0]
private lemma bartlettPivot_law : ∀ k : ℕ,
    (stdGaussianMat (k + 1)).map (bartlettPivot k) = gaussianReal 0 1
  | 0 => ((measurePreserving_eval (fun _ : Fin 1 ↦ gaussianReal 0 1) 0).comp
      (measurePreserving_eval (fun _ : Fin 1 ↦ stdGaussianVec 1) 0)).map_eq
  | k + 1 => by
    have hmp : MeasurePreserving (bartlettSubMat (k := k)) (stdGaussianMat (k + 2))
        (stdGaussianMat (k + 1)) := measurePreserving_fst.comp (measurePreserving_bartlettStepMap k)
    rw [show bartlettPivot (k + 1) = bartlettPivot k ∘ bartlettSubMat from rfl,
      ← Measure.map_map (measurable_bartlettPivot k) hmp.measurable, hmp.map_eq, bartlettPivot_law]
private lemma bartlettVec_ae_spec : ∀ k : ℕ,
    ∀ᵐ C ∂(stdGaussianMat (k + 1)),
      bartlettPivot k C ≠ 0 ∧ 0 < bartlettVec k C ⬝ᵥ bartlettVec k C ∧
      (Cᵀ *ᵥ bartlettVec k C) ⬝ᵥ (Cᵀ *ᵥ bartlettVec k C) = 1 ∧
      (bartlettPivot k C ^ 2)⁻¹ * Real.exp (bartlettTruncSum k C) ≤
        bartlettVec k C ⬝ᵥ bartlettVec k C
  | 0 => by
    filter_upwards [(measurePreserving_eval (fun _ : Fin 1 ↦ stdGaussianVec 1)
      0).quasiMeasurePreserving.ae (stdGaussianVec_ae_ne_zero 0)] with C hC
    have h0 : C 0 0 ≠ 0 := fun h ↦ hC (funext fun i ↦ by fin_cases i; exact h)
    refine ⟨h0, by simp [bartlettVec, dotProduct, mul_self_pos.mpr (inv_ne_zero h0)],
      by simp [bartlettVec, Matrix.mulVec, dotProduct]; field_simp [h0],
      by simp [bartlettPivot, bartlettTruncSum, bartlettVec, dotProduct, sq]⟩
  | k + 1 => by
    filter_upwards [(measurePreserving_householder_step (k + 1)).quasiMeasurePreserving.ae
      ((Measure.quasiMeasurePreserving_fst.ae (stdGaussianVec_ae_ne_zero (k + 1))).and
        ((Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd).ae
          (bartlettVec_ae_spec k)))] with C ⟨hc_ne', hpiv_ne, hv'_pos, hv'_norm, hv'_lb⟩
    set c := C 0; set r := bartlettTopRow C; set C' := bartlettSubMat C
    set v' := bartlettVec k C'; set v0 := (r ⬝ᵥ v') / householderSign c
    change c ≠ 0 at hc_ne'; change bartlettPivot k C' ≠ 0 at hpiv_ne
    change 0 < v' ⬝ᵥ v' at hv'_pos; change (C'ᵀ *ᵥ v') ⬝ᵥ (C'ᵀ *ᵥ v') = 1 at hv'_norm
    change (bartlettPivot k C' ^ 2)⁻¹ * Real.exp (bartlettTruncSum k C') ≤ v' ⬝ᵥ v' at hv'_lb
    have hdot_cons : bartlettVec (k + 1) C ⬝ᵥ bartlettVec (k + 1) C = v0 ^ 2 + v' ⬝ᵥ v' := by
      simp [bartlettVec, v0, v', r, C', c, dotProduct, Fin.sum_univ_succ, sq]
    refine ⟨hpiv_ne, by rw [hdot_cons]; linarith [sq_nonneg v0], ?_, ?_⟩
    · have hH_mulVec : householderFun (householderVec c) (Cᵀ *ᵥ bartlettVec (k + 1) C) =
          Fin.cons 0 (C'ᵀ *ᵥ v') := by
        have hlin : Cᵀ *ᵥ bartlettVec (k + 1) C = v0 • c + ∑ j : Fin (k + 1), v' j • C j.succ := by
          ext i; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
          simp only [bartlettVec, Matrix.transpose_apply, Fin.cons_zero, Fin.cons_succ,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, c, r, C', v', v0]
          exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun j _ ↦ mul_comm _ _)
        rw [show householderFun (householderVec c) (Cᵀ *ᵥ bartlettVec (k + 1) C) =
            v0 • householderFun (householderVec c) c +
              ∑ j : Fin (k + 1), v' j • householderFun (householderVec c) (C j.succ) by
          change householderEquiv (householderVec c) (Cᵀ *ᵥ bartlettVec (k + 1) C) = _
          rw [hlin, map_add, map_smul, map_sum]; simp only [map_smul]; rfl,
          householderFun_householderVec hc_ne']
        have hsign_ne : householderSign c ≠ 0 := fun hs0 ↦
          hc_ne' (dotProduct_self_eq_zero_iff.mp (by rw [← householderSign_sq c, hs0]; norm_num))
        ext i; refine Fin.cases ?_ (fun l ↦ ?_) i
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
            Pi.single_eq_same, mul_one, Fin.cons_zero, v0]
          rw [show (∑ j : Fin (k + 1), v' j * householderFun (householderVec c) (C j.succ) 0) =
              r ⬝ᵥ v' from Finset.sum_congr rfl fun j _ ↦ mul_comm _ _]
          field_simp [hsign_ne]; ring
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
            Pi.single_eq_of_ne (Fin.succ_ne_zero l), mul_zero, zero_add, Fin.cons_succ,
            Matrix.mulVec, Matrix.transpose_apply, dotProduct, C', bartlettSubMat, c]
          exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      rw [← householderFun_dotProduct (householderVec c), hH_mulVec,
        show Fin.cons (0 : ℝ) (C'ᵀ *ᵥ v') ⬝ᵥ Fin.cons (0 : ℝ) (C'ᵀ *ᵥ v') =
          (C'ᵀ *ᵥ v') ⬝ᵥ (C'ᵀ *ᵥ v') by simp [dotProduct, Fin.sum_univ_succ]]; exact hv'_norm
    · have hdot_u : r ⬝ᵥ bartlettUnit k C' = (Real.sqrt (v' ⬝ᵥ v'))⁻¹ * (r ⬝ᵥ v') := by
        rw [show bartlettUnit k C' = (Real.sqrt (v' ⬝ᵥ v'))⁻¹ • v' from
          ite_eq_right_iff.mpr fun h ↦ absurd h (dotProduct_self_pos_iff.mp hv'_pos),
          dotProduct_smul, smul_eq_mul]
      have hstep_eq : bartlettVec (k + 1) C ⬝ᵥ bartlettVec (k + 1) C =
          (v' ⬝ᵥ v') * bartlettStep k (r ⬝ᵥ bartlettUnit k C', c) := by
        dsimp only [bartlettStep]
        rw [hdot_cons, hdot_u, div_pow, householderSign_sq, mul_pow, inv_pow,
          Real.sq_sqrt hv'_pos.le]
        have hcc_ne : c ⬝ᵥ c ≠ 0 := (dotProduct_self_pos_iff.mpr hc_ne').ne'
        field_simp [hv'_pos.ne', hcc_ne]; ring
      have hstep_pos : 0 < bartlettStep k (r ⬝ᵥ bartlettUnit k C', c) := by
        have := div_nonneg (sq_nonneg (r ⬝ᵥ bartlettUnit k C')) (dotProduct_self_nonneg c)
        dsimp only [bartlettStep]; linarith
      rw [bartlettPivot, bartlettTruncSum, Real.exp_add, ← mul_assoc, hstep_eq]
      exact mul_le_mul hv'_lb
        ((Real.exp_le_exp.mpr (min_le_left _ _)).trans_eq (Real.exp_log hstep_pos))
        (Real.exp_pos _).le hv'_pos.le
private lemma gaussianReal_abs_ge_one_ge :
    (1 / 32 : ℝ) ≤ (gaussianReal 0 1).real {z : ℝ | 1 ≤ |z|} := by
  have hpdf_lb : ∀ x ∈ Set.Icc (1 : ℝ) 2, (1 / 32 : ℝ) ≤ gaussianPDFReal 0 1 x := fun x hx ↦ by
    rw [gaussianPDFReal_def]; simp only [NNReal.coe_one, mul_one, sub_zero]
    have hinv_ge : (1 / 4 : ℝ) ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
      rw [one_div]; exact inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_le_left (by norm_num) |>.mpr (by linarith [Real.pi_lt_four]))
    have he2 : Real.exp 2 ≤ 8 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    have hexp_ge : (1 / 8 : ℝ) ≤ Real.exp (-x ^ 2 / 2) :=
      (show (1 / 8 : ℝ) ≤ Real.exp (-2) by
        rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos 2) he2).trans
        (Real.exp_le_exp.mpr (by nlinarith [hx.1, hx.2]))
    nlinarith [Real.exp_pos (-x ^ 2 / 2)]
  have hmeas_Icc : ENNReal.ofReal (1 / 32 : ℝ) ≤ (gaussianReal 0 1) (Set.Icc (1 : ℝ) 2) := by
    rw [gaussianReal_apply 0 one_ne_zero]
    exact (show ENNReal.ofReal (1 / 32 : ℝ) = ∫⁻ _ in Set.Icc (1 : ℝ) 2,
        ENNReal.ofReal (1 / 32 : ℝ) ∂volume by rw [setLIntegral_const, Real.volume_Icc]; norm_num
      ).trans_le <| setLIntegral_mono' measurableSet_Icc fun x hx ↦ by
        rw [gaussianPDF_def]; exact ENNReal.ofReal_le_ofReal (hpdf_lb x hx)
  refine (show (1 / 32 : ℝ) ≤ (gaussianReal 0 1).real (Set.Icc (1 : ℝ) 2) by
    rw [measureReal_def, ← ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 32)]
    exact ENNReal.toReal_mono (measure_ne_top _ _) hmeas_Icc).trans (measureReal_mono fun z hz ↦ by
      simp only [Set.mem_ofPred_eq]; rw [abs_of_nonneg (by linarith [hz.1])]; exact hz.1)
private lemma stdGaussianVec_dotProduct_le_prob (m : ℕ) :
    (1 / 2 : ℝ) ≤
      (stdGaussianVec (m + 2)).real {y : Fin (m + 2) → ℝ | y ⬝ᵥ y ≤ 2 * ((m : ℝ) + 2)} := by
  have hcoord : ∀ i : Fin (m + 2),
      Integrable (fun y : Fin (m + 2) → ℝ ↦ y i * y i) (stdGaussianVec (m + 2)) ∧
      ∫ y : Fin (m + 2) → ℝ, (y i * y i) ∂(stdGaussianVec (m + 2)) = 1 := fun i ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin (m + 2) ↦ gaussianReal 0 1) i
    have hsq : ∀ y : Fin (m + 2) → ℝ, y i * y i = (fun x : ℝ ↦ x ^ 2) (Function.eval i y) :=
      fun y ↦ (sq (y i)).symm
    refine ⟨by dsimp only [stdGaussianVec]; simpa only [Function.comp_def, id, ← hsq] using
        ((memLp_id_gaussianReal (μ := 0) (v := 1) 2).comp_measurePreserving hmp).integrable_sq, ?_⟩
    dsimp only [stdGaussianVec]; simp_rw [hsq]
    rw [← integral_map hmp.measurable.aemeasurable (continuous_pow 2).aestronglyMeasurable,
      hmp.map_eq]; exact gaussianReal_sq_integrable_and_integral.2
  have hsum_int : ∀ s : Finset (Fin (m + 2)),
      Integrable (fun y : Fin (m + 2) → ℝ ↦ ∑ i ∈ s, y i * y i) (stdGaussianVec (m + 2)) ∧
      ∫ y : Fin (m + 2) → ℝ, (∑ i ∈ s, y i * y i) ∂(stdGaussianVec (m + 2)) = (s.card : ℝ) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
      refine ⟨(hcoord a).1.add ih.1, ?_⟩
      rw [integral_add (hcoord a).1 ih.1, (hcoord a).2, ih.2]; ring
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun y ↦ dotProduct_self_nonneg y) (hsum_int Finset.univ).1
    (2 * ((m : ℝ) + 2))
  rw [show ∫ y : Fin (m + 2) → ℝ, (y ⬝ᵥ y) ∂(stdGaussianVec (m + 2)) = (m : ℝ) + 2 by
    simpa [dotProduct] using (hsum_int Finset.univ).2] at hmarkov
  have hge_le : (stdGaussianVec (m + 2)).real
      {y : Fin (m + 2) → ℝ | 2 * ((m : ℝ) + 2) ≤ y ⬝ᵥ y} ≤ 1 / 2 := by
    nlinarith [show (0 : ℝ) < (m : ℝ) + 2 by positivity]
  have hadd : (stdGaussianVec (m + 2)).real {y | y ⬝ᵥ y ≤ 2 * ((m : ℝ) + 2)} +
      (stdGaussianVec (m + 2)).real {y | y ⬝ᵥ y ≤ 2 * ((m : ℝ) + 2)}ᶜ = 1 := by
    rw [← measureReal_union disjoint_compl_right
      (isClosed_le (by fun_prop) continuous_const).measurableSet.compl,
      Set.union_compl_self, probReal_univ]
  linarith [measureReal_mono (show {y : Fin (m + 2) → ℝ | y ⬝ᵥ y ≤ 2 * ((m : ℝ) + 2)}ᶜ ⊆
      {y : Fin (m + 2) → ℝ | 2 * ((m : ℝ) + 2) ≤ y ⬝ᵥ y} from fun y hy ↦ by
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hy ⊢; exact hy.le)
    (measure_ne_top (stdGaussianVec (m + 2)) _)]
private lemma bartlettTruncLog_integral_ge (m : ℕ) :
    (1 / 256 : ℝ) / ((m : ℝ) + 2) ≤ ∫ p, bartlettTruncLog m p ∂(bartlettStepLaw m) := by
  let A : Set ℝ := {z : ℝ | 1 ≤ |z|}
  let B : Set (Fin (m + 2) → ℝ) := {y : Fin (m + 2) → ℝ | y ⬝ᵥ y ≤ 2 * ((m : ℝ) + 2)}
  have hAB : MeasurableSet (A ×ˢ B) :=
    (isClosed_le continuous_const continuous_abs).measurableSet.prod
      (isClosed_le (by fun_prop) continuous_const).measurableSet
  have hint : Integrable (bartlettTruncLog m) (bartlettStepLaw m) :=
    Integrable.of_bound (measurable_bartlettTruncLog m).aestronglyMeasurable (1 / ((m : ℝ) + 2))
      (Filter.Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (bartlettTruncLog_bounds m p).1]
        exact (bartlettTruncLog_bounds m p).2)
  have hae_le : (fun p ↦ (A ×ˢ B).indicator (fun _ ↦ 1 / (4 * ((m : ℝ) + 2))) p)
      ≤ᵐ[bartlettStepLaw m] bartlettTruncLog m := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (stdGaussianVec_ae_ne_zero (m + 1))]
      with p hp2
    by_cases hp : p ∈ A ×ˢ B
    · simp only [Set.indicator_of_mem hp]; have hm : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      refine le_min ?_ (by rw [div_le_div_iff₀ (by positivity) hm]; linarith)
      have hdot_pos : 0 < p.2 ⬝ᵥ p.2 := dotProduct_self_pos_iff.mpr hp2
      have hz_sq : (1 : ℝ) ≤ p.1 ^ 2 := by nlinarith [show (1 : ℝ) ≤ |p.1| from hp.1, sq_abs p.1]
      have hratio : 1 / (2 * ((m : ℝ) + 2)) ≤ p.1 ^ 2 / (p.2 ⬝ᵥ p.2) := by
        rw [div_le_div_iff₀ (by positivity) hdot_pos]
        nlinarith [show p.2 ⬝ᵥ p.2 ≤ 2 * ((m : ℝ) + 2) from hp.2]
      set t : ℝ := 1 / (2 * ((m : ℝ) + 2)); have hpos1 : 0 < 1 + t := by positivity
      have ht_le1 : t ≤ 1 := by dsimp only [t]; rw [div_le_one (by positivity)]; linarith
      have h2 : t / 2 ≤ 1 - (1 + t)⁻¹ := by
        rw [show 1 - (1 + t)⁻¹ = t / (1 + t) by field_simp [hpos1.ne']; ring,
          div_le_div_iff₀ zero_lt_two hpos1]; nlinarith [show 0 < t by positivity]
      exact ((show t / 2 = 1 / (4 * ((m : ℝ) + 2)) by dsimp only [t]; field_simp [hm.ne']; ring) ▸
        h2.trans (Real.one_sub_inv_le_log_of_pos hpos1)).trans
        (Real.log_le_log (by positivity) (by dsimp only [bartlettStep]; linarith))
    · simp only [Set.indicator_of_notMem hp]; exact (bartlettTruncLog_bounds m p).1
  have hmono := integral_mono_ae ((integrable_const _).indicator hAB) hint hae_le
  rw [integral_indicator_const _ hAB, smul_eq_mul] at hmono
  have hprod_prob : (1 / 64 : ℝ) ≤ (bartlettStepLaw m).real (A ×ˢ B) := by
    rw [measureReal_def, bartlettStepLaw, Measure.prod_prod, ENNReal.toReal_mul,
      ← measureReal_def, ← measureReal_def]
    nlinarith [gaussianReal_abs_ge_one_ge, stdGaussianVec_dotProduct_le_prob m]
  exact ((show (1 / 256 : ℝ) / ((m : ℝ) + 2) = (1 / 64 : ℝ) * (1 / (4 * ((m : ℝ) + 2))) by
    have hm : (m : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hm]; ring) ▸ mul_le_mul_of_nonneg_right hprod_prob (by positivity)).trans hmono
private lemma bartlettTruncSum_moments : ∀ k : ℕ,
    MemLp (bartlettTruncSum k) 2 (stdGaussianMat (k + 1)) ∧
    (1 / 256 : ℝ) * (Real.log ((k : ℝ) + 2) - Real.log 2) ≤
      ∫ C, bartlettTruncSum k C ∂(stdGaussianMat (k + 1)) ∧
    Var[bartlettTruncSum k; stdGaussianMat (k + 1)] ≤ 1 - 1 / ((k : ℝ) + 1)
  | 0 => ⟨memLp_const 0, by simp [bartlettTruncSum],
      by rw [show bartlettTruncSum 0 = 0 from rfl, variance_zero]; norm_num⟩
  | k + 1 => by
    obtain ⟨hmem_k, hmean_k, hvar_k⟩ := bartlettTruncSum_moments k
    have hW_mem : MemLp (bartlettTruncLog k) 2 (bartlettStepLaw k) :=
      MemLp.of_bound (measurable_bartlettTruncLog k).aestronglyMeasurable (1 / ((k : ℝ) + 2))
        (Filter.Eventually.of_forall fun p ↦ by
          rw [Real.norm_of_nonneg (bartlettTruncLog_bounds k p).1]
          exact (bartlettTruncLog_bounds k p).2)
    have hmp := measurePreserving_bartlettStepMap k
    have hfst := measurePreserving_fst (μ := stdGaussianMat (k + 1)) (ν := bartlettStepLaw k)
    have hsnd := measurePreserving_snd (μ := stdGaussianMat (k + 1)) (ν := bartlettStepLaw k)
    let g : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ × (ℝ × (Fin (k + 2) → ℝ)) → ℝ :=
      fun p ↦ bartlettTruncSum k p.1 + bartlettTruncLog k p.2
    have hsum_mem : MemLp g 2 ((stdGaussianMat (k + 1)).prod (bartlettStepLaw k)) :=
      (hmem_k.comp_measurePreserving hfst).add (hW_mem.comp_measurePreserving hsnd)
    refine ⟨(show bartlettTruncSum (k + 1) = g ∘ bartlettStepMap k from rfl) ▸
        hsum_mem.comp_measurePreserving hmp, ?_, ?_⟩
    · have hint_eq : ∫ C, bartlettTruncSum (k + 1) C ∂(stdGaussianMat (k + 2)) =
          (∫ C', bartlettTruncSum k C' ∂(stdGaussianMat (k + 1))) +
            (∫ p, bartlettTruncLog k p ∂(bartlettStepLaw k)) := by
        have h1 : ∫ C, g (bartlettStepMap k C) ∂(stdGaussianMat (k + 2)) =
            ∫ p, g p ∂((stdGaussianMat (k + 1)).prod (bartlettStepLaw k)) := by
          rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
            (hmp.map_eq.symm ▸ hsum_mem.aestronglyMeasurable)]
        have h2 : ∫ p, (bartlettTruncSum k ∘ Prod.fst) p
              ∂((stdGaussianMat (k + 1)).prod (bartlettStepLaw k)) =
            ∫ C', bartlettTruncSum k C' ∂(stdGaussianMat (k + 1)) := by
          conv_rhs => rw [← hfst.map_eq]
          exact (integral_map measurable_fst.aemeasurable
            (hfst.map_eq.symm ▸ hmem_k.aestronglyMeasurable)).symm
        have h3 : ∫ p, (bartlettTruncLog k ∘ Prod.snd) p
              ∂((stdGaussianMat (k + 1)).prod (bartlettStepLaw k)) =
            ∫ p, bartlettTruncLog k p ∂(bartlettStepLaw k) := by
          conv_rhs => rw [← hsnd.map_eq]
          exact (integral_map measurable_snd.aemeasurable
            (hsnd.map_eq.symm ▸ hW_mem.aestronglyMeasurable)).symm
        change ∫ C, g (bartlettStepMap k C) ∂(stdGaussianMat (k + 2)) = _; rw [h1]
        exact (integral_add ((hmem_k.comp_measurePreserving hfst).integrable one_le_two)
          ((hW_mem.comp_measurePreserving hsnd).integrable one_le_two)).trans
          (congrArg₂ (· + ·) h2 h3)
      have hlog_step : Real.log (((k + 1 : ℕ) : ℝ) + 2) - Real.log ((k : ℝ) + 2) ≤
          1 / ((k : ℝ) + 2) := by
        have h2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        have h3 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + 2 := by positivity
        rw [← Real.log_div h3.ne' h2.ne']
        have hsub : (((k + 1 : ℕ) : ℝ) + 2) / ((k : ℝ) + 2) - 1 = 1 / ((k : ℝ) + 2) := by
          push_cast; field_simp [h2.ne']; ring
        linarith [Real.log_le_sub_one_of_pos (div_pos h3 h2)]
      rw [hint_eq]
      have hdiv : (1 / 256 : ℝ) * (1 / ((k : ℝ) + 2)) = (1 / 256 : ℝ) / ((k : ℝ) + 2) := by ring
      linarith [bartlettTruncLog_integral_ge k,
        mul_le_mul_of_nonneg_left hlog_step (by norm_num : (0 : ℝ) ≤ 1 / 256)]
    · have hvar_eq : Var[bartlettTruncSum (k + 1); stdGaussianMat (k + 2)] =
          Var[bartlettTruncSum k; stdGaussianMat (k + 1)] +
            Var[bartlettTruncLog k; bartlettStepLaw k] := by
        change Var[fun C ↦ g (bartlettStepMap k C); stdGaussianMat (k + 2)] = _
        rw [hmp.variance_fun_comp hsum_mem.aestronglyMeasurable.aemeasurable]
        exact variance_add_prod hmem_k hW_mem
      have hvar_W : Var[bartlettTruncLog k; bartlettStepLaw k] ≤ (1 / ((k : ℝ) + 2)) ^ 2 :=
        (variance_le_expectation_sq hW_mem.aestronglyMeasurable).trans
          ((integral_mono hW_mem.integrable_sq (integrable_const _) fun p ↦
            pow_le_pow_left₀ (bartlettTruncLog_bounds k p).1 (bartlettTruncLog_bounds k p).2 2
            ).trans_eq (by simp))
      have htele : (1 / ((k : ℝ) + 2)) ^ 2 ≤ 1 / ((k : ℝ) + 1) - 1 / (((k + 1 : ℕ) : ℝ) + 1) := by
        have h1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have h2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        push_cast; rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring, one_div, one_div, inv_pow,
          show ((k : ℝ) + 1)⁻¹ - ((k : ℝ) + 2)⁻¹ = (((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹ by
            field_simp [h1.ne', h2.ne']; ring]
        exact inv_anti₀ (by positivity) (by nlinarith)
      rw [hvar_eq]; linarith
private lemma bartlettMat_prob_ge_gt_half (R : ℝ) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      (1 / 2 : ℝ) < (stdGaussianMat (k + 1)).real {C | R ≤ bartlettVec k C ⬝ᵥ bartlettVec k C} := by
  let L : ℝ := max 10 (2 * Real.log (4 * max R 1))
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (2 * Real.exp (256 * L)); refine ⟨k₀, fun k hk ↦ ?_⟩
  obtain ⟨hmem, hmean_log, hvar_le_sub⟩ := bartlettTruncSum_moments k
  set μk := ∫ C, bartlettTruncSum k C ∂(stdGaussianMat (k + 1))
  have hmean_ge : L ≤ μk := by
    have hk_gt : 2 * Real.exp (256 * L) < (k : ℝ) + 2 := by linarith [Nat.cast_le (α := ℝ).mpr hk]
    have hlog := Real.log_lt_log (Real.exp_pos _)
      (by linarith : Real.exp (256 * L) < ((k : ℝ) + 2) / 2)
    rw [Real.log_exp, Real.log_div (by positivity) two_ne_zero] at hlog; linarith
  have hvar_le : Var[bartlettTruncSum k; stdGaussianMat (k + 1)] ≤ 1 := by
    linarith [show (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) by positivity]
  have hL_ge10 : (10 : ℝ) ≤ L := le_max_left _ _; have hmean_pos : 0 < μk := by linarith
  have hcheb : (stdGaussianMat (k + 1)).real {C | bartlettTruncSum k C ≤ μk / 2} < 1 / 4 := by
    have hsub : {C | bartlettTruncSum k C ≤ μk / 2} ⊆
        {C | μk / 2 ≤ |bartlettTruncSum k C - μk|} := fun C hC ↦ by
      simp only [Set.mem_ofPred_eq] at hC ⊢
      exact (show μk / 2 ≤ μk - bartlettTruncSum k C by linarith).trans
        (by rw [abs_sub_comm]; exact le_abs_self _)
    have hreal_le : (stdGaussianMat (k + 1)).real {C | μk / 2 ≤ |bartlettTruncSum k C - μk|} ≤
        Var[bartlettTruncSum k; stdGaussianMat (k + 1)] / (μk / 2) ^ 2 := by
      rw [measureReal_def]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (meas_ge_le_variance_div_sq hmem (half_pos hmean_pos))).trans_eq
        (ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)))
    have hden : (25 : ℝ) ≤ (μk / 2) ^ 2 := by nlinarith
    exact ((measureReal_mono hsub).trans hreal_le).trans_lt
      (by rw [div_lt_iff₀ (by linarith)]; linarith)
  have hpiv_le : (stdGaussianMat (k + 1)).real {C | 4 ≤ bartlettPivot k C ^ 2} ≤ 1 / 4 := by
    rw [show {C | 4 ≤ bartlettPivot k C ^ 2} = bartlettPivot k ⁻¹' {x : ℝ | 4 ≤ x ^ 2} from rfl,
      measureReal_def, ← Measure.map_apply (measurable_bartlettPivot k)
        (isClosed_le continuous_const (by fun_prop)).measurableSet,
      bartlettPivot_law k, ← measureReal_def]
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun x : ℝ ↦ sq_nonneg x)
      gaussianReal_sq_integrable_and_integral.1 4
    rw [gaussianReal_sq_integrable_and_integral.2] at hmarkov; linarith
  have hae_bad : ∀ᵐ C ∂(stdGaussianMat (k + 1)),
      C ∈ {C | R ≤ bartlettVec k C ⬝ᵥ bartlettVec k C}ᶜ →
        C ∈ {C | 4 ≤ bartlettPivot k C ^ 2} ∪ {C | bartlettTruncSum k C ≤ μk / 2} := by
    filter_upwards [bartlettVec_ae_spec k] with C ⟨hpiv_ne, _, _, hlb⟩ hnot
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hnot
    by_contra hmem; simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hmem
    have hinv_ge : (1 / 4 : ℝ) ≤ (bartlettPivot k C ^ 2)⁻¹ := by
      rw [one_div]; exact inv_anti₀ (sq_pos_of_ne_zero hpiv_ne) hmem.1.le
    have hL2 : Real.log (4 * max R 1) ≤ L / 2 := by
      linarith [le_max_right 10 (2 * Real.log (4 * max R 1))]
    have hexp_ge : 4 * max R 1 ≤ Real.exp (bartlettTruncSum k C) :=
      (Real.exp_log (by positivity)).symm.le.trans (Real.exp_le_exp.mpr (by linarith))
    linarith [mul_le_mul hinv_ge hexp_ge (by positivity) (by positivity), le_max_left R 1]
  have hbad_lt : (stdGaussianMat (k + 1)).real
      {C | R ≤ bartlettVec k C ⬝ᵥ bartlettVec k C}ᶜ < 1 / 2 :=
    ((show (stdGaussianMat (k + 1)).real {C | R ≤ bartlettVec k C ⬝ᵥ bartlettVec k C}ᶜ ≤
        (stdGaussianMat (k + 1)).real ({C | 4 ≤ bartlettPivot k C ^ 2} ∪
          {C | bartlettTruncSum k C ≤ μk / 2}) by
        rw [measureReal_def, measureReal_def]
        exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hae_bad)).trans
      (measureReal_union_le _ _)).trans_lt (by linarith)
  have hgm : MeasurableSet {C | R ≤ bartlettVec k C ⬝ᵥ bartlettVec k C} :=
    (measurable_dotProduct (measurable_bartlettVec k) (measurable_bartlettVec k)) measurableSet_Ici
  have hsum : (stdGaussianMat (k + 1)).real {C | R ≤ bartlettVec k C ⬝ᵥ bartlettVec k C} +
      (stdGaussianMat (k + 1)).real {C | R ≤ bartlettVec k C ⬝ᵥ bartlettVec k C}ᶜ = 1 := by
    rw [← measureReal_union disjoint_compl_right hgm.compl, Set.union_compl_self, probReal_univ]
  linarith

/-- For every `η > 0` and every dimension threshold `N₀`, there exists `n ≥ max 1 N₀` such that an
`n × n` i.i.d. real standard Gaussian matrix (embedded in `ℂ`) has least singular value at most `η`
with probability strictly exceeding `1 / 2`. -/
theorem exists_gaussian_minSingularValue_le_prob_gt_half {η : ℝ} (hη : 0 < η) (N₀ : ℕ) :
    ∃ n : ℕ, 1 ≤ n ∧ N₀ ≤ n ∧
      let P : Measure (Fin n × Fin n → ℂ) :=
        Measure.pi fun _ : Fin n × Fin n ↦ stdRealGaussianComplexLaw
      let N : (Fin n × Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ := fun ω i j ↦ ω (i, j)
      (1 / 2 : ℝ) < P.real {ω | (0 + N ω).minSingularValue ≤ η} := by
  have : IsProbabilityMeasure stdRealGaussianComplexLaw := stdRealGaussianComplexLaw_isProbability
  obtain ⟨k₀, hk₀⟩ := bartlettMat_prob_ge_gt_half (η⁻¹ ^ 2)
  let k : ℕ := max k₀ N₀; let n : ℕ := k + 1
  refine ⟨n, Nat.succ_le_succ (Nat.zero_le k), le_trans (le_max_right k₀ N₀) (Nat.le_succ k), ?_⟩
  have : NeZero n := ⟨Nat.succ_ne_zero k⟩; intro P N
  have hae_sub : ∀ᵐ C ∂(stdGaussianMat n),
      η⁻¹ ^ 2 ≤ bartlettVec k C ⬝ᵥ bartlettVec k C →
        (0 + Cᵀ.map Complex.ofReal).minSingularValue ≤ η := by
    filter_upwards [bartlettVec_ae_spec k] with C ⟨_, hv_pos, hAv_norm, _⟩ hge
    rw [zero_add, minSingularValue_le_iff_exists_unit]
    set v := bartlettVec k C; let r : ℝ := Real.sqrt (v ⬝ᵥ v)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hv_pos
    let w : Fin n → ℂ := fun i ↦ ((r⁻¹ * v i : ℝ) : ℂ)
    refine ⟨w, ?_, ?_⟩
    · rw [EuclideanSpace.norm_eq]
      have h1 : ∀ i : Fin n, ‖(WithLp.toLp 2 w) i‖ ^ 2 = (r ^ 2)⁻¹ * (v i * v i) := fun i ↦ by
        change ‖((r⁻¹ * v i : ℝ) : ℂ)‖ ^ 2 = _
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow, sq (v i)]
      simp_rw [h1, ← Finset.mul_sum]
      rw [Real.sq_sqrt hv_pos.le, show ∑ i : Fin n, v i * v i = v ⬝ᵥ v from rfl,
        inv_mul_cancel₀ hv_pos.ne', Real.sqrt_one]
    · have hmv : ∀ i : Fin n,
          (Cᵀ.map Complex.ofReal *ᵥ w) i = ((r⁻¹ * (Cᵀ *ᵥ v) i : ℝ) : ℂ) := fun i ↦ by
        simp only [Matrix.mulVec, Matrix.map_apply, dotProduct, w, Complex.ofReal_mul,
          Complex.ofReal_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [show ‖WithLp.toLp 2 (Cᵀ.map Complex.ofReal *ᵥ w)‖ = r⁻¹ by
        rw [EuclideanSpace.norm_eq]
        simp_rw [show ∀ i : Fin n, ‖(WithLp.toLp 2 (Cᵀ.map Complex.ofReal *ᵥ w)) i‖ ^ 2 =
            (r⁻¹) ^ 2 * ((Cᵀ *ᵥ v) i * (Cᵀ *ᵥ v) i) from fun i ↦ by
          rw [WithLp.ofLp_toLp, hmv i, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
            sq ((Cᵀ *ᵥ v) i)], ← Finset.mul_sum]
        rw [show (r⁻¹) ^ 2 * ∑ i : Fin n, (Cᵀ *ᵥ v) i * (Cᵀ *ᵥ v) i =
            (r⁻¹) ^ 2 * ((Cᵀ *ᵥ v) ⬝ᵥ (Cᵀ *ᵥ v)) from rfl,
          hAv_norm, mul_one, Real.sqrt_sq (inv_nonneg.mpr hr_pos.le)]]
      simpa using inv_anti₀ (inv_pos.mpr hη)
        ((Real.sqrt_sq (inv_nonneg.mpr hη.le)).symm.le.trans (Real.sqrt_le_sqrt hge))
  have hgt_mat_sv : (1 / 2 : ℝ) <
      (stdGaussianMat n).real {C | (0 + Cᵀ.map Complex.ofReal).minSingularValue ≤ η} :=
    (hk₀ k (le_max_left k₀ N₀)).trans_le (by
      rw [measureReal_def, measureReal_def]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hae_sub))
  let toComplexPi : Matrix (Fin n) (Fin n) ℝ → (Fin n × Fin n → ℂ) := fun C p ↦ (C p.2 p.1 : ℂ)
  have hmp_toComplex : MeasurePreserving toComplexPi (stdGaussianMat n) P :=
    (measurePreserving_pi (fun _ : Fin n × Fin n ↦ gaussianReal 0 1)
      (fun _ : Fin n × Fin n ↦ stdRealGaussianComplexLaw)
      (fun _ ↦ ⟨Complex.continuous_ofReal.measurable, rfl⟩)).comp
      ((measurePreserving_piCongrLeft (fun _ : Fin n × Fin n ↦ gaussianReal 0 1)
        (Equiv.prodComm (Fin n) (Fin n))).comp
        (measurePreserving_uncurry_pi (ι₁ := Fin n) (ι₂ := Fin n) (gaussianReal 0 1)))
  have hpre_eq : toComplexPi ⁻¹' {ω | (0 + N ω).minSingularValue ≤ η} =
      {C | (0 + Cᵀ.map Complex.ofReal).minSingularValue ≤ η} := by
    ext C; simp only [Set.mem_preimage, Set.mem_ofPred_eq, toComplexPi, N]
    change ((0 : Matrix (Fin n) (Fin n) ℂ) +
      Matrix.of (fun i j ↦ (C j i : ℂ))).minSingularValue ≤ η ↔ _
    rw [show Matrix.of (fun i j ↦ (C j i : ℂ)) = Cᵀ.map Complex.ofReal by ext i j; simp]
  refine hgt_mat_sv.trans_le ?_
  rw [← hpre_eq, measureReal_def, measureReal_def, ← hmp_toComplex.map_eq]
  exact ENNReal.toReal_mono (measure_ne_top _ _)
    (Measure.le_map_apply hmp_toComplex.measurable.aemeasurable _)

/-! #### 3c. Literal smoothed-analysis disproofs -/

/-- Pointwise refutation of the literal smoothed-analysis inequality on the centered unit-variance
`2`-subgaussian law `stdRealGaussianComplexLaw`, even restricted to asymptotic `n ≥ max N₀ 2` and
parameters `α, η ∈ (0, 1)`. -/
theorem not_main_smoothed_analysis_literal_stdRealGaussian :
    ¬ (∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ,
        ∀ (n : ℕ), N₀ ≤ n → 2 ≤ n →
          ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
            (N : Ω → Matrix (Fin n) (Fin n) ℂ),
            IsIIDComplexMatrix N stdRealGaussianComplexLaw P →
            ∀ (M : Matrix (Fin n) (Fin n) ℂ), ‖M‖ ≤ (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 1000)) →
            ∀ (α η : ℝ), 0 < α → α < 1 → 0 < η → η < 1 →
              (2 : ℝ) ^ (-(n : ℝ) ^ ((1 : ℝ) / 1000)) ≤ α →
              η ≤ (C * (‖M‖ + Real.sqrt (n : ℝ)) * α⁻¹ * (n : ℝ) ^ 2) ^
                (-300 * Real.log α⁻¹ / Real.log (n : ℝ)) →
              P.real {ω | (M + N ω).minSingularValue ≤ η} ≤ C * α) := by
  have : IsProbabilityMeasure stdRealGaussianComplexLaw := stdRealGaussianComplexLaw_isProbability
  rintro ⟨C, hC0, N₀, hC⟩
  have hM0 : ∀ n : ℕ, ‖(0 : Matrix (Fin n) (Fin n) ℂ)‖ ≤ (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 1000)) :=
    fun n ↦ by rw [norm_zero]; exact (Real.rpow_pos_of_pos zero_lt_two _).le
  let K : ℝ := 2 * max C 1; let α : ℝ := K⁻¹; let η : ℝ := K ^ (-751 : ℝ)
  have hK_ge2 : (2 : ℝ) ≤ K := by dsimp only [K]; linarith [le_max_right C 1]
  have hK_gt1 : (1 : ℝ) < K := by linarith
  have hα_inv : α⁻¹ = K := inv_inv K; have hK_pos : 0 < K := by linarith
  have hα_pos : 0 < α := inv_pos.mpr hK_pos
  have hα_lt1 : α < 1 := inv_lt_one_of_one_lt₀ hK_gt1
  have hη_pos : 0 < η := Real.rpow_pos_of_pos hK_pos (-751 : ℝ)
  have hη_lt1 : η < 1 := Real.rpow_lt_one_of_one_lt_of_neg hK_gt1 (by norm_num)
  have hCα_le : C * α ≤ 1 / 2 := by
    dsimp only [α, K]; have : 0 < max C 1 := zero_lt_one.trans_le (le_max_right C 1)
    rw [mul_inv_le_iff₀ (by positivity)]; linarith [le_max_left C 1]
  let N₁ : ℕ := max N₀ (max 2 (max (Nat.ceil ((max 1 (C * K)) ^ 300))
    (Nat.ceil ((max 1 (Real.log K / Real.log 2)) ^ 1000))))
  obtain ⟨n, hn1, hnN1, hgt⟩ := exists_gaussian_minSingularValue_le_prob_gt_half hη_pos N₁
  have hn_N0 : N₀ ≤ n := le_trans (le_max_left _ _) hnN1
  have hn_rest : max 2 (max (Nat.ceil ((max 1 (C * K)) ^ 300))
      (Nat.ceil ((max 1 (Real.log K / Real.log 2)) ^ 1000))) ≤ n :=
    le_trans (le_max_right _ _) hnN1
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn_rest
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_n_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hlog_K_pos : 0 < Real.log K := Real.log_pos (by linarith)
  have hα_lo : (2 : ℝ) ^ (-(n : ℝ) ^ ((1 : ℝ) / 1000)) ≤ α := by
    have h1 := Real.rpow_le_rpow (by positivity) ((Nat.le_ceil _).trans (Nat.cast_le.mpr
      (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn_rest)) :
      (max 1 (Real.log K / Real.log 2)) ^ 1000 ≤ (n : ℝ)) (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1
    have hlog_le : Real.log K / Real.log 2 ≤ (n : ℝ) ^ ((1 : ℝ) / 1000) :=
      (le_max_right _ _).trans (by simpa using h1)
    rw [Real.rpow_neg zero_le_two]; refine inv_anti₀ hK_pos ?_
    rw [Real.rpow_def_of_pos zero_lt_two, ← Real.exp_log hK_pos]
    exact Real.exp_le_exp.mpr (by linarith [(div_le_iff₀ (Real.log_pos one_lt_two)).mp hlog_le])
  have hη_le : η ≤ (C * (‖(0 : Matrix (Fin n) (Fin n) ℂ)‖ + Real.sqrt (n : ℝ)) * α⁻¹ *
      (n : ℝ) ^ 2) ^ (-300 * Real.log α⁻¹ / Real.log (n : ℝ)) := by
    have hCK_le : C * K ≤ (n : ℝ) ^ ((1 : ℝ) / 300) := by
      have h1 := Real.rpow_le_rpow (by positivity) ((Nat.le_ceil _).trans (Nat.cast_le.mpr
        (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn_rest)) :
        (max 1 (C * K)) ^ 300 ≤ (n : ℝ)) (by norm_num : (0 : ℝ) ≤ 1 / 300)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1
      exact (le_max_right _ _).trans (by simpa using h1)
    set B : ℝ := C * (‖(0 : Matrix (Fin n) (Fin n) ℂ)‖ + Real.sqrt (n : ℝ)) * α⁻¹ * (n : ℝ) ^ 2
    have hB_pos : 0 < B := by dsimp only [B]; rw [norm_zero, zero_add, hα_inv]; positivity
    have hB_le : B ≤ (n : ℝ) ^ ((751 : ℝ) / 300) := by
      rw [show B = (C * K) * ((n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ (2 : ℝ)) by
        dsimp only [B]; rw [norm_zero, zero_add, hα_inv, Real.sqrt_eq_rpow, Real.rpow_two]; ring,
        ← Real.rpow_add hn_pos]
      exact (mul_le_mul_of_nonneg_right hCK_le (Real.rpow_nonneg hn_pos.le _)).trans_eq <| by
        rw [← Real.rpow_add hn_pos]; congr 1; norm_num
    have hrpow_mono := Real.rpow_le_rpow_of_nonpos hB_pos hB_le
      (show -300 * Real.log α⁻¹ / Real.log (n : ℝ) ≤ 0 by
        rw [hα_inv]; exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) hlog_n_pos.le)
    have hlhs : ((n : ℝ) ^ ((751 : ℝ) / 300)) ^ (-300 * Real.log α⁻¹ / Real.log (n : ℝ)) = η := by
      rw [← Real.rpow_mul hn_pos.le, Real.rpow_def_of_pos hn_pos, hα_inv]
      dsimp only [η]; rw [Real.rpow_def_of_pos hK_pos]; congr 1; field_simp [hlog_n_pos.ne']
    rwa [hlhs] at hrpow_mono
  have hle := hC n hn_N0 hn2 (Fin n × Fin n → ℂ)
    (Measure.pi fun _ : Fin n × Fin n ↦ stdRealGaussianComplexLaw)
    (fun ω i j ↦ ω (i, j)) (isIIDComplexMatrix_pi stdRealGaussianComplexLaw n) 0 (hM0 n) α η
    hα_pos hα_lt1 hη_pos hη_lt1 hα_lo hη_le
  linarith

/-- Refutation of the literal heavy-tailed smoothed-analysis statement (Theorem 1.1) without an
upper cap on `α` or `+ 1` exponent term, even for asymptotic `n ≥ max N₀ 2` and `α, η ∈ (0, 1)`. -/
theorem not_main_smoothed_analysis_literal :
    ¬ (∀ (μ : Measure ℂ) [IsProbabilityMeasure μ], IsCenteredUnitVarComplexLaw μ →
        ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ,
          ∀ (n : ℕ), N₀ ≤ n → 2 ≤ n →
            ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
              (N : Ω → Matrix (Fin n) (Fin n) ℂ),
              IsIIDComplexMatrix N μ P →
              ∀ (M : Matrix (Fin n) (Fin n) ℂ), ‖M‖ ≤ (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 1000)) →
              ∀ (α η : ℝ), 0 < α → α < 1 → 0 < η → η < 1 →
                (2 : ℝ) ^ (-(n : ℝ) ^ ((1 : ℝ) / 1000)) ≤ α →
                η ≤ (C * (‖M‖ + Real.sqrt (n : ℝ)) * α⁻¹ * (n : ℝ) ^ 2) ^
                  (-300 * Real.log α⁻¹ / Real.log (n : ℝ)) →
                P.real {ω | (M + N ω).minSingularValue ≤ η} ≤ C * α) := by
  intro hall
  have : IsProbabilityMeasure stdRealGaussianComplexLaw := stdRealGaussianComplexLaw_isProbability
  exact not_main_smoothed_analysis_literal_stdRealGaussian
    (hall stdRealGaussianComplexLaw stdRealGaussianComplexLaw_isCenteredUnitVar)

/-- Refutation of the literal subgaussian smoothed-analysis statement (Theorem 3.2) without an
upper cap on `α` or `+ 1` exponent term, even for asymptotic `n ≥ max N₀ 2` and `α, η ∈ (0, 1)`. -/
theorem not_main_subgaussian_literal :
    ¬ (∀ (μ : Measure ℂ) [IsProbabilityMeasure μ] (C_subg : ℝ),
        IsCenteredUnitVarComplexLaw μ → IsSubgaussianComplexLaw μ C_subg →
        ∃ C : ℝ, 1 ≤ C ∧ ∃ N₀ : ℕ,
          ∀ (n : ℕ), N₀ ≤ n → 2 ≤ n →
            ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
              (N : Ω → Matrix (Fin n) (Fin n) ℂ),
              IsIIDComplexMatrix N μ P →
              ∀ (M : Matrix (Fin n) (Fin n) ℂ), ‖M‖ ≤ (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 1000)) →
              ∀ (α η : ℝ), 0 < α → α < 1 → 0 < η → η < 1 →
                (2 : ℝ) ^ (-(n : ℝ) ^ ((1 : ℝ) / 1000)) ≤ α →
                η ≤ (C * (‖M‖ + Real.sqrt (n : ℝ)) * α⁻¹ * (n : ℝ) ^ 2) ^
                  (-300 * Real.log α⁻¹ / Real.log (n : ℝ)) →
                P.real {ω | (M + N ω).minSingularValue ≤ η} ≤ C * α) := by
  intro hall
  have : IsProbabilityMeasure stdRealGaussianComplexLaw := stdRealGaussianComplexLaw_isProbability
  obtain ⟨C, hC1, N₀, hC⟩ := hall stdRealGaussianComplexLaw 2
    stdRealGaussianComplexLaw_isCenteredUnitVar stdRealGaussianComplexLaw_isSubgaussian
  exact not_main_smoothed_analysis_literal_stdRealGaussian ⟨C, zero_lt_one.trans_le hC1, N₀, hC⟩

end GaussianSingularValueDisproof

end Papers.arxiv_1908_11255

end

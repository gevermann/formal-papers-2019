module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jeffrey W. Miller, "Asymptotic normality, concentration, and coverage of generalized posteriors",
arXiv:1907.09611 (v2), https://arxiv.org/abs/1907.09611v2. Original paper copyright (c) 2019-2021
Jeffrey W. Miller, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Probability.Moments.MultivariateCumulant
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_1907_09611.DerivativeConvergence

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw

/-!
# Exponential family posteriors and almost sure Bernstein–von Mises regularity

This module formalizes natural-parameter exponential families, their identifiability and cumulant
regularity properties, and almost sure verification of the deterministic Bernstein–von Mises
hypotheses under potentially misspecified independent and identically distributed observations from
Jeffrey W. Miller, *Asymptotic normality, concentration, and coverage of generalized posteriors*
(`arXiv:1907.09611`, v2), under standard Lean axioms.

## Main declarations
* `expFamilyPartition`, `expFamilyDomain`, `expFamilyCumulant`, `expFamilyDensity`,
  `expFamilyMeasure`: exponential-family partition integral, full natural parameter space `ℰ`,
  cumulant generating function `κ(η)`, natural density `q(y | η)`, and model probability measures
  `Q_η`.
* `map_expFamilyMeasure_eq_mvTilt`,
  `injOn_mvTilt_of_injOn_expFamilyMeasure`,
  `contDiffOn_and_posDef_expFamilyCumulant`: pushforward bridge to
  `ProbabilityTheory.mvTilt`, identifiability transfer from `η ↦ Q_η` to tilted
  sufficient-statistic laws, and smoothness, convexity, expectation-gradient, and
  positive-definite Hessian properties on open `ℰ`.
* `expFamilyEmpiricalLoss`, `expFamilyPopulationLoss`, `expFamily_satisfies_altogether`:
  normalized negative log-likelihood loss `f_n`, population Kullback–Leibler / moment-matching loss
  `f`, and almost sure verification of all convex regular-convergence conditions for exponential
  families.
* `rademacherExpFamily_witness`: two-dimensional planar Rademacher exponential-family witness
  inhabiting every hypothesis of `expFamily_satisfies_altogether`.

## Source correspondence
* `section:exponential-families` (`arXiv:1907.09611v2`).
* `condition:expfam` — `expFamilyDomain`, `expFamilyCumulant`, `expFamilyDensity`,
  `expFamilyMeasure`, `injOn_mvTilt_of_injOn_expFamilyMeasure`.
* `theorem:expfams` — `expFamilyEmpiricalLoss`, `expFamilyPopulationLoss`,
  `contDiffOn_and_posDef_expFamilyCumulant`, `expFamily_satisfies_altogether`.

## Formalization Notes
None.
-/

public section
noncomputable section

open Convex Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal InnerProductSpace NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace Papers.arxiv_1907_09611

/-! ### 1. Natural exponential families and sufficient-statistic pushforward bridges -/

section ExpFamilyDefs
variable {𝒴 : Type*} [MeasurableSpace 𝒴] {k : ℕ}

/-- Extended-nonnegative exponential-family partition integral
`∫⁻ y, ENNReal.ofReal (Real.exp ⟪η, s y⟫_ℝ) ∂ν` with respect to reference measure `ν` and
sufficient statistic `s : 𝒴 → ℝ^k`. -/
def expFamilyPartition (ν : Measure 𝒴) (s : 𝒴 → EuclideanSpace ℝ (Fin k))
    (η : EuclideanSpace ℝ (Fin k)) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (Real.exp ⟪η, s y⟫_ℝ) ∂ν

theorem expFamilyPartition_def (ν : Measure 𝒴) (s : 𝒴 → EuclideanSpace ℝ (Fin k))
    (η : EuclideanSpace ℝ (Fin k)) :
    expFamilyPartition ν s η = ∫⁻ y, ENNReal.ofReal (Real.exp ⟪η, s y⟫_ℝ) ∂ν := by rfl

@[simp, grind =] theorem expFamilyPartition_zero_measure (s : 𝒴 → EuclideanSpace ℝ (Fin k))
    (η : EuclideanSpace ℝ (Fin k)) :
    expFamilyPartition (0 : Measure 𝒴) s η = 0 := by simp [expFamilyPartition]

/-- Pushforward identity relating `expFamilyPartition ν s` to
`ProbabilityTheory.expLaplaceLIntegral` of `ν.map s`. -/
theorem expFamilyPartition_eq_expLaplaceLIntegral {ν : Measure 𝒴}
    {s : 𝒴 → EuclideanSpace ℝ (Fin k)} (hs : Measurable s) (η : EuclideanSpace ℝ (Fin k)) :
    expFamilyPartition ν s η = expLaplaceLIntegral (ν.map s) η := by
  have hm : Measurable fun z : EuclideanSpace ℝ (Fin k) ↦ ENNReal.ofReal (Real.exp ⟪η, z⟫_ℝ) := by
    fun_prop
  rw [expFamilyPartition_def, expLaplaceLIntegral_def, lintegral_map hm hs]

/-- Full natural parameter space `ℰ = {η ∈ ℝ^k : 0 < ∫ exp ⟪η, s y⟫ dν(y) < ∞}` where the
log-partition cumulant generating function is finite. -/
def expFamilyDomain (ν : Measure 𝒴) (s : 𝒴 → EuclideanSpace ℝ (Fin k)) :
    Set (EuclideanSpace ℝ (Fin k)) :=
  {η | expFamilyPartition ν s η ≠ 0 ∧ expFamilyPartition ν s η ≠ ⊤}

theorem expFamilyDomain_def (ν : Measure 𝒴) (s : 𝒴 → EuclideanSpace ℝ (Fin k)) :
    expFamilyDomain ν s = {η | expFamilyPartition ν s η ≠ 0 ∧ expFamilyPartition ν s η ≠ ⊤} := by
  rfl

@[simp, grind =] theorem mem_expFamilyDomain_iff {ν : Measure 𝒴}
    {s : 𝒴 → EuclideanSpace ℝ (Fin k)} {η : EuclideanSpace ℝ (Fin k)} :
    η ∈ expFamilyDomain ν s ↔ expFamilyPartition ν s η ≠ 0 ∧ expFamilyPartition ν s η ≠ ⊤ := by
  rfl

/-- Pushforward identity `expFamilyDomain ν s = cumulantDomain (ν.map s)` for measurable `s`. -/
theorem expFamilyDomain_eq_cumulantDomain {ν : Measure 𝒴} {s : 𝒴 → EuclideanSpace ℝ (Fin k)}
    (hs : Measurable s) : expFamilyDomain ν s = cumulantDomain (ν.map s) := by
  ext η
  rw [mem_expFamilyDomain_iff, expFamilyPartition_eq_expLaplaceLIntegral hs,
    mem_cumulantDomain_iff_expLaplaceLIntegral]

/-- Exponential-family cumulant generating function `κ(η) = log ∫ exp ⟪η, s y⟫ dν(y)`. -/
def expFamilyCumulant (ν : Measure 𝒴) (s : 𝒴 → EuclideanSpace ℝ (Fin k))
    (η : EuclideanSpace ℝ (Fin k)) : ℝ :=
  Real.log (expFamilyPartition ν s η).toReal

theorem expFamilyCumulant_def (ν : Measure 𝒴) (s : 𝒴 → EuclideanSpace ℝ (Fin k))
    (η : EuclideanSpace ℝ (Fin k)) :
    expFamilyCumulant ν s η = Real.log (expFamilyPartition ν s η).toReal := by rfl

/-- Pushforward identity `expFamilyCumulant ν s = mvCgf (ν.map s)` for measurable `s`. -/
theorem expFamilyCumulant_eq_mvCgf {ν : Measure 𝒴} {s : 𝒴 → EuclideanSpace ℝ (Fin k)}
    (hs : Measurable s) : expFamilyCumulant ν s = mvCgf (ν.map s) := by
  ext η
  rw [expFamilyCumulant_def, expFamilyPartition_eq_expLaplaceLIntegral hs,
    mvCgf_eq_log_expLaplace, expLaplace_def]

/-- Bochner-integral representation `κ(η) = log ∫ exp ⟪η, s y⟫ dν(y)` for measurable `s`. -/
theorem expFamilyCumulant_eq_log_integral {ν : Measure 𝒴} {s : 𝒴 → EuclideanSpace ℝ (Fin k)}
    (hs : Measurable s) (η : EuclideanSpace ℝ (Fin k)) :
    expFamilyCumulant ν s η = Real.log (∫ y, Real.exp ⟪η, s y⟫_ℝ ∂ν) := by
  have hm : AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin k) ↦ Real.exp ⟪η, z⟫_ℝ)
      (ν.map s) := (by fun_prop : Continuous _).aestronglyMeasurable
  rw [congrFun (expFamilyCumulant_eq_mvCgf hs) η, mvCgf_def, integral_map hs.aemeasurable hm]

/-- Natural exponential-family density `q(y | η) = exp(⟪η, s y⟫_ℝ - κ(η))` relative to `ν`. -/
def expFamilyDensity (ν : Measure 𝒴) (s : 𝒴 → EuclideanSpace ℝ (Fin k))
    (η : EuclideanSpace ℝ (Fin k)) (y : 𝒴) : ℝ :=
  Real.exp (⟪η, s y⟫_ℝ - expFamilyCumulant ν s η)

theorem expFamilyDensity_def (ν : Measure 𝒴) (s : 𝒴 → EuclideanSpace ℝ (Fin k))
    (η : EuclideanSpace ℝ (Fin k)) (y : 𝒴) :
    expFamilyDensity ν s η y = Real.exp (⟪η, s y⟫_ℝ - expFamilyCumulant ν s η) := by rfl

@[simp, grind =] theorem expFamilyDensity_apply (ν : Measure 𝒴)
    (s : 𝒴 → EuclideanSpace ℝ (Fin k)) (η : EuclideanSpace ℝ (Fin k)) (y : 𝒴) :
    expFamilyDensity ν s η y = Real.exp (⟪η, s y⟫_ℝ - expFamilyCumulant ν s η) := by rfl

/-- Strict positivity of `expFamilyDensity`. -/
theorem expFamilyDensity_pos (ν : Measure 𝒴) (s : 𝒴 → EuclideanSpace ℝ (Fin k))
    (η : EuclideanSpace ℝ (Fin k)) (y : 𝒴) : 0 < expFamilyDensity ν s η y :=
  Real.exp_pos _

/-- Exact log-density identity `log q(y | η) = ⟪η, s y⟫_ℝ - κ(η)`. -/
theorem log_expFamilyDensity (ν : Measure 𝒴) (s : 𝒴 → EuclideanSpace ℝ (Fin k))
    (η : EuclideanSpace ℝ (Fin k)) (y : 𝒴) :
    Real.log (expFamilyDensity ν s η y) = ⟪η, s y⟫_ℝ - expFamilyCumulant ν s η :=
  Real.log_exp _

/-- Exponential-family distribution `Q_η(B) = ∫_B q(y | η) dν(y)`. -/
def expFamilyMeasure (ν : Measure 𝒴) (s : 𝒴 → EuclideanSpace ℝ (Fin k))
    (η : EuclideanSpace ℝ (Fin k)) : Measure 𝒴 :=
  ν.withDensity (fun y ↦ ENNReal.ofReal (expFamilyDensity ν s η y))

theorem expFamilyMeasure_def (ν : Measure 𝒴) (s : 𝒴 → EuclideanSpace ℝ (Fin k))
    (η : EuclideanSpace ℝ (Fin k)) :
    expFamilyMeasure ν s η = ν.withDensity (fun y ↦ ENNReal.ofReal (expFamilyDensity ν s η y)) := by
  rfl

@[simp, grind =] theorem expFamilyMeasure_apply (ν : Measure 𝒴)
    (s : 𝒴 → EuclideanSpace ℝ (Fin k)) (η : EuclideanSpace ℝ (Fin k)) {B : Set 𝒴}
    (hB : MeasurableSet B) :
    expFamilyMeasure ν s η B = ∫⁻ y in B, ENNReal.ofReal (expFamilyDensity ν s η y) ∂ν :=
  withDensity_apply _ hB

/-- Pushing `expFamilyMeasure ν s η` forward along `s` yields `mvTilt (ν.map s) η`
for `η ∈ expFamilyDomain ν s`. -/
theorem map_expFamilyMeasure_eq_mvTilt {ν : Measure 𝒴}
    {s : 𝒴 → EuclideanSpace ℝ (Fin k)} (hs : Measurable s) {η : EuclideanSpace ℝ (Fin k)}
    (hη : η ∈ expFamilyDomain ν s) :
    (expFamilyMeasure ν s η).map s = mvTilt (ν.map s) η := by
  have hη' : η ∈ cumulantDomain (ν.map s) := by rwa [← expFamilyDomain_eq_cumulantDomain hs]
  ext B hB
  have hdens : Measurable fun z : EuclideanSpace ℝ (Fin k) ↦
      ENNReal.ofReal (Real.exp (⟪η, z⟫_ℝ - mvCgf (ν.map s) η)) := by fun_prop
  rw [Measure.map_apply hs hB, expFamilyMeasure_apply ν s η (hs hB),
    mvTilt_apply hη' hB, ← lintegral_indicator (hs hB), ← lintegral_indicator hB,
    lintegral_map (hdens.indicator hB) hs]
  congr 1 with y
  by_cases hy : s y ∈ B <;>
    simp [hy, expFamilyDensity_apply, congrFun (expFamilyCumulant_eq_mvCgf hs) η]

/-- For `η ∈ expFamilyDomain ν s`, `expFamilyMeasure ν s η` is a probability measure. -/
theorem isProbabilityMeasure_expFamilyMeasure {ν : Measure 𝒴}
    {s : 𝒴 → EuclideanSpace ℝ (Fin k)} (hs : Measurable s) {η : EuclideanSpace ℝ (Fin k)}
    (hη : η ∈ expFamilyDomain ν s) : IsProbabilityMeasure (expFamilyMeasure ν s η) := by
  have hη' : η ∈ cumulantDomain (ν.map s) := by rwa [← expFamilyDomain_eq_cumulantDomain hs]
  have hprob := isProbabilityMeasure_mvTilt_of_mem_cumulantDomain hη'
  constructor
  rw [← Set.preimage_univ (f := s), ← Measure.map_apply hs MeasurableSet.univ,
    map_expFamilyMeasure_eq_mvTilt hs hη, measure_univ]

end ExpFamilyDefs

/-! ### 2. Identifiability transfer and cumulant regularity on open natural domains -/

section ExpFamilyRegularity
variable {𝒴 : Type*} [MeasurableSpace 𝒴] {k : ℕ}

private lemma measure_lt_zero_of_withDensity_eq {μ : Measure (EuclideanSpace ℝ (Fin k))}
    [IsFiniteMeasure μ] {g : EuclideanSpace ℝ (Fin k) → ℝ} (hg : Measurable g)
    (heq : μ.withDensity (fun z ↦ ENNReal.ofReal (Real.exp (g z))) = μ) :
    μ {z | 0 < g z} = 0 := by
  set A : Set (EuclideanSpace ℝ (Fin k)) := {z | 0 < g z}
  have hA : MeasurableSet A := measurableSet_lt measurable_const hg
  have hle : ∀ z ∈ A, (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (g z)) := fun z hz ↦ by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hz.le)
  have hint : ∫⁻ z in A, ENNReal.ofReal (Real.exp (g z)) ∂μ = ∫⁻ _ in A, (1 : ℝ≥0∞) ∂μ := by
    rw [← withDensity_apply _ hA, heq, lintegral_one, Measure.restrict_apply_univ]
  have hsub : ∫⁻ z in A, (ENNReal.ofReal (Real.exp (g z)) - 1) ∂μ = 0 := by
    rw [lintegral_sub measurable_const (by rw [lintegral_one]; exact measure_ne_top _ _)
      ((ae_restrict_mem hA).mono hle), hint, tsub_self]
  have hae := (lintegral_eq_zero_iff ((ENNReal.measurable_ofReal.comp
    (Real.continuous_exp.measurable.comp hg)).sub measurable_const)).mp hsub
  have hemp : ∀ᵐ z ∂(μ.restrict A), False := by
    filter_upwards [hae, ae_restrict_mem hA] with z hz hzA
    have hgt : (1 : ℝ≥0∞) < ENNReal.ofReal (Real.exp (g z)) := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mpr (Real.one_lt_exp_iff.mpr hzA)
    exact (tsub_pos_of_lt hgt).ne' hz
  simpa [ae_iff, Measure.restrict_apply_univ] using hemp

/-- Identifiability of `η ↦ expFamilyMeasure ν s η` on `expFamilyDomain ν s` transfers to
identifiability of the tilted sufficient-statistic family `mvTilt (ν.map s)` on
`cumulantDomain (ν.map s)`. -/
theorem injOn_mvTilt_of_injOn_expFamilyMeasure {ν : Measure 𝒴}
    {s : 𝒴 → EuclideanSpace ℝ (Fin k)} (hs : Measurable s)
    (hQ : Set.InjOn (expFamilyMeasure ν s) (expFamilyDomain ν s)) :
    Set.InjOn (mvTilt (ν.map s)) (cumulantDomain (ν.map s)) := by
  intro η₁ hη₁ η₂ hη₂ hPeq
  set μ := ν.map s
  set κ := mvCgf μ
  set P₁ := mvTilt μ η₁
  set P₂ := mvTilt μ η₂
  have hprob₁ : IsProbabilityMeasure P₁ := isProbabilityMeasure_mvTilt_of_mem_cumulantDomain hη₁
  have hprob₂ : IsProbabilityMeasure P₂ := isProbabilityMeasure_mvTilt_of_mem_cumulantDomain hη₂
  let d₁₂ : EuclideanSpace ℝ (Fin k) → ℝ := fun z ↦ (⟪η₂, z⟫_ℝ - κ η₂) - (⟪η₁, z⟫_ℝ - κ η₁)
  have hd₁₂_meas : Measurable d₁₂ := by fun_prop
  have hm₁ : Measurable fun z : EuclideanSpace ℝ (Fin k) ↦
      ENNReal.ofReal (Real.exp (⟪η₁, z⟫_ℝ - κ η₁)) := by fun_prop
  have hm₂ : Measurable fun z : EuclideanSpace ℝ (Fin k) ↦
      ENNReal.ofReal (Real.exp (⟪η₂, z⟫_ℝ - κ η₂)) := by fun_prop
  have hm_pos : Measurable fun z : EuclideanSpace ℝ (Fin k) ↦
      ENNReal.ofReal (Real.exp (d₁₂ z)) := by fun_prop
  have hm_neg : Measurable fun z : EuclideanSpace ℝ (Fin k) ↦
      ENNReal.ofReal (Real.exp (-d₁₂ z)) := by fun_prop
  have hwd₁₂ : P₁.withDensity (fun z ↦ ENNReal.ofReal (Real.exp (d₁₂ z))) = P₁ := by
    conv_lhs =>
      rw [show P₁ = mvTilt μ η₁ from rfl, mvTilt_eq_withDensity hη₁,
        ← withDensity_mul μ hm₁ hm_pos]
    have hmul : ((fun z ↦ ENNReal.ofReal (Real.exp (⟪η₁, z⟫_ℝ - κ η₁))) *
        fun z ↦ ENNReal.ofReal (Real.exp (d₁₂ z))) =
        fun z ↦ ENNReal.ofReal (Real.exp (⟪η₂, z⟫_ℝ - κ η₂)) := by
      ext z; dsimp [d₁₂]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; ring_nf
    rw [hmul, ← mvTilt_eq_withDensity hη₂]; exact hPeq.symm
  have hwd₂₁ : P₂.withDensity (fun z ↦ ENNReal.ofReal (Real.exp (-d₁₂ z))) = P₂ := by
    conv_lhs =>
      rw [show P₂ = mvTilt μ η₂ from rfl, mvTilt_eq_withDensity hη₂,
        ← withDensity_mul μ hm₂ hm_neg]
    have hmul : ((fun z ↦ ENNReal.ofReal (Real.exp (⟪η₂, z⟫_ℝ - κ η₂))) *
        fun z ↦ ENNReal.ofReal (Real.exp (-d₁₂ z))) =
        fun z ↦ ENNReal.ofReal (Real.exp (⟪η₁, z⟫_ℝ - κ η₁)) := by
      ext z; dsimp [d₁₂]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; ring_nf
    rw [hmul, ← mvTilt_eq_withDensity hη₁]; exact hPeq
  have hpos₀ : P₁ {z | 0 < d₁₂ z} = 0 := measure_lt_zero_of_withDensity_eq hd₁₂_meas hwd₁₂
  have hneg₀ : P₁ {z | 0 < -d₁₂ z} = 0 := by
    rw [show P₁ = P₂ from hPeq]
    exact measure_lt_zero_of_withDensity_eq hd₁₂_meas.neg hwd₂₁
  set N : Set (EuclideanSpace ℝ (Fin k)) := {z | d₁₂ z ≠ 0}
  have hN_meas : MeasurableSet N := hd₁₂_meas (measurableSet_singleton 0).compl
  have hN_sub : N ⊆ {z | 0 < d₁₂ z} ∪ {z | 0 < -d₁₂ z} := fun z hz ↦ by
    rcases lt_or_gt_of_ne hz with hlt | hgt
    · exact Or.inr (neg_pos.mpr hlt)
    · exact Or.inl hgt
  have hP₁N : P₁ N = 0 :=
    nonpos_iff_eq_zero.mp ((measure_mono hN_sub).trans ((measure_union_le _ _).trans
      (by rw [hpos₀, hneg₀, add_zero])))
  have hae_P₁ : ∀ᵐ z ∂P₁, z ∉ N := by simpa [ae_iff] using hP₁N
  have hae_μ : ∀ᵐ z ∂μ, z ∉ N := by
    rw [show P₁ = mvTilt μ η₁ from rfl, mvTilt_eq_withDensity hη₁] at hae_P₁
    exact ((ae_withDensity_iff hm₁).mp hae_P₁).mono fun z hz ↦
      hz (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hμN : μ N = 0 := by simpa [ae_iff] using hae_μ
  have hν_pre : ν (s ⁻¹' N) = 0 := by rw [← Measure.map_apply hs hN_meas]; exact hμN
  have hae_ν : ∀ᵐ y ∂ν, y ∉ s ⁻¹' N := by
    rw [ae_iff]
    have hset : {y : 𝒴 | ¬ y ∉ s ⁻¹' N} = s ⁻¹' N := by ext y; simp
    rwa [hset]
  have hQeq : expFamilyMeasure ν s η₁ = expFamilyMeasure ν s η₂ := by
    rw [expFamilyMeasure_def, expFamilyMeasure_def]
    refine withDensity_congr_ae (hae_ν.mono fun y hy ↦ ?_)
    have hd0 : d₁₂ (s y) = 0 := not_not.mp hy
    have hlin : ⟪η₁, s y⟫_ℝ - κ η₁ = ⟪η₂, s y⟫_ℝ - κ η₂ := by
      dsimp [d₁₂] at hd0; linarith
    simp only [expFamilyDensity_apply, congrFun (expFamilyCumulant_eq_mvCgf hs)]
    rw [show mvCgf (ν.map s) = κ from rfl, hlin]
  exact hQ (by rwa [expFamilyDomain_eq_cumulantDomain hs])
    (by rwa [expFamilyDomain_eq_cumulantDomain hs]) hQeq

/-- Smoothness, convexity, first-moment gradient identity, and symmetric positive-definite Hessian
of `expFamilyCumulant ν s` on an open, identifiable natural parameter space
`expFamilyDomain ν s`. -/
theorem contDiffOn_and_posDef_expFamilyCumulant {ν : Measure 𝒴}
    {s : 𝒴 → EuclideanSpace ℝ (Fin k)} (hs : Measurable s)
    (hℰ_open : IsOpen (expFamilyDomain ν s))
    (hQ_inj : Set.InjOn (expFamilyMeasure ν s) (expFamilyDomain ν s)) :
    ContDiffOn ℝ (⊤ : WithTop ℕ∞) (expFamilyCumulant ν s) (expFamilyDomain ν s) ∧
      ConvexOn ℝ (expFamilyDomain ν s) (expFamilyCumulant ν s) ∧
      ∀ θ ∈ expFamilyDomain ν s,
        Integrable s (expFamilyMeasure ν s θ) ∧
          coordGradient (expFamilyCumulant ν s) θ = ∫ y, s y ∂(expFamilyMeasure ν s θ) ∧
          (coordHessian (expFamilyCumulant ν s) θ).IsSymm ∧
          (coordHessian (expFamilyCumulant ν s) θ).PosDef := by
  have hdom : expFamilyDomain ν s = cumulantDomain (ν.map s) :=
    expFamilyDomain_eq_cumulantDomain hs
  have hint_eq : interior (cumulantDomain (ν.map s)) = expFamilyDomain ν s := by
    rw [← hdom, hℰ_open.interior_eq]
  have hκ_eq : expFamilyCumulant ν s = mvCgf (ν.map s) :=
    expFamilyCumulant_eq_mvCgf hs
  have hinj_tilt : Set.InjOn (mvTilt (ν.map s))
      (interior (cumulantDomain (ν.map s))) :=
    (injOn_mvTilt_of_injOn_expFamilyMeasure hs hQ_inj).mono interior_subset
  have hcd : ContDiffOn ℝ (⊤ : WithTop ℕ∞) (expFamilyCumulant ν s) (expFamilyDomain ν s) := by
    rw [hκ_eq, ← hint_eq]
    exact contDiffOn_mvCgf_interior (ν.map s)
  have hconv : ConvexOn ℝ (expFamilyDomain ν s) (expFamilyCumulant ν s) := by
    rw [hdom, hκ_eq]; exact convexOn_mvCgf (ν.map s)
  refine ⟨hcd, hconv, fun θ hθ ↦ ?_⟩
  have hθ_int : θ ∈ interior (cumulantDomain (ν.map s)) := by rwa [hint_eq]
  have hid_int : Integrable id (mvTilt (ν.map s) θ) :=
    integrable_id_mvTilt hθ_int
  have hmap_Q : (expFamilyMeasure ν s θ).map s = mvTilt (ν.map s) θ :=
    map_expFamilyMeasure_eq_mvTilt hs hθ
  have hs_int : Integrable s (expFamilyMeasure ν s θ) := by
    rw [← hmap_Q] at hid_int
    exact (integrable_map_measure aestronglyMeasurable_id hs.aemeasurable).mp hid_int
  have hgrad : coordGradient (expFamilyCumulant ν s) θ = ∫ y, s y ∂(expFamilyMeasure ν s θ) := by
    ext i
    have hproj : (∫ y, s y ∂(expFamilyMeasure ν s θ)) i =
        ∫ y, s y i ∂(expFamilyMeasure ν s θ) := by
      simpa only [EuclideanSpace.coe_proj] using
        ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hs_int).symm
    have hmap_i : ∫ z, z i ∂(mvTilt (ν.map s) θ) =
        ∫ y, s y i ∂(expFamilyMeasure ν s θ) := by
      have hm_i : AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin k) ↦ z i)
          ((expFamilyMeasure ν s θ).map s) := (by fun_prop : Continuous _).aestronglyMeasurable
      rw [← hmap_Q, integral_map hs.aemeasurable hm_i]
    rw [coordGradient_apply, hκ_eq, coordinateDeriv_one_mvCgf_eq_integral hθ_int i,
      hmap_i, hproj]
  have hcd2 : ContDiffAt ℝ 2 (expFamilyCumulant ν s) θ :=
    (hcd.contDiffAt (hℰ_open.mem_nhds hθ)).of_le le_top
  have hpd : (coordHessian (expFamilyCumulant ν s) θ).PosDef := by
    rw [coordHessian_def, hκ_eq]
    exact posDef_hessianMatrix_mvCgf_of_injective hθ_int hinj_tilt
  exact ⟨hs_int, hgrad, isSymm_coordHessian hcd2, hpd⟩

end ExpFamilyRegularity

/-! ### 3. Empirical and population losses and almost sure BvM verification -/

section ExpFamilyTheorem
variable {𝒴 : Type*} [MeasurableSpace 𝒴] {k : ℕ}

/-- Normalized negative log-likelihood loss `f_n(θ, ω) = -n⁻¹ ∑_{i=0}^{n-1} log q(Y_i(ω) | θ)`
for an exponential family. -/
def expFamilyEmpiricalLoss {Ω : Type*} (ν : Measure 𝒴) (s : 𝒴 → EuclideanSpace ℝ (Fin k))
    (Y : ℕ → Ω → 𝒴) (n : ℕ) (θ : EuclideanSpace ℝ (Fin k)) (ω : Ω) : ℝ :=
  -(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Real.log (expFamilyDensity ν s θ (Y i ω))

theorem expFamilyEmpiricalLoss_def {Ω : Type*} (ν : Measure 𝒴) (s : 𝒴 → EuclideanSpace ℝ (Fin k))
    (Y : ℕ → Ω → 𝒴) (n : ℕ) (θ : EuclideanSpace ℝ (Fin k)) (ω : Ω) :
    expFamilyEmpiricalLoss ν s Y n θ ω =
      -(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Real.log (expFamilyDensity ν s θ (Y i ω)) := by rfl

@[simp, grind =] theorem expFamilyEmpiricalLoss_apply {Ω : Type*} (ν : Measure 𝒴)
    (s : 𝒴 → EuclideanSpace ℝ (Fin k)) (Y : ℕ → Ω → 𝒴) (n : ℕ) (θ : EuclideanSpace ℝ (Fin k))
    (ω : Ω) :
    expFamilyEmpiricalLoss ν s Y n θ ω =
      -(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Real.log (expFamilyDensity ν s θ (Y i ω)) := by rfl

theorem expFamilyEmpiricalLoss_zero {Ω : Type*} (ν : Measure 𝒴)
    (s : 𝒴 → EuclideanSpace ℝ (Fin k)) (Y : ℕ → Ω → 𝒴) (θ : EuclideanSpace ℝ (Fin k)) (ω : Ω) :
    expFamilyEmpiricalLoss ν s Y 0 θ ω = 0 := by simp [expFamilyEmpiricalLoss]

/-- For `n ≠ 0`, `expFamilyEmpiricalLoss ν s Y n θ ω = κ(θ) - ⟪θ, n⁻¹ ∑_{i < n} s(Y_i(ω))⟫_ℝ`. -/
theorem expFamilyEmpiricalLoss_eq_sub_inner {Ω : Type*} (ν : Measure 𝒴)
    (s : 𝒴 → EuclideanSpace ℝ (Fin k)) (Y : ℕ → Ω → 𝒴) {n : ℕ} (hn : n ≠ 0)
    (θ : EuclideanSpace ℝ (Fin k)) (ω : Ω) :
    expFamilyEmpiricalLoss ν s Y n θ ω =
      expFamilyCumulant ν s θ - ⟪θ, (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, s (Y i ω)⟫_ℝ := by
  have hn_cast : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  simp only [expFamilyEmpiricalLoss_apply, log_expFamilyDensity, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, inner_smul_right, inner_sum]
  field_simp [hn_cast]; ring

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Population exponential-family loss `f(θ) = -∫ log q(Y₀(ω) | θ) dP(ω)`. -/
def expFamilyPopulationLoss (ν : Measure 𝒴) (s : 𝒴 → EuclideanSpace ℝ (Fin k)) (P : Measure Ω)
    (Y₀ : Ω → 𝒴) (θ : EuclideanSpace ℝ (Fin k)) : ℝ :=
  -∫ ω, Real.log (expFamilyDensity ν s θ (Y₀ ω)) ∂P

theorem expFamilyPopulationLoss_def (ν : Measure 𝒴) (s : 𝒴 → EuclideanSpace ℝ (Fin k))
    (P : Measure Ω) (Y₀ : Ω → 𝒴) (θ : EuclideanSpace ℝ (Fin k)) :
    expFamilyPopulationLoss ν s P Y₀ θ = -∫ ω, Real.log (expFamilyDensity ν s θ (Y₀ ω)) ∂P := by
  rfl

@[simp, grind =] theorem expFamilyPopulationLoss_apply (ν : Measure 𝒴)
    (s : 𝒴 → EuclideanSpace ℝ (Fin k)) (P : Measure Ω) (Y₀ : Ω → 𝒴)
    (θ : EuclideanSpace ℝ (Fin k)) :
    expFamilyPopulationLoss ν s P Y₀ θ = -∫ ω, Real.log (expFamilyDensity ν s θ (Y₀ ω)) ∂P := by
  rfl

/-- Under a probability measure `P` with integrable `s ∘ Y₀`, `expFamilyPopulationLoss` equals
`κ(θ) - ⟪θ, ∫ s(Y₀) dP⟫_ℝ`. -/
theorem expFamilyPopulationLoss_eq_sub_inner (ν : Measure 𝒴) (s : 𝒴 → EuclideanSpace ℝ (Fin k))
    (P : Measure Ω) [IsProbabilityMeasure P] {Y₀ : Ω → 𝒴}
    (hs_int : Integrable (fun ω ↦ s (Y₀ ω)) P) (θ : EuclideanSpace ℝ (Fin k)) :
    expFamilyPopulationLoss ν s P Y₀ θ =
      expFamilyCumulant ν s θ - ⟪θ, ∫ ω, s (Y₀ ω) ∂P⟫_ℝ := by
  have hlin_int : Integrable (fun ω ↦ ⟪θ, s (Y₀ ω)⟫_ℝ) P :=
    (innerSL ℝ θ).integrable_comp hs_int
  have hinner_comm : ∫ ω, ⟪θ, s (Y₀ ω)⟫_ℝ ∂P = ⟪θ, ∫ ω, s (Y₀ ω) ∂P⟫_ℝ := by
    simpa only [innerSL_apply_apply] using (innerSL ℝ θ).integral_comp_comm hs_int
  simp only [expFamilyPopulationLoss_apply, log_expFamilyDensity]
  rw [integral_sub hlin_int (integrable_const _), integral_const, probReal_univ, one_smul,
    hinner_comm]
  ring

private lemma coordinateDeriv_one_inner_const (v θ : EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    TauCeti.coordinateDeriv [i] (fun η ↦ ⟪η, v⟫_ℝ) θ = v i := by
  have hfun : (fun η : EuclideanSpace ℝ (Fin k) ↦ ⟪η, v⟫_ℝ) = ⇑(innerSL ℝ v) := by
    ext η; exact real_inner_comm v η
  rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil, hfun,
    (innerSL ℝ v).fderiv, innerSL_apply_apply, EuclideanSpace.inner_single_right, one_mul,
    conj_trivial]

private lemma coordinateDeriv_two_inner_const (v θ : EuclideanSpace ℝ (Fin k)) (i j : Fin k) :
    TauCeti.coordinateDeriv [i, j] (fun η ↦ ⟪η, v⟫_ℝ) θ = 0 := by
  have h1 : TauCeti.coordinateDeriv [j] (fun η ↦ ⟪η, v⟫_ℝ) = Function.const _ (v j) := by
    ext η; exact coordinateDeriv_one_inner_const v η j
  rw [TauCeti.coordinateDeriv_cons, h1, fderiv_const]; rfl

private lemma coordinateDeriv_three_inner_const (v θ : EuclideanSpace ℝ (Fin k))
    (i j l : Fin k) :
    TauCeti.coordinateDeriv [i, j, l] (fun η ↦ ⟪η, v⟫_ℝ) θ = 0 := by
  have h2 : TauCeti.coordinateDeriv [j, l] (fun η ↦ ⟪η, v⟫_ℝ) = Function.const _ 0 := by
    ext η; exact coordinateDeriv_two_inner_const v η j l
  rw [TauCeti.coordinateDeriv_cons, h2, fderiv_const]; rfl

/-- **Exponential families theorem**: for an identifiable natural exponential family on an open
natural parameter space `Θ = expFamilyDomain ν s` and i.i.d. observations `Y : ℕ → Ω → 𝒴` whose
mean sufficient statistic matches `∫ s(y) dQ_{θ₀}(y)` at `θ₀ ∈ Θ`, on any open ball `E` with
`θ₀ ∈ E` and `closure E ⊆ Θ`, almost surely `expFamilyEmpiricalLoss` and `expFamilyPopulationLoss`
satisfy all deterministic regularity, convexity, convergence, stationarity, positive-definite
Hessian, and uniform third-derivative boundedness hypotheses of the Bernstein–von Mises theorem. -/
theorem expFamily_satisfies_altogether {ν : Measure 𝒴} {s : 𝒴 → EuclideanSpace ℝ (Fin k)}
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → 𝒴}
    {θ₀ : EuclideanSpace ℝ (Fin k)} {E : Set (EuclideanSpace ℝ (Fin k))}
    (hs : Measurable s)
    (hℰ_open : IsOpen (expFamilyDomain ν s))
    (hQ_inj : Set.InjOn (expFamilyMeasure ν s) (expFamilyDomain ν s))
    (hindep : iIndepFun Y P)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    (hθ₀ : θ₀ ∈ expFamilyDomain ν s)
    (hs_int : Integrable (fun ω ↦ s (Y 0 ω)) P)
    (hmom : ∫ ω, s (Y 0 ω) ∂P = ∫ y, s y ∂(expFamilyMeasure ν s θ₀))
    (hE_ball : ∃ c : EuclideanSpace ℝ (Fin k), ∃ r > 0, E = Metric.ball c r)
    (hE_sub : closure E ⊆ expFamilyDomain ν s) :
    let Θ := expFamilyDomain ν s
    let f_n := expFamilyEmpiricalLoss ν s Y
    let f := expFamilyPopulationLoss ν s P (Y 0)
    ∀ᵐ ω ∂P,
      (∀ n, Measurable (fun θ ↦ f_n n θ ω)) ∧
      (∀ n, ContDiffOn ℝ 3 (fun θ ↦ f_n n θ ω) E) ∧
      (∀ n, ConvexOn ℝ Θ (fun θ ↦ f_n n θ ω)) ∧
      (∀ θ ∈ Θ, Tendsto (fun n ↦ f_n n θ ω) atTop (𝓝 (f θ))) ∧
      coordGradient f θ₀ = 0 ∧
      (coordHessian f θ₀).PosDef ∧
      (∃ C : ℝ, ∀ n, ∀ θ ∈ E, frobeniusNormThree (fun η ↦ f_n n η ω) θ ≤ C) := by
  set Θ := expFamilyDomain ν s
  set κ := expFamilyCumulant ν s
  set f_n := expFamilyEmpiricalLoss ν s Y
  set f := expFamilyPopulationLoss ν s P (Y 0)
  set s₀ := ∫ ω, s (Y 0 ω) ∂P
  obtain ⟨c_E, r_E, hr_E, hE_eq⟩ := hE_ball
  have hE_open : IsOpen E := hE_eq ▸ isOpen_ball
  have hE_bdd : Bornology.IsBounded E := hE_eq ▸ isBounded_ball
  have hE_Θ : E ⊆ Θ := subset_closure.trans hE_sub
  obtain ⟨hκ_cd, hκ_conv, hκ_pt⟩ := contDiffOn_and_posDef_expFamilyCumulant hs hℰ_open hQ_inj
  obtain ⟨_, hκ_grad₀, _, hκ_pd₀⟩ := hκ_pt θ₀ hθ₀
  have hκ_meas : Measurable κ := by
    classical
    have hκ_contOn : ContinuousOn κ Θ := hκ_cd.continuousOn
    have hκ_off : ∀ θ ∉ Θ, κ θ = 0 := fun θ hθ ↦ by
      rw [show κ = expFamilyCumulant ν s from rfl, expFamilyCumulant_def]
      simp only [Θ, mem_expFamilyDomain_iff, not_and, not_not] at hθ
      by_cases h0 : expFamilyPartition ν s θ = 0
      · simp [h0]
      · simp [hθ h0]
    have hpw : κ = Θ.piecewise κ (fun _ ↦ (0 : ℝ)) := by
      ext θ; by_cases h : θ ∈ Θ <;> simp [Set.piecewise, h, hκ_off]
    rw [hpw]
    exact hκ_contOn.measurable_piecewise continuousOn_const hℰ_open.measurableSet
  have hf_eq : f = fun θ ↦ κ θ - ⟪θ, s₀⟫_ℝ := by
    ext θ; exact expFamilyPopulationLoss_eq_sub_inner ν s P hs_int θ
  have hκ_diff_at : ∀ θ ∈ Θ, DifferentiableAt ℝ κ θ := fun θ hθ ↦
    (hκ_cd.contDiffAt (hℰ_open.mem_nhds hθ)).differentiableAt (by simp)
  have hκ_diff2_at : ∀ θ ∈ Θ, DifferentiableAt ℝ (fderiv ℝ κ) θ := fun θ hθ ↦
    (((hκ_cd.contDiffAt (hℰ_open.mem_nhds hθ)).of_le (m := 2) le_top).fderiv_right
      (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hsub_grad : ∀ (v : EuclideanSpace ℝ (Fin k)), ∀ θ ∈ Θ,
      coordGradient (fun η ↦ κ η - ⟪η, v⟫_ℝ) θ = coordGradient κ θ - v := fun v θ hθ ↦ by
    ext i
    have hd_lin : HasFDerivAt (fun η ↦ ⟪η, v⟫_ℝ) (innerSL ℝ v) θ := by
      have hfn : (fun η : EuclideanSpace ℝ (Fin k) ↦ ⟪η, v⟫_ℝ) = ⇑(innerSL ℝ v) := by
        ext η; exact real_inner_comm v η
      rw [hfn]; exact (innerSL ℝ v).hasFDerivAt
    have hd_sub : fderiv ℝ (fun η ↦ κ η - ⟪η, v⟫_ℝ) θ = fderiv ℝ κ θ - innerSL ℝ v :=
      ((hκ_diff_at θ hθ).hasFDerivAt.sub hd_lin).fderiv
    simp only [coordGradient_apply, PiLp.sub_apply, TauCeti.coordinateDeriv_cons,
      TauCeti.coordinateDeriv_nil, hd_sub, sub_apply, innerSL_apply_apply,
      EuclideanSpace.inner_single_right, one_mul, conj_trivial]
  have hsub_hess : ∀ (v : EuclideanSpace ℝ (Fin k)), ∀ θ ∈ Θ,
      coordHessian (fun η ↦ κ η - ⟪η, v⟫_ℝ) θ = coordHessian κ θ := fun v θ hθ ↦ by
    ext i j
    have hev : TauCeti.coordinateDeriv [j] (fun η ↦ κ η - ⟪η, v⟫_ℝ) =ᶠ[𝓝 θ]
        fun η ↦ TauCeti.coordinateDeriv [j] κ η - v j := by
      filter_upwards [hℰ_open.mem_nhds hθ] with η hη
      simpa only [coordGradient_apply, PiLp.sub_apply] using
        congrArg (fun w : EuclideanSpace ℝ (Fin k) ↦ w j) (hsub_grad v η hη)
    have hd_κj : DifferentiableAt ℝ (TauCeti.coordinateDeriv [j] κ) θ := by
      have hfn : TauCeti.coordinateDeriv [j] κ =
          (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))) ∘ fderiv ℝ κ := by
        ext η; rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]; rfl
      rw [hfn]
      exact (ContinuousLinearMap.apply ℝ ℝ _).differentiableAt.comp θ (hκ_diff2_at θ hθ)
    have hd_sub2 : fderiv ℝ (fun η ↦ TauCeti.coordinateDeriv [j] κ η - v j) θ =
        fderiv ℝ (TauCeti.coordinateDeriv [j] κ) θ := by
      have h := (hd_κj.hasFDerivAt.sub (hasFDerivAt_const (v j) θ)).fderiv
      rwa [sub_zero] at h
    rw [coordHessian_apply, coordHessian_apply, TauCeti.coordinateDeriv_cons, hev.fderiv_eq,
      hd_sub2, ← TauCeti.coordinateDeriv_cons]
  have hsub_three : ∀ (v : EuclideanSpace ℝ (Fin k)), ∀ θ ∈ Θ, ∀ i j l : Fin k,
      TauCeti.coordinateDeriv [i, j, l] (fun η ↦ κ η - ⟪η, v⟫_ℝ) θ =
        TauCeti.coordinateDeriv [i, j, l] κ θ := fun v θ hθ i j l ↦ by
    have hev : TauCeti.coordinateDeriv [j, l] (fun η ↦ κ η - ⟪η, v⟫_ℝ) =ᶠ[𝓝 θ]
        TauCeti.coordinateDeriv [j, l] κ := by
      filter_upwards [hℰ_open.mem_nhds hθ] with η hη
      simpa only [coordHessian_apply] using
        congrArg (fun M : Matrix (Fin k) (Fin k) ℝ ↦ M j l) (hsub_hess v η hη)
    rw [TauCeti.coordinateDeriv_cons, hev.fderiv_eq, ← TauCeti.coordinateDeriv_cons]
  have hf_grad₀ : coordGradient f θ₀ = 0 := by
    rw [hf_eq, hsub_grad s₀ θ₀ hθ₀, hκ_grad₀, hmom, sub_self]
  have hf_pd₀ : (coordHessian f θ₀).PosDef := by
    rw [hf_eq, hsub_hess s₀ θ₀ hθ₀]; exact hκ_pd₀
  have hκ3_cont : ContinuousOn (frobeniusNormThree κ) (closure E) := by
    have hsum_cont : ContinuousOn
        (fun θ ↦ ∑ i : Fin k, ∑ j : Fin k, ∑ l : Fin k,
          (TauCeti.coordinateDeriv [i, j, l] κ θ) ^ 2) (closure E) := by
      refine continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦
        continuousOn_finsetSum _ fun l _ ↦ ?_
      have hcd_3 : ContDiffOn ℝ 3 κ Θ := hκ_cd.of_le le_top
      have hpart : ContinuousOn (TauCeti.coordinateDeriv [i, j, l] κ) Θ := by
        have hfn : Set.EqOn (TauCeti.coordinateDeriv [i, j, l] κ)
            (fun θ ↦ iteratedFDeriv ℝ 3 κ θ
              fun r ↦ EuclideanSpace.single ([i, j, l].get r) 1) Θ := fun θ hθ ↦
          ContDiff.coordinateDeriv_eq_iteratedFDeriv_of_contDiffAt [i, j, l]
            (hcd_3.contDiffAt (hℰ_open.mem_nhds hθ))
        exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin k)) ℝ
          (fun r ↦ EuclideanSpace.single ([i, j, l].get r) 1)).continuous.comp_continuousOn
            (ContinuousOn.continuousOn_iteratedFDeriv hcd_3 hℰ_open le_rfl)).congr hfn
      exact (hpart.pow 2).mono hE_sub
    exact (Real.continuous_sqrt.comp_continuousOn hsum_cont).congr
      fun θ _ ↦ frobeniusNormThree_apply κ θ
  obtain ⟨M₃, hM₃⟩ := hE_bdd.isCompact_closure.exists_bound_of_continuousOn hκ3_cont
  set C₃ : ℝ := max M₃ 0
  have hpair_indep : Pairwise (Function.onFun (· ⟂ᵢ[P] ·) fun i ω ↦ s (Y i ω)) := fun i j hij ↦
    (hindep.indepFun hij).comp hs hs
  have hs_ident : ∀ i, IdentDistrib (fun ω ↦ s (Y i ω)) (fun ω ↦ s (Y 0 ω)) P P := fun i ↦
    (hident i).comp hs
  have hslln := strong_law_ae (fun i ω ↦ s (Y i ω)) hs_int hpair_indep hs_ident
  filter_upwards [hslln] with ω hω
  refine ⟨fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_, fun θ hθ ↦ ?_, hf_grad₀, hf_pd₀,
    ⟨C₃, fun n θ hθ ↦ ?_⟩⟩
  · rcases eq_or_ne n 0 with rfl | hn
    · simp [f_n, measurable_const]
    · set sn := (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, s (Y i ω)
      have hfn_eq : (fun θ ↦ f_n n θ ω) = fun θ ↦ κ θ - innerSL ℝ sn θ := by
        ext θ; dsimp only [f_n]
        rw [expFamilyEmpiricalLoss_eq_sub_inner ν s Y hn θ ω, innerSL_apply_apply, real_inner_comm]
      rw [hfn_eq]
      exact hκ_meas.sub (innerSL ℝ sn).continuous.measurable
  · rcases eq_or_ne n 0 with rfl | hn
    · simp [f_n, contDiffOn_const]
    · set sn := (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, s (Y i ω)
      have hfn_eq : (fun θ ↦ f_n n θ ω) = fun θ ↦ κ θ - innerSL ℝ sn θ := by
        ext θ; dsimp only [f_n]
        rw [expFamilyEmpiricalLoss_eq_sub_inner ν s Y hn θ ω, innerSL_apply_apply, real_inner_comm]
      rw [hfn_eq]
      exact ((hκ_cd.of_le le_top).mono hE_Θ).sub (innerSL ℝ sn).contDiff.contDiffOn
  · rcases eq_or_ne n 0 with rfl | hn
    · simpa [f_n] using convexOn_const (0 : ℝ) hκ_conv.1
    · set sn := (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, s (Y i ω)
      have hfn_eq : (fun θ ↦ f_n n θ ω) = fun θ ↦ κ θ - ⟪θ, sn⟫_ℝ := by
        ext θ; exact expFamilyEmpiricalLoss_eq_sub_inner ν s Y hn θ ω
      rw [hfn_eq]
      have hlin_concave : ConcaveOn ℝ Θ (fun θ ↦ ⟪θ, sn⟫_ℝ) := by
        have hl : (fun θ : EuclideanSpace ℝ (Fin k) ↦ ⟪θ, sn⟫_ℝ) = (innerSL ℝ sn).toLinearMap := by
          ext θ; exact real_inner_comm sn θ
        rw [hl]; exact LinearMap.concaveOn _ hκ_conv.1
      exact hκ_conv.sub hlin_concave
  · have hinner_lim : Tendsto
        (fun n : ℕ ↦ κ θ - ⟪θ, (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, s (Y i ω)⟫_ℝ)
        atTop (𝓝 (κ θ - ⟪θ, s₀⟫_ℝ)) :=
      tendsto_const_nhds.sub ((tendsto_const_nhds (x := θ)).inner hω)
    rw [hf_eq]
    exact hinner_lim.congr' ((eventually_ne_atTop 0).mono fun n hn ↦
      (expFamilyEmpiricalLoss_eq_sub_inner ν s Y hn θ ω).symm)
  · rcases eq_or_ne n 0 with rfl | hn
    · simp only [f_n, expFamilyEmpiricalLoss_zero]
      have h0 : frobeniusNormThree (fun _ : EuclideanSpace ℝ (Fin k) ↦ (0 : ℝ)) θ = 0 := by
        rw [frobeniusNormThree_apply]
        have hc : ∀ i j l : Fin k,
            TauCeti.coordinateDeriv [i, j, l]
              (fun _ : EuclideanSpace ℝ (Fin k) ↦ (0 : ℝ)) θ = 0 := fun i j l ↦ by
          rw [ContDiff.coordinateDeriv_eq_iteratedFDeriv_of_contDiffAt [i, j, l] contDiffAt_const]
          dsimp only [List.length_cons, List.length_nil]
          rw [iteratedFDeriv_const_of_ne (by norm_num : (3 : ℕ) ≠ 0)]
          simp
        simp [hc]
      rw [h0]; exact le_max_right M₃ 0
    · have hfn_eq : (fun η ↦ f_n n η ω) =
          fun η ↦ κ η - ⟪η, (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, s (Y i ω)⟫_ℝ := by
        ext η; exact expFamilyEmpiricalLoss_eq_sub_inner ν s Y hn η ω
      have hfrob_eq : frobeniusNormThree (fun η ↦ f_n n η ω) θ = frobeniusNormThree κ θ := by
        rw [hfn_eq, frobeniusNormThree_apply, frobeniusNormThree_apply]
        simp_rw [hsub_three _ θ (hE_Θ hθ)]
      rw [hfrob_eq]
      exact ((le_abs_self _).trans (by
        simpa only [Real.norm_eq_abs] using hM₃ θ (subset_closure hθ))).trans (le_max_left M₃ 0)

end ExpFamilyTheorem

/-! ### 4. Planar Rademacher exponential-family witness (`k = 2`) -/

section PlanarWitness

/-- Two-dimensional non-degenerate exponential-family witness on `EuclideanSpace ℝ (Fin 2)`: under
`ν = rademacherSquareMeasure` with canonical statistic `s = id`, for any target parameter `θ₀ ∈ ℝ²`
and radius `r > 0`, the infinite product measure of `mvTilt rademacherSquareMeasure θ₀`
inhabits every hypothesis of `expFamily_satisfies_altogether` on `Metric.ball θ₀ r`. -/
theorem rademacherExpFamily_witness (θ₀ : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) :
    let ν := rademacherSquareMeasure
    let s : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
    let Q₀ := mvTilt ν θ₀
    let P : Measure (ℕ → EuclideanSpace ℝ (Fin 2)) := Measure.infinitePi fun _ : ℕ ↦ Q₀
    let Y : ℕ → (ℕ → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) := fun i ω ↦ ω i
    let E := Metric.ball θ₀ r
    expFamilyDomain ν s = Set.univ ∧
      IsProbabilityMeasure P ∧
      (∀ᵐ ω ∂P,
        (∀ n, Measurable (fun θ ↦ expFamilyEmpiricalLoss ν s Y n θ ω)) ∧
        (∀ n, ContDiffOn ℝ 3 (fun θ ↦ expFamilyEmpiricalLoss ν s Y n θ ω) E) ∧
        (∀ n, ConvexOn ℝ (expFamilyDomain ν s) (fun θ ↦ expFamilyEmpiricalLoss ν s Y n θ ω)) ∧
        (∀ θ ∈ expFamilyDomain ν s,
          Tendsto (fun n ↦ expFamilyEmpiricalLoss ν s Y n θ ω) atTop
            (𝓝 (expFamilyPopulationLoss ν s P (Y 0) θ))) ∧
        coordGradient (expFamilyPopulationLoss ν s P (Y 0)) θ₀ = 0 ∧
        (coordHessian (expFamilyPopulationLoss ν s P (Y 0)) θ₀).PosDef ∧
        (∃ C : ℝ, ∀ n, ∀ θ ∈ E,
          frobeniusNormThree (fun η ↦ expFamilyEmpiricalLoss ν s Y n η ω) θ ≤ C)) := by
  set ν := rademacherSquareMeasure
  set s : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
  have hdom : expFamilyDomain ν s = Set.univ := by
    rw [expFamilyDomain_eq_cumulantDomain measurable_id, Measure.map_id]
    exact cumulantDomain_rademacherSquareMeasure
  have hθ₀_c : θ₀ ∈ cumulantDomain ν := by simp [ν]
  have hQ₀_prob : IsProbabilityMeasure (mvTilt ν θ₀) :=
    isProbabilityMeasure_mvTilt_of_mem_cumulantDomain hθ₀_c
  set P : Measure (ℕ → EuclideanSpace ℝ (Fin 2)) :=
    Measure.infinitePi fun _ : ℕ ↦ mvTilt ν θ₀
  let Y : ℕ → (ℕ → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) := fun i ω ↦ ω i
  have hY_meas : ∀ i : ℕ, Measurable (Y i) := fun i ↦ measurable_pi_apply i
  have hQ_eq : ∀ η, expFamilyMeasure ν s η = mvTilt ν η := fun η ↦ by
    have hmap := map_expFamilyMeasure_eq_mvTilt (ν := ν) (s := s) measurable_id
      (η := η) (by rw [hdom]; trivial)
    simpa [s] using hmap
  have hQ_inj : Set.InjOn (expFamilyMeasure ν s) (expFamilyDomain ν s) := by
    intro η₁ _ η₂ _ h12
    rw [hQ_eq, hQ_eq] at h12
    exact injective_mvTilt_rademacherSquareMeasure h12
  have hindep : iIndepFun Y P := by
    simpa [Y, P] using iIndepFun_infinitePi (P := fun _ : ℕ ↦ mvTilt ν θ₀)
      (X := fun _ (x : EuclideanSpace ℝ (Fin 2)) ↦ x) (fun _ ↦ measurable_id)
  have hmap_eval : ∀ i : ℕ, P.map (Y i) = mvTilt ν θ₀ := fun i ↦
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ mvTilt ν θ₀) i
  have hident : ∀ i, IdentDistrib (Y i) (Y 0) P P := fun i ↦
    { aemeasurable_fst := (hY_meas i).aemeasurable
      aemeasurable_snd := (hY_meas 0).aemeasurable
      map_eq := by rw [hmap_eval i, hmap_eval 0] }
  have hid_int : Integrable id (mvTilt ν θ₀) :=
    integrable_id_mvTilt (by simp [ν])
  have hs_int : Integrable (fun ω ↦ s (Y 0 ω)) P := by
    rw [← hmap_eval 0] at hid_int
    exact (integrable_map_measure aestronglyMeasurable_id (hY_meas 0).aemeasurable).mp hid_int
  have hmom : ∫ ω, s (Y 0 ω) ∂P = ∫ y, s y ∂(expFamilyMeasure ν s θ₀) := by
    rw [hQ_eq θ₀, ← hmap_eval 0]
    exact (integral_map (hY_meas 0).aemeasurable aestronglyMeasurable_id).symm
  refine ⟨hdom, inferInstance, expFamily_satisfies_altogether (s := s) measurable_id
    (hdom ▸ isOpen_univ) hQ_inj hindep hident (by rw [hdom]; trivial) hs_int hmom
    ⟨θ₀, r, hr, rfl⟩ (by rw [hdom]; exact subset_univ _)⟩

end PlanarWitness

end Papers.arxiv_1907_09611

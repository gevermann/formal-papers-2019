module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jeffrey W. Miller, "Asymptotic normality, concentration, and coverage of generalized posteriors",
arXiv:1907.09611 (v2), https://arxiv.org/abs/1907.09611v2. Original paper copyright (c) 2019-2021
Jeffrey W. Miller, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Convex.UniformConvergence
public import PaperLib.Analysis.Matrix.ParameterSeparableGradient.Basic
public import Mathlib.Probability.IdentDistrib
public import Papers.arxiv_1907_09611.AsymptoticNormality
public import Papers.arxiv_1907_09611.ExponentialFamilies

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw

/-!
# Pseudolikelihood posteriors and almost sure Bernstein–von Mises regularity

This module formalizes generalized posteriors for one-parameter exponential-family
pseudolikelihoods and proves almost sure satisfaction of the deterministic Bernstein–von Mises
regularity conditions from Jeffrey W. Miller, *Asymptotic normality, concentration, and coverage
of generalized posteriors* (`arXiv:1907.09611`, v2), under standard Lean axioms.

## Main declarations
* `pseudolikCanonicalStat`, `pseudolikDomain`, `pseudolikCumulant`, `pseudolikDensity`,
  `pseudolikMeasure`: one-parameter exponential-family primitives obtained by embedding a scalar
  sufficient statistic `s : 𝒴 → ℝ` into `EuclideanSpace ℝ (Fin 1)`.
* `deriv_two_pseudolikCumulant_pos`, `coordinateDeriv_one_comp_inner`,
  `coordinateDeriv_two_comp_inner`, `coordinateDeriv_three_comp_inner`: strict positivity of
  `κ''(η)` on identifiable open natural domains and third-order directional chain rules for
  `θ ↦ κ ⟪θ, x⟫_ℝ`.
* `ae_forall_tendsto_of_convexOn_tendsto`: Rockafellar countable-dense lifting of pointwise almost
  sure convergence of convex losses on an open convex domain to simultaneous almost sure
  convergence everywhere on the domain.
* `pseudolikSeqEmpiricalLoss`, `pseudolikSeqPopulationLoss`, `pseudolikEmpiricalLoss`,
  `pseudolikPopulationLoss`, `pseudolikSeq_satisfies_altogether`,
  `pseudolik_satisfies_altogether`, `pseudolikSeq_bvm_laplace_and_concentration`,
  `pseudolik_bvm_laplace_and_concentration`: normalized empirical/population losses and
  almost sure Bernstein–von Mises, Laplace approximation, and posterior concentration theorems.
* `pseudolik_rademacher_witness`: planar non-degenerate i.i.d. Rademacher pseudolikelihood witness
  inhabiting every hypothesis of `pseudolik_satisfies_altogether`.

## Source correspondence
* `section:pseudolikelihood` (`arXiv:1907.09611v2`).
* `condition:pseudolik` — `pseudolikDomain`, `pseudolikCumulant`, `pseudolikDensity`,
  `pseudolikMeasure`, `pseudolik_satisfies_altogether`.
* `theorem:pseudolik` — `pseudolikSeq_satisfies_altogether`, `pseudolik_satisfies_altogether`,
  `pseudolikSeq_bvm_laplace_and_concentration`, `pseudolik_bvm_laplace_and_concentration`.

## Formalization Notes
None.
-/

public section
noncomputable section

open Convex Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal ProbabilityTheory
  RealInnerProductSpace Topology

namespace Papers.arxiv_1907_09611

/-! ### 1. One-parameter exponential-family pseudolikelihood primitives -/

section PseudolikPrimitives
variable {𝒴 : Type*}

private def toEucOneCLM : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))

private lemma toEucOneCLM_apply (η : ℝ) :
    toEucOneCLM η = EuclideanSpace.single (0 : Fin 1) η := by
  ext i
  rw [Fin.fin_one_eq_zero i]
  simp [toEucOneCLM, ContinuousLinearMap.smulRight_apply]

private lemma ofEucOne_toEucOne (v : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace.single (0 : Fin 1) (v 0) = v := by
  ext i
  rw [Fin.fin_one_eq_zero i]
  simp [EuclideanSpace.single]

private lemma single_zero_inner_single_zero (a b : ℝ) :
    ⟪EuclideanSpace.single (0 : Fin 1) a, EuclideanSpace.single (0 : Fin 1) b⟫_ℝ = a * b := by
  simp [EuclideanSpace.inner_single_right, mul_comm]

/-- Canonical 1D sufficient statistic embedding `y ↦ EuclideanSpace.single 0 (s y)` for a
scalar statistic `s : 𝒴 → ℝ`. -/
def pseudolikCanonicalStat (s : 𝒴 → ℝ) (y : 𝒴) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single (0 : Fin 1) (s y)

theorem pseudolikCanonicalStat_def (s : 𝒴 → ℝ) (y : 𝒴) :
    pseudolikCanonicalStat s y = EuclideanSpace.single (0 : Fin 1) (s y) := by rfl

@[simp, grind =] theorem pseudolikCanonicalStat_apply (s : 𝒴 → ℝ) (y : 𝒴) (i : Fin 1) :
    pseudolikCanonicalStat s y i = s y := by
  rw [Fin.fin_one_eq_zero i]
  simp [pseudolikCanonicalStat]

variable [MeasurableSpace 𝒴]

/-- Measurability equivalence between `pseudolikCanonicalStat s` and `s`. -/
theorem measurable_pseudolikCanonicalStat_iff {s : 𝒴 → ℝ} :
    Measurable (pseudolikCanonicalStat s) ↔ Measurable s := by
  refine ⟨fun h ↦ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.measurable.comp h,
    fun hs ↦ ?_⟩
  have heq : pseudolikCanonicalStat s = toEucOneCLM ∘ s := funext fun y ↦ by
    rw [Function.comp_apply, toEucOneCLM_apply, pseudolikCanonicalStat_def]
  rw [heq]
  exact toEucOneCLM.continuous.measurable.comp hs

/-- Scalar natural parameter domain `ℰ ⊆ ℝ` for the 1D exponential family generated by
`(ν, s)`. -/
def pseudolikDomain (ν : Measure 𝒴) (s : 𝒴 → ℝ) : Set ℝ :=
  {η | EuclideanSpace.single (0 : Fin 1) η ∈ expFamilyDomain ν (pseudolikCanonicalStat s)}

theorem pseudolikDomain_def (ν : Measure 𝒴) (s : 𝒴 → ℝ) :
    pseudolikDomain ν s =
      {η | EuclideanSpace.single (0 : Fin 1) η ∈ expFamilyDomain ν (pseudolikCanonicalStat s)} :=
  by rfl

@[simp, grind =] theorem mem_pseudolikDomain_iff {ν : Measure 𝒴} {s : 𝒴 → ℝ} {η : ℝ} :
    η ∈ pseudolikDomain ν s ↔
      expFamilyPartition ν (pseudolikCanonicalStat s) (EuclideanSpace.single 0 η) ≠ 0 ∧
        expFamilyPartition ν (pseudolikCanonicalStat s) (EuclideanSpace.single 0 η) ≠ ⊤ := by
  simp only [pseudolikDomain_def, Set.mem_ofPred_eq, mem_expFamilyDomain_iff]

/-- Characterization of `η ∈ pseudolikDomain ν s` via non-nullity and integrability of
`y ↦ exp (η * s y)`. -/
theorem mem_pseudolikDomain_iff_integrable {ν : Measure 𝒴} {s : 𝒴 → ℝ} (hs : Measurable s)
    {η : ℝ} :
    η ∈ pseudolikDomain ν s ↔
      (∫⁻ y, ENNReal.ofReal (Real.exp (η * s y)) ∂ν) ≠ 0 ∧
        Integrable (fun y ↦ Real.exp (η * s y)) ν := by
  have hpart : expFamilyPartition ν (pseudolikCanonicalStat s) (EuclideanSpace.single 0 η) =
      ∫⁻ y, ENNReal.ofReal (Real.exp (η * s y)) ∂ν := by
    rw [expFamilyPartition_def]
    congr 1 with y
    rw [pseudolikCanonicalStat_def, single_zero_inner_single_zero]
  have hcont : Continuous fun y : ℝ ↦ Real.exp (η * y) := by fun_prop
  have hae : AEStronglyMeasurable (fun y ↦ Real.exp (η * s y)) ν :=
    (hcont.measurable.comp hs).aestronglyMeasurable
  have hint : (∫⁻ y, ENNReal.ofReal (Real.exp (η * s y)) ∂ν) ≠ ⊤ ↔
      Integrable (fun y ↦ Real.exp (η * s y)) ν := by
    rw [Integrable, HasFiniteIntegral, lt_top_iff_ne_top, and_iff_right hae]
    have heq : (fun y ↦ ‖Real.exp (η * s y)‖ₑ) = fun y ↦ ENNReal.ofReal (Real.exp (η * s y)) := by
      ext y; rw [← ofReal_norm, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [heq]
  rw [mem_pseudolikDomain_iff, hpart, hint]

/-- Scalar cumulant generating function `κ(η) = log ∫ exp(η s(y)) dν(y)` for `(ν, s)`. -/
def pseudolikCumulant (ν : Measure 𝒴) (s : 𝒴 → ℝ) (η : ℝ) : ℝ :=
  expFamilyCumulant ν (pseudolikCanonicalStat s) (EuclideanSpace.single (0 : Fin 1) η)

theorem pseudolikCumulant_def (ν : Measure 𝒴) (s : 𝒴 → ℝ) (η : ℝ) :
    pseudolikCumulant ν s η =
      expFamilyCumulant ν (pseudolikCanonicalStat s) (EuclideanSpace.single (0 : Fin 1) η) := by
  rfl

/-- Bochner-integral representation `pseudolikCumulant ν s η = log ∫ exp(η * s y) dν(y)`. -/
theorem pseudolikCumulant_eq_log_integral {ν : Measure 𝒴} {s : 𝒴 → ℝ} (hs : Measurable s)
    (η : ℝ) :
    pseudolikCumulant ν s η = Real.log (∫ y, Real.exp (η * s y) ∂ν) := by
  rw [pseudolikCumulant_def,
    expFamilyCumulant_eq_log_integral (measurable_pseudolikCanonicalStat_iff.mpr hs)]
  congr 2 with y
  rw [pseudolikCanonicalStat_def, single_zero_inner_single_zero]

/-- Scalar exponential-family conditional density `q(y | η) = exp(η s(y) - κ(η))`. -/
def pseudolikDensity (ν : Measure 𝒴) (s : 𝒴 → ℝ) (η : ℝ) (y : 𝒴) : ℝ :=
  expFamilyDensity ν (pseudolikCanonicalStat s) (EuclideanSpace.single (0 : Fin 1) η) y

theorem pseudolikDensity_def (ν : Measure 𝒴) (s : 𝒴 → ℝ) (η : ℝ) (y : 𝒴) :
    pseudolikDensity ν s η y =
      expFamilyDensity ν (pseudolikCanonicalStat s) (EuclideanSpace.single (0 : Fin 1) η) y := by
  rfl

@[simp, grind =] theorem pseudolikDensity_apply (ν : Measure 𝒴) (s : 𝒴 → ℝ) (η : ℝ) (y : 𝒴) :
    pseudolikDensity ν s η y = Real.exp (η * s y - pseudolikCumulant ν s η) := by
  rw [pseudolikDensity_def, expFamilyDensity_apply, pseudolikCanonicalStat_def,
    single_zero_inner_single_zero, pseudolikCumulant_def]

/-- Strict positivity of `pseudolikDensity`. -/
theorem pseudolikDensity_pos (ν : Measure 𝒴) (s : 𝒴 → ℝ) (η : ℝ) (y : 𝒴) :
    0 < pseudolikDensity ν s η y := by
  rw [pseudolikDensity_apply]
  exact Real.exp_pos _

/-- Exact log-density identity `log q(y | η) = η * s(y) - κ(η)`. -/
theorem log_pseudolikDensity (ν : Measure 𝒴) (s : 𝒴 → ℝ) (η : ℝ) (y : 𝒴) :
    Real.log (pseudolikDensity ν s η y) = η * s y - pseudolikCumulant ν s η := by
  rw [pseudolikDensity_apply, Real.log_exp]

/-- One-parameter exponential-family model measure `Q_η(B) = ∫_B q(y | η) dν(y)`. -/
def pseudolikMeasure (ν : Measure 𝒴) (s : 𝒴 → ℝ) (η : ℝ) : Measure 𝒴 :=
  expFamilyMeasure ν (pseudolikCanonicalStat s) (EuclideanSpace.single (0 : Fin 1) η)

theorem pseudolikMeasure_def (ν : Measure 𝒴) (s : 𝒴 → ℝ) (η : ℝ) :
    pseudolikMeasure ν s η =
      expFamilyMeasure ν (pseudolikCanonicalStat s) (EuclideanSpace.single (0 : Fin 1) η) := by
  rfl

@[simp, grind =] theorem pseudolikMeasure_apply (ν : Measure 𝒴) (s : 𝒴 → ℝ) (η : ℝ)
    {B : Set 𝒴} (hB : MeasurableSet B) :
    pseudolikMeasure ν s η B =
      ∫⁻ y in B, ENNReal.ofReal (Real.exp (η * s y - pseudolikCumulant ν s η)) ∂ν := by
  rw [pseudolikMeasure_def, expFamilyMeasure_apply _ _ _ hB]
  congr 1 with y
  rw [expFamilyDensity_apply, pseudolikCanonicalStat_def, single_zero_inner_single_zero,
    pseudolikCumulant_def]

/-- For `η ∈ pseudolikDomain ν s`, `pseudolikMeasure ν s η` is a probability measure. -/
theorem isProbabilityMeasure_pseudolikMeasure {ν : Measure 𝒴} {s : 𝒴 → ℝ} (hs : Measurable s)
    {η : ℝ} (hη : η ∈ pseudolikDomain ν s) : IsProbabilityMeasure (pseudolikMeasure ν s η) :=
  isProbabilityMeasure_expFamilyMeasure (measurable_pseudolikCanonicalStat_iff.mpr hs) hη

end PseudolikPrimitives

/-! ### 2. Cumulant regularity, second-derivative positivity, and inner-product chain rules -/

section CumulantCalculus
variable {𝒴 : Type*} [MeasurableSpace 𝒴]

/-- Equivalence of openness between the embedded 1D parameter space `expFamilyDomain` and
`pseudolikDomain`. -/
theorem isOpen_expFamilyDomain_pseudolikCanonicalStat_iff (ν : Measure 𝒴) (s : 𝒴 → ℝ) :
    IsOpen (expFamilyDomain ν (pseudolikCanonicalStat s)) ↔ IsOpen (pseudolikDomain ν s) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hpre : pseudolikDomain ν s =
        toEucOneCLM ⁻¹' expFamilyDomain ν (pseudolikCanonicalStat s) := by
      ext η; simp [toEucOneCLM_apply, pseudolikDomain_def]
    rw [hpre]
    exact h.preimage toEucOneCLM.continuous
  · have hpre : expFamilyDomain ν (pseudolikCanonicalStat s) =
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) ⁻¹' pseudolikDomain ν s := by
      ext v
      simp only [Set.mem_preimage, pseudolikDomain_def, Set.mem_ofPred_eq,
        EuclideanSpace.coe_proj, ofEucOne_toEucOne]
    rw [hpre]
    exact h.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous

/-- Equivalence of identifiability between `expFamilyMeasure` along `pseudolikCanonicalStat s`
and `pseudolikMeasure ν s`. -/
theorem injOn_expFamilyMeasure_pseudolikCanonicalStat_iff (ν : Measure 𝒴) (s : 𝒴 → ℝ) :
    Set.InjOn (expFamilyMeasure ν (pseudolikCanonicalStat s))
        (expFamilyDomain ν (pseudolikCanonicalStat s)) ↔
      Set.InjOn (pseudolikMeasure ν s) (pseudolikDomain ν s) := by
  refine ⟨fun hinj η₁ hη₁ η₂ hη₂ hq ↦ ?_, fun hinj v₁ hv₁ v₂ hv₂ hq ↦ ?_⟩
  · have heq := hinj hη₁ hη₂ hq
    simpa [EuclideanSpace.single] using congrFun (congrArg WithLp.ofLp heq) 0
  · have hv₁' : v₁ 0 ∈ pseudolikDomain ν s := by
      simpa [pseudolikDomain_def, ofEucOne_toEucOne] using hv₁
    have hv₂' : v₂ 0 ∈ pseudolikDomain ν s := by
      simpa [pseudolikDomain_def, ofEucOne_toEucOne] using hv₂
    have hq' : pseudolikMeasure ν s (v₁ 0) = pseudolikMeasure ν s (v₂ 0) := by
      simpa [pseudolikMeasure_def, ofEucOne_toEucOne] using hq
    have h0 := hinj hv₁' hv₂' hq'
    rw [← ofEucOne_toEucOne v₁, ← ofEucOne_toEucOne v₂, h0]

/-- Convexity of `pseudolikCumulant ν s` on `pseudolikDomain ν s` for measurable `s`. -/
theorem convexOn_pseudolikCumulant {ν : Measure 𝒴} {s : 𝒴 → ℝ} (hs : Measurable s) :
    ConvexOn ℝ (pseudolikDomain ν s) (pseudolikCumulant ν s) := by
  have hs' := measurable_pseudolikCanonicalStat_iff.mpr hs
  have hconv : ConvexOn ℝ (expFamilyDomain ν (pseudolikCanonicalStat s))
      (expFamilyCumulant ν (pseudolikCanonicalStat s)) := by
    rw [expFamilyDomain_eq_cumulantDomain hs', expFamilyCumulant_eq_mvCgf hs']
    exact convexOn_mvCgf (ν.map (pseudolikCanonicalStat s))
  refine ⟨?_, fun η₁ hη₁ η₂ hη₂ a b ha hb hab ↦ ?_⟩
  · have hpre : pseudolikDomain ν s =
        toEucOneCLM ⁻¹' expFamilyDomain ν (pseudolikCanonicalStat s) := by
      ext η; simp [toEucOneCLM_apply, pseudolikDomain_def]
    rw [hpre]
    exact hconv.1.linear_preimage toEucOneCLM.toLinearMap
  · have h := hconv.2 hη₁ hη₂ ha hb hab
    have hlin : a • EuclideanSpace.single (0 : Fin 1) η₁ +
        b • EuclideanSpace.single (0 : Fin 1) η₂ =
        EuclideanSpace.single (0 : Fin 1) (a * η₁ + b * η₂) := by
      ext i; rw [Fin.fin_one_eq_zero i]; simp [EuclideanSpace.single]
    simpa [pseudolikCumulant_def, smul_eq_mul, hlin] using h

/-- Smoothness (`ContDiffOn ℝ ⊤`) of `pseudolikCumulant ν s` on open identifiable
`pseudolikDomain ν s`. -/
theorem contDiffOn_pseudolikCumulant {ν : Measure 𝒴} {s : 𝒴 → ℝ} (hs : Measurable s)
    (hℰ_open : IsOpen (pseudolikDomain ν s))
    (hQ_inj : Set.InjOn (pseudolikMeasure ν s) (pseudolikDomain ν s)) :
    ContDiffOn ℝ (⊤ : WithTop ℕ∞) (pseudolikCumulant ν s) (pseudolikDomain ν s) := by
  have hℰ' := (isOpen_expFamilyDomain_pseudolikCanonicalStat_iff ν s).mpr hℰ_open
  have hQ' := (injOn_expFamilyMeasure_pseudolikCanonicalStat_iff ν s).mpr hQ_inj
  have hcd := (contDiffOn_and_posDef_expFamilyCumulant
    (measurable_pseudolikCanonicalStat_iff.mpr hs) hℰ' hQ').1
  have hfn : pseudolikCumulant ν s =
      expFamilyCumulant ν (pseudolikCanonicalStat s) ∘ toEucOneCLM :=
    funext fun η ↦ by simp [pseudolikCumulant_def, toEucOneCLM_apply]
  rw [hfn]
  exact hcd.comp toEucOneCLM.contDiff.contDiffOn fun η hη ↦ by simpa [toEucOneCLM_apply] using hη

/-- Measurability of `pseudolikCumulant ν s` when `pseudolikDomain ν s` is open and `s` is
measurable. -/
theorem measurable_pseudolikCumulant {ν : Measure 𝒴} {s : 𝒴 → ℝ} (hs : Measurable s)
    (hℰ_open : IsOpen (pseudolikDomain ν s)) :
    Measurable (pseudolikCumulant ν s) := by
  classical
  have hs' := measurable_pseudolikCanonicalStat_iff.mpr hs
  have hℰ' := (isOpen_expFamilyDomain_pseudolikCanonicalStat_iff ν s).mpr hℰ_open
  have hint_eq : interior (cumulantDomain (ν.map (pseudolikCanonicalStat s))) =
      expFamilyDomain ν (pseudolikCanonicalStat s) := by
    rw [← expFamilyDomain_eq_cumulantDomain hs', hℰ'.interior_eq]
  have hK_cd : ContDiffOn ℝ (⊤ : WithTop ℕ∞)
      (expFamilyCumulant ν (pseudolikCanonicalStat s))
      (expFamilyDomain ν (pseudolikCanonicalStat s)) := by
    rw [expFamilyCumulant_eq_mvCgf hs', ← hint_eq]
    exact contDiffOn_mvCgf_interior (ν.map (pseudolikCanonicalStat s))
  have hκ_contOn : ContinuousOn (pseudolikCumulant ν s) (pseudolikDomain ν s) := by
    have hfn : pseudolikCumulant ν s =
        expFamilyCumulant ν (pseudolikCanonicalStat s) ∘ toEucOneCLM :=
      funext fun η ↦ by simp [pseudolikCumulant_def, toEucOneCLM_apply]
    rw [hfn]
    exact hK_cd.continuousOn.comp toEucOneCLM.continuous.continuousOn
      fun η hη ↦ by simpa [toEucOneCLM_apply] using hη
  have hκ_off : ∀ η ∉ pseudolikDomain ν s, pseudolikCumulant ν s η = 0 := fun η hη ↦ by
    rw [pseudolikCumulant_def, expFamilyCumulant_def]
    simp only [mem_pseudolikDomain_iff, not_and, not_not] at hη
    by_cases h0 : expFamilyPartition ν (pseudolikCanonicalStat s) (EuclideanSpace.single 0 η) = 0
    · simp [h0]
    · simp [hη h0]
  have hpw : pseudolikCumulant ν s =
      (pseudolikDomain ν s).piecewise (pseudolikCumulant ν s) (fun _ ↦ (0 : ℝ)) := by
    ext η; by_cases h : η ∈ pseudolikDomain ν s <;> simp [Set.piecewise, h, hκ_off]
  rw [hpw]
  exact hκ_contOn.measurable_piecewise continuousOn_const hℰ_open.measurableSet

/-- First derivative of `pseudolikCumulant ν s` on `pseudolikDomain ν s` equals the expectation
`∫ y, s y ∂(pseudolikMeasure ν s η)`. -/
theorem deriv_pseudolikCumulant_eq_integral {ν : Measure 𝒴} {s : 𝒴 → ℝ} (hs : Measurable s)
    (hℰ_open : IsOpen (pseudolikDomain ν s))
    (hQ_inj : Set.InjOn (pseudolikMeasure ν s) (pseudolikDomain ν s))
    {η : ℝ} (hη : η ∈ pseudolikDomain ν s) :
    deriv (pseudolikCumulant ν s) η = ∫ y, s y ∂(pseudolikMeasure ν s η) := by
  have hs' := measurable_pseudolikCanonicalStat_iff.mpr hs
  have hℰ' := (isOpen_expFamilyDomain_pseudolikCanonicalStat_iff ν s).mpr hℰ_open
  have hQ' := (injOn_expFamilyMeasure_pseudolikCanonicalStat_iff ν s).mpr hQ_inj
  obtain ⟨hK_cd, _, hK_pt⟩ := contDiffOn_and_posDef_expFamilyCumulant hs' hℰ' hQ'
  obtain ⟨hs_int, hgrad, _, _⟩ := hK_pt (EuclideanSpace.single 0 η) hη
  have hK_diff : DifferentiableAt ℝ (expFamilyCumulant ν (pseudolikCanonicalStat s))
      (toEucOneCLM η) := by
    rw [toEucOneCLM_apply]
    exact (hK_cd.contDiffAt (hℰ'.mem_nhds hη)).differentiableAt (by simp)
  have hfn : pseudolikCumulant ν s =
      expFamilyCumulant ν (pseudolikCanonicalStat s) ∘ toEucOneCLM :=
    funext fun t ↦ by simp [pseudolikCumulant_def, toEucOneCLM_apply]
  have hcomp : HasFDerivAt (pseudolikCumulant ν s)
      ((fderiv ℝ (expFamilyCumulant ν (pseudolikCanonicalStat s))
        (EuclideanSpace.single 0 η)).comp toEucOneCLM) η := by
    rw [hfn, ← toEucOneCLM_apply]
    exact hK_diff.hasFDerivAt.comp η toEucOneCLM.hasFDerivAt
  have hderiv : HasDerivAt (pseudolikCumulant ν s)
      (TauCeti.coordinateDeriv [0] (expFamilyCumulant ν (pseudolikCanonicalStat s))
        (EuclideanSpace.single 0 η)) η := by
    rw [hasDerivAt_iff_hasFDerivAt]
    refine hcomp.congr_fderiv ?_
    ext
    simp [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil, toEucOneCLM_apply]
  rw [hderiv.deriv]
  have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hgrad
  rw [coordGradient_apply] at hcoord
  rw [hcoord]
  have hproj := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).integral_comp_comm hs_int).symm
  simpa only [EuclideanSpace.coe_proj, Function.eval, pseudolikCanonicalStat_apply,
    pseudolikMeasure_def] using hproj

/-- Strict positivity `0 < deriv (deriv (pseudolikCumulant ν s)) η` on an open identifiable
1D natural parameter domain `pseudolikDomain ν s`. -/
theorem deriv_two_pseudolikCumulant_pos {ν : Measure 𝒴} {s : 𝒴 → ℝ} (hs : Measurable s)
    (hℰ_open : IsOpen (pseudolikDomain ν s))
    (hQ_inj : Set.InjOn (pseudolikMeasure ν s) (pseudolikDomain ν s))
    {η : ℝ} (hη : η ∈ pseudolikDomain ν s) :
    0 < deriv (deriv (pseudolikCumulant ν s)) η := by
  have hs' := measurable_pseudolikCanonicalStat_iff.mpr hs
  have hℰ' := (isOpen_expFamilyDomain_pseudolikCanonicalStat_iff ν s).mpr hℰ_open
  have hQ' := (injOn_expFamilyMeasure_pseudolikCanonicalStat_iff ν s).mpr hQ_inj
  obtain ⟨hK_cd, _, hK_pt⟩ := contDiffOn_and_posDef_expFamilyCumulant hs' hℰ' hQ'
  set K := expFamilyCumulant ν (pseudolikCanonicalStat s)
  have hpd := (hK_pt (EuclideanSpace.single 0 η) hη).2.2.2
  have hfn : pseudolikCumulant ν s = K ∘ toEucOneCLM :=
    funext fun u ↦ by simp [K, pseudolikCumulant_def, toEucOneCLM_apply]
  have hhev : deriv (pseudolikCumulant ν s) =ᶠ[𝓝 η]
      fun t ↦ TauCeti.coordinateDeriv [0] K (toEucOneCLM t) := by
    filter_upwards [hℰ_open.mem_nhds hη] with t ht
    have hK_diff : DifferentiableAt ℝ K (toEucOneCLM t) := by
      rw [toEucOneCLM_apply]
      exact (hK_cd.contDiffAt (hℰ'.mem_nhds ht)).differentiableAt (by simp)
    have hcomp := hK_diff.hasFDerivAt.comp t toEucOneCLM.hasFDerivAt
    have hderiv : HasDerivAt (pseudolikCumulant ν s)
        (TauCeti.coordinateDeriv [0] K (toEucOneCLM t)) t := by
      rw [hfn, hasDerivAt_iff_hasFDerivAt]
      refine hcomp.congr_fderiv ?_
      ext
      simp [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil, toEucOneCLM_apply]
    exact hderiv.deriv
  have hK1_diff : DifferentiableAt ℝ (TauCeti.coordinateDeriv [0] K) (toEucOneCLM η) := by
    have hfnK : TauCeti.coordinateDeriv [0] K =
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single (0 : Fin 1) 1)) ∘ fderiv ℝ K := by
      ext v; rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]; rfl
    have hK2 : ContDiffAt ℝ 2 K (toEucOneCLM η) :=
      (hK_cd.contDiffAt (hℰ'.mem_nhds (by simpa [toEucOneCLM_apply] using hη))).of_le le_top
    have hf2 : DifferentiableAt ℝ (fderiv ℝ K) (toEucOneCLM η) :=
      (hK2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    rw [hfnK]
    exact (ContinuousLinearMap.apply ℝ ℝ _).differentiableAt.comp _ hf2
  have hcomp2 := hK1_diff.hasFDerivAt.comp η toEucOneCLM.hasFDerivAt
  have hderiv2 : HasDerivAt (fun t ↦ TauCeti.coordinateDeriv [0] K (toEucOneCLM t))
      (coordHessian K (EuclideanSpace.single 0 η) 0 0) η := by
    rw [hasDerivAt_iff_hasFDerivAt]
    refine hcomp2.congr_fderiv ?_
    ext
    simp [toEucOneCLM_apply, coordHessian_apply, TauCeti.coordinateDeriv_cons]
  rw [hhev.deriv_eq, hderiv2.deriv]
  have h00 := hpd.dotProduct_mulVec_pos (x := Pi.single (0 : Fin 1) (1 : ℝ)) (fun h0 ↦ by
    have h1 := congr_fun h0 0
    simp at h1)
  simpa [dotProduct, Matrix.mulVec] using h00

private lemma innerRight_eq_coe {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) :
    (fun η : EuclideanSpace ℝ (Fin D) ↦ ⟪η, x⟫_ℝ) = ⇑(innerSL ℝ x) :=
  funext fun η ↦ by rw [innerSL_apply_apply, real_inner_comm]

private lemma continuous_inner_right {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) :
    Continuous (fun η : EuclideanSpace ℝ (Fin D) ↦ ⟪η, x⟫_ℝ) := by
  rw [innerRight_eq_coe]; exact (innerSL ℝ x).continuous

private lemma hasFDerivAt_inner_right {D : ℕ} (x θ : EuclideanSpace ℝ (Fin D)) :
    HasFDerivAt (fun η : EuclideanSpace ℝ (Fin D) ↦ ⟪η, x⟫_ℝ) (innerSL ℝ x) θ := by
  rw [innerRight_eq_coe]; exact (innerSL ℝ x).hasFDerivAt

/-- First coordinate derivative of `θ ↦ φ ⟪θ, x⟫_ℝ` equals `deriv φ ⟪θ, x⟫_ℝ * x r`. -/
theorem coordinateDeriv_one_comp_inner {D : ℕ} {φ : ℝ → ℝ} {x θ : EuclideanSpace ℝ (Fin D)}
    (hφ : DifferentiableAt ℝ φ ⟪θ, x⟫_ℝ) (r : Fin D) :
    TauCeti.coordinateDeriv [r] (fun η ↦ φ ⟪η, x⟫_ℝ) θ = deriv φ ⟪θ, x⟫_ℝ * x r := by
  have hcomp : HasFDerivAt (fun η ↦ φ ⟪η, x⟫_ℝ) (deriv φ ⟪θ, x⟫_ℝ • innerSL ℝ x) θ :=
    hφ.hasDerivAt.comp_hasFDerivAt θ (hasFDerivAt_inner_right x θ)
  rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil, hcomp.fderiv]
  simp [innerSL_apply_apply, EuclideanSpace.inner_single_right]

/-- Second coordinate derivative of `θ ↦ φ ⟪θ, x⟫_ℝ` on an open set `U` equals
`deriv (deriv φ) ⟪θ, x⟫_ℝ * x r * x t`. -/
theorem coordinateDeriv_two_comp_inner {D : ℕ} {U : Set ℝ} (hU : IsOpen U) {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 φ U) {x θ : EuclideanSpace ℝ (Fin D)} (hmem : ⟪θ, x⟫_ℝ ∈ U)
    (r t : Fin D) :
    TauCeti.coordinateDeriv [r, t] (fun η ↦ φ ⟪η, x⟫_ℝ) θ =
      deriv (deriv φ) ⟪θ, x⟫_ℝ * x r * x t := by
  have hnhds : {η : EuclideanSpace ℝ (Fin D) | ⟪η, x⟫_ℝ ∈ U} ∈ 𝓝 θ :=
    (continuous_inner_right x).continuousAt.preimage_mem_nhds (hU.mem_nhds hmem)
  have hev : TauCeti.coordinateDeriv [t] (fun η ↦ φ ⟪η, x⟫_ℝ) =ᶠ[𝓝 θ]
      fun η ↦ deriv φ ⟪η, x⟫_ℝ * x t :=
    Eventually.mono hnhds fun η hη ↦ coordinateDeriv_one_comp_inner
      ((hφ.contDiffAt (hU.mem_nhds hη)).differentiableAt (by norm_num)) t
  have hd2 : DifferentiableAt ℝ (deriv φ) ⟪θ, x⟫_ℝ :=
    ((hφ.contDiffAt (hU.mem_nhds hmem)).derivWithin
      (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero
  have h1 : HasFDerivAt (fun η ↦ deriv φ ⟪η, x⟫_ℝ)
      (deriv (deriv φ) ⟪θ, x⟫_ℝ • innerSL ℝ x) θ :=
    HasDerivAt.comp_hasFDerivAt (h₂ := deriv φ) θ hd2.hasDerivAt (hasFDerivAt_inner_right x θ)
  have hcomp : HasFDerivAt (fun η ↦ deriv φ ⟪η, x⟫_ℝ * x t)
      ((deriv (deriv φ) ⟪θ, x⟫_ℝ * x t) • innerSL ℝ x) θ :=
    (h1.mul_const (x t)).congr_fderiv (by ext v; simp [smul_apply, smul_eq_mul]; ring)
  rw [TauCeti.coordinateDeriv_cons, hev.fderiv_eq, hcomp.fderiv]
  simp [innerSL_apply_apply, EuclideanSpace.inner_single_right, mul_left_comm, mul_comm]

/-- Third coordinate derivative of `θ ↦ φ ⟪θ, x⟫_ℝ` on an open set `U` equals
`deriv (deriv (deriv φ)) ⟪θ, x⟫_ℝ * x r * x t * x u`. -/
theorem coordinateDeriv_three_comp_inner {D : ℕ} {U : Set ℝ} (hU : IsOpen U) {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 3 φ U) {x θ : EuclideanSpace ℝ (Fin D)} (hmem : ⟪θ, x⟫_ℝ ∈ U)
    (r t u : Fin D) :
    TauCeti.coordinateDeriv [r, t, u] (fun η ↦ φ ⟪η, x⟫_ℝ) θ =
      deriv (deriv (deriv φ)) ⟪θ, x⟫_ℝ * x r * x t * x u := by
  have hnhds : {η : EuclideanSpace ℝ (Fin D) | ⟪η, x⟫_ℝ ∈ U} ∈ 𝓝 θ :=
    (continuous_inner_right x).continuousAt.preimage_mem_nhds (hU.mem_nhds hmem)
  have hev : TauCeti.coordinateDeriv [t, u] (fun η ↦ φ ⟪η, x⟫_ℝ) =ᶠ[𝓝 θ]
      fun η ↦ deriv (deriv φ) ⟪η, x⟫_ℝ * x t * x u :=
    Eventually.mono hnhds fun η hη ↦
      coordinateDeriv_two_comp_inner hU (hφ.of_le (by norm_num)) hη t u
  have hd3 : DifferentiableAt ℝ (deriv (deriv φ)) ⟪θ, x⟫_ℝ :=
    (((hφ.contDiffAt (hU.mem_nhds hmem)).derivWithin (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)
      ).derivWithin (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero
  have h1 : HasFDerivAt (fun η ↦ deriv (deriv φ) ⟪η, x⟫_ℝ)
      (deriv (deriv (deriv φ)) ⟪θ, x⟫_ℝ • innerSL ℝ x) θ :=
    HasDerivAt.comp_hasFDerivAt (h₂ := deriv (deriv φ)) θ hd3.hasDerivAt
      (hasFDerivAt_inner_right x θ)
  have hcomp : HasFDerivAt (fun η ↦ deriv (deriv φ) ⟪η, x⟫_ℝ * x t * x u)
      ((deriv (deriv (deriv φ)) ⟪θ, x⟫_ℝ * (x t * x u)) • innerSL ℝ x) θ :=
    ((h1.mul_const (x t)).mul_const (x u)).congr_fderiv
      (by ext v; simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]; ring)
  rw [TauCeti.coordinateDeriv_cons, hev.fderiv_eq, hcomp.fderiv]
  simp only [innerSL_apply_apply, EuclideanSpace.inner_single_right, smul_apply, smul_eq_mul,
    conj_trivial]
  ring

end CumulantCalculus

/-! ### 3. Rockafellar countable-dense almost sure convergence helper -/

section ConvexDenseConvergence

/-- If a random sequence `f_n` of convex functions on an open convex set `Θ ⊆ ℝ^D` converges
almost surely at every fixed `θ ∈ Θ` to `f θ`, then almost surely `f_n(·, ω)` converges to `f`
simultaneously at all `θ ∈ Θ`. -/
theorem ae_forall_tendsto_of_convexOn_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {D : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin D))} (hΘ_open : IsOpen Θ)
    (hΘ_conv : Convex ℝ Θ) {f_n : ℕ → EuclideanSpace ℝ (Fin D) → Ω → ℝ}
    {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf_conv : ∀ n ω, ConvexOn ℝ Θ (fun θ ↦ f_n n θ ω))
    (hf_lim : ∀ θ ∈ Θ, ∀ᵐ ω ∂P, Tendsto (fun n ↦ f_n n θ ω) atTop (𝓝 (f θ))) :
    ∀ᵐ ω ∂P, ∀ θ ∈ Θ, Tendsto (fun n ↦ f_n n θ ω) atTop (𝓝 (f θ)) := by
  have hf_convex : ConvexOn ℝ Θ f := by
    refine ⟨hΘ_conv, fun θ₁ hθ₁ θ₂ hθ₂ a b ha hb hab ↦ ?_⟩
    set θ₃ : EuclideanSpace ℝ (Fin D) := a • θ₁ + b • θ₂
    have hev : ∀ᵐ ω ∂P, Tendsto (fun n ↦ f_n n θ₁ ω) atTop (𝓝 (f θ₁)) ∧
        Tendsto (fun n ↦ f_n n θ₂ ω) atTop (𝓝 (f θ₂)) ∧
        Tendsto (fun n ↦ f_n n θ₃ ω) atTop (𝓝 (f θ₃)) :=
      (hf_lim θ₁ hθ₁).and ((hf_lim θ₂ hθ₂).and (hf_lim θ₃ (hΘ_conv hθ₁ hθ₂ ha hb hab)))
    obtain ⟨ω, h₁, h₂, h₃⟩ := hev.exists
    have hrhs : Tendsto (fun n ↦ a * f_n n θ₁ ω + b * f_n n θ₂ ω)
        atTop (𝓝 (a * f θ₁ + b * f θ₂)) := (h₁.const_mul a).add (h₂.const_mul b)
    exact le_of_tendsto_of_tendsto h₃ hrhs (Eventually.of_forall fun n ↦ by
      simpa only [smul_eq_mul] using (hf_conv n ω).2 hθ₁ hθ₂ ha hb hab)
  have hf_cont : ContinuousOn f Θ := hf_convex.continuousOn hΘ_open
  obtain ⟨C, hC_count, hC_sub, hC_dense⟩ := TopologicalSpace.exists_countable_dense_subset Θ
  have hC_ae : ∀ᵐ ω ∂P, ∀ θ ∈ C, Tendsto (fun n ↦ f_n n θ ω) atTop (𝓝 (f θ)) :=
    (ae_ball_iff hC_count).mpr fun θ hθ ↦ hf_lim θ (hC_sub hθ)
  filter_upwards [hC_ae] with ω hωC θ hθ
  obtain ⟨g, _, _, hpt, _, huniq⟩ :=
    ConvexOn.tendsto_of_tendsto_dense hΘ_open hC_sub hC_dense (fun n ↦ hf_conv n ω) hωC
  rw [huniq f hf_cont (fun _ _ ↦ rfl) θ hθ]
  exact hpt θ hθ

end ConvexDenseConvergence

/-! ### 4. Pseudolikelihood empirical/population losses and `theorem:pseudolik` -/

section PseudolikTheorem
variable {𝒴 : Type*} [MeasurableSpace 𝒴] {D : ℕ}

/-- Normalized empirical negative log-pseudolikelihood
`f_n(θ, ω) = -n⁻¹ ∑_{i=0}^{n-1} log q(Y_i(ω) | ⟪θ, X_i(ω)⟫_ℝ)` for explicit covariates `X`. -/
def pseudolikSeqEmpiricalLoss {Ω : Type*} (ν : Measure 𝒴) (s : 𝒴 → ℝ)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin D)) (Y : ℕ → Ω → 𝒴) (n : ℕ)
    (θ : EuclideanSpace ℝ (Fin D)) (ω : Ω) : ℝ :=
  -(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Real.log (pseudolikDensity ν s ⟪θ, X i ω⟫_ℝ (Y i ω))

theorem pseudolikSeqEmpiricalLoss_def {Ω : Type*} (ν : Measure 𝒴) (s : 𝒴 → ℝ)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin D)) (Y : ℕ → Ω → 𝒴) (n : ℕ)
    (θ : EuclideanSpace ℝ (Fin D)) (ω : Ω) :
    pseudolikSeqEmpiricalLoss ν s X Y n θ ω =
      -(n : ℝ)⁻¹ *
        ∑ i ∈ Finset.range n, Real.log (pseudolikDensity ν s ⟪θ, X i ω⟫_ℝ (Y i ω)) := by rfl

@[simp, grind =] theorem pseudolikSeqEmpiricalLoss_apply {Ω : Type*} (ν : Measure 𝒴) (s : 𝒴 → ℝ)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin D)) (Y : ℕ → Ω → 𝒴) (n : ℕ)
    (θ : EuclideanSpace ℝ (Fin D)) (ω : Ω) :
    pseudolikSeqEmpiricalLoss ν s X Y n θ ω =
      -(n : ℝ)⁻¹ *
        ∑ i ∈ Finset.range n, Real.log (pseudolikDensity ν s ⟪θ, X i ω⟫_ℝ (Y i ω)) := by rfl

/-- Normalization convention: `pseudolikSeqEmpiricalLoss` vanishes at sample size `n = 0`. -/
theorem pseudolikSeqEmpiricalLoss_zero {Ω : Type*} (ν : Measure 𝒴) (s : 𝒴 → ℝ)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin D)) (Y : ℕ → Ω → 𝒴)
    (θ : EuclideanSpace ℝ (Fin D)) (ω : Ω) :
    pseudolikSeqEmpiricalLoss ν s X Y 0 θ ω = 0 := by
  simp [pseudolikSeqEmpiricalLoss]

/-- Exact cumulant-minus-linear expansion of `pseudolikSeqEmpiricalLoss`. -/
theorem pseudolikSeqEmpiricalLoss_eq_sub {Ω : Type*} (ν : Measure 𝒴) (s : 𝒴 → ℝ)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin D)) (Y : ℕ → Ω → 𝒴) (n : ℕ)
    (θ : EuclideanSpace ℝ (Fin D)) (ω : Ω) :
    pseudolikSeqEmpiricalLoss ν s X Y n θ ω =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        (pseudolikCumulant ν s ⟪θ, X i ω⟫_ℝ - s (Y i ω) * ⟪θ, X i ω⟫_ℝ) := by
  simp only [pseudolikSeqEmpiricalLoss_apply, log_pseudolikDensity]
  rw [neg_mul, ← mul_neg, ← Finset.sum_neg_distrib]
  refine congrArg ((n : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [neg_sub, mul_comm]

/-- Population negative log-pseudolikelihood `f(θ) = -∫ log q(Y₀(ω) | ⟪θ, X₀(ω)⟫_ℝ) dP(ω)`. -/
def pseudolikSeqPopulationLoss {Ω : Type*} [MeasurableSpace Ω] (ν : Measure 𝒴) (s : 𝒴 → ℝ)
    (P : Measure Ω) (X₀ : Ω → EuclideanSpace ℝ (Fin D)) (Y₀ : Ω → 𝒴)
    (θ : EuclideanSpace ℝ (Fin D)) : ℝ :=
  -∫ ω, Real.log (pseudolikDensity ν s ⟪θ, X₀ ω⟫_ℝ (Y₀ ω)) ∂P

theorem pseudolikSeqPopulationLoss_def {Ω : Type*} [MeasurableSpace Ω] (ν : Measure 𝒴) (s : 𝒴 → ℝ)
    (P : Measure Ω) (X₀ : Ω → EuclideanSpace ℝ (Fin D)) (Y₀ : Ω → 𝒴)
    (θ : EuclideanSpace ℝ (Fin D)) :
    pseudolikSeqPopulationLoss ν s P X₀ Y₀ θ =
      -∫ ω, Real.log (pseudolikDensity ν s ⟪θ, X₀ ω⟫_ℝ (Y₀ ω)) ∂P := by rfl

@[simp, grind =] theorem pseudolikSeqPopulationLoss_apply {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure 𝒴) (s : 𝒴 → ℝ) (P : Measure Ω) (X₀ : Ω → EuclideanSpace ℝ (Fin D))
    (Y₀ : Ω → 𝒴) (θ : EuclideanSpace ℝ (Fin D)) :
    pseudolikSeqPopulationLoss ν s P X₀ Y₀ θ =
      -∫ ω, Real.log (pseudolikDensity ν s ⟪θ, X₀ ω⟫_ℝ (Y₀ ω)) ∂P := by rfl

/-- Under `IdentDistrib (X i, Y i) (X 0, Y 0)`, the population loss at index `i` coincides with
the population loss at index `0`. -/
theorem pseudolikSeqPopulationLoss_eq_of_identDistrib {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure 𝒴) {s : 𝒴 → ℝ} (hs : Measurable s) {P : Measure Ω}
    {X₀ Xᵢ : Ω → EuclideanSpace ℝ (Fin D)} {Y₀ Yᵢ : Ω → 𝒴}
    (hid : IdentDistrib (fun ω ↦ (Xᵢ ω, Yᵢ ω)) (fun ω ↦ (X₀ ω, Y₀ ω)) P P)
    (hℰ_open : IsOpen (pseudolikDomain ν s))
    (θ : EuclideanSpace ℝ (Fin D)) :
    pseudolikSeqPopulationLoss ν s P Xᵢ Yᵢ θ = pseudolikSeqPopulationLoss ν s P X₀ Y₀ θ := by
  have hκ_meas : Measurable (pseudolikCumulant ν s) := measurable_pseudolikCumulant hs hℰ_open
  let g : EuclideanSpace ℝ (Fin D) × 𝒴 → ℝ :=
    fun p ↦ Real.log (pseudolikDensity ν s ⟪θ, p.1⟫_ℝ p.2)
  have hg : Measurable g := by
    have heq : g = fun p ↦ ⟪θ, p.1⟫_ℝ * s p.2 - pseudolikCumulant ν s ⟪θ, p.1⟫_ℝ :=
      funext fun p ↦ log_pseudolikDensity ν s ⟪θ, p.1⟫_ℝ p.2
    rw [heq]
    have hinn : Measurable fun p : EuclideanSpace ℝ (Fin D) × 𝒴 ↦ ⟪θ, p.1⟫_ℝ :=
      (innerSL ℝ θ).continuous.measurable.comp measurable_fst
    exact (hinn.mul (hs.comp measurable_snd)).sub (hκ_meas.comp hinn)
  rw [pseudolikSeqPopulationLoss_apply, pseudolikSeqPopulationLoss_apply]
  congr 1
  exact (hid.comp hg).integral_eq

/-- Normalized empirical negative log-pseudolikelihood with covariate map `φ i (fun k ↦ Y k ω)`.
-/
def pseudolikEmpiricalLoss {Ω : Type*} (ν : Measure 𝒴) (s : 𝒴 → ℝ)
    (φ : ℕ → (ℕ → 𝒴) → EuclideanSpace ℝ (Fin D)) (Y : ℕ → Ω → 𝒴) (n : ℕ)
    (θ : EuclideanSpace ℝ (Fin D)) (ω : Ω) : ℝ :=
  pseudolikSeqEmpiricalLoss ν s (fun i ω' ↦ φ i (fun k ↦ Y k ω')) Y n θ ω

theorem pseudolikEmpiricalLoss_def {Ω : Type*} (ν : Measure 𝒴) (s : 𝒴 → ℝ)
    (φ : ℕ → (ℕ → 𝒴) → EuclideanSpace ℝ (Fin D)) (Y : ℕ → Ω → 𝒴) (n : ℕ)
    (θ : EuclideanSpace ℝ (Fin D)) (ω : Ω) :
    pseudolikEmpiricalLoss ν s φ Y n θ ω =
      pseudolikSeqEmpiricalLoss ν s (fun i ω' ↦ φ i (fun k ↦ Y k ω')) Y n θ ω := by rfl

@[simp, grind =] theorem pseudolikEmpiricalLoss_apply {Ω : Type*} (ν : Measure 𝒴) (s : 𝒴 → ℝ)
    (φ : ℕ → (ℕ → 𝒴) → EuclideanSpace ℝ (Fin D)) (Y : ℕ → Ω → 𝒴) (n : ℕ)
    (θ : EuclideanSpace ℝ (Fin D)) (ω : Ω) :
    pseudolikEmpiricalLoss ν s φ Y n θ ω =
      -(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        Real.log (pseudolikDensity ν s ⟪θ, φ i (fun k ↦ Y k ω)⟫_ℝ (Y i ω)) := by rfl

/-- Population negative log-pseudolikelihood with covariate map `φ 0 (fun k ↦ Y k ω)`. -/
def pseudolikPopulationLoss {Ω : Type*} [MeasurableSpace Ω] (ν : Measure 𝒴) (s : 𝒴 → ℝ)
    (φ : ℕ → (ℕ → 𝒴) → EuclideanSpace ℝ (Fin D)) (P : Measure Ω) (Y : ℕ → Ω → 𝒴)
    (θ : EuclideanSpace ℝ (Fin D)) : ℝ :=
  pseudolikSeqPopulationLoss ν s P (fun ω' ↦ φ 0 (fun k ↦ Y k ω')) (Y 0) θ

theorem pseudolikPopulationLoss_def {Ω : Type*} [MeasurableSpace Ω] (ν : Measure 𝒴) (s : 𝒴 → ℝ)
    (φ : ℕ → (ℕ → 𝒴) → EuclideanSpace ℝ (Fin D)) (P : Measure Ω) (Y : ℕ → Ω → 𝒴)
    (θ : EuclideanSpace ℝ (Fin D)) :
    pseudolikPopulationLoss ν s φ P Y θ =
      pseudolikSeqPopulationLoss ν s P (fun ω' ↦ φ 0 (fun k ↦ Y k ω')) (Y 0) θ := by rfl

@[simp, grind =] theorem pseudolikPopulationLoss_apply {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure 𝒴) (s : 𝒴 → ℝ) (φ : ℕ → (ℕ → 𝒴) → EuclideanSpace ℝ (Fin D)) (P : Measure Ω)
    (Y : ℕ → Ω → 𝒴) (θ : EuclideanSpace ℝ (Fin D)) :
    pseudolikPopulationLoss ν s φ P Y θ =
      -∫ ω, Real.log (pseudolikDensity ν s ⟪θ, φ 0 (fun k ↦ Y k ω)⟫_ℝ (Y 0 ω)) ∂P := by rfl

/-- Convexity of `θ ↦ pseudolikSeqEmpiricalLoss ν s X Y n θ ω` on `Θ`. -/
theorem convexOn_pseudolikSeqEmpiricalLoss {Ω : Type*} {ν : Measure 𝒴} {s : 𝒴 → ℝ}
    (hs : Measurable s) {X : ℕ → Ω → EuclideanSpace ℝ (Fin D)} {Y : ℕ → Ω → 𝒴}
    {𝒳 Θ : Set (EuclideanSpace ℝ (Fin D))} (hX_mem : ∀ i ω, X i ω ∈ 𝒳)
    (hΘ_conv : Convex ℝ Θ)
    (hΘ𝒳 : ∀ θ ∈ Θ, ∀ x ∈ 𝒳, ⟪θ, x⟫_ℝ ∈ pseudolikDomain ν s)
    (n : ℕ) (ω : Ω) :
    ConvexOn ℝ Θ (fun θ ↦ pseudolikSeqEmpiricalLoss ν s X Y n θ ω) := by
  have hκ_conv := convexOn_pseudolikCumulant (ν := ν) hs
  rw [show (fun θ ↦ pseudolikSeqEmpiricalLoss ν s X Y n θ ω) =
      fun θ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        (pseudolikCumulant ν s ⟪θ, X i ω⟫_ℝ - s (Y i ω) * ⟪θ, X i ω⟫_ℝ) from
      funext fun θ ↦ pseudolikSeqEmpiricalLoss_eq_sub ν s X Y n θ ω]
  have hterm : ∀ i, ConvexOn ℝ Θ
      (fun θ ↦ pseudolikCumulant ν s ⟪θ, X i ω⟫_ℝ - s (Y i ω) * ⟪θ, X i ω⟫_ℝ) := fun i ↦ by
    have hc₁ : ConvexOn ℝ Θ (fun θ ↦ pseudolikCumulant ν s ⟪θ, X i ω⟫_ℝ) :=
      ⟨hΘ_conv, fun θ₁ hθ₁ θ₂ hθ₂ a b ha hb hab ↦ by
        simpa only [smul_eq_mul, inner_add_left, inner_smul_left, RCLike.conj_to_real] using
          hκ_conv.2 (hΘ𝒳 θ₁ hθ₁ (X i ω) (hX_mem i ω))
            (hΘ𝒳 θ₂ hθ₂ (X i ω) (hX_mem i ω)) ha hb hab⟩
    have hlin : (fun θ : EuclideanSpace ℝ (Fin D) ↦ s (Y i ω) * ⟪θ, X i ω⟫_ℝ) =
        (s (Y i ω) • innerSL ℝ (X i ω)).toLinearMap := by ext θ; simp [real_inner_comm]
    exact hc₁.sub (hlin ▸ LinearMap.concaveOn _ hΘ_conv)
  have hfin : ∀ S : Finset ℕ, ConvexOn ℝ Θ (fun θ ↦ ∑ i ∈ S,
      (pseudolikCumulant ν s ⟪θ, X i ω⟫_ℝ - s (Y i ω) * ⟪θ, X i ω⟫_ℝ)) := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => simpa using convexOn_const (0 : ℝ) hΘ_conv
    | @insert i S hi ih =>
        rw [show (fun θ ↦ ∑ k ∈ insert i S,
              (pseudolikCumulant ν s ⟪θ, X k ω⟫_ℝ - s (Y k ω) * ⟪θ, X k ω⟫_ℝ)) =
            fun θ ↦ (pseudolikCumulant ν s ⟪θ, X i ω⟫_ℝ - s (Y i ω) * ⟪θ, X i ω⟫_ℝ) +
              ∑ k ∈ S, (pseudolikCumulant ν s ⟪θ, X k ω⟫_ℝ - s (Y k ω) * ⟪θ, X k ω⟫_ℝ) from
            funext fun _ ↦ Finset.sum_insert hi]
        exact (hterm i).add ih
  simpa only [Pi.smul_apply, smul_eq_mul] using
    (hfin (Finset.range n)).smul (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)

/-- Measurability and `C³` smoothness of `θ ↦ pseudolikSeqEmpiricalLoss ν s X Y n θ ω` on
`E ⊆ Θ`. -/
theorem measurable_and_contDiffOn_pseudolikSeqEmpiricalLoss {Ω : Type*} {ν : Measure 𝒴}
    {s : 𝒴 → ℝ} (hs : Measurable s) (hℰ_open : IsOpen (pseudolikDomain ν s))
    (hQ_inj : Set.InjOn (pseudolikMeasure ν s) (pseudolikDomain ν s))
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin D)} {Y : ℕ → Ω → 𝒴}
    {𝒳 Θ E : Set (EuclideanSpace ℝ (Fin D))} (hX_mem : ∀ i ω, X i ω ∈ 𝒳)
    (hΘ𝒳 : ∀ θ ∈ Θ, ∀ x ∈ 𝒳, ⟪θ, x⟫_ℝ ∈ pseudolikDomain ν s) (hE_sub : E ⊆ Θ)
    (n : ℕ) (ω : Ω) :
    Measurable (fun θ ↦ pseudolikSeqEmpiricalLoss ν s X Y n θ ω) ∧
      ContDiffOn ℝ 3 (fun θ ↦ pseudolikSeqEmpiricalLoss ν s X Y n θ ω) E := by
  rw [show (fun θ ↦ pseudolikSeqEmpiricalLoss ν s X Y n θ ω) =
      fun θ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        (pseudolikCumulant ν s ⟪θ, X i ω⟫_ℝ - s (Y i ω) * ⟪θ, X i ω⟫_ℝ) from
      funext fun θ ↦ pseudolikSeqEmpiricalLoss_eq_sub ν s X Y n θ ω]
  refine ⟨measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ ?_),
    contDiffOn_const.mul (ContDiffOn.sum fun i _ ↦ ?_)⟩
  · have hinn : Measurable fun θ : EuclideanSpace ℝ (Fin D) ↦ ⟪θ, X i ω⟫_ℝ :=
      (continuous_inner_right (X i ω)).measurable
    exact ((measurable_pseudolikCumulant hs hℰ_open).comp hinn).sub (measurable_const.mul hinn)
  · have hlin : ContDiffOn ℝ 3 (fun θ : EuclideanSpace ℝ (Fin D) ↦ ⟪θ, X i ω⟫_ℝ) E := by
      rw [innerRight_eq_coe]; exact (innerSL ℝ (X i ω)).contDiff.contDiffOn
    have hcomp : ContDiffOn ℝ 3 (fun θ ↦ pseudolikCumulant ν s ⟪θ, X i ω⟫_ℝ) E :=
      ((contDiffOn_pseudolikCumulant hs hℰ_open hQ_inj).of_le le_top).comp hlin
        fun θ hθ ↦ hΘ𝒳 θ (hE_sub hθ) (X i ω) (hX_mem i ω)
    exact hcomp.sub (contDiffOn_const.mul hlin)

private lemma coordinateDeriv_three_mul_inner (c : ℝ) (x θ : EuclideanSpace ℝ (Fin D))
    (r t u : Fin D) :
    TauCeti.coordinateDeriv [r, t, u] (fun η ↦ c * ⟪η, x⟫_ℝ) θ = 0 := by
  have h1 : TauCeti.coordinateDeriv [u] (fun η ↦ c * ⟪η, x⟫_ℝ) = fun _ ↦ c * x u := by
    ext η
    have hd : HasFDerivAt (fun ξ ↦ c * ⟪ξ, x⟫_ℝ) (c • innerSL ℝ x) η := by
      rw [show (fun ξ : EuclideanSpace ℝ (Fin D) ↦ c * ⟪ξ, x⟫_ℝ) = ⇑(c • innerSL ℝ x) from
        funext fun ξ ↦ by simp [innerSL_apply_apply, real_inner_comm]]
      exact (c • innerSL ℝ x).hasFDerivAt
    rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil, hd.fderiv]
    simp [innerSL_apply_apply, EuclideanSpace.inner_single_right]
  have h2 : TauCeti.coordinateDeriv [t, u] (fun η ↦ c * ⟪η, x⟫_ℝ) = fun _ ↦ (0 : ℝ) := by
    ext η; rw [TauCeti.coordinateDeriv_cons, h1, (hasFDerivAt_const (c * x u) η).fderiv]; rfl
  rw [TauCeti.coordinateDeriv_cons, h2, (hasFDerivAt_const (0 : ℝ) θ).fderiv]; rfl

/-- Third coordinate derivative of `pseudolikSeqEmpiricalLoss` on an open parameter domain `Θ`. -/
theorem coordinateDeriv_three_pseudolikSeqEmpiricalLoss {Ω : Type*} {ν : Measure 𝒴} {s : 𝒴 → ℝ}
    (hs : Measurable s) (hℰ_open : IsOpen (pseudolikDomain ν s))
    (hQ_inj : Set.InjOn (pseudolikMeasure ν s) (pseudolikDomain ν s))
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin D)} {Y : ℕ → Ω → 𝒴}
    {𝒳 Θ : Set (EuclideanSpace ℝ (Fin D))} (hX_mem : ∀ i ω, X i ω ∈ 𝒳)
    (hΘ_open : IsOpen Θ) (hΘ𝒳 : ∀ θ ∈ Θ, ∀ x ∈ 𝒳, ⟪θ, x⟫_ℝ ∈ pseudolikDomain ν s)
    (n : ℕ) (ω : Ω) {θ : EuclideanSpace ℝ (Fin D)} (hθ : θ ∈ Θ) (r t u : Fin D) :
    TauCeti.coordinateDeriv [r, t, u] (fun η ↦ pseudolikSeqEmpiricalLoss ν s X Y n η ω) θ =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        deriv (deriv (deriv (pseudolikCumulant ν s))) ⟪θ, X i ω⟫_ℝ *
          X i ω r * X i ω t * X i ω u := by
  have hκ_cd := (contDiffOn_pseudolikCumulant hs hℰ_open hQ_inj).of_le
    (le_top : (3 : WithTop ℕ∞) ≤ ⊤)
  let g₁ : ℕ → EuclideanSpace ℝ (Fin D) → ℝ := fun i η ↦ pseudolikCumulant ν s ⟪η, X i ω⟫_ℝ
  let g₂ : ℕ → EuclideanSpace ℝ (Fin D) → ℝ := fun i η ↦ s (Y i ω) * ⟪η, X i ω⟫_ℝ
  let g : ℕ → EuclideanSpace ℝ (Fin D) → ℝ := fun i ↦ g₁ i - g₂ i
  have hg₁_cd : ∀ i, ContDiffAt ℝ (3 : ℕ) (g₁ i) θ := fun i ↦ by
    have hlin : ContDiff ℝ 3 (fun η : EuclideanSpace ℝ (Fin D) ↦ ⟪η, X i ω⟫_ℝ) := by
      rw [innerRight_eq_coe]; exact (innerSL ℝ (X i ω)).contDiff
    exact (hκ_cd.comp hlin.contDiffOn fun η hη ↦ hΘ𝒳 η hη (X i ω) (hX_mem i ω)).contDiffAt
      (hΘ_open.mem_nhds hθ)
  have hg₂_cd : ∀ i, ContDiffAt ℝ (3 : ℕ) (g₂ i) θ := fun i ↦ by
    rw [show g₂ i = ⇑(s (Y i ω) • innerSL ℝ (X i ω)) from
      funext fun η ↦ by simp [g₂, innerSL_apply_apply, real_inner_comm]]
    exact (s (Y i ω) • innerSL ℝ (X i ω)).contDiff.contDiffAt
  have hg_cd : ∀ i, ContDiffAt ℝ (3 : ℕ) (g i) θ := fun i ↦ (hg₁_cd i).sub (hg₂_cd i)
  have hfn_cd : ContDiffAt ℝ 3 (fun η ↦ pseudolikSeqEmpiricalLoss ν s X Y n η ω) θ :=
    (measurable_and_contDiffOn_pseudolikSeqEmpiricalLoss hs hℰ_open hQ_inj hX_mem hΘ𝒳
      Subset.rfl n ω).2.contDiffAt (hΘ_open.mem_nhds hθ)
  have hfn_eq : (fun η ↦ pseudolikSeqEmpiricalLoss ν s X Y n η ω) =
      fun η ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, g i η :=
    funext fun η ↦ by simpa [smul_eq_mul, g, g₁, g₂] using
      pseudolikSeqEmpiricalLoss_eq_sub ν s X Y n η ω
  rw [ContDiff.coordinateDeriv_eq_iteratedFDeriv_of_contDiffAt [r, t, u] hfn_cd]
  dsimp only [List.length_cons, List.length_nil]
  rw [hfn_eq, iteratedFDeriv_const_smul_apply' (ContDiffAt.sum fun i _ ↦ hg_cd i),
    iteratedFDeriv_fun_sum_apply fun i _ ↦ hg_cd i]
  simp only [smul_apply, sum_apply, smul_eq_mul]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcd₁ : TauCeti.coordinateDeriv [r, t, u] (g₁ i) θ =
      iteratedFDeriv ℝ 3 (g₁ i) θ fun m ↦ EuclideanSpace.single ([r, t, u].get m) 1 := by
    simpa only [List.length_cons, List.length_nil] using
      ContDiff.coordinateDeriv_eq_iteratedFDeriv_of_contDiffAt [r, t, u] (hg₁_cd i)
  have hcd₂ : TauCeti.coordinateDeriv [r, t, u] (g₂ i) θ =
      iteratedFDeriv ℝ 3 (g₂ i) θ fun m ↦ EuclideanSpace.single ([r, t, u].get m) 1 := by
    simpa only [List.length_cons, List.length_nil] using
      ContDiff.coordinateDeriv_eq_iteratedFDeriv_of_contDiffAt [r, t, u] (hg₂_cd i)
  rw [show g i = g₁ i - g₂ i from rfl, iteratedFDeriv_sub_apply (hg₁_cd i) (hg₂_cd i), sub_apply,
    ← hcd₁, ← hcd₂, coordinateDeriv_three_mul_inner (s (Y i ω)) (X i ω) θ r t u, sub_zero]
  exact coordinateDeriv_three_comp_inner hℰ_open hκ_cd
    (hΘ𝒳 θ hθ (X i ω) (hX_mem i ω)) r t u

private def matrixEntryCLM {D : ℕ} (r t : Fin D) : Matrix (Fin D) (Fin D) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ⟨⟨fun A ↦ A r t, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

private lemma matrixEntryCLM_apply {D : ℕ} (r t : Fin D) (A : Matrix (Fin D) (Fin D) ℝ) :
    matrixEntryCLM r t A = A r t := rfl

private lemma integral_matrixEntry {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {D : ℕ}
    {M : Ω → Matrix (Fin D) (Fin D) ℝ} (hM : Integrable M P) (r t : Fin D) :
    (∫ ω, M ω ∂P) r t = ∫ ω, M ω r t ∂P := by
  change matrixEntryCLM r t (∫ ω, M ω ∂P) = ∫ ω, matrixEntryCLM r t (M ω) ∂P
  exact ((matrixEntryCLM r t).integral_comp_comm hM).symm

private lemma integrable_dotProduct_mulVec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D : ℕ} {M : Ω → Matrix (Fin D) (Fin D) ℝ} (hM : Integrable M P) (x : Fin D → ℝ) :
    Integrable (fun ω ↦ star x ⬝ᵥ (M ω *ᵥ x)) P := by
  let quad : Matrix (Fin D) (Fin D) ℝ →L[ℝ] ℝ :=
    ∑ r : Fin D, ∑ t : Fin D, (x r * x t) • matrixEntryCLM (D := D) r t
  have hq : ∀ A : Matrix (Fin D) (Fin D) ℝ, quad A = star x ⬝ᵥ (A *ᵥ x) := fun A ↦ by
    simp only [quad, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
      matrixEntryCLM_apply, dotProduct, star_trivial, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring
  exact (quad.integrable_comp hM).congr (Eventually.of_forall fun ω ↦ hq (M ω))

private lemma integral_dotProduct_mulVec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {D : ℕ}
    {M : Ω → Matrix (Fin D) (Fin D) ℝ} (hM : Integrable M P) (x : Fin D → ℝ) :
    star x ⬝ᵥ ((∫ ω, M ω ∂P) *ᵥ x) = ∫ ω, star x ⬝ᵥ (M ω *ᵥ x) ∂P := by
  have hM_rt : ∀ r t : Fin D, Integrable (fun ω ↦ M ω r t) P := fun r t ↦
    (matrixEntryCLM r t).integrable_comp hM
  have hint : ∀ r t : Fin D, Integrable (fun ω ↦ x r * (M ω r t * x t)) P := fun r t ↦
    ((hM_rt r t).mul_const (x t)).const_mul (x r)
  have hlhs : star x ⬝ᵥ ((∫ ω, M ω ∂P) *ᵥ x) =
      ∑ r : Fin D, ∑ t : Fin D, ∫ ω, x r * (M ω r t * x t) ∂P := by
    simp only [dotProduct, star_trivial, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    rw [integral_matrixEntry hM r t, ← integral_mul_const, ← integral_const_mul]
  have hrhs : ∫ ω, star x ⬝ᵥ (M ω *ᵥ x) ∂P =
      ∑ r : Fin D, ∑ t : Fin D, ∫ ω, x r * (M ω r t * x t) ∂P := by
    have heq : (fun ω ↦ star x ⬝ᵥ (M ω *ᵥ x)) =
        fun ω ↦ ∑ r : Fin D, ∑ t : Fin D, x r * (M ω r t * x t) := funext fun ω ↦ by
      simp [dotProduct, star_trivial, Matrix.mulVec, Finset.mul_sum]
    rw [heq, integral_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun t _ ↦ hint r t]
    exact Finset.sum_congr rfl fun r _ ↦ integral_finsetSum _ fun t _ ↦ hint r t
  exact hlhs.trans hrhs.symm

/-- **General pseudolikelihood theorem (`theorem:pseudolik`, sequence form)**: under
`condition:pseudolik` and conditions (1)–(4) of `theorem:pseudolik`, almost surely
`pseudolikSeqEmpiricalLoss` and `pseudolikSeqPopulationLoss` satisfy all hypotheses of
`altogether_of_convex` on `E ⊆ Θ`. -/
theorem pseudolikSeq_satisfies_altogether {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure 𝒴} {s : 𝒴 → ℝ} (hs : Measurable s)
    (hℰ_open : IsOpen (pseudolikDomain ν s))
    (hQ_inj : Set.InjOn (pseudolikMeasure ν s) (pseudolikDomain ν s))
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → EuclideanSpace ℝ (Fin D)}
    {Y : ℕ → Ω → 𝒴} {𝒳 Θ E : Set (EuclideanSpace ℝ (Fin D))} (hX_mem : ∀ i ω, X i ω ∈ 𝒳)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hΘ_open : IsOpen Θ) (hΘ_conv : Convex ℝ Θ)
    (hΘ𝒳 : ∀ θ ∈ Θ, ∀ x ∈ 𝒳, ⟪θ, x⟫_ℝ ∈ pseudolikDomain ν s)
    (hf_conv : ∀ θ ∈ Θ, ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ pseudolikSeqEmpiricalLoss ν s X Y n θ ω) atTop
        (𝓝 (pseudolikSeqPopulationLoss ν s P (X 0) (Y 0) θ)))
    {θ₀ : EuclideanSpace ℝ (Fin D)} (hθ₀_E : θ₀ ∈ E)
    (hgrad₀ : coordGradient (pseudolikSeqPopulationLoss ν s P (X 0) (Y 0)) θ₀ = 0)
    (hH_int : Integrable (fun ω ↦ Matrix.of fun r t ↦
      deriv (deriv (pseudolikCumulant ν s)) ⟪θ₀, X 0 ω⟫_ℝ * X 0 ω r * X 0 ω t) P)
    (hH₀ : coordHessian (pseudolikSeqPopulationLoss ν s P (X 0) (Y 0)) θ₀ =
      ∫ ω, Matrix.of (fun r t ↦
        deriv (deriv (pseudolikCumulant ν s)) ⟪θ₀, X 0 ω⟫_ℝ * X 0 ω r * X 0 ω t) ∂P)
    (hnondeg : ∀ a : EuclideanSpace ℝ (Fin D), (∀ᵐ ω ∂P, ⟪a, X 0 ω⟫_ℝ = 0) → a = 0)
    (hE_sub : E ⊆ Θ)
    (hf3 : ∀ᵐ ω ∂P, ∃ C : ℝ, ∀ n, ∀ θ ∈ E,
      frobeniusNormThree (fun η ↦ pseudolikSeqEmpiricalLoss ν s X Y n η ω) θ ≤ C) :
    let f_n := pseudolikSeqEmpiricalLoss ν s X Y
    let f := pseudolikSeqPopulationLoss ν s P (X 0) (Y 0)
    ∀ᵐ ω ∂P,
      (∀ i, pseudolikSeqPopulationLoss ν s P (X i) (Y i) = f) ∧
      (∀ n, Measurable (fun θ ↦ f_n n θ ω)) ∧
      (∀ n, ContDiffOn ℝ 3 (fun θ ↦ f_n n θ ω) E) ∧
      (∀ n, ConvexOn ℝ Θ (fun θ ↦ f_n n θ ω)) ∧
      (∀ θ ∈ Θ, Tendsto (fun n ↦ f_n n θ ω) atTop (𝓝 (f θ))) ∧
      coordGradient f θ₀ = 0 ∧
      (coordHessian f θ₀).PosDef ∧
      (∃ C : ℝ, ∀ n, ∀ θ ∈ E, frobeniusNormThree (fun η ↦ f_n n η ω) θ ≤ C) := by
  have hpop_eq : ∀ i, pseudolikSeqPopulationLoss ν s P (X i) (Y i) =
      pseudolikSeqPopulationLoss ν s P (X 0) (Y 0) := fun i ↦
    funext fun θ ↦ pseudolikSeqPopulationLoss_eq_of_identDistrib ν hs (hident i) hℰ_open θ
  have hconv_n : ∀ n ω, ConvexOn ℝ Θ (fun θ ↦ pseudolikSeqEmpiricalLoss ν s X Y n θ ω) :=
    fun n ω ↦ convexOn_pseudolikSeqEmpiricalLoss hs hX_mem hΘ_conv hΘ𝒳 n ω
  have hsimul := ae_forall_tendsto_of_convexOn_tendsto hΘ_open hΘ_conv hconv_n hf_conv
  have hH_pd : (coordHessian (pseudolikSeqPopulationLoss ν s P (X 0) (Y 0)) θ₀).PosDef := by
    let M : Ω → Matrix (Fin D) (Fin D) ℝ := fun ω ↦ Matrix.of fun r t ↦
      deriv (deriv (pseudolikCumulant ν s)) ⟪θ₀, X 0 ω⟫_ℝ * X 0 ω r * X 0 ω t
    have hH_int' : Integrable M P := hH_int
    have hM_symm : (∫ ω, M ω ∂P).IsSymm := by
      ext r t
      rw [Matrix.transpose_apply, integral_matrixEntry hH_int' t r,
        integral_matrixEntry hH_int' r t]
      exact integral_congr_ae (Eventually.of_forall fun ω ↦ by simp [M, mul_right_comm])
    rw [hH₀]
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr
      ⟨Matrix.isHermitian_iff_isSymm.mpr hM_symm, fun x hx ↦ ?_⟩
    set a : EuclideanSpace ℝ (Fin D) := WithLp.toLp 2 x
    have ha_ne : a ≠ 0 := fun ha0 ↦ hx (congrArg WithLp.ofLp ha0)
    have hquad_pt : ∀ ω, star x ⬝ᵥ (M ω *ᵥ x) =
        deriv (deriv (pseudolikCumulant ν s)) ⟪θ₀, X 0 ω⟫_ℝ * (⟪a, X 0 ω⟫_ℝ) ^ 2 := fun ω ↦ by
      simp only [M, dotProduct, star_trivial, Matrix.mulVec, Matrix.of_apply, PiLp.inner_apply,
        RCLike.inner_apply, conj_trivial, a, sq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring
    have hquad_int : star x ⬝ᵥ ((∫ ω, M ω ∂P) *ᵥ x) =
        ∫ ω, deriv (deriv (pseudolikCumulant ν s)) ⟪θ₀, X 0 ω⟫_ℝ * (⟪a, X 0 ω⟫_ℝ) ^ 2 ∂P := by
      rw [integral_dotProduct_mulVec hH_int' x]
      exact integral_congr_ae (Eventually.of_forall hquad_pt)
    have hintegr_int : Integrable
        (fun ω ↦ deriv (deriv (pseudolikCumulant ν s)) ⟪θ₀, X 0 ω⟫_ℝ * (⟪a, X 0 ω⟫_ℝ) ^ 2) P :=
      (show (fun ω ↦ deriv (deriv (pseudolikCumulant ν s)) ⟪θ₀, X 0 ω⟫_ℝ * (⟪a, X 0 ω⟫_ℝ) ^ 2) =
          fun ω ↦ star x ⬝ᵥ (M ω *ᵥ x) from funext fun ω ↦ (hquad_pt ω).symm) ▸
        integrable_dotProduct_mulVec hH_int' x
    have hk_pos : ∀ ω, 0 < deriv (deriv (pseudolikCumulant ν s)) ⟪θ₀, X 0 ω⟫_ℝ := fun ω ↦
      deriv_two_pseudolikCumulant_pos hs hℰ_open hQ_inj
        (hΘ𝒳 θ₀ (hE_sub hθ₀_E) (X 0 ω) (hX_mem 0 ω))
    have hnn : 0 ≤ᵐ[P]
        fun ω ↦ deriv (deriv (pseudolikCumulant ν s)) ⟪θ₀, X 0 ω⟫_ℝ * (⟪a, X 0 ω⟫_ℝ) ^ 2 :=
      Eventually.of_forall fun ω ↦ mul_nonneg (hk_pos ω).le (sq_nonneg _)
    rw [hquad_int]; by_contra hle
    have h0 : ∫ ω, deriv (deriv (pseudolikCumulant ν s)) ⟪θ₀, X 0 ω⟫_ℝ *
        (⟪a, X 0 ω⟫_ℝ) ^ 2 ∂P = 0 :=
      le_antisymm (not_lt.mp hle) (integral_nonneg_of_ae hnn)
    have hae_inner : ∀ᵐ ω ∂P, ⟪a, X 0 ω⟫_ℝ = 0 :=
      ((integral_eq_zero_iff_of_nonneg_ae hnn hintegr_int).mp h0).mono fun ω hω ↦
        sq_eq_zero_iff.mp ((mul_eq_zero.mp hω).resolve_left (hk_pos ω).ne')
    exact ha_ne (hnondeg a hae_inner)
  filter_upwards [hsimul, hf3] with ω hω_lim hω_f3
  exact ⟨hpop_eq,
    fun n ↦ (measurable_and_contDiffOn_pseudolikSeqEmpiricalLoss hs hℰ_open hQ_inj hX_mem hΘ𝒳
      hE_sub n ω).1,
    fun n ↦ (measurable_and_contDiffOn_pseudolikSeqEmpiricalLoss hs hℰ_open hQ_inj hX_mem hΘ𝒳
      hE_sub n ω).2,
    fun n ↦ hconv_n n ω, hω_lim, hgrad₀, hH_pd, hω_f3⟩

/-- **General pseudolikelihood theorem (`theorem:pseudolik`, covariate-map form)**:
specialization of `pseudolikSeq_satisfies_altogether` to `X i ω := φ i (fun k ↦ Y k ω)`. -/
theorem pseudolik_satisfies_altogether {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure 𝒴} {s : 𝒴 → ℝ} (hs : Measurable s)
    (hℰ_open : IsOpen (pseudolikDomain ν s))
    (hQ_inj : Set.InjOn (pseudolikMeasure ν s) (pseudolikDomain ν s))
    {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : ℕ → (ℕ → 𝒴) → EuclideanSpace ℝ (Fin D)} {Y : ℕ → Ω → 𝒴}
    {𝒳 Θ E : Set (EuclideanSpace ℝ (Fin D))}
    (hX_mem : ∀ i ω, φ i (fun k ↦ Y k ω) ∈ 𝒳)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (φ i (fun k ↦ Y k ω), Y i ω))
      (fun ω ↦ (φ 0 (fun k ↦ Y k ω), Y 0 ω)) P P)
    (hΘ_open : IsOpen Θ) (hΘ_conv : Convex ℝ Θ)
    (hΘ𝒳 : ∀ θ ∈ Θ, ∀ x ∈ 𝒳, ⟪θ, x⟫_ℝ ∈ pseudolikDomain ν s)
    (hf_conv : ∀ θ ∈ Θ, ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ pseudolikEmpiricalLoss ν s φ Y n θ ω) atTop
        (𝓝 (pseudolikPopulationLoss ν s φ P Y θ)))
    {θ₀ : EuclideanSpace ℝ (Fin D)} (hθ₀_E : θ₀ ∈ E)
    (hgrad₀ : coordGradient (pseudolikPopulationLoss ν s φ P Y) θ₀ = 0)
    (hH_int : Integrable (fun ω ↦ Matrix.of fun r t ↦
      deriv (deriv (pseudolikCumulant ν s)) ⟪θ₀, φ 0 (fun k ↦ Y k ω)⟫_ℝ *
        φ 0 (fun k ↦ Y k ω) r * φ 0 (fun k ↦ Y k ω) t) P)
    (hH₀ : coordHessian (pseudolikPopulationLoss ν s φ P Y) θ₀ =
      ∫ ω, Matrix.of (fun r t ↦
        deriv (deriv (pseudolikCumulant ν s)) ⟪θ₀, φ 0 (fun k ↦ Y k ω)⟫_ℝ *
          φ 0 (fun k ↦ Y k ω) r * φ 0 (fun k ↦ Y k ω) t) ∂P)
    (hnondeg : ∀ a : EuclideanSpace ℝ (Fin D),
      (∀ᵐ ω ∂P, ⟪a, φ 0 (fun k ↦ Y k ω)⟫_ℝ = 0) → a = 0)
    (hE_sub : E ⊆ Θ)
    (hf3 : ∀ᵐ ω ∂P, ∃ C : ℝ, ∀ n, ∀ θ ∈ E,
      frobeniusNormThree (fun η ↦ pseudolikEmpiricalLoss ν s φ Y n η ω) θ ≤ C) :
    let f_n := pseudolikEmpiricalLoss ν s φ Y
    let f := pseudolikPopulationLoss ν s φ P Y
    ∀ᵐ ω ∂P,
      (∀ n, Measurable (fun θ ↦ f_n n θ ω)) ∧
      (∀ n, ContDiffOn ℝ 3 (fun θ ↦ f_n n θ ω) E) ∧
      (∀ n, ConvexOn ℝ Θ (fun θ ↦ f_n n θ ω)) ∧
      (∀ θ ∈ Θ, Tendsto (fun n ↦ f_n n θ ω) atTop (𝓝 (f θ))) ∧
      coordGradient f θ₀ = 0 ∧
      (coordHessian f θ₀).PosDef ∧
      (∃ C : ℝ, ∀ n, ∀ θ ∈ E, frobeniusNormThree (fun η ↦ f_n n η ω) θ ≤ C) :=
  (pseudolikSeq_satisfies_altogether hs hℰ_open hQ_inj hX_mem hident hΘ_open hΘ_conv hΘ𝒳
    hf_conv hθ₀_E hgrad₀ hH_int hH₀ hnondeg hE_sub hf3).mono fun _ hω ↦ hω.2

/-- **Pseudolikelihood BvM, Laplace, and concentration corollary (sequence form)**. -/
theorem pseudolikSeq_bvm_laplace_and_concentration {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure 𝒴} {s : 𝒴 → ℝ} (hs : Measurable s)
    (hℰ_open : IsOpen (pseudolikDomain ν s))
    (hQ_inj : Set.InjOn (pseudolikMeasure ν s) (pseudolikDomain ν s))
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → EuclideanSpace ℝ (Fin D)}
    {Y : ℕ → Ω → 𝒴} {𝒳 Θ E : Set (EuclideanSpace ℝ (Fin D))} (hX_mem : ∀ i ω, X i ω ∈ 𝒳)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hΘ_open : IsOpen Θ) (hΘ_conv : Convex ℝ Θ)
    (hΘ𝒳 : ∀ θ ∈ Θ, ∀ x ∈ 𝒳, ⟪θ, x⟫_ℝ ∈ pseudolikDomain ν s)
    (hf_conv : ∀ θ ∈ Θ, ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ pseudolikSeqEmpiricalLoss ν s X Y n θ ω) atTop
        (𝓝 (pseudolikSeqPopulationLoss ν s P (X 0) (Y 0) θ)))
    {θ₀ : EuclideanSpace ℝ (Fin D)} (hθ₀_E : θ₀ ∈ E)
    (hgrad₀ : coordGradient (pseudolikSeqPopulationLoss ν s P (X 0) (Y 0)) θ₀ = 0)
    (hH_int : Integrable (fun ω ↦ Matrix.of fun r t ↦
      deriv (deriv (pseudolikCumulant ν s)) ⟪θ₀, X 0 ω⟫_ℝ * X 0 ω r * X 0 ω t) P)
    (hH₀ : coordHessian (pseudolikSeqPopulationLoss ν s P (X 0) (Y 0)) θ₀ =
      ∫ ω, Matrix.of (fun r t ↦
        deriv (deriv (pseudolikCumulant ν s)) ⟪θ₀, X 0 ω⟫_ℝ * X 0 ω r * X 0 ω t) ∂P)
    (hnondeg : ∀ a : EuclideanSpace ℝ (Fin D), (∀ᵐ ω ∂P, ⟪a, X 0 ω⟫_ℝ = 0) → a = 0)
    (hE_open : IsOpen E) (hE_bdd : Bornology.IsBounded E) (hE_sub : E ⊆ Θ)
    (hf3 : ∀ᵐ ω ∂P, ∃ C : ℝ, ∀ n, ∀ θ ∈ E,
      frobeniusNormThree (fun η ↦ pseudolikSeqEmpiricalLoss ν s X Y n η ω) θ ≤ C)
    {π : EuclideanSpace ℝ (Fin D) → ℝ} (hπ_meas : Measurable π)
    (hπ_nn : ∀ θ ∈ Θ, 0 ≤ π θ) (hπ_int1 : ∫ θ in Θ, π θ = 1)
    (hπ_cont : ContinuousAt π θ₀) (hπ_pos : 0 < π θ₀) :
    ∀ᵐ ω ∂P, AltogetherAsymptotics Θ E θ₀ π
      (fun n θ ↦ pseudolikSeqEmpiricalLoss ν s X Y n θ ω)
      (pseudolikSeqPopulationLoss ν s P (X 0) (Y 0)) := by
  filter_upwards [pseudolikSeq_satisfies_altogether hs hℰ_open hQ_inj hX_mem hident hΘ_open
    hΘ_conv hΘ𝒳 hf_conv hθ₀_E hgrad₀ hH_int hH₀ hnondeg hE_sub hf3] with ω hω
  rcases hω with ⟨_, hmeas, hcd, hconv, hlim, hgrad, hpd, hf3ω⟩
  exact altogether_of_convex hΘ_open.measurableSet hE_sub hE_open hE_bdd hθ₀_E hπ_meas hπ_nn
    hπ_int1 hπ_cont hπ_pos hmeas hcd hlim hpd hf3ω hconv hgrad

/-- **Pseudolikelihood BvM, Laplace, and concentration corollary (covariate-map form)**. -/
theorem pseudolik_bvm_laplace_and_concentration {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure 𝒴} {s : 𝒴 → ℝ} (hs : Measurable s)
    (hℰ_open : IsOpen (pseudolikDomain ν s))
    (hQ_inj : Set.InjOn (pseudolikMeasure ν s) (pseudolikDomain ν s))
    {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : ℕ → (ℕ → 𝒴) → EuclideanSpace ℝ (Fin D)} {Y : ℕ → Ω → 𝒴}
    {𝒳 Θ E : Set (EuclideanSpace ℝ (Fin D))}
    (hX_mem : ∀ i ω, φ i (fun k ↦ Y k ω) ∈ 𝒳)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (φ i (fun k ↦ Y k ω), Y i ω))
      (fun ω ↦ (φ 0 (fun k ↦ Y k ω), Y 0 ω)) P P)
    (hΘ_open : IsOpen Θ) (hΘ_conv : Convex ℝ Θ)
    (hΘ𝒳 : ∀ θ ∈ Θ, ∀ x ∈ 𝒳, ⟪θ, x⟫_ℝ ∈ pseudolikDomain ν s)
    (hf_conv : ∀ θ ∈ Θ, ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ pseudolikEmpiricalLoss ν s φ Y n θ ω) atTop
        (𝓝 (pseudolikPopulationLoss ν s φ P Y θ)))
    {θ₀ : EuclideanSpace ℝ (Fin D)} (hθ₀_E : θ₀ ∈ E)
    (hgrad₀ : coordGradient (pseudolikPopulationLoss ν s φ P Y) θ₀ = 0)
    (hH_int : Integrable (fun ω ↦ Matrix.of fun r t ↦
      deriv (deriv (pseudolikCumulant ν s)) ⟪θ₀, φ 0 (fun k ↦ Y k ω)⟫_ℝ *
        φ 0 (fun k ↦ Y k ω) r * φ 0 (fun k ↦ Y k ω) t) P)
    (hH₀ : coordHessian (pseudolikPopulationLoss ν s φ P Y) θ₀ =
      ∫ ω, Matrix.of (fun r t ↦
        deriv (deriv (pseudolikCumulant ν s)) ⟪θ₀, φ 0 (fun k ↦ Y k ω)⟫_ℝ *
          φ 0 (fun k ↦ Y k ω) r * φ 0 (fun k ↦ Y k ω) t) ∂P)
    (hnondeg : ∀ a : EuclideanSpace ℝ (Fin D),
      (∀ᵐ ω ∂P, ⟪a, φ 0 (fun k ↦ Y k ω)⟫_ℝ = 0) → a = 0)
    (hE_open : IsOpen E) (hE_bdd : Bornology.IsBounded E) (hE_sub : E ⊆ Θ)
    (hf3 : ∀ᵐ ω ∂P, ∃ C : ℝ, ∀ n, ∀ θ ∈ E,
      frobeniusNormThree (fun η ↦ pseudolikEmpiricalLoss ν s φ Y n η ω) θ ≤ C)
    {π : EuclideanSpace ℝ (Fin D) → ℝ} (hπ_meas : Measurable π)
    (hπ_nn : ∀ θ ∈ Θ, 0 ≤ π θ) (hπ_int1 : ∫ θ in Θ, π θ = 1)
    (hπ_cont : ContinuousAt π θ₀) (hπ_pos : 0 < π θ₀) :
    ∀ᵐ ω ∂P, AltogetherAsymptotics Θ E θ₀ π
      (fun n θ ↦ pseudolikEmpiricalLoss ν s φ Y n θ ω)
      (pseudolikPopulationLoss ν s φ P Y) :=
  pseudolikSeq_bvm_laplace_and_concentration hs hℰ_open hQ_inj hX_mem hident hΘ_open hΘ_conv
    hΘ𝒳 hf_conv hθ₀_E hgrad₀ hH_int hH₀ hnondeg hE_open hE_bdd hE_sub hf3 hπ_meas hπ_nn
    hπ_int1 hπ_cont hπ_pos

end PseudolikTheorem

/-! ### 5. Planar i.i.d. Rademacher pseudolikelihood witness -/

section PseudolikWitness

private lemma integrable_rademacherSquareMeasure {G : Type*} [NormedAddCommGroup G]
    (h : EuclideanSpace ℝ (Fin 2) → G) : Integrable h rademacherSquareMeasure := by
  rw [rademacherSquareMeasure_def]
  exact (((integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))).add_measure
    (integrable_dirac (by simp))).add_measure (integrable_dirac (by simp)) |>.smul_measure
    ENNReal.coe_ne_top

private lemma integral_rademacherSquareMeasure {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [CompleteSpace G] (h : EuclideanSpace ℝ (Fin 2) → G) :
    ∫ x, h x ∂rademacherSquareMeasure = (4 : ℝ)⁻¹ •
        (h (WithLp.toLp 2 ![1, 1]) + h (WithLp.toLp 2 ![1, -1]) +
          h (WithLp.toLp 2 ![-1, 1]) + h (WithLp.toLp 2 ![-1, -1])) := by
  have hd (p : EuclideanSpace ℝ (Fin 2)) : Integrable h (Measure.dirac p) :=
    integrable_dirac (by simp)
  rw [rademacherSquareMeasure_def, integral_smul_nnreal_measure, NNReal.smul_def,
    integral_add_measure (((hd _).add_measure (hd _)).add_measure (hd _)) (hd _),
    integral_add_measure ((hd _).add_measure (hd _)) (hd _),
    integral_add_measure (hd _) (hd _),
    integral_dirac, integral_dirac, integral_dirac, integral_dirac]
  simp [one_div]

private lemma ae_rademacherSquareMeasure {P : EuclideanSpace ℝ (Fin 2) → Prop}
    (h1 : P (WithLp.toLp 2 ![1, 1])) (h2 : P (WithLp.toLp 2 ![1, -1]))
    (h3 : P (WithLp.toLp 2 ![-1, 1])) (h4 : P (WithLp.toLp 2 ![-1, -1])) :
    ∀ᵐ x ∂rademacherSquareMeasure, P x := by
  rw [rademacherSquareMeasure_def, ae_iff]; simp [h1, h2, h3, h4]

private lemma spin_log_add_exp_bounds (η : ℝ) :
    0 ≤ Real.log (Real.exp η + Real.exp (-η)) ∧
      Real.log (Real.exp η + Real.exp (-η)) ≤ |η| + Real.log 2 := by
  refine ⟨Real.log_nonneg ?_, ?_⟩
  · rcases le_total 0 η with hη | hη
    · linarith [Real.one_le_exp hη, Real.exp_pos (-η)]
    · linarith [Real.one_le_exp (neg_nonneg.mpr hη), Real.exp_pos η]
  · have hexp_le : Real.exp η + Real.exp (-η) ≤ 2 * Real.exp |η| := by
      linarith [Real.exp_le_exp.mpr (le_abs_self η), Real.exp_le_exp.mpr (neg_le_abs η)]
    calc Real.log (Real.exp η + Real.exp (-η))
        ≤ Real.log (2 * Real.exp |η|) := Real.log_le_log (by positivity) hexp_le
      _ = |η| + Real.log 2 := by
          rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp, add_comm]

private lemma frobeniusNormThree_zero {D : ℕ} (θ : EuclideanSpace ℝ (Fin D)) :
    frobeniusNormThree (fun _ : EuclideanSpace ℝ (Fin D) ↦ (0 : ℝ)) θ = 0 := by
  have hc : ∀ u t v : Fin D,
      TauCeti.coordinateDeriv [u, t, v] (fun _ : EuclideanSpace ℝ (Fin D) ↦ (0 : ℝ)) θ = 0 :=
    fun u t v ↦ by
      rw [ContDiff.coordinateDeriv_eq_iteratedFDeriv_of_contDiffAt [u, t, v] contDiffAt_const]
      dsimp only [List.length_cons, List.length_nil]
      rw [iteratedFDeriv_const_of_ne (by norm_num : (3 : ℕ) ≠ 0)]; simp
  rw [frobeniusNormThree_apply]; simp [hc]

private lemma coordinateDeriv_one_smul_sum_comp_inner {D n : ℕ} (c : ℝ) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (vs : Fin n → EuclideanSpace ℝ (Fin D))
    (θ : EuclideanSpace ℝ (Fin D)) (j : Fin D) :
    TauCeti.coordinateDeriv [j] (fun η ↦ c * ∑ k : Fin n, ψ ⟪η, vs k⟫_ℝ) θ =
      c * ∑ k : Fin n, deriv ψ ⟪θ, vs k⟫_ℝ * vs k j := by
  have hg : ∀ k, ContDiff ℝ 1 (fun η ↦ ψ ⟪η, vs k⟫_ℝ) := fun k ↦
    hψ.comp (by rw [innerRight_eq_coe]; exact (innerSL ℝ (vs k)).contDiff)
  have hsum : ContDiffAt ℝ 1 (fun η ↦ ∑ k : Fin n, ψ ⟪η, vs k⟫_ℝ) θ :=
    ContDiffAt.sum fun k _ ↦ (hg k).contDiffAt
  have hlen_g : ∀ k, TauCeti.coordinateDeriv [j] (fun η ↦ ψ ⟪η, vs k⟫_ℝ) θ =
      iteratedFDeriv ℝ 1 (fun η ↦ ψ ⟪η, vs k⟫_ℝ) θ fun m ↦
        EuclideanSpace.single ([j].get m) 1 := fun k ↦ by
    simpa only [List.length_cons, List.length_nil] using
      ContDiff.coordinateDeriv_eq_iteratedFDeriv_of_contDiffAt [j] (hg k).contDiffAt
  rw [ContDiff.coordinateDeriv_eq_iteratedFDeriv_of_contDiffAt [j] (contDiffAt_const.mul hsum)]
  dsimp only [List.length_cons, List.length_nil]
  change iteratedFDeriv ℝ 1 (fun η ↦ c • ∑ k : Fin n, ψ ⟪η, vs k⟫_ℝ) θ _ = _
  rw [iteratedFDeriv_const_smul_apply' hsum,
    iteratedFDeriv_fun_sum_apply fun k _ ↦ (hg k).contDiffAt]
  simp only [smul_apply, sum_apply, smul_eq_mul, ← hlen_g]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact coordinateDeriv_one_comp_inner ((hψ.differentiable one_ne_zero) _) j

private lemma coordinateDeriv_two_smul_sum_comp_inner {D n : ℕ} (c : ℝ) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (vs : Fin n → EuclideanSpace ℝ (Fin D))
    (θ : EuclideanSpace ℝ (Fin D)) (r t : Fin D) :
    TauCeti.coordinateDeriv [r, t] (fun η ↦ c * ∑ k : Fin n, ψ ⟪η, vs k⟫_ℝ) θ =
      c * ∑ k : Fin n, deriv (deriv ψ) ⟪θ, vs k⟫_ℝ * vs k r * vs k t := by
  have hg : ∀ k, ContDiff ℝ 2 (fun η ↦ ψ ⟪η, vs k⟫_ℝ) := fun k ↦
    hψ.comp (by rw [innerRight_eq_coe]; exact (innerSL ℝ (vs k)).contDiff)
  have hsum : ContDiffAt ℝ 2 (fun η ↦ ∑ k : Fin n, ψ ⟪η, vs k⟫_ℝ) θ :=
    ContDiffAt.sum fun k _ ↦ (hg k).contDiffAt
  have hlen_g : ∀ k, TauCeti.coordinateDeriv [r, t] (fun η ↦ ψ ⟪η, vs k⟫_ℝ) θ =
      iteratedFDeriv ℝ 2 (fun η ↦ ψ ⟪η, vs k⟫_ℝ) θ fun m ↦
        EuclideanSpace.single ([r, t].get m) 1 := fun k ↦ by
    simpa only [List.length_cons, List.length_nil] using
      ContDiff.coordinateDeriv_eq_iteratedFDeriv_of_contDiffAt [r, t] (hg k).contDiffAt
  rw [ContDiff.coordinateDeriv_eq_iteratedFDeriv_of_contDiffAt [r, t] (contDiffAt_const.mul hsum)]
  dsimp only [List.length_cons, List.length_nil]
  change iteratedFDeriv ℝ 2 (fun η ↦ c • ∑ k : Fin n, ψ ⟪η, vs k⟫_ℝ) θ _ = _
  rw [iteratedFDeriv_const_smul_apply' hsum,
    iteratedFDeriv_fun_sum_apply fun k _ ↦ (hg k).contDiffAt]
  simp only [smul_apply, sum_apply, smul_eq_mul, ← hlen_g]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact coordinateDeriv_two_comp_inner isOpen_univ hψ.contDiffOn (Set.mem_univ _) r t

/-- Planar non-degenerate i.i.d. Rademacher pseudolikelihood witness inhabiting every hypothesis
of `pseudolik_satisfies_altogether` around `θ₀ = 0` on `Metric.ball 0 r` (`r > 0`). -/
theorem pseudolik_rademacher_witness {r : ℝ} (hr : 0 < r) :
    let ν : Measure (ℝ × EuclideanSpace ℝ (Fin 2)) :=
      (Measure.dirac (-1 : ℝ) + Measure.dirac 1).prod rademacherSquareMeasure
    let s : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := Prod.fst
    let φ : ℕ → (ℕ → ℝ × EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) :=
      fun i y ↦ (y i).2
    let Q₀ : Measure (ℝ × EuclideanSpace ℝ (Fin 2)) :=
      ((2⁻¹ : ℝ≥0) • (Measure.dirac (-1 : ℝ) + Measure.dirac 1)).prod rademacherSquareMeasure
    let P : Measure (ℕ → ℝ × EuclideanSpace ℝ (Fin 2)) := Measure.infinitePi fun _ ↦ Q₀
    let Y : ℕ → (ℕ → ℝ × EuclideanSpace ℝ (Fin 2)) → ℝ × EuclideanSpace ℝ (Fin 2) := fun i ω ↦ ω i
    let E := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r
    pseudolikDomain ν s = Set.univ ∧
      IsProbabilityMeasure P ∧
      ∀ᵐ ω ∂P,
        (∀ n, Measurable (fun θ ↦ pseudolikEmpiricalLoss ν s φ Y n θ ω)) ∧
        (∀ n, ContDiffOn ℝ 3 (fun θ ↦ pseudolikEmpiricalLoss ν s φ Y n θ ω) E) ∧
        (∀ n, ConvexOn ℝ Set.univ (fun θ ↦ pseudolikEmpiricalLoss ν s φ Y n θ ω)) ∧
        (∀ θ : EuclideanSpace ℝ (Fin 2),
          Tendsto (fun n ↦ pseudolikEmpiricalLoss ν s φ Y n θ ω) atTop
            (𝓝 (pseudolikPopulationLoss ν s φ P Y θ))) ∧
        coordGradient (pseudolikPopulationLoss ν s φ P Y) 0 = 0 ∧
        (coordHessian (pseudolikPopulationLoss ν s φ P Y) 0).PosDef ∧
        (∃ C : ℝ, ∀ n, ∀ θ ∈ E,
          frobeniusNormThree (fun η ↦ pseudolikEmpiricalLoss ν s φ Y n η ω) θ ≤ C) := by
  intro ν s φ Q₀ P Y E
  let μ_spin : Measure ℝ := (2⁻¹ : ℝ≥0) • (Measure.dirac (-1 : ℝ) + Measure.dirac 1)
  have : IsProbabilityMeasure μ_spin := ⟨by
    simp only [μ_spin, smul_apply, add_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
      one_add_one_eq_two, ENNReal.smul_def, smul_eq_mul,
      ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0)]
    norm_cast; norm_num⟩
  have hs : Measurable s := measurable_fst
  have hν_fst : ν.map s = Measure.dirac (-1 : ℝ) + Measure.dirac 1 := by
    simp [ν, s, Measure.map_fst_prod]
  have hpart_eq : ∀ η : ℝ, expFamilyPartition ν (pseudolikCanonicalStat s)
      (EuclideanSpace.single 0 η) = ENNReal.ofReal (Real.exp η + Real.exp (-η)) := fun η ↦ by
    have hm1 : Measurable fun y : ℝ ↦ ENNReal.ofReal (Real.exp (η * y)) := by fun_prop
    rw [expFamilyPartition_def, show (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        ENNReal.ofReal (Real.exp ⟪EuclideanSpace.single 0 η, pseudolikCanonicalStat s p⟫_ℝ)) =
        fun p ↦ ENNReal.ofReal (Real.exp (η * p.1)) from funext fun p ↦ by
          rw [pseudolikCanonicalStat_def, single_zero_inner_single_zero],
      ← lintegral_map hm1 hs, hν_fst, lintegral_add_measure, lintegral_dirac' _ hm1,
      lintegral_dirac' _ hm1, ← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
    ring_nf
  have hdom : pseudolikDomain ν s = Set.univ := by
    ext η; simp only [mem_pseudolikDomain_iff, hpart_eq, Set.mem_univ, iff_true, ne_eq]
    exact ⟨(ENNReal.ofReal_pos.mpr (by positivity)).ne', ENNReal.ofReal_ne_top⟩
  have hκ_eq : ∀ η : ℝ, pseudolikCumulant ν s η = Real.log (Real.exp η + Real.exp (-η)) :=
    fun η ↦ by
      rw [pseudolikCumulant_def, expFamilyCumulant_def, hpart_eq,
        ENNReal.toReal_ofReal (by positivity)]
  have hQ_inj : Set.InjOn (pseudolikMeasure ν s) (pseudolikDomain ν s) := by
    intro η₁ _ η₂ _ hq
    have hm1 : MeasurableSet (({1} : Set ℝ) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))) :=
      (measurableSet_singleton 1).prod MeasurableSet.univ
    have h1 := congrArg (fun m : Measure (ℝ × EuclideanSpace ℝ (Fin 2)) ↦ m ({1} ×ˢ Set.univ)) hq
    have hcalc : ∀ η : ℝ, pseudolikMeasure ν s η ({1} ×ˢ Set.univ) =
        ENNReal.ofReal (Real.exp η / (Real.exp η + Real.exp (-η))) := fun η ↦ by
      have hm_f : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
          ENNReal.ofReal (Real.exp (η * p.1 - pseudolikCumulant ν s η)) := by fun_prop
      rw [pseudolikMeasure_apply _ _ _ hm1, setLIntegral_prod _ hm_f.aemeasurable]
      simp_rw [Measure.restrict_univ, lintegral_const, measure_univ, mul_one]
      have hm_y : Measurable fun y : ℝ ↦
          ENNReal.ofReal (Real.exp (η * y - pseudolikCumulant ν s η)) := by fun_prop
      rw [← lintegral_indicator (measurableSet_singleton (1 : ℝ)), lintegral_add_measure,
        lintegral_dirac' _ (hm_y.indicator (measurableSet_singleton (1 : ℝ))),
        lintegral_dirac' _ (hm_y.indicator (measurableSet_singleton (1 : ℝ)))]
      simp [hκ_eq, show (-1 : ℝ) ≠ 1 by norm_num, Real.exp_sub,
        Real.exp_log (by positivity : 0 < Real.exp η + Real.exp (-η))]
    rw [hcalc η₁, hcalc η₂] at h1
    have hexp := congrArg ENNReal.toReal h1
    rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
      div_eq_div_iff (by positivity) (by positivity)] at hexp
    have h2 : Real.exp (η₁ - η₂) = Real.exp (η₂ - η₁) := by
      simpa only [Real.exp_sub, div_eq_mul_inv, Real.exp_neg] using
        (by linarith : Real.exp η₁ * Real.exp (-η₂) = Real.exp η₂ * Real.exp (-η₁))
    linarith [Real.exp_injective h2]
  have hX_meas : ∀ i, Measurable (fun ω ↦ φ i (fun k ↦ Y k ω)) := fun i ↦
    measurable_snd.comp (measurable_pi_apply i)
  have hY_meas : ∀ i, Measurable (Y i) := fun i ↦ measurable_pi_apply i
  have hmap_Y : ∀ i, P.map (Y i) = Q₀ := fun i ↦
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ Q₀) i
  have hident_Y : ∀ i, IdentDistrib (Y i) (Y 0) P P := fun i ↦
    ⟨(hY_meas i).aemeasurable, (hY_meas 0).aemeasurable, by rw [hmap_Y i, hmap_Y 0]⟩
  have hident : ∀ i, IdentDistrib (fun ω ↦ (φ i (fun k ↦ Y k ω), Y i ω))
      (fun ω ↦ (φ 0 (fun k ↦ Y k ω), Y 0 ω)) P P := fun i ↦
    ⟨((hX_meas i).prodMk (hY_meas i)).aemeasurable,
      ((hX_meas 0).prodMk (hY_meas 0)).aemeasurable, by
      have hm : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ (p.2, p) :=
        measurable_snd.prodMk measurable_id
      rw [show (fun ω ↦ (φ i (fun k ↦ Y k ω), Y i ω)) = (fun p ↦ (p.2, p)) ∘ Y i from rfl,
        show (fun ω ↦ (φ 0 (fun k ↦ Y k ω), Y 0 ω)) = (fun p ↦ (p.2, p)) ∘ Y 0 from rfl,
        ← Measure.map_map hm (hY_meas i), ← Measure.map_map hm (hY_meas 0), hmap_Y i, hmap_Y 0]⟩
  have hindep : iIndepFun Y P := by
    simpa [P, Y] using iIndepFun_infinitePi (P := fun _ : ℕ ↦ Q₀)
      (X := fun _ (p : ℝ × EuclideanSpace ℝ (Fin 2)) ↦ p) (fun _ ↦ measurable_id)
  have hQ₀_fst : Q₀.map Prod.fst = μ_spin := by
    change (μ_spin.prod rademacherSquareMeasure).map Prod.fst = μ_spin
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hQ₀_snd : Q₀.map Prod.snd = rademacherSquareMeasure := by
    change (μ_spin.prod rademacherSquareMeasure).map Prod.snd = rademacherSquareMeasure
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hmap_snd : P.map (fun ω ↦ (Y 0 ω).2) = rademacherSquareMeasure := by
    rw [show (fun ω ↦ (Y 0 ω).2) = Prod.snd ∘ Y 0 from rfl,
      ← Measure.map_map measurable_snd (hY_meas 0), hmap_Y 0, hQ₀_snd]
  have hrad_bnd : ∀ᵐ x ∂rademacherSquareMeasure, ∀ j : Fin 2, |x j| ≤ (1 : ℝ) :=
    ae_rademacherSquareMeasure (fun j ↦ by fin_cases j <;> norm_num)
      (fun j ↦ by fin_cases j <;> norm_num) (fun j ↦ by fin_cases j <;> norm_num)
      (fun j ↦ by fin_cases j <;> norm_num)
  have hQ₀_bnd : ∀ᵐ p ∂Q₀, |p.1| ≤ 1 ∧ ∀ j : Fin 2, |p.2 j| ≤ 1 := by
    have hae_spin : ∀ᵐ y ∂μ_spin, |y| ≤ (1 : ℝ) := by dsimp only [μ_spin]; rw [ae_iff]; simp
    exact (ae_of_ae_map measurable_fst.aemeasurable (by rwa [hQ₀_fst])).and
      (ae_of_ae_map measurable_snd.aemeasurable (by rwa [hQ₀_snd]))
  have hinn_le : ∀ θ x : EuclideanSpace ℝ (Fin 2),
      (∀ j : Fin 2, |x j| ≤ 1) → |⟪θ, x⟫_ℝ| ≤ |θ 0| + |θ 1| := fun θ x hx ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply, conj_trivial]
    calc |x 0 * θ 0 + x 1 * θ 1| ≤ |x 0| * |θ 0| + |x 1| * |θ 1| := by
          simpa [abs_mul] using abs_add_le (x 0 * θ 0) (x 1 * θ 1)
      _ ≤ 1 * |θ 0| + 1 * |θ 1| := add_le_add
          (mul_le_mul_of_nonneg_right (hx 0) (abs_nonneg _))
          (mul_le_mul_of_nonneg_right (hx 1) (abs_nonneg _))
      _ = |θ 0| + |θ 1| := by ring
  have hκ_cont : Continuous (pseudolikCumulant ν s) := by
    rw [show pseudolikCumulant ν s = fun η ↦ Real.log (Real.exp η + Real.exp (-η)) from
      funext hκ_eq]
    exact Continuous.log (by fun_prop) fun η ↦ by positivity
  let lossFn : EuclideanSpace ℝ (Fin 2) → ℝ × EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun θ p ↦ ⟪θ, p.2⟫_ℝ * p.1 - pseudolikCumulant ν s ⟪θ, p.2⟫_ℝ
  have hloss_cont : ∀ θ, Continuous (lossFn θ) := fun θ ↦
    (((innerSL ℝ θ).continuous.comp continuous_snd).mul continuous_fst).sub
      (hκ_cont.comp ((innerSL ℝ θ).continuous.comp continuous_snd))
  have hloss_bnd : ∀ θ, ∀ᵐ p ∂Q₀, ‖lossFn θ p‖ ≤ 2 * (|θ 0| + |θ 1|) + Real.log 2 := fun θ ↦ by
    filter_upwards [hQ₀_bnd] with p ⟨h1, h2⟩
    have hκb : 0 ≤ pseudolikCumulant ν s ⟪θ, p.2⟫_ℝ ∧
        pseudolikCumulant ν s ⟪θ, p.2⟫_ℝ ≤ |⟪θ, p.2⟫_ℝ| + Real.log 2 := by
      rw [hκ_eq]; exact spin_log_add_exp_bounds _
    have hinn := hinn_le θ p.2 h2
    rw [Real.norm_eq_abs]; dsimp only [lossFn]
    calc |⟪θ, p.2⟫_ℝ * p.1 - pseudolikCumulant ν s ⟪θ, p.2⟫_ℝ|
        ≤ |⟪θ, p.2⟫_ℝ * p.1| + |pseudolikCumulant ν s ⟪θ, p.2⟫_ℝ| := abs_sub _ _
      _ = |⟪θ, p.2⟫_ℝ| * |p.1| + pseudolikCumulant ν s ⟪θ, p.2⟫_ℝ := by
          rw [abs_mul, abs_of_nonneg hκb.1]
      _ ≤ |⟪θ, p.2⟫_ℝ| * 1 + (|⟪θ, p.2⟫_ℝ| + Real.log 2) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) hκb.2
      _ ≤ 2 * (|θ 0| + |θ 1|) + Real.log 2 := by linarith
  have hf_conv : ∀ θ : EuclideanSpace ℝ (Fin 2), ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ pseudolikEmpiricalLoss ν s φ Y n θ ω) atTop
        (𝓝 (pseudolikPopulationLoss ν s φ P Y θ)) := fun θ ↦ by
    let g : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun p ↦ Real.log (pseudolikDensity ν s ⟪θ, p.2⟫_ℝ p)
    have hg_eq : g = lossFn θ := funext fun p ↦ log_pseudolikDensity ν s ⟪θ, p.2⟫_ℝ p
    have hg_meas : Measurable g := hg_eq ▸ (hloss_cont θ).measurable
    have hg_int : Integrable (fun ω ↦ g (Y 0 ω)) P := by
      refine (MemLp.of_bound (hg_meas.comp (hY_meas 0)).aestronglyMeasurable
        (2 * (|θ 0| + |θ 1|) + Real.log 2) ?_).integrable one_le_two
      rw [hg_eq]
      exact ae_of_ae_map (hY_meas 0).aemeasurable (by rw [hmap_Y 0]; exact hloss_bnd θ)
    have hslln := strong_law_ae (fun i ω ↦ g (Y i ω)) hg_int
      (fun i j hij ↦ (hindep.indepFun hij).comp hg_meas hg_meas)
      (fun i ↦ (hident_Y i).comp hg_meas)
    filter_upwards [hslln] with ω hω
    simpa only [pseudolikEmpiricalLoss_apply, pseudolikSeqEmpiricalLoss_apply,
      pseudolikPopulationLoss_apply, pseudolikSeqPopulationLoss_apply,
      neg_mul, smul_eq_mul, φ, g] using hω.neg
  let vs : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![1, -1],
      WithLp.toLp 2 ![-1, 1], WithLp.toLp 2 ![-1, -1]]
  have hf_eq : pseudolikPopulationLoss ν s φ P Y = fun θ ↦
      (4 : ℝ)⁻¹ * ∑ k : Fin 4, pseudolikCumulant ν s ⟪θ, vs k⟫_ℝ := by
    ext θ
    have hF_int : Integrable (lossFn θ) Q₀ :=
      (MemLp.of_bound (hloss_cont θ).aestronglyMeasurable
        (2 * (|θ 0| + |θ 1|) + Real.log 2) (hloss_bnd θ)).integrable one_le_two
    have hmap_loss : ∫ ω, Real.log (pseudolikDensity ν s ⟪θ, φ 0 (fun k ↦ Y k ω)⟫_ℝ (Y 0 ω)) ∂P =
        ∫ p, lossFn θ p ∂Q₀ := by
      simp_rw [log_pseudolikDensity]
      change ∫ ω, lossFn θ (Y 0 ω) ∂P = _
      rw [← integral_map (hY_meas 0).aemeasurable
        (by rw [hmap_Y 0]; exact (hloss_cont θ).aestronglyMeasurable), hmap_Y 0]
    have hinner_eq : ∀ x : EuclideanSpace ℝ (Fin 2),
        ∫ y : ℝ, lossFn θ (y, x) ∂μ_spin = -pseudolikCumulant ν s ⟪θ, x⟫_ℝ := fun x ↦ by
      dsimp only [lossFn, μ_spin]
      rw [integral_smul_nnreal_measure,
        integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
        integral_dirac, integral_dirac, NNReal.smul_def, smul_eq_mul]
      push_cast; ring
    have houter : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ∫ y : ℝ, lossFn θ (y, x) ∂μ_spin) =
        fun x ↦ -pseudolikCumulant ν s ⟪θ, x⟫_ℝ := funext hinner_eq
    rw [pseudolikPopulationLoss_apply, hmap_loss, integral_prod_symm _ hF_int, houter,
      integral_neg, neg_neg, integral_rademacherSquareMeasure, smul_eq_mul, Fin.sum_univ_four]
    simp [vs, add_assoc]
  have hκ_d1 : deriv (pseudolikCumulant ν s) 0 = 0 := by
    have hadd := (Real.hasDerivAt_exp (0 : ℝ)).add
      ((Real.hasDerivAt_exp (-0 : ℝ)).comp 0 (hasDerivAt_neg 0))
    have hlog := hadd.log (by norm_num : (Real.exp + Real.exp ∘ Neg.neg) 0 ≠ 0)
    rw [show pseudolikCumulant ν s = fun t ↦ Real.log ((Real.exp + Real.exp ∘ Neg.neg) t)
      from funext hκ_eq, hlog.deriv]; norm_num
  have hℰ_open : IsOpen (pseudolikDomain ν s) := by rw [hdom]; exact isOpen_univ
  have hκ_cd_top : ContDiff ℝ (⊤ : WithTop ℕ∞) (pseudolikCumulant ν s) :=
    contDiffOn_univ.mp (by rw [← hdom]; exact contDiffOn_pseudolikCumulant hs hℰ_open hQ_inj)
  have hκ_cd : ContDiff ℝ 3 (pseudolikCumulant ν s) := hκ_cd_top.of_le le_top
  have hgrad₀ : coordGradient (pseudolikPopulationLoss ν s φ P Y) 0 = 0 := by
    ext j; rw [coordGradient_apply, PiLp.zero_apply, hf_eq,
      coordinateDeriv_one_smul_sum_comp_inner (4 : ℝ)⁻¹ (hκ_cd.of_le (by norm_num)) vs 0 j]
    simp [inner_zero_left, hκ_d1]
  let H₀_entry : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun r t x ↦ deriv (deriv (pseudolikCumulant ν s)) 0 * x r * x t
  have hH₀_entry_cont : ∀ r t, Continuous (H₀_entry r t) := fun r t ↦
    (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) r).continuous).mul
      (EuclideanSpace.proj (𝕜 := ℝ) t).continuous
  have hH₀_entry_int : ∀ r t, Integrable (fun ω ↦ H₀_entry r t (Y 0 ω).2) P := fun r t ↦ by
    have hrad := integrable_rademacherSquareMeasure (H₀_entry r t)
    rw [← hmap_snd] at hrad
    exact (integrable_map_measure (hH₀_entry_cont r t).aestronglyMeasurable
      (hX_meas 0).aemeasurable).mp hrad
  have hH_int : Integrable (fun ω ↦ Matrix.of fun r t ↦
      deriv (deriv (pseudolikCumulant ν s)) ⟪(0 : EuclideanSpace ℝ (Fin 2)),
        φ 0 (fun k ↦ Y k ω)⟫_ℝ * φ 0 (fun k ↦ Y k ω) r * φ 0 (fun k ↦ Y k ω) t) P := by
    have heq : (fun ω ↦ Matrix.of fun r t ↦
        deriv (deriv (pseudolikCumulant ν s)) ⟪(0 : EuclideanSpace ℝ (Fin 2)),
          φ 0 (fun k ↦ Y k ω)⟫_ℝ * φ 0 (fun k ↦ Y k ω) r * φ 0 (fun k ↦ Y k ω) t) =
        fun ω ↦ ∑ r : Fin 2, ∑ t : Fin 2, H₀_entry r t (Y 0 ω).2 • Matrix.single r t (1 : ℝ) := by
      ext ω p q; fin_cases p <;> fin_cases q <;> simp [H₀_entry, φ, Matrix.single]
    rw [heq]
    exact integrable_finsetSum _ fun r _ ↦
      integrable_finsetSum _ fun t _ ↦ (hH₀_entry_int r t).smul_const _
  have hH₀ : coordHessian (pseudolikPopulationLoss ν s φ P Y) 0 =
      ∫ ω, Matrix.of (fun r t ↦
        deriv (deriv (pseudolikCumulant ν s)) ⟪(0 : EuclideanSpace ℝ (Fin 2)),
          φ 0 (fun k ↦ Y k ω)⟫_ℝ * φ 0 (fun k ↦ Y k ω) r * φ 0 (fun k ↦ Y k ω) t) ∂P := by
    ext r t; rw [coordHessian_apply, hf_eq,
      coordinateDeriv_two_smul_sum_comp_inner (4 : ℝ)⁻¹ (hκ_cd.of_le (by norm_num)) vs 0 r t,
      integral_matrixEntry hH_int r t]
    have hent : (fun ω ↦ (Matrix.of fun r' t' ↦
        deriv (deriv (pseudolikCumulant ν s)) ⟪(0 : EuclideanSpace ℝ (Fin 2)),
          φ 0 (fun k ↦ Y k ω)⟫_ℝ * φ 0 (fun k ↦ Y k ω) r' * φ 0 (fun k ↦ Y k ω) t') r t) =
        fun ω ↦ H₀_entry r t (φ 0 (fun k ↦ Y k ω)) := by
      ext ω; simp [H₀_entry]
    rw [hent, ← integral_map (hX_meas 0).aemeasurable (hH₀_entry_cont r t).aestronglyMeasurable,
      show Measure.map (fun ω ↦ φ 0 fun k ↦ Y k ω) P = rademacherSquareMeasure from hmap_snd,
      integral_rademacherSquareMeasure, smul_eq_mul, Fin.sum_univ_four]
    simp [H₀_entry, vs, inner_zero_left, add_assoc]
  have hnondeg : ∀ a : EuclideanSpace ℝ (Fin 2),
      (∀ᵐ ω ∂P, ⟪a, φ 0 (fun k ↦ Y k ω)⟫_ℝ = 0) → a = 0 := fun a ha ↦ by
    have ha_sq : ∀ᵐ ω ∂P, (⟪a, (Y 0 ω).2⟫_ℝ) ^ 2 = 0 := ha.mono fun ω hω ↦ by simp [φ, hω]
    have hint_zero : ∫ ω, (⟪a, (Y 0 ω).2⟫_ℝ) ^ 2 ∂P = 0 := by
      rw [integral_congr_ae ha_sq, integral_zero]
    have hcont : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ (⟪a, x⟫_ℝ) ^ 2 :=
      (innerSL ℝ a).continuous.pow 2
    have hcalc : ∫ ω, (⟪a, (Y 0 ω).2⟫_ℝ) ^ 2 ∂P = a 0 ^ 2 + a 1 ^ 2 := by
      change ∫ ω, (fun x : EuclideanSpace ℝ (Fin 2) ↦ (⟪a, x⟫_ℝ) ^ 2) ((Y 0 ω).2) ∂P = _
      rw [← integral_map (hX_meas 0).aemeasurable hcont.aestronglyMeasurable, hmap_snd,
        integral_rademacherSquareMeasure, smul_eq_mul]
      simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
      norm_num; ring
    rw [hcalc] at hint_zero
    have ha0 : a 0 = 0 := by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)]
    have ha1 : a 1 = 0 := by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)]
    ext j; fin_cases j <;> simp [ha0, ha1]
  have hκ3_cont : Continuous (deriv (deriv (deriv (pseudolikCumulant ν s)))) :=
    (((contDiff_succ_iff_deriv (n := ⊤)).mp
      ((contDiff_succ_iff_deriv (n := ⊤)).mp hκ_cd_top).2.2).2.2).continuous_deriv le_top
  obtain ⟨M₃, hM₃⟩ := (isCompact_Icc (a := -(2 * r)) (b := 2 * r)).exists_bound_of_continuousOn
    hκ3_cont.continuousOn
  have hYi_bnd : ∀ᵐ ω ∂P, ∀ i : ℕ, |(Y i ω).1| ≤ 1 ∧ ∀ j : Fin 2, |(Y i ω).2 j| ≤ 1 :=
    ae_all_iff.mpr fun i ↦ ae_of_ae_map (hY_meas i).aemeasurable (by rw [hmap_Y i]; exact hQ₀_bnd)
  have hf3 : ∀ᵐ ω ∂P, ∃ C : ℝ, ∀ n, ∀ θ ∈ E,
      frobeniusNormThree (fun η ↦ pseudolikEmpiricalLoss ν s φ Y n η ω) θ ≤ C := by
    filter_upwards [hYi_bnd] with ω hω
    refine ⟨√(8 * max M₃ 0 ^ 2), fun n θ hθ ↦ ?_⟩
    rcases eq_or_ne n 0 with rfl | hn
    · have hfn0 : (fun η ↦ pseudolikEmpiricalLoss ν s φ Y 0 η ω) = fun _ ↦ (0 : ℝ) := by
        ext η; simp [pseudolikEmpiricalLoss_apply]
      rw [hfn0, frobeniusNormThree_zero]; positivity
    · have hθ_le : ∀ j : Fin 2, |θ j| ≤ r := fun j ↦ (PiLp.norm_apply_le θ j).trans
        (by simpa [E, Metric.mem_ball, dist_zero_right] using hθ : ‖θ‖ < r).le
      have hterm_le : ∀ u t v : Fin 2, |TauCeti.coordinateDeriv [u, t, v]
            (fun η ↦ pseudolikEmpiricalLoss ν s φ Y n η ω) θ| ≤ max M₃ 0 := fun u t v ↦ by
        simp_rw [pseudolikEmpiricalLoss_def]
        rw [coordinateDeriv_three_pseudolikSeqEmpiricalLoss hs hℰ_open hQ_inj
          (fun _ _ ↦ Set.mem_univ _) isOpen_univ (fun _ _ _ _ ↦ by rw [hdom]; trivial)
          n ω trivial u t v]
        have hsum_le : |∑ i ∈ Finset.range n,
            deriv (deriv (deriv (pseudolikCumulant ν s))) ⟪θ, φ i (fun k ↦ Y k ω)⟫_ℝ *
              φ i (fun k ↦ Y k ω) u * φ i (fun k ↦ Y k ω) t * φ i (fun k ↦ Y k ω) v| ≤
            n * max M₃ 0 := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          refine (Finset.sum_le_sum (f := fun i ↦
              |deriv (deriv (deriv (pseudolikCumulant ν s))) ⟪θ, φ i (fun k ↦ Y k ω)⟫_ℝ *
                φ i (fun k ↦ Y k ω) u * φ i (fun k ↦ Y k ω) t * φ i (fun k ↦ Y k ω) v|)
              (g := fun _ ↦ max M₃ 0) fun i _ ↦ ?_).trans_eq (by simp [nsmul_eq_mul])
          have hinn_i : |⟪θ, (Y i ω).2⟫_ℝ| ≤ 2 * r :=
            (hinn_le θ (Y i ω).2 (hω i).2).trans (by linarith [hθ_le 0, hθ_le 1])
          have hk3 : |deriv (deriv (deriv (pseudolikCumulant ν s))) ⟪θ, (Y i ω).2⟫_ℝ| ≤
              max M₃ 0 := by
            have hb := hM₃ ⟪θ, (Y i ω).2⟫_ℝ (Set.mem_Icc.mpr (abs_le.mp hinn_i))
            rw [Real.norm_eq_abs] at hb; exact hb.trans (le_max_left M₃ 0)
          dsimp only [φ]; simp only [abs_mul]
          calc |deriv (deriv (deriv (pseudolikCumulant ν s))) ⟪θ, (Y i ω).2⟫_ℝ| *
                |(Y i ω).2 u| * |(Y i ω).2 t| * |(Y i ω).2 v|
              ≤ max M₃ 0 * 1 * 1 * 1 := mul_le_mul (mul_le_mul (mul_le_mul hk3 ((hω i).2 u)
                (abs_nonneg _) (le_max_right M₃ 0)) ((hω i).2 t) (abs_nonneg _)
                (by positivity)) ((hω i).2 v) (abs_nonneg _) (by positivity)
            _ = max M₃ 0 := by ring
        rw [abs_mul, abs_inv, abs_of_nonneg (Nat.cast_nonneg n)]
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        calc (n : ℝ)⁻¹ * |∑ i ∈ Finset.range n, _| ≤ (n : ℝ)⁻¹ * (n * max M₃ 0) :=
              mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hn_pos.le)
          _ = max M₃ 0 := by field_simp [hn_pos.ne']
      rw [frobeniusNormThree_apply]; refine Real.sqrt_le_sqrt ?_
      calc ∑ u : Fin 2, ∑ t : Fin 2, ∑ v : Fin 2,
            (TauCeti.coordinateDeriv [u, t, v]
              (fun η ↦ pseudolikEmpiricalLoss ν s φ Y n η ω) θ) ^ 2
          ≤ ∑ _u : Fin 2, ∑ _t : Fin 2, ∑ _v : Fin 2, max M₃ 0 ^ 2 :=
            Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun t _ ↦
              Finset.sum_le_sum fun v _ ↦ by
                simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hterm_le u t v) 2
        _ = 8 * max M₃ 0 ^ 2 := by simp; ring
  have hmain := pseudolik_satisfies_altogether hs hℰ_open hQ_inj (fun _ _ ↦ Set.mem_univ _) hident
    isOpen_univ convex_univ (fun _ _ _ _ ↦ by rw [hdom]; trivial) (fun θ _ ↦ hf_conv θ)
    (Metric.mem_ball_self hr) hgrad₀ hH_int hH₀ hnondeg (Set.subset_univ _) hf3
  refine ⟨hdom, inferInstance, hmain.mono fun ω hω ↦ ?_⟩
  rcases hω with ⟨h1, h2, h3, h4, h5, h6, h7⟩
  exact ⟨h1, h2, h3, fun θ ↦ h4 θ (Set.mem_univ θ), h5, h6, h7⟩

end PseudolikWitness

end Papers.arxiv_1907_09611

module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jeffrey W. Miller, "Asymptotic normality, concentration, and coverage of generalized posteriors",
arXiv:1907.09611 (v2), https://arxiv.org/abs/1907.09611v2. Original paper copyright (c) 2019-2021
Jeffrey W. Miller, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1907_09611.AsymptoticNormality

import PaperLib.Analysis.Convex.UniformConvergence
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.StrongLaw

/-!
# Generalized linear models and almost sure Bernstein–von Mises regularity

This module formalizes the 1D exponential-family bridge for generalized linear models (GLMs),
Kallenberg's strong law converse, the countable-dense Rockafellar SLLN upgrade, and `theorem:GLMs`
from Jeffrey W. Miller, *Asymptotic normality, concentration, and coverage of generalized
posteriors* (`arXiv:1907.09611`, v2), under standard Lean axioms.

## Main declarations
* `glmCanonicalStat`, `glmDomain`, `glmCumulant`, `glmDensity`, `glmEmpiricalLoss`,
  `glmPopulationLoss`: 1D exponential-family bridge and normalized GLM losses.
* `contDiffOn_and_convexOn_glmCumulant`: `C^∞`, convex, and strictly convex `glmCumulant` on `ℰ`.
* `integrable_and_integral_eq_of_iid_tendsto_ae`, `sSup_image_closure_eq_ciSup`: Kallenberg Theorem
  4.23 converse and countable-dense compact-supremum measurability lemma.
* `glm_satisfies_altogether`, `glm_bvm_laplace_and_concentration`: almost sure `theorem:GLMs`.

## Source correspondence & errata
* `section:generalized-applications`, `theorem:GLMs` (`arXiv:1907.09611v2`). Errata: none.
-/

public section
noncomputable section

open Convex Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Matrix NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace Papers.arxiv_1907_09611

/-! ### 1. One-dimensional exponential-family bridge for GLMs -/

section GlmDefs

private def singleZeroCLM : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))

private lemma singleZeroCLM_apply (η : ℝ) : singleZeroCLM η = EuclideanSpace.single 0 η := by
  ext i; fin_cases i; simp [singleZeroCLM]

/-- Canonical 1D sufficient statistic embedding `s : 𝒴 → ℝ` into `EuclideanSpace ℝ (Fin 1)`. -/
def glmCanonicalStat {𝒴 : Type*} (s : 𝒴 → ℝ) (y : 𝒴) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 (s y)

theorem glmCanonicalStat_def {𝒴 : Type*} (s : 𝒴 → ℝ) :
    glmCanonicalStat s = fun y ↦ EuclideanSpace.single 0 (s y) := by rfl

@[simp, grind =] theorem glmCanonicalStat_apply {𝒴 : Type*} (s : 𝒴 → ℝ) (y : 𝒴) :
    glmCanonicalStat s y = EuclideanSpace.single 0 (s y) := by rfl

variable {𝒴 : Type*} [MeasurableSpace 𝒴]

theorem measurable_glmCanonicalStat {s : 𝒴 → ℝ} (hs : Measurable s) :
    Measurable (glmCanonicalStat s) := by
  have h : glmCanonicalStat s = fun y ↦ singleZeroCLM (s y) := by
    ext y; rw [glmCanonicalStat_apply, singleZeroCLM_apply]
  rw [h]; exact singleZeroCLM.continuous.measurable.comp hs

/-- Full natural parameter domain `ℰ ⊆ ℝ` of a 1D GLM canonical family `(ν, s)`. -/
def glmDomain (ν : Measure 𝒴) (s : 𝒴 → ℝ) : Set ℝ :=
  {η | EuclideanSpace.single 0 η ∈ expFamilyDomain ν (glmCanonicalStat s)}

theorem glmDomain_def (ν : Measure 𝒴) (s : 𝒴 → ℝ) :
    glmDomain ν s =
      {η | EuclideanSpace.single 0 η ∈ expFamilyDomain ν (glmCanonicalStat s)} := by rfl

@[simp, grind =] theorem mem_glmDomain_iff {ν : Measure 𝒴} {s : 𝒴 → ℝ} {η : ℝ} :
    η ∈ glmDomain ν s ↔
      EuclideanSpace.single 0 η ∈ expFamilyDomain ν (glmCanonicalStat s) := by rfl

/-- Cumulant generating function `κ(η) = log ∫ exp(η s(y)) dν(y)` of a 1D GLM base family. -/
def glmCumulant (ν : Measure 𝒴) (s : 𝒴 → ℝ) (η : ℝ) : ℝ :=
  expFamilyCumulant ν (glmCanonicalStat s) (EuclideanSpace.single 0 η)

theorem glmCumulant_def (ν : Measure 𝒴) (s : 𝒴 → ℝ) :
    glmCumulant ν s = fun η ↦
      expFamilyCumulant ν (glmCanonicalStat s) (EuclideanSpace.single 0 η) := by rfl

@[simp, grind =] theorem glmCumulant_apply (ν : Measure 𝒴) (s : 𝒴 → ℝ) (η : ℝ) :
    glmCumulant ν s η =
      expFamilyCumulant ν (glmCanonicalStat s) (EuclideanSpace.single 0 η) := by rfl

/-- One-parameter natural exponential-family density `q(y | η) = exp(η * s y - κ(η))`. -/
def glmDensity (ν : Measure 𝒴) (s : 𝒴 → ℝ) (η : ℝ) (y : 𝒴) : ℝ :=
  Real.exp (η * s y - glmCumulant ν s η)

theorem glmDensity_def (ν : Measure 𝒴) (s : 𝒴 → ℝ) (η : ℝ) :
    glmDensity ν s η = fun y ↦ Real.exp (η * s y - glmCumulant ν s η) := by rfl

@[simp, grind =] theorem glmDensity_apply (ν : Measure 𝒴) (s : 𝒴 → ℝ) (η : ℝ) (y : 𝒴) :
    glmDensity ν s η y = Real.exp (η * s y - glmCumulant ν s η) := by rfl

/-- Agreement of `glmDensity` with the 1D `expFamilyDensity`. -/
theorem glmDensity_eq_expFamilyDensity (ν : Measure 𝒴) (s : 𝒴 → ℝ) (η : ℝ) (y : 𝒴) :
    glmDensity ν s η y =
      expFamilyDensity ν (glmCanonicalStat s) (EuclideanSpace.single 0 η) y := by
  simp [glmDensity_apply, expFamilyDensity_apply, glmCumulant_apply, glmCanonicalStat_apply,
    EuclideanSpace.inner_single_left]

theorem glmDensity_pos (ν : Measure 𝒴) (s : 𝒴 → ℝ) (η : ℝ) (y : 𝒴) :
    0 < glmDensity ν s η y := Real.exp_pos _

theorem log_glmDensity (ν : Measure 𝒴) (s : 𝒴 → ℝ) (η : ℝ) (y : 𝒴) :
    Real.log (glmDensity ν s η y) = η * s y - glmCumulant ν s η := Real.log_exp _

/-- Normalized empirical negative log-likelihood loss
`f_n(θ, ω) = -n⁻¹ ∑_{i=0}^{n-1} log q(Y_i(ω) | ⟪θ, X_i(ω)⟫_ℝ)` for a GLM. -/
def glmEmpiricalLoss {Ω : Type*} {D : ℕ} (ν : Measure 𝒴) (s : 𝒴 → ℝ)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin D)) (Y : ℕ → Ω → 𝒴) (n : ℕ)
    (θ : EuclideanSpace ℝ (Fin D)) (ω : Ω) : ℝ :=
  -(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Real.log (glmDensity ν s ⟪θ, X i ω⟫_ℝ (Y i ω))

theorem glmEmpiricalLoss_def {Ω : Type*} {D : ℕ} (ν : Measure 𝒴) (s : 𝒴 → ℝ)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin D)) (Y : ℕ → Ω → 𝒴) (n : ℕ) :
    glmEmpiricalLoss ν s X Y n = fun θ ω ↦
      -(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Real.log (glmDensity ν s ⟪θ, X i ω⟫_ℝ (Y i ω)) := by rfl

@[simp, grind =] theorem glmEmpiricalLoss_apply {Ω : Type*} {D : ℕ} (ν : Measure 𝒴) (s : 𝒴 → ℝ)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin D)) (Y : ℕ → Ω → 𝒴) (n : ℕ)
    (θ : EuclideanSpace ℝ (Fin D)) (ω : Ω) :
    glmEmpiricalLoss ν s X Y n θ ω =
      -(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Real.log (glmDensity ν s ⟪θ, X i ω⟫_ℝ (Y i ω)) := by rfl

theorem glmEmpiricalLoss_zero {Ω : Type*} {D : ℕ} (ν : Measure 𝒴) (s : 𝒴 → ℝ)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin D)) (Y : ℕ → Ω → 𝒴)
    (θ : EuclideanSpace ℝ (Fin D)) (ω : Ω) : glmEmpiricalLoss ν s X Y 0 θ ω = 0 := by simp

/-- Algebraic decomposition of `glmEmpiricalLoss`:
`f_n(θ, ω) = n⁻¹ ∑_{i < n} κ(⟪θ, X_i(ω)⟫) - ⟪θ, n⁻¹ ∑_{i < n} s(Y_i(ω)) • X_i(ω)⟫`. -/
theorem glmEmpiricalLoss_eq_sub_inner {Ω : Type*} {D : ℕ} (ν : Measure 𝒴) (s : 𝒴 → ℝ)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin D)) (Y : ℕ → Ω → 𝒴) (n : ℕ)
    (θ : EuclideanSpace ℝ (Fin D)) (ω : Ω) :
    glmEmpiricalLoss ν s X Y n θ ω =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, glmCumulant ν s ⟪θ, X i ω⟫_ℝ -
        ⟪θ, (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, s (Y i ω) • X i ω⟫_ℝ := by
  simp only [glmEmpiricalLoss_apply, log_glmDensity, Finset.sum_sub_distrib, inner_smul_right,
    inner_sum]
  simp_rw [mul_comm (⟪θ, X _ ω⟫_ℝ) (s (Y _ ω))]; ring

/-- Population GLM loss `f(θ) = -∫ log q(Y₀(ω) | ⟪θ, X₀(ω)⟫_ℝ) dP(ω)`. -/
def glmPopulationLoss {Ω : Type*} [MeasurableSpace Ω] {D : ℕ} (ν : Measure 𝒴) (s : 𝒴 → ℝ)
    (P : Measure Ω) (X₀ : Ω → EuclideanSpace ℝ (Fin D)) (Y₀ : Ω → 𝒴)
    (θ : EuclideanSpace ℝ (Fin D)) : ℝ :=
  -∫ ω, Real.log (glmDensity ν s ⟪θ, X₀ ω⟫_ℝ (Y₀ ω)) ∂P

theorem glmPopulationLoss_def {Ω : Type*} [MeasurableSpace Ω] {D : ℕ} (ν : Measure 𝒴) (s : 𝒴 → ℝ)
    (P : Measure Ω) (X₀ : Ω → EuclideanSpace ℝ (Fin D)) (Y₀ : Ω → 𝒴) :
    glmPopulationLoss ν s P X₀ Y₀ = fun θ ↦
      -∫ ω, Real.log (glmDensity ν s ⟪θ, X₀ ω⟫_ℝ (Y₀ ω)) ∂P := by rfl

@[simp, grind =] theorem glmPopulationLoss_apply {Ω : Type*} [MeasurableSpace Ω] {D : ℕ}
    (ν : Measure 𝒴) (s : 𝒴 → ℝ) (P : Measure Ω) (X₀ : Ω → EuclideanSpace ℝ (Fin D))
    (Y₀ : Ω → 𝒴) (θ : EuclideanSpace ℝ (Fin D)) :
    glmPopulationLoss ν s P X₀ Y₀ θ =
      -∫ ω, Real.log (glmDensity ν s ⟪θ, X₀ ω⟫_ℝ (Y₀ ω)) ∂P := by rfl

/-- Under integrability of `s(Y₀) • X₀` and `κ(⟪θ, X₀⟫)`, `glmPopulationLoss` decomposes as
`∫ κ(⟪θ, X₀⟫) dP - ⟪θ, ∫ s(Y₀) • X₀ dP⟫_ℝ`. -/
theorem glmPopulationLoss_eq_sub_inner {Ω : Type*} [MeasurableSpace Ω] {D : ℕ} (ν : Measure 𝒴)
    (s : 𝒴 → ℝ) (P : Measure Ω) {X₀ : Ω → EuclideanSpace ℝ (Fin D)} {Y₀ : Ω → 𝒴}
    (hsX_int : Integrable (fun ω ↦ s (Y₀ ω) • X₀ ω) P) (θ : EuclideanSpace ℝ (Fin D))
    (hκ_int : Integrable (fun ω ↦ glmCumulant ν s ⟪θ, X₀ ω⟫_ℝ) P) :
    glmPopulationLoss ν s P X₀ Y₀ θ =
      (∫ ω, glmCumulant ν s ⟪θ, X₀ ω⟫_ℝ ∂P) - ⟪θ, ∫ ω, s (Y₀ ω) • X₀ ω ∂P⟫_ℝ := by
  have hlin_int : Integrable (fun ω ↦ ⟪θ, s (Y₀ ω) • X₀ ω⟫_ℝ) P :=
    (innerSL ℝ θ).integrable_comp hsX_int
  have hinner_comm : ∫ ω, ⟪θ, s (Y₀ ω) • X₀ ω⟫_ℝ ∂P = ⟪θ, ∫ ω, s (Y₀ ω) • X₀ ω ∂P⟫_ℝ := by
    simpa only [innerSL_apply_apply] using (innerSL ℝ θ).integral_comp_comm hsX_int
  have hpt : (fun ω ↦ Real.log (glmDensity ν s ⟪θ, X₀ ω⟫_ℝ (Y₀ ω))) =
      fun ω ↦ ⟪θ, s (Y₀ ω) • X₀ ω⟫_ℝ - glmCumulant ν s ⟪θ, X₀ ω⟫_ℝ := by
    ext ω; rw [log_glmDensity, real_inner_smul_right]; ring
  rw [glmPopulationLoss_apply, hpt, integral_sub hlin_int hκ_int, hinner_comm]; ring

end GlmDefs

section GlmCumulantRegularity

variable {𝒴 : Type*} [MeasurableSpace 𝒴]

private lemma singleZero_of_fin1 (v : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace.single (0 : Fin 1) (v 0) = v := by ext i; fin_cases i; simp

private lemma isOpen_expFamilyDomain_glm {ν : Measure 𝒴} {s : 𝒴 → ℝ}
    (hℰ_open : IsOpen (glmDomain ν s)) : IsOpen (expFamilyDomain ν (glmCanonicalStat s)) := by
  rw [show expFamilyDomain ν (glmCanonicalStat s) =
      (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) ⁻¹' glmDomain ν s from by
    ext v; simp only [Set.mem_preimage, mem_glmDomain_iff, singleZero_of_fin1]]
  exact hℰ_open.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous

private lemma injOn_expFamilyMeasure_glm {ν : Measure 𝒴} {s : 𝒴 → ℝ}
    (hQ_inj : Set.InjOn (fun η ↦ expFamilyMeasure ν (glmCanonicalStat s)
      (EuclideanSpace.single 0 η)) (glmDomain ν s)) :
    Set.InjOn (expFamilyMeasure ν (glmCanonicalStat s))
      (expFamilyDomain ν (glmCanonicalStat s)) := by
  intro v₁ hv₁ v₂ hv₂ hEq
  have h1 : v₁ 0 ∈ glmDomain ν s := by rw [mem_glmDomain_iff, singleZero_of_fin1]; exact hv₁
  have h2 : v₂ 0 ∈ glmDomain ν s := by rw [mem_glmDomain_iff, singleZero_of_fin1]; exact hv₂
  rw [← singleZero_of_fin1 v₁, ← singleZero_of_fin1 v₂,
    hQ_inj h1 h2 (by simpa [singleZero_of_fin1] using hEq)]

private lemma deriv_comp_singleZero {g : EuclideanSpace ℝ (Fin 1) → ℝ} {η : ℝ}
    (hg : DifferentiableAt ℝ g (EuclideanSpace.single 0 η)) :
    deriv (fun t ↦ g (EuclideanSpace.single 0 t)) η =
      TauCeti.coordinateDeriv [0] g (EuclideanSpace.single 0 η) := by
  rw [← singleZeroCLM_apply] at hg
  have h1 := (hg.hasFDerivAt.comp η singleZeroCLM.hasFDerivAt).hasDerivAt.deriv
  rw [show (fun t ↦ g (EuclideanSpace.single 0 t)) = g ∘ singleZeroCLM from
    funext fun t ↦ by rw [Function.comp_apply, singleZeroCLM_apply], h1,
    ContinuousLinearMap.comp_apply, singleZeroCLM_apply, TauCeti.coordinateDeriv_cons,
    TauCeti.coordinateDeriv_nil, singleZeroCLM_apply]

/-- Smoothness, convexity, and strict positivity of the second derivative of `glmCumulant ν s` on
an open identifiable natural domain `glmDomain ν s`. -/
theorem contDiffOn_and_convexOn_glmCumulant {ν : Measure 𝒴} {s : 𝒴 → ℝ} (hs : Measurable s)
    (hℰ_open : IsOpen (glmDomain ν s))
    (hQ_inj : Set.InjOn (fun η ↦ expFamilyMeasure ν (glmCanonicalStat s)
      (EuclideanSpace.single 0 η)) (glmDomain ν s)) :
    ContDiffOn ℝ (⊤ : WithTop ℕ∞) (glmCumulant ν s) (glmDomain ν s) ∧
      ConvexOn ℝ (glmDomain ν s) (glmCumulant ν s) ∧
      ∀ η ∈ glmDomain ν s, 0 < deriv (deriv (glmCumulant ν s)) η := by
  obtain ⟨hcd1, hconv1, hpt1⟩ := contDiffOn_and_posDef_expFamilyCumulant
    (measurable_glmCanonicalStat hs) (isOpen_expFamilyDomain_glm hℰ_open)
    (injOn_expFamilyMeasure_glm hQ_inj)
  set κ₁ := expFamilyCumulant ν (glmCanonicalStat s)
  have hcd : ContDiffOn ℝ (⊤ : WithTop ℕ∞) (glmCumulant ν s) (glmDomain ν s) := by
    rw [show glmCumulant ν s = κ₁ ∘ singleZeroCLM from
      funext fun η ↦ by rw [glmCumulant_apply, Function.comp_apply, singleZeroCLM_apply]]
    exact hcd1.comp singleZeroCLM.contDiff.contDiffOn fun η hη ↦ by
      rwa [singleZeroCLM_apply, ← mem_glmDomain_iff]
  have hconv : ConvexOn ℝ (glmDomain ν s) (glmCumulant ν s) := by
    refine ⟨fun x hx y hy a b ha hb hab ↦ ?_, fun x hx y hy a b ha hb hab ↦ ?_⟩
    · rw [mem_glmDomain_iff, ← singleZeroCLM_apply, map_add, map_smul, map_smul]
      simp only [singleZeroCLM_apply]; exact hconv1.1 hx hy ha hb hab
    · simp only [glmCumulant_apply]
      rw [← singleZeroCLM_apply (a • x + b • y), map_add, map_smul, map_smul]
      simp only [singleZeroCLM_apply]; exact hconv1.2 hx hy ha hb hab
  refine ⟨hcd, hconv, fun η hη ↦ ?_⟩
  have hderiv1 : deriv (glmCumulant ν s) =ᶠ[𝓝 η]
      fun t ↦ TauCeti.coordinateDeriv [0] κ₁ (EuclideanSpace.single 0 t) := by
    filter_upwards [hℰ_open.mem_nhds hη] with t ht
    exact deriv_comp_singleZero ((hcd1.contDiffAt
      ((isOpen_expFamilyDomain_glm hℰ_open).mem_nhds ht)).differentiableAt (by simp))
  have hcd2_1 : ContDiffAt ℝ 2 κ₁ (EuclideanSpace.single 0 η) :=
    (hcd1.contDiffAt ((isOpen_expFamilyDomain_glm hℰ_open).mem_nhds hη)).of_le le_top
  have hdiff_d1 : DifferentiableAt ℝ (TauCeti.coordinateDeriv [0] κ₁)
      (EuclideanSpace.single 0 η) := by
    rw [show TauCeti.coordinateDeriv [0] κ₁ =
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single (0 : Fin 1) 1)) ∘ fderiv ℝ κ₁ from
      funext fun x ↦ by rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]; rfl]
    exact (ContinuousLinearMap.apply ℝ ℝ _).differentiableAt.comp _
      ((hcd2_1.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
  rw [hderiv1.deriv_eq, deriv_comp_singleZero hdiff_d1, TauCeti.coordinateDeriv_cons,
    TauCeti.coordinateDeriv_nil, ← TauCeti.coordinateDeriv_cons]
  obtain ⟨_, _, _, hpd⟩ := hpt1 (EuclideanSpace.single 0 η) hη
  have hquad := hpd.dotProduct_mulVec_pos (x := fun _ : Fin 1 ↦ (1 : ℝ)) fun h0 ↦ by
    have := congrFun h0 0; norm_num at this
  simpa [dotProduct, Matrix.mulVec, coordHessian_apply] using hquad

end GlmCumulantRegularity

/-! ### 2. Kallenberg Theorem 4.23: strong law converse for i.i.d. random variables -/

section KallenbergStrongLaw

private lemma iIndepSet_preimage {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : ℕ → Ω → ℝ} (hindep : iIndepFun Z P) {B : ℕ → Set ℝ}
    (hB : ∀ n, MeasurableSet (B n)) : iIndepSet (fun n ↦ Z n ⁻¹' B n) P := by
  rw [iIndepSet_iff]; intro s f hf; refine hindep.meas_biInter fun i hi ↦ ?_
  have hle : MeasurableSpace.generateFrom {Z i ⁻¹' B i} ≤
      MeasurableSpace.comap (Z i) inferInstance :=
    MeasurableSpace.generateFrom_le fun t ht ↦ by
      rcases Set.mem_singleton_iff.mp ht with rfl; exact ⟨B i, hB i, rfl⟩
  exact hle _ (hf i hi)

/-- **Kallenberg Theorem 4.23**: if `Z : ℕ → Ω → ℝ` are measurable, mutually independent, and
identically distributed, and their sample averages `n⁻¹ ∑_{i < n} Z_i(ω)` converge almost surely to
a finite constant `c`, then `Z 0` is integrable and `∫ ω, Z 0 ω ∂P = c`. -/
theorem integrable_and_integral_eq_of_iid_tendsto_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : ℕ → Ω → ℝ} {c : ℝ} (hZ : ∀ i, Measurable (Z i))
    (hindep : iIndepFun Z P) (hident : ∀ i, IdentDistrib (Z i) (Z 0) P P)
    (hlim : ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Z i ω) atTop (𝓝 c)) :
    Integrable (Z 0) P ∧ ∫ ω, Z 0 ω ∂P = c := by
  have hprob : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hZ_div_lim : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ Z n ω / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    refine hlim.mono fun ω hω ↦ ?_
    have hratio : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
      have h1 : (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) =
          fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 1) := by
        ext n; have hn : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hn]; ring
      have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      rw [h1]; simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
    have hdiff := (hω.comp (tendsto_add_atTop_nat 1)).sub (hratio.mul hω)
    rw [one_mul, sub_self] at hdiff
    refine hdiff.congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have hn0' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
      simp only [Function.comp_apply, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
      field_simp [hn1, hn0']; ring
  let B : ℕ → Set ℝ := fun n ↦ {x : ℝ | (n : ℝ) ≤ |x|}
  have hB_meas : ∀ n, MeasurableSet (B n) := fun n ↦
    measurableSet_le measurable_const continuous_abs.measurable
  let A : ℕ → Set Ω := fun n ↦ Z n ⁻¹' B n
  have hlim_compl : ∀ᵐ ω ∂P, ω ∉ Filter.limsup A atTop := by
    refine hZ_div_lim.mono fun ω hω hmem ↦ ?_
    rw [Filter.mem_limsup_iff_frequently_mem] at hmem
    obtain ⟨n, ⟨hnA, hn_ge⟩, hn_lt⟩ := ((hmem.and_eventually (eventually_ge_atTop 1)).and_eventually
      (Metric.tendsto_nhds.mp hω (1 / 2) (by norm_num))).exists
    have hdiv_ge : 1 / 2 ≤ |Z n ω / ((n : ℝ) + 1)| := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      have h2 : (1 / 2 : ℝ) ≤ (n : ℝ) / ((n : ℝ) + 1) := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
        linarith [Nat.one_le_cast (α := ℝ).mpr hn_ge]
      exact h2.trans (div_le_div_of_nonneg_right hnA (by positivity))
    have hlt_abs : |Z n ω / ((n : ℝ) + 1)| < 1 / 2 := by
      rwa [Real.dist_eq, sub_zero] at hn_lt
    linarith
  have hlimsup_zero : P (Filter.limsup A atTop) = 0 := by
    simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hlim_compl
  have htsum_ne_top : (∑' n : ℕ, P (A n)) ≠ ⊤ := fun htop ↦ by
    have h1 := ProbabilityTheory.measure_limsup_eq_one (fun n ↦ (hZ n) (hB_meas n))
      (iIndepSet_preimage hindep hB_meas) htop
    rw [hlimsup_zero] at h1; exact zero_ne_one h1
  have hA_eq : ∀ n : ℕ, P (A n) = P {ω | (n : ℝ) ≤ |Z 0 ω|} := fun n ↦ by
    have heq := congrArg (fun μ : Measure ℝ ↦ μ (B n)) (hident n).map_eq
    rwa [Measure.map_apply (hZ n) (hB_meas n), Measure.map_apply (hZ 0) (hB_meas n)] at heq
  have htsum_lt : (∑' n : ℕ, P {ω | (n : ℝ) ≤ |Z 0 ω|}) < ⊤ :=
    lt_top_iff_ne_top.mpr (by simpa only [← hA_eq] using htsum_ne_top)
  have hset_meas : ∀ n : ℕ, MeasurableSet {ω' | (n : ℝ) ≤ |Z 0 ω'|} := fun n ↦ (hZ 0) (hB_meas n)
  have hle_tsum : ∀ ω, ENNReal.ofReal |Z 0 ω| ≤
      ∑' n : ℕ, {ω' | (n : ℝ) ≤ |Z 0 ω'|}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := fun ω ↦ by
    set N : ℕ := Nat.floor |Z 0 ω| + 1
    have hsum_eq : ∑ n ∈ Finset.range N,
        ({ω' | (n : ℝ) ≤ |Z 0 ω'|}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω) = (N : ℝ≥0∞) := by
      have h1 : ∀ n ∈ Finset.range N,
          ({ω' | (n : ℝ) ≤ |Z 0 ω'|}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω) = 1 := fun n hn ↦
        Set.indicator_of_mem (((Nat.cast_le (α := ℝ)).mpr
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))).trans (Nat.floor_le (abs_nonneg _))) _
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hN_le : ENNReal.ofReal |Z 0 ω| ≤ (N : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (by exact_mod_cast (Nat.lt_floor_add_one |Z 0 ω|).le)
    exact hN_le.trans (hsum_eq ▸ sum_le_tsum _)
  have hfin_int : HasFiniteIntegral (Z 0) P := by
    rw [HasFiniteIntegral]
    refine (lintegral_mono fun ω ↦ by
      simpa only [Real.eNorm_eq_ofReal_abs] using hle_tsum ω).trans_lt ?_
    rw [lintegral_tsum fun n ↦ (measurable_const.indicator (hset_meas n)).aemeasurable]
    simp_rw [lintegral_indicator (hset_meas _), setLIntegral_one]; exact htsum_lt
  have hint : Integrable (Z 0) P := ⟨(hZ 0).aestronglyMeasurable, hfin_int⟩
  have hslln := ProbabilityTheory.strong_law_ae Z hint (fun _ _ hij ↦ hindep.indepFun hij) hident
  obtain ⟨ω, hω1, hω2⟩ := (hlim.and hslln).exists
  exact ⟨hint, tendsto_nhds_unique (by simpa only [smul_eq_mul] using hω2) hω1⟩

end KallenbergStrongLaw

/-! ### 3. Countable-dense supremum measurability and `theorem:GLMs` -/

section GlmTheorem

/-- For an open nonempty set `E` with compact closure and a dense subset `S`, the supremum of a
function continuous on `closure E` equals its supremum over `S ∩ E`. -/
theorem sSup_image_closure_eq_ciSup {D : ℕ} {E S : Set (EuclideanSpace ℝ (Fin D))}
    {g : EuclideanSpace ℝ (Fin D) → ℝ} (hE_open : IsOpen E) (hE_ne : E.Nonempty)
    (hE_cpt : IsCompact (closure E)) (hS_dense : Dense S) (hg : ContinuousOn g (closure E)) :
    sSup (g '' closure E) = ⨆ q : ↑(S ∩ E), g q.1 := by
  have hSE_sub : S ∩ E ⊆ closure E := Set.inter_subset_right.trans subset_closure
  have hSE_ne : (S ∩ E).Nonempty :=
    Set.inter_comm E S ▸ hS_dense.inter_open_nonempty E hE_open hE_ne
  have : Nonempty ↑(S ∩ E) := hSE_ne.to_subtype
  have hcl_eq : closure E ⊆ closure (S ∩ E) := by
    refine closure_minimal ?_ isClosed_closure
    have h1 : closure S ∩ E ⊆ closure (S ∩ E) := hE_open.closure_inter
    rwa [hS_dense.closure_eq, Set.univ_inter] at h1
  have hbdd_cl : BddAbove (g '' closure E) := (hE_cpt.image_of_continuousOn hg).bddAbove
  have hbdd_SE : BddAbove (Set.range fun q : ↑(S ∩ E) ↦ g q.1) :=
    hbdd_cl.mono (by rintro _ ⟨q, rfl⟩; exact ⟨q.1, hSE_sub q.2, rfl⟩)
  refine le_antisymm ?_ (ciSup_le fun q ↦ le_csSup hbdd_cl ⟨q.1, hSE_sub q.2, rfl⟩)
  refine csSup_le (hE_ne.mono subset_closure |>.image g) ?_
  rintro _ ⟨θ, hθ, rfl⟩
  obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp (hcl_eq hθ)
  have hgu_lim : Tendsto (fun n ↦ g (u n)) atTop (𝓝 (g θ)) :=
    (hg θ hθ).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hu_lim, Filter.Eventually.of_forall fun n ↦ hSE_sub (hu_mem n)⟩)
  exact le_of_tendsto hgu_lim (Filter.Eventually.of_forall fun n ↦ le_ciSup hbdd_SE ⟨u n, hu_mem n⟩)

private lemma contDiffAt_top_deriv {κ : ℝ → ℝ} {η : ℝ} (h : ContDiffAt ℝ ⊤ κ η) :
    ContDiffAt ℝ ⊤ (deriv κ) η :=
  (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp η
    (h.fderiv_right (m := ⊤) (by simp))

private lemma hasFDerivAt_inner_const {D : ℕ} (x θ : EuclideanSpace ℝ (Fin D)) :
    HasFDerivAt (fun η ↦ ⟪η, x⟫_ℝ) (innerSL ℝ x) θ := by
  rw [show (fun η : EuclideanSpace ℝ (Fin D) ↦ ⟪η, x⟫_ℝ) = ⇑(innerSL ℝ x) from
    funext fun η ↦ real_inner_comm x η]; exact (innerSL ℝ x).hasFDerivAt

private lemma continuous_inner_right {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) :
    Continuous fun η : EuclideanSpace ℝ (Fin D) ↦ ⟪η, x⟫_ℝ := by
  rw [show (fun η : EuclideanSpace ℝ (Fin D) ↦ ⟪η, x⟫_ℝ) = ⇑(innerSL ℝ x) from
    funext fun η ↦ real_inner_comm x η]; exact (innerSL ℝ x).continuous

private lemma contDiff_inner_right {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) :
    ContDiff ℝ ⊤ fun η : EuclideanSpace ℝ (Fin D) ↦ ⟪η, x⟫_ℝ := by
  rw [show (fun η : EuclideanSpace ℝ (Fin D) ↦ ⟪η, x⟫_ℝ) = ⇑(innerSL ℝ x) from
    funext fun η ↦ real_inner_comm x η]; exact (innerSL ℝ x).contDiff

private lemma hasFDerivAt_avg_comp {D : ℕ} (n : ℕ) {g : ℝ → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin D)} (c : ℕ → ℝ) {θ : EuclideanSpace ℝ (Fin D)}
    (hg : ∀ i, DifferentiableAt ℝ g ⟪θ, x i⟫_ℝ) :
    HasFDerivAt (fun η ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g ⟪η, x i⟫_ℝ * c i)
      ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, (deriv g ⟪θ, x i⟫_ℝ * c i) • innerSL ℝ (x i)) θ := by
  have hcomp : ∀ i, HasFDerivAt (fun η ↦ g ⟪η, x i⟫_ℝ * c i)
      ((deriv g ⟪θ, x i⟫_ℝ * c i) • innerSL ℝ (x i)) θ := fun i ↦
    (((hg i).hasDerivAt.comp_hasFDerivAt θ (hasFDerivAt_inner_const (x i) θ)).mul_const
      (c i)).congr_fderiv (by ext v; simp only [smul_apply, smul_eq_mul]; ring)
  exact (HasFDerivAt.fun_sum fun i _ ↦ hcomp i).const_smul (n : ℝ)⁻¹

private lemma coordinateDeriv_two_glm_fn {𝒴 Ω : Type*} [MeasurableSpace 𝒴] {D : ℕ}
    {ν : Measure 𝒴} {s : 𝒴 → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin D)}
    {Y : ℕ → Ω → 𝒴} {Θ 𝒳 : Set (EuclideanSpace ℝ (Fin D))} (hΘ_open : IsOpen Θ)
    (hκ_cd : ContDiffOn ℝ (⊤ : WithTop ℕ∞) (glmCumulant ν s) (glmDomain ν s))
    (hℰ_open : IsOpen (glmDomain ν s))
    (hdom : ∀ θ ∈ Θ, ∀ x ∈ 𝒳, ⟪θ, x⟫_ℝ ∈ glmDomain ν s) (hX_mem : ∀ i ω, X i ω ∈ 𝒳)
    (n : ℕ) (ω : Ω) {θ : EuclideanSpace ℝ (Fin D)} (hθ : θ ∈ Θ) (k l : Fin D) :
    TauCeti.coordinateDeriv [k, l] (fun η ↦ glmEmpiricalLoss ν s X Y n η ω) θ =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        deriv (deriv (glmCumulant ν s)) ⟪θ, X i ω⟫_ℝ * X i ω k * X i ω l := by
  set κ := glmCumulant ν s
  set sn := (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, s (Y i ω) • X i ω
  have hev : TauCeti.coordinateDeriv [l] (fun η ↦ glmEmpiricalLoss ν s X Y n η ω) =ᶠ[𝓝 θ]
      fun η ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, deriv κ ⟪η, X i ω⟫_ℝ * X i ω l - sn l := by
    filter_upwards [hΘ_open.mem_nhds hθ] with η hη
    have hfn_eq : (fun η' ↦ glmEmpiricalLoss ν s X Y n η' ω) =
        fun η' ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, κ ⟪η', X i ω⟫_ℝ * 1 - ⟪η', sn⟫_ℝ :=
      funext fun η' ↦ by simpa only [mul_one] using glmEmpiricalLoss_eq_sub_inner ν s X Y n η' ω
    have hdiff_i : ∀ i, DifferentiableAt ℝ κ ⟪η, X i ω⟫_ℝ := fun i ↦
      (hκ_cd.contDiffAt (hℰ_open.mem_nhds (hdom η hη (X i ω) (hX_mem i ω)))).differentiableAt
        (by simp)
    have htot := (hasFDerivAt_avg_comp n (x := fun i ↦ X i ω) (fun _ ↦ 1) hdiff_i).fun_sub
      (hasFDerivAt_inner_const sn η)
    rw [hfn_eq, TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil, htot.fderiv]
    simp [sub_apply, smul_apply, innerSL_apply_apply, EuclideanSpace.inner_single_right,
      conj_trivial]
  have hdiff_i : ∀ i, DifferentiableAt ℝ (deriv κ) ⟪θ, X i ω⟫_ℝ := fun i ↦
    (contDiffAt_top_deriv (hκ_cd.contDiffAt
      (hℰ_open.mem_nhds (hdom θ hθ (X i ω) (hX_mem i ω))))).differentiableAt (by simp)
  have htot := (hasFDerivAt_avg_comp n (x := fun i ↦ X i ω) (fun i ↦ X i ω l) hdiff_i).sub_const
    (sn l)
  rw [TauCeti.coordinateDeriv_cons, hev.fderiv_eq, htot.fderiv]
  simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul, innerSL_apply_apply,
    EuclideanSpace.inner_single_right, one_mul, conj_trivial]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by ring)

private lemma coordinateDeriv_three_glm_fn {𝒴 Ω : Type*} [MeasurableSpace 𝒴] {D : ℕ}
    {ν : Measure 𝒴} {s : 𝒴 → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin D)}
    {Y : ℕ → Ω → 𝒴} {Θ 𝒳 : Set (EuclideanSpace ℝ (Fin D))} (hΘ_open : IsOpen Θ)
    (hκ_cd : ContDiffOn ℝ (⊤ : WithTop ℕ∞) (glmCumulant ν s) (glmDomain ν s))
    (hℰ_open : IsOpen (glmDomain ν s))
    (hdom : ∀ θ ∈ Θ, ∀ x ∈ 𝒳, ⟪θ, x⟫_ℝ ∈ glmDomain ν s) (hX_mem : ∀ i ω, X i ω ∈ 𝒳)
    (n : ℕ) (ω : Ω) {θ : EuclideanSpace ℝ (Fin D)} (hθ : θ ∈ Θ) (j k l : Fin D) :
    TauCeti.coordinateDeriv [j, k, l] (fun η ↦ glmEmpiricalLoss ν s X Y n η ω) θ =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        iteratedDeriv 3 (glmCumulant ν s) ⟪θ, X i ω⟫_ℝ * X i ω j * X i ω k * X i ω l := by
  set κ := glmCumulant ν s
  have hev : TauCeti.coordinateDeriv [k, l] (fun η ↦ glmEmpiricalLoss ν s X Y n η ω) =ᶠ[𝓝 θ]
      fun η ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        deriv (deriv κ) ⟪η, X i ω⟫_ℝ * (X i ω k * X i ω l) := by
    filter_upwards [hΘ_open.mem_nhds hθ] with η hη
    simpa only [mul_assoc] using
      coordinateDeriv_two_glm_fn hΘ_open hκ_cd hℰ_open hdom hX_mem n ω hη k l
  have hdiff_i : ∀ i, DifferentiableAt ℝ (deriv (deriv κ)) ⟪θ, X i ω⟫_ℝ := fun i ↦
    (contDiffAt_top_deriv (contDiffAt_top_deriv (hκ_cd.contDiffAt
      (hℰ_open.mem_nhds (hdom θ hθ (X i ω) (hX_mem i ω)))))).differentiableAt (by simp)
  have htot := hasFDerivAt_avg_comp n (x := fun i ↦ X i ω) (fun i ↦ X i ω k * X i ω l) hdiff_i
  rw [TauCeti.coordinateDeriv_cons, hev.fderiv_eq, htot.fderiv]
  simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul, innerSL_apply_apply,
    EuclideanSpace.inner_single_right, one_mul, conj_trivial]
  rw [show iteratedDeriv 3 κ = deriv (deriv (deriv κ)) by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by ring)

/-- **GLM theorem (`theorem:GLMs`)**: for an identifiable 1D exponential family on open
`glmDomain ν s` with convex open `Θ ⊆ ℝ^D`, `⟪θ, x⟫_ℝ ∈ glmDomain ν s` on `Θ × 𝒳`, and i.i.d.
`(X_i, Y_i)` satisfying `coordGradient f θ₀ = 0`, moment bounds for `s(Y₀) • X₀`, `κ(⟪θ, X₀⟫_ℝ)`,
and `sup_{θ ∈ closure E} |κ'''(⟪θ, X₀⟫_ℝ) X₀_j X₀_k X₀_l|`, plus non-degeneracy of `X₀`, a.s.
`glmEmpiricalLoss` and `glmPopulationLoss` satisfy the hypotheses of `altogether_of_convex`. -/
theorem glm_satisfies_altogether {𝒴 Ω : Type*} [MeasurableSpace 𝒴] [MeasurableSpace Ω] {D : ℕ}
    {ν : Measure 𝒴} {s : 𝒴 → ℝ} {𝒳 Θ E : Set (EuclideanSpace ℝ (Fin D))} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → EuclideanSpace ℝ (Fin D)} {Y : ℕ → Ω → 𝒴}
    {θ₀ : EuclideanSpace ℝ (Fin D)} (hs : Measurable s) (hΘ_open : IsOpen Θ)
    (hΘ_conv : Convex ℝ Θ) (hℰ_open : IsOpen (glmDomain ν s))
    (hQ_inj : Set.InjOn (fun η ↦ expFamilyMeasure ν (glmCanonicalStat s)
      (EuclideanSpace.single 0 η)) (glmDomain ν s))
    (hdom : ∀ θ ∈ Θ, ∀ x ∈ 𝒳, ⟪θ, x⟫_ℝ ∈ glmDomain ν s) (hX_mem : ∀ i ω, X i ω ∈ 𝒳)
    (hX_meas : ∀ i, Measurable (X i)) (hY_meas : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hgrad₀ : coordGradient (glmPopulationLoss ν s P (X 0) (Y 0)) θ₀ = 0)
    (hsXY_int : Integrable (fun ω ↦ s (Y 0 ω) • X 0 ω) P)
    (hκ_int : ∀ θ ∈ Θ, Integrable (fun ω ↦ glmCumulant ν s ⟪θ, X 0 ω⟫_ℝ) P)
    (hX_nondeg : ∀ a : EuclideanSpace ℝ (Fin D), (∀ᵐ ω ∂P, ⟪a, X 0 ω⟫_ℝ = 0) → a = 0)
    (hE_ball : ∃ c : EuclideanSpace ℝ (Fin D), ∃ r > 0, E = Metric.ball c r) (hθ₀_E : θ₀ ∈ E)
    (hE_sub : closure E ⊆ Θ) (h3_int : ∀ j k l : Fin D, Integrable (fun ω ↦ sSup
      ((fun θ ↦ |iteratedDeriv 3 (glmCumulant ν s) ⟪θ, X 0 ω⟫_ℝ * X 0 ω j * X 0 ω k *
        X 0 ω l|) '' closure E)) P) :
    let f_n := glmEmpiricalLoss ν s X Y
    let f := glmPopulationLoss ν s P (X 0) (Y 0)
    ∀ᵐ ω ∂P,
      (∀ n, Measurable (fun θ ↦ f_n n θ ω)) ∧ (∀ n, ContDiffOn ℝ 3 (fun θ ↦ f_n n θ ω) E) ∧
      (∀ n, ConvexOn ℝ Θ (fun θ ↦ f_n n θ ω)) ∧
      (∀ θ ∈ Θ, Tendsto (fun n ↦ f_n n θ ω) atTop (𝓝 (f θ))) ∧ coordGradient f θ₀ = 0 ∧
      (coordHessian f θ₀).PosDef ∧
      (∃ C : ℝ, ∀ n, ∀ θ ∈ E, frobeniusNormThree (fun η ↦ f_n n η ω) θ ≤ C) := by
  set κ := glmCumulant ν s
  set f_n := glmEmpiricalLoss ν s X Y
  set f := glmPopulationLoss ν s P (X 0) (Y 0)
  set s₀ := ∫ ω, s (Y 0 ω) • X 0 ω ∂P
  rcases hE_ball with ⟨c_E, r_E, _, hE_eq⟩
  have hE_open : IsOpen E := hE_eq ▸ Metric.isOpen_ball
  have hE_bdd : Bornology.IsBounded E := hE_eq ▸ Metric.isBounded_ball
  have hE_conv : Convex ℝ E := hE_eq ▸ convex_ball c_E r_E
  have hE_Θ : E ⊆ Θ := subset_closure.trans hE_sub
  have hθ₀ : θ₀ ∈ Θ := hE_Θ hθ₀_E
  obtain ⟨hκ_cd, hκ_conv, hκ_pos⟩ := contDiffOn_and_convexOn_glmCumulant hs hℰ_open hQ_inj
  have hκ_meas : Measurable κ := by
    classical
    have hκ_off : ∀ η ∉ glmDomain ν s, κ η = 0 := fun η hη ↦ by
      simp only [κ, glmCumulant_apply, expFamilyCumulant_def]
      simp only [mem_glmDomain_iff, mem_expFamilyDomain_iff, not_and, not_not] at hη
      by_cases h0 : expFamilyPartition ν (glmCanonicalStat s) (EuclideanSpace.single 0 η) = 0
      · simp [h0]
      · simp [hη h0]
    rw [show κ = (glmDomain ν s).piecewise κ (fun _ ↦ (0 : ℝ)) from
      funext fun η ↦ by by_cases h : η ∈ glmDomain ν s <;> simp [Set.piecewise, h, hκ_off]]
    exact hκ_cd.continuousOn.measurable_piecewise continuousOn_const hℰ_open.measurableSet
  have hf_eq : ∀ θ ∈ Θ, f θ = (∫ ω, κ ⟪θ, X 0 ω⟫_ℝ ∂P) - ⟪θ, s₀⟫_ℝ := fun θ hθ ↦
    glmPopulationLoss_eq_sub_inner ν s P hsXY_int θ (hκ_int θ hθ)
  have hf_conv : ConvexOn ℝ Θ f := by
    refine ⟨hΘ_conv, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hmem := hΘ_conv hx hy ha hb hab
    rw [hf_eq _ hmem, hf_eq _ hx, hf_eq _ hy]
    have hmono : (∫ ω, κ ⟪a • x + b • y, X 0 ω⟫_ℝ ∂P) ≤
        a * (∫ ω, κ ⟪x, X 0 ω⟫_ℝ ∂P) + b * (∫ ω, κ ⟪y, X 0 ω⟫_ℝ ∂P) := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add ((hκ_int _ hx).const_mul a) ((hκ_int _ hy).const_mul b)]
      refine integral_mono (hκ_int _ hmem)
        (((hκ_int _ hx).const_mul a).add ((hκ_int _ hy).const_mul b)) fun ω ↦ by
        simpa only [inner_add_left, inner_smul_left, RCLike.conj_to_real, smul_eq_mul] using
          hκ_conv.2 (hdom x hx (X 0 ω) (hX_mem 0 ω)) (hdom y hy (X 0 ω) (hX_mem 0 ω)) ha hb hab
    simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, smul_eq_mul] at *; linarith
  have hf_cont : ContinuousOn f Θ := hf_conv.continuousOn hΘ_open
  have hXY_meas : ∀ i, Measurable (fun ω ↦ (X i ω, Y i ω)) := fun i ↦ (hX_meas i).prodMk (hY_meas i)
  have hslln_sXY := strong_law_ae (fun i ω ↦ s (Y i ω) • X i ω) hsXY_int
    (fun _ _ hij ↦ (hindep.indepFun hij).comp (hs.comp measurable_snd |>.smul measurable_fst)
      (hs.comp measurable_snd |>.smul measurable_fst))
    (fun i ↦ (hident i).comp (hs.comp measurable_snd |>.smul measurable_fst))
  obtain ⟨S, hS_cnt, hS_dense⟩ := TopologicalSpace.exists_countable_dense (EuclideanSpace ℝ (Fin D))
  have hC_cnt : Countable ↑(S ∩ Θ) := (hS_cnt.mono Set.inter_subset_left).to_subtype
  have hC_dense : Θ ⊆ closure (S ∩ Θ) := by
    have h1 : closure S ∩ Θ ⊆ closure (S ∩ Θ) := hΘ_open.closure_inter
    rwa [hS_dense.closure_eq, Set.univ_inter] at h1
  have hslln_C : ∀ᵐ ω ∂P, ∀ θ : ↑(S ∩ Θ),
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, κ ⟪θ.1, X i ω⟫_ℝ) atTop
        (𝓝 (∫ ω', κ ⟪θ.1, X 0 ω'⟫_ℝ ∂P)) := by
    refine ae_all_iff.mpr fun θ ↦ ?_
    have hφ : Measurable (fun p : EuclideanSpace ℝ (Fin D) × 𝒴 ↦ κ ⟪θ.1, p.1⟫_ℝ) :=
      hκ_meas.comp ((innerSL ℝ θ.1).continuous.measurable.comp measurable_fst)
    simpa only [smul_eq_mul] using strong_law_ae (fun i ω ↦ κ ⟪θ.1, X i ω⟫_ℝ)
      (hκ_int θ.1 θ.2.2) (fun _ _ hij ↦ (hindep.indepFun hij).comp hφ hφ)
      fun i ↦ (hident i).comp hφ
  let W : Fin D → Fin D → Fin D → ℕ → Ω → ℝ := fun j k l i ω ↦
    sSup ((fun θ ↦ |iteratedDeriv 3 κ ⟪θ, X i ω⟫_ℝ * X i ω j * X i ω k * X i ω l|) '' closure E)
  have hκ3_meas : Measurable (iteratedDeriv 3 κ) := by
    rw [iteratedDeriv_succ]; exact measurable_deriv _
  have hκ3_cont : ContinuousOn (iteratedDeriv 3 κ) (glmDomain ν s) :=
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 3 ↦ ℝ) ℝ
      (fun _ ↦ 1)).continuous.comp_continuousOn
      (ContinuousOn.continuousOn_iteratedFDeriv hκ_cd hℰ_open (by simp))).congr
      fun η _ ↦ iteratedDeriv_eq_iteratedFDeriv.symm
  have hW_cont : ∀ j k l i ω, ContinuousOn (fun θ ↦
      |iteratedDeriv 3 κ ⟪θ, X i ω⟫_ℝ * X i ω j * X i ω k * X i ω l|) (closure E) :=
    fun j k l i ω ↦ ContinuousOn.abs (((((hκ3_cont.comp (continuous_inner_right _).continuousOn
      fun θ hθ ↦ hdom θ (hE_sub hθ) (X i ω) (hX_mem i ω)).mul continuousOn_const).mul
        continuousOn_const).mul continuousOn_const))
  have hslln_W : ∀ᵐ ω ∂P, ∀ j k l : Fin D, ∃ C : ℝ, ∀ n : ℕ,
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, W j k l i ω ≤ C := by
    refine ae_all_iff.mpr fun j ↦ ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun l ↦ ?_
    have hCE_cnt : Countable ↑(S ∩ E) := (hS_cnt.mono Set.inter_subset_left).to_subtype
    let gW : EuclideanSpace ℝ (Fin D) × 𝒴 → ℝ := fun p ↦
      ⨆ q : ↑(S ∩ E), |iteratedDeriv 3 κ ⟪q.1, p.1⟫_ℝ * p.1 j * p.1 k * p.1 l|
    have hgW_meas : Measurable gW := Measurable.iSup fun q ↦ by
      have hc (r : Fin D) : Measurable fun p : EuclideanSpace ℝ (Fin D) × 𝒴 ↦ p.1 r :=
        (EuclideanSpace.proj (𝕜 := ℝ) r).continuous.measurable.comp measurable_fst
      exact continuous_abs.measurable.comp
        ((((hκ3_meas.comp ((innerSL ℝ q.1).continuous.measurable.comp measurable_fst)).mul
          (hc j)).mul (hc k)).mul (hc l))
    have hW_eq : ∀ i ω, W j k l i ω = gW (X i ω, Y i ω) := fun i ω ↦
      sSup_image_closure_eq_ciSup hE_open ⟨θ₀, hθ₀_E⟩ hE_bdd.isCompact_closure hS_dense
        (hW_cont j k l i ω)
    have hslln := strong_law_ae (fun i ω ↦ gW (X i ω, Y i ω))
      (by simpa only [← hW_eq 0] using h3_int j k l)
      (fun _ _ hij ↦ (hindep.indepFun hij).comp hgW_meas hgW_meas) fun i ↦ (hident i).comp hgW_meas
    exact hslln.mono fun ω hω ↦
      let ⟨C, hC⟩ := (isBounded_range_of_tendsto _
        (by simpa only [smul_eq_mul, ← hW_eq] using hω)).bddAbove
      ⟨C, fun n ↦ hC ⟨n, rfl⟩⟩
  have hω_det : ∀ᵐ ω ∂P,
      (∀ n, Measurable (fun θ ↦ f_n n θ ω)) ∧ (∀ n, ContDiffOn ℝ 3 (fun θ ↦ f_n n θ ω) E) ∧
      (∀ n, ConvexOn ℝ Θ (fun θ ↦ f_n n θ ω)) ∧
      (∀ θ ∈ Θ, Tendsto (fun n ↦ f_n n θ ω) atTop (𝓝 (f θ))) ∧
      (∃ C : ℝ, ∀ n, ∀ θ ∈ E, frobeniusNormThree (fun η ↦ f_n n η ω) θ ≤ C) := by
    filter_upwards [hslln_sXY, hslln_C, hslln_W] with ω hω_sXY hω_C hω_W
    have hfn_eq : ∀ n, (fun θ ↦ f_n n θ ω) = fun θ ↦
        (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, κ ⟪θ, X i ω⟫_ℝ -
          ⟪θ, (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, s (Y i ω) • X i ω⟫_ℝ :=
      fun n ↦ funext fun θ ↦ glmEmpiricalLoss_eq_sub_inner ν s X Y n θ ω
    have hω_meas : ∀ n, Measurable (fun θ ↦ f_n n θ ω) := fun n ↦ by
      rw [hfn_eq n]
      exact ((Finset.measurable_sum _ fun i _ ↦
        hκ_meas.comp (continuous_inner_right (X i ω)).measurable).const_mul _).sub
        (continuous_inner_right _).measurable
    have hω_cd : ∀ n, ContDiffOn ℝ 3 (fun θ ↦ f_n n θ ω) E := fun n ↦ by
      rw [hfn_eq n]
      exact (contDiffOn_const.mul (ContDiffOn.sum fun i _ ↦
        (hκ_cd.comp (contDiff_inner_right (X i ω)).contDiffOn
          fun θ hθ ↦ hdom θ (hE_Θ hθ) (X i ω) (hX_mem i ω)).of_le le_top)).sub
        ((contDiff_inner_right _).contDiffOn.of_le le_top)
    have hω_conv : ∀ n, ConvexOn ℝ Θ (fun θ ↦ f_n n θ ω) := fun n ↦ by
      rw [hfn_eq n]
      have hsum_conv : ConvexOn ℝ Θ (fun θ ↦ ∑ i ∈ Finset.range n, κ ⟪θ, X i ω⟫_ℝ) := by
        refine ⟨hΘ_conv, fun x hx y hy a b ha hb hab ↦ ?_⟩
        calc ∑ i ∈ Finset.range n, κ ⟪a • x + b • y, X i ω⟫_ℝ
            ≤ ∑ i ∈ Finset.range n, (a * κ ⟪x, X i ω⟫_ℝ + b * κ ⟪y, X i ω⟫_ℝ) :=
              Finset.sum_le_sum fun i _ ↦ by
                simpa only [inner_add_left, inner_smul_left, RCLike.conj_to_real, smul_eq_mul]
                  using hκ_conv.2 (hdom x hx (X i ω) (hX_mem i ω))
                    (hdom y hy (X i ω) (hX_mem i ω)) ha hb hab
          _ = a • (∑ i ∈ Finset.range n, κ ⟪x, X i ω⟫_ℝ) +
                b • (∑ i ∈ Finset.range n, κ ⟪y, X i ω⟫_ℝ) := by
              simp only [smul_eq_mul, Finset.mul_sum, Finset.sum_add_distrib]
      have hl : (fun θ : EuclideanSpace ℝ (Fin D) ↦
          ⟪θ, (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, s (Y i ω) • X i ω⟫_ℝ) =
            (innerSL ℝ ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, s (Y i ω) • X i ω)).toLinearMap :=
        funext fun θ ↦ real_inner_comm _ θ
      exact (hsum_conv.smul (by positivity)).sub (hl ▸ LinearMap.concaveOn _ hΘ_conv)
    have hω_lim : ∀ θ ∈ Θ, Tendsto (fun n ↦ f_n n θ ω) atTop (𝓝 (f θ)) := by
      have hC_lim : ∀ θ ∈ S ∩ Θ, Tendsto (fun n ↦ f_n n θ ω) atTop (𝓝 (f θ)) := fun θ hθ ↦ by
        have hsub := (hω_C ⟨θ, hθ⟩).sub ((tendsto_const_nhds (x := θ)).inner hω_sXY)
        rw [← hf_eq θ hθ.2] at hsub
        exact hsub.congr fun n ↦ (glmEmpiricalLoss_eq_sub_inner ν s X Y n θ ω).symm
      obtain ⟨g, _, _, hpt, _, huniq⟩ := ConvexOn.tendsto_of_tendsto_dense hΘ_open
        Set.inter_subset_right hC_dense hω_conv hC_lim
      intro θ hθ; rw [huniq f hf_cont (fun _ _ ↦ rfl) θ hθ]; exact hpt θ hθ
    have hω_frob : ∃ C : ℝ, ∀ n, ∀ θ ∈ E, frobeniusNormThree (fun η ↦ f_n n η ω) θ ≤ C := by
      choose C3 hC3 using hω_W
      refine ⟨Real.sqrt (∑ j : Fin D, ∑ k : Fin D, ∑ l : Fin D, (max (C3 j k l) 0) ^ 2),
        fun n θ hθ ↦ ?_⟩
      rw [frobeniusNormThree_apply]
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦
        Finset.sum_le_sum fun l _ ↦ ?_)
      have hbd_jkl : |TauCeti.coordinateDeriv [j, k, l] (fun η ↦ f_n n η ω) θ| ≤
          max (C3 j k l) 0 := by
        rw [coordinateDeriv_three_glm_fn (Y := Y) hΘ_open hκ_cd hℰ_open hdom hX_mem n ω
          (hE_Θ hθ) j k l, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
        have hsum_le : |∑ i ∈ Finset.range n,
            iteratedDeriv 3 κ ⟪θ, X i ω⟫_ℝ * X i ω j * X i ω k * X i ω l| ≤
            ∑ i ∈ Finset.range n, W j k l i ω :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
            le_csSup (hE_bdd.isCompact_closure.image_of_continuousOn
              (hW_cont j k l i ω)).bddAbove ⟨θ, subset_closure hθ, rfl⟩)
        exact (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (Nat.cast_nonneg n))).trans
          ((hC3 j k l n).trans (le_max_left _ _))
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hbd_jkl 2
    exact ⟨hω_meas, hω_cd, hω_conv, hω_lim, hω_frob⟩
  have hf_c2_and_hess : ContDiffOn ℝ 2 f E ∧
      ∀ᵐ ω ∂P, Tendsto (fun n ↦ coordHessian (fun θ ↦ f_n n θ ω) θ₀) atTop
        (𝓝 (coordHessian f θ₀)) := by
    obtain ⟨ω₀, _, hω₀_cd, _, hω₀_lim, hω₀_frob⟩ := hω_det.exists
    refine ⟨(regular_convergence_coord_of_contDiffOn_three hE_open hE_conv hE_bdd hω₀_cd
      (fun θ hθ ↦ hω₀_lim θ (hE_Θ hθ)) hω₀_frob).1,
      hω_det.mono fun ω ⟨_, hω_cd, _, hω_lim, hω_frob⟩ ↦
        (regular_convergence_coord_of_contDiffOn_three hE_open hE_conv hE_bdd hω_cd
          (fun θ hθ ↦ hω_lim θ (hE_Θ hθ)) hω_frob).2.2.2.1.tendsto_at hθ₀_E⟩
  have hf_symm : (coordHessian f θ₀).IsSymm :=
    isSymm_coordHessian (hf_c2_and_hess.1.contDiffAt (hE_open.mem_nhds hθ₀_E))
  have hκ2_meas : Measurable (deriv (deriv κ)) := measurable_deriv _
  have hhess_int : ∀ j k : Fin D,
      Integrable (fun ω ↦ deriv (deriv κ) ⟪θ₀, X 0 ω⟫_ℝ * X 0 ω j * X 0 ω k) P ∧
        ∫ ω, deriv (deriv κ) ⟪θ₀, X 0 ω⟫_ℝ * X 0 ω j * X 0 ω k ∂P = coordHessian f θ₀ j k := by
    intro j k
    let φ : EuclideanSpace ℝ (Fin D) × 𝒴 → ℝ :=
      fun p ↦ deriv (deriv κ) ⟪θ₀, p.1⟫_ℝ * p.1 j * p.1 k
    have hφ_meas : Measurable φ := by
      have hc (r : Fin D) : Measurable fun p : EuclideanSpace ℝ (Fin D) × 𝒴 ↦ p.1 r :=
        (EuclideanSpace.proj (𝕜 := ℝ) r).continuous.measurable.comp measurable_fst
      exact ((hκ2_meas.comp ((innerSL ℝ θ₀).continuous.measurable.comp measurable_fst)).mul
        (hc j)).mul (hc k)
    refine integrable_and_integral_eq_of_iid_tendsto_ae (fun i ↦ hφ_meas.comp (hXY_meas i))
      (hindep.comp (fun _ ↦ φ) (fun _ ↦ hφ_meas)) (fun i ↦ (hident i).comp hφ_meas) ?_
    refine hf_c2_and_hess.2.mono fun ω hω ↦ (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hω j) k).congr
      fun n ↦ ?_
    rw [coordHessian_apply, coordinateDeriv_two_glm_fn hΘ_open hκ_cd hℰ_open hdom hX_mem n ω
      hθ₀ j k]; rfl
  have hf_pd : (coordHessian f θ₀).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hf_symm)
      fun a ha ↦ ?_
    set v : EuclideanSpace ℝ (Fin D) := WithLp.toLp 2 a
    have hv_ne : v ≠ 0 := fun hv0 ↦ ha (congrArg WithLp.ofLp hv0)
    let g : Ω → ℝ := fun ω ↦ deriv (deriv κ) ⟪θ₀, X 0 ω⟫_ℝ * ⟪v, X 0 ω⟫_ℝ ^ 2
    have hg_eq : g = fun ω ↦ ∑ j : Fin D, ∑ k : Fin D,
        a j * a k * (deriv (deriv κ) ⟪θ₀, X 0 ω⟫_ℝ * X 0 ω j * X 0 ω k) := by
      ext ω
      have hv_inner : ⟪v, X 0 ω⟫_ℝ = ∑ j : Fin D, a j * X 0 ω j := by
        rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun j _ ↦ by simp [v, mul_comm]
      dsimp only [g]; rw [hv_inner, sq, Finset.sum_mul, Finset.mul_sum]; simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    have hsum_int : ∀ j : Fin D, Integrable (fun ω ↦
        ∑ k : Fin D, a j * a k * (deriv (deriv κ) ⟪θ₀, X 0 ω⟫_ℝ * X 0 ω j * X 0 ω k)) P :=
      fun j ↦ integrable_finsetSum _ fun k _ ↦ (hhess_int j k).1.const_mul (a j * a k)
    have hg_int : Integrable g P := by rw [hg_eq]; exact integrable_finsetSum _ fun j _ ↦ hsum_int j
    have hg_int_eq : star a ⬝ᵥ ((coordHessian f θ₀) *ᵥ a) = ∫ ω, g ω ∂P := by
      rw [hg_eq, integral_finsetSum _ fun j _ ↦ hsum_int j]
      simp only [dotProduct, Matrix.mulVec, star_trivial, Pi.star_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_finsetSum _ fun k _ ↦ (hhess_int j k).1.const_mul (a j * a k)]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [integral_const_mul, (hhess_int j k).2]; ring
    have hg_nonneg : ∀ ω, 0 ≤ g ω := fun ω ↦
      mul_nonneg (hκ_pos ⟪θ₀, X 0 ω⟫_ℝ (hdom θ₀ hθ₀ (X 0 ω) (hX_mem 0 ω))).le (sq_nonneg _)
    rw [hg_int_eq]
    by_contra hnot
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall hg_nonneg)
      hg_int).mp (le_antisymm (not_lt.mp hnot) (integral_nonneg hg_nonneg))
    have hae_in : ∀ᵐ ω ∂P, ⟪v, X 0 ω⟫_ℝ = 0 := hae0.mono fun ω hω ↦
      sq_eq_zero_iff.mp ((mul_eq_zero.mp hω).resolve_left
        (hκ_pos ⟪θ₀, X 0 ω⟫_ℝ (hdom θ₀ hθ₀ (X 0 ω) (hX_mem 0 ω))).ne')
    exact hv_ne (hX_nondeg v hae_in)
  filter_upwards [hω_det] with ω ⟨h1, h2, h3, h4, h5⟩
  exact ⟨h1, h2, h3, h4, hgrad₀, hf_pd, h5⟩

/-- **GLM Bernstein–von Mises, Laplace, and concentration**: under `glm_satisfies_altogether` and
a Lebesgue prior density `π` on `Θ` continuous and positive at `θ₀`, almost surely the GLM
posterior exhibits stationary convergence, concentration, Laplace approximation, and normality. -/
theorem glm_bvm_laplace_and_concentration {𝒴 Ω : Type*} [MeasurableSpace 𝒴] [MeasurableSpace Ω]
    {D : ℕ} {ν : Measure 𝒴} {s : 𝒴 → ℝ} {𝒳 Θ E : Set (EuclideanSpace ℝ (Fin D))} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → EuclideanSpace ℝ (Fin D)} {Y : ℕ → Ω → 𝒴}
    {θ₀ : EuclideanSpace ℝ (Fin D)} {π : EuclideanSpace ℝ (Fin D) → ℝ} (hs : Measurable s)
    (hΘ_open : IsOpen Θ) (hΘ_conv : Convex ℝ Θ) (hℰ_open : IsOpen (glmDomain ν s))
    (hQ_inj : Set.InjOn (fun η ↦ expFamilyMeasure ν (glmCanonicalStat s)
      (EuclideanSpace.single 0 η)) (glmDomain ν s))
    (hdom : ∀ θ ∈ Θ, ∀ x ∈ 𝒳, ⟪θ, x⟫_ℝ ∈ glmDomain ν s) (hX_mem : ∀ i ω, X i ω ∈ 𝒳)
    (hX_meas : ∀ i, Measurable (X i)) (hY_meas : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hgrad₀ : coordGradient (glmPopulationLoss ν s P (X 0) (Y 0)) θ₀ = 0)
    (hsXY_int : Integrable (fun ω ↦ s (Y 0 ω) • X 0 ω) P)
    (hκ_int : ∀ θ ∈ Θ, Integrable (fun ω ↦ glmCumulant ν s ⟪θ, X 0 ω⟫_ℝ) P)
    (hX_nondeg : ∀ a : EuclideanSpace ℝ (Fin D), (∀ᵐ ω ∂P, ⟪a, X 0 ω⟫_ℝ = 0) → a = 0)
    (hE_ball : ∃ c : EuclideanSpace ℝ (Fin D), ∃ r > 0, E = Metric.ball c r) (hθ₀_E : θ₀ ∈ E)
    (hE_sub : closure E ⊆ Θ) (h3_int : ∀ j k l : Fin D, Integrable (fun ω ↦ sSup
      ((fun θ ↦ |iteratedDeriv 3 (glmCumulant ν s) ⟪θ, X 0 ω⟫_ℝ * X 0 ω j * X 0 ω k *
        X 0 ω l|) '' closure E)) P)
    (hπ_meas : Measurable π) (hπ_nn : ∀ θ ∈ Θ, 0 ≤ π θ) (hπ_int1 : ∫ θ in Θ, π θ = 1)
    (hπ_cont : ContinuousAt π θ₀) (hπ_pos : 0 < π θ₀) :
    ∀ᵐ ω ∂P, AltogetherAsymptotics Θ E θ₀ π
      (fun n θ ↦ glmEmpiricalLoss ν s X Y n θ ω) (glmPopulationLoss ν s P (X 0) (Y 0)) := by
  rcases hE_ball with ⟨c_E, r_E, hr_E, rfl⟩
  filter_upwards [glm_satisfies_altogether hs hΘ_open hΘ_conv hℰ_open hQ_inj hdom hX_mem hX_meas
    hY_meas hindep hident hgrad₀ hsXY_int hκ_int hX_nondeg ⟨c_E, r_E, hr_E, rfl⟩ hθ₀_E
    hE_sub h3_int] with ω ⟨hmeas, hcd, hconv, hlim, hgrad, hpd, hf3⟩
  exact altogether_of_convex hΘ_open.measurableSet (subset_closure.trans hE_sub)
    Metric.isOpen_ball Metric.isBounded_ball hθ₀_E hπ_meas hπ_nn hπ_int1 hπ_cont hπ_pos
    hmeas hcd hlim hpd hf3 hconv hgrad

end GlmTheorem

end Papers.arxiv_1907_09611

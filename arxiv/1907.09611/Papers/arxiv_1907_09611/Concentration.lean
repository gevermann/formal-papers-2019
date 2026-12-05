module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jeffrey W. Miller, "Asymptotic normality, concentration, and coverage of generalized posteriors",
arXiv:1907.09611 (v2), https://arxiv.org/abs/1907.09611v2. Original paper copyright (c) 2019-2021
Jeffrey W. Miller, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Convex.UniformConvergence
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Analysis.Calculus.CoordinateDeriv

import PaperLib.Analysis.Calculus.RegularConvergence
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Posterior concentration of generalized posteriors

This module formalizes deterministic posterior concentration results for generalized posteriors
`Π_n(dθ) = z_n⁻¹ exp(-n f_n(θ)) μ(dθ)` from Jeffrey W. Miller, *Asymptotic normality,
concentration, and coverage of generalized posteriors* (`arXiv:1907.09611`, v2). Given a prior
probability measure `μ` and measurable loss functions `f_n : ℕ → Θ → ℝ` with finite partition
integrals `z_n < ∞` converging pointwise to `f`, concentration on sublevel neighborhoods
`{θ | f θ < f θ₀ + ε}` follows from positive prior mass on sublevel sets together with an
extended-real lower-bound gap `(f θ₀ : EReal) < liminf_n ⨅ θ ∈ A_εᶜ, (f_n n θ : EReal)`. On metric
Borel parameter spaces, sufficient conditions for concentration on open metric balls around `θ₀`
are established via continuity at `θ₀` and exterior `liminf` gaps, equicontinuity on compact
neighborhoods, global compactness, and segmentwise convexity on subsets of `ℝ^D`.

## Main declarations
* `posteriorPartitionLIntegral`, `generalizedPosteriorMeasure`, `posteriorPartitionLIntegral_pos`,
  `isProbabilityMeasure_generalizedPosteriorMeasure`: partition integral `z_n` and normalized
  generalized posterior probability measure `Π_n`.
* `coe_lt_liminf_biInf_iff`: extended-real characterization of strict `liminf` gaps of
  `⨅ θ ∈ s, (f_n n θ : EReal)` without empty-set or unbounded-below junk values.
* `tendsto_generalizedPosteriorMeasure_sublevel`: concentration of generalized posteriors on
  sublevel sets `{θ | f θ < f θ₀ + ε}`.
* `posDef_coordinateDeriv_iff_fderiv_pos`, `strictMin_of_segmentConvexOn_tendsto`,
  `strictMin_of_segmentConvexOn_tendsto_of_posDef`,
  `liminf_iInf_compl_ball_gt_of_segmentConvexOn_tendsto`: strict convexity minimum and exterior
  `liminf` gap for pointwise limits of segmentwise convex functions on `ℝ^D`.
* `tendsto_generalizedPosteriorMeasure_ball_of_continuousAt`,
  `continuousAt_and_liminf_compl_ball_of_equicontinuousOn_compact`,
  `tendsto_generalizedPosteriorMeasure_ball_of_equicontinuousOn_compact`,
  `tendsto_generalizedPosteriorMeasure_ball_of_compactSpace`,
  `continuousAt_and_liminf_compl_ball_of_segmentConvexOn_strictMin`,
  `continuousAt_and_liminf_compl_ball_of_segmentConvexOn_posDef`,
  `tendsto_generalizedPosteriorMeasure_ball_of_segmentConvexOn`: metric-ball posterior concentration
  and implications `2 ⇒ 1`, `3 ⇒ 1`.
* `gaussianShiftedLoss`, `tendsto_generalizedPosteriorMeasure_gaussianShiftedLossWitness`: planar
  Gaussian-prior witness on `EuclideanSpace ℝ (Fin 2)` inhabiting all concentration regimes.

## Source correspondence
* `section:concentration`, `section:concentration-proof` (`arXiv:1907.09611v2`).
* `condition:concentration` — `posteriorPartitionLIntegral`, `generalizedPosteriorMeasure`,
  `posteriorPartitionLIntegral_pos`, `isProbabilityMeasure_generalizedPosteriorMeasure`.
* `theorem:f-balls` — `tendsto_generalizedPosteriorMeasure_sublevel`.
* `lemma:convex-minimum` — `strictMin_of_segmentConvexOn_tendsto`,
  `strictMin_of_segmentConvexOn_tendsto_of_posDef`,
  `liminf_iInf_compl_ball_gt_of_segmentConvexOn_tendsto`.
* `theorem:concentration` — `tendsto_generalizedPosteriorMeasure_ball_of_continuousAt`,
  `continuousAt_and_liminf_compl_ball_of_equicontinuousOn_compact`,
  `tendsto_generalizedPosteriorMeasure_ball_of_equicontinuousOn_compact`,
  `tendsto_generalizedPosteriorMeasure_ball_of_compactSpace`,
  `continuousAt_and_liminf_compl_ball_of_segmentConvexOn_strictMin`,
  `continuousAt_and_liminf_compl_ball_of_segmentConvexOn_posDef`,
  `tendsto_generalizedPosteriorMeasure_ball_of_segmentConvexOn`.

## Formalization Notes
None.
-/

@[expose] public section
noncomputable section

open Convex Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace Papers.arxiv_1907_09611

/-! ### 1. Generalized posterior partition integral and probability measure -/

section GeneralizedPosterior
variable {Θ : Type*} [MeasurableSpace Θ]

/-- Partition integral `z_n = ∫⁻ θ, ENNReal.ofReal (Real.exp (-n * f_n n θ)) ∂μ` of the generalized
posterior associated to a prior measure `μ` and loss sequence `f_n` at index `n`. -/
def posteriorPartitionLIntegral (μ : Measure Θ) (f_n : ℕ → Θ → ℝ) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ θ, ENNReal.ofReal (Real.exp (-(n : ℝ) * f_n n θ)) ∂μ

theorem posteriorPartitionLIntegral_def (μ : Measure Θ) (f_n : ℕ → Θ → ℝ) (n : ℕ) :
    posteriorPartitionLIntegral μ f_n n =
      ∫⁻ θ, ENNReal.ofReal (Real.exp (-(n : ℝ) * f_n n θ)) ∂μ := rfl

@[simp, grind =] theorem posteriorPartitionLIntegral_zero (μ : Measure Θ) (f_n : ℕ → Θ → ℝ) :
    posteriorPartitionLIntegral μ f_n 0 = μ Set.univ := by simp [posteriorPartitionLIntegral]

/-- Generalized posterior measure `Π_n(dθ) = z_n⁻¹ • exp(-n * f_n n θ) μ(dθ)` associated to a prior
measure `μ` and loss sequence `f_n` at index `n`. -/
def generalizedPosteriorMeasure (μ : Measure Θ) (f_n : ℕ → Θ → ℝ) (n : ℕ) : Measure Θ :=
  (posteriorPartitionLIntegral μ f_n n)⁻¹ •
    μ.withDensity (fun θ ↦ ENNReal.ofReal (Real.exp (-(n : ℝ) * f_n n θ)))

theorem generalizedPosteriorMeasure_def (μ : Measure Θ) (f_n : ℕ → Θ → ℝ) (n : ℕ) :
    generalizedPosteriorMeasure μ f_n n = (posteriorPartitionLIntegral μ f_n n)⁻¹ •
      μ.withDensity (fun θ ↦ ENNReal.ofReal (Real.exp (-(n : ℝ) * f_n n θ))) := rfl

@[simp, grind =] theorem generalizedPosteriorMeasure_zero (μ : Measure Θ) [IsProbabilityMeasure μ]
    (f_n : ℕ → Θ → ℝ) : generalizedPosteriorMeasure μ f_n 0 = μ := by
  simp [generalizedPosteriorMeasure]

@[simp, grind =] theorem generalizedPosteriorMeasure_apply (μ : Measure Θ) (f_n : ℕ → Θ → ℝ)
    (n : ℕ) {s : Set Θ} (hs : MeasurableSet s) :
    generalizedPosteriorMeasure μ f_n n s = (posteriorPartitionLIntegral μ f_n n)⁻¹ *
      ∫⁻ θ in s, ENNReal.ofReal (Real.exp (-(n : ℝ) * f_n n θ)) ∂μ := by
  rw [generalizedPosteriorMeasure, smul_apply, smul_eq_mul, withDensity_apply _ hs]

/-- For a probability measure `μ` and measurable `f_n n`, the partition integral
`posteriorPartitionLIntegral μ f_n n` is strictly positive. -/
theorem posteriorPartitionLIntegral_pos (μ : Measure Θ) [IsProbabilityMeasure μ]
    {f_n : ℕ → Θ → ℝ} {n : ℕ} (hf : Measurable (f_n n)) :
    0 < posteriorPartitionLIntegral μ f_n n := by
  rw [posteriorPartitionLIntegral]
  have hmeas : Measurable (fun θ ↦ ENNReal.ofReal (Real.exp (-(n : ℝ) * f_n n θ))) := by fun_prop
  rw [lintegral_pos_iff_support hmeas]
  have hsupp : (Function.support fun θ ↦ ENNReal.ofReal (Real.exp (-(n : ℝ) * f_n n θ))) =
      Set.univ := by ext θ; simp [Real.exp_pos]
  rw [hsupp, measure_univ]; exact zero_lt_one

/-- When `μ` is a probability measure, `f_n n` is measurable, and the partition integral is finite,
`generalizedPosteriorMeasure μ f_n n` is a probability measure. -/
theorem isProbabilityMeasure_generalizedPosteriorMeasure (μ : Measure Θ) [IsProbabilityMeasure μ]
    {f_n : ℕ → Θ → ℝ} {n : ℕ} (hf : Measurable (f_n n))
    (hz : posteriorPartitionLIntegral μ f_n n < ∞) :
    IsProbabilityMeasure (generalizedPosteriorMeasure μ f_n n) :=
  ⟨by rw [generalizedPosteriorMeasure_apply μ f_n n MeasurableSet.univ, Measure.restrict_univ]
      exact ENNReal.inv_mul_cancel (posteriorPartitionLIntegral_pos μ hf).ne' hz.ne⟩

end GeneralizedPosterior

/-! ### 2. Extended-real lower-bound gap API and sublevel posterior concentration -/

section SublevelConcentration

/-- Extended-real characterization of a strict `liminf` lower-bound gap on a subset `s`:
`(c : EReal) < liminf_n (⨅ θ ∈ s, (f_n n θ : EReal))` holds if and only if there exists `β > 0`
such that eventually `c + β ≤ f_n n θ` for all `θ ∈ s`. -/
theorem coe_lt_liminf_biInf_iff {Θ : Type*} {f_n : ℕ → Θ → ℝ} {s : Set Θ} {c : ℝ} :
    (c : EReal) < Filter.liminf (fun n ↦ ⨅ θ ∈ s, (f_n n θ : EReal)) atTop ↔
      ∃ β : ℝ, 0 < β ∧ ∀ᶠ n in atTop, ∀ θ ∈ s, c + β ≤ f_n n θ := by
  refine ⟨fun hL ↦ ?_, fun ⟨β, hβ, hev⟩ ↦ ?_⟩
  · have hβ_ex : ∃ β : ℝ, 0 < β ∧
        ((c + β : ℝ) : EReal) < Filter.liminf (fun n ↦ ⨅ θ ∈ s, (f_n n θ : EReal)) atTop := by
      generalize Filter.liminf (fun n ↦ ⨅ θ ∈ s, (f_n n θ : EReal)) atTop = L at hL ⊢
      induction L using EReal.rec with
      | bot => exact absurd hL not_lt_bot
      | coe r =>
        have hcr : c < r := EReal.coe_lt_coe_iff.mp hL
        exact ⟨(r - c) / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
      | top => exact ⟨1, zero_lt_one, EReal.coe_lt_top (c + 1)⟩
    obtain ⟨β, hβ, hcβ⟩ := hβ_ex
    refine ⟨β, hβ, (eventually_lt_of_lt_liminf hcβ).mono fun n hn θ hθ ↦ ?_⟩
    exact (EReal.coe_lt_coe_iff.mp (hn.trans_le (biInf_le (fun θ' ↦ (f_n n θ' : EReal)) hθ))).le
  · have hle : ((c + β : ℝ) : EReal) ≤
        Filter.liminf (fun n ↦ ⨅ θ ∈ s, (f_n n θ : EReal)) atTop := by
      refine le_liminf_of_le (by isBoundedDefault) (hev.mono fun n hn ↦ ?_)
      exact le_iInf₂ fun θ hθ ↦ EReal.coe_le_coe_iff.mpr (hn θ hθ)
    exact (EReal.coe_lt_coe_iff.mpr (by linarith)).trans_le hle

private lemma coe_lt_liminf_biInf_mono {Θ : Type*} {f_n : ℕ → Θ → ℝ} {s t : Set Θ} {c : ℝ}
    (hst : s ⊆ t)
    (h : (c : EReal) < Filter.liminf (fun n ↦ ⨅ θ ∈ t, (f_n n θ : EReal)) atTop) :
    (c : EReal) < Filter.liminf (fun n ↦ ⨅ θ ∈ s, (f_n n θ : EReal)) atTop := by
  obtain ⟨β, hβ, hev⟩ := coe_lt_liminf_biInf_iff.mp h
  exact coe_lt_liminf_biInf_iff.mpr ⟨β, hβ, hev.mono fun _ hn θ hθ ↦ hn θ (hst hθ)⟩

private lemma coe_lt_liminf_biInf_of_subset_union {Θ : Type*} {f_n : ℕ → Θ → ℝ}
    {s t₁ t₂ : Set Θ} {c : ℝ} (hs : s ⊆ t₁ ∪ t₂)
    (h₁ : (c : EReal) < Filter.liminf (fun n ↦ ⨅ θ ∈ t₁, (f_n n θ : EReal)) atTop)
    (h₂ : (c : EReal) < Filter.liminf (fun n ↦ ⨅ θ ∈ t₂, (f_n n θ : EReal)) atTop) :
    (c : EReal) < Filter.liminf (fun n ↦ ⨅ θ ∈ s, (f_n n θ : EReal)) atTop := by
  obtain ⟨β₁, hβ₁, hev₁⟩ := coe_lt_liminf_biInf_iff.mp h₁
  obtain ⟨β₂, hβ₂, hev₂⟩ := coe_lt_liminf_biInf_iff.mp h₂
  refine coe_lt_liminf_biInf_iff.mpr ⟨min β₁ β₂, lt_min hβ₁ hβ₂, ?_⟩
  filter_upwards [hev₁, hev₂] with n hn₁ hn₂ θ hθ
  rcases hs hθ with hθ₁ | hθ₂
  · linarith [hn₁ θ hθ₁, min_le_left β₁ β₂]
  · linarith [hn₂ θ hθ₂, min_le_right β₁ β₂]

/-- Sublevel concentration of generalized posteriors: if `μ` puts positive prior mass on every
sublevel set `A_ε = {θ | f θ < f θ₀ + ε}` (`ε > 0`), `f_n` converges pointwise to `f`, and
`(f θ₀ : EReal) < liminf_n ⨅ θ ∈ A_εᶜ, (f_n n θ : EReal)` for every `ε > 0`, then both
`(generalizedPosteriorMeasure μ f_n n).real A_ε` and `generalizedPosteriorMeasure μ f_n n A_ε`
converge to `1` as `n → ∞`. -/
theorem tendsto_generalizedPosteriorMeasure_sublevel {Θ : Type*} [MeasurableSpace Θ]
    (μ : Measure Θ) [IsProbabilityMeasure μ] {f_n : ℕ → Θ → ℝ}
    (hf_meas : ∀ n, Measurable (f_n n)) (hz : ∀ n, posteriorPartitionLIntegral μ f_n n < ∞)
    {θ₀ : Θ} {f : Θ → ℝ} (hcvg : ∀ θ, Tendsto (fun n ↦ f_n n θ) atTop (𝓝 (f θ)))
    (hpi : ∀ ε > 0, 0 < μ {θ | f θ < f θ₀ + ε})
    (hmin : ∀ ε > 0, (f θ₀ : EReal) <
      Filter.liminf (fun n ↦ ⨅ θ ∈ {θ | f θ < f θ₀ + ε}ᶜ, (f_n n θ : EReal)) atTop)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (generalizedPosteriorMeasure μ f_n n).real {θ | f θ < f θ₀ + ε}) atTop (𝓝 1) ∧
      Tendsto (fun n ↦ generalizedPosteriorMeasure μ f_n n {θ | f θ < f θ₀ + ε}) atTop (𝓝 1) := by
  have hf : Measurable f := measurable_of_tendsto_metrizable hf_meas (tendsto_pi_nhds.mpr hcvg)
  set A : ℝ → Set Θ := fun δ ↦ {θ | f θ < f θ₀ + δ}
  have hA_meas : ∀ δ, MeasurableSet (A δ) := fun δ ↦ hf measurableSet_Iio
  have hprob : ∀ n, IsProbabilityMeasure (generalizedPosteriorMeasure μ f_n n) :=
    fun n ↦ isProbabilityMeasure_generalizedPosteriorMeasure μ (hf_meas n) (hz n)
  obtain ⟨β, hβ, hβ_ev⟩ := coe_lt_liminf_biInf_iff.mp (hmin ε hε)
  set c : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (Real.exp ((n : ℝ) * (f θ₀ + β)))
  set g : ℕ → Θ → ℝ≥0∞ := fun n θ ↦ ENNReal.ofReal (Real.exp ((n : ℝ) * (f θ₀ + β - f_n n θ)))
  have hg_meas : ∀ n, Measurable (g n) := fun n ↦ by dsimp [g]; fun_prop
  have hc_mul : ∀ n (E : Set Θ),
      c n * (∫⁻ θ in E, ENNReal.ofReal (Real.exp (-(n : ℝ) * f_n n θ)) ∂μ) =
        ∫⁻ θ in E, g n θ ∂μ := fun n E ↦ by
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_congr fun θ ↦ ?_
    dsimp [c, g]; rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]; congr 2; ring
  have hnum_le : ∀ᶠ n in atTop, (∫⁻ θ in (A ε)ᶜ, g n θ ∂μ) ≤ 1 := by
    filter_upwards [hβ_ev] with n hn
    calc ∫⁻ θ in (A ε)ᶜ, g n θ ∂μ ≤ ∫⁻ _ in (A ε)ᶜ, (1 : ℝ≥0∞) ∂μ := by
          refine setLIntegral_mono (by fun_prop) fun θ hθ ↦ ?_
          have hle0 : (n : ℝ) * (f θ₀ + β - f_n n θ) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (by linarith [hn θ hθ])
          exact ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr hle0)
      _ = μ (A ε)ᶜ := by simp
      _ ≤ 1 := prob_le_one
  have hden_top : Tendsto (fun n ↦ c n * posteriorPartitionLIntegral μ f_n n) atTop (𝓝 ⊤) := by
    have hpt_top : ∀ θ ∈ A (β / 2), Tendsto (fun n ↦ g n θ) atTop (𝓝 ⊤) := fun θ hθ ↦ by
      have hgap : 0 < f θ₀ + β - f θ := by have hlt : f θ < f θ₀ + β / 2 := hθ; linarith
      have hmul : Tendsto (fun n : ℕ ↦ (n : ℝ) * (f θ₀ + β - f_n n θ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_mul_pos hgap (tendsto_const_nhds.sub (hcvg θ))
      exact ENNReal.tendsto_ofReal_atTop.comp (Real.tendsto_exp_atTop.comp hmul)
    have hfatou : (⊤ : ℝ≥0∞) ≤ Filter.liminf (fun n ↦ ∫⁻ θ in A (β / 2), g n θ ∂μ) atTop := by
      calc (⊤ : ℝ≥0∞) = ⊤ * μ (A (β / 2)) :=
            (ENNReal.top_mul (hpi (β / 2) (half_pos hβ)).ne').symm
        _ = ∫⁻ _ in A (β / 2), (⊤ : ℝ≥0∞) ∂μ := by simp
        _ = ∫⁻ θ in A (β / 2), Filter.liminf (fun n ↦ g n θ) atTop ∂μ :=
            setLIntegral_congr_fun (hA_meas (β / 2)) fun θ hθ ↦ (hpt_top θ hθ).liminf_eq.symm
        _ ≤ Filter.liminf (fun n ↦ ∫⁻ θ in A (β / 2), g n θ ∂μ) atTop :=
            lintegral_liminf_le hg_meas
    refine ENNReal.tendsto_nhds_top_iff_nnreal.mpr fun r ↦ ?_
    have hlt : (r : ℝ≥0∞) < Filter.liminf (fun n ↦ ∫⁻ θ in A (β / 2), g n θ ∂μ) atTop :=
      ENNReal.coe_lt_top.trans_le hfatou
    filter_upwards [eventually_lt_of_lt_liminf hlt] with n hn
    refine hn.trans_le ?_
    conv_rhs => rw [posteriorPartitionLIntegral_def, ← setLIntegral_univ, hc_mul]
    exact lintegral_mono_set (subset_univ _)
  have hcompl_zero :
      Tendsto (fun n ↦ (generalizedPosteriorMeasure μ f_n n).real (A ε)ᶜ) atTop (𝓝 0) := by
    have hinv_zero :
        Tendsto (fun n ↦ (c n * posteriorPartitionLIntegral μ f_n n)⁻¹) atTop (𝓝 0) := by
      refine ENNReal.tendsto_nhds_zero.mpr fun δ hδ ↦ ?_
      rcases eq_or_ne δ ⊤ with rfl | hδ_top
      · exact Eventually.of_forall fun _ ↦ le_top
      have hinv_top : δ⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hδ.ne'
      filter_upwards [ENNReal.tendsto_nhds_top_iff_nnreal.mp hden_top δ⁻¹.toNNReal] with n hn
      rw [ENNReal.coe_toNNReal hinv_top] at hn
      exact (ENNReal.inv_le_inv.mpr hn.le).trans_eq (inv_inv δ)
    have hinv_real :
        Tendsto (fun n ↦ ((c n * posteriorPartitionLIntegral μ f_n n)⁻¹).toReal) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hinv_zero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv_real
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [hnum_le] with n hn
    have hc_pos : 0 < c n := ENNReal.ofReal_pos.mpr (Real.exp_pos _)
    have hc_top : c n ≠ ⊤ := ENNReal.ofReal_ne_top
    have hz_pos : 0 < posteriorPartitionLIntegral μ f_n n :=
      posteriorPartitionLIntegral_pos μ (hf_meas n)
    have hprod_ne_zero : c n * posteriorPartitionLIntegral μ f_n n ≠ 0 :=
      mul_ne_zero hc_pos.ne' hz_pos.ne'
    have heq : generalizedPosteriorMeasure μ f_n n (A ε)ᶜ =
        (c n * posteriorPartitionLIntegral μ f_n n)⁻¹ * ∫⁻ θ in (A ε)ᶜ, g n θ ∂μ := by
      rw [generalizedPosteriorMeasure_apply μ f_n n (hA_meas ε).compl, ← hc_mul,
        ENNReal.mul_inv (Or.inl hc_pos.ne') (Or.inl hc_top), mul_assoc]
      set I := ∫⁻ θ in (A ε)ᶜ, ENNReal.ofReal (Real.exp (-(n : ℝ) * f_n n θ)) ∂μ
      set z := posteriorPartitionLIntegral μ f_n n
      calc z⁻¹ * I = 1 * (z⁻¹ * I) := (one_mul _).symm
        _ = ((c n)⁻¹ * c n) * (z⁻¹ * I) := by rw [ENNReal.inv_mul_cancel hc_pos.ne' hc_top]
        _ = (c n)⁻¹ * (z⁻¹ * (c n * I)) := by ac_rfl
    have hle_enn : generalizedPosteriorMeasure μ f_n n (A ε)ᶜ ≤
        (c n * posteriorPartitionLIntegral μ f_n n)⁻¹ := by
      rw [heq]; exact mul_le_of_le_one_right zero_le hn
    exact ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr hprod_ne_zero) hle_enn
  have hreal : Tendsto (fun n ↦ (generalizedPosteriorMeasure μ f_n n).real (A ε)) atTop (𝓝 1) := by
    have heq : (fun n ↦ (generalizedPosteriorMeasure μ f_n n).real (A ε)) =
        fun n ↦ 1 - (generalizedPosteriorMeasure μ f_n n).real (A ε)ᶜ := by
      ext n; have := hprob n; rw [probReal_compl_eq_one_sub (hA_meas ε)]; ring
    rw [heq]; simpa using tendsto_const_nhds.sub hcompl_zero
  refine ⟨hreal, ?_⟩
  have henn : (fun n ↦ generalizedPosteriorMeasure μ f_n n (A ε)) =
      fun n ↦ ENNReal.ofReal ((generalizedPosteriorMeasure μ f_n n).real (A ε)) := by
    ext n; have := hprob n; exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  rw [henn, show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp]
  exact (ENNReal.continuous_ofReal.tendsto 1).comp hreal

end SublevelConcentration

/-! ### 3. Strict minimum and exterior `liminf` gap under segmentwise convexity -/

section ConvexMinimum

private lemma coordinateDeriv_pair_eq_fderiv_two {D : ℕ}
    {f : EuclideanSpace ℝ (Fin D) → ℝ} {θ₀ : EuclideanSpace ℝ (Fin D)}
    (hf_hess_diff : DifferentiableAt ℝ (fderiv ℝ f) θ₀) (i j : Fin D) :
    TauCeti.coordinateDeriv [i, j] f θ₀ =
      fderiv ℝ (fderiv ℝ f) θ₀ (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  rw [TauCeti.coordinateDeriv_cons]
  have hfun : TauCeti.coordinateDeriv [j] f =
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))) ∘ fderiv ℝ f := by
    ext x; rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]; rfl
  rw [hfun, ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).hasFDerivAt.comp θ₀
    hf_hess_diff.hasFDerivAt).fderiv]
  rfl

private lemma fderiv_two_quad_eq_dotProduct_mulVec {D : ℕ}
    {f : EuclideanSpace ℝ (Fin D) → ℝ} {θ₀ : EuclideanSpace ℝ (Fin D)}
    (hf_hess_diff : DifferentiableAt ℝ (fderiv ℝ f) θ₀) (v : EuclideanSpace ℝ (Fin D)) :
    fderiv ℝ (fderiv ℝ f) θ₀ v v = dotProduct (star v.ofLp)
      ((Matrix.of fun i j ↦ TauCeti.coordinateDeriv [i, j] f θ₀).mulVec v.ofLp) := by
  set B := fderiv ℝ (fderiv ℝ f) θ₀
  set H : Matrix (Fin D) (Fin D) ℝ := Matrix.of fun i j ↦ TauCeti.coordinateDeriv [i, j] f θ₀
  have hv : v = ∑ i : Fin D, v.ofLp i • EuclideanSpace.single i (1 : ℝ) := by
    simpa [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      ((EuclideanSpace.basisFun (Fin D) ℝ).sum_repr v).symm
  have h1 : B v v = ∑ i : Fin D, v.ofLp i * B (EuclideanSpace.single i 1) v := by
    conv_lhs => arg 1; rw [hv]
    rw [map_sum, FunLike.coe_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_apply, smul_eq_mul]
  have h2 : ∀ i : Fin D, B (EuclideanSpace.single i 1) v = ∑ j : Fin D, H i j * v.ofLp j :=
    fun i ↦ by
      conv_lhs => rw [hv]
      rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, smul_eq_mul, ← coordinateDeriv_pair_eq_fderiv_two hf_hess_diff i j]
      simp [H, mul_comm]
  rw [h1]; simp [dotProduct, Matrix.mulVec, h2]

/-- When `f : ℝ^D → ℝ` is differentiable in a neighborhood of `θ₀` and `fderiv ℝ f` is
differentiable at `θ₀`, positive definiteness of the coordinate Hessian matrix
`Matrix.of fun i j ↦ TauCeti.coordinateDeriv [i, j] f θ₀` is equivalent to strict positivity of the
second Fréchet quadratic form `fderiv ℝ (fderiv ℝ f) θ₀ v v` on nonzero vectors `v`. -/
theorem posDef_coordinateDeriv_iff_fderiv_pos {D : ℕ}
    {f : EuclideanSpace ℝ (Fin D) → ℝ} {θ₀ : EuclideanSpace ℝ (Fin D)}
    (hf_diff : ∀ᶠ θ in 𝓝 θ₀, DifferentiableAt ℝ f θ)
    (hf_hess_diff : DifferentiableAt ℝ (fderiv ℝ f) θ₀) :
    (Matrix.of fun i j ↦ TauCeti.coordinateDeriv [i, j] f θ₀).PosDef ↔
      ∀ v : EuclideanSpace ℝ (Fin D), v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) θ₀ v v := by
  set H : Matrix (Fin D) (Fin D) ℝ := Matrix.of fun i j ↦ TauCeti.coordinateDeriv [i, j] f θ₀
  refine ⟨fun hH v hv ↦ ?_, fun hpos ↦ ?_⟩
  · rw [fderiv_two_quad_eq_dotProduct_mulVec hf_hess_diff v]
    exact hH.dotProduct_mulVec_pos fun h0 ↦ hv (WithLp.ofLp_injective 2 h0)
  · have hsymm : H.IsHermitian := by
      ext i j
      simp only [Matrix.conjTranspose_apply, star_trivial, H, Matrix.of_apply,
        coordinateDeriv_pair_eq_fderiv_two hf_hess_diff]
      exact second_derivative_symmetric_of_eventually_of_real
        (hf_diff.mono fun y hy ↦ hy.hasFDerivAt) hf_hess_diff.hasFDerivAt _ _
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hsymm, fun x hx ↦ ?_⟩
    set v : EuclideanSpace ℝ (Fin D) := WithLp.toLp 2 x
    have hv : v ≠ 0 := fun h0 ↦ hx (congrArg WithLp.ofLp h0)
    simpa [v, fderiv_two_quad_eq_dotProduct_mulVec hf_hess_diff] using hpos v hv

/-- If `f_n` is segmentwise convex on `Θ ⊆ ℝ^D` and converges pointwise on a convex open subset
`E ⊆ Θ` (`θ₀ ∈ E`) to `f`, where `f` is differentiable near `θ₀` with `fderiv ℝ f θ₀ = 0`,
`DifferentiableAt ℝ (fderiv ℝ f) θ₀`, and strictly positive second Fréchet quadratic form at `θ₀`,
then `θ₀` is the strict global minimizer of `f` on `E`. -/
theorem strictMin_of_segmentConvexOn_tendsto {D : ℕ} {Θ E : Set (EuclideanSpace ℝ (Fin D))}
    (hE_sub : E ⊆ Θ) (hE_conv : Convex ℝ E) (hE_open : IsOpen E)
    {θ₀ : EuclideanSpace ℝ (Fin D)} (hθ₀ : θ₀ ∈ E)
    {f_n : ℕ → EuclideanSpace ℝ (Fin D) → ℝ} (hf_conv : ∀ n, SegmentConvexOn Θ (f_n n))
    {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hcvg : ∀ θ ∈ E, Tendsto (fun n ↦ f_n n θ) atTop (𝓝 (f θ)))
    (hf_diff : ∀ᶠ θ in 𝓝 θ₀, DifferentiableAt ℝ f θ) (hf_grad : fderiv ℝ f θ₀ = 0)
    (hf_hess_diff : DifferentiableAt ℝ (fderiv ℝ f) θ₀)
    (hf_pos : ∀ v : EuclideanSpace ℝ (Fin D), v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) θ₀ v v) :
    ∀ θ ∈ E, θ ≠ θ₀ → f θ₀ < f θ := by
  have hf_E_conv : ConvexOn ℝ E f :=
    (SegmentConvexOn.tendsto (fun n ↦ (hf_conv n).subset hE_sub) hcvg).convexOn hE_conv
  intro θ hθ hne
  set v : EuclideanSpace ℝ (Fin D) := θ - θ₀
  have hv_pos : 0 < fderiv ℝ (fderiv ℝ f) θ₀ v v := hf_pos v (sub_ne_zero.mpr hne)
  set g : ℝ → ℝ := fun r ↦ f (θ₀ + r • v)
  have hray_cont : Continuous (fun r : ℝ ↦ θ₀ + r • v) := by fun_prop
  have hdiff_ray : ∀ᶠ r : ℝ in 𝓝 0, DifferentiableAt ℝ f (θ₀ + r • v) := by
    have h0 : θ₀ + (0 : ℝ) • v = θ₀ := by simp
    exact (hray_cont.tendsto' 0 θ₀ h0).eventually (hf_diff.and (hE_open.mem_nhds hθ₀)) |>.mono
      fun _ hr ↦ hr.1
  have hg_hasDeriv_ev : ∀ᶠ r : ℝ in 𝓝 0, HasDerivAt g (fderiv ℝ f (θ₀ + r • v) v) r :=
    hdiff_ray.mono fun r hr ↦ hr.hasFDerivAt.comp_hasDerivAt r
      (by simpa using ((hasDerivAt_id r).smul_const v).const_add θ₀)
  have hg'_eq_ev : deriv g =ᶠ[𝓝 0] fun r ↦ fderiv ℝ f (θ₀ + r • v) v :=
    hg_hasDeriv_ev.mono fun _ hr ↦ hr.deriv
  have hg''_zero : HasDerivAt (deriv g) (fderiv ℝ (fderiv ℝ f) θ₀ v v) 0 := by
    refine HasDerivAt.congr_of_eventuallyEq ?_ hg'_eq_ev
    have hlin0 : HasDerivAt (fun t : ℝ ↦ θ₀ + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add θ₀
    have hf_at0 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) θ₀) (θ₀ + (0 : ℝ) • v) := by
      simpa using hf_hess_diff.hasFDerivAt
    exact (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt 0
      (hf_at0.comp_hasDerivAt 0 hlin0)
  have hg'_zero : deriv g 0 = 0 := by
    rw [hg'_eq_ev.eq_of_nhds, zero_smul, add_zero, hf_grad, zero_apply]
  have hev_pos : ∀ᶠ r : ℝ in 𝓝 0,
      HasDerivAt g (fderiv ℝ f (θ₀ + r • v) v) r ∧ (r ≠ 0 → 0 < slope (deriv g) 0 r) := by
    have hpos_ne : ∀ᶠ r : ℝ in 𝓝[≠] 0, 0 < slope (deriv g) 0 r :=
      (hasDerivAt_iff_tendsto_slope.mp hg''_zero).eventually (Ioi_mem_nhds hv_pos)
    rw [eventually_nhdsWithin_iff] at hpos_ne
    filter_upwards [hg_hasDeriv_ev, hpos_ne] with r hr1 hr2 using ⟨hr1, hr2⟩
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.eventually_nhds_iff.mp hev_pos
  set s : ℝ := min (δ / 2) (1 / 2)
  have hs_pos : 0 < s := lt_min (half_pos hδ) (by norm_num)
  have hs_lt_one : s < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hs_sub : Icc 0 s ⊆ Metric.ball (0 : ℝ) δ := fun r hr ↦ by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hr.1]
    exact hr.2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ))
  have hg_cont : ContinuousOn g (Icc 0 s) := fun r hr ↦
    (hδ_ball (hs_sub hr)).1.continuousAt.continuousWithinAt
  have hg'_pos : ∀ r ∈ interior (Icc 0 s), 0 < deriv g r := by
    rw [interior_Icc]; intro r hr
    have hmul : 0 < slope (deriv g) 0 r := (hδ_ball (hs_sub ⟨hr.1.le, hr.2.le⟩)).2 hr.1.ne'
    rw [slope_def_module, hg'_zero, sub_zero, sub_zero, smul_eq_mul] at hmul
    exact (mul_pos_iff_of_pos_left (inv_pos.mpr hr.1)).mp hmul
  have hg_strict : g 0 < g s := strictMonoOn_of_deriv_pos (convex_Icc 0 s) hg_cont hg'_pos
    (left_mem_Icc.mpr hs_pos.le) (right_mem_Icc.mpr hs_pos.le) hs_pos
  have hgs_comb : θ₀ + s • v = (1 - s) • θ₀ + s • θ := by
    dsimp [v]; ext i; simp [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]; ring
  have hconv_ineq : g s ≤ (1 - s) * f θ₀ + s * f θ := by
    dsimp [g]; rw [hgs_comb]
    simpa [smul_eq_mul] using hf_E_conv.2 hθ₀ hθ (by linarith) hs_pos.le (by ring)
  have hg0 : g 0 = f θ₀ := by simp [g]
  nlinarith

/-- Coordinate-Hessian variant of `strictMin_of_segmentConvexOn_tendsto`: when
`ContDiffAt ℝ 2 f θ₀`, `fderiv ℝ f θ₀ = 0`, and
`(Matrix.of fun i j ↦ TauCeti.coordinateDeriv [i, j] f θ₀).PosDef`, `θ₀` is the strict global
minimizer of `f` on `E`. -/
theorem strictMin_of_segmentConvexOn_tendsto_of_posDef {D : ℕ}
    {Θ E : Set (EuclideanSpace ℝ (Fin D))}
    (hE_sub : E ⊆ Θ) (hE_conv : Convex ℝ E) (hE_open : IsOpen E)
    {θ₀ : EuclideanSpace ℝ (Fin D)} (hθ₀ : θ₀ ∈ E)
    {f_n : ℕ → EuclideanSpace ℝ (Fin D) → ℝ} (hf_conv : ∀ n, SegmentConvexOn Θ (f_n n))
    {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hcvg : ∀ θ ∈ E, Tendsto (fun n ↦ f_n n θ) atTop (𝓝 (f θ)))
    (hf_c2 : ContDiffAt ℝ 2 f θ₀) (hf_grad : fderiv ℝ f θ₀ = 0)
    (hf_pos : (Matrix.of fun i j ↦ TauCeti.coordinateDeriv [i, j] f θ₀).PosDef) :
    ∀ θ ∈ E, θ ≠ θ₀ → f θ₀ < f θ := by
  have hf_diff : ∀ᶠ θ in 𝓝 θ₀, DifferentiableAt ℝ f θ :=
    (hf_c2.eventually (by simp)).mono fun _ hθ ↦ hθ.differentiableAt (by norm_num)
  have hf_hess_diff : DifferentiableAt ℝ (fderiv ℝ f) θ₀ :=
    (hf_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  exact strictMin_of_segmentConvexOn_tendsto hE_sub hE_conv hE_open hθ₀ hf_conv hcvg hf_diff
    hf_grad hf_hess_diff ((posDef_coordinateDeriv_iff_fderiv_pos hf_diff hf_hess_diff).mp hf_pos)

/-- If `f_n` is segmentwise convex on `Θ ⊆ ℝ^D` and converges pointwise on a convex open subset
`E ⊆ Θ` (`θ₀ ∈ E`) to `f`, and `θ₀` strictly minimizes `f` on `E`, then for every `ε > 0`,
`(f θ₀ : EReal) < liminf_n ⨅ θ ∈ Θ \ Metric.ball θ₀ ε, (f_n n θ : EReal)`. -/
theorem liminf_iInf_compl_ball_gt_of_segmentConvexOn_tendsto {D : ℕ}
    {Θ E : Set (EuclideanSpace ℝ (Fin D))}
    (hE_sub : E ⊆ Θ) (hE_conv : Convex ℝ E) (hE_open : IsOpen E)
    {θ₀ : EuclideanSpace ℝ (Fin D)} (hθ₀ : θ₀ ∈ E)
    {f_n : ℕ → EuclideanSpace ℝ (Fin D) → ℝ} (hf_conv : ∀ n, SegmentConvexOn Θ (f_n n))
    {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hcvg : ∀ θ ∈ E, Tendsto (fun n ↦ f_n n θ) atTop (𝓝 (f θ)))
    (hmin_E : ∀ θ ∈ E, θ ≠ θ₀ → f θ₀ < f θ) {ε : ℝ} (hε : 0 < ε) :
    (f θ₀ : EReal) <
      Filter.liminf (fun n ↦ ⨅ θ ∈ Θ \ Metric.ball θ₀ ε, (f_n n θ : EReal)) atTop := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · refine coe_lt_liminf_biInf_iff.mpr ⟨1, zero_lt_one, Eventually.of_forall fun _ θ hθ ↦ ?_⟩
    exact absurd (show θ ∈ Metric.ball θ₀ ε by simpa [Subsingleton.elim θ θ₀] using hε) hθ.2
  obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.mp hE_open θ₀ hθ₀
  set r : ℝ := min (ε / 2) (R / 2)
  have hr_pos : 0 < r := lt_min (half_pos hε) (half_pos hR_pos)
  have hr_lt_ε : r < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hr_lt_R : r < R := (min_le_right _ _).trans_lt (half_lt_self hR_pos)
  set S : Set (EuclideanSpace ℝ (Fin D)) := Metric.sphere θ₀ r
  have hS_sub_E : S ⊆ E :=
    sphere_subset_closedBall.trans ((closedBall_subset_ball hr_lt_R).trans hR_sub)
  obtain ⟨_, hf_cont, hf_unif_cpt⟩ := ConvexOn.tendstoUniformlyOn_of_isCompact hE_open
    (fun n ↦ ((hf_conv n).subset hE_sub).convexOn hE_conv) hcvg
  have hS_cpt : IsCompact S := isCompact_sphere θ₀ r
  have hS_ne : S.Nonempty := ⟨θ₀ + r • EuclideanSpace.single ⟨0, hD⟩ (1 : ℝ), by
    rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hr_pos.le, PiLp.norm_single, norm_one, mul_one]⟩
  obtain ⟨θ_min, hθ_min_S, hθ_min_isMin⟩ := hS_cpt.exists_isMinOn hS_ne (hf_cont.mono hS_sub_E)
  have hθ_min_ne : θ_min ≠ θ₀ := fun heq ↦ by
    have hdist : dist θ_min θ₀ = r := hθ_min_S
    rw [heq, dist_self] at hdist; linarith
  set α : ℝ := f θ_min - f θ₀
  have hα_pos : 0 < α := sub_pos.mpr (hmin_E θ_min (hS_sub_E hθ_min_S) hθ_min_ne)
  have hα_le : ∀ z ∈ S, α ≤ f z - f θ₀ := fun z hz ↦ sub_le_sub_right (hθ_min_isMin hz) (f θ₀)
  have hev_S : ∀ᶠ n in atTop, ∀ z ∈ S, |f_n n z - f z| < α / 4 := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hf_unif_cpt hS_cpt hS_sub_E)
      (α / 4) (by positivity)] with n hn z hz
    simpa [Real.dist_eq, abs_sub_comm] using hn z hz
  have hev_0 : ∀ᶠ n in atTop, |f_n n θ₀ - f θ₀| < α / 4 := by
    filter_upwards [Metric.tendsto_nhds.mp (hcvg θ₀ hθ₀) (α / 4) (by positivity)] with n hn
    simpa [Real.dist_eq] using hn
  refine coe_lt_liminf_biInf_iff.mpr ⟨α / 4, by positivity, ?_⟩
  filter_upwards [hev_S, hev_0] with n hnS hn0 θ hθ
  have hθ_norm_ge : ε ≤ ‖θ - θ₀‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hθ.2
  have hθ_norm_pos : 0 < ‖θ - θ₀‖ := hr_pos.trans (hr_lt_ε.trans_le hθ_norm_ge)
  set t : ℝ := r / ‖θ - θ₀‖
  have ht_pos : 0 < t := div_pos hr_pos hθ_norm_pos
  have ht_lt_one : t < 1 := (div_lt_one hθ_norm_pos).mpr (hr_lt_ε.trans_le hθ_norm_ge)
  set ξ : EuclideanSpace ℝ (Fin D) := (1 - t) • θ₀ + t • θ
  have hξ_diff : ξ - θ₀ = t • (θ - θ₀) := by
    dsimp [ξ]; ext i; simp [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]; ring
  have hξ_S : ξ ∈ S := by
    rw [Metric.mem_sphere, dist_eq_norm, hξ_diff, norm_smul, Real.norm_of_nonneg ht_pos.le]
    exact div_mul_cancel₀ r hθ_norm_pos.ne'
  have hseg : f_n n ξ ≤ (1 - t) * f_n n θ₀ + t * f_n n θ :=
    (segmentConvexOn_iff _ _).mp (hf_conv n) (hE_sub hθ₀) hθ.1 (by linarith) ht_pos.le (by ring)
      (hE_sub (hS_sub_E hξ_S))
  have ht_gap : α / 2 ≤ t * (f_n n θ - f_n n θ₀) := by
    linarith [(abs_lt.mp (hnS ξ hξ_S)).1, (abs_lt.mp hn0).2, hα_le ξ hξ_S, hseg]
  have hdiff_pos : 0 < f_n n θ - f_n n θ₀ := by
    by_contra hnp
    linarith [mul_nonpos_of_nonneg_of_nonpos ht_pos.le (not_lt.mp hnp)]
  have hfn_gap : α / 2 ≤ f_n n θ - f_n n θ₀ := by
    linarith [mul_le_mul_of_nonneg_right ht_lt_one.le hdiff_pos.le]
  linarith [(abs_lt.mp hn0).1]

end ConvexMinimum

/-! ### 4. Concentration on metric balls: metric, equicontinuous, compact, and convex regimes -/

section MetricConcentration

/-- Metric-ball posterior concentration under continuity at `θ₀` and exterior `liminf` gaps: if
`(Θ, d)` is a metric Borel space, `μ` assigns positive prior mass to every open ball around `θ₀`,
`f_n` converges pointwise to `f`, `f` is continuous at `θ₀`, and
`(f θ₀ : EReal) < liminf_n ⨅ θ ∈ (ball θ₀ ε)ᶜ, (f_n n θ : EReal)` for every `ε > 0`, then the
generalized posteriors concentrate on `ball θ₀ ε` for every `ε > 0`. -/
theorem tendsto_generalizedPosteriorMeasure_ball_of_continuousAt
    {Θ : Type*} [MetricSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    (μ : Measure Θ) [IsProbabilityMeasure μ] {f_n : ℕ → Θ → ℝ}
    (hf_meas : ∀ n, Measurable (f_n n)) (hz : ∀ n, posteriorPartitionLIntegral μ f_n n < ∞)
    {θ₀ : Θ} {f : Θ → ℝ} (hpi : ∀ ε > 0, 0 < μ (Metric.ball θ₀ ε))
    (hcvg : ∀ θ, Tendsto (fun n ↦ f_n n θ) atTop (𝓝 (f θ))) (hcont : ContinuousAt f θ₀)
    (hmin : ∀ ε > 0, (f θ₀ : EReal) <
      Filter.liminf (fun n ↦ ⨅ θ ∈ (Metric.ball θ₀ ε)ᶜ, (f_n n θ : EReal)) atTop)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (generalizedPosteriorMeasure μ f_n n).real (Metric.ball θ₀ ε)) atTop (𝓝 1) ∧
      Tendsto (fun n ↦ generalizedPosteriorMeasure μ f_n n (Metric.ball θ₀ ε)) atTop (𝓝 1) := by
  set A : ℝ → Set Θ := fun δ ↦ {θ | f θ < f θ₀ + δ}
  have hball_sub_A : ∀ δ > 0, ∃ ε' > 0, Metric.ball θ₀ ε' ⊆ A δ := fun δ hδ ↦ by
    obtain ⟨ε', hε', hdist⟩ := Metric.continuousAt_iff.mp hcont δ hδ
    refine ⟨ε', hε', fun θ hθ ↦ ?_⟩
    have hlt : |f θ - f θ₀| < δ := by simpa [Real.dist_eq] using hdist hθ
    change f θ < f θ₀ + δ; linarith [(abs_lt.mp hlt).2]
  have hpi_A : ∀ δ > 0, 0 < μ (A δ) := fun δ hδ ↦ by
    obtain ⟨ε', hε', hsub⟩ := hball_sub_A δ hδ
    exact (hpi ε' hε').trans_le (measure_mono hsub)
  have hmin_A : ∀ δ > 0, (f θ₀ : EReal) <
      Filter.liminf (fun n ↦ ⨅ θ ∈ (A δ)ᶜ, (f_n n θ : EReal)) atTop := fun δ hδ ↦ by
    obtain ⟨ε', hε', hsub⟩ := hball_sub_A δ hδ
    exact coe_lt_liminf_biInf_mono (compl_subset_compl.mpr hsub) (hmin ε' hε')
  obtain ⟨δ, hδ, hδ_ev⟩ := coe_lt_liminf_biInf_iff.mp (hmin ε hε)
  have hA_sub_ball : A δ ⊆ Metric.ball θ₀ ε := fun θ hθ ↦ by
    by_contra hnot
    have hlt : f θ < f θ₀ + δ := hθ
    linarith [ge_of_tendsto (hcvg θ) (hδ_ev.mono fun n hn ↦ hn θ hnot)]
  have hsub_tendsto :=
    (tendsto_generalizedPosteriorMeasure_sublevel μ hf_meas hz hcvg hpi_A hmin_A hδ).1
  have hprob : ∀ n, IsProbabilityMeasure (generalizedPosteriorMeasure μ f_n n) :=
    fun n ↦ isProbabilityMeasure_generalizedPosteriorMeasure μ (hf_meas n) (hz n)
  have hreal :
      Tendsto (fun n ↦ (generalizedPosteriorMeasure μ f_n n).real (Metric.ball θ₀ ε))
        atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hsub_tendsto tendsto_const_nhds
      (fun n ↦ ?_) (fun n ↦ ?_)
    · have := hprob n; exact measureReal_mono hA_sub_ball (measure_ne_top _ _)
    · have := hprob n
      have hcompl := probReal_compl_eq_one_sub (μ := generalizedPosteriorMeasure μ f_n n)
        (s := Metric.ball θ₀ ε) measurableSet_ball
      linarith [measureReal_nonneg (μ := generalizedPosteriorMeasure μ f_n n)
        (s := (Metric.ball θ₀ ε)ᶜ)]
  refine ⟨hreal, ?_⟩
  have henn : (fun n ↦ generalizedPosteriorMeasure μ f_n n (Metric.ball θ₀ ε)) =
      fun n ↦ ENNReal.ofReal ((generalizedPosteriorMeasure μ f_n n).real (Metric.ball θ₀ ε)) := by
    ext n; have := hprob n; exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  rw [henn, show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp]
  exact (ENNReal.continuous_ofReal.tendsto 1).comp hreal

/-- Implication `2 ⇒ 1`: if `f_n` converges pointwise to `f`, is equicontinuous on a compact
neighborhood `K` of `θ₀` (`θ₀ ∈ interior K`), `f` attains a strict minimum on `K` at `θ₀`, and
`(f θ₀ : EReal) < liminf_n ⨅ θ ∈ Kᶜ, (f_n n θ : EReal)`, then `f` is continuous at `θ₀` and
`(f θ₀ : EReal) < liminf_n ⨅ θ ∈ (ball θ₀ ε)ᶜ, (f_n n θ : EReal)` for every `ε > 0`. -/
theorem continuousAt_and_liminf_compl_ball_of_equicontinuousOn_compact
    {Θ : Type*} [MetricSpace Θ] {f_n : ℕ → Θ → ℝ} {f : Θ → ℝ} {θ₀ : Θ}
    (hcvg : ∀ θ, Tendsto (fun n ↦ f_n n θ) atTop (𝓝 (f θ)))
    {K : Set Θ} (hK : IsCompact K) (heq : EquicontinuousOn f_n K) (hθ₀_int : θ₀ ∈ interior K)
    (hf_min : ∀ θ ∈ K, θ ≠ θ₀ → f θ₀ < f θ)
    (hmin_compl : (f θ₀ : EReal) < Filter.liminf (fun n ↦ ⨅ θ ∈ Kᶜ, (f_n n θ : EReal)) atTop) :
    ContinuousAt f θ₀ ∧
      ∀ ε > 0, (f θ₀ : EReal) <
        Filter.liminf (fun n ↦ ⨅ θ ∈ (Metric.ball θ₀ ε)ᶜ, (f_n n θ : EReal)) atTop := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hueq : UniformEquicontinuousOn f_n K :=
    (uniformEquicontinuous_restrict_iff f_n).mp
      (CompactSpace.uniformEquicontinuous_of_equicontinuous
        ((equicontinuous_restrict_iff f_n).mpr heq))
  have hunif : TendstoUniformlyOn f_n f atTop K :=
    hueq.tendstoUniformlyOn_of_totallyBounded hK.totallyBounded fun θ _ ↦ hcvg θ
  have hf_contK : ContinuousOn f K :=
    Filter.Tendsto.continuousOn_of_equicontinuousOn (fun θ _ ↦ hcvg θ) heq
  refine ⟨hf_contK.continuousAt (mem_interior_iff_mem_nhds.mp hθ₀_int), fun ε hε ↦ ?_⟩
  set S : Set Θ := K \ Metric.ball θ₀ ε
  have hsub_union : (Metric.ball θ₀ ε)ᶜ ⊆ S ∪ Kᶜ := fun θ hθ ↦ by
    by_cases hθK : θ ∈ K
    · exact Or.inl ⟨hθK, hθ⟩
    · exact Or.inr hθK
  refine coe_lt_liminf_biInf_of_subset_union hsub_union ?_ hmin_compl
  rcases S.eq_empty_or_nonempty with hS_empty | hS_ne
  · rw [hS_empty]
    exact coe_lt_liminf_biInf_iff.mpr ⟨1, zero_lt_one, Eventually.of_forall (by simp)⟩
  obtain ⟨θ_min, hθ_min_S, hθ_min_isMin⟩ :=
    (hK.diff Metric.isOpen_ball).exists_isMinOn hS_ne (hf_contK.mono sdiff_subset)
  have hθ_min_ne : θ_min ≠ θ₀ := fun heq0 ↦ hθ_min_S.2 (by simpa [heq0] using hε)
  have hα_pos : 0 < f θ_min - f θ₀ := sub_pos.mpr (hf_min θ_min hθ_min_S.1 hθ_min_ne)
  refine coe_lt_liminf_biInf_iff.mpr ⟨(f θ_min - f θ₀) / 2, half_pos hα_pos, ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif ((f θ_min - f θ₀) / 2) (half_pos hα_pos)]
    with n hn θ hθ
  have hdist : |f_n n θ - f θ| < (f θ_min - f θ₀) / 2 := by
    simpa [Real.dist_eq, abs_sub_comm] using hn θ hθ.1
  linarith [(abs_lt.mp hdist).1, (show f θ_min ≤ f θ from hθ_min_isMin hθ)]

/-- Metric-ball posterior concentration under equicontinuity on a compact neighborhood `K` of `θ₀`,
strict minimum of `f` on `K` at `θ₀`, and exterior `liminf` gap on `Kᶜ`. -/
theorem tendsto_generalizedPosteriorMeasure_ball_of_equicontinuousOn_compact
    {Θ : Type*} [MetricSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    (μ : Measure Θ) [IsProbabilityMeasure μ] {f_n : ℕ → Θ → ℝ}
    (hf_meas : ∀ n, Measurable (f_n n)) (hz : ∀ n, posteriorPartitionLIntegral μ f_n n < ∞)
    {θ₀ : Θ} {f : Θ → ℝ} (hpi : ∀ ε > 0, 0 < μ (Metric.ball θ₀ ε))
    (hcvg : ∀ θ, Tendsto (fun n ↦ f_n n θ) atTop (𝓝 (f θ)))
    {K : Set Θ} (hK : IsCompact K) (heq : EquicontinuousOn f_n K) (hθ₀_int : θ₀ ∈ interior K)
    (hf_min : ∀ θ ∈ K, θ ≠ θ₀ → f θ₀ < f θ)
    (hmin_compl : (f θ₀ : EReal) < Filter.liminf (fun n ↦ ⨅ θ ∈ Kᶜ, (f_n n θ : EReal)) atTop)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (generalizedPosteriorMeasure μ f_n n).real (Metric.ball θ₀ ε)) atTop (𝓝 1) ∧
      Tendsto (fun n ↦ generalizedPosteriorMeasure μ f_n n (Metric.ball θ₀ ε)) atTop (𝓝 1) := by
  obtain ⟨hcont, hmin⟩ := continuousAt_and_liminf_compl_ball_of_equicontinuousOn_compact
    hcvg hK heq hθ₀_int hf_min hmin_compl
  exact tendsto_generalizedPosteriorMeasure_ball_of_continuousAt μ hf_meas hz hpi hcvg hcont hmin hε

/-- Compact-space specialization (`K = Set.univ`): on a compact metric Borel space `Θ`, pointwise
convergence of an equicontinuous sequence `f_n` to `f` strictly minimized at `θ₀` yields posterior
concentration on every open ball around `θ₀`. -/
theorem tendsto_generalizedPosteriorMeasure_ball_of_compactSpace
    {Θ : Type*} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    (μ : Measure Θ) [IsProbabilityMeasure μ] {f_n : ℕ → Θ → ℝ}
    (hf_meas : ∀ n, Measurable (f_n n)) (hz : ∀ n, posteriorPartitionLIntegral μ f_n n < ∞)
    {θ₀ : Θ} {f : Θ → ℝ} (hpi : ∀ ε > 0, 0 < μ (Metric.ball θ₀ ε))
    (hcvg : ∀ θ, Tendsto (fun n ↦ f_n n θ) atTop (𝓝 (f θ)))
    (heq : Equicontinuous f_n) (hf_min : ∀ θ, θ ≠ θ₀ → f θ₀ < f θ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (generalizedPosteriorMeasure μ f_n n).real (Metric.ball θ₀ ε)) atTop (𝓝 1) ∧
      Tendsto (fun n ↦ generalizedPosteriorMeasure μ f_n n (Metric.ball θ₀ ε)) atTop (𝓝 1) :=
  tendsto_generalizedPosteriorMeasure_ball_of_equicontinuousOn_compact μ hf_meas hz hpi hcvg
    isCompact_univ ((equicontinuousOn_univ f_n).mpr heq) (by simp) (fun θ _ hne ↦ hf_min θ hne)
    (coe_lt_liminf_biInf_iff.mpr ⟨1, zero_lt_one, Eventually.of_forall (by simp)⟩) hε

private lemma subtype_biInf_compl_ball_eq {D : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin D))}
    (g : EuclideanSpace ℝ (Fin D) → ℝ) (θ₀ : ↥Θ) (ε : ℝ) :
    (⨅ θ ∈ (Metric.ball θ₀ ε : Set ↥Θ)ᶜ, (g θ : EReal)) =
      ⨅ x ∈ Θ \ Metric.ball (θ₀ : EuclideanSpace ℝ (Fin D)) ε, (g x : EReal) := by
  refine le_antisymm (le_iInf₂ fun x hx ↦ ?_) (le_iInf₂ fun θ hθ ↦ ?_)
  · exact biInf_le (fun θ : ↥Θ ↦ (g θ : EReal))
      (by simpa [Metric.mem_ball, Subtype.dist_eq] using hx.2 : (⟨x, hx.1⟩ : ↥Θ) ∈ _)
  · exact biInf_le (fun x ↦ (g x : EReal))
      ⟨θ.2, by simpa [Metric.mem_ball, Subtype.dist_eq] using hθ⟩

private lemma continuousAt_and_liminf_of_ball_strictMin {D : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin D))} {θ₀ : ↥Θ} {r : ℝ} (hr : 0 < r)
    (hr_sub : Metric.ball (θ₀ : EuclideanSpace ℝ (Fin D)) r ⊆ Θ)
    {f_n : ℕ → EuclideanSpace ℝ (Fin D) → ℝ} (hf_conv : ∀ n, SegmentConvexOn Θ (f_n n))
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hcvg : ∀ θ : ↥Θ, Tendsto (fun n ↦ f_n n θ) atTop (𝓝 (f θ)))
    (hmin_E : ∀ x ∈ Metric.ball (θ₀ : EuclideanSpace ℝ (Fin D)) r,
      x ≠ (θ₀ : EuclideanSpace ℝ (Fin D)) → f θ₀ < f x) :
    ContinuousAt (fun θ : ↥Θ ↦ f θ) θ₀ ∧ ∀ ε > 0, (f θ₀ : EReal) <
      Filter.liminf (fun n ↦ ⨅ θ ∈ (Metric.ball θ₀ ε : Set ↥Θ)ᶜ, (f_n n θ : EReal)) atTop := by
  have hcvg_E : ∀ x ∈ Metric.ball (θ₀ : EuclideanSpace ℝ (Fin D)) r,
      Tendsto (fun n ↦ f_n n x) atTop (𝓝 (f x)) := fun x hx ↦ hcvg ⟨x, hr_sub hx⟩
  obtain ⟨_, hf_cont_E, _⟩ := ConvexOn.tendstoUniformlyOn_of_isCompact Metric.isOpen_ball
    (fun n ↦ ((hf_conv n).subset hr_sub).convexOn (convex_ball _ r)) hcvg_E
  refine ⟨(hf_cont_E.continuousAt (Metric.ball_mem_nhds _ hr)).comp
    continuous_subtype_val.continuousAt, fun ε hε ↦ ?_⟩
  simp_rw [subtype_biInf_compl_ball_eq (f_n _) θ₀ ε]
  exact liminf_iInf_compl_ball_gt_of_segmentConvexOn_tendsto hr_sub (convex_ball _ r)
    Metric.isOpen_ball (Metric.mem_ball_self hr) hf_conv hcvg_E hmin_E hε

/-- Implication `3a ⇒ 1`: if `Θ ⊆ ℝ^D`, `θ₀.1 ∈ interior Θ`, `f_n` is segmentwise convex on `Θ` and
converges pointwise on `Θ` to `f`, and `f` attains a strict global minimum on `Θ` at `θ₀`, then
`θ ↦ f θ` is continuous at `θ₀` on `↥Θ` and satisfies the exterior `liminf` gap on every ball
complement in `↥Θ`. -/
theorem continuousAt_and_liminf_compl_ball_of_segmentConvexOn_strictMin {D : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin D))} {θ₀ : ↥Θ}
    (hθ₀_int : (θ₀ : EuclideanSpace ℝ (Fin D)) ∈ interior Θ)
    {f_n : ℕ → EuclideanSpace ℝ (Fin D) → ℝ} (hf_conv : ∀ n, SegmentConvexOn Θ (f_n n))
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hcvg : ∀ θ : ↥Θ, Tendsto (fun n ↦ f_n n θ) atTop (𝓝 (f θ)))
    (hf_min : ∀ θ : ↥Θ, θ ≠ θ₀ → f θ₀ < f θ) :
    ContinuousAt (fun θ : ↥Θ ↦ f θ) θ₀ ∧ ∀ ε > 0, (f θ₀ : EReal) <
      Filter.liminf (fun n ↦ ⨅ θ ∈ (Metric.ball θ₀ ε : Set ↥Θ)ᶜ, (f_n n θ : EReal)) atTop := by
  obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hθ₀_int)
  exact continuousAt_and_liminf_of_ball_strictMin hr hr_sub hf_conv hcvg fun x hx hne ↦
    hf_min ⟨x, hr_sub hx⟩ fun hsub_eq ↦ hne (congrArg Subtype.val hsub_eq)

/-- Implication `3b ⇒ 1`: if `Θ ⊆ ℝ^D`, `θ₀.1 ∈ interior Θ`, `f_n` is segmentwise convex on `Θ` and
converges pointwise on `Θ` to `f`, and near `θ₀` the limit `f` is differentiable with
`fderiv ℝ f θ₀ = 0`, `DifferentiableAt ℝ (fderiv ℝ f) θ₀`, and positive definite coordinate Hessian
matrix `(Matrix.of fun i j ↦ TauCeti.coordinateDeriv [i, j] f θ₀).PosDef`, then `θ ↦ f θ` is
continuous at `θ₀` on `↥Θ` and satisfies the exterior `liminf` gap on every ball complement in
`↥Θ`. -/
theorem continuousAt_and_liminf_compl_ball_of_segmentConvexOn_posDef {D : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin D))} {θ₀ : ↥Θ}
    (hθ₀_int : (θ₀ : EuclideanSpace ℝ (Fin D)) ∈ interior Θ)
    {f_n : ℕ → EuclideanSpace ℝ (Fin D) → ℝ} (hf_conv : ∀ n, SegmentConvexOn Θ (f_n n))
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hcvg : ∀ θ : ↥Θ, Tendsto (fun n ↦ f_n n θ) atTop (𝓝 (f θ)))
    (hf_diff : ∀ᶠ x in 𝓝 (θ₀ : EuclideanSpace ℝ (Fin D)), DifferentiableAt ℝ f x)
    (hf_grad : fderiv ℝ f (θ₀ : EuclideanSpace ℝ (Fin D)) = 0)
    (hf_hess_diff : DifferentiableAt ℝ (fderiv ℝ f) (θ₀ : EuclideanSpace ℝ (Fin D)))
    (hf_pos : (Matrix.of fun i j ↦
      TauCeti.coordinateDeriv [i, j] f (θ₀ : EuclideanSpace ℝ (Fin D))).PosDef) :
    ContinuousAt (fun θ : ↥Θ ↦ f θ) θ₀ ∧ ∀ ε > 0, (f θ₀ : EReal) <
      Filter.liminf (fun n ↦ ⨅ θ ∈ (Metric.ball θ₀ ε : Set ↥Θ)ᶜ, (f_n n θ : EReal)) atTop := by
  obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hθ₀_int)
  refine continuousAt_and_liminf_of_ball_strictMin hr hr_sub hf_conv hcvg ?_
  exact strictMin_of_segmentConvexOn_tendsto hr_sub (convex_ball _ r) Metric.isOpen_ball
    (Metric.mem_ball_self hr) hf_conv (fun x hx ↦ hcvg ⟨x, hr_sub hx⟩) hf_diff hf_grad hf_hess_diff
    ((posDef_coordinateDeriv_iff_fderiv_pos hf_diff hf_hess_diff).mp hf_pos)

/-- Metric-ball posterior concentration on subsets `Θ ⊆ ℝ^D` under segmentwise convexity of `f_n`,
interiority `θ₀.1 ∈ interior Θ`, and either `(a)` strict global optimality of `θ₀` on `Θ` or `(b)`
vanishing gradient and positive definite coordinate Hessian of `f` at `θ₀`. -/
theorem tendsto_generalizedPosteriorMeasure_ball_of_segmentConvexOn {D : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin D))} (μ : Measure ↥Θ) [IsProbabilityMeasure μ]
    {f_n : ℕ → EuclideanSpace ℝ (Fin D) → ℝ} (hf_meas : ∀ n, Measurable (fun θ : ↥Θ ↦ f_n n θ))
    (hz : ∀ n, posteriorPartitionLIntegral μ (fun n (θ : ↥Θ) ↦ f_n n θ) n < ∞)
    {θ₀ : ↥Θ} {f : EuclideanSpace ℝ (Fin D) → ℝ} (hpi : ∀ ε > 0, 0 < μ (Metric.ball θ₀ ε))
    (hcvg : ∀ θ : ↥Θ, Tendsto (fun n ↦ f_n n θ) atTop (𝓝 (f θ)))
    (hf_conv : ∀ n, SegmentConvexOn Θ (f_n n))
    (hθ₀_int : (θ₀ : EuclideanSpace ℝ (Fin D)) ∈ interior Θ)
    (hcond : (∀ θ : ↥Θ, θ ≠ θ₀ → f θ₀ < f θ) ∨
      ((∀ᶠ x in 𝓝 (θ₀ : EuclideanSpace ℝ (Fin D)), DifferentiableAt ℝ f x) ∧
        fderiv ℝ f (θ₀ : EuclideanSpace ℝ (Fin D)) = 0 ∧
        DifferentiableAt ℝ (fderiv ℝ f) (θ₀ : EuclideanSpace ℝ (Fin D)) ∧
        (Matrix.of fun i j ↦
          TauCeti.coordinateDeriv [i, j] f (θ₀ : EuclideanSpace ℝ (Fin D))).PosDef))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (generalizedPosteriorMeasure μ (fun n (θ : ↥Θ) ↦ f_n n θ) n).real
        (Metric.ball θ₀ ε)) atTop (𝓝 1) ∧
      Tendsto (fun n ↦ generalizedPosteriorMeasure μ (fun n (θ : ↥Θ) ↦ f_n n θ) n
        (Metric.ball θ₀ ε)) atTop (𝓝 1) := by
  have h1 : ContinuousAt (fun θ : ↥Θ ↦ f θ) θ₀ ∧ ∀ r > 0, (f θ₀ : EReal) <
      Filter.liminf (fun n ↦ ⨅ θ ∈ (Metric.ball θ₀ r : Set ↥Θ)ᶜ, (f_n n θ : EReal)) atTop := by
    rcases hcond with hmin | ⟨hf_diff, hf_grad, hf_hess_diff, hf_pos⟩
    · exact continuousAt_and_liminf_compl_ball_of_segmentConvexOn_strictMin
        hθ₀_int hf_conv hcvg hmin
    · exact continuousAt_and_liminf_compl_ball_of_segmentConvexOn_posDef hθ₀_int hf_conv hcvg
        hf_diff hf_grad hf_hess_diff hf_pos
  exact tendsto_generalizedPosteriorMeasure_ball_of_continuousAt μ hf_meas hz hpi hcvg h1.1 h1.2 hε

end MetricConcentration

/-! ### 5. Planar Gaussian-prior shifted squared-loss benchmark witness -/

section PlanarWitness

/-- Empirical shifted squared-error loss `f_n(θ) = ‖θ - ((n + 1)⁻¹ • e₀)‖ ^ 2` on
`EuclideanSpace ℝ (Fin 2)` converging pointwise to `f(θ) = ‖θ‖ ^ 2` with unique minimizer `0`. -/
def gaussianShiftedLoss (n : ℕ) (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖θ - ((n : ℝ) + 1)⁻¹ • EuclideanSpace.single 0 (1 : ℝ)‖ ^ 2

theorem gaussianShiftedLoss_def (n : ℕ) (θ : EuclideanSpace ℝ (Fin 2)) :
    gaussianShiftedLoss n θ =
      ‖θ - ((n : ℝ) + 1)⁻¹ • EuclideanSpace.single 0 (1 : ℝ)‖ ^ 2 := rfl

@[simp, grind =] theorem gaussianShiftedLoss_apply (n : ℕ) (θ : EuclideanSpace ℝ (Fin 2)) :
    gaussianShiftedLoss n θ =
      ‖θ - ((n : ℝ) + 1)⁻¹ • EuclideanSpace.single 0 (1 : ℝ)‖ ^ 2 := rfl

private lemma convexOn_univ_norm_sub_sq {D : ℕ} (a : EuclideanSpace ℝ (Fin D)) :
    ConvexOn ℝ Set.univ (fun θ : EuclideanSpace ℝ (Fin D) ↦ ‖θ - a‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩
  set x' := x - a; set y' := y - a; have hu1 : u = 1 - v := by linarith
  have hcomb : (u • x + v • y) - a = u • x' + v • y' := by
    dsimp [x', y']; ext i; simp [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, hu1]; ring
  dsimp only; rw [hcomb, smul_eq_mul, smul_eq_mul]
  have hdiff : u * ‖x'‖ ^ 2 + v * ‖y'‖ ^ 2 - ‖u • x' + v • y'‖ ^ 2 = u * v * ‖x' - y'‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq x', ← real_inner_self_eq_norm_sq y',
      ← real_inner_self_eq_norm_sq (u • x' + v • y'), ← real_inner_self_eq_norm_sq (x' - y')]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      inner_sub_left, inner_sub_right, conj_trivial, real_inner_comm y' x', hu1]; ring
  nlinarith [ (by positivity : 0 ≤ u * v * ‖x' - y'‖ ^ 2) ]

/-- Joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` with standard Gaussian prior
`stdGaussian (EuclideanSpace ℝ (Fin 2))` and `gaussianShiftedLoss`: all hypotheses of sublevel
concentration and of metric-ball concentration (direct metric, compact-equicontinuous on
`closedBall 0 1`, and segmentwise-convex strict-minimum and positive-definite-Hessian regimes on
`↥Set.univ`) hold simultaneously, with posterior concentration at `0`. -/
theorem tendsto_generalizedPosteriorMeasure_gaussianShiftedLossWitness {ε : ℝ} (hε : 0 < ε) :
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) := stdGaussian (EuclideanSpace ℝ (Fin 2))
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun θ ↦ ‖θ‖ ^ 2
    let K : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let e := (MeasurableEquiv.Set.univ (EuclideanSpace ℝ (Fin 2))).symm
    let μ_univ : Measure ↥(Set.univ : Set (EuclideanSpace ℝ (Fin 2))) := μ.map e
    (∀ n, posteriorPartitionLIntegral μ gaussianShiftedLoss n < ∞) ∧
      EquicontinuousOn gaussianShiftedLoss K ∧
      (∀ n, SegmentConvexOn (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) (gaussianShiftedLoss n)) ∧
      (Matrix.of fun i j : Fin 2 ↦ TauCeti.coordinateDeriv [i, j] f 0).PosDef ∧
      Tendsto (fun n ↦ (generalizedPosteriorMeasure μ gaussianShiftedLoss n).real
          {θ | f θ < f 0 + ε}) atTop (𝓝 1) ∧
      Tendsto (fun n ↦ (generalizedPosteriorMeasure μ gaussianShiftedLoss n).real
          (Metric.ball 0 ε)) atTop (𝓝 1) ∧
      Tendsto (fun n ↦ (generalizedPosteriorMeasure μ_univ
          (fun n (θ : ↥(Set.univ : Set (EuclideanSpace ℝ (Fin 2)))) ↦ gaussianShiftedLoss n θ)
          n).real (Metric.ball (⟨0, trivial⟩ : ↥(Set.univ : Set (EuclideanSpace ℝ (Fin 2)))) ε))
        atTop (𝓝 1) := by
  intro μ f K e μ_univ
  set a : ℕ → EuclideanSpace ℝ (Fin 2) :=
    fun n ↦ ((n : ℝ) + 1)⁻¹ • EuclideanSpace.single 0 (1 : ℝ)
  have ha_norm : ∀ n, ‖a n‖ = ((n : ℝ) + 1)⁻¹ := fun n ↦ by
    simp [a, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹),
      PiLp.norm_single]
  have ha_le_one : ∀ n, ‖a n‖ ≤ 1 := fun n ↦
    (ha_norm n).trans_le (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have hf_meas : ∀ n, Measurable (gaussianShiftedLoss n) := fun n ↦ by
    unfold gaussianShiftedLoss; fun_prop
  have hz : ∀ n, posteriorPartitionLIntegral μ gaussianShiftedLoss n < ∞ := fun n ↦ by
    rw [posteriorPartitionLIntegral_def]
    calc ∫⁻ θ, ENNReal.ofReal (Real.exp (-(n : ℝ) * gaussianShiftedLoss n θ)) ∂μ
        ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂μ := lintegral_mono fun θ ↦ by
            have hnn : 0 ≤ gaussianShiftedLoss n θ := sq_nonneg _
            exact ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr
              (by nlinarith [Nat.cast_nonneg (α := ℝ) n]))
      _ = 1 := by simp [μ]
      _ < ∞ := ENNReal.one_lt_top
  have hpi_ball : ∀ r > 0, 0 < μ (Metric.ball 0 r) := fun r hr ↦
    (Measure.mem_support_iff_forall 0).mp
      (by simp [μ, TauCeti.Probability.support_stdGaussian]) _ (Metric.ball_mem_nhds 0 hr)
  have hcvg : ∀ θ, Tendsto (fun n ↦ gaussianShiftedLoss n θ) atTop (𝓝 (f θ)) := fun θ ↦ by
    have ha_zero : Tendsto a atTop (𝓝 0) := by
      have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [a] using hinv.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    simpa [gaussianShiftedLoss, f] using ((tendsto_const_nhds.sub ha_zero).norm).pow 2
  have heq_K : EquicontinuousOn gaussianShiftedLoss K := by
    refine (UniformEquicontinuousOn.equicontinuousOn (F := gaussianShiftedLoss) (S := K)) ?_
    intro U hU; obtain ⟨δ, hδ, hδU⟩ := Metric.mem_uniformity_dist.mp hU
    rw [Filter.eventually_inf_principal]
    refine Metric.mem_uniformity_dist.mpr ⟨δ / 5, by positivity, fun {x y} hxy ⟨hxK, hyK⟩ n ↦ ?_⟩
    apply hδU; rw [Real.dist_eq]
    have hx_norm : ‖x‖ ≤ 1 := by simpa [K, Metric.mem_closedBall] using hxK
    have hy_norm : ‖y‖ ≤ 1 := by simpa [K, Metric.mem_closedBall] using hyK
    have hxa : ‖x - a n‖ ≤ 2 := (norm_sub_le x (a n)).trans (by linarith [ha_le_one n])
    have hya : ‖y - a n‖ ≤ 2 := (norm_sub_le y (a n)).trans (by linarith [ha_le_one n])
    have hdiff_norm : |‖x - a n‖ - ‖y - a n‖| ≤ dist x y := by
      simpa [dist_eq_norm] using abs_norm_sub_norm_le (x - a n) (y - a n)
    have hsq_diff : |gaussianShiftedLoss n x - gaussianShiftedLoss n y| ≤ 4 * dist x y := by
      dsimp [gaussianShiftedLoss]
      rw [show ‖x - a n‖ ^ 2 - ‖y - a n‖ ^ 2 =
          (‖x - a n‖ - ‖y - a n‖) * (‖x - a n‖ + ‖y - a n‖) by ring, abs_mul,
        abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      calc |‖x - a n‖ - ‖y - a n‖| * (‖x - a n‖ + ‖y - a n‖)
          ≤ dist x y * 4 := mul_le_mul hdiff_norm (by linarith) (by positivity) dist_nonneg
        _ = 4 * dist x y := mul_comm _ _
    linarith
  have hmin_Kc : (f 0 : EReal) <
      Filter.liminf (fun n ↦ ⨅ θ ∈ Kᶜ, (gaussianShiftedLoss n θ : EReal)) atTop := by
    rw [show f 0 = 0 by simp [f]]
    refine coe_lt_liminf_biInf_iff.mpr ⟨1 / 4, by norm_num, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn θ hθ
    have hθ_gt : 1 < ‖θ‖ := by simpa [K, Metric.mem_closedBall] using hθ
    have ha_half : ‖a n‖ ≤ 1 / 2 := by
      rw [ha_norm n]
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      exact one_div (2 : ℝ) ▸ inv_anti₀ zero_lt_two (by linarith)
    have hge_half : 1 / 2 ≤ ‖θ - a n‖ := by linarith [norm_sub_norm_le θ (a n)]
    dsimp [gaussianShiftedLoss]; nlinarith
  have hf_min_K : ∀ θ ∈ K, θ ≠ 0 → f 0 < f θ := fun θ _ hne ↦ by
    simp only [f, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  have h0_intK : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior K :=
    Metric.ball_subset_interior_closedBall (Metric.mem_ball_self zero_lt_one)
  have hball_conc := (tendsto_generalizedPosteriorMeasure_ball_of_equicontinuousOn_compact
    μ hf_meas hz hpi_ball hcvg (isCompact_closedBall 0 1) heq_K h0_intK hf_min_K hmin_Kc hε).1
  obtain ⟨hcont0, hmin_balls⟩ := continuousAt_and_liminf_compl_ball_of_equicontinuousOn_compact
    hcvg (isCompact_closedBall 0 1) heq_K h0_intK hf_min_K hmin_Kc
  have hsublevel_conc : Tendsto (fun n ↦ (generalizedPosteriorMeasure μ gaussianShiftedLoss n).real
      {θ | f θ < f 0 + ε}) atTop (𝓝 1) := by
    refine (tendsto_generalizedPosteriorMeasure_sublevel μ hf_meas hz hcvg
      (fun r hr ↦ ?_) (fun r hr ↦ ?_) hε).1
    · obtain ⟨δ, hδ, hδ_sub⟩ := Metric.continuousAt_iff.mp hcont0 r hr
      refine (hpi_ball δ hδ).trans_le (measure_mono fun θ hθ ↦ ?_)
      have hlt : |f θ - f 0| < r := by simpa [Real.dist_eq] using hδ_sub hθ
      change f θ < f 0 + r; linarith [(abs_lt.mp hlt).2]
    · obtain ⟨δ, hδ, hδ_sub⟩ := Metric.continuousAt_iff.mp hcont0 r hr
      refine coe_lt_liminf_biInf_mono (compl_subset_compl.mpr fun θ hθ ↦ ?_) (hmin_balls δ hδ)
      have hlt : |f θ - f 0| < r := by simpa [Real.dist_eq] using hδ_sub hθ
      change f θ < f 0 + r; linarith [(abs_lt.mp hlt).2]
  have hf_conv : ∀ n,
      SegmentConvexOn (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) (gaussianShiftedLoss n) :=
    fun n ↦ (convexOn_univ_norm_sub_sq (a n)).segmentConvexOn
  let A_lin : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (2 : ℝ) • (InnerProductSpace.toDualMap ℝ (EuclideanSpace ℝ (Fin 2))).toContinuousLinearMap
  have hf_has1 : ∀ x : EuclideanSpace ℝ (Fin 2), HasFDerivAt f (A_lin x) x := fun x ↦ by
    have hinner := (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
    have hfun : (fun z : EuclideanSpace ℝ (Fin 2) ↦ ⟪id z, id z⟫_ℝ) = f :=
      funext fun z ↦ real_inner_self_eq_norm_sq z
    rw [hfun] at hinner; refine hinner.congr_fderiv ?_
    ext y; simp [A_lin, innerSL_apply_apply ℝ, real_inner_comm y x, two_mul]
  have hfv1 : fderiv ℝ f = A_lin := funext fun x ↦ (hf_has1 x).fderiv
  have hfv2 : fderiv ℝ (fderiv ℝ f) 0 = A_lin := hfv1 ▸ A_lin.hasFDerivAt.fderiv
  have hf_diff : ∀ᶠ x in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), DifferentiableAt ℝ f x :=
    Eventually.of_forall fun x ↦ (hf_has1 x).differentiableAt
  have hf_hess_diff : DifferentiableAt ℝ (fderiv ℝ f) 0 := hfv1 ▸ A_lin.differentiableAt
  have hf_grad0 : fderiv ℝ f 0 = 0 := by rw [hfv1]; simp [A_lin]
  have hf_posDef : (Matrix.of fun i j : Fin 2 ↦ TauCeti.coordinateDeriv [i, j] f 0).PosDef := by
    refine (posDef_coordinateDeriv_iff_fderiv_pos hf_diff hf_hess_diff).mpr fun v hv ↦ ?_
    rw [hfv2]; simp only [A_lin, smul_apply, LinearIsometry.coe_toContinuousLinearMap,
      InnerProductSpace.toDualMap_apply_apply, real_inner_self_eq_norm_sq, smul_eq_mul]
    exact mul_pos zero_lt_two (sq_pos_of_pos (norm_pos_iff.mpr hv))
  have hμ_univ_prob : IsProbabilityMeasure μ_univ :=
    ⟨by rw [Measure.map_apply e.measurable MeasurableSet.univ]; simp [μ]⟩
  have hf_meas_univ : ∀ n, Measurable (fun θ : ↥(Set.univ : Set (EuclideanSpace ℝ (Fin 2))) ↦
      gaussianShiftedLoss n θ) := fun n ↦ by unfold gaussianShiftedLoss; fun_prop
  have hz_univ : ∀ n, posteriorPartitionLIntegral μ_univ
      (fun n (θ : ↥(Set.univ : Set (EuclideanSpace ℝ (Fin 2)))) ↦ gaussianShiftedLoss n θ) n < ∞ :=
    fun n ↦ by
      rw [posteriorPartitionLIntegral_def, lintegral_map (by fun_prop) e.measurable]; exact hz n
  have hpi_univ : ∀ r > 0,
      0 < μ_univ (Metric.ball (⟨0, trivial⟩ : ↥(Set.univ : Set (EuclideanSpace ℝ (Fin 2)))) r) :=
    fun r hr ↦ by
      rw [Measure.map_apply e.measurable measurableSet_ball, show e ⁻¹' Metric.ball
        (⟨0, trivial⟩ : ↥(Set.univ : Set (EuclideanSpace ℝ (Fin 2)))) r = Metric.ball 0 r
        from Set.ext fun x ↦ Iff.rfl]
      exact hpi_ball r hr
  have hseg_conc := (tendsto_generalizedPosteriorMeasure_ball_of_segmentConvexOn μ_univ
    hf_meas_univ hz_univ hpi_univ (fun θ ↦ hcvg θ) hf_conv (by simp)
    (Or.inr ⟨hf_diff, hf_grad0, hf_hess_diff, hf_posDef⟩) hε).1
  exact ⟨hz, heq_K, hf_conv, hf_posDef, hsublevel_conc, hball_conc, hseg_conc⟩
end PlanarWitness
end Papers.arxiv_1907_09611

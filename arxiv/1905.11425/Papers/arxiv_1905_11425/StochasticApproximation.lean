module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zaiwei Chen, Sheng Zhang, Thinh T. Doan,
   John-Paul Clarke, Siva Theja Maguluri, "Finite-Sample Analysis of Nonlinear Stochastic
   Approximation with Applications in Reinforcement Learning", arXiv:1905.11425v7,
   https://arxiv.org/abs/1905.11425. Original paper copyright (c) 2019-2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import PaperLib.LinearAlgebra.Matrix.PerronFrobeniusLimit
public import PaperLib.Probability.MarkovChain.GeometricMixing
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.Process.Filtration
public import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
public import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
public import TauCeti.Probability.Kernel.Composition.Power
public import TauCeti.Probability.Kernel.Matrix.Invariance

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Nonlinear Stochastic Approximation with Markovian and Martingale Difference Noise

Core definitions, structural assumptions, ODE exponential stability, Lemma 5.1 (total variation
distance via Radon-Nikodym derivatives), mixing-time bounds, and finite-chain bridges for the
nonlinear stochastic approximation recursion
$\theta_{k+1} = \theta_k + \alpha_k (F(X_k, \theta_k) + w_k)$.

## Main declarations

* `Papers.arxiv_1905_11425.saTvNorm`,
  `Papers.arxiv_1905_11425.saTvNorm_eq_half_integral_abs_rnDeriv`,
  `Papers.arxiv_1905_11425.norm_integral_sub_integral_le_two_mul_saTvNorm`: total variation
  distance (normalized in $[0, 1]$), Radon-Nikodym integral identity (Lemma 5.1), and
  bounded expectation difference bound.
* `Papers.arxiv_1905_11425.saIter`, `Papers.arxiv_1905_11425.barF`: noisy stochastic
  approximation trajectory $\theta_{k+1} = \theta_k + \alpha_k (F(x_k, \theta_k) + w_k)$ and
  stationary mean field $\bar{F}(\theta) = \int_{\mathcal{X}} F(x, \theta)\,\mu(dx)$.
* `Papers.arxiv_1905_11425.IsUniformLipschitzSA`: uniform Lipschitz and zero-growth condition
  on $F$ (Assumption 2.1), with affine growth bounds for $F$ and $\bar{F}$.
* `Papers.arxiv_1905_11425.IsExponentiallyDissipativeSA`: unique equilibrium and negative-drift
  coercivity condition on $\bar{F}$ (Assumption 2.2), with quadratic Lyapunov decay for the ODE
  $\dot{\theta}(t) = \bar{F}(\theta(t))$ and $\alpha \le L_1$ when $d \ge 1$.
* `Papers.arxiv_1905_11425.IsGeomErgodicChain`, `Papers.arxiv_1905_11425.IsMartingaleDiffNoise`,
  `Papers.arxiv_1905_11425.saMixingTime`,
  `Papers.arxiv_1905_11425.exists_mixingTime_le_log_add_one`: uniform geometric ergodicity and
  martingale difference noise assumptions (Assumption 2.3), total-variation mixing time $t_\delta$
  (Definition 2.1), logarithmic mixing bound, and finite irreducible aperiodic chain bridge.
* `Papers.arxiv_1905_11425.IsValidSAStepSize`, `Papers.arxiv_1905_11425.stepSum`,
  `Papers.arxiv_1905_11425.effectiveStepSize`: step-size schedule conditions (Condition 2.1).

## Source correspondence

Corresponds to `QLFA_Paper.tex` (`arXiv:1905.11425v7`, updated
2022-01-26, Section 2 and Appendix A.4 Lemma 5.1).
-/

@[expose] public section

open Filter Finset Matrix MeasureTheory ODE ProbabilityTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_1905_11425

/-! ### 1. Total Variation Distance and Radon-Nikodym Formula (Lemma 5.1) -/

section TotalVariationAndRN

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- Total variation distance normalized to $[0, 1]$ for probability measures:
$\|\mu_1 - \mu_2\|_{\mathrm{TV}} = \frac{1}{2}\,\mathrm{tvDist}(\mu_1, \mu_2)$. -/
noncomputable def saTvNorm (μ₁ μ₂ : Measure 𝒳) : ℝ :=
  (1 / 2 : ℝ) * MeasureTheory.tvDist μ₁ μ₂

/-- Definitional unfolding of `saTvNorm`. -/
theorem saTvNorm_def (μ₁ μ₂ : Measure 𝒳) :
    saTvNorm μ₁ μ₂ = (1 / 2 : ℝ) * MeasureTheory.tvDist μ₁ μ₂ := rfl

/-- Nonnegativity of `saTvNorm`. -/
theorem saTvNorm_nonneg (μ₁ μ₂ : Measure 𝒳) : 0 ≤ saTvNorm μ₁ μ₂ :=
  mul_nonneg (by norm_num) MeasureTheory.tvDist_nonneg

/-- Symmetry of `saTvNorm`. -/
theorem saTvNorm_comm (μ₁ μ₂ : Measure 𝒳) : saTvNorm μ₁ μ₂ = saTvNorm μ₂ μ₁ := by
  simp only [saTvNorm_def, MeasureTheory.tvDist_comm]

/-- For probability measures, `saTvNorm μ₁ μ₂ ≤ 1`. -/
theorem saTvNorm_le_one (μ₁ μ₂ : Measure 𝒳)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    saTvNorm μ₁ μ₂ ≤ 1 := by
  have hsup : (⨆ (A : Set 𝒳) (_ : MeasurableSet A), μ₁ A - μ₂ A) ≤ (1 : ℝ≥0∞) :=
    iSup₂_le fun A _ ↦ tsub_le_self.trans prob_le_one
  have hetv : MeasureTheory.etvDist μ₁ μ₂ ≤ 2 * (1 : ℝ≥0∞) := by
    rw [MeasureTheory.etvDist_eq_two_mul_iSup_sub (by simp)]
    exact mul_le_mul_right hsup 2
  have htv : MeasureTheory.tvDist μ₁ μ₂ ≤ 2 := by
    rw [MeasureTheory.tvDist]
    calc (MeasureTheory.etvDist μ₁ μ₂).toReal
        ≤ (2 * (1 : ℝ≥0∞)).toReal := ENNReal.toReal_mono (by norm_num) hetv
      _ = 2 := by norm_num
  rw [saTvNorm_def]
  linarith

/-- Total variation distance from a Dirac mass to a probability measure equals `1 - ν.real {x}`. -/
theorem saTvNorm_dirac_left (x : 𝒳) (ν : Measure 𝒳) [IsProbabilityMeasure ν] :
    saTvNorm (Measure.dirac x) ν = 1 - ν.real {x} := by
  rw [saTvNorm_def, MeasureTheory.tvDist_dirac_left]
  ring

/-- **Lemma 5.1**: for finite measures $\mu_1, \mu_2$ both absolutely continuous with respect to a
$\sigma$-finite measure $\nu$,
$$\|\mu_1 - \mu_2\|_{\mathrm{TV}} =
\frac{1}{2} \int_{\mathcal{X}} \left| \frac{d\mu_1}{d\nu} - \frac{d\mu_2}{d\nu} \right| d\nu.$$
-/
theorem saTvNorm_eq_half_integral_abs_rnDeriv
    {μ₁ μ₂ ν : Measure 𝒳} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] [SigmaFinite ν]
    (h₁ : μ₁ ≪ ν) (h₂ : μ₂ ≪ ν) :
    saTvNorm μ₁ μ₂ =
      (1 / 2 : ℝ) * ∫ x, |(μ₁.rnDeriv ν x).toReal - (μ₂.rnDeriv ν x).toReal| ∂ν := by
  rw [saTvNorm_def]
  congr 1
  set p₁ := μ₁.rnDeriv ν
  set p₂ := μ₂.rnDeriv ν
  let s : Set 𝒳 := {x | p₁ x ≤ p₂ x}
  have hs : MeasurableSet s :=
    measurableSet_le (Measure.measurable_rnDeriv μ₁ ν) (Measure.measurable_rnDeriv μ₂ ν)
  have hHahn : MeasureTheory.IsHahnDecomposition μ₁ μ₂ s := by
    refine ⟨hs, Measure.le_iff.mpr fun A hA ↦ ?_, Measure.le_iff.mpr fun A hA ↦ ?_⟩
    · rw [Measure.restrict_apply hA, Measure.restrict_apply hA,
        ← Measure.withDensity_rnDeriv_eq μ₁ ν h₁, ← Measure.withDensity_rnDeriv_eq μ₂ ν h₂,
        withDensity_apply _ (hA.inter hs), withDensity_apply _ (hA.inter hs)]
      exact setLIntegral_mono' (hA.inter hs) fun _ hx ↦ hx.2
    · rw [Measure.restrict_apply hA, Measure.restrict_apply hA,
        ← Measure.withDensity_rnDeriv_eq μ₁ ν h₁, ← Measure.withDensity_rnDeriv_eq μ₂ ν h₂,
        withDensity_apply _ (hA.inter hs.compl), withDensity_apply _ (hA.inter hs.compl)]
      refine setLIntegral_mono' (hA.inter hs.compl) fun _ hx ↦ ?_
      have hxnot : ¬ (p₁ _ ≤ p₂ _) := hx.2
      exact (not_le.mp hxnot).le
  have hp₁_int : Integrable (fun x ↦ (p₁ x).toReal) ν := Measure.integrable_toReal_rnDeriv
  have hp₂_int : Integrable (fun x ↦ (p₂ x).toReal) ν := Measure.integrable_toReal_rnDeriv
  have hp₁_top : ∀ᵐ x ∂ν, p₁ x < ⊤ := Measure.rnDeriv_lt_top μ₁ ν
  have hp₂_top : ∀ᵐ x ∂ν, p₂ x < ⊤ := Measure.rnDeriv_lt_top μ₂ ν
  have hdiff_s : μ₂.real s - μ₁.real s =
      ∫ x in s, |(p₁ x).toReal - (p₂ x).toReal| ∂ν := by
    rw [← Measure.setIntegral_toReal_rnDeriv' h₁ hs,
      ← Measure.setIntegral_toReal_rnDeriv' h₂ hs,
      ← integral_sub hp₂_int.integrableOn hp₁_int.integrableOn]
    refine setIntegral_congr_ae hs ?_
    filter_upwards [hp₁_top, hp₂_top] with x hx₁ hx₂ hxs
    have hle : (p₁ x).toReal ≤ (p₂ x).toReal := ENNReal.toReal_mono hx₂.ne hxs
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
  have hdiff_sc : μ₁.real sᶜ - μ₂.real sᶜ =
      ∫ x in sᶜ, |(p₁ x).toReal - (p₂ x).toReal| ∂ν := by
    rw [← Measure.setIntegral_toReal_rnDeriv' h₁ hs.compl,
      ← Measure.setIntegral_toReal_rnDeriv' h₂ hs.compl,
      ← integral_sub hp₁_int.integrableOn hp₂_int.integrableOn]
    refine setIntegral_congr_ae hs.compl ?_
    filter_upwards [hp₁_top, hp₂_top] with x hx₁ hx₂ hxsc
    have hge : (p₂ x).toReal ≤ (p₁ x).toReal := by
      have hxnot : ¬ (p₁ x ≤ p₂ x) := hxsc
      exact ENNReal.toReal_mono hx₁.ne (not_le.mp hxnot).le
    rw [abs_of_nonneg (sub_nonneg.mpr hge)]
  rw [hHahn.tvDist_eq, hdiff_s, hdiff_sc]
  exact integral_add_compl hs (hp₁_int.sub hp₂_int).abs

/-- **Expectation difference under total variation (Lemma 5.1 corollary)**: for finite measures
$\mu_1, \mu_2$ and any strongly measurable bounded function $g : \mathcal{X} \to E$ with
$\|g(x)\| \le M$,
$$\left\| \int_{\mathcal{X}} g\,d\mu_1 - \int_{\mathcal{X}} g\,d\mu_2 \right\| \le
2 M \|\mu_1 - \mu_2\|_{\mathrm{TV}}.$$ -/
theorem norm_integral_sub_integral_le_two_mul_saTvNorm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ₁ μ₂ : Measure 𝒳} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    {g : 𝒳 → E} (hg : StronglyMeasurable g) {M : ℝ} (hM : ∀ x, ‖g x‖ ≤ M) :
    ‖∫ x, g x ∂μ₁ - ∫ x, g x ∂μ₂‖ ≤ 2 * M * saTvNorm μ₁ μ₂ := by
  by_cases hne : Nonempty 𝒳
  · have hM_pos : 0 ≤ M := (norm_nonneg (g hne.some)).trans (hM hne.some)
    let ν : Measure 𝒳 := μ₁ + μ₂
    have h₁ : μ₁ ≪ ν := (Measure.le_add_right le_rfl).absolutelyContinuous
    have h₂ : μ₂ ≪ ν := (Measure.le_add_left le_rfl).absolutelyContinuous
    have hν_fin : IsFiniteMeasure ν := inferInstance
    set p₁ := μ₁.rnDeriv ν
    set p₂ := μ₂.rnDeriv ν
    have hp₁_int : Integrable (fun x ↦ (p₁ x).toReal • g x) ν := by
      refine (integrable_withDensity_iff_integrable_smul₀'
        (Measure.measurable_rnDeriv _ _).aemeasurable (Measure.rnDeriv_lt_top μ₁ ν)).mp ?_
      rw [Measure.withDensity_rnDeriv_eq μ₁ ν h₁]
      exact ⟨hg.aestronglyMeasurable, .of_bounded (Eventually.of_forall hM)⟩
    have hp₂_int : Integrable (fun x ↦ (p₂ x).toReal • g x) ν := by
      refine (integrable_withDensity_iff_integrable_smul₀'
        (Measure.measurable_rnDeriv _ _).aemeasurable (Measure.rnDeriv_lt_top μ₂ ν)).mp ?_
      rw [Measure.withDensity_rnDeriv_eq μ₂ ν h₂]
      exact ⟨hg.aestronglyMeasurable, .of_bounded (Eventually.of_forall hM)⟩
    have hI₁ : ∫ x, g x ∂μ₁ = ∫ x, (p₁ x).toReal • g x ∂ν := by
      conv_lhs => rw [← Measure.withDensity_rnDeriv_eq μ₁ ν h₁]
      exact integral_withDensity_eq_integral_toReal_smul
        (Measure.measurable_rnDeriv μ₁ ν) (Measure.rnDeriv_lt_top μ₁ ν) g
    have hI₂ : ∫ x, g x ∂μ₂ = ∫ x, (p₂ x).toReal • g x ∂ν := by
      conv_lhs => rw [← Measure.withDensity_rnDeriv_eq μ₂ ν h₂]
      exact integral_withDensity_eq_integral_toReal_smul
        (Measure.measurable_rnDeriv μ₂ ν) (Measure.rnDeriv_lt_top μ₂ ν) g
    have hsub : ∫ x, g x ∂μ₁ - ∫ x, g x ∂μ₂ =
        ∫ x, ((p₁ x).toReal - (p₂ x).toReal) • g x ∂ν := by
      rw [hI₁, hI₂, ← integral_sub hp₁_int hp₂_int]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp only [sub_smul]
    have htv : saTvNorm μ₁ μ₂ = (1 / 2 : ℝ) * ∫ x, |(p₁ x).toReal - (p₂ x).toReal| ∂ν :=
      saTvNorm_eq_half_integral_abs_rnDeriv h₁ h₂
    have habs_int : Integrable (fun x ↦ |(p₁ x).toReal - (p₂ x).toReal|) ν :=
      (Measure.integrable_toReal_rnDeriv.sub Measure.integrable_toReal_rnDeriv).abs
    calc ‖∫ x, g x ∂μ₁ - ∫ x, g x ∂μ₂‖
        = ‖∫ x, ((p₁ x).toReal - (p₂ x).toReal) • g x ∂ν‖ := by rw [hsub]
      _ ≤ ∫ x, ‖((p₁ x).toReal - (p₂ x).toReal) • g x‖ ∂ν :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x, M * |(p₁ x).toReal - (p₂ x).toReal| ∂ν := by
          refine integral_mono ?_ (habs_int.const_mul M) fun x ↦ ?_
          · exact (hp₁_int.sub hp₂_int).congr
              (Eventually.of_forall fun x ↦ (sub_smul _ _ _).symm) |>.norm
          · rw [norm_smul, Real.norm_eq_abs, mul_comm M _]
            exact mul_le_mul_of_nonneg_left (hM x) (abs_nonneg _)
      _ = M * ∫ x, |(p₁ x).toReal - (p₂ x).toReal| ∂ν := integral_const_mul M _
      _ = 2 * M * saTvNorm μ₁ μ₂ := by rw [htv]; ring
  · have hempty : IsEmpty 𝒳 := not_nonempty_iff.mp hne
    have hμ₁0 : μ₁ = 0 := Measure.eq_zero_of_isEmpty μ₁
    have hμ₂0 : μ₂ = 0 := Measure.eq_zero_of_isEmpty μ₂
    simp [hμ₁0, hμ₂0, saTvNorm_def]

/-- Data processing inequality for Markov kernels in normalized total variation:
$\|\nu_1 \kappa - \nu_2 \kappa\|_{\mathrm{TV}} \le \|\nu_1 - \nu_2\|_{\mathrm{TV}}$. -/
theorem saTvNorm_comp_le (κ : Kernel 𝒳 𝒳) [IsMarkovKernel κ]
    (ν₁ ν₂ : Measure 𝒳) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    saTvNorm (κ ∘ₘ ν₁) (κ ∘ₘ ν₂) ≤ saTvNorm ν₁ ν₂ := by
  have heq : (κ ∘ₘ ν₁) Set.univ = (κ ∘ₘ ν₂) Set.univ := by simp
  have hsup : (⨆ (A : Set 𝒳) (_ : MeasurableSet A), (κ ∘ₘ ν₁) A - (κ ∘ₘ ν₂) A) ≤
      ENNReal.ofReal (saTvNorm ν₁ ν₂) := by
    refine iSup₂_le fun A hA ↦ ?_
    refine tsub_le_iff_left.mpr ?_
    have hbound : |(κ ∘ₘ ν₁).real A - (κ ∘ₘ ν₂).real A| ≤ saTvNorm ν₁ ν₂ := by
      let g : 𝒳 → ℝ := fun x ↦ (κ x).real A - 1 / 2
      have hg : StronglyMeasurable g :=
        ((κ.measurable_coe hA).ennreal_toReal.sub measurable_const).stronglyMeasurable
      have hM : ∀ x, ‖g x‖ ≤ 1 / 2 := fun x ↦ by
        rw [Real.norm_eq_abs, abs_sub_le_iff]
        have h0 : 0 ≤ (κ x).real A := measureReal_nonneg
        have h1 : (κ x).real A ≤ 1 := measureReal_le_one
        constructor <;> linarith
      have hI₁ : ((κ ∘ₘ ν₁).real A - 1 / 2) = ∫ x, g x ∂ν₁ := by
        rw [Measure.real_def, Measure.bind_apply hA κ.aemeasurable]
        have hint : Integrable (fun x ↦ (κ x).real A) ν₁ :=
          ⟨(κ.measurable_coe hA).ennreal_toReal.aestronglyMeasurable,
            .of_bounded (Eventually.of_forall fun x ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
              exact measureReal_le_one)⟩
        rw [integral_sub hint (integrable_const _)]
        simp_rw [Measure.real_def]
        rw [integral_toReal (κ.measurable_coe hA).aemeasurable
          (Eventually.of_forall fun _ ↦ measure_lt_top _ _)]
        simp
      have hI₂ : ((κ ∘ₘ ν₂).real A - 1 / 2) = ∫ x, g x ∂ν₂ := by
        rw [Measure.real_def, Measure.bind_apply hA κ.aemeasurable]
        have hint : Integrable (fun x ↦ (κ x).real A) ν₂ :=
          ⟨(κ.measurable_coe hA).ennreal_toReal.aestronglyMeasurable,
            .of_bounded (Eventually.of_forall fun x ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
              exact measureReal_le_one)⟩
        rw [integral_sub hint (integrable_const _)]
        simp_rw [Measure.real_def]
        rw [integral_toReal (κ.measurable_coe hA).aemeasurable
          (Eventually.of_forall fun _ ↦ measure_lt_top _ _)]
        simp
      have hdiff : (κ ∘ₘ ν₁).real A - (κ ∘ₘ ν₂).real A = ∫ x, g x ∂ν₁ - ∫ x, g x ∂ν₂ := by
        linarith
      rw [hdiff, ← Real.norm_eq_abs]
      calc ‖∫ x, g x ∂ν₁ - ∫ x, g x ∂ν₂‖
          ≤ 2 * (1 / 2) * saTvNorm ν₁ ν₂ := norm_integral_sub_integral_le_two_mul_saTvNorm hg hM
        _ = saTvNorm ν₁ ν₂ := by ring
    have hreal : (κ ∘ₘ ν₁).real A ≤ (κ ∘ₘ ν₂).real A + saTvNorm ν₁ ν₂ := by
      linarith [(abs_le.mp hbound).2]
    have hofReal := ENNReal.ofReal_le_ofReal hreal
    rwa [ENNReal.ofReal_add measureReal_nonneg (saTvNorm_nonneg ν₁ ν₂),
      ofReal_measureReal, ofReal_measureReal] at hofReal
  have hetv : MeasureTheory.etvDist (κ ∘ₘ ν₁) (κ ∘ₘ ν₂) ≤ 2 * ENNReal.ofReal (saTvNorm ν₁ ν₂) := by
    rw [MeasureTheory.etvDist_eq_two_mul_iSup_sub heq]
    exact mul_le_mul_right hsup 2
  have htv : MeasureTheory.tvDist (κ ∘ₘ ν₁) (κ ∘ₘ ν₂) ≤ 2 * saTvNorm ν₁ ν₂ := by
    rw [MeasureTheory.tvDist]
    calc (MeasureTheory.etvDist (κ ∘ₘ ν₁) (κ ∘ₘ ν₂)).toReal
        ≤ (2 * ENNReal.ofReal (saTvNorm ν₁ ν₂)).toReal :=
          ENNReal.toReal_mono (by simp [ENNReal.mul_eq_top]) hetv
      _ = 2 * saTvNorm ν₁ ν₂ := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat,
            ENNReal.toReal_ofReal (saTvNorm_nonneg ν₁ ν₂)]
  rw [saTvNorm_def]
  linarith

end TotalVariationAndRN

/-! ### 2. Algorithm Recursion and Stationary Mean Field -/

section AlgorithmAndMeanField

variable {𝒳 : Type*} {d : ℕ}

/-- Trajectory of the stochastic approximation algorithm
$\theta_{k+1} = \theta_k + \alpha_k (F(x_k, \theta_k) + w_k)$ driven by sample path
`x : ℕ → 𝒳`, step sizes `α : ℕ → ℝ`, noise sequence `w : ℕ → EuclideanSpace ℝ (Fin d)`,
and initial point `θ₀ : EuclideanSpace ℝ (Fin d)`. -/
def saIter (F : 𝒳 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (α : ℕ → ℝ) (w : ℕ → EuclideanSpace ℝ (Fin d))
    (θ₀ : EuclideanSpace ℝ (Fin d)) (x : ℕ → 𝒳) :
    ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => θ₀
  | k + 1 => saIter F α w θ₀ x k + α k • (F (x k) (saIter F α w θ₀ x k) + w k)

/-- Definitional unfolding of `saIter`. -/
theorem saIter_def (F : 𝒳 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (α : ℕ → ℝ) (w : ℕ → EuclideanSpace ℝ (Fin d))
    (θ₀ : EuclideanSpace ℝ (Fin d)) (x : ℕ → 𝒳) (k : ℕ) :
    saIter F α w θ₀ x k =
      match k with
      | 0 => θ₀
      | m + 1 => saIter F α w θ₀ x m + α m • (F (x m) (saIter F α w θ₀ x m) + w m) := by
  cases k <;> rfl

/-- At step `0`, `saIter` equals the initialization `θ₀`. -/
@[simp]
theorem saIter_zero (F : 𝒳 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (α : ℕ → ℝ) (w : ℕ → EuclideanSpace ℝ (Fin d))
    (θ₀ : EuclideanSpace ℝ (Fin d)) (x : ℕ → 𝒳) :
    saIter F α w θ₀ x 0 = θ₀ := rfl

/-- One-step recursion for `saIter`:
`saIter F α w θ₀ x (k + 1) = saIter F α w θ₀ x k + α k • (F (x k) (saIter F α w θ₀ x k) + w k)`.
-/
@[simp]
theorem saIter_succ (F : 𝒳 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (α : ℕ → ℝ) (w : ℕ → EuclideanSpace ℝ (Fin d))
    (θ₀ : EuclideanSpace ℝ (Fin d)) (x : ℕ → 𝒳) (k : ℕ) :
    saIter F α w θ₀ x (k + 1) =
      saIter F α w θ₀ x k + α k • (F (x k) (saIter F α w θ₀ x k) + w k) := rfl

/-- Stationary mean field $\bar{F}(\theta) = \mathbb{E}_\mu[F(X, \theta)] =
\int_{\mathcal{X}} F(x, \theta)\,\mu(dx)$ on a general measurable state space $\mathcal{X}$. -/
noncomputable def barF [MeasurableSpace 𝒳]
    (F : 𝒳 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μ : Measure 𝒳) (θ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∫ x, F x θ ∂μ

/-- Definitional unfolding of `barF`. -/
theorem barF_def [MeasurableSpace 𝒳]
    (F : 𝒳 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μ : Measure 𝒳) (θ : EuclideanSpace ℝ (Fin d)) :
    barF F μ θ = ∫ x, F x θ ∂μ := rfl

/-- Evaluation of `barF` on a finite space reduces to a finite weighted sum. -/
theorem barF_eq_sum [Fintype 𝒳] [MeasurableSpace 𝒳] [DiscreteMeasurableSpace 𝒳]
    (F : 𝒳 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μ : Measure 𝒳) [IsFiniteMeasure μ] (θ : EuclideanSpace ℝ (Fin d)) :
    barF F μ θ = ∑ x : 𝒳, μ.real {x} • F x θ := by
  rw [barF_def, integral_fintype (μ := μ) .of_finite]

end AlgorithmAndMeanField

/-! ### 3. Uniform Lipschitz Continuity and Affine Growth Bounds (Assumption 2.1) -/

section UniformLipschitz

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {d : ℕ}

/-- **Assumption 2.1**: $F(x, \theta)$ is measurable in $x$, uniformly $L_1$-Lipschitz in
$\theta$ across all $x \in \mathcal{X}$ with $L_1 > 0$, and satisfies
$\sup_{x \in \mathcal{X}} \|F(x, 0)\| \le L_1$. -/
def IsUniformLipschitzSA
    (F : 𝒳 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (L₁ : ℝ) : Prop :=
  0 < L₁ ∧
    (∀ θ, Measurable (fun x ↦ F x θ)) ∧
    (∀ x θ₁ θ₂, ‖F x θ₁ - F x θ₂‖ ≤ L₁ * ‖θ₁ - θ₂‖) ∧
    (∀ x, ‖F x 0‖ ≤ L₁)

/-- Characterization of `IsUniformLipschitzSA`. -/
@[simp]
theorem isUniformLipschitzSA_iff
    {F : 𝒳 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L₁ : ℝ} :
    IsUniformLipschitzSA F L₁ ↔
      0 < L₁ ∧ (∀ θ, Measurable (fun x ↦ F x θ)) ∧
        (∀ x θ₁ θ₂, ‖F x θ₁ - F x θ₂‖ ≤ L₁ * ‖θ₁ - θ₂‖) ∧ (∀ x, ‖F x 0‖ ≤ L₁) :=
  Iff.rfl

/-- Strict positivity of the Lipschitz constant `L₁`. -/
theorem IsUniformLipschitzSA.pos
    {F : 𝒳 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L₁ : ℝ}
    (hL : IsUniformLipschitzSA F L₁) : 0 < L₁ := hL.1

/-- Measurability of $x \mapsto F(x, \theta)$ for every fixed $\theta$. -/
theorem IsUniformLipschitzSA.measurable
    {F : 𝒳 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L₁ : ℝ}
    (hL : IsUniformLipschitzSA F L₁) (θ : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun x ↦ F x θ) := hL.2.1 θ

/-- Uniform Lipschitz inequality
$\|F(x, \theta_1) - F(x, \theta_2)\| \le L_1 \|\theta_1 - \theta_2\|$. -/
theorem IsUniformLipschitzSA.norm_sub_le
    {F : 𝒳 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L₁ : ℝ}
    (hL : IsUniformLipschitzSA F L₁) (x : 𝒳) (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) :
    ‖F x θ₁ - F x θ₂‖ ≤ L₁ * ‖θ₁ - θ₂‖ := hL.2.2.1 x θ₁ θ₂

/-- Zero-point norm bound $\|F(x, 0)\| \le L_1$. -/
theorem IsUniformLipschitzSA.norm_zero_le
    {F : 𝒳 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L₁ : ℝ}
    (hL : IsUniformLipschitzSA F L₁) (x : 𝒳) : ‖F x 0‖ ≤ L₁ := hL.2.2.2 x

/-- **Affine growth bound**: $\|F(x, \theta)\| \le L_1(\|\theta\| + 1)$. -/
theorem IsUniformLipschitzSA.norm_F_le
    {F : 𝒳 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L₁ : ℝ}
    (hL : IsUniformLipschitzSA F L₁) (x : 𝒳) (θ : EuclideanSpace ℝ (Fin d)) :
    ‖F x θ‖ ≤ L₁ * (‖θ‖ + 1) := by
  have h1 : ‖F x θ‖ ≤ ‖F x θ - F x 0‖ + ‖F x 0‖ := by
    simpa only [sub_add_cancel] using norm_add_le (F x θ - F x 0) (F x 0)
  have h2 : ‖F x θ - F x 0‖ ≤ L₁ * ‖θ‖ := by
    simpa only [sub_zero] using hL.norm_sub_le x θ 0
  linarith [hL.norm_zero_le x]

/-- Bochner integrability of $x \mapsto F(x, \theta)$ under any finite measure. -/
theorem IsUniformLipschitzSA.integrable
    {F : 𝒳 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L₁ : ℝ}
    (hL : IsUniformLipschitzSA F L₁) (μ : Measure 𝒳) [IsFiniteMeasure μ]
    (θ : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x ↦ F x θ) μ :=
  ⟨(hL.measurable θ).aestronglyMeasurable,
    .of_bounded (Eventually.of_forall fun x ↦ hL.norm_F_le x θ)⟩

/-- Uniform Lipschitz bound for the stationary mean field $\bar{F}$ under any probability measure
$\mu$. -/
theorem IsUniformLipschitzSA.norm_barF_sub_le
    {F : 𝒳 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L₁ : ℝ}
    (hL : IsUniformLipschitzSA F L₁) {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) :
    ‖barF F μ θ₁ - barF F μ θ₂‖ ≤ L₁ * ‖θ₁ - θ₂‖ := by
  rw [barF_def, barF_def, ← integral_sub (hL.integrable μ θ₁) (hL.integrable μ θ₂)]
  calc ‖∫ x, F x θ₁ - F x θ₂ ∂μ‖
      ≤ ∫ x, ‖F x θ₁ - F x θ₂‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _x, L₁ * ‖θ₁ - θ₂‖ ∂μ := by
        refine integral_mono ?_ (integrable_const _) fun x ↦ hL.norm_sub_le x θ₁ θ₂
        exact ((hL.integrable μ θ₁).sub (hL.integrable μ θ₂)).norm
    _ = L₁ * ‖θ₁ - θ₂‖ := by simp

/-- Continuity of the stationary mean field $\bar{F}$ under any probability measure $\mu$. -/
theorem IsUniformLipschitzSA.continuous_barF
    {F : 𝒳 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L₁ : ℝ}
    (hL : IsUniformLipschitzSA F L₁) {μ : Measure 𝒳} [IsProbabilityMeasure μ] :
    Continuous (barF F μ) := by
  refine Metric.continuous_iff.mpr fun θ ε hε ↦ ⟨ε / L₁, div_pos hε hL.pos, fun θ' hθ' ↦ ?_⟩
  rw [dist_eq_norm] at hθ' ⊢
  calc ‖barF F μ θ' - barF F μ θ‖ ≤ L₁ * ‖θ' - θ‖ := hL.norm_barF_sub_le θ' θ
    _ < L₁ * (ε / L₁) := mul_lt_mul_of_pos_left hθ' hL.pos
    _ = ε := mul_div_cancel₀ ε hL.pos.ne'

/-- **Affine growth bound**: $\|\bar{F}(\theta)\| \le L_1(\|\theta\| + 1)$. -/
theorem IsUniformLipschitzSA.norm_barF_le
    {F : 𝒳 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L₁ : ℝ}
    (hL : IsUniformLipschitzSA F L₁) {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    (θ : EuclideanSpace ℝ (Fin d)) :
    ‖barF F μ θ‖ ≤ L₁ * (‖θ‖ + 1) := by
  rw [barF_def]
  calc ‖∫ x, F x θ ∂μ‖
      ≤ ∫ x, ‖F x θ‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _x, L₁ * (‖θ‖ + 1) ∂μ :=
        integral_mono (hL.integrable μ θ).norm (integrable_const _) fun x ↦ hL.norm_F_le x θ
    _ = L₁ * (‖θ‖ + 1) := by simp

end UniformLipschitz

/-! ### 4. Exponential Dissipativeness and ODE Stability (Assumption 2.2) -/

section ExponentialDissipativity

variable {d : ℕ}

/-- **Assumption 2.2**: $\theta^*$ is the unique equilibrium of $\bar{F}(\theta) = 0$ and there
exists $\kappa > 0$ such that
$\langle \theta - \theta^*, \bar{F}(\theta) \rangle \le -\kappa \|\theta - \theta^*\|^2$ for
all $\theta \in \mathbb{R}^d$. -/
def IsExponentiallyDissipativeSA
    (Fbar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θStar : EuclideanSpace ℝ (Fin d)) (κ : ℝ) : Prop :=
  0 < κ ∧
    Fbar θStar = 0 ∧
    (∀ θ, Fbar θ = 0 → θ = θStar) ∧
    (∀ θ, ⟪θ - θStar, Fbar θ⟫_ℝ ≤ -κ * ‖θ - θStar‖ ^ 2)

/-- Characterization of `IsExponentiallyDissipativeSA`. -/
@[simp]
theorem isExponentiallyDissipativeSA_iff
    {Fbar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {θStar : EuclideanSpace ℝ (Fin d)} {κ : ℝ} :
    IsExponentiallyDissipativeSA Fbar θStar κ ↔
      0 < κ ∧ Fbar θStar = 0 ∧ (∀ θ, Fbar θ = 0 → θ = θStar) ∧
        (∀ θ, ⟪θ - θStar, Fbar θ⟫_ℝ ≤ -κ * ‖θ - θStar‖ ^ 2) :=
  Iff.rfl

/-- Strict positivity of the negative-drift parameter `κ`. -/
theorem IsExponentiallyDissipativeSA.pos
    {Fbar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {θStar : EuclideanSpace ℝ (Fin d)} {κ : ℝ}
    (hκ : IsExponentiallyDissipativeSA Fbar θStar κ) : 0 < κ := hκ.1

/-- Equilibrium property $\bar{F}(\theta^*) = 0$. -/
theorem IsExponentiallyDissipativeSA.apply_eq_zero
    {Fbar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {θStar : EuclideanSpace ℝ (Fin d)} {κ : ℝ}
    (hκ : IsExponentiallyDissipativeSA Fbar θStar κ) : Fbar θStar = 0 := hκ.2.1

/-- Negative-drift inequality
$\langle \theta - \theta^*, \bar{F}(\theta) \rangle \le -\kappa \|\theta - \theta^*\|^2$. -/
theorem IsExponentiallyDissipativeSA.inner_le
    {Fbar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {θStar : EuclideanSpace ℝ (Fin d)} {κ : ℝ}
    (hκ : IsExponentiallyDissipativeSA Fbar θStar κ) (θ : EuclideanSpace ℝ (Fin d)) :
    ⟪θ - θStar, Fbar θ⟫_ℝ ≤ -κ * ‖θ - θStar‖ ^ 2 := hκ.2.2.2 θ

/-- In positive dimension `0 < d`, any uniform Lipschitz constant `L₁` of `F` dominates the
negative-drift parameter `κ` of `barF F μ`. -/
theorem IsExponentiallyDissipativeSA.alpha_le_L
    {𝒳 : Type*} [MeasurableSpace 𝒳] [NeZero d]
    {F : 𝒳 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {μ : Measure 𝒳}
    [IsProbabilityMeasure μ] {θStar : EuclideanSpace ℝ (Fin d)} {L₁ κ : ℝ}
    (hL : IsUniformLipschitzSA F L₁)
    (hκ : IsExponentiallyDissipativeSA (barF F μ) θStar κ) :
    κ ≤ L₁ := by
  let e₀ : EuclideanSpace ℝ (Fin d) :=
    EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩ 1
  let θ : EuclideanSpace ℝ (Fin d) := θStar + e₀
  have hdiff : θ - θStar = e₀ := add_sub_cancel_left θStar e₀
  have hnorm : ‖θ - θStar‖ = 1 := by rw [hdiff]; simp [e₀]
  have h1 : κ * ‖θ - θStar‖ ^ 2 ≤ -⟪θ - θStar, barF F μ θ⟫_ℝ := by linarith [hκ.inner_le θ]
  have h2 : -⟪θ - θStar, barF F μ θ⟫_ℝ ≤ ‖θ - θStar‖ * ‖barF F μ θ - barF F μ θStar‖ := by
    rw [hκ.apply_eq_zero, sub_zero, ← inner_neg_right]
    exact (real_inner_le_norm _ _).trans_eq (by rw [norm_neg])
  have h3 : ‖barF F μ θ - barF F μ θStar‖ ≤ L₁ * ‖θ - θStar‖ := hL.norm_barF_sub_le θ θStar
  rw [hnorm] at h1 h2 h3
  nlinarith

/-- **Quadratic Lyapunov differential inequality**: for $V(\theta) = \|\theta - \theta^*\|^2$,
along any solution of $\dot{\theta}(t) = \bar{F}(\theta(t))$,
$\frac{d}{dt} V(\theta(t)) \le -2\kappa V(\theta(t))$. -/
theorem IsExponentiallyDissipativeSA.hasDerivWithinAt_lyapunov_le
    {Fbar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {θStar : EuclideanSpace ℝ (Fin d)} {κ : ℝ}
    (hκ : IsExponentiallyDissipativeSA Fbar θStar κ)
    {θ : ℝ → EuclideanSpace ℝ (Fin d)} {s : Set ℝ} {t : ℝ}
    (hθ : HasDerivWithinAt θ (Fbar (θ t)) s t) :
    HasDerivWithinAt (fun u ↦ ‖θ u - θStar‖ ^ 2)
      (2 * ⟪θ t - θStar, Fbar (θ t)⟫_ℝ) s t ∧
      2 * ⟪θ t - θStar, Fbar (θ t)⟫_ℝ ≤ -2 * κ * ‖θ t - θStar‖ ^ 2 := by
  have hsub : HasDerivWithinAt (fun u ↦ θ u - θStar) (Fbar (θ t)) s t := hθ.sub_const θStar
  have hsq : (fun u ↦ ‖θ u - θStar‖ ^ 2) = fun u ↦ ⟪θ u - θStar, θ u - θStar⟫_ℝ :=
    funext fun u ↦ (real_inner_self_eq_norm_sq _).symm
  rw [hsq]
  refine ⟨?_, by linarith [hκ.inner_le (θ t)]⟩
  simpa only [real_inner_comm (Fbar (θ t)) (θ t - θStar), two_mul] using
    HasDerivWithinAt.inner ℝ hsub hsub

/-- **Exponential Lyapunov decay along global ODE trajectories**:
$\|\theta(t) - \theta^*\|^2 \le \|\theta(0) - \theta^*\|^2 e^{-2\kappa t}$ for all $t \ge 0$. -/
theorem IsExponentiallyDissipativeSA.lyapunov_le_exp
    {Fbar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {θStar : EuclideanSpace ℝ (Fin d)} {κ : ℝ}
    (hκ : IsExponentiallyDissipativeSA Fbar θStar κ)
    {θ : ℝ → EuclideanSpace ℝ (Fin d)} (hθ : IsGlobalForwardODESol Fbar univ (θ 0) θ)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖θ t - θStar‖ ^ 2 ≤ ‖θ 0 - θStar‖ ^ 2 * Real.exp (-2 * κ * t) := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ ‖z - θStar‖ ^ 2
  have hg_fderiv : ∀ z : EuclideanSpace ℝ (Fin d),
      HasFDerivAt g (2 • (innerSL ℝ (z - θStar))) z := by
    intro z
    have hsub : HasFDerivAt (fun w ↦ w - θStar) (ContinuousLinearMap.id ℝ _) z :=
      (hasFDerivAt_id z).sub_const θStar
    have hinner := HasFDerivAt.inner ℝ hsub hsub
    have heq : (fun w ↦ ⟪w - θStar, w - θStar⟫_ℝ) = g :=
      funext fun w ↦ real_inner_self_eq_norm_sq _
    rw [heq] at hinner
    convert hinner using 1
    ext v
    simp only [map_sub, smul_apply, sub_apply, coe_innerSL_apply, nsmul_eq_mul, Nat.cast_ofNat,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
      fderivInnerCLM_apply]
    rw [inner_sub_left, inner_sub_right, real_inner_comm v z, real_inner_comm v θStar]
    ring
  have hlie : ∀ z ∈ (univ : Set (EuclideanSpace ℝ (Fin d))),
      fderiv ℝ g z (Fbar z) ≤ -(2 * κ) * g z := by
    intro z _
    rw [(hg_fderiv z).fderiv]
    simp only [smul_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat, g]
    linarith [hκ.inner_le z]
  simpa only [g, neg_mul] using
    (barrier_le_mul_exp_of_isGlobalForwardODESol hθ (fun z _ ↦ (hg_fderiv z).differentiableAt)
      hlie ht).1

/-- Global asymptotic stability (`ODE.IsGloballyAsymptoticallyStableIn`) of $\theta^*$ for the
mean-field ODE $\dot{\theta}(t) = \bar{F}(\theta(t))$ on $\mathbb{R}^d$. -/
theorem IsExponentiallyDissipativeSA.isGloballyAsymptoticallyStableIn
    {Fbar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {θStar : EuclideanSpace ℝ (Fin d)} {κ : ℝ}
    (hκ : IsExponentiallyDissipativeSA Fbar θStar κ) :
    IsGloballyAsymptoticallyStableIn Fbar univ θStar := by
  refine ⟨mem_univ θStar, ⟨hκ.apply_eq_zero, fun ε hε ↦ ⟨ε, hε, fun T hT θ hθ hinit s hs ↦ ?_⟩⟩, ?_⟩
  · have hmono : AntitoneOn (fun u ↦ ‖θ u - θStar‖ ^ 2) (Icc 0 T) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
        (fun u hu ↦ ((hθ.continuousOn u hu).sub continuousWithinAt_const).norm.pow 2)
        (fun u hu ↦ (hκ.hasDerivWithinAt_lyapunov_le
          ((hθ.hasDerivWithinAt (interior_subset hu)).mono interior_subset)).1)
        (fun u hu ↦ ?_)
      have hle := (hκ.hasDerivWithinAt_lyapunov_le
        ((hθ.hasDerivWithinAt (interior_subset hu)).mono interior_subset)).2
      nlinarith [sq_nonneg ‖θ u - θStar‖, hκ.pos]
    have hsq_le : ‖θ s - θStar‖ ^ 2 ≤ ‖θ 0 - θStar‖ ^ 2 :=
      hmono ⟨le_rfl, hT⟩ hs hs.1
    have hlt : ‖θ s - θStar‖ ^ 2 < ε ^ 2 :=
      hsq_le.trans_lt (pow_lt_pow_left₀ hinit (norm_nonneg _) two_ne_zero)
    nlinarith [norm_nonneg (θ s - θStar)]
  · intro θ hθ _
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun t : ℝ ↦ ‖θ 0 - θStar‖ * Real.exp (-κ * t)) atTop (𝓝 0) := by
      have hneg : Tendsto (fun t : ℝ ↦ -κ * t) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hκ.pos) tendsto_id
      simpa only [Function.comp_def, mul_zero] using
        (Real.tendsto_exp_atBot.comp hneg).const_mul ‖θ 0 - θStar‖
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have hsq := hκ.lyapunov_le_exp hθ ht
    have hrhs : ‖θ 0 - θStar‖ ^ 2 * Real.exp (-2 * κ * t) =
        (‖θ 0 - θStar‖ * Real.exp (-κ * t)) ^ 2 := by
      rw [mul_pow, ← Real.exp_nat_mul]
      ring_nf
    rw [hrhs] at hsq
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

end ExponentialDissipativity

/-! ### 5. Uniform Geometric Ergodicity, Martingale Noise, and Mixing Time (Assumption 2.3) -/

section MarkovChainAndMixing

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- **Assumption 2.3(1)**: the Markov kernel $\kappa$ has invariant probability measure $\mu$ and
converges uniformly geometrically in total variation: there exist $C \ge 1$ and $\rho \in (0, 1)$
such that $\|\kappa^k(x, \cdot) - \mu\|_{\mathrm{TV}} \le C \rho^k$ for all $k \ge 0$ and
$x \in \mathcal{X}$. -/
def IsGeomErgodicChain (κ : Kernel 𝒳 𝒳) (μ : Measure 𝒳) (C ρ : ℝ) : Prop :=
  κ.Invariant μ ∧ 1 ≤ C ∧ ρ ∈ Set.Ioo (0 : ℝ) 1 ∧
    ∀ (k : ℕ) (x : 𝒳), saTvNorm ((κ ^ k) x) μ ≤ C * ρ ^ k

/-- Characterization of `IsGeomErgodicChain`. -/
@[simp]
theorem isGeomErgodicChain_iff {κ : Kernel 𝒳 𝒳} {μ : Measure 𝒳} {C ρ : ℝ} :
    IsGeomErgodicChain κ μ C ρ ↔
      κ.Invariant μ ∧ 1 ≤ C ∧ ρ ∈ Set.Ioo (0 : ℝ) 1 ∧
        ∀ (k : ℕ) (x : 𝒳), saTvNorm ((κ ^ k) x) μ ≤ C * ρ ^ k :=
  Iff.rfl

/-- **Assumption 2.3(2)**: $\{w_k\}$ is a martingale difference noise sequence adapted to
$\mathcal{F}_{k+1}$ with $\mathbb{E}[w_k \mid \mathcal{F}_k] = 0$ almost surely and affine growth
$\|w_k\| \le L_2 (\|\theta_k\| + 1)$. -/
def IsMartingaleDiffNoise {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ}
    (ℱ : Filtration ℕ mΩ) (prob : Measure Ω)
    (F : 𝒳 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (α : ℕ → ℝ) (w : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (θ₀ : EuclideanSpace ℝ (Fin d)) (X : ℕ → Ω → 𝒳) (L₂ : ℝ) : Prop :=
  0 ≤ L₂ ∧
    (∀ k, StronglyMeasurable[ℱ (k + 1)] (w k)) ∧
    (∀ k, prob[w k | ℱ k] =ᵐ[prob] 0) ∧
    (∀ k ω, ‖w k ω‖ ≤
      L₂ * (‖saIter F α (fun n ↦ w n ω) θ₀ (fun n ↦ X n ω) k‖ + 1))

omit [MeasurableSpace 𝒳] in
/-- Characterization of `IsMartingaleDiffNoise`. -/
@[simp]
theorem isMartingaleDiffNoise_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ}
    {ℱ : Filtration ℕ mΩ} {prob : Measure Ω}
    {F : 𝒳 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {α : ℕ → ℝ} {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {θ₀ : EuclideanSpace ℝ (Fin d)} {X : ℕ → Ω → 𝒳} {L₂ : ℝ} :
    IsMartingaleDiffNoise ℱ prob F α w θ₀ X L₂ ↔
      0 ≤ L₂ ∧ (∀ k, StronglyMeasurable[ℱ (k + 1)] (w k)) ∧
        (∀ k, prob[w k | ℱ k] =ᵐ[prob] 0) ∧
        (∀ k ω, ‖w k ω‖ ≤
          L₂ * (‖saIter F α (fun n ↦ w n ω) θ₀ (fun n ↦ X n ω) k‖ + 1)) :=
  Iff.rfl

omit [MeasurableSpace 𝒳] in
/-- Zero noise satisfies `IsMartingaleDiffNoise` with `L₂ = 0`. -/
theorem isMartingaleDiffNoise_zero {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ}
    (ℱ : Filtration ℕ mΩ) (prob : Measure Ω)
    (F : 𝒳 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (α : ℕ → ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (X : ℕ → Ω → 𝒳) :
    IsMartingaleDiffNoise ℱ prob F α (fun _ _ ↦ 0) θ₀ X 0 := by
  refine ⟨le_rfl, fun _ ↦ stronglyMeasurable_const, fun k ↦ ?_, fun _ _ ↦ by simp⟩
  simp; rfl

/-- **Definition 2.1**: total-variation mixing time
$t_\delta = \min\{k \ge 0 \mid \sup_{x \in \mathcal{X}} \|\kappa^k(x, \cdot) - \mu\|_{\mathrm{TV}}
\le \delta\}$. -/
noncomputable def saMixingTime (κ : Kernel 𝒳 𝒳) (μ : Measure 𝒳) (δ : ℝ) : ℕ :=
  sInf {k : ℕ | ∀ x : 𝒳, saTvNorm ((κ ^ k) x) μ ≤ δ}

/-- Definitional unfolding of `saMixingTime`. -/
theorem saMixingTime_def (κ : Kernel 𝒳 𝒳) (μ : Measure 𝒳) (δ : ℝ) :
    saMixingTime κ μ δ = sInf {k : ℕ | ∀ x : 𝒳, saTvNorm ((κ ^ k) x) μ ≤ δ} := rfl

/-- Monotonicity of total variation along powers of a Markov kernel with invariant probability
measure $\mu$. -/
theorem saTvNorm_pow_antitone {κ : Kernel 𝒳 𝒳} [IsMarkovKernel κ]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] (hinv : κ.Invariant μ) (x : 𝒳)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    saTvNorm ((κ ^ k₂) x) μ ≤ saTvNorm ((κ ^ k₁) x) μ := by
  induction k₂, hk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk_le ih =>
    have hcomp : ((κ ^ (k + 1)) x) = κ ∘ₘ ((κ ^ k) x) := by
      have hpow : (κ ^ (k + 1) : Kernel 𝒳 𝒳) = κ ∘ₖ (κ ^ k) := by
        rw [Nat.add_comm k 1, Kernel.pow_add, pow_one]
      rw [hpow, Kernel.comp_apply]
    have hstep : saTvNorm ((κ ^ (k + 1)) x) μ ≤ saTvNorm ((κ ^ k) x) μ := by
      rw [hcomp]
      conv_rhs => rw [← hinv.def]
      simpa only [hinv.def] using saTvNorm_comp_le κ ((κ ^ k) x) μ
    exact hstep.trans ih

/-- Under uniform geometric ergodicity, the mixing set `{k | ∀ x, saTvNorm ((κ ^ k) x) μ ≤ δ}` is
nonempty for every `δ > 0`. -/
theorem IsGeomErgodicChain.exists_saTvNorm_le {κ : Kernel 𝒳 𝒳} [IsMarkovKernel κ]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] {C ρ : ℝ}
    (hMC : IsGeomErgodicChain κ μ C ρ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k : ℕ, ∀ x : 𝒳, saTvNorm ((κ ^ k) x) μ ≤ δ := by
  have htend : Tendsto (fun k : ℕ ↦ C * ρ ^ k) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hMC.2.2.1.1.le hMC.2.2.1.2).const_mul C
  obtain ⟨k, hk⟩ := (htend.eventually (eventually_le_nhds hδ)).exists
  exact ⟨k, fun x ↦ (hMC.2.2.2 k x).trans hk⟩

/-- If every state mixes within `δ` at step `k`, then `saMixingTime κ μ δ ≤ k`. -/
theorem saMixingTime_le_of_le {κ : Kernel 𝒳 𝒳} {μ : Measure 𝒳} {δ : ℝ} {k : ℕ}
    (hk : ∀ x : 𝒳, saTvNorm ((κ ^ k) x) μ ≤ δ) :
    saMixingTime κ μ δ ≤ k :=
  Nat.sInf_le hk

/-- At any time $k \ge t_\delta$, $\sup_x \|\kappa^k(x, \cdot) - \mu\|_{\mathrm{TV}} \le \delta$. -/
theorem IsGeomErgodicChain.saTvNorm_pow_le_of_saMixingTime_le
    {κ : Kernel 𝒳 𝒳} [IsMarkovKernel κ] {μ : Measure 𝒳} [IsProbabilityMeasure μ] {C ρ : ℝ}
    (hMC : IsGeomErgodicChain κ μ C ρ) {δ : ℝ} (hδ : 0 < δ)
    {k : ℕ} (hk : saMixingTime κ μ δ ≤ k) (x : 𝒳) :
    saTvNorm ((κ ^ k) x) μ ≤ δ := by
  have hne : {m : ℕ | ∀ y : 𝒳, saTvNorm ((κ ^ m) y) μ ≤ δ}.Nonempty :=
    hMC.exists_saTvNorm_le hδ
  have hmem : ∀ y : 𝒳, saTvNorm ((κ ^ saMixingTime κ μ δ) y) μ ≤ δ := Nat.sInf_mem hne
  exact (saTvNorm_pow_antitone hMC.1 x hk).trans (hmem x)

/-- Antitonicity of `saMixingTime κ μ δ` in `δ > 0`. -/
theorem IsGeomErgodicChain.saMixingTime_antitone
    {κ : Kernel 𝒳 𝒳} [IsMarkovKernel κ] {μ : Measure 𝒳} [IsProbabilityMeasure μ] {C ρ : ℝ}
    (hMC : IsGeomErgodicChain κ μ C ρ) {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ : δ₁ ≤ δ₂) :
    saMixingTime κ μ δ₂ ≤ saMixingTime κ μ δ₁ := by
  refine saMixingTime_le_of_le fun x ↦ ?_
  exact (hMC.saTvNorm_pow_le_of_saMixingTime_le hδ₁ le_rfl x).trans hδ

/-- On any nontrivial state space with measurable singletons, $t_\delta \ge 1$ for every
$\delta \in (0, 1/2)$. -/
theorem one_le_saMixingTime [Nontrivial 𝒳] [MeasurableSingletonClass 𝒳]
    {κ : Kernel 𝒳 𝒳} [IsMarkovKernel κ] {μ : Measure 𝒳} [IsProbabilityMeasure μ] {C ρ : ℝ}
    (hMC : IsGeomErgodicChain κ μ C ρ) {δ : ℝ} (hδ0 : 0 < δ) (hδ_half : δ < 1 / 2) :
    1 ≤ saMixingTime κ μ δ := by
  by_contra hlt
  have hzero : saMixingTime κ μ δ = 0 := by omega
  have hmem : ∀ x : 𝒳, saTvNorm ((κ ^ 0) x) μ ≤ δ := by
    rw [← hzero]
    let S : Set ℕ := {k : ℕ | ∀ x : 𝒳, saTvNorm ((κ ^ k) x) μ ≤ δ}
    have hne : S.Nonempty := hMC.exists_saTvNorm_le hδ0
    exact Nat.sInf_mem hne
  obtain ⟨x₁, x₂, hne⟩ := exists_pair_ne 𝒳
  have hdisj : Disjoint ({x₁} : Set 𝒳) {x₂} := Set.disjoint_singleton.mpr hne
  have hsum : μ.real {x₁} + μ.real {x₂} ≤ 1 := by
    have hunion : μ ({x₁} ∪ {x₂}) ≤ 1 := prob_le_one
    rw [measure_union hdisj (measurableSet_singleton x₂)] at hunion
    have hadd : μ.real {x₁} + μ.real {x₂} = (μ {x₁} + μ {x₂}).toReal := by
      simp [Measure.real, ENNReal.toReal_add (measure_ne_top μ {x₁}) (measure_ne_top μ {x₂})]
    rw [hadd]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hunion)
  have h1 : 1 - μ.real {x₁} ≤ δ := by
    simpa [pow_zero, Kernel.one_def, Kernel.id_apply, saTvNorm_dirac_left] using hmem x₁
  have h2 : 1 - μ.real {x₂} ≤ δ := by
    simpa [pow_zero, Kernel.one_def, Kernel.id_apply, saTvNorm_dirac_left] using hmem x₂
  linarith

/-- **Logarithmic mixing-time bound**: there exists $L_3 > 0$ depending only on $C$ and $\rho$
such that $t_\delta \le L_3 (\ln(1 / \delta) + 1)$ for all $\delta \in (0, 1]$. -/
theorem IsGeomErgodicChain.exists_mixingTime_le_log_add_one
    {κ : Kernel 𝒳 𝒳} [IsMarkovKernel κ] {μ : Measure 𝒳} [IsProbabilityMeasure μ] {C ρ : ℝ}
    (hMC : IsGeomErgodicChain κ μ C ρ) :
    ∃ L₃ > 0, ∀ δ ∈ Set.Ioc (0 : ℝ) 1,
      (saMixingTime κ μ δ : ℝ) ≤ L₃ * (Real.log (1 / δ) + 1) := by
  have hC : 0 < C := by linarith [hMC.2.1]
  have hρ := hMC.2.2.1
  have hlogρ : 0 < Real.log (1 / ρ) := Real.log_pos (one_lt_one_div hρ.1 hρ.2)
  let B : ℝ := max 1 (Real.log C + Real.log (1 / ρ))
  let L₃ : ℝ := B / Real.log (1 / ρ)
  have hB : 1 ≤ B := le_max_left _ _
  have hL₃ : 0 < L₃ := div_pos (by linarith) hlogρ
  refine ⟨L₃, hL₃, fun δ hδ ↦ ?_⟩
  have hlogδ : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (one_le_one_div hδ.1 hδ.2)
  let k : ℕ := Nat.ceil ((Real.log (1 / δ) + Real.log C) / Real.log (1 / ρ))
  have hk_ge : (Real.log (1 / δ) + Real.log C) / Real.log (1 / ρ) ≤ k := Nat.le_ceil _
  have hmix_le_k : saMixingTime κ μ δ ≤ k := by
    refine saMixingTime_le_of_le fun x ↦ (hMC.2.2.2 k x).trans ?_
    have hmul : Real.log (1 / δ) + Real.log C ≤ (k : ℝ) * Real.log (1 / ρ) :=
      (div_le_iff₀ hlogρ).mp hk_ge
    have hexp := Real.exp_le_exp.mpr hmul
    rw [Real.exp_add, Real.exp_log (div_pos zero_lt_one hδ.1),
      Real.exp_log hC, mul_comm (k : ℝ), Real.exp_mul,
      Real.exp_log (div_pos zero_lt_one hρ.1), Real.rpow_natCast] at hexp
    have hpow_eq : ((1 / ρ) ^ k)⁻¹ = ρ ^ k := by rw [one_div, inv_pow, inv_inv]
    have hpos_pow : 0 < (1 / ρ) ^ k := pow_pos (div_pos zero_lt_one hρ.1) k
    have hdiv : (1 / δ) * C * ρ ^ k ≤ 1 := by
      rw [← hpow_eq, ← div_eq_mul_inv]
      exact (div_le_one hpos_pow).mpr hexp
    have h2 : C * ρ ^ k ≤ δ := by
      have := mul_le_mul_of_nonneg_left hdiv hδ.1.le
      simpa [mul_assoc, mul_left_comm, mul_comm, hδ.1.ne'] using this
    exact h2
  have hlog_sum : Real.log C + Real.log (1 / ρ) ≤ B := le_max_right _ _
  have hk_le : (k : ℝ) ≤ (Real.log (1 / δ) + B) / Real.log (1 / ρ) := by
    by_cases hnonpos : (Real.log (1 / δ) + Real.log C) / Real.log (1 / ρ) ≤ 0
    · have hk0 : k = 0 := Nat.ceil_eq_zero.mpr hnonpos
      rw [hk0, Nat.cast_zero]
      exact div_nonneg (by linarith) hlogρ.le
    · push Not at hnonpos
      calc (k : ℝ) ≤ (Real.log (1 / δ) + Real.log C) / Real.log (1 / ρ) + 1 :=
            (Nat.ceil_lt_add_one hnonpos.le).le
        _ = (Real.log (1 / δ) + (Real.log C + Real.log (1 / ρ))) / Real.log (1 / ρ) := by
            field_simp [hlogρ.ne']; ring
        _ ≤ (Real.log (1 / δ) + B) / Real.log (1 / ρ) := by gcongr
  calc (saMixingTime κ μ δ : ℝ) ≤ k := Nat.cast_le.mpr hmix_le_k
    _ ≤ (Real.log (1 / δ) + B) / Real.log (1 / ρ) := hk_le
    _ ≤ (B * (Real.log (1 / δ) + 1)) / Real.log (1 / ρ) := by
        refine div_le_div_of_nonneg_right ?_ hlogρ.le
        nlinarith
    _ = L₃ * (Real.log (1 / δ) + 1) := by rw [div_mul_eq_mul_div]

/-! #### Finite Irreducible Aperiodic Chain Bridge -/

section FiniteChainBridge

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Finite-space irreducible and aperiodic row-stochastic transition matrix `P` with stationary
distribution `μ`. -/
def IsIrreducibleAperiodicChain (P : Matrix S S ℝ) (μ : S → ℝ) : Prop :=
  IsStochasticMatrix P ∧ P.IsIrreducible ∧ P.IsAperiodic ∧
    IsProbDist μ ∧ IsStationaryMeasure P μ

/-- Characterization of `IsIrreducibleAperiodicChain`. -/
@[simp]
theorem isIrreducibleAperiodicChain_iff {P : Matrix S S ℝ} {μ : S → ℝ} :
    IsIrreducibleAperiodicChain P μ ↔
      IsStochasticMatrix P ∧ P.IsIrreducible ∧ P.IsAperiodic ∧
        IsProbDist μ ∧ IsStationaryMeasure P μ :=
  Iff.rfl

/-- Primitivity of `P` from irreducibility and aperiodicity. -/
theorem IsIrreducibleAperiodicChain.isPrimitive {P : Matrix S S ℝ} {μ : S → ℝ}
    (hMC : IsIrreducibleAperiodicChain P μ) : P.IsPrimitive :=
  (isPrimitive_iff_isIrreducible_and_isAperiodic P).mpr ⟨hMC.2.1, hMC.2.2.1⟩

/-- Every coordinate of the stationary distribution `μ` of an irreducible chain is positive. -/
theorem IsIrreducibleAperiodicChain.stationary_pos {P : Matrix S S ℝ} {μ : S → ℝ}
    (hMC : IsIrreducibleAperiodicChain P μ) (x : S) : 0 < μ x :=
  have : Nonempty S := hMC.2.2.2.1.nonempty
  hMC.2.1.transpose.pos_of_mulVec_eq_smul hMC.2.2.2.1.nonneg
    (fun h0 ↦ by have := hMC.2.2.2.1.sum_eq_one; simp [h0] at this)
    (by rw [mulVec_transpose, one_smul]; exact hMC.2.2.2.2) x

/-- Conversion of a real row-stochastic matrix `P` to `Matrix.rowStochastic ℝ≥0 S`. -/
noncomputable def toRowStochasticMatrix {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) :
    Matrix.rowStochastic ℝ≥0 S :=
  ⟨Matrix.of fun i j ↦ Real.toNNReal (P i j), by
    rw [Matrix.mem_rowStochastic_iff_sum]
    refine ⟨fun _ _ ↦ zero_le, fun i ↦ NNReal.coe_injective ?_⟩
    rw [NNReal.coe_sum, NNReal.coe_one, Finset.sum_congr rfl fun j _ ↦ ?_]
    · exact hP.row_sum i
    · exact Real.coe_toNNReal _ (hP.nonneg i j)⟩

/-- Entrywise coercion of `toRowStochasticMatrix hP` to `ℝ` recovers `P`. -/
@[simp]
theorem coe_toRowStochasticMatrix_apply {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (i j : S) :
    ((toRowStochasticMatrix hP).val i j : ℝ) = P i j :=
  Real.coe_toNNReal _ (hP.nonneg i j)

/-- Power entries of `toRowStochasticMatrix hP` coerced to `ℝ` equal entries of `P ^ n`. -/
@[simp]
theorem coe_toRowStochasticMatrix_pow_apply {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    (n : ℕ) (i j : S) :
    ((((toRowStochasticMatrix hP).val ^ n) i j : ℝ≥0) : ℝ) = (P ^ n) i j := by
  induction n generalizing i j with
  | zero =>
    rw [pow_zero, pow_zero, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  | succ n ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, NNReal.coe_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [NNReal.coe_mul, ih i k, coe_toRowStochasticMatrix_apply hP k j]

/-- Canonical PMF associated with a finite probability distribution `μ : S → ℝ`. -/
noncomputable def probDistPMF {μ : S → ℝ} (hμ : IsProbDist μ) : PMF S :=
  PMF.ofFintype (fun x ↦ ENNReal.ofReal (μ x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hμ.nonneg x), hμ.sum_eq_one, ENNReal.ofReal_one])

/-- Probability measure induced by a finite probability distribution `μ : S → ℝ`. -/
noncomputable def probDistMeasure [MeasurableSpace S] {μ : S → ℝ} (hμ : IsProbDist μ) :
    Measure S :=
  (probDistPMF hμ).toMeasure

instance probDistMeasure_isProbabilityMeasure [MeasurableSpace S]
    {μ : S → ℝ} (hμ : IsProbDist μ) :
    IsProbabilityMeasure (probDistMeasure hμ) :=
  inferInstanceAs (IsProbabilityMeasure (probDistPMF hμ).toMeasure)

omit [DecidableEq S] in
/-- Singleton real mass of `probDistMeasure hμ` equals `μ x`. -/
@[simp]
theorem probDistMeasure_real_singleton [MeasurableSpace S] [DiscreteMeasurableSpace S]
    {μ : S → ℝ} (hμ : IsProbDist μ) (x : S) :
    (probDistMeasure hμ).real {x} = μ x := by
  classical
  rw [probDistMeasure, Measure.real_def,
    PMF.toMeasure_apply_singleton _ x (measurableSet_singleton x)]
  simp [probDistPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hμ.nonneg x)]

omit [DecidableEq S] in
/-- `barF` against `probDistMeasure hμ` equals `∑ x : S, μ x • F x θ`. -/
theorem barF_probDistMeasure [MeasurableSpace S] [DiscreteMeasurableSpace S]
    {d : ℕ} (F : S → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {μ : S → ℝ} (hμ : IsProbDist μ) (θ : EuclideanSpace ℝ (Fin d)) :
    barF F (probDistMeasure hμ) θ = ∑ x : S, μ x • F x θ := by
  classical
  rw [barF_eq_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [probDistMeasure_real_singleton]

/-- Normalized total variation between `((toKernel ...) ^ k) x` and `probDistMeasure hμ` equals
`tvDistVec ((P ^ k) x) μ`. -/
theorem saTvNorm_toKernel_pow_eq_tvDistVec [MeasurableSpace S] [DiscreteMeasurableSpace S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {μ : S → ℝ} (hμ : IsProbDist μ)
    (k : ℕ) (x : S) :
    saTvNorm (((Matrix.rowStochastic.toKernel (toRowStochasticMatrix hP)) ^ k) x)
        (probDistMeasure hμ) =
      tvDistVec ((P ^ k) x) μ := by
  rw [saTvNorm_def, MeasureTheory.tvDist_eq_tsum_abs_singleton, tsum_fintype, tvDistVec_apply]
  congr 1
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hker :
      (((Matrix.rowStochastic.toKernel (toRowStochasticMatrix hP)) ^ k) x).real {y} =
        (P ^ k) x y := by
    rw [← Matrix.rowStochastic.toKernel_pow, Measure.real_def,
      Matrix.rowStochastic.toKernel_apply_singleton]
    simp [coe_toRowStochasticMatrix_pow_apply hP k x y]
  rw [hker, probDistMeasure_real_singleton]

/-- `saMixingTime` of the induced Markov kernel equals `P.mixingTime μ δ`. -/
theorem saMixingTime_toKernel_eq_mixingTime [MeasurableSpace S] [DiscreteMeasurableSpace S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {μ : S → ℝ} (hμ : IsProbDist μ) (δ : ℝ) :
    saMixingTime (Matrix.rowStochastic.toKernel (toRowStochasticMatrix hP))
        (probDistMeasure hμ) δ =
      P.mixingTime μ δ := by
  have hne : Nonempty S := hμ.nonempty
  simp only [saMixingTime_def, Matrix.mixingTime_def]
  congr 1
  ext k
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, Matrix.maxTvDist_eq_sup']
  constructor
  · intro hk
    exact Finset.sup'_le Finset.univ_nonempty (fun x ↦ tvDistVec ((P ^ k) x) μ) fun x _ ↦ by
      rw [← saTvNorm_toKernel_pow_eq_tvDistVec hP hμ k x]
      exact hk x
  · intro hk x
    rw [saTvNorm_toKernel_pow_eq_tvDistVec hP hμ k x]
    exact (Finset.le_sup' (fun z : S ↦ tvDistVec ((P ^ k) z) μ) (Finset.mem_univ x)).trans hk

/-- Finite irreducible aperiodic Markov chains induce uniform geometric ergodicity
(`IsGeomErgodicChain`) on the associated Markov kernel. -/
theorem IsIrreducibleAperiodicChain.exists_isGeomErgodicChain
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    {P : Matrix S S ℝ} {μ : S → ℝ} (hMC : IsIrreducibleAperiodicChain P μ) :
    ∃ C ρ, IsGeomErgodicChain
      (Matrix.rowStochastic.toKernel (toRowStochasticMatrix hMC.1))
      (probDistMeasure hMC.2.2.2.1) C ρ := by
  have hne : Nonempty S := hMC.2.2.2.1.nonempty
  have hP1 : P *ᵥ (fun _ : S ↦ (1 : ℝ)) = (1 : ℝ) • (fun _ : S ↦ (1 : ℝ)) := by
    ext x; simp [mulVec, dotProduct, hMC.1.row_sum x]
  have hPt1 : Pᵀ *ᵥ μ = (1 : ℝ) • μ := by
    rw [mulVec_transpose, one_smul]; exact hMC.2.2.2.2
  have hdot : μ ⬝ᵥ (fun _ : S ↦ (1 : ℝ)) = 1 := by
    simpa [dotProduct] using hMC.2.2.2.1.sum_eq_one
  obtain ⟨ρ, hρ, C₀, _hC₀, hexp, _⟩ :=
    hMC.isPrimitive.exists_norm_pow_sub_vecMulVec_le zero_lt_one
      (fun _ ↦ zero_lt_one) hP1 hPt1 hdot
  let C : ℝ := max 1 ((Fintype.card S : ℝ) * C₀)
  refine ⟨C, ρ, ?_, le_max_left _ _, hρ, fun k x ↦ ?_⟩
  · rw [probDistMeasure,
      Matrix.rowStochastic.invariant_toKernel_toMeasure_iff_vecMul]
    funext y
    apply NNReal.coe_injective
    simp only [Matrix.vecMul, dotProduct, NNReal.coe_sum, NNReal.coe_mul,
      coe_toRowStochasticMatrix_apply, probDistPMF, PMF.ofFintype_apply]
    have hnn : ∀ a : S, ((ENNReal.ofReal (μ a)).toNNReal : ℝ) = μ a := fun a ↦
      ENNReal.toReal_ofReal (hMC.2.2.2.1.nonneg a)
    simp_rw [hnn]
    exact congrFun hMC.2.2.2.2 y
  · rw [saTvNorm_toKernel_pow_eq_tvDistVec hMC.1 hMC.2.2.2.1 k x, tvDistVec_apply]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hrow0 : ((P ^ 0) x) = Pi.single x (1 : ℝ) := by
        ext y; simp [pow_zero, Matrix.one_apply, Pi.single_apply, eq_comm]
      calc (1 / 2 : ℝ) * ∑ y : S, |(P ^ 0) x y - μ y|
          = tvDistVec ((P ^ 0) x) μ := (tvDistVec_apply _ _).symm
        _ ≤ 1 := tvDistVec_le_one (hrow0 ▸ isProbDist_pi_single x) hMC.2.2.2.1
        _ ≤ C * ρ ^ 0 := by rw [pow_zero, mul_one]; exact le_max_left _ _
    · have hsum : ∑ y : S, |(P ^ k) x y - μ y| ≤ (Fintype.card S : ℝ) * (C₀ * ρ ^ k) := by
        have hentry : ∀ y : S, |(P ^ k) x y - μ y| ≤ C₀ * ρ ^ k := fun y ↦ by
          simpa [one_smul, vecMulVec_apply] using (hexp k hk).2 x y
        calc ∑ y : S, |(P ^ k) x y - μ y|
            ≤ ∑ _y : S, C₀ * ρ ^ k := Finset.sum_le_sum fun y _ ↦ hentry y
          _ = (Fintype.card S : ℝ) * (C₀ * ρ ^ k) := by simp [nsmul_eq_mul]
      calc (1 / 2 : ℝ) * ∑ y : S, |(P ^ k) x y - μ y|
          ≤ 1 * ((Fintype.card S : ℝ) * (C₀ * ρ ^ k)) :=
            mul_le_mul (by norm_num) hsum (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) zero_le_one
        _ = ((Fintype.card S : ℝ) * C₀) * ρ ^ k := by ring
        _ ≤ C * ρ ^ k := mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hρ.1.le k)

end FiniteChainBridge

end MarkovChainAndMixing

/-! ### 6. Step-Size Sums and Schedule Conditions (Condition 2.1) -/

section StepSizeCondition

/-- Cumulative step-size sum $\alpha_{i, j} = \sum_{k = i}^{j} \alpha_k$. -/
def stepSum (α : ℕ → ℝ) (i j : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc i j, α k

/-- Definitional unfolding of `stepSum`. -/
theorem stepSum_def (α : ℕ → ℝ) (i j : ℕ) :
    stepSum α i j = ∑ k ∈ Finset.Icc i j, α k := rfl

/-- When `j < i`, `stepSum α i j = 0`. -/
@[simp]
theorem stepSum_of_lt {α : ℕ → ℝ} {i j : ℕ} (h : j < i) :
    stepSum α i j = 0 := by
  simp [stepSum, Finset.Icc_eq_empty_of_lt h]

/-- Single-term step-size sum `stepSum α i i = α i`. -/
@[simp]
theorem stepSum_self (α : ℕ → ℝ) (i : ℕ) :
    stepSum α i i = α i := by
  simp [stepSum]

/-- Splitting `stepSum α i (j + 1) = stepSum α i j + α (j + 1)` for `i ≤ j + 1`. -/
theorem stepSum_succ_right (α : ℕ → ℝ) {i j : ℕ} (hij : i ≤ j + 1) :
    stepSum α i (j + 1) = stepSum α i j + α (j + 1) := by
  rw [stepSum_def, stepSum_def, Finset.sum_Icc_succ_top hij]

/-- Nonnegativity of `stepSum` for nonnegative step sizes. -/
theorem stepSum_nonneg {α : ℕ → ℝ} (hα : ∀ k, 0 ≤ α k) (i j : ℕ) :
    0 ≤ stepSum α i j :=
  Finset.sum_nonneg fun k _ ↦ hα k

/-- **Condition 2.1**: step sizes $\{\alpha_k\}$ are positive, nonincreasing, satisfy
$\alpha_0 \in (0, 1)$, and admit $K > 0$ such that $\alpha_{0, K-1} \le \frac{1}{4L}$, while for
all $k \ge K$, $t_k \le k$ and $\alpha_{k - t_k, k - 1} < \frac{c}{130 L^2}$, where
$t_k = t_{\alpha_k}$. -/
def IsValidSAStepSize {𝒳 : Type*} [MeasurableSpace 𝒳]
    (κ : Kernel 𝒳 𝒳) (μ : Measure 𝒳) (L c : ℝ) (α : ℕ → ℝ) (K : ℕ) : Prop :=
  (∀ k, 0 < α k) ∧
    Antitone α ∧
    α 0 < 1 ∧
    0 < K ∧
    stepSum α 0 (K - 1) ≤ 1 / (4 * L) ∧
    (∀ k ≥ K, saMixingTime κ μ (α k) ≤ k) ∧
    ∀ k ≥ K, stepSum α (k - saMixingTime κ μ (α k)) (k - 1) < c / (130 * L ^ 2)

/-- Characterization of `IsValidSAStepSize`. -/
@[simp]
theorem isValidSAStepSize_iff {𝒳 : Type*} [MeasurableSpace 𝒳]
    {κ : Kernel 𝒳 𝒳} {μ : Measure 𝒳} {L c : ℝ} {α : ℕ → ℝ} {K : ℕ} :
    IsValidSAStepSize κ μ L c α K ↔
      (∀ k, 0 < α k) ∧ Antitone α ∧ α 0 < 1 ∧ 0 < K ∧
        stepSum α 0 (K - 1) ≤ 1 / (4 * L) ∧
        (∀ k ≥ K, saMixingTime κ μ (α k) ≤ k) ∧
        ∀ k ≥ K, stepSum α (k - saMixingTime κ μ (α k)) (k - 1) < c / (130 * L ^ 2) :=
  Iff.rfl

/-- Effective variance step-size product $\hat{\alpha}_i = \alpha_i\,\alpha_{i - t_i, i - 1}$. -/
noncomputable def effectiveStepSize {𝒳 : Type*} [MeasurableSpace 𝒳]
    (κ : Kernel 𝒳 𝒳) (μ : Measure 𝒳) (α : ℕ → ℝ) (i : ℕ) : ℝ :=
  α i * stepSum α (i - saMixingTime κ μ (α i)) (i - 1)

/-- Definitional unfolding of `effectiveStepSize`. -/
theorem effectiveStepSize_def {𝒳 : Type*} [MeasurableSpace 𝒳]
    (κ : Kernel 𝒳 𝒳) (μ : Measure 𝒳) (α : ℕ → ℝ) (i : ℕ) :
    effectiveStepSize κ μ α i = α i * stepSum α (i - saMixingTime κ μ (α i)) (i - 1) := rfl

end StepSizeCondition

end Papers.arxiv_1905_11425

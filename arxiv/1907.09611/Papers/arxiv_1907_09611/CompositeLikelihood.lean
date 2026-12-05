module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jeffrey W. Miller, "Asymptotic normality, concentration, and coverage of generalized posteriors",
arXiv:1907.09611 (v2), https://arxiv.org/abs/1907.09611v2. Original paper copyright (c) 2019-2021
Jeffrey W. Miller, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Probability.Moments.MultivariateCumulant
public import Mathlib.Probability.Kernel.WithDensity
public import Papers.arxiv_1907_09611.Coverage
public import TauCeti.Probability.Distributions.Gaussian.Density

import PaperLib.Analysis.Calculus.RegularConvergence
import PaperLib.Analysis.Convex.UniformConvergence
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Composite likelihood posteriors, Godambe calibration, and parametric regularity

This module formalizes composite likelihoods, Lindsay's conditional information inequality and
population risk minimization under correct conditional specification, the Godambe sensitivity and
variability matrices and frequentist coverage calibration criterion, compact parametric
third-derivative boundedness, and multivariate Laplace/cumulant supporting bridges from Jeffrey W.
Miller, *Asymptotic normality, concentration, and coverage of generalized posteriors*
(`arXiv:1907.09611`, v2).

## Main declarations
* `compositeLikelihood`, `compositeNegLogLoss`, `omitCoord`, `compositeLikelihood_iid`,
  `compositeLikelihood_pseudolikelihood`, `compositeLikelihood_restricted`: composite likelihoods,
  normalized negative log-composite-likelihood losses, and standard specializations.
* `conditionalDensityKernel`, `integral_mul_log_le_self_of_conditional_density`,
  `integral_log_conditional_density_le`, `compositePopulationRisk`,
  `compositePopulationRisk_le_of_conditional_density`,
  `le_of_tendsto_compositePopulationRisk`: conditional density kernels, Lindsay's conditional
  information inequality, and population composite-risk minimization.
* `godambeSensitivityMatrix`, `godambeVariabilityMatrix`,
  `godambeVariabilityMatrix_eq_sensitivityMatrix_of_uncorrelated`, `sandwichCov_eq_inv_iff`,
  `multivariateGaussian_zero_sandwich_eq_iff`,
  `tendsto_coverage_compositePosterior_of_godambe_eq`: Godambe matrices, equality under uncorrelated
  scores, sandwich Gaussian equivalence, and calibrated coverage.
* `uniformlyBounded_coordinateDeriv_three_of_parametric_compact`,
  `uniformlyBounded_coordinateDeriv_three_of_parametric_eqOn`,
  `uniformlyBounded_fderiv_three_of_parametric_compact`: uniform coordinate-norm and Fréchet
  third-derivative bounds on compacta for parametric loss families `h(θ, s_n)`.
* `tendsto_sSup_abs_sub_Icc_of_eventually_antitoneOn_dense`,
  `tendsto_sSup_abs_sub_Icc_of_antitoneOn_dense`, `contDiffOn_and_coordinateDeriv_expLaplace`,
  `convex_and_coordinateDeriv_mvCgf`: dense-to-uniform antitone interval convergence and
  interior differentiation/convexity of Laplace and cumulant generating functions.
* `uncorrelatedCompositeScore`, `duplicatedCompositeScore`,
  `godambe_and_coverage_compositeScore_witness`,
  `compositePopulationRisk_gaussianPair_witness`: two-dimensional Gaussian witnesses contrasting
  calibrated uncorrelated scores against miscalibrated duplicated scores.

## Source correspondence
* `section:composite-likelihood` (`arXiv:1907.09611v2`) — `compositeLikelihood`,
  `compositeNegLogLoss`, `compositeLikelihood_iid`, `omitCoord`,
  `compositeLikelihood_pseudolikelihood`, `compositeLikelihood_restricted`.
* `section:cl-consistency`, `equation:cl-ineq` — `conditionalDensityKernel`,
  `integral_mul_log_le_self_of_conditional_density`, `integral_log_conditional_density_le`,
  `compositePopulationRisk`, `compositePopulationRisk_le_of_conditional_density`,
  `le_of_tendsto_compositePopulationRisk`.
* `section:cl-coverage` — `godambeSensitivityMatrix`, `godambeVariabilityMatrix`,
  `godambeVariabilityMatrix_eq_sensitivityMatrix_of_uncorrelated`, `sandwichCov_eq_inv_iff`,
  `multivariateGaussian_zero_sandwich_eq_iff`,
  `tendsto_coverage_compositePosterior_of_godambe_eq`,
  `godambe_and_coverage_compositeScore_witness`.
* `proposition:bounded-reduction` —
  `uniformlyBounded_coordinateDeriv_three_of_parametric_compact`,
  `uniformlyBounded_coordinateDeriv_three_of_parametric_eqOn`,
  `uniformlyBounded_fderiv_three_of_parametric_compact`.
* `lemma:uniform-convergence` — `tendsto_sSup_abs_sub_Icc_of_antitoneOn_dense`,
  `tendsto_sSup_abs_sub_Icc_of_eventually_antitoneOn_dense`.
* `lemma:K-differentiation` — `contDiffOn_and_coordinateDeriv_expLaplace`.
* `lemma:K-lemma` — `convex_and_coordinateDeriv_mvCgf`.

## Formalization Notes
None.
-/

@[expose] public section
noncomputable section

open Convex Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal InnerProductSpace NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace Papers.arxiv_1907_09611

/-! ### 1. Composite likelihoods, standard specializations, and Lindsay's inequality -/

section CompositeLikelihoodDefs

/-- Composite likelihood $\mathcal{L}^{\mathrm{CL}}(\theta) = \prod_{j=1}^k p_j(\theta; s_j(y),
t_j(y))$ formed from $k$ conditional density factors evaluated at $s_j(y)$ and $t_j(y)$. -/
def compositeLikelihood {k : ℕ} {Y Θ : Type*} {S T : Fin k → Type*}
    (s : ∀ j, Y → S j) (t : ∀ j, Y → T j) (p : ∀ j, Θ → S j → T j → ℝ) (θ : Θ) (y : Y) : ℝ :=
  ∏ j : Fin k, p j θ (s j y) (t j y)

theorem compositeLikelihood_def {k : ℕ} {Y Θ : Type*} {S T : Fin k → Type*}
    (s : ∀ j, Y → S j) (t : ∀ j, Y → T j) (p : ∀ j, Θ → S j → T j → ℝ) :
    compositeLikelihood s t p = fun θ y ↦ ∏ j : Fin k, p j θ (s j y) (t j y) := rfl

@[simp, grind =] theorem compositeLikelihood_apply {k : ℕ} {Y Θ : Type*} {S T : Fin k → Type*}
    (s : ∀ j, Y → S j) (t : ∀ j, Y → T j) (p : ∀ j, Θ → S j → T j → ℝ) (θ : Θ) (y : Y) :
    compositeLikelihood s t p θ y = ∏ j : Fin k, p j θ (s j y) (t j y) := rfl

/-- When every conditional factor $p_j(\theta; s_j(y), t_j(y))$ is strictly positive, the composite
likelihood $\mathcal{L}^{\mathrm{CL}}(\theta)$ is strictly positive. -/
theorem compositeLikelihood_pos {k : ℕ} {Y Θ : Type*} {S T : Fin k → Type*}
    {s : ∀ j, Y → S j} {t : ∀ j, Y → T j} {p : ∀ j, Θ → S j → T j → ℝ} {θ : Θ} {y : Y}
    (hpos : ∀ j : Fin k, 0 < p j θ (s j y) (t j y)) : 0 < compositeLikelihood s t p θ y :=
  Finset.prod_pos fun j _ ↦ hpos j

/-- Normalized negative log-composite-likelihood loss
$f_n(\theta) = -n^{-1} \sum_{j=1}^k \log p_j(\theta; s_j(y), t_j(y))$. -/
def compositeNegLogLoss {k : ℕ} {Y Θ : Type*} {S T : Fin k → Type*} (n : ℕ)
    (s : ∀ j, Y → S j) (t : ∀ j, Y → T j) (p : ∀ j, Θ → S j → T j → ℝ) (θ : Θ) (y : Y) : ℝ :=
  -(n : ℝ)⁻¹ * ∑ j : Fin k, Real.log (p j θ (s j y) (t j y))

theorem compositeNegLogLoss_def {k : ℕ} {Y Θ : Type*} {S T : Fin k → Type*} (n : ℕ)
    (s : ∀ j, Y → S j) (t : ∀ j, Y → T j) (p : ∀ j, Θ → S j → T j → ℝ) :
    compositeNegLogLoss n s t p =
      fun θ y ↦ -(n : ℝ)⁻¹ * ∑ j : Fin k, Real.log (p j θ (s j y) (t j y)) := rfl

@[simp, grind =] theorem compositeNegLogLoss_apply {k : ℕ} {Y Θ : Type*} {S T : Fin k → Type*}
    (n : ℕ) (s : ∀ j, Y → S j) (t : ∀ j, Y → T j) (p : ∀ j, Θ → S j → T j → ℝ) (θ : Θ) (y : Y) :
    compositeNegLogLoss n s t p θ y =
      -(n : ℝ)⁻¹ * ∑ j : Fin k, Real.log (p j θ (s j y) (t j y)) := rfl

/-- When all conditional density factors are strictly positive, `compositeNegLogLoss` equals
$-n^{-1} \log \mathcal{L}^{\mathrm{CL}}(\theta)$. -/
theorem compositeNegLogLoss_eq_neg_inv_mul_log {k : ℕ} {Y Θ : Type*} {S T : Fin k → Type*}
    (n : ℕ) {s : ∀ j, Y → S j} {t : ∀ j, Y → T j} {p : ∀ j, Θ → S j → T j → ℝ}
    {θ : Θ} {y : Y} (hpos : ∀ j : Fin k, 0 < p j θ (s j y) (t j y)) :
    compositeNegLogLoss n s t p θ y = -(n : ℝ)⁻¹ * Real.log (compositeLikelihood s t p θ y) := by
  rw [compositeNegLogLoss_apply, compositeLikelihood_apply, Real.log_prod fun j _ ↦ (hpos j).ne']

/-- Independent and identically distributed likelihood as a composite likelihood with coordinate
projections $s_j(y) = y_j$ and constant conditioning $t_j(y) = t_0$. -/
theorem compositeLikelihood_iid {n : ℕ} {α Θ τ : Type*} (t₀ : τ) (q : Θ → α → ℝ)
    (θ : Θ) (y : Fin n → α) :
    compositeLikelihood (S := fun _ ↦ α) (T := fun _ ↦ τ)
      (fun j y ↦ y j) (fun _ _ ↦ t₀) (fun _ θ x _ ↦ q θ x) θ y = ∏ j : Fin n, q θ (y j) := by
  simp

/-- Subtuple $y_{-j}$ obtained by omitting coordinate $j$ from $y : \mathrm{Fin}\,n \to \alpha$. -/
def omitCoord {n : ℕ} {α : Type*} (y : Fin n → α) (j : Fin n) : {i : Fin n // i ≠ j} → α :=
  fun i ↦ y i.1

theorem omitCoord_def {n : ℕ} {α : Type*} (y : Fin n → α) (j : Fin n) :
    omitCoord y j = fun i : {i : Fin n // i ≠ j} ↦ y i.1 := rfl

@[simp, grind =] theorem omitCoord_apply {n : ℕ} {α : Type*} (y : Fin n → α) (j : Fin n)
    (i : {i : Fin n // i ≠ j}) : omitCoord y j i = y i.1 := rfl

/-- Besag's pseudolikelihood $\prod_{j=1}^n p_j(\theta; y_j \mid y_{-j})$ as a composite likelihood
with $s_j(y) = y_j$ and $t_j(y) = \mathrm{omitCoord}\,y\,j$. -/
theorem compositeLikelihood_pseudolikelihood {n : ℕ} {α Θ : Type*}
    (p : ∀ j : Fin n, Θ → α → ({i : Fin n // i ≠ j} → α) → ℝ) (θ : Θ) (y : Fin n → α) :
    compositeLikelihood (S := fun _ ↦ α) (T := fun j ↦ {i : Fin n // i ≠ j} → α)
      (fun j y ↦ y j) (fun j y ↦ omitCoord y j) p θ y =
      ∏ j : Fin n, p j θ (y j) (omitCoord y j) := by simp

/-- Restricted likelihood of a single summary statistic $s_1(y)$ with trivial conditioning $t_0$ as
a one-factor ($k = 1$) composite likelihood. -/
theorem compositeLikelihood_restricted {Y Θ S₀ τ : Type*} (s₁ : Y → S₀) (t₀ : τ)
    (q : Θ → S₀ → ℝ) (θ : Θ) (y : Y) :
    compositeLikelihood (k := 1) (S := fun _ ↦ S₀) (T := fun _ ↦ τ)
      (fun _ ↦ s₁) (fun _ _ ↦ t₀) (fun _ θ x _ ↦ q θ x) θ y = q θ (s₁ y) := by simp

end CompositeLikelihoodDefs

section LindsayInequality

/-- Conditional density kernel $t \mapsto \nu.\mathrm{withDensity}(s \mapsto \mathrm{ofReal}(q(s,
t)))$ against a common dominating s-finite measure $\nu$ on $S$. -/
def conditionalDensityKernel {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    (ν : Measure S) [SFinite ν] (q : S → T → ℝ) : Kernel T S :=
  Kernel.withDensity (Kernel.const T ν) (fun t s ↦ ENNReal.ofReal (q s t))

theorem conditionalDensityKernel_def {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    (ν : Measure S) [SFinite ν] (q : S → T → ℝ) :
    conditionalDensityKernel ν q =
      Kernel.withDensity (Kernel.const T ν) (fun t s ↦ ENNReal.ofReal (q s t)) := rfl

/-- Every `conditionalDensityKernel` is an s-finite kernel since `ENNReal.ofReal` is finite. -/
instance instIsSFiniteKernelConditionalDensityKernel {S T : Type*} [MeasurableSpace S]
    [MeasurableSpace T] (ν : Measure S) [SFinite ν] (q : S → T → ℝ) :
    IsSFiniteKernel (conditionalDensityKernel ν q) :=
  Kernel.IsSFiniteKernel.withDensity (Kernel.const T ν) fun _ _ ↦ ENNReal.ofReal_ne_top

/-- When $q$ is jointly measurable on $S \times T$, evaluating `conditionalDensityKernel` at $t$
yields $\nu$ weighted by $s \mapsto \mathrm{ofReal}(q(s, t))$. -/
@[simp, grind =] theorem conditionalDensityKernel_apply {S T : Type*} [MeasurableSpace S]
    [MeasurableSpace T] (ν : Measure S) [SFinite ν] {q : S → T → ℝ}
    (hq : Measurable (Function.uncurry q)) (t : T) :
    conditionalDensityKernel ν q t = ν.withDensity (fun s ↦ ENNReal.ofReal (q s t)) := by
  have hm : Measurable (Function.uncurry fun (t' : T) (s : S) ↦ ENNReal.ofReal (q s t')) :=
    ENNReal.measurable_ofReal.comp (hq.comp measurable_swap)
  rw [conditionalDensityKernel_def, Kernel.withDensity_apply _ hm, Kernel.const_apply]

/-- Fiberwise conditional Gibbs inequality: if $p(\theta_0; \cdot, t)$ and $p(\theta; \cdot, t)$ are
$\nu$-almost everywhere strictly positive with $\int p(\theta_0; s, t)\,\mathrm{d}\nu(s) = 1$,
$p(\theta; \cdot, t) \in L^1(\nu)$, and $\int p(\theta; s, t)\,\mathrm{d}\nu(s) \le 1$, then
$\int p(\theta_0; s, t)\log p(\theta; s, t)\,\mathrm{d}\nu(s) \le
\int p(\theta_0; s, t)\log p(\theta_0; s, t)\,\mathrm{d}\nu(s)$ whenever both log-weighted
integrands belong to $L^1(\nu)$. -/
theorem integral_mul_log_le_self_of_conditional_density {S T Θ : Type*} [MeasurableSpace S]
    {ν : Measure S} {p : Θ → S → T → ℝ} {θ₀ θ : Θ} {t : T}
    (hpos : ∀ᵐ s ∂ν, 0 < p θ₀ s t ∧ 0 < p θ s t) (hp₀_one : ∫ s, p θ₀ s t ∂ν = 1)
    (hp_int : Integrable (fun s ↦ p θ s t) ν) (hp_le_one : ∫ s, p θ s t ∂ν ≤ 1)
    (hlog₀_int : Integrable (fun s ↦ p θ₀ s t * Real.log (p θ₀ s t)) ν)
    (hlog_int : Integrable (fun s ↦ p θ₀ s t * Real.log (p θ s t)) ν) :
    ∫ s, p θ₀ s t * Real.log (p θ s t) ∂ν ≤ ∫ s, p θ₀ s t * Real.log (p θ₀ s t) ∂ν := by
  have hp₀_int : Integrable (fun s ↦ p θ₀ s t) ν := by
    by_contra hni; rw [integral_undef hni] at hp₀_one; norm_num at hp₀_one
  have hae : ∀ᵐ s ∂ν,
      p θ₀ s t * Real.log (p θ s t) - p θ₀ s t * Real.log (p θ₀ s t) ≤ p θ s t - p θ₀ s t := by
    filter_upwards [hpos] with s ⟨h₀, h₁⟩
    calc p θ₀ s t * Real.log (p θ s t) - p θ₀ s t * Real.log (p θ₀ s t)
        = p θ₀ s t * Real.log (p θ s t / p θ₀ s t) := by rw [← mul_sub, Real.log_div h₁.ne' h₀.ne']
      _ ≤ p θ₀ s t * (p θ s t / p θ₀ s t - 1) :=
          mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos h₁ h₀)) h₀.le
      _ = p θ s t - p θ₀ s t := by field_simp [h₀.ne']
  have hdiff := integral_mono_ae (hlog_int.sub hlog₀_int) (hp_int.sub hp₀_int) hae
  dsimp only [Pi.sub_apply] at hdiff
  rw [integral_sub hlog_int hlog₀_int, integral_sub hp_int hp₀_int, hp₀_one] at hdiff; linarith

/-- Lindsay's conditional information inequality: if under a finite measure $P$ on $\Omega$, the
pair $(T_{\mathrm{var}}, S_{\mathrm{var}})$ has joint law $(P.\mathrm{map}\,T_{\mathrm{var}})
\otimes_{\mathrm{m}} \mathrm{conditionalDensityKernel}\,\nu\,(p\,\theta_0)$ and for every $t$,
$p(\theta_0; \cdot, t)$ and $p(\theta; \cdot, t)$ are $\nu$-a.e. positive with
$\int p(\theta_0; s, t)\,\mathrm{d}\nu(s) = 1$ and integrable $p(\theta; \cdot, t)$ satisfying
$\int p(\theta; s, t)\,\mathrm{d}\nu(s) \le 1$, then
$\int \log p(\theta; S_{\mathrm{var}}, T_{\mathrm{var}})\,\mathrm{d}P \le
\int \log p(\theta_0; S_{\mathrm{var}}, T_{\mathrm{var}})\,\mathrm{d}P$. -/
theorem integral_log_conditional_density_le {Ω S T Θ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [MeasurableSpace T] {P : Measure Ω} [IsFiniteMeasure P]
    {ν : Measure S} [SFinite ν] {S_var : Ω → S} {T_var : Ω → T} {p : Θ → S → T → ℝ} {θ₀ θ : Θ}
    (hS : Measurable S_var) (hT : Measurable T_var)
    (hp₀_meas : Measurable (Function.uncurry (p θ₀)))
    (hp_meas : Measurable (Function.uncurry (p θ)))
    (hjoint : P.map (fun ω ↦ (T_var ω, S_var ω)) =
      (P.map T_var) ⊗ₘ conditionalDensityKernel ν (p θ₀))
    (hpos : ∀ t, ∀ᵐ s ∂ν, 0 < p θ₀ s t ∧ 0 < p θ s t)
    (hp₀_one : ∀ t, ∫ s, p θ₀ s t ∂ν = 1)
    (hp_int : ∀ t, Integrable (fun s ↦ p θ s t) ν)
    (hp_le_one : ∀ t, ∫ s, p θ s t ∂ν ≤ 1)
    (hlog₀_int : Integrable (fun ω ↦ Real.log (p θ₀ (S_var ω) (T_var ω))) P)
    (hlog_int : Integrable (fun ω ↦ Real.log (p θ (S_var ω) (T_var ω))) P) :
    ∫ ω, Real.log (p θ (S_var ω) (T_var ω)) ∂P ≤
      ∫ ω, Real.log (p θ₀ (S_var ω) (T_var ω)) ∂P := by
  set μT := P.map T_var; set κ := conditionalDensityKernel ν (p θ₀)
  have hpair : Measurable fun ω ↦ (T_var ω, S_var ω) := hT.prodMk hS
  have hp₀_slice : ∀ t : T, AEMeasurable (fun s ↦ p θ₀ s t) ν := fun t ↦
    (hp₀_meas.comp (measurable_id.prodMk measurable_const)).aemeasurable
  have hdisint : ∀ {q : S → T → ℝ}, Measurable (Function.uncurry q) →
      Integrable (fun ω ↦ Real.log (q (S_var ω) (T_var ω))) P →
      (∀ᵐ t ∂μT, Integrable (fun s ↦ p θ₀ s t * Real.log (q s t)) ν) ∧
        Integrable (fun t ↦ ∫ s, p θ₀ s t * Real.log (q s t) ∂ν) μT ∧
        ∫ ω, Real.log (q (S_var ω) (T_var ω)) ∂P =
          ∫ t, ∫ s, p θ₀ s t * Real.log (q s t) ∂ν ∂μT := by
    intro q hq hint
    let g : T × S → ℝ := fun ts ↦ Real.log (q ts.2 ts.1)
    have hg_meas : Measurable g := Real.measurable_log.comp (hq.comp measurable_swap)
    have hint_comp : Integrable g (μT ⊗ₘ κ) :=
      hjoint ▸ (integrable_map_measure hg_meas.aestronglyMeasurable hpair.aemeasurable).mpr hint
    obtain ⟨hfib_κ, _⟩ := (Measure.integrable_compProd_iff hg_meas.aestronglyMeasurable).mp
      hint_comp
    have hfib_eq : ∀ t : T, ∫ s, g (t, s) ∂(κ t) =
        ∫ s, p θ₀ s t * Real.log (q s t) ∂ν := fun t ↦ by
      rw [conditionalDensityKernel_apply ν hp₀_meas t,
        TauCeti.Probability.integral_withDensity_ofReal (hp₀_slice t)
          ((hpos t).mono fun s hs ↦ hs.1.le)]; rfl
    have hfib_ν : ∀ᵐ t ∂μT, Integrable (fun s ↦ p θ₀ s t * Real.log (q s t)) ν :=
      hfib_κ.mono fun t ht ↦ by
        rwa [conditionalDensityKernel_apply ν hp₀_meas t,
          TauCeti.Probability.integrable_withDensity_ofReal_iff (hp₀_slice t)
            ((hpos t).mono fun s hs ↦ hs.1.le)] at ht
    have hint_iter : Integrable (fun t ↦ ∫ s, p θ₀ s t * Real.log (q s t) ∂ν) μT := by
      simpa only [Kernel.prodMkLeft_apply, Kernel.const_apply, ← hfib_eq] using
        hint_comp.integral_compProd
    have heq_int : ∫ ω, Real.log (q (S_var ω) (T_var ω)) ∂P =
        ∫ t, ∫ s, p θ₀ s t * Real.log (q s t) ∂ν ∂μT := by
      calc ∫ ω, g (T_var ω, S_var ω) ∂P
          = ∫ ts, g ts ∂(P.map (fun ω ↦ (T_var ω, S_var ω))) :=
            (integral_map hpair.aemeasurable hg_meas.aestronglyMeasurable).symm
        _ = ∫ t, ∫ s, g (t, s) ∂(κ t) ∂μT := by rw [hjoint, Measure.integral_compProd hint_comp]
        _ = ∫ t, ∫ s, p θ₀ s t * Real.log (q s t) ∂ν ∂μT := by simp_rw [hfib_eq]
    exact ⟨hfib_ν, hint_iter, heq_int⟩
  obtain ⟨hfib₀, hint₀_T, heq₀⟩ := hdisint hp₀_meas hlog₀_int
  obtain ⟨hfib, hint_T, heq⟩ := hdisint hp_meas hlog_int
  rw [heq, heq₀]
  refine integral_mono_ae hint_T hint₀_T ((hfib₀.and hfib).mono fun t ⟨ht₀, ht⟩ ↦ ?_)
  exact integral_mul_log_le_self_of_conditional_density (hpos t) (hp₀_one t) (hp_int t)
    (hp_le_one t) ht₀ ht

/-- Finite-sample population composite risk $\mathbb{E}[f_n(\theta)]$ integrating
`compositeNegLogLoss` against a data law $P$ on $Y$. -/
def compositePopulationRisk {k : ℕ} {Y Θ : Type*} [MeasurableSpace Y] {S T : Fin k → Type*}
    (P : Measure Y) (n : ℕ) (s : ∀ j, Y → S j) (t : ∀ j, Y → T j)
    (p : ∀ j, Θ → S j → T j → ℝ) (θ : Θ) : ℝ :=
  ∫ y, compositeNegLogLoss n s t p θ y ∂P

theorem compositePopulationRisk_def {k : ℕ} {Y Θ : Type*} [MeasurableSpace Y]
    {S T : Fin k → Type*} (P : Measure Y) (n : ℕ) (s : ∀ j, Y → S j) (t : ∀ j, Y → T j)
    (p : ∀ j, Θ → S j → T j → ℝ) (θ : Θ) :
    compositePopulationRisk P n s t p θ = ∫ y, compositeNegLogLoss n s t p θ y ∂P := rfl

@[simp, grind =] theorem compositePopulationRisk_zero_sample {k : ℕ} {Y Θ : Type*}
    [MeasurableSpace Y] {S T : Fin k → Type*} (P : Measure Y) (s : ∀ j, Y → S j)
    (t : ∀ j, Y → T j) (p : ∀ j, Θ → S j → T j → ℝ) (θ : Θ) :
    compositePopulationRisk P 0 s t p θ = 0 := by simp [compositePopulationRisk_def]

/-- Under correct conditional specification of all $k$ composite factors at $\theta_0$, the true
parameter $\theta_0$ minimizes `compositePopulationRisk` against every $\theta \in \Theta$. -/
theorem compositePopulationRisk_le_of_conditional_density {k : ℕ} {Y Θ : Type*} [MeasurableSpace Y]
    {S T : Fin k → Type*} [∀ j, MeasurableSpace (S j)] [∀ j, MeasurableSpace (T j)]
    {P : Measure Y} [IsFiniteMeasure P] {s : ∀ j, Y → S j} {t : ∀ j, Y → T j}
    {p : ∀ j, Θ → S j → T j → ℝ} {θ₀ θ : Θ} (n : ℕ) (ν : ∀ j, Measure (S j))
    [∀ j, SFinite (ν j)] (hs : ∀ j, Measurable (s j)) (ht : ∀ j, Measurable (t j))
    (hp₀_meas : ∀ j, Measurable (Function.uncurry (p j θ₀)))
    (hp_meas : ∀ j, Measurable (Function.uncurry (p j θ)))
    (hjoint : ∀ j, P.map (fun y ↦ (t j y, s j y)) =
      (P.map (t j)) ⊗ₘ conditionalDensityKernel (ν j) (p j θ₀))
    (hpos : ∀ j t_val, ∀ᵐ s_val ∂(ν j), 0 < p j θ₀ s_val t_val ∧ 0 < p j θ s_val t_val)
    (hp₀_one : ∀ j t_val, ∫ s_val, p j θ₀ s_val t_val ∂(ν j) = 1)
    (hp_int : ∀ j t_val, Integrable (fun s_val ↦ p j θ s_val t_val) (ν j))
    (hp_le_one : ∀ j t_val, ∫ s_val, p j θ s_val t_val ∂(ν j) ≤ 1)
    (hlog₀_int : ∀ j, Integrable (fun y ↦ Real.log (p j θ₀ (s j y) (t j y))) P)
    (hlog_int : ∀ j, Integrable (fun y ↦ Real.log (p j θ (s j y) (t j y))) P) :
    compositePopulationRisk P n s t p θ₀ ≤ compositePopulationRisk P n s t p θ := by
  rw [compositePopulationRisk_def, compositePopulationRisk_def]
  simp_rw [compositeNegLogLoss_apply, integral_const_mul]
  rw [integral_finsetSum _ fun j _ ↦ hlog₀_int j, integral_finsetSum _ fun j _ ↦ hlog_int j]
  refine mul_le_mul_of_nonpos_left (Finset.sum_le_sum fun j _ ↦ ?_)
    (neg_nonpos.mpr (inv_nonneg.mpr (Nat.cast_nonneg n)))
  exact integral_log_conditional_density_le (hs j) (ht j) (hp₀_meas j) (hp_meas j) (hjoint j)
    (hpos j) (hp₀_one j) (hp_int j) (hp_le_one j) (hlog₀_int j) (hlog_int j)

/-- Asymptotic population composite-risk minimization: if $\theta_0$ minimizes
`compositePopulationRisk` eventually and the finite-sample population risks converge at $\theta_0$
and $\theta$ to $f(\theta_0)$ and $f(\theta)$, then $f(\theta_0) \le f(\theta)$. -/
theorem le_of_tendsto_compositePopulationRisk {Θ : Type*} {k_seq : ℕ → ℕ} {Y_seq : ℕ → Type*}
    [∀ n, MeasurableSpace (Y_seq n)] {S_seq T_seq : ∀ n, Fin (k_seq n) → Type*}
    {P_seq : ∀ n, Measure (Y_seq n)} {s_seq : ∀ n j, Y_seq n → S_seq n j}
    {t_seq : ∀ n j, Y_seq n → T_seq n j} {p_seq : ∀ n j, Θ → S_seq n j → T_seq n j → ℝ}
    {f : Θ → ℝ} {θ₀ θ : Θ}
    (hle : ∀ᶠ n in atTop,
      compositePopulationRisk (P_seq n) n (s_seq n) (t_seq n) (p_seq n) θ₀ ≤
        compositePopulationRisk (P_seq n) n (s_seq n) (t_seq n) (p_seq n) θ)
    (hlim₀ : Tendsto (fun n ↦
      compositePopulationRisk (P_seq n) n (s_seq n) (t_seq n) (p_seq n) θ₀) atTop (𝓝 (f θ₀)))
    (hlim : Tendsto (fun n ↦
      compositePopulationRisk (P_seq n) n (s_seq n) (t_seq n) (p_seq n) θ) atTop (𝓝 (f θ))) :
    f θ₀ ≤ f θ :=
  le_of_tendsto_of_tendsto hlim₀ hlim hle

end LindsayInequality

/-! ### 2. Godambe sandwich covariance and composite coverage calibration -/

section GodambeAndCoverage

/-- Godambe sensitivity matrix $A_n = n^{-1} \sum_{j=1}^k \mathrm{Cov}(G_j)$ of a $k$-component
score family $G : \mathrm{Fin}\,k \to \Omega \to \mathbb{R}^D$ under $P$. -/
def godambeSensitivityMatrix {D k : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (n : ℕ)
    (G : Fin k → Ω → EuclideanSpace ℝ (Fin D)) : Matrix (Fin D) (Fin D) ℝ :=
  (n : ℝ)⁻¹ • ∑ j : Fin k, TauCeti.covMatrix (P.map (G j))

theorem godambeSensitivityMatrix_def {D k : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (n : ℕ) (G : Fin k → Ω → EuclideanSpace ℝ (Fin D)) :
    godambeSensitivityMatrix P n G =
      (n : ℝ)⁻¹ • ∑ j : Fin k, TauCeti.covMatrix (P.map (G j)) := rfl

@[simp, grind =] theorem godambeSensitivityMatrix_apply {D k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (n : ℕ) (G : Fin k → Ω → EuclideanSpace ℝ (Fin D)) (r s : Fin D) :
    godambeSensitivityMatrix P n G r s =
      (n : ℝ)⁻¹ * ∑ j : Fin k, cov[fun z ↦ z r, fun z ↦ z s; P.map (G j)] := by
  simp [godambeSensitivityMatrix_def, Matrix.sum_apply]

/-- Godambe variability matrix $J_n = n^{-1} \mathrm{Cov}\bigl(\sum_{j=1}^k G_j\bigr)$ of the summed
composite score under $P$. -/
def godambeVariabilityMatrix {D k : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (n : ℕ)
    (G : Fin k → Ω → EuclideanSpace ℝ (Fin D)) : Matrix (Fin D) (Fin D) ℝ :=
  (n : ℝ)⁻¹ • TauCeti.covMatrix (P.map (fun ω ↦ ∑ j : Fin k, G j ω))

theorem godambeVariabilityMatrix_def {D k : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (n : ℕ) (G : Fin k → Ω → EuclideanSpace ℝ (Fin D)) :
    godambeVariabilityMatrix P n G =
      (n : ℝ)⁻¹ • TauCeti.covMatrix (P.map (fun ω ↦ ∑ j : Fin k, G j ω)) := rfl

@[simp, grind =] theorem godambeVariabilityMatrix_apply {D k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (n : ℕ) (G : Fin k → Ω → EuclideanSpace ℝ (Fin D)) (r s : Fin D) :
    godambeVariabilityMatrix P n G r s =
      (n : ℝ)⁻¹ * cov[fun z ↦ z r, fun z ↦ z s; P.map (fun ω ↦ ∑ j : Fin k, G j ω)] := by
  simp [godambeVariabilityMatrix_def]

/-- Bilinear expansion of `godambeVariabilityMatrix` entries into pairwise coordinate covariances
for square-integrable score components under a finite measure $P$. -/
theorem godambeVariabilityMatrix_apply_eq_sum_cov {D k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {G : Fin k → Ω → EuclideanSpace ℝ (Fin D)} (n : ℕ)
    (hG : ∀ j, MemLp (G j) 2 P) (r s : Fin D) :
    godambeVariabilityMatrix P n G r s =
      (n : ℝ)⁻¹ * ∑ i : Fin k, ∑ j : Fin k, cov[fun ω ↦ G i ω r, fun ω ↦ G j ω s; P] := by
  have hsum_lp : MemLp (fun ω ↦ ∑ j : Fin k, G j ω) 2 P :=
    memLp_finsetSum Finset.univ fun j _ ↦ hG j
  have hcoord : ∀ (j : Fin k) (c : Fin D), MemLp (fun ω ↦ G j ω c) 2 P := fun j c ↦
    (EuclideanSpace.proj (𝕜 := ℝ) c).comp_memLp' (hG j)
  rw [godambeVariabilityMatrix_apply,
    covariance_map_fun (by fun_prop) (by fun_prop) hsum_lp.aestronglyMeasurable.aemeasurable]
  have heval : ∀ c : Fin D, (fun ω ↦ (∑ j : Fin k, G j ω) c) =
      fun ω ↦ ∑ j : Fin k, G j ω c := fun c ↦ by ext ω; simp [WithLp.ofLp_sum]
  rw [heval r, heval s, covariance_fun_sum_fun_sum (fun i ↦ hcoord i r) (fun j ↦ hcoord j s)]

/-- When the composite score components $G_1, \ldots, G_k \in L^2(P)$ are pairwise uncorrelated
across distinct indices, the Godambe variability and sensitivity matrices coincide ($J_n = A_n$). -/
theorem godambeVariabilityMatrix_eq_sensitivityMatrix_of_uncorrelated {D k : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {G : Fin k → Ω → EuclideanSpace ℝ (Fin D)} (n : ℕ) (hG : ∀ j, MemLp (G j) 2 P)
    (huncorr : ∀ i j : Fin k, i ≠ j → ∀ r s : Fin D,
      cov[fun ω ↦ G i ω r, fun ω ↦ G j ω s; P] = 0) :
    godambeVariabilityMatrix P n G = godambeSensitivityMatrix P n G := by
  ext r s
  rw [godambeVariabilityMatrix_apply_eq_sum_cov n hG r s, godambeSensitivityMatrix_apply]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i (fun j _ hij ↦ huncorr i j hij.symm r s) (by simp),
    covariance_map_fun (by fun_prop) (by fun_prop) (hG i).aestronglyMeasurable.aemeasurable]

/-- For a positive-definite sensitivity limit $H_0$, the Godambe sandwich covariance $H_0^{-1} J_0
H_0^{-1}$ equals the inverse Hessian $H_0^{-1}$ if and only if $J_0 = H_0$. -/
theorem sandwichCov_eq_inv_iff {D : ℕ} {H₀ J₀ : Matrix (Fin D) (Fin D) ℝ} (hH₀ : H₀.PosDef) :
    H₀⁻¹ * J₀ * H₀⁻¹ = H₀⁻¹ ↔ J₀ = H₀ := by
  have hu : IsUnit H₀.det := isUnit_iff_ne_zero.mpr hH₀.det_pos.ne'
  have hmul : H₀ * H₀⁻¹ = 1 := Matrix.mul_nonsing_inv H₀ hu
  have hinv_mul : H₀⁻¹ * H₀ = 1 := Matrix.nonsing_inv_mul H₀ hu
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, hinv_mul, Matrix.one_mul]⟩
  calc J₀ = (H₀ * H₀⁻¹) * J₀ * (H₀⁻¹ * H₀) := by rw [hmul, hinv_mul, Matrix.one_mul, Matrix.mul_one]
    _ = H₀ * (H₀⁻¹ * J₀ * H₀⁻¹) * H₀ := by simp only [Matrix.mul_assoc]
    _ = H₀ := by rw [h, hmul, Matrix.one_mul]

/-- For positive-definite $H_0$ and positive-semidefinite $J_0$, the centered Gaussian sandwich law
$\mathcal{N}(0, H_0^{-1} J_0 H_0^{-1})$ coincides with the Bernstein–von Mises posterior limit
$\mathcal{N}(0, H_0^{-1})$ if and only if $J_0 = H_0$. -/
theorem multivariateGaussian_zero_sandwich_eq_iff {D : ℕ} {H₀ J₀ : Matrix (Fin D) (Fin D) ℝ}
    (hH₀ : H₀.PosDef) (hJ₀ : J₀.PosSemidef) :
    multivariateGaussian 0 (H₀⁻¹ * J₀ * H₀⁻¹) = multivariateGaussian 0 H₀⁻¹ ↔ J₀ = H₀ := by
  refine ⟨fun h ↦ (sandwichCov_eq_inv_iff hH₀).mp ?_,
    fun h ↦ by rw [(sandwichCov_eq_inv_iff hH₀).mpr h]⟩
  have hsand_psd : (H₀⁻¹ * J₀ * H₀⁻¹).PosSemidef := by
    simpa only [hH₀.inv.isHermitian.eq] using hJ₀.mul_mul_conjTranspose_same H₀⁻¹
  have hcov := congrArg TauCeti.covMatrix h
  rwa [TauCeti.Probability.covMatrix_multivariateGaussian 0 hsand_psd,
    TauCeti.Probability.covMatrix_multivariateGaussian 0 hH₀.inv.posSemidef] at hcov

/-- Asymptotic frequentist coverage calibration of composite-likelihood posteriors when $J_0 = H_0$:
if $H_0$ is positive definite, $J_0 = H_0$, $-\sqrt{n}(\theta_n - \theta_0) \xrightarrow{\mathrm{d}}
\mathcal{N}(0, H_0^{-1} J_0 H_0^{-1})$, the rescaled composite posteriors converge almost surely in
total variation to $\mathcal{N}(0, H_0^{-1})$, and random convex measurable credible sets $S_n$ of
asymptotic posterior mass $\rho \in (0, 1)$ rescale indicator-pointwise almost surely to $R$ with
$0 < \mathrm{volume}(R) < \infty$, then $P(\theta_0 \in S_n) \to \rho$. -/
theorem tendsto_coverage_compositePosterior_of_godambe_eq {D : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {θ_n : ℕ → Ω → EuclideanSpace ℝ (Fin D)}
    {θ₀ : EuclideanSpace ℝ (Fin D)} {Pi_n : ℕ → Ω → ProbabilityMeasure (EuclideanSpace ℝ (Fin D))}
    {S_n : ℕ → Ω → Set (EuclideanSpace ℝ (Fin D))} {ρ : ℝ} {R : Set (EuclideanSpace ℝ (Fin D))}
    {H₀ J₀ : Matrix (Fin D) (Fin D) ℝ} (hH₀ : H₀.PosDef) (hJH : J₀ = H₀)
    (hS_conv : ∀ n ω, Convex ℝ (S_n n ω)) (hS_meas : ∀ n ω, MeasurableSet (S_n n ω))
    (hθ₀_meas : ∀ n, MeasurableSet {ω | θ₀ ∈ S_n n ω}) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    (hPi : ∀ᵐ ω ∂P, Tendsto (fun n ↦ (Pi_n n ω : Measure _).real (S_n n ω)) atTop (𝓝 ρ))
    (hθ_dist : TendstoInDistribution (fun (n : ℕ) ω ↦ -(√(n : ℝ) • (θ_n n ω - θ₀))) atTop
      (id : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)) (fun _ ↦ P)
      (multivariateGaussian 0 (H₀⁻¹ * J₀ * H₀⁻¹)))
    (hQ_tv : ∀ᵐ ω ∂P, Tendsto (fun (n : ℕ) ↦
      tvDist ((Pi_n n ω : Measure _).map (fun θ ↦ √(n : ℝ) • (θ - θ_n n ω)))
        (multivariateGaussian 0 H₀⁻¹)) atTop (𝓝 0))
    (hR_lim : ∀ᵐ ω ∂P,
      TendstoIndicator (fun (n : ℕ) ↦ (fun θ ↦ √(n : ℝ) • (θ - θ_n n ω)) '' S_n n ω) R)
    (hR_pos : 0 < volume R) (hR_lt_top : volume R < ∞) :
    Tendsto (fun n ↦ P.real {ω | θ₀ ∈ S_n n ω}) atTop (𝓝 ρ) := by
  have hQ_ac : multivariateGaussian 0 H₀⁻¹ ≪ volume := by
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hH₀.inv 0]
    exact withDensity_absolutelyContinuous volume _
  rw [(sandwichCov_eq_inv_iff hH₀).mpr hJH] at hθ_dist
  exact tendsto_coverage_generalizedPosterior_of_absolutelyContinuous hS_conv hS_meas hθ₀_meas
    hρ hPi hQ_ac hθ_dist hQ_tv hR_lim hR_pos hR_lt_top

end GodambeAndCoverage

/-! ### 3. Compact parametric reduction for uniform third-derivative bounds -/

section ParametricBoundedReduction

/-- Coordinate-Frobenius third-derivative bound for parametric loss families: if $K \subseteq
\mathbb{R}^D$ and $S \subseteq \mathbb{R}^d$ are compact, $s_n \in S$ for all $n$, and every third
partial derivative $\partial_{\theta_i}\partial_{\theta_j}\partial_{\theta_k} h(\theta, s)$ is
jointly continuous on $K \times S$, then the Euclidean Frobenius norm of the third coordinate
derivatives of $\theta \mapsto h(\theta, s_n)$ is uniformly bounded over $n \in \mathbb{N}$ and
$\theta \in K$. -/
theorem uniformlyBounded_coordinateDeriv_three_of_parametric_compact {D d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin D))} {S : Set (EuclideanSpace ℝ (Fin d))}
    {s_seq : ℕ → EuclideanSpace ℝ (Fin d)}
    {h : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : IsCompact K) (hS : IsCompact S) (hs : ∀ n, s_seq n ∈ S)
    (hcont : ∀ i j k : Fin D, ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin d) ↦
        TauCeti.coordinateDeriv [i, j, k] (fun θ ↦ h θ p.2) p.1) (K ×ˢ S)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ∀ θ ∈ K,
      √(∑ i : Fin D, ∑ j : Fin D, ∑ k : Fin D,
        (TauCeti.coordinateDeriv [i, j, k] (fun x ↦ h x (s_seq n)) θ) ^ 2) ≤ C := by
  let Φ : EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
    √(∑ i : Fin D, ∑ j : Fin D, ∑ k : Fin D,
      (TauCeti.coordinateDeriv [i, j, k] (fun x ↦ h x p.2) p.1) ^ 2)
  have hΦ_cont : ContinuousOn Φ (K ×ˢ S) := Real.continuous_sqrt.comp_continuousOn <|
    continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦
      continuousOn_finsetSum _ fun k _ ↦ (hcont i j k).pow 2
  obtain ⟨M, hM⟩ := (hK.prod hS).exists_bound_of_continuousOn hΦ_cont
  refine ⟨max M 0, le_max_right M 0, fun n θ hθ ↦ ?_⟩
  have hbound : ‖Φ (θ, s_seq n)‖ ≤ M := hM (θ, s_seq n) ⟨hθ, hs n⟩
  exact (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hbound).trans (le_max_left M 0))

/-- Local-agreement version of `uniformlyBounded_coordinateDeriv_three_of_parametric_compact`: when
$f_n(\theta) = h(\theta, s_n)$ throughout an open neighborhood $U \supseteq K$, the third coordinate
derivatives of $f_n$ are uniformly bounded in Frobenius norm on $K$. -/
theorem uniformlyBounded_coordinateDeriv_three_of_parametric_eqOn {D d : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin D))} {S : Set (EuclideanSpace ℝ (Fin d))}
    {s_seq : ℕ → EuclideanSpace ℝ (Fin d)}
    {h : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin d) → ℝ}
    {f_n : ℕ → EuclideanSpace ℝ (Fin D) → ℝ}
    (hU : IsOpen U) (hKU : K ⊆ U) (hK : IsCompact K) (hS : IsCompact S) (hs : ∀ n, s_seq n ∈ S)
    (hf_eq : ∀ n, ∀ θ ∈ U, f_n n θ = h θ (s_seq n))
    (hcont : ∀ i j k : Fin D, ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin d) ↦
        TauCeti.coordinateDeriv [i, j, k] (fun θ ↦ h θ p.2) p.1) (K ×ˢ S)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ∀ θ ∈ K,
      √(∑ i : Fin D, ∑ j : Fin D, ∑ k : Fin D,
        (TauCeti.coordinateDeriv [i, j, k] (f_n n) θ) ^ 2) ≤ C := by
  obtain ⟨C, hC0, hC⟩ :=
    uniformlyBounded_coordinateDeriv_three_of_parametric_compact hK hS hs hcont
  refine ⟨C, hC0, fun n θ hθ ↦ ?_⟩
  have hev : f_n n =ᶠ[𝓝 θ] fun x ↦ h x (s_seq n) :=
    Filter.eventually_of_mem (hU.mem_nhds (hKU hθ)) fun x hx ↦ hf_eq n x hx
  have hcd : ∀ i j k : Fin D, TauCeti.coordinateDeriv [i, j, k] (f_n n) θ =
      TauCeti.coordinateDeriv [i, j, k] (fun x ↦ h x (s_seq n)) θ := fun i j k ↦
    (hev.coordinateDeriv [i, j, k]).eq_of_nhds
  simp_rw [hcd]; exact hC n θ hθ

/-- Fréchet third-derivative parametric reduction on compacta: if $K \subseteq U \subseteq
\mathbb{R}^D$ with $K$ compact and $U$ open, $S \subseteq \mathbb{R}^d$ is compact with $s_n \in S$,
each $f_n$ is $C^3$ on $U$ with $f_n(\theta) = h(\theta, s_n)$ on $U$, and all third coordinate
derivatives of $h$ with respect to $\theta$ are continuous on $K \times S$, then
$\|D^3 f_n(\theta)\|$ is uniformly bounded over $n \in \mathbb{N}$ and $\theta \in K$. -/
theorem uniformlyBounded_fderiv_three_of_parametric_compact {D d : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin D))} {S : Set (EuclideanSpace ℝ (Fin d))}
    {s_seq : ℕ → EuclideanSpace ℝ (Fin d)}
    {h : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin d) → ℝ}
    {f_n : ℕ → EuclideanSpace ℝ (Fin D) → ℝ}
    (hU : IsOpen U) (hKU : K ⊆ U) (hK : IsCompact K) (hS : IsCompact S) (hs : ∀ n, s_seq n ∈ S)
    (hf_smooth : ∀ n, ContDiffOn ℝ 3 (f_n n) U)
    (hf_eq : ∀ n, ∀ θ ∈ U, f_n n θ = h θ (s_seq n))
    (hcont : ∀ i j k : Fin D, ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin d) ↦
        TauCeti.coordinateDeriv [i, j, k] (fun θ ↦ h θ p.2) p.1) (K ×ˢ S)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ∀ θ ∈ K, ‖iteratedFDeriv ℝ 3 (f_n n) θ‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ :=
    uniformlyBounded_coordinateDeriv_three_of_parametric_eqOn hU hKU hK hS hs hf_eq hcont
  refine ⟨C, hC0, fun n θ hθ ↦ ?_⟩
  have hf_at : ContDiffAt ℝ 3 (f_n n) θ := (hf_smooth n).contDiffAt (hU.mem_nhds (hKU hθ))
  refine (ContDiff.norm_iteratedFDeriv_three_le_frobenius_coordinateDeriv hf_at).trans ?_
  simpa only [Real.norm_eq_abs, sq_abs] using hC n θ hθ

end ParametricBoundedReduction

/-! ### 4. Dense antitone interval convergence and multivariate Laplace/cumulant bridges -/

section SupportingLemmas

/-- Eventual-antitonicity version of dense-to-uniform supremum convergence on $[a, b]$: if $g$ is
continuous on $[a, b]$ ($a \le b$), $g_n$ is eventually antitone on $[a, b]$, and $g_n \to g$
pointwise on a dense subset $S \subseteq [a, b]$ containing $a$ and $b$, then
$\sup_{y \in [a, b]} |g_n(y) - g(y)| \to 0$. -/
theorem tendsto_sSup_abs_sub_Icc_of_eventually_antitoneOn_dense {a b : ℝ} {g : ℝ → ℝ}
    {g_n : ℕ → ℝ → ℝ} {S : Set ℝ} (hab : a ≤ b) (hg : ContinuousOn g (Icc a b))
    (hg_anti : ∀ᶠ n in atTop, AntitoneOn (g_n n) (Icc a b))
    (hS : S ⊆ Icc a b) (hdense : Icc a b ⊆ closure S) (ha : a ∈ S) (hb : b ∈ S)
    (hlim : ∀ y ∈ S, Tendsto (fun n ↦ g_n n y) atTop (𝓝 (g y))) :
    (∀ᶠ n in atTop, BddAbove ((fun y ↦ |g_n n y - g y|) '' Icc a b)) ∧
      Tendsto (fun n ↦ sSup ((fun y ↦ |g_n n y - g y|) '' Icc a b)) atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hg_anti
  obtain ⟨hbdd_shift, hlim_shift⟩ := AntitoneOn.tendsto_sSup_abs_sub_Icc_of_dense hab hg
    (f := fun k ↦ g_n (k + N)) (fun k ↦ hN (k + N) (Nat.le_add_left N k)) hS hdense ha hb
    (fun y hy ↦ (hlim y hy).comp (tendsto_add_atTop_nat N))
  refine ⟨eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩, (tendsto_add_atTop_iff_nat N).mp hlim_shift⟩
  simpa only [Nat.sub_add_cancel hn] using hbdd_shift (n - N)

/-- Uniform supremum convergence on $[a, b]$ ($a < b$) for a sequence of antitone functions $g_n$
converging pointwise to a continuous function $g$ on a dense subset $S \subseteq [a, b]$ with
$a \in S$ and $b \in S$. -/
theorem tendsto_sSup_abs_sub_Icc_of_antitoneOn_dense {a b : ℝ} {g : ℝ → ℝ} {g_n : ℕ → ℝ → ℝ}
    {S : Set ℝ} (hab : a < b) (hg : ContinuousOn g (Icc a b))
    (hg_anti : ∀ n, AntitoneOn (g_n n) (Icc a b))
    (hS : S ⊆ Icc a b) (hdense : Icc a b ⊆ closure S) (ha : a ∈ S) (hb : b ∈ S)
    (hlim : ∀ y ∈ S, Tendsto (fun n ↦ g_n n y) atTop (𝓝 (g y))) :
    (∀ n, BddAbove ((fun y ↦ |g_n n y - g y|) '' Icc a b)) ∧
      Tendsto (fun n ↦ sSup ((fun y ↦ |g_n n y - g y|) '' Icc a b)) atTop (𝓝 0) :=
  AntitoneOn.tendsto_sSup_abs_sub_Icc_of_dense hab.le hg hg_anti hS hdense ha hb hlim

open scoped ContDiff in
/-- Smoothness and differentiation under the integral sign for the multivariate exponential Laplace
transform $G_\mu(\theta) = \int \exp\langle \theta, x \rangle\,\mathrm{d}\mu(x)$ on
$\mathrm{int}(\mathcal{S}_\mu)$ along arbitrary coordinate multi-indices `idx : List (Fin D)`. -/
theorem contDiffOn_and_coordinateDeriv_expLaplace {D : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin D))) :
    ContDiffOn ℝ ∞ (expLaplace μ) (interior (mvIntegrableExpSet μ)) ∧
      ∀ θ ∈ interior (mvIntegrableExpSet μ), ∀ idx : List (Fin D),
        Integrable (fun x ↦ (∏ r : Fin idx.length, x (idx.get r)) * Real.exp ⟪θ, x⟫_ℝ) μ ∧
          TauCeti.coordinateDeriv idx (expLaplace μ) θ =
            ∫ x, (∏ r : Fin idx.length, x (idx.get r)) * Real.exp ⟪θ, x⟫_ℝ ∂μ :=
  ⟨contDiffOn_expLaplace_interior μ, fun _ hθ idx ↦
    ⟨integrable_prod_exp_of_mem_interior_mvIntegrableExpSet hθ idx,
      coordinateDeriv_expLaplace_eq_integral hθ idx⟩⟩

/-- Convexity and first-, second-, and third-order partial derivative cumulant identities for
$\kappa_\mu(\theta) = \log \int \exp\langle \theta, x \rangle\,\mathrm{d}\mu(x)$ on
$\Theta_\mu = \mathrm{cumulantDomain}\,\mu$ and its interior under the exponentially tilted
probability measure $P_\theta = \mathrm{mvTilt}\,\mu\,\theta$. -/
theorem convex_and_coordinateDeriv_mvCgf {D : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin D))) :
    Convex ℝ (cumulantDomain μ) ∧
      ConvexOn ℝ (cumulantDomain μ) (mvCgf μ) ∧
      (∀ θ ∈ cumulantDomain μ, IsProbabilityMeasure (mvTilt μ θ)) ∧
      ∀ θ ∈ interior (cumulantDomain μ),
        (∀ i : Fin D, TauCeti.coordinateDeriv [i] (mvCgf μ) θ =
          ∫ x, x i ∂(mvTilt μ θ)) ∧
        (∀ i j : Fin D, TauCeti.coordinateDeriv [i, j] (mvCgf μ) θ =
          cov[fun x ↦ x i, fun x ↦ x j; mvTilt μ θ]) ∧
        (∀ i j k : Fin D, TauCeti.coordinateDeriv [i, j, k] (mvCgf μ) θ =
          ∫ x, (x i - ∫ y, y i ∂(mvTilt μ θ)) *
            (x j - ∫ y, y j ∂(mvTilt μ θ)) *
            (x k - ∫ y, y k ∂(mvTilt μ θ)) ∂(mvTilt μ θ)) :=
  ⟨convex_cumulantDomain μ, convexOn_mvCgf μ,
    fun _ hθ ↦ isProbabilityMeasure_mvTilt_of_mem_cumulantDomain hθ,
    fun _ hθ ↦ ⟨coordinateDeriv_one_mvCgf_eq_integral hθ,
      coordinateDeriv_two_mvCgf_eq_cov hθ,
      coordinateDeriv_three_mvCgf_eq_centralMoment hθ⟩⟩

end SupportingLemmas

/-! ### 5. Two-dimensional calibrated vs. miscalibrated composite-likelihood witnesses -/

section CompositeBenchmarkWitness

/-- Two-component composite score on $\mathbb{R}^2 \times \mathbb{R}^2$ reading independent
coordinates $\omega_1$ and $\omega_2$. -/
def uncorrelatedCompositeScore (j : Fin 2)
    (ω : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  if j = 0 then ω.1 else ω.2

theorem uncorrelatedCompositeScore_def (j : Fin 2)
    (ω : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    uncorrelatedCompositeScore j ω = if j = 0 then ω.1 else ω.2 := rfl

@[simp, grind =] theorem uncorrelatedCompositeScore_zero
    (ω : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    uncorrelatedCompositeScore 0 ω = ω.1 := rfl

@[simp, grind =] theorem uncorrelatedCompositeScore_one
    (ω : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    uncorrelatedCompositeScore 1 ω = ω.2 := rfl

private lemma uncorrelatedCompositeScore_zero_eq : uncorrelatedCompositeScore 0 = Prod.fst := by
  ext ω; rfl
private lemma uncorrelatedCompositeScore_one_eq : uncorrelatedCompositeScore 1 = Prod.snd := by
  ext ω; rfl

/-- Duplicated two-component composite score on $\mathbb{R}^2 \times \mathbb{R}^2$ repeating the
first observation $\omega_1$ in both factors ($G_0 = G_1$). -/
def duplicatedCompositeScore (_ : Fin 2)
    (ω : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := ω.1

theorem duplicatedCompositeScore_def (j : Fin 2)
    (ω : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    duplicatedCompositeScore j ω = ω.1 := rfl

@[simp, grind =] theorem duplicatedCompositeScore_apply (j : Fin 2)
    (ω : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    duplicatedCompositeScore j ω = ω.1 := rfl

/-- Two-dimensional Gaussian benchmark contrasting calibrated and miscalibrated composite
posteriors: under $P = \mathcal{N}(0, I_2) \otimes \mathcal{N}(0, I_2)$ at $n = 2$,
`uncorrelatedCompositeScore` satisfies $J_2 = A_2 = I_2$ with calibrated asymptotic coverage
$\rho \in (0, 1)$, whereas `duplicatedCompositeScore` ($G_0 = G_1$) has $A_2 = I_2$ and
$J_2 = 2 \bullet A_2$, so $\mathcal{N}(0, A_2^{-1} J_2 A_2^{-1}) \neq \mathcal{N}(0, A_2^{-1})$. -/
theorem godambe_and_coverage_compositeScore_witness (θ₀ : EuclideanSpace ℝ (Fin 2)) :
    let γ := stdGaussian (EuclideanSpace ℝ (Fin 2))
    let P := γ.prod γ
    let A_uncorr := godambeSensitivityMatrix P 2 uncorrelatedCompositeScore
    let J_uncorr := godambeVariabilityMatrix P 2 uncorrelatedCompositeScore
    let A_dup := godambeSensitivityMatrix P 2 duplicatedCompositeScore
    let J_dup := godambeVariabilityMatrix P 2 duplicatedCompositeScore
    let ρ := γ.real (Metric.closedBall 0 1)
    A_uncorr = 1 ∧ J_uncorr = 1 ∧
      multivariateGaussian 0 (A_uncorr⁻¹ * J_uncorr * A_uncorr⁻¹) =
        multivariateGaussian 0 A_uncorr⁻¹ ∧
      A_dup = 1 ∧ J_dup = (2 : ℝ) • A_dup ∧
      multivariateGaussian 0 (A_dup⁻¹ * J_dup * A_dup⁻¹) ≠
        multivariateGaussian 0 A_dup⁻¹ ∧
      ρ ∈ Set.Ioo (0 : ℝ) 1 ∧
      Tendsto (fun n ↦ γ.real {ω | θ₀ ∈ gaussianWitnessCredibleSet θ₀ n ω}) atTop (𝓝 ρ) := by
  set γ : Measure (EuclideanSpace ℝ (Fin 2)) := stdGaussian (EuclideanSpace ℝ (Fin 2))
  set P : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) := γ.prod γ
  have hmap_fst : P.map Prod.fst = γ := by simp [P, Measure.map_fst_prod]
  have hmap_snd : P.map Prod.snd = γ := by simp [P, Measure.map_snd_prod]
  have hcov_γ : TauCeti.covMatrix γ = 1 := by
    rw [show γ = multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) from
      multivariateGaussian_zero_one.symm]
    exact TauCeti.Probability.covMatrix_multivariateGaussian 0 Matrix.PosSemidef.one
  have hhalf_two : (2 : ℝ)⁻¹ • ((1 : Matrix (Fin 2) (Fin 2) ℝ) + 1) = 1 := by
    ext r s; simp [Matrix.add_apply]; ring
  have hA_uncorr : godambeSensitivityMatrix P 2 uncorrelatedCompositeScore = 1 := by
    rw [godambeSensitivityMatrix_def, Fin.sum_univ_two, uncorrelatedCompositeScore_zero_eq,
      uncorrelatedCompositeScore_one_eq, hmap_fst, hmap_snd, hcov_γ]; exact hhalf_two
  have hlp_id : MemLp (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 2 γ :=
    IsGaussian.memLp_two_id
  have hlp_uncorr : ∀ j : Fin 2, MemLp (uncorrelatedCompositeScore j) 2 P := fun j ↦ by
    fin_cases j
    · exact uncorrelatedCompositeScore_zero_eq ▸ hlp_id.comp_fst γ
    · exact uncorrelatedCompositeScore_one_eq ▸ hlp_id.comp_snd γ
  have huncorr : ∀ i j : Fin 2, i ≠ j → ∀ r s : Fin 2,
      cov[fun ω ↦ uncorrelatedCompositeScore i ω r,
        fun ω ↦ uncorrelatedCompositeScore j ω s; P] = 0 := by
    intro i j hij r s
    have hcoord_lp : ∀ c : Fin 2, MemLp (fun x : EuclideanSpace ℝ (Fin 2) ↦ x c) 2 γ := fun c ↦
      (EuclideanSpace.proj (𝕜 := ℝ) c).comp_memLp' hlp_id
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact covariance_fst_snd_prod (hcoord_lp r) (hcoord_lp s)
    · rw [covariance_comm]; exact covariance_fst_snd_prod (hcoord_lp s) (hcoord_lp r)
    · exact absurd rfl hij
  have hJ_uncorr : godambeVariabilityMatrix P 2 uncorrelatedCompositeScore = 1 :=
    (godambeVariabilityMatrix_eq_sensitivityMatrix_of_uncorrelated 2 hlp_uncorr huncorr).trans
      hA_uncorr
  have hA_dup : godambeSensitivityMatrix P 2 duplicatedCompositeScore = 1 := by
    rw [godambeSensitivityMatrix_def, Fin.sum_univ_two]
    have h0 : P.map (duplicatedCompositeScore 0) = γ := hmap_fst
    have h1 : P.map (duplicatedCompositeScore 1) = γ := hmap_fst
    rw [h0, h1, hcov_γ]; exact hhalf_two
  have hJ_dup : godambeVariabilityMatrix P 2 duplicatedCompositeScore =
      (2 : ℝ) • godambeSensitivityMatrix P 2 duplicatedCompositeScore := by
    rw [godambeVariabilityMatrix_def, hA_dup]
    have hsum_fn : (fun ω : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        ∑ j : Fin 2, duplicatedCompositeScore j ω) =
        (fun z : EuclideanSpace ℝ (Fin 2) ↦ 0 + (2 : ℝ) • z) ∘ Prod.fst := by
      ext ω r; simp [two_smul]
    have hmap_dup : P.map (fun ω ↦ ∑ j : Fin 2, duplicatedCompositeScore j ω) =
        multivariateGaussian 0 ((4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
      rw [hsum_fn, ← Measure.map_map (by fun_prop) measurable_fst, hmap_fst,
        show γ = multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) from
          multivariateGaussian_zero_one.symm,
        TauCeti.Probability.map_add_smul_multivariateGaussian 0 Matrix.PosSemidef.one 0 2]
      norm_num
    rw [hmap_dup, TauCeti.Probability.covMatrix_multivariateGaussian 0
      (Matrix.PosSemidef.one.smul (by positivity)), smul_smul]; norm_num
  have hgauss_eq : multivariateGaussian 0
      ((godambeSensitivityMatrix P 2 uncorrelatedCompositeScore)⁻¹ *
        godambeVariabilityMatrix P 2 uncorrelatedCompositeScore *
        (godambeSensitivityMatrix P 2 uncorrelatedCompositeScore)⁻¹) =
      multivariateGaussian 0 (godambeSensitivityMatrix P 2 uncorrelatedCompositeScore)⁻¹ := by
    rw [hA_uncorr, hJ_uncorr]
    exact (multivariateGaussian_zero_sandwich_eq_iff Matrix.PosDef.one Matrix.PosSemidef.one).mpr
      rfl
  have hgauss_ne : multivariateGaussian 0
      ((godambeSensitivityMatrix P 2 duplicatedCompositeScore)⁻¹ *
        godambeVariabilityMatrix P 2 duplicatedCompositeScore *
        (godambeSensitivityMatrix P 2 duplicatedCompositeScore)⁻¹) ≠
      multivariateGaussian 0 (godambeSensitivityMatrix P 2 duplicatedCompositeScore)⁻¹ := by
    rw [hJ_dup, hA_dup, ne_eq,
      multivariateGaussian_zero_sandwich_eq_iff Matrix.PosDef.one
        (Matrix.PosSemidef.one.smul zero_le_two)]
    intro h21; have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h21; norm_num at h00
  obtain ⟨hρ_mem, hcov_lim⟩ := tendsto_coverage_gaussianBallWitness θ₀
  exact ⟨hA_uncorr, hJ_uncorr, hgauss_eq, hA_dup, hJ_dup, hgauss_ne, hρ_mem, hcov_lim⟩

/-- Two-dimensional Gaussian composite-risk witness: under $P = \mathcal{N}(0, I_2) \otimes
\mathcal{N}(0, I_2)$, the two-component Gaussian composite population risk is minimized at the true
parameter $\theta_0 = 0$ against every $\theta \in \mathbb{R}^2$. -/
theorem compositePopulationRisk_gaussianPair_witness (θ : EuclideanSpace ℝ (Fin 2)) :
    let γ := stdGaussian (EuclideanSpace ℝ (Fin 2))
    let P := γ.prod γ
    let p : ∀ _ : Fin 2, EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Unit → ℝ :=
      fun _ η x _ ↦ TauCeti.Probability.multivariateGaussianPDFReal η 1 x
    compositePopulationRisk P 2 uncorrelatedCompositeScore (fun _ _ ↦ ()) p 0 ≤
      compositePopulationRisk P 2 uncorrelatedCompositeScore (fun _ _ ↦ ()) p θ := by
  set γ : Measure (EuclideanSpace ℝ (Fin 2)) := stdGaussian (EuclideanSpace ℝ (Fin 2))
  let p : ∀ _ : Fin 2, EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Unit → ℝ :=
    fun _ η x _ ↦ TauCeti.Probability.multivariateGaussianPDFReal η 1 x
  have hs_meas : ∀ j : Fin 2, Measurable (uncorrelatedCompositeScore j) := fun j ↦ by
    fin_cases j
    · exact uncorrelatedCompositeScore_zero_eq ▸ measurable_fst
    · exact uncorrelatedCompositeScore_one_eq ▸ measurable_snd
  have hp_meas : ∀ η : EuclideanSpace ℝ (Fin 2),
      Measurable (Function.uncurry fun (x : EuclideanSpace ℝ (Fin 2)) (_ : Unit) ↦
        TauCeti.Probability.multivariateGaussianPDFReal η 1 x) := fun η ↦
    (TauCeti.Probability.measurable_multivariateGaussianPDFReal η 1).comp measurable_fst
  have hp_int_one : ∀ η : EuclideanSpace ℝ (Fin 2),
      Integrable (fun x ↦ TauCeti.Probability.multivariateGaussianPDFReal η 1 x) volume ∧
        ∫ x, TauCeti.Probability.multivariateGaussianPDFReal η 1 x ∂volume = 1 := fun η ↦ by
    have hwd : multivariateGaussian η (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        volume.withDensity
          (fun x ↦ ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal η 1 x)) :=
      (TauCeti.Probability.multivariateGaussian_eq_withDensity Matrix.PosDef.one η).trans
        (by rw [TauCeti.Probability.multivariateGaussianPDF_def])
    have hint := TauCeti.Probability.integrable_of_eq_withDensity hwd
      (TauCeti.Probability.measurable_multivariateGaussianPDFReal η 1).aemeasurable
      (ae_of_all _ fun x ↦ TauCeti.Probability.multivariateGaussianPDFReal_nonneg η 1 x)
    have hone : (multivariateGaussian η (1 : Matrix (Fin 2) (Fin 2) ℝ)).real Set.univ = 1 :=
      probReal_univ
    rw [hwd, TauCeti.Probability.measureReal_withDensity_ofReal
      (ae_of_all _ fun x ↦ TauCeti.Probability.multivariateGaussianPDFReal_nonneg η 1 x)
      MeasurableSet.univ hint.aemeasurable.restrict, Measure.restrict_univ] at hone
    exact ⟨hint, hone⟩
  have hγ_wd : γ = volume.withDensity
      (fun x ↦ ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal 0 1 x)) := by
    rw [show γ = multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) from
      multivariateGaussian_zero_one.symm,
      TauCeti.Probability.multivariateGaussian_eq_withDensity Matrix.PosDef.one 0,
      TauCeti.Probability.multivariateGaussianPDF_def]
  have hlog_int_γ : ∀ η : EuclideanSpace ℝ (Fin 2),
      Integrable (fun x ↦ Real.log (TauCeti.Probability.multivariateGaussianPDFReal η 1 x)) γ :=
    fun η ↦ by
      have hlog_eq : (fun x : EuclideanSpace ℝ (Fin 2) ↦
          Real.log (TauCeti.Probability.multivariateGaussianPDFReal η 1 x)) =
          fun x ↦ Real.log ((2 * Real.pi) ^ (-(Fintype.card (Fin 2) : ℝ) / 2)) -
            ‖x - η‖ ^ 2 / 2 := by
        ext x
        rw [congrFun (TauCeti.Probability.multivariateGaussianPDFReal_def η 1) x]
        have hc_pos : 0 < (2 * Real.pi) ^ (-(Fintype.card (Fin 2) : ℝ) / 2) := by positivity
        simp only [Matrix.det_one, Real.one_rpow, mul_one, inv_one, Matrix.toLpLin_one,
          LinearMap.id_coe, id_eq, real_inner_self_eq_norm_sq]
        rw [Real.log_mul hc_pos.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
      rw [hlog_eq]
      have hlp_γ : MemLp (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 2 γ :=
        IsGaussian.memLp_two_id
      have hsub_lp : MemLp (fun x : EuclideanSpace ℝ (Fin 2) ↦ x - η) 2 γ :=
        hlp_γ.sub (memLp_const η)
      exact (integrable_const _).sub
        (((memLp_two_iff_integrable_sq_norm hsub_lp.aestronglyMeasurable).mp hsub_lp).div_const 2)
  refine compositePopulationRisk_le_of_conditional_density 2 (fun _ ↦ volume) hs_meas
    (fun _ ↦ measurable_const) (fun _ ↦ hp_meas 0) (fun _ ↦ hp_meas θ) (fun j ↦ ?_)
    (fun _ _ ↦ ae_of_all _ fun x ↦
      ⟨TauCeti.Probability.multivariateGaussianPDFReal_pos (by simp) 0 x,
        TauCeti.Probability.multivariateGaussianPDFReal_pos (by simp) θ x⟩)
    (fun _ _ ↦ (hp_int_one 0).2) (fun _ _ ↦ (hp_int_one θ).1)
    (fun _ _ ↦ (hp_int_one θ).2.le) (fun j ↦ ?_) (fun j ↦ ?_)
  · have hmap_s : (γ.prod γ).map (uncorrelatedCompositeScore j) = γ := by
      fin_cases j
      · exact uncorrelatedCompositeScore_zero_eq ▸ by simp [Measure.map_fst_prod]
      · exact uncorrelatedCompositeScore_one_eq ▸ by simp [Measure.map_snd_prod]
    have hmap_t :
        (γ.prod γ).map (fun _ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ ()) =
          Measure.dirac () := by simp
    ext E hE
    rw [Measure.map_apply (measurable_const.prodMk (hs_meas j)) hE,
      show (fun y ↦ ((), uncorrelatedCompositeScore j y)) ⁻¹' E =
        uncorrelatedCompositeScore j ⁻¹' (Prod.mk () ⁻¹' E) from rfl,
      ← Measure.map_apply (hs_meas j) (measurable_prodMk_left hE),
      hmap_s, hmap_t, Measure.compProd_apply hE, lintegral_dirac,
      conditionalDensityKernel_apply volume (hp_meas 0) (), ← hγ_wd]
  · fin_cases j
    · exact uncorrelatedCompositeScore_zero_eq ▸ (hlog_int_γ 0).comp_fst γ
    · exact uncorrelatedCompositeScore_one_eq ▸ (hlog_int_γ 0).comp_snd γ
  · fin_cases j
    · exact uncorrelatedCompositeScore_zero_eq ▸ (hlog_int_γ θ).comp_fst γ
    · exact uncorrelatedCompositeScore_one_eq ▸ (hlog_int_γ θ).comp_snd γ

end CompositeBenchmarkWitness

end Papers.arxiv_1907_09611

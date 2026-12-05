module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jeffrey W. Miller, "Asymptotic normality, concentration, and coverage of generalized posteriors",
arXiv:1907.09611 (v2), https://arxiv.org/abs/1907.09611v2. Original paper copyright (c) 2019-2021
Jeffrey W. Miller, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Probability.Moments.MultivariateCumulant
public import Papers.arxiv_1907_09611.CompositeLikelihood

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Cox proportional hazards partial likelihood and empirical/population risk functionals

This module formalizes the Cox proportional hazards partial likelihood, empirical and population
log-risk functionals, normalized empirical and population Cox losses, smoothness, global convexity,
and the uniform $8 m^3$ third coordinate derivative bound under bounded covariates from Jeffrey W.
Miller, *Asymptotic normality, concentration, and coverage of generalized posteriors*
(`arXiv:1907.09611`, v2).

## Main declarations
* `coxPartialLikelihood`, `coxEmpiricalLogRisk`, `coxNormalizedLoss`, `coxPopulationLogRisk`,
  `coxPopulationLoss`: Cox partial likelihood $\mathcal{L}_n^{\mathrm{Cox}}(\theta)$, empirical and
  population log-risk functionals $H_y^n(\theta)$ and $h_y(\theta)$, and normalized empirical and
  population Cox losses $f_n(\theta)$ and $f(\theta)$.
* `coxRiskSum_pos_of_lt`: strict positivity of the risk-set exponential sum at an observed index
  $i < n$.
* `coxNormalizedLoss_eq_neg_inv_mul_log_coxPartialLikelihood`: algebraic identity linking
  `coxNormalizedLoss` to $-n^{-1} \log \mathcal{L}_n^{\mathrm{Cox}}(\theta) - n^{-1}
  (\sum_{i < n} Z_i) \log n$.
* `contDiff_coxNormalizedLoss`, `convexOn_coxNormalizedLoss`,
  `abs_coordinateDeriv_three_coxNormalizedLoss_le`: analyticity/smoothness, global convexity, and
  uniform $8 m^3$ third coordinate derivative bound for `coxNormalizedLoss` under bounded
  covariates.

## Source correspondence
* `section:cox` (`arXiv:1907.09611v2`) — `coxPartialLikelihood`, `coxEmpiricalLogRisk`,
  `coxNormalizedLoss`, `coxPopulationLogRisk`, `coxPopulationLoss`,
  `coxNormalizedLoss_eq_neg_inv_mul_log_coxPartialLikelihood`, `contDiff_coxNormalizedLoss`,
  `convexOn_coxNormalizedLoss`, `abs_coordinateDeriv_three_coxNormalizedLoss_le`.

## Formalization Notes
None.
-/

public section
noncomputable section

open Convex Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal InnerProductSpace NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace Papers.arxiv_1907_09611

section CoxDefs

/-- Cox proportional hazards partial likelihood
$\mathcal{L}_n^{\mathrm{Cox}}(\theta) = \prod_{i=1}^n \bigl(\exp\langle \theta, x_i\rangle /
\sum_{j=1}^n \exp\langle \theta, x_j\rangle \mathbf{1}_{y_j \ge y_i}\bigr)^{z_i}$. -/
def coxPartialLikelihood {D n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin D)) (y z : Fin n → ℝ)
    (θ : EuclideanSpace ℝ (Fin D)) : ℝ :=
  ∏ i : Fin n,
    (Real.exp ⟪θ, x i⟫_ℝ / ∑ j : Fin n, if y i ≤ y j then Real.exp ⟪θ, x j⟫_ℝ else 0) ^ (z i)

theorem coxPartialLikelihood_def {D n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin D))
    (y z : Fin n → ℝ) :
    coxPartialLikelihood x y z = fun θ ↦
      ∏ i : Fin n,
        (Real.exp ⟪θ, x i⟫_ℝ /
          ∑ j : Fin n, if y i ≤ y j then Real.exp ⟪θ, x j⟫_ℝ else 0) ^ (z i) := by
  rfl

@[simp, grind =] theorem coxPartialLikelihood_apply {D n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin D)) (y z : Fin n → ℝ)
    (θ : EuclideanSpace ℝ (Fin D)) :
    coxPartialLikelihood x y z θ =
      ∏ i : Fin n,
        (Real.exp ⟪θ, x i⟫_ℝ /
          ∑ j : Fin n, if y i ≤ y j then Real.exp ⟪θ, x j⟫_ℝ else 0) ^ (z i) := by
  rfl

/-- Empirical Cox log-risk functional
$H_y^n(\theta) = \log\bigl(n^{-1} \sum_{j < n} \exp\langle \theta, X_j\rangle
\mathbf{1}_{Y_j \ge y}\bigr)$. -/
def coxEmpiricalLogRisk {D : ℕ} {Ω : Type*} (X : ℕ → Ω → EuclideanSpace ℝ (Fin D))
    (Y : ℕ → Ω → ℝ) (n : ℕ) (y : ℝ) (θ : EuclideanSpace ℝ (Fin D)) (ω : Ω) : ℝ :=
  Real.log ((n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, if y ≤ Y j ω then Real.exp ⟪θ, X j ω⟫_ℝ else 0)

theorem coxEmpiricalLogRisk_def {D : ℕ} {Ω : Type*} (X : ℕ → Ω → EuclideanSpace ℝ (Fin D))
    (Y : ℕ → Ω → ℝ) (n : ℕ) (y : ℝ) :
    coxEmpiricalLogRisk X Y n y = fun θ ω ↦
      Real.log ((n : ℝ)⁻¹ *
        ∑ j ∈ Finset.range n, if y ≤ Y j ω then Real.exp ⟪θ, X j ω⟫_ℝ else 0) := by
  rfl

@[simp, grind =] theorem coxEmpiricalLogRisk_apply {D : ℕ} {Ω : Type*}
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin D)) (Y : ℕ → Ω → ℝ) (n : ℕ) (y : ℝ)
    (θ : EuclideanSpace ℝ (Fin D)) (ω : Ω) :
    coxEmpiricalLogRisk X Y n y θ ω =
      Real.log ((n : ℝ)⁻¹ *
        ∑ j ∈ Finset.range n, if y ≤ Y j ω then Real.exp ⟪θ, X j ω⟫_ℝ else 0) := by
  rfl

/-- Normalized empirical Cox loss
$f_n(\theta) = n^{-1} \sum_{i < n} H_{Y_i}^n(\theta) Z_i -
\langle \theta, n^{-1} \sum_{i < n} Z_i X_i\rangle$. -/
def coxNormalizedLoss {D : ℕ} {Ω : Type*} (X : ℕ → Ω → EuclideanSpace ℝ (Fin D))
    (Y Z : ℕ → Ω → ℝ) (n : ℕ) (θ : EuclideanSpace ℝ (Fin D)) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, coxEmpiricalLogRisk X Y n (Y i ω) θ ω * Z i ω -
    ⟪θ, (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Z i ω • X i ω⟫_ℝ

theorem coxNormalizedLoss_def {D : ℕ} {Ω : Type*} (X : ℕ → Ω → EuclideanSpace ℝ (Fin D))
    (Y Z : ℕ → Ω → ℝ) (n : ℕ) :
    coxNormalizedLoss X Y Z n = fun θ ω ↦
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, coxEmpiricalLogRisk X Y n (Y i ω) θ ω * Z i ω -
        ⟪θ, (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Z i ω • X i ω⟫_ℝ := by
  rfl

@[simp, grind =] theorem coxNormalizedLoss_apply {D : ℕ} {Ω : Type*}
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin D)) (Y Z : ℕ → Ω → ℝ) (n : ℕ)
    (θ : EuclideanSpace ℝ (Fin D)) (ω : Ω) :
    coxNormalizedLoss X Y Z n θ ω =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, coxEmpiricalLogRisk X Y n (Y i ω) θ ω * Z i ω -
        ⟪θ, (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Z i ω • X i ω⟫_ℝ := by
  rfl

/-- Population Cox log-risk functional
$h_y(\theta) = \log \int \exp\langle \theta, X(\omega)\rangle \mathbf{1}_{Y(\omega) \ge y}
\,\mathrm{d}P(\omega)$. -/
def coxPopulationLogRisk {D : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → EuclideanSpace ℝ (Fin D)) (Y : Ω → ℝ) (y : ℝ)
    (θ : EuclideanSpace ℝ (Fin D)) : ℝ :=
  Real.log (∫ ω, (if y ≤ Y ω then Real.exp ⟪θ, X ω⟫_ℝ else 0) ∂P)

theorem coxPopulationLogRisk_def {D : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → EuclideanSpace ℝ (Fin D)) (Y : Ω → ℝ) (y : ℝ) :
    coxPopulationLogRisk P X Y y = fun θ ↦
      Real.log (∫ ω, (if y ≤ Y ω then Real.exp ⟪θ, X ω⟫_ℝ else 0) ∂P) := by
  rfl

@[simp, grind =] theorem coxPopulationLogRisk_apply {D : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → EuclideanSpace ℝ (Fin D)) (Y : Ω → ℝ) (y : ℝ)
    (θ : EuclideanSpace ℝ (Fin D)) :
    coxPopulationLogRisk P X Y y θ =
      Real.log (∫ ω, (if y ≤ Y ω then Real.exp ⟪θ, X ω⟫_ℝ else 0) ∂P) := by
  rfl

/-- Population Cox loss
$f(\theta) = \int h_{Y(\omega)}(\theta) Z(\omega)\,\mathrm{d}P(\omega) -
\langle \theta, \int Z(\omega) X(\omega)\,\mathrm{d}P(\omega)\rangle$. -/
def coxPopulationLoss {D : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → EuclideanSpace ℝ (Fin D)) (Y Z : Ω → ℝ) (θ : EuclideanSpace ℝ (Fin D)) : ℝ :=
  ∫ ω, coxPopulationLogRisk P X Y (Y ω) θ * Z ω ∂P - ⟪θ, ∫ ω, Z ω • X ω ∂P⟫_ℝ

theorem coxPopulationLoss_def {D : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → EuclideanSpace ℝ (Fin D)) (Y Z : Ω → ℝ) :
    coxPopulationLoss P X Y Z = fun θ ↦
      ∫ ω, coxPopulationLogRisk P X Y (Y ω) θ * Z ω ∂P - ⟪θ, ∫ ω, Z ω • X ω ∂P⟫_ℝ := by
  rfl

@[simp, grind =] theorem coxPopulationLoss_apply {D : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → EuclideanSpace ℝ (Fin D)) (Y Z : Ω → ℝ)
    (θ : EuclideanSpace ℝ (Fin D)) :
    coxPopulationLoss P X Y Z θ =
      ∫ ω, coxPopulationLogRisk P X Y (Y ω) θ * Z ω ∂P - ⟪θ, ∫ ω, Z ω • X ω ∂P⟫_ℝ := by
  rfl

/-- For any index $i < n$, the empirical risk-set sum $\sum_{j < n} \exp\langle \theta, X_j\rangle
\mathbf{1}_{Y_j \ge Y_i}$ is strictly positive because the $j = i$ term belongs to the risk set. -/
theorem coxRiskSum_pos_of_lt {D : ℕ} {Ω : Type*}
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin D)) (Y : ℕ → Ω → ℝ) {n i : ℕ} (hi : i < n)
    (θ : EuclideanSpace ℝ (Fin D)) (ω : Ω) :
    0 < ∑ j ∈ Finset.range n, if Y i ω ≤ Y j ω then Real.exp ⟪θ, X j ω⟫_ℝ else 0 := by
  have hle := Finset.single_le_sum
    (f := fun j ↦ if Y i ω ≤ Y j ω then Real.exp ⟪θ, X j ω⟫_ℝ else 0)
    (fun j _ ↦ by split_ifs <;> positivity) (Finset.mem_range.mpr hi)
  simp only [le_refl, ↓reduceIte] at hle
  exact (Real.exp_pos _).trans_le hle

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (ν : ι → Measure α) (A : Set α) :
    (∑ j ∈ s, ν j) A = ∑ j ∈ s, ν j A := by
  rw [← Measure.sum_coe_finset, Measure.sum_apply_of_countable,
    Finset.tsum_subtype s (fun j ↦ ν j A)]

private lemma lintegral_finset_sum_measure' {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (ν : ι → Measure α) (f : α → ℝ≥0∞) :
    ∫⁻ x, f x ∂(∑ j ∈ s, ν j) = ∑ j ∈ s, ∫⁻ x, f x ∂(ν j) := by
  rw [← Measure.sum_coe_finset, lintegral_sum_measure,
    Finset.tsum_subtype s (fun j ↦ ∫⁻ x, f x ∂(ν j))]

private lemma coxRiskMeasure_expLaplace {D : ℕ} {Ω : Type*}
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin D)) (Y : ℕ → Ω → ℝ) (n : ℕ) (y : ℝ) (ω : Ω) :
    let μ : Measure (EuclideanSpace ℝ (Fin D)) :=
      ENNReal.ofReal (n : ℝ)⁻¹ •
        ∑ j ∈ (Finset.range n).filter (fun j ↦ y ≤ Y j ω), Measure.dirac (X j ω)
    IsFiniteMeasure μ ∧
      (∀ θ, expLaplace μ θ =
        (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, if y ≤ Y j ω then Real.exp ⟪θ, X j ω⟫_ℝ else 0) ∧
      (∀ θ, mvCgf μ θ = coxEmpiricalLogRisk X Y n y θ ω) := by
  intro μ
  let s := (Finset.range n).filter (fun j ↦ y ≤ Y j ω)
  have hfin : IsFiniteMeasure μ := by
    constructor
    change (ENNReal.ofReal (n : ℝ)⁻¹ • ∑ j ∈ s, Measure.dirac (X j ω)) Set.univ < ⊤
    rw [smul_apply, finset_sum_measure_apply, smul_eq_mul]
    simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      Finset.sum_const, nsmul_eq_mul, mul_one]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.natCast_lt_top s.card)
  have hexp : ∀ θ, expLaplace μ θ =
      (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, if y ≤ Y j ω then Real.exp ⟪θ, X j ω⟫_ℝ else 0 := by
    intro θ
    rw [expLaplace_def, expLaplaceLIntegral_def]
    have hm : Measurable fun x : EuclideanSpace ℝ (Fin D) ↦
        ENNReal.ofReal (Real.exp ⟪θ, x⟫_ℝ) := by fun_prop
    change (∫⁻ x, ENNReal.ofReal (Real.exp ⟪θ, x⟫_ℝ) ∂(ENNReal.ofReal (n : ℝ)⁻¹ •
      ∑ j ∈ s, Measure.dirac (X j ω))).toReal = _
    rw [lintegral_smul_measure, lintegral_finset_sum_measure', smul_eq_mul]
    simp only [lintegral_dirac' _ hm]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ (Real.exp_pos _).le),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg n)),
      ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
        (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)), Finset.sum_filter]
  exact ⟨hfin, hexp, fun θ ↦ by rw [mvCgf_eq_log_expLaplace, hexp, coxEmpiricalLogRisk_apply]⟩

private lemma coxRiskMeasure_cumulantDomain_univ {D : ℕ} {Ω : Type*}
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin D)) (Y : ℕ → Ω → ℝ) {n i : ℕ} (hi : i < n) (ω : Ω) :
    let μ : Measure (EuclideanSpace ℝ (Fin D)) :=
      ENNReal.ofReal (n : ℝ)⁻¹ •
        ∑ j ∈ (Finset.range n).filter (fun j ↦ Y i ω ≤ Y j ω), Measure.dirac (X j ω)
    cumulantDomain μ = Set.univ := by
  intro μ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  obtain ⟨_, hexp, _⟩ := coxRiskMeasure_expLaplace X Y n (Y i ω) ω
  have hne : μ ≠ 0 := by
    intro h0
    have h1 : expLaplace μ 0 =
        (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, if Y i ω ≤ Y j ω then Real.exp ⟪0, X j ω⟫_ℝ else 0 :=
      hexp 0
    rw [h0, expLaplace_zero_measure] at h1
    have hpos := mul_pos (inv_pos.mpr hn_pos) (coxRiskSum_pos_of_lt X Y hi 0 ω)
    linarith
  let M : ℝ := ∑ j ∈ Finset.range n, ‖X j ω‖
  have hbdd : ∀ᵐ x ∂μ, ‖x‖ ≤ M := by
    rw [ae_iff]
    change (ENNReal.ofReal (n : ℝ)⁻¹ •
      ∑ j ∈ (Finset.range n).filter (fun j ↦ Y i ω ≤ Y j ω), Measure.dirac (X j ω))
      {x : EuclideanSpace ℝ (Fin D) | ¬‖x‖ ≤ M} = 0
    rw [smul_apply, finset_sum_measure_apply, smul_eq_mul, Finset.sum_eq_zero]
    · simp
    · intro j hj
      have hjr : j ∈ Finset.range n := (Finset.mem_filter.mp hj).1
      have hmeas : MeasurableSet {x : EuclideanSpace ℝ (Fin D) | ¬‖x‖ ≤ M} :=
        (measurableSet_le continuous_norm.measurable measurable_const).compl
      rw [Measure.dirac_apply' _ hmeas]
      have hle : ‖X j ω‖ ≤ M := Finset.single_le_sum (fun k _ ↦ norm_nonneg (X k ω)) hjr
      simp [hle]
  exact cumulantDomain_eq_univ_of_ae_norm_le hne hbdd

/-- Algebraic identity for the normalized Cox loss: for $n \ge 1$ and arbitrary $Z_i(\omega) \in
\mathbb{R}$, `coxNormalizedLoss` coincides with
$-n^{-1} \log \mathcal{L}_n^{\mathrm{Cox}}(\theta) - n^{-1} (\sum_{i < n} Z_i(\omega)) \log n$. -/
theorem coxNormalizedLoss_eq_neg_inv_mul_log_coxPartialLikelihood {D : ℕ} {Ω : Type*}
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin D)) (Y Z : ℕ → Ω → ℝ) {n : ℕ} (hn : 1 ≤ n)
    (θ : EuclideanSpace ℝ (Fin D)) (ω : Ω) :
    coxNormalizedLoss X Y Z n θ ω =
      -(n : ℝ)⁻¹ * Real.log (coxPartialLikelihood (fun i : Fin n ↦ X i ω)
          (fun i : Fin n ↦ Y i ω) (fun i : Fin n ↦ Z i ω) θ) -
        (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, Z i ω) * Real.log n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hden_eq : ∀ i : Fin n,
      (∑ j : Fin n, if Y i ω ≤ Y j ω then Real.exp ⟪θ, X j ω⟫_ℝ else 0) =
        ∑ j ∈ Finset.range n, if Y i ω ≤ Y j ω then Real.exp ⟪θ, X j ω⟫_ℝ else 0 := fun i ↦
    Fin.sum_univ_eq_sum_range (fun j ↦ if Y i ω ≤ Y j ω then Real.exp ⟪θ, X j ω⟫_ℝ else 0) n
  have hden_pos : ∀ i : Fin n,
      0 < ∑ j : Fin n, if Y i ω ≤ Y j ω then Real.exp ⟪θ, X j ω⟫_ℝ else 0 := fun i ↦ by
    rw [hden_eq i]
    exact coxRiskSum_pos_of_lt X Y i.isLt θ ω
  have hfac_pos : ∀ i : Fin n,
      0 < (Real.exp ⟪θ, X i ω⟫_ℝ /
        ∑ j : Fin n, if Y i ω ≤ Y j ω then Real.exp ⟪θ, X j ω⟫_ℝ else 0) ^ (Z i ω) :=
    fun i ↦ Real.rpow_pos_of_pos (div_pos (Real.exp_pos _) (hden_pos i)) _
  rw [coxPartialLikelihood_apply, Real.log_prod fun i _ ↦ (hfac_pos i).ne']
  have hterm : ∀ i : Fin n,
      Real.log ((Real.exp ⟪θ, X i ω⟫_ℝ /
        ∑ j : Fin n, if Y i ω ≤ Y j ω then Real.exp ⟪θ, X j ω⟫_ℝ else 0) ^ (Z i ω)) =
      Z i ω * (⟪θ, X i ω⟫_ℝ -
        Real.log (∑ j ∈ Finset.range n, if Y i ω ≤ Y j ω then Real.exp ⟪θ, X j ω⟫_ℝ else 0)) :=
    fun i ↦ by
      rw [Real.log_rpow (div_pos (Real.exp_pos _) (hden_pos i)),
        Real.log_div (Real.exp_pos _).ne' (hden_pos i).ne', Real.log_exp, hden_eq i]
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ Z i ω * (⟪θ, X i ω⟫_ℝ -
    Real.log (∑ j ∈ Finset.range n, if Y i ω ≤ Y j ω then Real.exp ⟪θ, X j ω⟫_ℝ else 0))) n]
  rw [coxNormalizedLoss_apply, inner_smul_right, inner_sum]
  have hH : ∀ i ∈ Finset.range n,
      coxEmpiricalLogRisk X Y n (Y i ω) θ ω =
        -Real.log n + Real.log (∑ j ∈ Finset.range n,
          if Y i ω ≤ Y j ω then Real.exp ⟪θ, X j ω⟫_ℝ else 0) := fun i hi ↦ by
    rw [coxEmpiricalLogRisk_apply,
      Real.log_mul (inv_pos.mpr hn_pos).ne'
        (coxRiskSum_pos_of_lt X Y (Finset.mem_range.mp hi) θ ω).ne', Real.log_inv]
  rw [Finset.sum_congr rfl fun i hi ↦ by rw [hH i hi]]
  simp_rw [inner_smul_right, mul_sub, add_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  have hcomm : (∑ x ∈ Finset.range n,
      Real.log (∑ j ∈ Finset.range n,
        if Y x ω ≤ Y j ω then Real.exp ⟪θ, X j ω⟫_ℝ else 0) * Z x ω) =
    ∑ x ∈ Finset.range n,
      Z x ω * Real.log (∑ j ∈ Finset.range n,
        if Y x ω ≤ Y j ω then Real.exp ⟪θ, X j ω⟫_ℝ else 0) :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hcomm]
  ring

/-- The normalized empirical Cox loss $\theta \mapsto f_n(\theta)$ is smooth (real analytic) on
$\mathbb{R}^D$. -/
theorem contDiff_coxNormalizedLoss {D : ℕ} {Ω : Type*} (X : ℕ → Ω → EuclideanSpace ℝ (Fin D))
    (Y Z : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (fun θ ↦ coxNormalizedLoss X Y Z n θ ω) := by
  have hH : ∀ i ∈ Finset.range n,
      ContDiff ℝ (⊤ : WithTop ℕ∞) (fun θ ↦ coxEmpiricalLogRisk X Y n (Y i ω) θ ω) := fun i hi ↦ by
    obtain ⟨_, _, hlog⟩ := coxRiskMeasure_expLaplace X Y n (Y i ω) ω
    have hdom := coxRiskMeasure_cumulantDomain_univ X Y (Finset.mem_range.mp hi) ω
    have hcd := contDiffOn_mvCgf_interior (k := (⊤ : WithTop ℕ∞))
      (ENNReal.ofReal (n : ℝ)⁻¹ •
        ∑ j ∈ (Finset.range n).filter (fun j ↦ Y i ω ≤ Y j ω), Measure.dirac (X j ω))
    rw [hdom, interior_univ, contDiffOn_univ] at hcd
    have heq : (fun θ ↦ coxEmpiricalLogRisk X Y n (Y i ω) θ ω) =
        mvCgf (ENNReal.ofReal (n : ℝ)⁻¹ •
          ∑ j ∈ (Finset.range n).filter (fun j ↦ Y i ω ≤ Y j ω), Measure.dirac (X j ω)) :=
      funext fun θ ↦ (hlog θ).symm
    rwa [heq]
  have h1 : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun θ ↦ (n : ℝ)⁻¹ *
      ∑ i ∈ Finset.range n, coxEmpiricalLogRisk X Y n (Y i ω) θ ω * Z i ω) :=
    contDiff_const.mul (ContDiff.sum fun i hi ↦ (hH i hi).mul contDiff_const)
  let w : EuclideanSpace ℝ (Fin D) := (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Z i ω • X i ω
  have h2 : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun θ ↦ ⟪θ, w⟫_ℝ) := by
    have heq : (fun θ ↦ ⟪θ, w⟫_ℝ) = ⇑(innerSL ℝ w) := funext fun θ ↦ real_inner_comm w θ
    rw [heq]
    exact (innerSL ℝ w).contDiff
  have htot := h1.sub h2
  have hfun : (fun θ ↦ coxNormalizedLoss X Y Z n θ ω) =
      (fun θ ↦ (n : ℝ)⁻¹ *
        ∑ i ∈ Finset.range n, coxEmpiricalLogRisk X Y n (Y i ω) θ ω * Z i ω - ⟪θ, w⟫_ℝ) :=
    funext fun θ ↦ coxNormalizedLoss_apply X Y Z n θ ω
  rwa [hfun]

/-- For nonnegative event indicators $Z_i(\omega) \ge 0$, the normalized empirical Cox loss
$\theta \mapsto f_n(\theta)$ is globally convex on $\mathbb{R}^D$. -/
theorem convexOn_coxNormalizedLoss {D : ℕ} {Ω : Type*} (X : ℕ → Ω → EuclideanSpace ℝ (Fin D))
    (Y Z : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) (hZ : ∀ i < n, 0 ≤ Z i ω) :
    ConvexOn ℝ Set.univ (fun θ ↦ coxNormalizedLoss X Y Z n θ ω) := by
  have hH : ∀ i ∈ Finset.range n,
      ConvexOn ℝ Set.univ (fun θ ↦ coxEmpiricalLogRisk X Y n (Y i ω) θ ω * Z i ω) := fun i hi ↦ by
    obtain ⟨_, _, hlog⟩ := coxRiskMeasure_expLaplace X Y n (Y i ω) ω
    have hdom := coxRiskMeasure_cumulantDomain_univ X Y (Finset.mem_range.mp hi) ω
    have hcvx := convexOn_mvCgf
      (ENNReal.ofReal (n : ℝ)⁻¹ •
        ∑ j ∈ (Finset.range n).filter (fun j ↦ Y i ω ≤ Y j ω), Measure.dirac (X j ω))
    rw [hdom] at hcvx
    have heq : (fun θ ↦ coxEmpiricalLogRisk X Y n (Y i ω) θ ω) =
        mvCgf (ENNReal.ofReal (n : ℝ)⁻¹ •
          ∑ j ∈ (Finset.range n).filter (fun j ↦ Y i ω ≤ Y j ω), Measure.dirac (X j ω)) :=
      funext fun θ ↦ (hlog θ).symm
    have hcvx' : ConvexOn ℝ Set.univ (fun θ ↦ coxEmpiricalLogRisk X Y n (Y i ω) θ ω) := by
      rwa [heq]
    have hsmul := hcvx'.smul (hZ i (Finset.mem_range.mp hi))
    have hmul : (fun θ ↦ coxEmpiricalLogRisk X Y n (Y i ω) θ ω * Z i ω) =
        Z i ω • (fun θ ↦ coxEmpiricalLogRisk X Y n (Y i ω) θ ω) := by
      ext θ; simp [smul_eq_mul, mul_comm]
    rwa [hmul]
  have hsum_fn : ConvexOn ℝ Set.univ
      (∑ i ∈ Finset.range n, fun θ ↦ coxEmpiricalLogRisk X Y n (Y i ω) θ ω * Z i ω) :=
    Finset.sum_induction _ (fun g ↦ ConvexOn ℝ Set.univ g)
      (fun _ _ ha hb ↦ ha.add hb) (convexOn_const 0 convex_univ) hH
  have hsum : ConvexOn ℝ Set.univ (fun θ ↦ (n : ℝ)⁻¹ *
      ∑ i ∈ Finset.range n, coxEmpiricalLogRisk X Y n (Y i ω) θ ω * Z i ω) := by
    have h := hsum_fn.smul (inv_nonneg.mpr (Nat.cast_nonneg n))
    have heq : (fun θ ↦ (n : ℝ)⁻¹ *
        ∑ i ∈ Finset.range n, coxEmpiricalLogRisk X Y n (Y i ω) θ ω * Z i ω) =
        (n : ℝ)⁻¹ •
          ∑ i ∈ Finset.range n, fun θ ↦ coxEmpiricalLogRisk X Y n (Y i ω) θ ω * Z i ω := by
      ext θ; simp [smul_eq_mul]
    rwa [heq]
  have hlin : ConvexOn ℝ Set.univ
      (fun θ ↦ -⟪θ, (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Z i ω • X i ω⟫_ℝ) := by
    refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ le_of_eq ?_⟩
    simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, smul_eq_mul]; ring
  have htot := hsum.add hlin
  have hfun : (fun θ ↦ coxNormalizedLoss X Y Z n θ ω) =
      (fun θ ↦ (n : ℝ)⁻¹ *
        ∑ i ∈ Finset.range n, coxEmpiricalLogRisk X Y n (Y i ω) θ ω * Z i ω) +
      (fun θ ↦ -⟪θ, (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Z i ω • X i ω⟫_ℝ) := by
    ext θ; simp [coxNormalizedLoss_apply, sub_eq_add_neg]
  rwa [hfun]

/-- Uniform third coordinate derivative bound for the empirical Cox loss: when $n \ge 1$,
$0 \le Z_i(\omega) \le 1$, and $\|X_i(\omega)\| \le m$ ($0 \le m$) for all $i < n$, every third
partial derivative of $\theta \mapsto f_n(\theta)$ satisfies $|\partial_{j,k,l} f_n(\theta)| \le
8 m^3$. -/
theorem abs_coordinateDeriv_three_coxNormalizedLoss_le {D : ℕ} {Ω : Type*}
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin D)) (Y Z : ℕ → Ω → ℝ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω)
    {m : ℝ} (hm : 0 ≤ m) (hX : ∀ i < n, ‖X i ω‖ ≤ m)
    (hZ : ∀ i < n, 0 ≤ Z i ω ∧ Z i ω ≤ 1) (j k l : Fin D)
    (θ : EuclideanSpace ℝ (Fin D)) :
    |TauCeti.coordinateDeriv [j, k, l] (fun θ' ↦ coxNormalizedLoss X Y Z n θ' ω) θ| ≤
      8 * m ^ 3 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hH_smooth : ∀ i ∈ Finset.range n,
      ContDiff ℝ 3 (fun θ' ↦ coxEmpiricalLogRisk X Y n (Y i ω) θ' ω * Z i ω) := fun i hi ↦ by
    obtain ⟨_, _, hlog⟩ := coxRiskMeasure_expLaplace X Y n (Y i ω) ω
    have hdom := coxRiskMeasure_cumulantDomain_univ X Y (Finset.mem_range.mp hi) ω
    have hcd := contDiffOn_mvCgf_interior (k := 3)
      (ENNReal.ofReal (n : ℝ)⁻¹ •
        ∑ r ∈ (Finset.range n).filter (fun r ↦ Y i ω ≤ Y r ω), Measure.dirac (X r ω))
    rw [hdom, interior_univ, contDiffOn_univ] at hcd
    have heq : (fun η ↦ coxEmpiricalLogRisk X Y n (Y i ω) η ω) =
        mvCgf (ENNReal.ofReal (n : ℝ)⁻¹ •
          ∑ r ∈ (Finset.range n).filter (fun r ↦ Y i ω ≤ Y r ω), Measure.dirac (X r ω)) :=
      funext fun η ↦ (hlog η).symm
    exact (heq ▸ hcd).mul contDiff_const
  let v : EuclideanSpace ℝ (Fin D) := (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Z i ω • X i ω
  have hlin_eq : (fun θ' ↦ -⟪θ', v⟫_ℝ) = -⇑(innerSL ℝ v) := by
    ext θ'; simp [real_inner_comm]
  have hlin_zero : TauCeti.coordinateDeriv [j, k, l] (fun θ' ↦ -⟪θ', v⟫_ℝ) θ = 0 := by
    have hf1 : TauCeti.coordinateDeriv [l] (fun θ' ↦ -⟪θ', v⟫_ℝ) =
        fun _ ↦ -⟪v, EuclideanSpace.single l (1 : ℝ)⟫_ℝ := by
      ext η
      rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil, hlin_eq,
        (innerSL ℝ v).hasFDerivAt.neg.fderiv]
      simp
    have hf2 : TauCeti.coordinateDeriv [k, l] (fun θ' ↦ -⟪θ', v⟫_ℝ) = fun _ ↦ 0 := by
      ext η
      rw [TauCeti.coordinateDeriv_cons, hf1, fderiv_const_apply]
      rfl
    rw [TauCeti.coordinateDeriv_cons, hf2, fderiv_const_apply]
    rfl
  let gSum : EuclideanSpace ℝ (Fin D) → ℝ :=
    ∑ i ∈ Finset.range n, fun θ' ↦ coxEmpiricalLogRisk X Y n (Y i ω) θ' ω * Z i ω
  have hfun_eq : (fun θ' ↦ coxNormalizedLoss X Y Z n θ' ω) =
      (n : ℝ)⁻¹ • gSum + (fun θ' ↦ -⟪θ', v⟫_ℝ) := by
    ext θ'; simp [coxNormalizedLoss_apply, gSum, v, sub_eq_add_neg, smul_eq_mul]
  have hsum_cd : ContDiff ℝ 3 ((n : ℝ)⁻¹ • gSum) := by
    have hg_eq : gSum = fun y ↦
        ∑ i ∈ Finset.range n, coxEmpiricalLogRisk X Y n (Y i ω) y ω * Z i ω := by
      ext y; simp [gSum]
    have hsm : ((n : ℝ)⁻¹ • gSum) = fun y ↦
        (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, coxEmpiricalLogRisk X Y n (Y i ω) y ω * Z i ω := by
      ext y; simp [hg_eq]
    rw [hsm]
    exact (ContDiff.sum hH_smooth).const_smul (n : ℝ)⁻¹
  have hlin_cd : ContDiff ℝ 3 (fun θ' ↦ -⟪θ', v⟫_ℝ) := by
    rw [hlin_eq]; exact (innerSL ℝ v).contDiff.neg
  rw [hfun_eq, TauCeti.coordinateDeriv_add [j, k, l] hsum_cd hlin_cd, Pi.add_apply, hlin_zero,
    add_zero, TauCeti.coordinateDeriv_const_smul, Pi.smul_apply, smul_eq_mul,
    TauCeti.coordinateDeriv_sum [j, k, l] hH_smooth, Finset.sum_apply, abs_mul,
    abs_of_pos (inv_pos.mpr hn_pos)]
  have hterm : ∀ i ∈ Finset.range n,
      |TauCeti.coordinateDeriv [j, k, l]
        (fun θ' ↦ coxEmpiricalLogRisk X Y n (Y i ω) θ' ω * Z i ω) θ| ≤ 8 * m ^ 3 := fun i hi ↦ by
    have hmul_eq : (fun θ' ↦ coxEmpiricalLogRisk X Y n (Y i ω) θ' ω * Z i ω) =
        Z i ω • (fun θ' ↦ coxEmpiricalLogRisk X Y n (Y i ω) θ' ω) := by
      ext θ'; simp [smul_eq_mul, mul_comm]
    rw [hmul_eq, TauCeti.coordinateDeriv_const_smul, Pi.smul_apply, smul_eq_mul, abs_mul,
      abs_of_nonneg (hZ i (Finset.mem_range.mp hi)).1]
    obtain ⟨_, _, hlog⟩ := coxRiskMeasure_expLaplace X Y n (Y i ω) ω
    let μ : Measure (EuclideanSpace ℝ (Fin D)) :=
      ENNReal.ofReal (n : ℝ)⁻¹ •
        ∑ r ∈ (Finset.range n).filter (fun r ↦ Y i ω ≤ Y r ω), Measure.dirac (X r ω)
    have hdom : cumulantDomain μ = Set.univ :=
      coxRiskMeasure_cumulantDomain_univ X Y (Finset.mem_range.mp hi) ω
    have hθ_int : θ ∈ interior (cumulantDomain μ) := by rw [hdom, interior_univ]; trivial
    have hbdd_coord : ∀ᵐ x ∂μ, ∀ r : Fin D, |x r| ≤ m := by
      rw [ae_iff]
      change (ENNReal.ofReal (n : ℝ)⁻¹ •
        ∑ r ∈ (Finset.range n).filter (fun r ↦ Y i ω ≤ Y r ω), Measure.dirac (X r ω))
        {x : EuclideanSpace ℝ (Fin D) | ¬∀ c : Fin D, |x c| ≤ m} = 0
      rw [smul_apply, finset_sum_measure_apply, smul_eq_mul, Finset.sum_eq_zero]
      · simp
      · intro r hr
        have hrr : r < n := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
        have hmeas : MeasurableSet {x : EuclideanSpace ℝ (Fin D) | ¬∀ c : Fin D, |x c| ≤ m} := by
          convert (MeasurableSet.iInter fun c : Fin D ↦
            measurableSet_le
              (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) c).continuous).measurable
              (measurable_const (a := m))).compl using 1
          ext x; simp
        rw [Measure.dirac_apply' _ hmeas]
        have hok : ∀ c : Fin D, |X r ω c| ≤ m := fun c ↦
          (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (X r ω) c).trans (hX r hrr)
        simp [hok]
    have hbound := abs_coordinateDeriv_three_mvCgf_le hθ_int hm hbdd_coord j k l
    have hlog_eq : (fun θ' ↦ coxEmpiricalLogRisk X Y n (Y i ω) θ' ω) = mvCgf μ := by
      ext θ'; exact (hlog θ').symm
    rw [hlog_eq]
    calc Z i ω * |TauCeti.coordinateDeriv [j, k, l] (mvCgf μ) θ|
        ≤ 1 * (8 * m ^ 3) :=
          mul_le_mul (hZ i (Finset.mem_range.mp hi)).2 hbound (abs_nonneg _) zero_le_one
      _ = 8 * m ^ 3 := one_mul _
  calc (n : ℝ)⁻¹ * |∑ i ∈ Finset.range n,
          TauCeti.coordinateDeriv [j, k, l]
            (fun θ' ↦ coxEmpiricalLogRisk X Y n (Y i ω) θ' ω * Z i ω) θ|
      ≤ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          |TauCeti.coordinateDeriv [j, k, l]
            (fun θ' ↦ coxEmpiricalLogRisk X Y n (Y i ω) θ' ω * Z i ω) θ| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hn_pos.le)
    _ ≤ (n : ℝ)⁻¹ * ∑ _i ∈ Finset.range n, (8 * m ^ 3) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (inv_nonneg.mpr hn_pos.le)
    _ = 8 * m ^ 3 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, inv_mul_cancel_left₀ hn_pos.ne']

end CoxDefs

end Papers.arxiv_1907_09611

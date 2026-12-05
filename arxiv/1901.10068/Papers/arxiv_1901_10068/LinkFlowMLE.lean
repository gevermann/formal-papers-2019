module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Ma, Zhen Qian, "Statistical inference
   of probabilistic origin-destination demand using day-to-day traffic data", arXiv:1901.10068
   (v1), https://arxiv.org/abs/1901.10068, DOI: https://doi.org/10.1016/j.trc.2017.12.015.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1901_10068.NetworkModel
public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import PaperLib.InformationTheory.Renyi.MultivariateGaussian
public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
public import PaperLib.Statistics.SampleCovariance.Basic
public import TauCeti.Analysis.Matrix.SampleSecondMoment
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Probability.Distributions.Gaussian.Sum
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# IGLS Convergence Discrepancies, Sample Covariance, and Observed Link-Flow Mean MLE

Formalizes the IGLS stopping criteria, empirical link-flow covariance, goodness-of-fit and demand
accuracy metrics, and observed link-flow mean MLE (Propositions 3 and 4) from Sections 3.5,
3.6.1, 3.7.1, 4.1, 6, and Appendix A of Ma and Qian (`arXiv:1901.10068v1`).

## Main declarations

* `Papers.arxiv_1901_10068.iglsHellingerDiscrepancy`,
  `Papers.arxiv_1901_10068.iglsKLDiscrepancy`,
  `Papers.arxiv_1901_10068.IsIGLSConverged`: multivariate Gaussian Hellinger and KL
  discrepancies and IGLS stopping criterion (Definition 2, Eqs. (13)–(14), `SODE.tex:388-402`).
* `Papers.arxiv_1901_10068.empiricalLinkCov`,
  `Papers.arxiv_1901_10068.goodnessOfFitHellinger`,
  `Papers.arxiv_1901_10068.goodnessOfFitKL`, `Papers.arxiv_1901_10068.prmse`,
  `Papers.arxiv_1901_10068.demandKLDistance`: empirical covariance, Bessel bridge,
  goodness-of-fit indicators, PRMSE, and O-D KL distance (`SODE.tex:604, 682-684, 803-807`).
* `Papers.arxiv_1901_10068.linkFlowLikelihood`,
  `Papers.arxiv_1901_10068.linkFlowLogLikelihood`,
  `Papers.arxiv_1901_10068.linkFlowNegLogLik`, `Papers.arxiv_1901_10068.linkFlow_isQPKKT`,
  `Papers.arxiv_1901_10068.linkFlow_isQPPrimalOpt`,
  `Papers.arxiv_1901_10068.linkFlow_mle_unique`: link-flow likelihood, QP reformulation, KKT
  optimality, and unique sample-mean MLE (Eqs. (15)–(16), Proposition 3, Eq. (38),
  `SODE.tex:417-444, 1098-1147`).
* `Papers.arxiv_1901_10068.linkFlowSampleMean_hasLaw`,
  `Papers.arxiv_1901_10068.linkFlowSampleMean_finiteMean_hasLaw`: Gaussian law of the sample
  mean estimator (Proposition 4, `SODE.tex:447-452`).

## Source correspondence

* `SODE.tex:388-402` (Definition 2, Eqs. (13)–(14)): `iglsHellingerDiscrepancy`,
  `iglsKLDiscrepancy`, `IsIGLSConverged`.
* `SODE.tex:417-444, 1098-1147` (Eqs. (15)–(16), Proposition 3, Eq. (38)): `linkFlowLikelihood`,
  `linkFlowLogLikelihood`, `linkFlowNegLogLik`, `linkFlowNegLogLik_eq_qpObj_add`,
  `linkFlow_isQPKKT`, `linkFlow_isQPPrimalOpt`, `linkFlow_mle_unique`.
* `SODE.tex:447-452` (Proposition 4): `linkFlowSampleMean_hasLaw`,
  `linkFlowSampleMean_finiteMean_hasLaw`.
* `SODE.tex:604` (Section 3.7.1): `empiricalLinkCov`, `smul_empiricalLinkCov_eq_besselSampleCov`.
* `SODE.tex:682-684` (Section 4.1): `goodnessOfFitHellinger`, `goodnessOfFitKL`.
* `SODE.tex:803-807` (Section 6): `prmse`, `demandKLDistance`.

## Formalization notes

* `SODE.tex:437-443, 1138-1147` (Proposition 3, Appendix A): states $\hat{x}^o = \frac{1}{n}
  \mathsf{x}_i^o$ omitting $\sum_{i=1}^n$ and restricts $\mathsf{x}_i^o \succ 0$ (`1146`);
  repaired using `TauCeti.finiteMean` under nonnegativity $\mathsf{x}_i^o \ge 0$ in
  `linkFlow_isQPKKT` and `linkFlow_mle_unique`.
* `SODE.tex:1125, 1141`: misplaces transposes in $\Sigma_x = \Delta^T \Sigma_{f|q} \Delta +
  \Delta P \Sigma_q \Delta^T P^T + \Sigma_e$ and writes scalar $-\sum_{a=1}^{|A^o|} \lambda_a$
  in the vector KKT stationarity equation; repaired via `observedLinkFlowCov_posDef` and
  `linkFlow_isQPKKT`.
-/

public section

open InformationTheory Matrix MeasureTheory Optimization ProbabilityTheory Real Set
open TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_1901_10068

/-! ### 1. Multivariate Gaussian identifiability and IGLS stopping criteria -/

section IGLSDiscrepancy

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Two multivariate Gaussian laws with PSD covariances agree iff means and covariances match. -/
theorem multivariateGaussian_eq_iff {μ₁ μ₂ : EuclideanSpace ℝ ι} {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) :
    multivariateGaussian μ₁ S₁ = multivariateGaussian μ₂ S₂ ↔ μ₁ = μ₂ ∧ S₁ = S₂ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hmean : μ₁ = μ₂ := by
      calc μ₁ = ∫ x, x ∂multivariateGaussian μ₁ S₁ := integral_id_multivariateGaussian.symm
        _ = ∫ x, x ∂multivariateGaussian μ₂ S₂ := by rw [h]
        _ = μ₂ := integral_id_multivariateGaussian
    have hcov : S₁ = S₂ := by
      rw [← covMatrix_multivariateGaussian μ₁ hS₁, h, covMatrix_multivariateGaussian μ₂ hS₂]
    exact ⟨hmean, hcov⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- Normalized squared Hellinger discrepancy $D_H$ between two multivariate Gaussians
(`SODE.tex:398`). -/
noncomputable def iglsHellingerDiscrepancy (μ₁ : EuclideanSpace ℝ ι) (S₁ : Matrix ι ι ℝ)
    (μ₂ : EuclideanSpace ℝ ι) (S₂ : Matrix ι ι ℝ) : ℝ :=
  (ehellingerSq (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂)).toReal

/-- Definitional unfolding of `iglsHellingerDiscrepancy`. -/
theorem iglsHellingerDiscrepancy_def (μ₁ : EuclideanSpace ℝ ι) (S₁ : Matrix ι ι ℝ)
    (μ₂ : EuclideanSpace ℝ ι) (S₂ : Matrix ι ι ℝ) :
    iglsHellingerDiscrepancy μ₁ S₁ μ₂ S₂ =
      (ehellingerSq (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂)).toReal := (rfl)

/-- Identity $D_H = 1 - \mathrm{Aff}(\mathcal{N}(\mu_1, \Sigma_1),
\mathcal{N}(\mu_2, \Sigma_2))$ (`SODE.tex:398`). -/
theorem iglsHellingerDiscrepancy_eq_one_sub_hellingerAffinity
    (μ₁ : EuclideanSpace ℝ ι) (S₁ : Matrix ι ι ℝ)
    (μ₂ : EuclideanSpace ℝ ι) (S₂ : Matrix ι ι ℝ) :
    iglsHellingerDiscrepancy μ₁ S₁ μ₂ S₂ =
      1 - hellingerAffinity (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂) := by
  have hsum : ehellingerSq (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂) +
      ehellingerAffinity (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂) = 1 :=
    ehellingerSq_add_ehellingerAffinity
  have hne₁ : ehellingerSq (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (le_trans le_self_add hsum.le)
  have hne₂ :
      ehellingerAffinity (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (le_trans le_add_self hsum.le)
  have hreal : (ehellingerSq (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂)).toReal +
      (ehellingerAffinity (multivariateGaussian μ₁ S₁)
        (multivariateGaussian μ₂ S₂)).toReal = 1 := by
    rw [← ENNReal.toReal_add hne₁ hne₂, hsum, ENNReal.toReal_one]
  have haff :
      (ehellingerAffinity (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂)).toReal =
        hellingerAffinity (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂) := by
    rw [ehellingerAffinity_eq_ofReal_hellingerAffinity,
      ENNReal.toReal_ofReal (hellingerAffinity_nonneg _ _)]
  rw [iglsHellingerDiscrepancy_def]; linarith

/-- Closed-form Hellinger discrepancy between nondegenerate Gaussians (`SODE.tex:398`). -/
theorem iglsHellingerDiscrepancy_eq (μ₁ μ₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    iglsHellingerDiscrepancy μ₁ S₁ μ₂ S₂ =
      1 - (S₁.det ^ (4⁻¹ : ℝ) * S₂.det ^ (4⁻¹ : ℝ) /
        Real.sqrt ((2⁻¹ : ℝ) • (S₁ + S₂)).det) *
        Real.exp (-8⁻¹ * ⟪μ₂ - μ₁, ((2⁻¹ : ℝ) • (S₁ + S₂))⁻¹.toEuclideanLin (μ₂ - μ₁)⟫) := by
  rw [iglsHellingerDiscrepancy_eq_one_sub_hellingerAffinity,
    PaperLib.InformationTheory.hellingerAffinity_multivariateGaussian μ₁ μ₂ hS₁ hS₂]

/-- Nonnegativity of `iglsHellingerDiscrepancy`. -/
theorem iglsHellingerDiscrepancy_nonneg (μ₁ : EuclideanSpace ℝ ι) (S₁ : Matrix ι ι ℝ)
    (μ₂ : EuclideanSpace ℝ ι) (S₂ : Matrix ι ι ℝ) :
    0 ≤ iglsHellingerDiscrepancy μ₁ S₁ μ₂ S₂ := by
  rw [iglsHellingerDiscrepancy_def]; exact ENNReal.toReal_nonneg

/-- Upper bound `iglsHellingerDiscrepancy ≤ 1`. -/
theorem iglsHellingerDiscrepancy_le_one (μ₁ : EuclideanSpace ℝ ι) (S₁ : Matrix ι ι ℝ)
    (μ₂ : EuclideanSpace ℝ ι) (S₂ : Matrix ι ι ℝ) :
    iglsHellingerDiscrepancy μ₁ S₁ μ₂ S₂ ≤ 1 := by
  rw [iglsHellingerDiscrepancy_eq_one_sub_hellingerAffinity]
  linarith [hellingerAffinity_nonneg (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂)]

/-- Symmetry of `iglsHellingerDiscrepancy`. -/
theorem iglsHellingerDiscrepancy_comm (μ₁ : EuclideanSpace ℝ ι) (S₁ : Matrix ι ι ℝ)
    (μ₂ : EuclideanSpace ℝ ι) (S₂ : Matrix ι ι ℝ) :
    iglsHellingerDiscrepancy μ₁ S₁ μ₂ S₂ = iglsHellingerDiscrepancy μ₂ S₂ μ₁ S₁ := by
  rw [iglsHellingerDiscrepancy_def, iglsHellingerDiscrepancy_def, ehellingerSq_comm]

/-- Self-discrepancy vanishes for `iglsHellingerDiscrepancy`. -/
@[simp] theorem iglsHellingerDiscrepancy_self (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    iglsHellingerDiscrepancy μ S μ S = 0 := by
  rw [iglsHellingerDiscrepancy_def, ehellingerSq_self, ENNReal.toReal_zero]

/-- For PSD covariances, `iglsHellingerDiscrepancy` vanishes iff parameters agree. -/
theorem iglsHellingerDiscrepancy_eq_zero_iff (μ₁ μ₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) :
    iglsHellingerDiscrepancy μ₁ S₁ μ₂ S₂ = 0 ↔ μ₁ = μ₂ ∧ S₁ = S₂ := by
  have hsum : ehellingerSq (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂) +
      ehellingerAffinity (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂) = 1 :=
    ehellingerSq_add_ehellingerAffinity
  have hne : ehellingerSq (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (le_trans le_self_add hsum.le)
  rw [iglsHellingerDiscrepancy_def, ENNReal.toReal_eq_zero_iff, or_iff_left hne,
    ehellingerSq_eq_zero_iff, multivariateGaussian_eq_iff hS₁ hS₂]

/-- Kullback–Leibler discrepancy $D_{KL}$ between two multivariate Gaussians (`SODE.tex:400`). -/
noncomputable def iglsKLDiscrepancy (μ₁ : EuclideanSpace ℝ ι) (S₁ : Matrix ι ι ℝ)
    (μ₂ : EuclideanSpace ℝ ι) (S₂ : Matrix ι ι ℝ) : ℝ :=
  (klDiv (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂)).toReal

/-- Definitional unfolding of `iglsKLDiscrepancy`. -/
theorem iglsKLDiscrepancy_def (μ₁ : EuclideanSpace ℝ ι) (S₁ : Matrix ι ι ℝ)
    (μ₂ : EuclideanSpace ℝ ι) (S₂ : Matrix ι ι ℝ) :
    iglsKLDiscrepancy μ₁ S₁ μ₂ S₂ =
      (klDiv (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂)).toReal := (rfl)

/-- Closed-form KL discrepancy between nondegenerate multivariate Gaussians (`SODE.tex:400`). -/
theorem iglsKLDiscrepancy_eq (μ₁ μ₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    iglsKLDiscrepancy μ₁ S₁ μ₂ S₂ =
      2⁻¹ * (Real.log (S₂.det / S₁.det) - (Fintype.card ι : ℝ) + (S₂⁻¹ * S₁).trace +
        ⟪μ₂ - μ₁, S₂⁻¹.toEuclideanLin (μ₂ - μ₁)⟫) :=
  toReal_klDiv_multivariateGaussian μ₁ μ₂ hS₁ hS₂

/-- Nonnegativity of `iglsKLDiscrepancy`. -/
theorem iglsKLDiscrepancy_nonneg (μ₁ : EuclideanSpace ℝ ι) (S₁ : Matrix ι ι ℝ)
    (μ₂ : EuclideanSpace ℝ ι) (S₂ : Matrix ι ι ℝ) :
    0 ≤ iglsKLDiscrepancy μ₁ S₁ μ₂ S₂ := by
  rw [iglsKLDiscrepancy_def]; exact ENNReal.toReal_nonneg

/-- Self-discrepancy vanishes for `iglsKLDiscrepancy`. -/
@[simp] theorem iglsKLDiscrepancy_self (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    iglsKLDiscrepancy μ S μ S = 0 := by
  rw [iglsKLDiscrepancy_def, klDiv_self, ENNReal.toReal_zero]

/-- For positive-definite covariances, `iglsKLDiscrepancy` vanishes iff parameters agree. -/
theorem iglsKLDiscrepancy_eq_zero_iff (μ₁ μ₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    iglsKLDiscrepancy μ₁ S₁ μ₂ S₂ = 0 ↔ μ₁ = μ₂ ∧ S₁ = S₂ := by
  have hne : klDiv (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂) ≠ ∞ :=
    klDiv_multivariateGaussian_ne_top hS₁ hS₂
  rw [iglsKLDiscrepancy_def, ENNReal.toReal_eq_zero_iff, or_iff_left hne, klDiv_eq_zero_iff,
    multivariateGaussian_eq_iff hS₁.posSemidef hS₂.posSemidef]

/-- IGLS stopping criterion (`SODE.tex:388-394`): termination when `D cur prev ≤ τ`. -/
def IsIGLSConverged {Θ : Type*} (D : Θ → Θ → ℝ) (cur prev : Θ) (τ : ℝ) : Prop := D cur prev ≤ τ

/-- Definitional unfolding of `IsIGLSConverged`. -/
theorem isIGLSConverged_def {Θ : Type*} (D : Θ → Θ → ℝ) (cur prev : Θ) (τ : ℝ) :
    IsIGLSConverged D cur prev τ = (D cur prev ≤ τ) := (rfl)

/-- Logical characterization of `IsIGLSConverged`. -/
@[simp] theorem isIGLSConverged_iff {Θ : Type*} (D : Θ → Θ → ℝ) (cur prev : Θ) (τ : ℝ) :
    IsIGLSConverged D cur prev τ ↔ D cur prev ≤ τ := Iff.rfl

/-- Fixed-point convergence under Hellinger and KL discrepancies for `0 ≤ τ`. -/
theorem isIGLSConverged_discrepancy_self (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) {τ : ℝ}
    (hτ : 0 ≤ τ) :
    IsIGLSConverged (fun a b : EuclideanSpace ℝ ι × Matrix ι ι ℝ ↦
        iglsHellingerDiscrepancy a.1 a.2 b.1 b.2) (μ, S) (μ, S) τ ∧
      IsIGLSConverged (fun a b : EuclideanSpace ℝ ι × Matrix ι ι ℝ ↦
        iglsKLDiscrepancy a.1 a.2 b.1 b.2) (μ, S) (μ, S) τ :=
  ⟨by simpa using hτ, by simpa using hτ⟩

end IGLSDiscrepancy

/-! ### 2. Empirical link covariance, goodness of fit, and O-D accuracy metrics -/

section SampleCovAndMetrics

variable {ObsLink ODPair : Type*}

/-- Empirical link-flow covariance $S_x^o = \frac{1}{n} \sum_{i=1}^n (\mathsf{x}_i^o -
\bar{\mathsf{x}}^o) (\mathsf{x}_i^o - \bar{\mathsf{x}}^o)^T$ (`SODE.tex:604`). -/
noncomputable def empiricalLinkCov {n : ℕ}
    (xObs : Fin n → EuclideanSpace ℝ ObsLink) : Matrix ObsLink ObsLink ℝ :=
  TauCeti.sampleSecondMoment fun i a ↦ (xObs i - TauCeti.finiteMean ℝ xObs) a

/-- Definitional unfolding of `empiricalLinkCov`. -/
theorem empiricalLinkCov_def {n : ℕ} (xObs : Fin n → EuclideanSpace ℝ ObsLink) :
    empiricalLinkCov xObs =
      TauCeti.sampleSecondMoment fun i a ↦ (xObs i - TauCeti.finiteMean ℝ xObs) a := (rfl)

/-- Entrywise evaluation of `empiricalLinkCov`. -/
@[simp] theorem empiricalLinkCov_apply {n : ℕ} (xObs : Fin n → EuclideanSpace ℝ ObsLink)
    (a b : ObsLink) :
    empiricalLinkCov xObs a b = (n : ℝ)⁻¹ * ∑ i : Fin n,
      (xObs i - TauCeti.finiteMean ℝ xObs) a * (xObs i - TauCeti.finiteMean ℝ xObs) b := by
  simp [empiricalLinkCov_def, TauCeti.sampleSecondMoment_apply,
    TauCeti.finiteMean_eq_inv_smul_sum]

/-- `empiricalLinkCov xObs` is positive semidefinite for finite observation link sets. -/
theorem empiricalLinkCov_posSemidef [Finite ObsLink] {n : ℕ}
    (xObs : Fin n → EuclideanSpace ℝ ObsLink) : (empiricalLinkCov xObs).PosSemidef :=
  TauCeti.posSemidef_sampleSecondMoment _

/-- Scaling bridge $n \, S_x^o = (n - 1) \, P_x^o$ between `empiricalLinkCov` and
`besselSampleCov` for every $n \in \mathbb{N}$ (`SODE.tex:604`). -/
theorem smul_empiricalLinkCov_eq_besselSampleCov {n : ℕ}
    (xObs : Fin n → EuclideanSpace ℝ ObsLink) :
    (n : ℝ) • empiricalLinkCov xObs = ((n : ℝ) - 1) • besselSampleCov xObs := by
  rcases le_or_gt n 1 with hn | hn
  · have hb : besselSampleCov xObs = 0 := besselSampleCov_of_card_le_one xObs (by simpa using hn)
    rw [hb, smul_zero]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
    · simp
    · ext a b
      have h0 : xObs 0 - TauCeti.finiteMean ℝ xObs = 0 := by
        simp [TauCeti.finiteMean_eq_inv_smul_sum]
      simp only [Nat.cast_one, one_smul, empiricalLinkCov_apply, Fin.sum_univ_one,
        Matrix.zero_apply]
      rw [h0]; simp
  · have hcard : 2 ≤ Fintype.card (Fin n) := by simp; omega
    rw [besselSampleCov_eq_smul_sampleSecondMoment xObs hcard, ← empiricalLinkCov_def,
      Fintype.card_fin, smul_smul]
    have hne : (n : ℝ) - 1 ≠ 0 := by
      have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      linarith
    rw [mul_div_cancel₀ _ hne]

/-- For $n \ge 2$, `besselSampleCov xObs` equals $\frac{n}{n-1} S_x^o$. -/
theorem besselSampleCov_eq_smul_empiricalLinkCov {n : ℕ} (hn : 2 ≤ n)
    (xObs : Fin n → EuclideanSpace ℝ ObsLink) :
    besselSampleCov xObs = ((n : ℝ) / ((n : ℝ) - 1)) • empiricalLinkCov xObs := by
  simpa [empiricalLinkCov_def] using
    besselSampleCov_eq_smul_sampleSecondMoment xObs (by simpa using hn)

/-- Hellinger goodness-of-fit indicator between $\mathcal{N}(\hat{x}^o, \hat{\Sigma}_x^o)$ and
$\mathcal{N}(\bar{\mathsf{x}}^o, P_x^o)$ (`SODE.tex:683`). -/
noncomputable def goodnessOfFitHellinger [Fintype ObsLink] [DecidableEq ObsLink] {n : ℕ}
    (xHat : EuclideanSpace ℝ ObsLink) (SigxHat : Matrix ObsLink ObsLink ℝ)
    (xObs : Fin n → EuclideanSpace ℝ ObsLink) : ℝ :=
  iglsHellingerDiscrepancy xHat SigxHat (TauCeti.finiteMean ℝ xObs) (besselSampleCov xObs)

/-- Definitional unfolding of `goodnessOfFitHellinger`. -/
theorem goodnessOfFitHellinger_def [Fintype ObsLink] [DecidableEq ObsLink] {n : ℕ}
    (xHat : EuclideanSpace ℝ ObsLink) (SigxHat : Matrix ObsLink ObsLink ℝ)
    (xObs : Fin n → EuclideanSpace ℝ ObsLink) :
    goodnessOfFitHellinger xHat SigxHat xObs =
      iglsHellingerDiscrepancy xHat SigxHat (TauCeti.finiteMean ℝ xObs)
        (besselSampleCov xObs) := (rfl)

/-- Nonnegativity and zero characterization of `goodnessOfFitHellinger`. -/
theorem goodnessOfFitHellinger_nonneg_and_eq_zero_iff [Fintype ObsLink] [DecidableEq ObsLink]
    {n : ℕ} (xHat : EuclideanSpace ℝ ObsLink) {SigxHat : Matrix ObsLink ObsLink ℝ}
    (hSigx : SigxHat.PosSemidef) (xObs : Fin n → EuclideanSpace ℝ ObsLink) :
    0 ≤ goodnessOfFitHellinger xHat SigxHat xObs ∧
      (goodnessOfFitHellinger xHat SigxHat xObs = 0 ↔
        xHat = TauCeti.finiteMean ℝ xObs ∧ SigxHat = besselSampleCov xObs) :=
  ⟨iglsHellingerDiscrepancy_nonneg _ _ _ _,
    iglsHellingerDiscrepancy_eq_zero_iff _ _ hSigx (posSemidef_besselSampleCov xObs)⟩

/-- KL goodness-of-fit indicator between $\mathcal{N}(\hat{x}^o, \hat{\Sigma}_x^o)$ and
$\mathcal{N}(\bar{\mathsf{x}}^o, P_x^o)$ (`SODE.tex:683`). -/
noncomputable def goodnessOfFitKL [Fintype ObsLink] [DecidableEq ObsLink] {n : ℕ}
    (xHat : EuclideanSpace ℝ ObsLink) (SigxHat : Matrix ObsLink ObsLink ℝ)
    (xObs : Fin n → EuclideanSpace ℝ ObsLink) : ℝ :=
  iglsKLDiscrepancy xHat SigxHat (TauCeti.finiteMean ℝ xObs) (besselSampleCov xObs)

/-- Definitional unfolding of `goodnessOfFitKL`. -/
theorem goodnessOfFitKL_def [Fintype ObsLink] [DecidableEq ObsLink] {n : ℕ}
    (xHat : EuclideanSpace ℝ ObsLink) (SigxHat : Matrix ObsLink ObsLink ℝ)
    (xObs : Fin n → EuclideanSpace ℝ ObsLink) :
    goodnessOfFitKL xHat SigxHat xObs =
      iglsKLDiscrepancy xHat SigxHat (TauCeti.finiteMean ℝ xObs) (besselSampleCov xObs) := (rfl)

/-- Nonnegativity and zero characterization of `goodnessOfFitKL`. -/
theorem goodnessOfFitKL_nonneg_and_eq_zero_iff [Fintype ObsLink] [DecidableEq ObsLink] {n : ℕ}
    (xHat : EuclideanSpace ℝ ObsLink) {SigxHat : Matrix ObsLink ObsLink ℝ}
    (hSigx : SigxHat.PosDef) {xObs : Fin n → EuclideanSpace ℝ ObsLink}
    (hxObs : (besselSampleCov xObs).PosDef) :
    0 ≤ goodnessOfFitKL xHat SigxHat xObs ∧
      (goodnessOfFitKL xHat SigxHat xObs = 0 ↔
        xHat = TauCeti.finiteMean ℝ xObs ∧ SigxHat = besselSampleCov xObs) :=
  ⟨iglsKLDiscrepancy_nonneg _ _ _ _, iglsKLDiscrepancy_eq_zero_iff _ _ hSigx hxObs⟩

/-- Percentage Root Mean Square Error (`PRMSE`, percentage scale, `SODE.tex:805`). -/
noncomputable def prmse [Fintype ODPair] (q qTrue : ODPair → ℝ) : ℝ :=
  100 * Real.sqrt ((∑ rs : ODPair, (q rs - qTrue rs) ^ 2) / (Fintype.card ODPair : ℝ)) *
    ((Fintype.card ODPair : ℝ) / ∑ rs : ODPair, qTrue rs)

/-- Definitional unfolding of `prmse`. -/
theorem prmse_def [Fintype ODPair] (q qTrue : ODPair → ℝ) :
    prmse q qTrue =
      100 * Real.sqrt ((∑ rs : ODPair, (q rs - qTrue rs) ^ 2) / (Fintype.card ODPair : ℝ)) *
        ((Fintype.card ODPair : ℝ) / ∑ rs : ODPair, qTrue rs) := (rfl)

/-- `prmse` vanishes when `q = qTrue`. -/
@[simp] theorem prmse_self [Fintype ODPair] (q : ODPair → ℝ) : prmse q q = 0 := by
  simp [prmse_def]

/-- `prmse` is nonnegative whenever the total true demand is nonnegative. -/
theorem prmse_nonneg [Fintype ODPair] {q qTrue : ODPair → ℝ}
    (hq : 0 ≤ ∑ rs : ODPair, qTrue rs) : 0 ≤ prmse q qTrue := by rw [prmse_def]; positivity

/-- For nonempty O-D pairs with positive total true demand, `prmse q qTrue = 0 ↔ q = qTrue`. -/
theorem prmse_eq_zero_iff [Fintype ODPair] [Nonempty ODPair] {q qTrue : ODPair → ℝ}
    (hq : 0 < ∑ rs : ODPair, qTrue rs) : prmse q qTrue = 0 ↔ q = qTrue := by
  have hcard : (0 : ℝ) < (Fintype.card ODPair : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hfac : ((Fintype.card ODPair : ℝ) / ∑ rs : ODPair, qTrue rs) ≠ 0 := (div_pos hcard hq).ne'
  rw [prmse_def, mul_eq_zero, or_iff_left hfac, mul_eq_zero, or_iff_right (by norm_num),
    Real.sqrt_eq_zero (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hcard.le),
    div_eq_zero_iff, or_iff_left hcard.ne',
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, true_implies, sq_eq_zero_iff, sub_eq_zero, funext_iff]

/-- Kullback–Leibler distance between estimated and true O-D demand (`SODE.tex:806`). -/
noncomputable def demandKLDistance [Fintype ODPair] [DecidableEq ODPair]
    (q : EuclideanSpace ℝ ODPair) (Sigq : Matrix ODPair ODPair ℝ)
    (qTrue : EuclideanSpace ℝ ODPair) (SigqTrue : Matrix ODPair ODPair ℝ) : ℝ :=
  iglsKLDiscrepancy q Sigq qTrue SigqTrue

/-- Definitional unfolding of `demandKLDistance`. -/
theorem demandKLDistance_def [Fintype ODPair] [DecidableEq ODPair]
    (q : EuclideanSpace ℝ ODPair) (Sigq : Matrix ODPair ODPair ℝ)
    (qTrue : EuclideanSpace ℝ ODPair) (SigqTrue : Matrix ODPair ODPair ℝ) :
    demandKLDistance q Sigq qTrue SigqTrue = iglsKLDiscrepancy q Sigq qTrue SigqTrue := (rfl)

/-- Closed-form O-D demand KL distance (`SODE.tex:806`). -/
theorem demandKLDistance_eq [Fintype ODPair] [DecidableEq ODPair]
    (q qTrue : EuclideanSpace ℝ ODPair) {Sigq SigqTrue : Matrix ODPair ODPair ℝ}
    (hSigq : Sigq.PosDef) (hSigqTrue : SigqTrue.PosDef) :
    demandKLDistance q Sigq qTrue SigqTrue =
      2⁻¹ * (Real.log (SigqTrue.det / Sigq.det) - (Fintype.card ODPair : ℝ) +
        (SigqTrue⁻¹ * Sigq).trace + ⟪qTrue - q, SigqTrue⁻¹.toEuclideanLin (qTrue - q)⟫) :=
  iglsKLDiscrepancy_eq q qTrue hSigq hSigqTrue

/-- Nonnegativity of `demandKLDistance`. -/
theorem demandKLDistance_nonneg [Fintype ODPair] [DecidableEq ODPair]
    (q : EuclideanSpace ℝ ODPair) (Sigq : Matrix ODPair ODPair ℝ)
    (qTrue : EuclideanSpace ℝ ODPair) (SigqTrue : Matrix ODPair ODPair ℝ) :
    0 ≤ demandKLDistance q Sigq qTrue SigqTrue := iglsKLDiscrepancy_nonneg _ _ _ _

/-- Self-distance vanishes for `demandKLDistance`. -/
@[simp] theorem demandKLDistance_self [Fintype ODPair] [DecidableEq ODPair]
    (q : EuclideanSpace ℝ ODPair) (Sigq : Matrix ODPair ODPair ℝ) :
    demandKLDistance q Sigq q Sigq = 0 := iglsKLDiscrepancy_self q Sigq

/-- Zero characterization of `demandKLDistance` for positive-definite covariances. -/
theorem demandKLDistance_eq_zero_iff [Fintype ODPair] [DecidableEq ODPair]
    (q qTrue : EuclideanSpace ℝ ODPair) {Sigq SigqTrue : Matrix ODPair ODPair ℝ}
    (hSigq : Sigq.PosDef) (hSigqTrue : SigqTrue.PosDef) :
    demandKLDistance q Sigq qTrue SigqTrue = 0 ↔ q = qTrue ∧ Sigq = SigqTrue :=
  iglsKLDiscrepancy_eq_zero_iff q qTrue hSigq hSigqTrue

end SampleCovAndMetrics

/-! ### 3. Observed link-flow mean MLE and quadratic program KKT proof (Proposition 3) -/

section LinkFlowMLE

variable {ObsLink : Type*} [Fintype ObsLink] [DecidableEq ObsLink]

/-- Gaussian likelihood $l(\mathsf{x}^o)$ of observed link flows (Eq. (15)). -/
noncomputable def linkFlowLikelihood {n : ℕ}
    (xObs : Fin n → EuclideanSpace ℝ ObsLink) (SigxHat : Matrix ObsLink ObsLink ℝ)
    (xo : EuclideanSpace ℝ ObsLink) : ℝ :=
  ∏ i : Fin n, multivariateGaussianPDFReal xo SigxHat (xObs i)

/-- Definitional unfolding of `linkFlowLikelihood`. -/
theorem linkFlowLikelihood_def {n : ℕ}
    (xObs : Fin n → EuclideanSpace ℝ ObsLink) (SigxHat : Matrix ObsLink ObsLink ℝ)
    (xo : EuclideanSpace ℝ ObsLink) :
    linkFlowLikelihood xObs SigxHat xo =
      ∏ i : Fin n, multivariateGaussianPDFReal xo SigxHat (xObs i) := (rfl)

/-- Strict positivity of `linkFlowLikelihood` whenever `0 < SigxHat.det`. -/
theorem linkFlowLikelihood_pos {n : ℕ}
    (xObs : Fin n → EuclideanSpace ℝ ObsLink) {SigxHat : Matrix ObsLink ObsLink ℝ}
    (hdet : 0 < SigxHat.det) (xo : EuclideanSpace ℝ ObsLink) :
    0 < linkFlowLikelihood xObs SigxHat xo := by
  rw [linkFlowLikelihood_def]
  exact Finset.prod_pos fun i _ ↦ multivariateGaussianPDFReal_pos hdet xo (xObs i)

/-- Gaussian log-likelihood $\log l(\mathsf{x}^o)$ of observed link flows. -/
noncomputable def linkFlowLogLikelihood {n : ℕ}
    (xObs : Fin n → EuclideanSpace ℝ ObsLink) (SigxHat : Matrix ObsLink ObsLink ℝ)
    (xo : EuclideanSpace ℝ ObsLink) : ℝ := Real.log (linkFlowLikelihood xObs SigxHat xo)

/-- Definitional unfolding of `linkFlowLogLikelihood`. -/
theorem linkFlowLogLikelihood_def {n : ℕ}
    (xObs : Fin n → EuclideanSpace ℝ ObsLink) (SigxHat : Matrix ObsLink ObsLink ℝ)
    (xo : EuclideanSpace ℝ ObsLink) :
    linkFlowLogLikelihood xObs SigxHat xo = Real.log (linkFlowLikelihood xObs SigxHat xo) := (rfl)

/-- Negative log-likelihood quadratic objective (Eq. (16), `SODE.tex:429`). -/
noncomputable def linkFlowNegLogLik {n : ℕ}
    (xObs : Fin n → EuclideanSpace ℝ ObsLink) (SigxHat : Matrix ObsLink ObsLink ℝ)
    (xo : EuclideanSpace ℝ ObsLink) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin n, ⟪xo - xObs i, SigxHat⁻¹.toEuclideanLin (xo - xObs i)⟫

/-- Definitional unfolding of `linkFlowNegLogLik`. -/
theorem linkFlowNegLogLik_def {n : ℕ}
    (xObs : Fin n → EuclideanSpace ℝ ObsLink) (SigxHat : Matrix ObsLink ObsLink ℝ)
    (xo : EuclideanSpace ℝ ObsLink) :
    linkFlowNegLogLik xObs SigxHat xo =
      (1 / 2 : ℝ) * ∑ i : Fin n, ⟪xo - xObs i, SigxHat⁻¹.toEuclideanLin (xo - xObs i)⟫ := (rfl)

/-- Affine correspondence between `linkFlowLogLikelihood` and `-linkFlowNegLogLik`. -/
theorem linkFlowLogLikelihood_eq_const_sub_negLogLik {n : ℕ}
    (xObs : Fin n → EuclideanSpace ℝ ObsLink) {SigxHat : Matrix ObsLink ObsLink ℝ}
    (hdet : 0 < SigxHat.det) (xo : EuclideanSpace ℝ ObsLink) :
    linkFlowLogLikelihood xObs SigxHat xo =
      (n : ℝ) * Real.log ((2 * π) ^ (-(Fintype.card ObsLink : ℝ) / 2) *
        SigxHat.det ^ (-(1 : ℝ) / 2)) - linkFlowNegLogLik xObs SigxHat xo := by
  rw [linkFlowLogLikelihood_def, linkFlowLikelihood_def,
    Real.log_prod fun i _ ↦ (multivariateGaussianPDFReal_pos hdet xo (xObs i)).ne',
    linkFlowNegLogLik_def]
  let c : ℝ := (2 * π) ^ (-(Fintype.card ObsLink : ℝ) / 2) * SigxHat.det ^ (-(1 : ℝ) / 2)
  have hc : 0 < c := by positivity
  have hterm : ∀ i : Fin n,
      Real.log (multivariateGaussianPDFReal xo SigxHat (xObs i)) =
        Real.log c - (1 / 2 : ℝ) * ⟪xo - xObs i, SigxHat⁻¹.toEuclideanLin (xo - xObs i)⟫ := by
    intro i
    rw [multivariateGaussianPDFReal_def]
    dsimp only
    rw [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp]
    have hneg : xObs i - xo = -(xo - xObs i) := by abel
    rw [hneg, map_neg, inner_neg_left, inner_neg_right, neg_neg]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    Finset.mul_sum]
  rfl

/-- Order reversal (`≤`) between `linkFlowLikelihood` and `linkFlowNegLogLik`. -/
theorem linkFlowLikelihood_le_iff_negLogLik_le {n : ℕ}
    (xObs : Fin n → EuclideanSpace ℝ ObsLink) {SigxHat : Matrix ObsLink ObsLink ℝ}
    (hdet : 0 < SigxHat.det) (xo₁ xo₂ : EuclideanSpace ℝ ObsLink) :
    linkFlowLikelihood xObs SigxHat xo₁ ≤ linkFlowLikelihood xObs SigxHat xo₂ ↔
      linkFlowNegLogLik xObs SigxHat xo₂ ≤ linkFlowNegLogLik xObs SigxHat xo₁ := by
  have h1 := linkFlowLikelihood_pos xObs hdet xo₁
  have h2 := linkFlowLikelihood_pos xObs hdet xo₂
  rw [← Real.log_le_log_iff h1 h2, ← linkFlowLogLikelihood_def, ← linkFlowLogLikelihood_def,
    linkFlowLogLikelihood_eq_const_sub_negLogLik xObs hdet xo₁,
    linkFlowLogLikelihood_eq_const_sub_negLogLik xObs hdet xo₂]
  constructor <;> intro h <;> linarith

/-- Strict order reversal (`<`) between `linkFlowLikelihood` and `linkFlowNegLogLik`. -/
theorem linkFlowLikelihood_lt_iff_negLogLik_lt {n : ℕ}
    (xObs : Fin n → EuclideanSpace ℝ ObsLink) {SigxHat : Matrix ObsLink ObsLink ℝ}
    (hdet : 0 < SigxHat.det) (xo₁ xo₂ : EuclideanSpace ℝ ObsLink) :
    linkFlowLikelihood xObs SigxHat xo₁ < linkFlowLikelihood xObs SigxHat xo₂ ↔
      linkFlowNegLogLik xObs SigxHat xo₂ < linkFlowNegLogLik xObs SigxHat xo₁ := by
  have h1 := linkFlowLikelihood_pos xObs hdet xo₁
  have h2 := linkFlowLikelihood_pos xObs hdet xo₂
  rw [← Real.log_lt_log_iff h1 h2, ← linkFlowLogLikelihood_def, ← linkFlowLogLikelihood_def,
    linkFlowLogLikelihood_eq_const_sub_negLogLik xObs hdet xo₁,
    linkFlowLogLikelihood_eq_const_sub_negLogLik xObs hdet xo₂]
  constructor <;> intro h <;> linarith

private lemma euclidean_inner_toEuclideanLin_eq (M : Matrix ObsLink ObsLink ℝ)
    (u v : EuclideanSpace ℝ ObsLink) : ⟪u, M.toEuclideanLin v⟫ = u.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have happly : (M.toEuclideanLin v) a = (M *ᵥ v.ofLp) a := by simp [Matrix.toLpLin_apply]
  rw [happly, mul_comm]

/-- Positive definiteness of $B = n \, (\hat{\Sigma}_x^o)^{-1}$ when $n > 0$ and
$\hat{\Sigma}_x^o \succ 0$ (`SODE.tex:1121, 1125`). -/
theorem posDef_nsmul_inv_of_pos {n : ℕ} (hn : 0 < n) {SigxHat : Matrix ObsLink ObsLink ℝ}
    (hSigx : SigxHat.PosDef) : (n • SigxHat⁻¹).PosDef := by
  rw [← Nat.cast_smul_eq_nsmul ℝ n SigxHat⁻¹]
  exact hSigx.inv.smul (Nat.cast_pos.mpr hn)

/-- Equivalence between `linkFlowNegLogLik` and `Optimization.qpObj` with
$B = n \, (\hat{\Sigma}_x^o)^{-1}$ and $b = -\sum_{i=1}^n (\hat{\Sigma}_x^o)^{-1} \mathsf{x}_i^o$
plus a constant (Eq. (38), `SODE.tex:1112-1123`). -/
theorem linkFlowNegLogLik_eq_qpObj_add {n : ℕ}
    (xObs : Fin n → EuclideanSpace ℝ ObsLink) {SigxHat : Matrix ObsLink ObsLink ℝ}
    (hSigx : SigxHat.IsSymm) (xo : EuclideanSpace ℝ ObsLink) :
    linkFlowNegLogLik xObs SigxHat xo =
      qpObj (n • SigxHat⁻¹) (-(∑ i : Fin n, SigxHat⁻¹ *ᵥ (xObs i).ofLp)) xo.ofLp +
        (1 / 2 : ℝ) * ∑ i : Fin n, ⟪xObs i, SigxHat⁻¹.toEuclideanLin (xObs i)⟫ := by
  have hinvSymm : (SigxHat⁻¹).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hSigx.eq]
  have hcross : ∀ i : Fin n,
      ⟪xo, SigxHat⁻¹.toEuclideanLin (xObs i)⟫ = ⟪xObs i, SigxHat⁻¹.toEuclideanLin xo⟫ := by
    intro i
    rw [euclidean_inner_toEuclideanLin_eq, euclidean_inner_toEuclideanLin_eq,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hinvSymm.eq, dotProduct_comm]
  have hquad_i : ∀ i : Fin n,
      ⟪xo - xObs i, SigxHat⁻¹.toEuclideanLin (xo - xObs i)⟫ =
        ⟪xo, SigxHat⁻¹.toEuclideanLin xo⟫ - 2 * ⟪xObs i, SigxHat⁻¹.toEuclideanLin xo⟫ +
          ⟪xObs i, SigxHat⁻¹.toEuclideanLin (xObs i)⟫ := by
    intro i; rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hcross i]; ring
  have hdot_sum : (∑ i : Fin n, ⟪xObs i, SigxHat⁻¹.toEuclideanLin xo⟫) =
      (∑ i : Fin n, SigxHat⁻¹ *ᵥ (xObs i).ofLp) ⬝ᵥ xo.ofLp := by
    calc ∑ i : Fin n, ⟪xObs i, SigxHat⁻¹.toEuclideanLin xo⟫
        = ∑ i : Fin n, (SigxHat⁻¹ *ᵥ (xObs i).ofLp) ⬝ᵥ xo.ofLp :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [← hcross i, euclidean_inner_toEuclideanLin_eq, dotProduct_comm]
      _ = ∑ i : Fin n, ∑ a : ObsLink, (SigxHat⁻¹ *ᵥ (xObs i).ofLp) a * xo.ofLp a := rfl
      _ = ∑ a : ObsLink, (∑ i : Fin n, (SigxHat⁻¹ *ᵥ (xObs i).ofLp) a) * xo.ofLp a := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ ↦ (Finset.sum_mul _ _ _).symm
      _ = (∑ i : Fin n, SigxHat⁻¹ *ᵥ (xObs i).ofLp) ⬝ᵥ xo.ofLp := by simp [dotProduct]
  have hsum_quad :
      (∑ i : Fin n, ⟪xo - xObs i, SigxHat⁻¹.toEuclideanLin (xo - xObs i)⟫) =
        (n : ℝ) * ⟪xo, SigxHat⁻¹.toEuclideanLin xo⟫ -
          2 * ((∑ i : Fin n, SigxHat⁻¹ *ᵥ (xObs i).ofLp) ⬝ᵥ xo.ofLp) +
          ∑ i : Fin n, ⟪xObs i, SigxHat⁻¹.toEuclideanLin (xObs i)⟫ := by
    simp_rw [hquad_i, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hdot_sum]
  rw [linkFlowNegLogLik_def, hsum_quad, qpObj_def, neg_dotProduct,
    ← Nat.cast_smul_eq_nsmul ℝ n SigxHat⁻¹, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    euclidean_inner_toEuclideanLin_eq]
  ring

omit [Fintype ObsLink] [DecidableEq ObsLink] in
/-- Nonnegativity of `TauCeti.finiteMean ℝ xObs` for coordinatewise nonnegative samples. -/
theorem finiteMean_nonneg {n : ℕ} {xObs : Fin n → EuclideanSpace ℝ ObsLink}
    (hx : ∀ i a, 0 ≤ xObs i a) (a : ObsLink) : 0 ≤ TauCeti.finiteMean ℝ xObs a := by
  rw [TauCeti.finiteMean_eq_inv_smul_sum, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum,
    Finset.sum_apply]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ hx i a)

private lemma isQPFeasible_neg_one_zero_iff (p : ObsLink → ℝ) :
    IsQPFeasible (-(1 : Matrix ObsLink ObsLink ℝ)) 0 p ↔ ∀ a, 0 ≤ p a := by
  rw [isQPFeasible_iff]
  refine forall_congr' fun a ↦ ?_
  simp only [Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply, Pi.zero_apply, neg_nonpos]

/-- **Proposition 3 (Appendix A, `SODE.tex:1138-1147`, KKT optimality)**:
when $n > 0$ and $\mathsf{x}_i^o \ge 0$, `TauCeti.finiteMean ℝ xObs` satisfies `IsQPKKT` with
multiplier $\lambda = 0$. -/
theorem linkFlow_isQPKKT {n : ℕ} (hn : 0 < n)
    {xObs : Fin n → EuclideanSpace ℝ ObsLink} (hx : ∀ i a, 0 ≤ xObs i a)
    (SigxHat : Matrix ObsLink ObsLink ℝ) :
    IsQPKKT (n • SigxHat⁻¹) (-(∑ i : Fin n, SigxHat⁻¹ *ᵥ (xObs i).ofLp))
      (-(1 : Matrix ObsLink ObsLink ℝ)) 0 (TauCeti.finiteMean ℝ xObs).ofLp 0 := by
  rw [isQPKKT_iff, isQPFeasible_neg_one_zero_iff]
  refine ⟨finiteMean_nonneg hx, fun _ ↦ le_rfl, fun _ ↦ zero_mul _, ?_⟩
  have hinv : (n : ℝ) * (n : ℝ)⁻¹ = 1 := mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')
  rw [Matrix.mulVec_zero, add_zero, ← Nat.cast_smul_eq_nsmul ℝ n SigxHat⁻¹,
    TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin, WithLp.ofLp_smul,
    Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, hinv, one_smul, WithLp.ofLp_sum,
    Matrix.mulVec_sum, neg_add_cancel]

/-- **Proposition 3 (primal optimality)**: under $n > 0$, $\hat{\Sigma}_x^o \succ 0$,
and $\mathsf{x}_i^o \ge 0$, the sample mean solves `IsQPPrimalOpt` for Eq. (38). -/
theorem linkFlow_isQPPrimalOpt {n : ℕ} (hn : 0 < n)
    {xObs : Fin n → EuclideanSpace ℝ ObsLink} (hx : ∀ i a, 0 ≤ xObs i a)
    {SigxHat : Matrix ObsLink ObsLink ℝ} (hSigx : SigxHat.PosDef) :
    IsQPPrimalOpt (n • SigxHat⁻¹) (-(∑ i : Fin n, SigxHat⁻¹ *ᵥ (xObs i).ofLp))
      (-(1 : Matrix ObsLink ObsLink ℝ)) 0 (TauCeti.finiteMean ℝ xObs).ofLp :=
  isQPPrimalOpt_of_isQPKKT (posDef_nsmul_inv_of_pos hn hSigx).posSemidef
    (linkFlow_isQPKKT hn hx SigxHat)

/-- Nonnegative optimality of `linkFlowNegLogLik` at the sample mean (Eq. (16)). -/
theorem linkFlowNegLogLik_le_of_nonneg {n : ℕ} (hn : 0 < n)
    {xObs : Fin n → EuclideanSpace ℝ ObsLink} (hx : ∀ i a, 0 ≤ xObs i a)
    {SigxHat : Matrix ObsLink ObsLink ℝ} (hSigx : SigxHat.PosDef)
    {xo : EuclideanSpace ℝ ObsLink} (hxo : ∀ a, 0 ≤ xo a) :
    linkFlowNegLogLik xObs SigxHat (TauCeti.finiteMean ℝ xObs) ≤
      linkFlowNegLogLik xObs SigxHat xo := by
  have hsym : SigxHat.IsSymm := Matrix.isHermitian_iff_isSymm.mp hSigx.isHermitian
  have hopt := linkFlow_isQPPrimalOpt hn hx hSigx
  rw [linkFlowNegLogLik_eq_qpObj_add xObs hsym, linkFlowNegLogLik_eq_qpObj_add xObs hsym]
  linarith [hopt.le_of_feasible ((isQPFeasible_neg_one_zero_iff xo.ofLp).mpr hxo)]

/-- Strict decrease of `linkFlowNegLogLik` at the sample mean away from other points. -/
theorem linkFlowNegLogLik_lt_of_nonneg {n : ℕ} (hn : 0 < n)
    {xObs : Fin n → EuclideanSpace ℝ ObsLink} (hx : ∀ i a, 0 ≤ xObs i a)
    {SigxHat : Matrix ObsLink ObsLink ℝ} (hSigx : SigxHat.PosDef)
    {xo : EuclideanSpace ℝ ObsLink} (hxo : ∀ a, 0 ≤ xo a)
    (hne : xo ≠ TauCeti.finiteMean ℝ xObs) :
    linkFlowNegLogLik xObs SigxHat (TauCeti.finiteMean ℝ xObs) <
      linkFlowNegLogLik xObs SigxHat xo := by
  have hsym : SigxHat.IsSymm := Matrix.isHermitian_iff_isSymm.mp hSigx.isHermitian
  have hB : (n • SigxHat⁻¹).PosDef := posDef_nsmul_inv_of_pos hn hSigx
  have hopt := linkFlow_isQPPrimalOpt hn hx hSigx
  have hne_lp : (TauCeti.finiteMean ℝ xObs).ofLp ≠ xo.ofLp := fun h ↦
    hne ((WithLp.equiv 2 (ObsLink → ℝ)).injective h).symm
  rw [linkFlowNegLogLik_eq_qpObj_add xObs hsym, linkFlowNegLogLik_eq_qpObj_add xObs hsym]
  linarith [qpObj_lt_of_isQPPrimalOpt_of_posDef hB hopt
    ((isQPFeasible_neg_one_zero_iff xo.ofLp).mpr hxo) hne_lp]

/-- **Proposition 3 (`SODE.tex:437-440`, unique constrained MLE)**:
when $n > 0$, $\hat{\Sigma}_x^o \succ 0$, and $\mathsf{x}_i^o \ge 0$, the sample mean
$\hat{x}^o = \frac{1}{n} \sum_{i=1}^n \mathsf{x}_i^o$ uniquely maximizes `linkFlowLikelihood`
over $x^o \ge 0$. -/
theorem linkFlow_mle_unique {n : ℕ} (hn : 0 < n)
    {xObs : Fin n → EuclideanSpace ℝ ObsLink} (hx : ∀ i a, 0 ≤ xObs i a)
    {SigxHat : Matrix ObsLink ObsLink ℝ} (hSigx : SigxHat.PosDef) :
    (∀ a, 0 ≤ TauCeti.finiteMean ℝ xObs a) ∧
      (∀ xo : EuclideanSpace ℝ ObsLink, (∀ a, 0 ≤ xo a) →
        linkFlowLikelihood xObs SigxHat xo ≤
          linkFlowLikelihood xObs SigxHat (TauCeti.finiteMean ℝ xObs)) ∧
      (∀ xo : EuclideanSpace ℝ ObsLink, (∀ a, 0 ≤ xo a) →
        xo ≠ TauCeti.finiteMean ℝ xObs →
          linkFlowLikelihood xObs SigxHat xo <
            linkFlowLikelihood xObs SigxHat (TauCeti.finiteMean ℝ xObs)) ∧
      (∃! xHat : EuclideanSpace ℝ ObsLink, (∀ a, 0 ≤ xHat a) ∧
        ∀ xo : EuclideanSpace ℝ ObsLink, (∀ a, 0 ≤ xo a) →
          linkFlowLikelihood xObs SigxHat xo ≤ linkFlowLikelihood xObs SigxHat xHat) := by
  have hnn : ∀ a, 0 ≤ TauCeti.finiteMean ℝ xObs a := finiteMean_nonneg hx
  have hle : ∀ xo : EuclideanSpace ℝ ObsLink, (∀ a, 0 ≤ xo a) →
      linkFlowLikelihood xObs SigxHat xo ≤
        linkFlowLikelihood xObs SigxHat (TauCeti.finiteMean ℝ xObs) := fun xo hxo ↦
    (linkFlowLikelihood_le_iff_negLogLik_le xObs hSigx.det_pos xo
      (TauCeti.finiteMean ℝ xObs)).mpr (linkFlowNegLogLik_le_of_nonneg hn hx hSigx hxo)
  have hlt : ∀ xo : EuclideanSpace ℝ ObsLink, (∀ a, 0 ≤ xo a) →
      xo ≠ TauCeti.finiteMean ℝ xObs →
        linkFlowLikelihood xObs SigxHat xo <
          linkFlowLikelihood xObs SigxHat (TauCeti.finiteMean ℝ xObs) := fun xo hxo hne ↦
    (linkFlowLikelihood_lt_iff_negLogLik_lt xObs hSigx.det_pos xo
      (TauCeti.finiteMean ℝ xObs)).mpr (linkFlowNegLogLik_lt_of_nonneg hn hx hSigx hxo hne)
  refine ⟨hnn, hle, hlt, TauCeti.finiteMean ℝ xObs, ⟨hnn, hle⟩, ?_⟩
  rintro xHat ⟨hxHat_nn, hxHat_max⟩
  by_contra hne
  exact absurd (hxHat_max _ hnn) (not_le_of_gt (hlt xHat hxHat_nn hne))

end LinkFlowMLE

/-! ### 4. Distribution of the observed link-flow sample mean estimator (Proposition 4) -/

section SampleMeanLaw

private theorem hasLaw_finsetSum_multivariateGaussian
    {ObsLink Ω : Type*} [Fintype ObsLink] [DecidableEq ObsLink] [MeasurableSpace Ω]
    {P : Measure Ω} {ι : Type*} {X : ι → Ω → EuclideanSpace ℝ ObsLink}
    (xo : EuclideanSpace ℝ ObsLink) {Sigxo : Matrix ObsLink ObsLink ℝ}
    (hSigxo : Sigxo.PosSemidef) (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (multivariateGaussian xo Sigxo) P) (s : Finset ι) :
    HasLaw (∑ i ∈ s, X i) (multivariateGaussian (s.card • xo) (s.card • Sigxo)) P := by
  classical
  have hP : IsProbabilityMeasure P := hind.isProbabilityMeasure
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty, Finset.card_empty, zero_smul, multivariateGaussian_zero_right]
      exact ⟨aemeasurable_const, by simp [Pi.zero_def]⟩
  | @insert i s hi ih =>
      have hind' : IndepFun (∑ j ∈ s, X j) (X i) P :=
        hind.indepFun_finsetSum_of_notMem₀ (fun j ↦ (hX j).aemeasurable) hi
      have hsum := hind'.hasLaw_add ih (hX i)
      have hS_psd : (s.card • Sigxo).PosSemidef := by
        rw [← Nat.cast_smul_eq_nsmul ℝ s.card Sigxo]; exact hSigxo.smul (Nat.cast_nonneg _)
      rw [multivariateGaussian_conv_multivariateGaussian _ _ hS_psd hSigxo,
        ← succ_nsmul, ← succ_nsmul, ← Finset.card_insert_of_notMem hi] at hsum
      simpa [Finset.sum_insert hi, add_comm] using hsum

/-- **Proposition 4 (`SODE.tex:447-452`)**: if $n \ge 1$ and $\mathsf{x}_1^o, \dots,
\mathsf{x}_n^o$ are i.i.d. $\mathcal{N}(x^o, \Sigma_x^o)$ with $\Sigma_x^o \succeq 0$, then
$\hat{x}^o = \frac{1}{n} \sum_{i=1}^n \mathsf{x}_i^o \sim
\mathcal{N}(x^o, \frac{1}{n}\Sigma_x^o)$. -/
theorem linkFlowSampleMean_hasLaw
    {ObsLink Ω : Type*} [Fintype ObsLink] [DecidableEq ObsLink] [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (hn : 1 ≤ n) {X : Fin n → Ω → EuclideanSpace ℝ ObsLink}
    (xo : EuclideanSpace ℝ ObsLink) {Sigxo : Matrix ObsLink ObsLink ℝ}
    (hSigxo : Sigxo.PosSemidef) (hind : iIndepFun X P)
    (hX : ∀ i : Fin n, HasLaw (X i) (multivariateGaussian xo Sigxo) P) :
    HasLaw (fun ω ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, X i ω)
      (multivariateGaussian xo ((n : ℝ)⁻¹ • Sigxo)) P := by
  have hsum : HasLaw (fun ω ↦ ∑ i : Fin n, X i ω)
      (multivariateGaussian (n • xo) (n • Sigxo)) P := by
    simpa only [Finset.sum_fn, Finset.card_univ, Fintype.card_fin] using
      hasLaw_finsetSum_multivariateGaussian xo hSigxo hind hX (Finset.univ : Finset (Fin n))
  have hS_psd : (n • Sigxo).PosSemidef := by
    rw [← Nat.cast_smul_eq_nsmul ℝ n Sigxo]; exact hSigxo.smul (Nat.cast_nonneg _)
  have hscale :
      HasLaw (fun z : EuclideanSpace ℝ ObsLink ↦ (0 : EuclideanSpace ℝ ObsLink) + (n : ℝ)⁻¹ • z)
        (multivariateGaussian (0 + (n : ℝ)⁻¹ • (n • xo)) (((n : ℝ)⁻¹) ^ 2 • (n • Sigxo)))
        (multivariateGaussian (n • xo) (n • Sigxo)) := by
    refine ⟨(continuous_const.add (continuous_id.const_smul (n : ℝ)⁻¹)).aemeasurable, ?_⟩
    exact map_add_smul_multivariateGaussian (n • xo) hS_psd 0 (n : ℝ)⁻¹
  have hcomp := hscale.comp hsum
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm : (0 : EuclideanSpace ℝ ObsLink) + (n : ℝ)⁻¹ • (n • xo) = xo := by
    rw [zero_add, ← Nat.cast_smul_eq_nsmul ℝ n xo, smul_smul, inv_mul_cancel₀ hn_ne, one_smul]
  have hS : ((n : ℝ)⁻¹) ^ 2 • (n • Sigxo) = (n : ℝ)⁻¹ • Sigxo := by
    rw [← Nat.cast_smul_eq_nsmul ℝ n Sigxo, smul_smul, sq, mul_assoc, inv_mul_cancel₀ hn_ne,
      mul_one]
  rw [hm, hS] at hcomp
  refine hcomp.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp [Function.comp_apply]

/-- **Proposition 4 (`SODE.tex:447-452`, `TauCeti.finiteMean` form)**:
`TauCeti.finiteMean ℝ fun i : Fin n ↦ X i ω` has law `N(xo, n⁻¹ • Sigxo)`. -/
theorem linkFlowSampleMean_finiteMean_hasLaw
    {ObsLink Ω : Type*} [Fintype ObsLink] [DecidableEq ObsLink] [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (hn : 1 ≤ n) {X : Fin n → Ω → EuclideanSpace ℝ ObsLink}
    (xo : EuclideanSpace ℝ ObsLink) {Sigxo : Matrix ObsLink ObsLink ℝ}
    (hSigxo : Sigxo.PosSemidef) (hind : iIndepFun X P)
    (hX : ∀ i : Fin n, HasLaw (X i) (multivariateGaussian xo Sigxo) P) :
    HasLaw (fun ω ↦ TauCeti.finiteMean ℝ fun i : Fin n ↦ X i ω)
      (multivariateGaussian xo ((n : ℝ)⁻¹ • Sigxo)) P := by
  refine (linkFlowSampleMean_hasLaw hn xo hSigxo hind hX).congr
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp [TauCeti.finiteMean_eq_inv_smul_sum]

end SampleMeanLaw

/-! ### 5. Joint satisfiability witness and positive-definite covariance bridge -/

section RealizabilityWitness

/-- Adding a positive-definite error covariance $\Sigma_e^o$ to $\Delta^o \Sigma_f (\Delta^o)^T$
produces a positive-definite observed link-flow covariance (`SODE.tex:1125`). -/
theorem observedLinkFlowCov_posDef {Link ODPair Path ObsLink : Type*}
    [Fintype Path] [Fintype ODPair] [DecidableEq ODPair] [DecidableEq Path]
    (net : TransportNetwork Link ODPair Path) (obs : ObsLink → Link)
    {p : Path → ℝ} (hp : IsRouteChoiceProb net p) {q : ODPair → ℝ} (hq : ∀ rs, 0 ≤ q rs)
    {Sigq : Matrix ODPair ODPair ℝ} (hSigq : Sigq.PosSemidef)
    {Sige : Matrix ObsLink ObsLink ℝ} (hSige : Sige.PosDef) :
    (obsLinkPathIncidence net obs * gestaPathFlowCov net p q Sigq *
      (obsLinkPathIncidence net obs)ᵀ + Sige).PosDef := by
  let B := obsLinkPathIncidence net obs
  let A := gestaPathFlowCov net p q Sigq
  have hA : A.PosSemidef := gestaPathFlowCov_posSemidef net hp hq hSigq
  have hHerm : (B * A * Bᵀ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose,
      (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian).eq, Matrix.mul_assoc]
  have hpsd : (B * A * Bᵀ).PosSemidef := by
    refine ⟨hHerm, fun x ↦ ?_⟩
    let Bs : Matrix x.support Path ℝ := B.submatrix Subtype.val id
    have hnn := (hA.mul_mul_conjTranspose_same Bs).dotProduct_mulVec_nonneg (fun i ↦ x i.1)
    have hentry : ∀ i j : x.support, (Bs * A * Bsᴴ) i j = (B * A * Bᵀ) i.1 j.1 := fun i j ↦ by
      simp [Bs, Matrix.mul_apply]
    have hsum : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (B * A * Bᵀ) i j * xj) =
        star (fun i : x.support ↦ x i.1) ⬝ᵥ (Bs * A * Bsᴴ) *ᵥ (fun i : x.support ↦ x i.1) := by
      simp only [Finsupp.sum, star_trivial, dotProduct, Matrix.mulVec, hentry, Finset.mul_sum,
        mul_assoc]
      rw [← Finset.sum_coe_sort x.support]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_coe_sort x.support]
    exact hsum ▸ hnn
  exact Matrix.PosDef.posSemidef_add hpsd hSige

/-- Concrete `Fin 2` non-vacuity witness with a non-diagonal positive-definite covariance,
nonnegative observations, KKT/MLE optimality, and i.i.d. Gaussian sample-mean law. -/
theorem linkFlowMLE_realizable_witness :
    ∃ (SigxHat : Matrix (Fin 2) (Fin 2) ℝ) (xObs : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (P : Measure (Fin 2 → EuclideanSpace ℝ (Fin 2))),
      SigxHat.PosDef ∧ (∀ i a, 0 ≤ xObs i a) ∧
      IsQPKKT ((2 : ℕ) • SigxHat⁻¹) (-(∑ i : Fin 2, SigxHat⁻¹ *ᵥ (xObs i).ofLp))
        (-(1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 (TauCeti.finiteMean ℝ xObs).ofLp 0 ∧
      (∀ xo : EuclideanSpace ℝ (Fin 2), (∀ a, 0 ≤ xo a) →
        linkFlowLikelihood xObs SigxHat xo ≤
          linkFlowLikelihood xObs SigxHat (TauCeti.finiteMean ℝ xObs)) ∧
      (2 : ℝ) • empiricalLinkCov xObs = besselSampleCov xObs ∧
      HasLaw (fun ω : Fin 2 → EuclideanSpace ℝ (Fin 2) ↦
          TauCeti.finiteMean ℝ fun i : Fin 2 ↦ ω i)
        (multivariateGaussian (TauCeti.finiteMean ℝ xObs) ((2 : ℝ)⁻¹ • SigxHat)) P := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
  have hS_sym : S.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [S]
  have hS_pos : S.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hS_sym, fun v hv ↦ ?_⟩
    have hq : star v ⬝ᵥ S *ᵥ v = (v 0 + v 1) ^ 2 + (v 0) ^ 2 + (v 1) ^ 2 := by
      simp [S, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
    rw [hq]
    have h01 : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h; push Not at h; exact hv (funext fun i ↦ by fin_cases i <;> tauto)
    rcases h01 with h0 | h1
    · have : 0 < v 0 ^ 2 := sq_pos_of_ne_zero h0
      linarith [sq_nonneg (v 0 + v 1), sq_nonneg (v 1)]
    · have : 0 < v 1 ^ 2 := sq_pos_of_ne_zero h1
      linarith [sq_nonneg (v 0 + v 1), sq_nonneg (v 0)]
  let xObs : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ if i = 0 then !₂[1, 3] else !₂[3, 1]
  have hx_nn : ∀ i a, 0 ≤ xObs i a := by
    intro i a; fin_cases i <;> fin_cases a <;> norm_num [xObs]
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) := multivariateGaussian (TauCeti.finiteMean ℝ xObs) S
  let P : Measure (Fin 2 → EuclideanSpace ℝ (Fin 2)) := Measure.pi fun _ ↦ μ
  have hind : iIndepFun (fun i : Fin 2 ↦ fun ω : Fin 2 → EuclideanSpace ℝ (Fin 2) ↦ ω i) P :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  have hX : ∀ i : Fin 2, HasLaw (fun ω : Fin 2 → EuclideanSpace ℝ (Fin 2) ↦ ω i) μ P :=
    fun i ↦ (measurePreserving_eval (fun _ : Fin 2 ↦ μ) i).hasLaw
  have hmle := linkFlow_mle_unique (n := 2) (by decide) hx_nn hS_pos
  have hcov : (2 : ℝ) • empiricalLinkCov xObs = besselSampleCov xObs := by
    have h := smul_empiricalLinkCov_eq_besselSampleCov xObs
    norm_num at h; exact h
  exact ⟨S, xObs, P, hS_pos, hx_nn, linkFlow_isQPKKT (by decide) hx_nn S, hmle.2.1, hcov,
    linkFlowSampleMean_finiteMean_hasLaw (by decide) (TauCeti.finiteMean ℝ xObs)
      hS_pos.posSemidef hind hX⟩

end RealizabilityWitness

end Papers.arxiv_1901_10068

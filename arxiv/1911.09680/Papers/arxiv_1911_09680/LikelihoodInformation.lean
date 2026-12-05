module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard A. Lockhart, Chandanie W.
   Navaratna, "On comparison of estimators for proportional error nonlinear regression models in
   the limit of small measurement error", arXiv:1911.09680v1, https://arxiv.org/abs/1911.09680.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1911_09680.EstimatingEquations
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Maximum Likelihood Fisher Information, Bartlett Identity, and Schur Complement

This module formalizes Section 3.1 (Eq. (5)) and the Appendix
from Lockhart and Navaratna (`arXiv:1911.09680v1`).

## Main declarations

* `mlNegHessThetaTheta`, `mlNegHessThetaSigma`, `mlNegHessSigmaSigma`: negative second partial
  derivatives of the normal proportional-error log-likelihood $l(\theta, \sigma)$, verified via
  `hasDerivAt_mlScoreTheta_neg`, `hasDerivAt_mlScoreTheta_sigma_neg`, and
  `hasDerivAt_mlScoreSigma_neg`.
* `IsFourthMomentProportionalError`: fourth-moment conditions $E[Y_i] = f_i$,
  $\mathrm{Var}(Y_i) = \sigma^2 f_i^2$, $E[(Y_i - f_i)^3] = 0$, $E[(Y_i - f_i)^4] = 3\sigma^4 f_i^4$
  from the Appendix.
* `bartlett_identity_ml`: verification that $E[-H'_n(\theta, \sigma)] =
  \mathrm{Var}(H_n(\theta, \sigma)) = I(\theta, \sigma)$ under the fourth-moment assumptions
  (Appendix).
* `meanLogGrad`, `centeredLogGram`, `mlFisherInfo`, `mlAsymptoticCov`: mean logarithmic gradient
  $\bar{J}$, centered Gram matrix $\sum_{i=1}^n (J_i - \bar{J})(J_i - \bar{J})^T$, joint Fisher
  information matrix $I(\theta, \sigma)$, positive definiteness `mlFisherInfo_posDef`, and
  Schur-complement identity `mlFisherInfo_inv_toBlocks₁₁_eq_mlAsymptoticCov` establishing
  Eq. (5):
  $V(\hat{\theta}) = \sigma^2 [\mathbf{J}^T\mathbf{J} + 2\sigma^2 \sum_{i=1}^n
  (J_i - \bar{J})(J_i - \bar{J})^T]^{-1}$.

## Source correspondence

From Lockhart and Navaratna (`arXiv:1911.09680v1`, `main.tex`):

- Section 3.1 (Eq. (5)): `meanLogGrad`, `centeredLogGram`, `mlAsymptoticCov`,
  `mlFisherInfo_inv_toBlocks₁₁_eq_mlAsymptoticCov`.
- Appendix: `mlNegHessThetaTheta`, `mlNegHessThetaSigma`,
  `mlNegHessSigmaSigma`, `IsFourthMomentProportionalError`, `expected_mlNegHessThetaTheta`,
  `expected_mlNegHessThetaSigma`, `expected_mlNegHessSigmaSigma`, `cov_mlScoreTheta`,
  `cov_mlScoreTheta_mlScoreSigma`, `var_mlScoreSigma`, `bartlett_identity_ml`,
  `mlFisherInfo_posDef`.
-/

@[expose] public section

open Filter Matrix MeasureTheory
open scoped BigOperators

namespace Papers.arxiv_1911_09680

section ScoreDerivatives

variable {n p : ℕ} {α : Type*}

/-- Negative second derivative $-\partial^2 l / \partial \theta_j \partial \theta_k$ of the
normal proportional-error log-likelihood (Appendix). -/
noncomputable def mlNegHessThetaTheta (f : α → (Fin p → ℝ) → ℝ) (x : Fin n → α)
    (y : Fin n → ℝ) (θ : Fin p → ℝ) (σ : ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun j k ↦
    ∑ i : Fin n,
      ((paramHessian f (x i) θ k j / f (x i) θ -
          paramGrad f (x i) θ j * paramGrad f (x i) θ k / f (x i) θ ^ 2) +
        (1 / σ ^ 2) * (paramGrad f (x i) θ j * paramGrad f (x i) θ k / f (x i) θ ^ 2) -
        (1 / σ ^ 2) * (y i - f (x i) θ) *
          (paramHessian f (x i) θ k j / f (x i) θ ^ 2 -
            2 * paramGrad f (x i) θ j * paramGrad f (x i) θ k / f (x i) θ ^ 3) +
        (2 / σ ^ 2) * (y i - f (x i) θ) * paramGrad f (x i) θ j *
          paramGrad f (x i) θ k / f (x i) θ ^ 3 -
        (1 / σ ^ 2) * (y i - f (x i) θ) ^ 2 *
          (paramHessian f (x i) θ k j / f (x i) θ ^ 3 -
            3 * paramGrad f (x i) θ j * paramGrad f (x i) θ k / f (x i) θ ^ 4))

/-- Negative cross derivative $-\partial^2 l / \partial \theta_k \partial \sigma$ from the
Appendix: $\frac{2}{\sigma^3}\sum_{i=1}^n \frac{y_i - f_i}{f_i} J_{ik}
+ \frac{2}{\sigma^3}\sum_{i=1}^n \left(\frac{y_i - f_i}{f_i}\right)^2 J_{ik}$. -/
noncomputable def mlNegHessThetaSigma (f : α → (Fin p → ℝ) → ℝ) (x : Fin n → α)
    (y : Fin n → ℝ) (θ : Fin p → ℝ) (σ : ℝ) (k : Fin p) : ℝ :=
  (2 / σ ^ 3) * ∑ i : Fin n, ((y i - f (x i) θ) / f (x i) θ) * logGrad f x θ i k +
    (2 / σ ^ 3) * ∑ i : Fin n, ((y i - f (x i) θ) / f (x i) θ) ^ 2 * logGrad f x θ i k

/-- Negative second derivative $-\partial^2 l / \partial \sigma^2$ from the Appendix:
$-\frac{n}{\sigma^2} + \frac{3}{\sigma^4}\sum_{i=1}^n \left(\frac{y_i - f_i}{f_i}\right)^2$. -/
noncomputable def mlNegHessSigmaSigma (f : α → (Fin p → ℝ) → ℝ) (x : Fin n → α)
    (y : Fin n → ℝ) (θ : Fin p → ℝ) (σ : ℝ) : ℝ :=
  -(n : ℝ) / σ ^ 2 + (3 / σ ^ 4) * ∑ i : Fin n, ((y i - f (x i) θ) / f (x i) θ) ^ 2

/-- Differentiating $-\partial l / \partial \theta_k$ with respect to $\sigma$ yields
`mlNegHessThetaSigma`. -/
theorem hasDerivAt_mlScoreTheta_sigma_neg (f : α → (Fin p → ℝ) → ℝ) (x : Fin n → α)
    (y : Fin n → ℝ) (θ : Fin p → ℝ) {σ : ℝ} (hσ : σ ≠ 0) (k : Fin p) :
    HasDerivAt (fun s : ℝ ↦ -mlScoreTheta f x y θ s k)
      (mlNegHessThetaSigma f x y θ σ k) σ := by
  unfold mlNegHessThetaSigma
  simp_rw [mlScoreTheta_def, logGrad_def]
  set A := ∑ i : Fin n, paramGrad f (x i) θ k / f (x i) θ
  set B := ∑ i : Fin n, (y i - f (x i) θ) / f (x i) θ ^ 2 * paramGrad f (x i) θ k
  set C := ∑ i : Fin n, (y i - f (x i) θ) ^ 2 / f (x i) θ ^ 3 * paramGrad f (x i) θ k
  have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * σ ^ 1) σ := hasDerivAt_pow 2 σ
  have hinv : HasDerivAt (fun s : ℝ ↦ (s ^ 2)⁻¹) (-(2 * σ ^ 1) / (σ ^ 2) ^ 2) σ :=
    hpow.inv (pow_ne_zero 2 hσ)
  have h1 : HasDerivAt (fun s : ℝ ↦ (1 / s ^ 2) * B) ((-(2 * σ ^ 1) / (σ ^ 2) ^ 2) * B) σ := by
    simpa only [one_div] using hinv.mul_const B
  have h2 : HasDerivAt (fun s : ℝ ↦ (1 / s ^ 2) * C) ((-(2 * σ ^ 1) / (σ ^ 2) ^ 2) * C) σ := by
    simpa only [one_div] using hinv.mul_const C
  have htot := ((hasDerivAt_const σ (-A)).add h1).add h2
  convert htot.neg using 1
  dsimp only [B, C]
  simp only [Finset.mul_sum, zero_add, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  field_simp [hσ]
  ring

/-- Differentiating $-\partial l / \partial \sigma$ with respect to $\sigma$ yields
`mlNegHessSigmaSigma`. -/
theorem hasDerivAt_mlScoreSigma_neg (f : α → (Fin p → ℝ) → ℝ) (x : Fin n → α)
    (y : Fin n → ℝ) (θ : Fin p → ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ -mlScoreSigma f x y θ s) (mlNegHessSigmaSigma f x y θ σ) σ := by
  unfold mlNegHessSigmaSigma
  simp_rw [mlScoreSigma_def]
  set S := ∑ i : Fin n, (y i - f (x i) θ) ^ 2 / f (x i) θ ^ 2
  have h1 : HasDerivAt (fun s : ℝ ↦ -(n : ℝ) / s) (-(n : ℝ) * (-1 / σ ^ 2)) σ := by
    convert (hasDerivAt_inv hσ).const_mul (-(n : ℝ)) using 1
    · ext s; ring
    · ring
  have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 3) (3 * σ ^ 2) σ := hasDerivAt_pow 3 σ
  have hinv : HasDerivAt (fun s : ℝ ↦ (s ^ 3)⁻¹) (-(3 * σ ^ 2) / (σ ^ 3) ^ 2) σ :=
    hpow.inv (pow_ne_zero 3 hσ)
  have h2 : HasDerivAt (fun s : ℝ ↦ (1 / s ^ 3) * S) ((-(3 * σ ^ 2) / (σ ^ 3) ^ 2) * S) σ := by
    simpa only [one_div] using hinv.mul_const S
  convert (h1.add h2).neg using 1
  dsimp only [S]
  simp only [Finset.mul_sum, neg_add, ← Finset.sum_neg_distrib]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp [hσ]

/-- Differentiating $-\partial l / \partial \theta_k$ in coordinate direction $e_j$ yields
`mlNegHessThetaTheta`. -/
theorem hasDerivAt_mlScoreTheta_neg (f : α → (Fin p → ℝ) → ℝ) (x : Fin n → α)
    (y : Fin n → ℝ) (θ : Fin p → ℝ) (σ : ℝ)
    (hf : ∀ i : Fin n, ContDiff ℝ 2 (f (x i))) (hf_ne : ∀ i : Fin n, f (x i) θ ≠ 0)
    (j k : Fin p) :
    HasDerivAt (fun t : ℝ ↦ -mlScoreTheta f x y (θ + t • Pi.single j 1) σ k)
      (mlNegHessThetaTheta f x y θ σ j k) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ θ + t • Pi.single j 1) (Pi.single j 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j 1)).const_add θ
  have hf_line (i : Fin n) :
      HasDerivAt (fun t : ℝ ↦ f (x i) (θ + t • Pi.single j 1)) (paramGrad f (x i) θ j) 0 := by
    have hf0 : HasFDerivAt (f (x i)) (fderiv ℝ (f (x i)) θ) (θ + (0 : ℝ) • Pi.single j 1) := by
      simpa using ((hf i).differentiable (by norm_num) θ).hasFDerivAt
    rw [paramGrad_apply]
    exact hf0.comp_hasDerivAt 0 hline
  have hg_line (i : Fin n) :
      HasDerivAt (fun t : ℝ ↦ paramGrad f (x i) (θ + t • Pi.single j 1) k)
        (paramHessian f (x i) θ k j) 0 := by
    have hgk : ContDiff ℝ 1 (fun θ' : Fin p → ℝ ↦ paramGrad f (x i) θ' k) := by
      have hclm : ContDiff ℝ 1 (fderiv ℝ (f (x i))) := (hf i).fderiv_right (by norm_num)
      exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single k 1)).contDiff.comp hclm
    have hg0 : HasFDerivAt (fun θ' : Fin p → ℝ ↦ paramGrad f (x i) θ' k)
        (fderiv ℝ (fun θ' ↦ paramGrad f (x i) θ' k) θ) (θ + (0 : ℝ) • Pi.single j 1) := by
      simpa using (hgk.differentiable (by norm_num) θ).hasFDerivAt
    rw [paramHessian_apply]
    exact hg0.comp_hasDerivAt 0 hline
  have hterm (i : Fin n) :
      HasDerivAt (fun t : ℝ ↦
          -(paramGrad f (x i) (θ + t • Pi.single j 1) k / f (x i) (θ + t • Pi.single j 1)) +
            (1 / σ ^ 2) * ((y i - f (x i) (θ + t • Pi.single j 1)) /
              f (x i) (θ + t • Pi.single j 1) ^ 2 *
              paramGrad f (x i) (θ + t • Pi.single j 1) k) +
            (1 / σ ^ 2) * ((y i - f (x i) (θ + t • Pi.single j 1)) ^ 2 /
              f (x i) (θ + t • Pi.single j 1) ^ 3 *
              paramGrad f (x i) (θ + t • Pi.single j 1) k))
        (-((paramHessian f (x i) θ k j / f (x i) θ -
            paramGrad f (x i) θ j * paramGrad f (x i) θ k / f (x i) θ ^ 2) +
          (1 / σ ^ 2) * (paramGrad f (x i) θ j * paramGrad f (x i) θ k / f (x i) θ ^ 2) -
          (1 / σ ^ 2) * (y i - f (x i) θ) *
            (paramHessian f (x i) θ k j / f (x i) θ ^ 2 -
              2 * paramGrad f (x i) θ j * paramGrad f (x i) θ k / f (x i) θ ^ 3) +
          (2 / σ ^ 2) * (y i - f (x i) θ) * paramGrad f (x i) θ j *
            paramGrad f (x i) θ k / f (x i) θ ^ 3 -
          (1 / σ ^ 2) * (y i - f (x i) θ) ^ 2 *
            (paramHessian f (x i) θ k j / f (x i) θ ^ 3 -
              3 * paramGrad f (x i) θ j * paramGrad f (x i) θ k / f (x i) θ ^ 4))) 0 := by
    have hfi := hf_line i
    have hgi := hg_line i
    have hne := hf_ne i
    have hne0 : f (x i) (θ + (0 : ℝ) • Pi.single j 1) ≠ 0 := by simpa using hne
    have ht1 :
        HasDerivAt (fun t : ℝ ↦
            paramGrad f (x i) (θ + t • Pi.single j 1) k / f (x i) (θ + t • Pi.single j 1))
          ((paramHessian f (x i) θ k j * f (x i) θ -
              paramGrad f (x i) θ k * paramGrad f (x i) θ j) / f (x i) θ ^ 2) 0 := by
      convert hgi.div hfi hne0 using 1
      simp only [zero_smul, add_zero]
    have hnum2 :
        HasDerivAt (fun t : ℝ ↦
            (y i - f (x i) (θ + t • Pi.single j 1)) *
              paramGrad f (x i) (θ + t • Pi.single j 1) k)
          (-paramGrad f (x i) θ j * paramGrad f (x i) θ k +
            (y i - f (x i) θ) * paramHessian f (x i) θ k j) 0 := by
      convert ((hasDerivAt_const (0 : ℝ) (y i)).sub hfi).mul hgi using 1
      simp only [Pi.sub_apply, zero_smul, add_zero, zero_sub]
    have hden2 :
        HasDerivAt (fun t : ℝ ↦ f (x i) (θ + t • Pi.single j 1) ^ 2)
          (2 * f (x i) θ ^ 1 * paramGrad f (x i) θ j) 0 := by
      convert hfi.pow 2 using 1
      norm_num
    have ht2 :
        HasDerivAt (fun t : ℝ ↦
            (y i - f (x i) (θ + t • Pi.single j 1)) / f (x i) (θ + t • Pi.single j 1) ^ 2 *
              paramGrad f (x i) (θ + t • Pi.single j 1) k)
          (((-paramGrad f (x i) θ j * paramGrad f (x i) θ k +
              (y i - f (x i) θ) * paramHessian f (x i) θ k j) * f (x i) θ ^ 2 -
            ((y i - f (x i) θ) * paramGrad f (x i) θ k) *
              (2 * f (x i) θ ^ 1 * paramGrad f (x i) θ j)) / (f (x i) θ ^ 2) ^ 2) 0 := by
      convert hnum2.div hden2 (pow_ne_zero 2 hne0) using 1
      · ext t; simp only [Pi.div_apply]; ring
      · simp only [zero_smul, add_zero]
    have hsq3 :
        HasDerivAt (fun t : ℝ ↦ (y i - f (x i) (θ + t • Pi.single j 1)) ^ 2)
          (2 * (y i - f (x i) θ) ^ 1 * (-paramGrad f (x i) θ j)) 0 := by
      convert ((hasDerivAt_const (0 : ℝ) (y i)).sub hfi).pow 2 using 1
      norm_num
    have hnum3 :
        HasDerivAt (fun t : ℝ ↦
            (y i - f (x i) (θ + t • Pi.single j 1)) ^ 2 *
              paramGrad f (x i) (θ + t • Pi.single j 1) k)
          ((2 * (y i - f (x i) θ) ^ 1 * (-paramGrad f (x i) θ j)) * paramGrad f (x i) θ k +
            (y i - f (x i) θ) ^ 2 * paramHessian f (x i) θ k j) 0 := by
      convert hsq3.mul hgi using 1
      simp only [zero_smul, add_zero]
    have hden3 :
        HasDerivAt (fun t : ℝ ↦ f (x i) (θ + t • Pi.single j 1) ^ 3)
          (3 * f (x i) θ ^ 2 * paramGrad f (x i) θ j) 0 := by
      convert hfi.pow 3 using 1
      norm_num
    have ht3 :
        HasDerivAt (fun t : ℝ ↦
            (y i - f (x i) (θ + t • Pi.single j 1)) ^ 2 / f (x i) (θ + t • Pi.single j 1) ^ 3 *
              paramGrad f (x i) (θ + t • Pi.single j 1) k)
          ((((2 * (y i - f (x i) θ) ^ 1 * (-paramGrad f (x i) θ j)) * paramGrad f (x i) θ k +
              (y i - f (x i) θ) ^ 2 * paramHessian f (x i) θ k j) * f (x i) θ ^ 3 -
            ((y i - f (x i) θ) ^ 2 * paramGrad f (x i) θ k) *
              (3 * f (x i) θ ^ 2 * paramGrad f (x i) θ j)) / (f (x i) θ ^ 3) ^ 2) 0 := by
      convert hnum3.div hden3 (pow_ne_zero 3 hne0) using 1
      · ext t; simp only [Pi.div_apply]; ring
      · simp only [zero_smul, add_zero]
    convert (ht1.neg.add (ht2.const_mul (1 / σ ^ 2))).add (ht3.const_mul (1 / σ ^ 2)) using 1
    field_simp [hne]
    ring
  have hsum := HasDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
  convert hsum.neg using 1
  · ext t
    rw [mlScoreTheta_def]
    simp only [Pi.neg_apply, Finset.sum_apply, Finset.mul_sum, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
  · unfold mlNegHessThetaTheta
    simp only [Matrix.of_apply, ← Finset.sum_neg_distrib, neg_neg]

end ScoreDerivatives

section BartlettIdentity

variable {n p : ℕ} {α Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private lemma integrable_finset_sum_bi {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) P) : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_bi {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_bi s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Fourth-moment assumptions on the relative errors $Z_i = (Y_i - f_i) / f_i$ from the Appendix:
$E[Z_i] = 0$, $E[Z_i^2] = \sigma^2$, $E[Z_i^3] = 0$, $E[Z_i^4] = 3\sigma^4$, with uncorrelated
linear and quadratic fluctuations across distinct observations $i \ne j$. -/
structure IsFourthMomentProportionalError (Z : Fin n → Ω → ℝ) (σ : ℝ) (P : Measure Ω) : Prop where
  integrable_one : ∀ i, Integrable (Z i) P
  integrable_two : ∀ i, Integrable (fun ω ↦ Z i ω ^ 2) P
  integrable_three : ∀ i, Integrable (fun ω ↦ Z i ω ^ 3) P
  integrable_four : ∀ i, Integrable (fun ω ↦ Z i ω ^ 4) P
  integral_one : ∀ i, ∫ ω, Z i ω ∂P = 0
  integral_two : ∀ i, ∫ ω, Z i ω ^ 2 ∂P = σ ^ 2
  integral_three : ∀ i, ∫ ω, Z i ω ^ 3 ∂P = 0
  integral_four : ∀ i, ∫ ω, Z i ω ^ 4 ∂P = 3 * σ ^ 4
  integrable_cross_one_one : ∀ i j, Integrable (fun ω ↦ Z i ω * Z j ω) P
  integrable_cross_two_one : ∀ i j, Integrable (fun ω ↦ Z i ω ^ 2 * Z j ω) P
  integrable_cross_two_two : ∀ i j, Integrable (fun ω ↦ Z i ω ^ 2 * Z j ω ^ 2) P
  integral_cross_one_one : ∀ {i j}, i ≠ j → ∫ ω, Z i ω * Z j ω ∂P = 0
  integral_cross_two_one : ∀ {i j}, i ≠ j → ∫ ω, Z i ω ^ 2 * Z j ω ∂P = 0
  integral_cross_two_two : ∀ {i j}, i ≠ j → ∫ ω, Z i ω ^ 2 * Z j ω ^ 2 ∂P = σ ^ 4

/-- Expected negative $\theta\theta$-Hessian (Appendix):
$E[-\partial^2 l / \partial \theta \partial \theta^T] = (2 + \sigma^{-2}) \mathbf{J}^T \mathbf{J}$.
-/
theorem expected_mlNegHessThetaTheta (f : α → (Fin p → ℝ) → ℝ) (x : Fin n → α)
    (Y : Fin n → Ω → ℝ) (θ : Fin p → ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (hf_ne : ∀ i : Fin n, f (x i) θ ≠ 0)
    {Z : Fin n → Ω → ℝ} (hZ_def : ∀ i ω, Z i ω = (Y i ω - f (x i) θ) / f (x i) θ)
    (hZ : IsFourthMomentProportionalError Z σ P) (j k : Fin p) :
    ∫ ω, mlNegHessThetaTheta f x (fun i ↦ Y i ω) θ σ j k ∂P =
      (2 + σ⁻¹ ^ 2) * ((logJacobian f x θ)ᵀ * logJacobian f x θ) j k := by
  have hterm (i : Fin n) (ω : Ω) :
      (paramHessian f (x i) θ k j / f (x i) θ -
          paramGrad f (x i) θ j * paramGrad f (x i) θ k / f (x i) θ ^ 2) +
        (1 / σ ^ 2) * (paramGrad f (x i) θ j * paramGrad f (x i) θ k / f (x i) θ ^ 2) -
        (1 / σ ^ 2) * (Y i ω - f (x i) θ) *
          (paramHessian f (x i) θ k j / f (x i) θ ^ 2 -
            2 * paramGrad f (x i) θ j * paramGrad f (x i) θ k / f (x i) θ ^ 3) +
        (2 / σ ^ 2) * (Y i ω - f (x i) θ) * paramGrad f (x i) θ j *
          paramGrad f (x i) θ k / f (x i) θ ^ 3 -
        (1 / σ ^ 2) * (Y i ω - f (x i) θ) ^ 2 *
          (paramHessian f (x i) θ k j / f (x i) θ ^ 3 -
            3 * paramGrad f (x i) θ j * paramGrad f (x i) θ k / f (x i) θ ^ 4) =
      ((paramHessian f (x i) θ k j / f (x i) θ -
          paramGrad f (x i) θ j * paramGrad f (x i) θ k / f (x i) θ ^ 2) +
        (1 / σ ^ 2) * (paramGrad f (x i) θ j * paramGrad f (x i) θ k / f (x i) θ ^ 2)) +
      (-((1 / σ ^ 2) * f (x i) θ *
          (paramHessian f (x i) θ k j / f (x i) θ ^ 2 -
            2 * paramGrad f (x i) θ j * paramGrad f (x i) θ k / f (x i) θ ^ 3)) +
        (2 / σ ^ 2) * f (x i) θ * paramGrad f (x i) θ j *
          paramGrad f (x i) θ k / f (x i) θ ^ 3) * Z i ω +
      (-((1 / σ ^ 2) * f (x i) θ ^ 2 *
          (paramHessian f (x i) θ k j / f (x i) θ ^ 3 -
            3 * paramGrad f (x i) θ j * paramGrad f (x i) θ k / f (x i) θ ^ 4))) * Z i ω ^ 2 := by
    have hY : Y i ω - f (x i) θ = f (x i) θ * Z i ω := by
      rw [hZ_def i ω, mul_div_cancel₀ _ (hf_ne i)]
    rw [hY]
    ring
  have hint (i : Fin n) :
      Integrable (fun ω ↦
        (paramHessian f (x i) θ k j / f (x i) θ -
            paramGrad f (x i) θ j * paramGrad f (x i) θ k / f (x i) θ ^ 2) +
          (1 / σ ^ 2) * (paramGrad f (x i) θ j * paramGrad f (x i) θ k / f (x i) θ ^ 2) -
          (1 / σ ^ 2) * (Y i ω - f (x i) θ) *
            (paramHessian f (x i) θ k j / f (x i) θ ^ 2 -
              2 * paramGrad f (x i) θ j * paramGrad f (x i) θ k / f (x i) θ ^ 3) +
          (2 / σ ^ 2) * (Y i ω - f (x i) θ) * paramGrad f (x i) θ j *
            paramGrad f (x i) θ k / f (x i) θ ^ 3 -
          (1 / σ ^ 2) * (Y i ω - f (x i) θ) ^ 2 *
            (paramHessian f (x i) θ k j / f (x i) θ ^ 3 -
              3 * paramGrad f (x i) θ j * paramGrad f (x i) θ k / f (x i) θ ^ 4)) P := by
    simp_rw [hterm i]
    exact ((integrable_const _).add ((hZ.integrable_one i).const_mul _)).add
      ((hZ.integrable_two i).const_mul _)
  unfold mlNegHessThetaTheta
  simp only [Matrix.of_apply]
  rw [integral_finset_sum_bi Finset.univ fun i _ ↦ hint i]
  have heach (i : Fin n) :
      ∫ ω,
        ((paramHessian f (x i) θ k j / f (x i) θ -
            paramGrad f (x i) θ j * paramGrad f (x i) θ k / f (x i) θ ^ 2) +
          (1 / σ ^ 2) * (paramGrad f (x i) θ j * paramGrad f (x i) θ k / f (x i) θ ^ 2) -
          (1 / σ ^ 2) * (Y i ω - f (x i) θ) *
            (paramHessian f (x i) θ k j / f (x i) θ ^ 2 -
              2 * paramGrad f (x i) θ j * paramGrad f (x i) θ k / f (x i) θ ^ 3) +
          (2 / σ ^ 2) * (Y i ω - f (x i) θ) * paramGrad f (x i) θ j *
            paramGrad f (x i) θ k / f (x i) θ ^ 3 -
          (1 / σ ^ 2) * (Y i ω - f (x i) θ) ^ 2 *
            (paramHessian f (x i) θ k j / f (x i) θ ^ 3 -
              3 * paramGrad f (x i) θ j * paramGrad f (x i) θ k / f (x i) θ ^ 4)) ∂P =
      (2 + σ⁻¹ ^ 2) * (logGrad f x θ i j * logGrad f x θ i k) := by
    simp_rw [hterm i]
    have t1 : Integrable (fun ω ↦
        paramHessian f (x i) θ k j / f (x i) θ -
          paramGrad f (x i) θ j * paramGrad f (x i) θ k / f (x i) θ ^ 2 +
          1 / σ ^ 2 * (paramGrad f (x i) θ j * paramGrad f (x i) θ k / f (x i) θ ^ 2)) P :=
      integrable_const _
    have t2 := (hZ.integrable_one i).const_mul
      (-(1 / σ ^ 2 * f (x i) θ *
        (paramHessian f (x i) θ k j / f (x i) θ ^ 2 -
          2 * paramGrad f (x i) θ j * paramGrad f (x i) θ k / f (x i) θ ^ 3)) +
        2 / σ ^ 2 * f (x i) θ * paramGrad f (x i) θ j * paramGrad f (x i) θ k / f (x i) θ ^ 3)
    have t3 := (hZ.integrable_two i).const_mul
      (-(1 / σ ^ 2 * f (x i) θ ^ 2 *
        (paramHessian f (x i) θ k j / f (x i) θ ^ 3 -
          3 * paramGrad f (x i) θ j * paramGrad f (x i) θ k / f (x i) θ ^ 4)))
    have t12 : Integrable (fun ω ↦
        (paramHessian f (x i) θ k j / f (x i) θ -
          paramGrad f (x i) θ j * paramGrad f (x i) θ k / f (x i) θ ^ 2 +
          1 / σ ^ 2 * (paramGrad f (x i) θ j * paramGrad f (x i) θ k / f (x i) θ ^ 2)) +
        (-(1 / σ ^ 2 * f (x i) θ *
          (paramHessian f (x i) θ k j / f (x i) θ ^ 2 -
            2 * paramGrad f (x i) θ j * paramGrad f (x i) θ k / f (x i) θ ^ 3)) +
          2 / σ ^ 2 * f (x i) θ * paramGrad f (x i) θ j * paramGrad f (x i) θ k / f (x i) θ ^ 3) *
          Z i ω) P := t1.add t2
    rw [integral_add t12 t3, integral_add t1 t2,
      integral_const, integral_const_mul, integral_const_mul,
      hZ.integral_one i, hZ.integral_two i]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, mul_zero, add_zero]
    rw [logGrad_def, logGrad_def]
    have hne := hf_ne i
    field_simp [hne, hσ]
    ring
  simp_rw [heach]
  simp only [logJacobian_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]

/-- Expected negative $\theta\sigma$-Hessian (Appendix):
$E[-\partial^2 l / \partial \theta_k \partial \sigma] = \frac{2}{\sigma}\sum_{i=1}^n J_{ik}$. -/
theorem expected_mlNegHessThetaSigma (f : α → (Fin p → ℝ) → ℝ) (x : Fin n → α)
    (Y : Fin n → Ω → ℝ) (θ : Fin p → ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    {Z : Fin n → Ω → ℝ} (hZ_def : ∀ i ω, Z i ω = (Y i ω - f (x i) θ) / f (x i) θ)
    (hZ : IsFourthMomentProportionalError Z σ P) (k : Fin p) :
    ∫ ω, mlNegHessThetaSigma f x (fun i ↦ Y i ω) θ σ k ∂P =
      (2 / σ) * ∑ i : Fin n, logGrad f x θ i k := by
  unfold mlNegHessThetaSigma
  simp_rw [← hZ_def]
  have hint1 : Integrable (fun ω ↦ ∑ i : Fin n, Z i ω * logGrad f x θ i k) P :=
    integrable_finset_sum_bi Finset.univ fun i _ ↦ (hZ.integrable_one i).mul_const _
  have hint2 : Integrable (fun ω ↦ ∑ i : Fin n, Z i ω ^ 2 * logGrad f x θ i k) P :=
    integrable_finset_sum_bi Finset.univ fun i _ ↦ (hZ.integrable_two i).mul_const _
  rw [integral_add (hint1.const_mul (2 / σ ^ 3)) (hint2.const_mul (2 / σ ^ 3)),
    integral_const_mul, integral_const_mul,
    integral_finset_sum_bi (f := fun i ω ↦ Z i ω * logGrad f x θ i k) Finset.univ
      fun i _ ↦ (hZ.integrable_one i).mul_const _,
    integral_finset_sum_bi (f := fun i ω ↦ Z i ω ^ 2 * logGrad f x θ i k) Finset.univ
      fun i _ ↦ (hZ.integrable_two i).mul_const _]
  simp_rw [integral_mul_const, hZ.integral_one, hZ.integral_two, zero_mul, Finset.sum_const_zero,
    mul_zero, zero_add]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  field_simp [hσ]

/-- Expected negative $\sigma\sigma$-Hessian (Appendix):
$E[-\partial^2 l / \partial \sigma^2] = \frac{2n}{\sigma^2}$. -/
theorem expected_mlNegHessSigmaSigma (f : α → (Fin p → ℝ) → ℝ) (x : Fin n → α)
    (Y : Fin n → Ω → ℝ) (θ : Fin p → ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    {Z : Fin n → Ω → ℝ} (hZ_def : ∀ i ω, Z i ω = (Y i ω - f (x i) θ) / f (x i) θ)
    (hZ : IsFourthMomentProportionalError Z σ P) :
    ∫ ω, mlNegHessSigmaSigma f x (fun i ↦ Y i ω) θ σ ∂P = 2 * (n : ℝ) / σ ^ 2 := by
  unfold mlNegHessSigmaSigma
  simp_rw [← hZ_def]
  have h2 :=
    (integrable_finset_sum_bi Finset.univ fun i _ ↦ hZ.integrable_two i).const_mul (3 / σ ^ 4)
  rw [integral_add (integrable_const _) h2, integral_const, integral_const_mul,
    integral_finset_sum_bi Finset.univ fun i _ ↦ hZ.integrable_two i]
  simp_rw [hZ.integral_two, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  field_simp [hσ]
  ring

private lemma mlScoreTheta_eq_sum_Z (f : α → (Fin p → ℝ) → ℝ) (x : Fin n → α)
    (y : Fin n → ℝ) (θ : Fin p → ℝ) (σ : ℝ) (hf_ne : ∀ i : Fin n, f (x i) θ ≠ 0)
    (z : Fin n → ℝ) (hz : ∀ i, z i = (y i - f (x i) θ) / f (x i) θ) (k : Fin p) :
    mlScoreTheta f x y θ σ k =
      ∑ i : Fin n, ((1 / σ ^ 2) * z i + (1 / σ ^ 2) * z i ^ 2 - 1) * logGrad f x θ i k := by
  rw [mlScoreTheta_def]
  simp_rw [logGrad_def]
  simp only [Finset.mul_sum]
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hy : y i - f (x i) θ = f (x i) θ * z i := by
    rw [hz i, mul_div_cancel₀ _ (hf_ne i)]
  rw [hy]
  have hne := hf_ne i
  field_simp [hne]
  ring

private lemma mlScoreSigma_eq_sum_Z (f : α → (Fin p → ℝ) → ℝ) (x : Fin n → α)
    (y : Fin n → ℝ) (θ : Fin p → ℝ) (σ : ℝ) (hf_ne : ∀ i : Fin n, f (x i) θ ≠ 0)
    (z : Fin n → ℝ) (hz : ∀ i, z i = (y i - f (x i) θ) / f (x i) θ) :
    mlScoreSigma f x y θ σ =
      ∑ i : Fin n, ((1 / σ ^ 3) * z i ^ 2 - 1 / σ) := by
  rw [mlScoreSigma_def]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Finset.mul_sum]
  have hsum :
      ∑ i : Fin n, (1 / σ ^ 3) * ((y i - f (x i) θ) ^ 2 / f (x i) θ ^ 2) =
        ∑ i : Fin n, (1 / σ ^ 3) * z i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hy : y i - f (x i) θ = f (x i) θ * z i := by
      rw [hz i, mul_div_cancel₀ _ (hf_ne i)]
    rw [hy]
    have hne := hf_ne i
    field_simp [hne]
  rw [hsum]
  ring

/-- Unbiasedness of the ML $\theta$-score equation: $E[\partial l / \partial \theta_k] = 0$. -/
theorem integral_mlScoreTheta_eq_zero (f : α → (Fin p → ℝ) → ℝ) (x : Fin n → α)
    (Y : Fin n → Ω → ℝ) (θ : Fin p → ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (hf_ne : ∀ i : Fin n, f (x i) θ ≠ 0)
    {Z : Fin n → Ω → ℝ} (hZ_def : ∀ i ω, Z i ω = (Y i ω - f (x i) θ) / f (x i) θ)
    (hZ : IsFourthMomentProportionalError Z σ P) (k : Fin p) :
    ∫ ω, mlScoreTheta f x (fun i ↦ Y i ω) θ σ k ∂P = 0 := by
  have hrew (ω : Ω) :
      mlScoreTheta f x (fun i ↦ Y i ω) θ σ k =
        ∑ i : Fin n, ((1 / σ ^ 2) * Z i ω + (1 / σ ^ 2) * Z i ω ^ 2 - 1) * logGrad f x θ i k :=
    mlScoreTheta_eq_sum_Z f x (fun i ↦ Y i ω) θ σ hf_ne (fun i ↦ Z i ω) (fun i ↦ hZ_def i ω) k
  simp_rw [hrew]
  have hint (i : Fin n) :
      Integrable
        (fun ω ↦ ((1 / σ ^ 2) * Z i ω + (1 / σ ^ 2) * Z i ω ^ 2 - 1) * logGrad f x θ i k) P :=
    (((hZ.integrable_one i).const_mul _).add ((hZ.integrable_two i).const_mul _)).sub
      (integrable_const _) |>.mul_const _
  rw [integral_finset_sum_bi Finset.univ fun i _ ↦ hint i]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hsub :
      Integrable (fun ω ↦ (1 / σ ^ 2) * Z i ω + (1 / σ ^ 2) * Z i ω ^ 2) P :=
    ((hZ.integrable_one i).const_mul _).add ((hZ.integrable_two i).const_mul _)
  rw [integral_mul_const, integral_sub hsub (integrable_const _),
    integral_add ((hZ.integrable_one i).const_mul _) ((hZ.integrable_two i).const_mul _),
    integral_const_mul, integral_const_mul, integral_const,
    hZ.integral_one i, hZ.integral_two i]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  field_simp [hσ]
  ring

/-- Unbiasedness of the ML $\sigma$-score equation: $E[\partial l / \partial \sigma] = 0$. -/
theorem integral_mlScoreSigma_eq_zero (f : α → (Fin p → ℝ) → ℝ) (x : Fin n → α)
    (Y : Fin n → Ω → ℝ) (θ : Fin p → ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (hf_ne : ∀ i : Fin n, f (x i) θ ≠ 0)
    {Z : Fin n → Ω → ℝ} (hZ_def : ∀ i ω, Z i ω = (Y i ω - f (x i) θ) / f (x i) θ)
    (hZ : IsFourthMomentProportionalError Z σ P) :
    ∫ ω, mlScoreSigma f x (fun i ↦ Y i ω) θ σ ∂P = 0 := by
  have hrew (ω : Ω) :
      mlScoreSigma f x (fun i ↦ Y i ω) θ σ =
        ∑ i : Fin n, ((1 / σ ^ 3) * Z i ω ^ 2 - 1 / σ) :=
    mlScoreSigma_eq_sum_Z f x (fun i ↦ Y i ω) θ σ hf_ne (fun i ↦ Z i ω) (fun i ↦ hZ_def i ω)
  simp_rw [hrew]
  have hint (i : Fin n) : Integrable (fun ω ↦ (1 / σ ^ 3) * Z i ω ^ 2 - 1 / σ) P :=
    ((hZ.integrable_two i).const_mul _).sub (integrable_const _)
  rw [integral_finset_sum_bi Finset.univ fun i _ ↦ hint i]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [integral_sub ((hZ.integrable_two i).const_mul _) (integrable_const _),
    integral_const_mul, integral_const, hZ.integral_two i]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  field_simp [hσ]
  ring

/-- Covariance of the ML $\theta$-score vector (Appendix):
$\mathrm{Cov}(\partial l / \partial \theta) = (2 + \sigma^{-2}) \mathbf{J}^T \mathbf{J}$. -/
theorem cov_mlScoreTheta (f : α → (Fin p → ℝ) → ℝ) (x : Fin n → α)
    (Y : Fin n → Ω → ℝ) (θ : Fin p → ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (hf_ne : ∀ i : Fin n, f (x i) θ ≠ 0)
    {Z : Fin n → Ω → ℝ} (hZ_def : ∀ i ω, Z i ω = (Y i ω - f (x i) θ) / f (x i) θ)
    (hZ : IsFourthMomentProportionalError Z σ P) (j k : Fin p) :
    ∫ ω, mlScoreTheta f x (fun i ↦ Y i ω) θ σ j * mlScoreTheta f x (fun i ↦ Y i ω) θ σ k ∂P =
      (2 + σ⁻¹ ^ 2) * ((logJacobian f x θ)ᵀ * logJacobian f x θ) j k := by
  let g (i : Fin n) (ω : Ω) : ℝ := (1 / σ ^ 2) * Z i ω + (1 / σ ^ 2) * Z i ω ^ 2 - 1
  have hg_int (i : Fin n) : Integrable (g i) P :=
    (((hZ.integrable_one i).const_mul _).add ((hZ.integrable_two i).const_mul _)).sub
      (integrable_const _)
  have hg_mean (i : Fin n) : ∫ ω, g i ω ∂P = 0 := by
    have hsub : Integrable (fun ω ↦ (1 / σ ^ 2) * Z i ω + (1 / σ ^ 2) * Z i ω ^ 2) P :=
      ((hZ.integrable_one i).const_mul _).add ((hZ.integrable_two i).const_mul _)
    dsimp only [g]
    rw [integral_sub hsub (integrable_const _),
      integral_add ((hZ.integrable_one i).const_mul _) ((hZ.integrable_two i).const_mul _),
      integral_const_mul, integral_const_mul, integral_const,
      hZ.integral_one i, hZ.integral_two i]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    field_simp [hσ]
    ring
  have hg_diag_int (i : Fin n) : Integrable (fun ω ↦ g i ω * g i ω) P := by
    have hexp (ω : Ω) :
        g i ω * g i ω =
          (1 / σ ^ 4) * Z i ω ^ 4 + (2 / σ ^ 4) * Z i ω ^ 3 +
            (1 / σ ^ 4 - 2 / σ ^ 2) * Z i ω ^ 2 - (2 / σ ^ 2) * Z i ω + 1 := by
      dsimp only [g]; ring
    simp_rw [hexp]
    exact (((((hZ.integrable_four i).const_mul _).add ((hZ.integrable_three i).const_mul _)).add
      ((hZ.integrable_two i).const_mul _)).sub ((hZ.integrable_one i).const_mul _)).add
      (integrable_const _)
  have hg_diag (i : Fin n) : ∫ ω, g i ω * g i ω ∂P = 2 + σ⁻¹ ^ 2 := by
    have hexp (ω : Ω) :
        g i ω * g i ω =
          (1 / σ ^ 4) * Z i ω ^ 4 + (2 / σ ^ 4) * Z i ω ^ 3 +
            (1 / σ ^ 4 - 2 / σ ^ 2) * Z i ω ^ 2 - (2 / σ ^ 2) * Z i ω + 1 := by
      dsimp only [g]; ring
    simp_rw [hexp]
    have i4 := (hZ.integrable_four i).const_mul (1 / σ ^ 4)
    have i3 := (hZ.integrable_three i).const_mul (2 / σ ^ 4)
    have i2 := (hZ.integrable_two i).const_mul (1 / σ ^ 4 - 2 / σ ^ 2)
    have i1 := (hZ.integrable_one i).const_mul (2 / σ ^ 2)
    have i43 : Integrable (fun ω ↦
        (1 / σ ^ 4) * Z i ω ^ 4 + (2 / σ ^ 4) * Z i ω ^ 3) P := i4.add i3
    have i432 : Integrable (fun ω ↦
        (1 / σ ^ 4) * Z i ω ^ 4 + (2 / σ ^ 4) * Z i ω ^ 3 +
          (1 / σ ^ 4 - 2 / σ ^ 2) * Z i ω ^ 2) P := i43.add i2
    have i4321 : Integrable (fun ω ↦
        (1 / σ ^ 4) * Z i ω ^ 4 + (2 / σ ^ 4) * Z i ω ^ 3 +
          (1 / σ ^ 4 - 2 / σ ^ 2) * Z i ω ^ 2 - (2 / σ ^ 2) * Z i ω) P := i432.sub i1
    rw [integral_add i4321 (integrable_const _), integral_sub i432 i1, integral_add i43 i2,
      integral_add i4 i3, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const, hZ.integral_four i, hZ.integral_three i,
      hZ.integral_two i, hZ.integral_one i]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    field_simp [hσ]
    ring
  have hg_off_int (i₁ i₂ : Fin n) : Integrable (fun ω ↦ g i₁ ω * g i₂ ω) P := by
    have hexp (ω : Ω) :
        g i₁ ω * g i₂ ω =
          (1 / σ ^ 4) * (Z i₁ ω ^ 2 * Z i₂ ω ^ 2) + (1 / σ ^ 4) * (Z i₁ ω ^ 2 * Z i₂ ω) +
            (1 / σ ^ 4) * (Z i₂ ω ^ 2 * Z i₁ ω) + (1 / σ ^ 4) * (Z i₁ ω * Z i₂ ω) -
            (1 / σ ^ 2) * Z i₁ ω ^ 2 - (1 / σ ^ 2) * Z i₂ ω ^ 2 -
            (1 / σ ^ 2) * Z i₁ ω - (1 / σ ^ 2) * Z i₂ ω + 1 := by
      dsimp only [g]; ring
    simp_rw [hexp]
    exact (((((((((hZ.integrable_cross_two_two i₁ i₂).const_mul _).add
      ((hZ.integrable_cross_two_one i₁ i₂).const_mul _)).add
      ((hZ.integrable_cross_two_one i₂ i₁).const_mul _)).add
      ((hZ.integrable_cross_one_one i₁ i₂).const_mul _)).sub
      ((hZ.integrable_two i₁).const_mul _)).sub
      ((hZ.integrable_two i₂).const_mul _)).sub
      ((hZ.integrable_one i₁).const_mul _)).sub
      ((hZ.integrable_one i₂).const_mul _)).add (integrable_const _)
  have hg_off {i₁ i₂ : Fin n} (hne : i₁ ≠ i₂) : ∫ ω, g i₁ ω * g i₂ ω ∂P = 0 := by
    have hexp (ω : Ω) :
        g i₁ ω * g i₂ ω =
          (1 / σ ^ 4) * (Z i₁ ω ^ 2 * Z i₂ ω ^ 2) + (1 / σ ^ 4) * (Z i₁ ω ^ 2 * Z i₂ ω) +
            (1 / σ ^ 4) * (Z i₂ ω ^ 2 * Z i₁ ω) + (1 / σ ^ 4) * (Z i₁ ω * Z i₂ ω) -
            (1 / σ ^ 2) * Z i₁ ω ^ 2 - (1 / σ ^ 2) * Z i₂ ω ^ 2 -
            (1 / σ ^ 2) * Z i₁ ω - (1 / σ ^ 2) * Z i₂ ω + 1 := by
      dsimp only [g]; ring
    simp_rw [hexp]
    have t1 := (hZ.integrable_cross_two_two i₁ i₂).const_mul (1 / σ ^ 4)
    have t2 := (hZ.integrable_cross_two_one i₁ i₂).const_mul (1 / σ ^ 4)
    have t3 := (hZ.integrable_cross_two_one i₂ i₁).const_mul (1 / σ ^ 4)
    have t4 := (hZ.integrable_cross_one_one i₁ i₂).const_mul (1 / σ ^ 4)
    have t5 := (hZ.integrable_two i₁).const_mul (1 / σ ^ 2)
    have t6 := (hZ.integrable_two i₂).const_mul (1 / σ ^ 2)
    have t7 := (hZ.integrable_one i₁).const_mul (1 / σ ^ 2)
    have t8 := (hZ.integrable_one i₂).const_mul (1 / σ ^ 2)
    have s12 : Integrable (fun ω ↦
        (1 / σ ^ 4) * (Z i₁ ω ^ 2 * Z i₂ ω ^ 2) + (1 / σ ^ 4) * (Z i₁ ω ^ 2 * Z i₂ ω)) P :=
      t1.add t2
    have s123 : Integrable (fun ω ↦
        (1 / σ ^ 4) * (Z i₁ ω ^ 2 * Z i₂ ω ^ 2) + (1 / σ ^ 4) * (Z i₁ ω ^ 2 * Z i₂ ω) +
          (1 / σ ^ 4) * (Z i₂ ω ^ 2 * Z i₁ ω)) P := s12.add t3
    have s1234 : Integrable (fun ω ↦
        (1 / σ ^ 4) * (Z i₁ ω ^ 2 * Z i₂ ω ^ 2) + (1 / σ ^ 4) * (Z i₁ ω ^ 2 * Z i₂ ω) +
          (1 / σ ^ 4) * (Z i₂ ω ^ 2 * Z i₁ ω) + (1 / σ ^ 4) * (Z i₁ ω * Z i₂ ω)) P :=
      s123.add t4
    have s12345 : Integrable (fun ω ↦
        (1 / σ ^ 4) * (Z i₁ ω ^ 2 * Z i₂ ω ^ 2) + (1 / σ ^ 4) * (Z i₁ ω ^ 2 * Z i₂ ω) +
          (1 / σ ^ 4) * (Z i₂ ω ^ 2 * Z i₁ ω) + (1 / σ ^ 4) * (Z i₁ ω * Z i₂ ω) -
          (1 / σ ^ 2) * Z i₁ ω ^ 2) P := s1234.sub t5
    have s123456 : Integrable (fun ω ↦
        (1 / σ ^ 4) * (Z i₁ ω ^ 2 * Z i₂ ω ^ 2) + (1 / σ ^ 4) * (Z i₁ ω ^ 2 * Z i₂ ω) +
          (1 / σ ^ 4) * (Z i₂ ω ^ 2 * Z i₁ ω) + (1 / σ ^ 4) * (Z i₁ ω * Z i₂ ω) -
          (1 / σ ^ 2) * Z i₁ ω ^ 2 - (1 / σ ^ 2) * Z i₂ ω ^ 2) P := s12345.sub t6
    have s1234567 : Integrable (fun ω ↦
        (1 / σ ^ 4) * (Z i₁ ω ^ 2 * Z i₂ ω ^ 2) + (1 / σ ^ 4) * (Z i₁ ω ^ 2 * Z i₂ ω) +
          (1 / σ ^ 4) * (Z i₂ ω ^ 2 * Z i₁ ω) + (1 / σ ^ 4) * (Z i₁ ω * Z i₂ ω) -
          (1 / σ ^ 2) * Z i₁ ω ^ 2 - (1 / σ ^ 2) * Z i₂ ω ^ 2 -
          (1 / σ ^ 2) * Z i₁ ω) P := s123456.sub t7
    have s12345678 : Integrable (fun ω ↦
        (1 / σ ^ 4) * (Z i₁ ω ^ 2 * Z i₂ ω ^ 2) + (1 / σ ^ 4) * (Z i₁ ω ^ 2 * Z i₂ ω) +
          (1 / σ ^ 4) * (Z i₂ ω ^ 2 * Z i₁ ω) + (1 / σ ^ 4) * (Z i₁ ω * Z i₂ ω) -
          (1 / σ ^ 2) * Z i₁ ω ^ 2 - (1 / σ ^ 2) * Z i₂ ω ^ 2 -
          (1 / σ ^ 2) * Z i₁ ω - (1 / σ ^ 2) * Z i₂ ω) P := s1234567.sub t8
    rw [integral_add s12345678 (integrable_const _), integral_sub s1234567 t8,
      integral_sub s123456 t7, integral_sub s12345 t6, integral_sub s1234 t5,
      integral_add s123 t4, integral_add s12 t3, integral_add t1 t2,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const, hZ.integral_cross_two_two hne,
      hZ.integral_cross_two_one hne, hZ.integral_cross_two_one hne.symm,
      hZ.integral_cross_one_one hne, hZ.integral_two i₁, hZ.integral_two i₂,
      hZ.integral_one i₁, hZ.integral_one i₂]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    field_simp [hσ]
    ring
  have hexp (ω : Ω) :
      mlScoreTheta f x (fun i ↦ Y i ω) θ σ j * mlScoreTheta f x (fun i ↦ Y i ω) θ σ k =
        ∑ i₁ : Fin n, ∑ i₂ : Fin n,
          (logGrad f x θ i₁ j * logGrad f x θ i₂ k) * (g i₁ ω * g i₂ ω) := by
    rw [mlScoreTheta_eq_sum_Z f x (fun i ↦ Y i ω) θ σ hf_ne (fun i ↦ Z i ω) (fun i ↦ hZ_def i ω) j,
      mlScoreTheta_eq_sum_Z f x (fun i ↦ Y i ω) θ σ hf_ne (fun i ↦ Z i ω) (fun i ↦ hZ_def i ω) k]
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ ?_
    dsimp only [g]; ring
  simp_rw [hexp]
  rw [integral_finset_sum_bi Finset.univ fun i₁ _ ↦
    integrable_finset_sum_bi Finset.univ fun i₂ _ ↦ (hg_off_int i₁ i₂).const_mul _]
  have hdiag :
      ∑ i₁ : Fin n, ∫ ω, ∑ i₂ : Fin n,
          (logGrad f x θ i₁ j * logGrad f x θ i₂ k) * (g i₁ ω * g i₂ ω) ∂P =
        ∑ i : Fin n, (logGrad f x θ i j * logGrad f x θ i k) * (2 + σ⁻¹ ^ 2) := by
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [integral_finset_sum_bi Finset.univ fun i₂ _ ↦ (hg_off_int i₁ i₂).const_mul _,
      Finset.sum_eq_single i₁]
    · rw [integral_const_mul, hg_diag i₁]
    · intro i₂ _ hne
      rw [integral_const_mul, hg_off hne.symm, mul_zero]
    · intro hi; exact (hi (Finset.mem_univ i₁)).elim
  rw [hdiag]
  simp only [logJacobian_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Covariance between $\partial l / \partial \theta_k$ and $\partial l / \partial \sigma$
(Appendix):
$\mathrm{Cov}(\partial l / \partial \theta_k, \partial l / \partial \sigma) =
\frac{2}{\sigma}\sum_{i=1}^n J_{ik}$. -/
theorem cov_mlScoreTheta_mlScoreSigma (f : α → (Fin p → ℝ) → ℝ) (x : Fin n → α)
    (Y : Fin n → Ω → ℝ) (θ : Fin p → ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (hf_ne : ∀ i : Fin n, f (x i) θ ≠ 0)
    {Z : Fin n → Ω → ℝ} (hZ_def : ∀ i ω, Z i ω = (Y i ω - f (x i) θ) / f (x i) θ)
    (hZ : IsFourthMomentProportionalError Z σ P) (k : Fin p) :
    ∫ ω, mlScoreTheta f x (fun i ↦ Y i ω) θ σ k * mlScoreSigma f x (fun i ↦ Y i ω) θ σ ∂P =
      (2 / σ) * ∑ i : Fin n, logGrad f x θ i k := by
  let g (i : Fin n) (ω : Ω) : ℝ := (1 / σ ^ 2) * Z i ω + (1 / σ ^ 2) * Z i ω ^ 2 - 1
  let h (i : Fin n) (ω : Ω) : ℝ := (1 / σ ^ 3) * Z i ω ^ 2 - 1 / σ
  have hgh_int (i₁ i₂ : Fin n) : Integrable (fun ω ↦ g i₁ ω * h i₂ ω) P := by
    have hexp (ω : Ω) :
        g i₁ ω * h i₂ ω =
          (1 / σ ^ 5) * (Z i₂ ω ^ 2 * Z i₁ ω) + (1 / σ ^ 5) * (Z i₁ ω ^ 2 * Z i₂ ω ^ 2) -
            (1 / σ ^ 3) * Z i₂ ω ^ 2 - (1 / σ ^ 3) * Z i₁ ω -
            (1 / σ ^ 3) * Z i₁ ω ^ 2 + 1 / σ := by
      dsimp only [g, h]; ring
    simp_rw [hexp]
    exact ((((((hZ.integrable_cross_two_one i₂ i₁).const_mul _).add
      ((hZ.integrable_cross_two_two i₁ i₂).const_mul _)).sub
      ((hZ.integrable_two i₂).const_mul _)).sub
      ((hZ.integrable_one i₁).const_mul _)).sub
      ((hZ.integrable_two i₁).const_mul _)).add (integrable_const _)
  have hgh_diag (i : Fin n) : ∫ ω, g i ω * h i ω ∂P = 2 / σ := by
    have hexp (ω : Ω) :
        g i ω * h i ω =
          (1 / σ ^ 5) * Z i ω ^ 4 + (1 / σ ^ 5) * Z i ω ^ 3 -
            (2 / σ ^ 3) * Z i ω ^ 2 - (1 / σ ^ 3) * Z i ω + 1 / σ := by
      dsimp only [g, h]; ring
    simp_rw [hexp]
    have t1 := (hZ.integrable_four i).const_mul (1 / σ ^ 5)
    have t2 := (hZ.integrable_three i).const_mul (1 / σ ^ 5)
    have t3 := (hZ.integrable_two i).const_mul (2 / σ ^ 3)
    have t4 := (hZ.integrable_one i).const_mul (1 / σ ^ 3)
    have t1234 : Integrable (fun ω ↦
        (1 / σ ^ 5) * Z i ω ^ 4 + (1 / σ ^ 5) * Z i ω ^ 3 -
          (2 / σ ^ 3) * Z i ω ^ 2 - (1 / σ ^ 3) * Z i ω) P := ((t1.add t2).sub t3).sub t4
    have h1234 :
        ∫ ω, ((1 / σ ^ 5) * Z i ω ^ 4 + (1 / σ ^ 5) * Z i ω ^ 3 -
          (2 / σ ^ 3) * Z i ω ^ 2 - (1 / σ ^ 3) * Z i ω) ∂P =
        (1 / σ ^ 5) * (3 * σ ^ 4) + (1 / σ ^ 5) * 0 - (2 / σ ^ 3) * σ ^ 2 - (1 / σ ^ 3) * 0 := by
      rw [integral_sub _ t4, integral_sub _ t3, integral_add t1 t2,
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
        hZ.integral_four i, hZ.integral_three i, hZ.integral_two i, hZ.integral_one i]
      · exact t1.add t2
      · exact (t1.add t2).sub t3
    rw [integral_add t1234 (integrable_const _), h1234, integral_const]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    field_simp [hσ]
    ring
  have hgh_off {i₁ i₂ : Fin n} (hne : i₁ ≠ i₂) : ∫ ω, g i₁ ω * h i₂ ω ∂P = 0 := by
    have hexp (ω : Ω) :
        g i₁ ω * h i₂ ω =
          (1 / σ ^ 5) * (Z i₂ ω ^ 2 * Z i₁ ω) + (1 / σ ^ 5) * (Z i₁ ω ^ 2 * Z i₂ ω ^ 2) -
            (1 / σ ^ 3) * Z i₂ ω ^ 2 - (1 / σ ^ 3) * Z i₁ ω -
            (1 / σ ^ 3) * Z i₁ ω ^ 2 + 1 / σ := by
      dsimp only [g, h]; ring
    simp_rw [hexp]
    have t1 := (hZ.integrable_cross_two_one i₂ i₁).const_mul (1 / σ ^ 5)
    have t2 := (hZ.integrable_cross_two_two i₁ i₂).const_mul (1 / σ ^ 5)
    have t3 := (hZ.integrable_two i₂).const_mul (1 / σ ^ 3)
    have t4 := (hZ.integrable_one i₁).const_mul (1 / σ ^ 3)
    have t5 := (hZ.integrable_two i₁).const_mul (1 / σ ^ 3)
    have t12345 : Integrable (fun ω ↦
        (1 / σ ^ 5) * (Z i₂ ω ^ 2 * Z i₁ ω) + (1 / σ ^ 5) * (Z i₁ ω ^ 2 * Z i₂ ω ^ 2) -
          (1 / σ ^ 3) * Z i₂ ω ^ 2 - (1 / σ ^ 3) * Z i₁ ω - (1 / σ ^ 3) * Z i₁ ω ^ 2) P :=
      (((t1.add t2).sub t3).sub t4).sub t5
    have h12345 :
        ∫ ω, ((1 / σ ^ 5) * (Z i₂ ω ^ 2 * Z i₁ ω) + (1 / σ ^ 5) * (Z i₁ ω ^ 2 * Z i₂ ω ^ 2) -
          (1 / σ ^ 3) * Z i₂ ω ^ 2 - (1 / σ ^ 3) * Z i₁ ω - (1 / σ ^ 3) * Z i₁ ω ^ 2) ∂P =
        (1 / σ ^ 5) * 0 + (1 / σ ^ 5) * σ ^ 4 -
          (1 / σ ^ 3) * σ ^ 2 - (1 / σ ^ 3) * 0 - (1 / σ ^ 3) * σ ^ 2 := by
      rw [integral_sub _ t5, integral_sub _ t4, integral_sub _ t3, integral_add t1 t2,
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
        integral_const_mul, hZ.integral_cross_two_one hne.symm, hZ.integral_cross_two_two hne,
        hZ.integral_two i₂, hZ.integral_one i₁, hZ.integral_two i₁]
      · exact t1.add t2
      · exact (t1.add t2).sub t3
      · exact ((t1.add t2).sub t3).sub t4
    rw [integral_add t12345 (integrable_const _), h12345, integral_const]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    field_simp [hσ]
    ring
  have hexp (ω : Ω) :
      mlScoreTheta f x (fun i ↦ Y i ω) θ σ k * mlScoreSigma f x (fun i ↦ Y i ω) θ σ =
        ∑ i₁ : Fin n, ∑ i₂ : Fin n, logGrad f x θ i₁ k * (g i₁ ω * h i₂ ω) := by
    rw [mlScoreTheta_eq_sum_Z f x (fun i ↦ Y i ω) θ σ hf_ne (fun i ↦ Z i ω) (fun i ↦ hZ_def i ω) k,
      mlScoreSigma_eq_sum_Z f x (fun i ↦ Y i ω) θ σ hf_ne (fun i ↦ Z i ω) (fun i ↦ hZ_def i ω),
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
    dsimp only [g, h]; ring
  simp_rw [hexp]
  rw [integral_finset_sum_bi Finset.univ fun i₁ _ ↦
    integrable_finset_sum_bi Finset.univ fun i₂ _ ↦ (hgh_int i₁ i₂).const_mul _]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  rw [integral_finset_sum_bi Finset.univ fun i₂ _ ↦ (hgh_int i₁ i₂).const_mul _,
    Finset.sum_eq_single i₁]
  · rw [integral_const_mul, hgh_diag i₁, mul_comm]
  · intro i₂ _ hne
    rw [integral_const_mul, hgh_off hne.symm, mul_zero]
  · intro hi; exact (hi (Finset.mem_univ i₁)).elim

/-- Variance of $\partial l / \partial \sigma$ (Appendix):
$\mathrm{Var}(\partial l / \partial \sigma) = \frac{2n}{\sigma^2}$. -/
theorem var_mlScoreSigma (f : α → (Fin p → ℝ) → ℝ) (x : Fin n → α)
    (Y : Fin n → Ω → ℝ) (θ : Fin p → ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (hf_ne : ∀ i : Fin n, f (x i) θ ≠ 0)
    {Z : Fin n → Ω → ℝ} (hZ_def : ∀ i ω, Z i ω = (Y i ω - f (x i) θ) / f (x i) θ)
    (hZ : IsFourthMomentProportionalError Z σ P) :
    ∫ ω, mlScoreSigma f x (fun i ↦ Y i ω) θ σ ^ 2 ∂P = 2 * (n : ℝ) / σ ^ 2 := by
  let h (i : Fin n) (ω : Ω) : ℝ := (1 / σ ^ 3) * Z i ω ^ 2 - 1 / σ
  have hh_int (i₁ i₂ : Fin n) : Integrable (fun ω ↦ h i₁ ω * h i₂ ω) P := by
    have hexp (ω : Ω) :
        h i₁ ω * h i₂ ω =
          (1 / σ ^ 6) * (Z i₁ ω ^ 2 * Z i₂ ω ^ 2) - (1 / σ ^ 4) * Z i₁ ω ^ 2 -
            (1 / σ ^ 4) * Z i₂ ω ^ 2 + 1 / σ ^ 2 := by
      dsimp only [h]; ring
    simp_rw [hexp]
    exact ((((hZ.integrable_cross_two_two i₁ i₂).const_mul _).sub
      ((hZ.integrable_two i₁).const_mul _)).sub
      ((hZ.integrable_two i₂).const_mul _)).add (integrable_const _)
  have hh_diag (i : Fin n) : ∫ ω, h i ω * h i ω ∂P = 2 / σ ^ 2 := by
    have hexp (ω : Ω) :
        h i ω * h i ω =
          (1 / σ ^ 6) * Z i ω ^ 4 - (2 / σ ^ 4) * Z i ω ^ 2 + 1 / σ ^ 2 := by
      dsimp only [h]; ring
    simp_rw [hexp]
    have t1 := (hZ.integrable_four i).const_mul (1 / σ ^ 6)
    have t2 := (hZ.integrable_two i).const_mul (2 / σ ^ 4)
    have t12 : Integrable (fun ω ↦ (1 / σ ^ 6) * Z i ω ^ 4 - (2 / σ ^ 4) * Z i ω ^ 2) P :=
      t1.sub t2
    rw [integral_add t12 (integrable_const _), integral_sub t1 t2,
      integral_const_mul, integral_const_mul, integral_const,
      hZ.integral_four i, hZ.integral_two i]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    field_simp [hσ]
    ring
  have hh_off {i₁ i₂ : Fin n} (hne : i₁ ≠ i₂) : ∫ ω, h i₁ ω * h i₂ ω ∂P = 0 := by
    have hexp (ω : Ω) :
        h i₁ ω * h i₂ ω =
          (1 / σ ^ 6) * (Z i₁ ω ^ 2 * Z i₂ ω ^ 2) - (1 / σ ^ 4) * Z i₁ ω ^ 2 -
            (1 / σ ^ 4) * Z i₂ ω ^ 2 + 1 / σ ^ 2 := by
      dsimp only [h]; ring
    simp_rw [hexp]
    have t1 := (hZ.integrable_cross_two_two i₁ i₂).const_mul (1 / σ ^ 6)
    have t2 := (hZ.integrable_two i₁).const_mul (1 / σ ^ 4)
    have t3 := (hZ.integrable_two i₂).const_mul (1 / σ ^ 4)
    have t123 : Integrable (fun ω ↦
        (1 / σ ^ 6) * (Z i₁ ω ^ 2 * Z i₂ ω ^ 2) - (1 / σ ^ 4) * Z i₁ ω ^ 2 -
          (1 / σ ^ 4) * Z i₂ ω ^ 2) P := (t1.sub t2).sub t3
    have h123 :
        ∫ ω, ((1 / σ ^ 6) * (Z i₁ ω ^ 2 * Z i₂ ω ^ 2) -
          (1 / σ ^ 4) * Z i₁ ω ^ 2 - (1 / σ ^ 4) * Z i₂ ω ^ 2) ∂P =
        (1 / σ ^ 6) * σ ^ 4 - (1 / σ ^ 4) * σ ^ 2 - (1 / σ ^ 4) * σ ^ 2 := by
      rw [integral_sub _ t3, integral_sub t1 t2,
        integral_const_mul, integral_const_mul, integral_const_mul,
        hZ.integral_cross_two_two hne, hZ.integral_two i₁, hZ.integral_two i₂]
      exact t1.sub t2
    rw [integral_add t123 (integrable_const _), h123, integral_const]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    field_simp [hσ]
    ring
  have hexp (ω : Ω) :
      mlScoreSigma f x (fun i ↦ Y i ω) θ σ ^ 2 =
        ∑ i₁ : Fin n, ∑ i₂ : Fin n, h i₁ ω * h i₂ ω := by
    rw [mlScoreSigma_eq_sum_Z f x (fun i ↦ Y i ω) θ σ hf_ne (fun i ↦ Z i ω) (fun i ↦ hZ_def i ω),
      sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [Finset.mul_sum]
  simp_rw [hexp]
  rw [integral_finset_sum_bi Finset.univ fun i₁ _ ↦
    integrable_finset_sum_bi Finset.univ fun i₂ _ ↦ hh_int i₁ i₂]
  have hdiag :
      ∑ i₁ : Fin n, ∫ ω, ∑ i₂ : Fin n, h i₁ ω * h i₂ ω ∂P =
        ∑ _i : Fin n, 2 / σ ^ 2 := by
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [integral_finset_sum_bi Finset.univ fun i₂ _ ↦ hh_int i₁ i₂, Finset.sum_eq_single i₁]
    · exact hh_diag i₁
    · intro i₂ _ hne; exact hh_off hne.symm
    · intro hi; exact (hi (Finset.mem_univ i₁)).elim
  rw [hdiag]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **Bartlett Identity (Appendix)**: under the fourth-moment proportional-error
conditions, the score covariance matrix equals the expected negative Hessian for all three blocks
($\theta\theta$, $\theta\sigma$, and $\sigma\sigma$). -/
theorem bartlett_identity_ml (f : α → (Fin p → ℝ) → ℝ) (x : Fin n → α)
    (Y : Fin n → Ω → ℝ) (θ : Fin p → ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (hf_ne : ∀ i : Fin n, f (x i) θ ≠ 0)
    {Z : Fin n → Ω → ℝ} (hZ_def : ∀ i ω, Z i ω = (Y i ω - f (x i) θ) / f (x i) θ)
    (hZ : IsFourthMomentProportionalError Z σ P) :
    (∀ j k,
        ∫ ω, mlScoreTheta f x (fun i ↦ Y i ω) θ σ j * mlScoreTheta f x (fun i ↦ Y i ω) θ σ k ∂P =
          ∫ ω, mlNegHessThetaTheta f x (fun i ↦ Y i ω) θ σ j k ∂P) ∧
      (∀ k,
        ∫ ω, mlScoreTheta f x (fun i ↦ Y i ω) θ σ k * mlScoreSigma f x (fun i ↦ Y i ω) θ σ ∂P =
          ∫ ω, mlNegHessThetaSigma f x (fun i ↦ Y i ω) θ σ k ∂P) ∧
      (∫ ω, mlScoreSigma f x (fun i ↦ Y i ω) θ σ ^ 2 ∂P =
        ∫ ω, mlNegHessSigmaSigma f x (fun i ↦ Y i ω) θ σ ∂P) := by
  refine ⟨fun j k ↦ ?_, fun k ↦ ?_, ?_⟩
  · rw [cov_mlScoreTheta f x Y θ hσ hf_ne hZ_def hZ j k,
      expected_mlNegHessThetaTheta f x Y θ hσ hf_ne hZ_def hZ j k]
  · rw [cov_mlScoreTheta_mlScoreSigma f x Y θ hσ hf_ne hZ_def hZ k,
      expected_mlNegHessThetaSigma f x Y θ hσ hZ_def hZ k]
  · rw [var_mlScoreSigma f x Y θ hσ hf_ne hZ_def hZ,
      expected_mlNegHessSigmaSigma f x Y θ hσ hZ_def hZ]

end BartlettIdentity

section SchurComplementAndCovariance

variable {n p : ℕ}

/-- Mean normalized logarithmic gradient $\bar{J} = n^{-1}\sum_{i=1}^n J_i$
from Section 3.1 (Eq. (5)). -/
noncomputable def meanLogGrad (J : Matrix (Fin n) (Fin p) ℝ) : Fin p → ℝ :=
  fun k ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, J i k

/-- Centered cross-product matrix $\sum_{i=1}^n (J_i - \bar{J})(J_i - \bar{J})^T$
from Section 3.1 (Eq. (5)). -/
noncomputable def centeredLogGram (J : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  ∑ i : Fin n, Matrix.vecMulVec (J i - meanLogGrad J) (J i - meanLogGrad J)

/-- Algebraic identity $\sum_{i=1}^n (J_i - \bar{J})(J_i - \bar{J})^T =
\mathbf{J}^T \mathbf{J} - n^{-1} \left(\sum_{i=1}^n J_i\right)\left(\sum_{i=1}^n J_i\right)^T$
for $n > 0$. -/
theorem centeredLogGram_eq_sub {J : Matrix (Fin n) (Fin p) ℝ} (hn : 0 < n) :
    centeredLogGram J =
      Jᵀ * J - (n : ℝ)⁻¹ •
        Matrix.vecMulVec (fun k ↦ ∑ i : Fin n, J i k) (fun k ↦ ∑ i : Fin n, J i k) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  ext j k
  unfold centeredLogGram meanLogGrad
  simp only [Matrix.sum_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec,
    Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, Pi.sub_apply, smul_eq_mul]
  have h_const :
      ∑ _i : Fin n, ((n : ℝ)⁻¹ * ∑ r : Fin n, J r j) * ((n : ℝ)⁻¹ * ∑ r : Fin n, J r k) =
        (n : ℝ)⁻¹ * ((∑ r : Fin n, J r j) * ∑ r : Fin n, J r k) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_ne]
  have h_cross1 :
      ∑ i : Fin n, J i j * ((n : ℝ)⁻¹ * ∑ r : Fin n, J r k) =
        (n : ℝ)⁻¹ * ((∑ r : Fin n, J r j) * ∑ r : Fin n, J r k) := by
    rw [← Finset.sum_mul]
    ring
  have h_cross2 :
      ∑ i : Fin n, ((n : ℝ)⁻¹ * ∑ r : Fin n, J r j) * J i k =
        (n : ℝ)⁻¹ * ((∑ r : Fin n, J r j) * ∑ r : Fin n, J r k) := by
    rw [← Finset.mul_sum]
    ring
  have hexp :
      ∑ i : Fin n, (J i j - (n : ℝ)⁻¹ * ∑ r : Fin n, J r j) *
          (J i k - (n : ℝ)⁻¹ * ∑ r : Fin n, J r k) =
        (∑ i : Fin n, J i j * J i k) -
          (∑ i : Fin n, J i j * ((n : ℝ)⁻¹ * ∑ r : Fin n, J r k)) -
          (∑ i : Fin n, ((n : ℝ)⁻¹ * ∑ r : Fin n, J r j) * J i k) +
          (∑ _i : Fin n, ((n : ℝ)⁻¹ * ∑ r : Fin n, J r j) * ((n : ℝ)⁻¹ * ∑ r : Fin n, J r k)) := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hexp, h_cross1, h_cross2, h_const]
  ring

/-- The centered cross-product matrix $\sum_{i=1}^n (J_i - \bar{J})(J_i - \bar{J})^T$ is symmetric
positive semidefinite (`Matrix.PosSemidef`). -/
theorem centeredLogGram_posSemidef (J : Matrix (Fin n) (Fin p) ℝ) :
    (centeredLogGram J).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun u ↦ ?_⟩
  · ext j k
    unfold centeredLogGram
    simp [Matrix.sum_apply, Matrix.vecMulVec, Pi.sub_apply, mul_comm]
  · unfold centeredLogGram
    simp only [dotProduct, Matrix.mulVec, Matrix.sum_apply, Matrix.vecMulVec, Matrix.of_apply,
      Pi.sub_apply, star_trivial, Finset.mul_sum, Finset.sum_mul]
    have hswap :
        ∑ i : Fin n, ∑ j : Fin p, ∑ k : Fin p,
            u j * ((J i j - meanLogGrad J j) * (J i k - meanLogGrad J k) * u k) =
          ∑ j : Fin p, ∑ k : Fin p, ∑ i : Fin n,
            u j * ((J i j - meanLogGrad J j) * (J i k - meanLogGrad J k) * u k) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
    rw [← hswap]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have hsq :
        ∑ j : Fin p, ∑ k : Fin p,
            u j * ((J i j - meanLogGrad J j) * (J i k - meanLogGrad J k) * u k) =
          (∑ j : Fin p, u j * (J i j - meanLogGrad J j)) ^ 2 := by
      simp only [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsq]
    exact sq_nonneg _

/-- Schur complement precision matrix for $\theta$ in the joint $(\theta, \sigma)$ Fisher
information matrix (Appendix):
$(2 + \sigma^{-2})\mathbf{J}^T\mathbf{J}
- \frac{2}{n}\left(\sum_{i=1}^n J_i\right)\left(\sum_{i=1}^n J_i\right)^T$. -/
noncomputable def mlThetaPrecision (J : Matrix (Fin n) (Fin p) ℝ) (σ : ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  (2 + σ⁻¹ ^ 2) • (Jᵀ * J) -
    (2 / (n : ℝ)) •
      Matrix.vecMulVec (fun k ↦ ∑ i : Fin n, J i k) (fun k ↦ ∑ i : Fin n, J i k)

/-- Schur complement factorization (Eq. (5)):
$\mathrm{mlThetaPrecision}(\mathbf{J}, \sigma) = \sigma^{-2} \left[\mathbf{J}^T\mathbf{J}
+ 2\sigma^2 \sum_{i=1}^n (J_i - \bar{J})(J_i - \bar{J})^T\right]$. -/
theorem mlThetaPrecision_eq_schur {J : Matrix (Fin n) (Fin p) ℝ} (hn : 0 < n)
    {σ : ℝ} (hσ : σ ≠ 0) :
    mlThetaPrecision J σ =
      (σ⁻¹ ^ 2) • (Jᵀ * J + (2 * σ ^ 2) • centeredLogGram J) := by
  rw [centeredLogGram_eq_sub hn]
  unfold mlThetaPrecision
  ext j k
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp [hσ]
  ring

/-- Whenever $\mathbf{J}^T\mathbf{J}$ is positive definite, $\sigma \ne 0$, and $n > 0$,
both $\mathbf{J}^T\mathbf{J} + 2\sigma^2 \sum_{i=1}^n (J_i - \bar{J})(J_i - \bar{J})^T$
and `mlThetaPrecision J σ` are symmetric positive definite. -/
theorem mlThetaPrecision_posDef {J : Matrix (Fin n) (Fin p) ℝ} (hn : 0 < n)
    {σ : ℝ} (hσ : σ ≠ 0) (hJ : (Jᵀ * J).PosDef) :
    (Jᵀ * J + (2 * σ ^ 2) • centeredLogGram J).PosDef ∧
      (mlThetaPrecision J σ).PosDef := by
  have h2σ : 0 < 2 * σ ^ 2 := by positivity
  have hpsd := centeredLogGram_posSemidef J
  have h_inner : (Jᵀ * J + (2 * σ ^ 2) • centeredLogGram J).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec] at hJ ⊢
    rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hpsd
    refine ⟨?_, fun u hu ↦ ?_⟩
    · ext j k
      have hJ_sym := hJ.1.apply k j
      have hpsd_sym := hpsd.1.apply k j
      simp only [Matrix.conjTranspose_apply, star_trivial] at hJ_sym hpsd_sym ⊢
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hJ_sym, hpsd_sym]
    · simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
        smul_eq_mul]
      have h1 := hJ.2 hu
      have h2 := mul_nonneg h2σ.le (hpsd.2 u)
      linarith
  have h_inv2 : 0 < σ⁻¹ ^ 2 := by positivity
  refine ⟨h_inner, ?_⟩
  rw [mlThetaPrecision_eq_schur hn hσ]
  rw [Matrix.posDef_iff_dotProduct_mulVec] at h_inner ⊢
  refine ⟨?_, fun u hu ↦ ?_⟩
  · ext j k
    have h_sym := h_inner.1.apply k j
    simp only [Matrix.conjTranspose_apply, star_trivial] at h_sym ⊢
    simp only [Matrix.smul_apply, smul_eq_mul, h_sym]
  · simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_pos h_inv2 (h_inner.2 hu)

/-- Joint $(p + 1) \times (p + 1)$ Fisher information matrix $I(\theta, \sigma)$ for
$(\theta, \sigma)$ from Section 3.1 and the Appendix. -/
noncomputable def mlFisherInfo (J : Matrix (Fin n) (Fin p) ℝ) (σ : ℝ) :
    Matrix (Fin p ⊕ Unit) (Fin p ⊕ Unit) ℝ :=
  Matrix.fromBlocks
    ((2 + σ⁻¹ ^ 2) • (Jᵀ * J))
    (Matrix.of fun k _ ↦ (2 / σ) * ∑ i : Fin n, J i k)
    (Matrix.of fun _ k ↦ (2 / σ) * ∑ i : Fin n, J i k)
    (Matrix.of fun _ _ ↦ 2 * (n : ℝ) / σ ^ 2)

/-- The joint $(p + 1) \times (p + 1)$ Fisher information matrix $I(\theta, \sigma)$ is symmetric
positive definite whenever $\mathbf{J}^T\mathbf{J}$ is positive definite, $\sigma \ne 0$, and
$n > 0$. -/
theorem mlFisherInfo_posDef {J : Matrix (Fin n) (Fin p) ℝ} (hn : 0 < n)
    {σ : ℝ} (hσ : σ ≠ 0) (hJ : (Jᵀ * J).PosDef) :
    (mlFisherInfo J σ).PosDef := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hS_posDef : (mlThetaPrecision J σ).PosDef := (mlThetaPrecision_posDef hn hσ hJ).2
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun w hw ↦ ?_⟩
  · ext a b
    rcases a with j | ⟨⟩ <;> rcases b with k | ⟨⟩ <;>
      simp [mlFisherInfo, Matrix.transpose_apply, Matrix.mul_apply, mul_comm]
  · let u : Fin p → ℝ := fun k ↦ w (Sum.inl k)
    let v : ℝ := w (Sum.inr ())
    let s : Fin p → ℝ := fun k ↦ ∑ i : Fin n, J i k
    have hquad :
        star w ⬝ᵥ (mlFisherInfo J σ *ᵥ w) =
          star u ⬝ᵥ (mlThetaPrecision J σ *ᵥ u) +
            (2 * (n : ℝ) / σ ^ 2) * (v + (σ / (n : ℝ)) * dotProduct s u) ^ 2 := by
      have h1 :
          ∑ j : Fin p, u j * ∑ k : Fin p, (2 / (n : ℝ)) * (s j * s k) * u k =
            (2 / (n : ℝ)) * (∑ j : Fin p, s j * u j) ^ 2 := by
        simp only [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      have h2 :
          ∑ j : Fin p, u j * ((2 / σ) * s j * v) =
            (2 / σ) * v * ∑ j : Fin p, s j * u j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      have h3 :
          v * ∑ i : Fin p, (2 / σ) * s i * u i =
            (2 / σ) * v * ∑ i : Fin p, s i * u i := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      have h4 :
          (2 * (n : ℝ) / σ ^ 2) * (v + (σ / (n : ℝ)) * ∑ j : Fin p, s j * u j) ^ 2 =
            v * ((2 * (n : ℝ) / σ ^ 2) * v) + 2 * ((2 / σ) * v * ∑ j : Fin p, s j * u j) +
              (2 / (n : ℝ)) * (∑ j : Fin p, s j * u j) ^ 2 := by
        field_simp [hσ, hn_pos.ne']
        ring
      have h5 :
          ∑ j : Fin p, u j *
              ∑ k : Fin p, ((2 + σ⁻¹ ^ 2) * (Jᵀ * J) j k - (2 / (n : ℝ)) * (s j * s k)) * u k =
            (∑ j : Fin p, u j * ∑ k : Fin p, (2 + σ⁻¹ ^ 2) * (Jᵀ * J) j k * u k) -
              (∑ j : Fin p, u j * ∑ k : Fin p, (2 / (n : ℝ)) * (s j * s k) * u k) := by
        simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      have hlhs :
          star w ⬝ᵥ (mlFisherInfo J σ *ᵥ w) =
            (∑ j : Fin p, u j *
              (∑ k : Fin p, (2 + σ⁻¹ ^ 2) * (Jᵀ * J) j k * u k + (2 / σ) * s j * v)) +
              v * ((∑ k : Fin p, (2 / σ) * s k * u k) + (2 * (n : ℝ) / σ ^ 2) * v) := by
        unfold mlFisherInfo
        dsimp only [u, v, s]
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
          Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
          star_trivial]
      have hrhs :
          star u ⬝ᵥ (mlThetaPrecision J σ *ᵥ u) +
              (2 * (n : ℝ) / σ ^ 2) * (v + (σ / (n : ℝ)) * dotProduct s u) ^ 2 =
            (∑ j : Fin p, u j *
              ∑ k : Fin p, ((2 + σ⁻¹ ^ 2) * (Jᵀ * J) j k - (2 / (n : ℝ)) * (s j * s k)) * u k) +
              (2 * (n : ℝ) / σ ^ 2) * (v + (σ / (n : ℝ)) * ∑ j : Fin p, s j * u j) ^ 2 := by
        unfold mlThetaPrecision
        dsimp only [u, v, s]
        simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec,
          Matrix.of_apply, smul_eq_mul, star_trivial]
      rw [hlhs, hrhs, h5, h1]
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum] at h2 h3 h4 ⊢
      rw [h2, h3, h4]
      have hcross :
          (∑ i : Fin p, 2 / σ * v * (s i * u i)) + (∑ i : Fin p, 2 / σ * v * (s i * u i)) =
            ∑ i : Fin p, 2 * (2 / σ * v * (s i * u i)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      linarith [hcross]
    rw [hquad]
    by_cases hu : u = 0
    · have hv : v ≠ 0 := by
        intro hv0
        apply hw
        ext a
        rcases a with k | ⟨⟩
        · exact congr_fun hu k
        · exact hv0
      simp only [hu, Matrix.mulVec_zero, dotProduct_zero, zero_add, mul_zero, add_zero]
      have hcoeff : 0 < 2 * (n : ℝ) / σ ^ 2 := by positivity
      exact mul_pos hcoeff (sq_pos_of_ne_zero hv)
    · have h1_pos : 0 < star u ⬝ᵥ (mlThetaPrecision J σ *ᵥ u) :=
        (Matrix.posDef_iff_dotProduct_mulVec.mp hS_posDef).2 hu
      have h2_nonneg : 0 ≤ (2 * (n : ℝ) / σ ^ 2) * (v + (σ / (n : ℝ)) * dotProduct s u) ^ 2 := by
        positivity
      linarith

/-- Asymptotic covariance matrix of the ML estimator $\hat{\theta}$ from
Eq. (5):
$V_{\mathrm{ML}}(\hat{\theta}) = \sigma^2 \left[\mathbf{J}^T\mathbf{J}
+ 2\sigma^2 \sum_{i=1}^n (J_i - \bar{J})(J_i - \bar{J})^T\right]^{-1}$. -/
noncomputable def mlAsymptoticCov (J : Matrix (Fin n) (Fin p) ℝ) (σ : ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  (σ ^ 2) • (Jᵀ * J + (2 * σ ^ 2) • centeredLogGram J)⁻¹

@[simp] lemma mlAsymptoticCov_def (J : Matrix (Fin n) (Fin p) ℝ) (σ : ℝ) :
    mlAsymptoticCov J σ = (σ ^ 2) • (Jᵀ * J + (2 * σ ^ 2) • centeredLogGram J)⁻¹ := rfl

/-- **Section 3.1 & Appendix (Eq. (5))**: the top-left $p \times p$ block of the
inverse joint Fisher information matrix $I(\theta, \sigma)^{-1}$ equals
$V_{\mathrm{ML}}(\hat{\theta}) = \sigma^2 \left[\mathbf{J}^T\mathbf{J}
+ 2\sigma^2 \sum_{i=1}^n (J_i - \bar{J})(J_i - \bar{J})^T\right]^{-1}$. -/
theorem mlFisherInfo_inv_toBlocks₁₁_eq_mlAsymptoticCov {J : Matrix (Fin n) (Fin p) ℝ}
    (hn : 0 < n) {σ : ℝ} (hσ : σ ≠ 0) (hJ : (Jᵀ * J).PosDef) :
    (mlFisherInfo J σ)⁻¹.toBlocks₁₁ = mlAsymptoticCov J σ := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  set A : Matrix (Fin p) (Fin p) ℝ := (2 + σ⁻¹ ^ 2) • (Jᵀ * J)
  set B : Matrix (Fin p) Unit ℝ := Matrix.of fun k _ ↦ (2 / σ) * ∑ i : Fin n, J i k
  set C : Matrix Unit (Fin p) ℝ := Matrix.of fun _ k ↦ (2 / σ) * ∑ i : Fin n, J i k
  set D : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ 2 * (n : ℝ) / σ ^ 2
  have hD_unit : IsUnit D := by
    refine ⟨⟨D, Matrix.of fun _ _ ↦ σ ^ 2 / (2 * (n : ℝ)), ?_, ?_⟩, rfl⟩ <;>
    · ext a b
      rcases a with ⟨⟩
      rcases b with ⟨⟩
      simp only [D, Matrix.mul_apply, Fintype.sum_unique, Matrix.of_apply, Matrix.one_apply_eq]
      field_simp [hσ, hn_ne]
  have hD_inv : D⁻¹ = Matrix.of fun _ _ ↦ σ ^ 2 / (2 * (n : ℝ)) := by
    apply Matrix.inv_eq_right_inv
    ext a b
    rcases a with ⟨⟩
    rcases b with ⟨⟩
    simp only [D, Matrix.mul_apply, Fintype.sum_unique, Matrix.of_apply, Matrix.one_apply_eq]
    field_simp [hσ, hn_ne]
  have hschur_eq : A - B * D⁻¹ * C = mlThetaPrecision J σ := by
    rw [hD_inv]
    ext j k
    unfold mlThetaPrecision
    simp only [A, B, C, Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_unique, Matrix.of_apply,
      Matrix.smul_apply, Matrix.vecMulVec, smul_eq_mul]
    field_simp [hσ, hn_ne]
  have hS_posDef : (mlThetaPrecision J σ).PosDef := (mlThetaPrecision_posDef hn hσ hJ).2
  have hS_unit : IsUnit (A - B * D⁻¹ * C) := hschur_eq ▸ hS_posDef.isUnit
  have hI_posDef : (mlFisherInfo J σ).PosDef := mlFisherInfo_posDef hn hσ hJ
  let : Invertible D := hD_unit.invertible
  have hinvD : ⅟D = D⁻¹ := invOf_eq_nonsing_inv D
  have hS_inv_inst : Invertible (A - B * ⅟D * C) := by
    rw [hinvD]; exact hS_unit.invertible
  let : Invertible (A - B * ⅟D * C) := hS_inv_inst
  let : Invertible (Matrix.fromBlocks A B C D) := Matrix.fromBlocks₂₂Invertible A B C D
  have hblock_eq : mlFisherInfo J σ = Matrix.fromBlocks A B C D := rfl
  rw [hblock_eq, ← invOf_eq_nonsing_inv, Matrix.invOf_fromBlocks₂₂_eq A B C D,
    Matrix.toBlocks_fromBlocks₁₁, invOf_eq_nonsing_inv, hinvD, hschur_eq,
    mlThetaPrecision_eq_schur hn hσ]
  unfold mlAsymptoticCov
  set M := Jᵀ * J + (2 * σ ^ 2) • centeredLogGram J
  have hM_det : IsUnit M.det :=
    (Matrix.isUnit_iff_isUnit_det M).mp (mlThetaPrecision_posDef hn hσ hJ).1.isUnit
  apply Matrix.inv_eq_right_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_nonsing_inv M hM_det]
  have hsc : σ⁻¹ ^ 2 * σ ^ 2 = 1 := by field_simp [hσ]
  rw [hsc, one_smul]

end SchurComplementAndCovariance

end Papers.arxiv_1911_09680

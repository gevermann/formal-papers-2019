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

public import Papers.arxiv_1911_09680.LikelihoodInformation
public import TauCeti.Analysis.Matrix.PosDef
public import TauCeti.Topology.Instances.Matrix
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Quasi-Likelihood Sandwich Covariance and Asymptotic Variance Comparisons

This module formalizes Section 3.2, Result 3, and Result 4 from Lockhart and Navaratna
(`arXiv:1911.09680v1`).

## Main declarations

* `qlScoreVarGeneral`, `qlHuberSandwichCovGeneral`, `qlAsymptoticCov`: general heteroscedastic
  Huber sandwich covariance matrix
  $(\mathbf{J}^T\mathbf{J})^{-1}\left[\sum_{i=1}^n \frac{\mathrm{Var}(Y_i)}{f_i^2} J_i J_i^T\right]
  (\mathbf{J}^T\mathbf{J})^{-1}$ for the quasi-likelihood estimator and its simplification
  `qlHuberSandwichCovGeneral_eq_qlAsymptoticCov` to $V_{\mathrm{QL}}(\hat{\theta}) =
  \sigma^2 (\mathbf{J}^T\mathbf{J})^{-1}$ under proportional error variance
  $\mathrm{Var}(Y_i) = \sigma^2 f_i^2$.
* `qlAsymptoticCov_sub_mlAsymptoticCov_posSemidef`,
  `qlAsymptoticCov_sub_mlAsymptoticCov_posDef`: Result 3, proving in the Loewner matrix order
  that $V_{\mathrm{ML}}(\hat{\theta}) \preceq V_{\mathrm{QL}}(\hat{\theta})$ for all $\sigma \ne 0$,
  with strict inequality $V_{\mathrm{ML}}(\hat{\theta}) \prec V_{\mathrm{QL}}(\hat{\theta})$
  whenever $\sum_{i=1}^n (J_i - \bar{J})(J_i - \bar{J})^T \succ 0$ (and equality when
  $\sum_{i=1}^n (J_i - \bar{J})(J_i - \bar{J})^T = 0$).
* `mlAsymptoticCov_sub_qlAsymptoticCov_eq`, `mlAsymptoticCov_sub_qlAsymptoticCov_isBigO`:
  Result 4, proving the exact difference formula
  $V_{\mathrm{ML}}(\hat{\theta}) - \sigma^2 (\mathbf{J}^T\mathbf{J})^{-1}
  = -2\sigma^4 [\mathbf{J}^T\mathbf{J}
    + 2\sigma^2 \sum_{i=1}^n (J_i - \bar{J})(J_i - \bar{J})^T]^{-1}
  [\sum_{i=1}^n (J_i - \bar{J})(J_i - \bar{J})^T] (\mathbf{J}^T\mathbf{J})^{-1}$
  and its $O(\sigma^4)$ small-$\sigma$ asymptotic bound (reducing to $o(\sigma^4)$ when
  $\sum_{i=1}^n (J_i - \bar{J})(J_i - \bar{J})^T = 0$).

## Source correspondence

From Lockhart and Navaratna (`arXiv:1911.09680v1`, `main.tex`):

- Section 3.2: `qlScoreVarGeneral`, `qlHuberSandwichCovGeneral`, `qlAsymptoticCov`,
  `qlHuberSandwichCovGeneral_eq_qlAsymptoticCov`.
- Result 3: `qlAsymptoticCov_sub_mlAsymptoticCov_eq`,
  `qlAsymptoticCov_sub_mlAsymptoticCov_posSemidef`,
  `qlAsymptoticCov_sub_mlAsymptoticCov_posDef`,
  `mlAsymptoticCov_eq_qlAsymptoticCov_of_centeredLogGram_eq_zero`.
- Result 4: `mlAsymptoticCov_sub_qlAsymptoticCov_eq`,
  `mlAsymptoticCov_sub_qlAsymptoticCov_isBigO`.
-/

@[expose] public section

open Filter Matrix Asymptotics
open scoped BigOperators Topology

namespace Papers.arxiv_1911_09680

section QuasiLikelihoodCovariance

variable {n p : ℕ}

/-- Score covariance matrix $\mathrm{Var}(H_n(\theta)) =
\sum_{i=1}^n \frac{\mathrm{Var}(Y_i)}{f_i^2} J_i J_i^T$ from Section 3.2. -/
noncomputable def qlScoreVarGeneral (J : Matrix (Fin n) (Fin p) ℝ)
    (fVal varY : Fin n → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  ∑ i : Fin n, (varY i / fVal i ^ 2) • Matrix.vecMulVec (J i) (J i)

theorem qlScoreVarGeneral_def (J : Matrix (Fin n) (Fin p) ℝ)
    (fVal varY : Fin n → ℝ) :
    qlScoreVarGeneral J fVal varY =
      ∑ i : Fin n, (varY i / fVal i ^ 2) • Matrix.vecMulVec (J i) (J i) := by
  unfold qlScoreVarGeneral; rfl

/-- General Huber sandwich asymptotic covariance matrix
$(\mathbf{J}^T\mathbf{J})^{-1}\left[\sum_{i=1}^n \frac{\mathrm{Var}(Y_i)}{f_i^2} J_i J_i^T\right]
(\mathbf{J}^T\mathbf{J})^{-1}$ for the quasi-likelihood estimator from Section 3.2. -/
noncomputable def qlHuberSandwichCovGeneral (J : Matrix (Fin n) (Fin p) ℝ)
    (fVal varY : Fin n → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  (Jᵀ * J)⁻¹ * qlScoreVarGeneral J fVal varY * (Jᵀ * J)⁻¹

theorem qlHuberSandwichCovGeneral_def (J : Matrix (Fin n) (Fin p) ℝ)
    (fVal varY : Fin n → ℝ) :
    qlHuberSandwichCovGeneral J fVal varY =
      (Jᵀ * J)⁻¹ * qlScoreVarGeneral J fVal varY * (Jᵀ * J)⁻¹ := by
  unfold qlHuberSandwichCovGeneral; rfl

/-- Asymptotic covariance matrix of the quasi-likelihood estimator under proportional error
variance $\mathrm{Var}(Y_i) = \sigma^2 f_i^2$ from Section 3.2:
$V_{\mathrm{QL}}(\hat{\theta}) = \sigma^2 (\mathbf{J}^T\mathbf{J})^{-1}$. -/
noncomputable def qlAsymptoticCov (J : Matrix (Fin n) (Fin p) ℝ) (σ : ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  (σ ^ 2) • (Jᵀ * J)⁻¹

theorem qlAsymptoticCov_def (J : Matrix (Fin n) (Fin p) ℝ) (σ : ℝ) :
    qlAsymptoticCov J σ = (σ ^ 2) • (Jᵀ * J)⁻¹ := by
  unfold qlAsymptoticCov; rfl

/-- Under proportional error variance $\mathrm{Var}(Y_i) = \sigma^2 f_i^2$ with $f_i \ne 0$,
`qlScoreVarGeneral` simplifies to $\sigma^2 \mathbf{J}^T\mathbf{J}$. -/
theorem qlScoreVarGeneral_eq_smul_gram (J : Matrix (Fin n) (Fin p) ℝ)
    {fVal varY : Fin n → ℝ} (hf : ∀ i : Fin n, fVal i ≠ 0)
    (σ : ℝ) (hvar : ∀ i : Fin n, varY i = σ ^ 2 * fVal i ^ 2) :
    qlScoreVarGeneral J fVal varY = (σ ^ 2) • (Jᵀ * J) := by
  ext j k
  unfold qlScoreVarGeneral
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec, Matrix.of_apply,
    Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hvar i]
  have hfi := hf i
  field_simp [hfi]

/-- **Section 3.2**: Under proportional error variance $\mathrm{Var}(Y_i) = \sigma^2 f_i^2$ and
invertible $\mathbf{J}^T\mathbf{J}$, the Huber sandwich covariance matrix of the quasi-likelihood
estimator simplifies to $V_{\mathrm{QL}}(\hat{\theta}) = \sigma^2 (\mathbf{J}^T\mathbf{J})^{-1}$. -/
theorem qlHuberSandwichCovGeneral_eq_qlAsymptoticCov {J : Matrix (Fin n) (Fin p) ℝ}
    (hJ : IsUnit (Jᵀ * J)) {fVal varY : Fin n → ℝ} (hf : ∀ i : Fin n, fVal i ≠ 0)
    (σ : ℝ) (hvar : ∀ i : Fin n, varY i = σ ^ 2 * fVal i ^ 2) :
    qlHuberSandwichCovGeneral J fVal varY = qlAsymptoticCov J σ := by
  unfold qlHuberSandwichCovGeneral qlAsymptoticCov
  rw [qlScoreVarGeneral_eq_smul_gram J hf σ hvar]
  have hunit : IsUnit (Jᵀ * J).det := (Matrix.isUnit_iff_isUnit_det _).mp hJ
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mul]

end QuasiLikelihoodCovariance

section Result3VarianceComparison

variable {n p : ℕ}

private lemma smul_posSemidef_of_nonneg {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosSemidef) {c : ℝ} (hc : 0 ≤ c) : (c • A).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hA ⊢
  refine ⟨?_, fun u ↦ ?_⟩
  · ext j k
    have h_sym := hA.1.apply k j
    simp only [star_trivial] at h_sym
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_trivial, h_sym]
  · simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg hc (hA.2 u)

private lemma symm_congr_posSemidef {A P : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosSemidef) : (P * A * Pᵀ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hA ⊢
  refine ⟨?_, fun u ↦ ?_⟩
  · ext j k
    simp only [Matrix.conjTranspose_apply, Matrix.mul_apply, Matrix.transpose_apply,
      star_trivial, Finset.sum_mul]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin p))) (t := (Finset.univ : Finset (Fin p)))]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    have hA_sym := hA.1.apply b a
    simp only [star_trivial] at hA_sym
    rw [hA_sym]; ring
  · have hvec : (P * A * Pᵀ) *ᵥ u = P *ᵥ (A *ᵥ (Pᵀ *ᵥ u)) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    set w := A *ᵥ (Pᵀ *ᵥ u)
    have hdot : star u ⬝ᵥ (P *ᵥ w) = star (Pᵀ *ᵥ u) ⬝ᵥ w := by
      unfold dotProduct
      simp only [Matrix.mulVec_apply, dotProduct, Matrix.row_apply, Matrix.transpose_apply,
        star_trivial, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin p)))
        (t := (Finset.univ : Finset (Fin p)))]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hvec, hdot]
    exact hA.2 (Pᵀ *ᵥ u)

private lemma symm_congr_posDef {A P : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosDef) (hP : IsUnit P) : (P * A * Pᵀ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec] at hA ⊢
  refine ⟨?_, fun u hu ↦ ?_⟩
  · ext j k
    simp only [Matrix.conjTranspose_apply, Matrix.mul_apply, Matrix.transpose_apply,
      star_trivial, Finset.sum_mul]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin p)))
      (t := (Finset.univ : Finset (Fin p)))]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    have hA_sym := hA.1.apply b a
    simp only [star_trivial] at hA_sym
    rw [hA_sym]; ring
  · have hvec : (P * A * Pᵀ) *ᵥ u = P *ᵥ (A *ᵥ (Pᵀ *ᵥ u)) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    set w := A *ᵥ (Pᵀ *ᵥ u)
    have hdot : star u ⬝ᵥ (P *ᵥ w) = star (Pᵀ *ᵥ u) ⬝ᵥ w := by
      unfold dotProduct
      simp only [Matrix.mulVec_apply, dotProduct, Matrix.row_apply, Matrix.transpose_apply,
        star_trivial, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin p)))
        (t := (Finset.univ : Finset (Fin p)))]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hvec, hdot]
    have hPu_ne : Pᵀ *ᵥ u ≠ 0 := by
      intro hzero
      have hP_det : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det _).mp hP
      have hPt_det : IsUnit Pᵀ.det := by rw [Matrix.det_transpose]; exact hP_det
      have hrec : Pᵀ⁻¹ *ᵥ (Pᵀ *ᵥ u) = u := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hPt_det, Matrix.one_mulVec]
      rw [hzero, Matrix.mulVec_zero] at hrec
      exact hu hrec.symm
    exact hA.2 hPu_ne

/-- Exact symmetric decomposition of the covariance gap $V_{\mathrm{QL}}(\hat{\theta}) -
V_{\mathrm{ML}}(\hat{\theta})$: letting $G = \mathbf{J}^T\mathbf{J}$,
$C = 2\sigma^2 \sum_{i=1}^n (J_i - \bar{J})(J_i - \bar{J})^T$, and $M = (G + C)^{-1}$,
$$V_{\mathrm{QL}}(\hat{\theta}) - V_{\mathrm{ML}}(\hat{\theta})
= \sigma^2 \left[M C M^T + (M C) G^{-1} (M C)^T\right].$$ -/
theorem qlAsymptoticCov_sub_mlAsymptoticCov_eq {J : Matrix (Fin n) (Fin p) ℝ}
    (hn : 0 < n) {σ : ℝ} (hσ : σ ≠ 0) (hJ : (Jᵀ * J).PosDef) :
    let G := Jᵀ * J
    let C := (2 * σ ^ 2) • centeredLogGram J
    let M := (G + C)⁻¹
    qlAsymptoticCov J σ - mlAsymptoticCov J σ =
      (σ ^ 2) • (M * C * Mᵀ + (M * C) * G⁻¹ * (M * C)ᵀ) := by
  intro G C M
  have hGC_posDef : (G + C).PosDef := (mlThetaPrecision_posDef hn hσ hJ).1
  have hG_det : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hJ.isUnit
  have hGC_det : IsUnit (G + C).det := (Matrix.isUnit_iff_isUnit_det (G + C)).mp hGC_posDef.isUnit
  have hGC_symm : (G + C).IsSymm := by
    ext j k
    simpa [star_trivial] using hGC_posDef.isHermitian.apply j k
  have hM_symm : Mᵀ = M := (Matrix.IsSymm.inv hGC_symm).eq
  have hC_symm : Cᵀ = C := by
    ext j k
    have h_sym := (centeredLogGram_posSemidef J).isHermitian.apply j k
    simp only [star_trivial] at h_sym
    simp only [C, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, h_sym]
  have hmid :
      (G + C) * (G⁻¹ - M) * (G + C) = C + C * G⁻¹ * C := by
    calc (G + C) * (G⁻¹ - M) * (G + C)
        = (G + C) * G⁻¹ * (G + C) - (G + C) * M * (G + C) := by
          rw [Matrix.mul_sub, Matrix.sub_mul]
      _ = (G + C) * G⁻¹ * (G + C) - (G + C) := by
          dsimp only [M]
          rw [Matrix.mul_nonsing_inv (G + C) hGC_det, Matrix.one_mul]
      _ = G * G⁻¹ * G + G * G⁻¹ * C + C * G⁻¹ * G + C * G⁻¹ * C - (G + C) := by
          simp only [Matrix.add_mul, Matrix.mul_add]
          abel
      _ = G + C + C + C * G⁻¹ * C - (G + C) := by
          rw [Matrix.mul_nonsing_inv G hG_det, Matrix.one_mul, Matrix.one_mul,
            Matrix.mul_assoc C G⁻¹ G, Matrix.nonsing_inv_mul G hG_det, Matrix.mul_one]
      _ = C + C * G⁻¹ * C := by abel
  have hgap : G⁻¹ - M = M * C * Mᵀ + (M * C) * G⁻¹ * (M * C)ᵀ := by
    calc G⁻¹ - M
        = 1 * (G⁻¹ - M) * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
      _ = (M * (G + C)) * (G⁻¹ - M) * ((G + C) * M) := by
          dsimp only [M]
          rw [Matrix.nonsing_inv_mul (G + C) hGC_det, Matrix.mul_nonsing_inv (G + C) hGC_det]
      _ = M * ((G + C) * (G⁻¹ - M) * (G + C)) * M := by
          simp only [Matrix.mul_assoc]
      _ = M * (C + C * G⁻¹ * C) * M := by rw [hmid]
      _ = M * C * M + M * C * G⁻¹ * C * M := by
          rw [Matrix.mul_add, Matrix.add_mul]
          simp only [Matrix.mul_assoc]
      _ = M * C * Mᵀ + (M * C) * G⁻¹ * (M * C)ᵀ := by
          rw [hM_symm, Matrix.transpose_mul, hC_symm, hM_symm]
          simp only [Matrix.mul_assoc]
  rw [qlAsymptoticCov_def, mlAsymptoticCov_def]
  rw [← smul_sub, hgap]

/-- **Result 3 (Loewner partial order)**: In proportional error nonlinear regression models,
the maximum likelihood asymptotic covariance is bounded above by the quasi-likelihood asymptotic
covariance in the Loewner positive semidefinite order:
$V_{\mathrm{QL}}(\hat{\theta}) - V_{\mathrm{ML}}(\hat{\theta}) \succeq 0$. -/
theorem qlAsymptoticCov_sub_mlAsymptoticCov_posSemidef {J : Matrix (Fin n) (Fin p) ℝ}
    (hn : 0 < n) {σ : ℝ} (hσ : σ ≠ 0) (hJ : (Jᵀ * J).PosDef) :
    (qlAsymptoticCov J σ - mlAsymptoticCov J σ).PosSemidef := by
  rw [qlAsymptoticCov_sub_mlAsymptoticCov_eq hn hσ hJ]
  set G := Jᵀ * J
  set C := (2 * σ ^ 2) • centeredLogGram J
  set M := (G + C)⁻¹
  have hC_psd : C.PosSemidef :=
    smul_posSemidef_of_nonneg (centeredLogGram_posSemidef J) (by positivity)
  have hGinv_psd : G⁻¹.PosSemidef := hJ.inv.posSemidef
  have hterm1 : (M * C * Mᵀ).PosSemidef := symm_congr_posSemidef hC_psd
  have hterm2 : ((M * C) * G⁻¹ * (M * C)ᵀ).PosSemidef := symm_congr_posSemidef hGinv_psd
  have hsum : (M * C * Mᵀ + (M * C) * G⁻¹ * (M * C)ᵀ).PosSemidef := hterm1.add hterm2
  exact smul_posSemidef_of_nonneg hsum (by positivity)

/-- **Result 3 (Strict Loewner dominance)**: Whenever the centered logarithmic gradient
cross-product matrix $\sum_{i=1}^n (J_i - \bar{J})(J_i - \bar{J})^T$ is positive definite
(i.e. the normalized gradients $J_i$ do not lie in a proper affine hyperplane), the maximum
likelihood estimator has strictly smaller asymptotic covariance matrix than the quasi-likelihood
estimator: $V_{\mathrm{QL}}(\hat{\theta}) - V_{\mathrm{ML}}(\hat{\theta}) \succ 0$. -/
theorem qlAsymptoticCov_sub_mlAsymptoticCov_posDef {J : Matrix (Fin n) (Fin p) ℝ}
    (hn : 0 < n) {σ : ℝ} (hσ : σ ≠ 0) (hJ : (Jᵀ * J).PosDef)
    (hC : (centeredLogGram J).PosDef) :
    (qlAsymptoticCov J σ - mlAsymptoticCov J σ).PosDef := by
  rw [qlAsymptoticCov_sub_mlAsymptoticCov_eq hn hσ hJ]
  set G := Jᵀ * J
  set C := (2 * σ ^ 2) • centeredLogGram J
  set M := (G + C)⁻¹
  have hGC_posDef : (G + C).PosDef := (mlThetaPrecision_posDef hn hσ hJ).1
  have hC_posDef : C.PosDef := by
    have h2σ : 0 < 2 * σ ^ 2 := by positivity
    rw [Matrix.posDef_iff_dotProduct_mulVec] at hC ⊢
    refine ⟨?_, fun u hu ↦ ?_⟩
    · ext j k
      have h_sym := hC.1.apply k j
      simp only [star_trivial] at h_sym
      simp only [C, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_trivial, h_sym]
    · simp only [C, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      exact mul_pos h2σ (hC.2 hu)
  have hterm1 : (M * C * Mᵀ).PosDef := symm_congr_posDef hC_posDef hGC_posDef.inv.isUnit
  have hterm2 : ((M * C) * G⁻¹ * (M * C)ᵀ).PosSemidef :=
    symm_congr_posSemidef hJ.inv.posSemidef
  have hsum : (M * C * Mᵀ + (M * C) * G⁻¹ * (M * C)ᵀ).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec] at hterm1 ⊢
    rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hterm2
    refine ⟨?_, fun u hu ↦ ?_⟩
    · ext j k
      have h1 := hterm1.1.apply k j
      have h2 := hterm2.1.apply k j
      simp only [star_trivial] at h1 h2
      simp only [Matrix.conjTranspose_apply, Matrix.add_apply, star_trivial, h1, h2]
    · simp only [Matrix.add_mulVec, dotProduct_add]
      linarith [hterm1.2 hu, hterm2.2 u]
  have hσ2 : 0 < σ ^ 2 := by positivity
  rw [Matrix.posDef_iff_dotProduct_mulVec] at hsum ⊢
  refine ⟨?_, fun u hu ↦ ?_⟩
  · ext j k
    have h1 := hsum.1.apply k j
    simp only [star_trivial] at h1
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_trivial, h1]
  · simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_pos hσ2 (hsum.2 hu)

/-- Boundary case of Result 3: when all $J_i$ equal $\bar{J}$ (so `centeredLogGram J = 0`),
ML and QL have identical asymptotic covariance matrices. -/
theorem mlAsymptoticCov_eq_qlAsymptoticCov_of_centeredLogGram_eq_zero
    (J : Matrix (Fin n) (Fin p) ℝ) (σ : ℝ) (hzero : centeredLogGram J = 0) :
    mlAsymptoticCov J σ = qlAsymptoticCov J σ := by
  rw [qlAsymptoticCov_def, mlAsymptoticCov_def]
  rw [hzero, smul_zero, add_zero]

end Result3VarianceComparison

section Result4SmallSigmaExpansion

variable {n p : ℕ}

/-- Exact matrix identity for the $O(\sigma^4)$ discrepancy in Result 4:
$$V_{\mathrm{ML}}(\hat{\theta}) - \sigma^2 (\mathbf{J}^T\mathbf{J})^{-1}
= -2\sigma^4 \left[\mathbf{J}^T\mathbf{J} +
  2\sigma^2 \sum_{i=1}^n (J_i - \bar{J})(J_i - \bar{J})^T\right]^{-1}
\left[\sum_{i=1}^n (J_i - \bar{J})(J_i - \bar{J})^T\right] (\mathbf{J}^T\mathbf{J})^{-1}.$$ -/
theorem mlAsymptoticCov_sub_qlAsymptoticCov_eq {J : Matrix (Fin n) (Fin p) ℝ}
    (hn : 0 < n) {σ : ℝ} (hσ : σ ≠ 0) (hJ : (Jᵀ * J).PosDef) :
    mlAsymptoticCov J σ - qlAsymptoticCov J σ =
      (-2 * σ ^ 4) •
        ((Jᵀ * J + (2 * σ ^ 2) • centeredLogGram J)⁻¹ * centeredLogGram J * (Jᵀ * J)⁻¹) := by
  set G := Jᵀ * J
  set C := (2 * σ ^ 2) • centeredLogGram J
  set M := (G + C)⁻¹
  have hGC_posDef : (G + C).PosDef := (mlThetaPrecision_posDef hn hσ hJ).1
  have hG_det : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hJ.isUnit
  have hGC_det : IsUnit (G + C).det := (Matrix.isUnit_iff_isUnit_det (G + C)).mp hGC_posDef.isUnit
  have hdiff : M - G⁻¹ = -M * C * G⁻¹ := by
    calc M - G⁻¹
        = M * G * G⁻¹ - M * (G + C) * G⁻¹ := by
          rw [Matrix.mul_assoc M G G⁻¹, Matrix.mul_nonsing_inv G hG_det, Matrix.mul_one,
            Matrix.nonsing_inv_mul (G + C) hGC_det, Matrix.one_mul]
      _ = M * G * G⁻¹ - (M * G * G⁻¹ + M * C * G⁻¹) := by
          rw [Matrix.mul_add, Matrix.add_mul]
      _ = -M * C * G⁻¹ := by
          rw [Matrix.neg_mul, Matrix.neg_mul]
          abel
  rw [qlAsymptoticCov_def, mlAsymptoticCov_def]
  change (σ ^ 2) • M - (σ ^ 2) • G⁻¹ = _
  rw [← smul_sub, hdiff]
  dsimp only [C]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.neg_mul, smul_neg, smul_smul]
  rw [← neg_smul]
  congr 1
  ring

/-- **Result 4**: As $\sigma \to 0$, every entry of
$V_{\mathrm{ML}}(\hat{\theta}) - \sigma^2 (\mathbf{J}^T\mathbf{J})^{-1}$ is $O(\sigma^4)$
(and $o(\sigma^4)$ when $\sum_{i=1}^n (J_i - \bar{J})(J_i - \bar{J})^T = 0$), so to order
$o(\sigma^4)$ the ML asymptotic variance coincides with the general linear regression covariance
$\sigma^2 (\mathbf{J}^T\mathbf{J})^{-1}$. -/
theorem mlAsymptoticCov_sub_qlAsymptoticCov_isBigO {J : Matrix (Fin n) (Fin p) ℝ}
    (hn : 0 < n) (hJ : (Jᵀ * J).PosDef) (j k : Fin p) :
    (fun σ : ℝ ↦ (mlAsymptoticCov J σ - qlAsymptoticCov J σ) j k) =O[𝓝 (0 : ℝ)]
      fun σ ↦ σ ^ 4 := by
  let F : ℝ → Matrix (Fin p) (Fin p) ℝ := fun σ ↦
    (Jᵀ * J + (2 * σ ^ 2) • centeredLogGram J)⁻¹ * centeredLogGram J * (Jᵀ * J)⁻¹
  have hc : ContinuousAt (fun σ : ℝ ↦ Jᵀ * J + (2 * σ ^ 2) • centeredLogGram J) 0 := by fun_prop
  have hcont_inv : ContinuousAt (fun σ : ℝ ↦ (Jᵀ * J + (2 * σ ^ 2) • centeredLogGram J)⁻¹) 0 :=
    hc.matrix_inv (by simpa using hJ.det_pos.ne')
  have hcont_F : ContinuousAt (fun σ : ℝ ↦ F σ j k) 0 := by
    have hmul : ContinuousAt F 0 := (hcont_inv.mul continuousAt_const).mul continuousAt_const
    exact (continuous_apply k).continuousAt.comp ((continuous_apply j).continuousAt.comp hmul)
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.eventually_nhds_iff.mp (hcont_F.tendsto.eventually (Metric.ball_mem_nhds _ zero_lt_one))
  rw [Asymptotics.isBigO_iff]
  refine ⟨2 * (|F 0 j k| + 1), ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_pos] with σ hσ
  rcases eq_or_ne σ 0 with rfl | hσ_ne
  · simp [mlAsymptoticCov_def, qlAsymptoticCov_def]
  · rw [mlAsymptoticCov_sub_qlAsymptoticCov_eq hn hσ_ne hJ]
    simp only [Matrix.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_neg,
      Nat.abs_ofNat, abs_pow]
    have hF_bound : |F σ j k| ≤ |F 0 j k| + 1 := by
      have hdist : |F σ j k - F 0 j k| < 1 := by
        simpa [Real.dist_eq] using hδ hσ
      have htri : |F σ j k| ≤ |F σ j k - F 0 j k| + |F 0 j k| := by
        simpa using abs_add_le (F σ j k - F 0 j k) (F 0 j k)
      linarith
    calc 2 * |σ| ^ 4 * |F σ j k|
        ≤ 2 * |σ| ^ 4 * (|F 0 j k| + 1) := by gcongr
      _ = 2 * (|F 0 j k| + 1) * |σ| ^ 4 := by ring

end Result4SmallSigmaExpansion

end Papers.arxiv_1911_09680

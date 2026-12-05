module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nabaneet Das, Subir K. Bhandari, "Bound on
   FWER for correlated normal distribution", arXiv:1908.02193v2, https://arxiv.org/abs/1908.02193,
   DOI: https://doi.org/10.1016/j.spl.2020.108943. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/
public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import PaperLib.Probability.GaussianTail.MillsRatio

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# Equicorrelated Normal Model, Family-Wise Error Rate, and Gaussian Mixture Representation

This module formalizes the probabilistic model of one-sided simultaneous normal hypothesis testing
under equicorrelation from Nabaneet Das and Subir K. Bhandari, *Bound on FWER for correlated
normal distribution* (`main.tex`, `arXiv:1908.02193v2`). Using the
canonical equicorrelated matrix `Matrix.equicorr (Fin n) ρ` from
`PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian`, it proves positive
semidefiniteness on $[0, 1]$, defines the canonical $n$-dimensional centered equicorrelated Gaussian
measure on `EuclideanSpace ℝ (Fin n)`, the simultaneous acceptance probability $H_n(\rho, c)$ and
family-wise error rate $\mathrm{FWER}_n(\rho, c)$, the chord line $\mathscr{L}_n(\rho, a)$, the
latent-factor representation $X_i = \theta + Z_i$, the one-dimensional Gaussian mixture integral
formula $H_n(\rho, c) = \mathbb{E}[\Phi(d)^n]$ for $\rho \in [0, 1)$, coordinate independence at
$\rho = 0$, almost-sure coordinate equality at $\rho = 1$, exact endpoint evaluations, and
continuity on $[0, 1]$.

## Main declarations

- `Papers.arxiv_1908_02193.posSemidef_equicorr`: positive semidefiniteness of
  `Matrix.equicorr (Fin n) ρ` for $\rho \in [0, 1]$.
- `Papers.arxiv_1908_02193.equicorrelatedGaussian`,
  `Papers.arxiv_1908_02193.equicorrelatedGaussian_def`,
  `Papers.arxiv_1908_02193.hasLaw_eval_equicorrelatedGaussian`,
  `Papers.arxiv_1908_02193.covariance_eval_equicorrelatedGaussian_of_ne`,
  `Papers.arxiv_1908_02193.variance_eval_equicorrelatedGaussian`,
  `Papers.arxiv_1908_02193.iIndepFun_eval_equicorrelatedGaussian_zero`,
  `Papers.arxiv_1908_02193.ae_eq_coord_equicorrelatedGaussian_one`,
  `Papers.arxiv_1908_02193.ae_eq_coord_of_hasLaw_equicorrelatedGaussian_one`: the canonical
  centered equicorrelated normal measure, its standard normal marginals, pairwise covariances,
  coordinate independence at $\rho = 0$, and almost-sure equality $X_i = X_j$ at $\rho = 1$.
- `Papers.arxiv_1908_02193.equicorrelatedAcceptanceProb`,
  `Papers.arxiv_1908_02193.equicorrelatedFWER`,
  `Papers.arxiv_1908_02193.measureReal_forall_le_of_hasLaw_equicorrelatedGaussian`,
  `Papers.arxiv_1908_02193.measureReal_exists_gt_of_hasLaw_equicorrelatedGaussian`,
  `Papers.arxiv_1908_02193.equicorrelatedAcceptanceProb_add_fwer`,
  `Papers.arxiv_1908_02193.fwerChordLine`: simultaneous acceptance probability $H_n(\rho, c)$,
  family-wise error rate $\mathrm{FWER}_n(\rho, c)$, random-vector `HasLaw` bridges,
  complementarity, and the chord line $\mathscr{L}_n(\rho, a)$.
- `Papers.arxiv_1908_02193.equicorrelatedThresholdShift`,
  `Papers.arxiv_1908_02193.equicorrelatedLatentVec`,
  `Papers.arxiv_1908_02193.map_equicorrelatedLatentVec_pi`,
  `Papers.arxiv_1908_02193.hasLaw_latentFactor_equicorrelatedGaussian`,
  `Papers.arxiv_1908_02193.equicorrelatedAcceptanceProb_eq_integral_gaussianReal`,
  `Papers.arxiv_1908_02193.equicorrelatedAcceptanceProb_eq_integral_pdf`: latent-factor
  decomposition and Gaussian mixture integral representations of $H_n(\rho, c)$ on $[0, 1)$.
- `Papers.arxiv_1908_02193.equicorrelatedAcceptanceProb_zero`,
  `Papers.arxiv_1908_02193.equicorrelatedFWER_zero`,
  `Papers.arxiv_1908_02193.equicorrelatedAcceptanceProb_one`,
  `Papers.arxiv_1908_02193.equicorrelatedFWER_one`,
  `Papers.arxiv_1908_02193.equicorrelatedFWER_zero_eq_fwerChordLine`,
  `Papers.arxiv_1908_02193.equicorrelatedFWER_one_eq_fwerChordLine`,
  `Papers.arxiv_1908_02193.continuousOn_equicorrelatedAcceptanceProb`,
  `Papers.arxiv_1908_02193.continuousOn_equicorrelatedFWER`: closed-form endpoint values at
  $\rho = 0$ and $\rho = 1$, chord-line endpoint agreement, and continuity on $[0, 1]$.

## Source correspondence

`main.tex` (`arXiv:1908.02193v2`):
- Section 2 (`lines 56–73`) and Section 3.1 (`line 98`):
  `Papers.arxiv_1908_02193.posSemidef_equicorr`,
  `Papers.arxiv_1908_02193.equicorrelatedGaussian`,
  `Papers.arxiv_1908_02193.equicorrelatedGaussian_def`,
  `Papers.arxiv_1908_02193.integral_eval_equicorrelatedGaussian`,
  `Papers.arxiv_1908_02193.covMatrix_equicorrelatedGaussian`,
  `Papers.arxiv_1908_02193.measurePreserving_eval_equicorrelatedGaussian`,
  `Papers.arxiv_1908_02193.hasLaw_eval_equicorrelatedGaussian`,
  `Papers.arxiv_1908_02193.covariance_eval_equicorrelatedGaussian`,
  `Papers.arxiv_1908_02193.covariance_eval_equicorrelatedGaussian_of_ne`,
  `Papers.arxiv_1908_02193.variance_eval_equicorrelatedGaussian`,
  `Papers.arxiv_1908_02193.equicorrelatedAcceptanceProb`,
  `Papers.arxiv_1908_02193.equicorrelatedAcceptanceProb_def`,
  `Papers.arxiv_1908_02193.equicorrelatedFWER`,
  `Papers.arxiv_1908_02193.equicorrelatedFWER_def`,
  `Papers.arxiv_1908_02193.measureReal_forall_le_of_hasLaw_equicorrelatedGaussian`,
  `Papers.arxiv_1908_02193.measureReal_exists_gt_of_hasLaw_equicorrelatedGaussian`,
  `Papers.arxiv_1908_02193.equicorrelatedAcceptanceProb_add_fwer`,
  `Papers.arxiv_1908_02193.equicorrelatedAcceptanceProb_eq_one_sub_fwer`,
  `Papers.arxiv_1908_02193.equicorrelatedFWER_eq_one_sub_acceptanceProb`,
  `Papers.arxiv_1908_02193.equicorrelatedAcceptanceProb_nonneg`,
  `Papers.arxiv_1908_02193.equicorrelatedAcceptanceProb_le_one`,
  `Papers.arxiv_1908_02193.equicorrelatedFWER_nonneg`,
  `Papers.arxiv_1908_02193.equicorrelatedFWER_le_one`,
  `Papers.arxiv_1908_02193.equicorrelatedAcceptanceProb_zero_dim`,
  `Papers.arxiv_1908_02193.equicorrelatedFWER_zero_dim`.
- Section 3, Notes 1–2 and chord line (`lines 83–87`, Section 5 `line 250`):
  `Papers.arxiv_1908_02193.iIndepFun_eval_equicorrelatedGaussian_zero`,
  `Papers.arxiv_1908_02193.ae_eq_coord_equicorrelatedGaussian_one`,
  `Papers.arxiv_1908_02193.ae_eq_coord_of_hasLaw_equicorrelatedGaussian_one`,
  `Papers.arxiv_1908_02193.fwerChordLine`, `Papers.arxiv_1908_02193.fwerChordLine_def`,
  `Papers.arxiv_1908_02193.fwerChordLine_zero`, `Papers.arxiv_1908_02193.fwerChordLine_one`,
  `Papers.arxiv_1908_02193.fwerChordLine_eq_affine_comb`,
  `Papers.arxiv_1908_02193.equicorrelatedAcceptanceProb_zero`,
  `Papers.arxiv_1908_02193.equicorrelatedFWER_zero`,
  `Papers.arxiv_1908_02193.equicorrelatedAcceptanceProb_one`,
  `Papers.arxiv_1908_02193.equicorrelatedFWER_one`,
  `Papers.arxiv_1908_02193.equicorrelatedFWER_zero_eq_fwerChordLine`,
  `Papers.arxiv_1908_02193.equicorrelatedFWER_one_eq_fwerChordLine`,
  `Papers.arxiv_1908_02193.continuousOn_equicorrelatedAcceptanceProb`,
  `Papers.arxiv_1908_02193.continuousOn_equicorrelatedFWER`.
- Section 3.1 (`lines 96–116`):
  `Papers.arxiv_1908_02193.equicorrelatedThresholdShift`,
  `Papers.arxiv_1908_02193.equicorrelatedThresholdShift_def`,
  `Papers.arxiv_1908_02193.equicorrelatedThresholdShift_zero_left`,
  `Papers.arxiv_1908_02193.equicorrelatedLatentVec`,
  `Papers.arxiv_1908_02193.equicorrelatedLatentVec_def`,
  `Papers.arxiv_1908_02193.equicorrelatedLatentVec_apply`,
  `Papers.arxiv_1908_02193.hasLaw_latentFactor_equicorrelatedGaussian`,
  `Papers.arxiv_1908_02193.hasLaw_equicorrelatedLatentVec_pi`,
  `Papers.arxiv_1908_02193.map_equicorrelatedLatentVec_pi`,
  `Papers.arxiv_1908_02193.equicorrelatedAcceptanceProb_eq_integral_gaussianReal`,
  `Papers.arxiv_1908_02193.equicorrelatedAcceptanceProb_eq_integral_pdf`.
-/

public section

noncomputable section

open ProbabilityTheory MeasureTheory Filter Set Real Complex Matrix WithLp
open scoped Topology NNReal RealInnerProductSpace

namespace Papers.arxiv_1908_02193

/-! ### Equicorrelated covariance matrix and canonical equicorrelated normal measure -/

private lemma dotProduct_equicorr_mulVec (n : ℕ) (ρ : ℝ) (x : Fin n → ℝ) :
    x ⬝ᵥ Matrix.equicorr (Fin n) ρ *ᵥ x =
      (1 - ρ) * ∑ i, x i ^ 2 + ρ * (∑ i, x i) ^ 2 := by
  rw [Matrix.equicorr_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul]
  simp only [smul_eq_mul, dotProduct, Matrix.mulVec, Matrix.of_apply, one_mul,
    ← Finset.sum_mul, ← sq]

/-- For $\rho \in [0, 1]$, `Matrix.equicorr (Fin n) ρ` is positive semidefinite. -/
theorem posSemidef_equicorr {n : ℕ} {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 1) :
    (Matrix.equicorr (Fin n) ρ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_equicorr (Fin n) ρ) fun x ↦ ?_
  rw [star_trivial, dotProduct_equicorr_mulVec]
  exact add_nonneg
    (mul_nonneg (sub_nonneg.mpr hρ.2) (Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i)))
    (mul_nonneg hρ.1 (sq_nonneg _))

/-- The canonical $n$-dimensional centered equicorrelated normal distribution
$N_n(0, (1 - \rho) I_n + \rho J_n)$ on `EuclideanSpace ℝ (Fin n)`. -/
def equicorrelatedGaussian (n : ℕ) (ρ : ℝ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  multivariateGaussian 0 (Matrix.equicorr (Fin n) ρ)

/-- Defining formula for `Papers.arxiv_1908_02193.equicorrelatedGaussian`. -/
theorem equicorrelatedGaussian_def (n : ℕ) (ρ : ℝ) :
    equicorrelatedGaussian n ρ = multivariateGaussian 0 (Matrix.equicorr (Fin n) ρ) := by
  rfl

/-- `Papers.arxiv_1908_02193.equicorrelatedGaussian` is a Gaussian measure on
`EuclideanSpace ℝ (Fin n)`. -/
instance isGaussian_equicorrelatedGaussian (n : ℕ) (ρ : ℝ) :
    IsGaussian (equicorrelatedGaussian n ρ) := by
  rw [equicorrelatedGaussian_def]
  infer_instance

/-- `Papers.arxiv_1908_02193.equicorrelatedGaussian` is a probability measure on
`EuclideanSpace ℝ (Fin n)`. -/
instance isProbabilityMeasure_equicorrelatedGaussian (n : ℕ) (ρ : ℝ) :
    IsProbabilityMeasure (equicorrelatedGaussian n ρ) := by
  rw [equicorrelatedGaussian_def]
  infer_instance

/-- Each coordinate has zero mean under `Papers.arxiv_1908_02193.equicorrelatedGaussian`. -/
@[simp]
theorem integral_eval_equicorrelatedGaussian (n : ℕ) (ρ : ℝ) (i : Fin n) :
    ∫ x, x i ∂equicorrelatedGaussian n ρ = 0 := by
  simp [equicorrelatedGaussian_def]

/-- For $\rho \in [0, 1]$, the covariance matrix of
`Papers.arxiv_1908_02193.equicorrelatedGaussian` is `Matrix.equicorr (Fin n) ρ`. -/
theorem covMatrix_equicorrelatedGaussian {n : ℕ} {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 1) :
    TauCeti.covMatrix (equicorrelatedGaussian n ρ) = Matrix.equicorr (Fin n) ρ := by
  rw [equicorrelatedGaussian_def]
  exact TauCeti.Probability.covMatrix_multivariateGaussian 0 (posSemidef_equicorr hρ)

/-- For $\rho \in [0, 1]$, each coordinate projection preserves measure from
`Papers.arxiv_1908_02193.equicorrelatedGaussian` to the standard normal law `gaussianReal 0 1`. -/
theorem measurePreserving_eval_equicorrelatedGaussian {n : ℕ} {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 1)
    (i : Fin n) :
    MeasurePreserving (fun x : EuclideanSpace ℝ (Fin n) ↦ x i)
      (equicorrelatedGaussian n ρ) (gaussianReal 0 1) := by
  simpa [equicorrelatedGaussian_def] using
    measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin n)))
      (posSemidef_equicorr hρ) (i := i)

/-- For $\rho \in [0, 1]$, each coordinate of `Papers.arxiv_1908_02193.equicorrelatedGaussian` has
the standard normal law `gaussianReal 0 1`. -/
theorem hasLaw_eval_equicorrelatedGaussian {n : ℕ} {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 1) (i : Fin n) :
    HasLaw (fun x : EuclideanSpace ℝ (Fin n) ↦ x i)
      (gaussianReal 0 1) (equicorrelatedGaussian n ρ) :=
  (measurePreserving_eval_equicorrelatedGaussian hρ i).hasLaw

/-- Entrywise coordinate covariance under `Papers.arxiv_1908_02193.equicorrelatedGaussian` for
$\rho \in [0, 1]$. -/
theorem covariance_eval_equicorrelatedGaussian {n : ℕ} {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 1)
    (i j : Fin n) :
    cov[fun x ↦ x i, fun x ↦ x j; equicorrelatedGaussian n ρ] =
      Matrix.equicorr (Fin n) ρ i j := by
  rw [equicorrelatedGaussian_def]
  exact covariance_eval_multivariateGaussian (posSemidef_equicorr hρ) i j

/-- Distinct coordinates of `Papers.arxiv_1908_02193.equicorrelatedGaussian` have covariance
$\rho$ when $\rho \in [0, 1]$. -/
theorem covariance_eval_equicorrelatedGaussian_of_ne {n : ℕ} {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 1)
    {i j : Fin n} (hij : i ≠ j) :
    cov[fun x ↦ x i, fun x ↦ x j; equicorrelatedGaussian n ρ] = ρ := by
  simp [covariance_eval_equicorrelatedGaussian hρ i j, Matrix.equicorr_apply, hij]

/-- Each coordinate of `Papers.arxiv_1908_02193.equicorrelatedGaussian` has unit variance when
$\rho \in [0, 1]$. -/
theorem variance_eval_equicorrelatedGaussian {n : ℕ} {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 1) (i : Fin n) :
    Var[fun x ↦ x i; equicorrelatedGaussian n ρ] = 1 := by
  simp [equicorrelatedGaussian_def,
    variance_eval_multivariateGaussian (posSemidef_equicorr hρ) i,
    Matrix.equicorr_apply]

/-- At zero correlation ($\rho = 0$), the coordinates of
`Papers.arxiv_1908_02193.equicorrelatedGaussian` are mutually independent. -/
theorem iIndepFun_eval_equicorrelatedGaussian_zero (n : ℕ) :
    iIndepFun (fun (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) ↦ x i)
      (equicorrelatedGaussian n 0) := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hid : HasGaussianLaw (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (equicorrelatedGaussian n 0) :=
    ⟨aemeasurable_id, by simpa using isGaussian_equicorrelatedGaussian n 0⟩
  have hfun : HasGaussianLaw (fun (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) ↦ x i)
      (equicorrelatedGaussian n 0) :=
    hid.map_equiv (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ))
  exact HasGaussianLaw.iIndepFun_of_covariance_eq_zero hfun fun i j hij ↦
    covariance_eval_equicorrelatedGaussian_of_ne h0 hij

/-! ### Acceptance probability, family-wise error rate, and chord line -/

/-- The simultaneous acceptance probability $H_n(\rho, c) = P(X_i \le c \;\forall i)$ under the
$n$-dimensional centered equicorrelated normal distribution with correlation $\rho$ and one-sided
critical threshold $c$. -/
def equicorrelatedAcceptanceProb (n : ℕ) (ρ c : ℝ) : ℝ :=
  (equicorrelatedGaussian n ρ).real {x | ∀ i : Fin n, x i ≤ c}

/-- Defining formula for `Papers.arxiv_1908_02193.equicorrelatedAcceptanceProb`. -/
theorem equicorrelatedAcceptanceProb_def (n : ℕ) (ρ c : ℝ) :
    equicorrelatedAcceptanceProb n ρ c =
      (equicorrelatedGaussian n ρ).real {x | ∀ i : Fin n, x i ≤ c} := by
  rfl

/-- The family-wise error rate $\mathrm{FWER}_n(\rho, c) = P(\exists i,\, X_i > c)$ under the
$n$-dimensional centered equicorrelated normal distribution with correlation $\rho$ and one-sided
critical threshold $c$. -/
def equicorrelatedFWER (n : ℕ) (ρ c : ℝ) : ℝ :=
  (equicorrelatedGaussian n ρ).real {x | ∃ i : Fin n, c < x i}

/-- Defining formula for `Papers.arxiv_1908_02193.equicorrelatedFWER`. -/
theorem equicorrelatedFWER_def (n : ℕ) (ρ c : ℝ) :
    equicorrelatedFWER n ρ c =
      (equicorrelatedGaussian n ρ).real {x | ∃ i : Fin n, c < x i} := by
  rfl

private lemma measurableSet_forall_le_euclideanSpace (n : ℕ) (c : ℝ) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ≤ c} := by
  have heq : {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ≤ c} =
      ⋂ i : Fin n, {x : EuclideanSpace ℝ (Fin n) | x i ≤ c} := by
    ext x
    simp
  rw [heq]
  exact MeasurableSet.iInter fun i ↦ isClosed_le (by fun_prop) continuous_const |>.measurableSet

private lemma measurableSet_exists_gt_euclideanSpace (n : ℕ) (c : ℝ) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin n) | ∃ i : Fin n, c < x i} := by
  have heq : {x : EuclideanSpace ℝ (Fin n) | ∃ i : Fin n, c < x i} =
      {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ≤ c}ᶜ := by
    ext x
    simp
  rw [heq]
  exact (measurableSet_forall_le_euclideanSpace n c).compl

/-- For any random vector $X$ having law `equicorrelatedGaussian n ρ`, the probability that all
coordinates are at most $c$ equals `equicorrelatedAcceptanceProb n ρ c`. -/
theorem measureReal_forall_le_of_hasLaw_equicorrelatedGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} {ρ : ℝ}
    {X : Ω → EuclideanSpace ℝ (Fin n)} (hX : HasLaw X (equicorrelatedGaussian n ρ) P) (c : ℝ) :
    P.real {ω | ∀ i : Fin n, X ω i ≤ c} = equicorrelatedAcceptanceProb n ρ c := by
  rw [equicorrelatedAcceptanceProb_def]
  exact hX.measureReal_eq (p := fun x : EuclideanSpace ℝ (Fin n) ↦ ∀ i : Fin n, x i ≤ c)
    (measurableSet_forall_le_euclideanSpace n c)

/-- For any random vector $X$ having law `equicorrelatedGaussian n ρ`, the probability that at
least one coordinate exceeds $c$ equals `equicorrelatedFWER n ρ c`. -/
theorem measureReal_exists_gt_of_hasLaw_equicorrelatedGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} {ρ : ℝ}
    {X : Ω → EuclideanSpace ℝ (Fin n)} (hX : HasLaw X (equicorrelatedGaussian n ρ) P) (c : ℝ) :
    P.real {ω | ∃ i : Fin n, c < X ω i} = equicorrelatedFWER n ρ c := by
  rw [equicorrelatedFWER_def]
  exact hX.measureReal_eq (p := fun x : EuclideanSpace ℝ (Fin n) ↦ ∃ i : Fin n, c < x i)
    (measurableSet_exists_gt_euclideanSpace n c)

/-- The simultaneous acceptance probability and family-wise error rate sum to $1$. -/
theorem equicorrelatedAcceptanceProb_add_fwer (n : ℕ) (ρ c : ℝ) :
    equicorrelatedAcceptanceProb n ρ c + equicorrelatedFWER n ρ c = 1 := by
  have hmeas := measurableSet_forall_le_euclideanSpace n c
  have hcompl : {x : EuclideanSpace ℝ (Fin n) | ∃ i : Fin n, c < x i} =
      {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ≤ c}ᶜ := by
    ext x
    simp
  rw [equicorrelatedAcceptanceProb_def, equicorrelatedFWER_def, hcompl,
    ← measureReal_union disjoint_compl_right hmeas.compl, Set.union_compl_self, probReal_univ]

/-- The simultaneous acceptance probability equals one minus the family-wise error rate. -/
theorem equicorrelatedAcceptanceProb_eq_one_sub_fwer (n : ℕ) (ρ c : ℝ) :
    equicorrelatedAcceptanceProb n ρ c = 1 - equicorrelatedFWER n ρ c := by
  linarith [equicorrelatedAcceptanceProb_add_fwer n ρ c]

/-- The family-wise error rate equals one minus the simultaneous acceptance probability. -/
theorem equicorrelatedFWER_eq_one_sub_acceptanceProb (n : ℕ) (ρ c : ℝ) :
    equicorrelatedFWER n ρ c = 1 - equicorrelatedAcceptanceProb n ρ c := by
  linarith [equicorrelatedAcceptanceProb_add_fwer n ρ c]

/-- `Papers.arxiv_1908_02193.equicorrelatedAcceptanceProb` is nonnegative. -/
theorem equicorrelatedAcceptanceProb_nonneg (n : ℕ) (ρ c : ℝ) :
    0 ≤ equicorrelatedAcceptanceProb n ρ c := by
  rw [equicorrelatedAcceptanceProb_def]
  exact measureReal_nonneg

/-- `Papers.arxiv_1908_02193.equicorrelatedFWER` is nonnegative. -/
theorem equicorrelatedFWER_nonneg (n : ℕ) (ρ c : ℝ) :
    0 ≤ equicorrelatedFWER n ρ c := by
  rw [equicorrelatedFWER_def]
  exact measureReal_nonneg

/-- `Papers.arxiv_1908_02193.equicorrelatedAcceptanceProb` is at most $1$. -/
theorem equicorrelatedAcceptanceProb_le_one (n : ℕ) (ρ c : ℝ) :
    equicorrelatedAcceptanceProb n ρ c ≤ 1 := by
  linarith [equicorrelatedAcceptanceProb_add_fwer n ρ c, equicorrelatedFWER_nonneg n ρ c]

/-- `Papers.arxiv_1908_02193.equicorrelatedFWER` is at most $1$. -/
theorem equicorrelatedFWER_le_one (n : ℕ) (ρ c : ℝ) :
    equicorrelatedFWER n ρ c ≤ 1 := by
  linarith [equicorrelatedAcceptanceProb_add_fwer n ρ c, equicorrelatedAcceptanceProb_nonneg n ρ c]

/-- For zero hypotheses ($n = 0$), the simultaneous acceptance probability is $1$. -/
@[simp, grind =]
theorem equicorrelatedAcceptanceProb_zero_dim (ρ c : ℝ) :
    equicorrelatedAcceptanceProb 0 ρ c = 1 := by
  have huniv : {x : EuclideanSpace ℝ (Fin 0) | ∀ i : Fin 0, x i ≤ c} = Set.univ := by
    ext x
    simp
  rw [equicorrelatedAcceptanceProb_def, huniv, probReal_univ]

/-- For zero hypotheses ($n = 0$), the family-wise error rate is $0$. -/
@[simp, grind =]
theorem equicorrelatedFWER_zero_dim (ρ c : ℝ) :
    equicorrelatedFWER 0 ρ c = 0 := by
  rw [equicorrelatedFWER_eq_one_sub_acceptanceProb, equicorrelatedAcceptanceProb_zero_dim, sub_self]

/-- The chord line $\mathscr{L}_n(\rho, a) = a + (1 - \rho)(1 - a - (1 - a)^n)$ joining
$(0, 1 - (1 - a)^n)$ and $(1, a)$ as a function of the equicorrelation $\rho$ at per-hypothesis
test size $a$. -/
def fwerChordLine (n : ℕ) (ρ a : ℝ) : ℝ :=
  a + (1 - ρ) * (1 - a - (1 - a) ^ n)

/-- Defining formula for `Papers.arxiv_1908_02193.fwerChordLine`. -/
theorem fwerChordLine_def (n : ℕ) (ρ a : ℝ) :
    fwerChordLine n ρ a = a + (1 - ρ) * (1 - a - (1 - a) ^ n) := by
  rfl

/-- At $\rho = 0$, the chord line takes the independent-case value $1 - (1 - a)^n$. -/
@[simp, grind =]
theorem fwerChordLine_zero (n : ℕ) (a : ℝ) :
    fwerChordLine n 0 a = 1 - (1 - a) ^ n := by
  rw [fwerChordLine_def]
  ring

/-- At $\rho = 1$, the chord line takes the completely-correlated value $a$. -/
@[simp, grind =]
theorem fwerChordLine_one (n : ℕ) (a : ℝ) :
    fwerChordLine n 1 a = a := by
  rw [fwerChordLine_def]
  ring

/-- Convex-combination form $\mathscr{L}_n(\rho, a) = (1 - \rho)(1 - (1 - a)^n) + \rho a$ of
`Papers.arxiv_1908_02193.fwerChordLine`. -/
theorem fwerChordLine_eq_affine_comb (n : ℕ) (ρ a : ℝ) :
    fwerChordLine n ρ a = (1 - ρ) * (1 - (1 - a) ^ n) + ρ * a := by
  rw [fwerChordLine_def]
  ring

/-! ### Latent-factor representation and Gaussian mixture integral -/

/-- The shifted and rescaled normal threshold
$d(\rho, c, z) = (c + \sqrt{\rho}\,z) / \sqrt{1 - \rho}$ appearing in the Gaussian mixture
representation of the equicorrelated acceptance probability. -/
def equicorrelatedThresholdShift (ρ c z : ℝ) : ℝ :=
  (c + √ρ * z) / √(1 - ρ)

/-- Defining formula for `Papers.arxiv_1908_02193.equicorrelatedThresholdShift`. -/
theorem equicorrelatedThresholdShift_def (ρ c z : ℝ) :
    equicorrelatedThresholdShift ρ c z = (c + √ρ * z) / √(1 - ρ) := by
  rfl

/-- At $\rho = 0$, `Papers.arxiv_1908_02193.equicorrelatedThresholdShift` simplifies to $c$. -/
@[simp, grind =]
theorem equicorrelatedThresholdShift_zero_left (c z : ℝ) :
    equicorrelatedThresholdShift 0 c z = c := by
  simp [equicorrelatedThresholdShift_def]

/-- The canonical latent-factor map $\omega \mapsto (\sqrt{\rho}\,\omega_0 +
\sqrt{1 - \rho}\,\omega_{i+1})_{i < n}$ transporting $(n + 1)$ independent standard Gaussian
coordinates to an $n$-dimensional equicorrelated Gaussian vector. -/
def equicorrelatedLatentVec (n : ℕ) (ρ : ℝ) (ω : Fin (n + 1) → ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  toLp 2 (fun i : Fin n ↦ √ρ * ω 0 + √(1 - ρ) * ω i.succ)

/-- Defining formula for `Papers.arxiv_1908_02193.equicorrelatedLatentVec`. -/
theorem equicorrelatedLatentVec_def (n : ℕ) (ρ : ℝ) (ω : Fin (n + 1) → ℝ) :
    equicorrelatedLatentVec n ρ ω =
      toLp 2 (fun i : Fin n ↦ √ρ * ω 0 + √(1 - ρ) * ω i.succ) := by
  rfl

/-- Coordinatewise evaluation of `Papers.arxiv_1908_02193.equicorrelatedLatentVec`. -/
@[simp, grind =]
theorem equicorrelatedLatentVec_apply (n : ℕ) (ρ : ℝ) (ω : Fin (n + 1) → ℝ) (i : Fin n) :
    equicorrelatedLatentVec n ρ ω i = √ρ * ω 0 + √(1 - ρ) * ω i.succ := by
  rfl

/-- General latent-factor representation: if $\theta \sim N(0, \rho)$ and
$Z_0, \dots, Z_{n-1} \sim N(0, 1 - \rho)$ are mutually independent for $\rho \in [0, 1]$, then the
random vector $(\theta + Z_i)_{i < n}$ has law `equicorrelatedGaussian n ρ`. -/
theorem hasLaw_latentFactor_equicorrelatedGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} {ρ : ℝ}
    (hρ : ρ ∈ Set.Icc 0 1) {θ : Ω → ℝ} {Z : Fin n → Ω → ℝ}
    (hindep : iIndepFun (β := fun _ ↦ ℝ) (Fin.cons θ Z) P)
    (hθ : HasLaw θ (gaussianReal 0 ρ.toNNReal) P)
    (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 (1 - ρ).toNNReal) P) :
    HasLaw (fun ω ↦ toLp 2 (fun i ↦ θ ω + Z i ω)) (equicorrelatedGaussian n ρ) P := by
  let ν : Fin (n + 1) → Measure ℝ :=
    Fin.cons (gaussianReal 0 ρ.toNNReal) (fun _ ↦ gaussianReal 0 (1 - ρ).toNNReal)
  have htuple : HasLaw (fun ω j ↦ Fin.cons (α := fun _ ↦ Ω → ℝ) θ Z j ω) (Measure.pi ν) P :=
    hindep.hasLaw_pi (fun j ↦ Fin.cases hθ hZ j)
  let addMap : (Fin (n + 1) → ℝ) → EuclideanSpace ℝ (Fin n) :=
    fun y ↦ toLp 2 (fun i : Fin n ↦ y 0 + y i.succ)
  have hadd_meas : Measurable addMap := by fun_prop
  have hcomp : HasLaw (fun ω ↦ toLp 2 (fun i ↦ θ ω + Z i ω)) ((Measure.pi ν).map addMap) P :=
    (hasLaw_map hadd_meas.aemeasurable).fun_comp htuple
  suffices hmap : (Measure.pi ν).map addMap = equicorrelatedGaussian n ρ by
    rwa [hmap] at hcomp
  have : ∀ j, IsProbabilityMeasure (ν j) := fun j ↦
    Fin.cases (by simp only [ν, Fin.cons_zero]; infer_instance)
      (fun i ↦ by simp only [ν, Fin.cons_succ]; infer_instance) j
  apply Measure.ext_of_charFun (E := EuclideanSpace ℝ (Fin n))
  ext t
  let s : EuclideanSpace ℝ (Fin (n + 1)) := toLp 2 (Fin.cons (∑ i, t i) (fun i ↦ t i))
  have hinner (y : Fin (n + 1) → ℝ) : ⟪addMap y, t⟫ = ⟪toLp 2 y, s⟫ := by
    simp only [addMap, s, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_add, Finset.sum_add_distrib,
      Finset.sum_mul]
  have hchar_lhs : charFun ((Measure.pi ν).map addMap) t = ∏ j, charFun (ν j) (s j) := by
    rw [charFun_apply, integral_map hadd_meas.aemeasurable (by fun_prop)]
    simp_rw [hinner]
    rw [← integral_map (φ := (toLp 2 : (Fin (n + 1) → ℝ) → EuclideanSpace ℝ (Fin (n + 1))))
      (f := fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ cexp (↑⟪x, s⟫ * I))
      (Measurable.aemeasurable (by fun_prop)) (by fun_prop),
      ← charFun_apply, charFun_pi]
  rw [hchar_lhs, Fin.prod_univ_succ, equicorrelatedGaussian_def,
    charFun_multivariateGaussian (posSemidef_equicorr hρ)]
  simp only [ν, s, Fin.cons_zero, Fin.cons_succ, charFun_gaussianReal, ofReal_zero,
    mul_zero, zero_mul, zero_sub, inner_zero_right]
  rw [← Complex.exp_sum, ← Complex.exp_add, dotProduct_equicorr_mulVec]
  congr 1
  have hρ_coe : ((ρ.toNNReal : ℝ≥0) : ℝ) = ρ := Real.coe_toNNReal ρ hρ.1
  have h1ρ_coe : (((1 - ρ).toNNReal : ℝ≥0) : ℝ) = 1 - ρ :=
    Real.coe_toNNReal (1 - ρ) (sub_nonneg.mpr hρ.2)
  push_cast [hρ_coe, h1ρ_coe]
  rw [Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.mul_sum]
  ring

/-- Under the $(n + 1)$-fold product of standard normal laws, `equicorrelatedLatentVec n ρ` has law
`equicorrelatedGaussian n ρ` for every $\rho \in [0, 1]$. -/
theorem hasLaw_equicorrelatedLatentVec_pi {n : ℕ} {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 1) :
    HasLaw (equicorrelatedLatentVec n ρ) (equicorrelatedGaussian n ρ)
      (Measure.pi (fun _ : Fin (n + 1) ↦ gaussianReal 0 1)) := by
  let μ := Measure.pi (fun _ : Fin (n + 1) ↦ gaussianReal 0 1)
  let c : Fin (n + 1) → ℝ := Fin.cons (√ρ) (fun _ ↦ √(1 - ρ))
  have hindep_id : iIndepFun (fun j (ω : Fin (n + 1) → ℝ) ↦ ω j) μ :=
    iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have hindep_scaled : iIndepFun (fun j (ω : Fin (n + 1) → ℝ) ↦ c j * ω j) μ :=
    hindep_id.comp (fun j x ↦ c j * x) (fun j ↦ by fun_prop)
  have hcons_eq : Fin.cons (α := fun _ ↦ (Fin (n + 1) → ℝ) → ℝ)
      (fun ω : Fin (n + 1) → ℝ ↦ √ρ * ω 0)
      (fun (i : Fin n) (ω : Fin (n + 1) → ℝ) ↦ √(1 - ρ) * ω i.succ) =
      fun j ω ↦ c j * ω j := by
    ext j ω
    cases j using Fin.cases <;> rfl
  have hindep : iIndepFun (β := fun _ ↦ ℝ)
      (Fin.cons (fun ω : Fin (n + 1) → ℝ ↦ √ρ * ω 0)
        (fun (i : Fin n) (ω : Fin (n + 1) → ℝ) ↦ √(1 - ρ) * ω i.succ)) μ := by
    rwa [hcons_eq]
  have h0_law : HasLaw (fun ω : Fin (n + 1) → ℝ ↦ √ρ * ω 0) (gaussianReal 0 ρ.toNNReal) μ := by
    have heval : HasLaw (fun ω : Fin (n + 1) → ℝ ↦ ω 0) (gaussianReal 0 1) μ :=
      (measurePreserving_eval (fun _ : Fin (n + 1) ↦ gaussianReal 0 1) 0).hasLaw
    convert gaussianReal_const_mul heval (√ρ) using 2
    · ring
    · ext
      simp [Real.sq_sqrt hρ.1, Real.coe_toNNReal ρ hρ.1]
  have hi_law (i : Fin n) :
      HasLaw (fun ω : Fin (n + 1) → ℝ ↦ √(1 - ρ) * ω i.succ)
        (gaussianReal 0 (1 - ρ).toNNReal) μ := by
    have heval : HasLaw (fun ω : Fin (n + 1) → ℝ ↦ ω i.succ) (gaussianReal 0 1) μ :=
      (measurePreserving_eval (fun _ : Fin (n + 1) ↦ gaussianReal 0 1) i.succ).hasLaw
    have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ.2
    convert gaussianReal_const_mul heval (√(1 - ρ)) using 2
    · ring
    · ext
      simp [Real.sq_sqrt h1ρ, Real.coe_toNNReal (1 - ρ) h1ρ]
  exact hasLaw_latentFactor_equicorrelatedGaussian hρ hindep h0_law hi_law

/-- Pushing forward the $(n + 1)$-fold standard normal product measure along
`equicorrelatedLatentVec n ρ` yields `equicorrelatedGaussian n ρ` for $\rho \in [0, 1]$. -/
theorem map_equicorrelatedLatentVec_pi {n : ℕ} {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 1) :
    (Measure.pi (fun _ : Fin (n + 1) ↦ gaussianReal 0 1)).map
      (equicorrelatedLatentVec n ρ) = equicorrelatedGaussian n ρ :=
  (hasLaw_equicorrelatedLatentVec_pi hρ).map_eq

/-- Gaussian mixture expectation formula for the simultaneous acceptance probability on
$\rho \in [0, 1)$:
$H_n(\rho, c) = \int \Phi((c + \sqrt{\rho}\,z) / \sqrt{1 - \rho})^n\,\mathrm{d}N(0, 1)(z)$. -/
theorem equicorrelatedAcceptanceProb_eq_integral_gaussianReal {n : ℕ} {ρ : ℝ}
    (hρ : ρ ∈ Set.Ico 0 1) (c : ℝ) :
    equicorrelatedAcceptanceProb n ρ c =
      ∫ z, cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ c z) ^ n
        ∂gaussianReal 0 1 := by
  have hρ_icc : ρ ∈ Set.Icc 0 1 := ⟨hρ.1, hρ.2.le⟩
  have h1ρ_pos : 0 < 1 - ρ := sub_pos.mpr hρ.2
  have hsqrt_pos : 0 < √(1 - ρ) := Real.sqrt_pos.mpr h1ρ_pos
  let μ₁ : Measure ℝ := gaussianReal 0 1
  let μ₂ : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)
  have hmp_split : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0)
      (Measure.pi (fun _ : Fin (n + 1) ↦ gaussianReal 0 1)) (μ₁.prod μ₂) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ gaussianReal 0 1) 0
  have hmp_neg : MeasurePreserving (Neg.neg : ℝ → ℝ) μ₁ μ₁ :=
    { measurable := measurable_neg
      map_eq := by simpa [μ₁] using gaussianReal_map_neg (μ := 0) (v := 1) }
  have hmp_prod : MeasurePreserving (Prod.map (Neg.neg : ℝ → ℝ) (id : (Fin n → ℝ) → (Fin n → ℝ)))
      (μ₁.prod μ₂) (μ₁.prod μ₂) :=
    hmp_neg.prod (MeasurePreserving.id μ₂)
  let F : ℝ × (Fin n → ℝ) → EuclideanSpace ℝ (Fin n) :=
    fun p ↦ toLp 2 (fun i : Fin n ↦ -√ρ * p.1 + √(1 - ρ) * p.2 i)
  have hF_meas : Measurable F := by fun_prop
  have hcomp_eq : F ∘ Prod.map Neg.neg id ∘
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0 =
      equicorrelatedLatentVec n ρ := by
    ext ω i
    simp [F, MeasurableEquiv.piFinSuccAbove_apply, Fin.tail_def]
  have hF_law : HasLaw F (equicorrelatedGaussian n ρ) (μ₁.prod μ₂) := by
    refine ⟨hF_meas.aemeasurable, ?_⟩
    rw [← (hmp_prod.comp hmp_split).map_eq,
      Measure.map_map hF_meas (hmp_prod.comp hmp_split).measurable,
      hcomp_eq, map_equicorrelatedLatentVec_pi hρ_icc]
  rw [← measureReal_forall_le_of_hasLaw_equicorrelatedGaussian hF_law c]
  let S : Set (ℝ × (Fin n → ℝ)) := {p | ∀ i : Fin n, -√ρ * p.1 + √(1 - ρ) * p.2 i ≤ c}
  have hS_meas : MeasurableSet S := by
    have heq : S = ⋂ i : Fin n, {p : ℝ × (Fin n → ℝ) | -√ρ * p.1 + √(1 - ρ) * p.2 i ≤ c} := by
      ext p
      simp [S]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ isClosed_le (by fun_prop) continuous_const |>.measurableSet
  have hsec (z : ℝ) : Prod.mk z ⁻¹' S =
      Set.univ.pi (fun _ : Fin n ↦ Set.Iic (equicorrelatedThresholdShift ρ c z)) := by
    ext y
    simp only [S, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Iic,
      equicorrelatedThresholdShift_def]
    refine forall_congr' fun i ↦ ?_
    rw [le_div_iff₀ hsqrt_pos]
    constructor <;> intro h <;> linarith
  have hsec_meas (z : ℝ) :
      μ₂ (Prod.mk z ⁻¹' S) =
        ENNReal.ofReal (cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ c z) ^ n) := by
    rw [hsec z, Measure.pi_pi]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ofReal_cdf (μ := gaussianReal 0 1),
      ENNReal.ofReal_pow (cdf_nonneg (gaussianReal 0 1) _)]
  have hint : Integrable
      (fun z ↦ cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ c z) ^ n) μ₁ := by
    have hcont : Continuous
        (fun z ↦ cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ c z) ^ n) := by
      have hcdf_cont : Continuous (cdf (gaussianReal 0 1)) :=
        continuous_iff_continuousAt.mpr fun x ↦
          (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt
      have hshift_cont : Continuous (equicorrelatedThresholdShift ρ c) := by
        rw [funext (equicorrelatedThresholdShift_def ρ c)]
        fun_prop
      exact (hcdf_cont.comp hshift_cont).pow n
    refine Integrable.mono' (integrable_const (1 : ℝ)) hcont.aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    have h0 := cdf_nonneg (gaussianReal 0 1) (equicorrelatedThresholdShift ρ c z)
    have h1 := cdf_le_one (gaussianReal 0 1) (equicorrelatedThresholdShift ρ c z)
    rw [Real.norm_of_nonneg (pow_nonneg h0 n)]
    exact pow_le_one₀ h0 h1
  have hnonneg : ∀ z, 0 ≤ cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ c z) ^ n :=
    fun z ↦ pow_nonneg (cdf_nonneg (gaussianReal 0 1) _) n
  change (μ₁.prod μ₂).real S = _
  rw [measureReal_def, Measure.prod_apply hS_meas]
  simp_rw [hsec_meas]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnonneg),
    ENNReal.toReal_ofReal (integral_nonneg hnonneg)]

/-- Density-integral form of the simultaneous acceptance probability on $\rho \in [0, 1)$:
$H_n(\rho, c) = \int_{\mathbb{R}} \Phi((c + \sqrt{\rho}\,z) / \sqrt{1 - \rho})^n
\phi(z)\,\mathrm{d}z$. -/
theorem equicorrelatedAcceptanceProb_eq_integral_pdf {n : ℕ} {ρ : ℝ}
    (hρ : ρ ∈ Set.Ico 0 1) (c : ℝ) :
    equicorrelatedAcceptanceProb n ρ c =
      ∫ z, cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ c z) ^ n *
        gaussianPDFReal 0 1 z := by
  rw [equicorrelatedAcceptanceProb_eq_integral_gaussianReal hρ c,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm]

/-! ### Endpoint evaluations and continuity on $[0, 1]$ -/

/-- At zero correlation ($\rho = 0$, independent coordinates), the simultaneous acceptance
probability equals $(1 - Q(c))^n$. -/
theorem equicorrelatedAcceptanceProb_zero (n : ℕ) (c : ℝ) :
    equicorrelatedAcceptanceProb n 0 c = (1 - gaussianQ c) ^ n := by
  have h0 : (0 : ℝ) ∈ Set.Ico 0 1 := ⟨le_rfl, zero_lt_one⟩
  have hcdf : cdf (gaussianReal 0 1) c = 1 - gaussianQ c := by
    linarith [gaussianQ_eq_one_sub_cdf c]
  rw [equicorrelatedAcceptanceProb_eq_integral_gaussianReal h0 c]
  simp [hcdf]

/-- At zero correlation ($\rho = 0$, independent coordinates), the family-wise error rate equals
$1 - (1 - Q(c))^n$. -/
theorem equicorrelatedFWER_zero (n : ℕ) (c : ℝ) :
    equicorrelatedFWER n 0 c = 1 - (1 - gaussianQ c) ^ n := by
  rw [equicorrelatedFWER_eq_one_sub_acceptanceProb, equicorrelatedAcceptanceProb_zero]

/-- At unit correlation ($\rho = 1$), any two coordinates of
`Papers.arxiv_1908_02193.equicorrelatedGaussian` agree almost surely. -/
theorem ae_eq_coord_equicorrelatedGaussian_one (n : ℕ) (i j : Fin n) :
    ∀ᵐ x ∂equicorrelatedGaussian n 1, x i = x j := by
  have h1 : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hcont : Continuous (equicorrelatedLatentVec n 1) := by
    rw [funext (equicorrelatedLatentVec_def n 1)]
    fun_prop
  have hmeas : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | x i = x j} :=
    (isClosed_eq (by fun_prop) (by fun_prop)).measurableSet
  rw [← map_equicorrelatedLatentVec_pi (n := n) h1,
    ae_map_iff hcont.measurable.aemeasurable hmeas]
  exact ae_of_all _ fun ω ↦ by simp [equicorrelatedLatentVec_apply]

/-- For any random vector $X$ having law `Papers.arxiv_1908_02193.equicorrelatedGaussian n 1`,
any two coordinates agree almost surely. -/
theorem ae_eq_coord_of_hasLaw_equicorrelatedGaussian_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin n)} (hX : HasLaw X (equicorrelatedGaussian n 1) P)
    (i j : Fin n) :
    ∀ᵐ ω ∂P, X ω i = X ω j := by
  have hmeas : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | x i = x j} :=
    (isClosed_eq (by fun_prop) (by fun_prop)).measurableSet
  exact (ae_map_iff hX.aemeasurable hmeas).mp
    (hX.map_eq ▸ ae_eq_coord_equicorrelatedGaussian_one n i j)

/-- At unit correlation ($\rho = 1$, almost surely identical coordinates) with $n > 0$, the
simultaneous acceptance probability equals $1 - Q(c)$. -/
theorem equicorrelatedAcceptanceProb_one {n : ℕ} (hn : 0 < n) (c : ℝ) :
    equicorrelatedAcceptanceProb n 1 c = 1 - gaussianQ c := by
  have h1 : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  let μ := Measure.pi (fun _ : Fin (n + 1) ↦ gaussianReal 0 1)
  rw [← measureReal_forall_le_of_hasLaw_equicorrelatedGaussian
    (hasLaw_equicorrelatedLatentVec_pi h1) c]
  have hevent : {ω : Fin (n + 1) → ℝ | ∀ i : Fin n, equicorrelatedLatentVec n 1 ω i ≤ c} =
      (fun ω : Fin (n + 1) → ℝ ↦ ω 0) ⁻¹' Set.Iic c := by
    ext ω
    simp only [equicorrelatedLatentVec_apply, Real.sqrt_one, one_mul, sub_self, Real.sqrt_zero,
      zero_mul, add_zero, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic]
    exact ⟨fun h ↦ h ⟨0, hn⟩, fun h _ ↦ h⟩
  have heval : MeasurePreserving (fun ω : Fin (n + 1) → ℝ ↦ ω 0) μ (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : Fin (n + 1) ↦ gaussianReal 0 1) 0
  rw [hevent, ← map_measureReal_apply (by fun_prop) measurableSet_Iic, heval.map_eq, ← cdf_eq_real]
  linarith [gaussianQ_eq_one_sub_cdf c]

/-- At unit correlation ($\rho = 1$, almost surely identical coordinates) with $n > 0$, the
family-wise error rate equals $Q(c)$. -/
theorem equicorrelatedFWER_one {n : ℕ} (hn : 0 < n) (c : ℝ) :
    equicorrelatedFWER n 1 c = gaussianQ c := by
  rw [equicorrelatedFWER_eq_one_sub_acceptanceProb, equicorrelatedAcceptanceProb_one hn c]
  ring

/-- At $\rho = 0$, the family-wise error rate agrees with the chord line evaluated at per-hypothesis
size $\alpha_n = Q(c)$. -/
theorem equicorrelatedFWER_zero_eq_fwerChordLine (n : ℕ) (c : ℝ) :
    equicorrelatedFWER n 0 c = fwerChordLine n 0 (gaussianQ c) := by
  rw [equicorrelatedFWER_zero, fwerChordLine_zero]

/-- At $\rho = 1$ with $n > 0$, the family-wise error rate agrees with the chord line evaluated at
per-hypothesis size $\alpha_n = Q(c)$. -/
theorem equicorrelatedFWER_one_eq_fwerChordLine {n : ℕ} (hn : 0 < n) (c : ℝ) :
    equicorrelatedFWER n 1 c = fwerChordLine n 1 (gaussianQ c) := by
  rw [equicorrelatedFWER_one hn c, fwerChordLine_one]

/-- For $n > 0$, the simultaneous acceptance probability $\rho \mapsto H_n(\rho, c)$ is continuous
on the closed interval $[0, 1]$. -/
theorem continuousOn_equicorrelatedAcceptanceProb {n : ℕ} (hn : 0 < n) (c : ℝ) :
    ContinuousOn (fun ρ ↦ equicorrelatedAcceptanceProb n ρ c) (Set.Icc 0 1) := by
  have hcdf_cont : Continuous (cdf (gaussianReal 0 1)) :=
    continuous_iff_continuousAt.mpr fun x ↦
      (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt
  let F : ℝ → ℝ → ℝ := fun ρ z ↦
    if ρ < 1 then cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ c z) ^ n
    else (Set.Ioi (-c)).indicator (fun _ ↦ (1 : ℝ)) z
  have hF_meas (ρ : ℝ) : AEStronglyMeasurable (F ρ) (gaussianReal 0 1) := by
    by_cases hρ : ρ < 1
    · have hcont : Continuous (fun z ↦
          cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ c z) ^ n) := by
        have hshift : Continuous (equicorrelatedThresholdShift ρ c) := by
          rw [funext (equicorrelatedThresholdShift_def ρ c)]
          fun_prop
        exact (hcdf_cont.comp hshift).pow n
      simpa [F, hρ] using hcont.aestronglyMeasurable
    · simpa [F, hρ] using
        (aestronglyMeasurable_const.indicator measurableSet_Ioi :
          AEStronglyMeasurable ((Set.Ioi (-c)).indicator (fun _ ↦ (1 : ℝ))) (gaussianReal 0 1))
  have hF_bound (ρ z : ℝ) : ‖F ρ z‖ ≤ 1 := by
    dsimp only [F]
    split_ifs with hρ
    · have h0 := cdf_nonneg (gaussianReal 0 1) (equicorrelatedThresholdShift ρ c z)
      have h1 := cdf_le_one (gaussianReal 0 1) (equicorrelatedThresholdShift ρ c z)
      rw [Real.norm_of_nonneg (pow_nonneg h0 n)]
      exact pow_le_one₀ h0 h1
    · by_cases hz : z ∈ Set.Ioi (-c) <;> simp [hz]
  have hF_int_eq : Set.EqOn (fun ρ ↦ ∫ z, F ρ z ∂gaussianReal 0 1)
      (fun ρ ↦ equicorrelatedAcceptanceProb n ρ c) (Set.Icc 0 1) := by
    intro ρ hρ
    rcases lt_or_eq_of_le hρ.2 with hlt | rfl
    · simp only [F, hlt, ↓reduceIte]
      exact (equicorrelatedAcceptanceProb_eq_integral_gaussianReal ⟨hρ.1, hlt⟩ c).symm
    · simp only [F, lt_irrefl, ↓reduceIte]
      rw [integral_indicator_const (1 : ℝ) measurableSet_Ioi, smul_eq_mul, mul_one,
        ← gaussianQ_eq_measureReal_Ioi, gaussianQ_neg, equicorrelatedAcceptanceProb_one hn c]
  refine ContinuousOn.congr ?_ hF_int_eq.symm
  intro ρ₀ hρ₀
  refine continuousWithinAt_of_dominated
    (bound := fun _ ↦ (1 : ℝ))
    (Eventually.of_forall hF_meas)
    (Eventually.of_forall fun ρ ↦ ae_of_all _ (hF_bound ρ))
    (integrable_const 1) ?_
  rcases lt_or_eq_of_le hρ₀.2 with hlt | rfl
  · refine ae_of_all _ fun z ↦ ?_
    have hne : √(1 - ρ₀) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hlt)).ne'
    have hcont_at : ContinuousAt
        (fun ρ ↦ cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ c z) ^ n) ρ₀ := by
      have hshift_at : ContinuousAt (fun ρ ↦ equicorrelatedThresholdShift ρ c z) ρ₀ := by
        rw [funext fun ρ ↦ equicorrelatedThresholdShift_def ρ c z]
        exact ((continuousAt_const.add
          ((Real.continuous_sqrt.continuousAt).mul continuousAt_const)).div
          (Real.continuous_sqrt.continuousAt.comp
            (continuousAt_const.sub continuousAt_id)) hne)
      exact ((hcdf_cont.continuousAt.comp hshift_at).pow n)
    refine (hcont_at.congr ?_).continuousWithinAt
    filter_upwards [Iio_mem_nhds hlt] with ρ (hρ_lt : ρ < 1)
    simp [F, hρ_lt]
  · have hae_ne : ∀ᵐ z ∂gaussianReal 0 1, z ≠ -c := by
      have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
      exact ae_iff.mpr (by simp)
    filter_upwards [hae_ne] with z hz
    have hsub : Set.Icc (0 : ℝ) 1 ⊆ Set.Iio 1 ∪ {1} := fun ρ hρ ↦
      (lt_or_eq_of_le hρ.2).imp id Set.mem_singleton_iff.mpr
    refine (continuousWithinAt_union.mpr ⟨?_, continuousWithinAt_singleton⟩).mono hsub
    rw [ContinuousWithinAt]
    have hcongr : ∀ᶠ ρ in 𝓝[<] (1 : ℝ),
        F ρ z = cdf (gaussianReal 0 1) ((c + √ρ * z) * (√(1 - ρ))⁻¹) ^ n := by
      filter_upwards [self_mem_nhdsWithin] with ρ (hρ : ρ < 1)
      simp [F, hρ, equicorrelatedThresholdShift_def, div_eq_mul_inv]
    rw [tendsto_congr' hcongr]
    have hnum : Tendsto (fun ρ : ℝ ↦ c + √ρ * z) (𝓝[<] 1) (𝓝 (c + z)) := by
      have hcont : Continuous (fun ρ : ℝ ↦ c + √ρ * z) := by fun_prop
      simpa using (hcont.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
    have hsqrt : Tendsto (fun ρ : ℝ ↦ √(1 - ρ)) (𝓝[<] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hcont : Continuous (fun ρ : ℝ ↦ √(1 - ρ)) := by fun_prop
        simpa using (hcont.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ρ (hρ : ρ < 1)
        exact Real.sqrt_pos.mpr (sub_pos.mpr hρ)
    have hinv : Tendsto (fun ρ : ℝ ↦ (√(1 - ρ))⁻¹) (𝓝[<] 1) atTop :=
      hsqrt.inv_tendsto_nhdsGT_zero
    rcases lt_or_gt_of_ne hz with hlt | hgt
    · have hcz : c + z < 0 := by linarith
      have hd : Tendsto (fun ρ : ℝ ↦ (c + √ρ * z) * (√(1 - ρ))⁻¹) (𝓝[<] 1) atBot :=
        hnum.neg_mul_atTop hcz hinv
      have hlim := ((tendsto_cdf_atBot (gaussianReal 0 1)).comp hd).pow n
      have hF1 : F 1 z = 0 := by
        have hnot : ¬ (-c < z) := not_lt.mpr hlt.le
        simp [F, hnot]
      simpa [hF1, zero_pow hn.ne'] using hlim
    · have hcz : 0 < c + z := by linarith
      have hd : Tendsto (fun ρ : ℝ ↦ (c + √ρ * z) * (√(1 - ρ))⁻¹) (𝓝[<] 1) atTop :=
        hnum.pos_mul_atTop hcz hinv
      have hlim := ((tendsto_cdf_atTop (gaussianReal 0 1)).comp hd).pow n
      have hF1 : F 1 z = 1 := by
        simp [F, hgt]
      simpa [hF1] using hlim

/-- For $n > 0$, the family-wise error rate $\rho \mapsto \mathrm{FWER}_n(\rho, c)$ is continuous
on the closed interval $[0, 1]$. -/
theorem continuousOn_equicorrelatedFWER {n : ℕ} (hn : 0 < n) (c : ℝ) :
    ContinuousOn (fun ρ ↦ equicorrelatedFWER n ρ c) (Set.Icc 0 1) := by
  have heq : (fun ρ ↦ equicorrelatedFWER n ρ c) =
      fun ρ ↦ 1 - equicorrelatedAcceptanceProb n ρ c :=
    funext fun ρ ↦ equicorrelatedFWER_eq_one_sub_acceptanceProb n ρ c
  rw [heq]
  exact continuousOn_const.sub (continuousOn_equicorrelatedAcceptanceProb hn c)

end Papers.arxiv_1908_02193

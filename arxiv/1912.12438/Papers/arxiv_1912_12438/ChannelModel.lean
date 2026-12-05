module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong Ren, Cunhua Pan, Yansha Deng, Maged
   Elkashlan, Arumugam Nallanathan, "Joint Pilot and Payload Power Allocation for
   Massive-MIMO-enabled URLLC IIoT Networks", arXiv:1912.12438 (v1),
   https://arxiv.org/abs/1912.12438. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.MonotonePushforward
public import PaperLib.Probability.RandomMatrix.ComplexGaussianConcentration
public import PaperLib.Probability.RandomMatrix.ComplexGaussianMatrix
public import PaperLib.Probability.RandomMatrix.ComplexWishartInverse
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_1912_12438.Defs
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Massive MIMO Pilot Channel Estimation, Linear Detection, and SINR

Probability space, orthogonal pilot despreading, MMSE channel estimation laws and independence,
linear detection (MRC and ZF), and instantaneous SINR identities for
*Joint Pilot and Payload Power Allocation for Massive-MIMO-enabled URLLC IIoT Networks*
(`arXiv:1912.12438v1`).

## Main declarations

- `Papers.arxiv_1912_12438.ChannelPilotSpace`,
  `Papers.arxiv_1912_12438.channelPilotMeasure`,
  `Papers.arxiv_1912_12438.smallScaleCol`,
  `Papers.arxiv_1912_12438.trueChannelVec`,
  `Papers.arxiv_1912_12438.trueChannelMatrix`,
  `Papers.arxiv_1912_12438.pilotReceived`,
  `Papers.arxiv_1912_12438.despreadNoiseVec`,
  `Papers.arxiv_1912_12438.despreadPilotVec`,
  `Papers.arxiv_1912_12438.despreadPilotVec_eq_add`.
- `Papers.arxiv_1912_12438.mmseEstVec`,
  `Papers.arxiv_1912_12438.mmseErrVec`,
  `Papers.arxiv_1912_12438.mmseEstMatrix`,
  `Papers.arxiv_1912_12438.mmseErrMatrix`,
  `Papers.arxiv_1912_12438.whitenedEstMatrix`,
  `Papers.arxiv_1912_12438.mmseEstMatrix_eq_whitenedEstMatrix_mul_diagonal`.
- `Papers.arxiv_1912_12438.hasLaw_mmseEstMatrix`,
  `Papers.arxiv_1912_12438.hasLaw_mmseErrMatrix`,
  `Papers.arxiv_1912_12438.hasLaw_whitenedEstMatrix`,
  `Papers.arxiv_1912_12438.indepFun_mmseEstMatrix_mmseErrMatrix`,
  `Papers.arxiv_1912_12438.indepFun_whitenedEstMatrix_mmseErrMatrix`,
  `Papers.arxiv_1912_12438.hasLaw_col_stdComplexGaussianMatrix`,
  `Papers.arxiv_1912_12438.iIndepFun_col_stdComplexGaussianMatrix`.
- `Papers.arxiv_1912_12438.receivedDataSignal`,
  `Papers.arxiv_1912_12438.mrcDetector`,
  `Papers.arxiv_1912_12438.zfDetector`,
  `Papers.arxiv_1912_12438.detectedSignal`,
  `Papers.arxiv_1912_12438.zfDetector_conjTranspose_mul`,
  `Papers.arxiv_1912_12438.detSinr`,
  `Papers.arxiv_1912_12438.detSinr_mrc`,
  `Papers.arxiv_1912_12438.detSinr_zf`.

## Source correspondence

Compiled `Massive_MIMO_URLLC.tex` (`arXiv:1912.12438v1`):
- Section 2.1 (eq. `(1)`): `receivedDataSignal`.
- Section 2.2 (eqs. `(2)`–`(6)`): `channelPilotMeasure`, `pilotReceived`,
  `despreadPilotVec_eq_add`, `mmseEstVec`, `mmseErrVec`, `hasLaw_mmseEstMatrix`,
  `hasLaw_mmseErrMatrix`, `indepFun_mmseEstMatrix_mmseErrMatrix`.
- Section 2.3 (eqs. `(8)`–`(12)`): `detectedSignal`, `mrcDetector`, `zfDetector`,
  `detectedSignal_eq_add`, `detectedSignal_apply`, `detSinr`, `detSinr_eq_ratio_variances`.
- Appendices A–B (eqs. `(52)`, `(57)` and lines 905–908): `detSinr_mrc`, `detSinr_zf`,
  `whitenedEstMatrix`, `hasLaw_whitenedEstMatrix`,
  `mmseEstMatrix_eq_whitenedEstMatrix_mul_diagonal`.
-/

public section

noncomputable section

namespace Papers.arxiv_1912_12438

open Finset MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators ComplexOrder Matrix NNReal

/-! ### 1. Canonical Probability Space and Orthogonal Pilot Channel Estimation -/

/-- Sample space `(HBar, N)` of i.i.d. small-scale fading and pilot noise matrices. -/
abbrev ChannelPilotSpace (M K : ℕ) : Type :=
  Matrix (Fin M) (Fin K) ℂ × Matrix (Fin M) (Fin K) ℂ

/-- Canonical product probability measure on `(HBar, N)` for pilot estimation. -/
def channelPilotMeasure (M K : ℕ) : Measure (ChannelPilotSpace M K) :=
  (stdComplexGaussianMatrix M K).prod (stdComplexGaussianMatrix M K)

/-- Definitional unfolding of `channelPilotMeasure`. -/
theorem channelPilotMeasure_def (M K : ℕ) :
    channelPilotMeasure M K =
      (stdComplexGaussianMatrix M K).prod (stdComplexGaussianMatrix M K) := by rfl

/-- `channelPilotMeasure M K` is a probability measure. -/
instance isProbabilityMeasure_channelPilotMeasure (M K : ℕ) :
    IsProbabilityMeasure (channelPilotMeasure M K) := by
  rw [channelPilotMeasure_def]; infer_instance

/-- Small-scale fading column vector $\bar{\mathbf{h}}_k$ of device `k`. -/
def smallScaleCol {M K : ℕ} (ω : ChannelPilotSpace M K) (k : Fin K) : Fin M → ℂ :=
  fun r ↦ ω.1 r k

/-- Definitional unfolding of `smallScaleCol`. -/
theorem smallScaleCol_def {M K : ℕ} (ω : ChannelPilotSpace M K) (k : Fin K) :
    smallScaleCol ω k = fun r ↦ ω.1 r k := by rfl

/-- Entrywise evaluation of `smallScaleCol`. -/
@[simp]
theorem smallScaleCol_apply {M K : ℕ} (ω : ChannelPilotSpace M K) (k : Fin K) (r : Fin M) :
    smallScaleCol ω k r = ω.1 r k := by rfl

/-- True channel vector $\mathbf{h}_k = \sqrt{\alpha_k} \bar{\mathbf{h}}_k$ of device `k`. -/
def trueChannelVec {M K : ℕ} (α : Fin K → ℝ) (ω : ChannelPilotSpace M K) (k : Fin K) :
    Fin M → ℂ :=
  (Real.sqrt (α k) : ℂ) • smallScaleCol ω k

/-- Definitional unfolding of `trueChannelVec`. -/
theorem trueChannelVec_def {M K : ℕ} (α : Fin K → ℝ) (ω : ChannelPilotSpace M K) (k : Fin K) :
    trueChannelVec α ω k = (Real.sqrt (α k) : ℂ) • smallScaleCol ω k := by rfl

/-- Entrywise evaluation of `trueChannelVec`. -/
theorem trueChannelVec_apply {M K : ℕ} (α : Fin K → ℝ) (ω : ChannelPilotSpace M K)
    (k : Fin K) (r : Fin M) :
    trueChannelVec α ω k r = (Real.sqrt (α k) : ℂ) * ω.1 r k := by
  rw [trueChannelVec_def, Pi.smul_apply, smul_eq_mul, smallScaleCol_apply]

/-- True channel matrix $\mathbf{H} = [\mathbf{h}_1, \dots, \mathbf{h}_K]$. -/
def trueChannelMatrix {M K : ℕ} (α : Fin K → ℝ) (ω : ChannelPilotSpace M K) :
    Matrix (Fin M) (Fin K) ℂ :=
  Matrix.of fun r k ↦ trueChannelVec α ω k r

/-- Definitional unfolding of `trueChannelMatrix`. -/
theorem trueChannelMatrix_def {M K : ℕ} (α : Fin K → ℝ) (ω : ChannelPilotSpace M K) :
    trueChannelMatrix α ω = Matrix.of fun r k ↦ trueChannelVec α ω k r := by rfl

/-- Entrywise evaluation of `trueChannelMatrix`. -/
@[simp]
theorem trueChannelMatrix_apply {M K : ℕ} (α : Fin K → ℝ) (ω : ChannelPilotSpace M K)
    (r : Fin M) (k : Fin K) :
    trueChannelMatrix α ω r k = trueChannelVec α ω k r := by rfl

/-- Received pilot signal matrix $\mathbf{Y}^p = \sum_k \sqrt{K p_k^p} \mathbf{h}_k
\mathbf{q}_k^H + \mathbf{N}$ (`eq. (2)`). -/
def pilotReceived (K M : ℕ) (α pP : Fin K → ℝ) (Q : Matrix (Fin K) (Fin K) ℂ)
    (ω : ChannelPilotSpace M K) : Matrix (Fin M) (Fin K) ℂ :=
  (∑ k : Fin K, (Real.sqrt ((K : ℝ) * pP k) : ℂ) •
    Matrix.of fun r c ↦ trueChannelVec α ω k r * star (Q c k)) + ω.2

/-- Definitional unfolding of `pilotReceived`. -/
theorem pilotReceived_def (K M : ℕ) (α pP : Fin K → ℝ) (Q : Matrix (Fin K) (Fin K) ℂ)
    (ω : ChannelPilotSpace M K) :
    pilotReceived K M α pP Q ω = (∑ k : Fin K, (Real.sqrt ((K : ℝ) * pP k) : ℂ) •
      Matrix.of fun r c ↦ trueChannelVec α ω k r * star (Q c k)) + ω.2 := by rfl

/-- Entrywise evaluation of `pilotReceived`. -/
theorem pilotReceived_apply (K M : ℕ) (α pP : Fin K → ℝ) (Q : Matrix (Fin K) (Fin K) ℂ)
    (ω : ChannelPilotSpace M K) (r : Fin M) (c : Fin K) :
    pilotReceived K M α pP Q ω r c =
      (∑ k : Fin K, (Real.sqrt ((K : ℝ) * pP k) : ℂ) *
        (trueChannelVec α ω k r * star (Q c k))) + ω.2 r c := by
  rw [pilotReceived_def]; simp [Matrix.sum_apply, smul_eq_mul]

/-- Despread pilot noise vector $\mathbf{n}_k^p = \frac{1}{\sqrt{K p_k^p}} \mathbf{N}
\mathbf{q}_k$. -/
def despreadNoiseVec {M : ℕ} (K : ℕ) (pP : Fin K → ℝ) (Q : Matrix (Fin K) (Fin K) ℂ)
    (ω : ChannelPilotSpace M K) (k : Fin K) : Fin M → ℂ :=
  ((Real.sqrt ((K : ℝ) * pP k))⁻¹ : ℂ) • (ω.2 *ᵥ fun j ↦ Q j k)

/-- Definitional unfolding of `despreadNoiseVec`. -/
theorem despreadNoiseVec_def {M : ℕ} (K : ℕ) (pP : Fin K → ℝ) (Q : Matrix (Fin K) (Fin K) ℂ)
    (ω : ChannelPilotSpace M K) (k : Fin K) :
    despreadNoiseVec K pP Q ω k =
      ((Real.sqrt ((K : ℝ) * pP k))⁻¹ : ℂ) • (ω.2 *ᵥ fun j ↦ Q j k) := by rfl

/-- Entrywise evaluation of `despreadNoiseVec`. -/
theorem despreadNoiseVec_apply {M : ℕ} (K : ℕ) (pP : Fin K → ℝ) (Q : Matrix (Fin K) (Fin K) ℂ)
    (ω : ChannelPilotSpace M K) (k : Fin K) (r : Fin M) :
    despreadNoiseVec K pP Q ω k r =
      ((Real.sqrt ((K : ℝ) * pP k))⁻¹ : ℂ) * (ω.2 *ᵥ fun j ↦ Q j k) r := by rfl

/-- Despread pilot observation $\mathbf{y}_k^p = \frac{1}{\sqrt{K p_k^p}} \mathbf{Y}^p
\mathbf{q}_k$. -/
def despreadPilotVec {M : ℕ} (K : ℕ) (α pP : Fin K → ℝ) (Q : Matrix (Fin K) (Fin K) ℂ)
    (ω : ChannelPilotSpace M K) (k : Fin K) : Fin M → ℂ :=
  ((Real.sqrt ((K : ℝ) * pP k))⁻¹ : ℂ) • (pilotReceived K M α pP Q ω *ᵥ fun j ↦ Q j k)

/-- Definitional unfolding of `despreadPilotVec`. -/
theorem despreadPilotVec_def {M : ℕ} (K : ℕ) (α pP : Fin K → ℝ) (Q : Matrix (Fin K) (Fin K) ℂ)
    (ω : ChannelPilotSpace M K) (k : Fin K) :
    despreadPilotVec K α pP Q ω k = ((Real.sqrt ((K : ℝ) * pP k))⁻¹ : ℂ) •
      (pilotReceived K M α pP Q ω *ᵥ fun j ↦ Q j k) := by rfl

/-- Entrywise evaluation of `despreadPilotVec`. -/
theorem despreadPilotVec_apply {M : ℕ} (K : ℕ) (α pP : Fin K → ℝ) (Q : Matrix (Fin K) (Fin K) ℂ)
    (ω : ChannelPilotSpace M K) (k : Fin K) (r : Fin M) :
    despreadPilotVec K α pP Q ω k r =
      ((Real.sqrt ((K : ℝ) * pP k))⁻¹ : ℂ) *
        (pilotReceived K M α pP Q ω *ᵥ fun j ↦ Q j k) r := by rfl

/-- Orthogonal pilot despreading (`eq. (3)`): when `Qᴴ * Q = 1`, `0 < K`, and `∀ i, 0 < pP i`,
$\mathbf{y}_k^p = \mathbf{h}_k + \mathbf{n}_k^p$. -/
theorem despreadPilotVec_eq_add {M K : ℕ} (α pP : Fin K → ℝ)
    {Q : Matrix (Fin K) (Fin K) ℂ} (hQ : Qᴴ * Q = 1) (hK : 0 < K) (hpP : ∀ i, 0 < pP i)
    (ω : ChannelPilotSpace M K) (k : Fin K) :
    despreadPilotVec K α pP Q ω k = trueChannelVec α ω k + despreadNoiseVec K pP Q ω k := by
  have hsqrt_ne : (Real.sqrt ((K : ℝ) * pP k) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr hK) (hpP k))).ne'
  have horth (i : Fin K) : (∑ c : Fin K, star (Q c i) * Q c k) = if i = k then 1 else 0 := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
      congrFun (congrFun hQ i) k
  ext r
  rw [despreadPilotVec_apply, Pi.add_apply, despreadNoiseVec_apply]
  have hmul : (pilotReceived K M α pP Q ω *ᵥ fun j ↦ Q j k) r =
      (Real.sqrt ((K : ℝ) * pP k) : ℂ) * trueChannelVec α ω k r +
        (ω.2 *ᵥ fun j ↦ Q j k) r := by
    simp only [Matrix.mulVec, dotProduct, pilotReceived_apply, add_mul, Finset.sum_add_distrib]
    congr 1
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    simp_rw [mul_assoc, ← Finset.mul_sum, horth]; simp
  rw [hmul, mul_add, ← mul_assoc, inv_mul_cancel₀ hsqrt_ne, one_mul]

/-- MMSE channel estimate vector
$\hat{\mathbf{h}}_k = \frac{\alpha_k K p_k^p}{\alpha_k K p_k^p + 1} \mathbf{y}_k^p$. -/
def mmseEstVec {M : ℕ} (K : ℕ) (α pP : Fin K → ℝ) (Q : Matrix (Fin K) (Fin K) ℂ)
    (ω : ChannelPilotSpace M K) (k : Fin K) : Fin M → ℂ :=
  ((α k * (K : ℝ) * pP k / (α k * (K : ℝ) * pP k + 1) : ℝ) : ℂ) •
    despreadPilotVec K α pP Q ω k

/-- Definitional unfolding of `mmseEstVec`. -/
theorem mmseEstVec_def {M : ℕ} (K : ℕ) (α pP : Fin K → ℝ) (Q : Matrix (Fin K) (Fin K) ℂ)
    (ω : ChannelPilotSpace M K) (k : Fin K) :
    mmseEstVec K α pP Q ω k = ((α k * (K : ℝ) * pP k / (α k * (K : ℝ) * pP k + 1) : ℝ) : ℂ) •
      despreadPilotVec K α pP Q ω k := by rfl

/-- Entrywise evaluation of `mmseEstVec`. -/
theorem mmseEstVec_apply {M : ℕ} (K : ℕ) (α pP : Fin K → ℝ) (Q : Matrix (Fin K) (Fin K) ℂ)
    (ω : ChannelPilotSpace M K) (k : Fin K) (r : Fin M) :
    mmseEstVec K α pP Q ω k r =
      ((α k * (K : ℝ) * pP k / (α k * (K : ℝ) * pP k + 1) : ℝ) : ℂ) *
        despreadPilotVec K α pP Q ω k r := by rfl

/-- MMSE channel estimation error vector
$\tilde{\mathbf{h}}_k = \mathbf{h}_k - \hat{\mathbf{h}}_k$. -/
def mmseErrVec {M : ℕ} (K : ℕ) (α pP : Fin K → ℝ) (Q : Matrix (Fin K) (Fin K) ℂ)
    (ω : ChannelPilotSpace M K) (k : Fin K) : Fin M → ℂ :=
  trueChannelVec α ω k - mmseEstVec K α pP Q ω k

/-- Definitional unfolding of `mmseErrVec`. -/
theorem mmseErrVec_def {M : ℕ} (K : ℕ) (α pP : Fin K → ℝ) (Q : Matrix (Fin K) (Fin K) ℂ)
    (ω : ChannelPilotSpace M K) (k : Fin K) :
    mmseErrVec K α pP Q ω k = trueChannelVec α ω k - mmseEstVec K α pP Q ω k := by rfl

/-- Entrywise evaluation of `mmseErrVec`. -/
theorem mmseErrVec_apply {M : ℕ} (K : ℕ) (α pP : Fin K → ℝ) (Q : Matrix (Fin K) (Fin K) ℂ)
    (ω : ChannelPilotSpace M K) (k : Fin K) (r : Fin M) :
    mmseErrVec K α pP Q ω k r = trueChannelVec α ω k r - mmseEstVec K α pP Q ω k r := by rfl

/-- Decomposition $\mathbf{h}_k = \hat{\mathbf{h}}_k + \tilde{\mathbf{h}}_k$. -/
theorem trueChannelVec_eq_add_mmse {M : ℕ} (K : ℕ) (α pP : Fin K → ℝ)
    (Q : Matrix (Fin K) (Fin K) ℂ) (ω : ChannelPilotSpace M K) (k : Fin K) :
    trueChannelVec α ω k = mmseEstVec K α pP Q ω k + mmseErrVec K α pP Q ω k := by
  rw [mmseErrVec_def, add_sub_cancel]

/-- Estimated channel matrix $\widehat{\mathbf{H}} = [\hat{\mathbf{h}}_1, \dots,
\hat{\mathbf{h}}_K]$. -/
def mmseEstMatrix {M : ℕ} (K : ℕ) (α pP : Fin K → ℝ) (Q : Matrix (Fin K) (Fin K) ℂ)
    (ω : ChannelPilotSpace M K) : Matrix (Fin M) (Fin K) ℂ :=
  Matrix.of fun r k ↦ mmseEstVec K α pP Q ω k r

/-- Definitional unfolding of `mmseEstMatrix`. -/
theorem mmseEstMatrix_def {M : ℕ} (K : ℕ) (α pP : Fin K → ℝ) (Q : Matrix (Fin K) (Fin K) ℂ)
    (ω : ChannelPilotSpace M K) :
    mmseEstMatrix K α pP Q ω = Matrix.of fun r k ↦ mmseEstVec K α pP Q ω k r := by rfl

/-- Entrywise evaluation of `mmseEstMatrix`. -/
@[simp]
theorem mmseEstMatrix_apply {M : ℕ} (K : ℕ) (α pP : Fin K → ℝ) (Q : Matrix (Fin K) (Fin K) ℂ)
    (ω : ChannelPilotSpace M K) (r : Fin M) (k : Fin K) :
    mmseEstMatrix K α pP Q ω r k = mmseEstVec K α pP Q ω k r := by rfl

/-- Channel estimation error matrix $\widetilde{\mathbf{H}} = [\tilde{\mathbf{h}}_1, \dots,
\tilde{\mathbf{h}}_K]$. -/
def mmseErrMatrix {M : ℕ} (K : ℕ) (α pP : Fin K → ℝ) (Q : Matrix (Fin K) (Fin K) ℂ)
    (ω : ChannelPilotSpace M K) : Matrix (Fin M) (Fin K) ℂ :=
  Matrix.of fun r k ↦ mmseErrVec K α pP Q ω k r

/-- Definitional unfolding of `mmseErrMatrix`. -/
theorem mmseErrMatrix_def {M : ℕ} (K : ℕ) (α pP : Fin K → ℝ) (Q : Matrix (Fin K) (Fin K) ℂ)
    (ω : ChannelPilotSpace M K) :
    mmseErrMatrix K α pP Q ω = Matrix.of fun r k ↦ mmseErrVec K α pP Q ω k r := by rfl

/-- Entrywise evaluation of `mmseErrMatrix`. -/
@[simp]
theorem mmseErrMatrix_apply {M : ℕ} (K : ℕ) (α pP : Fin K → ℝ) (Q : Matrix (Fin K) (Fin K) ℂ)
    (ω : ChannelPilotSpace M K) (r : Fin M) (k : Fin K) :
    mmseErrMatrix K α pP Q ω r k = mmseErrVec K α pP Q ω k r := by rfl

/-- Whitened channel estimate matrix $\breve{\mathbf{H}}$ with columns
$\hat{\mathbf{h}}_k / \sqrt{\sigma_k}$. -/
def whitenedEstMatrix {M : ℕ} (K : ℕ) (α pP : Fin K → ℝ) (Q : Matrix (Fin K) (Fin K) ℂ)
    (ω : ChannelPilotSpace M K) : Matrix (Fin M) (Fin K) ℂ :=
  Matrix.of fun r k ↦
    ((Real.sqrt (pilotEstVar (α k) K (pP k)))⁻¹ : ℂ) • mmseEstMatrix K α pP Q ω r k

/-- Definitional unfolding of `whitenedEstMatrix`. -/
theorem whitenedEstMatrix_def {M : ℕ} (K : ℕ) (α pP : Fin K → ℝ)
    (Q : Matrix (Fin K) (Fin K) ℂ) (ω : ChannelPilotSpace M K) :
    whitenedEstMatrix K α pP Q ω = Matrix.of fun r k ↦
      ((Real.sqrt (pilotEstVar (α k) K (pP k)))⁻¹ : ℂ) •
        mmseEstMatrix K α pP Q ω r k := by rfl

/-- Entrywise evaluation of `whitenedEstMatrix`. -/
@[simp]
theorem whitenedEstMatrix_apply {M : ℕ} (K : ℕ) (α pP : Fin K → ℝ) (Q : Matrix (Fin K) (Fin K) ℂ)
    (ω : ChannelPilotSpace M K) (r : Fin M) (k : Fin K) :
    whitenedEstMatrix K α pP Q ω r k =
      ((Real.sqrt (pilotEstVar (α k) K (pP k)))⁻¹ : ℂ) * mmseEstVec K α pP Q ω k r := by
  rw [whitenedEstMatrix_def, Matrix.of_apply, smul_eq_mul, mmseEstMatrix_apply]

/-- Factorization $\widehat{\mathbf{H}} = \breve{\mathbf{H}} \mathbf{\Lambda}$ with
$\mathbf{\Lambda} = \mathrm{diag}\{\sqrt{\sigma_1}, \dots, \sqrt{\sigma_K}\}$. -/
theorem mmseEstMatrix_eq_whitenedEstMatrix_mul_diagonal {M K : ℕ} {α pP : Fin K → ℝ}
    (hα : ∀ i, 0 < α i) (hK : 0 < K) (hpP : ∀ i, 0 < pP i)
    (Q : Matrix (Fin K) (Fin K) ℂ) (ω : ChannelPilotSpace M K) :
    mmseEstMatrix K α pP Q ω =
      whitenedEstMatrix K α pP Q ω *
        Matrix.diagonal fun k ↦ (Real.sqrt (pilotEstVar (α k) K (pP k)) : ℂ) := by
  ext r k
  have hsqrt_ne : (Real.sqrt (pilotEstVar (α k) K (pP k)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (pilotEstVar_pos (hα k) hK (hpP k))).ne'
  simp only [Matrix.mul_diagonal, whitenedEstMatrix_apply, mmseEstMatrix_apply]
  rw [mul_comm _ (mmseEstVec K α pP Q ω k r), mul_assoc, inv_mul_cancel₀ hsqrt_ne, mul_one]

/-! ### 2. MMSE Channel Estimate and Error Laws and Independence -/

private def complexRealProdEquiv : ℂ ≃ᵐ (ℝ × ℝ) where
  toFun z := (z.re, z.im)
  invFun p := (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
  left_inv z := by apply Complex.ext <;> simp
  right_inv p := by ext <;> simp
  measurable_toFun := Complex.continuous_re.measurable.prodMk Complex.continuous_im.measurable
  measurable_invFun := Continuous.measurable (by continuity)

private def vecConjMeasurableEquiv (M K : ℕ) :
    Matrix (Fin M) (Fin K) ℂ ≃ᵐ ((Fin M × Fin K) → ℂ) where
  toFun X := (Xᴴ).vec
  invFun v := Matrix.of fun r c ↦ star (v (r, c))
  left_inv X := by ext r c; simp
  right_inv v := by ext ⟨r, c⟩; simp
  measurable_toFun := Measurable.of_eval fun ⟨_, _⟩ ↦
    continuous_star.measurable.comp Matrix.measurable_apply
  measurable_invFun := Measurable.of_eval_matrix _ fun _ _ ↦
    continuous_star.measurable.comp (measurable_pi_apply _)

private def colsMeasurableEquiv (M K : ℕ) : (Fin K → Fin M → ℂ) ≃ᵐ ((Fin M × Fin K) → ℂ) where
  toFun f p := f p.2 p.1
  invFun g k r := g (r, k)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun :=
    Measurable.of_eval fun p ↦ (measurable_pi_apply p.1).comp (measurable_pi_apply p.2)
  measurable_invFun :=
    Measurable.of_eval fun k ↦ Measurable.of_eval fun r ↦ measurable_pi_apply (r, k)

private def sumElimMeasurableEquiv (α β : Type*) : ((α → ℂ) × (β → ℂ)) ≃ᵐ ((α ⊕ β) → ℂ) where
  toEquiv := (Equiv.sumArrowEquivProdArrow α β ℂ).symm
  measurable_toFun := Measurable.of_eval fun
    | .inl a => (measurable_pi_apply a).comp measurable_fst
    | .inr b => (measurable_pi_apply b).comp measurable_snd
  measurable_invFun := (Measurable.of_eval fun a ↦ measurable_pi_apply (Sum.inl a)).prodMk
    (Measurable.of_eval fun b ↦ measurable_pi_apply (Sum.inr b))

private lemma measurable_matrix_mul_right {M K p : ℕ} (R : Matrix (Fin K) (Fin p) ℂ) :
    Measurable (fun X : Matrix (Fin M) (Fin K) ℂ ↦ X * R) :=
  Measurable.of_eval_matrix _ fun r _ ↦ Finset.measurable_sum Finset.univ fun j _ ↦
    (Matrix.measurable_apply (i := r) (j := j)).mul_const _

private lemma measurable_col {M K : ℕ} (k : Fin K) :
    Measurable (fun X : Matrix (Fin M) (Fin K) ℂ ↦ fun r ↦ X r k) :=
  Measurable.of_eval fun _ ↦ Matrix.measurable_apply

private lemma measurable_cols {M K : ℕ} :
    Measurable (fun X : Matrix (Fin M) (Fin K) ℂ ↦ fun (k : Fin K) (r : Fin M) ↦ X r k) :=
  Measurable.of_eval fun _ ↦ measurable_col _

private lemma map_injective_of_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) : Function.Injective (Measure.map e) := fun μ ν h ↦ by
  have h1 := congrArg (Measure.map e.symm) h
  rwa [Measure.map_map e.symm.measurable e.measurable,
    Measure.map_map e.symm.measurable e.measurable,
    show e.symm ∘ e = id from funext e.left_inv, Measure.map_id, Measure.map_id] at h1

private lemma iIndepFun_comp_of_map {Ω α ι : Type*} [Finite ι]
    [MeasurableSpace Ω] [MeasurableSpace α] {μ : Measure Ω} {ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    {F : Ω → α} (hF_meas : Measurable F) (hF_map : μ.map F = ν)
    {G : ∀ i, α → β i} (hG_meas : ∀ i, Measurable (G i)) (hG_ind : iIndepFun G ν) :
    iIndepFun (fun i ω ↦ G i (F ω)) μ := by
  have := Fintype.ofFinite ι
  have hmeas : ∀ i, AEMeasurable (fun ω ↦ G i (F ω)) μ :=
    fun i ↦ ((hG_meas i).comp hF_meas).aemeasurable
  have hG_pi := (iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hG_meas i).aemeasurable).mp hG_ind
  rw [iIndepFun_iff_map_fun_eq_pi_map hmeas,
    show (fun ω i ↦ G i (F ω)) = (fun a i ↦ G i a) ∘ F from rfl,
    ← Measure.map_map (measurable_pi_iff.mpr hG_meas) hF_meas, hF_map, hG_pi]
  refine congrArg Measure.pi (funext fun i ↦ ?_)
  rw [show (fun ω ↦ G i (F ω)) = G i ∘ F from rfl, ← Measure.map_map (hG_meas i) hF_meas, hF_map]

private lemma map_star_stdComplexGaussianMeasure :
    stdComplexGaussianMeasure.map star = stdComplexGaussianMeasure := by
  have hneg : ((gaussianReal 0 (2⁻¹ : ℝ≥0)).prod (gaussianReal 0 (2⁻¹ : ℝ≥0))).map
      (Prod.map id (fun x : ℝ ↦ -x)) =
      (gaussianReal 0 (2⁻¹ : ℝ≥0)).prod (gaussianReal 0 (2⁻¹ : ℝ≥0)) := by
    rw [← Measure.map_prod_map _ _ measurable_id measurable_neg, Measure.map_id,
      gaussianReal_map_neg, neg_zero]
  have hcomp : ((complexRealProdEquiv : ℂ → ℝ × ℝ) ∘ star) =
      Prod.map id (fun x : ℝ ↦ -x) ∘ (complexRealProdEquiv : ℂ → ℝ × ℝ) :=
    funext fun z ↦ by ext <;> simp [complexRealProdEquiv]
  refine map_injective_of_equiv complexRealProdEquiv ?_
  rw [Measure.map_map complexRealProdEquiv.measurable continuous_star.measurable, hcomp,
    ← Measure.map_map (measurable_id.prodMap measurable_neg) complexRealProdEquiv.measurable]
  exact (congrArg (Measure.map _) map_re_im_stdComplexGaussianMeasure).trans
    (hneg.trans map_re_im_stdComplexGaussianMeasure.symm)

private lemma map_star_properComplexGaussianMeasure_one (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (properComplexGaussianMeasure (0 : ι → ℂ) 1).map star =
      properComplexGaussianMeasure (0 : ι → ℂ) 1 := by
  rw [properComplexGaussianMeasure_zero_one_eq_pi,
    show (star : (ι → ℂ) → (ι → ℂ)) = fun z i ↦ star (z i) from rfl,
    Measure.pi_map_pi fun _ ↦ continuous_star.measurable.aemeasurable]
  simp_rw [map_star_stdComplexGaussianMeasure]

private lemma map_uncurry_stdComplexGaussianMatrix (M K : ℕ) :
    (stdComplexGaussianMatrix M K).map
        (fun X : Matrix (Fin M) (Fin K) ℂ ↦ fun p : Fin M × Fin K ↦ X p.1 p.2) =
      properComplexGaussianMeasure (0 : Fin M × Fin K → ℂ) 1 := by
  have hcoe : (vecConjMeasurableEquiv M K : Matrix (Fin M) (Fin K) ℂ → Fin M × Fin K → ℂ) =
      fun X ↦ (Xᴴ).vec := rfl
  rw [show (fun X : Matrix (Fin M) (Fin K) ℂ ↦ fun p : Fin M × Fin K ↦ X p.1 p.2) =
      star ∘ (vecConjMeasurableEquiv M K : Matrix (Fin M) (Fin K) ℂ → Fin M × Fin K → ℂ) from
      funext fun X ↦ funext fun ⟨_, _⟩ ↦ by simp [hcoe],
    ← Measure.map_map continuous_star.measurable (vecConjMeasurableEquiv M K).measurable,
    hcoe, map_vec_conjTranspose_stdComplexGaussianMatrix,
    map_star_properComplexGaussianMeasure_one]

private lemma map_cols_stdComplexGaussianMatrix (M K : ℕ) :
    (stdComplexGaussianMatrix M K).map
        (fun X : Matrix (Fin M) (Fin K) ℂ ↦ fun (k : Fin K) (r : Fin M) ↦ X r k) =
      Measure.pi fun _ : Fin K ↦ properComplexGaussianMeasure (0 : Fin M → ℂ) 1 := by
  apply map_injective_of_equiv (colsMeasurableEquiv M K)
  rw [Measure.map_map (colsMeasurableEquiv M K).measurable measurable_cols,
    show ((colsMeasurableEquiv M K : (Fin K → Fin M → ℂ) → (Fin M × Fin K → ℂ)) ∘
      fun X : Matrix (Fin M) (Fin K) ℂ ↦ fun k r ↦ X r k) = fun X p ↦ X p.1 p.2 from rfl,
    map_uncurry_stdComplexGaussianMatrix, properComplexGaussianMeasure_zero_one_eq_pi]
  refine Measure.pi_eq fun t ht ↦ ?_
  have hpre : (colsMeasurableEquiv M K) ⁻¹' Set.univ.pi t =
      Set.univ.pi fun k : Fin K ↦ Set.univ.pi fun r : Fin M ↦ t (r, k) := by
    ext f; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
      colsMeasurableEquiv, Equiv.coe_fn_mk, MeasurableEquiv.coe_mk]
    exact ⟨fun h k r ↦ h (r, k), fun h ⟨r, k⟩ ↦ h k r⟩
  rw [Measure.map_apply (colsMeasurableEquiv M K).measurable (.univ_pi ht), hpre, Measure.pi_pi]
  simp_rw [properComplexGaussianMeasure_zero_one_eq_pi, Measure.pi_pi]
  rw [Finset.prod_comm, ← Fintype.prod_prod_type']

/-- Marginal law of column `k` under `stdComplexGaussianMatrix M K`. -/
theorem map_col_stdComplexGaussianMatrix (M K : ℕ) (k : Fin K) :
    (stdComplexGaussianMatrix M K).map (fun X : Matrix (Fin M) (Fin K) ℂ ↦ fun r ↦ X r k) =
      properComplexGaussianMeasure (0 : Fin M → ℂ) 1 := by
  rw [show (fun X : Matrix (Fin M) (Fin K) ℂ ↦ fun r ↦ X r k) =
      (fun f : Fin K → Fin M → ℂ ↦ f k) ∘ fun X k' r ↦ X r k' from rfl,
    ← Measure.map_map (measurable_pi_apply k) measurable_cols, map_cols_stdComplexGaussianMatrix]
  exact (measurePreserving_eval _ k).map_eq

/-- Under `stdComplexGaussianMatrix M K`, column `k` has law
`properComplexGaussianMeasure 0 1`. -/
theorem hasLaw_col_stdComplexGaussianMatrix (M K : ℕ) (k : Fin K) :
    HasLaw (fun X : Matrix (Fin M) (Fin K) ℂ ↦ fun r ↦ X r k)
      (properComplexGaussianMeasure (0 : Fin M → ℂ) 1) (stdComplexGaussianMatrix M K) :=
  ⟨(measurable_col k).aemeasurable, map_col_stdComplexGaussianMatrix M K k⟩

/-- Under `stdComplexGaussianMatrix M K`, the columns `k ↦ fun X r ↦ X r k` are mutually
independent. -/
theorem iIndepFun_col_stdComplexGaussianMatrix (M K : ℕ) :
    iIndepFun (fun (k : Fin K) (X : Matrix (Fin M) (Fin K) ℂ) (r : Fin M) ↦ X r k)
      (stdComplexGaussianMatrix M K) := by
  rw [iIndepFun_iff_map_fun_eq_pi_map
    fun k ↦ (hasLaw_col_stdComplexGaussianMatrix M K k).aemeasurable]
  simp_rw [map_col_stdComplexGaussianMatrix]; exact map_cols_stdComplexGaussianMatrix M K

private lemma diagSqrt_conjTranspose_mul_self {K : ℕ} {v : Fin K → ℝ} (hv : ∀ k, 0 ≤ v k) :
    (Matrix.diagonal fun k : Fin K ↦ (Real.sqrt (v k) : ℂ))ᴴ *
      (Matrix.diagonal fun k : Fin K ↦ (Real.sqrt (v k) : ℂ)) =
      Matrix.diagonal fun k : Fin K ↦ (v k : ℂ) := by
  ext i j; by_cases hij : i = j
  · subst hij; simp [← Complex.ofReal_mul, Real.mul_self_sqrt (hv i)]
  · simp [hij]

private lemma posSemidef_diagonal_ofReal {K : ℕ} {v : Fin K → ℝ} (hv : ∀ k, 0 ≤ v k) :
    (Matrix.diagonal fun k : Fin K ↦ (v k : ℂ)).PosSemidef := by
  rw [← diagSqrt_conjTranspose_mul_self hv]; exact Matrix.posSemidef_conjTranspose_mul_self _

private lemma complexGaussianMatrix_diagonal_eq_map (M K : ℕ) {v : Fin K → ℝ}
    (hv : ∀ k, 0 ≤ v k) :
    complexGaussianMatrix M K 0 (Matrix.diagonal fun k ↦ (v k : ℂ)) =
      (stdComplexGaussianMatrix M K).map
        (fun X ↦ X * Matrix.diagonal fun k ↦ (Real.sqrt (v k) : ℂ)) := by
  have hmap := map_mul_right_complexGaussianMatrix M K K 0 Matrix.PosDef.one.posSemidef
    (Matrix.diagonal fun k ↦ (Real.sqrt (v k) : ℂ))
  simpa only [Matrix.zero_mul, Matrix.mul_one, diagSqrt_conjTranspose_mul_self hv,
    ← stdComplexGaussianMatrix_def] using hmap.symm

/-- Marginal law of column `k` under `complexGaussianMatrix M K 0 (diagonal v)` when
`∀ j, 0 ≤ v j`. -/
theorem map_col_complexGaussianMatrix_diagonal (M K : ℕ) {v : Fin K → ℝ} (hv : ∀ j, 0 ≤ v j)
    (k : Fin K) :
    (complexGaussianMatrix M K 0 (Matrix.diagonal fun j ↦ (v j : ℂ))).map
        (fun X : Matrix (Fin M) (Fin K) ℂ ↦ fun r ↦ X r k) =
      properComplexGaussianMeasure (0 : Fin M → ℂ) ((v k : ℂ) • 1) := by
  let S : Matrix (Fin K) (Fin K) ℂ := Matrix.diagonal fun j ↦ (Real.sqrt (v j) : ℂ)
  have hcov : ((Real.sqrt (v k) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) * 1 *
      ((Real.sqrt (v k) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))ᴴ = (v k : ℂ) • 1 := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [← Complex.ofReal_mul, Real.mul_self_sqrt (hv k)]
    · simp [hij]
  rw [complexGaussianMatrix_diagonal_eq_map M K hv,
    Measure.map_map (measurable_col k) (measurable_matrix_mul_right S),
    show ((fun X : Matrix (Fin M) (Fin K) ℂ ↦ fun r ↦ X r k) ∘ fun X ↦ X * S) =
      (fun z : Fin M → ℂ ↦ ((Real.sqrt (v k) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) *ᵥ z + 0) ∘
        fun X : Matrix (Fin M) (Fin K) ℂ ↦ fun r ↦ X r k from funext fun X ↦ funext fun r ↦ by
      simp [S, Matrix.mul_diagonal, Matrix.smul_mulVec, mul_comm],
    ← Measure.map_map (by fun_prop) (measurable_col k), map_col_stdComplexGaussianMatrix M K k,
    map_affine_properComplexGaussianMeasure 0 Matrix.PosDef.one.posSemidef,
    Matrix.mulVec_zero, add_zero, hcov]

/-- Under `complexGaussianMatrix M K 0 (diagonal v)` with `∀ j, 0 ≤ v j`, column `k` has law
`properComplexGaussianMeasure 0 ((v k : ℂ) • 1)`. -/
theorem hasLaw_col_complexGaussianMatrix_diagonal (M K : ℕ) {v : Fin K → ℝ} (hv : ∀ j, 0 ≤ v j)
    (k : Fin K) :
    HasLaw (fun X : Matrix (Fin M) (Fin K) ℂ ↦ fun r ↦ X r k)
      (properComplexGaussianMeasure (0 : Fin M → ℂ) ((v k : ℂ) • 1))
      (complexGaussianMatrix M K 0 (Matrix.diagonal fun j ↦ (v j : ℂ))) :=
  ⟨(measurable_col k).aemeasurable, map_col_complexGaussianMatrix_diagonal M K hv k⟩

/-- Under `complexGaussianMatrix M K 0 (diagonal v)` with `∀ j, 0 ≤ v j`, the columns are
mutually independent. -/
theorem iIndepFun_col_complexGaussianMatrix_diagonal (M K : ℕ) {v : Fin K → ℝ}
    (hv : ∀ j, 0 ≤ v j) :
    iIndepFun (fun (k : Fin K) (X : Matrix (Fin M) (Fin K) ℂ) (r : Fin M) ↦ X r k)
      (complexGaussianMatrix M K 0 (Matrix.diagonal fun j ↦ (v j : ℂ))) := by
  let S : Matrix (Fin K) (Fin K) ℂ := Matrix.diagonal fun j ↦ (Real.sqrt (v j) : ℂ)
  let g : Fin K → (Fin M → ℂ) → (Fin M → ℂ) := fun k z ↦ (Real.sqrt (v k) : ℂ) • z
  have hg_meas (k : Fin K) : Measurable (g k) :=
    Measurable.of_eval fun _ ↦ measurable_const.mul (measurable_pi_apply _)
  have hind_pi := (iIndepFun_iff_map_fun_eq_pi_map fun k ↦
    ((hg_meas k).comp (measurable_col k)).aemeasurable).mp
    ((iIndepFun_col_stdComplexGaussianMatrix M K).comp g hg_meas)
  rw [iIndepFun_iff_map_fun_eq_pi_map
      fun k ↦ (hasLaw_col_complexGaussianMatrix_diagonal M K hv k).aemeasurable,
    complexGaussianMatrix_diagonal_eq_map M K hv,
    Measure.map_map measurable_cols (measurable_matrix_mul_right S),
    show ((fun (X : Matrix (Fin M) (Fin K) ℂ) (k : Fin K) (r : Fin M) ↦ X r k) ∘
        fun X ↦ X * S) = fun X k ↦ (g k ∘ fun Y r ↦ Y r k) X from funext fun X ↦ funext fun k ↦
      funext fun r ↦ by simp [g, S, Matrix.mul_diagonal, mul_comm], hind_pi]
  refine congrArg Measure.pi (funext fun k ↦ ?_)
  rw [Measure.map_map (measurable_col k) (measurable_matrix_mul_right S),
    show ((fun X : Matrix (Fin M) (Fin K) ℂ ↦ fun r ↦ X r k) ∘ fun X ↦ X * S) =
      g k ∘ fun X r ↦ X r k from
      funext fun X ↦ funext fun r ↦ by simp [g, S, Matrix.mul_diagonal, mul_comm]]

/-- Under `channelPilotMeasure M K` with `Qᴴ * Q = 1`, `0 < K`, and `∀ i, 0 < pP i`, the despread
noise vector `despreadNoiseVec K pP Q ω k` has law `CN(0, (K * pP k)⁻¹ • 1)`. -/
theorem hasLaw_despreadNoiseVec {M K : ℕ} (pP : Fin K → ℝ) {Q : Matrix (Fin K) (Fin K) ℂ}
    (hQ : Qᴴ * Q = 1) (hK : 0 < K) (hpP : ∀ i, 0 < pP i) (k : Fin K) :
    HasLaw (fun ω : ChannelPilotSpace M K ↦ despreadNoiseVec K pP Q ω k)
      (properComplexGaussianMeasure (0 : Fin M → ℂ) ((((K : ℝ) * pP k)⁻¹ : ℂ) • 1))
      (channelPilotMeasure M K) := by
  have hQ_law : HasLaw (fun ω : ChannelPilotSpace M K ↦ ω.2 * Q)
      (stdComplexGaussianMatrix M K) (channelPilotMeasure M K) :=
    (HasLaw.mk (measurable_matrix_mul_right Q).aemeasurable
      (map_mul_right_stdComplexGaussianMatrix M K hQ)).comp
      ⟨measurable_snd.aemeasurable, channelPilotMeasure_def M K ▸ measurePreserving_snd.map_eq⟩
  let c : ℂ := ((Real.sqrt ((K : ℝ) * pP k))⁻¹ : ℂ)
  have hsq : c * star c = (((K : ℝ) * pP k)⁻¹ : ℂ) := by
    have hpos : 0 ≤ (K : ℝ) * pP k := (mul_pos (Nat.cast_pos.mpr hK) (hpP k)).le
    rw [show star c = c by simp [c]]; dsimp [c]
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hpos, Complex.ofReal_mul]
    simp only [Complex.ofReal_natCast]
  have hcov : (c • (1 : Matrix (Fin M) (Fin M) ℂ)) * 1 *
      (c • (1 : Matrix (Fin M) (Fin M) ℂ))ᴴ = ((((K : ℝ) * pP k)⁻¹ : ℂ) • 1) := by
    rw [Matrix.mul_one, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, hsq]
  rw [show (fun ω : ChannelPilotSpace M K ↦ despreadNoiseVec K pP Q ω k) =
      (fun z : Fin M → ℂ ↦ (c • (1 : Matrix (Fin M) (Fin M) ℂ)) *ᵥ z + 0) ∘
        fun ω ↦ fun r ↦ (ω.2 * Q) r k from funext fun ω ↦ funext fun r ↦ by
      simp [despreadNoiseVec_apply, c, Matrix.mul_apply, Matrix.mulVec, dotProduct,
        Matrix.smul_mulVec]]
  simpa only [Function.comp_def, Matrix.mulVec_zero, add_zero, hcov] using
    ((hasLaw_col_stdComplexGaussianMatrix M K k).comp hQ_law).affine_properComplexGaussianMeasure
      Matrix.PosDef.one.posSemidef (c • (1 : Matrix (Fin M) (Fin M) ℂ)) 0

/-- Under `channelPilotMeasure M K` with `Qᴴ * Q = 1`, the despread noise vectors
`despreadNoiseVec K pP Q ω k` are mutually independent across `k`. -/
theorem iIndepFun_despreadNoiseVec {M K : ℕ} (pP : Fin K → ℝ) {Q : Matrix (Fin K) (Fin K) ℂ}
    (hQ : Qᴴ * Q = 1) :
    iIndepFun (fun (k : Fin K) (ω : ChannelPilotSpace M K) ↦ despreadNoiseVec K pP Q ω k)
      (channelPilotMeasure M K) := by
  have hsnd : MeasurePreserving (fun ω : ChannelPilotSpace M K ↦ ω.2)
      (channelPilotMeasure M K) (stdComplexGaussianMatrix M K) :=
    channelPilotMeasure_def M K ▸ measurePreserving_snd
  have hN_map : (channelPilotMeasure M K).map (fun ω : ChannelPilotSpace M K ↦ ω.2 * Q) =
      stdComplexGaussianMatrix M K := by
    rw [show (fun ω : ChannelPilotSpace M K ↦ ω.2 * Q) = (· * Q) ∘ Prod.snd from rfl,
      ← Measure.map_map (measurable_matrix_mul_right Q) hsnd.measurable, hsnd.map_eq,
      map_mul_right_stdComplexGaussianMatrix M K hQ]
  have hind_Q := iIndepFun_comp_of_map ((measurable_matrix_mul_right Q).comp hsnd.measurable)
    hN_map measurable_col (iIndepFun_col_stdComplexGaussianMatrix M K)
  rw [show (fun (k : Fin K) (ω : ChannelPilotSpace M K) ↦ despreadNoiseVec K pP Q ω k) =
      fun k ω ↦ ((Real.sqrt ((K : ℝ) * pP k))⁻¹ : ℂ) • (fun r ↦ (ω.2 * Q) r k) from
      funext fun k ↦ funext fun ω ↦ funext fun r ↦ by
        simp [despreadNoiseVec_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]]
  exact hind_Q.comp _ fun _ ↦
    Measurable.of_eval fun _ ↦ measurable_const.mul (measurable_pi_apply _)

private lemma map_sum_elim_properComplexGaussianMeasure_one (α β : Type*) [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] :
    ((properComplexGaussianMeasure (0 : α → ℂ) 1).prod
        (properComplexGaussianMeasure (0 : β → ℂ) 1)).map (sumElimMeasurableEquiv α β) =
      properComplexGaussianMeasure (0 : α ⊕ β → ℂ) 1 := by
  rw [properComplexGaussianMeasure_zero_one_eq_pi α,
    properComplexGaussianMeasure_zero_one_eq_pi β,
    properComplexGaussianMeasure_zero_one_eq_pi (α ⊕ β)]
  symm; apply Measure.pi_eq; intro s hs
  have hpre : (sumElimMeasurableEquiv α β) ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun a : α ↦ s (Sum.inl a)) ×ˢ (Set.univ.pi fun b : β ↦ s (Sum.inr b)) := by
    ext ⟨fa, fb⟩; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
      Set.mem_prod, sumElimMeasurableEquiv]
    exact ⟨fun h ↦ ⟨fun a ↦ h (Sum.inl a), fun b ↦ h (Sum.inr b)⟩,
      fun ⟨ha, hb⟩ x ↦ Sum.rec ha hb x⟩
  rw [Measure.map_apply (sumElimMeasurableEquiv α β).measurable (.univ_pi hs), hpre,
    Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
  exact (Fintype.prod_sum_type fun x : α ⊕ β ↦ stdComplexGaussianMeasure (s x)).symm

private noncomputable def pilotStack (M K : ℕ) (Q : Matrix (Fin K) (Fin K) ℂ)
    (ω : ChannelPilotSpace M K) : ((Fin M × Fin K) ⊕ (Fin M × Fin K)) → ℂ :=
  sumElimMeasurableEquiv (Fin M × Fin K) (Fin M × Fin K) ((ω.1ᴴ).vec, ((ω.2 * Q)ᴴ).vec)

private lemma measurable_pilotStack (M K : ℕ) (Q : Matrix (Fin K) (Fin K) ℂ) :
    Measurable (pilotStack M K Q) :=
  (sumElimMeasurableEquiv _ _).measurable.comp (((vecConjMeasurableEquiv M K).measurable.comp
    measurable_fst).prodMk (((vecConjMeasurableEquiv M K).measurable.comp
      (measurable_matrix_mul_right Q)).comp measurable_snd))

private lemma hasLaw_pilotStack {M K : ℕ} {Q : Matrix (Fin K) (Fin K) ℂ} (hQ : Qᴴ * Q = 1) :
    HasLaw (pilotStack M K Q)
      (properComplexGaussianMeasure (0 : ((Fin M × Fin K) ⊕ (Fin M × Fin K)) → ℂ) 1)
      (channelPilotMeasure M K) := by
  have hv1 : Measurable (fun X : Matrix (Fin M) (Fin K) ℂ ↦ (Xᴴ).vec) :=
    (vecConjMeasurableEquiv M K).measurable
  have hv2 : Measurable (fun X : Matrix (Fin M) (Fin K) ℂ ↦ ((X * Q)ᴴ).vec) :=
    hv1.comp (measurable_matrix_mul_right Q)
  refine ⟨(measurable_pilotStack M K Q).aemeasurable, ?_⟩
  change (channelPilotMeasure M K).map ((sumElimMeasurableEquiv _ _) ∘
      Prod.map (fun X : Matrix (Fin M) (Fin K) ℂ ↦ (Xᴴ).vec)
        (fun X : Matrix (Fin M) (Fin K) ℂ ↦ ((X * Q)ᴴ).vec)) = _
  rw [← Measure.map_map (sumElimMeasurableEquiv _ _).measurable (hv1.prodMap hv2),
    channelPilotMeasure_def, ← Measure.map_prod_map _ _ hv1 hv2,
    map_vec_conjTranspose_stdComplexGaussianMatrix,
    show (fun X : Matrix (Fin M) (Fin K) ℂ ↦ ((X * Q)ᴴ).vec) =
      (fun Y : Matrix (Fin M) (Fin K) ℂ ↦ (Yᴴ).vec) ∘ (· * Q) from rfl,
    ← Measure.map_map hv1 (measurable_matrix_mul_right Q),
    map_mul_right_stdComplexGaussianMatrix M K hQ, map_vec_conjTranspose_stdComplexGaussianMatrix]
  exact map_sum_elim_properComplexGaussianMeasure_one (Fin M × Fin K) (Fin M × Fin K)

private noncomputable def pilotGain {K : ℕ} (α pP : Fin K → ℝ) (k : Fin K) : ℝ :=
  α k * (K : ℝ) * pP k / (α k * (K : ℝ) * pP k + 1)
private noncomputable def estCoeffH {K : ℕ} (α pP : Fin K → ℝ) (k : Fin K) : ℝ :=
  pilotGain α pP k * Real.sqrt (α k)
private noncomputable def estCoeffN {K : ℕ} (α pP : Fin K → ℝ) (k : Fin K) : ℝ :=
  pilotGain α pP k / Real.sqrt ((K : ℝ) * pP k)
private noncomputable def errCoeffH {K : ℕ} (α pP : Fin K → ℝ) (k : Fin K) : ℝ :=
  (1 - pilotGain α pP k) * Real.sqrt (α k)
private noncomputable def errCoeffN {K : ℕ} (α pP : Fin K → ℝ) (k : Fin K) : ℝ :=
  -(pilotGain α pP k / Real.sqrt ((K : ℝ) * pP k))

private lemma estCoeffH_sq_add_estCoeffN_sq {K : ℕ} (hK : 0 < K) {α pP : Fin K → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hpP : ∀ i, 0 < pP i) (k : Fin K) :
    estCoeffH α pP k ^ 2 + estCoeffN α pP k ^ 2 = pilotEstVar (α k) K (pP k) := by
  have hKp : 0 < (K : ℝ) * pP k := mul_pos (Nat.cast_pos.mpr hK) (hpP k)
  have hden : α k * (K : ℝ) * pP k + 1 ≠ 0 := by linarith [mul_nonneg (hα k) hKp.le]
  rw [estCoeffH, estCoeffN, pilotGain, pilotEstVar_def]
  simp only [mul_pow, div_pow, Real.sq_sqrt (hα k), Real.sq_sqrt hKp.le]
  field_simp [hKp.ne', hden]

private lemma errCoeffH_sq_add_errCoeffN_sq {K : ℕ} (hK : 0 < K) {α pP : Fin K → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hpP : ∀ i, 0 < pP i) (k : Fin K) :
    errCoeffH α pP k ^ 2 + errCoeffN α pP k ^ 2 = pilotErrVar (α k) K (pP k) := by
  have hKp : 0 < (K : ℝ) * pP k := mul_pos (Nat.cast_pos.mpr hK) (hpP k)
  have hden : α k * (K : ℝ) * pP k + 1 ≠ 0 := by linarith [mul_nonneg (hα k) hKp.le]
  rw [errCoeffH, errCoeffN, pilotGain, pilotErrVar_def]
  simp only [mul_pow, neg_sq, div_pow, Real.sq_sqrt (hα k), Real.sq_sqrt hKp.le]
  field_simp [hKp.ne', hden]; ring

private lemma estCoeff_mul_errCoeff_eq_zero {K : ℕ} (hK : 0 < K) {α pP : Fin K → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hpP : ∀ i, 0 < pP i) (k : Fin K) :
    estCoeffH α pP k * errCoeffH α pP k + estCoeffN α pP k * errCoeffN α pP k = 0 := by
  have hKp : 0 < (K : ℝ) * pP k := mul_pos (Nat.cast_pos.mpr hK) (hpP k)
  have hden : α k * (K : ℝ) * pP k + 1 ≠ 0 := by linarith [mul_nonneg (hα k) hKp.le]
  rw [estCoeffH, estCoeffN, errCoeffH, errCoeffN,
    show pilotGain α pP k * Real.sqrt (α k) * ((1 - pilotGain α pP k) * Real.sqrt (α k)) =
      pilotGain α pP k * (1 - pilotGain α pP k) * Real.sqrt (α k) ^ 2 by ring,
    show (pilotGain α pP k / Real.sqrt ((K : ℝ) * pP k)) *
        (-(pilotGain α pP k / Real.sqrt ((K : ℝ) * pP k))) =
      -(pilotGain α pP k ^ 2 / Real.sqrt ((K : ℝ) * pP k) ^ 2) by ring,
    Real.sq_sqrt (hα k), Real.sq_sqrt hKp.le, pilotGain]
  field_simp [hKp.ne', hden]; ring

private noncomputable def pilotLinMat (M K : ℕ) (cH cN : Fin K → ℝ) :
    Matrix (Fin M × Fin K) ((Fin M × Fin K) ⊕ (Fin M × Fin K)) ℂ :=
  Matrix.of fun i j ↦ match j with
    | Sum.inl p => if i = p then (cH i.2 : ℂ) else 0
    | Sum.inr p => if i = p then (cN i.2 : ℂ) else 0

private lemma pilotLinMat_mulVec_pilotStack {M K : ℕ} (cH cN : Fin K → ℝ)
    (Q : Matrix (Fin K) (Fin K) ℂ) (ω : ChannelPilotSpace M K) (r : Fin M) (k : Fin K) :
    (pilotLinMat M K cH cN *ᵥ pilotStack M K Q ω) (r, k) =
      (cH k : ℂ) * star (ω.1 r k) + (cN k : ℂ) * star ((ω.2 *ᵥ fun j ↦ Q j k) r) := by
  classical
  simp only [Matrix.mulVec, dotProduct, pilotLinMat, Matrix.of_apply, Fintype.sum_sum_type]
  change (∑ x : Fin M × Fin K, (if (r, k) = x then (cH k : ℂ) else 0) * (ω.1ᴴ).vec x) +
      (∑ x : Fin M × Fin K, (if (r, k) = x then (cN k : ℂ) else 0) * ((ω.2 * Q)ᴴ).vec x) = _
  rw [Finset.sum_eq_single (r, k) (fun _ _ h ↦ by simp [h.symm]) (by simp),
    Finset.sum_eq_single (r, k) (fun _ _ h ↦ by simp [h.symm]) (by simp)]
  simp [Matrix.mul_apply]

private lemma sum_ite_pair_mul {M K : ℕ} (a b : ℂ) (p₁ p₂ : Fin M × Fin K) :
    (∑ p : Fin M × Fin K, (if p₁ = p then a else 0) * star (if p₂ = p then b else 0)) =
      if p₁ = p₂ then a * star b else 0 := by
  classical
  rw [Finset.sum_eq_single p₁ (fun p _ hp ↦ by simp [hp.symm]) (by simp)]
  by_cases h : p₁ = p₂ <;> simp [h, eq_comm]

private lemma pilotLinMat_mul_conjTranspose {M K : ℕ} (cH₁ cN₁ cH₂ cN₂ : Fin K → ℝ) :
    pilotLinMat M K cH₁ cN₁ * (pilotLinMat M K cH₂ cN₂)ᴴ =
      Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin M) (Fin M) ℂ)
        (Matrix.diagonal fun k ↦ ((cH₁ k * cH₂ k + cN₁ k * cN₂ k : ℝ) : ℂ)) := by
  ext ⟨r₁, k₁⟩ ⟨r₂, k₂⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, pilotLinMat, Matrix.of_apply,
    Fintype.sum_sum_type, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal_apply]
  rw [sum_ite_pair_mul, sum_ite_pair_mul]
  by_cases hr : r₁ = r₂ <;> by_cases hk : k₁ = k₂ <;> simp [hr, hk, Complex.ofReal_mul]

private lemma vecConj_mmseEstMatrix_eq {M K : ℕ} (α pP : Fin K → ℝ)
    {Q : Matrix (Fin K) (Fin K) ℂ} (hQ : Qᴴ * Q = 1) (hK : 0 < K) (hpP : ∀ i, 0 < pP i)
    (ω : ChannelPilotSpace M K) :
    ((mmseEstMatrix K α pP Q ω)ᴴ).vec =
      pilotLinMat M K (estCoeffH α pP) (estCoeffN α pP) *ᵥ pilotStack M K Q ω := by
  ext ⟨r, k⟩
  rw [pilotLinMat_mulVec_pilotStack,
    show ((mmseEstMatrix K α pP Q ω)ᴴ).vec (r, k) = star (mmseEstVec K α pP Q ω k r) by simp,
    mmseEstVec_apply, despreadPilotVec_eq_add α pP hQ hK hpP ω k, Pi.add_apply,
    trueChannelVec_apply, despreadNoiseVec_apply, star_mul, star_add, star_mul, star_mul]
  simp only [Complex.star_def, Complex.conj_inv, Complex.conj_ofReal]
  simp only [estCoeffH, estCoeffN, pilotGain, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_add, Complex.ofReal_one]; ring

private lemma vecConj_mmseErrMatrix_eq {M K : ℕ} (α pP : Fin K → ℝ)
    {Q : Matrix (Fin K) (Fin K) ℂ} (hQ : Qᴴ * Q = 1) (hK : 0 < K) (hpP : ∀ i, 0 < pP i)
    (ω : ChannelPilotSpace M K) :
    ((mmseErrMatrix K α pP Q ω)ᴴ).vec =
      pilotLinMat M K (errCoeffH α pP) (errCoeffN α pP) *ᵥ pilotStack M K Q ω := by
  ext ⟨r, k⟩
  rw [pilotLinMat_mulVec_pilotStack,
    show ((mmseErrMatrix K α pP Q ω)ᴴ).vec (r, k) = star (mmseErrVec K α pP Q ω k r) by simp,
    mmseErrVec_apply, mmseEstVec_apply, despreadPilotVec_eq_add α pP hQ hK hpP ω k,
    Pi.add_apply, trueChannelVec_apply, despreadNoiseVec_apply, star_sub, star_mul, star_mul,
    star_add, star_mul, star_mul]
  simp only [Complex.star_def, Complex.conj_inv, Complex.conj_ofReal]
  simp only [errCoeffH, errCoeffN, pilotGain, Complex.ofReal_mul, Complex.ofReal_sub,
    Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_neg, Complex.ofReal_div]; ring

private lemma hasLaw_pilotLinMat {M K : ℕ} {Q : Matrix (Fin K) (Fin K) ℂ} (hQ : Qᴴ * Q = 1)
    (F : ChannelPilotSpace M K → Matrix (Fin M) (Fin K) ℂ) (hF_meas : Measurable F)
    (cH cN v : Fin K → ℝ) (hv : ∀ i, 0 ≤ v i) (hsq : ∀ i, cH i ^ 2 + cN i ^ 2 = v i)
    (hF_vec : ∀ ω, ((F ω)ᴴ).vec = pilotLinMat M K cH cN *ᵥ pilotStack M K Q ω) :
    HasLaw F (complexGaussianMatrix M K 0 (Matrix.diagonal fun k ↦ (v k : ℂ)))
      (channelPilotMeasure M K) := by
  let S : Matrix (Fin K) (Fin K) ℂ := Matrix.diagonal fun k ↦ (v k : ℂ)
  have hS : S.PosSemidef := posSemidef_diagonal_ofReal hv
  refine ⟨hF_meas.aemeasurable, ?_⟩
  apply map_injective_of_equiv (vecConjMeasurableEquiv M K)
  rw [Measure.map_map (vecConjMeasurableEquiv M K).measurable hF_meas]
  have hcov : pilotLinMat M K cH cN *
      (1 : Matrix ((Fin M × Fin K) ⊕ (Fin M × Fin K)) ((Fin M × Fin K) ⊕ (Fin M × Fin K)) ℂ) *
      (pilotLinMat M K cH cN)ᴴ =
      Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin M) (Fin M) ℂ) S := by
    rw [Matrix.mul_one, pilotLinMat_mul_conjTranspose]; congr 1; ext i j
    by_cases hij : i = j
    · subst hij; simp only [S, Matrix.diagonal_apply, ↓reduceIte]; norm_cast
      simp only [← sq]; exact hsq i
    · simp [S, hij]
  have haff := (hasLaw_pilotStack hQ).affine_properComplexGaussianMeasure
    Matrix.PosDef.one.posSemidef (pilotLinMat M K cH cN) 0
  have hmap := map_vec_conjTranspose_complexGaussianMatrix M K 0 hS
  simp only [Matrix.conjTranspose_zero, Matrix.vec_zero] at hmap
  change ((channelPilotMeasure M K).map
      ((vecConjMeasurableEquiv M K : Matrix (Fin M) (Fin K) ℂ → Fin M × Fin K → ℂ) ∘ F)) = _
  rw [show (vecConjMeasurableEquiv M K : Matrix (Fin M) (Fin K) ℂ → Fin M × Fin K → ℂ) ∘ F =
      fun ω ↦ pilotLinMat M K cH cN *ᵥ pilotStack M K Q ω + 0 from
      funext fun ω ↦ (hF_vec ω).trans (add_zero _).symm,
    haff.map_eq, Matrix.mulVec_zero, add_zero, hcov, ← hmap]; rfl

private lemma measurable_trueChannelVec {M K : ℕ} (α : Fin K → ℝ) (k : Fin K) :
    Measurable (fun ω : ChannelPilotSpace M K ↦ trueChannelVec α ω k) :=
  Measurable.of_eval fun _ ↦ measurable_const.mul (Matrix.measurable_apply.comp measurable_fst)

private lemma measurable_despreadPilotVec {M K : ℕ} (α pP : Fin K → ℝ)
    (Q : Matrix (Fin K) (Fin K) ℂ) (k : Fin K) :
    Measurable (fun ω : ChannelPilotSpace M K ↦ despreadPilotVec K α pP Q ω k) := by
  have hrec : Measurable (pilotReceived K M α pP Q) :=
    Measurable.of_eval_matrix _ fun r _ ↦ by
      simp only [pilotReceived_apply]
      exact (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.mul
        (((measurable_pi_apply r).comp (measurable_trueChannelVec α i)).mul_const _)).add
        (Matrix.measurable_apply.comp measurable_snd)
  exact Measurable.of_eval fun r ↦ by
    simp only [despreadPilotVec_apply, Matrix.mulVec, dotProduct]
    exact measurable_const.mul (Finset.measurable_sum Finset.univ fun c _ ↦
      ((Matrix.measurable_apply (i := r) (j := c)).comp hrec).mul_const _)

private lemma measurable_mmseEstMatrix {M K : ℕ} (α pP : Fin K → ℝ)
    (Q : Matrix (Fin K) (Fin K) ℂ) : Measurable (mmseEstMatrix (M := M) K α pP Q) :=
  Measurable.of_eval_matrix _ fun r k ↦
    measurable_const.mul ((measurable_pi_apply r).comp (measurable_despreadPilotVec α pP Q k))

private lemma measurable_mmseErrMatrix {M K : ℕ} (α pP : Fin K → ℝ)
    (Q : Matrix (Fin K) (Fin K) ℂ) : Measurable (mmseErrMatrix (M := M) K α pP Q) :=
  Measurable.of_eval_matrix _ fun r k ↦
    ((measurable_pi_apply r).comp (measurable_trueChannelVec α k)).sub
      ((Matrix.measurable_apply (i := r) (j := k)).comp (measurable_mmseEstMatrix α pP Q))

private lemma pilotErrVar_nonneg_of {a : ℝ} (ha : 0 ≤ a) {K : ℕ} {p : ℝ} (hp : 0 < p) :
    0 ≤ pilotErrVar a K p :=
  pilotErrVar_def a K p ▸ div_nonneg ha (by positivity)

/-- Under `channelPilotMeasure M K` (`Qᴴ * Q = 1`, `0 < K`, `0 ≤ α i`, `0 < pP i`), the MMSE
channel estimate matrix $\widehat{\mathbf{H}}$ has law
`complexGaussianMatrix M K 0 (diagonal (fun k ↦ pilotEstVar (α k) K (pP k)))`. -/
theorem hasLaw_mmseEstMatrix {M K : ℕ} (α pP : Fin K → ℝ) {Q : Matrix (Fin K) (Fin K) ℂ}
    (hQ : Qᴴ * Q = 1) (hK : 0 < K) (hα : ∀ i, 0 ≤ α i) (hpP : ∀ i, 0 < pP i) :
    HasLaw (mmseEstMatrix (M := M) K α pP Q)
      (complexGaussianMatrix M K 0 (Matrix.diagonal fun k ↦ (pilotEstVar (α k) K (pP k) : ℂ)))
      (channelPilotMeasure M K) :=
  hasLaw_pilotLinMat hQ _ (measurable_mmseEstMatrix α pP Q) (estCoeffH α pP) (estCoeffN α pP)
    (fun k ↦ pilotEstVar (α k) K (pP k))
    (fun k ↦ pilotEstVar_nonneg (hα k) K (hpP k).le)
    (estCoeffH_sq_add_estCoeffN_sq hK hα hpP)
    (vecConj_mmseEstMatrix_eq α pP hQ hK hpP)

/-- Under `channelPilotMeasure M K` (`Qᴴ * Q = 1`, `0 < K`, `0 ≤ α i`, `0 < pP i`), the MMSE
estimation error matrix $\widetilde{\mathbf{H}}$ has law
`complexGaussianMatrix M K 0 (diagonal (fun k ↦ pilotErrVar (α k) K (pP k)))`. -/
theorem hasLaw_mmseErrMatrix {M K : ℕ} (α pP : Fin K → ℝ) {Q : Matrix (Fin K) (Fin K) ℂ}
    (hQ : Qᴴ * Q = 1) (hK : 0 < K) (hα : ∀ i, 0 ≤ α i) (hpP : ∀ i, 0 < pP i) :
    HasLaw (mmseErrMatrix (M := M) K α pP Q)
      (complexGaussianMatrix M K 0 (Matrix.diagonal fun k ↦ (pilotErrVar (α k) K (pP k) : ℂ)))
      (channelPilotMeasure M K) :=
  hasLaw_pilotLinMat hQ _ (measurable_mmseErrMatrix α pP Q) (errCoeffH α pP) (errCoeffN α pP)
    (fun k ↦ pilotErrVar (α k) K (pP k))
    (fun k ↦ pilotErrVar_nonneg_of (hα k) (hpP k))
    (errCoeffH_sq_add_errCoeffN_sq hK hα hpP)
    (vecConj_mmseErrMatrix_eq α pP hQ hK hpP)

private lemma indepFun_comp_of_map {Ω α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] {μ : Measure Ω} {ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {H : Ω → α}
    (hH : Measurable H) (hmap : μ.map H = ν) {F : α → β} {G : α → γ}
    (hF : Measurable F) (hG : Measurable G) (hFG : IndepFun F G ν) :
    IndepFun (fun ω ↦ F (H ω)) (fun ω ↦ G (H ω)) μ := by
  change IndepFun (F ∘ H) (G ∘ H) μ
  rw [indepFun_iff_map_prod_eq_prod_map_map (hF.comp hH).aemeasurable (hG.comp hH).aemeasurable]
  change μ.map ((fun a ↦ (F a, G a)) ∘ H) = (μ.map (F ∘ H)).prod (μ.map (G ∘ H))
  rw [← Measure.map_map (hF.prodMk hG) hH, hmap,
    (indepFun_iff_map_prod_eq_prod_map_map hF.aemeasurable hG.aemeasurable).mp hFG,
    ← Measure.map_map hF hH, ← Measure.map_map hG hH, hmap]

/-- Joint independence of $\widehat{\mathbf{H}}$ and $\widetilde{\mathbf{H}}$ under
`channelPilotMeasure M K`. -/
theorem indepFun_mmseEstMatrix_mmseErrMatrix {M K : ℕ} (α pP : Fin K → ℝ)
    {Q : Matrix (Fin K) (Fin K) ℂ} (hQ : Qᴴ * Q = 1) (hK : 0 < K)
    (hα : ∀ i, 0 ≤ α i) (hpP : ∀ i, 0 < pP i) :
    IndepFun (mmseEstMatrix (M := M) K α pP Q) (mmseErrMatrix (M := M) K α pP Q)
      (channelPilotMeasure M K) := by
  let A := pilotLinMat M K (estCoeffH α pP) (estCoeffN α pP)
  let B := pilotLinMat M K (errCoeffH α pP) (errCoeffN α pP)
  have hAB : A * Bᴴ = 0 := by
    rw [pilotLinMat_mul_conjTranspose, show (Matrix.diagonal fun k ↦
        ((estCoeffH α pP k * errCoeffH α pP k +
          estCoeffN α pP k * errCoeffN α pP k : ℝ) : ℂ)) = 0 from by
      ext i j; by_cases hij : i = j
      · subst hij; simp only [Matrix.diagonal_apply, ↓reduceIte, Matrix.zero_apply]
        norm_cast; exact estCoeff_mul_errCoeff_eq_zero hK hα hpP i
      · simp [hij], Matrix.kronecker_zero]
  have hind_vec : IndepFun (fun z ↦ A *ᵥ z) (fun z ↦ B *ᵥ z)
      (properComplexGaussianMeasure (0 : ((Fin M × Fin K) ⊕ (Fin M × Fin K)) → ℂ) 1) := by
    rw [← show (((1 : ℝ) : ℂ) • (1 : Matrix _ _ ℂ)) = 1 by simp]
    exact indepFun_mulVec_properComplexGaussianMeasure_of_mul_conjTranspose_eq_zero
      zero_le_one hAB
  have hmeas_mulVec (C : Matrix (Fin M × Fin K) ((Fin M × Fin K) ⊕ (Fin M × Fin K)) ℂ) :
      Measurable (fun z : ((Fin M × Fin K) ⊕ (Fin M × Fin K)) → ℂ ↦ C *ᵥ z) :=
    Measurable.of_eval fun _ ↦ Finset.measurable_sum Finset.univ fun _ _ ↦
      measurable_const.mul (measurable_pi_apply _)
  have hind_stack := indepFun_comp_of_map (measurable_pilotStack M K Q)
    (hasLaw_pilotStack (M := M) (K := K) hQ).map_eq (hmeas_mulVec A) (hmeas_mulVec B) hind_vec
  rw [show mmseEstMatrix (M := M) K α pP Q =
      (vecConjMeasurableEquiv M K).symm ∘ fun ω ↦ A *ᵥ pilotStack M K Q ω from funext fun ω ↦
        ((vecConjMeasurableEquiv M K).left_inv _).symm.trans (congrArg
          (vecConjMeasurableEquiv M K).symm (vecConj_mmseEstMatrix_eq α pP hQ hK hpP ω)),
    show mmseErrMatrix (M := M) K α pP Q =
      (vecConjMeasurableEquiv M K).symm ∘ fun ω ↦ B *ᵥ pilotStack M K Q ω from funext fun ω ↦
        ((vecConjMeasurableEquiv M K).left_inv _).symm.trans (congrArg
          (vecConjMeasurableEquiv M K).symm (vecConj_mmseErrMatrix_eq α pP hQ hK hpP ω))]
  exact hind_stack.comp (vecConjMeasurableEquiv M K).symm.measurable
    (vecConjMeasurableEquiv M K).symm.measurable

/-- Under `channelPilotMeasure M K` (`Qᴴ * Q = 1`, `0 < K`, `0 < α i`, `0 < pP i`), the
whitened estimate matrix $\breve{\mathbf{H}}$ has standard complex Gaussian matrix law
`stdComplexGaussianMatrix M K`. -/
theorem hasLaw_whitenedEstMatrix {M K : ℕ} (α pP : Fin K → ℝ) {Q : Matrix (Fin K) (Fin K) ℂ}
    (hQ : Qᴴ * Q = 1) (hK : 0 < K) (hα : ∀ i, 0 < α i) (hpP : ∀ i, 0 < pP i) :
    HasLaw (whitenedEstMatrix (M := M) K α pP Q) (stdComplexGaussianMatrix M K)
      (channelPilotMeasure M K) := by
  let D : Matrix (Fin K) (Fin K) ℂ :=
    Matrix.diagonal fun k ↦ ((Real.sqrt (pilotEstVar (α k) K (pP k)))⁻¹ : ℂ)
  have hS : (Matrix.diagonal fun k ↦ (pilotEstVar (α k) K (pP k) : ℂ)).PosSemidef :=
    posSemidef_diagonal_ofReal fun k ↦ (pilotEstVar_pos (hα k) hK (hpP k)).le
  have hcov : Dᴴ * (Matrix.diagonal fun k ↦ (pilotEstVar (α k) K (pP k) : ℂ)) * D = 1 := by
    ext i j; by_cases hij : i = j
    · subst hij
      have hpos := pilotEstVar_pos (hα i) hK (hpP i)
      have hne : (Real.sqrt (pilotEstVar (α i) K (pP i)) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'
      simp only [D, Matrix.mul_diagonal, Matrix.diagonal_conjTranspose, Matrix.diagonal_apply,
        ↓reduceIte, Pi.star_apply, Complex.star_def, Complex.conj_inv, Complex.conj_ofReal,
        Matrix.one_apply_eq]
      rw [show (pilotEstVar (α i) K (pP i) : ℂ) =
        (Real.sqrt (pilotEstVar (α i) K (pP i)) : ℂ) ^ 2 by
        exact_mod_cast (Real.sq_sqrt hpos.le).symm]; field_simp [hne]
    · simp [D, hij]
  have hmap := map_mul_right_complexGaussianMatrix M K K 0 hS D
  rw [Matrix.zero_mul, hcov, ← stdComplexGaussianMatrix_def] at hmap
  rw [show whitenedEstMatrix (M := M) K α pP Q =
      (fun X : Matrix (Fin M) (Fin K) ℂ ↦ X * D) ∘ mmseEstMatrix (M := M) K α pP Q from
      funext fun ω ↦ by ext r k; simp [D, Matrix.mul_diagonal, mul_comm]]
  exact (HasLaw.mk (measurable_matrix_mul_right D).aemeasurable hmap).comp
    (hasLaw_mmseEstMatrix α pP hQ hK (fun i ↦ (hα i).le) hpP)

/-- Joint independence of $\breve{\mathbf{H}}$ and $\widetilde{\mathbf{H}}$ under
`channelPilotMeasure M K`. -/
theorem indepFun_whitenedEstMatrix_mmseErrMatrix {M K : ℕ} (α pP : Fin K → ℝ)
    {Q : Matrix (Fin K) (Fin K) ℂ} (hQ : Qᴴ * Q = 1) (hK : 0 < K)
    (hα : ∀ i, 0 ≤ α i) (hpP : ∀ i, 0 < pP i) :
    IndepFun (whitenedEstMatrix (M := M) K α pP Q) (mmseErrMatrix (M := M) K α pP Q)
      (channelPilotMeasure M K) :=
  (indepFun_mmseEstMatrix_mmseErrMatrix α pP hQ hK hα hpP).comp
    (Measurable.of_eval_matrix _ fun _ _ ↦ measurable_const.mul Matrix.measurable_apply)
    measurable_id

/-- Under `channelPilotMeasure M K`, column `k` of $\widehat{\mathbf{H}}$ (`mmseEstVec`) has
law `properComplexGaussianMeasure 0 ((pilotEstVar (α k) K (pP k) : ℂ) • 1)`. -/
theorem hasLaw_mmseEstVec {M K : ℕ} (α pP : Fin K → ℝ) {Q : Matrix (Fin K) (Fin K) ℂ}
    (hQ : Qᴴ * Q = 1) (hK : 0 < K) (hα : ∀ i, 0 ≤ α i) (hpP : ∀ i, 0 < pP i) (k : Fin K) :
    HasLaw (fun ω : ChannelPilotSpace M K ↦ mmseEstVec K α pP Q ω k)
      (properComplexGaussianMeasure (0 : Fin M → ℂ)
        ((pilotEstVar (α k) K (pP k) : ℂ) • 1))
      (channelPilotMeasure M K) :=
  (hasLaw_col_complexGaussianMatrix_diagonal M K
    (fun j ↦ pilotEstVar_nonneg (hα j) K (hpP j).le) k).comp
    (hasLaw_mmseEstMatrix (M := M) α pP hQ hK hα hpP)

/-- Under `channelPilotMeasure M K`, the columns `k ↦ fun ω ↦ mmseEstVec K α pP Q ω k` are
mutually independent. -/
theorem iIndepFun_mmseEstVec {M K : ℕ} (α pP : Fin K → ℝ) {Q : Matrix (Fin K) (Fin K) ℂ}
    (hQ : Qᴴ * Q = 1) (hK : 0 < K) (hα : ∀ i, 0 ≤ α i) (hpP : ∀ i, 0 < pP i) :
    iIndepFun (fun (k : Fin K) (ω : ChannelPilotSpace M K) ↦ mmseEstVec K α pP Q ω k)
      (channelPilotMeasure M K) :=
  iIndepFun_comp_of_map (measurable_mmseEstMatrix α pP Q)
    (hasLaw_mmseEstMatrix (M := M) α pP hQ hK hα hpP).map_eq measurable_col
    (iIndepFun_col_complexGaussianMatrix_diagonal M K
      fun j ↦ pilotEstVar_nonneg (hα j) K (hpP j).le)

/-- Pairwise independence of distinct MMSE channel estimate columns $\hat{\mathbf{h}}_k$ and
$\hat{\mathbf{h}}_i$ (`k ≠ i`). -/
theorem indepFun_mmseEstVec_of_ne {M K : ℕ} (α pP : Fin K → ℝ) {Q : Matrix (Fin K) (Fin K) ℂ}
    (hQ : Qᴴ * Q = 1) (hK : 0 < K) (hα : ∀ i, 0 ≤ α i) (hpP : ∀ i, 0 < pP i)
    {k i : Fin K} (hki : k ≠ i) :
    IndepFun (fun ω : ChannelPilotSpace M K ↦ mmseEstVec K α pP Q ω k)
      (fun ω : ChannelPilotSpace M K ↦ mmseEstVec K α pP Q ω i)
      (channelPilotMeasure M K) :=
  (iIndepFun_mmseEstVec α pP hQ hK hα hpP).indepFun hki

/-- Under `channelPilotMeasure M K`, column `k` of $\widetilde{\mathbf{H}}$ (`mmseErrVec`) has
law `properComplexGaussianMeasure 0 ((pilotErrVar (α k) K (pP k) : ℂ) • 1)`. -/
theorem hasLaw_mmseErrVec {M K : ℕ} (α pP : Fin K → ℝ) {Q : Matrix (Fin K) (Fin K) ℂ}
    (hQ : Qᴴ * Q = 1) (hK : 0 < K) (hα : ∀ i, 0 ≤ α i) (hpP : ∀ i, 0 < pP i) (k : Fin K) :
    HasLaw (fun ω : ChannelPilotSpace M K ↦ mmseErrVec K α pP Q ω k)
      (properComplexGaussianMeasure (0 : Fin M → ℂ)
        ((pilotErrVar (α k) K (pP k) : ℂ) • 1))
      (channelPilotMeasure M K) :=
  (hasLaw_col_complexGaussianMatrix_diagonal M K
    (fun j ↦ pilotErrVar_nonneg_of (hα j) (hpP j)) k).comp
    (hasLaw_mmseErrMatrix (M := M) α pP hQ hK hα hpP)

/-- Under `channelPilotMeasure M K`, the columns `k ↦ fun ω ↦ mmseErrVec K α pP Q ω k` are
mutually independent. -/
theorem iIndepFun_mmseErrVec {M K : ℕ} (α pP : Fin K → ℝ) {Q : Matrix (Fin K) (Fin K) ℂ}
    (hQ : Qᴴ * Q = 1) (hK : 0 < K) (hα : ∀ i, 0 ≤ α i) (hpP : ∀ i, 0 < pP i) :
    iIndepFun (fun (k : Fin K) (ω : ChannelPilotSpace M K) ↦ mmseErrVec K α pP Q ω k)
      (channelPilotMeasure M K) :=
  iIndepFun_comp_of_map (measurable_mmseErrMatrix α pP Q)
    (hasLaw_mmseErrMatrix (M := M) α pP hQ hK hα hpP).map_eq measurable_col
    (iIndepFun_col_complexGaussianMatrix_diagonal M K
      fun j ↦ pilotErrVar_nonneg_of (hα j) (hpP j))

/-- Pairwise independence of any MMSE channel estimate column $\hat{\mathbf{h}}_k$ and any
MMSE estimation error column $\tilde{\mathbf{h}}_i$. -/
theorem indepFun_mmseEstVec_mmseErrVec {M K : ℕ} (α pP : Fin K → ℝ)
    {Q : Matrix (Fin K) (Fin K) ℂ} (hQ : Qᴴ * Q = 1) (hK : 0 < K)
    (hα : ∀ i, 0 ≤ α i) (hpP : ∀ i, 0 < pP i) (k i : Fin K) :
    IndepFun (fun ω : ChannelPilotSpace M K ↦ mmseEstVec K α pP Q ω k)
      (fun ω : ChannelPilotSpace M K ↦ mmseErrVec K α pP Q ω i)
      (channelPilotMeasure M K) :=
  (indepFun_mmseEstMatrix_mmseErrMatrix α pP hQ hK hα hpP).comp
    (measurable_col k) (measurable_col i)

/-! ### 3. Data Transmission Model, Linear Detectors, SINR, and Variance Matching -/

/-- Received uplink data signal vector $\mathbf{y} = \sum_{k} \mathbf{h}_k \sqrt{p_k^d} s_k +
\mathbf{n}$ (`eq. (1)`). -/
def receivedDataSignal {M K : ℕ} (h : Fin K → Fin M → ℂ) (pD : Fin K → ℝ)
    (s : Fin K → ℂ) (n : Fin M → ℂ) : Fin M → ℂ :=
  (∑ k : Fin K, (Real.sqrt (pD k) : ℂ) • s k • h k) + n

/-- Definitional unfolding of `receivedDataSignal`. -/
theorem receivedDataSignal_def {M K : ℕ} (h : Fin K → Fin M → ℂ) (pD : Fin K → ℝ)
    (s : Fin K → ℂ) (n : Fin M → ℂ) :
    receivedDataSignal h pD s n = (∑ k : Fin K, (Real.sqrt (pD k) : ℂ) • s k • h k) + n := by
  rfl

/-- Entrywise evaluation of `receivedDataSignal`. -/
@[simp]
theorem receivedDataSignal_apply {M K : ℕ} (h : Fin K → Fin M → ℂ) (pD : Fin K → ℝ)
    (s : Fin K → ℂ) (n : Fin M → ℂ) (r : Fin M) :
    receivedDataSignal h pD s n r =
      (∑ k : Fin K, (Real.sqrt (pD k) : ℂ) * s k * h k r) + n r := by
  simp [receivedDataSignal_def, Finset.sum_apply, smul_eq_mul, mul_assoc]

/-- Maximum-ratio combining (MRC) linear detector $\mathbf{A} = \widehat{\mathbf{H}}$
(`eq. (9)`). -/
def mrcDetector {M K : ℕ} (Hhat : Matrix (Fin M) (Fin K) ℂ) : Matrix (Fin M) (Fin K) ℂ :=
  Hhat

/-- Definitional unfolding of `mrcDetector`. -/
theorem mrcDetector_def {M K : ℕ} (Hhat : Matrix (Fin M) (Fin K) ℂ) :
    mrcDetector Hhat = Hhat := by rfl

/-- Entrywise evaluation of `mrcDetector`. -/
@[simp]
theorem mrcDetector_apply {M K : ℕ} (Hhat : Matrix (Fin M) (Fin K) ℂ) (r : Fin M) (k : Fin K) :
    mrcDetector Hhat r k = Hhat r k := by rfl

/-- Zero-forcing (ZF) linear detector
$\mathbf{A} = \widehat{\mathbf{H}} (\widehat{\mathbf{H}}^H \widehat{\mathbf{H}})^{-1}$
(`eq. (9)`). -/
def zfDetector {M K : ℕ} (Hhat : Matrix (Fin M) (Fin K) ℂ) : Matrix (Fin M) (Fin K) ℂ :=
  Hhat * (Hhatᴴ * Hhat)⁻¹

/-- Definitional unfolding of `zfDetector`. -/
theorem zfDetector_def {M K : ℕ} (Hhat : Matrix (Fin M) (Fin K) ℂ) :
    zfDetector Hhat = Hhat * (Hhatᴴ * Hhat)⁻¹ := by rfl

/-- Entrywise evaluation of `zfDetector`. -/
@[simp]
theorem zfDetector_apply {M K : ℕ} (Hhat : Matrix (Fin M) (Fin K) ℂ) (r : Fin M) (k : Fin K) :
    zfDetector Hhat r k = (Hhat * (Hhatᴴ * Hhat)⁻¹) r k := by rfl

/-- Linearly detected uplink data vector $\mathbf{y}^D = \mathbf{A}^H \mathbf{y}$ (`eq. (8)`).
-/
def detectedSignal {M K : ℕ} (A : Matrix (Fin M) (Fin K) ℂ) (y : Fin M → ℂ) : Fin K → ℂ :=
  Aᴴ *ᵥ y

/-- Definitional unfolding of `detectedSignal`. -/
theorem detectedSignal_def {M K : ℕ} (A : Matrix (Fin M) (Fin K) ℂ) (y : Fin M → ℂ) :
    detectedSignal A y = Aᴴ *ᵥ y := by rfl

/-- Coordinate `k` of `detectedSignal A y` equals `star (fun r ↦ A r k) ⬝ᵥ y`. -/
@[simp]
theorem detectedSignal_coord {M K : ℕ} (A : Matrix (Fin M) (Fin K) ℂ) (y : Fin M → ℂ)
    (k : Fin K) :
    detectedSignal A y k = star (fun r ↦ A r k) ⬝ᵥ y := by
  simp [detectedSignal_def, Matrix.mulVec, dotProduct]

/-- Processed signal decomposition (`eq. (10)`) splitting true channels into estimate plus
estimation error. -/
theorem detectedSignal_eq_add {M K : ℕ} (A Hhat Htilde : Matrix (Fin M) (Fin K) ℂ)
    (pD : Fin K → ℝ) (s : Fin K → ℂ) (n : Fin M → ℂ) :
    detectedSignal A (receivedDataSignal (fun i r ↦ Hhat r i + Htilde r i) pD s n) =
      (∑ i : Fin K, Aᴴ *ᵥ ((Real.sqrt (pD i) : ℂ) • s i • fun r ↦ Hhat r i)) +
        (∑ i : Fin K, Aᴴ *ᵥ ((Real.sqrt (pD i) : ℂ) • s i • fun r ↦ Htilde r i)) +
        Aᴴ *ᵥ n := by
  ext k
  simp only [detectedSignal_coord, dotProduct, Pi.star_apply, receivedDataSignal_apply,
    Pi.add_apply, Finset.sum_apply, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.smul_apply,
    smul_eq_mul, mul_add, Finset.sum_add_distrib]
  have hswap (X : Matrix (Fin M) (Fin K) ℂ) :
      (∑ r : Fin M, star (A r k) * ∑ i : Fin K, (Real.sqrt (pD i) : ℂ) * s i * X r i) =
        ∑ i : Fin K, ∑ r : Fin M, star (A r k) * ((Real.sqrt (pD i) : ℂ) * (s i * X r i)) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
  congr 1; rw [hswap Hhat, hswap Htilde]

/-- Per-device detected signal decomposition (`eq. (11)`): desired signal, inter-user
interference, channel-estimation-error interference, and processed noise. -/
theorem detectedSignal_apply {M K : ℕ} (A Hhat Htilde : Matrix (Fin M) (Fin K) ℂ)
    (pD : Fin K → ℝ) (s : Fin K → ℂ) (n : Fin M → ℂ) (k : Fin K) :
    detectedSignal A (receivedDataSignal (fun i r ↦ Hhat r i + Htilde r i) pD s n) k =
      (star (fun r ↦ A r k) ⬝ᵥ (fun r ↦ Hhat r k)) * (Real.sqrt (pD k) : ℂ) * s k +
        (∑ i ∈ Finset.univ.erase k,
          (star (fun r ↦ A r k) ⬝ᵥ (fun r ↦ Hhat r i)) * (Real.sqrt (pD i) : ℂ) * s i) +
        (∑ i : Fin K,
          (star (fun r ↦ A r k) ⬝ᵥ (fun r ↦ Htilde r i)) * (Real.sqrt (pD i) : ℂ) * s i) +
        star (fun r ↦ A r k) ⬝ᵥ n := by
  rw [detectedSignal_coord]
  simp only [dotProduct, Pi.star_apply, receivedDataSignal_apply, mul_add, Finset.sum_add_distrib]
  have hswap (X : Matrix (Fin M) (Fin K) ℂ) :
      (∑ r : Fin M, star (A r k) * ∑ i : Fin K, (Real.sqrt (pD i) : ℂ) * s i * X r i) =
        ∑ i : Fin K, (∑ r : Fin M, star (A r k) * X r i) * (Real.sqrt (pD i) : ℂ) * s i := by
    simp only [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hswap Hhat, hswap Htilde, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]

private lemma conjTranspose_inv_of_isHermitian {K : ℕ} (B : Matrix (Fin K) (Fin K) ℂ)
    (hHer : Bᴴ = B) (hdet : IsUnit B.det) : (B⁻¹)ᴴ = B⁻¹ := by
  have hinvR : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B hdet
  calc (B⁻¹)ᴴ = (B⁻¹)ᴴ * (B * B⁻¹) := by rw [hinvR, Matrix.mul_one]
    _ = ((B⁻¹)ᴴ * Bᴴ) * B⁻¹ := by rw [hHer, Matrix.mul_assoc]
    _ = B⁻¹ := by rw [← Matrix.conjTranspose_mul, hinvR, Matrix.conjTranspose_one, Matrix.one_mul]

/-- ZF biorthogonality: `(zfDetector Hhat)ᴴ * Hhat = 1` whenever `(Hhatᴴ * Hhat).det` is a unit.
-/
theorem zfDetector_conjTranspose_mul {M K : ℕ} {Hhat : Matrix (Fin M) (Fin K) ℂ}
    (hdet : IsUnit (Hhatᴴ * Hhat).det) :
    (zfDetector Hhat)ᴴ * Hhat = 1 := by
  rw [zfDetector_def, Matrix.conjTranspose_mul,
    conjTranspose_inv_of_isHermitian (Hhatᴴ * Hhat) (by simp [Matrix.conjTranspose_mul]) hdet,
    Matrix.mul_assoc]
  exact Matrix.nonsing_inv_mul (Hhatᴴ * Hhat) hdet

/-- Columnwise ZF biorthogonality (`line 898`): `star (a_k) ⬝ᵥ ĥ_i = if k = i then 1 else 0`. -/
theorem zfDetector_dotProduct_col {M K : ℕ} {Hhat : Matrix (Fin M) (Fin K) ℂ}
    (hdet : IsUnit (Hhatᴴ * Hhat).det) (k i : Fin K) :
    star (fun r ↦ zfDetector Hhat r k) ⬝ᵥ (fun r ↦ Hhat r i) = if k = i then 1 else 0 := by
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.one_apply] using
    congrFun (congrFun (zfDetector_conjTranspose_mul hdet) k) i

/-- Gram matrix identity `(zfDetector Hhat)ᴴ * zfDetector Hhat = (Hhatᴴ * Hhat)⁻¹` when
`IsUnit (Hhatᴴ * Hhat).det`. -/
theorem zfDetector_conjTranspose_mul_self {M K : ℕ} {Hhat : Matrix (Fin M) (Fin K) ℂ}
    (hdet : IsUnit (Hhatᴴ * Hhat).det) :
    (zfDetector Hhat)ᴴ * zfDetector Hhat = (Hhatᴴ * Hhat)⁻¹ := by
  nth_rw 2 [zfDetector_def]
  rw [← Matrix.mul_assoc, zfDetector_conjTranspose_mul hdet, Matrix.one_mul]

/-- Squared Euclidean norm `‖WithLp.toLp 2 v‖ ^ 2` equals `(star v ⬝ᵥ v).re`. -/
theorem norm_sq_toLp_two_eq_re_dotProduct {M : ℕ} (v : Fin M → ℂ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = (star v ⬝ᵥ v).re := by
  rw [EuclideanSpace.norm_sq_eq (WithLp.toLp 2 v)]; simp only [dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun r _ ↦ by
    simp only [Pi.star_apply, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      neg_mul, sub_neg_eq_add, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]

/-- Squared Euclidean norm of the `k`-th column of the ZF detector equals
`((Hhatᴴ * Hhat)⁻¹ k k).re`. -/
theorem norm_sq_zfDetector_col {M K : ℕ} {Hhat : Matrix (Fin M) (Fin K) ℂ}
    (hdet : IsUnit (Hhatᴴ * Hhat).det) (k : Fin K) :
    ‖WithLp.toLp 2 (fun r ↦ zfDetector Hhat r k)‖ ^ 2 = ((Hhatᴴ * Hhat)⁻¹ k k).re := by
  rw [norm_sq_toLp_two_eq_re_dotProduct, ← zfDetector_conjTranspose_mul_self hdet]
  simp [Matrix.mul_apply, dotProduct]

/-- Instantaneous SINR (`eq. (12)`) for linear detector `A`, channel estimate `Hhat`,
estimation error `Htilde`, and payload powers `pD`. -/
def detSinr (K M : ℕ) (pD : Fin K → ℝ) (A Hhat Htilde : Matrix (Fin M) (Fin K) ℂ)
    (k : Fin K) : ℝ :=
  pD k * ‖star (fun r ↦ A r k) ⬝ᵥ (fun r ↦ Hhat r k)‖ ^ 2 /
    ((∑ i ∈ Finset.univ.erase k, pD i * ‖star (fun r ↦ A r k) ⬝ᵥ (fun r ↦ Hhat r i)‖ ^ 2) +
      (∑ i : Fin K, pD i * ‖star (fun r ↦ A r k) ⬝ᵥ (fun r ↦ Htilde r i)‖ ^ 2) +
      ‖WithLp.toLp 2 (fun r ↦ A r k)‖ ^ 2)

/-- Definitional unfolding of `detSinr`. -/
theorem detSinr_def (K M : ℕ) (pD : Fin K → ℝ) (A Hhat Htilde : Matrix (Fin M) (Fin K) ℂ)
    (k : Fin K) :
    detSinr K M pD A Hhat Htilde k =
      pD k * ‖star (fun r ↦ A r k) ⬝ᵥ (fun r ↦ Hhat r k)‖ ^ 2 /
        ((∑ i ∈ Finset.univ.erase k,
            pD i * ‖star (fun r ↦ A r k) ⬝ᵥ (fun r ↦ Hhat r i)‖ ^ 2) +
          (∑ i : Fin K, pD i * ‖star (fun r ↦ A r k) ⬝ᵥ (fun r ↦ Htilde r i)‖ ^ 2) +
          ‖WithLp.toLp 2 (fun r ↦ A r k)‖ ^ 2) := by rfl

/-- MRC instantaneous SINR formula (`eq. (52)`). -/
theorem detSinr_mrc (K M : ℕ) (pD : Fin K → ℝ) (Hhat Htilde : Matrix (Fin M) (Fin K) ℂ)
    (k : Fin K) :
    detSinr K M pD (mrcDetector Hhat) Hhat Htilde k =
      pD k * ‖WithLp.toLp 2 (fun r ↦ Hhat r k)‖ ^ 4 /
        ((∑ i ∈ Finset.univ.erase k,
            pD i * ‖star (fun r ↦ Hhat r k) ⬝ᵥ (fun r ↦ Hhat r i)‖ ^ 2) +
          (∑ i : Fin K,
            pD i * ‖star (fun r ↦ Hhat r k) ⬝ᵥ (fun r ↦ Htilde r i)‖ ^ 2) +
          ‖WithLp.toLp 2 (fun r ↦ Hhat r k)‖ ^ 2) := by
  have hdot : star (fun r ↦ Hhat r k) ⬝ᵥ (fun r ↦ Hhat r k) =
      ((‖WithLp.toLp 2 (fun r ↦ Hhat r k)‖ ^ 2 : ℝ) : ℂ) :=
    Complex.ext (norm_sq_toLp_two_eq_re_dotProduct (fun r ↦ Hhat r k)).symm (by
      simp only [dotProduct, Complex.im_sum, Complex.ofReal_im]
      exact Finset.sum_eq_zero fun r _ ↦ by simp [Complex.mul_im]; ring)
  rw [detSinr_def]; simp only [mrcDetector_apply]
  rw [hdot, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; ring_nf

/-- ZF instantaneous SINR formula (`eq. (57)`), when `(Hhatᴴ * Hhat).det` is a unit. -/
theorem detSinr_zf (K M : ℕ) (pD : Fin K → ℝ) {Hhat : Matrix (Fin M) (Fin K) ℂ}
    (hdet : IsUnit (Hhatᴴ * Hhat).det) (Htilde : Matrix (Fin M) (Fin K) ℂ) (k : Fin K) :
    detSinr K M pD (zfDetector Hhat) Hhat Htilde k =
      pD k /
        ((∑ i : Fin K,
            pD i * ‖star (fun r ↦ zfDetector Hhat r k) ⬝ᵥ (fun r ↦ Htilde r i)‖ ^ 2) +
          ‖WithLp.toLp 2 (fun r ↦ zfDetector Hhat r k)‖ ^ 2) := by
  rw [detSinr_def, zfDetector_dotProduct_col hdet k k]
  simp only [↓reduceIte, norm_one, one_pow, mul_one]
  rw [Finset.sum_eq_zero fun i hi ↦ by
    rw [zfDetector_dotProduct_col hdet k i]; simp [(Finset.ne_of_mem_erase hi).symm], zero_add]

/-- ZF instantaneous SINR expressed directly via `((Hhatᴴ * Hhat)⁻¹ k k).re`. -/
theorem detSinr_zf_eq_inv (K M : ℕ) (pD : Fin K → ℝ) {Hhat : Matrix (Fin M) (Fin K) ℂ}
    (hdet : IsUnit (Hhatᴴ * Hhat).det) (Htilde : Matrix (Fin M) (Fin K) ℂ) (k : Fin K) :
    detSinr K M pD (zfDetector Hhat) Hhat Htilde k =
      pD k /
        ((∑ i : Fin K,
            pD i * ‖star (fun r ↦ zfDetector Hhat r k) ⬝ᵥ (fun r ↦ Htilde r i)‖ ^ 2) +
          ((Hhatᴴ * Hhat)⁻¹ k k).re) := by
  rw [detSinr_zf K M pD hdet Htilde k, norm_sq_zfDetector_col hdet k]

/-- Canonical product probability measure for independent payload symbols
$\mathbf{s} \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_K)$ and receiver data noise
$\mathbf{n} \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_M)$. -/
def dataNoiseMeasure (K M : ℕ) : Measure ((Fin K → ℂ) × (Fin M → ℂ)) :=
  (properComplexGaussianMeasure (0 : Fin K → ℂ) 1).prod
    (properComplexGaussianMeasure (0 : Fin M → ℂ) 1)

/-- Definitional unfolding of `dataNoiseMeasure`. -/
theorem dataNoiseMeasure_def (K M : ℕ) :
    dataNoiseMeasure K M =
      (properComplexGaussianMeasure (0 : Fin K → ℂ) 1).prod
        (properComplexGaussianMeasure (0 : Fin M → ℂ) 1) := by rfl

/-- `dataNoiseMeasure K M` is a probability measure. -/
instance isProbabilityMeasure_dataNoiseMeasure (K M : ℕ) :
    IsProbabilityMeasure (dataNoiseMeasure K M) := by
  rw [dataNoiseMeasure_def]; infer_instance

private lemma integral_norm_sq_dotProduct_properComplexGaussianMeasure
    {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → ℂ) :
    ∫ z : ι → ℂ, ‖c ⬝ᵥ z‖ ^ 2 ∂properComplexGaussianMeasure (0 : ι → ℂ) 1 =
      ∑ i : ι, ‖c i‖ ^ 2 := by
  let L : Matrix (Fin 1) ι ℂ := Matrix.of fun _ i ↦ c i
  have hL_meas : Measurable (fun z : ι → ℂ ↦ L *ᵥ z + 0) :=
    Measurable.of_eval fun _ ↦ (Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_const.mul (measurable_pi_apply i)).add_const 0
  have hpos : (L * Lᴴ).PosSemidef := by simpa using Matrix.posSemidef_conjTranspose_mul_self Lᴴ
  have hmap : (properComplexGaussianMeasure (0 : ι → ℂ) 1).map (fun z ↦ L *ᵥ z + 0) =
      properComplexGaussianMeasure (0 : Fin 1 → ℂ) (L * Lᴴ) := by
    simpa only [Matrix.mulVec_zero, add_zero, Matrix.mul_one] using
      map_affine_properComplexGaussianMeasure (0 : ι → ℂ) Matrix.PosDef.one.posSemidef L 0
  have hint : Integrable (fun w : Fin 1 → ℂ ↦ ‖w 0 - (0 : Fin 1 → ℂ) 0‖ ^ 2)
      ((properComplexGaussianMeasure (0 : ι → ℂ) 1).map (fun z ↦ L *ᵥ z + 0)) :=
    hmap ▸ integrable_norm_sq_sub_eval_properComplexGaussianMeasure 0 (L * Lᴴ) 0
  rw [show (fun z : ι → ℂ ↦ ‖c ⬝ᵥ z‖ ^ 2) = fun z ↦ ‖(L *ᵥ z + 0) 0 - (0 : Fin 1 → ℂ) 0‖ ^ 2 from
      funext fun z ↦ by simp [L, Matrix.mulVec, dotProduct],
    ← integral_map hL_meas.aemeasurable hint.aestronglyMeasurable, hmap,
    integral_norm_sq_sub_eval_properComplexGaussianMeasure 0 hpos 0]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, L, Matrix.of_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, mul_neg,
      sub_neg_eq_add, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]

private lemma integral_fst_norm_sq_dotProduct_dataNoiseMeasure {K M : ℕ} (c : Fin K → ℂ) :
    ∫ ω : (Fin K → ℂ) × (Fin M → ℂ), ‖c ⬝ᵥ ω.1‖ ^ 2 ∂dataNoiseMeasure K M =
      ∑ i : Fin K, ‖c i‖ ^ 2 := by
  have hfst : (dataNoiseMeasure K M).map Prod.fst =
      properComplexGaussianMeasure (0 : Fin K → ℂ) 1 :=
    dataNoiseMeasure_def K M ▸ measurePreserving_fst.map_eq
  rw [← integral_norm_sq_dotProduct_properComplexGaussianMeasure c, ← hfst,
    integral_map measurable_fst.aemeasurable (by fun_prop)]

private lemma integral_snd_norm_sq_dotProduct_dataNoiseMeasure {K M : ℕ} (c : Fin M → ℂ) :
    ∫ ω : (Fin K → ℂ) × (Fin M → ℂ), ‖c ⬝ᵥ ω.2‖ ^ 2 ∂dataNoiseMeasure K M =
      ∑ r : Fin M, ‖c r‖ ^ 2 := by
  have hsnd : (dataNoiseMeasure K M).map Prod.snd =
      properComplexGaussianMeasure (0 : Fin M → ℂ) 1 :=
    dataNoiseMeasure_def K M ▸ measurePreserving_snd.map_eq
  rw [← integral_norm_sq_dotProduct_properComplexGaussianMeasure c, ← hsnd,
    integral_map measurable_snd.aemeasurable (by fun_prop)]

private lemma norm_sq_mul_sqrt_ofReal {p : ℝ} (hp : 0 ≤ p) (z : ℂ) :
    ‖z * (Real.sqrt p : ℂ)‖ ^ 2 = p * ‖z‖ ^ 2 := by
  simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hp]; ring

/-- Second moment (variance) of the desired signal term in `detectedSignal_apply` under
`(s, n) ~ dataNoiseMeasure K M`. -/
theorem integral_norm_sq_desiredSignal {K M : ℕ} (pD : Fin K → ℝ) (k : Fin K) (hpD : 0 ≤ pD k)
    (A Hhat : Matrix (Fin M) (Fin K) ℂ) :
    ∫ ω : (Fin K → ℂ) × (Fin M → ℂ),
        ‖(star (fun r ↦ A r k) ⬝ᵥ (fun r ↦ Hhat r k)) *
          (Real.sqrt (pD k) : ℂ) * ω.1 k‖ ^ 2 ∂dataNoiseMeasure K M =
      pD k * ‖star (fun r ↦ A r k) ⬝ᵥ (fun r ↦ Hhat r k)‖ ^ 2 := by
  let c : Fin K → ℂ := fun i ↦
    if i = k then (star (fun r ↦ A r k) ⬝ᵥ (fun r ↦ Hhat r k)) * (Real.sqrt (pD k) : ℂ) else 0
  rw [show (fun ω : (Fin K → ℂ) × (Fin M → ℂ) ↦ ‖(star (fun r ↦ A r k) ⬝ᵥ (fun r ↦ Hhat r k)) *
        (Real.sqrt (pD k) : ℂ) * ω.1 k‖ ^ 2) = fun ω ↦ ‖c ⬝ᵥ ω.1‖ ^ 2 from funext fun ω ↦ by
      simp [c, dotProduct],
    integral_fst_norm_sq_dotProduct_dataNoiseMeasure,
    Finset.sum_eq_single k (fun i _ hi ↦ by simp [c, hi]) (by simp)]
  simpa [c] using norm_sq_mul_sqrt_ofReal hpD _

/-- Second moment (variance) of the inter-user interference term in `detectedSignal_apply` under
`(s, n) ~ dataNoiseMeasure K M`. -/
theorem integral_norm_sq_interUserInterf {K M : ℕ} {pD : Fin K → ℝ} (hpD : ∀ i, 0 ≤ pD i)
    (A Hhat : Matrix (Fin M) (Fin K) ℂ) (k : Fin K) :
    ∫ ω : (Fin K → ℂ) × (Fin M → ℂ),
        ‖∑ i ∈ Finset.univ.erase k,
          (star (fun r ↦ A r k) ⬝ᵥ (fun r ↦ Hhat r i)) *
            (Real.sqrt (pD i) : ℂ) * ω.1 i‖ ^ 2 ∂dataNoiseMeasure K M =
      ∑ i ∈ Finset.univ.erase k, pD i * ‖star (fun r ↦ A r k) ⬝ᵥ (fun r ↦ Hhat r i)‖ ^ 2 := by
  let c : Fin K → ℂ := fun i ↦
    if i = k then 0 else (star (fun r ↦ A r k) ⬝ᵥ (fun r ↦ Hhat r i)) * (Real.sqrt (pD i) : ℂ)
  rw [show (fun ω : (Fin K → ℂ) × (Fin M → ℂ) ↦ ‖∑ i ∈ Finset.univ.erase k,
          (star (fun r ↦ A r k) ⬝ᵥ (fun r ↦ Hhat r i)) * (Real.sqrt (pD i) : ℂ) * ω.1 i‖ ^ 2) =
      fun ω ↦ ‖c ⬝ᵥ ω.1‖ ^ 2 from funext fun ω ↦ by
      congr 2; rw [dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
      simp only [c, ↓reduceIte, zero_mul, zero_add]
      exact Finset.sum_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi],
    integral_fst_norm_sq_dotProduct_dataNoiseMeasure,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
  simp only [c, ↓reduceIte, norm_zero, zero_pow two_ne_zero, zero_add]
  exact Finset.sum_congr rfl fun i hi ↦ by
    simpa [Finset.ne_of_mem_erase hi] using norm_sq_mul_sqrt_ofReal (hpD i) _

/-- Second moment (variance) of the channel-estimation-error interference term in
`detectedSignal_apply` under `(s, n) ~ dataNoiseMeasure K M`. -/
theorem integral_norm_sq_estErrInterf {K M : ℕ} {pD : Fin K → ℝ} (hpD : ∀ i, 0 ≤ pD i)
    (A Htilde : Matrix (Fin M) (Fin K) ℂ) (k : Fin K) :
    ∫ ω : (Fin K → ℂ) × (Fin M → ℂ),
        ‖∑ i : Fin K,
          (star (fun r ↦ A r k) ⬝ᵥ (fun r ↦ Htilde r i)) *
            (Real.sqrt (pD i) : ℂ) * ω.1 i‖ ^ 2 ∂dataNoiseMeasure K M =
      ∑ i : Fin K, pD i * ‖star (fun r ↦ A r k) ⬝ᵥ (fun r ↦ Htilde r i)‖ ^ 2 := by
  let c : Fin K → ℂ := fun i ↦
    (star (fun r ↦ A r k) ⬝ᵥ (fun r ↦ Htilde r i)) * (Real.sqrt (pD i) : ℂ)
  rw [show (fun ω : (Fin K → ℂ) × (Fin M → ℂ) ↦ ‖∑ i : Fin K, (star (fun r ↦ A r k) ⬝ᵥ
        (fun r ↦ Htilde r i)) * (Real.sqrt (pD i) : ℂ) * ω.1 i‖ ^ 2) = fun ω ↦ ‖c ⬝ᵥ ω.1‖ ^ 2
      from funext fun ω ↦ by simp [c, dotProduct],
    integral_fst_norm_sq_dotProduct_dataNoiseMeasure]
  exact Finset.sum_congr rfl fun i _ ↦ norm_sq_mul_sqrt_ofReal (hpD i) _

/-- Second moment (variance) of the processed noise term in `detectedSignal_apply` under
`(s, n) ~ dataNoiseMeasure K M`. -/
theorem integral_norm_sq_processedNoise (K M : ℕ) (A : Matrix (Fin M) (Fin K) ℂ) (k : Fin K) :
    ∫ ω : (Fin K → ℂ) × (Fin M → ℂ),
        ‖star (fun r ↦ A r k) ⬝ᵥ ω.2‖ ^ 2 ∂dataNoiseMeasure K M =
      ‖WithLp.toLp 2 (fun r ↦ A r k)‖ ^ 2 := by
  rw [integral_snd_norm_sq_dotProduct_dataNoiseMeasure, EuclideanSpace.norm_sq_eq]; simp

/-- Identification of `detSinr` (`eq. (12)`) as the ratio of the desired-signal variance to the
sum of inter-user interference, estimation-error interference, and processed-noise variances
under `(s, n) ~ dataNoiseMeasure K M`. -/
theorem detSinr_eq_ratio_variances {K M : ℕ} {pD : Fin K → ℝ} (hpD : ∀ i, 0 ≤ pD i)
    (A Hhat Htilde : Matrix (Fin M) (Fin K) ℂ) (k : Fin K) :
    detSinr K M pD A Hhat Htilde k =
      (∫ ω : (Fin K → ℂ) × (Fin M → ℂ),
          ‖(star (fun r ↦ A r k) ⬝ᵥ (fun r ↦ Hhat r k)) *
            (Real.sqrt (pD k) : ℂ) * ω.1 k‖ ^ 2 ∂dataNoiseMeasure K M) /
        ((∫ ω : (Fin K → ℂ) × (Fin M → ℂ),
            ‖∑ i ∈ Finset.univ.erase k,
              (star (fun r ↦ A r k) ⬝ᵥ (fun r ↦ Hhat r i)) *
                (Real.sqrt (pD i) : ℂ) * ω.1 i‖ ^ 2 ∂dataNoiseMeasure K M) +
          (∫ ω : (Fin K → ℂ) × (Fin M → ℂ),
            ‖∑ i : Fin K,
              (star (fun r ↦ A r k) ⬝ᵥ (fun r ↦ Htilde r i)) *
                (Real.sqrt (pD i) : ℂ) * ω.1 i‖ ^ 2 ∂dataNoiseMeasure K M) +
          (∫ ω : (Fin K → ℂ) × (Fin M → ℂ),
            ‖star (fun r ↦ A r k) ⬝ᵥ ω.2‖ ^ 2 ∂dataNoiseMeasure K M)) := by
  rw [detSinr_def, integral_norm_sq_desiredSignal pD k (hpD k) A Hhat,
    integral_norm_sq_interUserInterf hpD A Hhat k,
    integral_norm_sq_estErrInterf hpD A Htilde k,
    integral_norm_sq_processedNoise K M A k]

/-- Non-vacuity sanity witness: with `M = 4`, `K = 2`, `Q = 1`, `α = ![1, 1]`, `pP = ![1, 1]`,
`pD = ![2, 2]`, and an isometric `4 × 2` channel estimate `Hhat`, all orthogonal pilot, MMSE law
and independence, ZF biorthogonality, and SINR formulas hold jointly and non-trivially. -/
theorem witness_channelModel_fin_four_two :
    let Q : Matrix (Fin 2) (Fin 2) ℂ := 1
    let α : Fin 2 → ℝ := ![1, 1]
    let pP : Fin 2 → ℝ := ![1, 1]
    let pD : Fin 2 → ℝ := ![2, 2]
    let Hhat : Matrix (Fin 4) (Fin 2) ℂ := Matrix.of ![![1, 0], ![0, 1], ![0, 0], ![0, 0]]
    Qᴴ * Q = 1 ∧ (0 < 2) ∧ (∀ i, 0 < α i) ∧ (∀ i, 0 < pP i) ∧ (∀ i, 0 ≤ pD i) ∧
      IndepFun (mmseEstMatrix (M := 4) 2 α pP Q) (mmseErrMatrix (M := 4) 2 α pP Q)
        (channelPilotMeasure 4 2) ∧
      IsUnit (Hhatᴴ * Hhat).det ∧
      (zfDetector Hhat)ᴴ * Hhat = 1 ∧
      detSinr 2 4 pD (zfDetector Hhat) Hhat 0 0 = 2 := by
  intro Q α pP pD Hhat
  have hgram : Hhatᴴ * Hhat = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Hhat, Matrix.mul_apply, Fin.sum_univ_four]
  have hdet : IsUnit (Hhatᴴ * Hhat).det := by rw [hgram, Matrix.det_one]; exact isUnit_one
  refine ⟨by simp [Q], Nat.zero_lt_two, fun i ↦ by fin_cases i <;> simp [α],
    fun i ↦ by fin_cases i <;> simp [pP], fun i ↦ by fin_cases i <;> norm_num [pD],
    indepFun_mmseEstMatrix_mmseErrMatrix α pP (by simp [Q]) Nat.zero_lt_two
      (fun i ↦ by fin_cases i <;> norm_num [α]) (fun i ↦ by fin_cases i <;> simp [pP]),
    hdet, zfDetector_conjTranspose_mul hdet, ?_⟩
  rw [detSinr_zf_eq_inv 2 4 pD hdet 0 0, hgram]; simp [pD]

end Papers.arxiv_1912_12438

end

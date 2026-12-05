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

public import PaperLib.Probability.RandomMatrix.ComplexWishartInverse
public import Papers.arxiv_1912_12438.ChannelModel
public import Papers.arxiv_1912_12438.Defs
public import Papers.arxiv_1912_12438.ErgodicRates
public import Papers.arxiv_1912_12438.RateCalculus

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Topology.Instances.Matrix

/-!
# Zero-Forcing Ergodic Rate Lower Bound (Theorem 2) and Joint Non-Vacuity Witness

Zero-forcing (ZF) Gram-inverse moments, ZF detector–error interference expectations, Theorem 2
(ZF ergodic achievable data rate lower bound, `eqs. (19), (22), (23), (57)–(62)`), and a concrete
joint non-vacuity witness for Theorems 1 and 2 (`M = 3, K = 2, L = 100`) for
*Joint Pilot and Payload Power Allocation for Massive-MIMO-enabled URLLC IIoT Networks*
(`arXiv:1912.12438v1`).

## Main declarations

- `instSinrZf`, `instSinrZf_def`, `instSinrZf_nonneg`, `ae_instSinrZf_pos`, `ae_instSinrZf_le`.
- `ae_isUnit_det_mmseEstMatrix`, `hasLaw_conjTranspose_mul_mmseEstMatrix`,
  `integrable_inv_gram_diag_mmseEstMatrix`, `integral_inv_gram_diag_mmseEstMatrix`.
- `integrable_norm_sq_zfDetector_col`, `integral_norm_sq_zfDetector_col`,
  `integrable_norm_sq_zfDetector_dotProduct_mmseErrVec`,
  `integral_norm_sq_zfDetector_dotProduct_mmseErrVec`.
- **Theorem 2**: `integrable_inv_instSinrZf`, `integral_inv_instSinrZf`, `integrable_instRate_zf`,
  `effRateFromSinr_le_ergodicRateZf`, `effRateFromSinr_le_ergodicRateZf_of_nonneg`.
- Joint witness: `witness_ergodicRates_fin_three_two`.

## Source correspondence

`Massive_MIMO_URLLC.tex` (`arXiv:1912.12438v1`): eq. `(19)` (`:253-260`), Theorem 2
(eqs. `(22)`–`(23)`, `:279-295`), and Appendix B (eqs. `(57)`–`(62)`, `:897-927`).
-/

public section

noncomputable section

namespace Papers.arxiv_1912_12438

open Finset MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators ComplexOrder InnerProductSpace Matrix Matrix.Norms.L2Operator NNReal

/-! ### 1. Zero-Forcing Instantaneous SINR and Measurability Helpers -/

/-- Instantaneous ZF SINR for device `k` at realization `ω : ChannelPilotSpace M K`. -/
def instSinrZf (K M : ℕ) (α pP pD : Fin K → ℝ) (Q : Matrix (Fin K) (Fin K) ℂ)
    (ω : ChannelPilotSpace M K) (k : Fin K) : ℝ :=
  detSinr K M pD (zfDetector (mmseEstMatrix K α pP Q ω))
    (mmseEstMatrix K α pP Q ω) (mmseErrMatrix K α pP Q ω) k

/-- Definitional unfolding of `instSinrZf`. -/
theorem instSinrZf_def (K M : ℕ) (α pP pD : Fin K → ℝ) (Q : Matrix (Fin K) (Fin K) ℂ)
    (ω : ChannelPilotSpace M K) (k : Fin K) :
    instSinrZf K M α pP pD Q ω k =
      detSinr K M pD (zfDetector (mmseEstMatrix K α pP Q ω))
        (mmseEstMatrix K α pP Q ω) (mmseErrMatrix K α pP Q ω) k := by rfl

/-- Pointwise nonnegativity of `instSinrZf` when `∀ i, 0 ≤ pD i`. -/
theorem instSinrZf_nonneg {K M : ℕ} (α pP : Fin K → ℝ) {pD : Fin K → ℝ} (hpD : ∀ i, 0 ≤ pD i)
    (Q : Matrix (Fin K) (Fin K) ℂ) (ω : ChannelPilotSpace M K) (k : Fin K) :
    0 ≤ instSinrZf K M α pP pD Q ω k := by
  rw [instSinrZf_def, detSinr_def]
  exact div_nonneg (mul_nonneg (hpD k) (sq_nonneg _))
    (add_nonneg (add_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hpD i) (sq_nonneg _))
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hpD i) (sq_nonneg _))) (sq_nonneg _))

private lemma measurable_conjTranspose_mul_mat {M K : ℕ} :
    Measurable (fun A : Matrix (Fin M) (Fin K) ℂ ↦ Aᴴ * A) :=
  Measurable.of_eval_matrix _ fun _ _ ↦ by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact Finset.measurable_sum Finset.univ fun _ _ ↦
      (continuous_star.measurable.comp Matrix.measurable_apply).mul Matrix.measurable_apply

private lemma measurable_matrix_inv_mat {K : ℕ} :
    Measurable (fun W : Matrix (Fin K) (Fin K) ℂ ↦ W⁻¹) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv']
  exact continuous_id.matrix_det.measurable.inv.smul continuous_id.matrix_adjugate.measurable

private lemma measurable_zfDetector_mat {M K : ℕ} :
    Measurable (zfDetector (M := M) (K := K)) := by
  simp only [funext zfDetector_def]
  refine Measurable.of_eval_matrix _ fun r c ↦ ?_
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum Finset.univ fun j _ ↦
    Matrix.measurable_apply.mul
      ((Matrix.measurable_apply.comp measurable_matrix_inv_mat).comp
        measurable_conjTranspose_mul_mat)

private lemma measurable_detSinr_zf {K M : ℕ} (pD : Fin K → ℝ) (k : Fin K) :
    Measurable fun p : Matrix (Fin M) (Fin K) ℂ × Matrix (Fin M) (Fin K) ℂ ↦
      detSinr K M pD (zfDetector p.1) p.1 p.2 k := by
  have h1 (r i) : Measurable fun p : Matrix (Fin M) (Fin K) ℂ × Matrix (Fin M) (Fin K) ℂ ↦
      p.1 r i := Matrix.measurable_apply.comp measurable_fst
  have h2 (r i) : Measurable fun p : Matrix (Fin M) (Fin K) ℂ × Matrix (Fin M) (Fin K) ℂ ↦
      p.2 r i := Matrix.measurable_apply.comp measurable_snd
  have hz (r) : Measurable fun p : Matrix (Fin M) (Fin K) ℂ × Matrix (Fin M) (Fin K) ℂ ↦
      zfDetector p.1 r k :=
    (Matrix.measurable_apply.comp measurable_zfDetector_mat).comp measurable_fst
  have hnorm2 : Measurable fun p : Matrix (Fin M) (Fin K) ℂ × Matrix (Fin M) (Fin K) ℂ ↦
      ‖WithLp.toLp 2 (fun r ↦ zfDetector p.1 r k)‖ ^ 2 := by
    rw [show (fun p : Matrix (Fin M) (Fin K) ℂ × Matrix (Fin M) (Fin K) ℂ ↦
        ‖WithLp.toLp 2 (fun r ↦ zfDetector p.1 r k)‖ ^ 2) = fun p ↦ ∑ r : Fin M,
          ‖zfDetector p.1 r k‖ ^ 2 from funext fun p ↦ EuclideanSpace.norm_sq_eq _]
    exact Finset.measurable_sum Finset.univ fun r _ ↦ (hz r).norm.pow_const 2
  have hdot1 (i) : Measurable fun p : Matrix (Fin M) (Fin K) ℂ × Matrix (Fin M) (Fin K) ℂ ↦
      ‖star (fun r ↦ zfDetector p.1 r k) ⬝ᵥ (fun r ↦ p.1 r i)‖ ^ 2 :=
    (Finset.measurable_sum Finset.univ fun r _ ↦
      (continuous_star.measurable.comp (hz r)).mul (h1 r i)).norm.pow_const 2
  have hdot2 (i) : Measurable fun p : Matrix (Fin M) (Fin K) ℂ × Matrix (Fin M) (Fin K) ℂ ↦
      ‖star (fun r ↦ zfDetector p.1 r k) ⬝ᵥ (fun r ↦ p.2 r i)‖ ^ 2 :=
    (Finset.measurable_sum Finset.univ fun r _ ↦
      (continuous_star.measurable.comp (hz r)).mul (h2 r i)).norm.pow_const 2
  simp_rw [detSinr_def]
  exact (measurable_const.mul (hdot1 k)).div
    (((Finset.measurable_sum _ fun i _ ↦ measurable_const.mul (hdot1 i)).add
      (Finset.measurable_sum _ fun i _ ↦ measurable_const.mul (hdot2 i))).add hnorm2)

/-! ### 2. Wishart Gram-Inverse Moments and ZF Interference Second Moments -/

private lemma posDef_diagonal_pilotEstVar {K : ℕ} (hK : 0 < K) {α pP : Fin K → ℝ}
    (hα : ∀ i, 0 < α i) (hpP : ∀ i, 0 < pP i) :
    (Matrix.diagonal fun k ↦ (pilotEstVar (α k) K (pP k) : ℂ)).PosDef := by
  refine Matrix.PosDef.diagonal fun k ↦ ?_
  exact Complex.zero_lt_real.mpr (pilotEstVar_pos (hα k) hK (hpP k))

/-- Almost surely under `channelPilotMeasure M K` (`K ≤ M`, `0 < K`, `0 < α i`, `0 < pP i`,
`Qᴴ * Q = 1`), the Gram matrix `Ĥᴴ * Ĥ` has unit determinant. -/
theorem ae_isUnit_det_mmseEstMatrix {M K : ℕ} (hKM : K ≤ M) (hK : 0 < K) {α pP : Fin K → ℝ}
    (hα : ∀ i, 0 < α i) (hpP : ∀ i, 0 < pP i) {Q : Matrix (Fin K) (Fin K) ℂ} (hQ : Qᴴ * Q = 1) :
    ∀ᵐ ω ∂channelPilotMeasure M K,
      IsUnit ((mmseEstMatrix K α pP Q ω)ᴴ * mmseEstMatrix K α pP Q ω).det := by
  let D : Matrix (Fin K) (Fin K) ℂ :=
    Matrix.diagonal fun k ↦ (Real.sqrt (pilotEstVar (α k) K (pP k)) : ℂ)
  have hD_unit : IsUnit D.det := by
    rw [Matrix.det_diagonal, isUnit_iff_ne_zero]
    refine Finset.prod_ne_zero_iff.mpr fun k _ ↦ ?_
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (pilotEstVar_pos (hα k) hK (hpP k))).ne'
  have hDh_unit : IsUnit (Dᴴ).det := by
    rw [Matrix.det_conjTranspose]
    exact hD_unit.map (starRingEnd ℂ)
  have hraw := ae_isUnit_det_conjTranspose_mul_stdComplexGaussianMatrix (M := M) hKM
  rw [← (hasLaw_whitenedEstMatrix (M := M) α pP hQ hK hα hpP).map_eq] at hraw
  have hstd :=
    ae_of_ae_map (hasLaw_whitenedEstMatrix (M := M) α pP hQ hK hα hpP).aemeasurable hraw
  filter_upwards [hstd] with ω hω
  rw [mmseEstMatrix_eq_whitenedEstMatrix_mul_diagonal hα hK hpP Q ω, Matrix.conjTranspose_mul,
    Matrix.mul_assoc, ← Matrix.mul_assoc (whitenedEstMatrix K α pP Q ω)ᴴ, Matrix.det_mul,
    Matrix.det_mul]
  change IsUnit (Dᴴ.det * (((whitenedEstMatrix K α pP Q ω)ᴴ *
      whitenedEstMatrix K α pP Q ω).det * D.det))
  exact hDh_unit.mul (hω.mul hD_unit)

/-- Under `channelPilotMeasure M K` (`0 < K`, `0 ≤ α i`, `0 < pP i`, `Qᴴ * Q = 1`), the MMSE
estimate Gram matrix `Ĥᴴ * Ĥ` has central complex Wishart law with covariance
`diagonal (fun k ↦ pilotEstVar (α k) K (pP k))`. -/
theorem hasLaw_conjTranspose_mul_mmseEstMatrix {M K : ℕ} (hK : 0 < K) {α pP : Fin K → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hpP : ∀ i, 0 < pP i) {Q : Matrix (Fin K) (Fin K) ℂ}
    (hQ : Qᴴ * Q = 1) :
    HasLaw (fun ω : ChannelPilotSpace M K ↦
        (mmseEstMatrix K α pP Q ω)ᴴ * mmseEstMatrix K α pP Q ω)
      (complexCentralWishartMeasure (Fin M)
        (Matrix.diagonal fun k ↦ (pilotEstVar (α k) K (pP k) : ℂ)))
      (channelPilotMeasure M K) :=
  (hasLaw_conjTranspose_mul_complexGaussianMatrix M K 0 _).comp
    (hasLaw_mmseEstMatrix α pP hQ hK hα hpP)

private noncomputable def matrixEntryCLM {K : ℕ} (k : Fin K) :
    Matrix (Fin K) (Fin K) ℂ →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun W ↦ W k k
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private lemma integrable_and_integral_inv_gram_diag {M K : ℕ} (hKM : K < M) (hK : 0 < K)
    {α pP : Fin K → ℝ} (hα : ∀ i, 0 < α i) (hpP : ∀ i, 0 < pP i)
    {Q : Matrix (Fin K) (Fin K) ℂ} (hQ : Qᴴ * Q = 1) (k : Fin K) :
    Integrable (fun ω ↦ (((mmseEstMatrix K α pP Q ω)ᴴ * mmseEstMatrix K α pP Q ω)⁻¹ k k).re)
        (channelPilotMeasure M K) ∧
      ∫ ω, (((mmseEstMatrix K α pP Q ω)ᴴ * mmseEstMatrix K α pP Q ω)⁻¹ k k).re
          ∂(channelPilotMeasure M K) =
        1 / (((M : ℝ) - (K : ℝ)) * pilotEstVar (α k) K (pP k)) := by
  let Sigma : Matrix (Fin K) (Fin K) ℂ :=
    Matrix.diagonal fun j ↦ (pilotEstVar (α j) K (pP j) : ℂ)
  have hSigma : Sigma.PosDef := posDef_diagonal_pilotEstVar hK hα hpP
  let ν := complexCentralWishartMeasure (Fin M) Sigma
  have hW_law := hasLaw_conjTranspose_mul_mmseEstMatrix (M := M) hK (fun i ↦ (hα i).le) hpP hQ
  have hinv_int := integrable_inv_complexCentralWishartMeasure (M := M) hKM hSigma
  have hentry_int : Integrable (fun W : Matrix (Fin K) (Fin K) ℂ ↦ W⁻¹ k k) ν :=
    (matrixEntryCLM k).integrable_comp hinv_int
  have hg_int : Integrable (fun W : Matrix (Fin K) (Fin K) ℂ ↦ (W⁻¹ k k).re) ν :=
    Complex.reCLM.integrable_comp hentry_int
  have hg_meas : Measurable (fun W : Matrix (Fin K) (Fin K) ℂ ↦ (W⁻¹ k k).re) :=
    Complex.continuous_re.measurable.comp (Matrix.measurable_apply.comp measurable_matrix_inv_mat)
  have hint : Integrable (fun ω ↦ (((mmseEstMatrix K α pP Q ω)ᴴ *
      mmseEstMatrix K α pP Q ω)⁻¹ k k).re) (channelPilotMeasure M K) := by
    change Integrable ((fun W : Matrix (Fin K) (Fin K) ℂ ↦ (W⁻¹ k k).re) ∘
      fun ω ↦ (mmseEstMatrix K α pP Q ω)ᴴ * mmseEstMatrix K α pP Q ω) (channelPilotMeasure M K)
    exact (integrable_map_measure (hW_law.map_eq.symm ▸ hg_int.aestronglyMeasurable)
      hW_law.aemeasurable).mp (hW_law.map_eq.symm ▸ hg_int)
  refine ⟨hint, ?_⟩
  have hre_int : ∫ y : Matrix (Fin K) (Fin K) ℂ, (y⁻¹ k k).re ∂ν =
      (∫ y : Matrix (Fin K) (Fin K) ℂ, y⁻¹ k k ∂ν).re := by
    simpa only [Complex.reCLM_apply] using Complex.reCLM.integral_comp_comm hentry_int
  have hmap := integral_map hW_law.aemeasurable hg_meas.aestronglyMeasurable
  rw [hW_law.map_eq] at hmap
  rw [← hmap, show complexCentralWishartMeasure (Fin M)
      (Matrix.diagonal fun k ↦ (pilotEstVar (α k) K (pP k) : ℂ)) = ν from rfl,
    hre_int, integral_inv_apply_complexCentralWishartMeasure hKM hSigma k k]
  have hSig_inv : Sigma⁻¹ k k = ((pilotEstVar (α k) K (pP k))⁻¹ : ℂ) := by
    have hmul : Sigma * Matrix.diagonal (fun j ↦ ((pilotEstVar (α j) K (pP j))⁻¹ : ℂ)) = 1 := by
      dsimp only [Sigma]
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [Complex.ofReal_ne_zero.mpr (pilotEstVar_pos (hα i) hK (hpP i)).ne']
      · simp [hij]
    rw [Matrix.inv_eq_right_inv hmul, Matrix.diagonal_apply_eq]
  rw [hSig_inv]
  have hcast : ((M : ℂ) - (K : ℂ))⁻¹ * ((pilotEstVar (α k) K (pP k))⁻¹ : ℂ) =
      (((((M : ℝ) - (K : ℝ)) * pilotEstVar (α k) K (pP k))⁻¹ : ℝ) : ℂ) := by
    push_cast
    rw [← mul_inv_rev, mul_comm, sub_mul]
  rw [hcast, Complex.ofReal_re, one_div]

/-- Integrability of `(((Ĥᴴ * Ĥ)⁻¹ k k).re)` for `K < M`. -/
theorem integrable_inv_gram_diag_mmseEstMatrix {M K : ℕ} (hKM : K < M) (hK : 0 < K)
    {α pP : Fin K → ℝ} (hα : ∀ i, 0 < α i) (hpP : ∀ i, 0 < pP i)
    {Q : Matrix (Fin K) (Fin K) ℂ} (hQ : Qᴴ * Q = 1) (k : Fin K) :
    Integrable (fun ω ↦ (((mmseEstMatrix K α pP Q ω)ᴴ * mmseEstMatrix K α pP Q ω)⁻¹ k k).re)
      (channelPilotMeasure M K) :=
  (integrable_and_integral_inv_gram_diag hKM hK hα hpP hQ k).1

/-- Closed-form expectation of `((Ĥᴴ * Ĥ)⁻¹ k k).re` for `K < M` (`eqs. (58)–(62)`):
$\mathbb{E}\{[(\widehat{\mathbf{H}}^H \widehat{\mathbf{H}})^{-1}]_{k,k}\} =
\frac{1}{(M - K)\sigma_k}$. -/
theorem integral_inv_gram_diag_mmseEstMatrix {M K : ℕ} (hKM : K < M) (hK : 0 < K)
    {α pP : Fin K → ℝ} (hα : ∀ i, 0 < α i) (hpP : ∀ i, 0 < pP i)
    {Q : Matrix (Fin K) (Fin K) ℂ} (hQ : Qᴴ * Q = 1) (k : Fin K) :
    ∫ ω, (((mmseEstMatrix K α pP Q ω)ᴴ * mmseEstMatrix K α pP Q ω)⁻¹ k k).re
        ∂(channelPilotMeasure M K) =
      1 / (((M : ℝ) - (K : ℝ)) * pilotEstVar (α k) K (pP k)) :=
  (integrable_and_integral_inv_gram_diag hKM hK hα hpP hQ k).2

private lemma ae_norm_sq_zfDetector_col_eq {M K : ℕ} (hKM : K ≤ M) (hK : 0 < K)
    {α pP : Fin K → ℝ} (hα : ∀ i, 0 < α i) (hpP : ∀ i, 0 < pP i)
    {Q : Matrix (Fin K) (Fin K) ℂ} (hQ : Qᴴ * Q = 1) (k : Fin K) :
    (fun ω ↦ ‖WithLp.toLp 2 (fun r ↦ zfDetector (mmseEstMatrix K α pP Q ω) r k)‖ ^ 2)
      =ᵐ[channelPilotMeasure M K] fun ω ↦
        (((mmseEstMatrix K α pP Q ω)ᴴ * mmseEstMatrix K α pP Q ω)⁻¹ k k).re := by
  filter_upwards [ae_isUnit_det_mmseEstMatrix hKM hK hα hpP hQ] with ω hdet
  exact norm_sq_zfDetector_col hdet k

/-- Integrability of `‖WithLp.toLp 2 (fun r ↦ zfDetector (Ĥ ω) r k)‖ ^ 2` for `K < M`. -/
theorem integrable_norm_sq_zfDetector_col {M K : ℕ} (hKM : K < M) (hK : 0 < K)
    {α pP : Fin K → ℝ} (hα : ∀ i, 0 < α i) (hpP : ∀ i, 0 < pP i)
    {Q : Matrix (Fin K) (Fin K) ℂ} (hQ : Qᴴ * Q = 1) (k : Fin K) :
    Integrable (fun ω ↦ ‖WithLp.toLp 2 (fun r ↦ zfDetector (mmseEstMatrix K α pP Q ω) r k)‖ ^ 2)
      (channelPilotMeasure M K) :=
  (integrable_inv_gram_diag_mmseEstMatrix hKM hK hα hpP hQ k).congr
    (ae_norm_sq_zfDetector_col_eq hKM.le hK hα hpP hQ k).symm

/-- Expectation of `‖a_k‖ ^ 2` for the ZF detector when `K < M`:
$\mathbb{E}\{\|\mathbf{a}_k\|^2\} = \frac{1}{(M - K)\sigma_k}$. -/
theorem integral_norm_sq_zfDetector_col {M K : ℕ} (hKM : K < M) (hK : 0 < K)
    {α pP : Fin K → ℝ} (hα : ∀ i, 0 < α i) (hpP : ∀ i, 0 < pP i)
    {Q : Matrix (Fin K) (Fin K) ℂ} (hQ : Qᴴ * Q = 1) (k : Fin K) :
    ∫ ω, ‖WithLp.toLp 2 (fun r ↦ zfDetector (mmseEstMatrix K α pP Q ω) r k)‖ ^ 2
        ∂(channelPilotMeasure M K) =
      1 / (((M : ℝ) - (K : ℝ)) * pilotEstVar (α k) K (pP k)) :=
  (integral_congr_ae (ae_norm_sq_zfDetector_col_eq hKM.le hK hα hpP hQ k)).trans
    (integral_inv_gram_diag_mmseEstMatrix hKM hK hα hpP hQ k)

private lemma indepFun_zfDetector_col_mmseErrVec {M K : ℕ} (hK : 0 < K) {α pP : Fin K → ℝ}
    (hα : ∀ i, 0 < α i) (hpP : ∀ i, 0 < pP i) {Q : Matrix (Fin K) (Fin K) ℂ}
    (hQ : Qᴴ * Q = 1) (k i : Fin K) :
    IndepFun (fun ω : ChannelPilotSpace M K ↦ fun r ↦ zfDetector (mmseEstMatrix K α pP Q ω) r k)
      (fun ω : ChannelPilotSpace M K ↦ mmseErrVec K α pP Q ω i)
      (channelPilotMeasure M K) := by
  have h1 : Measurable (fun Hhat : Matrix (Fin M) (Fin K) ℂ ↦ fun r ↦ zfDetector Hhat r k) :=
    Measurable.of_eval fun _ ↦ Matrix.measurable_apply.comp measurable_zfDetector_mat
  have h2 : Measurable (fun Htilde : Matrix (Fin M) (Fin K) ℂ ↦ fun r ↦ Htilde r i) :=
    Measurable.of_eval fun _ ↦ Matrix.measurable_apply
  rw [show (fun ω : ChannelPilotSpace M K ↦ mmseErrVec K α pP Q ω i) =
      (fun Htilde : Matrix (Fin M) (Fin K) ℂ ↦ fun r ↦ Htilde r i) ∘
        mmseErrMatrix K α pP Q from
    funext fun ω ↦ funext fun r ↦ (mmseErrMatrix_apply K α pP Q ω r i).symm]
  exact (indepFun_mmseEstMatrix_mmseErrMatrix α pP hQ hK (fun j ↦ (hα j).le) hpP).comp h1 h2

private lemma aemeasurable_zfDetector_col {M K : ℕ} (hK : 0 < K) {α pP : Fin K → ℝ}
    (hα : ∀ i, 0 < α i) (hpP : ∀ i, 0 < pP i) {Q : Matrix (Fin K) (Fin K) ℂ}
    (hQ : Qᴴ * Q = 1) (k : Fin K) :
    AEMeasurable (fun ω : ChannelPilotSpace M K ↦ fun r ↦ zfDetector (mmseEstMatrix K α pP Q ω) r k)
      (channelPilotMeasure M K) :=
  (Measurable.of_eval fun _ ↦
    Matrix.measurable_apply.comp measurable_zfDetector_mat).comp_aemeasurable
    (hasLaw_mmseEstMatrix α pP hQ hK (fun j ↦ (hα j).le) hpP).aemeasurable

/-- Integrability of `‖star a_k ⬝ᵥ h̃_i‖ ^ 2` for the ZF detector and MMSE estimation error
when `K < M`. -/
theorem integrable_norm_sq_zfDetector_dotProduct_mmseErrVec {M K : ℕ} (hKM : K < M) (hK : 0 < K)
    {α pP : Fin K → ℝ} (hα : ∀ i, 0 < α i) (hpP : ∀ i, 0 < pP i)
    {Q : Matrix (Fin K) (Fin K) ℂ} (hQ : Qᴴ * Q = 1) (k i : Fin K) :
    Integrable (fun ω ↦
        ‖star (fun r ↦ zfDetector (mmseEstMatrix K α pP Q ω) r k) ⬝ᵥ (mmseErrVec K α pP Q ω i)‖ ^ 2)
      (channelPilotMeasure M K) :=
  integrable_norm_sq_star_dotProduct_of_indepFun
    (indepFun_zfDetector_col_mmseErrVec hK hα hpP hQ k i)
    (aemeasurable_zfDetector_col hK hα hpP hQ k)
    (integrable_norm_sq_zfDetector_col hKM hK hα hpP hQ k)
    (pilotErrVar_pos (hα i) K (hpP i).le).le
    (hasLaw_mmseErrVec α pP hQ hK (fun j ↦ (hα j).le) hpP i)

/-- Closed-form ZF error-interference second moment for `K < M`:
$\mathbb{E}\{|\mathbf{a}_k^H \tilde{\mathbf{h}}_i|^2\} = \frac{\delta_i}{(M - K)\sigma_k}$. -/
theorem integral_norm_sq_zfDetector_dotProduct_mmseErrVec {M K : ℕ} (hKM : K < M) (hK : 0 < K)
    {α pP : Fin K → ℝ} (hα : ∀ i, 0 < α i) (hpP : ∀ i, 0 < pP i)
    {Q : Matrix (Fin K) (Fin K) ℂ} (hQ : Qᴴ * Q = 1) (k i : Fin K) :
    ∫ ω, ‖star (fun r ↦ zfDetector (mmseEstMatrix K α pP Q ω) r k) ⬝ᵥ
          (mmseErrVec K α pP Q ω i)‖ ^ 2 ∂(channelPilotMeasure M K) =
      pilotErrVar (α i) K (pP i) / (((M : ℝ) - (K : ℝ)) * pilotEstVar (α k) K (pP k)) := by
  rw [integral_norm_sq_star_dotProduct_of_indepFun
      (indepFun_zfDetector_col_mmseErrVec hK hα hpP hQ k i)
      (aemeasurable_zfDetector_col hK hα hpP hQ k)
      (integrable_norm_sq_zfDetector_col hKM hK hα hpP hQ k)
      (pilotErrVar_pos (hα i) K (hpP i).le).le
      (hasLaw_mmseErrVec α pP hQ hK (fun j ↦ (hα j).le) hpP i),
    integral_norm_sq_zfDetector_col hKM hK hα hpP hQ k, mul_one_div]

/-! ### 3. ZF Positivity, Upper Bound, and Theorem 2 (`eqs. (19), (22), (23)`) -/

private lemma inv_norm_sq_le_norm_sq_zfDetector_col {M K : ℕ}
    {Hhat : Matrix (Fin M) (Fin K) ℂ} (hdet : IsUnit (Hhatᴴ * Hhat).det) (k : Fin K) :
    0 < ‖WithLp.toLp 2 (fun r ↦ zfDetector Hhat r k)‖ ^ 2 ∧
      (‖WithLp.toLp 2 (fun r ↦ zfDetector Hhat r k)‖ ^ 2)⁻¹ ≤
        ‖WithLp.toLp 2 (fun r ↦ Hhat r k)‖ ^ 2 := by
  let a : EuclideanSpace ℂ (Fin M) := WithLp.toLp 2 (fun r ↦ zfDetector Hhat r k)
  let h : EuclideanSpace ℂ (Fin M) := WithLp.toLp 2 (fun r ↦ Hhat r k)
  have hinner : ⟪a, h⟫_ℂ = 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    exact (zfDetector_dotProduct_col hdet k k).trans (by simp)
  have hcs : (1 : ℝ) ≤ ‖a‖ * ‖h‖ := by
    calc (1 : ℝ) = ‖⟪a, h⟫_ℂ‖ := by rw [hinner, norm_one]
    _ ≤ ‖a‖ * ‖h‖ := norm_inner_le_norm a h
  have ha_pos : 0 < ‖a‖ := by
    by_contra ha0; push Not at ha0
    have : ‖a‖ = 0 := le_antisymm ha0 (norm_nonneg _)
    rw [this, zero_mul] at hcs; linarith
  have ha_sq : 0 < ‖a‖ ^ 2 := sq_pos_of_pos ha_pos
  have hsq : (1 : ℝ) ≤ ‖a‖ ^ 2 * ‖h‖ ^ 2 := by
    simpa only [mul_pow, one_pow] using pow_le_pow_left₀ zero_le_one hcs 2
  exact ⟨ha_sq, (inv_le_iff_one_le_mul₀ ha_sq).mpr (by linarith)⟩

/-- Almost-everywhere strict positivity of `instSinrZf` when `K ≤ M`, `0 < K`, `Qᴴ * Q = 1`,
`0 < α i`, `0 < pP i`, `0 ≤ pD i`, and `0 < pD k`. -/
theorem ae_instSinrZf_pos {K M : ℕ} (hKM : K ≤ M) (hK : 0 < K) {α pP pD : Fin K → ℝ}
    (hα : ∀ i, 0 < α i) (hpP : ∀ i, 0 < pP i) (hpD : ∀ i, 0 ≤ pD i) {k : Fin K}
    (hpkD : 0 < pD k) {Q : Matrix (Fin K) (Fin K) ℂ} (hQ : Qᴴ * Q = 1) :
    ∀ᵐ ω ∂channelPilotMeasure M K, 0 < instSinrZf K M α pP pD Q ω k := by
  filter_upwards [ae_isUnit_det_mmseEstMatrix hKM hK hα hpP hQ] with ω hdet
  rw [instSinrZf_def, detSinr_zf K M pD hdet]
  have ha_sq := (inv_norm_sq_le_norm_sq_zfDetector_col hdet k).1
  have hsum : 0 ≤ ∑ i : Fin K, pD i *
      ‖star (fun r ↦ zfDetector (mmseEstMatrix K α pP Q ω) r k) ⬝ᵥ
        (fun r ↦ mmseErrMatrix K α pP Q ω r i)‖ ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hpD i) (sq_nonneg _)
  exact div_pos hpkD (by linarith)

/-- Almost-everywhere upper bound `instSinrZf ω k ≤ pD k * ‖ĥ_k ω‖ ^ 2` when `K ≤ M`, `0 < K`,
`Qᴴ * Q = 1`, `0 < α i`, `0 < pP i`, and `0 ≤ pD i`. -/
theorem ae_instSinrZf_le {K M : ℕ} (hKM : K ≤ M) (hK : 0 < K) {α pP pD : Fin K → ℝ}
    (hα : ∀ i, 0 < α i) (hpP : ∀ i, 0 < pP i) (hpD : ∀ i, 0 ≤ pD i)
    {Q : Matrix (Fin K) (Fin K) ℂ} (hQ : Qᴴ * Q = 1) (k : Fin K) :
    ∀ᵐ ω ∂channelPilotMeasure M K,
      instSinrZf K M α pP pD Q ω k ≤ pD k * ‖WithLp.toLp 2 (mmseEstVec K α pP Q ω k)‖ ^ 2 := by
  filter_upwards [ae_isUnit_det_mmseEstMatrix hKM hK hα hpP hQ] with ω hdet
  rw [instSinrZf_def, detSinr_zf K M pD hdet]
  obtain ⟨ha_sq, hinv⟩ := inv_norm_sq_le_norm_sq_zfDetector_col hdet k
  have hsum : 0 ≤ ∑ i : Fin K, pD i *
      ‖star (fun r ↦ zfDetector (mmseEstMatrix K α pP Q ω) r k) ⬝ᵥ
        (fun r ↦ mmseErrMatrix K α pP Q ω r i)‖ ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hpD i) (sq_nonneg _)
  have h1 : pD k / ((∑ i : Fin K, pD i *
      ‖star (fun r ↦ zfDetector (mmseEstMatrix K α pP Q ω) r k) ⬝ᵥ
        (fun r ↦ mmseErrMatrix K α pP Q ω r i)‖ ^ 2) +
      ‖WithLp.toLp 2 (fun r ↦ zfDetector (mmseEstMatrix K α pP Q ω) r k)‖ ^ 2) ≤
      pD k / ‖WithLp.toLp 2 (fun r ↦ zfDetector (mmseEstMatrix K α pP Q ω) r k)‖ ^ 2 :=
    div_le_div_of_nonneg_left (hpD k) ha_sq (by linarith)
  have h2 : pD k / ‖WithLp.toLp 2 (fun r ↦ zfDetector (mmseEstMatrix K α pP Q ω) r k)‖ ^ 2 ≤
      pD k * ‖WithLp.toLp 2 (mmseEstVec K α pP Q ω k)‖ ^ 2 := by
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (hpD k)
    simpa only [mmseEstMatrix_apply] using hinv
  exact h1.trans h2

private lemma ae_inv_instSinrZf {K M : ℕ} (hKM : K ≤ M) (hK : 0 < K) {α pP pD : Fin K → ℝ}
    (hα : ∀ i, 0 < α i) (hpP : ∀ i, 0 < pP i) {Q : Matrix (Fin K) (Fin K) ℂ}
    (hQ : Qᴴ * Q = 1) (k : Fin K) :
    (fun ω ↦ (instSinrZf K M α pP pD Q ω k)⁻¹) =ᵐ[channelPilotMeasure M K] fun ω ↦
      ((∑ i : Fin K, pD i *
          ‖star (fun r ↦ zfDetector (mmseEstMatrix K α pP Q ω) r k) ⬝ᵥ
            (mmseErrVec K α pP Q ω i)‖ ^ 2) +
        (((mmseEstMatrix K α pP Q ω)ᴴ * mmseEstMatrix K α pP Q ω)⁻¹ k k).re) / pD k := by
  filter_upwards [ae_isUnit_det_mmseEstMatrix hKM hK hα hpP hQ] with ω hdet
  rw [instSinrZf_def, detSinr_zf_eq_inv K M pD hdet, inv_div]
  simp only [mmseErrMatrix_apply]

/-- Integrability of `(instSinrZf K M α pP pD Q ω k)⁻¹` for `K < M`. -/
theorem integrable_inv_instSinrZf {K M : ℕ} (hKM : K < M) (hK : 0 < K) {α pP pD : Fin K → ℝ}
    (hα : ∀ i, 0 < α i) (hpP : ∀ i, 0 < pP i) (k : Fin K) {Q : Matrix (Fin K) (Fin K) ℂ}
    (hQ : Qᴴ * Q = 1) :
    Integrable (fun ω ↦ (instSinrZf K M α pP pD Q ω k)⁻¹) (channelPilotMeasure M K) := by
  have hf (i : Fin K) : Integrable (fun ω ↦ pD i *
      ‖star (fun r ↦ zfDetector (mmseEstMatrix K α pP Q ω) r k) ⬝ᵥ
        (mmseErrVec K α pP Q ω i)‖ ^ 2) (channelPilotMeasure M K) :=
    (integrable_norm_sq_zfDetector_dotProduct_mmseErrVec hKM hK hα hpP hQ k i).const_mul (pD i)
  have hg := integrable_inv_gram_diag_mmseEstMatrix hKM hK hα hpP hQ k
  have hrhs : Integrable (fun ω ↦ ((∑ i : Fin K, pD i *
        ‖star (fun r ↦ zfDetector (mmseEstMatrix K α pP Q ω) r k) ⬝ᵥ
          (mmseErrVec K α pP Q ω i)‖ ^ 2) +
      (((mmseEstMatrix K α pP Q ω)ᴴ * mmseEstMatrix K α pP Q ω)⁻¹ k k).re) / pD k)
      (channelPilotMeasure M K) :=
    ((integrable_finsetSum Finset.univ fun i _ ↦ hf i).add hg).div_const (pD k)
  exact hrhs.congr (ae_inv_instSinrZf hKM.le hK hα hpP hQ k).symm

/-- Closed-form inverse-SINR expectation for ZF (`eq. (23)`, `(58)–(62)`):
$\mathbb{E}\{1/\gamma_k^{\mathrm{ZF}}\} = 1 / \hat{\gamma}_k^{\mathrm{ZF}}$ for `K < M`. -/
theorem integral_inv_instSinrZf {K M : ℕ} (hKM : K < M) (hK : 0 < K) {α pP pD : Fin K → ℝ}
    (hα : ∀ i, 0 < α i) (hpP : ∀ i, 0 < pP i) (k : Fin K)
    {Q : Matrix (Fin K) (Fin K) ℂ} (hQ : Qᴴ * Q = 1) :
    ∫ ω, (instSinrZf K M α pP pD Q ω k)⁻¹ ∂channelPilotMeasure M K =
      (zfEffSinr K M α pP pD k)⁻¹ := by
  have hf (i : Fin K) : Integrable (fun ω ↦ pD i *
      ‖star (fun r ↦ zfDetector (mmseEstMatrix K α pP Q ω) r k) ⬝ᵥ
        (mmseErrVec K α pP Q ω i)‖ ^ 2) (channelPilotMeasure M K) :=
    (integrable_norm_sq_zfDetector_dotProduct_mmseErrVec hKM hK hα hpP hQ k i).const_mul (pD i)
  have hg := integrable_inv_gram_diag_mmseEstMatrix hKM hK hα hpP hQ k
  have hsum : Integrable (fun ω ↦ ∑ i : Fin K, pD i *
      ‖star (fun r ↦ zfDetector (mmseEstMatrix K α pP Q ω) r k) ⬝ᵥ
        (mmseErrVec K α pP Q ω i)‖ ^ 2) (channelPilotMeasure M K) :=
    integrable_finsetSum Finset.univ fun i _ ↦ hf i
  rw [integral_congr_ae (ae_inv_instSinrZf hKM.le hK hα hpP hQ k), integral_div,
    integral_add hsum hg, integral_finsetSum _ fun i _ ↦ hf i,
    integral_inv_gram_diag_mmseEstMatrix hKM hK hα hpP hQ k]
  have hs : ∑ i : Fin K, ∫ ω, pD i *
        ‖star (fun r ↦ zfDetector (mmseEstMatrix K α pP Q ω) r k) ⬝ᵥ
          (mmseErrVec K α pP Q ω i)‖ ^ 2 ∂channelPilotMeasure M K =
      (∑ i : Fin K, pD i * pilotErrVar (α i) K (pP i)) /
        (((M : ℝ) - (K : ℝ)) * pilotEstVar (α k) K (pP k)) := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_const_mul, integral_norm_sq_zfDetector_dotProduct_mmseErrVec hKM hK hα hpP hQ k i,
      mul_div_assoc']
  rw [hs, ← add_div, div_div, zfEffSinr_def, inv_div]

/-- Integrability of the instantaneous ZF rate `ω ↦ instRate K L (ε k) (instSinrZf ω k)`
under `channelPilotMeasure M K` when `K ≤ M`. -/
theorem integrable_instRate_zf {K M L : ℕ} (hKM : K ≤ M) (hKL : K < L) (hK : 0 < K)
    {α pP pD : Fin K → ℝ} (hα : ∀ i, 0 < α i) (hpP : ∀ i, 0 < pP i) (hpD : ∀ i, 0 ≤ pD i)
    {Q : Matrix (Fin K) (Fin K) ℂ} (hQ : Qᴴ * Q = 1) (ε : Fin K → ℝ) (k : Fin K) :
    Integrable (fun ω ↦ instRate K L (ε k) (instSinrZf K M α pP pD Q ω k))
      (channelPilotMeasure M K) := by
  have hdom : Integrable (fun ω ↦ pD k * ‖WithLp.toLp 2 (mmseEstVec K α pP Q ω k)‖ ^ 2)
      (channelPilotMeasure M K) :=
    (integrable_norm_sq_toLp_of_hasLaw_properComplexGaussian
      (hasLaw_mmseEstVec α pP hQ hK (fun i ↦ (hα i).le) hpP k)).const_mul (pD k)
  have hmeas : AEMeasurable (fun ω ↦ instSinrZf K M α pP pD Q ω k)
      (channelPilotMeasure M K) := by
    rw [show (fun ω ↦ instSinrZf K M α pP pD Q ω k) =
        (fun p : Matrix (Fin M) (Fin K) ℂ × Matrix (Fin M) (Fin K) ℂ ↦
          detSinr K M pD (zfDetector p.1) p.1 p.2 k) ∘
        fun ω ↦ (mmseEstMatrix K α pP Q ω, mmseErrMatrix K α pP Q ω) from
      funext fun ω ↦ instSinrZf_def K M α pP pD Q ω k]
    exact (measurable_detSinr_zf pD k).comp_aemeasurable
      ((hasLaw_mmseEstMatrix α pP hQ hK (fun i ↦ (hα i).le) hpP).aemeasurable.prodMk
        (hasLaw_mmseErrMatrix α pP hQ hK (fun i ↦ (hα i).le) hpP).aemeasurable)
  exact integrable_instRate_of_le hKL (ε k) hmeas
    (Filter.Eventually.of_forall fun ω ↦ instSinrZf_nonneg α pP hpD Q ω k)
    (ae_instSinrZf_le hKM hK hα hpP hpD hQ k) hdom

/-- **Theorem 2** (eqs. `(19), (22), (23)`):
Under `K < M`, `0 < K < L`, orthogonal pilots `Qᴴ * Q = 1`, `0 < α i`, `0 < pP i`, `0 ≤ pD i`,
`0 < pD k`, `ε k ∈ (0, 1/2)`, and
`(zfEffSinr K M α pP pD k)⁻¹ ∈ rateCoreOmega (penaltyCoeff K L (ε k))`,
the ZF ergodic achievable data rate is lower bounded by
`effRateFromSinr K L (ε k) (zfEffSinr K M α pP pD k)`. -/
theorem effRateFromSinr_le_ergodicRateZf {K M L : ℕ} (hKM : K < M) (hK : 0 < K) (hKL : K < L)
    {α pP pD ε : Fin K → ℝ} (hα : ∀ i, 0 < α i) (hpP : ∀ i, 0 < pP i) (hpD : ∀ i, 0 ≤ pD i)
    {k : Fin K} (hpkD : 0 < pD k) (hε0 : 0 < ε k) (hεHalf : ε k < 1 / 2)
    {Q : Matrix (Fin K) (Fin K) ℂ} (hQ : Qᴴ * Q = 1)
    (h_mem : (zfEffSinr K M α pP pD k)⁻¹ ∈ rateCoreOmega (penaltyCoeff K L (ε k))) :
    effRateFromSinr K L (ε k) (zfEffSinr K M α pP pD k) ≤
      ∫ ω, instRate K L (ε k) (instSinrZf K M α pP pD Q ω k) ∂channelPilotMeasure M K :=
  ergodicRate_ge_effRateFromSinr_of_mem_omega hKL hε0 hεHalf
    (ae_instSinrZf_pos hKM.le hK hα hpP hpD hpkD hQ)
    (integrable_inv_instSinrZf hKM hK hα hpP k hQ)
    (integrable_instRate_zf hKM.le hKL hK hα hpP hpD hQ ε k)
    (integral_inv_instSinrZf hKM hK hα hpP k hQ)
    h_mem

/-- Variant of Theorem 2 taking `0 ≤ effRateFromSinr K L (ε k) (zfEffSinr K M α pP pD k)`
instead of explicit membership in `rateCoreOmega`. -/
theorem effRateFromSinr_le_ergodicRateZf_of_nonneg {K M L : ℕ} (hKM : K < M) (hK : 0 < K)
    (hKL : K < L) {α pP pD ε : Fin K → ℝ} (hα : ∀ i, 0 < α i) (hpP : ∀ i, 0 < pP i)
    (hpD : ∀ i, 0 ≤ pD i) {k : Fin K} (hpkD : 0 < pD k) (hε0 : 0 < ε k) (hεHalf : ε k < 1 / 2)
    {Q : Matrix (Fin K) (Fin K) ℂ} (hQ : Qᴴ * Q = 1)
    (h_nonneg : 0 ≤ effRateFromSinr K L (ε k) (zfEffSinr K M α pP pD k)) :
    effRateFromSinr K L (ε k) (zfEffSinr K M α pP pD k) ≤
      ∫ ω, instRate K L (ε k) (instSinrZf K M α pP pD Q ω k) ∂channelPilotMeasure M K :=
  effRateFromSinr_le_ergodicRateZf hKM hK hKL hα hpP hpD hpkD hε0 hεHalf hQ
    ((mem_rateCoreOmega_inv_iff_effRateFromSinr_nonneg hKL hε0 hεHalf
      (zfEffSinr_pos hK hKM hα (fun i ↦ (hpP i).le) hpD (hpP k) hpkD)).mpr h_nonneg)

/-! ### 4. Joint Non-Vacuity Witness (`M = 3, K = 2, L = 100`) -/

private lemma witness_effRate_nonneg {γHat : ℝ} (hγ_ge : 3 / 2 ≤ γHat) :
    0 ≤ effRateFromSinr 2 100 (1 / 100 : ℝ) γHat := by
  have hγ_pos : 0 < γHat := by linarith
  have hq5 : (5 : ℝ) ≤ Real.exp 2 := by
    linarith [Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hexp8 : (625 : ℝ) ≤ Real.exp 8 := by
    have h8 : Real.exp 8 = (Real.exp 2) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    have h2sq : (25 : ℝ) ≤ Real.exp 2 ^ 2 := by nlinarith
    rw [h8, show (4 : ℕ) = 2 * 2 by rfl, pow_mul]
    nlinarith
  have hq4 : gaussianQ 4 < 1 / 100 := by
    refine (gaussianQ_le_half_mul_exp_neg_sq_div_two (by norm_num : (0 : ℝ) ≤ 4)).trans_lt ?_
    rw [show -(4 : ℝ) ^ 2 / 2 = -8 by norm_num, Real.exp_neg]
    have hinv8 : (Real.exp 8)⁻¹ ≤ 1 / 625 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) hexp8
    linarith
  have hquant : stdNormalUpperQuantile (1 / 100 : ℝ) < 4 :=
    (stdNormalUpperQuantile_lt_iff ⟨by norm_num, by norm_num⟩).mpr hq4
  have hden_gt : (9 : ℝ) < Real.sqrt (((100 : ℕ) : ℝ) * (1 - pilotFraction 2 100)) := by
    rw [Real.lt_sqrt (by norm_num), pilotFraction_def]; norm_num
  have hpen : penaltyCoeff 2 100 (1 / 100 : ℝ) < 1 / 2 := by
    rw [penaltyCoeff_def]
    exact (div_lt_div_of_pos_right hquant (by linarith)).trans
      ((div_lt_div_of_pos_left (by norm_num) (by norm_num) hden_gt).trans (by norm_num))
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hneg := Real.add_one_le_exp (-1 / 2 : ℝ)
    have hprod : Real.exp (-1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = 1 := by
      rw [← Real.exp_add, show (-1 / 2 : ℝ) + 1 / 2 = 0 by norm_num, Real.exp_zero]
    have hp : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    nlinarith
  have hlog : 1 / 2 < Real.log (1 + γHat) := by
    have hexp_lt : Real.exp (1 / 2 : ℝ) < 1 + γHat := hexp_half.trans_lt (by linarith)
    linarith [Real.log_lt_log (Real.exp_pos _) hexp_lt, Real.log_exp (1 / 2 : ℝ)]
  have hc : 0 < (1 - pilotFraction 2 100) / Real.log 2 :=
    div_pos (one_sub_pilotFraction_pos (by norm_num)) (Real.log_pos one_lt_two)
  rw [effRateFromSinr_def, rateCoreFun_inv hγ_pos, mul_nonneg_iff_of_pos_left hc]
  have hdisp := mul_le_mul_of_nonneg_right (sqrtDispersion_lt_one hγ_pos.le).le
    (penaltyCoeff_pos (by norm_num : 2 < 100) (by norm_num : (0 : ℝ) < 1 / 100)
      (by norm_num)).le
  linarith [hdisp, show penaltyCoeff 2 100 (1 / 100) * 1 ≤ 1 / 2 by linarith]

/-- Concrete joint non-vacuity witness (`M = 3, K = 2, L = 100`): all Theorem 1 and Theorem 2
hypotheses, nonnegativity of the lower bounds, and both ergodic rate lower bounds hold jointly. -/
theorem witness_ergodicRates_fin_three_two :
    let Q : Matrix (Fin 2) (Fin 2) ℂ := 1
    let α : Fin 2 → ℝ := ![1, 1]
    let pP : Fin 2 → ℝ := ![10, 10]
    let pD : Fin 2 → ℝ := ![100, 100]
    let ε : Fin 2 → ℝ := ![1 / 100, 1 / 100]
    (∀ k : Fin 2, 0 ≤ effRateFromSinr 2 100 (ε k) (mrcEffSinr 2 3 α pP pD k) ∧
      effRateFromSinr 2 100 (ε k) (mrcEffSinr 2 3 α pP pD k) ≤
        ∫ ω, instRate 2 100 (ε k) (instSinrMrc 2 3 α pP pD Q ω k) ∂channelPilotMeasure 3 2) ∧
    (∀ k : Fin 2, 0 ≤ effRateFromSinr 2 100 (ε k) (zfEffSinr 2 3 α pP pD k) ∧
      effRateFromSinr 2 100 (ε k) (zfEffSinr 2 3 α pP pD k) ≤
        ∫ ω, instRate 2 100 (ε k) (instSinrZf 2 3 α pP pD Q ω k) ∂channelPilotMeasure 3 2) := by
  intro Q α pP pD ε
  have hQ : Qᴴ * Q = 1 := by simp [Q]
  have hα : ∀ i, 0 < α i := fun i ↦ by fin_cases i <;> norm_num [α]
  have hpP : ∀ i, 0 < pP i := fun i ↦ by fin_cases i <;> norm_num [pP]
  have hpD0 : ∀ i, 0 ≤ pD i := fun i ↦ by fin_cases i <;> norm_num [pD]
  have herase0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have herase1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  have hmrc_ge (k : Fin 2) : 3 / 2 ≤ mrcEffSinr 2 3 α pP pD k := by
    fin_cases k
    · norm_num [mrcEffSinr_def, pilotEstVar_def, pilotErrVar_def, herase0,
        Finset.sum_singleton, Fin.sum_univ_two, α, pP, pD]
    · norm_num [mrcEffSinr_def, pilotEstVar_def, pilotErrVar_def, herase1,
        Finset.sum_singleton, Fin.sum_univ_two, α, pP, pD]
  have hzf_ge (k : Fin 2) : 3 / 2 ≤ zfEffSinr 2 3 α pP pD k := by
    fin_cases k <;> norm_num [zfEffSinr_def, pilotEstVar_def, pilotErrVar_def,
      Fin.sum_univ_two, α, pP, pD]
  have he_eq (k : Fin 2) : ε k = (1 / 100 : ℝ) := by fin_cases k <;> norm_num [ε]
  have hmrc_nn (k : Fin 2) : 0 ≤ effRateFromSinr 2 100 (ε k) (mrcEffSinr 2 3 α pP pD k) := by
    rw [he_eq k]; exact witness_effRate_nonneg (hmrc_ge k)
  have hzf_nn (k : Fin 2) : 0 ≤ effRateFromSinr 2 100 (ε k) (zfEffSinr 2 3 α pP pD k) := by
    rw [he_eq k]; exact witness_effRate_nonneg (hzf_ge k)
  refine ⟨fun k ↦ ⟨hmrc_nn k, effRateFromSinr_le_ergodicRateMrc_of_nonneg (by norm_num)
    (by norm_num) (by norm_num) hα hpP hpD0 (by fin_cases k <;> norm_num [pD])
    (by rw [he_eq k]; norm_num) (by rw [he_eq k]; norm_num) hQ (hmrc_nn k)⟩,
    fun k ↦ ⟨hzf_nn k, effRateFromSinr_le_ergodicRateZf_of_nonneg (by norm_num)
    (by norm_num) (by norm_num) hα hpP hpD0 (by fin_cases k <;> norm_num [pD])
    (by rw [he_eq k]; norm_num) (by rw [he_eq k]; norm_num) hQ (hzf_nn k)⟩⟩

end Papers.arxiv_1912_12438

end

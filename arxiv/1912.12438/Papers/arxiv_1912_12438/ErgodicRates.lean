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
public import PaperLib.Probability.RandomMatrix.ComplexWishartInverse
public import Papers.arxiv_1912_12438.ChannelModel
public import Papers.arxiv_1912_12438.Defs
public import Papers.arxiv_1912_12438.RateCalculus

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# General Ergodic Rate Lower Bound and MRC Ergodic Rate (Theorem 1)

General finite-blocklength ergodic rate lower bound (`eq. (19)`), MMSE channel estimate inverse
norm-squared moments (`eq. (56)`), independent bilinear Gaussian second-moment identities, and
Theorem 1 (MRC ergodic achievable data rate lower bound, `eqs. (19)–(21)`, `(52)–(56)`) for
*Joint Pilot and Payload Power Allocation for Massive-MIMO-enabled URLLC IIoT Networks*
(`arXiv:1912.12438v1`).

## Main declarations

- Rate LB & integrability: `mem_rateCoreOmega_inv_iff_effRateFromSinr_nonneg`,
  `ergodicRate_ge_effRateFromSinr_of_mem_omega`, `integrable_instRate_of_le`.
- MMSE estimate norm moments: `integrable_norm_sq_toLp_of_hasLaw_properComplexGaussian`,
  `ae_norm_sq_mmseEstVec_pos`, `ae_ne_zero_mmseEstVec`, `integrable_inv_norm_sq_mmseEstVec`,
  `integral_inv_norm_sq_mmseEstVec`.
- Bilinear Gaussian moments: `integrable_norm_sq_star_dotProduct_of_indepFun`,
  `integral_norm_sq_star_dotProduct_of_indepFun`,
  `integrable_norm_sq_star_dotProduct_div_norm_pow_four`,
  `integral_norm_sq_star_dotProduct_div_norm_pow_four`.
- MRC SINR & Theorem 1: `instSinrMrc`, `mrcInterfEstProj`, `mrcInterfErrProj`, `inv_detSinr_mrc_eq`,
  `integrable_inv_instSinrMrc`, `integral_inv_instSinrMrc`, `integrable_instRate_mrc`,
  `effRateFromSinr_le_ergodicRateMrc`, `effRateFromSinr_le_ergodicRateMrc_of_nonneg`.

## Source correspondence

`Massive_MIMO_URLLC.tex` (`arXiv:1912.12438v1`): eq. `(19)` (`:253-260`), Theorem 1
(eqs. `(20)`–`(21)`, `:263-276`), and Appendix A (eqs. `(52)`–`(56)`, `:859-896`).
-/

public section

noncomputable section

namespace Papers.arxiv_1912_12438

open Finset MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators ComplexOrder Matrix NNReal

/-! ### 1. General Ergodic Rate Lower Bound and Rate Integrability -/

/-- For `K < L`, `ε ∈ (0, 1/2)`, and `0 < γHat`, `γHat⁻¹ ∈ rateCoreOmega (penaltyCoeff K L ε)`
if and only if `0 ≤ effRateFromSinr K L ε γHat`. -/
theorem mem_rateCoreOmega_inv_iff_effRateFromSinr_nonneg {K L : ℕ} (hKL : K < L) {ε γHat : ℝ}
    (hε0 : 0 < ε) (hεHalf : ε < 1 / 2) (hγHat : 0 < γHat) :
    γHat⁻¹ ∈ rateCoreOmega (penaltyCoeff K L ε) ↔ 0 ≤ effRateFromSinr K L ε γHat := by
  have hc : 0 < (1 - pilotFraction K L) / Real.log 2 :=
    div_pos (one_sub_pilotFraction_pos hKL) (Real.log_pos one_lt_two)
  rw [mem_rateCoreOmega_iff_nonneg (penaltyCoeff_pos hKL hε0 hεHalf) (inv_pos.mpr hγHat),
    effRateFromSinr_def, mul_nonneg_iff_of_pos_left hc]

/-- General finite-blocklength ergodic rate lower bound (`eq. (19)`): whenever `0 < γ ω` a.e.,
`γ⁻¹` and `instRate K L ε ∘ γ` are integrable, `∫ ω, (γ ω)⁻¹ ∂μ = γHat⁻¹`, and
`γHat⁻¹ ∈ rateCoreOmega (penaltyCoeff K L ε)`, we have
`effRateFromSinr K L ε γHat ≤ ∫ ω, instRate K L ε (γ ω) ∂μ`. -/
theorem ergodicRate_ge_effRateFromSinr_of_mem_omega {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {K L : ℕ} (hKL : K < L) {ε : ℝ}
    (hε0 : 0 < ε) (hεHalf : ε < 1 / 2) {γ : Ω → ℝ} (hγ_pos : ∀ᵐ ω ∂μ, 0 < γ ω)
    (h_inv_int : Integrable (fun ω ↦ (γ ω)⁻¹) μ)
    (h_rate_int : Integrable (fun ω ↦ instRate K L ε (γ ω)) μ) {γHat : ℝ}
    (h_eq : ∫ ω, (γ ω)⁻¹ ∂μ = γHat⁻¹)
    (h_mem : γHat⁻¹ ∈ rateCoreOmega (penaltyCoeff K L ε)) :
    effRateFromSinr K L ε γHat ≤ ∫ ω, instRate K L ε (γ ω) ∂μ := by
  set a := penaltyCoeff K L ε
  set c := (1 - pilotFraction K L) / Real.log 2
  have ha : 0 < a := penaltyCoeff_pos hKL hε0 hεHalf
  have hc : 0 < c := div_pos (one_sub_pilotFraction_pos hKL) (Real.log_pos one_lt_two)
  have hsub : Integrable (fun ω ↦ (γ ω)⁻¹ - γHat⁻¹) μ := h_inv_int.sub (integrable_const _)
  have hlin : Integrable (fun ω ↦ rateCoreDeriv a γHat⁻¹ * ((γ ω)⁻¹ - γHat⁻¹)) μ :=
    hsub.const_mul _
  set g : Ω → ℝ := fun ω ↦ c * (rateCoreFun a γHat⁻¹ + rateCoreDeriv a γHat⁻¹ * ((γ ω)⁻¹ - γHat⁻¹))
  have hle_ae : g ≤ᵐ[μ] fun ω ↦ instRate K L ε (γ ω) := by
    filter_upwards [hγ_pos] with ω hω
    rw [instRate_eq_mul_rateCoreFun hKL ε hω]
    exact mul_le_mul_of_nonneg_left
      (rateCoreFun_ge_tangent_of_mem_omega ha h_mem (inv_pos.mpr hω)) hc.le
  have hg_int : Integrable g μ := ((integrable_const _).add hlin).const_mul _
  have hmono := integral_mono_ae hg_int h_rate_int hle_ae
  have h1 : ∫ ω, ((γ ω)⁻¹ - γHat⁻¹) ∂μ = 0 := by
    rw [integral_sub h_inv_int (integrable_const _), h_eq, integral_const]; simp [probReal_univ]
  have h3 : ∫ ω, (rateCoreFun a γHat⁻¹ + rateCoreDeriv a γHat⁻¹ * ((γ ω)⁻¹ - γHat⁻¹)) ∂μ =
      rateCoreFun a γHat⁻¹ := by
    rw [integral_add (integrable_const _) hlin, integral_const_mul, h1, mul_zero, add_zero,
      integral_const]; simp [probReal_univ]
  rwa [show ∫ ω, g ω ∂μ = c * ∫ ω,
      (rateCoreFun a γHat⁻¹ + rateCoreDeriv a γHat⁻¹ * ((γ ω)⁻¹ - γHat⁻¹)) ∂μ from
    integral_const_mul c _, h3, ← effRateFromSinr_def] at hmono

private lemma measurable_instRate (K L : ℕ) (ε : ℝ) : Measurable (instRate K L ε) := by
  simp only [funext (instRate_def K L ε)]
  have hdisp : Measurable channelDispersion := by
    simp only [funext channelDispersion_def]
    exact measurable_const.sub (((measurable_const.add measurable_id).pow_const 2).inv)
  exact (measurable_const.mul ((measurable_const.add measurable_id).log.div_const _)).sub
    (((measurable_const.mul hdisp).div_const _).sqrt.mul measurable_const)

/-- Integrability of `ω ↦ instRate K L ε (γ ω)` whenever `0 ≤ γ ω ≤ g ω` a.e. for an
integrable dominating function `g`. -/
theorem integrable_instRate_of_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {K L : ℕ} (hKL : K < L) (ε : ℝ) {γ g : Ω → ℝ}
    (hγ_meas : AEMeasurable γ μ) (hγ_nonneg : ∀ᵐ ω ∂μ, 0 ≤ γ ω)
    (hγ_le : ∀ᵐ ω ∂μ, γ ω ≤ g ω) (hg_int : Integrable g μ) :
    Integrable (fun ω ↦ instRate K L ε (γ ω)) μ := by
  have h1b : 0 ≤ 1 - pilotFraction K L := (one_sub_pilotFraction_pos hKL).le
  have hln2 : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
  set c₁ : ℝ := (1 - pilotFraction K L) / Real.log 2
  set c₂ : ℝ := Real.sqrt ((1 - pilotFraction K L) / (L : ℝ)) *
    |ProbabilityTheory.stdNormalUpperQuantile ε / Real.log 2|
  refine Integrable.mono' ((hg_int.const_mul c₁).add (integrable_const c₂))
    ((measurable_instRate K L ε).comp_aemeasurable hγ_meas).aestronglyMeasurable ?_
  filter_upwards [hγ_nonneg, hγ_le] with ω hω0 hωg
  have hlog0 : 0 ≤ Real.log (1 + γ ω) := Real.log_nonneg (by linarith)
  have hlog_le : Real.log (1 + γ ω) ≤ γ ω := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + γ ω by linarith)]
  have hterm1_le : (1 - pilotFraction K L) * (Real.log (1 + γ ω) / Real.log 2) ≤ c₁ * g ω := by
    rw [show (1 - pilotFraction K L) * (Real.log (1 + γ ω) / Real.log 2) =
      c₁ * Real.log (1 + γ ω) by dsimp [c₁]; ring]
    exact mul_le_mul_of_nonneg_left (hlog_le.trans hωg) (div_nonneg h1b hln2)
  have hterm2_le :
      ‖Real.sqrt ((1 - pilotFraction K L) * channelDispersion (γ ω) / (L : ℝ)) *
        (ProbabilityTheory.stdNormalUpperQuantile ε / Real.log 2)‖ ≤ c₂ := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
      (mul_le_of_le_one_right h1b (channelDispersion_lt_one hω0).le) (Nat.cast_nonneg L)))
      (abs_nonneg _)
  rw [instRate_def]
  refine (norm_sub_le _ _).trans (add_le_add ?_ hterm2_le)
  rwa [Real.norm_of_nonneg (mul_nonneg h1b (div_nonneg hlog0 hln2))]

/-! ### 2. MMSE Channel Estimate Norm Moments (`eq. (56)`) -/

private lemma posSemidef_ofReal_smul_one {M : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    ((c : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosSemidef := by
  have h : ((c : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) = c • (1 : Matrix (Fin M) (Fin M) ℂ) := by
    ext i j; simp [Complex.real_smul]
  rw [h]
  exact Matrix.PosSemidef.one.smul hc

private lemma continuous_norm_sq_toLp {M : ℕ} :
    Continuous (fun v : Fin M → ℂ ↦ ‖WithLp.toLp 2 v‖ ^ 2) :=
  ((EuclideanSpace.equiv (Fin M) ℂ).symm.continuous.norm).pow 2

private lemma norm_sq_toLp_smul_ofReal {M : ℕ} (a : ℝ) (v : Fin M → ℂ) :
    ‖WithLp.toLp 2 ((a : ℂ) • v)‖ ^ 2 = a ^ 2 * ‖WithLp.toLp 2 v‖ ^ 2 := by
  rw [show (WithLp.toLp 2 ((a : ℂ) • v) : EuclideanSpace ℂ (Fin M)) =
      (a : ℂ) • WithLp.toLp 2 v from rfl,
    norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

/-- Integrability of `ω ↦ ‖WithLp.toLp 2 (X ω)‖ ^ 2` for any proper complex Gaussian vector. -/
theorem integrable_norm_sq_toLp_of_hasLaw_properComplexGaussian {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {M : ℕ} {X : Ω → Fin M → ℂ} {m : Fin M → ℂ} {C : Matrix (Fin M) (Fin M) ℂ}
    (hX : HasLaw X (properComplexGaussianMeasure m C) μ) :
    Integrable (fun ω ↦ ‖WithLp.toLp 2 (X ω)‖ ^ 2) μ := by
  have h_eq : (fun ω ↦ ‖WithLp.toLp 2 (X ω)‖ ^ 2) = fun ω ↦ ∑ r : Fin M, ‖X ω r‖ ^ 2 :=
    funext fun ω ↦ EuclideanSpace.norm_sq_eq (WithLp.toLp 2 (X ω))
  rw [h_eq]
  refine integrable_finsetSum Finset.univ fun r _ ↦ ?_
  have hsq_z : Integrable (fun z : Fin M → ℂ ↦ ‖z r‖ ^ 2)
      (properComplexGaussianMeasure m C) := by
    simpa only [← sq] using
      (memLp_apply_properComplexGaussianMeasure m C r 2 (by simp)).norm.integrable_sq
  change Integrable ((fun z : Fin M → ℂ ↦ ‖z r‖ ^ 2) ∘ X) μ
  exact (integrable_map_measure (hX.map_eq.symm ▸ hsq_z.aestronglyMeasurable) hX.aemeasurable).mp
    (hX.map_eq.symm ▸ hsq_z)

private lemma hasLaw_whitened_mmseEstVec {M K : ℕ} (hK : 0 < K) {α pP : Fin K → ℝ}
    (hα : ∀ i, 0 < α i) (hpP : ∀ i, 0 < pP i) {Q : Matrix (Fin K) (Fin K) ℂ} (hQ : Qᴴ * Q = 1)
    (k : Fin K) :
    let σ := pilotEstVar (α k) K (pP k)
    HasLaw (fun ω : ChannelPilotSpace M K ↦
        (((Real.sqrt σ)⁻¹ : ℝ) : ℂ) • mmseEstVec K α pP Q ω k)
      (properComplexGaussianMeasure (0 : Fin M → ℂ) 1) (channelPilotMeasure M K) := by
  intro σ
  have hσ : 0 < σ := pilotEstVar_pos (hα k) hK (hpP k)
  let s : ℝ := (Real.sqrt σ)⁻¹
  let L : Matrix (Fin M) (Fin M) ℂ := (s : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)
  have haff := (hasLaw_mmseEstVec (M := M) α pP hQ hK (fun i ↦ (hα i).le) hpP
    k).affine_properComplexGaussianMeasure (posSemidef_ofReal_smul_one hσ.le) L 0
  have hL_cov : L * ((σ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) * Lᴴ = 1 := by
    have hs_sq : (s : ℂ) * star (s : ℂ) * (σ : ℂ) = 1 := by
      simp only [Complex.star_def, Complex.conj_ofReal]
      norm_cast
      rw [show s * s * σ = σ / Real.sqrt σ ^ 2 by dsimp [s]; ring, Real.sq_sqrt hσ.le,
        div_self hσ.ne']
    ext i j; by_cases hij : i = j
    · subst hij
      simp only [L, Matrix.mul_smul, Matrix.mul_one, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, smul_smul, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]
      linear_combination hs_sq
    · simp [L, hij]
  rw [show (fun ω : ChannelPilotSpace M K ↦ L *ᵥ mmseEstVec K α pP Q ω k + 0) =
      fun ω ↦ (s : ℂ) • mmseEstVec K α pP Q ω k from funext fun ω ↦ by simp [L, Matrix.smul_mulVec],
    Matrix.mulVec_zero, add_zero, hL_cov] at haff
  exact haff

/-- Under `channelPilotMeasure M K` (`0 < M`, `0 < K`, `Qᴴ * Q = 1`, `0 < α i`, `0 < pP i`),
the squared Euclidean norm `‖WithLp.toLp 2 (mmseEstVec K α pP Q ω k)‖ ^ 2` is almost surely
strictly positive. -/
theorem ae_norm_sq_mmseEstVec_pos {M K : ℕ} (hM : 0 < M) (hK : 0 < K) {α pP : Fin K → ℝ}
    (hα : ∀ i, 0 < α i) (hpP : ∀ i, 0 < pP i) {Q : Matrix (Fin K) (Fin K) ℂ} (hQ : Qᴴ * Q = 1)
    (k : Fin K) :
    ∀ᵐ ω ∂channelPilotMeasure M K, 0 < ‖WithLp.toLp 2 (mmseEstVec K α pP Q ω k)‖ ^ 2 := by
  set σ := pilotEstVar (α k) K (pP k)
  have hσ : 0 < σ := pilotEstVar_pos (hα k) hK (hpP k)
  set Z : ChannelPilotSpace M K → Fin M → ℂ :=
    fun ω ↦ (((Real.sqrt σ)⁻¹ : ℝ) : ℂ) • mmseEstVec K α pP Q ω k
  have hZ := hasLaw_whitened_mmseEstVec (M := M) hK hα hpP hQ k
  have hpos_gamma : ∀ᵐ x ∂gammaMeasure (Fintype.card (Fin M) : ℝ) 1, 0 < x :=
    ae_pos_gammaMeasure _ 1
  rw [← map_re_dotProduct_self_properComplexGaussianMeasure_one (ι := Fin M)
    (by simpa using hM)] at hpos_gamma
  have hpos_norm := ae_of_ae_map
    (by fun_prop : Measurable fun z : Fin M → ℂ ↦ (star z ⬝ᵥ z).re).aemeasurable hpos_gamma
  rw [← hZ.map_eq] at hpos_norm
  filter_upwards [ae_of_ae_map hZ.aemeasurable hpos_norm] with ω hω
  rw [show ‖WithLp.toLp 2 (mmseEstVec K α pP Q ω k)‖ ^ 2 = σ * ‖WithLp.toLp 2 (Z ω)‖ ^ 2 by
    rw [show Z ω = (((Real.sqrt σ)⁻¹ : ℝ) : ℂ) • mmseEstVec K α pP Q ω k from rfl,
      norm_sq_toLp_smul_ofReal, inv_pow, Real.sq_sqrt hσ.le, mul_inv_cancel_left₀ hσ.ne']]
  exact mul_pos hσ (by rwa [norm_sq_toLp_two_eq_re_dotProduct])

/-- Under `channelPilotMeasure M K` (`0 < M`, `0 < K`, `Qᴴ * Q = 1`, `0 < α i`, `0 < pP i`),
the MMSE channel estimate vector `mmseEstVec K α pP Q ω k` is almost surely nonzero. -/
theorem ae_ne_zero_mmseEstVec {M K : ℕ} (hM : 0 < M) (hK : 0 < K) {α pP : Fin K → ℝ}
    (hα : ∀ i, 0 < α i) (hpP : ∀ i, 0 < pP i) {Q : Matrix (Fin K) (Fin K) ℂ} (hQ : Qᴴ * Q = 1)
    (k : Fin K) :
    ∀ᵐ ω ∂channelPilotMeasure M K, mmseEstVec K α pP Q ω k ≠ 0 := by
  filter_upwards [ae_norm_sq_mmseEstVec_pos hM hK hα hpP hQ k] with ω hω h0
  rw [h0] at hω; simp at hω

private lemma integrable_and_integral_inv_norm_sq_mmseEstVec {M K : ℕ} (hM : 2 ≤ M) (hK : 0 < K)
    {α pP : Fin K → ℝ} (hα : ∀ i, 0 < α i) (hpP : ∀ i, 0 < pP i)
    {Q : Matrix (Fin K) (Fin K) ℂ} (hQ : Qᴴ * Q = 1) (k : Fin K) :
    Integrable (fun ω ↦ (‖WithLp.toLp 2 (mmseEstVec K α pP Q ω k)‖ ^ 2)⁻¹)
        (channelPilotMeasure M K) ∧
      ∫ ω, (‖WithLp.toLp 2 (mmseEstVec K α pP Q ω k)‖ ^ 2)⁻¹ ∂channelPilotMeasure M K =
        1 / (((M : ℝ) - 1) * pilotEstVar (α k) K (pP k)) := by
  set σ := pilotEstVar (α k) K (pP k)
  have hσ : 0 < σ := pilotEstVar_pos (hα k) hK (hpP k)
  have hM1_lt : 1 < Fintype.card (Fin M) := by simpa using Nat.lt_of_lt_of_le one_lt_two hM
  have hM1 : (M : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  set Z : ChannelPilotSpace M K → Fin M → ℂ :=
    fun ω ↦ (((Real.sqrt σ)⁻¹ : ℝ) : ℂ) • mmseEstVec K α pP Q ω k
  have hZ := hasLaw_whitened_mmseEstVec (M := M) hK hα hpP hQ k
  have hbase := integrable_inv_re_dotProduct_self_properComplexGaussianMeasure_one hM1_lt
  have hbase_val := integral_inv_re_dotProduct_self_properComplexGaussianMeasure_one hM1_lt
  have hZ_int : Integrable (fun ω ↦ ((star (Z ω) ⬝ᵥ Z ω).re)⁻¹) (channelPilotMeasure M K) := by
    change Integrable ((fun z : Fin M → ℂ ↦ ((star z ⬝ᵥ z).re)⁻¹) ∘ Z) (channelPilotMeasure M K)
    exact (integrable_map_measure (hZ.map_eq.symm ▸ hbase.aestronglyMeasurable) hZ.aemeasurable).mp
      (hZ.map_eq.symm ▸ hbase)
  have hZ_val : ∫ ω, ((star (Z ω) ⬝ᵥ Z ω).re)⁻¹ ∂channelPilotMeasure M K = 1 / ((M : ℝ) - 1) := by
    have hmap := integral_map hZ.aemeasurable
      (by fun_prop : Measurable fun z : Fin M → ℂ ↦ ((star z ⬝ᵥ z).re)⁻¹).aestronglyMeasurable
    rw [hZ.map_eq, hbase_val] at hmap
    simpa only [Fintype.card_fin] using hmap.symm
  have hfun : (fun ω ↦ (‖WithLp.toLp 2 (mmseEstVec K α pP Q ω k)‖ ^ 2)⁻¹) =
      fun ω ↦ σ⁻¹ * ((star (Z ω) ⬝ᵥ Z ω).re)⁻¹ := funext fun ω ↦ by
    rw [show ‖WithLp.toLp 2 (mmseEstVec K α pP Q ω k)‖ ^ 2 = σ * ‖WithLp.toLp 2 (Z ω)‖ ^ 2 by
      rw [show Z ω = (((Real.sqrt σ)⁻¹ : ℝ) : ℂ) • mmseEstVec K α pP Q ω k from rfl,
        norm_sq_toLp_smul_ofReal, inv_pow, Real.sq_sqrt hσ.le, mul_inv_cancel_left₀ hσ.ne'],
      norm_sq_toLp_two_eq_re_dotProduct, mul_inv]
  refine ⟨hfun ▸ hZ_int.const_mul σ⁻¹, ?_⟩
  rw [hfun, integral_const_mul, hZ_val]
  field_simp [hM1, hσ.ne']

/-- Integrability of `(‖WithLp.toLp 2 (mmseEstVec K α pP Q ω k)‖ ^ 2)⁻¹` for `2 ≤ M`. -/
theorem integrable_inv_norm_sq_mmseEstVec {M K : ℕ} (hM : 2 ≤ M) (hK : 0 < K)
    {α pP : Fin K → ℝ} (hα : ∀ i, 0 < α i) (hpP : ∀ i, 0 < pP i)
    {Q : Matrix (Fin K) (Fin K) ℂ} (hQ : Qᴴ * Q = 1) (k : Fin K) :
    Integrable (fun ω ↦ (‖WithLp.toLp 2 (mmseEstVec K α pP Q ω k)‖ ^ 2)⁻¹)
      (channelPilotMeasure M K) :=
  (integrable_and_integral_inv_norm_sq_mmseEstVec hM hK hα hpP hQ k).1

/-- Expectation of `(‖WithLp.toLp 2 (mmseEstVec K α pP Q ω k)‖ ^ 2)⁻¹` for `2 ≤ M` (`eq. (56)`):
$\mathbb{E}\{\|\hat{\mathbf{h}}_k\|^{-2}\} = \frac{1}{(M - 1)\sigma_k}$. -/
theorem integral_inv_norm_sq_mmseEstVec {M K : ℕ} (hM : 2 ≤ M) (hK : 0 < K)
    {α pP : Fin K → ℝ} (hα : ∀ i, 0 < α i) (hpP : ∀ i, 0 < pP i)
    {Q : Matrix (Fin K) (Fin K) ℂ} (hQ : Qᴴ * Q = 1) (k : Fin K) :
    ∫ ω, (‖WithLp.toLp 2 (mmseEstVec K α pP Q ω k)‖ ^ 2)⁻¹ ∂channelPilotMeasure M K =
      1 / (((M : ℝ) - 1) * pilotEstVar (α k) K (pP k)) :=
  (integrable_and_integral_inv_norm_sq_mmseEstVec hM hK hα hpP hQ k).2

/-! ### 3. Independent Bilinear Gaussian Second-Moment Lemmas -/

private lemma integrable_and_integral_norm_sq_star_dotProduct_fixed {M : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (w : Fin M → ℂ) :
    Integrable (fun y : Fin M → ℂ ↦ ‖star w ⬝ᵥ y‖ ^ 2)
        (properComplexGaussianMeasure (0 : Fin M → ℂ) ((c : ℂ) • 1)) ∧
      ∫ y : Fin M → ℂ, ‖star w ⬝ᵥ y‖ ^ 2
          ∂(properComplexGaussianMeasure (0 : Fin M → ℂ) ((c : ℂ) • 1)) =
        c * ‖WithLp.toLp 2 w‖ ^ 2 := by
  let L : Matrix (Fin 1) (Fin M) ℂ := Matrix.of fun _ r ↦ star (w r)
  let C : Matrix (Fin M) (Fin M) ℂ := (c : ℂ) • 1
  have hC : C.PosSemidef := posSemidef_ofReal_smul_one hc
  have hL_meas : Measurable (fun y : Fin M → ℂ ↦ L *ᵥ y) := Measurable.of_eval fun _ ↦
    Finset.measurable_sum Finset.univ fun r _ ↦ measurable_const.mul (measurable_pi_apply r)
  have hcov : L * C * Lᴴ = (c : ℂ) • (L * Lᴴ) := by simp [C, Matrix.mul_smul, Matrix.smul_mul]
  have hpos : (L * C * Lᴴ).PosSemidef := by
    rw [hcov, show (c : ℂ) • (L * Lᴴ) = c • (L * Lᴴ) from by ext i j; simp [Complex.real_smul]]
    have hLL : (L * Lᴴ).PosSemidef := by simpa using Matrix.posSemidef_conjTranspose_mul_self Lᴴ
    exact hLL.smul hc
  have hmap := map_affine_properComplexGaussianMeasure (0 : Fin M → ℂ) hC L 0
  simp only [Matrix.mulVec_zero, add_zero] at hmap
  have h_eq : (fun y : Fin M → ℂ ↦ ‖star w ⬝ᵥ y‖ ^ 2) =
      fun y ↦ ‖(L *ᵥ y) 0 - (0 : Fin 1 → ℂ) 0‖ ^ 2 :=
    funext fun y ↦ by simp [L, Matrix.mulVec, dotProduct]
  have hcont : Continuous (fun z : Fin 1 → ℂ ↦ ‖z 0 - (0 : Fin 1 → ℂ) 0‖ ^ 2) := by fun_prop
  have hint_eval := integrable_norm_sq_sub_eval_properComplexGaussianMeasure 0 (L * C * Lᴴ) 0
  have hval_eval := integral_norm_sq_sub_eval_properComplexGaussianMeasure 0 hpos 0
  rw [← hmap] at hint_eval hval_eval
  have hint : Integrable (fun y : Fin M → ℂ ↦ ‖star w ⬝ᵥ y‖ ^ 2)
      (properComplexGaussianMeasure (0 : Fin M → ℂ) C) := by
    rw [h_eq]
    exact (integrable_map_measure hcont.aestronglyMeasurable hL_meas.aemeasurable).mp hint_eval
  have hval : ∫ y : Fin M → ℂ, ‖star w ⬝ᵥ y‖ ^ 2
      ∂properComplexGaussianMeasure (0 : Fin M → ℂ) C = ((L * C * Lᴴ) 0 0).re := by
    rw [h_eq, ← integral_map hL_meas.aemeasurable hcont.aestronglyMeasurable]; exact hval_eval
  have hre : ((L * C * Lᴴ) 0 0).re = c * ‖WithLp.toLp 2 w‖ ^ 2 := by
    rw [hcov, Matrix.smul_apply, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, norm_sq_toLp_two_eq_re_dotProduct]
    congr 1
    simp only [L, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, dotProduct,
      Complex.re_sum, star_star]
    exact Finset.sum_congr rfl fun r _ ↦ by simp [Complex.mul_re, mul_comm]
  exact ⟨hint, hval.trans hre⟩

private lemma integrable_and_integral_norm_sq_star_dotProduct_of_indepFun {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {M : ℕ}
    {W Y : Ω → Fin M → ℂ} (hWY : IndepFun W Y μ) (hW_meas : AEMeasurable W μ)
    (hW_int : Integrable (fun ω ↦ ‖WithLp.toLp 2 (W ω)‖ ^ 2) μ) {c : ℝ} (hc : 0 ≤ c)
    (hY_law : HasLaw Y (properComplexGaussianMeasure (0 : Fin M → ℂ) ((c : ℂ) • 1)) μ) :
    Integrable (fun ω ↦ ‖star (W ω) ⬝ᵥ (Y ω)‖ ^ 2) μ ∧
      ∫ ω, ‖star (W ω) ⬝ᵥ (Y ω)‖ ^ 2 ∂μ = c * ∫ ω, ‖WithLp.toLp 2 (W ω)‖ ^ 2 ∂μ := by
  let μW : Measure (Fin M → ℂ) := μ.map W
  let νY : Measure (Fin M → ℂ) := properComplexGaussianMeasure (0 : Fin M → ℂ) ((c : ℂ) • 1)
  have hprob : IsProbabilityMeasure μW := (Measure.isProbabilityMeasure_map_iff hW_meas).mpr ‹_›
  have hprod : μ.map (fun ω ↦ (W ω, Y ω)) = μW.prod νY := by
    have h := (indepFun_iff_map_prod_eq_prod_map_map hW_meas hY_law.aemeasurable).mp hWY
    rwa [hY_law.map_eq] at h
  let f : (Fin M → ℂ) × (Fin M → ℂ) → ℝ := fun p ↦ ‖star p.1 ⬝ᵥ p.2‖ ^ 2
  have hf_cont : Continuous f := by fun_prop
  have hW_int_map : Integrable (fun w : Fin M → ℂ ↦ ‖WithLp.toLp 2 w‖ ^ 2) μW :=
    (integrable_map_measure continuous_norm_sq_toLp.aestronglyMeasurable hW_meas).mpr hW_int
  have hW_val_map : ∫ w : Fin M → ℂ, ‖WithLp.toLp 2 w‖ ^ 2 ∂μW =
      ∫ ω, ‖WithLp.toLp 2 (W ω)‖ ^ 2 ∂μ :=
    integral_map hW_meas continuous_norm_sq_toLp.aestronglyMeasurable
  have hint_prod : Integrable f (μW.prod νY) := by
    rw [integrable_prod_iff hf_cont.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall fun w ↦
      (integrable_and_integral_norm_sq_star_dotProduct_fixed hc w).1, ?_⟩
    rw [show (fun w : Fin M → ℂ ↦ ∫ y, ‖f (w, y)‖ ∂νY) = fun w ↦ c * ‖WithLp.toLp 2 w‖ ^ 2 by
      funext w
      rw [show (fun y : Fin M → ℂ ↦ ‖f (w, y)‖) = fun y ↦ ‖star w ⬝ᵥ y‖ ^ 2 from
        funext fun y ↦ by simp [f, Real.norm_of_nonneg (sq_nonneg _)]]
      exact (integrable_and_integral_norm_sq_star_dotProduct_fixed hc w).2]
    exact hW_int_map.const_mul c
  have hval_prod : ∫ p, f p ∂(μW.prod νY) = c * ∫ ω, ‖WithLp.toLp 2 (W ω)‖ ^ 2 ∂μ := by
    rw [integral_prod f hint_prod, show (fun w : Fin M → ℂ ↦ ∫ y, f (w, y) ∂νY) =
      fun w ↦ c * ‖WithLp.toLp 2 w‖ ^ 2 from funext fun w ↦
        (integrable_and_integral_norm_sq_star_dotProduct_fixed hc w).2,
      integral_const_mul, hW_val_map]
  have hint_μ : Integrable (fun ω ↦ ‖star (W ω) ⬝ᵥ (Y ω)‖ ^ 2) μ := by
    rw [← hprod] at hint_prod
    exact (integrable_map_measure hf_cont.aestronglyMeasurable
      (hW_meas.prodMk hY_law.aemeasurable)).mp hint_prod
  have hval_μ : ∫ ω, ‖star (W ω) ⬝ᵥ (Y ω)‖ ^ 2 ∂μ = c * ∫ ω, ‖WithLp.toLp 2 (W ω)‖ ^ 2 ∂μ := by
    have hmap := integral_map (hW_meas.prodMk hY_law.aemeasurable) hf_cont.aestronglyMeasurable
    rw [hprod, hval_prod] at hmap; exact hmap.symm
  exact ⟨hint_μ, hval_μ⟩

/-- Integrability of `ω ↦ ‖star (W ω) ⬝ᵥ (Y ω)‖ ^ 2` when `W` and `Y` are independent,
`‖WithLp.toLp 2 (W ω)‖ ^ 2` is integrable, and `Y ~ CN(0, c • 1)` with `0 ≤ c`. -/
theorem integrable_norm_sq_star_dotProduct_of_indepFun {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M : ℕ} {W Y : Ω → Fin M → ℂ}
    (hWY : IndepFun W Y μ) (hW_meas : AEMeasurable W μ)
    (hW_int : Integrable (fun ω ↦ ‖WithLp.toLp 2 (W ω)‖ ^ 2) μ) {c : ℝ} (hc : 0 ≤ c)
    (hY_law : HasLaw Y (properComplexGaussianMeasure (0 : Fin M → ℂ) ((c : ℂ) • 1)) μ) :
    Integrable (fun ω ↦ ‖star (W ω) ⬝ᵥ (Y ω)‖ ^ 2) μ :=
  (integrable_and_integral_norm_sq_star_dotProduct_of_indepFun
    hWY hW_meas hW_int hc hY_law).1

/-- Expectation identity `∫ ω, ‖star (W ω) ⬝ᵥ (Y ω)‖ ^ 2 ∂μ = c * ∫ ω, ‖WithLp.toLp 2 (W ω)‖ ^ 2 ∂μ`
when `W` and `Y` are independent, `‖WithLp.toLp 2 (W ω)‖ ^ 2` is integrable, and
`Y ~ CN(0, c • 1)` with `0 ≤ c`. -/
theorem integral_norm_sq_star_dotProduct_of_indepFun {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M : ℕ} {W Y : Ω → Fin M → ℂ}
    (hWY : IndepFun W Y μ) (hW_meas : AEMeasurable W μ)
    (hW_int : Integrable (fun ω ↦ ‖WithLp.toLp 2 (W ω)‖ ^ 2) μ) {c : ℝ} (hc : 0 ≤ c)
    (hY_law : HasLaw Y (properComplexGaussianMeasure (0 : Fin M → ℂ) ((c : ℂ) • 1)) μ) :
    ∫ ω, ‖star (W ω) ⬝ᵥ (Y ω)‖ ^ 2 ∂μ = c * ∫ ω, ‖WithLp.toLp 2 (W ω)‖ ^ 2 ∂μ :=
  (integrable_and_integral_norm_sq_star_dotProduct_of_indepFun
    hWY hW_meas hW_int hc hY_law).2

private noncomputable def invNormScale {M : ℕ} (x : Fin M → ℂ) : Fin M → ℂ :=
  (((‖WithLp.toLp 2 x‖ ^ 2)⁻¹ : ℝ) : ℂ) • x

private lemma measurable_invNormScale {M : ℕ} : Measurable (invNormScale (M := M)) :=
  Measurable.of_eval fun r ↦
    (Complex.continuous_ofReal.measurable.comp (continuous_norm_sq_toLp.measurable.inv)).mul
      (measurable_pi_apply r)

private lemma norm_sq_invNormScale {M : ℕ} (x : Fin M → ℂ) :
    ‖WithLp.toLp 2 (invNormScale x)‖ ^ 2 = (‖WithLp.toLp 2 x‖ ^ 2)⁻¹ := by
  rw [invNormScale, norm_sq_toLp_smul_ofReal]
  by_cases h0 : ‖WithLp.toLp 2 x‖ ^ 2 = 0
  · simp [h0]
  · field_simp [h0]

private lemma norm_sq_star_invNormScale_dotProduct {M : ℕ} (x y : Fin M → ℂ) :
    ‖star (invNormScale x) ⬝ᵥ y‖ ^ 2 = ‖star x ⬝ᵥ y‖ ^ 2 / ‖WithLp.toLp 2 x‖ ^ 4 := by
  have hstar : star (invNormScale x) = (((‖WithLp.toLp 2 x‖ ^ 2)⁻¹ : ℝ) : ℂ) • star x := by
    ext r; simp [invNormScale]
  rw [hstar, smul_dotProduct, smul_eq_mul, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _)), inv_pow, ← pow_mul,
    show 2 * 2 = 4 by rfl, inv_mul_eq_div]

/-- Integrability of `ω ↦ ‖star (X ω) ⬝ᵥ (Y ω)‖ ^ 2 / ‖WithLp.toLp 2 (X ω)‖ ^ 4` when `X` and
`Y` are independent, `(‖WithLp.toLp 2 (X ω)‖ ^ 2)⁻¹` is integrable, and `Y ~ CN(0, c • 1)`. -/
theorem integrable_norm_sq_star_dotProduct_div_norm_pow_four {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M : ℕ} {X Y : Ω → Fin M → ℂ}
    (hXY : IndepFun X Y μ) (hX_meas : AEMeasurable X μ)
    (hX_int : Integrable (fun ω ↦ (‖WithLp.toLp 2 (X ω)‖ ^ 2)⁻¹) μ) {c : ℝ} (hc : 0 ≤ c)
    (hY_law : HasLaw Y (properComplexGaussianMeasure (0 : Fin M → ℂ) ((c : ℂ) • 1)) μ) :
    Integrable (fun ω ↦ ‖star (X ω) ⬝ᵥ (Y ω)‖ ^ 2 / ‖WithLp.toLp 2 (X ω)‖ ^ 4) μ := by
  have hW_int : Integrable (fun ω ↦ ‖WithLp.toLp 2 ((invNormScale ∘ X) ω)‖ ^ 2) μ := by
    simpa only [Function.comp_apply, norm_sq_invNormScale] using hX_int
  simpa only [Function.comp_apply, id_eq, norm_sq_star_invNormScale_dotProduct] using
    integrable_norm_sq_star_dotProduct_of_indepFun (hXY.comp measurable_invNormScale measurable_id)
      (measurable_invNormScale.comp_aemeasurable hX_meas) hW_int hc hY_law

/-- Expectation identity for `ω ↦ ‖star (X ω) ⬝ᵥ (Y ω)‖ ^ 2 / ‖WithLp.toLp 2 (X ω)‖ ^ 4`
under independent `X` and `Y ~ CN(0, c • 1)`. -/
theorem integral_norm_sq_star_dotProduct_div_norm_pow_four {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M : ℕ} {X Y : Ω → Fin M → ℂ}
    (hXY : IndepFun X Y μ) (hX_meas : AEMeasurable X μ)
    (hX_int : Integrable (fun ω ↦ (‖WithLp.toLp 2 (X ω)‖ ^ 2)⁻¹) μ) {c : ℝ} (hc : 0 ≤ c)
    (hY_law : HasLaw Y (properComplexGaussianMeasure (0 : Fin M → ℂ) ((c : ℂ) • 1)) μ) :
    ∫ ω, ‖star (X ω) ⬝ᵥ (Y ω)‖ ^ 2 / ‖WithLp.toLp 2 (X ω)‖ ^ 4 ∂μ =
      c * ∫ ω, (‖WithLp.toLp 2 (X ω)‖ ^ 2)⁻¹ ∂μ := by
  have hW_int : Integrable (fun ω ↦ ‖WithLp.toLp 2 ((invNormScale ∘ X) ω)‖ ^ 2) μ := by
    simpa only [Function.comp_apply, norm_sq_invNormScale] using hX_int
  simpa only [Function.comp_apply, id_eq, norm_sq_invNormScale,
    norm_sq_star_invNormScale_dotProduct] using
    integral_norm_sq_star_dotProduct_of_indepFun (hXY.comp measurable_invNormScale measurable_id)
      (measurable_invNormScale.comp_aemeasurable hX_meas) hW_int hc hY_law

/-! ### 4. MRC Instantaneous SINR and Theorem 1 (`eqs. (19)–(21), (52)–(56)`) -/

/-- Instantaneous MRC SINR for device `k` at realization `ω : ChannelPilotSpace M K`. -/
def instSinrMrc (K M : ℕ) (α pP pD : Fin K → ℝ) (Q : Matrix (Fin K) (Fin K) ℂ)
    (ω : ChannelPilotSpace M K) (k : Fin K) : ℝ :=
  detSinr K M pD (mrcDetector (mmseEstMatrix K α pP Q ω))
    (mmseEstMatrix K α pP Q ω) (mmseErrMatrix K α pP Q ω) k

/-- Definitional unfolding of `instSinrMrc`. -/
theorem instSinrMrc_def (K M : ℕ) (α pP pD : Fin K → ℝ) (Q : Matrix (Fin K) (Fin K) ℂ)
    (ω : ChannelPilotSpace M K) (k : Fin K) :
    instSinrMrc K M α pP pD Q ω k =
      detSinr K M pD (mrcDetector (mmseEstMatrix K α pP Q ω))
        (mmseEstMatrix K α pP Q ω) (mmseErrMatrix K α pP Q ω) k := by rfl

/-- Normalized MRC inter-user interference projection
$u_{k,i} = \hat{\mathbf{h}}_k^H \hat{\mathbf{h}}_i / \|\hat{\mathbf{h}}_k\|$. -/
def mrcInterfEstProj {M K : ℕ} (Hhat : Matrix (Fin M) (Fin K) ℂ) (k i : Fin K) : ℂ :=
  (star (fun r ↦ Hhat r k) ⬝ᵥ (fun r ↦ Hhat r i)) /
    ((‖WithLp.toLp 2 (fun r ↦ Hhat r k)‖ : ℝ) : ℂ)

/-- Definitional unfolding of `mrcInterfEstProj`. -/
theorem mrcInterfEstProj_def {M K : ℕ} (Hhat : Matrix (Fin M) (Fin K) ℂ) (k i : Fin K) :
    mrcInterfEstProj Hhat k i =
      (star (fun r ↦ Hhat r k) ⬝ᵥ (fun r ↦ Hhat r i)) /
        ((‖WithLp.toLp 2 (fun r ↦ Hhat r k)‖ : ℝ) : ℂ) := by rfl

/-- Normalized MRC channel-estimation-error projection
$v_{k,i} = \hat{\mathbf{h}}_k^H \tilde{\mathbf{h}}_i / \|\hat{\mathbf{h}}_k\|$. -/
def mrcInterfErrProj {M K : ℕ} (Hhat Htilde : Matrix (Fin M) (Fin K) ℂ) (k i : Fin K) : ℂ :=
  (star (fun r ↦ Hhat r k) ⬝ᵥ (fun r ↦ Htilde r i)) /
    ((‖WithLp.toLp 2 (fun r ↦ Hhat r k)‖ : ℝ) : ℂ)

/-- Definitional unfolding of `mrcInterfErrProj`. -/
theorem mrcInterfErrProj_def {M K : ℕ} (Hhat Htilde : Matrix (Fin M) (Fin K) ℂ) (k i : Fin K) :
    mrcInterfErrProj Hhat Htilde k i =
      (star (fun r ↦ Hhat r k) ⬝ᵥ (fun r ↦ Htilde r i)) /
        ((‖WithLp.toLp 2 (fun r ↦ Hhat r k)‖ : ℝ) : ℂ) := by rfl

/-- Inverse MRC SINR identity (`eqs. (52)–(53)`) whenever `fun r ↦ Hhat r k ≠ 0`. -/
theorem inv_detSinr_mrc_eq {K M : ℕ} (pD : Fin K → ℝ) {Hhat : Matrix (Fin M) (Fin K) ℂ}
    (Htilde : Matrix (Fin M) (Fin K) ℂ) {k : Fin K} (hk : (fun r ↦ Hhat r k) ≠ 0) :
    (detSinr K M pD (mrcDetector Hhat) Hhat Htilde k)⁻¹ =
      ((∑ i ∈ Finset.univ.erase k, pD i * ‖mrcInterfEstProj Hhat k i‖ ^ 2) +
        (∑ i : Fin K, pD i * ‖mrcInterfErrProj Hhat Htilde k i‖ ^ 2) + 1) /
        (pD k * ‖WithLp.toLp 2 (fun r ↦ Hhat r k)‖ ^ 2) := by
  have hnorm_ne : ‖WithLp.toLp 2 (fun r ↦ Hhat r k)‖ ≠ 0 := by
    intro h0; apply hk; exact congrArg WithLp.ofLp (norm_eq_zero.mp h0)
  have h_est (i : Fin K) : ‖mrcInterfEstProj Hhat k i‖ ^ 2 =
      ‖star (fun r ↦ Hhat r k) ⬝ᵥ (fun r ↦ Hhat r i)‖ ^ 2 /
        ‖WithLp.toLp 2 (fun r ↦ Hhat r k)‖ ^ 2 := by
    rw [mrcInterfEstProj_def, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _), div_pow]
  have h_err (i : Fin K) : ‖mrcInterfErrProj Hhat Htilde k i‖ ^ 2 =
      ‖star (fun r ↦ Hhat r k) ⬝ᵥ (fun r ↦ Htilde r i)‖ ^ 2 /
        ‖WithLp.toLp 2 (fun r ↦ Hhat r k)‖ ^ 2 := by
    rw [mrcInterfErrProj_def, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _), div_pow]
  rw [detSinr_mrc, inv_div]
  simp only [h_est, h_err, mul_div_assoc', ← Finset.sum_div]
  field_simp [hnorm_ne]

private def mrcInvEstTerm {K M : ℕ} (α pP pD : Fin K → ℝ) (Q : Matrix (Fin K) (Fin K) ℂ)
    (ω : ChannelPilotSpace M K) (k i : Fin K) : ℝ :=
  pD i * (‖star (mmseEstVec K α pP Q ω k) ⬝ᵥ (mmseEstVec K α pP Q ω i)‖ ^ 2 /
    ‖WithLp.toLp 2 (mmseEstVec K α pP Q ω k)‖ ^ 4)

private def mrcInvErrTerm {K M : ℕ} (α pP pD : Fin K → ℝ) (Q : Matrix (Fin K) (Fin K) ℂ)
    (ω : ChannelPilotSpace M K) (k i : Fin K) : ℝ :=
  pD i * (‖star (mmseEstVec K α pP Q ω k) ⬝ᵥ (mmseErrVec K α pP Q ω i)‖ ^ 2 /
    ‖WithLp.toLp 2 (mmseEstVec K α pP Q ω k)‖ ^ 4)

private lemma inv_instSinrMrc_eq_sum {K M : ℕ} (α pP pD : Fin K → ℝ)
    (Q : Matrix (Fin K) (Fin K) ℂ) (ω : ChannelPilotSpace M K) (k : Fin K)
    (hk : mmseEstVec K α pP Q ω k ≠ 0) :
    (instSinrMrc K M α pP pD Q ω k)⁻¹ =
      ((∑ i ∈ Finset.univ.erase k, mrcInvEstTerm α pP pD Q ω k i) +
        (∑ i : Fin K, mrcInvErrTerm α pP pD Q ω k i) +
        (‖WithLp.toLp 2 (mmseEstVec K α pP Q ω k)‖ ^ 2)⁻¹) / pD k := by
  have hk' : (fun r ↦ mmseEstMatrix K α pP Q ω r k) ≠ 0 := by simpa using hk
  rw [instSinrMrc_def, inv_detSinr_mrc_eq pD (mmseErrMatrix K α pP Q ω) hk']
  have hce (j) : (fun r ↦ mmseEstMatrix K α pP Q ω r j) = mmseEstVec K α pP Q ω j :=
    funext fun r ↦ mmseEstMatrix_apply K α pP Q ω r j
  have hcr (j) : (fun r ↦ mmseErrMatrix K α pP Q ω r j) = mmseErrVec K α pP Q ω j :=
    funext fun r ↦ mmseErrMatrix_apply K α pP Q ω r j
  have h1 (i : Fin K) :
      ‖mrcInterfEstProj (mmseEstMatrix K α pP Q ω) k i‖ ^ 2 /
        ‖WithLp.toLp 2 (mmseEstVec K α pP Q ω k)‖ ^ 2 =
      ‖star (mmseEstVec K α pP Q ω k) ⬝ᵥ (mmseEstVec K α pP Q ω i)‖ ^ 2 /
        ‖WithLp.toLp 2 (mmseEstVec K α pP Q ω k)‖ ^ 4 := by
    rw [mrcInterfEstProj_def, hce k, hce i, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _), div_pow, div_div, ← pow_add]
  have h2 (i : Fin K) :
      ‖mrcInterfErrProj (mmseEstMatrix K α pP Q ω) (mmseErrMatrix K α pP Q ω) k i‖ ^ 2 /
        ‖WithLp.toLp 2 (mmseEstVec K α pP Q ω k)‖ ^ 2 =
      ‖star (mmseEstVec K α pP Q ω k) ⬝ᵥ (mmseErrVec K α pP Q ω i)‖ ^ 2 /
        ‖WithLp.toLp 2 (mmseEstVec K α pP Q ω k)‖ ^ 4 := by
    rw [mrcInterfErrProj_def, hce k, hcr i, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _), div_pow, div_div, ← pow_add]
  rw [hce k, mul_comm (pD k), div_mul_eq_div_div]
  congr 1; rw [add_div, add_div, Finset.sum_div, Finset.sum_div, one_div]
  simp_rw [mul_div_assoc, h1, h2]; rfl

private lemma mrc_denom_terms_nonneg {K M : ℕ} {pD : Fin K → ℝ} (hpD : ∀ i, 0 ≤ pD i)
    (Hhat Htilde : Matrix (Fin M) (Fin K) ℂ) (k : Fin K) :
    0 ≤ (∑ i ∈ Finset.univ.erase k,
        pD i * ‖star (fun r ↦ Hhat r k) ⬝ᵥ (fun r ↦ Hhat r i)‖ ^ 2) +
      (∑ i : Fin K, pD i * ‖star (fun r ↦ Hhat r k) ⬝ᵥ (fun r ↦ Htilde r i)‖ ^ 2) :=
  add_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hpD i) (sq_nonneg _))
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hpD i) (sq_nonneg _))

/-- Pointwise nonnegativity of `instSinrMrc` when `∀ i, 0 ≤ pD i`. -/
theorem instSinrMrc_nonneg {K M : ℕ} (α pP : Fin K → ℝ) {pD : Fin K → ℝ}
    (hpD : ∀ i, 0 ≤ pD i) (Q : Matrix (Fin K) (Fin K) ℂ) (ω : ChannelPilotSpace M K)
    (k : Fin K) : 0 ≤ instSinrMrc K M α pP pD Q ω k := by
  rw [instSinrMrc_def, detSinr_mrc]
  exact div_nonneg (mul_nonneg (hpD k) (pow_nonneg (norm_nonneg _) 4))
    (add_nonneg (mrc_denom_terms_nonneg hpD _ _ k) (sq_nonneg _))

/-- Almost-everywhere strict positivity of `instSinrMrc` when `0 < M`, `0 < K`, `Qᴴ * Q = 1`,
`∀ i, 0 < α i`, `∀ i, 0 < pP i`, `∀ i, 0 ≤ pD i`, and `0 < pD k`. -/
theorem ae_instSinrMrc_pos {K M : ℕ} (hM : 0 < M) (hK : 0 < K) {α pP pD : Fin K → ℝ}
    (hα : ∀ i, 0 < α i) (hpP : ∀ i, 0 < pP i) (hpD : ∀ i, 0 ≤ pD i) {k : Fin K}
    (hpkD : 0 < pD k) {Q : Matrix (Fin K) (Fin K) ℂ} (hQ : Qᴴ * Q = 1) :
    ∀ᵐ ω ∂channelPilotMeasure M K, 0 < instSinrMrc K M α pP pD Q ω k := by
  filter_upwards [ae_norm_sq_mmseEstVec_pos (M := M) hM hK hα hpP hQ k] with ω hω
  rw [instSinrMrc_def, detSinr_mrc]
  have hden := mrc_denom_terms_nonneg hpD (mmseEstMatrix K α pP Q ω) (mmseErrMatrix K α pP Q ω) k
  simp only [mmseEstMatrix_apply] at hden ⊢
  have h4 : 0 < ‖WithLp.toLp 2 (mmseEstVec K α pP Q ω k)‖ ^ 4 := by
    have : (0 : ℝ) < (‖WithLp.toLp 2 (mmseEstVec K α pP Q ω k)‖ ^ 2) ^ 2 := sq_pos_of_pos hω
    simpa only [← pow_mul] using this
  exact div_pos (mul_pos hpkD h4) (by linarith)

/-- Pointwise upper bound `instSinrMrc ω k ≤ pD k * ‖ĥ_k ω‖ ^ 2` when `∀ i, 0 ≤ pD i`. -/
theorem instSinrMrc_le {K M : ℕ} (α pP : Fin K → ℝ) {pD : Fin K → ℝ} (hpD : ∀ i, 0 ≤ pD i)
    (Q : Matrix (Fin K) (Fin K) ℂ) (ω : ChannelPilotSpace M K) (k : Fin K) :
    instSinrMrc K M α pP pD Q ω k ≤ pD k * ‖WithLp.toLp 2 (mmseEstVec K α pP Q ω k)‖ ^ 2 := by
  rw [instSinrMrc_def, detSinr_mrc]
  have hden := mrc_denom_terms_nonneg hpD (mmseEstMatrix K α pP Q ω) (mmseErrMatrix K α pP Q ω) k
  simp only [mmseEstMatrix_apply] at hden ⊢
  by_cases h0 : ‖WithLp.toLp 2 (mmseEstVec K α pP Q ω k)‖ = 0
  · simp [h0]
  · have hnorm_pos : 0 < ‖WithLp.toLp 2 (mmseEstVec K α pP Q ω k)‖ ^ 2 := sq_pos_of_ne_zero h0
    refine (div_le_div_of_nonneg_left (mul_nonneg (hpD k) (by positivity)) hnorm_pos
      (by linarith)).trans_eq ?_
    field_simp [hnorm_pos.ne']

private lemma integrable_mrc_inv_summands {K M : ℕ} (hM : 2 ≤ M) (hK : 0 < K) {α pP : Fin K → ℝ}
    (pD : Fin K → ℝ) (hα : ∀ i, 0 < α i) (hpP : ∀ i, 0 < pP i) {Q : Matrix (Fin K) (Fin K) ℂ}
    (hQ : Qᴴ * Q = 1) (k : Fin K) :
    (∀ i ∈ Finset.univ.erase k,
      Integrable (fun ω ↦ mrcInvEstTerm (M := M) α pP pD Q ω k i) (channelPilotMeasure M K)) ∧
      (∀ i : Fin K,
        Integrable (fun ω ↦ mrcInvErrTerm (M := M) α pP pD Q ω k i) (channelPilotMeasure M K)) := by
  have hk_meas := (hasLaw_mmseEstVec (M := M) α pP hQ hK (fun j ↦ (hα j).le) hpP k).aemeasurable
  have hk_inv := integrable_inv_norm_sq_mmseEstVec (M := M) hM hK hα hpP hQ k
  refine ⟨fun i hi ↦ ?_, fun i ↦ ?_⟩
  · exact (integrable_norm_sq_star_dotProduct_div_norm_pow_four
      (indepFun_mmseEstVec_of_ne α pP hQ hK (fun j ↦ (hα j).le) hpP
        (Finset.ne_of_mem_erase hi).symm) hk_meas hk_inv
      (pilotEstVar_nonneg (hα i).le K (hpP i).le)
      (hasLaw_mmseEstVec α pP hQ hK (fun j ↦ (hα j).le) hpP i)).const_mul (pD i)
  · exact (integrable_norm_sq_star_dotProduct_div_norm_pow_four
      (indepFun_mmseEstVec_mmseErrVec α pP hQ hK (fun j ↦ (hα j).le) hpP k i) hk_meas hk_inv
      (pilotErrVar_pos (hα i) K (hpP i).le).le
      (hasLaw_mmseErrVec α pP hQ hK (fun j ↦ (hα j).le) hpP i)).const_mul (pD i)

private lemma ae_inv_instSinrMrc {K M : ℕ} (hM : 2 ≤ M) (hK : 0 < K) {α pP : Fin K → ℝ}
    (pD : Fin K → ℝ) (hα : ∀ i, 0 < α i) (hpP : ∀ i, 0 < pP i) {Q : Matrix (Fin K) (Fin K) ℂ}
    (hQ : Qᴴ * Q = 1) (k : Fin K) :
    (fun ω ↦ (instSinrMrc K M α pP pD Q ω k)⁻¹) =ᵐ[channelPilotMeasure M K] fun ω ↦
      ((∑ i ∈ Finset.univ.erase k, mrcInvEstTerm α pP pD Q ω k i) +
        (∑ i : Fin K, mrcInvErrTerm α pP pD Q ω k i) +
        (‖WithLp.toLp 2 (mmseEstVec K α pP Q ω k)‖ ^ 2)⁻¹) / pD k := by
  filter_upwards [ae_ne_zero_mmseEstVec (Nat.zero_lt_of_lt hM) hK hα hpP hQ k] with ω hω
  exact inv_instSinrMrc_eq_sum α pP pD Q ω k hω

/-- Integrability of `(instSinrMrc K M α pP pD Q ω k)⁻¹` for `2 ≤ M`. -/
theorem integrable_inv_instSinrMrc {K M : ℕ} (hM : 2 ≤ M) (hK : 0 < K) {α pP pD : Fin K → ℝ}
    (hα : ∀ i, 0 < α i) (hpP : ∀ i, 0 < pP i) (k : Fin K) {Q : Matrix (Fin K) (Fin K) ℂ}
    (hQ : Qᴴ * Q = 1) :
    Integrable (fun ω ↦ (instSinrMrc K M α pP pD Q ω k)⁻¹) (channelPilotMeasure M K) := by
  obtain ⟨h1f, h2f⟩ := integrable_mrc_inv_summands (M := M) hM hK pD hα hpP hQ k
  have hk_inv := integrable_inv_norm_sq_mmseEstVec (M := M) hM hK hα hpP hQ k
  have hrhs : Integrable (fun ω ↦ ((∑ i ∈ Finset.univ.erase k, mrcInvEstTerm α pP pD Q ω k i) +
      (∑ i : Fin K, mrcInvErrTerm α pP pD Q ω k i) +
      (‖WithLp.toLp 2 (mmseEstVec K α pP Q ω k)‖ ^ 2)⁻¹) / pD k) (channelPilotMeasure M K) :=
    (((integrable_finsetSum _ h1f).add (integrable_finsetSum _ fun i _ ↦ h2f i)).add
      hk_inv).div_const (pD k)
  exact hrhs.congr (ae_inv_instSinrMrc hM hK pD hα hpP hQ k).symm

/-- Closed-form inverse-SINR expectation for MRC (`eqs. (21), (54)–(56)`):
$\mathbb{E}\{1/\gamma_k^{\mathrm{MRC}}\} = 1 / \hat{\gamma}_k^{\mathrm{MRC}}$ for `2 ≤ M`. -/
theorem integral_inv_instSinrMrc {K M : ℕ} (hM : 2 ≤ M) (hK : 0 < K) {α pP pD : Fin K → ℝ}
    (hα : ∀ i, 0 < α i) (hpP : ∀ i, 0 < pP i) {k : Fin K} (hpkD : 0 < pD k)
    {Q : Matrix (Fin K) (Fin K) ℂ} (hQ : Qᴴ * Q = 1) :
    ∫ ω, (instSinrMrc K M α pP pD Q ω k)⁻¹ ∂channelPilotMeasure M K =
      (mrcEffSinr K M α pP pD k)⁻¹ := by
  have hα0 : ∀ i, 0 ≤ α i := fun i ↦ (hα i).le
  have hk_meas := (hasLaw_mmseEstVec (M := M) α pP hQ hK hα0 hpP k).aemeasurable
  have hk_inv := integrable_inv_norm_sq_mmseEstVec (M := M) hM hK hα hpP hQ k
  have hk_val := integral_inv_norm_sq_mmseEstVec (M := M) hM hK hα hpP hQ k
  obtain ⟨h1f, h2f⟩ := integrable_mrc_inv_summands (M := M) hM hK pD hα hpP hQ k
  have h1 := integrable_finsetSum (Finset.univ.erase k) h1f
  have h2 := integrable_finsetSum Finset.univ fun i _ ↦ h2f i
  have h12 : Integrable (fun ω ↦ (∑ i ∈ Finset.univ.erase k, mrcInvEstTerm α pP pD Q ω k i) +
      (∑ i : Fin K, mrcInvErrTerm α pP pD Q ω k i)) (channelPilotMeasure M K) := h1.add h2
  rw [integral_congr_ae (ae_inv_instSinrMrc hM hK pD hα hpP hQ k), integral_div,
    integral_add h12 hk_inv, integral_add h1 h2, integral_finsetSum _ h1f,
    integral_finsetSum _ fun i _ ↦ h2f i]
  have hs1 : ∑ i ∈ Finset.univ.erase k,
        ∫ ω, mrcInvEstTerm (M := M) α pP pD Q ω k i ∂channelPilotMeasure M K =
      (∑ i ∈ Finset.univ.erase k, pD i * pilotEstVar (α i) K (pP i)) /
        (((M : ℝ) - 1) * pilotEstVar (α k) K (pP k)) := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [mrcInvEstTerm, integral_const_mul]
    rw [integral_norm_sq_star_dotProduct_div_norm_pow_four
      (indepFun_mmseEstVec_of_ne α pP hQ hK hα0 hpP (Finset.ne_of_mem_erase hi).symm) hk_meas hk_inv
      (pilotEstVar_nonneg (hα0 i) K (hpP i).le) (hasLaw_mmseEstVec α pP hQ hK hα0 hpP i),
      hk_val, mul_one_div, mul_div_assoc']
  have hs2 : ∑ i : Fin K,
        ∫ ω, mrcInvErrTerm (M := M) α pP pD Q ω k i ∂channelPilotMeasure M K =
      (∑ i : Fin K, pD i * pilotErrVar (α i) K (pP i)) /
        (((M : ℝ) - 1) * pilotEstVar (α k) K (pP k)) := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [mrcInvErrTerm, integral_const_mul]
    rw [integral_norm_sq_star_dotProduct_div_norm_pow_four
      (indepFun_mmseEstVec_mmseErrVec α pP hQ hK hα0 hpP k i) hk_meas hk_inv
      (pilotErrVar_pos (hα i) K (hpP i).le).le (hasLaw_mmseErrVec α pP hQ hK hα0 hpP i),
      hk_val, mul_one_div, mul_div_assoc']
  rw [hs1, hs2, hk_val, ← add_div, ← add_div, div_div, mrcEffSinr_def, inv_div]
  have hM1 : (0 : ℝ) < (M : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  have hσ : 0 < pilotEstVar (α k) K (pP k) := pilotEstVar_pos (hα k) hK (hpP k)
  field_simp [hM1.ne', hσ.ne', hpkD.ne']

private lemma measurable_detSinr_mrc {K M : ℕ} (pD : Fin K → ℝ) (k : Fin K) :
    Measurable fun p : Matrix (Fin M) (Fin K) ℂ × Matrix (Fin M) (Fin K) ℂ ↦
      detSinr K M pD (mrcDetector p.1) p.1 p.2 k := by
  have h1 (r i) : Measurable fun p : Matrix (Fin M) (Fin K) ℂ × Matrix (Fin M) (Fin K) ℂ ↦
      p.1 r i := Matrix.measurable_apply.comp measurable_fst
  have h2 (r i) : Measurable fun p : Matrix (Fin M) (Fin K) ℂ × Matrix (Fin M) (Fin K) ℂ ↦
      p.2 r i := Matrix.measurable_apply.comp measurable_snd
  have hnorm2 : Measurable fun p : Matrix (Fin M) (Fin K) ℂ × Matrix (Fin M) (Fin K) ℂ ↦
      ‖WithLp.toLp 2 (fun r ↦ p.1 r k)‖ ^ 2 :=
    continuous_norm_sq_toLp.measurable.comp (Measurable.of_eval fun r ↦ h1 r k)
  have hdot1 (i) : Measurable fun p : Matrix (Fin M) (Fin K) ℂ × Matrix (Fin M) (Fin K) ℂ ↦
      ‖star (fun r ↦ p.1 r k) ⬝ᵥ (fun r ↦ p.1 r i)‖ ^ 2 :=
    (Finset.measurable_sum Finset.univ fun r _ ↦
      (continuous_star.measurable.comp (h1 r k)).mul (h1 r i)).norm.pow_const 2
  have hdot2 (i) : Measurable fun p : Matrix (Fin M) (Fin K) ℂ × Matrix (Fin M) (Fin K) ℂ ↦
      ‖star (fun r ↦ p.1 r k) ⬝ᵥ (fun r ↦ p.2 r i)‖ ^ 2 :=
    (Finset.measurable_sum Finset.univ fun r _ ↦
      (continuous_star.measurable.comp (h1 r k)).mul (h2 r i)).norm.pow_const 2
  simp_rw [detSinr_mrc]
  have hnorm4 : Measurable fun p : Matrix (Fin M) (Fin K) ℂ × Matrix (Fin M) (Fin K) ℂ ↦
      ‖WithLp.toLp 2 (fun r ↦ p.1 r k)‖ ^ 4 := by
    simpa only [show (4 : ℕ) = 2 * 2 by rfl, pow_mul] using hnorm2.pow_const 2
  exact (measurable_const.mul hnorm4).div (((Finset.measurable_sum _ fun i _ ↦
    measurable_const.mul (hdot1 i)).add (Finset.measurable_sum _ fun i _ ↦
      measurable_const.mul (hdot2 i))).add hnorm2)

/-- Integrability of the instantaneous MRC rate `ω ↦ instRate K L (ε k) (instSinrMrc ω k)`
under `channelPilotMeasure M K`. -/
theorem integrable_instRate_mrc {K M L : ℕ} (hKL : K < L) (hK : 0 < K) {α pP pD : Fin K → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hpP : ∀ i, 0 < pP i) (hpD : ∀ i, 0 ≤ pD i)
    {Q : Matrix (Fin K) (Fin K) ℂ} (hQ : Qᴴ * Q = 1) (ε : Fin K → ℝ) (k : Fin K) :
    Integrable (fun ω ↦ instRate K L (ε k) (instSinrMrc K M α pP pD Q ω k))
      (channelPilotMeasure M K) := by
  have hdom : Integrable (fun ω ↦ pD k * ‖WithLp.toLp 2 (mmseEstVec K α pP Q ω k)‖ ^ 2)
      (channelPilotMeasure M K) :=
    (integrable_norm_sq_toLp_of_hasLaw_properComplexGaussian
      (hasLaw_mmseEstVec α pP hQ hK hα hpP k)).const_mul (pD k)
  have hmeas : AEMeasurable (fun ω ↦ instSinrMrc K M α pP pD Q ω k)
      (channelPilotMeasure M K) := by
    rw [show (fun ω ↦ instSinrMrc K M α pP pD Q ω k) =
        (fun p : Matrix (Fin M) (Fin K) ℂ × Matrix (Fin M) (Fin K) ℂ ↦
          detSinr K M pD (mrcDetector p.1) p.1 p.2 k) ∘
        fun ω ↦ (mmseEstMatrix K α pP Q ω, mmseErrMatrix K α pP Q ω) from
      funext fun ω ↦ instSinrMrc_def K M α pP pD Q ω k]
    exact (measurable_detSinr_mrc pD k).comp_aemeasurable
      ((hasLaw_mmseEstMatrix α pP hQ hK hα hpP).aemeasurable.prodMk
        (hasLaw_mmseErrMatrix α pP hQ hK hα hpP).aemeasurable)
  exact integrable_instRate_of_le hKL (ε k) hmeas
    (Filter.Eventually.of_forall fun ω ↦ instSinrMrc_nonneg α pP hpD Q ω k)
    (Filter.Eventually.of_forall fun ω ↦ instSinrMrc_le α pP hpD Q ω k) hdom

/-- **Theorem 1** (eqs. `(19)`–`(21)`):
Under `2 ≤ M`, `0 < K < L`, orthogonal pilots `Qᴴ * Q = 1`, `0 < α i`, `0 < pP i`, `0 ≤ pD i`,
`0 < pD k`, `ε k ∈ (0, 1/2)`, and
`(mrcEffSinr K M α pP pD k)⁻¹ ∈ rateCoreOmega (penaltyCoeff K L (ε k))`,
the MRC ergodic achievable data rate is lower bounded by
`effRateFromSinr K L (ε k) (mrcEffSinr K M α pP pD k)`. -/
theorem effRateFromSinr_le_ergodicRateMrc {K M L : ℕ} (hM : 2 ≤ M) (hK : 0 < K) (hKL : K < L)
    {α pP pD ε : Fin K → ℝ} (hα : ∀ i, 0 < α i) (hpP : ∀ i, 0 < pP i) (hpD : ∀ i, 0 ≤ pD i)
    {k : Fin K} (hpkD : 0 < pD k) (hε0 : 0 < ε k) (hεHalf : ε k < 1 / 2)
    {Q : Matrix (Fin K) (Fin K) ℂ} (hQ : Qᴴ * Q = 1)
    (h_mem : (mrcEffSinr K M α pP pD k)⁻¹ ∈ rateCoreOmega (penaltyCoeff K L (ε k))) :
    effRateFromSinr K L (ε k) (mrcEffSinr K M α pP pD k) ≤
      ∫ ω, instRate K L (ε k) (instSinrMrc K M α pP pD Q ω k) ∂channelPilotMeasure M K :=
  ergodicRate_ge_effRateFromSinr_of_mem_omega hKL hε0 hεHalf
    (ae_instSinrMrc_pos (Nat.zero_lt_of_lt hM) hK hα hpP hpD hpkD hQ)
    (integrable_inv_instSinrMrc hM hK hα hpP k hQ)
    (integrable_instRate_mrc hKL hK (fun i ↦ (hα i).le) hpP hpD hQ ε k)
    (integral_inv_instSinrMrc hM hK hα hpP hpkD hQ)
    h_mem

/-- Variant of Theorem 1 taking `0 ≤ effRateFromSinr K L (ε k) (mrcEffSinr K M α pP pD k)`
instead of explicit membership in `rateCoreOmega`. -/
theorem effRateFromSinr_le_ergodicRateMrc_of_nonneg {K M L : ℕ} (hM : 2 ≤ M) (hK : 0 < K)
    (hKL : K < L) {α pP pD ε : Fin K → ℝ} (hα : ∀ i, 0 < α i) (hpP : ∀ i, 0 < pP i)
    (hpD : ∀ i, 0 ≤ pD i) {k : Fin K} (hpkD : 0 < pD k) (hε0 : 0 < ε k) (hεHalf : ε k < 1 / 2)
    {Q : Matrix (Fin K) (Fin K) ℂ} (hQ : Qᴴ * Q = 1)
    (h_nonneg : 0 ≤ effRateFromSinr K L (ε k) (mrcEffSinr K M α pP pD k)) :
    effRateFromSinr K L (ε k) (mrcEffSinr K M α pP pD k) ≤
      ∫ ω, instRate K L (ε k) (instSinrMrc K M α pP pD Q ω k) ∂channelPilotMeasure M K :=
  effRateFromSinr_le_ergodicRateMrc hM hK hKL hα hpP hpD hpkD hε0 hεHalf hQ
    ((mem_rateCoreOmega_inv_iff_effRateFromSinr_nonneg hKL hε0 hεHalf
      (mrcEffSinr_pos hK hM hα (fun i ↦ (hpP i).le) hpD (hpP k) hpkD)).mpr h_nonneg)

end Papers.arxiv_1912_12438

end

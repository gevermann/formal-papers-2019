module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sylvain Ribault, "The non-rational limit of
   D-series minimal models", arXiv:1909.10784 (v4), https://arxiv.org/abs/1909.10784, DOI:
   https://doi.org/10.21468/SciPostPhysCore.3.1.002. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Papers.arxiv_1909_10784.DiophantineTrig
public import Papers.arxiv_1909_10784.Spectrum
public import Papers.arxiv_1909_10784.StructureConstants
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.PSeries
import Mathlib.Tactic
import TauCeti.Analysis.Fourier.ChangeOfVariables

/-!
# Distributional Diagonal Three-Point Structure Constant

Formalizes the tempered distribution $\varphi_{P_1, P_2, P}$ and its properties from Section 4.3
of Sylvain Ribault, *"The non-rational limit of D-series minimal models"*
(`arXiv:1909.10784v4`, `SciPost Phys. Core 3, 002 (2020)`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1909_10784.diagDistrib`: the tempered distribution `φ_{P₁, P₂, ·}` acting on
  `𝓢(ℝ, ℂ)`, proved continuous via `inv_abs_cos_pi_mul_le`, Schwartz decay of `𝓕 φ`, and
  `WithSeminorms.continuous_of_isBounded` (Eq. (4.21)).
* `diagDistrib_apply`, `diagDistrib_apply_eq_fourier`, `diagDistrib_symm`,
  `diagDistrib_neg_left`, `diagDistrib_neg_right`: pairing formula, Fourier representation, and
  symmetry/evenness in `(P₁, P₂)`.
* `vermaModularS`, `verlinde_summand_eq`, `diagDistrib_eq_verlinde`: Verlinde-formula
  reformulation in terms of the Verma modular $S$-matrix `S_{P, P'} = cos(4π P P')`
  (Eqs. (4.23)–(4.24)).
* `diagDistrib_kacMomentum_one_apply`: Dirac comb specialization at `P_{\langle 1, s\rangle}` via
  Poisson summation (`SchwartzMap.tsum_eq_tsum_fourier` and `TauCeti.fourier_comp_smul`,
  Eq. (4.25)).
* `threePointDiag_kacMomentum_one_eq_zero`, `hatC_kacMomentum_one_apply`: fusion-rule truncation
  of `threePointDiag`-weighted test functions at `P_{\langle 1, s\rangle}` (Eqs. (4.22), (4.26)).
* `diagDistrib_add_inv`, `diagDistrib_add_sub_half_apply`: momentum shift equations
  (Eqs. (4.27)–(4.28)).
* `diagDistrib_ne_zero_gaussian`, `exists_pos_isNonLiouville_sq`: non-vacuity witnesses.

## Source correspondence

* Section 4.3, Eqs. (4.21)–(4.28): distribution definition, full three-point structure constant,
  Verlinde identity, Dirac comb specialization, truncated fusion sum, and momentum shift equations.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1909_10784

open MeasureTheory
open scoped FourierTransform NNReal SchwartzMap

/-! ### 1. Auxiliary Fourier, trigonometric, and summability estimates -/

private lemma norm_cos_real (x : ℝ) : ‖Complex.cos (x : ℂ)‖ ≤ 1 := by
  rw [← Complex.ofReal_cos, Complex.norm_real, Real.norm_eq_abs]
  exact Real.abs_cos_le_one x

private lemma complex_cos_pi_mul_sq_ne_zero {β : ℝ} (hnl : IsNonLiouville (β ^ 2)) (n : ℤ) :
    Complex.cos (Real.pi * (n : ℂ) * ((β : ℂ) ^ 2)) ≠ 0 := by
  rw [show (Real.pi : ℂ) * (n : ℂ) * ((β : ℂ) ^ 2) =
    ((Real.pi * (n : ℝ) * β ^ 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cos, Complex.ofReal_ne_zero]
  exact cos_pi_mul_ne_zero_of_irrational hnl.irrational n

private lemma complex_cos_int_mul_pi (m : ℤ) :
    Complex.cos ((m : ℂ) * Real.pi) = (-1 : ℂ) ^ m := by
  have h : (m : ℂ) * (Real.pi : ℂ) = (((m : ℝ) * Real.pi : ℝ) : ℂ) := by push_cast; rfl
  rw [h, ← Complex.ofReal_cos, Real.cos_int_mul_pi]
  simp

private lemma complex_exp_int_mul_pi_I (m : ℤ) :
    Complex.exp ((m : ℂ) * Real.pi * Complex.I) = (-1 : ℂ) ^ m := by
  rw [← Complex.cos_add_sin_I, complex_cos_int_mul_pi, Complex.sin_int_mul_pi, zero_mul, add_zero]

lemma integrable_schwartz_mul_cos (φ : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    Integrable fun P : ℝ ↦ φ P * Complex.cos (2 * Real.pi * (ξ : ℂ) * (P : ℂ)) := by
  refine (φ.integrable (μ := volume)).mono (by fun_prop) (Filter.Eventually.of_forall fun P ↦ ?_)
  rw [norm_mul, show 2 * (Real.pi : ℂ) * (ξ : ℂ) * (P : ℂ) =
    ((2 * Real.pi * ξ * P : ℝ) : ℂ) by push_cast; ring]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_cos_real _)

private lemma integral_mul_cos_eq_fourier (φ : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    ∫ P : ℝ, φ P * Complex.cos (2 * Real.pi * (ξ : ℂ) * (P : ℂ)) =
      (𝓕 φ ξ + 𝓕 φ (-ξ)) / 2 := by
  have hint_exp (η : ℝ) :
      Integrable fun P : ℝ ↦ φ P * Complex.exp ((2 * Real.pi * η * P : ℝ) * Complex.I) := by
    refine (φ.integrable (μ := volume)).mono (by fun_prop) (Filter.Eventually.of_forall fun P ↦ ?_)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hexp (η : ℝ) :
      (∫ P : ℝ, φ P * Complex.exp ((2 * Real.pi * η * P : ℝ) * Complex.I)) = 𝓕 φ (-η) := by
    change _ = 𝓕 (φ : ℝ → ℂ) (-η)
    rw [Real.fourier_real_eq_integral_exp_smul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun P ↦ ?_)
    dsimp only
    rw [smul_eq_mul, mul_comm (φ P)]
    congr 2; push_cast; ring
  have hsplit :
      (fun P : ℝ ↦ φ P * Complex.cos (2 * Real.pi * (ξ : ℂ) * (P : ℂ))) =
        fun P : ℝ ↦
          (φ P * Complex.exp ((2 * Real.pi * ξ * P : ℝ) * Complex.I) +
            φ P * Complex.exp ((2 * Real.pi * (-ξ) * P : ℝ) * Complex.I)) / 2 := by
    ext P; rw [Complex.cos]; push_cast; ring
  rw [hsplit, integral_div, integral_add (hint_exp ξ) (hint_exp (-ξ)), hexp ξ, hexp (-ξ),
    neg_neg, add_comm]

private lemma summable_one_add_abs_sq_inv :
    Summable fun n : ℤ ↦ ((1 + |(n : ℝ)|) ^ 2)⁻¹ := by
  refine ((Real.summable_one_div_int_pow.mpr one_lt_two).update 0 1).of_nonneg_of_le
    (fun _ ↦ by positivity) fun n ↦ ?_
  by_cases hn : n = 0
  · subst hn; simp
  · rw [Function.update_of_ne hn, one_div]
    refine inv_anti₀ (sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hn)) ?_
    calc (n : ℝ) ^ 2 = |(n : ℝ)| ^ 2 := (sq_abs _).symm
      _ ≤ (1 + |(n : ℝ)|) ^ 2 := by gcongr; linarith

private lemma norm_diagDistribCoeff_le {β : ℝ} (hnl : IsNonLiouville (β ^ 2)) (P₁ P₂ : ℝ) :
    ∃ (C₀ : ℝ) (m : ℕ), 0 < C₀ ∧ ∀ n : ℤ,
      ‖(-1 : ℂ) ^ n *
        (Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * (P₁ : ℂ)) *
          Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * (P₂ : ℂ)) /
          Complex.cos (Real.pi * (n : ℂ) * ((β : ℂ) ^ 2)))‖ ≤ C₀ * (1 + |(n : ℝ)|) ^ m := by
  obtain ⟨C₀, m, hC₀_pos, hbd⟩ := inv_abs_cos_pi_mul_le hnl
  refine ⟨C₀, m, hC₀_pos, fun n ↦ ?_⟩
  have hc (P : ℝ) : ‖Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * (P : ℂ))‖ ≤ 1 := by
    rw [show 2 * (Real.pi : ℂ) * (n : ℂ) * (β : ℂ) * (P : ℂ) =
      ((2 * Real.pi * (n : ℝ) * β * P : ℝ) : ℂ) by push_cast; ring]
    exact norm_cos_real _
  have hden : ‖Complex.cos (Real.pi * (n : ℂ) * ((β : ℂ) ^ 2))‖ =
      |Real.cos (Real.pi * (n : ℝ) * β ^ 2)| := by
    rw [show (Real.pi : ℂ) * (n : ℂ) * ((β : ℂ) ^ 2) =
      ((Real.pi * (n : ℝ) * β ^ 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cos, Complex.norm_real, Real.norm_eq_abs]
  rw [norm_mul, show ‖(-1 : ℂ) ^ n‖ = 1 by simp, one_mul, norm_div, norm_mul, hden, div_eq_mul_inv]
  calc ‖Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * (P₁ : ℂ))‖ *
        ‖Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * (P₂ : ℂ))‖ *
        (|Real.cos (Real.pi * (n : ℝ) * β ^ 2)|)⁻¹
      ≤ 1 * 1 * (|Real.cos (Real.pi * (n : ℝ) * β ^ 2)|)⁻¹ := by gcongr; exacts [hc P₁, hc P₂]
    _ = (|Real.cos (Real.pi * (n : ℝ) * β ^ 2)|)⁻¹ := by ring
    _ ≤ C₀ * (1 + |(n : ℝ)|) ^ m := hbd n

private lemma diagDistrib_uniform_seminorm_bound {β : ℝ} (hβ : 0 < β)
    (hnl : IsNonLiouville (β ^ 2)) (P₁ P₂ : ℝ) :
    ∃ (s : Finset (ℕ × ℕ)) (K : ℝ), 0 ≤ K ∧ ∀ (φ : 𝓢(ℝ, ℂ)) (n : ℤ),
      ‖(-1 : ℂ) ^ n *
        (Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * (P₁ : ℂ)) *
          Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * (P₂ : ℂ)) /
          Complex.cos (Real.pi * (n : ℂ) * ((β : ℂ) ^ 2))) *
        ∫ P : ℝ, φ P * Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * (P : ℂ))‖ ≤
        K * s.sup (schwartzSeminormFamily ℂ ℝ ℂ) φ * ((1 + |(n : ℝ)|) ^ 2)⁻¹ := by
  obtain ⟨C₀, m, hC₀_pos, hcoeff⟩ := norm_diagDistribCoeff_le hnl P₁ P₂
  let k : ℕ := m + 2
  let r : ℝ := min 1 β
  have hr_pos : 0 < r := lt_min zero_lt_one hβ
  let q : Seminorm ℂ 𝓢(ℝ, ℂ) :=
    ((Finset.Iic (k, 0)).sup (schwartzSeminormFamily ℂ ℝ ℂ)).comp
      (SchwartzMap.fourierTransformCLM ℂ).toLinearMap
  have hq_cont : Continuous q :=
    ((schwartz_withSeminorms ℂ ℝ ℂ).continuous_finsetSup_seminorm (Finset.Iic (k, 0))).comp
      (SchwartzMap.fourierTransformCLM ℂ).continuous
  obtain ⟨s, CF, -, hF⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ ℝ ℂ) q hq_cont
  let K : ℝ := C₀ * (2 / r) ^ k * (CF : ℝ)
  refine ⟨s, K, by positivity, fun φ n ↦ ?_⟩
  have hr_mul : r * (1 + |(n : ℝ)|) ≤ 1 + |(n : ℝ) * β| := by
    rw [mul_add, mul_one, abs_mul, abs_of_pos hβ, mul_comm |(n : ℝ)| β]
    exact add_le_add (min_le_left _ _)
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _))
  have hF_bd (ξ : ℝ) (hξ : |ξ| = |(n : ℝ) * β|) :
      ‖𝓕 φ ξ‖ ≤ (2 / r) ^ k * (CF : ℝ) * s.sup (schwartzSeminormFamily ℂ ℝ ℂ) φ *
        ((1 + |(n : ℝ)|) ^ k)⁻¹ := by
    have hsup := (𝓕 φ).one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (k, 0)) le_rfl le_rfl ξ
    simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, hξ] at hsup
    have hq_le : ((Finset.Iic (k, 0)).sup (schwartzSeminormFamily ℂ ℝ ℂ)) (𝓕 φ) ≤
        (CF : ℝ) * s.sup (schwartzSeminormFamily ℂ ℝ ℂ) φ := by
      simpa [q, NNReal.smul_def, smul_eq_mul] using hF φ
    have h2 : (r ^ k * (1 + |(n : ℝ)|) ^ k) * ‖𝓕 φ ξ‖ ≤
        2 ^ k * ((CF : ℝ) * s.sup (schwartzSeminormFamily ℂ ℝ ℂ) φ) := by
      calc (r ^ k * (1 + |(n : ℝ)|) ^ k) * ‖𝓕 φ ξ‖
          = (r * (1 + |(n : ℝ)|)) ^ k * ‖𝓕 φ ξ‖ := by rw [mul_pow]
        _ ≤ (1 + |(n : ℝ) * β|) ^ k * ‖𝓕 φ ξ‖ := by gcongr
        _ ≤ 2 ^ k * ((CF : ℝ) * s.sup (schwartzSeminormFamily ℂ ℝ ℂ) φ) :=
          hsup.trans (mul_le_mul_of_nonneg_left hq_le (by positivity))
    refine ((le_div_iff₀' (by positivity : 0 < r ^ k * (1 + |(n : ℝ)|) ^ k)).mpr h2).trans_eq ?_
    rw [div_pow]; ring
  have hint_bd :
      ‖∫ P : ℝ, φ P * Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * (P : ℂ))‖ ≤
        (2 / r) ^ k * (CF : ℝ) * s.sup (schwartzSeminormFamily ℂ ℝ ℂ) φ *
          ((1 + |(n : ℝ)|) ^ k)⁻¹ := by
    have hnorm :
        ‖∫ P : ℝ, φ P * Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * (P : ℂ))‖ ≤
          (‖𝓕 φ ((n : ℝ) * β)‖ + ‖𝓕 φ (-((n : ℝ) * β))‖) / 2 := by
      rw [show (2 : ℂ) * Real.pi * (n : ℂ) * (β : ℂ) = 2 * Real.pi * (((n : ℝ) * β : ℝ) : ℂ) by
        push_cast; ring, integral_mul_cos_eq_fourier, norm_div, Complex.norm_ofNat]
      exact div_le_div_of_nonneg_right (norm_add_le _ _) zero_le_two
    have h1 := hF_bd ((n : ℝ) * β) rfl
    have h2 := hF_bd (-((n : ℝ) * β)) (abs_neg _)
    linarith
  have hnz : 1 + |(n : ℝ)| ≠ 0 := by positivity
  rw [norm_mul]
  calc ‖(-1 : ℂ) ^ n *
        (Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * (P₁ : ℂ)) *
          Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * (P₂ : ℂ)) /
          Complex.cos (Real.pi * (n : ℂ) * ((β : ℂ) ^ 2)))‖ *
        ‖∫ P : ℝ, φ P * Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * (P : ℂ))‖
      ≤ (C₀ * (1 + |(n : ℝ)|) ^ m) *
          ((2 / r) ^ k * (CF : ℝ) * s.sup (schwartzSeminormFamily ℂ ℝ ℂ) φ *
            ((1 + |(n : ℝ)|) ^ k)⁻¹) :=
        mul_le_mul (hcoeff n) hint_bd (norm_nonneg _) (by positivity)
    _ = K * s.sup (schwartzSeminormFamily ℂ ℝ ℂ) φ * ((1 + |(n : ℝ)|) ^ 2)⁻¹ := by
        dsimp only [K, k]; rw [pow_add]; field_simp [hnz]; rw [pow_add]; ring

/-- Summability of the series defining `diagDistrib` on any Schwartz function `φ : 𝓢(ℝ, ℂ)`. -/
theorem diagDistrib_summable (β : ℝ) (hβ : 0 < β) (hnl : IsNonLiouville (β ^ 2))
    (P₁ P₂ : ℝ) (φ : 𝓢(ℝ, ℂ)) :
    Summable fun n : ℤ ↦ (-1 : ℂ) ^ n *
      (Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * (P₁ : ℂ)) *
        Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * (P₂ : ℂ)) /
        Complex.cos (Real.pi * (n : ℂ) * ((β : ℂ) ^ 2))) *
      ∫ P : ℝ, φ P * Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * (P : ℂ)) := by
  obtain ⟨s, K, -, hbd⟩ := diagDistrib_uniform_seminorm_bound hβ hnl P₁ P₂
  exact Summable.of_norm_bounded (summable_one_add_abs_sq_inv.mul_left _) (hbd φ)

/-! ### 2. The diagonal three-point tempered distribution `diagDistrib` -/

lemma diagDistrib_continuous (β : ℝ) (hβ : 0 < β) (hnl : IsNonLiouville (β ^ 2)) (P₁ P₂ : ℝ)
    (L : 𝓢(ℝ, ℂ) →ₗ[ℂ] ℂ)
    (hL : ∀ φ, L φ = ∑' n : ℤ, (-1 : ℂ) ^ n *
      (Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * (P₁ : ℂ)) *
        Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * (P₂ : ℂ)) /
        Complex.cos (Real.pi * (n : ℂ) * ((β : ℂ) ^ 2))) *
      ∫ P : ℝ, φ P * Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * (P : ℂ))) :
    Continuous L := by
  obtain ⟨s, K, hK, hbd⟩ := diagDistrib_uniform_seminorm_bound hβ hnl P₁ P₂
  let Ssum : ℝ := ∑' n : ℤ, ((1 + |(n : ℝ)|) ^ 2)⁻¹
  let C : ℝ≥0 := ⟨K * Ssum, mul_nonneg hK (tsum_nonneg fun _ ↦ by positivity)⟩
  refine WithSeminorms.continuous_of_isBounded (schwartz_withSeminorms ℂ ℝ ℂ)
    (norm_withSeminorms ℂ ℂ) L fun _ ↦ ⟨s, C, fun φ ↦ ?_⟩
  have hle : ‖L φ‖ ≤ ∑' n : ℤ,
      K * s.sup (schwartzSeminormFamily ℂ ℝ ℂ) φ * ((1 + |(n : ℝ)|) ^ 2)⁻¹ := by
    rw [hL φ]
    exact (norm_tsum_le_tsum_norm (diagDistrib_summable β hβ hnl P₁ P₂ φ).norm).trans
      (Summable.tsum_le_tsum (hbd φ) (diagDistrib_summable β hβ hnl P₁ P₂ φ).norm
        (summable_one_add_abs_sq_inv.mul_left _))
  change ‖L φ‖ ≤ (C : ℝ) * s.sup (schwartzSeminormFamily ℂ ℝ ℂ) φ
  refine hle.trans_eq ?_
  rw [tsum_mul_left]
  change K * s.sup (schwartzSeminormFamily ℂ ℝ ℂ) φ * Ssum =
    (K * Ssum) * s.sup (schwartzSeminormFamily ℂ ℝ ℂ) φ
  ring

/-- Diagonal three-point distributional factor `φ_{P₁, P₂, ·}` (Eq. (4.21)), defined as a
tempered distribution in `𝓢'(ℝ, ℂ)` for `0 < β` and non-Liouville `β ^ 2`. -/
noncomputable def diagDistrib (β : ℝ) (hβ : 0 < β) (hnl : IsNonLiouville (β ^ 2))
    (P₁ P₂ : ℝ) : TemperedDistribution ℝ ℂ :=
  let coeff (n : ℤ) : ℂ := (-1 : ℂ) ^ n *
    (Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * (P₁ : ℂ)) *
      Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * (P₂ : ℂ)) /
      Complex.cos (Real.pi * (n : ℂ) * ((β : ℂ) ^ 2)))
  let L : 𝓢(ℝ, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun φ ↦ ∑' n : ℤ, coeff n *
        ∫ P : ℝ, φ P * Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * (P : ℂ))
      map_add' := fun φ ψ ↦ by
        have hterm (n : ℤ) :
            coeff n * ∫ P : ℝ, (φ + ψ) P *
                Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * (P : ℂ)) =
            coeff n *
                (∫ P : ℝ, φ P * Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * (P : ℂ))) +
              coeff n *
                (∫ P : ℝ, ψ P * Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * (P : ℂ))) := by
          rw [← mul_add]
          congr 1
          simp_rw [add_apply, add_mul]
          have harg (P : ℝ) : (2 : ℂ) * Real.pi * (n : ℂ) * (β : ℂ) * (P : ℂ) =
              2 * Real.pi * (((n : ℝ) * β : ℝ) : ℂ) * (P : ℂ) := by push_cast; ring
          simp_rw [harg]
          exact integral_add (integrable_schwartz_mul_cos φ _) (integrable_schwartz_mul_cos ψ _)
        simp_rw [hterm]
        exact (diagDistrib_summable β hβ hnl P₁ P₂ φ).tsum_add
          (diagDistrib_summable β hβ hnl P₁ P₂ ψ)
      map_smul' := fun c φ ↦ by
        have hterm (n : ℤ) :
            coeff n * ∫ P : ℝ, (c • φ) P *
                Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * (P : ℂ)) =
            c * (coeff n *
              ∫ P : ℝ, φ P * Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * (P : ℂ))) := by
          simp_rw [smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
          ring
        simp_rw [hterm, RingHom.id_apply, smul_eq_mul]
        exact tsum_mul_left }
  ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) 𝓢(ℝ, ℂ) ℂ
    ⟨L, diagDistrib_continuous β hβ hnl P₁ P₂ L fun _ ↦ rfl⟩

/-- Explicit pairing formula for `diagDistrib` on a Schwartz test function `φ : 𝓢(ℝ, ℂ)`. -/
theorem diagDistrib_apply (β : ℝ) (hβ : 0 < β) (hnl : IsNonLiouville (β ^ 2))
    (P₁ P₂ : ℝ) (φ : 𝓢(ℝ, ℂ)) :
    diagDistrib β hβ hnl P₁ P₂ φ =
      ∑' n : ℤ, (-1 : ℂ) ^ n *
        (Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * (P₁ : ℂ)) *
          Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * (P₂ : ℂ)) /
          Complex.cos (Real.pi * (n : ℂ) * ((β : ℂ) ^ 2))) *
        ∫ P : ℝ, φ P * Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * (P : ℂ)) :=
  rfl

/-- Fourier representation of `diagDistrib β hβ hnl P₁ P₂ φ`. -/
theorem diagDistrib_apply_eq_fourier (β : ℝ) (hβ : 0 < β) (hnl : IsNonLiouville (β ^ 2))
    (P₁ P₂ : ℝ) (φ : 𝓢(ℝ, ℂ)) :
    diagDistrib β hβ hnl P₁ P₂ φ =
      ∑' n : ℤ, (-1 : ℂ) ^ n *
        (Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * (P₁ : ℂ)) *
          Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * (P₂ : ℂ)) /
          Complex.cos (Real.pi * (n : ℂ) * ((β : ℂ) ^ 2))) *
        ((𝓕 φ ((n : ℝ) * β) + 𝓕 φ (-(n : ℝ) * β)) / 2) := by
  rw [diagDistrib_apply]
  refine tsum_congr fun n ↦ ?_
  have hcos := integral_mul_cos_eq_fourier φ ((n : ℝ) * β)
  rw [show -((n : ℝ) * β) = -(n : ℝ) * β by ring] at hcos
  rw [show (2 : ℂ) * Real.pi * (n : ℂ) * (β : ℂ) =
    2 * Real.pi * (((n : ℝ) * β : ℝ) : ℂ) by push_cast; ring, hcos]

/-- Symmetry of `diagDistrib` under `P₁ ↔ P₂`. -/
theorem diagDistrib_symm (β : ℝ) (hβ : 0 < β) (hnl : IsNonLiouville (β ^ 2)) (P₁ P₂ : ℝ) :
    diagDistrib β hβ hnl P₁ P₂ = diagDistrib β hβ hnl P₂ P₁ := by
  ext φ
  simp only [diagDistrib_apply]
  exact tsum_congr fun n ↦ by
    rw [mul_comm (Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * (P₁ : ℂ)))]

/-- Evenness of `diagDistrib` in the first momentum `P₁`. -/
@[simp, grind =]
theorem diagDistrib_neg_left (β : ℝ) (hβ : 0 < β) (hnl : IsNonLiouville (β ^ 2))
    (P₁ P₂ : ℝ) :
    diagDistrib β hβ hnl (-P₁) P₂ = diagDistrib β hβ hnl P₁ P₂ := by
  ext φ; simp [diagDistrib_apply, mul_neg]

/-- Evenness of `diagDistrib` in the second momentum `P₂`. -/
@[simp, grind =]
theorem diagDistrib_neg_right (β : ℝ) (hβ : 0 < β) (hnl : IsNonLiouville (β ^ 2))
    (P₁ P₂ : ℝ) :
    diagDistrib β hβ hnl P₁ (-P₂) = diagDistrib β hβ hnl P₁ P₂ := by
  ext φ; simp [diagDistrib_apply, mul_neg]

/-! ### 3. Verlinde formula representation (Eqs. (4.23)–(4.24)) -/

/-- Verma modular $S$-matrix `S_{P, P'} = cos(4π P P')` (Eq. (4.23)). -/
noncomputable def vermaModularS (P P' : ℂ) : ℂ := Complex.cos (4 * Real.pi * P * P')

/-- Definitional formula for `vermaModularS`. -/
theorem vermaModularS_def (P P' : ℂ) :
    vermaModularS P P' = Complex.cos (4 * Real.pi * P * P') := rfl

@[simp, grind =]
theorem vermaModularS_neg_left (P P' : ℂ) :
    vermaModularS (-P) P' = vermaModularS P P' := by
  simp [vermaModularS_def, mul_neg, neg_mul]

@[simp, grind =]
theorem vermaModularS_neg_right (P P' : ℂ) :
    vermaModularS P (-P') = vermaModularS P P' := by
  simp [vermaModularS_def, mul_neg]

theorem vermaModularS_symm (P P' : ℂ) : vermaModularS P P' = vermaModularS P' P := by
  simp only [vermaModularS_def]; congr 1; ring

/-- Term-by-term Verlinde identity (Eq. (4.24)): for `β ≠ 0` and any `n : ℤ`, the
`n`-th summand of `diagDistrib` equals `S_{P_{⟨n,0⟩}, P₁} S_{P_{⟨n,0⟩}, P₂} S_{P_{⟨n,0⟩}, P₃} /
S_{P_{⟨n,0⟩}, P_{⟨1,1⟩}}`. -/
theorem verlinde_summand_eq {β : ℂ} (hβ : β ≠ 0) (P₁ P₂ P₃ : ℂ) (n : ℤ) :
    (-1 : ℂ) ^ n *
      (Complex.cos (2 * Real.pi * (n : ℂ) * β * P₁) *
        Complex.cos (2 * Real.pi * (n : ℂ) * β * P₂) /
        Complex.cos (Real.pi * (n : ℂ) * β ^ 2)) *
      Complex.cos (2 * Real.pi * (n : ℂ) * β * P₃) =
      vermaModularS (kacMomentum β (n : ℂ) 0) P₁ *
        vermaModularS (kacMomentum β (n : ℂ) 0) P₂ *
        vermaModularS (kacMomentum β (n : ℂ) 0) P₃ /
        vermaModularS (kacMomentum β (n : ℂ) 0) (kacMomentum β 1 1) := by
  have hs (P : ℂ) :
      vermaModularS (kacMomentum β (n : ℂ) 0) P =
        Complex.cos (2 * Real.pi * (n : ℂ) * β * P) := by
    rw [vermaModularS_def, kacMomentum_def]; congr 1; ring
  have hid :
      vermaModularS (kacMomentum β (n : ℂ) 0) (kacMomentum β 1 1) =
        (-1 : ℂ) ^ n * Complex.cos (Real.pi * (n : ℂ) * β ^ 2) := by
    rw [vermaModularS_def, kacMomentum_def, kacMomentum_def]
    rw [show 4 * (Real.pi : ℂ) * ((β * (n : ℂ) - 0 / β) / 2) * ((β * 1 - 1 / β) / 2) =
      (Real.pi : ℂ) * (n : ℂ) * β ^ 2 - (n : ℂ) * Real.pi by field_simp [hβ]; ring]
    rw [Complex.cos_sub, complex_cos_int_mul_pi, Complex.sin_int_mul_pi, mul_zero, add_zero,
      mul_comm]
  have hsign : ((-1 : ℂ) ^ n)⁻¹ = (-1 : ℂ) ^ n := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← zpow_add₀ (by norm_num), ← two_mul, zpow_mul]; norm_num
  rw [hs P₁, hs P₂, hs P₃, hid, div_mul_eq_div_div_swap, div_eq_mul_inv _ ((-1 : ℂ) ^ n), hsign]
  ring

/-- Verlinde formula representation of `diagDistrib` (Eq. (4.24)). -/
theorem diagDistrib_eq_verlinde (β : ℝ) (hβ : 0 < β) (hnl : IsNonLiouville (β ^ 2))
    (P₁ P₂ : ℝ) (φ : 𝓢(ℝ, ℂ)) :
    diagDistrib β hβ hnl P₁ P₂ φ =
      ∑' n : ℤ, ∫ P : ℝ, φ P *
        (vermaModularS (kacMomentum (β : ℂ) (n : ℂ) 0) (P₁ : ℂ) *
          vermaModularS (kacMomentum (β : ℂ) (n : ℂ) 0) (P₂ : ℂ) *
          vermaModularS (kacMomentum (β : ℂ) (n : ℂ) 0) (P : ℂ) /
          vermaModularS (kacMomentum (β : ℂ) (n : ℂ) 0) (kacMomentum (β : ℂ) 1 1)) := by
  rw [diagDistrib_apply]
  refine tsum_congr fun n ↦ ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun P ↦ ?_)
  dsimp only
  have hv := verlinde_summand_eq (Complex.ofReal_ne_zero.mpr hβ.ne') (P₁ : ℂ) (P₂ : ℂ) (P : ℂ) n
  rw [← hv]
  ring

/-! ### 4. Poisson summation helper and Dirac comb at `P_{\langle 1, s\rangle}` -/

private lemma summable_schwartz_int (g : 𝓢(ℝ, ℂ)) : Summable fun k : ℤ ↦ g (k : ℝ) := by
  refine Summable.of_norm_bounded
    (g := fun k : ℤ ↦ 4 * (Finset.Iic (2, 0)).sup (schwartzSeminormFamily ℂ ℝ ℂ) g *
      ((1 + |(k : ℝ)|) ^ 2)⁻¹)
    (summable_one_add_abs_sq_inv.mul_left _) fun k ↦ ?_
  have h := g.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (2, 0)) le_rfl le_rfl (k : ℝ)
  simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
  rw [← div_eq_mul_inv, le_div_iff₀' (by positivity : (0 : ℝ) < (1 + |(k : ℝ)|) ^ 2)]
  change (1 + |(k : ℝ)|) ^ 2 * ‖g (k : ℝ)‖ ≤
    4 * (Finset.Iic (2, 0)).sup (schwartzSeminormFamily ℂ ℝ ℂ) g
  change (1 + |(k : ℝ)|) ^ 2 * ‖g (k : ℝ)‖ ≤
    2 ^ 2 * (Finset.Iic (2, 0)).sup (schwartzSeminormFamily ℂ ℝ ℂ) g at h
  linarith

private lemma summable_schwartz_affine_int (φ : 𝓢(ℝ, ℂ)) {β : ℝ} (hβ : 0 < β) (a : ℝ) :
    Summable fun k : ℤ ↦ φ (a + (k : ℝ) * β⁻¹) := by
  let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.smulLeft (Units.mk0 β⁻¹ (inv_ne_zero hβ.ne'))
  let g : 𝓢(ℝ, ℂ) := (φ.compSubConstCLM ℂ (-a)).compCLMOfContinuousLinearEquiv ℂ e
  have hge (k : ℤ) : g (k : ℝ) = φ (a + (k : ℝ) * β⁻¹) := by
    simp [g, e, sub_neg_eq_add, add_comm, mul_comm]
  simpa only [hge] using summable_schwartz_int g

private lemma summable_delta_pair (φ : 𝓢(ℝ, ℂ)) {β : ℝ} (hβ : 0 < β) (Q c : ℝ) :
    Summable fun k : ℤ ↦
      TemperedDistribution.delta (Q + ((k : ℝ) + c) * β⁻¹) φ +
        TemperedDistribution.delta (Q - ((k : ℝ) + c) * β⁻¹) φ := by
  simp only [TemperedDistribution.delta_apply]
  refine Summable.add
    ((summable_schwartz_affine_int φ hβ (Q + c * β⁻¹)).congr fun k ↦ by congr 1; ring) ?_
  have h := (Equiv.neg ℤ).summable_iff.mpr (summable_schwartz_affine_int φ hβ (Q - c * β⁻¹))
  exact h.congr fun k ↦ by
    simp only [Function.comp_apply, Equiv.neg_apply]; congr 1; push_cast; ring

private lemma summable_fourier_mul_exp (φ : 𝓢(ℝ, ℂ)) {β : ℝ} (hβ : 0 < β) (x : ℝ) :
    Summable fun n : ℤ ↦
      𝓕 φ ((n : ℝ) * β) * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ)) := by
  let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.smulLeft (Units.mk0 β hβ.ne')
  let g : 𝓢(ℝ, ℂ) := (SchwartzMap.fourierTransformCLM ℂ φ).compCLMOfContinuousLinearEquiv ℂ e
  refine Summable.of_norm_bounded (summable_schwartz_int g).norm fun n ↦ ?_
  have hgn : g (n : ℝ) = 𝓕 φ ((n : ℝ) * β) := by simp [g, e, mul_comm]
  rw [norm_mul, Complex.norm_exp, show (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (x : ℂ)).re =
    0 by simp [mul_assoc], Real.exp_zero, mul_one, hgn]

private lemma summable_fourier_neg_mul_exp (φ : 𝓢(ℝ, ℂ)) {β : ℝ} (hβ : 0 < β) (x : ℝ) :
    Summable fun n : ℤ ↦
      𝓕 φ (-(n : ℝ) * β) * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ)) := by
  have h := (Equiv.neg ℤ).summable_iff.mpr (summable_fourier_mul_exp φ hβ (-x))
  refine h.congr fun n ↦ ?_
  simp only [Function.comp_apply, Equiv.neg_apply, Int.cast_neg]
  exact congrArg (fun z ↦ 𝓕 φ (-(n : ℝ) * β) * Complex.exp z) (by push_cast; ring)

private lemma tsum_fourier_mul_exp_eq (φ : 𝓢(ℝ, ℂ)) {β : ℝ} (hβ : 0 < β) (Q c : ℝ) :
    ∑' n : ℤ, 𝓕 φ ((n : ℝ) * β) *
        Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((β * Q + c : ℝ) : ℂ)) =
      (β : ℂ)⁻¹ * ∑' k : ℤ, φ (Q + ((k : ℝ) + c) * β⁻¹) := by
  let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.smulLeft (Units.mk0 β⁻¹ (inv_ne_zero hβ.ne'))
  let g : 𝓢(ℝ, ℂ) := φ.compCLMOfContinuousLinearEquiv ℂ e
  have hg_val (t : ℝ) : g t = φ (β⁻¹ * t) := by simp [g, e]
  have hg_four (n : ℤ) : 𝓕 (g : ℝ → ℂ) (n : ℝ) = (β : ℂ) * 𝓕 φ ((n : ℝ) * β) := by
    rw [show (g : ℝ → ℂ) = fun t : ℝ ↦ φ (β⁻¹ • t) from funext hg_val,
      TauCeti.fourier_comp_smul (E := ℝ) (F := ℂ) (φ : ℝ → ℂ) β⁻¹ (n : ℝ)]
    simp only [Module.finrank_self, pow_one, inv_inv, abs_of_pos (inv_pos.mpr hβ),
      smul_eq_mul, Complex.real_smul, SchwartzMap.fourier_coe]
    rw [mul_comm (β : ℝ) (n : ℝ)]
  have hpois := SchwartzMap.tsum_eq_tsum_fourier g (β * Q + c)
  simp_rw [SchwartzMap.fourier_coe] at hpois
  have hlhs : ∑' k : ℤ, g (β * Q + c + (k : ℝ)) =
      ∑' k : ℤ, φ (Q + ((k : ℝ) + c) * β⁻¹) := by
    refine tsum_congr fun k ↦ ?_
    rw [hg_val]; congr 1; field_simp [hβ.ne']; ring
  have hrhs : ∑' n : ℤ, 𝓕 (g : ℝ → ℂ) (n : ℝ) * fourier n ((β * Q + c : ℝ) : UnitAddCircle) =
      (β : ℂ) * ∑' n : ℤ, 𝓕 φ ((n : ℝ) * β) *
        Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((β * Q + c : ℝ) : ℂ)) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [hg_four, fourier_coe_apply]
    simp only [Complex.ofReal_one, div_one]; ring
  rw [hlhs, hrhs] at hpois
  rw [hpois, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hβ.ne')]

private lemma tsum_delta_add_sub_eq (φ : 𝓢(ℝ, ℂ)) {β : ℝ} (hβ : 0 < β) (Q c : ℝ) (m : ℤ)
    (hm : (m : ℝ) = 2 * c) :
    ∑' k : ℤ, (TemperedDistribution.delta (Q + ((k : ℝ) + c) * β⁻¹) φ +
        TemperedDistribution.delta (Q - ((k : ℝ) + c) * β⁻¹) φ) =
      2 * ∑' k : ℤ, φ (Q + ((k : ℝ) + c) * β⁻¹) := by
  have hs1 : Summable fun k : ℤ ↦ φ (Q + ((k : ℝ) + c) * β⁻¹) :=
    (summable_schwartz_affine_int φ hβ (Q + c * β⁻¹)).congr fun k ↦ by congr 1; ring
  let σ : ℤ ≃ ℤ := ⟨fun k ↦ -k - m, fun k ↦ -k - m, fun k ↦ by ring, fun k ↦ by ring⟩
  have hσ_arg (k : ℤ) : Q - (((σ k : ℤ) : ℝ) + c) * β⁻¹ = Q + ((k : ℝ) + c) * β⁻¹ := by
    change Q - (((-k - m : ℤ) : ℝ) + c) * β⁻¹ = Q + ((k : ℝ) + c) * β⁻¹
    push_cast; rw [hm]; ring
  have hsub : (∑' k : ℤ, φ (Q - ((k : ℝ) + c) * β⁻¹)) =
      ∑' k : ℤ, φ (Q + ((k : ℝ) + c) * β⁻¹) := by
    rw [← Equiv.tsum_eq σ]; exact tsum_congr fun k ↦ congrArg φ (hσ_arg k)
  have hs2 : Summable fun k : ℤ ↦ φ (Q - ((k : ℝ) + c) * β⁻¹) :=
    (Equiv.summable_iff σ).mp (hs1.congr fun k ↦ by rw [← hσ_arg k]; rfl)
  simp only [TemperedDistribution.delta_apply]
  rw [hs1.tsum_add hs2, hsub, two_mul]

private lemma summable_fourier_pair_cos (φ : 𝓢(ℝ, ℂ)) {β : ℝ} (hβ : 0 < β) (Q : ℝ) (m : ℤ) :
    Summable fun n : ℤ ↦ (-1 : ℂ) ^ (n * m) *
      Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * (Q : ℂ)) *
      ((𝓕 φ ((n : ℝ) * β) + 𝓕 φ (-(n : ℝ) * β)) / 2) := by
  let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.smulLeft (Units.mk0 β hβ.ne')
  let g₁ : 𝓢(ℝ, ℂ) := (SchwartzMap.fourierTransformCLM ℂ φ).compCLMOfContinuousLinearEquiv ℂ e
  have hg1 : Summable fun n : ℤ ↦ ‖𝓕 φ ((n : ℝ) * β)‖ :=
    (summable_schwartz_int g₁).norm.congr fun n ↦ by simp [g₁, e, mul_comm]
  have hg2 : Summable fun n : ℤ ↦ ‖𝓕 φ (-(n : ℝ) * β)‖ :=
    ((Equiv.neg ℤ).summable_iff.mpr hg1).congr fun n ↦ by simp [neg_mul]
  refine Summable.of_norm_bounded ((hg1.add hg2).div_const 2) fun n ↦ ?_
  have hc : ‖Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * (Q : ℂ))‖ ≤ 1 := by
    rw [show 2 * (Real.pi : ℂ) * (n : ℂ) * (β : ℂ) * (Q : ℂ) =
      ((2 * Real.pi * (n : ℝ) * β * Q : ℝ) : ℂ) by push_cast; ring]
    exact norm_cos_real _
  rw [norm_mul, norm_mul, show ‖(-1 : ℂ) ^ (n * m)‖ = 1 by simp, one_mul, norm_div,
    Complex.norm_ofNat]
  calc ‖Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * (Q : ℂ))‖ *
        (‖𝓕 φ ((n : ℝ) * β) + 𝓕 φ (-(n : ℝ) * β)‖ / 2)
      ≤ 1 * ((‖𝓕 φ ((n : ℝ) * β)‖ + ‖𝓕 φ (-(n : ℝ) * β)‖) / 2) := by
        gcongr; exact norm_add_le _ _
    _ = (‖𝓕 φ ((n : ℝ) * β)‖ + ‖𝓕 φ (-(n : ℝ) * β)‖) / 2 := one_mul _

private lemma tsum_fourier_pair_mul_cos_eq (φ : 𝓢(ℝ, ℂ)) {β : ℝ} (hβ : 0 < β)
    (Q c : ℝ) (m : ℤ) (hm : (m : ℝ) = 2 * c) :
    ∑' n : ℤ, (-1 : ℂ) ^ (n * m) *
        Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * (Q : ℂ)) *
        ((𝓕 φ ((n : ℝ) * β) + 𝓕 φ (-(n : ℝ) * β)) / 2) =
      (4 * (β : ℂ))⁻¹ *
        ∑' k : ℤ,
          (TemperedDistribution.delta (Q + ((k : ℝ) + c) * β⁻¹) φ +
            TemperedDistribution.delta (Q - ((k : ℝ) + c) * β⁻¹) φ +
            TemperedDistribution.delta (-Q + ((k : ℝ) + c) * β⁻¹) φ +
            TemperedDistribution.delta (-Q - ((k : ℝ) + c) * β⁻¹) φ) := by
  have hmC : (m : ℂ) = 2 * (c : ℂ) := by exact_mod_cast hm
  have hcos_exp (n : ℤ) :
      (-1 : ℂ) ^ (n * m) * Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * (Q : ℂ)) =
        (Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((β * Q + c : ℝ) : ℂ)) +
          Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((β * (-Q) + c : ℝ) : ℂ))) / 2 := by
    have h1 : (-1 : ℂ) ^ (n * m) =
        Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (c : ℂ)) := by
      rw [← complex_exp_int_mul_pi_I (n * m)]
      congr 1; push_cast; rw [hmC]; ring
    rw [h1, Complex.cos, mul_div_assoc', mul_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 2 <;> congr 1 <;> push_cast <;> ring
  let S (q : ℝ) : ℂ := ∑' n : ℤ, 𝓕 φ ((n : ℝ) * β) *
    Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((β * q + c : ℝ) : ℂ))
  have hsp1 := summable_fourier_mul_exp φ hβ (β * Q + c)
  have hsp2 := summable_fourier_mul_exp φ hβ (β * (-Q) + c)
  have hsn1 := summable_fourier_neg_mul_exp φ hβ (β * Q + c)
  have hsn2 := summable_fourier_neg_mul_exp φ hβ (β * (-Q) + c)
  have hneg_eq (q : ℝ) :
      (∑' n : ℤ, 𝓕 φ (-(n : ℝ) * β) *
        Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((β * q + c : ℝ) : ℂ))) = S (-q) := by
    rw [← Equiv.tsum_eq (Equiv.neg ℤ)]
    refine tsum_congr fun n ↦ ?_
    simp only [Equiv.neg_apply, Int.cast_neg]
    congr 1
    · congr 1; ring
    · rw [show 2 * Real.pi * Complex.I * (n : ℂ) * ((β * (-q) + c : ℝ) : ℂ) =
        2 * Real.pi * Complex.I * (-(n : ℂ)) * ((β * q + c : ℝ) : ℂ) +
          ((n * m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; rw [hmC]; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hsplit1 :
      (∑' n : ℤ, (-1 : ℂ) ^ (n * m) *
        Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * (Q : ℂ)) *
        ((𝓕 φ ((n : ℝ) * β) + 𝓕 φ (-(n : ℝ) * β)) / 2)) =
        ∑' n : ℤ,
          ((𝓕 φ ((n : ℝ) * β) *
              Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((β * Q + c : ℝ) : ℂ)) +
            𝓕 φ ((n : ℝ) * β) *
              Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((β * (-Q) + c : ℝ) : ℂ))) / 4 +
          (𝓕 φ (-(n : ℝ) * β) *
              Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((β * Q + c : ℝ) : ℂ)) +
            𝓕 φ (-(n : ℝ) * β) *
              Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((β * (-Q) + c : ℝ) : ℂ))) / 4) :=
    tsum_congr fun n ↦ by rw [hcos_exp n]; ring
  have hA :
      (∑' n : ℤ, (𝓕 φ ((n : ℝ) * β) *
          Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((β * Q + c : ℝ) : ℂ)) +
        𝓕 φ ((n : ℝ) * β) *
          Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((β * (-Q) + c : ℝ) : ℂ))) / 4) =
        (S Q + S (-Q)) / 4 := by
    simp_rw [div_eq_mul_inv]; rw [tsum_mul_right, hsp1.tsum_add hsp2]
  have hB :
      (∑' n : ℤ, (𝓕 φ (-(n : ℝ) * β) *
          Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((β * Q + c : ℝ) : ℂ)) +
        𝓕 φ (-(n : ℝ) * β) *
          Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((β * (-Q) + c : ℝ) : ℂ))) / 4) =
        (S (-Q) + S Q) / 4 := by
    simp_rw [div_eq_mul_inv]
    rw [tsum_mul_right, hsn1.tsum_add hsn2, hneg_eq Q, hneg_eq (-Q), neg_neg]
  rw [hsplit1, ((hsp1.add hsp2).div_const 4).tsum_add ((hsn1.add hsn2).div_const 4), hA, hB]
  have hassoc (k : ℤ) :
      TemperedDistribution.delta (Q + ((k : ℝ) + c) * β⁻¹) φ +
        TemperedDistribution.delta (Q - ((k : ℝ) + c) * β⁻¹) φ +
        TemperedDistribution.delta (-Q + ((k : ℝ) + c) * β⁻¹) φ +
        TemperedDistribution.delta (-Q - ((k : ℝ) + c) * β⁻¹) φ =
      (TemperedDistribution.delta (Q + ((k : ℝ) + c) * β⁻¹) φ +
        TemperedDistribution.delta (Q - ((k : ℝ) + c) * β⁻¹) φ) +
      (TemperedDistribution.delta (-Q + ((k : ℝ) + c) * β⁻¹) φ +
        TemperedDistribution.delta (-Q - ((k : ℝ) + c) * β⁻¹) φ) := by ring
  simp_rw [hassoc]
  have hS_val (q : ℝ) : S q = (β : ℂ)⁻¹ * ∑' k : ℤ, φ (q + ((k : ℝ) + c) * β⁻¹) :=
    tsum_fourier_mul_exp_eq φ hβ q c
  rw [(summable_delta_pair φ hβ Q c).tsum_add (summable_delta_pair φ hβ (-Q) c),
    tsum_delta_add_sub_eq φ hβ Q c m hm, tsum_delta_add_sub_eq φ hβ (-Q) c m hm,
    show (S Q + S (-Q)) / 4 + (S (-Q) + S Q) / 4 = (S Q + S (-Q)) / 2 by ring,
    hS_val Q, hS_val (-Q), mul_inv]
  ring

/-- Dirac comb specialization of `diagDistrib` at `P_{\langle 1, s\rangle}` (Eq. (4.25)). -/
theorem diagDistrib_kacMomentum_one_apply (β : ℝ) (hβ : 0 < β) (hnl : IsNonLiouville (β ^ 2))
    (P₁ : ℝ) (s : ℤ) (φ : 𝓢(ℝ, ℂ)) :
    diagDistrib β hβ hnl P₁ (kacMomentumReal β 1 s) φ =
      (4 * (β : ℂ))⁻¹ *
        ∑' k : ℤ,
          (TemperedDistribution.delta (P₁ + ((k : ℝ) + ((s : ℝ) - 1) / 2) * β⁻¹) φ +
            TemperedDistribution.delta (P₁ - ((k : ℝ) + ((s : ℝ) - 1) / 2) * β⁻¹) φ +
            TemperedDistribution.delta (-P₁ + ((k : ℝ) + ((s : ℝ) - 1) / 2) * β⁻¹) φ +
            TemperedDistribution.delta (-P₁ - ((k : ℝ) + ((s : ℝ) - 1) / 2) * β⁻¹) φ) := by
  rw [diagDistrib_apply_eq_fourier]
  have hcancel (n : ℤ) :
      (-1 : ℂ) ^ n *
        (Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * (P₁ : ℂ)) *
          Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * (kacMomentumReal β 1 s : ℂ)) /
          Complex.cos (Real.pi * (n : ℂ) * ((β : ℂ) ^ 2))) =
        (-1 : ℂ) ^ (n * (s - 1)) * Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * (P₁ : ℂ)) := by
    have hkac : 2 * Real.pi * (n : ℂ) * (β : ℂ) * (kacMomentumReal β 1 s : ℂ) =
        Real.pi * (n : ℂ) * ((β : ℂ) ^ 2) - ((n * s : ℤ) : ℂ) * Real.pi := by
      rw [kacMomentumReal_ofReal, kacMomentum_def]
      push_cast; field_simp [Complex.ofReal_ne_zero.mpr hβ.ne']
    rw [hkac, Complex.cos_sub, complex_cos_int_mul_pi, Complex.sin_int_mul_pi, mul_zero, add_zero]
    have h2n : (-1 : ℂ) ^ (2 * n) = 1 := by rw [zpow_mul]; norm_num
    have hsign : (-1 : ℂ) ^ n * (-1 : ℂ) ^ (n * s) = (-1 : ℂ) ^ (n * (s - 1)) := by
      rw [← zpow_add₀ (by norm_num), show n + n * s = n * (s - 1) + 2 * n by ring,
        zpow_add₀ (by norm_num), h2n, mul_one]
    calc (-1 : ℂ) ^ n *
          (Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * (P₁ : ℂ)) *
            (Complex.cos (Real.pi * (n : ℂ) * ((β : ℂ) ^ 2)) * (-1 : ℂ) ^ (n * s)) /
            Complex.cos (Real.pi * (n : ℂ) * ((β : ℂ) ^ 2)))
        = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ (n * s)) *
            Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * (P₁ : ℂ)) *
            (Complex.cos (Real.pi * (n : ℂ) * ((β : ℂ) ^ 2)) /
              Complex.cos (Real.pi * (n : ℂ) * ((β : ℂ) ^ 2))) := by ring
      _ = (-1 : ℂ) ^ (n * (s - 1)) * Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * (P₁ : ℂ)) := by
          rw [hsign, div_self (complex_cos_pi_mul_sq_ne_zero hnl n), mul_one]
  simp_rw [hcancel]
  exact tsum_fourier_pair_mul_cos_eq φ hβ P₁ (((s : ℝ) - 1) / 2) (s - 1) (by push_cast; ring)

/-! ### 5. Fusion-rule truncation of `hatC` at `P_{\langle 1, s\rangle}` (Eqs. (4.22), (4.26)) -/

private lemma threePointDiag_kacMomentum_one_base {β : ℝ} (hβ : 0 < β) (P₁ : ℂ) (s k : ℤ)
    (hk : 1 ≤ k ∨ k ≤ -s) :
    let s' : ℝ := (k : ℝ) + ((s : ℝ) - 1) / 2
    threePointDiag β P₁ (P₁ + (s' : ℂ) * ((β⁻¹ : ℝ) : ℂ))
      (kacMomentum (β : ℂ) 1 (s : ℂ)) = 0 := by
  intro s'
  rw [threePointDiag_def]
  rcases hk with hk1 | hks
  · let n : ℕ := (k - 1).toNat
    have hn : (n : ℂ) = (k : ℂ) - 1 := by
      have : (n : ℤ) = k - 1 := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    have harg : Complex.doubleGammaQ β / 2 + P₁ - (P₁ + (s' : ℂ) * ((β⁻¹ : ℝ) : ℂ)) -
        kacMomentum (β : ℂ) 1 (s : ℂ) =
        Complex.doubleGammaQ β / 2 +
          -((β : ℂ) * ((0 : ℕ) + 1 / 2) + ((β⁻¹ : ℝ) : ℂ) * ((n : ℂ) + 1 / 2)) := by
      rw [hn, kacMomentum_def]; dsimp only [s']; push_cast; ring
    rw [harg, (upsilon_eq_zero_iff hβ _).mpr (Or.inr ⟨0, n, rfl⟩), mul_zero]
  · let n : ℕ := (-k - s).toNat
    have hn : (n : ℂ) = -(k : ℂ) - (s : ℂ) := by
      have : (n : ℤ) = -k - s := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    have harg : Complex.doubleGammaQ β / 2 + P₁ - (P₁ + (s' : ℂ) * ((β⁻¹ : ℝ) : ℂ)) +
        kacMomentum (β : ℂ) 1 (s : ℂ) =
        Complex.doubleGammaQ β / 2 +
          ((β : ℂ) * ((0 : ℕ) + 1 / 2) + ((β⁻¹ : ℝ) : ℂ) * ((n : ℂ) + 1 / 2)) := by
      rw [hn, kacMomentum_def]; dsimp only [s']; push_cast; ring
    rw [harg, (upsilon_eq_zero_iff hβ _).mpr (Or.inl ⟨0, n, rfl⟩), mul_zero, zero_mul]

/-- Fusion-rule vanishing of `threePointDiag` at `P_{\langle 1, s\rangle}` (Section 4.3,
preceding Eq. (4.26)): whenever `P₂ = ε₁ P₁ + ε₂ s' β⁻¹` with `ε₁, ε₂ ∈ {±1}`,
`s' = k + (s - 1)/2`, and either `s ≤ 0` or `|s'| > (s - 1)/2`,
`threePointDiag β P₁ P₂ (kacMomentum β 1 s) = 0`. -/
theorem threePointDiag_kacMomentum_one_eq_zero {β : ℝ} (hβ : 0 < β) (P₁ P₂ : ℂ) (s k : ℤ)
    {ε₁ ε₂ : ℂ} (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1) :
    let s' : ℝ := (k : ℝ) + ((s : ℝ) - 1) / 2
    P₂ = ε₁ * P₁ + ε₂ * ((s' : ℂ) * ((β⁻¹ : ℝ) : ℂ)) →
    (s ≤ 0 ∨ ((s : ℝ) - 1) / 2 < |s'|) →
    threePointDiag β P₁ P₂ (kacMomentum (β : ℂ) 1 (s : ℂ)) = 0 := by
  intro s' hP₂ hcond
  have hk : 1 ≤ k ∨ k ≤ -s := by
    rcases hcond with hs | hgt
    · by_cases hk1 : 1 ≤ k <;> [exact Or.inl hk1; exact Or.inr (by omega)]
    · rcases lt_abs.mp hgt with hpos | hneg
      · have hk0 : (0 : ℤ) < k := by
          exact_mod_cast (by dsimp only [s'] at hpos; linarith : (0 : ℝ) < k)
        exact Or.inl (by omega)
      · have hk_int : k < -(s - 1) := by
          exact_mod_cast (by dsimp only [s'] at hneg; linarith : (k : ℝ) < -((s : ℝ) - 1))
        exact Or.inr (by omega)
  subst hP₂
  rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl
  · rw [one_mul, one_mul]; exact threePointDiag_kacMomentum_one_base hβ P₁ s k hk
  · rw [← threePointDiag_neg₁, ← threePointDiag_neg₂,
      show -((1 : ℂ) * P₁ + -1 * ((s' : ℂ) * ((β⁻¹ : ℝ) : ℂ))) =
        -P₁ + (s' : ℂ) * ((β⁻¹ : ℝ) : ℂ) by ring]
    exact threePointDiag_kacMomentum_one_base hβ (-P₁) s k hk
  · rw [← threePointDiag_neg₁,
      show -1 * P₁ + (1 : ℂ) * ((s' : ℂ) * ((β⁻¹ : ℝ) : ℂ)) =
        -P₁ + (s' : ℂ) * ((β⁻¹ : ℝ) : ℂ) by ring]
    exact threePointDiag_kacMomentum_one_base hβ (-P₁) s k hk
  · rw [← threePointDiag_neg₂,
      show -(-1 * P₁ + -1 * ((s' : ℂ) * ((β⁻¹ : ℝ) : ℂ))) =
        P₁ + (s' : ℂ) * ((β⁻¹ : ℝ) : ℂ) by ring]
    exact threePointDiag_kacMomentum_one_base hβ P₁ s k hk

/-- Fusion-rule truncation of `hatC` at `P_{\langle 1, s\rangle}` (Eqs. (4.22) and (4.26)): any
Schwartz test function `ψ = C_{P₁, ·, P_{\langle 1, s\rangle}} * η` reduces the
infinite Dirac comb to the finite fusion sum over `s' = m - (s - 1) / 2` (`m : Fin s.toNat`),
which vanishes identically for `s ≤ 0`. -/
theorem hatC_kacMomentum_one_apply (β : ℝ) (hβ : 0 < β) (hnl : IsNonLiouville (β ^ 2))
    (P₁ : ℝ) (s : ℤ) (ψ : 𝓢(ℝ, ℂ)) (η : ℝ → ℂ)
    (hψ : ∀ P₂ : ℝ,
      ψ P₂ = threePointDiag β (P₁ : ℂ) (P₂ : ℂ) (kacMomentum (β : ℂ) 1 (s : ℂ)) * η P₂) :
    (β : ℂ) * diagDistrib β hβ hnl P₁ (kacMomentumReal β 1 s) ψ =
      (4 : ℂ)⁻¹ *
        ∑ m : Fin s.toNat,
          let s' : ℝ := (m : ℝ) - ((s : ℝ) - 1) / 2
          ψ (P₁ + s' * β⁻¹) + ψ (P₁ - s' * β⁻¹) + ψ (-P₁ + s' * β⁻¹) + ψ (-P₁ - s' * β⁻¹) := by
  rw [diagDistrib_kacMomentum_one_apply, ← mul_assoc,
    show (β : ℂ) * (4 * (β : ℂ))⁻¹ = (4 : ℂ)⁻¹ by
      field_simp [Complex.ofReal_ne_zero.mpr hβ.ne']]
  congr 1
  let F : ℤ → ℂ := fun k ↦
    let s' : ℝ := (k : ℝ) + ((s : ℝ) - 1) / 2
    TemperedDistribution.delta (P₁ + s' * β⁻¹) ψ +
      TemperedDistribution.delta (P₁ - s' * β⁻¹) ψ +
      TemperedDistribution.delta (-P₁ + s' * β⁻¹) ψ +
      TemperedDistribution.delta (-P₁ - s' * β⁻¹) ψ
  have hvanish (k : ℤ) (hk : s ≤ 0 ∨ ((s : ℝ) - 1) / 2 < |(k : ℝ) + ((s : ℝ) - 1) / 2|) :
      F k = 0 := by
    dsimp only [F]; simp only [TemperedDistribution.delta_apply]
    let s' : ℝ := (k : ℝ) + ((s : ℝ) - 1) / 2
    have h0 (ε₁ ε₂ : ℂ) (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1) (P₂ : ℝ)
        (hP₂ : (P₂ : ℂ) = ε₁ * (P₁ : ℂ) + ε₂ * ((s' : ℂ) * ((β⁻¹ : ℝ) : ℂ))) : ψ P₂ = 0 := by
      rw [hψ P₂, threePointDiag_kacMomentum_one_eq_zero hβ (P₁ : ℂ) (P₂ : ℂ) s k hε₁ hε₂ hP₂ hk,
        zero_mul]
    rw [h0 1 1 (Or.inl rfl) (Or.inl rfl) _ (by dsimp only [s']; push_cast; ring),
      h0 1 (-1) (Or.inl rfl) (Or.inr rfl) _ (by dsimp only [s']; push_cast; ring),
      h0 (-1) 1 (Or.inr rfl) (Or.inl rfl) _ (by dsimp only [s']; push_cast; ring),
      h0 (-1) (-1) (Or.inr rfl) (Or.inr rfl) _ (by dsimp only [s']; push_cast; ring)]
    ring
  by_cases hs : s ≤ 0
  · have hF0' (k : ℤ) :
        ψ (P₁ + ((k : ℝ) + ((s : ℝ) - 1) / 2) * β⁻¹) +
          ψ (P₁ - ((k : ℝ) + ((s : ℝ) - 1) / 2) * β⁻¹) +
          ψ (-P₁ + ((k : ℝ) + ((s : ℝ) - 1) / 2) * β⁻¹) +
          ψ (-P₁ - ((k : ℝ) + ((s : ℝ) - 1) / 2) * β⁻¹) = 0 := by
      simpa only [F, TemperedDistribution.delta_apply] using hvanish k (Or.inl hs)
    simp [hF0', Int.toNat_of_nonpos hs]
  · have hs_toNat : (s.toNat : ℤ) = s := Int.toNat_of_nonneg (lt_of_not_ge hs).le
    let Sfin : Finset ℤ := Finset.Icc (-(s - 1)) 0
    have htsum_eq : (∑' k : ℤ, F k) = ∑ k ∈ Sfin, F k := by
      refine tsum_eq_sum fun k hkS ↦ hvanish k (Or.inr ?_)
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hkS
      rcases hkS with hlt | hgt
      · have hk_le : (k : ℝ) ≤ -(s : ℝ) := by exact_mod_cast (by omega : k ≤ -s)
        exact lt_abs.mpr (Or.inr (by linarith))
      · have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
        exact lt_abs.mpr (Or.inl (by linarith))
    rw [htsum_eq]
    refine (Finset.sum_nbij (i := fun m : Fin s.toNat ↦ ((m : ℤ) - (s - 1))) ?_ ?_ ?_ ?_).symm
    · intro m _
      dsimp only [Sfin]; rw [Finset.mem_Icc]
      have hm_lt : (m : ℤ) < (s.toNat : ℤ) := Int.ofNat_lt.mpr m.isLt
      omega
    · intro m₁ _ m₂ _ h
      exact Fin.ext (Int.ofNat.inj (by linear_combination h : ((m₁ : ℕ) : ℤ) = ((m₂ : ℕ) : ℤ)))
    · intro k hkS
      dsimp only [Sfin] at hkS; rw [Finset.mem_coe, Finset.mem_Icc] at hkS
      refine ⟨⟨(k + (s - 1)).toNat, by omega⟩, Finset.mem_univ _, ?_⟩
      dsimp only; omega
    · intro m _
      dsimp only [F]; simp only [TemperedDistribution.delta_apply]
      rw [show ((((m : ℤ) - (s - 1) : ℤ) : ℝ) + ((s : ℝ) - 1) / 2) =
        (m : ℝ) - ((s : ℝ) - 1) / 2 by push_cast; ring]

/-- Corollary of `hatC_kacMomentum_one_apply`: when `s ≤ 0`, the truncated sum vanishes
identically. -/
theorem hatC_kacMomentum_one_apply_nonpos (β : ℝ) (hβ : 0 < β) (hnl : IsNonLiouville (β ^ 2))
    (P₁ : ℝ) {s : ℤ} (hs : s ≤ 0) (ψ : 𝓢(ℝ, ℂ)) (η : ℝ → ℂ)
    (hψ : ∀ P₂ : ℝ,
      ψ P₂ = threePointDiag β (P₁ : ℂ) (P₂ : ℂ) (kacMomentum (β : ℂ) 1 (s : ℂ)) * η P₂) :
    (β : ℂ) * diagDistrib β hβ hnl P₁ (kacMomentumReal β 1 s) ψ = 0 := by
  rw [hatC_kacMomentum_one_apply β hβ hnl P₁ s ψ η hψ, Int.toNat_of_nonpos hs]; simp

/-! ### 6. Momentum shift equations (Eqs. (4.27)–(4.28)) -/

/-- Periodicity of `diagDistrib` under shifting by `β⁻¹` (Eq. (4.27)). -/
theorem diagDistrib_add_inv (β : ℝ) (hβ : 0 < β) (hnl : IsNonLiouville (β ^ 2)) (P₁ P₂ : ℝ) :
    diagDistrib β hβ hnl (P₁ + β⁻¹) P₂ = diagDistrib β hβ hnl P₁ P₂ := by
  ext φ
  simp only [diagDistrib_apply]
  refine tsum_congr fun n ↦ ?_
  have harg : 2 * Real.pi * (n : ℂ) * (β : ℂ) * ((P₁ + β⁻¹ : ℝ) : ℂ) =
      2 * Real.pi * (n : ℂ) * (β : ℂ) * (P₁ : ℂ) + (n : ℂ) * (2 * Real.pi) := by
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr hβ.ne']
  rw [harg, Complex.cos_add_int_mul_two_pi]

/-- Half-`β` shift equation for `diagDistrib` (Eq. (4.28)):
`φ_{P₁ + β/2, P₂, ·} + φ_{P₁ - β/2, P₂, ·}` equals a half-integer Dirac comb over `±P₁ ± P₂`. -/
theorem diagDistrib_add_sub_half_apply (β : ℝ) (hβ : 0 < β) (hnl : IsNonLiouville (β ^ 2))
    (P₁ P₂ : ℝ) (φ : 𝓢(ℝ, ℂ)) :
    diagDistrib β hβ hnl (P₁ + β / 2) P₂ φ + diagDistrib β hβ hnl (P₁ - β / 2) P₂ φ =
      (4 * (β : ℂ))⁻¹ *
        ∑' k : ℤ,
          (TemperedDistribution.delta (P₁ + P₂ + ((k : ℝ) + 1 / 2) * β⁻¹) φ +
            TemperedDistribution.delta (P₁ + P₂ - ((k : ℝ) + 1 / 2) * β⁻¹) φ +
            TemperedDistribution.delta (P₁ - P₂ + ((k : ℝ) + 1 / 2) * β⁻¹) φ +
            TemperedDistribution.delta (P₁ - P₂ - ((k : ℝ) + 1 / 2) * β⁻¹) φ +
            TemperedDistribution.delta (-P₁ + P₂ + ((k : ℝ) + 1 / 2) * β⁻¹) φ +
            TemperedDistribution.delta (-P₁ + P₂ - ((k : ℝ) + 1 / 2) * β⁻¹) φ +
            TemperedDistribution.delta (-P₁ - P₂ + ((k : ℝ) + 1 / 2) * β⁻¹) φ +
            TemperedDistribution.delta (-P₁ - P₂ - ((k : ℝ) + 1 / 2) * β⁻¹) φ) := by
  have hs_plus := diagDistrib_summable β hβ hnl (P₁ + β / 2) P₂ φ
  have hs_minus := diagDistrib_summable β hβ hnl (P₁ - β / 2) P₂ φ
  rw [diagDistrib_apply, diagDistrib_apply, ← hs_plus.tsum_add hs_minus]
  have hterm (n : ℤ) :
      (-1 : ℂ) ^ n *
          (Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * ((P₁ + β / 2 : ℝ) : ℂ)) *
            Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * (P₂ : ℂ)) /
            Complex.cos (Real.pi * (n : ℂ) * ((β : ℂ) ^ 2))) *
          (∫ P : ℝ, φ P * Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * (P : ℂ))) +
        (-1 : ℂ) ^ n *
          (Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * ((P₁ - β / 2 : ℝ) : ℂ)) *
            Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * (P₂ : ℂ)) /
            Complex.cos (Real.pi * (n : ℂ) * ((β : ℂ) ^ 2))) *
          (∫ P : ℝ, φ P * Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * (P : ℂ))) =
        (-1 : ℂ) ^ (n * 1) *
          Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * ((P₁ + P₂ : ℝ) : ℂ)) *
          ((𝓕 φ ((n : ℝ) * β) + 𝓕 φ (-(n : ℝ) * β)) / 2) +
        (-1 : ℂ) ^ (n * 1) *
          Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * ((P₁ - P₂ : ℝ) : ℂ)) *
          ((𝓕 φ ((n : ℝ) * β) + 𝓕 φ (-(n : ℝ) * β)) / 2) := by
    have hcos_add_sub :
        Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * ((P₁ + β / 2 : ℝ) : ℂ)) +
          Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * ((P₁ - β / 2 : ℝ) : ℂ)) =
          2 * Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * (P₁ : ℂ)) *
            Complex.cos (Real.pi * (n : ℂ) * ((β : ℂ) ^ 2)) := by
      rw [show 2 * Real.pi * (n : ℂ) * (β : ℂ) * ((P₁ + β / 2 : ℝ) : ℂ) =
          2 * Real.pi * (n : ℂ) * (β : ℂ) * (P₁ : ℂ) + Real.pi * (n : ℂ) * ((β : ℂ) ^ 2) by
          push_cast; ring,
        show 2 * Real.pi * (n : ℂ) * (β : ℂ) * ((P₁ - β / 2 : ℝ) : ℂ) =
          2 * Real.pi * (n : ℂ) * (β : ℂ) * (P₁ : ℂ) - Real.pi * (n : ℂ) * ((β : ℂ) ^ 2) by
          push_cast; ring,
        Complex.cos_add, Complex.cos_sub]
      ring
    have htwo_cos :
        2 * Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * (P₁ : ℂ)) *
            Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * (P₂ : ℂ)) =
          Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * ((P₁ + P₂ : ℝ) : ℂ)) +
            Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * ((P₁ - P₂ : ℝ) : ℂ)) := by
      rw [show 2 * Real.pi * (n : ℂ) * (β : ℂ) * ((P₁ + P₂ : ℝ) : ℂ) =
          2 * Real.pi * (n : ℂ) * (β : ℂ) * (P₁ : ℂ) +
            2 * Real.pi * (n : ℂ) * (β : ℂ) * (P₂ : ℂ) by push_cast; ring,
        show 2 * Real.pi * (n : ℂ) * (β : ℂ) * ((P₁ - P₂ : ℝ) : ℂ) =
          2 * Real.pi * (n : ℂ) * (β : ℂ) * (P₁ : ℂ) -
            2 * Real.pi * (n : ℂ) * (β : ℂ) * (P₂ : ℂ) by push_cast; ring,
        Complex.cos_add, Complex.cos_sub]
      ring
    have hint :
        (∫ P : ℝ, φ P * Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * (P : ℂ))) =
          (𝓕 φ ((n : ℝ) * β) + 𝓕 φ (-(n : ℝ) * β)) / 2 := by
      have h0 := integral_mul_cos_eq_fourier φ ((n : ℝ) * β)
      rw [show -((n : ℝ) * β) = -(n : ℝ) * β by ring] at h0
      rw [show (2 : ℂ) * Real.pi * (n : ℂ) * (β : ℂ) =
        2 * Real.pi * (((n : ℝ) * β : ℝ) : ℂ) by push_cast; ring, h0]
    rw [hint, ← add_mul]
    have hcoeff :
        (-1 : ℂ) ^ n *
            (Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * ((P₁ + β / 2 : ℝ) : ℂ)) *
              Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * (P₂ : ℂ)) /
              Complex.cos (Real.pi * (n : ℂ) * ((β : ℂ) ^ 2))) +
          (-1 : ℂ) ^ n *
            (Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * ((P₁ - β / 2 : ℝ) : ℂ)) *
              Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * (P₂ : ℂ)) /
              Complex.cos (Real.pi * (n : ℂ) * ((β : ℂ) ^ 2))) =
          (-1 : ℂ) ^ (n * 1) *
            (Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * ((P₁ + P₂ : ℝ) : ℂ)) +
              Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * ((P₁ - P₂ : ℝ) : ℂ))) := by
      calc _ = (-1 : ℂ) ^ n *
            ((Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * ((P₁ + β / 2 : ℝ) : ℂ)) +
              Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * ((P₁ - β / 2 : ℝ) : ℂ))) *
              Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * (P₂ : ℂ))) /
            Complex.cos (Real.pi * (n : ℂ) * ((β : ℂ) ^ 2)) := by ring
        _ = (-1 : ℂ) ^ n *
            (2 * Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * (P₁ : ℂ)) *
              Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * (P₂ : ℂ))) *
            (Complex.cos (Real.pi * (n : ℂ) * ((β : ℂ) ^ 2)) /
              Complex.cos (Real.pi * (n : ℂ) * ((β : ℂ) ^ 2))) := by rw [hcos_add_sub]; ring
        _ = _ := by rw [div_self (complex_cos_pi_mul_sq_ne_zero hnl n), mul_one, htwo_cos, mul_one]
    rw [hcoeff]; ring
  simp_rw [hterm]
  rw [(summable_fourier_pair_cos φ hβ (P₁ + P₂) 1).tsum_add
      (summable_fourier_pair_cos φ hβ (P₁ - P₂) 1),
    tsum_fourier_pair_mul_cos_eq φ hβ (P₁ + P₂) (1 / 2) 1 (by norm_num),
    tsum_fourier_pair_mul_cos_eq φ hβ (P₁ - P₂) (1 / 2) 1 (by norm_num), ← mul_add]
  congr 1
  have hs_a : Summable fun k : ℤ ↦
      TemperedDistribution.delta (P₁ + P₂ + ((k : ℝ) + 1 / 2) * β⁻¹) φ +
        TemperedDistribution.delta (P₁ + P₂ - ((k : ℝ) + 1 / 2) * β⁻¹) φ +
        TemperedDistribution.delta (-(P₁ + P₂) + ((k : ℝ) + 1 / 2) * β⁻¹) φ +
        TemperedDistribution.delta (-(P₁ + P₂) - ((k : ℝ) + 1 / 2) * β⁻¹) φ := by
    simpa only [add_assoc] using
      (summable_delta_pair φ hβ (P₁ + P₂) (1 / 2)).add
        (summable_delta_pair φ hβ (-(P₁ + P₂)) (1 / 2))
  have hs_b : Summable fun k : ℤ ↦
      TemperedDistribution.delta (P₁ - P₂ + ((k : ℝ) + 1 / 2) * β⁻¹) φ +
        TemperedDistribution.delta (P₁ - P₂ - ((k : ℝ) + 1 / 2) * β⁻¹) φ +
        TemperedDistribution.delta (-(P₁ - P₂) + ((k : ℝ) + 1 / 2) * β⁻¹) φ +
        TemperedDistribution.delta (-(P₁ - P₂) - ((k : ℝ) + 1 / 2) * β⁻¹) φ := by
    simpa only [add_assoc] using
      (summable_delta_pair φ hβ (P₁ - P₂) (1 / 2)).add
        (summable_delta_pair φ hβ (-(P₁ - P₂)) (1 / 2))
  rw [← hs_a.tsum_add hs_b]
  refine tsum_congr fun k ↦ ?_
  rw [show -(P₁ + P₂) = -P₁ - P₂ by ring, show -(P₁ - P₂) = -P₁ + P₂ by ring]
  ring

/-! ### 7. Non-vacuity witnesses -/

/-- Non-vacuity witness: pairing `diagDistrib β hβ hnl 0 (kacMomentumReal β 1 1)` against the
standard Schwartz Gaussian `x ↦ exp (-x^2)` is strictly positive (hence nonzero). -/
theorem diagDistrib_ne_zero_gaussian (β : ℝ) (hβ : 0 < β) (hnl : IsNonLiouville (β ^ 2)) :
    diagDistrib β hβ hnl 0 (kacMomentumReal β 1 1)
      (SchwartzMap.gaussian (V := ℝ) (b := (1 : ℂ)) (by norm_num)) ≠ 0 := by
  let g : 𝓢(ℝ, ℂ) := SchwartzMap.gaussian (V := ℝ) (b := (1 : ℂ)) (by norm_num)
  have hd := diagDistrib_kacMomentum_one_apply β hβ hnl 0 (1 : ℤ) g
  simp only [Int.cast_one] at hd
  change diagDistrib β hβ hnl 0 (kacMomentumReal β 1 1) g ≠ 0
  rw [hd]
  have hterm_re (x : ℝ) : (g x).re = Real.exp (-(x ^ 2)) := by
    simp only [g, SchwartzMap.gaussian_apply, neg_mul, one_mul, Real.norm_eq_abs]
    rw [← Complex.ofReal_pow, sq_abs, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
      Complex.ofReal_re]
  have hs : Summable fun k : ℤ ↦ g ((k : ℝ) * β⁻¹) := by
    simpa only [zero_add] using summable_schwartz_affine_int g hβ 0
  have hsummand (k : ℤ) :
      TemperedDistribution.delta (0 + ((k : ℝ) + ((1 : ℝ) - 1) / 2) * β⁻¹) g +
        TemperedDistribution.delta (0 - ((k : ℝ) + ((1 : ℝ) - 1) / 2) * β⁻¹) g +
        TemperedDistribution.delta (-0 + ((k : ℝ) + ((1 : ℝ) - 1) / 2) * β⁻¹) g +
        TemperedDistribution.delta (-0 - ((k : ℝ) + ((1 : ℝ) - 1) / 2) * β⁻¹) g =
        4 * g ((k : ℝ) * β⁻¹) := by
    have hneg (x : ℝ) : g (-x) = g x := by simp [g, SchwartzMap.gaussian_apply]
    simp only [TemperedDistribution.delta_apply, sub_self, zero_div, add_zero, zero_add,
      zero_sub, neg_zero, hneg]
    ring
  simp_rw [hsummand, tsum_mul_left]
  have hre_sum : Summable fun k : ℤ ↦ Real.exp (-(((k : ℝ) * β⁻¹) ^ 2)) :=
    (Complex.reCLM.summable hs).congr fun k ↦ hterm_re _
  have hsum_pos : 0 < (∑' k : ℤ, g ((k : ℝ) * β⁻¹)).re := by
    rw [show (∑' k : ℤ, g ((k : ℝ) * β⁻¹)).re = ∑' k : ℤ, Real.exp (-(((k : ℝ) * β⁻¹) ^ 2)) by
      simpa only [Complex.reCLM_apply, hterm_re] using Complex.reCLM.map_tsum hs]
    have h0 : (1 : ℝ) ≤ ∑' k : ℤ, Real.exp (-(((k : ℝ) * β⁻¹) ^ 2)) := by
      simpa using hre_sum.le_tsum 0 (fun _ _ ↦ (Real.exp_pos _).le)
    linarith
  have hsum_ne : ∑' k : ℤ, g ((k : ℝ) * β⁻¹) ≠ 0 := fun h0 ↦ by
    rw [h0, Complex.zero_re] at hsum_pos; exact lt_irrefl _ hsum_pos
  rw [← mul_assoc, show (4 * (β : ℂ))⁻¹ * 4 = (β : ℂ)⁻¹ by
    field_simp [Complex.ofReal_ne_zero.mpr hβ.ne']]
  exact mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr hβ.ne')) hsum_ne

/-- Existence witness showing that the standing assumptions `0 < β` and `IsNonLiouville (β ^ 2)`
of `diagDistrib` are jointly inhabited. -/
theorem exists_pos_isNonLiouville_sq : ∃ β : ℝ, 0 < β ∧ IsNonLiouville (β ^ 2) := by
  have hmem : ∃ α ∈ Set.Ioi (0 : ℝ), IsNonLiouville α := by
    by_contra hnone; push Not at hnone
    exact (isOpen_Ioi.measure_pos volume Set.nonempty_Ioi).ne'
      (measure_mono_null (fun α hα ↦ hnone α hα) volume_compl_isNonLiouville_eq_zero)
  rcases hmem with ⟨α, hα_pos, hα_nl⟩
  exact ⟨Real.sqrt α, Real.sqrt_pos.mpr hα_pos, by rwa [Real.sq_sqrt hα_pos.le]⟩

end Papers.arxiv_1909_10784

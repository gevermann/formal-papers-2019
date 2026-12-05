module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jeffrey W. Miller, "Asymptotic normality, concentration, and coverage of generalized posteriors",
arXiv:1907.09611 (v2), https://arxiv.org/abs/1907.09611v2. Original paper copyright (c) 2019-2021
Jeffrey W. Miller, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_1907_09611.Concentration
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Papers.arxiv_1907_09611.DerivativeConvergence
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Bernstein–von Mises theorem and Laplace approximation for generalized posteriors

This module formalizes the deterministic Bernstein–von Mises theorem, asymptotic Laplace
approximation, and `L¹`-rescaled concentration lemma for generalized posteriors
`π_n(θ) = z_n⁻¹ exp(-n f_n(θ)) π(θ)` on `EuclideanSpace ℝ (Fin D)` from Jeffrey W. Miller,
*Asymptotic normality, concentration, and coverage of generalized posteriors*
(`arXiv:1907.09611`, v2), under standard Lean axioms.

## Main declarations
* `posteriorDensity`, `rescaledPosteriorDensity`: Lebesgue posterior density `π_n` and `√n`-rescaled
  posterior density `q_n(x) = π_n(θ_n + x / √n) n^{-D/2}`.
* `posteriorPartitionLIntegral_withDensity_ofReal`, `generalizedPosteriorMeasure_withDensity_eq`,
  `isProbabilityDensity_posteriorDensity`, `map_rescaled_generalizedPosteriorMeasure_eq`: exact
  measure-density bridges between `generalizedPosteriorMeasure` and `volume.withDensity`.
* `tvDist_withDensity_ofReal_le_integral_abs`: `L¹` density difference bound on `tvDist`.
* `tendsto_concentration_of_rescaled_density_l1`: posterior concentration at `θ₀` from `L¹`
  convergence of `√n`-rescaled densities around `θ_n → θ₀`.
* `bvm_and_laplace_of_quadratic_expansion`: deterministic Bernstein–von Mises theorem, Laplace
  approximation, and posterior concentration from local quadratic representations.

## Source correspondence
* `section:BVM`, `section:BVM-proof` (`arXiv:1907.09611v2`).
* `lemma:BVM-implies-concentration` — `tendsto_concentration_of_rescaled_density_l1`.
* `theorem:BVM` (`equation:f_n`, `equation:concentration`, `equation:Laplace`,
  `equation:normality`) — `posteriorDensity`, `rescaledPosteriorDensity`,
  `generalizedPosteriorMeasure_withDensity_eq`, `map_rescaled_generalizedPosteriorMeasure_eq`,
  `tvDist_withDensity_ofReal_le_integral_abs`, `bvm_and_laplace_of_quadratic_expansion`.

## Formalization Notes
None.
-/

public section
noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace Matrix

namespace Papers.arxiv_1907_09611

/-! ### 1. Posterior densities, affine rescaling, and total variation bridges -/

section DensityBridges
variable {D : ℕ}

/-- Normalized generalized posterior density
`π_n(θ) = exp(-n f_n(θ)) π(θ) / ∫ u, exp(-n f_n(u)) π(u)` on `EuclideanSpace ℝ (Fin D)`. -/
def posteriorDensity (π : EuclideanSpace ℝ (Fin D) → ℝ)
    (f_n : ℕ → EuclideanSpace ℝ (Fin D) → ℝ) (n : ℕ) (θ : EuclideanSpace ℝ (Fin D)) : ℝ :=
  Real.exp (-(n : ℝ) * f_n n θ) * π θ / ∫ u, Real.exp (-(n : ℝ) * f_n n u) * π u

theorem posteriorDensity_def (π : EuclideanSpace ℝ (Fin D) → ℝ)
    (f_n : ℕ → EuclideanSpace ℝ (Fin D) → ℝ) (n : ℕ) :
    posteriorDensity π f_n n = fun θ ↦
      Real.exp (-(n : ℝ) * f_n n θ) * π θ / ∫ u, Real.exp (-(n : ℝ) * f_n n u) * π u := by rfl

@[simp, grind =] theorem posteriorDensity_apply (π : EuclideanSpace ℝ (Fin D) → ℝ)
    (f_n : ℕ → EuclideanSpace ℝ (Fin D) → ℝ) (n : ℕ) (θ : EuclideanSpace ℝ (Fin D)) :
    posteriorDensity π f_n n θ =
      Real.exp (-(n : ℝ) * f_n n θ) * π θ / ∫ u, Real.exp (-(n : ℝ) * f_n n u) * π u := by rfl

/-- Rescaled posterior density `q_n(x) = π_n(θ_n + (√n)⁻¹ • x) * n^{-D/2}` of `√n • (θ - θ_n)`
when `θ` has Lebesgue density `posteriorDensity π f_n n`. -/
def rescaledPosteriorDensity (π : EuclideanSpace ℝ (Fin D) → ℝ)
    (f_n : ℕ → EuclideanSpace ℝ (Fin D) → ℝ) (θ_n : ℕ → EuclideanSpace ℝ (Fin D))
    (n : ℕ) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  posteriorDensity π f_n n (θ_n n + (Real.sqrt (n : ℝ))⁻¹ • x) * (n : ℝ) ^ (-(D : ℝ) / 2)

theorem rescaledPosteriorDensity_def (π : EuclideanSpace ℝ (Fin D) → ℝ)
    (f_n : ℕ → EuclideanSpace ℝ (Fin D) → ℝ) (θ_n : ℕ → EuclideanSpace ℝ (Fin D)) (n : ℕ) :
    rescaledPosteriorDensity π f_n θ_n n = fun x ↦
      posteriorDensity π f_n n (θ_n n + (Real.sqrt (n : ℝ))⁻¹ • x) *
        (n : ℝ) ^ (-(D : ℝ) / 2) := by rfl

@[simp, grind =] theorem rescaledPosteriorDensity_apply (π : EuclideanSpace ℝ (Fin D) → ℝ)
    (f_n : ℕ → EuclideanSpace ℝ (Fin D) → ℝ) (θ_n : ℕ → EuclideanSpace ℝ (Fin D))
    (n : ℕ) (x : EuclideanSpace ℝ (Fin D)) :
    rescaledPosteriorDensity π f_n θ_n n x =
      posteriorDensity π f_n n (θ_n n + (Real.sqrt (n : ℝ))⁻¹ • x) *
        (n : ℝ) ^ (-(D : ℝ) / 2) := by rfl

private def scaleCLE {c : ℝ} (hc : c ≠ 0) :
    EuclideanSpace ℝ (Fin D) ≃L[ℝ] EuclideanSpace ℝ (Fin D) where
  toFun x := c • x
  map_add' x y := smul_add c x y
  map_smul' r x := by simp [smul_smul, mul_comm]
  invFun x := c⁻¹ • x
  left_inv x := inv_smul_smul₀ hc x
  right_inv x := smul_inv_smul₀ hc x
  continuous_toFun := continuous_const_smul c
  continuous_invFun := continuous_const_smul c⁻¹

private lemma det_scaleCLE {c : ℝ} (hc : c ≠ 0) :
    LinearMap.det (scaleCLE (D := D) hc : EuclideanSpace ℝ (Fin D) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin D)) = c ^ D := by
  have heq : (scaleCLE (D := D) hc : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] EuclideanSpace ℝ (Fin D)) =
      c • LinearMap.id := by
    ext x i; simp [scaleCLE]
  rw [heq, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]

private lemma inv_sqrt_pow_eq_rpow {n : ℕ} (hn : 1 ≤ n) :
    ((Real.sqrt (n : ℝ)) ^ D)⁻¹ = (n : ℝ) ^ (-(D : ℝ) / 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, ← Real.rpow_neg hn_pos.le]
  congr 1; ring

private lemma sqrt_pow_eq_rpow {n : ℕ} (hn : 1 ≤ n) :
    (Real.sqrt (n : ℝ)) ^ D = (n : ℝ) ^ ((D : ℝ) / 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
  congr 1; ring

private lemma map_add_inv_sqrt_smul_volume (θ₀ : EuclideanSpace ℝ (Fin D)) {n : ℕ} (hn : 1 ≤ n) :
    (volume : Measure (EuclideanSpace ℝ (Fin D))).map
        (fun x ↦ θ₀ + (Real.sqrt (n : ℝ))⁻¹ • x) =
      ENNReal.ofReal ((n : ℝ) ^ ((D : ℝ) / 2)) • volume := by
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hinv_ne : (Real.sqrt (n : ℝ))⁻¹ ≠ 0 := inv_ne_zero hsqrt_pos.ne'
  let B := scaleCLE (D := D) hinv_ne
  have hfun : (fun x : EuclideanSpace ℝ (Fin D) ↦ θ₀ + (Real.sqrt (n : ℝ))⁻¹ • x) =
      fun x ↦ θ₀ + B x := by
    ext x i; simp [B, scaleCLE]
  rw [hfun, Measure.map_affine_addHaar_eq_smul volume B θ₀, det_scaleCLE hinv_ne, inv_pow,
    inv_inv, abs_of_pos (pow_pos hsqrt_pos D), sqrt_pow_eq_rpow hn]

private lemma integrable_comp_add_inv_sqrt_smul_iff {φ : EuclideanSpace ℝ (Fin D) → ℝ}
    (θ₀ : EuclideanSpace ℝ (Fin D)) {n : ℕ} (hn : 1 ≤ n) :
    Integrable (fun x ↦ φ (θ₀ + (Real.sqrt (n : ℝ))⁻¹ • x)) volume ↔ Integrable φ volume := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hinv_ne : (Real.sqrt (n : ℝ))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hn_pos).ne'
  let e : EuclideanSpace ℝ (Fin D) ≃ᵐ EuclideanSpace ℝ (Fin D) :=
    (scaleCLE (D := D) hinv_ne).toHomeomorph.toMeasurableEquiv.trans (MeasurableEquiv.addLeft θ₀)
  have hc_pos : 0 < ENNReal.ofReal ((n : ℝ) ^ ((D : ℝ) / 2)) :=
    ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hn_pos _)
  have he_eq : (e : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)) =
      fun x ↦ θ₀ + (Real.sqrt (n : ℝ))⁻¹ • x := by
    ext x i; simp [e, scaleCLE]
  have he_fun : (fun x ↦ φ (θ₀ + (Real.sqrt (n : ℝ))⁻¹ • x)) = φ ∘ e := by
    rw [he_eq]; rfl
  rw [he_fun, ← e.measurableEmbedding.integrable_map_iff, he_eq,
    map_add_inv_sqrt_smul_volume θ₀ hn,
    integrable_smul_measure hc_pos.ne' ENNReal.ofReal_ne_top]

private lemma integral_comp_add_inv_sqrt_smul (φ : EuclideanSpace ℝ (Fin D) → ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin D)) {n : ℕ} (hn : 1 ≤ n) :
    (∫ x, φ (θ₀ + (Real.sqrt (n : ℝ))⁻¹ • x)) = (n : ℝ) ^ ((D : ℝ) / 2) * ∫ θ, φ θ := by
  have hinv_ne : (Real.sqrt (n : ℝ))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  let e : EuclideanSpace ℝ (Fin D) ≃ᵐ EuclideanSpace ℝ (Fin D) :=
    (scaleCLE (D := D) hinv_ne).toHomeomorph.toMeasurableEquiv.trans (MeasurableEquiv.addLeft θ₀)
  have he_eq : (e : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)) =
      fun x ↦ θ₀ + (Real.sqrt (n : ℝ))⁻¹ • x := by
    ext x i; simp [e, scaleCLE]
  have hmap := e.measurableEmbedding.integral_map φ (μ := volume)
  rw [he_eq, map_add_inv_sqrt_smul_volume θ₀ hn, integral_smul_measure,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (Nat.cast_nonneg n) _), smul_eq_mul] at hmap
  exact hmap.symm

private lemma setIntegral_ball_comp_add_inv_sqrt_smul (φ : EuclideanSpace ℝ (Fin D) → ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin D)) {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} :
    (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin D)) δ,
        φ (θ₀ + (Real.sqrt (n : ℝ))⁻¹ • x) * (n : ℝ) ^ (-(D : ℝ) / 2)) =
      ∫ θ in Metric.ball θ₀ (δ / Real.sqrt (n : ℝ)), φ θ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hind : (fun x ↦ (Metric.ball (0 : EuclideanSpace ℝ (Fin D)) δ).indicator
      (fun y ↦ φ (θ₀ + (Real.sqrt (n : ℝ))⁻¹ • y)) x) =
      fun x ↦ (Metric.ball θ₀ (δ / Real.sqrt (n : ℝ))).indicator φ
        (θ₀ + (Real.sqrt (n : ℝ))⁻¹ • x) := funext fun x ↦ by
    have hmem : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin D)) δ ↔
        θ₀ + (Real.sqrt (n : ℝ))⁻¹ • x ∈ Metric.ball θ₀ (δ / Real.sqrt (n : ℝ)) := by
      rw [Metric.mem_ball, Metric.mem_ball, dist_zero_right, dist_eq_norm, add_sub_cancel_left,
        norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsqrt_pos.le), inv_mul_eq_div,
        div_lt_div_iff_of_pos_right hsqrt_pos]
    by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin D)) δ
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hmem.mp hx)]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hmem.mpr hx)]
  rw [integral_mul_const, ← integral_indicator measurableSet_ball, hind,
    integral_comp_add_inv_sqrt_smul _ θ₀ hn, integral_indicator measurableSet_ball,
    mul_right_comm, ← Real.rpow_add hn_pos,
    show (D : ℝ) / 2 + -(D : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_mul]

/-- Partition integral formula for a Lebesgue prior density `π`: when `0 ≤ π` and
`θ ↦ exp(-n f_n(θ)) π(θ)` is integrable, `posteriorPartitionLIntegral` equals `ENNReal.ofReal` of
the Lebesgue partition integral. -/
theorem posteriorPartitionLIntegral_withDensity_ofReal {π : EuclideanSpace ℝ (Fin D) → ℝ}
    (hπ_meas : Measurable π) (hπ_nn : ∀ θ, 0 ≤ π θ)
    {f_n : ℕ → EuclideanSpace ℝ (Fin D) → ℝ} {n : ℕ} (hf_meas : Measurable (f_n n))
    (hint : Integrable (fun θ ↦ Real.exp (-(n : ℝ) * f_n n θ) * π θ) volume) :
    posteriorPartitionLIntegral (volume.withDensity fun θ ↦ ENNReal.ofReal (π θ)) f_n n =
      ENNReal.ofReal (∫ θ, Real.exp (-(n : ℝ) * f_n n θ) * π θ) := by
  rw [posteriorPartitionLIntegral_def,
    lintegral_withDensity_eq_lintegral_mul volume (by fun_prop) (by fun_prop)]
  have hcongr : (∫⁻ a, ((fun θ ↦ ENNReal.ofReal (π θ)) *
      fun θ ↦ ENNReal.ofReal (Real.exp (-(n : ℝ) * f_n n θ))) a) =
      ∫⁻ θ, ENNReal.ofReal (Real.exp (-(n : ℝ) * f_n n θ) * π θ) := by
    refine lintegral_congr fun θ ↦ ?_
    simp only [Pi.mul_apply, ← ENNReal.ofReal_mul (hπ_nn θ), mul_comm]
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun θ ↦ mul_nonneg (Real.exp_nonneg _) (hπ_nn θ))]

/-- Exact measure-density bridge identifying `generalizedPosteriorMeasure` for a Lebesgue prior
density `π` with `volume.withDensity (ENNReal.ofReal ∘ posteriorDensity π f_n n)` whenever the
partition integral is integrable and strictly positive. -/
theorem generalizedPosteriorMeasure_withDensity_eq {π : EuclideanSpace ℝ (Fin D) → ℝ}
    (hπ_meas : Measurable π) (hπ_nn : ∀ θ, 0 ≤ π θ)
    {f_n : ℕ → EuclideanSpace ℝ (Fin D) → ℝ} {n : ℕ} (hf_meas : Measurable (f_n n))
    (hint : Integrable (fun θ ↦ Real.exp (-(n : ℝ) * f_n n θ) * π θ) volume)
    (hz_pos : 0 < ∫ θ, Real.exp (-(n : ℝ) * f_n n θ) * π θ) :
    generalizedPosteriorMeasure (volume.withDensity fun θ ↦ ENNReal.ofReal (π θ)) f_n n =
      volume.withDensity (fun θ ↦ ENNReal.ofReal (posteriorDensity π f_n n θ)) := by
  rw [generalizedPosteriorMeasure_def,
    posteriorPartitionLIntegral_withDensity_ofReal hπ_meas hπ_nn hf_meas hint,
    ← withDensity_mul volume (by fun_prop) (by fun_prop), ← ENNReal.ofReal_inv_of_pos hz_pos,
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
  simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, posteriorDensity_apply]
  rw [← ENNReal.ofReal_mul (hπ_nn θ), ← ENNReal.ofReal_mul (inv_nonneg.mpr hz_pos.le)]
  congr 1; ring

/-- Under nonnegativity of `π` and a strictly positive, integrable partition integral,
`posteriorDensity π f_n n` is a Lebesgue probability density and agrees on every measurable set `s`
with `(generalizedPosteriorMeasure ...).real s`. -/
theorem isProbabilityDensity_posteriorDensity {π : EuclideanSpace ℝ (Fin D) → ℝ}
    (hπ_meas : Measurable π) (hπ_nn : ∀ θ, 0 ≤ π θ)
    {f_n : ℕ → EuclideanSpace ℝ (Fin D) → ℝ} {n : ℕ} (hf_meas : Measurable (f_n n))
    (hint : Integrable (fun θ ↦ Real.exp (-(n : ℝ) * f_n n θ) * π θ) volume)
    (hz_pos : 0 < ∫ θ, Real.exp (-(n : ℝ) * f_n n θ) * π θ) :
    (∀ θ, 0 ≤ posteriorDensity π f_n n θ) ∧ Integrable (posteriorDensity π f_n n) volume ∧
      (∫ θ, posteriorDensity π f_n n θ = 1) ∧
      ∀ {s : Set (EuclideanSpace ℝ (Fin D))}, MeasurableSet s →
        (generalizedPosteriorMeasure (volume.withDensity fun θ ↦ ENNReal.ofReal (π θ))
          f_n n).real s = ∫ θ in s, posteriorDensity π f_n n θ := by
  have hnn : ∀ θ, 0 ≤ posteriorDensity π f_n n θ := fun θ ↦
    div_nonneg (mul_nonneg (Real.exp_nonneg _) (hπ_nn θ)) hz_pos.le
  have hint_post : Integrable (posteriorDensity π f_n n) volume := hint.div_const _
  refine ⟨hnn, hint_post, ?_, fun {s} hs ↦ ?_⟩
  · simp only [posteriorDensity_apply]; rw [integral_div, div_self hz_pos.ne']
  · rw [generalizedPosteriorMeasure_withDensity_eq hπ_meas hπ_nn hf_meas hint hz_pos,
      measureReal_def, withDensity_apply _ hs,
      ← ofReal_integral_eq_lintegral_ofReal hint_post.integrableOn
        (Filter.Eventually.of_forall hnn),
      ENNReal.toReal_ofReal (integral_nonneg hnn)]

/-- Exact rescaled measure-density bridge: for `1 ≤ n` and finite strictly positive partition
integral, pushing `generalizedPosteriorMeasure` forward along `θ ↦ √n • (θ - θ_n n)` yields
`volume.withDensity (ENNReal.ofReal ∘ rescaledPosteriorDensity π f_n θ_n n)`. -/
theorem map_rescaled_generalizedPosteriorMeasure_eq {π : EuclideanSpace ℝ (Fin D) → ℝ}
    (hπ_meas : Measurable π) (hπ_nn : ∀ θ, 0 ≤ π θ)
    {f_n : ℕ → EuclideanSpace ℝ (Fin D) → ℝ} (θ_n : ℕ → EuclideanSpace ℝ (Fin D))
    {n : ℕ} (hn : 1 ≤ n) (hf_meas : Measurable (f_n n))
    (hint : Integrable (fun θ ↦ Real.exp (-(n : ℝ) * f_n n θ) * π θ) volume)
    (hz_pos : 0 < ∫ θ, Real.exp (-(n : ℝ) * f_n n θ) * π θ) :
    (generalizedPosteriorMeasure (volume.withDensity fun θ ↦ ENNReal.ofReal (π θ)) f_n n).map
        (fun θ ↦ Real.sqrt (n : ℝ) • (θ - θ_n n)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (rescaledPosteriorDensity π f_n θ_n n x)) := by
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  let A := scaleCLE (D := D) hsqrt_pos.ne'
  set c : EuclideanSpace ℝ (Fin D) := -(Real.sqrt (n : ℝ) • θ_n n)
  have hmap_eq : (fun θ : EuclideanSpace ℝ (Fin D) ↦ Real.sqrt (n : ℝ) • (θ - θ_n n)) =
      fun θ ↦ c + A θ := by
    ext θ i; simp [c, A, scaleCLE, sub_eq_add_neg]; ring
  have hsymm : ∀ x : EuclideanSpace ℝ (Fin D),
      A.symm (x - c) = θ_n n + (Real.sqrt (n : ℝ))⁻¹ • x := fun x ↦ by
    change (Real.sqrt (n : ℝ))⁻¹ • (x - -(Real.sqrt (n : ℝ) • θ_n n)) =
      θ_n n + (Real.sqrt (n : ℝ))⁻¹ • x
    rw [sub_neg_eq_add, smul_add, smul_smul, inv_mul_cancel₀ hsqrt_pos.ne', one_smul, add_comm]
  rw [generalizedPosteriorMeasure_withDensity_eq hπ_meas hπ_nn hf_meas hint hz_pos, hmap_eq,
    Measure.map_affine_withDensity volume A c, det_scaleCLE hsqrt_pos.ne',
    abs_of_pos (inv_pos.mpr (pow_pos hsqrt_pos D)), inv_sqrt_pow_eq_rpow hn]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [hsymm x, ← ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg n) _), mul_comm,
    rescaledPosteriorDensity_apply]

/-- Upper bound on total variation distance `tvDist` between two `μ.withDensity` measures in terms
of the `L¹` norm of their nonnegative density difference. -/
theorem tvDist_withDensity_ofReal_le_integral_abs {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {p q : α → ℝ} (hp_int : Integrable p μ) (hq_int : Integrable q μ)
    (hp_nn : ∀ x, 0 ≤ p x) (hq_nn : ∀ x, 0 ≤ q x) :
    tvDist (μ.withDensity fun x ↦ ENNReal.ofReal (p x))
      (μ.withDensity fun x ↦ ENNReal.ofReal (q x)) ≤ ∫ x, |p x - q x| ∂μ := by
  set μ_p := μ.withDensity fun x ↦ ENNReal.ofReal (p x)
  set μ_q := μ.withDensity fun x ↦ ENNReal.ofReal (q x)
  have hfin_p : IsFiniteMeasure μ_p := isFiniteMeasure_withDensity <| by
    rw [← ofReal_integral_eq_lintegral_ofReal hp_int (Filter.Eventually.of_forall hp_nn)]
    exact ENNReal.ofReal_ne_top
  have hfin_q : IsFiniteMeasure μ_q := isFiniteMeasure_withDensity <| by
    rw [← ofReal_integral_eq_lintegral_ofReal hq_int (Filter.Eventually.of_forall hq_nn)]
    exact ENNReal.ofReal_ne_top
  have hpos_pq : Integrable (fun x ↦ max (p x - q x) 0) μ := (hp_int.sub hq_int).pos_part
  set c : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (max (p x - q x) 0) ∂μ
  set d : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (max (q x - p x) 0) ∂μ
  have hetv : etvDist μ_p μ_q ≤ c + d := by
    refine etvDist_le_of_forall_le_add (fun A hA ↦ ?_) (fun A hA ↦ ?_)
    · rw [withDensity_apply _ hA, withDensity_apply _ hA]
      calc ∫⁻ x in A, ENNReal.ofReal (p x) ∂μ
          ≤ ∫⁻ x in A, (ENNReal.ofReal (q x) + ENNReal.ofReal (max (p x - q x) 0)) ∂μ :=
            setLIntegral_mono' hA fun x _ ↦ by
              rw [← ENNReal.ofReal_add (hq_nn x) (le_max_right _ _)]
              exact ENNReal.ofReal_le_ofReal (by linarith [le_max_left (p x - q x) 0])
        _ = (∫⁻ x in A, ENNReal.ofReal (q x) ∂μ) +
              ∫⁻ x in A, ENNReal.ofReal (max (p x - q x) 0) ∂μ :=
            lintegral_add_left' hq_int.aemeasurable.ennreal_ofReal.restrict _
        _ ≤ (∫⁻ x in A, ENNReal.ofReal (q x) ∂μ) + c :=
            add_le_add_right (setLIntegral_le_lintegral A
              fun x ↦ ENNReal.ofReal (max (p x - q x) 0)) _
    · rw [withDensity_apply _ hA, withDensity_apply _ hA]
      calc ∫⁻ x in A, ENNReal.ofReal (q x) ∂μ
          ≤ ∫⁻ x in A, (ENNReal.ofReal (p x) + ENNReal.ofReal (max (q x - p x) 0)) ∂μ :=
            setLIntegral_mono' hA fun x _ ↦ by
              rw [← ENNReal.ofReal_add (hp_nn x) (le_max_right _ _)]
              exact ENNReal.ofReal_le_ofReal (by linarith [le_max_left (q x - p x) 0])
        _ = (∫⁻ x in A, ENNReal.ofReal (p x) ∂μ) +
              ∫⁻ x in A, ENNReal.ofReal (max (q x - p x) 0) ∂μ :=
            lintegral_add_left' hp_int.aemeasurable.ennreal_ofReal.restrict _
        _ ≤ (∫⁻ x in A, ENNReal.ofReal (p x) ∂μ) + d :=
            add_le_add_right (setLIntegral_le_lintegral A
              fun x ↦ ENNReal.ofReal (max (q x - p x) 0)) _
  have hcd_eq : c + d = ENNReal.ofReal (∫ x, |p x - q x| ∂μ) := by
    have habs_int : Integrable (fun x ↦ |p x - q x|) μ := (hp_int.sub hq_int).abs
    rw [ofReal_integral_eq_lintegral_ofReal habs_int
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _),
      ← lintegral_add_left' hpos_pq.aemeasurable.ennreal_ofReal]
    refine lintegral_congr fun x ↦ ?_
    rw [← ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _)]
    congr 1
    rcases le_total (p x) (q x) with hle | hge
    · rw [max_eq_right (by linarith), max_eq_left (by linarith), abs_of_nonpos (by linarith)]; ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith), abs_of_nonneg (by linarith)]; ring
  rw [← ofReal_tvDist μ_p μ_q, hcd_eq] at hetv
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ abs_nonneg _)).mp hetv

end DensityBridges

/-! ### 2. Concentration from `L¹` convergence of `√n`-rescaled densities -/

section RescaledConcentration

/-- If `θ_n → θ₀` in `EuclideanSpace ℝ (Fin D)`, `π_n n` is eventually a Lebesgue probability
density, `q` is a Lebesgue probability density, and the `√n`-rescaled densities
`q_n n x = π_n n (θ_n n + (√n)⁻¹ • x) * n^{-D/2}` converge in `L¹` to `q`, then `π_n` concentrates
on every open ball `Metric.ball θ₀ ε`. -/
theorem tendsto_concentration_of_rescaled_density_l1 {D : ℕ}
    {θ_n : ℕ → EuclideanSpace ℝ (Fin D)} {θ₀ : EuclideanSpace ℝ (Fin D)}
    (hθ : Tendsto θ_n atTop (𝓝 θ₀))
    {π_n : ℕ → EuclideanSpace ℝ (Fin D) → ℝ}
    (hπ_n : ∀ᶠ n in atTop, (∀ θ, 0 ≤ π_n n θ) ∧ Integrable (π_n n) volume ∧ ∫ θ, π_n n θ = 1)
    {q : EuclideanSpace ℝ (Fin D) → ℝ}
    (hq : (∀ x, 0 ≤ q x) ∧ Integrable q volume ∧ ∫ x, q x = 1)
    (hl1 : Tendsto (fun n ↦
      ∫ x, |π_n n (θ_n n + (Real.sqrt (n : ℝ))⁻¹ • x) * (n : ℝ) ^ (-(D : ℝ) / 2) - q x|)
      atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n ↦ ∫ θ in Metric.ball θ₀ ε, π_n n θ) atTop (𝓝 1) := by
  rcases hq with ⟨hq_nn, hq_int, hq_one⟩
  intro ε hε
  refine Metric.tendsto_nhds.mpr fun η hη ↦ ?_
  have hball_lim : Tendsto (fun k : ℕ ↦
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin D)) ((k : ℝ) + 1), q x) atTop (𝓝 1) := by
    rw [show (fun k : ℕ ↦ ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin D)) ((k : ℝ) + 1), q x) =
        fun k : ℕ ↦ ∫ x, (Metric.ball (0 : EuclideanSpace ℝ (Fin D)) ((k : ℝ) + 1)).indicator q x
        from funext fun _ ↦ (integral_indicator measurableSet_ball).symm, ← hq_one]
    refine tendsto_integral_of_dominated_convergence q
      (fun _ ↦ hq_int.aestronglyMeasurable.indicator measurableSet_ball) hq_int
      (fun _ ↦ Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ hq_nn _) x)]
        exact Set.indicator_le_self' (fun _ _ ↦ hq_nn _) x)
      (Filter.Eventually.of_forall fun x ↦ tendsto_const_nhds.congr' ?_)
    obtain ⟨K, hK⟩ := exists_nat_gt ‖x‖
    filter_upwards [eventually_ge_atTop K] with k hk
    rw [Set.indicator_of_mem (Metric.mem_ball.mpr (by
      rw [dist_zero_right]; linarith [show (K : ℝ) ≤ (k : ℝ) from Nat.cast_le.mpr hk]))]
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hball_lim (η / 2) (half_pos hη)
  set δ : ℝ := (K : ℝ) + 1
  have hδ_pos : 0 < δ := by positivity
  have hq_ball : 1 - η / 2 < ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin D)) δ, q x := by
    have hd := hK K le_rfl
    rw [Real.dist_eq] at hd
    linarith [(abs_lt.mp hd).1]
  have hrad_zero : Tendsto (fun n : ℕ ↦ δ / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 1, hπ_n,
    Metric.tendsto_nhds.mp hθ (ε / 2) (half_pos hε),
    Metric.tendsto_nhds.mp hrad_zero (ε / 2) (half_pos hε),
    Metric.tendsto_nhds.mp hl1 (η / 2) (half_pos hη)]
    with n hn1 ⟨hπ_nn, hπ_int, hπ_one⟩ hθ_dist hrad_lt hl1_lt
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn1)
  set q_n : EuclideanSpace ℝ (Fin D) → ℝ := fun x ↦
    π_n n (θ_n n + (Real.sqrt (n : ℝ))⁻¹ • x) * (n : ℝ) ^ (-(D : ℝ) / 2)
  have hqn_int : Integrable q_n volume :=
    ((integrable_comp_add_inv_sqrt_smul_iff (θ_n n) hn1).mpr hπ_int).mul_const _
  have hsub_ball : Metric.ball (θ_n n) (δ / Real.sqrt (n : ℝ)) ⊆ Metric.ball θ₀ ε := fun θ hθ_m ↦ by
    rw [Metric.mem_ball] at hθ_m ⊢
    rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos hδ_pos hsqrt_pos)] at hrad_lt
    linarith [dist_triangle θ (θ_n n) θ₀]
  have hball_le : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin D)) δ, q_n x ≤
      ∫ θ in Metric.ball θ₀ ε, π_n n θ := by
    rw [setIntegral_ball_comp_add_inv_sqrt_smul (π_n n) (θ_n n) hn1]
    exact setIntegral_mono_set hπ_int.integrableOn (Filter.Eventually.of_forall hπ_nn)
      hsub_ball.eventuallySubset
  have hupper : ∫ θ in Metric.ball θ₀ ε, π_n n θ ≤ 1 := by
    conv_rhs => rw [← hπ_one, ← setIntegral_univ]
    exact setIntegral_mono_set hπ_int.integrableOn (Filter.Eventually.of_forall hπ_nn)
      (subset_univ _).eventuallySubset
  have hl1_val : ∫ x, |q_n x - q x| < η / 2 := by
    simpa [Real.dist_eq, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] using hl1_lt
  have hdiff_ball : |(∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin D)) δ, q_n x) -
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin D)) δ, q x| ≤ ∫ x, |q_n x - q x| := by
    rw [← integral_sub hqn_int.integrableOn hq_int.integrableOn, ← Real.norm_eq_abs]
    have hnorm_int : Integrable (fun x ↦ ‖q_n x - q x‖) volume := (hqn_int.sub hq_int).norm
    calc ‖∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin D)) δ, (q_n x - q x)‖
        ≤ ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin D)) δ, ‖q_n x - q x‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x, ‖q_n x - q x‖ := by
          conv_rhs => rw [← setIntegral_univ]
          exact setIntegral_mono_set hnorm_int.integrableOn
            (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            (subset_univ _).eventuallySubset
      _ = ∫ x, |q_n x - q x| := by simp_rw [Real.norm_eq_abs]
  rw [Real.dist_eq, abs_of_nonpos (by linarith)]
  linarith [(abs_le.mp hdiff_ball).1]

end RescaledConcentration

/-! ### 3. Gaussian quadratic integrals, generalized DCT, and `theorem:BVM` -/

section BernsteinVonMisesProof
variable {D : ℕ}

private lemma gaussianPDFReal_inv_eq {A : Matrix (Fin D) (Fin D) ℝ} (hA : A.PosDef)
    (x : EuclideanSpace ℝ (Fin D)) :
    TauCeti.Probability.multivariateGaussianPDFReal 0 A⁻¹ x =
      (2 * Real.pi) ^ (-(D : ℝ) / 2) * |A.det| ^ (1 / 2 : ℝ) *
        Real.exp (-(1 / 2 : ℝ) * ⟪x, A.toEuclideanLin x⟫_ℝ) := by
  have hdet_pos : 0 < A.det := hA.det_pos
  have hisUnit : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet_pos.ne'
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  simp only [Fintype.card_fin, sub_zero, Matrix.nonsing_inv_nonsing_inv A hisUnit,
    Matrix.det_nonsing_inv, Ring.inverse_eq_inv, abs_of_pos hdet_pos]
  rw [show (A.det)⁻¹ ^ (-(1 : ℝ) / 2) = A.det ^ (1 / 2 : ℝ) by
    rw [Real.inv_rpow hdet_pos.le, ← Real.rpow_neg hdet_pos.le]; congr 1; ring]
  congr 2; ring

private lemma integrable_and_integral_exp_neg_half_quad {A : Matrix (Fin D) (Fin D) ℝ}
    (hA : A.PosDef) :
    Integrable (fun x : EuclideanSpace ℝ (Fin D) ↦
      Real.exp (-(1 / 2 : ℝ) * ⟪x, A.toEuclideanLin x⟫_ℝ)) volume ∧
      (∫ x : EuclideanSpace ℝ (Fin D),
        Real.exp (-(1 / 2 : ℝ) * ⟪x, A.toEuclideanLin x⟫_ℝ)) =
        (2 * Real.pi) ^ ((D : ℝ) / 2) / |A.det| ^ (1 / 2 : ℝ) := by
  have hdet_pos : 0 < A.det := hA.det_pos
  have hc_pos : 0 < (2 * Real.pi) ^ (-(D : ℝ) / 2) * |A.det| ^ (1 / 2 : ℝ) := by
    rw [abs_of_pos hdet_pos]; positivity
  have huniv : (volume.withDensity (TauCeti.Probability.multivariateGaussianPDF
      (0 : EuclideanSpace ℝ (Fin D)) A⁻¹)) Set.univ = 1 := by
    rw [← TauCeti.Probability.multivariateGaussian_eq_withDensity hA.inv 0]; exact measure_univ
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    TauCeti.Probability.multivariateGaussianPDF_def] at huniv
  have hpdf_nn := TauCeti.Probability.multivariateGaussianPDFReal_nonneg
    (0 : EuclideanSpace ℝ (Fin D)) A⁻¹
  have hpdf_int : Integrable (TauCeti.Probability.multivariateGaussianPDFReal 0 A⁻¹) volume :=
    ⟨(TauCeti.Probability.measurable_multivariateGaussianPDFReal 0 A⁻¹).aestronglyMeasurable,
      by rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hpdf_nn), huniv]
         exact ENNReal.one_lt_top⟩
  have hpdf_int1 : ∫ x, TauCeti.Probability.multivariateGaussianPDFReal 0 A⁻¹ x = 1 := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hpdf_int (Filter.Eventually.of_forall hpdf_nn)
    rw [huniv] at h1
    simpa [ENNReal.toReal_ofReal (integral_nonneg hpdf_nn)] using congrArg ENNReal.toReal h1
  have hexp_eq : (fun x : EuclideanSpace ℝ (Fin D) ↦
      Real.exp (-(1 / 2 : ℝ) * ⟪x, A.toEuclideanLin x⟫_ℝ)) =
      fun x ↦ ((2 * Real.pi) ^ (-(D : ℝ) / 2) * |A.det| ^ (1 / 2 : ℝ))⁻¹ *
        TauCeti.Probability.multivariateGaussianPDFReal 0 A⁻¹ x := by
    ext x; rw [gaussianPDFReal_inv_eq hA x, inv_mul_cancel_left₀ hc_pos.ne']
  refine ⟨by rw [hexp_eq]; exact hpdf_int.const_mul _, ?_⟩
  rw [hexp_eq, integral_const_mul, hpdf_int1, mul_one, mul_inv,
    ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  ring_nf

private lemma tendsto_l1_and_integral_of_majorized {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g_n h_n : ℕ → α → ℝ} {g₀ h₀ : α → ℝ}
    (hg_meas : ∀ᶠ n in atTop, AEStronglyMeasurable (g_n n) μ)
    (hh_int : ∀ᶠ n in atTop, Integrable (h_n n) μ)
    (hg₀_int : Integrable g₀ μ) (hh₀_int : Integrable h₀ μ)
    (hdom : ∀ᶠ n in atTop, ∀ x, 0 ≤ g_n n x ∧ g_n n x ≤ h_n n x)
    (hg_pt : ∀ x, Tendsto (fun n ↦ g_n n x) atTop (𝓝 (g₀ x)))
    (hh_pt : ∀ x, Tendsto (fun n ↦ h_n n x) atTop (𝓝 (h₀ x)))
    (hh_lim : Tendsto (fun n ↦ ∫ x, h_n n x ∂μ) atTop (𝓝 (∫ x, h₀ x ∂μ))) :
    (∀ᶠ n in atTop, Integrable (g_n n) μ) ∧
      Tendsto (fun n ↦ ∫ x, |g_n n x - g₀ x| ∂μ) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ∫ x, g_n n x ∂μ) atTop (𝓝 (∫ x, g₀ x ∂μ)) := by
  have hg_int : ∀ᶠ n in atTop, Integrable (g_n n) μ := by
    filter_upwards [hg_meas, hh_int, hdom] with n hgm hhi hle
    exact hhi.mono' hgm (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (hle x).1]; exact (hle x).2)
  have hg₀_nn : ∀ x, 0 ≤ g₀ x := fun x ↦
    ge_of_tendsto (hg_pt x) (hdom.mono fun _ hn ↦ (hn x).1)
  have hh₀_nn : ∀ x, 0 ≤ h₀ x := fun x ↦
    ge_of_tendsto (hh_pt x) (hdom.mono fun _ hn ↦ (hn x).1.trans (hn x).2)
  have hh_neg : Tendsto (fun n ↦ ∫ x, max (h₀ x - h_n n x) 0 ∂μ) atTop (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence h₀
      (hh_int.mono fun n hhi ↦ (hh₀_int.sub hhi).pos_part.aestronglyMeasurable)
      (hdom.mono fun n hn ↦ Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (le_max_right _ _)]
        dsimp only [Pi.sub_apply]
        exact max_le (by linarith [(hn x).1, (hn x).2]) (hh₀_nn x))
      hh₀_int
      (Filter.Eventually.of_forall fun x ↦ by
        simpa using (tendsto_const_nhds.sub (hh_pt x)).max (tendsto_const_nhds (x := (0 : ℝ))))
    simpa using h
  have hh_l1 : Tendsto (fun n ↦ ∫ x, |h_n n x - h₀ x| ∂μ) atTop (𝓝 0) := by
    have hsplit : (fun n ↦ ∫ x, |h_n n x - h₀ x| ∂μ) =ᶠ[atTop] fun n ↦
        (∫ x, h_n n x ∂μ - ∫ x, h₀ x ∂μ) + 2 * ∫ x, max (h₀ x - h_n n x) 0 ∂μ := by
      filter_upwards [hh_int] with n hhi
      have hpos : Integrable (fun x ↦ max (h₀ x - h_n n x) 0) μ := (hh₀_int.sub hhi).pos_part
      have hsub_int : Integrable (fun x ↦ h_n n x - h₀ x) μ := hhi.sub hh₀_int
      rw [← integral_sub hhi hh₀_int, ← integral_const_mul,
        ← integral_add hsub_int (hpos.const_mul 2)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rcases le_total (h_n n x) (h₀ x) with h | h
      · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]; ring
      · rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]; ring
    exact Tendsto.congr' hsplit.symm
      (by simpa using (hh_lim.sub_const (∫ x, h₀ x ∂μ)).add (hh_neg.const_mul 2))
  set u_n : ℕ → α → ℝ := fun n x ↦ max (|g_n n x - g₀ x| - |h_n n x - h₀ x|) 0
  have hu_int_ev : ∀ᶠ n in atTop, Integrable (u_n n) μ := by
    filter_upwards [hg_int, hh_int] with n hgi hhi
    have h1 : Integrable (fun x ↦ |g_n n x - g₀ x|) μ := (hgi.sub hg₀_int).abs
    have h2 : Integrable (fun x ↦ |h_n n x - h₀ x|) μ := (hhi.sub hh₀_int).abs
    exact (h1.sub h2).pos_part
  have hu_lim : Tendsto (fun n ↦ ∫ x, u_n n x ∂μ) atTop (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence (fun x ↦ 2 * h₀ x)
      (hu_int_ev.mono fun n hui ↦ hui.aestronglyMeasurable)
      (hdom.mono fun n hn ↦ Filter.Eventually.of_forall fun x ↦ by
        dsimp only [u_n]
        rw [Real.norm_of_nonneg (le_max_right _ _)]
        refine max_le ?_ (mul_nonneg zero_le_two (hh₀_nn x))
        have hg_le : |g_n n x - g₀ x| ≤ g_n n x + g₀ x := by
          rcases le_total (g_n n x) (g₀ x) with h | h
          · rw [abs_of_nonpos (by linarith)]; linarith [(hn x).1]
          · rw [abs_of_nonneg (by linarith)]; linarith [hg₀_nn x]
        have hg₀_le : g₀ x ≤ h₀ x :=
          le_of_tendsto_of_tendsto (hg_pt x) (hh_pt x) (hdom.mono fun _ hm ↦ (hm x).2)
        have hhn_le : h_n n x ≤ |h_n n x - h₀ x| + h₀ x := by
          linarith [le_abs_self (h_n n x - h₀ x)]
        linarith [(hn x).2])
      (hh₀_int.const_mul 2)
      (Filter.Eventually.of_forall fun x ↦ by
        have h1 : Tendsto (fun n ↦ |g_n n x - g₀ x|) atTop (𝓝 0) := by
          simpa using ((hg_pt x).sub_const (g₀ x)).abs
        have h2 : Tendsto (fun n ↦ |h_n n x - h₀ x|) atTop (𝓝 0) := by
          simpa using ((hh_pt x).sub_const (h₀ x)).abs
        simpa [u_n] using (h1.sub h2).max (tendsto_const_nhds (x := (0 : ℝ))))
    simpa using h
  have hg_l1 : Tendsto (fun n ↦ ∫ x, |g_n n x - g₀ x| ∂μ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hu_lim.add hh_l1)
      (Filter.Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) ?_
    filter_upwards [hg_int, hh_int, hu_int_ev] with n hgi hhi hui
    have hg_abs : Integrable (fun x ↦ |g_n n x - g₀ x|) μ := (hgi.sub hg₀_int).abs
    have hh_abs : Integrable (fun x ↦ |h_n n x - h₀ x|) μ := (hhi.sub hh₀_int).abs
    rw [← integral_add hui hh_abs]
    exact integral_mono hg_abs (hui.add hh_abs) fun x ↦ by
      dsimp [u_n]; linarith [le_max_left (|g_n n x - g₀ x| - |h_n n x - h₀ x|) 0]
  have hg_int_lim : Tendsto (fun n ↦ ∫ x, g_n n x ∂μ) atTop (𝓝 (∫ x, g₀ x ∂μ)) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [hg_int, Metric.tendsto_nhds.mp hg_l1 ε hε] with n hgi hl1_lt
    rw [Real.dist_eq, ← integral_sub hgi hg₀_int, ← Real.norm_eq_abs]
    have hl1_val : ∫ x, |g_n n x - g₀ x| ∂μ < ε := by
      simpa [Real.dist_eq, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] using hl1_lt
    exact (norm_integral_le_integral_norm _).trans_lt (by simpa [Real.norm_eq_abs] using hl1_val)
  exact ⟨hg_int, hg_l1, hg_int_lim⟩

private lemma isSymm_smul_one (c : ℝ) : (c • (1 : Matrix (Fin D) (Fin D) ℝ)).IsSymm := by
  ext i j; simp [Matrix.transpose_apply, Matrix.one_apply, eq_comm]

private lemma posDef_sub_smul_one_of_lt {M : Matrix (Fin D) (Fin D) ℝ} {a b : ℝ}
    (ha : (M - a • (1 : Matrix (Fin D) (Fin D) ℝ)).PosDef) (hba : b ≤ a) :
    (M - b • (1 : Matrix (Fin D) (Fin D) ℝ)).PosDef := by
  have hM_symm : M.IsSymm := by
    have h := Matrix.isHermitian_iff_isSymm.mp ha.isHermitian
    simpa using h.add (isSymm_smul_one (D := D) a)
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨Matrix.isHermitian_iff_isSymm.mpr (hM_symm.sub (isSymm_smul_one b)), fun x hx ↦ ?_⟩
  have hpos := ha.dotProduct_mulVec_pos hx
  have hnorm_nn : 0 ≤ ∑ i : Fin D, x i * x i :=
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
  have hsplit : star x ⬝ᵥ ((M - b • (1 : Matrix (Fin D) (Fin D) ℝ)) *ᵥ x) =
      star x ⬝ᵥ ((M - a • (1 : Matrix (Fin D) (Fin D) ℝ)) *ᵥ x) +
        (a - b) * ∑ i : Fin D, x i * x i := by
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, star_trivial, dotProduct]
    have h1 : ∀ i : Fin D, x i * (M *ᵥ x - b • x) i =
        x i * (M *ᵥ x - a • x) i + (a - b) * (x i * x i) := fun i ↦ by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsplit]; nlinarith

private lemma exists_rayleigh_gap_and_uniform_lower {H_n : ℕ → Matrix (Fin D) (Fin D) ℝ}
    {H₀ : Matrix (Fin D) (Fin D) ℝ} (hH_symm : ∀ᶠ n in atTop, (H_n n).IsSymm)
    (hH_lim : Tendsto H_n atTop (𝓝 H₀)) (hH₀_pos : H₀.PosDef) :
    ∃ α : ℝ, 0 < α ∧ (H₀ - α • (1 : Matrix (Fin D) (Fin D) ℝ)).PosDef ∧
      (∀ᶠ n in atTop, (H_n n - α • (1 : Matrix (Fin D) (Fin D) ℝ)).PosDef) ∧
      ∃ β : ℝ, 0 < β ∧ ∀ᶠ n in atTop, ∀ x : EuclideanSpace ℝ (Fin D),
        β * ‖x‖ ^ 2 ≤
          ⟪x, (H_n n - α • (1 : Matrix (Fin D) (Fin D) ℝ)).toEuclideanLin x⟫_ℝ := by
  have hseq_lim : Tendsto (fun k : ℕ ↦
      H₀ - (2 * ((k : ℝ) + 1)⁻¹) • (1 : Matrix (Fin D) (Fin D) ℝ)) atTop (𝓝 H₀) := by
    have h0 : Tendsto (fun k : ℕ ↦ (2 : ℝ) * ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using hinv.const_mul (2 : ℝ)
    simpa using tendsto_const_nhds.sub (h0.smul_const (1 : Matrix (Fin D) (Fin D) ℝ))
  have hH₀_symm : H₀.IsSymm := Matrix.isHermitian_iff_isSymm.mp hH₀_pos.isHermitian
  have hev := eventually_posDef_of_tendsto hseq_lim hH₀_pos
    (Filter.Eventually.of_forall fun k ↦ hH₀_symm.sub (isSymm_smul_one _))
  obtain ⟨k, hk⟩ := hev.exists
  set α : ℝ := ((k : ℝ) + 1)⁻¹
  have hα_pos : 0 < α := by positivity
  have hA₀_pos : (H₀ - α • (1 : Matrix (Fin D) (Fin D) ℝ)).PosDef :=
    posDef_sub_smul_one_of_lt hk (by linarith)
  have h32_pos : (H₀ - ((3 / 2 : ℝ) * α) • (1 : Matrix (Fin D) (Fin D) ℝ)).PosDef :=
    posDef_sub_smul_one_of_lt hk (by linarith)
  have hAn_pos : ∀ᶠ n in atTop, (H_n n - α • (1 : Matrix (Fin D) (Fin D) ℝ)).PosDef :=
    eventually_posDef_of_tendsto (hH_lim.sub_const _) hA₀_pos
      (hH_symm.mono fun _ hn ↦ hn.sub (isSymm_smul_one _))
  have hAn32_pos : ∀ᶠ n in atTop,
      (H_n n - ((3 / 2 : ℝ) * α) • (1 : Matrix (Fin D) (Fin D) ℝ)).PosDef :=
    eventually_posDef_of_tendsto (hH_lim.sub_const _) h32_pos
      (hH_symm.mono fun _ hn ↦ hn.sub (isSymm_smul_one _))
  refine ⟨α, hα_pos, hA₀_pos, hAn_pos, α / 2, half_pos hα_pos, hAn32_pos.mono fun n hn x ↦ ?_⟩
  have hpsd : 0 ≤ star x.ofLp ⬝ᵥ
      ((H_n n - ((3 / 2 : ℝ) * α) • (1 : Matrix (Fin D) (Fin D) ℝ)) *ᵥ x.ofLp) :=
    hn.posSemidef.dotProduct_mulVec_nonneg x.ofLp
  have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin D, x.ofLp i * x.ofLp i := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    simp [sq]
  have hquad_diff : ⟪x, (H_n n - α • (1 : Matrix (Fin D) (Fin D) ℝ)).toEuclideanLin x⟫_ℝ -
      (α / 2) * ‖x‖ ^ 2 =
      star x.ofLp ⬝ᵥ
        ((H_n n - ((3 / 2 : ℝ) * α) • (1 : Matrix (Fin D) (Fin D) ℝ)) *ᵥ x.ofLp) := by
    rw [hnorm_sq, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, star_trivial, dotProduct]
    have hswap : (∑ i : Fin D, ((H_n n - α • 1).toEuclideanLin x).ofLp i * x.ofLp i) =
        ∑ i : Fin D, x.ofLp i * ((H_n n - α • 1) *ᵥ x.ofLp) i :=
      Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hswap]
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  linarith

private lemma tendsto_core_majorant_integral {A_n : ℕ → Matrix (Fin D) (Fin D) ℝ}
    {A₀ : Matrix (Fin D) (Fin D) ℝ} (hA_lim : Tendsto A_n atTop (𝓝 A₀))
    {β_low : ℝ} (hβ_pos : 0 < β_low)
    (hlow_ev : ∀ᶠ n in atTop, ∀ x : EuclideanSpace ℝ (Fin D),
      β_low * ‖x‖ ^ 2 ≤ ⟪x, (A_n n).toEuclideanLin x⟫_ℝ)
    {ε : ℝ} (hε : 0 < ε) (c : ℝ) (hc : 0 ≤ c) :
    Tendsto (fun n : ℕ ↦ ∫ x : EuclideanSpace ℝ (Fin D),
      (Metric.ball 0 (ε * Real.sqrt (n : ℝ))).indicator
        (fun y ↦ Real.exp (-(1 / 2 : ℝ) * ⟪y, (A_n n).toEuclideanLin y⟫_ℝ) * c) x)
      atTop (𝓝 (∫ x : EuclideanSpace ℝ (Fin D),
        Real.exp (-(1 / 2 : ℝ) * ⟪x, A₀.toEuclideanLin x⟫_ℝ) * c)) := by
  have hlow_mat_pos : (β_low • (1 : Matrix (Fin D) (Fin D) ℝ)).PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr
      ⟨Matrix.isHermitian_iff_isSymm.mpr (isSymm_smul_one β_low), fun x hx ↦ ?_⟩
    have hpos : 0 < ∑ i : Fin D, x i * x i := by
      refine Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (x i)) ?_
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
      exact ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
    have hval : star x ⬝ᵥ ((β_low • (1 : Matrix (Fin D) (Fin D) ℝ)) *ᵥ x) =
        β_low * ∑ i : Fin D, x i * x i := by
      simp only [Matrix.smul_mulVec, Matrix.one_mulVec, star_trivial, dotProduct, Pi.smul_apply,
        smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    rw [hval]; exact mul_pos hβ_pos hpos
  obtain ⟨hlow_exp_int, _⟩ := integrable_and_integral_exp_neg_half_quad hlow_mat_pos
  let toCLM : Matrix (Fin D) (Fin D) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin D)) :=
    LinearMap.toContinuousLinearMap.comp Matrix.toEuclideanLin.toLinearMap
  have hAn_clm : Tendsto (fun n ↦ toCLM (A_n n)) atTop (𝓝 (toCLM A₀)) :=
    (toCLM.continuous_of_finiteDimensional.tendsto A₀).comp hA_lim
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x ↦ Real.exp
      (-(1 / 2 : ℝ) * ⟪x, (β_low • (1 : Matrix (Fin D) (Fin D) ℝ)).toEuclideanLin x⟫_ℝ) * c)
    (Filter.Eventually.of_forall fun n ↦ ?_)
    (hlow_ev.mono fun n hn_low ↦ Filter.Eventually.of_forall fun x ↦ ?_)
    (hlow_exp_int.mul_const c)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  · exact ((Real.continuous_exp.comp (continuous_const.mul
      (continuous_id.inner (A_n n).toEuclideanLin.toContinuousLinearMap.continuous))).mul
      continuous_const).aestronglyMeasurable.indicator measurableSet_ball
  · rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ mul_nonneg (Real.exp_nonneg _) hc) x)]
    by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin D)) (ε * Real.sqrt (n : ℝ))
    · rw [Set.indicator_of_mem hx]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hc
      have h1 : ⟪x, (β_low • (1 : Matrix (Fin D) (Fin D) ℝ)).toEuclideanLin x⟫_ℝ =
          β_low * ‖x‖ ^ 2 := by
        simp [map_smul, inner_smul_right]
      rw [h1]; linarith [hn_low x]
    · rw [Set.indicator_of_notMem hx]; exact mul_nonneg (Real.exp_nonneg _) hc
  · have hmem_ev : ∀ᶠ n : ℕ in atTop,
        x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin D)) (ε * Real.sqrt (n : ℝ)) := by
      have hdiv : Tendsto (fun n : ℕ ↦ ε * Real.sqrt (n : ℝ)) atTop atTop :=
        Filter.Tendsto.const_mul_atTop hε
          (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      filter_upwards [hdiv.eventually_gt_atTop ‖x‖] with n hn
      simpa [Metric.mem_ball, dist_zero_right] using hn
    have hquad : Tendsto (fun n ↦ ⟪x, toCLM (A_n n) x⟫_ℝ) atTop (𝓝 ⟪x, toCLM A₀ x⟫_ℝ) :=
      tendsto_const_nhds.inner ((ContinuousLinearMap.apply ℝ _ x).continuous.tendsto _
        |>.comp hAn_clm)
    exact (((Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.mul hquad)).mul_const
      c).congr' (hmem_ev.mono fun n hn ↦ (Set.indicator_of_mem hn _).symm)

private def bvmMajorantFn {D : ℕ} (π : EuclideanSpace ℝ (Fin D) → ℝ)
    (θ_n : ℕ → EuclideanSpace ℝ (Fin D)) (H_n : ℕ → Matrix (Fin D) (Fin D) ℝ)
    (α ε δ cπ : ℝ) (n : ℕ) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  (Metric.ball (0 : EuclideanSpace ℝ (Fin D)) (ε * Real.sqrt (n : ℝ))).indicator
    (fun y ↦ Real.exp (-(1 / 2 : ℝ) * ⟪y, (H_n n - α • 1).toEuclideanLin y⟫_ℝ) * (2 * cπ)) x +
  (Metric.ball (0 : EuclideanSpace ℝ (Fin D)) (ε * Real.sqrt (n : ℝ)))ᶜ.indicator
    (fun y ↦ Real.exp (-(n : ℝ) * (δ / 2)) * π (θ_n n + (Real.sqrt (n : ℝ))⁻¹ • y)) x

private lemma bvm_pt_h_n {H_n : ℕ → Matrix (Fin D) (Fin D) ℝ} {H₀ : Matrix (Fin D) (Fin D) ℝ}
    (hH_lim : Tendsto H_n atTop (𝓝 H₀)) {α ε δ cπ : ℝ} (hε_pos : 0 < ε)
    (π : EuclideanSpace ℝ (Fin D) → ℝ) (θ_n : ℕ → EuclideanSpace ℝ (Fin D)) :
    ∀ x : EuclideanSpace ℝ (Fin D), Tendsto (fun n ↦ bvmMajorantFn π θ_n H_n α ε δ cπ n x)
      atTop (𝓝 (Real.exp (-(1 / 2 : ℝ) * ⟪x, (H₀ - α • 1).toEuclideanLin x⟫_ℝ) * (2 * cπ))) := by
  intro x
  let A_n : ℕ → Matrix (Fin D) (Fin D) ℝ := fun n ↦ H_n n - α • 1
  let A₀ : Matrix (Fin D) (Fin D) ℝ := H₀ - α • 1
  let B_n : ℕ → Set (EuclideanSpace ℝ (Fin D)) :=
    fun n ↦ Metric.ball 0 (ε * Real.sqrt (n : ℝ))
  let toCLM : Matrix (Fin D) (Fin D) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin D)) :=
    LinearMap.toContinuousLinearMap.comp Matrix.toEuclideanLin.toLinearMap
  have hAn_clm : Tendsto (fun n ↦ toCLM (A_n n)) atTop (𝓝 (toCLM A₀)) :=
    (toCLM.continuous_of_finiteDimensional.tendsto A₀).comp (hH_lim.sub_const _)
  have hmem_ev : ∀ᶠ n : ℕ in atTop, x ∈ B_n n := by
    have hdiv : Tendsto (fun n : ℕ ↦ ε * Real.sqrt (n : ℝ)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop hε_pos
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    filter_upwards [hdiv.eventually_gt_atTop ‖x‖] with n hn
    simpa [B_n, Metric.mem_ball, dist_zero_right] using hn
  have hquad : Tendsto (fun n ↦ ⟪x, toCLM (A_n n) x⟫_ℝ) atTop (𝓝 ⟪x, toCLM A₀ x⟫_ℝ) :=
    tendsto_const_nhds.inner ((ContinuousLinearMap.apply ℝ _ x).continuous.tendsto _
      |>.comp hAn_clm)
  refine (((Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.mul hquad)).mul_const
    _).congr' (hmem_ev.mono fun n hn ↦ ?_)
  dsimp only [bvmMajorantFn, toCLM]
  rw [Set.indicator_of_mem hn, Set.indicator_of_notMem (show x ∉ (B_n n)ᶜ from fun hc ↦ hc hn),
    add_zero]
  rfl

private lemma bvm_pt_g_n {θ₀ : EuclideanSpace ℝ (Fin D)} {π : EuclideanSpace ℝ (Fin D) → ℝ}
    (hπ_cont : ContinuousAt π θ₀) {f_n : ℕ → EuclideanSpace ℝ (Fin D) → ℝ}
    {θ_n : ℕ → EuclideanSpace ℝ (Fin D)} (hθ_n : Tendsto θ_n atTop (𝓝 θ₀))
    {H_n : ℕ → Matrix (Fin D) (Fin D) ℝ} {H₀ : Matrix (Fin D) (Fin D) ℝ}
    (hH_lim : Tendsto H_n atTop (𝓝 H₀)) {r_n : ℕ → EuclideanSpace ℝ (Fin D) → ℝ}
    (hrep : ∀ᶠ n in atTop, ∀ θ, f_n n θ = f_n n (θ_n n) +
      (1 / 2 : ℝ) * ⟪θ - θ_n n, (H_n n).toEuclideanLin (θ - θ_n n)⟫_ℝ + r_n n (θ - θ_n n))
    {ε₀ c₀ : ℝ} (hε₀_pos : 0 < ε₀)
    (hr_ev : ∀ᶠ n in atTop, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin D)) ε₀,
      |r_n n x| ≤ c₀ * ‖x‖ ^ 3) :
    let g_n : ℕ → EuclideanSpace ℝ (Fin D) → ℝ := fun n x ↦
      Real.exp (-(n : ℝ) * (f_n n (θ_n n + (Real.sqrt (n : ℝ))⁻¹ • x) - f_n n (θ_n n))) *
        π (θ_n n + (Real.sqrt (n : ℝ))⁻¹ • x)
    let g₀ : EuclideanSpace ℝ (Fin D) → ℝ := fun x ↦
      Real.exp (-(1 / 2 : ℝ) * ⟪x, H₀.toEuclideanLin x⟫_ℝ) * π θ₀
    ∀ x : EuclideanSpace ℝ (Fin D), Tendsto (fun n ↦ g_n n x) atTop (𝓝 (g₀ x)) := by
  intro g_n g₀ x
  let toCLM : Matrix (Fin D) (Fin D) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin D)) :=
    LinearMap.toContinuousLinearMap.comp Matrix.toEuclideanLin.toLinearMap
  have hHn_clm : Tendsto (fun n ↦ toCLM (H_n n)) atTop (𝓝 (toCLM H₀)) :=
    (toCLM.continuous_of_finiteDimensional.tendsto H₀).comp hH_lim
  have hinv_zero : Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hπ_pt : Tendsto (fun n ↦ π (θ_n n + (Real.sqrt (n : ℝ))⁻¹ • x))
      atTop (𝓝 (π θ₀)) := hπ_cont.tendsto.comp (by simpa using hθ_n.add (hinv_zero.smul_const x))
  have hrem_zero : Tendsto (fun n : ℕ ↦ (n : ℝ) * r_n n ((Real.sqrt (n : ℝ))⁻¹ • x))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      ((tendsto_const_nhds (x := c₀ * ‖x‖ ^ 3)).div_atTop
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
    have hnorm_zero : Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ))⁻¹ * ‖x‖) atTop (𝓝 0) := by
      simpa using hinv_zero.mul_const ‖x‖
    filter_upwards [eventually_ge_atTop 1, hr_ev,
      hnorm_zero.eventually (gt_mem_nhds hε₀_pos)] with n hn1 hr_bound hx_lt
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hx_in : (Real.sqrt (n : ℝ))⁻¹ • x ∈ Metric.ball 0 ε₀ := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hsqrt_pos.le)]; exact hx_lt
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hn_pos]
    calc (n : ℝ) * |r_n n ((Real.sqrt (n : ℝ))⁻¹ • x)|
        ≤ (n : ℝ) * (c₀ * ‖(Real.sqrt (n : ℝ))⁻¹ • x‖ ^ 3) :=
          mul_le_mul_of_nonneg_left (hr_bound _ hx_in) hn_pos.le
      _ = c₀ * ‖x‖ ^ 3 * ((n : ℝ) * ((Real.sqrt (n : ℝ)) ^ 2 * Real.sqrt (n : ℝ))⁻¹) := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsqrt_pos.le), mul_pow, inv_pow]
          ring
      _ = c₀ * ‖x‖ ^ 3 / Real.sqrt (n : ℝ) := by
          rw [Real.sq_sqrt hn_pos.le, mul_inv]
          field_simp [hn_pos.ne']
  have hquad_pt : Tendsto (fun n : ℕ ↦
      (n : ℝ) * (f_n n (θ_n n + (Real.sqrt (n : ℝ))⁻¹ • x) - f_n n (θ_n n))) atTop
      (𝓝 ((1 / 2 : ℝ) * ⟪x, H₀.toEuclideanLin x⟫_ℝ)) := by
    have hquad_H : Tendsto (fun n ↦ (1 / 2 : ℝ) * ⟪x, toCLM (H_n n) x⟫_ℝ) atTop
        (𝓝 ((1 / 2 : ℝ) * ⟪x, toCLM H₀ x⟫_ℝ)) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.inner
        ((ContinuousLinearMap.apply ℝ _ x).continuous.tendsto _ |>.comp hHn_clm))
    have hsum : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * ⟪x, toCLM (H_n n) x⟫_ℝ +
        (n : ℝ) * r_n n ((Real.sqrt (n : ℝ))⁻¹ • x)) atTop
        (𝓝 ((1 / 2 : ℝ) * ⟪x, toCLM H₀ x⟫_ℝ)) := by
      simpa only [add_zero] using hquad_H.add hrem_zero
    refine hsum.congr' (by
      filter_upwards [eventually_ge_atTop 1, hrep] with n hn1 hrep_n
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hsq : (n : ℝ) * ((Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (n : ℝ))⁻¹) = 1 := by
        rw [← mul_inv, ← sq, Real.sq_sqrt hn_pos.le, mul_inv_cancel₀ hn_pos.ne']
      rw [hrep_n (θ_n n + (Real.sqrt (n : ℝ))⁻¹ • x), add_sub_cancel_left,
        LinearMap.map_smul, inner_smul_left, inner_smul_right, conj_trivial]
      change (1 / 2 : ℝ) * ⟪x, (H_n n).toEuclideanLin x⟫_ℝ + _ = _
      calc (1 / 2 : ℝ) * ⟪x, (H_n n).toEuclideanLin x⟫_ℝ +
              (n : ℝ) * r_n n ((Real.sqrt (n : ℝ))⁻¹ • x)
          = (1 / 2 : ℝ) * (((n : ℝ) * ((Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (n : ℝ))⁻¹)) *
              ⟪x, (H_n n).toEuclideanLin x⟫_ℝ) + (n : ℝ) * r_n n ((Real.sqrt (n : ℝ))⁻¹ • x) := by
            rw [hsq, one_mul]
        _ = (n : ℝ) * (f_n n (θ_n n) + (1 / 2 : ℝ) * ((Real.sqrt (n : ℝ))⁻¹ *
              ((Real.sqrt (n : ℝ))⁻¹ * ⟪x, (H_n n).toEuclideanLin x⟫_ℝ)) +
              r_n n ((Real.sqrt (n : ℝ))⁻¹ • x) - f_n n (θ_n n)) := by ring)
  have hexp_pt : Tendsto (fun n : ℕ ↦
      Real.exp (-(n : ℝ) * (f_n n (θ_n n + (Real.sqrt (n : ℝ))⁻¹ • x) - f_n n (θ_n n))))
      atTop (𝓝 (Real.exp (-(1 / 2 : ℝ) * ⟪x, H₀.toEuclideanLin x⟫_ℝ))) := by
    have hneg_quad : Tendsto (fun n : ℕ ↦
        -(n : ℝ) * (f_n n (θ_n n + (Real.sqrt (n : ℝ))⁻¹ • x) - f_n n (θ_n n)))
        atTop (𝓝 (-(1 / 2 : ℝ) * ⟪x, H₀.toEuclideanLin x⟫_ℝ)) := by
      simpa only [neg_mul] using hquad_pt.neg
    exact (Real.continuous_exp.tendsto _).comp hneg_quad
  exact hexp_pt.mul hπ_pt

private lemma bvm_tail_lim {π : EuclideanSpace ℝ (Fin D) → ℝ}
    (hπ_nn : ∀ θ, 0 ≤ π θ) (hπ_integrable : Integrable π volume) (hπ_int1 : ∫ θ, π θ = 1)
    (θ_n : ℕ → EuclideanSpace ℝ (Fin D)) {ε δ : ℝ} (hδ_pos : 0 < δ) :
    let B_n : ℕ → Set (EuclideanSpace ℝ (Fin D)) :=
      fun n ↦ Metric.ball 0 (ε * Real.sqrt (n : ℝ))
    Tendsto (fun n ↦ ∫ x, (B_n n)ᶜ.indicator
      (fun y ↦ Real.exp (-(n : ℝ) * (δ / 2)) * π (θ_n n + (Real.sqrt (n : ℝ))⁻¹ • y)) x)
      atTop (𝓝 0) := by
  intro B_n
  have hexp_decay : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ D * Real.exp (-(δ / 2) * (n : ℝ)))
      atTop (𝓝 0) := by
    have hreal := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero D).comp
      (Filter.Tendsto.const_mul_atTop (half_pos hδ_pos) tendsto_natCast_atTop_atTop)
    have hc_ne : ((δ / 2) ^ D : ℝ) ≠ 0 := pow_ne_zero D (half_pos hδ_pos).ne'
    have hscaled := hreal.const_mul ((δ / 2) ^ D)⁻¹
    rw [mul_zero] at hscaled
    refine hscaled.congr fun n ↦ ?_
    dsimp only [Function.comp_def]
    rw [mul_pow, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul, neg_mul]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_decay
    (Filter.Eventually.of_forall fun _ ↦ integral_nonneg fun x ↦
      Set.indicator_nonneg (fun _ _ ↦ mul_nonneg (Real.exp_nonneg _) (hπ_nn _)) x) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hfull_int : Integrable (fun y ↦
      Real.exp (-(n : ℝ) * (δ / 2)) * π (θ_n n + (Real.sqrt (n : ℝ))⁻¹ • y)) volume :=
    ((integrable_comp_add_inv_sqrt_smul_iff (θ_n n) hn1).mpr hπ_integrable).const_mul _
  calc ∫ x, (B_n n)ᶜ.indicator
          (fun y ↦ Real.exp (-(n : ℝ) * (δ / 2)) * π (θ_n n + (Real.sqrt (n : ℝ))⁻¹ • y)) x
      ≤ ∫ x, Real.exp (-(n : ℝ) * (δ / 2)) * π (θ_n n + (Real.sqrt (n : ℝ))⁻¹ • x) :=
        integral_mono (hfull_int.indicator measurableSet_ball.compl) hfull_int fun x ↦
          Set.indicator_le_self' (fun _ _ ↦ mul_nonneg (Real.exp_nonneg _) (hπ_nn _)) x
    _ = (n : ℝ) ^ ((D : ℝ) / 2) * Real.exp (-(δ / 2) * (n : ℝ)) := by
        rw [integral_const_mul, integral_comp_add_inv_sqrt_smul π (θ_n n) hn1, hπ_int1, mul_one]
        ring_nf
    _ ≤ (n : ℝ) ^ D * Real.exp (-(δ / 2) * (n : ℝ)) := by
        have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        have hrpow_le : (n : ℝ) ^ ((D : ℝ) / 2) ≤ (n : ℝ) ^ D := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith [Nat.cast_nonneg (α := ℝ) D])
        exact mul_le_mul_of_nonneg_right hrpow_le (Real.exp_nonneg _)

private lemma bvm_dom_majorant {θ₀ : EuclideanSpace ℝ (Fin D)} {π : EuclideanSpace ℝ (Fin D) → ℝ}
    (hπ_nn : ∀ θ, 0 ≤ π θ) {f_n : ℕ → EuclideanSpace ℝ (Fin D) → ℝ}
    {θ_n : ℕ → EuclideanSpace ℝ (Fin D)} (hθ_n : Tendsto θ_n atTop (𝓝 θ₀))
    {H_n : ℕ → Matrix (Fin D) (Fin D) ℝ} {r_n : ℕ → EuclideanSpace ℝ (Fin D) → ℝ}
    (hrep : ∀ᶠ n in atTop, ∀ θ, f_n n θ = f_n n (θ_n n) +
      (1 / 2 : ℝ) * ⟪θ - θ_n n, (H_n n).toEuclideanLin (θ - θ_n n)⟫_ℝ + r_n n (θ - θ_n n))
    {α ε₀ c₀ ε δ : ℝ} (hα_pos : 0 < α) (hc₀_pos : 0 < c₀) (hε_pos : 0 < ε) (hε_lt_ε₀ : ε < ε₀)
    (hε_c₀ : c₀ * ε ≤ α / 4) (hδ_pos : 0 < δ)
    (hr_ev : ∀ᶠ n in atTop, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin D)) ε₀,
      |r_n n x| ≤ c₀ * ‖x‖ ^ 3)
    (hδ_ev : ∀ᶠ n in atTop, ∀ θ ∈ (Metric.ball (θ_n n) ε)ᶜ, δ ≤ f_n n θ - f_n n (θ_n n))
    (h2ε_pi : ∀ θ ∈ Metric.ball θ₀ (2 * ε), π θ ≤ 2 * π θ₀) :
    let g_n : ℕ → EuclideanSpace ℝ (Fin D) → ℝ := fun n x ↦
      Real.exp (-(n : ℝ) * (f_n n (θ_n n + (Real.sqrt (n : ℝ))⁻¹ • x) - f_n n (θ_n n))) *
        π (θ_n n + (Real.sqrt (n : ℝ))⁻¹ • x)
    ∀ᶠ n in atTop, ∀ x, 0 ≤ g_n n x ∧ g_n n x ≤ bvmMajorantFn π θ_n H_n α ε δ (π θ₀) n x := by
  intro g_n
  let A_n : ℕ → Matrix (Fin D) (Fin D) ℝ := fun n ↦ H_n n - α • 1
  let B_n : ℕ → Set (EuclideanSpace ℝ (Fin D)) := fun n ↦ Metric.ball 0 (ε * Real.sqrt (n : ℝ))
  set h_n : ℕ → EuclideanSpace ℝ (Fin D) → ℝ := bvmMajorantFn π θ_n H_n α ε δ (π θ₀)
  filter_upwards [eventually_ge_atTop 1,
    Metric.tendsto_nhds.mp hθ_n ε hε_pos, hrep, hr_ev, hδ_ev]
    with n hn1 hθ_eps hrep_n hr_bound hδ_bound x
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  refine ⟨mul_nonneg (Real.exp_nonneg _) (hπ_nn _), ?_⟩
  by_cases hx : x ∈ B_n n
  · rw [show h_n n x = Real.exp (-(1 / 2 : ℝ) * ⟪x, (A_n n).toEuclideanLin x⟫_ℝ) * (2 * π θ₀) by
      dsimp only [h_n, bvmMajorantFn]
      rw [Set.indicator_of_mem (show x ∈ Metric.ball 0 (ε * Real.sqrt (n : ℝ)) from hx),
        Set.indicator_of_notMem
          (show x ∉ (Metric.ball (0 : EuclideanSpace ℝ (Fin D)) (ε * Real.sqrt (n : ℝ)))ᶜ from
            fun hc ↦ hc hx),
        add_zero]]
    have hscaled_lt : ‖(Real.sqrt (n : ℝ))⁻¹ • x‖ < ε := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsqrt_pos.le), inv_mul_eq_div,
        div_lt_iff₀ hsqrt_pos]
      simpa [B_n, Metric.mem_ball, dist_zero_right] using hx
    have hθx_ball : θ_n n + (Real.sqrt (n : ℝ))⁻¹ • x ∈ Metric.ball θ₀ (2 * ε) := by
      rw [Metric.mem_ball, dist_eq_norm,
        show θ_n n + (Real.sqrt (n : ℝ))⁻¹ • x - θ₀ =
          (θ_n n - θ₀) + (Real.sqrt (n : ℝ))⁻¹ • x by abel]
      have hd_θ : ‖θ_n n - θ₀‖ < ε := by simpa [dist_eq_norm] using hθ_eps
      exact (norm_add_le _ _).trans_lt (by linarith)
    have hscaled_ε₀ : (Real.sqrt (n : ℝ))⁻¹ • x ∈ Metric.ball 0 ε₀ := by
      rw [Metric.mem_ball, dist_zero_right]; exact hscaled_lt.trans hε_lt_ε₀
    have hr_est : |(n : ℝ) * r_n n ((Real.sqrt (n : ℝ))⁻¹ • x)| ≤ (1 / 2 : ℝ) * α * ‖x‖ ^ 2 := by
      rw [abs_mul, abs_of_pos hn_pos]
      have hsq : (n : ℝ) * ‖(Real.sqrt (n : ℝ))⁻¹ • x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsqrt_pos.le), mul_pow, inv_pow,
          Real.sq_sqrt hn_pos.le, ← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
      calc (n : ℝ) * |r_n n ((Real.sqrt (n : ℝ))⁻¹ • x)|
          ≤ (n : ℝ) * (c₀ * ‖(Real.sqrt (n : ℝ))⁻¹ • x‖ ^ 3) :=
            mul_le_mul_of_nonneg_left (hr_bound _ hscaled_ε₀) hn_pos.le
        _ = (c₀ * ‖(Real.sqrt (n : ℝ))⁻¹ • x‖) *
              ((n : ℝ) * ‖(Real.sqrt (n : ℝ))⁻¹ • x‖ ^ 2) := by ring
        _ ≤ (c₀ * ε) * ‖x‖ ^ 2 := by
            rw [hsq]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hscaled_lt.le hc₀_pos.le) (sq_nonneg _)
        _ ≤ (α / 4) * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hε_c₀ (sq_nonneg _)
        _ ≤ (1 / 2 : ℝ) * α * ‖x‖ ^ 2 := by
            nlinarith [sq_nonneg ‖x‖, hα_pos]
    have hquad_ge : (1 / 2 : ℝ) * ⟪x, (A_n n).toEuclideanLin x⟫_ℝ ≤
        (n : ℝ) * (f_n n (θ_n n + (Real.sqrt (n : ℝ))⁻¹ • x) - f_n n (θ_n n)) := by
      rw [hrep_n (θ_n n + (Real.sqrt (n : ℝ))⁻¹ • x), add_sub_cancel_left,
        LinearMap.map_smul, inner_smul_left, inner_smul_right, conj_trivial]
      have hsq : (n : ℝ) * ((Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (n : ℝ))⁻¹) = 1 := by
        rw [← mul_inv, ← sq, Real.sq_sqrt hn_pos.le, mul_inv_cancel₀ hn_pos.ne']
      have h1 : (n : ℝ) * ((1 / 2 : ℝ) * ((Real.sqrt (n : ℝ))⁻¹ *
          ((Real.sqrt (n : ℝ))⁻¹ * ⟪x, (H_n n).toEuclideanLin x⟫_ℝ))) =
          (1 / 2 : ℝ) * ⟪x, (H_n n).toEuclideanLin x⟫_ℝ := by
        calc (n : ℝ) * ((1 / 2 : ℝ) * ((Real.sqrt (n : ℝ))⁻¹ *
              ((Real.sqrt (n : ℝ))⁻¹ * ⟪x, (H_n n).toEuclideanLin x⟫_ℝ)))
            = (1 / 2 : ℝ) * (((n : ℝ) * ((Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (n : ℝ))⁻¹)) *
                ⟪x, (H_n n).toEuclideanLin x⟫_ℝ) := by ring
          _ = (1 / 2 : ℝ) * ⟪x, (H_n n).toEuclideanLin x⟫_ℝ := by rw [hsq, one_mul]
      have hAn_inner : ⟪x, (A_n n).toEuclideanLin x⟫_ℝ =
          ⟪x, (H_n n).toEuclideanLin x⟫_ℝ - α * ‖x‖ ^ 2 := by
        have h1x : (1 : Matrix (Fin D) (Fin D) ℝ).toEuclideanLin x = x := by
          ext i; simp [Matrix.toEuclideanLin]
        rw [show A_n n = H_n n - α • 1 from rfl, map_sub, map_smul, LinearMap.sub_apply,
          LinearMap.smul_apply, inner_sub_right, inner_smul_right, h1x, real_inner_self_eq_norm_sq]
      rw [hAn_inner]; linarith [(abs_le.mp hr_est).1]
    exact mul_le_mul (Real.exp_le_exp.mpr (by linarith)) (h2ε_pi _ hθx_ball)
      (hπ_nn _) (by positivity)
  · rw [show h_n n x =
        Real.exp (-(n : ℝ) * (δ / 2)) * π (θ_n n + (Real.sqrt (n : ℝ))⁻¹ • x) by
      dsimp only [h_n, bvmMajorantFn]
      rw [Set.indicator_of_notMem (show x ∉ Metric.ball 0 (ε * Real.sqrt (n : ℝ)) from hx),
        Set.indicator_of_mem
          (show x ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin D)) (ε * Real.sqrt (n : ℝ)))ᶜ from hx),
        zero_add]]
    have hnot_ball : θ_n n + (Real.sqrt (n : ℝ))⁻¹ • x ∈ (Metric.ball (θ_n n) ε)ᶜ := by
      rw [Set.mem_compl_iff, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hsqrt_pos.le), not_lt, inv_mul_eq_div,
        le_div_iff₀ hsqrt_pos]
      simpa [B_n, Metric.mem_ball, dist_zero_right] using hx
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (hπ_nn _)
    have hδ := hδ_bound _ hnot_ball
    rw [neg_mul, neg_mul, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left (by linarith [hδ_pos]) hn_pos.le

private lemma bvm_scaled_l1_of_l1 {g_n : ℕ → EuclideanSpace ℝ (Fin D) → ℝ}
    {g₀ : EuclideanSpace ℝ (Fin D) → ℝ} (hg_int_ev : ∀ᶠ n in atTop, Integrable (g_n n) volume)
    (hg₀_int : Integrable g₀ volume) (hg_l1 : Tendsto (fun n ↦ ∫ x, |g_n n x - g₀ x|) atTop (𝓝 0))
    (hg_int_lim : Tendsto (fun n ↦ ∫ x, g_n n x) atTop (𝓝 (∫ x, g₀ x)))
    (hg₀_pos : 0 < ∫ x, g₀ x) :
    Tendsto (fun n ↦ ∫ x, |(∫ y, g_n n y)⁻¹ * g_n n x - (∫ y, g₀ y)⁻¹ * g₀ x|) atTop (𝓝 0) := by
  set a_n : ℕ → ℝ := fun n ↦ (∫ x, g_n n x)⁻¹
  set a₀ : ℝ := (∫ x, g₀ x)⁻¹
  have ha_lim : Tendsto a_n atTop (𝓝 a₀) := hg_int_lim.inv₀ hg₀_pos.ne'
  have hub : Tendsto (fun n ↦ |a_n n| * (∫ x, |g_n n x - g₀ x|) +
      |a_n n - a₀| * ∫ x, |g₀ x|) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ |a_n n| * ∫ x, |g_n n x - g₀ x|) atTop (𝓝 (|a₀| * 0)) :=
      ha_lim.abs.mul hg_l1
    have h2 : Tendsto (fun n ↦ |a_n n - a₀| * ∫ x, |g₀ x|) atTop (𝓝 (0 * ∫ x, |g₀ x|)) :=
      ((by simpa using (ha_lim.sub_const a₀).abs) :
        Tendsto (fun n ↦ |a_n n - a₀|) atTop (𝓝 0)).mul_const _
    simpa using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub
    (Filter.Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) ?_
  filter_upwards [hg_int_ev] with n hgi
  have h1_int : Integrable (fun x ↦ |a_n n| * |g_n n x - g₀ x|) volume :=
    ((hgi.sub hg₀_int).abs).const_mul |a_n n|
  have h2_int : Integrable (fun x ↦ |a_n n - a₀| * |g₀ x|) volume :=
    hg₀_int.abs.const_mul |a_n n - a₀|
  have hsub_abs : Integrable (fun x ↦ |a_n n * g_n n x - a₀ * g₀ x|) volume :=
    ((hgi.const_mul (a_n n)).sub (hg₀_int.const_mul a₀)).abs
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add h1_int h2_int]
  refine integral_mono hsub_abs (h1_int.add h2_int) fun x ↦ ?_
  calc |a_n n * g_n n x - a₀ * g₀ x|
      = |a_n n * (g_n n x - g₀ x) + (a_n n - a₀) * g₀ x| := by ring_nf
    _ ≤ |a_n n * (g_n n x - g₀ x)| + |(a_n n - a₀) * g₀ x| := abs_add_le _ _
    _ = |a_n n| * |g_n n x - g₀ x| + |a_n n - a₀| * |g₀ x| := by rw [abs_mul, abs_mul]

private lemma bvm_zn_ev {π : EuclideanSpace ℝ (Fin D) → ℝ}
    (hπ_meas : Measurable π) (hπ_nn : ∀ θ, 0 ≤ π θ)
    {f_n : ℕ → EuclideanSpace ℝ (Fin D) → ℝ} (hf_meas : ∀ n, Measurable (f_n n))
    (θ_n : ℕ → EuclideanSpace ℝ (Fin D))
    {g_n : ℕ → EuclideanSpace ℝ (Fin D) → ℝ}
    (hg_def : ∀ n x, g_n n x =
      Real.exp (-(n : ℝ) * (f_n n (θ_n n + (Real.sqrt (n : ℝ))⁻¹ • x) - f_n n (θ_n n))) *
        π (θ_n n + (Real.sqrt (n : ℝ))⁻¹ • x))
    (hg_int_ev : ∀ᶠ n in atTop, Integrable (g_n n) volume)
    {g₀ : EuclideanSpace ℝ (Fin D) → ℝ} (hg₀_pos : 0 < ∫ x, g₀ x)
    (hg_int_lim : Tendsto (fun n ↦ ∫ x, g_n n x) atTop (𝓝 (∫ x, g₀ x))) :
    (∀ {n : ℕ}, 1 ≤ n →
      ∫ x, g_n n x = Real.exp ((n : ℝ) * f_n n (θ_n n)) * (n : ℝ) ^ ((D : ℝ) / 2) *
        ∫ θ, Real.exp (-(n : ℝ) * f_n n θ) * π θ) ∧
    (∀ᶠ n : ℕ in atTop, 0 < ∫ θ, Real.exp (-(n : ℝ) * f_n n θ) * π θ ∧
      Integrable (fun θ ↦ Real.exp (-(n : ℝ) * f_n n θ) * π θ) volume ∧
      posteriorPartitionLIntegral (volume.withDensity fun θ ↦ ENNReal.ofReal (π θ)) f_n n < ∞) := by
  have hgn_eq_zn : ∀ {n : ℕ}, 1 ≤ n →
      ∫ x, g_n n x = Real.exp ((n : ℝ) * f_n n (θ_n n)) * (n : ℝ) ^ ((D : ℝ) / 2) *
        ∫ θ, Real.exp (-(n : ℝ) * f_n n θ) * π θ := fun {n} hn1 ↦ by
    have hfun : g_n n = fun x ↦ Real.exp ((n : ℝ) * f_n n (θ_n n)) *
        (Real.exp (-(n : ℝ) * f_n n (θ_n n + (Real.sqrt (n : ℝ))⁻¹ • x)) *
          π (θ_n n + (Real.sqrt (n : ℝ))⁻¹ • x)) := by
      ext x; rw [hg_def n x, ← mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [hfun, integral_const_mul,
      integral_comp_add_inv_sqrt_smul
        (fun θ ↦ Real.exp (-(n : ℝ) * f_n n θ) * π θ) (θ_n n) hn1, ← mul_assoc]
  refine ⟨hgn_eq_zn, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hg_int_ev,
    hg_int_lim.eventually (lt_mem_nhds hg₀_pos)] with n hn1 hgi hg_pos
  have hfun : (fun x ↦ Real.exp (-(n : ℝ) * f_n n (θ_n n + (Real.sqrt (n : ℝ))⁻¹ • x)) *
      π (θ_n n + (Real.sqrt (n : ℝ))⁻¹ • x)) =
      fun x ↦ Real.exp (-(n : ℝ) * f_n n (θ_n n)) * g_n n x := by
    ext x; rw [hg_def n x, ← mul_assoc, ← Real.exp_add]; congr 2; ring
  have hw_int : Integrable (fun θ ↦ Real.exp (-(n : ℝ) * f_n n θ) * π θ) volume := by
    rw [← integrable_comp_add_inv_sqrt_smul_iff (θ_n n) hn1, hfun]; exact hgi.const_mul _
  have hz_pos : 0 < ∫ θ, Real.exp (-(n : ℝ) * f_n n θ) * π θ := by
    rw [hgn_eq_zn hn1] at hg_pos
    exact pos_of_mul_pos_right hg_pos (by positivity)
  exact ⟨hz_pos, hw_int, by
    rw [posteriorPartitionLIntegral_withDensity_ofReal hπ_meas hπ_nn (hf_meas n) hw_int]
    exact ENNReal.ofReal_lt_top⟩

private lemma bvm_laplace_and_normality {θ₀ : EuclideanSpace ℝ (Fin D)}
    {π : EuclideanSpace ℝ (Fin D) → ℝ} (hπ_meas : Measurable π) (hπ_nn : ∀ θ, 0 ≤ π θ)
    (hπ_pos : 0 < π θ₀) {f_n : ℕ → EuclideanSpace ℝ (Fin D) → ℝ}
    (hf_meas : ∀ n, Measurable (f_n n)) (θ_n : ℕ → EuclideanSpace ℝ (Fin D))
    {H₀ : Matrix (Fin D) (Fin D) ℝ} (hH₀_pos : H₀.PosDef)
    {g_n : ℕ → EuclideanSpace ℝ (Fin D) → ℝ} {g₀ : EuclideanSpace ℝ (Fin D) → ℝ}
    (hg_def : ∀ n x, g_n n x =
      Real.exp (-(n : ℝ) * (f_n n (θ_n n + (Real.sqrt (n : ℝ))⁻¹ • x) - f_n n (θ_n n))) *
        π (θ_n n + (Real.sqrt (n : ℝ))⁻¹ • x))
    (hg₀_eq : ∀ x, g₀ x = Real.exp (-(1 / 2 : ℝ) * ⟪x, H₀.toEuclideanLin x⟫_ℝ) * π θ₀)
    (hg_int_ev : ∀ᶠ n in atTop, Integrable (g_n n) volume)
    (hg₀_int : Integrable g₀ volume) (hg_l1 : Tendsto (fun n ↦ ∫ x, |g_n n x - g₀ x|) atTop (𝓝 0))
    (hg_int_lim : Tendsto (fun n ↦ ∫ x, g_n n x) atTop (𝓝 (∫ x, g₀ x)))
    (hg₀_int_val : ∫ x, g₀ x = π θ₀ * ((2 * Real.pi) ^ ((D : ℝ) / 2) / |H₀.det| ^ (1 / 2 : ℝ)))
    (hgn_eq_zn : ∀ {n : ℕ}, 1 ≤ n →
      ∫ x, g_n n x = Real.exp ((n : ℝ) * f_n n (θ_n n)) * (n : ℝ) ^ ((D : ℝ) / 2) *
        ∫ θ, Real.exp (-(n : ℝ) * f_n n θ) * π θ)
    (hzn_ev : ∀ᶠ n : ℕ in atTop, 0 < ∫ θ, Real.exp (-(n : ℝ) * f_n n θ) * π θ ∧
      Integrable (fun θ ↦ Real.exp (-(n : ℝ) * f_n n θ) * π θ) volume ∧
      posteriorPartitionLIntegral (volume.withDensity fun θ ↦ ENNReal.ofReal (π θ)) f_n n < ∞) :
    Tendsto (fun n : ℕ ↦ (∫ θ, Real.exp (-(n : ℝ) * f_n n θ) * π θ) /
        ((Real.exp (-(n : ℝ) * f_n n (θ_n n)) * π θ₀ / |H₀.det| ^ (1 / 2 : ℝ)) *
          (2 * Real.pi / (n : ℝ)) ^ ((D : ℝ) / 2))) atTop (𝓝 1) ∧
      Tendsto (fun n ↦ ∫ x, |rescaledPosteriorDensity π f_n θ_n n x -
        TauCeti.Probability.multivariateGaussianPDFReal 0 H₀⁻¹ x|) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ tvDist
        ((generalizedPosteriorMeasure (volume.withDensity fun θ ↦ ENNReal.ofReal (π θ))
          f_n n).map (fun θ ↦ Real.sqrt (n : ℝ) • (θ - θ_n n)))
        (multivariateGaussian 0 H₀⁻¹)) atTop (𝓝 0) := by
  have hpi_pos : 0 < (2 * Real.pi) ^ ((D : ℝ) / 2) := Real.rpow_pos_of_pos Real.two_pi_pos _
  have hg₀_int_pos : 0 < ∫ x, g₀ x := by
    rw [hg₀_int_val, abs_of_pos hH₀_pos.det_pos]
    exact mul_pos hπ_pos (div_pos hpi_pos (Real.rpow_pos_of_pos hH₀_pos.det_pos _))
  have hdet_pos : 0 < |H₀.det| ^ (1 / 2 : ℝ) := by
    rw [abs_of_pos hH₀_pos.det_pos]; exact Real.rpow_pos_of_pos hH₀_pos.det_pos _
  have hpi_ne : (2 * Real.pi) ^ ((D : ℝ) / 2) ≠ 0 := hpi_pos.ne'
  have hlaplace : Tendsto (fun n : ℕ ↦ (∫ θ, Real.exp (-(n : ℝ) * f_n n θ) * π θ) /
      ((Real.exp (-(n : ℝ) * f_n n (θ_n n)) * π θ₀ / |H₀.det| ^ (1 / 2 : ℝ)) *
        (2 * Real.pi / (n : ℝ)) ^ ((D : ℝ) / 2))) atTop (𝓝 1) := by
    have hdiv := hg_int_lim.div_const (∫ x, g₀ x)
    rw [div_self hg₀_int_pos.ne'] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    rw [hgn_eq_zn hn1, hg₀_int_val, Real.div_rpow (by positivity) hn_pos.le,
      neg_mul, Real.exp_neg]
    have hexp_ne : Real.exp ((n : ℝ) * f_n n (θ_n n)) ≠ 0 := (Real.exp_pos _).ne'
    have hnrpow_ne : (n : ℝ) ^ ((D : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    field_simp [hexp_ne, hnrpow_ne, hpi_ne, hπ_pos.ne', hdet_pos.ne']
  have hl1_normality : Tendsto (fun n ↦ ∫ x, |rescaledPosteriorDensity π f_n θ_n n x -
      TauCeti.Probability.multivariateGaussianPDFReal 0 H₀⁻¹ x|) atTop (𝓝 0) := by
    refine (bvm_scaled_l1_of_l1 hg_int_ev hg₀_int hg_l1 hg_int_lim hg₀_int_pos).congr' ?_
    filter_upwards [eventually_ge_atTop 1, hzn_ev] with n hn1 ⟨hz_pos, _, _⟩
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hqn_eq : rescaledPosteriorDensity π f_n θ_n n x = (∫ y, g_n n y)⁻¹ * g_n n x := by
      rw [rescaledPosteriorDensity_apply, posteriorDensity_apply, hg_def n x]
      have hexp_split : Real.exp (-(n : ℝ) *
          (f_n n (θ_n n + (Real.sqrt (n : ℝ))⁻¹ • x) - f_n n (θ_n n))) =
          Real.exp ((n : ℝ) * f_n n (θ_n n)) *
            Real.exp (-(n : ℝ) * f_n n (θ_n n + (Real.sqrt (n : ℝ))⁻¹ • x)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hgn_eq_zn hn1, hexp_split, show -(D : ℝ) / 2 = -((D : ℝ) / 2) by ring,
        Real.rpow_neg hn_pos.le]
      have hexp_ne : Real.exp ((n : ℝ) * f_n n (θ_n n)) ≠ 0 := (Real.exp_pos _).ne'
      have hnrpow_ne : (n : ℝ) ^ ((D : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
      field_simp [hexp_ne, hnrpow_ne, hz_pos.ne']
    have hg0_eq : TauCeti.Probability.multivariateGaussianPDFReal 0 H₀⁻¹ x =
        (∫ y, g₀ y)⁻¹ * g₀ x := by
      rw [hg₀_eq x, hg₀_int_val, gaussianPDFReal_inv_eq hH₀_pos x,
        show -(D : ℝ) / 2 = -((D : ℝ) / 2) by ring,
        Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      field_simp [hπ_pos.ne', hdet_pos.ne', hpi_ne]
    dsimp only; rw [hqn_eq, hg0_eq]
  have hpdf_int : Integrable (TauCeti.Probability.multivariateGaussianPDFReal 0 H₀⁻¹) volume := by
    rw [funext (gaussianPDFReal_inv_eq hH₀_pos)]
    exact (integrable_and_integral_exp_neg_half_quad hH₀_pos).1.const_mul _
  have htv_normality : Tendsto (fun n ↦ tvDist
      ((generalizedPosteriorMeasure (volume.withDensity fun θ ↦ ENNReal.ofReal (π θ))
        f_n n).map (fun θ ↦ Real.sqrt (n : ℝ) • (θ - θ_n n)))
      (multivariateGaussian 0 H₀⁻¹)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl1_normality
      (Filter.Eventually.of_forall fun _ ↦ tvDist_nonneg) ?_
    filter_upwards [eventually_ge_atTop 1, hzn_ev] with n hn1 ⟨hz_pos, hw_int, _⟩
    obtain ⟨hpost_nn, hpost_int, _, _⟩ :=
      isProbabilityDensity_posteriorDensity hπ_meas hπ_nn (hf_meas n) hw_int hz_pos
    have hqn_int : Integrable (rescaledPosteriorDensity π f_n θ_n n) volume :=
      ((integrable_comp_add_inv_sqrt_smul_iff (θ_n n) hn1).mpr hpost_int).mul_const _
    rw [map_rescaled_generalizedPosteriorMeasure_eq hπ_meas hπ_nn θ_n hn1 (hf_meas n) hw_int hz_pos,
      TauCeti.Probability.multivariateGaussian_eq_withDensity hH₀_pos.inv 0,
      TauCeti.Probability.multivariateGaussianPDF_def]
    exact tvDist_withDensity_ofReal_le_integral_abs volume hqn_int hpdf_int
      (fun _ ↦ mul_nonneg (hpost_nn _) (Real.rpow_nonneg (Nat.cast_nonneg n) _))
      (TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 H₀⁻¹)
  exact ⟨hlaplace, hl1_normality, htv_normality⟩

private lemma bvm_conc_of_normality {θ₀ : EuclideanSpace ℝ (Fin D)}
    {π : EuclideanSpace ℝ (Fin D) → ℝ} (hπ_meas : Measurable π) (hπ_nn : ∀ θ, 0 ≤ π θ)
    {f_n : ℕ → EuclideanSpace ℝ (Fin D) → ℝ} (hf_meas : ∀ n, Measurable (f_n n))
    {θ_n : ℕ → EuclideanSpace ℝ (Fin D)} (hθ_n : Tendsto θ_n atTop (𝓝 θ₀))
    {H₀ : Matrix (Fin D) (Fin D) ℝ} (hH₀_pos : H₀.PosDef)
    (hzn_ev : ∀ᶠ n : ℕ in atTop, 0 < ∫ θ, Real.exp (-(n : ℝ) * f_n n θ) * π θ ∧
      Integrable (fun θ ↦ Real.exp (-(n : ℝ) * f_n n θ) * π θ) volume ∧
      posteriorPartitionLIntegral (volume.withDensity fun θ ↦ ENNReal.ofReal (π θ)) f_n n < ∞)
    (hl1_normality : Tendsto (fun n ↦ ∫ x, |rescaledPosteriorDensity π f_n θ_n n x -
      TauCeti.Probability.multivariateGaussianPDFReal 0 H₀⁻¹ x|) atTop (𝓝 0)) :
    (∀ ε > 0, Tendsto (fun n ↦ ∫ θ in Metric.ball θ₀ ε, posteriorDensity π f_n n θ)
      atTop (𝓝 1)) ∧
    (∀ ε > 0, Tendsto (fun n ↦
      (generalizedPosteriorMeasure (volume.withDensity fun θ ↦ ENNReal.ofReal (π θ))
        f_n n).real (Metric.ball θ₀ ε)) atTop (𝓝 1)) := by
  obtain ⟨hquad_int, hquad_val⟩ := integrable_and_integral_exp_neg_half_quad hH₀_pos
  have hpdf_int : Integrable (TauCeti.Probability.multivariateGaussianPDFReal 0 H₀⁻¹) volume := by
    rw [funext (gaussianPDFReal_inv_eq hH₀_pos)]; exact hquad_int.const_mul _
  have hconc_dens : ∀ r > 0,
      Tendsto (fun n ↦ ∫ θ in Metric.ball θ₀ r, posteriorDensity π f_n n θ) atTop (𝓝 1) := by
    have hpost_prob_ev : ∀ᶠ n in atTop,
        (∀ θ, 0 ≤ posteriorDensity π f_n n θ) ∧ Integrable (posteriorDensity π f_n n) volume ∧
          ∫ θ, posteriorDensity π f_n n θ = 1 :=
      hzn_ev.mono fun n ⟨hz_pos, hw_int, _⟩ ↦
        let ⟨h1, h2, h3, _⟩ :=
          isProbabilityDensity_posteriorDensity hπ_meas hπ_nn (hf_meas n) hw_int hz_pos
        ⟨h1, h2, h3⟩
    have hgauss_int1 : ∫ x, TauCeti.Probability.multivariateGaussianPDFReal 0 H₀⁻¹ x = 1 := by
      rw [funext (gaussianPDFReal_inv_eq hH₀_pos), integral_const_mul, hquad_val,
        show -(D : ℝ) / 2 = -((D : ℝ) / 2) by ring,
        Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      have hdet_pos : 0 < |H₀.det| ^ (1 / 2 : ℝ) := by
        rw [abs_of_pos hH₀_pos.det_pos]; exact Real.rpow_pos_of_pos hH₀_pos.det_pos _
      have hpi_ne : (2 * Real.pi) ^ ((D : ℝ) / 2) ≠ 0 :=
        (Real.rpow_pos_of_pos Real.two_pi_pos _).ne'
      field_simp [hdet_pos.ne', hpi_ne]
    exact tendsto_concentration_of_rescaled_density_l1 hθ_n hpost_prob_ev
      ⟨TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 H₀⁻¹, hpdf_int, hgauss_int1⟩
      hl1_normality
  have hconc_meas : ∀ r > 0, Tendsto (fun n ↦
      (generalizedPosteriorMeasure (volume.withDensity fun θ ↦ ENNReal.ofReal (π θ))
        f_n n).real (Metric.ball θ₀ r)) atTop (𝓝 1) := fun r hr ↦
    (hconc_dens r hr).congr' (hzn_ev.mono fun n ⟨hz_pos, hw_int, _⟩ ↦
      ((isProbabilityDensity_posteriorDensity hπ_meas hπ_nn (hf_meas n) hw_int hz_pos).2.2.2
        measurableSet_ball).symm)
  exact ⟨hconc_dens, hconc_meas⟩

private lemma coe_lt_liminf_biInf_fam_iff {Θ : Type*} {f_n : ℕ → Θ → ℝ} {s : ℕ → Set Θ}
    {c : ℝ} :
    (c : EReal) < Filter.liminf (fun n ↦ ⨅ θ ∈ s n, (f_n n θ : EReal)) atTop ↔
      ∃ β : ℝ, 0 < β ∧ ∀ᶠ n in atTop, ∀ θ ∈ s n, c + β ≤ f_n n θ := by
  refine ⟨fun hL ↦ ?_, fun ⟨β, hβ, hev⟩ ↦ ?_⟩
  · have hβ_ex : ∃ β : ℝ, 0 < β ∧
        ((c + β : ℝ) : EReal) < Filter.liminf (fun n ↦ ⨅ θ ∈ s n, (f_n n θ : EReal)) atTop := by
      generalize Filter.liminf (fun n ↦ ⨅ θ ∈ s n, (f_n n θ : EReal)) atTop = L at hL ⊢
      induction L using EReal.rec with
      | bot => exact absurd hL not_lt_bot
      | coe r =>
        have hcr : c < r := EReal.coe_lt_coe_iff.mp hL
        exact ⟨(r - c) / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
      | top => exact ⟨1, zero_lt_one, EReal.coe_lt_top (c + 1)⟩
    obtain ⟨β, hβ, hcβ⟩ := hβ_ex
    refine ⟨β, hβ, (eventually_lt_of_lt_liminf hcβ).mono fun n hn θ hθ ↦ ?_⟩
    exact (EReal.coe_lt_coe_iff.mp (hn.trans_le (biInf_le (fun θ' ↦ (f_n n θ' : EReal)) hθ))).le
  · have hle : ((c + β : ℝ) : EReal) ≤
        Filter.liminf (fun n ↦ ⨅ θ ∈ s n, (f_n n θ : EReal)) atTop := by
      refine le_liminf_of_le (by isBoundedDefault) (hev.mono fun n hn ↦ ?_)
      exact le_iInf₂ fun θ hθ ↦ EReal.coe_le_coe_iff.mpr (hn θ hθ)
    exact (EReal.coe_lt_coe_iff.mpr (by linarith)).trans_le hle

private lemma bvm_majorized_hh_int_and_lim {θ₀ : EuclideanSpace ℝ (Fin D)}
    {π : EuclideanSpace ℝ (Fin D) → ℝ} (hπ_nn : ∀ θ, 0 ≤ π θ)
    (hπ_integrable : Integrable π volume) (hπ_int1 : ∫ θ, π θ = 1)
    (θ_n : ℕ → EuclideanSpace ℝ (Fin D)) {H_n : ℕ → Matrix (Fin D) (Fin D) ℝ}
    {H₀ : Matrix (Fin D) (Fin D) ℝ} (hH_lim : Tendsto H_n atTop (𝓝 H₀))
    {α β_low ε δ : ℝ} (hβ_low_pos : 0 < β_low)
    (hA₀_pos : (H₀ - α • (1 : Matrix (Fin D) (Fin D) ℝ)).PosDef)
    (hAn_pos : ∀ᶠ n in atTop, (H_n n - α • (1 : Matrix (Fin D) (Fin D) ℝ)).PosDef)
    (hAn_lower_ev : ∀ᶠ n in atTop, ∀ x : EuclideanSpace ℝ (Fin D),
      β_low * ‖x‖ ^ 2 ≤ ⟪x, (H_n n - α • (1 : Matrix (Fin D) (Fin D) ℝ)).toEuclideanLin x⟫_ℝ)
    (hε_pos : 0 < ε) (hδ_pos : 0 < δ) (hπ_pos : 0 < π θ₀) :
    let h₀ : EuclideanSpace ℝ (Fin D) → ℝ := fun x ↦
      Real.exp (-(1 / 2 : ℝ) * ⟪x, (H₀ - α • 1).toEuclideanLin x⟫_ℝ) * (2 * π θ₀)
    Integrable h₀ volume ∧
      (∀ᶠ n in atTop, Integrable (bvmMajorantFn π θ_n H_n α ε δ (π θ₀) n) volume) ∧
      (∀ x, Tendsto (fun n ↦ bvmMajorantFn π θ_n H_n α ε δ (π θ₀) n x) atTop (𝓝 (h₀ x))) ∧
      Tendsto (fun n ↦ ∫ x, bvmMajorantFn π θ_n H_n α ε δ (π θ₀) n x) atTop (𝓝 (∫ x, h₀ x)) := by
  intro h₀
  let A_n : ℕ → Matrix (Fin D) (Fin D) ℝ := fun n ↦ H_n n - α • 1
  let B_n : ℕ → Set (EuclideanSpace ℝ (Fin D)) := fun n ↦ Metric.ball 0 (ε * Real.sqrt (n : ℝ))
  let h_n : ℕ → EuclideanSpace ℝ (Fin D) → ℝ := bvmMajorantFn π θ_n H_n α ε δ (π θ₀)
  obtain ⟨hh₀_exp_int, _⟩ := integrable_and_integral_exp_neg_half_quad hA₀_pos
  have hh₀_int : Integrable h₀ volume := hh₀_exp_int.mul_const (2 * π θ₀)
  have hh_pt : ∀ x, Tendsto (fun n ↦ h_n n x) atTop (𝓝 (h₀ x)) :=
    bvm_pt_h_n hH_lim hε_pos π θ_n
  have hcore_lim := tendsto_core_majorant_integral (hH_lim.sub_const _) hβ_low_pos hAn_lower_ev
    hε_pos (2 * π θ₀) (by positivity)
  have htail_lim := bvm_tail_lim hπ_nn hπ_integrable hπ_int1 θ_n (ε := ε) hδ_pos
  have hh_int : ∀ᶠ n in atTop, Integrable (h_n n) volume := by
    filter_upwards [eventually_ge_atTop 1, hAn_pos] with n hn1 hAn_p
    obtain ⟨hAn_exp_int, _⟩ := integrable_and_integral_exp_neg_half_quad hAn_p
    exact ((hAn_exp_int.mul_const (2 * π θ₀)).indicator measurableSet_ball).add
      ((((integrable_comp_add_inv_sqrt_smul_iff (θ_n n) hn1).mpr hπ_integrable).const_mul
        (Real.exp (-(n : ℝ) * (δ / 2)))).indicator measurableSet_ball.compl)
  have hh_lim : Tendsto (fun n ↦ ∫ x, h_n n x) atTop (𝓝 (∫ x, h₀ x)) := by
    have hadd : Tendsto (fun n ↦
        (∫ x, (B_n n).indicator
          (fun y ↦ Real.exp (-(1 / 2 : ℝ) * ⟪y, (A_n n).toEuclideanLin y⟫_ℝ) * (2 * π θ₀)) x) +
        (∫ x, (B_n n)ᶜ.indicator
          (fun y ↦ Real.exp (-(n : ℝ) * (δ / 2)) * π (θ_n n + (Real.sqrt (n : ℝ))⁻¹ • y)) x))
        atTop (𝓝 ((∫ x, h₀ x) + 0)) := hcore_lim.add htail_lim
    rw [add_zero] at hadd
    refine hadd.congr' ?_
    filter_upwards [eventually_ge_atTop 1, hAn_pos] with n hn1 hAn_p
    obtain ⟨hAn_exp_int, _⟩ := integrable_and_integral_exp_neg_half_quad hAn_p
    exact (integral_add ((hAn_exp_int.mul_const (2 * π θ₀)).indicator measurableSet_ball)
      ((((integrable_comp_add_inv_sqrt_smul_iff (θ_n n) hn1).mpr hπ_integrable).const_mul
        (Real.exp (-(n : ℝ) * (δ / 2)))).indicator measurableSet_ball.compl)).symm
  exact ⟨hh₀_int, hh_int, hh_pt, hh_lim⟩

private lemma bvm_majorized_of_params {θ₀ : EuclideanSpace ℝ (Fin D)}
    {π : EuclideanSpace ℝ (Fin D) → ℝ} (hπ_meas : Measurable π) (hπ_nn : ∀ θ, 0 ≤ π θ)
    (hπ_integrable : Integrable π volume) (hπ_int1 : ∫ θ, π θ = 1)
    (hπ_cont : ContinuousAt π θ₀) (hπ_pos : 0 < π θ₀)
    {f_n : ℕ → EuclideanSpace ℝ (Fin D) → ℝ} (hf_meas : ∀ n, Measurable (f_n n))
    {θ_n : ℕ → EuclideanSpace ℝ (Fin D)} (hθ_n : Tendsto θ_n atTop (𝓝 θ₀))
    {H_n : ℕ → Matrix (Fin D) (Fin D) ℝ} {H₀ : Matrix (Fin D) (Fin D) ℝ}
    (hH_lim : Tendsto H_n atTop (𝓝 H₀)) (hH₀_pos : H₀.PosDef)
    {r_n : ℕ → EuclideanSpace ℝ (Fin D) → ℝ}
    (hrep : ∀ᶠ n in atTop, ∀ θ, f_n n θ = f_n n (θ_n n) +
      (1 / 2 : ℝ) * ⟪θ - θ_n n, (H_n n).toEuclideanLin (θ - θ_n n)⟫_ℝ + r_n n (θ - θ_n n))
    {α β_low ε₀ c₀ ε δ : ℝ} (hα_pos : 0 < α) (hβ_low_pos : 0 < β_low)
    (hA₀_pos : (H₀ - α • (1 : Matrix (Fin D) (Fin D) ℝ)).PosDef)
    (hAn_pos : ∀ᶠ n in atTop, (H_n n - α • (1 : Matrix (Fin D) (Fin D) ℝ)).PosDef)
    (hAn_lower_ev : ∀ᶠ n in atTop, ∀ x : EuclideanSpace ℝ (Fin D),
      β_low * ‖x‖ ^ 2 ≤ ⟪x, (H_n n - α • (1 : Matrix (Fin D) (Fin D) ℝ)).toEuclideanLin x⟫_ℝ)
    (hε₀_pos : 0 < ε₀) (hc₀_pos : 0 < c₀) (hε_pos : 0 < ε) (hε_lt_ε₀ : ε < ε₀)
    (hε_c₀ : c₀ * ε ≤ α / 4) (hδ_pos : 0 < δ)
    (hr_ev : ∀ᶠ n in atTop, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin D)) ε₀,
      |r_n n x| ≤ c₀ * ‖x‖ ^ 3)
    (hδ_ev : ∀ᶠ n in atTop, ∀ θ ∈ (Metric.ball (θ_n n) ε)ᶜ, δ ≤ f_n n θ - f_n n (θ_n n))
    (h2ε_pi : ∀ θ ∈ Metric.ball θ₀ (2 * ε), π θ ≤ 2 * π θ₀) :
    (∀ᶠ n : ℕ in atTop, Integrable (fun x ↦
      Real.exp (-(n : ℝ) * (f_n n (θ_n n + (Real.sqrt (n : ℝ))⁻¹ • x) - f_n n (θ_n n))) *
        π (θ_n n + (Real.sqrt (n : ℝ))⁻¹ • x)) volume) ∧
      Integrable (fun x ↦ Real.exp (-(1 / 2 : ℝ) * ⟪x, H₀.toEuclideanLin x⟫_ℝ) * π θ₀) volume ∧
      Tendsto (fun n : ℕ ↦ ∫ x,
        |Real.exp (-(n : ℝ) * (f_n n (θ_n n + (Real.sqrt (n : ℝ))⁻¹ • x) - f_n n (θ_n n))) *
          π (θ_n n + (Real.sqrt (n : ℝ))⁻¹ • x) -
          Real.exp (-(1 / 2 : ℝ) * ⟪x, H₀.toEuclideanLin x⟫_ℝ) * π θ₀|) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ ∫ x,
        Real.exp (-(n : ℝ) * (f_n n (θ_n n + (Real.sqrt (n : ℝ))⁻¹ • x) - f_n n (θ_n n))) *
          π (θ_n n + (Real.sqrt (n : ℝ))⁻¹ • x)) atTop
        (𝓝 (∫ x, Real.exp (-(1 / 2 : ℝ) * ⟪x, H₀.toEuclideanLin x⟫_ℝ) * π θ₀)) ∧
      (∫ x, Real.exp (-(1 / 2 : ℝ) * ⟪x, H₀.toEuclideanLin x⟫_ℝ) * π θ₀) =
        π θ₀ * ((2 * Real.pi) ^ ((D : ℝ) / 2) / |H₀.det| ^ (1 / 2 : ℝ)) := by
  let g_n : ℕ → EuclideanSpace ℝ (Fin D) → ℝ := fun n x ↦
    Real.exp (-(n : ℝ) * (f_n n (θ_n n + (Real.sqrt (n : ℝ))⁻¹ • x) - f_n n (θ_n n))) *
      π (θ_n n + (Real.sqrt (n : ℝ))⁻¹ • x)
  let g₀ : EuclideanSpace ℝ (Fin D) → ℝ := fun x ↦
    Real.exp (-(1 / 2 : ℝ) * ⟪x, H₀.toEuclideanLin x⟫_ℝ) * π θ₀
  let h_n : ℕ → EuclideanSpace ℝ (Fin D) → ℝ := bvmMajorantFn π θ_n H_n α ε δ (π θ₀)
  obtain ⟨hg₀_exp_int, hg₀_exp_val⟩ := integrable_and_integral_exp_neg_half_quad hH₀_pos
  have hg₀_int : Integrable g₀ volume := hg₀_exp_int.mul_const (π θ₀)
  obtain ⟨hh₀_int, hh_int, hh_pt, hh_lim⟩ := bvm_majorized_hh_int_and_lim hπ_nn hπ_integrable
    hπ_int1 θ_n hH_lim hβ_low_pos hA₀_pos hAn_pos hAn_lower_ev hε_pos hδ_pos hπ_pos
  have hg_pt : ∀ x, Tendsto (fun n ↦ g_n n x) atTop (𝓝 (g₀ x)) :=
    bvm_pt_g_n hπ_cont hθ_n hH_lim hrep hε₀_pos hr_ev
  have hdom : ∀ᶠ n in atTop, ∀ x, 0 ≤ g_n n x ∧ g_n n x ≤ h_n n x :=
    bvm_dom_majorant hπ_nn hθ_n hrep hα_pos hc₀_pos hε_pos hε_lt_ε₀ hε_c₀ hδ_pos hr_ev
      hδ_ev h2ε_pi
  have hg_meas : ∀ᶠ n in atTop, AEStronglyMeasurable (g_n n) volume :=
    Filter.Eventually.of_forall fun n ↦ by
      have haff : Measurable (fun x : EuclideanSpace ℝ (Fin D) ↦
          θ_n n + (Real.sqrt (n : ℝ))⁻¹ • x) := by fun_prop
      exact ((Real.continuous_exp.measurable.comp
        (measurable_const.mul (((hf_meas n).comp haff).sub measurable_const))).mul
        (hπ_meas.comp haff)).aestronglyMeasurable
  obtain ⟨hg_int_ev, hg_l1, hg_int_lim⟩ :=
    tendsto_l1_and_integral_of_majorized hg_meas hh_int hg₀_int hh₀_int hdom hg_pt hh_pt hh_lim
  have hg₀_int_val : ∫ x, g₀ x =
      π θ₀ * ((2 * Real.pi) ^ ((D : ℝ) / 2) / |H₀.det| ^ (1 / 2 : ℝ)) := by
    dsimp [g₀]; rw [integral_mul_const, hg₀_exp_val, mul_comm]
  exact ⟨hg_int_ev, hg₀_int, hg_l1, hg_int_lim, hg₀_int_val⟩

private lemma bvm_majorized_of_quad {θ₀ : EuclideanSpace ℝ (Fin D)}
    {π : EuclideanSpace ℝ (Fin D) → ℝ} (hπ_meas : Measurable π) (hπ_nn : ∀ θ, 0 ≤ π θ)
    (hπ_int1 : ∫ θ, π θ = 1) (hπ_cont : ContinuousAt π θ₀) (hπ_pos : 0 < π θ₀)
    {f_n : ℕ → EuclideanSpace ℝ (Fin D) → ℝ} (hf_meas : ∀ n, Measurable (f_n n))
    {θ_n : ℕ → EuclideanSpace ℝ (Fin D)} (hθ_n : Tendsto θ_n atTop (𝓝 θ₀))
    {H_n : ℕ → Matrix (Fin D) (Fin D) ℝ} {H₀ : Matrix (Fin D) (Fin D) ℝ}
    (hH_symm : ∀ᶠ n in atTop, (H_n n).IsSymm) (hH_lim : Tendsto H_n atTop (𝓝 H₀))
    (hH₀_pos : H₀.PosDef) {r_n : ℕ → EuclideanSpace ℝ (Fin D) → ℝ}
    (hrep : ∀ᶠ n in atTop, ∀ θ, f_n n θ = f_n n (θ_n n) +
      (1 / 2 : ℝ) * ⟪θ - θ_n n, (H_n n).toEuclideanLin (θ - θ_n n)⟫_ℝ + r_n n (θ - θ_n n))
    (hr_n : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ n in atTop,
      ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin D)) ε₀, |r_n n x| ≤ c₀ * ‖x‖ ^ 3)
    (hliminf : ∀ ε > 0, (0 : EReal) < Filter.liminf
      (fun n ↦ ⨅ θ ∈ (Metric.ball (θ_n n) ε)ᶜ, ((f_n n θ - f_n n (θ_n n) : ℝ) : EReal)) atTop) :
    (∀ᶠ n : ℕ in atTop, Integrable (fun x ↦
      Real.exp (-(n : ℝ) * (f_n n (θ_n n + (Real.sqrt (n : ℝ))⁻¹ • x) - f_n n (θ_n n))) *
        π (θ_n n + (Real.sqrt (n : ℝ))⁻¹ • x)) volume) ∧
      Integrable (fun x ↦ Real.exp (-(1 / 2 : ℝ) * ⟪x, H₀.toEuclideanLin x⟫_ℝ) * π θ₀) volume ∧
      Tendsto (fun n : ℕ ↦ ∫ x,
        |Real.exp (-(n : ℝ) * (f_n n (θ_n n + (Real.sqrt (n : ℝ))⁻¹ • x) - f_n n (θ_n n))) *
          π (θ_n n + (Real.sqrt (n : ℝ))⁻¹ • x) -
          Real.exp (-(1 / 2 : ℝ) * ⟪x, H₀.toEuclideanLin x⟫_ℝ) * π θ₀|) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ ∫ x,
        Real.exp (-(n : ℝ) * (f_n n (θ_n n + (Real.sqrt (n : ℝ))⁻¹ • x) - f_n n (θ_n n))) *
          π (θ_n n + (Real.sqrt (n : ℝ))⁻¹ • x)) atTop
        (𝓝 (∫ x, Real.exp (-(1 / 2 : ℝ) * ⟪x, H₀.toEuclideanLin x⟫_ℝ) * π θ₀)) ∧
      (∫ x, Real.exp (-(1 / 2 : ℝ) * ⟪x, H₀.toEuclideanLin x⟫_ℝ) * π θ₀) =
        π θ₀ * ((2 * Real.pi) ^ ((D : ℝ) / 2) / |H₀.det| ^ (1 / 2 : ℝ)) := by
  have hπ_integrable : Integrable π volume := by
    by_contra hnot; linarith [integral_undef hnot]
  obtain ⟨ε₀, hε₀_pos, c₀, hc₀_pos, hr_ev⟩ := hr_n
  obtain ⟨α, hα_pos, hA₀_pos, hAn_pos, β_low, hβ_low_pos, hAn_lower_ev⟩ :=
    exists_rayleigh_gap_and_uniform_lower hH_symm hH_lim hH₀_pos
  obtain ⟨ε_pi, hε_pi_pos, hε_pi_ball⟩ := Metric.continuousAt_iff.mp hπ_cont (π θ₀) hπ_pos
  let ε : ℝ := min (min (ε₀ / 2) (α / (4 * c₀))) (ε_pi / 4)
  have hε_pos : 0 < ε := lt_min (lt_min (half_pos hε₀_pos)
    (div_pos hα_pos (mul_pos (by norm_num) hc₀_pos))) (div_pos hε_pi_pos (by norm_num))
  have hε_lt_ε₀ : ε < ε₀ := (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt
    (half_lt_self hε₀_pos))
  have hε_c₀ : c₀ * ε ≤ α / 4 := by
    calc c₀ * ε ≤ c₀ * (α / (4 * c₀)) :=
          mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_right _ _)) hc₀_pos.le
      _ = α / 4 := by field_simp [hc₀_pos.ne']
  have h2ε_pi : ∀ θ ∈ Metric.ball θ₀ (2 * ε), π θ ≤ 2 * π θ₀ := fun θ hθ ↦ by
    have hlt : dist θ θ₀ < ε_pi := (Metric.mem_ball.mp hθ).trans_le
      (by linarith [min_le_right (min (ε₀ / 2) (α / (4 * c₀))) (ε_pi / 4)])
    have hd := hε_pi_ball hlt
    rw [Real.dist_eq] at hd; linarith [(abs_lt.mp hd).2]
  obtain ⟨δ, hδ_pos, hδ_ev⟩ := coe_lt_liminf_biInf_fam_iff.mp (hliminf ε hε_pos)
  exact bvm_majorized_of_params hπ_meas hπ_nn hπ_integrable hπ_int1 hπ_cont hπ_pos hf_meas hθ_n
    hH_lim hH₀_pos hrep hα_pos hβ_low_pos hA₀_pos hAn_pos hAn_lower_ev hε₀_pos hc₀_pos hε_pos
    hε_lt_ε₀ hε_c₀ hδ_pos hr_ev (by simpa using hδ_ev) h2ε_pi

/-- Deterministic Bernstein–von Mises theorem and Laplace approximation: under a local quadratic
representation `f_n(θ) = f_n(θ_n) + (1/2) ⟪θ - θ_n, H_n (θ - θ_n)⟫ + r_n(θ - θ_n)` with `θ_n → θ₀`,
eventually symmetric `H_n → H₀` (`H₀.PosDef`), uniform cubic remainder bound `|r_n(x)| ≤ c₀ ‖x‖^3`
near `0`, and exterior `liminf` separation outside `Metric.ball (θ_n n) ε`, the partition integrals
are eventually finite and strictly positive and satisfy the Laplace approximation, the `√n`-rescaled
posterior densities converge in `L¹` (and the rescaled posterior measures converge in `tvDist`) to
`multivariateGaussian 0 H₀⁻¹`, and the posteriors concentrate at `θ₀`. -/
theorem bvm_and_laplace_of_quadratic_expansion
    {θ₀ : EuclideanSpace ℝ (Fin D)} {π : EuclideanSpace ℝ (Fin D) → ℝ}
    (hπ_meas : Measurable π) (hπ_nn : ∀ θ, 0 ≤ π θ) (hπ_int1 : ∫ θ, π θ = 1)
    (hπ_cont : ContinuousAt π θ₀) (hπ_pos : 0 < π θ₀)
    {f_n : ℕ → EuclideanSpace ℝ (Fin D) → ℝ} (hf_meas : ∀ n, Measurable (f_n n))
    {θ_n : ℕ → EuclideanSpace ℝ (Fin D)} (hθ_n : Tendsto θ_n atTop (𝓝 θ₀))
    {H_n : ℕ → Matrix (Fin D) (Fin D) ℝ} {H₀ : Matrix (Fin D) (Fin D) ℝ}
    (hH_symm : ∀ᶠ n in atTop, (H_n n).IsSymm) (hH_lim : Tendsto H_n atTop (𝓝 H₀))
    (hH₀_pos : H₀.PosDef) {r_n : ℕ → EuclideanSpace ℝ (Fin D) → ℝ}
    (hrep : ∀ᶠ n in atTop, ∀ θ, f_n n θ = f_n n (θ_n n) +
      (1 / 2 : ℝ) * ⟪θ - θ_n n, (H_n n).toEuclideanLin (θ - θ_n n)⟫_ℝ + r_n n (θ - θ_n n))
    (hr_n : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ n in atTop,
      ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin D)) ε₀, |r_n n x| ≤ c₀ * ‖x‖ ^ 3)
    (hliminf : ∀ ε > 0, (0 : EReal) < Filter.liminf
      (fun n ↦ ⨅ θ ∈ (Metric.ball (θ_n n) ε)ᶜ, ((f_n n θ - f_n n (θ_n n) : ℝ) : EReal)) atTop) :
    (∀ᶠ n : ℕ in atTop, 0 < ∫ θ, Real.exp (-(n : ℝ) * f_n n θ) * π θ ∧
      Integrable (fun θ ↦ Real.exp (-(n : ℝ) * f_n n θ) * π θ) volume ∧
      posteriorPartitionLIntegral (volume.withDensity fun θ ↦ ENNReal.ofReal (π θ)) f_n n < ∞) ∧
      (∀ ε > 0, Tendsto (fun n ↦ ∫ θ in Metric.ball θ₀ ε, posteriorDensity π f_n n θ)
        atTop (𝓝 1)) ∧
      (∀ ε > 0, Tendsto (fun n ↦
        (generalizedPosteriorMeasure (volume.withDensity fun θ ↦ ENNReal.ofReal (π θ))
          f_n n).real (Metric.ball θ₀ ε)) atTop (𝓝 1)) ∧
      Tendsto (fun n : ℕ ↦ (∫ θ, Real.exp (-(n : ℝ) * f_n n θ) * π θ) /
        ((Real.exp (-(n : ℝ) * f_n n (θ_n n)) * π θ₀ / |H₀.det| ^ (1 / 2 : ℝ)) *
          (2 * Real.pi / (n : ℝ)) ^ ((D : ℝ) / 2))) atTop (𝓝 1) ∧
      Tendsto (fun n ↦ ∫ x, |rescaledPosteriorDensity π f_n θ_n n x -
        TauCeti.Probability.multivariateGaussianPDFReal 0 H₀⁻¹ x|) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ tvDist
        ((generalizedPosteriorMeasure (volume.withDensity fun θ ↦ ENNReal.ofReal (π θ))
          f_n n).map (fun θ ↦ Real.sqrt (n : ℝ) • (θ - θ_n n)))
        (multivariateGaussian 0 H₀⁻¹)) atTop (𝓝 0) := by
  obtain ⟨hg_int_ev, hg₀_int, hg_l1, hg_int_lim, hg₀_int_val⟩ :=
    bvm_majorized_of_quad hπ_meas hπ_nn hπ_int1 hπ_cont hπ_pos hf_meas hθ_n hH_symm hH_lim hH₀_pos
      hrep hr_n hliminf
  have hg₀_int_pos : 0 < ∫ x, Real.exp (-(1 / 2 : ℝ) * ⟪x, H₀.toEuclideanLin x⟫_ℝ) * π θ₀ := by
    rw [hg₀_int_val, abs_of_pos hH₀_pos.det_pos]
    exact mul_pos hπ_pos (div_pos (Real.rpow_pos_of_pos Real.two_pi_pos _)
      (Real.rpow_pos_of_pos hH₀_pos.det_pos _))
  obtain ⟨hgn_eq_zn, hzn_ev⟩ := bvm_zn_ev hπ_meas hπ_nn hf_meas θ_n (fun _ _ ↦ rfl)
    hg_int_ev hg₀_int_pos hg_int_lim
  obtain ⟨hlaplace, hl1_normality, htv_normality⟩ := bvm_laplace_and_normality hπ_meas hπ_nn
    hπ_pos hf_meas θ_n hH₀_pos (fun _ _ ↦ rfl) (fun _ ↦ rfl) hg_int_ev hg₀_int hg_l1 hg_int_lim
    hg₀_int_val hgn_eq_zn hzn_ev
  obtain ⟨hconc_dens, hconc_meas⟩ := bvm_conc_of_normality hπ_meas hπ_nn hf_meas hθ_n hH₀_pos
    hzn_ev hl1_normality
  exact ⟨hzn_ev, hconc_dens, hconc_meas, hlaplace, hl1_normality, htv_normality⟩

end BernsteinVonMisesProof

end Papers.arxiv_1907_09611

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lê Văn Thành, Nguyen Ngoc Tu, "Error bounds
   in normal approximation for the squared-length of total spin in the mean field classical
   $N$-vector models", arXiv:1903.02216, https://arxiv.org/abs/1903.02216, DOI:
   https://doi.org/10.1214/19-ECP218. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Ratio
public import PaperLib.MeasureTheory.Integral.SphereSlice
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Spherical Slice Integration and von Mises–Fisher Moments

This module sets up the unit sphere $\mathbb{S}^{N-1} \subset \mathbb{R}^N$, its uniform
probability measure $\mu$, the von Mises–Fisher family $\mathrm{vMF}(v)$ with density
proportional to $\exp\langle x, v\rangle$, and exact formulas for its first and second moments
in terms of the modified Bessel ratio $A_{N/2 - 1}(\|v\|) / \|v\|$.

## Main declarations

* `Papers.arxiv_1903_02216.VecN`, `Papers.arxiv_1903_02216.SpherePoint`: canonical Euclidean
  space $\mathbb{R}^N$ and unit sphere $\mathbb{S}^{N-1}$.
* `Papers.arxiv_1903_02216.sphereUniformMeasure`: uniform probability measure on
  $\mathbb{S}^{N-1}$.
* `Papers.arxiv_1903_02216.besselOrder`, `Papers.arxiv_1903_02216.vmfPartition`,
  `Papers.arxiv_1903_02216.vmfMeasure`: Bessel order $\nu_N = N / 2 - 1$, von Mises–Fisher
  normalizing constant, and probability law.
* `Papers.arxiv_1903_02216.integral_sphereUniformMeasure_inner_unit`,
  `Papers.arxiv_1903_02216.integral_vmfMeasure_inner_unit`: rotational reduction of axial
  integrals on $\mathbb{S}^{N-1}$ to one-dimensional Beta-weighted integrals on $[-1, 1]$.
* `Papers.arxiv_1903_02216.integral_vmfMeasure_coe`: exact first moment
  $\int_{\mathbb{S}^{N-1}} x \, d\mathrm{vMF}(v)(x) = (A_{\nu_N}(\|v\|)/\|v\|) v$.
* `Papers.arxiv_1903_02216.integral_vmfMeasure_inner_sq`,
  `Papers.arxiv_1903_02216.integral_vmfMeasure_inner_self_sq`: exact second-moment quadratic
  form and self-axis second moment on $\mathbb{S}^{N-1}$.

## Source correspondence

* Section 1 (`main.tex`, lines 163–168):
  `VecN`, `SpherePoint`, `sphereUniformMeasure`.
* Section 2 & Appendix:
  `vmfPartition`, `vmfMeasure`, `integral_vmfMeasure_coe`, `integral_vmfMeasure_inner_sq`,
  `integral_vmfMeasure_inner_self_sq`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Real Topology

namespace Papers.arxiv_1903_02216

/-- Ambient $N$-dimensional real Euclidean space $\mathbb{R}^N$. -/
abbrev VecN (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-- Unit sphere $\mathbb{S}^{N-1}$ in $\mathbb{R}^N$. -/
abbrev SpherePoint (N : ℕ) := Metric.sphere (0 : VecN N) 1

/-- Uniform probability measure $\mu$ on $\mathbb{S}^{N-1}$. -/
@[expose] def sphereUniformMeasure (N : ℕ) : Measure (SpherePoint N) :=
  TauCeti.Probability.uniformSphereMeasure (VecN N)

/-- Definitional unfolding of `sphereUniformMeasure`. -/
theorem sphereUniformMeasure_def (N : ℕ) :
    sphereUniformMeasure N = TauCeti.Probability.uniformSphereMeasure (VecN N) := rfl

instance instIsProbabilityMeasureSphereUniformMeasure (N : ℕ) [NeZero N] :
    IsProbabilityMeasure (sphereUniformMeasure N) :=
  TauCeti.Probability.isProbabilityMeasure_uniformSphereMeasure

/-- Modified Bessel order $\nu_N = N / 2 - 1$ associated with $\mathbb{S}^{N-1}$. -/
@[expose] def besselOrder (N : ℕ) : ℝ := (N : ℝ) / 2 - 1

/-- Definitional unfolding of `besselOrder`. -/
theorem besselOrder_def (N : ℕ) : besselOrder N = (N : ℝ) / 2 - 1 := rfl

/-- Normalizing constant $Z(v) = \int_{\mathbb{S}^{N-1}} \exp\langle x, v\rangle \, d\mu(x)$ of
the von Mises–Fisher distribution with canonical parameter $v \in \mathbb{R}^N$. -/
@[expose] def vmfPartition (N : ℕ) (v : VecN N) : ℝ :=
  ∫ x : SpherePoint N, Real.exp ⟪(x : VecN N), v⟫_ℝ ∂sphereUniformMeasure N

/-- Definitional unfolding of `vmfPartition`. -/
theorem vmfPartition_def (N : ℕ) (v : VecN N) :
    vmfPartition N v =
      ∫ x : SpherePoint N, Real.exp ⟪(x : VecN N), v⟫_ℝ ∂sphereUniformMeasure N := rfl

/-- Positivity of `vmfPartition N v` for every nonzero dimension `N` and vector `v`. -/
theorem vmfPartition_pos (N : ℕ) [NeZero N] (v : VecN N) : 0 < vmfPartition N v := by
  rw [vmfPartition_def, sphereUniformMeasure_def]
  have hcongr : (fun x : SpherePoint N ↦ Real.exp ⟪(x : VecN N), v⟫_ℝ) =
      fun x : SpherePoint N ↦ Real.exp ⟪v, (x : VecN N)⟫_ℝ :=
    funext fun x ↦ by rw [real_inner_comm]
  rw [hcongr]
  exact TauCeti.Probability.integral_exp_inner_uniformSphereMeasure_pos v

/-- Von Mises–Fisher probability measure $\mathrm{vMF}(v)$ on $\mathbb{S}^{N-1}$ with density
$x \mapsto Z(v)^{-1} \exp\langle x, v\rangle$ with respect to `sphereUniformMeasure N`. -/
@[expose] def vmfMeasure (N : ℕ) (v : VecN N) : Measure (SpherePoint N) :=
  (sphereUniformMeasure N).withDensity fun x ↦
    ENNReal.ofReal (Real.exp ⟪(x : VecN N), v⟫_ℝ / vmfPartition N v)

/-- Definitional unfolding of `vmfMeasure`. -/
theorem vmfMeasure_def (N : ℕ) (v : VecN N) :
    vmfMeasure N v = (sphereUniformMeasure N).withDensity fun x ↦
      ENNReal.ofReal (Real.exp ⟪(x : VecN N), v⟫_ℝ / vmfPartition N v) := rfl

instance instIsProbabilityMeasureVmfMeasure (N : ℕ) [NeZero N] (v : VecN N) :
    IsProbabilityMeasure (vmfMeasure N v) where
  measure_univ := by
    rw [vmfMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    have hZ : 0 < vmfPartition N v := vmfPartition_pos N v
    have hint0 : Integrable (fun x : SpherePoint N ↦ Real.exp ⟪(x : VecN N), v⟫_ℝ)
        (sphereUniformMeasure N) := by
      rw [sphereUniformMeasure_def]
      refine (TauCeti.Probability.integrable_exp_inner_uniformSphereMeasure v).congr
        (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [real_inner_comm]
    have hint : Integrable (fun x : SpherePoint N ↦ Real.exp ⟪(x : VecN N), v⟫_ℝ / vmfPartition N v)
        (sphereUniformMeasure N) :=
      hint0.div_const _
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ ↦ by positivity),
      integral_div, ← vmfPartition_def, div_self hZ.ne', ENNReal.ofReal_one]

/-- Integration against `vmfMeasure N v` rewrites as a normalized expectation against
`sphereUniformMeasure N`. -/
theorem integral_vmfMeasure {N : ℕ} [NeZero N] (v : VecN N) (g : SpherePoint N → ℝ) :
    ∫ x : SpherePoint N, g x ∂vmfMeasure N v =
      (∫ x : SpherePoint N, Real.exp ⟪(x : VecN N), v⟫_ℝ * g x ∂sphereUniformMeasure N) /
        vmfPartition N v := by
  have hZ : 0 < vmfPartition N v := vmfPartition_pos N v
  rw [vmfMeasure_def, integral_withDensity_eq_integral_toReal_smul
    (by fun_prop) (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hnn : ∀ x : SpherePoint N, 0 ≤ Real.exp ⟪(x : VecN N), v⟫_ℝ / vmfPartition N v :=
    fun _ ↦ by positivity
  simp_rw [ENNReal.toReal_ofReal (hnn _), smul_eq_mul, div_mul_eq_mul_div, integral_div]

/-! ### Householder Orthogonal Symmetry on $\mathbb{R}^N$ -/

section Householder

private def householderReflect {N : ℕ} (a : VecN N) : VecN N ≃ₗᵢ[ℝ] VecN N :=
  if ha : a = 0 then LinearIsometryEquiv.refl ℝ (VecN N)
  else
    let c : ℝ := 2 / ‖a‖ ^ 2
    let lin : VecN N →ₗ[ℝ] VecN N :=
      { toFun := fun x ↦ x - (c * ⟪x, a⟫_ℝ) • a
        map_add' := fun x y ↦ by
          rw [inner_add_left, mul_add, add_smul]
          abel
        map_smul' := fun r x ↦ by
          simp only [RingHom.id_apply, inner_smul_left, RCLike.conj_to_real]
          rw [smul_sub, smul_smul]
          ring_nf }
    have hnorm : ∀ x : VecN N, ‖lin x‖ = ‖x‖ := fun x ↦ by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
      dsimp only [lin, LinearMap.coe_mk, AddHom.coe_mk]
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_smul_right]
      have ha2 : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
      dsimp only [c]
      field_simp [ha2]
      ring
    have hinv : ∀ x : VecN N, lin (lin x) = x := fun x ↦ by
      dsimp only [lin, LinearMap.coe_mk, AddHom.coe_mk]
      rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
      have ha2 : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
      have hsc : c * (⟪x, a⟫_ℝ - c * ⟪x, a⟫_ℝ * ‖a‖ ^ 2) = -(c * ⟪x, a⟫_ℝ) := by
        dsimp only [c]
        field_simp [ha2]
        ring
      rw [hsc, neg_smul, sub_neg_eq_add, sub_add_cancel]
    { toLinearEquiv :=
        { lin with
          invFun := lin
          left_inv := hinv
          right_inv := hinv }
      norm_map' := hnorm }

private lemma householderReflect_unit_to_unit {N : ℕ} (u w : SpherePoint N) :
    householderReflect ((u : VecN N) - (w : VecN N)) (u : VecN N) = (w : VecN N) := by
  set a : VecN N := (u : VecN N) - (w : VecN N)
  by_cases ha : a = 0
  · have huw : (u : VecN N) = (w : VecN N) := sub_eq_zero.mp ha
    simp [householderReflect, ha, huw]
  · simp only [householderReflect]
    split_ifs
    simp only [LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    have hu1 : ‖(u : VecN N)‖ ^ 2 = 1 := by simp [norm_eq_of_mem_sphere u]
    have hw1 : ‖(w : VecN N)‖ ^ 2 = 1 := by simp [norm_eq_of_mem_sphere w]
    have ha_sq : ‖a‖ ^ 2 = 2 * (1 - ⟪(u : VecN N), (w : VecN N)⟫_ℝ) := by
      dsimp only [a]
      rw [norm_sub_sq_real, hu1, hw1]
      ring
    have hua : ⟪(u : VecN N), a⟫_ℝ = 1 - ⟪(u : VecN N), (w : VecN N)⟫_ℝ := by
      dsimp only [a]
      rw [inner_sub_right, real_inner_self_eq_norm_sq, hu1]
    have ha2 : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
    have h1uw_ne : 1 - ⟪(u : VecN N), (w : VecN N)⟫_ℝ ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at ha_sq
      exact ha2 ha_sq
    have hcoeff : 2 / ‖a‖ ^ 2 * ⟪(u : VecN N), a⟫_ℝ = 1 := by
      rw [hua, ha_sq]
      field_simp [h1uw_ne]
    rw [hcoeff, one_smul]
    dsimp only [a]
    abel

/-- Uniform expectation of any continuous axial function $x \mapsto g(\langle x, u\rangle)$ is
independent of the unit axis $u \in \mathbb{S}^{N-1}$. -/
theorem integral_sphereUniformMeasure_inner_eq {N : ℕ} (u w : SpherePoint N)
    {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ x : SpherePoint N, g ⟪(x : VecN N), (u : VecN N)⟫_ℝ ∂sphereUniformMeasure N =
      ∫ x : SpherePoint N, g ⟪(x : VecN N), (w : VecN N)⟫_ℝ ∂sphereUniformMeasure N := by
  let U : VecN N ≃ₗᵢ[ℝ] VecN N := householderReflect ((u : VecN N) - (w : VecN N))
  let φ : SpherePoint N → SpherePoint N := Subtype.map U fun x hx ↦ by simpa using hx
  have hφ : Measurable φ := U.continuous.measurable.subtype_map _
  have hmap : (sphereUniformMeasure N).map φ = sphereUniformMeasure N :=
    U.map_uniformSphereMeasure
  have hg_cont : Continuous fun x : SpherePoint N ↦ g ⟪(x : VecN N), (w : VecN N)⟫_ℝ :=
    hg.comp ((continuous_subtype_val.inner continuous_const))
  calc ∫ x : SpherePoint N, g ⟪(x : VecN N), (u : VecN N)⟫_ℝ ∂sphereUniformMeasure N
      = ∫ x : SpherePoint N, g ⟪(φ x : VecN N), (w : VecN N)⟫_ℝ ∂sphereUniformMeasure N := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        have h1 : (φ x : VecN N) = U (x : VecN N) := rfl
        rw [h1, ← householderReflect_unit_to_unit u w]
        change g ⟪(x : VecN N), (u : VecN N)⟫_ℝ = g ⟪U (x : VecN N), U (u : VecN N)⟫_ℝ
        rw [U.inner_map_map]
    _ = ∫ y : SpherePoint N, g ⟪(y : VecN N), (w : VecN N)⟫_ℝ
          ∂((sphereUniformMeasure N).map φ) :=
        (integral_map hφ.aemeasurable hg_cont.aestronglyMeasurable).symm
    _ = ∫ y : SpherePoint N, g ⟪(y : VecN N), (w : VecN N)⟫_ℝ ∂sphereUniformMeasure N := by
        rw [hmap]

/-- Uniform expectation of any continuous function odd in a direction orthogonal to $u$ vanishes. -/
theorem integral_sphereUniformMeasure_inner_orth_mul_eq_zero {N : ℕ} (u : SpherePoint N)
    {y : VecN N} (hy : ⟪y, (u : VecN N)⟫_ℝ = 0) {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ x : SpherePoint N, ⟪(x : VecN N), y⟫_ℝ * g ⟪(x : VecN N), (u : VecN N)⟫_ℝ
      ∂sphereUniformMeasure N = 0 := by
  let U : VecN N ≃ₗᵢ[ℝ] VecN N := householderReflect y
  let φ : SpherePoint N → SpherePoint N := Subtype.map U fun x hx ↦ by simpa using hx
  have hφ : Measurable φ := U.continuous.measurable.subtype_map _
  have hmap : (sphereUniformMeasure N).map φ = sphereUniformMeasure N :=
    U.map_uniformSphereMeasure
  have hUy : U y = -y := by
    by_cases hy0 : y = 0
    · simp [hy0]
    · simp only [U, householderReflect]
      split_ifs
      simp only [LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        real_inner_self_eq_norm_sq]
      have hy2 : ‖y‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hy0)
      have hc : 2 / ‖y‖ ^ 2 * ‖y‖ ^ 2 = 2 := by field_simp [hy2]
      rw [hc]
      module
  have hUu : U (u : VecN N) = (u : VecN N) := by
    by_cases hy0 : y = 0
    · simp only [U, householderReflect, hy0, ↓reduceDIte]
      rfl
    · simp only [U, householderReflect]
      split_ifs
      simp only [LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      have h1 : ⟪(u : VecN N), y⟫_ℝ = 0 := by rw [real_inner_comm]; exact hy
      simp [h1]
  have hf_cont : Continuous fun x : SpherePoint N ↦
      ⟪(x : VecN N), y⟫_ℝ * g ⟪(x : VecN N), (u : VecN N)⟫_ℝ :=
    (continuous_subtype_val.inner continuous_const).mul
      (hg.comp (continuous_subtype_val.inner continuous_const))
  have hneg :
      ∫ x : SpherePoint N, ⟪(x : VecN N), y⟫_ℝ * g ⟪(x : VecN N), (u : VecN N)⟫_ℝ
        ∂sphereUniformMeasure N =
      -(∫ x : SpherePoint N, ⟪(x : VecN N), y⟫_ℝ * g ⟪(x : VecN N), (u : VecN N)⟫_ℝ
        ∂sphereUniformMeasure N) := by
    calc ∫ x : SpherePoint N, ⟪(x : VecN N), y⟫_ℝ * g ⟪(x : VecN N), (u : VecN N)⟫_ℝ
          ∂sphereUniformMeasure N
        = ∫ x : SpherePoint N, ⟪(x : VecN N), y⟫_ℝ * g ⟪(x : VecN N), (u : VecN N)⟫_ℝ
            ∂((sphereUniformMeasure N).map φ) := by rw [hmap]
      _ = ∫ x : SpherePoint N, ⟪(φ x : VecN N), y⟫_ℝ * g ⟪(φ x : VecN N), (u : VecN N)⟫_ℝ
            ∂sphereUniformMeasure N :=
          integral_map hφ.aemeasurable hf_cont.aestronglyMeasurable
      _ = ∫ x : SpherePoint N, -(⟪(x : VecN N), y⟫_ℝ * g ⟪(x : VecN N), (u : VecN N)⟫_ℝ)
            ∂sphereUniformMeasure N := by
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          dsimp only
          have hx1 : (φ x : VecN N) = U (x : VecN N) := rfl
          rw [hx1]
          have hiy : ⟪U (x : VecN N), y⟫_ℝ = -⟪(x : VecN N), y⟫_ℝ := by
            calc ⟪U (x : VecN N), y⟫_ℝ = ⟪U (x : VecN N), U (-y)⟫_ℝ := by rw [map_neg, hUy, neg_neg]
              _ = ⟪(x : VecN N), -y⟫_ℝ := U.inner_map_map _ _
              _ = -⟪(x : VecN N), y⟫_ℝ := inner_neg_right _ _
          have hiu : ⟪U (x : VecN N), (u : VecN N)⟫_ℝ = ⟪(x : VecN N), (u : VecN N)⟫_ℝ := by
            calc ⟪U (x : VecN N), (u : VecN N)⟫_ℝ = ⟪U (x : VecN N), U (u : VecN N)⟫_ℝ := by
                  rw [hUu]
              _ = ⟪(x : VecN N), (u : VecN N)⟫_ℝ := U.inner_map_map _ _
          rw [hiy, hiu, neg_mul]
      _ = -(∫ x : SpherePoint N, ⟪(x : VecN N), y⟫_ℝ * g ⟪(x : VecN N), (u : VecN N)⟫_ℝ
            ∂sphereUniformMeasure N) := integral_neg _
  linarith

end Householder

/-! ### Codimension-1 Slice Reduction to $[-1, 1]$ -/

section AxialReduction

private def lastUnitVec (d : ℕ) : SpherePoint (d + 2) :=
  ⟨EuclideanSpace.single (Fin.last (d + 1)) 1, by
    rw [mem_sphere_zero_iff_norm, PiLp.norm_single, Real.norm_eq_abs, abs_one]⟩

private lemma inner_lastUnitVec (d : ℕ) (x : VecN (d + 2)) :
    ⟪x, (lastUnitVec d : VecN (d + 2))⟫_ℝ = x (Fin.last (d + 1)) := by
  simp [lastUnitVec, EuclideanSpace.inner_single_right]

private lemma sin_image_Ioo_neg_pi_div_two :
    Real.sin '' Ioo (-π / 2) (π / 2) = Ioo (-1 : ℝ) 1 := by
  ext u
  simp only [mem_image, mem_Ioo]
  constructor
  · rintro ⟨s, ⟨hs1, hs2⟩, rfl⟩
    rw [show (-1 : ℝ) = Real.sin (-π / 2) by rw [neg_div, Real.sin_neg, Real.sin_pi_div_two],
      show (1 : ℝ) = Real.sin (π / 2) by rw [Real.sin_pi_div_two]]
    exact ⟨Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) hs2.le (by linarith),
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (le_refl _) hs2⟩
  · rintro ⟨hu1, hu2⟩
    refine ⟨Real.arcsin u, ⟨?_, ?_⟩, Real.sin_arcsin hu1.le hu2.le⟩
    · linarith [Real.neg_pi_div_two_lt_arcsin.mpr hu1]
    · exact Real.arcsin_lt_pi_div_two.mpr hu2

private lemma betaWeight_integrable_and_eq (d : ℕ) {g : ℝ → ℝ} (hg : Continuous g) :
    IntervalIntegrable
      (fun u : ℝ ↦ g u * (1 - u ^ 2) ^ (besselOrder (d + 2) - 1 / 2)) volume (-1) 1 ∧
    (∫ s in (-π / 2)..(π / 2), Real.cos s ^ d * g (Real.sin s)) =
      ∫ u in (-1 : ℝ)..1, g u * (1 - u ^ 2) ^ (besselOrder (d + 2) - 1 / 2) := by
  have hab : -π / 2 ≤ π / 2 := by linarith [Real.pi_pos]
  let S : Set ℝ := Ioo (-π / 2) (π / 2)
  let φ : ℝ → ℝ := fun u ↦ g u * (1 - u ^ 2) ^ (besselOrder (d + 2) - 1 / 2)
  have hS_meas : MeasurableSet S := measurableSet_Ioo
  have hS_sub : S ⊆ Icc (-(π / 2)) (π / 2) := by
    simpa [S, neg_div] using (Ioo_subset_Icc_self : Ioo (-π / 2) (π / 2) ⊆ Icc (-π / 2) (π / 2))
  have hinj : InjOn Real.sin S := Real.strictMonoOn_sin.injOn.mono hS_sub
  have hderiv : ∀ s ∈ S, HasDerivWithinAt Real.sin (Real.cos s) S s :=
    fun s _ ↦ (Real.hasDerivAt_sin s).hasDerivWithinAt
  have hcongr : EqOn (fun s ↦ |Real.cos s| • φ (Real.sin s))
      (fun s ↦ Real.cos s ^ d * g (Real.sin s)) S := by
    intro s hs
    have hcos_pos : 0 < Real.cos s :=
      Real.cos_pos_of_mem_Ioo (by simpa [S, neg_div] using hs)
    have h1sin : 1 - Real.sin s ^ 2 = Real.cos s ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq s]
    have hexp : besselOrder (d + 2) - 1 / 2 = ((d : ℝ) - 1) / 2 := by
      dsimp only [besselOrder]
      push_cast
      ring
    dsimp only [φ]
    have hpow_d : Real.cos s ^ d = Real.cos s ^ ((d : ℝ) - 1) * Real.cos s := by
      have hsub : (d : ℝ) - 1 + 1 = (d : ℝ) := sub_add_cancel _ _
      rw [← Real.rpow_natCast (Real.cos s) d]
      conv_lhs => rw [← hsub]
      rw [Real.rpow_add hcos_pos, Real.rpow_one]
    rw [smul_eq_mul, abs_of_pos hcos_pos, h1sin, hexp,
      ← Real.rpow_natCast (Real.cos s) 2, ← Real.rpow_mul hcos_pos.le,
      show ((2 : ℕ) : ℝ) * (((d : ℝ) - 1) / 2) = (d : ℝ) - 1 by norm_num; ring,
      hpow_d]
    ring
  have hint_S : IntegrableOn (fun s ↦ Real.cos s ^ d * g (Real.sin s)) S volume := by
    have hc : Continuous fun s : ℝ ↦ Real.cos s ^ d * g (Real.sin s) := by fun_prop
    exact hc.integrableOn_Ioc.mono_set Ioo_subset_Ioc_self
  have hint_S' : IntegrableOn (fun s ↦ |Real.cos s| • φ (Real.sin s)) S volume :=
    hint_S.congr_fun hcongr.symm hS_meas
  have hint_Ioo : IntegrableOn φ (Ioo (-1 : ℝ) 1) volume := by
    rw [← sin_image_Ioo_neg_pi_div_two]
    exact (integrableOn_image_iff_integrableOn_abs_deriv_smul hS_meas hderiv hinj φ).mpr hint_S'
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr hint_Ioo, ?_⟩
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo,
    ← sin_image_Ioo_neg_pi_div_two,
    integral_image_eq_integral_abs_deriv_smul hS_meas hderiv hinj,
    setIntegral_congr_fun hS_meas hcongr]

/-- Rotational reduction of axial integrals on $\mathbb{S}^{N-1}$ (`2 ≤ N`) to one-dimensional
Beta-weighted integrals on $[-1, 1]$. -/
theorem integral_sphereUniformMeasure_inner_unit {N : ℕ} (hN : 2 ≤ N) (u : SpherePoint N)
    {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ x : SpherePoint N, g ⟪(x : VecN N), (u : VecN N)⟫_ℝ ∂sphereUniformMeasure N =
      (∫ s in (-1 : ℝ)..1, g s * (1 - s ^ 2) ^ (besselOrder N - 1 / 2)) /
        (∫ s in (-1 : ℝ)..1, (1 - s ^ 2) ^ (besselOrder N - 1 / 2)) := by
  obtain ⟨d, rfl⟩ : ∃ d, N = d + 2 := ⟨N - 2, (Nat.sub_add_cancel hN).symm⟩
  have h1 := integral_sphereUniformMeasure_inner_eq u (lastUnitVec d) hg
  rw [h1]
  have hvol_pos : 0 < ((volume : Measure (VecN (d + 2))).toSphere univ).toReal :=
    ENNReal.toReal_pos (Measure.measure_univ_ne_zero.2 (Measure.toSphere_ne_zero _))
      (measure_ne_top _ _)
  have hnorm_int (f : SpherePoint (d + 2) → ℝ) :
      ∫ x : SpherePoint (d + 2), f x ∂sphereUniformMeasure (d + 2) =
        (∫ x : SpherePoint (d + 2), f x ∂(volume : Measure (VecN (d + 2))).toSphere) /
          ((volume : Measure (VecN (d + 2))).toSphere univ).toReal := by
    rw [sphereUniformMeasure_def, TauCeti.Probability.uniformSphereMeasure_def,
      integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, inv_mul_eq_div]
  have hslice_g :
      ∫ x : SpherePoint (d + 2), g ⟪(x : VecN (d + 2)), (lastUnitVec d : VecN (d + 2))⟫_ℝ
        ∂(volume : Measure (VecN (d + 2))).toSphere =
      (∫ s in (-π / 2)..(π / 2), Real.cos s ^ d * g (Real.sin s)) *
        ((volume : Measure (VecN (d + 1))).toSphere univ).toReal := by
    have h := MeasureTheory.integral_toSphere_fin_succ_comp d
      (g := fun x : SpherePoint (d + 2) ↦ g ⟪(x : VecN (d + 2)), (lastUnitVec d : VecN (d + 2))⟫_ℝ)
      (f := fun _ : SpherePoint (d + 1) ↦ (1 : ℝ))
      (φ := fun s ↦ g (Real.sin s))
      (hg.comp (continuous_subtype_val.inner continuous_const)).aestronglyMeasurable
      (integrable_const 1)
      ((by fun_prop : Continuous fun s : ℝ ↦ Real.cos s ^ d * g (Real.sin s)).intervalIntegrable
        _ _)
      (fun η s _ ↦ by
        rw [inner_lastUnitVec, MeasureTheory.sphereSlice_last, one_mul])
    simpa [integral_const, Measure.real_def] using h
  have hslice_one :
      ((volume : Measure (VecN (d + 2))).toSphere univ).toReal =
        (∫ s in (-π / 2)..(π / 2), Real.cos s ^ d) *
          ((volume : Measure (VecN (d + 1))).toSphere univ).toReal := by
    have h := MeasureTheory.toSphere_real_univ_fin_succ d
    simpa [Measure.real_def] using h
  have hSd1_ne : ((volume : Measure (VecN (d + 1))).toSphere univ).toReal ≠ 0 := by
    have : Nontrivial (VecN (d + 1)) :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (by simp)
    exact (ENNReal.toReal_pos (Measure.measure_univ_ne_zero.2 (Measure.toSphere_ne_zero _))
      (measure_ne_top _ _)).ne'
  rw [hnorm_int, hslice_g, hslice_one, mul_div_mul_right _ _ hSd1_ne,
    (betaWeight_integrable_and_eq d hg).2]
  have h1' := (betaWeight_integrable_and_eq d (g := fun _ ↦ (1 : ℝ)) continuous_const).2
  simp only [mul_one, one_mul] at h1'
  rw [h1']

/-- Rotational reduction of axial integrals under `vmfMeasure N (κ • u)` to $[-1, 1]$. -/
theorem integral_vmfMeasure_inner_unit {N : ℕ} (hN : 2 ≤ N) (u : SpherePoint N) (κ : ℝ)
    {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ x : SpherePoint N, g ⟪(x : VecN N), (u : VecN N)⟫_ℝ ∂vmfMeasure N (κ • (u : VecN N)) =
      (∫ s in (-1 : ℝ)..1, g s * Real.exp (κ * s) * (1 - s ^ 2) ^ (besselOrder N - 1 / 2)) /
        (∫ s in (-1 : ℝ)..1, Real.exp (κ * s) * (1 - s ^ 2) ^ (besselOrder N - 1 / 2)) := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, N = d + 2 := ⟨N - 2, (Nat.sub_add_cancel hN).symm⟩
  rw [integral_vmfMeasure (κ • (u : VecN (d + 2))) _, vmfPartition_def]
  have hnum_eq :
      (∫ x : SpherePoint (d + 2), Real.exp ⟪(x : VecN (d + 2)), κ • (u : VecN (d + 2))⟫_ℝ *
        g ⟪(x : VecN (d + 2)), (u : VecN (d + 2))⟫_ℝ ∂sphereUniformMeasure (d + 2)) =
      ∫ x : SpherePoint (d + 2),
        (fun s ↦ g s * Real.exp (κ * s)) ⟪(x : VecN (d + 2)), (u : VecN (d + 2))⟫_ℝ
        ∂sphereUniformMeasure (d + 2) := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [inner_smul_right]
    ring
  have hden_eq :
      (∫ x : SpherePoint (d + 2), Real.exp ⟪(x : VecN (d + 2)), κ • (u : VecN (d + 2))⟫_ℝ
        ∂sphereUniformMeasure (d + 2)) =
      ∫ x : SpherePoint (d + 2),
        (fun s ↦ Real.exp (κ * s)) ⟪(x : VecN (d + 2)), (u : VecN (d + 2))⟫_ℝ
        ∂sphereUniformMeasure (d + 2) := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [inner_smul_right]
  have hexp_cont : Continuous fun s : ℝ ↦ Real.exp (κ * s) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hprod_cont : Continuous fun s : ℝ ↦ g s * Real.exp (κ * s) := hg.mul hexp_cont
  rw [hnum_eq, hden_eq,
    integral_sphereUniformMeasure_inner_unit hN u hprod_cont,
    integral_sphereUniformMeasure_inner_unit hN u hexp_cont]
  have hint_one : IntervalIntegrable
      (fun s : ℝ ↦ (1 - s ^ 2) ^ (besselOrder (d + 2) - 1 / 2)) volume (-1) 1 := by
    simpa using (betaWeight_integrable_and_eq d (g := fun _ ↦ (1 : ℝ)) continuous_const).1
  have hden_pos : 0 < ∫ s in (-1 : ℝ)..1, (1 - s ^ 2) ^ (besselOrder (d + 2) - 1 / 2) := by
    rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun s hs ↦
        Real.rpow_nonneg (by nlinarith [hs.1, hs.2]) _))
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp hint_one)]
    have hU : IsOpen (Ioo (-1 : ℝ) 1 ∩
        (fun s : ℝ ↦ (1 - s ^ 2) ^ (besselOrder (d + 2) - 1 / 2)) ⁻¹' Ioi 0) :=
      ((continuousOn_const.sub (continuousOn_pow 2)).rpow_const fun s hs ↦
        Or.inl (by change 1 - s ^ 2 ≠ 0; nlinarith [hs.1, hs.2])).isOpen_inter_preimage
        isOpen_Ioo isOpen_Ioi
    refine lt_of_lt_of_le (hU.measure_pos volume ⟨0, by norm_num, by simp⟩) (measure_mono ?_)
    intro s ⟨hsI, hspos⟩
    exact ⟨ne_of_gt hspos, hsI⟩
  rw [div_div_div_cancel_right₀ hden_pos.ne']

end AxialReduction

/-! ### Exact First and Second Moments of `vmfMeasure` -/

section Moments

private lemma besselOrder_nonneg {N : ℕ} (hN : 2 ≤ N) : 0 ≤ besselOrder N := by
  dsimp only [besselOrder]
  have : (2 : ℝ) ≤ N := by exact_mod_cast hN
  linarith

private lemma two_mul_besselOrder_add_one {N : ℕ} :
    2 * besselOrder N + 1 = (N : ℝ) - 1 := by
  dsimp only [besselOrder]
  ring

private lemma intervalIntegrable_betaWeight {N : ℕ} (hN : 2 ≤ N) {g : ℝ → ℝ}
    (hg : Continuous g) :
    IntervalIntegrable
      (fun s : ℝ ↦ g s * (1 - s ^ 2) ^ (besselOrder N - 1 / 2)) volume (-1) 1 := by
  obtain ⟨d, rfl⟩ : ∃ d, N = d + 2 := ⟨N - 2, (Nat.sub_add_cancel hN).symm⟩
  exact (betaWeight_integrable_and_eq d hg).1

private lemma betaWeight_pos {N : ℕ} (hN : 2 ≤ N) (κ : ℝ) :
    0 < ∫ s in (-1 : ℝ)..1, Real.exp (κ * s) * (1 - s ^ 2) ^ (besselOrder N - 1 / 2) := by
  have hint : IntervalIntegrable
      (fun s : ℝ ↦ Real.exp (κ * s) * (1 - s ^ 2) ^ (besselOrder N - 1 / 2))
      volume (-1) 1 :=
    intervalIntegrable_betaWeight hN (Real.continuous_exp.comp (by fun_prop))
  rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun s hs ↦
      mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by nlinarith [hs.1, hs.2]) _)))
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp hint)]
  have hU : IsOpen (Ioo (-1 : ℝ) 1 ∩
      (fun s : ℝ ↦ Real.exp (κ * s) * (1 - s ^ 2) ^ (besselOrder N - 1 / 2)) ⁻¹' Ioi 0) :=
    (((Real.continuous_exp.comp (by fun_prop)).continuousOn).mul
      ((continuousOn_const.sub (continuousOn_pow 2)).rpow_const fun s hs ↦
        Or.inl (by change 1 - s ^ 2 ≠ 0; nlinarith [hs.1, hs.2]))).isOpen_inter_preimage
      isOpen_Ioo isOpen_Ioi
  refine lt_of_lt_of_le (hU.measure_pos volume ⟨0, by norm_num, by simp⟩) (measure_mono ?_)
  intro s ⟨hsI, hspos⟩
  exact ⟨ne_of_gt hspos, hsI⟩

/-- Axial first moment identity for the von Mises–Fisher distribution. -/
theorem vmf_axial_first_moment {N : ℕ} (hN : 2 ≤ N) (κ : ℝ) :
    (∫ s in (-1 : ℝ)..1, s * Real.exp (κ * s) * (1 - s ^ 2) ^ (besselOrder N - 1 / 2)) /
      (∫ s in (-1 : ℝ)..1, Real.exp (κ * s) * (1 - s ^ 2) ^ (besselOrder N - 1 / 2)) =
    Real.besselIRatio (besselOrder N) κ := by
  have hν : -1 / 2 < besselOrder N := by linarith [besselOrder_nonneg hN]
  exact (Real.besselIRatio_eq_poisson_integral hν κ).symm

/-- Axial second moment identity for the von Mises–Fisher distribution. -/
theorem vmf_axial_second_moment {N : ℕ} (hN : 2 ≤ N) (κ : ℝ) :
    (∫ s in (-1 : ℝ)..1, s ^ 2 * Real.exp (κ * s) * (1 - s ^ 2) ^ (besselOrder N - 1 / 2)) /
      (∫ s in (-1 : ℝ)..1, Real.exp (κ * s) * (1 - s ^ 2) ^ (besselOrder N - 1 / 2)) =
    1 - ((N : ℝ) - 1) * Real.besselIRatioDiv (besselOrder N) κ := by
  have hν_nn : 0 ≤ besselOrder N := besselOrder_nonneg hN
  have hν1 : -1 < besselOrder N := by linarith
  let M : ℕ → ℝ → ℝ := fun k x ↦
    ∫ s in (-1 : ℝ)..1, s ^ k * Real.exp (x * s) * (1 - s ^ 2) ^ (besselOrder N - 1 / 2)
  have hM_int (k : ℕ) (x : ℝ) : IntervalIntegrable
      (fun s : ℝ ↦ s ^ k * Real.exp (x * s) * (1 - s ^ 2) ^ (besselOrder N - 1 / 2))
      volume (-1) 1 :=
    intervalIntegrable_betaWeight hN (by fun_prop)
  have hM_hd (k : ℕ) (x : ℝ) : HasDerivAt (M k) (M (k + 1) x) x := by
    have haesm : ∀ᶠ y in nhds x, AEStronglyMeasurable
        (fun s : ℝ ↦ s ^ k * Real.exp (y * s) * (1 - s ^ 2) ^ (besselOrder N - 1 / 2))
        (volume.restrict (Set.uIoc (-1) 1)) :=
      Eventually.of_forall fun y ↦ by
        rw [Set.uIoc_of_le (by norm_num)]
        exact (hM_int k y).aestronglyMeasurable
    have haesm1 : AEStronglyMeasurable
        (fun s : ℝ ↦ s ^ (k + 1) * Real.exp (x * s) * (1 - s ^ 2) ^ (besselOrder N - 1 / 2))
        (volume.restrict (Set.uIoc (-1) 1)) := by
      rw [Set.uIoc_of_le (by norm_num)]
      exact (hM_int (k + 1) x).aestronglyMeasurable
    have hbound0 : IntervalIntegrable
        (fun s : ℝ ↦ Real.exp (|x| + 1) * (1 - s ^ 2) ^ (besselOrder N - 1 / 2))
        volume (-1) 1 :=
      intervalIntegrable_betaWeight hN continuous_const
    have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun y s ↦ s ^ k * Real.exp (y * s) * (1 - s ^ 2) ^ (besselOrder N - 1 / 2))
      (F' := fun y s ↦ s ^ (k + 1) * Real.exp (y * s) * (1 - s ^ 2) ^ (besselOrder N - 1 / 2))
      (s := Ioo (x - 1) (x + 1)) (x₀ := x) (a := -1) (b := 1)
      (bound := fun s ↦ Real.exp (|x| + 1) * (1 - s ^ 2) ^ (besselOrder N - 1 / 2))
      (Ioo_mem_nhds (by linarith) (by linarith))
      haesm (hM_int k x) haesm1 ?_ hbound0 ?_
    · exact h.2
    · filter_upwards [] with s hs y hy
      rw [Set.uIoc_of_le (by norm_num)] at hs
      have hs_le : |s| ≤ 1 := abs_le.mpr ⟨hs.1.le, hs.2⟩
      have hw_nn : 0 ≤ (1 - s ^ 2) ^ (besselOrder N - 1 / 2) :=
        Real.rpow_nonneg (by nlinarith [hs.1, hs.2]) _
      have hy_le : |y| ≤ |x| + 1 := abs_le.mpr
        ⟨by linarith [neg_abs_le x, hy.1], by linarith [le_abs_self x, hy.2]⟩
      have hys : y * s ≤ |x| + 1 := calc
        y * s ≤ |y * s| := le_abs_self _
        _ = |y| * |s| := abs_mul y s
        _ ≤ (|x| + 1) * 1 := mul_le_mul hy_le hs_le (abs_nonneg s) (by positivity)
        _ = |x| + 1 := mul_one _
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _),
        abs_of_nonneg hw_nn]
      calc |s| ^ (k + 1) * Real.exp (y * s) * (1 - s ^ 2) ^ (besselOrder N - 1 / 2)
          ≤ 1 * Real.exp (|x| + 1) * (1 - s ^ 2) ^ (besselOrder N - 1 / 2) := by
            gcongr; exact pow_le_one₀ (abs_nonneg s) hs_le
        _ = Real.exp (|x| + 1) * (1 - s ^ 2) ^ (besselOrder N - 1 / 2) := by ring
    · filter_upwards [] with s _ y _
      have hexp : HasDerivAt (fun z : ℝ ↦ Real.exp (z * s)) (Real.exp (y * s) * s) y := by
        simpa using ((hasDerivAt_id' y).mul_const s).exp
      refine ((hexp.const_mul (s ^ k)).mul_const
        ((1 - s ^ 2) ^ (besselOrder N - 1 / 2))).congr_deriv ?_
      ring
  have hM0_pos (x : ℝ) : 0 < M 0 x := by
    simpa [M] using betaWeight_pos hN x
  have hratio_eq : (fun x : ℝ ↦ M 1 x / M 0 x) = Real.besselIRatio (besselOrder N) := by
    funext x
    simpa [M] using vmf_axial_first_moment hN x
  have hd_var : deriv (Real.besselIRatio (besselOrder N)) κ =
      (M 2 κ * M 0 κ - M 1 κ ^ 2) / M 0 κ ^ 2 := by
    rw [← hratio_eq]
    have hd := ((hM_hd 1 κ).div (hM_hd 0 κ) (hM0_pos κ).ne').deriv
    refine hd.trans ?_
    ring
  suffices hgoal : M 2 κ / M 0 κ = 1 - ((N : ℝ) - 1) * Real.besselIRatioDiv (besselOrder N) κ by
    simpa [M] using hgoal
  by_cases hκ : κ = 0
  · subst hκ
    have hd0 : deriv (Real.besselIRatio (besselOrder N)) 0 = (N : ℝ)⁻¹ := by
      rw [Real.deriv_besselIRatio_zero hν1]
      dsimp only [besselOrder]
      ring_nf
    have hM1_0 : M 1 0 = 0 := by
      have h1 : M 1 0 / M 0 0 = Real.besselIRatio (besselOrder N) 0 := by
        simpa [M] using vmf_axial_first_moment hN 0
      rw [Real.besselIRatio_zero] at h1
      exact (div_eq_zero_iff.mp h1).resolve_right (hM0_pos 0).ne'
    rw [hd0, hM1_0] at hd_var
    have hM0_ne : M 0 0 ≠ 0 := (hM0_pos 0).ne'
    have hM0_sq_ne : M 0 0 ^ 2 ≠ 0 := pow_ne_zero 2 hM0_ne
    have hN_ne : (N : ℝ) ≠ 0 := by positivity
    have hM2_div : M 2 0 / M 0 0 = (N : ℝ)⁻¹ := by
      have hcross : M 2 0 * M 0 0 = (N : ℝ)⁻¹ * M 0 0 ^ 2 := by
        have h' : (N : ℝ)⁻¹ * M 0 0 ^ 2 = M 2 0 * M 0 0 - 0 ^ 2 :=
          (eq_div_iff hM0_sq_ne).mp hd_var
        linarith
      calc M 2 0 / M 0 0 = (M 2 0 * M 0 0) / M 0 0 ^ 2 := by field_simp [hM0_ne]
        _ = ((N : ℝ)⁻¹ * M 0 0 ^ 2) / M 0 0 ^ 2 := by rw [hcross]
        _ = (N : ℝ)⁻¹ := mul_div_cancel_right₀ _ hM0_sq_ne
    rw [hM2_div, Real.besselIRatioDiv_zero hν1]
    dsimp only [besselOrder]
    field_simp [hN_ne]
    ring
  · have hd_riccati := (Real.hasDerivAt_besselIRatio hν1 hκ).deriv
    rw [hd_var] at hd_riccati
    have hM1_div : M 1 κ / M 0 κ = Real.besselIRatio (besselOrder N) κ := by
      simpa [M] using vmf_axial_first_moment hN κ
    have hM0_ne : M 0 κ ≠ 0 := (hM0_pos κ).ne'
    have hM1_eq : M 1 κ = Real.besselIRatio (besselOrder N) κ * M 0 κ :=
      (div_eq_iff hM0_ne).mp hM1_div
    rw [hM1_eq] at hd_riccati
    have hM2_div : M 2 κ / M 0 κ =
        1 - (2 * besselOrder N + 1) / κ * Real.besselIRatio (besselOrder N) κ := by
      field_simp [hM0_ne] at hd_riccati ⊢
      linarith
    rw [hM2_div, two_mul_besselOrder_add_one, Real.besselIRatioDiv_eq_div _ hκ]
    ring

/-- **Exact first moment of the von Mises–Fisher distribution**: for $N \ge 2$ and
$v \in \mathbb{R}^N$,
$$\int_{\mathbb{S}^{N-1}} x \, d\mathrm{vMF}(v)(x) = \frac{A_{N/2 - 1}(\|v\|)}{\|v\|} v.$$ -/
theorem integral_vmfMeasure_coe {N : ℕ} (hN : 2 ≤ N) (v : VecN N) :
    ∫ x : SpherePoint N, (x : VecN N) ∂vmfMeasure N v =
      Real.besselIRatioDiv (besselOrder N) ‖v‖ • v := by
  have : NeZero N := ⟨by omega⟩
  have hν1 : -1 < besselOrder N := by linarith [besselOrder_nonneg hN]
  by_cases hv : v = 0
  · subst hv
    have hv0 : vmfMeasure N 0 = sphereUniformMeasure N := by
      simp [vmfMeasure_def, vmfPartition_def]
    rw [hv0, norm_zero, Real.besselIRatioDiv_zero hν1, smul_zero]
    exact TauCeti.Probability.integral_coe_uniformSphereMeasure
  · set κ : ℝ := ‖v‖
    have hκ : 0 < κ := norm_pos_iff.mpr hv
    let u : SpherePoint N := ⟨κ⁻¹ • v, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hκ.le),
        inv_mul_cancel₀ hκ.ne']⟩
    have hv_eq : v = κ • (u : VecN N) := by
      change v = κ • (κ⁻¹ • v)
      rw [smul_smul, mul_inv_cancel₀ hκ.ne', one_smul]
    refine ext_inner_right ℝ fun y ↦ ?_
    have hint_coe : Integrable (fun x : SpherePoint N ↦ (x : VecN N)) (vmfMeasure N v) :=
      (continuous_subtype_val.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
    rw [real_inner_comm y (∫ x : SpherePoint N, (x : VecN N) ∂vmfMeasure N v),
      ← integral_inner hint_coe y]
    conv_lhs => arg 2; ext x; rw [real_inner_comm]
    let c : ℝ := ⟪y, (u : VecN N)⟫_ℝ
    let y_perp : VecN N := y - c • (u : VecN N)
    have hy_decomp : y = c • (u : VecN N) + y_perp := by dsimp only [y_perp]; abel
    have hy_orth : ⟪y_perp, (u : VecN N)⟫_ℝ = 0 := by
      dsimp only [y_perp, c]
      rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
        norm_eq_of_mem_sphere u]
      ring
    have hsplit : (∫ x : SpherePoint N, ⟪(x : VecN N), y⟫_ℝ ∂vmfMeasure N v) =
        c * (∫ x : SpherePoint N, ⟪(x : VecN N), (u : VecN N)⟫_ℝ ∂vmfMeasure N v) +
        ∫ x : SpherePoint N, ⟪(x : VecN N), y_perp⟫_ℝ ∂vmfMeasure N v := by
      have h1 : Integrable (fun x : SpherePoint N ↦ c * ⟪(x : VecN N), (u : VecN N)⟫_ℝ)
          (vmfMeasure N v) :=
        ((continuous_const.mul
          (continuous_subtype_val.inner continuous_const)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
      have h2 : Integrable (fun x : SpherePoint N ↦ ⟪(x : VecN N), y_perp⟫_ℝ)
          (vmfMeasure N v) :=
        ((continuous_subtype_val.inner continuous_const).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
      rw [← integral_const_mul, ← integral_add h1 h2]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only [Pi.add_apply]
      conv_lhs => rw [hy_decomp]
      rw [inner_add_right, inner_smul_right]
    have horth_zero : ∫ x : SpherePoint N, ⟪(x : VecN N), y_perp⟫_ℝ ∂vmfMeasure N v = 0 := by
      rw [integral_vmfMeasure v _]
      have hnum : (∫ x : SpherePoint N,
          Real.exp ⟪(x : VecN N), v⟫_ℝ * ⟪(x : VecN N), y_perp⟫_ℝ ∂sphereUniformMeasure N) = 0 := by
        have hcongr : (fun x : SpherePoint N ↦
            Real.exp ⟪(x : VecN N), v⟫_ℝ * ⟪(x : VecN N), y_perp⟫_ℝ) =
            fun x : SpherePoint N ↦
              ⟪(x : VecN N), y_perp⟫_ℝ * Real.exp (κ * ⟪(x : VecN N), (u : VecN N)⟫_ℝ) := by
          funext x
          rw [hv_eq, inner_smul_right, mul_comm]
        rw [hcongr]
        exact integral_sphereUniformMeasure_inner_orth_mul_eq_zero u hy_orth
          (Real.continuous_exp.comp (by fun_prop))
      rw [hnum, zero_div]
    have hax : ∫ x : SpherePoint N, ⟪(x : VecN N), (u : VecN N)⟫_ℝ ∂vmfMeasure N v =
        Real.besselIRatio (besselOrder N) κ := by
      rw [hv_eq]
      exact (integral_vmfMeasure_inner_unit hN u κ continuous_id).trans
        (vmf_axial_first_moment hN κ)
    rw [hsplit, horth_zero, add_zero, hax, hv_eq, Real.besselIRatioDiv_eq_div _ hκ.ne',
      inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real,
      real_inner_comm]
    dsimp only [c, κ]
    field_simp [hκ.ne']

/-- **Exact second-moment quadratic form of the von Mises–Fisher distribution**: for $N \ge 2$
and $v, w \in \mathbb{R}^N$,
$$\int_{\mathbb{S}^{N-1}} \langle x, w\rangle^2 \, d\mathrm{vMF}(v)(x)
  = \frac{A_{N/2 - 1}(\|v\|)}{\|v\|} \|w\|^2
    + \left(1 - \frac{N A_{N/2 - 1}(\|v\|)}{\|v\|}\right)
      \mathbf{1}_{v \ne 0}\langle w, \|v\|^{-1} v\rangle^2.$$ -/
theorem integral_vmfMeasure_inner_sq {N : ℕ} (hN : 2 ≤ N) (v w : VecN N) :
    ∫ x : SpherePoint N, ⟪(x : VecN N), w⟫_ℝ ^ 2 ∂vmfMeasure N v =
      Real.besselIRatioDiv (besselOrder N) ‖v‖ * ‖w‖ ^ 2 +
        (1 - (N : ℝ) * Real.besselIRatioDiv (besselOrder N) ‖v‖) *
          if v = 0 then 0 else ⟪w, ‖v‖⁻¹ • v⟫_ℝ ^ 2 := by
  have : NeZero N := ⟨by omega⟩
  have hν1 : -1 < besselOrder N := by linarith [besselOrder_nonneg hN]
  have hunit_var (u : SpherePoint N) (κ : ℝ) :
      ∫ x : SpherePoint N, ⟪(x : VecN N), (u : VecN N)⟫_ℝ ^ 2
        ∂vmfMeasure N (κ • (u : VecN N)) =
      1 - ((N : ℝ) - 1) * Real.besselIRatioDiv (besselOrder N) κ :=
    (integral_vmfMeasure_inner_unit hN u κ (continuous_pow 2)).trans
      (vmf_axial_second_moment hN κ)
  have horth_var (u : SpherePoint N) (κ : ℝ) {z : VecN N} (hz : ⟪z, (u : VecN N)⟫_ℝ = 0) :
      ∫ x : SpherePoint N, ⟪(x : VecN N), z⟫_ℝ ^ 2 ∂vmfMeasure N (κ • (u : VecN N)) =
        Real.besselIRatioDiv (besselOrder N) κ * ‖z‖ ^ 2 := by
    by_cases hz0 : z = 0
    · simp [hz0]
    · set r : ℝ := ‖z‖
      have hr : 0 < r := norm_pos_iff.mpr hz0
      let u_z : SpherePoint N := ⟨r⁻¹ • z, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
          inv_mul_cancel₀ hr.ne']⟩
      have hz_eq : z = r • (u_z : VecN N) := by
        change z = r • (r⁻¹ • z)
        rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
      have huz_orth : ⟪(u_z : VecN N), (u : VecN N)⟫_ℝ = 0 := by
        change ⟪r⁻¹ • z, (u : VecN N)⟫_ℝ = 0
        rw [inner_smul_left, RCLike.conj_to_real, hz, mul_zero]
      have hN0 : 0 < N := by omega
      let e₀ : SpherePoint N := ⟨EuclideanSpace.single ⟨0, hN0⟩ 1, by
        rw [mem_sphere_zero_iff_norm, PiLp.norm_single, Real.norm_eq_abs, abs_one]⟩
      let R : VecN N ≃ₗᵢ[ℝ] VecN N := householderReflect ((e₀ : VecN N) - (u : VecN N))
      let b : Fin N → VecN N := fun i ↦ R (EuclideanSpace.single i 1)
      have hb0 : b ⟨0, hN0⟩ = (u : VecN N) :=
        householderReflect_unit_to_unit e₀ u
      have hb_norm : ∀ i : Fin N, ‖b i‖ = 1 := fun i ↦ by
        dsimp only [b]
        rw [R.norm_map, PiLp.norm_single, Real.norm_eq_abs, abs_one]
      have hb_orth : ∀ i j : Fin N, i ≠ j → ⟪b i, b j⟫_ℝ = 0 := fun i j hij ↦ by
        dsimp only [b]
        rw [R.inner_map_map, EuclideanSpace.inner_single_left]
        simp [hij]
      have hsum_sq : ∀ x : SpherePoint N,
          ∑ i : Fin N, ⟪(x : VecN N), b i⟫_ℝ ^ 2 = 1 := fun x ↦ by
        have h1 : ∀ i : Fin N, ⟪(x : VecN N), b i⟫_ℝ = (R.symm (x : VecN N)) i := fun i ↦ by
          dsimp only [b]
          rw [← R.symm.inner_map_map, R.symm_apply_apply, EuclideanSpace.inner_single_right]
          simp
        simp_rw [h1]
        have h2 := EuclideanSpace.norm_sq_eq (R.symm (x : VecN N))
        simp only [Real.norm_eq_abs, sq_abs] at h2
        rw [← h2, R.symm.norm_map, norm_eq_of_mem_sphere x, one_pow]
      have h_equal_orth : ∀ i : Fin N, i ≠ ⟨0, hN0⟩ →
          ∫ x : SpherePoint N, ⟪(x : VecN N), b i⟫_ℝ ^ 2 ∂vmfMeasure N (κ • (u : VecN N)) =
            ∫ x : SpherePoint N, ⟪(x : VecN N), (u_z : VecN N)⟫_ℝ ^ 2
              ∂vmfMeasure N (κ • (u : VecN N)) := by
        intro i hi
        have hbi_orth : ⟪b i, (u : VecN N)⟫_ℝ = 0 := by
          rw [← hb0]
          exact hb_orth i ⟨0, hN0⟩ hi
        let bi_sph : SpherePoint N := ⟨b i, by rw [mem_sphere_zero_iff_norm]; exact hb_norm i⟩
        let U : VecN N ≃ₗᵢ[ℝ] VecN N := householderReflect ((bi_sph : VecN N) - (u_z : VecN N))
        have hU_bi : U (b i) = (u_z : VecN N) :=
          householderReflect_unit_to_unit bi_sph u_z
        have hU_u : U (u : VecN N) = (u : VecN N) := by
          by_cases ha : (bi_sph : VecN N) - (u_z : VecN N) = 0
          · simp only [U, householderReflect, ha, ↓reduceDIte]
            rfl
          · simp only [U, householderReflect]
            split_ifs
            simp only [LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
              AddHom.coe_mk]
            have hua : ⟪(u : VecN N), (bi_sph : VecN N) - (u_z : VecN N)⟫_ℝ = 0 := by
              rw [inner_sub_right, real_inner_comm (bi_sph : VecN N) (u : VecN N),
                show (bi_sph : VecN N) = b i from rfl, hbi_orth,
                real_inner_comm (u_z : VecN N) (u : VecN N), huz_orth, sub_zero]
            rw [hua, mul_zero, zero_smul, sub_zero]
        let φ : SpherePoint N → SpherePoint N := Subtype.map U fun x hx ↦ by simpa using hx
        have hφ : Measurable φ := U.continuous.measurable.subtype_map _
        have hmap_u : (sphereUniformMeasure N).map φ = sphereUniformMeasure N :=
          U.map_uniformSphereMeasure
        rw [integral_vmfMeasure _ _, integral_vmfMeasure _ _]
        congr 1
        let ψ : SpherePoint N → ℝ := fun y ↦
          Real.exp ⟪(y : VecN N), κ • (u : VecN N)⟫_ℝ * ⟪(y : VecN N), (u_z : VecN N)⟫_ℝ ^ 2
        have hψ_meas : AEStronglyMeasurable ψ (sphereUniformMeasure N) :=
          ((Real.continuous_exp.comp (continuous_subtype_val.inner continuous_const)).mul
            ((continuous_subtype_val.inner continuous_const).pow 2)).aestronglyMeasurable
        rw [← hmap_u] at hψ_meas
        calc ∫ x : SpherePoint N, Real.exp ⟪(x : VecN N), κ • (u : VecN N)⟫_ℝ *
              ⟪(x : VecN N), b i⟫_ℝ ^ 2 ∂sphereUniformMeasure N
            = ∫ x : SpherePoint N, ψ (φ x) ∂sphereUniformMeasure N := by
              refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
              dsimp only [ψ]
              have hx1 : (φ x : VecN N) = U (x : VecN N) := rfl
              rw [hx1]
              have h1 : ⟪U (x : VecN N), κ • (u : VecN N)⟫_ℝ =
                  ⟪(x : VecN N), κ • (u : VecN N)⟫_ℝ := by
                calc ⟪U (x : VecN N), κ • (u : VecN N)⟫_ℝ
                    = ⟪U (x : VecN N), U (κ • (u : VecN N))⟫_ℝ := by rw [map_smul, hU_u]
                  _ = ⟪(x : VecN N), κ • (u : VecN N)⟫_ℝ := U.inner_map_map _ _
              have h2 : ⟪U (x : VecN N), (u_z : VecN N)⟫_ℝ = ⟪(x : VecN N), b i⟫_ℝ := by
                calc ⟪U (x : VecN N), (u_z : VecN N)⟫_ℝ
                    = ⟪U (x : VecN N), U (b i)⟫_ℝ := by rw [hU_bi]
                  _ = ⟪(x : VecN N), b i⟫_ℝ := U.inner_map_map _ _
              rw [h1, h2]
          _ = ∫ y : SpherePoint N, ψ y ∂((sphereUniformMeasure N).map φ) :=
              (integral_map hφ.aemeasurable hψ_meas).symm
          _ = ∫ y : SpherePoint N, ψ y ∂sphereUniformMeasure N := by
              rw [hmap_u]
      have htotal : (∑ i : Fin N, ∫ x : SpherePoint N, ⟪(x : VecN N), b i⟫_ℝ ^ 2
          ∂vmfMeasure N (κ • (u : VecN N))) = 1 := by
        have hint_f : ∀ s : Finset (Fin N),
            Integrable (fun x : SpherePoint N ↦ ∑ i ∈ s, ⟪(x : VecN N), b i⟫_ℝ ^ 2)
              (vmfMeasure N (κ • (u : VecN N))) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            simp_rw [Finset.sum_insert ha]
            refine Integrable.add ?_ ih
            exact (((continuous_subtype_val.inner continuous_const).pow
              2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        have hint_sum : ∀ s : Finset (Fin N),
            ∑ i ∈ s, ∫ x : SpherePoint N, ⟪(x : VecN N), b i⟫_ℝ ^ 2
              ∂vmfMeasure N (κ • (u : VecN N)) =
            ∫ x : SpherePoint N, ∑ i ∈ s, ⟪(x : VecN N), b i⟫_ℝ ^ 2
              ∂vmfMeasure N (κ • (u : VecN N)) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, ih, ← integral_add]
            · simp_rw [Finset.sum_insert ha]
            · exact (((continuous_subtype_val.inner continuous_const).pow
                2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            · exact hint_f s
        rw [hint_sum Finset.univ]
        simp_rw [hsum_sq]
        simp [probReal_univ]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hN0⟩ : Fin N))] at htotal
      have h0_term : ∫ x : SpherePoint N, ⟪(x : VecN N), b ⟨0, hN0⟩⟫_ℝ ^ 2
          ∂vmfMeasure N (κ • (u : VecN N)) =
          1 - ((N : ℝ) - 1) * Real.besselIRatioDiv (besselOrder N) κ := by
        rw [hb0]
        exact hunit_var u κ
      have hrest : ∑ i ∈ Finset.univ.erase (⟨0, hN0⟩ : Fin N),
          ∫ x : SpherePoint N, ⟪(x : VecN N), b i⟫_ℝ ^ 2 ∂vmfMeasure N (κ • (u : VecN N)) =
          ((N : ℝ) - 1) * ∫ x : SpherePoint N, ⟪(x : VecN N), (u_z : VecN N)⟫_ℝ ^ 2
            ∂vmfMeasure N (κ • (u : VecN N)) := by
        rw [Finset.sum_congr rfl fun i hi ↦ h_equal_orth i (Finset.mem_erase.mp hi).1,
          Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
      have hN1_ne : (N : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ N := by exact_mod_cast hN
        linarith
      have huz_sq : ∫ x : SpherePoint N, ⟪(x : VecN N), (u_z : VecN N)⟫_ℝ ^ 2
          ∂vmfMeasure N (κ • (u : VecN N)) = Real.besselIRatioDiv (besselOrder N) κ := by
        rw [h0_term, hrest] at htotal
        have hmul : ((N : ℝ) - 1) * ∫ x : SpherePoint N, ⟪(x : VecN N), (u_z : VecN N)⟫_ℝ ^ 2
            ∂vmfMeasure N (κ • (u : VecN N)) =
            ((N : ℝ) - 1) * Real.besselIRatioDiv (besselOrder N) κ := by linarith
        exact mul_left_cancel₀ hN1_ne hmul
      rw [hz_eq]
      simp_rw [inner_smul_right, mul_pow]
      rw [integral_const_mul, huz_sq, mul_comm]
  by_cases hv : v = 0
  · subst hv
    simp only [↓reduceIte, mul_zero, add_zero, norm_zero, Real.besselIRatioDiv_zero hν1]
    have hN_ne : (N : ℝ) ≠ 0 := by positivity
    have hcoeff : (2 * (besselOrder N + 1))⁻¹ = (N : ℝ)⁻¹ := by
      dsimp only [besselOrder]
      field_simp [hN_ne]
      ring
    rw [hcoeff]
    by_cases hw : w = 0
    · simp [hw]
    · set r : ℝ := ‖w‖
      have hr : 0 < r := norm_pos_iff.mpr hw
      let u_w : SpherePoint N := ⟨r⁻¹ • w, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
          inv_mul_cancel₀ hr.ne']⟩
      have hw_eq : w = r • (u_w : VecN N) := by
        change w = r • (r⁻¹ • w)
        rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
      have hN0 : 0 < N := by omega
      have hN1 : 1 < N := by omega
      let hu0 : SpherePoint N := ⟨EuclideanSpace.single ⟨0, hN0⟩ 1, by
        rw [mem_sphere_zero_iff_norm, PiLp.norm_single, Real.norm_eq_abs, abs_one]⟩
      let hu1 : SpherePoint N := ⟨EuclideanSpace.single ⟨1, hN1⟩ 1, by
        rw [mem_sphere_zero_iff_norm, PiLp.norm_single, Real.norm_eq_abs, abs_one]⟩
      have h10 : ⟪(hu1 : VecN N), (hu0 : VecN N)⟫_ℝ = 0 := by
        dsimp only [hu0, hu1]
        rw [EuclideanSpace.inner_single_left]
        simp
      have horth1 := horth_var hu0 0 h10
      rw [zero_smul, Real.besselIRatioDiv_zero hν1, hcoeff,
        norm_eq_of_mem_sphere hu1, one_pow, mul_one] at horth1
      have hv0 : vmfMeasure N 0 = sphereUniformMeasure N := by
        simp [vmfMeasure_def, vmfPartition_def]
      have hrot : ∫ x : SpherePoint N, ⟪(x : VecN N), (u_w : VecN N)⟫_ℝ ^ 2
          ∂vmfMeasure N 0 = (N : ℝ)⁻¹ := by
        rw [hv0, integral_sphereUniformMeasure_inner_eq u_w hu1 (continuous_pow 2), ← hv0]
        exact horth1
      rw [hw_eq]
      simp_rw [inner_smul_right, mul_pow]
      rw [integral_const_mul, hrot, mul_comm]
  · simp only [hv, ↓reduceIte]
    set κ : ℝ := ‖v‖
    have hκ : 0 < κ := norm_pos_iff.mpr hv
    let u : SpherePoint N := ⟨κ⁻¹ • v, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hκ.le),
        inv_mul_cancel₀ hκ.ne']⟩
    have hv_eq : v = κ • (u : VecN N) := by
      change v = κ • (κ⁻¹ • v)
      rw [smul_smul, mul_inv_cancel₀ hκ.ne', one_smul]
    let c : ℝ := ⟪w, (u : VecN N)⟫_ℝ
    let z : VecN N := w - c • (u : VecN N)
    have hw_decomp : w = c • (u : VecN N) + z := by dsimp only [z]; abel
    have hz_orth : ⟪z, (u : VecN N)⟫_ℝ = 0 := by
      dsimp only [z, c]
      rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
        norm_eq_of_mem_sphere u]
      ring
    have hw_norm_sq : ‖w‖ ^ 2 = c ^ 2 + ‖z‖ ^ 2 := by
      conv_lhs => rw [hw_decomp]
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere u, mul_one,
        sq_abs, inner_smul_left, RCLike.conj_to_real, real_inner_comm z (u : VecN N), hz_orth]
      ring
    have hcross_zero :
        ∫ x : SpherePoint N, ⟪(x : VecN N), (u : VecN N)⟫_ℝ * ⟪(x : VecN N), z⟫_ℝ
          ∂vmfMeasure N v = 0 := by
      rw [integral_vmfMeasure v _]
      have hnum : (∫ x : SpherePoint N, Real.exp ⟪(x : VecN N), v⟫_ℝ *
          (⟪(x : VecN N), (u : VecN N)⟫_ℝ * ⟪(x : VecN N), z⟫_ℝ) ∂sphereUniformMeasure N) = 0 := by
        have hcongr : (fun x : SpherePoint N ↦ Real.exp ⟪(x : VecN N), v⟫_ℝ *
            (⟪(x : VecN N), (u : VecN N)⟫_ℝ * ⟪(x : VecN N), z⟫_ℝ)) =
            fun x : SpherePoint N ↦ ⟪(x : VecN N), z⟫_ℝ *
              (⟪(x : VecN N), (u : VecN N)⟫_ℝ * Real.exp (κ * ⟪(x : VecN N), (u : VecN N)⟫_ℝ)) := by
          funext x
          rw [hv_eq, inner_smul_right]
          ring
        rw [hcongr]
        exact integral_sphereUniformMeasure_inner_orth_mul_eq_zero u hz_orth
          (continuous_id.mul (Real.continuous_exp.comp (by fun_prop)))
      rw [hnum, zero_div]
    have hsq_expand :
        ∫ x : SpherePoint N, ⟪(x : VecN N), w⟫_ℝ ^ 2 ∂vmfMeasure N v =
        c ^ 2 * (∫ x : SpherePoint N, ⟪(x : VecN N), (u : VecN N)⟫_ℝ ^ 2 ∂vmfMeasure N v) +
        ∫ x : SpherePoint N, ⟪(x : VecN N), z⟫_ℝ ^ 2 ∂vmfMeasure N v := by
      let f₁ : SpherePoint N → ℝ := fun x ↦ c ^ 2 * ⟪(x : VecN N), (u : VecN N)⟫_ℝ ^ 2
      let f₂ : SpherePoint N → ℝ := fun x ↦
        2 * c * (⟪(x : VecN N), (u : VecN N)⟫_ℝ * ⟪(x : VecN N), z⟫_ℝ)
      let f₃ : SpherePoint N → ℝ := fun x ↦ ⟪(x : VecN N), z⟫_ℝ ^ 2
      have hi1 : Integrable f₁ (vmfMeasure N v) :=
        ((continuous_const.mul
          ((continuous_subtype_val.inner continuous_const).pow 2)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
      have hi2 : Integrable f₂ (vmfMeasure N v) :=
        ((continuous_const.mul ((continuous_subtype_val.inner continuous_const).mul
          (continuous_subtype_val.inner continuous_const))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
      have hi3 : Integrable f₃ (vmfMeasure N v) :=
        (((continuous_subtype_val.inner continuous_const).pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
      have hi12 : Integrable (fun x ↦ f₁ x + f₂ x) (vmfMeasure N v) := hi1.add hi2
      have hcongr : (fun x : SpherePoint N ↦ ⟪(x : VecN N), w⟫_ℝ ^ 2) =
          fun x : SpherePoint N ↦ (f₁ x + f₂ x) + f₃ x := by
        funext x
        dsimp only [f₁, f₂, f₃]
        conv_lhs => rw [hw_decomp]
        rw [inner_add_right, inner_smul_right]
        ring
      rw [hcongr, integral_add hi12 hi3, integral_add hi1 hi2]
      dsimp only [f₁, f₂, f₃]
      rw [integral_const_mul, integral_const_mul, hcross_zero]
      ring
    rw [hsq_expand, hv_eq, hunit_var u κ, horth_var u κ hz_orth,
      smul_smul, inv_mul_cancel₀ hκ.ne', one_smul, hw_norm_sq]
    change c ^ 2 * (1 - ((N : ℝ) - 1) * Real.besselIRatioDiv (besselOrder N) κ) +
        Real.besselIRatioDiv (besselOrder N) κ * ‖z‖ ^ 2 =
      Real.besselIRatioDiv (besselOrder N) κ * (c ^ 2 + ‖z‖ ^ 2) +
        (1 - (N : ℝ) * Real.besselIRatioDiv (besselOrder N) κ) * c ^ 2
    ring

/-- **Self-axis second moment of the von Mises–Fisher distribution**: for $N \ge 2$ and
$v \in \mathbb{R}^N$,
$$\int_{\mathbb{S}^{N-1}} \langle x, v\rangle^2 \, d\mathrm{vMF}(v)(x)
  = \|v\|^2 \left(1 - \frac{(N - 1) A_{N/2 - 1}(\|v\|)}{\|v\|}\right).$$ -/
theorem integral_vmfMeasure_inner_self_sq {N : ℕ} (hN : 2 ≤ N) (v : VecN N) :
    ∫ x : SpherePoint N, ⟪(x : VecN N), v⟫_ℝ ^ 2 ∂vmfMeasure N v =
      ‖v‖ ^ 2 * (1 - ((N : ℝ) - 1) * Real.besselIRatioDiv (besselOrder N) ‖v‖) := by
  rw [integral_vmfMeasure_inner_sq hN v v]
  by_cases hv : v = 0
  · simp [hv]
  · simp only [hv, ↓reduceIte, inner_smul_right, real_inner_self_eq_norm_sq]
    have hv_ne : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    field_simp [hv_ne]
    ring

end Moments

end Papers.arxiv_1903_02216

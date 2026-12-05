module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitriy Bilyk, Alexey Glazyrin, Ryan
   Matzke, Josiah Park, Oleksandr Vlasiuk, "Energy on spheres and discreteness of minimizing
   measures", arXiv:1908.10354 (v1), https://arxiv.org/abs/1908.10354, DOI:
   https://doi.org/10.1016/j.jfa.2021.108995. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Sphere.Cap
public import Mathlib.Analysis.Analytic.Basic
public import Papers.arxiv_1908_10354.SignedEnergy

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Analytic.Complexification.Neighborhood

/-!
# Minimizers of Spherical Energies with Real-Analytic Kernels

Real-analyticity of spherical potentials along great circles, global constancy from open-set or
infinite-set constancy on the circle, empty-interior and two-dimensional finiteness/discreteness
results for minimizers of real-analytic kernels not minimized by the uniform surface measure, and
the Section 5 flat-top spherical-cap counterexample and `d = 1` sharpness witness.

## Main declarations

- **Great-circle real-analyticity and global constancy**:
  `Papers.arxiv_1908_10354.analyticOnNhd_spherePotential_greatCircle`,
  `Papers.arxiv_1908_10354.spherePotential_const_of_constOn_open`,
  `Papers.arxiv_1908_10354.spherePotential_const_of_infinite_constOn_dim_two`,
  `Papers.arxiv_1908_10354.sphereEnergy_eq_uniformSphereMeasure_of_spherePotential_const`.
- **Minimizers of real-analytic kernels (Theorem 5.1)**:
  `Papers.arxiv_1908_10354.interior_support_eq_empty_of_analytic`,
  `Papers.arxiv_1908_10354.interior_support_eq_empty_of_analytic_of_not_posDefUpToConst`,
  `Papers.arxiv_1908_10354.finite_and_discreteTopology_support_of_analytic_dim_two`,
  `Papers.arxiv_1908_10354.finite_and_discreteTopology_support_of_analytic_dim_two_of_not_posDef`,
  `Papers.arxiv_1908_10354.analytic_minimizer_support_empty_interior_and_dim_two_discrete`.
- **Flat-top spherical-cap counterexample and sharpness witnesses**:
  `Papers.arxiv_1908_10354.isSphereEnergyMinimizer_normalizedCap_flatTop`,
  `Papers.arxiv_1908_10354.exists_minimizer_nonempty_interior_flatTopCap`,
  `Papers.arxiv_1908_10354.flatTopCapKernel`,
  `Papers.arxiv_1908_10354.exists_minimizer_nonempty_interior_flatTopCapKernel_dim_three`,
  `Papers.arxiv_1908_10354.exists_analytic_minimizer_nonempty_interior_dim_one`,
  `Papers.arxiv_1908_10354.exists_analytic_minimizer_nonvacuous_dim_two`.

## Source correspondence

Coverage of `arXiv:1908.10354v1` (Section 5):
- Theorem 5.1:
  `Papers.arxiv_1908_10354.interior_support_eq_empty_of_analytic`,
  `Papers.arxiv_1908_10354.interior_support_eq_empty_of_analytic_of_not_posDefUpToConst`,
  `Papers.arxiv_1908_10354.finite_and_discreteTopology_support_of_analytic_dim_two`,
  `Papers.arxiv_1908_10354.analytic_minimizer_support_empty_interior_and_dim_two_discrete`.
- Flat-top spherical-cap counterexample (Section 5, after Theorem 5.1):
  `Papers.arxiv_1908_10354.isSphereEnergyMinimizer_normalizedCap_flatTop`,
  `Papers.arxiv_1908_10354.exists_minimizer_nonempty_interior_flatTopCap`,
  `Papers.arxiv_1908_10354.flatTopCapKernel`,
  `Papers.arxiv_1908_10354.exists_minimizer_nonempty_interior_flatTopCapKernel_dim_three`.

## Formalization notes

None.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace BigOperators

namespace Papers.arxiv_1908_10354

local notation:max "Eucl" d:max => EuclideanSpace ℝ (Fin d)
local notation:max "Sph" d:max => Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1

/-! ### Private analytic and geometric helpers -/

section Helpers

private lemma inner_mem_Icc_of_mem_sphere {d : ℕ} (x y : Sph d) :
    ⟪(x : Eucl d), (y : Eucl d)⟫_ℝ ∈ Icc (-1 : ℝ) 1 :=
  abs_le.mp <| (abs_real_inner_le_norm _ _).trans_eq <| by
    rw [mem_sphere_zero_iff_norm.mp x.property, mem_sphere_zero_iff_norm.mp y.property, mul_one]

private lemma inner_self_of_mem_sphere {d : ℕ} (x : Sph d) :
    ⟪(x : Eucl d), (x : Eucl d)⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp x.property, one_pow]

private lemma nontrivial_euclideanSpace_of_one_le {d : ℕ} (hd : 1 ≤ d) : Nontrivial (Eucl d) :=
  ⟨⟨EuclideanSpace.single ⟨0, hd⟩ 1, 0, fun h ↦ by
    have h0 := congrArg (fun v : Eucl d ↦ v ⟨0, hd⟩) h; simp at h0⟩⟩

private lemma nontrivial_euclideanSpace_of_isProbabilityMeasure {d : ℕ} {μ : Measure (Sph d)}
    [IsProbabilityMeasure μ] : Nontrivial (Eucl d) := by
  obtain ⟨x, -⟩ := Measure.nonempty_support (IsProbabilityMeasure.ne_zero μ)
  exact ⟨⟨(x : Eucl d), 0, ne_zero_of_mem_sphere one_ne_zero x⟩⟩

private lemma continuous_kernel_right {d : ℕ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) (x : Sph d) :
    Continuous fun y : Sph d ↦ f ⟪(x : Eucl d), (y : Eucl d)⟫_ℝ :=
  hf.comp_continuous (continuous_const.inner continuous_subtype_val)
    fun y ↦ inner_mem_Icc_of_mem_sphere x y

private lemma integrable_kernel_right {d : ℕ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) (μ : Measure (Sph d)) [IsFiniteMeasure μ] (x : Sph d) :
    Integrable (fun y : Sph d ↦ f ⟪(x : Eucl d), (y : Eucl d)⟫_ℝ) μ :=
  (continuous_kernel_right hf x).integrable_of_hasCompactSupport (.of_compactSpace _)

private lemma le_sphereEnergy_of_forall_le {d : ℕ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) {c : ℝ} (hge : ∀ t ∈ Icc (-1 : ℝ) 1, c ≤ f t)
    (ρ : Measure (Sph d)) [IsProbabilityMeasure ρ] : c ≤ sphereEnergy f ρ := by
  rw [sphereEnergy_eq_integral_spherePotential]
  have hpot (x : Sph d) : c ≤ spherePotential f ρ x := by
    have hle := integral_mono (integrable_const (μ := ρ) c) (integrable_kernel_right hf ρ x)
      fun y ↦ hge _ (inner_mem_Icc_of_mem_sphere x y)
    simpa [integral_const, probReal_univ, spherePotential_def] using hle
  have hle := integral_mono (integrable_const (μ := ρ) c)
    ((continuous_spherePotential hf ρ).integrable_of_hasCompactSupport (.of_compactSpace _)) hpot
  simpa [integral_const, probReal_univ] using hle

private lemma exists_complexification_Icc {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f (Icc (-1 : ℝ) 1)) :
    ∃ (W : Set ℂ) (Fc : ℂ → ℂ), IsOpen W ∧
      (∀ t ∈ Icc (-1 : ℝ) 1, (t : ℂ) ∈ W) ∧ AnalyticOnNhd ℂ Fc W ∧
      (∀ t ∈ Icc (-1 : ℝ) 1, Fc (t : ℂ) = (f t : ℂ)) := by
  let U₁ : Set (Fin 1 → ℝ) := (fun u : Fin 1 → ℝ ↦ u 0) ⁻¹' {t : ℝ | AnalyticAt ℝ f t}
  have hf₁ : AnalyticOnNhd ℝ (fun u : Fin 1 → ℝ ↦ f (u 0)) U₁ := fun u hu ↦
    AnalyticAt.comp (g := f) (f := fun v : Fin 1 → ℝ ↦ v 0) hu
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).analyticAt u)
  obtain ⟨W₁, hW₁_open, hW₁_real, _, F₁, hF₁_an, hF₁_eq, _⟩ :=
    hf₁.exists_complexification ((isOpen_analyticAt ℝ f).preimage (continuous_apply 0))
  let ιℂ : ℂ →L[ℂ] (Fin 1 → ℂ) := ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℂ ℂ
  refine ⟨ιℂ ⁻¹' W₁, fun z ↦ F₁ (ιℂ z), hW₁_open.preimage ιℂ.continuous,
    fun t ht ↦ by simpa [ιℂ] using (hW₁_real fun _ ↦ t).mpr (hf t ht),
    fun z hz ↦ (hF₁_an (ιℂ z) hz).comp (ιℂ.analyticAt z),
    fun t ht ↦ by simpa [ιℂ] using hF₁_eq (fun _ ↦ t) (hf t ht)⟩

private lemma exists_orth_unit_of_two_le {d : ℕ} (hd : 2 ≤ d) (x₀ : Sph d) :
    ∃ b : Sph d, ⟪(x₀ : Eucl d), (b : Eucl d)⟫_ℝ = 0 := by
  let e₀ : Eucl d := EuclideanSpace.single ⟨0, by omega⟩ 1
  let e₁ : Eucl d := EuclideanSpace.single ⟨1, hd⟩ 1
  have horth (u : Eucl d) : ⟪(x₀ : Eucl d), u - ⟪u, (x₀ : Eucl d)⟫_ℝ • (x₀ : Eucl d)⟫_ℝ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, inner_self_of_mem_sphere, real_inner_comm, mul_one,
      sub_self]
  have hne : e₀ - ⟪e₀, (x₀ : Eucl d)⟫_ℝ • (x₀ : Eucl d) ≠ 0 ∨
      e₁ - ⟪e₁, (x₀ : Eucl d)⟫_ℝ • (x₀ : Eucl d) ≠ 0 := by
    by_contra h; push Not at h
    have he₀ : e₀ = ⟪e₀, (x₀ : Eucl d)⟫_ℝ • (x₀ : Eucl d) := sub_eq_zero.mp h.1
    have he₁ : e₁ = ⟪e₁, (x₀ : Eucl d)⟫_ℝ • (x₀ : Eucl d) := sub_eq_zero.mp h.2
    have h01 : ⟪e₀, e₁⟫_ℝ = 0 := by rw [EuclideanSpace.inner_single_right]; simp [e₀]
    have hnz {i : Fin d} {u : Eucl d} (hu : u = EuclideanSpace.single i 1)
        (hcol : u = ⟪u, (x₀ : Eucl d)⟫_ℝ • (x₀ : Eucl d)) : ⟪u, (x₀ : Eucl d)⟫_ℝ ≠ 0 := by
      intro hz; rw [hz, zero_smul] at hcol
      have := congrArg (fun v : Eucl d ↦ v i) hcol; simp [hu] at this
    rw [he₀, he₁, real_inner_smul_left, real_inner_smul_right, inner_self_of_mem_sphere, mul_one]
      at h01
    exact mul_ne_zero (hnz rfl he₀) (hnz rfl he₁) h01
  have mk {v : Eucl d} (hv : v ≠ 0) (hxv : ⟪(x₀ : Eucl d), v⟫_ℝ = 0) :
      ∃ b : Sph d, ⟪(x₀ : Eucl d), (b : Eucl d)⟫_ℝ = 0 :=
    ⟨⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.mpr <| by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩,
      by rw [real_inner_smul_right, hxv, mul_zero]⟩
  exact hne.elim (fun hv ↦ mk hv (horth e₀)) (fun hv ↦ mk hv (horth e₁))

private lemma exists_greatCircle_connecting {d : ℕ} (hd : 2 ≤ d) (x₀ x : Sph d) :
    ∃ (b : Sph d) (hb : ⟪(x₀ : Eucl d), (b : Eucl d)⟫_ℝ = 0) (θ : ℝ),
      TauCeti.greatCircle x₀ b hb θ = x := by
  let t : ℝ := ⟪(x : Eucl d), (x₀ : Eucl d)⟫_ℝ
  let v : Eucl d := (x : Eucl d) - t • (x₀ : Eucl d)
  by_cases hv : v = 0
  · obtain ⟨b, hb⟩ := exists_orth_unit_of_two_le hd x₀
    have hx_eq : (x : Eucl d) = t • (x₀ : Eucl d) := sub_eq_zero.mp hv
    have ht_sq : t ^ 2 = 1 := by
      have h1 := inner_self_of_mem_sphere x
      rw [hx_eq, real_inner_smul_left, real_inner_smul_right, inner_self_of_mem_sphere] at h1
      nlinarith
    rcases sq_eq_one_iff.mp ht_sq with ht1 | ht1
    · exact ⟨b, hb, 0, Subtype.ext <| by simpa [TauCeti.greatCircle_zero, ht1] using hx_eq.symm⟩
    · refine ⟨b, hb, Real.pi, Subtype.ext ?_⟩
      have hpi : TauCeti.greatCircle x₀ b hb Real.pi = -x₀ := by
        simpa [zero_add] using TauCeti.greatCircle_add_pi x₀ b hb 0
      rw [hpi, coe_neg_sphere, hx_eq, ht1, neg_one_smul]
  · have hxv : ⟪(x₀ : Eucl d), v⟫_ℝ = 0 := by
      simp only [v, t, inner_sub_right, real_inner_smul_right, inner_self_of_mem_sphere,
        real_inner_comm, mul_one, sub_self]
    let b : Sph d := ⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.mpr <| by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩
    have hb : ⟪(x₀ : Eucl d), (b : Eucl d)⟫_ℝ = 0 := by
      change ⟪(x₀ : Eucl d), ‖v‖⁻¹ • v⟫_ℝ = 0; rw [real_inner_smul_right, hxv, mul_zero]
    have hx_span : (x : Eucl d) ∈ Submodule.span ℝ {(x₀ : Eucl d), (b : Eucl d)} := by
      have hx_eq : (x : Eucl d) = t • (x₀ : Eucl d) + ‖v‖ • (b : Eucl d) := by
        change (x : Eucl d) = t • (x₀ : Eucl d) + ‖v‖ • (‖v‖⁻¹ • v)
        rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]; simp [v]
      rw [hx_eq]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    have hx_range : x ∈ range (TauCeti.greatCircle x₀ b hb) := by
      rw [TauCeti.range_greatCircle]; exact hx_span
    obtain ⟨θ, hθ⟩ := hx_range
    exact ⟨b, hb, θ, hθ⟩

private lemma exists_angle_mem_Icc_greatCircle_dim_two
    (e₀ e₁ : Sph 2) (he₀ : (e₀ : Eucl 2) = EuclideanSpace.single 0 1)
    (he₁ : (e₁ : Eucl 2) = EuclideanSpace.single 1 1)
    (he₀₁ : ⟪(e₀ : Eucl 2), (e₁ : Eucl 2)⟫_ℝ = 0) (x : Sph 2) :
    ∃ θ ∈ Icc (0 : ℝ) (2 * Real.pi), TauCeti.greatCircle e₀ e₁ he₀₁ θ = x := by
  set a : ℝ := (x : Eucl 2) 0; set b : ℝ := (x : Eucl 2) 1
  have hsq : a ^ 2 + b ^ 2 = 1 := by
    have hnorm : ‖(x : Eucl 2)‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp x.property, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hnorm
    simpa [a, b, Real.norm_eq_abs, sq_abs] using hnorm
  have ha1 : -1 ≤ a := by nlinarith [sq_nonneg b]
  have ha2 : a ≤ 1 := by nlinarith [sq_nonneg b]
  have hsin : Real.sin (Real.arccos a) = |b| := by
    rw [Real.sin_arccos, show 1 - a ^ 2 = b ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  rcases le_or_gt 0 b with hb | hb
  · refine ⟨Real.arccos a,
      ⟨Real.arccos_nonneg a, (Real.arccos_le_pi a).trans (by linarith [Real.pi_pos])⟩,
      Subtype.ext ?_⟩
    ext i; fin_cases i
    · simp [TauCeti.coe_greatCircle_apply, he₀, he₁, Real.cos_arccos ha1 ha2, a]
    · simp [TauCeti.coe_greatCircle_apply, he₀, he₁, hsin, abs_of_nonneg hb, b]
  · refine ⟨2 * Real.pi - Real.arccos a,
      ⟨by linarith [Real.arccos_le_pi a, Real.pi_pos], by linarith [Real.arccos_nonneg a]⟩,
      Subtype.ext ?_⟩
    ext i; fin_cases i
    · simp [TauCeti.coe_greatCircle_apply, he₀, he₁, Real.cos_two_pi_sub,
        Real.cos_arccos ha1 ha2, a]
    · simp [TauCeti.coe_greatCircle_apply, he₀, he₁, Real.sin_two_pi_sub, hsin, abs_of_neg hb, b]

private lemma isSphereEnergyMinimizer_neg_id_dirac {d : ℕ} (hd : 1 ≤ d) (x₀ : Sph d) :
    IsSphereEnergyMinimizer (fun t : ℝ ↦ -t) (Measure.dirac x₀) ∧
      ¬ IsSphereEnergyMinimizer (fun t : ℝ ↦ -t)
        (TauCeti.Probability.uniformSphereMeasure (Eucl d)) := by
  have : Nontrivial (Eucl d) := nontrivial_euclideanSpace_of_one_le hd
  set σ := TauCeti.Probability.uniformSphereMeasure (Eucl d)
  have hf_cont : ContinuousOn (fun t : ℝ ↦ -t) (Icc (-1 : ℝ) 1) := continuous_neg.continuousOn
  have hmin_dirac : IsSphereEnergyMinimizer (fun t : ℝ ↦ -t) (Measure.dirac x₀) :=
    isSphereEnergyMinimizer_iff.mpr ⟨inferInstance, fun ν hν ↦ by
      have : IsProbabilityMeasure ν := hν
      rw [sphereEnergy_dirac]
      exact le_sphereEnergy_of_forall_le hf_cont (fun _ ht ↦ neg_le_neg ht.2) ν⟩
  have hσ_energy : sphereEnergy (fun t : ℝ ↦ -t) σ = 0 := by
    rw [← spherePotential_uniformSphereMeasure_eq_sphereEnergy hf_cont x₀, spherePotential_def,
      integral_neg]
    have hcomm := (innerSL ℝ (x₀ : Eucl d)).integral_comp_comm
      (μ := σ) (continuous_subtype_val.integrable_of_hasCompactSupport (.of_compactSpace _))
    change -(∫ y : Sph d, innerSL ℝ (x₀ : Eucl d) (y : Eucl d) ∂σ) = 0
    rw [hcomm, TauCeti.Probability.integral_coe_uniformSphereMeasure, map_zero, neg_zero]
  refine ⟨hmin_dirac, fun hσ ↦ ?_⟩
  have hle := (isSphereEnergyMinimizer_iff.mp hσ).2 (Measure.dirac x₀) inferInstance
  rw [hσ_energy, sphereEnergy_dirac] at hle; norm_num at hle

end Helpers

/-! ### 1. Real-Analyticity of Spherical Potentials Along Great Circles -/

section GreatCircleAnalyticity

variable {d : ℕ}

/-- If `f` is real-analytic on `[-1, 1]` and `μ` is a finite Borel measure on the unit sphere,
then the restriction of `spherePotential f μ` to any great circle `TauCeti.greatCircle a b hab`
is real-analytic on `ℝ`. -/
theorem analyticOnNhd_spherePotential_greatCircle {f : ℝ → ℝ}
    (hf : AnalyticOnNhd ℝ f (Icc (-1 : ℝ) 1)) (μ : Measure (Sph d)) [IsFiniteMeasure μ]
    (a b : Sph d) (hab : ⟪(a : Eucl d), (b : Eucl d)⟫_ℝ = 0) :
    AnalyticOnNhd ℝ (fun θ : ℝ ↦ spherePotential f μ (TauCeti.greatCircle a b hab θ)) univ := by
  obtain ⟨W, Fc, hW_open, hW_Icc, hFc_an, hFc_eq⟩ := exists_complexification_Icc hf
  obtain ⟨δ, hδ_pos, hthick⟩ :=
    (isCompact_Icc.image Complex.continuous_ofReal).exists_thickening_subset_open hW_open
      (by rintro _ ⟨t, ht, rfl⟩; exact hW_Icc t ht)
  set ρ : ℝ := δ / 2; have hρ_pos : 0 < ρ := half_pos hδ_pos
  let K : Set ℂ := (fun p : ℝ × ℂ ↦ (p.1 : ℂ) + p.2) '' (Icc (-1 : ℝ) 1 ×ˢ closedBall (0 : ℂ) ρ)
  have hK_compact : IsCompact K :=
    (isCompact_Icc.prod (isCompact_closedBall (0 : ℂ) ρ)).image (by fun_prop)
  have hK_sub : K ⊆ W := by
    rintro _ ⟨⟨t, w⟩, ⟨ht, hw⟩, rfl⟩
    refine hthick (Metric.mem_thickening_iff.mpr ⟨(t : ℂ), ⟨t, ht, rfl⟩, ?_⟩)
    dsimp only; rw [dist_eq_norm, add_sub_cancel_left]
    exact (mem_closedBall_zero_iff.mp hw).trans_lt (half_lt_self hδ_pos)
  obtain ⟨M, hM⟩ := hK_compact.exists_bound_of_continuousOn
    (hFc_an.deriv.continuousOn.mono hK_sub)
  let h : ℂ → Sph d → ℂ := fun z y ↦
    Complex.cos z * (⟪(a : Eucl d), (y : Eucl d)⟫_ℝ : ℂ) +
      Complex.sin z * (⟪(b : Eucl d), (y : Eucl d)⟫_ℝ : ℂ)
  let h' : ℂ → Sph d → ℂ := fun z y ↦
    (-Complex.sin z) * (⟪(a : Eucl d), (y : Eucl d)⟫_ℝ : ℂ) +
      Complex.cos z * (⟪(b : Eucl d), (y : Eucl d)⟫_ℝ : ℂ)
  have hh_real (θ : ℝ) (y : Sph d) :
      h (θ : ℂ) y = (⟪(TauCeti.greatCircle a b hab θ : Eucl d), (y : Eucl d)⟫_ℝ : ℂ) := by
    simp only [h, TauCeti.coe_greatCircle_apply, inner_add_left, real_inner_smul_left,
      Complex.ofReal_cos, Complex.ofReal_sin, Complex.ofReal_add, Complex.ofReal_mul]
  have hlin_norm (c₁ c₂ : ℂ) (y : Sph d) :
      ‖c₁ * (⟪(a : Eucl d), (y : Eucl d)⟫_ℝ : ℂ) + c₂ * (⟪(b : Eucl d), (y : Eucl d)⟫_ℝ : ℂ)‖ ≤
        ‖c₁‖ + ‖c₂‖ := by
    have hbd (u : Sph d) : ‖(⟪(u : Eucl d), (y : Eucl d)⟫_ℝ : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.mpr (inner_mem_Icc_of_mem_sphere u y)
    calc _ ≤ ‖c₁ * (⟪(a : Eucl d), (y : Eucl d)⟫_ℝ : ℂ)‖ +
          ‖c₂ * (⟪(b : Eucl d), (y : Eucl d)⟫_ℝ : ℂ)‖ := norm_add_le _ _
      _ ≤ ‖c₁‖ * 1 + ‖c₂‖ * 1 := by
          rw [norm_mul, norm_mul]
          exact add_le_add (mul_le_mul_of_nonneg_left (hbd a) (norm_nonneg _))
            (mul_le_mul_of_nonneg_left (hbd b) (norm_nonneg _))
      _ = ‖c₁‖ + ‖c₂‖ := by ring
  have hlin_cont (c₁ c₂ : ℂ) : Continuous fun y : Sph d ↦
      c₁ * (⟪(a : Eucl d), (y : Eucl d)⟫_ℝ : ℂ) + c₂ * (⟪(b : Eucl d), (y : Eucl d)⟫_ℝ : ℂ) :=
    (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_const.inner continuous_subtype_val))).add
      (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.inner continuous_subtype_val)))
  let G : ℂ → ℂ := fun z ↦ ∫ y : Sph d, Fc (h z y) ∂μ
  have hG_real (θ : ℝ) : (G (θ : ℂ)).re = spherePotential f μ (TauCeti.greatCircle a b hab θ) := by
    have hpt : (fun y : Sph d ↦ Fc (h (θ : ℂ) y)) =
        fun y : Sph d ↦ (f ⟪(TauCeti.greatCircle a b hab θ : Eucl d), (y : Eucl d)⟫_ℝ : ℂ) := by
      ext y; rw [hh_real]
      exact hFc_eq _ (inner_mem_Icc_of_mem_sphere (TauCeti.greatCircle a b hab θ) y)
    dsimp only [G]; rw [hpt, integral_complex_ofReal, Complex.ofReal_re, spherePotential_def]
  intro θ₀ _
  have hG_an : AnalyticAt ℂ G (θ₀ : ℂ) := by
    have htrig_open : IsOpen {z : ℂ |
        ‖Complex.cos z - Complex.cos (θ₀ : ℂ)‖ + ‖Complex.sin z - Complex.sin (θ₀ : ℂ)‖ < ρ} :=
      isOpen_lt (((Complex.continuous_cos.sub continuous_const).norm).add
        ((Complex.continuous_sin.sub continuous_const).norm)) continuous_const
    obtain ⟨r, hr_pos, hr_sub⟩ :=
      Metric.isOpen_iff.mp htrig_open (θ₀ : ℂ) (by simpa using hρ_pos)
    obtain ⟨B, hB⟩ := (isCompact_closedBall (θ₀ : ℂ) r).exists_bound_of_continuousOn
      (Complex.continuous_sin.norm.add Complex.continuous_cos.norm).continuousOn
    have hmem_K {z : ℂ} (hz : z ∈ ball (θ₀ : ℂ) r) (y : Sph d) : h z y ∈ K := by
      refine ⟨(⟪(TauCeti.greatCircle a b hab θ₀ : Eucl d), (y : Eucl d)⟫_ℝ,
          h z y - h (θ₀ : ℂ) y), ⟨inner_mem_Icc_of_mem_sphere _ y, ?_⟩,
        by dsimp only; rw [← hh_real θ₀ y, add_sub_cancel]⟩
      rw [mem_closedBall_zero_iff, show h z y - h (θ₀ : ℂ) y =
        (Complex.cos z - Complex.cos (θ₀ : ℂ)) * (⟪(a : Eucl d), (y : Eucl d)⟫_ℝ : ℂ) +
          (Complex.sin z - Complex.sin (θ₀ : ℂ)) * (⟪(b : Eucl d), (y : Eucl d)⟫_ℝ : ℂ) by
            dsimp only [h]; ring]
      exact (hlin_norm _ _ y).trans (hr_sub hz).le
    have hdiffOn : DifferentiableOn ℂ G (ball (θ₀ : ℂ) r) := by
      intro z₀ hz₀
      have hF_cont (z : ℂ) (hz : z ∈ ball (θ₀ : ℂ) r) : Continuous fun y : Sph d ↦ Fc (h z y) :=
        hFc_an.continuousOn.comp_continuous (hlin_cont _ _) fun y ↦ hK_sub (hmem_K hz y)
      have hF'_cont : Continuous fun y : Sph d ↦ deriv Fc (h z₀ y) * h' z₀ y :=
        (hFc_an.deriv.continuousOn.comp_continuous (hlin_cont _ _)
          fun y ↦ hK_sub (hmem_K hz₀ y)).mul (hlin_cont _ _)
      have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
        (F := fun z y ↦ Fc (h z y)) (F' := fun z y ↦ deriv Fc (h z y) * h' z y)
        (bound := fun _ ↦ max M 0 * max B 0) (isOpen_ball.mem_nhds hz₀)
        (eventually_of_mem (isOpen_ball.mem_nhds hz₀) fun z hz ↦
          (hF_cont z hz).aestronglyMeasurable)
        ((hF_cont z₀ hz₀).integrable_of_hasCompactSupport (.of_compactSpace _))
        hF'_cont.aestronglyMeasurable
        (Eventually.of_forall fun y z hz ↦ by
          have hBz : ‖Complex.sin z‖ + ‖Complex.cos z‖ ≤ B := by
            have hle := hB z (ball_subset_closedBall hz)
            dsimp only [Pi.add_apply] at hle
            rwa [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
              at hle
          have h2 : ‖h' z y‖ ≤ max B 0 :=
            ((hlin_norm (-Complex.sin z) (Complex.cos z) y).trans_eq (by rw [norm_neg])).trans
              (hBz.trans (le_max_left B 0))
          rw [norm_mul]
          exact mul_le_mul ((hM _ (hmem_K hz y)).trans (le_max_left M 0)) h2 (norm_nonneg _)
            (le_max_right M 0))
        (integrable_const _)
        (Eventually.of_forall fun y z hz ↦
          ((hFc_an (h z y) (hK_sub (hmem_K hz y))).differentiableAt.hasDerivAt).comp z
            (((Complex.hasDerivAt_cos z).mul_const _).add ((Complex.hasDerivAt_sin z).mul_const _)))
      exact hderiv.2.differentiableAt.differentiableWithinAt
    exact hdiffOn.analyticAt (isOpen_ball.mem_nhds (mem_ball_self hr_pos))
  have hcomp : AnalyticAt ℝ (fun θ : ℝ ↦ G (θ : ℂ)) θ₀ :=
    (hG_an.restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt θ₀)
  have hre : AnalyticAt ℝ (fun θ : ℝ ↦ (G (θ : ℂ)).re) θ₀ :=
    AnalyticAt.comp (g := Complex.reCLM) (f := fun θ : ℝ ↦ G (θ : ℂ))
      (Complex.reCLM.analyticAt (G (θ₀ : ℂ))) hcomp
  exact hre.congr (Eventually.of_forall hG_real)

end GreatCircleAnalyticity

/-! ### 2. Global Constancy and Energy Equality with Uniform Surface Measure -/

section GlobalConstancy

variable {d : ℕ}

/-- For `2 ≤ d`, if `f` is real-analytic on `[-1, 1]` and the sphere potential of a finite measure
`μ` is constant on a nonempty open subset of `S^{d-1}`, then it is constant on all of `S^{d-1}`. -/
theorem spherePotential_const_of_constOn_open (hd : 2 ≤ d) {f : ℝ → ℝ}
    (hf : AnalyticOnNhd ℝ f (Icc (-1 : ℝ) 1)) {μ : Measure (Sph d)} [IsFiniteMeasure μ]
    {U : Set (Sph d)} (hU_open : IsOpen U) (hU_ne : U.Nonempty) {c : ℝ}
    (hconst : ∀ x ∈ U, spherePotential f μ x = c) (x : Sph d) :
    spherePotential f μ x = c := by
  obtain ⟨x₀, hx₀⟩ := hU_ne
  obtain ⟨b, hb, θ, hθ⟩ := exists_greatCircle_connecting hd x₀ x
  let γ : ℝ → Sph d := TauCeti.greatCircle x₀ b hb
  have hγ_cont : Continuous γ := continuous_induced_rng.mpr <| by
    have hc : Continuous fun φ : ℝ ↦ Real.cos φ • (x₀ : Eucl d) + Real.sin φ • (b : Eucl d) := by
      fun_prop
    simpa only [Function.comp_def, γ, TauCeti.coe_greatCircle_apply] using hc
  let g : ℝ → ℝ := fun φ ↦ spherePotential f μ (γ φ) - c
  have hg_an : AnalyticOnNhd ℝ g univ :=
    (analyticOnNhd_spherePotential_greatCircle hf μ x₀ b hb).sub analyticOnNhd_const
  have hfeq : g =ᶠ[𝓝 (0 : ℝ)] 0 := by
    filter_upwards [hγ_cont.continuousAt.preimage_mem_nhds
      (by simpa [γ, TauCeti.greatCircle_zero] using hU_open.mem_nhds hx₀)] with φ hφ
    change spherePotential f μ (γ φ) - c = 0; rw [hconst (γ φ) hφ, sub_self]
  have hzero := hg_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (mem_univ (0 : ℝ)) hfeq (mem_univ θ)
  change spherePotential f μ (TauCeti.greatCircle x₀ b hb θ) - c = 0 at hzero
  rw [hθ] at hzero; linarith

/-- On `S¹` (`d = 2`), if `f` is real-analytic on `[-1, 1]` and the sphere potential of a finite
measure `μ` is constant on an infinite subset `S ⊆ S¹`, then it is constant on all of `S¹`. -/
theorem spherePotential_const_of_infinite_constOn_dim_two {f : ℝ → ℝ}
    (hf : AnalyticOnNhd ℝ f (Icc (-1 : ℝ) 1)) {μ : Measure (Sph 2)} [IsFiniteMeasure μ]
    {S : Set (Sph 2)} (hS : S.Infinite) {c : ℝ}
    (hconst : ∀ x ∈ S, spherePotential f μ x = c) (x : Sph 2) :
    spherePotential f μ x = c := by
  let e₀ : Sph 2 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let e₁ : Sph 2 := ⟨EuclideanSpace.single 1 1, by simp⟩
  have he₀₁ : ⟪(e₀ : Eucl 2), (e₁ : Eucl 2)⟫_ℝ = 0 := by
    simp [e₀, e₁, EuclideanSpace.inner_single_right]
  let γ : ℝ → Sph 2 := TauCeti.greatCircle e₀ e₁ he₀₁
  let g : ℝ → ℝ := fun φ ↦ spherePotential f μ (γ φ) - c
  have hg_an : AnalyticOnNhd ℝ g univ :=
    (analyticOnNhd_spherePotential_greatCircle hf μ e₀ e₁ he₀₁).sub analyticOnNhd_const
  rcases hg_an.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with
      hzero | hcod
  · obtain ⟨θ, -, hθ⟩ := exists_angle_mem_Icc_greatCircle_dim_two e₀ e₁ rfl rfl he₀₁ x
    have hval := hzero (mem_univ θ)
    change spherePotential f μ (TauCeti.greatCircle e₀ e₁ he₀₁ θ) - c = 0 at hval
    rw [hθ] at hval; linarith
  · exfalso
    let Z : Set ℝ := {φ ∈ Icc (0 : ℝ) (2 * Real.pi) | g φ = 0}
    have hZ_closed : IsClosed Z := isClosed_Icc.inter
      (isClosed_eq (continuousOn_univ.mp hg_an.continuousOn) continuous_const)
    have : CompactSpace Z := isCompact_iff_compactSpace.mp
      (isCompact_Icc.of_isClosed_subset hZ_closed fun _ hφ ↦ hφ.1)
    have : DiscreteTopology Z := by
      rw [discreteTopology_subtype_iff]; rintro φ ⟨_, _⟩
      have hmem := (mem_codiscreteWithin.mp hcod) φ (mem_univ φ)
      rw [disjoint_principal_right] at hmem; rw [← disjoint_iff, disjoint_principal_right]
      filter_upwards [hmem] with ψ hψ hψZ using hψ ⟨mem_univ ψ, fun hne ↦ hne hψZ.2⟩
    have hZ_fin : Z.Finite := Set.finite_coe_iff.mp finite_of_compact_of_discrete
    have hS_sub : S ⊆ γ '' Z := fun y hy ↦ by
      obtain ⟨θ, hθI, hθy⟩ := exists_angle_mem_Icc_greatCircle_dim_two e₀ e₁ rfl rfl he₀₁ y
      exact ⟨θ, ⟨hθI, by
        change spherePotential f μ (TauCeti.greatCircle e₀ e₁ he₀₁ θ) - c = 0
        rw [hθy, hconst y hy, sub_self]⟩, hθy⟩
    exact hS ((hZ_fin.image γ).subset hS_sub)

/-- If a probability measure `μ` on the unit sphere has constant sphere potential with respect to a
continuous kernel `f`, then its energy equals the energy of the uniform surface measure. -/
theorem sphereEnergy_eq_uniformSphereMeasure_of_spherePotential_const {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) {μ : Measure (Sph d)} [IsProbabilityMeasure μ]
    {c : ℝ} (hconst : ∀ x : Sph d, spherePotential f μ x = c) :
    sphereEnergy f μ = sphereEnergy f (TauCeti.Probability.uniformSphereMeasure (Eucl d)) := by
  have : Nontrivial (Eucl d) := nontrivial_euclideanSpace_of_isProbabilityMeasure (μ := μ)
  set σ := TauCeti.Probability.uniformSphereMeasure (Eucl d)
  calc sphereEnergy f μ
      = ∫ x, spherePotential f μ x ∂μ := sphereEnergy_eq_integral_spherePotential f μ
    _ = ∫ _, c ∂μ := integral_congr_ae (Eventually.of_forall hconst)
    _ = c := by rw [integral_const, probReal_univ, one_smul]
    _ = ∫ _, c ∂σ := by rw [integral_const, probReal_univ, one_smul]
    _ = ∫ x, spherePotential f μ x ∂σ :=
        integral_congr_ae (Eventually.of_forall fun x ↦ (hconst x).symm)
    _ = ∫ y, spherePotential f σ y ∂μ := integral_spherePotential_comm hf μ σ
    _ = ∫ _, sphereEnergy f σ ∂μ :=
        integral_congr_ae (Eventually.of_forall fun y ↦
          spherePotential_uniformSphereMeasure_eq_sphereEnergy hf y)
    _ = sphereEnergy f σ := by rw [integral_const, probReal_univ, one_smul]

end GlobalConstancy

/-! ### 3. Theorem 5.1: Empty Interior and Two-Dimensional Discreteness -/

section Theorem51

variable {d : ℕ}

/-- For `2 ≤ d`, if `f` is real-analytic on `[-1, 1]` and the uniform surface measure is not a
minimizer of `I_f`, then the support of any minimizer `μ` of `I_f` has empty interior. -/
theorem interior_support_eq_empty_of_analytic (hd : 2 ≤ d) {f : ℝ → ℝ}
    (hf : AnalyticOnNhd ℝ f (Icc (-1 : ℝ) 1))
    (hσ : ¬ IsSphereEnergyMinimizer f (TauCeti.Probability.uniformSphereMeasure (Eucl d)))
    {μ : Measure (Sph d)} (hμ : IsSphereEnergyMinimizer f μ) :
    interior μ.support = ∅ := by
  obtain ⟨hμ_prob, hμ_min⟩ := isSphereEnergyMinimizer_iff.mp hμ
  have : Nontrivial (Eucl d) := nontrivial_euclideanSpace_of_one_le (by omega)
  by_contra hne
  have hconst_all : ∀ x : Sph d, spherePotential f μ x = sphereEnergy f μ :=
    spherePotential_const_of_constOn_open hd hf isOpen_interior
      (Set.nonempty_iff_ne_empty.mpr hne) fun x hx ↦
        spherePotential_eq_sphereEnergy_of_mem_support hf.continuousOn hμ (interior_subset hx)
  have heq :=
    sphereEnergy_eq_uniformSphereMeasure_of_spherePotential_const hf.continuousOn hconst_all
  exact hσ (isSphereEnergyMinimizer_iff.mpr ⟨inferInstance, fun ν hν ↦ heq ▸ hμ_min ν hν⟩)

/-- If `f` is real-analytic on `[-1, 1]` and not positive definite on `S^{d-1}` up to an additive
constant (`2 ≤ d`), then the support of any minimizer `μ` of `I_f` has empty interior. -/
theorem interior_support_eq_empty_of_analytic_of_not_posDefUpToConst (hd : 2 ≤ d) {f : ℝ → ℝ}
    (hf : AnalyticOnNhd ℝ f (Icc (-1 : ℝ) 1))
    (hnpd : ¬ IsSpherePosDefUpToConst (d := d) f)
    {μ : Measure (Sph d)} (hμ : IsSphereEnergyMinimizer f μ) :
    interior μ.support = ∅ :=
  interior_support_eq_empty_of_analytic hd hf
    (mt (isSpherePosDefUpToConst_iff_uniformSphereMeasure_minimizer (by omega) hf.continuousOn).mpr
      hnpd) hμ

/-- If `f` is real-analytic on `[-1, 1]` and the uniform measure on `S¹` (`d = 2`) is not a
minimizer of `I_f`, then any minimizer `μ` of `I_f` has finite and discrete support. -/
theorem finite_and_discreteTopology_support_of_analytic_dim_two {f : ℝ → ℝ}
    (hf : AnalyticOnNhd ℝ f (Icc (-1 : ℝ) 1))
    (hσ : ¬ IsSphereEnergyMinimizer f (TauCeti.Probability.uniformSphereMeasure (Eucl 2)))
    {μ : Measure (Sph 2)} (hμ : IsSphereEnergyMinimizer f μ) :
    μ.support.Finite ∧ DiscreteTopology μ.support := by
  obtain ⟨hμ_prob, hμ_min⟩ := isSphereEnergyMinimizer_iff.mp hμ
  have : Nontrivial (Eucl 2) := nontrivial_euclideanSpace_of_one_le (by omega)
  have hfin : μ.support.Finite := by
    by_contra hinf
    have hconst_all : ∀ x : Sph 2, spherePotential f μ x = sphereEnergy f μ :=
      spherePotential_const_of_infinite_constOn_dim_two hf hinf fun x hx ↦
        spherePotential_eq_sphereEnergy_of_mem_support hf.continuousOn hμ hx
    have heq :=
      sphereEnergy_eq_uniformSphereMeasure_of_spherePotential_const hf.continuousOn hconst_all
    exact hσ (isSphereEnergyMinimizer_iff.mpr ⟨inferInstance, fun ν hν ↦ heq ▸ hμ_min ν hν⟩)
  exact ⟨hfin, @Finite.instDiscreteTopology _ _ _ hfin.to_subtype⟩

/-- If `f` is real-analytic on `[-1, 1]` and not positive definite on `S¹` (`d = 2`) up to an
additive constant, then any minimizer `μ` of `I_f` has finite and discrete support. -/
theorem finite_and_discreteTopology_support_of_analytic_dim_two_of_not_posDef
    {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f (Icc (-1 : ℝ) 1))
    (hnpd : ¬ IsSpherePosDefUpToConst (d := 2) f)
    {μ : Measure (Sph 2)} (hμ : IsSphereEnergyMinimizer f μ) :
    μ.support.Finite ∧ DiscreteTopology μ.support :=
  finite_and_discreteTopology_support_of_analytic_dim_two hf
    (mt (isSpherePosDefUpToConst_iff_uniformSphereMeasure_minimizer (by omega) hf.continuousOn).mpr
      hnpd) hμ

/-- For `2 ≤ d`, if `f` is real-analytic on `[-1, 1]` and the uniform surface measure is not a
minimizer of `I_f`, then every minimizer `μ` of `I_f` satisfies `interior μ.support = ∅`; moreover,
when `d = 2`, `μ.support` is finite and discrete. -/
theorem analytic_minimizer_support_empty_interior_and_dim_two_discrete (hd : 2 ≤ d) {f : ℝ → ℝ}
    (hf : AnalyticOnNhd ℝ f (Icc (-1 : ℝ) 1))
    (hσ : ¬ IsSphereEnergyMinimizer f (TauCeti.Probability.uniformSphereMeasure (Eucl d)))
    {μ : Measure (Sph d)} (hμ : IsSphereEnergyMinimizer f μ) :
    interior μ.support = ∅ ∧ (d = 2 → μ.support.Finite ∧ DiscreteTopology μ.support) :=
  ⟨interior_support_eq_empty_of_analytic hd hf hσ hμ,
    fun hd2 ↦ by subst hd2; exact finite_and_discreteTopology_support_of_analytic_dim_two hf hσ hμ⟩

end Theorem51

/-! ### 4. Flat-Top Spherical-Cap Counterexample and Sharpness Witnesses -/

section CounterexamplesAndSharpness

variable {d : ℕ}

/-- Flat-top spherical-cap construction: for `2 ≤ d`, `γ ∈ (0, 1)`, any continuous kernel `f`
constant on `[1 - γ, 1]` and strictly larger than `f 1` on `[-1, 1 - γ)`, and any `z ∈ S^{d-1}`,
the normalized uniform measure on `C = openSphericalCap z (1 - γ / 4)` minimizes `I_f` and contains
`C` in the interior of its support, whereas the uniform surface measure does not minimize `I_f`. -/
theorem isSphereEnergyMinimizer_normalizedCap_flatTop (hd : 2 ≤ d)
    {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hflat : ∀ t ∈ Icc (1 - γ) 1, f t = f 1)
    (hstrict : ∀ t ∈ Ico (-1 : ℝ) (1 - γ), f 1 < f t) (z : Sph d) :
    let σ := TauCeti.Probability.uniformSphereMeasure (Eucl d)
    let C := Metric.openSphericalCap (z : Eucl d) (1 - γ / 4)
    let ν := (σ C)⁻¹ • σ.restrict C
    IsSphereEnergyMinimizer f ν ∧ ¬ IsSphereEnergyMinimizer f σ ∧
      C ⊆ interior ν.support ∧ (interior ν.support).Nonempty := by
  have : Nontrivial (Eucl d) := nontrivial_euclideanSpace_of_one_le (by omega)
  dsimp only
  set σ := TauCeti.Probability.uniformSphereMeasure (Eucl d)
  set C := Metric.openSphericalCap (z : Eucl d) (1 - γ / 4)
  set ν := (σ C)⁻¹ • σ.restrict C
  have hC_open : IsOpen C := Metric.isOpen_openSphericalCap (z : Eucl d) (1 - γ / 4)
  have hz_mem : z ∈ C := by
    rw [Metric.mem_openSphericalCap, inner_self_of_mem_sphere]; linarith [hγ.1]
  have hσC_pos : 0 < σ C := (Measure.mem_support_iff_forall z).mp
    (by rw [TauCeti.Probability.support_uniformSphereMeasure]; trivial) C (hC_open.mem_nhds hz_mem)
  have hσC_ne_top : σ C ≠ ⊤ := measure_ne_top σ C
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    simp only [ν, _root_.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel hσC_pos.ne' hσC_ne_top⟩
  have hf_ge (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : f 1 ≤ f t := by
    by_cases h : 1 - γ ≤ t
    · exact (hflat t ⟨h, ht.2⟩).ge
    · exact (hstrict t ⟨ht.1, lt_of_not_ge h⟩).le
  have hcap_inner {x y : Sph d} (hx : x ∈ C) (hy : y ∈ C) :
      ⟪(x : Eucl d), (y : Eucl d)⟫_ℝ ∈ Icc (1 - γ) 1 := by
    refine ⟨?_, (inner_mem_Icc_of_mem_sphere x y).2⟩
    have hdist (u : Sph d) (hu : u ∈ C) : dist u z < √(γ / 2) := by
      rw [← sq_lt_sq₀ dist_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by linarith [hγ.1]),
        Metric.dist_sq_unitSphere_eq]
      linarith [Metric.mem_openSphericalCap.mp hu]
    have hxy : dist x y < 2 * √(γ / 2) := by
      calc dist x y ≤ dist x z + dist y z := by rw [dist_comm y z]; exact dist_triangle x z y
        _ < √(γ / 2) + √(γ / 2) := add_lt_add (hdist x hx) (hdist y hy)
        _ = 2 * √(γ / 2) := by ring
    have hxy_sq : dist x y ^ 2 < 2 * γ := by
      have hsq := sq_lt_sq' (by linarith [dist_nonneg (x := x) (y := y), Real.sqrt_nonneg (γ / 2)])
        hxy
      rw [mul_pow, Real.sq_sqrt (by linarith [hγ.1])] at hsq; linarith
    rw [Metric.dist_sq_unitSphere_eq] at hxy_sq; linarith
  have hν_const {g : Sph d → ℝ} (hg : ∀ x ∈ C, g x = f 1) : ∫ x, g x ∂ν = f 1 := by
    have hpos : 0 < σ.real C := ENNReal.toReal_pos hσC_pos.ne' hσC_ne_top
    simp only [ν, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv]
    rw [setIntegral_congr_fun hC_open.measurableSet hg, setIntegral_const, smul_eq_mul, ← mul_assoc,
      show (σ C).toReal⁻¹ * σ.real C = 1 from inv_mul_cancel₀ hpos.ne', one_mul]
  have hν_energy : sphereEnergy f ν = f 1 := by
    rw [sphereEnergy_def]
    exact hν_const fun x hx ↦ hν_const fun y hy ↦ hflat _ (hcap_inner hx hy)
  have hν_min : IsSphereEnergyMinimizer f ν :=
    isSphereEnergyMinimizer_iff.mpr ⟨hν_prob, fun ρ hρ ↦ by
      have : IsProbabilityMeasure ρ := hρ
      rw [hν_energy]; exact le_sphereEnergy_of_forall_le hf hf_ge ρ⟩
  have hσ_not_min : ¬ IsSphereEnergyMinimizer f σ := by
    intro hσ_min
    set δ : ℝ := (f (-1) - f 1) / 2
    have hδ : 0 < δ := half_pos (sub_pos.mpr (hstrict (-1) ⟨le_rfl, by linarith [hγ.2]⟩))
    let V : Set (Sph d) := {y : Sph d | f 1 + δ < f ⟪(z : Eucl d), (y : Eucl d)⟫_ℝ}
    have hV_open : IsOpen V := isOpen_lt continuous_const (continuous_kernel_right hf z)
    have hnegz_mem : -z ∈ V := by
      change f 1 + δ < f ⟪(z : Eucl d), (-(z : Eucl d))⟫_ℝ
      rw [inner_neg_right, inner_self_of_mem_sphere]; dsimp only [δ] at hδ ⊢; linarith
    have hσV_pos : 0 < σ.real V := ENNReal.toReal_pos
      ((Measure.mem_support_iff_forall (-z)).mp
        (by rw [TauCeti.Probability.support_uniformSphereMeasure]; trivial) V
        (hV_open.mem_nhds hnegz_mem)).ne' (measure_ne_top σ V)
    let g : Sph d → ℝ := fun y ↦ f ⟪(z : Eucl d), (y : Eucl d)⟫_ℝ - f 1
    have hg_int : Integrable g σ := (integrable_kernel_right hf σ z).sub (integrable_const _)
    have hset_le : ∫ y in V, g y ∂σ ≤ ∫ y, g y ∂σ :=
      setIntegral_le_integral hg_int (Eventually.of_forall fun y ↦
        sub_nonneg.mpr (hf_ge _ (inner_mem_Icc_of_mem_sphere z y)))
    have hδ_le : δ * σ.real V ≤ ∫ y in V, g y ∂σ := by
      rw [← show ∫ _ in V, δ ∂σ = δ * σ.real V by rw [setIntegral_const, smul_eq_mul, mul_comm]]
      refine setIntegral_mono_on (integrableOn_const (measure_ne_top σ V)) hg_int.integrableOn
        hV_open.measurableSet fun y hy ↦ ?_
      change δ ≤ f ⟪(z : Eucl d), (y : Eucl d)⟫_ℝ - f 1
      change f 1 + δ < f ⟪(z : Eucl d), (y : Eucl d)⟫_ℝ at hy; linarith
    have hint_eq : ∫ y, g y ∂σ = sphereEnergy f σ - f 1 := by
      dsimp only [g]
      rw [integral_sub (integrable_kernel_right hf σ z) (integrable_const _), integral_const,
        probReal_univ, one_smul, ← spherePotential_def,
        spherePotential_uniformSphereMeasure_eq_sphereEnergy hf z]
    have hle := (isSphereEnergyMinimizer_iff.mp hσ_min).2 (Measure.dirac z) inferInstance
    rw [sphereEnergy_dirac] at hle; linarith [mul_pos hδ hσV_pos]
  have hC_sub_supp : C ⊆ ν.support := fun x hx ↦
    (Measure.mem_support_iff_forall x).mpr fun U hU ↦ by
      have hσUC_pos : 0 < σ (U ∩ C) := (Measure.mem_support_iff_forall x).mp
        (by rw [TauCeti.Probability.support_uniformSphereMeasure]; trivial) (U ∩ C)
        (inter_mem hU (hC_open.mem_nhds hx))
      simp only [ν, _root_.smul_apply, smul_eq_mul, Measure.restrict_apply' hC_open.measurableSet]
      exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr hσC_ne_top) hσUC_pos.ne'
  have hC_sub_int : C ⊆ interior ν.support := interior_maximal hC_sub_supp hC_open
  exact ⟨hν_min, hσ_not_min, hC_sub_int, ⟨z, hC_sub_int hz_mem⟩⟩

/-- Existential formulation of the flat-top spherical-cap counterexample: without real-analyticity,
a continuous kernel not minimized by `σ` can admit a minimizer whose support has nonempty interior
containing any prescribed point `z`. -/
theorem exists_minimizer_nonempty_interior_flatTopCap (hd : 2 ≤ d)
    {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hflat : ∀ t ∈ Icc (1 - γ) 1, f t = f 1)
    (hstrict : ∀ t ∈ Ico (-1 : ℝ) (1 - γ), f 1 < f t) (z : Sph d) :
    ∃ ν : Measure (Sph d),
      IsSphereEnergyMinimizer f ν ∧
      ¬ IsSphereEnergyMinimizer f (TauCeti.Probability.uniformSphereMeasure (Eucl d)) ∧
      z ∈ interior ν.support ∧
      (interior ν.support).Nonempty := by
  have h := isSphereEnergyMinimizer_normalizedCap_flatTop hd hγ hf hflat hstrict z
  refine ⟨_, h.1, h.2.1, h.2.2.1 ?_, h.2.2.2⟩
  rw [Metric.mem_openSphericalCap, inner_self_of_mem_sphere]; linarith [hγ.1]

/-- A concrete non-analytic continuous kernel on `[-1, 1]` that vanishes identically on
`[1 - γ, 1]` and is strictly positive on `[-1, 1 - γ)`. -/
def flatTopCapKernel (γ t : ℝ) : ℝ := max 0 ((1 - γ) - t)

/-- Definitional formula for `Papers.arxiv_1908_10354.flatTopCapKernel`. -/
theorem flatTopCapKernel_def (γ : ℝ) :
    flatTopCapKernel γ = fun t ↦ max 0 ((1 - γ) - t) := by rfl

@[simp, grind =]
theorem flatTopCapKernel_apply (γ t : ℝ) :
    flatTopCapKernel γ t = max 0 ((1 - γ) - t) := by rfl

/-- Concrete inhabited counterexample on `S²` (`d = 3`) with `γ = 1 / 2`: the continuous kernel
`flatTopCapKernel (1 / 2)` is not minimized by `σ`, yet admits a minimizer whose support has
nonempty interior. -/
theorem exists_minimizer_nonempty_interior_flatTopCapKernel_dim_three :
    ContinuousOn (flatTopCapKernel (1 / 2)) (Icc (-1 : ℝ) 1) ∧
    ¬ IsSphereEnergyMinimizer (flatTopCapKernel (1 / 2))
        (TauCeti.Probability.uniformSphereMeasure (Eucl 3)) ∧
    ∃ ν : Measure (Sph 3),
      IsSphereEnergyMinimizer (flatTopCapKernel (1 / 2)) ν ∧ (interior ν.support).Nonempty := by
  have hf : ContinuousOn (flatTopCapKernel (1 / 2)) (Icc (-1 : ℝ) 1) :=
    (continuous_const.max (continuous_const.sub continuous_id)).continuousOn
  have h1 : flatTopCapKernel (1 / 2) 1 = 0 := by norm_num [flatTopCapKernel_apply]
  have hflat : ∀ t ∈ Icc (1 - (1 / 2 : ℝ)) 1,
      flatTopCapKernel (1 / 2) t = flatTopCapKernel (1 / 2) 1 := fun t ht ↦ by
    rw [h1, flatTopCapKernel_apply, max_eq_left (by linarith [ht.1])]
  have hstrict : ∀ t ∈ Ico (-1 : ℝ) (1 - (1 / 2 : ℝ)),
      flatTopCapKernel (1 / 2) 1 < flatTopCapKernel (1 / 2) t := fun t ht ↦ by
    rw [h1, flatTopCapKernel_apply]; exact lt_max_of_lt_right (by linarith [ht.2])
  obtain ⟨ν, hmin, hσ, -, hint⟩ := exists_minimizer_nonempty_interior_flatTopCap
    (d := 3) (by omega) (by norm_num) hf hflat hstrict ⟨EuclideanSpace.single 0 1, by simp⟩
  exact ⟨hf, hσ, ν, hmin, hint⟩

/-- Dimension sharpness witness (`d = 1`): on `S⁰ = {-1, 1}`, the real-analytic kernel
`f(t) = -t` is not minimized by the uniform surface measure, yet `Measure.dirac e₀` is a
minimizer whose support has nonempty interior because `S⁰` is discrete. -/
theorem exists_analytic_minimizer_nonempty_interior_dim_one :
    ∃ (f : ℝ → ℝ) (μ : Measure (Sph 1)),
      AnalyticOnNhd ℝ f (Icc (-1 : ℝ) 1) ∧
      ¬ IsSphereEnergyMinimizer f (TauCeti.Probability.uniformSphereMeasure (Eucl 1)) ∧
      IsSphereEnergyMinimizer f μ ∧
      (interior μ.support).Nonempty := by
  let e₀ : Sph 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hmin := isSphereEnergyMinimizer_neg_id_dirac (d := 1) le_rfl e₀
  refine ⟨fun t ↦ -t, Measure.dirac e₀, fun t _ ↦ analyticAt_id.neg, hmin.2, hmin.1, e₀, ?_⟩
  have hcap_eq : Metric.openSphericalCap (e₀ : Eucl 1) 0 = {e₀} := by
    ext x; simp only [Metric.mem_openSphericalCap, mem_singleton_iff]
    have hnorm : (x : Eucl 1) 0 = 1 ∨ (x : Eucl 1) 0 = -1 := by
      have h := mem_sphere_zero_iff_norm.mp x.property
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one] at h; simpa [Real.norm_eq_abs] using h
    rw [show ⟪(x : Eucl 1), (e₀ : Eucl 1)⟫_ℝ = (x : Eucl 1) 0 by
      simp [e₀, EuclideanSpace.inner_single_right]]
    refine ⟨fun hpos ↦ Subtype.ext <| by
      ext i; fin_cases i; rcases hnorm with h | h <;> [simp [e₀, h]; linarith],
      by rintro rfl; simp [e₀]⟩
  have hopen_sing : IsOpen ({e₀} : Set (Sph 1)) :=
    hcap_eq ▸ Metric.isOpen_openSphericalCap (e₀ : Eucl 1) 0
  have he₀_supp : ({e₀} : Set (Sph 1)) ⊆ (Measure.dirac e₀).support := by
    intro x hx; rw [mem_singleton_iff.mp hx]
    exact (Measure.mem_support_iff_forall e₀).mpr fun U hU ↦
      lt_of_lt_of_le (by simp) (measure_mono (singleton_subset_iff.mpr (mem_of_mem_nhds hU)))
  exact interior_maximal he₀_supp hopen_sing (mem_singleton e₀)

/-- Intended-domain joint non-vacuity witness on `S¹` (`d = 2`): the real-analytic kernel
`f(t) = -t` is not minimized by `σ`, and `Measure.dirac e₀` is a minimizer. -/
theorem exists_analytic_minimizer_nonvacuous_dim_two :
    ∃ (f : ℝ → ℝ) (μ : Measure (Sph 2)),
      AnalyticOnNhd ℝ f (Icc (-1 : ℝ) 1) ∧
      ¬ IsSphereEnergyMinimizer f (TauCeti.Probability.uniformSphereMeasure (Eucl 2)) ∧
      IsSphereEnergyMinimizer f μ := by
  let e₀ : Sph 2 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hmin := isSphereEnergyMinimizer_neg_id_dirac (d := 2) (by omega) e₀
  exact ⟨fun t ↦ -t, Measure.dirac e₀, fun t _ ↦ analyticAt_id.neg, hmin.2, hmin.1⟩

end CounterexamplesAndSharpness

end Papers.arxiv_1908_10354

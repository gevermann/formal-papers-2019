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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import PaperLib.Analysis.PositiveDefinite.AnalyticClosure
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Sphere Potential Energy, Empirical Measures, Minimizers, and Positive Definiteness

Core definitions and basic identities for potential energy minimization on the unit sphere
`Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1` equipped with the normalized uniform surface
measure `TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))`.

## Main declarations

- **Potentials, energies, discrete configurations, and kernels**:
  `Papers.arxiv_1908_10354.spherePotential`,
  `Papers.arxiv_1908_10354.continuous_spherePotential`,
  `Papers.arxiv_1908_10354.spherePotential_uniformSphereMeasure_eq_sphereEnergy`,
  `Papers.arxiv_1908_10354.sphereEnergy`,
  `Papers.arxiv_1908_10354.sphereEnergy_convex_comb`,
  `Papers.arxiv_1908_10354.sphereEnergy_add_const`,
  `Papers.arxiv_1908_10354.sphereDiscreteEnergy`,
  `Papers.arxiv_1908_10354.sphereEmpiricalMeasure`,
  `Papers.arxiv_1908_10354.isProbabilityMeasure_sphereEmpiricalMeasure`,
  `Papers.arxiv_1908_10354.sphereEnergy_sphereEmpiricalMeasure`,
  `Papers.arxiv_1908_10354.pFrameKernel`,
  `Papers.arxiv_1908_10354.continuous_pFrameKernel`,
  `Papers.arxiv_1908_10354.continuousOn_pFrameKernel`.
- **Minimizers, positive definiteness, and the $p$-frame conjecture**:
  `Papers.arxiv_1908_10354.IsSphereEnergyMinimizer`,
  `Papers.arxiv_1908_10354.IsSphereEnergyLocalMinimizer`,
  `Papers.arxiv_1908_10354.IsSphereEnergyMinimizer.isLocalMinimizer`,
  `Papers.arxiv_1908_10354.IsSpherePosDefOn`,
  `Papers.arxiv_1908_10354.isSpherePosDefOn_iff_posSemidef_complex`,
  `Papers.arxiv_1908_10354.isSpherePosDefOn_iff_posSemidef_real`,
  `Papers.arxiv_1908_10354.isSpherePosDefOn_iff_real_quadForm`,
  `Papers.arxiv_1908_10354.IsSpherePosDefUpToConst`,
  `Papers.arxiv_1908_10354.PFrameDiscretenessConjecture`.

## Source correspondence

Coverage of `arXiv:1908.10354v1`:
- Eq. `(1.1)`: `Papers.arxiv_1908_10354.sphereDiscreteEnergy`.
- Eq. `(1.2)`: `Papers.arxiv_1908_10354.sphereEnergy`.
- Eq. `(1.3)`: `Papers.arxiv_1908_10354.sphereEmpiricalMeasure`,
  `Papers.arxiv_1908_10354.isProbabilityMeasure_sphereEmpiricalMeasure`,
  `Papers.arxiv_1908_10354.sphereEnergy_sphereEmpiricalMeasure`.
- Eq. `(1.4)`: `Papers.arxiv_1908_10354.pFrameKernel`.
- Conjecture 1.1: `Papers.arxiv_1908_10354.PFrameDiscretenessConjecture`.
- Definition 2.1: `Papers.arxiv_1908_10354.IsSpherePosDefOn`,
  `Papers.arxiv_1908_10354.isSpherePosDefOn_iff_posSemidef_complex`,
  `Papers.arxiv_1908_10354.isSpherePosDefOn_iff_posSemidef_real`,
  `Papers.arxiv_1908_10354.isSpherePosDefOn_iff_real_quadForm`.
- Eq. `(4.1)`: `Papers.arxiv_1908_10354.spherePotential`.

## Formalization notes

None.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace ComplexOrder BigOperators Matrix

namespace Papers.arxiv_1908_10354

local notation:max "Eucl" d:max => EuclideanSpace ℝ (Fin d)
local notation:max "Sph" d:max => Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1

/-! ### Private geometric and measure-theoretic helpers -/

section Helpers

private lemma inner_mem_Icc_of_mem_sphere {d : ℕ} (x y : Sph d) :
    ⟪(x : Eucl d), (y : Eucl d)⟫_ℝ ∈ Icc (-1 : ℝ) 1 :=
  abs_le.mp <| (abs_real_inner_le_norm _ _).trans_eq <| by
    rw [mem_sphere_zero_iff_norm.mp x.property, mem_sphere_zero_iff_norm.mp y.property, mul_one]

private lemma inner_self_of_mem_sphere {d : ℕ} (x : Sph d) :
    ⟪(x : Eucl d), (x : Eucl d)⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp x.property, one_pow]

private lemma nontrivial_euclideanSpace_of_sphere {d : ℕ} (x : Sph d) : Nontrivial (Eucl d) :=
  ⟨⟨(x : Eucl d), 0, ne_zero_of_mem_sphere one_ne_zero x⟩⟩

private lemma continuous_kernel_uncurry {d : ℕ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) :
    Continuous fun p : Sph d × Sph d ↦ f ⟪(p.1 : Eucl d), (p.2 : Eucl d)⟫_ℝ :=
  hf.comp_continuous ((continuous_subtype_val.comp continuous_fst).inner
    (continuous_subtype_val.comp continuous_snd)) fun p ↦ inner_mem_Icc_of_mem_sphere p.1 p.2

private lemma continuous_kernel_right {d : ℕ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (x : Sph d) : Continuous fun y : Sph d ↦ f ⟪(x : Eucl d), (y : Eucl d)⟫_ℝ :=
  (continuous_kernel_uncurry hf).comp (continuous_const.prodMk continuous_id)

private lemma integrable_kernel_right {d : ℕ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (μ : Measure (Sph d)) [IsFiniteMeasure μ] (x : Sph d) :
    Integrable (fun y : Sph d ↦ f ⟪(x : Eucl d), (y : Eucl d)⟫_ℝ) μ :=
  (continuous_kernel_right hf x).integrable_of_hasCompactSupport (.of_compactSpace _)

private lemma integrable_kernel_prod {d : ℕ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (μ ν : Measure (Sph d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Integrable (fun p : Sph d × Sph d ↦ f ⟪(p.1 : Eucl d), (p.2 : Eucl d)⟫_ℝ) (μ.prod ν) :=
  (continuous_kernel_uncurry hf).integrable_of_hasCompactSupport (.of_compactSpace _)

private lemma isFiniteMeasure_ofReal_smul {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (c : ℝ) : IsFiniteMeasure (ENNReal.ofReal c • μ) := by
  refine ⟨?_⟩; rw [_root_.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ univ)

private lemma isProbabilityMeasure_convex_comb {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    IsProbabilityMeasure (ENNReal.ofReal (1 - τ) • μ + ENNReal.ofReal τ • ν) := by
  refine ⟨?_⟩; simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hτ1) hτ0]; simp

private lemma integral_finsetSum_smul_dirac {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {N : ℕ} (w : Fin N → ℝ≥0∞) (hw : ∀ i, w i ≠ ⊤)
    (x : Fin N → α) (g : α → ℝ) :
    ∫ y, g y ∂(∑ i : Fin N, w i • Measure.dirac (x i)) = ∑ i : Fin N, (w i).toReal * g (x i) := by
  rw [integral_finsetSum_measure fun i _ ↦ (integrable_dirac (by simp)).smul_measure (hw i)]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [integral_smul_measure, integral_dirac, smul_eq_mul]

end Helpers

/-! ### 1. Sphere Potentials, Energies, Empirical Measures, and Kernels -/

section PotentialAndEnergy

variable {d : ℕ}

/-- The potential `F_μ(x) = ∫ y, f ⟪x, y⟫ ∂μ` generated by a measure `μ` on the unit sphere
`Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1` with respect to a kernel `f : ℝ → ℝ`. -/
noncomputable def spherePotential (f : ℝ → ℝ) (μ : Measure (Sph d)) (x : Sph d) : ℝ :=
  ∫ y, f ⟪(x : Eucl d), (y : Eucl d)⟫_ℝ ∂μ

/-- Definitional formula for `Papers.arxiv_1908_10354.spherePotential`. -/
theorem spherePotential_def (f : ℝ → ℝ) (μ : Measure (Sph d)) (x : Sph d) :
    spherePotential f μ x = ∫ y, f ⟪(x : Eucl d), (y : Eucl d)⟫_ℝ ∂μ := by rfl

@[simp, grind =]
theorem spherePotential_zero (f : ℝ → ℝ) (x : Sph d) : spherePotential f 0 x = 0 := by
  simp [spherePotential_def]

@[simp, grind =]
theorem spherePotential_dirac (f : ℝ → ℝ) (y x : Sph d) :
    spherePotential f (Measure.dirac y) x = f ⟪(x : Eucl d), (y : Eucl d)⟫_ℝ := by
  rw [spherePotential_def, integral_dirac]

@[simp, grind =]
theorem spherePotential_smul_measure (f : ℝ → ℝ) (c : ℝ≥0∞) (μ : Measure (Sph d)) (x : Sph d) :
    spherePotential f (c • μ) x = c.toReal * spherePotential f μ x := by
  rw [spherePotential_def, spherePotential_def, integral_smul_measure, smul_eq_mul]

/-- The sphere potential of a finite measure with respect to a kernel continuous on `[-1, 1]`
is continuous on the sphere. -/
theorem continuous_spherePotential {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (μ : Measure (Sph d)) [IsFiniteMeasure μ] : Continuous (spherePotential f μ) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine continuous_of_dominated (bound := fun _ ↦ C)
    (fun x ↦ (continuous_kernel_right hf x).aestronglyMeasurable)
    (fun x ↦ Eventually.of_forall fun y ↦ hC _ (inner_mem_Icc_of_mem_sphere x y))
    (integrable_const C)
    (Eventually.of_forall fun y ↦
      (continuous_kernel_uncurry hf).comp (continuous_id.prodMk continuous_const))

/-- For finite measures `μ, ν` and a kernel continuous on `[-1, 1]`, the sphere potential is
additive in the measure. -/
theorem spherePotential_add_measure {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (μ ν : Measure (Sph d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (x : Sph d) :
    spherePotential f (μ + ν) x = spherePotential f μ x + spherePotential f ν x := by
  rw [spherePotential_def, spherePotential_def, spherePotential_def]
  exact integral_add_measure (integrable_kernel_right hf μ x) (integrable_kernel_right hf ν x)

/-- Adding a constant `c` to a kernel shifts the sphere potential of a probability measure
by `c`. -/
theorem spherePotential_add_const {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (μ : Measure (Sph d)) [IsProbabilityMeasure μ] (c : ℝ) (x : Sph d) :
    spherePotential (fun t ↦ f t + c) μ x = spherePotential f μ x + c := by
  rw [spherePotential_def, spherePotential_def,
    integral_add (integrable_kernel_right hf μ x) (integrable_const c), integral_const,
    probReal_univ, one_smul]

/-- For finite measures `μ, ν` and a kernel continuous on `[-1, 1]`, integrating the potential
of `μ` against `ν` equals integrating the potential of `ν` against `μ`. -/
theorem integral_spherePotential_comm {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (μ ν : Measure (Sph d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ∫ x, spherePotential f μ x ∂ν = ∫ y, spherePotential f ν y ∂μ := by
  simp_rw [spherePotential_def]
  rw [integral_integral_swap (integrable_kernel_prod hf ν μ)]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; rw [real_inner_comm])

/-- The energy integral `I_f(μ) = ∫ x, ∫ y, f ⟪x, y⟫ ∂μ ∂μ` of a measure `μ` on the unit sphere
`Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1` with respect to a kernel `f : ℝ → ℝ`. -/
noncomputable def sphereEnergy (f : ℝ → ℝ) (μ : Measure (Sph d)) : ℝ :=
  ∫ x, ∫ y, f ⟪(x : Eucl d), (y : Eucl d)⟫_ℝ ∂μ ∂μ

/-- Definitional formula for `Papers.arxiv_1908_10354.sphereEnergy`. -/
theorem sphereEnergy_def (f : ℝ → ℝ) (μ : Measure (Sph d)) :
    sphereEnergy f μ = ∫ x, ∫ y, f ⟪(x : Eucl d), (y : Eucl d)⟫_ℝ ∂μ ∂μ := by rfl

/-- The sphere energy equals the integral of the sphere potential against the measure. -/
theorem sphereEnergy_eq_integral_spherePotential (f : ℝ → ℝ) (μ : Measure (Sph d)) :
    sphereEnergy f μ = ∫ x, spherePotential f μ x ∂μ := by rfl

@[simp, grind =]
theorem sphereEnergy_zero (f : ℝ → ℝ) : sphereEnergy (d := d) f 0 = 0 := by
  simp [sphereEnergy_def]

@[simp, grind =]
theorem sphereEnergy_dirac (f : ℝ → ℝ) (x : Sph d) : sphereEnergy f (Measure.dirac x) = f 1 := by
  rw [sphereEnergy_def, integral_dirac, integral_dirac, inner_self_of_mem_sphere]

@[simp, grind =]
theorem sphereEnergy_smul_measure (f : ℝ → ℝ) (c : ℝ≥0∞) (μ : Measure (Sph d)) :
    sphereEnergy f (c • μ) = c.toReal ^ 2 * sphereEnergy f μ := by
  rw [sphereEnergy_eq_integral_spherePotential, sphereEnergy_eq_integral_spherePotential]
  simp_rw [spherePotential_smul_measure]
  rw [integral_smul_measure, integral_const_mul, smul_eq_mul]; ring

/-- The sphere energy of a sum of two finite measures expands quadratically via the cross
potential integral. -/
theorem sphereEnergy_add_measure {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (μ ν : Measure (Sph d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    sphereEnergy f (μ + ν) =
      sphereEnergy f μ + 2 * ∫ x, spherePotential f ν x ∂μ + sphereEnergy f ν := by
  have hint (ρ₁ ρ₂ : Measure (Sph d)) [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂] :
      Integrable (spherePotential f ρ₁) ρ₂ :=
    (continuous_spherePotential hf ρ₁).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [sphereEnergy_eq_integral_spherePotential,
    integral_add_measure (hint (μ + ν) μ) (hint (μ + ν) ν)]
  simp_rw [spherePotential_add_measure hf μ ν]
  rw [integral_add (hint μ μ) (hint ν μ), integral_add (hint μ ν) (hint ν ν),
    integral_spherePotential_comm hf μ ν,
    ← sphereEnergy_eq_integral_spherePotential, ← sphereEnergy_eq_integral_spherePotential]; ring

/-- Quadratic expansion of `sphereEnergy` for a nonnegative linear combination `a μ + b ν` of
finite measures. -/
theorem sphereEnergy_convex_comb {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (μ ν : Measure (Sph d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    sphereEnergy f (ENNReal.ofReal a • μ + ENNReal.ofReal b • ν) =
      a ^ 2 * sphereEnergy f μ + 2 * a * b * ∫ x, spherePotential f ν x ∂μ +
        b ^ 2 * sphereEnergy f ν := by
  have : IsFiniteMeasure (ENNReal.ofReal a • μ) := isFiniteMeasure_ofReal_smul μ a
  have : IsFiniteMeasure (ENNReal.ofReal b • ν) := isFiniteMeasure_ofReal_smul ν b
  rw [sphereEnergy_add_measure hf, sphereEnergy_smul_measure, sphereEnergy_smul_measure]
  simp_rw [spherePotential_smul_measure]
  rw [integral_smul_measure, integral_const_mul, smul_eq_mul,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]; ring

/-- Adding a constant `c` to a kernel continuous on `[-1, 1]` shifts the sphere energy of any
probability measure by `c`. -/
theorem sphereEnergy_add_const {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (μ : Measure (Sph d)) [IsProbabilityMeasure μ] (c : ℝ) :
    sphereEnergy (fun t ↦ f t + c) μ = sphereEnergy f μ + c := by
  rw [sphereEnergy_eq_integral_spherePotential]; simp_rw [spherePotential_add_const hf μ c]
  rw [integral_add ((continuous_spherePotential hf μ).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) (integrable_const c),
    integral_const, probReal_univ, one_smul, ← sphereEnergy_eq_integral_spherePotential]

/-- By orthogonal invariance (via Householder reflections), the potential of the uniform surface
measure is constant on the sphere and equals its energy integral. -/
theorem spherePotential_uniformSphereMeasure_eq_sphereEnergy {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) (x : Sph d) :
    spherePotential f (TauCeti.Probability.uniformSphereMeasure (Eucl d)) x =
      sphereEnergy f (TauCeti.Probability.uniformSphereMeasure (Eucl d)) := by
  have : Nontrivial (Eucl d) := nontrivial_euclideanSpace_of_sphere x
  set σ := TauCeti.Probability.uniformSphereMeasure (Eucl d)
  have hconst (z : Sph d) : spherePotential f σ z = spherePotential f σ x := by
    let T : Eucl d ≃ₗᵢ[ℝ] Eucl d := (ℝ ∙ ((x : Eucl d) - (z : Eucl d)))ᗮ.reflection
    let g : Sph d → Sph d := Subtype.map T fun v hv ↦ by simpa using hv
    have hg : Measurable g := T.continuous.measurable.subtype_map fun v hv ↦ by simpa using hv
    have hTx : T (x : Eucl d) = (z : Eucl d) := Submodule.reflection_sub (by
      rw [mem_sphere_zero_iff_norm.mp x.property, mem_sphere_zero_iff_norm.mp z.property])
    have hmap := integral_map (μ := σ) hg.aemeasurable
      (continuous_kernel_right hf z).aestronglyMeasurable
    rw [T.map_uniformSphereMeasure] at hmap
    rw [spherePotential_def, spherePotential_def, hmap]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_); dsimp only
    rw [show ⟪(z : Eucl d), (g y : Eucl d)⟫_ℝ = ⟪(x : Eucl d), (y : Eucl d)⟫_ℝ by
      rw [← hTx]; exact T.inner_map_map _ _]
  rw [sphereEnergy_eq_integral_spherePotential]; simp_rw [hconst]
  rw [integral_const, probReal_univ, one_smul]

/-- The discrete $N$-point energy `E_f(x) = N⁻² ∑ i, ∑ j, f ⟪x i, x j⟫` of a configuration
`x : Fin N → S^{d-1}` with respect to a kernel `f : ℝ → ℝ`. -/
noncomputable def sphereDiscreteEnergy {N : ℕ} (f : ℝ → ℝ) (x : Fin N → Sph d) : ℝ :=
  ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, f ⟪(x i : Eucl d), (x j : Eucl d)⟫_ℝ

/-- Definitional formula for `Papers.arxiv_1908_10354.sphereDiscreteEnergy`. -/
theorem sphereDiscreteEnergy_def {N : ℕ} (f : ℝ → ℝ) (x : Fin N → Sph d) :
    sphereDiscreteEnergy f x =
      ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, f ⟪(x i : Eucl d), (x j : Eucl d)⟫_ℝ := by rfl

/-- The empirical measure `μ_x = N⁻¹ ∑ i, δ_{x_i}` associated to an $N$-point configuration
`x : Fin N → S^{d-1}`. -/
noncomputable def sphereEmpiricalMeasure {N : ℕ} (x : Fin N → Sph d) : Measure (Sph d) :=
  ENNReal.ofReal ((N : ℝ)⁻¹) • ∑ i : Fin N, Measure.dirac (x i)

/-- Definitional formula for `Papers.arxiv_1908_10354.sphereEmpiricalMeasure`. -/
theorem sphereEmpiricalMeasure_def {N : ℕ} (x : Fin N → Sph d) :
    sphereEmpiricalMeasure x =
      ENNReal.ofReal ((N : ℝ)⁻¹) • ∑ i : Fin N, Measure.dirac (x i) := by rfl

/-- For `0 < N`, the empirical measure of an $N$-point spherical configuration is a probability
measure. -/
theorem isProbabilityMeasure_sphereEmpiricalMeasure {N : ℕ} (hN : 0 < N) (x : Fin N → Sph d) :
    IsProbabilityMeasure (sphereEmpiricalMeasure x) := by
  refine ⟨?_⟩
  rw [sphereEmpiricalMeasure_def, _root_.smul_apply, smul_eq_mul, _root_.sum_apply]
  simp only [measure_univ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one]
  have hNreal : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hNreal,
    ENNReal.ofReal_one]

/-- The continuous sphere energy of the empirical measure `sphereEmpiricalMeasure x` equals the
discrete energy `sphereDiscreteEnergy f x` (for all `N : ℕ` and arbitrary `f : ℝ → ℝ`). -/
theorem sphereEnergy_sphereEmpiricalMeasure {N : ℕ} (f : ℝ → ℝ) (x : Fin N → Sph d) :
    sphereEnergy f (sphereEmpiricalMeasure x) = sphereDiscreteEnergy f x := by
  rw [sphereEmpiricalMeasure_def, sphereEnergy_smul_measure,
    ENNReal.toReal_ofReal (by positivity), inv_pow, sphereDiscreteEnergy_def]
  congr 1; rw [sphereEnergy_def]
  have hsum : (∑ i : Fin N, Measure.dirac (x i)) =
      ∑ i : Fin N, (1 : ℝ≥0∞) • Measure.dirac (x i) := by simp
  rw [hsum, integral_finsetSum_smul_dirac (fun _ ↦ 1) (fun _ ↦ ENNReal.one_ne_top)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ENNReal.toReal_one, one_mul,
    integral_finsetSum_smul_dirac (fun _ ↦ 1) (fun _ ↦ ENNReal.one_ne_top)]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [ENNReal.toReal_one, one_mul]

/-- The $p$-frame kernel `f(t) = |t| ^ p`. -/
noncomputable def pFrameKernel (p : ℝ) (t : ℝ) : ℝ := |t| ^ p

/-- Function-level definitional identity for `Papers.arxiv_1908_10354.pFrameKernel`. -/
theorem pFrameKernel_def (p : ℝ) : pFrameKernel p = fun t ↦ |t| ^ p := by rfl

@[simp, grind =]
theorem pFrameKernel_apply (p t : ℝ) : pFrameKernel p t = |t| ^ p := by rfl

theorem pFrameKernel_neg (p t : ℝ) : pFrameKernel p (-t) = pFrameKernel p t := by
  simp [pFrameKernel_apply, abs_neg]

theorem pFrameKernel_nonneg (p t : ℝ) : 0 ≤ pFrameKernel p t := by
  rw [pFrameKernel_apply]; exact Real.rpow_nonneg (abs_nonneg t) p

theorem pFrameKernel_one (p : ℝ) : pFrameKernel p 1 = 1 := by simp [pFrameKernel_apply]

theorem pFrameKernel_zero_of_pos {p : ℝ} (hp : 0 < p) : pFrameKernel p 0 = 0 := by
  rw [pFrameKernel_apply, abs_zero, Real.zero_rpow hp.ne']

/-- For `0 ≤ p`, the $p$-frame kernel `t ↦ |t| ^ p` is continuous on `ℝ`. -/
theorem continuous_pFrameKernel {p : ℝ} (hp : 0 ≤ p) : Continuous (pFrameKernel p) := by
  rw [pFrameKernel_def]; exact continuous_abs.rpow_const fun _ ↦ Or.inr hp

/-- For `0 ≤ p`, the $p$-frame kernel `t ↦ |t| ^ p` is continuous on `[-1, 1]`. -/
theorem continuousOn_pFrameKernel {p : ℝ} (hp : 0 ≤ p) :
    ContinuousOn (pFrameKernel p) (Icc (-1 : ℝ) 1) :=
  (continuous_pFrameKernel hp).continuousOn

end PotentialAndEnergy

/-! ### 2. Minimizers, Positive Definiteness, and the $p$-Frame Conjecture -/

section MinimizerAndPosDefDefs

variable {d : ℕ}

/-- A Borel measure `μ` on the unit sphere is a global minimizer of the energy `I_f` if it is a
probability measure and achieves the minimum of `sphereEnergy f` over all Borel probability
measures on the sphere. -/
def IsSphereEnergyMinimizer (f : ℝ → ℝ) (μ : Measure (Sph d)) : Prop :=
  IsProbabilityMeasure μ ∧
    ∀ ν : Measure (Sph d), IsProbabilityMeasure ν → sphereEnergy f μ ≤ sphereEnergy f ν

theorem isSphereEnergyMinimizer_def (f : ℝ → ℝ) (μ : Measure (Sph d)) :
    IsSphereEnergyMinimizer f μ =
      (IsProbabilityMeasure μ ∧
        ∀ ν : Measure (Sph d), IsProbabilityMeasure ν → sphereEnergy f μ ≤ sphereEnergy f ν) := by
  rfl

@[simp, grind =]
theorem isSphereEnergyMinimizer_iff {f : ℝ → ℝ} {μ : Measure (Sph d)} :
    IsSphereEnergyMinimizer f μ ↔
      IsProbabilityMeasure μ ∧
        ∀ ν : Measure (Sph d), IsProbabilityMeasure ν → sphereEnergy f μ ≤ sphereEnergy f ν := by
  rfl

/-- Adding a constant to a kernel continuous on `[-1, 1]` preserves global energy minimizers. -/
theorem isSphereEnergyMinimizer_add_const_iff {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (c : ℝ) {μ : Measure (Sph d)} :
    IsSphereEnergyMinimizer (fun t ↦ f t + c) μ ↔ IsSphereEnergyMinimizer f μ := by
  constructor <;> rintro ⟨hμ, hmin⟩ <;> refine ⟨hμ, fun ν hν ↦ ?_⟩
  · have h := hmin ν hν
    rw [sphereEnergy_add_const hf μ c, sphereEnergy_add_const hf ν c] at h; linarith
  · rw [sphereEnergy_add_const hf μ c, sphereEnergy_add_const hf ν c]; linarith [hmin ν hν]

/-- A probability measure `ξ` on the unit sphere is a local minimizer of `I_f` if for every
probability measure `μ`, the energy along the convex segment `(1 - τ) ξ + τ μ` is at least
`sphereEnergy f ξ` for all sufficiently small `τ > 0`. -/
def IsSphereEnergyLocalMinimizer (f : ℝ → ℝ) (ξ : Measure (Sph d)) : Prop :=
  IsProbabilityMeasure ξ ∧
    ∀ μ : Measure (Sph d), IsProbabilityMeasure μ →
      ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ < τ₀ → τ ≤ 1 →
        sphereEnergy f ξ ≤ sphereEnergy f (ENNReal.ofReal (1 - τ) • ξ + ENNReal.ofReal τ • μ)

theorem isSphereEnergyLocalMinimizer_def (f : ℝ → ℝ) (ξ : Measure (Sph d)) :
    IsSphereEnergyLocalMinimizer f ξ =
      (IsProbabilityMeasure ξ ∧
        ∀ μ : Measure (Sph d), IsProbabilityMeasure μ →
          ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ < τ₀ → τ ≤ 1 →
            sphereEnergy f ξ ≤
              sphereEnergy f (ENNReal.ofReal (1 - τ) • ξ + ENNReal.ofReal τ • μ)) := by rfl

@[simp, grind =]
theorem isSphereEnergyLocalMinimizer_iff {f : ℝ → ℝ} {ξ : Measure (Sph d)} :
    IsSphereEnergyLocalMinimizer f ξ ↔
      IsProbabilityMeasure ξ ∧
        ∀ μ : Measure (Sph d), IsProbabilityMeasure μ →
          ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ < τ₀ → τ ≤ 1 →
            sphereEnergy f ξ ≤
              sphereEnergy f (ENNReal.ofReal (1 - τ) • ξ + ENNReal.ofReal τ • μ) := by rfl

/-- Every global minimizer of `I_f` is a local minimizer of `I_f`. -/
theorem IsSphereEnergyMinimizer.isLocalMinimizer {f : ℝ → ℝ} {ξ : Measure (Sph d)}
    (hξ : IsSphereEnergyMinimizer f ξ) : IsSphereEnergyLocalMinimizer f ξ := by
  refine ⟨hξ.1, fun μ hμ ↦ ⟨1, zero_lt_one, fun τ hτ0 _ hτ1 ↦ ?_⟩⟩
  have : IsProbabilityMeasure ξ := hξ.1; have : IsProbabilityMeasure μ := hμ
  exact hξ.2 _ (isProbabilityMeasure_convex_comb hτ0.le hτ1)

/-- Adding a constant to a kernel continuous on `[-1, 1]` preserves local energy minimizers. -/
theorem isSphereEnergyLocalMinimizer_add_const_iff {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) (c : ℝ) {ξ : Measure (Sph d)} :
    IsSphereEnergyLocalMinimizer (fun t ↦ f t + c) ξ ↔ IsSphereEnergyLocalMinimizer f ξ := by
  have hshift (f₁ : ℝ → ℝ) (hf₁ : ContinuousOn f₁ (Icc (-1 : ℝ) 1)) (c₁ : ℝ)
      (h : IsSphereEnergyLocalMinimizer f₁ ξ) :
      IsSphereEnergyLocalMinimizer (fun t ↦ f₁ t + c₁) ξ := by
    refine ⟨h.1, fun μ hμ ↦ ?_⟩
    obtain ⟨τ₀, hτ₀, hle⟩ := h.2 μ hμ
    refine ⟨τ₀, hτ₀, fun τ hτ0 hτlt hτ1 ↦ ?_⟩
    have : IsProbabilityMeasure ξ := h.1; have : IsProbabilityMeasure μ := hμ
    have : IsProbabilityMeasure (ENNReal.ofReal (1 - τ) • ξ + ENNReal.ofReal τ • μ) :=
      isProbabilityMeasure_convex_comb hτ0.le hτ1
    rw [sphereEnergy_add_const hf₁ ξ c₁, sphereEnergy_add_const hf₁ _ c₁]
    linarith [hle τ hτ0 hτlt hτ1]
  refine ⟨fun h ↦ ?_, hshift f hf c⟩
  have h' := hshift (fun t ↦ f t + c) (hf.add continuousOn_const) (-c) h
  simpa [add_assoc] using h'

/-- A real kernel `f : ℝ → ℝ` is positive definite on a subset `K` of the unit sphere if for every
finite collection of points `x : Fin N → S^{d-1}` in `K` and every complex coefficient vector
`c : Fin N → ℂ`, `0 ≤ ∑ i, ∑ j, c i * starRingEnd ℂ (c j) * f ⟪x i, x j⟫`. -/
def IsSpherePosDefOn (K : Set (Sph d)) (f : ℝ → ℝ) : Prop :=
  ∀ (N : ℕ) (x : Fin N → Sph d), (∀ i, x i ∈ K) → ∀ c : Fin N → ℂ,
    0 ≤ ∑ i : Fin N, ∑ j : Fin N,
      c i * starRingEnd ℂ (c j) * (f ⟪(x i : Eucl d), (x j : Eucl d)⟫_ℝ : ℂ)

theorem isSpherePosDefOn_def (K : Set (Sph d)) (f : ℝ → ℝ) :
    IsSpherePosDefOn K f =
      (∀ (N : ℕ) (x : Fin N → Sph d), (∀ i, x i ∈ K) → ∀ c : Fin N → ℂ,
        0 ≤ ∑ i : Fin N, ∑ j : Fin N,
          c i * starRingEnd ℂ (c j) * (f ⟪(x i : Eucl d), (x j : Eucl d)⟫_ℝ : ℂ)) := by rfl

@[simp, grind =]
theorem isSpherePosDefOn_iff {K : Set (Sph d)} {f : ℝ → ℝ} :
    IsSpherePosDefOn K f ↔
      ∀ (N : ℕ) (x : Fin N → Sph d), (∀ i, x i ∈ K) → ∀ c : Fin N → ℂ,
        0 ≤ ∑ i : Fin N, ∑ j : Fin N,
          c i * starRingEnd ℂ (c j) * (f ⟪(x i : Eucl d), (x j : Eucl d)⟫_ℝ : ℂ) := by rfl

/-- Positive definiteness on a set `K` is inherited by every subset `K' ⊆ K`. -/
theorem IsSpherePosDefOn.mono {K K' : Set (Sph d)} {f : ℝ → ℝ}
    (hf : IsSpherePosDefOn K f) (hsub : K' ⊆ K) : IsSpherePosDefOn K' f :=
  fun N x hx c ↦ hf N x (fun i ↦ hsub (hx i)) c

/-- `IsSpherePosDefOn K f` holds if and only if every finite evaluation matrix
`[f ⟪x i, x j⟫]` over `ℂ` is positive semidefinite. -/
theorem isSpherePosDefOn_iff_posSemidef_complex {K : Set (Sph d)} {f : ℝ → ℝ} :
    IsSpherePosDefOn K f ↔
      ∀ (N : ℕ) (x : Fin N → Sph d), (∀ i, x i ∈ K) →
        (Matrix.of fun i j : Fin N ↦ (f ⟪(x i : Eucl d), (x j : Eucl d)⟫_ℝ : ℂ)).PosSemidef := by
  have hsum_eq {N : ℕ} (x : Fin N → Sph d) (c : Fin N → ℂ) :
      star c ⬝ᵥ ((Matrix.of fun i j : Fin N ↦ (f ⟪(x i : Eucl d), (x j : Eucl d)⟫_ℝ : ℂ)) *ᵥ c) =
        ∑ i : Fin N, ∑ j : Fin N,
          c i * starRingEnd ℂ (c j) * (f ⟪(x i : Eucl d), (x j : Eucl d)⟫_ℝ : ℂ) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, RCLike.star_def,
      Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [real_inner_comm]; ring
  constructor
  · intro h N x hx
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun c ↦ ?_
    · ext i j; simp [Matrix.conjTranspose_apply, real_inner_comm]
    · rw [hsum_eq x c]; exact h N x hx c
  · intro h N x hx c; rw [← hsum_eq x c]; exact (h N x hx).dotProduct_mulVec_nonneg c

/-- `IsSpherePosDefOn K f` holds if and only if every finite evaluation matrix
`[f ⟪x i, x j⟫]` over `ℝ` is positive semidefinite. -/
theorem isSpherePosDefOn_iff_posSemidef_real {K : Set (Sph d)} {f : ℝ → ℝ} :
    IsSpherePosDefOn K f ↔
      ∀ (N : ℕ) (x : Fin N → Sph d), (∀ i, x i ∈ K) →
        (Matrix.of fun i j : Fin N ↦ f ⟪(x i : Eucl d), (x j : Eucl d)⟫_ℝ).PosSemidef := by
  rw [isSpherePosDefOn_iff_posSemidef_complex]
  refine forall_congr' fun N ↦ forall_congr' fun x ↦ imp_congr_right fun _ ↦ ?_
  change Matrix.PosSemidef (fun i j : Fin N ↦ (f ⟪(x i : Eucl d), (x j : Eucl d)⟫_ℝ : ℂ)) ↔
    Matrix.PosSemidef (fun i j : Fin N ↦ f ⟪(x i : Eucl d), (x j : Eucl d)⟫_ℝ)
  exact Matrix.posSemidef_ofReal_iff

/-- `IsSpherePosDefOn K f` holds if and only if the real quadratic form
`∑ i, ∑ j, c i * c j * f ⟪x i, x j⟫` is nonnegative for all finite configurations in `K` and
real weight vectors `c`. -/
theorem isSpherePosDefOn_iff_real_quadForm {K : Set (Sph d)} {f : ℝ → ℝ} :
    IsSpherePosDefOn K f ↔
      ∀ (N : ℕ) (x : Fin N → Sph d), (∀ i, x i ∈ K) → ∀ c : Fin N → ℝ,
        0 ≤ ∑ i : Fin N, ∑ j : Fin N, c i * c j * f ⟪(x i : Eucl d), (x j : Eucl d)⟫_ℝ := by
  rw [isSpherePosDefOn_iff_posSemidef_real]
  refine forall_congr' fun N ↦ forall_congr' fun x ↦ imp_congr_right fun _ ↦ ?_
  have hquad (c : Fin N → ℝ) :
      star c ⬝ᵥ ((Matrix.of fun i j : Fin N ↦ f ⟪(x i : Eucl d), (x j : Eucl d)⟫_ℝ) *ᵥ c) =
        ∑ i : Fin N, ∑ j : Fin N, c i * c j * f ⟪(x i : Eucl d), (x j : Eucl d)⟫_ℝ := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, RCLike.star_def,
      conj_trivial, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  constructor
  · intro hpsd c; rw [← hquad c]; exact hpsd.dotProduct_mulVec_nonneg c
  · intro hq
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun c ↦ ?_
    · ext i j; simp [Matrix.conjTranspose_apply, real_inner_comm]
    · rw [hquad c]; exact hq c

/-- A kernel `f : ℝ → ℝ` is positive definite on the sphere up to an additive constant if there
exists `c : ℝ` such that `t ↦ f t + c` is positive definite on the entire unit sphere. -/
def IsSpherePosDefUpToConst (f : ℝ → ℝ) : Prop :=
  ∃ c : ℝ, IsSpherePosDefOn (univ : Set (Sph d)) (fun t ↦ f t + c)

theorem isSpherePosDefUpToConst_def (f : ℝ → ℝ) :
    IsSpherePosDefUpToConst (d := d) f =
      (∃ c : ℝ, IsSpherePosDefOn (univ : Set (Sph d)) (fun t ↦ f t + c)) := by rfl

@[simp, grind =]
theorem isSpherePosDefUpToConst_iff {f : ℝ → ℝ} :
    IsSpherePosDefUpToConst (d := d) f ↔
      ∃ c : ℝ, IsSpherePosDefOn (univ : Set (Sph d)) (fun t ↦ f t + c) := by rfl

/-- The $p$-frame discreteness conjecture: for any positive non-even-integer exponent `p`, every
minimizer of the $p$-frame energy on the unit sphere in `ℝ^d` has finite support. -/
def PFrameDiscretenessConjecture (d : ℕ) (p : ℝ) : Prop :=
  0 < p → (∀ k : ℕ, p ≠ 2 * (k : ℝ)) →
    ∀ μ : Measure (Sph d), IsSphereEnergyMinimizer (pFrameKernel p) μ → μ.support.Finite

theorem pFrameDiscretenessConjecture_def (d : ℕ) (p : ℝ) :
    PFrameDiscretenessConjecture d p =
      (0 < p → (∀ k : ℕ, p ≠ 2 * (k : ℝ)) →
        ∀ μ : Measure (Sph d), IsSphereEnergyMinimizer (pFrameKernel p) μ → μ.support.Finite) := by
  rfl

@[simp, grind =]
theorem pFrameDiscretenessConjecture_iff {d : ℕ} {p : ℝ} :
    PFrameDiscretenessConjecture d p ↔
      (0 < p → (∀ k : ℕ, p ≠ 2 * (k : ℝ)) →
        ∀ μ : Measure (Sph d), IsSphereEnergyMinimizer (pFrameKernel p) μ → μ.support.Finite) := by
  rfl

end MinimizerAndPosDefDefs

end Papers.arxiv_1908_10354

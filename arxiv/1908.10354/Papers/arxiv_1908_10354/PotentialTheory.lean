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

public import Papers.arxiv_1908_10354.Defs

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Potential Theory of Spherical Energy Minimizers

Weak continuity of the spherical energy functional, existence of global minimizers, equilibrium
constancy of the potential on the support of any minimizer, and positive semidefiniteness of a
kernel on the support of a nonnegative-energy minimizer.

## Main declarations

- **Weak continuity and existence**:
  `Papers.arxiv_1908_10354.continuous_sphereEnergy_probabilityMeasure`,
  `Papers.arxiv_1908_10354.exists_isSphereEnergyMinimizer`.
- **Equilibrium potential theory**:
  `Papers.arxiv_1908_10354.sphereEnergy_le_spherePotential_of_minimizer`,
  `Papers.arxiv_1908_10354.spherePotential_eq_sphereEnergy_of_mem_support`,
  `Papers.arxiv_1908_10354.sInf_spherePotential_eq_sphereEnergy_of_minimizer`.
- **Positive semidefiniteness on the support**:
  `Papers.arxiv_1908_10354.isSpherePosDefOn_support_of_minimizer`.

## Source correspondence

Coverage of `arXiv:1908.10354v1`:
- Lemma 4.1:
  `Papers.arxiv_1908_10354.sphereEnergy_le_spherePotential_of_minimizer`,
  `Papers.arxiv_1908_10354.spherePotential_eq_sphereEnergy_of_mem_support`,
  `Papers.arxiv_1908_10354.sInf_spherePotential_eq_sphereEnergy_of_minimizer`.
- Lemma 2.4:
  `Papers.arxiv_1908_10354.isSpherePosDefOn_support_of_minimizer`.

## Formalization notes

None.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace BigOperators

namespace Papers.arxiv_1908_10354

local notation:max "Eucl" d:max => EuclideanSpace ℝ (Fin d)
local notation:max "Sph" d:max => Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1

/-! ### Private helpers -/

section Helpers

private lemma inner_mem_Icc_of_mem_sphere {d : ℕ} (x y : Sph d) :
    ⟪(x : Eucl d), (y : Eucl d)⟫_ℝ ∈ Icc (-1 : ℝ) 1 :=
  abs_le.mp <| (abs_real_inner_le_norm _ _).trans_eq <| by
    rw [mem_sphere_zero_iff_norm.mp x.property, mem_sphere_zero_iff_norm.mp y.property, mul_one]

private lemma nonempty_sphere_of_one_le {d : ℕ} (hd : 1 ≤ d) : Nonempty (Sph d) :=
  ⟨⟨EuclideanSpace.single ⟨0, hd⟩ 1, by rw [mem_sphere_zero_iff_norm]; simp⟩⟩

private lemma continuous_kernel_uncurry {d : ℕ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) :
    Continuous fun p : Sph d × Sph d ↦ f ⟪(p.1 : Eucl d), (p.2 : Eucl d)⟫_ℝ :=
  hf.comp_continuous ((continuous_subtype_val.comp continuous_fst).inner
    (continuous_subtype_val.comp continuous_snd)) fun p ↦ inner_mem_Icc_of_mem_sphere p.1 p.2

private lemma integrable_kernel_prod {d : ℕ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (μ ν : Measure (Sph d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Integrable (fun p : Sph d × Sph d ↦ f ⟪(p.1 : Eucl d), (p.2 : Eucl d)⟫_ℝ) (μ.prod ν) :=
  (continuous_kernel_uncurry hf).integrable_of_hasCompactSupport (.of_compactSpace _)

private lemma isProbabilityMeasure_convex_comb {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    IsProbabilityMeasure (ENNReal.ofReal (1 - τ) • μ + ENNReal.ofReal τ • ν) := by
  refine ⟨?_⟩; simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hτ1) hτ0]; simp

private lemma abs_setIntegral_sub_const_le {d : ℕ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) (ρ₁ ρ₂ : Measure (Sph d))
    [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂] {A B : Set (Sph d)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (u v : Sph d) {η : ℝ}
    (hbound : ∀ p ∈ A ×ˢ B,
      |f ⟪(p.1 : Eucl d), (p.2 : Eucl d)⟫_ℝ - f ⟪(u : Eucl d), (v : Eucl d)⟫_ℝ| ≤ η) :
    |(∫ p in A ×ˢ B, f ⟪(p.1 : Eucl d), (p.2 : Eucl d)⟫_ℝ ∂(ρ₁.prod ρ₂)) -
      ρ₁.real A * ρ₂.real B * f ⟪(u : Eucl d), (v : Eucl d)⟫_ℝ| ≤ ρ₁.real A * ρ₂.real B * η := by
  have hprod : (ρ₁.prod ρ₂).real (A ×ˢ B) = ρ₁.real A * ρ₂.real B := by
    simp [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]
  rw [← hprod, show (ρ₁.prod ρ₂).real (A ×ˢ B) * f ⟪(u : Eucl d), (v : Eucl d)⟫_ℝ =
      ∫ _ in A ×ˢ B, f ⟪(u : Eucl d), (v : Eucl d)⟫_ℝ ∂(ρ₁.prod ρ₂) by
        rw [setIntegral_const, smul_eq_mul],
    ← integral_sub (integrable_kernel_prod hf ρ₁ ρ₂).integrableOn
      (integrableOn_const (measure_ne_top _ _)), ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans <| (setIntegral_mono_on
    ((integrable_kernel_prod hf ρ₁ ρ₂).integrableOn.sub
      (integrableOn_const (measure_ne_top _ _))).norm
    (integrableOn_const (measure_ne_top _ _)) (hA.prod hB)
    fun p hp ↦ by rw [Real.norm_eq_abs]; exact hbound p hp).trans_eq ?_
  rw [setIntegral_const, smul_eq_mul]

end Helpers

/-! ### 1. Weak Continuity and Existence of Global Minimizers -/

section ContinuityAndExistence

variable {d : ℕ}

/-- For a kernel `f` continuous on `[-1, 1]`, the energy functional `μ ↦ sphereEnergy f μ` is
continuous on `ProbabilityMeasure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)` with respect
to the weak topology. -/
theorem continuous_sphereEnergy_probabilityMeasure {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) :
    Continuous fun μ : ProbabilityMeasure (Sph d) ↦ sphereEnergy f (μ : Measure (Sph d)) := by
  let K : C(Sph d × Sph d, ℝ) :=
    ⟨fun p ↦ f ⟪(p.1 : Eucl d), (p.2 : Eucl d)⟫_ℝ, continuous_kernel_uncurry hf⟩
  have hprod : Continuous fun μ : ProbabilityMeasure (Sph d) ↦ μ.prod μ :=
    ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_id)
  have hint : Continuous fun ρ : ProbabilityMeasure (Sph d × Sph d) ↦ ∫ p, K p ∂ρ :=
    ProbabilityMeasure.continuous_integral_continuousMap K
  refine (hint.comp hprod).congr fun μ ↦ ?_
  change ∫ p, f ⟪(p.1 : Eucl d), (p.2 : Eucl d)⟫_ℝ
      ∂((μ : Measure (Sph d)).prod (μ : Measure (Sph d))) = sphereEnergy f (μ : Measure (Sph d))
  rw [integral_prod _ (integrable_kernel_prod hf (μ : Measure (Sph d)) (μ : Measure (Sph d))),
    sphereEnergy_def]

/-- For `1 ≤ d` and a kernel `f` continuous on `[-1, 1]`, there exists a Borel probability
measure on the unit sphere in `ℝ^d` minimizing `Papers.arxiv_1908_10354.sphereEnergy f`. -/
theorem exists_isSphereEnergyMinimizer (hd : 1 ≤ d) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) :
    ∃ μ : Measure (Sph d), IsSphereEnergyMinimizer f μ := by
  obtain ⟨x₀⟩ := nonempty_sphere_of_one_le hd
  have hne : (univ : Set (ProbabilityMeasure (Sph d))).Nonempty :=
    ⟨⟨Measure.dirac x₀, inferInstance⟩, mem_univ _⟩
  obtain ⟨μ, -, hmin⟩ := isCompact_univ.exists_isMinOn hne
    (continuous_sphereEnergy_probabilityMeasure hf).continuousOn
  exact ⟨(μ : Measure (Sph d)),
    isSphereEnergyMinimizer_iff.mpr ⟨μ.prop, fun ν hν ↦ hmin (mem_univ ⟨ν, hν⟩)⟩⟩

end ContinuityAndExistence

/-! ### 2. Potential Theory of Minimizers and Positive Semidefiniteness on Support -/

section PotentialTheory

variable {d : ℕ}

/-- For a kernel `f` continuous on `[-1, 1]` and a global minimizer `μ` of `I_f`, the potential
`F_μ(x)` is bounded below everywhere on the sphere by the minimal energy `I_f(μ)`. -/
theorem sphereEnergy_le_spherePotential_of_minimizer {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) {μ : Measure (Sph d)}
    (hμ : IsSphereEnergyMinimizer f μ) (x : Sph d) :
    sphereEnergy f μ ≤ spherePotential f μ x := by
  obtain ⟨hμ_prob, hμ_min⟩ := isSphereEnergyMinimizer_iff.mp hμ
  by_contra hlt; push Not at hlt
  set A : ℝ := sphereEnergy f μ - spherePotential f μ x
  have hA : 0 < A := sub_pos.mpr hlt
  set C : ℝ := sphereEnergy f μ - 2 * spherePotential f μ x + f 1
  set B : ℝ := |C| + 1; have hB : 0 < B := by positivity
  set τ : ℝ := min 1 (A / B)
  have hτ_pos : 0 < τ := lt_min zero_lt_one (div_pos hA hB)
  have hτ_le1 : τ ≤ 1 := min_le_left _ _
  have hmin := hμ_min _
    (isProbabilityMeasure_convex_comb (μ := μ) (ν := Measure.dirac x) hτ_pos.le hτ_le1)
  rw [sphereEnergy_convex_comb hf μ (Measure.dirac x) (sub_nonneg.mpr hτ_le1) hτ_pos.le,
    sphereEnergy_dirac] at hmin
  have hcross : ∫ y, spherePotential f (Measure.dirac x) y ∂μ = spherePotential f μ x := by
    simp_rw [spherePotential_dirac, real_inner_comm]; rw [← spherePotential_def]
  rw [hcross] at hmin
  have hquad : 0 ≤ τ * (-2 * A + τ * C) := by
    have : (1 - τ) ^ 2 * sphereEnergy f μ + 2 * (1 - τ) * τ * spherePotential f μ x +
        τ ^ 2 * f 1 - sphereEnergy f μ = τ * (-2 * A + τ * C) := by dsimp only [A, C]; ring
    linarith
  have hlin : 0 ≤ -2 * A + τ * C := nonneg_of_mul_nonneg_right hquad hτ_pos
  have hτB : τ * B ≤ A :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hB.le).trans_eq (div_mul_cancel₀ A hB.ne')
  nlinarith [le_abs_self C, show B = |C| + 1 from rfl]

/-- For a kernel `f` continuous on `[-1, 1]` and a global minimizer `μ` of `I_f`, the potential
`F_μ` is constant on `μ.support` and equal to `I_f(μ)`. -/
theorem spherePotential_eq_sphereEnergy_of_mem_support {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) {μ : Measure (Sph d)}
    (hμ : IsSphereEnergyMinimizer f μ) {x : Sph d} (hx : x ∈ μ.support) :
    spherePotential f μ x = sphereEnergy f μ := by
  have : IsProbabilityMeasure μ := (isSphereEnergyMinimizer_iff.mp hμ).1
  refine le_antisymm ?_ (sphereEnergy_le_spherePotential_of_minimizer hf hμ x)
  by_contra hlt; push Not at hlt
  set δ : ℝ := (spherePotential f μ x - sphereEnergy f μ) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hlt)
  let U : Set (Sph d) := {y | sphereEnergy f μ + δ < spherePotential f μ y}
  have hU_open : IsOpen U := isOpen_lt continuous_const (continuous_spherePotential hf μ)
  have hμU_real_pos : 0 < μ.real U :=
    lt_of_le_of_ne measureReal_nonneg (Ne.symm ((measureReal_ne_zero_iff (measure_ne_top μ U)).mpr
      ((Measure.mem_support_iff_forall x).mp hx U
        (hU_open.mem_nhds (show sphereEnergy f μ + δ < spherePotential f μ x by
          dsimp only [δ]; linarith))).ne'))
  let g : Sph d → ℝ := fun y ↦ spherePotential f μ y - sphereEnergy f μ
  have hg_int : Integrable g μ :=
    ((continuous_spherePotential hf μ).integrable_of_hasCompactSupport (.of_compactSpace _)).sub
      (integrable_const _)
  have hg_integral : ∫ y, g y ∂μ = 0 := by
    rw [integral_sub ((continuous_spherePotential hf μ).integrable_of_hasCompactSupport
        (.of_compactSpace _)) (integrable_const _), integral_const, probReal_univ, one_smul,
      ← sphereEnergy_eq_integral_spherePotential, sub_self]
  have hset_le : ∫ y in U, g y ∂μ ≤ ∫ y, g y ∂μ :=
    setIntegral_le_integral hg_int (Eventually.of_forall fun y ↦
      sub_nonneg.mpr (sphereEnergy_le_spherePotential_of_minimizer hf hμ y))
  have hδ_le : δ * μ.real U ≤ ∫ y in U, g y ∂μ := by
    rw [← show ∫ _ in U, δ ∂μ = δ * μ.real U by rw [setIntegral_const, smul_eq_mul, mul_comm]]
    refine setIntegral_mono_on (integrableOn_const (measure_ne_top μ U)) hg_int.integrableOn
      hU_open.measurableSet fun y hy ↦ ?_
    change δ ≤ spherePotential f μ y - sphereEnergy f μ
    change sphereEnergy f μ + δ < spherePotential f μ y at hy; linarith
  linarith [mul_pos hδ hμU_real_pos]

/-- For a kernel `f` continuous on `[-1, 1]` and a global minimizer `μ` of `I_f`, the infimum of
the potential `F_μ` over the sphere equals `I_f(μ)`. -/
theorem sInf_spherePotential_eq_sphereEnergy_of_minimizer {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) {μ : Measure (Sph d)}
    (hμ : IsSphereEnergyMinimizer f μ) :
    sInf (range (spherePotential f μ)) = sphereEnergy f μ := by
  have : IsProbabilityMeasure μ := (isSphereEnergyMinimizer_iff.mp hμ).1
  obtain ⟨x₀, hx₀⟩ := Measure.nonempty_support (IsProbabilityMeasure.ne_zero μ)
  refine IsLeast.csInf_eq ⟨⟨x₀, spherePotential_eq_sphereEnergy_of_mem_support hf hμ hx₀⟩, ?_⟩
  rintro _ ⟨x, rfl⟩; exact sphereEnergy_le_spherePotential_of_minimizer hf hμ x

private lemma integrable_mul_kernel_prod {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (μ : Measure (Sph d)) [IsFiniteMeasure μ] {u v : Sph d → ℝ}
    (hu : Measurable u) (hv : Measurable v) {Cu Cv : ℝ} (hCu : 0 ≤ Cu) (hCv : 0 ≤ Cv)
    (hbu : ∀ y, |u y| ≤ Cu) (hbv : ∀ y, |v y| ≤ Cv) :
    Integrable (fun p : Sph d × Sph d ↦ u p.1 * v p.2 * f ⟪(p.1 : Eucl d), (p.2 : Eucl d)⟫_ℝ)
      (μ.prod μ) := by
  obtain ⟨Kf, hKf⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine Integrable.of_bound
    (((hu.comp measurable_fst).mul (hv.comp measurable_snd)).aestronglyMeasurable.mul
      (continuous_kernel_uncurry hf).aestronglyMeasurable) (Cu * Cv * Kf)
    (Eventually.of_forall fun p ↦ ?_)
  rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_mul (mul_le_mul (hbu p.1) (hbv p.2) (abs_nonneg _) hCu)
    (hKf _ (inner_mem_Icc_of_mem_sphere p.1 p.2)) (norm_nonneg _) (mul_nonneg hCu hCv)

private lemma integral_prod_fst_mul_kernel_eq {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    {μ : Measure (Sph d)} (hμ : IsSphereEnergyMinimizer f μ) {u : Sph d → ℝ}
    (hp : Integrable (fun p : Sph d × Sph d ↦ u p.1 * f ⟪(p.1 : Eucl d), (p.2 : Eucl d)⟫_ℝ)
      (μ.prod μ)) :
    ∫ p : Sph d × Sph d, u p.1 * f ⟪(p.1 : Eucl d), (p.2 : Eucl d)⟫_ℝ ∂(μ.prod μ) =
      (∫ y, u y ∂μ) * sphereEnergy f μ := by
  have : IsProbabilityMeasure μ := (isSphereEnergyMinimizer_iff.mp hμ).1
  rw [integral_prod _ hp]; simp_rw [integral_const_mul, ← spherePotential_def]
  have hae : ∀ᵐ y ∂μ, u y * spherePotential f μ y = u y * sphereEnergy f μ := by
    filter_upwards [ae_iff.mpr Measure.measure_compl_support] with y hy
    rw [spherePotential_eq_sphereEnergy_of_mem_support hf hμ (by simpa using hy)]
  rw [integral_congr_ae hae, integral_mul_const]

private lemma integral_prod_snd_mul_kernel_eq {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    {μ : Measure (Sph d)} (hμ : IsSphereEnergyMinimizer f μ) {u : Sph d → ℝ}
    (hp : Integrable (fun p : Sph d × Sph d ↦ u p.2 * f ⟪(p.1 : Eucl d), (p.2 : Eucl d)⟫_ℝ)
      (μ.prod μ)) :
    ∫ p : Sph d × Sph d, u p.2 * f ⟪(p.1 : Eucl d), (p.2 : Eucl d)⟫_ℝ ∂(μ.prod μ) =
      (∫ y, u y ∂μ) * sphereEnergy f μ := by
  have : IsProbabilityMeasure μ := (isSphereEnergyMinimizer_iff.mp hμ).1
  rw [integral_prod_symm _ hp]
  have hswap (y : Sph d) : (∫ x, u y * f ⟪(x : Eucl d), (y : Eucl d)⟫_ℝ ∂μ) =
      u y * spherePotential f μ y := by
    rw [integral_const_mul, spherePotential_def]; congr 1
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; rw [real_inner_comm])
  simp_rw [hswap]
  have hae : ∀ᵐ y ∂μ, u y * spherePotential f μ y = u y * sphereEnergy f μ := by
    filter_upwards [ae_iff.mpr Measure.measure_compl_support] with y hy
    rw [spherePotential_eq_sphereEnergy_of_mem_support hf hμ (by simpa using hy)]
  rw [integral_congr_ae hae, integral_mul_const]

private lemma integral_prod_mul_ge_of_minimizer {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    {μ : Measure (Sph d)} (hμ : IsSphereEnergyMinimizer f μ) {h : Sph d → ℝ}
    (hh_meas : Measurable h) {C : ℝ} (hC : 0 ≤ C) (hh_bd : ∀ y, |h y| ≤ C) :
    (∫ y, h y ∂μ) ^ 2 * sphereEnergy f μ ≤
      ∫ p : Sph d × Sph d, h p.1 * h p.2 * f ⟪(p.1 : Eucl d), (p.2 : Eucl d)⟫_ℝ ∂(μ.prod μ) := by
  obtain ⟨hμ_prob, hμ_min⟩ := isSphereEnergyMinimizer_iff.mp hμ
  set s : ℝ := ∫ y, h y ∂μ
  set M : ℝ := C + |s| + 1; have hM : 0 < M := by linarith [abs_nonneg s]
  have hh_int : Integrable h μ := Integrable.of_bound hh_meas.aestronglyMeasurable C
    (Eventually.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact hh_bd y)
  have hg_bd (y : Sph d) : |h y - s| ≤ M := by have := abs_sub (h y) s; linarith [hh_bd y]
  set t : ℝ := (2 * M)⁻¹; have ht : 0 < t := by positivity
  let w : Sph d → ℝ := fun y ↦ 1 + t * (h y - s)
  have hth (y : Sph d) : |t * (h y - s)| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos ht]
    exact (mul_le_mul_of_nonneg_left (hg_bd y) ht.le).trans_eq (by dsimp only [t]; field_simp)
  have hw_nn (y : Sph d) : 0 ≤ w y := by dsimp only [w]; linarith [(abs_le.mp (hth y)).1]
  have hw_bd (y : Sph d) : |w y| ≤ 2 := by
    rw [abs_of_nonneg (hw_nn y)]; dsimp only [w]; linarith [(abs_le.mp (hth y)).2]
  have hw_meas : Measurable w :=
    measurable_const.add (measurable_const.mul (hh_meas.sub measurable_const))
  have hg_int : Integrable (fun y ↦ h y - s) μ := hh_int.sub (integrable_const s)
  have hw_int : Integrable w μ := (integrable_const 1).add (hg_int.const_mul t)
  set μt := μ.withDensity fun y ↦ ENNReal.ofReal (w y)
  have hμt_prob : IsProbabilityMeasure μt := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hw_int (Eventually.of_forall hw_nn)]
    have hmean : ∫ y, w y ∂μ = 1 := by
      dsimp only [w]
      rw [integral_add (integrable_const 1) (hg_int.const_mul t), integral_const, probReal_univ,
        one_smul, integral_const_mul, integral_sub hh_int (integrable_const s), integral_const,
        probReal_univ, one_smul, sub_self, mul_zero, add_zero]
    rw [hmean, ENNReal.ofReal_one]⟩
  have h1_int := integrable_kernel_prod hf μ μ
  have hμt_eq : sphereEnergy f μt = ∫ p : Sph d × Sph d,
      w p.1 * w p.2 * f ⟪(p.1 : Eucl d), (p.2 : Eucl d)⟫_ℝ ∂(μ.prod μ) := by
    have hww := integrable_mul_kernel_prod hf μ hw_meas hw_meas zero_le_two zero_le_two hw_bd hw_bd
    rw [integral_prod _ hww, sphereEnergy_def,
      integral_withDensity_eq_integral_toReal_smul hw_meas.ennreal_ofReal
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_); dsimp only
    rw [ENNReal.toReal_ofReal (hw_nn u), smul_eq_mul,
      integral_withDensity_eq_integral_toReal_smul hw_meas.ennreal_ofReal
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun v ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal (hw_nn v), smul_eq_mul]; ring)
  set a : ℝ := 1 - t * s
  have hh1 := integrable_mul_kernel_prod hf μ (u := h) (v := fun _ ↦ 1) hh_meas measurable_const
    hC zero_le_one hh_bd (fun _ ↦ by norm_num)
  have h1h := integrable_mul_kernel_prod hf μ (u := fun _ ↦ 1) (v := h) measurable_const hh_meas
    zero_le_one hC (fun _ ↦ by norm_num) hh_bd
  have hhh := integrable_mul_kernel_prod hf μ hh_meas hh_meas hC hC hh_bd hh_bd
  have hexp : ∫ p : Sph d × Sph d, w p.1 * w p.2 * f ⟪(p.1 : Eucl d), (p.2 : Eucl d)⟫_ℝ
      ∂(μ.prod μ) = a ^ 2 * sphereEnergy f μ + 2 * a * t * s * sphereEnergy f μ +
      t ^ 2 * ∫ p : Sph d × Sph d, h p.1 * h p.2 * f ⟪(p.1 : Eucl d), (p.2 : Eucl d)⟫_ℝ
        ∂(μ.prod μ) := by
    have hL : Integrable (fun p : Sph d × Sph d ↦ a ^ 2 * f ⟪(p.1 : Eucl d), (p.2 : Eucl d)⟫_ℝ +
        (a * t) * (h p.1 * 1 * f ⟪(p.1 : Eucl d), (p.2 : Eucl d)⟫_ℝ)) (μ.prod μ) :=
      (h1_int.const_mul _).add (hh1.const_mul _)
    have hR : Integrable (fun p : Sph d × Sph d ↦
        (a * t) * (1 * h p.2 * f ⟪(p.1 : Eucl d), (p.2 : Eucl d)⟫_ℝ) +
        t ^ 2 * (h p.1 * h p.2 * f ⟪(p.1 : Eucl d), (p.2 : Eucl d)⟫_ℝ)) (μ.prod μ) :=
      (h1h.const_mul _).add (hhh.const_mul _)
    have hpt : (fun p : Sph d × Sph d ↦ w p.1 * w p.2 * f ⟪(p.1 : Eucl d), (p.2 : Eucl d)⟫_ℝ) =
        fun p ↦ (a ^ 2 * f ⟪(p.1 : Eucl d), (p.2 : Eucl d)⟫_ℝ +
          (a * t) * (h p.1 * 1 * f ⟪(p.1 : Eucl d), (p.2 : Eucl d)⟫_ℝ)) +
          ((a * t) * (1 * h p.2 * f ⟪(p.1 : Eucl d), (p.2 : Eucl d)⟫_ℝ) +
          t ^ 2 * (h p.1 * h p.2 * f ⟪(p.1 : Eucl d), (p.2 : Eucl d)⟫_ℝ)) := by
      ext p; dsimp only [w, a]; ring
    rw [hpt, integral_add hL hR, integral_add (h1_int.const_mul _) (hh1.const_mul _),
      integral_add (h1h.const_mul _) (hhh.const_mul _), integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul]
    simp_rw [mul_one, one_mul]
    rw [integral_prod_fst_mul_kernel_eq hf hμ (by simpa only [mul_one] using hh1),
      integral_prod_snd_mul_kernel_eq hf hμ (by simpa only [one_mul] using h1h),
      integral_prod _ h1_int, ← sphereEnergy_def]; dsimp only [s]; ring
  have hmin := hμ_min μt hμt_prob; rw [hμt_eq, hexp] at hmin
  have hfac : 0 ≤ t ^ 2 * ((∫ p : Sph d × Sph d, h p.1 * h p.2 *
      f ⟪(p.1 : Eucl d), (p.2 : Eucl d)⟫_ℝ ∂(μ.prod μ)) - s ^ 2 * sphereEnergy f μ) := by
    have hpoly : a ^ 2 * sphereEnergy f μ + 2 * a * t * s * sphereEnergy f μ -
        sphereEnergy f μ = -(t ^ 2 * (s ^ 2 * sphereEnergy f μ)) := by dsimp only [a]; ring
    linarith
  linarith [nonneg_of_mul_nonneg_right hfac (sq_pos_of_pos ht)]

/-- If `f` is continuous on `[-1, 1]` and `μ` is a global minimizer of `I_f` with nonnegative
energy `0 ≤ sphereEnergy f μ`, then `f` is positive definite on `μ.support`. -/
theorem isSpherePosDefOn_support_of_minimizer {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    {μ : Measure (Sph d)} (hμ : IsSphereEnergyMinimizer f μ) (hnonneg : 0 ≤ sphereEnergy f μ) :
    IsSpherePosDefOn μ.support f := by
  have : IsProbabilityMeasure μ := (isSphereEnergyMinimizer_iff.mp hμ).1
  rw [isSpherePosDefOn_iff_real_quadForm]
  intro N x hx c
  set Q : ℝ := ∑ i : Fin N, ∑ j : Fin N, c i * c j * f ⟪(x i : Eucl d), (x j : Eucl d)⟫_ℝ
  set s : ℝ := ∑ i : Fin N, c i
  suffices hle : s ^ 2 * sphereEnergy f μ - Q ≤ 0 by nlinarith [sq_nonneg s]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_; rw [zero_add]
  set S : ℝ := ∑ i : Fin N, |c i|; have hS_pos : 0 < S ^ 2 + 1 := by positivity
  obtain ⟨r, hr_pos, hr_uc⟩ := (Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous (continuous_kernel_uncurry hf)))
    (ε / (S ^ 2 + 1)) (div_pos hε hS_pos)
  let B (i : Fin N) : Set (Sph d) := ball (x i) r
  have hm_pos (i : Fin N) : 0 < μ.real (B i) :=
    lt_of_le_of_ne measureReal_nonneg (Ne.symm ((measureReal_ne_zero_iff
      (measure_ne_top μ (B i))).mpr ((Measure.mem_support_iff_forall (x i)).mp (hx i) (B i)
        (ball_mem_nhds (x i) hr_pos)).ne'))
  let h : Sph d → ℝ := fun y ↦ ∑ i : Fin N, (B i).indicator (fun _ ↦ c i / μ.real (B i)) y
  have hh_meas : Measurable h :=
    Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.indicator measurableSet_ball
  have hh_mean : ∫ y, h y ∂μ = s := by
    dsimp only [h, s]
    rw [integral_finsetSum Finset.univ fun i _ ↦ (integrable_const _).indicator measurableSet_ball]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul,
        mul_div_cancel₀ _ (hm_pos i).ne']
  have hC_nn : 0 ≤ ∑ i : Fin N, |c i| / μ.real (B i) :=
    Finset.sum_nonneg fun i _ ↦ div_nonneg (abs_nonneg _) (hm_pos i).le
  have hh_bd (y : Sph d) : |h y| ≤ ∑ i : Fin N, |c i| / μ.real (B i) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
      by_cases hy : y ∈ B i
      · rw [indicator_of_mem hy, abs_div, abs_of_pos (hm_pos i)]
      · rw [indicator_of_notMem hy, abs_zero]; exact div_nonneg (abs_nonneg _) (hm_pos i).le)
  have hhh_ge := integral_prod_mul_ge_of_minimizer hf hμ hh_meas hC_nn hh_bd
  rw [hh_mean] at hhh_ge
  have hhh_sum : ∫ p : Sph d × Sph d, h p.1 * h p.2 * f ⟪(p.1 : Eucl d), (p.2 : Eucl d)⟫_ℝ
      ∂(μ.prod μ) = ∑ i : Fin N, ∑ j : Fin N, (c i * c j / (μ.real (B i) * μ.real (B j))) *
        ∫ p in B i ×ˢ B j, f ⟪(p.1 : Eucl d), (p.2 : Eucl d)⟫_ℝ ∂(μ.prod μ) := by
    have hfun : (fun p : Sph d × Sph d ↦ h p.1 * h p.2 * f ⟪(p.1 : Eucl d), (p.2 : Eucl d)⟫_ℝ) =
        fun p ↦ ∑ i : Fin N, ∑ j : Fin N, (B i ×ˢ B j).indicator
          (fun q ↦ (c i * c j / (μ.real (B i) * μ.real (B j))) *
            f ⟪(q.1 : Eucl d), (q.2 : Eucl d)⟫_ℝ) p := by
      ext p; dsimp only [h]; rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases h1 : p.1 ∈ B i <;> by_cases h2 : p.2 ∈ B j <;> simp [h1, h2, div_mul_div_comm]
    rw [hfun]
    have hint_ij (i j : Fin N) : Integrable ((B i ×ˢ B j).indicator fun q : Sph d × Sph d ↦
        (c i * c j / (μ.real (B i) * μ.real (B j))) * f ⟪(q.1 : Eucl d), (q.2 : Eucl d)⟫_ℝ)
        (μ.prod μ) :=
      ((integrable_kernel_prod hf μ μ).const_mul _).indicator
        (measurableSet_ball.prod measurableSet_ball)
    rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
      hint_ij i j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [integral_indicator (measurableSet_ball.prod measurableSet_ball), integral_const_mul]
  have hterm (i j : Fin N) : (c i * c j / (μ.real (B i) * μ.real (B j))) *
      (∫ p in B i ×ˢ B j, f ⟪(p.1 : Eucl d), (p.2 : Eucl d)⟫_ℝ ∂(μ.prod μ)) -
      c i * c j * f ⟪(x i : Eucl d), (x j : Eucl d)⟫_ℝ ≤ |c i| * |c j| * (ε / (S ^ 2 + 1)) := by
    have hB_pos : 0 < μ.real (B i) * μ.real (B j) := mul_pos (hm_pos i) (hm_pos j)
    have hbd := abs_setIntegral_sub_const_le hf μ μ (A := B i) (B := B j)
      measurableSet_ball measurableSet_ball (x i) (x j) (η := ε / (S ^ 2 + 1)) fun p hp ↦ by
        have hp_dist : dist p (x i, x j) < r := by
          rw [Prod.dist_eq]; exact max_lt (mem_ball.mp hp.1) (mem_ball.mp hp.2)
        rw [← Real.dist_eq]; exact (hr_uc hp_dist).le
    have hrew : (c i * c j / (μ.real (B i) * μ.real (B j))) *
        (∫ p in B i ×ˢ B j, f ⟪(p.1 : Eucl d), (p.2 : Eucl d)⟫_ℝ ∂(μ.prod μ)) -
        c i * c j * f ⟪(x i : Eucl d), (x j : Eucl d)⟫_ℝ =
        (c i * c j / (μ.real (B i) * μ.real (B j))) *
          ((∫ p in B i ×ˢ B j, f ⟪(p.1 : Eucl d), (p.2 : Eucl d)⟫_ℝ ∂(μ.prod μ)) -
            μ.real (B i) * μ.real (B j) * f ⟪(x i : Eucl d), (x j : Eucl d)⟫_ℝ) := by
      have hi := (hm_pos i).ne'; have hj := (hm_pos j).ne'; field_simp
    calc _ ≤ |_| := by rw [hrew]; exact le_abs_self _
      _ = (|c i| * |c j| / (μ.real (B i) * μ.real (B j))) *
            |(∫ p in B i ×ˢ B j, f ⟪(p.1 : Eucl d), (p.2 : Eucl d)⟫_ℝ ∂(μ.prod μ)) -
              μ.real (B i) * μ.real (B j) * f ⟪(x i : Eucl d), (x j : Eucl d)⟫_ℝ| := by
          rw [abs_mul, abs_div, abs_mul, abs_of_pos hB_pos]
      _ ≤ (|c i| * |c j| / (μ.real (B i) * μ.real (B j))) *
            (μ.real (B i) * μ.real (B j) * (ε / (S ^ 2 + 1))) :=
          mul_le_mul_of_nonneg_left hbd (by positivity)
      _ = |c i| * |c j| * (ε / (S ^ 2 + 1)) := by
          have hi := (hm_pos i).ne'; have hj := (hm_pos j).ne'; field_simp
  have hsum_diff : (∫ p : Sph d × Sph d, h p.1 * h p.2 * f ⟪(p.1 : Eucl d), (p.2 : Eucl d)⟫_ℝ
      ∂(μ.prod μ)) - Q ≤ S ^ 2 * (ε / (S ^ 2 + 1)) := by
    rw [hhh_sum]; dsimp only [Q]; rw [← Finset.sum_sub_distrib]
    have hsq : S ^ 2 = ∑ i : Fin N, ∑ j : Fin N, |c i| * |c j| := by
      rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
    nth_rw 1 [hsq]; rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ ↦ hterm i j
  have hS : S ^ 2 * (ε / (S ^ 2 + 1)) ≤ ε := by rw [mul_div_assoc', div_le_iff₀ hS_pos]; nlinarith
  linarith

end PotentialTheory

end Papers.arxiv_1908_10354

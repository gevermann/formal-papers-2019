module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Dupuy, Laurent Belcour, Eric
   Heitz, "Integration and Simulation of Bivariate Projective-Cauchy Distributions within
   Arbitrary Polygonal Domains", arXiv:1909.07605v1 (2019-09-17),
   https://arxiv.org/abs/1909.07605v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.Ellipse
public import Papers.arxiv_1909_07605.EllipticalCauchy
public import TauCeti.Probability.Distributions.MultivariateT.PDF

/-!
# Section 6 Discussion: Elliptical Domains and Bivariate Student-t Correspondence

This module formalizes the mathematical extensions discussed in Section 6 (Discussion,
Eqs. (21)–(24)) of the paper:

* **Elliptical domains (`On Elliptical Domains`)**:
  - `Papers.arxiv_1909_07605.affineEllipse_image_continuousAffineEquiv`,
    `Papers.arxiv_1909_07605.lscForward_affineEllipse`,
    `Papers.arxiv_1909_07605.lscInverse_affineEllipse`,
    `Papers.arxiv_1909_07605.lscInverse_axisEllipse`: location-scale-correlation affine maps act
    as automorphisms on general affine ellipses `EuclideanGeometry.affineEllipse` and send
    axis-aligned ellipses `EuclideanGeometry.axisEllipse` to upper-triangular affine ellipses.
  - `Papers.arxiv_1909_07605.ellipticQuadForm_sublevel_eq_affineEllipse`: isocontour sublevel
    sets of `cauchyEllipticPDF` are affine ellipses.
  - `Papers.arxiv_1909_07605.eq_integral_elliptical_ellipse`,
    `Papers.arxiv_1909_07605.cauchyElliptic_ellipse_simulation_hasLaw`,
    `Papers.arxiv_1909_07605.shearedEllipse_cauchy_witness`: reduction of elliptical Cauchy
    integration and conditional simulation over arbitrary ellipses to standard Cauchy integration
    and solid-angle geometry on $S^2$, with a non-degenerate sheared witness.
* **Multivariate Student-$t$ and power-law directional integrals (`On Student Distributions`)**:
  - `Papers.arxiv_1909_07605.cauchyNDPDF_eq_multivariateTPDFReal`,
    `Papers.arxiv_1909_07605.cauchyNDMeasure_eq_multivariateTMeasure`: exact identification of
    the $d$-dimensional projective-Cauchy law with `TauCeti.Probability.multivariateTMeasure`
    at identity scale and degree of freedom $\nu = 1$.
  - `Papers.arxiv_1909_07605.lscScaleLinMatrix`, `Papers.arxiv_1909_07605.lscCovMatrix`,
    `Papers.arxiv_1909_07605.cauchyEllipticMeasure_eq_multivariateTMeasure`,
    `Papers.arxiv_1909_07605.cauchyEllipticPDF_eq_multivariateTPDFReal`: exact identification of
    `cauchyEllipticMeasure` and `cauchyEllipticPDF` with the correlated bivariate Student-$t$ law
    at $\nu = 1$.
  - `Papers.arxiv_1909_07605.integral_toSphere_rpow_last_gnomonicInv`,
    `Papers.arxiv_1909_07605.integral_toSphere_rpow_nu_sub_one_eq_studentKernel`,
    `Papers.arxiv_1909_07605.integral_toSphere_rpow_nu_eq_shiftedKernel`,
    `Papers.arxiv_1909_07605.integral_toSphere_studentKernel_eq_multivariateTPDFReal`: exact
    power-law directional change of variables under `gnomonicInv`, showing that weighting $d\omega$
    by $\omega_3^{\nu - 1}$ (rather than $\omega_3^\nu$, which produces exponent $-(3+\nu)/2$)
    yields $(x_1^2 + x_2^2 + 1)^{-(2+\nu)/2}$ and matches `multivariateTPDFReal` at $\nu$ degrees
    of freedom.

## Source correspondence

* Section 6 (Discussion: `On Elliptical Domains` and `On Student Distributions`, Eqs. (21)–(24)):
  all declarations below.

## Formalization notes

* In Section 6 (`On Student Distributions`, Eqs. (21)–(24)), weighting $d\omega$ on $\Omega$ by
  $\omega_3^\nu$ yields $(x_1^2 + x_2^2 + 1)^{-(3+\nu)/2}$ rather than
  $(x_1^2 + x_2^2 + 1)^{-(2+\nu)/2}$; obtaining $(x_1^2 + x_2^2 + 1)^{-(2+\nu)/2}$ requires
  $\omega_3^{\nu - 1}$ (see `Papers.arxiv_1909_07605.Errata` and `README.md`
  `## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_1909_07605

noncomputable section

open EuclideanGeometry MeasureTheory Measure Metric ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal Matrix ProbabilityTheory RealInnerProductSpace

section EllipticalDomains

/-- Every continuous affine equivalence `e : ℝ² ≃ᴬ[ℝ] ℝ²` maps an affine ellipse `affineEllipse c A`
to the affine ellipse centered at `e c` with composed linear generator `e.linear ∘ₗ A`. -/
theorem affineEllipse_image_continuousAffineEquiv
    (e : EuclideanSpace ℝ (Fin 2) ≃ᴬ[ℝ] EuclideanSpace ℝ (Fin 2))
    (c : EuclideanSpace ℝ (Fin 2))
    (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    e '' affineEllipse c A = affineEllipse (e c) (e.linear.toLinearMap.comp A) := by
  ext y
  simp only [Set.mem_image, mem_affineEllipse_iff]
  constructor
  · rintro ⟨x, ⟨u, hu, rfl⟩, rfl⟩
    refine ⟨u, hu, ?_⟩
    have hv := (e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)).map_vadd c (A u)
    simpa [vadd_eq_add, add_comm] using hv.symm
  · rintro ⟨u, hu, rfl⟩
    refine ⟨c + A u, ⟨u, hu, rfl⟩, ?_⟩
    have hv := (e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)).map_vadd c (A u)
    simpa [vadd_eq_add, add_comm] using hv

/-- Forward LSC map `lscForward` acts as an automorphism on `affineEllipse`. -/
theorem lscForward_affineEllipse (a₁ a₂ : ℝ) {b₁ b₂ ρ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hρ : ρ ∈ Ioo (-1 : ℝ) 1)
    (c : EuclideanSpace ℝ (Fin 2))
    (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    lscForward a₁ a₂ b₁ b₂ ρ '' affineEllipse c A =
      affineEllipse (lscForward a₁ a₂ b₁ b₂ ρ c)
        ((lscLinearEquiv hb₁ hb₂ hρ).toLinearMap.comp A) := by
  ext y
  simp only [Set.mem_image, mem_affineEllipse_iff]
  constructor
  · rintro ⟨x, ⟨u, hu, rfl⟩, rfl⟩
    refine ⟨u, hu, ?_⟩
    rw [lscForward_eq_lscLinearEquiv_add a₁ a₂ hb₁ hb₂ hρ (c + A u), map_add,
      lscForward_eq_lscLinearEquiv_add a₁ a₂ hb₁ hb₂ hρ c]
    exact add_right_comm _ _ _
  · rintro ⟨u, hu, rfl⟩
    refine ⟨c + A u, ⟨u, hu, rfl⟩, ?_⟩
    rw [lscForward_eq_lscLinearEquiv_add a₁ a₂ hb₁ hb₂ hρ (c + A u), map_add,
      lscForward_eq_lscLinearEquiv_add a₁ a₂ hb₁ hb₂ hρ c]
    exact (add_right_comm _ _ _).symm

/-- Inverse LSC map `lscInverse` acts as an automorphism on `affineEllipse`. -/
theorem lscInverse_affineEllipse (a₁ a₂ : ℝ) {b₁ b₂ ρ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hρ : ρ ∈ Ioo (-1 : ℝ) 1)
    (c : EuclideanSpace ℝ (Fin 2))
    (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    lscInverse a₁ a₂ b₁ b₂ ρ '' affineEllipse c A =
      affineEllipse (lscInverse a₁ a₂ b₁ b₂ ρ c)
        ((lscLinearEquiv hb₁ hb₂ hρ).symm.toLinearMap.comp A) := by
  ext y
  simp only [Set.mem_image, mem_affineEllipse_iff]
  constructor
  · rintro ⟨x, ⟨u, hu, rfl⟩, rfl⟩
    refine ⟨u, hu, ?_⟩
    rw [lscInverse_eq_lscLinearEquiv_symm_sub a₁ a₂ hb₁ hb₂ hρ (c + A u),
      show c + A u - lscShift a₁ a₂ = (c - lscShift a₁ a₂) + A u by abel, map_add,
      lscInverse_eq_lscLinearEquiv_symm_sub a₁ a₂ hb₁ hb₂ hρ c]
    rfl
  · rintro ⟨u, hu, rfl⟩
    refine ⟨c + A u, ⟨u, hu, rfl⟩, ?_⟩
    rw [lscInverse_eq_lscLinearEquiv_symm_sub a₁ a₂ hb₁ hb₂ hρ (c + A u),
      show c + A u - lscShift a₁ a₂ = (c - lscShift a₁ a₂) + A u by abel, map_add,
      lscInverse_eq_lscLinearEquiv_symm_sub a₁ a₂ hb₁ hb₂ hρ c]
    rfl

/-- Inverse LSC image of an axis-aligned ellipse `axisEllipse c r₁ r₂` (`r₁, r₂ > 0`) is an
upper-triangular affine ellipse with semi-axes product `r₁ * r₂ / lscDet b₁ b₂ ρ`. -/
theorem lscInverse_axisEllipse (a₁ a₂ : ℝ) {b₁ b₂ ρ r₁ r₂ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hρ : ρ ∈ Ioo (-1 : ℝ) 1)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (c : EuclideanSpace ℝ (Fin 2)) :
    ∃ a b d : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
      a * b = r₁ * r₂ / lscDet b₁ b₂ ρ ∧
      lscInverse a₁ a₂ b₁ b₂ ρ '' axisEllipse c r₁ r₂ =
        affineEllipse (lscInverse a₁ a₂ b₁ b₂ ρ c) (upperTriLinearMap a b d) := by
  let A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (lscLinearEquiv hb₁ hb₂ hρ).symm.toLinearMap.comp (upperTriLinearMap r₁ r₂ 0)
  rw [axisEllipse_eq_affineEllipse c hr₁ hr₂, lscInverse_affineEllipse a₁ a₂ hb₁ hb₂ hρ]
  obtain ⟨a, b, d, ha, hb, hdet, heq⟩ :=
    exists_upperTriLinearMap_affineEllipse (lscInverse a₁ a₂ b₁ b₂ ρ c) A
  have hdetA : |LinearMap.det A| = r₁ * r₂ / lscDet b₁ b₂ ρ := by
    dsimp only [A]
    rw [LinearMap.det_comp]
    change |LinearMap.det ((lscLinearEquiv hb₁ hb₂ hρ).toLinearEquiv.symm :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) *
      LinearMap.det (upperTriLinearMap r₁ r₂ 0)| = r₁ * r₂ / lscDet b₁ b₂ ρ
    rw [LinearEquiv.det_coe_symm, det_lscLinearEquiv hb₁ hb₂ hρ,
      det_upperTriLinearMap, abs_mul, abs_inv, abs_of_pos (lscDet_pos hb₁ hb₂ hρ),
      abs_of_pos (mul_pos hr₁ hr₂), inv_mul_eq_div]
  exact ⟨a, b, d, ha, hb, hdet.symm.trans hdetA, heq⟩

/-- Sublevel sets of the elliptical Cauchy quadratic form `{x | ellipticQuadForm x / (1 - ρ²) ≤ r²}`
(`0 ≤ r`) coincide with affine ellipses centered at `(a₁, a₂)`. -/
theorem ellipticQuadForm_sublevel_eq_affineEllipse (a₁ a₂ : ℝ) {b₁ b₂ ρ r : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hρ : ρ ∈ Ioo (-1 : ℝ) 1) (hr : 0 ≤ r) :
    {x : EuclideanSpace ℝ (Fin 2) |
        ellipticQuadForm a₁ a₂ b₁ b₂ ρ x / (1 - ρ ^ 2) ≤ r ^ 2} =
      affineEllipse (lscShift a₁ a₂) (r • (lscLinearEquiv hb₁ hb₂ hρ).toLinearMap) := by
  ext x
  simp only [Set.mem_ofPred_eq, mem_affineEllipse_iff]
  constructor
  · intro hx
    have hnorm : ‖lscInverse a₁ a₂ b₁ b₂ ρ x‖ ^ 2 ≤ r ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      rwa [norm_sq_lscInverse a₁ a₂ hb₁ hb₂ hρ x]
    have hle : ‖lscInverse a₁ a₂ b₁ b₂ ρ x‖ ≤ r :=
      (sq_le_sq₀ (norm_nonneg _) hr).mp hnorm
    by_cases hr0 : r = 0
    · subst hr0
      have hx0 : lscInverse a₁ a₂ b₁ b₂ ρ x = 0 :=
        norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
      refine ⟨0, Metric.mem_closedBall_self zero_le_one, ?_⟩
      have hfwd := congrArg (lscForward a₁ a₂ b₁ b₂ ρ) hx0
      rw [lscForward_lscInverse a₁ a₂ hb₁ hb₂ hρ x] at hfwd
      simp only [zero_smul, LinearMap.zero_apply, add_zero]
      rw [hfwd, lscForward_eq_lscLinearEquiv_add a₁ a₂ hb₁ hb₂ hρ 0, map_zero, zero_add]
    · have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
      refine ⟨r⁻¹ • lscInverse a₁ a₂ b₁ b₂ ρ x, ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hr)]
        calc r⁻¹ * ‖lscInverse a₁ a₂ b₁ b₂ ρ x‖
            ≤ r⁻¹ * r := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hr)
          _ = 1 := inv_mul_cancel₀ hrpos.ne'
      · rw [LinearMap.smul_apply]
        change lscShift a₁ a₂ +
            r • (lscLinearEquiv hb₁ hb₂ hρ) (r⁻¹ • lscInverse a₁ a₂ b₁ b₂ ρ x) = x
        rw [map_smul, smul_smul, mul_inv_cancel₀ hrpos.ne', one_smul]
        have hfwd := lscForward_lscInverse a₁ a₂ hb₁ hb₂ hρ x
        rw [lscForward_eq_lscLinearEquiv_add a₁ a₂ hb₁ hb₂ hρ, add_comm] at hfwd
        exact hfwd
  · rintro ⟨u, hu, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hu
    have hnorm_sq : ‖u‖ ^ 2 ≤ 1 := by
      simpa only [one_pow] using sq_le_sq₀ (norm_nonneg u) zero_le_one |>.mpr hu
    have hinv : lscInverse a₁ a₂ b₁ b₂ ρ
        (lscShift a₁ a₂ + (r • (lscLinearEquiv hb₁ hb₂ hρ).toLinearMap) u) = r • u := by
      have hlin : lscShift a₁ a₂ + (r • (lscLinearEquiv hb₁ hb₂ hρ).toLinearMap) u =
          lscForward a₁ a₂ b₁ b₂ ρ (r • u) := by
        rw [LinearMap.smul_apply]
        change lscShift a₁ a₂ + r • (lscLinearEquiv hb₁ hb₂ hρ) u =
          lscForward a₁ a₂ b₁ b₂ ρ (r • u)
        rw [lscForward_eq_lscLinearEquiv_add a₁ a₂ hb₁ hb₂ hρ (r • u), map_smul, add_comm]
      rw [hlin, lscInverse_lscForward a₁ a₂ hb₁ hb₂ hρ]
    rw [← norm_sq_lscInverse a₁ a₂ hb₁ hb₂ hρ, hinv,
      show (r • u) 0 ^ 2 + (r • u) 1 ^ 2 = ‖r • u‖ ^ 2 by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs],
      norm_smul, Real.norm_of_nonneg hr, mul_pow]
    nlinarith [sq_nonneg r]

/-- **Section 6 Elliptical-Domain Integration**: integrating `cauchyEllipticPDF` over any affine
ellipse `E = affineEllipse c A` reduces to integrating `cauchyStdPDF` over the inverse-warped
affine ellipse `Estd` and equals `(2π)⁻¹` times the spherical solid angle of `g_⊥⁻¹(Estd)`. -/
theorem eq_integral_elliptical_ellipse (a₁ a₂ : ℝ) {b₁ b₂ ρ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hρ : ρ ∈ Ioo (-1 : ℝ) 1)
    (c : EuclideanSpace ℝ (Fin 2))
    (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    let E := affineEllipse c A
    let Estd := affineEllipse (lscInverse a₁ a₂ b₁ b₂ ρ c)
      ((lscLinearEquiv hb₁ hb₂ hρ).symm.toLinearMap.comp A)
    ∫ y in E, cauchyEllipticPDF a₁ a₂ b₁ b₂ ρ y = ∫ x in Estd, cauchyStdPDF x ∧
    ∫ y in E, cauchyEllipticPDF a₁ a₂ b₁ b₂ ρ y =
      (2 * Real.pi)⁻¹ * ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
        (gnomonicInv (d := 2) '' Estd)).toReal := by
  intro E Estd
  have hell := eq_integral_elliptical a₁ a₂ hb₁ hb₂ hρ (measurableSet_affineEllipse c A)
  have himg : lscInverse a₁ a₂ b₁ b₂ ρ '' E = Estd :=
    lscInverse_affineEllipse a₁ a₂ hb₁ hb₂ hρ c A
  rw [himg] at hell
  exact ⟨hell.1, hell.2.2⟩

/-- **Section 6 Elliptical-Domain Variate Simulation**: uniformly sampling `g_⊥⁻¹(Estd)` on `S²`,
projecting via `g_⊥`, and warping via `g_ℰ` simulates `cauchyEllipticMeasure` conditioned on
`affineEllipse c A`. -/
theorem cauchyElliptic_ellipse_simulation_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (a₁ a₂ : ℝ) {b₁ b₂ ρ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hρ : ρ ∈ Ioo (-1 : ℝ) 1)
    (c : EuclideanSpace ℝ (Fin 2))
    (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    {W : Ω → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hW : HasLaw W
      ((uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))[|gnomonicInv ''
        affineEllipse (lscInverse a₁ a₂ b₁ b₂ ρ c)
          ((lscLinearEquiv hb₁ hb₂ hρ).symm.toLinearMap.comp A)]) P) :
    HasLaw (fun ω ↦ lscForward a₁ a₂ b₁ b₂ ρ (gnomonic (W ω)))
      ((cauchyEllipticMeasure a₁ a₂ b₁ b₂ ρ)[|affineEllipse c A]) P := by
  have hW' : HasLaw W
      ((uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))[|gnomonicInv ''
        (lscInverse a₁ a₂ b₁ b₂ ρ '' affineEllipse c A)]) P := by
    rwa [lscInverse_affineEllipse a₁ a₂ hb₁ hb₂ hρ c A]
  exact cauchyElliptic_truncated_simulation_hasLaw a₁ a₂ hb₁ hb₂ hρ
    (measurableSet_affineEllipse c A) hW'

/-- Positive non-degenerate sheared-ellipse witness for Section 6 elliptical Cauchy integration. -/
theorem shearedEllipse_cauchy_witness :
    let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    let A := upperTriLinearMap 2 3 (3 / 2)
    let E := affineEllipse c A
    0 < cauchyEllipticMeasure (-1) 2 (3 / 2) 2 (1 / 2) E ∧
    ∫ y in E, cauchyEllipticPDF (-1) 2 (3 / 2) 2 (1 / 2) y =
      ∫ x in affineEllipse (lscInverse (-1) 2 (3 / 2) 2 (1 / 2) c)
        ((lscLinearEquiv (b₁ := 3 / 2) (b₂ := 2) (ρ := 1 / 2)
          (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩).symm.toLinearMap.comp A),
        cauchyStdPDF x := by
  intro c A E
  have hpos : 0 < cauchyEllipticMeasure (-1) 2 (3 / 2) 2 (1 / 2) E := by
    rw [cauchyEllipticMeasure_def, withDensity_apply _ (measurableSet_affineEllipse c A),
      lintegral_pos_iff_support
        (measurable_cauchyEllipticPDF (-1) 2 (by norm_num) (by norm_num)
          ⟨by norm_num, by norm_num⟩).ennreal_ofReal]
    have hsupp : Function.support
        (fun x ↦ ENNReal.ofReal (cauchyEllipticPDF (-1) 2 (3 / 2) 2 (1 / 2) x)) = Set.univ := by
      ext x
      simp only [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le, Set.mem_univ,
        iff_true]
      exact cauchyEllipticPDF_pos (-1) 2 (by norm_num) (by norm_num)
        ⟨by norm_num, by norm_num⟩ x
    rw [hsupp, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      volume_affineEllipse, det_upperTriLinearMap]
    positivity
  have hint := (eq_integral_elliptical_ellipse (-1) 2 (b₁ := 3 / 2) (b₂ := 2) (ρ := 1 / 2)
    (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ c A).1
  exact ⟨hpos, hint⟩

end EllipticalDomains

section StudentDistributions

/-- **Section 6 Identity-Scale Student-t Density Equivalence**: `cauchyNDPDF d` coincides pointwise
with `TauCeti.Probability.multivariateTPDFReal 0 1 1` for every `d : ℕ`. -/
theorem cauchyNDPDF_eq_multivariateTPDFReal (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    cauchyNDPDF d x =
      multivariateTPDFReal (0 : EuclideanSpace ℝ (Fin d)) (1 : Matrix (Fin d) (Fin d) ℝ) 1 x := by
  have hpos1 : (0 : ℝ) < 1 := zero_lt_one
  have hS1 : (1 : Matrix (Fin d) (Fin d) ℝ).PosDef := Matrix.PosDef.one
  rw [cauchyNDPDF_def, cauchyNDConstant_def, gnomonicJacobian_def,
    multivariateTPDFReal_of_posDef 0 hpos1 hS1 x]
  simp only [Fintype.card_fin, sub_zero, inv_one, Matrix.det_one, Real.sqrt_one, mul_one,
    one_mul, div_one, Real.Gamma_one_half_eq]
  have hlin : (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin x = x := by
    rw [Matrix.toLpLin_one, LinearMap.id_apply]
  rw [hlin, real_inner_self_eq_norm_sq]
  have hpi : Real.pi ^ (((d : ℝ) + 1) / 2) = √Real.pi * Real.pi ^ ((d : ℝ) / 2) := by
    rw [show ((d : ℝ) + 1) / 2 = (1 / 2 : ℝ) + (d : ℝ) / 2 by ring,
      Real.rpow_add Real.pi_pos, Real.sqrt_eq_rpow]
  rw [hpi, show (1 + (d : ℝ)) / 2 = ((d : ℝ) + 1) / 2 by ring,
    show -((d : ℝ) + 1) / 2 = -(((d : ℝ) + 1) / 2) by ring,
    show 1 + ‖x‖ ^ 2 = ‖x‖ ^ 2 + 1 by ring]

/-- `cauchyNDMeasure d` equals `multivariateTMeasure 0 1 1` for every `d : ℕ`. -/
theorem cauchyNDMeasure_eq_multivariateTMeasure (d : ℕ) :
    cauchyNDMeasure d =
      multivariateTMeasure (0 : EuclideanSpace ℝ (Fin d)) (1 : Matrix (Fin d) (Fin d) ℝ) 1 := by
  rw [multivariateTMeasure_eq_withDensity 0 zero_lt_one Matrix.PosDef.one, cauchyNDMeasure_def]
  congr 1
  funext x
  rw [multivariateTPDF_eq_ofReal, cauchyNDPDF_eq_multivariateTPDFReal d x]

/-- Bivariate standard Cauchy density specialization as `multivariateTPDFReal 0 1 1`. -/
theorem cauchyStdPDF_eq_multivariateTPDFReal (x : EuclideanSpace ℝ (Fin 2)) :
    cauchyStdPDF x =
      multivariateTPDFReal (0 : EuclideanSpace ℝ (Fin 2)) (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 x :=
  cauchyNDPDF_eq_multivariateTPDFReal 2 x

/-- Bivariate standard Cauchy law specialization as `multivariateTMeasure 0 1 1`. -/
theorem cauchyStdMeasure_eq_multivariateTMeasure :
    cauchyStdMeasure =
      multivariateTMeasure (0 : EuclideanSpace ℝ (Fin 2)) (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 :=
  cauchyNDMeasure_eq_multivariateTMeasure 2

/-- Lower-triangular affine linear scale matrix corresponding to `(b₁, b₂, ρ)` of Section 4. -/
def lscScaleLinMatrix (b₁ b₂ ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![b₁, 0], ![b₂ * ρ, b₂ * √(1 - ρ ^ 2)]]

/-- Bivariate correlation scale matrix `L * Lᵀ = [[b₁², b₁b₂ρ], [b₁b₂ρ, b₂²]]`. -/
def lscCovMatrix (b₁ b₂ ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![b₁ ^ 2, b₁ * b₂ * ρ], ![b₁ * b₂ * ρ, b₂ ^ 2]]

/-- `lscScaleLinMatrix` factors `lscCovMatrix = L * Lᵀ` when `ρ ∈ (-1, 1)`. -/
theorem lscScaleLinMatrix_mul_transpose (b₁ b₂ : ℝ) {ρ : ℝ} (hρ : ρ ∈ Ioo (-1 : ℝ) 1) :
    lscScaleLinMatrix b₁ b₂ ρ * (lscScaleLinMatrix b₁ b₂ ρ)ᵀ = lscCovMatrix b₁ b₂ ρ := by
  have h1ρ : 0 ≤ 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  have h22 : (b₂ * ρ) * (b₂ * ρ) + (b₂ * √(1 - ρ ^ 2)) * (b₂ * √(1 - ρ ^ 2)) = b₂ ^ 2 := by
    calc (b₂ * ρ) * (b₂ * ρ) + (b₂ * √(1 - ρ ^ 2)) * (b₂ * √(1 - ρ ^ 2))
        = b₂ ^ 2 * ρ ^ 2 + b₂ ^ 2 * (√(1 - ρ ^ 2) ^ 2) := by ring
      _ = b₂ ^ 2 * ρ ^ 2 + b₂ ^ 2 * (1 - ρ ^ 2) := by rw [Real.sq_sqrt h1ρ]
      _ = b₂ ^ 2 := by ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lscScaleLinMatrix, lscCovMatrix, Matrix.mul_apply, Fin.sum_univ_two, h22] <;>
    ring

/-- `(lscScaleLinMatrix b₁ b₂ ρ).toEuclideanLin x + lscShift a₁ a₂` equals `lscForward`. -/
theorem lscScaleLinMatrix_toEuclideanLin_add (a₁ a₂ b₁ b₂ ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (lscScaleLinMatrix b₁ b₂ ρ).toEuclideanLin x + lscShift a₁ a₂ =
      lscForward a₁ a₂ b₁ b₂ ρ x := by
  ext i
  fin_cases i
  · simp [lscScaleLinMatrix, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two, lscShift_zero]
  · simp [lscScaleLinMatrix, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two, lscShift_one]
    ring

/-- `lscCovMatrix b₁ b₂ ρ` is positive definite whenever `0 < b₁`, `0 < b₂`, and `ρ ∈ (-1, 1)`. -/
theorem posDef_lscCovMatrix {b₁ b₂ ρ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hρ : ρ ∈ Ioo (-1 : ℝ) 1) :
    (lscCovMatrix b₁ b₂ ρ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [lscCovMatrix]
  · intro x hx
    have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
    have hsq_pos : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.mpr h1ρ
    have hqf : star x ⬝ᵥ (lscCovMatrix b₁ b₂ ρ *ᵥ x) =
        (b₁ * x 0 + b₂ * ρ * x 1) ^ 2 + (b₂ * √(1 - ρ ^ 2) * x 1) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, lscCovMatrix, Matrix.of_apply, Fin.sum_univ_two,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial]
      calc x 0 * (b₁ ^ 2 * x 0 + b₁ * b₂ * ρ * x 1) +
              x 1 * (b₁ * b₂ * ρ * x 0 + b₂ ^ 2 * x 1)
          = (b₁ * x 0 + b₂ * ρ * x 1) ^ 2 + b₂ ^ 2 * (1 - ρ ^ 2) * x 1 ^ 2 := by ring
        _ = (b₁ * x 0 + b₂ * ρ * x 1) ^ 2 + b₂ ^ 2 * (√(1 - ρ ^ 2) ^ 2) * x 1 ^ 2 := by
            rw [Real.sq_sqrt h1ρ.le]
        _ = (b₁ * x 0 + b₂ * ρ * x 1) ^ 2 + (b₂ * √(1 - ρ ^ 2) * x 1) ^ 2 := by ring
    rw [hqf]
    by_cases hx1 : x 1 = 0
    · have hx0 : x 0 ≠ 0 := by
        intro h0
        apply hx
        ext i
        fin_cases i
        · exact h0
        · exact hx1
      have hterm0 : 0 < (b₁ * x 0 + b₂ * ρ * x 1) ^ 2 := by
        rw [hx1, mul_zero, add_zero]
        exact sq_pos_of_ne_zero (mul_ne_zero hb₁.ne' hx0)
      linarith [sq_nonneg (b₂ * √(1 - ρ ^ 2) * x 1)]
    · have hterm1 : 0 < (b₂ * √(1 - ρ ^ 2) * x 1) ^ 2 :=
        sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero hb₂.ne' hsq_pos.ne') hx1)
      linarith [sq_nonneg (b₁ * x 0 + b₂ * ρ * x 1)]

/-- **Elliptical Bivariate Cauchy as Multivariate Student-t (`ν = 1`)**:
`cauchyEllipticMeasure a₁ a₂ b₁ b₂ ρ` equals
`multivariateTMeasure (lscShift a₁ a₂) (lscCovMatrix b₁ b₂ ρ) 1`. -/
theorem cauchyEllipticMeasure_eq_multivariateTMeasure (a₁ a₂ : ℝ) {b₁ b₂ ρ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hρ : ρ ∈ Ioo (-1 : ℝ) 1) :
    cauchyEllipticMeasure a₁ a₂ b₁ b₂ ρ =
      multivariateTMeasure (lscShift a₁ a₂) (lscCovMatrix b₁ b₂ ρ) 1 := by
  rw [← map_lscForward_cauchyStdMeasure a₁ a₂ hb₁ hb₂ hρ,
    cauchyStdMeasure_eq_multivariateTMeasure]
  have hfn : lscForward a₁ a₂ b₁ b₂ ρ =
      fun x ↦ (lscScaleLinMatrix b₁ b₂ ρ).toEuclideanLin x + lscShift a₁ a₂ :=
    funext (fun x ↦ (lscScaleLinMatrix_toEuclideanLin_add a₁ a₂ b₁ b₂ ρ x).symm)
  rw [hfn, map_affine_multivariateTMeasure 0 Matrix.PosDef.one.posSemidef 1
    (lscScaleLinMatrix b₁ b₂ ρ) (lscShift a₁ a₂),
    map_zero, zero_add, Matrix.mul_one, lscScaleLinMatrix_mul_transpose b₁ b₂ hρ]

/-- Pointwise density equivalence between `cauchyEllipticPDF` and `multivariateTPDFReal` at
location `(a₁, a₂)`, scale `lscCovMatrix b₁ b₂ ρ`, and degree of freedom `ν = 1`. -/
theorem cauchyEllipticPDF_eq_multivariateTPDFReal (a₁ a₂ : ℝ) {b₁ b₂ ρ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hρ : ρ ∈ Ioo (-1 : ℝ) 1) (x : EuclideanSpace ℝ (Fin 2)) :
    cauchyEllipticPDF a₁ a₂ b₁ b₂ ρ x =
      multivariateTPDFReal (lscShift a₁ a₂) (lscCovMatrix b₁ b₂ ρ) 1 x := by
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  have hS : (lscCovMatrix b₁ b₂ ρ).PosDef := posDef_lscCovMatrix hb₁ hb₂ hρ
  let invCov : Matrix (Fin 2) (Fin 2) ℝ :=
    (1 - ρ ^ 2)⁻¹ • Matrix.of ![![b₁ ^ (-2 : ℤ), -(ρ / (b₁ * b₂))],
      ![-(ρ / (b₁ * b₂)), b₂ ^ (-2 : ℤ)]]
  have hinv_eq : (lscCovMatrix b₁ b₂ ρ) * invCov = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [invCov, lscCovMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp [hb₁.ne', hb₂.ne', h1ρ.ne'] <;>
      ring
  have hinv : (lscCovMatrix b₁ b₂ ρ)⁻¹ = invCov := Matrix.inv_eq_right_inv hinv_eq
  have hdet : (lscCovMatrix b₁ b₂ ρ).det = (b₁ * b₂ * √(1 - ρ ^ 2)) ^ 2 := by
    rw [Matrix.det_fin_two]
    simp only [lscCovMatrix, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    calc b₁ ^ 2 * b₂ ^ 2 - (b₁ * b₂ * ρ) * (b₁ * b₂ * ρ)
        = (b₁ * b₂) ^ 2 * (1 - ρ ^ 2) := by ring
      _ = (b₁ * b₂) ^ 2 * √(1 - ρ ^ 2) ^ 2 := by rw [Real.sq_sqrt h1ρ.le]
      _ = (b₁ * b₂ * √(1 - ρ ^ 2)) ^ 2 := by ring
  have hsqrt_det : √(lscCovMatrix b₁ b₂ ρ).det = b₁ * b₂ * √(1 - ρ ^ 2) := by
    rw [hdet]
    exact Real.sqrt_sq (lscDet_pos hb₁ hb₂ hρ).le
  have hquad : ⟪x - lscShift a₁ a₂,
      (lscCovMatrix b₁ b₂ ρ)⁻¹.toEuclideanLin (x - lscShift a₁ a₂)⟫ =
      ellipticQuadForm a₁ a₂ b₁ b₂ ρ x / (1 - ρ ^ 2) := by
    rw [hinv, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [star_trivial, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, invCov, Matrix.smul_apply, Matrix.of_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, PiLp.sub_apply, lscShift_zero,
      lscShift_one, ellipticQuadForm_def]
    field_simp [hb₁.ne', hb₂.ne', h1ρ.ne']
    ring
  rw [cauchyEllipticPDF_closedForm a₁ a₂ hb₁ hb₂ hρ x,
    multivariateTPDFReal_of_posDef (lscShift a₁ a₂) zero_lt_one hS x,
    Fintype.card_fin, Nat.cast_ofNat, Real.Gamma_one_half_eq, hsqrt_det, hquad]
  have hΓ : Real.Gamma ((1 + (2 : ℝ)) / 2) = √Real.pi / 2 := by
    rw [show (1 + (2 : ℝ)) / 2 = (1 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  have hsqrt_pi : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [hΓ, show ((2 : ℝ) / 2) = 1 by norm_num, Real.rpow_one, one_mul, div_one,
    show -((1 + (2 : ℝ)) / 2) = -(3 : ℝ) / 2 by norm_num]
  congr 1
  field_simp [hb₁.ne', hb₂.ne', (Real.sqrt_pos.mpr h1ρ).ne', Real.pi_pos.ne', hsqrt_pi]

/-- **Section 6 Power-Law Spherical Change of Variables**:
for any exponent `p : ℝ` and measurable domain `D ⊆ ℝ²`, integrating `ω₃ ^ p` over
`Ω = g_⊥⁻¹(D)` on `S²` equals integrating `(x₁² + x₂² + 1) ^ (-(3 + p) / 2)` over `D`. -/
theorem integral_toSphere_rpow_last_gnomonicInv {p : ℝ}
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hD : MeasurableSet D) :
    (IntegrableOn
        (fun ω : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
          ((ω : EuclideanSpace ℝ (Fin 3)) 2) ^ p)
        (gnomonicInv (d := 2) '' D)
        (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere ↔
      IntegrableOn
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0 ^ 2 + x 1 ^ 2 + 1) ^ (-(3 + p) / 2))
        D volume) ∧
    ∫ ω in gnomonicInv (d := 2) '' D, ((ω : EuclideanSpace ℝ (Fin 3)) 2) ^ p
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
      ∫ x in D, (x 0 ^ 2 + x 1 ^ 2 + 1) ^ (-(3 + p) / 2) := by
  have hpoint : ∀ x : EuclideanSpace ℝ (Fin 2),
      gnomonicJacobian 2 x • ((gnomonicInv (d := 2) x : EuclideanSpace ℝ (Fin 3)) 2) ^ p =
        (x 0 ^ 2 + x 1 ^ 2 + 1) ^ (-(3 + p) / 2) := fun x ↦ by
    have hpos : 0 < x 0 ^ 2 + x 1 ^ 2 + 1 := by positivity
    have hsq : ‖x‖ ^ 2 + 1 = x 0 ^ 2 + x 1 ^ 2 + 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs]
    have hjac : gnomonicJacobian 2 x = (x 0 ^ 2 + x 1 ^ 2 + 1) ^ (-(3 : ℝ) / 2) := by
      rw [gnomonicJacobian_def, Nat.cast_ofNat, hsq]
      norm_num
    have hlast : (gnomonicInv (d := 2) x : EuclideanSpace ℝ (Fin 3)) 2 =
        (x 0 ^ 2 + x 1 ^ 2 + 1) ^ (-(1 / 2 : ℝ)) := by
      rw [coe_gnomonicInv, show (2 : Fin 3) = Fin.last 2 from rfl, gnomonicInvVec_last,
        norm_planePoint_two, Real.sqrt_eq_rpow, Real.rpow_neg hpos.le]
    rw [smul_eq_mul, hjac, hlast, ← Real.rpow_mul hpos.le, ← Real.rpow_add hpos]
    congr 1
    ring
  have hint := integrableOn_image_gnomonicInv_iff hD
    (fun ω : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      ((ω : EuclideanSpace ℝ (Fin 3)) 2) ^ p)
  have heq := setIntegral_image_gnomonicInv hD
    (fun ω : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      ((ω : EuclideanSpace ℝ (Fin 3)) 2) ^ p)
  simp_rw [hpoint] at hint heq
  exact ⟨hint, heq⟩

/-- **Section 6 Repaired Student-t Directional Identity (`ν` degrees of freedom)**:
weighting `dω` on `Ω = g_⊥⁻¹(D)` by `ω₃ ^ (ν - 1)` produces the Student-$t$ power-law kernel
`(x₁² + x₂² + 1) ^ (-(2 + ν) / 2)` on `D`. -/
theorem integral_toSphere_rpow_nu_sub_one_eq_studentKernel {ν : ℝ}
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hD : MeasurableSet D) :
    ∫ ω in gnomonicInv (d := 2) '' D, ((ω : EuclideanSpace ℝ (Fin 3)) 2) ^ (ν - 1)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
      ∫ x in D, (x 0 ^ 2 + x 1 ^ 2 + 1) ^ (-(2 + ν) / 2) := by
  have h := (integral_toSphere_rpow_last_gnomonicInv (p := ν - 1) hD).2
  rwa [show -(3 + (ν - 1)) / 2 = -(2 + ν) / 2 by ring] at h

/-- Weighting `dω` on `Ω = g_⊥⁻¹(D)` by `ω₃ ^ ν` yields `(x₁² + x₂² + 1) ^ (-(3 + ν) / 2)`
(cf. Section 6 note in `README.md` `## Formalization Notes`). -/
theorem integral_toSphere_rpow_nu_eq_shiftedKernel {ν : ℝ}
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hD : MeasurableSet D) :
    ∫ ω in gnomonicInv (d := 2) '' D, ((ω : EuclideanSpace ℝ (Fin 3)) 2) ^ ν
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
      ∫ x in D, (x 0 ^ 2 + x 1 ^ 2 + 1) ^ (-(3 + ν) / 2) :=
  (integral_toSphere_rpow_last_gnomonicInv (p := ν) hD).2

/-- Exact identification of the bivariate unscaled Student-$t$ probability measure
`multivariateTMeasure 0 (ν⁻¹ • 1) ν` on any measurable domain `D ⊆ ℝ²` as the normalized directional
integral of `(ν / (2π)) * ω₃ ^ (ν - 1)` over `g_⊥⁻¹(D) ⊆ S²` (`0 < ν`). -/
theorem integral_toSphere_studentKernel_eq_multivariateTPDFReal {ν : ℝ} (hν : 0 < ν)
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hD : MeasurableSet D) :
    ∫ ω in gnomonicInv (d := 2) '' D, (ν / (2 * Real.pi)) *
          ((ω : EuclideanSpace ℝ (Fin 3)) 2) ^ (ν - 1)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
      ∫ x in D, multivariateTPDFReal (0 : EuclideanSpace ℝ (Fin 2))
          (ν⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ν x := by
  have hS : (ν⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (inv_pos.mpr hν)
  have hpdf : ∀ x : EuclideanSpace ℝ (Fin 2),
      multivariateTPDFReal (0 : EuclideanSpace ℝ (Fin 2))
          (ν⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ν x =
        (ν / (2 * Real.pi)) * (x 0 ^ 2 + x 1 ^ 2 + 1) ^ (-(2 + ν) / 2) := fun x ↦ by
    rw [multivariateTPDFReal_of_posDef 0 hν hS x, Fintype.card_fin, Nat.cast_ofNat]
    have hdet : (ν⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = ν⁻¹ ^ 2 := by
      simp
    have hsqrt : √(ν⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = ν⁻¹ := by
      rw [hdet, Real.sqrt_sq (inv_pos.mpr hν).le]
    have hinv : (ν⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ = ν • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      apply Matrix.inv_eq_right_inv
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hν.ne',
        one_smul]
    have hlin : (ν • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin (x - 0) = ν • x := by
      simp only [map_smul, Matrix.toLpLin_one, LinearMap.smul_apply, LinearMap.id_apply, sub_zero]
    have hquad : ⟪x - 0, (ν⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹.toEuclideanLin (x - 0)⟫ / ν =
        x 0 ^ 2 + x 1 ^ 2 := by
      rw [hinv, hlin, sub_zero, real_inner_smul_right, real_inner_self_eq_norm_sq,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      field_simp [hν.ne']
    have hΓ : Real.Gamma ((ν + 2) / 2) = (ν / 2) * Real.Gamma (ν / 2) := by
      rw [show (ν + 2) / 2 = ν / 2 + 1 by ring, Real.Gamma_add_one (by positivity)]
    have hΓ_ne : Real.Gamma (ν / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    rw [hsqrt, hquad, hΓ, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one,
      show 1 + (x 0 ^ 2 + x 1 ^ 2) = x 0 ^ 2 + x 1 ^ 2 + 1 by ring,
      show -((ν + 2) / 2) = -(2 + ν) / 2 by ring]
    congr 1
    field_simp [hν.ne', Real.pi_pos.ne', hΓ_ne]
  simp_rw [hpdf, integral_const_mul,
    integral_toSphere_rpow_nu_sub_one_eq_studentKernel (ν := ν) hD]

end StudentDistributions

end

end Papers.arxiv_1909_07605

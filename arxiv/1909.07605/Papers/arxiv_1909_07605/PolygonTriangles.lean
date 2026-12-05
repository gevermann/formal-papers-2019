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

public import PaperLib.Geometry.Polygon.OrientedArea
public import Papers.arxiv_1909_07605.EllipticalCauchy

import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Polygonal LSC Automorphisms and Spherical Triangle Correspondence

This module formalizes the affine polygon automorphism property and the spherical triangle
correspondence from Section 5 of the paper:

* `Papers.arxiv_1909_07605.enclosedRegion_map_continuousAffineEquiv`,
  `Papers.arxiv_1909_07605.enclosedRegion_map_lscForward`,
  `Papers.arxiv_1909_07605.enclosedRegion_map_lscInverse`,
  `Papers.arxiv_1909_07605.isSimple_map_lscForward_iff`: location-scale-correlation maps act as
  automorphisms on simple planar polygons and commute with Jordan enclosed regions.
* `Papers.arxiv_1909_07605.gnomonicInvFDeriv_sub`,
  `Papers.arxiv_1909_07605.angle_gnomonicInvFDeriv_sub`: tangent ray alignment of
  `gnomonicInvFDeriv` along planar chords with intrinsic great-circle directions on $S^2$.
* `Papers.arxiv_1909_07605.linearIndependent_gnomonicInv_triangle`,
  `Papers.arxiv_1909_07605.mem_sphericalTriangle_iff_pos_coords`,
  `Papers.arxiv_1909_07605.gnomonicInv_image_interior_triangle`,
  `Papers.arxiv_1909_07605.toSphere_volume_image_gnomonicInv_triangle`,
  `Papers.arxiv_1909_07605.integral_triangle_cauchyStd`,
  `Papers.arxiv_1909_07605.integral_triangle_cauchyElliptic`,
  `Papers.arxiv_1909_07605.cauchyElliptic_triangle_simulation_hasLaw`: exact correspondence
  between Euclidean triangles in $\mathbb{R}^2$ and spherical triangles on $S^2$, yielding
  Girard's normalized excess formula $(2\pi)^{-1}(\sum_{n=1}^3 A_n - \pi)$ and positive witness
  `rightUnitTriangle`.

## Source correspondence

* Section 5 (Variate Simulation, Polygonal Integration / Eq. (20) for triangles,
  Location-Scale-Correlation Generalization): all declarations below.

## Formalization notes

* Section 5 Eq. (20) omits the factor $(2\pi)^{-1}$ relative to Section 3 Eqs. (9)–(10); see
  `Papers.arxiv_1909_07605.Errata` and `README.md` (`## Formalization Notes`). Here the normalized
  factor $(2\pi)^{-1}$ is included in `integral_triangle_cauchyStd` and
  `integral_triangle_cauchyElliptic`.
-/

@[expose] public section

namespace Papers.arxiv_1909_07605

noncomputable section

open EuclideanGeometry MeasureTheory Measure Metric ProbabilityTheory Set
open scoped ENNReal Matrix ProbabilityTheory RealInnerProductSpace

section LSCAutomorphismOnPolygons

private lemma isBounded_image_continuousAffineEquiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃ᴬ[ℝ] F) {s : Set E} (hs : Bornology.IsBounded s) :
    Bornology.IsBounded (e '' s) := by
  let g : E →L[ℝ] F :=
    ⟨e.linear.toLinearMap, e.linear.toLinearMap.continuous_of_finiteDimensional⟩
  have he : ∀ x : E, e x = g x + e 0 := fun x ↦ by
    have h0 := (e : E ≃ᵃ[ℝ] F).map_vadd 0 x
    simpa [g, vadd_eq_add, add_comm] using h0
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : E)).mp hs
  refine Metric.isBounded_iff_subset_closedBall (c := (0 : F)).mpr ⟨‖g‖ * R + ‖e 0‖, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, he x]
  have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
  calc ‖g x + e 0‖
      ≤ ‖g x‖ + ‖e 0‖ := norm_add_le _ _
    _ ≤ ‖g‖ * ‖x‖ + ‖e 0‖ := add_le_add (g.le_opNorm x) le_rfl
    _ ≤ ‖g‖ * R + ‖e 0‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hxR (norm_nonneg g)) le_rfl

private lemma continuousAffineEquiv_isBounded_image_iff {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (e : E ≃ᴬ[ℝ] F) (s : Set E) : Bornology.IsBounded (e '' s) ↔ Bornology.IsBounded s :=
  ⟨fun hb ↦ by
    have hb' := isBounded_image_continuousAffineEquiv e.symm hb
    rwa [← Set.image_comp, show e.symm ∘ e = id from funext e.symm_apply_apply,
      Set.image_id] at hb',
   isBounded_image_continuousAffineEquiv e⟩

private lemma homeomorph_image_connectedComponentIn {E F : Type*}
    [TopologicalSpace E] [TopologicalSpace F]
    (h : E ≃ₜ F) (K : Set E) (x : E) :
    h '' connectedComponentIn Kᶜ x = connectedComponentIn (h '' K)ᶜ (h x) := by
  by_cases hx : x ∈ Kᶜ
  · have hsub1 : h '' connectedComponentIn Kᶜ x ⊆ (h '' K)ᶜ := by
      rintro _ ⟨y, hy, rfl⟩ ⟨z, hzK, hze⟩
      exact connectedComponentIn_subset Kᶜ x hy (h.injective hze ▸ hzK)
    have hsub2 : h.symm '' connectedComponentIn (h '' K)ᶜ (h x) ⊆ Kᶜ := by
      rintro _ ⟨y, hy, rfl⟩ hK
      exact connectedComponentIn_subset (h '' K)ᶜ (h x) hy
        ⟨h.symm y, hK, h.apply_symm_apply y⟩
    refine Subset.antisymm ?_ ?_
    · have hpc : IsPreconnected (h '' connectedComponentIn Kᶜ x) :=
        (isPreconnected_connectedComponentIn (F := Kᶜ) (x := x)).image h
          h.continuous.continuousOn
      exact hpc.subset_connectedComponentIn ⟨x, mem_connectedComponentIn hx, rfl⟩ hsub1
    · intro y hy
      have hy' : h.symm y ∈ connectedComponentIn Kᶜ x := by
        have hpc : IsPreconnected (h.symm '' connectedComponentIn (h '' K)ᶜ (h x)) :=
          (isPreconnected_connectedComponentIn (F := (h '' K)ᶜ) (x := h x)).image h.symm
            h.symm.continuous.continuousOn
        refine hpc.subset_connectedComponentIn ?_ hsub2 ⟨y, hy, rfl⟩
        refine ⟨h x, mem_connectedComponentIn fun hm ↦ hx ?_, h.symm_apply_apply x⟩
        rcases hm with ⟨z, hzK, hzx⟩
        exact h.injective hzx ▸ hzK
      exact ⟨h.symm y, hy', h.apply_symm_apply y⟩
  · have hxc : x ∈ K := not_not.mp hx
    have hxe : h x ∈ h '' K := ⟨x, hxc, rfl⟩
    have hnot : h x ∉ (h '' K)ᶜ := fun hm ↦ hm hxe
    rw [connectedComponentIn_eq_empty hx, Set.image_empty, connectedComponentIn_eq_empty hnot]

private lemma filledHull_image_continuousAffineEquiv (e : ℂ ≃ᴬ[ℝ] ℂ) (K : Set ℂ) :
    TauCeti.filledHull (e '' K) = e '' TauCeti.filledHull K := by
  ext z
  simp only [TauCeti.mem_filledHull_iff, Set.mem_image]
  have himg : ∀ x : ℂ, (e : ℂ → ℂ) '' connectedComponentIn Kᶜ x =
      connectedComponentIn ((e : ℂ → ℂ) '' K)ᶜ (e x) :=
    homeomorph_image_connectedComponentIn e.toHomeomorph K
  constructor
  · intro hz
    refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
    rw [← continuousAffineEquiv_isBounded_image_iff e, himg, e.apply_symm_apply z]
    exact hz
  · rintro ⟨x, hx, rfl⟩
    rw [← himg x]
    exact (continuousAffineEquiv_isBounded_image_iff e _).mpr hx

/-- Any continuous affine equivalence `e : ℝ² ≃ᴬ[ℝ] ℝ²` commutes with `Polygon.enclosedRegion`. -/
theorem enclosedRegion_map_continuousAffineEquiv {n : ℕ}
    (e : EuclideanSpace ℝ (Fin 2) ≃ᴬ[ℝ] EuclideanSpace ℝ (Fin 2))
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    (poly.map (e : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))).enclosedRegion =
      e '' poly.enclosedRegion := by
  let p2C : EuclideanSpace ℝ (Fin 2) ≃ᴬ[ℝ] ℂ :=
    planeToComplexL2.toContinuousLinearEquiv.toContinuousAffineEquiv
  let eC : ℂ ≃ᴬ[ℝ] ℂ := p2C.symm.trans (e.trans p2C)
  have heC_map : ∀ x : EuclideanSpace ℝ (Fin 2),
      eC (planeToComplexL2 x) = planeToComplexL2 (e x) := fun x ↦ by
    change p2C (e (p2C.symm (p2C x))) = p2C (e x)
    rw [p2C.symm_apply_apply]
  have hpolyC : (poly.map (e : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))).map
      planeToComplexL2 = (poly.map planeToComplexL2).map (eC : ℂ →ᵃ[ℝ] ℂ) := by
    ext i
    simp [heC_map]
  have hcoeC : (⇑(eC : ℂ →ᵃ[ℝ] ℂ)) = ⇑eC := rfl
  rw [Polygon.enclosedRegion_eq_preimage_filledHull, hpolyC,
    Polygon.boundary_map (R := ℝ) (eC : ℂ →ᵃ[ℝ] ℂ), hcoeC,
    filledHull_image_continuousAffineEquiv eC,
    Polygon.enclosedRegion_eq_preimage_filledHull]
  ext y
  simp only [Set.mem_preimage, Set.mem_image]
  constructor
  · rintro ⟨z, hz, hzy⟩
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    have hzx : planeToComplexL2 (e.symm y) = z := by
      apply eC.injective
      rw [heC_map, e.apply_symm_apply y, hzy]
    rwa [hzx]
  · rintro ⟨x, hx, rfl⟩
    exact ⟨planeToComplexL2 x, hx, heC_map x⟩

/-- Forward LSC transformation preserves and reflects `Polygon.IsSimple`. -/
theorem isSimple_map_lscForward_iff {n : ℕ} (a₁ a₂ : ℝ) {b₁ b₂ ρ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hρ : ρ ∈ Ioo (-1 : ℝ) 1)
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    (poly.map (lscForwardAffineEquiv a₁ a₂ hb₁ hb₂ hρ :
        EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))).IsSimple ℝ ↔
      poly.IsSimple ℝ :=
  Polygon.isSimple_map_iff (lscForwardAffineEquiv a₁ a₂ hb₁ hb₂ hρ).injective

/-- Inverse LSC transformation preserves and reflects `Polygon.IsSimple`. -/
theorem isSimple_map_lscInverse_iff {n : ℕ} (a₁ a₂ : ℝ) {b₁ b₂ ρ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hρ : ρ ∈ Ioo (-1 : ℝ) 1)
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    (poly.map (lscForwardAffineEquiv a₁ a₂ hb₁ hb₂ hρ).symm.toAffineMap).IsSimple ℝ ↔
      poly.IsSimple ℝ :=
  Polygon.isSimple_map_iff (lscForwardAffineEquiv a₁ a₂ hb₁ hb₂ hρ).symm.injective

/-- **Section 5 LSC polygon automorphism (forward)**: `g_ℰ` maps `poly.enclosedRegion` to
the enclosed region of the mapped polygon. -/
theorem enclosedRegion_map_lscForward {n : ℕ} (a₁ a₂ : ℝ) {b₁ b₂ ρ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hρ : ρ ∈ Ioo (-1 : ℝ) 1)
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    (poly.map (lscForwardAffineEquiv a₁ a₂ hb₁ hb₂ hρ :
        EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))).enclosedRegion =
      lscForward a₁ a₂ b₁ b₂ ρ '' poly.enclosedRegion := by
  have h := enclosedRegion_map_continuousAffineEquiv
    (lscForwardContinuousAffineEquiv a₁ a₂ hb₁ hb₂ hρ) poly
  simpa [coe_lscForwardContinuousAffineEquiv] using h

/-- **Section 5 LSC polygon automorphism (inverse)**: `g_ℰ⁻¹` maps `poly.enclosedRegion` to
the enclosed region of the inverse-mapped polygon. -/
theorem enclosedRegion_map_lscInverse {n : ℕ} (a₁ a₂ : ℝ) {b₁ b₂ ρ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hρ : ρ ∈ Ioo (-1 : ℝ) 1)
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    (poly.map (lscForwardAffineEquiv a₁ a₂ hb₁ hb₂ hρ).symm.toAffineMap).enclosedRegion =
      lscInverse a₁ a₂ b₁ b₂ ρ '' poly.enclosedRegion := by
  have h := enclosedRegion_map_continuousAffineEquiv
    (lscForwardContinuousAffineEquiv a₁ a₂ hb₁ hb₂ hρ).symm poly
  simpa [coe_symm_lscForwardContinuousAffineEquiv] using h

/-- Every polygon's `enclosedRegion` is Borel measurable in `ℝ²`. -/
theorem measurableSet_enclosedRegion {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    MeasurableSet poly.enclosedRegion :=
  poly.isClosed_enclosedRegion.measurableSet

/-- Joint non-vacuity for simple polygonal conditioning: the enclosed region of any simple
nonempty polygon has strictly positive Lebesgue area, Cauchy probability mass, spherical image
area, and uniform sphere measure. -/
theorem isSimple_enclosedRegion_measure_pos {n : ℕ} [NeZero n]
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} (hS : poly.IsSimple ℝ) :
    0 < volume poly.enclosedRegion ∧
    0 < cauchyStdMeasure poly.enclosedRegion ∧
    0 < (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
        (gnomonicInv (d := 2) '' poly.enclosedRegion) ∧
    0 < TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))
        (gnomonicInv (d := 2) '' poly.enclosedRegion) := by
  have hvol_real : 0 < volume.real poly.enclosedRegion := hS.measureReal_enclosedRegion_pos
  have hvol_ne0 : volume poly.enclosedRegion ≠ 0 := by
    intro h0
    rw [measureReal_def, h0, ENNReal.toReal_zero] at hvol_real
    exact lt_irrefl 0 hvol_real
  have hvol_pos : 0 < volume poly.enclosedRegion := pos_iff_ne_zero.mpr hvol_ne0
  have hcauchy_pos : 0 < cauchyStdMeasure poly.enclosedRegion := by
    refine pos_iff_ne_zero.mpr fun hc0 ↦ ?_
    rw [cauchyStdMeasure_def, cauchyNDMeasure_def,
      withDensity_apply _ (measurableSet_enclosedRegion poly),
      lintegral_eq_zero_iff (measurable_cauchyNDPDF 2).ennreal_ofReal] at hc0
    have hrestrict_ne : volume.restrict poly.enclosedRegion ≠ 0 := by
      intro hr0
      exact hvol_ne0 (by
        rw [← Measure.restrict_apply_univ poly.enclosedRegion, hr0, FunLike.coe_zero,
          Pi.zero_apply])
    have hnb : Filter.NeBot (ae (volume.restrict poly.enclosedRegion)) :=
      ae_neBot.mpr hrestrict_ne
    obtain ⟨x, hx⟩ := @Filter.Eventually.exists _ _ _ hnb hc0
    have hpos_x : 0 < ENNReal.ofReal (cauchyNDPDF 2 x) :=
      ENNReal.ofReal_pos.mpr (cauchyNDPDF_pos 2 x)
    exact hpos_x.ne' hx
  have hsphere_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
      (gnomonicInv (d := 2) '' poly.enclosedRegion) := by
    by_contra hle
    have hs0 : (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
        (gnomonicInv (d := 2) '' poly.enclosedRegion) = 0 :=
      le_antisymm (not_lt.mp hle) (by positivity)
    have hca := cauchyStdMeasure_apply (measurableSet_enclosedRegion poly)
    rw [hs0, mul_zero] at hca
    exact hcauchy_pos.ne' hca
  have hunif_pos : 0 < TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))
      (gnomonicInv (d := 2) '' poly.enclosedRegion) := by
    rw [TauCeti.Probability.uniformSphereMeasure_def, _root_.smul_apply, smul_eq_mul,
      InnerProductGeometry.toSphere_volume_univ_fin3]
    exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top) hsphere_pos.ne'
  exact ⟨hvol_pos, hcauchy_pos, hsphere_pos, hunif_pos⟩

end LSCAutomorphismOnPolygons

section GnomonicTangentRays

/-- Inner product in the hyperplane `ℝ^d × {1}` satisfies `⟪planePoint p, planePoint q⟫ =
⟪p, q⟫ + 1`. -/
theorem inner_planePoint_planePoint {d : ℕ} (p q : EuclideanSpace ℝ (Fin d)) :
    ⟪planePoint p, planePoint q⟫ = ⟪p, q⟫ + 1 := by
  rw [planePoint_def, planePoint_def, inner_add_left, inner_add_right, inner_add_right,
    inner_planeLinearEmb, inner_planeLinearEmb_northPole, inner_northPole_planeLinearEmb,
    real_inner_self_eq_norm_sq, norm_northPole]
  ring

/-- **Tangent-ray identity for gnomonic projection**: for every `p, q : EuclideanSpace ℝ (Fin d)`,
`gnomonicInvFDeriv d p (q - p)` is a strictly positive scalar multiple of the spherical
great-circle tangent vector `(gnomonicInv q).1 - ⟪(gnomonicInv p).1, (gnomonicInv q).1⟫ •
(gnomonicInv p).1`. -/
theorem gnomonicInvFDeriv_sub {d : ℕ} (p q : EuclideanSpace ℝ (Fin d)) :
    gnomonicInvFDeriv d p (q - p) =
      (‖planePoint q‖ / ‖planePoint p‖) •
        ((gnomonicInv q).1 -
          ⟪(gnomonicInv p).1, (gnomonicInv q).1⟫ • (gnomonicInv p).1) := by
  have hp : 0 < ‖planePoint p‖ := lt_of_lt_of_le zero_lt_one (one_le_norm_planePoint p)
  have hq : 0 < ‖planePoint q‖ := lt_of_lt_of_le zero_lt_one (one_le_norm_planePoint q)
  have hpl : planeLinearEmb d (q - p) = planePoint q - planePoint p := by
    rw [map_sub, planePoint_def, planePoint_def]
    abel
  have hinn : ⟪p, q - p⟫ = ⟪planePoint p, planePoint q⟫ - ‖planePoint p‖ ^ 2 := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq, inner_planePoint_planePoint,
      norm_sq_planePoint]
    ring
  have hc1 : (‖planePoint q‖ / ‖planePoint p‖) * ‖planePoint q‖⁻¹ = ‖planePoint p‖⁻¹ := by
    field_simp [hp.ne', hq.ne']
  have hc2 : (‖planePoint q‖ / ‖planePoint p‖) *
      (⟪(gnomonicInv p).1, (gnomonicInv q).1⟫ * ‖planePoint p‖⁻¹) =
      (‖planePoint p‖ ^ 3)⁻¹ * ⟪planePoint p, planePoint q⟫ := by
    rw [coe_gnomonicInv, coe_gnomonicInv, gnomonicInvVec_def, gnomonicInvVec_def,
      real_inner_smul_left, real_inner_smul_right]
    field_simp [hp.ne', hq.ne']
  rw [gnomonicInvFDeriv_apply, hpl, hinn, sub_smul, smul_sub, smul_sub]
  simp only [coe_gnomonicInv, gnomonicInvVec_def, smul_sub, smul_smul, hc1]
  have hc2' : ‖planePoint q‖ / ‖planePoint p‖ *
      (⟪‖planePoint p‖⁻¹ • planePoint p, ‖planePoint q‖⁻¹ • planePoint q⟫ *
        ‖planePoint p‖⁻¹) =
      (‖planePoint p‖ ^ 3)⁻¹ * ⟪planePoint p, planePoint q⟫ := by
    rw [← gnomonicInvVec_def, ← gnomonicInvVec_def, ← coe_gnomonicInv p, ← coe_gnomonicInv q]
    exact hc2
  rw [hc2']
  have hcancel :
      (‖planePoint p‖ ^ 3)⁻¹ * ‖planePoint p‖ ^ 2 = ‖planePoint p‖⁻¹ := by
    field_simp [hp.ne']
  rw [hcancel]
  abel

/-- Intrinsic spherical vertex angle `sphericalAngle (gnomonicInv a) (gnomonicInv p)
(gnomonicInv c)` equals the Euclidean angle between the tangent rays `gnomonicInvFDeriv d p (a - p)`
and `gnomonicInvFDeriv d p (c - p)`. -/
theorem angle_gnomonicInvFDeriv_sub {d : ℕ} (a p c : EuclideanSpace ℝ (Fin d)) :
    InnerProductGeometry.angle
        (gnomonicInvFDeriv d p (a - p)) (gnomonicInvFDeriv d p (c - p)) =
      InnerProductGeometry.sphericalAngle (gnomonicInv a) (gnomonicInv p) (gnomonicInv c) := by
  have hp : 0 < ‖planePoint p‖ := lt_of_lt_of_le zero_lt_one (one_le_norm_planePoint p)
  have ha : 0 < ‖planePoint a‖ := lt_of_lt_of_le zero_lt_one (one_le_norm_planePoint a)
  have hc : 0 < ‖planePoint c‖ := lt_of_lt_of_le zero_lt_one (one_le_norm_planePoint c)
  rw [gnomonicInvFDeriv_sub p a, gnomonicInvFDeriv_sub p c,
    InnerProductGeometry.angle_smul_left_of_pos _ _ (div_pos ha hp),
    InnerProductGeometry.angle_smul_right_of_pos _ _ (div_pos hc hp),
    InnerProductGeometry.sphericalAngle_def]

end GnomonicTangentRays

section SphericalTriangleCorrespondence

private lemma planePoint_sum_smul {d : ℕ} {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw : ∑ i ∈ s, w i = 1) (p : ι → EuclideanSpace ℝ (Fin d)) :
    planePoint (∑ i ∈ s, w i • p i) = ∑ i ∈ s, w i • planePoint (p i) := by
  simp only [planePoint_def, _root_.map_sum, _root_.map_smul, smul_add,
    Finset.sum_add_distrib, ← Finset.sum_smul, hw, one_smul]

private lemma inner_toLp_eq_dotProduct (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫ = u.ofLp ⬝ᵥ v.ofLp := by
  rw [PiLp.inner_apply, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]

private lemma linearIndependent_fin3_triple_product {a b c : EuclideanSpace ℝ (Fin 3)}
    (hli : LinearIndependent ℝ ![a, b, c]) :
    ⟪a, WithLp.toLp 2 (b.ofLp ⨯₃ c.ofLp)⟫ ≠ 0 := by
  intro h0
  let w : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (b.ofLp ⨯₃ c.ofLp)
  have hw_orth : w ∈ (Submodule.span ℝ (Set.range ![a, b, c]))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    refine Submodule.span_induction (fun y ⟨i, hi⟩ ↦ ?_) (by simp)
      (fun _ _ _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
      (fun _ _ _ hx ↦ by rw [real_inner_smul_left, hx, mul_zero]) hu
    subst hi
    fin_cases i
    · exact h0
    · rw [inner_toLp_eq_dotProduct]; exact dot_self_cross b.ofLp c.ofLp
    · rw [inner_toLp_eq_dotProduct]; exact dot_cross_self b.ofLp c.ofLp
  have htop : Submodule.span ℝ (Set.range ![a, b, c]) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank (by simp)
  rw [htop, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hw_orth
  have hli2 : LinearIndependent ℝ ![b.ofLp, c.ofLp] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hsum : ∑ j : Fin 3, ![0, g 0, g 1] j • ![a, b, c] j = 0 := by
      ext k
      simpa [Fin.sum_univ_three, Fin.sum_univ_two] using congrFun hg k
    have hfull := Fintype.linearIndependent_iff.mp hli ![0, g 0, g 1] hsum
    fin_cases i
    · exact hfull 1
    · exact hfull 2
  exact (crossProduct_ne_zero_iff_linearIndependent.mpr hli2)
    (show b.ofLp ⨯₃ c.ofLp = 0 from congrArg WithLp.ofLp hw_orth)

/-- For any Euclidean triangle `t` in `ℝ²`, the inverse gnomonic images of its three vertices are
linearly independent in `ℝ³`. -/
theorem linearIndependent_gnomonicInv_triangle
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    LinearIndependent ℝ
      ![(gnomonicInv (t.points 0)).1, (gnomonicInv (t.points 1)).1,
        (gnomonicInv (t.points 2)).1] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let c : Fin 3 → ℝ := fun i ↦ g i * ‖planePoint (t.points i)‖⁻¹
  have hc_sum_vec : ∑ i : Fin 3, c i • planePoint (t.points i) = 0 := by
    simpa [c, Fin.sum_univ_three, gnomonicInvVec_def, smul_smul] using hg
  have hc_sum_last : ∑ i : Fin 3, c i = 0 := by
    have hlast := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v (Fin.last 2)) hc_sum_vec
    rw [Fin.sum_univ_three] at hlast
    simpa only [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      planePoint_last, mul_one, PiLp.zero_apply] using hlast
  have hc_sum_pts : ∑ i : Fin 3, c i • t.points i = 0 := by
    ext j
    have hj := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v j.castSucc) hc_sum_vec
    rw [Fin.sum_univ_three] at hj
    simpa only [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      planePoint_castSucc, PiLp.zero_apply] using hj
  have hlin := (affineIndependent_iff_linearIndependent_vsub ℝ t.points 0).mp t.independent
  have hc_vsub : c 1 • (t.points 1 -ᵥ t.points 0) + c 2 • (t.points 2 -ᵥ t.points 0) = 0 := by
    have h0 : c 0 = -(c 1 + c 2) := by
      have hs := hc_sum_last
      rw [Fin.sum_univ_three] at hs
      linarith
    rw [Fin.sum_univ_three, h0] at hc_sum_pts
    simp only [vsub_eq_sub, smul_sub]
    rw [← hc_sum_pts]
    module
  have hfin : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) =
      {⟨1, by decide⟩, ⟨2, by decide⟩} := by
    ext ⟨x, hx⟩
    fin_cases x <;> simp at hx ⊢
  have hfull := Fintype.linearIndependent_iff.mp hlin (fun j : {x : Fin 3 // x ≠ 0} ↦ c j.1)
    (by
      rw [hfin, Finset.sum_pair (by decide)]
      simpa using hc_vsub)
  have hc1 : c 1 = 0 := hfull ⟨1, by decide⟩
  have hc2 : c 2 = 0 := hfull ⟨2, by decide⟩
  have hc0 : c 0 = 0 := by
    have hs := hc_sum_last
    rw [Fin.sum_univ_three, hc1, hc2] at hs
    linarith
  intro i
  have hci : c i = 0 := by fin_cases i <;> assumption
  have hnorm_ne : ‖planePoint (t.points i)‖⁻¹ ≠ 0 :=
    (inv_pos.mpr (lt_of_lt_of_le zero_lt_one (one_le_norm_planePoint (t.points i)))).ne'
  exact (mul_eq_zero.mp hci).resolve_right hnorm_ne

private lemma inner_triple_linear_combo (u v w : EuclideanSpace ℝ (Fin 3)) (α β γ : ℝ) :
    ⟪α • u + β • v + γ • w, InnerProductGeometry.sphericalTriangleNormal u v w⟫ =
      α * ⟪u, WithLp.toLp 2 (v.ofLp ⨯₃ w.ofLp)⟫ ^ 2 := by
  have hv_orth : ⟪v, WithLp.toLp 2 (v.ofLp ⨯₃ w.ofLp)⟫ = 0 := by
    rw [inner_toLp_eq_dotProduct]; exact dot_self_cross v.ofLp w.ofLp
  have hw_orth : ⟪w, WithLp.toLp 2 (v.ofLp ⨯₃ w.ofLp)⟫ = 0 := by
    rw [inner_toLp_eq_dotProduct]; exact dot_cross_self v.ofLp w.ofLp
  rw [InnerProductGeometry.sphericalTriangleNormal_def, real_inner_smul_right,
    inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left, hv_orth, hw_orth]
  ring

/-- A unit vector `ω ∈ S²` lies in the open spherical triangle `sphericalTriangle a b c` iff
its unique coordinates in the basis `(a, b, c)` are strictly positive. -/
theorem mem_sphericalTriangle_iff_pos_coords
    {a b c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hli : LinearIndependent ℝ ![a.1, b.1, c.1])
    (ω : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ω ∈ InnerProductGeometry.sphericalTriangle a b c ↔
      ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ ω.1 = α • a.1 + β • b.1 + γ • c.1 := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  let Δ : ℝ := ⟪a.1, WithLp.toLp 2 (b.1.ofLp ⨯₃ c.1.ofLp)⟫
  have hΔ : Δ ≠ 0 := linearIndependent_fin3_triple_product hli
  have hΔ_sq : 0 < Δ ^ 2 := sq_pos_of_ne_zero hΔ
  have htriple : ∀ u v w : E3, ⟪u, WithLp.toLp 2 (v.ofLp ⨯₃ w.ofLp)⟫ =
      ⟪v, WithLp.toLp 2 (w.ofLp ⨯₃ u.ofLp)⟫ := fun u v w ↦ by
    rw [inner_toLp_eq_dotProduct, inner_toLp_eq_dotProduct]
    exact triple_product_permutation u.ofLp v.ofLp w.ofLp
  have hΔb : ⟪b.1, WithLp.toLp 2 (c.1.ofLp ⨯₃ a.1.ofLp)⟫ = Δ := (htriple a.1 b.1 c.1).symm
  have hΔc : ⟪c.1, WithLp.toLp 2 (a.1.ofLp ⨯₃ b.1.ofLp)⟫ = Δ :=
    (htriple b.1 c.1 a.1).symm.trans hΔb
  have heval : ∀ (α β γ : ℝ),
      (0 < ⟪α • a.1 + β • b.1 + γ • c.1,
          InnerProductGeometry.sphericalTriangleNormal a.1 b.1 c.1⟫ ∧
       0 < ⟪α • a.1 + β • b.1 + γ • c.1,
          InnerProductGeometry.sphericalTriangleNormal b.1 c.1 a.1⟫ ∧
       0 < ⟪α • a.1 + β • b.1 + γ • c.1,
          InnerProductGeometry.sphericalTriangleNormal c.1 a.1 b.1⟫) ↔
        0 < α ∧ 0 < β ∧ 0 < γ := fun α β γ ↦ by
    have h1 : ⟪α • a.1 + β • b.1 + γ • c.1,
        InnerProductGeometry.sphericalTriangleNormal a.1 b.1 c.1⟫ = α * Δ ^ 2 :=
      inner_triple_linear_combo a.1 b.1 c.1 α β γ
    have h2 : ⟪α • a.1 + β • b.1 + γ • c.1,
        InnerProductGeometry.sphericalTriangleNormal b.1 c.1 a.1⟫ = β * Δ ^ 2 := by
      rw [show α • a.1 + β • b.1 + γ • c.1 = β • b.1 + γ • c.1 + α • a.1 by abel,
        inner_triple_linear_combo, hΔb]
    have h3 : ⟪α • a.1 + β • b.1 + γ • c.1,
        InnerProductGeometry.sphericalTriangleNormal c.1 a.1 b.1⟫ = γ * Δ ^ 2 := by
      rw [show α • a.1 + β • b.1 + γ • c.1 = γ • c.1 + α • a.1 + β • b.1 by abel,
        inner_triple_linear_combo, hΔc]
    simp only [h1, h2, h3, mul_pos_iff_of_pos_right hΔ_sq]
  rw [InnerProductGeometry.mem_sphericalTriangle_iff]
  constructor
  · intro hω
    have hbasis_top : Submodule.span ℝ (Set.range ![a.1, b.1, c.1]) = ⊤ :=
      hli.span_eq_top_of_card_eq_finrank (by simp)
    let B : Module.Basis (Fin 3) ℝ E3 := Module.Basis.mk hli hbasis_top.ge
    have hB0 : B 0 = a.1 := Module.Basis.mk_apply hli hbasis_top.ge 0
    have hB1 : B 1 = b.1 := Module.Basis.mk_apply hli hbasis_top.ge 1
    have hB2 : B 2 = c.1 := Module.Basis.mk_apply hli hbasis_top.ge 2
    have hω_exp : ω.1 = (B.repr ω.1 0) • a.1 + (B.repr ω.1 1) • b.1 + (B.repr ω.1 2) • c.1 := by
      have hsum := B.sum_repr ω.1
      rw [Fin.sum_univ_three, hB0, hB1, hB2] at hsum
      exact hsum.symm
    have hpos := (heval (B.repr ω.1 0) (B.repr ω.1 1) (B.repr ω.1 2)).mp
      (hω_exp ▸ hω)
    exact ⟨B.repr ω.1 0, B.repr ω.1 1, B.repr ω.1 2, hpos.1, hpos.2.1, hpos.2.2, hω_exp⟩
  · rintro ⟨α, β, γ, hα, hβ, hγ, hω_exp⟩
    rw [hω_exp]
    exact (heval α β γ).mpr ⟨hα, hβ, hγ⟩

/-- **Exact interior triangle correspondence**: `gnomonicInv` maps the Euclidean open interior of
any triangle `t` in `ℝ²` bijectively onto the open spherical triangle formed by its vertex images
on `S²`. -/
theorem gnomonicInv_image_interior_triangle
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    gnomonicInv (d := 2) '' interior (convexHull ℝ (Set.range t.points)) =
      InnerProductGeometry.sphericalTriangle
        (gnomonicInv (t.points 0)) (gnomonicInv (t.points 1)) (gnomonicInv (t.points 2)) := by
  have hli := linearIndependent_gnomonicInv_triangle t
  have hspan_top : affineSpan ℝ (Set.range t.points) = ⊤ :=
    t.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
      (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])
  let b : AffineBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    ⟨t.points, t.independent, hspan_top⟩
  have hint_eq : interior (convexHull ℝ (Set.range t.points)) =
      {x | ∀ i : Fin 3, 0 < b.coord i x} := by
    have hr : Set.range (b : Fin 3 → EuclideanSpace ℝ (Fin 2)) = Set.range t.points := rfl
    rw [← hr, b.interior_convexHull]
  have hr_pos : ∀ i : Fin 3, 0 < ‖planePoint (t.points i)‖ := fun i ↦
    lt_of_lt_of_le zero_lt_one (one_le_norm_planePoint (t.points i))
  ext ω
  simp only [Set.mem_image, hint_eq, Set.mem_ofPred_eq]
  rw [mem_sphericalTriangle_iff_pos_coords hli]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hpx_pos : 0 < ‖planePoint x‖ := lt_of_lt_of_le zero_lt_one (one_le_norm_planePoint x)
    have hx_comb : ∑ i : Fin 3, b.coord i x • t.points i = x := b.linear_combination_coord_eq_self x
    have hp_comb : planePoint x = ∑ i : Fin 3, b.coord i x • planePoint (t.points i) := by
      conv_lhs => rw [← hx_comb]
      exact planePoint_sum_smul Finset.univ (fun i ↦ b.coord i x) (b.sum_coord_apply_eq_one x)
        t.points
    let α := ‖planePoint x‖⁻¹ * b.coord 0 x * ‖planePoint (t.points 0)‖
    let β := ‖planePoint x‖⁻¹ * b.coord 1 x * ‖planePoint (t.points 1)‖
    let γ := ‖planePoint x‖⁻¹ * b.coord 2 x * ‖planePoint (t.points 2)‖
    refine ⟨α, β, γ, mul_pos (mul_pos (inv_pos.mpr hpx_pos) (hx 0)) (hr_pos 0),
      mul_pos (mul_pos (inv_pos.mpr hpx_pos) (hx 1)) (hr_pos 1),
      mul_pos (mul_pos (inv_pos.mpr hpx_pos) (hx 2)) (hr_pos 2), ?_⟩
    have hterm : ∀ i : Fin 3, (‖planePoint x‖⁻¹ * b.coord i x * ‖planePoint (t.points i)‖) •
        (gnomonicInv (t.points i)).1 = (‖planePoint x‖⁻¹ * b.coord i x) • planePoint (t.points i) :=
      fun i ↦ by
        rw [coe_gnomonicInv, gnomonicInvVec_def, smul_smul, mul_assoc,
          mul_inv_cancel₀ (hr_pos i).ne', mul_one]
    change gnomonicInvVec x = α • (gnomonicInv (t.points 0)).1 + β • (gnomonicInv (t.points 1)).1 +
      γ • (gnomonicInv (t.points 2)).1
    dsimp only [α, β, γ]
    rw [hterm 0, hterm 1, hterm 2, gnomonicInvVec_def]
    conv_lhs => arg 2; rw [hp_comb]
    rw [Finset.smul_sum, Fin.sum_univ_three, smul_smul, smul_smul, smul_smul]
  · rintro ⟨α, β, γ, hα, hβ, hγ, hω⟩
    have hlast_pos : 0 < ω.1 (Fin.last 2) := by
      have h0 : 0 < (gnomonicInv (t.points 0)).1 (Fin.last 2) := by
        rw [coe_gnomonicInv, gnomonicInvVec_last]
        exact inv_pos.mpr (hr_pos 0)
      have h1 : 0 < (gnomonicInv (t.points 1)).1 (Fin.last 2) := by
        rw [coe_gnomonicInv, gnomonicInvVec_last]
        exact inv_pos.mpr (hr_pos 1)
      have h2 : 0 < (gnomonicInv (t.points 2)).1 (Fin.last 2) := by
        rw [coe_gnomonicInv, gnomonicInvVec_last]
        exact inv_pos.mpr (hr_pos 2)
      have hvl := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v (Fin.last 2)) hω
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hvl
      rw [hvl]
      positivity
    have hω_hem : ω ∈ openUpperHemisphere 2 := mem_openUpperHemisphere_iff.mpr hlast_pos
    let x := gnomonic ω
    refine ⟨x, fun i ↦ ?_, gnomonicInv_gnomonic_of_mem hω_hem⟩
    let invL : ℝ := (ω.1 (Fin.last 2))⁻¹
    let r : Fin 3 → ℝ := fun k ↦ (![α, β, γ] k) * ‖planePoint (t.points k)‖⁻¹ * invL
    have hr_sum_vec : ∑ k : Fin 3, r k • planePoint (t.points k) = planePoint x := by
      have hplane : planePoint x = invL • ω.1 := gnomonicPlane_eq_smul hlast_pos.ne'
      rw [hplane, hω, smul_add, smul_add, Fin.sum_univ_three]
      simp only [r, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        coe_gnomonicInv, gnomonicInvVec_def, smul_smul]
      congr 1
      · congr 1 <;> [ring_nf; ring_nf]
      · ring_nf
    have hr_sum_one : ∑ k : Fin 3, r k = 1 := by
      have hlast := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v (Fin.last 2)) hr_sum_vec
      rw [Fin.sum_univ_three] at hlast
      simpa only [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        planePoint_last, mul_one] using hlast
    have hx_eq : Finset.univ.affineCombination ℝ b r = x := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hr_sum_one]
      ext j
      have hj := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v j.castSucc) hr_sum_vec
      rw [Fin.sum_univ_three] at hj
      have hbpts : ∀ k : Fin 3, b k = t.points k := fun _ ↦ rfl
      simpa only [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        planePoint_castSucc, hbpts] using hj
    have hcoord : b.coord i x = r i := by
      rw [← hx_eq, b.coord_apply_combination_of_mem (Finset.mem_univ i) hr_sum_one]
    rw [hcoord]
    fin_cases i
    · exact mul_pos (mul_pos hα (inv_pos.mpr (hr_pos 0))) (inv_pos.mpr hlast_pos)
    · exact mul_pos (mul_pos hβ (inv_pos.mpr (hr_pos 1))) (inv_pos.mpr hlast_pos)
    · exact mul_pos (mul_pos hγ (inv_pos.mpr (hr_pos 2))) (inv_pos.mpr hlast_pos)

/-- **Spherical triangle area for planar triangles**: for any nondegenerate triangle `t` in `ℝ²`,
the spherical surface measure of `gnomonicInv '' convexHull ℝ (range t.points)` equals the
spherical triangle excess `sphericalTriangleExcess (gnomonicInv (t 0)) (gnomonicInv (t 1))
(gnomonicInv (t 2))`. -/
theorem toSphere_volume_image_gnomonicInv_triangle
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
        (gnomonicInv (d := 2) '' convexHull ℝ (Set.range t.points)) =
      ENNReal.ofReal (InnerProductGeometry.sphericalTriangleExcess
        (gnomonicInv (t.points 0)) (gnomonicInv (t.points 1)) (gnomonicInv (t.points 2))) := by
  let T := convexHull ℝ (Set.range t.points)
  have hclosed : IsClosed T := ((Set.finite_range t.points).isCompact_convexHull ℝ).isClosed
  have hsplit : T = interior T ∪ frontier T := by
    rw [← closure_eq_interior_union_frontier, hclosed.closure_eq]
  have hfr_zero : (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
      (gnomonicInv (d := 2) '' frontier T) = 0 := by
    rw [toSphere_volume_image_gnomonicInv isClosed_frontier.measurableSet]
    exact setLIntegral_measure_zero (frontier T) _ t.volume_frontier_convexHull_eq_zero
  have hdisj : Disjoint (gnomonicInv (d := 2) '' interior T)
      (gnomonicInv (d := 2) '' frontier T) :=
    (Set.disjoint_image_iff (gnomonicInv_injective 2)).mpr disjoint_interior_frontier
  have hm_fr : MeasurableSet (gnomonicInv (d := 2) '' frontier T) :=
    (measurableEmbedding_gnomonicInv 2).measurableSet_image.mpr isClosed_frontier.measurableSet
  calc (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere (gnomonicInv (d := 2) '' T)
      = (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
          (gnomonicInv (d := 2) '' interior T ∪ gnomonicInv (d := 2) '' frontier T) := by
        rw [← Set.image_union, ← hsplit]
    _ = (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
            (gnomonicInv (d := 2) '' interior T) +
          (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
            (gnomonicInv (d := 2) '' frontier T) :=
        measure_union hdisj hm_fr
    _ = (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
          (gnomonicInv (d := 2) '' interior T) := by
        rw [hfr_zero, add_zero]
    _ = (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
          (InnerProductGeometry.sphericalTriangle
            (gnomonicInv (t.points 0)) (gnomonicInv (t.points 1)) (gnomonicInv (t.points 2))) := by
        rw [gnomonicInv_image_interior_triangle t]
    _ = ENNReal.ofReal (InnerProductGeometry.sphericalTriangleExcess
          (gnomonicInv (t.points 0)) (gnomonicInv (t.points 1)) (gnomonicInv (t.points 2))) :=
        InnerProductGeometry.toSphere_volume_sphericalTriangle
          (linearIndependent_gnomonicInv_triangle t)

/-- **Section 5 Triangle Integration (standard Cauchy, Girard formula)**:
`∫ x in convexHull ℝ (range t.points), cauchyStdPDF x = (2π)⁻¹ * (A₀ + A₁ + A₂ - π)`. -/
theorem integral_triangle_cauchyStd (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    ∫ x in convexHull ℝ (Set.range t.points), cauchyStdPDF x =
      (2 * Real.pi)⁻¹ * InnerProductGeometry.sphericalTriangleExcess
        (gnomonicInv (t.points 0)) (gnomonicInv (t.points 1)) (gnomonicInv (t.points 2)) := by
  have hclosed : IsClosed (convexHull ℝ (Set.range t.points)) :=
    ((Set.finite_range t.points).isCompact_convexHull ℝ).isClosed
  have hstd := (eq_integral_std_result hclosed.measurableSet).2
  have hpos := (InnerProductGeometry.sphericalTriangleExcess_pos
    (linearIndependent_gnomonicInv_triangle t)).le
  rw [hstd, toSphere_volume_image_gnomonicInv_triangle t, ENNReal.toReal_ofReal hpos]

/-- **Section 5 Triangle Integration (elliptical Cauchy)**:
integrating `cauchyEllipticPDF` over `t` equals `(2π)⁻¹ * sphericalTriangleExcess` of the
`g_⊥⁻¹ ∘ g_ℰ⁻¹` vertex images on `S²`. -/
theorem integral_triangle_cauchyElliptic (a₁ a₂ : ℝ) {b₁ b₂ ρ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hρ : ρ ∈ Ioo (-1 : ℝ) 1)
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    let tStd := t.map (lscForwardAffineEquiv a₁ a₂ hb₁ hb₂ hρ).symm.toAffineMap
      (lscForwardAffineEquiv a₁ a₂ hb₁ hb₂ hρ).symm.injective
    ∫ y in convexHull ℝ (Set.range t.points), cauchyEllipticPDF a₁ a₂ b₁ b₂ ρ y =
      (2 * Real.pi)⁻¹ * InnerProductGeometry.sphericalTriangleExcess
        (gnomonicInv (tStd.points 0)) (gnomonicInv (tStd.points 1))
        (gnomonicInv (tStd.points 2)) := by
  intro tStd
  have hclosed : IsClosed (convexHull ℝ (Set.range t.points)) :=
    ((Set.finite_range t.points).isCompact_convexHull ℝ).isClosed
  have himg : lscInverse a₁ a₂ b₁ b₂ ρ '' convexHull ℝ (Set.range t.points) =
      convexHull ℝ (Set.range tStd.points) := by
    let e := (lscForwardAffineEquiv a₁ a₂ hb₁ hb₂ hρ).symm.toAffineMap
    have he_coe : ⇑e = lscInverse a₁ a₂ b₁ b₂ ρ :=
      coe_symm_lscForwardAffineEquiv a₁ a₂ hb₁ hb₂ hρ
    rw [← he_coe, e.image_convexHull, ← Set.range_comp]
    rfl
  rw [(eq_integral_elliptical a₁ a₂ hb₁ hb₂ hρ hclosed.measurableSet).1, himg,
    integral_triangle_cauchyStd tStd]

/-- **Section 5 Triangle Variate Simulation (elliptical Cauchy)**: uniformly sampling the
spherical triangle subtended by `tStd = g_ℰ⁻¹(t)` and projecting via `g_ℰ ∘ g_⊥` simulates
`cauchyEllipticMeasure` conditioned on `t`. -/
theorem cauchyElliptic_triangle_simulation_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (a₁ a₂ : ℝ) {b₁ b₂ ρ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hρ : ρ ∈ Ioo (-1 : ℝ) 1)
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {W : Ω → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hW : HasLaw W
      ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))[|gnomonicInv ''
        (lscInverse a₁ a₂ b₁ b₂ ρ '' convexHull ℝ (Set.range t.points))]) P) :
    HasLaw (fun ω ↦ lscForward a₁ a₂ b₁ b₂ ρ (gnomonic (W ω)))
      ((cauchyEllipticMeasure a₁ a₂ b₁ b₂ ρ)[|convexHull ℝ (Set.range t.points)]) P :=
  cauchyElliptic_truncated_simulation_hasLaw a₁ a₂ hb₁ hb₂ hρ
    ((Set.finite_range t.points).isCompact_convexHull ℝ).isClosed.measurableSet hW

/-- The canonical right unit triangle `(0, 0), (1, 0), (0, 1)` in `EuclideanSpace ℝ (Fin 2)`. -/
def rightUnitTriangle : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ⟨![0, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1], by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 0, Fintype.linearIndependent_iff]
    intro g hg i
    have hfin : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) =
        {⟨1, by decide⟩, ⟨2, by decide⟩} := by
      ext ⟨x, hx⟩
      fin_cases x <;> simp at hx ⊢
    have hsum : g ⟨1, by decide⟩ • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        g ⟨2, by decide⟩ • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) = 0 := by
      have h := hg
      rw [hfin, Finset.sum_pair (by decide)] at h
      simpa [vsub_eq_sub, sub_zero] using h
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hsum
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) hsum
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
      EuclideanSpace.single] at h0 h1
    rcases i with ⟨k, hk⟩
    fin_cases k
    · exact False.elim (hk rfl)
    · simpa using h0
    · simpa using h1⟩

/-- Positive Girard integration witness for `rightUnitTriangle`. -/
theorem integral_rightUnitTriangle_cauchyStd_pos :
    0 < ∫ x in convexHull ℝ (Set.range rightUnitTriangle.points), cauchyStdPDF x := by
  rw [integral_triangle_cauchyStd]
  exact mul_pos (inv_pos.mpr (by positivity))
    (InnerProductGeometry.sphericalTriangleExcess_pos
      (linearIndependent_gnomonicInv_triangle rightUnitTriangle))

end SphericalTriangleCorrespondence

end

end Papers.arxiv_1909_07605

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

public import Papers.arxiv_1909_07605.PolygonalDomains

/-!
# Appendix Algorithms and Correctness Theorems

This module formalizes the eight pseudocode routines of Section 7 (Appendix: Pseudocode,
Listings 1–2, lines 1074--1120) together with their exact algebraic round-trip identities,
distributional simulation laws, and Girard integration correctness theorems:

1. `Papers.arxiv_1909_07605.planeToHemisphere`, `Papers.arxiv_1909_07605.planeToHemisphereVec`:
   projection `PlaneToHemisphere(x)` onto the upper unit hemisphere `S²`.
2. `Papers.arxiv_1909_07605.hemisphereToPlane`, `Papers.arxiv_1909_07605.hemisphereToPlaneVec`:
   projection `HemisphereToPlane(ω)` onto `ℝ²` / `ℝ² × {1}`.
3. `Papers.arxiv_1909_07605.simulateCauchyStd`,
   `Papers.arxiv_1909_07605.simulateCauchyStd_hasLaw`:
   polygonal simulation `SimulateCauchyStd(P, u)` and its conditional Cauchy law.
4. `Papers.arxiv_1909_07605.integrateCauchyStd`,
   `Papers.arxiv_1909_07605.integrateCauchyStdSolidAngle`,
   `Papers.arxiv_1909_07605.integrateCauchyStd_eq_integral`:
   normalized polygonal integration and raw solid-angle evaluator `IntegrateCauchyStd(P)`.
5. `Papers.arxiv_1909_07605.lscForwardAlg`, `Papers.arxiv_1909_07605.lscForwardAlgPlane`:
   forward location-scale-correlation mapping `LSCForward(x, a₁, a₂, b₁, b₂, ρ)`.
6. `Papers.arxiv_1909_07605.lscBackwardAlg`, `Papers.arxiv_1909_07605.lscBackwardAlgPlane`:
   inverse location-scale-correlation mapping `LSCBackward(x, a₁, a₂, b₁, b₂, ρ)` and round-trips.
7. `Papers.arxiv_1909_07605.simulateCauchyElliptic`,
   `Papers.arxiv_1909_07605.simulateCauchyElliptic_hasLaw`:
   elliptical polygonal simulation `SimulateCauchyElliptic(P, u)`.
8. `Papers.arxiv_1909_07605.integrateCauchyElliptic`,
   `Papers.arxiv_1909_07605.integrateCauchyElliptic_eq_integral`:
   elliptical polygonal integration `IntegrateCauchyElliptic(P)`.

## Source correspondence

* Section 7 (Appendix: Pseudocode, Listings 1–2, lines 1074--1120): all declarations below.

## Formalization notes

* `IntegrateCauchyStd` (Listing 1, line 1091) returns `ComputeSolidAngle(Ω)` without the `(2π)⁻¹`
  normalization factor required by Section 3 Eqs. (9)–(10). Here `integrateCauchyStdSolidAngle`
  gives the unnormalized spherical solid angle while `integrateCauchyStd` and
  `integrateCauchyElliptic` include `(2π)⁻¹` so they equal the Cauchy probability integrals (see
  `Papers.arxiv_1909_07605.Errata` and `README.md` `## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_1909_07605

noncomputable section

open EuclideanGeometry MeasureTheory Measure Metric ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal ProbabilityTheory

section AppendixAlgorithms

/-- Appendix `PlaneToHemisphere(x = {x₁, x₂, 1})` in `ℝ³`: normalizes `x ↦ x / ‖x‖`. -/
def planeToHemisphereVec (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ‖x‖⁻¹ • x

/-- Definitional unfolding of `planeToHemisphereVec`. -/
theorem planeToHemisphereVec_def (x : EuclideanSpace ℝ (Fin 3)) :
    planeToHemisphereVec x = ‖x‖⁻¹ • x := rfl

/-- Appendix `PlaneToHemisphere` mapping a planar point `x ∈ ℝ²` (identified with `planePoint x`)
onto `S² ⊂ ℝ³`. Coincides with `gnomonicInv x`. -/
def planeToHemisphere (x : EuclideanSpace ℝ (Fin 2)) :
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  gnomonicInv (d := 2) x

/-- Definitional unfolding of `planeToHemisphere`. -/
theorem planeToHemisphere_def (x : EuclideanSpace ℝ (Fin 2)) :
    planeToHemisphere x = gnomonicInv (d := 2) x := rfl

/-- On `planePoint x`, `planeToHemisphereVec` coincides with `(planeToHemisphere x : ℝ³)`. -/
theorem planeToHemisphereVec_planePoint (x : EuclideanSpace ℝ (Fin 2)) :
    planeToHemisphereVec (planePoint x) = (planeToHemisphere x : EuclideanSpace ℝ (Fin 3)) :=
  rfl

/-- Appendix `HemisphereToPlane(ω = {ω₁, ω₂, ω₃})` in `ℝ³`: projects `ω ↦ ω / ω₃`. -/
def hemisphereToPlaneVec (ω : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (ω 2)⁻¹ • ω

/-- Definitional unfolding of `hemisphereToPlaneVec`. -/
theorem hemisphereToPlaneVec_def (ω : EuclideanSpace ℝ (Fin 3)) :
    hemisphereToPlaneVec ω = (ω 2)⁻¹ • ω := rfl

/-- Appendix `HemisphereToPlane` mapping `ω ∈ S²` to planar coordinates `ℝ²`. Coincides with
`gnomonic ω`. -/
def hemisphereToPlane (ω : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    EuclideanSpace ℝ (Fin 2) :=
  gnomonic (d := 2) ω

/-- Definitional unfolding of `hemisphereToPlane`. -/
theorem hemisphereToPlane_def (ω : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    hemisphereToPlane ω = gnomonic (d := 2) ω := rfl

/-- For `ω` in the open upper hemisphere, `hemisphereToPlaneVec ω` equals
`planePoint (hemisphereToPlane ω)`. -/
theorem hemisphereToPlaneVec_eq_planePoint
    {ω : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hω : ω ∈ openUpperHemisphere 2) :
    hemisphereToPlaneVec (ω : EuclideanSpace ℝ (Fin 3)) = planePoint (hemisphereToPlane ω) := by
  have hpos : 0 < (ω : EuclideanSpace ℝ (Fin 3)) (Fin.last 2) :=
    mem_openUpperHemisphere_iff.mp hω
  exact (gnomonicPlane_eq_smul hpos.ne').symm

/-- Round-trip: `hemisphereToPlane (planeToHemisphere x) = x` for all `x ∈ ℝ²`. -/
@[simp]
theorem hemisphereToPlane_planeToHemisphere (x : EuclideanSpace ℝ (Fin 2)) :
    hemisphereToPlane (planeToHemisphere x) = x :=
  gnomonic_gnomonicInv x

/-- Round-trip on `openUpperHemisphere 2`: `planeToHemisphere (hemisphereToPlane ω) = ω`. -/
theorem planeToHemisphere_hemisphereToPlane_of_mem
    {ω : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hω : ω ∈ openUpperHemisphere 2) :
    planeToHemisphere (hemisphereToPlane ω) = ω :=
  gnomonicInv_gnomonic_of_mem hω

/-- Spherical polygon vertex array `Ω_k = PlaneToHemisphere(v_k)` on `S²`. -/
def sphericalPolygonVertices {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    Fin n → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  fun k ↦ planeToHemisphere (poly k)

/-- Definitional unfolding of `sphericalPolygonVertices`. -/
theorem sphericalPolygonVertices_def {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    sphericalPolygonVertices poly = fun k ↦ planeToHemisphere (poly k) := rfl

/-- Appendix `LSCForward(x, a₁, a₂, b₁, b₂, ρ)` on `ℝ²` (`eq_warp`). -/
def lscForwardAlg (a₁ a₂ b₁ b₂ ρ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![b₁ * x 0 + a₁, b₂ * (ρ * x 0 + x 1 * √(1 - ρ ^ 2)) + a₂]

/-- Definitional equality `lscForwardAlg = lscForward`. -/
theorem lscForwardAlg_eq (a₁ a₂ b₁ b₂ ρ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    lscForwardAlg a₁ a₂ b₁ b₂ ρ x = lscForward a₁ a₂ b₁ b₂ ρ x := rfl

/-- Appendix `LSCForward` lifted to the `ℝ² × {1}` hyperplane. -/
def lscForwardAlgPlane (a₁ a₂ b₁ b₂ ρ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) :=
  planePoint (lscForwardAlg a₁ a₂ b₁ b₂ ρ x)

/-- Appendix `LSCBackward(x, a₁, a₂, b₁, b₂, ρ)` on `ℝ²` (`eq_warp_inverse`). -/
def lscBackwardAlg (a₁ a₂ b₁ b₂ ρ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![(x 0 - a₁) / b₁,
      (b₁ * (x 1 - a₂) - ρ * b₂ * (x 0 - a₁)) / (b₁ * b₂ * √(1 - ρ ^ 2))]

/-- Definitional equality `lscBackwardAlg = lscInverse`. -/
theorem lscBackwardAlg_eq (a₁ a₂ b₁ b₂ ρ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    lscBackwardAlg a₁ a₂ b₁ b₂ ρ x = lscInverse a₁ a₂ b₁ b₂ ρ x := rfl

/-- Appendix `LSCBackward` lifted to the `ℝ² × {1}` hyperplane. -/
def lscBackwardAlgPlane (a₁ a₂ b₁ b₂ ρ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) :=
  planePoint (lscBackwardAlg a₁ a₂ b₁ b₂ ρ x)

/-- Round-trip: `lscBackwardAlg ... (lscForwardAlg ... x) = x`. -/
@[simp]
theorem lscBackwardAlg_lscForwardAlg (a₁ a₂ : ℝ) {b₁ b₂ ρ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hρ : ρ ∈ Ioo (-1 : ℝ) 1) (x : EuclideanSpace ℝ (Fin 2)) :
    lscBackwardAlg a₁ a₂ b₁ b₂ ρ (lscForwardAlg a₁ a₂ b₁ b₂ ρ x) = x :=
  lscInverse_lscForward a₁ a₂ hb₁ hb₂ hρ x

/-- Round-trip: `lscForwardAlg ... (lscBackwardAlg ... x) = x`. -/
@[simp]
theorem lscForwardAlg_lscBackwardAlg (a₁ a₂ : ℝ) {b₁ b₂ ρ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hρ : ρ ∈ Ioo (-1 : ℝ) 1) (x : EuclideanSpace ℝ (Fin 2)) :
    lscForwardAlg a₁ a₂ b₁ b₂ ρ (lscBackwardAlg a₁ a₂ b₁ b₂ ρ x) = x :=
  lscForward_lscInverse a₁ a₂ hb₁ hb₂ hρ x

/-- Action of `lscBackwardAlg` on a planar `N`-gon `poly`. -/
def lscBackwardPolygon {n : ℕ} (a₁ a₂ b₁ b₂ ρ : ℝ)
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    Polygon (EuclideanSpace ℝ (Fin 2)) n :=
  ⟨fun k ↦ lscBackwardAlg a₁ a₂ b₁ b₂ ρ (poly k)⟩

/-- Vertex evaluation of `lscBackwardPolygon`. -/
@[simp]
theorem lscBackwardPolygon_apply {n : ℕ} (a₁ a₂ b₁ b₂ ρ : ℝ)
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) (k : Fin n) :
    lscBackwardPolygon a₁ a₂ b₁ b₂ ρ poly k = lscBackwardAlg a₁ a₂ b₁ b₂ ρ (poly k) :=
  rfl

/-- `lscBackwardPolygon` coincides with mapping `poly` by `(lscForwardAffineEquiv ...).symm`. -/
theorem lscBackwardPolygon_eq_map {n : ℕ} (a₁ a₂ : ℝ) {b₁ b₂ ρ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hρ : ρ ∈ Ioo (-1 : ℝ) 1)
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    lscBackwardPolygon a₁ a₂ b₁ b₂ ρ poly =
      poly.map (lscForwardAffineEquiv a₁ a₂ hb₁ hb₂ hρ).symm.toAffineMap := by
  refine Polygon.ext fun k ↦ ?_
  rw [lscBackwardPolygon_apply, Polygon.map_apply, lscBackwardAlg_eq,
    AffineEquiv.coe_toAffineMap, coe_symm_lscForwardAffineEquiv]

/-- Appendix `SimulateCauchyStd(P, u)`: given a spherical polygon sampler on
`Ω = PlaneToHemisphere(P)`, projects its sample back to `ℝ²` via `HemisphereToPlane`. -/
def simulateCauchyStd {n : ℕ} {U : Type*} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (sampleSolidAngle :
      (Fin n → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → U →
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (u : U) : EuclideanSpace ℝ (Fin 2) :=
  hemisphereToPlane (sampleSolidAngle (sphericalPolygonVertices poly) u)

/-- Correctness of `simulateCauchyStd`: if `sampleSolidAngle` distributes uniformly on the
subtended spherical polygon `g_⊥⁻¹(poly.enclosedRegion)`, then `simulateCauchyStd` has law
`cauchyStdMeasure[|poly.enclosedRegion]`. -/
theorem simulateCauchyStd_hasLaw {n : ℕ} {U : Type*} [MeasurableSpace U] {P : Measure U}
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (sampleSolidAngle :
      (Fin n → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → U →
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hsample : HasLaw (fun u ↦ sampleSolidAngle (sphericalPolygonVertices poly) u)
      ((uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))[|gnomonicInv ''
        poly.enclosedRegion]) P) :
    HasLaw (simulateCauchyStd poly sampleSolidAngle) (cauchyStdMeasure[|poly.enclosedRegion]) P :=
  cauchyStd_polygon_simulation_hasLaw poly hsample

/-- Appendix unnormalized solid-angle routine `ComputeSolidAngle(PlaneToHemisphere(P))` via
Girard's formula `∑ k, A_k - (n - 2) * π` (matching line 1091 of the appendix pseudocode). -/
def integrateCauchyStdSolidAngle {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) : ℝ :=
  (∑ k : Fin n, sphericalPolyInteriorAngle poly k) - ((n : ℝ) - 2) * Real.pi

/-- Definitional unfolding of `integrateCauchyStdSolidAngle`. -/
theorem integrateCauchyStdSolidAngle_def {n : ℕ}
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    integrateCauchyStdSolidAngle poly =
      (∑ k : Fin n, sphericalPolyInteriorAngle poly k) - ((n : ℝ) - 2) * Real.pi :=
  rfl

/-- Appendix normalized standard Cauchy integral `IntegrateCauchyStd(P)` including `(2π)⁻¹`. -/
def integrateCauchyStd {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) : ℝ :=
  (2 * Real.pi)⁻¹ * integrateCauchyStdSolidAngle poly

/-- Definitional unfolding of `integrateCauchyStd`. -/
theorem integrateCauchyStd_def {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    integrateCauchyStd poly = (2 * Real.pi)⁻¹ * integrateCauchyStdSolidAngle poly :=
  rfl

/-- Correctness of `integrateCauchyStdSolidAngle`: equals the spherical surface measure of
`g_⊥⁻¹(poly.enclosedRegion)` on `S²`. -/
theorem integrateCauchyStdSolidAngle_eq_toSphere {n : ℕ} [NeZero n]
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} (hS : poly.IsSimple ℝ) :
    integrateCauchyStdSolidAngle poly =
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
        (gnomonicInv (d := 2) '' poly.enclosedRegion)).toReal :=
  (eq_solid_angle_simple hS).symm

/-- **Correctness of `IntegrateCauchyStd`**: for every nonempty simple polygon `poly`,
`integrateCauchyStd poly` equals both `∫ x in poly.enclosedRegion, cauchyStdPDF x` and
`cauchyStdMeasure.real poly.enclosedRegion`. -/
theorem integrateCauchyStd_eq_integral {n : ℕ} [NeZero n]
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} (hS : poly.IsSimple ℝ) :
    integrateCauchyStd poly = ∫ x in poly.enclosedRegion, cauchyStdPDF x ∧
    integrateCauchyStd poly = cauchyStdMeasure.real poly.enclosedRegion := by
  have hint : integrateCauchyStd poly = ∫ x in poly.enclosedRegion, cauchyStdPDF x := by
    rw [integrateCauchyStd, integrateCauchyStdSolidAngle,
      ← integral_simple_polygon_cauchyStd_girard hS]
  have hmeas : cauchyStdMeasure.real poly.enclosedRegion =
      ∫ x in poly.enclosedRegion, cauchyStdPDF x := by
    rw [Measure.real_def, cauchyStdMeasure_def, cauchyNDMeasure_def,
      withDensity_apply _ (measurableSet_enclosedRegion poly)]
    have hof : ENNReal.ofReal (∫ x in poly.enclosedRegion, cauchyStdPDF x) =
        ∫⁻ x in poly.enclosedRegion, ENNReal.ofReal (cauchyNDPDF 2 x) := by
      simpa only [cauchyStdPDF_def] using ofReal_integral_eq_lintegral_ofReal
        (integrable_cauchyNDPDF 2).integrableOn
        (Filter.Eventually.of_forall fun x ↦ cauchyNDPDF_nonneg 2 x)
    rw [← hof, ENNReal.toReal_ofReal
      (setIntegral_nonneg (measurableSet_enclosedRegion poly) fun x _ ↦ cauchyStdPDF_nonneg x)]
  exact ⟨hint, hint.trans hmeas.symm⟩

/-- Triangle specialization of `integrateCauchyStd`: equals `(2π)⁻¹` times Girard's spherical
triangle excess of the projected vertices `planeToHemisphere (t.points k)`. -/
theorem integrateCauchyStd_triangle (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    integrateCauchyStd t.toPolygon =
      (2 * Real.pi)⁻¹ * InnerProductGeometry.sphericalTriangleExcess
        (planeToHemisphere (t.points 0))
        (planeToHemisphere (t.points 1))
        (planeToHemisphere (t.points 2)) := by
  let poly : Polygon (EuclideanSpace ℝ (Fin 2)) 3 := t.toPolygon
  have hS : poly.IsSimple ℝ := t.toPolygon_isSimple
  have hencl : poly.enclosedRegion = convexHull ℝ (Set.range t.points) := by
    let pC := poly.map planeToComplexL2
    have hpos_or := hS.map_planeToComplexL2.isPositivelyOriented_or_reverse
    have hconvC : pC.closedRegion = convexHull ℝ ({pC 0, pC 1, pC 2} : Set ℂ) := by
      rcases hpos_or with hpos | hrev
      · exact hpos.closedRegion_eq_convexHull_three
      · rw [← Polygon.closedRegion_reverse, hrev.closedRegion_eq_convexHull_three]
        congr 1
        ext z
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Polygon.reverse_apply, neg_zero,
          show (-1 : Fin 3) = 2 from rfl, show (-2 : Fin 3) = 1 from rfl]
        tauto
    rw [poly.enclosedRegion_eq_preimage_filledHull, ← Polygon.closedRegion_def, hconvC]
    let e := planeToComplexL2.symm.toLinearEquiv.toAffineMap
    have himg : e '' convexHull ℝ ({pC 0, pC 1, pC 2} : Set ℂ) =
        convexHull ℝ (Set.range t.points) := by
      rw [e.image_convexHull]
      congr 1
      ext x
      simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, pC,
        Polygon.map_apply]
      have h0 : poly 0 = t.points 0 := rfl
      have h1 : poly 1 = t.points 1 := rfl
      have h2 : poly 2 = t.points 2 := rfl
      constructor
      · rintro ⟨z, rfl | rfl | rfl, rfl⟩
        · exact ⟨0, by simp [e, h0]⟩
        · exact ⟨1, by simp [e, h1]⟩
        · exact ⟨2, by simp [e, h2]⟩
      · rintro ⟨k, rfl⟩
        fin_cases k
        · exact ⟨planeToComplexL2 (poly 0), Or.inl rfl, by simp [e, h0]⟩
        · exact ⟨planeToComplexL2 (poly 1), Or.inr (Or.inl rfl), by simp [e, h1]⟩
        · exact ⟨planeToComplexL2 (poly 2), Or.inr (Or.inr rfl), by simp [e, h2]⟩
    rw [← himg]
    ext x
    simp only [Set.mem_preimage, Set.mem_image]
    exact ⟨fun hx ↦ ⟨planeToComplexL2 x, hx, planeToComplexL2.symm_apply_apply x⟩,
      fun ⟨z, hz, hzx⟩ ↦ hzx ▸ by simpa [e] using hz⟩
  rw [(integrateCauchyStd_eq_integral hS).1, hencl, integral_triangle_cauchyStd t]
  rfl

/-- Appendix `SimulateCauchyElliptic(P, u)`: inverse-warps the polygon vertices with `LSCBackward`,
runs `SimulateCauchyStd`, and forward-warps the sample with `LSCForward`. -/
def simulateCauchyElliptic {n : ℕ} {U : Type*} (a₁ a₂ b₁ b₂ ρ : ℝ)
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (sampleSolidAngle :
      (Fin n → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → U →
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (u : U) : EuclideanSpace ℝ (Fin 2) :=
  lscForwardAlg a₁ a₂ b₁ b₂ ρ
    (simulateCauchyStd (lscBackwardPolygon a₁ a₂ b₁ b₂ ρ poly) sampleSolidAngle u)

/-- Correctness of `simulateCauchyElliptic`: simulates
`cauchyEllipticMeasure[|poly.enclosedRegion]`. -/
theorem simulateCauchyElliptic_hasLaw {n : ℕ} {U : Type*} [MeasurableSpace U] {P : Measure U}
    (a₁ a₂ : ℝ) {b₁ b₂ ρ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hρ : ρ ∈ Ioo (-1 : ℝ) 1)
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (sampleSolidAngle :
      (Fin n → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → U →
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hsample : HasLaw
      (fun u ↦ sampleSolidAngle
        (sphericalPolygonVertices (lscBackwardPolygon a₁ a₂ b₁ b₂ ρ poly)) u)
      ((uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))[|gnomonicInv ''
        (lscBackwardPolygon a₁ a₂ b₁ b₂ ρ poly).enclosedRegion]) P) :
    HasLaw (simulateCauchyElliptic a₁ a₂ b₁ b₂ ρ poly sampleSolidAngle)
      ((cauchyEllipticMeasure a₁ a₂ b₁ b₂ ρ)[|poly.enclosedRegion]) P := by
  have hmap := lscBackwardPolygon_eq_map a₁ a₂ hb₁ hb₂ hρ poly
  rw [hmap] at hsample
  have hgoal := cauchyElliptic_polygon_simulation_hasLaw a₁ a₂ hb₁ hb₂ hρ poly hsample
  rw [← hmap] at hgoal
  exact hgoal

/-- Appendix normalized elliptical Cauchy integral `IntegrateCauchyElliptic(P)` via
`IntegrateCauchyStd(LSCBackward(P))`. -/
def integrateCauchyElliptic {n : ℕ} (a₁ a₂ b₁ b₂ ρ : ℝ)
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) : ℝ :=
  integrateCauchyStd (lscBackwardPolygon a₁ a₂ b₁ b₂ ρ poly)

/-- **Correctness of `IntegrateCauchyElliptic`**: for every nonempty simple polygon `poly`,
`integrateCauchyElliptic` equals `∫ y in poly.enclosedRegion, cauchyEllipticPDF ... y` and
`(cauchyEllipticMeasure ...).real poly.enclosedRegion`. -/
theorem integrateCauchyElliptic_eq_integral {n : ℕ} [NeZero n]
    (a₁ a₂ : ℝ) {b₁ b₂ ρ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hρ : ρ ∈ Ioo (-1 : ℝ) 1)
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} (hS : poly.IsSimple ℝ) :
    integrateCauchyElliptic a₁ a₂ b₁ b₂ ρ poly =
      ∫ y in poly.enclosedRegion, cauchyEllipticPDF a₁ a₂ b₁ b₂ ρ y ∧
    integrateCauchyElliptic a₁ a₂ b₁ b₂ ρ poly =
      (cauchyEllipticMeasure a₁ a₂ b₁ b₂ ρ).real poly.enclosedRegion := by
  let polyStd := poly.map (lscForwardAffineEquiv a₁ a₂ hb₁ hb₂ hρ).symm.toAffineMap
  have hSstd : polyStd.IsSimple ℝ := (isSimple_map_lscInverse_iff a₁ a₂ hb₁ hb₂ hρ poly).mpr hS
  have hmap : lscBackwardPolygon a₁ a₂ b₁ b₂ ρ poly = polyStd :=
    lscBackwardPolygon_eq_map a₁ a₂ hb₁ hb₂ hρ poly
  have hstd := integrateCauchyStd_eq_integral hSstd
  have hell := (eq_integral_elliptical_polygon a₁ a₂ hb₁ hb₂ hρ poly).1
  have hmeas : (cauchyEllipticMeasure a₁ a₂ b₁ b₂ ρ).real poly.enclosedRegion =
      ∫ y in poly.enclosedRegion, cauchyEllipticPDF a₁ a₂ b₁ b₂ ρ y := by
    rw [Measure.real_def, cauchyEllipticMeasure_def,
      withDensity_apply _ (measurableSet_enclosedRegion poly)]
    have hof : ENNReal.ofReal
          (∫ y in poly.enclosedRegion, cauchyEllipticPDF a₁ a₂ b₁ b₂ ρ y) =
        ∫⁻ y in poly.enclosedRegion, ENNReal.ofReal (cauchyEllipticPDF a₁ a₂ b₁ b₂ ρ y) :=
      ofReal_integral_eq_lintegral_ofReal
        (integrable_cauchyEllipticPDF a₁ a₂ hb₁ hb₂ hρ).integrableOn
        (Filter.Eventually.of_forall fun y ↦ cauchyEllipticPDF_nonneg a₁ a₂ hb₁ hb₂ hρ y)
    rw [← hof, ENNReal.toReal_ofReal
      (setIntegral_nonneg (measurableSet_enclosedRegion poly)
        fun y _ ↦ cauchyEllipticPDF_nonneg a₁ a₂ hb₁ hb₂ hρ y)]
  rw [integrateCauchyElliptic, hmap]
  exact ⟨hstd.1.trans hell.symm, (hstd.1.trans hell.symm).trans hmeas.symm⟩

/-- End-to-end positive algorithmic witness on `Polygon.unitSquarePolygon` and
`rightUnitTriangle`. -/
theorem appendix_algorithms_positive_witness :
    0 < integrateCauchyStd Polygon.unitSquarePolygon ∧
    integrateCauchyStd Polygon.unitSquarePolygon =
      ∫ x in Polygon.unitSquarePolygon.enclosedRegion, cauchyStdPDF x ∧
    0 < integrateCauchyElliptic 1 (-1) 2 3 (1 / 2) Polygon.unitSquarePolygon ∧
    integrateCauchyElliptic 1 (-1) 2 3 (1 / 2) Polygon.unitSquarePolygon =
      ∫ y in Polygon.unitSquarePolygon.enclosedRegion, cauchyEllipticPDF 1 (-1) 2 3 (1 / 2) y ∧
    integrateCauchyStd rightUnitTriangle.toPolygon =
      (2 * Real.pi)⁻¹ * InnerProductGeometry.sphericalTriangleExcess
        (planeToHemisphere (rightUnitTriangle.points 0))
        (planeToHemisphere (rightUnitTriangle.points 1))
        (planeToHemisphere (rightUnitTriangle.points 2)) := by
  have hS := Polygon.isStrictlyPosConvex_unitSquarePolygon.isSimple
  have hstd := integrateCauchyStd_eq_integral hS
  have hell := integrateCauchyElliptic_eq_integral 1 (-1) (b₁ := 2) (b₂ := 3) (ρ := 1 / 2)
    (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ hS
  have hpos_std : 0 < integrateCauchyStd Polygon.unitSquarePolygon := by
    rw [hstd.2, Measure.real_def]
    exact ENNReal.toReal_pos unitSquarePolygon_cauchy_witness.1.ne' (measure_ne_top _ _)
  have hpos_ell : 0 < integrateCauchyElliptic 1 (-1) 2 3 (1 / 2) Polygon.unitSquarePolygon := by
    let e := (lscForwardAffineEquiv 1 (-1) (b₁ := 2) (b₂ := 3) (ρ := 1 / 2)
      (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩).symm.toAffineMap
    let polyStd := Polygon.unitSquarePolygon.map e
    have hmap := lscBackwardPolygon_eq_map 1 (-1) (b₁ := 2) (b₂ := 3) (ρ := 1 / 2)
      (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ Polygon.unitSquarePolygon
    have hSstd : polyStd.IsSimple ℝ :=
      (isSimple_map_lscInverse_iff 1 (-1) (by norm_num) (by norm_num)
        ⟨by norm_num, by norm_num⟩ Polygon.unitSquarePolygon).mpr hS
    rw [integrateCauchyElliptic, hmap, (integrateCauchyStd_eq_integral hSstd).2, Measure.real_def]
    exact ENNReal.toReal_pos (isSimple_enclosedRegion_measure_pos hSstd).2.1.ne'
      (measure_ne_top _ _)
  exact ⟨hpos_std, hstd.1, hpos_ell, hell.1, integrateCauchyStd_triangle rightUnitTriangle⟩

/-- End-to-end joint non-vacuity simulation witness for `simulateCauchyStd_hasLaw` and
`simulateCauchyElliptic_hasLaw` on `Polygon.unitSquarePolygon`, using actual probability measures
conditioned on nonempty-measure spherical polygons. -/
theorem appendix_simulation_positive_witness :
    let σ := uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))
    let Pstd := σ[|gnomonicInv (d := 2) '' Polygon.unitSquarePolygon.enclosedRegion]
    let Pell := σ[|gnomonicInv (d := 2) ''
      (lscBackwardPolygon 1 (-1) 2 3 (1 / 2) Polygon.unitSquarePolygon).enclosedRegion]
    IsProbabilityMeasure Pstd ∧
    IsProbabilityMeasure Pell ∧
    HasLaw (simulateCauchyStd Polygon.unitSquarePolygon (fun _ ω ↦ ω))
      (cauchyStdMeasure[|Polygon.unitSquarePolygon.enclosedRegion]) Pstd ∧
    HasLaw (simulateCauchyElliptic 1 (-1) 2 3 (1 / 2) Polygon.unitSquarePolygon (fun _ ω ↦ ω))
      ((cauchyEllipticMeasure 1 (-1) 2 3 (1 / 2))[|Polygon.unitSquarePolygon.enclosedRegion])
      Pell := by
  intro σ Pstd Pell
  have hS := Polygon.isStrictlyPosConvex_unitSquarePolygon.isSimple
  have hS_back : (lscBackwardPolygon 1 (-1) 2 3 (1 / 2) Polygon.unitSquarePolygon).IsSimple ℝ := by
    rw [lscBackwardPolygon_eq_map 1 (-1) (b₁ := 2) (b₂ := 3) (ρ := 1 / 2)
      (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ Polygon.unitSquarePolygon]
    exact (isSimple_map_lscInverse_iff 1 (-1) (by norm_num) (by norm_num)
      ⟨by norm_num, by norm_num⟩ Polygon.unitSquarePolygon).mpr hS
  have hpos_std := (isSimple_enclosedRegion_measure_pos hS).2.2.2
  have hpos_back := (isSimple_enclosedRegion_measure_pos hS_back).2.2.2
  refine ⟨ProbabilityTheory.cond_isProbabilityMeasure hpos_std.ne',
    ProbabilityTheory.cond_isProbabilityMeasure hpos_back.ne',
    simulateCauchyStd_hasLaw Polygon.unitSquarePolygon (fun _ ω ↦ ω)
      ⟨measurable_id.aemeasurable, Measure.map_id⟩,
    simulateCauchyElliptic_hasLaw 1 (-1) (b₁ := 2) (b₂ := 3) (ρ := 1 / 2)
      (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ Polygon.unitSquarePolygon
      (fun _ ω ↦ ω) ⟨measurable_id.aemeasurable, Measure.map_id⟩⟩

end AppendixAlgorithms

end

end Papers.arxiv_1909_07605

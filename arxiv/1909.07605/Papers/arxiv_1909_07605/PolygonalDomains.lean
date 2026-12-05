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

public import Papers.arxiv_1909_07605.SphericalPolygonAngles

import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# Polygonal Triangulation, Simulation, and Non-Convex Witnesses

This module completes the formalization of Section 5 of the paper, combining polygonal ear-clipping
triangulations with spherical Girard excess integration and conditional variate simulation for
arbitrary simple $N$-gons (convex and non-convex):

* `Papers.arxiv_1909_07605.exists_triangulation_integral_cauchyStd`,
  `Papers.arxiv_1909_07605.exists_triangulation_integral_cauchyElliptic`,
  `Papers.arxiv_1909_07605.eq_integral_elliptical_polygon`: triangulation-based exact integration
  for arbitrary simple polygons under both standard and elliptical Cauchy laws.
* `Papers.arxiv_1909_07605.cauchyStd_polygon_simulation_hasLaw`,
  `Papers.arxiv_1909_07605.cauchyElliptic_polygon_simulation_hasLaw`: conditional variate
  simulation on arbitrary polygonal domains.
* `Papers.arxiv_1909_07605.unitSquarePolygon_cauchy_witness`,
  `Papers.arxiv_1909_07605.dartPolygon_cauchy_witness`: positive non-vacuity and Girard witnesses
  on convex (`Polygon.unitSquarePolygon`) and non-convex reflex (`Polygon.dartPolygon`) polygons.

## Source correspondence

* Section 5 (Variate Simulation, Polygonal Integration / Eq. (20), Location-Scale-Correlation
  Generalization): all declarations below.

## Formalization notes

* Section 5 Eq. (20) omits the factor $(2\pi)^{-1}$ relative to Section 3 Eqs. (9)–(10); see
  `Papers.arxiv_1909_07605.Errata` and `README.md` (`## Formalization Notes`). Here the normalized
  factor $(2\pi)^{-1}$ is included in `exists_triangulation_integral_cauchyStd` and
  `exists_triangulation_integral_cauchyElliptic`.
-/

@[expose] public section

namespace Papers.arxiv_1909_07605

noncomputable section

open EuclideanGeometry MeasureTheory Measure Metric ProbabilityTheory Set
open scoped ENNReal Matrix ProbabilityTheory RealInnerProductSpace

section SimplePolygonalIntegrationAndSimulation

private lemma volume_proper_isFace_polytope_eq_zero
    {C F : Set (EuclideanSpace ℝ (Fin 2))} (hC : Convex.IsPolytope C)
    (hF : Convex.IsFace C F) (hne : F ≠ C) : volume F = 0 := by
  rcases F.eq_empty_or_nonempty with rfl | hFne
  · exact measure_empty
  have hCne : C.Nonempty := hFne.mono hF.subset
  have hCcp : Convex.IsCompactPolyhedron C :=
    Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr ⟨hCne, hC⟩
  have hdisj := ((hCcp.isFace_tfae hFne).out 1 3).mp hF
  rcases hdisj with rfl | ⟨l, c, hl, _, hFeq⟩
  · exact absurd rfl hne
  rw [hFeq, ContinuousLinearMap.frontier_supportingHalfspace hl c]
  obtain ⟨x₀, hx₀⟩ := hFne
  have hx₀_eq : l x₀ = c := by
    have hx₀' := hx₀
    rw [hFeq, ContinuousLinearMap.frontier_supportingHalfspace hl c] at hx₀'
    exact hx₀'.2
  have hpre : {x : EuclideanSpace ℝ (Fin 2) | l x = c} =
      (fun y ↦ y + (-x₀)) ⁻¹'
        (LinearMap.ker l.toLinearMap : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe, map_add, map_neg, hx₀_eq]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hker_ne : LinearMap.ker l.toLinearMap ≠ ⊤ := by
    intro htop
    apply hl
    ext v
    have hv : v ∈ LinearMap.ker l.toLinearMap := htop ▸ Submodule.mem_top
    simpa [LinearMap.mem_ker] using hv
  have hzero : volume {x : EuclideanSpace ℝ (Fin 2) | l x = c} = 0 := by
    rw [hpre, measure_preimage_add_right volume (-x₀) (LinearMap.ker l.toLinearMap : Set _)]
    exact Measure.addHaar_submodule volume (LinearMap.ker l.toLinearMap) hker_ne
  exact measure_mono_null Set.inter_subset_right hzero

private lemma volume_convexHull_three_eq_zero_of_not_affineIndependent
    {a b c : EuclideanSpace ℝ (Fin 2)} (hnot : ¬ AffineIndependent ℝ ![a, b, c]) :
    volume (convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2)))) = 0 := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ ![a, b, c] 0,
    Fintype.linearIndependent_iff] at hnot
  push Not at hnot
  obtain ⟨g, hg_sum, i₀, hi₀⟩ := hnot
  let u : EuclideanSpace ℝ (Fin 2) := b - a
  let v : EuclideanSpace ℝ (Fin 2) := c - a
  let g₁ := g ⟨1, by decide⟩
  let g₂ := g ⟨2, by decide⟩
  have hfin : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) =
      {⟨1, by decide⟩, ⟨2, by decide⟩} := by
    ext ⟨x, hx⟩
    fin_cases x <;> simp at hx ⊢
  have hcomb : g₁ • u + g₂ • v = 0 := by
    have hsum := hg_sum
    rw [hfin, Finset.sum_pair (by decide)] at hsum
    simpa [g₁, g₂, u, v, vsub_eq_sub] using hsum
  have hg_ne : g₁ ≠ 0 ∨ g₂ ≠ 0 := by
    rcases i₀ with ⟨k, hk⟩
    fin_cases k
    · exact False.elim (hk rfl)
    · exact Or.inl hi₀
    · exact Or.inr hi₀
  have hsub : ∃ p q : EuclideanSpace ℝ (Fin 2),
      ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) ⊆
        (affineSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 2))) :
          Set (EuclideanSpace ℝ (Fin 2))) := by
    rcases hg_ne with hg₁ | hg₂
    · refine ⟨a, c, ?_⟩
      rintro x (hx | hx | hx)
      · rw [hx]; exact left_mem_affineSpan_pair ℝ a c
      · have hu : u = (-g₁⁻¹ * g₂) • v := by
          have h1 : g₁ • u = -(g₂ • v) := eq_neg_of_add_eq_zero_left hcomb
          calc u = g₁⁻¹ • (g₁ • u) := (inv_smul_smul₀ hg₁ u).symm
            _ = g₁⁻¹ • (-(g₂ • v)) := by rw [h1]
            _ = (-g₁⁻¹ * g₂) • v := by rw [smul_neg, smul_smul]; module
        have hb : b = (-g₁⁻¹ * g₂) • (c -ᵥ a) +ᵥ a := by
          change b = (-g₁⁻¹ * g₂) • v + a
          rw [← hu]
          dsimp [u]
          abel
        rw [hx, hb]
        exact AffineSubspace.vadd_mem_of_mem_direction
          (Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction
            (right_mem_affineSpan_pair ℝ a c) (left_mem_affineSpan_pair ℝ a c)))
          (left_mem_affineSpan_pair ℝ a c)
      · rw [hx]; exact right_mem_affineSpan_pair ℝ a c
    · refine ⟨a, b, ?_⟩
      rintro x (hx | hx | hx)
      · rw [hx]; exact left_mem_affineSpan_pair ℝ a b
      · rw [hx]; exact right_mem_affineSpan_pair ℝ a b
      · have hv : v = (-g₂⁻¹ * g₁) • u := by
          have h1 : g₂ • v = -(g₁ • u) := eq_neg_of_add_eq_zero_right hcomb
          calc v = g₂⁻¹ • (g₂ • v) := (inv_smul_smul₀ hg₂ v).symm
            _ = g₂⁻¹ • (-(g₁ • u)) := by rw [h1]
            _ = (-g₂⁻¹ * g₁) • u := by rw [smul_neg, smul_smul]; module
        have hc : c = (-g₂⁻¹ * g₁) • (b -ᵥ a) +ᵥ a := by
          change c = (-g₂⁻¹ * g₁) • u + a
          rw [← hv]
          dsimp [v]
          abel
        rw [hx, hc]
        exact AffineSubspace.vadd_mem_of_mem_direction
          (Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction
            (right_mem_affineSpan_pair ℝ a b) (left_mem_affineSpan_pair ℝ a b)))
          (left_mem_affineSpan_pair ℝ a b)
  obtain ⟨p, q, hpq⟩ := hsub
  have hconv_sub : convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      (affineSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 2))) :
        Set (EuclideanSpace ℝ (Fin 2))) :=
    convexHull_min hpq (affineSpan ℝ ({p, q} : Set _)).convex
  have hne_top : affineSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊤ := by
    intro htop
    have hdir : Module.finrank ℝ
        (affineSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 2)))).direction ≤ 1 := by
      rw [direction_affineSpan, vectorSpan_pair]
      by_cases h0 : p -ᵥ q = 0
      · rw [h0, Submodule.span_zero_singleton, finrank_bot]
        exact zero_le_one
      · exact (finrank_span_singleton h0).le
    rw [htop, AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace_fin] at hdir
    omega
  exact measure_mono_null hconv_sub (Measure.addHaar_affineSubspace volume _ hne_top)

/-- **Section 5 Arbitrary Simple Polygon Integration**: any nonempty simple polygon
`poly : Polygon ℝ² n` admits a triangulation into `m` Euclidean triangles `T i` with vertices in
`Set.range poly`, pairwise null intersections, covering `poly.enclosedRegion` up to measure `0`,
such that `∫ x in poly.enclosedRegion, cauchyStdPDF x` equals both
`∑ i, (2π)⁻¹ * sphericalTriangleExcess (gnomonicInv (T i 0)) (gnomonicInv (T i 1))
(gnomonicInv (T i 2))` and `(2π)⁻¹ * (toSphere (gnomonicInv '' poly.enclosedRegion)).toReal`. -/
theorem exists_triangulation_integral_cauchyStd {n : ℕ} [NeZero n]
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} (hS : poly.IsSimple ℝ) :
    ∃ (m : ℕ) (T : Fin m → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))),
      (∀ i k, (T i).points k ∈ Set.range poly) ∧
      (∀ i j, i ≠ j →
        volume (convexHull ℝ (Set.range (T i).points) ∩
          convexHull ℝ (Set.range (T j).points)) = 0) ∧
      (∀ i, convexHull ℝ (Set.range (T i).points) ⊆ poly.enclosedRegion) ∧
      volume (poly.enclosedRegion \ ⋃ i, convexHull ℝ (Set.range (T i).points)) = 0 ∧
      ∫ x in poly.enclosedRegion, cauchyStdPDF x =
        ∑ i : Fin m, (2 * Real.pi)⁻¹ *
          InnerProductGeometry.sphericalTriangleExcess
            (gnomonicInv ((T i).points 0))
            (gnomonicInv ((T i).points 1))
            (gnomonicInv ((T i).points 2)) ∧
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
          (gnomonicInv (d := 2) '' poly.enclosedRegion)).toReal =
        ∑ i : Fin m,
          InnerProductGeometry.sphericalTriangleExcess
            (gnomonicInv ((T i).points 0))
            (gnomonicInv ((T i).points 1))
            (gnomonicInv ((T i).points 2)) := by
  classical
  let polyC : Polygon ℂ n := poly.map planeToComplexL2
  have hSC : polyC.IsSimple ℝ := hS.map_planeToComplexL2
  obtain ⟨cellsC, hsubC, htriC⟩ := hSC.exists_polyhedralSubdivision_closedRegion
  let e : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) := planeToComplexL2.symm.toContinuousLinearEquiv
  have himg_eq : e '' polyC.closedRegion = poly.enclosedRegion := by
    rw [poly.enclosedRegion_eq_preimage_filledHull, Polygon.closedRegion_def]
    ext x
    simp only [Set.mem_image, Set.mem_preimage, e, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    exact ⟨fun ⟨z, hz, hzx⟩ ↦ hzx ▸ by simpa using hz,
      fun hx ↦ ⟨planeToComplexL2 x, hx, planeToComplexL2.symm_apply_apply x⟩⟩
  have hsub : Convex.IsPolyhedralSubdivision poly.enclosedRegion
      (cellsC.image (fun C ↦ e '' C)) :=
    himg_eq ▸ hsubC.image_continuousLinearEquiv e
  let cells := cellsC.image (fun C ↦ e '' C)
  have htri : ∀ D ∈ cells, ∃ a b c : EuclideanSpace ℝ (Fin 2),
      a ∈ Set.range poly ∧ b ∈ Set.range poly ∧ c ∈ Set.range poly ∧
      D = convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro D hD
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hD
    obtain ⟨aC, bC, cC, haC, hbC, hcC, hCeq, _⟩ := htriC C hC
    have hrg : ∀ z ∈ Set.range polyC, e z ∈ Set.range poly := by
      rintro _ ⟨k, rfl⟩
      exact ⟨k, by simp [e, polyC]⟩
    refine ⟨e aC, e bC, e cC, hrg aC haC, hrg bC hbC, hrg cC hcC, ?_⟩
    let eAff : ℂ →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) := e.toLinearEquiv.toLinearMap.toAffineMap
    have hconv : eAff '' convexHull ℝ {aC, bC, cC} = convexHull ℝ (eAff '' {aC, bC, cC}) :=
      eAff.image_convexHull _
    change eAff '' C = convexHull ℝ {e aC, e bC, e cC}
    rw [hCeq, hconv]
    congr 1
    ext z
    simp [eAff]
  let a : Set (EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) := fun D ↦
    if hD : D ∈ cells then (htri D hD).choose else 0
  let b : Set (EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) := fun D ↦
    if hD : D ∈ cells then (htri D hD).choose_spec.choose else 0
  let c : Set (EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) := fun D ↦
    if hD : D ∈ cells then (htri D hD).choose_spec.choose_spec.choose else 0
  have hD_spec : ∀ D, ∀ hD : D ∈ cells,
      a D ∈ Set.range poly ∧ b D ∈ Set.range poly ∧ c D ∈ Set.range poly ∧
      D = convexHull ℝ ({a D, b D, c D} : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro D hD
    dsimp only [a, b, c]
    split_ifs
    exact (htri D hD).choose_spec.choose_spec.choose_spec
  let cellsPos := cells.filter (fun D ↦ AffineIndependent ℝ ![a D, b D, c D])
  let cellsDeg := cells.filter (fun D ↦ ¬ AffineIndependent ℝ ![a D, b D, c D])
  let Ppos : Set (EuclideanSpace ℝ (Fin 2)) := ⋃ D ∈ cellsPos, D
  let Pdeg : Set (EuclideanSpace ℝ (Fin 2)) := ⋃ D ∈ cellsDeg, D
  have hPpos_sub : Ppos ⊆ poly.enclosedRegion := by
    rw [← hsub.2.1]
    exact Set.iUnion₂_mono' fun D hD ↦ ⟨D, (Finset.mem_filter.mp hD).1, Subset.rfl⟩
  have hPdeg_zero : volume Pdeg = 0 := by
    refine measure_biUnion_null_iff cellsDeg.countable_toSet |>.mpr fun D hD ↦ ?_
    obtain ⟨hD_cells, hnot⟩ := Finset.mem_filter.mp hD
    obtain ⟨_, _, _, hDeq⟩ := hD_spec D hD_cells
    rw [hDeq]
    exact volume_convexHull_three_eq_zero_of_not_affineIndependent hnot
  have hsdiff_sub : poly.enclosedRegion \ Ppos ⊆ Pdeg := by
    intro x ⟨hxP, hxnot⟩
    rw [← hsub.2.1] at hxP
    obtain ⟨D, hD_cells, hxD⟩ := Set.mem_iUnion₂.mp hxP
    by_cases hAI : AffineIndependent ℝ ![a D, b D, c D]
    · exact absurd (Set.mem_iUnion₂.mpr ⟨D, Finset.mem_filter.mpr ⟨hD_cells, hAI⟩, hxD⟩) hxnot
    · exact Set.mem_iUnion₂.mpr ⟨D, Finset.mem_filter.mpr ⟨hD_cells, hAI⟩, hxD⟩
  have hsdiff_zero : volume (poly.enclosedRegion \ Ppos) = 0 :=
    measure_mono_null hsdiff_sub hPdeg_zero
  have hae_eq : Ppos =ᵐ[volume] poly.enclosedRegion :=
    MeasureTheory.ae_eq_set.mpr ⟨by simp [Set.sdiff_eq_empty.mpr hPpos_sub], hsdiff_zero⟩
  have hP_int_eq : ∫ x in poly.enclosedRegion, cauchyStdPDF x =
      ∫ x in Ppos, cauchyStdPDF x :=
    (setIntegral_congr_set hae_eq).symm
  have hPpos_split : ∫ x in Ppos, cauchyStdPDF x = ∑ D ∈ cellsPos, ∫ x in D, cauchyStdPDF x := by
    refine TauCeti.MeasureTheory.integral_biUnion_finset₀ cellsPos ?_ ?_ ?_
    · intro D₁ h₁ D₂ h₂ hne
      have h₁' := (Finset.mem_filter.mp h₁).1
      have h₂' := (Finset.mem_filter.mp h₂).1
      obtain ⟨hf₁, hf₂⟩ := hsub.2.2 D₁ h₁' D₂ h₂' hne
      by_cases hne1 : D₁ ∩ D₂ = D₁
      · have hne2 : D₁ ∩ D₂ ≠ D₂ := fun h2 ↦ hne (hne1.symm.trans h2)
        exact volume_proper_isFace_polytope_eq_zero (hsub.1 D₂ h₂') hf₂ hne2
      · exact volume_proper_isFace_polytope_eq_zero (hsub.1 D₁ h₁') hf₁ hne1
    · intro D hD
      have hDc := (Finset.mem_filter.mp hD).1
      exact ((hsub.1 D hDc).isCompact.isClosed.measurableSet).nullMeasurableSet
    · exact integrable_cauchyStdPDF.integrableOn
  let m := cellsPos.card
  let eqv := cellsPos.equivFin
  let T : Fin m → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) := fun i ↦
    ⟨![a (eqv.symm i).1, b (eqv.symm i).1, c (eqv.symm i).1],
      (Finset.mem_filter.mp (eqv.symm i).2).2⟩
  have hT_hull : ∀ i : Fin m, convexHull ℝ (Set.range (T i).points) = (eqv.symm i).1 := fun i ↦ by
    have hD_cells := (Finset.mem_filter.mp (eqv.symm i).2).1
    have hDeq := (hD_spec _ hD_cells).2.2.2
    rw [hDeq]
    congr 1
    ext x
    simp [T]
    tauto
  have hiUnion_T : (⋃ i : Fin m, convexHull ℝ (Set.range (T i).points)) = Ppos := by
    ext x
    simp only [Set.mem_iUnion, Ppos, exists_prop]
    constructor
    · rintro ⟨i, hx⟩
      rw [hT_hull i] at hx
      exact ⟨(eqv.symm i).1, (eqv.symm i).2, hx⟩
    · rintro ⟨D, hD, hx⟩
      refine ⟨eqv ⟨D, hD⟩, ?_⟩
      rw [hT_hull, Equiv.symm_apply_apply]
      exact hx
  have hsum_T : ∑ D ∈ cellsPos, ∫ x in D, cauchyStdPDF x =
      ∑ i : Fin m, (2 * Real.pi)⁻¹ *
        InnerProductGeometry.sphericalTriangleExcess
          (gnomonicInv ((T i).points 0))
          (gnomonicInv ((T i).points 1))
          (gnomonicInv ((T i).points 2)) := by
    rw [← Finset.sum_coe_sort cellsPos, ← Equiv.sum_comp eqv.symm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hT_hull i, integral_triangle_cauchyStd (T i)]
  have htot_eq : ∫ x in poly.enclosedRegion, cauchyStdPDF x =
      ∑ i : Fin m, (2 * Real.pi)⁻¹ *
        InnerProductGeometry.sphericalTriangleExcess
          (gnomonicInv ((T i).points 0))
          (gnomonicInv ((T i).points 1))
          (gnomonicInv ((T i).points 2)) :=
    hP_int_eq.trans (hPpos_split.trans hsum_T)
  have hsph : ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
      (gnomonicInv (d := 2) '' poly.enclosedRegion)).toReal =
      ∑ i : Fin m,
        InnerProductGeometry.sphericalTriangleExcess
          (gnomonicInv ((T i).points 0))
          (gnomonicInv ((T i).points 1))
          (gnomonicInv ((T i).points 2)) := by
    have hstd := (eq_integral_std_result (measurableSet_enclosedRegion poly)).2
    have hmul : (2 * Real.pi)⁻¹ * ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
          (gnomonicInv (d := 2) '' poly.enclosedRegion)).toReal =
        (2 * Real.pi)⁻¹ * ∑ i : Fin m,
          InnerProductGeometry.sphericalTriangleExcess
            (gnomonicInv ((T i).points 0))
            (gnomonicInv ((T i).points 1))
            (gnomonicInv ((T i).points 2)) := by
      rw [← hstd, htot_eq, ← Finset.mul_sum]
    have hpi : (2 * Real.pi)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
    exact mul_left_cancel₀ hpi hmul
  refine ⟨m, T, ?_, ?_, ?_, ?_, htot_eq, hsph⟩
  · intro i k
    have hD_cells := (Finset.mem_filter.mp (eqv.symm i).2).1
    obtain ⟨ha, hb, hc, _⟩ := hD_spec _ hD_cells
    fin_cases k <;> simp [T, ha, hb, hc]
  · intro i j hij
    rw [hT_hull i, hT_hull j]
    have hD_ne : (eqv.symm i).1 ≠ (eqv.symm j).1 := fun h ↦
      hij (eqv.symm.injective (Subtype.ext h))
    have h₁ := (Finset.mem_filter.mp (eqv.symm i).2).1
    have h₂ := (Finset.mem_filter.mp (eqv.symm j).2).1
    obtain ⟨hf₁, hf₂⟩ := hsub.2.2 _ h₁ _ h₂ hD_ne
    by_cases hne1 : (eqv.symm i).1 ∩ (eqv.symm j).1 = (eqv.symm i).1
    · have hne2 : (eqv.symm i).1 ∩ (eqv.symm j).1 ≠ (eqv.symm j).1 := fun h2 ↦
        hD_ne (hne1.symm.trans h2)
      exact volume_proper_isFace_polytope_eq_zero (hsub.1 _ h₂) hf₂ hne2
    · exact volume_proper_isFace_polytope_eq_zero (hsub.1 _ h₁) hf₁ hne1
  · intro i
    rw [hT_hull i, ← hsub.2.1]
    exact Set.subset_biUnion_of_mem (u := id) (Finset.mem_filter.mp (eqv.symm i).2).1
  · rwa [hiUnion_T]

/-- **Section 5 Polygonal Integration invariance (elliptical Cauchy)**: integrating
`cauchyEllipticPDF` over `poly.enclosedRegion` equals integrating `cauchyStdPDF` over the
inverse-warped polygon `polyStd.enclosedRegion`, and equals `(2π)⁻¹` times the spherical measure of
`g_⊥⁻¹(polyStd.enclosedRegion)`. -/
theorem eq_integral_elliptical_polygon {n : ℕ} (a₁ a₂ : ℝ) {b₁ b₂ ρ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hρ : ρ ∈ Ioo (-1 : ℝ) 1)
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    let polyStd := poly.map (lscForwardAffineEquiv a₁ a₂ hb₁ hb₂ hρ).symm.toAffineMap
    ∫ y in poly.enclosedRegion, cauchyEllipticPDF a₁ a₂ b₁ b₂ ρ y =
      ∫ x in polyStd.enclosedRegion, cauchyStdPDF x ∧
    ∫ y in poly.enclosedRegion, cauchyEllipticPDF a₁ a₂ b₁ b₂ ρ y =
      (2 * Real.pi)⁻¹ * ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
        (gnomonicInv (d := 2) '' polyStd.enclosedRegion)).toReal := by
  intro polyStd
  have hell := eq_integral_elliptical a₁ a₂ hb₁ hb₂ hρ (measurableSet_enclosedRegion poly)
  have himg : lscInverse a₁ a₂ b₁ b₂ ρ '' poly.enclosedRegion = polyStd.enclosedRegion :=
    (enclosedRegion_map_lscInverse a₁ a₂ hb₁ hb₂ hρ poly).symm
  rw [himg] at hell
  exact ⟨hell.1, hell.2.2⟩

/-- **Section 5 Arbitrary Simple Polygon Integration (elliptical Cauchy)**: triangulation of the
inverse-warped simple polygon `polyStd` expresses the elliptical polygonal integral as a finite sum
of normalized spherical triangle excesses. -/
theorem exists_triangulation_integral_cauchyElliptic {n : ℕ} [NeZero n] (a₁ a₂ : ℝ) {b₁ b₂ ρ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hρ : ρ ∈ Ioo (-1 : ℝ) 1)
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} (hS : poly.IsSimple ℝ) :
    let polyStd := poly.map (lscForwardAffineEquiv a₁ a₂ hb₁ hb₂ hρ).symm.toAffineMap
    ∃ (m : ℕ) (T : Fin m → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))),
      (∀ i k, (T i).points k ∈ Set.range polyStd) ∧
      ∫ y in poly.enclosedRegion, cauchyEllipticPDF a₁ a₂ b₁ b₂ ρ y =
        ∑ i : Fin m, (2 * Real.pi)⁻¹ *
          InnerProductGeometry.sphericalTriangleExcess
            (gnomonicInv ((T i).points 0))
            (gnomonicInv ((T i).points 1))
            (gnomonicInv ((T i).points 2)) := by
  intro polyStd
  have hSstd : polyStd.IsSimple ℝ := (isSimple_map_lscInverse_iff a₁ a₂ hb₁ hb₂ hρ poly).mpr hS
  obtain ⟨m, T, hv, _, _, _, hint, _⟩ := exists_triangulation_integral_cauchyStd hSstd
  refine ⟨m, T, hv, ?_⟩
  rw [(eq_integral_elliptical_polygon a₁ a₂ hb₁ hb₂ hρ poly).1, hint]

/-- **Section 5 Polygonal Variate Simulation (standard Cauchy)**: uniformly sampling the spherical
polygon `g_⊥⁻¹(poly.enclosedRegion)` and projecting via `g_⊥` simulates `cauchyStdMeasure`
conditioned on `poly.enclosedRegion` (which has positive measure whenever `poly.IsSimple ℝ`). -/
theorem cauchyStd_polygon_simulation_hasLaw {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    {W : Ω → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hW : HasLaw W
      ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))[|gnomonicInv ''
        poly.enclosedRegion]) P) :
    HasLaw (fun ω ↦ gnomonic (W ω)) (cauchyStdMeasure[|poly.enclosedRegion]) P :=
  cauchyStd_truncated_simulation_hasLaw (measurableSet_enclosedRegion poly) hW

/-- **Section 5 Polygonal Variate Simulation (elliptical Cauchy)**: uniformly sampling the
inverse-warped spherical polygon `g_⊥⁻¹(polyStd.enclosedRegion)` and transforming via `g_ℰ ∘ g_⊥`
simulates `cauchyEllipticMeasure` conditioned on `poly.enclosedRegion`. -/
theorem cauchyElliptic_polygon_simulation_hasLaw {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (a₁ a₂ : ℝ) {b₁ b₂ ρ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hρ : ρ ∈ Ioo (-1 : ℝ) 1)
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    {W : Ω → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hW : HasLaw W
      ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))[|gnomonicInv ''
        (poly.map (lscForwardAffineEquiv a₁ a₂ hb₁ hb₂ hρ).symm.toAffineMap).enclosedRegion])
      P) :
    HasLaw (fun ω ↦ lscForward a₁ a₂ b₁ b₂ ρ (gnomonic (W ω)))
      ((cauchyEllipticMeasure a₁ a₂ b₁ b₂ ρ)[|poly.enclosedRegion]) P := by
  have hW' : HasLaw W
      ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))[|gnomonicInv ''
        (lscInverse a₁ a₂ b₁ b₂ ρ '' poly.enclosedRegion)]) P := by
    rwa [← enclosedRegion_map_lscInverse a₁ a₂ hb₁ hb₂ hρ poly]
  exact cauchyElliptic_truncated_simulation_hasLaw a₁ a₂ hb₁ hb₂ hρ
    (measurableSet_enclosedRegion poly) hW'

end SimplePolygonalIntegrationAndSimulation

section ConcretePolygonalWitnesses

/-- Positive convex witness: `Polygon.unitSquarePolygon` satisfies joint non-vacuity, direct
Girard excess integration, and exact triangulation under standard and nontrivial elliptical
Cauchy parameters. -/
theorem unitSquarePolygon_cauchy_witness :
    0 < cauchyStdMeasure Polygon.unitSquarePolygon.enclosedRegion ∧
    ∫ x in Polygon.unitSquarePolygon.enclosedRegion, cauchyStdPDF x =
      (2 * Real.pi)⁻¹ *
        ((∑ k : Fin 4, sphericalPolyInteriorAngle Polygon.unitSquarePolygon k) -
          (4 - 2) * Real.pi) ∧
    (∃ (m : ℕ) (T : Fin m → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))),
      ∫ x in Polygon.unitSquarePolygon.enclosedRegion, cauchyStdPDF x =
        ∑ i : Fin m, (2 * Real.pi)⁻¹ *
          InnerProductGeometry.sphericalTriangleExcess
            (gnomonicInv ((T i).points 0))
            (gnomonicInv ((T i).points 1))
            (gnomonicInv ((T i).points 2))) ∧
    ∫ y in Polygon.unitSquarePolygon.enclosedRegion, cauchyEllipticPDF 1 (-1) 2 3 (1 / 2) y =
      ∫ x in (Polygon.unitSquarePolygon.map
        (lscForwardAffineEquiv 1 (-1) (b₁ := 2) (b₂ := 3) (ρ := 1 / 2)
          (by norm_num) (by norm_num)
          ⟨by norm_num, by norm_num⟩).symm.toAffineMap).enclosedRegion, cauchyStdPDF x := by
  have hpos :=
    (isSimple_enclosedRegion_measure_pos Polygon.isStrictlyPosConvex_unitSquarePolygon.isSimple).2.1
  have hgir :=
    integral_simple_polygon_cauchyStd_girard Polygon.isStrictlyPosConvex_unitSquarePolygon.isSimple
  rw [show ((4 : ℕ) : ℝ) = 4 by norm_num] at hgir
  obtain ⟨m, T, _, _, _, _, hint, _⟩ :=
    exists_triangulation_integral_cauchyStd Polygon.isStrictlyPosConvex_unitSquarePolygon.isSimple
  have hell := (eq_integral_elliptical_polygon 1 (-1) (b₁ := 2) (b₂ := 3) (ρ := 1 / 2)
    (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ Polygon.unitSquarePolygon).1
  exact ⟨hpos, hgir, ⟨m, T, hint⟩, hell⟩

/-- Positive non-convex witness: the reflex `Polygon.dartPolygon` satisfies positive conditioning,
direct Girard $4$-gon excess integration, and exact Girard triangulation integration. -/
theorem dartPolygon_cauchy_witness :
    0 < cauchyStdMeasure Polygon.dartPolygon.enclosedRegion ∧
    ∫ x in Polygon.dartPolygon.enclosedRegion, cauchyStdPDF x =
      (2 * Real.pi)⁻¹ *
        ((∑ k : Fin 4, sphericalPolyInteriorAngle Polygon.dartPolygon k) -
          (4 - 2) * Real.pi) ∧
    ∃ (m : ℕ) (T : Fin m → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))),
      ∫ x in Polygon.dartPolygon.enclosedRegion, cauchyStdPDF x =
        ∑ i : Fin m, (2 * Real.pi)⁻¹ *
          InnerProductGeometry.sphericalTriangleExcess
            (gnomonicInv ((T i).points 0))
            (gnomonicInv ((T i).points 1))
            (gnomonicInv ((T i).points 2)) := by
  have hpos := (isSimple_enclosedRegion_measure_pos Polygon.isSimple_dartPolygon).2.1
  have hgir := integral_simple_polygon_cauchyStd_girard Polygon.isSimple_dartPolygon
  rw [show ((4 : ℕ) : ℝ) = 4 by norm_num] at hgir
  obtain ⟨m, T, _, _, _, _, hint, _⟩ :=
    exists_triangulation_integral_cauchyStd Polygon.isSimple_dartPolygon
  exact ⟨hpos, hgir, m, T, hint⟩

end ConcretePolygonalWitnesses

end

end Papers.arxiv_1909_07605

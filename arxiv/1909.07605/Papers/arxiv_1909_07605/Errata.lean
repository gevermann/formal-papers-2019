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

public import Papers.arxiv_1909_07605.Algorithms
public import Papers.arxiv_1909_07605.EllipticalDomainsAndStudentT

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Formalization Notes: Counterexamples and Sharp Repaired Statements

This module records compiling counterexamples on genuine geometric domains satisfying every
standing assumption of `arXiv:1909.07605v1`, together with sharp repaired statements, for the two
quantitative discrepancies found in the compiled text of `cauchy.tex`:

1. **Missing `(2π)⁻¹` normalization factor in Section 5 (Eq. (20), line 765) and
   Section 7 Appendix (Listing 1, `IntegrateCauchyStd`, line 1091)**:
   * Printed formula gives the spherical solid angle `area_{S²}(g_⊥⁻¹(P)) = ∑ A_k - (N - 2)π`,
     whereas Section 3 (Eqs. (9)–(10)) defines
     `∫_P f_std(x) dx = (2π)⁻¹ * solid_angle(g_⊥⁻¹(P))`.
   * Disproved on `rightUnitTriangle` (`erratum_eq_solid_angle_counterexample_triangle`) and on
     `Polygon.unitSquarePolygon` (`erratum_eq_solid_angle_counterexample_unitSquare`), and repaired
     in `repaired_eq_solid_angle`.
2. **Power-law exponent offset in Section 6 (`On Student Distributions`, Eqs. (21)–(24),
   lines 825--843)**:
   * Weighting the directional measure `dω` on `Ω = g_⊥⁻¹(D)` by `ω₃^ν` (`ν ≥ 1`) gives
     `(x₁² + x₂² + 1)^(-(3 + ν) / 2) dx` rather than `(x₁² + x₂² + 1)^(-(2 + ν) / 2) dx`; the
     latter integrand requires the directional weight `ω₃^(ν - 1)`.
   * Disproved for every `ν : ℝ` on the unit disk `Metric.closedBall 0 1`
     (`erratum_student_powerlaw_counterexample`, with concrete witness `ν = 2`), and repaired in
     `repaired_student_powerlaw_identity`.

## Source correspondence

* Section 5 (Eq. (20), line 765) & Section 7 (Listing 1, `IntegrateCauchyStd`, line 1091):
  `erratum_eq_solid_angle_counterexample_triangle`,
  `erratum_eq_solid_angle_counterexample_unitSquare`, `repaired_eq_solid_angle`.
* Section 6 (`On Student Distributions`, Eqs. (21)–(24), lines 825--843):
  `erratum_student_powerlaw_counterexample`,
  `erratum_student_powerlaw_counterexample_nu_two`, `repaired_student_powerlaw_identity`.
-/

@[expose] public section

namespace Papers.arxiv_1909_07605

noncomputable section

open EuclideanGeometry MeasureTheory Measure Metric Set
open scoped ENNReal

section PolygonalSolidAngleFactorErratum

/-- **Erratum 1 counterexample (triangle)**: on `rightUnitTriangle`, the unnormalized Girard
solid angle `sphericalTriangleExcess` strictly exceeds `∫ x in rightUnitTriangle, cauchyStdPDF x`
by a factor of `2π` and is not equal to it (`eq_solid_angle`, line 765). -/
theorem erratum_eq_solid_angle_counterexample_triangle :
    InnerProductGeometry.sphericalTriangleExcess
        (gnomonicInv (rightUnitTriangle.points 0))
        (gnomonicInv (rightUnitTriangle.points 1))
        (gnomonicInv (rightUnitTriangle.points 2)) ≠
      ∫ x in convexHull ℝ (Set.range rightUnitTriangle.points), cauchyStdPDF x ∧
    ∫ x in convexHull ℝ (Set.range rightUnitTriangle.points), cauchyStdPDF x <
      InnerProductGeometry.sphericalTriangleExcess
        (gnomonicInv (rightUnitTriangle.points 0))
        (gnomonicInv (rightUnitTriangle.points 1))
        (gnomonicInv (rightUnitTriangle.points 2)) := by
  have hex : 0 < InnerProductGeometry.sphericalTriangleExcess
      (gnomonicInv (rightUnitTriangle.points 0))
      (gnomonicInv (rightUnitTriangle.points 1))
      (gnomonicInv (rightUnitTriangle.points 2)) :=
    InnerProductGeometry.sphericalTriangleExcess_pos
      (linearIndependent_gnomonicInv_triangle rightUnitTriangle)
  have hint : ∫ x in convexHull ℝ (Set.range rightUnitTriangle.points), cauchyStdPDF x =
      (2 * Real.pi)⁻¹ * InnerProductGeometry.sphericalTriangleExcess
        (gnomonicInv (rightUnitTriangle.points 0))
        (gnomonicInv (rightUnitTriangle.points 1))
        (gnomonicInv (rightUnitTriangle.points 2)) :=
    integral_triangle_cauchyStd rightUnitTriangle
  have hpi : (2 * Real.pi)⁻¹ < 1 := by
    have hgt : (1 : ℝ) < 2 * Real.pi := by linarith [Real.two_le_pi]
    exact (inv_lt_one_iff₀.mpr (Or.inr hgt))
  have hlt : ∫ x in convexHull ℝ (Set.range rightUnitTriangle.points), cauchyStdPDF x <
      InnerProductGeometry.sphericalTriangleExcess
        (gnomonicInv (rightUnitTriangle.points 0))
        (gnomonicInv (rightUnitTriangle.points 1))
        (gnomonicInv (rightUnitTriangle.points 2)) := by
    rw [hint]
    nlinarith
  exact ⟨hlt.ne', hlt⟩

/-- **Erratum 1 counterexample (`Polygon.unitSquarePolygon`)**: the unnormalized solid-angle
algorithm `integrateCauchyStdSolidAngle` (`IntegrateCauchyStd`, line 1091) differs from the
standard Cauchy integral `∫ x in P.enclosedRegion, cauchyStdPDF x` by the factor `2π`. -/
theorem erratum_eq_solid_angle_counterexample_unitSquare :
    integrateCauchyStdSolidAngle Polygon.unitSquarePolygon =
      (2 * Real.pi) * ∫ x in Polygon.unitSquarePolygon.enclosedRegion, cauchyStdPDF x ∧
    integrateCauchyStdSolidAngle Polygon.unitSquarePolygon ≠
      ∫ x in Polygon.unitSquarePolygon.enclosedRegion, cauchyStdPDF x ∧
    ∫ x in Polygon.unitSquarePolygon.enclosedRegion, cauchyStdPDF x <
      integrateCauchyStdSolidAngle Polygon.unitSquarePolygon := by
  have hS := Polygon.isStrictlyPosConvex_unitSquarePolygon.isSimple
  have hint := (integrateCauchyStd_eq_integral hS).1
  rw [integrateCauchyStd_def] at hint
  have hpi0 : (2 * Real.pi) ≠ 0 := by positivity
  have hratio : integrateCauchyStdSolidAngle Polygon.unitSquarePolygon =
      (2 * Real.pi) * ∫ x in Polygon.unitSquarePolygon.enclosedRegion, cauchyStdPDF x := by
    rw [← hint]
    field_simp [hpi0]
  have hpos : 0 < ∫ x in Polygon.unitSquarePolygon.enclosedRegion, cauchyStdPDF x := by
    rw [← hint]
    exact unitSquarePolygon_cauchy_witness.1 |> fun _ ↦
      appendix_algorithms_positive_witness.1
  have hgt : (1 : ℝ) < 2 * Real.pi := by linarith [Real.two_le_pi]
  have hlt : ∫ x in Polygon.unitSquarePolygon.enclosedRegion, cauchyStdPDF x <
      integrateCauchyStdSolidAngle Polygon.unitSquarePolygon := by
    rw [hratio]
    nlinarith
  exact ⟨hratio, hlt.ne', hlt⟩

/-- **Sharp repair of `eq_solid_angle` and `IntegrateCauchyStd`**: restoring the `(2π)⁻¹` factor
gives exact equality for every nonempty simple $N$-gon. -/
theorem repaired_eq_solid_angle {n : ℕ} [NeZero n]
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} (hS : poly.IsSimple ℝ) :
    (2 * Real.pi)⁻¹ * ((∑ k : Fin n, sphericalPolyInteriorAngle poly k) - ((n : ℝ) - 2) * Real.pi) =
      ∫ x in poly.enclosedRegion, cauchyStdPDF x :=
  (integral_simple_polygon_cauchyStd_girard hS).symm

end PolygonalSolidAngleFactorErratum

section StudentPowerLawErratum

/-- **Erratum 2 counterexample (Section 6, lines 825--843)**: on the unit disk
`D = Metric.closedBall 0 1`, for every degree-of-freedom parameter `ν : ℝ` (including all `ν ≥ 1`),
integrating `ω₃ ^ ν` over `g_⊥⁻¹(D)` is strictly smaller than
`∫ x in D, (x₁² + x₂² + 1) ^ (-(2 + ν) / 2)`. -/
theorem erratum_student_powerlaw_counterexample (ν : ℝ) :
    let D : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    ∫ ω in gnomonicInv (d := 2) '' D, ((ω : EuclideanSpace ℝ (Fin 3)) 2) ^ ν
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere <
      ∫ x in D, (x 0 ^ 2 + x 1 ^ 2 + 1) ^ (-(2 + ν) / 2) ∧
    ∫ ω in gnomonicInv (d := 2) '' D, ((ω : EuclideanSpace ℝ (Fin 3)) 2) ^ ν
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere ≠
      ∫ x in D, (x 0 ^ 2 + x 1 ^ 2 + 1) ^ (-(2 + ν) / 2) := by
  intro D
  have hD_meas : MeasurableSet D := isClosed_closedBall.measurableSet
  rw [integral_toSphere_rpow_nu_eq_shiftedKernel (ν := ν) hD_meas]
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x 0 ^ 2 + x 1 ^ 2 + 1) ^ (-(3 + ν) / 2)
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x 0 ^ 2 + x 1 ^ 2 + 1) ^ (-(2 + ν) / 2)
  have hf_cont : Continuous f := by
    refine Continuous.rpow (by fun_prop) continuous_const fun x ↦ Or.inl ?_
    positivity
  have hg_cont : Continuous g := by
    refine Continuous.rpow (by fun_prop) continuous_const fun x ↦ Or.inl ?_
    positivity
  have hf_int : IntegrableOn f D volume :=
    hf_cont.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
  have hg_int : IntegrableOn g D volume :=
    hg_cont.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
  have hle : ∀ x ∈ D, 0 ≤ g x - f x := fun x _ ↦ by
    have hbase : 1 ≤ x 0 ^ 2 + x 1 ^ 2 + 1 := by
      linarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hexp : -(3 + ν) / 2 ≤ -(2 + ν) / 2 := by linarith
    exact sub_nonneg.mpr (Real.rpow_le_rpow_of_exponent_le hbase hexp)
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
  let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall c (1 / 4)
  have hB_meas : MeasurableSet B := isClosed_closedBall.measurableSet
  have hc_norm : ‖c‖ = 1 / 2 := by
    have hsq : ‖c‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [c]
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  have hB_sub : B ⊆ D := by
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖x‖ = ‖(x - c) + c‖ := by congr 1; abel
      _ ≤ ‖x - c‖ + ‖c‖ := norm_add_le _ _
      _ ≤ 1 / 4 + 1 / 2 := add_le_add hx hc_norm.le
      _ ≤ 1 := by norm_num
  have hdiff_lb : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ B, δ ≤ g x - f x := by
    let fac : ℝ := min 1 ((2 : ℝ) ^ (-(3 + ν) / 2))
    have hfac_pos : 0 < fac := lt_min zero_lt_one (Real.rpow_pos_of_pos (by norm_num) _)
    let δ : ℝ := fac * (√(17 / 16 : ℝ) - 1)
    have h17 : (1 : ℝ) < √(17 / 16 : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    have hδ_pos : 0 < δ := mul_pos hfac_pos (sub_pos.mpr h17)
    refine ⟨δ, hδ_pos, fun x hx ↦ ?_⟩
    have hxD : x ∈ D := hB_sub hx
    rw [Metric.mem_closedBall, dist_zero_right] at hxD
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    have hnorm_lb : (1 / 4 : ℝ) ≤ ‖x‖ := by
      have hc_le : ‖c‖ ≤ ‖x‖ + ‖x - c‖ := by
        calc ‖c‖ = ‖x - (x - c)‖ := by congr 1; abel
          _ ≤ ‖x‖ + ‖x - c‖ := norm_sub_le _ _
      linarith
    have hax_sq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs]
    have hax_lb : (17 / 16 : ℝ) ≤ x 0 ^ 2 + x 1 ^ 2 + 1 := by
      have hsq : (1 / 4 : ℝ) ^ 2 ≤ ‖x‖ ^ 2 :=
        (sq_le_sq₀ (by norm_num) (norm_nonneg x)).mpr hnorm_lb
      rw [hax_sq] at hsq
      linarith
    have hax_ub : x 0 ^ 2 + x 1 ^ 2 + 1 ≤ 2 := by
      have hsq : ‖x‖ ^ 2 ≤ (1 : ℝ) ^ 2 := sq_le_sq₀ (norm_nonneg x) zero_le_one |>.mpr hxD
      rw [hax_sq] at hsq
      linarith
    have hax_one : (1 : ℝ) ≤ x 0 ^ 2 + x 1 ^ 2 + 1 := by linarith
    have hax_pos : 0 < x 0 ^ 2 + x 1 ^ 2 + 1 := by positivity
    have hpow_lb : fac ≤ f x := by
      dsimp only [f, fac]
      rcases le_or_gt 0 (-(3 + ν) / 2) with hexp | hexp
      · exact (min_le_left _ _).trans (Real.one_le_rpow hax_one hexp)
      · exact (min_le_right _ _).trans
          (Real.rpow_le_rpow_of_nonpos hax_pos hax_ub hexp.le)
    have hsqrt_lb : √(17 / 16 : ℝ) - 1 ≤ √(x 0 ^ 2 + x 1 ^ 2 + 1) - 1 :=
      sub_le_sub_right (Real.sqrt_le_sqrt hax_lb) 1
    have hg_eq : g x = f x * √(x 0 ^ 2 + x 1 ^ 2 + 1) := by
      dsimp only [f, g]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hax_pos]
      congr 1
      ring
    calc δ = fac * (√(17 / 16 : ℝ) - 1) := rfl
      _ ≤ f x * (√(x 0 ^ 2 + x 1 ^ 2 + 1) - 1) :=
          mul_le_mul hpow_lb hsqrt_lb (sub_nonneg.mpr h17.le) (Real.rpow_nonneg hax_pos.le _)
      _ = g x - f x := by rw [hg_eq]; ring
  obtain ⟨δ, hδ_pos, hdiffB⟩ := hdiff_lb
  have hB_vol : 0 < volume.real B := by
    rw [Measure.real_def, EuclideanSpace.volume_closedBall_fin_two]
    have hpos_v : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 4 : ℝ) ^ 2 * ENNReal.ofReal Real.pi := by
      refine ENNReal.mul_pos (pow_ne_zero 2 (ENNReal.ofReal_pos.mpr (by norm_num)).ne')
        (ENNReal.ofReal_pos.mpr Real.pi_pos).ne'
    exact ENNReal.toReal_pos hpos_v.ne'
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)
  have hB_int : 0 < ∫ x in B, (g x - f x) := by
    have hconst : δ * volume.real B = ∫ _ in B, δ := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    have hconst_pos : 0 < δ * volume.real B := mul_pos hδ_pos hB_vol
    have hle_B : ∫ _ in B, δ ≤ ∫ x in B, (g x - f x) :=
      setIntegral_mono_on (integrableOn_const (hs := measure_closedBall_lt_top.ne))
        ((hg_int.sub hf_int).mono_set hB_sub) hB_meas hdiffB
    linarith
  have hD_int : ∫ x in B, (g x - f x) ≤ ∫ x in D, (g x - f x) :=
    setIntegral_mono_set (hg_int.sub hf_int)
      (ae_restrict_of_forall_mem hD_meas hle) hB_sub.eventuallySubset
  have hsub_pos : 0 < (∫ x in D, g x) - (∫ x in D, f x) := by
    rw [← integral_sub hg_int hf_int]
    linarith
  have hlt : ∫ x in D, f x < ∫ x in D, g x := sub_pos.mp hsub_pos
  exact ⟨hlt, hlt.ne⟩

/-- Concrete Student-$t$ counterexample witness at `ν = 2`. -/
theorem erratum_student_powerlaw_counterexample_nu_two :
    let D : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    ∫ ω in gnomonicInv (d := 2) '' D, ((ω : EuclideanSpace ℝ (Fin 3)) 2) ^ (2 : ℝ)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere ≠
      ∫ x in D, (x 0 ^ 2 + x 1 ^ 2 + 1) ^ (-(2 + (2 : ℝ)) / 2) :=
  (erratum_student_powerlaw_counterexample 2).2

/-- **Sharp repair of Section 6 Student-$t$ directional identity**: weighting `dω` on `g_⊥⁻¹(D)`
by `ω₃ ^ (ν - 1)` produces `(x₁² + x₂² + 1) ^ (-(2 + ν) / 2) dx`. -/
theorem repaired_student_powerlaw_identity (ν : ℝ)
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hD : MeasurableSet D) :
    ∫ ω in gnomonicInv (d := 2) '' D, ((ω : EuclideanSpace ℝ (Fin 3)) 2) ^ (ν - 1)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
      ∫ x in D, (x 0 ^ 2 + x 1 ^ 2 + 1) ^ (-(2 + ν) / 2) :=
  integral_toSphere_rpow_nu_sub_one_eq_studentKernel (ν := ν) hD

end StudentPowerLawErratum

end

end Papers.arxiv_1909_07605

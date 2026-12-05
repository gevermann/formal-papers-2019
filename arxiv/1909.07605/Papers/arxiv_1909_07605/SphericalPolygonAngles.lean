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

public import PaperLib.Geometry.Polygon.Triangulation
public import Papers.arxiv_1909_07605.PolygonTriangles

/-!
# Spherical Polygon Interior Angles and Arbitrary Simple N-Gon Girard Formula

This module formalizes Girard's solid-angle formula for arbitrary simple $N$-gons (convex or
non-convex) under the inverse gnomonic projection $g_\perp^{-1}$, completing the exact geometric
characterization of Section 5 (Eq. (20)):

* `Papers.arxiv_1909_07605.planarCross`, `Papers.arxiv_1909_07605.gnomonicSectorAngle`:
  oriented spherical sector angle in $[0, 2\pi)$ on the tangent space
  $T_{g_\perp^{-1}(p)} S^2$, coinciding with `Polygon.ccwAngle` in a positively oriented
  orthonormal frame and agreeing with `InnerProductGeometry.sphericalAngle` on convex corners.
* `Papers.arxiv_1909_07605.sphericalPolyInteriorAngle`: the intrinsic oriented spherical interior
  angle $A_k(\Omega) \in (0, 2\pi)$ at vertex $k$ of the spherical polygon
  $\Omega = g_\perp^{-1}(P)$ subtended by any planar polygon $P$.
* `Papers.arxiv_1909_07605.eq_solid_angle_simple`: Girard's theorem for arbitrary simple $N$-gons:
  $\mathrm{area}_{S^2}(g_\perp^{-1}(P)) = \sum_{k=0}^{N-1} A_k(\Omega) - (N - 2)\pi$.
* `Papers.arxiv_1909_07605.integral_simple_polygon_cauchyStd_girard`,
  `Papers.arxiv_1909_07605.integral_simple_polygon_cauchyElliptic_girard`: normalized standard
  and elliptical bivariate projective-Cauchy integrals over arbitrary simple $N$-gons via Girard's
  formula.

## Source correspondence

* Section 5 (Polygonal Integration / Eq. (20) for arbitrary $N$-gons): all declarations below.

## Formalization notes

* Section 5 Eq. (20) omits the factor $(2\pi)^{-1}$ relative to Section 3 Eqs. (9)–(10); here
  `eq_solid_angle_simple` states the exact spherical solid angle while
  `integral_simple_polygon_cauchyStd_girard` and `integral_simple_polygon_cauchyElliptic_girard`
  include the $(2\pi)^{-1}$ factor.
-/

@[expose] public section

namespace Papers.arxiv_1909_07605

noncomputable section

open EuclideanGeometry MeasureTheory Measure Metric ProbabilityTheory Set
open scoped ENNReal Matrix RealInnerProductSpace

section GnomonicSectorAngles

/-- Planar signed cross product `u₀ v₁ - u₁ v₀` in `EuclideanSpace ℝ (Fin 2)`. -/
def planarCross (u v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- Definitional unfolding of `planarCross`. -/
theorem planarCross_def (u v : EuclideanSpace ℝ (Fin 2)) :
    planarCross u v = u 0 * v 1 - u 1 * v 0 := rfl

private lemma planarCross_eq_im_div {u v : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0) :
    (planeToComplexL2 v / planeToComplexL2 u).im = planarCross u v / ‖u‖ ^ 2 := by
  have hu2 : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs]
  rw [Complex.div_im, planeToComplexL2_re, planeToComplexL2_im, planeToComplexL2_re,
    planeToComplexL2_im, Complex.normSq_apply, planeToComplexL2_re, planeToComplexL2_im,
    ← sub_div, hu2, planarCross_def]
  have hn : ‖u‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hu)).ne'
  ring

private lemma im_div_planeToComplexL2_pos_iff {u v : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0) :
    0 < (planeToComplexL2 v / planeToComplexL2 u).im ↔ 0 < planarCross u v := by
  rw [planarCross_eq_im_div hu, div_pos_iff_of_pos_right (sq_pos_of_pos (norm_pos_iff.mpr hu))]

/-- Oriented spherical sector angle in `[0, 2π)` on the tangent plane `T_{g_⊥⁻¹(p)} S²` swept
counterclockwise from `dg_⊥⁻¹(p)(u)` to `dg_⊥⁻¹(p)(v)`. -/
def gnomonicSectorAngle (p u v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if 0 ≤ planarCross u v then
    InnerProductGeometry.angle (gnomonicInvFDeriv 2 p u) (gnomonicInvFDeriv 2 p v)
  else
    2 * Real.pi - InnerProductGeometry.angle (gnomonicInvFDeriv 2 p u) (gnomonicInvFDeriv 2 p v)

/-- Definitional unfolding of `gnomonicSectorAngle`. -/
theorem gnomonicSectorAngle_def (p u v : EuclideanSpace ℝ (Fin 2)) :
    gnomonicSectorAngle p u v =
      if 0 ≤ planarCross u v then
        InnerProductGeometry.angle (gnomonicInvFDeriv 2 p u) (gnomonicInvFDeriv 2 p v)
      else
        2 * Real.pi -
          InnerProductGeometry.angle (gnomonicInvFDeriv 2 p u) (gnomonicInvFDeriv 2 p v) :=
  rfl

/-- Negating both tangent vectors preserves `gnomonicSectorAngle`. -/
theorem gnomonicSectorAngle_neg_neg (p u v : EuclideanSpace ℝ (Fin 2)) :
    gnomonicSectorAngle p (-u) (-v) = gnomonicSectorAngle p u v := by
  have hc : planarCross (-u) (-v) = planarCross u v := by
    simp only [planarCross_def, PiLp.neg_apply]
    ring
  rw [gnomonicSectorAngle_def, gnomonicSectorAngle_def, hc, map_neg, map_neg,
    InnerProductGeometry.angle_neg_neg]

/-- Straight sector angle: `gnomonicSectorAngle p u (-u) = π` for every nonzero `u`. -/
theorem gnomonicSectorAngle_neg_right (p : EuclideanSpace ℝ (Fin 2))
    {u : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0) :
    gnomonicSectorAngle p u (-u) = Real.pi := by
  have hc : planarCross u (-u) = 0 := by
    simp only [planarCross_def, PiLp.neg_apply]
    ring
  have hL : gnomonicInvFDeriv 2 p u ≠ 0 := by
    intro h0
    have hinj := injective_fderiv_gnomonicInvVec p
    rw [fderiv_gnomonicInvVec] at hinj
    exact hu (hinj (h0.trans (map_zero _).symm))
  rw [gnomonicSectorAngle_def, hc, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h), map_neg]
  exact InnerProductGeometry.angle_self_neg_of_ne_zero hL

private lemma gnomonicInvFDeriv_apply_eq_zero_iff (p u : EuclideanSpace ℝ (Fin 2)) :
    gnomonicInvFDeriv 2 p u = 0 ↔ u = 0 := by
  have hinj := injective_fderiv_gnomonicInvVec p
  rw [fderiv_gnomonicInvVec] at hinj
  exact ⟨fun h ↦ hinj (h.trans (map_zero _).symm), fun h ↦ h ▸ map_zero _⟩

private lemma cross_sub_left (u₁ u₂ v : EuclideanSpace ℝ (Fin 3)) :
    (u₁ - u₂).cross v = u₁.cross v - u₂.cross v := by
  rw [sub_eq_add_neg, EuclideanSpace.cross_add_left, show -u₂ = (-1 : ℝ) • u₂ by simp,
    EuclideanSpace.cross_smul_left, neg_one_smul, sub_eq_add_neg]

private lemma cross_sub_right (u v₁ v₂ : EuclideanSpace ℝ (Fin 3)) :
    u.cross (v₁ - v₂) = u.cross v₁ - u.cross v₂ := by
  rw [sub_eq_add_neg, EuclideanSpace.cross_add_right, show -v₂ = (-1 : ℝ) • v₂ by simp,
    EuclideanSpace.cross_smul_right, neg_one_smul, sub_eq_add_neg]

private lemma tripleProd_planePoint_basis (p u v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace.tripleProd (planePoint p) (planeLinearEmb 2 u) (planeLinearEmb 2 v) =
      planarCross u v := by
  rw [EuclideanSpace.tripleProd_eq_det, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hp0 : (planePoint p).ofLp 0 = p 0 := planePoint_castSucc p 0
  have hp1 : (planePoint p).ofLp 1 = p 1 := planePoint_castSucc p 1
  have hp2 : (planePoint p).ofLp 2 = 1 := planePoint_last p
  have hu0 : (planeLinearEmb 2 u).ofLp 0 = u 0 := planeLinearEmb_castSucc u 0
  have hu1 : (planeLinearEmb 2 u).ofLp 1 = u 1 := planeLinearEmb_castSucc u 1
  have hu2 : (planeLinearEmb 2 u).ofLp 2 = 0 := planeLinearEmb_last u
  have hv0 : (planeLinearEmb 2 v).ofLp 0 = v 0 := planeLinearEmb_castSucc v 0
  have hv1 : (planeLinearEmb 2 v).ofLp 1 = v 1 := planeLinearEmb_castSucc v 1
  have hv2 : (planeLinearEmb 2 v).ofLp 2 = 0 := planeLinearEmb_last v
  rw [hp0, hp1, hp2, hu0, hu1, hu2, hv0, hv1, hv2, planarCross_def]
  ring

private lemma tripleProd_gnomonicInv_fderiv (p u v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace.tripleProd (gnomonicInvVec p) (gnomonicInvFDeriv 2 p u)
        (gnomonicInvFDeriv 2 p v) =
      planarCross u v * (‖planePoint p‖ ^ 3)⁻¹ := by
  let r := ‖planePoint p‖
  have hr : 0 < r := lt_of_lt_of_le zero_lt_one (one_le_norm_planePoint p)
  let ω : EuclideanSpace ℝ (Fin 3) := gnomonicInvVec p
  let x₁ : EuclideanSpace ℝ (Fin 3) := r⁻¹ • (planeLinearEmb 2 u : EuclideanSpace ℝ (Fin 3))
  let x₂ : EuclideanSpace ℝ (Fin 3) := r⁻¹ • (planeLinearEmb 2 v : EuclideanSpace ℝ (Fin 3))
  let c₁ := (r ^ 2)⁻¹ * ⟪p, u⟫
  let c₂ := (r ^ 2)⁻¹ * ⟪p, v⟫
  have hu : (gnomonicInvFDeriv 2 p u : EuclideanSpace ℝ (Fin 3)) = x₁ - c₁ • ω := by
    rw [gnomonicInvFDeriv_apply]
    dsimp only [x₁, c₁, ω]
    rw [gnomonicInvVec_def, smul_smul, smul_smul]
    congr 1
    congr 1
    dsimp only [r]
    field_simp [hr.ne']
  have hv : (gnomonicInvFDeriv 2 p v : EuclideanSpace ℝ (Fin 3)) = x₂ - c₂ • ω := by
    rw [gnomonicInvFDeriv_apply]
    dsimp only [x₂, c₂, ω]
    rw [gnomonicInvVec_def, smul_smul, smul_smul]
    congr 1
    congr 1
    dsimp only [r]
    field_simp [hr.ne']
  have hω_eq : ω = r⁻¹ • (planePoint p : EuclideanSpace ℝ (Fin 3)) := rfl
  have hx₁_eq : x₁ = r⁻¹ • (planeLinearEmb 2 u : EuclideanSpace ℝ (Fin 3)) := rfl
  have hx₂_eq : x₂ = r⁻¹ • (planeLinearEmb 2 v : EuclideanSpace ℝ (Fin 3)) := rfl
  change ⟪ω, (gnomonicInvFDeriv 2 p u : EuclideanSpace ℝ (Fin 3)).cross
    (gnomonicInvFDeriv 2 p v : EuclideanSpace ℝ (Fin 3))⟫ = _
  rw [hu, hv, cross_sub_left, cross_sub_right, cross_sub_right]
  simp only [EuclideanSpace.cross_smul_left, EuclideanSpace.cross_smul_right,
    EuclideanSpace.cross_self, smul_zero, sub_zero, inner_sub_right, real_inner_smul_right,
    EuclideanSpace.inner_cross_self, EuclideanSpace.inner_self_cross, mul_zero]
  rw [hω_eq, hx₁_eq, hx₂_eq, EuclideanSpace.cross_smul_left, EuclideanSpace.cross_smul_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
    ← EuclideanSpace.tripleProd_def, tripleProd_planePoint_basis p u v]
  dsimp only [r] at hr ⊢
  field_simp [hr.ne']

private lemma orthonormal_tangentFrame (p : EuclideanSpace ℝ (Fin 2)) :
    let L := gnomonicInvFDeriv 2 p
    let ω := gnomonicInvVec p
    let e₀ := EuclideanSpace.basisFun (Fin 2) ℝ 0
    let u₀ := ‖L e₀‖⁻¹ • L e₀
    let u₁ := ω.cross u₀
    ‖ω‖ = 1 ∧ ‖u₀‖ = 1 ∧ ‖u₁‖ = 1 ∧
      ⟪ω, u₀⟫ = 0 ∧ ⟪ω, u₁⟫ = 0 ∧ ⟪u₀, u₁⟫ = 0 ∧
      u₀.cross u₁ = ω := by
  intro L ω e₀ u₀ u₁
  have he₀ : e₀ ≠ 0 := by
    intro h0
    have := congrArg norm h0
    simp [e₀] at this
  have hLe₀ : L e₀ ≠ 0 := fun h0 ↦ he₀ ((gnomonicInvFDeriv_apply_eq_zero_iff p e₀).mp h0)
  have hnorm_Le₀ : 0 < ‖L e₀‖ := norm_pos_iff.mpr hLe₀
  have hω : ‖ω‖ = 1 := norm_gnomonicInvVec p
  have hu₀ : ‖u₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_Le₀.le),
      inv_mul_cancel₀ hnorm_Le₀.ne']
  have hωu₀ : ⟪ω, u₀⟫ = 0 := by
    have hperp := inner_gnomonicInvVec_fderiv p e₀
    rw [fderiv_gnomonicInvVec] at hperp
    dsimp only [u₀, L, ω]
    rw [real_inner_smul_right, hperp, mul_zero]
  have hωu₁ : ⟪ω, u₁⟫ = 0 := EuclideanSpace.inner_self_cross ω u₀
  have hu₀u₁ : ⟪u₀, u₁⟫ = 0 := EuclideanSpace.inner_cross_self ω u₀
  have hu₁ : ‖u₁‖ = 1 := by
    have hsq : ‖u₁‖ ^ 2 = 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_cross, hω, hu₀, hωu₀]
      norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have hcross : u₀.cross u₁ = ω := by
    have hu₀ω : ⟪u₀, ω⟫ = 0 := by
      rw [real_inner_comm]
      exact hωu₀
    dsimp only [u₁]
    rw [EuclideanSpace.cross_cross_right, real_inner_self_eq_norm_sq, hu₀, one_pow, one_smul,
      hu₀ω, zero_smul, sub_zero]
  exact ⟨hω, hu₀, hu₁, hωu₀, hωu₁, hu₀u₁, hcross⟩

private lemma tangentFrameMap_of_orthonormal
    (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    (ω u₀ u₁ : EuclideanSpace ℝ (Fin 3))
    (hω : ‖ω‖ = 1) (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1)
    (hωu₀ : ⟪ω, u₀⟫ = 0) (hωu₁ : ⟪ω, u₁⟫ = 0) (hu₀u₁ : ⟪u₀, u₁⟫ = 0)
    (hcross : u₀.cross u₁ = ω)
    (hL_inj : ∀ u, L u = 0 ↔ u = 0)
    (hL_perp : ∀ u, ⟪ω, L u⟫ = 0) :
    ∃ T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℂ,
      (∀ u, T u = 0 ↔ u = 0) ∧
      (∀ u v, ⟪T u, T v⟫ = ⟪L u, L v⟫) ∧
      (∀ u, ‖T u‖ = ‖L u‖) ∧
      (∀ u v, InnerProductGeometry.angle (T u) (T v) =
        InnerProductGeometry.angle (L u) (L v)) ∧
      (∀ u v, (T u).re * (T v).im - (T u).im * (T v).re =
        EuclideanSpace.tripleProd ω (L u) (L v)) := by
  have hu₀ω : ⟪u₀, ω⟫ = 0 := by rw [real_inner_comm]; exact hωu₀
  have hu₁ω : ⟪u₁, ω⟫ = 0 := by rw [real_inner_comm]; exact hωu₁
  have hu₁u₀ : ⟪u₁, u₀⟫ = 0 := by rw [real_inner_comm]; exact hu₀u₁
  have hω0 : ⟪ω, ω⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hω, one_pow]
  have hu₀0 : ⟪u₀, u₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu₀, one_pow]
  have hu₁1 : ⟪u₁, u₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu₁, one_pow]
  let b : Fin 3 → EuclideanSpace ℝ (Fin 3) := ![ω, u₀, u₁]
  have hon : Orthonormal ℝ b := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;> dsimp [b]
    · exact hω0
    · exact hωu₀
    · exact hωu₁
    · exact hu₀ω
    · exact hu₀0
    · exact hu₀u₁
    · exact hu₁ω
    · exact hu₁u₀
    · exact hu₁1
  have htop : Submodule.span ℝ (Set.range b) = ⊤ :=
    hon.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)
  have hexp : ∀ y : EuclideanSpace ℝ (Fin 3), ⟪ω, y⟫ = 0 →
      y = ⟪y, u₀⟫ • u₀ + ⟪y, u₁⟫ • u₁ := fun y hy ↦ by
    let z := y - (⟪y, u₀⟫ • u₀ + ⟪y, u₁⟫ • u₁)
    have hz_orth : z ∈ (Submodule.span ℝ (Set.range b))ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro w hw
      refine Submodule.span_induction (fun v ⟨i, hi⟩ ↦ ?_) (by simp)
        (fun _ _ _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
        (fun _ _ _ ha ↦ by rw [real_inner_smul_left, ha, mul_zero]) hw
      subst hi
      fin_cases i <;> dsimp [b, z]
      · rw [inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
          hy, hωu₀, hωu₁]
        ring
      · rw [inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_comm u₀ y, hu₀0, hu₀u₁]
        ring
      · rw [inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_comm u₁ y, hu₁u₀, hu₁1]
        ring
    rw [htop, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hz_orth
    exact sub_eq_zero.mp hz_orth
  have hL_exp : ∀ u : EuclideanSpace ℝ (Fin 2),
      L u = ⟪L u, u₀⟫ • u₀ + ⟪L u, u₁⟫ • u₁ := fun u ↦
    hexp (L u) (hL_perp u)
  let T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℂ :=
    { toFun := fun u ↦ ⟨⟪L u, u₀⟫, ⟪L u, u₁⟫⟩
      map_add' := fun u v ↦ Complex.ext (by simp [inner_add_left]) (by simp [inner_add_left])
      map_smul' := fun r u ↦ Complex.ext
        (by simp [real_inner_smul_left]) (by simp [real_inner_smul_left]) }
  have hinner : ∀ u v, ⟪T u, T v⟫ = ⟪L u, L v⟫ := fun u v ↦ by
    have hc : ⟪T u, T v⟫ = (T v * starRingEnd ℂ (T u)).re := Complex.inner (T u) (T v)
    rw [hc]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add]
    have hLu := hL_exp u
    have hLv := hL_exp v
    conv_rhs => rw [hLu, hLv]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hu₀0, hu₁1, hu₀u₁, hu₁u₀]
    dsimp only [T, LinearMap.coe_mk, AddHom.coe_mk]
    ring
  have hnorm : ∀ u, ‖T u‖ = ‖L u‖ := fun u ↦ by
    have hsq : ‖T u‖ ^ 2 = ‖L u‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hinner u u]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hzero : ∀ u, T u = 0 ↔ u = 0 := fun u ↦ by
    rw [← norm_eq_zero, hnorm u, norm_eq_zero, hL_inj]
  have hangle : ∀ u v, InnerProductGeometry.angle (T u) (T v) =
      InnerProductGeometry.angle (L u) (L v) := fun u v ↦ by
    rw [InnerProductGeometry.angle, InnerProductGeometry.angle, hinner, hnorm, hnorm]
  have hcrossT : ∀ u v, (T u).re * (T v).im - (T u).im * (T v).re =
      EuclideanSpace.tripleProd ω (L u) (L v) := fun u v ↦ by
    rw [EuclideanSpace.tripleProd_def]
    conv_rhs => rhs; rw [hL_exp u, hL_exp v]
    rw [EuclideanSpace.cross_add_left, EuclideanSpace.cross_add_right,
      EuclideanSpace.cross_add_right]
    simp only [EuclideanSpace.cross_smul_left, EuclideanSpace.cross_smul_right,
      EuclideanSpace.cross_self, smul_zero, zero_add, add_zero,
      EuclideanSpace.cross_anticomm u₀ u₁, hcross, smul_neg,
      inner_add_right, inner_neg_right, real_inner_smul_right, hω0]
    dsimp only [T, LinearMap.coe_mk, AddHom.coe_mk]
    ring
  exact ⟨T, hzero, hinner, hnorm, hangle, hcrossT⟩

private lemma exists_tangentFrameMap (p : EuclideanSpace ℝ (Fin 2)) :
    ∃ T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℂ,
      (∀ u, T u = 0 ↔ u = 0) ∧
      (∀ u v, ⟪T u, T v⟫ = ⟪gnomonicInvFDeriv 2 p u, gnomonicInvFDeriv 2 p v⟫) ∧
      (∀ u, ‖T u‖ = ‖gnomonicInvFDeriv 2 p u‖) ∧
      (∀ u v, InnerProductGeometry.angle (T u) (T v) =
        InnerProductGeometry.angle (gnomonicInvFDeriv 2 p u) (gnomonicInvFDeriv 2 p v)) ∧
      (∀ u v, (T u).re * (T v).im - (T u).im * (T v).re =
        planarCross u v * (‖planePoint p‖ ^ 3)⁻¹) := by
  let L := gnomonicInvFDeriv 2 p
  let ω := gnomonicInvVec p
  let e₀ := EuclideanSpace.basisFun (Fin 2) ℝ 0
  let u₀ := ‖L e₀‖⁻¹ • L e₀
  let u₁ := ω.cross u₀
  obtain ⟨hω, hu₀, hu₁, hωu₀, hωu₁, hu₀u₁, hcross⟩ := orthonormal_tangentFrame p
  obtain ⟨T, hzero, hinner, hnorm, hangle, htrip⟩ := tangentFrameMap_of_orthonormal
    L.toLinearMap ω u₀ u₁ hω hu₀ hu₁ hωu₀ hωu₁ hu₀u₁ hcross
    (gnomonicInvFDeriv_apply_eq_zero_iff p)
    (fun u ↦ by
      have h := inner_gnomonicInvVec_fderiv p u
      rwa [fderiv_gnomonicInvVec] at h)
  exact ⟨T, hzero, hinner, hnorm, hangle, fun u v ↦ by
    rw [htrip u v]
    exact tripleProd_gnomonicInv_fderiv p u v⟩

private lemma gnomonicSectorAngle_eq_ccwAngle {p u v : EuclideanSpace ℝ (Fin 2)}
    (hu : u ≠ 0) (hv : v ≠ 0) (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℂ)
    (hzero : ∀ w, T w = 0 ↔ w = 0)
    (hangle : ∀ x y, InnerProductGeometry.angle (T x) (T y) =
      InnerProductGeometry.angle (gnomonicInvFDeriv 2 p x) (gnomonicInvFDeriv 2 p y))
    (hcrossT : ∀ x y, (T x).re * (T y).im - (T x).im * (T y).re =
      planarCross x y * (‖planePoint p‖ ^ 3)⁻¹) :
    gnomonicSectorAngle p u v = Polygon.ccwAngle (T u) (T v) := by
  let z₁ := T u
  let z₂ := T v
  have hz₁ : z₁ ≠ 0 := (hzero u).not.mpr hu
  have hz₂ : z₂ ≠ 0 := (hzero v).not.mpr hv
  let q := z₂ / z₁
  have hq : q ≠ 0 := div_ne_zero hz₂ hz₁
  have hnq : 0 < ‖q‖ := norm_pos_iff.mpr hq
  have hp3 : 0 < (‖planePoint p‖ ^ 3)⁻¹ := by
    have hp : 0 < ‖planePoint p‖ := lt_of_lt_of_le zero_lt_one (one_le_norm_planePoint p)
    positivity
  have hz₁2 : 0 < Complex.normSq z₁ := Complex.normSq_pos.mpr hz₁
  have hq_re : q.re = ⟪z₁, z₂⟫ / (‖z₁‖ * ‖z₁‖) := by
    have hc : ⟪z₁, z₂⟫ = (z₂ * starRingEnd ℂ z₁).re := Complex.inner z₁ z₂
    dsimp only [q]
    rw [Complex.div_re, ← add_div, hc, Complex.normSq_eq_norm_sq, sq]
    simp [Complex.mul_re]
  have hq_im : q.im = planarCross u v * (‖planePoint p‖ ^ 3)⁻¹ / Complex.normSq z₁ := by
    dsimp only [q]
    rw [Complex.div_im, ← sub_div, ← hcrossT u v]
    congr 1
    ring
  have hcos_arg : Real.cos q.arg = Real.cos (InnerProductGeometry.angle z₁ z₂) := by
    have hnorm_mul := Complex.norm_mul_cos_arg q
    have hcos_q : Real.cos q.arg = q.re / ‖q‖ := eq_div_of_mul_eq hnq.ne' (by linarith)
    rw [hcos_q, hq_re, show ‖q‖ = ‖z₂‖ / ‖z₁‖ from norm_div z₂ z₁,
      InnerProductGeometry.cos_angle]
    field_simp [(norm_pos_iff.mpr hz₁).ne', (norm_pos_iff.mpr hz₂).ne']
  rw [gnomonicSectorAngle_def, Polygon.ccwAngle_def, ← hangle u v]
  by_cases hpc : 0 ≤ planarCross u v
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpc h)]
    have him : 0 ≤ q.im := by rw [hq_im]; exact div_nonneg (mul_nonneg hpc hp3.le) hz₁2.le
    have harg : 0 ≤ q.arg := Complex.arg_nonneg_iff.mpr him
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd harg h)]
    exact Real.injOn_cos ⟨InnerProductGeometry.angle_nonneg _ _,
      InnerProductGeometry.angle_le_pi _ _⟩ ⟨harg, Complex.arg_le_pi q⟩ hcos_arg.symm
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpc)]
    have hpc_lt : planarCross u v < 0 := lt_of_not_ge hpc
    have him : q.im < 0 := by
      rw [hq_im]
      exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hpc_lt hp3) hz₁2
    have harg : q.arg < 0 := Complex.arg_neg_iff.mpr him
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr harg))]
    have hneg_arg : -q.arg = InnerProductGeometry.angle z₁ z₂ := by
      apply Real.injOn_cos ⟨by linarith, by linarith [Complex.neg_pi_lt_arg q]⟩
        ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
      rw [Real.cos_neg, hcos_arg]
    linarith

private lemma ccwAngle_add_linear_equiv_pos_det (M : ℂ →ₗ[ℝ] ℂ)
    (hdet : ∀ x y : ℂ, 0 < (y / x).im ↔ 0 < (M y / M x).im)
    (hneg_det : ∀ x y : ℂ, (y / x).im < 0 ↔ (M y / M x).im < 0)
    (hzero : ∀ x : ℂ, M x = 0 ↔ x = 0)
    {u v w : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (h0w : 0 < Polygon.ccwAngle u w) (hwv : Polygon.ccwAngle u w < Polygon.ccwAngle u v) :
    Polygon.ccwAngle (M u) (M w) ≤ Polygon.ccwAngle (M u) (M v) := by
  have hMu : M u ≠ 0 := (hzero u).not.mpr hu
  have hMv : M v ≠ 0 := (hzero v).not.mpr hv
  have hMw : M w ≠ 0 := (hzero w).not.mpr hw
  have hcase_pos_im : ∀ {a b c : ℂ}, a ≠ 0 → b ≠ 0 → c ≠ 0 →
      0 < (b / a).im → 0 < Polygon.ccwAngle a c →
      Polygon.ccwAngle a c < Polygon.ccwAngle a b →
      Polygon.ccwAngle (M a) (M c) < Polygon.ccwAngle (M a) (M b) := by
    intro a b c ha hb hc hab h0c hcb
    have hab_ioo := (Polygon.ccwAngle_mem_Ioo_pi_iff a b).mpr hab
    have h0c_lt : Polygon.ccwAngle a c < Real.pi := hcb.trans hab_ioo.2
    have hac_im : 0 < (c / a).im := (Polygon.ccwAngle_mem_Ioo_pi_iff a c).mp ⟨h0c, h0c_lt⟩
    have hcb_diff : Polygon.ccwAngle a c + Polygon.ccwAngle c b = Polygon.ccwAngle a b :=
      Polygon.ccwAngle_add_ccwAngle ha hb hc hcb.le
    have hcb_pos : 0 < Polygon.ccwAngle c b := by linarith
    have hcb_lt : Polygon.ccwAngle c b < Real.pi := by linarith [hab_ioo.2]
    have hcb_im : 0 < (b / c).im := (Polygon.ccwAngle_mem_Ioo_pi_iff c b).mp ⟨hcb_pos, hcb_lt⟩
    have hdet_ab : 0 < a.re * b.im - a.im * b.re := by
      rw [Complex.div_im, ← sub_div] at hab
      have hpos := (div_pos_iff_of_pos_right (Complex.normSq_pos.mpr ha)).mp hab
      linarith
    let D : ℝ := a.re * b.im - a.im * b.re
    have hD : D ≠ 0 := hdet_ab.ne'
    let r : ℝ := (c.re * b.im - c.im * b.re) / D
    let s : ℝ := (a.re * c.im - a.im * c.re) / D
    have hr : 0 < r := by
      have hnum : 0 < c.re * b.im - c.im * b.re := by
        rw [Complex.div_im, ← sub_div] at hcb_im
        have hpos := (div_pos_iff_of_pos_right (Complex.normSq_pos.mpr hc)).mp hcb_im
        linarith
      exact div_pos hnum hdet_ab
    have hs : 0 < s := by
      have hnum : 0 < a.re * c.im - a.im * c.re := by
        rw [Complex.div_im, ← sub_div] at hac_im
        have hpos := (div_pos_iff_of_pos_right (Complex.normSq_pos.mpr ha)).mp hac_im
        linarith
      exact div_pos hnum hdet_ab
    have hc_eq : c = r • a + s • b := by
      apply Complex.ext
      · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        dsimp only [r, s]
        field_simp [hD]
        dsimp only [D]
        ring
      · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero]
        dsimp only [r, s]
        field_simp [hD]
        dsimp only [D]
        ring
    have hMc_eq : M c = r • M a + s • M b := by
      rw [hc_eq, map_add, map_smul, map_smul]
    have hMab_im : 0 < (M b / M a).im := (hdet a b).mp hab
    have hsec := Polygon.inOpenCCWSector_of_pos_comb hMab_im hr hs
    rw [← hMc_eq, Polygon.inOpenCCWSector_iff] at hsec
    exact hsec.2.2
  rcases lt_trichotomy (Polygon.ccwAngle u v) Real.pi with hv_lt | hv_eq | hv_gt
  · exact (hcase_pos_im hu hv hw ((Polygon.ccwAngle_mem_Ioo_pi_iff u v).mp
      ⟨h0w.trans hwv, hv_lt⟩) h0w hwv).le
  · have hw_lt : Polygon.ccwAngle u w < Real.pi := by linarith
    have hw_im : 0 < (w / u).im := (Polygon.ccwAngle_mem_Ioo_pi_iff u w).mp ⟨h0w, hw_lt⟩
    obtain ⟨t, ht, hv_neg⟩ := (Polygon.ccwAngle_eq_pi_iff hu).mp hv_eq
    have hMv_neg : M v = -(t • M u) := by rw [hv_neg, map_neg, map_smul]
    have hMv_pi : Polygon.ccwAngle (M u) (M v) = Real.pi :=
      (Polygon.ccwAngle_eq_pi_iff hMu).mpr ⟨t, ht, hMv_neg⟩
    have hMw_ioo := (Polygon.ccwAngle_mem_Ioo_pi_iff (M u) (M w)).mpr ((hdet u w).mp hw_im)
    linarith [hMw_ioo.2, hMv_pi]
  · have hv_im : (v / u).im < 0 := (Polygon.pi_lt_ccwAngle_iff u v).mp hv_gt
    have hMv_gt : Real.pi < Polygon.ccwAngle (M u) (M v) :=
      (Polygon.pi_lt_ccwAngle_iff (M u) (M v)).mpr ((hneg_det u v).mp hv_im)
    rcases lt_trichotomy (Polygon.ccwAngle u w) Real.pi with hw_lt | hw_eq | hw_gt
    · have hw_im : 0 < (w / u).im := (Polygon.ccwAngle_mem_Ioo_pi_iff u w).mp ⟨h0w, hw_lt⟩
      have hMw_ioo := (Polygon.ccwAngle_mem_Ioo_pi_iff (M u) (M w)).mpr ((hdet u w).mp hw_im)
      linarith [hMw_ioo.2, hMv_gt]
    · obtain ⟨t, ht, hw_neg⟩ := (Polygon.ccwAngle_eq_pi_iff hu).mp hw_eq
      have hMw_neg : M w = -(t • M u) := by rw [hw_neg, map_neg, map_smul]
      have hMw_pi : Polygon.ccwAngle (M u) (M w) = Real.pi :=
        (Polygon.ccwAngle_eq_pi_iff hMu).mpr ⟨t, ht, hMw_neg⟩
      linarith
    · have hne_u : -u ≠ 0 := neg_ne_zero.mpr hu
      have hpi_u : Polygon.ccwAngle u (-u) = Real.pi := Polygon.ccwAngle_neg_right hu
      have hsub_w := Polygon.ccwAngle_add_ccwAngle hu hw hne_u
        (by linarith : Polygon.ccwAngle u (-u) ≤ Polygon.ccwAngle u w)
      have hsub_v := Polygon.ccwAngle_add_ccwAngle hu hv hne_u
        (by linarith : Polygon.ccwAngle u (-u) ≤ Polygon.ccwAngle u v)
      have h0_nw : 0 < Polygon.ccwAngle (-u) w := by linarith
      have hnw_nv : Polygon.ccwAngle (-u) w < Polygon.ccwAngle (-u) v := by linarith
      have hnv_im : 0 < (v / (-u)).im := by
        rw [div_neg, Complex.neg_im]
        linarith
      have hM_sub := hcase_pos_im hne_u hv hw hnv_im h0_nw hnw_nv
      have hMne_u : -M u ≠ 0 := neg_ne_zero.mpr hMu
      have hMpi_u : Polygon.ccwAngle (M u) (-M u) = Real.pi := Polygon.ccwAngle_neg_right hMu
      have hMw_im : (w / u).im < 0 := (Polygon.pi_lt_ccwAngle_iff u w).mp hw_gt
      have hMw_gt : Real.pi < Polygon.ccwAngle (M u) (M w) :=
        (Polygon.pi_lt_ccwAngle_iff (M u) (M w)).mpr ((hneg_det u w).mp hMw_im)
      have hMsub_w := Polygon.ccwAngle_add_ccwAngle hMu hMw hMne_u
        (by linarith : Polygon.ccwAngle (M u) (-M u) ≤ Polygon.ccwAngle (M u) (M w))
      have hMsub_v := Polygon.ccwAngle_add_ccwAngle hMu hMv hMne_u
        (by linarith : Polygon.ccwAngle (M u) (-M u) ≤ Polygon.ccwAngle (M u) (M v))
      rw [map_neg] at hM_sub
      linarith

/-- **Additivity of spherical tangent sector angles across planar open CCW sectors**:
if `w` lies strictly between `u` and `v` in counterclockwise order in `ℂ`, then
`gnomonicSectorAngle` adds exactly across `w`. -/
theorem gnomonicSectorAngle_add {p u v w : EuclideanSpace ℝ (Fin 2)}
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (h0w : 0 < Polygon.ccwAngle (planeToComplexL2 u) (planeToComplexL2 w))
    (hwv : Polygon.ccwAngle (planeToComplexL2 u) (planeToComplexL2 w) <
      Polygon.ccwAngle (planeToComplexL2 u) (planeToComplexL2 v)) :
    gnomonicSectorAngle p u w + gnomonicSectorAngle p w v = gnomonicSectorAngle p u v := by
  obtain ⟨T, hzero, _, _, hangle, hcrossT⟩ := exists_tangentFrameMap p
  rw [gnomonicSectorAngle_eq_ccwAngle hu hw T hzero hangle hcrossT,
    gnomonicSectorAngle_eq_ccwAngle hw hv T hzero hangle hcrossT,
    gnomonicSectorAngle_eq_ccwAngle hu hv T hzero hangle hcrossT]
  let p2C := planeToComplexL2.toLinearEquiv
  let M : ℂ →ₗ[ℝ] ℂ := T.comp p2C.symm.toLinearMap
  have hM_apply : ∀ z : ℂ, M z = T (planeToComplexL2.symm z) := fun _ ↦ rfl
  have hM_zero : ∀ z : ℂ, M z = 0 ↔ z = 0 := fun z ↦ by
    rw [hM_apply, hzero]
    exact planeToComplexL2.symm.map_eq_zero_iff
  have hp3 : 0 < (‖planePoint p‖ ^ 3)⁻¹ := by
    have hp : 0 < ‖planePoint p‖ := lt_of_lt_of_le zero_lt_one (one_le_norm_planePoint p)
    positivity
  have hM_im_sign : ∀ x y : ℂ,
      (0 < (M y / M x).im ↔ 0 < (y / x).im) ∧ ((M y / M x).im < 0 ↔ (y / x).im < 0) := by
    intro x y
    by_cases hx : x = 0
    · simp [hx]
    have hMx : M x ≠ 0 := (hM_zero x).not.mpr hx
    have hnx : 0 < Complex.normSq x := Complex.normSq_pos.mpr hx
    have hnMx : 0 < Complex.normSq (M x) := Complex.normSq_pos.mpr hMx
    have hdet_y : y.im * x.re - y.re * x.im =
        planarCross (planeToComplexL2.symm x) (planeToComplexL2.symm y) := by
      simp only [planarCross_def]
      change y.im * x.re - y.re * x.im = x.re * y.im - x.im * y.re
      ring
    have hdet_My : (M y).im * (M x).re - (M y).re * (M x).im =
        planarCross (planeToComplexL2.symm x) (planeToComplexL2.symm y) *
          (‖planePoint p‖ ^ 3)⁻¹ := by
      rw [hM_apply x, hM_apply y, ← hcrossT]
      ring
    have hy_div : (y / x).im =
        planarCross (planeToComplexL2.symm x) (planeToComplexL2.symm y) / Complex.normSq x := by
      rw [Complex.div_im, ← sub_div, hdet_y]
    have hMy_div : (M y / M x).im =
        (planarCross (planeToComplexL2.symm x) (planeToComplexL2.symm y) *
          (‖planePoint p‖ ^ 3)⁻¹) / Complex.normSq (M x) := by
      rw [Complex.div_im, ← sub_div, hdet_My]
    constructor
    · rw [hy_div, hMy_div, div_pos_iff_of_pos_right hnx, div_pos_iff_of_pos_right hnMx,
        mul_pos_iff_of_pos_right hp3]
    · rw [hy_div, hMy_div]
      constructor
      · intro h
        have h1 : planarCross (planeToComplexL2.symm x) (planeToComplexL2.symm y) *
            (‖planePoint p‖ ^ 3)⁻¹ < 0 := by
          by_contra hge
          exact absurd h (not_lt_of_ge (div_nonneg (not_lt.mp hge) hnMx.le))
        have h2 : planarCross (planeToComplexL2.symm x) (planeToComplexL2.symm y) < 0 := by
          by_contra hge
          exact absurd h1 (not_lt_of_ge (mul_nonneg (not_lt.mp hge) hp3.le))
        exact div_neg_of_neg_of_pos h2 hnx
      · intro h
        have h1 : planarCross (planeToComplexL2.symm x) (planeToComplexL2.symm y) < 0 := by
          by_contra hge
          exact absurd h (not_lt_of_ge (div_nonneg (not_lt.mp hge) hnx.le))
        exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h1 hp3) hnMx
  have hle := ccwAngle_add_linear_equiv_pos_det M
    (fun x y ↦ (hM_im_sign x y).1.symm) (fun x y ↦ (hM_im_sign x y).2.symm) hM_zero
    (by simpa using hu : planeToComplexL2 u ≠ 0)
    (by simpa using hv : planeToComplexL2 v ≠ 0)
    (by simpa using hw : planeToComplexL2 w ≠ 0) h0w hwv
  have hTu : M (planeToComplexL2 u) = T u := by simp [hM_apply]
  have hTv : M (planeToComplexL2 v) = T v := by simp [hM_apply]
  have hTw : M (planeToComplexL2 w) = T w := by simp [hM_apply]
  rw [hTu, hTv, hTw] at hle
  exact Polygon.ccwAngle_add_ccwAngle ((hzero u).not.mpr hu) ((hzero v).not.mpr hv)
    ((hzero w).not.mpr hw) hle

end GnomonicSectorAngles

section SimplePolygonGirard

private noncomputable def gnomonicSectorAngleC (p u v : ℂ) : ℝ :=
  gnomonicSectorAngle (planeToComplexL2.symm p) (planeToComplexL2.symm u)
    (planeToComplexL2.symm v)

/-- The **spherical interior angle** `A_k(Ω) ∈ (0, 2π)` at vertex `k` of the spherical polygon
`Ω = g_⊥⁻¹(poly)` on `S²`. Uses the tangent sector angle on `T_{g_⊥⁻¹(poly k)} S²` swept from
the interior-left side (`outVec` to `inVec` for positively oriented polygons, and reversed for
negatively oriented simple polygons). -/
def sphericalPolyInteriorAngle {n : ℕ}
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) (k : Fin n) : ℝ := by
  classical
  exact if (poly.map planeToComplexL2).IsPositivelyOriented then
    gnomonicSectorAngle (poly k) (poly (finRotate n k) - poly k)
      (poly ((finRotate n).symm k) - poly k)
  else
    gnomonicSectorAngle (poly k) (poly ((finRotate n).symm k) - poly k)
      (poly (finRotate n k) - poly k)

/-- Definitional unfolding of `sphericalPolyInteriorAngle`. -/
theorem sphericalPolyInteriorAngle_def {n : ℕ}
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) (k : Fin n) :
    sphericalPolyInteriorAngle poly k = by
      classical
      exact if (poly.map planeToComplexL2).IsPositivelyOriented then
        gnomonicSectorAngle (poly k) (poly (finRotate n k) - poly k)
          (poly ((finRotate n).symm k) - poly k)
      else
        gnomonicSectorAngle (poly k) (poly ((finRotate n).symm k) - poly k)
          (poly (finRotate n k) - poly k) := by
  classical
  rfl

private lemma gnomonicSectorAngleC_add {p u v w : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (h0w : 0 < Polygon.ccwAngle u w) (hwv : Polygon.ccwAngle u w < Polygon.ccwAngle u v) :
    gnomonicSectorAngleC p u w + gnomonicSectorAngleC p w v = gnomonicSectorAngleC p u v := by
  have hu' : planeToComplexL2.symm u ≠ 0 := by simpa using hu
  have hv' : planeToComplexL2.symm v ≠ 0 := by simpa using hv
  have hw' : planeToComplexL2.symm w ≠ 0 := by simpa using hw
  simpa [gnomonicSectorAngleC] using gnomonicSectorAngle_add (p := planeToComplexL2.symm p)
    hu' hv' hw' (by simpa using h0w) (by simpa using hwv)

private lemma finRotate_val_eq {m : ℕ} [NeZero m] (x : Fin m) :
    (finRotate m x).val = (x.val + 1) % m := by
  by_cases h : x.val + 1 < m
  · rw [Fin.coe_finRotate_of_add_one_lt h, Nat.mod_eq_of_lt h]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
    have hxl : x = Fin.last k := Fin.ext (by have := x.isLt; simp; omega)
    rw [hxl, finRotate_last]; simp

private lemma iterate_finRotate_val {m : ℕ} [NeZero m] (t : ℕ) (i : Fin m) :
    ((finRotate m)^[t] i).val = (i.val + t) % m := by
  induction t with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ t ih => rw [Function.iterate_succ_apply', finRotate_val_eq, ih, Nat.mod_add_mod, add_assoc]

private lemma iterate_rotate_apply {m : ℕ} (poly : Polygon ℂ m) (t : ℕ) (i : Fin m) :
    (Polygon.rotate^[t] poly) i = poly ((finRotate m)^[t] i) := by
  induction t generalizing poly with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply, ih, Polygon.rotate_apply,
      Function.iterate_succ_apply']

private lemma finRotate_eq_add_one {m : ℕ} (k : Fin m) (hk : k.val + 1 < m) :
    finRotate m k = ⟨k.val + 1, hk⟩ := Fin.ext (Fin.coe_finRotate_of_add_one_lt hk)

private lemma finRotate_symm_eq_sub_one {m : ℕ} (k : Fin m) (hk : 0 < k.val) :
    (finRotate m).symm k = ⟨k.val - 1, by omega⟩ :=
  (finRotate m).symm_apply_eq.mpr (Fin.ext (by
    have hk' := k.isLt; rw [Fin.coe_finRotate_of_add_one_lt (by dsimp; omega)]; dsimp; omega))

private lemma splitRight_eq_splitLeft_iterate_rotate {m : ℕ} {poly : Polygon ℂ m} {j : Fin m}
    (hj0 : 0 < j.val) :
    poly.splitRight j = (Polygon.rotate^[j.val] poly).splitLeft ⟨m - j.val, by omega⟩ := by
  have : NeZero m := ⟨by have := j.isLt; omega⟩
  rw [Polygon.splitRight_def, Polygon.splitLeft_def]; congr 1; funext k
  rw [iterate_rotate_apply]
  split_ifs with hk
  · congr 1; ext; rw [iterate_finRotate_val]; dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega
  · have hke : k.val = m - j.val := by have := k.isLt; omega
    congr 1; ext; rw [iterate_finRotate_val]; dsimp
    rw [show k.val + j.val = m by omega, Nat.mod_self]

private lemma splitLeft_sum_vertex_eq {n : ℕ} {poly : Polygon ℂ n} {j : Fin n}
    (hj2 : 2 ≤ j.val) (hjn : j.val + 2 ≤ n) (Φ : ℂ → ℂ → ℂ → ℝ) :
    ∑ k : Fin (j.val + 1),
        Φ ((poly.splitLeft j) k) ((poly.splitLeft j).outVec k) ((poly.splitLeft j).inVec k) =
      Φ (poly ⟨0, by omega⟩) (poly.outVec ⟨0, by omega⟩) (poly j - poly ⟨0, by omega⟩) +
      Φ (poly j) (poly ⟨0, by omega⟩ - poly j) (poly.inVec j) +
      ∑ k ∈ Finset.Ioo 0 j.val,
        if hk : k < n then Φ (poly ⟨k, hk⟩) (poly.outVec ⟨k, hk⟩) (poly.inVec ⟨k, hk⟩) else 0 := by
  set p0 : Fin n := ⟨0, by omega⟩
  let fL : Fin (j.val + 1) → ℝ := fun k ↦
    Φ ((poly.splitLeft j) k) ((poly.splitLeft j).outVec k) ((poly.splitLeft j).inVec k)
  let gL : ℕ → ℝ := fun m ↦ if hm : m < j.val + 1 then fL ⟨m, hm⟩ else 0
  have h0_pt : (poly.splitLeft j) 0 = poly p0 := by simp [Polygon.splitLeft_apply, p0]
  have h0_out : (poly.splitLeft j).outVec 0 = poly.outVec p0 := by
    have h1 := finRotate_eq_add_one (0 : Fin (j.val + 1)) (by simp; omega)
    have h2 := finRotate_eq_add_one p0 (by dsimp [p0]; omega)
    simp only [Polygon.outVec_def, h1, h2, Polygon.splitLeft_apply]
    rfl
  have h0_in : (poly.splitLeft j).inVec 0 = poly j - poly p0 := by
    have hs : (finRotate (j.val + 1)).symm 0 = Fin.last j.val :=
      (finRotate (j.val + 1)).symm_apply_eq.mpr finRotate_last.symm
    simp only [Polygon.inVec_def, hs, Polygon.splitLeft_apply]
    rfl
  have hl_pt : (poly.splitLeft j) (Fin.last j.val) = poly j := by simp [Polygon.splitLeft_apply]
  have hl_out : (poly.splitLeft j).outVec (Fin.last j.val) = poly p0 - poly j := by
    simp only [Polygon.outVec_def, finRotate_last, Polygon.splitLeft_apply]
    rfl
  have hl_in : (poly.splitLeft j).inVec (Fin.last j.val) = poly.inVec j := by
    simp [Polygon.inVec_def, finRotate_symm_eq_sub_one (Fin.last j.val) (by simp; omega),
      finRotate_symm_eq_sub_one j (by omega)]
  have hrange : ∑ k : Fin (j.val + 1), fL k = ∑ m ∈ Finset.range (j.val + 1), gL m := by
    rw [← Fin.sum_univ_eq_sum_range gL (j.val + 1)]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [gL, k.isLt, ↓reduceDIte]
  rw [hrange, Finset.sum_range_succ, show j.val = (j.val - 1) + 1 by omega, Finset.sum_range_succ']
  have hmid_eq : ∑ x ∈ Finset.range (j.val - 1), gL (x + 1) =
      ∑ k ∈ Finset.Ioo 0 j.val,
        if hk : k < n then Φ (poly ⟨k, hk⟩) (poly.outVec ⟨k, hk⟩) (poly.inVec ⟨k, hk⟩) else 0 := by
    refine Finset.sum_bij (fun x _ ↦ x + 1) (fun x hx ↦ by simp at hx ⊢; omega)
      (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ ⟨k - 1, by simp at hk ⊢; omega, by simp at hk; omega⟩) (fun x hx ↦ ?_)
    simp only [Finset.mem_range] at hx
    have hlt1 : x + 1 < j.val + 1 := by omega
    have hlt2 : x + 1 < n := by omega
    simp only [gL, hlt1, hlt2, ↓reduceDIte, fL, Polygon.outVec_def, Polygon.inVec_def,
      finRotate_eq_add_one (⟨x + 1, hlt1⟩ : Fin (j.val + 1)) (by dsimp; omega),
      finRotate_eq_add_one (⟨x + 1, hlt2⟩ : Fin n) (by dsimp; omega),
      finRotate_symm_eq_sub_one (⟨x + 1, hlt1⟩ : Fin (j.val + 1)) (by dsimp; omega),
      finRotate_symm_eq_sub_one (⟨x + 1, hlt2⟩ : Fin n) (by dsimp; omega),
      Polygon.splitLeft_apply]
  rw [hmid_eq]
  simp only [gL, show (j.val - 1) + 1 = j.val by omega, lt_add_iff_pos_right,
    Nat.zero_lt_succ, ↓reduceDIte]
  rw [show (⟨j.val, by omega⟩ : Fin (j.val + 1)) = Fin.last j.val from rfl,
    show (⟨0, by omega⟩ : Fin (j.val + 1)) = 0 from rfl]
  simp only [fL, h0_pt, h0_out, h0_in, hl_pt, hl_out, hl_in]
  ring

private lemma sum_vertexAngle_split {n : ℕ} {poly : Polygon ℂ n}
    (hpos : poly.IsPositivelyOriented) {j : Fin n} (hj2 : 2 ≤ j.val) (hjn : j.val + 2 ≤ n)
    (hdiag : openSegment ℝ (poly ⟨0, by omega⟩) (poly j) ⊆ poly.interiorRegion) :
    ∑ k : Fin n, gnomonicSectorAngleC (poly k) (poly.outVec k) (poly.inVec k) =
      (∑ k : Fin (j.val + 1),
        gnomonicSectorAngleC ((poly.splitLeft j) k) ((poly.splitLeft j).outVec k)
          ((poly.splitLeft j).inVec k)) +
      (∑ k : Fin (n - j.val + 1),
        gnomonicSectorAngleC ((poly.splitRight j) k) ((poly.splitRight j).outVec k)
          ((poly.splitRight j).inVec k)) := by
  have : NeZero n := ⟨by omega⟩
  set p0 : Fin n := ⟨0, by omega⟩
  have hne0j : poly j ≠ poly p0 := fun he ↦
    (fun h0 ↦ by have := congrArg Fin.val h0; dsimp [p0] at this; omega)
      (hpos.isSimple.injective he)
  have hsec0 := hpos.inOpenCCWSector_of_openSegment_subset p0 hne0j hdiag
  have hsecj := hpos.inOpenCCWSector_of_openSegment_subset j hne0j.symm
    (openSegment_symm (𝕜 := ℝ) (poly p0) (poly j) ▸ hdiag)
  obtain ⟨h0_ne, h0_pos, h0_lt⟩ := Polygon.inOpenCCWSector_iff.mp hsec0
  obtain ⟨hj_ne, hj_pos, hj_lt⟩ := Polygon.inOpenCCWSector_iff.mp hsecj
  have hsplit0 := gnomonicSectorAngleC_add (p := poly p0) (hpos.isSimple.outVec_ne_zero p0)
    (hpos.isSimple.inVec_ne_zero p0) h0_ne h0_pos h0_lt
  have hsplitj := gnomonicSectorAngleC_add (p := poly j) (hpos.isSimple.outVec_ne_zero j)
    (hpos.isSimple.inVec_ne_zero j) hj_ne hj_pos hj_lt
  let fP : Fin n → ℝ := fun k ↦ gnomonicSectorAngleC (poly k) (poly.outVec k) (poly.inVec k)
  let gP : ℕ → ℝ := fun m ↦ if hm : m < n then fP ⟨m, hm⟩ else 0
  have hsumL := splitLeft_sum_vertex_eq (poly := poly) hj2 hjn gnomonicSectorAngleC
  have hsumR : ∑ k : Fin (n - j.val + 1),
      gnomonicSectorAngleC ((poly.splitRight j) k) ((poly.splitRight j).outVec k)
        ((poly.splitRight j).inVec k) =
      gnomonicSectorAngleC (poly j) (poly.outVec j) (poly p0 - poly j) +
      gnomonicSectorAngleC (poly p0) (poly j - poly p0) (poly.inVec p0) +
      ∑ k ∈ Finset.Ioo j.val n, gP k := by
    rw [splitRight_eq_splitLeft_iterate_rotate (by omega),
      splitLeft_sum_vertex_eq (j := ⟨n - j.val, by omega⟩) (by dsimp; omega) (by dsimp; omega)
        gnomonicSectorAngleC]
    have hiter_vecs : ∀ (t : ℕ) (P : Polygon ℂ n) (k : Fin n),
        (Polygon.rotate^[t] P).outVec k = P.outVec ((finRotate n)^[t] k) ∧
        (Polygon.rotate^[t] P).inVec k = P.inVec ((finRotate n)^[t] k) := fun t ↦ by
      induction t with
      | zero => intro _ _; exact ⟨rfl, rfl⟩
      | succ t ih =>
        intro P k
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply']
        simpa only [Polygon.outVec_rotate, Polygon.inVec_rotate] using ih P.rotate k
    have h0' : (finRotate n)^[j.val] ⟨0, by omega⟩ = j :=
      Fin.ext (by rw [iterate_finRotate_val]; dsimp; rw [zero_add, Nat.mod_eq_of_lt j.isLt])
    have hj' : (finRotate n)^[j.val] ⟨n - j.val, by omega⟩ = p0 :=
      Fin.ext (by
        rw [iterate_finRotate_val]; dsimp
        rw [show n - j.val + j.val = n by omega, Nat.mod_self])
    rw [(hiter_vecs j.val poly _).1, (hiter_vecs j.val poly _).2,
      iterate_rotate_apply, iterate_rotate_apply, h0', hj']
    congr 1
    refine Finset.sum_bij (fun m _ ↦ j.val + m) (fun m hm ↦ by simp at hm ⊢; omega)
      (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ ⟨k - j.val, by simp at hk ⊢; omega, by simp at hk; omega⟩) (fun m hm ↦ ?_)
    simp only [Finset.mem_Ioo] at hm
    have hm1 : m < n := by omega
    have hm2 : j.val + m < n := by omega
    simp only [hm1, hm2, ↓reduceDIte, gP, fP, (hiter_vecs j.val poly _).1,
      (hiter_vecs j.val poly _).2, iterate_rotate_apply]
    rw [show (finRotate n)^[j.val] ⟨m, hm1⟩ = ⟨j.val + m, hm2⟩ from
      Fin.ext (by
        rw [iterate_finRotate_val]; dsimp
        rw [Nat.mod_eq_of_lt (by omega)]; omega)]
  have hsumP : ∑ k : Fin n, fP k =
      fP p0 + fP j + (∑ k ∈ Finset.Ioo 0 j.val, gP k) + ∑ k ∈ Finset.Ioo j.val n, gP k := by
    have hfr : ∑ k : Fin n, fP k = ∑ m ∈ Finset.range n, gP m := by
      rw [← Fin.sum_univ_eq_sum_range gP n]
      exact Finset.sum_congr rfl fun k _ ↦ by simp only [gP, k.isLt, ↓reduceDIte]
    have hpart : Finset.range n = {0} ∪ ({j.val} ∪ (Finset.Ioo 0 j.val ∪ Finset.Ioo j.val n)) := by
      ext m
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ioo]
      omega
    rw [hfr, hpart, Finset.sum_union (by simp; omega), Finset.sum_union (by simp),
      Finset.sum_union (by
        rw [Finset.disjoint_left]; intro m h1 h2; simp only [Finset.mem_Ioo] at h1 h2; omega)]
    simp only [Finset.sum_singleton, gP, show 0 < n by omega, j.isLt, ↓reduceDIte]
    ring
  change ∑ k, fP k = _
  rw [hsumP, hsumL, hsumR]
  simp only [fP, gP] at hsplit0 hsplitj ⊢
  linarith

private lemma planarCross_triangle_cyclic (p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 2)) :
    planarCross (p₁ - p₀) (p₂ - p₀) = planarCross (p₂ - p₁) (p₀ - p₁) ∧
    planarCross (p₂ - p₁) (p₀ - p₁) = planarCross (p₀ - p₂) (p₁ - p₂) := by
  simp only [planarCross_def, PiLp.sub_apply]
  constructor <;> ring

private lemma affineIndependent_of_planarCross_ne_zero {p : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hc : planarCross (p 1 - p 0) (p 2 - p 0) ≠ 0) :
    AffineIndependent ℝ p := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ p 0, Fintype.linearIndependent_iff]
  intro g hg i
  have hfin : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) =
      {⟨1, by decide⟩, ⟨2, by decide⟩} := by
    ext ⟨x, hx⟩
    fin_cases x <;> simp at hx ⊢
  have hcomb : g ⟨1, by decide⟩ • (p 1 - p 0) + g ⟨2, by decide⟩ • (p 2 - p 0) = 0 := by
    have h := hg
    rw [hfin, Finset.sum_pair (by decide)] at h
    simpa [vsub_eq_sub] using h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ planarCross v (p 2 - p 0)) hcomb
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ planarCross (p 1 - p 0) v) hcomb
  simp only [planarCross_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
    at h0 h1
  have hg1 : g ⟨1, by decide⟩ * planarCross (p 1 - p 0) (p 2 - p 0) = 0 := by
    rw [planarCross_def]
    linarith
  have hg2 : g ⟨2, by decide⟩ * planarCross (p 1 - p 0) (p 2 - p 0) = 0 := by
    rw [planarCross_def]
    linarith
  rcases i with ⟨k, hk⟩
  fin_cases k
  · exact False.elim (hk rfl)
  · exact (mul_eq_zero.mp hg1).resolve_right hc
  · exact (mul_eq_zero.mp hg2).resolve_right hc

private lemma volume_segment_eq_zero (a b : EuclideanSpace ℝ (Fin 2)) :
    volume (segment ℝ a b) = 0 := by
  have hsub : segment ℝ a b ⊆
      (affineSpan ℝ ({a, b} : Set (EuclideanSpace ℝ (Fin 2))) :
        Set (EuclideanSpace ℝ (Fin 2))) :=
    (affineSpan ℝ ({a, b} : Set (EuclideanSpace ℝ (Fin 2)))).convex.segment_subset
      (left_mem_affineSpan_pair ℝ a b) (right_mem_affineSpan_pair ℝ a b)
  have hne_top : affineSpan ℝ ({a, b} : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊤ := by
    intro htop
    have hdir : Module.finrank ℝ
        (affineSpan ℝ ({a, b} : Set (EuclideanSpace ℝ (Fin 2)))).direction ≤ 1 := by
      rw [direction_affineSpan, vectorSpan_pair]
      by_cases hab : a -ᵥ b = 0
      · rw [hab, Submodule.span_zero_singleton, finrank_bot]
        exact zero_le_one
      · exact (finrank_span_singleton hab).le
    rw [htop, AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace_fin] at hdir
    omega
  exact measure_mono_null hsub (Measure.addHaar_affineSubspace volume _ hne_top)

private lemma exists_lexMin_fin3 (polyC : Polygon ℂ 3) :
    ∃ i₀ : Fin 3, ∀ k : Fin 3,
      (polyC i₀).re ≤ (polyC k).re ∧
        ((polyC k).re = (polyC i₀).re → (polyC i₀).im ≤ (polyC k).im) := by
  let key : Fin 3 → ℝ ×ₗ ℝ := fun k ↦ toLex ((polyC k).re, (polyC k).im)
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ key Finset.univ_nonempty
  refine ⟨i₀, fun k ↦ ?_⟩
  have hle := hi₀ k (Finset.mem_univ k)
  rcases Prod.Lex.le_iff.mp hle with hlt | ⟨heq, him⟩
  · exact ⟨hlt.le, fun hre ↦ absurd hre.symm hlt.ne⟩
  · exact ⟨heq.le, fun _ ↦ him⟩

private theorem toSphere_volume_image_gnomonicInv_polygon_pos :
    ∀ (n : ℕ) (polyC : Polygon ℂ n), polyC.IsPositivelyOriented →
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
          (gnomonicInv (d := 2) '' (planeToComplexL2 ⁻¹' polyC.closedRegion))).toReal =
        (∑ k : Fin n, gnomonicSectorAngleC (polyC k) (polyC.outVec k) (polyC.inVec k)) -
          ((n : ℝ) - 2) * Real.pi := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro polyC hpos
    have h3 : 3 ≤ n := hpos.three_le
    have : NeZero n := ⟨by omega⟩
    rcases eq_or_lt_of_le h3 with rfl | h4
    · obtain ⟨i₀, hmin⟩ := exists_lexMin_fin3 polyC
      have him₀ := hpos.im_div_pos_of_lexMin hmin
      let p : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun k ↦ planeToComplexL2.symm (polyC k)
      have hp_out : ∀ k : Fin 3,
          planeToComplexL2.symm (polyC.outVec k) = p (finRotate 3 k) - p k := fun k ↦ by
        rw [Polygon.outVec_def, map_sub]
      have hp_in : ∀ k : Fin 3,
          planeToComplexL2.symm (polyC.inVec k) = p ((finRotate 3).symm k) - p k := fun k ↦ by
        rw [Polygon.inVec_def, map_sub]
      have hpos_i₀ :
          0 < planarCross (p (finRotate 3 i₀) - p i₀) (p ((finRotate 3).symm i₀) - p i₀) := by
        have hout_ne : p (finRotate 3 i₀) - p i₀ ≠ 0 := by
          rw [← hp_out]
          simpa using hpos.isSimple.outVec_ne_zero i₀
        have him' := him₀
        have hl1 : planeToComplexL2 (p (finRotate 3 i₀) - p i₀) = polyC.outVec i₀ := by
          rw [← hp_out, planeToComplexL2.apply_symm_apply]
        have hl2 : planeToComplexL2 (p ((finRotate 3).symm i₀) - p i₀) = polyC.inVec i₀ := by
          rw [← hp_in, planeToComplexL2.apply_symm_apply]
        rw [← hl1, ← hl2, im_div_planeToComplexL2_pos_iff hout_ne] at him'
        exact him'
      have hcyc := planarCross_triangle_cyclic (p 0) (p 1) (p 2)
      have hrot0 : finRotate 3 0 = 1 := rfl
      have hrot1 : finRotate 3 1 = 2 := rfl
      have hrot2 : finRotate 3 2 = 0 := rfl
      have hsrot0 : (finRotate 3).symm 0 = 2 := (finRotate 3).symm_apply_eq.mpr rfl
      have hsrot1 : (finRotate 3).symm 1 = 0 := (finRotate 3).symm_apply_eq.mpr rfl
      have hsrot2 : (finRotate 3).symm 2 = 1 := (finRotate 3).symm_apply_eq.mpr rfl
      have hbase : 0 < planarCross (p 1 - p 0) (p 2 - p 0) := by
        fin_cases i₀
        · change 0 < planarCross (p (finRotate 3 0) - p 0) (p ((finRotate 3).symm 0) - p 0)
            at hpos_i₀
          rw [hrot0, hsrot0] at hpos_i₀; exact hpos_i₀
        · change 0 < planarCross (p (finRotate 3 1) - p 1) (p ((finRotate 3).symm 1) - p 1)
            at hpos_i₀
          rw [hrot1, hsrot1] at hpos_i₀; linarith [hcyc.1]
        · change 0 < planarCross (p (finRotate 3 2) - p 2) (p ((finRotate 3).symm 2) - p 2)
            at hpos_i₀
          rw [hrot2, hsrot2] at hpos_i₀; linarith [hcyc.1, hcyc.2]
      have hpos_all : ∀ k : Fin 3,
          0 < planarCross (p (finRotate 3 k) - p k) (p ((finRotate 3).symm k) - p k) := by
        intro k
        fin_cases k
        · change 0 < planarCross (p (finRotate 3 0) - p 0) (p ((finRotate 3).symm 0) - p 0)
          rw [hrot0, hsrot0]; exact hbase
        · change 0 < planarCross (p (finRotate 3 1) - p 1) (p ((finRotate 3).symm 1) - p 1)
          rw [hrot1, hsrot1]; linarith [hcyc.1]
        · change 0 < planarCross (p (finRotate 3 2) - p 2) (p ((finRotate 3).symm 2) - p 2)
          rw [hrot2, hsrot2]; linarith [hcyc.1, hcyc.2]
      have hind : AffineIndependent ℝ p := affineIndependent_of_planarCross_ne_zero (by
        have h0 := hpos_all 0
        rw [hrot0, hsrot0] at h0
        exact h0.ne')
      let t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) := ⟨p, hind⟩
      have hpre_hull : planeToComplexL2 ⁻¹' polyC.closedRegion =
          convexHull ℝ (Set.range t.points) := by
        rw [hpos.closedRegion_eq_convexHull_three]
        let f := planeToComplexL2.symm.toLinearEquiv.toAffineMap
        have himg : f '' convexHull ℝ ({polyC 0, polyC 1, polyC 2} : Set ℂ) =
            convexHull ℝ (Set.range t.points) := by
          rw [f.image_convexHull]
          congr 1
          ext x
          simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
          constructor
          · rintro ⟨z, rfl | rfl | rfl, rfl⟩
            · exact ⟨0, rfl⟩
            · exact ⟨1, rfl⟩
            · exact ⟨2, rfl⟩
          · rintro ⟨i, rfl⟩
            fin_cases i
            · exact ⟨polyC 0, Or.inl rfl, rfl⟩
            · exact ⟨polyC 1, Or.inr (Or.inl rfl), rfl⟩
            · exact ⟨polyC 2, Or.inr (Or.inr rfl), rfl⟩
        rw [← himg]
        ext x
        simp only [Set.mem_preimage, Set.mem_image]
        exact ⟨fun hx ↦ ⟨planeToComplexL2 x, hx, planeToComplexL2.symm_apply_apply x⟩,
          fun ⟨z, hz, hzx⟩ ↦ hzx ▸ by simpa [f] using hz⟩
      have hvol_tri := toSphere_volume_image_gnomonicInv_triangle t
      have hexcess_nn := (InnerProductGeometry.sphericalTriangleExcess_pos
        (linearIndependent_gnomonicInv_triangle t)).le
      rw [hpre_hull, hvol_tri, ENNReal.toReal_ofReal hexcess_nn,
        InnerProductGeometry.sphericalTriangleExcess_apply, Fin.sum_univ_three]
      have hterm : ∀ k : Fin 3,
          gnomonicSectorAngleC (polyC k) (polyC.outVec k) (polyC.inVec k) =
            InnerProductGeometry.sphericalAngle
              (gnomonicInv (t.points (finRotate 3 k)))
              (gnomonicInv (t.points k))
              (gnomonicInv (t.points ((finRotate 3).symm k))) := fun k ↦ by
        rw [gnomonicSectorAngleC, show planeToComplexL2.symm (polyC k) = t.points k from rfl,
          hp_out k, hp_in k, gnomonicSectorAngle_def,
          ite_eq_left_iff.mpr (fun h ↦ absurd (hpos_all k).le h),
          angle_gnomonicInvFDeriv_sub]
      rw [hterm 0, hterm 1, hterm 2, hrot0, hrot1, hrot2, hsrot0, hsrot1, hsrot2,
        InnerProductGeometry.sphericalAngle_comm (gnomonicInv (t.points 1)) _ _,
        InnerProductGeometry.sphericalAngle_comm (gnomonicInv (t.points 2)) _ _,
        InnerProductGeometry.sphericalAngle_comm (gnomonicInv (t.points 0)) _ _]
      norm_num
      ring
    · have hsum_rot : ∀ (k : ℕ) (Q : Polygon ℂ n),
          ∑ i : Fin n, gnomonicSectorAngleC ((Polygon.rotate^[k] Q) i)
              ((Polygon.rotate^[k] Q).outVec i) ((Polygon.rotate^[k] Q).inVec i) =
            ∑ i : Fin n, gnomonicSectorAngleC (Q i) (Q.outVec i) (Q.inVec i) := fun k ↦ by
        induction k with
        | zero => intro _; rfl
        | succ k ihk =>
          intro Q
          rw [Function.iterate_succ_apply, ihk Q.rotate]
          simp only [Polygon.rotate_apply, Polygon.outVec_rotate, Polygon.inVec_rotate]
          exact Equiv.sum_comp (finRotate n)
            (fun j ↦ gnomonicSectorAngleC (Q j) (Q.outVec j) (Q.inVec j))
      have hclosed_rot : ∀ (k : ℕ) (Q : Polygon ℂ n),
          (Polygon.rotate^[k] Q).closedRegion = Q.closedRegion := fun k ↦ by
        induction k with
        | zero => intro _; rfl
        | succ k ihk =>
          intro Q
          rw [Function.iterate_succ_apply, ihk Q.rotate, Polygon.closedRegion_rotate]
      obtain ⟨i₀, j₀, hdiag0⟩ := hpos.exists_internalDiagonal h4
      let Q : Polygon ℂ n := Polygon.rotate^[i₀.val] polyC
      have hQpos : Q.IsPositivelyOriented := hpos.iterate_rotate i₀.val
      have hiter_inv : ∀ (t : ℕ) (P : Polygon ℂ n) (a b : Fin n),
          P.IsInternalDiagonal ((finRotate n)^[t] a) ((finRotate n)^[t] b) →
          (Polygon.rotate^[t] P).IsInternalDiagonal a b := fun t ↦ by
        induction t with
        | zero => intro _ _ _ h; exact h
        | succ t iht =>
          intro P a b h
          rw [Function.iterate_succ_apply]
          refine iht P.rotate a b ?_
          rw [Polygon.isInternalDiagonal_rotate_iff]
          simpa [Function.iterate_succ_apply'] using h
      let j : Fin n := ((finRotate n).symm)^[i₀.val] j₀
      have hj_diag : Q.IsInternalDiagonal ⟨0, by omega⟩ j := by
        refine hiter_inv i₀.val polyC ⟨0, by omega⟩ j ?_
        have h1 : (finRotate n)^[i₀.val] ⟨0, by omega⟩ = i₀ := Fin.ext <| by
          rw [iterate_finRotate_val]
          dsimp
          rw [zero_add, Nat.mod_eq_of_lt i₀.isLt]
        have h2 : (finRotate n)^[i₀.val] j = j₀ :=
          ((finRotate n).right_inv.iterate i₀.val) j₀
        rwa [h1, h2]
      have hdiag := Polygon.isInternalDiagonal_iff.mp hj_diag
      have hj2 : 2 ≤ j.val := by
        have hne0 : j.val ≠ 0 := fun h ↦ hdiag.1.symm (Fin.ext h)
        have hne1 : j.val ≠ 1 := fun h ↦ by
          have h1 := hdiag.2.1
          rw [finRotate_eq_add_one ⟨0, by omega⟩ (by dsimp; omega)] at h1
          exact h1 (Fin.ext h)
        omega
      have hjn : j.val + 2 ≤ n := by
        have hne_last : j.val ≠ n - 1 := fun h ↦ hdiag.2.2.1 <|
          (Fin.ext (by
            rw [finRotate_val_eq, h, show n - 1 + 1 = n by omega, Nat.mod_self])).symm
        have := j.isLt
        omega
      obtain ⟨hLpos, hRpos⟩ := hQpos.split_isPositivelyOriented hj2 hjn hdiag.2.2.2
      have hsplit_reg := hQpos.closedRegion_split hj2 hjn hdiag.2.2.2
      have hinter_reg := hQpos.closedRegion_split_inter hj2 hjn hdiag.2.2.2
      let A := gnomonicInv (d := 2) '' (planeToComplexL2 ⁻¹' (Q.splitLeft j).closedRegion)
      let B := gnomonicInv (d := 2) '' (planeToComplexL2 ⁻¹' (Q.splitRight j).closedRegion)
      let μ := (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
      have hAB_union : gnomonicInv (d := 2) '' (planeToComplexL2 ⁻¹' Q.closedRegion) = A ∪ B := by
        rw [hsplit_reg, Set.preimage_union, Set.image_union]
      have hAB_inter : A ∩ B = gnomonicInv (d := 2) ''
          segment ℝ (planeToComplexL2.symm (Q ⟨0, by omega⟩)) (planeToComplexL2.symm (Q j)) := by
        rw [← Set.image_inter (gnomonicInv_injective 2), ← Set.preimage_inter, hinter_reg]
        congr 1
        ext x
        simp only [Set.mem_preimage]
        constructor
        · rintro ⟨a, b, ha, hb, hab, hx⟩
          exact ⟨a, b, ha, hb, hab, by rw [← map_smul, ← map_smul, ← map_add, hx,
            planeToComplexL2.symm_apply_apply]⟩
        · rintro ⟨a, b, ha, hb, hab, hx⟩
          rw [← hx, map_add, map_smul, map_smul, planeToComplexL2.apply_symm_apply,
            planeToComplexL2.apply_symm_apply]
          exact ⟨a, b, ha, hb, hab, rfl⟩
      have hmeas_seg : MeasurableSet
          (segment ℝ (planeToComplexL2.symm (Q ⟨0, by omega⟩))
            (planeToComplexL2.symm (Q j))) := by
        rw [← affineSegment_eq_segment]
        exact (isCompact_Icc.image AffineMap.lineMap_continuous).isClosed.measurableSet
      have hAB_inter_zero : μ (A ∩ B) = 0 := by
        rw [hAB_inter, toSphere_volume_image_gnomonicInv hmeas_seg]
        exact setLIntegral_measure_zero _ _ (volume_segment_eq_zero _ _)
      have hmeasA : MeasurableSet A := (measurableEmbedding_gnomonicInv 2).measurableSet_image.mpr
        ((Polygon.isClosed_closedRegion _).preimage planeToComplexL2.continuous).measurableSet
      have hmeasB : MeasurableSet B := (measurableEmbedding_gnomonicInv 2).measurableSet_image.mpr
        ((Polygon.isClosed_closedRegion _).preimage planeToComplexL2.continuous).measurableSet
      have hμ_add : μ (A ∪ B) = μ A + μ B := by
        have h := measure_union_add_inter (μ := μ) A hmeasB
        rw [hAB_inter_zero, add_zero] at h
        exact h
      have hμ_real :
          (μ (gnomonicInv (d := 2) '' (planeToComplexL2 ⁻¹' polyC.closedRegion))).toReal =
            (μ A).toReal + (μ B).toReal := by
        rw [← hclosed_rot i₀.val polyC]
        change (μ (gnomonicInv (d := 2) '' (planeToComplexL2 ⁻¹' Q.closedRegion))).toReal = _
        rw [hAB_union, hμ_add, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
      rw [hμ_real, ih (j.val + 1) (by omega) _ hLpos, ih (n - j.val + 1) (by omega) _ hRpos,
        ← hsum_rot i₀.val polyC]
      change _ = (∑ k : Fin n, gnomonicSectorAngleC (Q k) (Q.outVec k) (Q.inVec k)) - _
      rw [sum_vertexAngle_split hQpos hj2 hjn hdiag.2.2.2]
      have hsub : ((n - j.val : ℕ) : ℝ) = (n : ℝ) - (j.val : ℝ) := Nat.cast_sub j.isLt.le
      push_cast
      rw [hsub]
      ring

/-- **Section 5 Arbitrary Simple $N$-Gon Girard Formula (`eq_solid_angle` repaired)**:
for every nonempty simple polygon `poly : Polygon (EuclideanSpace ℝ (Fin 2)) n`, the spherical
surface measure of `g_⊥⁻¹(poly.enclosedRegion)` on `S²` equals the spherical excess
`∑ k, sphericalPolyInteriorAngle poly k - (n - 2) * π`. -/
theorem eq_solid_angle_simple {n : ℕ} [NeZero n]
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} (hS : poly.IsSimple ℝ) :
    ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
        (gnomonicInv (d := 2) '' poly.enclosedRegion)).toReal =
      (∑ k : Fin n, sphericalPolyInteriorAngle poly k) - ((n : ℝ) - 2) * Real.pi := by
  let polyC : Polygon ℂ n := poly.map planeToComplexL2
  have hpre : planeToComplexL2 ⁻¹' polyC.closedRegion = poly.enclosedRegion := by
    rw [Polygon.enclosedRegion_eq_preimage_filledHull, Polygon.closedRegion_def]
  have hterm_pos : polyC.IsPositivelyOriented → ∀ k : Fin n,
      sphericalPolyInteriorAngle poly k =
        gnomonicSectorAngleC (polyC k) (polyC.outVec k) (polyC.inVec k) := fun hpos k ↦ by
    rw [sphericalPolyInteriorAngle_def]
    classical
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpos h)]
    simp [gnomonicSectorAngleC, polyC, Polygon.outVec_def, Polygon.inVec_def, map_sub]
  rcases hS.map_planeToComplexL2.isPositivelyOriented_or_reverse with hpos | hrev
  · rw [← hpre, toSphere_volume_image_gnomonicInv_polygon_pos n polyC hpos]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ (hterm_pos hpos k).symm
  · have hnot : ¬ polyC.IsPositivelyOriented := by
      intro hpos
      exact hpos.not_reverse hrev
    have hpre_rev : planeToComplexL2 ⁻¹' polyC.reverse.closedRegion = poly.enclosedRegion := by
      rw [Polygon.closedRegion_reverse, hpre]
    rw [← hpre_rev, toSphere_volume_image_gnomonicInv_polygon_pos n polyC.reverse hrev]
    congr 1
    have hsum_neg :
        ∑ k : Fin n, gnomonicSectorAngleC (polyC.reverse k) (polyC.reverse.outVec k)
            (polyC.reverse.inVec k) =
          ∑ k : Fin n, sphericalPolyInteriorAngle poly k := by
      rw [← Equiv.sum_comp (Equiv.neg (Fin n))]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [sphericalPolyInteriorAngle_def]
      classical
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
      simp only [Equiv.neg_apply, Polygon.reverse_apply, neg_neg, Polygon.outVec_reverse,
        Polygon.inVec_reverse]
      simp [gnomonicSectorAngleC, polyC, Polygon.outVec_def, Polygon.inVec_def, map_sub]
    exact hsum_neg

/-- **Section 5 Normalized Polygonal Integration via Girard's Formula (standard Cauchy)**:
for any nonempty simple polygon `poly`, `∫ x in poly.enclosedRegion, cauchyStdPDF x` equals
`(2π)⁻¹ * (∑ k, sphericalPolyInteriorAngle poly k - (n - 2) * π)`. -/
theorem integral_simple_polygon_cauchyStd_girard {n : ℕ} [NeZero n]
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} (hS : poly.IsSimple ℝ) :
    ∫ x in poly.enclosedRegion, cauchyStdPDF x =
      (2 * Real.pi)⁻¹ *
        ((∑ k : Fin n, sphericalPolyInteriorAngle poly k) - ((n : ℝ) - 2) * Real.pi) := by
  rw [(eq_integral_std_result (measurableSet_enclosedRegion poly)).2,
    eq_solid_angle_simple hS]

/-- **Section 5 Normalized Polygonal Integration via Girard's Formula (elliptical Cauchy)**:
for any nonempty simple polygon `poly`, letting `polyStd = poly.map g_ℰ⁻¹`,
`∫ y in poly.enclosedRegion, cauchyEllipticPDF ... y` equals
`(2π)⁻¹ * (∑ k, sphericalPolyInteriorAngle polyStd k - (n - 2) * π)`. -/
theorem integral_simple_polygon_cauchyElliptic_girard {n : ℕ} [NeZero n]
    (a₁ a₂ : ℝ) {b₁ b₂ ρ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hρ : ρ ∈ Ioo (-1 : ℝ) 1)
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} (hS : poly.IsSimple ℝ) :
    let polyStd := poly.map (lscForwardAffineEquiv a₁ a₂ hb₁ hb₂ hρ).symm.toAffineMap
    ∫ y in poly.enclosedRegion, cauchyEllipticPDF a₁ a₂ b₁ b₂ ρ y =
      (2 * Real.pi)⁻¹ *
        ((∑ k : Fin n, sphericalPolyInteriorAngle polyStd k) - ((n : ℝ) - 2) * Real.pi) := by
  intro polyStd
  have hSstd : polyStd.IsSimple ℝ := (isSimple_map_lscInverse_iff a₁ a₂ hb₁ hb₂ hρ poly).mpr hS
  have hell := eq_integral_elliptical a₁ a₂ hb₁ hb₂ hρ (measurableSet_enclosedRegion poly)
  rw [← enclosedRegion_map_lscInverse a₁ a₂ hb₁ hb₂ hρ poly] at hell
  rw [hell.1, integral_simple_polygon_cauchyStd_girard hSstd]

end SimplePolygonGirard

end

end Papers.arxiv_1909_07605

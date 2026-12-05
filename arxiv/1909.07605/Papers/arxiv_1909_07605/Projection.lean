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

public import PaperLib.Geometry.Sphere.Cap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Gnomonic Projection and Inverse Gnomonic Projection

This module formalizes the $d$-dimensional gnomonic projection $g_\perp$ between the unit sphere
`Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1` and the affine hyperplane
$\mathbb{R}^d \times \{1\} \subset \mathbb{R}^{d+1}$ (identified canonically with
`EuclideanSpace ℝ (Fin d)` via `planePoint`), together with its inverse $g_\perp^{-1}$ into the
open upper hemisphere `Metric.openHemisphere (northPole d)`.

## Main declarations

* `Papers.arxiv_1909_07605.northPole`, `Papers.arxiv_1909_07605.openUpperHemisphere`:
  the north pole $e_{d+1}$ and open upper unit hemisphere $\mathcal{S}^d_+$.
* `Papers.arxiv_1909_07605.planePoint`, `Papers.arxiv_1909_07605.planeLinearEmb`:
  canonical embedding $\bx = (x_1, \dots, x_d, 1) \in \mathbb{R}^d \times \{1\}$ and linear tangent
  inclusion $\mathbb{R}^d \to_{\mathrm{li}} \mathbb{R}^{d+1}$ into the first $d$ coordinates.
* `Papers.arxiv_1909_07605.gnomonic`, `Papers.arxiv_1909_07605.gnomonicPlane`:
  the gnomonic projection $g_\perp(\bomega) = (\omega_1/\omega_{d+1}, \dots, \omega_d/\omega_{d+1})$
  and its lifted form in $\mathbb{R}^d \times \{1\}$.
* `Papers.arxiv_1909_07605.gnomonicInvVec`, `Papers.arxiv_1909_07605.gnomonicInv`:
  the inverse gnomonic projection $g_\perp^{-1}(\bx) = \bx / \|\bx\|$ onto the upper unit
  hemisphere, with its homeomorphism `gnomonicHomeomorph` and measurable equivalence
  `gnomonicMeasurableEquiv`.
* `Papers.arxiv_1909_07605.sin_angle_planePoint_eq_inv_norm`:
  the $d = 2$ foreshortening triangle relation $\sin \theta = 1 / \|\bx\| = \omega_3$.

## Source correspondence

* Section 1 (Eq. (1), Footnote 1): `gnomonic`, `gnomonicPlane`,
  `gnomonic_neg`, `gnomonicPlane_neg`.
* Section 2 (Eq. (4), Fig. 3 (2) and `fig_ctor_gnomonic_2d_triangle.tex`):
  `gnomonicInvVec`, `gnomonicInv`, `norm_planePoint_two`, `sin_angle_planePoint_eq_inv_norm`.
* Section 3 (`Corollary Result`): `gnomonicHomeomorph`, `gnomonicEquiv`,
  `gnomonicMeasurableEquiv`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1909_07605

noncomputable section

open Metric Set
open scoped RealInnerProductSpace

section GeneralDim

variable {d : ℕ}

/-- The north pole `e_{d} = (0, ..., 0, 1)` in `EuclideanSpace ℝ (Fin (d + 1))`. -/
def northPole (d : ℕ) : EuclideanSpace ℝ (Fin (d + 1)) :=
  EuclideanSpace.single (Fin.last d) 1

/-- Definitional unfolding of `northPole`. -/
theorem northPole_def (d : ℕ) :
    northPole d = EuclideanSpace.single (Fin.last d) 1 := rfl

/-- Evaluation of `northPole d` at a `Fin.castSucc` index is `0`. -/
@[simp, grind =]
theorem northPole_castSucc (i : Fin d) :
    northPole d i.castSucc = 0 := by
  simp [northPole, (Fin.castSucc_lt_last i).ne]

/-- Evaluation of `northPole d` at `Fin.last d` is `1`. -/
@[simp, grind =]
theorem northPole_last (d : ℕ) :
    northPole d (Fin.last d) = 1 := by
  simp [northPole]

/-- The norm of `northPole d` is `1`. -/
@[simp]
theorem norm_northPole (d : ℕ) : ‖northPole d‖ = 1 := by
  simp [northPole]

/-- `northPole d` is nonzero. -/
theorem northPole_ne_zero (d : ℕ) : northPole d ≠ 0 := by
  simp [northPole]

/-- The open upper unit hemisphere `{ω ∈ S^d | 0 < ω_d}` in `EuclideanSpace ℝ (Fin (d + 1))`. -/
def openUpperHemisphere (d : ℕ) :
    Set (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
  openHemisphere (northPole d)

/-- Definitional unfolding of `openUpperHemisphere`. -/
theorem openUpperHemisphere_def (d : ℕ) :
    openUpperHemisphere d = openHemisphere (northPole d) := rfl

/-- Membership in `openUpperHemisphere d` holds iff the last coordinate of `ω` is positive. -/
@[simp, grind =]
theorem mem_openUpperHemisphere_iff
    {ω : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1} :
    ω ∈ openUpperHemisphere d ↔
      0 < (ω : EuclideanSpace ℝ (Fin (d + 1))) (Fin.last d) := by
  rw [openUpperHemisphere_def, mem_openHemisphere, northPole_def,
    EuclideanSpace.inner_single_right]
  simp

/-- The open upper hemisphere is open in `S^d`. -/
theorem isOpen_openUpperHemisphere (d : ℕ) : IsOpen (openUpperHemisphere d) :=
  isOpen_openHemisphere (northPole d)

/-- The open upper hemisphere is measurable in `S^d`. -/
theorem measurableSet_openUpperHemisphere (d : ℕ) :
    MeasurableSet (openUpperHemisphere d) :=
  (isOpen_openUpperHemisphere d).measurableSet

/-- Linear isometric inclusion of `EuclideanSpace ℝ (Fin d)` into the first `d` coordinates of
`EuclideanSpace ℝ (Fin (d + 1))`. -/
def planeLinearEmb (d : ℕ) :
    EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) where
  toFun u := WithLp.toLp 2 (Fin.snoc u.ofLp 0)
  map_add' u v := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [Fin.snoc]
  map_smul' c u := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [Fin.snoc]
  norm_map' u := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have hnorm :
        ‖(WithLp.toLp 2 (Fin.snoc u.ofLp 0) : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 = ‖u‖ ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc, Fin.snoc]
    exact hnorm

/-- Evaluation of `planeLinearEmb d u` as `WithLp.toLp 2 (Fin.snoc u.ofLp 0)`. -/
theorem planeLinearEmb_apply (u : EuclideanSpace ℝ (Fin d)) :
    planeLinearEmb d u = WithLp.toLp 2 (Fin.snoc u.ofLp 0) := rfl

/-- Evaluation of `planeLinearEmb d u` at `i.castSucc` is `u i`. -/
@[simp, grind =]
theorem planeLinearEmb_castSucc (u : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    planeLinearEmb d u i.castSucc = u i := by
  simp [planeLinearEmb_apply]

/-- Evaluation of `planeLinearEmb d u` at `Fin.last d` is `0`. -/
@[simp, grind =]
theorem planeLinearEmb_last (u : EuclideanSpace ℝ (Fin d)) :
    planeLinearEmb d u (Fin.last d) = 0 := by
  simp [planeLinearEmb_apply]

/-- Inner product of `planeLinearEmb d u` and `planeLinearEmb d v` is `⟪u, v⟫`. -/
theorem inner_planeLinearEmb (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪planeLinearEmb d u, planeLinearEmb d v⟫ = ⟪u, v⟫ :=
  (planeLinearEmb d).inner_map_map u v

/-- Every tangent vector `planeLinearEmb d u` is orthogonal to `northPole d`. -/
@[simp]
theorem inner_planeLinearEmb_northPole (u : EuclideanSpace ℝ (Fin d)) :
    ⟪planeLinearEmb d u, northPole d⟫ = 0 := by
  rw [northPole_def, EuclideanSpace.inner_single_right]
  simp

/-- `northPole d` is orthogonal to every tangent vector `planeLinearEmb d u`. -/
@[simp]
theorem inner_northPole_planeLinearEmb (u : EuclideanSpace ℝ (Fin d)) :
    ⟪northPole d, planeLinearEmb d u⟫ = 0 := by
  rw [real_inner_comm]
  exact inner_planeLinearEmb_northPole u

/-- The affine embedding `x ↦ (x₁, ..., x_d, 1)` from `ℝ^d` onto `ℝ^d × {1} ⊆ ℝ^{d+1}`. -/
def planePoint (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin (d + 1)) :=
  planeLinearEmb d x + northPole d

/-- Definitional unfolding of `planePoint`. -/
theorem planePoint_def (x : EuclideanSpace ℝ (Fin d)) :
    planePoint x = planeLinearEmb d x + northPole d := rfl

/-- Evaluation of `planePoint x` at `i.castSucc` is `x i`. -/
@[simp, grind =]
theorem planePoint_castSucc (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    planePoint x i.castSucc = x i := by
  simp [planePoint_def]

/-- Evaluation of `planePoint x` at `Fin.last d` is `1`. -/
@[simp, grind =]
theorem planePoint_last (x : EuclideanSpace ℝ (Fin d)) :
    planePoint x (Fin.last d) = 1 := by
  simp [planePoint_def]

/-- Injectivity of `planePoint`. -/
theorem planePoint_injective : Function.Injective (planePoint (d := d)) := by
  intro x y h
  ext i
  have hi := congrArg (fun v : EuclideanSpace ℝ (Fin (d + 1)) ↦ v i.castSucc) h
  simpa using hi

/-- Continuity of `planePoint`. -/
@[fun_prop]
theorem continuous_planePoint (d : ℕ) : Continuous (planePoint (d := d)) :=
  (planeLinearEmb d).continuous.add continuous_const

/-- `planePoint` has derivative `planeLinearEmb d` at every point. -/
theorem hasFDerivAt_planePoint (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt planePoint (planeLinearEmb d).toContinuousLinearMap x :=
  ((planeLinearEmb d).toContinuousLinearMap.hasFDerivAt (x := x)).add_const (northPole d)

/-- Squared Euclidean norm of `planePoint x`: `‖planePoint x‖^2 = ‖x‖^2 + 1`. -/
theorem norm_sq_planePoint (x : EuclideanSpace ℝ (Fin d)) :
    ‖planePoint x‖ ^ 2 = ‖x‖ ^ 2 + 1 := by
  rw [planePoint_def, norm_add_sq_real, (planeLinearEmb d).norm_map,
    inner_planeLinearEmb_northPole, mul_zero, add_zero, norm_northPole, one_pow]

/-- Euclidean norm of `planePoint x`: `‖planePoint x‖ = √(‖x‖^2 + 1)`. -/
theorem norm_planePoint (x : EuclideanSpace ℝ (Fin d)) :
    ‖planePoint x‖ = √(‖x‖ ^ 2 + 1) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_planePoint]

/-- `planePoint x` always has norm at least `1`, hence is nonzero. -/
theorem one_le_norm_planePoint (x : EuclideanSpace ℝ (Fin d)) :
    1 ≤ ‖planePoint x‖ := by
  rw [norm_planePoint, Real.le_sqrt' zero_lt_one, one_pow]
  linarith [sq_nonneg ‖x‖]

/-- Inner product of `planePoint x` with a horizontal tangent vector `planeLinearEmb d u`
equals `⟪x, u⟫`. -/
@[simp]
theorem inner_planePoint_planeLinearEmb (x u : EuclideanSpace ℝ (Fin d)) :
    ⟪planePoint x, planeLinearEmb d u⟫ = ⟪x, u⟫ := by
  simp [planePoint_def, inner_add_left]

/-- The gnomonic projection `g_⊥(ω) = (ω₁/ω_{d+1}, ..., ω_d/ω_{d+1})` into `ℝ^d`. -/
def gnomonic (ω : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d ↦
    (ω : EuclideanSpace ℝ (Fin (d + 1))) i.castSucc /
      (ω : EuclideanSpace ℝ (Fin (d + 1))) (Fin.last d))

/-- Definitional unfolding of `gnomonic`. -/
theorem gnomonic_def (ω : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    gnomonic ω = WithLp.toLp 2 (fun i : Fin d ↦
      (ω : EuclideanSpace ℝ (Fin (d + 1))) i.castSucc /
        (ω : EuclideanSpace ℝ (Fin (d + 1))) (Fin.last d)) := rfl

/-- Coordinate evaluation of `gnomonic ω`. -/
@[simp, grind =]
theorem gnomonic_apply (ω : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) (i : Fin d) :
    gnomonic ω i = (ω : EuclideanSpace ℝ (Fin (d + 1))) i.castSucc /
      (ω : EuclideanSpace ℝ (Fin (d + 1))) (Fin.last d) := rfl

/-- The gnomonic projection into the hyperplane `ℝ^d × {1} ⊆ ℝ^{d+1}` (`eq_gnomonic`). -/
def gnomonicPlane (ω : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  planePoint (gnomonic ω)

/-- Definitional unfolding of `gnomonicPlane`. -/
theorem gnomonicPlane_def (ω : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    gnomonicPlane ω = planePoint (gnomonic ω) := rfl

/-- For `ω` outside the equator, `gnomonicPlane ω` equals `(ω_{d+1})⁻¹ • ω`. -/
theorem gnomonicPlane_eq_smul {ω : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1}
    (hω : (ω : EuclideanSpace ℝ (Fin (d + 1))) (Fin.last d) ≠ 0) :
    gnomonicPlane ω =
      ((ω : EuclideanSpace ℝ (Fin (d + 1))) (Fin.last d))⁻¹ •
        (ω : EuclideanSpace ℝ (Fin (d + 1))) := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [gnomonicPlane_def, hω]
  · simp [gnomonicPlane_def, div_eq_inv_mul]

/-- Antipodal invariance (`eq_gnomonic` footnote 1): `g_⊥(-ω) = g_⊥(ω)`. -/
@[simp]
theorem gnomonic_neg (ω : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    gnomonic (-ω) = gnomonic ω := by
  ext i
  simp [neg_div_neg_eq]

/-- Antipodal invariance in `ℝ^d × {1}`: `gnomonicPlane (-ω) = gnomonicPlane ω`. -/
@[simp]
theorem gnomonicPlane_neg (ω : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    gnomonicPlane (-ω) = gnomonicPlane ω := by
  rw [gnomonicPlane_def, gnomonic_neg, ← gnomonicPlane_def]

/-- `gnomonic` is measurable on `S^d`. -/
@[fun_prop]
theorem measurable_gnomonic (d : ℕ) :
    Measurable (gnomonic (d := d)) := by
  refine (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp (Measurable.of_eval fun i ↦ ?_)
  have hc0 : Continuous fun ω : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
      (ω : EuclideanSpace ℝ (Fin (d + 1))) i.castSucc :=
    (PiLp.continuous_apply 2 _ i.castSucc).comp continuous_subtype_val
  have hcl : Continuous fun ω : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
      (ω : EuclideanSpace ℝ (Fin (d + 1))) (Fin.last d) :=
    (PiLp.continuous_apply 2 _ (Fin.last d)).comp continuous_subtype_val
  exact hc0.measurable.div hcl.measurable

/-- `gnomonic` is continuous on the non-equatorial set `{ω | ω_d ≠ 0}`. -/
theorem continuousOn_gnomonic (d : ℕ) :
    ContinuousOn (gnomonic (d := d))
      {ω : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 |
        (ω : EuclideanSpace ℝ (Fin (d + 1))) (Fin.last d) ≠ 0} := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).continuousOn.comp ?_ (mapsTo_univ _ _)
  refine continuousOn_pi.2 fun i ↦ ContinuousOn.div ?_ ?_ (fun _ hω ↦ hω)
  · exact ((PiLp.continuous_apply 2 _ i.castSucc).comp continuous_subtype_val).continuousOn
  · exact ((PiLp.continuous_apply 2 _ (Fin.last d)).comp continuous_subtype_val).continuousOn

/-- Ambient vector formula for the inverse gnomonic projection (`eq_gnomonic_inv`):
`g_⊥⁻¹(x) = (x₁, ..., x_d, 1) / ‖(x₁, ..., x_d, 1)‖`. -/
def gnomonicInvVec (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin (d + 1)) :=
  ‖planePoint x‖⁻¹ • planePoint x

/-- Definitional unfolding of `gnomonicInvVec`. -/
theorem gnomonicInvVec_def (x : EuclideanSpace ℝ (Fin d)) :
    gnomonicInvVec x = ‖planePoint x‖⁻¹ • planePoint x := rfl

/-- `gnomonicInvVec x` lies on the unit sphere `S^d`. -/
@[simp]
theorem norm_gnomonicInvVec (x : EuclideanSpace ℝ (Fin d)) :
    ‖gnomonicInvVec x‖ = 1 := by
  have hpos : 0 < ‖planePoint x‖ := lt_of_lt_of_le zero_lt_one (one_le_norm_planePoint x)
  rw [gnomonicInvVec_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
    inv_mul_cancel₀ hpos.ne']

/-- Last coordinate of `gnomonicInvVec x` is `‖planePoint x‖⁻¹ > 0`. -/
@[simp, grind =]
theorem gnomonicInvVec_last (x : EuclideanSpace ℝ (Fin d)) :
    gnomonicInvVec x (Fin.last d) = ‖planePoint x‖⁻¹ := by
  simp [gnomonicInvVec_def]

/-- First `d` coordinates of `gnomonicInvVec x` are `x i / ‖planePoint x‖`. -/
@[simp, grind =]
theorem gnomonicInvVec_castSucc (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    gnomonicInvVec x i.castSucc = x i / ‖planePoint x‖ := by
  simp [gnomonicInvVec_def, div_eq_inv_mul]

/-- The inverse gnomonic projection into `S^d` (`eq_gnomonic_inv`). -/
def gnomonicInv (x : EuclideanSpace ℝ (Fin d)) :
    sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 :=
  ⟨gnomonicInvVec x, mem_sphere_zero_iff_norm.mpr (norm_gnomonicInvVec x)⟩

/-- Definitional unfolding of `gnomonicInv`. -/
theorem gnomonicInv_def (x : EuclideanSpace ℝ (Fin d)) :
    gnomonicInv x = ⟨gnomonicInvVec x, mem_sphere_zero_iff_norm.mpr (norm_gnomonicInvVec x)⟩ :=
  rfl

/-- Coercion of `gnomonicInv x` to `ℝ^{d+1}` equals `gnomonicInvVec x`. -/
@[simp, grind =]
theorem coe_gnomonicInv (x : EuclideanSpace ℝ (Fin d)) :
    (gnomonicInv x : EuclideanSpace ℝ (Fin (d + 1))) = gnomonicInvVec x := rfl

/-- Every image point `gnomonicInv x` lies in `openUpperHemisphere d`. -/
theorem gnomonicInv_mem_openUpperHemisphere (x : EuclideanSpace ℝ (Fin d)) :
    gnomonicInv x ∈ openUpperHemisphere d := by
  rw [mem_openUpperHemisphere_iff, coe_gnomonicInv, gnomonicInvVec_last]
  exact inv_pos.mpr (lt_of_lt_of_le zero_lt_one (one_le_norm_planePoint x))

/-- Continuity of `gnomonicInvVec`. -/
@[fun_prop]
theorem continuous_gnomonicInvVec (d : ℕ) : Continuous (gnomonicInvVec (d := d)) := by
  have hne : ∀ x : EuclideanSpace ℝ (Fin d), ‖planePoint x‖ ≠ 0 := fun x ↦
    (lt_of_lt_of_le zero_lt_one (one_le_norm_planePoint x)).ne'
  exact ((continuous_planePoint d).norm.inv₀ hne).smul (continuous_planePoint d)

/-- Continuity of `gnomonicInv`. -/
@[fun_prop]
theorem continuous_gnomonicInv (d : ℕ) : Continuous (gnomonicInv (d := d)) :=
  (continuous_gnomonicInvVec d).subtype_mk _

/-- Left inverse identity: `gnomonic (gnomonicInv x) = x`. -/
@[simp]
theorem gnomonic_gnomonicInv (x : EuclideanSpace ℝ (Fin d)) :
    gnomonic (gnomonicInv x) = x := by
  have hne : ‖planePoint x‖ ≠ 0 :=
    (lt_of_lt_of_le zero_lt_one (one_le_norm_planePoint x)).ne'
  ext i
  simp [div_eq_mul_inv, inv_inv, hne]

/-- Hyperplane left inverse identity: `gnomonicPlane (gnomonicInv x) = planePoint x`. -/
@[simp]
theorem gnomonicPlane_gnomonicInv (x : EuclideanSpace ℝ (Fin d)) :
    gnomonicPlane (gnomonicInv x) = planePoint x := by
  rw [gnomonicPlane_def, gnomonic_gnomonicInv]

/-- Right inverse identity on `openUpperHemisphere d`: `gnomonicInv (gnomonic ω) = ω`. -/
theorem gnomonicInv_gnomonic_of_mem {ω : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1}
    (hω : ω ∈ openUpperHemisphere d) :
    gnomonicInv (gnomonic ω) = ω := by
  have hlast : 0 < (ω : EuclideanSpace ℝ (Fin (d + 1))) (Fin.last d) :=
    mem_openUpperHemisphere_iff.mp hω
  have hplane : planePoint (gnomonic ω) =
      ((ω : EuclideanSpace ℝ (Fin (d + 1))) (Fin.last d))⁻¹ •
        (ω : EuclideanSpace ℝ (Fin (d + 1))) :=
    gnomonicPlane_eq_smul hlast.ne'
  have hnorm : ‖planePoint (gnomonic ω)‖ =
      ((ω : EuclideanSpace ℝ (Fin (d + 1))) (Fin.last d))⁻¹ := by
    rw [hplane, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hlast).le,
      norm_eq_of_mem_sphere ω, mul_one]
  apply Subtype.ext
  rw [coe_gnomonicInv, gnomonicInvVec_def, hnorm, inv_inv, hplane, smul_smul,
    mul_inv_cancel₀ hlast.ne', one_smul]

/-- Injectivity of `gnomonicInv`. -/
theorem gnomonicInv_injective (d : ℕ) : Function.Injective (gnomonicInv (d := d)) :=
  Function.LeftInverse.injective gnomonic_gnomonicInv

/-- Injectivity of `gnomonicInvVec`. -/
theorem gnomonicInvVec_injective (d : ℕ) : Function.Injective (gnomonicInvVec (d := d)) := by
  intro x y h
  exact gnomonicInv_injective d (Subtype.ext h)

/-- Image of `Set.univ` under `gnomonicInv` is precisely `openUpperHemisphere d`. -/
@[simp]
theorem range_gnomonicInv (d : ℕ) :
    Set.range (gnomonicInv (d := d)) = openUpperHemisphere d := by
  ext ω
  exact ⟨by rintro ⟨x, rfl⟩; exact gnomonicInv_mem_openUpperHemisphere x,
    fun hω ↦ ⟨gnomonic ω, gnomonicInv_gnomonic_of_mem hω⟩⟩

/-- On any subset `D`, `gnomonicInv ⁻¹' (gnomonicInv '' D) = D`. -/
@[simp]
theorem preimage_gnomonicInv_image (D : Set (EuclideanSpace ℝ (Fin d))) :
    gnomonicInv ⁻¹' (gnomonicInv '' D) = D :=
  (gnomonicInv_injective d).preimage_image D

/-- For `ω ∈ openUpperHemisphere d`, `ω ∈ gnomonicInv '' D ↔ gnomonic ω ∈ D`. -/
theorem mem_image_gnomonicInv_iff {D : Set (EuclideanSpace ℝ (Fin d))}
    {ω : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1} :
    ω ∈ gnomonicInv '' D ↔ ω ∈ openUpperHemisphere d ∧ gnomonic ω ∈ D := by
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨gnomonicInv_mem_openUpperHemisphere x, by simpa using hx⟩
  · rintro ⟨hω, hD⟩
    exact ⟨gnomonic ω, hD, gnomonicInv_gnomonic_of_mem hω⟩

/-- For any set `D`, `gnomonicInv '' D = openUpperHemisphere d ∩ gnomonic ⁻¹' D`. -/
theorem image_gnomonicInv_eq_inter_preimage (D : Set (EuclideanSpace ℝ (Fin d))) :
    gnomonicInv '' D = openUpperHemisphere d ∩ gnomonic ⁻¹' D := by
  ext ω
  exact mem_image_gnomonicInv_iff

/-- **Section 3 Corollary (bijection)**: `gnomonicInv` induces a bijection from `ℝ^d` onto the
open upper hemisphere `openUpperHemisphere d`. -/
def gnomonicEquiv (d : ℕ) : EuclideanSpace ℝ (Fin d) ≃ openUpperHemisphere d where
  toFun x := ⟨gnomonicInv x, gnomonicInv_mem_openUpperHemisphere x⟩
  invFun ω := gnomonic ω.1
  left_inv x := gnomonic_gnomonicInv x
  right_inv ω := Subtype.ext (gnomonicInv_gnomonic_of_mem ω.2)

/-- Evaluation of `gnomonicEquiv d x`. -/
@[simp, grind =]
theorem coe_gnomonicEquiv_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    ((gnomonicEquiv d x : openUpperHemisphere d) :
      sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) = gnomonicInv x := rfl

/-- Evaluation of `(gnomonicEquiv d).symm ω`. -/
@[simp, grind =]
theorem gnomonicEquiv_symm_apply (d : ℕ) (ω : openUpperHemisphere d) :
    (gnomonicEquiv d).symm ω = gnomonic ω.1 := rfl

/-- **Section 3 Corollary (homeomorphism)**: `gnomonicInv` and `gnomonic` restrict to a
homeomorphism `ℝ^d ≃ₜ openUpperHemisphere d`. -/
def gnomonicHomeomorph (d : ℕ) : EuclideanSpace ℝ (Fin d) ≃ₜ openUpperHemisphere d where
  toEquiv := gnomonicEquiv d
  continuous_toFun := (continuous_gnomonicInv d).subtype_mk _
  continuous_invFun := by
    have hsub : Set.range ((↑) : openUpperHemisphere d →
        sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) ⊆
        {ω | (ω : EuclideanSpace ℝ (Fin (d + 1))) (Fin.last d) ≠ 0} := by
      rintro _ ⟨ω, rfl⟩
      exact (mem_openUpperHemisphere_iff.mp ω.2).ne'
    exact ((continuousOn_gnomonic d).mono hsub).comp_continuous continuous_subtype_val
      (fun ω ↦ Set.mem_range_self ω)

/-- Evaluation of `gnomonicHomeomorph d x`. -/
@[simp, grind =]
theorem coe_gnomonicHomeomorph_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    ((gnomonicHomeomorph d x : openUpperHemisphere d) :
      sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) = gnomonicInv x := rfl

/-- Evaluation of `(gnomonicHomeomorph d).symm ω`. -/
@[simp, grind =]
theorem gnomonicHomeomorph_symm_apply (d : ℕ) (ω : openUpperHemisphere d) :
    (gnomonicHomeomorph d).symm ω = gnomonic ω.1 := rfl

/-- Borel measurable equivalence between `ℝ^d` and `openUpperHemisphere d`. -/
def gnomonicMeasurableEquiv (d : ℕ) :
    EuclideanSpace ℝ (Fin d) ≃ᵐ openUpperHemisphere d :=
  (gnomonicHomeomorph d).toMeasurableEquiv

/-- Evaluation of `gnomonicMeasurableEquiv d x`. -/
@[simp, grind =]
theorem coe_gnomonicMeasurableEquiv_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    ((gnomonicMeasurableEquiv d x : openUpperHemisphere d) :
      sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) = gnomonicInv x := rfl

/-- Evaluation of `(gnomonicMeasurableEquiv d).symm ω`. -/
@[simp, grind =]
theorem gnomonicMeasurableEquiv_symm_apply (d : ℕ) (ω : openUpperHemisphere d) :
    (gnomonicMeasurableEquiv d).symm ω = gnomonic ω.1 := rfl

/-- `gnomonicInv` is a measurable embedding `ℝ^d → S^d`. -/
theorem measurableEmbedding_gnomonicInv (d : ℕ) :
    MeasurableEmbedding (gnomonicInv (d := d)) :=
  (MeasurableEmbedding.subtype_coe (isOpen_openUpperHemisphere d).measurableSet).comp
    (gnomonicMeasurableEquiv d).measurableEmbedding

/-- `Subtype.val ∘ gnomonicInv` is a measurable embedding `ℝ^d → ℝ^{d+1}`. -/
theorem measurableEmbedding_gnomonicInvVec (d : ℕ) :
    MeasurableEmbedding (gnomonicInvVec (d := d)) := by
  have hEq : (gnomonicInvVec (d := d)) = ((↑) : sphere _ 1 → _) ∘ (gnomonicInv (d := d)) := rfl
  rw [hEq]
  exact (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet).comp
    (measurableEmbedding_gnomonicInv d)

end GeneralDim

section DimensionTwoGeometry

/-- In dimension `d = 2`, the Euclidean norm of `(x₁, x₂, 1)` is `√(x₁² + x₂² + 1)`
(`fig_ctor_gnomonic_2d_triangle.tex`). -/
theorem norm_planePoint_two (x : EuclideanSpace ℝ (Fin 2)) :
    ‖planePoint x‖ = √(x 0 ^ 2 + x 1 ^ 2 + 1) := by
  rw [norm_planePoint, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]

/-- Right-triangle orthogonality at the pole `northPole 2 = (0, 0, 1)`
(`fig_ctor_gnomonic_2d_triangle.tex`): `(planePoint x - northPole 2) ⊥ northPole 2`. -/
theorem inner_planePoint_sub_northPole_two (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪planePoint x - northPole 2, northPole 2⟫ = 0 := by
  rw [planePoint_def, add_sub_cancel_right, inner_planeLinearEmb_northPole]

/-- **Section 2 foreshortening angle identity** (`fig_ctor_gnomonic_2d_triangle.tex`):
in the right triangle with vertices `0`, `northPole 2 = (0, 0, 1)`, and `bx = planePoint x`,
the foreshortening angle `θ = angle bx (bx - northPole 2)` satisfies
`sin θ = 1 / ‖bx‖ = (gnomonicInvVec x) 2`. -/
theorem sin_angle_planePoint_eq_inv_norm (x : EuclideanSpace ℝ (Fin 2)) :
    Real.sin (InnerProductGeometry.angle (planePoint x) (planePoint x - northPole 2)) =
      1 / ‖planePoint x‖ ∧
      Real.sin (InnerProductGeometry.angle (planePoint x) (planePoint x - northPole 2)) =
        gnomonicInvVec x 2 := by
  set px := planePoint x
  set qx := px - northPole 2
  set θ := InnerProductGeometry.angle px qx
  have hθ0 : 0 ≤ θ := InnerProductGeometry.angle_nonneg px qx
  have hθpi : θ ≤ Real.pi := InnerProductGeometry.angle_le_pi px qx
  have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθpi
  have hpx : 0 < ‖px‖ := lt_of_lt_of_le zero_lt_one (one_le_norm_planePoint x)
  have hqx_def : qx = planeLinearEmb 2 x := by
    simp only [qx, px, planePoint_def, add_sub_cancel_right]
  have hqx_norm : ‖qx‖ = ‖x‖ := by
    rw [hqx_def, (planeLinearEmb 2).norm_map]
  have hinner : ⟪px, qx⟫ = ‖x‖ ^ 2 := by
    rw [hqx_def, inner_planePoint_planeLinearEmb, real_inner_self_eq_norm_sq]
  have hsq : Real.sin θ ^ 2 = (1 / ‖px‖) ^ 2 := by
    by_cases hx : x = 0
    · have hqx0 : qx = 0 := by rw [hqx_def, hx, map_zero]
      have hθ : θ = Real.pi / 2 := by
        dsimp only [θ]
        rw [hqx0, InnerProductGeometry.angle_zero_right]
      have hpx1 : ‖px‖ = 1 := by
        simp only [px, norm_planePoint, hx, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, zero_add, Real.sqrt_one]
      rw [hθ, Real.sin_pi_div_two, hpx1]; norm_num
    · have hcos : Real.cos θ = ‖x‖ / ‖px‖ := by
        rw [InnerProductGeometry.cos_angle, hinner, hqx_norm, sq]
        field_simp [hpx.ne', (norm_pos_iff.mpr hx).ne']
      have hsin_sq := Real.sin_sq θ
      rw [hcos, div_pow, one_sub_div (sq_pos_of_pos hpx).ne'] at hsin_sq
      have hnum : ‖px‖ ^ 2 - ‖x‖ ^ 2 = 1 := by linarith [norm_sq_planePoint x]
      rw [hnum] at hsin_sq
      rw [hsin_sq, div_pow, one_pow]
  have hsin_eq : Real.sin θ = 1 / ‖px‖ :=
    (sq_eq_sq₀ hsin_nn (div_nonneg zero_le_one hpx.le)).mp hsq
  refine ⟨hsin_eq, hsin_eq.trans ?_⟩
  rw [one_div]
  exact (gnomonicInvVec_last x).symm

end DimensionTwoGeometry

end

end Papers.arxiv_1909_07605

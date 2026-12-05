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

public import PaperLib.Geometry.Sphere.Triangle
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.LinearAlgebra.CrossProduct
public import Papers.arxiv_1909_07605.Projection
public import TauCeti.Geometry.Euclidean.Volume.Sphere
public import TauCeti.MeasureTheory.Function.AreaFormula.Integral

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Surface Jacobian of Inverse Gnomonic Projection and Sphere Measure Transport

This module computes the exact Fréchet derivative and $d$-dimensional geometric Jacobian
`LinearMap.normDet` of the inverse gnomonic projection $g_\perp^{-1} : \mathbb{R}^d \to S^d
\subset \mathbb{R}^{d+1}$, specializes to the $d = 2$ foreshortening and cross-product area
relations (`eq_forshortening`, `eq_jacobian_2d`) and $d = 1$ relation (`fig_ctor_gnomonic_1d.tex`),
and establishes the measure-transport formulas between `Measure.toSphere volume` on $S^d$ and
Lebesgue measure on $\mathbb{R}^d$.

## Main declarations

* `Papers.arxiv_1909_07605.gnomonicInvFDeriv`,
  `Papers.arxiv_1909_07605.hasFDerivAt_gnomonicInvVec`: explicit Fréchet derivative of
  `gnomonicInvVec` in arbitrary dimension $d$.
* `Papers.arxiv_1909_07605.inner_gnomonicInvFDeriv`,
  `Papers.arxiv_1909_07605.normDet_fderiv_gnomonicInvVec`: Gram matrix factorization via the
  matrix determinant lemma giving `‖dg_⊥⁻¹/dx‖ = (‖x‖² + 1)^(-(d+1)/2)` for all $d : \mathbb{N}$.
* `Papers.arxiv_1909_07605.norm_cross_fderiv_gnomonicInvVec_two`,
  `Papers.arxiv_1909_07605.eq_forshortening`,
  `Papers.arxiv_1909_07605.eq_jacobian_2d`: $d = 2$ cross-product tangent area, foreshortening
  law `‖x‖² dω = sin θ dx`, and bivariate Jacobian `(x₁² + x₂² + 1)^(-3/2)`.
* `Papers.arxiv_1909_07605.map_withDensity_normDet_gnomonicInv`,
  `Papers.arxiv_1909_07605.toSphere_volume_image_gnomonicInv`,
  `Papers.arxiv_1909_07605.setLIntegral_image_gnomonicInv`,
  `Papers.arxiv_1909_07605.integrableOn_image_gnomonicInv_iff`,
  `Papers.arxiv_1909_07605.setIntegral_image_gnomonicInv`: area-formula transport from
  $\mathbb{R}^d$ to `openUpperHemisphere d ⊆ S^d`.

## Source correspondence

* Section 1 (`fig_ctor_gnomonic_1d.tex`): `normDet_fderiv_gnomonicInvVec_one`.
* Section 2 (Eqs. (6)–(7)):
  `hasFDerivAt_gnomonicInvVec`, `normDet_fderiv_gnomonicInvVec`,
  `norm_cross_fderiv_gnomonicInvVec_two`, `eq_forshortening`, `eq_jacobian_2d`.
* Sections 3, 5, 6 (change-of-variables bridge): `map_withDensity_normDet_gnomonicInv`,
  `setLIntegral_image_gnomonicInv`, `setIntegral_image_gnomonicInv`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1909_07605

noncomputable section

open MeasureTheory Measure Metric Set
open scoped ENNReal RealInnerProductSpace Matrix

section FDerivAndNormDet

variable {d : ℕ}

/-- Explicit Fréchet derivative of `gnomonicInvVec` at `x : EuclideanSpace ℝ (Fin d)`:
`u ↦ ‖planePoint x‖⁻¹ • planeLinearEmb d u - (‖planePoint x‖ ^ 3)⁻¹ • ⟪x, u⟫ • planePoint x`. -/
def gnomonicInvFDeriv (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  ‖planePoint x‖⁻¹ • (planeLinearEmb d).toContinuousLinearMap -
    (‖planePoint x‖ ^ 3)⁻¹ • ((innerSL ℝ x).smulRight (planePoint x))

/-- Definitional unfolding of `gnomonicInvFDeriv`. -/
theorem gnomonicInvFDeriv_def (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    gnomonicInvFDeriv d x =
      ‖planePoint x‖⁻¹ • (planeLinearEmb d).toContinuousLinearMap -
        (‖planePoint x‖ ^ 3)⁻¹ • ((innerSL ℝ x).smulRight (planePoint x)) := rfl

/-- Evaluation formula for `gnomonicInvFDeriv d x` on a tangent vector `u`. -/
@[simp, grind =]
theorem gnomonicInvFDeriv_apply (x u : EuclideanSpace ℝ (Fin d)) :
    gnomonicInvFDeriv d x u =
      ‖planePoint x‖⁻¹ • planeLinearEmb d u -
        (‖planePoint x‖ ^ 3)⁻¹ • (⟪x, u⟫ • planePoint x) := rfl

/-- `gnomonicInvVec` is Fréchet differentiable at every `x`, with derivative
`gnomonicInvFDeriv d x`. -/
theorem hasFDerivAt_gnomonicInvVec (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (gnomonicInvVec (d := d)) (gnomonicInvFDeriv d x) x := by
  have hpos : 0 < ‖planePoint x‖ := lt_of_lt_of_le zero_lt_one (one_le_norm_planePoint x)
  have hp : HasFDerivAt (planePoint (d := d)) (planeLinearEmb d).toContinuousLinearMap x :=
    hasFDerivAt_planePoint x
  have hnorm : HasFDerivAt (fun y ↦ ‖planePoint y‖)
      ((‖planePoint x‖⁻¹ • innerSL ℝ (planePoint x)).comp
        (planeLinearEmb d).toContinuousLinearMap) x :=
    (TauCeti.hasFDerivAt_norm_of_ne (norm_ne_zero_iff.mp hpos.ne')).comp x hp
  have hnorm' : HasFDerivAt (fun y ↦ ‖planePoint y‖) (‖planePoint x‖⁻¹ • innerSL ℝ x) x := by
    refine hnorm.congr_fderiv ?_
    ext u
    simp
  have hinv : HasFDerivAt (fun y ↦ ‖planePoint y‖⁻¹)
      (-((‖planePoint x‖ ^ 3)⁻¹ • innerSL ℝ x)) x := by
    refine ((hasDerivAt_inv hpos.ne').comp_hasFDerivAt x hnorm').congr_fderiv ?_
    ext u
    simp
    field_simp [hpos.ne']
  have hmul : HasFDerivAt (fun y ↦ ‖planePoint y‖⁻¹ • planePoint y)
      (‖planePoint x‖⁻¹ • (planeLinearEmb d).toContinuousLinearMap +
        (-((‖planePoint x‖ ^ 3)⁻¹ • innerSL ℝ x)).smulRight (planePoint x)) x :=
    hinv.smul hp
  refine hmul.congr_fderiv ?_
  ext u i
  simp [gnomonicInvFDeriv_apply, sub_eq_add_neg]
  ring

/-- `gnomonicInvVec` is everywhere differentiable on `ℝ^d`. -/
@[fun_prop]
theorem differentiableAt_gnomonicInvVec (x : EuclideanSpace ℝ (Fin d)) :
    DifferentiableAt ℝ (gnomonicInvVec (d := d)) x :=
  (hasFDerivAt_gnomonicInvVec x).differentiableAt

/-- Explicit `fderiv` of `gnomonicInvVec` at `x`. -/
@[simp]
theorem fderiv_gnomonicInvVec (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (gnomonicInvVec (d := d)) x = gnomonicInvFDeriv d x :=
  (hasFDerivAt_gnomonicInvVec x).fderiv

/-- Tangent orthogonality: `fderiv ℝ gnomonicInvVec x u` is orthogonal to `gnomonicInvVec x`. -/
theorem inner_gnomonicInvVec_fderiv (x u : EuclideanSpace ℝ (Fin d)) :
    ⟪gnomonicInvVec x, fderiv ℝ gnomonicInvVec x u⟫ = 0 := by
  have hpos : 0 < ‖planePoint x‖ := lt_of_lt_of_le zero_lt_one (one_le_norm_planePoint x)
  rw [fderiv_gnomonicInvVec, gnomonicInvVec_def, gnomonicInvFDeriv_apply, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, inner_planePoint_planeLinearEmb,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  field_simp [hpos.ne']
  ring

/-- Inner product of two tangent vectors in the image of `gnomonicInvFDeriv d x`:
`⟪df_x u, df_x v⟫ = r⁻² ⟪u, v⟫ - r⁻⁴ ⟪x, u⟫ ⟪x, v⟫` where `r = ‖planePoint x‖`. -/
theorem inner_gnomonicInvFDeriv (x u v : EuclideanSpace ℝ (Fin d)) :
    ⟪gnomonicInvFDeriv d x u, gnomonicInvFDeriv d x v⟫ =
      (‖planePoint x‖ ^ 2)⁻¹ * ⟪u, v⟫ - (‖planePoint x‖ ^ 4)⁻¹ * (⟪x, u⟫ * ⟪x, v⟫) := by
  have hpos : 0 < ‖planePoint x‖ := lt_of_lt_of_le zero_lt_one (one_le_norm_planePoint x)
  have hpu : ⟪planePoint x, planeLinearEmb d u⟫ = ⟪x, u⟫ :=
    inner_planePoint_planeLinearEmb x u
  have hpv : ⟪planePoint x, planeLinearEmb d v⟫ = ⟪x, v⟫ :=
    inner_planePoint_planeLinearEmb x v
  have hup : ⟪planeLinearEmb d u, planePoint x⟫ = ⟪x, u⟫ := by
    rw [real_inner_comm, hpu]
  rw [gnomonicInvFDeriv_apply, gnomonicInvFDeriv_apply, inner_sub_left, inner_sub_right,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right, inner_planeLinearEmb,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, hup,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, hpv,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  field_simp [hpos.ne']
  ring

/-- **Arbitrary-dimension Jacobian of inverse gnomonic projection**:
for every `d : ℕ` and `x : EuclideanSpace ℝ (Fin d)`,
`‖dg_⊥⁻¹/dx‖ = (‖x‖² + 1)^(-(d + 1)/2)`. -/
theorem normDet_fderiv_gnomonicInvVec (x : EuclideanSpace ℝ (Fin d)) :
    (fderiv ℝ (gnomonicInvVec (d := d)) x).normDet =
      (‖x‖ ^ 2 + 1) ^ (-((d : ℝ) + 1) / 2) := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let c : ℝ := (‖planePoint x‖ ^ 2)⁻¹
  have hpos : 0 < ‖planePoint x‖ := lt_of_lt_of_le zero_lt_one (one_le_norm_planePoint x)
  have hc_pos : 0 < c := inv_pos.mpr (sq_pos_of_pos hpos)
  have hnorm_sq : ‖x‖ ^ 2 + 1 = ‖planePoint x‖ ^ 2 := (norm_sq_planePoint x).symm
  let u : Fin d → ℝ := fun i ↦ -c * x i
  let v : Fin d → ℝ := fun i ↦ x i
  have hgram : Matrix.gram ℝ (fun i ↦ fderiv ℝ (gnomonicInvVec (d := d)) x (b i)) =
      c • (1 + Matrix.replicateCol Unit u * Matrix.replicateRow Unit v) := by
    ext i j
    simp only [Matrix.gram_apply, fderiv_gnomonicInvVec, inner_gnomonicInvFDeriv,
      Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply,
      Matrix.replicateCol_apply, Matrix.replicateRow_apply, Finset.univ_unique, Finset.sum_const,
      Finset.card_singleton, one_smul, smul_eq_mul, u, v, b]
    have hbi : ⟪EuclideanSpace.basisFun (Fin d) ℝ i, EuclideanSpace.basisFun (Fin d) ℝ j⟫ =
        if i = j then (1 : ℝ) else 0 :=
      orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal i j
    have hxi : ⟪x, EuclideanSpace.basisFun (Fin d) ℝ i⟫ = x i := by
      rw [real_inner_comm, EuclideanSpace.basisFun_inner]
    have hxj : ⟪x, EuclideanSpace.basisFun (Fin d) ℝ j⟫ = x j := by
      rw [real_inner_comm, EuclideanSpace.basisFun_inner]
    rw [hbi, hxi, hxj]
    change c * (if i = j then 1 else 0) - (‖planePoint x‖ ^ 4)⁻¹ * (x i * x j) =
      c * ((if i = j then 1 else 0) + (-c * x i) * x j)
    have hpow4 : (‖planePoint x‖ ^ 4)⁻¹ = c * c := by
      dsimp only [c]
      rw [← mul_inv]
      congr 1
      ring
    rw [hpow4]
    ring
  have hdot : v ⬝ᵥ u = -c * ‖x‖ ^ 2 := by
    simp only [dotProduct, u, v, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hdet1 : (1 + Matrix.replicateCol Unit u * Matrix.replicateRow Unit v).det = c := by
    rw [Matrix.det_one_add_replicateCol_mul_replicateRow, hdot]
    dsimp only [c]
    have hsum : ‖x‖ ^ 2 + 1 = ‖planePoint x‖ ^ 2 := (norm_sq_planePoint x).symm
    field_simp [hpos.ne']
    linarith
  have hsq : ((fderiv ℝ (gnomonicInvVec (d := d)) x).normDet) ^ 2 =
      ((‖x‖ ^ 2 + 1) ^ (-((d : ℝ) + 1) / 2)) ^ 2 := by
    let T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
      fderiv ℝ (gnomonicInvVec (d := d)) x
    have hnd := T.normDet_sq_eq_det_gram b
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hnd
    have hgram_det : (Matrix.gram ℝ fun i ↦ T (b i)).det = c ^ (d + 1) := by
      change (Matrix.gram ℝ fun i ↦ fderiv ℝ (gnomonicInvVec (d := d)) x (b i)).det = c ^ (d + 1)
      rw [hgram, Matrix.det_smul, Fintype.card_fin, hdet1, pow_succ]
    change T.normDet ^ 2 = ((‖x‖ ^ 2 + 1) ^ (-((d : ℝ) + 1) / 2)) ^ 2
    rw [hnd, hgram_det]
    have hpos_x : 0 < ‖x‖ ^ 2 + 1 := by positivity
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hpos_x.le,
      show (-((d : ℝ) + 1) / 2) * ((2 : ℕ) : ℝ) = -((d + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_neg hpos_x.le, Real.rpow_natCast, hnorm_sq]
    dsimp only [c]
    rw [inv_pow]
  exact (sq_eq_sq₀ (LinearMap.normDet_nonneg _)
    (Real.rpow_nonneg (by positivity) _)).mp hsq

/-- The geometric Jacobian `(fderiv ℝ gnomonicInvVec x).normDet` is strictly positive everywhere. -/
theorem normDet_fderiv_gnomonicInvVec_pos (x : EuclideanSpace ℝ (Fin d)) :
    0 < (fderiv ℝ (gnomonicInvVec (d := d)) x).normDet := by
  rw [normDet_fderiv_gnomonicInvVec]
  exact Real.rpow_pos_of_pos (by positivity) _

/-- `fderiv ℝ gnomonicInvVec x` is injective at every `x : EuclideanSpace ℝ (Fin d)`. -/
theorem injective_fderiv_gnomonicInvVec (x : EuclideanSpace ℝ (Fin d)) :
    Function.Injective (fderiv ℝ (gnomonicInvVec (d := d)) x) := by
  change Function.Injective
    (fderiv ℝ (gnomonicInvVec (d := d)) x :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin (d + 1)))
  rw [← LinearMap.ker_eq_bot]
  by_contra hker
  have h0 := LinearMap.normDet_eq_zero_iff_ker_ne_bot.mpr hker
  exact (normDet_fderiv_gnomonicInvVec_pos x).ne' h0

end FDerivAndNormDet

section LowDimensionalGeometry

/-- **Univariate Jacobian** (`fig_ctor_gnomonic_1d.tex`): for `d = 1`,
`dω = (x₁² + 1)⁻¹ dx₁`. -/
theorem normDet_fderiv_gnomonicInvVec_one (x : EuclideanSpace ℝ (Fin 1)) :
    (fderiv ℝ (gnomonicInvVec (d := 1)) x).normDet = (x 0 ^ 2 + 1)⁻¹ := by
  rw [normDet_fderiv_gnomonicInvVec, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
  simp only [Real.norm_eq_abs, sq_abs, Nat.cast_one]
  norm_num [Real.rpow_neg_one]

/-- **Bivariate Jacobian** (`eq_jacobian_2d`): for `d = 2`,
`‖dg_⊥⁻¹/dx‖ = (x₁² + x₂² + 1)^(-3/2)`. -/
theorem eq_jacobian_2d (x : EuclideanSpace ℝ (Fin 2)) :
    (fderiv ℝ (gnomonicInvVec (d := 2)) x).normDet = (x 0 ^ 2 + x 1 ^ 2 + 1) ^ (-(3 : ℝ) / 2) := by
  rw [normDet_fderiv_gnomonicInvVec, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs, Nat.cast_ofNat]
  norm_num

/-- **Cross-product area identity in `ℝ³`**: for `d = 2`, the Euclidean norm of the cross
product of `dg_⊥⁻¹/dx₁ × dg_⊥⁻¹/dx₂` equals `(fderiv ℝ gnomonicInvVec x).normDet`. -/
theorem norm_cross_fderiv_gnomonicInvVec_two (x : EuclideanSpace ℝ (Fin 2)) :
    ‖(fderiv ℝ (gnomonicInvVec (d := 2)) x (EuclideanSpace.basisFun (Fin 2) ℝ 0)).cross
        (fderiv ℝ (gnomonicInvVec (d := 2)) x (EuclideanSpace.basisFun (Fin 2) ℝ 1))‖ =
      (fderiv ℝ (gnomonicInvVec (d := 2)) x).normDet := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    fderiv ℝ (gnomonicInvVec (d := 2)) x
  have hsq : ‖(T (b 0)).cross (T (b 1))‖ ^ 2 = (T.normDet) ^ 2 := by
    have hnd := T.normDet_sq_eq_det_gram b
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hnd
    rw [EuclideanSpace.norm_sq_cross, hnd, Matrix.det_fin_two, Matrix.gram_apply,
      Matrix.gram_apply, Matrix.gram_apply, Matrix.gram_apply, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, real_inner_comm (T (b 1)) (T (b 0))]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (LinearMap.normDet_nonneg _)).mp hsq

/-- **Section 2 foreshortening law (`eq_forshortening`)**: in dimension `d = 2`, the surface
Jacobian satisfies `‖planePoint x‖² * ‖dg_⊥⁻¹/dx‖ = sin θ`, where
`θ = angle (planePoint x) (planePoint x - northPole 2)`. -/
theorem eq_forshortening (x : EuclideanSpace ℝ (Fin 2)) :
    ‖planePoint x‖ ^ 2 * (fderiv ℝ (gnomonicInvVec (d := 2)) x).normDet =
      Real.sin (InnerProductGeometry.angle (planePoint x) (planePoint x - northPole 2)) := by
  have hpos : 0 < ‖planePoint x‖ := lt_of_lt_of_le zero_lt_one (one_le_norm_planePoint x)
  have hsin := (sin_angle_planePoint_eq_inv_norm x).1
  have hp3 : (‖x‖ ^ 2 + 1) ^ (-((2 : ℝ) + 1) / 2) = 1 / ‖planePoint x‖ ^ 3 := by
    rw [← norm_sq_planePoint x, ← Real.rpow_natCast ‖planePoint x‖ 2, ← Real.rpow_mul hpos.le,
      show ((2 : ℕ) : ℝ) * (-((2 : ℝ) + 1) / 2) = -((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hpos.le, Real.rpow_natCast, one_div]
  rw [hsin, normDet_fderiv_gnomonicInvVec, Nat.cast_ofNat, hp3]
  field_simp [hpos.ne']

end LowDimensionalGeometry

section MeasureTransport

variable {d : ℕ}

/-- The unnormalized Jacobian density `(‖x‖² + 1)^(-(d+1)/2)` of `gnomonicInv` on `ℝ^d`. -/
def gnomonicJacobian (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (‖x‖ ^ 2 + 1) ^ (-((d : ℝ) + 1) / 2)

/-- Definitional unfolding of `gnomonicJacobian`. -/
theorem gnomonicJacobian_def (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    gnomonicJacobian d x = (‖x‖ ^ 2 + 1) ^ (-((d : ℝ) + 1) / 2) := rfl

/-- Positivity of `gnomonicJacobian d x`. -/
theorem gnomonicJacobian_pos (x : EuclideanSpace ℝ (Fin d)) :
    0 < gnomonicJacobian d x :=
  Real.rpow_pos_of_pos (by positivity) _

/-- Nonnegativity of `gnomonicJacobian d x`. -/
theorem gnomonicJacobian_nonneg (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ gnomonicJacobian d x :=
  (gnomonicJacobian_pos x).le

/-- Measurability of `gnomonicJacobian d`. -/
@[fun_prop]
theorem measurable_gnomonicJacobian (d : ℕ) : Measurable (gnomonicJacobian d) :=
  ((continuous_norm.pow 2).add continuous_const).rpow_const
    (fun x ↦ Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg ‖x‖) zero_lt_one).ne') |>.measurable

/-- **Fundamental surface-area pushforward identity**: pushing forward Lebesgue measure on `ℝ^d`
weighted by `gnomonicJacobian d` via `gnomonicInv` gives `Measure.toSphere volume` restricted to
`openUpperHemisphere d ⊆ S^d`. -/
theorem map_withDensity_normDet_gnomonicInv (d : ℕ) :
    Measure.map (gnomonicInv (d := d))
        (volume.withDensity fun x ↦ ENNReal.ofReal (gnomonicJacobian d x)) =
      ((volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere).restrict
        (openUpperHemisphere d) := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let ι : sphere (0 : E) 1 → E := (↑)
  have hι : MeasurableEmbedding ι := MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet
  have hg : MeasurableEmbedding (gnomonicInv (d := d)) := measurableEmbedding_gnomonicInv d
  ext T hT
  rw [Measure.map_apply hg.measurable hT, Measure.restrict_apply hT,
    withDensity_apply _ (hg.measurable hT)]
  have htoSph : (volume : Measure E).toSphere (T ∩ openUpperHemisphere d) =
      μHE[d] (ι '' (T ∩ openUpperHemisphere d)) := by
    have hcomp := congrArg (fun ν : Measure (sphere (0 : E) 1) ↦ ν (T ∩ openUpperHemisphere d))
      (TauCeti.toSphere_volume_eq_comap_euclideanHausdorffMeasure (E := E))
    rw [finrank_euclideanSpace_fin, Nat.add_sub_cancel, hι.comap_apply] at hcomp
    exact hcomp
  have himg_eq : gnomonicInvVec '' (gnomonicInv ⁻¹' T) = ι '' (T ∩ openUpperHemisphere d) := by
    ext y
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff]
    constructor
    · rintro ⟨x, hxT, rfl⟩
      exact ⟨gnomonicInv x, ⟨hxT, gnomonicInv_mem_openUpperHemisphere x⟩, rfl⟩
    · rintro ⟨ω, ⟨hωT, hωH⟩, rfl⟩
      refine ⟨gnomonic ω, ?_, ?_⟩
      · simpa [gnomonicInv_gnomonic_of_mem hωH] using hωT
      · exact congrArg Subtype.val (gnomonicInv_gnomonic_of_mem hωH)
  have hμH := TauCeti.lintegral_image_eq_lintegral_normDet_fderiv_mul
    (f := gnomonicInvVec (d := d)) (s := gnomonicInv ⁻¹' T)
    (hg.measurable hT) (fun x _ ↦ differentiableAt_gnomonicInvVec x)
    (fun x _ ↦ injective_fderiv_gnomonicInvVec x)
    ((gnomonicInvVec_injective d).injOn) (fun _ ↦ 1)
  simp only [mul_one, finrank_euclideanSpace_fin] at hμH
  rw [MeasureTheory.setLIntegral_one, himg_eq, ← htoSph] at hμH
  rw [hμH]
  refine setLIntegral_congr_fun (hg.measurable hT) fun x _ ↦ ?_
  rw [normDet_fderiv_gnomonicInvVec, gnomonicJacobian_def]

/-- Restriction of `map_withDensity_normDet_gnomonicInv` to any measurable subset `D ⊆ ℝ^d`. -/
theorem restrict_map_withDensity_gnomonicInv {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : MeasurableSet D) :
    ((volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere).restrict
        (gnomonicInv '' D) =
      Measure.map (gnomonicInv (d := d))
        ((volume.restrict D).withDensity fun x ↦ ENNReal.ofReal (gnomonicJacobian d x)) := by
  have hg : MeasurableEmbedding (gnomonicInv (d := d)) := measurableEmbedding_gnomonicInv d
  have himg_meas : MeasurableSet (gnomonicInv '' D) := hg.measurableSet_image.mpr hD
  have hsub : gnomonicInv '' D ⊆ openUpperHemisphere d := by
    rintro _ ⟨x, _, rfl⟩
    exact gnomonicInv_mem_openUpperHemisphere x
  rw [← Set.inter_eq_left.mpr hsub, ← Measure.restrict_restrict himg_meas]
  have hres := congrArg (fun ν ↦ ν.restrict (gnomonicInv '' D))
    (map_withDensity_normDet_gnomonicInv d)
  rw [← hres, hg.restrict_map]
  simp only [preimage_gnomonicInv_image, restrict_withDensity hD]

/-- Exact spherical-area formula for the gnomonic image `gnomonicInv '' D` of any measurable
`D ⊆ ℝ^d`. -/
theorem toSphere_volume_image_gnomonicInv {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : MeasurableSet D) :
    (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere (gnomonicInv '' D) =
      ∫⁻ x in D, ENNReal.ofReal (gnomonicJacobian d x) := by
  have h := congrArg (fun ν ↦ ν Set.univ) (restrict_map_withDensity_gnomonicInv hD)
  simp only [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] at h
  rw [h, Measure.map_apply (measurableEmbedding_gnomonicInv d).measurable MeasurableSet.univ,
    Set.preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]

/-- Tonelli / ENNReal change-of-variables formula from `gnomonicInv '' D ⊆ S^d` to `D ⊆ ℝ^d`. -/
theorem setLIntegral_image_gnomonicInv {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : MeasurableSet D) (h : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ≥0∞) :
    ∫⁻ ω in gnomonicInv '' D, h ω ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere =
      ∫⁻ x in D, ENNReal.ofReal (gnomonicJacobian d x) * h (gnomonicInv x) := by
  rw [restrict_map_withDensity_gnomonicInv hD,
    (measurableEmbedding_gnomonicInv d).lintegral_map]
  exact lintegral_withDensity_eq_lintegral_mul_non_measurable₀ (volume.restrict D)
    ((measurable_gnomonicJacobian d).ennreal_ofReal).aemeasurable
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) _

/-- Bochner integrability equivalence between `h` on `gnomonicInv '' D` and
`gnomonicJacobian d x • h (gnomonicInv x)` on `D`. -/
theorem integrableOn_image_gnomonicInv_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : MeasurableSet D)
    (h : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → F) :
    IntegrableOn h (gnomonicInv '' D)
        (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere ↔
      IntegrableOn (fun x ↦ gnomonicJacobian d x • h (gnomonicInv x)) D := by
  rw [IntegrableOn, restrict_map_withDensity_gnomonicInv hD,
    (measurableEmbedding_gnomonicInv d).integrable_map_iff,
    integrable_withDensity_iff_integrable_smul₀']
  · simp only [ENNReal.toReal_ofReal (gnomonicJacobian_nonneg _), Function.comp_apply,
      IntegrableOn]
  · exact ((measurable_gnomonicJacobian d).ennreal_ofReal).aemeasurable
  · exact Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top

/-- Bochner surface-integral change-of-variables formula from `gnomonicInv '' D ⊆ S^d` to
`D ⊆ ℝ^d`. -/
theorem setIntegral_image_gnomonicInv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : MeasurableSet D)
    (h : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → F) :
    ∫ ω in gnomonicInv '' D, h ω ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere =
      ∫ x in D, gnomonicJacobian d x • h (gnomonicInv x) := by
  rw [restrict_map_withDensity_gnomonicInv hD,
    (measurableEmbedding_gnomonicInv d).integral_map,
    integral_withDensity_eq_integral_toReal_smul₀]
  · simp only [ENNReal.toReal_ofReal (gnomonicJacobian_nonneg _)]
  · exact ((measurable_gnomonicJacobian d).ennreal_ofReal).aemeasurable
  · exact Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top

end MeasureTransport

end

end Papers.arxiv_1909_07605

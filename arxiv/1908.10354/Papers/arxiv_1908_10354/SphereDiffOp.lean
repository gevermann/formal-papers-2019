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

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Support
public import Papers.arxiv_1908_10354.SphereLaplacian

import PaperLib.Geometry.Riemannian.SphereLaplacian
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Intrinsic Spherical Differential Operators for Strictly Positive Hemisphere Potentials

This module differentiates twice under the strictly positive hemisphere integral
`posHemisphereRpowIntegral q ν x = ∫ y, ⟪x, y⟫_ℝ ^ q ∂ν` (`d ≥ 2`) and constructs the iterated
shifted spherical differential operators `D^{(k)} = Δ_{S^{d-1}} ∘ S_{k-1} ∘ ⋯ ∘ S_0` of order
`2k + 2`, where `S_j u = Δ_{S^{d-1}} u + (p - 2j)(p - 2j + d - 2) u`. Because `D^{(k)}` locally
annihilates constants on open sets while acting with strict sign on `posHemisphereRpowIntegral p ν`
whenever `p > 0` is not an even integer, such a potential cannot be constant on any nonempty open
subset of `S^{d-1}` where `⟪x, y⟫_ℝ > δ > 0` uniformly on `ν.support`.

## Main declarations

* `Papers.arxiv_1908_10354.posHemisphereRpowIntegral`,
  `Papers.arxiv_1908_10354.posHemisphereRpowIntegral_def`,
  `Papers.arxiv_1908_10354.contMDiffAt_posHemisphereRpowIntegral`,
  `Papers.arxiv_1908_10354.sphereLaplaceBeltrami_posHemisphereRpowIntegral`:
  `C²` regularity and Laplace–Beltrami identity under the strictly positive hemisphere integral.
* `Papers.arxiv_1908_10354.sphereIterShiftOp`,
  `Papers.arxiv_1908_10354.sphereIterShiftOp_zero`,
  `Papers.arxiv_1908_10354.sphereIterShiftOp_succ`,
  `Papers.arxiv_1908_10354.sphereIterDiffOp`,
  `Papers.arxiv_1908_10354.sphereIterDiffOp_def`,
  `Papers.arxiv_1908_10354.sphereIterShiftOp_constOn_open`,
  `Papers.arxiv_1908_10354.sphereIterDiffOp_constOn_open`,
  `Papers.arxiv_1908_10354.sphereIterShiftOp_posHemisphereRpowIntegral`,
  `Papers.arxiv_1908_10354.sphereIterDiffOp_posHemisphereRpowIntegral`:
  iterated shifted spherical differential operators and their action on constants and potentials.
* `Papers.arxiv_1908_10354.not_constOn_posHemisphere_rpow_integral`,
  `Papers.arxiv_1908_10354.not_constOn_posHemisphere_rpow_integral_dim_three_three_halves`,
  `Papers.arxiv_1908_10354.printed_eq421_ne_eq422_dim_three_five`:
  non-constancy of `x ↦ ∫ y, ⟪x, y⟫_ℝ ^ p ∂ν` on any nonempty open set separated from
  `ν.support^⊥` for `d ≥ 2` and `p ∈ (0, ∞) \ 2ℕ`, an intended-domain witness on `S²`, and an
  explicit counterexample to the printed operator in Eq. `(4.14)`.

## Source correspondence

* `arXiv:1908.10354v1` (Section 4, proof of Proposition 4.3, equations `(4.10)`–`(4.15)`):
  * Eqs. `(4.13)`–`(4.14)`: `Papers.arxiv_1908_10354.sphereIterShiftOp`,
    `Papers.arxiv_1908_10354.sphereIterDiffOp`.
  * Eq. `(4.15)`:
    `Papers.arxiv_1908_10354.sphereIterShiftOp_posHemisphereRpowIntegral`,
    `Papers.arxiv_1908_10354.sphereIterDiffOp_posHemisphereRpowIntegral`.
  * Eq. `(4.10)`: `Papers.arxiv_1908_10354.not_constOn_posHemisphere_rpow_integral`.

## Formalization notes

In `arXiv:1908.10354v1` equations `(4.12)`–`(4.15)`, the coefficient of `⟪x, y⟫ ^ p` in
`Δ_{S^{d-1}}(⟪x, y⟫ ^ p)` is printed as `-p (p + d - 1)` rather than the exact spherical
Laplace–Beltrami coefficient `-p (p + d - 2)` on `S^{d-1} ⊂ ℝ^d`, and `(4.14)` places an
additional falling-factorial product inside each shift constant of `D^{(k)}`. Here we formalize
the exact iterated operator `D^{(k)} = Δ ∘ S_{k-1} ∘ ⋯ ∘ S_0` with
`S_j u = Δ u + (p - 2j)(p - 2j + d - 2) u`. The sign analysis still holds verbatim for all `d ≥ 2`
and `p ∈ (0, ∞) \ 2ℕ`, with endpoint value `(p - 2k - 1) - (p - 2k + d - 2) = 1 - d ≤ -1 < 0`
instead of `-d < 0`. See `README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Metric Module Set Topology
open scoped ContDiff InnerProductSpace Laplacian Manifold RealInnerProductSpace

namespace Papers.arxiv_1908_10354

/-! ### Section 1: Private helpers and differentiation under the positive-hemisphere integral -/

section HemisphereIntegral

private lemma finrank_euclideanSpace_sub_one_add_one {d : ℕ} (hd : 2 ≤ d) :
    Fact (finrank ℝ (EuclideanSpace ℝ (Fin d)) = (d - 1) + 1) :=
  ⟨by rw [finrank_euclideanSpace_fin]; omega⟩

private lemma rpow_sub_two_mul_sq {t q : ℝ} (ht : 0 < t) : t ^ (q - 2) * t ^ 2 = t ^ q := by
  rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht]
  simp

private lemma traceL_smulRight_innerSL {d : ℕ} (c : ℝ)
    (y : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    TauCeti.traceL ((c • innerSL ℝ (y : EuclideanSpace ℝ (Fin d))).smulRight
      (innerSL ℝ (y : EuclideanSpace ℝ (Fin d)))) = c := by
  let b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d))
  rw [TauCeti.traceL_apply]
  have hsum : ∑ i, ((c • innerSL ℝ (y : EuclideanSpace ℝ (Fin d))).smulRight
        (innerSL ℝ (y : EuclideanSpace ℝ (Fin d)))) (b i) (b i) =
      c * ∑ i, ⟪(y : EuclideanSpace ℝ (Fin d)), b i⟫_ℝ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
    ring
  rw [hsum, b.sum_sq_inner_left (y : EuclideanSpace ℝ (Fin d)), norm_eq_of_mem_sphere y,
    one_pow, mul_one]

/-- The `q`-th power height integral `x ↦ ∫ y, ⟪x, y⟫_ℝ ^ q ∂ν` of a measure `ν` on the unit sphere
`S^{d-1} ⊂ ℝ^d`. -/
noncomputable def posHemisphereRpowIntegral {d : ℕ} (q : ℝ)
    (ν : Measure (sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : ℝ :=
  ∫ y, ⟪(x : EuclideanSpace ℝ (Fin d)), (y : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ q ∂ν

/-- Definitional unfolding of `posHemisphereRpowIntegral`. -/
theorem posHemisphereRpowIntegral_def {d : ℕ} (q : ℝ)
    (ν : Measure (sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    posHemisphereRpowIntegral q ν x =
      ∫ y, ⟪(x : EuclideanSpace ℝ (Fin d)), (y : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ q ∂ν := by
  rw [posHemisphereRpowIntegral]

private lemma rpow_le_max_of_bounds {t a b r : ℝ} (ha : 0 < a) (hat : a ≤ t) (htb : t ≤ b) :
    t ^ r ≤ max (a ^ r) (b ^ r) := by
  rcases le_total 0 r with hr | hr
  · exact (Real.rpow_le_rpow (ha.le.trans hat) htb hr).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_nonpos ha hat hr).trans (le_max_left _ _)

private lemma inner_bounds_of_mem_ball {d : ℕ} {x y : sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {w : EuclideanSpace ℝ (Fin d)} {δ : ℝ}
    (hxy : δ < ⟪(x : EuclideanSpace ℝ (Fin d)), (y : EuclideanSpace ℝ (Fin d))⟫_ℝ)
    (hw : w ∈ ball (x : EuclideanSpace ℝ (Fin d)) (δ / 2)) :
    δ / 2 < ⟪w, (y : EuclideanSpace ℝ (Fin d))⟫_ℝ ∧
      ⟪w, (y : EuclideanSpace ℝ (Fin d))⟫_ℝ ≤ 1 + δ / 2 := by
  have hdist : ‖w - (x : EuclideanSpace ℝ (Fin d))‖ < δ / 2 := by
    simpa [mem_ball, dist_eq_norm] using hw
  have hy_norm : ‖(y : EuclideanSpace ℝ (Fin d))‖ = 1 := norm_eq_of_mem_sphere y
  have hdiff : |⟪w - (x : EuclideanSpace ℝ (Fin d)), (y : EuclideanSpace ℝ (Fin d))⟫_ℝ| < δ / 2 :=
    (abs_real_inner_le_norm _ _).trans_lt (by simpa [hy_norm] using hdist)
  have htri := norm_add_le (w - (x : EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d))
  rw [sub_add_cancel, norm_eq_of_mem_sphere x] at htri
  have hsub := inner_sub_left (𝕜 := ℝ) w (x : EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d))
  exact ⟨by linarith [(abs_lt.mp hdiff).1],
    (real_inner_le_norm _ _).trans (by rw [hy_norm, mul_one]; linarith)⟩

private lemma opNorm_innerSL_sphere_le_one {d : ℕ}
    (y : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ‖innerSL ℝ (y : EuclideanSpace ℝ (Fin d))‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [innerSL_apply_apply, Real.norm_eq_abs, one_mul]
  simpa [norm_eq_of_mem_sphere y] using abs_real_inner_le_norm (y : EuclideanSpace ℝ (Fin d)) v

private lemma aestronglyMeasurable_inner_rpow {d : ℕ} (q : ℝ)
    (ν : Measure (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) (w : EuclideanSpace ℝ (Fin d)) :
    AEStronglyMeasurable
      (fun y : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ ⟪w, (y : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ q)
      ν :=
  (((continuous_const.inner continuous_subtype_val).measurable).pow_const q).aestronglyMeasurable

private lemma aestronglyMeasurable_innerSL {d : ℕ}
    (ν : Measure (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) :
    AEStronglyMeasurable
      (fun y : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ innerSL ℝ (y : EuclideanSpace ℝ (Fin d)))
      ν :=
  ((innerSL ℝ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous.comp
    continuous_subtype_val).aestronglyMeasurable

private lemma aestronglyMeasurable_first_integrand {d : ℕ} (q : ℝ)
    (ν : Measure (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) (w : EuclideanSpace ℝ (Fin d)) :
    AEStronglyMeasurable
      (fun y : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        (q * ⟪w, (y : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ (q - 1)) •
          innerSL ℝ (y : EuclideanSpace ℝ (Fin d))) ν :=
  ((aestronglyMeasurable_inner_rpow (q - 1) ν w).const_mul q).smul
    (aestronglyMeasurable_innerSL ν)

private lemma aestronglyMeasurable_second_integrand {d : ℕ} (q : ℝ)
    (ν : Measure (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) (w : EuclideanSpace ℝ (Fin d)) :
    AEStronglyMeasurable
      (fun y : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        ((q * (q - 1) * ⟪w, (y : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ (q - 2)) •
          innerSL ℝ (y : EuclideanSpace ℝ (Fin d))).smulRight
            (innerSL ℝ (y : EuclideanSpace ℝ (Fin d)))) ν :=
  (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin d))
    (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)).continuous₂.comp_aestronglyMeasurable
    ((((aestronglyMeasurable_inner_rpow (q - 2) ν w).const_mul (q * (q - 1))).smul
      (aestronglyMeasurable_innerSL ν)).prodMk (aestronglyMeasurable_innerSL ν))

private lemma norm_smul_innerSL_le {d : ℕ} (c r : ℝ)
    {x y : sphere (0 : EuclideanSpace ℝ (Fin d)) 1} {w : EuclideanSpace ℝ (Fin d)} {δ : ℝ}
    (hδ : 0 < δ)
    (hxy : δ < ⟪(x : EuclideanSpace ℝ (Fin d)), (y : EuclideanSpace ℝ (Fin d))⟫_ℝ)
    (hw : w ∈ ball (x : EuclideanSpace ℝ (Fin d)) (δ / 2)) :
    ‖(c * ⟪w, (y : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ r) •
        innerSL ℝ (y : EuclideanSpace ℝ (Fin d))‖ ≤
      |c| * max ((δ / 2) ^ r) ((1 + δ / 2) ^ r) := by
  obtain ⟨hlo, hhi⟩ := inner_bounds_of_mem_ball hxy hw
  have hpos_rpow : 0 ≤ ⟪w, (y : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ r :=
    Real.rpow_nonneg ((half_pos hδ).trans hlo).le _
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hpos_rpow]
  calc
    |c| * ⟪w, (y : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ r * ‖innerSL ℝ (y : EuclideanSpace ℝ (Fin d))‖
      ≤ |c| * ⟪w, (y : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ r * 1 := by
        gcongr; exact opNorm_innerSL_sphere_le_one y
    _ ≤ |c| * max ((δ / 2) ^ r) ((1 + δ / 2) ^ r) := by
        rw [mul_one]; gcongr; exact rpow_le_max_of_bounds (half_pos hδ) hlo.le hhi

private lemma norm_second_integrand_le {d : ℕ} (q : ℝ)
    {x y : sphere (0 : EuclideanSpace ℝ (Fin d)) 1} {w : EuclideanSpace ℝ (Fin d)} {δ : ℝ}
    (hδ : 0 < δ)
    (hxy : δ < ⟪(x : EuclideanSpace ℝ (Fin d)), (y : EuclideanSpace ℝ (Fin d))⟫_ℝ)
    (hw : w ∈ ball (x : EuclideanSpace ℝ (Fin d)) (δ / 2)) :
    ‖((q * (q - 1) * ⟪w, (y : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ (q - 2)) •
        innerSL ℝ (y : EuclideanSpace ℝ (Fin d))).smulRight
          (innerSL ℝ (y : EuclideanSpace ℝ (Fin d)))‖ ≤
      |q * (q - 1)| * max ((δ / 2) ^ (q - 2)) ((1 + δ / 2) ^ (q - 2)) := by
  rw [ContinuousLinearMap.norm_smulRight_apply]
  have h1 := norm_smul_innerSL_le (q * (q - 1)) (q - 2) hδ hxy hw
  have h2 := opNorm_innerSL_sphere_le_one y
  simpa only [mul_one] using mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)

private lemma hasFDerivAt_inner_rpow {d : ℕ} (q : ℝ)
    {w y : EuclideanSpace ℝ (Fin d)} (hwy : 0 < ⟪w, y⟫_ℝ) :
    HasFDerivAt (fun v : EuclideanSpace ℝ (Fin d) ↦ ⟪v, y⟫_ℝ ^ q)
      ((q * ⟪w, y⟫_ℝ ^ (q - 1)) • innerSL ℝ y) w := by
  have heq : (fun v : EuclideanSpace ℝ (Fin d) ↦ ⟪v, y⟫_ℝ ^ q) =
      (fun t : ℝ ↦ t ^ q) ∘ innerSL ℝ y := funext fun v ↦ by simp [real_inner_comm]
  have hyw : 0 < ⟪y, w⟫_ℝ := by rwa [real_inner_comm]
  have hd : HasDerivAt (fun t : ℝ ↦ t ^ q) (q * ⟪y, w⟫_ℝ ^ (q - 1)) (innerSL ℝ y w) := by
    simpa [innerSL_apply_apply] using Real.hasDerivAt_rpow_const (p := q) (Or.inl hyw.ne')
  rw [heq]
  simpa [real_inner_comm] using hd.comp_hasFDerivAt w (innerSL ℝ y).hasFDerivAt

private lemma hasFDerivAt_fderiv_inner_rpow {d : ℕ} (q : ℝ)
    {w y : EuclideanSpace ℝ (Fin d)} (hwy : 0 < ⟪w, y⟫_ℝ) :
    HasFDerivAt
      (fun v : EuclideanSpace ℝ (Fin d) ↦ (q * ⟪v, y⟫_ℝ ^ (q - 1)) • innerSL ℝ y)
      (((q * (q - 1) * ⟪w, y⟫_ℝ ^ (q - 2)) • innerSL ℝ y).smulRight (innerSL ℝ y)) w := by
  have h1 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin d) ↦ q * ⟪v, y⟫_ℝ ^ (q - 1))
      ((q * (q - 1) * ⟪w, y⟫_ℝ ^ (q - 2)) • innerSL ℝ y) w := by
    convert (hasFDerivAt_inner_rpow (q - 1) hwy).const_mul q using 1
    ext v
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, show q - 1 - 1 = q - 2 by ring]
    ring
  exact h1.smul_const (innerSL ℝ y)

section AmbientRpowHelpers

variable {d : ℕ} {ν : Measure (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)} [IsFiniteMeasure ν]
  {x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1} {δ : ℝ}

private lemma integrable_inner_rpow_of_mem_ball (q : ℝ) (hδ : 0 < δ)
    (hpos : ∀ y ∈ ν.support,
      δ < ⟪(x : EuclideanSpace ℝ (Fin d)), (y : EuclideanSpace ℝ (Fin d))⟫_ℝ)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ ball (x : EuclideanSpace ℝ (Fin d)) (δ / 2)) :
    Integrable
      (fun y : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ ⟪w, (y : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ q)
      ν := by
  refine (integrable_const (max ((δ / 2) ^ q) ((1 + δ / 2) ^ q))).mono'
    (aestronglyMeasurable_inner_rpow q ν w) ?_
  filter_upwards [ν.support_mem_ae] with y hy
  obtain ⟨hlo, hhi⟩ := inner_bounds_of_mem_ball (hpos y hy) hw
  rw [Real.norm_of_nonneg (Real.rpow_nonneg ((half_pos hδ).trans hlo).le _)]
  exact rpow_le_max_of_bounds (half_pos hδ) hlo.le hhi

private lemma integrable_first_integrand (q : ℝ) (hδ : 0 < δ)
    (hpos : ∀ y ∈ ν.support,
      δ < ⟪(x : EuclideanSpace ℝ (Fin d)), (y : EuclideanSpace ℝ (Fin d))⟫_ℝ)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ ball (x : EuclideanSpace ℝ (Fin d)) (δ / 2)) :
    Integrable (fun y : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      (q * ⟪w, (y : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ (q - 1)) •
        innerSL ℝ (y : EuclideanSpace ℝ (Fin d))) ν := by
  refine (integrable_const (|q| * max ((δ / 2) ^ (q - 1)) ((1 + δ / 2) ^ (q - 1)))).mono'
    (aestronglyMeasurable_first_integrand q ν w) ?_
  filter_upwards [ν.support_mem_ae] with y hy
  exact norm_smul_innerSL_le q (q - 1) hδ (hpos y hy) hw

private lemma hasFDerivAt_ambientRpowIntegral (q : ℝ) (hδ : 0 < δ)
    (hpos : ∀ y ∈ ν.support,
      δ < ⟪(x : EuclideanSpace ℝ (Fin d)), (y : EuclideanSpace ℝ (Fin d))⟫_ℝ)
    {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : w₀ ∈ ball (x : EuclideanSpace ℝ (Fin d)) (δ / 2)) :
    HasFDerivAt
      (fun w : EuclideanSpace ℝ (Fin d) ↦
        ∫ y, ⟪w, (y : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ q ∂ν)
      (∫ y, (q * ⟪w₀, (y : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ (q - 1)) •
        innerSL ℝ (y : EuclideanSpace ℝ (Fin d)) ∂ν) w₀ := by
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (s := ball (x : EuclideanSpace ℝ (Fin d)) (δ / 2))
    (F' := fun w (y : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ↦
      (q * ⟪w, (y : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ (q - 1)) •
        innerSL ℝ (y : EuclideanSpace ℝ (Fin d)))
    (bound := fun _ ↦ |q| * max ((δ / 2) ^ (q - 1)) ((1 + δ / 2) ^ (q - 1)))
    (isOpen_ball.mem_nhds hw₀)
    (Eventually.of_forall fun w ↦ aestronglyMeasurable_inner_rpow q ν w)
    (integrable_inner_rpow_of_mem_ball q hδ hpos hw₀)
    (aestronglyMeasurable_first_integrand q ν w₀) ?_ (integrable_const _) ?_
  · filter_upwards [ν.support_mem_ae] with y hy w hw
    exact norm_smul_innerSL_le q (q - 1) hδ (hpos y hy) hw
  · filter_upwards [ν.support_mem_ae] with y hy w hw
    exact hasFDerivAt_inner_rpow q ((half_pos hδ).trans (inner_bounds_of_mem_ball (hpos y hy) hw).1)

private lemma hasFDerivAt_fderiv_ambientRpowIntegral (q : ℝ) (hδ : 0 < δ)
    (hpos : ∀ y ∈ ν.support,
      δ < ⟪(x : EuclideanSpace ℝ (Fin d)), (y : EuclideanSpace ℝ (Fin d))⟫_ℝ)
    {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : w₀ ∈ ball (x : EuclideanSpace ℝ (Fin d)) (δ / 2)) :
    HasFDerivAt
      (fun w : EuclideanSpace ℝ (Fin d) ↦
        ∫ y, (q * ⟪w, (y : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ (q - 1)) •
          innerSL ℝ (y : EuclideanSpace ℝ (Fin d)) ∂ν)
      (∫ y, ((q * (q - 1) * ⟪w₀, (y : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ (q - 2)) •
        innerSL ℝ (y : EuclideanSpace ℝ (Fin d))).smulRight
          (innerSL ℝ (y : EuclideanSpace ℝ (Fin d))) ∂ν) w₀ := by
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (s := ball (x : EuclideanSpace ℝ (Fin d)) (δ / 2))
    (F' := fun w (y : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ↦
      ((q * (q - 1) * ⟪w, (y : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ (q - 2)) •
        innerSL ℝ (y : EuclideanSpace ℝ (Fin d))).smulRight
          (innerSL ℝ (y : EuclideanSpace ℝ (Fin d))))
    (bound := fun _ ↦ |q * (q - 1)| * max ((δ / 2) ^ (q - 2)) ((1 + δ / 2) ^ (q - 2)))
    (isOpen_ball.mem_nhds hw₀)
    (Eventually.of_forall fun w ↦ aestronglyMeasurable_first_integrand q ν w)
    (integrable_first_integrand q hδ hpos hw₀)
    (aestronglyMeasurable_second_integrand q ν w₀) ?_ (integrable_const _) ?_
  · filter_upwards [ν.support_mem_ae] with y hy w hw
    exact norm_second_integrand_le q hδ (hpos y hy) hw
  · filter_upwards [ν.support_mem_ae] with y hy w hw
    exact hasFDerivAt_fderiv_inner_rpow q
      ((half_pos hδ).trans (inner_bounds_of_mem_ball (hpos y hy) hw).1)

private lemma contDiffAt_ambientRpowIntegral (q : ℝ) (hδ : 0 < δ)
    (hpos : ∀ y ∈ ν.support,
      δ < ⟪(x : EuclideanSpace ℝ (Fin d)), (y : EuclideanSpace ℝ (Fin d))⟫_ℝ) :
    ContDiffAt ℝ 2
      (fun w : EuclideanSpace ℝ (Fin d) ↦
        ∫ y, ⟪w, (y : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ q ∂ν)
      (x : EuclideanSpace ℝ (Fin d)) := by
  let B : Set (EuclideanSpace ℝ (Fin d)) := ball (x : EuclideanSpace ℝ (Fin d)) (δ / 2)
  have hH_cont : ContinuousOn
      (fun w : EuclideanSpace ℝ (Fin d) ↦
        ∫ y, ((q * (q - 1) * ⟪w, (y : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ (q - 2)) •
          innerSL ℝ (y : EuclideanSpace ℝ (Fin d))).smulRight
            (innerSL ℝ (y : EuclideanSpace ℝ (Fin d))) ∂ν) B := by
    refine continuousOn_of_dominated
      (bound := fun _ ↦ |q * (q - 1)| * max ((δ / 2) ^ (q - 2)) ((1 + δ / 2) ^ (q - 2)))
      (fun w _ ↦ aestronglyMeasurable_second_integrand q ν w) ?_ (integrable_const _) ?_
    · intro w hw
      filter_upwards [ν.support_mem_ae] with y hy
      exact norm_second_integrand_le q hδ (hpos y hy) hw
    · filter_upwards [ν.support_mem_ae] with y hy
      have hpow : ContinuousOn
          (fun w : EuclideanSpace ℝ (Fin d) ↦ ⟪w, (y : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ (q - 2)) B :=
        (continuous_id.inner continuous_const).continuousOn.rpow_const fun w hw ↦
          Or.inl ((half_pos hδ).trans (inner_bounds_of_mem_ball (hpos y hy) hw).1).ne'
      let L := (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin d))
        (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)).flip (innerSL ℝ (y : EuclideanSpace ℝ (Fin d)))
      exact L.continuous.comp_continuousOn ((continuousOn_const.mul hpow).smul continuousOn_const)
  have hG_c1 : ContDiffOn ℝ 1
      (fun w : EuclideanSpace ℝ (Fin d) ↦
        ∫ y, (q * ⟪w, (y : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ (q - 1)) •
          innerSL ℝ (y : EuclideanSpace ℝ (Fin d)) ∂ν) B := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by simp,
      contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    refine ⟨fun w hw ↦ (hasFDerivAt_fderiv_ambientRpowIntegral q hδ hpos hw).differentiableAt
      |>.differentiableWithinAt, by simp, ?_⟩
    rw [Nat.cast_zero, contDiffOn_zero]
    exact hH_cont.congr fun w hw ↦ (hasFDerivAt_fderiv_ambientRpowIntegral q hδ hpos hw).fderiv
  have hF_c2 : ContDiffOn ℝ 2
      (fun w : EuclideanSpace ℝ (Fin d) ↦
        ∫ y, ⟪w, (y : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ q ∂ν) B := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num,
      contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    refine ⟨fun w hw ↦ (hasFDerivAt_ambientRpowIntegral q hδ hpos hw).differentiableAt
      |>.differentiableWithinAt, by simp, ?_⟩
    exact hG_c1.congr fun w hw ↦ (hasFDerivAt_ambientRpowIntegral q hδ hpos hw).fderiv
  exact hF_c2.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self (half_pos hδ)))

end AmbientRpowHelpers

/-- Local `C²` regularity of `posHemisphereRpowIntegral q ν` at any point `x ∈ S^{d-1}` whose
inner product with `ν.support` is uniformly bounded below by `δ > 0`. -/
theorem contMDiffAt_posHemisphereRpowIntegral {d : ℕ} (q : ℝ)
    [Fact (finrank ℝ (EuclideanSpace ℝ (Fin d)) = (d - 1) + 1)]
    {ν : Measure (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)} [IsFiniteMeasure ν]
    {x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1} {δ : ℝ} (hδ : 0 < δ)
    (hpos : ∀ y ∈ ν.support,
      δ < ⟪(x : EuclideanSpace ℝ (Fin d)), (y : EuclideanSpace ℝ (Fin d))⟫_ℝ) :
    ContMDiffAt (𝓡 (d - 1)) 𝓘(ℝ) 2 (posHemisphereRpowIntegral q ν) x := by
  have heq : posHemisphereRpowIntegral q ν =
      (fun w : EuclideanSpace ℝ (Fin d) ↦
        ∫ y, ⟪w, (y : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ q ∂ν) ∘ Subtype.val :=
    funext fun w ↦ posHemisphereRpowIntegral_def q ν w
  rw [heq]
  exact (contDiffAt_ambientRpowIntegral q hδ hpos).contMDiffAt.comp x (contMDiff_coe_sphere x)

/-- **Spherical Laplace–Beltrami formula under the positive-hemisphere integral.**
For a finite measure `ν` on `S^{d-1}` (`d ≥ 2`), `q : ℝ`, and `x ∈ S^{d-1}` uniformly separated
from `ν.support^⊥` (`δ < ⟪x, y⟫_ℝ` for all `y ∈ ν.support` with `δ > 0`),
`Δ_{S^{d-1}} (posHemisphereRpowIntegral q ν) x =
  q (q - 1) posHemisphereRpowIntegral (q - 2) ν x -
    q (q + d - 2) posHemisphereRpowIntegral q ν x`. -/
theorem sphereLaplaceBeltrami_posHemisphereRpowIntegral {d : ℕ} (hd : 2 ≤ d) (q : ℝ)
    {ν : Measure (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)} [IsFiniteMeasure ν]
    {x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1} {δ : ℝ} (hδ : 0 < δ)
    (hpos : ∀ y ∈ ν.support,
      δ < ⟪(x : EuclideanSpace ℝ (Fin d)), (y : EuclideanSpace ℝ (Fin d))⟫_ℝ) :
    sphereLaplaceBeltrami d hd (posHemisphereRpowIntegral q ν) x =
      q * (q - 1) * posHemisphereRpowIntegral (q - 2) ν x -
        q * (q + (d : ℝ) - 2) * posHemisphereRpowIntegral q ν x := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin d)) = (d - 1) + 1) :=
    finrank_euclideanSpace_sub_one_add_one hd
  have hxB : (x : EuclideanSpace ℝ (Fin d)) ∈ ball (x : EuclideanSpace ℝ (Fin d)) (δ / 2) :=
    mem_ball_self (half_pos hδ)
  let F : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun w ↦ ∫ y, ⟪w, (y : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ q ∂ν
  have hDF_ev : fderiv ℝ F =ᶠ[𝓝 (x : EuclideanSpace ℝ (Fin d))]
      fun w ↦ ∫ y, (q * ⟪w, (y : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ (q - 1)) •
        innerSL ℝ (y : EuclideanSpace ℝ (Fin d)) ∂ν := by
    filter_upwards [isOpen_ball.mem_nhds hxB] with w hw
    exact (hasFDerivAt_ambientRpowIntegral q hδ hpos hw).fderiv
  have hD2F_x : fderiv ℝ (fderiv ℝ F) (x : EuclideanSpace ℝ (Fin d)) =
      ∫ y, ((q * (q - 1) * ⟪(x : EuclideanSpace ℝ (Fin d)),
          (y : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ (q - 2)) •
        innerSL ℝ (y : EuclideanSpace ℝ (Fin d))).smulRight
          (innerSL ℝ (y : EuclideanSpace ℝ (Fin d))) ∂ν := by
    rw [hDF_ev.fderiv_eq]
    exact (hasFDerivAt_fderiv_ambientRpowIntegral q hδ hpos hxB).fderiv
  have hint1 := integrable_first_integrand q hδ hpos hxB
  have hint2 : Integrable
      (fun y : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        ((q * (q - 1) * ⟪(x : EuclideanSpace ℝ (Fin d)),
            (y : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ (q - 2)) •
          innerSL ℝ (y : EuclideanSpace ℝ (Fin d))).smulRight
            (innerSL ℝ (y : EuclideanSpace ℝ (Fin d)))) ν := by
    refine (integrable_const
      (|q * (q - 1)| * max ((δ / 2) ^ (q - 2)) ((1 + δ / 2) ^ (q - 2)))).mono'
      (aestronglyMeasurable_second_integrand q ν (x : EuclideanSpace ℝ (Fin d))) ?_
    filter_upwards [ν.support_mem_ae] with y hy
    exact norm_second_integrand_le q hδ (hpos y hy) hxB
  have hrad1 : fderiv ℝ F (x : EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) =
      q * posHemisphereRpowIntegral q ν x := by
    rw [(hasFDerivAt_ambientRpowIntegral q hδ hpos hxB).fderiv,
      ContinuousLinearMap.integral_apply hint1, posHemisphereRpowIntegral_def, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ν.support_mem_ae] with y hy
    have hxy := hδ.trans (hpos y hy)
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul,
      real_inner_comm (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d))]
    rw [mul_assoc, ← Real.rpow_add_one hxy.ne', sub_add_cancel]
  have hrad2 : fderiv ℝ (fderiv ℝ F) (x : EuclideanSpace ℝ (Fin d))
      (x : EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) =
      q * (q - 1) * posHemisphereRpowIntegral q ν x := by
    rw [hD2F_x, ContinuousLinearMap.integral_apply hint2,
      ContinuousLinearMap.integral_apply (hint2.apply_continuousLinearMap _),
      posHemisphereRpowIntegral_def, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ν.support_mem_ae] with y hy
    have hxy := hδ.trans (hpos y hy)
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply, innerSL_apply_apply, smul_eq_mul,
      real_inner_comm (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d))]
    rw [show q * (q - 1) * ⟪(x : EuclideanSpace ℝ (Fin d)),
          (y : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ (q - 2) *
          ⟪(x : EuclideanSpace ℝ (Fin d)), (y : EuclideanSpace ℝ (Fin d))⟫_ℝ *
          ⟪(x : EuclideanSpace ℝ (Fin d)), (y : EuclideanSpace ℝ (Fin d))⟫_ℝ =
        q * (q - 1) * (⟪(x : EuclideanSpace ℝ (Fin d)),
          (y : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ (q - 2) *
          ⟪(x : EuclideanSpace ℝ (Fin d)), (y : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ 2) by ring,
      rpow_sub_two_mul_sq hxy]
  have hΔF : Δ F (x : EuclideanSpace ℝ (Fin d)) =
      q * (q - 1) * posHemisphereRpowIntegral (q - 2) ν x := by
    rw [TauCeti.laplacian_eq_traceL, hD2F_x,
      ← (TauCeti.traceL (E := EuclideanSpace ℝ (Fin d)) (F := ℝ)).integral_comp_comm hint2,
      posHemisphereRpowIntegral_def, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ traceL_smulRight_innerSL _ y)
  have hcomp : posHemisphereRpowIntegral q ν = F ∘ Subtype.val :=
    funext fun w ↦ posHemisphereRpowIntegral_def q ν w
  rw [sphereLaplaceBeltrami_def]
  nth_rw 1 [hcomp]
  rw [TauCeti.laplaceBeltrami_comp_coe_sphere (n := d - 1) (F := F) (p := x)
      (contDiffAt_ambientRpowIntegral q hδ hpos),
    hΔF, hrad2, hrad1, Nat.cast_sub (by omega), Nat.cast_one]
  ring

end HemisphereIntegral

/-! ### Section 2: Iterated shifted differential operator `D^{(k)}` and non-constancy theorem -/

section IteratedDiffOp

/-- The `j`-fold iterated shifted spherical operator `S_{j-1} ∘ ⋯ ∘ S_0` on `S^{d-1}`, where
`S_j u = Δ_{S^{d-1}} u + (p - 2j)(p - 2j + d - 2) u`. -/
noncomputable def sphereIterShiftOp (d : ℕ) (hd : 2 ≤ d) (p : ℝ) :
    ℕ → (sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ) →
      (sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ)
  | 0, u => u
  | j + 1, u =>
    fun x ↦ sphereLaplaceBeltrami d hd (sphereIterShiftOp d hd p j u) x +
      (p - 2 * (j : ℝ)) * (p - 2 * (j : ℝ) + (d : ℝ) - 2) *
        sphereIterShiftOp d hd p j u x

@[simp, grind =]
theorem sphereIterShiftOp_zero (d : ℕ) (hd : 2 ≤ d) (p : ℝ)
    (u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ) :
    sphereIterShiftOp d hd p 0 u = u := by rw [sphereIterShiftOp]

@[simp, grind =]
theorem sphereIterShiftOp_succ (d : ℕ) (hd : 2 ≤ d) (p : ℝ) (j : ℕ)
    (u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    sphereIterShiftOp d hd p (j + 1) u x =
      sphereLaplaceBeltrami d hd (sphereIterShiftOp d hd p j u) x +
        (p - 2 * (j : ℝ)) * (p - 2 * (j : ℝ) + (d : ℝ) - 2) *
          sphereIterShiftOp d hd p j u x := by rw [sphereIterShiftOp]

/-- The iterated spherical differential operator `D^{(k)} = Δ_{S^{d-1}} ∘ S_{k-1} ∘ ⋯ ∘ S_0` of
order `2k + 2` on `S^{d-1}` (`d ≥ 2`). -/
noncomputable def sphereIterDiffOp (d : ℕ) (hd : 2 ≤ d) (p : ℝ) (k : ℕ)
    (u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : ℝ :=
  sphereLaplaceBeltrami d hd (sphereIterShiftOp d hd p k u) x

/-- Definitional unfolding of `sphereIterDiffOp`. -/
theorem sphereIterDiffOp_def (d : ℕ) (hd : 2 ≤ d) (p : ℝ) (k : ℕ)
    (u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    sphereIterDiffOp d hd p k u x =
      sphereLaplaceBeltrami d hd (sphereIterShiftOp d hd p k u) x := by rw [sphereIterDiffOp]

/-- If `u` is constant on an open set `U ⊆ S^{d-1}`, then every iterate
`sphereIterShiftOp d hd p j u` is constant on `U`. -/
theorem sphereIterShiftOp_constOn_open {d : ℕ} (hd : 2 ≤ d) (p : ℝ) (j : ℕ)
    {u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ}
    {U : Set (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)} {c : ℝ}
    (hU : IsOpen U) (hc : ∀ x ∈ U, u x = c) :
    ∃ c' : ℝ, ∀ x ∈ U, sphereIterShiftOp d hd p j u x = c' := by
  induction j with
  | zero => exact ⟨c, hc⟩
  | succ j ih =>
    obtain ⟨c', hc'⟩ := ih
    refine ⟨(p - 2 * (j : ℝ)) * (p - 2 * (j : ℝ) + (d : ℝ) - 2) * c', fun x hx ↦ ?_⟩
    rw [sphereIterShiftOp_succ,
      sphereLaplaceBeltrami_eq_zero_of_constOn hd hU hx hc', zero_add, hc' x hx]

/-- Local annihilation of constants by `D^{(k)}`: if `u` is constant on an open set `U ⊆ S^{d-1}`
containing `x`, then `sphereIterDiffOp d hd p k u x = 0`. -/
theorem sphereIterDiffOp_constOn_open {d : ℕ} (hd : 2 ≤ d) (p : ℝ) (k : ℕ)
    {u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ}
    {U : Set (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    {x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1} {c : ℝ}
    (hU : IsOpen U) (hx : x ∈ U) (hc : ∀ w ∈ U, u w = c) :
    sphereIterDiffOp d hd p k u x = 0 := by
  obtain ⟨c', hc'⟩ := sphereIterShiftOp_constOn_open hd p k hU hc
  rw [sphereIterDiffOp_def]; exact sphereLaplaceBeltrami_eq_zero_of_constOn hd hU hx hc'

/-- Action of `sphereIterShiftOp d hd p j` on the positive-hemisphere potential
`posHemisphereRpowIntegral p ν`: on any open set `U` uniformly separated from `ν.support^⊥`,
it lowers the exponent by `2j` and multiplies by the falling factorial
`∏_{m=0}^{2j-1} (p - m)`. -/
theorem sphereIterShiftOp_posHemisphereRpowIntegral {d : ℕ} (hd : 2 ≤ d) (p : ℝ) (j : ℕ)
    {ν : Measure (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)} [IsFiniteMeasure ν]
    {U : Set (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    {x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hU : IsOpen U) (hx : x ∈ U) {δ : ℝ} (hδ : 0 < δ)
    (hpos : ∀ w ∈ U, ∀ y ∈ ν.support,
      δ < ⟪(w : EuclideanSpace ℝ (Fin d)), (y : EuclideanSpace ℝ (Fin d))⟫_ℝ) :
    sphereIterShiftOp d hd p j (posHemisphereRpowIntegral p ν) x =
      (∏ m ∈ Finset.range (2 * j), (p - (m : ℝ))) *
        posHemisphereRpowIntegral (p - 2 * (j : ℝ)) ν x := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin d)) = (d - 1) + 1) :=
    finrank_euclideanSpace_sub_one_add_one hd
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    let C : ℝ := ∏ m ∈ Finset.range (2 * j), (p - (m : ℝ))
    let q : ℝ := p - 2 * (j : ℝ)
    have hev : sphereIterShiftOp d hd p j (posHemisphereRpowIntegral p ν) =ᶠ[𝓝 x]
        fun w ↦ C * posHemisphereRpowIntegral q ν w :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hx) fun w hw ↦ ih hw
    have hI_c2 : ContMDiffAt (𝓡 (d - 1)) 𝓘(ℝ) 2 (posHemisphereRpowIntegral q ν) x :=
      contMDiffAt_posHemisphereRpowIntegral q hδ (hpos x hx)
    have hlap : sphereLaplaceBeltrami d hd
        (sphereIterShiftOp d hd p j (posHemisphereRpowIntegral p ν)) x =
        C * (q * (q - 1) * posHemisphereRpowIntegral (q - 2) ν x -
          q * (q + (d : ℝ) - 2) * posHemisphereRpowIntegral q ν x) := by
      rw [sphereLaplaceBeltrami_congr_of_eventuallyEq hd
          ((contMDiffAt_const.mul hI_c2).congr_of_eventuallyEq hev) hev,
        sphereLaplaceBeltrami_const_mul hd C hI_c2,
        sphereLaplaceBeltrami_posHemisphereRpowIntegral hd q hδ (hpos x hx)]
    rw [sphereIterShiftOp_succ, hlap, ih hx]
    have hprod : ∏ m ∈ Finset.range (2 * (j + 1)), (p - (m : ℝ)) = C * q * (q - 1) := by
      rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega,
        Finset.prod_range_succ, Finset.prod_range_succ]
      push_cast; dsimp only [C, q]; ring
    rw [hprod, show p - 2 * ((j + 1 : ℕ) : ℝ) = q - 2 by push_cast; dsimp only [q]; ring]
    dsimp only [C, q]
    ring

/-- Action of `sphereIterDiffOp d hd p k` on `posHemisphereRpowIntegral p ν`: on any open set `U`
uniformly separated from `ν.support^⊥`, `D^{(k)}` differentiates under the integral sign into the
explicit factorized integral formula. -/
theorem sphereIterDiffOp_posHemisphereRpowIntegral {d : ℕ} (hd : 2 ≤ d) (p : ℝ) (k : ℕ)
    {ν : Measure (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)} [IsFiniteMeasure ν]
    {U : Set (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    {x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hU : IsOpen U) (hx : x ∈ U) {δ : ℝ} (hδ : 0 < δ)
    (hpos : ∀ w ∈ U, ∀ y ∈ ν.support,
      δ < ⟪(w : EuclideanSpace ℝ (Fin d)), (y : EuclideanSpace ℝ (Fin d))⟫_ℝ) :
    sphereIterDiffOp d hd p k (posHemisphereRpowIntegral p ν) x =
      (∏ m ∈ Finset.range (2 * k + 1), (p - (m : ℝ))) *
        ∫ y,
          ⟪(x : EuclideanSpace ℝ (Fin d)), (y : EuclideanSpace ℝ (Fin d))⟫_ℝ ^
            (p - 2 * (k : ℝ) - 2) *
          ((p - 2 * (k : ℝ) - 1) -
            (p - 2 * (k : ℝ) + (d : ℝ) - 2) *
              ⟪(x : EuclideanSpace ℝ (Fin d)), (y : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ 2) ∂ν := by
  let E := EuclideanSpace ℝ (Fin d)
  let q : ℝ := p - 2 * (k : ℝ)
  have hstep : sphereIterDiffOp d hd p k (posHemisphereRpowIntegral p ν) x =
      sphereIterShiftOp d hd p (k + 1) (posHemisphereRpowIntegral p ν) x -
        q * (q + (d : ℝ) - 2) *
          sphereIterShiftOp d hd p k (posHemisphereRpowIntegral p ν) x := by
    rw [sphereIterShiftOp_succ, sphereIterDiffOp_def]; ring
  have hk0 := sphereIterShiftOp_posHemisphereRpowIntegral hd p k hU hx hδ hpos
  have hk1 := sphereIterShiftOp_posHemisphereRpowIntegral hd p (k + 1) hU hx hδ hpos
  have hprod : ∏ m ∈ Finset.range (2 * (k + 1)), (p - (m : ℝ)) =
      (∏ m ∈ Finset.range (2 * k + 1), (p - (m : ℝ))) * (q - 1) := by
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Finset.prod_range_succ]
    push_cast; dsimp only [q]; ring
  have hprod1 : ∏ m ∈ Finset.range (2 * k + 1), (p - (m : ℝ)) =
      (∏ m ∈ Finset.range (2 * k), (p - (m : ℝ))) * q := by
    rw [Finset.prod_range_succ]; push_cast; rfl
  have hexp : p - 2 * ((k + 1 : ℕ) : ℝ) = q - 2 := by push_cast; dsimp only [q]; ring
  have hxB : (x : E) ∈ ball (x : E) (δ / 2) := mem_ball_self (half_pos hδ)
  have hint_q := integrable_inner_rpow_of_mem_ball q hδ (hpos x hx) hxB
  have hint_q2 := integrable_inner_rpow_of_mem_ball (q - 2) hδ (hpos x hx) hxB
  have hcomb : (q - 1) * posHemisphereRpowIntegral (q - 2) ν x -
      (q + (d : ℝ) - 2) * posHemisphereRpowIntegral q ν x =
      ∫ y, ⟪(x : E), (y : E)⟫_ℝ ^ (q - 2) *
        ((q - 1) - (q + (d : ℝ) - 2) * ⟪(x : E), (y : E)⟫_ℝ ^ 2) ∂ν := by
    rw [posHemisphereRpowIntegral_def, posHemisphereRpowIntegral_def,
      ← integral_const_mul, ← integral_const_mul,
      ← integral_sub (hint_q2.const_mul (q - 1)) (hint_q.const_mul (q + (d : ℝ) - 2))]
    refine integral_congr_ae ?_
    filter_upwards [ν.support_mem_ae] with y hy
    rw [← rpow_sub_two_mul_sq (q := q) (hδ.trans (hpos x hx y hy))]
    ring
  rw [hstep, hk1, hk0, hprod, hexp, ← hcomb, hprod1]
  ring

private lemma integrable_iterDiffOp_integrand {d : ℕ} (q : ℝ)
    {ν : Measure (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)} [IsFiniteMeasure ν]
    {z : sphere (0 : EuclideanSpace ℝ (Fin d)) 1} {δ : ℝ} (hδ : 0 < δ)
    (hpos : ∀ y ∈ ν.support,
      δ < ⟪(z : EuclideanSpace ℝ (Fin d)), (y : EuclideanSpace ℝ (Fin d))⟫_ℝ) :
    Integrable (fun y : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      ⟪(z : EuclideanSpace ℝ (Fin d)), (y : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ (q - 2) *
        ((q - 1) - (q + (d : ℝ) - 2) *
          ⟪(z : EuclideanSpace ℝ (Fin d)), (y : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ 2)) ν := by
  have hzB : (z : EuclideanSpace ℝ (Fin d)) ∈ ball (z : EuclideanSpace ℝ (Fin d)) (δ / 2) :=
    mem_ball_self (half_pos hδ)
  have hint_q := integrable_inner_rpow_of_mem_ball q hδ hpos hzB
  have hint_q2 := integrable_inner_rpow_of_mem_ball (q - 2) hδ hpos hzB
  refine ((hint_q2.const_mul (q - 1)).sub (hint_q.const_mul (q + (d : ℝ) - 2))).congr ?_
  filter_upwards [ν.support_mem_ae] with y hy
  dsimp only [Pi.sub_apply]
  rw [← rpow_sub_two_mul_sq (q := q) (hδ.trans (hpos y hy))]
  ring

/-- **Non-constancy of positive-hemisphere `p`-power potentials for non-even `p > 0`.**
For `d ≥ 2`, `p > 0` not an even integer, a probability measure `ν` on `S^{d-1}`, and an open set
`U ⊆ S^{d-1}` containing `z` such that `⟪x, y⟫_ℝ > δ > 0` for all `x ∈ U` and `y ∈ ν.support`,
the potential `x ↦ ∫ y, ⟪x, y⟫_ℝ ^ p ∂ν` cannot be constant on `U`. -/
theorem not_constOn_posHemisphere_rpow_integral {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp : 0 < p)
    (hp_not_even : ∀ m : ℕ, p ≠ 2 * (m : ℝ))
    {ν : Measure (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)} [IsProbabilityMeasure ν]
    {U : Set (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    {z : sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hU_open : IsOpen U) (hz : z ∈ U) {δ : ℝ} (hδ : 0 < δ)
    (hpos : ∀ x ∈ U, ∀ y ∈ ν.support,
      δ < ⟪(x : EuclideanSpace ℝ (Fin d)), (y : EuclideanSpace ℝ (Fin d))⟫_ℝ) :
    ¬ ∃ c : ℝ, ∀ x ∈ U,
      ∫ y, ⟪(x : EuclideanSpace ℝ (Fin d)), (y : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ p ∂ν = c := by
  rintro ⟨c, hc⟩
  let E := EuclideanSpace ℝ (Fin d)
  let k : ℕ := Nat.ceil ((p - 1) / 2)
  have hk_upper : p ≤ 2 * (k : ℝ) + 1 := by linarith [Nat.le_ceil ((p - 1) / 2)]
  have hk_lower : 2 * (k : ℝ) - 1 < p := by
    by_cases hk0 : k = 0
    · simp only [hk0, Nat.cast_zero, mul_zero, zero_sub]; linarith
    · have hlt : ((k - 1 : ℕ) : ℝ) < (p - 1) / 2 := by
        by_contra hge; push Not at hge; have := Nat.ceil_le.mpr hge; omega
      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hk0), Nat.cast_one] at hlt; linarith
  have hzero : sphereIterDiffOp d hd p k (posHemisphereRpowIntegral p ν) z = 0 :=
    sphereIterDiffOp_constOn_open hd p k hU_open hz fun w hw ↦
      (posHemisphereRpowIntegral_def p ν w).trans (hc w hw)
  have hformula := sphereIterDiffOp_posHemisphereRpowIntegral hd p k hU_open hz hδ hpos
  let q : ℝ := p - 2 * (k : ℝ)
  have hint := integrable_iterDiffOp_integrand (d := d) q hδ (hpos z hz)
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hinner_bounds : ∀ y ∈ ν.support,
      δ < ⟪(z : E), (y : E)⟫_ℝ ∧ ⟪(z : E), (y : E)⟫_ℝ ≤ 1 ∧
        1 ≤ ⟪(z : E), (y : E)⟫_ℝ ^ (q - 2) := fun y hy ↦ by
    have ht_gt := hpos z hz y hy
    have ht_le : ⟪(z : E), (y : E)⟫_ℝ ≤ 1 := by
      simpa [norm_eq_of_mem_sphere z, norm_eq_of_mem_sphere y] using
        real_inner_le_norm (z : E) (y : E)
    exact ⟨ht_gt, ht_le, Real.one_le_rpow_of_pos_of_le_one_of_nonpos (hδ.trans ht_gt) ht_le
      (by dsimp only [q]; linarith)⟩
  rcases lt_or_gt_of_ne (hp_not_even k) with hlt | hgt
  · -- Case 2k - 1 < p < 2k: prefactor is strictly negative and integral is ≤ -1 < 0.
    have hpref_neg : ∏ m ∈ Finset.range (2 * k + 1), (p - (m : ℝ)) < 0 := by
      rw [Finset.prod_range_succ]
      refine mul_neg_of_pos_of_neg (Finset.prod_pos fun m hm ↦ ?_) (by push_cast; linarith)
      have : (m : ℝ) + 1 ≤ 2 * (k : ℝ) := by exact_mod_cast (Finset.mem_range.mp hm : m < 2 * k)
      linarith
    have hint_le : ∫ y, ⟪(z : E), (y : E)⟫_ℝ ^ (q - 2) *
        ((q - 1) - (q + (d : ℝ) - 2) * ⟪(z : E), (y : E)⟫_ℝ ^ 2) ∂ν ≤ -1 := by
      rw [← show ∫ _ : sphere (0 : E) 1, (-1 : ℝ) ∂ν = -1 by simp [integral_const]]
      refine integral_mono_ae hint (integrable_const _) ?_
      filter_upwards [ν.support_mem_ae] with y hy
      obtain ⟨ht_gt, ht_le, hrpow_ge⟩ := hinner_bounds y hy
      have hu_le : ⟪(z : E), (y : E)⟫_ℝ ^ 2 ≤ 1 := by nlinarith [hδ.trans ht_gt]
      have hfac_le : (q - 1) - (q + (d : ℝ) - 2) * ⟪(z : E), (y : E)⟫_ℝ ^ 2 ≤ -1 := by
        rw [show (q - 1) - (q + (d : ℝ) - 2) * ⟪(z : E), (y : E)⟫_ℝ ^ 2 =
            (1 - ⟪(z : E), (y : E)⟫_ℝ ^ 2) * (q - 1) +
              ⟪(z : E), (y : E)⟫_ℝ ^ 2 * (1 - (d : ℝ)) by ring]
        have h1 : (1 - ⟪(z : E), (y : E)⟫_ℝ ^ 2) * (q - 1) ≤
            (1 - ⟪(z : E), (y : E)⟫_ℝ ^ 2) * (-1) := by gcongr; dsimp only [q]; linarith
        have h2 : ⟪(z : E), (y : E)⟫_ℝ ^ 2 * (1 - (d : ℝ)) ≤
            ⟪(z : E), (y : E)⟫_ℝ ^ 2 * (-1) := by gcongr; linarith
        linarith
      nlinarith
    have hpos_op : 0 < sphereIterDiffOp d hd p k (posHemisphereRpowIntegral p ν) z := by
      rw [hformula]; exact mul_pos_of_neg_of_neg hpref_neg (by linarith)
    linarith
  · -- Case 2k < p ≤ 2k + 1: prefactor is strictly positive and integral is strictly negative.
    have hpref_pos : 0 < ∏ m ∈ Finset.range (2 * k + 1), (p - (m : ℝ)) :=
      Finset.prod_pos fun m hm ↦ by
        have : (m : ℝ) ≤ 2 * (k : ℝ) := by
          exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        linarith
    have hcoeff_pos : 0 < q + (d : ℝ) - 2 := by dsimp only [q]; linarith
    have hbound_pos : 0 < (q + (d : ℝ) - 2) * δ ^ 2 := by positivity
    have hint_le : ∫ y, ⟪(z : E), (y : E)⟫_ℝ ^ (q - 2) *
        ((q - 1) - (q + (d : ℝ) - 2) * ⟪(z : E), (y : E)⟫_ℝ ^ 2) ∂ν ≤
        -((q + (d : ℝ) - 2) * δ ^ 2) := by
      rw [← show ∫ _ : sphere (0 : E) 1, (-((q + (d : ℝ) - 2) * δ ^ 2)) ∂ν =
        -((q + (d : ℝ) - 2) * δ ^ 2) by simp [integral_const]]
      refine integral_mono_ae hint (integrable_const _) ?_
      filter_upwards [ν.support_mem_ae] with y hy
      obtain ⟨ht_gt, -, hrpow_ge⟩ := hinner_bounds y hy
      have hsq_ge : δ ^ 2 ≤ ⟪(z : E), (y : E)⟫_ℝ ^ 2 := by nlinarith
      have hfac_le : (q - 1) - (q + (d : ℝ) - 2) * ⟪(z : E), (y : E)⟫_ℝ ^ 2 ≤
          -((q + (d : ℝ) - 2) * δ ^ 2) := by nlinarith [show q - 1 ≤ 0 by dsimp only [q]; linarith]
      nlinarith
    have hneg_op : sphereIterDiffOp d hd p k (posHemisphereRpowIntegral p ν) z < 0 := by
      rw [hformula]; exact mul_neg_of_pos_of_neg hpref_pos (hint_le.trans_lt (by linarith))
    linarith

/-- Intended-domain witness on `S² ⊂ ℝ³` with `p = 3 / 2` and a Dirac probability measure at the
first standard basis vector: the potential `x ↦ ∫ y, ⟪x, y⟫_ℝ ^ (3 / 2) ∂(Measure.dirac e₀)` is not
constant on the open spherical cap `{x ∈ S² | 1 / 2 < ⟪x, e₀⟫_ℝ}`. -/
theorem not_constOn_posHemisphere_rpow_integral_dim_three_three_halves :
    let e₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      ⟨EuclideanSpace.single (0 : Fin 3) 1, by simp⟩
    let U : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      {x | (1 / 2 : ℝ) < ⟪(x : EuclideanSpace ℝ (Fin 3)), (e₀ : EuclideanSpace ℝ (Fin 3))⟫_ℝ}
    ¬ ∃ c : ℝ, ∀ x ∈ U,
      ∫ y, ⟪(x : EuclideanSpace ℝ (Fin 3)), (y : EuclideanSpace ℝ (Fin 3))⟫_ℝ ^ (3 / 2 : ℝ)
        ∂(Measure.dirac e₀) = c := by
  intro e₀ U
  refine not_constOn_posHemisphere_rpow_integral (z := e₀) (Nat.le_succ 2) (by norm_num) ?_
    (isOpen_lt continuous_const (continuous_subtype_val.inner continuous_const)) ?_
    (by norm_num : (0 : ℝ) < 1 / 2) ?_
  · intro m hm
    have hmul : (3 : ℝ) = ((4 * m : ℕ) : ℝ) := by push_cast; linarith
    have hnat : 3 = 4 * m := by exact_mod_cast hmul
    omega
  · change (1 / 2 : ℝ) < ⟪(e₀ : EuclideanSpace ℝ (Fin 3)), (e₀ : EuclideanSpace ℝ (Fin 3))⟫_ℝ
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere e₀]; norm_num
  · intro x hx y hy
    have hye : y = e₀ := by
      by_contra hne
      have hpos := (Measure.mem_support_iff_forall y).mp hy {e₀}ᶜ
        (isClosed_singleton.isOpen_compl.mem_nhds hne)
      simp at hpos
    rw [hye]; exact hx

/-- **Counterexample to the falling-factorial shift operator**: on `S² ⊂ ℝ³` (`d = 3`) with
`k = 2` and `p = 5 ∈ (2k - 1, 2k + 1] \ 2ℕ`, evaluating both (i)
`Δ ∘ (Δ + p(p - 1)(p - 2)(p + d - 3)) ∘ (Δ + p(p + d - 1))` and (ii)
`Δ ∘ (Δ + p(p - 1)(p - 2)(p + d - 4)) ∘ (Δ + p(p + d - 2))` on `w ↦ ⟪w, e₀⟫_ℝ ^ 5` at `x = e₀`
yields `-48900` and `-27600` respectively, disagreeing with both `-360` and the exact value `-240`
of the iterated shifted operator. -/
theorem printed_eq421_ne_eq422_dim_three_five :
    let e₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      ⟨EuclideanSpace.single (0 : Fin 3) 1, by simp⟩
    let Δs := sphereLaplaceBeltrami 3 (Nat.le_succ 2)
    let shift (c : ℝ) (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ) := fun w ↦ Δs u w + c * u w
    let u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ :=
      fun w ↦ ⟪(w : EuclideanSpace ℝ (Fin 3)), (e₀ : EuclideanSpace ℝ (Fin 3))⟫_ℝ ^ (5 : ℝ)
    let Dprinted := Δs (shift (5 * 4 * 3 * (5 + 3 - 3)) (shift (5 * (5 + 3 - 1)) u)) e₀
    let Dadj := Δs (shift (5 * 4 * 3 * (5 + 3 - 4)) (shift (5 * (5 + 3 - 2)) u)) e₀
    Dprinted = -48900 ∧ Dadj = -27600 ∧ Dprinted ≠ -360 ∧ Dprinted ≠ -240 ∧ Dadj ≠ -240 := by
  intro e₀ Δs shift u Dprinted Dadj
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = (3 - 1) + 1) :=
    finrank_euclideanSpace_sub_one_add_one (Nat.le_succ 2)
  let h (m : ℕ) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ :=
    fun w ↦ ⟪(w : EuclideanSpace ℝ (Fin 3)), (e₀ : EuclideanSpace ℝ (Fin 3))⟫_ℝ ^ m
  have hsmooth : ∀ m : ℕ, ContMDiff (𝓡 2) 𝓘(ℝ) 2 (h m) := fun m ↦
    ((contDiff_id.inner ℝ contDiff_const).pow m).contMDiff.comp contMDiff_coe_sphere
  have hpos_open : IsOpen
      {w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
        0 < ⟪(w : EuclideanSpace ℝ (Fin 3)), (e₀ : EuclideanSpace ℝ (Fin 3))⟫_ℝ} :=
    isOpen_lt continuous_const (continuous_subtype_val.inner continuous_const)
  have he0_inner : ⟪(e₀ : EuclideanSpace ℝ (Fin 3)), (e₀ : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere e₀, one_pow]
  have he0_mem : 0 < ⟪(e₀ : EuclideanSpace ℝ (Fin 3)), (e₀ : EuclideanSpace ℝ (Fin 3))⟫_ℝ := by
    rw [he0_inner]; exact zero_lt_one
  have hΔh : ∀ (m : ℕ) (w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      0 < ⟪(w : EuclideanSpace ℝ (Fin 3)), (e₀ : EuclideanSpace ℝ (Fin 3))⟫_ℝ →
      Δs (h m) w =
        if m = 1 then -2 * h 1 w
        else if m = 3 then 6 * h 1 w - 12 * h 3 w
        else if m = 5 then 20 * h 3 w - 30 * h 5 w else Δs (h m) w := by
    intro m w hw
    have hpow : ∀ k : ℕ,
        (fun z : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
          ⟪(z : EuclideanSpace ℝ (Fin 3)), (e₀ : EuclideanSpace ℝ (Fin 3))⟫_ℝ ^ (k : ℝ)) =ᶠ[𝓝 w]
          h k := by
      intro k
      filter_upwards [hpos_open.mem_nhds hw] with z _
      exact Real.rpow_natCast _ k
    have hstep (k : ℕ) : Δs (h k) w =
        (k : ℝ) * ((k : ℝ) - 1) *
          ⟪(w : EuclideanSpace ℝ (Fin 3)), (e₀ : EuclideanSpace ℝ (Fin 3))⟫_ℝ ^ ((k : ℝ) - 2) -
        (k : ℝ) * ((k : ℝ) + 1) * h k w := by
      have hloc := sphereLaplaceBeltrami_congr_of_eventuallyEq (Nat.le_succ 2)
        ((hsmooth k).contMDiffAt.congr_of_eventuallyEq (hpow k)) (hpow k)
      dsimp only [Δs]
      rw [← hloc, sphereLaplaceBeltrami_inner_rpow (Nat.le_succ 2) (k : ℝ) hw,
        Real.rpow_natCast]
      dsimp only [h]; push_cast; ring
    by_cases h1 : m = 1
    · subst h1; simp only [ite_true]; rw [hstep 1]; ring
    · simp only [h1, ite_false]
      by_cases h3 : m = 3
      · subst h3; simp only [ite_true]; rw [hstep 3]
        have hr : ⟪(w : EuclideanSpace ℝ (Fin 3)), (e₀ : EuclideanSpace ℝ (Fin 3))⟫_ℝ ^
            ((3 : ℝ) - 2) = h 1 w := by norm_num [h]
        push_cast; rw [hr]; ring
      · simp only [h3, ite_false]
        by_cases h5 : m = 5
        · subst h5; simp only [ite_true]; rw [hstep 5]
          have hr : ⟪(w : EuclideanSpace ℝ (Fin 3)), (e₀ : EuclideanSpace ℝ (Fin 3))⟫_ℝ ^
              ((5 : ℝ) - 2) = h 3 w := by
            rw [show ((5 : ℝ) - 2) = (3 : ℕ) by norm_num, Real.rpow_natCast]
          push_cast; rw [hr]; ring
        · simp only [h5, ite_false]
  have hlin : ∀ (a b c : ℝ) (w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      0 < ⟪(w : EuclideanSpace ℝ (Fin 3)), (e₀ : EuclideanSpace ℝ (Fin 3))⟫_ℝ →
      Δs (fun z ↦ a * h 1 z + b * h 3 z + c * h 5 z) w =
        (6 * b - 2 * a) * h 1 w + (20 * c - 12 * b) * h 3 w + (-30 * c) * h 5 w := by
    intro a b c w hw
    have hsm : ∀ (r : ℝ) (m : ℕ), ContMDiff (𝓡 2) 𝓘(ℝ) 2 (fun z ↦ r * h m z) := fun r m ↦
      contMDiff_const.mul (hsmooth m)
    have hadd1 : Δs (fun z ↦ (a * h 1 z + b * h 3 z) + c * h 5 z) w =
        Δs (fun z ↦ a * h 1 z + b * h 3 z) w + Δs (fun z ↦ c * h 5 z) w := by
      simp only [Δs, sphereLaplaceBeltrami_def]
      exact TauCeti.Manifold.laplaceBeltrami_add (𝓡 2) ((hsm a 1).add (hsm b 3)) (hsm c 5) w
    have hadd2 : Δs (fun z ↦ a * h 1 z + b * h 3 z) w =
        Δs (fun z ↦ a * h 1 z) w + Δs (fun z ↦ b * h 3 z) w := by
      simp only [Δs, sphereLaplaceBeltrami_def]
      exact TauCeti.Manifold.laplaceBeltrami_add (𝓡 2) (hsm a 1) (hsm b 3) w
    have hc1 := sphereLaplaceBeltrami_const_mul (Nat.le_succ 2) a ((hsmooth 1).contMDiffAt (x := w))
    have hc3 := sphereLaplaceBeltrami_const_mul (Nat.le_succ 2) b ((hsmooth 3).contMDiffAt (x := w))
    have hc5 := sphereLaplaceBeltrami_const_mul (Nat.le_succ 2) c ((hsmooth 5).contMDiffAt (x := w))
    have hd1 := hΔh 1 w hw; simp only [ite_true] at hd1
    have hd3 := hΔh 3 w hw; simp only [show (3 : ℕ) ≠ 1 by decide, ite_false, ite_true] at hd3
    have hd5 := hΔh 5 w hw
    simp only [show (5 : ℕ) ≠ 1 by decide, show (5 : ℕ) ≠ 3 by decide, ite_false, ite_true] at hd5
    rw [hadd1, hadd2]
    dsimp only [Δs] at hd1 hd3 hd5 ⊢
    rw [hc1, hc3, hc5, hd1, hd3, hd5]
    ring
  have hshift : ∀ (K a b c : ℝ) {v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ},
      (∀ w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        0 < ⟪(w : EuclideanSpace ℝ (Fin 3)), (e₀ : EuclideanSpace ℝ (Fin 3))⟫_ℝ →
        v w = a * h 1 w + b * h 3 w + c * h 5 w) →
      ∀ w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        0 < ⟪(w : EuclideanSpace ℝ (Fin 3)), (e₀ : EuclideanSpace ℝ (Fin 3))⟫_ℝ →
        shift K v w =
          (6 * b + (K - 2) * a) * h 1 w + (20 * c + (K - 12) * b) * h 3 w +
            ((K - 30) * c) * h 5 w := by
    intro K a b c v hv w hw
    have hev : v =ᶠ[𝓝 w] fun z ↦ a * h 1 z + b * h 3 z + c * h 5 z := by
      filter_upwards [hpos_open.mem_nhds hw] with z hz using hv z hz
    have hsm : ContMDiff (𝓡 2) 𝓘(ℝ) 2 (fun z ↦ a * h 1 z + b * h 3 z + c * h 5 z) :=
      ((contMDiff_const.mul (hsmooth 1)).add (contMDiff_const.mul (hsmooth 3))).add
        (contMDiff_const.mul (hsmooth 5))
    have hloc := sphereLaplaceBeltrami_congr_of_eventuallyEq (Nat.le_succ 2)
      (hsm.contMDiffAt.congr_of_eventuallyEq hev) hev
    change sphereLaplaceBeltrami 3 (Nat.le_succ 2) v w + K * v w = _
    rw [hloc]
    change Δs (fun z ↦ a * h 1 z + b * h 3 z + c * h 5 z) w + K * v w = _
    rw [hlin a b c w hw, hv w hw]
    ring
  have hu_eq : ∀ w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      0 < ⟪(w : EuclideanSpace ℝ (Fin 3)), (e₀ : EuclideanSpace ℝ (Fin 3))⟫_ℝ →
      u w = 0 * h 1 w + 0 * h 3 w + 1 * h 5 w := fun w _ ↦ by
    simp only [u, h, zero_mul, zero_add, one_mul]
    exact_mod_cast Real.rpow_natCast
      ⟪(w : EuclideanSpace ℝ (Fin 3)), (e₀ : EuclideanSpace ℝ (Fin 3))⟫_ℝ 5
  have hD_eval : ∀ (K₁ K₂ : ℝ),
      Δs (shift K₂ (shift K₁ u)) e₀ =
        (6 * (20 * (K₁ - 30) + (K₂ - 12) * 20) - 2 * 120) +
        (20 * ((K₂ - 30) * (K₁ - 30)) - 12 * (20 * (K₁ - 30) + (K₂ - 12) * 20)) +
        (-30 * ((K₂ - 30) * (K₁ - 30))) := by
    intro K₁ K₂
    have hs1 := hshift K₁ 0 0 1 hu_eq
    have hs2 := hshift K₂ (6 * 0 + (K₁ - 2) * 0) (20 * 1 + (K₁ - 12) * 0) ((K₁ - 30) * 1) hs1
    have hev : shift K₂ (shift K₁ u) =ᶠ[𝓝 e₀] fun z ↦
        (6 * (20 * 1 + (K₁ - 12) * 0) + (K₂ - 2) * (6 * 0 + (K₁ - 2) * 0)) * h 1 z +
        (20 * ((K₁ - 30) * 1) + (K₂ - 12) * (20 * 1 + (K₁ - 12) * 0)) * h 3 z +
        ((K₂ - 30) * ((K₁ - 30) * 1)) * h 5 z := by
      filter_upwards [hpos_open.mem_nhds he0_mem] with z hz using hs2 z hz
    have hsm : ContMDiff (𝓡 2) 𝓘(ℝ) 2 (fun z ↦
        (6 * (20 * 1 + (K₁ - 12) * 0) + (K₂ - 2) * (6 * 0 + (K₁ - 2) * 0)) * h 1 z +
        (20 * ((K₁ - 30) * 1) + (K₂ - 12) * (20 * 1 + (K₁ - 12) * 0)) * h 3 z +
        ((K₂ - 30) * ((K₁ - 30) * 1)) * h 5 z) :=
      ((contMDiff_const.mul (hsmooth 1)).add (contMDiff_const.mul (hsmooth 3))).add
        (contMDiff_const.mul (hsmooth 5))
    have hloc := sphereLaplaceBeltrami_congr_of_eventuallyEq (Nat.le_succ 2)
      (hsm.contMDiffAt.congr_of_eventuallyEq hev) hev
    dsimp only [Δs]
    rw [hloc]
    change Δs _ e₀ = _
    rw [hlin _ _ _ e₀ he0_mem]
    have hh1 : h 1 e₀ = 1 := by simp [h]
    have hh3 : h 3 e₀ = 1 := by simp [h]
    have hh5 : h 5 e₀ = 1 := by simp [h]
    rw [hh1, hh3, hh5]; ring
  have hDp : Dprinted = -48900 := by
    change Δs (shift (5 * 4 * 3 * (5 + 3 - 3)) (shift (5 * (5 + 3 - 1)) u)) e₀ = -48900
    rw [hD_eval]; norm_num
  have hDa : Dadj = -27600 := by
    change Δs (shift (5 * 4 * 3 * (5 + 3 - 4)) (shift (5 * (5 + 3 - 2)) u)) e₀ = -27600
    rw [hD_eval]; norm_num
  exact ⟨hDp, hDa, by rw [hDp]; norm_num, by rw [hDp]; norm_num, by rw [hDa]; norm_num⟩

end IteratedDiffOp

end Papers.arxiv_1908_10354

end

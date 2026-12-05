module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Madhuri Patil, Sachin Bhalekar, "Analysis of solution trajectories of linear fractional order
systems", arXiv:1904.08715v1, https://arxiv.org/abs/1904.08715v1 (Pramana 94.1 (2020): 1-14,
DOI: 10.1007/s12043-020-01951-8). Original paper copyright (c) 2019 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_1904_08715.MittagLefflerMatrix
public import Papers.arxiv_1904_08715.Preliminaries

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Frenet Apparatus for Complex-Conjugate Fractional Trajectories

Formalizes Section 5, Case `(4)` (`lines 761–805`) of Madhuri Patil and Sachin Bhalekar,
*Analysis of solution trajectories of linear fractional order systems* (`arXiv:1904.08715`,
`1.tex`), establishing the closed-form solutions, Mittag-Leffler
derivative series, speed, curvature, unit tangent, and unit normal for
${}_0^C\mathrm{D}_t^\alpha X(t) = A X(t)$ ($0 < \alpha < 1$) with
$A = \begin{bmatrix} a & b \\ -b & a \end{bmatrix}$ and for $Y(t)$ with $Y(0) = X(t_1)$.

## Main declarations

- **Trajectories** (`EuclideanGeometry`): `frenetComplexTraj`, `frenetComplexTraj_def`,
  `frenetComplexTraj_zero`, `frenetComplexTraj_eq`, `caputoDeriv_frenetComplexTraj`,
  `contDiffAt_frenetComplexTraj`, `frenetComplexRestartTraj`, `frenetComplexRestartTraj_def`,
  `frenetComplexRestartTraj_zero`, `frenetComplexRestartTraj_eq`,
  `frenetComplexRestartTraj_eq_mulVec`, `caputoDeriv_frenetComplexRestartTraj`,
  `contDiffAt_frenetComplexRestartTraj`.
- **Auxiliary series** (`EuclideanGeometry`): `frenetComplexCSeries`, `frenetComplexCSeries_def`,
  `summable_frenetComplexCSeries`, `hasSum_frenetComplexCSeries`, `frenetComplexSSeries`,
  `frenetComplexSSeries_def`, `summable_frenetComplexSSeries`, `hasSum_frenetComplexSSeries`,
  `frenetComplexC2Series`, `frenetComplexC2Series_def`, `summable_frenetComplexC2Series`,
  `hasSum_frenetComplexC2Series`, `frenetComplexS2Series`, `frenetComplexS2Series_def`,
  `summable_frenetComplexS2Series`, `hasSum_frenetComplexS2Series`, `frenetComplexU3`,
  `frenetComplexU3_def`, `hasDerivAt_re_mittagLefflerOne_rpow`,
  `hasDerivAt_im_mittagLefflerOne_rpow`, `hasDerivAt_frenetComplexCSeries`,
  `hasDerivAt_frenetComplexSSeries`.
- **Frenet apparatus and erratum** (`EuclideanGeometry`): `curveSpeed_frenetComplexTraj`,
  `planarCurvature_frenetComplexTraj`, `planarUnitTangent_frenetComplexTraj`,
  `planarUnitNormal_frenetComplexTraj`, `curveSpeed_frenetComplexRestartTraj`,
  `curveSpeed_frenetComplexRestartTraj_expanded`, `planarCurvature_frenetComplexRestartTraj_eq_mul`,
  `planarUnitTangent_frenetComplexRestartTraj_eq`,
  `planarUnitTangent_frenetComplexRestartTraj_eq_div_norm`,
  `planarUnitNormal_frenetComplexRestartTraj_eq`,
  `planarUnitNormal_frenetComplexRestartTraj_eq_div_norm`,
  `frenetComplex_paper_normal_re_typo_counterexample`.

## Source correspondence

- `1.tex`, Section 5, Case `(4)`:
  - Trajectory $X(t)$ (`lines 761–768`): `frenetComplexTraj`, `frenetComplexTraj_eq`,
    `caputoDeriv_frenetComplexTraj`, `contDiffAt_frenetComplexTraj`.
  - Series $c_\alpha$, $s_\alpha$, second-derivative series, and $u_3$ (`lines 769–772`):
    `frenetComplexCSeries`, `frenetComplexSSeries`, `frenetComplexC2Series`,
    `frenetComplexS2Series`, `frenetComplexU3`, `hasDerivAt_re_mittagLefflerOne_rpow`,
    `hasDerivAt_im_mittagLefflerOne_rpow`, `hasDerivAt_frenetComplexCSeries`,
    `hasDerivAt_frenetComplexSSeries`.
  - Frenet apparatus of $X(t)$ (`lines 774–784`): `curveSpeed_frenetComplexTraj`,
    `planarCurvature_frenetComplexTraj`, `planarUnitTangent_frenetComplexTraj`,
    `planarUnitNormal_frenetComplexTraj`.
  - Restarted trajectory $Y(t)$ and its Frenet apparatus (`lines 785–805`):
    `frenetComplexRestartTraj`, `frenetComplexRestartTraj_eq`, `frenetComplexRestartTraj_eq_mulVec`,
    `curveSpeed_frenetComplexRestartTraj_expanded`, `curveSpeed_frenetComplexRestartTraj`,
    `planarCurvature_frenetComplexRestartTraj_eq_mul`,
    `planarUnitTangent_frenetComplexRestartTraj_eq`,
    `planarUnitNormal_frenetComplexRestartTraj_eq`,
    `frenetComplex_paper_normal_re_typo_counterexample`.

## Formalization notes

- In `1.tex`, Section 5, Case `(4)` (`line 803`), the unit normal
  formula for the restarted trajectory is printed as
  `N₂ = (Re[E_α((a+ib)t₁^α)] ν₁(t) / ν₂(t)) N₁ + (Re[E_α((a+ib)t₁^α)] ν₁(t) / ν₂(t)) T₁`,
  repeating `Re[E_α((a+ib)t₁^α)]` on the `T₁` term instead of `Im[E_α((a+ib)t₁^α)]`. Applying
  `rot90` (`rot90 T₁ = N₁`, `rot90 N₁ = -T₁`) to `T₂ = (Re[w₁] ν₁ / ν₂) T₁ - (Im[w₁] ν₁ / ν₂) N₁`
  (`line 800`, which is exact) yields the corrected formula
  `N₂ = (Re[E_α((a+ib)t₁^α)] ν₁(t) / ν₂(t)) N₁ + (Im[E_α((a+ib)t₁^α)] ν₁(t) / ν₂(t)) T₁`
  (`planarUnitNormal_frenetComplexRestartTraj_eq`).
  `frenetComplex_paper_normal_re_typo_counterexample` refutes the printed
  expression for every $0 < \alpha < 1$ on $a = b = c_1 = c_2 = 1$.
-/

@[expose] public section

open Filter Set
open scoped ContDiff InnerProductSpace Matrix Real Topology

namespace Papers.arxiv_1904_08715

open EuclideanGeometry

section Helpers

private lemma toLp_rotScaleMat2_mulVec_pair (u v x₀ x₁ : ℝ) :
    WithLp.toLp 2 ((rotScaleMat2 u v).mulVec ![x₀, x₁]) =
      WithLp.toLp 2 ![x₀ * u + x₁ * v, -x₀ * v + x₁ * u] := by
  ext i; fin_cases i <;> (simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring)

private lemma toLp_rotScaleMat2_mulVec_eq_smul_sub_rot90 (u v : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    WithLp.toLp 2 ((rotScaleMat2 u v).mulVec (WithLp.ofLp p)) = u • p - v • rot90 p := by
  ext i; fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

private lemma norm_toLp_rotScaleMat2_complex_mulVec (w : ℂ) (x : Fin 2 → ℝ) :
    ‖WithLp.toLp 2 ((rotScaleMat2 w.re w.im).mulVec x)‖ = ‖w‖ * ‖WithLp.toLp 2 x‖ := by
  have hsq : ‖WithLp.toLp 2 ((rotScaleMat2 w.re w.im).mulVec x)‖ ^ 2 =
      (‖w‖ * ‖WithLp.toLp 2 x‖) ^ 2 := by
    rw [mul_pow, Complex.sq_norm, Complex.normSq_apply,
      ← real_inner_self_eq_norm_sq (WithLp.toLp 2 ((rotScaleMat2 w.re w.im).mulVec x)),
      ← real_inner_self_eq_norm_sq (WithLp.toLp 2 x),
      EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      rotScaleMat2_zero_zero, rotScaleMat2_zero_one,
      rotScaleMat2_one_zero, rotScaleMat2_one_one]; ring
  nlinarith [norm_nonneg (WithLp.toLp 2 ((rotScaleMat2 w.re w.im).mulVec x)),
    mul_nonneg (norm_nonneg w) (norm_nonneg (WithLp.toLp 2 x))]

private lemma mittagLefflerOne_smul_rotScaleMat2_rpow {α : ℝ} (hα : 0 < α) (a b s : ℝ) :
    mittagLefflerOne α ((s ^ α) • rotScaleMat2 a b) =
      rotScaleMat2
        (Complex.mittagLefflerOne α (((a : ℂ) + (b : ℂ) * Complex.I) * ((s ^ α : ℝ) : ℂ))).re
        (Complex.mittagLefflerOne α (((a : ℂ) + (b : ℂ) * Complex.I) * ((s ^ α : ℝ) : ℂ))).im := by
  rw [smul_rotScaleMat2, mittagLefflerOne_rotScaleMat2 hα,
    show (((s ^ α * a : ℝ) : ℂ) + ((s ^ α * b : ℝ) : ℂ) * Complex.I) =
      ((a : ℂ) + (b : ℂ) * Complex.I) * ((s ^ α : ℝ) : ℂ) by push_cast; ring]

private lemma inv_Gamma_sub_one_eq_div {s : ℝ} (hs : 0 < s) :
    (Real.Gamma (s - 1))⁻¹ = (s - 1) / Real.Gamma s := by
  by_cases hs1 : s = 1
  · subst hs1; simp [Real.Gamma_zero]
  · have hne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    have hGs : Real.Gamma s ≠ 0 := (Real.Gamma_pos_of_pos hs).ne'
    have hstep : Real.Gamma s = (s - 1) * Real.Gamma (s - 1) := by
      simpa [sub_add_cancel] using Real.Gamma_add_one hne
    have hGs1 : Real.Gamma (s - 1) ≠ 0 := fun h0 ↦ hGs (by rw [hstep, h0, mul_zero])
    rw [hstep]; field_simp [hne, hGs1]

private lemma hasDerivAt_re_im_of_fderiv {f : ℝ → ℂ} {f' : ℂ} {t : ℝ}
    (hf : HasFDerivAt f (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) f') t) :
    HasDerivAt (fun r ↦ (f r).re) f'.re t ∧ HasDerivAt (fun r ↦ (f r).im) f'.im t :=
  ⟨by simpa [Function.comp_def, ContinuousLinearMap.smulRight_apply] using
      (Complex.reCLM.hasFDerivAt.comp t hf).hasDerivAt,
   by simpa [Function.comp_def, ContinuousLinearMap.smulRight_apply] using
      (Complex.imCLM.hasFDerivAt.comp t hf).hasDerivAt⟩

private lemma hasFDerivAt_complex_mul_ofReal_rpow (z₀ : ℂ) {p t : ℝ} (ht : 0 < t) :
    HasFDerivAt (fun r : ℝ ↦ z₀ * ((r ^ p : ℝ) : ℂ))
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (z₀ * (((p * t ^ (p - 1) : ℝ) : ℂ)))) t := by
  refine ((Complex.ofRealCLM.hasFDerivAt.comp t
    (Real.hasDerivAt_rpow_const (p := p) (Or.inl ht.ne')).hasFDerivAt).const_mul z₀).congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro x; simp [ContinuousLinearMap.smulRight_apply]; ring

private lemma hasFDerivAt_complex_mittagLeffler_comp {α : ℝ} (hα : 0 < α) (β : ℂ)
    {g : ℝ → ℂ} {g' : ℂ} {t : ℝ}
    (hg : HasFDerivAt g (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) g') t) :
    HasFDerivAt (fun r : ℝ ↦ Complex.mittagLeffler (α : ℂ) β (g r))
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (g' * Complex.prabhakar (α : ℂ) ((α : ℂ) + β) 2 (g t))) t := by
  refine (((Complex.hasDerivAt_mittagLeffler (α := (α : ℂ)) (by simpa using hα) β
    (g t)).hasFDerivAt.restrictScalars ℝ).comp t hg).congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro x; simp [ContinuousLinearMap.smulRight_apply]; ring

private lemma hasFDerivAt_complex_rpow_mittagLeffler {α : ℝ} (hα : 0 < α) (β : ℝ) (z₀ : ℂ)
    {t : ℝ} (ht : 0 < t) :
    HasFDerivAt
      (fun r : ℝ ↦ ((r ^ (β - 1) : ℝ) : ℂ) *
        Complex.mittagLeffler α (β : ℂ) (z₀ * ((r ^ α : ℝ) : ℂ)))
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (((t ^ (β - 2) : ℝ) : ℂ) *
          Complex.mittagLeffler α ((β - 1 : ℝ) : ℂ) (z₀ * ((t ^ α : ℝ) : ℂ)))) t := by
  let g : ℝ → ℂ := fun r ↦ z₀ * ((r ^ α : ℝ) : ℂ)
  have hd1 : HasFDerivAt (fun r : ℝ ↦ ((r ^ (β - 1) : ℝ) : ℂ))
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) ((((β - 1) * t ^ (β - 2) : ℝ) : ℂ))) t := by
    simpa [show β - 1 - 1 = β - 2 by ring] using
      hasFDerivAt_complex_mul_ofReal_rpow 1 (p := β - 1) ht
  have hprod : HasFDerivAt (fun r : ℝ ↦ ((r ^ (β - 1) : ℝ) : ℂ) *
        Complex.mittagLeffler α (β : ℂ) (g r))
      (((t ^ (β - 1) : ℝ) : ℂ) • ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          ((z₀ * ((α * t ^ (α - 1) : ℝ) : ℂ)) *
            Complex.prabhakar (α : ℂ) ((α : ℂ) + (β : ℂ)) 2 (g t)) +
        Complex.mittagLeffler (α : ℂ) (β : ℂ) (g t) •
          ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) ((((β - 1) * t ^ (β - 2) : ℝ) : ℂ))) t :=
    hd1.mul (hasFDerivAt_complex_mittagLeffler_comp hα (β : ℂ)
      (hasFDerivAt_complex_mul_ofReal_rpow z₀ (p := α) ht))
  refine hprod.congr_fderiv ?_
  have hrec := Complex.sub_one_mul_prabhakar_add (α := (α : ℂ)) (by simpa using hα) (β : ℂ) 1 (g t)
  simp only [mul_one, Complex.prabhakar_one_gamma, one_add_one_eq_two] at hrec
  have hpow : t ^ (β - 1) * t ^ (α - 1) = t ^ (β - 2) * t ^ α := by
    rw [← Real.rpow_add ht, ← Real.rpow_add ht]; congr 1; ring
  have hpow_c : ((t ^ (β - 1) : ℝ) : ℂ) * (z₀ * ((α * t ^ (α - 1) : ℝ) : ℂ)) =
      ((t ^ (β - 2) : ℝ) : ℂ) * ((α : ℂ) * g t) := by
    dsimp only [g]
    have hcast : ((t ^ (β - 1) * t ^ (α - 1) : ℝ) : ℂ) = ((t ^ (β - 2) * t ^ α : ℝ) : ℂ) := by
      rw [hpow]
    push_cast at hcast ⊢; linear_combination z₀ * (α : ℂ) * hcast
  have hval : ((t ^ (β - 1) : ℝ) : ℂ) * ((z₀ * ((α * t ^ (α - 1) : ℝ) : ℂ)) *
        Complex.prabhakar (α : ℂ) ((α : ℂ) + (β : ℂ)) 2 (g t)) +
      Complex.mittagLeffler (α : ℂ) (β : ℂ) (g t) * ((((β - 1) * t ^ (β - 2) : ℝ) : ℂ)) =
      ((t ^ (β - 2) : ℝ) : ℂ) * Complex.mittagLeffler α ((β - 1 : ℝ) : ℂ) (g t) := by
    rw [← mul_assoc ((t ^ (β - 1) : ℝ) : ℂ), hpow_c,
      show ((t ^ (β - 2) : ℝ) : ℂ) * ((α : ℂ) * g t) *
          Complex.prabhakar (α : ℂ) ((α : ℂ) + (β : ℂ)) 2 (g t) +
          Complex.mittagLeffler (α : ℂ) (β : ℂ) (g t) * ((((β - 1) * t ^ (β - 2) : ℝ) : ℂ)) =
        ((t ^ (β - 2) : ℝ) : ℂ) * (((β : ℂ) - 1) * Complex.mittagLeffler (α : ℂ) (β : ℂ) (g t) +
          (α : ℂ) * g t * Complex.prabhakar (α : ℂ) ((α : ℂ) + (β : ℂ)) 2 (g t)) by push_cast; ring,
      hrec, show ((β - 1 : ℝ) : ℂ) = (β : ℂ) - 1 by push_cast; rfl]
  apply ContinuousLinearMap.ext; intro x
  change ((t ^ (β - 1) : ℝ) : ℂ) * ((x : ℂ) * ((z₀ * ((α * t ^ (α - 1) : ℝ) : ℂ)) *
        Complex.prabhakar (α : ℂ) ((α : ℂ) + (β : ℂ)) 2 (g t))) +
      Complex.mittagLeffler (α : ℂ) (β : ℂ) (g t) *
        ((x : ℂ) * ((((β - 1) * t ^ (β - 2) : ℝ) : ℂ))) =
      (x : ℂ) * (((t ^ (β - 2) : ℝ) : ℂ) * Complex.mittagLeffler α ((β - 1 : ℝ) : ℂ) (g t))
  linear_combination (x : ℂ) * hval

private lemma hasFDerivAt_complex_mittagLefflerOne_rpow {α : ℝ} (hα : 0 < α) (z₀ : ℂ)
    {t : ℝ} (ht : 0 < t) :
    HasFDerivAt (fun r : ℝ ↦ Complex.mittagLefflerOne α (z₀ * ((r ^ α : ℝ) : ℂ)))
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (z₀ * ((t ^ (α - 1) : ℝ) : ℂ) *
          Complex.mittagLeffler α α (z₀ * ((t ^ α : ℝ) : ℂ)))) t := by
  have hd := hasFDerivAt_complex_rpow_mittagLeffler hα 1 z₀ ht
  rw [show (fun r : ℝ ↦ ((r ^ ((1 : ℝ) - 1) : ℝ) : ℂ) *
      Complex.mittagLeffler α ((1 : ℝ) : ℂ) (z₀ * ((r ^ α : ℝ) : ℂ))) =
      fun r : ℝ ↦ Complex.mittagLefflerOne α (z₀ * ((r ^ α : ℝ) : ℂ)) from by
    ext r; rw [sub_self, Real.rpow_zero, Complex.ofReal_one, one_mul, Complex.mittagLefflerOne_def]]
    at hd
  refine hd.congr_fderiv (congrArg _ ?_)
  have hrec := Complex.mul_mittagLeffler_add_left (α := (α : ℂ)) (by simpa using hα) 0
    (z₀ * ((t ^ α : ℝ) : ℂ))
  simp only [add_zero, Complex.Gamma_zero, inv_zero, sub_zero] at hrec
  have hpow : t ^ ((1 : ℝ) - 2) * t ^ α = t ^ (α - 1) := by rw [← Real.rpow_add ht]; congr 1; ring
  rw [sub_self, Complex.ofReal_zero, ← hrec, show ((t ^ ((1 : ℝ) - 2) : ℝ) : ℂ) *
      (z₀ * ((t ^ α : ℝ) : ℂ) *
        Complex.mittagLeffler (α : ℂ) (α : ℂ) (z₀ * ((t ^ α : ℝ) : ℂ))) =
    z₀ * (((t ^ ((1 : ℝ) - 2) * t ^ α : ℝ) : ℂ)) *
      Complex.mittagLeffler α α (z₀ * ((t ^ α : ℝ) : ℂ)) by push_cast; ring, hpow]

private lemma hasFDerivAt_complex_rpow_sub_one_mittagLeffler {α : ℝ} (hα : 0 < α) (z₀ : ℂ)
    {t : ℝ} (ht : 0 < t) :
    HasFDerivAt (fun r : ℝ ↦ z₀ * ((r ^ (α - 1) : ℝ) : ℂ) *
        Complex.mittagLeffler α α (z₀ * ((r ^ α : ℝ) : ℂ)))
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (z₀ * ((t ^ (α - 2) : ℝ) : ℂ) *
          Complex.mittagLeffler α ((α - 1 : ℝ) : ℂ) (z₀ * ((t ^ α : ℝ) : ℂ)))) t := by
  have hd := (hasFDerivAt_complex_rpow_mittagLeffler hα α z₀ ht).const_mul z₀
  rw [show (fun r : ℝ ↦ z₀ * (((r ^ (α - 1) : ℝ) : ℂ) *
      Complex.mittagLeffler α α (z₀ * ((r ^ α : ℝ) : ℂ)))) =
      fun r : ℝ ↦ z₀ * ((r ^ (α - 1) : ℝ) : ℂ) *
        Complex.mittagLeffler α α (z₀ * ((r ^ α : ℝ) : ℂ)) from by ext r; ring] at hd
  refine hd.congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro x; simp [ContinuousLinearMap.smulRight_apply]; ring

private lemma hasDerivAt_toLp_fin2 {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ WithLp.toLp 2 ![f s, g s]) (WithLp.toLp 2 ![f', g']) t := by
  rw [show (fun s ↦ WithLp.toLp 2 ![f s, g s]) =
      fun s ↦ f s • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        g s • EuclideanSpace.basisFun (Fin 2) ℝ 1 from by
      ext s i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply],
    show WithLp.toLp 2 ![f', g'] =
      f' • EuclideanSpace.basisFun (Fin 2) ℝ 0 + g' • EuclideanSpace.basisFun (Fin 2) ℝ 1 from by
      ext i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]]
  exact (hf.smul_const _).add (hg.smul_const _)

end Helpers

section Trajectories

/-- Planar trajectory $X(t) = E_\alpha(t^\alpha A) [c_1, c_2]^T$ in $\mathbb{R}^2$ of the
homogeneous linear Caputo fractional system with $A = \mathrm{rotScaleMat2}(a, b)$. -/
noncomputable def frenetComplexTraj (α a b c₁ c₂ t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (linearFDESol α (rotScaleMat2 a b) ![c₁, c₂] t)

/-- Definitional unfolding of `frenetComplexTraj`. -/
theorem frenetComplexTraj_def (α a b c₁ c₂ t : ℝ) :
    frenetComplexTraj α a b c₁ c₂ t =
      WithLp.toLp 2 (linearFDESol α (rotScaleMat2 a b) ![c₁, c₂] t) := rfl

/-- Initial value $X(0) = [c_1, c_2]^T$ of `frenetComplexTraj` for $\alpha > 0$. -/
@[simp] theorem frenetComplexTraj_zero {α : ℝ} (hα : 0 < α) (a b c₁ c₂ : ℝ) :
    frenetComplexTraj α a b c₁ c₂ 0 = WithLp.toLp 2 ![c₁, c₂] := by
  rw [frenetComplexTraj_def, linearFDESol_zero hα]

private lemma frenetComplexTraj_eq_rpow {α : ℝ} (hα : 0 < α) (a b c₁ c₂ t : ℝ) :
    let w : ℂ := Complex.mittagLefflerOne α (((a : ℂ) + (b : ℂ) * Complex.I) * ((t ^ α : ℝ) : ℂ))
    frenetComplexTraj α a b c₁ c₂ t =
      WithLp.toLp 2 ![c₁ * w.re + c₂ * w.im, -c₁ * w.im + c₂ * w.re] := by
  dsimp only; rw [frenetComplexTraj_def, linearFDESol_def,
    mittagLefflerOne_smul_rotScaleMat2_rpow hα a b t, toLp_rotScaleMat2_mulVec_pair]

/-- Closed-form coordinate representation of `frenetComplexTraj` for $\alpha > 0$ and $t \ge 0$. -/
theorem frenetComplexTraj_eq {α : ℝ} (hα : 0 < α) (a b c₁ c₂ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    let w : ℂ := Complex.mittagLefflerOne α (((a : ℂ) + (b : ℂ) * Complex.I) * (t : ℂ) ^ (α : ℂ))
    frenetComplexTraj α a b c₁ c₂ t =
      WithLp.toLp 2 ![c₁ * w.re + c₂ * w.im, -c₁ * w.im + c₂ * w.re] := by
  dsimp only; rw [← Complex.ofReal_cpow ht α]; exact frenetComplexTraj_eq_rpow hα a b c₁ c₂ t

/-- For $0 < \alpha < 1$ and $t > 0$, `frenetComplexTraj` solves
${}_0^C\mathrm{D}_t^\alpha X(t) = \mathrm{rotScaleMat2}(a, b)\, X(t)$. -/
theorem caputoDeriv_frenetComplexTraj {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (a b c₁ c₂ : ℝ)
    {t : ℝ} (ht : 0 < t) :
    MeasureTheory.caputoDeriv α 0 (frenetComplexTraj α a b c₁ c₂) t =
      WithLp.toLp 2
        ((rotScaleMat2 a b).mulVec (WithLp.ofLp (frenetComplexTraj α a b c₁ c₂ t))) := by
  rw [show frenetComplexTraj α a b c₁ c₂ = fun s ↦
      (WithLp.toLp 2 (linearFDESol α (rotScaleMat2 a b) ![c₁, c₂] s) :
        EuclideanSpace ℝ (Fin 2)) from funext (frenetComplexTraj_def α a b c₁ c₂)]
  exact caputoDeriv_toLp_linearFDESol hα0 hα1 (rotScaleMat2 a b) ![c₁, c₂] ht

/-- For $\alpha > 0$ and $t > 0$, `frenetComplexTraj` is $C^2$ at $t$. -/
theorem contDiffAt_frenetComplexTraj {α : ℝ} (hα : 0 < α) (a b c₁ c₂ : ℝ) {t : ℝ} (ht : 0 < t) :
    ContDiffAt ℝ 2 (frenetComplexTraj α a b c₁ c₂) t := by
  let z₀ : ℂ := (a : ℂ) + (b : ℂ) * Complex.I
  let w : ℝ → ℂ := fun r ↦ Complex.mittagLefflerOne α (z₀ * ((r ^ α : ℝ) : ℂ))
  have hml : ContDiff ℝ 2 (Complex.mittagLefflerOne (α : ℂ)) :=
    ((contDiff_iff_contDiffAt.mpr fun z ↦
      (Complex.analyticOnNhd_mittagLefflerOne (α := (α : ℂ)) (by simpa using hα) z
        (mem_univ z)).contDiffAt).restrict_scalars ℝ).of_le le_top
  have hrpow : ContDiffAt ℝ 2 (fun r : ℝ ↦ r ^ α) t :=
    (Real.contDiffAt_rpow_const_of_ne ht.ne').of_le le_top
  have hw : ContDiffAt ℝ 2 w t := hml.contDiffAt.comp t
    (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp t hrpow))
  have hre : ContDiffAt ℝ 2 (fun r ↦ (w r).re) t := Complex.reCLM.contDiff.contDiffAt.comp t hw
  have him : ContDiffAt ℝ 2 (fun r ↦ (w r).im) t := Complex.imCLM.contDiff.contDiffAt.comp t hw
  rw [show frenetComplexTraj α a b c₁ c₂ = fun r ↦
      (c₁ * (w r).re + c₂ * (w r).im) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        (-c₁ * (w r).im + c₂ * (w r).re) • EuclideanSpace.basisFun (Fin 2) ℝ 1 from by
    ext r i; rw [frenetComplexTraj_eq_rpow hα a b c₁ c₂ r]
    fin_cases i <;> simp [w, z₀, EuclideanSpace.basisFun_apply]]
  exact (((contDiffAt_const.mul hre).add (contDiffAt_const.mul him)).smul contDiffAt_const).add
    (((contDiffAt_const.mul him).add (contDiffAt_const.mul hre)).smul contDiffAt_const)

/-- Restarted planar trajectory $Y(t) = E_\alpha(t^\alpha A) X(t_1)$ in $\mathbb{R}^2$ with
$A = \mathrm{rotScaleMat2}(a, b)$ and $Y(0) = X(t_1)$. -/
noncomputable def frenetComplexRestartTraj (α a b c₁ c₂ t₁ t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (linearFDESol α (rotScaleMat2 a b)
    (linearFDESol α (rotScaleMat2 a b) ![c₁, c₂] t₁) t)

/-- Definitional unfolding of `frenetComplexRestartTraj`. -/
theorem frenetComplexRestartTraj_def (α a b c₁ c₂ t₁ t : ℝ) :
    frenetComplexRestartTraj α a b c₁ c₂ t₁ t =
      WithLp.toLp 2 (linearFDESol α (rotScaleMat2 a b)
        (linearFDESol α (rotScaleMat2 a b) ![c₁, c₂] t₁) t) := rfl

/-- Initial value $Y(0) = X(t_1)$ of `frenetComplexRestartTraj` for $\alpha > 0$. -/
@[simp] theorem frenetComplexRestartTraj_zero {α : ℝ} (hα : 0 < α) (a b c₁ c₂ t₁ : ℝ) :
    frenetComplexRestartTraj α a b c₁ c₂ t₁ 0 = frenetComplexTraj α a b c₁ c₂ t₁ := by
  rw [frenetComplexRestartTraj_def, frenetComplexTraj_def, linearFDESol_zero hα]

/-- Linear transformation law $Y(t) = \mathrm{rotScaleMat2}(\mathrm{Re}(w_1), \mathrm{Im}(w_1))
X(t)$ for $\alpha > 0$, where $w_1 = E_\alpha((a + i b) t_1^\alpha)$. -/
theorem frenetComplexRestartTraj_eq_mulVec {α : ℝ} (hα : 0 < α) (a b c₁ c₂ t₁ t : ℝ) :
    let w₁ : ℂ := Complex.mittagLefflerOne α (((a : ℂ) + (b : ℂ) * Complex.I) * ((t₁ ^ α : ℝ) : ℂ))
    frenetComplexRestartTraj α a b c₁ c₂ t₁ t =
      WithLp.toLp 2 ((rotScaleMat2 w₁.re w₁.im).mulVec
        (WithLp.ofLp (frenetComplexTraj α a b c₁ c₂ t))) := by
  dsimp only; rw [frenetComplexRestartTraj_def, frenetComplexTraj_def, WithLp.ofLp_toLp,
    linearFDESol_def, linearFDESol_def, linearFDESol_def,
    Matrix.mulVec_mulVec, mittagLefflerOne_smul_commute,
    ← Matrix.mulVec_mulVec, mittagLefflerOne_smul_rotScaleMat2_rpow hα a b t₁]

/-- Closed-form coordinate representation of `frenetComplexRestartTraj` for $\alpha > 0$,
$t_1 \ge 0$, and $t \ge 0$ in terms of $p$ and $q$. -/
theorem frenetComplexRestartTraj_eq {α : ℝ} (hα : 0 < α) (a b c₁ c₂ : ℝ)
    {t₁ t : ℝ} (ht₁ : 0 ≤ t₁) (ht : 0 ≤ t) :
    let w₁ : ℂ := Complex.mittagLefflerOne α (((a : ℂ) + (b : ℂ) * Complex.I) * (t₁ : ℂ) ^ (α : ℂ))
    let w : ℂ := Complex.mittagLefflerOne α (((a : ℂ) + (b : ℂ) * Complex.I) * (t : ℂ) ^ (α : ℂ))
    let p : ℝ := c₁ * w₁.re + c₂ * w₁.im
    let q : ℝ := -c₁ * w₁.im + c₂ * w₁.re
    frenetComplexRestartTraj α a b c₁ c₂ t₁ t =
      WithLp.toLp 2 ![p * w.re + q * w.im, -p * w.im + q * w.re] := by
  dsimp only; rw [← Complex.ofReal_cpow ht₁ α, ← Complex.ofReal_cpow ht α]
  have hx₁ := congrArg WithLp.ofLp (frenetComplexTraj_eq_rpow hα a b c₁ c₂ t₁)
  dsimp only at hx₁; rw [frenetComplexTraj_def, WithLp.ofLp_toLp] at hx₁
  rw [frenetComplexRestartTraj_def, hx₁, ← frenetComplexTraj_def]
  exact frenetComplexTraj_eq_rpow hα a b _ _ t

/-- For $0 < \alpha < 1$ and $t > 0$, `frenetComplexRestartTraj` solves
${}_0^C\mathrm{D}_t^\alpha Y(t) = \mathrm{rotScaleMat2}(a, b)\, Y(t)$. -/
theorem caputoDeriv_frenetComplexRestartTraj {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (a b c₁ c₂ t₁ : ℝ) {t : ℝ} (ht : 0 < t) :
    MeasureTheory.caputoDeriv α 0 (frenetComplexRestartTraj α a b c₁ c₂ t₁) t =
      WithLp.toLp 2 ((rotScaleMat2 a b).mulVec
        (WithLp.ofLp (frenetComplexRestartTraj α a b c₁ c₂ t₁ t))) := by
  rw [show frenetComplexRestartTraj α a b c₁ c₂ t₁ = fun s ↦
      (WithLp.toLp 2 (linearFDESol α (rotScaleMat2 a b)
        (linearFDESol α (rotScaleMat2 a b) ![c₁, c₂] t₁) s) :
        EuclideanSpace ℝ (Fin 2)) from funext (frenetComplexRestartTraj_def α a b c₁ c₂ t₁)]
  exact caputoDeriv_toLp_linearFDESol hα0 hα1 (rotScaleMat2 a b) _ ht

/-- For $\alpha > 0$ and $t > 0$, `frenetComplexRestartTraj` is $C^2$ at $t$. -/
theorem contDiffAt_frenetComplexRestartTraj {α : ℝ} (hα : 0 < α) (a b c₁ c₂ t₁ : ℝ)
    {t : ℝ} (ht : 0 < t) : ContDiffAt ℝ 2 (frenetComplexRestartTraj α a b c₁ c₂ t₁) t := by
  set w₁ : ℂ := Complex.mittagLefflerOne α (((a : ℂ) + (b : ℂ) * Complex.I) * ((t₁ ^ α : ℝ) : ℂ))
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (Matrix.toEuclideanLin (rotScaleMat2 w₁.re w₁.im)).toContinuousLinearMap
  rw [show frenetComplexRestartTraj α a b c₁ c₂ t₁ =
      fun s ↦ L (frenetComplexTraj α a b c₁ c₂ s) from by
    ext s i; rw [frenetComplexRestartTraj_eq_mulVec hα a b c₁ c₂ t₁ s]
    simp [L, Matrix.toLpLin_apply, w₁]]
  exact L.contDiff.contDiffAt.comp t (contDiffAt_frenetComplexTraj hα a b c₁ c₂ ht)

end Trajectories

section AuxiliarySeries

/-- Auxiliary real-part derivative series $c_\alpha(a, b, t) =
\sum_{m=0}^\infty \mathrm{Re}((a + i b)^{m+1})\, t^{\alpha(m+1) - 1} / \Gamma(\alpha(m+1))$. -/
noncomputable def frenetComplexCSeries (α a b t : ℝ) : ℝ :=
  ∑' m : ℕ, (((a : ℂ) + (b : ℂ) * Complex.I) ^ (m + 1)).re *
    t ^ (α * ((m + 1 : ℕ) : ℝ) - 1) / Real.Gamma (α * ((m + 1 : ℕ) : ℝ))

/-- Definitional unfolding of `frenetComplexCSeries`. -/
theorem frenetComplexCSeries_def (α a b t : ℝ) :
    frenetComplexCSeries α a b t = ∑' m : ℕ, (((a : ℂ) + (b : ℂ) * Complex.I) ^ (m + 1)).re *
      t ^ (α * ((m + 1 : ℕ) : ℝ) - 1) / Real.Gamma (α * ((m + 1 : ℕ) : ℝ)) := rfl

/-- Auxiliary imaginary-part derivative series $s_\alpha(a, b, t) =
\sum_{m=0}^\infty \mathrm{Im}((a + i b)^{m+1})\, t^{\alpha(m+1) - 1} / \Gamma(\alpha(m+1))$. -/
noncomputable def frenetComplexSSeries (α a b t : ℝ) : ℝ :=
  ∑' m : ℕ, (((a : ℂ) + (b : ℂ) * Complex.I) ^ (m + 1)).im *
    t ^ (α * ((m + 1 : ℕ) : ℝ) - 1) / Real.Gamma (α * ((m + 1 : ℕ) : ℝ))

/-- Definitional unfolding of `frenetComplexSSeries`. -/
theorem frenetComplexSSeries_def (α a b t : ℝ) :
    frenetComplexSSeries α a b t = ∑' m : ℕ, (((a : ℂ) + (b : ℂ) * Complex.I) ^ (m + 1)).im *
      t ^ (α * ((m + 1 : ℕ) : ℝ) - 1) / Real.Gamma (α * ((m + 1 : ℕ) : ℝ)) := rfl

/-- Auxiliary real-part second-derivative series $\sum_{m=0}^\infty
\mathrm{Re}((a + i b)^{m+1})(\alpha(m+1) - 1) t^{\alpha(m+1) - 2} / \Gamma(\alpha(m+1))$. -/
noncomputable def frenetComplexC2Series (α a b t : ℝ) : ℝ :=
  ∑' m : ℕ, (((a : ℂ) + (b : ℂ) * Complex.I) ^ (m + 1)).re * (α * ((m + 1 : ℕ) : ℝ) - 1) *
    t ^ (α * ((m + 1 : ℕ) : ℝ) - 2) / Real.Gamma (α * ((m + 1 : ℕ) : ℝ))

/-- Definitional unfolding of `frenetComplexC2Series`. -/
theorem frenetComplexC2Series_def (α a b t : ℝ) :
    frenetComplexC2Series α a b t = ∑' m : ℕ, (((a : ℂ) + (b : ℂ) * Complex.I) ^ (m + 1)).re *
      (α * ((m + 1 : ℕ) : ℝ) - 1) * t ^ (α * ((m + 1 : ℕ) : ℝ) - 2) /
      Real.Gamma (α * ((m + 1 : ℕ) : ℝ)) := rfl

/-- Auxiliary imaginary-part second-derivative series $\sum_{m=0}^\infty
\mathrm{Im}((a + i b)^{m+1})(\alpha(m+1) - 1) t^{\alpha(m+1) - 2} / \Gamma(\alpha(m+1))$. -/
noncomputable def frenetComplexS2Series (α a b t : ℝ) : ℝ :=
  ∑' m : ℕ, (((a : ℂ) + (b : ℂ) * Complex.I) ^ (m + 1)).im * (α * ((m + 1 : ℕ) : ℝ) - 1) *
    t ^ (α * ((m + 1 : ℕ) : ℝ) - 2) / Real.Gamma (α * ((m + 1 : ℕ) : ℝ))

/-- Definitional unfolding of `frenetComplexS2Series`. -/
theorem frenetComplexS2Series_def (α a b t : ℝ) :
    frenetComplexS2Series α a b t = ∑' m : ℕ, (((a : ℂ) + (b : ℂ) * Complex.I) ^ (m + 1)).im *
      (α * ((m + 1 : ℕ) : ℝ) - 1) * t ^ (α * ((m + 1 : ℕ) : ℝ) - 2) /
      Real.Gamma (α * ((m + 1 : ℕ) : ℝ)) := rfl

/-- Curvature numerator factor $u_3(t)$ combining $c_\alpha$, $s_\alpha$, and their derivatives. -/
noncomputable def frenetComplexU3 (α a b c₁ c₂ t : ℝ) : ℝ :=
  (c₁ ^ 2 + c₂ ^ 2) * (-frenetComplexCSeries α a b t * frenetComplexS2Series α a b t +
    frenetComplexSSeries α a b t * frenetComplexC2Series α a b t)

/-- Definitional unfolding of `frenetComplexU3`. -/
theorem frenetComplexU3_def (α a b c₁ c₂ t : ℝ) :
    frenetComplexU3 α a b c₁ c₂ t =
      (c₁ ^ 2 + c₂ ^ 2) * (-frenetComplexCSeries α a b t * frenetComplexS2Series α a b t +
        frenetComplexSSeries α a b t * frenetComplexC2Series α a b t) := rfl

private lemma rpow_mul_pow_ofReal {p α t : ℝ} (ht : 0 < t) (m : ℕ) :
    ((t ^ p : ℝ) : ℂ) * ((t ^ α : ℝ) : ℂ) ^ m = ((t ^ (p + α * (m : ℝ)) : ℝ) : ℂ) := by
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Real.rpow_natCast (t ^ α) m,
    ← Real.rpow_mul ht.le, ← Real.rpow_add ht]

private lemma hasSum_complex_first_series {α : ℝ} (hα : 0 < α) (z₀ : ℂ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun m : ℕ ↦ ((t ^ (α * ((m + 1 : ℕ) : ℝ) - 1) /
        Real.Gamma (α * ((m + 1 : ℕ) : ℝ)) : ℝ) : ℂ) * z₀ ^ (m + 1))
      (z₀ * ((t ^ (α - 1) : ℝ) : ℂ) * Complex.mittagLeffler α α (z₀ * ((t ^ α : ℝ) : ℂ))) := by
  refine ((Complex.hasSum_mittagLeffler (α := (α : ℂ)) (by simpa using hα) (α : ℂ)
    (z₀ * ((t ^ α : ℝ) : ℂ))).mul_left (z₀ * ((t ^ (α - 1) : ℝ) : ℂ))).congr_fun fun m ↦ ?_
  symm
  have hG : Complex.Gamma ((α : ℂ) * (m : ℂ) + (α : ℂ)) =
      (Real.Gamma (α * ((m + 1 : ℕ) : ℝ)) : ℂ) := by
    rw [show (α : ℂ) * (m : ℂ) + (α : ℂ) = ((α * ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ) by push_cast; ring,
      Complex.Gamma_ofReal]
  have hpow : ((t ^ (α - 1) : ℝ) : ℂ) * ((t ^ α : ℝ) : ℂ) ^ m =
      ((t ^ (α * ((m + 1 : ℕ) : ℝ) - 1) : ℝ) : ℂ) := by
    rw [rpow_mul_pow_ofReal ht m]; congr 2; push_cast; ring
  rw [hG, div_eq_mul_inv, mul_pow, pow_succ', Complex.ofReal_div, div_eq_mul_inv, ← hpow]; ring

private lemma hasSum_complex_second_series {α : ℝ} (hα : 0 < α) (z₀ : ℂ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun m : ℕ ↦ (((α * ((m + 1 : ℕ) : ℝ) - 1) * t ^ (α * ((m + 1 : ℕ) : ℝ) - 2) /
        Real.Gamma (α * ((m + 1 : ℕ) : ℝ)) : ℝ) : ℂ) * z₀ ^ (m + 1))
      (z₀ * ((t ^ (α - 2) : ℝ) : ℂ) *
        Complex.mittagLeffler α ((α - 1 : ℝ) : ℂ) (z₀ * ((t ^ α : ℝ) : ℂ))) := by
  refine ((Complex.hasSum_mittagLeffler (α := (α : ℂ)) (by simpa using hα) ((α - 1 : ℝ) : ℂ)
    (z₀ * ((t ^ α : ℝ) : ℂ))).mul_left (z₀ * ((t ^ (α - 2) : ℝ) : ℂ))).congr_fun fun m ↦ ?_
  symm
  have hs_pos : 0 < α * ((m + 1 : ℕ) : ℝ) := mul_pos hα (Nat.cast_pos.mpr (Nat.succ_pos m))
  have hG : (Complex.Gamma ((α : ℂ) * (m : ℂ) + ((α - 1 : ℝ) : ℂ)))⁻¹ =
      (((α * ((m + 1 : ℕ) : ℝ) - 1) / Real.Gamma (α * ((m + 1 : ℕ) : ℝ)) : ℝ) : ℂ) := by
    rw [show (α : ℂ) * (m : ℂ) + ((α - 1 : ℝ) : ℂ) =
        ((α * ((m + 1 : ℕ) : ℝ) - 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.Gamma_ofReal, ← Complex.ofReal_inv, inv_Gamma_sub_one_eq_div hs_pos]
  have hpow : ((t ^ (α - 2) : ℝ) : ℂ) * ((t ^ α : ℝ) : ℂ) ^ m =
      ((t ^ (α * ((m + 1 : ℕ) : ℝ) - 2) : ℝ) : ℂ) := by
    rw [rpow_mul_pow_ofReal ht m]; congr 2; push_cast; ring
  rw [div_eq_mul_inv, mul_pow, show z₀ * ((t ^ (α - 2) : ℝ) : ℂ) *
      (z₀ ^ m * ((t ^ α : ℝ) : ℂ) ^ m * (Complex.Gamma ((α : ℂ) * (m : ℂ) + ((α - 1 : ℝ) : ℂ)))⁻¹) =
      (((t ^ (α - 2) : ℝ) : ℂ) * ((t ^ α : ℝ) : ℂ) ^ m) *
        (Complex.Gamma ((α : ℂ) * (m : ℂ) + ((α - 1 : ℝ) : ℂ)))⁻¹ * (z₀ * z₀ ^ m) by ring,
    hG, hpow, pow_succ']
  push_cast; ring

private lemma hasSum_re_im_of_complex {u d : ℕ → ℝ} {z : ℕ → ℂ} {S : ℂ}
    (h : HasSum (fun m ↦ ((u m / d m : ℝ) : ℂ) * z m) S) :
    HasSum (fun m ↦ (z m).re * u m / d m) S.re ∧ HasSum (fun m ↦ (z m).im * u m / d m) S.im :=
  ⟨(h.map (Complex.reCLM : ℂ →+ ℝ) Complex.reCLM.continuous).congr_fun fun m ↦ by
      symm; change (((u m / d m : ℝ) : ℂ) * z m).re = (z m).re * u m / d m
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; ring,
   (h.map (Complex.imCLM : ℂ →+ ℝ) Complex.imCLM.continuous).congr_fun fun m ↦ by
      symm; change (((u m / d m : ℝ) : ℂ) * z m).im = (z m).im * u m / d m
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]; ring⟩

private lemma hasSum_re_im_second_series {α : ℝ} (hα : 0 < α) (a b : ℝ) {t : ℝ} (ht : 0 < t) :
    let S : ℂ := ((a : ℂ) + (b : ℂ) * Complex.I) * ((t ^ (α - 2) : ℝ) : ℂ) *
      Complex.mittagLeffler α ((α - 1 : ℝ) : ℂ)
        (((a : ℂ) + (b : ℂ) * Complex.I) * ((t ^ α : ℝ) : ℂ))
    HasSum (fun m : ℕ ↦ (((a : ℂ) + (b : ℂ) * Complex.I) ^ (m + 1)).re *
        (α * ((m + 1 : ℕ) : ℝ) - 1) * t ^ (α * ((m + 1 : ℕ) : ℝ) - 2) /
        Real.Gamma (α * ((m + 1 : ℕ) : ℝ))) S.re ∧
      HasSum (fun m : ℕ ↦ (((a : ℂ) + (b : ℂ) * Complex.I) ^ (m + 1)).im *
        (α * ((m + 1 : ℕ) : ℝ) - 1) * t ^ (α * ((m + 1 : ℕ) : ℝ) - 2) /
        Real.Gamma (α * ((m + 1 : ℕ) : ℝ))) S.im := by
  have hp := hasSum_re_im_of_complex
    (hasSum_complex_second_series hα ((a : ℂ) + (b : ℂ) * Complex.I) ht)
  exact ⟨hp.1.congr_fun fun _ ↦ by ring, hp.2.congr_fun fun _ ↦ by ring⟩

/-- Series convergence of `frenetComplexCSeries` for $\alpha > 0$ and $t > 0$. -/
theorem hasSum_frenetComplexCSeries {α : ℝ} (hα : 0 < α) (a b : ℝ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun m : ℕ ↦ (((a : ℂ) + (b : ℂ) * Complex.I) ^ (m + 1)).re *
        t ^ (α * ((m + 1 : ℕ) : ℝ) - 1) / Real.Gamma (α * ((m + 1 : ℕ) : ℝ)))
      (frenetComplexCSeries α a b t) := by
  have hs := (hasSum_re_im_of_complex
    (hasSum_complex_first_series hα ((a : ℂ) + (b : ℂ) * Complex.I) ht)).1
  rwa [frenetComplexCSeries_def, hs.tsum_eq]

/-- Summability of `frenetComplexCSeries` for $\alpha > 0$ and $t > 0$. -/
theorem summable_frenetComplexCSeries {α : ℝ} (hα : 0 < α) (a b : ℝ) {t : ℝ} (ht : 0 < t) :
    Summable fun m : ℕ ↦ (((a : ℂ) + (b : ℂ) * Complex.I) ^ (m + 1)).re *
      t ^ (α * ((m + 1 : ℕ) : ℝ) - 1) / Real.Gamma (α * ((m + 1 : ℕ) : ℝ)) :=
  (hasSum_frenetComplexCSeries hα a b ht).summable

/-- Series convergence of `frenetComplexSSeries` for $\alpha > 0$ and $t > 0$. -/
theorem hasSum_frenetComplexSSeries {α : ℝ} (hα : 0 < α) (a b : ℝ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun m : ℕ ↦ (((a : ℂ) + (b : ℂ) * Complex.I) ^ (m + 1)).im *
        t ^ (α * ((m + 1 : ℕ) : ℝ) - 1) / Real.Gamma (α * ((m + 1 : ℕ) : ℝ)))
      (frenetComplexSSeries α a b t) := by
  have hs := (hasSum_re_im_of_complex
    (hasSum_complex_first_series hα ((a : ℂ) + (b : ℂ) * Complex.I) ht)).2
  rwa [frenetComplexSSeries_def, hs.tsum_eq]

/-- Summability of `frenetComplexSSeries` for $\alpha > 0$ and $t > 0$. -/
theorem summable_frenetComplexSSeries {α : ℝ} (hα : 0 < α) (a b : ℝ) {t : ℝ} (ht : 0 < t) :
    Summable fun m : ℕ ↦ (((a : ℂ) + (b : ℂ) * Complex.I) ^ (m + 1)).im *
      t ^ (α * ((m + 1 : ℕ) : ℝ) - 1) / Real.Gamma (α * ((m + 1 : ℕ) : ℝ)) :=
  (hasSum_frenetComplexSSeries hα a b ht).summable

/-- Series convergence of `frenetComplexC2Series` for $\alpha > 0$ and $t > 0$. -/
theorem hasSum_frenetComplexC2Series {α : ℝ} (hα : 0 < α) (a b : ℝ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun m : ℕ ↦ (((a : ℂ) + (b : ℂ) * Complex.I) ^ (m + 1)).re *
        (α * ((m + 1 : ℕ) : ℝ) - 1) * t ^ (α * ((m + 1 : ℕ) : ℝ) - 2) /
        Real.Gamma (α * ((m + 1 : ℕ) : ℝ)))
      (frenetComplexC2Series α a b t) := by
  have hs := (hasSum_re_im_second_series hα a b ht).1
  rwa [frenetComplexC2Series_def, hs.tsum_eq]

/-- Summability of `frenetComplexC2Series` for $\alpha > 0$ and $t > 0$. -/
theorem summable_frenetComplexC2Series {α : ℝ} (hα : 0 < α) (a b : ℝ) {t : ℝ} (ht : 0 < t) :
    Summable fun m : ℕ ↦ (((a : ℂ) + (b : ℂ) * Complex.I) ^ (m + 1)).re *
      (α * ((m + 1 : ℕ) : ℝ) - 1) * t ^ (α * ((m + 1 : ℕ) : ℝ) - 2) /
      Real.Gamma (α * ((m + 1 : ℕ) : ℝ)) :=
  (hasSum_frenetComplexC2Series hα a b ht).summable

/-- Series convergence of `frenetComplexS2Series` for $\alpha > 0$ and $t > 0$. -/
theorem hasSum_frenetComplexS2Series {α : ℝ} (hα : 0 < α) (a b : ℝ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun m : ℕ ↦ (((a : ℂ) + (b : ℂ) * Complex.I) ^ (m + 1)).im *
        (α * ((m + 1 : ℕ) : ℝ) - 1) * t ^ (α * ((m + 1 : ℕ) : ℝ) - 2) /
        Real.Gamma (α * ((m + 1 : ℕ) : ℝ)))
      (frenetComplexS2Series α a b t) := by
  have hs := (hasSum_re_im_second_series hα a b ht).2
  rwa [frenetComplexS2Series_def, hs.tsum_eq]

/-- Summability of `frenetComplexS2Series` for $\alpha > 0$ and $t > 0$. -/
theorem summable_frenetComplexS2Series {α : ℝ} (hα : 0 < α) (a b : ℝ) {t : ℝ} (ht : 0 < t) :
    Summable fun m : ℕ ↦ (((a : ℂ) + (b : ℂ) * Complex.I) ^ (m + 1)).im *
      (α * ((m + 1 : ℕ) : ℝ) - 1) * t ^ (α * ((m + 1 : ℕ) : ℝ) - 2) /
      Real.Gamma (α * ((m + 1 : ℕ) : ℝ)) :=
  (hasSum_frenetComplexS2Series hα a b ht).summable

private lemma frenetComplexCSeries_eq_re {α : ℝ} (hα : 0 < α) (a b : ℝ) {t : ℝ} (ht : 0 < t) :
    frenetComplexCSeries α a b t =
      (((a : ℂ) + (b : ℂ) * Complex.I) * ((t ^ (α - 1) : ℝ) : ℂ) *
        Complex.mittagLeffler α α (((a : ℂ) + (b : ℂ) * Complex.I) * ((t ^ α : ℝ) : ℂ))).re :=
  (hasSum_frenetComplexCSeries hα a b ht).unique
    (hasSum_re_im_of_complex
      (hasSum_complex_first_series hα ((a : ℂ) + (b : ℂ) * Complex.I) ht)).1

private lemma frenetComplexSSeries_eq_im {α : ℝ} (hα : 0 < α) (a b : ℝ) {t : ℝ} (ht : 0 < t) :
    frenetComplexSSeries α a b t =
      (((a : ℂ) + (b : ℂ) * Complex.I) * ((t ^ (α - 1) : ℝ) : ℂ) *
        Complex.mittagLeffler α α (((a : ℂ) + (b : ℂ) * Complex.I) * ((t ^ α : ℝ) : ℂ))).im :=
  (hasSum_frenetComplexSSeries hα a b ht).unique
    (hasSum_re_im_of_complex
      (hasSum_complex_first_series hα ((a : ℂ) + (b : ℂ) * Complex.I) ht)).2

/-- For $\alpha > 0$ and $t > 0$, $r \mapsto \mathrm{Re}(E_\alpha((a + i b) r^\alpha))$ has
derivative `frenetComplexCSeries α a b t` at $t$. -/
theorem hasDerivAt_re_mittagLefflerOne_rpow {α : ℝ} (hα : 0 < α) (a b : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun r : ℝ ↦
        (Complex.mittagLefflerOne α (((a : ℂ) + (b : ℂ) * Complex.I) * ((r ^ α : ℝ) : ℂ))).re)
      (frenetComplexCSeries α a b t) t := by
  rw [frenetComplexCSeries_eq_re hα a b ht]
  exact (hasDerivAt_re_im_of_fderiv
    (hasFDerivAt_complex_mittagLefflerOne_rpow hα ((a : ℂ) + (b : ℂ) * Complex.I) ht)).1

/-- For $\alpha > 0$ and $t > 0$, $r \mapsto \mathrm{Im}(E_\alpha((a + i b) r^\alpha))$ has
derivative `frenetComplexSSeries α a b t` at $t$. -/
theorem hasDerivAt_im_mittagLefflerOne_rpow {α : ℝ} (hα : 0 < α) (a b : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun r : ℝ ↦
        (Complex.mittagLefflerOne α (((a : ℂ) + (b : ℂ) * Complex.I) * ((r ^ α : ℝ) : ℂ))).im)
      (frenetComplexSSeries α a b t) t := by
  rw [frenetComplexSSeries_eq_im hα a b ht]
  exact (hasDerivAt_re_im_of_fderiv
    (hasFDerivAt_complex_mittagLefflerOne_rpow hα ((a : ℂ) + (b : ℂ) * Complex.I) ht)).2

/-- For $\alpha > 0$ and $t > 0$, `frenetComplexCSeries α a b` has derivative
`frenetComplexC2Series α a b t` at $t$. -/
theorem hasDerivAt_frenetComplexCSeries {α : ℝ} (hα : 0 < α) (a b : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (frenetComplexCSeries α a b) (frenetComplexC2Series α a b t) t := by
  rw [(hasSum_frenetComplexC2Series hα a b ht).unique (hasSum_re_im_second_series hα a b ht).1]
  refine (hasDerivAt_re_im_of_fderiv
    (hasFDerivAt_complex_rpow_sub_one_mittagLeffler hα ((a : ℂ) + (b : ℂ) * Complex.I)
      ht)).1.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with r hr using frenetComplexCSeries_eq_re hα a b hr

/-- For $\alpha > 0$ and $t > 0$, `frenetComplexSSeries α a b` has derivative
`frenetComplexS2Series α a b t` at $t$. -/
theorem hasDerivAt_frenetComplexSSeries {α : ℝ} (hα : 0 < α) (a b : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (frenetComplexSSeries α a b) (frenetComplexS2Series α a b t) t := by
  rw [(hasSum_frenetComplexS2Series hα a b ht).unique (hasSum_re_im_second_series hα a b ht).2]
  refine (hasDerivAt_re_im_of_fderiv
    (hasFDerivAt_complex_rpow_sub_one_mittagLeffler hα ((a : ℂ) + (b : ℂ) * Complex.I)
      ht)).2.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with r hr using frenetComplexSSeries_eq_im hα a b hr

end AuxiliarySeries

section FrenetApparatus

private lemma hasDerivAt_frenetComplexTraj_coords {α : ℝ} (hα : 0 < α) (a b c₁ c₂ : ℝ)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ frenetComplexTraj α a b c₁ c₂ s 0)
        (c₁ * frenetComplexCSeries α a b t + c₂ * frenetComplexSSeries α a b t) t ∧
      HasDerivAt (fun s ↦ frenetComplexTraj α a b c₁ c₂ s 1)
        (-c₁ * frenetComplexSSeries α a b t + c₂ * frenetComplexCSeries α a b t) t := by
  refine ⟨?_, ?_⟩
  · rw [show (fun s ↦ frenetComplexTraj α a b c₁ c₂ s 0) = fun s ↦
        c₁ * (Complex.mittagLefflerOne α (((a : ℂ) + (b : ℂ) * Complex.I) * ((s ^ α : ℝ) : ℂ))).re +
          c₂ * (Complex.mittagLefflerOne α
            (((a : ℂ) + (b : ℂ) * Complex.I) * ((s ^ α : ℝ) : ℂ))).im from by
      ext s; rw [frenetComplexTraj_eq_rpow hα a b c₁ c₂ s]; simp]
    exact ((hasDerivAt_re_mittagLefflerOne_rpow hα a b ht).const_mul c₁).add
      ((hasDerivAt_im_mittagLefflerOne_rpow hα a b ht).const_mul c₂)
  · rw [show (fun s ↦ frenetComplexTraj α a b c₁ c₂ s 1) = fun s ↦
        -c₁ * (Complex.mittagLefflerOne α
            (((a : ℂ) + (b : ℂ) * Complex.I) * ((s ^ α : ℝ) : ℂ))).im +
          c₂ * (Complex.mittagLefflerOne α
            (((a : ℂ) + (b : ℂ) * Complex.I) * ((s ^ α : ℝ) : ℂ))).re from by
      ext s; rw [frenetComplexTraj_eq_rpow hα a b c₁ c₂ s]; simp]
    exact ((hasDerivAt_im_mittagLefflerOne_rpow hα a b ht).const_mul (-c₁)).add
      ((hasDerivAt_re_mittagLefflerOne_rpow hα a b ht).const_mul c₂)

/-- Speed formula $\nu_1(t) = \sqrt{c_1^2 + c_2^2}\,\sqrt{c_\alpha(a, b, t)^2 +
s_\alpha(a, b, t)^2}$ for $\alpha > 0$ and $t > 0$. -/
theorem curveSpeed_frenetComplexTraj {α : ℝ} (hα : 0 < α) (a b c₁ c₂ : ℝ) {t : ℝ} (ht : 0 < t) :
    curveSpeed (frenetComplexTraj α a b c₁ c₂) t =
      Real.sqrt (c₁ ^ 2 + c₂ ^ 2) *
        Real.sqrt (frenetComplexCSeries α a b t ^ 2 + frenetComplexSSeries α a b t ^ 2) := by
  have hd := hasDerivAt_frenetComplexTraj_coords hα a b c₁ c₂ ht
  rw [curveSpeed_fin_two_eq_sqrt
      ((contDiffAt_frenetComplexTraj hα a b c₁ c₂ ht).differentiableAt (by norm_num)),
    hd.1.deriv, hd.2.deriv, ← Real.sqrt_mul (by positivity)]
  congr 1; ring

/-- Curvature formula $\kappa_1(t) = \lvert u_3(t) / \nu_1(t)^3 \rvert$ for $\alpha > 0$ and
$t > 0$. -/
theorem planarCurvature_frenetComplexTraj {α : ℝ} (hα : 0 < α) (a b c₁ c₂ : ℝ)
    {t : ℝ} (ht : 0 < t) :
    planarCurvature (frenetComplexTraj α a b c₁ c₂) t =
      |frenetComplexU3 α a b c₁ c₂ t / curveSpeed (frenetComplexTraj α a b c₁ c₂) t ^ 3| := by
  have hd := hasDerivAt_frenetComplexTraj_coords hα a b c₁ c₂ ht
  have hev0 : deriv (fun s ↦ frenetComplexTraj α a b c₁ c₂ s 0) =ᶠ[𝓝 t] fun s ↦
      c₁ * frenetComplexCSeries α a b s + c₂ * frenetComplexSSeries α a b s := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
      using (hasDerivAt_frenetComplexTraj_coords hα a b c₁ c₂ hs).1.deriv
  have hev1 : deriv (fun s ↦ frenetComplexTraj α a b c₁ c₂ s 1) =ᶠ[𝓝 t] fun s ↦
      -c₁ * frenetComplexSSeries α a b s + c₂ * frenetComplexCSeries α a b s := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
      using (hasDerivAt_frenetComplexTraj_coords hα a b c₁ c₂ hs).2.deriv
  have hd2_0 : deriv (deriv (fun s ↦ frenetComplexTraj α a b c₁ c₂ s 0)) t =
      c₁ * frenetComplexC2Series α a b t + c₂ * frenetComplexS2Series α a b t := by
    rw [hev0.deriv_eq]; exact (((hasDerivAt_frenetComplexCSeries hα a b ht).const_mul c₁).add
      ((hasDerivAt_frenetComplexSSeries hα a b ht).const_mul c₂)).deriv
  have hd2_1 : deriv (deriv (fun s ↦ frenetComplexTraj α a b c₁ c₂ s 1)) t =
      -c₁ * frenetComplexS2Series α a b t + c₂ * frenetComplexC2Series α a b t := by
    rw [hev1.deriv_eq]; exact (((hasDerivAt_frenetComplexSSeries hα a b ht).const_mul (-c₁)).add
      ((hasDerivAt_frenetComplexCSeries hα a b ht).const_mul c₂)).deriv
  rw [planarCurvature_eq_abs_det_div_cube (contDiffAt_frenetComplexTraj hα a b c₁ c₂ ht),
    hd.1.deriv, hd.2.deriv, hd2_0, hd2_1, abs_div,
    abs_of_nonneg (pow_nonneg (curveSpeed_nonneg _ _) 3), frenetComplexU3_def]
  congr 2; ring

/-- Unit tangent vector $T_1(t)$ of $X(t)$ for $\alpha > 0$ and $t > 0$. -/
theorem planarUnitTangent_frenetComplexTraj {α : ℝ} (hα : 0 < α) (a b c₁ c₂ : ℝ)
    {t : ℝ} (ht : 0 < t) :
    planarUnitTangent (frenetComplexTraj α a b c₁ c₂) t =
      (curveSpeed (frenetComplexTraj α a b c₁ c₂) t)⁻¹ •
        WithLp.toLp 2 ![c₁ * frenetComplexCSeries α a b t + c₂ * frenetComplexSSeries α a b t,
          -c₁ * frenetComplexSSeries α a b t + c₂ * frenetComplexCSeries α a b t] := by
  have hd := hasDerivAt_frenetComplexTraj_coords hα a b c₁ c₂ ht
  have hv := (hasDerivAt_toLp_fin2 hd.1 hd.2).deriv
  rw [show (fun s ↦ WithLp.toLp 2
      ![frenetComplexTraj α a b c₁ c₂ s 0, frenetComplexTraj α a b c₁ c₂ s 1]) =
      frenetComplexTraj α a b c₁ c₂ from by ext s i; fin_cases i <;> rfl] at hv
  rw [planarUnitTangent_def, ← curveSpeed_def, hv]

/-- Unit normal vector $N_1(t)$ of $X(t)$ for $\alpha > 0$ and $t > 0$. -/
theorem planarUnitNormal_frenetComplexTraj {α : ℝ} (hα : 0 < α) (a b c₁ c₂ : ℝ)
    {t : ℝ} (ht : 0 < t) :
    planarUnitNormal (frenetComplexTraj α a b c₁ c₂) t =
      (curveSpeed (frenetComplexTraj α a b c₁ c₂) t)⁻¹ •
        WithLp.toLp 2 ![c₁ * frenetComplexSSeries α a b t - c₂ * frenetComplexCSeries α a b t,
          c₁ * frenetComplexCSeries α a b t + c₂ * frenetComplexSSeries α a b t] := by
  rw [planarUnitNormal_def, planarUnitTangent_frenetComplexTraj hα a b c₁ c₂ ht, rot90_smul]
  congr 1; ext i; fin_cases i
  · simp; ring
  · simp

/-- Speed scaling law $\nu_2(t) = \lvert E_\alpha((a + i b) t_1^\alpha)\rvert\,\nu_1(t)$ for
$\alpha > 0$ and $t > 0$. -/
theorem curveSpeed_frenetComplexRestartTraj {α : ℝ} (hα : 0 < α) (a b c₁ c₂ t₁ : ℝ)
    {t : ℝ} (ht : 0 < t) :
    curveSpeed (frenetComplexRestartTraj α a b c₁ c₂ t₁) t =
      ‖Complex.mittagLefflerOne α (((a : ℂ) + (b : ℂ) * Complex.I) * ((t₁ ^ α : ℝ) : ℂ))‖ *
        curveSpeed (frenetComplexTraj α a b c₁ c₂) t := by
  set w₁ : ℂ := Complex.mittagLefflerOne α (((a : ℂ) + (b : ℂ) * Complex.I) * ((t₁ ^ α : ℝ) : ℂ))
  rw [curveSpeed_def, curveSpeed_def,
    funext fun s ↦ frenetComplexRestartTraj_eq_mulVec hα a b c₁ c₂ t₁ s,
    deriv_mulVec_curve (rotScaleMat2 w₁.re w₁.im)
      ((contDiffAt_frenetComplexTraj hα a b c₁ c₂ ht).differentiableAt (by norm_num)),
    norm_toLp_rotScaleMat2_complex_mulVec, WithLp.toLp_ofLp]

/-- Expanded series-norm formula for the speed $\nu_2(t)$ of $Y(t)$ for $\alpha > 0$ and $t > 0$. -/
theorem curveSpeed_frenetComplexRestartTraj_expanded {α : ℝ} (hα : 0 < α) (a b c₁ c₂ t₁ : ℝ)
    {t : ℝ} (ht : 0 < t) :
    curveSpeed (frenetComplexRestartTraj α a b c₁ c₂ t₁) t =
      Real.sqrt (c₁ ^ 2 + c₂ ^ 2) *
        ‖Complex.mittagLefflerOne α (((a : ℂ) + (b : ℂ) * Complex.I) * ((t₁ ^ α : ℝ) : ℂ))‖ *
        Real.sqrt (frenetComplexCSeries α a b t ^ 2 + frenetComplexSSeries α a b t ^ 2) := by
  rw [curveSpeed_frenetComplexRestartTraj hα a b c₁ c₂ t₁ ht,
    curveSpeed_frenetComplexTraj hα a b c₁ c₂ ht]; ring

/-- Curvature scaling law $\kappa_2(t) = \lvert w_1\rvert^{-1}\,\kappa_1(t)$ for $\alpha > 0$,
$t > 0$, and $w_1 = E_\alpha((a + i b) t_1^\alpha) \neq 0$. -/
theorem planarCurvature_frenetComplexRestartTraj_eq_mul {α : ℝ} (hα : 0 < α)
    (a b c₁ c₂ t₁ : ℝ) {t : ℝ} (ht : 0 < t)
    (hw₁ : Complex.mittagLefflerOne α
        (((a : ℂ) + (b : ℂ) * Complex.I) * ((t₁ ^ α : ℝ) : ℂ)) ≠ 0) :
    planarCurvature (frenetComplexRestartTraj α a b c₁ c₂ t₁) t =
      (‖Complex.mittagLefflerOne α (((a : ℂ) + (b : ℂ) * Complex.I) * ((t₁ ^ α : ℝ) : ℂ))‖)⁻¹ *
        planarCurvature (frenetComplexTraj α a b c₁ c₂) t := by
  have hspeed := curveSpeed_frenetComplexRestartTraj hα a b c₁ c₂ t₁ ht
  set w₁ : ℂ := Complex.mittagLefflerOne α (((a : ℂ) + (b : ℂ) * Complex.I) * ((t₁ ^ α : ℝ) : ℂ))
  have hw_pos : 0 < ‖w₁‖ := norm_pos_iff.mpr hw₁
  have hY := funext fun s ↦ frenetComplexRestartTraj_eq_mulVec hα a b c₁ c₂ t₁ s
  rw [hY] at hspeed ⊢
  rw [planarCurvature_mulVec_curve (rotScaleMat2 w₁.re w₁.im)
    (contDiffAt_frenetComplexTraj hα a b c₁ c₂ ht), rotScaleMat2_det,
    show |w₁.re ^ 2 + w₁.im ^ 2| = ‖w₁‖ ^ 2 by
      rw [show w₁.re ^ 2 + w₁.im ^ 2 = ‖w₁‖ ^ 2 by rw [Complex.sq_norm, Complex.normSq_apply]; ring,
        abs_of_nonneg (sq_nonneg _)], hspeed]
  by_cases hν : curveSpeed (frenetComplexTraj α a b c₁ c₂) t = 0
  · have hd0 : deriv (frenetComplexTraj α a b c₁ c₂) t = 0 :=
      norm_eq_zero.mp (by rwa [curveSpeed_def] at hν)
    simp [planarCurvature_def, planarSignedCurvature_def, hd0]
  · field_simp [hw_pos.ne', hν]

/-- Unit tangent vector $T_2(t)$ of $Y(t)$ in the Frenet frame $\{T_1(t), N_1(t)\}$ when
$\alpha > 0$, $t > 0$, $w_1 \neq 0$, and $\nu_1(t) > 0$. -/
theorem planarUnitTangent_frenetComplexRestartTraj_eq {α : ℝ} (hα : 0 < α)
    (a b c₁ c₂ t₁ : ℝ) {t : ℝ} (ht : 0 < t)
    (hw₁ : Complex.mittagLefflerOne α
        (((a : ℂ) + (b : ℂ) * Complex.I) * ((t₁ ^ α : ℝ) : ℂ)) ≠ 0)
    (hν : 0 < curveSpeed (frenetComplexTraj α a b c₁ c₂) t) :
    let w₁ : ℂ := Complex.mittagLefflerOne α (((a : ℂ) + (b : ℂ) * Complex.I) * ((t₁ ^ α : ℝ) : ℂ))
    let ν₁ := curveSpeed (frenetComplexTraj α a b c₁ c₂) t
    let ν₂ := curveSpeed (frenetComplexRestartTraj α a b c₁ c₂ t₁) t
    planarUnitTangent (frenetComplexRestartTraj α a b c₁ c₂ t₁) t =
      (w₁.re * ν₁ / ν₂) • planarUnitTangent (frenetComplexTraj α a b c₁ c₂) t -
        (w₁.im * ν₁ / ν₂) • planarUnitNormal (frenetComplexTraj α a b c₁ c₂) t := by
  dsimp only
  set w₁ : ℂ := Complex.mittagLefflerOne α (((a : ℂ) + (b : ℂ) * Complex.I) * ((t₁ ^ α : ℝ) : ℂ))
  have hY_eq := funext fun s ↦ frenetComplexRestartTraj_eq_mulVec hα a b c₁ c₂ t₁ s
  set X := frenetComplexTraj α a b c₁ c₂
  set Y := frenetComplexRestartTraj α a b c₁ c₂ t₁
  have hν₂_pos : 0 < curveSpeed Y t := by
    rw [curveSpeed_frenetComplexRestartTraj hα a b c₁ c₂ t₁ ht]
    exact mul_pos (norm_pos_iff.mpr hw₁) hν
  have hdY : deriv Y t = w₁.re • deriv X t - w₁.im • rot90 (deriv X t) := by
    rw [hY_eq, deriv_mulVec_curve (rotScaleMat2 w₁.re w₁.im)
        ((contDiffAt_frenetComplexTraj hα a b c₁ c₂ ht).differentiableAt (by norm_num)),
      toLp_rotScaleMat2_mulVec_eq_smul_sub_rot90]
  have hdX_T : deriv X t = curveSpeed X t • planarUnitTangent X t := by
    rw [curveSpeed_def]
    exact deriv_eq_norm_smul_planarUnitTangent
      (norm_ne_zero_iff.mp (by rw [← curveSpeed_def]; exact hν.ne'))
  rw [planarUnitTangent_def, ← curveSpeed_def, hdY, hdX_T, rot90_smul, ← planarUnitNormal_def,
    smul_sub, smul_smul, smul_smul, smul_smul, smul_smul]
  congr 1 <;> congr 1 <;> field_simp [hν₂_pos.ne']

/-- Normalized form $T_2(t) = (\mathrm{Re}(w_1)/\lvert w_1\rvert)\,T_1(t) -
(\mathrm{Im}(w_1)/\lvert w_1\rvert)\,N_1(t)$ when $\alpha > 0$, $t > 0$, $w_1 \neq 0$, and
$\nu_1(t) > 0$. -/
theorem planarUnitTangent_frenetComplexRestartTraj_eq_div_norm {α : ℝ} (hα : 0 < α)
    (a b c₁ c₂ t₁ : ℝ) {t : ℝ} (ht : 0 < t)
    (hw₁ : Complex.mittagLefflerOne α
        (((a : ℂ) + (b : ℂ) * Complex.I) * ((t₁ ^ α : ℝ) : ℂ)) ≠ 0)
    (hν : 0 < curveSpeed (frenetComplexTraj α a b c₁ c₂) t) :
    let w₁ : ℂ := Complex.mittagLefflerOne α (((a : ℂ) + (b : ℂ) * Complex.I) * ((t₁ ^ α : ℝ) : ℂ))
    planarUnitTangent (frenetComplexRestartTraj α a b c₁ c₂ t₁) t =
      (w₁.re / ‖w₁‖) • planarUnitTangent (frenetComplexTraj α a b c₁ c₂) t -
        (w₁.im / ‖w₁‖) • planarUnitNormal (frenetComplexTraj α a b c₁ c₂) t := by
  dsimp only; rw [planarUnitTangent_frenetComplexRestartTraj_eq hα a b c₁ c₂ t₁ ht hw₁ hν,
    curveSpeed_frenetComplexRestartTraj hα a b c₁ c₂ t₁ ht]
  have hw_ne := norm_ne_zero_iff.mpr hw₁; congr 1 <;> congr 1 <;> field_simp [hw_ne, hν.ne']

/-- Repaired unit normal vector $N_2(t) = (\mathrm{Re}(w_1)\nu_1(t)/\nu_2(t))\,N_1(t) +
(\mathrm{Im}(w_1)\nu_1(t)/\nu_2(t))\,T_1(t)$ when $\alpha > 0$, $t > 0$, $w_1 \neq 0$, and
$\nu_1(t) > 0$. -/
theorem planarUnitNormal_frenetComplexRestartTraj_eq {α : ℝ} (hα : 0 < α)
    (a b c₁ c₂ t₁ : ℝ) {t : ℝ} (ht : 0 < t)
    (hw₁ : Complex.mittagLefflerOne α
        (((a : ℂ) + (b : ℂ) * Complex.I) * ((t₁ ^ α : ℝ) : ℂ)) ≠ 0)
    (hν : 0 < curveSpeed (frenetComplexTraj α a b c₁ c₂) t) :
    let w₁ : ℂ := Complex.mittagLefflerOne α (((a : ℂ) + (b : ℂ) * Complex.I) * ((t₁ ^ α : ℝ) : ℂ))
    let ν₁ := curveSpeed (frenetComplexTraj α a b c₁ c₂) t
    let ν₂ := curveSpeed (frenetComplexRestartTraj α a b c₁ c₂ t₁) t
    planarUnitNormal (frenetComplexRestartTraj α a b c₁ c₂ t₁) t =
      (w₁.re * ν₁ / ν₂) • planarUnitNormal (frenetComplexTraj α a b c₁ c₂) t +
        (w₁.im * ν₁ / ν₂) • planarUnitTangent (frenetComplexTraj α a b c₁ c₂) t := by
  dsimp only; rw [planarUnitNormal_def,
    planarUnitTangent_frenetComplexRestartTraj_eq hα a b c₁ c₂ t₁ ht hw₁ hν,
    rot90_sub, rot90_smul, rot90_smul, ← planarUnitNormal_def, planarUnitNormal_def, rot90_rot90,
    ← planarUnitNormal_def, smul_neg, sub_neg_eq_add]

/-- Normalized form $N_2(t) = (\mathrm{Re}(w_1)/\lvert w_1\rvert)\,N_1(t) +
(\mathrm{Im}(w_1)/\lvert w_1\rvert)\,T_1(t)$ when $\alpha > 0$, $t > 0$, $w_1 \neq 0$, and
$\nu_1(t) > 0$. -/
theorem planarUnitNormal_frenetComplexRestartTraj_eq_div_norm {α : ℝ} (hα : 0 < α)
    (a b c₁ c₂ t₁ : ℝ) {t : ℝ} (ht : 0 < t)
    (hw₁ : Complex.mittagLefflerOne α
        (((a : ℂ) + (b : ℂ) * Complex.I) * ((t₁ ^ α : ℝ) : ℂ)) ≠ 0)
    (hν : 0 < curveSpeed (frenetComplexTraj α a b c₁ c₂) t) :
    let w₁ : ℂ := Complex.mittagLefflerOne α (((a : ℂ) + (b : ℂ) * Complex.I) * ((t₁ ^ α : ℝ) : ℂ))
    planarUnitNormal (frenetComplexRestartTraj α a b c₁ c₂ t₁) t =
      (w₁.re / ‖w₁‖) • planarUnitNormal (frenetComplexTraj α a b c₁ c₂) t +
        (w₁.im / ‖w₁‖) • planarUnitTangent (frenetComplexTraj α a b c₁ c₂) t := by
  dsimp only; rw [planarUnitNormal_frenetComplexRestartTraj_eq hα a b c₁ c₂ t₁ ht hw₁ hν,
    curveSpeed_frenetComplexRestartTraj hα a b c₁ c₂ t₁ ht]
  have hw_ne := norm_ne_zero_iff.mpr hw₁; congr 1 <;> congr 1 <;> field_simp [hw_ne, hν.ne']

end FrenetApparatus

section ErratumCounterexample

/-- For every fractional order $0 < \alpha < 1$, on $a = 1$, $b = 1$, $c_1 = 1$, $c_2 = 1$, there
exist $t_1 > 0$ and $t > 0$ with $w_1 = E_\alpha((1 + i) t_1^\alpha) \neq 0$, $\nu_1(t) > 0$, and
$\nu_2(t) > 0$ at which $N_2(t)$ differs from the expression repeating $\mathrm{Re}(w_1)$ on
$T_1(t)$. -/
theorem frenetComplex_paper_normal_re_typo_counterexample {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ t₁ > 0, ∃ t > 0,
      let w₁ : ℂ :=
        Complex.mittagLefflerOne α (((1 : ℂ) + (1 : ℂ) * Complex.I) * ((t₁ ^ α : ℝ) : ℂ))
      let ν₁ := curveSpeed (frenetComplexTraj α 1 1 1 1) t
      let ν₂ := curveSpeed (frenetComplexRestartTraj α 1 1 1 1 t₁) t
      w₁ ≠ 0 ∧ 0 < ν₁ ∧ 0 < ν₂ ∧
        planarUnitNormal (frenetComplexRestartTraj α 1 1 1 1 t₁) t ≠
          (w₁.re * ν₁ / ν₂) • planarUnitNormal (frenetComplexTraj α 1 1 1 1) t +
            (w₁.re * ν₁ / ν₂) • planarUnitTangent (frenetComplexTraj α 1 1 1 1) t := by
  let z₀ : ℂ := (((1 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I)
  have hz₀_ne : z₀ ≠ 0 := fun h0 ↦ by have hre := congrArg Complex.re h0; norm_num [z₀] at hre
  have hg_cont : Continuous (fun τ : ℝ ↦ z₀ * (τ : ℂ)) :=
    continuous_const.mul Complex.continuous_ofReal
  let ψ : ℝ → ℂ := fun τ ↦ Complex.mittagLefflerOne α (z₀ * (τ : ℂ))
  have hψ_cont : ContinuousAt ψ 0 :=
    ((Complex.differentiable_mittagLefflerOne (α := (α : ℂ))
      (by simpa using hα0)).continuous.comp hg_cont).continuousAt
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hψ_cont (1 / 2 : ℝ) (by norm_num)
  let τ₁ : ℝ := δ₁ / 2
  have hτ₁_pos : 0 < τ₁ := half_pos hδ₁_pos
  have hψ_close : ‖ψ τ₁ - 1‖ < 1 / 2 := by
    have hd : dist τ₁ 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hτ₁_pos]; exact half_lt_self hδ₁_pos
    simpa [dist_eq_norm, ψ] using hδ₁ hd
  let t₁ : ℝ := τ₁ ^ (1 / α)
  have ht₁_pos : 0 < t₁ := Real.rpow_pos_of_pos hτ₁_pos (1 / α)
  have ht₁_rpow : t₁ ^ α = τ₁ := by
    dsimp only [t₁]; rw [← Real.rpow_mul hτ₁_pos.le, one_div_mul_cancel hα0.ne', Real.rpow_one]
  let w₁ : ℂ := Complex.mittagLefflerOne α (((1 : ℂ) + (1 : ℂ) * Complex.I) * ((t₁ ^ α : ℝ) : ℂ))
  have hw₁_eq : w₁ = ψ τ₁ := by simp [w₁, ψ, z₀, ht₁_rpow]
  have hw₁_re : 1 / 2 < w₁.re := by
    have h : |w₁.re - 1| ≤ ‖w₁ - 1‖ := by simpa using Complex.abs_re_le_norm (w₁ - 1)
    linarith [(abs_lt.mp (h.trans_lt (by rwa [hw₁_eq]))).1]
  have hw₁_im : w₁.im < 1 / 2 := by
    have h : |w₁.im| ≤ ‖w₁ - 1‖ := by simpa using Complex.abs_im_le_norm (w₁ - 1)
    linarith [(abs_lt.mp (h.trans_lt (by rwa [hw₁_eq]))).2]
  have hw₁_ne : w₁ ≠ 0 := fun h0 ↦ by
    have hre0 : w₁.re = 0 := by rw [h0, Complex.zero_re]
    linarith
  have hw₁_re_ne_im : w₁.re ≠ w₁.im := by linarith
  let χ : ℝ → ℂ := fun τ ↦ Complex.mittagLeffler α α (z₀ * (τ : ℂ))
  have hχ_cont : ContinuousAt χ 0 := ((Complex.differentiable_mittagLeffler (α := (α : ℂ))
    (by simpa using hα0) (α : ℂ)).continuous.comp hg_cont).continuousAt
  have hG_pos : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  have hχ0_norm : ‖χ 0‖ = (Real.Gamma α)⁻¹ := by
    dsimp only [χ]; rw [Complex.ofReal_zero, mul_zero, Complex.mittagLeffler_zero,
      Complex.Gamma_ofReal, ← Complex.ofReal_inv, Complex.norm_real,
      Real.norm_of_nonneg (inv_pos.mpr hG_pos).le]
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp hχ_cont.norm
    ((Real.Gamma α)⁻¹ / 2) (half_pos (inv_pos.mpr hG_pos))
  let τ : ℝ := min (δ₂ / 2) (1 / 2)
  have hτ_pos : 0 < τ := lt_min (half_pos hδ₂_pos) (by norm_num)
  have hχ_pos : 0 < ‖χ τ‖ := by
    have hd : dist τ 0 < δ₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hτ_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ₂_pos)
    have hclose := hδ₂ hd; rw [Real.dist_eq, hχ0_norm] at hclose
    linarith [(abs_lt.mp hclose).1, inv_pos.mpr hG_pos]
  let t : ℝ := τ ^ (1 / α)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hτ_pos (1 / α)
  have ht_lt_one : t < 1 :=
    Real.rpow_lt_one hτ_pos.le ((min_le_right _ _).trans_lt (by norm_num)) (one_div_pos.mpr hα0)
  have ht_rpow : t ^ α = τ := by
    dsimp only [t]; rw [← Real.rpow_mul hτ_pos.le, one_div_mul_cancel hα0.ne', Real.rpow_one]
  have ht_sub_pos : 0 < t ^ (α - 1) := lt_trans zero_lt_one (by
    simpa only [Real.rpow_zero] using
      Real.rpow_lt_rpow_of_exponent_gt ht_pos ht_lt_one (sub_neg.mpr hα1))
  have hcs_pos : 0 < frenetComplexCSeries α 1 1 t ^ 2 + frenetComplexSSeries α 1 1 t ^ 2 := by
    rw [frenetComplexCSeries_eq_re hα0 1 1 ht_pos, frenetComplexSSeries_eq_im hα0 1 1 ht_pos]
    set u : ℂ := z₀ * ((t ^ (α - 1) : ℝ) : ℂ) * Complex.mittagLeffler α α (z₀ * ((t ^ α : ℝ) : ℂ))
    have hu_sq : u.re ^ 2 + u.im ^ 2 = ‖u‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hu_norm : ‖u‖ = ‖z₀‖ * t ^ (α - 1) * ‖χ τ‖ := by
      dsimp only [u, χ]
      rw [ht_rpow, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_sub_pos.le]
    rw [hu_sq, hu_norm]; have hz₀_pos : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀_ne; positivity
  have hν₁_pos : 0 < curveSpeed (frenetComplexTraj α 1 1 1 1) t := by
    rw [curveSpeed_frenetComplexTraj hα0 1 1 1 1 ht_pos]
    exact mul_pos (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_pos.mpr hcs_pos)
  have hν₂_pos : 0 < curveSpeed (frenetComplexRestartTraj α 1 1 1 1 t₁) t := by
    rw [curveSpeed_frenetComplexRestartTraj hα0 1 1 1 1 t₁ ht_pos]
    exact mul_pos (norm_pos_iff.mpr hw₁_ne) hν₁_pos
  refine ⟨t₁, ht₁_pos, t, ht_pos, hw₁_ne, hν₁_pos, hν₂_pos, fun hEq ↦ ?_⟩
  have htrue := planarUnitNormal_frenetComplexRestartTraj_eq hα0 1 1 1 1 t₁ ht_pos
    (by simpa [w₁] using hw₁_ne) hν₁_pos
  dsimp only at htrue
  set ν₁ := curveSpeed (frenetComplexTraj α 1 1 1 1) t
  set ν₂ := curveSpeed (frenetComplexRestartTraj α 1 1 1 1 t₁) t
  set T₁ := planarUnitTangent (frenetComplexTraj α 1 1 1 1) t
  rw [show planarUnitNormal (frenetComplexRestartTraj α 1 1 1 1 t₁) t =
      (w₁.re * ν₁ / ν₂) • planarUnitNormal (frenetComplexTraj α 1 1 1 1) t +
        (w₁.im * ν₁ / ν₂) • T₁ from by simpa [w₁] using htrue] at hEq
  have hsub_zero : ((w₁.im - w₁.re) * ν₁ / ν₂) • T₁ = 0 := by
    rw [show (w₁.im - w₁.re) * ν₁ / ν₂ = w₁.im * ν₁ / ν₂ - w₁.re * ν₁ / ν₂ by ring,
      sub_smul, add_left_cancel hEq, sub_self]
  have hT₁_norm : ‖T₁‖ = 1 := norm_planarUnitTangent
    (norm_ne_zero_iff.mp (by rw [← curveSpeed_def]; exact hν₁_pos.ne'))
  have hnorm0 : |((w₁.im - w₁.re) * ν₁ / ν₂)| = 0 := by
    simpa [norm_smul, Real.norm_eq_abs, hT₁_norm] using congrArg norm hsub_zero
  have hmul0 : (w₁.im - w₁.re) * ν₁ = 0 :=
    (div_eq_zero_iff.mp (abs_eq_zero.mp hnorm0)).resolve_right hν₂_pos.ne'
  exact hw₁_re_ne_im (by linarith [(mul_eq_zero.mp hmul0).resolve_right hν₁_pos.ne'])

end ErratumCounterexample

end Papers.arxiv_1904_08715

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Cañulef-Aguilar, Duvan Henao,
   "Hölder estimates for the Neumann problem in a domain with holes and a relation formula
   between the Dirichlet and Neumann problems", arXiv:1906.09110 (v1),
   https://arxiv.org/abs/1906.09110. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1906_09110.ExteriorRelationFormula
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.Gradient

/-!
# $C^{2,\alpha}$ Unit-Circle Boundary Layer Estimates (Propositions 4.4 and 4.5)

This module formalizes Propositions 4.4 and 4.5 (`prop8`, `prop9`, lines 692–719 of
`holder1906.tex`) of Cañulef-Aguilar and Henao (`arXiv:1906.09110`), establishing sharp `C^{2,α}`
estimates on the exterior annulus `A₁₂ = {1 < ‖x‖ < 2}` for the exterior Dirichlet Poisson integral
and the unit-circle logarithmic single-layer potential, together with the counterexample
refuting the literal printed first-derivative RHS of Proposition 4.4. All results are proved
unconditionally under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1906_09110.exteriorPoisson_c2_holder`: sharp `C^{2,α}` estimates on
  `A₁₂ = {1 < ‖x‖ < 2}` for the exterior Poisson integral in terms of `g'` and `g''`
  (Proposition 4.4, repaired).
* `Papers.arxiv_1906_09110.exteriorPoisson_c1_without_deriv_false`: counterexample refuting the
  literal printed first-derivative bound `‖Du‖_∞ ≤ C(‖g‖_∞ + [g]_{0,α})` of Proposition 4.4 using
  smooth `2π`-periodic data `g_δ(τ) = √(δ^2 + 2(1 - cos τ))`.
* `Papers.arxiv_1906_09110.unitCircle_singleLayer_c2_holder`,
  `Papers.arxiv_1906_09110.unitCircle_singleLayer_c2_pointwise`: `C^{2,α}` estimates on `A₁₂` for
  the unit-circle logarithmic single-layer potential (Proposition 4.5).
* `Papers.arxiv_1906_09110.log_norm_annulus_c2_bounds`: `C^{2,α}` bounds for `z ↦ log ‖z‖` on
  `A₁₂`, used when passing from single-layer potentials to the Neumann Green's function.

## Source correspondence

* Section 4, Proposition 4.4 (`prop8`, lines 692–705) and Proposition 4.5 (`prop9`,
  lines 707–719).

## Formalization notes

* In Proposition 4.4 (`prop8`, lines 694–695 of `holder1906.tex`), the first-derivative
  bounds on `1 < |x| < 2` are printed as `‖Du‖_∞ ≤ C (‖g‖_∞ + [g]_{0,α})` and
  `[Du]_{0,α} ≤ C (‖g‖_∞ + [g]_{0,α})`. By the exterior relation formula, `Du` depends on `g'`
  rather than `g`. `exteriorPoisson_c1_without_deriv_false` refutes the literal printed inequality
  on `C^{2,α}_{per}`, and `exteriorPoisson_c2_holder` proves the sharp `g'`/`g''` estimates.
-/

public section

noncomputable section

namespace Papers.arxiv_1906_09110

open Complex Filter InnerProductSpace MeasureTheory Metric Real Set
open scoped Gradient Interval NNReal Topology

/-! ### Polar-Frame `C^{1,α}` and `C^{2,α}` Machinery on `exteriorUnitAnnulus` -/

private lemma fderiv_apply_one_eq_gradient_re (f : ℂ → ℝ) (x : ℂ) :
    fderiv ℝ f x 1 = (∇ f x).re := by
  rw [← toDual_gradient, toDual_apply_apply, Complex.inner]; simp

private lemma fderiv_apply_I_eq_gradient_im (f : ℂ → ℝ) (x : ℂ) :
    fderiv ℝ f x Complex.I = (∇ f x).im := by
  rw [← toDual_gradient, toDual_apply_apply, Complex.inner]; simp

private lemma fderiv_complex_expand (f : ℂ → ℝ) (z v : ℂ) :
    fderiv ℝ f z v = v.re * fderiv ℝ f z 1 + v.im * fderiv ℝ f z Complex.I := by
  conv_lhs => rw [← Complex.re_add_im v]
  rw [map_add, show (v.re : ℂ) = v.re • (1 : ℂ) by simp [Complex.real_smul],
    show (v.im : ℂ) * Complex.I = v.im • Complex.I by simp [Complex.real_smul],
    map_smul, map_smul, smul_eq_mul, smul_eq_mul]

private lemma norm_gradient_sub_eq_norm_fderiv_sub (f : ℂ → ℝ) (x y : ℂ) :
    ‖∇ f x - ∇ f y‖ = ‖fderiv ℝ f x - fderiv ℝ f y‖ := by
  rw [gradient, gradient, ← map_sub, LinearIsometryEquiv.norm_map]

private lemma norm_fderiv_complex_le (f : ℂ → ℝ) (x : ℂ) :
    ‖fderiv ℝ f x‖ ≤ |fderiv ℝ f x 1| + |fderiv ℝ f x Complex.I| := by
  rw [← TauCeti.norm_gradient_eq_norm_fderiv]
  exact (Complex.norm_le_abs_re_add_abs_im (∇ f x)).trans_eq
    (by rw [fderiv_apply_one_eq_gradient_re, fderiv_apply_I_eq_gradient_im])

private lemma norm_fderiv_complex_sub_le (f : ℂ → ℝ) (x y : ℂ) :
    ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤
      |fderiv ℝ f x 1 - fderiv ℝ f y 1| + |fderiv ℝ f x Complex.I - fderiv ℝ f y Complex.I| := by
  rw [← norm_gradient_sub_eq_norm_fderiv_sub]
  exact (Complex.norm_le_abs_re_add_abs_im (∇ f x - ∇ f y)).trans_eq
    (by simp [fderiv_apply_one_eq_gradient_re, fderiv_apply_I_eq_gradient_im])

private lemma fderiv_fderiv_complex_apply {f : ℂ → ℝ} {w : ℂ}
    (hw : DifferentiableAt ℝ (fderiv ℝ f) w) (u v : ℂ) :
    ((fderiv ℝ (fderiv ℝ f) w) u) v =
      v.re * fderiv ℝ (fun z ↦ fderiv ℝ f z 1) w u +
      v.im * fderiv ℝ (fun z ↦ fderiv ℝ f z Complex.I) w u := by
  have hd1 := hw.clm_apply (differentiableAt_const (1 : ℂ))
  have hdI := hw.clm_apply (differentiableAt_const Complex.I)
  have h1 := DFunLike.congr_fun
    ((hw.hasFDerivAt.clm_apply (hasFDerivAt_const v w)).fderiv) u
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    zero_apply, map_zero, zero_add, ContinuousLinearMap.flip_apply] at h1
  have hfd : fderiv ℝ (fun z ↦ fderiv ℝ f z v) w =
      v.re • fderiv ℝ (fun z ↦ fderiv ℝ f z 1) w +
      v.im • fderiv ℝ (fun z ↦ fderiv ℝ f z Complex.I) w := by
    rw [show (fun z ↦ fderiv ℝ f z v) =
        (fun z ↦ v.re * fderiv ℝ f z 1) + (fun z ↦ v.im * fderiv ℝ f z Complex.I) from
        funext fun z ↦ fderiv_complex_expand f z v,
      fderiv_add (hd1.const_mul _) (hdI.const_mul _),
      fderiv_const_mul hd1 _, fderiv_const_mul hdI _]
  rw [← h1, hfd]; simp [smul_eq_mul]

private lemma norm_iteratedFDeriv_two_complex_le {f : ℂ → ℝ} {x : ℂ}
    (hx : DifferentiableAt ℝ (fderiv ℝ f) x) :
    ‖iteratedFDeriv ℝ 2 f x‖ ≤
      ‖∇ (fun z ↦ fderiv ℝ f z 1) x‖ + ‖∇ (fun z ↦ fderiv ℝ f z Complex.I) x‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m ↦ ?_
  rw [iteratedFDeriv_two_apply, fderiv_fderiv_complex_apply hx, Real.norm_eq_abs, Fin.prod_univ_two]
  have hb1 : |(m 1).re * fderiv ℝ (fun z ↦ fderiv ℝ f z 1) x (m 0)| ≤
      ‖m 1‖ * (‖∇ (fun z ↦ fderiv ℝ f z 1) x‖ * ‖m 0‖) := by
    rw [abs_mul, TauCeti.norm_gradient_eq_norm_fderiv]
    exact mul_le_mul (Complex.abs_re_le_norm _)
      ((fderiv ℝ (fun z ↦ fderiv ℝ f z 1) x).le_opNorm (m 0)) (abs_nonneg _) (norm_nonneg _)
  have hbI : |(m 1).im * fderiv ℝ (fun z ↦ fderiv ℝ f z Complex.I) x (m 0)| ≤
      ‖m 1‖ * (‖∇ (fun z ↦ fderiv ℝ f z Complex.I) x‖ * ‖m 0‖) := by
    rw [abs_mul, TauCeti.norm_gradient_eq_norm_fderiv]
    exact mul_le_mul (Complex.abs_im_le_norm _)
      ((fderiv ℝ (fun z ↦ fderiv ℝ f z Complex.I) x).le_opNorm (m 0)) (abs_nonneg _) (norm_nonneg _)
  exact (abs_add_le _ _).trans (by linarith)

private lemma norm_iteratedFDeriv_two_complex_sub_le {f : ℂ → ℝ} {x y : ℂ}
    (hx : DifferentiableAt ℝ (fderiv ℝ f) x) (hy : DifferentiableAt ℝ (fderiv ℝ f) y) :
    ‖iteratedFDeriv ℝ 2 f x - iteratedFDeriv ℝ 2 f y‖ ≤
      ‖∇ (fun z ↦ fderiv ℝ f z 1) x - ∇ (fun z ↦ fderiv ℝ f z 1) y‖ +
      ‖∇ (fun z ↦ fderiv ℝ f z Complex.I) x - ∇ (fun z ↦ fderiv ℝ f z Complex.I) y‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m ↦ ?_
  rw [sub_apply, iteratedFDeriv_two_apply, iteratedFDeriv_two_apply,
    fderiv_fderiv_complex_apply hx, fderiv_fderiv_complex_apply hy, Real.norm_eq_abs,
    Fin.prod_univ_two, show ((m 1).re * fderiv ℝ (fun z ↦ fderiv ℝ f z 1) x (m 0) +
          (m 1).im * fderiv ℝ (fun z ↦ fderiv ℝ f z Complex.I) x (m 0)) -
        ((m 1).re * fderiv ℝ (fun z ↦ fderiv ℝ f z 1) y (m 0) +
          (m 1).im * fderiv ℝ (fun z ↦ fderiv ℝ f z Complex.I) y (m 0)) =
        (m 1).re * (fderiv ℝ (fun z ↦ fderiv ℝ f z 1) x -
          fderiv ℝ (fun z ↦ fderiv ℝ f z 1) y) (m 0) +
        (m 1).im * (fderiv ℝ (fun z ↦ fderiv ℝ f z Complex.I) x -
          fderiv ℝ (fun z ↦ fderiv ℝ f z Complex.I) y) (m 0) by simp; ring]
  have hb1 : |(m 1).re * (fderiv ℝ (fun z ↦ fderiv ℝ f z 1) x -
      fderiv ℝ (fun z ↦ fderiv ℝ f z 1) y) (m 0)| ≤
      ‖m 1‖ * (‖∇ (fun z ↦ fderiv ℝ f z 1) x - ∇ (fun z ↦ fderiv ℝ f z 1) y‖ * ‖m 0‖) := by
    rw [abs_mul, norm_gradient_sub_eq_norm_fderiv_sub (fun z ↦ fderiv ℝ f z 1) x y]
    exact mul_le_mul (Complex.abs_re_le_norm _)
      ((fderiv ℝ (fun z ↦ fderiv ℝ f z 1) x -
        fderiv ℝ (fun z ↦ fderiv ℝ f z 1) y).le_opNorm (m 0))
      (abs_nonneg _) (norm_nonneg _)
  have hbI : |(m 1).im * (fderiv ℝ (fun z ↦ fderiv ℝ f z Complex.I) x -
      fderiv ℝ (fun z ↦ fderiv ℝ f z Complex.I) y) (m 0)| ≤
      ‖m 1‖ * (‖∇ (fun z ↦ fderiv ℝ f z Complex.I) x -
        ∇ (fun z ↦ fderiv ℝ f z Complex.I) y‖ * ‖m 0‖) := by
    rw [abs_mul, norm_gradient_sub_eq_norm_fderiv_sub (fun z ↦ fderiv ℝ f z Complex.I) x y]
    exact mul_le_mul (Complex.abs_im_le_norm _)
      ((fderiv ℝ (fun z ↦ fderiv ℝ f z Complex.I) x -
        fderiv ℝ (fun z ↦ fderiv ℝ f z Complex.I) y).le_opNorm (m 0))
      (abs_nonneg _) (norm_nonneg _)
  exact (abs_add_le _ _).trans (by linarith)

private lemma prod_grad_bounds_annulus {α : ℝ≥0} {P Q : ℂ → ℝ} {MP LP GP HP MQ LQ GQ HQ : ℝ}
    (hMP : 0 ≤ MP) (hLP : 0 ≤ LP) (hMQ : 0 ≤ MQ) (hLQ : 0 ≤ LQ)
    (hP_diff : ∀ x ∈ exteriorUnitAnnulus, DifferentiableAt ℝ P x)
    (hQ_diff : ∀ x ∈ exteriorUnitAnnulus, DifferentiableAt ℝ Q x)
    (hP0 : ∀ x ∈ exteriorUnitAnnulus, |P x| ≤ MP)
    (hP1 : ∀ x ∈ exteriorUnitAnnulus, ∀ y ∈ exteriorUnitAnnulus,
      |P x - P y| ≤ LP * dist x y ^ (α : ℝ))
    (hP2 : ∀ x ∈ exteriorUnitAnnulus, ‖∇ P x‖ ≤ GP)
    (hP3 : ∀ x ∈ exteriorUnitAnnulus, ∀ y ∈ exteriorUnitAnnulus,
      dist (∇ P x) (∇ P y) ≤ HP * dist x y ^ (α : ℝ))
    (hQ0 : ∀ x ∈ exteriorUnitAnnulus, |Q x| ≤ MQ)
    (hQ1 : ∀ x ∈ exteriorUnitAnnulus, ∀ y ∈ exteriorUnitAnnulus,
      |Q x - Q y| ≤ LQ * dist x y ^ (α : ℝ))
    (hQ2 : ∀ x ∈ exteriorUnitAnnulus, ‖∇ Q x‖ ≤ GQ)
    (hQ3 : ∀ x ∈ exteriorUnitAnnulus, ∀ y ∈ exteriorUnitAnnulus,
      dist (∇ Q x) (∇ Q y) ≤ HQ * dist x y ^ (α : ℝ)) :
    (∀ x ∈ exteriorUnitAnnulus, DifferentiableAt ℝ (fun z ↦ P z * Q z) x) ∧
    (∀ x ∈ exteriorUnitAnnulus, ‖∇ (fun z ↦ P z * Q z) x‖ ≤ MP * GQ + MQ * GP) ∧
    (∀ x ∈ exteriorUnitAnnulus, ∀ y ∈ exteriorUnitAnnulus,
      dist (∇ (fun z ↦ P z * Q z) x) (∇ (fun z ↦ P z * Q z) y) ≤
        (MP * HQ + LP * GQ + MQ * HP + LQ * GP) * dist x y ^ (α : ℝ)) := by
  have hgrad : ∀ x ∈ exteriorUnitAnnulus,
      ∇ (fun z ↦ P z * Q z) x = P x • ∇ Q x + Q x • ∇ P x := fun x hx ↦ by
    rw [gradient, gradient, gradient,
      show fderiv ℝ (fun z ↦ P z * Q z) x = fderiv ℝ (P * Q) x from rfl,
      fderiv_mul (hP_diff x hx) (hQ_diff x hx), map_add, map_smul, map_smul, add_comm]
  refine ⟨fun x hx ↦ (hP_diff x hx).mul (hQ_diff x hx), fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · rw [hgrad x hx]; refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact add_le_add (mul_le_mul (hP0 x hx) (hQ2 x hx) (norm_nonneg _) hMP)
      (mul_le_mul (hQ0 x hx) (hP2 x hx) (norm_nonneg _) hMQ)
  · set v₁ : ℂ := P x • (∇ Q x - ∇ Q y)
    set v₂ : ℂ := (P x - P y) • ∇ Q y
    set v₃ : ℂ := Q x • (∇ P x - ∇ P y)
    set v₄ : ℂ := (Q x - Q y) • ∇ P y
    rw [dist_eq_norm (∇ _ x), hgrad x hx, hgrad y hy,
      show (P x • ∇ Q x + Q x • ∇ P x) - (P y • ∇ Q y + Q y • ∇ P y) =
        v₁ + v₂ + v₃ + v₄ by dsimp only [v₁, v₂, v₃, v₄]; simp only [smul_sub, sub_smul]; abel]
    have ht1 : ‖v₁‖ ≤ MP * HQ * dist x y ^ (α : ℝ) := by
      dsimp only [v₁]; rw [norm_smul, Real.norm_eq_abs, ← dist_eq_norm]
      exact (mul_le_mul (hP0 x hx) (hQ3 x hx y hy) dist_nonneg hMP).trans_eq (by ring)
    have ht2 : ‖v₂‖ ≤ LP * GQ * dist x y ^ (α : ℝ) := by
      dsimp only [v₂]; rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul (hP1 x hx y hy) (hQ2 y hy) (norm_nonneg _) (by positivity)).trans_eq
        (by ring)
    have ht3 : ‖v₃‖ ≤ MQ * HP * dist x y ^ (α : ℝ) := by
      dsimp only [v₃]; rw [norm_smul, Real.norm_eq_abs, ← dist_eq_norm]
      exact (mul_le_mul (hQ0 x hx) (hP3 x hx y hy) dist_nonneg hMQ).trans_eq (by ring)
    have ht4 : ‖v₄‖ ≤ LQ * GP * dist x y ^ (α : ℝ) := by
      dsimp only [v₄]; rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul (hQ1 x hx y hy) (hP2 y hy) (norm_nonneg _) (by positivity)).trans_eq
        (by ring)
    have htri : ‖v₁ + v₂ + v₃ + v₄‖ ≤ ‖v₁‖ + ‖v₂‖ + ‖v₃‖ + ‖v₄‖ :=
      (norm_add_le (v₁ + v₂ + v₃) v₄).trans (add_le_add
        ((norm_add_le (v₁ + v₂) v₃).trans (add_le_add (norm_add_le v₁ v₂) le_rfl)) le_rfl)
    linarith

private lemma invConjCoord_one_and_I (x : ℂ) :
    invConjCoord 1 x = x.re / ‖x‖ ^ 2 ∧ invConjCoord Complex.I x = x.im / ‖x‖ ^ 2 := by
  change ⟪(1 : ℂ), x⟫_ℝ / ‖x‖ ^ 2 = _ ∧ ⟪Complex.I, x⟫_ℝ / ‖x‖ ^ 2 = _
  constructor <;> simp [Complex.inner]

private lemma polar_frame_dir_eq {F A B : ℂ → ℝ} {x : ℂ}
    (hF : ∇ F x = (A x) • ((‖x‖ ^ 2)⁻¹ • x) + (B x) • ((‖x‖ ^ 2)⁻¹ • (Complex.I * x))) :
    fderiv ℝ F x 1 = A x * invConjCoord 1 x - B x * invConjCoord Complex.I x ∧
    fderiv ℝ F x Complex.I = A x * invConjCoord Complex.I x + B x * invConjCoord 1 x := by
  refine ⟨?_, ?_⟩
  · rw [fderiv_apply_one_eq_gradient_re, hF,
      (invConjCoord_one_and_I x).1, (invConjCoord_one_and_I x).2]
    simp only [div_eq_mul_inv, Complex.real_smul, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  · rw [fderiv_apply_I_eq_gradient_im, hF,
      (invConjCoord_one_and_I x).1, (invConjCoord_one_and_I x).2]
    simp only [div_eq_mul_inv, Complex.real_smul, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring

private lemma polar_frame_first_order_pointwise {α : ℝ≥0} (hα1 : (α : ℝ) < 1)
    {F A B : ℂ → ℝ} {MA LA MB LB : ℝ} (hMA : 0 ≤ MA) (hMB : 0 ≤ MB)
    (hF_grad : ∀ x ∈ exteriorUnitAnnulus,
      ∇ F x = (A x) • ((‖x‖ ^ 2)⁻¹ • x) + (B x) • ((‖x‖ ^ 2)⁻¹ • (Complex.I * x)))
    (hA0 : ∀ x ∈ exteriorUnitAnnulus, |A x| ≤ MA)
    (hA1 : ∀ x ∈ exteriorUnitAnnulus, ∀ y ∈ exteriorUnitAnnulus,
      |A x - A y| ≤ LA * dist x y ^ (α : ℝ))
    (hB0 : ∀ x ∈ exteriorUnitAnnulus, |B x| ≤ MB)
    (hB1 : ∀ x ∈ exteriorUnitAnnulus, ∀ y ∈ exteriorUnitAnnulus,
      |B x - B y| ≤ LB * dist x y ^ (α : ℝ)) :
    (∀ x ∈ exteriorUnitAnnulus, ‖fderiv ℝ F x‖ ≤ 2 * (MA + MB)) ∧
    (∀ x ∈ exteriorUnitAnnulus, ∀ y ∈ exteriorUnitAnnulus, dist (fderiv ℝ F x) (fderiv ℝ F y) ≤
      2 * (LA + 3 * 4 ^ (1 - (α : ℝ)) * MA + LB + 3 * 4 ^ (1 - (α : ℝ)) * MB) *
        dist x y ^ (α : ℝ)) := by
  let c₁ : ℂ → ℝ := invConjCoord 1; let c₂ : ℂ → ℝ := invConjCoord Complex.I
  have hdir1 : ∀ x ∈ exteriorUnitAnnulus, fderiv ℝ F x 1 = A x * c₁ x - B x * c₂ x :=
    fun x hx ↦ (polar_frame_dir_eq (hF_grad x hx)).1
  have hdirI : ∀ x ∈ exteriorUnitAnnulus, fderiv ℝ F x Complex.I = A x * c₂ x + B x * c₁ x :=
    fun x hx ↦ (polar_frame_dir_eq (hF_grad x hx)).2
  have hprod_lip : ∀ {P : ℂ → ℝ} {MP LP : ℝ} {c : ℂ}, 0 ≤ MP → ‖c‖ = 1 →
      (∀ x ∈ exteriorUnitAnnulus, |P x| ≤ MP) →
      (∀ x ∈ exteriorUnitAnnulus, ∀ y ∈ exteriorUnitAnnulus,
        |P x - P y| ≤ LP * dist x y ^ (α : ℝ)) →
      ∀ x ∈ exteriorUnitAnnulus, ∀ y ∈ exteriorUnitAnnulus,
        |P x * invConjCoord c x - P y * invConjCoord c y| ≤
          (MP * (3 * 4 ^ (1 - (α : ℝ))) + LP) * dist x y ^ (α : ℝ) := by
    intro P MP LP c hMP hc hP0 hP1 x hx y hy
    rw [show P x * invConjCoord c x - P y * invConjCoord c y =
      P x * (invConjCoord c x - invConjCoord c y) + (P x - P y) * invConjCoord c y by ring]
    have hcd := invConjCoord_dist_le_annulus hα1 hc hx hy; rw [Real.dist_eq] at hcd
    have hnn : 0 ≤ LP * dist x y ^ (α : ℝ) := (abs_nonneg _).trans (hP1 x hx y hy)
    refine ((abs_add_le _ _).trans (by rw [abs_mul, abs_mul])).trans ?_
    exact (add_le_add (mul_le_mul (hP0 x hx) hcd (abs_nonneg _) hMP)
      (mul_le_mul (hP1 x hx y hy) (invConjCoord_abs_le hc hy.1) (abs_nonneg _) hnn)).trans_eq
      (by ring)
  refine ⟨fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · have h1 : |fderiv ℝ F x 1| ≤ MA + MB := by
      rw [hdir1 x hx]; refine ((abs_sub _ _).trans (by rw [abs_mul, abs_mul])).trans ?_
      have hb1 := mul_le_mul (hA0 x hx) (invConjCoord_abs_le norm_one hx.1) (abs_nonneg _) hMA
      have hb2 := mul_le_mul (hB0 x hx) (invConjCoord_abs_le Complex.norm_I hx.1)
        (abs_nonneg _) hMB
      linarith
    have hI : |fderiv ℝ F x Complex.I| ≤ MA + MB := by
      rw [hdirI x hx]; refine ((abs_add_le _ _).trans (by rw [abs_mul, abs_mul])).trans ?_
      have hb1 := mul_le_mul (hA0 x hx) (invConjCoord_abs_le Complex.norm_I hx.1)
        (abs_nonneg _) hMA
      have hb2 := mul_le_mul (hB0 x hx) (invConjCoord_abs_le norm_one hx.1) (abs_nonneg _) hMB
      linarith
    linarith [norm_fderiv_complex_le F x]
  · rw [dist_eq_norm]
    have hAc1 := hprod_lip hMA norm_one hA0 hA1 x hx y hy
    have hBc2 := hprod_lip hMB Complex.norm_I hB0 hB1 x hx y hy
    have hAc2 := hprod_lip hMA Complex.norm_I hA0 hA1 x hx y hy
    have hBc1 := hprod_lip hMB norm_one hB0 hB1 x hx y hy
    have h1 : |fderiv ℝ F x 1 - fderiv ℝ F y 1| ≤
        (LA + 3 * 4 ^ (1 - (α : ℝ)) * MA + LB + 3 * 4 ^ (1 - (α : ℝ)) * MB) *
          dist x y ^ (α : ℝ) := by
      rw [hdir1 x hx, hdir1 y hy, show (A x * c₁ x - B x * c₂ x) - (A y * c₁ y - B y * c₂ y) =
        (A x * c₁ x - A y * c₁ y) - (B x * c₂ x - B y * c₂ y) by ring]
      exact (abs_sub _ _).trans (by linarith)
    have hI : |fderiv ℝ F x Complex.I - fderiv ℝ F y Complex.I| ≤
        (LA + 3 * 4 ^ (1 - (α : ℝ)) * MA + LB + 3 * 4 ^ (1 - (α : ℝ)) * MB) *
          dist x y ^ (α : ℝ) := by
      rw [hdirI x hx, hdirI y hy, show (A x * c₂ x + B x * c₁ x) - (A y * c₂ y + B y * c₁ y) =
        (A x * c₂ x - A y * c₂ y) + (B x * c₁ x - B y * c₁ y) by ring]
      exact (abs_add_le _ _).trans (by linarith)
    exact (norm_fderiv_complex_sub_le F x y).trans (by linarith)

/-- Pointwise `C^{2,α}` bounds on `exteriorUnitAnnulus` from a polar-frame gradient formula. -/
theorem polar_frame_second_order_pointwise {α : ℝ≥0} (hα1 : (α : ℝ) < 1)
    {F A B : ℂ → ℝ} {MA LA GA HA MB LB GB HB : ℝ}
    (hMA : 0 ≤ MA) (hLA : 0 ≤ LA) (hGA : 0 ≤ GA) (hHA : 0 ≤ HA)
    (hMB : 0 ≤ MB) (hLB : 0 ≤ LB) (hGB : 0 ≤ GB) (hHB : 0 ≤ HB)
    (hF_grad : ∀ x ∈ exteriorUnitAnnulus,
      ∇ F x = (A x) • ((‖x‖ ^ 2)⁻¹ • x) + (B x) • ((‖x‖ ^ 2)⁻¹ • (Complex.I * x)))
    (hA_diff : ∀ x ∈ exteriorUnitAnnulus, DifferentiableAt ℝ A x)
    (hB_diff : ∀ x ∈ exteriorUnitAnnulus, DifferentiableAt ℝ B x)
    (hA0 : ∀ x ∈ exteriorUnitAnnulus, |A x| ≤ MA)
    (hA1 : ∀ x ∈ exteriorUnitAnnulus, ∀ y ∈ exteriorUnitAnnulus,
      |A x - A y| ≤ LA * dist x y ^ (α : ℝ))
    (hA2 : ∀ x ∈ exteriorUnitAnnulus, ‖∇ A x‖ ≤ GA)
    (hA3 : ∀ x ∈ exteriorUnitAnnulus, ∀ y ∈ exteriorUnitAnnulus,
      dist (∇ A x) (∇ A y) ≤ HA * dist x y ^ (α : ℝ))
    (hB0 : ∀ x ∈ exteriorUnitAnnulus, |B x| ≤ MB)
    (hB1 : ∀ x ∈ exteriorUnitAnnulus, ∀ y ∈ exteriorUnitAnnulus,
      |B x - B y| ≤ LB * dist x y ^ (α : ℝ))
    (hB2 : ∀ x ∈ exteriorUnitAnnulus, ‖∇ B x‖ ≤ GB)
    (hB3 : ∀ x ∈ exteriorUnitAnnulus, ∀ y ∈ exteriorUnitAnnulus,
      dist (∇ B x) (∇ B y) ≤ HB * dist x y ^ (α : ℝ)) :
    (∀ x ∈ exteriorUnitAnnulus, DifferentiableAt ℝ (fderiv ℝ F) x) ∧
    (∀ x ∈ exteriorUnitAnnulus, ‖fderiv ℝ F x‖ ≤ 2 * (MA + MB)) ∧
    (∀ x ∈ exteriorUnitAnnulus, ∀ y ∈ exteriorUnitAnnulus, dist (fderiv ℝ F x) (fderiv ℝ F y) ≤
      2 * (LA + 3 * 4 ^ (1 - (α : ℝ)) * MA + LB + 3 * 4 ^ (1 - (α : ℝ)) * MB) *
        dist x y ^ (α : ℝ)) ∧
    (∀ x ∈ exteriorUnitAnnulus, ‖iteratedFDeriv ℝ 2 F x‖ ≤ 2 * (12 * MA + GA + 12 * MB + GB)) ∧
    (∀ x ∈ exteriorUnitAnnulus, ∀ y ∈ exteriorUnitAnnulus,
      dist (iteratedFDeriv ℝ 2 F x) (iteratedFDeriv ℝ 2 F y) ≤
        4 * (MA * (404 * 4 ^ (1 - (α : ℝ))) + 12 * LA + HA + 3 * 4 ^ (1 - (α : ℝ)) * GA +
             MB * (404 * 4 ^ (1 - (α : ℝ))) + 12 * LB + HB + 3 * 4 ^ (1 - (α : ℝ)) * GB) *
          dist x y ^ (α : ℝ)) := by
  obtain ⟨hf1, hf2⟩ := polar_frame_first_order_pointwise hα1 hMA hMB hF_grad hA0 hA1 hB0 hB1
  let c₁ : ℂ → ℝ := invConjCoord 1; let c₂ : ℂ → ℝ := invConjCoord Complex.I
  have hdir1 : ∀ x ∈ exteriorUnitAnnulus, fderiv ℝ F x 1 = A x * c₁ x - B x * c₂ x :=
    fun x hx ↦ (polar_frame_dir_eq (hF_grad x hx)).1
  have hdirI : ∀ x ∈ exteriorUnitAnnulus, fderiv ℝ F x Complex.I = A x * c₂ x + B x * c₁ x :=
    fun x hx ↦ (polar_frame_dir_eq (hF_grad x hx)).2
  have hprod_c : ∀ {P : ℂ → ℝ} {MP LP GP HP : ℝ} {c : ℂ},
      0 ≤ MP → 0 ≤ LP → ‖c‖ = 1 →
      (∀ x ∈ exteriorUnitAnnulus, DifferentiableAt ℝ P x) →
      (∀ x ∈ exteriorUnitAnnulus, |P x| ≤ MP) →
      (∀ x ∈ exteriorUnitAnnulus, ∀ y ∈ exteriorUnitAnnulus,
        |P x - P y| ≤ LP * dist x y ^ (α : ℝ)) →
      (∀ x ∈ exteriorUnitAnnulus, ‖∇ P x‖ ≤ GP) →
      (∀ x ∈ exteriorUnitAnnulus, ∀ y ∈ exteriorUnitAnnulus,
        dist (∇ P x) (∇ P y) ≤ HP * dist x y ^ (α : ℝ)) →
      (∀ x ∈ exteriorUnitAnnulus, DifferentiableAt ℝ (fun z ↦ P z * invConjCoord c z) x) ∧
      (∀ x ∈ exteriorUnitAnnulus, ‖∇ (fun z ↦ P z * invConjCoord c z) x‖ ≤ MP * 12 + 1 * GP) ∧
      (∀ x ∈ exteriorUnitAnnulus, ∀ y ∈ exteriorUnitAnnulus,
        dist (∇ (fun z ↦ P z * invConjCoord c z) x) (∇ (fun z ↦ P z * invConjCoord c z) y) ≤
          (MP * (404 * 4 ^ (1 - (α : ℝ))) + LP * 12 + 1 * HP +
            (3 * 4 ^ (1 - (α : ℝ))) * GP) * dist x y ^ (α : ℝ)) := by
    intro P MP LP GP HP c hMP hLP hc hPd hP0 hP1 hP2 hP3
    obtain ⟨hcd, hcg, hchg⟩ := grad_invConjCoord_bounds_annulus hα1 hc
    exact prod_grad_bounds_annulus hMP hLP zero_le_one (by positivity) hPd hcd hP0 hP1 hP2 hP3
      (fun x hx ↦ invConjCoord_abs_le hc hx.1)
      (fun x hx y hy ↦ invConjCoord_dist_le_annulus hα1 hc hx hy) hcg hchg
  have hA_c1 := hprod_c hMA hLA norm_one hA_diff hA0 hA1 hA2 hA3
  have hB_c2 := hprod_c hMB hLB Complex.norm_I hB_diff hB0 hB1 hB2 hB3
  have hA_c2 := hprod_c hMA hLA Complex.norm_I hA_diff hA0 hA1 hA2 hA3
  have hB_c1 := hprod_c hMB hLB norm_one hB_diff hB0 hB1 hB2 hB3
  have hd1_diff : ∀ x ∈ exteriorUnitAnnulus, DifferentiableAt ℝ (fun z ↦ fderiv ℝ F z 1) x :=
    fun x hx ↦
      ((hA_c1.1 x hx).sub (hB_c2.1 x hx)).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (isOpen_exteriorUnitAnnulus.mem_nhds hx) hdir1)
  have hdI_diff : ∀ x ∈ exteriorUnitAnnulus,
      DifferentiableAt ℝ (fun z ↦ fderiv ℝ F z Complex.I) x :=
    fun x hx ↦
      ((hA_c2.1 x hx).add (hB_c1.1 x hx)).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (isOpen_exteriorUnitAnnulus.mem_nhds hx) hdirI)
  have hF2_diff : ∀ x ∈ exteriorUnitAnnulus, DifferentiableAt ℝ (fderiv ℝ F) x := fun x hx ↦ by
    have hclm : fderiv ℝ F =
        fun z ↦ (fderiv ℝ F z 1) • Complex.reCLM + (fderiv ℝ F z Complex.I) • Complex.imCLM := by
      ext z v; simp only [add_apply, smul_apply,
        Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
      exact (fderiv_complex_expand F z v).trans (by ring)
    rw [hclm]
    exact ((hd1_diff x hx).smul_const Complex.reCLM).add ((hdI_diff x hx).smul_const Complex.imCLM)
  have hgrad_d1 : ∀ x ∈ exteriorUnitAnnulus, ∇ (fun z ↦ fderiv ℝ F z 1) x =
      ∇ (fun z ↦ A z * c₁ z) x - ∇ (fun z ↦ B z * c₂ z) x := fun x hx ↦ by
    rw [(Filter.eventuallyEq_of_mem (isOpen_exteriorUnitAnnulus.mem_nhds hx) hdir1).gradient_eq,
      show ∇ (fun z ↦ A z * c₁ z - B z * c₂ z) x =
        ∇ ((fun z ↦ A z * c₁ z) - (fun z ↦ B z * c₂ z)) x from rfl,
      TauCeti.gradient_sub (hA_c1.1 x hx) (hB_c2.1 x hx)]
  have hgrad_dI : ∀ x ∈ exteriorUnitAnnulus, ∇ (fun z ↦ fderiv ℝ F z Complex.I) x =
      ∇ (fun z ↦ A z * c₂ z) x + ∇ (fun z ↦ B z * c₁ z) x := fun x hx ↦ by
    rw [(Filter.eventuallyEq_of_mem (isOpen_exteriorUnitAnnulus.mem_nhds hx) hdirI).gradient_eq,
      show ∇ (fun z ↦ A z * c₂ z + B z * c₁ z) x =
        ∇ ((fun z ↦ A z * c₂ z) + (fun z ↦ B z * c₁ z)) x from rfl,
      TauCeti.gradient_add (hA_c2.1 x hx) (hB_c1.1 x hx)]
  refine ⟨hF2_diff, hf1, hf2, fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · have h1 : ‖∇ (fun z ↦ fderiv ℝ F z 1) x‖ ≤ 12 * MA + GA + 12 * MB + GB := by
      rw [hgrad_d1 x hx]
      exact (norm_sub_le _ _).trans (by linarith [hA_c1.2.1 x hx, hB_c2.2.1 x hx])
    have hI : ‖∇ (fun z ↦ fderiv ℝ F z Complex.I) x‖ ≤ 12 * MA + GA + 12 * MB + GB := by
      rw [hgrad_dI x hx]
      exact (norm_add_le _ _).trans (by linarith [hA_c2.2.1 x hx, hB_c1.2.1 x hx])
    linarith [norm_iteratedFDeriv_two_complex_le (hF2_diff x hx)]
  · set D : ℝ :=
      MA * (404 * 4 ^ (1 - (α : ℝ))) + 12 * LA + HA + 3 * 4 ^ (1 - (α : ℝ)) * GA +
      MB * (404 * 4 ^ (1 - (α : ℝ))) + 12 * LB + HB + 3 * 4 ^ (1 - (α : ℝ)) * GB
    have hD_nn : 0 ≤ D * dist x y ^ (α : ℝ) := by dsimp [D]; positivity
    rw [dist_eq_norm]
    have h1 : ‖∇ (fun z ↦ fderiv ℝ F z 1) x - ∇ (fun z ↦ fderiv ℝ F z 1) y‖ ≤
        D * dist x y ^ (α : ℝ) := by
      rw [hgrad_d1 x hx, hgrad_d1 y hy, show (∇ (fun z ↦ A z * c₁ z) x - ∇ (fun z ↦ B z * c₂ z) x) -
        (∇ (fun z ↦ A z * c₁ z) y - ∇ (fun z ↦ B z * c₂ z) y) =
        (∇ (fun z ↦ A z * c₁ z) x - ∇ (fun z ↦ A z * c₁ z) y) -
        (∇ (fun z ↦ B z * c₂ z) x - ∇ (fun z ↦ B z * c₂ z) y) by module]
      have ha := hA_c1.2.2 x hx y hy; have hb := hB_c2.2.2 x hx y hy
      rw [dist_eq_norm] at ha hb; exact (norm_sub_le _ _).trans (by dsimp [D]; linarith)
    have hI : ‖∇ (fun z ↦ fderiv ℝ F z Complex.I) x - ∇ (fun z ↦ fderiv ℝ F z Complex.I) y‖ ≤
        D * dist x y ^ (α : ℝ) := by
      rw [hgrad_dI x hx, hgrad_dI y hy, show (∇ (fun z ↦ A z * c₂ z) x + ∇ (fun z ↦ B z * c₁ z) x) -
        (∇ (fun z ↦ A z * c₂ z) y + ∇ (fun z ↦ B z * c₁ z) y) =
        (∇ (fun z ↦ A z * c₂ z) x - ∇ (fun z ↦ A z * c₂ z) y) +
        (∇ (fun z ↦ B z * c₁ z) x - ∇ (fun z ↦ B z * c₁ z) y) by module]
      have ha := hA_c2.2.2 x hx y hy; have hb := hB_c1.2.2 x hx y hy
      rw [dist_eq_norm] at ha hb; exact (norm_add_le _ _).trans (by dsimp [D]; linarith)
    have h2 := norm_iteratedFDeriv_two_complex_sub_le (hF2_diff x hx) (hF2_diff y hy)
    calc ‖iteratedFDeriv ℝ 2 F x - iteratedFDeriv ℝ 2 F y‖
        ≤ 2 * (D * dist x y ^ (α : ℝ)) := by linarith
      _ ≤ 4 * (D * dist x y ^ (α : ℝ)) := by linarith
      _ = 4 * D * dist x y ^ (α : ℝ) := by ring

private lemma first_order_U_W_bounds {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    ∃ C > 0, ∀ {h : ℝ → ℝ}, Function.Periodic h (2 * Real.pi) → ContDiff ℝ 1 h →
      IsPeriodicHolder α (deriv h) →
      let U : ℂ → ℝ := fun x ↦ exteriorPoissonConv h ‖x‖ (Complex.arg x)
      let W : ℂ → ℝ := exteriorConjugateConvComplex h
      let N : ℝ := periodicSupNorm (deriv h) + periodicHolderSeminorm α (deriv h)
      (∀ x ∈ exteriorUnitAnnulus, DifferentiableAt ℝ U x) ∧
      (∀ x ∈ exteriorUnitAnnulus, ‖∇ U x‖ ≤ C * N) ∧
      (∀ x ∈ exteriorUnitAnnulus, ∀ y ∈ exteriorUnitAnnulus,
        dist (∇ U x) (∇ U y) ≤ C * N * dist x y ^ (α : ℝ)) ∧
      (∀ x ∈ exteriorUnitAnnulus, DifferentiableAt ℝ W x) ∧
      (∀ x ∈ exteriorUnitAnnulus, ‖∇ W x‖ ≤ C * N) ∧
      (∀ x ∈ exteriorUnitAnnulus, ∀ y ∈ exteriorUnitAnnulus,
        dist (∇ W x) (∇ W y) ≤ C * N * dist x y ^ (α : ℝ)) := by
  obtain ⟨Cu, hCu, hU_dist⟩ := exteriorPoisson_dist_annulus hα0 hα1
  obtain ⟨Cwd, hCwd, hW_dist⟩ := conjugateConv_dist_annulus hα0 hα1
  obtain ⟨Cws, hCws, hW_sup⟩ := abs_conjugateConv_le_annulus hα0 hα1
  set S : ℝ := 1 + Cws + Cu + Cwd + 3 * 4 ^ (1 - (α : ℝ)) * (1 + Cws)
  set K : ℝ := 2 * (Real.pi + 1) * S
  refine ⟨K, by positivity, fun {h} hper hh hd_hol ↦ ?_⟩
  have hper_d := periodic_deriv_of_periodic hper (hh.differentiable (by decide))
  have hcont_d : Continuous (deriv h) := hh.continuous_deriv le_rfl
  set N : ℝ := periodicSupNorm (deriv h) + periodicHolderSeminorm α (deriv h)
  have hsup_nn : 0 ≤ periodicSupNorm (deriv h) := periodicSupNorm_nonneg hper_d hcont_d
  have hhol_nn : 0 ≤ periodicHolderSeminorm α (deriv h) :=
    periodicHolderSeminorm_nonneg α (deriv h)
  have hN_nn : 0 ≤ N := add_nonneg hsup_nn hhol_nn
  have hU_s : ∀ x ∈ exteriorUnitAnnulus,
      |exteriorPoissonConv (deriv h) ‖x‖ (Complex.arg x)| ≤ N := fun x hx ↦
    (exteriorPoisson_sup_bound hper_d hcont_d hx.1 _).trans (by dsimp only [N]; linarith)
  have hU_d : ∀ x ∈ exteriorUnitAnnulus, ∀ y ∈ exteriorUnitAnnulus,
      |exteriorPoissonConv (deriv h) ‖x‖ (Complex.arg x) -
       exteriorPoissonConv (deriv h) ‖y‖ (Complex.arg y)| ≤ Cu * N * dist x y ^ (α : ℝ) :=
    fun x hx y hy ↦ by
      have h1 := hU_dist hd_hol x hx y hy; rw [Real.dist_eq] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by dsimp only [N]; linarith) hCu.le)
        (Real.rpow_nonneg dist_nonneg _))
  have hW_s : ∀ x ∈ exteriorUnitAnnulus, |exteriorConjugateConvComplex (deriv h) x| ≤ Cws * N :=
    fun x hx ↦
      (hW_sup hd_hol x hx).trans (mul_le_mul_of_nonneg_left (by dsimp only [N]; linarith) hCws.le)
  have hW_d : ∀ x ∈ exteriorUnitAnnulus, ∀ y ∈ exteriorUnitAnnulus,
      |exteriorConjugateConvComplex (deriv h) x - exteriorConjugateConvComplex (deriv h) y| ≤
        Cwd * N * dist x y ^ (α : ℝ) := fun x hx y hy ↦ by
    have h1 := hW_dist hd_hol x hx y hy; rw [Real.dist_eq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by dsimp only [N]; linarith) hCwd.le)
      (Real.rpow_nonneg dist_nonneg _))
  have hU_diff : ∀ x ∈ exteriorUnitAnnulus,
      DifferentiableAt ℝ (fun z ↦ exteriorPoissonConv h ‖z‖ (Complex.arg z)) x := fun x hx ↦
    (hasGradientAt_exteriorPoissonConv hh.continuous hx.1).differentiableAt
  have hW_diff : ∀ x ∈ exteriorUnitAnnulus,
      DifferentiableAt ℝ (exteriorConjugateConvComplex h) x := fun x hx ↦
    ((hasGradientAt_diskNeumannIntegral_ext hcont_d hx.1).differentiableAt.const_mul
      Real.pi).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_exteriorUnitAnnulus.mem_nhds hx)
        fun z hz ↦ exteriorConjugateConvComplex_eq_pi_mul_diskNeumann_deriv hper hh hz.1)
  have hpi1 : Real.pi⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
  obtain ⟨hU1, hU2⟩ := polar_frame_first_order_pointwise hα1
    (MA := Cws * N) (LA := Cwd * N) (MB := N) (LB := Cu * N) (by positivity) hN_nn
    (fun x hx ↦ grad_exteriorPoisson_polar_frame hper hh hx.1)
    (fun x hx ↦ by
      rw [abs_mul, abs_neg, abs_inv, abs_of_pos Real.pi_pos]
      exact (mul_le_of_le_one_left (abs_nonneg _) hpi1).trans (hW_s x hx))
    (fun x hx y hy ↦ by
      rw [← mul_sub, abs_mul, abs_neg, abs_inv, abs_of_pos Real.pi_pos]
      exact (mul_le_of_le_one_left (abs_nonneg _) hpi1).trans (hW_d x hx y hy))
    hU_s hU_d
  obtain ⟨hW1, hW2⟩ := polar_frame_first_order_pointwise hα1
    (MA := Real.pi * N) (LA := Real.pi * Cu * N) (MB := Cws * N) (LB := Cwd * N)
    (by positivity) (by positivity)
    (fun x hx ↦ grad_exteriorConjugate_polar_frame hper hh hx.1)
    (fun x hx ↦ by
      rw [abs_mul, abs_of_pos Real.pi_pos]
      exact mul_le_mul_of_nonneg_left (hU_s x hx) Real.pi_pos.le)
    (fun x hx y hy ↦ by
      rw [← mul_sub, abs_mul, abs_of_pos Real.pi_pos]
      exact (mul_le_mul_of_nonneg_left (hU_d x hx y hy) Real.pi_pos.le).trans_eq (by ring))
    hW_s hW_d
  have hpi_le : (1 : ℝ) ≤ Real.pi + 1 := by linarith [Real.pi_pos]
  have hp4_nn : 0 ≤ (4 : ℝ) ^ (1 - (α : ℝ)) := Real.rpow_nonneg (by norm_num) _
  have hU_c : 2 * (Cws * N + N) ≤ K * N := by
    have hS1 : Cws + 1 ≤ S := by dsimp [S]; nlinarith
    calc 2 * (Cws * N + N) = 2 * 1 * (Cws + 1) * N := by ring
      _ ≤ 2 * (Real.pi + 1) * S * N := by gcongr
  have hU_hc : 2 * (Cwd * N + 3 * 4 ^ (1 - (α : ℝ)) * (Cws * N) + Cu * N +
      3 * 4 ^ (1 - (α : ℝ)) * N) ≤ K * N := by
    have hS2 : Cwd + Cu + 3 * 4 ^ (1 - (α : ℝ)) * (1 + Cws) ≤ S := by dsimp [S]; linarith
    calc 2 * (Cwd * N + 3 * 4 ^ (1 - (α : ℝ)) * (Cws * N) + Cu * N +
            3 * 4 ^ (1 - (α : ℝ)) * N)
        = 2 * 1 * (Cwd + Cu + 3 * 4 ^ (1 - (α : ℝ)) * (1 + Cws)) * N := by ring
      _ ≤ 2 * (Real.pi + 1) * S * N := by gcongr
  have hW_c : 2 * (Real.pi * N + Cws * N) ≤ K * N := by
    have hS3 : 1 + Cws ≤ S := by dsimp [S]; nlinarith
    have hc : Cws * N ≤ (Real.pi + 1) * (Cws * N) := le_mul_of_one_le_left (by positivity) hpi_le
    calc 2 * (Real.pi * N + Cws * N)
        ≤ 2 * ((Real.pi + 1) * N + (Real.pi + 1) * (Cws * N)) := by gcongr; linarith
      _ = 2 * (Real.pi + 1) * (1 + Cws) * N := by ring
      _ ≤ 2 * (Real.pi + 1) * S * N := by gcongr
  have hW_hc : 2 * (Real.pi * Cu * N + 3 * 4 ^ (1 - (α : ℝ)) * (Real.pi * N) + Cwd * N +
      3 * 4 ^ (1 - (α : ℝ)) * (Cws * N)) ≤ K * N := by
    have hS4 : Cu + Cwd + 3 * 4 ^ (1 - (α : ℝ)) * (1 + Cws) ≤ S := by dsimp [S]; linarith
    have hc1 : Cwd * N ≤ (Real.pi + 1) * (Cwd * N) := le_mul_of_one_le_left (by positivity) hpi_le
    have hc2 : 3 * 4 ^ (1 - (α : ℝ)) * (Cws * N) ≤
        (Real.pi + 1) * (3 * 4 ^ (1 - (α : ℝ)) * (Cws * N)) :=
      le_mul_of_one_le_left (by positivity) hpi_le
    have hc3 : Real.pi * Cu * N ≤ (Real.pi + 1) * Cu * N := by gcongr; linarith
    have hc4 : 3 * 4 ^ (1 - (α : ℝ)) * (Real.pi * N) ≤
        3 * 4 ^ (1 - (α : ℝ)) * ((Real.pi + 1) * N) := by gcongr; linarith
    calc 2 * (Real.pi * Cu * N + 3 * 4 ^ (1 - (α : ℝ)) * (Real.pi * N) + Cwd * N +
            3 * 4 ^ (1 - (α : ℝ)) * (Cws * N))
        ≤ 2 * ((Real.pi + 1) * Cu * N + 3 * 4 ^ (1 - (α : ℝ)) * ((Real.pi + 1) * N) +
            (Real.pi + 1) * (Cwd * N) +
            (Real.pi + 1) * (3 * 4 ^ (1 - (α : ℝ)) * (Cws * N))) := by linarith
      _ = 2 * (Real.pi + 1) * (Cu + Cwd + 3 * 4 ^ (1 - (α : ℝ)) * (1 + Cws)) * N := by ring
      _ ≤ 2 * (Real.pi + 1) * S * N := by gcongr
  refine ⟨hU_diff, fun x hx ↦ ?_, fun x hx y hy ↦ ?_, hW_diff, fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · rw [TauCeti.norm_gradient_eq_norm_fderiv]; exact (hU1 x hx).trans hU_c
  · rw [dist_eq_norm, norm_gradient_sub_eq_norm_fderiv_sub]
    have h1 := hU2 x hx y hy; rw [dist_eq_norm] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hU_hc (Real.rpow_nonneg dist_nonneg _))
  · rw [TauCeti.norm_gradient_eq_norm_fderiv]; exact (hW1 x hx).trans hW_c
  · rw [dist_eq_norm, norm_gradient_sub_eq_norm_fderiv_sub]
    have h1 := hW2 x hx y hy; rw [dist_eq_norm] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hW_hc (Real.rpow_nonneg dist_nonneg _))

private lemma linear_UW_polar_frame_c2 {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    ∃ C > 0, ∀ {h : ℝ → ℝ}, Function.Periodic h (2 * Real.pi) → ContDiff ℝ 1 h →
      IsPeriodicHolder α (deriv h) →
      ∀ (c₀ a₁ b₁ a₂ b₂ : ℝ) {F : ℂ → ℝ},
        (∀ x ∈ exteriorUnitAnnulus,
          ∇ F x =
            (c₀ + a₁ * exteriorPoissonConv h ‖x‖ (Complex.arg x) +
              b₁ * exteriorConjugateConvComplex h x) • ((‖x‖ ^ 2)⁻¹ • x) +
            (a₂ * exteriorPoissonConv h ‖x‖ (Complex.arg x) +
              b₂ * exteriorConjugateConvComplex h x) • ((‖x‖ ^ 2)⁻¹ • (Complex.I * x))) →
        let K : ℝ := 1 + |a₁| + |b₁| + |a₂| + |b₂|
        let N₁ : ℝ := |c₀| + periodicSupNorm h + periodicHolderSeminorm α h
        let N₂ : ℝ := N₁ + periodicSupNorm (deriv h) + periodicHolderSeminorm α (deriv h)
        (∀ x ∈ exteriorUnitAnnulus, DifferentiableAt ℝ (fderiv ℝ F) x) ∧
        (∀ x ∈ exteriorUnitAnnulus, ‖fderiv ℝ F x‖ ≤ C * K * N₁) ∧
        (∀ x ∈ exteriorUnitAnnulus, ∀ y ∈ exteriorUnitAnnulus,
          dist (fderiv ℝ F x) (fderiv ℝ F y) ≤ C * K * N₁ * dist x y ^ (α : ℝ)) ∧
        (∀ x ∈ exteriorUnitAnnulus, ‖iteratedFDeriv ℝ 2 F x‖ ≤ C * K * N₂) ∧
        (∀ x ∈ exteriorUnitAnnulus, ∀ y ∈ exteriorUnitAnnulus,
          dist (iteratedFDeriv ℝ 2 F x) (iteratedFDeriv ℝ 2 F y) ≤
            C * K * N₂ * dist x y ^ (α : ℝ)) := by
  obtain ⟨Cu, hCu, hU_dist⟩ := exteriorPoisson_dist_annulus hα0 hα1
  obtain ⟨Cwd, hCwd, hW_dist⟩ := conjugateConv_dist_annulus hα0 hα1
  obtain ⟨Cws, hCws, hW_sup⟩ := abs_conjugateConv_le_annulus hα0 hα1
  obtain ⟨C1, hC1, hUW1⟩ := first_order_U_W_bounds hα0 hα1
  set Sc : ℝ := 1 + Cws + Cu + Cwd + C1; set Pc : ℝ := 404 * 4 ^ (1 - (α : ℝ)) + 20
  set M₀ : ℝ := 4 * Sc * Pc
  refine ⟨M₀, by positivity, fun {h} hper hh hd_hol c₀ a₁ b₁ a₂ b₂ {F} hF_grad ↦ ?_⟩
  have hper_d := periodic_deriv_of_periodic hper (hh.differentiable (by decide))
  have hh_hol := isPeriodicHolder_of_periodic_contDiff_one hα1.le hper hh
  obtain ⟨hU_diff, hU_g, hU_hg, hW_diff, hW_g, hW_hg⟩ := hUW1 hper hh hd_hol
  set K : ℝ := 1 + |a₁| + |b₁| + |a₂| + |b₂|
  set M₁ : ℝ := periodicSupNorm h + periodicHolderSeminorm α h
  set M₂ : ℝ := periodicSupNorm (deriv h) + periodicHolderSeminorm α (deriv h)
  set N₁ : ℝ := |c₀| + periodicSupNorm h + periodicHolderSeminorm α h
  set N₂ : ℝ := N₁ + periodicSupNorm (deriv h) + periodicHolderSeminorm α (deriv h)
  have hM1 : 0 ≤ M₁ := add_nonneg (periodicSupNorm_nonneg hper hh.continuous)
    (periodicHolderSeminorm_nonneg α h)
  have hM2 : 0 ≤ M₂ := add_nonneg (periodicSupNorm_nonneg hper_d (hh.continuous_deriv le_rfl))
    (periodicHolderSeminorm_nonneg α (deriv h))
  have hM1_N1 : M₁ ≤ N₁ := by dsimp [M₁, N₁]; linarith [abs_nonneg c₀]
  have hM2_N2 : M₂ ≤ N₂ := by dsimp [M₂, N₂]; linarith [hM1_N1]
  have hN1 : 0 ≤ N₁ := hM1.trans hM1_N1
  have hN2 : 0 ≤ N₂ := hM2.trans hM2_N2
  have hU_s : ∀ x ∈ exteriorUnitAnnulus, |exteriorPoissonConv h ‖x‖ (Complex.arg x)| ≤ M₁ :=
    fun x hx ↦
      (exteriorPoisson_sup_bound hper hh.continuous hx.1 _).trans
        (by dsimp [M₁]; linarith [periodicHolderSeminorm_nonneg α h])
  have hU_d : ∀ x ∈ exteriorUnitAnnulus, ∀ y ∈ exteriorUnitAnnulus,
      |exteriorPoissonConv h ‖x‖ (Complex.arg x) -
       exteriorPoissonConv h ‖y‖ (Complex.arg y)| ≤ Cu * M₁ * dist x y ^ (α : ℝ) :=
    fun x hx y hy ↦ by
      have hd := hU_dist hh_hol x hx y hy; rw [Real.dist_eq] at hd
      exact hd.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (by dsimp [M₁]; linarith [periodicSupNorm_nonneg hper hh.continuous]) hCu.le)
        (Real.rpow_nonneg dist_nonneg _))
  have hW_s : ∀ x ∈ exteriorUnitAnnulus, |exteriorConjugateConvComplex h x| ≤ Cws * M₁ :=
    fun x hx ↦
      (hW_sup hh_hol x hx).trans (mul_le_mul_of_nonneg_left
        (by dsimp [M₁]; linarith [periodicSupNorm_nonneg hper hh.continuous]) hCws.le)
  have hW_d : ∀ x ∈ exteriorUnitAnnulus, ∀ y ∈ exteriorUnitAnnulus,
      |exteriorConjugateConvComplex h x - exteriorConjugateConvComplex h y| ≤
        Cwd * M₁ * dist x y ^ (α : ℝ) := fun x hx y hy ↦ by
    have hd := hW_dist hh_hol x hx y hy; rw [Real.dist_eq] at hd
    exact hd.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (by dsimp [M₁]; linarith [periodicSupNorm_nonneg hper hh.continuous]) hCwd.le)
      (Real.rpow_nonneg dist_nonneg _))
  let U : ℂ → ℝ := fun z ↦ exteriorPoissonConv h ‖z‖ (Complex.arg z)
  let W : ℂ → ℝ := exteriorConjugateConvComplex h
  have hcomb : ∀ (d₀ a b : ℝ),
      (∀ x ∈ exteriorUnitAnnulus, DifferentiableAt ℝ (fun z ↦ d₀ + a * U z + b * W z) x) ∧
      (∀ x ∈ exteriorUnitAnnulus,
        |d₀ + a * U x + b * W x| ≤ |d₀| + (|a| + |b| * Cws) * M₁) ∧
      (∀ x ∈ exteriorUnitAnnulus, ∀ y ∈ exteriorUnitAnnulus,
        |(d₀ + a * U x + b * W x) - (d₀ + a * U y + b * W y)| ≤
          (|a| * Cu + |b| * Cwd) * M₁ * dist x y ^ (α : ℝ)) ∧
      (∀ x ∈ exteriorUnitAnnulus,
        ‖∇ (fun z ↦ d₀ + a * U z + b * W z) x‖ ≤ (|a| + |b|) * C1 * M₂) ∧
      (∀ x ∈ exteriorUnitAnnulus, ∀ y ∈ exteriorUnitAnnulus,
        dist (∇ (fun z ↦ d₀ + a * U z + b * W z) x) (∇ (fun z ↦ d₀ + a * U z + b * W z) y) ≤
          (|a| + |b|) * C1 * M₂ * dist x y ^ (α : ℝ)) := by
    intro d₀ a b
    have hg_eq : ∀ x ∈ exteriorUnitAnnulus,
        ∇ (fun z ↦ d₀ + a * U z + b * W z) x = a • ∇ U x + b • ∇ W x :=
      fun x hx ↦ by
        rw [gradient, show fderiv ℝ (fun z ↦ d₀ + a * U z + b * W z) x =
              fderiv ℝ (((fun _ ↦ d₀) + (fun z ↦ a * U z)) + (fun z ↦ b * W z)) x from rfl,
          fderiv_add ((differentiableAt_const d₀).add ((hU_diff x hx).const_mul a))
            ((hW_diff x hx).const_mul b),
          fderiv_add (differentiableAt_const d₀) ((hU_diff x hx).const_mul a),
          (hasFDerivAt_const d₀ x).fderiv, zero_add, fderiv_const_mul (hU_diff x hx) a,
          fderiv_const_mul (hW_diff x hx) b, map_add, map_smul, map_smul]; rfl
    refine ⟨fun x hx ↦ ((differentiableAt_const d₀).add ((hU_diff x hx).const_mul a)).add
        ((hW_diff x hx).const_mul b),
      fun x hx ↦ ?_, fun x hx y hy ↦ ?_, fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
    · have h1 : |d₀ + a * U x + b * W x| ≤ |d₀| + |a| * |U x| + |b| * |W x| := by
        rw [← abs_mul, ← abs_mul]
        exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
      have ha := mul_le_mul_of_nonneg_left (hU_s x hx) (abs_nonneg a)
      have hb := mul_le_mul_of_nonneg_left (hW_s x hx) (abs_nonneg b)
      linarith
    · rw [show (d₀ + a * U x + b * W x) - (d₀ + a * U y + b * W y) =
          a * (U x - U y) + b * (W x - W y) by ring]
      have h1 : |a * (U x - U y) + b * (W x - W y)| ≤ |a| * |U x - U y| + |b| * |W x - W y| :=
        (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
      have ha := mul_le_mul_of_nonneg_left (hU_d x hx y hy) (abs_nonneg a)
      have hb := mul_le_mul_of_nonneg_left (hW_d x hx y hy) (abs_nonneg b)
      linarith
    · rw [hg_eq x hx]
      have h1 : ‖a • ∇ U x + b • ∇ W x‖ ≤ |a| * ‖∇ U x‖ + |b| * ‖∇ W x‖ :=
        (norm_add_le _ _).trans (by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs])
      have ha := mul_le_mul_of_nonneg_left (hU_g x hx) (abs_nonneg a)
      have hb := mul_le_mul_of_nonneg_left (hW_g x hx) (abs_nonneg b)
      linarith
    · rw [dist_eq_norm, hg_eq x hx, hg_eq y hy, show (a • ∇ U x + b • ∇ W x) -
        (a • ∇ U y + b • ∇ W y) = a • (∇ U x - ∇ U y) + b • (∇ W x - ∇ W y) by module]
      have hu := hU_hg x hx y hy; have hw := hW_hg x hx y hy; rw [dist_eq_norm] at hu hw
      have h1 : ‖a • (∇ U x - ∇ U y) + b • (∇ W x - ∇ W y)‖ ≤
          |a| * ‖∇ U x - ∇ U y‖ + |b| * ‖∇ W x - ∇ W y‖ :=
        (norm_add_le _ _).trans (by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs])
      have ha := mul_le_mul_of_nonneg_left hu (abs_nonneg a)
      have hb := mul_le_mul_of_nonneg_left hw (abs_nonneg b)
      linarith
  obtain ⟨hA_diff, hA0, hA1, hA2, hA3⟩ := hcomb c₀ a₁ b₁
  obtain ⟨hB_diff, hB0, hB1, hB2, hB3⟩ := hcomb 0 a₂ b₂
  set MA := |c₀| + (|a₁| + |b₁| * Cws) * M₁; set LA := (|a₁| * Cu + |b₁| * Cwd) * M₁
  set GA := (|a₁| + |b₁|) * C1 * M₂; set MB := (|a₂| + |b₂| * Cws) * M₁
  set LB := (|a₂| * Cu + |b₂| * Cwd) * M₁; set GB := (|a₂| + |b₂|) * C1 * M₂
  obtain ⟨hF2, hf1, hf2, hf3, hf4⟩ := polar_frame_second_order_pointwise hα1
    (MA := MA) (LA := LA) (GA := GA) (HA := GA) (MB := MB) (LB := LB) (GB := GB) (HB := GB)
    (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity)
    hF_grad hA_diff
    (fun x hx ↦ (hB_diff x hx).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ by simp [U, W]))
    hA0 hA1 hA2 hA3
    (fun x hx ↦ by simpa only [zero_add, abs_zero] using hB0 x hx)
    (fun x hx y hy ↦ by simpa only [zero_add] using hB1 x hx y hy)
    (fun x hx ↦ by simpa only [zero_add] using hB2 x hx)
    (fun x hx y hy ↦ by simpa only [zero_add] using hB3 x hx y hy)
  have hPc_nn : 0 ≤ (4 : ℝ) ^ (1 - (α : ℝ)) := Real.rpow_nonneg (by norm_num) _
  have hPc1 : (1 : ℝ) ≤ Pc := by dsimp [Pc]; linarith
  have hK1 : 1 ≤ K := by
    dsimp [K]; linarith [abs_nonneg a₁, abs_nonneg b₁, abs_nonneg a₂, abs_nonneg b₂]
  have ha12 : |a₁| + |a₂| ≤ K := by dsimp [K]; linarith [abs_nonneg b₁, abs_nonneg b₂]
  have hb12 : |b₁| + |b₂| ≤ K := by dsimp [K]; linarith [abs_nonneg a₁, abs_nonneg a₂]
  have hab : |a₁| + |b₁| + |a₂| + |b₂| ≤ K := by dsimp [K]; linarith
  have hMAB1 : MA + MB ≤ (1 + Cws) * K * N₁ := by
    have : |c₀| ≤ K * |c₀| := le_mul_of_one_le_left (abs_nonneg _) hK1
    have h1 : |c₀| + (|a₁| + |a₂|) * M₁ + (|b₁| + |b₂|) * Cws * M₁ ≤
        K * |c₀| + K * M₁ + K * Cws * M₁ := by gcongr
    have : 0 ≤ Cws * K * |c₀| := by positivity
    calc MA + MB = |c₀| + (|a₁| + |a₂|) * M₁ + (|b₁| + |b₂|) * Cws * M₁ := by dsimp [MA, MB]; ring
      _ ≤ (1 + Cws) * K * N₁ := by dsimp [N₁, M₁]; linarith
  have hLAB : LA + LB ≤ (Cu + Cwd) * K * N₁ :=
    (show LA + LB = ((|a₁| + |a₂|) * Cu + (|b₁| + |b₂|) * Cwd) * M₁ by
      dsimp [LA, LB]; ring).trans_le
      ((by gcongr : ((|a₁| + |a₂|) * Cu + (|b₁| + |b₂|) * Cwd) * M₁ ≤
        (K * Cu + K * Cwd) * N₁).trans_eq (by ring))
  have hGAB : GA + GB ≤ C1 * K * N₂ :=
    (show GA + GB = (|a₁| + |b₁| + |a₂| + |b₂|) * C1 * M₂ by dsimp [GA, GB]; ring).trans_le
      ((by gcongr : (|a₁| + |b₁| + |a₂| + |b₂|) * C1 * M₂ ≤ K * C1 * N₂).trans_eq (by ring))
  have hN1_N2 : N₁ ≤ N₂ := by dsimp [N₂]; linarith [hM2]
  have hMAB2 : MA + MB ≤ (1 + Cws) * K * N₂ := hMAB1.trans (by gcongr)
  have hLAB2 : LA + LB ≤ (Cu + Cwd) * K * N₂ := hLAB.trans (by gcongr)
  have h12 : (12 : ℝ) ≤ Pc := by dsimp [Pc]; linarith
  refine ⟨hF2, fun x hx ↦ (hf1 x hx).trans ?_, fun x hx y hy ↦ (hf2 x hx y hy).trans ?_,
    fun x hx ↦ (hf3 x hx).trans ?_, fun x hx y hy ↦ (hf4 x hx y hy).trans ?_⟩
  · have hSc_1 : 1 + Cws ≤ Sc := by dsimp [Sc]; linarith
    have hnn : 0 ≤ (1 + Cws) * K * N₁ := by positivity
    calc 2 * (MA + MB) ≤ 4 * ((1 + Cws) * K * N₁) * 1 := by linarith
      _ ≤ 4 * (Sc * K * N₁) * Pc := by gcongr
      _ = M₀ * K * N₁ := by dsimp [M₀]; ring
  · refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _)
    have h34 : 3 * 4 ^ (1 - (α : ℝ)) ≤ Pc := by dsimp [Pc]; linarith
    have hSc_2 : Cu + Cwd + (1 + Cws) ≤ Sc := by dsimp [Sc]; linarith
    have ha : 3 * 4 ^ (1 - (α : ℝ)) * (MA + MB) ≤ Pc * ((1 + Cws) * K * N₁) := by gcongr
    have hb : LA + LB ≤ Pc * ((Cu + Cwd) * K * N₁) := (one_mul _).symm.trans_le (by gcongr)
    have hnn : 0 ≤ Pc * ((1 + Cws) * K * N₁) + Pc * ((Cu + Cwd) * K * N₁) := by positivity
    calc 2 * (LA + 3 * 4 ^ (1 - (α : ℝ)) * MA + LB + 3 * 4 ^ (1 - (α : ℝ)) * MB)
        ≤ 4 * (Pc * ((1 + Cws) * K * N₁) + Pc * ((Cu + Cwd) * K * N₁)) := by linarith
      _ = 4 * (Cu + Cwd + (1 + Cws)) * Pc * K * N₁ := by ring
      _ ≤ 4 * Sc * Pc * K * N₁ := by gcongr
  · have hSc_3 : 1 + Cws + C1 ≤ Sc := by dsimp [Sc]; linarith
    have ha : 12 * (MA + MB) ≤ Pc * ((1 + Cws) * K * N₂) := by gcongr
    have hb : GA + GB ≤ Pc * (C1 * K * N₂) := (one_mul _).symm.trans_le (by gcongr)
    have hnn : 0 ≤ Pc * ((1 + Cws) * K * N₂) + Pc * (C1 * K * N₂) := by positivity
    calc 2 * (12 * MA + GA + 12 * MB + GB)
        ≤ 4 * (Pc * ((1 + Cws) * K * N₂) + Pc * (C1 * K * N₂)) := by linarith
      _ = 4 * (1 + Cws + C1) * Pc * K * N₂ := by ring
      _ ≤ 4 * Sc * Pc * K * N₂ := by gcongr
  · refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _)
    have h404 : 404 * 4 ^ (1 - (α : ℝ)) ≤ Pc := by dsimp [Pc]; linarith
    have h134 : 1 + 3 * 4 ^ (1 - (α : ℝ)) ≤ Pc := by dsimp [Pc]; linarith
    have ha : (MA + MB) * (404 * 4 ^ (1 - (α : ℝ))) ≤ ((1 + Cws) * K * N₂) * Pc := by gcongr
    have hb : 12 * (LA + LB) ≤ Pc * ((Cu + Cwd) * K * N₂) := by gcongr
    have hc : (1 + 3 * 4 ^ (1 - (α : ℝ))) * (GA + GB) ≤ Pc * (C1 * K * N₂) := by gcongr
    calc 4 * (MA * (404 * 4 ^ (1 - (α : ℝ))) + 12 * LA + GA + 3 * 4 ^ (1 - (α : ℝ)) * GA +
            MB * (404 * 4 ^ (1 - (α : ℝ))) + 12 * LB + GB + 3 * 4 ^ (1 - (α : ℝ)) * GB)
        ≤ 4 * (((1 + Cws) * K * N₂) * Pc + Pc * ((Cu + Cwd) * K * N₂) + Pc * (C1 * K * N₂)) := by
          linarith
      _ = M₀ * K * N₂ := by dsimp [M₀, Sc]; ring

/-- Package pointwise derivative and increment bounds on `S` into `supNormOn` and
`c1`/`c2HolderSeminormOn` inequalities. -/
theorem c2_bounds_of_pointwise {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ≥0} {f : E → ℝ} {S : Set E} (hne : S.Nonempty)
    {M₁ H₁ M₂ H₂ : ℝ} (hH₁ : 0 ≤ H₁) (hH₂ : 0 ≤ H₂)
    (hf1 : ∀ x ∈ S, ‖fderiv ℝ f x‖ ≤ M₁)
    (hf2 : ∀ x ∈ S, ∀ y ∈ S, dist (fderiv ℝ f x) (fderiv ℝ f y) ≤ H₁ * dist x y ^ (α : ℝ))
    (hf3 : ∀ x ∈ S, ‖iteratedFDeriv ℝ 2 f x‖ ≤ M₂)
    (hf4 : ∀ x ∈ S, ∀ y ∈ S,
      dist (iteratedFDeriv ℝ 2 f x) (iteratedFDeriv ℝ 2 f y) ≤ H₂ * dist x y ^ (α : ℝ)) :
    supNormOn (fderiv ℝ f) S ≤ M₁ ∧ c1HolderSeminormOn α f S ≤ H₁ ∧
    supNormOn (iteratedFDeriv ℝ 2 f) S ≤ M₂ ∧ c2HolderSeminormOn α f S ≤ H₂ :=
  ⟨supNormOn_le hne hf1,
    (c1HolderSeminormOn_def _ _ _).trans_le (holderSeminormOn_le_of_dist_bound hH₁ hf2),
    supNormOn_le hne hf3,
    (c2HolderSeminormOn_def _ _ _).trans_le (holderSeminormOn_le_of_dist_bound hH₂ hf4)⟩

/-! ### Proposition 4.4 (Repaired) and Refutation of the Literal Printed Statement -/

/-- **Proposition 4.4** (`prop8`, lines 692–705 of `holder1906.tex`, repaired): sharp
`C^{2,α}` estimates on `A₁₂ = {1 < ‖x‖ < 2}` for the exterior Poisson integral
`u(x) = exteriorPoissonConv g ‖x‖ (arg x)` in terms of `g'` and `g''`. -/
theorem exteriorPoisson_c2_holder {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    ∃ C > 0, ∀ {g : ℝ → ℝ}, Function.Periodic g (2 * Real.pi) → ContDiff ℝ 2 g →
      IsPeriodicHolder α (deriv (deriv g)) →
      let u : ℂ → ℝ := fun x ↦ exteriorPoissonConv g ‖x‖ (Complex.arg x)
      let A₁₂ : Set ℂ := {x : ℂ | 1 < ‖x‖ ∧ ‖x‖ < 2}
      supNormOn (fderiv ℝ u) A₁₂ ≤
        C * (periodicSupNorm (deriv g) + periodicHolderSeminorm α (deriv g)) ∧
      c1HolderSeminormOn α u A₁₂ ≤
        C * (periodicSupNorm (deriv g) + periodicHolderSeminorm α (deriv g)) ∧
      supNormOn (iteratedFDeriv ℝ 2 u) A₁₂ ≤
        C * (periodicSupNorm (deriv g) + periodicHolderSeminorm α (deriv g) +
             periodicSupNorm (deriv (deriv g)) + periodicHolderSeminorm α (deriv (deriv g))) ∧
      c2HolderSeminormOn α u A₁₂ ≤
        C * (periodicSupNorm (deriv g) + periodicHolderSeminorm α (deriv g) +
             periodicSupNorm (deriv (deriv g)) + periodicHolderSeminorm α (deriv (deriv g))) := by
  obtain ⟨C0, hC0, hlin⟩ := linear_UW_polar_frame_c2 hα0 hα1
  refine ⟨C0 * 4, by positivity, fun {g} hper hg hd2_hol ↦ ?_⟩; dsimp only
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by decide)
  have hper_d := periodic_deriv_of_periodic hper (hg1.differentiable (by decide))
  have hd_c1 : ContDiff ℝ 1 (deriv g) := (contDiff_succ_iff_deriv.mp hg).2.2
  obtain ⟨_, hf1, hf2, hf3, hf4⟩ := hlin hper_d hd_c1 hd2_hol 0 0 (-Real.pi⁻¹) 1 0
    fun x hx ↦ by simpa using grad_exteriorPoisson_polar_frame hper hg1 hx.1
  have hne : exteriorUnitAnnulus.Nonempty := ⟨((3 / 2 : ℝ) : ℂ), by
    simp; norm_num⟩
  have hpi1 : Real.pi⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
  have hK : 1 + |(0 : ℝ)| + |-Real.pi⁻¹| + |(1 : ℝ)| + |(0 : ℝ)| ≤ 4 := by
    rw [abs_zero, abs_neg, abs_inv, abs_of_pos Real.pi_pos, abs_one]; linarith
  have hN1_nn : 0 ≤ periodicSupNorm (deriv g) + periodicHolderSeminorm α (deriv g) :=
    add_nonneg (periodicSupNorm_nonneg hper_d hd_c1.continuous)
      (periodicHolderSeminorm_nonneg α (deriv g))
  have hN2_nn : 0 ≤ periodicSupNorm (deriv g) + periodicHolderSeminorm α (deriv g) +
      periodicSupNorm (deriv (deriv g)) + periodicHolderSeminorm α (deriv (deriv g)) := by
    have hper_d2 := periodic_deriv_of_periodic hper_d (hd_c1.differentiable (by decide))
    linarith [periodicSupNorm_nonneg hper_d2 (hd_c1.continuous_deriv le_rfl),
      periodicHolderSeminorm_nonneg α (deriv (deriv g))]
  have hscale1 : C0 * (1 + |(0 : ℝ)| + |-Real.pi⁻¹| + |(1 : ℝ)| + |(0 : ℝ)|) *
      (|(0 : ℝ)| + periodicSupNorm (deriv g) + periodicHolderSeminorm α (deriv g)) ≤
      (C0 * 4) * (periodicSupNorm (deriv g) + periodicHolderSeminorm α (deriv g)) := by
    simp only [abs_zero, zero_add] at hK ⊢
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK hC0.le) hN1_nn
  have hscale2 : C0 * (1 + |(0 : ℝ)| + |-Real.pi⁻¹| + |(1 : ℝ)| + |(0 : ℝ)|) *
      (|(0 : ℝ)| + periodicSupNorm (deriv g) + periodicHolderSeminorm α (deriv g) +
        periodicSupNorm (deriv (deriv g)) + periodicHolderSeminorm α (deriv (deriv g))) ≤
      (C0 * 4) * (periodicSupNorm (deriv g) + periodicHolderSeminorm α (deriv g) +
        periodicSupNorm (deriv (deriv g)) + periodicHolderSeminorm α (deriv (deriv g))) := by
    simp only [abs_zero, zero_add] at hK ⊢
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK hC0.le) hN2_nn
  exact c2_bounds_of_pointwise hne (by positivity) (by positivity)
    (fun x hx ↦ (hf1 x hx).trans hscale1)
    (fun x hx y hy ↦ (hf2 x hx y hy).trans
      (mul_le_mul_of_nonneg_right hscale1 (Real.rpow_nonneg dist_nonneg _)))
    (fun x hx ↦ (hf3 x hx).trans hscale2)
    (fun x hx y hy ↦ (hf4 x hx y hy).trans
      (mul_le_mul_of_nonneg_right hscale2 (Real.rpow_nonneg dist_nonneg _)))

/-- Counterexample refuting the literal printed first-derivative bound of Proposition 4.4
(`prop8`, `holder1906.tex` line 694): for every `0 < α < 1`, there is no universal constant
`C > 0` such that `supNormOn (fderiv ℝ u) {1 < ‖x‖ < 2} ≤ C (‖g‖_∞ + [g]_{0,α})` holds for all
`2π`-periodic `g ∈ C^{2,α}_{per}`. -/
theorem exteriorPoisson_c1_without_deriv_false {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    ¬ ∃ C > 0, ∀ {g : ℝ → ℝ}, Function.Periodic g (2 * Real.pi) → ContDiff ℝ 2 g →
      IsPeriodicHolder α (deriv (deriv g)) →
      supNormOn (fderiv ℝ (fun x : ℂ ↦ exteriorPoissonConv g ‖x‖ (Complex.arg x)))
        {x : ℂ | 1 < ‖x‖ ∧ ‖x‖ < 2} ≤
        C * (periodicSupNorm g + periodicHolderSeminorm α g) := by
  rintro ⟨C, hC, hall⟩
  set δ : ℝ := (1 / 2) * Real.exp (-(50 * Real.pi ^ 3 * (C + 1)))
  have hδ_pos : 0 < δ := by positivity
  have hexp_lt : Real.exp (-(50 * Real.pi ^ 3 * (C + 1))) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  have hδ_lt_half : δ < 1 / 2 := by dsimp [δ]; linarith
  let g : ℝ → ℝ := fun τ ↦ Real.sqrt (δ ^ 2 + 2 * (1 - Real.cos τ))
  have hrad_pos : ∀ τ : ℝ, 0 < δ ^ 2 + 2 * (1 - Real.cos τ) := fun τ ↦ by
    have : 0 ≤ 1 - Real.cos τ := sub_nonneg.mpr (Real.cos_le_one τ)
    positivity
  have hper : Function.Periodic g (2 * Real.pi) := fun τ ↦ by
    simp [g, Real.cos_add_two_pi]
  have hg_smooth : ContDiff ℝ 3 g :=
    ContDiff.sqrt (by fun_prop) fun τ ↦ (hrad_pos τ).ne'
  have hg2 : ContDiff ℝ 2 g := hg_smooth.of_le (by norm_num)
  have hg1 : ContDiff ℝ 1 g := hg_smooth.of_le (by norm_num)
  have hd1_smooth : ContDiff ℝ 2 (deriv g) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (2 + 1) g from hg_smooth)).2.2
  have hd2_smooth : ContDiff ℝ 1 (deriv (deriv g)) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) (deriv g) from hd1_smooth)).2.2
  have hper_d1 := periodic_deriv_of_periodic hper (hg1.differentiable (by decide))
  have hper_d2 := periodic_deriv_of_periodic hper_d1 (hd1_smooth.differentiable (by decide))
  have hd2_hol : IsPeriodicHolder α (deriv (deriv g)) :=
    isPeriodicHolder_of_periodic_contDiff_one hα1.le hper_d2 hd2_smooth
  have hg_deriv : ∀ τ : ℝ, deriv g τ = Real.sin τ / g τ := fun τ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ δ ^ 2 + 2 * (1 - Real.cos s)) (2 * Real.sin τ) τ := by
      have hc := (((Real.hasDerivAt_cos τ).const_sub (1 : ℝ)).const_mul (2 : ℝ)).const_add (δ ^ 2)
      convert hc using 1; ring
    have hs := h1.sqrt (hrad_pos τ).ne'
    have hg_pos : 0 < g τ := Real.sqrt_pos.mpr (hrad_pos τ)
    exact hs.deriv.trans (by dsimp [g]; field_simp [hg_pos.ne'])
  have hg_le3 : ∀ τ : ℝ, |g τ| ≤ 3 := fun τ ↦ by
    rw [abs_of_pos (Real.sqrt_pos.mpr (hrad_pos τ))]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith [Real.neg_one_le_cos τ]⟩
  have hsup_le : periodicSupNorm g ≤ 3 := by
    rw [periodicSupNorm_def]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨τ, rfl⟩; exact hg_le3 τ
  have hd_le1 : ∀ τ : ℝ, |deriv g τ| ≤ 1 := fun τ ↦ by
    have hg_pos : 0 < g τ := Real.sqrt_pos.mpr (hrad_pos τ)
    rw [hg_deriv τ, abs_div, abs_of_pos hg_pos]
    refine div_le_one_of_le₀ ?_ hg_pos.le
    have hsin_sq : Real.sin τ ^ 2 ≤ (g τ) ^ 2 := by
      dsimp [g]; rw [Real.sq_sqrt (hrad_pos τ).le]
      have hsc := Real.sin_sq_add_cos_sq τ
      have h1c : 0 ≤ 1 - Real.cos τ := sub_nonneg.mpr (Real.cos_le_one τ)
      have h1p : 1 + Real.cos τ ≤ 2 := by linarith [Real.cos_le_one τ]
      nlinarith
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsin_sq hg_pos.le)
  have hhol_le : periodicHolderSeminorm α g ≤ 6 := by
    have hlip : LipschitzWith 1 g :=
      lipschitzWith_of_nnNorm_deriv_le (hg1.differentiable (by decide)) fun τ ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_one]
        exact hd_le1 τ
    have hsub := holderWith_of_dist_bound (f := g) (M := 6) (by norm_num) fun x y ↦ by
      by_cases hle1 : dist x y ≤ 1
      · have h1 : dist (g x) (g y) ≤ dist x y := by simpa using hlip.dist_le_mul x y
        have hrpow : dist x y ≤ dist x y ^ (α : ℝ) := by
          rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with hd0 | hdpos
          · rw [← hd0]; exact Real.rpow_nonneg le_rfl _
          · simpa using Real.rpow_le_rpow_of_exponent_ge hdpos hle1 hα1.le
        linarith [Real.rpow_nonneg (dist_nonneg (x := x) (y := y)) (α : ℝ)]
      · push Not at hle1
        have h1 : dist (g x) (g y) ≤ 6 := by
          rw [Real.dist_eq]; exact (abs_sub _ _).trans (by linarith [hg_le3 x, hg_le3 y])
        have hrpow : (1 : ℝ) ≤ dist x y ^ (α : ℝ) := Real.one_le_rpow hle1.le (NNReal.coe_nonneg α)
        nlinarith
    rw [periodicHolderSeminorm_def]
    have hcoe : nnHolderNorm α g ≤ (6 : ℝ).toNNReal :=
      ENNReal.coe_le_coe.mp (coe_nnHolderNorm_le_eHolderNorm.trans hsub.eHolderNorm_le)
    exact (NNReal.coe_le_coe.mpr hcoe).trans_eq (Real.coe_toNNReal 6 (by norm_num))
  let r : ℝ := 1 + δ
  let x₀ : ℂ := (r : ℂ)
  have hr_gt1 : 1 < r := by dsimp [r]; linarith
  have hr_lt2 : r < 2 := by dsimp [r]; linarith
  have hx₀_mem : x₀ ∈ exteriorUnitAnnulus := by
    simp only [x₀, mem_exteriorUnitAnnulus_iff, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ r)]
    exact ⟨hr_gt1, hr_lt2⟩
  let u : ℂ → ℝ := fun x ↦ exteriorPoissonConv g ‖x‖ (Complex.arg x)
  obtain ⟨Cu, _, hbdd_u⟩ := exteriorPoisson_c2_holder hα0 hα1
  have hu_bdd : BddAbove ((fun x ↦ ‖fderiv ℝ u x‖) '' exteriorUnitAnnulus) := by
    obtain ⟨_, hf1, _, _, _⟩ := linear_UW_polar_frame_c2 hα0 hα1 |>.choose_spec.2
      hper_d1 (hd1_smooth.of_le (by simp)) hd2_hol 0 0 (-Real.pi⁻¹) 1 0
      (F := u) (fun x hx ↦ by simpa [u] using grad_exteriorPoisson_polar_frame hper hg1 hx.1)
    exact ⟨_, Set.forall_mem_image.mpr hf1⟩
  have harg_x₀ : Complex.arg x₀ = 0 := Complex.arg_ofReal_of_nonneg (by positivity)
  have hnorm_x₀ : ‖x₀‖ = r := by
    simp [x₀, Real.norm_of_nonneg (by positivity : 0 ≤ r)]
  have hgrad_x₀ := grad_exteriorPoisson_polar_frame hper hg1 (x := x₀)
    (by rw [hnorm_x₀]; exact hr_gt1)
  have hre_x₀ : fderiv ℝ u x₀ 1 =
      -Real.pi⁻¹ * exteriorConjugateConv (deriv g) r 0 * r⁻¹ := by
    rw [fderiv_apply_one_eq_gradient_re, show ∇ u x₀ = _ from hgrad_x₀,
      exteriorConjugateConvComplex_def, hnorm_x₀, harg_x₀]
    simp only [x₀, Complex.real_smul, Complex.add_re, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero,
      one_mul, zero_mul, add_zero]
    field_simp [(zero_lt_one.trans hr_gt1).ne']
  let F : ℝ → ℝ := fun τ ↦ deriv g τ * conjugatePoissonKernel r τ
  have hF_cont : Continuous F := by
    dsimp [F]; refine (hg1.continuous_deriv le_rfl).mul ?_
    rw [show conjugatePoissonKernel r = fun τ ↦ r * Real.sin τ / (r ^ 2 + 1 - 2 * r * Real.cos τ)
      from funext (conjugatePoissonKernel_def r)]
    exact Continuous.div (by fun_prop) (by fun_prop)
      fun τ ↦ (poisson_denom_pos (zero_le_one.trans hr_gt1.le) hr_gt1.ne' τ).ne'
  have hF_nonneg : ∀ τ : ℝ, 0 ≤ F τ := fun τ ↦ by
    dsimp [F]; rw [hg_deriv τ, conjugatePoissonKernel_def]
    have hg_pos : 0 < g τ := Real.sqrt_pos.mpr (hrad_pos τ)
    have hden_pos : 0 < r ^ 2 + 1 - 2 * r * Real.cos τ :=
      poisson_denom_pos (zero_le_one.trans hr_gt1.le) hr_gt1.ne' τ
    have hnum : (Real.sin τ / g τ) * (r * Real.sin τ / (r ^ 2 + 1 - 2 * r * Real.cos τ)) =
        (r * Real.sin τ ^ 2) / (g τ * (r ^ 2 + 1 - 2 * r * Real.cos τ)) := by
      field_simp [hg_pos.ne', hden_pos.ne']
    rw [hnum]; positivity
  have hint_sub : ∫ τ in δ..(1 / 2 : ℝ), F τ ≤ exteriorConjugateConv (deriv g) r 0 := by
    rw [exteriorConjugateConv_def]
    have hcongr : (∫ τ in (-Real.pi)..Real.pi, deriv g (τ + 0) * conjugatePoissonKernel r τ) =
        ∫ τ in (-Real.pi)..Real.pi, F τ :=
      intervalIntegral.integral_congr fun τ _ ↦ by simp [F]
    rw [hcongr]
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hF_cont.intervalIntegrable (μ := volume) (-Real.pi) δ)
      (hF_cont.intervalIntegrable (μ := volume) δ Real.pi)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hF_cont.intervalIntegrable (μ := volume) δ (1 / 2))
      (hF_cont.intervalIntegrable (μ := volume) (1 / 2) Real.pi)
    have hnn1 : 0 ≤ ∫ τ in (-Real.pi)..δ, F τ :=
      intervalIntegral.integral_nonneg (μ := volume) (by linarith [Real.pi_pos])
        fun τ _ ↦ hF_nonneg τ
    have hnn3 : 0 ≤ ∫ τ in (1 / 2 : ℝ)..Real.pi, F τ :=
      intervalIntegral.integral_nonneg (μ := volume) (by linarith [Real.two_le_pi])
        fun τ _ ↦ hF_nonneg τ
    linarith
  have hint_low : (2 / (3 * Real.pi ^ 2)) * (50 * Real.pi ^ 3 * (C + 1)) ≤
      ∫ τ in δ..(1 / 2 : ℝ), F τ := by
    have hinv_int : IntervalIntegrable (fun τ : ℝ ↦ (2 / (3 * Real.pi ^ 2)) * τ⁻¹)
        volume δ (1 / 2) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hδ_lt_half.le]
      exact continuousOn_const.mul (continuousOn_inv₀.mono fun τ hτ ↦ (hδ_pos.trans_le hτ.1).ne')
    have hmono := intervalIntegral.integral_mono_on hδ_lt_half.le hinv_int
      (hF_cont.intervalIntegrable δ (1 / 2)) fun τ hτ ↦ by
        have hτ_pos : 0 < τ := hδ_pos.trans_le hτ.1
        have hτ_pi : |τ| ≤ Real.pi / 2 := by
          rw [abs_of_pos hτ_pos]; linarith [hτ.2, Real.two_le_pi]
        have hj := Real.mul_abs_le_abs_sin hτ_pi
        rw [abs_of_pos hτ_pos] at hj
        have hsin_sq : (4 / Real.pi ^ 2) * τ ^ 2 ≤ Real.sin τ ^ 2 := by
          have hsq := pow_le_pow_left₀ (by positivity) hj 2
          rwa [sq_abs, mul_pow, show (2 / Real.pi) ^ 2 = 4 / Real.pi ^ 2 by ring] at hsq
        have hcos := one_sub_cos_le τ
        have hg_up : g τ ≤ 2 * τ := by
          dsimp [g]; refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
          have hδ_sq : δ ^ 2 ≤ τ ^ 2 := pow_le_pow_left₀ hδ_pos.le hτ.1 2
          nlinarith
        have hden_up : r ^ 2 + 1 - 2 * r * Real.cos τ ≤ 3 * τ ^ 2 := by
          rw [poisson_denom_eq]
          have hr_sub : (r - 1) ^ 2 = δ ^ 2 := by dsimp [r]; ring
          have hδ_sq : δ ^ 2 ≤ τ ^ 2 := pow_le_pow_left₀ hδ_pos.le hτ.1 2
          have h1c : 0 ≤ 1 - Real.cos τ := sub_nonneg.mpr (Real.cos_le_one τ)
          nlinarith
        have hg_pos : 0 < g τ := Real.sqrt_pos.mpr (hrad_pos τ)
        have hden_pos : 0 < r ^ 2 + 1 - 2 * r * Real.cos τ :=
          poisson_denom_pos (zero_le_one.trans hr_gt1.le) hr_gt1.ne' τ
        dsimp [F]; rw [hg_deriv τ, conjugatePoissonKernel_def]
        calc (2 / (3 * Real.pi ^ 2)) * τ⁻¹
            = (1 * ((4 / Real.pi ^ 2) * τ ^ 2)) / ((2 * τ) * (3 * τ ^ 2)) := by
                field_simp [hτ_pos.ne', Real.pi_ne_zero]; ring
          _ ≤ (r * Real.sin τ ^ 2) / (g τ * (r ^ 2 + 1 - 2 * r * Real.cos τ)) :=
              div_le_div₀ (by positivity)
                (mul_le_mul hr_gt1.le hsin_sq (by positivity) (by positivity))
                (mul_pos hg_pos hden_pos)
                (mul_le_mul hg_up hden_up hden_pos.le (by positivity))
          _ = (Real.sin τ / g τ) * (r * Real.sin τ / (r ^ 2 + 1 - 2 * r * Real.cos τ)) := by
              field_simp [hg_pos.ne', hden_pos.ne']
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hδ_pos (by norm_num)] at hmono
    have hlog_eq : Real.log ((1 / 2 : ℝ) / δ) = 50 * Real.pi ^ 3 * (C + 1) := by
      have hdiv : (1 / 2 : ℝ) / δ = Real.exp (50 * Real.pi ^ 3 * (C + 1)) := by
        dsimp [δ]; rw [Real.exp_neg]; field_simp [(Real.exp_pos _).ne']
      rw [hdiv, Real.log_exp]
    rwa [hlog_eq] at hmono
  have hconv_low := hint_low.trans hint_sub
  have hconv_nn : 0 ≤ exteriorConjugateConv (deriv g) r 0 :=
    (by positivity : 0 ≤ (2 / (3 * Real.pi ^ 2)) * (50 * Real.pi ^ 3 * (C + 1))).trans hconv_low
  have hr_inv : (2 / 3 : ℝ) ≤ r⁻¹ := by
    rw [le_inv_comm₀ (by positivity) (zero_lt_one.trans hr_gt1)]; dsimp [r]; linarith
  have hfd_low : (200 / 9) * (C + 1) ≤ ‖fderiv ℝ u x₀‖ := by
    have hop : |fderiv ℝ u x₀ 1| ≤ ‖fderiv ℝ u x₀‖ := by
      simpa using (fderiv ℝ u x₀).le_opNorm (1 : ℂ)
    rw [hre_x₀, abs_mul, abs_mul, abs_neg, abs_inv, abs_of_pos Real.pi_pos,
      abs_of_nonneg hconv_nn, abs_of_pos (inv_pos.mpr (zero_lt_one.trans hr_gt1))] at hop
    calc (200 / 9) * (C + 1)
        = Real.pi⁻¹ * ((2 / (3 * Real.pi ^ 2)) * (50 * Real.pi ^ 3 * (C + 1))) * (2 / 3) := by
            field_simp [Real.pi_ne_zero]; ring
      _ ≤ Real.pi⁻¹ * exteriorConjugateConv (deriv g) r 0 * r⁻¹ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hconv_low (by positivity)) hr_inv
            (by positivity) (by positivity)
      _ ≤ ‖fderiv ℝ u x₀‖ := hop
  have hsup_u_ge : ‖fderiv ℝ u x₀‖ ≤ supNormOn (fderiv ℝ u) exteriorUnitAnnulus :=
    norm_le_supNormOn hu_bdd hx₀_mem
  have hclaim := hall hper hg2 hd2_hol
  have hrhs : C * (periodicSupNorm g + periodicHolderSeminorm α g) ≤ 9 * C := by
    have : periodicSupNorm g + periodicHolderSeminorm α g ≤ 9 := by linarith
    nlinarith
  change supNormOn (fderiv ℝ u) exteriorUnitAnnulus ≤ _ at hclaim
  linarith

/-! ### Proposition 4.5: Unit-Circle Logarithmic Single-Layer Potential -/

/-- Pointwise `C^{2,α}` bounds on `exteriorUnitAnnulus` for the unit-circle logarithmic
single-layer potential `w(x) = ∫_{-π}^{π} g(τ) log ‖e^{iτ} - x‖ dτ`. -/
theorem unitCircle_singleLayer_c2_pointwise {α : ℝ≥0} (hα0 : 0 < (α : ℝ))
    (hα1 : (α : ℝ) < 1) :
    ∃ C > 0, ∀ {g : ℝ → ℝ}, Function.Periodic g (2 * Real.pi) → ContDiff ℝ 1 g →
      IsPeriodicHolder α (deriv g) →
      let w : ℂ → ℝ := fun x ↦
        ∫ τ in (-Real.pi)..Real.pi, g τ * Real.log ‖Complex.exp (Complex.I * τ) - x‖
      let N₁ : ℝ := periodicSupNorm g + periodicHolderSeminorm α g
      let N₂ : ℝ := N₁ + periodicSupNorm (deriv g) + periodicHolderSeminorm α (deriv g)
      (∀ x ∈ exteriorUnitAnnulus, DifferentiableAt ℝ w x) ∧
      (∀ x ∈ exteriorUnitAnnulus, DifferentiableAt ℝ (fderiv ℝ w) x) ∧
      (∀ x ∈ exteriorUnitAnnulus, ‖fderiv ℝ w x‖ ≤ C * N₁) ∧
      (∀ x ∈ exteriorUnitAnnulus, ∀ y ∈ exteriorUnitAnnulus,
        dist (fderiv ℝ w x) (fderiv ℝ w y) ≤ C * N₁ * dist x y ^ (α : ℝ)) ∧
      (∀ x ∈ exteriorUnitAnnulus, ‖iteratedFDeriv ℝ 2 w x‖ ≤ C * N₂) ∧
      (∀ x ∈ exteriorUnitAnnulus, ∀ y ∈ exteriorUnitAnnulus,
        dist (iteratedFDeriv ℝ 2 w x) (iteratedFDeriv ℝ 2 w y) ≤ C * N₂ * dist x y ^ (α : ℝ)) := by
  obtain ⟨C0, hC0, hlin⟩ := linear_UW_polar_frame_c2 hα0 hα1
  refine ⟨C0 * (2 + Real.pi) * (1 + Real.pi), by positivity, fun {g} hper hg hd_hol ↦ ?_⟩
  let w : ℂ → ℝ := fun x ↦
    ∫ τ in (-Real.pi)..Real.pi, g τ * Real.log ‖Complex.exp (Complex.I * τ) - x‖
  have hw_eq : w = fun x ↦ -Real.pi * diskNeumannIntegral g x := by
    ext x; dsimp only [w]; rw [diskNeumannIntegral_def]
    have hpi : -Real.pi * (-(Real.pi)⁻¹) = 1 := by field_simp [Real.pi_ne_zero]
    rw [show (∫ τ in (-Real.pi)..Real.pi, g τ * Real.log ‖Complex.exp (Complex.I * τ) - x‖) =
        ∫ τ in (-Real.pi)..Real.pi, Real.log ‖x - Complex.exp (Complex.I * τ)‖ * g τ from
        intervalIntegral.integral_congr fun τ _ ↦ by rw [norm_sub_rev, mul_comm],
      ← mul_assoc, hpi, one_mul]
  have hw_diff : ∀ x ∈ exteriorUnitAnnulus, DifferentiableAt ℝ w x := fun x hx ↦ by
    rw [hw_eq]
    exact (hasGradientAt_diskNeumannIntegral_ext hg.continuous hx.1).differentiableAt.const_mul _
  have hw_grad : ∀ x ∈ exteriorUnitAnnulus, ∇ w x =
      (2⁻¹ * (∫ τ in (-Real.pi)..Real.pi, g τ) +
        (-Real.pi) * exteriorPoissonConv g ‖x‖ (Complex.arg x) +
        0 * exteriorConjugateConvComplex g x) • ((‖x‖ ^ 2)⁻¹ • x) +
      (0 * exteriorPoissonConv g ‖x‖ (Complex.arg x) +
        (-1) * exteriorConjugateConvComplex g x) • ((‖x‖ ^ 2)⁻¹ • (Complex.I * x)) :=
    fun x hx ↦ by
      have hr0 : 0 < ‖x‖ := zero_lt_one.trans hx.1
      obtain ⟨hexp1, hexp2⟩ := exp_arg_eq_inv_norm_mul hr0
      have hdiff_d := (hasGradientAt_diskNeumannIntegral_ext hg.continuous hx.1).differentiableAt
      rw [hw_eq, gradient,
        show fderiv ℝ (fun z ↦ -Real.pi * diskNeumannIntegral g z) x =
          (-Real.pi) • fderiv ℝ (diskNeumannIntegral g) x from fderiv_const_mul hdiff_d (-Real.pi),
        map_smul]
      change (-Real.pi) • ∇ (diskNeumannIntegral g) x = _
      conv_lhs => arg 2; rw [polar_decomp_complex x]
      rw [exterior_relation_formula_neumann hg.continuous hx.1 (Complex.arg x),
        diskConjugateIntegral_eq_inv_pi_mul_exteriorConjugateConv hper ‖x‖ (Complex.arg x),
        ← exteriorPoissonConv_eq_diskDirichletIntegral g ‖x‖ (Complex.arg x),
        exteriorConjugateConvComplex_def, hexp1, hexp2]
      simp only [Complex.real_smul, zero_mul, add_zero, zero_add]; push_cast
      field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.ofReal_ne_zero.mpr hr0.ne']
      ring
  obtain ⟨hw2, hf1, hf2, hf3, hf4⟩ := hlin hper hg hd_hol
    (2⁻¹ * (∫ τ in (-Real.pi)..Real.pi, g τ)) (-Real.pi) 0 0 (-1) hw_grad
  set c₀ := |2⁻¹ * (∫ τ in (-Real.pi)..Real.pi, g τ)|
  have hper_d := periodic_deriv_of_periodic hper (hg.differentiable (by decide))
  have hc0 : c₀ ≤ Real.pi * (periodicSupNorm g + periodicHolderSeminorm α g) := by
    have h1 := intervalIntegral.abs_integral_le_integral_abs
      (μ := volume) (a := -Real.pi) (b := Real.pi) (f := g) (by linarith [Real.pi_pos])
    have h2 : (∫ τ in (-Real.pi)..Real.pi, |g τ|) ≤
        ∫ _ in (-Real.pi)..Real.pi, (periodicSupNorm g + periodicHolderSeminorm α g) :=
      intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
        (hg.continuous.abs.intervalIntegrable _ _) intervalIntegrable_const fun τ _ ↦
        (abs_le_periodicSupNorm hper hg.continuous τ).trans
          (by linarith [periodicHolderSeminorm_nonneg α g])
    simp only [intervalIntegral.integral_const, smul_eq_mul] at h2
    dsimp [c₀]; rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2⁻¹)]
    calc 2⁻¹ * |∫ τ in (-Real.pi)..Real.pi, g τ|
        ≤ 2⁻¹ * ((Real.pi - -Real.pi) * (periodicSupNorm g + periodicHolderSeminorm α g)) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
      _ = Real.pi * (periodicSupNorm g + periodicHolderSeminorm α g) := by ring
  have hc0_2 : c₀ ≤ Real.pi * (periodicSupNorm g + periodicHolderSeminorm α g +
      periodicSupNorm (deriv g) + periodicHolderSeminorm α (deriv g)) :=
    hc0.trans (mul_le_mul_of_nonneg_left (by
      linarith [periodicSupNorm_nonneg hper_d (hg.continuous_deriv le_rfl),
        periodicHolderSeminorm_nonneg α (deriv g)]) Real.pi_pos.le)
  have hK : 1 + |-Real.pi| + |(0 : ℝ)| + |(0 : ℝ)| + |(-1 : ℝ)| = 2 + Real.pi := by
    rw [abs_neg, abs_of_pos Real.pi_pos, abs_zero, abs_neg, abs_one]; ring
  have hsc1 : C0 * (1 + |-Real.pi| + |(0 : ℝ)| + |(0 : ℝ)| + |(-1 : ℝ)|) *
      (c₀ + periodicSupNorm g + periodicHolderSeminorm α g) ≤
      C0 * (2 + Real.pi) * (1 + Real.pi) *
        (periodicSupNorm g + periodicHolderSeminorm α g) := by
    rw [hK]
    have hsum : c₀ + periodicSupNorm g + periodicHolderSeminorm α g ≤
        (1 + Real.pi) * (periodicSupNorm g + periodicHolderSeminorm α g) := by linarith
    calc C0 * (2 + Real.pi) * (c₀ + periodicSupNorm g + periodicHolderSeminorm α g)
        ≤ C0 * (2 + Real.pi) *
            ((1 + Real.pi) * (periodicSupNorm g + periodicHolderSeminorm α g)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = C0 * (2 + Real.pi) * (1 + Real.pi) *
            (periodicSupNorm g + periodicHolderSeminorm α g) := by ring
  have hsc2 : C0 * (1 + |-Real.pi| + |(0 : ℝ)| + |(0 : ℝ)| + |(-1 : ℝ)|) *
      (c₀ + periodicSupNorm g + periodicHolderSeminorm α g +
        periodicSupNorm (deriv g) + periodicHolderSeminorm α (deriv g)) ≤
      C0 * (2 + Real.pi) * (1 + Real.pi) *
        (periodicSupNorm g + periodicHolderSeminorm α g +
          periodicSupNorm (deriv g) + periodicHolderSeminorm α (deriv g)) := by
    rw [hK]
    have hsum : c₀ + periodicSupNorm g + periodicHolderSeminorm α g +
        periodicSupNorm (deriv g) + periodicHolderSeminorm α (deriv g) ≤
        (1 + Real.pi) * (periodicSupNorm g + periodicHolderSeminorm α g +
          periodicSupNorm (deriv g) + periodicHolderSeminorm α (deriv g)) := by linarith
    calc C0 * (2 + Real.pi) * (c₀ + periodicSupNorm g + periodicHolderSeminorm α g +
            periodicSupNorm (deriv g) + periodicHolderSeminorm α (deriv g))
        ≤ C0 * (2 + Real.pi) * ((1 + Real.pi) *
            (periodicSupNorm g + periodicHolderSeminorm α g +
              periodicSupNorm (deriv g) + periodicHolderSeminorm α (deriv g))) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = C0 * (2 + Real.pi) * (1 + Real.pi) *
            (periodicSupNorm g + periodicHolderSeminorm α g +
              periodicSupNorm (deriv g) + periodicHolderSeminorm α (deriv g)) := by ring
  dsimp only
  refine ⟨hw_diff, hw2, fun x hx ↦ (hf1 x hx).trans hsc1,
    fun x hx y hy ↦ (hf2 x hx y hy).trans
      (mul_le_mul_of_nonneg_right hsc1 (Real.rpow_nonneg dist_nonneg _)),
    fun x hx ↦ (hf3 x hx).trans hsc2,
    fun x hx y hy ↦ (hf4 x hx y hy).trans
      (mul_le_mul_of_nonneg_right hsc2 (Real.rpow_nonneg dist_nonneg _))⟩

/-- **Proposition 4.5** (`prop9`, lines 707–719 of `holder1906.tex`): `C^{2,α}` estimates on
`A₁₂ = {1 < ‖x‖ < 2}` for the unit-circle logarithmic single-layer potential
`w(x) = ∫_{-π}^{π} g(τ) log ‖e^{iτ} - x‖ dτ`. -/
theorem unitCircle_singleLayer_c2_holder {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    ∃ C > 0, ∀ {g : ℝ → ℝ}, Function.Periodic g (2 * Real.pi) → ContDiff ℝ 1 g →
      IsPeriodicHolder α (deriv g) →
      let w : ℂ → ℝ := fun x ↦
        ∫ τ in (-Real.pi)..Real.pi, g τ * Real.log ‖Complex.exp (Complex.I * τ) - x‖
      let A₁₂ : Set ℂ := {x : ℂ | 1 < ‖x‖ ∧ ‖x‖ < 2}
      supNormOn (fderiv ℝ w) A₁₂ ≤
        C * (periodicSupNorm g + periodicHolderSeminorm α g) ∧
      c1HolderSeminormOn α w A₁₂ ≤
        C * (periodicSupNorm g + periodicHolderSeminorm α g) ∧
      supNormOn (iteratedFDeriv ℝ 2 w) A₁₂ ≤
        C * (periodicSupNorm g + periodicHolderSeminorm α g +
             periodicSupNorm (deriv g) + periodicHolderSeminorm α (deriv g)) ∧
      c2HolderSeminormOn α w A₁₂ ≤
        C * (periodicSupNorm g + periodicHolderSeminorm α g +
             periodicSupNorm (deriv g) + periodicHolderSeminorm α (deriv g)) := by
  obtain ⟨C0, hC0, hpt⟩ := unitCircle_singleLayer_c2_pointwise hα0 hα1
  refine ⟨C0, hC0, fun {g} hper hg hd_hol ↦ ?_⟩; dsimp only
  obtain ⟨_, _, hf1, hf2, hf3, hf4⟩ := hpt hper hg hd_hol
  have hne : exteriorUnitAnnulus.Nonempty := ⟨((3 / 2 : ℝ) : ℂ), by
    simp; norm_num⟩
  have hper_d := periodic_deriv_of_periodic hper (hg.differentiable (by decide))
  have hN1 : 0 ≤ periodicSupNorm g + periodicHolderSeminorm α g :=
    add_nonneg (periodicSupNorm_nonneg hper hg.continuous) (periodicHolderSeminorm_nonneg α g)
  have hN2 : 0 ≤ periodicSupNorm g + periodicHolderSeminorm α g +
      periodicSupNorm (deriv g) + periodicHolderSeminorm α (deriv g) := by
    linarith [periodicSupNorm_nonneg hper_d (hg.continuous_deriv le_rfl),
      periodicHolderSeminorm_nonneg α (deriv g)]
  exact c2_bounds_of_pointwise hne (by positivity) (by positivity) hf1 hf2 hf3 hf4

/-- Pointwise `C^{2,α}` bounds for `z ↦ log ‖z‖` on `exteriorUnitAnnulus`. -/
theorem log_norm_annulus_c2_bounds {α : ℝ≥0} (hα1 : (α : ℝ) < 1) :
    ∃ M₁ H₁ M₂ H₂ : ℝ, 0 ≤ M₁ ∧ 0 ≤ H₁ ∧ 0 ≤ M₂ ∧ 0 ≤ H₂ ∧
      let v₀ : ℂ → ℝ := fun z ↦ Real.log ‖z‖
      (∀ z ∈ exteriorUnitAnnulus, DifferentiableAt ℝ v₀ z) ∧
      (∀ z ∈ exteriorUnitAnnulus, DifferentiableAt ℝ (fderiv ℝ v₀) z) ∧
      (∀ z ∈ exteriorUnitAnnulus, ‖fderiv ℝ v₀ z‖ ≤ M₁) ∧
      (∀ z₁ ∈ exteriorUnitAnnulus, ∀ z₂ ∈ exteriorUnitAnnulus,
        dist (fderiv ℝ v₀ z₁) (fderiv ℝ v₀ z₂) ≤ H₁ * dist z₁ z₂ ^ (α : ℝ)) ∧
      (∀ z ∈ exteriorUnitAnnulus, ‖iteratedFDeriv ℝ 2 v₀ z‖ ≤ M₂) ∧
      (∀ z₁ ∈ exteriorUnitAnnulus, ∀ z₂ ∈ exteriorUnitAnnulus,
        dist (iteratedFDeriv ℝ 2 v₀ z₁) (iteratedFDeriv ℝ 2 v₀ z₂) ≤
          H₂ * dist z₁ z₂ ^ (α : ℝ)) := by
  have hgrad : ∀ z ∈ exteriorUnitAnnulus,
      ∇ (fun w : ℂ ↦ Real.log ‖w‖) z =
        (1 : ℝ) • ((‖z‖ ^ 2)⁻¹ • z) + (0 : ℝ) • ((‖z‖ ^ 2)⁻¹ • (Complex.I * z)) := fun z hz ↦ by
    have hg := (hasGradientAt_log_norm_sub (y := (0 : ℂ))
      (norm_ne_zero_iff.mp (by linarith [hz.1]))).gradient
    simp only [sub_zero] at hg; rw [hg]; simp
  obtain ⟨hv2, hf1, hf2, hf3, hf4⟩ := polar_frame_second_order_pointwise hα1
    zero_le_one le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
    hgrad (fun z _ ↦ differentiableAt_const _) (fun z _ ↦ differentiableAt_const _)
    (fun z _ ↦ by simp) (fun z _ w _ ↦ by simp)
    (fun z _ ↦ by simp [gradient]) (fun z _ w _ ↦ by simp [gradient])
    (fun z _ ↦ by simp) (fun z _ w _ ↦ by simp)
    (fun z _ ↦ by simp [gradient]) (fun z _ w _ ↦ by simp [gradient])
  refine ⟨_, _, _, _, by positivity, by positivity, by positivity, by positivity,
    fun z hz ↦ (hasGradientAt_log_norm_sub (y := (0 : ℂ))
      (norm_ne_zero_iff.mp (by linarith [hz.1]))).differentiableAt.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ by simp), hv2, hf1, hf2, hf3, hf4⟩

end Papers.arxiv_1906_09110

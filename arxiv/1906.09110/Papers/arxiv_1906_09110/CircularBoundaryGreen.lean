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

public import Papers.arxiv_1906_09110.UnitCircleLayerHolder
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.Gradient

/-!
# Rescaled Circular Single-Layer and Neumann Green Boundary Estimates

This module formalizes Propositions 5.5 and 5.6 (`prop10`, `prop11`, lines 959–984 of
`holder1906.tex`) of Cañulef-Aguilar and Henao (`arXiv:1906.09110`), proving sharp rescaled
`C^{2,α}` estimates on exterior collars `B(0, R + d) \ \overline{B(0, R)}` (`0 < d ≤ R`) for
boundary data `g ∈ C^{1,α}(∂B_R)` represented intrinsically on the circle via `IsCircleC1Holder`
and `circleArcDeriv`, together with Kelvin symmetry `G_N(x^*, y) = G_N(x, y)` of the circular
Neumann Green's function. All results are proved unconditionally under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1906_09110.circle_singleLayer_rescaled_bounds`: rescaled `C^{2,α}` bounds on
  `B(0, R + d) \ \overline{B(0, R)}` for the circular logarithmic single-layer potential
  (Proposition 5.5, `prop10`).
* `Papers.arxiv_1906_09110.circle_neumann_green_bounds`: rescaled `C^{2,α}` bounds on
  `B(0, R + d) \ \overline{B(0, R)}` for the circular Neumann Green layer potential
  (Proposition 5.6, `prop11`).
* `Papers.arxiv_1906_09110.neumannGreenKernel_sphereInversion_left`: Kelvin symmetry
  `G_N(x^*, y) = G_N(x, y)` for `x ≠ 0`.

## Source correspondence

* Section 5.2, Proposition 5.5 (`prop10`, lines 959–969) and Proposition 5.6 (`prop11`,
  lines 971–984).
-/

public section

noncomputable section

namespace Papers.arxiv_1906_09110

open Complex Filter InnerProductSpace MeasureTheory Metric Real Set
open scoped Gradient Interval NNReal Topology

/-! ### Intrinsic `IsCircleC1Holder` and `circleArcDeriv` Properties -/

private lemma exp_I_two_pi : Complex.exp (Complex.I * (2 * Real.pi)) = 1 := by
  rw [mul_comm]; exact Complex.exp_two_pi_mul_I

/-- `annulusSet z r₁ r₂` is an open set in `ℝ²`. -/
theorem isOpen_annulusSet_plane (z : EuclideanSpace ℝ (Fin 2)) (r₁ r₂ : ℝ) :
    IsOpen (annulusSet z r₁ r₂) := by
  rw [annulusSet_def]
  exact Metric.isOpen_ball.sdiff Metric.isClosed_closedBall

/-- `annulusSet z r₁ r₂` is nonempty whenever `0 ≤ r₁ < r₂`. -/
theorem nonempty_annulusSet_plane {z : EuclideanSpace ℝ (Fin 2)} {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hlt : r₁ < r₂) :
    (annulusSet z r₁ r₂).Nonempty := by
  refine ⟨z + ((r₁ + r₂) / 2) • !₂[1, 0], ?_⟩
  rw [mem_annulusSet_iff, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg (by linarith)]
  have hunit : ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
  rw [hunit, mul_one]; constructor <;> linarith

/-- `circleParam z R τ` lies on `Metric.sphere z R` when `0 ≤ R`. -/
theorem circleParam_mem_sphere (z : EuclideanSpace ℝ (Fin 2)) {R : ℝ} (hR : 0 ≤ R) (τ : ℝ) :
    circleParam z R τ ∈ Metric.sphere z R := by
  rw [circleParam_def, Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left,
    LinearIsometryEquiv.norm_map, norm_polar_mul_exp hR τ]

/-- Every point on `Metric.sphere z R` (`0 ≤ R`) is in the range of `circleParam z R`. -/
theorem sphere_eq_range_circleParam (z : EuclideanSpace ℝ (Fin 2)) {R : ℝ} (hR : 0 ≤ R) :
    Metric.sphere z R = Set.range (circleParam z R) := by
  ext y; constructor
  · intro hy
    rw [Metric.mem_sphere, dist_eq_norm] at hy
    refine ⟨Complex.arg (planeToComplex (y - z)), ?_⟩
    rw [circleParam_def]
    have hnorm : ‖planeToComplex (y - z)‖ = R := by
      rw [LinearIsometryEquiv.norm_map]; exact hy
    rw [← hnorm, ← polar_decomp_complex (planeToComplex (y - z)),
      LinearIsometryEquiv.symm_apply_apply, add_sub_cancel]
  · rintro ⟨τ, rfl⟩
    exact circleParam_mem_sphere z hR τ

/-- `2π`-periodicity of `circleParam z R`. -/
theorem circleParam_periodic (z : EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    Function.Periodic (circleParam z R) (2 * Real.pi) := fun τ ↦ by
  simp only [circleParam_def]; congr 2; push_cast
  rw [mul_add, Complex.exp_add, exp_I_two_pi, mul_one]

/-- Chord-length upper bound `dist (circleParam z R τ₁) (circleParam z R τ₂) ≤ R * dist τ₁ τ₂`. -/
theorem circleParam_dist_le (z : EuclideanSpace ℝ (Fin 2)) {R : ℝ} (hR : 0 ≤ R) (τ₁ τ₂ : ℝ) :
    dist (circleParam z R τ₁) (circleParam z R τ₂) ≤ R * dist τ₁ τ₂ := by
  rw [dist_eq_norm, circleParam_def, circleParam_def, add_sub_add_left_eq_sub, ← map_sub,
    LinearIsometryEquiv.norm_map,
    show (R : ℂ) * Complex.exp (Complex.I * τ₁) - (R : ℂ) * Complex.exp (Complex.I * τ₂) =
      (R : ℂ) * (Complex.exp (Complex.I * τ₁) - Complex.exp (Complex.I * τ₂)) by ring,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg hR]
  refine mul_le_mul_of_nonneg_left ?_ hR
  simpa [Real.dist_eq] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 1)
    (fun t _ ↦ ((hasDerivAt_id' t).ofReal_comp.const_mul Complex.I).cexp.hasDerivWithinAt)
    (fun t _ ↦ by simp) convex_univ (mem_univ τ₂) (mem_univ τ₁)

/-- Angular derivative identity `deriv (g ∘ circleParam z R) τ = R * circleArcDeriv z R g (...)`
for `R ≠ 0` and `C¹` boundary profile `g ∘ circleParam z R`. -/
theorem deriv_comp_circleParam_eq (z : EuclideanSpace ℝ (Fin 2)) {R : ℝ} (hR : R ≠ 0)
    {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : ContDiff ℝ 1 (fun τ : ℝ ↦ g (circleParam z R τ))) (τ : ℝ) :
    deriv (fun s : ℝ ↦ g (circleParam z R s)) τ =
      R * circleArcDeriv z R g (circleParam z R τ) := by
  let g₀ : ℝ → ℝ := fun s ↦ g (circleParam z R s)
  have hcurve : ∀ t : ℝ,
      z + planeToComplex.symm (planeToComplex (circleParam z R τ - z) *
        Complex.exp (Complex.I * (t / R))) = circleParam z R (τ + t / R) := fun t ↦ by
    simp only [circleParam_def, add_sub_cancel_left, LinearIsometryEquiv.apply_symm_apply]
    congr 2
    rw [mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hinner : HasDerivAt (fun t : ℝ ↦ τ + t / R) R⁻¹ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).div_const R).const_add τ
  have hg₀_diff : HasDerivAt g₀ (deriv g₀ τ) (τ + (0 : ℝ) / R) := by
    have h0 : τ + (0 : ℝ) / R = τ := by ring
    rw [h0]; exact ((hg.differentiable (by decide)) τ).hasDerivAt
  have hcomp : HasDerivAt (g₀ ∘ fun t : ℝ ↦ τ + t / R) (deriv g₀ τ * R⁻¹) (0 : ℝ) :=
    HasDerivAt.comp (0 : ℝ) hg₀_diff hinner
  rw [circleArcDeriv_def]
  simp_rw [hcurve]
  change deriv g₀ τ = R * deriv (g₀ ∘ fun t : ℝ ↦ τ + t / R) 0
  rw [hcomp.deriv]
  field_simp [hR]

/-- Automatic `α`-Hölder regularity of `g` on `Metric.sphere z R` from `IsCircleC1Holder`
when `0 < R` and `α ≤ 1`. -/
theorem IsCircleC1Holder.memHolder_domRestrict {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    {z : EuclideanSpace ℝ (Fin 2)} {R : ℝ} (hR : 0 < R)
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : IsCircleC1Holder α z R g) :
    MemHolder α ((Metric.sphere z R).domRestrict g) := by
  rw [isCircleC1Holder_iff] at hg
  let g₀ : ℝ → ℝ := fun τ ↦ g (circleParam z R τ)
  have hper0 : Function.Periodic g₀ (2 * Real.pi) := fun τ ↦ by
    dsimp [g₀]; rw [circleParam_periodic]
  have hg₀_hol : IsPeriodicHolder α g₀ :=
    isPeriodicHolder_of_periodic_contDiff_one hα1 hper0 hg.1
  have hM : 0 ≤ periodicHolderSeminorm α g₀ * (Real.pi / (2 * R)) ^ (α : ℝ) :=
    mul_nonneg (periodicHolderSeminorm_nonneg α g₀) (Real.rpow_nonneg (by positivity) _)
  refine ⟨_, holderWith_of_dist_bound hM fun x y ↦ ?_⟩
  let w₁ : ℂ := planeToComplex (x.1 - z)
  let w₂ : ℂ := planeToComplex (y.1 - z)
  have hw₁ : ‖w₁‖ = R := by
    dsimp [w₁]; rw [LinearIsometryEquiv.norm_map, ← dist_eq_norm]
    exact Metric.mem_sphere.mp x.2
  have hw₂ : ‖w₂‖ = R := by
    dsimp [w₂]; rw [LinearIsometryEquiv.norm_map, ← dist_eq_norm]
    exact Metric.mem_sphere.mp y.2
  let φ₁ : ℝ := Complex.arg w₁
  obtain ⟨φ₂, hφ_diff, hexp₂⟩ :
      ∃ φ₂ : ℝ, |φ₁ - φ₂| ≤ Real.pi ∧
        Complex.exp (Complex.I * Complex.arg w₂) = Complex.exp (Complex.I * φ₂) := by
    have h1 : -Real.pi < φ₁ ∧ φ₁ ≤ Real.pi := ⟨Complex.neg_pi_lt_arg w₁, Complex.arg_le_pi w₁⟩
    have h2 : -Real.pi < Complex.arg w₂ ∧ Complex.arg w₂ ≤ Real.pi :=
      ⟨Complex.neg_pi_lt_arg w₂, Complex.arg_le_pi w₂⟩
    by_cases hgt : Real.pi < φ₁ - Complex.arg w₂
    · refine ⟨Complex.arg w₂ + 2 * Real.pi, abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
      push_cast; rw [mul_add, Complex.exp_add, exp_I_two_pi, mul_one]
    · by_cases hlt : φ₁ - Complex.arg w₂ < -Real.pi
      · refine ⟨Complex.arg w₂ - 2 * Real.pi, abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
        have heq : Complex.exp (Complex.I * (Complex.arg w₂ : ℂ)) =
            Complex.exp (Complex.I * ((Complex.arg w₂ - 2 * Real.pi : ℝ) : ℂ)) *
              Complex.exp (Complex.I * (2 * Real.pi)) := by
          push_cast; rw [← Complex.exp_add]; ring_nf
        rw [heq, exp_I_two_pi, mul_one]
      · exact ⟨Complex.arg w₂, abs_le.mpr ⟨by linarith, by linarith⟩, rfl⟩
  have hx_eq : circleParam z R φ₁ = x.1 := by
    conv_lhs => rw [circleParam_def, ← hw₁, ← polar_decomp_complex w₁]
    simp [w₁]
  have hy_eq : circleParam z R φ₂ = y.1 := by
    conv_lhs => rw [circleParam_def, ← hexp₂, ← hw₂, ← polar_decomp_complex w₂]
    simp [w₂]
  have hjordan := two_div_pi_sq_mul_sq_le_one_sub_cos hφ_diff
  have hchord_sq : ((2 * R / Real.pi) * |φ₁ - φ₂|) ^ 2 ≤ dist x y ^ 2 := by
    have hd_eq : dist x y = ‖(R : ℂ) * Complex.exp (Complex.I * φ₁) -
        (R : ℂ) * Complex.exp (Complex.I * φ₂)‖ := by
      rw [Subtype.dist_eq, ← hx_eq, ← hy_eq, circleParam_def, circleParam_def, dist_eq_norm,
        add_sub_add_left_eq_sub, ← map_sub, LinearIsometryEquiv.norm_map]
    rw [hd_eq]
    have hnorm_sq : ‖(R : ℂ) * Complex.exp (Complex.I * φ₁) -
        (R : ℂ) * Complex.exp (Complex.I * φ₂)‖ ^ 2 =
        2 * R ^ 2 * (1 - Real.cos (φ₁ - φ₂)) := by
      rw [mul_comm Complex.I (φ₁ : ℂ), mul_comm Complex.I (φ₂ : ℂ),
        Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero]
      have hc1 := Real.cos_sq_add_sin_sq φ₁
      have hc2 := Real.cos_sq_add_sin_sq φ₂
      rw [Real.cos_sub]; nlinarith
    rw [hnorm_sq, mul_pow, sq_abs]
    have h4 : (2 * R / Real.pi) ^ 2 * (φ₁ - φ₂) ^ 2 =
        2 * R ^ 2 * ((2 / Real.pi ^ 2) * (φ₁ - φ₂) ^ 2) := by ring
    rw [h4]; exact mul_le_mul_of_nonneg_left hjordan (by positivity)
  have hang_le : |φ₁ - φ₂| ≤ (Real.pi / (2 * R)) * dist x y := by
    have habs := (abs_le_of_sq_le_sq' hchord_sq dist_nonneg).2
    calc |φ₁ - φ₂| = (Real.pi / (2 * R)) * ((2 * R / Real.pi) * |φ₁ - φ₂|) := by
          field_simp [Real.pi_pos.ne', hR.ne']
      _ ≤ (Real.pi / (2 * R)) * dist x y := mul_le_mul_of_nonneg_left habs (by positivity)
  change dist (g x.1) (g y.1) ≤ _
  rw [Real.dist_eq, ← hx_eq, ← hy_eq]
  calc |g₀ φ₁ - g₀ φ₂|
      ≤ periodicHolderSeminorm α g₀ * |φ₁ - φ₂| ^ (α : ℝ) :=
        abs_sub_le_periodicHolderSeminorm hg₀_hol φ₁ φ₂
    _ ≤ periodicHolderSeminorm α g₀ * (((Real.pi / (2 * R)) * dist x y) ^ (α : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (abs_nonneg _) hang_le (NNReal.coe_nonneg α))
          (periodicHolderSeminorm_nonneg α g₀)
    _ = periodicHolderSeminorm α g₀ * (Real.pi / (2 * R)) ^ (α : ℝ) * dist x y ^ (α : ℝ) := by
        rw [Real.mul_rpow (by positivity) dist_nonneg, mul_assoc]

/-! ### Rescaling from the Unit Annulus `{r₁ < ‖z‖ < r₂}` to `{r₁ R < ‖x‖ < r₂ R}` -/

/-- Rescaling `C^{2,α}` bounds from a unit-scale complex annulus `A` to `Ω ⊆ ℝ²`. -/
theorem rescaled_annulus_bounds {α : ℝ≥0} (_hα0 : 0 < (α : ℝ))
    {r₁ r₂ R c₀ M₁ H₁ M₂ H₂ : ℝ} (hR : 0 < R) (hr₁ : 0 ≤ r₁)
    (hM₁ : 0 ≤ M₁) (hH₁ : 0 ≤ H₁) (hM₂ : 0 ≤ M₂) (hH₂ : 0 ≤ H₂)
    {A : Set ℂ} {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ_open : IsOpen Ω)
    (hmemA : ∀ x ∈ Ω, (((R⁻¹ : ℝ) : ℂ) * planeToComplex x) ∈ A)
    {v : ℂ → ℝ}
    (hv_diff1 : ∀ z ∈ A, DifferentiableAt ℝ v z)
    (hv_diff2 : ∀ z ∈ A, DifferentiableAt ℝ (fderiv ℝ v) z)
    (hv1_sup : ∀ z ∈ A, ‖fderiv ℝ v z‖ ≤ M₁)
    (hv1_hol : ∀ z₁ ∈ A, ∀ z₂ ∈ A,
      dist (fderiv ℝ v z₁) (fderiv ℝ v z₂) ≤ H₁ * dist z₁ z₂ ^ (α : ℝ))
    (hv2_sup : ∀ z ∈ A, ‖iteratedFDeriv ℝ 2 v z‖ ≤ M₂)
    (hv2_hol : ∀ z₁ ∈ A, ∀ z₂ ∈ A,
      dist (iteratedFDeriv ℝ 2 v z₁) (iteratedFDeriv ℝ 2 v z₂) ≤ H₂ * dist z₁ z₂ ^ (α : ℝ)) :
    let V : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x ↦ c₀ + R * v (((R⁻¹ : ℝ) : ℂ) * planeToComplex x)
    (∀ x ∈ Ω, DifferentiableAt ℝ V x) ∧ (∀ x ∈ Ω, DifferentiableAt ℝ (fderiv ℝ V) x) ∧
    (∀ x ∈ Ω, ‖fderiv ℝ V x‖ ≤ M₁) ∧
    (∀ x ∈ Ω, ∀ y ∈ Ω,
      dist (fderiv ℝ V x) (fderiv ℝ V y) ≤ R ^ (-(α : ℝ)) * H₁ * dist x y ^ (α : ℝ)) ∧
    (∀ x ∈ Ω, ‖iteratedFDeriv ℝ 2 V x‖ ≤ R⁻¹ * M₂) ∧
    (∀ x ∈ Ω, ∀ y ∈ Ω,
      dist (iteratedFDeriv ℝ 2 V x) (iteratedFDeriv ℝ 2 V y) ≤
        R ^ (-1 - (α : ℝ)) * H₂ * dist x y ^ (α : ℝ)) := by
  let _ := hr₁; let _ := r₂
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
    (R⁻¹ : ℝ) • planeToComplex.toContinuousLinearEquiv.toContinuousLinearMap
  have hL_eq : ∀ x : EuclideanSpace ℝ (Fin 2), L x = ((R⁻¹ : ℝ) : ℂ) * planeToComplex x :=
    fun x ↦ by simp [L, Complex.real_smul]
  have hL_norm : ∀ x : EuclideanSpace ℝ (Fin 2), ‖L x‖ = R⁻¹ * ‖x‖ :=
    fun x ↦ by simp [L, abs_of_pos hR]
  have hmemL : ∀ x ∈ Ω, L x ∈ A := fun x hx ↦ by rw [hL_eq]; exact hmemA x hx
  have hhd1 : ∀ x ∈ Ω, HasFDerivAt (fun y ↦ c₀ + R * v (L y))
      (R • ((fderiv ℝ v (L x)).comp L)) x := fun x hx ↦
    (((hv_diff1 (L x) (hmemL x hx)).hasFDerivAt.comp x L.hasFDerivAt).const_mul R).const_add c₀
  have hfd1_apply : ∀ x ∈ Ω, ∀ w : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ (fun y ↦ c₀ + R * v (L y)) x w = fderiv ℝ v (L x) (planeToComplex w) :=
    fun x hx w ↦ by
      rw [(hhd1 x hx).fderiv, smul_apply, ContinuousLinearMap.comp_apply,
        show L w = R⁻¹ • planeToComplex w from rfl, map_smul, smul_eq_mul, smul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul]
  have hhd2 : ∀ x ∈ Ω, HasFDerivAt (fderiv ℝ (fun y ↦ c₀ + R * v (L y)))
      (R • (((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 2)) ℂ ℝ).flip L).comp
        ((fderiv ℝ (fderiv ℝ v) (L x)).comp L))) x := fun x hx ↦
    ((((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 2)) ℂ ℝ).flip L).hasFDerivAt.comp x
      ((hv_diff2 (L x) (hmemL x hx)).hasFDerivAt.comp x L.hasFDerivAt)).const_smul
        R).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hΩ_open.mem_nhds hx) fun y hy ↦ (hhd1 y hy).fderiv)
  have hfd2_apply : ∀ x ∈ Ω, ∀ m : Fin 2 → EuclideanSpace ℝ (Fin 2),
      iteratedFDeriv ℝ 2 (fun y ↦ c₀ + R * v (L y)) x m =
        R⁻¹ * iteratedFDeriv ℝ 2 v (L x) ![planeToComplex (m 0), planeToComplex (m 1)] :=
    fun x hx m ↦ by
      rw [iteratedFDeriv_two_apply, (hhd2 x hx).fderiv]
      simp only [smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply,
        show L (m 0) = R⁻¹ • planeToComplex (m 0) from rfl,
        show L (m 1) = R⁻¹ • planeToComplex (m 1) from rfl, map_smul,
        smul_eq_mul, iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul]
  dsimp only
  rw [show (fun x ↦ c₀ + R * v (((R⁻¹ : ℝ) : ℂ) * planeToComplex x)) =
      fun x ↦ c₀ + R * v (L x) from funext fun x ↦ (congrArg (fun z ↦ c₀ + R * v z) (hL_eq x)).symm]
  refine ⟨fun x hx ↦ (hhd1 x hx).differentiableAt, fun x hx ↦ (hhd2 x hx).differentiableAt,
    fun x hx ↦ ContinuousLinearMap.opNorm_le_bound _ hM₁ fun w ↦ ?_,
    fun x hx y hy ↦ (dist_eq_norm _ _).trans_le
      (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_),
    fun x hx ↦ ContinuousMultilinearMap.opNorm_le_bound
      (mul_nonneg (inv_nonneg.mpr hR.le) hM₂) fun m ↦ ?_,
    fun x hx y hy ↦ (dist_eq_norm _ _).trans_le
      (ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m ↦ ?_)⟩
  · rw [hfd1_apply x hx w]
    exact ((fderiv ℝ v (L x)).le_opNorm _).trans (by
      rw [LinearIsometryEquiv.norm_map]
      exact mul_le_mul_of_nonneg_right (hv1_sup _ (hmemL x hx)) (norm_nonneg _))
  · simp only [sub_apply, hfd1_apply x hx w, hfd1_apply y hy w]
    have h1 := hv1_hol _ (hmemL x hx) _ (hmemL y hy)
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, hL_norm] at h1
    have hrpow : (R⁻¹ * ‖x - y‖) ^ (α : ℝ) = R ^ (-(α : ℝ)) * dist x y ^ (α : ℝ) := by
      rw [Real.mul_rpow (inv_nonneg.mpr hR.le) (norm_nonneg _), Real.inv_rpow hR.le,
        ← Real.rpow_neg hR.le, dist_eq_norm]
    exact ((fderiv ℝ v (L x) - fderiv ℝ v (L y)).le_opNorm _).trans (by
      rw [LinearIsometryEquiv.norm_map]
      exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans_eq (by rw [hrpow]; ring))
  · rw [hfd2_apply x hx m, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hR)]
    have hprod :
        (∏ i : Fin 2, ‖![planeToComplex (m 0), planeToComplex (m 1)] i‖) = ∏ i : Fin 2, ‖m i‖ := by
      simp [Fin.prod_univ_two]
    refine (mul_le_mul_of_nonneg_left ((iteratedFDeriv ℝ 2 v (L x)).le_opNorm _)
      (inv_nonneg.mpr hR.le)).trans ?_
    rw [hprod, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hv2_sup _ (hmemL x hx)) (inv_nonneg.mpr hR.le))
      (Finset.prod_nonneg fun i _ ↦ norm_nonneg (m i))
  · simp only [sub_apply, hfd2_apply x hx m, hfd2_apply y hy m, ← mul_sub]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hR)]
    have h1 := hv2_hol _ (hmemL x hx) _ (hmemL y hy)
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, hL_norm] at h1
    have hprod :
        (∏ i : Fin 2, ‖![planeToComplex (m 0), planeToComplex (m 1)] i‖) = ∏ i : Fin 2, ‖m i‖ := by
      simp [Fin.prod_univ_two]
    have hrpow : R⁻¹ * ((R⁻¹ * ‖x - y‖) ^ (α : ℝ)) = R ^ (-1 - (α : ℝ)) * dist x y ^ (α : ℝ) := by
      rw [Real.mul_rpow (inv_nonneg.mpr hR.le) (norm_nonneg _), Real.inv_rpow hR.le,
        ← Real.rpow_neg hR.le, ← Real.rpow_neg_one R, ← mul_assoc, ← Real.rpow_add hR, dist_eq_norm]
      congr 1
    calc R⁻¹ * ‖(iteratedFDeriv ℝ 2 v (L x) - iteratedFDeriv ℝ 2 v (L y))
            ![planeToComplex (m 0), planeToComplex (m 1)]‖
        ≤ R⁻¹ * (‖iteratedFDeriv ℝ 2 v (L x) - iteratedFDeriv ℝ 2 v (L y)‖ *
            ∏ i : Fin 2, ‖m i‖) := by
          rw [← hprod]
          exact mul_le_mul_of_nonneg_left
            ((iteratedFDeriv ℝ 2 v (L x) - iteratedFDeriv ℝ 2 v (L y)).le_opNorm _)
            (inv_nonneg.mpr hR.le)
      _ ≤ R⁻¹ * ((H₂ * (R⁻¹ * ‖x - y‖) ^ (α : ℝ)) * ∏ i : Fin 2, ‖m i‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h1 (Finset.prod_nonneg fun i _ ↦ norm_nonneg (m i)))
            (inv_nonneg.mpr hR.le)
      _ = H₂ * (R⁻¹ * (R⁻¹ * ‖x - y‖) ^ (α : ℝ)) * ∏ i : Fin 2, ‖m i‖ := by ring
      _ = (R ^ (-1 - (α : ℝ)) * H₂ * dist x y ^ (α : ℝ)) * ∏ i : Fin 2, ‖m i‖ := by
          rw [hrpow]; ring

private lemma exterior_annulus_mem {R d : ℝ} (hR : 0 < R) (hdR : d ≤ R)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ annulusSet 0 R (R + d)) :
    (((R⁻¹ : ℝ) : ℂ) * planeToComplex x) ∈ exteriorUnitAnnulus := by
  rw [mem_annulusSet_iff, dist_zero_right] at hx
  rw [mem_exteriorUnitAnnulus_iff, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr hR.le), LinearIsometryEquiv.norm_map]
  refine ⟨?_, ?_⟩
  · rw [← mul_inv_cancel₀ hR.ne', mul_comm]; exact mul_lt_mul_of_pos_left hx.1 (inv_pos.mpr hR)
  · calc R⁻¹ * ‖x‖ < R⁻¹ * (R + d) := mul_lt_mul_of_pos_left hx.2 (inv_pos.mpr hR)
      _ ≤ R⁻¹ * (2 * R) := mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hR.le)
      _ = 2 := by field_simp [hR.ne']

/-! ### Conversion from Periodic Norms to Intrinsic Spherical Norms on `∂B(0, R)` -/

/-- Convert `2π`-periodic `C^{2,α}` estimates into intrinsic spherical norms on `∂B(0, R)`. -/
theorem spherical_c2_bounds_of_periodic {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    {C0 R : ℝ} (hR : 0 < R) (hC0 : 0 < C0)
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : IsCircleC1Holder α 0 R g)
    {A₁ B₁ A₂ B₂ : ℝ}
    (hper_bnd :
      let g₀ : ℝ → ℝ := fun τ ↦ g (circleParam 0 R τ)
      Function.Periodic g₀ (2 * Real.pi) → ContDiff ℝ 1 g₀ → IsPeriodicHolder α (deriv g₀) →
      A₁ ≤ C0 * (periodicSupNorm g₀ + periodicHolderSeminorm α g₀) ∧
      B₁ ≤ C0 * R ^ (-(α : ℝ)) * (periodicSupNorm g₀ + periodicHolderSeminorm α g₀) ∧
      A₂ ≤ C0 * R⁻¹ * (periodicSupNorm g₀ + periodicHolderSeminorm α g₀ +
                 periodicSupNorm (deriv g₀) + periodicHolderSeminorm α (deriv g₀)) ∧
      B₂ ≤ C0 * R ^ (-1 - (α : ℝ)) * (periodicSupNorm g₀ + periodicHolderSeminorm α g₀ +
                                periodicSupNorm (deriv g₀) +
                                periodicHolderSeminorm α (deriv g₀))) :
    let S_R : Set (EuclideanSpace ℝ (Fin 2)) := Metric.sphere 0 R
    A₁ ≤ C0 * (supNormOn g S_R + R ^ (α : ℝ) * holderSeminormOn α g S_R) ∧
    B₁ ≤ C0 * (R ^ (-(α : ℝ)) * supNormOn g S_R + holderSeminormOn α g S_R) ∧
    A₂ ≤ C0 * (R⁻¹ * supNormOn g S_R + R ^ ((α : ℝ) - 1) * holderSeminormOn α g S_R +
         supNormOn (circleArcDeriv 0 R g) S_R +
         R ^ (α : ℝ) * holderSeminormOn α (circleArcDeriv 0 R g) S_R) ∧
    B₂ ≤ C0 * (R ^ (-1 - (α : ℝ)) * supNormOn g S_R + R⁻¹ * holderSeminormOn α g S_R +
         R ^ (-(α : ℝ)) * supNormOn (circleArcDeriv 0 R g) S_R +
         holderSeminormOn α (circleArcDeriv 0 R g) S_R) := by
  let S_R : Set (EuclideanSpace ℝ (Fin 2)) := Metric.sphere 0 R
  let g₀ : ℝ → ℝ := fun τ ↦ g (circleParam 0 R τ)
  have hper0 : Function.Periodic g₀ (2 * Real.pi) := fun τ ↦ by
    dsimp [g₀]; rw [circleParam_periodic]
  have hg_mem : MemHolder α (S_R.domRestrict g) := hg.memHolder_domRestrict hα1.le hR
  rw [isCircleC1Holder_iff] at hg
  have hg₀_cd : ContDiff ℝ 1 g₀ := hg.1
  have hd_hol : MemHolder α (S_R.domRestrict (circleArcDeriv 0 R g)) := hg.2
  have hSR_eq : S_R = Set.range (circleParam 0 R) := sphere_eq_range_circleParam 0 hR.le
  have hg_img : (fun y ↦ ‖g y‖) '' S_R = Set.range (fun τ ↦ |g₀ τ|) := by
    rw [hSR_eq, ← Set.range_comp]; ext v; simp [g₀, Real.norm_eq_abs]
  have hsup0 : periodicSupNorm g₀ ≤ supNormOn g S_R := by
    rw [periodicSupNorm_def, supNormOn_def, hg_img]
  have hhol_g_nonneg : 0 ≤ holderSeminormOn α g S_R := holderSeminormOn_nonneg α g S_R
  have hhol0 : periodicHolderSeminorm α g₀ ≤ R ^ (α : ℝ) * holderSeminormOn α g S_R := by
    rw [periodicHolderSeminorm_def]
    have hsub := holderWith_of_dist_bound (f := g₀) (M := R ^ (α : ℝ) * holderSeminormOn α g S_R)
      (by positivity) fun τ₁ τ₂ ↦ by
      rw [Real.dist_eq]
      have hinc := dist_le_holderSeminormOn hg_mem (circleParam_mem_sphere 0 hR.le τ₁)
        (circleParam_mem_sphere 0 hR.le τ₂)
      rw [Real.dist_eq] at hinc
      calc |g₀ τ₁ - g₀ τ₂|
          ≤ holderSeminormOn α g S_R *
              dist (circleParam 0 R τ₁) (circleParam 0 R τ₂) ^ (α : ℝ) := hinc
        _ ≤ holderSeminormOn α g S_R * ((R * dist τ₁ τ₂) ^ (α : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow dist_nonneg (circleParam_dist_le 0 hR.le τ₁ τ₂) hα0.le)
              hhol_g_nonneg
        _ = R ^ (α : ℝ) * holderSeminormOn α g S_R * dist τ₁ τ₂ ^ (α : ℝ) := by
            rw [Real.mul_rpow hR.le dist_nonneg]; ring
    have hcoe : nnHolderNorm α g₀ ≤ (R ^ (α : ℝ) * holderSeminormOn α g S_R).toNNReal :=
      ENNReal.coe_le_coe.mp (coe_nnHolderNorm_le_eHolderNorm.trans hsub.eHolderNorm_le)
    exact (NNReal.coe_le_coe.mpr hcoe).trans_eq (Real.coe_toNNReal _ (by positivity))
  have hderiv_eq : deriv g₀ = fun τ ↦ R * circleArcDeriv 0 R g (circleParam 0 R τ) :=
    funext fun τ ↦ deriv_comp_circleParam_eq 0 hR.ne' hg₀_cd τ
  have hbdd_td : BddAbove ((fun y ↦ ‖circleArcDeriv 0 R g y‖) '' S_R) := by
    rw [hSR_eq, ← Set.range_comp]
    have hper_d := periodic_deriv_of_periodic hper0 (hg₀_cd.differentiable (by decide))
    refine ⟨R⁻¹ * periodicSupNorm (deriv g₀), ?_⟩
    rintro _ ⟨τ, rfl⟩
    have hdτ : circleArcDeriv 0 R g (circleParam 0 R τ) = R⁻¹ * deriv g₀ τ := by
      have h1 := congrFun hderiv_eq τ; field_simp [hR.ne'] at h1 ⊢; linarith
    simp only [Function.comp_apply, Real.norm_eq_abs, hdτ, abs_mul, abs_of_pos (inv_pos.mpr hR)]
    exact mul_le_mul_of_nonneg_left
      (abs_le_periodicSupNorm hper_d (hg₀_cd.continuous_deriv le_rfl) τ) (inv_nonneg.mpr hR.le)
  have hsup_d0 : periodicSupNorm (deriv g₀) ≤ R * supNormOn (circleArcDeriv 0 R g) S_R := by
    rw [periodicSupNorm_def]; refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨τ, rfl⟩
    dsimp only; rw [hderiv_eq, abs_mul, abs_of_pos hR]
    exact mul_le_mul_of_nonneg_left
      (norm_le_supNormOn hbdd_td (circleParam_mem_sphere 0 hR.le τ)) hR.le
  have hhol_td_nonneg : 0 ≤ holderSeminormOn α (circleArcDeriv 0 R g) S_R :=
    holderSeminormOn_nonneg α (circleArcDeriv 0 R g) S_R
  have hd_dist : ∀ τ₁ τ₂ : ℝ, dist (deriv g₀ τ₁) (deriv g₀ τ₂) ≤
      R ^ (1 + (α : ℝ)) * holderSeminormOn α (circleArcDeriv 0 R g) S_R *
        dist τ₁ τ₂ ^ (α : ℝ) := fun τ₁ τ₂ ↦ by
    rw [Real.dist_eq, hderiv_eq, ← mul_sub, abs_mul, abs_of_pos hR]
    have hinc := dist_le_holderSeminormOn hd_hol (circleParam_mem_sphere 0 hR.le τ₁)
      (circleParam_mem_sphere 0 hR.le τ₂)
    rw [Real.dist_eq] at hinc
    calc R * |circleArcDeriv 0 R g (circleParam 0 R τ₁) -
            circleArcDeriv 0 R g (circleParam 0 R τ₂)|
        ≤ R * (holderSeminormOn α (circleArcDeriv 0 R g) S_R *
            ((R * dist τ₁ τ₂) ^ (α : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (hinc.trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow dist_nonneg (circleParam_dist_le 0 hR.le τ₁ τ₂) hα0.le)
              hhol_td_nonneg))
            hR.le
      _ = R ^ (1 + (α : ℝ)) * holderSeminormOn α (circleArcDeriv 0 R g) S_R *
            dist τ₁ τ₂ ^ (α : ℝ) := by
          rw [Real.mul_rpow hR.le dist_nonneg, ← mul_assoc, mul_comm R, ← mul_assoc,
            Real.rpow_add hR 1 (α : ℝ), Real.rpow_one]; ring
  have hhol_d0 : periodicHolderSeminorm α (deriv g₀) ≤
      R ^ (1 + (α : ℝ)) * holderSeminormOn α (circleArcDeriv 0 R g) S_R := by
    rw [periodicHolderSeminorm_def]
    have hsub := holderWith_of_dist_bound (f := deriv g₀)
      (M := R ^ (1 + (α : ℝ)) * holderSeminormOn α (circleArcDeriv 0 R g) S_R)
      (by positivity) hd_dist
    have hcoe : nnHolderNorm α (deriv g₀) ≤
        (R ^ (1 + (α : ℝ)) * holderSeminormOn α (circleArcDeriv 0 R g) S_R).toNNReal :=
      ENNReal.coe_le_coe.mp (coe_nnHolderNorm_le_eHolderNorm.trans hsub.eHolderNorm_le)
    exact (NNReal.coe_le_coe.mpr hcoe).trans_eq (Real.coe_toNNReal _ (by positivity))
  obtain ⟨hb1, hb2, hb3, hb4⟩ := hper_bnd hper0 hg₀_cd (isPeriodicHolder_iff.mpr
    ⟨periodic_deriv_of_periodic hper0 (hg₀_cd.differentiable (by decide)),
      ⟨_, holderWith_of_dist_bound (by positivity) hd_dist⟩⟩)
  have hrpow : ∀ a b : ℝ, R ^ a * R ^ b = R ^ (a + b) := fun a b ↦ (Real.rpow_add hR a b).symm
  have hsum1 := add_le_add hsup0 hhol0
  have hsum2 := add_le_add (add_le_add hsum1 hsup_d0) hhol_d0
  dsimp only [S_R] at hsum1 hsum2 ⊢
  have hp1 : R ^ (-(α : ℝ)) * R ^ (α : ℝ) = 1 := by
    rw [hrpow, neg_add_cancel, Real.rpow_zero]
  have hp2 : R⁻¹ * R ^ (α : ℝ) = R ^ ((α : ℝ) - 1) := by
    rw [← Real.rpow_neg_one R, hrpow, show -1 + (α : ℝ) = (α : ℝ) - 1 by ring]
  have hp3 : R⁻¹ * R = 1 := inv_mul_cancel₀ hR.ne'
  have hp4 : R⁻¹ * R ^ (1 + (α : ℝ)) = R ^ (α : ℝ) := by
    rw [← Real.rpow_neg_one R, hrpow, show -1 + (1 + (α : ℝ)) = (α : ℝ) by ring]
  have hq1 : R ^ (-1 - (α : ℝ)) * R ^ (α : ℝ) = R⁻¹ := by
    rw [hrpow, show -1 - (α : ℝ) + (α : ℝ) = -1 by ring, Real.rpow_neg_one]
  have hq2 : R ^ (-1 - (α : ℝ)) * R = R ^ (-(α : ℝ)) := by
    conv_lhs => arg 2; rw [← Real.rpow_one R]
    rw [hrpow, show -1 - (α : ℝ) + 1 = -(α : ℝ) by ring]
  have hq3 : R ^ (-1 - (α : ℝ)) * R ^ (1 + (α : ℝ)) = 1 := by
    rw [hrpow, show -1 - (α : ℝ) + (1 + (α : ℝ)) = 0 by ring, Real.rpow_zero]
  refine ⟨hb1.trans (mul_le_mul_of_nonneg_left hsum1 hC0.le),
    hb2.trans ((mul_le_mul_of_nonneg_left hsum1 (by positivity)).trans_eq (by
      linear_combination C0 * holderSeminormOn α g (Metric.sphere 0 R) * hp1)),
    hb3.trans ((mul_le_mul_of_nonneg_left hsum2 (by positivity)).trans_eq (by
      linear_combination C0 * holderSeminormOn α g (Metric.sphere 0 R) * hp2 +
        C0 * supNormOn (circleArcDeriv 0 R g) (Metric.sphere 0 R) * hp3 +
        C0 * holderSeminormOn α (circleArcDeriv 0 R g) (Metric.sphere 0 R) * hp4)),
    hb4.trans ((mul_le_mul_of_nonneg_left hsum2 (by positivity)).trans_eq (by
      linear_combination C0 * holderSeminormOn α g (Metric.sphere 0 R) * hq1 +
        C0 * supNormOn (circleArcDeriv 0 R g) (Metric.sphere 0 R) * hq2 +
        C0 * holderSeminormOn α (circleArcDeriv 0 R g) (Metric.sphere 0 R) * hq3))⟩

/-! ### Propositions 5.5 and 5.6 (`prop10`, `prop11`): Exterior Circular Collar -/

private lemma rescaled_singleLayer_identity {R : ℝ} (hR : 0 < R) {g : ℝ → ℝ} (hg : Continuous g)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ ≠ R) :
    (R * ∫ τ in (-Real.pi)..Real.pi,
      g τ * Real.log ‖circleParam 0 R τ - x‖) =
      R * Real.log R * (∫ τ in (-Real.pi)..Real.pi, g τ) +
      R * (∫ τ in (-Real.pi)..Real.pi,
        g τ * Real.log ‖Complex.exp (Complex.I * τ) - ((R⁻¹ : ℝ) : ℂ) * planeToComplex x‖) := by
  let z : ℂ := ((R⁻¹ : ℝ) : ℂ) * planeToComplex x
  have hz_ne1 : ‖z‖ ≠ 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hR.le),
      LinearIsometryEquiv.norm_map]
    intro h; apply hx; calc ‖x‖ = R * (R⁻¹ * ‖x‖) := by field_simp [hR.ne']
      _ = R := by rw [h, mul_one]
  have hdiff_ne : ∀ τ : ℝ, ‖Complex.exp (Complex.I * τ) - z‖ ≠ 0 := fun τ ↦ by
    intro h0; apply hz_ne1
    have heq : z = Complex.exp (Complex.I * τ) := (sub_eq_zero.mp (norm_eq_zero.mp h0)).symm
    rw [heq, Complex.norm_exp_I_mul_ofReal]
  have hlog_split : ∀ τ : ℝ,
      g τ * Real.log ‖circleParam 0 R τ - x‖ =
        g τ * Real.log R + g τ * Real.log ‖Complex.exp (Complex.I * τ) - z‖ := fun τ ↦ by
    have h1 : ‖circleParam 0 R τ - x‖ =
        ‖(R : ℂ) * Complex.exp (Complex.I * τ) - planeToComplex x‖ := by
      rw [circleParam_def, zero_add, ← LinearIsometryEquiv.norm_map planeToComplex, map_sub,
        LinearIsometryEquiv.apply_symm_apply]
    have hcr : (R : ℂ) * (R : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hR.ne')
    have hnorm : ‖circleParam 0 R τ - x‖ = R * ‖Complex.exp (Complex.I * τ) - z‖ := by
      rw [h1, show (R : ℂ) * Complex.exp (Complex.I * τ) - planeToComplex x =
          (R : ℂ) * (Complex.exp (Complex.I * τ) - z) by
            dsimp [z]; rw [Complex.ofReal_inv]; linear_combination planeToComplex x * hcr,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]
    rw [hnorm, Real.log_mul hR.ne' (hdiff_ne τ)]; ring
  simp_rw [hlog_split]
  rw [intervalIntegral.integral_add (f := fun τ ↦ g τ * Real.log R)
      (g := fun τ ↦ g τ * Real.log ‖Complex.exp (Complex.I * τ) - z‖)
      ((hg.mul_const _).intervalIntegrable _ _)
      ((hg.mul (Continuous.log (by fun_prop) hdiff_ne)).intervalIntegrable _ _),
    intervalIntegral.integral_mul_const]; ring

/-- Periodic-angle version of **Proposition 5.5** (`prop10`): rescaled `C^{2,α}` bounds on
`Ω = annulusSet 0 R (R + d)` (`0 < d ≤ R`) for
`u_R(x) = R ∫_{-π}^{π} g(τ) log ‖R e^{iτ} - x‖ dτ`. -/
theorem circle_singleLayer_rescaled_bounds_periodic {α : ℝ≥0} (hα0 : 0 < (α : ℝ))
    (hα1 : (α : ℝ) < 1) :
    ∃ C > 0, ∀ {R d : ℝ}, 0 < d → d ≤ R →
      ∀ {g : ℝ → ℝ}, Function.Periodic g (2 * Real.pi) → ContDiff ℝ 1 g →
        IsPeriodicHolder α (deriv g) →
        supNormOn (fderiv ℝ (fun x ↦ R * ∫ τ in (-Real.pi)..Real.pi,
            g τ * Real.log ‖circleParam 0 R τ - x‖)) (annulusSet 0 R (R + d)) ≤
          C * (periodicSupNorm g + periodicHolderSeminorm α g) ∧
        c1HolderSeminormOn α (fun x ↦ R * ∫ τ in (-Real.pi)..Real.pi,
            g τ * Real.log ‖circleParam 0 R τ - x‖) (annulusSet 0 R (R + d)) ≤
          C * R ^ (-(α : ℝ)) * (periodicSupNorm g + periodicHolderSeminorm α g) ∧
        supNormOn (iteratedFDeriv ℝ 2 (fun x ↦ R * ∫ τ in (-Real.pi)..Real.pi,
            g τ * Real.log ‖circleParam 0 R τ - x‖)) (annulusSet 0 R (R + d)) ≤
          C * R⁻¹ * (periodicSupNorm g + periodicHolderSeminorm α g +
                     periodicSupNorm (deriv g) + periodicHolderSeminorm α (deriv g)) ∧
        c2HolderSeminormOn α (fun x ↦ R * ∫ τ in (-Real.pi)..Real.pi,
            g τ * Real.log ‖circleParam 0 R τ - x‖) (annulusSet 0 R (R + d)) ≤
          C * R ^ (-1 - (α : ℝ)) * (periodicSupNorm g + periodicHolderSeminorm α g +
                                    periodicSupNorm (deriv g) +
                                    periodicHolderSeminorm α (deriv g)) := by
  obtain ⟨C0, hC0, hpt⟩ := unitCircle_singleLayer_c2_pointwise hα0 hα1
  refine ⟨C0, hC0, fun {R d} hd hdR {g} hper hg hd_hol ↦ ?_⟩
  have hR : 0 < R := hd.trans_le hdR
  obtain ⟨hw1, hw2, hf1, hf2, hf3, hf4⟩ := hpt hper hg hd_hol
  have hper_d := periodic_deriv_of_periodic hper (hg.differentiable (by decide))
  have h0 := periodicSupNorm_nonneg hper hg.continuous
  have h1 := periodicHolderSeminorm_nonneg α g
  have h2 := periodicSupNorm_nonneg hper_d (hg.continuous_deriv le_rfl)
  have h3 := periodicHolderSeminorm_nonneg α (deriv g)
  let V : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    R * Real.log R * (∫ τ in (-Real.pi)..Real.pi, g τ) +
    R * ∫ τ in (-Real.pi)..Real.pi,
      g τ * Real.log ‖Complex.exp (Complex.I * τ) - ((R⁻¹ : ℝ) : ℂ) * planeToComplex x‖
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := annulusSet 0 R (R + d)
  let u_R : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ R * ∫ τ in (-Real.pi)..Real.pi,
    g τ * Real.log ‖circleParam 0 R τ - x‖
  have hev : ∀ x ∈ Ω, u_R =ᶠ[𝓝 x] V := fun x hx ↦
    Filter.eventuallyEq_of_mem ((isOpen_annulusSet_plane 0 R (R + d)).mem_nhds hx) fun y hy ↦
      rescaled_singleLayer_identity hR hg.continuous
        (by rw [mem_annulusSet_iff, dist_zero_right] at hy; exact hy.1.ne')
  have hfd1_eq : ∀ x ∈ Ω, fderiv ℝ u_R x = fderiv ℝ V x := fun x hx ↦ (hev x hx).fderiv_eq
  have hfd2_eq : ∀ x ∈ Ω, iteratedFDeriv ℝ 2 u_R x = iteratedFDeriv ℝ 2 V x := fun x hx ↦ by
    have hev1 : fderiv ℝ u_R =ᶠ[𝓝 x] fderiv ℝ V :=
      Filter.eventuallyEq_of_mem ((isOpen_annulusSet_plane 0 R (R + d)).mem_nhds hx)
        fun y hy ↦ (hev y hy).fderiv_eq
    ext m; rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, hev1.fderiv_eq]
  obtain ⟨_, _, hb1, hb2, hb3, hb4⟩ := rescaled_annulus_bounds (r₁ := 1) (r₂ := 2)
    hα0 hR zero_le_one (by positivity) (by positivity) (by positivity) (by positivity)
    (isOpen_annulusSet_plane 0 R (R + d)) (fun x hx ↦ exterior_annulus_mem hR hdR hx)
    hw1 hw2 hf1 hf2 hf3 hf4
  exact c2_bounds_of_pointwise (nonempty_annulusSet_plane hR.le (by linarith))
    (by positivity) (by positivity)
    (fun x hx ↦ by rw [hfd1_eq x hx]; exact hb1 x hx)
    (fun x hx y hy ↦ by rw [hfd1_eq x hx, hfd1_eq y hy]; exact (hb2 x hx y hy).trans_eq (by ring))
    (fun x hx ↦ by rw [hfd2_eq x hx]; exact (hb3 x hx).trans_eq (by ring))
    (fun x hx y hy ↦ by rw [hfd2_eq x hx, hfd2_eq y hy]; exact (hb4 x hx y hy).trans_eq (by ring))

/-- **Proposition 5.5** (`prop10`, lines 959–969 of `holder1906.tex`): rescaled `C^{2,α}`
bounds on `Ω = annulusSet 0 R (R + d)` (`0 < d ≤ R`) for the circular single-layer potential
`u_R(x) = R ∫_{-π}^{π} g(R e^{iτ}) log ‖R e^{iτ} - x‖ dτ` with `g ∈ C^{1,α}(∂B(0, R))`. -/
theorem circle_singleLayer_rescaled_bounds {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    ∃ C > 0, ∀ {R d : ℝ}, 0 < d → d ≤ R →
      ∀ {g : EuclideanSpace ℝ (Fin 2) → ℝ}, IsCircleC1Holder α 0 R g →
        let u_R : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
          R * ∫ τ in (-Real.pi)..Real.pi,
            g (circleParam 0 R τ) * Real.log ‖circleParam 0 R τ - x‖
        let Ω : Set (EuclideanSpace ℝ (Fin 2)) := annulusSet 0 R (R + d)
        let S_R : Set (EuclideanSpace ℝ (Fin 2)) := Metric.sphere 0 R
        supNormOn (fderiv ℝ u_R) Ω ≤
          C * (supNormOn g S_R + R ^ (α : ℝ) * holderSeminormOn α g S_R) ∧
        c1HolderSeminormOn α u_R Ω ≤
          C * (R ^ (-(α : ℝ)) * supNormOn g S_R + holderSeminormOn α g S_R) ∧
        supNormOn (iteratedFDeriv ℝ 2 u_R) Ω ≤
          C * (R⁻¹ * supNormOn g S_R + R ^ ((α : ℝ) - 1) * holderSeminormOn α g S_R +
               supNormOn (circleArcDeriv 0 R g) S_R +
               R ^ (α : ℝ) * holderSeminormOn α (circleArcDeriv 0 R g) S_R) ∧
        c2HolderSeminormOn α u_R Ω ≤
          C * (R ^ (-1 - (α : ℝ)) * supNormOn g S_R + R⁻¹ * holderSeminormOn α g S_R +
               R ^ (-(α : ℝ)) * supNormOn (circleArcDeriv 0 R g) S_R +
               holderSeminormOn α (circleArcDeriv 0 R g) S_R) := by
  obtain ⟨C0, hC0, hper_bnd⟩ := circle_singleLayer_rescaled_bounds_periodic hα0 hα1
  refine ⟨C0, hC0, fun {R d} hd hdR {g} hg ↦ ?_⟩
  dsimp only
  exact spherical_c2_bounds_of_periodic hα0 hα1 (hd.trans_le hdR) hC0 hg
    fun hp hc hh ↦ hper_bnd hd hdR hp hc hh

/-- Apollonius / Kelvin distance relation `‖y - x^*‖ = (R / ‖x‖) * ‖y - x‖` for `‖y‖ = R`
and `x ≠ 0`. -/
theorem norm_sub_sphereInversion_on_sphere {R : ℝ} (hR : 0 < R)
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) (hy : ‖y‖ = R) :
    ‖y - sphereInversion R x‖ = (R / ‖x‖) * ‖y - x‖ := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [sphereInversion_def, norm_sub_sq_real, mul_pow, norm_sub_sq_real, hy,
    norm_smul, Real.norm_of_nonneg (by positivity), real_inner_smul_right]
  field_simp [hx_pos.ne']; ring

/-- Boundary simplification of `neumannGreenKernel R x y` for `‖y‖ = R`, `x ≠ 0`, and `y ≠ x`
(line 981 of `holder1906.tex`). -/
theorem neumannGreenKernel_on_sphere {R : ℝ} (hR : 0 < R)
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) (hy : ‖y‖ = R) (hxy : y ≠ x) :
    neumannGreenKernel R x y =
      -(Real.pi)⁻¹ * Real.log ‖y - x‖ + (2 * Real.pi)⁻¹ * Real.log ‖x‖ +
        (-(2 * Real.pi)⁻¹ * Real.log R + (4 * Real.pi)⁻¹) := by
  have hpi : R ^ 2 / (4 * Real.pi * R ^ 2) = (4 * Real.pi)⁻¹ := by
    field_simp [hR.ne', Real.pi_ne_zero]
  rw [neumannGreenKernel_def, fundamentalSolution2D_def, neumannCorrector_def, hy,
    norm_sub_sphereInversion_on_sphere hR hx hy,
    Real.log_mul (div_pos hR (norm_pos_iff.mpr hx)).ne'
      (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)).ne',
    Real.log_div hR.ne' (norm_pos_iff.mpr hx).ne', hpi]
  ring

/-- Involution `(x^*)^* = x` of `sphereInversion R` for `R ≠ 0` and `x ≠ 0`. -/
theorem sphereInversion_involutive {R : ℝ} (hR : R ≠ 0) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ≠ 0) :
    sphereInversion R (sphereInversion R x) = x := by
  have hx_ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  rw [sphereInversion_def, sphereInversion_def, norm_smul, Real.norm_eq_abs,
    abs_div, abs_sq, abs_sq, smul_smul]
  have hscalar : R ^ 2 / (R ^ 2 / ‖x‖ ^ 2 * ‖x‖) ^ 2 * (R ^ 2 / ‖x‖ ^ 2) = 1 := by
    field_simp [hR, hx_ne]
  rw [hscalar, one_smul]

/-- Kelvin symmetry `G_N(x^*, y) = G_N(x, y)` of the Neumann Green's function across `∂B(0, R)`
for `R ≠ 0` and `x ≠ 0`. -/
theorem neumannGreenKernel_sphereInversion_left {R : ℝ} (hR : R ≠ 0)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) (y : EuclideanSpace ℝ (Fin 2)) :
    neumannGreenKernel R (sphereInversion R x) y = neumannGreenKernel R x y := by
  rw [neumannGreenKernel_def, neumannGreenKernel_def, fundamentalSolution2D_def,
    fundamentalSolution2D_def, neumannCorrector_def, neumannCorrector_def,
    sphereInversion_involutive hR hx]
  ring

/-- Pointwise `C^{2,α}` bounds on `annulusSet 0 R (R + d)` (`0 < d ≤ R`) for the Neumann Green's
function layer potential `u_G(x) = R ∫_{-π}^{π} g(τ) G_N(x, R e^{iτ}) dτ`. -/
theorem circle_neumann_green_pointwise_periodic {α : ℝ≥0} (hα0 : 0 < (α : ℝ))
    (hα1 : (α : ℝ) < 1) :
    ∃ C > 0, ∀ {R d : ℝ}, 0 < d → d ≤ R →
      ∀ {g : ℝ → ℝ}, Function.Periodic g (2 * Real.pi) → ContDiff ℝ 1 g →
        IsPeriodicHolder α (deriv g) →
        let u_G : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
          R * ∫ τ in (-Real.pi)..Real.pi,
            g τ * neumannGreenKernel R x (circleParam 0 R τ)
        let Ω : Set (EuclideanSpace ℝ (Fin 2)) := annulusSet 0 R (R + d)
        let N₁ : ℝ := periodicSupNorm g + periodicHolderSeminorm α g
        let N₂ : ℝ := N₁ + periodicSupNorm (deriv g) + periodicHolderSeminorm α (deriv g)
        (∀ x ∈ Ω, DifferentiableAt ℝ u_G x) ∧
        (∀ x ∈ Ω, DifferentiableAt ℝ (fderiv ℝ u_G) x) ∧
        (∀ x ∈ Ω, ‖fderiv ℝ u_G x‖ ≤ C * N₁) ∧
        (∀ x ∈ Ω, ∀ y ∈ Ω,
          dist (fderiv ℝ u_G x) (fderiv ℝ u_G y) ≤ C * R ^ (-(α : ℝ)) * N₁ * dist x y ^ (α : ℝ)) ∧
        (∀ x ∈ Ω, ‖iteratedFDeriv ℝ 2 u_G x‖ ≤ C * R⁻¹ * N₂) ∧
        (∀ x ∈ Ω, ∀ y ∈ Ω,
          dist (iteratedFDeriv ℝ 2 u_G x) (iteratedFDeriv ℝ 2 u_G y) ≤
            C * R ^ (-1 - (α : ℝ)) * N₂ * dist x y ^ (α : ℝ)) := by
  obtain ⟨C1, hC1, hpt⟩ := unitCircle_singleLayer_c2_pointwise hα0 hα1
  obtain ⟨M₁₀, H₁₀, M₂₀, H₂₀, hM₁₀, hH₁₀, hM₂₀, hH₂₀, hv1, hv2, hf1, hf2, hf3, hf4⟩ :=
    log_norm_annulus_c2_bounds hα1
  set Ctot : ℝ := C1 + M₁₀ + H₁₀ + M₂₀ + H₂₀
  refine ⟨Ctot, by dsimp [Ctot]; positivity, fun {R d} hd hdR {g} hper hg hd_hol ↦ ?_⟩
  have hR : 0 < R := hd.trans_le hdR
  obtain ⟨hw1, hw2, hwf1, hwf2, hwf3, hwf4⟩ := hpt hper hg hd_hol
  have hper_d := periodic_deriv_of_periodic hper (hg.differentiable (by decide))
  have hsup_nn := periodicSupNorm_nonneg hper hg.continuous
  have hhol_nn := periodicHolderSeminorm_nonneg α g
  have hdsup_nn := periodicSupNorm_nonneg hper_d (hg.continuous_deriv le_rfl)
  have hdhol_nn := periodicHolderSeminorm_nonneg α (deriv g)
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := annulusSet 0 R (R + d)
  set N₁ : ℝ := periodicSupNorm g + periodicHolderSeminorm α g
  set N₂ : ℝ := N₁ + periodicSupNorm (deriv g) + periodicHolderSeminorm α (deriv g)
  have hN1 : 0 ≤ N₁ := add_nonneg hsup_nn hhol_nn
  have hN2 : 0 ≤ N₂ := by dsimp [N₂]; linarith
  have hsup_le_N1 : periodicSupNorm g ≤ N₁ := by dsimp [N₁]; linarith
  have hsup_le_N2 : periodicSupNorm g ≤ N₂ := hsup_le_N1.trans (by dsimp [N₂]; linarith)
  let u_R : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ R * ∫ τ in (-Real.pi)..Real.pi,
    g τ * Real.log ‖circleParam 0 R τ - x‖
  let u_R_aux : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    R * Real.log R * (∫ τ in (-Real.pi)..Real.pi, g τ) +
    R * ∫ τ in (-Real.pi)..Real.pi,
      g τ * Real.log ‖Complex.exp (Complex.I * τ) - ((R⁻¹ : ℝ) : ℂ) * planeToComplex x‖
  let V₀ : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ R * Real.log R + R * Real.log ‖((R⁻¹ : ℝ) : ℂ) * planeToComplex x‖
  let c_g : ℝ := (2 * Real.pi)⁻¹ * (∫ τ in (-Real.pi)..Real.pi, g τ)
  let c_const : ℝ :=
    R * (-(2 * Real.pi)⁻¹ * Real.log R + (4 * Real.pi)⁻¹) * (∫ τ in (-Real.pi)..Real.pi, g τ)
  let u_G : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ R * ∫ τ in (-Real.pi)..Real.pi,
    g τ * neumannGreenKernel R x (circleParam 0 R τ)
  have huG_eq : ∀ x ∈ Ω, u_G x = -(Real.pi)⁻¹ * u_R x + c_g * V₀ x + c_const := fun x hx ↦ by
    rw [mem_annulusSet_iff, dist_zero_right] at hx
    have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (by linarith [hx.1])
    have hV₀_eq : V₀ x = R * Real.log ‖x‖ := by
      dsimp [V₀]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hR.le),
        LinearIsometryEquiv.norm_map, Real.log_mul (inv_pos.mpr hR).ne'
          (norm_ne_zero_iff.mpr hx_ne), Real.log_inv]; ring
    have hsphere_norm : ∀ τ : ℝ, ‖circleParam 0 R τ‖ = R := fun τ ↦
      mem_sphere_zero_iff_norm.mp (circleParam_mem_sphere 0 hR.le τ)
    have hdiff_ne : ∀ τ : ℝ, ‖circleParam 0 R τ - x‖ ≠ 0 := fun τ ↦ by
      have h := norm_sub_norm_le x (circleParam 0 R τ)
      rw [hsphere_norm τ, ← norm_sub_rev] at h
      exact ne_of_gt (by linarith [hx.1])
    have hsplit : ∀ τ : ℝ,
        g τ * neumannGreenKernel R x (circleParam 0 R τ) =
          (-(Real.pi)⁻¹) * (g τ * Real.log ‖circleParam 0 R τ - x‖) +
          g τ * ((2 * Real.pi)⁻¹ * Real.log ‖x‖ +
            (-(2 * Real.pi)⁻¹ * Real.log R + (4 * Real.pi)⁻¹)) := fun τ ↦ by
      have hxy : circleParam 0 R τ ≠ x := fun h ↦ by
        have hn := hsphere_norm τ; rw [h] at hn; linarith [hx.1]
      exact (congrArg (g τ * ·)
        (neumannGreenKernel_on_sphere hR hx_ne (hsphere_norm τ) hxy)).trans (by ring)
    have hcp_cont : Continuous (circleParam 0 R) := by
      rw [funext (circleParam_def 0 R)]; fun_prop
    dsimp [u_G, u_R, c_g, c_const]; simp_rw [hsplit]
    rw [intervalIntegral.integral_add
        (f := fun τ ↦ (-(Real.pi)⁻¹) * (g τ * Real.log ‖circleParam 0 R τ - x‖))
        (g := fun τ ↦ g τ * ((2 * Real.pi)⁻¹ * Real.log ‖x‖ +
          (-(2 * Real.pi)⁻¹ * Real.log R + (4 * Real.pi)⁻¹)))
        ((Continuous.const_mul (hg.continuous.mul
          (Continuous.log (hcp_cont.sub continuous_const).norm hdiff_ne))
          _).intervalIntegrable _ _)
        ((hg.continuous.mul continuous_const).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const, hV₀_eq]; ring
  obtain ⟨hd_aux1, hd_aux2, huR1, huR2, huR3, huR4⟩ := rescaled_annulus_bounds (r₁ := 1) (r₂ := 2)
    hα0 hR zero_le_one (by positivity) (by positivity) (by positivity) (by positivity)
    (isOpen_annulusSet_plane 0 R (R + d)) (fun x hx ↦ exterior_annulus_mem hR hdR hx)
    hw1 hw2 hwf1 hwf2 hwf3 hwf4
  obtain ⟨hd_V0, hd2_V0, hv1', hv2', hv3', hv4'⟩ := rescaled_annulus_bounds (r₁ := 1) (r₂ := 2)
    hα0 hR zero_le_one hM₁₀ hH₁₀ hM₂₀ hH₂₀
    (isOpen_annulusSet_plane 0 R (R + d)) (fun x hx ↦ exterior_annulus_mem hR hdR hx)
    hv1 hv2 hf1 hf2 hf3 hf4
  have hev_uR : ∀ x ∈ Ω, u_R =ᶠ[𝓝 x] u_R_aux := fun x hx ↦
    Filter.eventuallyEq_of_mem ((isOpen_annulusSet_plane 0 R (R + d)).mem_nhds hx) fun y hy ↦
      rescaled_singleLayer_identity hR hg.continuous
        (by rw [mem_annulusSet_iff, dist_zero_right] at hy; exact hy.1.ne')
  have huR_congr1 : ∀ x ∈ Ω, fderiv ℝ u_R x = fderiv ℝ u_R_aux x :=
    fun x hx ↦ (hev_uR x hx).fderiv_eq
  have hev_fd1 : ∀ x ∈ Ω, fderiv ℝ u_R =ᶠ[𝓝 x] fderiv ℝ u_R_aux :=
    fun x hx ↦ Filter.eventuallyEq_of_mem ((isOpen_annulusSet_plane 0 R (R + d)).mem_nhds hx)
      huR_congr1
  have huR_congr2 : ∀ x ∈ Ω, iteratedFDeriv ℝ 2 u_R x = iteratedFDeriv ℝ 2 u_R_aux x :=
    fun x hx ↦ by
      ext m; rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, (hev_fd1 x hx).fderiv_eq]
  have hd_uR : ∀ x ∈ Ω, DifferentiableAt ℝ u_R x :=
    fun x hx ↦ (hev_uR x hx).differentiableAt_iff.mpr (hd_aux1 x hx)
  have hd2_uR : ∀ x ∈ Ω, DifferentiableAt ℝ (fderiv ℝ u_R) x :=
    fun x hx ↦ (hev_fd1 x hx).differentiableAt_iff.mpr (hd_aux2 x hx)
  have hev_uG : ∀ x ∈ Ω, u_G =ᶠ[𝓝 x] fun y ↦ -(Real.pi)⁻¹ * u_R y + c_g * V₀ y + c_const :=
    fun x hx ↦ Filter.eventuallyEq_of_mem ((isOpen_annulusSet_plane 0 R (R + d)).mem_nhds hx)
      huG_eq
  have hd_uG : ∀ x ∈ Ω, DifferentiableAt ℝ u_G x := fun x hx ↦
    (hev_uG x hx).differentiableAt_iff.mpr
      ((((hd_uR x hx).const_mul _).add ((hd_V0 x hx).const_mul _)).add_const _)
  have hfd1_eq : ∀ x ∈ Ω, fderiv ℝ u_G x = (-(Real.pi)⁻¹) • fderiv ℝ u_R x + c_g • fderiv ℝ V₀ x :=
    fun x hx ↦ by
      rw [(hev_uG x hx).fderiv_eq, fderiv_add_const,
        show fderiv ℝ (fun y ↦ -(Real.pi)⁻¹ * u_R y + c_g * V₀ y) x =
          fderiv ℝ ((fun y ↦ -(Real.pi)⁻¹ * u_R y) + (fun y ↦ c_g * V₀ y)) x from rfl,
        fderiv_add ((hd_uR x hx).const_mul (-(Real.pi)⁻¹)) ((hd_V0 x hx).const_mul c_g),
        fderiv_const_mul (hd_uR x hx) (-(Real.pi)⁻¹), fderiv_const_mul (hd_V0 x hx) c_g]
  have hd2_uG : ∀ x ∈ Ω, DifferentiableAt ℝ (fderiv ℝ u_G) x := fun x hx ↦
    (Filter.eventuallyEq_of_mem ((isOpen_annulusSet_plane 0 R (R + d)).mem_nhds hx)
      hfd1_eq).differentiableAt_iff.mpr
      (((hd2_uR x hx).const_smul (-(Real.pi)⁻¹)).fun_add ((hd2_V0 x hx).const_smul c_g))
  have hfd2_eq : ∀ x ∈ Ω, iteratedFDeriv ℝ 2 u_G x =
      (-(Real.pi)⁻¹) • iteratedFDeriv ℝ 2 u_R x + c_g • iteratedFDeriv ℝ 2 V₀ x := fun x hx ↦ by
    ext m; rw [iteratedFDeriv_two_apply,
      (Filter.eventuallyEq_of_mem ((isOpen_annulusSet_plane 0 R (R + d)).mem_nhds hx)
        hfd1_eq).fderiv_eq]
    have hsum : fderiv ℝ (fun y ↦ -(Real.pi)⁻¹ • fderiv ℝ u_R y + c_g • fderiv ℝ V₀ y) x =
        (-(Real.pi)⁻¹) • fderiv ℝ (fderiv ℝ u_R) x + c_g • fderiv ℝ (fderiv ℝ V₀) x := by
      have hadd := fderiv_add ((hd2_uR x hx).const_smul (-(Real.pi)⁻¹))
        ((hd2_V0 x hx).const_smul c_g)
      rwa [fderiv_const_smul (hd2_uR x hx) (-(Real.pi)⁻¹),
        fderiv_const_smul (hd2_V0 x hx) c_g] at hadd
    rw [hsum]; simp [iteratedFDeriv_two_apply]
  have hcg_bd : |c_g| ≤ periodicSupNorm g := by
    have h1 := intervalIntegral.abs_integral_le_integral_abs
      (f := g) (a := -Real.pi) (b := Real.pi) (μ := volume) (by linarith [Real.pi_pos])
    have h2 : (∫ τ in (-Real.pi)..Real.pi, |g τ|) ≤
        ∫ _ in (-Real.pi)..Real.pi, periodicSupNorm g :=
      intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
        (hg.continuous.abs.intervalIntegrable _ _) intervalIntegrable_const fun τ _ ↦
        abs_le_periodicSupNorm hper hg.continuous τ
    simp only [intervalIntegral.integral_const, smul_eq_mul] at h2
    dsimp [c_g]; rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹)]
    exact (mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)).trans_eq
      (by field_simp [Real.pi_ne_zero]; ring)
  have hpi1 : Real.pi⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
  have hcomb : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u v : E} {A B N S : ℝ},
      0 ≤ N → 0 ≤ B → 0 ≤ S → A + B ≤ Ctot → periodicSupNorm g ≤ N →
      ‖u‖ ≤ A * (N * S) → ‖v‖ ≤ B * S → ‖(-(Real.pi)⁻¹) • u + c_g • v‖ ≤ Ctot * (N * S) := by
    intro E _ _ u v A B N S hN hB hS hAB hgN hu hv
    have h1 : ‖(-(Real.pi)⁻¹) • u + c_g • v‖ ≤ 1 * (A * (N * S)) + periodicSupNorm g * (B * S) :=
      ((norm_add_le _ _).trans (by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_neg, abs_of_pos (inv_pos.mpr Real.pi_pos)])).trans (by gcongr)
    have h2 : periodicSupNorm g * (B * S) ≤ N * (B * S) :=
      mul_le_mul_of_nonneg_right hgN (mul_nonneg hB hS)
    exact (h1.trans (by linarith)).trans ((show 1 * (A * (N * S)) + N * (B * S) = (A + B) * (N * S)
      by ring).trans_le (mul_le_mul_of_nonneg_right hAB (mul_nonneg hN hS)))
  refine ⟨hd_uG, hd2_uG,
    fun x hx ↦ by
      rw [hfd1_eq x hx]; have h1 := huR1 x hx; rw [← huR_congr1 x hx] at h1
      exact (hcomb (A := C1) (B := M₁₀) (N := N₁) (S := 1) hN1 hM₁₀ zero_le_one
        (by dsimp [Ctot]; linarith) hsup_le_N1 (h1.trans_eq (by ring))
        ((hv1' x hx).trans_eq (by ring))).trans_eq (by ring),
    fun x hx y hy ↦ by
      rw [dist_eq_norm, hfd1_eq x hx, hfd1_eq y hy,
        show ((-(Real.pi)⁻¹) • fderiv ℝ u_R x + c_g • fderiv ℝ V₀ x) -
          ((-(Real.pi)⁻¹) • fderiv ℝ u_R y + c_g • fderiv ℝ V₀ y) =
          (-(Real.pi)⁻¹) • (fderiv ℝ u_R x - fderiv ℝ u_R y) +
            c_g • (fderiv ℝ V₀ x - fderiv ℝ V₀ y) by module]
      have h1 := huR2 x hx y hy; rw [← huR_congr1 x hx, ← huR_congr1 y hy, dist_eq_norm] at h1
      have h2 := hv2' x hx y hy; rw [dist_eq_norm] at h2
      exact (hcomb (A := C1) (B := H₁₀) (N := N₁) (S := R ^ (-(α : ℝ)) * dist x y ^ (α : ℝ))
        hN1 hH₁₀ (by positivity) (by dsimp [Ctot]; linarith) hsup_le_N1
        (h1.trans_eq (by ring)) (h2.trans_eq (by ring))).trans_eq (by ring),
    fun x hx ↦ by
      rw [hfd2_eq x hx]; have h1 := huR3 x hx; rw [← huR_congr2 x hx] at h1
      exact (hcomb (A := C1) (B := M₂₀) (N := N₂) (S := R⁻¹) hN2 hM₂₀ (by positivity)
        (by dsimp [Ctot]; linarith) hsup_le_N2 (h1.trans_eq (by ring))
        ((hv3' x hx).trans_eq (by ring))).trans_eq (by ring),
    fun x hx y hy ↦ by
      rw [dist_eq_norm, hfd2_eq x hx, hfd2_eq y hy,
        show ((-(Real.pi)⁻¹) • iteratedFDeriv ℝ 2 u_R x + c_g • iteratedFDeriv ℝ 2 V₀ x) -
          ((-(Real.pi)⁻¹) • iteratedFDeriv ℝ 2 u_R y + c_g • iteratedFDeriv ℝ 2 V₀ y) =
          (-(Real.pi)⁻¹) • (iteratedFDeriv ℝ 2 u_R x - iteratedFDeriv ℝ 2 u_R y) +
            c_g • (iteratedFDeriv ℝ 2 V₀ x - iteratedFDeriv ℝ 2 V₀ y) by module]
      have h1 := huR4 x hx y hy; rw [← huR_congr2 x hx, ← huR_congr2 y hy, dist_eq_norm] at h1
      have h2 := hv4' x hx y hy; rw [dist_eq_norm] at h2
      exact (hcomb (A := C1) (B := H₂₀) (N := N₂) (S := R ^ (-1 - (α : ℝ)) * dist x y ^ (α : ℝ))
        hN2 hH₂₀ (by positivity) (by dsimp [Ctot]; linarith) hsup_le_N2
        (h1.trans_eq (by ring)) (h2.trans_eq (by ring))).trans_eq (by ring)⟩

/-- **Proposition 5.6** (`prop11`, lines 971–984 of `holder1906.tex`): rescaled `C^{2,α}`
bounds on `Ω = annulusSet 0 R (R + d)` (`0 < d ≤ R`) for the circular Neumann Green's function
layer potential `u_G(x) = R ∫_{-π}^{π} g(R e^{iτ}) G_N(x, R e^{iτ}) dτ` with
`g ∈ C^{1,α}(∂B(0, R))`. -/
theorem circle_neumann_green_bounds {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    ∃ C > 0, ∀ {R d : ℝ}, 0 < d → d ≤ R →
      ∀ {g : EuclideanSpace ℝ (Fin 2) → ℝ}, IsCircleC1Holder α 0 R g →
        let u_G : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
          R * ∫ τ in (-Real.pi)..Real.pi,
            g (circleParam 0 R τ) * neumannGreenKernel R x (circleParam 0 R τ)
        let Ω : Set (EuclideanSpace ℝ (Fin 2)) := annulusSet 0 R (R + d)
        let S_R : Set (EuclideanSpace ℝ (Fin 2)) := Metric.sphere 0 R
        supNormOn (fderiv ℝ u_G) Ω ≤
          C * (supNormOn g S_R + R ^ (α : ℝ) * holderSeminormOn α g S_R) ∧
        c1HolderSeminormOn α u_G Ω ≤
          C * (R ^ (-(α : ℝ)) * supNormOn g S_R + holderSeminormOn α g S_R) ∧
        supNormOn (iteratedFDeriv ℝ 2 u_G) Ω ≤
          C * (R⁻¹ * supNormOn g S_R + R ^ ((α : ℝ) - 1) * holderSeminormOn α g S_R +
               supNormOn (circleArcDeriv 0 R g) S_R +
               R ^ (α : ℝ) * holderSeminormOn α (circleArcDeriv 0 R g) S_R) ∧
        c2HolderSeminormOn α u_G Ω ≤
          C * (R ^ (-1 - (α : ℝ)) * supNormOn g S_R + R⁻¹ * holderSeminormOn α g S_R +
               R ^ (-(α : ℝ)) * supNormOn (circleArcDeriv 0 R g) S_R +
               holderSeminormOn α (circleArcDeriv 0 R g) S_R) := by
  obtain ⟨C0, hC0, hpt⟩ := circle_neumann_green_pointwise_periodic hα0 hα1
  refine ⟨C0, hC0, fun {R d} hd hdR {g} hg ↦ ?_⟩
  dsimp only
  have hR : 0 < R := hd.trans_le hdR
  refine spherical_c2_bounds_of_periodic hα0 hα1 hR hC0 hg fun hp hc hh ↦ ?_
  obtain ⟨_, _, hf1, hf2, hf3, hf4⟩ := hpt hd hdR hp hc hh
  have hper_d := periodic_deriv_of_periodic hp (hc.differentiable (by decide))
  have h0 := periodicSupNorm_nonneg hp hc.continuous
  have h1 := periodicHolderSeminorm_nonneg α (fun τ ↦ g (circleParam 0 R τ))
  have h2 := periodicSupNorm_nonneg hper_d (hc.continuous_deriv le_rfl)
  have h3 := periodicHolderSeminorm_nonneg α (deriv fun τ ↦ g (circleParam 0 R τ))
  exact c2_bounds_of_pointwise (nonempty_annulusSet_plane hR.le (by linarith))
    (by positivity) (by positivity) hf1 hf2 hf3 hf4

/-- Extract `2π`-periodicity, `C¹` smoothness, and `α`-Hölder derivative regularity of the angular
profile `τ ↦ g (circleParam 0 R τ)` from `IsCircleC1Holder α 0 R g`. -/
theorem IsCircleC1Holder.periodic_profile {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) {R : ℝ} (hR : 0 < R)
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : IsCircleC1Holder α 0 R g) :
    let g₀ : ℝ → ℝ := fun τ ↦ g (circleParam 0 R τ)
    Function.Periodic g₀ (2 * Real.pi) ∧ ContDiff ℝ 1 g₀ ∧ IsPeriodicHolder α (deriv g₀) := by
  let S_R : Set (EuclideanSpace ℝ (Fin 2)) := Metric.sphere 0 R
  let g₀ : ℝ → ℝ := fun τ ↦ g (circleParam 0 R τ)
  have hper0 : Function.Periodic g₀ (2 * Real.pi) := fun τ ↦ by
    dsimp [g₀]; rw [circleParam_periodic]
  rw [isCircleC1Holder_iff] at hg
  have hg₀_cd : ContDiff ℝ 1 g₀ := hg.1
  have hd_hol : MemHolder α (S_R.domRestrict (circleArcDeriv 0 R g)) := hg.2
  have hderiv_eq : deriv g₀ = fun τ ↦ R * circleArcDeriv 0 R g (circleParam 0 R τ) :=
    funext fun τ ↦ deriv_comp_circleParam_eq 0 hR.ne' hg₀_cd τ
  have hhol_td_nonneg : 0 ≤ holderSeminormOn α (circleArcDeriv 0 R g) S_R :=
    holderSeminormOn_nonneg α (circleArcDeriv 0 R g) S_R
  refine ⟨hper0, hg₀_cd, isPeriodicHolder_iff.mpr
    ⟨periodic_deriv_of_periodic hper0 (hg₀_cd.differentiable (by decide)), _,
      holderWith_of_dist_bound
        (M := R ^ (1 + (α : ℝ)) * holderSeminormOn α (circleArcDeriv 0 R g) S_R) (by positivity)
        fun τ₁ τ₂ ↦ ?_⟩⟩
  rw [Real.dist_eq, hderiv_eq, ← mul_sub, abs_mul, abs_of_pos hR]
  have hinc := dist_le_holderSeminormOn hd_hol (circleParam_mem_sphere 0 hR.le τ₁)
    (circleParam_mem_sphere 0 hR.le τ₂)
  rw [Real.dist_eq] at hinc
  calc R * |circleArcDeriv 0 R g (circleParam 0 R τ₁) -
          circleArcDeriv 0 R g (circleParam 0 R τ₂)|
      ≤ R * (holderSeminormOn α (circleArcDeriv 0 R g) S_R *
          ((R * dist τ₁ τ₂) ^ (α : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (hinc.trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow dist_nonneg (circleParam_dist_le 0 hR.le τ₁ τ₂) hα0.le)
            hhol_td_nonneg))
          hR.le
    _ = R ^ (1 + (α : ℝ)) * holderSeminormOn α (circleArcDeriv 0 R g) S_R *
          dist τ₁ τ₂ ^ (α : ℝ) := by
        rw [Real.mul_rpow hR.le dist_nonneg, ← mul_assoc, mul_comm R, ← mul_assoc,
          Real.rpow_add hR 1 (α : ℝ), Real.rpow_one]; ring

/-- Differentiability and `α`-Hölder membership on `Ω = annulusSet 0 R (R + d)` for the circular
Neumann Green's function layer potential of Proposition 5.6 (`prop11`). -/
theorem regular_circle_neumann_green {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    {R d : ℝ} (hd : 0 < d) (hdR : d ≤ R)
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : IsCircleC1Holder α 0 R g) :
    let u_G : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
      R * ∫ τ in (-Real.pi)..Real.pi,
        g (circleParam 0 R τ) * neumannGreenKernel R x (circleParam 0 R τ)
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := annulusSet 0 R (R + d)
    (∀ x ∈ Ω, DifferentiableAt ℝ u_G x) ∧
    (∀ x ∈ Ω, DifferentiableAt ℝ (fderiv ℝ u_G) x) ∧
    MemHolder α (Ω.domRestrict (fderiv ℝ u_G)) ∧
    MemHolder α (Ω.domRestrict (iteratedFDeriv ℝ 2 u_G)) := by
  have hR : 0 < R := hd.trans_le hdR
  obtain ⟨hp, hc, hh⟩ := hg.periodic_profile hα0 hR
  obtain ⟨C0, hC0, hpt⟩ := circle_neumann_green_pointwise_periodic hα0 hα1
  obtain ⟨hd1, hd2, _, hf2, _, hf4⟩ := hpt hd hdR hp hc hh
  let g₀ : ℝ → ℝ := fun τ ↦ g (circleParam 0 R τ)
  let N₁ : ℝ := periodicSupNorm g₀ + periodicHolderSeminorm α g₀
  let N₂ : ℝ := N₁ + periodicSupNorm (deriv g₀) + periodicHolderSeminorm α (deriv g₀)
  have hper_d := periodic_deriv_of_periodic hp (hc.differentiable (by decide))
  have h0 := periodicSupNorm_nonneg hp hc.continuous
  have h1 := periodicHolderSeminorm_nonneg α g₀
  have h2 := periodicSupNorm_nonneg hper_d (hc.continuous_deriv le_rfl)
  have h3 := periodicHolderSeminorm_nonneg α (deriv g₀)
  refine ⟨hd1, hd2,
    ⟨_, holderWith_of_dist_bound (M := C0 * R ^ (-(α : ℝ)) * N₁) (by dsimp [N₁]; positivity)
      fun x y ↦ by simpa [Subtype.dist_eq, g₀, N₁] using hf2 x.1 x.2 y.1 y.2⟩,
    ⟨_, holderWith_of_dist_bound (M := C0 * R ^ (-1 - (α : ℝ)) * N₂) (by dsimp [N₂, N₁]; positivity)
      fun x y ↦ by simpa [Subtype.dist_eq, g₀, N₁, N₂] using hf4 x.1 x.2 y.1 y.2⟩⟩

end Papers.arxiv_1906_09110

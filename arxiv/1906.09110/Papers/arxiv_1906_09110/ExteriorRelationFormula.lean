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

public import Papers.arxiv_1906_09110.Defs
public import Papers.arxiv_1906_09110.RelationFormula
public import Papers.arxiv_1906_09110.ConjugateConvHolder
public import Papers.arxiv_1906_09110.PoissonSingleLayerHolder
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.Gradient

/-!
# Exterior Relation Formulas and Annulus Multiplier Regularity

This module formalizes the exterior relation formulas on `{1 < ‖x‖}` (Remark 1.5, lines 398–403 of
`holder1906.tex`) together with `C^{0,α}` annulus distance bounds for the exterior Poisson and
conjugate Poisson convolutions and `C^{1,α}` bounds for the polar frame multipliers
`⟪c, x⟫_ℝ / ‖x‖^2` on `A₁₂ = {1 < ‖x‖ < 2}`. All results are proved unconditionally under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_1906_09110.exterior_relation_formula_dirichlet`: polar gradient formula for the
  exterior Dirichlet Poisson integral on `{1 < ‖x‖}` in terms of `g'`.
* `Papers.arxiv_1906_09110.exterior_relation_formula_neumann`: polar gradient formula for the
  exterior single-layer logarithmic integral `diskNeumannIntegral g` on `{1 < ‖x‖}`.
* `Papers.arxiv_1906_09110.grad_exteriorPoisson_polar_frame`,
  `Papers.arxiv_1906_09110.grad_exteriorConjugate_polar_frame`: Cartesian-frame gradient
  decompositions of the exterior Poisson and conjugate convolutions along `x / ‖x‖^2` and
  `(I * x) / ‖x‖^2` (with polar norm helper `norm_polar_mul_exp`).

## Source correspondence

* Section 1.2, Remark 1.5 (lines 398–403 of `holder1906.tex`): exterior relation formulas for
  `|x| > 1`.
* Section 4, Propositions 4.1–4.3 (`prop5`, `prop6`, `prop7`): Cartesian annulus increment bounds
  used in Propositions 4.4 and 4.5.
-/

public section

noncomputable section

namespace Papers.arxiv_1906_09110

open Complex Filter InnerProductSpace MeasureTheory Metric Real Set
open scoped Gradient Interval NNReal Topology

/-! ### Annulus `{1 < ‖z‖ < 2}` and Periodic Hölder Helpers -/

/-- The standard exterior unit annulus `A₁₂ = {z ∈ ℂ : 1 < ‖z‖ ∧ ‖z‖ < 2}`. -/
@[expose]
def exteriorUnitAnnulus : Set ℂ := {z : ℂ | 1 < ‖z‖ ∧ ‖z‖ < 2}

/-- Membership characterization for `exteriorUnitAnnulus`. -/
@[simp]
theorem mem_exteriorUnitAnnulus_iff {z : ℂ} :
    z ∈ exteriorUnitAnnulus ↔ 1 < ‖z‖ ∧ ‖z‖ < 2 := Iff.rfl

/-- `exteriorUnitAnnulus` is an open subset of `ℂ`. -/
theorem isOpen_exteriorUnitAnnulus : IsOpen exteriorUnitAnnulus :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

/-- Polar decomposition `x = ‖x‖ * exp (I * arg x)` for `x : ℂ`. -/
theorem polar_decomp_complex (x : ℂ) :
    x = (‖x‖ : ℂ) * Complex.exp (Complex.I * Complex.arg x) :=
  (Complex.norm_mul_exp_arg_mul_I x).symm.trans (by ring_nf)

/-- `HolderWith` certificate from a real distance-power inequality. -/
theorem holderWith_of_dist_bound {E F : Type*} [PseudoMetricSpace E] [MetricSpace F]
    {α : ℝ≥0} {f : E → F} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ x y : E, dist (f x) (f y) ≤ M * dist x y ^ (α : ℝ)) :
    HolderWith M.toNNReal α f := fun x y ↦ by
  rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg (NNReal.coe_nonneg α),
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _), Real.coe_toNNReal M hM]
  exact ENNReal.ofReal_le_ofReal (h x y)

/-- `holderSeminormOn` upper bound from a pointwise distance inequality on `S`. -/
theorem holderSeminormOn_le_of_dist_bound {E F : Type*} [PseudoMetricSpace E]
    [MetricSpace F] {α : ℝ≥0} {f : E → F} {S : Set E} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ x ∈ S, ∀ y ∈ S, dist (f x) (f y) ≤ M * dist x y ^ (α : ℝ)) :
    holderSeminormOn α f S ≤ M :=
  holderSeminormOn_le_of_holderOnWith hM fun x hx y hy ↦
    holderWith_of_dist_bound (f := S.domRestrict f) hM
      (fun a b ↦ h a.1 a.2 b.1 b.2) ⟨x, hx⟩ ⟨y, hy⟩

/-- Nonnegativity of `periodicHolderSeminorm`. -/
theorem periodicHolderSeminorm_nonneg (α : ℝ≥0) (g : ℝ → ℝ) :
    0 ≤ periodicHolderSeminorm α g := by
  rw [periodicHolderSeminorm_def]; exact NNReal.coe_nonneg _

/-- Nonnegativity of `periodicSupNorm` for a continuous `2π`-periodic function. -/
theorem periodicSupNorm_nonneg {g : ℝ → ℝ}
    (hper : Function.Periodic g (2 * Real.pi)) (hcont : Continuous g) :
    0 ≤ periodicSupNorm g :=
  (abs_nonneg (g 0)).trans (abs_le_periodicSupNorm hper hcont 0)

/-- The derivative of a differentiable `2π`-periodic function is `2π`-periodic. -/
theorem periodic_deriv_of_periodic {f : ℝ → ℝ}
    (hper : Function.Periodic f (2 * Real.pi)) (hf : Differentiable ℝ f) :
    Function.Periodic (deriv f) (2 * Real.pi) := fun t ↦ by
  have h1 := (hf (t + 2 * Real.pi)).hasDerivAt.comp t ((hasDerivAt_id t).add_const (2 * Real.pi))
  rw [mul_one] at h1
  exact (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ (hper s).symm)).deriv.symm

/-- Every `2π`-periodic `C¹` function belongs to `IsPeriodicHolder α` for `0 ≤ α ≤ 1`. -/
theorem isPeriodicHolder_of_periodic_contDiff_one {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    {f : ℝ → ℝ} (hper : Function.Periodic f (2 * Real.pi)) (hf : ContDiff ℝ 1 f) :
    IsPeriodicHolder α f := by
  refine isPeriodicHolder_iff.mpr ⟨hper, ?_⟩
  have hper_d := periodic_deriv_of_periodic hper (hf.differentiable (by decide))
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
    (hf.continuous_deriv le_rfl).continuousOn
  set L : ℝ := max B 0; have hL : 0 ≤ L := le_max_right B 0
  have hlip : LipschitzWith L.toNNReal f :=
    lipschitzWith_of_nnNorm_deriv_le (hf.differentiable (by decide)) fun t ↦ by
      obtain ⟨z, hz, hfz⟩ := hper_d.exists_mem_Ico₀ (by positivity : 0 < 2 * Real.pi) t
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal L hL, hfz]
      exact (hB z (Ico_subset_Icc_self hz)).trans (le_max_left B 0)
  set M : ℝ := max L (2 * periodicSupNorm f); have hM : 0 ≤ M := hL.trans (le_max_left _ _)
  refine ⟨M.toNNReal, holderWith_of_dist_bound hM fun x y ↦ ?_⟩
  by_cases hle1 : dist x y ≤ 1
  · have h1 : dist (f x) (f y) ≤ L * dist x y := by
      simpa [Real.coe_toNNReal L hL] using hlip.dist_le_mul x y
    have hrpow : dist x y ≤ dist x y ^ (α : ℝ) := by
      rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with hd0 | hdpos
      · rw [← hd0]; exact Real.rpow_nonneg le_rfl _
      · simpa using Real.rpow_le_rpow_of_exponent_ge hdpos hle1 hα1
    exact h1.trans ((mul_le_mul_of_nonneg_left hrpow hL).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg dist_nonneg _)))
  · push Not at hle1
    have h1 : dist (f x) (f y) ≤ 2 * periodicSupNorm f := by
      rw [Real.dist_eq]; exact (abs_sub _ _).trans (by
        linarith [abs_le_periodicSupNorm hper hf.continuous x,
          abs_le_periodicSupNorm hper hf.continuous y])
    have hrpow : (1 : ℝ) ≤ dist x y ^ (α : ℝ) := Real.one_le_rpow hle1.le (NNReal.coe_nonneg α)
    have hsup_nn : 0 ≤ 2 * periodicSupNorm f := by
      linarith [periodicSupNorm_nonneg hper hf.continuous]
    exact (h1.trans (by simpa using mul_le_mul_of_nonneg_left hrpow hsup_nn)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _))

private lemma exp_I_two_pi : Complex.exp (Complex.I * (2 * Real.pi)) = 1 := by
  rw [mul_comm]; exact Complex.exp_two_pi_mul_I

/-- Norm of `(r : ℂ) * exp(I * φ)` for `r ≥ 0`. -/
theorem norm_polar_mul_exp {r : ℝ} (hr : 0 ≤ r) (φ : ℝ) :
    ‖(r : ℂ) * Complex.exp (Complex.I * φ)‖ = r := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr, Complex.norm_exp_I_mul_ofReal, mul_one]

private lemma norm_polar_sub_same_angle {r₁ r₂ : ℝ} (φ : ℝ) :
    ‖(r₁ : ℂ) * Complex.exp (Complex.I * φ) - (r₂ : ℂ) * Complex.exp (Complex.I * φ)‖ =
      |r₁ - r₂| := by
  rw [show (r₁ : ℂ) * Complex.exp (Complex.I * φ) - (r₂ : ℂ) * Complex.exp (Complex.I * φ) =
      ((r₁ - r₂ : ℝ) : ℂ) * Complex.exp (Complex.I * φ) by push_cast; ring,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_I_mul_ofReal, mul_one]

private lemma exteriorPoissonConv_periodic_angle_aux (g : ℝ → ℝ) (r : ℝ) :
    Function.Periodic (fun φ ↦ exteriorPoissonConv g r φ) (2 * Real.pi) := fun φ ↦ by
  dsimp only; rw [exteriorPoissonConv_def, exteriorPoissonConv_def]; congr 1
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  have hexp_per : Complex.exp (Complex.I * ((φ + 2 * Real.pi : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (φ : ℂ)) := by
    push_cast; rw [mul_add, Complex.exp_add, exp_I_two_pi, mul_one]
  rw [hexp_per]

/-- Pointwise `α`-Hölder increment bound for `exteriorPoissonConv` on `exteriorUnitAnnulus`. -/
theorem exteriorPoisson_dist_annulus {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    ∃ C > 0, ∀ {g : ℝ → ℝ}, IsPeriodicHolder α g →
      ∀ x ∈ exteriorUnitAnnulus, ∀ y ∈ exteriorUnitAnnulus,
        dist (exteriorPoissonConv g ‖x‖ (Complex.arg x))
          (exteriorPoissonConv g ‖y‖ (Complex.arg y)) ≤
          C * periodicHolderSeminorm α g * dist x y ^ (α : ℝ) := by
  obtain ⟨C₁, hC₁, hang⟩ := exteriorPoisson_angular_holder hα0 hα1
  obtain ⟨C₂, hC₂, hrad⟩ := exteriorPoisson_radial_holder hα0 hα1
  refine ⟨C₁ + C₂, by linarith, fun {g} hg ↦ ?_⟩
  have hg_nn : 0 ≤ periodicHolderSeminorm α g := periodicHolderSeminorm_nonneg α g
  have hpt : ∀ x ∈ exteriorUnitAnnulus, ∀ y ∈ exteriorUnitAnnulus, ‖x‖ ≤ ‖y‖ →
      |exteriorPoissonConv g ‖x‖ (Complex.arg x) - exteriorPoissonConv g ‖y‖ (Complex.arg y)| ≤
        (C₁ + C₂) * periodicHolderSeminorm α g * dist x y ^ (α : ℝ) := by
    intro x hx y hy hxy
    let r₁ : ℝ := ‖x‖; let r₂ : ℝ := ‖y‖; let φ₁ : ℝ := Complex.arg x
    obtain ⟨φ₂, hφ_diff, hu_y, hexp_y⟩ :
        ∃ φ₂ : ℝ, |φ₁ - φ₂| ≤ Real.pi ∧
          exteriorPoissonConv g r₂ (Complex.arg y) = exteriorPoissonConv g r₂ φ₂ ∧
          Complex.exp (Complex.I * Complex.arg y) = Complex.exp (Complex.I * φ₂) := by
      have harg₁ : -Real.pi < φ₁ ∧ φ₁ ≤ Real.pi := ⟨Complex.neg_pi_lt_arg x, Complex.arg_le_pi x⟩
      have harg₂ : -Real.pi < Complex.arg y ∧ Complex.arg y ≤ Real.pi :=
        ⟨Complex.neg_pi_lt_arg y, Complex.arg_le_pi y⟩
      by_cases hgt : Real.pi < φ₁ - Complex.arg y
      · refine ⟨Complex.arg y + 2 * Real.pi, abs_le.mpr ⟨by linarith, by linarith⟩,
          (exteriorPoissonConv_periodic_angle_aux g r₂ _).symm, ?_⟩
        push_cast; rw [mul_add, Complex.exp_add, exp_I_two_pi, mul_one]
      · by_cases hlt : φ₁ - Complex.arg y < -Real.pi
        · refine ⟨Complex.arg y - 2 * Real.pi, abs_le.mpr ⟨by linarith, by linarith⟩,
            by simpa [sub_add_cancel] using
              exteriorPoissonConv_periodic_angle_aux g r₂ (Complex.arg y - 2 * Real.pi), ?_⟩
          have heq : Complex.exp (Complex.I * (Complex.arg y : ℂ)) =
              Complex.exp (Complex.I * ((Complex.arg y - 2 * Real.pi : ℝ) : ℂ)) *
                Complex.exp (Complex.I * (2 * Real.pi)) := by
            push_cast; rw [← Complex.exp_add]; ring_nf
          rw [heq, exp_I_two_pi, mul_one]
        · exact ⟨Complex.arg y, abs_le.mpr ⟨by linarith, by linarith⟩, rfl, rfl⟩
    have hx_polar : (r₁ : ℂ) * Complex.exp (Complex.I * φ₁) = x := (polar_decomp_complex x).symm
    have hy_polar : (r₂ : ℂ) * Complex.exp (Complex.I * φ₂) = y := by
      rw [← hexp_y]; exact (polar_decomp_complex y).symm
    have hcos_ge := norm_sub_polar_sq_sub_angular_sq_ge (zero_le_one.trans hx.1.le) hxy φ₁ φ₂
    rw [hy_polar] at hcos_ge; nth_rw 1 [hx_polar] at hcos_ge
    have hang_norm_le :
        ‖(r₁ : ℂ) * Complex.exp (Complex.I * φ₁) - (r₁ : ℂ) * Complex.exp (Complex.I * φ₂)‖ ≤
          dist x y := by
      rw [Complex.dist_eq]
      exact (abs_le_of_sq_le_sq' (by linarith [sq_nonneg (r₂ - r₁)]) (norm_nonneg _)).2
    have hrad_norm_le : |r₂ - r₁| ≤ dist x y := by
      rw [Complex.dist_eq]; exact (abs_norm_sub_norm_le y x).trans_eq (norm_sub_rev y x)
    have hang_term : |exteriorPoissonConv g r₁ φ₁ - exteriorPoissonConv g r₁ φ₂| ≤
        C₁ * periodicHolderSeminorm α g * dist x y ^ (α : ℝ) :=
      (hang hg hx.1 hφ_diff).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) hang_norm_le hα0.le) (by positivity))
    have hrad_term : |exteriorPoissonConv g r₁ φ₂ - exteriorPoissonConv g r₂ φ₂| ≤
        C₂ * periodicHolderSeminorm α g * dist x y ^ (α : ℝ) := by
      rcases eq_or_lt_of_le hxy with heq | hlt
      · have heq' : r₁ = r₂ := heq; rw [heq', sub_self, abs_zero]; positivity
      · rw [abs_sub_comm]; exact (hrad hg φ₂ hx.1 hlt hy.2.le).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (abs_nonneg _) hrad_norm_le hα0.le) (by positivity))
    have htri := abs_sub_le (exteriorPoissonConv g r₁ φ₁)
      (exteriorPoissonConv g r₁ φ₂) (exteriorPoissonConv g r₂ φ₂)
    dsimp only [r₁, r₂, φ₁] at htri hang_term hrad_term; rw [hu_y]; linarith
  intro x hx y hy; rw [Real.dist_eq]
  rcases le_total ‖x‖ ‖y‖ with hxy | hyx
  · exact hpt x hx y hy hxy
  · rw [abs_sub_comm, dist_comm]; exact hpt y hy x hx hyx

private lemma exteriorConjugateConv_periodic_angle_aux {g : ℝ → ℝ}
    (hper : Function.Periodic g (2 * Real.pi)) (r : ℝ) :
    Function.Periodic (exteriorConjugateConv g r) (2 * Real.pi) := fun φ ↦ by
  simp only [exteriorConjugateConv_def]
  exact intervalIntegral.integral_congr fun τ _ ↦ by
    rw [show τ + (φ + 2 * Real.pi) = (τ + φ) + 2 * Real.pi by ring, hper (τ + φ)]

private lemma exteriorConjugateConvComplex_polar_aux {g : ℝ → ℝ}
    (hper : Function.Periodic g (2 * Real.pi)) {r : ℝ} (hr : 0 < r) (φ : ℝ) :
    exteriorConjugateConvComplex g ((r : ℂ) * Complex.exp (Complex.I * φ)) =
      exteriorConjugateConv g r φ := by
  rw [exteriorConjugateConvComplex_def]
  have hexp : Complex.exp ((Complex.arg (Complex.exp (Complex.I * φ)) : ℂ) * Complex.I) =
      Complex.exp (Complex.I * φ) := by
    have h1 := Complex.norm_mul_exp_arg_mul_I (Complex.exp (Complex.I * φ))
    rwa [Complex.norm_exp_I_mul_ofReal, Complex.ofReal_one, one_mul] at h1
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hk_real : Complex.arg (Complex.exp (Complex.I * φ)) = (k : ℝ) * (2 * Real.pi) + φ := by
    have him := congrArg Complex.im hk; simp [Complex.mul_re] at him; linarith
  rw [norm_polar_mul_exp hr.le φ, Complex.arg_real_mul _ hr, hk_real, add_comm]
  exact (exteriorConjugateConv_periodic_angle_aux hper r).int_mul k φ

/-- Pointwise `α`-Hölder increment bound for `exteriorConjugateConvComplex` on
`exteriorUnitAnnulus`. -/
theorem conjugateConv_dist_annulus {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    ∃ C > 0, ∀ {g : ℝ → ℝ}, IsPeriodicHolder α g →
      ∀ x ∈ exteriorUnitAnnulus, ∀ y ∈ exteriorUnitAnnulus,
        dist (exteriorConjugateConvComplex g x) (exteriorConjugateConvComplex g y) ≤
          C * periodicHolderSeminorm α g * dist x y ^ (α : ℝ) := by
  obtain ⟨C₃, hC₃, hrad⟩ := conjugateConv_radial_holder hα0 hα1
  obtain ⟨C₄, hC₄, hang⟩ := conjugateConv_angular_lip hα0 hα1
  refine ⟨10 * C₃ + 75 * C₄, by positivity, fun {g} hg ↦ ?_⟩
  have ⟨hper_g, _⟩ := isPeriodicHolder_iff.mp hg
  set M : ℝ := periodicHolderSeminorm α g
  have hM : 0 ≤ M := periodicHolderSeminorm_nonneg α g
  have hrad_step : ∀ {a b φ B ρ : ℝ}, 1 < a → a ≤ b → b ≤ B → 0 ≤ B → 0 ≤ ρ → |b - a| ≤ ρ →
      |exteriorConjugateConvComplex g ((b : ℂ) * Complex.exp (Complex.I * φ)) -
        exteriorConjugateConvComplex g ((a : ℂ) * Complex.exp (Complex.I * φ))| ≤
        B * C₃ * M * ρ ^ (α : ℝ) := by
    intro a b φ B ρ ha1 hab hbB hB hρ_nn hdiff
    have ha_pos : 0 < a := zero_lt_one.trans ha1
    rw [exteriorConjugateConvComplex_polar_aux hper_g (ha_pos.trans_le hab) φ,
      exteriorConjugateConvComplex_polar_aux hper_g ha_pos φ]
    rcases eq_or_lt_of_le hab with rfl | hlt
    · rw [sub_self, abs_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg hB hC₃.le) hM) (Real.rpow_nonneg hρ_nn _)
    · have hrpow : |b - a| ^ (α : ℝ) ≤ ρ ^ (α : ℝ) :=
        Real.rpow_le_rpow (abs_nonneg _) hdiff hα0.le
      calc |exteriorConjugateConv g b φ - exteriorConjugateConv g a φ|
          ≤ C₃ * b * M * |b - a| ^ (α : ℝ) := hrad hg φ ha1 hlt
        _ ≤ C₃ * B * M * ρ ^ (α : ℝ) := by gcongr
        _ = B * C₃ * M * ρ ^ (α : ℝ) := by ring
  have hpt : ∀ x₁ ∈ exteriorUnitAnnulus, ∀ x₂ ∈ exteriorUnitAnnulus, ‖x₂‖ ≤ ‖x₁‖ →
      |exteriorConjugateConvComplex g x₁ - exteriorConjugateConvComplex g x₂| ≤
        (10 * C₃ + 75 * C₄) * M * dist x₁ x₂ ^ (α : ℝ) := by
    intro x₁ hx₁ x₂ hx₂ hr₁₂
    let r₁ : ℝ := ‖x₁‖; let r₂ : ℝ := ‖x₂‖
    let φ₁ : ℝ := Complex.arg x₁; let φ₂ : ℝ := Complex.arg x₂
    let ρ : ℝ := dist x₁ x₂; have hρ_eq : ρ = ‖x₁ - x₂‖ := Complex.dist_eq x₁ x₂
    have hr_diff : |r₁ - r₂| ≤ ρ := by rw [hρ_eq]; exact abs_norm_sub_norm_le x₁ x₂
    rcases eq_or_lt_of_le (dist_nonneg (x := x₁) (y := x₂)) with hρ0 | hρ_pos
    · rw [dist_eq_zero.mp hρ0.symm, sub_self, abs_zero]
      exact mul_nonneg (mul_nonneg (by positivity) hM) (Real.rpow_nonneg dist_nonneg _)
    have hρ_split : ρ ^ ((α : ℝ) - 1) * ρ = ρ ^ (α : ℝ) := by
      rw [← Real.rpow_add_one hρ_pos.ne', sub_add_cancel]
    by_cases hcase : ρ ≤ r₁ - 1
    · let y : ℂ := (r₁ : ℂ) * Complex.exp (Complex.I * φ₂)
      have hy_norm : ‖y‖ = r₁ := norm_polar_mul_exp (by linarith [hx₁.1]) φ₂
      have hy_x₂ : ‖y - x₂‖ = |r₁ - r₂| := by
        dsimp [y]; rw [polar_decomp_complex x₂]; exact norm_polar_sub_same_angle φ₂
      have hx₁_y : ‖x₁ - y‖ ≤ 2 * ρ := by
        rw [show x₁ - y = (x₁ - x₂) + (x₂ - y) by abel]
        exact (norm_add_le _ _).trans (by rw [← hρ_eq, norm_sub_rev x₂ y, hy_x₂]; linarith)
      have hang_term : |exteriorConjugateConvComplex g x₁ - exteriorConjugateConvComplex g y| ≤
          8 * C₄ * M * ρ ^ (α : ℝ) := by
        have hr1_sq : r₁ ^ 2 ≤ 4 := by nlinarith [hx₁.2]
        have hrpow_mono := Real.rpow_le_rpow_of_nonpos hρ_pos hcase (by linarith : (α : ℝ) - 1 ≤ 0)
        have hnn_rpow : 0 ≤ (r₁ - 1) ^ ((α : ℝ) - 1) :=
          Real.rpow_nonneg (by linarith [hx₁.1]) _
        have h1 : C₄ * r₁ ^ 2 * M ≤ C₄ * 4 * M := by gcongr
        have h2 : C₄ * r₁ ^ 2 * M * (r₁ - 1) ^ ((α : ℝ) - 1) ≤ C₄ * 4 * M * ρ ^ ((α : ℝ) - 1) :=
          mul_le_mul h1 hrpow_mono hnn_rpow (by positivity)
        have h3 : C₄ * r₁ ^ 2 * M * (r₁ - 1) ^ ((α : ℝ) - 1) * ‖x₁ - y‖ ≤
            C₄ * 4 * M * ρ ^ ((α : ℝ) - 1) * (2 * ρ) :=
          mul_le_mul h2 hx₁_y (norm_nonneg _) (by positivity)
        exact ((hang hg hx₁.1 rfl hy_norm).trans h3).trans_eq
          (by rw [← hρ_split]; ring)
      have hrad_term : |exteriorConjugateConvComplex g y - exteriorConjugateConvComplex g x₂| ≤
          2 * C₃ * M * ρ ^ (α : ℝ) := by
        have h := hrad_step (φ := φ₂) hx₂.1 hr₁₂ hx₁.2.le (by norm_num) hρ_pos.le hr_diff
        rwa [← polar_decomp_complex x₂] at h
      have htri := abs_sub_le (exteriorConjugateConvComplex g x₁)
        (exteriorConjugateConvComplex g y) (exteriorConjugateConvComplex g x₂)
      have hconst : (2 * C₃ + 8 * C₄) * (M * ρ ^ (α : ℝ)) ≤
          (10 * C₃ + 75 * C₄) * (M * ρ ^ (α : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hM (Real.rpow_nonneg hρ_pos.le _))
      linarith
    · push Not at hcase
      let r : ℝ := 1 + ρ; have hr_gt1 : 1 < r := by dsimp [r]; linarith
      have hr_le5 : r ≤ 5 := by
        have hρ4 : ρ ≤ 4 := by rw [hρ_eq]; linarith [norm_sub_le x₁ x₂, hx₁.2, hx₂.2]
        dsimp [r]; linarith
      have hr_gt_r₁ : r₁ < r := by dsimp [r]; linarith
      have hr_gt_r₂ : r₂ < r := by dsimp [r]; linarith
      have hr_sub_r₁ : |r - r₁| ≤ ρ := by
        rw [abs_of_pos (sub_pos.mpr hr_gt_r₁)]; dsimp [r, r₁]; linarith [hx₁.1]
      have hr_sub_r₂ : |r - r₂| ≤ ρ := by
        rw [abs_of_pos (sub_pos.mpr hr_gt_r₂)]; dsimp [r, r₂]; linarith [hx₂.1]
      let z₁ : ℂ := (r : ℂ) * Complex.exp (Complex.I * φ₁)
      let z₂ : ℂ := (r : ℂ) * Complex.exp (Complex.I * φ₂)
      have hz₁_norm : ‖z₁‖ = r := norm_polar_mul_exp (by linarith) φ₁
      have hz₂_norm : ‖z₂‖ = r := norm_polar_mul_exp (by linarith) φ₂
      have hz₁_z₂ : ‖z₁ - z₂‖ ≤ 3 * ρ := by
        have hz₁_x₁ : ‖z₁ - x₁‖ = |r - r₁| := by
          dsimp [z₁]; rw [polar_decomp_complex x₁]; exact norm_polar_sub_same_angle φ₁
        have hz₂_x₂ : ‖x₂ - z₂‖ = |r - r₂| := by
          dsimp [z₂]; rw [polar_decomp_complex x₂, abs_sub_comm]
          exact norm_polar_sub_same_angle φ₂
        rw [show z₁ - z₂ = (z₁ - x₁) + ((x₁ - x₂) + (x₂ - z₂)) by abel]
        have htri := (norm_add_le (z₁ - x₁) ((x₁ - x₂) + (x₂ - z₂))).trans
          (add_le_add le_rfl (norm_add_le (x₁ - x₂) (x₂ - z₂)))
        rw [hz₁_x₁, ← hρ_eq, hz₂_x₂] at htri; linarith
      have hrad1 : |exteriorConjugateConvComplex g x₁ - exteriorConjugateConvComplex g z₁| ≤
          5 * C₃ * M * ρ ^ (α : ℝ) := by
        rw [abs_sub_comm]
        have h := hrad_step (φ := φ₁) hx₁.1 hr_gt_r₁.le hr_le5 (by norm_num) hρ_pos.le hr_sub_r₁
        rwa [← polar_decomp_complex x₁] at h
      have hrad2 : |exteriorConjugateConvComplex g z₂ - exteriorConjugateConvComplex g x₂| ≤
          5 * C₃ * M * ρ ^ (α : ℝ) := by
        have h := hrad_step (φ := φ₂) hx₂.1 hr_gt_r₂.le hr_le5 (by norm_num) hρ_pos.le hr_sub_r₂
        rwa [← polar_decomp_complex x₂] at h
      have hang_mid : |exteriorConjugateConvComplex g z₁ - exteriorConjugateConvComplex g z₂| ≤
          75 * C₄ * M * ρ ^ (α : ℝ) := by
        have hr_sq : r ^ 2 ≤ 25 := by nlinarith
        have h1 : C₄ * r ^ 2 * M ≤ C₄ * 25 * M := by gcongr
        have h2 : C₄ * r ^ 2 * M * ρ ^ ((α : ℝ) - 1) ≤ C₄ * 25 * M * ρ ^ ((α : ℝ) - 1) := by gcongr
        have h3 : C₄ * r ^ 2 * M * (r - 1) ^ ((α : ℝ) - 1) * ‖z₁ - z₂‖ ≤
            C₄ * 25 * M * ρ ^ ((α : ℝ) - 1) * (3 * ρ) := by
          rw [show r - 1 = ρ by dsimp [r]; ring]
          exact mul_le_mul h2 hz₁_z₂ (norm_nonneg _) (by positivity)
        exact ((hang hg hr_gt1 hz₁_norm hz₂_norm).trans h3).trans_eq
          (by rw [← hρ_split]; ring)
      have htri1 := abs_sub_le (exteriorConjugateConvComplex g x₁)
        (exteriorConjugateConvComplex g z₁) (exteriorConjugateConvComplex g x₂)
      have htri2 := abs_sub_le (exteriorConjugateConvComplex g z₁)
        (exteriorConjugateConvComplex g z₂) (exteriorConjugateConvComplex g x₂)
      linarith
  intro x hx y hy; rw [Real.dist_eq]
  rcases le_total ‖y‖ ‖x‖ with hle | hge
  · exact hpt x hx y hy hle
  · rw [abs_sub_comm, dist_comm]; exact hpt y hy x hx hge

/-- Pointwise supremum bound for `exteriorConjugateConvComplex` on `exteriorUnitAnnulus`. -/
theorem abs_conjugateConv_le_annulus {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    ∃ C > 0, ∀ {g : ℝ → ℝ}, IsPeriodicHolder α g →
      ∀ x ∈ exteriorUnitAnnulus,
        |exteriorConjugateConvComplex g x| ≤ C * periodicHolderSeminorm α g := by
  obtain ⟨Cd, hCd, hdist⟩ := conjugateConv_dist_annulus hα0 hα1
  refine ⟨24 * Real.pi ^ (1 + (α : ℝ)) + Cd * 4 ^ (α : ℝ), by positivity, fun {g} hg x hx ↦ ?_⟩
  set M : ℝ := periodicHolderSeminorm α g
  have hM : 0 ≤ M := periodicHolderSeminorm_nonneg α g
  have ⟨hper, Cg, hCg⟩ := isPeriodicHolder_iff.mp hg
  have hcont : Continuous g := hCg.continuous (NNReal.coe_pos.mp hα0)
  let x₀ : ℂ := ((3 / 2 : ℝ) : ℂ)
  have hx₀ : x₀ ∈ exteriorUnitAnnulus := by
    simp only [x₀, mem_exteriorUnitAnnulus_iff, Complex.norm_real, Real.norm_eq_abs]; norm_num
  have hcont_k : Continuous (fun τ ↦ conjugatePoissonKernel (3 / 2) τ) := by
    simp_rw [conjugatePoissonKernel_def]
    exact Continuous.div (by fun_prop) (by fun_prop)
      fun τ ↦ (poisson_denom_pos (by norm_num) (by norm_num) τ).ne'
  have h0_eq : exteriorConjugateConvComplex g x₀ =
      ∫ τ in (-Real.pi)..Real.pi, (g τ - g 0) * conjugatePoissonKernel (3 / 2) τ := by
    have hx₀_polar : x₀ = ((3 / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (0 : ℝ)) := by simp [x₀]
    have hodd : (∫ τ in (-Real.pi)..Real.pi, g 0 * conjugatePoissonKernel (3 / 2) τ) = 0 := by
      rw [intervalIntegral.integral_const_mul]
      have hneg := intervalIntegral.integral_comp_neg
        (fun τ ↦ conjugatePoissonKernel (3 / 2) τ) (a := -Real.pi) (b := Real.pi)
      simp only [neg_neg, conjugatePoissonKernel_neg, intervalIntegral.integral_neg] at hneg
      rw [show (∫ τ in (-Real.pi)..Real.pi, conjugatePoissonKernel (3 / 2) τ) = 0 by linarith,
        mul_zero]
    calc exteriorConjugateConvComplex g x₀
        = ∫ τ in (-Real.pi)..Real.pi, g τ * conjugatePoissonKernel (3 / 2) τ := by
          rw [hx₀_polar, exteriorConjugateConvComplex_polar_aux hper (by norm_num) 0,
            exteriorConjugateConv_def]
          exact intervalIntegral.integral_congr fun τ _ ↦ by rw [add_zero, mul_comm]
      _ = (∫ τ in (-Real.pi)..Real.pi, g τ * conjugatePoissonKernel (3 / 2) τ) -
          (∫ τ in (-Real.pi)..Real.pi, g 0 * conjugatePoissonKernel (3 / 2) τ) := by
          rw [hodd, sub_zero]
      _ = ∫ τ in (-Real.pi)..Real.pi,
          (g τ * conjugatePoissonKernel (3 / 2) τ - g 0 * conjugatePoissonKernel (3 / 2) τ) :=
          (intervalIntegral.integral_sub
            ((hcont.mul hcont_k).intervalIntegrable (-Real.pi) Real.pi)
            ((continuous_const.mul hcont_k).intervalIntegrable (-Real.pi) Real.pi)).symm
      _ = ∫ τ in (-Real.pi)..Real.pi, (g τ - g 0) * conjugatePoissonKernel (3 / 2) τ :=
          intervalIntegral.integral_congr fun τ _ ↦ (sub_mul _ _ _).symm
  have h0_bd : |exteriorConjugateConvComplex g x₀| ≤ 24 * Real.pi ^ (1 + (α : ℝ)) * M := by
    rw [h0_eq]
    have h1 := intervalIntegral.abs_integral_le_integral_abs
      (μ := volume) (a := -Real.pi) (b := Real.pi)
      (f := fun τ ↦ (g τ - g 0) * conjugatePoissonKernel (3 / 2) τ) (by linarith [Real.pi_pos])
    have h2 : (∫ τ in (-Real.pi)..Real.pi, |(g τ - g 0) * conjugatePoissonKernel (3 / 2) τ|) ≤
        ∫ _ in (-Real.pi)..Real.pi, (12 * Real.pi ^ (α : ℝ) * M) := by
      refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
        (((hcont.sub continuous_const).mul hcont_k).abs.intervalIntegrable _ _)
        intervalIntegrable_const fun τ hτ ↦ ?_
      rw [abs_mul]
      have hg_bd : |g τ - g 0| ≤ M * Real.pi ^ (α : ℝ) := by
        have hinc := abs_sub_le_periodicHolderSeminorm hg τ 0; rw [sub_zero] at hinc
        exact hinc.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (abs_nonneg _) (abs_le.mpr hτ) hα0.le) hM)
      have hk_bd : |conjugatePoissonKernel (3 / 2) τ| ≤ 12 := by
        have hden : (1 / 4 : ℝ) ≤ (3 / 2) ^ 2 + 1 - 2 * (3 / 2) * Real.cos τ := by
          linarith [Real.cos_le_one τ]
        rw [conjugatePoissonKernel_def, abs_div, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2),
          abs_of_pos (by linarith : 0 < (3 / 2) ^ 2 + 1 - 2 * (3 / 2) * Real.cos τ)]
        exact (div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one τ) (by norm_num))
          (by norm_num) hden).trans (by norm_num)
      exact (mul_le_mul hg_bd hk_bd (abs_nonneg _) (by positivity)).trans_eq (by ring)
    simp only [intervalIntegral.integral_const, smul_eq_mul] at h2
    have hpi_pow : Real.pi * Real.pi ^ (α : ℝ) = Real.pi ^ (1 + (α : ℝ)) := by
      rw [add_comm, Real.rpow_add_one Real.pi_pos.ne', mul_comm]
    exact (h1.trans h2).trans_eq (by rw [← hpi_pow]; ring)
  have hd_bd : |exteriorConjugateConvComplex g x - exteriorConjugateConvComplex g x₀| ≤
      Cd * 4 ^ (α : ℝ) * M := by
    have h1 := hdist hg x hx x₀ hx₀; rw [Real.dist_eq] at h1
    have hdist4 : dist x x₀ ≤ 4 := by
      rw [Complex.dist_eq]; linarith [norm_sub_le x x₀, hx.2, hx₀.2]
    exact (h1.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg hdist4 hα0.le) (by positivity))).trans_eq (by ring)
  have htri := abs_sub_le (exteriorConjugateConvComplex g x) (exteriorConjugateConvComplex g x₀) 0
  rw [sub_zero, sub_zero] at htri; linarith

/-! ### Annulus Multipliers `⟪c, x⟫_ℝ / ‖x‖^2` -/

/-- Polar-frame coordinate multiplier `⟪c, x⟫_ℝ / ‖x‖^2` on `ℂ \ {0}`. -/
@[expose]
def invConjCoord (c x : ℂ) : ℝ := ⟪c, x⟫_ℝ / ‖x‖ ^ 2

/-- Supremum bound `|invConjCoord c x| ≤ 1` for `‖c‖ = 1` and `1 < ‖x‖`. -/
theorem invConjCoord_abs_le {c x : ℂ} (hc : ‖c‖ = 1) (hx : 1 < ‖x‖) :
    |invConjCoord c x| ≤ 1 := by
  rw [invConjCoord, abs_div, abs_of_pos (sq_pos_of_pos (zero_lt_one.trans hx))]
  have h1 : |⟪c, x⟫_ℝ| ≤ ‖x‖ := by simpa [hc] using abs_real_inner_le_norm c x
  exact div_le_one_of_le₀ (by nlinarith) (sq_nonneg _)

/-- Euclidean chord bound `‖x - y‖ ≤ 4^(1 - α) * dist(x, y)^α` on `exteriorUnitAnnulus`. -/
theorem norm_le_four_rpow_annulus {α : ℝ≥0} (hα1 : (α : ℝ) < 1)
    {x y : ℂ} (hx : x ∈ exteriorUnitAnnulus) (hy : y ∈ exteriorUnitAnnulus) :
    ‖x - y‖ ≤ 4 ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ) := by
  have hdist_le4 : dist x y ≤ 4 := by
    rw [Complex.dist_eq]; linarith [norm_sub_le x y, hx.2, hy.2]
  rw [← Complex.dist_eq]
  rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with hd0 | hdpos
  · rw [← hd0]; positivity
  · conv_lhs => rw [← Real.rpow_one (dist x y), show (1 : ℝ) = (1 - (α : ℝ)) + (α : ℝ) by ring,
      Real.rpow_add hdpos]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow dist_nonneg hdist_le4 (by linarith)) (Real.rpow_nonneg dist_nonneg _)

/-- Hölder bound for `invConjCoord c` on `exteriorUnitAnnulus`. -/
theorem invConjCoord_dist_le_annulus {α : ℝ≥0} (hα1 : (α : ℝ) < 1) {c : ℂ} (hc : ‖c‖ = 1)
    {x y : ℂ} (hx : x ∈ exteriorUnitAnnulus) (hy : y ∈ exteriorUnitAnnulus) :
    dist (invConjCoord c x) (invConjCoord c y) ≤ 3 * 4 ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ) := by
  have hx_pos : 0 < ‖x‖ := zero_lt_one.trans hx.1
  have hy_pos : 0 < ‖y‖ := zero_lt_one.trans hy.1
  have hdecomp : (‖x‖ ^ 2)⁻¹ • x - (‖y‖ ^ 2)⁻¹ • y =
      (‖x‖ ^ 2)⁻¹ • (x - y) + ((‖y‖ ^ 2 - ‖x‖ ^ 2) / (‖x‖ ^ 2 * ‖y‖ ^ 2)) • y := by
    simp only [smul_sub, Complex.real_smul, div_eq_mul_inv]; push_cast
    have hcx : (‖x‖ : ℂ) * (‖x‖ : ℂ)⁻¹ = 1 :=
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hx_pos.ne')
    have hcy : (‖y‖ : ℂ) * (‖y‖ : ℂ)⁻¹ = 1 :=
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hy_pos.ne')
    rw [mul_inv]
    linear_combination ((‖x‖ : ℂ) * (‖x‖ : ℂ)⁻¹ + 1) * (y * (‖y‖ : ℂ)⁻¹ ^ 2) * hcx -
      ((‖y‖ : ℂ) * (‖y‖ : ℂ)⁻¹ + 1) * (y * (‖x‖ : ℂ)⁻¹ ^ 2) * hcy
  have h1 : ‖(‖x‖ ^ 2)⁻¹ • (x - y)‖ ≤ ‖x - y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (sq_pos_of_pos hx_pos)]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (one_le_pow₀ hx.1.le))
  have h2 : ‖((‖y‖ ^ 2 - ‖x‖ ^ 2) / (‖x‖ ^ 2 * ‖y‖ ^ 2)) • y‖ ≤ 2 * ‖x - y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < ‖x‖ ^ 2 * ‖y‖ ^ 2)]
    have hdiff : |‖y‖ ^ 2 - ‖x‖ ^ 2| = (‖y‖ + ‖x‖) * |‖y‖ - ‖x‖| := by
      rw [show ‖y‖ ^ 2 - ‖x‖ ^ 2 = (‖y‖ + ‖x‖) * (‖y‖ - ‖x‖) by ring, abs_mul,
        abs_of_pos (by positivity : 0 < ‖y‖ + ‖x‖)]
    have hquot : (‖y‖ + ‖x‖) * ‖y‖ / (‖x‖ ^ 2 * ‖y‖ ^ 2) = (‖x‖ ^ 2)⁻¹ + (‖x‖ * ‖y‖)⁻¹ := by
      field_simp [hx_pos.ne', hy_pos.ne']
    have hinv1 : (‖x‖ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hx.1.le)
    have hinv2 : (‖x‖ * ‖y‖)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [hx.1, hy.1])
    have hnd : |‖y‖ - ‖x‖| ≤ ‖x - y‖ := by rw [norm_sub_rev]; exact abs_norm_sub_norm_le y x
    calc |‖y‖ ^ 2 - ‖x‖ ^ 2| / (‖x‖ ^ 2 * ‖y‖ ^ 2) * ‖y‖
        = ((‖y‖ + ‖x‖) * ‖y‖ / (‖x‖ ^ 2 * ‖y‖ ^ 2)) * |‖y‖ - ‖x‖| := by rw [hdiff]; ring
      _ = ((‖x‖ ^ 2)⁻¹ + (‖x‖ * ‖y‖)⁻¹) * |‖y‖ - ‖x‖| := by rw [hquot]
      _ ≤ (1 + 1) * ‖x - y‖ := mul_le_mul (add_le_add hinv1 hinv2) hnd (abs_nonneg _) (by norm_num)
      _ = 2 * ‖x - y‖ := by ring
  have hinner_eq : invConjCoord c x - invConjCoord c y =
      ⟪c, (‖x‖ ^ 2)⁻¹ • x - (‖y‖ ^ 2)⁻¹ • y⟫_ℝ := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, invConjCoord,
      invConjCoord, div_eq_mul_inv, div_eq_mul_inv, mul_comm ⟪c, x⟫_ℝ, mul_comm ⟪c, y⟫_ℝ]
  have h1' : |invConjCoord c x - invConjCoord c y| ≤ ‖(‖x‖ ^ 2)⁻¹ • x - (‖y‖ ^ 2)⁻¹ • y‖ := by
    rw [hinner_eq]; exact (abs_real_inner_le_norm c _).trans_eq (by rw [hc, one_mul])
  have hvec : ‖(‖x‖ ^ 2)⁻¹ • x - (‖y‖ ^ 2)⁻¹ • y‖ ≤ 3 * ‖x - y‖ := by
    rw [hdecomp]; exact (norm_add_le _ _).trans (by linarith)
  have hrpow := norm_le_four_rpow_annulus hα1 hx hy
  rw [Real.dist_eq]; linarith

private lemma hasGradientAt_invConjCoord (c : ℂ) {x : ℂ} (hx : x ≠ 0) :
    HasGradientAt (invConjCoord c)
      ((‖x‖ ^ 4)⁻¹ • (‖x‖ ^ 2 • c - (2 * ⟪c, x⟫_ℝ) • x)) x := by
  have hlin : HasFDerivAt (fun z : ℂ ↦ ⟪c, z⟫_ℝ) (toDual ℝ ℂ c) x := by
    refine (innerSL ℝ c).hasFDerivAt.congr_fderiv ?_; ext v; simp
  have hsq := hasGradientAt_iff_hasFDerivAt.mp (TauCeti.hasGradientAt_norm_sq_sub (0 : ℂ) x)
  simp only [sub_zero] at hsq
  have hx_ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hden_ne : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 hx_ne
  rw [hasGradientAt_iff_hasFDerivAt, show invConjCoord c = fun z : ℂ ↦ ⟪c, z⟫_ℝ * (‖z‖ ^ 2)⁻¹ from
    (funext fun z ↦ by simp [invConjCoord, div_eq_mul_inv])]
  refine (hlin.mul ((hasDerivAt_inv hden_ne).comp_hasFDerivAt x hsq)).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, Function.comp_apply,
    toDual_apply_apply, real_inner_smul_left, inner_sub_left, smul_eq_mul]
  field_simp [hx_ne]
  ring

/-- `C^{1,α}` bounds for `invConjCoord c` on `exteriorUnitAnnulus`. -/
theorem grad_invConjCoord_bounds_annulus {α : ℝ≥0} (hα1 : (α : ℝ) < 1)
    {c : ℂ} (hc : ‖c‖ = 1) :
    (∀ x ∈ exteriorUnitAnnulus, DifferentiableAt ℝ (invConjCoord c) x) ∧
    (∀ x ∈ exteriorUnitAnnulus, ‖∇ (invConjCoord c) x‖ ≤ 12) ∧
    (∀ x ∈ exteriorUnitAnnulus, ∀ y ∈ exteriorUnitAnnulus,
      dist (∇ (invConjCoord c) x) (∇ (invConjCoord c) y) ≤
        404 * 4 ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ)) := by
  have hgrad_eq : ∀ z : ℂ, 1 < ‖z‖ →
      ∇ (invConjCoord c) z = (‖z‖ ^ 4)⁻¹ • (‖z‖ ^ 2 • c - (2 * ⟪c, z⟫_ℝ) • z) := fun z hz ↦
    (hasGradientAt_invConjCoord c (norm_ne_zero_iff.mp (by linarith))).gradient
  have hnum_bd : ∀ x ∈ exteriorUnitAnnulus, ‖‖x‖ ^ 2 • c - (2 * ⟪c, x⟫_ℝ) • x‖ ≤ 12 :=
    fun x hx ↦ by
      have hinner : |⟪c, x⟫_ℝ| ≤ 2 :=
        (abs_real_inner_le_norm c x).trans (by rw [hc, one_mul]; exact hx.2.le)
      have hsq : ‖x‖ ^ 2 ≤ 4 := by nlinarith [hx.2, norm_nonneg x]
      have h2 : 2 * |⟪c, x⟫_ℝ| * ‖x‖ ≤ 8 := by nlinarith [norm_nonneg x, abs_nonneg ⟪c, x⟫_ℝ]
      refine (norm_sub_le _ _).trans ?_
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖x‖), abs_mul,
        abs_of_pos (two_pos : (0 : ℝ) < 2), hc, mul_one]; linarith
  have hnum_lip : ∀ x ∈ exteriorUnitAnnulus, ∀ y ∈ exteriorUnitAnnulus,
      ‖(‖x‖ ^ 2 • c - (2 * ⟪c, x⟫_ℝ) • x) - (‖y‖ ^ 2 • c - (2 * ⟪c, y⟫_ℝ) • y)‖ ≤
        20 * ‖x - y‖ := fun x hx y hy ↦ by
    set t₁ : ℂ := ((‖x‖ + ‖y‖) * (‖x‖ - ‖y‖)) • c
    set t₂ : ℂ := (2 * ⟪c, x - y⟫_ℝ) • x
    set t₃ : ℂ := (2 * ⟪c, y⟫_ℝ) • (x - y)
    have hid : (‖x‖ ^ 2 • c - (2 * ⟪c, x⟫_ℝ) • x) - (‖y‖ ^ 2 • c - (2 * ⟪c, y⟫_ℝ) • y) =
        t₁ - t₂ - t₃ := by
      dsimp only [t₁, t₂, t₃]
      rw [inner_sub_right, show (‖x‖ + ‖y‖) * (‖x‖ - ‖y‖) = ‖x‖ ^ 2 - ‖y‖ ^ 2 by ring]; module
    rw [hid]
    have h1 : ‖t₁‖ ≤ 4 * ‖x - y‖ := by
      dsimp only [t₁]
      rw [norm_smul, hc, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos (by linarith [hx.1, hy.1])]
      exact mul_le_mul (by linarith [hx.2, hy.2]) (abs_norm_sub_norm_le x y)
        (abs_nonneg _) (by norm_num)
    have h2 : ‖t₂‖ ≤ 4 * ‖x - y‖ := by
      dsimp only [t₂]
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      have hin : |⟪c, x - y⟫_ℝ| ≤ ‖x - y‖ :=
        (abs_real_inner_le_norm c (x - y)).trans_eq (by rw [hc, one_mul])
      nlinarith [hx.2, norm_nonneg (x - y), abs_nonneg ⟪c, x - y⟫_ℝ]
    have h3 : ‖t₃‖ ≤ 4 * ‖x - y‖ := by
      dsimp only [t₃]
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      have hin : |⟪c, y⟫_ℝ| ≤ 2 :=
        (abs_real_inner_le_norm c y).trans (by rw [hc, one_mul]; exact hy.2.le)
      nlinarith [norm_nonneg (x - y), abs_nonneg ⟪c, y⟫_ℝ]
    have htri : ‖t₁ - t₂ - t₃‖ ≤ ‖t₁‖ + ‖t₂‖ + ‖t₃‖ :=
      (norm_sub_le (t₁ - t₂) t₃).trans (add_le_add (norm_sub_le t₁ t₂) le_rfl)
    linarith [norm_nonneg (x - y)]
  refine ⟨fun x hx ↦
      (hasGradientAt_invConjCoord c (norm_ne_zero_iff.mp (by linarith [hx.1]))).differentiableAt,
    fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · have hden_x : (1 : ℝ) ≤ ‖x‖ ^ 4 := one_le_pow₀ hx.1.le
    rw [hgrad_eq x hx.1, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith [hden_x])]
    exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hden_x)).trans
      (hnum_bd x hx)
  · have hx_pos : 0 < ‖x‖ := zero_lt_one.trans hx.1
    have hy_pos : 0 < ‖y‖ := zero_lt_one.trans hy.1
    rw [dist_eq_norm, hgrad_eq x hx.1, hgrad_eq y hy.1]
    let Nx : ℂ := ‖x‖ ^ 2 • c - (2 * ⟪c, x⟫_ℝ) • x
    let Ny : ℂ := ‖y‖ ^ 2 • c - (2 * ⟪c, y⟫_ℝ) • y
    have hsplit : (‖x‖ ^ 4)⁻¹ • Nx - (‖y‖ ^ 4)⁻¹ • Ny =
        (‖x‖ ^ 4)⁻¹ • (Nx - Ny) + ((‖y‖ ^ 4 - ‖x‖ ^ 4) / (‖x‖ ^ 4 * ‖y‖ ^ 4)) • Ny := by
      have hcx : ((‖x‖ : ℂ) ^ 4) * ((‖x‖ : ℂ) ^ 4)⁻¹ = 1 :=
        mul_inv_cancel₀ (pow_ne_zero 4 (Complex.ofReal_ne_zero.mpr hx_pos.ne'))
      have hcy : ((‖y‖ : ℂ) ^ 4) * ((‖y‖ : ℂ) ^ 4)⁻¹ = 1 :=
        mul_inv_cancel₀ (pow_ne_zero 4 (Complex.ofReal_ne_zero.mpr hy_pos.ne'))
      simp only [Nx, Ny, smul_sub, Complex.real_smul, div_eq_mul_inv]; push_cast; rw [mul_inv]
      linear_combination (((‖y‖ : ℂ) ^ 2) * c - 2 * (⟪c, y⟫_ℝ : ℂ) * y) *
        ((‖y‖ : ℂ) ^ 4)⁻¹ * hcx -
        (((‖y‖ : ℂ) ^ 2) * c - 2 * (⟪c, y⟫_ℝ : ℂ) * y) * ((‖x‖ : ℂ) ^ 4)⁻¹ * hcy
    have hden_x : (1 : ℝ) ≤ ‖x‖ ^ 4 := one_le_pow₀ hx.1.le
    have hden_y : (1 : ℝ) ≤ ‖y‖ ^ 4 := one_le_pow₀ hy.1.le
    have hden_xy : (1 : ℝ) ≤ ‖x‖ ^ 4 * ‖y‖ ^ 4 := by nlinarith
    have hdiff4 : |‖y‖ ^ 4 - ‖x‖ ^ 4| ≤ 32 * ‖x - y‖ := by
      rw [show ‖y‖ ^ 4 - ‖x‖ ^ 4 = (‖y‖ ^ 2 + ‖x‖ ^ 2) * (‖y‖ + ‖x‖) * (‖y‖ - ‖x‖) by ring,
        abs_mul, abs_mul, abs_of_pos (by positivity : 0 < ‖y‖ ^ 2 + ‖x‖ ^ 2),
        abs_of_pos (by positivity : 0 < ‖y‖ + ‖x‖)]
      have hsq : ‖y‖ ^ 2 + ‖x‖ ^ 2 ≤ 8 := by nlinarith [hx.2, hy.2, norm_nonneg x, norm_nonneg y]
      have hsum_le : ‖y‖ + ‖x‖ ≤ 4 := by linarith [hx.2, hy.2]
      have h1 : (‖y‖ ^ 2 + ‖x‖ ^ 2) * (‖y‖ + ‖x‖) ≤ 32 := by
        nlinarith [sq_nonneg ‖x‖, sq_nonneg ‖y‖]
      exact mul_le_mul h1 (by rw [norm_sub_rev]; exact abs_norm_sub_norm_le y x)
        (abs_nonneg _) (by norm_num)
    have ht1 : ‖(‖x‖ ^ 4)⁻¹ • (Nx - Ny)‖ ≤ 20 * ‖x - y‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith [hden_x])]
      exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hden_x)).trans
        (hnum_lip x hx y hy)
    have ht2 : ‖((‖y‖ ^ 4 - ‖x‖ ^ 4) / (‖x‖ ^ 4 * ‖y‖ ^ 4)) • Ny‖ ≤ 384 * ‖x - y‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_div,
        abs_of_pos (by linarith [hden_xy] : 0 < ‖x‖ ^ 4 * ‖y‖ ^ 4), div_eq_mul_inv]
      have hinv : (‖x‖ ^ 4 * ‖y‖ ^ 4)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hden_xy
      exact (mul_le_mul (mul_le_mul hdiff4 hinv (by positivity) (by positivity))
        (hnum_bd y hy) (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have hlip_tot : ‖(‖x‖ ^ 4)⁻¹ • Nx - (‖y‖ ^ 4)⁻¹ • Ny‖ ≤ 404 * ‖x - y‖ := by
      rw [hsplit]; exact (norm_add_le _ _).trans (by linarith)
    exact (hlip_tot.trans (mul_le_mul_of_nonneg_left (norm_le_four_rpow_annulus hα1 hx hy)
      (by norm_num))).trans_eq (by ring)

/-! ### Exterior Relation Formulas (Remark at Line 400 of `holder1906.tex`) -/

private lemma exp_I_mul_add_pi_div_two_aux (φ : ℝ) :
    Complex.exp (Complex.I * (φ + Real.pi / 2)) = Complex.I * Complex.exp (Complex.I * φ) := by
  rw [show Complex.I * (φ + Real.pi / 2) = Complex.I * φ + (Real.pi / 2) * Complex.I by ring,
    Complex.exp_add, Complex.exp_pi_div_two_mul_I]; ring

private lemma hasGradientAt_const_smul_aux {f : ℂ → ℝ} {f' x : ℂ}
    (c : ℝ) (hf : HasGradientAt f f' x) : HasGradientAt (fun z ↦ c * f z) (c • f') x := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf ⊢
  refine (hf.const_mul c).congr_fderiv ?_; ext v
  simp only [smul_apply, toDual_apply_apply, Complex.inner,
    Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    map_mul, Complex.conj_ofReal, smul_eq_mul]
  ring

private lemma hasGradientAt_mul_const_aux {f : ℂ → ℝ} {f' x : ℂ}
    (hf : HasGradientAt f f' x) (c : ℝ) : HasGradientAt (fun z ↦ f z * c) (c • f') x := by
  simpa only [mul_comm] using hasGradientAt_const_smul_aux c hf

private lemma intervalIntegrable_ofReal_aux {f : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) : IntervalIntegrable (fun τ ↦ (f τ : ℂ)) volume a b :=
  ⟨Complex.ofRealCLM.integrable_comp hf.1, Complex.ofRealCLM.integrable_comp hf.2⟩

private lemma intervalIntegral_ofReal_aux {f : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    (∫ τ in a..b, (f τ : ℂ)) = ((∫ τ in a..b, f τ : ℝ) : ℂ) :=
  Complex.ofRealCLM.intervalIntegral_comp_comm hf

private lemma ball_one_lt_norm_bounds {x z : ℂ} (hx : 1 < ‖x‖)
    (hz : z ∈ Metric.ball x ((‖x‖ - 1) / 2)) (τ : ℝ) :
    ‖z‖ ≤ ‖x‖ + (‖x‖ - 1) / 2 ∧
    (‖x‖ - 1) / 2 ≤ ‖z - Complex.exp (Complex.I * τ)‖ ∧
    z ≠ Complex.exp (Complex.I * τ) := by
  have hzx : ‖z - x‖ < (‖x‖ - 1) / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
  have h1 : ‖x‖ - ‖z‖ ≤ ‖z - x‖ := by rw [norm_sub_rev]; exact norm_sub_norm_le _ _
  have h2 : ‖z‖ - ‖Complex.exp (Complex.I * τ)‖ ≤ ‖z - Complex.exp (Complex.I * τ)‖ :=
    norm_sub_norm_le _ _
  rw [Complex.norm_exp_I_mul_ofReal] at h2
  refine ⟨by linarith [norm_le_insert' z x], by linarith, fun h0 ↦ ?_⟩
  rw [h0] at hzx; rw [h0, Complex.norm_exp_I_mul_ofReal] at h1; linarith

private lemma hasGradientAt_intervalIntegral_dom
    {F : ℂ → ℝ → ℝ} {G : ℂ → ℝ → ℂ} {x : ℂ} {s : Set ℂ} {a b : ℝ} {bound : ℝ → ℝ}
    (hs : s ∈ 𝓝 x) (hF_cont : ∀ z ∈ s, Continuous (F z)) (hG_cont : Continuous (G x))
    (h_bound : ∀ᵐ τ ∂volume.restrict (Ι a b), ∀ z ∈ s, ‖G z τ‖ ≤ bound τ)
    (bound_int : IntervalIntegrable bound volume a b)
    (h_diff : ∀ τ : ℝ, ∀ z ∈ s, HasGradientAt (F · τ) (G z τ) z) :
    HasGradientAt (fun z : ℂ ↦ ∫ τ in a..b, F z τ) (∫ τ in a..b, G x τ) x := by
  let L : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) := (toDual ℝ ℂ).toContinuousLinearEquiv.toContinuousLinearMap
  let F' : ℂ → ℝ → (ℂ →L[ℝ] ℝ) := fun z τ ↦ L (G z τ)
  have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le'' (F' := F')
    hs (by filter_upwards [hs] with z hz; exact (hF_cont z hz).aestronglyMeasurable)
    ((hF_cont x (mem_of_mem_nhds hs)).intervalIntegrable a b)
    (L.continuous.comp_aestronglyMeasurable hG_cont.aestronglyMeasurable)
    (h_bound.mono fun τ hτ z hz ↦ by
      dsimp [F', L]; rw [LinearIsometryEquiv.norm_map]; exact hτ z hz)
    bound_int (Filter.Eventually.of_forall fun τ z hz ↦
      hasGradientAt_iff_hasFDerivAt.mp (h_diff τ z hz))
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hmain.congr_fderiv ?_
  exact L.intervalIntegral_comp_comm (hG_cont.intervalIntegrable a b)

private lemma exteriorPoissonConv_norm_arg_eq {g : ℝ → ℝ} {x : ℂ} :
    exteriorPoissonConv g ‖x‖ (Complex.arg x) =
      (2 * Real.pi)⁻¹ * ∫ τ in (-Real.pi)..Real.pi,
        ((1 - ‖x‖ ^ 2) / ‖x - Complex.exp (Complex.I * τ)‖ ^ 2) * g τ := by
  rw [exteriorPoissonConv_def, show (1 - ‖x‖ ^ 2) / (2 * Real.pi) =
    (2 * Real.pi)⁻¹ * (1 - ‖x‖ ^ 2) by ring, mul_assoc]
  congr 1; rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun τ _ ↦ by rw [← polar_decomp_complex x]; ring

/-- Differentiability under the integral sign for `exteriorPoissonConv` on `{1 < ‖x‖}`. -/
theorem hasGradientAt_exteriorPoissonConv {g : ℝ → ℝ}
    (hg : Continuous g) {x : ℂ} (hx : 1 < ‖x‖) :
    HasGradientAt (fun z : ℂ ↦ exteriorPoissonConv g ‖z‖ (Complex.arg z))
      ((2 * Real.pi)⁻¹ • ∫ τ in (-Real.pi)..Real.pi,
        (g τ) • (((-2 : ℝ) / ‖x - Complex.exp (Complex.I * τ)‖ ^ 4) •
          (x * ((‖x - Complex.exp (Complex.I * τ)‖ ^ 2 + 1 - ‖x‖ ^ 2 : ℝ) : ℂ) -
            Complex.exp (Complex.I * τ) * ((1 - ‖x‖ ^ 2 : ℝ) : ℂ)))) x := by
  let δ : ℝ := (‖x‖ - 1) / 2; have hδ : 0 < δ := half_pos (sub_pos.mpr hx)
  let Rmax : ℝ := ‖x‖ + δ + 1
  have hG_s : Continuous fun τ : ℝ ↦ (-2 : ℝ) / ‖x - Complex.exp (Complex.I * τ)‖ ^ 4 :=
    continuous_const.div (by fun_prop) fun τ ↦
      pow_ne_zero 4 (hδ.trans_le (ball_one_lt_norm_bounds hx (Metric.mem_ball_self hδ) τ).2.1).ne'
  have hG_v : Continuous fun τ : ℝ ↦
      x * ((‖x - Complex.exp (Complex.I * τ)‖ ^ 2 + 1 - ‖x‖ ^ 2 : ℝ) : ℂ) -
        Complex.exp (Complex.I * τ) * ((1 - ‖x‖ ^ 2 : ℝ) : ℂ) := by fun_prop
  let Bconst : ℝ := (2 * ((‖x‖ + δ) * (Rmax ^ 2 + 1 + (‖x‖ + δ) ^ 2) +
    (1 + (‖x‖ + δ) ^ 2))) / δ ^ 4
  have hmain := hasGradientAt_intervalIntegral_dom (a := -Real.pi) (b := Real.pi)
    (Metric.ball_mem_nhds x hδ)
    (fun z hz ↦ (continuous_const.div (by fun_prop) fun τ ↦
      pow_ne_zero 2 (hδ.trans_le (ball_one_lt_norm_bounds hx hz τ).2.1).ne').mul hg)
    (hg.smul (hG_s.smul hG_v)) (Filter.Eventually.of_forall fun τ z hz ↦ ?_)
    ((hg.norm.const_mul Bconst).intervalIntegrable (-Real.pi) Real.pi)
    (fun τ z hz ↦ hasGradientAt_mul_const_aux
      (hasGradientAt_poissonKernelCartesian (ball_one_lt_norm_bounds hx hz τ).2.2) (g τ))
  · exact (hasGradientAt_const_smul_aux (2 * Real.pi)⁻¹ hmain).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds x hδ) fun z _ ↦
        exteriorPoissonConv_norm_arg_eq)
  · obtain ⟨hz_up, hlow, _⟩ := ball_one_lt_norm_bounds hx hz τ
    have hpos : 0 < ‖z - Complex.exp (Complex.I * τ)‖ := hδ.trans_le hlow
    have hdiff_le : ‖z - Complex.exp (Complex.I * τ)‖ ≤ Rmax := by
      have h0 := norm_sub_le z (Complex.exp (Complex.I * τ))
      rw [Complex.norm_exp_I_mul_ofReal] at h0; dsimp [Rmax, δ]; linarith
    have hsqz : ‖z‖ ^ 2 ≤ (‖x‖ + δ) ^ 2 := by dsimp [δ]; nlinarith [norm_nonneg z]
    have hsqd : ‖z - Complex.exp (Complex.I * τ)‖ ^ 2 ≤ Rmax ^ 2 := by
      nlinarith [norm_nonneg (z - Complex.exp (Complex.I * τ))]
    have h1 : |1 - ‖z‖ ^ 2| ≤ 1 + (‖x‖ + δ) ^ 2 :=
      (abs_sub _ _).trans (by rw [abs_one, abs_of_nonneg (sq_nonneg _)]; linarith)
    have h2 : |‖z - Complex.exp (Complex.I * τ)‖ ^ 2 + 1 - ‖z‖ ^ 2| ≤
        Rmax ^ 2 + 1 + (‖x‖ + δ) ^ 2 :=
      (abs_sub _ _).trans (by
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (sq_nonneg _)]; linarith)
    have hvec : ‖z * ((‖z - Complex.exp (Complex.I * τ)‖ ^ 2 + 1 - ‖z‖ ^ 2 : ℝ) : ℂ) -
        Complex.exp (Complex.I * τ) * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)‖ ≤
        (‖x‖ + δ) * (Rmax ^ 2 + 1 + (‖x‖ + δ) ^ 2) + (1 + (‖x‖ + δ) ^ 2) := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, Complex.norm_exp_I_mul_ofReal, one_mul]
      exact add_le_add (mul_le_mul hz_up h2 (abs_nonneg _) (by positivity)) h1
    have hδ4 : δ ^ 4 ≤ ‖z - Complex.exp (Complex.I * τ)‖ ^ 4 := pow_le_pow_left₀ hδ.le hlow 4
    change ‖(g τ : ℝ) • (((-2 : ℝ) / ‖z - Complex.exp (Complex.I * τ)‖ ^ 4) •
      (z * ((‖z - Complex.exp (Complex.I * τ)‖ ^ 2 + 1 - ‖z‖ ^ 2 : ℝ) : ℂ) -
        Complex.exp (Complex.I * τ) * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)))‖ ≤ Bconst * |g τ|
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_neg,
      abs_of_pos (by positivity : (0 : ℝ) < 2), abs_of_pos (pow_pos hpos 4), div_mul_eq_mul_div]
    dsimp [Bconst]
    have hquot : 2 * ‖z * ((‖z - Complex.exp (Complex.I * τ)‖ ^ 2 + 1 - ‖z‖ ^ 2 : ℝ) : ℂ) -
        Complex.exp (Complex.I * τ) * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)‖ /
        ‖z - Complex.exp (Complex.I * τ)‖ ^ 4 ≤
        2 * ((‖x‖ + δ) * (Rmax ^ 2 + 1 + (‖x‖ + δ) ^ 2) + (1 + (‖x‖ + δ) ^ 2)) / δ ^ 4 :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hvec zero_le_two) (pow_pos hδ 4) hδ4
    exact (mul_le_mul_of_nonneg_left hquot (abs_nonneg _)).trans_eq (mul_comm _ _)

/-- Exterior Dirichlet relation formula (Remark at line 400 of `holder1906.tex`): for `r > 1`
and `2π`-periodic `C¹` boundary data `g`, the polar gradient of the exterior Poisson integral
`u(x) = exteriorPoissonConv g ‖x‖ (Complex.arg x)` is given in terms of the conjugate and radial
Poisson integrals of `g'`. -/
theorem exterior_relation_formula_dirichlet {g : ℝ → ℝ}
    (hper : Function.Periodic g (2 * Real.pi)) (hg : ContDiff ℝ 1 g)
    {r : ℝ} (hr : 1 < r) (φ : ℝ) :
    ∇ (fun z : ℂ ↦ exteriorPoissonConv g ‖z‖ (Complex.arg z))
      ((r : ℂ) * Complex.exp (Complex.I * φ)) =
      -((r : ℂ)⁻¹) * (diskConjugateIntegral (deriv g) r φ : ℂ) * Complex.exp (Complex.I * φ) +
      ((r : ℂ)⁻¹) * (diskDirichletIntegral (deriv g) r φ : ℂ) *
        Complex.exp (Complex.I * (φ + Real.pi / 2)) := by
  let x : ℂ := (r : ℂ) * Complex.exp (Complex.I * φ)
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hx : 1 < ‖x‖ := by simp [x, abs_of_pos hr0, hr]
  rw [(hasGradientAt_exteriorPoissonConv hg.continuous hx).gradient]
  have hker : ∀ τ : ℝ,
      (g τ) • (((-2 : ℝ) / ‖x - Complex.exp (Complex.I * τ)‖ ^ 4) •
        (x * ((‖x - Complex.exp (Complex.I * τ)‖ ^ 2 + 1 - ‖x‖ ^ 2 : ℝ) : ℂ) -
          Complex.exp (Complex.I * τ) * ((1 - ‖x‖ ^ 2 : ℝ) : ℂ))) =
      (((-2 * (2 * r - (r ^ 2 + 1) * Real.cos (τ - φ)) /
          (1 + r ^ 2 - 2 * r * Real.cos (τ - φ)) ^ 2) * g τ : ℝ) : ℂ) *
        Complex.exp (Complex.I * φ) +
      (((2 * (1 - r ^ 2) * Real.sin (τ - φ) /
          (1 + r ^ 2 - 2 * r * Real.cos (τ - φ)) ^ 2) * g τ : ℝ) : ℂ) *
        Complex.exp (Complex.I * (φ + Real.pi / 2)) := fun τ ↦ by
    have hxy : x ≠ Complex.exp (Complex.I * τ) := fun h ↦ by
      rw [h, Complex.norm_exp_I_mul_ofReal] at hx; linarith
    have hgrad := gradient_poissonKernelCartesian_polar hr0.le hr.ne' φ τ
    rw [(hasGradientAt_poissonKernelCartesian hxy).gradient] at hgrad
    rw [hgrad, Complex.real_smul]; push_cast; ring
  have hden_ne : ∀ τ : ℝ, 1 + r ^ 2 - 2 * r * Real.cos (τ - φ) ≠ 0 := fun τ ↦ by
    linarith [poisson_denom_pos hr0.le hr.ne' (τ - φ)]
  have hrad_cont : Continuous fun τ : ℝ ↦
      (-2 * (2 * r - (r ^ 2 + 1) * Real.cos (τ - φ)) /
        (1 + r ^ 2 - 2 * r * Real.cos (τ - φ)) ^ 2) * g τ :=
    (Continuous.div (by fun_prop) (by fun_prop) fun τ ↦ pow_ne_zero 2 (hden_ne τ)).mul hg.continuous
  have htan_cont : Continuous fun τ : ℝ ↦
      (2 * (1 - r ^ 2) * Real.sin (τ - φ) /
        (1 + r ^ 2 - 2 * r * Real.cos (τ - φ)) ^ 2) * g τ :=
    (Continuous.div (by fun_prop) (by fun_prop) fun τ ↦ pow_ne_zero 2 (hden_ne τ)).mul hg.continuous
  simp_rw [hker]
  rw [intervalIntegral.integral_add
      ((intervalIntegrable_ofReal_aux (hrad_cont.intervalIntegrable _ _)).mul_const _)
      ((intervalIntegrable_ofReal_aux (htan_cont.intervalIntegrable _ _)).mul_const _),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
    intervalIntegral_ofReal_aux (hrad_cont.intervalIntegrable _ _),
    intervalIntegral_ofReal_aux (htan_cont.intervalIntegrable _ _)]
  have hrad_scale : (∫ τ in (-Real.pi)..Real.pi,
      ((-2 * (2 * r - (r ^ 2 + 1) * Real.cos (τ - φ)) /
        (1 + r ^ 2 - 2 * r * Real.cos (τ - φ)) ^ 2) * g τ)) =
      (-2) * ∫ τ in (-Real.pi)..Real.pi,
        ((2 * r - (r ^ 2 + 1) * Real.cos (τ - φ)) /
          (1 + r ^ 2 - 2 * r * Real.cos (τ - φ)) ^ 2) * g τ := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun τ _ ↦ by ring
  have htan_scale : (∫ τ in (-Real.pi)..Real.pi,
      ((2 * (1 - r ^ 2) * Real.sin (τ - φ) /
        (1 + r ^ 2 - 2 * r * Real.cos (τ - φ)) ^ 2) * g τ)) =
      2 * ∫ τ in (-Real.pi)..Real.pi,
        ((1 - r ^ 2) * Real.sin (τ - φ) /
          (1 + r ^ 2 - 2 * r * Real.cos (τ - φ)) ^ 2) * g τ := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun τ _ ↦ by ring
  have hconj_eq : ∫ τ in (-Real.pi)..Real.pi,
      (Real.sin (τ - φ) / (1 + r ^ 2 - 2 * r * Real.cos (τ - φ))) * deriv g τ =
      r⁻¹ * (Real.pi * diskConjugateIntegral (deriv g) r φ) := by
    rw [diskConjugateIntegral_def, mul_inv_cancel_left₀ Real.pi_ne_zero,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [conjugatePoissonKernel_def, show r ^ 2 + 1 - 2 * r * Real.cos (τ - φ) =
      1 + r ^ 2 - 2 * r * Real.cos (τ - φ) by ring]
    field_simp [hr0.ne', hden_ne τ]
  have hdir_eq : ∫ τ in (-Real.pi)..Real.pi, poissonKernelRadial r (τ - φ) * deriv g τ =
      (2 * Real.pi) * diskDirichletIntegral (deriv g) r φ := by
    rw [diskDirichletIntegral_def, ← mul_assoc,
      mul_inv_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero), one_mul]
  rw [hrad_scale, htan_scale, integral_poisson_radial_part_ibp hper hg hr0.le hr.ne' φ,
    integral_poisson_tangential_part_ibp hper hg hr0 hr.ne' φ, hconj_eq, hdir_eq, Complex.real_smul]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hr0.ne', Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

/-- Differentiability under the integral sign for `diskNeumannIntegral` on `{1 < ‖x‖}`. -/
theorem hasGradientAt_diskNeumannIntegral_ext {g : ℝ → ℝ}
    (hg : Continuous g) {x : ℂ} (hx : 1 < ‖x‖) :
    HasGradientAt (diskNeumannIntegral g)
      (-(Real.pi)⁻¹ • ∫ τ in (-Real.pi)..Real.pi,
        (g τ) • ((‖x - Complex.exp (Complex.I * τ)‖ ^ 2)⁻¹ •
          (x - Complex.exp (Complex.I * τ)))) x := by
  let δ : ℝ := (‖x‖ - 1) / 2; have hδ : 0 < δ := half_pos (sub_pos.mpr hx)
  have hG_s : Continuous fun τ : ℝ ↦ (‖x - Complex.exp (Complex.I * τ)‖ ^ 2)⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun τ ↦
      pow_ne_zero 2 (hδ.trans_le (ball_one_lt_norm_bounds hx (Metric.mem_ball_self hδ) τ).2.1).ne'
  have hmain := hasGradientAt_intervalIntegral_dom (a := -Real.pi) (b := Real.pi)
    (Metric.ball_mem_nhds x hδ)
    (fun z hz ↦ (Continuous.log (by fun_prop) fun τ ↦
      (hδ.trans_le (ball_one_lt_norm_bounds hx hz τ).2.1).ne').mul hg)
    (hg.smul (hG_s.smul (by fun_prop))) (Filter.Eventually.of_forall fun τ z hz ↦ ?_)
    ((hg.norm.const_mul δ⁻¹).intervalIntegrable (-Real.pi) Real.pi)
    (fun τ z hz ↦ hasGradientAt_mul_const_aux
      (hasGradientAt_log_norm_sub (ball_one_lt_norm_bounds hx hz τ).2.2) (g τ))
  · rw [show diskNeumannIntegral g = fun z : ℂ ↦ -(Real.pi)⁻¹ *
        ∫ τ in (-Real.pi)..Real.pi, Real.log ‖z - Complex.exp (Complex.I * τ)‖ * g τ by
      ext z; exact diskNeumannIntegral_def g z]
    exact hasGradientAt_const_smul_aux (-(Real.pi)⁻¹) hmain
  · have hlow : δ ≤ ‖z - Complex.exp (Complex.I * τ)‖ := (ball_one_lt_norm_bounds hx hz τ).2.1
    have hpos : 0 < ‖z - Complex.exp (Complex.I * τ)‖ := hδ.trans_le hlow
    change ‖(g τ : ℝ) • ((‖z - Complex.exp (Complex.I * τ)‖ ^ 2)⁻¹ •
      (z - Complex.exp (Complex.I * τ)))‖ ≤ δ⁻¹ * |g τ|
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv,
      abs_of_pos (sq_pos_of_pos hpos),
      show (‖z - Complex.exp (Complex.I * τ)‖ ^ 2)⁻¹ * ‖z - Complex.exp (Complex.I * τ)‖ =
        ‖z - Complex.exp (Complex.I * τ)‖⁻¹ by field_simp [hpos.ne'], mul_comm |g τ|]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ hlow) (abs_nonneg _)

/-- Exterior Neumann relation formula (Remark at line 400 of `holder1906.tex`): for `r > 1`
and continuous boundary data `g`, the polar gradient of `diskNeumannIntegral g` is expressed in
terms of the mean of `g`, `diskDirichletIntegral g`, and `diskConjugateIntegral g`. -/
theorem exterior_relation_formula_neumann {g : ℝ → ℝ}
    (hg : Continuous g) {r : ℝ} (hr : 1 < r) (φ : ℝ) :
    ∇ (diskNeumannIntegral g) ((r : ℂ) * Complex.exp (Complex.I * φ)) =
      ((-(2 * Real.pi * r)⁻¹ * (∫ τ in (-Real.pi)..Real.pi, g τ) +
        r⁻¹ * diskDirichletIntegral g r φ : ℝ) : ℂ) * Complex.exp (Complex.I * φ) +
      ((r⁻¹ * diskConjugateIntegral g r φ : ℝ) : ℂ) *
        Complex.exp (Complex.I * (φ + Real.pi / 2)) := by
  let x : ℂ := (r : ℂ) * Complex.exp (Complex.I * φ)
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hx : 1 < ‖x‖ := by simp [x, abs_of_pos hr0, hr]
  rw [(hasGradientAt_diskNeumannIntegral_ext hg hx).gradient]
  have hden_pos : ∀ τ : ℝ, 0 < r ^ 2 + 1 - 2 * r * Real.cos (τ - φ) :=
    fun τ ↦ poisson_denom_pos hr0.le hr.ne' (τ - φ)
  have hker : ∀ τ : ℝ,
      (g τ) • ((‖x - Complex.exp (Complex.I * τ)‖ ^ 2)⁻¹ •
        (x - Complex.exp (Complex.I * τ))) =
      (((1 / (2 * r) - (2 * r)⁻¹ * poissonKernelRadial r (τ - φ)) * g τ : ℝ) : ℂ) *
        Complex.exp (Complex.I * φ) +
      ((-r⁻¹ * conjugatePoissonKernel r (τ - φ) * g τ : ℝ) : ℂ) *
        Complex.exp (Complex.I * (φ + Real.pi / 2)) := fun τ ↦ by
    have hy_decomp : Complex.exp (Complex.I * τ) = Complex.exp (Complex.I * φ) *
        ((Real.cos (τ - φ) : ℂ) + (Real.sin (τ - φ) : ℂ) * Complex.I) := by
      rw [show Complex.I * (τ : ℂ) = Complex.I * (φ : ℂ) + ((τ - φ : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_add, Complex.exp_ofReal_mul_I]
    have hdiff_decomp : x - Complex.exp (Complex.I * τ) =
        ((r - Real.cos (τ - φ) : ℝ) : ℂ) * Complex.exp (Complex.I * φ) -
        ((Real.sin (τ - φ) : ℝ) : ℂ) * (Complex.I * Complex.exp (Complex.I * φ)) := by
      dsimp [x]; rw [hy_decomp]; push_cast; ring
    have hcoeff : ∀ (a b c : ℝ),
        a • (b • (((c : ℝ) : ℂ) * Complex.exp (Complex.I * φ) -
          ((Real.sin (τ - φ) : ℝ) : ℂ) * (Complex.I * Complex.exp (Complex.I * φ)))) =
        ((a * b * c : ℝ) : ℂ) * Complex.exp (Complex.I * φ) +
        ((-a * b * Real.sin (τ - φ) : ℝ) : ℂ) * (Complex.I * Complex.exp (Complex.I * φ)) := by
      intro a b c; rw [smul_smul, Complex.real_smul]; push_cast; ring
    rw [norm_sub_exp_sq r φ τ, hdiff_decomp, exp_I_mul_add_pi_div_two_aux, hcoeff,
      poissonKernelRadial_def, conjugatePoissonKernel_def]
    have hcancel : (r ^ 2 + 1 - 2 * r * Real.cos (τ - φ)) *
        (r ^ 2 + 1 - 2 * r * Real.cos (τ - φ))⁻¹ = 1 := mul_inv_cancel₀ (hden_pos τ).ne'
    have hr_cancel : r * r⁻¹ = 1 := mul_inv_cancel₀ hr0.ne'
    congr 2
    · congr 1; rw [div_eq_mul_inv, div_eq_mul_inv]
      linear_combination (g τ * (2 * r)⁻¹) * hcancel +
        (g τ * Real.cos (τ - φ) * (r ^ 2 + 1 - 2 * r * Real.cos (τ - φ))⁻¹ -
          g τ * r * (r ^ 2 + 1 - 2 * r * Real.cos (τ - φ))⁻¹) * hr_cancel
    · congr 1; rw [div_eq_mul_inv]
      linear_combination
        (g τ * Real.sin (τ - φ) * (r ^ 2 + 1 - 2 * r * Real.cos (τ - φ))⁻¹) * hr_cancel
  have hP_cont : Continuous fun τ ↦ poissonKernelRadial r (τ - φ) := by
    simp_rw [poissonKernelRadial_def]
    exact continuous_const.div (by fun_prop) fun τ ↦ (hden_pos τ).ne'
  have hK_cont : Continuous fun τ ↦ conjugatePoissonKernel r (τ - φ) := by
    simp_rw [conjugatePoissonKernel_def]
    exact Continuous.div (by fun_prop) (by fun_prop) fun τ ↦ (hden_pos τ).ne'
  have hi1 : IntervalIntegrable
      (fun τ ↦ (1 / (2 * r) - (2 * r)⁻¹ * poissonKernelRadial r (τ - φ)) * g τ)
      volume (-Real.pi) Real.pi :=
    ((continuous_const.sub (continuous_const.mul hP_cont)).mul hg).intervalIntegrable _ _
  have hi2 : IntervalIntegrable
      (fun τ ↦ -r⁻¹ * conjugatePoissonKernel r (τ - φ) * g τ) volume (-Real.pi) Real.pi :=
    (((continuous_const : Continuous fun _ : ℝ ↦ (-r⁻¹ : ℝ)).mul hK_cont).mul
      hg).intervalIntegrable _ _
  simp_rw [hker]
  rw [intervalIntegral.integral_add
      ((intervalIntegrable_ofReal_aux hi1).mul_const _)
      ((intervalIntegrable_ofReal_aux hi2).mul_const _),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
    intervalIntegral_ofReal_aux hi1, intervalIntegral_ofReal_aux hi2]
  have hreal1 : (∫ τ in (-Real.pi)..Real.pi,
      (1 / (2 * r) - (2 * r)⁻¹ * poissonKernelRadial r (τ - φ)) * g τ) =
      (2 * r)⁻¹ * (∫ τ in (-Real.pi)..Real.pi, g τ) -
        (Real.pi * r⁻¹) * diskDirichletIntegral g r φ := by
    simp_rw [show ∀ τ : ℝ, (1 / (2 * r) - (2 * r)⁻¹ * poissonKernelRadial r (τ - φ)) * g τ =
      (1 / (2 * r)) * g τ - (2 * r)⁻¹ * (poissonKernelRadial r (τ - φ) * g τ) by intro; ring]
    rw [intervalIntegral.integral_sub
        (f := fun τ ↦ (1 / (2 * r)) * g τ)
        (g := fun τ ↦ (2 * r)⁻¹ * (poissonKernelRadial r (τ - φ) * g τ))
        ((hg.intervalIntegrable _ _).const_mul _)
        (((hP_cont.mul hg).intervalIntegrable _ _).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      diskDirichletIntegral_def]
    field_simp [Real.pi_ne_zero, hr0.ne']
  have hreal2 : (∫ τ in (-Real.pi)..Real.pi, -r⁻¹ * conjugatePoissonKernel r (τ - φ) * g τ) =
      -(Real.pi * r⁻¹) * diskConjugateIntegral g r φ := by
    simp_rw [show ∀ τ : ℝ, -r⁻¹ * conjugatePoissonKernel r (τ - φ) * g τ =
      (-r⁻¹) * (conjugatePoissonKernel r (τ - φ) * g τ) by intro; ring]
    rw [intervalIntegral.integral_const_mul, diskConjugateIntegral_def]
    field_simp [Real.pi_ne_zero]
  rw [hreal1, hreal2, Complex.real_smul]; push_cast
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.ofReal_ne_zero.mpr hr0.ne']; ring

/-! ### Cartesian Polar-Frame Decompositions of `∇ U` and `∇ W` -/

/-- Change-of-variables identity `diskConjugateIntegral h r φ = π⁻¹ * exteriorConjugateConv h r φ`
for `2π`-periodic `h`. -/
theorem diskConjugateIntegral_eq_inv_pi_mul_exteriorConjugateConv {h : ℝ → ℝ}
    (hper : Function.Periodic h (2 * Real.pi)) (r φ : ℝ) :
    diskConjugateIntegral h r φ = Real.pi⁻¹ * exteriorConjugateConv h r φ := by
  rw [diskConjugateIntegral_def, exteriorConjugateConv_def]; congr 1
  have hper_int : Function.Periodic
      (fun u : ℝ ↦ conjugatePoissonKernel r u * h (u + φ)) (2 * Real.pi) := fun u ↦ by
    dsimp only; rw [conjugatePoissonKernel_def, conjugatePoissonKernel_def, Real.sin_add_two_pi,
      Real.cos_add_two_pi, show u + 2 * Real.pi + φ = (u + φ) + 2 * Real.pi by ring, hper]
  have hshift := hper_int.intervalIntegral_add_eq (-Real.pi - φ) (-Real.pi)
  rw [show -Real.pi - φ + 2 * Real.pi = Real.pi - φ by ring,
    show -Real.pi + 2 * Real.pi = Real.pi by ring] at hshift
  have hcongr : (∫ τ in (-Real.pi)..Real.pi, conjugatePoissonKernel r (τ - φ) * h τ) =
      ∫ τ in (-Real.pi)..Real.pi, conjugatePoissonKernel r (τ - φ) * h ((τ - φ) + φ) :=
    intervalIntegral.integral_congr fun τ _ ↦ by rw [sub_add_cancel]
  rw [hcongr, intervalIntegral.integral_comp_sub_right
      (fun u : ℝ ↦ conjugatePoissonKernel r u * h (u + φ)) φ (a := -Real.pi) (b := Real.pi),
    hshift]
  exact intervalIntegral.integral_congr fun u _ ↦ mul_comm _ _

/-- Integration-by-parts identity `exteriorConjugateConvComplex h x = π * diskNeumannIntegral h' x`
on `{1 < ‖x‖}` for `2π`-periodic `C¹` `h`. -/
theorem exteriorConjugateConvComplex_eq_pi_mul_diskNeumann_deriv {h : ℝ → ℝ}
    (hper : Function.Periodic h (2 * Real.pi)) (hh : ContDiff ℝ 1 h) {x : ℂ} (hx : 1 < ‖x‖) :
    exteriorConjugateConvComplex h x = Real.pi * diskNeumannIntegral (deriv h) x := by
  let r : ℝ := ‖x‖; let φ : ℝ := Complex.arg x
  have hr0 : 0 ≤ r := zero_le_one.trans hx.le
  have hconj : diskConjugateIntegral h r φ = Real.pi⁻¹ * exteriorConjugateConvComplex h x := by
    rw [exteriorConjugateConvComplex_def]
    exact diskConjugateIntegral_eq_inv_pi_mul_exteriorConjugateConv hper r φ
  have hibp_ext : diskNeumannIntegral (deriv h) x = diskConjugateIntegral h r φ := by
    conv_lhs => rw [polar_decomp_complex x]
    rw [diskNeumannIntegral_def, diskConjugateIntegral_def]
    let u : ℝ → ℝ := fun τ ↦ (2 : ℝ)⁻¹ * Real.log (r ^ 2 + 1 - 2 * r * Real.cos (τ - φ))
    have hlog_eq : ∀ τ : ℝ,
        Real.log ‖(r : ℂ) * Complex.exp (Complex.I * φ) - Complex.exp (Complex.I * τ)‖ = u τ := by
      intro τ; dsimp [u]
      have h2 :
          2 * Real.log ‖(r : ℂ) * Complex.exp (Complex.I * φ) - Complex.exp (Complex.I * τ)‖ =
          Real.log (r ^ 2 + 1 - 2 * r * Real.cos (τ - φ)) := by
        rw [← norm_sub_exp_sq r φ τ, Real.log_pow]; ring
      linarith
    have hu'_cont : Continuous fun τ ↦ conjugatePoissonKernel r (τ - φ) := by
      simp_rw [conjugatePoissonKernel_def]
      exact Continuous.div (by fun_prop) (by fun_prop)
        fun τ ↦ (poisson_denom_pos hr0 hx.ne' (τ - φ)).ne'
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -Real.pi) (b := Real.pi)
      (fun τ _ ↦ hasDerivAt_half_log_poissonDenom hr0 hx.ne' φ τ)
      (fun τ _ ↦ ((hh.differentiable (by decide)) τ).hasDerivAt)
      (hu'_cont.intervalIntegrable _ _) ((hh.continuous_deriv le_rfl).intervalIntegrable _ _)
    have hu_per : u Real.pi = u (-Real.pi) := by
      dsimp [u]; rw [show Real.pi - φ = (-Real.pi - φ) + 2 * Real.pi by ring, Real.cos_add_two_pi]
    have hh_per : h Real.pi = h (-Real.pi) := by
      conv_lhs => rw [show Real.pi = -Real.pi + 2 * Real.pi by ring]
      exact hper (-Real.pi)
    rw [show (∫ τ in (-Real.pi)..Real.pi,
          Real.log ‖(r : ℂ) * Complex.exp (Complex.I * φ) - Complex.exp (Complex.I * τ)‖ *
            deriv h τ) = ∫ τ in (-Real.pi)..Real.pi, u τ * deriv h τ from
        intervalIntegral.integral_congr fun τ _ ↦ by rw [hlog_eq], hibp]
    change -(Real.pi)⁻¹ * (u Real.pi * h Real.pi - u (-Real.pi) * h (-Real.pi) -
      ∫ τ in (-Real.pi)..Real.pi, conjugatePoissonKernel r (τ - φ) * h τ) = _
    rw [hu_per, hh_per, sub_self, zero_sub]; ring
  rw [hibp_ext, hconj, mul_inv_cancel_left₀ Real.pi_ne_zero]

/-- Polar unit-vector rewrite `exp(I * arg x) = ‖x‖⁻¹ * x` and
`exp(I * (arg x + π/2)) = I * ‖x‖⁻¹ * x` for `0 < ‖x‖`. -/
theorem exp_arg_eq_inv_norm_mul {x : ℂ} (hx0 : 0 < ‖x‖) :
    Complex.exp (Complex.I * Complex.arg x) = ((‖x‖ : ℂ)⁻¹) * x ∧
    Complex.exp (Complex.I * (Complex.arg x + Real.pi / 2)) =
      Complex.I * (((‖x‖ : ℂ)⁻¹) * x) := by
  have hcr : (‖x‖ : ℂ)⁻¹ * (‖x‖ : ℂ) = 1 :=
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hx0.ne')
  have h1 : Complex.exp (Complex.I * Complex.arg x) = ((‖x‖ : ℂ)⁻¹) * x := by
    conv_rhs => arg 2; rw [polar_decomp_complex x]
    rw [← mul_assoc, hcr, one_mul]
  exact ⟨h1, by rw [exp_I_mul_add_pi_div_two_aux, h1]⟩

/-- Polar-frame decomposition of `∇ (x ↦ exteriorPoissonConv h ‖x‖ (arg x))` on `{1 < ‖x‖}`. -/
theorem grad_exteriorPoisson_polar_frame {h : ℝ → ℝ}
    (hper : Function.Periodic h (2 * Real.pi)) (hh : ContDiff ℝ 1 h) {x : ℂ} (hx : 1 < ‖x‖) :
    ∇ (fun z : ℂ ↦ exteriorPoissonConv h ‖z‖ (Complex.arg z)) x =
      (-Real.pi⁻¹ * exteriorConjugateConvComplex (deriv h) x) • ((‖x‖ ^ 2)⁻¹ • x) +
      (exteriorPoissonConv (deriv h) ‖x‖ (Complex.arg x)) •
        ((‖x‖ ^ 2)⁻¹ • (Complex.I * x)) := by
  have hx0 : 0 < ‖x‖ := zero_lt_one.trans hx
  obtain ⟨hexp1, hexp2⟩ := exp_arg_eq_inv_norm_mul hx0
  have hper_d := periodic_deriv_of_periodic hper (hh.differentiable (by decide))
  conv_lhs => arg 2; rw [polar_decomp_complex x]
  rw [exterior_relation_formula_dirichlet hper hh hx (Complex.arg x),
    diskConjugateIntegral_eq_inv_pi_mul_exteriorConjugateConv hper_d ‖x‖ (Complex.arg x),
    ← exteriorPoissonConv_eq_diskDirichletIntegral (deriv h) ‖x‖ (Complex.arg x),
    exteriorConjugateConvComplex_def, hexp1, hexp2]
  simp only [Complex.real_smul]; push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hx0.ne', Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

/-- Polar-frame decomposition of `∇ (exteriorConjugateConvComplex h)` on `{1 < ‖x‖}`. -/
theorem grad_exteriorConjugate_polar_frame {h : ℝ → ℝ}
    (hper : Function.Periodic h (2 * Real.pi)) (hh : ContDiff ℝ 1 h) {x : ℂ} (hx : 1 < ‖x‖) :
    ∇ (exteriorConjugateConvComplex h) x =
      (Real.pi * exteriorPoissonConv (deriv h) ‖x‖ (Complex.arg x)) • ((‖x‖ ^ 2)⁻¹ • x) +
      (exteriorConjugateConvComplex (deriv h) x) • ((‖x‖ ^ 2)⁻¹ • (Complex.I * x)) := by
  have hx0 : 0 < ‖x‖ := zero_lt_one.trans hx
  obtain ⟨hexp1, hexp2⟩ := exp_arg_eq_inv_norm_mul hx0
  have hev : exteriorConjugateConvComplex h =ᶠ[𝓝 x]
      fun z ↦ Real.pi * diskNeumannIntegral (deriv h) z :=
    Filter.eventuallyEq_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hx)
      fun z hz ↦ exteriorConjugateConvComplex_eq_pi_mul_diskNeumann_deriv hper hh hz
  have hdiff_d :=
    (hasGradientAt_diskNeumannIntegral_ext (hh.continuous_deriv le_rfl) hx).differentiableAt
  rw [hev.gradient_eq, gradient,
    show fderiv ℝ (fun z ↦ Real.pi * diskNeumannIntegral (deriv h) z) x =
      Real.pi • fderiv ℝ (diskNeumannIntegral (deriv h)) x from fderiv_const_mul hdiff_d Real.pi,
    map_smul]
  have hint0 : (∫ τ in (-Real.pi)..Real.pi, deriv h τ) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ _ ↦ ((hh.differentiable (by decide)) τ).hasDerivAt)
      ((hh.continuous_deriv le_rfl).intervalIntegrable _ _)]
    conv_lhs => arg 1; arg 1; rw [show Real.pi = -Real.pi + 2 * Real.pi by ring]
    rw [hper (-Real.pi), sub_self]
  have hper_d := periodic_deriv_of_periodic hper (hh.differentiable (by decide))
  change Real.pi • ∇ (diskNeumannIntegral (deriv h)) x = _
  conv_lhs => arg 2; rw [polar_decomp_complex x]
  rw [exterior_relation_formula_neumann (hh.continuous_deriv le_rfl) hx (Complex.arg x), hint0,
    diskConjugateIntegral_eq_inv_pi_mul_exteriorConjugateConv hper_d ‖x‖ (Complex.arg x),
    ← exteriorPoissonConv_eq_diskDirichletIntegral (deriv h) ‖x‖ (Complex.arg x),
    exteriorConjugateConvComplex_def, hexp1, hexp2]
  simp only [Complex.real_smul]; push_cast
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.ofReal_ne_zero.mpr hx0.ne']
  ring

end Papers.arxiv_1906_09110

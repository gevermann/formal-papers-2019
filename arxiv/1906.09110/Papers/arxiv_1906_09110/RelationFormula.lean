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
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Calculus.Gradient

/-!
# Relation Formula Between the Dirichlet and Neumann Problems on the Unit Disk

This module formalizes Section 1.2 and Section 3 ("Relation Formula") of Cañulef-Aguilar and
Henao (`arXiv:1906.09110`), proving all identities unconditionally under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1906_09110.diskNeumannIntegral_deriv_eq_diskConjugateIntegral`:
  integration-by-parts identity `(1.11)` expressing the single-layer Neumann potential of `g'`
  as the conjugate Poisson integral of `g`.
* `Papers.arxiv_1906_09110.hasGradientAt_poissonKernelCartesian`,
  `Papers.arxiv_1906_09110.gradient_poissonKernelCartesian_polar`,
  `Papers.arxiv_1906_09110.partial_re_poissonKernelCartesian_polar`,
  `Papers.arxiv_1906_09110.partial_im_poissonKernelCartesian_polar`: Cartesian and polar
  spatial derivatives of the Poisson kernel on the unit disk.
* `Papers.arxiv_1906_09110.integral_poisson_radial_part_ibp`,
  `Papers.arxiv_1906_09110.integral_poisson_tangential_part_ibp`: angular integration-by-parts
  identities for the differentiated Poisson kernel.
* `Papers.arxiv_1906_09110.hasGradientAt_diskDirichletIntegral`,
  `Papers.arxiv_1906_09110.hasGradientAt_diskNeumannIntegral`,
  `Papers.arxiv_1906_09110.gradient_diskNeumannIntegral_punctured`: differentiation under the
  integral sign for the Dirichlet and Neumann disk integrals.
* `Papers.arxiv_1906_09110.relation_formula_dirichlet`,
  `Papers.arxiv_1906_09110.relation_formula_neumann`: Theorem 1.3 (`rfthm`), expressing
  `∇u(re^{iφ})` and `∇w(re^{iφ})` in the polar frame `{e^{iφ}, e^{i(φ + π/2)}}`.
* `Papers.arxiv_1906_09110.dirichlet_grad_eq_rotate_neumann_grad`: Corollary 1.4,
  `∇u(re^{iφ}) = ∇ω(re^{iφ}) · e^{iπ/2}` when `∂ω/∂ν = g'` on `∂B(0, 1)`.
* `Papers.arxiv_1906_09110.schwarz_integral_formula`,
  `Papers.arxiv_1906_09110.holomorphic_dirichlet_sub_I_neumann`: identification of `u - i ω`
  with the holomorphic Schwarz integral on `B(0, 1)`.

## Source correspondence

* Section 1.2 (`bvpn2`, equation `(1.11)`, Theorem 1.3 (`rfthm`), Corollary 1.4, and Remark 1.6)
* Section 3 ("Relation Formula", proof of Theorem 1.3 (`rfthm`))
-/

public section

noncomputable section

namespace Papers.arxiv_1906_09110

open Complex Filter InnerProductSpace MeasureTheory Metric Real Set
open scoped Gradient Interval Topology

/-! ### Elementary Polar, Complex Gradient, and Interval-Integral Helpers -/

private lemma exp_I_mul_add_pi_div_two (φ : ℝ) :
    Complex.exp (Complex.I * (φ + Real.pi / 2)) = Complex.I * Complex.exp (Complex.I * φ) := by
  have harg : Complex.I * (φ + Real.pi / 2) = Complex.I * φ + (Real.pi / 2) * Complex.I := by
    ring
  rw [harg, Complex.exp_add, Complex.exp_pi_div_two_mul_I]
  ring

private lemma exp_I_mul_add_pi (φ : ℝ) :
    Complex.exp (Complex.I * (φ + Real.pi)) = -Complex.exp (Complex.I * φ) := by
  have harg : Complex.I * (φ + Real.pi) = Complex.I * φ + (Real.pi : ℂ) * Complex.I := by
    ring
  rw [harg, Complex.exp_add, Complex.exp_pi_mul_I]
  ring

private lemma fderiv_apply_one_eq_gradient_re (f : ℂ → ℝ) (x : ℂ) :
    fderiv ℝ f x 1 = (∇ f x).re := by
  rw [← toDual_gradient, toDual_apply_apply, Complex.inner]
  simp

private lemma fderiv_apply_I_eq_gradient_im (f : ℂ → ℝ) (x : ℂ) :
    fderiv ℝ f x Complex.I = (∇ f x).im := by
  rw [← toDual_gradient, toDual_apply_apply, Complex.inner]
  simp

private lemma hasGradientAt_mul_const {f : ℂ → ℝ} {f' x : ℂ}
    (hf : HasGradientAt f f' x) (c : ℝ) :
    HasGradientAt (fun z ↦ f z * c) (c • f') x := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf ⊢
  refine (hf.mul_const c).congr_fderiv ?_
  ext v
  simp only [smul_apply, toDual_apply_apply, Complex.inner,
    Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    map_mul, Complex.conj_ofReal, smul_eq_mul]
  ring

private lemma hasGradientAt_const_smul {f : ℂ → ℝ} {f' x : ℂ}
    (c : ℝ) (hf : HasGradientAt f f' x) :
    HasGradientAt (fun z ↦ c * f z) (c • f') x := by
  simpa only [mul_comm] using hasGradientAt_mul_const hf c

private lemma hasDerivAt_cos_sub (φ τ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.cos (s - φ)) (-Real.sin (τ - φ)) τ := by
  simpa only [Function.comp_def, id_eq, mul_one] using
    (Real.hasDerivAt_cos (τ - φ)).comp τ ((hasDerivAt_id τ).sub_const φ)

private lemma hasDerivAt_sin_sub (φ τ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sin (s - φ)) (Real.cos (τ - φ)) τ := by
  simpa only [Function.comp_def, id_eq, mul_one] using
    (Real.hasDerivAt_sin (τ - φ)).comp τ ((hasDerivAt_id τ).sub_const φ)

private lemma intervalIntegrable_ofReal {f : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun τ ↦ (f τ : ℂ)) volume a b :=
  ⟨Complex.ofRealCLM.integrable_comp hf.1, Complex.ofRealCLM.integrable_comp hf.2⟩

private lemma intervalIntegral_ofReal {f : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    (∫ τ in a..b, (f τ : ℂ)) = ((∫ τ in a..b, f τ : ℝ) : ℂ) :=
  Complex.ofRealCLM.intervalIntegral_comp_comm hf

private lemma diskDirichletIntegral_norm_arg_eq (g : ℝ → ℝ) (x : ℂ) :
    diskDirichletIntegral g ‖x‖ (Complex.arg x) =
      (2 * Real.pi)⁻¹ * ∫ τ in (-Real.pi)..Real.pi,
        ((1 - ‖x‖ ^ 2) / ‖x - Complex.exp (Complex.I * τ)‖ ^ 2) * g τ := by
  rw [diskDirichletIntegral_def]
  congr 1
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  have hx : ((‖x‖ : ℝ) : ℂ) * Complex.exp (Complex.I * (Complex.arg x : ℝ)) = x := by
    rw [mul_comm Complex.I (Complex.arg x : ℂ)]
    exact Complex.norm_mul_exp_arg_mul_I x
  have hnorm : ‖x - Complex.exp (Complex.I * τ)‖ ^ 2 =
      ‖x‖ ^ 2 + 1 - 2 * ‖x‖ * Real.cos (τ - Complex.arg x) := by
    conv_lhs => rw [← hx]
    exact norm_sub_exp_sq ‖x‖ (Complex.arg x) τ
  rw [poissonKernelRadial_def, hnorm]

private lemma hasGradientAt_intervalIntegral_of_dominated
    {F : ℂ → ℝ → ℝ} {G : ℂ → ℝ → ℂ} {x : ℂ} {s : Set ℂ} {a b : ℝ} {bound : ℝ → ℝ}
    (hs : s ∈ 𝓝 x) (hF_cont : ∀ z ∈ s, Continuous (F z))
    (hG_cont : Continuous (G x))
    (h_bound : ∀ᵐ τ ∂volume.restrict (Ι a b), ∀ z ∈ s, ‖G z τ‖ ≤ bound τ)
    (bound_int : IntervalIntegrable bound volume a b)
    (h_diff : ∀ τ : ℝ, ∀ z ∈ s, HasGradientAt (F · τ) (G z τ) z) :
    HasGradientAt (fun z : ℂ ↦ ∫ τ in a..b, F z τ) (∫ τ in a..b, G x τ) x := by
  let F' : ℂ → ℝ → (ℂ →L[ℝ] ℝ) := fun z τ ↦ toDual ℝ ℂ (G z τ)
  have hF_meas : ∀ᶠ z in 𝓝 x, AEStronglyMeasurable (F z) (volume.restrict (Ι a b)) := by
    filter_upwards [hs] with z hz
    exact (hF_cont z hz).aestronglyMeasurable
  have hF_int : IntervalIntegrable (F x) volume a b :=
    (hF_cont x (mem_of_mem_nhds hs)).intervalIntegrable a b
  have hF'_meas : AEStronglyMeasurable (F' x) (volume.restrict (Ι a b)) :=
    (toDual ℝ ℂ).continuous.comp_aestronglyMeasurable hG_cont.aestronglyMeasurable
  have h_bound' : ∀ᵐ τ ∂volume.restrict (Ι a b), ∀ z ∈ s, ‖F' z τ‖ ≤ bound τ :=
    h_bound.mono fun τ hτ z hz ↦ by dsimp [F']; rw [LinearIsometryEquiv.norm_map]; exact hτ z hz
  have h_diff' : ∀ᵐ τ ∂volume.restrict (Ι a b), ∀ z ∈ s, HasFDerivAt (F · τ) (F' z τ) z :=
    Filter.Eventually.of_forall fun τ z hz ↦ hasGradientAt_iff_hasFDerivAt.mp (h_diff τ z hz)
  have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le''
    hs hF_meas hF_int hF'_meas h_bound' bound_int h_diff'
  rw [hasGradientAt_iff_hasFDerivAt]
  let L : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) := (toDual ℝ ℂ).toContinuousLinearEquiv.toContinuousLinearMap
  have hcomm : (∫ τ in a..b, F' x τ) = L (∫ τ in a..b, G x τ) :=
    L.intervalIntegral_comp_comm (hG_cont.intervalIntegrable a b)
  refine hmain.congr_fderiv ?_
  rw [hcomm]
  rfl

/-! ### Integration-by-Parts Identity `(1.10)` -/

/-- Derivative with respect to `τ` of `(1 / 2) log (r^2 + 1 - 2 r cos(τ - φ))` is `K_r(τ - φ)`. -/
theorem hasDerivAt_half_log_poissonDenom {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≠ 1) (φ τ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (2 : ℝ)⁻¹ * Real.log (r ^ 2 + 1 - 2 * r * Real.cos (s - φ)))
      (conjugatePoissonKernel r (τ - φ)) τ := by
  have hpos : 0 < r ^ 2 + 1 - 2 * r * Real.cos (τ - φ) := poisson_denom_pos hr0 hr1 (τ - φ)
  have hden : HasDerivAt (fun s : ℝ ↦ r ^ 2 + 1 - 2 * r * Real.cos (s - φ))
      (2 * r * Real.sin (τ - φ)) τ := by
    convert ((hasDerivAt_cos_sub φ τ).const_mul (2 * r)).const_sub (r ^ 2 + 1) using 1; ring
  have hlog : HasDerivAt
      (fun s : ℝ ↦ (2 : ℝ)⁻¹ * Real.log (r ^ 2 + 1 - 2 * r * Real.cos (s - φ)))
      ((2 : ℝ)⁻¹ * ((2 * r * Real.sin (τ - φ)) / (r ^ 2 + 1 - 2 * r * Real.cos (τ - φ)))) τ :=
    (hden.log hpos.ne').const_mul (2 : ℝ)⁻¹
  convert hlog using 1
  rw [conjugatePoissonKernel_def]
  ring

/-- Integration-by-parts identity `(1.10)`: for `0 ≤ r < 1` and `2π`-periodic `C¹` boundary data
`g`, the single-layer Neumann potential of `g'` equals the conjugate Poisson integral of `g`. -/
theorem diskNeumannIntegral_deriv_eq_diskConjugateIntegral {g : ℝ → ℝ}
    (hper : Function.Periodic g (2 * Real.pi)) (hg : ContDiff ℝ 1 g)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (φ : ℝ) :
    diskNeumannIntegral (deriv g) ((r : ℂ) * Complex.exp (Complex.I * φ)) =
      diskConjugateIntegral g r φ := by
  rw [diskNeumannIntegral_def, diskConjugateIntegral_def]
  let u : ℝ → ℝ := fun τ ↦ (2 : ℝ)⁻¹ * Real.log (r ^ 2 + 1 - 2 * r * Real.cos (τ - φ))
  have hlog_eq : ∀ τ : ℝ,
      Real.log ‖(r : ℂ) * Complex.exp (Complex.I * φ) - Complex.exp (Complex.I * τ)‖ = u τ := by
    intro τ
    have hsq := norm_sub_exp_sq r φ τ
    have h2 : 2 * Real.log ‖(r : ℂ) * Complex.exp (Complex.I * φ) - Complex.exp (Complex.I * τ)‖ =
        Real.log (r ^ 2 + 1 - 2 * r * Real.cos (τ - φ)) := by
      rw [← hsq, Real.log_pow]; ring
    dsimp [u]; linarith
  have hu'_cont : Continuous fun τ ↦ conjugatePoissonKernel r (τ - φ) := by
    rw [funext fun τ ↦ conjugatePoissonKernel_def r (τ - φ)]
    exact Continuous.div (by fun_prop) (by fun_prop) fun τ ↦
      (poisson_denom_pos hr0 hr1.ne (τ - φ)).ne'
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := -Real.pi) (b := Real.pi)
    (fun τ _ ↦ hasDerivAt_half_log_poissonDenom hr0 hr1.ne φ τ)
    (fun τ _ ↦ ((hg.differentiable (by decide)) τ).hasDerivAt)
    (hu'_cont.intervalIntegrable _ _)
    ((hg.continuous_deriv le_rfl).intervalIntegrable _ _)
  have hu_per : u Real.pi = u (-Real.pi) := by
    dsimp [u]
    have harg : Real.pi - φ = (-Real.pi - φ) + 2 * Real.pi := by ring
    rw [harg, Real.cos_add_two_pi]
  have hg_per : g Real.pi = g (-Real.pi) := by
    have harg : Real.pi = -Real.pi + 2 * Real.pi := by ring
    calc g Real.pi = g (-Real.pi + 2 * Real.pi) := congr_arg g harg
      _ = g (-Real.pi) := hper (-Real.pi)
  have hibp' : ∫ τ in (-Real.pi)..Real.pi, u τ * deriv g τ =
      -∫ τ in (-Real.pi)..Real.pi, conjugatePoissonKernel r (τ - φ) * g τ := by
    rw [hibp]
    change u Real.pi * g Real.pi - u (-Real.pi) * g (-Real.pi) -
      ∫ τ in (-Real.pi)..Real.pi, conjugatePoissonKernel r (τ - φ) * g τ = _
    rw [hu_per, hg_per, sub_self, zero_sub]
  simp_rw [hlog_eq]
  rw [hibp']
  ring

/-! ### Kernel Differentiation and Angular Integration by Parts -/

/-- Spatial gradient of the Cartesian Poisson kernel `x ↦ (1 - ‖x‖^2) / ‖x - y‖^2` for `x ≠ y`. -/
theorem hasGradientAt_poissonKernelCartesian {x y : ℂ} (hxy : x ≠ y) :
    HasGradientAt (fun z : ℂ ↦ (1 - ‖z‖ ^ 2) / ‖z - y‖ ^ 2)
      (((-2 : ℝ) / ‖x - y‖ ^ 4) •
        (x * ((‖x - y‖ ^ 2 + 1 - ‖x‖ ^ 2 : ℝ) : ℂ) -
          y * ((1 - ‖x‖ ^ 2 : ℝ) : ℂ))) x := by
  have h0 : HasFDerivAt (fun z : ℂ ↦ ‖z‖ ^ 2) (toDual ℝ ℂ ((2 : ℝ) • x)) x := by
    simpa using hasGradientAt_iff_hasFDerivAt.mp (TauCeti.hasGradientAt_norm_sq_sub (0 : ℂ) x)
  have hnum : HasFDerivAt (fun z : ℂ ↦ 1 - ‖z‖ ^ 2) (toDual ℝ ℂ ((-2 : ℝ) • x)) x := by
    convert h0.const_sub (1 : ℝ) using 1
    rw [← map_neg, neg_smul]
  have hden := hasGradientAt_iff_hasFDerivAt.mp (TauCeti.hasGradientAt_norm_sq_sub y x)
  have hden_ne : ‖x - y‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy))
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hnum.mul ((hasDerivAt_inv hden_ne).hasFDerivAt.comp x hden)).congr_fderiv ?_
  ext v
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, smul_apply, toDual_apply_apply,
    real_inner_smul_left, smul_eq_mul]
  have hc : (‖x - y‖ ^ 2) ^ 2 = ‖x - y‖ ^ 4 := by ring
  rw [hc, div_eq_mul_inv]
  have hsub_inner :
      ⟪x * ((‖x - y‖ ^ 2 + 1 - ‖x‖ ^ 2 : ℝ) : ℂ) - y * ((1 - ‖x‖ ^ 2 : ℝ) : ℂ), v⟫_ℝ =
      (‖x - y‖ ^ 2 + 1 - ‖x‖ ^ 2) * ⟪x, v⟫_ℝ - (1 - ‖x‖ ^ 2) * ⟪y, v⟫_ℝ := by
    rw [inner_sub_left, mul_comm x, mul_comm y, ← Complex.real_smul, ← Complex.real_smul,
      real_inner_smul_left, real_inner_smul_left]
  have hinv : (‖x - y‖ ^ 2)⁻¹ = ‖x - y‖ ^ 2 * (‖x - y‖ ^ 4)⁻¹ := by
    rw [← hc]; field_simp [hden_ne]
  rw [Function.comp_apply, hinv, hsub_inner, inner_sub_left]
  ring

/-- Polar decomposition of `∇_x ((1 - ‖x‖^2) / ‖x - e^{iτ}‖^2)` at `x = r e^{iφ}`. -/
theorem gradient_poissonKernelCartesian_polar {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≠ 1) (φ τ : ℝ) :
    ∇ (fun z : ℂ ↦ (1 - ‖z‖ ^ 2) / ‖z - Complex.exp (Complex.I * τ)‖ ^ 2)
      ((r : ℂ) * Complex.exp (Complex.I * φ)) =
      ((-2 * (2 * r - (r ^ 2 + 1) * Real.cos (τ - φ)) /
        (1 + r ^ 2 - 2 * r * Real.cos (τ - φ)) ^ 2 : ℝ) : ℂ) *
        Complex.exp (Complex.I * φ) +
      ((2 * (1 - r ^ 2) * Real.sin (τ - φ) /
        (1 + r ^ 2 - 2 * r * Real.cos (τ - φ)) ^ 2 : ℝ) : ℂ) *
        Complex.exp (Complex.I * (φ + Real.pi / 2)) := by
  let x : ℂ := (r : ℂ) * Complex.exp (Complex.I * φ)
  let y : ℂ := Complex.exp (Complex.I * τ)
  have hxy : x ≠ y := by
    intro h
    have hnorm := congr_arg norm h
    simp only [x, y, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_exp_I_mul_ofReal, mul_one, abs_of_nonneg hr0] at hnorm
    exact hr1 hnorm
  rw [(hasGradientAt_poissonKernelCartesian hxy).gradient]
  have hx_sq : ‖x‖ ^ 2 = r ^ 2 := by simp [x, abs_of_nonneg hr0]
  have hxy_sq : ‖x - y‖ ^ 2 = 1 + r ^ 2 - 2 * r * Real.cos (τ - φ) := by
    linarith [norm_sub_exp_sq r φ τ]
  have hxy_four : ‖x - y‖ ^ 4 = (1 + r ^ 2 - 2 * r * Real.cos (τ - φ)) ^ 2 := by
    calc ‖x - y‖ ^ 4 = (‖x - y‖ ^ 2) ^ 2 := by ring
      _ = (1 + r ^ 2 - 2 * r * Real.cos (τ - φ)) ^ 2 := by rw [hxy_sq]
  have hy_decomp : y = Complex.exp (Complex.I * φ) *
      ((Real.cos (τ - φ) : ℂ) + (Real.sin (τ - φ) : ℂ) * Complex.I) := by
    have harg : Complex.I * (τ : ℂ) = Complex.I * (φ : ℂ) + ((τ - φ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    dsimp [y]
    rw [harg, Complex.exp_add, Complex.exp_ofReal_mul_I]
  rw [hx_sq, hxy_sq, hxy_four, exp_I_mul_add_pi_div_two, Complex.real_smul]
  dsimp [x]
  rw [hy_decomp]
  push_cast
  ring

/-- First partial derivative `∂/∂x₁ (P_r(τ - φ))` from Section 3. -/
theorem partial_re_poissonKernelCartesian_polar {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≠ 1) (φ τ : ℝ) :
    fderiv ℝ (fun z : ℂ ↦ (1 - ‖z‖ ^ 2) / ‖z - Complex.exp (Complex.I * τ)‖ ^ 2)
      ((r : ℂ) * Complex.exp (Complex.I * φ)) 1 =
      -2 * (Real.cos φ * (2 * r - (r ^ 2 + 1) * Real.cos (τ - φ)) +
        Real.sin φ * (1 - r ^ 2) * Real.sin (τ - φ)) /
        (1 + r ^ 2 - 2 * r * Real.cos (τ - φ)) ^ 2 := by
  rw [fderiv_apply_one_eq_gradient_re, gradient_poissonKernelCartesian_polar hr0 hr1 φ τ,
    exp_I_mul_add_pi_div_two, mul_comm Complex.I (φ : ℂ)]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.I_re, Complex.I_im]
  ring

/-- Second partial derivative `∂/∂x₂ (P_r(τ - φ))` from Section 3. -/
theorem partial_im_poissonKernelCartesian_polar {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≠ 1) (φ τ : ℝ) :
    fderiv ℝ (fun z : ℂ ↦ (1 - ‖z‖ ^ 2) / ‖z - Complex.exp (Complex.I * τ)‖ ^ 2)
      ((r : ℂ) * Complex.exp (Complex.I * φ)) Complex.I =
      -2 * (Real.sin φ * (2 * r - (r ^ 2 + 1) * Real.cos (τ - φ)) -
        Real.cos φ * (1 - r ^ 2) * Real.sin (τ - φ)) /
        (1 + r ^ 2 - 2 * r * Real.cos (τ - φ)) ^ 2 := by
  rw [fderiv_apply_I_eq_gradient_im, gradient_poissonKernelCartesian_polar hr0 hr1 φ τ,
    exp_I_mul_add_pi_div_two, mul_comm Complex.I (φ : ℂ)]
  simp only [Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.I_re, Complex.I_im]
  ring

/-- Angular derivative `d/dτ (sin(τ - φ) / (1 + r^2 - 2 r cos(τ - φ)))`. -/
theorem hasDerivAt_sin_div_poissonDenom {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≠ 1) (φ τ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sin (s - φ) / (1 + r ^ 2 - 2 * r * Real.cos (s - φ)))
      (-(2 * r - (r ^ 2 + 1) * Real.cos (τ - φ)) /
        (1 + r ^ 2 - 2 * r * Real.cos (τ - φ)) ^ 2) τ := by
  have hpos : 0 < 1 + r ^ 2 - 2 * r * Real.cos (τ - φ) := by
    linarith [poisson_denom_pos hr0 hr1 (τ - φ)]
  have hden : HasDerivAt (fun s : ℝ ↦ 1 + r ^ 2 - 2 * r * Real.cos (s - φ))
      (2 * r * Real.sin (τ - φ)) τ := by
    convert ((hasDerivAt_cos_sub φ τ).const_mul (2 * r)).const_sub (1 + r ^ 2) using 1; ring
  convert (hasDerivAt_sin_sub φ τ).div hden hpos.ne' using 1
  have htrig := Real.cos_sq_add_sin_sq (τ - φ)
  congr 1
  nlinarith

/-- Angular derivative `d/dτ ((1 + r^2 - 2 r cos(τ - φ))⁻¹)`. -/
theorem hasDerivAt_inv_poissonDenom {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≠ 1) (φ τ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (1 + r ^ 2 - 2 * r * Real.cos (s - φ))⁻¹)
      (-2 * r * Real.sin (τ - φ) /
        (1 + r ^ 2 - 2 * r * Real.cos (τ - φ)) ^ 2) τ := by
  have hpos : 0 < 1 + r ^ 2 - 2 * r * Real.cos (τ - φ) := by
    linarith [poisson_denom_pos hr0 hr1 (τ - φ)]
  have hden : HasDerivAt (fun s : ℝ ↦ 1 + r ^ 2 - 2 * r * Real.cos (s - φ))
      (2 * r * Real.sin (τ - φ)) τ := by
    convert ((hasDerivAt_cos_sub φ τ).const_mul (2 * r)).const_sub (1 + r ^ 2) using 1; ring
  convert hden.inv hpos.ne' using 1
  ring

/-- Radial-part integration by parts from Section 3 (lines 472–473). -/
theorem integral_poisson_radial_part_ibp {g : ℝ → ℝ}
    (hper : Function.Periodic g (2 * Real.pi)) (hg : ContDiff ℝ 1 g)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≠ 1) (φ : ℝ) :
    ∫ τ in (-Real.pi)..Real.pi,
      ((2 * r - (r ^ 2 + 1) * Real.cos (τ - φ)) /
        (1 + r ^ 2 - 2 * r * Real.cos (τ - φ)) ^ 2) * g τ =
      ∫ τ in (-Real.pi)..Real.pi,
        (Real.sin (τ - φ) / (1 + r ^ 2 - 2 * r * Real.cos (τ - φ))) * deriv g τ := by
  let u : ℝ → ℝ := fun τ ↦ Real.sin (τ - φ) / (1 + r ^ 2 - 2 * r * Real.cos (τ - φ))
  let u' : ℝ → ℝ := fun τ ↦ -(2 * r - (r ^ 2 + 1) * Real.cos (τ - φ)) /
    (1 + r ^ 2 - 2 * r * Real.cos (τ - φ)) ^ 2
  have hden_ne : ∀ τ : ℝ, 1 + r ^ 2 - 2 * r * Real.cos (τ - φ) ≠ 0 := by
    intro τ; linarith [poisson_denom_pos hr0 hr1 (τ - φ)]
  have hu'_cont : Continuous u' :=
    Continuous.div (by fun_prop) (by fun_prop) fun τ ↦ pow_ne_zero 2 (hden_ne τ)
  have hu' : IntervalIntegrable u' volume (-Real.pi) Real.pi :=
    hu'_cont.intervalIntegrable _ _
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun τ _ ↦ hasDerivAt_sin_div_poissonDenom hr0 hr1 φ τ)
    (fun τ _ ↦ ((hg.differentiable (by decide)) τ).hasDerivAt) hu'
    ((hg.continuous_deriv le_rfl).intervalIntegrable _ _)
  have hu_per : u Real.pi = u (-Real.pi) := by
    dsimp [u]
    have harg : Real.pi - φ = (-Real.pi - φ) + 2 * Real.pi := by ring
    rw [harg, Real.sin_add_two_pi, Real.cos_add_two_pi]
  have hg_per : g Real.pi = g (-Real.pi) := by
    have harg : Real.pi = -Real.pi + 2 * Real.pi := by ring
    calc g Real.pi = g (-Real.pi + 2 * Real.pi) := congr_arg g harg
      _ = g (-Real.pi) := hper (-Real.pi)
  have hneg : ∀ τ : ℝ,
      ((2 * r - (r ^ 2 + 1) * Real.cos (τ - φ)) /
        (1 + r ^ 2 - 2 * r * Real.cos (τ - φ)) ^ 2) * g τ = -(u' τ * g τ) :=
    fun τ ↦ by dsimp [u']; ring
  simp_rw [hneg]
  rw [intervalIntegral.integral_neg, hibp]
  change -∫ τ in (-Real.pi)..Real.pi, u' τ * g τ =
    u Real.pi * g Real.pi - u (-Real.pi) * g (-Real.pi) -
      ∫ τ in (-Real.pi)..Real.pi, u' τ * g τ
  rw [hu_per, hg_per, sub_self, zero_sub]

/-- Tangential-part integration by parts from Section 3 (lines 475–477). -/
theorem integral_poisson_tangential_part_ibp {g : ℝ → ℝ}
    (hper : Function.Periodic g (2 * Real.pi)) (hg : ContDiff ℝ 1 g)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≠ 1) (φ : ℝ) :
    ∫ τ in (-Real.pi)..Real.pi,
      ((1 - r ^ 2) * Real.sin (τ - φ) /
        (1 + r ^ 2 - 2 * r * Real.cos (τ - φ)) ^ 2) * g τ =
      (2 * r)⁻¹ * ∫ τ in (-Real.pi)..Real.pi,
        poissonKernelRadial r (τ - φ) * deriv g τ := by
  let u : ℝ → ℝ := fun τ ↦ (1 + r ^ 2 - 2 * r * Real.cos (τ - φ))⁻¹
  let u' : ℝ → ℝ := fun τ ↦ -2 * r * Real.sin (τ - φ) /
    (1 + r ^ 2 - 2 * r * Real.cos (τ - φ)) ^ 2
  have hden_ne : ∀ τ : ℝ, 1 + r ^ 2 - 2 * r * Real.cos (τ - φ) ≠ 0 := by
    intro τ; linarith [poisson_denom_pos hr0.le hr1 (τ - φ)]
  have hu'_cont : Continuous u' :=
    Continuous.div (by fun_prop) (by fun_prop) fun τ ↦ pow_ne_zero 2 (hden_ne τ)
  have hu' : IntervalIntegrable u' volume (-Real.pi) Real.pi :=
    hu'_cont.intervalIntegrable _ _
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun τ _ ↦ hasDerivAt_inv_poissonDenom hr0.le hr1 φ τ)
    (fun τ _ ↦ ((hg.differentiable (by decide)) τ).hasDerivAt) hu'
    ((hg.continuous_deriv le_rfl).intervalIntegrable _ _)
  have hu_per : u Real.pi = u (-Real.pi) := by
    dsimp [u]
    have harg : Real.pi - φ = (-Real.pi - φ) + 2 * Real.pi := by ring
    rw [harg, Real.cos_add_two_pi]
  have hg_per : g Real.pi = g (-Real.pi) := by
    have harg : Real.pi = -Real.pi + 2 * Real.pi := by ring
    calc g Real.pi = g (-Real.pi + 2 * Real.pi) := congr_arg g harg
      _ = g (-Real.pi) := hper (-Real.pi)
  have hscale : ∀ τ : ℝ,
      ((1 - r ^ 2) * Real.sin (τ - φ) /
        (1 + r ^ 2 - 2 * r * Real.cos (τ - φ)) ^ 2) * g τ =
      -((1 - r ^ 2) / (2 * r)) * (u' τ * g τ) := by
    intro τ; dsimp [u']; have hr := hr0.ne'; field_simp [hr, hden_ne τ]
  have hrhs : ∫ τ in (-Real.pi)..Real.pi, poissonKernelRadial r (τ - φ) * deriv g τ =
      (1 - r ^ 2) * ∫ τ in (-Real.pi)..Real.pi, u τ * deriv g τ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [poissonKernelRadial_def]; dsimp [u]; ring
  simp_rw [hscale]
  rw [intervalIntegral.integral_const_mul, hrhs, hibp]
  change -((1 - r ^ 2) / (2 * r)) * ∫ τ in (-Real.pi)..Real.pi, u' τ * g τ =
    (2 * r)⁻¹ * ((1 - r ^ 2) * (u Real.pi * g Real.pi - u (-Real.pi) * g (-Real.pi) -
      ∫ τ in (-Real.pi)..Real.pi, u' τ * g τ))
  rw [hu_per, hg_per, sub_self, zero_sub]
  ring

/-- Spatial gradient of `x ↦ log ‖x - y‖` for `x ≠ y`. -/
theorem hasGradientAt_log_norm_sub {x y : ℂ} (hxy : x ≠ y) :
    HasGradientAt (fun z : ℂ ↦ Real.log ‖z - y‖) ((‖x - y‖ ^ 2)⁻¹ • (x - y)) x := by
  have hpos : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hxy)
  have hlog : HasDerivAt (fun s : ℝ ↦ (2 : ℝ)⁻¹ * Real.log s)
      ((2 : ℝ)⁻¹ * (‖x - y‖ ^ 2)⁻¹) (‖x - y‖ ^ 2) :=
    (Real.hasDerivAt_log hpos.ne').const_mul (2 : ℝ)⁻¹
  have hsq := hasGradientAt_iff_hasFDerivAt.mp (TauCeti.hasGradientAt_norm_sq_sub y x)
  rw [hasGradientAt_iff_hasFDerivAt]
  have hcomp : HasFDerivAt ((fun s : ℝ ↦ (2 : ℝ)⁻¹ * Real.log s) ∘ fun z : ℂ ↦ ‖z - y‖ ^ 2)
      (toDual ℝ ℂ ((‖x - y‖ ^ 2)⁻¹ • (x - y))) x := by
    refine (hlog.hasFDerivAt.comp x hsq).congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      toDual_apply_apply, real_inner_smul_left, smul_eq_mul]
    ring
  have hfun : ((fun s : ℝ ↦ (2 : ℝ)⁻¹ * Real.log s) ∘ fun z : ℂ ↦ ‖z - y‖ ^ 2) =
      fun z : ℂ ↦ Real.log ‖z - y‖ := by
    ext z; simp [Real.log_pow]
  rwa [hfun] at hcomp

/-! ### Differentiation Under the Integral Sign on `B(0, 1)` -/

/-- Differentiation under the integral sign for the Dirichlet Poisson integral on `B(0, 1)`. -/
theorem hasGradientAt_diskDirichletIntegral {g : ℝ → ℝ}
    (hg : Continuous g) {x : ℂ} (hx : x ∈ Metric.ball (0 : ℂ) 1) :
    HasGradientAt
      (fun z : ℂ ↦ (2 * Real.pi)⁻¹ * ∫ τ in (-Real.pi)..Real.pi,
        ((1 - ‖z‖ ^ 2) / ‖z - Complex.exp (Complex.I * τ)‖ ^ 2) * g τ)
      ((2 * Real.pi)⁻¹ • ∫ τ in (-Real.pi)..Real.pi,
        (g τ) • (((-2 : ℝ) / ‖x - Complex.exp (Complex.I * τ)‖ ^ 4) •
          (x * ((‖x - Complex.exp (Complex.I * τ)‖ ^ 2 + 1 - ‖x‖ ^ 2 : ℝ) : ℂ) -
            Complex.exp (Complex.I * τ) * ((1 - ‖x‖ ^ 2 : ℝ) : ℂ)))) x := by
  have hx1 : ‖x‖ < 1 := by simpa [Metric.mem_ball] using hx
  let δ : ℝ := (1 - ‖x‖) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hx1)
  have hball_bounds : ∀ z ∈ Metric.ball x δ, ∀ τ : ℝ,
      ‖z‖ ≤ 1 ∧ δ ≤ ‖z - Complex.exp (Complex.I * τ)‖ ∧ z ≠ Complex.exp (Complex.I * τ) := by
    intro z hz τ
    have hzx : ‖z - x‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have htri := norm_le_insert' z x
    have hz1 : ‖z‖ ≤ 1 := by dsimp [δ] at hzx; linarith
    have hexp : ‖Complex.exp (Complex.I * τ)‖ = 1 := Complex.norm_exp_I_mul_ofReal τ
    have hlow : δ ≤ ‖z - Complex.exp (Complex.I * τ)‖ := by
      have hrev : ‖Complex.exp (Complex.I * τ)‖ - ‖z‖ ≤ ‖z - Complex.exp (Complex.I * τ)‖ := by
        rw [norm_sub_rev]; exact norm_sub_norm_le _ _
      dsimp [δ] at hzx ⊢; linarith
    have hne : z ≠ Complex.exp (Complex.I * τ) := by
      intro h0; simp [h0] at hlow; linarith
    exact ⟨hz1, hlow, hne⟩
  have hG_s : Continuous fun τ : ℝ ↦ (-2 : ℝ) / ‖x - Complex.exp (Complex.I * τ)‖ ^ 4 :=
    continuous_const.div (by fun_prop) fun τ ↦
      pow_ne_zero 4 (hδ.trans_le (hball_bounds x (Metric.mem_ball_self hδ) τ).2.1).ne'
  have hG_v : Continuous fun τ : ℝ ↦
      x * ((‖x - Complex.exp (Complex.I * τ)‖ ^ 2 + 1 - ‖x‖ ^ 2 : ℝ) : ℂ) -
        Complex.exp (Complex.I * τ) * ((1 - ‖x‖ ^ 2 : ℝ) : ℂ) := by fun_prop
  have hmain := hasGradientAt_intervalIntegral_of_dominated (a := -Real.pi) (b := Real.pi)
    (Metric.ball_mem_nhds x hδ)
    (fun z hz ↦ (continuous_const.div (by fun_prop) fun τ ↦
      pow_ne_zero 2 (hδ.trans_le (hball_bounds z hz τ).2.1).ne').mul hg)
    (hg.smul (hG_s.smul hG_v))
    (Filter.Eventually.of_forall fun τ z hz ↦ ?_)
    ((hg.norm.const_mul (12 / δ ^ 4)).intervalIntegrable (-Real.pi) Real.pi)
    (fun τ z hz ↦ hasGradientAt_mul_const
      (hasGradientAt_poissonKernelCartesian (hball_bounds z hz τ).2.2) (g τ))
  · exact hasGradientAt_const_smul (2 * Real.pi)⁻¹ hmain
  · obtain ⟨hz1, hlow, _⟩ := hball_bounds z hz τ
    have hpos : 0 < ‖z - Complex.exp (Complex.I * τ)‖ := hδ.trans_le hlow
    have hexp : ‖Complex.exp (Complex.I * τ)‖ = 1 := Complex.norm_exp_I_mul_ofReal τ
    have hdiff_le : ‖z - Complex.exp (Complex.I * τ)‖ ≤ 2 := by
      linarith [norm_sub_le z (Complex.exp (Complex.I * τ))]
    have h1 : |1 - ‖z‖ ^ 2| ≤ 1 := by
      rw [abs_of_nonneg (by nlinarith [norm_nonneg z])]; nlinarith [norm_nonneg z]
    have h2 : |‖z - Complex.exp (Complex.I * τ)‖ ^ 2 + 1 - ‖z‖ ^ 2| ≤ 5 := by
      have h2_nonneg : 0 ≤ ‖z - Complex.exp (Complex.I * τ)‖ ^ 2 + 1 - ‖z‖ ^ 2 := by
        nlinarith [norm_nonneg z, norm_nonneg (z - Complex.exp (Complex.I * τ))]
      rw [abs_of_nonneg h2_nonneg]
      nlinarith [norm_nonneg z, norm_nonneg (z - Complex.exp (Complex.I * τ))]
    have hvec : ‖z * ((‖z - Complex.exp (Complex.I * τ)‖ ^ 2 + 1 - ‖z‖ ^ 2 : ℝ) : ℂ) -
        Complex.exp (Complex.I * τ) * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)‖ ≤ 6 := by
      calc ‖z * ((‖z - Complex.exp (Complex.I * τ)‖ ^ 2 + 1 - ‖z‖ ^ 2 : ℝ) : ℂ) -
              Complex.exp (Complex.I * τ) * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)‖
          ≤ ‖z * ((‖z - Complex.exp (Complex.I * τ)‖ ^ 2 + 1 - ‖z‖ ^ 2 : ℝ) : ℂ)‖ +
              ‖Complex.exp (Complex.I * τ) * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)‖ := norm_sub_le _ _
        _ = ‖z‖ * |‖z - Complex.exp (Complex.I * τ)‖ ^ 2 + 1 - ‖z‖ ^ 2| +
              ‖Complex.exp (Complex.I * τ)‖ * |1 - ‖z‖ ^ 2| := by
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
              Real.norm_eq_abs]
        _ ≤ 1 * 5 + 1 * 1 := by nlinarith [norm_nonneg z]
        _ = 6 := by norm_num
    have hδ4 : δ ^ 4 ≤ ‖z - Complex.exp (Complex.I * τ)‖ ^ 4 := pow_le_pow_left₀ hδ.le hlow 4
    change ‖(g τ : ℝ) • (((-2 : ℝ) / ‖z - Complex.exp (Complex.I * τ)‖ ^ 4) •
      (z * ((‖z - Complex.exp (Complex.I * τ)‖ ^ 2 + 1 - ‖z‖ ^ 2 : ℝ) : ℂ) -
        Complex.exp (Complex.I * τ) * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)))‖ ≤ (12 / δ ^ 4) * |g τ|
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_neg,
      abs_of_pos (by positivity : (0 : ℝ) < 2), abs_of_pos (pow_pos hpos 4)]
    calc |g τ| * ((2 / ‖z - Complex.exp (Complex.I * τ)‖ ^ 4) *
            ‖z * ((‖z - Complex.exp (Complex.I * τ)‖ ^ 2 + 1 - ‖z‖ ^ 2 : ℝ) : ℂ) -
              Complex.exp (Complex.I * τ) * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)‖)
        ≤ |g τ| * ((2 / δ ^ 4) * 6) := by gcongr
      _ = (12 / δ ^ 4) * |g τ| := by ring

/-- Differentiation under the integral sign for the logarithmic Neumann potential on `B(0, 1)`. -/
theorem hasGradientAt_diskNeumannIntegral {g : ℝ → ℝ}
    (hg : Continuous g) {x : ℂ} (hx : x ∈ Metric.ball (0 : ℂ) 1) :
    HasGradientAt (diskNeumannIntegral g)
      (-(Real.pi)⁻¹ • ∫ τ in (-Real.pi)..Real.pi,
        (g τ) • ((‖x - Complex.exp (Complex.I * τ)‖ ^ 2)⁻¹ •
          (x - Complex.exp (Complex.I * τ)))) x := by
  have hx1 : ‖x‖ < 1 := by simpa [Metric.mem_ball] using hx
  let δ : ℝ := (1 - ‖x‖) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hx1)
  have hball_bounds : ∀ z ∈ Metric.ball x δ, ∀ τ : ℝ,
      δ ≤ ‖z - Complex.exp (Complex.I * τ)‖ ∧ z ≠ Complex.exp (Complex.I * τ) := by
    intro z hz τ
    have hzx : ‖z - x‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have htri := norm_le_insert' z x
    have hexp : ‖Complex.exp (Complex.I * τ)‖ = 1 := Complex.norm_exp_I_mul_ofReal τ
    have hlow : δ ≤ ‖z - Complex.exp (Complex.I * τ)‖ := by
      have hrev : ‖Complex.exp (Complex.I * τ)‖ - ‖z‖ ≤ ‖z - Complex.exp (Complex.I * τ)‖ := by
        rw [norm_sub_rev]; exact norm_sub_norm_le _ _
      dsimp [δ] at hzx ⊢; linarith
    have hne : z ≠ Complex.exp (Complex.I * τ) := by
      intro h0; simp [h0] at hlow; linarith
    exact ⟨hlow, hne⟩
  have hG_s : Continuous fun τ : ℝ ↦ (‖x - Complex.exp (Complex.I * τ)‖ ^ 2)⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun τ ↦
      pow_ne_zero 2 (hδ.trans_le (hball_bounds x (Metric.mem_ball_self hδ) τ).1).ne'
  have hG_v : Continuous fun τ : ℝ ↦ x - Complex.exp (Complex.I * τ) := by fun_prop
  have hmain := hasGradientAt_intervalIntegral_of_dominated (a := -Real.pi) (b := Real.pi)
    (Metric.ball_mem_nhds x hδ)
    (fun z hz ↦ (Continuous.log (by fun_prop) fun τ ↦
      (hδ.trans_le (hball_bounds z hz τ).1).ne').mul hg)
    (hg.smul (hG_s.smul hG_v))
    (Filter.Eventually.of_forall fun τ z hz ↦ ?_)
    ((hg.norm.const_mul δ⁻¹).intervalIntegrable (-Real.pi) Real.pi)
    (fun τ z hz ↦ hasGradientAt_mul_const
      (hasGradientAt_log_norm_sub (hball_bounds z hz τ).2) (g τ))
  · have hfun : diskNeumannIntegral g = fun z : ℂ ↦
        -(Real.pi)⁻¹ * ∫ τ in (-Real.pi)..Real.pi,
          Real.log ‖z - Complex.exp (Complex.I * τ)‖ * g τ := by
      ext z; exact diskNeumannIntegral_def g z
    rw [hfun]
    exact hasGradientAt_const_smul (-(Real.pi)⁻¹) hmain
  · obtain ⟨hlow, _⟩ := hball_bounds z hz τ
    have hpos : 0 < ‖z - Complex.exp (Complex.I * τ)‖ := hδ.trans_le hlow
    change ‖(g τ : ℝ) • ((‖z - Complex.exp (Complex.I * τ)‖ ^ 2)⁻¹ •
      (z - Complex.exp (Complex.I * τ)))‖ ≤ δ⁻¹ * |g τ|
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv,
      abs_of_pos (sq_pos_of_pos hpos)]
    have hsimp : (‖z - Complex.exp (Complex.I * τ)‖ ^ 2)⁻¹ * ‖z - Complex.exp (Complex.I * τ)‖ =
        ‖z - Complex.exp (Complex.I * τ)‖⁻¹ := by field_simp [hpos.ne']
    rw [hsimp, mul_comm |g τ|]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ hlow) (abs_nonneg _)

/-- Gradient of `diskNeumannIntegral g` on the punctured disk `B(0, 1) \ {0}`. -/
theorem gradient_diskNeumannIntegral_punctured {g : ℝ → ℝ}
    (hg : Continuous g) {x : ℂ} (hx : x ∈ Metric.ball (0 : ℂ) 1 \ {0}) :
    ∇ (diskNeumannIntegral g) x =
      -(Real.pi)⁻¹ • ∫ τ in (-Real.pi)..Real.pi,
        (g τ) • ((‖x - Complex.exp (Complex.I * τ)‖ ^ 2)⁻¹ •
          (x - Complex.exp (Complex.I * τ))) :=
  (hasGradientAt_diskNeumannIntegral hg hx.1).gradient

/-! ### Theorem `rfthm` and Its Rotation Corollary -/

/-- First relation formula (Theorem `rfthm`): polar gradient of the Dirichlet Poisson extension
in terms of the conjugate and radial Poisson integrals of `g'`. -/
theorem relation_formula_dirichlet {g : ℝ → ℝ}
    (hper : Function.Periodic g (2 * Real.pi)) (hg : ContDiff ℝ 1 g)
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (φ : ℝ) :
    ∇ (fun x : ℂ ↦ (2 * Real.pi)⁻¹ * ∫ τ in (-Real.pi)..Real.pi,
        ((1 - ‖x‖ ^ 2) / ‖x - Complex.exp (Complex.I * τ)‖ ^ 2) * g τ)
      ((r : ℂ) * Complex.exp (Complex.I * φ)) =
      -((r : ℂ)⁻¹) * (diskConjugateIntegral (deriv g) r φ : ℂ) * Complex.exp (Complex.I * φ) +
      ((r : ℂ)⁻¹) * (diskDirichletIntegral (deriv g) r φ : ℂ) *
        Complex.exp (Complex.I * (φ + Real.pi / 2)) := by
  let x : ℂ := (r : ℂ) * Complex.exp (Complex.I * φ)
  have hx : x ∈ Metric.ball (0 : ℂ) 1 := by simp [x, Metric.mem_ball, abs_of_pos hr.1, hr.2]
  rw [(hasGradientAt_diskDirichletIntegral hg.continuous hx).gradient]
  have hker : ∀ τ : ℝ,
      (g τ) • (((-2 : ℝ) / ‖x - Complex.exp (Complex.I * τ)‖ ^ 4) •
        (x * ((‖x - Complex.exp (Complex.I * τ)‖ ^ 2 + 1 - ‖x‖ ^ 2 : ℝ) : ℂ) -
          Complex.exp (Complex.I * τ) * ((1 - ‖x‖ ^ 2 : ℝ) : ℂ))) =
      (((-2 * (2 * r - (r ^ 2 + 1) * Real.cos (τ - φ)) /
          (1 + r ^ 2 - 2 * r * Real.cos (τ - φ)) ^ 2) * g τ : ℝ) : ℂ) *
        Complex.exp (Complex.I * φ) +
      (((2 * (1 - r ^ 2) * Real.sin (τ - φ) /
          (1 + r ^ 2 - 2 * r * Real.cos (τ - φ)) ^ 2) * g τ : ℝ) : ℂ) *
        Complex.exp (Complex.I * (φ + Real.pi / 2)) := by
    intro τ
    have hxy : x ≠ Complex.exp (Complex.I * τ) := by
      intro h
      have hnorm := congr_arg norm h
      simp only [x, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_exp_I_mul_ofReal, mul_one, abs_of_pos hr.1] at hnorm
      linarith [hr.2]
    have hgrad := gradient_poissonKernelCartesian_polar hr.1.le hr.2.ne φ τ
    rw [(hasGradientAt_poissonKernelCartesian hxy).gradient] at hgrad
    rw [hgrad, Complex.real_smul]; push_cast; ring
  have hden_ne : ∀ τ : ℝ, 1 + r ^ 2 - 2 * r * Real.cos (τ - φ) ≠ 0 := by
    intro τ; linarith [poisson_denom_pos hr.1.le hr.2.ne (τ - φ)]
  have hrad_cont : Continuous fun τ : ℝ ↦
      (-2 * (2 * r - (r ^ 2 + 1) * Real.cos (τ - φ)) /
        (1 + r ^ 2 - 2 * r * Real.cos (τ - φ)) ^ 2) * g τ :=
    (Continuous.div (by fun_prop) (by fun_prop) fun τ ↦ pow_ne_zero 2 (hden_ne τ)).mul hg.continuous
  have htan_cont : Continuous fun τ : ℝ ↦
      (2 * (1 - r ^ 2) * Real.sin (τ - φ) /
        (1 + r ^ 2 - 2 * r * Real.cos (τ - φ)) ^ 2) * g τ :=
    (Continuous.div (by fun_prop) (by fun_prop) fun τ ↦ pow_ne_zero 2 (hden_ne τ)).mul hg.continuous
  have hint1 : IntervalIntegrable
      (fun τ ↦ (((-2 * (2 * r - (r ^ 2 + 1) * Real.cos (τ - φ)) /
        (1 + r ^ 2 - 2 * r * Real.cos (τ - φ)) ^ 2) * g τ : ℝ) : ℂ) *
        Complex.exp (Complex.I * φ)) volume (-Real.pi) Real.pi :=
    (intervalIntegrable_ofReal (hrad_cont.intervalIntegrable _ _)).mul_const _
  have hint2 : IntervalIntegrable
      (fun τ ↦ (((2 * (1 - r ^ 2) * Real.sin (τ - φ) /
        (1 + r ^ 2 - 2 * r * Real.cos (τ - φ)) ^ 2) * g τ : ℝ) : ℂ) *
        Complex.exp (Complex.I * (φ + Real.pi / 2))) volume (-Real.pi) Real.pi :=
    (intervalIntegrable_ofReal (htan_cont.intervalIntegrable _ _)).mul_const _
  simp_rw [hker]
  rw [intervalIntegral.integral_add hint1 hint2,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
    intervalIntegral_ofReal (hrad_cont.intervalIntegrable _ _),
    intervalIntegral_ofReal (htan_cont.intervalIntegrable _ _)]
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
  rw [hrad_scale, htan_scale,
    integral_poisson_radial_part_ibp hper hg hr.1.le hr.2.ne φ,
    integral_poisson_tangential_part_ibp hper hg hr.1 hr.2.ne φ]
  have hconj_eq : ∫ τ in (-Real.pi)..Real.pi,
      (Real.sin (τ - φ) / (1 + r ^ 2 - 2 * r * Real.cos (τ - φ))) * deriv g τ =
      r⁻¹ * (Real.pi * diskConjugateIntegral (deriv g) r φ) := by
    rw [diskConjugateIntegral_def, mul_inv_cancel_left₀ Real.pi_ne_zero,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [conjugatePoissonKernel_def]
    have hden_eq : r ^ 2 + 1 - 2 * r * Real.cos (τ - φ) =
        1 + r ^ 2 - 2 * r * Real.cos (τ - φ) := by ring
    rw [hden_eq]; field_simp [hr.1.ne', hden_ne τ]
  have hdir_eq : ∫ τ in (-Real.pi)..Real.pi,
      poissonKernelRadial r (τ - φ) * deriv g τ =
      (2 * Real.pi) * diskDirichletIntegral (deriv g) r φ := by
    rw [diskDirichletIntegral_def, ← mul_assoc,
      mul_inv_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero), one_mul]
  rw [hconj_eq, hdir_eq, Complex.real_smul]; push_cast
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.1.ne'
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hr_ne, hpi_ne]

/-- Second relation formula (Theorem `rfthm`): polar gradient of the zero-mean Neumann potential
in terms of the radial and conjugate Poisson integrals of `g`. -/
theorem relation_formula_neumann {g : ℝ → ℝ}
    (hg : Continuous g) (hmean : (∫ τ in (-Real.pi)..Real.pi, g τ) = 0)
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (φ : ℝ) :
    ∇ (diskNeumannIntegral g) ((r : ℂ) * Complex.exp (Complex.I * φ)) =
      ((r : ℂ)⁻¹) * (diskDirichletIntegral g r φ : ℂ) * Complex.exp (Complex.I * φ) +
      ((r : ℂ)⁻¹) * (diskConjugateIntegral g r φ : ℂ) *
        Complex.exp (Complex.I * (φ + Real.pi / 2)) := by
  let x : ℂ := (r : ℂ) * Complex.exp (Complex.I * φ)
  have hx : x ∈ Metric.ball (0 : ℂ) 1 := by simp [x, Metric.mem_ball, abs_of_pos hr.1, hr.2]
  rw [(hasGradientAt_diskNeumannIntegral hg hx).gradient]
  have hden_pos : ∀ τ : ℝ, 0 < r ^ 2 + 1 - 2 * r * Real.cos (τ - φ) :=
    fun τ ↦ poisson_denom_pos hr.1.le hr.2.ne (τ - φ)
  have hker : ∀ τ : ℝ,
      (g τ) • ((‖x - Complex.exp (Complex.I * τ)‖ ^ 2)⁻¹ •
        (x - Complex.exp (Complex.I * τ))) =
      (((1 / (2 * r) - (2 * r)⁻¹ * poissonKernelRadial r (τ - φ)) * g τ : ℝ) : ℂ) *
        Complex.exp (Complex.I * φ) +
      ((-r⁻¹ * conjugatePoissonKernel r (τ - φ) * g τ : ℝ) : ℂ) *
        Complex.exp (Complex.I * (φ + Real.pi / 2)) := by
    intro τ
    have hnorm : ‖x - Complex.exp (Complex.I * τ)‖ ^ 2 =
        r ^ 2 + 1 - 2 * r * Real.cos (τ - φ) := norm_sub_exp_sq r φ τ
    have hy_decomp : Complex.exp (Complex.I * τ) = Complex.exp (Complex.I * φ) *
        ((Real.cos (τ - φ) : ℂ) + (Real.sin (τ - φ) : ℂ) * Complex.I) := by
      have harg : Complex.I * (τ : ℂ) = Complex.I * (φ : ℂ) + ((τ - φ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_ofReal_mul_I]
    have hdiff_decomp : x - Complex.exp (Complex.I * τ) =
        ((r - Real.cos (τ - φ) : ℝ) : ℂ) * Complex.exp (Complex.I * φ) -
        ((Real.sin (τ - φ) : ℝ) : ℂ) * (Complex.I * Complex.exp (Complex.I * φ)) := by
      dsimp [x]; rw [hy_decomp]; push_cast; ring
    rw [hnorm, hdiff_decomp, exp_I_mul_add_pi_div_two, smul_smul, Complex.real_smul,
      poissonKernelRadial_def, conjugatePoissonKernel_def]
    push_cast
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.1.ne'
    set d : ℂ := (r : ℂ) ^ 2 + 1 - 2 * (r : ℂ) * Complex.cos ((τ : ℂ) - (φ : ℂ))
    have hd_ne : d ≠ 0 := by
      have hd0 : ((r ^ 2 + 1 - 2 * r * Real.cos (τ - φ) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (hden_pos τ).ne'
      push_cast at hd0
      exact hd0
    field_simp [hr_ne, hd_ne]
    dsimp [d]
    ring
  have hP_cont : Continuous fun τ ↦ poissonKernelRadial r (τ - φ) := by
    rw [funext fun τ ↦ poissonKernelRadial_def r (τ - φ)]
    exact continuous_const.div (by fun_prop) fun τ ↦ (hden_pos τ).ne'
  have hK_cont : Continuous fun τ ↦ conjugatePoissonKernel r (τ - φ) := by
    rw [funext fun τ ↦ conjugatePoissonKernel_def r (τ - φ)]
    exact Continuous.div (by fun_prop) (by fun_prop) fun τ ↦ (hden_pos τ).ne'
  have hint1 : IntervalIntegrable
      (fun τ ↦ (((1 / (2 * r) - (2 * r)⁻¹ * poissonKernelRadial r (τ - φ)) * g τ : ℝ) : ℂ) *
        Complex.exp (Complex.I * φ)) volume (-Real.pi) Real.pi :=
    (intervalIntegrable_ofReal (Continuous.intervalIntegrable
      ((continuous_const.sub (continuous_const.mul hP_cont)).mul hg) _ _)).mul_const _
  have hint2 : IntervalIntegrable
      (fun τ ↦ ((-r⁻¹ * conjugatePoissonKernel r (τ - φ) * g τ : ℝ) : ℂ) *
        Complex.exp (Complex.I * (φ + Real.pi / 2))) volume (-Real.pi) Real.pi :=
    (intervalIntegrable_ofReal (Continuous.intervalIntegrable
      ((continuous_const.mul hK_cont).mul hg) _ _)).mul_const _
  simp_rw [hker]
  rw [intervalIntegral.integral_add hint1 hint2,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
    intervalIntegral_ofReal (f := fun τ ↦
      (1 / (2 * r) - (2 * r)⁻¹ * poissonKernelRadial r (τ - φ)) * g τ)
      (((continuous_const.sub (continuous_const.mul hP_cont)).mul hg).intervalIntegrable _ _),
    intervalIntegral_ofReal (f := fun τ ↦ -r⁻¹ * conjugatePoissonKernel r (τ - φ) * g τ)
      (((continuous_const.mul hK_cont).mul hg).intervalIntegrable _ _)]
  have hint_g : IntervalIntegrable g volume (-Real.pi) Real.pi := hg.intervalIntegrable _ _
  have hint_dir : IntervalIntegrable (fun τ ↦ poissonKernelRadial r (τ - φ) * g τ)
      volume (-Real.pi) Real.pi := (hP_cont.mul hg).intervalIntegrable _ _
  have hreal1 : (∫ τ in (-Real.pi)..Real.pi,
      (1 / (2 * r) - (2 * r)⁻¹ * poissonKernelRadial r (τ - φ)) * g τ) =
      -(Real.pi * r⁻¹) * diskDirichletIntegral g r φ := by
    have hsplit : ∀ τ : ℝ,
        (1 / (2 * r) - (2 * r)⁻¹ * poissonKernelRadial r (τ - φ)) * g τ =
        (1 / (2 * r)) * g τ - (2 * r)⁻¹ * (poissonKernelRadial r (τ - φ) * g τ) :=
      fun τ ↦ by ring
    simp_rw [hsplit]
    rw [intervalIntegral.integral_sub (hint_g.const_mul _) (hint_dir.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hmean, mul_zero, zero_sub, diskDirichletIntegral_def]
    field_simp [Real.pi_ne_zero]
  have hreal2 : (∫ τ in (-Real.pi)..Real.pi,
      -r⁻¹ * conjugatePoissonKernel r (τ - φ) * g τ) =
      -(Real.pi * r⁻¹) * diskConjugateIntegral g r φ := by
    have hrew : ∀ τ : ℝ,
        -r⁻¹ * conjugatePoissonKernel r (τ - φ) * g τ =
        (-r⁻¹) * (conjugatePoissonKernel r (τ - φ) * g τ) := fun τ ↦ by ring
    simp_rw [hrew]
    rw [intervalIntegral.integral_const_mul, diskConjugateIntegral_def]
    field_simp [Real.pi_ne_zero]
  rw [hreal1, hreal2, Complex.real_smul]; push_cast
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi_ne]; ring

/-- Rotation corollary: for `2π`-periodic `C¹` boundary data `g`, the gradient of the Poisson
extension `u` is the `π/2`-rotation of the gradient of the Neumann potential `ω` of `g'`. -/
theorem dirichlet_grad_eq_rotate_neumann_grad {g : ℝ → ℝ}
    (hper : Function.Periodic g (2 * Real.pi)) (hg : ContDiff ℝ 1 g)
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (φ : ℝ) :
    ∇ (fun x : ℂ ↦ (2 * Real.pi)⁻¹ * ∫ τ in (-Real.pi)..Real.pi,
        ((1 - ‖x‖ ^ 2) / ‖x - Complex.exp (Complex.I * τ)‖ ^ 2) * g τ)
      ((r : ℂ) * Complex.exp (Complex.I * φ)) =
      ∇ (diskNeumannIntegral (deriv g)) ((r : ℂ) * Complex.exp (Complex.I * φ)) *
        Complex.exp (Complex.I * (Real.pi / 2)) := by
  have hg'_cont : Continuous (deriv g) := hg.continuous_deriv le_rfl
  have hmean : (∫ τ in (-Real.pi)..Real.pi, deriv g τ) = 0 := by
    rw [intervalIntegral.integral_deriv_eq_sub
      (fun τ _ ↦ (hg.differentiable (by decide)) τ) (hg'_cont.intervalIntegrable _ _)]
    have harg : Real.pi = -Real.pi + 2 * Real.pi := by ring
    calc g Real.pi - g (-Real.pi) = g (-Real.pi + 2 * Real.pi) - g (-Real.pi) :=
          congr_arg (fun y ↦ g y - g (-Real.pi)) harg
      _ = 0 := sub_eq_zero.mpr (hper (-Real.pi))
  rw [relation_formula_dirichlet hper hg hr φ,
    relation_formula_neumann hg'_cont hmean hr φ]
  have hrot1 : Complex.exp (Complex.I * φ) * Complex.exp (Complex.I * (Real.pi / 2)) =
      Complex.exp (Complex.I * (φ + Real.pi / 2)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hrot2 : Complex.exp (Complex.I * (φ + Real.pi / 2)) *
      Complex.exp (Complex.I * (Real.pi / 2)) = -Complex.exp (Complex.I * φ) := by
    rw [← Complex.exp_add, ← exp_I_mul_add_pi]; congr 1; ring
  calc
    -((r : ℂ)⁻¹) * (diskConjugateIntegral (deriv g) r φ : ℂ) * Complex.exp (Complex.I * φ) +
        ((r : ℂ)⁻¹) * (diskDirichletIntegral (deriv g) r φ : ℂ) *
          Complex.exp (Complex.I * (φ + Real.pi / 2))
      = ((r : ℂ)⁻¹) * (diskDirichletIntegral (deriv g) r φ : ℂ) *
          (Complex.exp (Complex.I * φ) * Complex.exp (Complex.I * (Real.pi / 2))) +
        ((r : ℂ)⁻¹) * (diskConjugateIntegral (deriv g) r φ : ℂ) *
          (Complex.exp (Complex.I * (φ + Real.pi / 2)) *
            Complex.exp (Complex.I * (Real.pi / 2))) := by
        rw [hrot1, hrot2]; ring
    _ = (((r : ℂ)⁻¹) * (diskDirichletIntegral (deriv g) r φ : ℂ) * Complex.exp (Complex.I * φ) +
          ((r : ℂ)⁻¹) * (diskConjugateIntegral (deriv g) r φ : ℂ) *
            Complex.exp (Complex.I * (φ + Real.pi / 2))) *
          Complex.exp (Complex.I * (Real.pi / 2)) := by ring

/-! ### Schwarz Integral Formula and Holomorphicity of `u - i ω` -/

/-- Schwarz integral representation: for `2π`-periodic `C¹` boundary data `g`, `u(z) - i ω(z)`
equals the Herglotz–Riesz / Schwarz integral `(2π)⁻¹ ∫_{-π}^{π} ((e^{iτ} + z)/(e^{iτ} - z)) g(τ) dτ`
throughout the open unit disk `B(0, 1)`. -/
theorem schwarz_integral_formula {g : ℝ → ℝ}
    (hper : Function.Periodic g (2 * Real.pi)) (hg : ContDiff ℝ 1 g)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (((2 * Real.pi)⁻¹ * ∫ τ in (-Real.pi)..Real.pi,
        ((1 - ‖z‖ ^ 2) / ‖z - Complex.exp (Complex.I * τ)‖ ^ 2) * g τ : ℝ) : ℂ) -
      Complex.I * (diskNeumannIntegral (deriv g) z : ℂ) =
      ((2 * Real.pi : ℂ)⁻¹) * ∫ τ in (-Real.pi)..Real.pi,
        ((Complex.exp (Complex.I * τ) + z) / (Complex.exp (Complex.I * τ) - z)) * (g τ : ℂ) := by
  have hz1 : ‖z‖ < 1 := by simpa [Metric.mem_ball] using hz
  set r : ℝ := ‖z‖
  set φ : ℝ := Complex.arg z
  have hz_polar : z = (r : ℂ) * Complex.exp (Complex.I * φ) := by
    dsimp [r, φ]; rw [mul_comm Complex.I (Complex.arg z : ℂ)]
    exact (Complex.norm_mul_exp_arg_mul_I z).symm
  have hu : (2 * Real.pi)⁻¹ * ∫ τ in (-Real.pi)..Real.pi,
      ((1 - ‖z‖ ^ 2) / ‖z - Complex.exp (Complex.I * τ)‖ ^ 2) * g τ =
      diskDirichletIntegral g r φ := (diskDirichletIntegral_norm_arg_eq g z).symm
  have hω : diskNeumannIntegral (deriv g) z = diskConjugateIntegral g r φ := by
    rw [hz_polar]
    exact diskNeumannIntegral_deriv_eq_diskConjugateIntegral hper hg (norm_nonneg z) hz1 φ
  rw [hu, hω, diskDirichletIntegral_def, diskConjugateIntegral_def]
  have hden_pos : ∀ τ : ℝ, 0 < r ^ 2 + 1 - 2 * r * Real.cos (τ - φ) :=
    fun τ ↦ poisson_denom_pos (norm_nonneg z) hz1.ne (τ - φ)
  have hker : ∀ τ : ℝ,
      ((Complex.exp (Complex.I * τ) + z) / (Complex.exp (Complex.I * τ) - z)) * (g τ : ℂ) =
      ((poissonKernelRadial r (τ - φ) * g τ : ℝ) : ℂ) -
        Complex.I * (((2 * conjugatePoissonKernel r (τ - φ)) * g τ : ℝ) : ℂ) := by
    intro τ
    have hnorm : ‖Complex.exp (Complex.I * τ) - z‖ ^ 2 =
        r ^ 2 + 1 - 2 * r * Real.cos (τ - φ) := by
      rw [norm_sub_rev, hz_polar]; exact norm_sub_exp_sq r φ τ
    have hne : Complex.exp (Complex.I * τ) - z ≠ 0 := by
      intro h0
      have hsq : ‖Complex.exp (Complex.I * τ) - z‖ ^ 2 = 0 := by rw [h0]; simp
      linarith [hden_pos τ]
    have hmul_conj :
        (Complex.exp (Complex.I * τ) - z) * starRingEnd ℂ (Complex.exp (Complex.I * τ) - z) =
        ((r ^ 2 + 1 - 2 * r * Real.cos (τ - φ) : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
    have hexp_star : starRingEnd ℂ (Complex.exp (Complex.I * τ)) =
        Complex.exp (-Complex.I * (τ : ℂ)) := by
      rw [mul_comm Complex.I (τ : ℂ), ← Complex.exp_conj]; simp [mul_comm]
    have hz_star : starRingEnd ℂ z = (r : ℂ) * Complex.exp (-Complex.I * (φ : ℂ)) := by
      rw [hz_polar, map_mul, Complex.conj_ofReal, mul_comm Complex.I (φ : ℂ), ← Complex.exp_conj]
      simp [mul_comm]
    have h3 : Complex.exp (Complex.I * (τ : ℂ)) * Complex.exp (-Complex.I * (φ : ℂ)) =
        (Real.cos (τ - φ) : ℂ) + (Real.sin (τ - φ) : ℂ) * Complex.I := by
      rw [← Complex.exp_add]
      have harg : Complex.I * (τ : ℂ) + -Complex.I * (φ : ℂ) = ((τ - φ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_ofReal_mul_I]
    have h4 : Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (-Complex.I * (τ : ℂ)) =
        (Real.cos (τ - φ) : ℂ) - (Real.sin (τ - φ) : ℂ) * Complex.I := by
      rw [← Complex.exp_add]
      have harg : Complex.I * (φ : ℂ) + -Complex.I * (τ : ℂ) = ((φ - τ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_ofReal_mul_I]
      have hcos : Real.cos (φ - τ) = Real.cos (τ - φ) := by
        rw [← Real.cos_neg]; congr 1; ring
      have hsin : Real.sin (φ - τ) = -Real.sin (τ - φ) := by
        rw [← Real.sin_neg]; congr 1; ring
      rw [hcos, hsin]; push_cast; ring
    have hnum : (Complex.exp (Complex.I * τ) + z) *
        starRingEnd ℂ (Complex.exp (Complex.I * τ) - z) =
        ((1 - r ^ 2 : ℝ) : ℂ) - Complex.I * ((2 * r * Real.sin (τ - φ) : ℝ) : ℂ) := by
      rw [map_sub, hexp_star, hz_star]
      have h1 : Complex.exp (Complex.I * (τ : ℂ)) * Complex.exp (-Complex.I * (τ : ℂ)) = 1 := by
        rw [← Complex.exp_add]; simp
      have h2 : Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (-Complex.I * (φ : ℂ)) = 1 := by
        rw [← Complex.exp_add]; simp
      calc (Complex.exp (Complex.I * (τ : ℂ)) + z) *
            (Complex.exp (-Complex.I * (τ : ℂ)) - (r : ℂ) * Complex.exp (-Complex.I * (φ : ℂ)))
          = (Complex.exp (Complex.I * (τ : ℂ)) + (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) *
              (Complex.exp (-Complex.I * (τ : ℂ)) -
                (r : ℂ) * Complex.exp (-Complex.I * (φ : ℂ))) := by rw [hz_polar]
        _ = Complex.exp (Complex.I * (τ : ℂ)) * Complex.exp (-Complex.I * (τ : ℂ)) -
              (r : ℂ) ^ 2 * (Complex.exp (Complex.I * (φ : ℂ)) *
                Complex.exp (-Complex.I * (φ : ℂ))) +
              (r : ℂ) * (Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (-Complex.I * (τ : ℂ)) -
                Complex.exp (Complex.I * (τ : ℂ)) * Complex.exp (-Complex.I * (φ : ℂ))) := by ring
        _ = ((1 - r ^ 2 : ℝ) : ℂ) - Complex.I * ((2 * r * Real.sin (τ - φ) : ℝ) : ℂ) := by
              rw [h1, h2, h3, h4]; push_cast; ring
    have hdiv : (Complex.exp (Complex.I * τ) + z) / (Complex.exp (Complex.I * τ) - z) =
        (((1 - r ^ 2 : ℝ) : ℂ) - Complex.I * ((2 * r * Real.sin (τ - φ) : ℝ) : ℂ)) /
          ((r ^ 2 + 1 - 2 * r * Real.cos (τ - φ) : ℝ) : ℂ) := by
      rw [← hmul_conj, ← hnum]
      exact (mul_div_mul_right (Complex.exp (Complex.I * τ) + z)
        (Complex.exp (Complex.I * τ) - z) (star_ne_zero.mpr hne)).symm
    rw [hdiv, poissonKernelRadial_def, conjugatePoissonKernel_def]
    push_cast
    have hd_ne : ((r ^ 2 + 1 - 2 * r * Real.cos (τ - φ) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (hden_pos τ).ne'
    field_simp [hd_ne]
  have hP_cont : Continuous fun τ ↦ poissonKernelRadial r (τ - φ) := by
    rw [funext fun τ ↦ poissonKernelRadial_def r (τ - φ)]
    exact continuous_const.div (by fun_prop) fun τ ↦ (hden_pos τ).ne'
  have hK_cont : Continuous fun τ ↦ conjugatePoissonKernel r (τ - φ) := by
    rw [funext fun τ ↦ conjugatePoissonKernel_def r (τ - φ)]
    exact Continuous.div (by fun_prop) (by fun_prop) fun τ ↦ (hden_pos τ).ne'
  have hint1 : IntervalIntegrable
      (fun τ ↦ ((poissonKernelRadial r (τ - φ) * g τ : ℝ) : ℂ)) volume (-Real.pi) Real.pi :=
    intervalIntegrable_ofReal
      ((hP_cont.mul hg.continuous).intervalIntegrable (-Real.pi) Real.pi)
  have hint2 : IntervalIntegrable
      (fun τ ↦ Complex.I * (((2 * conjugatePoissonKernel r (τ - φ)) * g τ : ℝ) : ℂ))
      volume (-Real.pi) Real.pi :=
    (intervalIntegrable_ofReal (((continuous_const.mul hK_cont).mul
      hg.continuous).intervalIntegrable (-Real.pi) Real.pi)).const_mul Complex.I
  simp_rw [hker]
  rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul,
    intervalIntegral_ofReal (f := fun τ ↦ poissonKernelRadial r (τ - φ) * g τ)
      ((hP_cont.mul hg.continuous).intervalIntegrable _ _),
    intervalIntegral_ofReal (f := fun τ ↦ (2 * conjugatePoissonKernel r (τ - φ)) * g τ)
      (((continuous_const.mul hK_cont).mul hg.continuous).intervalIntegrable _ _)]
  have h2 : (∫ τ in (-Real.pi)..Real.pi, (2 * conjugatePoissonKernel r (τ - φ)) * g τ) =
      2 * ∫ τ in (-Real.pi)..Real.pi, conjugatePoissonKernel r (τ - φ) * g τ := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun τ _ ↦ by ring
  rw [h2]
  push_cast
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi_ne]

/-- Holomorphicity on `B(0, 1)` of `f(z) = u(z) - i ω(z)` for `2π`-periodic `C¹` data `g`. -/
theorem holomorphic_dirichlet_sub_I_neumann {g : ℝ → ℝ}
    (hper : Function.Periodic g (2 * Real.pi)) (hg : ContDiff ℝ 1 g) :
    DifferentiableOn ℂ (fun z : ℂ ↦
      (((2 * Real.pi)⁻¹ * ∫ τ in (-Real.pi)..Real.pi,
          ((1 - ‖z‖ ^ 2) / ‖z - Complex.exp (Complex.I * τ)‖ ^ 2) * g τ : ℝ) : ℂ) -
        Complex.I * (diskNeumannIntegral (deriv g) z : ℂ)) (Metric.ball (0 : ℂ) 1) := by
  have hg_cont_c : Continuous fun τ : ℝ ↦ (g τ : ℂ) :=
    Complex.continuous_ofReal.comp hg.continuous
  have hg_int : IntervalIntegrable (fun τ ↦ (g τ : ℂ)) volume (-Real.pi) Real.pi :=
    hg_cont_c.intervalIntegrable _ _
  have hschwarz_diff : DifferentiableOn ℂ (fun z : ℂ ↦
      ((2 * Real.pi : ℂ)⁻¹) * ∫ τ in (-Real.pi)..Real.pi,
        ((Complex.exp (Complex.I * τ) + z) / (Complex.exp (Complex.I * τ) - z)) * (g τ : ℂ))
      (Metric.ball (0 : ℂ) 1) := by
    intro z₀ hz₀
    have hz₀1 : ‖z₀‖ < 1 := by simpa [Metric.mem_ball] using hz₀
    let δ : ℝ := (1 - ‖z₀‖) / 2
    have hδ : 0 < δ := half_pos (sub_pos.mpr hz₀1)
    have hball_bounds : ∀ z ∈ Metric.ball z₀ δ, ∀ τ : ℝ,
        δ ≤ ‖Complex.exp (Complex.I * τ) - z‖ ∧ Complex.exp (Complex.I * τ) - z ≠ 0 := by
      intro z hz τ
      have hzz : ‖z - z₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have htri := norm_le_insert' z z₀
      have hexp : ‖Complex.exp (Complex.I * τ)‖ = 1 := Complex.norm_exp_I_mul_ofReal τ
      have hlow : δ ≤ ‖Complex.exp (Complex.I * τ) - z‖ := by
        have hrev : ‖Complex.exp (Complex.I * τ)‖ - ‖z‖ ≤ ‖Complex.exp (Complex.I * τ) - z‖ :=
          norm_sub_norm_le _ _
        dsimp [δ] at hzz ⊢; linarith
      have hne : Complex.exp (Complex.I * τ) - z ≠ 0 := by
        intro h0; simp [h0] at hlow; linarith
      exact ⟨hlow, hne⟩
    let F : ℂ → ℝ → ℂ := fun z τ ↦
      ((Complex.exp (Complex.I * τ) + z) / (Complex.exp (Complex.I * τ) - z)) * (g τ : ℂ)
    let F' : ℂ → ℝ → ℂ := fun z τ ↦
      (2 * Complex.exp (Complex.I * τ) / (Complex.exp (Complex.I * τ) - z) ^ 2) * (g τ : ℂ)
    have hdiff : ∀ τ : ℝ, ∀ z ∈ Metric.ball z₀ δ, HasDerivAt (F · τ) (F' z τ) z := by
      intro τ z hz
      obtain ⟨_, hne⟩ := hball_bounds z hz τ
      have h1 := ((hasDerivAt_id z).const_add (Complex.exp (Complex.I * τ))).div
        ((hasDerivAt_id z).const_sub (Complex.exp (Complex.I * τ))) hne
      refine (h1.mul_const (g τ : ℂ)).congr_deriv ?_
      dsimp [F']; field_simp [hne]; ring
    have hker_cont : ∀ z ∈ Metric.ball z₀ δ, Continuous fun τ : ℝ ↦
        (Complex.exp (Complex.I * τ) + z) / (Complex.exp (Complex.I * τ) - z) :=
      fun z hz ↦ Continuous.div (by fun_prop) (by fun_prop) fun τ ↦ (hball_bounds z hz τ).2
    have hF_meas : ∀ᶠ z in 𝓝 z₀,
        AEStronglyMeasurable (F z) (volume.restrict (Ι (-Real.pi) Real.pi)) := by
      filter_upwards [Metric.ball_mem_nhds z₀ hδ] with z hz
      exact ((hker_cont z hz).mul hg_cont_c).aestronglyMeasurable
    have hF_int : IntervalIntegrable (F z₀) volume (-Real.pi) Real.pi :=
      hg_int.continuousOn_mul (hker_cont z₀ (Metric.mem_ball_self hδ)).continuousOn
    have hker'_cont : Continuous fun τ : ℝ ↦
        2 * Complex.exp (Complex.I * τ) / (Complex.exp (Complex.I * τ) - z₀) ^ 2 :=
      Continuous.div (by fun_prop) (by fun_prop) fun τ ↦
        pow_ne_zero 2 (hball_bounds z₀ (Metric.mem_ball_self hδ) τ).2
    have hF'_meas : AEStronglyMeasurable (F' z₀) (volume.restrict (Ι (-Real.pi) Real.pi)) :=
      (hker'_cont.mul hg_cont_c).aestronglyMeasurable
    let bound : ℝ → ℝ := fun τ ↦ (2 / δ ^ 2) * |g τ|
    have h_bound : ∀ τ : ℝ, ∀ z ∈ Metric.ball z₀ δ, ‖F' z τ‖ ≤ bound τ := by
      intro τ z hz
      obtain ⟨hlow, _⟩ := hball_bounds z hz τ
      have hδ2 : δ ^ 2 ≤ ‖Complex.exp (Complex.I * τ) - z‖ ^ 2 := pow_le_pow_left₀ hδ.le hlow 2
      dsimp [F', bound]
      rw [norm_mul, norm_div, norm_mul, norm_pow, Complex.norm_ofNat,
        Complex.norm_exp_I_mul_ofReal, Complex.norm_real, Real.norm_eq_abs, mul_one]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left zero_le_two (sq_pos_of_pos hδ) hδ2) (abs_nonneg _)
    have bound_int : IntervalIntegrable bound volume (-Real.pi) Real.pi :=
      (hg.continuous.norm.const_mul (2 / δ ^ 2)).intervalIntegrable _ _
    have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds z₀ hδ) hF_meas hF_int hF'_meas
      (Filter.Eventually.of_forall fun τ _ ↦ h_bound τ) bound_int
      (Filter.Eventually.of_forall fun τ _ ↦ hdiff τ)
    exact (hmain.2.const_mul ((2 * Real.pi : ℂ)⁻¹)).differentiableAt.differentiableWithinAt
  exact hschwarz_diff.congr fun _ hz ↦ schwarz_integral_formula hper hg hz

end Papers.arxiv_1906_09110

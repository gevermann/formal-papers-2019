module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sylvain Ribault, "The non-rational limit of
   D-series minimal models", arXiv:1909.10784 (v4), https://arxiv.org/abs/1909.10784, DOI:
   https://doi.org/10.21468/SciPostPhysCore.3.1.002. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Contour.Residue.Basic

import PaperLib.Analysis.Distribution.SchwartzSpace.FourierContourShift
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic
import TauCeti.Analysis.Contour.PolarPart.SimplePole
import TauCeti.Analysis.Contour.Residue.SimplePole

/-!
# Strip Contour Shifting and Simple-Pole Residue Evaluation

Formalizes horizontal contour-shifting lemmas on horizontal strips and the odd-sine simple-pole
residue identity from Section 4.2 of Sylvain Ribault, *"The non-rational limit of D-series
minimal models"* (`arXiv:1909.10784v4`, `SciPost Phys. Core 3, 002 (2020)`).

## Main declarations

* `Papers.arxiv_1909_10784.norm_complex_sin_le`: upper bound `‖sin z‖ ≤ exp |z.im|`.
* `Papers.arxiv_1909_10784.integrable_shift_im_between`,
  `Papers.arxiv_1909_10784.integral_shift_im_between`: integrability and invariance of
  horizontal line integrals across `[min y₁ y₂, max y₁ y₂]` for strip-holomorphic functions with
  `(1 + t^2)⁻¹` decay.
* `Papers.arxiv_1909_10784.integral_even_add_sin_eq_residue`: simple-pole residue formula
  `∫_{ℝ + P₂} f(P) sin(ν P) dP = -π i sign(Im P₂) ∑_{a ∈ S} Res_a(f) sin(ν a)` for even
  meromorphic functions with simple real poles (Eq. (4.13), amended sign).
* `Papers.arxiv_1909_10784.erratum_line646_counterexample`: explicit counterexample on
  `f(z) = 2 exp(-z^2) / (z^2 - 1)`, `P₂ = i`, `ν = 1`, `S = {1, -1}` distinguishing the printed
  `+π i sign(Im P₂)` coefficient in Eq. (4.13) (`arXiv:1909.10784v4`) from the exact value.

## Source correspondence

* Section 4.2 ("Simplification and symmetrization"), Eqs. (4.12)–(4.13): strip contour shifting
  and simple-pole residue identity.

## Formalization notes

In Section 4.2 (Eq. (4.13) of `arXiv:1909.10784v4`), the residue identity for an even meromorphic
function with simple real poles is printed as
`\int_{\mathbb{R}+P_2} f(P)\sin(\nu P) dP = \pi i\,\mathrm{sign}(\Im P_2) \sum_a`
`\mathrm{Res}_a(f)\sin(\nu a)`, omitting the leading minus sign. The exact value is
`-\pi i\,\mathrm{sign}(\Im P_2) \sum_a \mathrm{Res}_a(f)\sin(\nu a)`, proved in
`integral_even_add_sin_eq_residue` and witnessed by `erratum_line646_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_1909_10784

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Complex sine growth bound and horizontal strip contour shifts -/

/-- Upper bound `‖Complex.sin z‖ ≤ Real.exp |z.im|`. -/
lemma norm_complex_sin_le (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  rw [Complex.sin]
  have h1 : ‖Complex.exp (-z * Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp, show (-z * Complex.I).re = z.im by simp]
    exact Real.exp_le_exp.mpr (le_abs_self z.im)
  have h2 : ‖Complex.exp (z * Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp, show (z * Complex.I).re = -z.im by simp]
    exact Real.exp_le_exp.mpr (neg_le_abs z.im)
  calc ‖(Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)) * Complex.I / 2‖
      = ‖Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)‖ * ‖Complex.I‖ / 2 := by
        rw [norm_div, norm_mul, Complex.norm_ofNat]
    _ ≤ (‖Complex.exp (-z * Complex.I)‖ + ‖Complex.exp (z * Complex.I)‖) * 1 / 2 := by
        rw [Complex.norm_I]; gcongr; exact norm_sub_le _ _
    _ ≤ (Real.exp |z.im| + Real.exp |z.im|) * 1 / 2 := by gcongr
    _ = Real.exp |z.im| := by ring

private lemma mem_uIcc_add_left_of_mem_uIcc_sub {y₁ y₂ u : ℝ} (hu : u ∈ Set.uIcc 0 (y₂ - y₁)) :
    u + y₁ ∈ Set.uIcc y₁ y₂ := by
  rw [Set.mem_uIcc] at hu ⊢
  rcases hu with ⟨h0, h1⟩ | ⟨h1, h0⟩
  · exact Or.inl ⟨by linarith, by linarith⟩
  · exact Or.inr ⟨by linarith, by linarith⟩

private lemma shift_im_strip_setup {g : ℂ → ℂ} {y₁ y₂ C : ℝ}
    (hg : DifferentiableOn ℂ g (Set.univ ×ℂ Set.uIcc y₁ y₂))
    (hbound : ∀ t : ℝ, ∀ y ∈ Set.uIcc y₁ y₂,
      ‖g ((t : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C / (1 + t ^ 2)) :
    DifferentiableOn ℂ (fun z ↦ g (z + (y₁ : ℂ) * Complex.I))
        (Set.univ ×ℂ Set.uIcc 0 (y₂ - y₁)) ∧
      ∀ t : ℝ, ∀ u ∈ Set.uIcc 0 (y₂ - y₁),
        ‖g ((t : ℂ) + (u : ℂ) * Complex.I + (y₁ : ℂ) * Complex.I)‖ ≤ C / (1 + t ^ 2) := by
  refine ⟨hg.comp (differentiable_id.add_const _).differentiableOn fun z hz ↦ ?_,
    fun t u hu ↦ ?_⟩
  · rw [Complex.mem_reProdIm] at hz ⊢
    refine ⟨trivial, ?_⟩
    simpa only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
      Complex.ofReal_im, Complex.I_re, mul_zero, add_zero] using
      mem_uIcc_add_left_of_mem_uIcc_sub hz.2
  · rw [show (t : ℂ) + (u : ℂ) * Complex.I + (y₁ : ℂ) * Complex.I =
        (t : ℂ) + ((u + y₁ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact hbound t (u + y₁) (mem_uIcc_add_left_of_mem_uIcc_sub hu)

/-- Horizontal line integrability on any height `y ∈ uIcc y₁ y₂` for a strip-holomorphic
function with `O((1 + t^2)⁻¹)` decay. -/
lemma integrable_shift_im_between {g : ℂ → ℂ} {y₁ y₂ C : ℝ}
    (hg : DifferentiableOn ℂ g (Set.univ ×ℂ Set.uIcc y₁ y₂))
    (hbound : ∀ t : ℝ, ∀ y ∈ Set.uIcc y₁ y₂,
      ‖g ((t : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C / (1 + t ^ 2))
    {y : ℝ} (hy : y ∈ Set.uIcc y₁ y₂) :
    Integrable fun t : ℝ ↦ g ((t : ℂ) + (y : ℂ) * Complex.I) := by
  obtain ⟨hh_diff, hh_bd⟩ := shift_im_strip_setup hg hbound
  have hy_sub : y - y₁ ∈ Set.uIcc 0 (y₂ - y₁) := by
    rw [Set.mem_uIcc] at hy ⊢
    rcases hy with ⟨h1, h2⟩ | ⟨h2, h1⟩
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  have hint := Complex.integrable_shift_im_of_differentiableOn hh_diff hh_bd hy_sub
  refine hint.congr (.of_forall fun t ↦ ?_)
  dsimp only; congr 1; push_cast; ring

/-- Horizontal contour-shift invariance between heights `y₁` and `y₂` for a strip-holomorphic
function with `O((1 + t^2)⁻¹)` decay. -/
lemma integral_shift_im_between {g : ℂ → ℂ} {y₁ y₂ C : ℝ}
    (hg : DifferentiableOn ℂ g (Set.univ ×ℂ Set.uIcc y₁ y₂))
    (hbound : ∀ t : ℝ, ∀ y ∈ Set.uIcc y₁ y₂,
      ‖g ((t : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C / (1 + t ^ 2)) :
    ∫ t : ℝ, g ((t : ℂ) + (y₁ : ℂ) * Complex.I) =
      ∫ t : ℝ, g ((t : ℂ) + (y₂ : ℂ) * Complex.I) := by
  obtain ⟨hh_diff, hh_bd⟩ := shift_im_strip_setup hg hbound
  have hsh := Complex.integral_shift_im_of_differentiableOn hh_diff hh_bd
  simpa [add_assoc, ← add_mul, ← Complex.ofReal_add] using hsh

/-! ### 2. Cauchy-kernel horizontal shift integrals -/

private lemma integral_inv_sq_add_sq {c : ℝ} (hc : c ≠ 0) :
    ∫ u : ℝ, c / (u ^ 2 + c ^ 2) = Real.pi * Real.sign c := by
  have heq : (fun u : ℝ ↦ c / (u ^ 2 + c ^ 2)) =
      fun u : ℝ ↦ c⁻¹ * (1 + (c⁻¹ * u) ^ 2)⁻¹ := funext fun u ↦ by
    field_simp [hc]; ring
  rw [heq, integral_const_mul, integral_univ_inv_one_add_mul_sq c⁻¹]
  have hmul : c⁻¹ * (Real.pi / |c⁻¹|) = Real.pi * (c⁻¹ * |c|) := by
    rw [abs_inv, div_inv_eq_mul]; ring
  rw [hmul]; congr 1
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · rw [abs_of_neg hneg, Real.sign_of_neg hneg]; field_simp [hc]
  · rw [abs_of_pos hpos, Real.sign_of_pos hpos]; field_simp [hc]

private lemma integrable_inv_sq_add_sq {c : ℝ} (hc : c ≠ 0) :
    Integrable fun u : ℝ ↦ c / (u ^ 2 + c ^ 2) := by
  have heq : (fun u : ℝ ↦ c / (u ^ 2 + c ^ 2)) =
      fun u : ℝ ↦ c⁻¹ * (1 + (c⁻¹ * u) ^ 2)⁻¹ := funext fun u ↦ by
    field_simp [hc]; ring
  rw [heq]
  exact (integrable_inv_one_add_mul_sq (inv_ne_zero hc)).const_mul c⁻¹

private lemma integral_sub_cauchy_shift {c₁ c₂ : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    ∫ u : ℝ, (((u : ℂ) + (c₁ : ℂ) * Complex.I)⁻¹ -
        ((u : ℂ) + (c₂ : ℂ) * Complex.I)⁻¹) =
      Complex.I * (Real.pi * (Real.sign c₂ - Real.sign c₁) : ℝ) := by
  let rePart : ℝ → ℝ := fun u ↦
    u * (c₂ ^ 2 - c₁ ^ 2) / ((u ^ 2 + c₁ ^ 2) * (u ^ 2 + c₂ ^ 2))
  let imPart : ℝ → ℝ := fun u ↦ c₂ / (u ^ 2 + c₂ ^ 2) - c₁ / (u ^ 2 + c₁ ^ 2)
  have hdecom : ∀ u : ℝ,
      ((u : ℂ) + (c₁ : ℂ) * Complex.I)⁻¹ - ((u : ℂ) + (c₂ : ℂ) * Complex.I)⁻¹ =
        (rePart u : ℂ) + Complex.I * (imPart u : ℂ) := fun u ↦ by
    have h1 : ((u : ℂ) + (c₁ : ℂ) * Complex.I)⁻¹ =
        ((u : ℂ) - (c₁ : ℂ) * Complex.I) / ((u ^ 2 + c₁ ^ 2 : ℝ) : ℂ) := by
      have hden1 : ((u : ℂ) + (c₁ : ℂ) * Complex.I) * ((u : ℂ) - (c₁ : ℂ) * Complex.I) =
          ((u ^ 2 + c₁ ^ 2 : ℝ) : ℂ) := by push_cast; linear_combination -c₁ ^ 2 * Complex.I_sq
      have hz1 : (u : ℂ) + (c₁ : ℂ) * Complex.I ≠ 0 := fun h ↦
        hc₁ (by simpa using congrArg Complex.im h)
      rw [inv_eq_one_div, div_eq_div_iff hz1 (Complex.ofReal_ne_zero.mpr (by positivity)), ← hden1]
      ring
    have h2 : ((u : ℂ) + (c₂ : ℂ) * Complex.I)⁻¹ =
        ((u : ℂ) - (c₂ : ℂ) * Complex.I) / ((u ^ 2 + c₂ ^ 2 : ℝ) : ℂ) := by
      have hden2 : ((u : ℂ) + (c₂ : ℂ) * Complex.I) * ((u : ℂ) - (c₂ : ℂ) * Complex.I) =
          ((u ^ 2 + c₂ ^ 2 : ℝ) : ℂ) := by push_cast; linear_combination -c₂ ^ 2 * Complex.I_sq
      have hz2 : (u : ℂ) + (c₂ : ℂ) * Complex.I ≠ 0 := fun h ↦
        hc₂ (by simpa using congrArg Complex.im h)
      rw [inv_eq_one_div, div_eq_div_iff hz2 (Complex.ofReal_ne_zero.mpr (by positivity)), ← hden2]
      ring
    have hpos1c : (u : ℂ) ^ 2 + (c₁ : ℂ) ^ 2 ≠ 0 := by
      exact_mod_cast (by positivity : (u ^ 2 + c₁ ^ 2 : ℝ) ≠ 0)
    have hpos2c : (u : ℂ) ^ 2 + (c₂ : ℂ) ^ 2 ≠ 0 := by
      exact_mod_cast (by positivity : (u ^ 2 + c₂ ^ 2 : ℝ) ≠ 0)
    rw [h1, h2]; dsimp only [rePart, imPart]; push_cast; field_simp [hpos1c, hpos2c]; ring
  have hre_int : Integrable rePart := by
    let m : ℝ := min 1 (c₁ ^ 2)
    have hm : 0 < m := lt_min one_pos (sq_pos_of_ne_zero hc₁)
    let K : ℝ := |c₂ ^ 2 - c₁ ^ 2| * (2 * |c₂|)⁻¹ * m⁻¹
    have hre_cont : Continuous rePart := by
      refine (continuous_id.mul continuous_const).div
        (((continuous_pow 2).add continuous_const).mul
          ((continuous_pow 2).add continuous_const)) fun u ↦
        mul_ne_zero (by positivity) (by positivity)
    refine (integrable_inv_one_add_sq.const_mul K).mono' hre_cont.aestronglyMeasurable
      (.of_forall fun u ↦ ?_)
    dsimp only [rePart]
    have hmul : 2 * |c₂| * |u| ≤ u ^ 2 + c₂ ^ 2 := by
      rw [← sq_abs u, ← sq_abs c₂]; linarith [two_mul_le_add_sq |u| |c₂|]
    have h1 : |u| / (u ^ 2 + c₂ ^ 2) ≤ (2 * |c₂|)⁻¹ := by
      rw [div_le_iff₀ (by positivity)]
      calc |u| = (2 * |c₂|)⁻¹ * (2 * |c₂| * |u|) := by field_simp [hc₂]
        _ ≤ (2 * |c₂|)⁻¹ * (u ^ 2 + c₂ ^ 2) := mul_le_mul_of_nonneg_left hmul (by positivity)
    have h2 : m * (1 + u ^ 2) ≤ u ^ 2 + c₁ ^ 2 := by
      rw [mul_add, mul_one, add_comm (u ^ 2)]
      exact add_le_add (min_le_right _ _) (mul_le_of_le_one_left (sq_nonneg u) (min_le_left _ _))
    have h3 : (u ^ 2 + c₁ ^ 2)⁻¹ ≤ m⁻¹ * (1 + u ^ 2)⁻¹ := by
      calc (u ^ 2 + c₁ ^ 2)⁻¹ ≤ (m * (1 + u ^ 2))⁻¹ := inv_anti₀ (by positivity) h2
        _ = m⁻¹ * (1 + u ^ 2)⁻¹ := by rw [mul_inv, mul_comm]
    rw [Real.norm_eq_abs, abs_div, abs_mul,
      abs_of_pos (by positivity : 0 < (u ^ 2 + c₁ ^ 2) * (u ^ 2 + c₂ ^ 2))]
    calc |u| * |c₂ ^ 2 - c₁ ^ 2| / ((u ^ 2 + c₁ ^ 2) * (u ^ 2 + c₂ ^ 2))
        = |c₂ ^ 2 - c₁ ^ 2| * (|u| / (u ^ 2 + c₂ ^ 2)) * (u ^ 2 + c₁ ^ 2)⁻¹ := by
          rw [div_eq_mul_inv, mul_inv]; ring
      _ ≤ |c₂ ^ 2 - c₁ ^ 2| * (2 * |c₂|)⁻¹ * (m⁻¹ * (1 + u ^ 2)⁻¹) := by gcongr
      _ = K * (1 + u ^ 2)⁻¹ := by dsimp only [K]; ring
  have him_int : Integrable imPart :=
    (integrable_inv_sq_add_sq hc₂).sub (integrable_inv_sq_add_sq hc₁)
  have hre_zero : ∫ u : ℝ, rePart u = 0 := by
    have hneg : ∫ u : ℝ, rePart u = -(∫ u : ℝ, rePart u) := by
      conv_lhs => rw [← integral_neg_eq_self]
      rw [← integral_neg]
      refine integral_congr_ae (.of_forall fun u ↦ ?_)
      dsimp only [rePart]; ring
    linarith
  have him_val : ∫ u : ℝ, imPart u = Real.pi * (Real.sign c₂ - Real.sign c₁) := by
    dsimp only [imPart]
    rw [integral_sub (integrable_inv_sq_add_sq hc₂) (integrable_inv_sq_add_sq hc₁),
      integral_inv_sq_add_sq hc₂, integral_inv_sq_add_sq hc₁, mul_sub]
  have heq_int : (∫ u : ℝ, (rePart u : ℂ) + Complex.I * (imPart u : ℂ)) =
      (∫ u : ℝ, (rePart u : ℂ)) + ∫ u : ℝ, Complex.I * (imPart u : ℂ) :=
    integral_add hre_int.ofReal (him_int.ofReal.const_mul Complex.I)
  simp_rw [hdecom]
  rw [heq_int, integral_complex_ofReal, hre_zero, Complex.ofReal_zero, zero_add,
    integral_const_mul, integral_complex_ofReal, him_val]

private lemma integrable_sub_cauchy_shift {c₁ c₂ : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    Integrable fun u : ℝ ↦
      ((u : ℂ) + (c₁ : ℂ) * Complex.I)⁻¹ - ((u : ℂ) + (c₂ : ℂ) * Complex.I)⁻¹ := by
  have heq : (fun u : ℝ ↦
      ((u : ℂ) + (c₁ : ℂ) * Complex.I)⁻¹ - ((u : ℂ) + (c₂ : ℂ) * Complex.I)⁻¹) =
      fun u : ℝ ↦ (c₂ - c₁ : ℂ) * Complex.I /
        (((u : ℂ) + (c₁ : ℂ) * Complex.I) * ((u : ℂ) + (c₂ : ℂ) * Complex.I)) := by
    ext u
    have hz1 : (u : ℂ) + (c₁ : ℂ) * Complex.I ≠ 0 := fun h ↦
      hc₁ (by simpa using congrArg Complex.im h)
    have hz2 : (u : ℂ) + (c₂ : ℂ) * Complex.I ≠ 0 := fun h ↦
      hc₂ (by simpa using congrArg Complex.im h)
    rw [inv_sub_inv hz1 hz2]
    congr 1; ring
  rw [heq]
  let m₁ : ℝ := min 1 (c₁ ^ 2)
  let m₂ : ℝ := min 1 (c₂ ^ 2)
  have hm₁ : 0 < m₁ := lt_min one_pos (sq_pos_of_ne_zero hc₁)
  have hm₂ : 0 < m₂ := lt_min one_pos (sq_pos_of_ne_zero hc₂)
  have hcont : Continuous fun u : ℝ ↦ (c₂ - c₁ : ℂ) * Complex.I /
      (((u : ℂ) + (c₁ : ℂ) * Complex.I) * ((u : ℂ) + (c₂ : ℂ) * Complex.I)) := by
    refine continuous_const.div
      ((Complex.continuous_ofReal.add continuous_const).mul
        (Complex.continuous_ofReal.add continuous_const)) fun u ↦ mul_ne_zero
      (fun h ↦ hc₁ (by simpa using congrArg Complex.im h))
      (fun h ↦ hc₂ (by simpa using congrArg Complex.im h))
  refine (integrable_inv_one_add_sq.const_mul (|c₂ - c₁| / Real.sqrt (m₁ * m₂))).mono'
    hcont.aestronglyMeasurable (.of_forall fun u ↦ ?_)
  have hn1 : ‖(u : ℂ) + (c₁ : ℂ) * Complex.I‖ = Real.sqrt (u ^ 2 + c₁ ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im, zero_add,
      Complex.mul_im]
    ring_nf
  have hn2 : ‖(u : ℂ) + (c₂ : ℂ) * Complex.I‖ = Real.sqrt (u ^ 2 + c₂ ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im, zero_add,
      Complex.mul_im]
    ring_nf
  have h1 : m₁ * (1 + u ^ 2) ≤ u ^ 2 + c₁ ^ 2 := by
    rw [mul_add, mul_one, add_comm (u ^ 2)]
    exact add_le_add (min_le_right _ _) (mul_le_of_le_one_left (sq_nonneg u) (min_le_left _ _))
  have h2 : m₂ * (1 + u ^ 2) ≤ u ^ 2 + c₂ ^ 2 := by
    rw [mul_add, mul_one, add_comm (u ^ 2)]
    exact add_le_add (min_le_right _ _) (mul_le_of_le_one_left (sq_nonneg u) (min_le_left _ _))
  have hden : Real.sqrt (m₁ * m₂) * (1 + u ^ 2) ≤
      ‖(u : ℂ) + (c₁ : ℂ) * Complex.I‖ * ‖(u : ℂ) + (c₂ : ℂ) * Complex.I‖ := by
    rw [hn1, hn2, ← Real.sqrt_mul (by positivity)]
    calc Real.sqrt (m₁ * m₂) * (1 + u ^ 2)
        = Real.sqrt (m₁ * m₂) * Real.sqrt ((1 + u ^ 2) ^ 2) := by
          rw [Real.sqrt_sq (by positivity)]
      _ = Real.sqrt (m₁ * m₂ * (1 + u ^ 2) ^ 2) := (Real.sqrt_mul (by positivity) _).symm
      _ = Real.sqrt ((m₁ * (1 + u ^ 2)) * (m₂ * (1 + u ^ 2))) := by ring_nf
      _ ≤ Real.sqrt ((u ^ 2 + c₁ ^ 2) * (u ^ 2 + c₂ ^ 2)) :=
          Real.sqrt_le_sqrt (mul_le_mul h1 h2 (by positivity) (by positivity))
  rw [norm_div, norm_mul, Complex.norm_I, mul_one, norm_mul]
  have hnum : ‖(c₂ : ℂ) - (c₁ : ℂ)‖ = |c₂ - c₁| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [hnum]
  refine (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hden).trans_eq ?_
  rw [div_eq_mul_inv, mul_inv]; ring

/-! ### 3. Simple-pole residue evaluation (Eq. (4.13)) and counterexample -/

/-- **Simple-pole residue evaluation of `∫_{ℝ + P₂} f(P) sin(ν P) dP`** (Eq. (4.13),
amended sign): if `f` is even (`f (-z) = f z`), `P₂.im ≠ 0`, `f` is holomorphic on
`{z | |z.im| < |P₂.im| + 1}` off a finite real pole set `S : Finset ℝ` where `f` is meromorphic
with at worst simple poles, and `‖f (t + y i)‖ ≤ C / (1 + t^2)` for `|t| ≥ R₀` and
`|y| ≤ |P₂.im|`, then for every `ν : ℝ`,
`∫ P : ℝ, f (P + P₂) * sin (ν * (P + P₂)) =
  -π i sign(Im P₂) ∑ a ∈ S, residue f a * sin (ν * a)`. -/
theorem integral_even_add_sin_eq_residue {f : ℂ → ℂ} (heven : ∀ z : ℂ, f (-z) = f z)
    {P₂ : ℂ} (hP₂ : P₂.im ≠ 0) (ν : ℝ) (S : Finset ℝ)
    (hf_diff : DifferentiableOn ℂ f ({z : ℂ | |z.im| < |P₂.im| + 1} \ ((↑) '' (S : Set ℝ))))
    (hf_mero : ∀ a ∈ S, MeromorphicAt f (a : ℂ))
    (hf_order : ∀ a ∈ S, ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f (a : ℂ))
    {R₀ C : ℝ}
    (hbound : ∀ t : ℝ, R₀ ≤ |t| → ∀ y ∈ Set.Icc (-|P₂.im|) |P₂.im|,
      ‖f ((t : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C / (1 + t ^ 2)) :
    ∫ P : ℝ, f ((P : ℂ) + P₂) * Complex.sin ((ν : ℂ) * ((P : ℂ) + P₂)) =
      -(Real.pi : ℂ) * Complex.I * (Real.sign P₂.im : ℂ) *
        ∑ a ∈ S, TauCeti.Contour.residue f (a : ℂ) * Complex.sin ((ν : ℂ) * (a : ℂ)) := by
  let B : ℝ := |P₂.im|
  let M : ℝ := B + 1
  have hB : 0 < B := abs_pos.mpr hP₂
  let U : Set ℂ := {z : ℂ | |z.im| < M}
  let Sℂ : Finset ℂ := S.image Complex.ofReal
  let F : ℂ → ℂ := fun z ↦ f z * Complex.sin ((ν : ℂ) * z)
  have hSℂ_eq : (Sℂ : Set ℂ) = (↑) '' (S : Set ℝ) := Finset.coe_image
  have hF_diff : DifferentiableOn ℂ F (U \ (Sℂ : Set ℂ)) := by
    rw [hSℂ_eq]
    exact hf_diff.mul ((Complex.differentiable_sin.comp
      (differentiable_const _ |>.mul differentiable_id)).differentiableOn)
  have hF_mero : ∀ a ∈ Sℂ, MeromorphicAt F a := by
    intro a ha
    rw [Finset.mem_image] at ha
    rcases ha with ⟨r, hr, rfl⟩
    exact (hf_mero r hr).mul (AnalyticAt.meromorphicAt (by fun_prop))
  have hF_res : ∀ r ∈ S,
      TauCeti.Contour.residue F (r : ℂ) =
        TauCeti.Contour.residue f (r : ℂ) * Complex.sin ((ν : ℂ) * (r : ℂ)) := by
    intro r hr
    have htend : Tendsto (fun z ↦ (z - (r : ℂ)) * F z) (𝓝[≠] (r : ℂ))
        (𝓝 (TauCeti.Contour.residue f (r : ℂ) * Complex.sin ((ν : ℂ) * (r : ℂ)))) := by
      have hf_lim := TauCeti.Contour.tendsto_sub_mul_nhds_residue (hf_mero r hr) (hf_order r hr)
      have hs_lim : Tendsto (fun z : ℂ ↦ Complex.sin ((ν : ℂ) * z)) (𝓝[≠] (r : ℂ))
          (𝓝 (Complex.sin ((ν : ℂ) * (r : ℂ)))) :=
        ((Complex.continuous_sin.comp
          (continuous_const.mul continuous_id)).continuousAt).tendsto.mono_left nhdsWithin_le_nhds
      simpa only [F, ← mul_assoc] using hf_lim.mul hs_lim
    exact TauCeti.Contour.residue_eq_of_tendsto_sub_mul
      (hF_mero (r : ℂ) (Finset.mem_image_of_mem _ hr)) htend
  have hF_order : ∀ a ∈ Sℂ, ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt F a := by
    intro a ha
    rw [Finset.mem_image] at ha
    rcases ha with ⟨r, hr, rfl⟩
    have hf_lim := TauCeti.Contour.tendsto_sub_mul_nhds_residue (hf_mero r hr) (hf_order r hr)
    have hs_lim : Tendsto (fun z : ℂ ↦ Complex.sin ((ν : ℂ) * z)) (𝓝[≠] (r : ℂ))
        (𝓝 (Complex.sin ((ν : ℂ) * (r : ℂ)))) :=
      ((Complex.continuous_sin.comp
        (continuous_const.mul continuous_id)).continuousAt).tendsto.mono_left nhdsWithin_le_nhds
    exact TauCeti.Contour.neg_one_le_meromorphicOrderAt_of_tendsto_sub_mul
      (by simpa only [F, ← mul_assoc] using hf_lim.mul hs_lim)
  obtain ⟨g, hg_diff, hg_eq⟩ :=
    TauCeti.Contour.exists_simplePoleDecomposition hF_diff hF_mero hF_order
  let G : ℂ → ℂ := fun z ↦
    g z + ∑ a ∈ Sℂ, TauCeti.Contour.residue F a / (z - (a + 2 * (M : ℂ) * Complex.I))
  let L : ℂ → ℂ → ℂ := fun a z ↦
    (z - a)⁻¹ - (z - (a + 2 * (M : ℂ) * Complex.I))⁻¹
  have hG_diff : DifferentiableOn ℂ G U := by
    refine hg_diff.add (DifferentiableOn.fun_sum fun a ha ↦ ?_)
    rcases Finset.mem_image.mp ha with ⟨r, _, rfl⟩
    refine (differentiableOn_const _).div (differentiable_id.sub_const _).differentiableOn ?_
    intro z hz hzero
    have him : z.im - 2 * M = 0 := by
      simpa using congrArg Complex.im hzero
    have hzM : |z.im| < M := hz
    linarith [abs_lt.mp hzM]
  have hF_decomp : ∀ z ∈ U \ (Sℂ : Set ℂ),
      F z = G z + ∑ a ∈ Sℂ, TauCeti.Contour.residue F a * L a z := by
    intro z hz
    rw [hg_eq z hz]
    dsimp only [G, L]
    simp_rw [mul_sub, div_eq_mul_inv, Finset.sum_sub_distrib]
    ring
  let R_S : ℝ := ∑ r ∈ S, |r|
  have hR_S : 0 ≤ R_S := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let R₁ : ℝ := max R₀ 1 + 2 * R_S + 2 * M + 1
  have hM0 : 0 < M := by linarith
  have hR₁_ge1 : 1 ≤ R₁ := by
    have : 0 ≤ max R₀ 1 := le_trans zero_le_one (le_max_right _ _)
    dsimp only [R₁]; linarith
  have hR₁_geR₀ : R₀ ≤ R₁ := by
    have : R₀ ≤ max R₀ 1 := le_max_left _ _; dsimp only [R₁]; linarith
  have hS_le : ∀ r ∈ S, |r| ≤ R_S := fun r hr ↦
    Finset.single_le_sum (fun x _ ↦ abs_nonneg x) hr
  let K : Set ℂ := Set.Icc (-R₁) R₁ ×ℂ Set.Icc (-B) B
  have hK_cpt : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hK_sub : K ⊆ U := fun z hz ↦ by
    rw [Complex.mem_reProdIm] at hz
    have : |z.im| ≤ B := abs_le.mpr hz.2; change |z.im| < M; linarith
  obtain ⟨CK, hCK⟩ := hK_cpt.exists_bound_of_continuousOn (hG_diff.continuousOn.mono hK_sub)
  have hCK0 : 0 ≤ CK := by
    have h0K : (0 : ℂ) ∈ K := by
      rw [Complex.mem_reProdIm]; simp [(by linarith [hR₁_ge1] : (0 : ℝ) ≤ R₁), hB.le]
    exact (norm_nonneg _).trans (hCK 0 h0K)
  let C_F : ℝ := max C 0 * Real.exp (|ν| * B)
  let C_res : ℝ := ∑ a ∈ Sℂ, ‖TauCeti.Contour.residue F a‖ * (16 * M)
  let C_G : ℝ := max (CK * (1 + R₁ ^ 2)) (C_F + C_res)
  have hG_bd : ∀ t : ℝ, ∀ y ∈ Set.uIcc (-B) B,
      ‖G ((t : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C_G / (1 + t ^ 2) := by
    intro t y hy
    rw [Set.uIcc_of_le (by linarith)] at hy
    by_cases ht : |t| ≤ R₁
    · have hzK : (t : ℂ) + (y : ℂ) * Complex.I ∈ K := by
        rw [Complex.mem_reProdIm]
        have ht' := abs_le.mp ht
        refine ⟨by simpa using ht', by simpa using hy⟩
      have h1 := hCK _ hzK
      have hden : 1 + t ^ 2 ≤ 1 + R₁ ^ 2 := by
        have ht2 : t ^ 2 ≤ R₁ ^ 2 := by
          rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg t) ht 2
        linarith
      calc ‖G ((t : ℂ) + (y : ℂ) * Complex.I)‖ ≤ CK := h1
        _ ≤ CK * (1 + R₁ ^ 2) / (1 + t ^ 2) := by
          rw [le_div_iff₀ (by positivity)]
          exact mul_le_mul_of_nonneg_left hden hCK0
        _ ≤ C_G / (1 + t ^ 2) := by
          gcongr; exact le_max_left _ _
    · push Not at ht
      have ht_R₀ : R₀ ≤ |t| := hR₁_geR₀.trans ht.le
      have ht_1 : 1 ≤ |t| := hR₁_ge1.trans ht.le
      let z : ℂ := (t : ℂ) + (y : ℂ) * Complex.I
      have hzU : z ∈ U := by
        change |z.im| < M
        have hzim : z.im = y := by simp [z]
        rw [hzim]
        exact (abs_le.mpr hy).trans_lt (by linarith)
      have hzS : z ∉ (Sℂ : Set ℂ) := by
        intro hmem
        rw [Finset.mem_coe, Finset.mem_image] at hmem
        rcases hmem with ⟨r, hr, hreq⟩
        have htre : t = r := by simpa [z] using (congrArg Complex.re hreq).symm
        have habs_r := hS_le r hr
        have : |t| < R₁ := by
          rw [htre]; dsimp only [R₁]
          have : 0 ≤ max R₀ 1 := le_trans zero_le_one (le_max_right _ _)
          have : 0 < M := by linarith
          linarith
        linarith
      have hF_eq := hF_decomp z ⟨hzU, hzS⟩
      have hG_eq : G z = F z - ∑ a ∈ Sℂ, TauCeti.Contour.residue F a * L a z := by
        linear_combination -hF_eq
      have hF_bd : ‖F z‖ ≤ C_F / (1 + t ^ 2) := by
        have hf_bd := (hbound t ht_R₀ y hy).trans
          (div_le_div_of_nonneg_right (le_max_left C 0) (by positivity))
        have hsin_bd : ‖Complex.sin ((ν : ℂ) * z)‖ ≤ Real.exp (|ν| * B) := by
          refine (norm_complex_sin_le _).trans (Real.exp_le_exp.mpr ?_)
          have him : ((ν : ℂ) * z).im = ν * y := by simp [z]
          rw [him, abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_le.mpr hy) (abs_nonneg _)
        rw [show F z = f z * Complex.sin ((ν : ℂ) * z) from rfl, norm_mul,
          show C_F / (1 + t ^ 2) = (max C 0 / (1 + t ^ 2)) * Real.exp (|ν| * B) by
            dsimp only [C_F]; ring]
        exact mul_le_mul hf_bd hsin_bd (norm_nonneg _) (by positivity)
      have hL_bd : ∀ a ∈ Sℂ, ‖L a z‖ ≤ (16 * M) / (1 + t ^ 2) := fun a ha ↦ by
        rcases Finset.mem_image.mp ha with ⟨r, hr, rfl⟩
        have ha_le := hS_le r hr
        have hre_ge : |t| / 2 ≤ |t - r| := by
          have hr_half : |r| ≤ |t| / 2 := by
            have : (0 : ℝ) ≤ max R₀ 1 := le_trans zero_le_one (le_max_right _ _)
            have : 0 < M := by linarith
            dsimp only [R₁] at ht
            linarith
          linarith [abs_sub_abs_le_abs_sub t r]
        have hn1 : |t| / 2 ≤ ‖z - (r : ℂ)‖ := by
          have h1 : |t - r| ≤ ‖z - (r : ℂ)‖ := by
            simpa [z] using Complex.abs_re_le_norm (z - (r : ℂ))
          exact hre_ge.trans h1
        have hn2 : |t| / 2 ≤ ‖z - ((r : ℂ) + 2 * (M : ℂ) * Complex.I)‖ := by
          have h1 : |t - r| ≤ ‖z - ((r : ℂ) + 2 * (M : ℂ) * Complex.I)‖ := by
            simpa [z] using Complex.abs_re_le_norm (z - ((r : ℂ) + 2 * (M : ℂ) * Complex.I))
          exact hre_ge.trans h1
        have hz1 : z - (r : ℂ) ≠ 0 := fun h0 ↦ by
          have h0' : ‖z - (r : ℂ)‖ = 0 := by rw [h0, norm_zero]
          linarith
        have hz2 : z - ((r : ℂ) + 2 * (M : ℂ) * Complex.I) ≠ 0 := fun h0 ↦ by
          have h0' : ‖z - ((r : ℂ) + 2 * (M : ℂ) * Complex.I)‖ = 0 := by rw [h0, norm_zero]
          linarith
        have hL_eq : L (r : ℂ) z = -(2 * (M : ℂ) * Complex.I) /
            ((z - (r : ℂ)) * (z - ((r : ℂ) + 2 * (M : ℂ) * Complex.I))) := by
          dsimp only [L]; field_simp [hz1, hz2]; ring
        have hden : (1 + t ^ 2) / 8 ≤
            ‖(z - (r : ℂ)) * (z - ((r : ℂ) + 2 * (M : ℂ) * Complex.I))‖ := by
          rw [norm_mul]
          have hsq_t : (1 + t ^ 2) / 8 ≤ t ^ 2 / 4 := by
            have : 1 ≤ t ^ 2 := by rw [← sq_abs t]; exact one_le_pow₀ ht_1
            linarith
          have htsq : t ^ 2 / 4 ≤ ‖z - (r : ℂ)‖ *
              ‖z - ((r : ℂ) + 2 * (M : ℂ) * Complex.I)‖ := by
            have hpow : t ^ 2 / 4 = (|t| / 2) ^ 2 := by rw [div_pow, sq_abs]; norm_num
            rw [hpow, sq]
            exact mul_le_mul hn1 hn2 (by positivity) (by positivity)
          exact hsq_t.trans htsq
        rw [hL_eq, norm_div, norm_neg, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I,
          mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ M)]
        refine (div_le_div_of_nonneg_left (by linarith) (by positivity) hden).trans_eq ?_
        field_simp; ring
      have hS_bd : ‖∑ a ∈ Sℂ, TauCeti.Contour.residue F a * L a z‖ ≤ C_res / (1 + t ^ 2) := by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ a ∈ Sℂ, ‖TauCeti.Contour.residue F a * L a z‖
            ≤ ∑ a ∈ Sℂ, ‖TauCeti.Contour.residue F a‖ * ((16 * M) / (1 + t ^ 2)) := by
              refine Finset.sum_le_sum fun a ha ↦ ?_
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_left (hL_bd a ha) (norm_nonneg _)
          _ = C_res / (1 + t ^ 2) := by
              dsimp only [C_res]; rw [Finset.sum_div]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hG_eq]
      calc ‖F z - ∑ a ∈ Sℂ, TauCeti.Contour.residue F a * L a z‖
          ≤ ‖F z‖ + ‖∑ a ∈ Sℂ, TauCeti.Contour.residue F a * L a z‖ := norm_sub_le _ _
        _ ≤ C_F / (1 + t ^ 2) + C_res / (1 + t ^ 2) := add_le_add hF_bd hS_bd
        _ = (C_F + C_res) / (1 + t ^ 2) := by ring
        _ ≤ C_G / (1 + t ^ 2) := by gcongr; exact le_max_right _ _
  have hG_strip : Set.univ ×ℂ Set.uIcc (-B) B ⊆ U := fun z hz ↦ by
    rw [Complex.mem_reProdIm, Set.uIcc_of_le (by linarith)] at hz
    change |z.im| < M; exact (abs_le.mpr hz.2).trans_lt (by linarith)
  have hG_shift := integral_shift_im_between (hG_diff.mono hG_strip) hG_bd
  have hint_G_pos : Integrable fun t : ℝ ↦ G ((t : ℂ) + (B : ℂ) * Complex.I) :=
    integrable_shift_im_between (hG_diff.mono hG_strip) hG_bd Set.right_mem_uIcc
  have hint_G_neg : Integrable fun t : ℝ ↦ G ((t : ℂ) + ((-B : ℝ) : ℂ) * Complex.I) :=
    integrable_shift_im_between (hG_diff.mono hG_strip) hG_bd Set.left_mem_uIcc
  have hL_int : ∀ (y : ℝ), y = B ∨ y = -B → ∀ a ∈ Sℂ,
      Integrable fun t : ℝ ↦ TauCeti.Contour.residue F a * L a ((t : ℂ) + (y : ℂ) * Complex.I) := by
    intro y hy a ha
    rcases Finset.mem_image.mp ha with ⟨r, _, rfl⟩
    have hc₁ : y ≠ 0 := by rcases hy with rfl | rfl <;> linarith
    have hc₂ : y - 2 * M ≠ 0 := by rcases hy with rfl | rfl <;> dsimp only [M] <;> linarith
    have hcomp := (integrable_sub_cauchy_shift hc₁ hc₂).comp_sub_right r
    refine (hcomp.congr (.of_forall fun t ↦ ?_)).const_mul _
    dsimp only [Function.comp_apply, L]
    congr 2 <;> push_cast <;> ring
  have hL_val : ∀ (y : ℝ), (y = B ∨ y = -B) → ∀ a ∈ Sℂ,
      ∫ t : ℝ, L a ((t : ℂ) + (y : ℂ) * Complex.I) =
        if y = B then -2 * (Real.pi : ℂ) * Complex.I else 0 := by
    intro y hy a ha
    rcases Finset.mem_image.mp ha with ⟨r, _, rfl⟩
    have hc₁ : y ≠ 0 := by rcases hy with rfl | rfl <;> linarith
    have hc₂ : y - 2 * M ≠ 0 := by rcases hy with rfl | rfl <;> dsimp only [M] <;> linarith
    have htr : (∫ t : ℝ, L (r : ℂ) ((t : ℂ) + (y : ℂ) * Complex.I)) =
        ∫ u : ℝ, (((u : ℂ) + (y : ℂ) * Complex.I)⁻¹ -
          ((u : ℂ) + ((y - 2 * M : ℝ) : ℂ) * Complex.I)⁻¹) := by
      rw [← integral_add_right_eq_self (fun t : ℝ ↦ L (r : ℂ) ((t : ℂ) + (y : ℂ) * Complex.I)) r]
      refine integral_congr_ae (.of_forall fun u ↦ ?_)
      dsimp only [L]; congr 2 <;> push_cast <;> ring
    rw [htr, integral_sub_cauchy_shift hc₁ hc₂]
    rcases hy with rfl | rfl
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Real.sign_of_pos hB,
        Real.sign_of_neg (by dsimp only [M]; linarith)]
      push_cast; ring
    · have hne : -B ≠ B := by linarith
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, Real.sign_of_neg (by linarith),
        Real.sign_of_neg (by linarith)]
      simp
  have hF_at : ∀ y : ℝ, y = B ∨ y = -B →
      ∀ t : ℝ, F ((t : ℂ) + (y : ℂ) * Complex.I) =
        G ((t : ℂ) + (y : ℂ) * Complex.I) +
          ∑ a ∈ Sℂ, TauCeti.Contour.residue F a * L a ((t : ℂ) + (y : ℂ) * Complex.I) := by
    intro y hy t
    refine hF_decomp _ ⟨?_, ?_⟩
    · change |((t : ℂ) + (y : ℂ) * Complex.I).im| < M
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
      rcases hy with rfl | rfl <;> [rw [abs_of_pos hB]; rw [abs_neg, abs_of_pos hB]] <;> linarith
    · intro hmem
      rw [Finset.mem_coe, Finset.mem_image] at hmem
      rcases hmem with ⟨r, _, hr_eq⟩
      have him := congrArg Complex.im hr_eq
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add] at him
      rcases hy with rfl | rfl <;> linarith
  have hJ_pos : ∫ t : ℝ, F ((t : ℂ) + (B : ℂ) * Complex.I) =
      (∫ t : ℝ, G ((t : ℂ) + (B : ℂ) * Complex.I)) +
        (-2 * (Real.pi : ℂ) * Complex.I) * ∑ a ∈ Sℂ, TauCeti.Contour.residue F a := by
    simp_rw [hF_at B (Or.inl rfl)]
    rw [integral_add hint_G_pos (integrable_finsetSum _ fun a ha ↦ hL_int B (Or.inl rfl) a ha),
      integral_finsetSum _ fun a ha ↦ hL_int B (Or.inl rfl) a ha]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [integral_const_mul, hL_val B (Or.inl rfl) a ha, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    ring
  have hJ_neg : ∫ t : ℝ, F ((t : ℂ) + ((-B : ℝ) : ℂ) * Complex.I) =
      ∫ t : ℝ, G ((t : ℂ) + ((-B : ℝ) : ℂ) * Complex.I) := by
    simp_rw [hF_at (-B) (Or.inr rfl)]
    rw [integral_add hint_G_neg (integrable_finsetSum _ fun a ha ↦ hL_int (-B) (Or.inr rfl) a ha),
      integral_finsetSum _ fun a ha ↦ hL_int (-B) (Or.inr rfl) a ha]
    have h0 : ∑ a ∈ Sℂ, ∫ t : ℝ,
        TauCeti.Contour.residue F a * L a ((t : ℂ) + ((-B : ℝ) : ℂ) * Complex.I) = 0 := by
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      rw [integral_const_mul, hL_val (-B) (Or.inr rfl) a ha,
        ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith), mul_zero]
    rw [h0, add_zero]
  have hF_odd : ∀ z : ℂ, F (-z) = -F z := fun z ↦ by
    dsimp only [F]; rw [heven, mul_neg, Complex.sin_neg, mul_neg]
  have hJ_symm : ∫ t : ℝ, F ((t : ℂ) + ((-B : ℝ) : ℂ) * Complex.I) =
      -(∫ t : ℝ, F ((t : ℂ) + (B : ℂ) * Complex.I)) := by
    rw [← integral_neg_eq_self (fun t : ℝ ↦ F ((t : ℂ) + ((-B : ℝ) : ℂ) * Complex.I)),
      ← integral_neg]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only
    rw [show ((-t : ℝ) : ℂ) + ((-B : ℝ) : ℂ) * Complex.I =
        -((t : ℂ) + (B : ℂ) * Complex.I) by push_cast; ring, hF_odd]
  have hJ_val : ∫ t : ℝ, F ((t : ℂ) + (B : ℂ) * Complex.I) =
      -(Real.pi : ℂ) * Complex.I * ∑ a ∈ Sℂ, TauCeti.Contour.residue F a := by
    have h2 : (2 : ℂ) * ∫ t : ℝ, F ((t : ℂ) + (B : ℂ) * Complex.I) =
        -2 * (Real.pi : ℂ) * Complex.I * ∑ a ∈ Sℂ, TauCeti.Contour.residue F a := by
      calc (2 : ℂ) * ∫ t : ℝ, F ((t : ℂ) + (B : ℂ) * Complex.I)
          = (∫ t : ℝ, F ((t : ℂ) + (B : ℂ) * Complex.I)) -
              (∫ t : ℝ, F ((t : ℂ) + ((-B : ℝ) : ℂ) * Complex.I)) := by rw [hJ_symm]; ring
        _ = (∫ t : ℝ, G ((t : ℂ) + (B : ℂ) * Complex.I)) +
              (-2 * (Real.pi : ℂ) * Complex.I) * ∑ a ∈ Sℂ, TauCeti.Contour.residue F a -
              (∫ t : ℝ, G ((t : ℂ) + ((-B : ℝ) : ℂ) * Complex.I)) := by rw [hJ_pos, hJ_neg]
        _ = _ := by rw [hG_shift]; ring
    exact mul_left_cancel₀ two_ne_zero (by linear_combination h2)
  have hS_sum : ∑ a ∈ Sℂ, TauCeti.Contour.residue F a =
      ∑ a ∈ S, TauCeti.Contour.residue f (a : ℂ) * Complex.sin ((ν : ℂ) * (a : ℂ)) := by
    dsimp only [Sℂ]
    rw [Finset.sum_image (fun x _ y _ h ↦ Complex.ofReal_injective h)]
    exact Finset.sum_congr rfl fun a ha ↦ hF_res a ha
  have hre_shift : ∫ P : ℝ, F ((P : ℂ) + P₂) =
      ∫ t : ℝ, F ((t : ℂ) + (P₂.im : ℂ) * Complex.I) := by
    rw [← integral_add_right_eq_self (fun t : ℝ ↦ F ((t : ℂ) + (P₂.im : ℂ) * Complex.I)) P₂.re]
    refine integral_congr_ae (.of_forall fun P ↦ ?_)
    dsimp only; congr 1
    exact show (P : ℂ) + P₂ = ((P + P₂.re : ℝ) : ℂ) + (P₂.im : ℂ) * Complex.I by
      nth_rw 1 [← Complex.re_add_im P₂]; push_cast; ring
  change ∫ P : ℝ, F ((P : ℂ) + P₂) = _
  rw [hre_shift, ← hS_sum]
  rcases lt_or_gt_of_ne hP₂ with hneg | hpos
  · have hB_eq : (-B : ℝ) = P₂.im := by dsimp only [B]; rw [abs_of_neg hneg]; ring
    rw [Real.sign_of_neg hneg, ← hB_eq, hJ_symm, hJ_val]; push_cast; ring
  · have hB_eq : B = P₂.im := abs_of_pos hpos
    rw [Real.sign_of_pos hpos, ← hB_eq, hJ_val]; push_cast; ring

/-- Concrete counterexample distinguishing the printed sign in Eq. (4.13)
(`arXiv:1909.10784v4`): for `f(z) = 2 exp(-z^2) / (z^2 - 1)`, `P₂ = i`, `ν = 1`, and
`S = {1, -1}`, every hypothesis of the residue formula holds (in particular `f` is even and
real-valued on `ℝ \ {±1}`), and the integral equals `-π i sign(Im P₂) ∑ Res`, which differs from
the printed `+π i sign(Im P₂) ∑ Res`. -/
theorem erratum_line646_counterexample :
    let f : ℂ → ℂ := fun z ↦ 2 * Complex.exp (-(z ^ 2)) / (z ^ 2 - 1)
    let S : Finset ℝ := {1, -1}
    (∀ z : ℂ, f (-z) = f z) ∧
    (∀ x : ℝ, (f (x : ℂ)).im = 0) ∧
    (Complex.I.im ≠ 0) ∧
    (DifferentiableOn ℂ f ({z : ℂ | |z.im| < |Complex.I.im| + 1} \ ((↑) '' (S : Set ℝ)))) ∧
    (∀ a ∈ S, MeromorphicAt f (a : ℂ) ∧
      ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f (a : ℂ)) ∧
    (∫ P : ℝ, f ((P : ℂ) + Complex.I) * Complex.sin ((1 : ℂ) * ((P : ℂ) + Complex.I)) =
      -(Real.pi : ℂ) * Complex.I * (Real.sign Complex.I.im : ℂ) *
        ∑ a ∈ S, TauCeti.Contour.residue f (a : ℂ) * Complex.sin ((1 : ℂ) * (a : ℂ))) ∧
    (∫ P : ℝ, f ((P : ℂ) + Complex.I) * Complex.sin ((1 : ℂ) * ((P : ℂ) + Complex.I)) ≠
      (Real.pi : ℂ) * Complex.I * (Real.sign Complex.I.im : ℂ) *
        ∑ a ∈ S, TauCeti.Contour.residue f (a : ℂ) * Complex.sin ((1 : ℂ) * (a : ℂ))) := by
  intro f S
  have heven : ∀ z : ℂ, f (-z) = f z := fun z ↦ by dsimp only [f]; rw [neg_sq]
  have him0 : ∀ x : ℝ, (f (x : ℂ)).im = 0 := fun x ↦ by
    dsimp only [f]
    rw [show 2 * Complex.exp (-((x : ℂ) ^ 2)) / ((x : ℂ) ^ 2 - 1) =
        ((2 * Real.exp (-(x ^ 2)) / (x ^ 2 - 1) : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_im]
  have hP₂ : Complex.I.im ≠ 0 := by simp
  have hdiff_off : ∀ z : ℂ, z ∉ ((↑) '' (S : Set ℝ)) → DifferentiableAt ℂ f z := fun z hz ↦ by
    have hz1 : z ≠ 1 := fun h1 ↦ hz ⟨1, by simp [S], by simpa using h1.symm⟩
    have hzm1 : z ≠ -1 := fun hm1 ↦ hz ⟨-1, by simp [S], by simpa using hm1.symm⟩
    have hden : z ^ 2 - 1 ≠ 0 := by
      rw [show z ^ 2 - 1 = (z - 1) * (z + 1) by ring]
      exact mul_ne_zero (sub_ne_zero.mpr hz1) (fun h ↦ hzm1 (by linear_combination h))
    dsimp only [f]
    exact ((differentiableAt_id.pow 2).neg.cexp.const_mul 2).div
      ((differentiableAt_id.pow 2).sub_const 1) hden
  have hdiff : DifferentiableOn ℂ f
      ({z : ℂ | |z.im| < |Complex.I.im| + 1} \ ((↑) '' (S : Set ℝ))) :=
    fun z hz ↦ (hdiff_off z hz.2).differentiableWithinAt
  have hlim (c : ℝ) (hc : c ∈ S) :
      Tendsto (fun z : ℂ ↦ (z - (c : ℂ)) * f z) (𝓝[≠] (c : ℂ))
        (𝓝 ((c : ℂ) * Complex.exp (-1))) := by
    have hc_pm : c = 1 ∨ c = -1 := by simpa [S] using hc
    have hcsq : (c : ℂ) ^ 2 = 1 := by rcases hc_pm with rfl | rfl <;> norm_num
    have hc2_ne : (c : ℂ) + (c : ℂ) ≠ 0 := by rcases hc_pm with rfl | rfl <;> norm_num
    have hne_neg : (c : ℂ) ≠ -(c : ℂ) := by rcases hc_pm with rfl | rfl <;> norm_num
    have hcont : ContinuousAt (fun z : ℂ ↦ 2 * Complex.exp (-(z ^ 2)) / (z + (c : ℂ))) (c : ℂ) :=
      ContinuousAt.div ((continuous_const.mul ((continuous_pow 2).neg.cexp)).continuousAt)
        (continuous_id.add continuous_const).continuousAt hc2_ne
    refine hcont.tendsto.mono_left nhdsWithin_le_nhds |>.congr' ?_ |>.trans_eq ?_
    · filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hne_neg),
        self_mem_nhdsWithin] with z hz1 hz2
      have hne_add : z + (c : ℂ) ≠ 0 := fun h ↦ hz1 (by linear_combination h)
      have hne_sub : z - (c : ℂ) ≠ 0 := sub_ne_zero.mpr hz2
      dsimp only [f]
      rw [show z ^ 2 - 1 = (z - (c : ℂ)) * (z + (c : ℂ)) by rw [← hcsq]; ring]
      field_simp [hne_add, hne_sub]
    · rcases hc_pm with rfl | rfl <;> simp <;> ring
  have hmero : ∀ a ∈ S, MeromorphicAt f (a : ℂ) ∧
      ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f (a : ℂ) := fun a ha ↦ by
    have ha_pm : a = 1 ∨ a = -1 := by simpa [S] using ha
    have hne_neg : (a : ℂ) ≠ -(a : ℂ) := by rcases ha_pm with rfl | rfl <;> norm_num
    have hma : MeromorphicAt f (a : ℂ) := TauCeti.Contour.meromorphicAt_of_tendsto_sub_mul
      (by
        filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hne_neg),
          self_mem_nhdsWithin] with z hz1 hz2
        refine hdiff_off z ?_
        rintro ⟨r, hr, rfl⟩
        have hr_pm : r = 1 ∨ r = -1 := by simpa [S] using hr
        rcases ha_pm with rfl | rfl <;> rcases hr_pm with rfl | rfl <;> simp at hz1 hz2)
      (hlim a ha)
    exact ⟨hma, TauCeti.Contour.neg_one_le_meromorphicOrderAt_of_tendsto_sub_mul (hlim a ha)⟩
  have hbd : ∀ t : ℝ, (2 : ℝ) ≤ |t| → ∀ y ∈ Set.Icc (-|Complex.I.im|) |Complex.I.im|,
      ‖f ((t : ℂ) + (y : ℂ) * Complex.I)‖ ≤ (2 * Real.exp 1) / (1 + t ^ 2) := by
    intro t ht y hy
    simp only [Complex.I_im, abs_one, Set.mem_Icc] at hy
    let z : ℂ := (t : ℂ) + (y : ℂ) * Complex.I
    have hre : (-(z ^ 2)).re = y ^ 2 - t ^ 2 := by
      simp only [z, sq, Complex.neg_re, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
        Complex.add_im, zero_add, Complex.mul_im]
      ring
    have hexp_le : ‖Complex.exp (-(z ^ 2))‖ ≤ Real.exp 1 / (1 + t ^ 2) := by
      rw [Complex.norm_exp, hre, show y ^ 2 - t ^ 2 = y ^ 2 + -(t ^ 2) by ring, Real.exp_add]
      have hy2 : Real.exp (y ^ 2) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by nlinarith [hy.1, hy.2])
      have ht2 : Real.exp (-(t ^ 2)) ≤ (1 + t ^ 2)⁻¹ := by
        rw [Real.exp_neg]
        exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (t ^ 2)])
      calc Real.exp (y ^ 2) * Real.exp (-(t ^ 2))
          ≤ Real.exp 1 * (1 + t ^ 2)⁻¹ := mul_le_mul hy2 ht2 (Real.exp_nonneg _) (Real.exp_pos 1).le
        _ = Real.exp 1 / (1 + t ^ 2) := (div_eq_mul_inv _ _).symm
    have hden : (1 : ℝ) ≤ ‖z ^ 2 - 1‖ := by
      have hz1 : 1 ≤ ‖z - 1‖ := by
        have h1 : |t - 1| ≤ ‖z - 1‖ := by simpa [z] using Complex.abs_re_le_norm (z - 1)
        linarith [abs_sub_abs_le_abs_sub t 1, show |(1 : ℝ)| = 1 by norm_num]
      have hz2 : 1 ≤ ‖z + 1‖ := by
        have h1 : |t + 1| ≤ ‖z + 1‖ := by simpa [z] using Complex.abs_re_le_norm (z + 1)
        have h2 : |t| - 1 ≤ |t + 1| := by
          simpa [sub_neg_eq_add] using abs_sub_abs_le_abs_sub t (-1)
        linarith
      rw [show z ^ 2 - 1 = (z - 1) * (z + 1) by ring, norm_mul]
      exact one_le_mul_of_one_le_of_one_le hz1 hz2
    change ‖2 * Complex.exp (-(z ^ 2)) / (z ^ 2 - 1)‖ ≤ _
    rw [norm_div, norm_mul, Complex.norm_ofNat]
    calc 2 * ‖Complex.exp (-(z ^ 2))‖ / ‖z ^ 2 - 1‖
        ≤ 2 * (Real.exp 1 / (1 + t ^ 2)) / 1 :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hexp_le two_pos.le) one_pos hden
      _ = 2 * Real.exp 1 / (1 + t ^ 2) := by ring
  have hval := integral_even_add_sin_eq_residue heven hP₂ 1 S hdiff
    (fun a ha ↦ (hmero a ha).1) (fun a ha ↦ (hmero a ha).2) hbd
  rw [Complex.ofReal_one] at hval
  refine ⟨heven, him0, hP₂, hdiff, hmero, hval, ?_⟩
  rw [hval]
  have hsum : ∑ a ∈ S, TauCeti.Contour.residue f (a : ℂ) * Complex.sin ((1 : ℂ) * (a : ℂ)) =
      2 * Complex.exp (-1) * Complex.sin 1 := by
    have hr1 : TauCeti.Contour.residue f 1 = Complex.exp (-1) := by
      simpa using TauCeti.Contour.residue_eq_of_tendsto_sub_mul
        (hmero 1 (by simp [S])).1 (hlim 1 (by simp [S]))
    have hrm1 : TauCeti.Contour.residue f (-1) = -Complex.exp (-1) := by
      simpa using TauCeti.Contour.residue_eq_of_tendsto_sub_mul
        (hmero (-1) (by simp [S])).1 (hlim (-1) (by simp [S]))
    simp only [S, Finset.sum_pair (by norm_num : (1 : ℝ) ≠ -1), Complex.ofReal_one,
      Complex.ofReal_neg, mul_one, mul_neg, hr1, hrm1, Complex.sin_neg]
    ring
  have hsum_ne :
      ∑ a ∈ S, TauCeti.Contour.residue f (a : ℂ) * Complex.sin ((1 : ℂ) * (a : ℂ)) ≠ 0 := by
    rw [hsum]
    refine mul_ne_zero (mul_ne_zero two_ne_zero (Complex.exp_ne_zero _)) ?_
    rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) from rfl, ← Complex.ofReal_sin, Complex.ofReal_ne_zero]
    exact (Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.two_le_pi])).ne'
  rw [show (Real.sign Complex.I.im : ℂ) = 1 by simp, mul_one]
  intro heq
  have h2 : (2 : ℂ) * (Real.pi : ℂ) * Complex.I *
      (∑ a ∈ S, TauCeti.Contour.residue f (a : ℂ) * Complex.sin ((1 : ℂ) * (a : ℂ))) = 0 := by
    linear_combination -heq
  exact hsum_ne ((mul_eq_zero.mp h2).resolve_left
    (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero))

end Papers.arxiv_1909_10784

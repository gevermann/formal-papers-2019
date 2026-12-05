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
public import Papers.arxiv_1909_10784.Distribution
public import Papers.arxiv_1909_10784.ResidueFormula
public import Papers.arxiv_1909_10784.SquashedLattice
public import TauCeti.Analysis.Contour.Residue.Basic

import PaperLib.Analysis.Distribution.SchwartzSpace.FourierContourShift
import Mathlib.Tactic

/-!
# Symmetrization, Mixed Four-Point Limits, and Contour Representation

Formalizes Sections 4.1 and 4.2 (excluding the Gaussian contour integral and half-plane
series convergence in `GaussianLimit.lean`, and the strip residue theorem in `ResidueFormula.lean`)
of Sylvain Ribault, *"The non-rational limit of D-series minimal models"* (`arXiv:1909.10784v4`,
`SciPost Phys. Core 3, 002 (2020)`).

## Main declarations

* `Papers.arxiv_1909_10784.twoPointNonDiag_zero_left`,
  `Papers.arxiv_1909_10784.threePointNonDiag_pair_zero_left`,
  `Papers.arxiv_1909_10784.threePointNonDiag_pair_zero_left_of_fusion`: non-diagonal vs.
  diagonal coincidence at `rᵢ = 0` (Eq. (4.2)) and non-vacuity on the fusion lattice.
* `Papers.arxiv_1909_10784.phiMinusTailTerm_threePointDiag_eq_zero`,
  `Papers.arxiv_1909_10784.phiMinusLimit_threePointDiag_eq`,
  `Papers.arxiv_1909_10784.phiSum_threePointDiag_tendsto`: exact vanishing of the discrete tail
  for `threePointDiag`-weighted test functions (Section 4.2, Eq. (4.11)).
* `Papers.arxiv_1909_10784.integral_even_add_cos_eq`: contour symmetrization identity for even
  strip-holomorphic functions (Eq. (4.12)).
* `Papers.arxiv_1909_10784.residueTerm_kacMomentum_two_one_eq`,
  `Papers.arxiv_1909_10784.threePointDiag_kacMomentum_two_one_eq_zero`,
  `Papers.arxiv_1909_10784.threePointDiag_kacMomentum_two_one_eq_zero_of_signed`,
  `Papers.arxiv_1909_10784.threePointDiag_kacMomentum_two_one_ne_zero_zero_shift`: pole
  cancellation at `P_{\langle 2,1\rangle}` (Eqs. (4.14)–(4.15)), vanishing of
  `C_{P₁, P₂, P_{\langle 2,1\rangle}}` on `±P₁ ± P₂ ± β/2 + s β⁻¹ = 0` for `s ≠ 0`,
  and sharp nonvanishing at `s = 0` (`P₁ = 0`, `P₂ = -β/2`).
* `Papers.arxiv_1909_10784.phiMinusFourierTerm_symmetrized`,
  `Papers.arxiv_1909_10784.beta_mul_diagDistrib_eq_contour`: connection from the unsymmetrized
  Fourier terms of `phiMinusLimit` and `diagDistrib` to the contour-shifted symmetrized integral
  (Eqs. (4.16) and (4.20)).

## Source correspondence

* Section 4.1 ("Analytic bootstrap"), Eq. (4.2): non-diagonal vs. diagonal four-point coincidence.
* Section 4.2 ("Simplification and symmetrization"), Eqs. (4.11)–(4.12), (4.14)–(4.16): tail
  vanishing, contour symmetrization, `P_{\langle 2,1\rangle}` residue cancellation, and
  symmetrized `s`-channel series.
* Section 4.3, Eq. (4.20): contour-integral identification with `diagDistrib`.

## Formalization notes

None (the sign omission in Eq. (4.13) is formalized in `ResidueFormula.lean`).
-/

@[expose] public section

namespace Papers.arxiv_1909_10784

open Filter MeasureTheory Set
open scoped FourierTransform SchwartzMap Topology

/-! ### 1. Non-diagonal four-point coincidence (Eq. (4.2)) and mixed tail vanishing (Eq. (4.11)) -/

/-- Non-diagonal vs. diagonal two-point structure-constant coincidence at `r = 0` (Eqs. (2.21),
(2.22), (2.27), and (4.2)):
`twoPointNonDiag β 0 n = twoPointDiag β P_{\langle 0, n + 1/2\rangle}`. -/
theorem twoPointNonDiag_zero_left (β : ℝ) (n : ℤ) :
    twoPointNonDiag β 0 n = twoPointDiag β (kacMomentum (β : ℂ) 0 ((n : ℂ) + 1 / 2)) := by
  rw [twoPointNonDiag_def, twoPointDiag_def, upsilon_def, upsilon_def]
  simp only [Int.cast_zero, mul_zero, zero_mul, neg_zero, zpow_zero]
  set P : ℂ := kacMomentum (β : ℂ) 0 ((n : ℂ) + 1 / 2)
  have hq1 : Complex.doubleGammaQ β - ((β : ℂ) + 2 * P) = ((β⁻¹ : ℝ) : ℂ) - 2 * P := by
    rw [Complex.doubleGammaQ_def]; push_cast; ring
  have hq2 : Complex.doubleGammaQ β - ((β : ℂ) - 2 * P) = ((β⁻¹ : ℝ) : ℂ) + 2 * P := by
    rw [Complex.doubleGammaQ_def]; push_cast; ring
  rw [hq1, hq2]
  simp only [one_div, mul_inv]
  ring

/-- Non-diagonal vs. diagonal four-point structure-constant coincidence at `rᵢ = 0` (Eq. (4.2)):
whenever `σ(P)^2 = 1`, the sign factors cancel in pairs. -/
theorem threePointNonDiag_pair_zero_left (β : ℝ) (σ : ℂ → ℂ) (P : ℂ) (hσ : σ P ^ 2 = 1)
    (n₁ n₂ n₃ n₄ : ℤ) :
    threePointNonDiag β σ P 0 n₁ 0 n₂ * threePointNonDiag β σ P 0 n₃ 0 n₄ /
        twoPointDiag β P =
      threePointDiag β P (kacMomentum (β : ℂ) 0 (n₁ + 1 / 2))
          (kacMomentum (β : ℂ) 0 (n₂ + 1 / 2)) *
        threePointDiag β P (kacMomentum (β : ℂ) 0 (n₃ + 1 / 2))
          (kacMomentum (β : ℂ) 0 (n₄ + 1 / 2)) /
        twoPointDiag β P := by
  rw [threePointNonDiag_zero_left, threePointNonDiag_zero_left]
  calc (σ P * threePointDiag β P (kacMomentum (β : ℂ) 0 (n₁ + 1 / 2))
          (kacMomentum (β : ℂ) 0 (n₂ + 1 / 2))) *
        (σ P * threePointDiag β P (kacMomentum (β : ℂ) 0 (n₃ + 1 / 2))
          (kacMomentum (β : ℂ) 0 (n₄ + 1 / 2))) / twoPointDiag β P
      = (σ P ^ 2 * (threePointDiag β P (kacMomentum (β : ℂ) 0 (n₁ + 1 / 2))
            (kacMomentum (β : ℂ) 0 (n₂ + 1 / 2)) *
          threePointDiag β P (kacMomentum (β : ℂ) 0 (n₃ + 1 / 2))
            (kacMomentum (β : ℂ) 0 (n₄ + 1 / 2)))) / twoPointDiag β P := by ring
    _ = _ := by rw [hσ, one_mul]

/-- Realization of `threePointNonDiag_pair_zero_left` on the explicit fusion-lattice sign solution
from `signShift_fusion_exists` (Eqs. (2.30) and (4.2)). -/
theorem threePointNonDiag_pair_zero_left_of_fusion {β : ℝ} (hβ : 0 < β) (hirr : Irrational (β ^ 2))
    (P₂ : ℝ) (n₁ n₂ n₃ n₄ : ℤ) :
    ∃ σ : ℝ → ℂ,
      (∀ P ∈ {x : ℝ | ∃ r s : ℤ, x = P₂ + r * β + s * β⁻¹},
        σ (P + β⁻¹) = σ P ∧ σ (P + β) = -σ P) ∧
      ∀ P ∈ {x : ℝ | ∃ r s : ℤ, x = P₂ + r * β + s * β⁻¹},
        threePointNonDiag β (fun z ↦ σ z.re) (P : ℂ) 0 n₁ 0 n₂ *
            threePointNonDiag β (fun z ↦ σ z.re) (P : ℂ) 0 n₃ 0 n₄ /
              twoPointDiag β (P : ℂ) =
          threePointDiag β (P : ℂ) (kacMomentum (β : ℂ) 0 (n₁ + 1 / 2))
              (kacMomentum (β : ℂ) 0 (n₂ + 1 / 2)) *
            threePointDiag β (P : ℂ) (kacMomentum (β : ℂ) 0 (n₃ + 1 / 2))
              (kacMomentum (β : ℂ) 0 (n₄ + 1 / 2)) /
            twoPointDiag β (P : ℂ) := by
  obtain ⟨σ, hval, hshift⟩ := signShift_fusion_exists hβ hirr P₂
  refine ⟨σ, hshift, ?_⟩
  rintro P ⟨r, s, rfl⟩
  have hσ2 : (fun z : ℂ ↦ σ z.re) ((P₂ + r * β + s * β⁻¹ : ℝ) : ℂ) ^ 2 = 1 := by
    dsimp only
    rw [Complex.ofReal_re, hval r s, sq, ← zpow_add₀ (by norm_num), ← two_mul, zpow_mul,
      show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]
  exact threePointNonDiag_pair_zero_left β (fun z ↦ σ z.re) _ hσ2 n₁ n₂ n₃ n₄

/-- Exact vanishing of every discrete tail term in `phiMinusLimit` when the test function carries
the diagonal three-point factor `threePointDiag β · P₁ P₂` (Section 4.2, preceding Eq. (4.11)). -/
theorem phiMinusTailTerm_threePointDiag_eq_zero {β : ℝ} (hβ : 0 < β) (P₁ P₂ : ℂ)
    (η : ℂ → ℂ) (p : ℕ × ℕ) :
    phiMinusTailTerm β P₁ P₂ (fun P ↦ threePointDiag β P P₁ P₂ * η P) p = 0 := by
  rw [phiMinusTailTerm_def]
  have hplus : threePointDiag β
      (P₂ + (((p.1 : ℂ) + 1 / 2) * (β : ℂ) +
        ((p.2 : ℂ) + 1 / 2) * ((β⁻¹ : ℝ) : ℂ) - P₁)) P₁ P₂ = 0 := by
    have h0 := threePointDiag_eq_zero_of_lattice_sum hβ P₁ P₂ p.1 p.2 (Or.inl rfl)
    convert h0 using 2; ring
  have hminus : threePointDiag β
      (P₂ - (((p.1 : ℂ) + 1 / 2) * (β : ℂ) +
        ((p.2 : ℂ) + 1 / 2) * ((β⁻¹ : ℝ) : ℂ) - P₁)) P₁ P₂ = 0 := by
    have h0 := threePointDiag_eq_zero_of_lattice_sum hβ P₁ P₂ p.1 p.2 (Or.inr rfl)
    convert h0 using 2; ring
  rw [hplus, hminus, zero_mul, zero_mul, add_zero, mul_zero]

/-- Simplification of `phiMinusLimit` for `threePointDiag`-weighted test functions (Eq. (4.11)):
the discrete tail vanishes identically. -/
theorem phiMinusLimit_threePointDiag_eq {β : ℝ} (hβ : 0 < β) (P₁ P₂ : ℂ) (η : ℂ → ℂ) :
    phiMinusLimit β P₁ P₂ (fun P ↦ threePointDiag β P P₁ P₂ * η P) =
      (β : ℂ) * ∑' n : ℤ,
        phiMinusFourierTerm β P₁ P₂ (fun P ↦ threePointDiag β P P₁ P₂ * η P) n := by
  rw [phiMinusLimit_def]
  simp_rw [phiMinusTailTerm_threePointDiag_eq_zero hβ P₁ P₂ η, tsum_zero, sub_zero]

/-- Convergence of the alternating squashed-lattice sum `phiSum` for `threePointDiag`-weighted
test functions to the simplified Fourier series of Eq. (4.11). -/
theorem phiSum_threePointDiag_tendsto {β : ℝ} (hβ : 0 < β) (hNL : IsNonLiouville (β ^ 2))
    (P₁ : ℝ) (P₂ : ℂ) (η : ℂ → ℂ) {δ C : ℝ} (hδ : 0 < δ)
    (hg : DifferentiableOn ℂ (fun z ↦ threePointDiag β (P₂ + z) (P₁ : ℂ) P₂ * η (P₂ + z))
      (Set.univ ×ℂ Set.Icc (-δ) δ))
    (hbound : ∀ t : ℝ, ∀ y ∈ Set.Icc (-δ) δ,
      ‖threePointDiag β (P₂ + (t : ℂ) + (y : ℂ) * Complex.I) (P₁ : ℂ) P₂ *
        η (P₂ + (t : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C / (1 + t ^ 2) ^ 2)
    {r s : ℕ → ℕ} (hr_mod : ∀ k, r k % 4 = 1) (hr_top : Tendsto r atTop atTop)
    (hP_lim : Tendsto (fun k ↦ kacMomentumReal β (r k) (s k)) atTop (𝓝 P₁)) :
    Tendsto (fun k ↦ phiSum β P₂ (fun P ↦ threePointDiag β P (P₁ : ℂ) P₂ * η P) (-1) (r k) (s k))
      atTop
      (𝓝 ((β : ℂ) * ∑' n : ℤ,
        phiMinusFourierTerm β (P₁ : ℂ) P₂ (fun P ↦ threePointDiag β P (P₁ : ℂ) P₂ * η P) n)) := by
  rw [← phiMinusLimit_threePointDiag_eq hβ (P₁ : ℂ) P₂ η]
  exact phiMinus_tendsto hβ hNL P₁ P₂ (fun P ↦ threePointDiag β P (P₁ : ℂ) P₂ * η P)
    hδ hg hbound hr_mod hr_top hP_lim

/-! ### 2. Even-function contour symmetrization (Eq. (4.12)) -/

private lemma integral_even_im_neg {g : ℂ → ℂ} (hge : ∀ z : ℂ, g (-z) = g z) (y : ℝ) :
    ∫ t : ℝ, g ((t : ℂ) + (y : ℂ) * Complex.I) =
      ∫ t : ℝ, g ((t : ℂ) + ((-y : ℝ) : ℂ) * Complex.I) := by
  conv_lhs => rw [← integral_neg_eq_self]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [show ((-t : ℝ) : ℂ) + (y : ℂ) * Complex.I =
      -((t : ℂ) + ((-y : ℝ) : ℂ) * Complex.I) by push_cast; ring, hge]

private lemma integrable_even_of_abs {g : ℂ → ℂ} (hge : ∀ z : ℂ, g (-z) = g z) {y : ℝ}
    (hint : Integrable fun t : ℝ ↦ g ((t : ℂ) + ((|y| : ℝ) : ℂ) * Complex.I)) :
    Integrable fun t : ℝ ↦ g ((t : ℂ) + (y : ℂ) * Complex.I) := by
  rcases le_or_gt 0 y with hy | hy
  · simpa only [abs_of_nonneg hy] using hint
  · rw [abs_of_neg hy] at hint
    refine (hint.comp_neg).congr (.of_forall fun t ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [show ((-t : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * Complex.I =
        -((t : ℂ) + (y : ℂ) * Complex.I) by push_cast; ring, hge]

private lemma integral_even_of_abs {g : ℂ → ℂ} (hge : ∀ z : ℂ, g (-z) = g z) (y : ℝ) :
    ∫ t : ℝ, g ((t : ℂ) + (y : ℂ) * Complex.I) =
      ∫ t : ℝ, g ((t : ℂ) + ((|y| : ℝ) : ℂ) * Complex.I) := by
  rcases le_or_gt 0 y with hy | hy
  · rw [abs_of_nonneg hy]
  · rw [abs_of_neg hy]; exact integral_even_im_neg hge y

/-- **Even-function contour symmetrization** (Eq. (4.12)):
if `f` is even (`f (-z) = f z`), holomorphic on `ℝ × uIcc |P₂.im| |ε|`, and satisfies
`‖f(t + y i)‖ ≤ C / (1 + t^2)` there, then for every `ν : ℝ`,
`∫ P : ℝ, f (P + P₂) * cos (ν * P) = cos (ν * P₂) * (∫ P : ℝ, f (P + iε) * cos (ν * (P + iε))) +
sin (ν * P₂) * (∫ P : ℝ, f (P + P₂) * sin (ν * (P + P₂)))`. -/
theorem integral_even_add_cos_eq {f : ℂ → ℂ} (heven : ∀ z : ℂ, f (-z) = f z)
    (P₂ : ℂ) (ε ν : ℝ) {C : ℝ}
    (hf : DifferentiableOn ℂ f (Set.univ ×ℂ Set.uIcc |P₂.im| |ε|))
    (hbound : ∀ t : ℝ, ∀ y ∈ Set.uIcc |P₂.im| |ε|,
      ‖f ((t : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C / (1 + t ^ 2)) :
    (∫ P : ℝ, f ((P : ℂ) + P₂) * Complex.cos ((ν : ℂ) * (P : ℂ))) =
      Complex.cos ((ν : ℂ) * P₂) *
        (∫ P : ℝ, f ((P : ℂ) + (ε : ℂ) * Complex.I) *
          Complex.cos ((ν : ℂ) * ((P : ℂ) + (ε : ℂ) * Complex.I))) +
      Complex.sin ((ν : ℂ) * P₂) *
        (∫ P : ℝ, f ((P : ℂ) + P₂) * Complex.sin ((ν : ℂ) * ((P : ℂ) + P₂))) := by
  let M_trig : ℝ := Real.exp (|ν| * max |P₂.im| |ε|)
  let g_cos : ℂ → ℂ := fun z ↦ f z * Complex.cos ((ν : ℂ) * z)
  let g_sin : ℂ → ℂ := fun z ↦ f z * Complex.sin ((ν : ℂ) * z)
  have hC0 : 0 ≤ C := by
    have h0 := (norm_nonneg _).trans (hbound 0 |P₂.im| Set.left_mem_uIcc)
    simpa using h0
  have htrig_bd : ∀ (trig : ℂ → ℂ) (ht : ∀ w, ‖trig w‖ ≤ Real.exp |w.im|)
      (t y : ℝ), y ∈ Set.uIcc |P₂.im| |ε| →
      ‖f ((t : ℂ) + (y : ℂ) * Complex.I) *
        trig ((ν : ℂ) * ((t : ℂ) + (y : ℂ) * Complex.I))‖ ≤ (C * M_trig) / (1 + t ^ 2) := by
    intro trig ht t y hy
    have hy_le : |y| ≤ max |P₂.im| |ε| := by
      rcases Set.mem_uIcc.mp hy with ⟨h1, h2⟩ | ⟨h2, h1⟩
      · rw [abs_of_nonneg ((abs_nonneg P₂.im).trans h1)]; exact h2.trans (le_max_right _ _)
      · rw [abs_of_nonneg ((abs_nonneg ε).trans h2)]; exact h1.trans (le_max_left _ _)
    have him : |((ν : ℂ) * ((t : ℂ) + (y : ℂ) * Complex.I)).im| ≤ |ν| * max |P₂.im| |ε| := by
      have him_eq : ((ν : ℂ) * ((t : ℂ) + (y : ℂ) * Complex.I)).im = ν * y := by simp
      rw [him_eq, abs_mul]
      exact mul_le_mul_of_nonneg_left hy_le (abs_nonneg _)
    rw [norm_mul, mul_div_right_comm]
    exact mul_le_mul (hbound t y hy)
      ((ht _).trans (Real.exp_le_exp.mpr him)) (norm_nonneg _) (div_nonneg hC0 (by positivity))
  have hgc_diff : DifferentiableOn ℂ g_cos (Set.univ ×ℂ Set.uIcc |P₂.im| |ε|) :=
    hf.mul ((Complex.differentiable_cos.comp
      (differentiable_const _ |>.mul differentiable_id)).differentiableOn)
  have hgs_diff : DifferentiableOn ℂ g_sin (Set.univ ×ℂ Set.uIcc |P₂.im| |ε|) :=
    hf.mul ((Complex.differentiable_sin.comp
      (differentiable_const _ |>.mul differentiable_id)).differentiableOn)
  have hgc_bd : ∀ t : ℝ, ∀ y ∈ Set.uIcc |P₂.im| |ε|,
      ‖g_cos ((t : ℂ) + (y : ℂ) * Complex.I)‖ ≤ (C * M_trig) / (1 + t ^ 2) :=
    fun t y hy ↦ htrig_bd Complex.cos norm_complex_cos_le t y hy
  have hgs_bd : ∀ t : ℝ, ∀ y ∈ Set.uIcc |P₂.im| |ε|,
      ‖g_sin ((t : ℂ) + (y : ℂ) * Complex.I)‖ ≤ (C * M_trig) / (1 + t ^ 2) :=
    fun t y hy ↦ htrig_bd Complex.sin norm_complex_sin_le t y hy
  have hgc_even : ∀ z : ℂ, g_cos (-z) = g_cos z := fun z ↦ by
    dsimp only [g_cos]; rw [heven, mul_neg, Complex.cos_neg]
  have hP₂_split : ∀ P : ℝ,
      (P : ℂ) + P₂ = ((P + P₂.re : ℝ) : ℂ) + (P₂.im : ℂ) * Complex.I := fun P ↦ by
    nth_rw 1 [← Complex.re_add_im P₂]; push_cast; ring
  have hint_c : Integrable fun P : ℝ ↦ g_cos ((P : ℂ) + P₂) := by
    have h1 := integrable_even_of_abs hgc_even
      (integrable_shift_im_between hgc_diff hgc_bd Set.left_mem_uIcc)
    refine (h1.comp_add_right P₂.re).congr (.of_forall fun P ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [hP₂_split]
  have hint_s : Integrable fun P : ℝ ↦ g_sin ((P : ℂ) + P₂) := by
    have hs_abs : Integrable fun t : ℝ ↦ g_sin ((t : ℂ) + ((|P₂.im| : ℝ) : ℂ) * Complex.I) :=
      integrable_shift_im_between hgs_diff hgs_bd Set.left_mem_uIcc
    have hs_im : Integrable fun t : ℝ ↦ g_sin ((t : ℂ) + (P₂.im : ℂ) * Complex.I) := by
      rcases le_or_gt 0 P₂.im with hy | hy
      · simpa only [abs_of_nonneg hy] using hs_abs
      · rw [abs_of_neg hy] at hs_abs
        refine (hs_abs.neg.comp_neg).congr (.of_forall fun t ↦ ?_)
        dsimp only [Function.comp_apply, Pi.neg_apply, g_sin]
        rw [show ((-t : ℝ) : ℂ) + ((-P₂.im : ℝ) : ℂ) * Complex.I =
            -((t : ℂ) + (P₂.im : ℂ) * Complex.I) by push_cast; ring,
          heven, mul_neg, Complex.sin_neg, mul_neg, neg_neg]
    refine (hs_im.comp_add_right P₂.re).congr (.of_forall fun P ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [hP₂_split]
  have hsplit : (fun P : ℝ ↦ f ((P : ℂ) + P₂) * Complex.cos ((ν : ℂ) * (P : ℂ))) =
      fun P : ℝ ↦ Complex.cos ((ν : ℂ) * P₂) * g_cos ((P : ℂ) + P₂) +
        Complex.sin ((ν : ℂ) * P₂) * g_sin ((P : ℂ) + P₂) := funext fun P ↦ by
    dsimp only [g_cos, g_sin]
    rw [show (ν : ℂ) * (P : ℂ) = (ν : ℂ) * ((P : ℂ) + P₂) - (ν : ℂ) * P₂ by ring,
      Complex.cos_sub]
    ring
  rw [hsplit, integral_add (hint_c.const_mul _) (hint_s.const_mul _),
    integral_const_mul, integral_const_mul]
  have hre : (∫ P : ℝ, g_cos ((P : ℂ) + P₂)) =
      ∫ t : ℝ, g_cos ((t : ℂ) + (P₂.im : ℂ) * Complex.I) := by
    rw [← integral_add_right_eq_self
      (fun t : ℝ ↦ g_cos ((t : ℂ) + (P₂.im : ℂ) * Complex.I)) P₂.re]
    refine integral_congr_ae (.of_forall fun P ↦ ?_)
    dsimp only; rw [hP₂_split]
  have hcos_eq : (∫ P : ℝ, g_cos ((P : ℂ) + P₂)) =
      ∫ P : ℝ, f ((P : ℂ) + (ε : ℂ) * Complex.I) *
        Complex.cos ((ν : ℂ) * ((P : ℂ) + (ε : ℂ) * Complex.I)) := by
    rw [hre, integral_even_of_abs hgc_even P₂.im,
      integral_shift_im_between hgc_diff hgc_bd, ← integral_even_of_abs hgc_even ε]
  rw [hcos_eq]

/-! ### 3. Pole vanishing at `P_{\langle 2, 1\rangle}`, symmetrized series, and `diagDistrib` -/

/-- Exact trigonometric cancellation in the `P_{\langle 2, 1\rangle}` pole contribution
(Eq. (4.14), with the amended `-2π i sign(Im P₂)` sign): the denominator
`cos(π n β^2)` cancels against `sin(2π n β P_{\langle 2, 1\rangle}) =
(-1)^n sin(2π n β^2)`. -/
theorem residueTerm_kacMomentum_two_one_eq {β : ℝ} (hβ : β ≠ 0) (P₁ P₂ R : ℂ) (n : ℤ)
    (hcos : Complex.cos (Real.pi * (n : ℂ) * (β : ℂ) ^ 2) ≠ 0) :
    (-1 : ℂ) ^ n *
        (Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * P₁) *
          Complex.sin (2 * Real.pi * (n : ℂ) * (β : ℂ) * P₂) /
          Complex.cos (Real.pi * (n : ℂ) * (β : ℂ) ^ 2)) *
        (-(Real.pi : ℂ) * Complex.I * (Real.sign P₂.im : ℂ) *
          (R * Complex.sin (2 * Real.pi * (n : ℂ) * (β : ℂ) * kacMomentum (β : ℂ) 2 1))) =
      -2 * (Real.pi : ℂ) * Complex.I * (Real.sign P₂.im : ℂ) *
        (Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * P₁) *
          Complex.sin (2 * Real.pi * (n : ℂ) * (β : ℂ) * P₂) *
          Complex.sin (Real.pi * (n : ℂ) * (β : ℂ) ^ 2) * R) := by
  have hβC : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ
  have harg : 2 * (Real.pi : ℂ) * (n : ℂ) * (β : ℂ) * kacMomentum (β : ℂ) 2 1 =
      2 * (Real.pi * (n : ℂ) * (β : ℂ) ^ 2) - (n : ℂ) * Real.pi := by
    rw [kacMomentum_def]; field_simp [hβC]
  have hcosn : Complex.cos ((n : ℂ) * Real.pi) = (-1 : ℂ) ^ n := by
    rw [show (n : ℂ) * Real.pi = (((n : ℝ) * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cos, Real.cos_int_mul_pi]
    simp
  have hsinn : Complex.sin ((n : ℂ) * Real.pi) = 0 := Complex.sin_int_mul_pi n
  have hsin_p21 : Complex.sin (2 * Real.pi * (n : ℂ) * (β : ℂ) * kacMomentum (β : ℂ) 2 1) =
      (-1 : ℂ) ^ n * (2 * Complex.sin (Real.pi * (n : ℂ) * (β : ℂ) ^ 2) *
        Complex.cos (Real.pi * (n : ℂ) * (β : ℂ) ^ 2)) := by
    rw [harg, Complex.sin_sub, hcosn, hsinn, Complex.sin_two_mul]
    ring
  have hsq1 : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
    rw [← zpow_add₀ (by norm_num), ← two_mul, zpow_mul,
      show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]
  rw [hsin_p21]
  calc (-1 : ℂ) ^ n *
        (Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * P₁) *
          Complex.sin (2 * Real.pi * (n : ℂ) * (β : ℂ) * P₂) /
          Complex.cos (Real.pi * (n : ℂ) * (β : ℂ) ^ 2)) *
        (-(Real.pi : ℂ) * Complex.I * (Real.sign P₂.im : ℂ) *
          (R * ((-1 : ℂ) ^ n * (2 * Complex.sin (Real.pi * (n : ℂ) * (β : ℂ) ^ 2) *
            Complex.cos (Real.pi * (n : ℂ) * (β : ℂ) ^ 2)))))
      = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) *
          (Complex.cos (Real.pi * (n : ℂ) * (β : ℂ) ^ 2) /
            Complex.cos (Real.pi * (n : ℂ) * (β : ℂ) ^ 2)) *
          (-2 * (Real.pi : ℂ) * Complex.I * (Real.sign P₂.im : ℂ) *
            (Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * P₁) *
              Complex.sin (2 * Real.pi * (n : ℂ) * (β : ℂ) * P₂) *
              Complex.sin (Real.pi * (n : ℂ) * (β : ℂ) ^ 2) * R)) := by ring
    _ = _ := by rw [hsq1, div_self hcos, one_mul, one_mul]

/-- Zero mechanism for `C_{P₁, P₂, P_{⟨2,1⟩}}` (Section 4.2, following Eq. (4.15)): for `0 < β`,
`P₁ + P₂ + β/2 + s * β⁻¹ = 0`, and any nonzero integer `s ≠ 0`, `threePointDiag` vanishes at
`(P₁, P₂, P_{⟨2,1⟩})`. -/
theorem threePointDiag_kacMomentum_two_one_eq_zero {β : ℝ} (hβ : 0 < β) (P₁ P₂ : ℂ)
    {s : ℤ} (hs : s ≠ 0)
    (hsum : P₁ + P₂ + (β : ℂ) / 2 + (s : ℂ) * ((β⁻¹ : ℝ) : ℂ) = 0) :
    threePointDiag β P₁ P₂ (kacMomentum (β : ℂ) 2 1) = 0 := by
  have hP₁₂ : P₁ + P₂ = -(β : ℂ) / 2 - (s : ℂ) * ((β⁻¹ : ℝ) : ℂ) := by
    linear_combination hsum
  have hβC : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  rw [threePointDiag_def, kacMomentum_def]
  rcases lt_or_gt_of_ne hs with hneg | hpos
  · let n : ℕ := (-s - 1).toNat
    have hn : (n : ℂ) = -(s : ℂ) - 1 := by
      have : (n : ℤ) = -s - 1 := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    have harg : Complex.doubleGammaQ β / 2 + P₁ + P₂ + ((β : ℂ) * 2 - 1 / (β : ℂ)) / 2 =
        Complex.doubleGammaQ β / 2 +
          ((β : ℂ) * ((0 : ℕ) + 1 / 2) + ((β⁻¹ : ℝ) : ℂ) * ((n : ℂ) + 1 / 2)) := by
      rw [add_assoc (Complex.doubleGammaQ β / 2) P₁ P₂, hP₁₂, hn]
      push_cast; field_simp [hβC]; ring
    rw [harg, (upsilon_eq_zero_iff hβ _).mpr (Or.inl ⟨0, n, rfl⟩), zero_mul, zero_mul, zero_mul]
  · let n : ℕ := (s - 1).toNat
    have hn : (n : ℂ) = (s : ℂ) - 1 := by
      have : (n : ℤ) = s - 1 := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    have harg : Complex.doubleGammaQ β / 2 + P₁ + P₂ - ((β : ℂ) * 2 - 1 / (β : ℂ)) / 2 =
        Complex.doubleGammaQ β / 2 +
          -((β : ℂ) * ((1 : ℕ) + 1 / 2) + ((β⁻¹ : ℝ) : ℂ) * ((n : ℂ) + 1 / 2)) := by
      rw [add_assoc (Complex.doubleGammaQ β / 2) P₁ P₂, hP₁₂, hn]
      push_cast; field_simp [hβC]; ring
    rw [harg, (upsilon_eq_zero_iff hβ _).mpr (Or.inr ⟨1, n, rfl⟩), mul_zero, zero_mul, zero_mul]

/-- Signed extension of `threePointDiag_kacMomentum_two_one_eq_zero` (Section 4.2, following
Eq. (4.15)): `C_{P₁, P₂, P_{⟨2,1⟩}} = 0` along every locus `ε₁ P₁ + ε₂ P₂ + ε₃ (β/2) + s β⁻¹ = 0`
with `εᵢ ∈ {1, -1}` and `s ≠ 0`. -/
theorem threePointDiag_kacMomentum_two_one_eq_zero_of_signed {β : ℝ} (hβ : 0 < β) (P₁ P₂ : ℂ)
    {ε₁ ε₂ ε₃ : ℂ} (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1) (hε₃ : ε₃ = 1 ∨ ε₃ = -1)
    {s : ℤ} (hs : s ≠ 0)
    (hsum : ε₁ * P₁ + ε₂ * P₂ + ε₃ * ((β : ℂ) / 2) + (s : ℂ) * ((β⁻¹ : ℝ) : ℂ) = 0) :
    threePointDiag β P₁ P₂ (kacMomentum (β : ℂ) 2 1) = 0 := by
  have h1 : threePointDiag β (ε₁ * ε₃ * P₁) (ε₂ * ε₃ * P₂) (kacMomentum (β : ℂ) 2 1) =
      threePointDiag β P₁ P₂ (kacMomentum (β : ℂ) 2 1) := by
    rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl <;> rcases hε₃ with rfl | rfl <;>
      simp [threePointDiag_neg₁, threePointDiag_neg₂]
  rw [← h1]
  rcases hε₃ with rfl | rfl
  · refine threePointDiag_kacMomentum_two_one_eq_zero hβ (ε₁ * 1 * P₁) (ε₂ * 1 * P₂) hs ?_
    simpa only [mul_one, one_mul] using hsum
  · refine threePointDiag_kacMomentum_two_one_eq_zero hβ (ε₁ * -1 * P₁) (ε₂ * -1 * P₂)
      (neg_ne_zero.mpr hs) ?_
    rw [Int.cast_neg]
    linear_combination -hsum

/-- Sharpness of `s ≠ 0` in Section 4.2 (following Eq. (4.15)): at `s = 0`, `P₁ = 0`, `P₂ = -β/2`
(which satisfies `P₁ + P₂ + β/2 = 0`), and `Irrational (β ^ 2)` with `0 < β`,
`threePointDiag β 0 (-(β : ℂ) / 2) (kacMomentum (β : ℂ) 2 1) ≠ 0` — the vanishing of the residue
term at `s = 0` does not come from `threePointDiag`. -/
theorem threePointDiag_kacMomentum_two_one_ne_zero_zero_shift {β : ℝ} (hβ : 0 < β)
    (hirr : Irrational (β ^ 2)) :
    threePointDiag β 0 (-(β : ℂ) / 2) (kacMomentum (β : ℂ) 2 1) ≠ 0 := by
  have hneq (a2 b2 : ℤ) (ha : a2 = 1 ∨ a2 = -1 ∨ a2 = 3 ∨ a2 = -3)
      (hb : b2 = if 0 < a2 then -1 else 1) :
      upsilon β (Complex.doubleGammaQ β / 2 +
        ((((a2 : ℝ) / 2 : ℝ) : ℂ) * (β : ℂ) +
          (((b2 : ℝ) / 2 : ℝ) : ℂ) * ((β⁻¹ : ℝ) : ℂ))) ≠ 0 := by
    intro hz
    rw [upsilon_eq_zero_iff hβ] at hz
    have hcoeff : ∀ p q : ℤ, (p : ℝ) * β ^ 2 = (q : ℝ) → p = 0 ∧ q = 0 := by
      intro p q hpq
      have hp0 : p = 0 := by
        by_contra hp
        have hrat : β ^ 2 = ((q : ℚ) / (p : ℚ) : ℚ) := by
          push_cast
          exact eq_div_of_mul_eq (by exact_mod_cast hp) (by linear_combination hpq)
        exact hirr.ne_rat _ hrat
      subst hp0
      simp only [Int.cast_zero, zero_mul] at hpq
      exact ⟨rfl, by exact_mod_cast hpq.symm⟩
    have hkill : ∀ (m n : ℕ) (sgn : ℤ), sgn = 1 ∨ sgn = -1 →
        ((a2 - sgn * (2 * (m : ℤ) + 1) : ℤ) : ℝ) * β ^ 2 =
          ((sgn * (2 * (n : ℤ) + 1) - b2 : ℤ) : ℝ) → False := by
      intro m n sgn hsgn hrel
      obtain ⟨hp, hq⟩ := hcoeff _ _ hrel
      rcases ha with rfl | rfl | rfl | rfl <;>
        (norm_num at hb; rcases hsgn with rfl | rfl <;> omega)
    rcases hz with ⟨m, n, heq⟩ | ⟨m, n, heq⟩
    · have hR : ((a2 : ℝ) / 2) * β + ((b2 : ℝ) / 2) * β⁻¹ =
          ((m : ℝ) + 1 / 2) * β + ((n : ℝ) + 1 / 2) * β⁻¹ := by
        apply Complex.ofReal_injective
        push_cast at heq ⊢
        linear_combination heq
      have hmul := congrArg (fun t ↦ 2 * β * t) hR
      field_simp [hβ.ne'] at hmul
      exact hkill m n 1 (Or.inl rfl) (by push_cast; linarith)
    · have hR : ((a2 : ℝ) / 2) * β + ((b2 : ℝ) / 2) * β⁻¹ =
          -(((m : ℝ) + 1 / 2) * β + ((n : ℝ) + 1 / 2) * β⁻¹) := by
        apply Complex.ofReal_injective
        push_cast at heq ⊢
        linear_combination heq
      have hmul := congrArg (fun t ↦ 2 * β * t) hR
      field_simp [hβ.ne'] at hmul
      exact hkill m n (-1) (Or.inr rfl) (by push_cast; linarith)
  have hβC : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  rw [threePointDiag_def, kacMomentum_def]
  have e1 : Complex.doubleGammaQ β / 2 + 0 + -(β : ℂ) / 2 + ((β : ℂ) * 2 - 1 / (β : ℂ)) / 2 =
      Complex.doubleGammaQ β / 2 +
        ((((1 : ℤ) : ℝ) / 2 : ℝ) : ℂ) * (β : ℂ) +
          ((((-1 : ℤ) : ℝ) / 2 : ℝ) : ℂ) * ((β⁻¹ : ℝ) : ℂ) := by
    push_cast; field_simp [hβC]; ring
  have e2 : Complex.doubleGammaQ β / 2 + 0 + -(β : ℂ) / 2 - ((β : ℂ) * 2 - 1 / (β : ℂ)) / 2 =
      Complex.doubleGammaQ β / 2 +
        ((((-3 : ℤ) : ℝ) / 2 : ℝ) : ℂ) * (β : ℂ) +
          ((((1 : ℤ) : ℝ) / 2 : ℝ) : ℂ) * ((β⁻¹ : ℝ) : ℂ) := by
    push_cast; field_simp [hβC]; ring
  have e3 : Complex.doubleGammaQ β / 2 + 0 - -(β : ℂ) / 2 + ((β : ℂ) * 2 - 1 / (β : ℂ)) / 2 =
      Complex.doubleGammaQ β / 2 +
        ((((3 : ℤ) : ℝ) / 2 : ℝ) : ℂ) * (β : ℂ) +
          ((((-1 : ℤ) : ℝ) / 2 : ℝ) : ℂ) * ((β⁻¹ : ℝ) : ℂ) := by
    push_cast; field_simp [hβC]; ring
  have e4 : Complex.doubleGammaQ β / 2 + 0 - -(β : ℂ) / 2 - ((β : ℂ) * 2 - 1 / (β : ℂ)) / 2 =
      Complex.doubleGammaQ β / 2 +
        ((((-1 : ℤ) : ℝ) / 2 : ℝ) : ℂ) * (β : ℂ) +
          ((((1 : ℤ) : ℝ) / 2 : ℝ) : ℂ) * ((β⁻¹ : ℝ) : ℂ) := by
    push_cast; field_simp [hβC]; ring
  rw [e1, e2, e3, e4]
  simp only [add_assoc]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_
  · exact hneq 1 (-1) (Or.inl rfl) rfl
  · exact hneq (-3) 1 (Or.inr (Or.inr (Or.inr rfl))) rfl
  · exact hneq 3 (-1) (Or.inr (Or.inr (Or.inl rfl))) rfl
  · exact hneq (-1) 1 (Or.inr (Or.inl rfl)) rfl

/-- Term-by-term decomposition of `phiMinusFourierTerm` into the symmetrized `ℝ + iε` contour
term (Eq. (4.16)) plus the simple-pole residue contribution (Eqs. (4.12)–(4.13)). -/
theorem phiMinusFourierTerm_symmetrized (β : ℝ) {f : ℂ → ℂ} (heven : ∀ z : ℂ, f (-z) = f z)
    (P₁ : ℂ) {P₂ : ℂ} (hP₂ : P₂.im ≠ 0) (ε : ℝ) (S : Finset ℝ)
    (hf_diff : DifferentiableOn ℂ f ({z : ℂ | |z.im| < |P₂.im| + 1} \ ((↑) '' (S : Set ℝ))))
    (hf_mero : ∀ a ∈ S, MeromorphicAt f (a : ℂ))
    (hf_order : ∀ a ∈ S, ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f (a : ℂ))
    {R₀ C₁ C₂ : ℝ}
    (hbound_strip : ∀ t : ℝ, R₀ ≤ |t| → ∀ y ∈ Set.Icc (-|P₂.im|) |P₂.im|,
      ‖f ((t : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C₁ / (1 + t ^ 2))
    (hf_sym : DifferentiableOn ℂ f (Set.univ ×ℂ Set.uIcc |P₂.im| |ε|))
    (hbound_sym : ∀ t : ℝ, ∀ y ∈ Set.uIcc |P₂.im| |ε|,
      ‖f ((t : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C₂ / (1 + t ^ 2))
    (n : ℤ) :
    phiMinusFourierTerm β P₁ P₂ f n =
      (-1 : ℂ) ^ n *
        (Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * P₁) *
          Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * P₂) /
          Complex.cos (Real.pi * (n : ℂ) * (β : ℂ) ^ 2)) *
        (∫ P : ℝ, f ((P : ℂ) + (ε : ℂ) * Complex.I) *
          Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * ((P : ℂ) + (ε : ℂ) * Complex.I))) +
      (-1 : ℂ) ^ n *
        (Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * P₁) *
          Complex.sin (2 * Real.pi * (n : ℂ) * (β : ℂ) * P₂) /
          Complex.cos (Real.pi * (n : ℂ) * (β : ℂ) ^ 2)) *
        (-(Real.pi : ℂ) * Complex.I * (Real.sign P₂.im : ℂ) *
          ∑ a ∈ S, TauCeti.Contour.residue f (a : ℂ) *
            Complex.sin (2 * Real.pi * (n : ℂ) * (β : ℂ) * (a : ℂ))) := by
  let ν : ℝ := 2 * Real.pi * (n : ℝ) * β
  have hν : (ν : ℂ) = 2 * Real.pi * (n : ℂ) * (β : ℂ) := by simp [ν]
  have hcos := integral_even_add_cos_eq heven P₂ ε ν hf_sym hbound_sym
  have hsin := integral_even_add_sin_eq_residue heven hP₂ ν S hf_diff hf_mero hf_order hbound_strip
  rw [phiMinusFourierTerm_def]
  have hLHS :
      (∫ P : ℝ, f ((P : ℂ) + P₂) * Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * (P : ℂ))) =
        ∫ P : ℝ, f ((P : ℂ) + P₂) * Complex.cos ((ν : ℂ) * (P : ℂ)) := by
    refine integral_congr_ae (.of_forall fun P ↦ ?_)
    dsimp only; rw [hν]
  rw [hLHS, hcos, hsin, hν]
  ring

/-- Relation between `diagDistrib` (Eq. (4.21)) and the contour-shifted symmetrized integral
pairing (Eqs. (4.16) and (4.20)): whenever `f` extends `φ : 𝓢(ℝ, ℂ)` holomorphically on
`ℝ × [0, ε]` (or `[ε, 0]`) with `O((1 + t^2)⁻¹)` decay,
`β * diagDistrib β hβ hnl P₁ P₂ φ` equals the `ℝ + iε` contour-shifted series. -/
theorem beta_mul_diagDistrib_eq_contour (β : ℝ) (hβ : 0 < β) (hnl : IsNonLiouville (β ^ 2))
    (P₁ P₂ : ℝ) (φ : 𝓢(ℝ, ℂ)) (f : ℂ → ℂ) (ε : ℝ) {C : ℝ}
    (hf_real : ∀ t : ℝ, f (t : ℂ) = φ t)
    (hf_diff : DifferentiableOn ℂ f (Set.univ ×ℂ Set.uIcc 0 ε))
    (hbound : ∀ t : ℝ, ∀ y ∈ Set.uIcc 0 ε,
      ‖f ((t : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C / (1 + t ^ 2)) :
    (β : ℂ) * diagDistrib β hβ hnl P₁ P₂ φ =
      (β : ℂ) * ∑' n : ℤ, (-1 : ℂ) ^ n *
        (Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * (P₁ : ℂ)) *
          Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * (P₂ : ℂ)) /
          Complex.cos (Real.pi * (n : ℂ) * (β : ℂ) ^ 2)) *
        ∫ P : ℝ, f ((P : ℂ) + (ε : ℂ) * Complex.I) *
          Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * ((P : ℂ) + (ε : ℂ) * Complex.I)) := by
  rw [diagDistrib_apply]
  congr 1
  refine tsum_congr fun n ↦ ?_
  congr 1
  have hC0 : 0 ≤ C := by
    have h0 := (norm_nonneg _).trans (hbound 0 0 Set.left_mem_uIcc)
    simpa using h0
  let M_trig : ℝ := Real.exp (|2 * Real.pi * (n : ℝ) * β| * |ε|)
  have hg_diff : DifferentiableOn ℂ
      (fun z ↦ f z * Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * z))
      (Set.univ ×ℂ Set.uIcc 0 ε) :=
    hf_diff.mul ((Complex.differentiable_cos.comp
      (differentiable_const _ |>.mul differentiable_id)).differentiableOn)
  have hg_bd : ∀ t : ℝ, ∀ y ∈ Set.uIcc 0 ε,
      ‖f ((t : ℂ) + (y : ℂ) * Complex.I) *
        Complex.cos (2 * Real.pi * (n : ℂ) * (β : ℂ) * ((t : ℂ) + (y : ℂ) * Complex.I))‖ ≤
        (C * M_trig) / (1 + t ^ 2) := fun t y hy ↦ by
    have hy_abs : |y| ≤ |ε| := by
      rcases Set.mem_uIcc.mp hy with ⟨h0, h1⟩ | ⟨h1, h0⟩
      · rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans h1)]; exact h1
      · rw [abs_of_nonpos h0, abs_of_nonpos (h1.trans h0)]; linarith
    have him : |(2 * Real.pi * (n : ℂ) * (β : ℂ) * ((t : ℂ) + (y : ℂ) * Complex.I)).im| ≤
        |2 * Real.pi * (n : ℝ) * β| * |ε| := by
      have heq : (2 * (Real.pi : ℂ) * (n : ℂ) * (β : ℂ) * ((t : ℂ) + (y : ℂ) * Complex.I)).im =
          (2 * Real.pi * (n : ℝ) * β) * y := by simp [mul_assoc]
      rw [heq, abs_mul]
      exact mul_le_mul_of_nonneg_left hy_abs (abs_nonneg _)
    rw [norm_mul, mul_div_right_comm]
    exact mul_le_mul (hbound t y hy) ((norm_complex_cos_le _).trans (Real.exp_le_exp.mpr him))
      (norm_nonneg _) (div_nonneg hC0 (by positivity))
  have hshift := Complex.integral_shift_im_of_differentiableOn hg_diff hg_bd
  simpa only [hf_real] using hshift

end Papers.arxiv_1909_10784

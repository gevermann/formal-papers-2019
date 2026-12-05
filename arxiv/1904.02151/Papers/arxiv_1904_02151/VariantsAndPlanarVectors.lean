module

public import PaperLib.Analysis.ODE.IsochronousScaling
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Complex.Norm
public import Papers.arxiv_1904_02151.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Calogero, Farrin Payandeh,
   "Solvable Dynamical Systems in the Plane with Polynomial Interactions", arXiv:1904.02151
   (v1), https://arxiv.org/abs/1904.02151. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

/-!
# Variants and Covariant Planar Vector Formulations (`arXiv:1904.02151v1`, Section 4)

Formalization of Section 4 (Subsections 4.1–4.3): affine transformations and sign-error repair
for Eq. (54) (4.1), isochronous scaling & rational periodicity for Examples 1–4 (4.2), and
covariant real planar 2-vector `O(2)`-equivariant formulations (4.3).
-/

public section

noncomputable section

namespace Papers.arxiv_1904_02151

open Real Complex
open scoped RealInnerProductSpace

/-! ### Subsection 4.1: Affine Change of Dependent Variables (`main.tex` lines 837–936) -/

section AffineVariants

/-- `U.trueInv` is a left inverse of `U.forward` whenever `U.det ≠ 0`. -/
theorem trueInv_forward {𝕜 : Type*} [Field 𝕜] (U : AffinePlaneParams 𝕜) (hdet : U.det ≠ 0)
    (ξ : Fin 2 → 𝕜) : U.trueInv (U.forward ξ) = ξ := by
  ext i; revert i; rw [Fin.forall_fin_two]; constructor <;>
  · simp only [AffinePlaneParams.trueInv_zero, AffinePlaneParams.trueInv_one,
      AffinePlaneParams.forward_zero, AffinePlaneParams.forward_one]
    field_simp [hdet]; simp only [AffinePlaneParams.det_def]; ring

/-- `U.trueInv` is a right inverse of `U.forward` whenever `U.det ≠ 0`. -/
theorem forward_trueInv {𝕜 : Type*} [Field 𝕜] (U : AffinePlaneParams 𝕜) (hdet : U.det ≠ 0)
    (x : Fin 2 → 𝕜) : U.forward (U.trueInv x) = x := by
  ext i; revert i; rw [Fin.forall_fin_two]; constructor <;>
  · simp only [AffinePlaneParams.forward_zero, AffinePlaneParams.forward_one,
      AffinePlaneParams.trueInv_zero, AffinePlaneParams.trueInv_one]
    field_simp [hdet]; simp only [AffinePlaneParams.det_def]; ring

/-- Additivity of `U.invLinear`. -/
theorem invLinear_add {𝕜 : Type*} [Field 𝕜] (U : AffinePlaneParams 𝕜) (v w : Fin 2 → 𝕜) :
    U.invLinear (v + w) = U.invLinear v + U.invLinear w := by
  ext i; revert i; rw [Fin.forall_fin_two]; constructor <;> simp <;> ring

/-- Scalar homogeneity of `U.invLinear`. -/
theorem invLinear_smul {𝕜 : Type*} [Field 𝕜] (U : AffinePlaneParams 𝕜) (c : 𝕜) (v : Fin 2 → 𝕜) :
    U.invLinear (c • v) = c • U.invLinear v := by
  ext i; revert i; rw [Fin.forall_fin_two]; constructor <;> simp <;> ring

/-- When `U.u₁₀ = 0` and `U.u₂₀ = 0`, `U.forward` commutes with scalar multiplication. -/
theorem forward_smul_of_origin {𝕜 : Type*} [CommRing 𝕜] (U : AffinePlaneParams 𝕜)
    (hu₁₀ : U.u₁₀ = 0) (hu₂₀ : U.u₂₀ = 0) (c : 𝕜) (ξ : Fin 2 → 𝕜) :
    U.forward (c • ξ) = c • U.forward ξ := by
  ext i; revert i; rw [Fin.forall_fin_two]; constructor <;> simp [hu₁₀, hu₂₀] <;> ring

/-- When `U.u₁₀ = U.u₂₀ = 0` and `U.det ≠ 0`, `U.invLinear` is a left inverse of `U.forward`. -/
theorem invLinear_forward_of_origin {𝕜 : Type*} [Field 𝕜] (U : AffinePlaneParams 𝕜)
    (hdet : U.det ≠ 0) (hu₁₀ : U.u₁₀ = 0) (hu₂₀ : U.u₂₀ = 0) (ξ : Fin 2 → 𝕜) :
    U.invLinear (U.forward ξ) = ξ := by
  have h := trueInv_forward U hdet ξ
  rwa [show U.trueInv (U.forward ξ) = U.invLinear (U.forward ξ) by
    ext i; revert i; rw [Fin.forall_fin_two]; constructor <;> simp [hu₁₀, hu₂₀]] at h

/-- `U.paperInv` (`main.tex:861–863`) has the negated second component relative to `U.trueInv`. -/
theorem paperInv_one_eq_neg_trueInv_one {𝕜 : Type*} [Field 𝕜] (U : AffinePlaneParams 𝕜)
    (x : Fin 2 → 𝕜) : U.paperInv x 1 = -U.trueInv x 1 := by
  simp only [AffinePlaneParams.paperInv_one, AffinePlaneParams.trueInv_one]; ring

/-- Counterexample refuting `U.paperInv` (`main.tex:861–863`) for `U = ⟨0, 1, 0, 0, 0, 1⟩`. -/
theorem paperInv_not_left_inverse :
    ∃ (U : AffinePlaneParams ℂ) (ξ : Fin 2 → ℂ), U.det ≠ 0 ∧ U.paperInv (U.forward ξ) ≠ ξ := by
  refine ⟨⟨0, 1, 0, 0, 0, 1⟩, ![0, 1], by norm_num, fun heq ↦ ?_⟩
  have h1 := congr_fun heq 1; norm_num at h1

/-- Sharp repaired algebraic identity for Example 1 (`main.tex` Eq. 54):
`U.invLinear (example1Vec a b (U.forward ξ)) = U.trueXiVec a b ξ`. -/
theorem invLinear_example1Vec_forward {𝕜 : Type*} [Field 𝕜] (U : AffinePlaneParams 𝕜)
    (hdet : U.det ≠ 0) (a b : 𝕜) (ξ : Fin 2 → 𝕜) :
    U.invLinear (example1Vec a b (U.forward ξ)) = U.trueXiVec a b ξ := by
  ext i; revert i; rw [Fin.forall_fin_two]; constructor
  · simp only [AffinePlaneParams.invLinear_zero, AffinePlaneParams.trueXiVec_zero]
    change _ = U.det⁻¹ * ((U.u₂₂ - U.u₁₂) * (a - 4 * b * U.u₁₀ * U.u₂₀) +
        b * (U.u₂₂ + U.u₁₂) * (U.u₁₀ ^ 2 - U.u₂₀ ^ 2)) + 2 * b * U.det⁻¹ *
      (2 * (U.u₁₂ - U.u₂₂) * (U.u₁₀ * U.u₂₁ + U.u₂₀ * U.u₁₁) +
        (U.u₂₂ + U.u₁₂) * (U.u₁₀ * U.u₁₁ - U.u₂₀ * U.u₂₁)) * ξ 0 + 2 * b * U.det⁻¹ *
      (2 * (U.u₁₂ - U.u₂₂) * (U.u₁₀ * U.u₂₂ + U.u₂₀ * U.u₁₂) +
        (U.u₂₂ + U.u₁₂) * (U.u₁₀ * U.u₁₂ - U.u₂₀ * U.u₂₂)) * ξ 1 + b * U.det⁻¹ *
      (4 * (U.u₁₂ - U.u₂₂) * U.u₁₁ * U.u₂₁ + (U.u₂₂ + U.u₁₂) * (U.u₁₁ ^ 2 - U.u₂₁ ^ 2)) *
        ξ 0 ^ 2 + b * U.det⁻¹ * (4 * (U.u₁₂ - U.u₂₂) * U.u₁₂ * U.u₂₂ +
        (U.u₂₂ + U.u₁₂) * (U.u₁₂ ^ 2 - U.u₂₂ ^ 2)) * ξ 1 ^ 2 + 2 * b * U.det⁻¹ *
      (2 * (U.u₁₂ - U.u₂₂) * (U.u₁₁ * U.u₂₂ + U.u₁₂ * U.u₂₁) +
        (U.u₂₂ + U.u₁₂) * (U.u₁₁ * U.u₁₂ - U.u₂₁ * U.u₂₂)) * ξ 0 * ξ 1
    simp only [AffinePlaneParams.forward_zero, AffinePlaneParams.forward_one,
      example1Vec_zero, example1Vec_one]; field_simp [hdet]; ring
  · simp only [AffinePlaneParams.invLinear_one, AffinePlaneParams.trueXiVec_one]
    change _ = -(U.det⁻¹ * ((U.u₂₁ - U.u₁₁) * (a - 4 * b * U.u₁₀ * U.u₂₀) +
        b * (U.u₂₁ + U.u₁₁) * (U.u₁₀ ^ 2 - U.u₂₀ ^ 2)) + 2 * b * U.det⁻¹ *
      (2 * (U.u₁₁ - U.u₂₁) * (U.u₁₀ * U.u₂₁ + U.u₂₀ * U.u₁₁) +
        (U.u₂₁ + U.u₁₁) * (U.u₁₀ * U.u₁₁ - U.u₂₀ * U.u₂₁)) * ξ 0 + 2 * b * U.det⁻¹ *
      (2 * (U.u₁₁ - U.u₂₁) * (U.u₁₀ * U.u₂₂ + U.u₂₀ * U.u₁₂) +
        (U.u₂₁ + U.u₁₁) * (U.u₁₀ * U.u₁₂ - U.u₂₀ * U.u₂₂)) * ξ 1 + b * U.det⁻¹ *
      (4 * (U.u₁₁ - U.u₂₁) * U.u₁₁ * U.u₂₁ + (U.u₂₁ + U.u₁₁) * (U.u₁₁ ^ 2 - U.u₂₁ ^ 2)) *
        ξ 0 ^ 2 + b * U.det⁻¹ * (4 * (U.u₁₁ - U.u₂₁) * U.u₁₂ * U.u₂₂ +
        (U.u₂₁ + U.u₁₁) * (U.u₁₂ ^ 2 - U.u₂₂ ^ 2)) * ξ 1 ^ 2 + 2 * b * U.det⁻¹ *
      (2 * (U.u₁₁ - U.u₂₁) * (U.u₁₁ * U.u₂₂ + U.u₁₂ * U.u₂₁) +
        (U.u₂₁ + U.u₁₁) * (U.u₁₁ * U.u₁₂ - U.u₂₁ * U.u₂₂)) * ξ 0 * ξ 1)
    simp only [AffinePlaneParams.forward_zero, AffinePlaneParams.forward_one,
      example1Vec_zero, example1Vec_one]; field_simp [hdet]; ring

/-- `U.paperXiVec a b ξ 1` (`main.tex:891–926`) equals
`-U.invLinear (example1Vec a b (U.forward ξ)) 1`. -/
theorem paperXiVec_one_eq_neg_invLinear_one {𝕜 : Type*} [Field 𝕜] (U : AffinePlaneParams 𝕜)
    (hdet : U.det ≠ 0) (a b : 𝕜) (ξ : Fin 2 → 𝕜) :
    U.paperXiVec a b ξ 1 = -U.invLinear (example1Vec a b (U.forward ξ)) 1 := by
  rw [invLinear_example1Vec_forward U hdet, AffinePlaneParams.trueXiVec_one, neg_neg]

/-- Counterexample showing `paperXiVec` (`main.tex` Eq. 54) fails to match
`U.invLinear (example1Vec a b (U.forward ξ))` even for `U = ⟨0, 1, 0, 0, 0, 1⟩`, `a = b = 1`. -/
theorem paperXiVec_ne_true_transformed_example1 :
    let U : AffinePlaneParams ℂ := ⟨0, 1, 0, 0, 0, 1⟩
    U.det ≠ 0 ∧ ∃ ξ : Fin 2 → ℂ,
      U.paperXiVec 1 1 ξ ≠ U.invLinear (example1Vec 1 1 (U.forward ξ)) := by
  intro U; have hdet : U.det ≠ 0 := by norm_num [U]
  refine ⟨hdet, 0, fun heq ↦ ?_⟩; have h1 := congr_fun heq 1
  rw [paperXiVec_one_eq_neg_invLinear_one U hdet] at h1
  have hR : U.invLinear (example1Vec 1 1 (U.forward 0)) 1 = 1 := by
    simp only [AffinePlaneParams.invLinear_one, AffinePlaneParams.forward_zero,
      AffinePlaneParams.forward_one, example1Vec_zero, example1Vec_one]; norm_num [U]
  rw [hR] at h1; norm_num at h1

private theorem hasDerivAt_invLinear_row (U : AffinePlaneParams ℂ) (ξ : ℝ → Fin 2 → ℂ)
    (v : Fin 2 → ℂ) (t : ℝ) (c₀ c₁ : ℂ)
    (h0 : HasDerivAt (fun τ ↦ U.forward (ξ τ) 0) (v 0) t)
    (h1 : HasDerivAt (fun τ ↦ U.forward (ξ τ) 1) (v 1) t) :
    HasDerivAt (fun τ ↦ U.det⁻¹ * (c₀ * (U.forward (ξ τ) 0 - U.u₁₀) +
        c₁ * (U.forward (ξ τ) 1 - U.u₂₀))) (U.det⁻¹ * (c₀ * v 0 + c₁ * v 1)) t :=
  (((h0.sub_const U.u₁₀).const_mul c₀).add ((h1.sub_const U.u₂₀).const_mul c₁)).const_mul U.det⁻¹

/-- Pointwise derivative equivalence under an invertible affine transformation `U.forward`. -/
theorem hasDerivAt_forward_iff_invLinear (U : AffinePlaneParams ℂ) (hdet : U.det ≠ 0)
    (ξ : ℝ → Fin 2 → ℂ) (v : Fin 2 → ℂ) (t : ℝ) :
    HasDerivAt (fun τ ↦ U.forward (ξ τ)) v t ↔ HasDerivAt ξ (U.invLinear v) t := by
  rw [hasDerivAt_pi, hasDerivAt_pi, Fin.forall_fin_two, Fin.forall_fin_two]; constructor
  · rintro ⟨h0, h1⟩; refine ⟨?_, ?_⟩
    · rw [show (fun τ ↦ ξ τ 0) = fun τ ↦ U.det⁻¹ * (U.u₂₂ * (U.forward (ξ τ) 0 - U.u₁₀) +
          (-U.u₁₂) * (U.forward (ξ τ) 1 - U.u₂₀)) from funext fun τ ↦ by
        have h := (congr_fun (trueInv_forward U hdet (ξ τ)) 0).symm
        rw [AffinePlaneParams.trueInv_zero] at h; rw [h]; ring]
      exact (hasDerivAt_invLinear_row U ξ v t U.u₂₂ (-U.u₁₂) h0 h1).congr_deriv
        (by simp only [AffinePlaneParams.invLinear_zero]; ring)
    · rw [show (fun τ ↦ ξ τ 1) = fun τ ↦ U.det⁻¹ * ((-U.u₂₁) * (U.forward (ξ τ) 0 - U.u₁₀) +
          U.u₁₁ * (U.forward (ξ τ) 1 - U.u₂₀)) from
        funext fun τ ↦ (congr_fun (trueInv_forward U hdet (ξ τ)) 1).symm]
      exact hasDerivAt_invLinear_row U ξ v t (-U.u₂₁) U.u₁₁ h0 h1
  · rintro ⟨h0, h1⟩; refine ⟨?_, ?_⟩
    · simp only [AffinePlaneParams.forward_zero]
      refine (((h0.const_mul U.u₁₁).const_add U.u₁₀).add (h1.const_mul U.u₁₂)).congr_deriv ?_
      simp only [AffinePlaneParams.invLinear_zero, AffinePlaneParams.invLinear_one]
      field_simp [hdet]; simp only [AffinePlaneParams.det_def]; ring
    · simp only [AffinePlaneParams.forward_one]
      refine (((h0.const_mul U.u₂₁).const_add U.u₂₀).add (h1.const_mul U.u₂₂)).congr_deriv ?_
      simp only [AffinePlaneParams.invLinear_zero, AffinePlaneParams.invLinear_one]
      field_simp [hdet]; simp only [AffinePlaneParams.det_def]; ring

/-- General affine ODE conjugation equivalence for any `F : (Fin 2 → ℂ) → Fin 2 → ℂ`. -/
theorem affine_forward_odeOn_iff (U : AffinePlaneParams ℂ) (hdet : U.det ≠ 0)
    (F : (Fin 2 → ℂ) → (Fin 2 → ℂ)) (ξ : ℝ → Fin 2 → ℂ) (s : Set ℝ) :
    (∀ t ∈ s, HasDerivAt (fun τ ↦ U.forward (ξ τ)) (F (U.forward (ξ t))) t) ↔
      ∀ t ∈ s, HasDerivAt ξ (U.invLinear (F (U.forward (ξ t)))) t :=
  forall₂_congr fun t _ ↦ hasDerivAt_forward_iff_invLinear U hdet ξ (F (U.forward (ξ t))) t

/-- Affine ODE equivalence for **Example 1** (`main.tex` Eq. 54, via `U.trueXiVec`). -/
theorem isExample1SolOn_affine_iff (U : AffinePlaneParams ℂ) (hdet : U.det ≠ 0)
    (a b : ℂ) (ξ : ℝ → Fin 2 → ℂ) (s : Set ℝ) :
    IsExample1SolOn a b (fun τ ↦ U.forward (ξ τ)) s ↔
      ∀ t ∈ s, HasDerivAt ξ (U.trueXiVec a b (ξ t)) t :=
  forall₂_congr fun t _ ↦ by
    rw [hasDerivAt_forward_iff_invLinear U hdet, invLinear_example1Vec_forward U hdet]

/-- Affine ODE equivalence for **Example 2** (`main.tex` lines 935–936). -/
theorem isExample2SolOn_affine_iff (U : AffinePlaneParams ℂ) (hdet : U.det ≠ 0)
    (a b : ℂ) (ξ : ℝ → Fin 2 → ℂ) (s : Set ℝ) :
    IsExample2SolOn a b (fun τ ↦ U.forward (ξ τ)) s ↔
      ∀ t ∈ s, HasDerivAt ξ (U.invLinear (example2Vec a b (U.forward (ξ t)))) t := by
  simp only [isExample2SolOn_iff, affine_forward_odeOn_iff U hdet]

/-- Affine ODE equivalence for **Example 3** (`main.tex` lines 935–936). -/
theorem isExample3SolOn_affine_iff (U : AffinePlaneParams ℂ) (hdet : U.det ≠ 0)
    (a b : ℂ) (ξ : ℝ → Fin 2 → ℂ) (s : Set ℝ) :
    IsExample3SolOn a b (fun τ ↦ U.forward (ξ τ)) s ↔
      ∀ t ∈ s, HasDerivAt ξ (U.invLinear (example3Vec a b (U.forward (ξ t)))) t := by
  simp only [isExample3SolOn_iff, affine_forward_odeOn_iff U hdet]

/-- Affine ODE equivalence for **Example 4** (`main.tex` lines 935–936). -/
theorem isExample4SolOn_affine_iff (U : AffinePlaneParams ℂ) (hdet : U.det ≠ 0)
    (a b : ℂ) (ξ : ℝ → Fin 2 → ℂ) (s : Set ℝ) :
    IsExample4SolOn a b (fun τ ↦ U.forward (ξ τ)) s ↔
      ∀ t ∈ s, HasDerivAt ξ (U.invLinear (example4Vec a b (U.forward (ξ t)))) t := by
  simp only [isExample4SolOn_iff, affine_forward_odeOn_iff U hdet]

@[simp] theorem coeffA1_zero_of_origin {𝕜 : Type*} [Field 𝕜] (U : AffinePlaneParams 𝕜)
    (hu₁₀ : U.u₁₀ = 0) (hu₂₀ : U.u₂₀ = 0) (b : 𝕜) : U.coeffA1 0 b = 0 := by
  change U.det⁻¹ * ((U.u₂₂ - U.u₁₂) * (0 - 4 * b * U.u₁₀ * U.u₂₀) +
    b * (U.u₂₂ + U.u₁₂) * (U.u₁₀ ^ 2 - U.u₂₀ ^ 2)) = 0; simp [hu₁₀, hu₂₀]
@[simp] theorem coeffA2_zero_of_origin {𝕜 : Type*} [Field 𝕜] (U : AffinePlaneParams 𝕜)
    (hu₁₀ : U.u₁₀ = 0) (hu₂₀ : U.u₂₀ = 0) (b : 𝕜) : U.coeffA2 0 b = 0 := by
  change U.det⁻¹ * ((U.u₂₁ - U.u₁₁) * (0 - 4 * b * U.u₁₀ * U.u₂₀) +
    b * (U.u₂₁ + U.u₁₁) * (U.u₁₀ ^ 2 - U.u₂₀ ^ 2)) = 0; simp [hu₁₀, hu₂₀]
@[simp] theorem coeffB1_zero_of_origin {𝕜 : Type*} [Field 𝕜] (U : AffinePlaneParams 𝕜)
    (hu₁₀ : U.u₁₀ = 0) (hu₂₀ : U.u₂₀ = 0) (b u₁n u₂n : 𝕜) : U.coeffB1 b u₁n u₂n = 0 := by
  change 2 * b * U.det⁻¹ * (2 * (U.u₁₂ - U.u₂₂) * (U.u₁₀ * u₂n + U.u₂₀ * u₁n) +
    (U.u₂₂ + U.u₁₂) * (U.u₁₀ * u₁n - U.u₂₀ * u₂n)) = 0; simp [hu₁₀, hu₂₀]
@[simp] theorem coeffB2_zero_of_origin {𝕜 : Type*} [Field 𝕜] (U : AffinePlaneParams 𝕜)
    (hu₁₀ : U.u₁₀ = 0) (hu₂₀ : U.u₂₀ = 0) (b u₁n u₂n : 𝕜) : U.coeffB2 b u₁n u₂n = 0 := by
  change 2 * b * U.det⁻¹ * (2 * (U.u₁₁ - U.u₂₁) * (U.u₁₀ * u₂n + U.u₂₀ * u₁n) +
    (U.u₂₁ + U.u₁₁) * (U.u₁₀ * u₁n - U.u₂₀ * u₂n)) = 0; simp [hu₁₀, hu₂₀]

/-- Homogeneous degree-`2` scaling of `U.trueXiVec 0 b` when `U.u₁₀ = U.u₂₀ = 0`. -/
theorem trueXiVec_zero_smul {𝕜 : Type*} [Field 𝕜] (U : AffinePlaneParams 𝕜)
    (hu₁₀ : U.u₁₀ = 0) (hu₂₀ : U.u₂₀ = 0) (b c : 𝕜) (ξ : Fin 2 → 𝕜) :
    U.trueXiVec 0 b (c • ξ) = c ^ (2 : ℤ) • U.trueXiVec 0 b ξ := by
  rw [zpow_two]; ext i; revert i; rw [Fin.forall_fin_two]; constructor
  · simp only [AffinePlaneParams.trueXiVec_zero, Pi.smul_apply, smul_eq_mul]
    change U.coeffA1 0 b + U.coeffB1 b U.u₁₁ U.u₂₁ * (c * ξ 0) +
      U.coeffB1 b U.u₁₂ U.u₂₂ * (c * ξ 1) + U.coeffC1 b U.u₁₁ U.u₂₁ * (c * ξ 0) ^ 2 +
      U.coeffC1 b U.u₁₂ U.u₂₂ * (c * ξ 1) ^ 2 + U.coeffC13 b * (c * ξ 0) * (c * ξ 1) =
      c * c * (U.coeffA1 0 b + U.coeffB1 b U.u₁₁ U.u₂₁ * ξ 0 +
        U.coeffB1 b U.u₁₂ U.u₂₂ * ξ 1 + U.coeffC1 b U.u₁₁ U.u₂₁ * ξ 0 ^ 2 +
        U.coeffC1 b U.u₁₂ U.u₂₂ * ξ 1 ^ 2 + U.coeffC13 b * ξ 0 * ξ 1)
    rw [coeffA1_zero_of_origin U hu₁₀ hu₂₀, coeffB1_zero_of_origin U hu₁₀ hu₂₀,
      coeffB1_zero_of_origin U hu₁₀ hu₂₀]; ring
  · simp only [AffinePlaneParams.trueXiVec_one, Pi.smul_apply, smul_eq_mul]
    change -(U.coeffA2 0 b + U.coeffB2 b U.u₁₁ U.u₂₁ * (c * ξ 0) +
      U.coeffB2 b U.u₁₂ U.u₂₂ * (c * ξ 1) + U.coeffC2 b U.u₁₁ U.u₂₁ * (c * ξ 0) ^ 2 +
      U.coeffC2 b U.u₁₂ U.u₂₂ * (c * ξ 1) ^ 2 + U.coeffC23 b * (c * ξ 0) * (c * ξ 1)) =
      c * c * -(U.coeffA2 0 b + U.coeffB2 b U.u₁₁ U.u₂₁ * ξ 0 +
        U.coeffB2 b U.u₁₂ U.u₂₂ * ξ 1 + U.coeffC2 b U.u₁₁ U.u₂₁ * ξ 0 ^ 2 +
        U.coeffC2 b U.u₁₂ U.u₂₂ * ξ 1 ^ 2 + U.coeffC23 b * ξ 0 * ξ 1)
    rw [coeffA2_zero_of_origin U hu₁₀ hu₂₀, coeffB2_zero_of_origin U hu₁₀ hu₂₀,
      coeffB2_zero_of_origin U hu₁₀ hu₂₀]; ring

end AffineVariants

/-! ### Subsection 4.2: Isochronous Scaling and Rational Periodicity (`main.tex` lines 942–996) -/

section IsochronousVariants

/-- Planar instantiation of `ODE.hasDerivAt_isochronousScaleInt` on `Fin 2 → ℂ`. -/
private lemma planar_hasDerivAt_isochronousScaleInt {α : ℂ} (hα : α ≠ 0) {m : ℤ} (hm : m ≠ 1)
    {x : ℂ → Fin 2 → ℂ} {f : (Fin 2 → ℂ) → (Fin 2 → ℂ)} {t : ℝ}
    (hf_hom : ∀ (c : ℂ) (v : Fin 2 → ℂ), c ≠ 0 → f (c • v) = c ^ m • f v)
    (hx : HasDerivAt x (f (x (ODE.expTimeMap α t))) (ODE.expTimeMap α t)) :
    HasDerivAt (ODE.isochronousScaleInt α m x) ((α / ((m : ℂ) - 1)) •
      ODE.isochronousScaleInt α m x t + f (ODE.isochronousScaleInt α m x t)) t :=
  ODE.hasDerivAt_isochronousScaleInt hα hm hf_hom hx
/-- Planar instantiation of `ODE.hasDerivAt_isochronousScaleRat` on `Fin 2 → ℂ`. -/
private lemma planar_hasDerivAt_isochronousScaleRat {α : ℂ} (hα : α ≠ 0) {p : ℚ} (hp : p ≠ 1)
    {U : Set (Fin 2 → ℂ)} {x : ℂ → Fin 2 → ℂ} {f : (Fin 2 → ℂ) → (Fin 2 → ℂ)} {t : ℝ}
    (hf_hom : ∀ (c : ℂ) (v : Fin 2 → ℂ),
      c ∈ Complex.slitPlane → v ∈ U → f (c • v) = c ^ (p : ℂ) • f v)
    (hx_mem : x (ODE.expTimeMap α t) ∈ U) (ht_im : |(α * (t : ℂ) / ((p : ℂ) - 1)).im| < Real.pi)
    (hx : HasDerivAt x (f (x (ODE.expTimeMap α t))) (ODE.expTimeMap α t)) :
    HasDerivAt (ODE.isochronousScale α (p : ℂ) x) ((α / ((p : ℂ) - 1)) •
      ODE.isochronousScale α (p : ℂ) x t + f (ODE.isochronousScale α (p : ℂ) x t)) t :=
  ODE.hasDerivAt_isochronousScaleRat hα hp hf_hom hx_mem ht_im hx
/-- Planar instantiation of `ODE.isochronousScale_periodic` on `Fin 2 → ℂ`. -/
private lemma planar_isochronousScale_periodic {ω : ℝ} (hω : ω ≠ 0) {p : ℚ} (hp : p ≠ 1)
    (x : ℂ → Fin 2 → ℂ) : 0 < |((p - 1).num : ℝ)| * (2 * Real.pi / |ω|) ∧
      Function.Periodic (ODE.expTimeMap (Complex.I * (ω : ℂ)))
        (|((p - 1).num : ℝ)| * (2 * Real.pi / |ω|)) ∧
      Function.Periodic (fun t : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ) / ((p : ℂ) - 1)))
        (|((p - 1).num : ℝ)| * (2 * Real.pi / |ω|)) ∧
      Function.Periodic (ODE.isochronousScale (Complex.I * (ω : ℂ)) (p : ℂ) x)
        (|((p - 1).num : ℝ)| * (2 * Real.pi / |ω|)) :=
  ODE.isochronousScale_periodic hω hp x
/-- Planar instantiation of `ODE.isochronousScaleInt_periodic` on `Fin 2 → ℂ`. -/
private lemma planar_isochronousScaleInt_periodic {ω : ℝ} (hω : ω ≠ 0) {m : ℤ} (hm : m ≠ 1)
    (x : ℂ → Fin 2 → ℂ) : 0 < |(m - 1 : ℝ)| * (2 * Real.pi / |ω|) ∧
      Function.Periodic (ODE.expTimeMap (Complex.I * (ω : ℂ)))
        (|(m - 1 : ℝ)| * (2 * Real.pi / |ω|)) ∧
      Function.Periodic (fun t : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ) / ((m : ℂ) - 1)))
        (|(m - 1 : ℝ)| * (2 * Real.pi / |ω|)) ∧
      Function.Periodic (ODE.isochronousScaleInt (Complex.I * (ω : ℂ)) m x)
        (|(m - 1 : ℝ)| * (2 * Real.pi / |ω|)) :=
  ODE.isochronousScaleInt_periodic hω hm x
/-- **Example 1** with `a = 0` is homogeneous of degree `m = 2`. -/
theorem example1Vec_zero_hom {𝕜 : Type*} [Field 𝕜] (b c : 𝕜) (x : Fin 2 → 𝕜) :
    example1Vec 0 b (c • x) = c ^ (2 : ℤ) • example1Vec 0 b x := by
  rw [zpow_two]; ext i; revert i; rw [Fin.forall_fin_two]; constructor <;> simp <;> ring
/-- **Example 2** with `a = 0` is homogeneous of degree `m = 2`. -/
theorem example2Vec_zero_hom {𝕜 : Type*} [Field 𝕜] (b c : 𝕜) (x : Fin 2 → 𝕜) :
    example2Vec 0 b (c • x) = c ^ (2 : ℤ) • example2Vec 0 b x := by
  rw [zpow_two]; ext i; revert i; rw [Fin.forall_fin_two]; constructor <;> simp <;> ring
/-- **Example 3** with `a = 0` is homogeneous of degree `m = 4`. -/
theorem example3Vec_zero_hom {𝕜 : Type*} [Field 𝕜] (b c : 𝕜) (x : Fin 2 → 𝕜) :
    example3Vec 0 b (c • x) = c ^ (4 : ℤ) • example3Vec 0 b x := by
  rw [show (4 : ℤ) = (4 : ℕ) from rfl, zpow_natCast]
  ext i; revert i; rw [Fin.forall_fin_two]; constructor <;> simp <;> ring
/-- **Example 4** with `a = 0` is homogeneous of degree `m = 3`. -/
theorem example4Vec_zero_hom {𝕜 : Type*} [Field 𝕜] (b c : 𝕜) (x : Fin 2 → 𝕜) :
    example4Vec 0 b (c • x) = c ^ (3 : ℤ) • example4Vec 0 b x := by
  rw [show (3 : ℤ) = (3 : ℕ) from rfl, zpow_natCast]
  ext i; revert i; rw [Fin.forall_fin_two]; constructor <;> simp <;> ring
/-- Linear affine conjugation (`U.u₁₀ = U.u₂₀ = 0`) preserves integer homogeneity degree `m`. -/
theorem affine_conj_hom {𝕜 : Type*} [Field 𝕜] (U : AffinePlaneParams 𝕜) (hu₁₀ : U.u₁₀ = 0)
    (hu₂₀ : U.u₂₀ = 0) {F : (Fin 2 → 𝕜) → (Fin 2 → 𝕜)} {m : ℤ}
    (hF : ∀ (c : 𝕜) (v : Fin 2 → 𝕜), c ≠ 0 → F (c • v) = c ^ m • F v)
    (c : 𝕜) (ξ : Fin 2 → 𝕜) (hc : c ≠ 0) :
    U.invLinear (F (U.forward (c • ξ))) = c ^ m • U.invLinear (F (U.forward ξ)) := by
  rw [forward_smul_of_origin U hu₁₀ hu₂₀, hF c (U.forward ξ) hc, invLinear_smul]
/-- Linear-plus-homogeneous decomposition of **Example 3** when `U.u₁₀ = U.u₂₀ = 0`. -/
theorem invLinear_example3Vec_forward_of_origin {𝕜 : Type*} [Field 𝕜] (U : AffinePlaneParams 𝕜)
    (hdet : U.det ≠ 0) (hu₁₀ : U.u₁₀ = 0) (hu₂₀ : U.u₂₀ = 0) (a b : 𝕜) (ξ : Fin 2 → 𝕜) :
    U.invLinear (example3Vec a b (U.forward ξ)) =
      a • ξ + U.invLinear (example3Vec 0 b (U.forward ξ)) := by
  have hs : example3Vec a b (U.forward ξ) = a • U.forward ξ + example3Vec 0 b (U.forward ξ) := by
    ext i; revert i; rw [Fin.forall_fin_two]; constructor <;> simp <;> ring
  rw [hs, invLinear_add, invLinear_smul, invLinear_forward_of_origin U hdet hu₁₀ hu₂₀]
/-- Linear-plus-homogeneous decomposition of **Example 4** when `U.u₁₀ = U.u₂₀ = 0`. -/
theorem invLinear_example4Vec_forward_of_origin {𝕜 : Type*} [Field 𝕜] (U : AffinePlaneParams 𝕜)
    (hdet : U.det ≠ 0) (hu₁₀ : U.u₁₀ = 0) (hu₂₀ : U.u₂₀ = 0) (a b : 𝕜) (ξ : Fin 2 → 𝕜) :
    U.invLinear (example4Vec a b (U.forward ξ)) =
      a • ξ + U.invLinear (example4Vec 0 b (U.forward ξ)) := by
  have hs : example4Vec a b (U.forward ξ) = a • U.forward ξ + example4Vec 0 b (U.forward ξ) := by
    ext i; revert i; rw [Fin.forall_fin_two]; constructor <;> simp <;> ring
  rw [hs, invLinear_add, invLinear_smul, invLinear_forward_of_origin U hdet hu₁₀ hu₂₀]
/-- Isochronous ODE theorem for **Example 1** (`p = 2`). -/
theorem example1_isochronous_ode {α b : ℂ} (hα : α ≠ 0) {x : ℂ → Fin 2 → ℂ} {t : ℝ}
    (hx : HasDerivAt x (example1Vec 0 b (x (ODE.expTimeMap α t))) (ODE.expTimeMap α t)) :
    HasDerivAt (ODE.isochronousScaleInt α 2 x) (α • ODE.isochronousScaleInt α 2 x t +
      example1Vec 0 b (ODE.isochronousScaleInt α 2 x t)) t := by
  have hd := planar_hasDerivAt_isochronousScaleInt hα (by decide : (2 : ℤ) ≠ 1)
    (fun c v _ ↦ example1Vec_zero_hom b c v) hx
  rwa [show α / (((2 : ℤ) : ℂ) - 1) = α by norm_num] at hd
/-- Isochronous `(2 * π / |ω|)`-periodicity for **Example 1** (`p = 2`). -/
theorem example1_isochronous_periodic {ω : ℝ} (hω : ω ≠ 0) (x : ℂ → Fin 2 → ℂ) :
    Function.Periodic (ODE.isochronousScaleInt (Complex.I * (ω : ℂ)) 2 x) (2 * Real.pi / |ω|) := by
  have hp := (planar_isochronousScaleInt_periodic hω (by decide : (2 : ℤ) ≠ 1) x).2.2.2
  rwa [show |(((2 : ℤ) : ℝ) - 1)| * (2 * Real.pi / |ω|) = 2 * Real.pi / |ω| by norm_num] at hp
/-- Isochronous ODE theorem for **Example 2** (`p = 2`). -/
theorem example2_isochronous_ode {α b : ℂ} (hα : α ≠ 0) {x : ℂ → Fin 2 → ℂ} {t : ℝ}
    (hx : HasDerivAt x (example2Vec 0 b (x (ODE.expTimeMap α t))) (ODE.expTimeMap α t)) :
    HasDerivAt (ODE.isochronousScaleInt α 2 x) (α • ODE.isochronousScaleInt α 2 x t +
      example2Vec 0 b (ODE.isochronousScaleInt α 2 x t)) t := by
  have hd := planar_hasDerivAt_isochronousScaleInt hα (by decide : (2 : ℤ) ≠ 1)
    (fun c v _ ↦ example2Vec_zero_hom b c v) hx
  rwa [show α / (((2 : ℤ) : ℂ) - 1) = α by norm_num] at hd
/-- Isochronous `(2 * π / |ω|)`-periodicity for **Example 2** (`p = 2`). -/
theorem example2_isochronous_periodic {ω : ℝ} (hω : ω ≠ 0) (x : ℂ → Fin 2 → ℂ) :
    Function.Periodic (ODE.isochronousScaleInt (Complex.I * (ω : ℂ)) 2 x) (2 * Real.pi / |ω|) :=
  example1_isochronous_periodic hω x
/-- Isochronous ODE theorem for **Example 3** (`p = 4`), solving literal `IsExample3SolOn a b`. -/
theorem example3_isochronous_ode {a b : ℂ} (ha : a ≠ 0) {x : ℂ → Fin 2 → ℂ} {s : Set ℝ}
    (hx : ∀ t ∈ s, HasDerivAt x (example3Vec 0 b (x (ODE.expTimeMap (3 * a) t)))
      (ODE.expTimeMap (3 * a) t)) :
    IsExample3SolOn a b (ODE.isochronousScaleInt (3 * a) 4 x) s := by
  intro t ht
  have hd := planar_hasDerivAt_isochronousScaleInt (mul_ne_zero (by norm_num) ha)
    (by decide : (4 : ℤ) ≠ 1) (fun c v _ ↦ example3Vec_zero_hom b c v) (hx t ht)
  refine hd.congr_deriv ?_; ext i; revert i; rw [Fin.forall_fin_two]; constructor <;> simp <;> ring
/-- Isochronous `(3 * (2 * π / |ω|))`-periodicity for **Example 3** (`p = 4`). -/
theorem example3_isochronous_periodic {a : ℂ} {ω : ℝ} (hω : ω ≠ 0)
    (ha : 3 * a = Complex.I * (ω : ℂ)) (x : ℂ → Fin 2 → ℂ) :
    Function.Periodic (ODE.isochronousScaleInt (3 * a) 4 x) (3 * (2 * Real.pi / |ω|)) := by
  rw [ha]; have hp := (planar_isochronousScaleInt_periodic hω (by decide : (4 : ℤ) ≠ 1) x).2.2.2
  rwa [show |(((4 : ℤ) : ℝ) - 1)| * (2 * Real.pi / |ω|) = 3 * (2 * Real.pi / |ω|) by norm_num] at hp
/-- Isochronous ODE theorem for **Example 4** (`p = 3`), solving literal `IsExample4SolOn a b`. -/
theorem example4_isochronous_ode {a b : ℂ} (ha : a ≠ 0) {x : ℂ → Fin 2 → ℂ} {s : Set ℝ}
    (hx : ∀ t ∈ s, HasDerivAt x (example4Vec 0 b (x (ODE.expTimeMap (2 * a) t)))
      (ODE.expTimeMap (2 * a) t)) :
    IsExample4SolOn a b (ODE.isochronousScaleInt (2 * a) 3 x) s := by
  intro t ht
  have hd := planar_hasDerivAt_isochronousScaleInt (mul_ne_zero (by norm_num) ha)
    (by decide : (3 : ℤ) ≠ 1) (fun c v _ ↦ example4Vec_zero_hom b c v) (hx t ht)
  refine hd.congr_deriv ?_; ext i; revert i; rw [Fin.forall_fin_two]; constructor <;> simp <;> ring
/-- Isochronous `(2 * (2 * π / |ω|))`-periodicity for **Example 4** (`p = 3`). -/
theorem example4_isochronous_periodic {a : ℂ} {ω : ℝ} (hω : ω ≠ 0)
    (ha : 2 * a = Complex.I * (ω : ℂ)) (x : ℂ → Fin 2 → ℂ) :
    Function.Periodic (ODE.isochronousScaleInt (2 * a) 3 x) (2 * (2 * Real.pi / |ω|)) := by
  rw [ha]; have hp := (planar_isochronousScaleInt_periodic hω (by decide : (3 : ℤ) ≠ 1) x).2.2.2
  rwa [show |(((3 : ℤ) : ℝ) - 1)| * (2 * Real.pi / |ω|) = 2 * (2 * Real.pi / |ω|) by norm_num] at hp
/-- Isochronous ODE theorem for the origin-fixing affine generalization of **Example 1**. -/
theorem affine_example1_isochronous_ode (U : AffinePlaneParams ℂ) (hu₁₀ : U.u₁₀ = 0)
    (hu₂₀ : U.u₂₀ = 0) {α b : ℂ} (hα : α ≠ 0) {ξ : ℂ → Fin 2 → ℂ} {t : ℝ}
    (hξ : HasDerivAt ξ (U.trueXiVec 0 b (ξ (ODE.expTimeMap α t))) (ODE.expTimeMap α t)) :
    HasDerivAt (ODE.isochronousScaleInt α 2 ξ) (α • ODE.isochronousScaleInt α 2 ξ t +
      U.trueXiVec 0 b (ODE.isochronousScaleInt α 2 ξ t)) t := by
  have hd := planar_hasDerivAt_isochronousScaleInt hα (by decide : (2 : ℤ) ≠ 1)
    (fun c v _ ↦ trueXiVec_zero_smul U hu₁₀ hu₂₀ b c v) hξ
  rwa [show α / (((2 : ℤ) : ℂ) - 1) = α by norm_num] at hd
/-- Isochronous ODE theorem for the origin-fixing affine generalization of **Example 2**. -/
theorem affine_example2_isochronous_ode (U : AffinePlaneParams ℂ) (hu₁₀ : U.u₁₀ = 0)
    (hu₂₀ : U.u₂₀ = 0) {α b : ℂ} (hα : α ≠ 0) {ξ : ℂ → Fin 2 → ℂ} {t : ℝ}
    (hξ : HasDerivAt ξ (U.invLinear (example2Vec 0 b (U.forward (ξ (ODE.expTimeMap α t)))))
      (ODE.expTimeMap α t)) :
    HasDerivAt (ODE.isochronousScaleInt α 2 ξ) (α • ODE.isochronousScaleInt α 2 ξ t +
      U.invLinear (example2Vec 0 b (U.forward (ODE.isochronousScaleInt α 2 ξ t)))) t := by
  have hd := planar_hasDerivAt_isochronousScaleInt
    (f := fun v ↦ U.invLinear (example2Vec 0 b (U.forward v))) hα (by decide : (2 : ℤ) ≠ 1)
    (affine_conj_hom U hu₁₀ hu₂₀ (fun c v _ ↦ example2Vec_zero_hom b c v)) hξ
  rwa [show α / (((2 : ℤ) : ℂ) - 1) = α by norm_num] at hd
/-- Isochronous ODE theorem for the origin-fixing affine generalization of **Example 3**. -/
theorem affine_example3_isochronous_ode (U : AffinePlaneParams ℂ) (hdet : U.det ≠ 0)
    (hu₁₀ : U.u₁₀ = 0) (hu₂₀ : U.u₂₀ = 0) {a b : ℂ} (ha : a ≠ 0) {ξ : ℂ → Fin 2 → ℂ}
    {s : Set ℝ}
    (hξ : ∀ t ∈ s, HasDerivAt ξ (U.invLinear (example3Vec 0 b
      (U.forward (ξ (ODE.expTimeMap (3 * a) t))))) (ODE.expTimeMap (3 * a) t)) :
    IsExample3SolOn a b (fun t ↦ U.forward (ODE.isochronousScaleInt (3 * a) 4 ξ t)) s := by
  rw [isExample3SolOn_affine_iff U hdet]; intro t ht
  have hd := planar_hasDerivAt_isochronousScaleInt
    (f := fun v ↦ U.invLinear (example3Vec 0 b (U.forward v))) (mul_ne_zero (by norm_num) ha)
    (by decide : (4 : ℤ) ≠ 1) (affine_conj_hom U hu₁₀ hu₂₀ (fun c v _ ↦ example3Vec_zero_hom b c v))
    (hξ t ht)
  rwa [show (3 * a) / (((4 : ℤ) : ℂ) - 1) = a by norm_num,
    ← invLinear_example3Vec_forward_of_origin U hdet hu₁₀ hu₂₀] at hd
/-- Isochronous ODE theorem for the origin-fixing affine generalization of **Example 4**. -/
theorem affine_example4_isochronous_ode (U : AffinePlaneParams ℂ) (hdet : U.det ≠ 0)
    (hu₁₀ : U.u₁₀ = 0) (hu₂₀ : U.u₂₀ = 0) {a b : ℂ} (ha : a ≠ 0) {ξ : ℂ → Fin 2 → ℂ}
    {s : Set ℝ}
    (hξ : ∀ t ∈ s, HasDerivAt ξ (U.invLinear (example4Vec 0 b
      (U.forward (ξ (ODE.expTimeMap (2 * a) t))))) (ODE.expTimeMap (2 * a) t)) :
    IsExample4SolOn a b (fun t ↦ U.forward (ODE.isochronousScaleInt (2 * a) 3 ξ t)) s := by
  rw [isExample4SolOn_affine_iff U hdet]; intro t ht
  have hd := planar_hasDerivAt_isochronousScaleInt
    (f := fun v ↦ U.invLinear (example4Vec 0 b (U.forward v))) (mul_ne_zero (by norm_num) ha)
    (by decide : (3 : ℤ) ≠ 1) (affine_conj_hom U hu₁₀ hu₂₀ (fun c v _ ↦ example4Vec_zero_hom b c v))
    (hξ t ht)
  rwa [show (2 * a) / (((3 : ℤ) : ℂ) - 1) = a by norm_num,
    ← invLinear_example4Vec_forward_of_origin U hdet hu₁₀ hu₂₀] at hd

end IsochronousVariants

/-! ### Subsection 4.3: Covariant Real Planar 2-Vector Systems (`main.tex` lines 1000–1048) -/

section PlanarVectorCovariant

theorem planeVecToComplex_complexToPlaneVec (z : ℂ) :
    planeVecToComplex (complexToPlaneVec z) = z := by cases z; rfl
theorem complexToPlaneVec_planeVecToComplex (r : PlaneVec) :
    complexToPlaneVec (planeVecToComplex r) = r := by ext i; fin_cases i <;> rfl
theorem complexToPlaneVec_add (z w : ℂ) :
    complexToPlaneVec (z + w) = complexToPlaneVec z + complexToPlaneVec w := by
  ext i; fin_cases i <;> rfl
theorem complexToPlaneVec_sub (z w : ℂ) :
    complexToPlaneVec (z - w) = complexToPlaneVec z - complexToPlaneVec w := by
  ext i; fin_cases i <;> rfl
theorem complexToPlaneVec_smul (c : ℝ) (z : ℂ) :
    complexToPlaneVec (c • z) = c • complexToPlaneVec z := by
  ext i; fin_cases i <;> simp [Complex.real_smul]
private theorem complexToPlaneVec_ofReal_mul (c : ℝ) (z : ℂ) :
    complexToPlaneVec ((c : ℂ) * z) = c • complexToPlaneVec z := by
  rw [← Complex.real_smul, complexToPlaneVec_smul]
/-- Real linear isometry equivalence `ℂ ≃ₗᵢ[ℝ] PlaneVec` induced by `complexToPlaneVec`. -/
@[expose] def complexToPlaneVecEquiv : ℂ ≃ₗᵢ[ℝ] PlaneVec where
  toFun := complexToPlaneVec; invFun := planeVecToComplex
  left_inv := planeVecToComplex_complexToPlaneVec; right_inv := complexToPlaneVec_planeVecToComplex
  map_add' := complexToPlaneVec_add; map_smul' := complexToPlaneVec_smul
  norm_map' z := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; change √(‖z.re‖ ^ 2 + ‖z.im‖ ^ 2) = ‖z‖
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, sq, sq,
      ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg z)]
/-- `HasDerivAt` transport between `x : ℝ → ℂ` and `fun τ ↦ complexToPlaneVec (x τ)`. -/
theorem hasDerivAt_complexToPlaneVec_iff (x : ℝ → ℂ) (v : ℂ) (t : ℝ) :
    HasDerivAt (fun τ ↦ complexToPlaneVec (x τ)) (complexToPlaneVec v) t ↔ HasDerivAt x v t := by
  let e : ℂ ≃L[ℝ] PlaneVec := complexToPlaneVecEquiv.toContinuousLinearEquiv
  constructor
  · intro hx
    have h := (e.symm.toContinuousLinearMap.hasFDerivAt
      (x := complexToPlaneVec (x t))).comp_hasDerivAt t hx
    rwa [show (⇑(e.symm : PlaneVec →L[ℝ] ℂ) ∘ fun τ ↦ complexToPlaneVec (x τ)) = x from
        funext fun τ ↦ planeVecToComplex_complexToPlaneVec (x τ),
      show (e.symm : PlaneVec →L[ℝ] ℂ) (complexToPlaneVec v) = v from
        planeVecToComplex_complexToPlaneVec v] at h
  · intro hx; exact (e.toContinuousLinearMap.hasFDerivAt (x := x t)).comp_hasDerivAt t hx
/-- `HasDerivAt` transport for `Fin 2 → ℂ` trajectories into `Fin 2 → PlaneVec`. -/
theorem hasDerivAt_pi_complexToPlaneVec_iff (x : ℝ → Fin 2 → ℂ) (v : Fin 2 → ℂ) (t : ℝ) :
    HasDerivAt (fun τ n ↦ complexToPlaneVec (x τ n)) (complexToPlaneVec ∘ v) t ↔
      HasDerivAt x v t := by
  rw [hasDerivAt_pi, hasDerivAt_pi]
  exact forall_congr' fun n ↦ hasDerivAt_complexToPlaneVec_iff (fun τ ↦ x τ n) (v n) t
private theorem planeVec_inner_eq (u v : PlaneVec) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
private theorem isPlanarSolOn_iff (F : (Fin 2 → ℂ) → (Fin 2 → ℂ))
    (G : (Fin 2 → PlaneVec) → (Fin 2 → PlaneVec))
    (hFG : ∀ (x : Fin 2 → ℂ) (n : Fin 2), complexToPlaneVec (F x n) = G (complexToPlaneVec ∘ x) n)
    (x : ℝ → Fin 2 → ℂ) (s : Set ℝ) :
    (∀ t ∈ s, HasDerivAt x (F (x t)) t) ↔
      ∀ t ∈ s, HasDerivAt (fun τ n ↦ complexToPlaneVec (x τ n))
        (G (fun n ↦ complexToPlaneVec (x t n))) t := by
  refine forall₂_congr fun t _ ↦ ?_
  rw [← hasDerivAt_pi_complexToPlaneVec_iff,
    show (complexToPlaneVec ∘ F (x t)) = G (fun n ↦ complexToPlaneVec (x t n)) from
      funext fun n ↦ hFG (x t) n]
/-- Fundamental identity: `complexToPlaneVec (b * u * v) = planarTriple (conjPlaneVec b) ...`. -/
theorem complexToPlaneVec_mul_triple (b u v : ℂ) :
    complexToPlaneVec (b * u * v) =
      planarTriple (conjPlaneVec b) (complexToPlaneVec u) (complexToPlaneVec v) := by
  ext i; fin_cases i <;>
    simp [planarTriple_def, planeVec_inner_eq, Complex.mul_re, Complex.mul_im] <;> ring
/-- Full `O(2)`-equivariance (covariance) of `planarTriple` under `Q : PlaneVec ≃ₗᵢ[ℝ] PlaneVec`. -/
theorem planarTriple_equivariant (Q : PlaneVec ≃ₗᵢ[ℝ] PlaneVec) (b u v : PlaneVec) :
    Q (planarTriple b u v) = planarTriple (Q b) (Q u) (Q v) := by
  simp only [planarTriple_def, map_sub, map_add, map_smul, LinearIsometryEquiv.inner_map_map]
/-- Expresses `planarEx1Vec` (`main.tex` Eq. 69) directly in terms of `planarTriple`. -/
theorem planarEx1Vec_eq_planarTriple (a b : PlaneVec) (r : Fin 2 → PlaneVec) :
    planarEx1Vec a b r =
      ![a + planarTriple b (r 0) (r 0) - (4 : ℝ) • planarTriple b (r 0) (r 1) -
          planarTriple b (r 1) (r 1),
        a + planarTriple b (r 1) (r 1) - (4 : ℝ) • planarTriple b (r 0) (r 1) -
          planarTriple b (r 0) (r 0)] := by
  funext n; revert n; rw [Fin.forall_fin_two]; constructor <;>
    · ext i; fin_cases i <;> simp [planarTriple_def, planeVec_inner_eq] <;> ring
/-- Algebraic correspondence between **Example 1** (`example1Vec`) and `planarEx1Vec`. -/
theorem complexToPlaneVec_example1Vec (a b : ℂ) (x : Fin 2 → ℂ) (n : Fin 2) :
    complexToPlaneVec (example1Vec a b x n) =
      planarEx1Vec (complexToPlaneVec a) (conjPlaneVec b) (complexToPlaneVec ∘ x) n := by
  rw [planarEx1Vec_eq_planarTriple]; revert n; rw [Fin.forall_fin_two]; constructor
  · rw [show example1Vec a b x 0 = a + b * x 0 * x 0 - (4 : ℝ) • (b * x 0 * x 1) -
        b * x 1 * x 1 by simp [Complex.real_smul]; ring]
    simp only [Matrix.cons_val_zero, Function.comp_apply, complexToPlaneVec_sub,
      complexToPlaneVec_add, complexToPlaneVec_smul, complexToPlaneVec_mul_triple]
  · rw [show example1Vec a b x 1 = a + b * x 1 * x 1 - (4 : ℝ) • (b * x 0 * x 1) -
        b * x 0 * x 0 by simp [Complex.real_smul]; ring]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Function.comp_apply,
      complexToPlaneVec_sub, complexToPlaneVec_add, complexToPlaneVec_smul,
      complexToPlaneVec_mul_triple]
/-- Exact ODE equivalence between **Example 1** (`IsExample1SolOn`) and `planarEx1Vec`. -/
theorem isExample1SolOn_iff_planar (a b : ℂ) (x : ℝ → Fin 2 → ℂ) (s : Set ℝ) :
    IsExample1SolOn a b x s ↔
      ∀ t ∈ s, HasDerivAt (fun τ n ↦ complexToPlaneVec (x τ n))
        (planarEx1Vec (complexToPlaneVec a) (conjPlaneVec b)
          (fun n ↦ complexToPlaneVec (x t n))) t :=
  isPlanarSolOn_iff _ _ (complexToPlaneVec_example1Vec a b) x s
/-- Full `O(2)`-covariance of `planarEx1Vec`. -/
theorem planarEx1Vec_equivariant (Q : PlaneVec ≃ₗᵢ[ℝ] PlaneVec) (a b : PlaneVec)
    (r : Fin 2 → PlaneVec) (n : Fin 2) :
    Q (planarEx1Vec a b r n) = planarEx1Vec (Q a) (Q b) (Q ∘ r) n := by
  rw [planarEx1Vec_eq_planarTriple, planarEx1Vec_eq_planarTriple]
  revert n; rw [Fin.forall_fin_two]; constructor <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Function.comp_apply,
      map_sub, map_add, map_smul, planarTriple_equivariant]
/-- Covariant planar 2-vector right-hand side for **Example 2** (`main.tex:1040–1042`). -/
@[expose] def planarEx2Vec (a b : PlaneVec) (r : Fin 2 → PlaneVec) : Fin 2 → PlaneVec :=
  ![a + planarTriple b (r 0) (r 0) + (7 : ℝ) • planarTriple b (r 0) (r 1) +
      planarTriple b (r 1) (r 1),
    a + (7 : ℝ) • planarTriple b (r 0) (r 0) + (4 : ℝ) • planarTriple b (r 0) (r 1) -
      (2 : ℝ) • planarTriple b (r 1) (r 1)]
@[simp] theorem planarEx2Vec_zero (a b : PlaneVec) (r : Fin 2 → PlaneVec) :
    planarEx2Vec a b r 0 = a + planarTriple b (r 0) (r 0) +
      (7 : ℝ) • planarTriple b (r 0) (r 1) + planarTriple b (r 1) (r 1) := rfl
@[simp] theorem planarEx2Vec_one (a b : PlaneVec) (r : Fin 2 → PlaneVec) :
    planarEx2Vec a b r 1 = a + (7 : ℝ) • planarTriple b (r 0) (r 0) +
      (4 : ℝ) • planarTriple b (r 0) (r 1) - (2 : ℝ) • planarTriple b (r 1) (r 1) := rfl
/-- Algebraic correspondence between **Example 2** (`example2Vec`) and `planarEx2Vec`. -/
theorem complexToPlaneVec_example2Vec (a b : ℂ) (x : Fin 2 → ℂ) (n : Fin 2) :
    complexToPlaneVec (example2Vec a b x n) =
      planarEx2Vec (complexToPlaneVec a) (conjPlaneVec b) (complexToPlaneVec ∘ x) n := by
  revert n; rw [Fin.forall_fin_two]; constructor
  · rw [show example2Vec a b x 0 = a + b * x 0 * x 0 + (7 : ℝ) • (b * x 0 * x 1) +
        b * x 1 * x 1 by simp [Complex.real_smul]; ring]
    simp only [planarEx2Vec_zero, Function.comp_apply, complexToPlaneVec_add,
      complexToPlaneVec_smul, complexToPlaneVec_mul_triple]
  · rw [show example2Vec a b x 1 = a + (7 : ℝ) • (b * x 0 * x 0) + (4 : ℝ) • (b * x 0 * x 1) -
        (2 : ℝ) • (b * x 1 * x 1) by simp [Complex.real_smul]; ring]
    simp only [planarEx2Vec_one, Function.comp_apply, complexToPlaneVec_sub,
      complexToPlaneVec_add, complexToPlaneVec_smul, complexToPlaneVec_mul_triple]
/-- Exact ODE equivalence between **Example 2** (`IsExample2SolOn`) and `planarEx2Vec`. -/
theorem isExample2SolOn_iff_planar (a b : ℂ) (x : ℝ → Fin 2 → ℂ) (s : Set ℝ) :
    IsExample2SolOn a b x s ↔
      ∀ t ∈ s, HasDerivAt (fun τ n ↦ complexToPlaneVec (x τ n))
        (planarEx2Vec (complexToPlaneVec a) (conjPlaneVec b)
          (fun n ↦ complexToPlaneVec (x t n))) t :=
  isPlanarSolOn_iff _ _ (complexToPlaneVec_example2Vec a b) x s
/-- Full `O(2)`-covariance of `planarEx2Vec`. -/
theorem planarEx2Vec_equivariant (Q : PlaneVec ≃ₗᵢ[ℝ] PlaneVec) (a b : PlaneVec)
    (r : Fin 2 → PlaneVec) (n : Fin 2) :
    Q (planarEx2Vec a b r n) = planarEx2Vec (Q a) (Q b) (Q ∘ r) n := by
  revert n; rw [Fin.forall_fin_two]; constructor <;>
    simp only [planarEx2Vec_zero, planarEx2Vec_one, Function.comp_apply, map_sub, map_add,
      map_smul, planarTriple_equivariant]
/-- Covariant planar 2-vector right-hand side for **Example 3** (`main.tex:1042–1047`). -/
@[expose] def planarEx3Vec (a : ℝ) (b : PlaneVec) (r : Fin 2 → PlaneVec) : Fin 2 → PlaneVec :=
  fun n ↦ a • r n - planarTriple b (planarTriple b (planarTriple b (r 0) (r 1)) (r 0)) (r n)
@[simp] theorem planarEx3Vec_apply (a : ℝ) (b : PlaneVec) (r : Fin 2 → PlaneVec) (n : Fin 2) :
    planarEx3Vec a b r n =
      a • r n - planarTriple b (planarTriple b (planarTriple b (r 0) (r 1)) (r 0)) (r n) := rfl
private theorem planarTriple_cube_eq (b₀ : ℂ) (x : Fin 2 → ℂ) (n : Fin 2) :
    planarTriple (conjPlaneVec b₀) (planarTriple (conjPlaneVec b₀)
        (planarTriple (conjPlaneVec b₀) (complexToPlaneVec (x 0)) (complexToPlaneVec (x 1)))
        (complexToPlaneVec (x 0))) (complexToPlaneVec (x n)) =
      complexToPlaneVec (b₀ ^ 3 * x 0 ^ 2 * x 1 * x n) := by
  rw [← complexToPlaneVec_mul_triple, ← complexToPlaneVec_mul_triple,
    ← complexToPlaneVec_mul_triple]; congr 1; ring
/-- Algebraic correspondence between **Example 3** (`example3Vec (a : ℂ) (b₀ ^ 3)`) and
`planarEx3Vec a (conjPlaneVec b₀)`. -/
theorem complexToPlaneVec_example3Vec (a : ℝ) (b₀ : ℂ) (x : Fin 2 → ℂ) (n : Fin 2) :
    complexToPlaneVec (example3Vec (a : ℂ) (b₀ ^ 3) x n) =
      planarEx3Vec a (conjPlaneVec b₀) (complexToPlaneVec ∘ x) n := by
  have hex : example3Vec (a : ℂ) (b₀ ^ 3) x n = (a : ℂ) * x n - b₀ ^ 3 * x 0 ^ 2 * x 1 * x n := by
    revert n; rw [Fin.forall_fin_two]; constructor <;> simp <;> ring
  rw [hex, complexToPlaneVec_sub, complexToPlaneVec_ofReal_mul, ← planarTriple_cube_eq b₀ x n]; rfl
/-- Exact ODE equivalence between **Example 3** (`IsExample3SolOn (a : ℂ) (b₀ ^ 3)`) and
`planarEx3Vec a (conjPlaneVec b₀)`. -/
theorem isExample3SolOn_iff_planar (a : ℝ) (b₀ : ℂ) (x : ℝ → Fin 2 → ℂ) (s : Set ℝ) :
    IsExample3SolOn (a : ℂ) (b₀ ^ 3) x s ↔
      ∀ t ∈ s, HasDerivAt (fun τ n ↦ complexToPlaneVec (x τ n))
        (planarEx3Vec a (conjPlaneVec b₀) (fun n ↦ complexToPlaneVec (x t n))) t :=
  isPlanarSolOn_iff _ _ (complexToPlaneVec_example3Vec a b₀) x s
/-- Full `O(2)`-covariance of `planarEx3Vec`. -/
theorem planarEx3Vec_equivariant (Q : PlaneVec ≃ₗᵢ[ℝ] PlaneVec) (a : ℝ) (b : PlaneVec)
    (r : Fin 2 → PlaneVec) (n : Fin 2) :
    Q (planarEx3Vec a b r n) = planarEx3Vec a (Q b) (Q ∘ r) n := by
  simp only [planarEx3Vec_apply, Function.comp_apply, map_sub, map_smul, planarTriple_equivariant]
/-- Covariant planar 2-vector right-hand side for **Example 4** (`main.tex:1042–1047`). -/
@[expose] def planarEx4Vec (a : ℝ) (b : PlaneVec) (r : Fin 2 → PlaneVec) : Fin 2 → PlaneVec :=
  fun n ↦ a • r n + planarTriple b (planarTriple b (r 0) (r 0 + (2 : ℝ) • r 1)) (r n)
@[simp] theorem planarEx4Vec_apply (a : ℝ) (b : PlaneVec) (r : Fin 2 → PlaneVec) (n : Fin 2) :
    planarEx4Vec a b r n =
      a • r n + planarTriple b (planarTriple b (r 0) (r 0 + (2 : ℝ) • r 1)) (r n) := rfl
private theorem planarTriple_sq_eq (b₀ : ℂ) (x : Fin 2 → ℂ) (n : Fin 2) :
    planarTriple (conjPlaneVec b₀) (planarTriple (conjPlaneVec b₀) (complexToPlaneVec (x 0))
        (complexToPlaneVec (x 0) + (2 : ℝ) • complexToPlaneVec (x 1)))
        (complexToPlaneVec (x n)) =
      complexToPlaneVec (b₀ ^ 2 * x 0 * (x 0 + 2 * x 1) * x n) := by
  have hlin : complexToPlaneVec (x 0) + (2 : ℝ) • complexToPlaneVec (x 1) =
      complexToPlaneVec (x 0 + 2 * x 1) := by
    rw [← complexToPlaneVec_ofReal_mul, ← complexToPlaneVec_add]; norm_num
  rw [hlin, ← complexToPlaneVec_mul_triple, ← complexToPlaneVec_mul_triple]; congr 1; ring
/-- Algebraic correspondence between **Example 4** (`example4Vec (a : ℂ) (b₀ ^ 2)`) and
`planarEx4Vec a (conjPlaneVec b₀)`. -/
theorem complexToPlaneVec_example4Vec (a : ℝ) (b₀ : ℂ) (x : Fin 2 → ℂ) (n : Fin 2) :
    complexToPlaneVec (example4Vec (a : ℂ) (b₀ ^ 2) x n) =
      planarEx4Vec a (conjPlaneVec b₀) (complexToPlaneVec ∘ x) n := by
  have hex : example4Vec (a : ℂ) (b₀ ^ 2) x n =
      (a : ℂ) * x n + b₀ ^ 2 * x 0 * (x 0 + 2 * x 1) * x n := by
    revert n; rw [Fin.forall_fin_two]; constructor <;> simp <;> ring
  rw [hex, complexToPlaneVec_add, complexToPlaneVec_ofReal_mul, ← planarTriple_sq_eq b₀ x n]; rfl
/-- Exact ODE equivalence between **Example 4** (`IsExample4SolOn (a : ℂ) (b₀ ^ 2)`) and
`planarEx4Vec a (conjPlaneVec b₀)`. -/
theorem isExample4SolOn_iff_planar (a : ℝ) (b₀ : ℂ) (x : ℝ → Fin 2 → ℂ) (s : Set ℝ) :
    IsExample4SolOn (a : ℂ) (b₀ ^ 2) x s ↔
      ∀ t ∈ s, HasDerivAt (fun τ n ↦ complexToPlaneVec (x τ n))
        (planarEx4Vec a (conjPlaneVec b₀) (fun n ↦ complexToPlaneVec (x t n))) t :=
  isPlanarSolOn_iff _ _ (complexToPlaneVec_example4Vec a b₀) x s
/-- Full `O(2)`-covariance of `planarEx4Vec`. -/
theorem planarEx4Vec_equivariant (Q : PlaneVec ≃ₗᵢ[ℝ] PlaneVec) (a : ℝ) (b : PlaneVec)
    (r : Fin 2 → PlaneVec) (n : Fin 2) :
    Q (planarEx4Vec a b r n) = planarEx4Vec a (Q b) (Q ∘ r) n := by
  simp only [planarEx4Vec_apply, Function.comp_apply, map_add, map_smul, planarTriple_equivariant]
/-- Quarter-turn `90°` counterclockwise rotation on `PlaneVec`. -/
@[expose] def rot90 (r : PlaneVec) : PlaneVec := WithLp.toLp 2 ![-r 1, r 0]
@[simp] theorem rot90_zero (r : PlaneVec) : rot90 r 0 = -r 1 := rfl
@[simp] theorem rot90_one (r : PlaneVec) : rot90 r 1 = r 0 := rfl
/-- Complex multiplication `a * z` in planar vector coordinates. -/
theorem complexToPlaneVec_mul (a z : ℂ) :
    complexToPlaneVec (a * z) =
      a.re • complexToPlaneVec z + a.im • rot90 (complexToPlaneVec z) := by
  ext i; fin_cases i <;> simp [Complex.mul_re, Complex.mul_im]; ring
/-- General complex-`a` planar vector right-hand side for **Example 3**. -/
@[expose] def planarEx3ComplexVec (a : ℂ) (b : PlaneVec) (r : Fin 2 → PlaneVec) : Fin 2 →
  PlaneVec :=
  fun n ↦ a.re • r n + a.im • rot90 (r n) -
    planarTriple b (planarTriple b (planarTriple b (r 0) (r 1)) (r 0)) (r n)
@[simp] theorem planarEx3ComplexVec_apply (a : ℂ) (b : PlaneVec) (r : Fin 2 →
  PlaneVec) (n : Fin 2) :
    planarEx3ComplexVec a b r n = a.re • r n + a.im • rot90 (r n) -
      planarTriple b (planarTriple b (planarTriple b (r 0) (r 1)) (r 0)) (r n) := rfl
/-- Exact ODE equivalence between **Example 3** (`IsExample3SolOn a (b₀ ^ 3)`) for general
complex `a : ℂ` and `planarEx3ComplexVec a (conjPlaneVec b₀)`. -/
theorem isExample3SolOn_iff_planarComplex (a b₀ : ℂ) (x : ℝ → Fin 2 → ℂ) (s : Set ℝ) :
    IsExample3SolOn a (b₀ ^ 3) x s ↔
      ∀ t ∈ s, HasDerivAt (fun τ n ↦ complexToPlaneVec (x τ n))
        (planarEx3ComplexVec a (conjPlaneVec b₀) (fun n ↦ complexToPlaneVec (x t n))) t := by
  refine isPlanarSolOn_iff _ _ (fun y n ↦ ?_) x s
  have hex : example3Vec a (b₀ ^ 3) y n = a * y n - b₀ ^ 3 * y 0 ^ 2 * y 1 * y n := by
    revert n; rw [Fin.forall_fin_two]; constructor <;> simp <;> ring
  rw [hex, complexToPlaneVec_sub, complexToPlaneVec_mul, ← planarTriple_cube_eq b₀ y n]; rfl
/-- General complex-`a` planar vector right-hand side for **Example 4**. -/
@[expose] def planarEx4ComplexVec (a : ℂ) (b : PlaneVec) (r : Fin 2 → PlaneVec) : Fin 2 →
  PlaneVec :=
  fun n ↦ a.re • r n + a.im • rot90 (r n) +
    planarTriple b (planarTriple b (r 0) (r 0 + (2 : ℝ) • r 1)) (r n)
@[simp] theorem planarEx4ComplexVec_apply (a : ℂ) (b : PlaneVec) (r : Fin 2 →
  PlaneVec) (n : Fin 2) :
    planarEx4ComplexVec a b r n = a.re • r n + a.im • rot90 (r n) +
      planarTriple b (planarTriple b (r 0) (r 0 + (2 : ℝ) • r 1)) (r n) := rfl
/-- Exact ODE equivalence between **Example 4** (`IsExample4SolOn a (b₀ ^ 2)`) for general
complex `a : ℂ` and `planarEx4ComplexVec a (conjPlaneVec b₀)`. -/
theorem isExample4SolOn_iff_planarComplex (a b₀ : ℂ) (x : ℝ → Fin 2 → ℂ) (s : Set ℝ) :
    IsExample4SolOn a (b₀ ^ 2) x s ↔
      ∀ t ∈ s, HasDerivAt (fun τ n ↦ complexToPlaneVec (x τ n))
        (planarEx4ComplexVec a (conjPlaneVec b₀) (fun n ↦ complexToPlaneVec (x t n))) t := by
  refine isPlanarSolOn_iff _ _ (fun y n ↦ ?_) x s
  have hex : example4Vec a (b₀ ^ 2) y n = a * y n + b₀ ^ 2 * y 0 * (y 0 + 2 * y 1) * y n := by
    revert n; rw [Fin.forall_fin_two]; constructor <;> simp <;> ring
  rw [hex, complexToPlaneVec_add, complexToPlaneVec_mul, ← planarTriple_sq_eq b₀ y n]; rfl

end PlanarVectorCovariant

/-! ### Unconditional Non-Degenerate Witness for Subsections 4.1, 4.2, and 4.3 -/

private def reflectSwapPlaneVec : PlaneVec ≃ₗᵢ[ℝ] PlaneVec where
  toFun r := WithLp.toLp 2 ![r 1, r 0]; invFun r := WithLp.toLp 2 ![r 1, r 0]
  left_inv r := by ext i; fin_cases i <;> rfl
  right_inv r := by ext i; fin_cases i <;> rfl
  map_add' r s := by ext i; fin_cases i <;> rfl
  map_smul' c r := by ext i; fin_cases i <;> rfl
  norm_map' r := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [add_comm]

/-- Unconditional non-degenerate witness inhabiting Subsections 4.1, 4.2, and 4.3. -/
theorem nonvacuity_section4_variants :
    (∃ (U : AffinePlaneParams ℂ) (a b : ℂ) (ξ : Fin 2 → ℂ),
      U.det ≠ 0 ∧ U.u₁₂ ≠ 0 ∧ U.trueInv (U.forward ξ) = ξ ∧
        U.invLinear (example1Vec a b (U.forward ξ)) = U.trueXiVec a b ξ ∧
        U.trueXiVec a b ξ 0 ≠ 0) ∧
    (∃ (b : ℂ) (w : ℝ → Fin 2 → ℂ),
      b ≠ 0 ∧ w 0 = ![1, 1] ∧
        (∀ t : ℝ, HasDerivAt w (Complex.I • w t + example1Vec 0 b (w t)) t) ∧
        Function.Periodic w (2 * Real.pi)) ∧
    (∃ (Q : PlaneVec ≃ₗᵢ[ℝ] PlaneVec) (a : ℝ) (b₀ : ℂ) (x : Fin 2 → ℂ),
      Q (WithLp.toLp 2 ![1, 0]) ≠ WithLp.toLp 2 ![1, 0] ∧
        Q (planarEx1Vec (complexToPlaneVec a) (conjPlaneVec b₀) (complexToPlaneVec ∘ x) 0) =
          planarEx1Vec (Q (complexToPlaneVec a)) (Q (conjPlaneVec b₀))
            (Q ∘ complexToPlaneVec ∘ x) 0 ∧
        Q (planarEx3Vec a (conjPlaneVec b₀) (complexToPlaneVec ∘ x) 0) =
          planarEx3Vec a (Q (conjPlaneVec b₀)) (Q ∘ complexToPlaneVec ∘ x) 0) := by
  refine ⟨⟨⟨1, 2, 1, -1, 1, 1⟩, 1, 1, ![2, 1], by norm_num, by norm_num,
      trueInv_forward _ (by norm_num) _, invLinear_example1Vec_forward _ (by norm_num) 1 1 _, ?_⟩,
    ?_, ?_⟩
  · rw [← invLinear_example1Vec_forward ⟨1, 2, 1, -1, 1, 1⟩ (by norm_num) 1 1 ![2, 1]]
    simp only [AffinePlaneParams.invLinear_zero, AffinePlaneParams.forward_zero,
      AffinePlaneParams.forward_one, example1Vec_zero, example1Vec_one]; norm_num
  · let b : ℂ := (1 / 16 : ℂ) * Complex.I
    let x : ℂ → Fin 2 → ℂ := fun τ ↦ ![ODE.riccatiBaseTrajectory 1 τ, ODE.riccatiBaseTrajectory 1 τ]
    let w : ℝ → Fin 2 → ℂ := ODE.isochronousScaleInt (Complex.I * (1 : ℂ)) 2 x
    refine ⟨b, w, by simp [b], ?_, ?_, ?_⟩
    · ext i; revert i; rw [Fin.forall_fin_two]; constructor <;>
        · change (Complex.exp (Complex.I * (1 : ℝ) * (0 : ℝ) / ((2 : ℤ) - 1))) •
            (1 + (1 / 4 : ℂ) * Complex.I * (1 : ℝ) * ODE.expTimeMap (Complex.I * (1 : ℝ)) 0)⁻¹ = 1
          rw [ODE.expTimeMap_zero]; norm_num
    · intro t
      have hI1 : Complex.I * (1 : ℂ) ≠ 0 := by simp
      have hden : 1 + (1 / 4 : ℂ) * Complex.I * (1 : ℝ) *
          ODE.expTimeMap (Complex.I * (1 : ℂ)) t ≠ 0 := by
        rw [ODE.expTimeMap_apply, show 1 + (1 / 4 : ℂ) * Complex.I * (1 : ℝ) *
            ((Complex.exp (Complex.I * (1 : ℂ) * (t : ℂ)) - 1) / (Complex.I * (1 : ℂ))) =
            ((3 / 4 : ℝ) : ℂ) + ((1 / 4 : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I) by
          rw [show Complex.I * (1 : ℂ) * (t : ℂ) = (t : ℂ) * Complex.I by ring]
          push_cast; field_simp [hI1]; ring]
        intro h0; have hre := congrArg Complex.re h0
        rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
          sub_zero, Complex.exp_ofReal_mul_I_re, Complex.ofReal_re, Complex.zero_re] at hre
        linarith [Real.neg_one_le_cos t]
      have hlin : HasDerivAt (fun τ : ℂ ↦ 1 + (1 / 4 : ℂ) * Complex.I * (1 : ℝ) * τ)
          ((1 / 4 : ℂ) * Complex.I * (1 : ℝ)) (ODE.expTimeMap (Complex.I * (1 : ℂ)) t) := by
        simpa using ((hasDerivAt_id (ODE.expTimeMap (Complex.I * (1 : ℂ)) t)).const_mul
          ((1 / 4 : ℂ) * Complex.I * (1 : ℝ))).const_add 1
      have hric : HasDerivAt (ODE.riccatiBaseTrajectory 1) (-(1 / 4 : ℂ) * Complex.I *
          ODE.riccatiBaseTrajectory 1 (ODE.expTimeMap (Complex.I * (1 : ℂ)) t) ^ 2)
          (ODE.expTimeMap (Complex.I * (1 : ℂ)) t) :=
        (hlin.inv hden).congr_deriv (by
          change -((1 / 4 : ℂ) * Complex.I * (1 : ℝ)) /
              (1 + (1 / 4 : ℂ) * Complex.I * (1 : ℝ) *
                ODE.expTimeMap (Complex.I * (1 : ℂ)) t) ^ 2 =
            -(1 / 4 : ℂ) * Complex.I *
              ((1 + (1 / 4 : ℂ) * Complex.I * (1 : ℝ) *
                ODE.expTimeMap (Complex.I * (1 : ℂ)) t)⁻¹) ^ 2
          push_cast; simp only [mul_one, inv_pow]; ring)
      have hx : HasDerivAt x (example1Vec 0 b (x (ODE.expTimeMap (Complex.I * (1 : ℂ)) t)))
          (ODE.expTimeMap (Complex.I * (1 : ℂ)) t) := by
        rw [hasDerivAt_pi]; intro i
        have hric' : HasDerivAt (fun τ ↦ x τ i) (-(1 / 4 : ℂ) * Complex.I *
            ODE.riccatiBaseTrajectory 1 (ODE.expTimeMap (Complex.I * (1 : ℂ)) t) ^ 2)
            (ODE.expTimeMap (Complex.I * (1 : ℂ)) t) := by
          fin_cases i <;> exact hric
        refine hric'.congr_deriv ?_; fin_cases i <;> simp [x, b] <;> ring
      simpa only [w, mul_one] using example1_isochronous_ode hI1 hx
    · have hp := example1_isochronous_periodic one_ne_zero x; rwa [abs_one, div_one] at hp
  · refine ⟨reflectSwapPlaneVec, 1, 1 + Complex.I, ![2, 1], ?_,
      planarEx1Vec_equivariant reflectSwapPlaneVec _ _ _ 0,
      planarEx3Vec_equivariant reflectSwapPlaneVec _ _ _ 0⟩
    intro heq; have h0 := congr_fun (congr_arg WithLp.ofLp heq) 0
    norm_num [reflectSwapPlaneVec] at h0

end Papers.arxiv_1904_02151

end

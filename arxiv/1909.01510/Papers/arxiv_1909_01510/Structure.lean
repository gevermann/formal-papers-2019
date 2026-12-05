module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhuohui Zhang, "Intertwining Operator for
   $Sp(4,\mathbb{R})$ and Orthogonal Polynomials", arXiv:1909.01510 (arXiv:1909.01510v1),
   https://arxiv.org/abs/1909.01510v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.Lie.UniversalEnveloping
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.SymplecticGroup
public import TauCeti.Algebra.Lie.Sl2.Embedding
public import TauCeti.Algebra.Lie.Symplectic.Basic
public import TauCeti.Algebra.Lie.Symplectic.Cartan
public import TauCeti.Algebra.Lie.Symplectic.Coordinates
public import TauCeti.Algebra.Lie.Symplectic.Killing
public import TauCeti.Algebra.Lie.UniversalEnveloping.Casimir
public import TauCeti.Geometry.Lie.Exponential.Matrix.Symplectic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Iwasawa
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Cartan
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Unitary
public import TauCeti.LinearAlgebra.Matrix.Realify

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import TauCeti.Algebra.Lie.Killing.Basic
import TauCeti.Analysis.Matrix.Triangular
import TauCeti.Geometry.Lie.Exponential.OneParameter
import TauCeti.LinearAlgebra.Matrix.Triangular
import TauCeti.Topology.Algebra.SymplecticGroup
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# Structure Theory, Root Systems, Cayley Transforms, and Weyl Group of $Sp(4,\mathbb{R})$

This module formalizes Section 2 (Subsections 2.1 and 2.2.1–2.2.3) of Zhuohui Zhang,
*Intertwining Operator for $Sp(4,\mathbb{R})$ and Orthogonal Polynomials* (`arXiv:1909.01510v1`).

## Main declarations

* `Papers.arxiv_1909_01510.symplecticFormJ`, `symplecticGroup_det_eq_one`: Zhang's matrix
  `[[0, 1], [-1, 0]]`, matching `Matrix.symplecticGroup (Fin 2) ℝ` and `sp (Fin 2) ℝ`.
* `Papers.arxiv_1909_01510.sp4H1`, `sp4H2`, `sp4X_a1`, `sp4X_a2`, `sp4X_a1a2`, `sp4X_2a1a2`,
  and `sp4ChevalleyBasis`: Chevalley basis of $\mathfrak{sp}(4,\mathbb{R})$ and
  $\mathfrak{sp}(4,\mathbb{C})$, simple roots/coroots, fundamental weights, and $\rho_{\mathbb{C}}$.
* `Papers.arxiv_1909_01510.sp4CartanInv` and `embedK`: Cartan involution and isomorphism
  $K = G^\theta \cong U(2)$, with Lie algebra generators `sp4U`.
* `Papers.arxiv_1909_01510.cayleyBeta2` and `cayley2Beta1Beta2`: commuting Cayley transforms
  connecting the four Cartan subalgebras of $Sp(4,\mathbb{R})$.
* `Papers.arxiv_1909_01510.wAlpha1`, `wAlpha2`, `w0Sp4` and `U(2)` preimages `wAlpha1U2`,
  `wAlpha2U2`, `w0U2`: simple Weyl reflections, Weyl actions, and nilpotent radical intersections.

## Source correspondence

* Section 2.1 (`Sp4.tex` lines 370–433): group/Lie algebra,
  Chevalley basis, Cartan involution, $K \cong U(2)$, and $U_0, U_1, U_2, U_3$.
* Section 2.2 (`Sp4.tex` lines 434–603): compact Cartan $\mathfrak{t}$, noncompact root vectors
  `(\ref{V1})–(\ref{V3})`, Cayley transforms `(\ref{CayleyOnCartanSubgroups})`, and Weyl group
  `(\ref{Sp4Weyl})`.

## Formalization Notes

None for Section 2.
-/

public section

noncomputable section

namespace Papers.arxiv_1909_01510

open Matrix LieAlgebra NormedSpace
open scoped Matrix.Norms.Operator

private theorem exp_smul_of_cube_eq_neg {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    [CompleteSpace R] (X : R) (hX : X ^ 3 = -X) (θ : ℝ) :
    NormedSpace.exp (θ • X) = (1 + X ^ 2) + Real.cos θ • (-X ^ 2) + Real.sin θ • X := by
  let f : ℝ → R := fun t ↦ (1 + X ^ 2) + Real.cos t • (-X ^ 2) + Real.sin t • X
  let g : ℝ → R := fun t ↦ NormedSpace.exp ((θ - t) • X) * f t
  have hf : ∀ t, HasDerivAt f (f t * X) t := fun t ↦ by
    have h1 : HasDerivAt (fun _ : ℝ ↦ (1 : R) + X ^ 2) 0 t := hasDerivAt_const t _
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.cos s • (-X ^ 2))
        ((-Real.sin t) • (-X ^ 2)) t := (Real.hasDerivAt_cos t).smul_const (-X ^ 2)
    have h3 : HasDerivAt (fun s : ℝ ↦ Real.sin s • X) (Real.cos t • X) t :=
      (Real.hasDerivAt_sin t).smul_const X
    convert (h1.add h2).add h3 using 1
    have hX3 : X ^ 2 * X = -X := by rw [← pow_succ, hX]
    simp only [f, add_mul, one_mul, smul_mul_assoc, neg_mul, hX3, neg_neg, zero_add]
    rw [← sq, neg_smul, smul_neg, neg_neg, add_neg_cancel, zero_add, add_comm]
  have hcomm : ∀ t, X * f t = f t * X := fun t ↦
    (((Commute.one_right X).add_right (Commute.pow_right rfl 2)).add_right
      (Commute.smul_right (Commute.pow_right rfl 2).neg_right _)).add_right
      (Commute.smul_right rfl _) |>.eq
  have hg : ∀ t, HasDerivAt g 0 t := fun t ↦ by
    have hu : HasDerivAt (HSub.hSub θ) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub θ
    have hexp : HasDerivAt (fun s ↦ NormedSpace.exp ((θ - s) • X))
        ((-1 : ℝ) • (NormedSpace.exp ((θ - t) • X) * X)) t :=
      (hasDerivAt_exp_smul_const X (θ - t)).scomp t hu
    have hsum : (-1 : ℝ) • (NormedSpace.exp ((θ - t) • X) * X) * f t +
        NormedSpace.exp ((θ - t) • X) * (f t * X) = 0 := by
      rw [neg_one_smul, neg_mul, mul_assoc, hcomm t, neg_add_cancel]
    exact (hexp.mul (hf t)).congr_deriv hsum
  have hconst := is_const_of_deriv_eq_zero (fun t ↦ (hg t).differentiableAt)
    (fun t ↦ (hg t).deriv) θ 0
  have hgθ : g θ = (1 + X ^ 2) + Real.cos θ • (-X ^ 2) + Real.sin θ • X := by
    simp [g, f, sub_self, zero_smul, NormedSpace.exp_zero, one_mul]
  have hg0 : g 0 = NormedSpace.exp (θ • X) := by
    simp [g, f, sub_zero, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero]
  rw [← hg0, ← hgθ, hconst]

private theorem matrix_exp_smul_of_cube_eq_neg {n 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [RCLike 𝕜] (X : Matrix n n 𝕜) (hX : X ^ 3 = -X) (θ : ℝ) :
    NormedSpace.exp (θ • X) = (1 + X ^ 2) + Real.cos θ • (-X ^ 2) + Real.sin θ • X :=
  exp_smul_of_cube_eq_neg X hX θ

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Section 2.1: The Symplectic Group, Chevalley Basis, and Root Data -/

/-- The `4 × 4` block skew-symmetric matrix `[[0, 1], [-1, 0]]` used to define `Sp(4, ℝ)`. -/
def symplecticFormJ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks 0 1 (-1) 0

/-- Zhang's symplectic form matrix is the negative of Mathlib's `Matrix.J`. -/
theorem symplecticFormJ_eq_neg_J : symplecticFormJ = -Matrix.J (Fin 2) ℝ := by
  simp [symplecticFormJ, Matrix.J, Matrix.fromBlocks_neg]

/-- A real `4 × 4` matrix preserves `symplecticFormJ` iff it lies in `Matrix.symplecticGroup`. -/
theorem mem_symplecticGroup_iff_zhang (g : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) :
    gᵀ * symplecticFormJ * g = symplecticFormJ ↔ g ∈ Matrix.symplecticGroup (Fin 2) ℝ := by
  rw [symplecticFormJ_eq_neg_J, SymplecticGroup.mem_iff']
  simp only [Matrix.mul_neg, Matrix.neg_mul, neg_inj]

/-- Every matrix in `Sp(4, ℝ)` has determinant `1`. -/
theorem symplecticGroup_det_eq_one (g : Matrix.symplecticGroup (Fin 2) ℝ) :
    (g : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ).det = 1 :=
  SymplecticGroup.det_eq_one g.2

/-- A real `4 × 4` matrix lies in `sp(4, ℝ)` iff
`Xᵀ * symplecticFormJ + symplecticFormJ * X = 0`. -/
theorem mem_sp_iff_zhang (X : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) :
    Xᵀ * symplecticFormJ + symplecticFormJ * X = 0 ↔
      X ∈ LieAlgebra.Symplectic.sp (Fin 2) ℝ := by
  rw [symplecticFormJ_eq_neg_J, LieAlgebra.Symplectic.mem_sp]
  simp only [Matrix.mul_neg, Matrix.neg_mul, ← neg_add, neg_eq_zero, add_eq_zero_iff_eq_neg]

/-- Cartan generator `H₁ = E₁₁ - E₃₃` in `sp(4, ℝ)`. -/
def sp4H1 : LieAlgebra.Symplectic.sp (Fin 2) ℝ :=
  ⟨Matrix.single (.inl 0) (.inl 0) 1 - Matrix.single (.inr 0) (.inr 0) 1,
    Matrix.single_inl_inl_sub_single_inr_inr_mem_sp 0 0⟩

/-- Cartan generator `H₂ = E₂₂ - E₄₄` in `sp(4, ℝ)`. -/
def sp4H2 : LieAlgebra.Symplectic.sp (Fin 2) ℝ :=
  ⟨Matrix.single (.inl 1) (.inl 1) 1 - Matrix.single (.inr 1) (.inr 1) 1,
    Matrix.single_inl_inl_sub_single_inr_inr_mem_sp 1 1⟩

/-- Simple root vector `X_{α₁} = E₁₂ - E₄₃` in `sp(4, ℝ)`. -/
def sp4X_a1 : LieAlgebra.Symplectic.sp (Fin 2) ℝ :=
  ⟨Matrix.single (.inl 0) (.inl 1) 1 - Matrix.single (.inr 1) (.inr 0) 1,
    Matrix.single_inl_inl_sub_single_inr_inr_mem_sp 0 1⟩

/-- Simple root vector `X_{α₂} = E₂₄` in `sp(4, ℝ)`. -/
def sp4X_a2 : LieAlgebra.Symplectic.sp (Fin 2) ℝ :=
  ⟨Matrix.single (.inl 1) (.inr 1) 1, Matrix.single_inl_inr_mem_sp 1⟩

/-- Positive root vector `X_{α₁ + α₂} = E₂₃ + E₁₄` in `sp(4, ℝ)`. -/
def sp4X_a1a2 : LieAlgebra.Symplectic.sp (Fin 2) ℝ :=
  ⟨Matrix.single (.inl 1) (.inr 0) 1 + Matrix.single (.inl 0) (.inr 1) 1,
    (Matrix.mem_symplecticLieAlgebra_iff _).mpr
      ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp,
       fun i j ↦ by simp, fun i j ↦ by simp⟩⟩

/-- Positive long root vector `X_{2α₁ + α₂} = E₁₃` in `sp(4, ℝ)`. -/
def sp4X_2a1a2 : LieAlgebra.Symplectic.sp (Fin 2) ℝ :=
  ⟨Matrix.single (.inl 0) (.inr 0) 1, Matrix.single_inl_inr_mem_sp 0⟩

/-- Transpose map on `sp(4, ℝ)` producing negative root vectors `X_{-α} = X_αᵀ`. -/
def spTranspose (X : LieAlgebra.Symplectic.sp (Fin 2) ℝ) :
    LieAlgebra.Symplectic.sp (Fin 2) ℝ :=
  ⟨(X : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)ᵀ,
    LieAlgebra.Symplectic.transpose_mem_sp X.2⟩

/-- Negative root vector `X_{-α₁} = X_{α₁}ᵀ`. -/
def sp4Xm_a1 : LieAlgebra.Symplectic.sp (Fin 2) ℝ := spTranspose sp4X_a1

/-- Negative root vector `X_{-α₂} = X_{α₂}ᵀ`. -/
def sp4Xm_a2 : LieAlgebra.Symplectic.sp (Fin 2) ℝ := spTranspose sp4X_a2

/-- Negative root vector `X_{-α₁-α₂} = X_{α₁+α₂}ᵀ`. -/
def sp4Xm_a1a2 : LieAlgebra.Symplectic.sp (Fin 2) ℝ := spTranspose sp4X_a1a2

/-- Negative root vector `X_{-2α₁-α₂} = X_{2α₁+α₂}ᵀ`. -/
def sp4Xm_2a1a2 : LieAlgebra.Symplectic.sp (Fin 2) ℝ := spTranspose sp4X_2a1a2

@[simp] theorem coe_sp4H1 : (sp4H1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) =
    Matrix.single (.inl 0) (.inl 0) 1 - Matrix.single (.inr 0) (.inr 0) 1 := (rfl)
@[simp] theorem coe_sp4H2 : (sp4H2 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) =
    Matrix.single (.inl 1) (.inl 1) 1 - Matrix.single (.inr 1) (.inr 1) 1 := (rfl)
@[simp] theorem coe_sp4X_a1 : (sp4X_a1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) =
    Matrix.single (.inl 0) (.inl 1) 1 - Matrix.single (.inr 1) (.inr 0) 1 := (rfl)
@[simp] theorem coe_sp4X_a2 : (sp4X_a2 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) =
    Matrix.single (.inl 1) (.inr 1) 1 := (rfl)
@[simp] theorem coe_sp4X_a1a2 : (sp4X_a1a2 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) =
    Matrix.single (.inl 1) (.inr 0) 1 + Matrix.single (.inl 0) (.inr 1) 1 := (rfl)
@[simp] theorem coe_sp4X_2a1a2 : (sp4X_2a1a2 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) =
    Matrix.single (.inl 0) (.inr 0) 1 := (rfl)
@[simp] theorem coe_spTranspose (X : LieAlgebra.Symplectic.sp (Fin 2) ℝ) :
    (spTranspose X : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) =
      (X : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)ᵀ := (rfl)
@[simp] theorem coe_sp4Xm_a1 : (sp4Xm_a1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) =
    Matrix.single (.inl 1) (.inl 0) 1 - Matrix.single (.inr 0) (.inr 1) 1 := by
  simp [sp4Xm_a1, Matrix.transpose_sub, Matrix.transpose_single]
@[simp] theorem coe_sp4Xm_a2 : (sp4Xm_a2 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) =
    Matrix.single (.inr 1) (.inl 1) 1 := by simp [sp4Xm_a2, Matrix.transpose_single]
@[simp] theorem coe_sp4Xm_a1a2 : (sp4Xm_a1a2 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) =
    Matrix.single (.inr 0) (.inl 1) 1 + Matrix.single (.inr 1) (.inl 0) 1 := by
  simp [sp4Xm_a1a2, Matrix.transpose_add, Matrix.transpose_single]
@[simp] theorem coe_sp4Xm_2a1a2 : (sp4Xm_2a1a2 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) =
    Matrix.single (.inr 0) (.inl 0) 1 := by simp [sp4Xm_2a1a2, Matrix.transpose_single]

/-- Inclusion of real symplectic Lie matrices into the complexified symplectic Lie algebra
`sp(4, ℂ)`. -/
def spRealToComplex :
    LieAlgebra.Symplectic.sp (Fin 2) ℝ →ₗ[ℝ] LieAlgebra.Symplectic.sp (Fin 2) ℂ where
  toFun X := ⟨(X : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ).map Complex.ofRealHom, by
    rw [LieAlgebra.Symplectic.mem_sp]
    have hX := (LieAlgebra.Symplectic.mem_sp
      (X : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)).mp X.2
    rw [← Matrix.transpose_map, ← Matrix.map_J _ (Complex.ofRealHom), ← Matrix.map_mul,
      ← Matrix.map_mul, ← Matrix.map_neg _ (map_neg Complex.ofRealHom), hX]⟩
  map_add' X Y := by ext i j; simp
  map_smul' c X := by ext i j; simp

@[simp] theorem coe_spRealToComplex (X : LieAlgebra.Symplectic.sp (Fin 2) ℝ) :
    (spRealToComplex X : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) =
      (X : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ).map Complex.ofReal := (rfl)

@[simp] theorem spRealToComplex_lie (X Y : LieAlgebra.Symplectic.sp (Fin 2) ℝ) :
    spRealToComplex ⁅X, Y⁆ = ⁅spRealToComplex X, spRealToComplex Y⁆ := by
  apply Subtype.ext
  ext i j
  simp [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket,
    Matrix.sub_apply, Matrix.mul_apply]

/-- Reindexing equivalence between `Fin 10` and
`TauCeti.LieAlgebra.Symplectic.RootEntryIndex (Fin 2)` matching Zhang's Chevalley ordering. -/
def rootEntryEquivFin10 :
    Fin 10 ≃ TauCeti.LieAlgebra.Symplectic.RootEntryIndex (Fin 2) where
  toFun := ![.inl (0, 0), .inl (1, 1), .inl (0, 1), .inl (1, 0),
    .inr (.inl s(1, 1)), .inr (.inl s(0, 1)), .inr (.inl s(0, 0)),
    .inr (.inr s(1, 1)), .inr (.inr s(0, 1)), .inr (.inr s(0, 0))]
  invFun p := match p with
    | .inl (0, 0) => 0 | .inl (1, 1) => 1 | .inl (0, 1) => 2 | .inl (1, 0) => 3
    | .inr (.inl q) => Sym2.lift
        ⟨fun i j ↦ match i, j with | 1, 1 => 4 | 0, 0 => 6 | _, _ => 5,
         fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl⟩ q
    | .inr (.inr q) => Sym2.lift
        ⟨fun i j ↦ match i, j with | 1, 1 => 7 | 0, 0 => 9 | _, _ => 8,
         fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl⟩ q
  left_inv i := by fin_cases i <;> rfl
  right_inv p := by
    rcases p with ⟨i, j⟩ | (q | q)
    · fin_cases i <;> fin_cases j <;> rfl
    · induction q using Sym2.inductionOn with | _ i j =>
      fin_cases i <;> fin_cases j <;> dsimp <;>
        first | rfl | exact congrArg (Sum.inr ∘ Sum.inl) Sym2.eq_swap
    · induction q using Sym2.inductionOn with | _ i j =>
      fin_cases i <;> fin_cases j <;> dsimp <;>
        first | rfl | exact congrArg (Sum.inr ∘ Sum.inr) Sym2.eq_swap

/-- Chevalley basis `(H₁, H₂, X_{α₁}, X_{-α₁}, X_{α₂}, X_{α₁+α₂}, X_{2α₁+α₂}, X_{-α₂},
X_{-α₁-α₂}, X_{-2α₁-α₂})` of `sp(4, ℂ)`. -/
def sp4ChevalleyBasis : Module.Basis (Fin 10) ℂ (LieAlgebra.Symplectic.sp (Fin 2) ℂ) :=
  (TauCeti.LieAlgebra.Symplectic.rootEntryBasis (Fin 2) ℂ).reindex rootEntryEquivFin10.symm

/-- Chevalley basis of the real Lie algebra `sp(4, ℝ)`. -/
def sp4RealBasis : Module.Basis (Fin 10) ℝ (LieAlgebra.Symplectic.sp (Fin 2) ℝ) :=
  (TauCeti.LieAlgebra.Symplectic.rootEntryBasis (Fin 2) ℝ).reindex rootEntryEquivFin10.symm

private theorem val_sp4RealBasis (i : Fin 10) :
    sp4RealBasis i = ![sp4H1, sp4H2, sp4X_a1, sp4Xm_a1, sp4X_a2, sp4X_a1a2, sp4X_2a1a2,
      sp4Xm_a2, sp4Xm_a1a2, sp4Xm_2a1a2] i := by
  apply Subtype.ext
  fin_cases i <;>
    (simp only [sp4RealBasis, Module.Basis.coe_reindex, Function.comp_apply, Equiv.symm_symm,
        rootEntryEquivFin10, Equiv.coe_fn_mk, Fin.isValue];
      ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b) <;>
    simp [TauCeti.LieAlgebra.Symplectic.val_rootEntryBasis_inl,
      TauCeti.LieAlgebra.Symplectic.val_rootEntryBasis_inr_inl,
      TauCeti.LieAlgebra.Symplectic.val_rootEntryBasis_inr_inr]

private lemma val_rootEntryBasis_complex
    (p : TauCeti.LieAlgebra.Symplectic.RootEntryIndex (Fin 2)) :
    (TauCeti.LieAlgebra.Symplectic.rootEntryBasis (Fin 2) ℂ p).val =
      (TauCeti.LieAlgebra.Symplectic.rootEntryBasis (Fin 2) ℝ p).val.map Complex.ofReal := by
  rcases p with ⟨i, j⟩ | (q | q)
  · ext (a | a) (b | b) <;>
      simp [TauCeti.LieAlgebra.Symplectic.val_rootEntryBasis_inl, Matrix.single_apply] <;>
      split_ifs <;> simp
  · ext (a | a) (b | b) <;>
      simp [TauCeti.LieAlgebra.Symplectic.val_rootEntryBasis_inr_inl];
      split_ifs <;> simp
  · ext (a | a) (b | b) <;>
      simp [TauCeti.LieAlgebra.Symplectic.val_rootEntryBasis_inr_inr];
      split_ifs <;> simp

@[simp] theorem val_sp4ChevalleyBasis (i : Fin 10) :
    sp4ChevalleyBasis i = spRealToComplex (sp4RealBasis i) := by
  apply Subtype.ext
  rw [sp4ChevalleyBasis, sp4RealBasis, Module.Basis.coe_reindex, Module.Basis.coe_reindex]
  exact val_rootEntryBasis_complex (rootEntryEquivFin10 i)

/-- `sp(4, ℂ)` has complex dimension `10`. -/
theorem finrank_sp4C : Module.finrank ℂ (LieAlgebra.Symplectic.sp (Fin 2) ℂ) = 10 := by
  rw [Module.finrank_eq_card_basis sp4ChevalleyBasis, Fintype.card_fin]

/-- Simple root `α₁(t₁ H₁ + t₂ H₂) = t₁ - t₂`. -/
def sp4Alpha1 : (ℂ × ℂ) →ₗ[ℂ] ℂ where
  toFun t := t.1 - t.2
  map_add' x y := by simp; ring
  map_smul' c x := by simp; ring

/-- Simple root `α₂(t₁ H₁ + t₂ H₂) = 2 t₂`. -/
def sp4Alpha2 : (ℂ × ℂ) →ₗ[ℂ] ℂ where
  toFun t := 2 * t.2
  map_add' x y := by simp; ring
  map_smul' c x := by simp; ring

@[simp] theorem sp4Alpha1_apply (t : ℂ × ℂ) : sp4Alpha1 t = t.1 - t.2 := (rfl)
@[simp] theorem sp4Alpha2_apply (t : ℂ × ℂ) : sp4Alpha2 t = 2 * t.2 := (rfl)

/-- Simple coroot element `H_{αᵢ}` in `sp(4, ℝ)`: `H₁ - H₂` for `i = 0`, `H₂` for `i = 1`. -/
@[expose] def sp4HAlpha : Fin 2 → LieAlgebra.Symplectic.sp (Fin 2) ℝ
  | 0 => sp4H1 - sp4H2
  | 1 => sp4H2

/-- Evaluation of a weight `(λ₁, λ₂)` on simple coroot `α̌ᵢ`: `λ₁ - λ₂` for `i = 0`, `λ₂` for
`i = 1`. -/
def sp4CorootEval (i : Fin 2) : (ℂ × ℂ) →ₗ[ℂ] ℂ where
  toFun lam := if i = 0 then lam.1 - lam.2 else lam.2
  map_add' x y := by split_ifs <;> simp; ring
  map_smul' c x := by split_ifs <;> simp; ring

@[simp] theorem sp4CorootEval_zero (lam : ℂ × ℂ) : sp4CorootEval 0 lam = lam.1 - lam.2 := (rfl)
@[simp] theorem sp4CorootEval_one (lam : ℂ × ℂ) : sp4CorootEval 1 lam = lam.2 := (rfl)

/-- Fundamental weights `ϖ₁ = (1, 0)` and `ϖ₂ = (1, 1)` of `sp(4, ℂ)`. -/
@[expose] def sp4FundWeight : Fin 2 → ℂ × ℂ
  | 0 => (1, 0)
  | 1 => (1, 1)

/-- Dual pairing `⟨ϖᵢ, α̌ⱼ⟩ = δᵢⱼ`. -/
theorem sp4FundWeight_pair_coroot (i j : Fin 2) :
    sp4CorootEval j (sp4FundWeight i) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [sp4FundWeight]

/-- Half sum of positive roots `ρ_ℂ = (2, 1) = (4 α₁ + 3 α₂) / 2 = ϖ₁ + ϖ₂`. -/
@[expose] def sp4Rho : ℂ × ℂ := (2, 1)

theorem sp4Rho_eq_sum_fundWeights : sp4Rho = sp4FundWeight 0 + sp4FundWeight 1 := by
  ext <;> norm_num [sp4Rho, sp4FundWeight]

theorem sp4Rho_eq_half_sum_posRoots :
    sp4Rho = ((1 / 2 : ℂ) • ((4 : ℂ) • (1, -1) + (3 : ℂ) • (0, 2))) := by
  ext <;> norm_num [sp4Rho]

private lemma sp4_bracket_check (X Y Z : LieAlgebra.Symplectic.sp (Fin 2) ℝ)
    (h : ∀ a b : Fin 2 ⊕ Fin 2, (X.1 * Y.1 - Y.1 * X.1) a b = Z.1 a b) :
    ⁅X, Y⁆ = Z :=
  Subtype.ext (Matrix.ext h)

private lemma matrix_mul_apply_fin2sum (A B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)
    (a b : Fin 2 ⊕ Fin 2) :
    (A * B) a b = A a (.inl 0) * B (.inl 0) b + A a (.inl 1) * B (.inl 1) b +
      A a (.inr 0) * B (.inr 0) b + A a (.inr 1) * B (.inr 1) b := by
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, add_assoc]

theorem sp4_root_brackets_real (t₁ t₂ : ℝ) :
    ⁅t₁ • sp4H1 + t₂ • sp4H2, sp4X_a1⁆ = (t₁ - t₂) • sp4X_a1 ∧
    ⁅t₁ • sp4H1 + t₂ • sp4H2, sp4X_a2⁆ = (2 * t₂) • sp4X_a2 ∧
    ⁅t₁ • sp4H1 + t₂ • sp4H2, sp4X_a1a2⁆ = (t₁ + t₂) • sp4X_a1a2 ∧
    ⁅t₁ • sp4H1 + t₂ • sp4H2, sp4X_2a1a2⁆ = (2 * t₁) • sp4X_2a1a2 ∧
    ⁅t₁ • sp4H1 + t₂ • sp4H2, sp4Xm_a1⁆ = -(t₁ - t₂) • sp4Xm_a1 ∧
    ⁅t₁ • sp4H1 + t₂ • sp4H2, sp4Xm_a2⁆ = -(2 * t₂) • sp4Xm_a2 ∧
    ⁅t₁ • sp4H1 + t₂ • sp4H2, sp4Xm_a1a2⁆ = -(t₁ + t₂) • sp4Xm_a1a2 ∧
    ⁅t₁ • sp4H1 + t₂ • sp4H2, sp4Xm_2a1a2⁆ = -(2 * t₁) • sp4Xm_2a1a2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    apply sp4_bracket_check
    intro a b
    rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;>
      simp [matrix_mul_apply_fin2sum] <;> ring

theorem sp4_root_brackets_complex (t₁ t₂ : ℂ) :
    ⁅t₁ • spRealToComplex sp4H1 + t₂ • spRealToComplex sp4H2, spRealToComplex sp4X_a1⁆ =
      sp4Alpha1 (t₁, t₂) • spRealToComplex sp4X_a1 ∧
    ⁅t₁ • spRealToComplex sp4H1 + t₂ • spRealToComplex sp4H2, spRealToComplex sp4X_a2⁆ =
      sp4Alpha2 (t₁, t₂) • spRealToComplex sp4X_a2 ∧
    ⁅t₁ • spRealToComplex sp4H1 + t₂ • spRealToComplex sp4H2, spRealToComplex sp4X_a1a2⁆ =
      (t₁ + t₂) • spRealToComplex sp4X_a1a2 ∧
    ⁅t₁ • spRealToComplex sp4H1 + t₂ • spRealToComplex sp4H2, spRealToComplex sp4X_2a1a2⁆ =
      (2 * t₁) • spRealToComplex sp4X_2a1a2 := by
  have hb := sp4_root_brackets_real 1 0
  have hc := sp4_root_brackets_real 0 1
  have map_br (X Y Z : LieAlgebra.Symplectic.sp (Fin 2) ℝ) (h : ⁅X, Y⁆ = Z) :
      ⁅spRealToComplex X, spRealToComplex Y⁆ = spRealToComplex Z := by
    rw [← spRealToComplex_lie, h]
  have h11 := map_br _ _ _ hb.1
  have h21 := map_br _ _ _ hc.1
  have h12 := map_br _ _ _ hb.2.1
  have h22 := map_br _ _ _ hc.2.1
  have h13 := map_br _ _ _ hb.2.2.1
  have h23 := map_br _ _ _ hc.2.2.1
  have h14 := map_br _ _ _ hb.2.2.2.1
  have h24 := map_br _ _ _ hc.2.2.2.1
  simp only [one_smul, zero_smul, add_zero, zero_add, sub_zero, zero_sub, mul_one, mul_zero,
    neg_smul, map_neg, map_zero] at h11 h21 h12 h22 h13 h23 h14 h24
  have h2a2 : spRealToComplex ((2 : ℝ) • sp4X_a2) = (2 : ℂ) • spRealToComplex sp4X_a2 := by
    apply Subtype.ext; ext i j; simp
  have h2_2a : spRealToComplex ((2 : ℝ) • sp4X_2a1a2) =
      (2 : ℂ) • spRealToComplex sp4X_2a1a2 := by
    apply Subtype.ext; ext i j; simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [add_lie, smul_lie, h11, h21, sp4Alpha1_apply]; module
  · simp only [add_lie, smul_lie, h12, h22, h2a2, sp4Alpha2_apply]; module
  · simp only [add_lie, smul_lie, h13, h23]; module
  · simp only [add_lie, smul_lie, h14, h24, h2_2a]; module

/-! ### Cartan Involution, Maximal Compact Subgroup $K \cong U(2)$, and Generators $U_k$ -/

/-- Cartan involution `θ(g) = (gᵀ)⁻¹` on `Matrix.symplecticGroup (Fin 2) ℝ`. -/
def sp4CartanInv : Matrix.symplecticGroup (Fin 2) ℝ ≃* Matrix.symplecticGroup (Fin 2) ℝ :=
  ((TauCeti.GLSymplectic.mulEquivSymplecticGroup (Fin 2) ℝ).symm.trans
    TauCeti.GLSymplectic.cartanInvolution).trans
    (TauCeti.GLSymplectic.mulEquivSymplecticGroup (Fin 2) ℝ)

private lemma coe_mulEquivSymplecticGroup_symm (g : Matrix.symplecticGroup (Fin 2) ℝ) :
    (((TauCeti.GLSymplectic.mulEquivSymplecticGroup (Fin 2) ℝ).symm g : GL (Fin 2 ⊕ Fin 2) ℝ) :
        Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) = g.1 := by
  have h := TauCeti.GLSymplectic.coe_mulEquivSymplecticGroup
    (l := Fin 2) (R := ℝ) ((TauCeti.GLSymplectic.mulEquivSymplecticGroup (Fin 2) ℝ).symm g)
  rw [MulEquiv.apply_symm_apply] at h
  exact h.symm

@[simp] theorem coe_sp4CartanInv_inv (g : Matrix.symplecticGroup (Fin 2) ℝ) :
    ((sp4CartanInv g)⁻¹ : Matrix.symplecticGroup (Fin 2) ℝ).1 = (g.1)ᵀ := by
  have h := TauCeti.GLSymplectic.coe_cartanInvolution_inv
    ((TauCeti.GLSymplectic.mulEquivSymplecticGroup (Fin 2) ℝ).symm g)
  rw [coe_mulEquivSymplecticGroup_symm] at h
  rw [sp4CartanInv, MulEquiv.trans_apply, MulEquiv.trans_apply, ← map_inv,
    TauCeti.GLSymplectic.coe_mulEquivSymplecticGroup]
  exact h

@[simp] theorem coe_sp4CartanInv (g : Matrix.symplecticGroup (Fin 2) ℝ) :
    (sp4CartanInv g : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) = ((g : Matrix _ _ ℝ)ᵀ)⁻¹ := by
  have h : (sp4CartanInv g : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) *
      (g : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)ᵀ = 1 := by
    rw [← coe_sp4CartanInv_inv g]
    exact congrArg (fun x : Matrix.symplecticGroup (Fin 2) ℝ ↦
      (x : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)) (mul_inv_cancel (sp4CartanInv g))
  exact (Matrix.inv_eq_left_inv h).symm

@[simp] theorem sp4CartanInv_eq_self_iff (g : Matrix.symplecticGroup (Fin 2) ℝ) :
    sp4CartanInv g = g ↔
      (g : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) ∈
        Matrix.orthogonalGroup (Fin 2 ⊕ Fin 2) ℝ := by
  have h := TauCeti.GLSymplectic.cartanInvolution_eq_self_iff
    ((TauCeti.GLSymplectic.mulEquivSymplecticGroup (Fin 2) ℝ).symm g)
  rw [coe_mulEquivSymplecticGroup_symm] at h
  rw [← h, sp4CartanInv, MulEquiv.trans_apply, MulEquiv.trans_apply,
    ← (TauCeti.GLSymplectic.mulEquivSymplecticGroup (Fin 2) ℝ).symm.apply_eq_iff_eq,
    MulEquiv.symm_apply_apply]

/-- Entrywise complex conjugation as an `ℝ`-algebra automorphism of `Matrix (Fin 2) (Fin 2) ℂ`. -/
def conjAlgAut : Matrix (Fin 2) (Fin 2) ℂ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun Z := Z.map star
  invFun Z := Z.map star
  left_inv Z := by ext i j; simp
  right_inv Z := by ext i j; simp
  map_mul' A B := by ext i j; simp [Matrix.mul_apply]
  map_add' A B := by ext i j; simp
  commutes' r := by
    ext i j
    simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply]
    split_ifs <;> simp

/-- The `ℝ`-algebra embedding `A + i B ↦ [[A, B], [-B, A]]` matching Zhang's `U(2) ↪ Sp(4, ℝ)`
convention via `(Z.map star).realify`. -/
def embedKMat : Matrix (Fin 2) (Fin 2) ℂ →ₐ[ℝ] Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  (Matrix.realifyAlgHom (Fin 2) ℂ).comp conjAlgAut.toAlgHom

@[simp] theorem embedKMat_apply (Z : Matrix (Fin 2) (Fin 2) ℂ) :
    embedKMat Z = (Z.map star).realify := by
  dsimp [embedKMat]
  rw [Matrix.realifyAlgHom_apply]
  rfl

theorem embedKMat_fromBlocks (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    embedKMat (A.map Complex.ofReal + Complex.I • B.map Complex.ofReal) =
      Matrix.fromBlocks A B (-B) A := by
  rw [embedKMat_apply]
  ext (i | i) (j | j) <;> simp

theorem embedKMat_injective : Function.Injective embedKMat := by
  intro A B h
  rw [embedKMat_apply, embedKMat_apply] at h
  exact conjAlgAut.injective (Matrix.realify_injective h)

theorem embedKMat_conjTranspose (Z : Matrix (Fin 2) (Fin 2) ℂ) :
    embedKMat Zᴴ = (embedKMat Z)ᵀ := by
  have h : Zᴴ.map star = (Z.map star)ᴴ := by ext i j; simp [Matrix.conjTranspose_apply]
  rw [embedKMat_apply, embedKMat_apply, ← Matrix.realify_conjTranspose, h]

theorem embedKMat_mem_symplecticGroup_iff (Z : Matrix (Fin 2) (Fin 2) ℂ) :
    embedKMat Z ∈ Matrix.symplecticGroup (Fin 2) ℝ ↔ Z ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [embedKMat_apply, Matrix.realify_mem_symplecticGroup_iff, Matrix.mem_unitaryGroup_iff,
    Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, star_eq_conjTranspose]
  have h1 : (Z.map star) * (Z.map star)ᴴ = (Z * Zᴴ).map star := by
    ext i j; simp [Matrix.mul_apply]
  have hone : (1 : Matrix (Fin 2) (Fin 2) ℂ).map star = 1 := by
    ext i j; simp [Matrix.one_apply]
  rw [h1]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, hone]⟩
  have h2 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M.map star) h
  rw [hone] at h2
  simpa [Matrix.map_map, Function.comp_def] using h2

theorem embedKMat_mem_sp_iff (Z : Matrix (Fin 2) (Fin 2) ℂ) :
    embedKMat Z ∈ LieAlgebra.Symplectic.sp (Fin 2) ℝ ↔ Zᴴ = -Z := by
  rw [embedKMat_apply, Matrix.mem_symplecticLieAlgebra_iff]
  constructor
  · rintro ⟨h1, -, h3⟩
    ext i j
    apply Complex.ext
    · have h3' := h3 j i
      simp only [Matrix.realify_apply_inr_inr, Matrix.realify_apply_inl_inl,
        Matrix.map_apply, RCLike.re_to_complex, Complex.star_def, Complex.conj_re] at h3'
      simp [Matrix.conjTranspose_apply, h3']
    · have h1' := h1 i j
      simp only [Matrix.realify_apply_inl_inr, Matrix.map_apply, RCLike.im_to_complex,
        Complex.star_def, Complex.conj_im, neg_inj] at h1'
      simp [Matrix.conjTranspose_apply, h1']
  · intro h
    have hc : ∀ i j, (Zᴴ) i j = -Z i j := fun i j ↦ congrFun (congrFun h i) j
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
    · have h1 := congrArg Complex.im (hc j i)
      simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im,
        Complex.neg_im] at h1
      simp [h1]
    · have h2 := congrArg Complex.im (hc j i)
      simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im,
        Complex.neg_im] at h2
      simp [h2]
    · have h3 := congrArg Complex.re (hc j i)
      simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_re,
        Complex.neg_re] at h3
      simp [h3]

/-- Canonical group monomorphism `K : U(2) →* Sp(4, ℝ)` with image `G^θ`. -/
def embedK : Matrix.unitaryGroup (Fin 2) ℂ →* Matrix.symplecticGroup (Fin 2) ℝ where
  toFun U := ⟨embedKMat U.1, (embedKMat_mem_symplecticGroup_iff U.1).mpr U.2⟩
  map_one' := Subtype.ext (map_one embedKMat)
  map_mul' U V := Subtype.ext (map_mul embedKMat U.1 V.1)

@[simp] theorem coe_embedK (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    (embedK U : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) = embedKMat U.1 := (rfl)

theorem embedK_injective : Function.Injective embedK := fun _ _ h ↦
  Subtype.ext (embedKMat_injective (congrArg Subtype.val h))

theorem continuous_embedK : Continuous embedK := by
  refine continuous_induced_rng.2 ?_
  have hre : Continuous fun U : Matrix.unitaryGroup (Fin 2) ℂ ↦
      (U.1.map star).map RCLike.re := by
    refine continuous_matrix fun i j ↦ ?_
    exact Complex.continuous_re.comp (continuous_star.comp (continuous_subtype_val.matrix_elem i j))
  have him : Continuous fun U : Matrix.unitaryGroup (Fin 2) ℂ ↦
      (U.1.map star).map RCLike.im := by
    refine continuous_matrix fun i j ↦ ?_
    exact Complex.continuous_im.comp (continuous_star.comp (continuous_subtype_val.matrix_elem i j))
  refine (hre.matrix_fromBlocks him.neg him hre).congr fun U ↦ ?_
  ext (i | i) (j | j) <;> simp [coe_embedK, embedKMat_apply]

/-- The image of `embedK` is the fixed-point subgroup `K = G^θ` of `Sp(4, ℝ)`. -/
theorem range_embedK :
    Set.range embedK = {g : Matrix.symplecticGroup (Fin 2) ℝ | sp4CartanInv g = g} := by
  ext g
  simp only [Set.mem_range, Set.mem_ofPred_eq, sp4CartanInv_eq_self_iff]
  constructor
  · rintro ⟨U, rfl⟩
    have hU : embedKMat U.1 ∈ Matrix.symplecticGroup (Fin 2) ℝ :=
      (embedKMat_mem_symplecticGroup_iff U.1).mpr U.2
    rw [embedKMat_apply] at hU
    have hUstar : U.1.map star ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
      Matrix.realify_mem_symplecticGroup_iff.mp hU
    have hmem : (embedKMat U.1 : Matrix _ _ ℝ) ∈
        Matrix.symplecticGroup (Fin 2) ℝ ⊓ Matrix.orthogonalGroup (Fin 2 ⊕ Fin 2) ℝ := by
      rw [Matrix.symplecticGroup_inf_orthogonalGroup, embedKMat_apply]
      exact ⟨U.1.map star, hUstar, Matrix.realifyAlgHom_apply (U.1.map star)⟩
    exact hmem.2
  · intro hgO
    have hmem : (g : Matrix _ _ ℝ) ∈
        Matrix.symplecticGroup (Fin 2) ℝ ⊓ Matrix.orthogonalGroup (Fin 2 ⊕ Fin 2) ℝ := ⟨g.2, hgO⟩
    rw [Matrix.symplecticGroup_inf_orthogonalGroup] at hmem
    obtain ⟨A, hAU, hAg⟩ := hmem
    refine ⟨⟨A.map star, ?_⟩, Subtype.ext ?_⟩
    · rw [← embedKMat_mem_symplecticGroup_iff, embedKMat_apply]
      have hAe : (A.map star).map star = A := by ext i j; simp
      rw [hAe, ← Matrix.realifyAlgHom_apply (ι := Fin 2) (A := A), hAg]
      exact g.2
    · rw [coe_embedK, embedKMat_apply]
      have hAe : (A.map star).map star = A := by ext i j; simp
      rw [hAe, ← Matrix.realifyAlgHom_apply (ι := Fin 2) (A := A), hAg]

/-- Pauli matrices `σ₀, σ₁, σ₂, σ₃`. -/
def pauliMatrix : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1
  | 1 => Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else 1
  | 2 => Matrix.of fun i j : Fin 2 ↦
      if i = j then 0 else if i = 0 then -Complex.I else Complex.I
  | 3 => Matrix.diagonal ![1, -1]

/-- Generators `γ_k = (i / 2) σ_k` of `u(2)`. -/
def u2GenMat (k : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Complex.I / 2) • pauliMatrix k

/-- Lie algebra generators `U₀, U₁, U₂, U₃` of `k ⊂ sp(4, ℝ)`. -/
def sp4U (k : Fin 4) : LieAlgebra.Symplectic.sp (Fin 2) ℝ :=
  ⟨embedKMat (u2GenMat k), by
    rw [embedKMat_mem_sp_iff]
    fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [u2GenMat, pauliMatrix, Complex.ext_iff] <;> norm_num⟩

@[simp] theorem coe_sp4U (k : Fin 4) :
    (sp4U k : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) = embedKMat (u2GenMat k) := (rfl)

theorem sp4U_basis_relations :
    sp4U 0 + sp4U 3 = sp4X_2a1a2 - sp4Xm_2a1a2 ∧
    (2 : ℝ) • sp4U 1 = sp4X_a1a2 - sp4Xm_a1a2 ∧
    (2 : ℝ) • sp4U 2 = sp4X_a1 - sp4Xm_a1 ∧
    sp4U 0 - sp4U 3 = sp4X_a2 - sp4Xm_a2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    apply Subtype.ext
    ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
      simp [u2GenMat, pauliMatrix, Complex.div_re, Complex.div_im] <;> norm_num

/-- Standard `u(2) = ℝ U₀ ⊕ su(2)` commutation relations `[U₀, Uᵢ] = 0` and cyclic `su(2)`
brackets `[U₁, U₂] = -U₃`, `[U₂, U₃] = -U₁`, `[U₃, U₁] = -U₂`. -/
theorem sp4U_comm_zero (i : Fin 4) : ⁅sp4U 0, sp4U i⁆ = 0 := by
  apply sp4_bracket_check
  intro a b
  rcases a with a | a <;> rcases b with b | b <;> fin_cases i <;> fin_cases a <;> fin_cases b <;>
    simp [matrix_mul_apply_fin2sum, u2GenMat, pauliMatrix, Complex.div_re, Complex.div_im]

theorem sp4U_comm_cyclic :
    ⁅sp4U 1, sp4U 2⁆ = -sp4U 3 ∧
    ⁅sp4U 2, sp4U 3⁆ = -sp4U 1 ∧
    ⁅sp4U 3, sp4U 1⁆ = -sp4U 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · apply sp4_bracket_check
    intro a b
    rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;>
      simp [matrix_mul_apply_fin2sum, u2GenMat, pauliMatrix, Complex.div_re, Complex.div_im] <;>
      norm_num

/-! ### Section 2.2: Cartan Subalgebras and Commuting Cayley Transforms -/

/-- Simple root `β₁` on the compact Cartan subalgebra `t_ℂ`. -/
def sp4Beta1 : (ℂ × ℂ) →ₗ[ℂ] ℂ where
  toFun t := Complex.I * (t.1 - t.2)
  map_add' x y := by simp; ring
  map_smul' c x := by simp; ring

/-- Simple root `β₂` on the compact Cartan subalgebra `t_ℂ`. -/
def sp4Beta2 : (ℂ × ℂ) →ₗ[ℂ] ℂ where
  toFun t := 2 * Complex.I * t.2
  map_add' x y := by simp; ring
  map_smul' c x := by simp; ring

@[simp] theorem sp4Beta1_apply (t : ℂ × ℂ) : sp4Beta1 t = Complex.I * (t.1 - t.2) := (rfl)
@[simp] theorem sp4Beta2_apply (t : ℂ × ℂ) : sp4Beta2 t = 2 * Complex.I * t.2 := (rfl)

/-- Shorthand for the complexified symplectic Lie algebra `sp(4, ℂ)`. -/
abbrev sp4C := LieAlgebra.Symplectic.sp (Fin 2) ℂ

/-- Compact positive root vector `v_{β₁} = -i (U₁ + i U₂)`. -/
@[expose] def sp4V_b1 : sp4C :=
  (-Complex.I) • (spRealToComplex (sp4U 1) + Complex.I • spRealToComplex (sp4U 2))
/-- Compact negative root vector `v_{-β₁} = -i (U₁ - i U₂)`. -/
@[expose] def sp4V_mb1 : sp4C :=
  (-Complex.I) • (spRealToComplex (sp4U 1) - Complex.I • spRealToComplex (sp4U 2))

/-- Noncompact root vector `v_{2β₁+β₂}` (`(\ref{V1})`). -/
@[expose] def sp4V_2b1b2 : sp4C :=
  (1 / 2 : ℂ) • (spRealToComplex sp4H1 +
    Complex.I • (spRealToComplex sp4X_2a1a2 + spRealToComplex sp4Xm_2a1a2))
/-- Noncompact root vector `v_{-(2β₁+β₂)}` (`(\ref{V1})`). -/
@[expose] def sp4V_m2b1b2 : sp4C :=
  (1 / 2 : ℂ) • (spRealToComplex sp4H1 -
    Complex.I • (spRealToComplex sp4X_2a1a2 + spRealToComplex sp4Xm_2a1a2))
/-- Noncompact root vector `v_{β₂}` (`(\ref{V2})`). -/
@[expose] def sp4V_b2 : sp4C :=
  (1 / 2 : ℂ) • (spRealToComplex sp4H2 +
    Complex.I • (spRealToComplex sp4X_a2 + spRealToComplex sp4Xm_a2))
/-- Noncompact root vector `v_{-β₂}` (`(\ref{V2})`). -/
@[expose] def sp4V_mb2 : sp4C :=
  (1 / 2 : ℂ) • (spRealToComplex sp4H2 -
    Complex.I • (spRealToComplex sp4X_a2 + spRealToComplex sp4Xm_a2))
/-- Noncompact root vector `v_{β₁+β₂}` (`(\ref{V3})`). -/
@[expose] def sp4V_b1b2 : sp4C :=
  (1 / 2 : ℂ) • ((spRealToComplex sp4X_a1a2 + spRealToComplex sp4Xm_a1a2) -
    Complex.I • (spRealToComplex sp4X_a1 + spRealToComplex sp4Xm_a1))
/-- Noncompact root vector `v_{-(β₁+β₂)}` (`(\ref{V3})`). -/
@[expose] def sp4V_mb1b2 : sp4C :=
  (1 / 2 : ℂ) • ((spRealToComplex sp4X_a1a2 + spRealToComplex sp4Xm_a1a2) +
    Complex.I • (spRealToComplex sp4X_a1 + spRealToComplex sp4Xm_a1))

/-- Compact Cartan subalgebra element `t(t₁, t₂) = t₁(U₀ + U₃) + t₂(U₀ - U₃)` in `t`. -/
@[expose] def sp4T (t₁ t₂ : ℝ) : LieAlgebra.Symplectic.sp (Fin 2) ℝ :=
  t₁ • (sp4U 0 + sp4U 3) + t₂ • (sp4U 0 - sp4U 3)

/-- Complexified compact Cartan subalgebra element `t(t₁, t₂)` in `t_ℂ`. -/
@[expose] def sp4TC (t₁ t₂ : ℂ) : sp4C :=
  t₁ • spRealToComplex (sp4U 0 + sp4U 3) + t₂ • spRealToComplex (sp4U 0 - sp4U 3)

private lemma sp4C_bracket_check (X Y Z : sp4C)
    (h : ∀ a b : Fin 2 ⊕ Fin 2, (X.1 * Y.1 - Y.1 * X.1) a b = Z.1 a b) :
    ⁅X, Y⁆ = Z :=
  Subtype.ext (Matrix.ext h)

private lemma matrix_mul_apply_fin2sumC (A B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
    (a b : Fin 2 ⊕ Fin 2) :
    (A * B) a b = A a (.inl 0) * B (.inl 0) b + A a (.inl 1) * B (.inl 1) b +
      A a (.inr 0) * B (.inr 0) b + A a (.inr 1) * B (.inr 1) b := by
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, add_assoc]

private lemma sp4TC_val_eq (t₁ t₂ : ℂ) :
    (sp4TC t₁ t₂).1 = Matrix.of fun a b ↦ match a, b with
      | .inl 0, .inr 0 => t₁
      | .inr 0, .inl 0 => -t₁
      | .inl 1, .inr 1 => t₂
      | .inr 1, .inl 1 => -t₂
      | _, _ => 0 := by
  ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
    simp [sp4TC, u2GenMat, pauliMatrix, Complex.div_re, Complex.div_im] <;> ring

private lemma sp4U1_complex_eq :
    spRealToComplex (sp4U 1) =
      (1 / 2 : ℂ) • (spRealToComplex sp4X_a1a2 - spRealToComplex sp4Xm_a1a2) := by
  have h := congrArg spRealToComplex sp4U_basis_relations.2.1
  rw [map_smul, map_sub] at h
  calc spRealToComplex (sp4U 1)
      = (1 / 2 : ℂ) • ((2 : ℝ) • spRealToComplex (sp4U 1)) := by apply Subtype.ext; ext i j; simp
    _ = (1 / 2 : ℂ) • (spRealToComplex sp4X_a1a2 - spRealToComplex sp4Xm_a1a2) := by rw [h]

private lemma sp4U2_complex_eq :
    spRealToComplex (sp4U 2) =
      (1 / 2 : ℂ) • (spRealToComplex sp4X_a1 - spRealToComplex sp4Xm_a1) := by
  have h := congrArg spRealToComplex sp4U_basis_relations.2.2.1
  rw [map_smul, map_sub] at h
  calc spRealToComplex (sp4U 2)
      = (1 / 2 : ℂ) • ((2 : ℝ) • spRealToComplex (sp4U 2)) := by apply Subtype.ext; ext i j; simp
    _ = (1 / 2 : ℂ) • (spRealToComplex sp4X_a1 - spRealToComplex sp4Xm_a1) := by rw [h]

@[local simp] private lemma inv_two_re : ((2 : ℂ)⁻¹).re = 2⁻¹ := by norm_num
@[local simp] private lemma inv_two_im : ((2 : ℂ)⁻¹).im = 0 := by norm_num

private lemma sp4TC_comm_apply (t₁ t₂ : ℂ) (Y : sp4C) (a b : Fin 2 ⊕ Fin 2) :
    ((sp4TC t₁ t₂).1 * Y.1 - Y.1 * (sp4TC t₁ t₂).1) a b =
      let t : Fin 2 → ℂ := ![t₁, t₂]
      match a, b with
      | .inl i, .inl j => t i * Y.1 (.inr i) (.inl j) + Y.1 (.inl i) (.inr j) * t j
      | .inl i, .inr j => t i * Y.1 (.inr i) (.inr j) - Y.1 (.inl i) (.inl j) * t j
      | .inr i, .inl j => -t i * Y.1 (.inl i) (.inl j) + Y.1 (.inr i) (.inr j) * t j
      | .inr i, .inr j => -t i * Y.1 (.inl i) (.inr j) - Y.1 (.inr i) (.inl j) * t j := by
  rw [sp4TC_val_eq]
  rcases a with i | i <;> rcases b with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [matrix_mul_apply_fin2sumC]

private lemma sp4V_brackets_1p (t₁ t₂ : ℂ) :
    ⁅sp4TC t₁ t₂, sp4V_b1⁆ = sp4Beta1 (t₁, t₂) • sp4V_b1 := by
  apply sp4C_bracket_check; intro a b; rw [sp4TC_comm_apply]
  dsimp only [sp4V_b1, sp4Beta1_apply]; rw [sp4U1_complex_eq, sp4U2_complex_eq]
  rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;>
    apply Complex.ext <;> simp <;> ring

private lemma sp4V_brackets_1m (t₁ t₂ : ℂ) :
    ⁅sp4TC t₁ t₂, sp4V_mb1⁆ = -sp4Beta1 (t₁, t₂) • sp4V_mb1 := by
  apply sp4C_bracket_check; intro a b; rw [sp4TC_comm_apply]
  dsimp only [sp4V_mb1, sp4Beta1_apply]; rw [sp4U1_complex_eq, sp4U2_complex_eq]
  rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;>
    apply Complex.ext <;> simp <;> ring

private lemma sp4V_brackets_2p (t₁ t₂ : ℂ) :
    ⁅sp4TC t₁ t₂, sp4V_b2⁆ = sp4Beta2 (t₁, t₂) • sp4V_b2 := by
  apply sp4C_bracket_check; intro a b; rw [sp4TC_comm_apply]
  dsimp only [sp4V_b2, sp4Beta2_apply]
  rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;>
    apply Complex.ext <;> simp <;> ring

private lemma sp4V_brackets_2m (t₁ t₂ : ℂ) :
    ⁅sp4TC t₁ t₂, sp4V_mb2⁆ = -sp4Beta2 (t₁, t₂) • sp4V_mb2 := by
  apply sp4C_bracket_check; intro a b; rw [sp4TC_comm_apply]
  dsimp only [sp4V_mb2, sp4Beta2_apply]
  rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;>
    apply Complex.ext <;> simp <;> ring

private lemma sp4V_brackets_3p (t₁ t₂ : ℂ) :
    ⁅sp4TC t₁ t₂, sp4V_b1b2⁆ = (sp4Beta1 (t₁, t₂) + sp4Beta2 (t₁, t₂)) • sp4V_b1b2 := by
  apply sp4C_bracket_check; intro a b; rw [sp4TC_comm_apply]
  dsimp only [sp4V_b1b2, sp4Beta1_apply, sp4Beta2_apply]
  rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;>
    apply Complex.ext <;> simp <;> ring

private lemma sp4V_brackets_3m (t₁ t₂ : ℂ) :
    ⁅sp4TC t₁ t₂, sp4V_mb1b2⁆ = -(sp4Beta1 (t₁, t₂) + sp4Beta2 (t₁, t₂)) • sp4V_mb1b2 := by
  apply sp4C_bracket_check; intro a b; rw [sp4TC_comm_apply]
  dsimp only [sp4V_mb1b2, sp4Beta1_apply, sp4Beta2_apply]
  rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;>
    apply Complex.ext <;> simp <;> ring

private lemma sp4V_brackets_4p (t₁ t₂ : ℂ) :
    ⁅sp4TC t₁ t₂, sp4V_2b1b2⁆ = (2 * sp4Beta1 (t₁, t₂) + sp4Beta2 (t₁, t₂)) • sp4V_2b1b2 := by
  apply sp4C_bracket_check; intro a b; rw [sp4TC_comm_apply]
  dsimp only [sp4V_2b1b2, sp4Beta1_apply, sp4Beta2_apply]
  rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;>
    apply Complex.ext <;> simp <;> ring

private lemma sp4V_brackets_4m (t₁ t₂ : ℂ) :
    ⁅sp4TC t₁ t₂, sp4V_m2b1b2⁆ = -(2 * sp4Beta1 (t₁, t₂) + sp4Beta2 (t₁, t₂)) • sp4V_m2b1b2 := by
  apply sp4C_bracket_check; intro a b; rw [sp4TC_comm_apply]
  dsimp only [sp4V_m2b1b2, sp4Beta1_apply, sp4Beta2_apply]
  rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;>
    apply Complex.ext <;> simp <;> ring

/-- Root-space bracket relations for `t_ℂ` on compact and noncompact root vectors. -/
theorem sp4V_brackets (t₁ t₂ : ℂ) :
    ⁅sp4TC t₁ t₂, sp4V_b1⁆ = sp4Beta1 (t₁, t₂) • sp4V_b1 ∧
    ⁅sp4TC t₁ t₂, sp4V_mb1⁆ = -sp4Beta1 (t₁, t₂) • sp4V_mb1 ∧
    ⁅sp4TC t₁ t₂, sp4V_b2⁆ = sp4Beta2 (t₁, t₂) • sp4V_b2 ∧
    ⁅sp4TC t₁ t₂, sp4V_mb2⁆ = -sp4Beta2 (t₁, t₂) • sp4V_mb2 ∧
    ⁅sp4TC t₁ t₂, sp4V_b1b2⁆ = (sp4Beta1 (t₁, t₂) + sp4Beta2 (t₁, t₂)) • sp4V_b1b2 ∧
    ⁅sp4TC t₁ t₂, sp4V_mb1b2⁆ = -(sp4Beta1 (t₁, t₂) + sp4Beta2 (t₁, t₂)) • sp4V_mb1b2 ∧
    ⁅sp4TC t₁ t₂, sp4V_2b1b2⁆ = (2 * sp4Beta1 (t₁, t₂) + sp4Beta2 (t₁, t₂)) • sp4V_2b1b2 ∧
    ⁅sp4TC t₁ t₂, sp4V_m2b1b2⁆ = -(2 * sp4Beta1 (t₁, t₂) + sp4Beta2 (t₁, t₂)) • sp4V_m2b1b2 :=
  ⟨sp4V_brackets_1p t₁ t₂, sp4V_brackets_1m t₁ t₂,
   sp4V_brackets_2p t₁ t₂, sp4V_brackets_2m t₁ t₂,
   sp4V_brackets_3p t₁ t₂, sp4V_brackets_3m t₁ t₂,
   sp4V_brackets_4p t₁ t₂, sp4V_brackets_4m t₁ t₂⟩

/-- Cartan involution `θ(X) = -Xᵀ` acts as `+1` on `k` (`sp4U`, `v_{±β₁}`) and `-1` on `p_ℂ`
(`v_{±β₂}`, `v_{±(β₁+β₂)}`, `v_{±(2β₁+β₂)}`). -/
theorem sp4_cartanInv_eigenspaces :
    (∀ k : Fin 4, LieAlgebra.Symplectic.cartanInvolution (Fin 2) ℝ (sp4U k) = sp4U k) ∧
    LieAlgebra.Symplectic.cartanInvolution (Fin 2) ℂ sp4V_b1 = sp4V_b1 ∧
    LieAlgebra.Symplectic.cartanInvolution (Fin 2) ℂ sp4V_mb1 = sp4V_mb1 ∧
    LieAlgebra.Symplectic.cartanInvolution (Fin 2) ℂ sp4V_b2 = -sp4V_b2 ∧
    LieAlgebra.Symplectic.cartanInvolution (Fin 2) ℂ sp4V_mb2 = -sp4V_mb2 ∧
    LieAlgebra.Symplectic.cartanInvolution (Fin 2) ℂ sp4V_b1b2 = -sp4V_b1b2 ∧
    LieAlgebra.Symplectic.cartanInvolution (Fin 2) ℂ sp4V_mb1b2 = -sp4V_mb1b2 ∧
    LieAlgebra.Symplectic.cartanInvolution (Fin 2) ℂ sp4V_2b1b2 = -sp4V_2b1b2 ∧
    LieAlgebra.Symplectic.cartanInvolution (Fin 2) ℂ sp4V_m2b1b2 = -sp4V_m2b1b2 := by
  refine ⟨fun k ↦ ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [LieAlgebra.Symplectic.cartanInvolution_eq_self_iff]
    fin_cases k <;> ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
      simp [u2GenMat, pauliMatrix, Complex.div_re, Complex.div_im]
  · rw [LieAlgebra.Symplectic.cartanInvolution_eq_self_iff]
    ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
      simp [sp4V_b1, u2GenMat, pauliMatrix, Complex.div_re, Complex.div_im]
  · rw [LieAlgebra.Symplectic.cartanInvolution_eq_self_iff]
    ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
      simp [sp4V_mb1, u2GenMat, pauliMatrix, Complex.div_re, Complex.div_im]
  all_goals
    rw [LieAlgebra.Symplectic.cartanInvolution_eq_neg_iff]
    dsimp only [sp4V_b2, sp4V_mb2, sp4V_b1b2, sp4V_mb1b2, sp4V_2b1b2, sp4V_m2b1b2]
    ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;> simp

/-- Complex conjugation on `sp(4, ℂ)` preserving `sp(4, ℝ)`. -/
def sp4Conj (X : sp4C) : sp4C :=
  ⟨X.1.map star, by
    rw [LieAlgebra.Symplectic.mem_sp]
    have hX := (LieAlgebra.Symplectic.mem_sp X.1).mp X.2
    have hJ : (Matrix.J (Fin 2) ℂ).map star = Matrix.J (Fin 2) ℂ := by
      ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;> simp [Matrix.J]
    have hmul (A B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) :
        (A * B).map star = A.map star * B.map star := by
      ext i j; simp [Matrix.mul_apply]
    have hneg (A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) :
        (-A).map star = -A.map star := by
      ext i j; simp
    have h1 := congrArg (Matrix.map · star) hX
    simpa only [hmul, Matrix.transpose_map, hneg, hJ] using h1⟩

@[simp] theorem coe_sp4Conj (X : sp4C) :
    (sp4Conj X : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) = X.1.map star := (rfl)

/-- Conjugation `g X g⁻¹` by a symplectic matrix `g ∈ Sp(4, R)` preserves `sp(4, R)`. -/
theorem spConjAd_mem {R : Type*} [CommRing R] (g : Matrix.symplecticGroup (Fin 2) R)
    (X : LieAlgebra.Symplectic.sp (Fin 2) R) :
    g.1 * X.1 * (g⁻¹).1 ∈ LieAlgebra.Symplectic.sp (Fin 2) R := by
  rw [LieAlgebra.Symplectic.mem_sp]
  have hX := (LieAlgebra.Symplectic.mem_sp X.1).mp X.2
  have hgJ := SymplecticGroup.mem_iff'.mp g.2
  have h1 : g.1 * (g⁻¹).1 = 1 := by
    simpa only [Submonoid.coe_mul, OneMemClass.coe_one] using
      congrArg Subtype.val (mul_inv_cancel g)
  have hL : g.1ᵀ * Matrix.J (Fin 2) R = Matrix.J (Fin 2) R * (g⁻¹).1 := by
    calc g.1ᵀ * Matrix.J (Fin 2) R
        = (g.1ᵀ * Matrix.J (Fin 2) R * g.1) * (g⁻¹).1 := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, h1, Matrix.mul_one]
      _ = Matrix.J (Fin 2) R * (g⁻¹).1 := by rw [hgJ]
  have hR : Matrix.J (Fin 2) R * g.1 = (g⁻¹).1ᵀ * Matrix.J (Fin 2) R := by
    calc Matrix.J (Fin 2) R * g.1
        = (g⁻¹).1ᵀ * (g.1ᵀ * Matrix.J (Fin 2) R * g.1) := by
            rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.transpose_mul, h1,
              Matrix.transpose_one, Matrix.one_mul]
      _ = (g⁻¹).1ᵀ * Matrix.J (Fin 2) R := by rw [hgJ]
  calc (g.1 * X.1 * (g⁻¹).1)ᵀ * Matrix.J (Fin 2) R
      = (g⁻¹).1ᵀ * X.1ᵀ * (g.1ᵀ * Matrix.J (Fin 2) R) := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = (g⁻¹).1ᵀ * (X.1ᵀ * Matrix.J (Fin 2) R) * (g⁻¹).1 := by
          rw [hL, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
    _ = -((g⁻¹).1ᵀ * (Matrix.J (Fin 2) R * X.1) * (g⁻¹).1) := by
          rw [hX, Matrix.mul_neg, Matrix.neg_mul]
    _ = -(Matrix.J (Fin 2) R * (g.1 * X.1 * (g⁻¹).1)) := by
          rw [← Matrix.mul_assoc, ← hR]; simp only [Matrix.mul_assoc]

/-- Adjoint action `Ad(g)(X) = g X g⁻¹` on `sp(4, R)` as a Lie algebra automorphism. -/
def spConjAd {R : Type*} [CommRing R] (g : Matrix.symplecticGroup (Fin 2) R) :
    LieAlgebra.Symplectic.sp (Fin 2) R ≃ₗ⁅R⁆ LieAlgebra.Symplectic.sp (Fin 2) R where
  toFun X := ⟨g.1 * X.1 * (g⁻¹).1, spConjAd_mem g X⟩
  invFun X := ⟨(g⁻¹).1 * X.1 * g.1, by simpa only [inv_inv] using spConjAd_mem g⁻¹ X⟩
  left_inv X := by
    apply Subtype.ext
    have h2 : (g⁻¹).1 * g.1 = 1 := by
      simpa only [Submonoid.coe_mul, OneMemClass.coe_one] using
        congrArg Subtype.val (inv_mul_cancel g)
    simp only [Matrix.mul_assoc]
    calc (g⁻¹).1 * (g.1 * (X.1 * ((g⁻¹).1 * g.1)))
        = ((g⁻¹).1 * g.1) * (X.1 * ((g⁻¹).1 * g.1)) := by simp only [Matrix.mul_assoc]
      _ = X.1 := by rw [h2, Matrix.one_mul, Matrix.mul_one]
  right_inv X := by
    apply Subtype.ext
    have h1 : g.1 * (g⁻¹).1 = 1 := by
      simpa only [Submonoid.coe_mul, OneMemClass.coe_one] using
        congrArg Subtype.val (mul_inv_cancel g)
    simp only [Matrix.mul_assoc]
    calc g.1 * ((g⁻¹).1 * (X.1 * (g.1 * (g⁻¹).1)))
        = (g.1 * (g⁻¹).1) * (X.1 * (g.1 * (g⁻¹).1)) := by simp only [Matrix.mul_assoc]
      _ = X.1 := by rw [h1, Matrix.one_mul, Matrix.mul_one]
  map_add' X Y := Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul])
  map_smul' c X := Subtype.ext (by simp)
  map_lie' {X Y} := by
    apply Subtype.ext
    have h2 : (g⁻¹).1 * g.1 = 1 := by
      simpa only [Submonoid.coe_mul, OneMemClass.coe_one] using
        congrArg Subtype.val (inv_mul_cancel g)
    have hmul (U V : LieAlgebra.Symplectic.sp (Fin 2) R) :
        g.1 * (U.1 * (V.1 * (g⁻¹).1)) = g.1 * (U.1 * ((g⁻¹).1 * (g.1 * (V.1 * (g⁻¹).1)))) := by
      rw [← Matrix.mul_assoc (g⁻¹).1 g.1, h2, Matrix.one_mul]
    simp only [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.mul_assoc]
    rw [hmul X Y, hmul Y X]

@[simp] theorem coe_spConjAd {R : Type*} [CommRing R] (g : Matrix.symplecticGroup (Fin 2) R)
    (X : LieAlgebra.Symplectic.sp (Fin 2) R) :
    (spConjAd g X : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R) = g.1 * X.1 * (g⁻¹).1 :=
  (rfl)

theorem spConjAd_mul {R : Type*} [CommRing R] (g h : Matrix.symplecticGroup (Fin 2) R) :
    spConjAd (g * h) = (spConjAd h).trans (spConjAd g) := by
  ext1 X; apply Subtype.ext; simp [coe_spConjAd, Matrix.mul_assoc]

/-- Cayley exponential group element `exp(θ (v̄ - v))` in `Sp(4, ℂ)`. -/
def cayleyExp (v : sp4C) (θ : ℝ) : Matrix.symplecticGroup (Fin 2) ℂ :=
  ⟨NormedSpace.exp (θ • (sp4Conj v - v).1),
    (Matrix.forall_exp_smul_mem_symplecticGroup_iff_mem_sp (sp4Conj v - v).1).mpr
      (sp4Conj v - v).2 θ⟩

private theorem cayleyExp_inv (v : sp4C) (θ : ℝ) : (cayleyExp v θ)⁻¹ = cayleyExp v (-θ) := by
  refine (eq_inv_of_mul_eq_one_right (Subtype.ext ?_)).symm
  change NormedSpace.exp (θ • (sp4Conj v - v).1) * NormedSpace.exp ((-θ) • (sp4Conj v - v).1) = 1
  rw [← Matrix.exp_add_of_commute _ _
    ((Commute.smul_left (Commute.smul_right rfl _) _)), ← add_smul, add_neg_cancel, zero_smul,
    NormedSpace.exp_zero]

/-- Cayley transform `c_{β₂}` on `sp(4, ℂ)`. -/
def cayleyBeta2 : sp4C ≃ₗ⁅ℂ⁆ sp4C := spConjAd (cayleyExp sp4V_b2 (Real.pi / 4))
/-- Cayley transform `c_{2β₁+β₂}` on `sp(4, ℂ)`. -/
def cayley2Beta1Beta2 : sp4C ≃ₗ⁅ℂ⁆ sp4C := spConjAd (cayleyExp sp4V_2b1b2 (Real.pi / 4))

private def cayleyBlockMat (k : Fin 2) (θ : ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  Matrix.of fun a b ↦ match a, b with
    | .inl i, .inl j => if i = j then (if i = k then (Real.cos θ : ℂ) else 1) else 0
    | .inr i, .inr j => if i = j then (if i = k then (Real.cos θ : ℂ) else 1) else 0
    | .inl i, .inr j => if i = k ∧ j = k then -Complex.I * (Real.sin θ : ℂ) else 0
    | .inr i, .inl j => if i = k ∧ j = k then -Complex.I * (Real.sin θ : ℂ) else 0

private lemma sp4Conj_sub_b2 :
    (sp4Conj sp4V_b2 - sp4V_b2).1 =
      (-Complex.I) • (spRealToComplex sp4X_a2 + spRealToComplex sp4Xm_a2).1 := by
  ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;> simp [sp4V_b2, map_ofNat] <;> ring

private lemma sp4Conj_sub_2b1b2 :
    (sp4Conj sp4V_2b1b2 - sp4V_2b1b2).1 =
      (-Complex.I) • (spRealToComplex sp4X_2a1a2 + spRealToComplex sp4Xm_2a1a2).1 := by
  ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;> simp [sp4V_2b1b2, map_ofNat] <;> ring

private lemma cayleyExp_b2_eq (θ : ℝ) :
    (cayleyExp sp4V_b2 θ).1 = cayleyBlockMat 1 θ := by
  change NormedSpace.exp (θ • (sp4Conj sp4V_b2 - sp4V_b2).1) = cayleyBlockMat 1 θ
  rw [sp4Conj_sub_b2]
  have hexp := matrix_exp_smul_of_cube_eq_neg
    ((-Complex.I) • (spRealToComplex sp4X_a2 + spRealToComplex sp4Xm_a2).1) (by
      ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
        simp [pow_succ, matrix_mul_apply_fin2sumC]) θ
  rw [hexp]
  ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
    simp [cayleyBlockMat, pow_two, matrix_mul_apply_fin2sumC, Complex.real_smul] <;> ring

private lemma cayleyExp_2b1b2_eq (θ : ℝ) :
    (cayleyExp sp4V_2b1b2 θ).1 = cayleyBlockMat 0 θ := by
  change NormedSpace.exp (θ • (sp4Conj sp4V_2b1b2 - sp4V_2b1b2).1) = cayleyBlockMat 0 θ
  rw [sp4Conj_sub_2b1b2]
  have hexp := matrix_exp_smul_of_cube_eq_neg
    ((-Complex.I) • (spRealToComplex sp4X_2a1a2 + spRealToComplex sp4Xm_2a1a2).1) (by
      ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
        simp [pow_succ, matrix_mul_apply_fin2sumC]) θ
  rw [hexp]
  ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
    simp [cayleyBlockMat, pow_two, matrix_mul_apply_fin2sumC, Complex.real_smul] <;> ring

/-- `c_{β₂}` and `c_{2β₁+β₂}` commute as automorphisms of `sp(4, ℂ)`. -/
theorem cayleyBeta2_comm :
    cayleyBeta2.trans cayley2Beta1Beta2 = cayley2Beta1Beta2.trans cayleyBeta2 := by
  have hcomm : cayleyExp sp4V_2b1b2 (Real.pi / 4) * cayleyExp sp4V_b2 (Real.pi / 4) =
      cayleyExp sp4V_b2 (Real.pi / 4) * cayleyExp sp4V_2b1b2 (Real.pi / 4) := by
    apply Subtype.ext
    change (cayleyExp sp4V_2b1b2 (Real.pi / 4)).1 * (cayleyExp sp4V_b2 (Real.pi / 4)).1 =
      (cayleyExp sp4V_b2 (Real.pi / 4)).1 * (cayleyExp sp4V_2b1b2 (Real.pi / 4)).1
    rw [cayleyExp_b2_eq, cayleyExp_2b1b2_eq]
    ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
      simp [cayleyBlockMat, matrix_mul_apply_fin2sumC]
  rw [cayleyBeta2, cayley2Beta1Beta2, ← spConjAd_mul, hcomm, spConjAd_mul]

private lemma cos_pi_div_four_mul_self_C :
    (Real.cos (Real.pi / 4) : ℂ) * (Real.cos (Real.pi / 4) : ℂ) = 1 / 2 := by
  have h : Real.cos (Real.pi / 4) * Real.cos (Real.pi / 4) = 1 / 2 := by
    rw [Real.cos_pi_div_four, div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]
    norm_num
  simpa using congrArg Complex.ofReal h

@[local simp] private lemma sqrt_two_div_two_mul_self :
    Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = 2⁻¹ := by
  rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]; norm_num

@[local simp] private lemma mul_sqrt_two_div_two_mul_self (x : ℝ) :
    x * (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = x * 2⁻¹ := by
  rw [mul_assoc, sqrt_two_div_two_mul_self]

private lemma cayleyBeta2_cartan :
    cayleyBeta2 (spRealToComplex (sp4U 0 + sp4U 3)) = spRealToComplex (sp4U 0 + sp4U 3) ∧
    cayleyBeta2 (spRealToComplex (sp4U 0 - sp4U 3)) = Complex.I • spRealToComplex sp4H2 ∧
    cayleyBeta2 (Complex.I • spRealToComplex sp4H1) = Complex.I • spRealToComplex sp4H1 := by
  rw [sp4U_basis_relations.1, sp4U_basis_relations.2.2.2]
  refine ⟨?_, ?_, ?_⟩ <;> apply Subtype.ext <;>
    rw [cayleyBeta2, coe_spConjAd, cayleyExp_inv, cayleyExp_b2_eq, cayleyExp_b2_eq] <;>
    ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
    apply Complex.ext <;> simp [cayleyBlockMat, matrix_mul_apply_fin2sumC] <;> ring

private lemma cayley2Beta1Beta2_cartan :
    cayley2Beta1Beta2 (spRealToComplex (sp4U 0 - sp4U 3)) = spRealToComplex (sp4U 0 - sp4U 3) ∧
    cayley2Beta1Beta2 (spRealToComplex (sp4U 0 + sp4U 3)) = Complex.I • spRealToComplex sp4H1 ∧
    cayley2Beta1Beta2 (Complex.I • spRealToComplex sp4H2) = Complex.I • spRealToComplex sp4H2 := by
  rw [sp4U_basis_relations.1, sp4U_basis_relations.2.2.2]
  refine ⟨?_, ?_, ?_⟩ <;> apply Subtype.ext <;>
    rw [cayley2Beta1Beta2, coe_spConjAd, cayleyExp_inv, cayleyExp_2b1b2_eq, cayleyExp_2b1b2_eq] <;>
    ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
    apply Complex.ext <;> simp [cayleyBlockMat, matrix_mul_apply_fin2sumC] <;> ring

/-- Commutative diamond `(\ref{CayleyOnCartanSubgroups})` on the four Cartan subalgebras. -/
theorem cayley_cartan_diamond :
    cayleyBeta2 (spRealToComplex (sp4U 0 + sp4U 3)) = spRealToComplex (sp4U 0 + sp4U 3) ∧
    cayleyBeta2 (spRealToComplex (sp4U 0 - sp4U 3)) = Complex.I • spRealToComplex sp4H2 ∧
    cayley2Beta1Beta2 (spRealToComplex (sp4U 0 - sp4U 3)) = spRealToComplex (sp4U 0 - sp4U 3) ∧
    cayley2Beta1Beta2 (spRealToComplex (sp4U 0 + sp4U 3)) = Complex.I • spRealToComplex sp4H1 ∧
    cayleyBeta2 (Complex.I • spRealToComplex sp4H1) = Complex.I • spRealToComplex sp4H1 ∧
    cayley2Beta1Beta2 (Complex.I • spRealToComplex sp4H2) = Complex.I • spRealToComplex sp4H2 :=
  ⟨cayleyBeta2_cartan.1, cayleyBeta2_cartan.2.1,
   cayley2Beta1Beta2_cartan.1, cayley2Beta1Beta2_cartan.2.1,
   cayleyBeta2_cartan.2.2, cayley2Beta1Beta2_cartan.2.2⟩

/-- Compatibility of simple roots `αᵢ ∘ (c_{β₂} c_{2β₁+β₂}) = βᵢ` and root vectors
`(\ref{V1})-(\ref{V3})`. -/
theorem cayley_root_compat (t₁ t₂ : ℂ) :
    (cayleyBeta2.trans cayley2Beta1Beta2) (sp4TC t₁ t₂) =
      (Complex.I * t₁) • spRealToComplex sp4H1 + (Complex.I * t₂) • spRealToComplex sp4H2 ∧
    sp4Alpha1 (Complex.I * t₁, Complex.I * t₂) = sp4Beta1 (t₁, t₂) ∧
    sp4Alpha2 (Complex.I * t₁, Complex.I * t₂) = sp4Beta2 (t₁, t₂) := by
  have h1 := cayley_cartan_diamond.1
  have h2 := cayley_cartan_diamond.2.1
  have h3 := cayley_cartan_diamond.2.2.2.1
  have h4 := cayley_cartan_diamond.2.2.2.2.2
  refine ⟨?_, by simp; ring, by simp; ring⟩
  rw [LieEquiv.trans_apply, sp4TC, map_add, map_smul, map_smul, h1, h2, map_add, map_smul,
    map_smul, h3, h4, smul_smul, smul_smul, mul_comm t₁ Complex.I, mul_comm t₂ Complex.I]

private lemma cayleyTotal_apply (X : sp4C) :
    ((cayleyBeta2.trans cayley2Beta1Beta2) X).1 =
      (1 / 2 : ℂ) • (Matrix.fromBlocks 1 ((-Complex.I) • 1) ((-Complex.I) • 1) 1 * X.1 *
        Matrix.fromBlocks 1 (Complex.I • 1) (Complex.I • 1) 1) := by
  rw [cayleyBeta2, cayley2Beta1Beta2, ← spConjAd_mul, coe_spConjAd]
  have hinv : ((cayleyExp sp4V_2b1b2 (Real.pi / 4) * cayleyExp sp4V_b2 (Real.pi / 4))⁻¹).1 =
      (cayleyExp sp4V_b2 (-(Real.pi / 4))).1 * (cayleyExp sp4V_2b1b2 (-(Real.pi / 4))).1 := by
    rw [DivisionMonoid.mul_inv_rev, cayleyExp_inv, cayleyExp_inv]; rfl
  have hL : (cayleyExp sp4V_2b1b2 (Real.pi / 4) * cayleyExp sp4V_b2 (Real.pi / 4)).1 =
      (Real.cos (Real.pi / 4) : ℂ) •
        Matrix.fromBlocks 1 ((-Complex.I) • 1) ((-Complex.I) • 1) 1 := by
    change (cayleyExp sp4V_2b1b2 (Real.pi / 4)).1 * (cayleyExp sp4V_b2 (Real.pi / 4)).1 = _
    rw [cayleyExp_2b1b2_eq, cayleyExp_b2_eq]
    ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
      simp [cayleyBlockMat, matrix_mul_apply_fin2sumC, mul_comm]
  have hR : ((cayleyExp sp4V_2b1b2 (Real.pi / 4) * cayleyExp sp4V_b2 (Real.pi / 4))⁻¹).1 =
      (Real.cos (Real.pi / 4) : ℂ) •
        Matrix.fromBlocks 1 (Complex.I • 1) (Complex.I • 1) 1 := by
    rw [hinv, cayleyExp_b2_eq, cayleyExp_2b1b2_eq]
    ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
      simp [cayleyBlockMat, matrix_mul_apply_fin2sumC, mul_comm]
  rw [hL, hR, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul, cos_pi_div_four_mul_self_C]

private lemma cayleyTotal_entry (X : sp4C) (a b : Fin 2 ⊕ Fin 2) :
    ((cayleyBeta2.trans cayley2Beta1Beta2) X).1 a b =
      (2⁻¹ : ℂ) * match a, b with
      | .inl i, .inl j =>
          (X.1 (.inl i) (.inl j) - Complex.I * X.1 (.inr i) (.inl j)) +
            Complex.I * (X.1 (.inl i) (.inr j) - Complex.I * X.1 (.inr i) (.inr j))
      | .inl i, .inr j =>
          Complex.I * (X.1 (.inl i) (.inl j) - Complex.I * X.1 (.inr i) (.inl j)) +
            (X.1 (.inl i) (.inr j) - Complex.I * X.1 (.inr i) (.inr j))
      | .inr i, .inl j =>
          (-Complex.I * X.1 (.inl i) (.inl j) + X.1 (.inr i) (.inl j)) +
            Complex.I * (-Complex.I * X.1 (.inl i) (.inr j) + X.1 (.inr i) (.inr j))
      | .inr i, .inr j =>
          Complex.I * (-Complex.I * X.1 (.inl i) (.inl j) + X.1 (.inr i) (.inl j)) +
            (-Complex.I * X.1 (.inl i) (.inr j) + X.1 (.inr i) (.inr j)) := by
  rw [cayleyTotal_apply]
  rcases a with i | i <;> rcases b with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [matrix_mul_apply_fin2sumC] <;> ring

private lemma cayley_on_v_b2 :
    (cayleyBeta2.trans cayley2Beta1Beta2) sp4V_b2 = Complex.I • spRealToComplex sp4X_a2 := by
  apply Subtype.ext; ext a b; rw [cayleyTotal_entry]
  rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;>
    apply Complex.ext <;> simp [sp4V_b2]; ring

private lemma cayley_on_v_2b1b2 :
    (cayleyBeta2.trans cayley2Beta1Beta2) sp4V_2b1b2 = Complex.I • spRealToComplex sp4X_2a1a2 := by
  apply Subtype.ext; ext a b; rw [cayleyTotal_entry]
  rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;>
    apply Complex.ext <;> simp [sp4V_2b1b2]; ring

private lemma cayley_on_v_b1b2 :
    (cayleyBeta2.trans cayley2Beta1Beta2) sp4V_b1b2 = spRealToComplex sp4X_a1a2 := by
  apply Subtype.ext; ext a b; rw [cayleyTotal_entry]
  rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;>
    apply Complex.ext <;> simp [sp4V_b1b2] <;> ring

private lemma cayley_on_v_b1 :
    (cayleyBeta2.trans cayley2Beta1Beta2) sp4V_b1 = spRealToComplex sp4X_a1 := by
  apply Subtype.ext; ext a b; rw [cayleyTotal_entry]
  dsimp only [sp4V_b1]; rw [sp4U1_complex_eq, sp4U2_complex_eq]
  rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;>
    apply Complex.ext <;> simp <;> ring

theorem cayley_on_root_vectors :
    (cayleyBeta2.trans cayley2Beta1Beta2) sp4V_b2 = Complex.I • spRealToComplex sp4X_a2 ∧
    (cayleyBeta2.trans cayley2Beta1Beta2) sp4V_2b1b2 = Complex.I • spRealToComplex sp4X_2a1a2 ∧
    (cayleyBeta2.trans cayley2Beta1Beta2) sp4V_b1b2 = spRealToComplex sp4X_a1a2 ∧
    (cayleyBeta2.trans cayley2Beta1Beta2) sp4V_b1 = spRealToComplex sp4X_a1 :=
  ⟨cayley_on_v_b2, cayley_on_v_2b1b2, cayley_on_v_b1b2, cayley_on_v_b1⟩

/-! ### Section 2.2.3: Weyl Group and Nilpotent Radicals -/

/-- `U(2)` preimage `[[0, 1], [-1, 0]]` of simple Weyl reflection `w_{α₁}`. -/
def wAlpha1U2 : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨Matrix.of (fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0),
    by rw [Matrix.mem_unitaryGroup_iff]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply]⟩

/-- `U(2)` preimage `diag(1, i)` of simple Weyl reflection `w_{α₂}`. -/
def wAlpha2U2 : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨Matrix.diagonal ![1, Complex.I], by
    rw [Matrix.mem_unitaryGroup_iff]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

/-- `U(2)` preimage `diag(-i, -i)` of longest Weyl element `w₀ = w_{α₂} w_{α₁} w_{α₂} w_{α₁}`. -/
@[expose] def w0U2 : Matrix.unitaryGroup (Fin 2) ℂ := wAlpha2U2 * wAlpha1U2 * wAlpha2U2 * wAlpha1U2

@[simp] theorem coe_wAlpha1U2 (i j : Fin 2) :
    (wAlpha1U2 : Matrix (Fin 2) (Fin 2) ℂ) i j =
      if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0 := (rfl)

@[simp] theorem coe_wAlpha2U2 :
    (wAlpha2U2 : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal ![1, Complex.I] := (rfl)

@[simp] theorem coe_w0U2 :
    (w0U2 : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal ![-Complex.I, -Complex.I] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [w0U2, Matrix.mul_apply, Fin.sum_univ_two]

/-- Simple Weyl reflection `w_{α₁}` in `Sp(4, ℝ)`. -/
@[expose] def wAlpha1 : Matrix.symplecticGroup (Fin 2) ℝ := embedK wAlpha1U2
/-- Simple Weyl reflection `w_{α₂}` in `Sp(4, ℝ)`. -/
@[expose] def wAlpha2 : Matrix.symplecticGroup (Fin 2) ℝ := embedK wAlpha2U2
/-- Longest Weyl element `w₀` in `Sp(4, ℝ)`. -/
@[expose] def w0Sp4 : Matrix.symplecticGroup (Fin 2) ℝ := wAlpha2 * wAlpha1 * wAlpha2 * wAlpha1

theorem embedK_wAlpha1U2 : embedK wAlpha1U2 = wAlpha1 := (rfl)
theorem embedK_wAlpha2U2 : embedK wAlpha2U2 = wAlpha2 := (rfl)
theorem embedK_w0U2 : embedK w0U2 = w0Sp4 := by
  simp only [w0U2, w0Sp4, map_mul, embedK_wAlpha1U2, embedK_wAlpha2U2]

private lemma coe_embedK_inv (u : Matrix.unitaryGroup (Fin 2) ℂ) :
    ((embedK u)⁻¹).1 = (embedK u).1ᵀ := by
  have h : (embedK u)⁻¹ = embedK u⁻¹ := (map_inv embedK u).symm
  rw [h, coe_embedK, coe_embedK]
  ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
    simp [embedKMat_apply]

@[simp] theorem w0Sp4_eq_J :
    (w0Sp4 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) = Matrix.J (Fin 2) ℝ := by
  rw [← embedK_w0U2, coe_embedK, coe_w0U2, embedKMat_apply]
  ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;> simp [Matrix.J]

/-- Exponential formulas `w_{α₁} = exp(π U₂)` and `w_{α₂} = exp((π/2)(U₀ - U₃))`
(`(\ref{Sp4Weyl})`). -/
theorem wAlpha1_eq_exp :
    (wAlpha1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) =
      NormedSpace.exp (Real.pi • (sp4U 2).1) := by
  have hexp := matrix_exp_smul_of_cube_eq_neg (sp4X_a1 - sp4Xm_a1).1 (by
    ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
      simp [pow_succ, matrix_mul_apply_fin2sum]) (Real.pi / 2)
  have hU : Real.pi • (sp4U 2).1 = (Real.pi / 2) • (sp4X_a1 - sp4Xm_a1).1 := by
    ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
      simp [u2GenMat, pauliMatrix, Complex.div_re, Complex.div_im] <;> ring
  rw [hU, hexp, Real.cos_pi_div_two, Real.sin_pi_div_two]
  ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
    simp [wAlpha1, embedKMat_apply, pow_two, matrix_mul_apply_fin2sum]

theorem wAlpha2_eq_exp :
    (wAlpha2 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) =
      NormedSpace.exp ((Real.pi / 2) • (sp4U 0 - sp4U 3).1) := by
  have hexp := matrix_exp_smul_of_cube_eq_neg (sp4U 0 - sp4U 3).1 (by
    ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
      simp [pow_succ, matrix_mul_apply_fin2sum, u2GenMat, pauliMatrix, Complex.div_re,
        Complex.div_im] <;> norm_num) (Real.pi / 2)
  rw [hexp, Real.cos_pi_div_two, Real.sin_pi_div_two]
  ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
    simp [wAlpha2, embedKMat_apply, pow_two, matrix_mul_apply_fin2sum, u2GenMat, pauliMatrix,
      Complex.div_re, Complex.div_im] <;> norm_num

/-- Weyl reflections on Cartan elements `t₁ H₁ + t₂ H₂`. -/
theorem sp4Weyl_conj_cartan (t₁ t₂ : ℝ) :
    spConjAd wAlpha1 (t₁ • sp4H1 + t₂ • sp4H2) = t₂ • sp4H1 + t₁ • sp4H2 ∧
    spConjAd wAlpha2 (t₁ • sp4H1 + t₂ • sp4H2) = t₁ • sp4H1 + (-t₂) • sp4H2 ∧
    spConjAd w0Sp4 (t₁ • sp4H1 + t₂ • sp4H2) = (-t₁) • sp4H1 + (-t₂) • sp4H2 := by
  refine ⟨?_, ?_, ?_⟩
  · apply Subtype.ext
    rw [coe_spConjAd, show wAlpha1 = embedK wAlpha1U2 from rfl, coe_embedK_inv]
    ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
      simp [matrix_mul_apply_fin2sum, embedKMat_apply]
  · apply Subtype.ext
    rw [coe_spConjAd, show wAlpha2 = embedK wAlpha2U2 from rfl, coe_embedK_inv]
    ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
      simp [matrix_mul_apply_fin2sum, embedKMat_apply]
  · apply Subtype.ext
    rw [coe_spConjAd, ← embedK_w0U2, coe_embedK_inv, embedK_w0U2, w0Sp4_eq_J]
    ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
      simp [matrix_mul_apply_fin2sum, Matrix.J]

/-- Simple Weyl reflection `w_{α₁}` on weight coordinates `(λ₁, λ₂)`. -/
@[expose] def sp4Weyl1Weight (lam : ℂ × ℂ) : ℂ × ℂ := (lam.2, lam.1)
/-- Simple Weyl reflection `w_{α₂}` on weight coordinates `(λ₁, λ₂)`. -/
@[expose] def sp4Weyl2Weight (lam : ℂ × ℂ) : ℂ × ℂ := (lam.1, -lam.2)
/-- Simple Weyl reflection `w_{α₁}` on simple-root coordinates `(n₁, n₂)`. -/
@[expose] def sp4Weyl1Root (n : ℂ × ℂ) : ℂ × ℂ := (2 * n.2 - n.1, n.2)
/-- Simple Weyl reflection `w_{α₂}` on simple-root coordinates `(n₁, n₂)`. -/
@[expose] def sp4Weyl2Root (n : ℂ × ℂ) : ℂ × ℂ := (n.1, n.1 - n.2)

theorem sp4Weyl_root_coord_compat (n₁ n₂ t₁ t₂ : ℂ) :
    (let p := sp4Weyl1Root (n₁, n₂); p.1 * sp4Alpha1 (t₁, t₂) + p.2 * sp4Alpha2 (t₁, t₂)) =
      n₁ * sp4Alpha1 (sp4Weyl1Weight (t₁, t₂)) + n₂ * sp4Alpha2 (sp4Weyl1Weight (t₁, t₂)) ∧
    (let p := sp4Weyl2Root (n₁, n₂); p.1 * sp4Alpha1 (t₁, t₂) + p.2 * sp4Alpha2 (t₁, t₂)) =
      n₁ * sp4Alpha1 (sp4Weyl2Weight (t₁, t₂)) + n₂ * sp4Alpha2 (sp4Weyl2Weight (t₁, t₂)) := by
  simp [sp4Weyl1Root, sp4Weyl2Root, sp4Weyl1Weight, sp4Weyl2Weight]; constructor <;> ring

private lemma mem_span_pos_iff (X : LieAlgebra.Symplectic.sp (Fin 2) ℝ) :
    X ∈ Submodule.span ℝ ({sp4X_a1, sp4X_a2, sp4X_a1a2, sp4X_2a1a2} : Set _) ↔
      X.1 (.inl 0) (.inl 0) = 0 ∧ X.1 (.inl 1) (.inl 1) = 0 ∧ X.1 (.inl 1) (.inl 0) = 0 ∧
      X.1 (.inr 0) (.inl 0) = 0 ∧ X.1 (.inr 0) (.inl 1) = 0 ∧ X.1 (.inr 1) (.inl 1) = 0 := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem _ hx => rcases hx with rfl | rfl | rfl | rfl <;> simp
    | zero => simp
    | add _ _ _ _ hx hy => simp [hx, hy]
    | smul c _ _ hx => simp [hx]
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    have hsp := (Matrix.mem_symplecticLieAlgebra_iff X.1).mp X.2
    have heq : X = X.1 (.inl 0) (.inl 1) • sp4X_a1 + X.1 (.inl 1) (.inr 1) • sp4X_a2 +
        X.1 (.inl 1) (.inr 0) • sp4X_a1a2 + X.1 (.inl 0) (.inr 0) • sp4X_2a1a2 := by
      apply Subtype.ext; ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
        simp [h1, h2, h3, h4, h5, h6, hsp.1 0 1, hsp.2.1 1 0, hsp.2.2 0 0, hsp.2.2 0 1,
          hsp.2.2 1 0, hsp.2.2 1 1]
    rw [heq]
    repeat' apply Submodule.add_mem
    all_goals exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

private lemma mem_span_neg_iff (X : LieAlgebra.Symplectic.sp (Fin 2) ℝ) :
    X ∈ Submodule.span ℝ ({sp4Xm_a1, sp4Xm_a2, sp4Xm_a1a2, sp4Xm_2a1a2} : Set _) ↔
      spTranspose X ∈ Submodule.span ℝ ({sp4X_a1, sp4X_a2, sp4X_a1a2, sp4X_2a1a2} : Set _) := by
  have ht1 : spTranspose sp4Xm_a1 = sp4X_a1 := by
    apply Subtype.ext; ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;> simp [spTranspose]
  have ht2 : spTranspose sp4Xm_a2 = sp4X_a2 := by
    apply Subtype.ext; ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;> simp [spTranspose]
  have ht3 : spTranspose sp4Xm_a1a2 = sp4X_a1a2 := by
    apply Subtype.ext; ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;> simp [spTranspose]
  have ht4 : spTranspose sp4Xm_2a1a2 = sp4X_2a1a2 := by
    apply Subtype.ext; ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;> simp [spTranspose]
  have hinv (Z : LieAlgebra.Symplectic.sp (Fin 2) ℝ) : spTranspose (spTranspose Z) = Z :=
    Subtype.ext (Matrix.transpose_transpose _)
  have hp1 : spTranspose sp4X_a1 = sp4Xm_a1 := by rw [← ht1, hinv]
  have hp2 : spTranspose sp4X_a2 = sp4Xm_a2 := by rw [← ht2, hinv]
  have hp3 : spTranspose sp4X_a1a2 = sp4Xm_a1a2 := by rw [← ht3, hinv]
  have hp4 : spTranspose sp4X_2a1a2 = sp4Xm_2a1a2 := by rw [← ht4, hinv]
  have hmap (S T : Set (LieAlgebra.Symplectic.sp (Fin 2) ℝ))
      (hs : ∀ s ∈ S, spTranspose s ∈ Submodule.span ℝ T) :
      ∀ Y ∈ Submodule.span ℝ S, spTranspose Y ∈ Submodule.span ℝ T := by
    intro Y hY
    induction hY using Submodule.span_induction with
    | mem x hx => exact hs x hx
    | zero => exact (Subtype.ext Matrix.transpose_zero : spTranspose 0 = 0) ▸ Submodule.zero_mem _
    | add x y _ _ hx hy =>
        exact (Subtype.ext (Matrix.transpose_add _ _) :
          spTranspose (x + y) = spTranspose x + spTranspose y) ▸ Submodule.add_mem _ hx hy
    | smul c x _ hx =>
        exact (Subtype.ext (Matrix.transpose_smul _ _) :
          spTranspose (c • x) = c • spTranspose x) ▸ Submodule.smul_mem _ _ hx
  constructor <;> intro h
  · exact hmap ({sp4Xm_a1, sp4Xm_a2, sp4Xm_a1a2, sp4Xm_2a1a2} : Set _)
      ({sp4X_a1, sp4X_a2, sp4X_a1a2, sp4X_2a1a2} : Set _)
      (fun s hs ↦ by rcases hs with rfl | rfl | rfl | rfl <;>
        exact Submodule.subset_span (by simp [ht1, ht2, ht3, ht4])) X h
  · exact hinv X ▸ hmap ({sp4X_a1, sp4X_a2, sp4X_a1a2, sp4X_2a1a2} : Set _)
      ({sp4Xm_a1, sp4Xm_a2, sp4Xm_a1a2, sp4Xm_2a1a2} : Set _)
      (fun s hs ↦ by rcases hs with rfl | rfl | rfl | rfl <;>
        exact Submodule.subset_span (by simp [hp1, hp2, hp3, hp4])) (spTranspose X) h

/-- Positive nilpotent radical `n` of `sp(4, ℝ)`. -/
def sp4NilradPos : LieSubalgebra ℝ (LieAlgebra.Symplectic.sp (Fin 2) ℝ) :=
  { Submodule.span ℝ {sp4X_a1, sp4X_a2, sp4X_a1a2, sp4X_2a1a2} with
    lie_mem' := fun {x y} hx hy ↦ by
      change x ∈ Submodule.span ℝ _ at hx
      change y ∈ Submodule.span ℝ _ at hy
      change ⁅x, y⁆ ∈ Submodule.span ℝ _
      rw [mem_span_pos_iff] at hx hy ⊢
      rcases hx with ⟨x1, x2, x3, x4, x5, x6⟩; rcases hy with ⟨y1, y2, y3, y4, y5, y6⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket,
          matrix_mul_apply_fin2sum, x1, x2, x3, x4, x5, x6, y1, y2, y3, y4, y5, y6,
          ((Matrix.mem_symplecticLieAlgebra_iff x.1).mp x.2).2.1 1 0,
          ((Matrix.mem_symplecticLieAlgebra_iff y.1).mp y.2).2.1 1 0,
          ((Matrix.mem_symplecticLieAlgebra_iff x.1).mp x.2).2.2 0 0,
          ((Matrix.mem_symplecticLieAlgebra_iff x.1).mp x.2).2.2 0 1,
          ((Matrix.mem_symplecticLieAlgebra_iff x.1).mp x.2).2.2 1 0,
          ((Matrix.mem_symplecticLieAlgebra_iff x.1).mp x.2).2.2 1 1,
          ((Matrix.mem_symplecticLieAlgebra_iff y.1).mp y.2).2.2 0 0,
          ((Matrix.mem_symplecticLieAlgebra_iff y.1).mp y.2).2.2 0 1,
          ((Matrix.mem_symplecticLieAlgebra_iff y.1).mp y.2).2.2 1 0,
          ((Matrix.mem_symplecticLieAlgebra_iff y.1).mp y.2).2.2 1 1] }

/-- Negative nilpotent radical `n̄` of `sp(4, ℝ)`. -/
def sp4NilradNeg : LieSubalgebra ℝ (LieAlgebra.Symplectic.sp (Fin 2) ℝ) :=
  { Submodule.span ℝ {sp4Xm_a1, sp4Xm_a2, sp4Xm_a1a2, sp4Xm_2a1a2} with
    lie_mem' := fun {x y} hx hy ↦ by
      change x ∈ Submodule.span ℝ _ at hx
      change y ∈ Submodule.span ℝ _ at hy
      change ⁅x, y⁆ ∈ Submodule.span ℝ _
      rw [mem_span_neg_iff] at hx hy ⊢
      have hbr : spTranspose ⁅x, y⁆ = -⁅spTranspose x, spTranspose y⁆ := by
        apply Subtype.ext; simp [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket,
          Matrix.transpose_sub, Matrix.transpose_mul]
      rw [hbr]
      exact Submodule.neg_mem _ (sp4NilradPos.lie_mem hx hy) }

/-- Intersection `n̄ ∩ Ad(w_{αᵢ})⁻¹ n = ℝ X_{-αᵢ}`. -/
theorem sp4_nilrad_inter_weyl (X : LieAlgebra.Symplectic.sp (Fin 2) ℝ) :
    ((X ∈ sp4NilradNeg ∧ spConjAd wAlpha1 X ∈ sp4NilradPos) ↔
      X ∈ Submodule.span ℝ ({sp4Xm_a1} : Set _)) ∧
    ((X ∈ sp4NilradNeg ∧ spConjAd wAlpha2 X ∈ sp4NilradPos) ↔
      X ∈ Submodule.span ℝ ({sp4Xm_a2} : Set _)) := by
  have hmemN : ∀ Z, Z ∈ sp4NilradNeg ↔
      Z = Z.1 (.inl 1) (.inl 0) • sp4Xm_a1 + Z.1 (.inr 1) (.inl 1) • sp4Xm_a2 +
          Z.1 (.inr 0) (.inl 1) • sp4Xm_a1a2 + Z.1 (.inr 0) (.inl 0) • sp4Xm_2a1a2 := fun Z ↦ by
    constructor
    · intro h
      change Z ∈ Submodule.span ℝ _ at h
      rw [mem_span_neg_iff, mem_span_pos_iff] at h
      rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
      simp only [spTranspose, Matrix.transpose_apply] at h1 h2 h3 h4 h5 h6
      have hspZ := (Matrix.mem_symplecticLieAlgebra_iff Z.1).mp Z.2
      apply Subtype.ext; ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
        simp [h1, h2, h3, h4, h5, h6, hspZ.1 0 1, hspZ.2.1 0 1, hspZ.2.2 0 0, hspZ.2.2 0 1,
          hspZ.2.2 1 0, hspZ.2.2 1 1]
    · intro h; rw [h]
      change _ ∈ Submodule.span ℝ _
      repeat' apply Submodule.add_mem
      all_goals exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  have hw1_a1 : spConjAd wAlpha1 sp4Xm_a1 = -sp4X_a1 := by
    apply Subtype.ext; rw [coe_spConjAd, show wAlpha1 = embedK wAlpha1U2 from rfl, coe_embedK_inv]
    ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
      simp [matrix_mul_apply_fin2sum, embedKMat_apply]
  have hw1_a2 : spConjAd wAlpha1 sp4Xm_a2 = sp4Xm_2a1a2 := by
    apply Subtype.ext; rw [coe_spConjAd, show wAlpha1 = embedK wAlpha1U2 from rfl, coe_embedK_inv]
    ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
      simp [matrix_mul_apply_fin2sum, embedKMat_apply]
  have hw1_a1a2 : spConjAd wAlpha1 sp4Xm_a1a2 = -sp4Xm_a1a2 := by
    apply Subtype.ext; rw [coe_spConjAd, show wAlpha1 = embedK wAlpha1U2 from rfl, coe_embedK_inv]
    ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
      simp [matrix_mul_apply_fin2sum, embedKMat_apply]
  have hw1_2a1a2 : spConjAd wAlpha1 sp4Xm_2a1a2 = sp4Xm_a2 := by
    apply Subtype.ext; rw [coe_spConjAd, show wAlpha1 = embedK wAlpha1U2 from rfl, coe_embedK_inv]
    ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
      simp [matrix_mul_apply_fin2sum, embedKMat_apply]
  have hw2_a1 : spConjAd wAlpha2 sp4Xm_a1 = -sp4Xm_a1a2 := by
    apply Subtype.ext; rw [coe_spConjAd, show wAlpha2 = embedK wAlpha2U2 from rfl, coe_embedK_inv]
    ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
      simp [matrix_mul_apply_fin2sum, embedKMat_apply]
  have hw2_a2 : spConjAd wAlpha2 sp4Xm_a2 = -sp4X_a2 := by
    apply Subtype.ext; rw [coe_spConjAd, show wAlpha2 = embedK wAlpha2U2 from rfl, coe_embedK_inv]
    ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
      simp [matrix_mul_apply_fin2sum, embedKMat_apply]
  have hw2_a1a2 : spConjAd wAlpha2 sp4Xm_a1a2 = sp4Xm_a1 := by
    apply Subtype.ext; rw [coe_spConjAd, show wAlpha2 = embedK wAlpha2U2 from rfl, coe_embedK_inv]
    ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
      simp [matrix_mul_apply_fin2sum, embedKMat_apply]
  have hw2_2a1a2 : spConjAd wAlpha2 sp4Xm_2a1a2 = sp4Xm_2a1a2 := by
    apply Subtype.ext; rw [coe_spConjAd, show wAlpha2 = embedK wAlpha2U2 from rfl, coe_embedK_inv]
    ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
      simp [matrix_mul_apply_fin2sum, embedKMat_apply]
  have hmemP : ∀ Z, Z ∈ sp4NilradPos ↔ Z.1 (.inl 0) (.inl 0) = 0 ∧ Z.1 (.inl 1) (.inl 1) = 0 ∧
      Z.1 (.inl 1) (.inl 0) = 0 ∧ Z.1 (.inr 0) (.inl 0) = 0 ∧
      Z.1 (.inr 0) (.inl 1) = 0 ∧ Z.1 (.inr 1) (.inl 1) = 0 := fun Z ↦ mem_span_pos_iff Z
  refine ⟨⟨fun ⟨hn, hp⟩ ↦ ?_, fun h ↦ ?_⟩, ⟨fun ⟨hn, hp⟩ ↦ ?_, fun h ↦ ?_⟩⟩
  · rw [(hmemN X).mp hn] at hp ⊢
    simp only [map_add, map_smul, hw1_a1, hw1_a2, hw1_a1a2, hw1_2a1a2, hmemP] at hp
    rcases hp with ⟨_, _, _, p4, p5, p6⟩; simp at p4 p5 p6
    simp only [p4, p5, p6, zero_smul, add_zero]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rcases Submodule.mem_span_singleton.mp h with ⟨c, rfl⟩; refine ⟨?_, ?_⟩
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · rw [map_smul, hw1_a1, smul_neg, ← neg_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · rw [(hmemN X).mp hn] at hp ⊢
    simp only [map_add, map_smul, hw2_a1, hw2_a2, hw2_a1a2, hw2_2a1a2, hmemP] at hp
    rcases hp with ⟨_, _, p3, p4, p5, _⟩; simp at p3 p4 p5
    simp only [p3, p4, p5, zero_smul, zero_add, add_zero]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rcases Submodule.mem_span_singleton.mp h with ⟨c, rfl⟩; refine ⟨?_, ?_⟩
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · rw [map_smul, hw2_a2, smul_neg, ← neg_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

end Papers.arxiv_1909_01510

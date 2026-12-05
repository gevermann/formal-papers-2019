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

public import Papers.arxiv_1909_01510.Intertwining
public import Papers.arxiv_1909_01510.NoncompactRoots

import PaperLib.LinearAlgebra.Matrix.Metzler
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Infinitesimal Directional Derivatives on $Sp(4,\mathbb{R})$ and Smooth Wigner Extension

This module defines the genuine directional-derivative operators $\mathrm{d}r$ and $\mathrm{d}l$ on
$Sp(4,\mathbb{R})$ (`Sp4.tex` line 918) from Zhuohui Zhang,
*Intertwining Operator for $Sp(4,\mathbb{R})$ and Orthogonal Polynomials* (`arXiv:1909.01510v1`),
and proves their $\mathbb{C}$-linearity and preservation of `principalSeriesSpace` on Wigner basis
functions via smooth Gram–Cholesky extension:

1. **One-parameter subgroups `sp4Exp`** and the conjugation transfer
   $g \exp(t(-\mathrm{Ad}(g^{-1})X)) = \exp(-tX)g$ (`mul_sp4Exp_neg_spConjAd`).
2. **Complexified directional derivatives `drSp4` and `dlSp4`** satisfying the exact Adjoint
   transfer $\mathrm{d}l(Z) = \mathrm{d}r(-\mathrm{Ad}(g^{-1}) Z)$
   (`dlSp4_eq_drSp4_neg_spConjAd`, `Sp4.tex` line 918).
3. **Smooth Gram–Cholesky extension `exists_clm_drSp4Real_principalWignerBasis`** establishing
   $\mathbb{C}$-linearity of `drSp4` (`drSp4_add_principalWignerBasis`,
   `drSp4_smul_principalWignerBasis`, `drSp4_sum_principalWignerBasis`) and membership
   `dlSp4_principalWignerBasis_mem` in `principalSeriesSpace`.
-/

public noncomputable section

namespace Papers.arxiv_1909_01510

open Complex Finset Matrix LieAlgebra NormedSpace
open scoped Matrix.Norms.Operator Nat

/-! ### 1. Genuine Directional Derivatives on $Sp(4,\mathbb{R})$ -/

/-- One-parameter subgroup $t \mapsto \exp(t X)$ in $Sp(4,\mathbb{R})$ for
$X \in \mathfrak{sp}(4,\mathbb{R})$. -/
def sp4Exp (X : LieAlgebra.Symplectic.sp (Fin 2) ℝ) (t : ℝ) :
    Matrix.symplecticGroup (Fin 2) ℝ :=
  ⟨NormedSpace.exp (t • X.1),
    (Matrix.forall_exp_smul_mem_symplecticGroup_iff_mem_sp X.1).mpr X.2 t⟩

/-- Definitional expansion of `sp4Exp`. -/
theorem sp4Exp_def (X : LieAlgebra.Symplectic.sp (Fin 2) ℝ) (t : ℝ) :
    sp4Exp X t = ⟨NormedSpace.exp (t • X.1),
      (Matrix.forall_exp_smul_mem_symplecticGroup_iff_mem_sp X.1).mpr X.2 t⟩ := (rfl)

@[simp] theorem coe_sp4Exp (X : LieAlgebra.Symplectic.sp (Fin 2) ℝ) (t : ℝ) :
    (sp4Exp X t : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) = NormedSpace.exp (t • X.1) := (rfl)

@[simp] theorem sp4Exp_zero (X : LieAlgebra.Symplectic.sp (Fin 2) ℝ) : sp4Exp X 0 = 1 :=
  Subtype.ext (by simp)

/-- Conjugation identity $g \exp(t (-\mathrm{Ad}(g^{-1}) X)) = \exp(-t X) g$ in
$Sp(4,\mathbb{R})$. -/
theorem mul_sp4Exp_neg_spConjAd (g : Matrix.symplecticGroup (Fin 2) ℝ)
    (X : LieAlgebra.Symplectic.sp (Fin 2) ℝ) (t : ℝ) :
    g * sp4Exp (-spConjAd g⁻¹ X) t = sp4Exp X (-t) * g := by
  apply Subtype.ext
  rw [Submonoid.coe_mul, Submonoid.coe_mul, coe_sp4Exp, coe_sp4Exp]
  have hinv1 : g.1 * (g⁻¹).1 = 1 := by
    simpa only [Submonoid.coe_mul, OneMemClass.coe_one] using
      congrArg Subtype.val (mul_inv_cancel g)
  let Y : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := (-spConjAd g⁻¹ X).1
  have hY : g.1 * Y = (-X.1) * g.1 := by
    dsimp only [Y]
    rw [NegMemClass.coe_neg, coe_spConjAd, inv_inv]
    simp only [Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc, hinv1, Matrix.one_mul]
  let F : ℝ → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := fun s ↦
    NormedSpace.exp (s • X.1) * g.1 * NormedSpace.exp (s • Y)
  have hderiv : ∀ s : ℝ, HasDerivAt F 0 s := fun s ↦ by
    have h1 := (hasDerivAt_exp_smul_const X.1 s).mul_const g.1
    have h2 := hasDerivAt_exp_smul_const' Y s
    refine (h1.mul h2).congr_deriv ?_
    have hmid : (NormedSpace.exp (s • X.1) * g.1) * (Y * NormedSpace.exp (s • Y)) =
        NormedSpace.exp (s • X.1) * (g.1 * Y) * NormedSpace.exp (s • Y) := by
      simp only [Matrix.mul_assoc]
    change NormedSpace.exp (s • X.1) * X.1 * g.1 * NormedSpace.exp (s • Y) +
        (NormedSpace.exp (s • X.1) * g.1) * (Y * NormedSpace.exp (s • Y)) = 0
    rw [hmid, hY]
    simp [Matrix.mul_assoc]
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) t 0
  have h0 : F 0 = g.1 := by simp [F]
  rw [h0] at hconst
  have hmul := congrArg (NormedSpace.exp ((-t) • X.1) * ·) hconst
  dsimp only [F] at hmul
  have hexp_cancel : NormedSpace.exp ((-t) • X.1) * NormedSpace.exp (t • X.1) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl X.1 |>.smul_left (-t) |>.smul_right t),
      ← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero]
  simpa only [← Matrix.mul_assoc, hexp_cancel, Matrix.one_mul] using hmul

/-- Real part projection $\mathfrak{sp}(4,\mathbb{C}) \to \mathfrak{sp}(4,\mathbb{R})$. -/
def sp4RePart (Z : sp4C) : LieAlgebra.Symplectic.sp (Fin 2) ℝ :=
  ⟨Z.1.map Complex.re, by
    rw [LieAlgebra.Symplectic.mem_sp]
    have hZ := (LieAlgebra.Symplectic.mem_sp Z.1).mp Z.2
    ext a b
    have hab := congrArg (fun M : Matrix _ _ ℂ ↦ (M a b).re) hZ
    rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;>
      simp_all [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.J]⟩

/-- Imaginary part projection $\mathfrak{sp}(4,\mathbb{C}) \to \mathfrak{sp}(4,\mathbb{R})$. -/
def sp4ImPart (Z : sp4C) : LieAlgebra.Symplectic.sp (Fin 2) ℝ :=
  ⟨Z.1.map Complex.im, by
    rw [LieAlgebra.Symplectic.mem_sp]
    have hZ := (LieAlgebra.Symplectic.mem_sp Z.1).mp Z.2
    ext a b
    have hab := congrArg (fun M : Matrix _ _ ℂ ↦ (M a b).im) hZ
    rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;>
      simp_all [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.J]⟩

@[simp] theorem coe_sp4RePart (Z : sp4C) :
    (sp4RePart Z : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) = Z.1.map Complex.re := (rfl)

@[simp] theorem coe_sp4ImPart (Z : sp4C) :
    (sp4ImPart Z : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) = Z.1.map Complex.im := (rfl)

theorem spRealToComplex_rePart_add_imPart (Z : sp4C) :
    spRealToComplex (sp4RePart Z) + I • spRealToComplex (sp4ImPart Z) = Z := by
  apply Subtype.ext; ext i j
  simp [mul_comm I]

@[simp] theorem sp4RePart_spRealToComplex (X : LieAlgebra.Symplectic.sp (Fin 2) ℝ) :
    sp4RePart (spRealToComplex X) = X := by
  apply Subtype.ext; ext i j; simp

@[simp] theorem sp4ImPart_spRealToComplex (X : LieAlgebra.Symplectic.sp (Fin 2) ℝ) :
    sp4ImPart (spRealToComplex X) = 0 := by
  apply Subtype.ext; ext i j; simp

/-- Genuine right directional derivative
$\mathrm{d}r(X) f(g) = \frac{d}{dt}\big|_{t=0} f(g e^{t X})$ for
$X \in \mathfrak{sp}(4,\mathbb{R})$. -/
def drSp4Real (X : LieAlgebra.Symplectic.sp (Fin 2) ℝ)
    (f : Matrix.symplecticGroup (Fin 2) ℝ → ℂ) (g : Matrix.symplecticGroup (Fin 2) ℝ) : ℂ :=
  deriv (fun t : ℝ ↦ f (g * sp4Exp X t)) 0

theorem drSp4Real_def (X : LieAlgebra.Symplectic.sp (Fin 2) ℝ)
    (f : Matrix.symplecticGroup (Fin 2) ℝ → ℂ) (g : Matrix.symplecticGroup (Fin 2) ℝ) :
    drSp4Real X f g = deriv (fun t : ℝ ↦ f (g * sp4Exp X t)) 0 := (rfl)

/-- Genuine left directional derivative
$\mathrm{d}l(X) f(g) = \frac{d}{dt}\big|_{t=0} f(e^{-t X} g)$ for
$X \in \mathfrak{sp}(4,\mathbb{R})$. -/
def dlSp4Real (X : LieAlgebra.Symplectic.sp (Fin 2) ℝ)
    (f : Matrix.symplecticGroup (Fin 2) ℝ → ℂ) (g : Matrix.symplecticGroup (Fin 2) ℝ) : ℂ :=
  deriv (fun t : ℝ ↦ f (sp4Exp X (-t) * g)) 0

theorem dlSp4Real_def (X : LieAlgebra.Symplectic.sp (Fin 2) ℝ)
    (f : Matrix.symplecticGroup (Fin 2) ℝ → ℂ) (g : Matrix.symplecticGroup (Fin 2) ℝ) :
    dlSp4Real X f g = deriv (fun t : ℝ ↦ f (sp4Exp X (-t) * g)) 0 := (rfl)

/-- Complexified right infinitesimal action $\mathrm{d}r(Z)$ for
$Z \in \mathfrak{sp}(4,\mathbb{C})$. -/
def drSp4 (Z : sp4C) (f : Matrix.symplecticGroup (Fin 2) ℝ → ℂ)
    (g : Matrix.symplecticGroup (Fin 2) ℝ) : ℂ :=
  drSp4Real (sp4RePart Z) f g + I * drSp4Real (sp4ImPart Z) f g

theorem drSp4_def (Z : sp4C) (f : Matrix.symplecticGroup (Fin 2) ℝ → ℂ)
    (g : Matrix.symplecticGroup (Fin 2) ℝ) :
    drSp4 Z f g = drSp4Real (sp4RePart Z) f g + I * drSp4Real (sp4ImPart Z) f g := (rfl)

/-- Complexified left infinitesimal action $\mathrm{d}l(Z)$ for
$Z \in \mathfrak{sp}(4,\mathbb{C})$. -/
def dlSp4 (Z : sp4C) (f : Matrix.symplecticGroup (Fin 2) ℝ → ℂ)
    (g : Matrix.symplecticGroup (Fin 2) ℝ) : ℂ :=
  dlSp4Real (sp4RePart Z) f g + I * dlSp4Real (sp4ImPart Z) f g

theorem dlSp4_def (Z : sp4C) (f : Matrix.symplecticGroup (Fin 2) ℝ → ℂ)
    (g : Matrix.symplecticGroup (Fin 2) ℝ) :
    dlSp4 Z f g = dlSp4Real (sp4RePart Z) f g + I * dlSp4Real (sp4ImPart Z) f g := (rfl)

@[simp] theorem drSp4_spRealToComplex (X : LieAlgebra.Symplectic.sp (Fin 2) ℝ)
    (f : Matrix.symplecticGroup (Fin 2) ℝ → ℂ) (g : Matrix.symplecticGroup (Fin 2) ℝ) :
    drSp4 (spRealToComplex X) f g = drSp4Real X f g := by
  rw [drSp4_def, sp4RePart_spRealToComplex, sp4ImPart_spRealToComplex]
  have hz : drSp4Real 0 f g = 0 := by
    rw [drSp4Real_def]
    have hc : (fun t : ℝ ↦ f (g * sp4Exp 0 t)) = fun _ ↦ f g := by
      ext t
      have h0 : sp4Exp 0 t = 1 := Subtype.ext (by simp)
      rw [h0, mul_one]
    rw [hc, deriv_const]
  rw [hz, mul_zero, add_zero]

@[simp] theorem dlSp4_spRealToComplex (X : LieAlgebra.Symplectic.sp (Fin 2) ℝ)
    (f : Matrix.symplecticGroup (Fin 2) ℝ → ℂ) (g : Matrix.symplecticGroup (Fin 2) ℝ) :
    dlSp4 (spRealToComplex X) f g = dlSp4Real X f g := by
  rw [dlSp4_def, sp4RePart_spRealToComplex, sp4ImPart_spRealToComplex]
  have hz : dlSp4Real 0 f g = 0 := by
    rw [dlSp4Real_def]
    have hc : (fun t : ℝ ↦ f (sp4Exp 0 (-t) * g)) = fun _ ↦ f g := by
      ext t
      have h0 : sp4Exp 0 (-t) = 1 := Subtype.ext (by simp)
      rw [h0, one_mul]
    rw [hc, deriv_const]
  rw [hz, mul_zero, add_zero]

/-- **Exact Adjoint transfer $\mathrm{d}l(Z) = \mathrm{d}r(-\mathrm{Ad}(g^{-1}) Z)$**
(`Sp4.tex` line 918) for every $Z \in \mathfrak{sp}(4,\mathbb{C})$ and $g \in Sp(4,\mathbb{R})$. -/
theorem dlSp4_eq_drSp4_neg_spConjAd (Z : sp4C) (f : Matrix.symplecticGroup (Fin 2) ℝ → ℂ)
    (g : Matrix.symplecticGroup (Fin 2) ℝ) :
    dlSp4 Z f g = drSp4 (-spConjAd (spRealToComplexGroup g⁻¹) Z) f g := by
  have hreal : ∀ X : LieAlgebra.Symplectic.sp (Fin 2) ℝ,
      dlSp4Real X f g = drSp4Real (-spConjAd g⁻¹ X) f g := fun X ↦ by
    rw [dlSp4Real_def, drSp4Real_def]
    congr 1; ext t; rw [mul_sp4Exp_neg_spConjAd]
  have hre : sp4RePart (-spConjAd (spRealToComplexGroup g⁻¹) Z) =
      -spConjAd g⁻¹ (sp4RePart Z) := by
    apply Subtype.ext; ext a b
    rw [coe_sp4RePart, NegMemClass.coe_neg, coe_spConjAd, ← map_inv, inv_inv,
      coe_spRealToComplexGroup, coe_spRealToComplexGroup, NegMemClass.coe_neg, coe_spConjAd,
      inv_inv, coe_sp4RePart]
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
  have him : sp4ImPart (-spConjAd (spRealToComplexGroup g⁻¹) Z) =
      -spConjAd g⁻¹ (sp4ImPart Z) := by
    apply Subtype.ext; ext a b
    rw [coe_sp4ImPart, NegMemClass.coe_neg, coe_spConjAd, ← map_inv, inv_inv,
      coe_spRealToComplexGroup, coe_spRealToComplexGroup, NegMemClass.coe_neg, coe_spConjAd,
      inv_inv, coe_sp4ImPart]
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
  rw [dlSp4_def, drSp4_def, hreal (sp4RePart Z), hreal (sp4ImPart Z), hre, him]

/-! ### 2. Smooth Gram–Cholesky Extension and $\mathbb{C}$-Linearity on Wigner Basis Functions -/

private abbrev Mat4R := Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ

private abbrev Vec16 := ((Fin 2 ⊕ Fin 2) × (Fin 2 ⊕ Fin 2)) → ℝ

private def vecToMat (v : Vec16) : Mat4R := Matrix.of fun a b ↦ v (a, b)

private def matToVec (G : Mat4R) : Vec16 := fun p ↦ G p.1 p.2

private lemma vecToMat_matToVec (G : Mat4R) : vecToMat (matToVec G) = G := by
  ext a b; rfl

private lemma differentiableAt_vecEntry (a b : Fin 2 ⊕ Fin 2) (v : Vec16) :
    DifferentiableAt ℝ (fun w : Vec16 ↦ vecToMat w a b) v :=
  differentiableAt_apply (a, b) v

private lemma diffAt_div {f h : Vec16 → ℝ} {v : Vec16}
    (hf : DifferentiableAt ℝ f v) (hh : DifferentiableAt ℝ h v) (hh0 : h v ≠ 0) :
    DifferentiableAt ℝ (fun w ↦ f w / h w) v := by
  have heq : (fun w ↦ f w / h w) = fun w ↦ f w * (h w)⁻¹ := by
    ext w; exact div_eq_mul_inv (f w) (h w)
  rw [heq]
  exact hf.fun_mul (hh.fun_inv hh0)

private def gramM00 (G : Mat4R) : ℝ := (Gᵀ * G) (.inl 0) (.inl 0)
private def gramM01 (G : Mat4R) : ℝ := (Gᵀ * G) (.inl 0) (.inl 1)
private def gramM11 (G : Mat4R) : ℝ := (Gᵀ * G) (.inl 1) (.inl 1)
private def gramM03 (G : Mat4R) : ℝ := (Gᵀ * G) (.inl 0) (.inr 1)
private def gramM13 (G : Mat4R) : ℝ := (Gᵀ * G) (.inl 1) (.inr 1)
private def gramM02 (G : Mat4R) : ℝ := (Gᵀ * G) (.inl 0) (.inr 0)
private def gramA2Sq (G : Mat4R) : ℝ := gramM11 G - gramM01 G ^ 2 / gramM00 G

private def cholA1 (G : Mat4R) : ℝ := Real.sqrt (gramM00 G)
private def cholA2 (G : Mat4R) : ℝ := Real.sqrt (gramA2Sq G)
private def cholX1 (G : Mat4R) : ℝ := gramM01 G / gramM00 G
private def cholX2 (G : Mat4R) : ℝ := (gramM13 G - cholX1 G * gramM03 G) / gramA2Sq G
private def cholX3 (G : Mat4R) : ℝ := gramM03 G / gramM00 G - cholX1 G * cholX2 G
private def cholX4 (G : Mat4R) : ℝ := gramM02 G / gramM00 G - cholX1 G * cholX3 G

private def cholKMat (G : Mat4R) : Mat4R :=
  G * (sp4N0Elem (-cholX1 G) (-cholX2 G) (-cholX3 G - cholX1 G * cholX2 G)
      (-cholX4 G - 2 * cholX1 G * cholX3 G - cholX1 G ^ 2 * cholX2 G)).1 *
    Matrix.diagonal (Sum.elim ![(cholA1 G)⁻¹, (cholA2 G)⁻¹] ![cholA1 G, cholA2 G])

private def cholUMat (G : Mat4R) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ (cholKMat G (.inl i) (.inl j) : ℂ) + I * (cholKMat G (.inl i) (.inr j) : ℂ)

private def wignerDPoly (d : ℕ) (s : ℤ) (p₁ p₂ : Fin (d + 1))
    (U : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  let detTerm : ℂ := if 0 ≤ s then U.det ^ s.toNat else (star U.det) ^ (-s).toNat
  star (detTerm *
    ∑ a ∈ Finset.Icc (p₁.1 + p₂.1 - d) (min p₁.1 p₂.1),
      ((Real.sqrt ((p₁.1 ! * (d - p₁.1)! * p₂.1 ! * (d - p₂.1)! : ℕ) : ℝ) /
        ((a ! * (p₂.1 - a)! * (p₁.1 - a)! * (d - p₂.1 - (p₁.1 - a))! : ℕ) : ℝ)) : ℂ) *
        (star (U 0 0)) ^ a *
        (star (U 1 0)) ^ (p₂.1 - a) *
        (star (U 0 1)) ^ (p₁.1 - a) *
        (star (U 1 1)) ^ (d - p₂.1 - (p₁.1 - a)))

private def smoothWignerExt (lam : ℂ × ℂ) (d : ℕ) (s : ℤ) (p₁ p₂ : Fin (d + 1))
    (G : Mat4R) : ℂ :=
  cexp (-(lam.1 + 2) * (Real.log (cholA1 G) : ℂ) -
      (lam.2 + 1) * (Real.log (cholA2 G) : ℂ)) *
    wignerDPoly d s p₁ p₂ (cholUMat G)

private lemma coe_sp4A0Elem_eq {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    (sp4A0Elem ha₁ ha₂ : Mat4R) = Matrix.diagonal (Sum.elim ![a₁, a₂] ![a₁⁻¹, a₂⁻¹]) := rfl

private lemma coe_sp4N0Elem_eq (x₁ x₂ x₃ x₄ : ℝ) :
    (sp4N0Elem x₁ x₂ x₃ x₄ : Mat4R) =
      Matrix.fromBlocks (Matrix.of ![![1, x₁], ![0, 1]])
        (Matrix.of ![![1, x₁], ![0, 1]] * Matrix.of ![![x₄, x₃], ![x₃, x₂]])
        0 (Matrix.of ![![1, 0], ![-x₁, 1]]) := rfl

private lemma chol_recover_kan (u : Matrix.unitaryGroup (Fin 2) ℂ) {a₁ a₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (x₁ x₂ x₃ x₄ : ℝ) :
    let G : Mat4R := ((embedK u) * sp4A0Elem ha₁ ha₂ * sp4N0Elem x₁ x₂ x₃ x₄).1
    gramM00 G = a₁ ^ 2 ∧ gramA2Sq G = a₂ ^ 2 ∧
      cholA1 G = a₁ ∧ cholA2 G = a₂ ∧
      cholX1 G = x₁ ∧ cholX2 G = x₂ ∧ cholX3 G = x₃ ∧ cholX4 G = x₄ ∧
      cholUMat G = u.1 := by
  intro G
  have horth : (embedK u).1ᵀ * (embedK u).1 = 1 := by
    rw [coe_embedK, ← embedKMat_conjTranspose, ← map_mul, ← star_eq_conjTranspose,
      Matrix.mem_unitaryGroup_iff'.mp u.2, map_one]
  let B : Mat4R := (sp4A0Elem ha₁ ha₂).1 * (sp4N0Elem x₁ x₂ x₃ x₄).1
  have hGtG : Gᵀ * G = Bᵀ * B := by
    have hG : G = (embedK u).1 * B := by simp [G, B, Matrix.mul_assoc]
    rw [hG, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (embedK u).1ᵀ, horth,
      Matrix.one_mul]
  have hm00 : gramM00 G = a₁ ^ 2 := by
    dsimp [gramM00]; rw [hGtG]
    simp [B, coe_sp4A0Elem_eq, coe_sp4N0Elem_eq, Matrix.mul_apply, Fintype.sum_sum_type,
      Fin.sum_univ_two]
    ring
  have hm01 : gramM01 G = a₁ ^ 2 * x₁ := by
    dsimp [gramM01]; rw [hGtG]
    simp [B, coe_sp4A0Elem_eq, coe_sp4N0Elem_eq, Matrix.mul_apply, Fintype.sum_sum_type,
      Fin.sum_univ_two]
    ring
  have hm11 : gramM11 G = a₁ ^ 2 * x₁ ^ 2 + a₂ ^ 2 := by
    dsimp [gramM11]; rw [hGtG]
    simp [B, coe_sp4A0Elem_eq, coe_sp4N0Elem_eq, Matrix.mul_apply, Fintype.sum_sum_type,
      Fin.sum_univ_two]
    ring
  have hm03 : gramM03 G = a₁ ^ 2 * (x₃ + x₁ * x₂) := by
    dsimp [gramM03]; rw [hGtG]
    simp [B, coe_sp4A0Elem_eq, coe_sp4N0Elem_eq, Matrix.mul_apply, Fintype.sum_sum_type,
      Fin.sum_univ_two]
    ring
  have hm13 : gramM13 G = a₁ ^ 2 * x₁ * (x₃ + x₁ * x₂) + a₂ ^ 2 * x₂ := by
    dsimp [gramM13]; rw [hGtG]
    simp [B, coe_sp4A0Elem_eq, coe_sp4N0Elem_eq, Matrix.mul_apply, Fintype.sum_sum_type,
      Fin.sum_univ_two]
    ring
  have hm02 : gramM02 G = a₁ ^ 2 * (x₄ + x₁ * x₃) := by
    dsimp [gramM02]; rw [hGtG]
    simp [B, coe_sp4A0Elem_eq, coe_sp4N0Elem_eq, Matrix.mul_apply, Fintype.sum_sum_type,
      Fin.sum_univ_two]
    ring
  have ha2sq : gramA2Sq G = a₂ ^ 2 := by
    dsimp [gramA2Sq]; rw [hm11, hm01, hm00]; field_simp [ha₁.ne']; ring
  have hca1 : cholA1 G = a₁ := by dsimp [cholA1]; rw [hm00, Real.sqrt_sq ha₁.le]
  have hca2 : cholA2 G = a₂ := by dsimp [cholA2]; rw [ha2sq, Real.sqrt_sq ha₂.le]
  have hcx1 : cholX1 G = x₁ := by dsimp [cholX1]; rw [hm01, hm00]; field_simp [ha₁.ne']
  have hcx2 : cholX2 G = x₂ := by
    dsimp [cholX2]; rw [hm13, hcx1, hm03, ha2sq]; field_simp [ha₂.ne']; ring
  have hcx3 : cholX3 G = x₃ := by
    dsimp [cholX3]; rw [hm03, hm00, hcx1, hcx2]; field_simp [ha₁.ne']; ring
  have hcx4 : cholX4 G = x₄ := by
    dsimp [cholX4]; rw [hm02, hm00, hcx1, hcx3]; field_simp [ha₁.ne']; ring
  have hkmat : cholKMat G = (embedK u).1 := by
    dsimp [cholKMat]
    rw [hca1, hca2, hcx1, hcx2, hcx3, hcx4]
    have hninv : (sp4N0Elem x₁ x₂ x₃ x₄).1 *
        (sp4N0Elem (-x₁) (-x₂) (-x₃ - x₁ * x₂) (-x₄ - 2 * x₁ * x₃ - x₁ ^ 2 * x₂)).1 = 1 := by
      ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
        simp [coe_sp4N0Elem_eq, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two] <;> ring
    have hainv : (sp4A0Elem ha₁ ha₂).1 *
        Matrix.diagonal (Sum.elim ![a₁⁻¹, a₂⁻¹] ![a₁, a₂]) = 1 := by
      rw [coe_sp4A0Elem_eq, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; ext (i | i) <;> fin_cases i <;> simp [ha₁.ne', ha₂.ne']
    calc G * _ * _
        = (embedK u).1 * (sp4A0Elem ha₁ ha₂).1 *
            ((sp4N0Elem x₁ x₂ x₃ x₄).1 *
              (sp4N0Elem (-x₁) (-x₂) (-x₃ - x₁ * x₂) (-x₄ - 2 * x₁ * x₃ - x₁ ^ 2 * x₂)).1) *
            Matrix.diagonal (Sum.elim ![a₁⁻¹, a₂⁻¹] ![a₁, a₂]) := by simp [G, Matrix.mul_assoc]
      _ = (embedK u).1 * ((sp4A0Elem ha₁ ha₂).1 *
            Matrix.diagonal (Sum.elim ![a₁⁻¹, a₂⁻¹] ![a₁, a₂])) := by rw [hninv, Matrix.mul_one,
              Matrix.mul_assoc]
      _ = (embedK u).1 := by rw [hainv, Matrix.mul_one]
  refine ⟨hm00, ha2sq, hca1, hca2, hcx1, hcx2, hcx3, hcx4, ?_⟩
  dsimp [cholUMat]
  rw [hkmat]
  have hblocks : (embedK u).1 = Matrix.fromBlocks (u.1.map Complex.re) (u.1.map Complex.im)
      (-(u.1.map Complex.im)) (u.1.map Complex.re) := by
    have hu : u.1 = (u.1.map Complex.re).map Complex.ofReal +
        I • (u.1.map Complex.im).map Complex.ofReal := by
      ext i j; simp [mul_comm I]
    rw [coe_embedK, hu, embedKMat_fromBlocks]
    ext (i | i) (j | j) <;> simp
  rw [hblocks]
  ext i j
  simp [mul_comm I]

private lemma wignerD_eq_wignerDPoly {j n m₁ m₂ : ℚ} (hsc : IsSpinCharge j n)
    (hm₁ : IsWeight j m₁) (hm₂ : IsWeight j m₂) (u : Matrix.unitaryGroup (Fin 2) ℂ) :
    wignerD j n m₁ m₂ u =
      wignerDPoly (2 * j).num.toNat (j + n).num
        (Fin.ofNat ((2 * j).num.toNat + 1) (Int.toNat ⌊j - m₁⌋))
        (Fin.ofNat ((2 * j).num.toNat + 1) (Int.toNat ⌊j - m₂⌋)) u.1 := by
  obtain ⟨hj, hn_int⟩ := (isSpinCharge_iff j n).mp hsc
  have hcond : 0 ≤ j ∧ (2 * j).den = 1 ∧ (j + n).den = 1 ∧
      m₁ ∈ weightFinset j ∧ m₂ ∈ weightFinset j := by
    obtain ⟨d, rfl⟩ := hj
    obtain ⟨s, hs⟩ := hn_int
    refine ⟨by positivity, ?_, ?_, (mem_weightFinset_iff ⟨d, rfl⟩).mpr hm₁,
      (mem_weightFinset_iff ⟨d, rfl⟩).mpr hm₂⟩
    · rw [show (2 : ℚ) * ((d : ℚ) / 2) = (d : ℚ) by ring]; exact Rat.den_natCast d
    · rw [hs]; exact Rat.den_intCast s
  rw [wignerD_def, ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
  dsimp only
  set d : ℕ := (2 * j).num.toNat
  set s : ℤ := (j + n).num
  set p₁ : Fin (d + 1) := Fin.ofNat (d + 1) (Int.toNat ⌊j - m₁⌋)
  set p₂ : Fin (d + 1) := Fin.ofNat (d + 1) (Int.toNat ⌊j - m₂⌋)
  rw [u2Irrep_def]
  let M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ := Matrix.of fun q₁ q₂ ↦
    u.1.det ^ s *
      ∑ a ∈ Finset.Icc (q₁.1 + q₂.1 - d) (min q₁.1 q₂.1),
        ((Real.sqrt ((q₁.1 ! * (d - q₁.1)! * q₂.1 ! * (d - q₂.1)! : ℕ) : ℝ) /
          ((a ! * (q₂.1 - a)! * (q₁.1 - a)! * (d - q₂.1 - (q₁.1 - a))! : ℕ) : ℝ)) : ℂ) *
          (u⁻¹).1 0 0 ^ a *
          (u⁻¹).1 0 1 ^ (q₂.1 - a) *
          (u⁻¹).1 1 0 ^ (q₁.1 - a) *
          (u⁻¹).1 1 1 ^ (d - q₂.1 - (q₁.1 - a))
  have hinner : inner ℂ ((Matrix.toLpLinAlgEquiv (p := 2) M) (EuclideanSpace.single p₂ 1))
      (EuclideanSpace.single p₁ 1) = star (M p₁ p₂) := by
    rw [EuclideanSpace.inner_single_right, one_mul]
    change star ((Matrix.toLpLinAlgEquiv (p := 2) M (EuclideanSpace.single p₂ 1)) p₁) =
      star (M p₁ p₂)
    simp [Matrix.mulVec_single]
  rw [hinner]
  dsimp only [M, wignerDPoly, Matrix.of_apply]
  congr 1
  have huinv : (u⁻¹).1 = u.1ᴴ := by
    have hmul' : (u⁻¹).1 * u.1 = 1 := congrArg Subtype.val (inv_mul_cancel u)
    calc (u⁻¹).1 = (u⁻¹).1 * (u.1 * u.1ᴴ) := by
          rw [← star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.mp u.2, Matrix.mul_one]
      _ = ((u⁻¹).1 * u.1) * u.1ᴴ := (Matrix.mul_assoc _ _ _).symm
      _ = u.1ᴴ := by rw [hmul', Matrix.one_mul]
  have hdet : u.1.det ^ s = if 0 ≤ s then u.1.det ^ s.toNat else (star u.1.det) ^ (-s).toNat := by
    have hd1 : u.1.det * star u.1.det = 1 := by
      have h1 := congrArg Matrix.det (Matrix.mem_unitaryGroup_iff.mp u.2)
      simpa only [Matrix.det_mul, star_eq_conjTranspose, Matrix.det_conjTranspose,
        Matrix.det_one] using h1
    have hdinv : (u.1.det)⁻¹ = star u.1.det := inv_eq_of_mul_eq_one_right hd1
    split_ifs with hs0
    · conv_lhs => rw [← Int.toNat_of_nonneg hs0]
      exact zpow_natCast u.1.det s.toNat
    · have hns : s = -((-s).toNat : ℤ) := by omega
      have hneg : u.1.det ^ (-((-s).toNat : ℤ)) = (u.1.det ^ ((-s).toNat : ℤ))⁻¹ := by group
      conv_lhs => rw [hns]
      rw [hneg, zpow_natCast, ← inv_pow, hdinv]
  rw [hdet, huinv]
  rfl

private lemma smoothWignerExt_agrees {δ : ZMod 2 × ZMod 2} {lam : ℂ × ℂ} {j n m₁ m₂ : ℚ}
    (hsc : IsSpinCharge j n) (hm₁ : IsWeight j m₁) (hm₂ : IsWeight j m₂)
    (f : principalSeriesSpace δ lam)
    (hf : ∀ u : Matrix.unitaryGroup (Fin 2) ℂ, f.1 (embedK u) = wignerD j n m₁ m₂ u)
    (g : Matrix.symplecticGroup (Fin 2) ℝ) :
    f.1 g = smoothWignerExt lam (2 * j).num.toNat (j + n).num
      (Fin.ofNat ((2 * j).num.toNat + 1) (Int.toNat ⌊j - m₁⌋))
      (Fin.ofNat ((2 * j).num.toNat + 1) (Int.toNat ⌊j - m₂⌋)) g.1 := by
  obtain ⟨⟨k, a, n₀⟩, hkan, _⟩ := sp4_existsUnique_iwasawa g
  obtain ⟨u, hu_k⟩ := k.2
  obtain ⟨a₁, a₂, ha₁, ha₂, ha_eq⟩ := (mem_sp4SplitTorusA0_iff a.1).mp a.2
  obtain ⟨x₁, x₂, x₃, x₄, hn_eq⟩ := (mem_sp4UnipotentN0_iff n₀.1).mp n₀.2
  have hg_eq : g = embedK u * a.1 * n₀.1 := by rw [← hkan, ← hu_k]
  have hf_kan := (mem_principalSeriesSpace_iff.mp f.2) (embedK u) 1 a n₀
  simp only [OneMemClass.coe_one, mul_one, sp4PrincipalChar_def, map_one, one_mul] at hf_kan
  rw [hg_eq, hf_kan, hf u, wignerD_eq_wignerDPoly hsc hm₁ hm₂ u]
  have ha_sub : a = ⟨sp4A0Elem ha₁ ha₂,
      (mem_sp4SplitTorusA0_iff _).mpr ⟨a₁, a₂, ha₁, ha₂, rfl⟩⟩ := Subtype.ext ha_eq
  have hpow : (((sp4TorusPow (lam + sp4Rho) a)⁻¹ : ℂˣ) : ℂ) =
      cexp (-(lam.1 + 2) * (Real.log a₁ : ℂ) - (lam.2 + 1) * (Real.log a₂ : ℂ)) := by
    have hrho : sp4Rho = (2, 1) := rfl
    rw [ha_sub, Units.val_inv_eq_inv_val, sp4TorusPow_sp4A0Elem, hrho,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha₁.ne'),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha₂.ne'),
      ← Complex.ofReal_log ha₁.le, ← Complex.ofReal_log ha₂.le, ← Complex.exp_add,
      ← Complex.exp_neg]
    congr 1; simp; ring
  have hchol := chol_recover_kan u ha₁ ha₂ x₁ x₂ x₃ x₄
  rw [hpow, ha_eq, hn_eq]
  dsimp only [smoothWignerExt]
  rw [hchol.2.2.1, hchol.2.2.2.1, hchol.2.2.2.2.2.2.2.2]

private lemma differentiableAt_smoothWignerExt (lam : ℂ × ℂ) (d : ℕ) (s : ℤ)
    (p₁ p₂ : Fin (d + 1)) (g : Matrix.symplecticGroup (Fin 2) ℝ) :
    DifferentiableAt ℝ (fun v : Vec16 ↦ smoothWignerExt lam d s p₁ p₂ (vecToMat v))
      (matToVec g.1) := by
  let v₀ : Vec16 := matToVec g.1
  obtain ⟨⟨k, a, n₀⟩, hkan, _⟩ := sp4_existsUnique_iwasawa g
  obtain ⟨u, hu_k⟩ := k.2
  obtain ⟨a₁, a₂, ha₁, ha₂, ha_eq⟩ := (mem_sp4SplitTorusA0_iff a.1).mp a.2
  obtain ⟨x₁, x₂, x₃, x₄, hn_eq⟩ := (mem_sp4UnipotentN0_iff n₀.1).mp n₀.2
  have hgval : vecToMat v₀ = ((embedK u) * sp4A0Elem ha₁ ha₂ * sp4N0Elem x₁ x₂ x₃ x₄).1 := by
    rw [vecToMat_matToVec, ← hkan, ← hu_k, ha_eq, hn_eq]
  have hchol := chol_recover_kan u ha₁ ha₂ x₁ x₂ x₃ x₄
  have hm00_pos : 0 < gramM00 (vecToMat v₀) := by rw [hgval, hchol.1]; positivity
  have ha2sq_pos : 0 < gramA2Sq (vecToMat v₀) := by rw [hgval, hchol.2.1]; positivity
  have hgtg_diff : ∀ i j : Fin 2 ⊕ Fin 2,
      DifferentiableAt ℝ (fun v : Vec16 ↦ ((vecToMat v)ᵀ * vecToMat v) i j) v₀ := fun i j ↦ by
    have heq : (fun v : Vec16 ↦ ((vecToMat v)ᵀ * vecToMat v) i j) =
        fun v : Vec16 ↦ ∑ r : Fin 2 ⊕ Fin 2, vecToMat v r i * vecToMat v r j := by
      ext v; simp [Matrix.mul_apply]
    rw [heq]
    exact DifferentiableAt.fun_sum fun r _ ↦
      (differentiableAt_vecEntry r i v₀).mul (differentiableAt_vecEntry r j v₀)
  have dm00 : DifferentiableAt ℝ (fun v ↦ gramM00 (vecToMat v)) v₀ := hgtg_diff (.inl 0) (.inl 0)
  have dm01 : DifferentiableAt ℝ (fun v ↦ gramM01 (vecToMat v)) v₀ := hgtg_diff (.inl 0) (.inl 1)
  have dm11 : DifferentiableAt ℝ (fun v ↦ gramM11 (vecToMat v)) v₀ := hgtg_diff (.inl 1) (.inl 1)
  have dm03 : DifferentiableAt ℝ (fun v ↦ gramM03 (vecToMat v)) v₀ := hgtg_diff (.inl 0) (.inr 1)
  have dm13 : DifferentiableAt ℝ (fun v ↦ gramM13 (vecToMat v)) v₀ := hgtg_diff (.inl 1) (.inr 1)
  have dm02 : DifferentiableAt ℝ (fun v ↦ gramM02 (vecToMat v)) v₀ := hgtg_diff (.inl 0) (.inr 0)
  have da2sq : DifferentiableAt ℝ (fun v ↦ gramA2Sq (vecToMat v)) v₀ :=
    dm11.sub (diffAt_div (dm01.pow 2) dm00 hm00_pos.ne')
  have da1 : DifferentiableAt ℝ (fun v ↦ cholA1 (vecToMat v)) v₀ := dm00.sqrt hm00_pos.ne'
  have da2 : DifferentiableAt ℝ (fun v ↦ cholA2 (vecToMat v)) v₀ := da2sq.sqrt ha2sq_pos.ne'
  have dx1 : DifferentiableAt ℝ (fun v ↦ cholX1 (vecToMat v)) v₀ :=
    diffAt_div dm01 dm00 hm00_pos.ne'
  have dx2 : DifferentiableAt ℝ (fun v ↦ cholX2 (vecToMat v)) v₀ :=
    diffAt_div (dm13.sub (dx1.mul dm03)) da2sq ha2sq_pos.ne'
  have dx3 : DifferentiableAt ℝ (fun v ↦ cholX3 (vecToMat v)) v₀ :=
    (diffAt_div dm03 dm00 hm00_pos.ne').sub (dx1.mul dx2)
  have dx4 : DifferentiableAt ℝ (fun v ↦ cholX4 (vecToMat v)) v₀ :=
    (diffAt_div dm02 dm00 hm00_pos.ne').sub (dx1.mul dx3)
  have da1_pos : 0 < cholA1 (vecToMat v₀) := Real.sqrt_pos.mpr hm00_pos
  have da2_pos : 0 < cholA2 (vecToMat v₀) := Real.sqrt_pos.mpr ha2sq_pos
  let n1 : Vec16 → ℝ := fun v ↦ -cholX1 (vecToMat v)
  let n2 : Vec16 → ℝ := fun v ↦ -cholX2 (vecToMat v)
  let n3 : Vec16 → ℝ := fun v ↦ -cholX3 (vecToMat v) - cholX1 (vecToMat v) * cholX2 (vecToMat v)
  let n4 : Vec16 → ℝ := fun v ↦
    -cholX4 (vecToMat v) - 2 * cholX1 (vecToMat v) * cholX3 (vecToMat v) -
      cholX1 (vecToMat v) ^ 2 * cholX2 (vecToMat v)
  have dn1 : DifferentiableAt ℝ n1 v₀ := dx1.neg
  have dn2 : DifferentiableAt ℝ n2 v₀ := dx2.neg
  have dn3 : DifferentiableAt ℝ n3 v₀ := dx3.neg.sub (dx1.mul dx2)
  have dn4 : DifferentiableAt ℝ n4 v₀ :=
    (dx4.neg.sub (((differentiableAt_const 2).mul dx1).mul dx3)).sub ((dx1.pow 2).mul dx2)
  have dN : ∀ i j : Fin 2 ⊕ Fin 2, DifferentiableAt ℝ (fun v : Vec16 ↦
      (sp4N0Elem (n1 v) (n2 v) (n3 v) (n4 v)).1 i j) v₀ := by
    intro i j
    rcases i with i | i <;> rcases j with j | j
    · fin_cases i <;> fin_cases j <;> dsimp [coe_sp4N0Elem_eq] <;>
        first | exact differentiableAt_const _ | exact dn1
    · dsimp only [coe_sp4N0Elem_eq, Matrix.fromBlocks_apply₁₂, Matrix.mul_apply, Matrix.of_apply]
      refine DifferentiableAt.fun_sum fun k _ ↦ ?_
      fin_cases i <;> fin_cases j <;> fin_cases k <;> dsimp <;>
        first
        | exact (differentiableAt_const _).fun_mul dn4
        | exact (differentiableAt_const _).fun_mul dn3
        | exact (differentiableAt_const _).fun_mul dn2
        | exact dn1.fun_mul dn3
        | exact dn1.fun_mul dn2
    · exact differentiableAt_const 0
    · fin_cases i <;> fin_cases j <;> dsimp [coe_sp4N0Elem_eq] <;>
        first | exact differentiableAt_const _ | exact dn1.neg
  have dAinv : ∀ i j : Fin 2 ⊕ Fin 2, DifferentiableAt ℝ (fun v : Vec16 ↦
      (Matrix.diagonal (Sum.elim ![(cholA1 (vecToMat v))⁻¹, (cholA2 (vecToMat v))⁻¹]
        ![cholA1 (vecToMat v), cholA2 (vecToMat v)]) : Mat4R) i j) v₀ := by
    intro i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      dsimp [Matrix.diagonal_apply] <;>
      first
      | exact differentiableAt_const 0
      | exact da1.fun_inv da1_pos.ne'
      | exact da2.fun_inv da2_pos.ne'
      | exact da1
      | exact da2
  have dK : ∀ i j : Fin 2 ⊕ Fin 2,
      DifferentiableAt ℝ (fun v : Vec16 ↦ cholKMat (vecToMat v) i j) v₀ := by
    intro i j
    have heq : (fun v : Vec16 ↦ cholKMat (vecToMat v) i j) = fun v : Vec16 ↦
        ∑ q : Fin 2 ⊕ Fin 2, ∑ r : Fin 2 ⊕ Fin 2,
          vecToMat v i r *
            (sp4N0Elem (n1 v) (n2 v) (n3 v) (n4 v)).1 r q *
            (Matrix.diagonal (Sum.elim ![(cholA1 (vecToMat v))⁻¹, (cholA2 (vecToMat v))⁻¹]
              ![cholA1 (vecToMat v), cholA2 (vecToMat v)]) : Mat4R) q j := by
      ext v
      dsimp only [cholKMat, n1, n2, n3, n4]
      simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [heq]
    exact DifferentiableAt.fun_sum fun q _ ↦ DifferentiableAt.fun_sum fun r _ ↦
      ((differentiableAt_vecEntry i r v₀).mul (dN r q)).mul (dAinv q j)
  have dofReal : ∀ {f : Vec16 → ℝ}, DifferentiableAt ℝ f v₀ →
      DifferentiableAt ℝ (fun v ↦ (f v : ℂ)) v₀ := fun hf ↦
    Complex.ofRealCLM.differentiableAt.comp v₀ hf
  have dstar : ∀ {f : Vec16 → ℂ}, DifferentiableAt ℝ f v₀ →
      DifferentiableAt ℝ (fun v ↦ star (f v)) v₀ := fun hf ↦
    Complex.conjCLE.toContinuousLinearMap.differentiableAt.comp v₀ hf
  have dU : ∀ i j : Fin 2,
      DifferentiableAt ℝ (fun v : Vec16 ↦ cholUMat (vecToMat v) i j) v₀ := fun i j ↦
    (dofReal (dK (.inl i) (.inl j))).add
      ((differentiableAt_const I).mul (dofReal (dK (.inl i) (.inr j))))
  have ddet : DifferentiableAt ℝ (fun v : Vec16 ↦ (cholUMat (vecToMat v)).det) v₀ := by
    have heq : (fun v : Vec16 ↦ (cholUMat (vecToMat v)).det) = fun v : Vec16 ↦
        cholUMat (vecToMat v) 0 0 * cholUMat (vecToMat v) 1 1 -
          cholUMat (vecToMat v) 0 1 * cholUMat (vecToMat v) 1 0 := by
      ext v; exact Matrix.det_fin_two (cholUMat (vecToMat v))
    rw [heq]
    exact ((dU 0 0).mul (dU 1 1)).sub ((dU 0 1).mul (dU 1 0))
  have ddetTerm : DifferentiableAt ℝ (fun v : Vec16 ↦
      if 0 ≤ s then (cholUMat (vecToMat v)).det ^ s.toNat
      else (star (cholUMat (vecToMat v)).det) ^ (-s).toNat) v₀ := by
    split_ifs
    · exact ddet.pow s.toNat
    · exact (dstar ddet).pow (-s).toNat
  have dpoly : DifferentiableAt ℝ
      (fun v : Vec16 ↦ wignerDPoly d s p₁ p₂ (cholUMat (vecToMat v))) v₀ := by
    dsimp only [wignerDPoly]
    refine dstar (ddetTerm.mul (DifferentiableAt.fun_sum fun a _ ↦ ?_))
    exact (((((differentiableAt_const _).mul ((dstar (dU 0 0)).pow a)).mul
      ((dstar (dU 1 0)).pow (p₂.1 - a))).mul
      ((dstar (dU 0 1)).pow (p₁.1 - a))).mul
      ((dstar (dU 1 1)).pow (d - p₂.1 - (p₁.1 - a))))
  have dexp : DifferentiableAt ℝ (fun v : Vec16 ↦
      cexp (-(lam.1 + 2) * (Real.log (cholA1 (vecToMat v)) : ℂ) -
        (lam.2 + 1) * (Real.log (cholA2 (vecToMat v)) : ℂ))) v₀ := by
    have dlog1 : DifferentiableAt ℝ (fun v : Vec16 ↦ (Real.log (cholA1 (vecToMat v)) : ℂ)) v₀ :=
      dofReal (da1.log da1_pos.ne')
    have dlog2 : DifferentiableAt ℝ (fun v : Vec16 ↦ (Real.log (cholA2 (vecToMat v)) : ℂ)) v₀ :=
      dofReal (da2.log da2_pos.ne')
    have darg : DifferentiableAt ℝ (fun v : Vec16 ↦
        -(lam.1 + 2) * (Real.log (cholA1 (vecToMat v)) : ℂ) -
          (lam.2 + 1) * (Real.log (cholA2 (vecToMat v)) : ℂ)) v₀ :=
      ((differentiableAt_const (-(lam.1 + 2))).fun_mul dlog1).fun_sub
        ((differentiableAt_const (lam.2 + 1)).fun_mul dlog2)
    have hexp : DifferentiableAt ℂ Complex.exp
        (-(lam.1 + 2) * (Real.log (cholA1 (vecToMat v₀)) : ℂ) -
          (lam.2 + 1) * (Real.log (cholA2 (vecToMat v₀)) : ℂ)) :=
      Complex.differentiable_exp.differentiableAt
    exact (hexp.restrictScalars ℝ).comp v₀ darg
  exact dexp.mul dpoly

/-- Every principal-series Wigner basis function admits a smooth extension to $4 \times 4$ real
matrices around every $g \in Sp(4,\mathbb{R})$, expressing `drSp4Real` as a continuous
$\mathbb{R}$-linear functional of $X \in \mathfrak{sp}(4,\mathbb{R})$. -/
theorem exists_clm_drSp4Real_principalWignerBasis {δ : ZMod 2 × ZMod 2} (lam : ℂ × ℂ)
    {j n m₁ m₂ : ℚ} (hsc : IsSpinCharge j n) (hm₁ : IsWeight j m₁) (hm₂ : m₂ ∈ admissibleM j n δ)
    (g : Matrix.symplecticGroup (Fin 2) ℝ) :
    ∃ L : LieAlgebra.Symplectic.sp (Fin 2) ℝ →ₗ[ℝ] ℂ,
      ∀ X : LieAlgebra.Symplectic.sp (Fin 2) ℝ,
        HasDerivAt (fun t : ℝ ↦ (principalWignerBasis δ lam j n m₁ m₂).1 (g * sp4Exp X t))
          (L X) 0 := by
  obtain ⟨hj, _⟩ := (isSpinCharge_iff j n).mp hsc
  have hwm₂ : IsWeight j m₂ := (mem_weightFinset_iff hj).mp (mem_admissibleM_iff.mp hm₂).1
  let d : ℕ := (2 * j).num.toNat
  let s : ℤ := (j + n).num
  let p₁ : Fin (d + 1) := Fin.ofNat (d + 1) (Int.toNat ⌊j - m₁⌋)
  let p₂ : Fin (d + 1) := Fin.ofNat (d + 1) (Int.toNat ⌊j - m₂⌋)
  let F : Vec16 → ℂ := fun v ↦ smoothWignerExt lam d s p₁ p₂ (vecToMat v)
  have hF_diff : DifferentiableAt ℝ F (matToVec g.1) :=
    differentiableAt_smoothWignerExt lam d s p₁ p₂ g
  have hF_eq : ∀ h : Matrix.symplecticGroup (Fin 2) ℝ,
      (principalWignerBasis δ lam j n m₁ m₂).1 h = F (matToVec h.1) := fun h ↦ by
    dsimp only [F]
    rw [vecToMat_matToVec]
    exact smoothWignerExt_agrees hsc hm₁ hwm₂ (principalWignerBasis δ lam j n m₁ m₂)
      (principalWignerBasis_embedK lam hsc hm₁ hm₂) h
  let dF : Vec16 →L[ℝ] ℂ := fderiv ℝ F (matToVec g.1)
  have hlin_add : ∀ A B : Mat4R, matToVec (A + B) = matToVec A + matToVec B := fun _ _ ↦ rfl
  have hlin_smul : ∀ (c : ℝ) (A : Mat4R), matToVec (c • A) = c • matToVec A := fun _ _ ↦ rfl
  refine ⟨{ toFun := fun X ↦ dF (matToVec (g.1 * X.1))
            map_add' := fun X Y ↦ by
              rw [AddMemClass.coe_add, Matrix.mul_add, hlin_add, map_add]
            map_smul' := fun c X ↦ by
              rw [SetLike.val_smul, Matrix.mul_smul, hlin_smul, map_smul, RingHom.id_apply] },
    fun X ↦ ?_⟩
  have hcurve : HasDerivAt (fun t : ℝ ↦ matToVec (g.1 * NormedSpace.exp (t • X.1)))
      (matToVec (g.1 * X.1)) (0 : ℝ) := by
    rw [hasDerivAt_pi]
    rintro ⟨a, b⟩
    dsimp only [matToVec]
    have heq : (fun t : ℝ ↦ (g.1 * NormedSpace.exp (t • X.1)) a b) =
        fun t : ℝ ↦ ∑ r : Fin 2 ⊕ Fin 2, g.1 a r * NormedSpace.exp (t • X.1) r b := by
      ext t; simp [Matrix.mul_apply]
    have hval : (g.1 * X.1) a b = ∑ r : Fin 2 ⊕ Fin 2, g.1 a r * X.1 r b := by
      simp [Matrix.mul_apply]
    rw [heq, hval]
    exact HasDerivAt.fun_sum fun r _ ↦
      (Matrix.hasDerivAt_exp_smul_apply_zero X.1 r b).const_mul (g.1 a r)
  have hF0 : HasFDerivAt F dF
      ((fun t : ℝ ↦ matToVec (g.1 * NormedSpace.exp (t • X.1))) (0 : ℝ)) := by
    simpa [dF, zero_smul, NormedSpace.exp_zero, Matrix.mul_one] using hF_diff.hasFDerivAt
  have hcomp := hF0.comp_hasDerivAt (0 : ℝ) hcurve
  have hfun : (fun t : ℝ ↦ (principalWignerBasis δ lam j n m₁ m₂).1 (g * sp4Exp X t)) =
      F ∘ fun t : ℝ ↦ matToVec (g.1 * NormedSpace.exp (t • X.1)) := by
    ext t; exact hF_eq (g * sp4Exp X t)
  rw [hfun]
  exact hcomp

/-- Additivity of `drSp4` on principal-series Wigner basis functions. -/
theorem drSp4_add_principalWignerBasis {δ : ZMod 2 × ZMod 2} (lam : ℂ × ℂ) {j n m₁ m₂ : ℚ}
    (hsc : IsSpinCharge j n) (hm₁ : IsWeight j m₁) (hm₂ : m₂ ∈ admissibleM j n δ)
    (Z₁ Z₂ : sp4C) (g : Matrix.symplecticGroup (Fin 2) ℝ) :
    drSp4 (Z₁ + Z₂) (principalWignerBasis δ lam j n m₁ m₂).1 g =
      drSp4 Z₁ (principalWignerBasis δ lam j n m₁ m₂).1 g +
        drSp4 Z₂ (principalWignerBasis δ lam j n m₁ m₂).1 g := by
  obtain ⟨L, hL⟩ := exists_clm_drSp4Real_principalWignerBasis lam hsc hm₁ hm₂ g
  have hdr : ∀ X : LieAlgebra.Symplectic.sp (Fin 2) ℝ,
      drSp4Real X (principalWignerBasis δ lam j n m₁ m₂).1 g = L X := fun X ↦
    (hL X).deriv
  have hre : sp4RePart (Z₁ + Z₂) = sp4RePart Z₁ + sp4RePart Z₂ := by
    apply Subtype.ext; ext a b; simp
  have him : sp4ImPart (Z₁ + Z₂) = sp4ImPart Z₁ + sp4ImPart Z₂ := by
    apply Subtype.ext; ext a b; simp
  rw [drSp4_def, drSp4_def, drSp4_def, hre, him, hdr, hdr, hdr, hdr, hdr, hdr, map_add, map_add]
  ring

/-- $\mathbb{C}$-homogeneity of `drSp4` on principal-series Wigner basis functions. -/
theorem drSp4_smul_principalWignerBasis {δ : ZMod 2 × ZMod 2} (lam : ℂ × ℂ) {j n m₁ m₂ : ℚ}
    (hsc : IsSpinCharge j n) (hm₁ : IsWeight j m₁) (hm₂ : m₂ ∈ admissibleM j n δ)
    (c : ℂ) (Z : sp4C) (g : Matrix.symplecticGroup (Fin 2) ℝ) :
    drSp4 (c • Z) (principalWignerBasis δ lam j n m₁ m₂).1 g =
      c * drSp4 Z (principalWignerBasis δ lam j n m₁ m₂).1 g := by
  obtain ⟨L, hL⟩ := exists_clm_drSp4Real_principalWignerBasis lam hsc hm₁ hm₂ g
  have hdr : ∀ X : LieAlgebra.Symplectic.sp (Fin 2) ℝ,
      drSp4Real X (principalWignerBasis δ lam j n m₁ m₂).1 g = L X := fun X ↦
    (hL X).deriv
  have hre : sp4RePart (c • Z) = c.re • sp4RePart Z - c.im • sp4ImPart Z := by
    apply Subtype.ext; ext a b; simp [Complex.mul_re]
  have him : sp4ImPart (c • Z) = c.im • sp4RePart Z + c.re • sp4ImPart Z := by
    apply Subtype.ext; ext a b; simp [Complex.mul_im, add_comm]
  rw [drSp4_def, drSp4_def, hre, him, hdr, hdr, hdr, hdr, map_sub, map_add, map_smul, map_smul,
    map_smul, map_smul]
  simp only [Complex.real_smul]
  conv_rhs => rw [← Complex.re_add_im c]
  ring_nf; rw [I_sq]; ring

/-- Negation linearity of `drSp4` on principal-series Wigner basis functions. -/
theorem drSp4_neg_principalWignerBasis {δ : ZMod 2 × ZMod 2} (lam : ℂ × ℂ) {j n m₁ m₂ : ℚ}
    (hsc : IsSpinCharge j n) (hm₁ : IsWeight j m₁) (hm₂ : m₂ ∈ admissibleM j n δ)
    (Z : sp4C) (g : Matrix.symplecticGroup (Fin 2) ℝ) :
    drSp4 (-Z) (principalWignerBasis δ lam j n m₁ m₂).1 g =
      -drSp4 Z (principalWignerBasis δ lam j n m₁ m₂).1 g := by
  simpa using drSp4_smul_principalWignerBasis lam hsc hm₁ hm₂ (-1 : ℂ) Z g

/-- Subtraction linearity of `drSp4` on principal-series Wigner basis functions. -/
theorem drSp4_sub_principalWignerBasis {δ : ZMod 2 × ZMod 2} (lam : ℂ × ℂ) {j n m₁ m₂ : ℚ}
    (hsc : IsSpinCharge j n) (hm₁ : IsWeight j m₁) (hm₂ : m₂ ∈ admissibleM j n δ)
    (Z₁ Z₂ : sp4C) (g : Matrix.symplecticGroup (Fin 2) ℝ) :
    drSp4 (Z₁ - Z₂) (principalWignerBasis δ lam j n m₁ m₂).1 g =
      drSp4 Z₁ (principalWignerBasis δ lam j n m₁ m₂).1 g -
        drSp4 Z₂ (principalWignerBasis δ lam j n m₁ m₂).1 g := by
  rw [sub_eq_add_neg, drSp4_add_principalWignerBasis lam hsc hm₁ hm₂,
    drSp4_neg_principalWignerBasis lam hsc hm₁ hm₂, sub_eq_add_neg]

/-- Finite-sum linearity of `drSp4` on principal-series Wigner basis functions. -/
theorem drSp4_sum_principalWignerBasis {ι : Type*} {δ : ZMod 2 × ZMod 2} (lam : ℂ × ℂ)
    {j n m₁ m₂ : ℚ} (hsc : IsSpinCharge j n) (hm₁ : IsWeight j m₁) (hm₂ : m₂ ∈ admissibleM j n δ)
    (s : Finset ι) (Z : ι → sp4C) (g : Matrix.symplecticGroup (Fin 2) ℝ) :
    drSp4 (∑ i ∈ s, Z i) (principalWignerBasis δ lam j n m₁ m₂).1 g =
      ∑ i ∈ s, drSp4 (Z i) (principalWignerBasis δ lam j n m₁ m₂).1 g := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using drSp4_smul_principalWignerBasis lam hsc hm₁ hm₂ (0 : ℂ) 0 g
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      drSp4_add_principalWignerBasis lam hsc hm₁ hm₂, ih]

/-- Left infinitesimal action `dlSp4 Z` preserves `principalSeriesSpace δ lam` on every
principal-series Wigner basis function. -/
theorem dlSp4_principalWignerBasis_mem {δ : ZMod 2 × ZMod 2} (lam : ℂ × ℂ) {j n m₁ m₂ : ℚ}
    (hsc : IsSpinCharge j n) (hm₁ : IsWeight j m₁) (hm₂ : m₂ ∈ admissibleM j n δ) (Z : sp4C) :
    dlSp4 Z (principalWignerBasis δ lam j n m₁ m₂).1 ∈ principalSeriesSpace δ lam := by
  rw [mem_principalSeriesSpace_iff]
  intro g m a n₀
  let f := principalWignerBasis δ lam j n m₁ m₂
  let c : ℂ := (((sp4PrincipalChar δ (lam + sp4Rho) m a)⁻¹ : ℂˣ) : ℂ)
  have hreal : ∀ X : LieAlgebra.Symplectic.sp (Fin 2) ℝ,
      dlSp4Real X f.1 (g * m * a * n₀) = c * dlSp4Real X f.1 g := fun X ↦ by
    obtain ⟨L, hL⟩ := exists_clm_drSp4Real_principalWignerBasis lam hsc hm₁ hm₂ g
    have hd0 : HasDerivAt (fun t : ℝ ↦ f.1 (sp4Exp X (-t) * g)) (L (-spConjAd g⁻¹ X)) 0 := by
      have heq : (fun t : ℝ ↦ f.1 (sp4Exp X (-t) * g)) =
          fun t : ℝ ↦ f.1 (g * sp4Exp (-spConjAd g⁻¹ X) t) := by
        ext t; rw [mul_sp4Exp_neg_spConjAd]
      rw [heq]; exact hL (-spConjAd g⁻¹ X)
    have hd1 : HasDerivAt (fun t : ℝ ↦ c * f.1 (sp4Exp X (-t) * g))
        (c * L (-spConjAd g⁻¹ X)) 0 := hd0.const_mul c
    have hcurve : (fun t : ℝ ↦ f.1 (sp4Exp X (-t) * (g * m * a * n₀))) =
        fun t : ℝ ↦ c * f.1 (sp4Exp X (-t) * g) := by
      ext t
      simpa only [mul_assoc] using (mem_principalSeriesSpace_iff.mp f.2) (sp4Exp X (-t) * g) m a n₀
    rw [dlSp4Real_def, dlSp4Real_def, hcurve, hd1.deriv, hd0.deriv]
  rw [dlSp4_def, dlSp4_def, hreal (sp4RePart Z), hreal (sp4ImPart Z)]
  ring

end Papers.arxiv_1909_01510

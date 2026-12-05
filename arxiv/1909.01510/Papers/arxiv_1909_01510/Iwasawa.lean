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

public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Papers.arxiv_1909_01510.Structure
public import Papers.arxiv_1909_01510.WignerD

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.Units
import TauCeti.Algebra.Lie.UniversalEnveloping.Module
import TauCeti.Geometry.Lie.Exponential.OneParameter
import TauCeti.LinearAlgebra.Matrix.Triangular
import TauCeti.Topology.Instances.Matrix

/-!
# Harish–Chandra Shift and Group-Level Iwasawa Decomposition for $Sp(4,\mathbb{R})$

Formalizes Subsection 2.2.4 (Casimir elements and Harish–Chandra shift) and Section 3 (rank-one
and global group-level Iwasawa decompositions) of Zhuohui Zhang,
*Intertwining Operator for $Sp(4,\mathbb{R})$ and Orthogonal Polynomials* (`arXiv:1909.01510v1`).

## Main declarations

* `casimirElement_sp4C_eq_pbw`: explicit PBW expansion of `TauCeti.casimirElement ℂ sp4C` in the
  Chevalley generators of $\mathfrak{sp}(4,\mathbb{C})$.
* `sp4Omega2Cartan`, `sp4Omega4Cartan`, `harishChandraShift`, `harishChandraShift_omega2`,
  `harishChandraShift_omega4`, `harishChandra_weyl_invariant`: Cartan parts of $\Omega_2, \Omega_4$
  and their Weyl-invariant images under $\gamma'(H_1) = H_1 - 2$, $\gamma'(H_2) = H_2 - 1$.
* `sl2ChiPos`, `sl2ChiNeg`, `sl2CartanH`, `sl2Kappa`, `sl2Kappa_eq_exp_arctan`,
  `sl2_iwasawa_chiNeg`: rank-one $SL(2,\mathbb{R})$ Iwasawa factorization `(\ref{IwasawaGroup})`.
* `phiSl2`, `PhiSl2`, `PhiSl2_cartanInv`, `PhiSl2_iwasawa_chiNeg`,
  `kappaAlpha1_eq_embedK`, `kappaAlpha2_eq_embedK`: simple-root $\mathfrak{sl}(2,\mathbb{R})$ and
  $SL(2,\mathbb{R})$ embeddings into $\mathfrak{sp}(4,\mathbb{R})$ and $Sp(4,\mathbb{R})$ and
  explicit $U(2)$ preimages of $\kappa_{\alpha_i}(t)$.
* `sp4MaximalCompactK`, `sp4SplitTorusA0`, `sp4UnipotentN0`, `sp4N0Elem`,
  `sp4_weyl_conj_n0_iwasawa`, `sp4IwasawaHomeomorph`, `sp4_existsUnique_iwasawa`: unipotent
  subgroup $N_0$, Weyl-conjugated root factorization, and global topological Iwasawa decomposition
  $Sp(4,\mathbb{R}) \simeq_t K \times A_0 \times N_0$.

## Source correspondence

* Subsection 2.2.4 (`Sp4.tex` lines 605–625):
  `casimirElement_sp4C_eq_pbw`, `harishChandraShift_omega2`, `harishChandraShift_omega4`,
  `harishChandra_weyl_invariant`.
* Section 3 (`Sp4.tex` lines 627–684, , ):
  `sl2_iwasawa_chiNeg`, `phiSl2_generators`, `PhiSl2_generators`, `PhiSl2_cartanInv`,
  `sp4_weyl_conj_n0_iwasawa`, `sp4IwasawaHomeomorph`, `sp4_existsUnique_iwasawa`.

## Formalization Notes

None for Subsection 2.2.4 and Section 3 (note that in line 631 vs. line 672, $h_\alpha(a)$ denotes
the multiplicative subgroup element $\Phi_\alpha(\mathrm{diag}(a, a^{-1})) = \exp((\log a)H_\alpha)$
for $a > 0$, under which `(\ref{IwasawaGroup})` holds identically for all $t \in \mathbb{R}$).
-/

public section

noncomputable section

open LieAlgebra Matrix UniversalEnvelopingAlgebra

namespace Papers.arxiv_1909_01510

/-! ### Subsection 2.2.4: Casimir Elements and Harish–Chandra Homomorphism -/

section HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

private def sp4RealVec : Fin 10 → LieAlgebra.Symplectic.sp (Fin 2) ℝ
  | 0 => sp4H1
  | 1 => sp4H2
  | 2 => sp4X_a1
  | 3 => sp4Xm_a1
  | 4 => sp4X_a2
  | 5 => sp4X_a1a2
  | 6 => sp4X_2a1a2
  | 7 => sp4Xm_a2
  | 8 => sp4Xm_a1a2
  | 9 => sp4Xm_2a1a2

private def sp4ComplexVec : Fin 10 → sp4C := fun i ↦ spRealToComplex (sp4RealVec i)

private def sp4DualRealScale : Fin 10 → ℂ
  | 0 => 1 / 12
  | 1 => 1 / 12
  | 2 => 1 / 12
  | 3 => 1 / 12
  | 4 => 1 / 6
  | 5 => 1 / 12
  | 6 => 1 / 6
  | 7 => 1 / 6
  | 8 => 1 / 12
  | 9 => 1 / 6

private def sp4DualPerm : Fin 10 → Fin 10
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | 3 => 2
  | 4 => 7
  | 5 => 8
  | 6 => 9
  | 7 => 4
  | 8 => 5
  | 9 => 6

private def sp4DualVec : Fin 10 → sp4C :=
  fun i ↦ sp4DualRealScale i • sp4ComplexVec (sp4DualPerm i)

private lemma real_trace_mul_fin2sum (A B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) :
    (A * B).trace =
      (A (.inl 0) (.inl 0) * B (.inl 0) (.inl 0) + A (.inl 0) (.inl 1) * B (.inl 1) (.inl 0) +
       A (.inl 0) (.inr 0) * B (.inr 0) (.inl 0) + A (.inl 0) (.inr 1) * B (.inr 1) (.inl 0)) +
      (A (.inl 1) (.inl 0) * B (.inl 0) (.inl 1) + A (.inl 1) (.inl 1) * B (.inl 1) (.inl 1) +
       A (.inl 1) (.inr 0) * B (.inr 0) (.inl 1) + A (.inl 1) (.inr 1) * B (.inr 1) (.inl 1)) +
      (A (.inr 0) (.inl 0) * B (.inl 0) (.inr 0) + A (.inr 0) (.inl 1) * B (.inl 1) (.inr 0) +
       A (.inr 0) (.inr 0) * B (.inr 0) (.inr 0) + A (.inr 0) (.inr 1) * B (.inr 1) (.inr 0)) +
      (A (.inr 1) (.inl 0) * B (.inl 0) (.inr 1) + A (.inr 1) (.inl 1) * B (.inl 1) (.inr 1) +
       A (.inr 1) (.inr 0) * B (.inr 0) (.inr 1) + A (.inr 1) (.inr 1) * B (.inr 1) (.inr 1)) := by
  simp [Matrix.trace, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, add_assoc]

private lemma trace_spRealToComplex_mul (X Y : LieAlgebra.Symplectic.sp (Fin 2) ℝ) :
    Matrix.trace ((spRealToComplex X : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) *
        (spRealToComplex Y : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)) =
      ((Matrix.trace ((X : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) *
        (Y : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)) : ℝ) : ℂ) := by
  simp [Matrix.trace, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]

private lemma real_trace_dualPerm (i j : Fin 10) :
    (((sp4RealVec (sp4DualPerm i)).1 * (sp4RealVec j).1).trace : ℂ) *
        (6 * sp4DualRealScale i) =
      if i = j then 1 else 0 := by
  rw [real_trace_mul_fin2sum]
  fin_cases i <;> fin_cases j <;>
    simp [sp4RealVec, sp4DualPerm, sp4DualRealScale] <;> norm_num

private lemma killingForm_sp4DualVec (i j : Fin 10) :
    killingForm ℂ sp4C (sp4DualVec i) (sp4ComplexVec j) =
      if i = j then 1 else 0 := by
  dsimp only [sp4DualVec, sp4ComplexVec]
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, LieAlgebra.Symplectic.killingForm_apply,
    Fintype.card_fin, trace_spRealToComplex_mul]
  push_cast
  rw [show (2 * (2 : ℂ) + 2) = 6 by norm_num]
  linear_combination real_trace_dualPerm i j

private lemma linearIndependent_sp4ComplexVec : LinearIndependent ℂ sp4ComplexVec := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h0 := congrArg (killingForm ℂ sp4C (sp4DualVec i)) hc
  simp only [map_sum, map_smul, map_zero, smul_eq_mul, killingForm_sp4DualVec, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h0
  exact h0

private def sp4ExplicitBasis : Module.Basis (Fin 10) ℂ sp4C :=
  basisOfLinearIndependentOfCardEqFinrank linearIndependent_sp4ComplexVec
    (by rw [Fintype.card_fin, finrank_sp4C])

@[simp] private lemma sp4ExplicitBasis_apply (i : Fin 10) :
    sp4ExplicitBasis i = sp4ComplexVec i := by
  simp [sp4ExplicitBasis]

private lemma killingDualBasis_sp4ExplicitBasis (i : Fin 10) :
    TauCeti.killingDualBasis sp4ExplicitBasis i = sp4DualVec i := by
  have hnd := LieAlgebra.IsKilling.killingForm_nondegenerate ℂ sp4C
  have hexp := LinearMap.BilinForm.sum_apply_smul_dualBasis hnd sp4ExplicitBasis (sp4DualVec i)
  simp only [sp4ExplicitBasis_apply, killingForm_sp4DualVec, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hexp
  exact hexp

private lemma sp4_coroot_brackets_real :
    ⁅sp4X_a1, sp4Xm_a1⁆ = sp4H1 - sp4H2 ∧
    ⁅sp4X_a2, sp4Xm_a2⁆ = sp4H2 ∧
    ⁅sp4X_a1a2, sp4Xm_a1a2⁆ = sp4H1 + sp4H2 ∧
    ⁅sp4X_2a1a2, sp4Xm_2a1a2⁆ = sp4H1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply Subtype.ext <;>
    ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
    simp [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket,
      Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]

private lemma pbw_casimir_linear_id {A : Type*} [Ring A] [Algebra ℂ A]
    (h₁ h₂ xa₁ xma₁ xa₂ xma₂ xa₁a₂ xma₁a₂ x2a₁a₂ xm2a₁a₂ : A)
    (c1 : xa₁ * xma₁ = xma₁ * xa₁ + (h₁ - h₂))
    (c2 : xa₂ * xma₂ = xma₂ * xa₂ + h₂)
    (c3 : xa₁a₂ * xma₁a₂ = xma₁a₂ * xa₁a₂ + (h₁ + h₂))
    (c4 : x2a₁a₂ * xm2a₁a₂ = xm2a₁a₂ * x2a₁a₂ + h₁) :
    let v : Fin 10 → A := ![h₁, h₂, xa₁, xma₁, xa₂, xa₁a₂, x2a₁a₂, xma₂, xma₁a₂, xm2a₁a₂]
    (∑ i : Fin 10, v i * (sp4DualRealScale i • v (sp4DualPerm i))) =
      (1 / 12 : ℂ) • (h₁ ^ 2 + h₂ ^ 2 + (4 : ℂ) • h₁ + (2 : ℂ) • h₂ +
        (2 : ℂ) • (xma₁ * xa₁ + (2 : ℂ) • (xma₂ * xa₂) +
          xma₁a₂ * xa₁a₂ + (2 : ℂ) • (xm2a₁a₂ * x2a₁a₂))) := by
  intro v
  rw [(by decide : (Finset.univ : Finset (Fin 10)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9})]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
    not_false_eq_true, or_self, Finset.sum_singleton]
  dsimp only [v, sp4DualPerm, sp4DualRealScale, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  simp only [Algebra.mul_smul_comm]
  rw [c1, c2, c3, c4, pow_two, pow_two]
  module

/-- Explicit PBW expansion of the quadratic Casimir element
$\Omega_2 \in U(\mathfrak{sp}(4,\mathbb{C}))$ matching `Sp4.tex` lines 608–610. -/
theorem casimirElement_sp4C_eq_pbw :
    let ιC : sp4C →ₗ⁅ℂ⁆ UniversalEnvelopingAlgebra ℂ sp4C := ι ℂ
    let H₁ := ιC (spRealToComplex sp4H1)
    let H₂ := ιC (spRealToComplex sp4H2)
    let Xa₁ := ιC (spRealToComplex sp4X_a1)
    let Xma₁ := ιC (spRealToComplex sp4Xm_a1)
    let Xa₂ := ιC (spRealToComplex sp4X_a2)
    let Xma₂ := ιC (spRealToComplex sp4Xm_a2)
    let Xa₁a₂ := ιC (spRealToComplex sp4X_a1a2)
    let Xma₁a₂ := ιC (spRealToComplex sp4Xm_a1a2)
    let X2a₁a₂ := ιC (spRealToComplex sp4X_2a1a2)
    let Xm2a₁a₂ := ιC (spRealToComplex sp4Xm_2a1a2)
    TauCeti.casimirElement ℂ sp4C =
      (1 / 12 : ℂ) • (H₁ ^ 2 + H₂ ^ 2 + (4 : ℂ) • H₁ + (2 : ℂ) • H₂ +
        (2 : ℂ) • (Xma₁ * Xa₁ + (2 : ℂ) • (Xma₂ * Xa₂) +
          Xma₁a₂ * Xa₁a₂ + (2 : ℂ) • (Xm2a₁a₂ * X2a₁a₂))) := by
  intro ιC H₁ H₂ Xa₁ Xma₁ Xa₂ Xma₂ Xa₁a₂ Xma₁a₂ X2a₁a₂ Xm2a₁a₂
  have hcomm (X Y : LieAlgebra.Symplectic.sp (Fin 2) ℝ) :
      ιC (spRealToComplex X) * ιC (spRealToComplex Y) =
        ιC (spRealToComplex Y) * ιC (spRealToComplex X) +
          ιC (spRealToComplex ⁅X, Y⁆) := by
    have h := TauCeti.UniversalEnvelopingAlgebra.mul_sub_mul_eq_map_ι_lie
      (AlgHom.id ℂ (UniversalEnvelopingAlgebra ℂ sp4C)) (spRealToComplex X) (spRealToComplex Y)
    simp only [AlgHom.id_apply] at h
    rw [← spRealToComplex_lie] at h
    exact sub_eq_iff_eq_add'.mp h
  obtain ⟨hb1, hb2, hb3, hb4⟩ := sp4_coroot_brackets_real
  have c1 : Xa₁ * Xma₁ = Xma₁ * Xa₁ + (H₁ - H₂) := by
    dsimp only [Xa₁, Xma₁, H₁, H₂]; rw [hcomm, hb1, map_sub, map_sub]
  have c2 : Xa₂ * Xma₂ = Xma₂ * Xa₂ + H₂ := by
    dsimp only [Xa₂, Xma₂, H₂]; rw [hcomm, hb2]
  have c3 : Xa₁a₂ * Xma₁a₂ = Xma₁a₂ * Xa₁a₂ + (H₁ + H₂) := by
    dsimp only [Xa₁a₂, Xma₁a₂, H₁, H₂]; rw [hcomm, hb3, map_add, map_add]
  have c4 : X2a₁a₂ * Xm2a₁a₂ = Xm2a₁a₂ * X2a₁a₂ + H₁ := by
    dsimp only [X2a₁a₂, Xm2a₁a₂, H₁]; rw [hcomm, hb4]
  rw [TauCeti.casimirElement_eq_sum sp4ExplicitBasis]
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans
    (pbw_casimir_linear_id H₁ H₂ Xa₁ Xma₁ Xa₂ Xma₂ Xa₁a₂ Xma₁a₂ X2a₁a₂ Xm2a₁a₂ c1 c2 c3 c4)
  rw [sp4ExplicitBasis_apply, killingDualBasis_sp4ExplicitBasis]
  dsimp only [sp4DualVec]
  rw [map_smul]
  fin_cases i <;> rfl

/-- Cartan part $H_1^2 + H_2^2 + 4H_1 + 2H_2$ (scaled by $1/12$) of $\Omega_2$ in
$\mathbb{C}[H_1, H_2]$. -/
def sp4Omega2Cartan : MvPolynomial (Fin 2) ℂ :=
  (1 / 12 : ℂ) • (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 +
    4 * MvPolynomial.X 0 + 2 * MvPolynomial.X 1)

/-- Cartan part of the quartic Casimir element $\Omega_4$ in $\mathbb{C}[H_1, H_2]$
(`Sp4.tex` line 614). -/
def sp4Omega4Cartan : MvPolynomial (Fin 2) ℂ :=
  (1 / 5184 : ℂ) • ((MvPolynomial.X 0 + MvPolynomial.X 1 + 3) ^ 4 -
    2 * (2 * MvPolynomial.X 0 * MvPolynomial.X 1 + 2 * MvPolynomial.X 0 +
      4 * MvPolynomial.X 1 + 7) *
      ((MvPolynomial.X 0 + 2) ^ 2 + (MvPolynomial.X 1 + 1) ^ 2) - 11)

/-- Harish–Chandra shift algebra homomorphism
$\gamma' : \mathbb{C}[H_1, H_2] \to \mathbb{C}[H_1, H_2]$ sending $H_1 \mapsto H_1 - 2$ and
$H_2 \mapsto H_2 - 1$ (`Sp4.tex` line 619, $\rho = (2, 1)$). -/
def harishChandraShift : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.aeval ![MvPolynomial.X 0 - MvPolynomial.C sp4Rho.1,
    MvPolynomial.X 1 - MvPolynomial.C sp4Rho.2]

@[simp] theorem harishChandraShift_X0 :
    harishChandraShift (MvPolynomial.X 0) = MvPolynomial.X 0 - 2 := by
  have hρ : sp4Rho.1 = 2 := rfl
  simp [harishChandraShift, hρ, map_ofNat]

@[simp] theorem harishChandraShift_X1 :
    harishChandraShift (MvPolynomial.X 1) = MvPolynomial.X 1 - 1 := by
  have hρ : sp4Rho.2 = 1 := rfl
  simp [harishChandraShift, hρ]

/-- Image $\gamma'(\Omega_2) = \frac{1}{12}(H_1^2 + H_2^2 - 5)$ (`Sp4.tex` line 623). -/
theorem harishChandraShift_omega2 :
    harishChandraShift sp4Omega2Cartan =
      (1 / 12 : ℂ) • (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 5) := by
  simp only [sp4Omega2Cartan, Algebra.smul_def, map_add, map_mul, map_pow, map_ofNat,
    AlgHom.commutes, harishChandraShift_X0, harishChandraShift_X1]
  ring

/-- Image $\gamma'(\Omega_4) =
\frac{1}{5184}(H_1^4 + H_2^4 + 6 H_1^2 H_2^2 - 6(H_1^2 + H_2^2) - 11)$ (`Sp4.tex` line 624). -/
theorem harishChandraShift_omega4 :
    harishChandraShift sp4Omega4Cartan =
      (1 / 5184 : ℂ) • (MvPolynomial.X 0 ^ 4 + MvPolynomial.X 1 ^ 4 +
        6 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 -
        6 * (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) - 11) := by
  simp only [sp4Omega4Cartan, Algebra.smul_def, map_sub, map_add, map_mul, map_pow,
    map_ofNat, map_one, AlgHom.commutes, harishChandraShift_X0, harishChandraShift_X1]
  ring

/-- Evaluation of $\gamma'(\Omega_2)$ and $\gamma'(\Omega_4)$ on weight coordinates
$(\lambda_1, \lambda_2)$ is invariant under the simple reflections $w_{\alpha_1}, w_{\alpha_2}$. -/
theorem harishChandra_weyl_invariant (lam : ℂ × ℂ) :
    let evalW (w : ℂ × ℂ) (P : MvPolynomial (Fin 2) ℂ) : ℂ := MvPolynomial.aeval ![w.1, w.2] P
    evalW (sp4Weyl1Weight lam) (harishChandraShift sp4Omega2Cartan) =
      evalW lam (harishChandraShift sp4Omega2Cartan) ∧
    evalW (sp4Weyl2Weight lam) (harishChandraShift sp4Omega2Cartan) =
      evalW lam (harishChandraShift sp4Omega2Cartan) ∧
    evalW (sp4Weyl1Weight lam) (harishChandraShift sp4Omega4Cartan) =
      evalW lam (harishChandraShift sp4Omega4Cartan) ∧
    evalW (sp4Weyl2Weight lam) (harishChandraShift sp4Omega4Cartan) =
      evalW lam (harishChandraShift sp4Omega4Cartan) := by
  dsimp only
  have hw1 : sp4Weyl1Weight lam = (lam.2, lam.1) := rfl
  have hw2 : sp4Weyl2Weight lam = (lam.1, -lam.2) := rfl
  rw [harishChandraShift_omega2, harishChandraShift_omega4, hw1, hw2]
  simp only [AlgHom.map_smul_of_tower, map_sub, map_add, map_mul,
    map_pow, map_ofNat, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    smul_eq_mul]
  refine ⟨by ring, by ring, by ring, by ring⟩

end HarishChandra

/-! ### Section 3.1: Rank-One $SL(2,\mathbb{R})$ Iwasawa Identity and Simple-Root Embeddings -/

section RankOneIwasawa

open scoped Matrix.Norms.Operator
attribute [local instance 100] LieRing.ofAssociativeRing

/-- Upper unipotent generator $\chi_+(t) = \begin{pmatrix} 1 & t \\ 0 & 1 \end{pmatrix}$ in
$SL(2,\mathbb{R})$. -/
@[expose] def sl2ChiPos (t : ℝ) : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨Matrix.of ![![1, t], ![0, 1]], by simp [Matrix.det_fin_two]⟩

/-- Lower unipotent generator $\chi_-(t) = \begin{pmatrix} 1 & 0 \\ t & 1 \end{pmatrix}$ in
$SL(2,\mathbb{R})$. -/
@[expose] def sl2ChiNeg (t : ℝ) : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨Matrix.of ![![1, 0], ![t, 1]], by simp [Matrix.det_fin_two]⟩

/-- Multiplicative split-torus element $h(a) = \begin{pmatrix} a & 0 \\ 0 & a^{-1} \end{pmatrix}$ in
$SL(2,\mathbb{R})$ for $a \ne 0$. -/
@[expose] def sl2CartanH (a : ℝ) (ha : a ≠ 0) : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨Matrix.of ![![a, 0], ![0, a⁻¹]], by simp [Matrix.det_fin_two, mul_inv_cancel₀ ha]⟩

/-- Compact rotation factor
$\kappa(t) = (1 + t^2)^{-1/2} \begin{pmatrix} 1 & -t \\ t & 1 \end{pmatrix}$ in
$SO(2) \subset SL(2,\mathbb{R})$ (`Sp4.tex` lines 639–642). -/
@[expose] def sl2Kappa (t : ℝ) : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨Matrix.of ![![1 / Real.sqrt (1 + t ^ 2), -t / Real.sqrt (1 + t ^ 2)],
      ![t / Real.sqrt (1 + t ^ 2), 1 / Real.sqrt (1 + t ^ 2)]], by
    have hsq : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
    have hne : Real.sqrt (1 + t ^ 2) ≠ 0 := by positivity
    simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hne]
    rw [hsq]
    ring⟩

/-- Exponential realization $\kappa(t) = \exp(\arctan(-t)(E_{01} - E_{10}))$
(`Sp4.tex` line 639). -/
theorem sl2Kappa_eq_exp_arctan (t : ℝ) :
    (sl2Kappa t : Matrix (Fin 2) (Fin 2) ℝ) =
      NormedSpace.exp (Real.arctan (-t) • Matrix.of ![![0, (1 : ℝ)], ![-1, 0]]) := by
  let θ := Real.arctan (-t)
  let J₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, (1 : ℝ)], ![-1, 0]]
  have hsqJ : J₂ * J₂ = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [J₂, Matrix.mul_apply, Fin.sum_univ_two]
  let f : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦ Real.cos s • 1 + Real.sin s • J₂
  let g : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦ NormedSpace.exp ((θ - s) • J₂) * f s
  have hf : ∀ s, HasDerivAt f (f s * J₂) s := fun s ↦ by
    have h1 := (Real.hasDerivAt_cos s).smul_const (1 : Matrix (Fin 2) (Fin 2) ℝ)
    have h2 := (Real.hasDerivAt_sin s).smul_const J₂
    refine (h1.add h2).congr_deriv ?_
    dsimp only [f]
    simp only [add_mul, smul_mul_assoc, one_mul, hsqJ, smul_neg, neg_smul]
    abel
  have hcomm : ∀ s, J₂ * f s = f s * J₂ := fun s ↦ by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [f, J₂, Matrix.mul_apply, Fin.sum_univ_two]
  have hg : ∀ s, HasDerivAt g 0 s := fun s ↦ by
    have hu : HasDerivAt (HSub.hSub θ) (-1) s := by simpa using (hasDerivAt_id s).const_sub θ
    have hexp := (hasDerivAt_exp_smul_const J₂ (θ - s)).scomp s hu
    have hsum : (-1 : ℝ) • (NormedSpace.exp ((θ - s) • J₂) * J₂) * f s +
        NormedSpace.exp ((θ - s) • J₂) * (f s * J₂) = 0 := by
      rw [neg_one_smul, neg_mul, mul_assoc, hcomm s, neg_add_cancel]
    exact (hexp.mul (hf s)).congr_deriv hsum
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hg s).differentiableAt)
    (fun s ↦ (hg s).deriv) θ 0
  have hg0 : g 0 = NormedSpace.exp (θ • J₂) := by
    simp [g, f, sub_zero, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero]
  have hgθ : g θ = Real.cos θ • 1 + Real.sin θ • J₂ := by
    simp [g, f, sub_self, zero_smul, NormedSpace.exp_zero, one_mul]
  have hexp : NormedSpace.exp (θ • J₂) = Real.cos θ • 1 + Real.sin θ • J₂ := by
    rw [← hg0, ← hgθ, hconst]
  change (sl2Kappa t : Matrix (Fin 2) (Fin 2) ℝ) = NormedSpace.exp (θ • J₂)
  rw [hexp]
  simp only [θ, Real.arctan_neg, Real.cos_neg, Real.sin_neg, Real.cos_arctan, Real.sin_arctan]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl2Kappa, J₂]
  ring

/-- Rank-one $SL(2,\mathbb{R})$ Iwasawa factorization
$\chi_-(t) = \kappa(t)\, h(\sqrt{1+t^2})\, \chi_+(t / (1+t^2))$ (,
`Sp4.tex` line 635). -/
theorem sl2_iwasawa_chiNeg (t : ℝ) :
    sl2ChiNeg t =
      sl2Kappa t * sl2CartanH (Real.sqrt (1 + t ^ 2)) (by positivity) *
        sl2ChiPos (t / (1 + t ^ 2)) := by
  apply Subtype.ext
  have hsq : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
  have hne : Real.sqrt (1 + t ^ 2) ≠ 0 := by positivity
  have h1t : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
  dsimp only [sl2ChiNeg, sl2Kappa, sl2CartanH, sl2ChiPos]
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;>
    field_simp [hne, h1t] <;> ring_nf <;> simp only [hsq] <;> ring

private lemma phiSl2Zero_mem (X : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) :
    Matrix.fromBlocks X.1 0 0 (-X.1ᵀ) ∈ LieAlgebra.Symplectic.sp (Fin 2) ℝ := by
  rw [Matrix.mem_symplecticLieAlgebra_iff]
  exact ⟨by simp, by simp, fun i j ↦ by simp⟩

/-- Short simple-root Lie algebra embedding $\phi_{\alpha_1} : \mathfrak{sl}(2,\mathbb{R})
\hookrightarrow \mathfrak{sp}(4,\mathbb{R})$. -/
def phiSl2Zero :
    LieAlgebra.SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ LieAlgebra.Symplectic.sp (Fin 2) ℝ where
  toFun X := ⟨Matrix.fromBlocks X.1 0 0 (-X.1ᵀ), phiSl2Zero_mem X⟩
  map_add' X Y := by
    apply Subtype.ext
    ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;> simp <;> ring
  map_smul' c X := by
    apply Subtype.ext
    ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;> simp
  map_lie' {X Y} := by
    apply Subtype.ext
    dsimp only
    have hxy : (⁅X, Y⁆ : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ).1 = X.1 * Y.1 - Y.1 * X.1 := rfl
    rw [hxy, LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket]
    simp only [Matrix.fromBlocks_multiply]
    ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]

private def phiSl2OneMat (X : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks
    (Matrix.of ![![0, 0], ![0, X 0 0]]) (Matrix.of ![![0, 0], ![0, X 0 1]])
    (Matrix.of ![![0, 0], ![0, X 1 0]]) (Matrix.of ![![0, 0], ![0, X 1 1]])

private lemma phiSl2One_mem (X : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) :
    phiSl2OneMat X.1 ∈ LieAlgebra.Symplectic.sp (Fin 2) ℝ := by
  rw [Matrix.mem_symplecticLieAlgebra_iff, phiSl2OneMat]
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩ <;>
    fin_cases i <;> fin_cases j <;> simp

/-- Long simple-root Lie algebra embedding $\phi_{\alpha_2} : \mathfrak{sl}(2,\mathbb{R})
\hookrightarrow \mathfrak{sp}(4,\mathbb{R})$. -/
def phiSl2One :
    LieAlgebra.SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ LieAlgebra.Symplectic.sp (Fin 2) ℝ where
  toFun X := ⟨phiSl2OneMat X.1, phiSl2One_mem X⟩
  map_add' X Y := by
    apply Subtype.ext
    ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;> simp [phiSl2OneMat]
    ring
  map_smul' c X := by
    apply Subtype.ext
    ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;> simp [phiSl2OneMat]
  map_lie' {X Y} := by
    apply Subtype.ext
    dsimp only
    have hxy : (⁅X, Y⁆ : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ).1 = X.1 * Y.1 - Y.1 * X.1 := rfl
    rw [hxy, LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket]
    dsimp only [phiSl2OneMat]
    simp only [Matrix.fromBlocks_multiply]
    ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Simple-root Lie algebra embeddings
$\phi_{\alpha_i} : \mathfrak{sl}(2,\mathbb{R}) \hookrightarrow \mathfrak{sp}(4,\mathbb{R})$
(`Sp4.tex` lines 670–671). -/
def phiSl2 : Fin 2 → LieAlgebra.SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ LieAlgebra.Symplectic.sp (Fin 2) ℝ
  | 0 => phiSl2Zero
  | 1 => phiSl2One

@[simp] private lemma coe_phiSl2_zero (X : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) :
    (phiSl2 0 X).1 = Matrix.fromBlocks X.1 0 0 (-X.1ᵀ) := rfl

@[simp] private lemma coe_phiSl2_one (X : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) :
    (phiSl2 1 X).1 = Matrix.fromBlocks
      (Matrix.of ![![0, 0], ![0, X.1 0 0]]) (Matrix.of ![![0, 0], ![0, X.1 0 1]])
      (Matrix.of ![![0, 0], ![0, X.1 1 0]]) (Matrix.of ![![0, 0], ![0, X.1 1 1]]) := rfl

/-- Action of $\phi_{\alpha_i}$ on the standard $\mathfrak{sl}(2,\mathbb{R})$ triple (`Sp4.tex`
line 671). -/
theorem phiSl2_generators :
    let ePos : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ :=
      ⟨Matrix.of ![![0, 1], ![0, 0]], by simp [Matrix.trace, Fin.sum_univ_two]⟩
    let eNeg : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ :=
      ⟨Matrix.of ![![0, 0], ![1, 0]], by simp [Matrix.trace, Fin.sum_univ_two]⟩
    let hStd : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ :=
      ⟨Matrix.of ![![1, 0], ![0, -1]], by simp [Matrix.trace, Fin.sum_univ_two]⟩
    phiSl2 0 ePos = sp4X_a1 ∧ phiSl2 0 eNeg = sp4Xm_a1 ∧ phiSl2 0 hStd = sp4HAlpha 0 ∧
    phiSl2 1 ePos = sp4X_a2 ∧ phiSl2 1 eNeg = sp4Xm_a2 ∧ phiSl2 1 hStd = sp4HAlpha 1 := by
  dsimp only
  have hh0 : sp4HAlpha 0 = sp4H1 - sp4H2 := rfl
  have hh1 : sp4HAlpha 1 = sp4H2 := rfl
  rw [hh0, hh1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply Subtype.ext <;>
    ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;> simp

/-- Inverse-transpose matrix $(g^T)^{-1}$ of $g \in SL(2,\mathbb{R})$. -/
@[expose] def sl2SympInv (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![g.1 1 1, -g.1 1 0], ![-g.1 0 1, g.1 0 0]]

/-- Right and left inverse identities for `sl2SympInv` against $g^T$. -/
theorem sl2SympInv_mul_transpose (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    sl2SympInv g * g.1ᵀ = 1 ∧ g.1ᵀ * sl2SympInv g = 1 := by
  have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact g.2
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [sl2SympInv, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith

private lemma PhiSl2Zero_mem (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    Matrix.fromBlocks g.1 0 0 (sl2SympInv g) ∈ Matrix.symplecticGroup (Fin 2) ℝ := by
  rw [SymplecticGroup.mem_iff]
  have h := (sl2SympInv_mul_transpose g).1
  have hT : g.1 * (sl2SympInv g)ᵀ = 1 := by
    have := congrArg Matrix.transpose h; simpa using this
  simp [Matrix.J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, h, hT]

/-- Short simple-root Lie group homomorphism $\Phi_{\alpha_1} : SL(2,\mathbb{R}) \to
Sp(4,\mathbb{R})$. -/
def PhiSl2Zero : Matrix.SpecialLinearGroup (Fin 2) ℝ →* Matrix.symplecticGroup (Fin 2) ℝ where
  toFun g := ⟨Matrix.fromBlocks g.1 0 0 (sl2SympInv g), PhiSl2Zero_mem g⟩
  map_one' := by
    apply Subtype.ext; ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;> simp [sl2SympInv]
  map_mul' g h := by
    apply Subtype.ext
    rw [Submonoid.coe_mul]
    dsimp only
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.fromBlocks_multiply]
    ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
      simp [sl2SympInv, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private def PhiSl2OneMat (M : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks
    (Matrix.of ![![1, 0], ![0, M 0 0]]) (Matrix.of ![![0, 0], ![0, M 0 1]])
    (Matrix.of ![![0, 0], ![0, M 1 0]]) (Matrix.of ![![1, 0], ![0, M 1 1]])

private lemma PhiSl2One_mem (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    PhiSl2OneMat g.1 ∈ Matrix.symplecticGroup (Fin 2) ℝ := by
  have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact g.2
  rw [SymplecticGroup.mem_iff, PhiSl2OneMat]
  simp only [Matrix.J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
  ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
    simp [Matrix.vecHead, Matrix.vecTail, Function.swap] <;> linarith

/-- Long simple-root Lie group homomorphism $\Phi_{\alpha_2} : SL(2,\mathbb{R}) \to
Sp(4,\mathbb{R})$. -/
def PhiSl2One : Matrix.SpecialLinearGroup (Fin 2) ℝ →* Matrix.symplecticGroup (Fin 2) ℝ where
  toFun g := ⟨PhiSl2OneMat g.1, PhiSl2One_mem g⟩
  map_one' := by
    apply Subtype.ext
    ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;> simp [PhiSl2OneMat]
  map_mul' g h := by
    apply Subtype.ext
    rw [Submonoid.coe_mul]
    dsimp only [PhiSl2OneMat]
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.fromBlocks_multiply]
    ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Simple-root Lie group homomorphisms $\Phi_{\alpha_i} : SL(2,\mathbb{R}) \to Sp(4,\mathbb{R})$
(`Sp4.tex` lines 669–674). -/
def PhiSl2 : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℝ →* Matrix.symplecticGroup (Fin 2) ℝ
  | 0 => PhiSl2Zero
  | 1 => PhiSl2One

/-- Underlying block matrix of $\Phi_{\alpha_1}(g)$. -/
@[simp] theorem coe_PhiSl2_zero (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    (PhiSl2 0 g : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) =
      Matrix.fromBlocks g.1 0 0 (sl2SympInv g) :=
  (rfl)

/-- Underlying block matrix of $\Phi_{\alpha_2}(g)$. -/
@[simp] theorem coe_PhiSl2_one (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    (PhiSl2 1 g : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) = Matrix.fromBlocks
      (Matrix.of ![![1, 0], ![0, g.1 0 0]]) (Matrix.of ![![0, 0], ![0, g.1 0 1]])
      (Matrix.of ![![0, 0], ![0, g.1 1 0]]) (Matrix.of ![![1, 0], ![0, g.1 1 1]]) :=
  (rfl)

/-- Standard Weyl representative $\begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix} \in
SL(2,\mathbb{R})$. -/
@[expose] def sl2Weyl : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨Matrix.of ![![0, 1], ![-1, 0]], by simp [Matrix.det_fin_two]⟩

/-- Action of $\Phi_{\alpha_i}$ on $\chi_\pm(t)$, $h(a)$, and `sl2Weyl` (`Sp4.tex` lines 538 and
672). -/
theorem PhiSl2_generators (t : ℝ) {a : ℝ} (ha : a ≠ 0) :
    (PhiSl2 0 (sl2ChiPos t) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) =
      1 + t • sp4X_a1.1 ∧
    (PhiSl2 0 (sl2ChiNeg t) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) =
      1 + t • sp4Xm_a1.1 ∧
    (PhiSl2 0 (sl2CartanH a ha) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) =
      Matrix.diagonal (Sum.elim ![a, a⁻¹] ![a⁻¹, a]) ∧
    PhiSl2 0 sl2Weyl = wAlpha1 ∧
    (PhiSl2 1 (sl2ChiPos t) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) =
      1 + t • sp4X_a2.1 ∧
    (PhiSl2 1 (sl2ChiNeg t) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) =
      1 + t • sp4Xm_a2.1 ∧
    (PhiSl2 1 (sl2CartanH a ha) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) =
      Matrix.diagonal (Sum.elim ![1, a] ![1, a⁻¹]) ∧
    PhiSl2 1 sl2Weyl = wAlpha2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [coe_PhiSl2_zero]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [sl2ChiPos, sl2SympInv]
  · rw [coe_PhiSl2_zero]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [sl2ChiNeg, sl2SympInv]
  · rw [coe_PhiSl2_zero]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [sl2CartanH, sl2SympInv]
  · apply Subtype.ext
    rw [coe_PhiSl2_zero, ← embedK_wAlpha1U2, coe_embedK, embedKMat_apply]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [sl2Weyl, sl2SympInv]
  · rw [coe_PhiSl2_one]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [sl2ChiPos]
  · rw [coe_PhiSl2_one]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [sl2ChiNeg]
  · rw [coe_PhiSl2_one]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [sl2CartanH]
  · apply Subtype.ext
    rw [coe_PhiSl2_one, ← embedK_wAlpha2U2, coe_embedK, coe_wAlpha2U2, embedKMat_apply]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [sl2Weyl]

/-- Cartan involution on $SL(2,\mathbb{R})$: $\theta'(g) = (g^T)^{-1}$. -/
@[expose] def sl2CartanInv (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨sl2SympInv g, by
    have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
      rw [← Matrix.det_fin_two]; exact g.2
    dsimp only [sl2SympInv]
    simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith⟩

/-- Equivariance $\Phi_{\alpha_i}(\theta'(g)) = \theta(\Phi_{\alpha_i}(g))$ (`Sp4.tex` line 674). -/
theorem PhiSl2_cartanInv (k : Fin 2) (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    PhiSl2 k (sl2CartanInv g) = sp4CartanInv (PhiSl2 k g) := by
  have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact g.2
  suffices hmul : (PhiSl2 k (sl2CartanInv g) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) *
      (PhiSl2 k g : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)ᵀ = 1 by
    apply Subtype.ext
    rw [coe_sp4CartanInv]
    exact (Matrix.inv_eq_left_inv hmul).symm
  fin_cases k
  · simp only [Fin.zero_eta, Fin.isValue, coe_PhiSl2_zero, Matrix.fromBlocks_transpose,
      Matrix.fromBlocks_multiply]
    ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
      simp [sl2CartanInv, sl2SympInv, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
        Matrix.vecHead, Matrix.vecTail, Function.swap] <;> linarith
  · simp only [Fin.mk_one, Fin.isValue, coe_PhiSl2_one, Matrix.fromBlocks_transpose,
      Matrix.fromBlocks_multiply]
    ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
      simp [sl2CartanInv, sl2SympInv, Matrix.vecHead, Matrix.vecTail, Function.swap] <;> linarith

/-- Rank-one Iwasawa identity in $Sp(4,\mathbb{R})$ along each simple root $\alpha_i$. -/
theorem PhiSl2_iwasawa_chiNeg (k : Fin 2) (t : ℝ) :
    PhiSl2 k (sl2ChiNeg t) =
      PhiSl2 k (sl2Kappa t) * PhiSl2 k (sl2CartanH (Real.sqrt (1 + t ^ 2)) (by positivity)) *
        PhiSl2 k (sl2ChiPos (t / (1 + t ^ 2))) := by
  rw [← map_mul, ← map_mul, ← sl2_iwasawa_chiNeg]

/-- Explicit $U(2)$ preimage of $\kappa_{\alpha_1}(t) = \Phi_{\alpha_1}(\kappa(t))$ under `embedK`:
$\kappa_{\alpha_1}(t) = \mathrm{embedK}(e^{-2\arctan(t)\,\gamma_2})$. -/
theorem kappaAlpha1_eq_embedK (t : ℝ) :
    PhiSl2 0 (sl2Kappa t) = embedK (u2OneParam 2 (-2 * Real.arctan t)) := by
  apply Subtype.ext
  have hc : Real.cos (-2 * Real.arctan t / 2) = 1 / Real.sqrt (1 + t ^ 2) := by
    rw [show -2 * Real.arctan t / 2 = -Real.arctan t by ring, Real.cos_neg, Real.cos_arctan]
  have hs : Real.sin (-2 * Real.arctan t / 2) = -t / Real.sqrt (1 + t ^ 2) := by
    rw [show -2 * Real.arctan t / 2 = -Real.arctan t by ring, Real.sin_neg, Real.sin_arctan,
      neg_div]
  have hu : (u2OneParam 2 (-2 * Real.arctan t) : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.of ![![((1 / Real.sqrt (1 + t ^ 2) : ℝ) : ℂ), ((-t / Real.sqrt (1 + t ^ 2) : ℝ) : ℂ)],
        ![((t / Real.sqrt (1 + t ^ 2) : ℝ) : ℂ), ((1 / Real.sqrt (1 + t ^ 2) : ℝ) : ℂ)]] := by
    rw [u2OneParam_two_coe]
    have harg : (-(2 * (Real.arctan t : ℂ))) / 2 = ((-2 * Real.arctan t / 2 : ℝ) : ℂ) := by
      push_cast; ring
    have hcos : Complex.cos (-(2 * (Real.arctan t : ℂ)) / 2) =
        ((1 / Real.sqrt (1 + t ^ 2) : ℝ) : ℂ) := by
      rw [harg, ← Complex.ofReal_cos, hc]
    have hsin : Complex.sin (-(2 * (Real.arctan t : ℂ)) / 2) =
        ((-t / Real.sqrt (1 + t ^ 2) : ℝ) : ℂ) := by
      rw [harg, ← Complex.ofReal_sin, hs]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hcos, hsin]
    ring
  rw [coe_PhiSl2_zero, coe_embedK, hu, embedKMat_apply]
  dsimp only [sl2Kappa, sl2SympInv]
  ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;> simp <;> ring

/-- Explicit $U(2)$ preimage of $\kappa_{\alpha_2}(t) = \Phi_{\alpha_2}(\kappa(t))$ under `embedK`:
$\kappa_{\alpha_2}(t) = \mathrm{embedK}(e^{-\arctan(t)\,\gamma_0} e^{\arctan(t)\,\gamma_3})$. -/
theorem kappaAlpha2_eq_embedK (t : ℝ) :
    PhiSl2 1 (sl2Kappa t) =
      embedK (u2OneParam 0 (-Real.arctan t) * u2OneParam 3 (Real.arctan t)) := by
  apply Subtype.ext
  have hexp : Complex.exp (-(Complex.I * (Real.arctan t : ℂ))) =
      ((1 / Real.sqrt (1 + t ^ 2) : ℝ) : ℂ) +
        Complex.I * ((-t / Real.sqrt (1 + t ^ 2) : ℝ) : ℂ) := by
    rw [show -(Complex.I * (Real.arctan t : ℂ)) = ((-Real.arctan t : ℝ) : ℂ) * Complex.I by
          push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
        Real.cos_arctan, Real.sin_arctan]
    push_cast
    ring
  have hmul : (u2OneParam 0 (-Real.arctan t) : Matrix (Fin 2) (Fin 2) ℂ) *
      (u2OneParam 3 (Real.arctan t) : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal ![1, Complex.exp (-(Complex.I * (Real.arctan t : ℂ)))] := by
    simp only [u2OneParam_zero_coe, u2OneParam_three_coe]
    ext i j; fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero, Matrix.diagonal_apply_eq,
        ← Complex.exp_add]
      convert Complex.exp_zero using 2
      push_cast; ring
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp only [Fin.mk_one, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add, Matrix.diagonal_apply_eq,
        ← Complex.exp_add]
      congr 1; push_cast; ring
  rw [coe_PhiSl2_one, coe_embedK, Submonoid.coe_mul, hmul, embedKMat_apply]
  dsimp only [sl2Kappa]
  ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;> simp [hexp]
  ring

end RankOneIwasawa

/-! ### Section 3.2: Unipotent Subgroup $N_0$, Weyl Factorization, and Global Iwasawa $K A_0 N_0$ -/

section GlobalIwasawa

/-- Maximal compact subgroup $K = \mathrm{range}(\mathrm{embedK}) \le Sp(4,\mathbb{R})$. -/
@[expose] def sp4MaximalCompactK : Subgroup (Matrix.symplecticGroup (Fin 2) ℝ) := embedK.range

/-- Split torus $A_0 = \{\mathrm{diag}(a_1, a_2, a_1^{-1}, a_2^{-1}) \mid a_1, a_2 > 0\} \le
Sp(4,\mathbb{R})$. -/
@[expose] def sp4A0Elem {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    Matrix.symplecticGroup (Fin 2) ℝ :=
  ⟨Matrix.diagonal (Sum.elim ![a₁, a₂] ![a₁⁻¹, a₂⁻¹]), by
    rw [SymplecticGroup.mem_iff]
    simp only [Matrix.J, Matrix.diagonal_transpose]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.diagonal_apply,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.one_apply, Matrix.neg_apply,
        Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Fin.zero_eta,
        Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, zero_ne_one,
        one_ne_zero, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, mul_one, mul_neg] <;>
      field_simp [ha₁.ne', ha₂.ne'] <;> ring⟩

/-- Subgroup $A_0 \le Sp(4,\mathbb{R})$ of positive split-torus matrices. -/
def sp4SplitTorusA0 : Subgroup (Matrix.symplecticGroup (Fin 2) ℝ) where
  carrier := {g | ∃ (a₁ a₂ : ℝ) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂), g = sp4A0Elem ha₁ ha₂}
  mul_mem' := by
    rintro _ _ ⟨a₁, a₂, ha₁, ha₂, rfl⟩ ⟨b₁, b₂, hb₁, hb₂, rfl⟩
    refine ⟨a₁ * b₁, a₂ * b₂, mul_pos ha₁ hb₁, mul_pos ha₂ hb₂, Subtype.ext ?_⟩
    rw [Submonoid.coe_mul]
    simp only [sp4A0Elem, Matrix.diagonal_mul_diagonal]
    congr 1
    ext (i | i) <;> fin_cases i <;> simp [mul_comm]
  one_mem' := ⟨1, 1, one_pos, one_pos, Subtype.ext (by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [sp4A0Elem])⟩
  inv_mem' := by
    rintro _ ⟨a₁, a₂, ha₁, ha₂, rfl⟩
    refine ⟨a₁⁻¹, a₂⁻¹, inv_pos.mpr ha₁, inv_pos.mpr ha₂, ?_⟩
    refine (eq_inv_of_mul_eq_one_right (Subtype.ext ?_)).symm
    rw [Submonoid.coe_mul, Submonoid.coe_one, ← Matrix.diagonal_one]
    simp only [sp4A0Elem, Matrix.diagonal_mul_diagonal]
    congr 1
    ext (i | i) <;> fin_cases i <;>
      dsimp only [Sum.elim_inl, Sum.elim_inr, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.one_apply] <;>
      field_simp [ha₁.ne', ha₂.ne']

@[simp] theorem mem_sp4SplitTorusA0_iff (g : Matrix.symplecticGroup (Fin 2) ℝ) :
    g ∈ sp4SplitTorusA0 ↔
      ∃ (a₁ a₂ : ℝ) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂), g = sp4A0Elem ha₁ ha₂ :=
  Iff.rfl

/-- Explicit 4-parameter element of the upper unipotent radical $N_0 \le Sp(4,\mathbb{R})$. -/
@[expose] def sp4N0Elem (x₁ x₂ x₃ x₄ : ℝ) : Matrix.symplecticGroup (Fin 2) ℝ :=
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, x₁], ![0, 1]]
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![-x₁, 1]]
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![x₄, x₃], ![x₃, x₂]]
  ⟨Matrix.fromBlocks A (A * S) 0 D, by
    rw [SymplecticGroup.mem_iff]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [A, D, S, Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two] <;> ring⟩

/-- Equivalence reordering $(e_1, e_2, f_2, f_1)$ so $N_0$ becomes upper unitriangular in
$GL(4,\mathbb{R})$. -/
def chamberEquiv : Fin 4 ≃ (Fin 2 ⊕ Fin 2) where
  toFun
    | 0 => .inl 0
    | 1 => .inl 1
    | 2 => .inr 1
    | 3 => .inr 0
  invFun
    | .inl 0 => 0
    | .inl 1 => 1
    | .inr 0 => 3
    | .inr 1 => 2
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by rcases x with x | x <;> fin_cases x <;> rfl

@[simp] private lemma chamberEquiv_zero : chamberEquiv 0 = .inl 0 := rfl
@[simp] private lemma chamberEquiv_one : chamberEquiv 1 = .inl 1 := rfl
@[simp] private lemma chamberEquiv_two : chamberEquiv 2 = .inr 1 := rfl
@[simp] private lemma chamberEquiv_three : chamberEquiv 3 = .inr 0 := rfl
@[simp] private lemma chamberEquiv_symm_inl_zero : chamberEquiv.symm (.inl 0) = 0 := rfl
@[simp] private lemma chamberEquiv_symm_inl_one : chamberEquiv.symm (.inl 1) = 1 := rfl
@[simp] private lemma chamberEquiv_symm_inr_zero : chamberEquiv.symm (.inr 0) = 3 := rfl
@[simp] private lemma chamberEquiv_symm_inr_one : chamberEquiv.symm (.inr 1) = 2 := rfl

/-- Upper unipotent subgroup $N_0 \le Sp(4,\mathbb{R})$. -/
def sp4UnipotentN0 : Subgroup (Matrix.symplecticGroup (Fin 2) ℝ) where
  carrier := {g | ∃ x₁ x₂ x₃ x₄ : ℝ, g = sp4N0Elem x₁ x₂ x₃ x₄}
  mul_mem' := by
    rintro _ _ ⟨a₁, a₂, a₃, a₄, rfl⟩ ⟨b₁, b₂, b₃, b₄, rfl⟩
    refine ⟨a₁ + b₁,
      a₂ + b₂,
      a₃ + b₃ - b₁ * a₂,
      a₄ + b₄ - 2 * b₁ * a₃ + b₁ ^ 2 * a₂,
      Subtype.ext ?_⟩
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [sp4N0Elem, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two] <;> ring
  one_mem' := ⟨0, 0, 0, 0, Subtype.ext (by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [sp4N0Elem])⟩
  inv_mem' := by
    rintro _ ⟨x₁, x₂, x₃, x₄, rfl⟩
    refine ⟨-x₁, -x₂, -x₃ - x₁ * x₂, -x₄ - 2 * x₁ * x₃ - x₁ ^ 2 * x₂, ?_⟩
    refine (eq_inv_of_mul_eq_one_right (Subtype.ext ?_)).symm
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [sp4N0Elem, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two] <;> ring

@[simp] theorem mem_sp4UnipotentN0_iff (g : Matrix.symplecticGroup (Fin 2) ℝ) :
    g ∈ sp4UnipotentN0 ↔ ∃ x₁ x₂ x₃ x₄ : ℝ, g = sp4N0Elem x₁ x₂ x₃ x₄ :=
  Iff.rfl

private lemma coe_wAlpha1_mat :
    wAlpha1.1 = Matrix.fromBlocks (Matrix.of ![![0, (1 : ℝ)], ![-1, 0]]) 0 0
      (Matrix.of ![![0, (1 : ℝ)], ![-1, 0]]) := by
  have hw := (PhiSl2_generators 0 one_ne_zero).2.2.2.1.symm
  rw [hw]
  change (PhiSl2 0 sl2Weyl : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) = _
  rw [coe_PhiSl2_zero]
  dsimp only [sl2SympInv]
  ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;> simp [sl2Weyl]

private lemma coe_wAlpha2_mat :
    wAlpha2.1 = Matrix.fromBlocks
      (Matrix.of ![![1, 0], ![0, 0]]) (Matrix.of ![![0, 0], ![0, 1]])
      (Matrix.of ![![0, 0], ![0, -1]]) (Matrix.of ![![1, 0], ![0, 0]]) := by
  have hw := (PhiSl2_generators 0 one_ne_zero).2.2.2.2.2.2.2.symm
  rw [hw]
  change (PhiSl2 1 sl2Weyl : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) = _
  rw [coe_PhiSl2_one]
  ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;> simp [sl2Weyl]

/-- Weyl-conjugated nilpotent factorization and Iwasawa coordinate identity (`Sp4.tex` lines
678–683): for every $n \in N_0$ and each simple root $\alpha_i$, there exist $t \in \mathbb{R}$
and $n' \in N_0$ such that $w_{\alpha_i}^{-1} n w_{\alpha_i} = \chi_{-\alpha_i}(t) n' =
\kappa_{\alpha_i}(t)\, h_{\alpha_i}(\sqrt{1+t^2})\, \chi_{\alpha_i}(t / (1+t^2))\, n'$. -/
theorem sp4_weyl_conj_n0_iwasawa (n : Matrix.symplecticGroup (Fin 2) ℝ) (hn : n ∈ sp4UnipotentN0) :
    (∃ (t : ℝ) (n' : Matrix.symplecticGroup (Fin 2) ℝ), n' ∈ sp4UnipotentN0 ∧
      wAlpha1⁻¹ * n * wAlpha1 = PhiSl2 0 (sl2ChiNeg t) * n' ∧
      wAlpha1⁻¹ * n * wAlpha1 =
        PhiSl2 0 (sl2Kappa t) * PhiSl2 0 (sl2CartanH (Real.sqrt (1 + t ^ 2)) (by positivity)) *
          PhiSl2 0 (sl2ChiPos (t / (1 + t ^ 2))) * n') ∧
    (∃ (t : ℝ) (n' : Matrix.symplecticGroup (Fin 2) ℝ), n' ∈ sp4UnipotentN0 ∧
      wAlpha2⁻¹ * n * wAlpha2 = PhiSl2 1 (sl2ChiNeg t) * n' ∧
      wAlpha2⁻¹ * n * wAlpha2 =
        PhiSl2 1 (sl2Kappa t) * PhiSl2 1 (sl2CartanH (Real.sqrt (1 + t ^ 2)) (by positivity)) *
          PhiSl2 1 (sl2ChiPos (t / (1 + t ^ 2))) * n') := by
  obtain ⟨x₁, x₂, x₃, x₄, rfl⟩ := hn
  have hw1inv : (wAlpha1⁻¹).1 = wAlpha1.1ᵀ := by
    have h := (map_inv embedK wAlpha1U2).symm
    rw [embedK_wAlpha1U2] at h
    rw [h, coe_embedK, embedKMat_apply, ← embedK_wAlpha1U2, coe_embedK, embedKMat_apply]
    ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;> simp
  have hw2inv : (wAlpha2⁻¹).1 = wAlpha2.1ᵀ := by
    have h := (map_inv embedK wAlpha2U2).symm
    rw [embedK_wAlpha2U2] at h
    rw [h, coe_embedK, embedKMat_apply, ← embedK_wAlpha2U2, coe_embedK, embedKMat_apply]
    ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;> simp
  have hc1 : wAlpha1⁻¹ * sp4N0Elem x₁ x₂ x₃ x₄ * wAlpha1 =
      PhiSl2 0 (sl2ChiNeg (-x₁)) * sp4N0Elem 0 x₄ (-x₃) x₂ := by
    apply Subtype.ext
    rw [Submonoid.coe_mul, Submonoid.coe_mul, Submonoid.coe_mul, hw1inv, coe_wAlpha1_mat,
      coe_PhiSl2_zero]
    dsimp only [sl2ChiNeg, sl2SympInv, sp4N0Elem]
    simp only [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
    ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hc2 : wAlpha2⁻¹ * sp4N0Elem x₁ x₂ x₃ x₄ * wAlpha2 =
      PhiSl2 1 (sl2ChiNeg (-x₂)) *
        sp4N0Elem (-(x₃ + x₁ * x₂)) 0 x₁ (x₄ + 2 * x₁ * x₃ + x₁ ^ 2 * x₂) := by
    apply Subtype.ext
    rw [Submonoid.coe_mul, Submonoid.coe_mul, Submonoid.coe_mul, hw2inv, coe_wAlpha2_mat,
      coe_PhiSl2_one]
    dsimp only [sl2ChiNeg, sp4N0Elem]
    simp only [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
    ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  refine ⟨⟨-x₁, sp4N0Elem 0 x₄ (-x₃) x₂, ⟨0, x₄, -x₃, x₂, rfl⟩, hc1, ?_⟩,
          ⟨-x₂, sp4N0Elem (-(x₃ + x₁ * x₂)) 0 x₁ (x₄ + 2 * x₁ * x₃ + x₁ ^ 2 * x₂),
            ⟨-(x₃ + x₁ * x₂), 0, x₁, x₄ + 2 * x₁ * x₃ + x₁ ^ 2 * x₂, rfl⟩, hc2, ?_⟩⟩
  · rw [← PhiSl2_iwasawa_chiNeg 0 (-x₁), hc1]
  · rw [← PhiSl2_iwasawa_chiNeg 1 (-x₂), hc2]

/-- Group isomorphism $GL(\mathrm{Fin}\,2 \oplus \mathrm{Fin}\,2, \mathbb{R}) \simeq_*
GL(4, \mathbb{R})$ induced by `chamberEquiv`. -/
def chamberGL : GL (Fin 2 ⊕ Fin 2) ℝ ≃* GL (Fin 4) ℝ :=
  Units.mapEquiv (Matrix.reindexAlgEquiv ℝ ℝ chamberEquiv.symm).toMulEquiv

/-- Symplectic form matrix in `Fin 4` chamber coordinates. -/
def j4Mat : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.reindex chamberEquiv.symm chamberEquiv.symm (Matrix.J (Fin 2) ℝ)

@[simp] private lemma j4Mat_apply (i j : Fin 4) :
    j4Mat i j = Matrix.J (Fin 2) ℝ (chamberEquiv i) (chamberEquiv j) := rfl

/-- Symplectic form unit in $GL(4,\mathbb{R})$. -/
def j4GL : GL (Fin 4) ℝ where
  val := j4Mat
  inv := -j4Mat
  val_inv := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.J, Matrix.mul_apply, Fin.sum_univ_four]
  inv_val := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.J, Matrix.mul_apply, Fin.sum_univ_four]

private lemma j4GL_mem_unitary : j4GL ∈ unitarySubgroup (GL (Fin 4) ℝ) := by
  rw [TauCeti.mem_unitarySubgroup_GL_iff_mem_unitaryGroup, Matrix.mem_unitaryGroup_iff,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [j4GL, Matrix.J, Matrix.mul_apply, Fin.sum_univ_four]

/-- Inverse-transpose unit $(g^{-1})^T$ in $GL(4,\mathbb{R})$. -/
def transposeInvGL4 (g : GL (Fin 4) ℝ) : GL (Fin 4) ℝ where
  val := (g⁻¹).1ᵀ
  inv := g.1ᵀ
  val_inv := by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
  inv_val := by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]

/-- Symplectic involution $g \mapsto J_4 (g^{-1})^T J_4^{-1}$ on $GL(4,\mathbb{R})$. -/
def sympInvAut4 : GL (Fin 4) ℝ →* GL (Fin 4) ℝ where
  toFun g := j4GL * transposeInvGL4 g * j4GL⁻¹
  map_one' := by
    have h1 : transposeInvGL4 1 = 1 := by
      apply Units.ext; simp [transposeInvGL4]
    rw [h1, mul_one, mul_inv_cancel]
  map_mul' g h := by
    have hm : transposeInvGL4 (g * h) = transposeInvGL4 g * transposeInvGL4 h := by
      apply Units.ext; simp [transposeInvGL4, Matrix.transpose_mul]
    rw [hm]
    simp only [mul_assoc, inv_mul_cancel_left]

private lemma sympInvAut4_eq_self_iff (g : GL (Fin 4) ℝ) :
    sympInvAut4 g = g ↔ g.1 * j4Mat * g.1ᵀ = j4Mat := by
  have hj_inv : (j4GL⁻¹).1 = -j4Mat := rfl
  have hj_val : j4GL.1 = j4Mat := rfl
  constructor
  · intro h
    have hval := congrArg Units.val h
    simp only [sympInvAut4, transposeInvGL4, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mul,
      hj_val, hj_inv] at hval
    have hjj : -j4Mat * j4Mat = 1 := j4GL.inv_val
    calc g.1 * j4Mat * g.1ᵀ
        = (j4Mat * (g⁻¹).1ᵀ * -j4Mat) * j4Mat * g.1ᵀ := by rw [hval]
      _ = j4Mat * (g⁻¹).1ᵀ * (-j4Mat * j4Mat) * g.1ᵀ := by simp only [Matrix.mul_assoc]
      _ = j4Mat * ((g⁻¹).1ᵀ * g.1ᵀ) := by rw [hjj, Matrix.mul_one, Matrix.mul_assoc]
      _ = j4Mat := by
          rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one, Matrix.mul_one]
  · intro h
    apply Units.ext
    simp only [sympInvAut4, transposeInvGL4, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mul,
      hj_val, hj_inv]
    have hjj' : j4Mat * -j4Mat = 1 := j4GL.val_inv
    calc j4Mat * (g⁻¹).1ᵀ * -j4Mat
        = (g.1 * j4Mat * g.1ᵀ) * (g⁻¹).1ᵀ * -j4Mat := by rw [h]
      _ = g.1 * j4Mat * (g.1ᵀ * (g⁻¹).1ᵀ) * -j4Mat := by simp only [Matrix.mul_assoc]
      _ = g.1 * (j4Mat * -j4Mat) := by
          rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one, Matrix.mul_one,
            Matrix.mul_assoc]
      _ = g.1 := by rw [hjj', Matrix.mul_one]

/-- Characterization of `GLSymplectic` via fixed points of `sympInvAut4`. -/
theorem chamberGL_mem_symplectic_iff (g : GL (Fin 2 ⊕ Fin 2) ℝ) :
    g ∈ TauCeti.GLSymplectic (Fin 2) ℝ ↔ sympInvAut4 (chamberGL g) = chamberGL g := by
  rw [sympInvAut4_eq_self_iff, TauCeti.GLSymplectic.mem_iff]
  have hval : (chamberGL g).1 = Matrix.reindex chamberEquiv.symm chamberEquiv.symm g.1 := rfl
  rw [hval]
  constructor
  · intro h
    ext i j
    have hij := congrFun (congrFun h (chamberEquiv i)) (chamberEquiv j)
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_four,
      Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Matrix.transpose_apply,
      j4Mat_apply, Fin.isValue, chamberEquiv_zero, chamberEquiv_one, chamberEquiv_two,
      chamberEquiv_three] at hij ⊢
    linear_combination hij
  · intro h
    ext a b
    have hab := congrFun (congrFun h (chamberEquiv.symm a)) (chamberEquiv.symm b)
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_four,
      Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Matrix.transpose_apply,
      j4Mat_apply, Fin.isValue, chamberEquiv_zero, chamberEquiv_one, chamberEquiv_two,
      chamberEquiv_three, chamberEquiv.apply_symm_apply] at hab ⊢
    linear_combination hab

private lemma sympInvAut4_mem_unitary {k : GL (Fin 4) ℝ}
    (hk : k ∈ unitarySubgroup (GL (Fin 4) ℝ)) :
    sympInvAut4 k ∈ unitarySubgroup (GL (Fin 4) ℝ) := by
  have hkU := TauCeti.mem_unitarySubgroup_GL_iff_mem_unitaryGroup.mp hk
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] at hkU
  have heq : sympInvAut4 k = j4GL * k * j4GL⁻¹ := by
    apply Units.ext
    simp only [sympInvAut4, transposeInvGL4, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mul]
    congr 2
    have h2 : k.1ᵀ = (k⁻¹).1 :=
      calc k.1ᵀ = k.1ᵀ * (k.1 * (k⁻¹).1) := by rw [Units.mul_inv, Matrix.mul_one]
        _ = (k.1ᵀ * k.1) * (k⁻¹).1 := by rw [Matrix.mul_assoc]
        _ = (k⁻¹).1 := by rw [hkU, Matrix.one_mul]
    rw [← h2, Matrix.transpose_transpose]
  rw [heq]
  exact mul_mem (mul_mem j4GL_mem_unitary hk) (inv_mem j4GL_mem_unitary)

private lemma sympInvAut4_mem_posDiagonal {a : GL (Fin 4) ℝ}
    (ha : a ∈ TauCeti.posDiagonalSubgroup (Fin 4) ℝ) :
    sympInvAut4 a ∈ TauCeti.posDiagonalSubgroup (Fin 4) ℝ := by
  obtain ⟨d, hd, had⟩ := TauCeti.mem_posDiagonalSubgroup_iff.mp ha
  rw [TauCeti.mem_posDiagonalSubgroup_iff]
  have hd_ne : ∀ i, d i ≠ 0 := fun i ↦ (hd i).ne'
  have hainv : (a⁻¹).1 = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
    have hmul : a.1 * Matrix.diagonal (fun i ↦ (d i)⁻¹) = 1 := by
      rw [had, Matrix.diagonal_mul_diagonal]
      ext i j; by_cases hij : i = j
      · subst hij; simp [mul_inv_cancel₀ (hd_ne i)]
      · simp [hij]
    calc (a⁻¹).1 = (a⁻¹).1 * (a.1 * Matrix.diagonal (fun i ↦ (d i)⁻¹)) := by
          rw [hmul, Matrix.mul_one]
      _ = ((a⁻¹).1 * a.1) * Matrix.diagonal (fun i ↦ (d i)⁻¹) := by rw [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by rw [Units.inv_mul, Matrix.one_mul]
  refine ⟨![(d 3)⁻¹, (d 2)⁻¹, (d 1)⁻¹, (d 0)⁻¹], fun i ↦ ?_, ?_⟩
  · fin_cases i <;> exact inv_pos.mpr (hd _)
  · simp only [sympInvAut4, transposeInvGL4, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mul, hainv,
      Matrix.diagonal_transpose]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [j4GL, Matrix.J, Matrix.mul_apply, Fin.sum_univ_four]

private lemma sympInvAut4_mem_upperUnitriangular {u : GL (Fin 4) ℝ}
    (hu : u ∈ TauCeti.upperUnitriangularGroup (Fin 4) ℝ) :
    sympInvAut4 u ∈ TauCeti.upperUnitriangularGroup (Fin 4) ℝ := by
  have huinv : u⁻¹ ∈ TauCeti.upperUnitriangularGroup (Fin 4) ℝ := inv_mem hu
  have htri := (TauCeti.UpperUnitriangularGroup.mem_iff.mp huinv).isUpperTriangular
  have hdiag := (TauCeti.UpperUnitriangularGroup.mem_iff.mp huinv).apply_diag
  have h10 : (u.1)⁻¹ 1 0 = 0 := by
    simpa only [Matrix.coe_units_inv] using htri (by decide : (0 : Fin 4) < 1)
  have h20 : (u.1)⁻¹ 2 0 = 0 := by
    simpa only [Matrix.coe_units_inv] using htri (by decide : (0 : Fin 4) < 2)
  have h21 : (u.1)⁻¹ 2 1 = 0 := by
    simpa only [Matrix.coe_units_inv] using htri (by decide : (1 : Fin 4) < 2)
  have h30 : (u.1)⁻¹ 3 0 = 0 := by
    simpa only [Matrix.coe_units_inv] using htri (by decide : (0 : Fin 4) < 3)
  have h31 : (u.1)⁻¹ 3 1 = 0 := by
    simpa only [Matrix.coe_units_inv] using htri (by decide : (1 : Fin 4) < 3)
  have h32 : (u.1)⁻¹ 3 2 = 0 := by
    simpa only [Matrix.coe_units_inv] using htri (by decide : (2 : Fin 4) < 3)
  have hd0 : (u.1)⁻¹ 0 0 = 1 := by simpa only [Matrix.coe_units_inv] using hdiag 0
  have hd1 : (u.1)⁻¹ 1 1 = 1 := by simpa only [Matrix.coe_units_inv] using hdiag 1
  have hd2 : (u.1)⁻¹ 2 2 = 1 := by simpa only [Matrix.coe_units_inv] using hdiag 2
  have hd3 : (u.1)⁻¹ 3 3 = 1 := by simpa only [Matrix.coe_units_inv] using hdiag 3
  rw [TauCeti.UpperUnitriangularGroup.mem_iff, Matrix.isUpperUnitriangular_def]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · simp only [sympInvAut4, transposeInvGL4, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mul]
    rw [show j4GL.1 = j4Mat from rfl, show (j4GL⁻¹).1 = -j4Mat from rfl]
    fin_cases i <;> fin_cases j
    all_goals try exact absurd hij (by decide)
    all_goals
      simp [Matrix.mul_apply, Fin.sum_univ_four, Matrix.J]
      simp only [h10, h20, h21, h30, h31, h32]
  · simp only [sympInvAut4, transposeInvGL4, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mul]
    rw [show j4GL.1 = j4Mat from rfl, show (j4GL⁻¹).1 = -j4Mat from rfl]
    fin_cases i <;>
      (simp [Matrix.mul_apply, Fin.sum_univ_four, Matrix.J];
       simp only [hd0, hd1, hd2, hd3])

/-- Pullback of a `sympInvAut4`-fixed element of $GL(4,\mathbb{R})$ to $Sp(4,\mathbb{R})$. -/
def toSymp (g4 : GL (Fin 4) ℝ) (hg : sympInvAut4 g4 = g4) :
    Matrix.symplecticGroup (Fin 2) ℝ :=
  TauCeti.GLSymplectic.mulEquivSymplecticGroup (Fin 2) ℝ
    ⟨chamberGL.symm g4, (chamberGL_mem_symplectic_iff _).mpr (by simpa using hg)⟩

/-- Embedding of $Sp(4,\mathbb{R})$ into $GL(4,\mathbb{R})$ in chamber coordinates. -/
def fromSymp (g : Matrix.symplecticGroup (Fin 2) ℝ) : GL (Fin 4) ℝ :=
  chamberGL (((TauCeti.GLSymplectic.mulEquivSymplecticGroup (Fin 2) ℝ).symm g :
    TauCeti.GLSymplectic (Fin 2) ℝ) : GL (Fin 2 ⊕ Fin 2) ℝ)

private lemma sympInvAut4_fromSymp (g : Matrix.symplecticGroup (Fin 2) ℝ) :
    sympInvAut4 (fromSymp g) = fromSymp g :=
  (chamberGL_mem_symplectic_iff _).mp
    ((TauCeti.GLSymplectic.mulEquivSymplecticGroup (Fin 2) ℝ).symm g).2

private lemma fromSymp_mul (g h : Matrix.symplecticGroup (Fin 2) ℝ) :
    fromSymp (g * h) = fromSymp g * fromSymp h := by
  simp [fromSymp, map_mul]

private lemma fromSymp_injective : Function.Injective fromSymp := by
  intro g h heq
  have h1 := chamberGL.injective heq
  exact (TauCeti.GLSymplectic.mulEquivSymplecticGroup (Fin 2) ℝ).symm.injective (Subtype.ext h1)

private lemma fromSymp_toSymp (g4 : GL (Fin 4) ℝ) (hg : sympInvAut4 g4 = g4) :
    fromSymp (toSymp g4 hg) = g4 := by
  simp [toSymp, fromSymp]

/-- Orthogonal `sympInvAut4`-fixed elements pull back to $K \le Sp(4,\mathbb{R})$. -/
theorem toSymp_mem_K_of_unitary {k4 : GL (Fin 4) ℝ}
    (hkU : k4 ∈ unitarySubgroup (GL (Fin 4) ℝ)) (hkS : sympInvAut4 k4 = k4) :
    toSymp k4 hkS ∈ sp4MaximalCompactK := by
  change toSymp k4 hkS ∈ Set.range embedK
  rw [range_embedK, Set.mem_ofPred_eq, sp4CartanInv_eq_self_iff]
  have hkO := TauCeti.mem_unitarySubgroup_GL_iff_mem_unitaryGroup.mp hkU
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] at hkO
  rw [Matrix.mem_orthogonalGroup_iff]
  have hval : (toSymp k4 hkS).1 = Matrix.reindex chamberEquiv chamberEquiv k4.1 :=
    TauCeti.GLSymplectic.coe_mulEquivSymplecticGroup (Fin 2) ℝ _
  rw [hval]
  ext a b
  have hab := congrFun (congrFun hkO (chamberEquiv.symm a)) (chamberEquiv.symm b)
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_four,
    Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.transpose_apply, Matrix.one_apply,
    Fin.isValue, chamberEquiv.symm.injective.eq_iff, chamberEquiv_symm_inl_zero,
    chamberEquiv_symm_inl_one, chamberEquiv_symm_inr_zero, chamberEquiv_symm_inr_one] at hab ⊢
  linear_combination hab

private lemma fromSymp_mem_unitary_of_K {k : Matrix.symplecticGroup (Fin 2) ℝ}
    (hk : k ∈ sp4MaximalCompactK) :
    fromSymp k ∈ unitarySubgroup (GL (Fin 4) ℝ) := by
  change k ∈ Set.range embedK at hk
  rw [range_embedK, Set.mem_ofPred_eq, sp4CartanInv_eq_self_iff,
    Matrix.mem_orthogonalGroup_iff] at hk
  rw [TauCeti.mem_unitarySubgroup_GL_iff_mem_unitaryGroup, Matrix.mem_unitaryGroup_iff,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hval : (fromSymp k).1 = Matrix.reindex chamberEquiv.symm chamberEquiv.symm k.1 := by
    simp [fromSymp, chamberGL]
  rw [hval]
  ext i j
  have hij := congrFun (congrFun hk (chamberEquiv i)) (chamberEquiv j)
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_four,
    Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Matrix.transpose_apply,
    Matrix.one_apply, Fin.isValue, chamberEquiv.injective.eq_iff, chamberEquiv_zero,
    chamberEquiv_one, chamberEquiv_two, chamberEquiv_three] at hij ⊢
  linear_combination hij

/-- Positive diagonal `sympInvAut4`-fixed elements pull back to $A_0 \le Sp(4,\mathbb{R})$. -/
theorem toSymp_mem_A0_of_posDiagonal {a4 : GL (Fin 4) ℝ}
    (haD : a4 ∈ TauCeti.posDiagonalSubgroup (Fin 4) ℝ) (haS : sympInvAut4 a4 = a4) :
    toSymp a4 haS ∈ sp4SplitTorusA0 := by
  obtain ⟨d, hd, had⟩ := TauCeti.mem_posDiagonalSubgroup_iff.mp haD
  have hsym := (sympInvAut4_eq_self_iff a4).mp haS
  rw [had] at hsym
  have hd03 : d 0 * d 3 = 1 := by
    have h := congrFun (congrFun hsym 0) 3
    simpa [Matrix.J, Matrix.mul_apply, Fin.sum_univ_four] using h
  have hd12 : d 1 * d 2 = 1 := by
    have h := congrFun (congrFun hsym 1) 2
    simpa [Matrix.J, Matrix.mul_apply, Fin.sum_univ_four] using h
  have hd3 : d 3 = (d 0)⁻¹ := eq_inv_of_mul_eq_one_right hd03
  have hd2 : d 2 = (d 1)⁻¹ := eq_inv_of_mul_eq_one_right hd12
  refine ⟨d 0, d 1, hd 0, hd 1, Subtype.ext ?_⟩
  have hval : (toSymp a4 haS).1 = Matrix.reindex chamberEquiv chamberEquiv a4.1 :=
    TauCeti.GLSymplectic.coe_mulEquivSymplecticGroup (Fin 2) ℝ _
  rw [hval, had]
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [sp4A0Elem, hd2, hd3]

private lemma fromSymp_mem_posDiagonal_of_A0 {a : Matrix.symplecticGroup (Fin 2) ℝ}
    (ha : a ∈ sp4SplitTorusA0) :
    fromSymp a ∈ TauCeti.posDiagonalSubgroup (Fin 4) ℝ := by
  obtain ⟨a₁, a₂, ha₁, ha₂, rfl⟩ := ha
  rw [TauCeti.mem_posDiagonalSubgroup_iff]
  refine ⟨![a₁, a₂, a₂⁻¹, a₁⁻¹], fun i ↦ ?_, ?_⟩
  · fin_cases i <;> dsimp <;> positivity
  · have hval : (fromSymp (sp4A0Elem ha₁ ha₂)).1 =
        Matrix.reindex chamberEquiv.symm chamberEquiv.symm (sp4A0Elem ha₁ ha₂).1 := by
      simp [fromSymp, chamberGL]
    rw [hval]
    ext i j; fin_cases i <;> fin_cases j <;> simp [sp4A0Elem]

/-- Upper unitriangular `sympInvAut4`-fixed elements pull back to $N_0 \le Sp(4,\mathbb{R})$. -/
theorem toSymp_mem_N0_of_upperUnitriangular {u4 : GL (Fin 4) ℝ}
    (huU : u4 ∈ TauCeti.upperUnitriangularGroup (Fin 4) ℝ) (huS : sympInvAut4 u4 = u4) :
    toSymp u4 huS ∈ sp4UnipotentN0 := by
  have htri := (TauCeti.UpperUnitriangularGroup.mem_iff.mp huU).isUpperTriangular
  have hdiag := (TauCeti.UpperUnitriangularGroup.mem_iff.mp huU).apply_diag
  have hsym := (sympInvAut4_eq_self_iff u4).mp huS
  have hd0 : u4.1 0 0 = 1 := hdiag 0
  have hd1 : u4.1 1 1 = 1 := hdiag 1
  have hd2 : u4.1 2 2 = 1 := hdiag 2
  have hd3 : u4.1 3 3 = 1 := hdiag 3
  have hz10 : u4.1 1 0 = 0 := htri (by decide : 0 < 1)
  have hz20 : u4.1 2 0 = 0 := htri (by decide : 0 < 2)
  have hz21 : u4.1 2 1 = 0 := htri (by decide : 1 < 2)
  have hz30 : u4.1 3 0 = 0 := htri (by decide : 0 < 3)
  have hz31 : u4.1 3 1 = 0 := htri (by decide : 1 < 3)
  have hz32 : u4.1 3 2 = 0 := htri (by decide : 2 < 3)
  have hs02 : u4.1 2 3 = -u4.1 0 1 := by
    have h := congrFun (congrFun hsym 0) 2
    simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply, j4Mat_apply,
      Fin.isValue, chamberEquiv_zero, chamberEquiv_one, chamberEquiv_two, chamberEquiv_three,
      Matrix.J, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.one_apply, Matrix.neg_apply,
      zero_ne_one, one_ne_zero, ↓reduceIte, hd0, hd2, hz20, hz21] at h
    linarith
  have hs01 : u4.1 0 2 - u4.1 0 1 * u4.1 1 2 - u4.1 1 3 = 0 := by
    have h := congrFun (congrFun hsym 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply, j4Mat_apply,
      Fin.isValue, chamberEquiv_zero, chamberEquiv_one, chamberEquiv_two, chamberEquiv_three,
      Matrix.J, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.one_apply, Matrix.neg_apply,
      zero_ne_one, one_ne_zero, ↓reduceIte, hd0, hd1, hz10] at h
    linarith
  let x₁ := u4.1 0 1
  let x₂ := u4.1 1 2
  let x₃ := u4.1 1 3
  let x₄ := u4.1 0 3 - x₁ * x₃
  refine ⟨x₁, x₂, x₃, x₄, Subtype.ext ?_⟩
  have hval : (toSymp u4 huS).1 = Matrix.reindex chamberEquiv chamberEquiv u4.1 :=
    TauCeti.GLSymplectic.coe_mulEquivSymplecticGroup (Fin 2) ℝ _
  rw [hval]
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    dsimp only [sp4N0Elem, x₁, x₂, x₃, x₄] <;>
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      chamberEquiv_symm_inl_zero, chamberEquiv_symm_inl_one,
      chamberEquiv_symm_inr_zero, chamberEquiv_symm_inr_one,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.zero_apply] <;>
    linarith [hd0, hd1, hd2, hd3, hz10, hz20, hz21, hz30, hz31, hz32, hs02, hs01]

private lemma fromSymp_mem_upperUnitriangular_of_N0 {u : Matrix.symplecticGroup (Fin 2) ℝ}
    (hu : u ∈ sp4UnipotentN0) :
    fromSymp u ∈ TauCeti.upperUnitriangularGroup (Fin 4) ℝ := by
  obtain ⟨x₁, x₂, x₃, x₄, rfl⟩ := hu
  have hval : (fromSymp (sp4N0Elem x₁ x₂ x₃ x₄)).1 =
      Matrix.reindex chamberEquiv.symm chamberEquiv.symm (sp4N0Elem x₁ x₂ x₃ x₄).1 := by
    simp [fromSymp, chamberGL]
  rw [TauCeti.UpperUnitriangularGroup.mem_iff, hval, Matrix.isUpperUnitriangular_def]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j
    all_goals try exact absurd hij (by decide)
    all_goals dsimp only [sp4N0Elem]; simp
  · fin_cases i <;> dsimp only [sp4N0Elem] <;> simp

private lemma map_real_id_eq (a : GL (Fin 4) ℝ) :
    Matrix.GeneralLinearGroup.map (algebraMap ℝ ℝ) a = a := by
  ext i j; simp

/-- All three `GL(4,\mathbb{R})` Iwasawa factors of `fromSymp g` are fixed by `sympInvAut4`. -/
theorem iwasawa4_symplectic_factors (g : Matrix.symplecticGroup (Fin 2) ℝ) :
    let t := (TauCeti.iwasawaHomeomorph ℝ 4).symm (fromSymp g)
    sympInvAut4 (t.1 : GL (Fin 4) ℝ) = t.1 ∧
    sympInvAut4 (t.2.1 : GL (Fin 4) ℝ) = t.2.1 ∧
    sympInvAut4 (t.2.2 : GL (Fin 4) ℝ) = t.2.2 := by
  intro t
  have hprod : (t.1 : GL (Fin 4) ℝ) * (t.2.1 : GL (Fin 4) ℝ) * (t.2.2 : GL (Fin 4) ℝ) =
      fromSymp g := by
    have hr := (TauCeti.iwasawaHomeomorph ℝ 4).apply_symm_apply (fromSymp g)
    rw [TauCeti.iwasawaHomeomorph_apply, map_real_id_eq] at hr
    exact hr
  let t' : unitarySubgroup (GL (Fin 4) ℝ) × TauCeti.posDiagonalSubgroup (Fin 4) ℝ ×
      TauCeti.upperUnitriangularGroup (Fin 4) ℝ :=
    (⟨sympInvAut4 t.1, sympInvAut4_mem_unitary t.1.2⟩,
     ⟨sympInvAut4 t.2.1, sympInvAut4_mem_posDiagonal t.2.1.2⟩,
     ⟨sympInvAut4 t.2.2, sympInvAut4_mem_upperUnitriangular t.2.2.2⟩)
  have heq : TauCeti.iwasawaHomeomorph ℝ 4 t' = TauCeti.iwasawaHomeomorph ℝ 4 t := by
    simp only [TauCeti.iwasawaHomeomorph_apply, map_real_id_eq, t']
    rw [← map_mul, ← map_mul, hprod, sympInvAut4_fromSymp]
  have hinj := (TauCeti.iwasawaHomeomorph ℝ 4).injective heq
  exact ⟨congrArg (fun x ↦ (x.1 : GL (Fin 4) ℝ)) hinj,
         congrArg (fun x ↦ (x.2.1 : GL (Fin 4) ℝ)) hinj,
         congrArg (fun x ↦ (x.2.2 : GL (Fin 4) ℝ)) hinj⟩

/-- **Global topological Iwasawa decomposition of $Sp(4,\mathbb{R})$**:
multiplication $(k, a, n) \mapsto k a n$ is a homeomorphism
$K \times A_0 \times N_0 \simeq_t Sp(4,\mathbb{R})$. -/
def sp4IwasawaHomeomorph :
    sp4MaximalCompactK × sp4SplitTorusA0 × sp4UnipotentN0 ≃ₜ
      Matrix.symplecticGroup (Fin 2) ℝ where
  toFun x := (x.1 : Matrix.symplecticGroup (Fin 2) ℝ) * x.2.1 * x.2.2
  invFun g :=
    (⟨toSymp ((TauCeti.iwasawaHomeomorph ℝ 4).symm (fromSymp g)).1
        (iwasawa4_symplectic_factors g).1,
      toSymp_mem_K_of_unitary
        ((TauCeti.iwasawaHomeomorph ℝ 4).symm (fromSymp g)).1.2
        (iwasawa4_symplectic_factors g).1⟩,
     ⟨toSymp ((TauCeti.iwasawaHomeomorph ℝ 4).symm (fromSymp g)).2.1
        (iwasawa4_symplectic_factors g).2.1,
      toSymp_mem_A0_of_posDiagonal
        ((TauCeti.iwasawaHomeomorph ℝ 4).symm (fromSymp g)).2.1.2
        (iwasawa4_symplectic_factors g).2.1⟩,
     ⟨toSymp ((TauCeti.iwasawaHomeomorph ℝ 4).symm (fromSymp g)).2.2
        (iwasawa4_symplectic_factors g).2.2,
      toSymp_mem_N0_of_upperUnitriangular
        ((TauCeti.iwasawaHomeomorph ℝ 4).symm (fromSymp g)).2.2.2
        (iwasawa4_symplectic_factors g).2.2⟩)
  left_inv := by
    rintro ⟨⟨k, hk⟩, ⟨a, ha⟩, ⟨u, hu⟩⟩
    let x4 : unitarySubgroup (GL (Fin 4) ℝ) × TauCeti.posDiagonalSubgroup (Fin 4) ℝ ×
        TauCeti.upperUnitriangularGroup (Fin 4) ℝ :=
      (⟨fromSymp k, fromSymp_mem_unitary_of_K hk⟩,
       ⟨fromSymp a, fromSymp_mem_posDiagonal_of_A0 ha⟩,
       ⟨fromSymp u, fromSymp_mem_upperUnitriangular_of_N0 hu⟩)
    have hx4 : (TauCeti.iwasawaHomeomorph ℝ 4).symm (fromSymp (k * a * u)) = x4 := by
      apply (TauCeti.iwasawaHomeomorph ℝ 4).injective
      rw [(TauCeti.iwasawaHomeomorph ℝ 4).apply_symm_apply]
      simp [TauCeti.iwasawaHomeomorph_apply, x4, fromSymp_mul]
    ext1
    · apply Subtype.ext; apply fromSymp_injective
      rw [fromSymp_toSymp]; exact congrArg (fun z ↦ (z.1 : GL (Fin 4) ℝ)) hx4
    · ext1
      · apply Subtype.ext; apply fromSymp_injective
        rw [fromSymp_toSymp]; exact congrArg (fun z ↦ (z.2.1 : GL (Fin 4) ℝ)) hx4
      · apply Subtype.ext; apply fromSymp_injective
        rw [fromSymp_toSymp]; exact congrArg (fun z ↦ (z.2.2 : GL (Fin 4) ℝ)) hx4
  right_inv g := by
    apply fromSymp_injective
    rw [fromSymp_mul, fromSymp_mul, fromSymp_toSymp, fromSymp_toSymp, fromSymp_toSymp]
    have hr := (TauCeti.iwasawaHomeomorph ℝ 4).apply_symm_apply (fromSymp g)
    rw [TauCeti.iwasawaHomeomorph_apply, map_real_id_eq] at hr
    exact hr
  continuous_toFun := by fun_prop
  continuous_invFun := by
    have hc_from : Continuous (fun g : Matrix.symplecticGroup (Fin 2) ℝ ↦ fromSymp g) := by
      refine Units.continuous_iff.mpr ⟨?_, ?_⟩
      · have hc1 : Continuous (fun g : Matrix.symplecticGroup (Fin 2) ℝ ↦
            Matrix.reindex chamberEquiv.symm chamberEquiv.symm g.1) := by
          refine continuous_matrix fun i j ↦ ?_
          simp only [Matrix.reindex_apply, Equiv.symm_symm]
          exact (continuous_apply (chamberEquiv j)).comp
            ((continuous_apply (chamberEquiv i)).comp continuous_subtype_val)
        refine hc1.congr fun g ↦ ?_
        change _ = (fromSymp g).1
        ext i j
        simp [fromSymp, chamberGL]
      · have hinv_map : ∀ g : Matrix.symplecticGroup (Fin 2) ℝ,
            (fromSymp g)⁻¹ = fromSymp g⁻¹ := fun g ↦ by
          apply mul_left_cancel (a := fromSymp g)
          rw [mul_inv_cancel, ← fromSymp_mul, mul_inv_cancel]
          simp [fromSymp, map_one]
        have hcont_inv : Continuous (fun g : Matrix.symplecticGroup (Fin 2) ℝ ↦
            Matrix.reindex chamberEquiv.symm chamberEquiv.symm
              ((-Matrix.J (Fin 2) ℝ) * g.1ᵀ * Matrix.J (Fin 2) ℝ)) := by
          refine continuous_matrix fun i j ↦ ?_
          simp only [Matrix.reindex_apply, Equiv.symm_symm]
          fun_prop
        refine hcont_inv.congr fun g ↦ ?_
        change _ = ((fromSymp g)⁻¹).1
        rw [hinv_map g]
        have hcoe : (fromSymp g⁻¹).1 =
            Matrix.reindex chamberEquiv.symm chamberEquiv.symm (g.1)⁻¹ := by
          simp [fromSymp, chamberGL]
        rw [hcoe, SymplecticGroup.inv_eq_symplectic_inv g.1 g.2]
    have hc_iw := (TauCeti.iwasawaHomeomorph ℝ 4).continuous_invFun.comp hc_from
    have hc_val : Continuous (Units.val : GL (Fin 4) ℝ → Matrix (Fin 4) (Fin 4) ℝ) :=
      @Units.continuous_val (Matrix (Fin 4) (Fin 4) ℝ) _ _
    have hc_mat : ∀ {X : Type} [TopologicalSpace X] (f : X → GL (Fin 4) ℝ),
        Continuous f → Continuous (fun x ↦ Matrix.reindex chamberEquiv chamberEquiv (f x).1) :=
      fun f hf ↦ continuous_matrix fun a b ↦ by
        simp only [Matrix.reindex_apply]
        exact (continuous_apply (chamberEquiv.symm b)).comp
          ((continuous_apply (chamberEquiv.symm a)).comp (hc_val.comp hf))
    have hcK : Continuous (fun g : Matrix.symplecticGroup (Fin 2) ℝ ↦
        (⟨toSymp ((TauCeti.iwasawaHomeomorph ℝ 4).symm (fromSymp g)).1
            (iwasawa4_symplectic_factors g).1,
          toSymp_mem_K_of_unitary
            ((TauCeti.iwasawaHomeomorph ℝ 4).symm (fromSymp g)).1.2
            (iwasawa4_symplectic_factors g).1⟩ : sp4MaximalCompactK)) := by
      refine Continuous.subtype_mk (continuous_induced_rng.mpr ?_) _
      exact (hc_mat _ (continuous_subtype_val.comp (continuous_fst.comp hc_iw))).congr fun g ↦ by
        symm
        exact TauCeti.GLSymplectic.coe_mulEquivSymplecticGroup (Fin 2) ℝ _
    have hcA : Continuous (fun g : Matrix.symplecticGroup (Fin 2) ℝ ↦
        (⟨toSymp ((TauCeti.iwasawaHomeomorph ℝ 4).symm (fromSymp g)).2.1
            (iwasawa4_symplectic_factors g).2.1,
          toSymp_mem_A0_of_posDiagonal
            ((TauCeti.iwasawaHomeomorph ℝ 4).symm (fromSymp g)).2.1.2
            (iwasawa4_symplectic_factors g).2.1⟩ : sp4SplitTorusA0)) := by
      refine Continuous.subtype_mk (continuous_induced_rng.mpr ?_) _
      exact (hc_mat _ (continuous_subtype_val.comp
        (continuous_fst.comp (continuous_snd.comp hc_iw)))).congr fun g ↦ by
        symm
        exact TauCeti.GLSymplectic.coe_mulEquivSymplecticGroup (Fin 2) ℝ _
    have hcN : Continuous (fun g : Matrix.symplecticGroup (Fin 2) ℝ ↦
        (⟨toSymp ((TauCeti.iwasawaHomeomorph ℝ 4).symm (fromSymp g)).2.2
            (iwasawa4_symplectic_factors g).2.2,
          toSymp_mem_N0_of_upperUnitriangular
            ((TauCeti.iwasawaHomeomorph ℝ 4).symm (fromSymp g)).2.2.2
            (iwasawa4_symplectic_factors g).2.2⟩ : sp4UnipotentN0)) := by
      refine Continuous.subtype_mk (continuous_induced_rng.mpr ?_) _
      exact (hc_mat _ (continuous_subtype_val.comp
        (continuous_snd.comp (continuous_snd.comp hc_iw)))).congr fun g ↦ by
        symm
        exact TauCeti.GLSymplectic.coe_mulEquivSymplecticGroup (Fin 2) ℝ _
    exact hcK.prodMk (hcA.prodMk hcN)

/-- The Iwasawa homeomorphism for $Sp(4,\mathbb{R})$ multiplies its $(K, A_0, N_0)$ factors. -/
@[simp] theorem sp4IwasawaHomeomorph_apply
    (x : sp4MaximalCompactK × sp4SplitTorusA0 × sp4UnipotentN0) :
    sp4IwasawaHomeomorph x = (x.1 : Matrix.symplecticGroup (Fin 2) ℝ) * x.2.1 * x.2.2 :=
  (rfl)

/-- **Unique global Iwasawa factorization for $Sp(4,\mathbb{R})$**: every $g \in Sp(4,\mathbb{R})$
factors uniquely as $g = k a n$ with $(k, a, n) \in K \times A_0 \times N_0$. -/
theorem sp4_existsUnique_iwasawa (g : Matrix.symplecticGroup (Fin 2) ℝ) :
    ∃! x : sp4MaximalCompactK × sp4SplitTorusA0 × sp4UnipotentN0,
      (x.1 : Matrix.symplecticGroup (Fin 2) ℝ) * x.2.1 * x.2.2 = g := by
  simpa only [sp4IwasawaHomeomorph_apply] using sp4IwasawaHomeomorph.bijective.existsUnique g

end GlobalIwasawa

end Papers.arxiv_1909_01510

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

public import Papers.arxiv_1909_01510.InfinitesimalSp4

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Right Infinitesimal Action on Minimal Principal Series of $Sp(4,\mathbb{R})$

This module computes the right infinitesimal action `drSp4` on every principal-series Wigner
basis vector `principalWignerBasis δ lam j n m₁ m₂` from Section 5.2 (`Sp4.tex` lines 916–938)
of Zhuohui Zhang, *Intertwining Operator for $Sp(4,\mathbb{R})$ and Orthogonal Polynomials*
(`arXiv:1909.01510v1`):

1. **One-parameter subgroups**: `sp4U_eq_embedKMat_u2Gen`, `sp4Exp_sp4U`, `sp4Exp_sp4H1`,
   `sp4Exp_sp4H2`, `sp4Exp_sp4X_a1`, `sp4Exp_sp4X_a2`, `sp4Exp_sp4X_a1a2`, `sp4Exp_sp4X_2a1a2`.
2. **Cartan, nilpotent, and compact right actions**: `drSp4_sp4H1`, `drSp4_sp4H2`
   (, `Sp4.tex` line 922), `drSp4_sp4X_a1`, `drSp4_sp4X_a2`,
   `drSp4_sp4X_a1a2`, `drSp4_sp4X_2a1a2`, and `drSp4_sp4U_embedK`,
   `drSp4_sp4U_ladder_sub_embedK`, `drSp4_sp4U_ladder_add_embedK`.
3. **Noncompact right actions**: `drSp4_sp4NoncompactU_2b1b2`,
   `drSp4_sp4NoncompactU_b2`, repaired `drSp4_sp4NoncompactU_b1b2`, and
   `errata_sec52_rightAction3_counterexample`.
-/

public noncomputable section

namespace Papers.arxiv_1909_01510

open Complex Finset Matrix LieAlgebra NormedSpace
open scoped Matrix.Norms.Operator Nat

/-! ### 1. One-Parameter Subgroups in $Sp(4,\mathbb{R})$ -/

private lemma coe_sp4A0Elem_eq {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    (sp4A0Elem ha₁ ha₂ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) =
      Matrix.diagonal (Sum.elim ![a₁, a₂] ![a₁⁻¹, a₂⁻¹]) := rfl

private lemma coe_sp4N0Elem_eq (x₁ x₂ x₃ x₄ : ℝ) :
    (sp4N0Elem x₁ x₂ x₃ x₄ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) =
      Matrix.fromBlocks (Matrix.of ![![1, x₁], ![0, 1]])
        (Matrix.of ![![1, x₁], ![0, 1]] * Matrix.of ![![x₄, x₃], ![x₃, x₂]])
        0 (Matrix.of ![![1, 0], ![-x₁, 1]]) := rfl

/-- Agreement `(sp4U k : M₄(ℝ)) = embedKMat (u2Gen k)` bridging the Lie generators $U_k$ in
`Structure.lean` and the $\mathfrak{u}(2)$ generators $\gamma_k$ in `WignerD.lean`. -/
theorem sp4U_eq_embedKMat_u2Gen (k : Fin 4) :
    (sp4U k : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) = embedKMat (u2Gen k) := by
  have hrel := sp4U_basis_relations
  have hk_add : (sp4U 0 + sp4U 3 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) =
      (sp4X_2a1a2 - sp4Xm_2a1a2 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) :=
    congrArg Subtype.val hrel.1
  have hk_sub : (sp4U 0 - sp4U 3 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) =
      (sp4X_a2 - sp4Xm_a2 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) :=
    congrArg Subtype.val hrel.2.2.2
  have hk1 : ((2 : ℝ) • sp4U 1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) =
      (sp4X_a1a2 - sp4Xm_a1a2 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) :=
    congrArg Subtype.val hrel.2.1
  have hk2 : ((2 : ℝ) • sp4U 2 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) =
      (sp4X_a1 - sp4Xm_a1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) :=
    congrArg Subtype.val hrel.2.2.1
  fin_cases k
  · have hu : u2Gen 0 = ((0 : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal) +
        I • ((Matrix.of ![![(2 : ℝ)⁻¹, 0], ![0, (2 : ℝ)⁻¹]] :
          Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
    change (sp4U 0 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) = embedKMat (u2Gen 0)
    rw [hu, embedKMat_fromBlocks]
    ext i j
    have h1 := congrFun (congrFun hk_add i) j
    have h2 := congrFun (congrFun hk_sub i) j
    rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
      simp at h1 h2 ⊢ <;> linarith
  · have hu : u2Gen 1 = ((0 : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal) +
        I • ((Matrix.of ![![0, (2 : ℝ)⁻¹], ![(2 : ℝ)⁻¹, 0]] :
          Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
    change (sp4U 1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) = embedKMat (u2Gen 1)
    rw [hu, embedKMat_fromBlocks]
    ext i j
    have h1 := congrFun (congrFun hk1 i) j
    rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
      simp at h1 ⊢ <;> linarith
  · have hu : u2Gen 2 = ((Matrix.of ![![0, (2 : ℝ)⁻¹], ![-(2 : ℝ)⁻¹, 0]] :
          Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal) +
        I • ((0 : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring_nf <;> simp [I_sq] <;> norm_num
    change (sp4U 2 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) = embedKMat (u2Gen 2)
    rw [hu, embedKMat_fromBlocks]
    ext i j
    have h1 := congrFun (congrFun hk2 i) j
    rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
      simp at h1 ⊢ <;> linarith
  · have hu : u2Gen 3 = ((0 : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal) +
        I • ((Matrix.of ![![(2 : ℝ)⁻¹, 0], ![0, -(2 : ℝ)⁻¹]] :
          Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
    change (sp4U 3 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) = embedKMat (u2Gen 3)
    rw [hu, embedKMat_fromBlocks]
    ext i j
    have h1 := congrFun (congrFun hk_add i) j
    have h2 := congrFun (congrFun hk_sub i) j
    rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
      simp at h1 h2 ⊢ <;> linarith

private lemma sq_sp4U_eq_neg_quart (k : Fin 4) :
    (sp4U k).1 * (sp4U k).1 = (-((4 : ℝ)⁻¹)) • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) := by
  have hu2 : u2Gen k * u2Gen k = (-((4 : ℂ)⁻¹)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [u2Gen_def, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
      simp [I_sq] <;> norm_num
  rw [sp4U_eq_embedKMat_u2Gen, ← map_mul embedKMat, hu2]
  have heq : (-((4 : ℂ)⁻¹)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      (-((4 : ℝ)⁻¹)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j; simp [Complex.real_smul]
  rw [heq, map_smul, map_one]

/-- One-parameter subgroup agreement $\exp(t U_k) = \iota_K(\exp(t \gamma_k))$ in
$Sp(4,\mathbb{R})$. -/
@[simp] theorem sp4Exp_sp4U (k : Fin 4) (t : ℝ) :
    sp4Exp (sp4U k) t = embedK (u2OneParam k t) := by
  apply Subtype.ext
  rw [coe_sp4Exp, coe_embedK]
  let A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := (sp4U k).1
  have hsq : A * A = (-((4 : ℝ)⁻¹)) • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) :=
    sq_sp4U_eq_neg_quart k
  let f : ℝ → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := fun s ↦
    Real.cos (s / 2) • 1 + (2 * Real.sin (s / 2)) • A
  have hexp_A : ∀ s : ℝ, NormedSpace.exp (s • A) = f s := fun s ↦ by
    let G : ℝ → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := fun r ↦
      NormedSpace.exp ((-r) • A) * f r
    have hf_d : ∀ r : ℝ, HasDerivAt f (f r * A) r := fun r ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦
            Real.cos (x / 2) • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ))
          ((-(Real.sin (r / 2) * (1 / 2))) •
            (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)) r := by
        have hcos := (Real.hasDerivAt_cos (r / 2)).comp r ((hasDerivAt_id r).div_const 2)
        exact hcos.smul_const (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) |>.congr_deriv
          (by simp)
      have h2 : HasDerivAt (fun x : ℝ ↦ (2 * Real.sin (x / 2)) • A)
          ((Real.cos (r / 2)) • A) r := by
        have hsin :=
          ((Real.hasDerivAt_sin (r / 2)).comp r ((hasDerivAt_id r).div_const 2)).const_mul 2
        exact hsin.smul_const A |>.congr_deriv (by simp [mul_comm])
      refine (h1.add h2).congr_deriv ?_
      dsimp only [f]
      rw [Matrix.add_mul, smul_mul_assoc, Matrix.one_mul, smul_mul_assoc, hsq,
        smul_smul, add_comm]
      congr 2; ring
    have hcomm : ∀ r : ℝ, A * f r = f r * A := fun r ↦ by
      dsimp only [f]; simp [Matrix.mul_add, Matrix.add_mul]
    have hG_d : ∀ r : ℝ, HasDerivAt G 0 r := fun r ↦ by
      have hexp' : HasDerivAt (fun x : ℝ ↦ NormedSpace.exp ((-x) • A))
          ((-1 : ℝ) • (NormedSpace.exp ((-r) • A) * A)) r :=
        (hasDerivAt_exp_smul_const A (-r)).scomp r (hasDerivAt_neg r)
      have hz : (-1 : ℝ) • (NormedSpace.exp ((-r) • A) * A) * f r +
          NormedSpace.exp ((-r) • A) * (f r * A) = 0 := by
        rw [neg_one_smul, Matrix.neg_mul, Matrix.mul_assoc, hcomm r, neg_add_cancel]
      exact (hexp'.mul (hf_d r)).congr_deriv hz
    have hconst := is_const_of_deriv_eq_zero (fun r ↦ (hG_d r).differentiableAt)
      (fun r ↦ (hG_d r).deriv) s 0
    have hG0 : G 0 = 1 := by simp [G, f]
    rw [hG0] at hconst
    have hmul := congrArg (NormedSpace.exp (s • A) * ·) hconst
    dsimp only [G] at hmul
    have hcan : NormedSpace.exp (s • A) * NormedSpace.exp ((-s) • A) = 1 := by
      rw [← Matrix.exp_add_of_commute _ _ ((Commute.refl A).smul_left s |>.smul_right (-s)),
        ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
    simpa only [← Matrix.mul_assoc, hcan, Matrix.one_mul, Matrix.mul_one] using hmul.symm
  have hcos_sin : embedKMat (u2OneParam k t).1 = f t := by
    let c₀ : ℝ := Real.cos (t / 2)
    let s₀ : ℝ := Real.sin (t / 2)
    have hreim : cexp (I * (t : ℂ) / 2) = (c₀ : ℂ) + I * (s₀ : ℂ) := by
      rw [show I * (t : ℂ) / 2 = ((t / 2 : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin]; simp [c₀, s₀]; ring
    have hreim' : cexp (-(I * (t : ℂ) / 2)) = (c₀ : ℂ) - I * (s₀ : ℂ) := by
      rw [show -(I * (t : ℂ) / 2) = ((-(t / 2) : ℝ) : ℂ) * I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      simp [c₀, s₀]; ring
    have heq_u2 : (u2OneParam k t : Matrix (Fin 2) (Fin 2) ℂ) =
        c₀ • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (2 * s₀) • u2Gen k := by
      fin_cases k
      · change (u2OneParam 0 t : Matrix (Fin 2) (Fin 2) ℂ) =
          c₀ • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (2 * s₀) • u2Gen 0
        rw [u2OneParam_zero_coe]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [hreim, c₀, s₀] <;> ring
      · change (u2OneParam 1 t : Matrix (Fin 2) (Fin 2) ℂ) =
          c₀ • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (2 * s₀) • u2Gen 1
        rw [u2OneParam_one_coe]
        ext i j; fin_cases i <;> fin_cases j <;> simp [c₀, s₀] <;> ring
      · change (u2OneParam 2 t : Matrix (Fin 2) (Fin 2) ℂ) =
          c₀ • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (2 * s₀) • u2Gen 2
        rw [u2OneParam_two_coe]
        ext i j; fin_cases i <;> fin_cases j <;> simp [c₀, s₀] <;> ring_nf <;> simp [I_sq]
      · change (u2OneParam 3 t : Matrix (Fin 2) (Fin 2) ℂ) =
          c₀ • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (2 * s₀) • u2Gen 3
        rw [u2OneParam_three_coe]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [hreim, hreim', c₀, s₀] <;> ring
    rw [heq_u2, map_add, map_smul, map_smul, map_one, ← sp4U_eq_embedKMat_u2Gen]
  rw [hexp_A t, hcos_sin]

/-- Exponential of $t H_1$ in $Sp(4,\mathbb{R})$. -/
@[simp] theorem sp4Exp_sp4H1 (t : ℝ) :
    sp4Exp sp4H1 t = sp4A0Elem (Real.exp_pos t) (Real.exp_pos (0 : ℝ)) := by
  apply Subtype.ext
  rw [coe_sp4Exp, coe_sp4A0Elem_eq]
  have hdiag : t • (sp4H1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) =
      Matrix.diagonal (Sum.elim ![t, 0] ![-t, 0]) := by
    ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;> simp
  rw [hdiag, Matrix.exp_diagonal]
  ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
    simp [← Real.exp_eq_exp_ℝ, Real.exp_neg]

/-- Exponential of $t H_2$ in $Sp(4,\mathbb{R})$. -/
@[simp] theorem sp4Exp_sp4H2 (t : ℝ) :
    sp4Exp sp4H2 t = sp4A0Elem (Real.exp_pos (0 : ℝ)) (Real.exp_pos t) := by
  apply Subtype.ext
  rw [coe_sp4Exp, coe_sp4A0Elem_eq]
  have hdiag : t • (sp4H2 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) =
      Matrix.diagonal (Sum.elim ![0, t] ![0, -t]) := by
    ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;> simp
  rw [hdiag, Matrix.exp_diagonal]
  ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
    simp [← Real.exp_eq_exp_ℝ, Real.exp_neg]

private lemma exp_smul_of_sq_zero (X : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)
    (hX : X * X = 0) (t : ℝ) :
    NormedSpace.exp (t • X) = 1 + t • X := by
  let F : ℝ → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := fun s ↦
    NormedSpace.exp ((-s) • X) * (1 + s • X)
  have hderiv : ∀ s : ℝ, HasDerivAt F 0 s := fun s ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp ((-r) • X))
        ((-1 : ℝ) • (NormedSpace.exp ((-s) • X) * X)) s :=
      (hasDerivAt_exp_smul_const X (-s)).scomp s (hasDerivAt_neg s)
    have h2 : HasDerivAt (fun r : ℝ ↦ (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) + r • X) X s :=
      (hasDerivAt_const s (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)).add
        ((hasDerivAt_id s).smul_const X) |>.congr_deriv (by simp)
    refine (h1.mul h2).congr_deriv ?_
    rw [neg_one_smul, Matrix.neg_mul, Matrix.mul_add, Matrix.mul_one, mul_smul_comm,
      Matrix.mul_assoc, hX, Matrix.mul_zero, smul_zero, add_zero, neg_add_cancel]
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) t 0
  have h0 : F 0 = 1 := by simp [F]
  rw [h0] at hconst
  have hmul := congrArg (NormedSpace.exp (t • X) * ·) hconst
  dsimp only [F] at hmul
  have hcan : NormedSpace.exp (t • X) * NormedSpace.exp ((-t) • X) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ ((Commute.refl X).smul_left t |>.smul_right (-t)),
      ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
  simpa only [← Matrix.mul_assoc, hcan, Matrix.one_mul, Matrix.mul_one] using hmul.symm

private lemma sp4Exp_nilpotent_eq {X : LieAlgebra.Symplectic.sp (Fin 2) ℝ}
    (hX : X.1 * X.1 = 0) {t x₁ x₂ x₃ x₄ : ℝ}
    (h1 : (1 + t • X.1) =
      (sp4N0Elem x₁ x₂ x₃ x₄ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)) :
    sp4Exp X t = sp4N0Elem x₁ x₂ x₃ x₄ := by
  apply Subtype.ext
  rw [coe_sp4Exp, exp_smul_of_sq_zero _ hX, h1]

/-- Exponential of $t X_{\alpha_1}$ in $Sp(4,\mathbb{R})$. -/
@[simp] theorem sp4Exp_sp4X_a1 (t : ℝ) : sp4Exp sp4X_a1 t = sp4N0Elem t 0 0 0 :=
  sp4Exp_nilpotent_eq
    (by ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type])
    (by rw [coe_sp4N0Elem_eq]; ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;> simp)

/-- Exponential of $t X_{\alpha_2}$ in $Sp(4,\mathbb{R})$. -/
@[simp] theorem sp4Exp_sp4X_a2 (t : ℝ) : sp4Exp sp4X_a2 t = sp4N0Elem 0 t 0 0 :=
  sp4Exp_nilpotent_eq
    (by ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type])
    (by rw [coe_sp4N0Elem_eq]; ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;> simp)

/-- Exponential of $t X_{\alpha_1+\alpha_2}$ in $Sp(4,\mathbb{R})$. -/
@[simp] theorem sp4Exp_sp4X_a1a2 (t : ℝ) : sp4Exp sp4X_a1a2 t = sp4N0Elem 0 0 t 0 :=
  sp4Exp_nilpotent_eq
    (by ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type])
    (by rw [coe_sp4N0Elem_eq]; ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;> simp)

/-- Exponential of $t X_{2\alpha_1+\alpha_2}$ in $Sp(4,\mathbb{R})$. -/
@[simp] theorem sp4Exp_sp4X_2a1a2 (t : ℝ) : sp4Exp sp4X_2a1a2 t = sp4N0Elem 0 0 0 t :=
  sp4Exp_nilpotent_eq
    (by ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type])
    (by rw [coe_sp4N0Elem_eq]; ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;> simp)

/-! ### 2. Cartan, Nilpotent, and Compact Right Actions on `principalSeriesSpace` -/

/-- Right Cartan action $\mathrm{d}r(H_1) f = -(\lambda_1 + 2) f$ (,
`Sp4.tex` line 922) for every $f \in I_{P_0}(\chi_{\delta,\lambda})$. -/
theorem drSp4_sp4H1 {δ : ZMod 2 × ZMod 2} {lam : ℂ × ℂ} (f : principalSeriesSpace δ lam)
    (g : Matrix.symplecticGroup (Fin 2) ℝ) :
    drSp4 (spRealToComplex sp4H1) f.1 g = -(lam.1 + 2) * f.1 g := by
  rw [drSp4_spRealToComplex, drSp4Real_def]
  have hcurve : (fun t : ℝ ↦ f.1 (g * sp4Exp sp4H1 t)) =
      fun t : ℝ ↦ cexp (-(lam.1 + 2) * (t : ℂ)) * f.1 g := by
    ext t
    rw [sp4Exp_sp4H1]
    let a : sp4SplitTorusA0 := ⟨sp4A0Elem (Real.exp_pos t) (Real.exp_pos 0),
      (mem_sp4SplitTorusA0_iff _).mpr ⟨Real.exp t, Real.exp 0, Real.exp_pos t, Real.exp_pos 0, rfl⟩⟩
    have hf := (mem_principalSeriesSpace_iff.mp f.2) g 1 a 1
    simp only [OneMemClass.coe_one, mul_one, sp4PrincipalChar_def, map_one, one_mul] at hf
    change f.1 (g * a.1) = _
    rw [hf]
    congr 1
    have hrho : sp4Rho = (2, 1) := rfl
    rw [Units.val_inv_eq_inv_val, sp4TorusPow_sp4A0Elem, hrho, Prod.fst_add, Prod.snd_add,
      Real.exp_zero, Complex.ofReal_one, Complex.one_cpow, mul_one,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos t).ne'),
      ← Complex.ofReal_log (Real.exp_pos t).le, Real.log_exp, ← Complex.exp_neg]
    congr 1; ring
  rw [hcurve]
  have hd : HasDerivAt (fun t : ℝ ↦ cexp (-(lam.1 + 2) * (t : ℂ)) * f.1 g)
      (-(lam.1 + 2) * f.1 g) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ -(lam.1 + 2) * (t : ℂ)) (-(lam.1 + 2)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_mul (-(lam.1 + 2))
    simpa [mul_comm] using (hlin.cexp).mul_const (f.1 g)
  exact hd.deriv

/-- Right Cartan action $\mathrm{d}r(H_2) f = -(\lambda_2 + 1) f$ (,
`Sp4.tex` line 922) for every $f \in I_{P_0}(\chi_{\delta,\lambda})$. -/
theorem drSp4_sp4H2 {δ : ZMod 2 × ZMod 2} {lam : ℂ × ℂ} (f : principalSeriesSpace δ lam)
    (g : Matrix.symplecticGroup (Fin 2) ℝ) :
    drSp4 (spRealToComplex sp4H2) f.1 g = -(lam.2 + 1) * f.1 g := by
  rw [drSp4_spRealToComplex, drSp4Real_def]
  have hcurve : (fun t : ℝ ↦ f.1 (g * sp4Exp sp4H2 t)) =
      fun t : ℝ ↦ cexp (-(lam.2 + 1) * (t : ℂ)) * f.1 g := by
    ext t
    rw [sp4Exp_sp4H2]
    let a : sp4SplitTorusA0 := ⟨sp4A0Elem (Real.exp_pos 0) (Real.exp_pos t),
      (mem_sp4SplitTorusA0_iff _).mpr ⟨Real.exp 0, Real.exp t, Real.exp_pos 0, Real.exp_pos t, rfl⟩⟩
    have hf := (mem_principalSeriesSpace_iff.mp f.2) g 1 a 1
    simp only [OneMemClass.coe_one, mul_one, sp4PrincipalChar_def, map_one, one_mul] at hf
    change f.1 (g * a.1) = _
    rw [hf]
    congr 1
    have hrho : sp4Rho = (2, 1) := rfl
    rw [Units.val_inv_eq_inv_val, sp4TorusPow_sp4A0Elem, hrho, Prod.fst_add, Prod.snd_add,
      Real.exp_zero, Complex.ofReal_one, Complex.one_cpow, one_mul,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos t).ne'),
      ← Complex.ofReal_log (Real.exp_pos t).le, Real.log_exp, ← Complex.exp_neg]
    congr 1; ring
  rw [hcurve]
  have hd : HasDerivAt (fun t : ℝ ↦ cexp (-(lam.2 + 1) * (t : ℂ)) * f.1 g)
      (-(lam.2 + 1) * f.1 g) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ -(lam.2 + 1) * (t : ℂ)) (-(lam.2 + 1)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_mul (-(lam.2 + 1))
    simpa [mul_comm] using (hlin.cexp).mul_const (f.1 g)
  exact hd.deriv

private lemma drSp4_nilpotent_const {δ : ZMod 2 × ZMod 2} {lam : ℂ × ℂ}
    (f : principalSeriesSpace δ lam) (X : LieAlgebra.Symplectic.sp (Fin 2) ℝ)
    (hX : ∀ t : ℝ, sp4Exp X t ∈ sp4UnipotentN0) (g : Matrix.symplecticGroup (Fin 2) ℝ) :
    drSp4 (spRealToComplex X) f.1 g = 0 := by
  rw [drSp4_spRealToComplex, drSp4Real_def]
  have hcurve : (fun t : ℝ ↦ f.1 (g * sp4Exp X t)) = fun _ ↦ f.1 g := by
    ext t
    have hf := (mem_principalSeriesSpace_iff.mp f.2) g 1 1 ⟨sp4Exp X t, hX t⟩
    simp only [OneMemClass.coe_one, mul_one, sp4PrincipalChar_def, map_one, inv_one,
      Units.val_one, one_mul] at hf
    exact hf
  rw [hcurve, deriv_const]

/-- Positive simple nilpotent action $\mathrm{d}r(X_{\alpha_1}) f = 0$ (`Sp4.tex` line 923). -/
theorem drSp4_sp4X_a1 {δ : ZMod 2 × ZMod 2} {lam : ℂ × ℂ} (f : principalSeriesSpace δ lam)
    (g : Matrix.symplecticGroup (Fin 2) ℝ) :
    drSp4 (spRealToComplex sp4X_a1) f.1 g = 0 :=
  drSp4_nilpotent_const f sp4X_a1
    (fun t ↦ (mem_sp4UnipotentN0_iff _).mpr ⟨t, 0, 0, 0, by rw [sp4Exp_sp4X_a1]⟩) g

/-- Positive simple nilpotent action $\mathrm{d}r(X_{\alpha_2}) f = 0$ (`Sp4.tex` line 923). -/
theorem drSp4_sp4X_a2 {δ : ZMod 2 × ZMod 2} {lam : ℂ × ℂ} (f : principalSeriesSpace δ lam)
    (g : Matrix.symplecticGroup (Fin 2) ℝ) :
    drSp4 (spRealToComplex sp4X_a2) f.1 g = 0 :=
  drSp4_nilpotent_const f sp4X_a2
    (fun t ↦ (mem_sp4UnipotentN0_iff _).mpr ⟨0, t, 0, 0, by rw [sp4Exp_sp4X_a2]⟩) g

/-- Positive root nilpotent action $\mathrm{d}r(X_{\alpha_1+\alpha_2}) f = 0$
(`Sp4.tex` line 923). -/
theorem drSp4_sp4X_a1a2 {δ : ZMod 2 × ZMod 2} {lam : ℂ × ℂ} (f : principalSeriesSpace δ lam)
    (g : Matrix.symplecticGroup (Fin 2) ℝ) :
    drSp4 (spRealToComplex sp4X_a1a2) f.1 g = 0 :=
  drSp4_nilpotent_const f sp4X_a1a2
    (fun t ↦ (mem_sp4UnipotentN0_iff _).mpr ⟨0, 0, t, 0, by rw [sp4Exp_sp4X_a1a2]⟩) g

/-- Positive long root nilpotent action $\mathrm{d}r(X_{2\alpha_1+\alpha_2}) f = 0$
(`Sp4.tex` line 923). -/
theorem drSp4_sp4X_2a1a2 {δ : ZMod 2 × ZMod 2} {lam : ℂ × ℂ} (f : principalSeriesSpace δ lam)
    (g : Matrix.symplecticGroup (Fin 2) ℝ) :
    drSp4 (spRealToComplex sp4X_2a1a2) f.1 g = 0 :=
  drSp4_nilpotent_const f sp4X_2a1a2
    (fun t ↦ (mem_sp4UnipotentN0_iff _).mpr ⟨0, 0, 0, t, by rw [sp4Exp_sp4X_2a1a2]⟩) g

/-- Compact generator right action $\mathrm{d}r(U_k) W^{(j,n)}_{m_1,m_2}(\iota_K(u)) =
\mathrm{d}r(\gamma_k) W^{(j,n)}_{m_1,m_2}(u)$ (–).
-/
theorem drSp4_sp4U_embedK {δ : ZMod 2 × ZMod 2} (lam : ℂ × ℂ) {j n m₁ m₂ : ℚ}
    (hsc : IsSpinCharge j n) (hm₁ : IsWeight j m₁) (hm₂ : m₂ ∈ admissibleM j n δ)
    (k : Fin 4) (u : Matrix.unitaryGroup (Fin 2) ℂ) :
    drSp4 (spRealToComplex (sp4U k)) (principalWignerBasis δ lam j n m₁ m₂).1 (embedK u) =
      drU2 (u2Gen k) (wignerD j n m₁ m₂) u := by
  rw [drSp4_spRealToComplex, drSp4Real_def, drU2_u2Gen, drU2Gen_def]
  have heq : (fun t : ℝ ↦ (principalWignerBasis δ lam j n m₁ m₂).1
        (embedK u * sp4Exp (sp4U k) t)) =
      fun t : ℝ ↦ wignerD j n m₁ m₂ (u * u2OneParam k t) := by
    ext t
    rw [sp4Exp_sp4U, ← map_mul embedK, principalWignerBasis_embedK lam hsc hm₁ hm₂]
  rw [heq]

private lemma weight_of_admissibleM {j n m₂ : ℚ} {δ : ZMod 2 × ZMod 2}
    (hsc : IsSpinCharge j n) (hm₂ : m₂ ∈ admissibleM j n δ) : IsWeight j m₂ :=
  (mem_weightFinset_iff ((isSpinCharge_iff j n).mp hsc).1).mp (mem_admissibleM_iff.mp hm₂).1

/-- Compact ladder right action $\mathrm{d}r(U_1 + i U_2)$ on `principalWignerBasis` along $K$. -/
theorem drSp4_sp4U_ladder_add_embedK {δ : ZMod 2 × ZMod 2} (lam : ℂ × ℂ) {j n m₁ m₂ : ℚ}
    (hsc : IsSpinCharge j n) (hm₁ : IsWeight j m₁) (hm₂ : m₂ ∈ admissibleM j n δ)
    (u : Matrix.unitaryGroup (Fin 2) ℂ) :
    drSp4 (spRealToComplex (sp4U 1) + I • spRealToComplex (sp4U 2))
        (principalWignerBasis δ lam j n m₁ m₂).1 (embedK u) =
      I * (Real.sqrt (((j : ℝ) + m₂) * ((j : ℝ) - m₂ + 1)) : ℂ) *
        wignerD j n m₁ (m₂ - 1) u := by
  have hwm₂ := weight_of_admissibleM hsc hm₂
  rw [drSp4_add_principalWignerBasis lam hsc hm₁ hm₂,
    drSp4_smul_principalWignerBasis lam hsc hm₁ hm₂,
    drSp4_sp4U_embedK lam hsc hm₁ hm₂ 1 u, drSp4_sp4U_embedK lam hsc hm₁ hm₂ 2 u,
    ← drU2_u2Gen_one_add_I_two hsc hm₁ hwm₂ u, drU2_add, drU2_smul, drU2_u2Gen, drU2_u2Gen]

/-- Compact ladder right action $\mathrm{d}r(U_1 - i U_2)$ on `principalWignerBasis` along $K$. -/
theorem drSp4_sp4U_ladder_sub_embedK {δ : ZMod 2 × ZMod 2} (lam : ℂ × ℂ) {j n m₁ m₂ : ℚ}
    (hsc : IsSpinCharge j n) (hm₁ : IsWeight j m₁) (hm₂ : m₂ ∈ admissibleM j n δ)
    (u : Matrix.unitaryGroup (Fin 2) ℂ) :
    drSp4 (spRealToComplex (sp4U 1) - I • spRealToComplex (sp4U 2))
        (principalWignerBasis δ lam j n m₁ m₂).1 (embedK u) =
      I * (Real.sqrt (((j : ℝ) - m₂) * ((j : ℝ) + m₂ + 1)) : ℂ) *
        wignerD j n m₁ (m₂ + 1) u := by
  have hwm₂ := weight_of_admissibleM hsc hm₂
  rw [drSp4_sub_principalWignerBasis lam hsc hm₁ hm₂,
    drSp4_smul_principalWignerBasis lam hsc hm₁ hm₂,
    drSp4_sp4U_embedK lam hsc hm₁ hm₂ 1 u, drSp4_sp4U_embedK lam hsc hm₁ hm₂ 2 u,
    ← drU2_u2Gen_one_sub_I_two hsc hm₁ hwm₂ u,
    show u2Gen 1 - I • u2Gen 2 = u2Gen 1 + (-I) • u2Gen 2 by rw [neg_smul, sub_eq_add_neg],
    drU2_add, drU2_smul, drU2_u2Gen, drU2_u2Gen]
  ring

/-! ### 3. Right Action of Noncompact Root Vectors (`Sp4.tex` Lines 925–931) -/

/-- Right action $\mathrm{d}r(u_{\pm(2\beta_1+\beta_2)}) W^{(j,n)}_{m_1,m_2}$
(, `Sp4.tex` lines 926–927) evaluated along $K$. -/
theorem drSp4_sp4NoncompactU_2b1b2 {δ : ZMod 2 × ZMod 2} (lam : ℂ × ℂ) {j n m₁ m₂ : ℚ}
    (hsc : IsSpinCharge j n) (hm₁ : IsWeight j m₁) (hm₂ : m₂ ∈ admissibleM j n δ)
    {s : ℤ} (hs : s = 1 ∨ s = -1) (u : Matrix.unitaryGroup (Fin 2) ℂ) :
    drSp4 (sp4NoncompactU s s) (principalWignerBasis δ lam j n m₁ m₂).1 (embedK u) =
      (I / (Real.sqrt 2 : ℂ)) * (-(s : ℂ) * (n : ℂ) - (s : ℂ) * (m₂ : ℂ) - (lam.1 + 2)) *
        wignerD j n m₁ m₂ u := by
  have hwm₂ := weight_of_admissibleM hsc hm₂
  let f := principalWignerBasis δ lam j n m₁ m₂
  rw [sp4NoncompactU_iwasawa_2b1b2 hs,
    drSp4_smul_principalWignerBasis lam hsc hm₁ hm₂,
    drSp4_sub_principalWignerBasis lam hsc hm₁ hm₂,
    drSp4_add_principalWignerBasis lam hsc hm₁ hm₂,
    drSp4_smul_principalWignerBasis lam hsc hm₁ hm₂,
    drSp4_smul_principalWignerBasis lam hsc hm₁ hm₂,
    drSp4_smul_principalWignerBasis lam hsc hm₁ hm₂]
  have h03 : drSp4 (spRealToComplex (sp4U 0 + sp4U 3)) f.1 (embedK u) =
      (-I * (n : ℂ) - I * (m₂ : ℂ)) * wignerD j n m₁ m₂ u := by
    rw [map_add, drSp4_add_principalWignerBasis lam hsc hm₁ hm₂,
      drSp4_sp4U_embedK lam hsc hm₁ hm₂ 0 u, drSp4_sp4U_embedK lam hsc hm₁ hm₂ 3 u,
      drU2_u2Gen_zero hsc hm₁ hwm₂ u, drU2_u2Gen_three hsc hm₁ hwm₂ u]
    ring
  rw [h03, drSp4_sp4H1 f (embedK u), drSp4_sp4X_2a1a2 f (embedK u),
    principalWignerBasis_embedK lam hsc hm₁ hm₂]
  ring

/-- Right action $\mathrm{d}r(u_{\pm\beta_2}) W^{(j,n)}_{m_1,m_2}$ (,
`Sp4.tex` lines 928–929) evaluated along $K$. -/
theorem drSp4_sp4NoncompactU_b2 {δ : ZMod 2 × ZMod 2} (lam : ℂ × ℂ) {j n m₁ m₂ : ℚ}
    (hsc : IsSpinCharge j n) (hm₁ : IsWeight j m₁) (hm₂ : m₂ ∈ admissibleM j n δ)
    {s : ℤ} (hs : s = 1 ∨ s = -1) (u : Matrix.unitaryGroup (Fin 2) ℂ) :
    drSp4 (sp4NoncompactU s (-s)) (principalWignerBasis δ lam j n m₁ m₂).1 (embedK u) =
      (I / (Real.sqrt 2 : ℂ)) * (-(s : ℂ) * (n : ℂ) + (s : ℂ) * (m₂ : ℂ) - (lam.2 + 1)) *
        wignerD j n m₁ m₂ u := by
  have hwm₂ := weight_of_admissibleM hsc hm₂
  let f := principalWignerBasis δ lam j n m₁ m₂
  rw [sp4NoncompactU_iwasawa_b2 hs,
    drSp4_smul_principalWignerBasis lam hsc hm₁ hm₂,
    drSp4_sub_principalWignerBasis lam hsc hm₁ hm₂,
    drSp4_add_principalWignerBasis lam hsc hm₁ hm₂,
    drSp4_smul_principalWignerBasis lam hsc hm₁ hm₂,
    drSp4_smul_principalWignerBasis lam hsc hm₁ hm₂,
    drSp4_smul_principalWignerBasis lam hsc hm₁ hm₂]
  have h03 : drSp4 (spRealToComplex (sp4U 0 - sp4U 3)) f.1 (embedK u) =
      (-I * (n : ℂ) + I * (m₂ : ℂ)) * wignerD j n m₁ m₂ u := by
    rw [map_sub, drSp4_sub_principalWignerBasis lam hsc hm₁ hm₂,
      drSp4_sp4U_embedK lam hsc hm₁ hm₂ 0 u, drSp4_sp4U_embedK lam hsc hm₁ hm₂ 3 u,
      drU2_u2Gen_zero hsc hm₁ hwm₂ u, drU2_u2Gen_three hsc hm₁ hwm₂ u]
    ring
  rw [h03, drSp4_sp4H2 f (embedK u), drSp4_sp4X_a2 f (embedK u),
    principalWignerBasis_embedK lam hsc hm₁ hm₂]
  ring

/-- **Repaired right action $\mathrm{d}r(u_{\pm(\beta_1+\beta_2)}) W^{(j,n)}_{m_1,m_2}$**
(`Sp4.tex` line 931, ): the true eigenvalue shift is $m_2 \pm 1$ with
coefficient $-i\sqrt{(j \mp m_2)(j \pm m_2 + 1)}$ rather than the paper's $m_2 \mp 1$ and
$-i\sqrt{(j \pm m_2)(j \mp m_2 + 1)}$. -/
theorem drSp4_sp4NoncompactU_b1b2 {δ : ZMod 2 × ZMod 2} (lam : ℂ × ℂ) {j n m₁ m₂ : ℚ}
    (hsc : IsSpinCharge j n) (hm₁ : IsWeight j m₁) (hm₂ : m₂ ∈ admissibleM j n δ)
    {s : ℤ} (hs : s = 1 ∨ s = -1) (u : Matrix.unitaryGroup (Fin 2) ℂ) :
    drSp4 (sp4NoncompactU s 0) (principalWignerBasis δ lam j n m₁ m₂).1 (embedK u) =
      -I * (Real.sqrt (((j : ℝ) - (s : ℝ) * (m₂ : ℝ)) *
          ((j : ℝ) + (s : ℝ) * (m₂ : ℝ) + 1)) : ℂ) *
        wignerD j n m₁ (m₂ + (s : ℚ)) u := by
  let f := principalWignerBasis δ lam j n m₁ m₂
  rw [sp4NoncompactU_iwasawa_b1b2 hs,
    drSp4_sub_principalWignerBasis lam hsc hm₁ hm₂,
    drSp4_add_principalWignerBasis lam hsc hm₁ hm₂,
    drSp4_neg_principalWignerBasis lam hsc hm₁ hm₂,
    drSp4_smul_principalWignerBasis lam hsc hm₁ hm₂,
    drSp4_sp4X_a1a2 f (embedK u), drSp4_sp4X_a1 f (embedK u)]
  rcases hs with rfl | rfl
  · simp only [Int.cast_one, one_mul, mul_zero, sub_zero, add_zero]
    rw [drSp4_sp4U_ladder_sub_embedK lam hsc hm₁ hm₂ u]
    ring
  · simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, neg_smul, sub_neg_eq_add,
      mul_zero, sub_zero, add_zero]
    rw [drSp4_sp4U_ladder_add_embedK lam hsc hm₁ hm₂ u,
      show m₂ + (-1 : ℚ) = m₂ - 1 by ring, ← sub_eq_add_neg (j : ℝ) (m₂ : ℝ)]

/-- **Counterexample to `(\ref{Sp4RightAction:3})` (`Sp4.tex` line 931)**: at $\delta = (0,0)$,
$(j, n) = (1, 1)$, $m_1 = 0$, $m_2 = 1$, $s = +1$ (root $\beta_1 + \beta_2$), and $u = I_2 \in
U(2)$, $W^{(1,1)}_{0,1} \in I_{P_0}(\chi_{(0,0),\lambda})$ satisfies
$\mathrm{d}r(u_{\beta_1+\beta_2}) W^{(1,1)}_{0,1}(I_2) = 0$, whereas the formula in
`(\ref{Sp4RightAction:3})` evaluates to $-i\sqrt{2} \neq 0$. -/
theorem errata_sec52_rightAction3_counterexample (lam : ℂ × ℂ) :
    let δ : ZMod 2 × ZMod 2 := (0, 0)
    IsSpinCharge 1 1 ∧ IsWeight 1 0 ∧ (1 : ℚ) ∈ admissibleM 1 1 δ ∧
      drSp4 (sp4NoncompactU 1 0) (principalWignerBasis δ lam 1 1 0 1).1 (embedK 1) = 0 ∧
      (-I * (Real.sqrt (((1 : ℝ) + 1) * ((1 : ℝ) - 1 + 1)) : ℂ) *
        wignerD 1 1 0 (1 - 1) 1) ≠ 0 := by
  have hsc : IsSpinCharge 1 1 := by
    simpa using isSpinCharge_intCast 1 1
  have hw0 : IsWeight 1 0 := by
    simpa using isWeight_intCast (j := 1) (m := 0) ⟨by omega, by omega⟩
  have hw1 : IsWeight 1 1 := by
    simpa using isWeight_intCast (j := 1) (m := 1) ⟨by omega, by omega⟩
  have hm1 : (1 : ℚ) ∈ admissibleM 1 1 (0, 0) := by
    rw [mem_admissibleM_iff]
    refine ⟨(mem_weightFinset_iff ⟨2, by norm_num⟩).mpr hw1, ?_, ?_⟩
    · rw [show (1 : ℚ) - 1 = ((0 : ℤ) : ℚ) by norm_num, Int.floor_intCast]; decide
    · rw [show (1 : ℚ) + 1 = ((2 : ℤ) : ℚ) by norm_num, Int.floor_intCast]; decide
  refine ⟨hsc, hw0, hm1, ?_, ?_⟩
  · rw [drSp4_sp4NoncompactU_b1b2 lam hsc hw0 hm1 (Or.inl rfl) 1]
    simp
  · rw [show (1 : ℚ) - 1 = 0 by norm_num, wignerD_one_apply hsc hw0 hw0]
    simp only [↓reduceIte, mul_one]
    intro h
    have him := congrArg Complex.im h
    have hsq : Real.sqrt (((1 : ℝ) + 1) * ((1 : ℝ) - 1 + 1)) = Real.sqrt 2 := by norm_num
    simp only [Complex.mul_im, Complex.neg_im, Complex.I_im, Complex.I_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.zero_im, mul_zero, neg_mul, one_mul, zero_add, hsq,
      neg_eq_zero] at him
    exact (Real.sqrt_pos.mpr two_pos).ne' him

end Papers.arxiv_1909_01510

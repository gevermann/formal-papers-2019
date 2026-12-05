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

public import Papers.arxiv_1909_01510.HahnIntertwining
public import Papers.arxiv_1909_01510.Parabolic
public import Papers.arxiv_1909_01510.WignerJacobi

import PaperLib.Analysis.SpecialFunctions.CauchyBeta
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Rank-One Knapp–Stein Integrals and Singular Cauchy–Beta Evaluations

This module formalizes Subsections 6.1–6.2 from Zhuohui Zhang, *Intertwining Operator for
$Sp(4,\mathbb{R})$ and Orthogonal Polynomials* (`arXiv:1909.01510v1`,
`Sp4.tex`):

1. **Change-of-basis Wigner bridge**: rational-spin change-of-
   basis matrices `ratChangeM` and `ratChangeN` defined via `wignerD` at $e^{\mp\frac{3\pi}{2}U_1}$,
   their mutual invertibility, and exact identification with `intChangeM` and `intChangeN` for
   integer spin-charge via the Wigner–Jacobi formula (`wignerSmallD_eq_jacobiPoly_zpow`).
2. **Rank-one Knapp–Stein integral kernels**: Lebesgue integrals `rankOneIntertwiningFun` along
$\bar N \cap w_\alpha^{-1}
   N_0 w_\alpha$, exact Iwasawa integrand reductions `rankOneIntertwining_integrand_alpha1` and
   `rankOneIntertwining_integrand_alpha2` on $I_{P_0}(\chi_{\delta,\lambda})$, Cauchy–Beta
   singular integral evaluations `singularIntegral_alpha1` and `singularIntegral_alpha2`, and
   Euler-angle diagonalization `wignerD_diagonalize_alpha1`.
-/

public noncomputable section

namespace Papers.arxiv_1909_01510

open Complex Finset MeasureTheory
open scoped Nat Polynomial

private lemma ite_true_eq {α : Type*} {P : Prop} [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a := by simp [h]

private lemma ite_false_eq {α : Type*} {P : Prop} [Decidable P] (h : ¬P) (a b : α) :
    (if P then a else b) = b := by simp [h]

private lemma sp4Rho_eq : sp4Rho = (2, 1) := rfl

private lemma coe_sp4A0Elem_eq {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    (sp4A0Elem ha₁ ha₂ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) =
      Matrix.diagonal (Sum.elim ![a₁, a₂] ![a₁⁻¹, a₂⁻¹]) := rfl

private lemma coe_sp4N0Elem_eq (x₁ x₂ x₃ x₄ : ℝ) :
    (sp4N0Elem x₁ x₂ x₃ x₄ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) =
      Matrix.fromBlocks (Matrix.of ![![1, x₁], ![0, 1]])
        (Matrix.of ![![1, x₁], ![0, 1]] * Matrix.of ![![x₄, x₃], ![x₃, x₂]])
        0 (Matrix.of ![![1, 0], ![-x₁, 1]]) := rfl

/-! ### 1. Change-of-Basis Wigner $D$-Matrix Bridge -/

section ChangeOfBasisWigner

/-- Euler-angle decomposition of $e^{\frac{3\pi}{2}\gamma_1}$. -/
theorem u2OneParam_one_three_pi_div_two_eq_u2Euler :
    u2OneParam 1 (3 * Real.pi / 2) =
      u2Euler 0 (-Real.pi / 2) (-3 * Real.pi / 2) (Real.pi / 2) := by
  have h := (u2_comm2_group (3 * Real.pi / 2)).symm
  rw [u2Euler_def, neg_zero, u2OneParam_zero, one_mul,
    show -(-Real.pi / 2) = Real.pi / 2 by ring,
    show -(-3 * Real.pi / 2) = 3 * Real.pi / 2 by ring,
    show -(Real.pi / 2) = -Real.pi / 2 by ring]
  exact h

/-- Rational-spin change-of-basis entry $M^{j,n}_{m_3,m_4} = W^{(j,n)}_{m_3,m_4}
(e^{-\frac{3\pi}{2}\gamma_1})$ (, `Sp4.tex` line 1210). -/
def ratChangeM (j n m₃ m₄ : ℚ) : ℂ :=
  wignerD j n m₃ m₄ (u2OneParam 1 (-3 * Real.pi / 2))

theorem ratChangeM_def (j n m₃ m₄ : ℚ) :
    ratChangeM j n m₃ m₄ = wignerD j n m₃ m₄ (u2OneParam 1 (-3 * Real.pi / 2)) := (rfl)

/-- Rational-spin inverse change-of-basis entry $N^{j,n}_{m_5,m_2} = W^{(j,n)}_{m_5,m_2}
(e^{\frac{3\pi}{2}\gamma_1})$ (, `Sp4.tex` line 1210). -/
def ratChangeN (j n m₅ m₂ : ℚ) : ℂ :=
  wignerD j n m₅ m₂ (u2OneParam 1 (3 * Real.pi / 2))

theorem ratChangeN_def (j n m₅ m₂ : ℚ) :
    ratChangeN j n m₅ m₂ = wignerD j n m₅ m₂ (u2OneParam 1 (3 * Real.pi / 2)) := (rfl)

/-- Identity evaluation $W^{(j,n)}_{m_1,m_2}(1) = \delta_{m_1,m_2}$. -/
theorem wignerD_one_apply {j n m₁ m₂ : ℚ} (hsc : IsSpinCharge j n)
    (hm₁ : IsWeight j m₁) (hm₂ : IsWeight j m₂) :
    wignerD j n m₁ m₂ 1 = if m₁ = m₂ then 1 else 0 := by
  have h1 : (1 : Matrix.unitaryGroup (Fin 2) ℂ) = u2Euler 0 0 0 0 := by
    simp [u2Euler_def, u2OneParam_zero]
  rw [h1, wignerD_u2Euler_theta_zero hsc hm₁ hm₂]
  split_ifs <;> simp

/-- Orthogonality $M \cdot N = I$ for `ratChangeM` and `ratChangeN`. -/
theorem ratChangeM_mul_N {j n m₁ m₂ : ℚ} (hsc : IsSpinCharge j n)
    (hm₁ : IsWeight j m₁) (hm₂ : IsWeight j m₂) :
    ∑ m₃ ∈ weightFinset j, ratChangeM j n m₁ m₃ * ratChangeN j n m₃ m₂ =
      if m₁ = m₂ then 1 else 0 := by
  have hmul : u2OneParam 1 (-3 * Real.pi / 2) * u2OneParam 1 (3 * Real.pi / 2) = 1 := by
    rw [← u2OneParam_add, show (-3 * Real.pi / 2) + 3 * Real.pi / 2 = 0 by ring, u2OneParam_zero]
  simp only [ratChangeM_def, ratChangeN_def, ← wignerD_mul hsc hm₁ hm₂, hmul,
    wignerD_one_apply hsc hm₁ hm₂]

/-- Orthogonality $N \cdot M = I$ for `ratChangeN` and `ratChangeM`. -/
theorem ratChangeN_mul_M {j n m₁ m₂ : ℚ} (hsc : IsSpinCharge j n)
    (hm₁ : IsWeight j m₁) (hm₂ : IsWeight j m₂) :
    ∑ m₃ ∈ weightFinset j, ratChangeN j n m₁ m₃ * ratChangeM j n m₃ m₂ =
      if m₁ = m₂ then 1 else 0 := by
  have hmul : u2OneParam 1 (3 * Real.pi / 2) * u2OneParam 1 (-3 * Real.pi / 2) = 1 := by
    rw [← u2OneParam_add, show 3 * Real.pi / 2 + (-3 * Real.pi / 2) = 0 by ring, u2OneParam_zero]
  simp only [ratChangeM_def, ratChangeN_def, ← wignerD_mul hsc hm₁ hm₂, hmul,
    wignerD_one_apply hsc hm₁ hm₂]

/-- Integer spin-charge $(j, n) \in \mathbb{N} \times \mathbb{Z}$ satisfies `IsSpinCharge`. -/
theorem isSpinCharge_intCast (j : ℕ) (n : ℤ) : IsSpinCharge (j : ℚ) (n : ℚ) :=
  (isSpinCharge_iff _ _).mpr ⟨⟨2 * j, by push_cast; ring⟩, ⟨(j : ℤ) + n, by push_cast; ring⟩⟩

/-- Integer weight $m \in [-j, j]$ satisfies `IsWeight`. -/
theorem isWeight_intCast {j : ℕ} {m : ℤ} (hm : -(j : ℤ) ≤ m ∧ m ≤ j) :
    IsWeight (j : ℚ) (m : ℚ) := by
  refine (isWeight_iff _ _).mpr ⟨by exact_mod_cast hm.1, by exact_mod_cast hm.2,
    (j - m).toNat, ?_⟩
  have h : ((j - m).toNat : ℤ) = (j : ℤ) - m := Int.toNat_of_nonneg (by omega)
  exact_mod_cast h.symm

private lemma weightFinset_natCast_sum (j : ℕ) (f : ℚ → ℂ) :
    ∑ m ∈ weightFinset (j : ℚ), f m = ∑ m ∈ Icc (-(j : ℤ)) j, f (m : ℚ) := by
  have hj : ∃ d : ℕ, (j : ℚ) = (d : ℚ) / 2 := ⟨2 * j, by push_cast; ring⟩
  refine Finset.sum_bij (fun m hm ↦ ⌊m⌋) ?_ ?_ ?_ ?_
  · intro m hm
    obtain ⟨h1, h2, p, hp⟩ := (isWeight_iff _ _).mp ((mem_weightFinset_iff hj).mp hm)
    have hm_int : m = (((j : ℤ) - p : ℤ) : ℚ) := by push_cast; linarith
    rw [hm_int, Int.floor_intCast, Finset.mem_Icc]
    have hpj : p ≤ 2 * j := by exact_mod_cast show (p : ℚ) ≤ 2 * (j : ℚ) by linarith
    omega
  · intro m₁ hm₁ m₂ hm₂ heq
    obtain ⟨_, _, p₁, hp₁⟩ := (isWeight_iff _ _).mp ((mem_weightFinset_iff hj).mp hm₁)
    obtain ⟨_, _, p₂, hp₂⟩ := (isWeight_iff _ _).mp ((mem_weightFinset_iff hj).mp hm₂)
    have h1 : m₁ = (((j : ℤ) - p₁ : ℤ) : ℚ) := by push_cast; linarith
    have h2 : m₂ = (((j : ℤ) - p₂ : ℤ) : ℚ) := by push_cast; linarith
    rw [h1, h2, Int.floor_intCast, Int.floor_intCast] at heq
    rw [h1, h2, heq]
  · intro m hm
    refine ⟨(m : ℚ), (mem_weightFinset_iff hj).mpr (isWeight_intCast (Finset.mem_Icc.mp hm)), ?_⟩
    exact Int.floor_intCast m
  · intro m hm
    obtain ⟨_, _, p, hp⟩ := (isWeight_iff _ _).mp ((mem_weightFinset_iff hj).mp hm)
    have hm_int : m = (((j : ℤ) - p : ℤ) : ℚ) := by push_cast; linarith
    rw [hm_int, Int.floor_intCast]

private lemma cexp_pi_div_two_mul_int (k : ℤ) :
    cexp (I * (Real.pi / 2 : ℂ) * (k : ℂ)) = I ^ k := by
  have hi : cexp (I * (Real.pi / 2 : ℂ)) = I := by
    rw [show I * (Real.pi / 2 : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  rw [show I * (Real.pi / 2 : ℂ) * (k : ℂ) = (k : ℂ) * (I * (Real.pi / 2 : ℂ)) by ring,
    Complex.exp_int_mul, hi]

/-- Identification of `wignerNormC` and `intWeightNorm` for integer weights. -/
theorem wignerNormC_intCast_eq {j : ℕ} {m : ℤ} (hm : -(j : ℤ) ≤ m ∧ m ≤ j) :
    (wignerNormC (j : ℚ) (m : ℚ) : ℂ) = intWeightNorm j m := by
  have h1 : ⌊(j : ℚ) + (m : ℚ)⌋ = (j : ℤ) + m := by
    rw [show (j : ℚ) + (m : ℚ) = (((j : ℤ) + m : ℤ) : ℚ) by push_cast; rfl, Int.floor_intCast]
  have h2 : ⌊(j : ℚ) - (m : ℚ)⌋ = (j : ℤ) - m := by
    rw [show (j : ℚ) - (m : ℚ) = (((j : ℤ) - m : ℤ) : ℚ) by push_cast; rfl, Int.floor_intCast]
  rw [wignerNormC_def, intWeightNorm_def]
  simp only [hm, and_self, ↓reduceDIte, weightNorm_def, h1, h2]
  congr 3
  rw [show 2 * j - (j - m).toNat = (j + m).toNat by omega]

/-- **Integer-spin Wigner–Jacobi bridge for $M^j_{m_3,m_4}$** (, `Sp4.tex`
lines 1204–1212): $W^{(j,n)}_{m_3,m_4}(e^{-\frac{3\pi}{2}\gamma_1})$ coincides with `intChangeM`. -/
theorem wignerD_neg_three_pi_div_two_eq_intChangeM {j : ℕ} (n : ℤ) {m₃ m₄ : ℤ}
    (hm₃ : -(j : ℤ) ≤ m₃ ∧ m₃ ≤ j) (hm₄ : -(j : ℤ) ≤ m₄ ∧ m₄ ≤ j) :
    wignerD (j : ℚ) (n : ℚ) (m₃ : ℚ) (m₄ : ℚ) (u2OneParam 1 (-3 * Real.pi / 2)) =
      intChangeM j m₃ m₄ := by
  have hsc := isSpinCharge_intCast j n
  have hwm₃ := isWeight_intCast hm₃
  have hwm₄ := isWeight_intCast hm₄
  have hinv_u : u2OneParam 1 (-3 * Real.pi / 2) = (u2OneParam 1 (3 * Real.pi / 2))⁻¹ :=
    eq_inv_of_mul_eq_one_left (by
      rw [← u2OneParam_add, show (-3 * Real.pi / 2) + 3 * Real.pi / 2 = 0 by ring,
        u2OneParam_zero])
  have hsin : Real.sin (-3 * Real.pi / 2 / 2) = -(Real.sqrt 2 / 2) := by
    rw [show -3 * Real.pi / 2 / 2 = -(Real.pi - Real.pi / 4) by ring, Real.sin_neg,
      Real.sin_pi_sub, Real.sin_pi_div_four]
  have hcos : Real.cos (-3 * Real.pi / 2 / 2) = -(Real.sqrt 2 / 2) := by
    rw [show -3 * Real.pi / 2 / 2 = -(Real.pi - Real.pi / 4) by ring, Real.cos_neg,
      Real.cos_pi_sub, Real.cos_pi_div_four]
  have hs_ne : Real.sin (-3 * Real.pi / 2 / 2) ≠ 0 := by
    rw [hsin]; linarith [Real.sqrt_pos.mpr zero_lt_two]
  have hc_ne : Real.cos (-3 * Real.pi / 2 / 2) ≠ 0 := by
    rw [hcos]; linarith [Real.sqrt_pos.mpr zero_lt_two]
  have hcos0 : Real.cos (-3 * Real.pi / 2) = 0 := by
    rw [show -3 * Real.pi / 2 = -(Real.pi + Real.pi / 2) by ring, Real.cos_neg,
      Real.cos_add_pi_div_two, Real.sin_pi, neg_zero]
  have hf_sub : ⌊(m₄ : ℚ) - (m₃ : ℚ)⌋ = m₄ - m₃ := by
    rw [show (m₄ : ℚ) - (m₃ : ℚ) = ((m₄ - m₃ : ℤ) : ℚ) by push_cast; rfl, Int.floor_intCast]
  have hf_add : ⌊(m₄ : ℚ) + (m₃ : ℚ)⌋ = m₄ + m₃ := by
    rw [show (m₄ : ℚ) + (m₃ : ℚ) = ((m₄ + m₃ : ℤ) : ℚ) by push_cast; rfl, Int.floor_intCast]
  have hf_jm₃p : Int.toNat ⌊(j : ℚ) + (m₃ : ℚ)⌋ = (j + m₃).toNat := by
    rw [show (j : ℚ) + (m₃ : ℚ) = (((j : ℤ) + m₃ : ℤ) : ℚ) by push_cast; rfl, Int.floor_intCast]
  have hf_jm₃m : Int.toNat ⌊(j : ℚ) - (m₃ : ℚ)⌋ = (j - m₃).toNat := by
    rw [show (j : ℚ) - (m₃ : ℚ) = (((j : ℤ) - m₃ : ℤ) : ℚ) by push_cast; rfl, Int.floor_intCast]
  have hf_jm₄m : Int.toNat ⌊(j : ℚ) - (m₄ : ℚ)⌋ = (j - m₄).toNat := by
    rw [show (j : ℚ) - (m₄ : ℚ) = (((j : ℤ) - m₄ : ℤ) : ℚ) by push_cast; rfl, Int.floor_intCast]
  have hpow2 : ((-(Real.sqrt 2 / 2)) ^ (m₄ - m₃) * (-(Real.sqrt 2 / 2)) ^ (m₄ + m₃) : ℝ) =
      (2 : ℝ) ^ (-m₄) := by
    have hne : (-(Real.sqrt 2 / 2) : ℝ) ≠ 0 := by linarith [Real.sqrt_pos.mpr zero_lt_two]
    have hsq : (-(Real.sqrt 2 / 2) : ℝ) ^ (2 : ℤ) = (2 : ℝ)⁻¹ := by
      rw [zpow_two, neg_mul_neg, div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]; norm_num
    rw [← zpow_add₀ hne, show (m₄ - m₃) + (m₄ + m₃) = 2 * m₄ by ring, zpow_mul, hsq, inv_zpow,
      zpow_neg]
  have hjac : Complex.ofReal (Polynomial.eval (0 : ℝ)
        (Polynomial.jacobiPoly ℝ ((m₄ : ℚ) - (m₃ : ℚ) : ℝ)
          ((m₄ : ℚ) + (m₃ : ℚ) : ℝ) (j - m₄).toNat)) =
      Polynomial.eval (0 : ℂ) (Polynomial.jacobiPoly ℂ ((-m₃ + m₄ : ℤ) : ℂ) ((m₃ + m₄ : ℤ) : ℂ)
        (j - m₄).toNat) := by
    have hαR : ((m₄ : ℚ) - (m₃ : ℚ) : ℝ) + ((j - m₄).toNat : ℝ) = ((j - m₃).toNat : ℝ) := by
      have h : (-m₃ + m₄) + ((j - m₄).toNat : ℤ) = ((j - m₃).toNat : ℤ) := by omega
      have hc : ((-m₃ + m₄ : ℤ) : ℝ) + ((j - m₄).toNat : ℝ) = ((j - m₃).toNat : ℝ) := by
        exact_mod_cast h
      push_cast at hc ⊢; linarith
    have hβR : ((m₄ : ℚ) + (m₃ : ℚ) : ℝ) + ((j - m₄).toNat : ℝ) = ((j + m₃).toNat : ℝ) := by
      have h : (m₃ + m₄) + ((j - m₄).toNat : ℤ) = ((j + m₃).toNat : ℤ) := by omega
      have hc : ((m₃ + m₄ : ℤ) : ℝ) + ((j - m₄).toNat : ℝ) = ((j + m₃).toNat : ℝ) := by
        exact_mod_cast h
      push_cast at hc ⊢; linarith
    have hαC : ((-m₃ + m₄ : ℤ) : ℂ) + ((j - m₄).toNat : ℂ) = ((j - m₃).toNat : ℂ) := by
      exact_mod_cast (by omega : (-m₃ + m₄) + ((j - m₄).toNat : ℤ) = ((j - m₃).toNat : ℤ))
    have hβC : ((m₃ + m₄ : ℤ) : ℂ) + ((j - m₄).toNat : ℂ) = ((j + m₃).toNat : ℂ) := by
      exact_mod_cast (by omega : (m₃ + m₄) + ((j - m₄).toNat : ℤ) = ((j + m₃).toNat : ℤ))
    rw [Polynomial.jacobiPoly_def, Polynomial.jacobiPoly_def, Polynomial.eval_finsetSum,
      Polynomial.eval_finsetSum, ofReal_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, hαR, hβR, hαC, hβC,
      Ring.choose_natCast]
    push_cast; ring
  have hphase : star (cexp (I * (((m₄ : ℚ) : ℂ) * (-Real.pi / 2 : ℝ) +
      ((m₃ : ℚ) : ℂ) * (Real.pi / 2 : ℝ)))) = I ^ (-m₃ + m₄) := by
    rw [show I * (((m₄ : ℚ) : ℂ) * (-Real.pi / 2 : ℝ) + ((m₃ : ℚ) : ℂ) * (Real.pi / 2 : ℝ)) =
        I * (Real.pi / 2 : ℂ) * ((m₃ - m₄ : ℤ) : ℂ) by push_cast; ring,
      cexp_pi_div_two_mul_int, star_zpow₀, Complex.star_def, conj_I,
      show (-I : ℂ) = I⁻¹ by norm_num, inv_zpow, ← zpow_neg, show -(m₃ - m₄) = -m₃ + m₄ by ring]
  have hnorm_sq : intWeightNorm j m₃ * intWeightNorm j m₃ =
      (((j + m₃).toNat ! * (j - m₃).toNat ! : ℕ) : ℂ) := by
    rw [intWeightNorm_def]
    simp only [hm₃, and_self, ↓reduceDIte, weightNorm_def, ← ofReal_mul]
    rw [Real.mul_self_sqrt (Nat.cast_nonneg _), ofReal_natCast,
      show 2 * j - (j - m₃).toNat = (j + m₃).toNat by omega]
  have hnorm_ne : intWeightNorm j m₃ ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hnorm_sq
    exact Nat.cast_ne_zero.mpr (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)).ne'
      hnorm_sq.symm
  rw [hinv_u, wignerD_inv hsc hwm₃ hwm₄, u2OneParam_one_three_pi_div_two_eq_u2Euler,
    wignerD_u2Euler hsc hwm₄ hwm₃,
    wignerSmallD_eq_jacobiPoly_zpow ⟨2 * j, by push_cast; ring⟩ hwm₄ hwm₃ hs_ne hc_ne,
    hsin, hcos, hcos0, hf_sub, hf_add, hf_jm₃p, hf_jm₃m, hf_jm₄m, hpow2]
  simp only [ofReal_zero, mul_zero, Complex.exp_zero, mul_one, star_mul', hphase]
  have hreal1 : star (wignerNormC (j : ℚ) (m₄ : ℚ) : ℂ) = intWeightNorm j m₄ := by
    rw [Complex.star_def, conj_ofReal, wignerNormC_intCast_eq hm₄]
  have hreal2 : star (wignerNormC (j : ℚ) (m₃ : ℚ) : ℂ) = intWeightNorm j m₃ := by
    rw [Complex.star_def, conj_ofReal, wignerNormC_intCast_eq hm₃]
  have h2pow : (((2 : ℝ) ^ (-m₄) : ℝ) : ℂ) = (2 : ℂ) ^ (-((m₄ : ℤ) : ℂ)) := by
    rw [ofReal_zpow, ofReal_ofNat, show -((m₄ : ℤ) : ℂ) = ((-m₄ : ℤ) : ℂ) by push_cast; rfl,
      cpow_intCast]
  rw [hreal1, hreal2, Complex.star_def, conj_ofReal, ofReal_mul, ofReal_div, ofReal_natCast,
    h2pow, hjac, ← hnorm_sq, intChangeM_eq_jacobiPoly_eval_zero hm₃ hm₄]
  field_simp [hnorm_ne]

/-- **Integer-spin Wigner–Jacobi bridge for $N^j_{m_5,m_2}$** (, `Sp4.tex`
lines 1210–1214): $W^{(j,n)}_{m_5,m_2}(e^{\frac{3\pi}{2}\gamma_1})$ coincides with `intChangeN`. -/
theorem wignerD_three_pi_div_two_eq_intChangeN {j : ℕ} (n : ℤ) {m₅ m₂ : ℤ}
    (hm₅ : -(j : ℤ) ≤ m₅ ∧ m₅ ≤ j) (hm₂ : -(j : ℤ) ≤ m₂ ∧ m₂ ≤ j) :
    wignerD (j : ℚ) (n : ℚ) (m₅ : ℚ) (m₂ : ℚ) (u2OneParam 1 (3 * Real.pi / 2)) =
      intChangeN j m₅ m₂ := by
  have hsc := isSpinCharge_intCast j n
  have hwm₂ := isWeight_intCast hm₂
  have hright : ∀ m₃ ∈ Icc (-(j : ℤ)) j,
      ∑ m₄ ∈ Icc (-(j : ℤ)) j,
        intChangeM j m₃ m₄ *
          wignerD (j : ℚ) (n : ℚ) (m₄ : ℚ) (m₂ : ℚ) (u2OneParam 1 (3 * Real.pi / 2)) =
        if m₃ = m₂ then 1 else 0 := fun m₃ hm₃_mem ↦ by
    have hm₃ := Finset.mem_Icc.mp hm₃_mem
    have h := ratChangeM_mul_N hsc (isWeight_intCast hm₃) hwm₂
    rw [weightFinset_natCast_sum] at h
    have hcast : ((m₃ : ℚ) = (m₂ : ℚ)) ↔ m₃ = m₂ := Rat.intCast_inj
    simp only [hcast] at h
    rw [← h]
    refine Finset.sum_congr rfl fun m₄ hm₄_mem ↦ ?_
    rw [ratChangeM_def, wignerD_neg_three_pi_div_two_eq_intChangeM n hm₃
      (Finset.mem_Icc.mp hm₄_mem), ratChangeN_def]
  calc wignerD (j : ℚ) (n : ℚ) (m₅ : ℚ) (m₂ : ℚ) (u2OneParam 1 (3 * Real.pi / 2))
      = ∑ m₄ ∈ Icc (-(j : ℤ)) j,
          (if m₅ = m₄ then 1 else 0) *
            wignerD (j : ℚ) (n : ℚ) (m₄ : ℚ) (m₂ : ℚ) (u2OneParam 1 (3 * Real.pi / 2)) := by
          simp_rw [ite_mul, one_mul, zero_mul]
          rw [Finset.sum_ite_eq, ite_true_eq (Finset.mem_Icc.mpr hm₅)]
    _ = ∑ m₄ ∈ Icc (-(j : ℤ)) j,
          (∑ m₃ ∈ Icc (-(j : ℤ)) j, intChangeN j m₅ m₃ * intChangeM j m₃ m₄) *
            wignerD (j : ℚ) (n : ℚ) (m₄ : ℚ) (m₂ : ℚ) (u2OneParam 1 (3 * Real.pi / 2)) := by
          refine Finset.sum_congr rfl fun m₄ hm₄_mem ↦ ?_
          rw [intChangeN_mul_M hm₅ (Finset.mem_Icc.mp hm₄_mem)]
    _ = ∑ m₃ ∈ Icc (-(j : ℤ)) j, intChangeN j m₅ m₃ *
          ∑ m₄ ∈ Icc (-(j : ℤ)) j, intChangeM j m₃ m₄ *
            wignerD (j : ℚ) (n : ℚ) (m₄ : ℚ) (m₂ : ℚ) (u2OneParam 1 (3 * Real.pi / 2)) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
          exact Finset.sum_comm
    _ = ∑ m₃ ∈ Icc (-(j : ℤ)) j, intChangeN j m₅ m₃ * (if m₃ = m₂ then 1 else 0) :=
          Finset.sum_congr rfl fun m₃ hm₃ ↦ by rw [hright m₃ hm₃]
    _ = intChangeN j m₅ m₂ := by
          simp_rw [mul_ite, mul_one, mul_zero]
          rw [Finset.sum_ite_eq', ite_true_eq (Finset.mem_Icc.mpr hm₂)]

end ChangeOfBasisWigner

/-! ### 2. Rank-One Knapp–Stein Integrals and Singular Integrals -/

section RankOneSingularIntegrals

/-- General half-integer simple intertwining matrix entry $S^{j,n}_{m_3,m_2}(z)$
(Proposition 6.1, `Sp4.tex` line 1061). -/
def intertwiningS (j n m₃ m₂ : ℚ) (z : ℂ) : ℂ :=
  ∑ m₄ ∈ weightFinset j,
    ratChangeM j n m₃ m₄ * ratChangeN j n m₄ m₂ * I ^ (-⌊2 * m₄⌋) * intertwiningQ z (m₄ : ℂ)

theorem intertwiningS_def (j n m₃ m₂ : ℚ) (z : ℂ) :
    intertwiningS j n m₃ m₂ z =
      ∑ m₄ ∈ weightFinset j,
        ratChangeM j n m₃ m₄ * ratChangeN j n m₄ m₂ * I ^ (-⌊2 * m₄⌋) *
          intertwiningQ z (m₄ : ℂ) := (rfl)

/-- General half-integer simple intertwining diagonal factor $T^n_{m_2}(z)$
(Proposition 6.1, `Sp4.tex` line 1062). -/
def ratIntertwiningT (n m₂ : ℚ) (z : ℂ) : ℂ :=
  I ^ ⌊-n + m₂⌋ * intertwiningQ z (((m₂ - n : ℚ) : ℂ) / 2)

theorem ratIntertwiningT_def (n m₂ : ℚ) (z : ℂ) :
    ratIntertwiningT n m₂ z = I ^ ⌊-n + m₂⌋ * intertwiningQ z (((m₂ - n : ℚ) : ℂ) / 2) := (rfl)

/-- Agreement of `intertwiningS` with `intIntertwiningS` for integer spin-charge. -/
theorem intertwiningS_intCast {j : ℕ} (n : ℤ) {m₃ m₂ : ℤ}
    (hm₃ : -(j : ℤ) ≤ m₃ ∧ m₃ ≤ j) (hm₂ : -(j : ℤ) ≤ m₂ ∧ m₂ ≤ j) (z : ℂ) :
    intertwiningS (j : ℚ) (n : ℚ) (m₃ : ℚ) (m₂ : ℚ) z = intIntertwiningS j m₃ m₂ z := by
  rw [intertwiningS_def, weightFinset_natCast_sum, intIntertwiningS_def]
  refine Finset.sum_congr rfl fun m₄ hm₄_mem ↦ ?_
  have hm₄ := Finset.mem_Icc.mp hm₄_mem
  have hf : -⌊(2 : ℚ) * (m₄ : ℚ)⌋ = -2 * m₄ := by
    rw [show (2 : ℚ) * (m₄ : ℚ) = ((2 * m₄ : ℤ) : ℚ) by push_cast; ring, Int.floor_intCast]
    ring
  have hi2 : I ^ (-2 * m₄) = (-1 : ℂ) ^ m₄ := by
    rw [zpow_mul, show (I : ℂ) ^ (-2 : ℤ) = -1 by norm_num]
  rw [ratChangeM_def, wignerD_neg_three_pi_div_two_eq_intChangeM n hm₃ hm₄,
    ratChangeN_def, wignerD_three_pi_div_two_eq_intChangeN n hm₄ hm₂, hf, hi2]
  push_cast; rfl

/-- Agreement of `ratIntertwiningT` with `intertwiningT` for integer spin-charge. -/
theorem ratIntertwiningT_intCast (n m₂ : ℤ) (z : ℂ) :
    ratIntertwiningT (n : ℚ) (m₂ : ℚ) z = intertwiningT n m₂ z := by
  rw [ratIntertwiningT_def, intertwiningT_def,
    show -(n : ℚ) + (m₂ : ℚ) = ((-n + m₂ : ℤ) : ℚ) by push_cast; rfl, Int.floor_intCast]
  push_cast; rfl

/-- Pointwise rank-one Knapp–Stein integral along $\bar N \cap w_{\alpha_i}^{-1} N_0 w_{\alpha_i}$
(`Sp4.tex` line 1087): $A(w_{\alpha_i}) f(g) = \int_{-\infty}^\infty f(g w_{\alpha_i}
\Phi_{\alpha_i}(\chi_-(t)))\,dt$. -/
def rankOneIntertwiningFun (i : Fin 2) (f : Matrix.symplecticGroup (Fin 2) ℝ → ℂ)
    (g : Matrix.symplecticGroup (Fin 2) ℝ) : ℂ :=
  ∫ t : ℝ, f (g * (if i = 0 then wAlpha1 else wAlpha2) * PhiSl2 i (sl2ChiNeg t))

theorem rankOneIntertwiningFun_def (i : Fin 2) (f : Matrix.symplecticGroup (Fin 2) ℝ → ℂ)
    (g : Matrix.symplecticGroup (Fin 2) ℝ) :
    rankOneIntertwiningFun i f g =
      ∫ t : ℝ, f (g * (if i = 0 then wAlpha1 else wAlpha2) * PhiSl2 i (sl2ChiNeg t)) := (rfl)

private lemma wAlpha1U2_mul_u2OneParam_two (t : ℝ) :
    wAlpha1U2 * u2OneParam 2 (-2 * Real.arctan t) =
      u2Euler 0 0 (-Real.pi - 2 * (-Real.arctan t)) 0 := by
  have hw1 : wAlpha1U2 = u2OneParam 2 Real.pi := by
    apply Subtype.ext
    rw [u2OneParam_two_coe]
    ext a b; fin_cases a <;> fin_cases b <;> simp
  rw [hw1, ← u2OneParam_add, u2Euler_def]
  simp only [neg_zero, u2OneParam_zero, one_mul, mul_one]
  congr 1; ring

private lemma wAlpha2U2_mul_u2OneParam_zero_three (t : ℝ) :
    wAlpha2U2 * (u2OneParam 0 (-Real.arctan t) * u2OneParam 3 (Real.arctan t)) =
      u2Euler (-Real.pi / 2 - (-Real.arctan t)) (Real.pi / 2 + (-Real.arctan t)) 0 0 := by
  have hw2 : wAlpha2U2 = u2OneParam 0 (Real.pi / 2) * u2OneParam 3 (-Real.pi / 2) := by
    have hep : cexp (I * ((Real.pi / 2 : ℝ) : ℂ) / 2 + I * ((Real.pi / 2 : ℝ) : ℂ) / 2) = I := by
      rw [show I * ((Real.pi / 2 : ℝ) : ℂ) / 2 + I * ((Real.pi / 2 : ℝ) : ℂ) / 2 =
        I * (Real.pi / 2 : ℂ) * ((1 : ℤ) : ℂ) by push_cast; ring, cexp_pi_div_two_mul_int,
        zpow_one]
    apply Subtype.ext
    rw [coe_wAlpha2U2, Submonoid.coe_mul, u2OneParam_zero_coe, u2OneParam_three_coe]
    ext a b; fin_cases a <;> fin_cases b
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.diagonal_apply_eq, Matrix.cons_val_zero,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_one, mul_zero,
        add_zero, ← Complex.exp_add]
      symm
      convert Complex.exp_zero using 2; push_cast; ring
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp only [Fin.mk_one, Fin.isValue, Matrix.diagonal_apply_eq, Matrix.cons_val_one,
        Matrix.cons_val_zero, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, zero_mul,
        zero_add, ← Complex.exp_add]
      rw [show I * ((Real.pi / 2 : ℝ) : ℂ) / 2 + -(I * ((-Real.pi / 2 : ℝ) : ℂ) / 2) =
        I * ((Real.pi / 2 : ℝ) : ℂ) / 2 + I * ((Real.pi / 2 : ℝ) : ℂ) / 2 by push_cast; ring, hep]
  have hcomm : ∀ a b : ℝ, u2OneParam 3 a * u2OneParam 0 b = u2OneParam 0 b * u2OneParam 3 a := by
    intro a b; apply Subtype.ext
    simp only [Submonoid.coe_mul, u2OneParam_zero_coe, u2OneParam_three_coe]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  rw [hw2, mul_assoc (u2OneParam 0 (Real.pi / 2)), ← mul_assoc (u2OneParam 3 (-Real.pi / 2)),
    hcomm (-Real.pi / 2) (-Real.arctan t), mul_assoc (u2OneParam 0 (-Real.arctan t)),
    ← mul_assoc (u2OneParam 0 (Real.pi / 2)), ← u2OneParam_add, ← u2OneParam_add,
    u2Euler_def]
  simp only [neg_zero, u2OneParam_zero, mul_one]
  congr 2 <;> ring

private lemma torusPow_inv_alpha1 (lam : ℂ × ℂ) (t : ℝ) :
    let r : ℝ := Real.sqrt (1 + t ^ 2)
    let hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
    (((sp4TorusPow (lam + sp4Rho)
      ⟨sp4A0Elem hr (inv_pos.mpr hr),
        mem_sp4SplitTorusA0_iff _ |>.mpr ⟨r, r⁻¹, hr, inv_pos.mpr hr, rfl⟩⟩)⁻¹ : ℂˣ) : ℂ) =
      ((1 + t ^ 2 : ℝ) : ℂ) ^ (-((lam.1 - lam.2 + 1) / 2)) := by
  intro r hr
  have h1t : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have hr_ne : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  have hri_ne : ((r⁻¹ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (inv_pos.mpr hr).ne'
  have h1t_ne : ((1 + t ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr h1t.ne'
  rw [sp4Rho_eq, Units.val_inv_eq_inv_val, sp4TorusPow_sp4A0Elem, cpow_def_of_ne_zero hr_ne,
    cpow_def_of_ne_zero hri_ne, cpow_def_of_ne_zero h1t_ne, ← Complex.exp_add, ← Complex.exp_neg,
    ← ofReal_log hr.le, ← ofReal_log (inv_pos.mpr hr).le, ← ofReal_log h1t.le,
    Real.log_inv, Real.log_sqrt h1t.le]
  congr 1; simp only [Prod.fst_add, Prod.snd_add]; push_cast; ring

private lemma torusPow_inv_alpha2 (lam : ℂ × ℂ) (t : ℝ) :
    let r : ℝ := Real.sqrt (1 + t ^ 2)
    let hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
    (((sp4TorusPow (lam + sp4Rho)
      ⟨sp4A0Elem one_pos hr,
        mem_sp4SplitTorusA0_iff _ |>.mpr ⟨1, r, one_pos, hr, rfl⟩⟩)⁻¹ : ℂˣ) : ℂ) =
      ((1 + t ^ 2 : ℝ) : ℂ) ^ (-((lam.2 + 1) / 2)) := by
  intro r hr
  have h1t : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have hr_ne : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  have h1t_ne : ((1 + t ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr h1t.ne'
  rw [sp4Rho_eq, Units.val_inv_eq_inv_val, sp4TorusPow_sp4A0Elem, ofReal_one, one_cpow, one_mul,
    cpow_def_of_ne_zero hr_ne, cpow_def_of_ne_zero h1t_ne, ← Complex.exp_neg,
    ← ofReal_log hr.le, ← ofReal_log h1t.le, Real.log_sqrt h1t.le]
  congr 1; simp only [Prod.snd_add]; push_cast; ring

/-- **Iwasawa integrand reduction for $w_{\alpha_1}$** (`Sp4.tex` lines 1093–1100): for any
$f \in I_{P_0}(\chi_{\delta,\lambda})$ and $u \in U(2)$,
$f(\mathrm{embedK}(u)\,w_{\alpha_1}\,\chi_{-\alpha_1}(t)) = (1+t^2)^{-(\lambda_1-\lambda_2+1)/2}
f(\mathrm{embedK}(u \cdot \mathrm{u2Euler}(0, 0, -\pi - 2\theta(t), 0)))$. -/
theorem rankOneIntertwining_integrand_alpha1 {δ : ZMod 2 × ZMod 2} {lam : ℂ × ℂ}
    (f : principalSeriesSpace δ lam) (u : Matrix.unitaryGroup (Fin 2) ℂ) (t : ℝ) :
    f.1 (embedK u * wAlpha1 * PhiSl2 0 (sl2ChiNeg t)) =
      ((1 + t ^ 2 : ℝ) : ℂ) ^ (-((lam.1 - lam.2 + 1) / 2)) *
        f.1 (embedK (u * u2Euler 0 0 (-Real.pi - 2 * (-Real.arctan t)) 0)) := by
  let r : ℝ := Real.sqrt (1 + t ^ 2)
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have ha_eq : PhiSl2 0 (sl2CartanH r hr.ne') = sp4A0Elem hr (inv_pos.mpr hr) := by
    apply Subtype.ext
    rw [(PhiSl2_generators 0 hr.ne').2.2.1, coe_sp4A0Elem_eq]
    ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;> simp
  have hn_eq : PhiSl2 0 (sl2ChiPos (t / (1 + t ^ 2))) = sp4N0Elem (t / (1 + t ^ 2)) 0 0 0 := by
    apply Subtype.ext
    rw [(PhiSl2_generators (t / (1 + t ^ 2)) one_ne_zero).1, coe_sp4N0Elem_eq]
    ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;> simp
  let aA : sp4SplitTorusA0 :=
    ⟨sp4A0Elem hr (inv_pos.mpr hr),
      mem_sp4SplitTorusA0_iff _ |>.mpr ⟨r, r⁻¹, hr, inv_pos.mpr hr, rfl⟩⟩
  let nN : sp4UnipotentN0 :=
    ⟨sp4N0Elem (t / (1 + t ^ 2)) 0 0 0,
      mem_sp4UnipotentN0_iff _ |>.mpr ⟨t / (1 + t ^ 2), 0, 0, 0, rfl⟩⟩
  have hprod : embedK u * wAlpha1 * PhiSl2 0 (sl2ChiNeg t) =
      embedK (u * u2Euler 0 0 (-Real.pi - 2 * (-Real.arctan t)) 0) * aA * nN := by
    rw [PhiSl2_iwasawa_chiNeg 0 t, kappaAlpha1_eq_embedK, ha_eq, hn_eq, ← embedK_wAlpha1U2,
      ← wAlpha1U2_mul_u2OneParam_two]
    simp [aA, nN, map_mul, mul_assoc]
  rw [hprod]
  have hf := mem_principalSeriesSpace_iff.mp f.2
    (embedK (u * u2Euler 0 0 (-Real.pi - 2 * (-Real.arctan t)) 0)) 1 aA nN
  simp only [OneMemClass.coe_one, mul_one, sp4PrincipalChar_def, map_one, one_mul] at hf
  rw [hf, torusPow_inv_alpha1 lam t]

/-- **Iwasawa integrand reduction for $w_{\alpha_2}$** (`Sp4.tex` lines 1093–1103): for any
$f \in I_{P_0}(\chi_{\delta,\lambda})$ and $u \in U(2)$,
$f(\mathrm{embedK}(u)\,w_{\alpha_2}\,\chi_{-\alpha_2}(t)) = (1+t^2)^{-(\lambda_2+1)/2}
f(\mathrm{embedK}(u \cdot \mathrm{u2Euler}(-\frac{\pi}{2}-\theta(t),
\frac{\pi}{2}+\theta(t), 0, 0)))$. -/
theorem rankOneIntertwining_integrand_alpha2 {δ : ZMod 2 × ZMod 2} {lam : ℂ × ℂ}
    (f : principalSeriesSpace δ lam) (u : Matrix.unitaryGroup (Fin 2) ℂ) (t : ℝ) :
    f.1 (embedK u * wAlpha2 * PhiSl2 1 (sl2ChiNeg t)) =
      ((1 + t ^ 2 : ℝ) : ℂ) ^ (-((lam.2 + 1) / 2)) *
        f.1 (embedK (u * u2Euler (-Real.pi / 2 - (-Real.arctan t))
          (Real.pi / 2 + (-Real.arctan t)) 0 0)) := by
  let r : ℝ := Real.sqrt (1 + t ^ 2)
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have ha_eq : PhiSl2 1 (sl2CartanH r hr.ne') = sp4A0Elem one_pos hr := by
    apply Subtype.ext
    rw [(PhiSl2_generators 0 hr.ne').2.2.2.2.2.2.1, coe_sp4A0Elem_eq]
    ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;> simp
  have hn_eq : PhiSl2 1 (sl2ChiPos (t / (1 + t ^ 2))) = sp4N0Elem 0 (t / (1 + t ^ 2)) 0 0 := by
    apply Subtype.ext
    rw [(PhiSl2_generators (t / (1 + t ^ 2)) one_ne_zero).2.2.2.2.1, coe_sp4N0Elem_eq]
    ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;> simp
  let aA : sp4SplitTorusA0 :=
    ⟨sp4A0Elem one_pos hr, mem_sp4SplitTorusA0_iff _ |>.mpr ⟨1, r, one_pos, hr, rfl⟩⟩
  let nN : sp4UnipotentN0 :=
    ⟨sp4N0Elem 0 (t / (1 + t ^ 2)) 0 0,
      mem_sp4UnipotentN0_iff _ |>.mpr ⟨0, t / (1 + t ^ 2), 0, 0, rfl⟩⟩
  have hprod : embedK u * wAlpha2 * PhiSl2 1 (sl2ChiNeg t) =
      embedK (u * u2Euler (-Real.pi / 2 - (-Real.arctan t))
        (Real.pi / 2 + (-Real.arctan t)) 0 0) * aA * nN := by
    rw [PhiSl2_iwasawa_chiNeg 1 t, kappaAlpha2_eq_embedK, ha_eq, hn_eq, ← embedK_wAlpha2U2,
      ← wAlpha2U2_mul_u2OneParam_zero_three]
    simp [aA, nN, map_mul, mul_assoc]
  rw [hprod]
  have hf := mem_principalSeriesSpace_iff.mp f.2
    (embedK (u * u2Euler (-Real.pi / 2 - (-Real.arctan t))
      (Real.pi / 2 + (-Real.arctan t)) 0 0)) 1 aA nN
  simp only [OneMemClass.coe_one, mul_one, sp4PrincipalChar_def, map_one, one_mul] at hf
  rw [hf, torusPow_inv_alpha2 lam t]

private lemma log_one_add_I_mul (t : ℝ) :
    Complex.log (1 + I * (t : ℂ)) =
      (Real.log (1 + t ^ 2) : ℂ) / 2 + I * (Real.arctan t : ℂ) := by
  have h1t : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have hrsq : (0 : ℝ) < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr h1t
  have hexp : cexp ((Real.log (1 + t ^ 2) : ℂ) / 2 + I * (Real.arctan t : ℂ)) =
      1 + I * (t : ℂ) := by
    rw [Complex.exp_add, show (Real.log (1 + t ^ 2) : ℂ) / 2 =
        (Real.log (Real.sqrt (1 + t ^ 2)) : ℂ) by rw [Real.log_sqrt h1t.le]; push_cast; rfl,
      ← ofReal_exp, Real.exp_log hrsq, show I * (Real.arctan t : ℂ) =
        (Real.arctan t : ℂ) * I by ring, Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin,
      Real.cos_arctan, Real.sin_arctan]
    have hne : (Real.sqrt (1 + t ^ 2) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hrsq.ne'
    push_cast
    field_simp [hne]
  have him : ((Real.log (1 + t ^ 2) : ℂ) / 2 + I * (Real.arctan t : ℂ)).im = Real.arctan t := by
    simp
  rw [← hexp]
  refine Complex.log_exp ?_ ?_
  · rw [him]; linarith [Real.neg_pi_div_two_lt_arctan t, Real.pi_pos]
  · rw [him]; linarith [Real.arctan_lt_pi_div_two t, Real.pi_pos]

private lemma one_add_sq_cpow_mul_cexp_arctan (z ν : ℂ) (t : ℝ) :
    ((1 + t ^ 2 : ℝ) : ℂ) ^ (-z) * cexp (2 * I * ν * (Real.arctan t : ℂ)) =
      (1 - I * (t : ℂ)) ^ (-z - ν) * (1 + I * (t : ℂ)) ^ (-z + ν) := by
  have h1t : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have hp_ne : 1 + I * (t : ℂ) ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp at this
  have hm_eq : 1 - I * (t : ℂ) = 1 + I * ((-t : ℝ) : ℂ) := by push_cast; ring
  have hm_ne : 1 - I * (t : ℂ) ≠ 0 := by
    rw [hm_eq]; intro h; have := congrArg Complex.re h; simp at this
  have hlog_m : Complex.log (1 - I * (t : ℂ)) =
      (Real.log (1 + t ^ 2) : ℂ) / 2 - I * (Real.arctan t : ℂ) := by
    rw [hm_eq, log_one_add_I_mul (-t), neg_sq, Real.arctan_neg, ofReal_neg]; ring
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr h1t.ne'), cpow_def_of_ne_zero hm_ne,
    cpow_def_of_ne_zero hp_ne, ← ofReal_log h1t.le, log_one_add_I_mul, hlog_m,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1; ring

/-- **First singular integral (, `Sp4.tex` line 1266)**: for $\mathrm{Re}(z) > 1/2$,
$\int_{-\infty}^\infty (1+t^2)^{-z} W^{(j,n)}_{m_4,m_5}(0, -\pi - 2\theta(t), 0, 0)\,dt =
\ii^{-2m_4} Q(z, m_4)\,\delta_{m_4,m_5}$. -/
theorem singularIntegral_alpha1 {j n m₄ m₅ : ℚ} (hsc : IsSpinCharge j n)
    (hm₄ : IsWeight j m₄) (hm₅ : IsWeight j m₅) {z : ℂ} (hz : 1 / 2 < z.re) :
    (∫ t : ℝ, ((1 + t ^ 2 : ℝ) : ℂ) ^ (-z) *
        wignerD j n m₄ m₅ (u2Euler 0 (-Real.pi - 2 * (-Real.arctan t)) 0 0)) =
      if m₄ = m₅ then I ^ (-⌊2 * m₄⌋) * intertwiningQ z (m₄ : ℂ) else 0 := by
  obtain ⟨⟨d, hj⟩, _⟩ := (isSpinCharge_iff j n).mp hsc
  obtain ⟨_, _, p, hjm₄⟩ := (isWeight_iff j m₄).mp hm₄
  have h2m : 2 * m₄ = (((d : ℤ) - 2 * (p : ℤ) : ℤ) : ℚ) := by push_cast; linarith
  have hf2m : ⌊2 * m₄⌋ = (d : ℤ) - 2 * (p : ℤ) := by rw [h2m, Int.floor_intCast]
  have hc2m : 2 * (m₄ : ℂ) = ((⌊2 * m₄⌋ : ℤ) : ℂ) := by
    rw [hf2m]; exact_mod_cast h2m
  have hcongr : ∀ t : ℝ,
      ((1 + t ^ 2 : ℝ) : ℂ) ^ (-z) *
          wignerD j n m₄ m₅ (u2Euler 0 (-Real.pi - 2 * (-Real.arctan t)) 0 0) =
        if m₄ = m₅ then
          I ^ (-⌊2 * m₄⌋) * ((1 - I * (t : ℂ)) ^ (-z - (m₄ : ℂ)) *
            (1 + I * (t : ℂ)) ^ (-z + (m₄ : ℂ)))
        else 0 := fun t ↦ by
    rw [wignerD_u2Euler_theta_zero hsc hm₄ hm₅]
    split_ifs with hm
    · have hexp : cexp (I * (n : ℂ) * (0 : ℝ) +
          I * (m₄ : ℂ) * ((-Real.pi - 2 * (-Real.arctan t) : ℝ) : ℂ)) =
          I ^ (-⌊2 * m₄⌋) * cexp (2 * I * (m₄ : ℂ) * (Real.arctan t : ℂ)) := by
        rw [show I * (n : ℂ) * (0 : ℝ) +
            I * (m₄ : ℂ) * ((-Real.pi - 2 * (-Real.arctan t) : ℝ) : ℂ) =
            I * (Real.pi / 2 : ℂ) * ((-⌊2 * m₄⌋ : ℤ) : ℂ) +
              2 * I * (m₄ : ℂ) * (Real.arctan t : ℂ) by
          push_cast; linear_combination -(I * (Real.pi / 2 : ℂ)) * hc2m]
        rw [Complex.exp_add, cexp_pi_div_two_mul_int]
      rw [hexp, ← mul_assoc, mul_comm (((1 + t ^ 2 : ℝ) : ℂ) ^ (-z)), mul_assoc,
        one_add_sq_cpow_mul_cexp_arctan]
    · simp
  simp_rw [hcongr]
  split_ifs with hm
  · rw [MeasureTheory.integral_const_mul, Complex.integral_cauchyBetaKernel hz,
      Complex.cauchyBetaKernel_def, ← intertwiningQ_def]
  · simp

/-- Lebesgue integrability of the `singularIntegral_alpha1` integrand for $\mathrm{Re}(z) > 1/2$. -/
theorem integrable_singularIntegral_alpha1 {j n m₄ m₅ : ℚ} (hsc : IsSpinCharge j n)
    (hm₄ : IsWeight j m₄) (hm₅ : IsWeight j m₅) {z : ℂ} (hz : 1 / 2 < z.re) :
    Integrable (fun t : ℝ ↦ ((1 + t ^ 2 : ℝ) : ℂ) ^ (-z) *
      wignerD j n m₄ m₅ (u2Euler 0 (-Real.pi - 2 * (-Real.arctan t)) 0 0)) := by
  obtain ⟨⟨d, hj⟩, _⟩ := (isSpinCharge_iff j n).mp hsc
  obtain ⟨_, _, p, hjm₄⟩ := (isWeight_iff j m₄).mp hm₄
  have h2m : 2 * m₄ = (((d : ℤ) - 2 * (p : ℤ) : ℤ) : ℚ) := by push_cast; linarith
  have hc2m : 2 * (m₄ : ℂ) = ((⌊2 * m₄⌋ : ℤ) : ℂ) := by
    rw [h2m, Int.floor_intCast]; exact_mod_cast h2m
  by_cases hm : m₄ = m₅
  · refine ((Complex.integrable_cauchyBetaKernel (ν := (m₄ : ℂ)) hz).const_mul
      (I ^ (-⌊2 * m₄⌋))).congr (.of_forall fun t ↦ ?_)
    dsimp only
    rw [wignerD_u2Euler_theta_zero hsc hm₄ hm₅, ite_true_eq hm,
      show I * (n : ℂ) * (0 : ℝ) +
          I * (m₄ : ℂ) * ((-Real.pi - 2 * (-Real.arctan t) : ℝ) : ℂ) =
          I * (Real.pi / 2 : ℂ) * ((-⌊2 * m₄⌋ : ℤ) : ℂ) +
            2 * I * (m₄ : ℂ) * (Real.arctan t : ℂ) by
        push_cast; linear_combination -(I * (Real.pi / 2 : ℂ)) * hc2m,
      Complex.exp_add, cexp_pi_div_two_mul_int, ← one_add_sq_cpow_mul_cexp_arctan]
    ring
  · refine integrable_zero _ _ _ |>.congr (.of_forall fun t ↦ ?_)
    dsimp only
    rw [Pi.zero_apply, wignerD_u2Euler_theta_zero hsc hm₄ hm₅, ite_false_eq hm, mul_zero]

/-- **Second singular integral (, `Sp4.tex` line 1268)**: for $\mathrm{Re}(z) > 1/2$,
$\int_{-\infty}^\infty (1+t^2)^{-z} W^{(j,n)}_{m_3,m_2}(-\frac{\pi}{2}-\theta(t),
\frac{\pi}{2}+\theta(t), 0, 0)\,dt = T^n_{m_2}(z)\,\delta_{m_3,m_2}$. -/
theorem singularIntegral_alpha2 {j n m₃ m₂ : ℚ} (hsc : IsSpinCharge j n)
    (hm₃ : IsWeight j m₃) (hm₂ : IsWeight j m₂) {z : ℂ} (hz : 1 / 2 < z.re) :
    (∫ t : ℝ, ((1 + t ^ 2 : ℝ) : ℂ) ^ (-z) *
        wignerD j n m₃ m₂ (u2Euler (-Real.pi / 2 - (-Real.arctan t))
          (Real.pi / 2 + (-Real.arctan t)) 0 0)) =
      if m₃ = m₂ then ratIntertwiningT n m₂ z else 0 := by
  obtain ⟨⟨d, hj⟩, ⟨s, hn⟩⟩ := (isSpinCharge_iff j n).mp hsc
  obtain ⟨_, _, p, hjm₂⟩ := (isWeight_iff j m₂).mp hm₂
  have hnm : -n + m₂ = (((d : ℤ) - s - p : ℤ) : ℚ) := by push_cast; linarith
  have hcnm : -(n : ℂ) + (m₂ : ℂ) = ((⌊-n + m₂⌋ : ℤ) : ℂ) := by
    rw [hnm, Int.floor_intCast]; exact_mod_cast hnm
  have hcongr : ∀ t : ℝ,
      ((1 + t ^ 2 : ℝ) : ℂ) ^ (-z) *
          wignerD j n m₃ m₂ (u2Euler (-Real.pi / 2 - (-Real.arctan t))
            (Real.pi / 2 + (-Real.arctan t)) 0 0) =
        if m₃ = m₂ then
          I ^ ⌊-n + m₂⌋ * ((1 - I * (t : ℂ)) ^ (-z - (((n - m₂ : ℚ) : ℂ) / 2)) *
            (1 + I * (t : ℂ)) ^ (-z + (((n - m₂ : ℚ) : ℂ) / 2)))
        else 0 := fun t ↦ by
    rw [wignerD_u2Euler_theta_zero hsc hm₃ hm₂]
    split_ifs with hm
    · subst hm
      have hexp : cexp (I * (n : ℂ) * ((-Real.pi / 2 - (-Real.arctan t) : ℝ) : ℂ) +
          I * (m₃ : ℂ) * ((Real.pi / 2 + (-Real.arctan t) : ℝ) : ℂ)) =
          I ^ ⌊-n + m₃⌋ * cexp (2 * I * (((n - m₃ : ℚ) : ℂ) / 2) * (Real.arctan t : ℂ)) := by
        rw [show I * (n : ℂ) * ((-Real.pi / 2 - (-Real.arctan t) : ℝ) : ℂ) +
            I * (m₃ : ℂ) * ((Real.pi / 2 + (-Real.arctan t) : ℝ) : ℂ) =
            I * (Real.pi / 2 : ℂ) * ((⌊-n + m₃⌋ : ℤ) : ℂ) +
              2 * I * (((n - m₃ : ℚ) : ℂ) / 2) * (Real.arctan t : ℂ) by
          push_cast; linear_combination (I * (Real.pi / 2 : ℂ)) * hcnm]
        rw [Complex.exp_add, cexp_pi_div_two_mul_int]
      rw [hexp, ← mul_assoc, mul_comm (((1 + t ^ 2 : ℝ) : ℂ) ^ (-z)), mul_assoc,
        one_add_sq_cpow_mul_cexp_arctan]
    · simp
  simp_rw [hcongr]
  split_ifs with hm
  · rw [MeasureTheory.integral_const_mul, Complex.integral_cauchyBetaKernel hz,
      ratIntertwiningT_def, Complex.cauchyBetaKernel_def, ← intertwiningQ_def,
      show (((n - m₂ : ℚ) : ℂ) / 2) = -(((m₂ - n : ℚ) : ℂ) / 2) by push_cast; ring,
      intertwiningQ_neg]
  · simp

/-- Lebesgue integrability of the `singularIntegral_alpha2` integrand for $\mathrm{Re}(z) > 1/2$. -/
theorem integrable_singularIntegral_alpha2 {j n m₃ m₂ : ℚ} (hsc : IsSpinCharge j n)
    (hm₃ : IsWeight j m₃) (hm₂ : IsWeight j m₂) {z : ℂ} (hz : 1 / 2 < z.re) :
    Integrable (fun t : ℝ ↦ ((1 + t ^ 2 : ℝ) : ℂ) ^ (-z) *
      wignerD j n m₃ m₂ (u2Euler (-Real.pi / 2 - (-Real.arctan t))
        (Real.pi / 2 + (-Real.arctan t)) 0 0)) := by
  obtain ⟨⟨d, hj⟩, ⟨s, hn⟩⟩ := (isSpinCharge_iff j n).mp hsc
  obtain ⟨_, _, p, hjm₂⟩ := (isWeight_iff j m₂).mp hm₂
  have hnm : -n + m₂ = (((d : ℤ) - s - p : ℤ) : ℚ) := by push_cast; linarith
  have hcnm : -(n : ℂ) + (m₂ : ℂ) = ((⌊-n + m₂⌋ : ℤ) : ℂ) := by
    rw [hnm, Int.floor_intCast]; exact_mod_cast hnm
  by_cases hm : m₃ = m₂
  · subst hm
    refine ((Complex.integrable_cauchyBetaKernel (ν := (((n - m₃ : ℚ) : ℂ) / 2)) hz).const_mul
      (I ^ ⌊-n + m₃⌋)).congr (.of_forall fun t ↦ ?_)
    dsimp only
    rw [wignerD_u2Euler_theta_zero hsc hm₃ hm₃, ite_true_eq rfl,
      show I * (n : ℂ) * ((-Real.pi / 2 - (-Real.arctan t) : ℝ) : ℂ) +
          I * (m₃ : ℂ) * ((Real.pi / 2 + (-Real.arctan t) : ℝ) : ℂ) =
          I * (Real.pi / 2 : ℂ) * ((⌊-n + m₃⌋ : ℤ) : ℂ) +
            2 * I * (((n - m₃ : ℚ) : ℂ) / 2) * (Real.arctan t : ℂ) by
        push_cast; linear_combination (I * (Real.pi / 2 : ℂ)) * hcnm,
      Complex.exp_add, cexp_pi_div_two_mul_int, ← one_add_sq_cpow_mul_cexp_arctan]
    ring
  · refine integrable_zero _ _ _ |>.congr (.of_forall fun t ↦ ?_)
    dsimp only
    rw [Pi.zero_apply, wignerD_u2Euler_theta_zero hsc hm₃ hm₂, ite_false_eq hm, mul_zero]

/-- **Euler-angle diagonalization (, `Sp4.tex` lines 1200–1215)**:
conjugation by $e^{\mp\frac{3\pi}{2}U_1}$ converts $U_2$-angle $-\pi - 2\theta(t)$ into $U_3$-angle
$-\pi - 2\theta(t)$. -/
theorem wignerD_diagonalize_alpha1 {j n m₃ m₂ : ℚ} (hsc : IsSpinCharge j n)
    (hm₃ : IsWeight j m₃) (hm₂ : IsWeight j m₂) (t : ℝ) :
    wignerD j n m₃ m₂ (u2Euler 0 0 (-Real.pi - 2 * (-Real.arctan t)) 0) =
      ∑ m₄ ∈ weightFinset j, ∑ m₅ ∈ weightFinset j,
        ratChangeM j n m₃ m₄ * ratChangeN j n m₅ m₂ *
          wignerD j n m₄ m₅ (u2Euler 0 (-Real.pi - 2 * (-Real.arctan t)) 0 0) := by
  obtain ⟨hj, _⟩ := (isSpinCharge_iff j n).mp hsc
  have heu : u2Euler 0 0 (-Real.pi - 2 * (-Real.arctan t)) 0 =
      u2OneParam 1 (-3 * Real.pi / 2) *
        u2Euler 0 (-Real.pi - 2 * (-Real.arctan t)) 0 0 *
        u2OneParam 1 (3 * Real.pi / 2) := by
    rw [u2Euler_def, u2Euler_def]
    simp only [neg_zero, u2OneParam_zero, one_mul, mul_one]
    rw [show -(-Real.pi - 2 * -Real.arctan t) = Real.pi + 2 * (-Real.arctan t) by ring]
    exact (u2_comm1_group (Real.pi + 2 * (-Real.arctan t))).symm
  rw [heu]
  calc wignerD j n m₃ m₂ _
      = ∑ m₅ ∈ weightFinset j, ∑ m₄ ∈ weightFinset j,
          ratChangeM j n m₃ m₄ * ratChangeN j n m₅ m₂ *
            wignerD j n m₄ m₅ (u2Euler 0 (-Real.pi - 2 * (-Real.arctan t)) 0 0) := by
          rw [wignerD_mul hsc hm₃ hm₂]
          refine Finset.sum_congr rfl fun m₅ hm₅_mem ↦ ?_
          have hm₅ : IsWeight j m₅ := (mem_weightFinset_iff hj).mp hm₅_mem
          rw [wignerD_mul hsc hm₃ hm₅, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m₄ _ ↦ ?_
          rw [ratChangeM_def, ratChangeN_def]; ring
    _ = ∑ m₄ ∈ weightFinset j, ∑ m₅ ∈ weightFinset j,
          ratChangeM j n m₃ m₄ * ratChangeN j n m₅ m₂ *
            wignerD j n m₄ m₅ (u2Euler 0 (-Real.pi - 2 * (-Real.arctan t)) 0 0) :=
          Finset.sum_comm

end RankOneSingularIntegrals

end Papers.arxiv_1909_01510

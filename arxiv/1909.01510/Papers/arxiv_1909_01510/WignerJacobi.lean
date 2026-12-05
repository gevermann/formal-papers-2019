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

public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_1909_01510.WignerD

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Module.Seminorm.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Matrix.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# Wigner–Jacobi Identity, Linear Independence, and $\mathfrak{u}(2)$ Regular Actions

This module formalizes Euler-angle surjectivity, the Wigner–Jacobi identity, linear independence
of Wigner $D$-functions on $U(2)$ (Section 4.2,
line 790), and the infinitesimal left and right regular $\mathfrak{u}(2)_{\mathbb{C}}$ actions
(–) from Zhuohui Zhang,
*Intertwining Operator for $Sp(4,\mathbb{R})$ and Orthogonal Polynomials* (`arXiv:1909.01510v1`).

## Main declarations

* Euler-angle surjectivity and Wigner–Jacobi bridge: `u2Euler_surjective`,
  `wignerSmallD_eq_jacobiPoly_zpow`,
  `wignerSmallD_eq_jacobiPoly`.
* Linear independence of Wigner $D$-functions on $U(2)$: `linearIndependent_wignerD`.
* Infinitesimal left and right regular actions (–
  ): `u2Coord`, `drU2Gen`, `dlU2Gen`, `drU2`, `dlU2`,
  `drU2_u2Gen_zero`, `dlU2_u2Gen_zero`, `drU2_u2Gen_three`, `dlU2_u2Gen_three`,
  `drU2_u2Gen_one_add_I_two`, `drU2_u2Gen_one_sub_I_two`, `dlU2_u2Gen_one_add_I_two`,
  `dlU2_u2Gen_one_sub_I_two`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1909_01510

open Complex Finset Matrix
open scoped Nat Polynomial

section Helpers

private lemma ite_true_eq {α : Type*} {P : Prop} [Decidable P] (_ : P) (a b : α) :
    (if P then a else b) = a := by split_ifs; rfl

private lemma ite_false_eq {α : Type*} {P : Prop} [Decidable P] (_ : ¬P) (a b : α) :
    (if P then a else b) = b := by split_ifs; rfl

private lemma floor_rat_eq_of_nat {q : ℚ} {n : ℕ} (hq : q = (n : ℚ)) :
    Int.toNat ⌊q⌋ = n := by rw [hq, Int.floor_natCast, Int.toNat_natCast]

private lemma weight_half_params {d : ℕ} {m : ℚ} (hm : IsWeight ((d : ℚ) / 2) m) :
    ∃ p : ℕ, p ≤ d ∧ m = (d : ℚ) / 2 - p := by
  obtain ⟨_, _, p, hjm⟩ := (isWeight_iff _ _).mp hm
  exact ⟨p, by exact_mod_cast show (p : ℚ) ≤ d by linarith, by linarith⟩

private lemma isWeight_half {d p : ℕ} (hp : p ≤ d) :
    IsWeight ((d : ℚ) / 2) ((d : ℚ) / 2 - p) :=
  (isWeight_iff _ _).mpr ⟨by linarith [show (p : ℚ) ≤ d by exact_mod_cast hp],
    by linarith, p, by ring⟩

private def invFact (k : ℤ) : ℝ := if 0 ≤ k then ((k.toNat ! : ℕ) : ℝ)⁻¹ else 0

private lemma invFact_neg_of_lt_zero {k : ℤ} (hk : k < 0) : invFact k = 0 := by
  dsimp only [invFact]; rw [ite_false_eq (by omega)]

private def wTerm (A C E : ℤ) (θ : ℝ) (q : ℕ) : ℝ :=
  (-1 : ℝ) ^ Int.toNat (C + q) * invFact (A - q) * invFact (q : ℤ) * invFact (C + q) *
    invFact (E - q) * Real.sin (θ / 2) ^ Int.toNat (C + 2 * q) *
    Real.cos (θ / 2) ^ Int.toNat (A + E - 2 * q)

private lemma wignerNormC_half {d p : ℕ} (hp : p ≤ d) :
    wignerNormC ((d : ℚ) / 2) ((d : ℚ) / 2 - p) = Real.sqrt ((p ! * (d - p)! : ℕ) : ℝ) := by
  rw [wignerNormC_def, floor_rat_eq_of_nat (n := d - p) (by rw [Nat.cast_sub hp]; ring),
    floor_rat_eq_of_nat (n := p) (by ring), mul_comm]

private lemma wignerSmallD_eq_wTerm_sum {d p₁ p₂ : ℕ} (hp₁ : p₁ ≤ d) (hp₂ : p₂ ≤ d) (θ : ℝ)
    {N : ℕ} (hN : p₂ ≤ N) :
    wignerSmallD ((d : ℚ) / 2) ((d : ℚ) / 2 - p₁) ((d : ℚ) / 2 - p₂) θ =
      ∑ q ∈ Finset.Icc 0 N, wTerm ((d : ℤ) - p₁) ((p₁ : ℤ) - p₂) (p₂ : ℤ) θ q := by
  have hcond : 0 ≤ (d : ℚ) / 2 ∧ (2 * ((d : ℚ) / 2)).den = 1 ∧
      ((d : ℚ) / 2 - p₁) ∈ weightFinset ((d : ℚ) / 2) ∧
      ((d : ℚ) / 2 - p₂) ∈ weightFinset ((d : ℚ) / 2) :=
    ⟨by positivity, by rw [show (2 : ℚ) * ((d : ℚ) / 2) = d by ring]; exact Rat.den_natCast d,
      (mem_weightFinset_iff ⟨d, rfl⟩).mpr (isWeight_half hp₁),
      (mem_weightFinset_iff ⟨d, rfl⟩).mpr (isWeight_half hp₂)⟩
  have hm12 : ⌊((d : ℚ) / 2 - p₁) - ((d : ℚ) / 2 - p₂)⌋ = (p₂ : ℤ) - p₁ := by
    rw [show ((d : ℚ) / 2 - p₁) - ((d : ℚ) / 2 - p₂) = ((p₂ - p₁ : ℤ) : ℚ) by push_cast; ring,
      Int.floor_intCast]
  have hm21 : ⌊((d : ℚ) / 2 - p₂) - ((d : ℚ) / 2 - p₁)⌋ = (p₁ : ℤ) - p₂ := by
    rw [show ((d : ℚ) / 2 - p₂) - ((d : ℚ) / 2 - p₁) = ((p₁ - p₂ : ℤ) : ℚ) by push_cast; ring,
      Int.floor_intCast]
  rw [wignerSmallD_def, ite_true_eq hcond]; dsimp only
  rw [hm12, hm21, floor_rat_eq_of_nat (n := p₂) (by ring),
    floor_rat_eq_of_nat (n := d - p₁) (by rw [Nat.cast_sub hp₁]; ring),
    floor_rat_eq_of_nat (n := p₂ + (d - p₁)) (by rw [Nat.cast_add, Nat.cast_sub hp₁]; ring)]
  have hcongr : ∑ q ∈ Finset.Icc ((p₂ : ℤ) - p₁).toNat (min p₂ (d - p₁)),
      ((-1 : ℝ) ^ Int.toNat ((p₁ : ℤ) - p₂ + q) /
        (((d - p₁ - q)! * q ! * (Int.toNat ((p₁ : ℤ) - p₂ + q))! * (p₂ - q)! : ℕ) : ℝ)) *
        Real.sin (θ / 2) ^ Int.toNat ((p₁ : ℤ) - p₂ + 2 * q) *
        Real.cos (θ / 2) ^ (p₂ + (d - p₁) - 2 * q) =
      ∑ q ∈ Finset.Icc ((p₂ : ℤ) - p₁).toNat (min p₂ (d - p₁)),
        wTerm ((d : ℤ) - p₁) ((p₁ : ℤ) - p₂) (p₂ : ℤ) θ q := by
    refine Finset.sum_congr rfl fun q hq ↦ ?_; rw [Finset.mem_Icc] at hq
    rw [show p₂ + (d - p₁) - 2 * q = Int.toNat (((d : ℤ) - p₁) + p₂ - 2 * q) by omega,
      div_eq_mul_inv]; dsimp only [wTerm, invFact]
    rw [ite_true_eq (by omega : 0 ≤ (d : ℤ) - p₁ - q), ite_true_eq (by omega : 0 ≤ (q : ℤ)),
      ite_true_eq (by omega : 0 ≤ (p₁ : ℤ) - p₂ + q), ite_true_eq (by omega : 0 ≤ (p₂ : ℤ) - q),
      show ((d : ℤ) - p₁ - q).toNat = d - p₁ - q by omega, show (q : ℤ).toNat = q by omega,
      show ((p₂ : ℤ) - q).toNat = p₂ - q by omega]
    push_cast; ring
  rw [hcongr]
  refine Finset.sum_subset (fun q hq ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hq; omega))
    fun q hq hnot ↦ ?_
  rw [Finset.mem_Icc] at hq hnot
  rcases (by omega : (d : ℤ) - p₁ - q < 0 ∨ (p₁ : ℤ) - p₂ + q < 0 ∨ (p₂ : ℤ) - q < 0)
    with h | h | h <;> simp only [wTerm, invFact_neg_of_lt_zero h, mul_zero, zero_mul]

end Helpers

/-! ### 1. Euler-Angle Surjectivity and the Wigner–Jacobi Identity -/

section WignerJacobi

/-- Every element of $U(2)$ lies in the image of `u2Euler`. -/
theorem u2Euler_surjective (g : Matrix.unitaryGroup (Fin 2) ℂ) :
    ∃ ζ ψ θ phi : ℝ, u2Euler ζ ψ θ phi = g := by
  have hdet1 : g.1.det * star g.1.det = 1 := by
    rw [← Matrix.det_conjTranspose, ← Matrix.star_eq_conjTranspose, ← Matrix.det_mul,
      Matrix.mem_unitaryGroup_iff.mp g.2, Matrix.det_one]
  have hnorm_det : ‖g.1.det‖ = 1 := by
    have h := congrArg norm hdet1; simp only [norm_mul, norm_star, norm_one] at h
    nlinarith [norm_nonneg g.1.det]
  let ζ : ℝ := -g.1.det.arg
  have hexp_det : cexp (-(I * (ζ : ℂ))) = g.1.det := by
    simpa only [ζ, Complex.ofReal_neg, mul_neg, neg_neg, mul_comm, hnorm_det, Complex.ofReal_one,
      one_mul] using Complex.norm_mul_exp_arg_mul_I g.1.det
  let u : Matrix.unitaryGroup (Fin 2) ℂ := u2OneParam 0 ζ * g
  have hdet_u0 : (u2OneParam 0 ζ : Matrix (Fin 2) (Fin 2) ℂ).det = cexp (I * (ζ : ℂ)) := by
    rw [u2OneParam_zero_coe, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, sub_zero,
      ← Complex.exp_add]; congr 1; ring
  have hdet_u : u.1.det = 1 := by
    rw [Matrix.UnitaryGroup.mul_val, Matrix.det_mul, hdet_u0, ← hexp_det, ← Complex.exp_add]; simp
  have huU' : u.1ᴴ * u.1 = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp u.2
  let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![u.1 1 1, -u.1 0 1], ![-u.1 1 0, u.1 0 0]]
  have huB : u.1 * B = 1 := by
    have hd := Matrix.det_fin_two u.1
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination -hd + hdet_u
    · ring
    · ring
    · linear_combination -hd + hdet_u
  have hstar_eq : u.1ᴴ = B := by rw [← mul_one u.1ᴴ, ← huB, ← Matrix.mul_assoc, huU', one_mul]
  have hu11 : u.1 1 1 = star (u.1 0 0) := by
    simpa only [Matrix.conjTranspose_apply, B, Matrix.of_apply, Matrix.cons_val_zero] using
      (congrFun (congrFun hstar_eq 0) 0).symm
  have hu01 : u.1 0 1 = -star (u.1 1 0) := by
    have h10 : star (u.1 0 1) = -u.1 1 0 := by
      simpa only [Matrix.conjTranspose_apply, B, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one] using congrFun (congrFun hstar_eq 1) 0
    rw [← star_star (u.1 0 1), h10, star_neg]
  have hsq : ‖u.1 0 0‖ ^ 2 + ‖u.1 1 0‖ ^ 2 = 1 := by
    have h00 := congrFun (congrFun huU' 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.one_apply,
      ↓reduceIte] at h00
    have hc (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hc, hc, ← Complex.ofReal_add] at h00; exact Complex.ofReal_injective h00
  let α : ℂ := u.1 0 0; let β : ℂ := u.1 1 0
  let θ : ℝ := 2 * Real.arccos ‖α‖; let ψ : ℝ := β.arg - α.arg; let phi : ℝ := -α.arg - β.arg
  refine ⟨ζ, ψ, θ, phi, ?_⟩
  have hcos : Real.cos (θ / 2) = ‖α‖ := by
    rw [show θ / 2 = Real.arccos ‖α‖ by dsimp only [θ]; ring]
    exact Real.cos_arccos (by linarith [norm_nonneg α])
      (by nlinarith [sq_nonneg ‖β‖, norm_nonneg α])
  have hsin : Real.sin (θ / 2) = ‖β‖ := by
    rw [show θ / 2 = Real.arccos ‖α‖ by dsimp only [θ]; ring, Real.sin_arccos,
      show 1 - ‖α‖ ^ 2 = ‖β‖ ^ 2 by linarith]
    exact Real.sqrt_sq (norm_nonneg β)
  have hu_eq : u2Euler 0 ψ θ phi = u := by
    apply Subtype.ext; rw [u2Euler_coe_apply, hcos, hsin]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one, Complex.ofReal_zero,
        neg_zero, zero_sub, zero_add]
    · rw [show I / 2 * (-(phi : ℂ) - ψ) = (α.arg : ℂ) * I by dsimp only [ψ, phi]; push_cast; ring,
        mul_comm, Complex.norm_mul_exp_arg_mul_I α]
    · rw [show I / 2 * ((phi : ℂ) - ψ) = (starRingEnd ℂ) ((β.arg : ℂ) * I) by
          dsimp only [ψ, phi]; simp only [map_mul, conj_ofReal, conj_I]; push_cast; ring,
        Complex.exp_conj, neg_mul, mul_comm, ← Complex.conj_ofReal, ← map_mul,
        Complex.norm_mul_exp_arg_mul_I β, ← Complex.star_def, hu01]
    · rw [show I / 2 * (-(phi : ℂ) + ψ) = (β.arg : ℂ) * I by dsimp only [ψ, phi]; push_cast; ring,
        mul_comm, Complex.norm_mul_exp_arg_mul_I β]
    · rw [show I / 2 * ((phi : ℂ) + ψ) = (starRingEnd ℂ) ((α.arg : ℂ) * I) by
          dsimp only [ψ, phi]; simp only [map_mul, conj_ofReal, conj_I]; push_cast; ring,
        Complex.exp_conj, mul_comm, ← Complex.conj_ofReal, ← map_mul,
        Complex.norm_mul_exp_arg_mul_I α, ← Complex.star_def, hu11]
  calc u2Euler ζ ψ θ phi = u2OneParam 0 (-ζ) * u2Euler 0 ψ θ phi := by simp [u2Euler_def, mul_assoc]
    _ = g := by
      rw [hu_eq]; dsimp only [u]
      rw [← mul_assoc, ← u2OneParam_add, neg_add_cancel, u2OneParam_zero, one_mul]

/-- **Wigner–Jacobi identity** (, line 1905) with integer powers `zpow`,
valid across all weights $m_1, m_2$ whenever $\sin(\theta/2) \ne 0$ and $\cos(\theta/2) \ne 0$. -/
theorem wignerSmallD_eq_jacobiPoly_zpow {j m₁ m₂ : ℚ} {θ : ℝ} (hj : ∃ d : ℕ, j = (d : ℚ) / 2)
    (hm₁ : IsWeight j m₁) (hm₂ : IsWeight j m₂)
    (hsin : Real.sin (θ / 2) ≠ 0) (hcos : Real.cos (θ / 2) ≠ 0) :
    wignerSmallD j m₁ m₂ θ =
      Real.sin (θ / 2) ^ ⌊m₁ - m₂⌋ * Real.cos (θ / 2) ^ ⌊m₁ + m₂⌋ /
        (((Int.toNat ⌊j + m₂⌋)! * (Int.toNat ⌊j - m₂⌋)! : ℕ) : ℝ) *
        (Polynomial.jacobiPoly ℝ (m₁ - m₂ : ℝ) (m₁ + m₂ : ℝ) (Int.toNat ⌊j - m₁⌋)).eval
          (Real.cos θ) := by
  obtain ⟨d, rfl⟩ := hj
  obtain ⟨p₁, hp₁d, rfl⟩ := weight_half_params hm₁; obtain ⟨p₂, hp₂d, rfl⟩ := weight_half_params hm₂
  have hm12 : ⌊((d : ℚ) / 2 - p₁) - ((d : ℚ) / 2 - p₂)⌋ = (p₂ : ℤ) - p₁ := by
    rw [show ((d : ℚ) / 2 - p₁) - ((d : ℚ) / 2 - p₂) = ((p₂ - p₁ : ℤ) : ℚ) by push_cast; ring,
      Int.floor_intCast]
  have hm_add : ⌊((d : ℚ) / 2 - p₁) + ((d : ℚ) / 2 - p₂)⌋ = (d : ℤ) - p₁ - p₂ := by
    rw [show ((d : ℚ) / 2 - p₁) + ((d : ℚ) / 2 - p₂) = (((d : ℤ) - p₁ - p₂ : ℤ) : ℚ) by
      push_cast; ring, Int.floor_intCast]
  have hcos_sub : (2 : ℝ)⁻¹ * (Real.cos θ - 1) = -Real.sin (θ / 2) ^ 2 := by
    have hc2 := Real.cos_two_mul (θ / 2); have hsc := Real.sin_sq_add_cos_sq (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at hc2; linarith
  have hcos_add : (2 : ℝ)⁻¹ * (Real.cos θ + 1) = Real.cos (θ / 2) ^ 2 := by
    have hc2 := Real.cos_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at hc2; linarith
  have hαp : (((d : ℚ) / 2 - p₁ : ℚ) : ℝ) - (((d : ℚ) / 2 - p₂ : ℚ) : ℝ) + p₁ = p₂ := by
    exact_mod_cast (show ((d : ℚ) / 2 - p₁) - ((d : ℚ) / 2 - p₂) + p₁ = p₂ by ring)
  have hβp : (((d : ℚ) / 2 - p₁ : ℚ) : ℝ) + (((d : ℚ) / 2 - p₂ : ℚ) : ℝ) + p₁ =
      ((d - p₂ : ℕ) : ℝ) := by
    exact_mod_cast (show ((d : ℚ) / 2 - p₁) + ((d : ℚ) / 2 - p₂) + p₁ = ((d - p₂ : ℕ) : ℚ) by
      rw [Nat.cast_sub hp₂d]; ring)
  rw [wignerSmallD_eq_wTerm_sum hp₁d hp₂d θ (le_refl p₂), hm12, hm_add,
    floor_rat_eq_of_nat (n := d - p₂) (by rw [Nat.cast_sub hp₂d]; ring),
    floor_rat_eq_of_nat (n := p₂) (by ring), floor_rat_eq_of_nat (n := p₁) (by ring),
    Polynomial.jacobiPoly_def, Polynomial.eval_finsetSum, Finset.mul_sum]
  rw [show ∑ q ∈ Finset.Icc 0 p₂, wTerm ((d : ℤ) - p₁) ((p₁ : ℤ) - p₂) (p₂ : ℤ) θ q =
      ∑ k ∈ Finset.Icc 0 p₂, wTerm ((d : ℤ) - p₁) ((p₁ : ℤ) - p₂) (p₂ : ℤ) θ (p₂ - k) from
    (Finset.sum_bij (fun k _ ↦ p₂ - k)
      (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_Icc] at hk; omega⟩)
      (fun k₁ hk₁ k₂ hk₂ heq ↦ by rw [Finset.mem_Icc] at hk₁ hk₂; omega)
      (fun q hq ↦ ⟨p₂ - q, Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_Icc] at hq; omega⟩,
        by rw [Finset.mem_Icc] at hq; omega⟩)
      (fun _ _ ↦ rfl)).symm]
  rw [← Finset.sum_subset (s₁ := Finset.Icc (p₁ + p₂ - d) (min p₁ p₂)) (s₂ := Finset.Icc 0 p₂),
    ← Finset.sum_subset (s₁ := Finset.Icc (p₁ + p₂ - d) (min p₁ p₂))
      (s₂ := Finset.range (p₁ + 1))]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hk1 : k ≤ p₁ := le_trans hk.2 (min_le_left _ _)
    have hk2 : k ≤ p₂ := le_trans hk.2 (min_le_right _ _)
    have hkd : p₁ - k ≤ d - p₂ := by clear hsin hcos hcos_sub hcos_add hαp hβp; omega
    have hfac1 : (p₂.choose k : ℝ) * (k ! : ℝ) * ((p₂ - k)! : ℝ) = (p₂ ! : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk2
    have hfac2 : ((d - p₂).choose (p₁ - k) : ℝ) * ((p₁ - k)! : ℝ) *
        ((d - p₂ - (p₁ - k))! : ℝ) = ((d - p₂)! : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkd
    have hsp : Real.sin (θ / 2) ^ ((p₂ : ℤ) - p₁) * Real.sin (θ / 2) ^ (2 * (p₁ - k)) =
        Real.sin (θ / 2) ^ Int.toNat ((p₁ : ℤ) - p₂ + 2 * (p₂ - k : ℕ)) := by
      rw [← zpow_natCast (Real.sin (θ / 2)) (2 * (p₁ - k)), ← zpow_add₀ hsin, ← zpow_natCast]
      congr 1; clear hsin hcos hfac1 hfac2; omega
    have hcp : Real.cos (θ / 2) ^ ((d : ℤ) - p₁ - p₂) * Real.cos (θ / 2) ^ (2 * k) =
        Real.cos (θ / 2) ^ Int.toNat ((d : ℤ) - p₁ + p₂ - 2 * (p₂ - k : ℕ)) := by
      rw [← zpow_natCast (Real.cos (θ / 2)) (2 * k), ← zpow_add₀ hcos, ← zpow_natCast]
      congr 1; clear hsin hcos hfac1 hfac2; omega
    have hd1 : (((d - p₂)! * p₂ ! : ℕ) : ℝ) ≠ 0 := by positivity
    have hd2 : (((d - p₂ - (p₁ - k))! * (p₂ - k)! * (p₁ - k)! * k ! : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, hαp, hβp, Ring.choose_natCast,
      hcos_sub, hcos_add]
    rw [neg_pow, ← pow_mul, ← pow_mul]
    simp only [wTerm, invFact,
      ite_true_eq (by clear hsin hcos hfac1 hfac2; omega : 0 ≤ (d : ℤ) - p₁ - (p₂ - k : ℕ)),
      ite_true_eq (by clear hsin hcos hfac1 hfac2; omega : 0 ≤ ((p₂ - k : ℕ) : ℤ)),
      ite_true_eq (by clear hsin hcos hfac1 hfac2; omega : 0 ≤ (p₁ : ℤ) - p₂ + (p₂ - k : ℕ)),
      ite_true_eq (by clear hsin hcos hfac1 hfac2; omega : 0 ≤ (p₂ : ℤ) - (p₂ - k : ℕ)),
      show Int.toNat ((p₁ : ℤ) - p₂ + (p₂ - k : ℕ)) = p₁ - k by clear hsin hcos hfac1 hfac2; omega,
      show ((d : ℤ) - p₁ - (p₂ - k : ℕ)).toNat = d - p₂ - (p₁ - k) by
        clear hsin hcos hfac1 hfac2; omega, Int.toNat_natCast,
      show ((p₂ : ℤ) - (p₂ - k : ℕ)).toNat = k by clear hsin hcos hfac1 hfac2; omega]
    push_cast at hd1 hd2 ⊢
    have hc_eq : (-1 : ℝ) ^ (p₁ - k) * ((d - p₂ - (p₁ - k))! : ℝ)⁻¹ * ((p₂ - k)! : ℝ)⁻¹ *
          ((p₁ - k)! : ℝ)⁻¹ * (k ! : ℝ)⁻¹ =
        (-1 : ℝ) ^ (p₁ - k) * ((p₂.choose k : ℝ) * ((d - p₂).choose (p₁ - k) : ℝ)) /
          (((d - p₂)! : ℝ) * (p₂ ! : ℝ)) := by
      have hr : (-1 : ℝ) ^ (p₁ - k) * ((d - p₂ - (p₁ - k))! : ℝ)⁻¹ * ((p₂ - k)! : ℝ)⁻¹ *
            ((p₁ - k)! : ℝ)⁻¹ * (k ! : ℝ)⁻¹ =
          (-1 : ℝ) ^ (p₁ - k) /
            ((((d - p₂ - (p₁ - k))! : ℝ) * (p₂ - k)! * (p₁ - k)! * k !)) := by ring
      rw [hr, div_eq_div_iff (by positivity) (by positivity), ← hfac1, ← hfac2]; ring
    rw [hc_eq, ← hsp, ← hcp]; ring
  · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; clear hsin hcos; omega
  · intro k hk hnot; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc] at hnot
    simp only [Polynomial.eval_mul, Polynomial.eval_C, hαp, hβp, Ring.choose_natCast]
    have hch0 : p₂.choose k * (d - p₂).choose (p₁ - k) = 0 := by
      by_cases hk2 : k ≤ p₂
      · rw [Nat.choose_eq_zero_of_lt (n := d - p₂) (k := p₁ - k)
          (by clear hsin hcos hcos_sub hcos_add hαp hβp; omega), mul_zero]
      · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk2), zero_mul]
    rw [show (p₂.choose k : ℝ) * ((d - p₂).choose (p₁ - k) : ℝ) = 0 by exact_mod_cast hch0,
      zero_mul, zero_mul, mul_zero]
  · intro k hk; rw [Finset.mem_Icc] at hk ⊢; clear hsin hcos; omega
  · intro k hk hnot; rw [Finset.mem_Icc] at hk hnot
    rcases (by clear hsin hcos; omega :
        (d : ℤ) - p₁ - (p₂ - k : ℕ) < 0 ∨ (p₁ : ℤ) - p₂ + (p₂ - k : ℕ) < 0) with h | h <;>
      simp only [wTerm, invFact_neg_of_lt_zero h, mul_zero, zero_mul]

/-- **Wigner–Jacobi identity** (, line 1905) in the chamber
$m_2 \le m_1$, $0 \le m_1 + m_2$, valid for all $\theta \in \mathbb{R}$. -/
theorem wignerSmallD_eq_jacobiPoly {j m₁ m₂ : ℚ} (hj : ∃ d : ℕ, j = (d : ℚ) / 2)
    (hm₁ : IsWeight j m₁) (hm₂ : IsWeight j m₂) (hm_sub : m₂ ≤ m₁) (hm_add : 0 ≤ m₁ + m₂)
    (θ : ℝ) :
    wignerSmallD j m₁ m₂ θ =
      Real.sin (θ / 2) ^ Int.toNat ⌊m₁ - m₂⌋ *
        Real.cos (θ / 2) ^ Int.toNat ⌊m₁ + m₂⌋ /
        (((Int.toNat ⌊j + m₂⌋)! * (Int.toNat ⌊j - m₂⌋)! : ℕ) : ℝ) *
        (Polynomial.jacobiPoly ℝ (m₁ - m₂ : ℝ) (m₁ + m₂ : ℝ) (Int.toNat ⌊j - m₁⌋)).eval
          (Real.cos θ) := by
  have hsub_nn : 0 ≤ ⌊m₁ - m₂⌋ := Int.floor_nonneg.mpr (sub_nonneg.mpr hm_sub)
  have hadd_nn : 0 ≤ ⌊m₁ + m₂⌋ := Int.floor_nonneg.mpr hm_add
  have hopen : ∀ t : ℝ, Real.sin t ≠ 0 →
      wignerSmallD j m₁ m₂ t = Real.sin (t / 2) ^ Int.toNat ⌊m₁ - m₂⌋ *
        Real.cos (t / 2) ^ Int.toNat ⌊m₁ + m₂⌋ /
        (((Int.toNat ⌊j + m₂⌋)! * (Int.toNat ⌊j - m₂⌋)! : ℕ) : ℝ) *
        (Polynomial.jacobiPoly ℝ (m₁ - m₂ : ℝ) (m₁ + m₂ : ℝ) (Int.toNat ⌊j - m₁⌋)).eval
          (Real.cos t) := fun t hst ↦ by
    have hdbl : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
      simpa only [show 2 * (t / 2) = t by ring] using Real.sin_two_mul (t / 2)
    rw [wignerSmallD_eq_jacobiPoly_zpow hj hm₁ hm₂ (fun h0 ↦ hst (by rw [hdbl, h0]; ring))
        (fun h0 ↦ hst (by rw [hdbl, h0]; ring)),
      ← zpow_natCast, ← zpow_natCast, Int.toNat_of_nonneg hsub_nn, Int.toNat_of_nonneg hadd_nn]
  by_cases hs0 : Real.sin θ ≠ 0
  · exact hopen θ hs0
  · push Not at hs0
    have hc_ne : Real.cos θ ≠ 0 := fun hc0 ↦ by
      have hsc := Real.sin_sq_add_cos_sq θ; rw [hs0, hc0] at hsc; norm_num at hsc
    let seq : ℕ → ℝ := fun m ↦ θ + 1 / ((m : ℝ) + 1)
    have hseq_sin : ∀ m : ℕ, Real.sin (seq m) ≠ 0 := fun m ↦ by
      dsimp only [seq]; rw [Real.sin_add, hs0, zero_mul, zero_add]
      refine mul_ne_zero hc_ne (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'
      have hle : 1 / ((m : ℝ) + 1) ≤ 1 :=
        div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity)
      linarith [Real.two_le_pi]
    have htend : Filter.Tendsto seq Filter.atTop (nhds θ) := by
      simpa only [add_zero] using
        tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hcontL : Continuous (wignerSmallD j m₁ m₂) := by
      obtain ⟨d, rfl⟩ := hj; obtain ⟨p₁, hp₁d, rfl⟩ := weight_half_params hm₁
      obtain ⟨p₂, hp₂d, rfl⟩ := weight_half_params hm₂
      rw [show wignerSmallD ((d : ℚ) / 2) ((d : ℚ) / 2 - p₁) ((d : ℚ) / 2 - p₂) = _ from
        funext fun t ↦ wignerSmallD_eq_wTerm_sum hp₁d hp₂d t (le_refl p₂)]
      exact continuous_finsetSum _ fun q _ ↦ (continuous_const.mul
        ((Real.continuous_sin.comp (continuous_id.div_const 2)).pow _)).mul
        ((Real.continuous_cos.comp (continuous_id.div_const 2)).pow _)
    have hcontR : Continuous (fun t : ℝ ↦
        Real.sin (t / 2) ^ Int.toNat ⌊m₁ - m₂⌋ * Real.cos (t / 2) ^ Int.toNat ⌊m₁ + m₂⌋ /
          (((Int.toNat ⌊j + m₂⌋)! * (Int.toNat ⌊j - m₂⌋)! : ℕ) : ℝ) *
          (Polynomial.jacobiPoly ℝ (m₁ - m₂ : ℝ) (m₁ + m₂ : ℝ) (Int.toNat ⌊j - m₁⌋)).eval
            (Real.cos t)) :=
      ((((Real.continuous_sin.comp (continuous_id.div_const 2)).pow _).mul
        ((Real.continuous_cos.comp (continuous_id.div_const 2)).pow _)).div_const _).mul
        ((Polynomial.jacobiPoly ℝ _ _ _).continuous.comp Real.continuous_cos)
    exact tendsto_nhds_unique (hcontL.continuousAt.tendsto.comp htend)
      ((hcontR.continuousAt.tendsto.comp htend).congr fun m ↦ (hopen (seq m) (hseq_sin m)).symm)

end WignerJacobi

/-! ### 2. Linear Independence of Wigner $D$-Functions on $U(2)$ -/

section LinearIndependence

private lemma integral_cexp_int_mul (k : ℤ) :
    ∫ u in (0 : ℝ)..(2 * Real.pi), cexp (I * (k : ℂ) * u) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hk
  · subst hk; simp
  · let c : ℂ := I * (k : ℂ)
    have hc : c ≠ 0 := mul_ne_zero I_ne_zero (Int.cast_ne_zero.mpr hk)
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t : ℝ ↦ cexp (c * t) / c) (cexp (c * u)) u := fun u _ ↦
      ((((hasDerivAt_id u).ofReal_comp.const_mul c).cexp).div_const c).congr_deriv
        (by simp only [id_eq, Complex.ofReal_one, mul_one, mul_div_cancel_right₀ _ hc])
    have hint : IntervalIntegrable (fun u : ℝ ↦ cexp (c * u)) MeasureTheory.volume 0
        (2 * Real.pi) :=
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable 0 (2 * Real.pi)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
      show c * ((2 * Real.pi : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * I) by
        dsimp only [c]; push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I k, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self]

private lemma two_mul_int_of_spinCharge {j n : ℚ} (hsc : IsSpinCharge j n) :
    ∃ N : ℤ, 2 * n = (N : ℚ) := by
  obtain ⟨⟨d, hj⟩, ⟨s, hn⟩⟩ := (isSpinCharge_iff _ _).mp hsc
  exact ⟨2 * s - d, by push_cast; linarith⟩

private lemma two_mul_int_of_weight {j m : ℚ} (hj : ∃ d : ℕ, j = (d : ℚ) / 2)
    (hm : IsWeight j m) : ∃ M : ℤ, 2 * m = (M : ℚ) := by
  obtain ⟨d, rfl⟩ := hj; obtain ⟨p, _, hp⟩ := weight_half_params hm
  exact ⟨(d : ℤ) - 2 * p, by push_cast; linarith⟩

private lemma fourier_isolate_sum {ι : Type*} (S : Finset ι) (f : ι → ℂ) (q : ι → ℚ)
    (hq : ∀ i ∈ S, ∃ z : ℤ, 2 * q i = (z : ℚ)) (q₀ : ℚ) (hq₀ : ∃ z₀ : ℤ, 2 * q₀ = (z₀ : ℚ))
    (hvanish : ∀ u : ℝ, ∑ i ∈ S, f i * cexp (I * (q i : ℂ) * (2 * u : ℝ)) = 0) :
    ∑ i ∈ S with q i = q₀, f i = 0 := by
  obtain ⟨z₀, hz₀⟩ := hq₀
  have hmul : ∀ u : ℝ, ∑ i ∈ S, f i * cexp (I * ((2 * q i - 2 * q₀ : ℚ) : ℂ) * u) = 0 := by
    intro u; have hu := congrArg (· * cexp (-(I * (2 * q₀ : ℚ) * u))) (hvanish u)
    rw [zero_mul, Finset.sum_mul] at hu
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).symm.trans hu
    rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  have hint_fn : ∀ i ∈ S, IntervalIntegrable
      (fun u : ℝ ↦ f i * cexp (I * ((2 * q i - 2 * q₀ : ℚ) : ℂ) * u))
      MeasureTheory.volume 0 (2 * Real.pi) := fun i _ ↦
    (continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable 0 (2 * Real.pi)
  have hint := congrArg (fun g : ℝ → ℂ ↦ ∫ u in (0 : ℝ)..(2 * Real.pi), g u) (funext hmul)
  simp only [intervalIntegral.integral_zero] at hint
  rw [intervalIntegral.integral_finsetSum hint_fn] at hint
  have hterm : ∀ i ∈ S, (∫ u in (0 : ℝ)..(2 * Real.pi),
      f i * cexp (I * ((2 * q i - 2 * q₀ : ℚ) : ℂ) * u)) =
      if q i = q₀ then (2 * Real.pi : ℂ) * f i else 0 := fun i hi ↦ by
    obtain ⟨z, hz⟩ := hq i hi
    have hdiff : ((2 * q i - 2 * q₀ : ℚ) : ℂ) = ((z - z₀ : ℤ) : ℂ) := by
      rw [hz, hz₀]; push_cast; ring
    simp_rw [hdiff, intervalIntegral.integral_const_mul, integral_cexp_int_mul]
    have heq_iff : (z - z₀ = 0) ↔ (q i = q₀) := ⟨fun hzz ↦ by
        have hzq : (z : ℚ) = (z₀ : ℚ) := by exact_mod_cast sub_eq_zero.mp hzz
        linarith,
      fun hqq ↦ by exact_mod_cast show (z : ℚ) - z₀ = 0 by linarith⟩
    by_cases hqeq : q i = q₀
    · rw [ite_true_eq (heq_iff.mpr hqeq), ite_true_eq hqeq, mul_comm]
    · rw [ite_false_eq (mt heq_iff.mp hqeq), ite_false_eq hqeq, mul_zero]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, ← Finset.mul_sum] at hint
  exact (mul_eq_zero.mp hint).resolve_left
    (by exact_mod_cast mul_ne_zero two_ne_zero Real.pi_ne_zero)

private lemma poly_eq_zero_of_eval_Ioo {P : ℝ[X]}
    (hP : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, P.eval x = 0) : P = 0 := by
  by_contra hne
  let g : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 2)
  have hinj : Function.Injective g := fun a b hab ↦ by
    dsimp only [g] at hab
    have : (a : ℝ) + 2 = b + 2 := by
      field_simp [(by positivity : (a : ℝ) + 2 ≠ 0), (by positivity : (b : ℝ) + 2 ≠ 0)] at hab
      linarith
    exact_mod_cast show (a : ℝ) = b by linarith
  have hsub : Finset.image g (Finset.range (P.roots.card + 1)) ⊆ P.roots.toFinset := by
    intro x hx; obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot]
    refine hP (g m) ⟨by linarith [show (0 : ℝ) < g m by dsimp only [g]; positivity], ?_⟩
    dsimp only [g]; rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hle := (Finset.card_le_card hsub).trans (Multiset.toFinset_card_le P.roots)
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at hle; omega

/-- **Linear independence of Wigner $D$-functions** on $U(2)$ (`Sp4.tex` Section 4.2, line 790):
the matrix-coefficient functions $W^{(j,n)}_{m_1,m_2}$ indexed by admissible spin-charge and weight
quadruples $(j, n, m_1, m_2)$ are $\mathbb{C}$-linearly independent in $U(2) \to \mathbb{C}$. -/
theorem linearIndependent_wignerD :
    LinearIndependent ℂ
      (fun (s : {s : ℚ × ℚ × ℚ × ℚ //
          IsSpinCharge s.1 s.2.1 ∧ IsWeight s.1 s.2.2.1 ∧ IsWeight s.1 s.2.2.2})
        (g : Matrix.unitaryGroup (Fin 2) ℂ) ↦
        wignerD s.1.1 s.1.2.1 s.1.2.2.1 s.1.2.2.2 g) := by
  rw [linearIndependent_iff']; intro S c hsum s₀ hs₀
  have heval : ∀ ζ ψ θ phi : ℝ,
      ∑ s ∈ S, c s * wignerD s.1.1 s.1.2.1 s.1.2.2.1 s.1.2.2.2 (u2Euler ζ ψ θ phi) = 0 := by
    intro ζ ψ θ phi
    simpa only [Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      using congrFun hsum (u2Euler ζ ψ θ phi)
  set n₀ := s₀.1.2.1; set m₁₀ := s₀.1.2.2.1; set m₂₀ := s₀.1.2.2.2
  have hiso1 : ∀ ψ θ phi : ℝ, ∑ s ∈ S with s.1.2.1 = n₀, c s *
        ((wignerNormC s.1.1 s.1.2.2.1 : ℂ) * (wignerNormC s.1.1 s.1.2.2.2 : ℂ) *
          cexp (I * ((s.1.2.2.1 : ℂ) * ψ + (s.1.2.2.2 : ℂ) * phi)) *
          (wignerSmallD s.1.1 s.1.2.2.1 s.1.2.2.2 θ : ℂ)) = 0 := fun ψ θ phi ↦
    fourier_isolate_sum S _ (fun s ↦ s.1.2.1) (fun s _ ↦ two_mul_int_of_spinCharge s.2.1)
      n₀ (two_mul_int_of_spinCharge s₀.2.1) fun u ↦ by
        rw [← heval (2 * u) ψ θ phi]
        exact Finset.sum_congr rfl fun s _ ↦ by rw [wignerD_u2Euler s.2.1 s.2.2.1 s.2.2.2]; ring
  let S₁ := {s ∈ S | s.1.2.1 = n₀}
  have hiso2 : ∀ θ phi : ℝ, ∑ s ∈ S₁ with s.1.2.2.1 = m₁₀, c s *
        ((wignerNormC s.1.1 s.1.2.2.1 : ℂ) * (wignerNormC s.1.1 s.1.2.2.2 : ℂ) *
          cexp (I * (s.1.2.2.2 : ℂ) * phi) *
          (wignerSmallD s.1.1 s.1.2.2.1 s.1.2.2.2 θ : ℂ)) = 0 := fun θ phi ↦
    fourier_isolate_sum S₁ _ (fun s ↦ s.1.2.2.1)
      (fun s _ ↦ two_mul_int_of_weight ((isSpinCharge_iff _ _).mp s.2.1).1 s.2.2.1) m₁₀
      (two_mul_int_of_weight ((isSpinCharge_iff _ _).mp s₀.2.1).1 s₀.2.2.1) fun v ↦ by
        rw [← hiso1 (2 * v) θ phi]; refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [show I * ((s.1.2.2.1 : ℂ) * (2 * v : ℝ) + (s.1.2.2.2 : ℂ) * phi) =
          I * (s.1.2.2.1 : ℂ) * (2 * v : ℝ) + I * (s.1.2.2.2 : ℂ) * phi by ring, Complex.exp_add]
        ring
  let S₂ := {s ∈ S₁ | s.1.2.2.1 = m₁₀}
  have hiso3 : ∀ θ : ℝ, ∑ s ∈ S₂ with s.1.2.2.2 = m₂₀, c s *
        ((wignerNormC s.1.1 m₁₀ * wignerNormC s.1.1 m₂₀ *
          wignerSmallD s.1.1 m₁₀ m₂₀ θ : ℝ) : ℂ) = 0 := fun θ ↦ by
    have h3 := fourier_isolate_sum S₂
      (fun s ↦ c s * ((wignerNormC s.1.1 s.1.2.2.1 : ℂ) * (wignerNormC s.1.1 s.1.2.2.2 : ℂ) *
        (wignerSmallD s.1.1 s.1.2.2.1 s.1.2.2.2 θ : ℂ)))
      (fun s ↦ s.1.2.2.2)
      (fun s _ ↦ two_mul_int_of_weight ((isSpinCharge_iff _ _).mp s.2.1).1 s.2.2.2) m₂₀
      (two_mul_int_of_weight ((isSpinCharge_iff _ _).mp s₀.2.1).1 s₀.2.2.2)
      (fun w ↦ by rw [← hiso2 θ (2 * w)]; exact Finset.sum_congr rfl fun s _ ↦ by ring)
    rw [← h3]; refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [(Finset.mem_filter.mp hs).2, (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2]
    push_cast; ring
  let S₃ := {s ∈ S₂ | s.1.2.2.2 = m₂₀}
  have hs₀_mem : s₀ ∈ S₃ :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hs₀, rfl⟩, rfl⟩, rfl⟩
  have hreal_zero : ∀ r : _ → ℝ,
      (∀ θ : ℝ, ∑ s ∈ S₃, r s * (wignerNormC s.1.1 m₁₀ * wignerNormC s.1.1 m₂₀ *
        wignerSmallD s.1.1 m₁₀ m₂₀ θ) = 0) → r s₀ = 0 := fun r hr ↦ by
    let kOf : S₃ → ℕ := fun s ↦ Int.toNat ⌊s.1.1.1 - m₁₀⌋
    let wOf : S₃ → ℝ := fun s ↦ r s.1 * wignerNormC s.1.1.1 m₁₀ * wignerNormC s.1.1.1 m₂₀ /
      (((Int.toNat ⌊s.1.1.1 + m₂₀⌋)! * (Int.toNat ⌊s.1.1.1 - m₂₀⌋)! : ℕ) : ℝ)
    let P : ℝ[X] := ∑ s : S₃,
      Polynomial.C (wOf s) * Polynomial.jacobiPoly ℝ (m₁₀ - m₂₀ : ℝ) (m₁₀ + m₂₀ : ℝ) (kOf s)
    have hP_zero : P = 0 := poly_eq_zero_of_eval_Ioo fun x hx ↦ by
      let θ := Real.arccos x; have hcosθ : Real.cos θ = x := Real.cos_arccos hx.1.le hx.2.le
      have hsin_ne : Real.sin (θ / 2) ≠ 0 := fun hs0 ↦ by
        have hc2 := Real.cos_two_mul (θ / 2); have hsc := Real.sin_sq_add_cos_sq (θ / 2)
        rw [show 2 * (θ / 2) = θ by ring, hcosθ] at hc2
        rw [hs0, zero_pow two_ne_zero, zero_add] at hsc; rw [hsc] at hc2; linarith [hx.2]
      have hcos_ne : Real.cos (θ / 2) ≠ 0 := fun hc0 ↦ by
        have hc2 := Real.cos_two_mul (θ / 2)
        rw [show 2 * (θ / 2) = θ by ring, hcosθ, hc0] at hc2; linarith [hx.1]
      have hθ := hr θ; rw [← Finset.sum_attach S₃] at hθ
      have hrew : (∑ s ∈ S₃.attach, r s.1 * (wignerNormC s.1.1.1 m₁₀ * wignerNormC s.1.1.1 m₂₀ *
          wignerSmallD s.1.1.1 m₁₀ m₂₀ θ)) =
          (Real.sin (θ / 2) ^ ⌊m₁₀ - m₂₀⌋ * Real.cos (θ / 2) ^ ⌊m₁₀ + m₂₀⌋) * P.eval x := by
        dsimp only [P, wOf, kOf]; rw [Polynomial.eval_finsetSum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ⟨s, hs⟩ _ ↦ ?_
        have hm₂s : s.1.2.2.2 = m₂₀ := (Finset.mem_filter.mp hs).2
        have hm₁s : s.1.2.2.1 = m₁₀ := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2
        rw [wignerSmallD_eq_jacobiPoly_zpow ((isSpinCharge_iff _ _).mp s.2.1).1
          (hm₁s ▸ s.2.2.1) (hm₂s ▸ s.2.2.2) hsin_ne hcos_ne, hcosθ, Polynomial.eval_mul,
          Polynomial.eval_C]; ring
      rw [hrew] at hθ
      exact (mul_eq_zero.mp hθ).resolve_left
        (mul_ne_zero (zpow_ne_zero _ hsin_ne) (zpow_ne_zero _ hcos_ne))
    have hk_inj : Function.Injective kOf := by
      rintro ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ hkeq
      have hm₁₁ : s₁.1.2.2.1 = m₁₀ := (Finset.mem_filter.mp (Finset.mem_filter.mp hs₁).1).2
      have hm₁₂ : s₂.1.2.2.1 = m₁₀ := (Finset.mem_filter.mp (Finset.mem_filter.mp hs₂).1).2
      obtain ⟨_, _, p₁, hp₁⟩ := (isWeight_iff _ _).mp (hm₁₁ ▸ s₁.2.2.1)
      obtain ⟨_, _, p₂, hp₂⟩ := (isWeight_iff _ _).mp (hm₁₂ ▸ s₂.2.2.1)
      have hc : (kOf ⟨s₁, hs₁⟩ : ℚ) = (kOf ⟨s₂, hs₂⟩ : ℚ) := congrArg Nat.cast hkeq
      dsimp only [kOf] at hc
      rw [floor_rat_eq_of_nat hp₁, floor_rat_eq_of_nat hp₂, ← hp₁, ← hp₂] at hc
      have hjeq : s₁.1.1 = s₂.1.1 := by linarith
      have hm₂₁ : s₁.1.2.2.2 = m₂₀ := (Finset.mem_filter.mp hs₁).2
      have hm₂₂ : s₂.1.2.2.2 = m₂₀ := (Finset.mem_filter.mp hs₂).2
      have hn₁ : s₁.1.2.1 = n₀ :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hs₁).1).1).2
      have hn₂ : s₂.1.2.1 = n₀ :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hs₂).1).1).2
      apply Subtype.ext; apply Subtype.ext
      rcases s₁ with ⟨⟨j₁, n₁, u₁, v₁⟩, _⟩; rcases s₂ with ⟨⟨j₂, n₂, u₂, v₂⟩, _⟩
      simp only [Prod.mk.injEq] at hjeq hn₁ hn₂ hm₁₁ hm₁₂ hm₂₁ hm₂₂ ⊢
      exact ⟨hjeq, hn₁.trans hn₂.symm, hm₁₁.trans hm₁₂.symm, hm₂₁.trans hm₂₂.symm⟩
    by_contra hr0
    let K : Finset S₃ := Finset.univ.filter fun s ↦ r s.1 ≠ 0
    obtain ⟨s_max, hs_max, hmax⟩ := Finset.exists_max_image K kOf
      ⟨⟨s₀, hs₀_mem⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr0⟩⟩
    have hc_max := congrArg (fun Q : ℝ[X] ↦ Q.coeff (kOf s_max)) hP_zero
    simp only [Polynomial.coeff_zero, P, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul] at hc_max
    rw [Finset.sum_eq_single s_max] at hc_max
    · have hm₁m : s_max.1.1.2.2.1 = m₁₀ :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp s_max.2).1).2
      obtain ⟨hle_neg, _, pm, hpm⟩ := (isWeight_iff _ _).mp (hm₁m ▸ s_max.1.2.2.1)
      have hk_eq : (kOf s_max : ℝ) = (s_max.1.1.1 : ℝ) - m₁₀ := by
        dsimp only [kOf]; rw [floor_rat_eq_of_nat hpm]; exact_mod_cast hpm.symm
      have hj_ne := Polynomial.coeff_jacobiPoly_self_ne_zero ((m₁₀ : ℝ) - m₂₀) ((m₁₀ : ℝ) + m₂₀)
        (kOf s_max) fun d _ ↦ by
          have hjm_nn : (0 : ℝ) ≤ (s_max.1.1.1 : ℝ) + m₁₀ := by
            exact_mod_cast show (0 : ℚ) ≤ s_max.1.1.1 + m₁₀ by linarith
          rw [hk_eq]; linarith [Nat.cast_nonneg (α := ℝ) d]
      have hw_ne : wOf s_max ≠ 0 :=
        div_ne_zero (mul_ne_zero (mul_ne_zero (Finset.mem_filter.mp hs_max).2
          (wignerNormC_pos _ _).ne') (wignerNormC_pos _ _).ne') (by positivity)
      exact mul_ne_zero hw_ne hj_ne hc_max
    · intro s _ hsne
      by_cases hrs : r s.1 = 0
      · dsimp only [wOf]; rw [hrs, zero_mul, zero_mul, zero_div, zero_mul]
      · have hlt : kOf s < kOf s_max := lt_of_le_of_ne
          (hmax s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrs⟩)) (fun heq ↦ hsne (hk_inj heq))
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt
          ((Polynomial.natDegree_jacobiPoly_le ℝ _ _ (kOf s)).trans_lt hlt), mul_zero]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ s_max))
  apply Complex.ext
  · simpa only [Complex.zero_re] using hreal_zero (fun s ↦ (c s).re) fun θ ↦ by
      simpa only [Complex.zero_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero] using congrArg Complex.re (hiso3 θ)
  · simpa only [Complex.zero_im] using hreal_zero (fun s ↦ (c s).im) fun θ ↦ by
      simpa only [Complex.zero_im, Complex.im_sum, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, add_zero, zero_add] using congrArg Complex.im (hiso3 θ)

end LinearIndependence

/-! ### 3. Infinitesimal Left and Right Regular Actions on Wigner $D$-Functions -/

section InfinitesimalActions

/-- Coordinates of $X \in \mathfrak{gl}(2, \mathbb{C}) = \mathfrak{u}(2)_{\mathbb{C}}$ in the basis
$\{\gamma_0, \gamma_1, \gamma_2, \gamma_3\}$. -/
def u2Coord (X : Matrix (Fin 2) (Fin 2) ℂ) (k : Fin 4) : ℂ :=
  match k with
  | 0 => -I * (X 0 0 + X 1 1)
  | 1 => -I * (X 0 1 + X 1 0)
  | 2 => X 0 1 - X 1 0
  | 3 => -I * (X 0 0 - X 1 1)

/-- Definitional expansion of `u2Coord`. -/
theorem u2Coord_def (X : Matrix (Fin 2) (Fin 2) ℂ) (k : Fin 4) :
    u2Coord X k = match k with
      | 0 => -I * (X 0 0 + X 1 1) | 1 => -I * (X 0 1 + X 1 0)
      | 2 => X 0 1 - X 1 0 | 3 => -I * (X 0 0 - X 1 1) := (rfl)

@[simp, grind =] theorem u2Coord_u2Gen (j k : Fin 4) :
    u2Coord (u2Gen j) k = if k = j then 1 else 0 := by
  fin_cases j <;> fin_cases k <;>
    simp only [u2Coord_def, u2Gen_apply, pauliSigma_zero, pauliSigma_one, pauliSigma_two,
      pauliSigma_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue, Fin.reduceFinMk, ↓reduceIte, Fin.reduceEq] <;>
    ring_nf <;> (simp only [Complex.I_sq]; ring)

@[simp] theorem sum_u2Coord_smul_u2Gen (X : Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ k : Fin 4, u2Coord X k • u2Gen k = X := by
  ext i j; rw [Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    simp only [u2Coord_def, Fin.isValue, Fin.reduceFinMk, Matrix.add_apply, Matrix.smul_apply,
      u2Gen_def, smul_eq_mul, pauliSigma_zero, pauliSigma_one, pauliSigma_two, pauliSigma_three,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    (ring_nf; simp only [Complex.I_sq]; ring)

private lemma u2Coord_add (X Y : Matrix (Fin 2) (Fin 2) ℂ) (k : Fin 4) :
    u2Coord (X + Y) k = u2Coord X k + u2Coord Y k := by
  fin_cases k <;> simp only [u2Coord_def, Matrix.add_apply] <;> ring

private lemma u2Coord_smul (c : ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ) (k : Fin 4) :
    u2Coord (c • X) k = c * u2Coord X k := by
  fin_cases k <;> simp only [u2Coord_def, Matrix.smul_apply, smul_eq_mul] <;> ring

/-- Infinitesimal right regular action of $\gamma_k \in \mathfrak{u}(2)$. -/
def drU2Gen (k : Fin 4) (f : Matrix.unitaryGroup (Fin 2) ℂ → ℂ)
    (g : Matrix.unitaryGroup (Fin 2) ℂ) : ℂ :=
  deriv (fun t : ℝ ↦ f (g * u2OneParam k t)) 0

/-- Definitional expansion of `drU2Gen`. -/
theorem drU2Gen_def (k : Fin 4) (f : Matrix.unitaryGroup (Fin 2) ℂ → ℂ)
    (g : Matrix.unitaryGroup (Fin 2) ℂ) :
    drU2Gen k f g = deriv (fun t : ℝ ↦ f (g * u2OneParam k t)) 0 := (rfl)

/-- Infinitesimal left regular action of $\gamma_k \in \mathfrak{u}(2)$. -/
def dlU2Gen (k : Fin 4) (f : Matrix.unitaryGroup (Fin 2) ℂ → ℂ)
    (g : Matrix.unitaryGroup (Fin 2) ℂ) : ℂ :=
  deriv (fun t : ℝ ↦ f (u2OneParam k (-t) * g)) 0

/-- Definitional expansion of `dlU2Gen`. -/
theorem dlU2Gen_def (k : Fin 4) (f : Matrix.unitaryGroup (Fin 2) ℂ → ℂ)
    (g : Matrix.unitaryGroup (Fin 2) ℂ) :
    dlU2Gen k f g = deriv (fun t : ℝ ↦ f (u2OneParam k (-t) * g)) 0 := (rfl)

/-- Complexified infinitesimal right regular action $\mathrm{d}r(X)$ on $U(2)$. -/
def drU2 (X : Matrix (Fin 2) (Fin 2) ℂ) (f : Matrix.unitaryGroup (Fin 2) ℂ → ℂ)
    (g : Matrix.unitaryGroup (Fin 2) ℂ) : ℂ :=
  ∑ k : Fin 4, u2Coord X k * drU2Gen k f g

/-- Definitional expansion of `drU2`. -/
theorem drU2_def (X : Matrix (Fin 2) (Fin 2) ℂ) (f : Matrix.unitaryGroup (Fin 2) ℂ → ℂ)
    (g : Matrix.unitaryGroup (Fin 2) ℂ) :
    drU2 X f g = ∑ k : Fin 4, u2Coord X k * drU2Gen k f g := (rfl)

/-- Complexified infinitesimal left regular action $\mathrm{d}l(X)$ on $U(2)$. -/
def dlU2 (X : Matrix (Fin 2) (Fin 2) ℂ) (f : Matrix.unitaryGroup (Fin 2) ℂ → ℂ)
    (g : Matrix.unitaryGroup (Fin 2) ℂ) : ℂ :=
  ∑ k : Fin 4, u2Coord X k * dlU2Gen k f g

/-- Definitional expansion of `dlU2`. -/
theorem dlU2_def (X : Matrix (Fin 2) (Fin 2) ℂ) (f : Matrix.unitaryGroup (Fin 2) ℂ → ℂ)
    (g : Matrix.unitaryGroup (Fin 2) ℂ) :
    dlU2 X f g = ∑ k : Fin 4, u2Coord X k * dlU2Gen k f g := (rfl)

@[simp, grind =] theorem drU2_u2Gen (k : Fin 4) (f : Matrix.unitaryGroup (Fin 2) ℂ → ℂ)
    (g : Matrix.unitaryGroup (Fin 2) ℂ) : drU2 (u2Gen k) f g = drU2Gen k f g := by simp [drU2_def]

@[simp, grind =] theorem dlU2_u2Gen (k : Fin 4) (f : Matrix.unitaryGroup (Fin 2) ℂ → ℂ)
    (g : Matrix.unitaryGroup (Fin 2) ℂ) : dlU2 (u2Gen k) f g = dlU2Gen k f g := by simp [dlU2_def]

theorem drU2_add (X Y : Matrix (Fin 2) (Fin 2) ℂ) (f : Matrix.unitaryGroup (Fin 2) ℂ → ℂ)
    (g : Matrix.unitaryGroup (Fin 2) ℂ) : drU2 (X + Y) f g = drU2 X f g + drU2 Y f g := by
  simp only [drU2_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [u2Coord_add, add_mul]

theorem drU2_smul (c : ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ) (f : Matrix.unitaryGroup (Fin 2) ℂ → ℂ)
    (g : Matrix.unitaryGroup (Fin 2) ℂ) : drU2 (c • X) f g = c * drU2 X f g := by
  simp only [drU2_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [u2Coord_smul, mul_assoc]

theorem dlU2_add (X Y : Matrix (Fin 2) (Fin 2) ℂ) (f : Matrix.unitaryGroup (Fin 2) ℂ → ℂ)
    (g : Matrix.unitaryGroup (Fin 2) ℂ) : dlU2 (X + Y) f g = dlU2 X f g + dlU2 Y f g := by
  simp only [dlU2_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [u2Coord_add, add_mul]

theorem dlU2_smul (c : ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ) (f : Matrix.unitaryGroup (Fin 2) ℂ → ℂ)
    (g : Matrix.unitaryGroup (Fin 2) ℂ) : dlU2 (c • X) f g = c * dlU2 X f g := by
  simp only [dlU2_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [u2Coord_smul, mul_assoc]

private def u2GenTwoRate (j m₁ m₂ : ℚ) : ℝ :=
  if m₂ = m₁ + 1 then Real.sqrt (((j : ℝ) - m₁) * ((j : ℝ) + m₁ + 1)) / 2
  else if m₂ = m₁ - 1 then -Real.sqrt (((j : ℝ) + m₁) * ((j : ℝ) - m₁ + 1)) / 2
  else 0

private lemma sqrt_factorial_ratio (a b : ℕ) :
    Real.sqrt (((a + 1)! * b ! * a ! * (b + 1)! : ℕ) : ℝ) / ((b ! * a ! : ℕ) : ℝ) =
      Real.sqrt (((a + 1 : ℕ) : ℝ) * ((b + 1 : ℕ) : ℝ)) := by
  have hden : ((b ! * a ! : ℕ) : ℝ) ≠ 0 := by positivity
  have hrad : (((a + 1)! * b ! * a ! * (b + 1)! : ℕ) : ℝ) =
      ((b ! * a ! : ℕ) : ℝ) ^ 2 * (((a + 1 : ℕ) : ℝ) * ((b + 1 : ℕ) : ℝ)) := by
    rw [Nat.factorial_succ a, Nat.factorial_succ b]; push_cast; ring
  rw [hrad, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
    mul_div_cancel_left₀ _ hden]

private lemma hasDerivAt_sin_pow_mul_cos_pow_zero (k l : ℕ) :
    HasDerivAt (fun t : ℝ ↦ Real.sin (-t / 2) ^ k * Real.cos (-t / 2) ^ l)
      (if k = 1 then -(1 / 2 : ℝ) else 0) 0 := by
  have hneg : HasDerivAt (fun t : ℝ ↦ -t / 2) (-(1 / 2 : ℝ)) 0 :=
    ((hasDerivAt_id (0 : ℝ)).neg.div_const 2).congr_deriv (by norm_num)
  have hs : HasDerivAt (fun t : ℝ ↦ Real.sin (-t / 2)) (-(1 / 2 : ℝ)) 0 :=
    hneg.sin.congr_deriv (by norm_num)
  have hc : HasDerivAt (fun t : ℝ ↦ Real.cos (-t / 2)) 0 0 :=
    hneg.cos.congr_deriv (by norm_num)
  rcases k with _ | _ | r
  · exact (hc.pow l).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by simp)
      |>.congr_deriv (by simp)
  · exact (hs.mul (hc.pow l)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by simp)
      |>.congr_deriv (by norm_num)
  · exact ((hs.pow (r + 2)).mul (hc.pow l)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by simp)
      |>.congr_deriv (by simp [zero_pow (Nat.succ_ne_zero r)])

private lemma hasDerivAt_wignerSmallD_neg_zero {j m₁ m₂ : ℚ} (hj : ∃ d : ℕ, j = (d : ℚ) / 2)
    (hm₁ : IsWeight j m₁) (hm₂ : IsWeight j m₂) :
    HasDerivAt (fun t : ℝ ↦ wignerNormC j m₁ * wignerNormC j m₂ * wignerSmallD j m₁ m₂ (-t))
      (u2GenTwoRate j m₁ m₂) 0 := by
  obtain ⟨d, rfl⟩ := hj; obtain ⟨p₁, hp₁d, rfl⟩ := weight_half_params hm₁
  obtain ⟨p₂, hp₂d, rfl⟩ := weight_half_params hm₂
  let R : ℝ := Real.sqrt ((p₁ ! * (d - p₁)! * p₂ ! * (d - p₂)! : ℕ) : ℝ)
  let c : ℕ → ℝ := fun q ↦ (-1 : ℝ) ^ Int.toNat ((p₁ : ℤ) - p₂ + q) *
    invFact ((d : ℤ) - p₁ - q) * invFact (q : ℤ) * invFact ((p₁ : ℤ) - p₂ + q) *
    invFact ((p₂ : ℤ) - q)
  have hfn : (fun t : ℝ ↦ wignerNormC ((d : ℚ) / 2) ((d : ℚ) / 2 - p₁) *
      wignerNormC ((d : ℚ) / 2) ((d : ℚ) / 2 - p₂) *
      wignerSmallD ((d : ℚ) / 2) ((d : ℚ) / 2 - p₁) ((d : ℚ) / 2 - p₂) (-t)) =
      fun t : ℝ ↦ R * ∑ q ∈ Finset.Icc 0 d, c q *
        (Real.sin (-t / 2) ^ Int.toNat ((p₁ : ℤ) - p₂ + 2 * q) *
          Real.cos (-t / 2) ^ Int.toNat ((d : ℤ) - p₁ + p₂ - 2 * q)) := funext fun t ↦ by
    rw [wignerNormC_half hp₁d, wignerNormC_half hp₂d, ← Real.sqrt_mul (by positivity),
      show ((p₁ ! * (d - p₁)! : ℕ) : ℝ) * ((p₂ ! * (d - p₂)! : ℕ) : ℝ) =
        ((p₁ ! * (d - p₁)! * p₂ ! * (d - p₂)! : ℕ) : ℝ) by push_cast; ring,
      wignerSmallD_eq_wTerm_sum hp₁d hp₂d (-t) hp₂d]
    congr 1; exact Finset.sum_congr rfl fun q _ ↦ by dsimp only [wTerm, c]; ring
  have hd_sum : HasDerivAt (fun t : ℝ ↦ R * ∑ q ∈ Finset.Icc 0 d, c q *
        (Real.sin (-t / 2) ^ Int.toNat ((p₁ : ℤ) - p₂ + 2 * q) *
          Real.cos (-t / 2) ^ Int.toNat ((d : ℤ) - p₁ + p₂ - 2 * q)))
      (R * ∑ q ∈ Finset.Icc 0 d,
        c q * (if Int.toNat ((p₁ : ℤ) - p₂ + 2 * q) = 1 then -(1 / 2 : ℝ) else 0)) 0 :=
    (HasDerivAt.fun_sum fun q _ ↦ (hasDerivAt_sin_pow_mul_cos_pow_zero _ _).const_mul _).const_mul _
  rw [hfn]; refine hd_sum.congr_deriv ?_; dsimp only [u2GenTwoRate, R, c]
  by_cases h1 : (d : ℚ) / 2 - p₂ = ((d : ℚ) / 2 - p₁) + 1
  · have hp₁_eq : p₁ = p₂ + 1 := by exact_mod_cast show (p₁ : ℚ) = p₂ + 1 by linarith
    rw [ite_true_eq h1, Finset.sum_eq_single 0]
    · subst hp₁_eq
      have hds : d - p₂ = (d - (p₂ + 1)) + 1 := by omega
      rw [show ((p₂ + 1 : ℕ) : ℤ) - p₂ + ((0 : ℕ) : ℤ) = 1 by omega,
        show ((p₂ + 1 : ℕ) : ℤ) - p₂ + 2 * ((0 : ℕ) : ℤ) = 1 by omega, Int.toNat_one,
        ite_true_eq rfl, show (d : ℤ) - (p₂ + 1 : ℕ) - (0 : ℕ) = ((d - (p₂ + 1) : ℕ) : ℤ) by omega,
        show ((p₂ : ℤ) - (0 : ℕ)) = (p₂ : ℤ) by omega]
      simp only [invFact, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast, zero_le_one]
      have harg1 : (((p₂ + 1 : ℕ) : ℝ) * ((d - (p₂ + 1) + 1 : ℕ) : ℝ)) =
          ((((d : ℚ) / 2 : ℚ) : ℝ) - (((d : ℚ) / 2 - (p₂ + 1 : ℕ) : ℚ) : ℝ)) *
            (((((d : ℚ) / 2 : ℚ) : ℝ) + (((d : ℚ) / 2 - (p₂ + 1 : ℕ) : ℚ) : ℝ)) + 1) := by
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega : p₂ + 1 ≤ d)]; push_cast; ring
      have hfac := sqrt_factorial_ratio p₂ (d - (p₂ + 1))
      rw [show (d - (p₂ + 1) + 1)! = (d - p₂)! by rw [← hds]] at hfac
      rw [show Real.sqrt (((p₂ + 1)! * (d - (p₂ + 1))! * p₂ ! * (d - p₂)! : ℕ) : ℝ) *
          ((-1) ^ 1 * ((d - (p₂ + 1))! : ℝ)⁻¹ * ((0 : ℕ)! : ℝ)⁻¹ *
            ((Int.toNat 1)! : ℝ)⁻¹ * (p₂ ! : ℝ)⁻¹ * -(1 / 2)) =
          (Real.sqrt (((p₂ + 1)! * (d - (p₂ + 1))! * p₂ ! * (d - p₂)! : ℕ) : ℝ) /
            (((d - (p₂ + 1))! * p₂ ! : ℕ) : ℝ)) / 2 by
              rw [Int.toNat_one, Nat.factorial_zero, Nat.factorial_one]; push_cast; ring,
        hfac, harg1]
    · intro q hq hq0; rw [Finset.mem_Icc] at hq
      rw [ite_false_eq (by omega : Int.toNat ((p₁ : ℤ) - p₂ + 2 * q) ≠ 1), mul_zero]
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩))
  · by_cases h2 : (d : ℚ) / 2 - p₂ = ((d : ℚ) / 2 - p₁) - 1
    · have hp₂_eq : p₂ = p₁ + 1 := by exact_mod_cast show (p₂ : ℚ) = p₁ + 1 by linarith
      rw [ite_false_eq h1, ite_true_eq h2, Finset.sum_eq_single 1]
      · subst hp₂_eq
        have hds : d - p₁ = (d - (p₁ + 1)) + 1 := by omega
        rw [show (p₁ : ℤ) - ((p₁ + 1 : ℕ) : ℤ) + ((1 : ℕ) : ℤ) = 0 by omega,
          show (p₁ : ℤ) - ((p₁ + 1 : ℕ) : ℤ) + 2 * ((1 : ℕ) : ℤ) = 1 by omega,
          Int.toNat_zero, Int.toNat_one, ite_true_eq rfl,
          show (d : ℤ) - p₁ - (1 : ℕ) = ((d - (p₁ + 1) : ℕ) : ℤ) by omega,
          show ((p₁ + 1 : ℕ) : ℤ) - (1 : ℕ) = (p₁ : ℤ) by omega]
        simp only [invFact, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast, le_refl]
        have harg2 : (((d - (p₁ + 1) + 1 : ℕ) : ℝ) * ((p₁ + 1 : ℕ) : ℝ)) =
            ((((d : ℚ) / 2 : ℚ) : ℝ) + (((d : ℚ) / 2 - p₁ : ℚ) : ℝ)) *
              (((((d : ℚ) / 2 : ℚ) : ℝ) - (((d : ℚ) / 2 - p₁ : ℚ) : ℝ)) + 1) := by
          rw [Nat.cast_add, Nat.cast_sub (by omega : p₁ + 1 ≤ d)]; push_cast; ring
        have hfac := sqrt_factorial_ratio (d - (p₁ + 1)) p₁
        rw [show (d - (p₁ + 1) + 1)! = (d - p₁)! by rw [← hds]] at hfac
        rw [show Real.sqrt ((p₁ ! * (d - p₁)! * (p₁ + 1)! * (d - (p₁ + 1))! : ℕ) : ℝ) *
            ((-1) ^ 0 * ((d - (p₁ + 1))! : ℝ)⁻¹ * ((1 : ℕ)! : ℝ)⁻¹ *
              ((Int.toNat 0)! : ℝ)⁻¹ * (p₁ ! : ℝ)⁻¹ * -(1 / 2)) =
            -(Real.sqrt (((d - p₁)! * p₁ ! * (d - (p₁ + 1))! * (p₁ + 1)! : ℕ) : ℝ) /
              ((p₁ ! * (d - (p₁ + 1))! : ℕ) : ℝ)) / 2 by
                rw [Int.toNat_zero, Nat.factorial_zero, Nat.factorial_one,
                  show (d - p₁)! * p₁ ! * (d - (p₁ + 1))! * (p₁ + 1)! =
                    p₁ ! * (d - p₁)! * (p₁ + 1)! * (d - (p₁ + 1))! by ring]
                push_cast; ring, hfac, harg2]
      · intro q hq hq1; rw [Finset.mem_Icc] at hq
        rw [ite_false_eq (by omega : Int.toNat ((p₁ : ℤ) - p₂ + 2 * q) ≠ 1), mul_zero]
      · exact fun hnot ↦ False.elim (hnot (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
    · have hpne1 : p₁ ≠ p₂ + 1 := fun h ↦
        h1 (by have : (p₁ : ℚ) = p₂ + 1 := by exact_mod_cast h
               linarith)
      have hpne2 : p₂ ≠ p₁ + 1 := fun h ↦
        h2 (by have : (p₂ : ℚ) = p₁ + 1 := by exact_mod_cast h
               linarith)
      rw [ite_false_eq h1, ite_false_eq h2, Finset.sum_eq_zero, mul_zero]
      intro q hq; rw [Finset.mem_Icc] at hq
      by_cases hq_exp : Int.toNat ((p₁ : ℤ) - p₂ + 2 * q) = 1
      · rcases (show (p₁ : ℤ) - p₂ + q < 0 ∨ 0 ≤ (p₁ : ℤ) - p₂ + q by omega) with h | h
        · rw [invFact_neg_of_lt_zero h]; ring
        · exfalso; omega
      · rw [ite_false_eq hq_exp, mul_zero]

private lemma hasDerivAt_wignerD_u2OneParam_zero {j n m₁ m₂ : ℚ} (hsc : IsSpinCharge j n)
    (hm₁ : IsWeight j m₁) (hm₂ : IsWeight j m₂) :
    HasDerivAt (fun t : ℝ ↦ wignerD j n m₁ m₂ (u2OneParam 0 t))
      (if m₁ = m₂ then -(I * (n : ℂ)) else 0) 0 := by
  have heq : (fun t : ℝ ↦ wignerD j n m₁ m₂ (u2OneParam 0 t)) =
      fun t : ℝ ↦ if m₁ = m₂ then cexp (-(I * (n : ℂ)) * t) else 0 := funext fun t ↦ by
    simpa only [u2OneParam_zero, mul_one, Complex.ofReal_zero, mul_zero, add_zero, neg_mul] using
      wignerD_u2OneParam_zero_mul_three hsc hm₁ hm₂ t 0
  rw [heq]; split_ifs
  · exact (((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul (-(I * (n : ℂ)))).cexp).congr_deriv
      (by simp)
  · exact hasDerivAt_const 0 0

private lemma hasDerivAt_wignerD_u2OneParam_three {j n m₁ m₂ : ℚ} (hsc : IsSpinCharge j n)
    (hm₁ : IsWeight j m₁) (hm₂ : IsWeight j m₂) :
    HasDerivAt (fun t : ℝ ↦ wignerD j n m₁ m₂ (u2OneParam 3 t))
      (if m₁ = m₂ then -(I * (m₁ : ℂ)) else 0) 0 := by
  have heq : (fun t : ℝ ↦ wignerD j n m₁ m₂ (u2OneParam 3 t)) =
      fun t : ℝ ↦ if m₁ = m₂ then cexp (-(I * (m₁ : ℂ)) * t) else 0 := funext fun t ↦ by
    simpa only [u2OneParam_zero, one_mul, Complex.ofReal_zero, mul_zero, zero_add, neg_mul] using
      wignerD_u2OneParam_zero_mul_three hsc hm₁ hm₂ 0 t
  rw [heq]; split_ifs
  · exact (((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul (-(I * (m₁ : ℂ)))).cexp).congr_deriv
      (by simp)
  · exact hasDerivAt_const 0 0

private lemma hasDerivAt_wignerD_u2OneParam_two {j n m₁ m₂ : ℚ} (hsc : IsSpinCharge j n)
    (hm₁ : IsWeight j m₁) (hm₂ : IsWeight j m₂) :
    HasDerivAt (fun t : ℝ ↦ wignerD j n m₁ m₂ (u2OneParam 2 t)) (u2GenTwoRate j m₁ m₂ : ℂ) 0 := by
  have heq : (fun t : ℝ ↦ wignerD j n m₁ m₂ (u2OneParam 2 t)) =
      fun t : ℝ ↦ ((wignerNormC j m₁ * wignerNormC j m₂ * wignerSmallD j m₁ m₂ (-t) : ℝ) : ℂ) :=
    funext fun t ↦ by
      rw [show u2OneParam 2 t = u2Euler 0 0 (-t) 0 by simp [u2Euler_def],
        wignerD_u2Euler hsc hm₁ hm₂]
      simp only [Complex.ofReal_zero, mul_zero, add_zero, Complex.exp_zero, mul_one,
        Complex.ofReal_mul]
  rw [heq]
  exact (hasDerivAt_wignerSmallD_neg_zero ((isSpinCharge_iff _ _).mp hsc).1 hm₁ hm₂).ofReal_comp

private lemma hasDerivAt_wignerD_u2OneParam_one {j n m₁ m₂ : ℚ} (hsc : IsSpinCharge j n)
    (hm₁ : IsWeight j m₁) (hm₂ : IsWeight j m₂) :
    HasDerivAt (fun t : ℝ ↦ wignerD j n m₁ m₂ (u2OneParam 1 t))
      (I * (if m₂ = m₁ + 1 then Real.sqrt (((j : ℝ) - m₁) * ((j : ℝ) + m₁ + 1)) / 2
            else if m₂ = m₁ - 1 then Real.sqrt (((j : ℝ) + m₁) * ((j : ℝ) - m₁ + 1)) / 2
            else 0 : ℝ)) 0 := by
  obtain ⟨hj, _⟩ := (isSpinCharge_iff _ _).mp hsc
  have hdiag : ∀ (m_a m_b : ℚ) (β : ℝ), IsWeight j m_a → IsWeight j m_b →
      wignerD j n m_a m_b (u2OneParam 3 β) =
        if m_a = m_b then cexp (-(I * (m_a : ℂ) * β)) else 0 := fun m_a m_b β ha hb ↦ by
    simpa only [u2OneParam_zero, one_mul, Complex.ofReal_zero, mul_zero, zero_add] using
      wignerD_u2OneParam_zero_mul_three hsc ha hb 0 β
  have heq : (fun t : ℝ ↦ wignerD j n m₁ m₂ (u2OneParam 1 t)) =
      fun t : ℝ ↦ cexp (I * ((m₂ : ℂ) - m₁) * ((Real.pi / 2 : ℝ) : ℂ)) *
        wignerD j n m₁ m₂ (u2OneParam 2 t) := funext fun t ↦ by
    rw [← u2_comm2_group t, wignerD_mul hsc hm₁ hm₂, Finset.sum_eq_single m₂]
    · rw [wignerD_mul hsc hm₁ hm₂, Finset.sum_eq_single m₁]
      · rw [hdiag m₁ m₁ (Real.pi / 2) hm₁ hm₁, hdiag m₂ m₂ (-Real.pi / 2) hm₂ hm₂,
          ite_true_eq rfl, ite_true_eq rfl,
          show ∀ a b c : ℂ, a * b * c = (a * c) * b by intros; ring, ← Complex.exp_add]
        congr 2; push_cast; ring
      · intro m₃ hm₃ hne
        rw [hdiag m₁ m₃ (Real.pi / 2) hm₁ ((mem_weightFinset_iff hj).mp hm₃),
          ite_false_eq hne.symm, zero_mul]
      · exact fun hnot ↦ False.elim (hnot ((mem_weightFinset_iff hj).mpr hm₁))
    · intro m₃ hm₃ hne
      rw [hdiag m₃ m₂ (-Real.pi / 2) ((mem_weightFinset_iff hj).mp hm₃) hm₂,
        ite_false_eq hne, mul_zero]
    · exact fun hnot ↦ False.elim (hnot ((mem_weightFinset_iff hj).mpr hm₂))
  rw [heq]; refine ((hasDerivAt_wignerD_u2OneParam_two hsc hm₁ hm₂).const_mul _).congr_deriv ?_
  dsimp only [u2GenTwoRate]
  by_cases h1 : m₂ = m₁ + 1
  · have hpi : cexp (I * ((m₂ : ℂ) - m₁) * ((Real.pi / 2 : ℝ) : ℂ)) = I := by
      rw [h1, show ((m₁ + 1 : ℚ) : ℂ) - m₁ = 1 by push_cast; ring,
        show I * 1 * ((Real.pi / 2 : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * I by ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
        Real.sin_pi_div_two]; simp
    rw [ite_true_eq h1, ite_true_eq h1, hpi]
  · by_cases h2 : m₂ = m₁ - 1
    · have hpi : cexp (I * ((m₂ : ℂ) - m₁) * ((Real.pi / 2 : ℝ) : ℂ)) = -I := by
        rw [h2, show ((m₁ - 1 : ℚ) : ℂ) - m₁ = -1 by push_cast; ring,
          show I * (-1) * ((Real.pi / 2 : ℝ) : ℂ) = ((-(Real.pi / 2) : ℝ) : ℂ) * I by
            push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
      rw [ite_false_eq h1, ite_true_eq h2, ite_false_eq h1, ite_true_eq h2, hpi]; push_cast; ring
    · rw [ite_false_eq h1, ite_false_eq h2, ite_false_eq h1, ite_false_eq h2]; simp

private lemma hasDerivAt_wignerD_right_of_sum {j n m₁ m₂ : ℚ} (k : Fin 4) (hsc : IsSpinCharge j n)
    (hm₁ : IsWeight j m₁) (hm₂ : IsWeight j m₂) (dOf : ℚ → ℂ)
    (hd : ∀ m₃, IsWeight j m₃ →
      HasDerivAt (fun t : ℝ ↦ wignerD j n m₃ m₂ (u2OneParam k t)) (dOf m₃) 0)
    (g : Matrix.unitaryGroup (Fin 2) ℂ) :
    HasDerivAt (fun t : ℝ ↦ wignerD j n m₁ m₂ (g * u2OneParam k t))
      (∑ m₃ ∈ weightFinset j, wignerD j n m₁ m₃ g * dOf m₃) 0 := by
  obtain ⟨hj, _⟩ := (isSpinCharge_iff _ _).mp hsc
  rw [show (fun t : ℝ ↦ wignerD j n m₁ m₂ (g * u2OneParam k t)) =
      fun t : ℝ ↦ ∑ m₃ ∈ weightFinset j, wignerD j n m₁ m₃ g *
        wignerD j n m₃ m₂ (u2OneParam k t) from funext fun t ↦ wignerD_mul hsc hm₁ hm₂ g _]
  exact HasDerivAt.fun_sum fun m₃ hm₃ ↦ (hd m₃ ((mem_weightFinset_iff hj).mp hm₃)).const_mul _

private lemma hasDerivAt_wignerD_left_of_sum {j n m₁ m₂ : ℚ} (k : Fin 4) (hsc : IsSpinCharge j n)
    (hm₁ : IsWeight j m₁) (hm₂ : IsWeight j m₂) (dOf : ℚ → ℂ)
    (hd : ∀ m₃, IsWeight j m₃ →
      HasDerivAt (fun t : ℝ ↦ wignerD j n m₁ m₃ (u2OneParam k t)) (dOf m₃) 0)
    (g : Matrix.unitaryGroup (Fin 2) ℂ) :
    HasDerivAt (fun t : ℝ ↦ wignerD j n m₁ m₂ (u2OneParam k (-t) * g))
      (∑ m₃ ∈ weightFinset j, -dOf m₃ * wignerD j n m₃ m₂ g) 0 := by
  obtain ⟨hj, _⟩ := (isSpinCharge_iff _ _).mp hsc
  rw [show (fun t : ℝ ↦ wignerD j n m₁ m₂ (u2OneParam k (-t) * g)) =
      fun t : ℝ ↦ ∑ m₃ ∈ weightFinset j,
        wignerD j n m₁ m₃ (u2OneParam k (-t)) * wignerD j n m₃ m₂ g from
      funext fun t ↦ wignerD_mul hsc hm₁ hm₂ _ g]
  refine HasDerivAt.fun_sum fun m₃ hm₃ ↦ ?_
  have h1 : HasDerivAt (fun t : ℝ ↦ wignerD j n m₁ m₃ (u2OneParam k t)) (dOf m₃) (-0) := by
    rw [neg_zero]; exact hd m₃ ((mem_weightFinset_iff hj).mp hm₃)
  exact ((HasDerivAt.scomp (0 : ℝ) h1 (hasDerivAt_neg (0 : ℝ))).congr_deriv
    (by simp)).mul_const _

private lemma wignerD_eq_zero_of_not_mem {j n m₁ m₂ : ℚ}
    (hnot : ¬(m₁ ∈ weightFinset j ∧ m₂ ∈ weightFinset j)) (g : Matrix.unitaryGroup (Fin 2) ℂ) :
    wignerD j n m₁ m₂ g = 0 := by
  rw [wignerD_def]; split_ifs with h
  · exact False.elim (hnot ⟨h.2.2.2.1, h.2.2.2.2⟩)
  · rfl

/-- Differentiability along right one-parameter translates of `wignerD`. -/
theorem differentiableAt_wignerD_right_u2OneParam {j n m₁ m₂ : ℚ} (hsc : IsSpinCharge j n)
    (hm₁ : IsWeight j m₁) (hm₂ : IsWeight j m₂) (k : Fin 4) (g : Matrix.unitaryGroup (Fin 2) ℂ) :
    DifferentiableAt ℝ (fun t : ℝ ↦ wignerD j n m₁ m₂ (g * u2OneParam k t)) 0 := by
  fin_cases k
  · exact (hasDerivAt_wignerD_right_of_sum 0 hsc hm₁ hm₂ _
      (fun m₃ hm₃ ↦ hasDerivAt_wignerD_u2OneParam_zero hsc hm₃ hm₂) g).differentiableAt
  · exact (hasDerivAt_wignerD_right_of_sum 1 hsc hm₁ hm₂ _
      (fun m₃ hm₃ ↦ hasDerivAt_wignerD_u2OneParam_one hsc hm₃ hm₂) g).differentiableAt
  · exact (hasDerivAt_wignerD_right_of_sum 2 hsc hm₁ hm₂ _
      (fun m₃ hm₃ ↦ hasDerivAt_wignerD_u2OneParam_two hsc hm₃ hm₂) g).differentiableAt
  · exact (hasDerivAt_wignerD_right_of_sum 3 hsc hm₁ hm₂ _
      (fun m₃ hm₃ ↦ hasDerivAt_wignerD_u2OneParam_three hsc hm₃ hm₂) g).differentiableAt

/-- Differentiability along left one-parameter translates of `wignerD`. -/
theorem differentiableAt_wignerD_left_u2OneParam {j n m₁ m₂ : ℚ} (hsc : IsSpinCharge j n)
    (hm₁ : IsWeight j m₁) (hm₂ : IsWeight j m₂) (k : Fin 4) (g : Matrix.unitaryGroup (Fin 2) ℂ) :
    DifferentiableAt ℝ (fun t : ℝ ↦ wignerD j n m₁ m₂ (u2OneParam k (-t) * g)) 0 := by
  fin_cases k
  · exact (hasDerivAt_wignerD_left_of_sum 0 hsc hm₁ hm₂ _
      (fun m₃ hm₃ ↦ hasDerivAt_wignerD_u2OneParam_zero hsc hm₁ hm₃) g).differentiableAt
  · exact (hasDerivAt_wignerD_left_of_sum 1 hsc hm₁ hm₂ _
      (fun m₃ hm₃ ↦ hasDerivAt_wignerD_u2OneParam_one hsc hm₁ hm₃) g).differentiableAt
  · exact (hasDerivAt_wignerD_left_of_sum 2 hsc hm₁ hm₂ _
      (fun m₃ hm₃ ↦ hasDerivAt_wignerD_u2OneParam_two hsc hm₁ hm₃) g).differentiableAt
  · exact (hasDerivAt_wignerD_left_of_sum 3 hsc hm₁ hm₂ _
      (fun m₃ hm₃ ↦ hasDerivAt_wignerD_u2OneParam_three hsc hm₁ hm₃) g).differentiableAt

/-- Leibniz rule for the complexified right regular action `drU2`. -/
theorem drU2_mul {f₁ f₂ : Matrix.unitaryGroup (Fin 2) ℂ → ℂ} (X : Matrix (Fin 2) (Fin 2) ℂ)
    (g : Matrix.unitaryGroup (Fin 2) ℂ)
    (hf₁ : ∀ k : Fin 4, DifferentiableAt ℝ (fun t : ℝ ↦ f₁ (g * u2OneParam k t)) 0)
    (hf₂ : ∀ k : Fin 4, DifferentiableAt ℝ (fun t : ℝ ↦ f₂ (g * u2OneParam k t)) 0) :
    drU2 X (fun x ↦ f₁ x * f₂ x) g = drU2 X f₁ g * f₂ g + f₁ g * drU2 X f₂ g := by
  simp only [drU2_def, drU2Gen_def, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hd := (hf₁ k).hasDerivAt.mul (hf₂ k).hasDerivAt
  rw [u2OneParam_zero, mul_one] at hd
  change u2Coord X k * deriv ((fun t : ℝ ↦ f₁ (g * u2OneParam k t)) *
      (fun t : ℝ ↦ f₂ (g * u2OneParam k t))) 0 = _
  rw [hd.deriv]; ring

/-- Leibniz rule for the complexified left regular action `dlU2`. -/
theorem dlU2_mul {f₁ f₂ : Matrix.unitaryGroup (Fin 2) ℂ → ℂ} (X : Matrix (Fin 2) (Fin 2) ℂ)
    (g : Matrix.unitaryGroup (Fin 2) ℂ)
    (hf₁ : ∀ k : Fin 4, DifferentiableAt ℝ (fun t : ℝ ↦ f₁ (u2OneParam k (-t) * g)) 0)
    (hf₂ : ∀ k : Fin 4, DifferentiableAt ℝ (fun t : ℝ ↦ f₂ (u2OneParam k (-t) * g)) 0) :
    dlU2 X (fun x ↦ f₁ x * f₂ x) g = dlU2 X f₁ g * f₂ g + f₁ g * dlU2 X f₂ g := by
  simp only [dlU2_def, dlU2Gen_def, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hd := (hf₁ k).hasDerivAt.mul (hf₂ k).hasDerivAt
  rw [neg_zero, u2OneParam_zero, one_mul] at hd
  change u2Coord X k * deriv ((fun t : ℝ ↦ f₁ (u2OneParam k (-t) * g)) *
      (fun t : ℝ ↦ f₂ (u2OneParam k (-t) * g))) 0 = _
  rw [hd.deriv]; ring

/-- Right regular action of $\gamma_0$:
$\mathrm{d}r(\gamma_0) W^{(j,n)}_{m_1,m_2} = -i n W^{(j,n)}_{m_1,m_2}$. -/
theorem drU2_u2Gen_zero {j n m₁ m₂ : ℚ} (hsc : IsSpinCharge j n)
    (hm₁ : IsWeight j m₁) (hm₂ : IsWeight j m₂) (g : Matrix.unitaryGroup (Fin 2) ℂ) :
    drU2 (u2Gen 0) (wignerD j n m₁ m₂) g = -I * (n : ℂ) * wignerD j n m₁ m₂ g := by
  rw [drU2_u2Gen, drU2Gen_def, (hasDerivAt_wignerD_right_of_sum 0 hsc hm₁ hm₂ _
      (fun m₃ hm₃ ↦ hasDerivAt_wignerD_u2OneParam_zero hsc hm₃ hm₂) g).deriv,
    Finset.sum_eq_single m₂]
  · simp only [↓reduceIte]; ring
  · intro m₃ _ hne; rw [ite_false_eq hne, mul_zero]
  · exact fun hn ↦ False.elim
      (hn ((mem_weightFinset_iff ((isSpinCharge_iff _ _).mp hsc).1).mpr hm₂))

/-- Left regular action of $\gamma_0$:
$\mathrm{d}l(\gamma_0) W^{(j,n)}_{m_1,m_2} = i n W^{(j,n)}_{m_1,m_2}$. -/
theorem dlU2_u2Gen_zero {j n m₁ m₂ : ℚ} (hsc : IsSpinCharge j n)
    (hm₁ : IsWeight j m₁) (hm₂ : IsWeight j m₂) (g : Matrix.unitaryGroup (Fin 2) ℂ) :
    dlU2 (u2Gen 0) (wignerD j n m₁ m₂) g = I * (n : ℂ) * wignerD j n m₁ m₂ g := by
  rw [dlU2_u2Gen, dlU2Gen_def, (hasDerivAt_wignerD_left_of_sum 0 hsc hm₁ hm₂ _
      (fun m₃ hm₃ ↦ hasDerivAt_wignerD_u2OneParam_zero hsc hm₁ hm₃) g).deriv,
    Finset.sum_eq_single m₁]
  · simp only [↓reduceIte]; ring
  · intro m₃ _ hne; rw [ite_false_eq hne.symm, neg_zero, zero_mul]
  · exact fun hn ↦ False.elim
      (hn ((mem_weightFinset_iff ((isSpinCharge_iff _ _).mp hsc).1).mpr hm₁))

/-- Right regular action of $\gamma_3$:
$\mathrm{d}r(\gamma_3) W^{(j,n)}_{m_1,m_2} = -i m_2 W^{(j,n)}_{m_1,m_2}$. -/
theorem drU2_u2Gen_three {j n m₁ m₂ : ℚ} (hsc : IsSpinCharge j n)
    (hm₁ : IsWeight j m₁) (hm₂ : IsWeight j m₂) (g : Matrix.unitaryGroup (Fin 2) ℂ) :
    drU2 (u2Gen 3) (wignerD j n m₁ m₂) g = -I * (m₂ : ℂ) * wignerD j n m₁ m₂ g := by
  rw [drU2_u2Gen, drU2Gen_def, (hasDerivAt_wignerD_right_of_sum 3 hsc hm₁ hm₂ _
      (fun m₃ hm₃ ↦ hasDerivAt_wignerD_u2OneParam_three hsc hm₃ hm₂) g).deriv,
    Finset.sum_eq_single m₂]
  · simp only [↓reduceIte]; ring
  · intro m₃ _ hne; rw [ite_false_eq hne, mul_zero]
  · exact fun hn ↦ False.elim
      (hn ((mem_weightFinset_iff ((isSpinCharge_iff _ _).mp hsc).1).mpr hm₂))

/-- Left regular action of $\gamma_3$:
$\mathrm{d}l(\gamma_3) W^{(j,n)}_{m_1,m_2} = i m_1 W^{(j,n)}_{m_1,m_2}$. -/
theorem dlU2_u2Gen_three {j n m₁ m₂ : ℚ} (hsc : IsSpinCharge j n)
    (hm₁ : IsWeight j m₁) (hm₂ : IsWeight j m₂) (g : Matrix.unitaryGroup (Fin 2) ℂ) :
    dlU2 (u2Gen 3) (wignerD j n m₁ m₂) g = I * (m₁ : ℂ) * wignerD j n m₁ m₂ g := by
  rw [dlU2_u2Gen, dlU2Gen_def, (hasDerivAt_wignerD_left_of_sum 3 hsc hm₁ hm₂ _
      (fun m₃ hm₃ ↦ hasDerivAt_wignerD_u2OneParam_three hsc hm₁ hm₃) g).deriv,
    Finset.sum_eq_single m₁]
  · simp only [↓reduceIte]; ring
  · intro m₃ _ hne; rw [ite_false_eq hne.symm, neg_zero, zero_mul]
  · exact fun hn ↦ False.elim
      (hn ((mem_weightFinset_iff ((isSpinCharge_iff _ _).mp hsc).1).mpr hm₁))

private lemma drU2_ladder (s : ℝ) (hs : s = 1 ∨ s = -1) {j n m₁ m₂ : ℚ} (hsc : IsSpinCharge j n)
    (hm₁ : IsWeight j m₁) (hm₂ : IsWeight j m₂) (g : Matrix.unitaryGroup (Fin 2) ℂ) :
    drU2 (u2Gen 1 + ((s : ℂ) * I) • u2Gen 2) (wignerD j n m₁ m₂) g =
      I * (Real.sqrt (((j : ℝ) + s * m₂) * ((j : ℝ) - s * m₂ + 1)) : ℂ) *
        wignerD j n m₁ (if s = 1 then m₂ - 1 else m₂ + 1) g := by
  rw [drU2_add, drU2_smul, drU2_u2Gen, drU2_u2Gen, drU2Gen_def, drU2Gen_def,
    (hasDerivAt_wignerD_right_of_sum 1 hsc hm₁ hm₂ _
      (fun m₃ hm₃ ↦ hasDerivAt_wignerD_u2OneParam_one hsc hm₃ hm₂) g).deriv,
    (hasDerivAt_wignerD_right_of_sum 2 hsc hm₁ hm₂ _
      (fun m₃ hm₃ ↦ hasDerivAt_wignerD_u2OneParam_two hsc hm₃ hm₂) g).deriv,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  let tgt : ℚ := if s = 1 then m₂ - 1 else m₂ + 1
  have hcongr : ∑ m₃ ∈ weightFinset j,
      (wignerD j n m₁ m₃ g *
          (I * (if m₂ = m₃ + 1 then Real.sqrt (((j : ℝ) - m₃) * ((j : ℝ) + m₃ + 1)) / 2
                else if m₂ = m₃ - 1 then Real.sqrt (((j : ℝ) + m₃) * ((j : ℝ) - m₃ + 1)) / 2
                else 0 : ℝ)) +
        (s : ℂ) * I * (wignerD j n m₁ m₃ g * (u2GenTwoRate j m₃ m₂ : ℂ))) =
      ∑ m₃ ∈ weightFinset j, if m₃ = tgt then
        I * (Real.sqrt (((j : ℝ) + s * m₂) * ((j : ℝ) - s * m₂ + 1)) : ℂ) * wignerD j n m₁ m₃ g
      else 0 := Finset.sum_congr rfl fun m₃ _ ↦ by
    dsimp only [u2GenTwoRate]; rcases hs with rfl | rfl
    · rw [show tgt = m₂ - 1 from ite_true_eq rfl _ _]
      split_ifs with h1 h2 h3 h4
      · rw [h2, show ((j : ℝ) - ((m₂ - 1 : ℚ) : ℝ)) * ((j : ℝ) + ((m₂ - 1 : ℚ) : ℝ) + 1) =
            ((j : ℝ) + 1 * m₂) * ((j : ℝ) - 1 * m₂ + 1) by push_cast; ring]
        push_cast; ring
      · exact False.elim (h2 (by linarith))
      · exfalso; linarith
      · push_cast; ring
      · exact False.elim (h1 (by linarith))
      · push_cast; ring
    · rw [show tgt = m₂ + 1 from ite_false_eq (by norm_num : (-1 : ℝ) ≠ 1) _ _]
      split_ifs with h1 h2 h3 h4
      · exfalso; linarith
      · push_cast; ring
      · rw [h3, show ((j : ℝ) + (-1 : ℝ) * ((m₃ - 1 : ℚ) : ℝ)) *
            ((j : ℝ) - (-1 : ℝ) * ((m₃ - 1 : ℚ) : ℝ) + 1) =
            ((j : ℝ) + m₃) * ((j : ℝ) - m₃ + 1) by push_cast; ring]
        push_cast; ring
      · exact False.elim (h4 (by linarith))
      · exact False.elim (h3 (by linarith))
      · push_cast; ring
  rw [hcongr]
  by_cases hmem : tgt ∈ weightFinset j
  · rw [Finset.sum_eq_single tgt]
    · simp only [↓reduceIte]; rfl
    · intro m₃ _ hne; exact ite_false_eq hne _ _
    · exact fun hnot ↦ False.elim (hnot hmem)
  · rw [Finset.sum_eq_zero (fun m₃ hm₃ ↦ ite_false_eq (fun heq : m₃ = tgt ↦ hmem (heq ▸ hm₃)) _ _),
      wignerD_eq_zero_of_not_mem (fun h ↦ hmem h.2), mul_zero]

private lemma dlU2_ladder (s : ℝ) (hs : s = 1 ∨ s = -1) {j n m₁ m₂ : ℚ} (hsc : IsSpinCharge j n)
    (hm₁ : IsWeight j m₁) (hm₂ : IsWeight j m₂) (g : Matrix.unitaryGroup (Fin 2) ℂ) :
    dlU2 (u2Gen 1 + ((s : ℂ) * I) • u2Gen 2) (wignerD j n m₁ m₂) g =
      -I * (Real.sqrt (((j : ℝ) - s * m₁) * ((j : ℝ) + s * m₁ + 1)) : ℂ) *
        wignerD j n (if s = 1 then m₁ + 1 else m₁ - 1) m₂ g := by
  rw [dlU2_add, dlU2_smul, dlU2_u2Gen, dlU2_u2Gen, dlU2Gen_def, dlU2Gen_def,
    (hasDerivAt_wignerD_left_of_sum 1 hsc hm₁ hm₂ _
      (fun m₃ hm₃ ↦ hasDerivAt_wignerD_u2OneParam_one hsc hm₁ hm₃) g).deriv,
    (hasDerivAt_wignerD_left_of_sum 2 hsc hm₁ hm₂ _
      (fun m₃ hm₃ ↦ hasDerivAt_wignerD_u2OneParam_two hsc hm₁ hm₃) g).deriv,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  let tgt : ℚ := if s = 1 then m₁ + 1 else m₁ - 1
  have hcongr : ∑ m₃ ∈ weightFinset j,
      (-(I * (if m₃ = m₁ + 1 then Real.sqrt (((j : ℝ) - m₁) * ((j : ℝ) + m₁ + 1)) / 2
              else if m₃ = m₁ - 1 then Real.sqrt (((j : ℝ) + m₁) * ((j : ℝ) - m₁ + 1)) / 2
              else 0 : ℝ)) * wignerD j n m₃ m₂ g +
        (s : ℂ) * I * (-(u2GenTwoRate j m₁ m₃ : ℂ) * wignerD j n m₃ m₂ g)) =
      ∑ m₃ ∈ weightFinset j, if m₃ = tgt then
        -I * (Real.sqrt (((j : ℝ) - s * m₁) * ((j : ℝ) + s * m₁ + 1)) : ℂ) * wignerD j n m₃ m₂ g
      else 0 := Finset.sum_congr rfl fun m₃ _ ↦ by
    dsimp only [u2GenTwoRate]; rcases hs with rfl | rfl
    · rw [show tgt = m₁ + 1 from ite_true_eq rfl _ _]
      have hsq : ((j : ℝ) - 1 * m₁) * ((j : ℝ) + 1 * m₁ + 1) =
          ((j : ℝ) - m₁) * ((j : ℝ) + m₁ + 1) := by ring
      split_ifs with h1 h2
      · rw [hsq]; push_cast; ring
      · push_cast; ring
      · push_cast; ring
    · rw [show tgt = m₁ - 1 from ite_false_eq (by norm_num : (-1 : ℝ) ≠ 1) _ _]
      have hsq : ((j : ℝ) - (-1 : ℝ) * m₁) * ((j : ℝ) + (-1 : ℝ) * m₁ + 1) =
          ((j : ℝ) + m₁) * ((j : ℝ) - m₁ + 1) := by ring
      split_ifs with h1 h2
      · exfalso; linarith
      · push_cast; ring
      · rw [hsq]; push_cast; ring
      · push_cast; ring
  rw [hcongr]
  by_cases hmem : tgt ∈ weightFinset j
  · rw [Finset.sum_eq_single tgt]
    · simp only [↓reduceIte]; rfl
    · intro m₃ _ hne; exact ite_false_eq hne _ _
    · exact fun hnot ↦ False.elim (hnot hmem)
  · rw [Finset.sum_eq_zero (fun m₃ hm₃ ↦ ite_false_eq (fun heq : m₃ = tgt ↦ hmem (heq ▸ hm₃)) _ _),
      wignerD_eq_zero_of_not_mem (fun h ↦ hmem h.1), mul_zero]

/-- Right ladder action of $\gamma_1 + i\gamma_2$:
$\mathrm{d}r(\gamma_1 + i\gamma_2) W^{(j,n)}_{m_1,m_2} =
i\sqrt{(j + m_2)(j - m_2 + 1)} W^{(j,n)}_{m_1, m_2 - 1}$. -/
theorem drU2_u2Gen_one_add_I_two {j n m₁ m₂ : ℚ} (hsc : IsSpinCharge j n)
    (hm₁ : IsWeight j m₁) (hm₂ : IsWeight j m₂) (g : Matrix.unitaryGroup (Fin 2) ℂ) :
    drU2 (u2Gen 1 + I • u2Gen 2) (wignerD j n m₁ m₂) g =
      I * (Real.sqrt (((j : ℝ) + m₂) * ((j : ℝ) - m₂ + 1)) : ℂ) *
        wignerD j n m₁ (m₂ - 1) g := by
  simpa using drU2_ladder 1 (Or.inl rfl) hsc hm₁ hm₂ g

/-- Right ladder action of $\gamma_1 - i\gamma_2$:
$\mathrm{d}r(\gamma_1 - i\gamma_2) W^{(j,n)}_{m_1,m_2} =
i\sqrt{(j - m_2)(j + m_2 + 1)} W^{(j,n)}_{m_1, m_2 + 1}$. -/
theorem drU2_u2Gen_one_sub_I_two {j n m₁ m₂ : ℚ} (hsc : IsSpinCharge j n)
    (hm₁ : IsWeight j m₁) (hm₂ : IsWeight j m₂) (g : Matrix.unitaryGroup (Fin 2) ℂ) :
    drU2 (u2Gen 1 - I • u2Gen 2) (wignerD j n m₁ m₂) g =
      I * (Real.sqrt (((j : ℝ) - m₂) * ((j : ℝ) + m₂ + 1)) : ℂ) *
        wignerD j n m₁ (m₂ + 1) g := by
  have h := drU2_ladder (-1) (Or.inr rfl) hsc hm₁ hm₂ g
  rw [ite_false_eq (by norm_num : (-1 : ℝ) ≠ 1)] at h
  simpa only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul, sub_neg_eq_add,
    ← sub_eq_add_neg, neg_smul] using h

/-- Left ladder action of $\gamma_1 + i\gamma_2$:
$\mathrm{d}l(\gamma_1 + i\gamma_2) W^{(j,n)}_{m_1,m_2} =
-i\sqrt{(j - m_1)(j + m_1 + 1)} W^{(j,n)}_{m_1 + 1, m_2}$. -/
theorem dlU2_u2Gen_one_add_I_two {j n m₁ m₂ : ℚ} (hsc : IsSpinCharge j n)
    (hm₁ : IsWeight j m₁) (hm₂ : IsWeight j m₂) (g : Matrix.unitaryGroup (Fin 2) ℂ) :
    dlU2 (u2Gen 1 + I • u2Gen 2) (wignerD j n m₁ m₂) g =
      -I * (Real.sqrt (((j : ℝ) - m₁) * ((j : ℝ) + m₁ + 1)) : ℂ) *
        wignerD j n (m₁ + 1) m₂ g := by
  simpa using dlU2_ladder 1 (Or.inl rfl) hsc hm₁ hm₂ g

/-- Left ladder action of $\gamma_1 - i\gamma_2$:
$\mathrm{d}l(\gamma_1 - i\gamma_2) W^{(j,n)}_{m_1,m_2} =
-i\sqrt{(j + m_1)(j - m_1 + 1)} W^{(j,n)}_{m_1 - 1, m_2}$. -/
theorem dlU2_u2Gen_one_sub_I_two {j n m₁ m₂ : ℚ} (hsc : IsSpinCharge j n)
    (hm₁ : IsWeight j m₁) (hm₂ : IsWeight j m₂) (g : Matrix.unitaryGroup (Fin 2) ℂ) :
    dlU2 (u2Gen 1 - I • u2Gen 2) (wignerD j n m₁ m₂) g =
      -I * (Real.sqrt (((j : ℝ) + m₁) * ((j : ℝ) - m₁ + 1)) : ℂ) *
        wignerD j n (m₁ - 1) m₂ g := by
  have h := dlU2_ladder (-1) (Or.inr rfl) hsc hm₁ hm₂ g
  rw [ite_false_eq (by norm_num : (-1 : ℝ) ≠ 1)] at h
  simpa only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul, sub_neg_eq_add,
    ← sub_eq_add_neg, neg_smul] using h

end InfinitesimalActions

end Papers.arxiv_1909_01510

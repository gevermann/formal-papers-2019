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

public import Papers.arxiv_1909_01510.WignerJacobi

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.SemiringInverse

/-!
# $V^j \otimes V^1$ Clebsch–Gordan Coefficients and Wigner $D$-Product Expansion

This module formalizes the Clebsch–Gordan table for $V^j \otimes V^1$,
row and column orthogonality of these Clebsch–Gordan coefficients, and the Clebsch–Gordan
product expansion for $W^{(j,n_1)}_{m_{11}, m_{12}} W^{(1, n_2)}_{m_{21}, m_{22}}$
(, lines 1928–1943) from Zhuohui Zhang,
*Intertwining Operator for $Sp(4,\mathbb{R})$ and Orthogonal Polynomials* (`arXiv:1909.01510v1`).

## Main declarations

* `cgVjV1`, `cgVjV1_def`: Clebsch–Gordan coefficients for $V^j \otimes V^1$.
* `wignerD_mul_one`: $V^j \otimes V^1$ product expansion.
* `cgVjV1_orthog_row`, `cgVjV1_orthog_col`: row and column orthogonality of `cgVjV1`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1909_01510

open Complex Finset Matrix
open scoped Nat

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

private lemma isSpinCharge_add_int {j n₁ n₂ : ℚ} (hsc₁ : IsSpinCharge j n₁)
    (hsc₂ : IsSpinCharge 1 n₂) (j₀ : ℤ) (hj₀ : 0 ≤ j + (j₀ : ℚ)) :
    IsSpinCharge (j + (j₀ : ℚ)) (n₁ + n₂) := by
  obtain ⟨⟨d, rfl⟩, ⟨s₁, hs₁⟩⟩ := (isSpinCharge_iff _ _).mp hsc₁
  obtain ⟨_, ⟨s₂, hs₂⟩⟩ := (isSpinCharge_iff _ _).mp hsc₂
  have hnn : 0 ≤ (d : ℤ) + 2 * j₀ := by
    exact_mod_cast show (0 : ℚ) ≤ (d : ℚ) + 2 * j₀ by linarith
  refine (isSpinCharge_iff _ _).mpr ⟨⟨((d : ℤ) + 2 * j₀).toNat, ?_⟩,
    ⟨s₁ + s₂ + j₀ - 1, by push_cast; linarith⟩⟩
  have hc : (((d : ℤ) + 2 * j₀).toNat : ℚ) = (d : ℚ) + 2 * j₀ := by
    exact_mod_cast Int.toNat_of_nonneg hnn
  linarith

private lemma sqrt_mul_sqrt_div_sq (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a * b) * Real.sqrt (a * c / d) = a * Real.sqrt (b * c / d) := by
  rw [← Real.sqrt_mul (mul_nonneg ha hb),
    show a * b * (a * c / d) = a ^ 2 * (b * c / d) by ring,
    Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]

private def invFact (k : ℤ) : ℝ := if 0 ≤ k then ((k.toNat ! : ℕ) : ℝ)⁻¹ else 0

private lemma invFact_neg_of_lt_zero {k : ℤ} (hk : k < 0) : invFact k = 0 := by
  dsimp only [invFact]; rw [ite_false_eq (by omega)]

private lemma invFact_sub_one (k : ℤ) : invFact (k - 1) = (k : ℝ) * invFact k := by
  by_cases hk1 : 1 ≤ k
  · have hnat : k.toNat = (k - 1).toNat + 1 := by omega
    dsimp only [invFact]
    have hk_eq : (k : ℝ) = (((k - 1).toNat + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : k = ((k - 1).toNat + 1 : ℕ))
    rw [ite_true_eq (by omega : 0 ≤ k - 1), ite_true_eq (by omega : 0 ≤ k),
      hnat, Nat.factorial_succ, hk_eq]
    have hfac_ne : (((k - 1).toNat ! : ℕ) : ℝ) ≠ 0 := by positivity
    have hsucc_ne : (((k - 1).toNat + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast; field_simp [hfac_ne, hsucc_ne]
  · by_cases hk0 : k = 0
    · subst hk0; simp [invFact_neg_of_lt_zero]
    · rw [invFact_neg_of_lt_zero (by omega), invFact_neg_of_lt_zero (by omega), mul_zero]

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
      show ((p₂ : ℤ) - q).toNat = p₂ - q by omega]; push_cast; ring
  rw [hcongr]
  refine Finset.sum_subset (fun q hq ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hq; omega))
    fun q hq hnot ↦ ?_
  rw [Finset.mem_Icc] at hq hnot
  rcases (by omega : (d : ℤ) - p₁ - q < 0 ∨ (p₁ : ℤ) - p₂ + q < 0 ∨ (p₂ : ℤ) - q < 0)
    with h | h | h <;> simp only [wTerm, invFact_neg_of_lt_zero h, mul_zero, zero_mul]

private lemma wignerNormC_one_one : wignerNormC 1 1 = Real.sqrt 2 := by
  have h := wignerNormC_half (d := 2) (p := 0) (by omega); norm_num at h ⊢; exact h

private lemma wignerSmallD_one_one (θ : ℝ) :
    wignerSmallD 1 1 1 θ = Real.cos (θ / 2) ^ 2 / 2 := by
  have h := wignerSmallD_eq_wTerm_sum (d := 2) (p₁ := 0) (p₂ := 0)
    (by omega) (by omega) θ (N := 0) le_rfl
  rw [show ((2 : ℕ) : ℚ) / 2 = 1 by norm_num, show (1 : ℚ) - (0 : ℕ) = 1 by norm_num,
    Finset.sum_eq_single 0] at h
  · rw [h]; dsimp only [wTerm, invFact]
    simp only [Nat.cast_zero, sub_zero, add_zero, mul_zero, le_refl, ↓reduceIte, Int.toNat_zero,
      pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, mul_one, Nat.cast_ofNat]
    norm_num; ring
  · intro q hq hne; rw [Finset.mem_Icc] at hq; omega
  · exact fun h0 ↦ False.elim (h0 (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩))

private lemma wTerm_sum_shift (A C E : ℤ) (N : ℕ) (hE : 0 ≤ E) (hN : E + 1 ≤ (N : ℤ))
    (θ : ℝ) (P : ℤ → ℝ) :
    ∑ q ∈ Finset.Icc 0 N, P (q : ℤ) * wTerm A C E θ q =
      ∑ q ∈ Finset.Icc 0 N,
        ((A + 1 - (q : ℤ) : ℝ) * (E + 1 - (q : ℤ) : ℝ) * P (q : ℤ) -
          (q : ℤ) * (C + (q : ℤ) : ℝ) * P ((q : ℤ) - 1)) * wTerm (A + 1) C (E + 1) θ q := by
  have hsplit : ∀ q ∈ Finset.Icc 0 N, P (q : ℤ) * wTerm A C E θ q =
      (A + 1 - (q : ℤ) : ℝ) * (E + 1 - (q : ℤ) : ℝ) * P (q : ℤ) * wTerm (A + 1) C (E + 1) θ q -
      (q + 1 : ℝ) * (C + (q : ℤ) + 1 : ℝ) * P (q : ℤ) * wTerm (A + 1) C (E + 1) θ (q + 1) := by
    intro q _
    by_cases h0 : 0 ≤ C + (q : ℤ) ∧ 0 ≤ A + E - 2 * (q : ℤ)
    · have hsgn : (-1 : ℝ) ^ Int.toNat (C + ((q + 1 : ℕ) : ℤ)) =
          -((-1 : ℝ) ^ Int.toNat (C + (q : ℤ))) := by
        rw [show Int.toNat (C + ((q + 1 : ℕ) : ℤ)) = Int.toNat (C + (q : ℤ)) + 1 by omega,
          pow_succ]; ring
      have hinvA := invFact_sub_one (A + 1 - (q : ℤ))
      have hinvE := invFact_sub_one (E + 1 - (q : ℤ))
      have hinvQ := invFact_sub_one ((q + 1 : ℕ) : ℤ)
      have hinvC := invFact_sub_one (C + ((q + 1 : ℕ) : ℤ))
      rw [show A + 1 - (q : ℤ) - 1 = A - (q : ℤ) by ring] at hinvA
      rw [show E + 1 - (q : ℤ) - 1 = E - (q : ℤ) by ring] at hinvE
      rw [show ((q + 1 : ℕ) : ℤ) - 1 = (q : ℤ) by omega] at hinvQ
      rw [show C + ((q + 1 : ℕ) : ℤ) - 1 = C + (q : ℤ) by omega] at hinvC
      have ht1 : (A + 1 - (q : ℤ) : ℝ) * (E + 1 - (q : ℤ) : ℝ) * P (q : ℤ) *
            wTerm (A + 1) C (E + 1) θ q = P (q : ℤ) * wTerm A C E θ q * Real.cos (θ / 2) ^ 2 := by
        dsimp only [wTerm]
        rw [show Int.toNat (A + 1 + (E + 1) - 2 * (q : ℤ)) =
            Int.toNat (A + E - 2 * (q : ℤ)) + 2 by omega, pow_add, hinvA, hinvE]; push_cast; ring
      have ht2 : (q + 1 : ℝ) * (C + (q : ℤ) + 1 : ℝ) * P (q : ℤ) *
            wTerm (A + 1) C (E + 1) θ (q + 1) =
          -(P (q : ℤ) * wTerm A C E θ q * Real.sin (θ / 2) ^ 2) := by
        dsimp only [wTerm]
        rw [show A + 1 - ((q + 1 : ℕ) : ℤ) = A - (q : ℤ) by push_cast; ring,
          show E + 1 - ((q + 1 : ℕ) : ℤ) = E - (q : ℤ) by push_cast; ring,
          show Int.toNat (C + 2 * ((q + 1 : ℕ) : ℤ)) = Int.toNat (C + 2 * (q : ℤ)) + 2 by omega,
          show Int.toNat (A + 1 + (E + 1) - 2 * ((q + 1 : ℕ) : ℤ)) =
            Int.toNat (A + E - 2 * (q : ℤ)) by omega, pow_add, hsgn, hinvQ, hinvC]; push_cast; ring
      rw [ht1, ht2]
      linear_combination -P (q : ℤ) * wTerm A C E θ q * Real.sin_sq_add_cos_sq (θ / 2)
    · dsimp only [wTerm]; push Not at h0
      by_cases hCneg : C + (q : ℤ) < 0
      · by_cases hC1 : C + ((q + 1 : ℕ) : ℤ) < 0
        · simp only [invFact_neg_of_lt_zero hCneg, invFact_neg_of_lt_zero hC1,
            mul_zero, zero_mul, sub_self]
        · rw [invFact_neg_of_lt_zero hCneg,
            show (C + (q : ℤ) + 1 : ℝ) = 0 by exact_mod_cast (by omega : C + (q : ℤ) + 1 = 0)]
          simp only [mul_zero, zero_mul, sub_self]
      · have h2 : A + E - 2 * (q : ℤ) < 0 := h0 (by omega)
        rcases (show A - (q : ℤ) < 0 ∨ E - (q : ℤ) < 0 by omega) with h | h
        · by_cases hA1 : A + 1 - (q : ℤ) < 0
          · simp only [invFact_neg_of_lt_zero h,
              invFact_neg_of_lt_zero (by omega : A + 1 - ((q + 1 : ℕ) : ℤ) < 0),
              invFact_neg_of_lt_zero hA1, mul_zero, zero_mul, sub_self]
          · rw [invFact_neg_of_lt_zero h,
              invFact_neg_of_lt_zero (by omega : A + 1 - ((q + 1 : ℕ) : ℤ) < 0),
              show (A + 1 - (q : ℤ) : ℝ) = 0 by exact_mod_cast (by omega : A + 1 - (q : ℤ) = 0)]
            simp only [mul_zero, zero_mul, sub_self]
        · by_cases hE1 : E + 1 - (q : ℤ) < 0
          · simp only [invFact_neg_of_lt_zero h,
              invFact_neg_of_lt_zero (by omega : E + 1 - ((q + 1 : ℕ) : ℤ) < 0),
              invFact_neg_of_lt_zero hE1, mul_zero, zero_mul, sub_self]
          · rw [invFact_neg_of_lt_zero h,
              invFact_neg_of_lt_zero (by omega : E + 1 - ((q + 1 : ℕ) : ℤ) < 0),
              show (E + 1 - (q : ℤ) : ℝ) = 0 by exact_mod_cast (by omega : E + 1 - (q : ℤ) = 0)]
            simp only [mul_zero, zero_mul, sub_self]
  simp_rw [sub_mul]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun q _ ↦ by ring) ?_
  have hlast : wTerm (A + 1) C (E + 1) θ (N + 1) = 0 := by
    simp only [wTerm, invFact_neg_of_lt_zero (by omega : E + 1 - ((N + 1 : ℕ) : ℤ) < 0),
      mul_zero, zero_mul]
  let g (q : ℕ) : ℝ :=
    (q : ℤ) * (C + (q : ℤ) : ℝ) * P ((q : ℤ) - 1) * wTerm (A + 1) C (E + 1) θ q
  have hreidx : ∑ q ∈ Finset.Icc 0 N,
        (q + 1 : ℝ) * (C + (q : ℤ) + 1 : ℝ) * P (q : ℤ) * wTerm (A + 1) C (E + 1) θ (q + 1) =
      ∑ q ∈ Finset.Icc 1 (N + 1), g q :=
    Finset.sum_bij (fun q _ ↦ q + 1)
      (fun q hq ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hq; omega))
      (fun _ _ _ _ h ↦ by omega)
      (fun r hr ↦ ⟨r - 1, Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hr; omega),
        by rw [Finset.mem_Icc] at hr; omega⟩)
      (fun q _ ↦ by dsimp only [g]; push_cast; simp only [add_sub_cancel_right]; ring)
  have hstep1 : ∑ q ∈ Finset.Icc 0 (N + 1), g q = ∑ q ∈ Finset.Icc 1 (N + 1), g q := by
    rw [show Finset.Icc 0 (N + 1) = insert 0 (Finset.Icc 1 (N + 1)) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), show g 0 = 0 by simp [g], zero_add]
  have hstep2 : ∑ q ∈ Finset.Icc 0 (N + 1), g q = ∑ q ∈ Finset.Icc 0 N, g q := by
    rw [show Finset.Icc 0 (N + 1) = insert (N + 1) (Finset.Icc 0 N) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), show g (N + 1) = 0 by simp [g, hlast], zero_add]
  rw [hreidx, ← hstep1, hstep2]

private lemma wTerm_mul_cos_sq (A C E : ℤ) (θ : ℝ) (q : ℕ) :
    wTerm A C E θ q * Real.cos (θ / 2) ^ 2 =
      ((A + 2 - (q : ℤ) : ℝ) * (A + 1 - (q : ℤ) : ℝ)) * wTerm (A + 2) C E θ q := by
  dsimp only [wTerm]
  by_cases h0 : 0 ≤ C + 2 * (q : ℤ) ∧ 0 ≤ A + E - 2 * (q : ℤ)
  · have hinv1 := invFact_sub_one (A + 2 - (q : ℤ))
    have hinv2 := invFact_sub_one (A + 1 - (q : ℤ))
    rw [show A + 2 - (q : ℤ) - 1 = A + 1 - (q : ℤ) by ring] at hinv1
    rw [show A + 1 - (q : ℤ) - 1 = A - (q : ℤ) by ring] at hinv2
    rw [hinv2, hinv1, show Int.toNat (A + 2 + E - 2 * (q : ℤ)) =
        Int.toNat (A + E - 2 * (q : ℤ)) + 2 by omega, pow_add]; push_cast; ring
  · push Not at h0
    by_cases h1 : C + 2 * (q : ℤ) < 0
    · simp only [invFact_neg_of_lt_zero (by omega : C + (q : ℤ) < 0), mul_zero, zero_mul]
    · have h2 : A + E - 2 * (q : ℤ) < 0 := by omega
      rcases (show A - (q : ℤ) < 0 ∨ E - (q : ℤ) < 0 by omega) with h | h
      · by_cases hA1 : A + 1 - (q : ℤ) < 0
        · by_cases hA2 : A + 2 - (q : ℤ) < 0
          · simp only [invFact_neg_of_lt_zero h, invFact_neg_of_lt_zero hA2, mul_zero, zero_mul]
          · rw [invFact_neg_of_lt_zero h,
              show (A + 2 - (q : ℤ) : ℝ) = 0 by exact_mod_cast (by omega : A + 2 - (q : ℤ) = 0)]
            simp only [mul_zero, zero_mul]
        · rw [invFact_neg_of_lt_zero h,
            show (A + 1 - (q : ℤ) : ℝ) = 0 by exact_mod_cast (by omega : A + 1 - (q : ℤ) = 0)]
          simp only [mul_zero, zero_mul]
      · simp only [invFact_neg_of_lt_zero h, mul_zero, zero_mul]

private lemma wTerm_sum_shift_two (A C E : ℤ) (N : ℕ) (hE : 0 ≤ E)
    (hN : E + 2 ≤ (N : ℤ)) (θ : ℝ) :
    ∑ q ∈ Finset.Icc 0 N, (1 : ℝ) * wTerm A C E θ q =
      ∑ q ∈ Finset.Icc 0 N,
        ((A + 2 - (q : ℤ) : ℝ) * (A + 1 - (q : ℤ) : ℝ) *
          ((E + 2 - (q : ℤ) : ℝ) * (E + 1 - (q : ℤ) : ℝ)) -
          2 * (q : ℤ) * (C + (q : ℤ) : ℝ) *
            ((A + 2 - (q : ℤ) : ℝ) * (E + 2 - (q : ℤ) : ℝ)) +
          (q : ℤ) * ((q : ℤ) - 1) * (C + (q : ℤ) : ℝ) * (C + (q : ℤ) - 1 : ℝ)) *
          wTerm (A + 2) C (E + 2) θ q := by
  rw [wTerm_sum_shift A C E N hE (by omega) θ (fun _ ↦ 1),
    wTerm_sum_shift (A + 1) C (E + 1) N (by omega) (by omega) θ
      (fun k : ℤ ↦ ((A : ℝ) + 1 - (k : ℝ)) * ((E : ℝ) + 1 - (k : ℝ)) * 1 -
        (k : ℝ) * ((C : ℝ) + (k : ℝ)) * 1)]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [show A + 1 + 1 = A + 2 by ring, show E + 1 + 1 = E + 2 by ring]; push_cast; ring

end Helpers

/-! ### 1. $V^j \otimes V^1$ Clebsch–Gordan Coefficients -/

section ClebschGordan

/-- Clebsch–Gordan coefficients for $V^j \otimes V^1$, returning `0`
outside admissible weights or when $j + j_0 < |j - 1|$ or $|m_1 + m_2| > j + j_0$. -/
def cgVjV1 (j m₁ : ℚ) (j₀ m₂ : ℤ) : ℝ :=
  if 0 ≤ j ∧ (2 * j).den = 1 ∧ m₁ ∈ weightFinset j ∧
      (j₀ = -1 ∨ j₀ = 0 ∨ j₀ = 1) ∧ (m₂ = -1 ∨ m₂ = 0 ∨ m₂ = 1) ∧
      |j - 1| ≤ j + (j₀ : ℚ) ∧ (m₁ + (m₂ : ℚ)) ∈ weightFinset (j + (j₀ : ℚ)) then
    match j₀, m₂ with
    | -1, -1 => Real.sqrt (((j : ℝ) + m₁) * ((j : ℝ) + m₁ - 1) / (2 * j * (2 * j + 1)))
    | -1, 0  => -Real.sqrt (((j : ℝ) - m₁) * ((j : ℝ) + m₁) / (j * (2 * j + 1)))
    | -1, 1  => Real.sqrt (((j : ℝ) - m₁) * ((j : ℝ) - m₁ - 1) / (2 * j * (2 * j + 1)))
    | 0,  -1 => Real.sqrt (((j : ℝ) + m₁) * ((j : ℝ) - m₁ + 1) / (2 * j * (j + 1)))
    | 0,  0  => (m₁ : ℝ) / Real.sqrt ((j : ℝ) * ((j : ℝ) + 1))
    | 0,  1  => -Real.sqrt (((j : ℝ) - m₁) * ((j : ℝ) + m₁ + 1) / (2 * j * (j + 1)))
    | 1,  -1 => Real.sqrt (((j : ℝ) - m₁ + 1) * ((j : ℝ) - m₁ + 2) / ((2 * j + 2) * (2 * j + 1)))
    | 1,  0  => Real.sqrt (((j : ℝ) - m₁ + 1) * ((j : ℝ) + m₁ + 1) / ((j + 1) * (2 * j + 1)))
    | 1,  1  => Real.sqrt (((j : ℝ) + m₁ + 1) * ((j : ℝ) + m₁ + 2) / ((2 * j + 2) * (2 * j + 1)))
    | _,  _  => 0
  else 0

/-- Definitional expansion of `cgVjV1`. -/
theorem cgVjV1_def (j m₁ : ℚ) (j₀ m₂ : ℤ) :
    cgVjV1 j m₁ j₀ m₂ =
      if 0 ≤ j ∧ (2 * j).den = 1 ∧ m₁ ∈ weightFinset j ∧
          (j₀ = -1 ∨ j₀ = 0 ∨ j₀ = 1) ∧ (m₂ = -1 ∨ m₂ = 0 ∨ m₂ = 1) ∧
          |j - 1| ≤ j + (j₀ : ℚ) ∧ (m₁ + (m₂ : ℚ)) ∈ weightFinset (j + (j₀ : ℚ)) then
        match j₀, m₂ with
        | -1, -1 => Real.sqrt (((j : ℝ) + m₁) * ((j : ℝ) + m₁ - 1) / (2 * j * (2 * j + 1)))
        | -1, 0  => -Real.sqrt (((j : ℝ) - m₁) * ((j : ℝ) + m₁) / (j * (2 * j + 1)))
        | -1, 1  => Real.sqrt (((j : ℝ) - m₁) * ((j : ℝ) - m₁ - 1) / (2 * j * (2 * j + 1)))
        | 0,  -1 => Real.sqrt (((j : ℝ) + m₁) * ((j : ℝ) - m₁ + 1) / (2 * j * (j + 1)))
        | 0,  0  => (m₁ : ℝ) / Real.sqrt ((j : ℝ) * ((j : ℝ) + 1))
        | 0,  1  => -Real.sqrt (((j : ℝ) - m₁) * ((j : ℝ) + m₁ + 1) / (2 * j * (j + 1)))
        | 1,  -1 => Real.sqrt
            (((j : ℝ) - m₁ + 1) * ((j : ℝ) - m₁ + 2) / ((2 * j + 2) * (2 * j + 1)))
        | 1,  0  => Real.sqrt (((j : ℝ) - m₁ + 1) * ((j : ℝ) + m₁ + 1) / ((j + 1) * (2 * j + 1)))
        | 1,  1  => Real.sqrt
            (((j : ℝ) + m₁ + 1) * ((j : ℝ) + m₁ + 2) / ((2 * j + 2) * (2 * j + 1)))
        | _,  _  => 0
      else 0 := (rfl)

private lemma half_add_int_spin {d : ℕ} {j₀ : ℤ} (h : 0 ≤ (d : ℚ) / 2 + (j₀ : ℚ)) :
    ∃ d' : ℕ, (d : ℚ) / 2 + (j₀ : ℚ) = (d' : ℚ) / 2 := by
  have hnn : 0 ≤ (d : ℤ) + 2 * j₀ := by exact_mod_cast show (0 : ℚ) ≤ (d : ℚ) + 2 * j₀ by linarith
  refine ⟨((d : ℤ) + 2 * j₀).toNat, ?_⟩
  have hc : (((d : ℤ) + 2 * j₀).toNat : ℚ) = (d : ℚ) + 2 * j₀ := by
    exact_mod_cast Int.toNat_of_nonneg hnn
  linarith

private lemma cgVjV1_zero_of_lt_abs {j m : ℚ} {j₀ m₂ : ℤ}
    (h : ¬|j - 1| ≤ j + (j₀ : ℚ)) : cgVjV1 j m j₀ m₂ = 0 := by
  rw [cgVjV1_def, ite_false_eq fun hc ↦ h hc.2.2.2.2.2.1]

private lemma cgVjV1_zero_of_not_isWeight {j m : ℚ} {j₀ m₂ : ℤ}
    (h : ¬IsWeight (j + (j₀ : ℚ)) (m + (m₂ : ℚ))) : cgVjV1 j m j₀ m₂ = 0 := by
  rw [cgVjV1_def]; split_ifs with hc
  · exfalso; apply h
    have hj_nn : 0 ≤ j + (j₀ : ℚ) := le_trans (abs_nonneg _) hc.2.2.2.2.2.1
    have hnum : 2 * j = ((2 * j).num : ℚ) := by simpa [hc.2.1] using (Rat.num_div_den (2 * j)).symm
    have hd_nn : 0 ≤ (2 * j).num := by
      exact_mod_cast show (0 : ℚ) ≤ ((2 * j).num : ℚ) by linarith [hc.1]
    have hj_half : j = ((2 * j).num.toNat : ℚ) / 2 := by
      have hc' : ((2 * j).num : ℚ) = ((2 * j).num.toNat : ℚ) := by
        exact_mod_cast (Int.toNat_of_nonneg hd_nn).symm
      linarith
    exact (mem_weightFinset_iff (by rw [hj_half] at hj_nn ⊢; exact half_add_int_spin hj_nn)).mp
      hc.2.2.2.2.2.2
  · rfl

private def cgVal (d p : ℕ) (j₀ m₂ : ℤ) : ℝ :=
  match j₀, m₂ with
  | -1, -1 => Real.sqrt (((d : ℝ) - p) * ((d : ℝ) - p - 1) / ((d : ℝ) * (d + 1)))
  | -1, 0  => -Real.sqrt ((2 : ℝ) * p * ((d : ℝ) - p) / ((d : ℝ) * (d + 1)))
  | -1, 1  => Real.sqrt ((p : ℝ) * ((p : ℝ) - 1) / ((d : ℝ) * (d + 1)))
  | 0,  -1 => Real.sqrt ((2 : ℝ) * ((d : ℝ) - p) * (p + 1) / ((d : ℝ) * (d + 2)))
  | 0,  0  => ((d : ℝ) - 2 * p) / Real.sqrt ((d : ℝ) * (d + 2))
  | 0,  1  => -Real.sqrt ((2 : ℝ) * p * ((d : ℝ) - p + 1) / ((d : ℝ) * (d + 2)))
  | 1,  -1 => Real.sqrt (((p : ℝ) + 1) * ((p : ℝ) + 2) / (((d : ℝ) + 2) * (d + 1)))
  | 1,  0  => Real.sqrt ((2 : ℝ) * ((p : ℝ) + 1) * ((d : ℝ) - p + 1) / (((d : ℝ) + 2) * (d + 1)))
  | 1,  1  => Real.sqrt (((d : ℝ) - p + 1) * ((d : ℝ) - p + 2) / (((d : ℝ) + 2) * (d + 1)))
  | _,  _  => 0

private lemma cgVjV1_eq_cgVal {d p : ℕ} (hp : p ≤ d) (j₀ : ℤ) (hj₀ : j₀ = -1 ∨ j₀ = 0 ∨ j₀ = 1)
    (m₂ : ℤ) (hm₂ : m₂ = -1 ∨ m₂ = 0 ∨ m₂ = 1)
    (habs : |(d : ℚ) / 2 - 1| ≤ (d : ℚ) / 2 + (j₀ : ℚ)) :
    cgVjV1 ((d : ℚ) / 2) ((d : ℚ) / 2 - p) j₀ m₂ = cgVal d p j₀ m₂ := by
  by_cases hw : IsWeight ((d : ℚ) / 2 + (j₀ : ℚ)) ((d : ℚ) / 2 - p + (m₂ : ℚ))
  · have hc : 0 ≤ (d : ℚ) / 2 ∧ (2 * ((d : ℚ) / 2)).den = 1 ∧
        ((d : ℚ) / 2 - p) ∈ weightFinset ((d : ℚ) / 2) ∧
        (j₀ = -1 ∨ j₀ = 0 ∨ j₀ = 1) ∧ (m₂ = -1 ∨ m₂ = 0 ∨ m₂ = 1) ∧
        |(d : ℚ) / 2 - 1| ≤ (d : ℚ) / 2 + (j₀ : ℚ) ∧
        ((d : ℚ) / 2 - p + (m₂ : ℚ)) ∈ weightFinset ((d : ℚ) / 2 + (j₀ : ℚ)) :=
      ⟨by positivity, by rw [show (2 : ℚ) * ((d : ℚ) / 2) = d by ring]; exact Rat.den_natCast d,
        (mem_weightFinset_iff ⟨d, rfl⟩).mpr (isWeight_half hp), hj₀, hm₂, habs,
        (mem_weightFinset_iff (half_add_int_spin (le_trans (abs_nonneg _) habs))).mpr hw⟩
    rw [cgVjV1_def, ite_true_eq hc]; dsimp only [cgVal]
    have hcast_j : (((d : ℚ) / 2 : ℚ) : ℝ) = (d : ℝ) / 2 := by push_cast; ring
    have hcast_m : (((d : ℚ) / 2 - p : ℚ) : ℝ) = (d : ℝ) / 2 - p := by push_cast; ring
    rcases hj₀ with rfl | rfl | rfl <;> rcases hm₂ with rfl | rfl | rfl <;>
      simp only [hcast_j, hcast_m]
    · congr 1; ring
    · congr 2; field_simp; ring
    · congr 1; ring
    · congr 1; field_simp; ring
    · rw [show (d : ℝ) / 2 * ((d : ℝ) / 2 + 1) = ((d : ℝ) * (d + 2)) / 4 by ring,
        Real.sqrt_div (by positivity),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      ring
    · congr 2; field_simp; ring
    · congr 1; ring
    · congr 1; field_simp; ring
    · congr 1; ring
  · rw [cgVjV1_zero_of_not_isWeight hw]; symm; dsimp only [cgVal]
    rcases hj₀ with rfl | rfl | rfl
    · have hd2 : 2 ≤ d := by rw [abs_le] at habs; exact_mod_cast show (2 : ℚ) ≤ d by linarith
      have hj_eq : (d : ℚ) / 2 + ((-1 : ℤ) : ℚ) = ((d - 2 : ℕ) : ℚ) / 2 := by
        rw [Nat.cast_sub hd2]; push_cast; ring
      rcases hm₂ with rfl | rfl | rfl
      · by_cases h : p + 2 ≤ d
        · exact False.elim (hw (by
            rw [hj_eq, show (d : ℚ) / 2 - p + ((-1 : ℤ) : ℚ) = ((d - 2 : ℕ) : ℚ) / 2 - p by
              rw [Nat.cast_sub hd2]; push_cast; ring]; exact isWeight_half (by omega)))
        · rcases (show p = d - 1 ∨ p = d by omega) with rfl | rfl
          · change Real.sqrt (((d : ℝ) - ↑(d - 1)) * ((d : ℝ) - ↑(d - 1) - 1) / _) = 0
            rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one,
              show (d : ℝ) - ((d : ℝ) - 1) - 1 = 0 by ring, mul_zero, zero_div, Real.sqrt_zero]
          · simp
      · by_cases h : 1 ≤ p ∧ p + 1 ≤ d
        · exact False.elim (hw (by
            rw [hj_eq, show (d : ℚ) / 2 - p + ((0 : ℤ) : ℚ) = ((d - 2 : ℕ) : ℚ) / 2 - (p - 1 : ℕ)
              by rw [Nat.cast_sub hd2, Nat.cast_sub h.1]; push_cast; ring]
            exact isWeight_half (by omega)))
        · rcases (show p = 0 ∨ p = d by omega) with rfl | rfl <;> simp
      · by_cases h : 2 ≤ p
        · exact False.elim (hw (by
            rw [hj_eq, show (d : ℚ) / 2 - p + ((1 : ℤ) : ℚ) = ((d - 2 : ℕ) : ℚ) / 2 - (p - 2 : ℕ)
              by rw [Nat.cast_sub hd2, Nat.cast_sub h]; push_cast; ring]
            exact isWeight_half (by omega)))
        · rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;> simp
    · rcases hm₂ with rfl | rfl | rfl
      · by_cases h : p + 1 ≤ d
        · exact False.elim (hw (by
            rw [Int.cast_zero, add_zero, show (d : ℚ) / 2 - p + ((-1 : ℤ) : ℚ) =
              (d : ℚ) / 2 - (p + 1 : ℕ) by push_cast; ring]; exact isWeight_half h))
        · obtain rfl : p = d := by omega
          simp
      · exact False.elim (hw (by simpa using isWeight_half hp))
      · by_cases h : 1 ≤ p
        · exact False.elim (hw (by
            rw [Int.cast_zero, add_zero, show (d : ℚ) / 2 - p + ((1 : ℤ) : ℚ) =
              (d : ℚ) / 2 - (p - 1 : ℕ) by rw [Nat.cast_sub h]; push_cast; ring]
            exact isWeight_half (by omega)))
        · obtain rfl : p = 0 := by omega
          simp
    · exfalso; apply hw
      rw [show (d : ℚ) / 2 + ((1 : ℤ) : ℚ) = ((d + 2 : ℕ) : ℚ) / 2 by push_cast; ring]
      rcases hm₂ with rfl | rfl | rfl
      · exact (show (d : ℚ) / 2 - p + ((-1 : ℤ) : ℚ) = ((d + 2 : ℕ) : ℚ) / 2 - (p + 2 : ℕ) by
          push_cast; ring) ▸ isWeight_half (by omega)
      · exact (show (d : ℚ) / 2 - p + ((0 : ℤ) : ℚ) = ((d + 2 : ℕ) : ℚ) / 2 - (p + 1 : ℕ) by
          push_cast; ring) ▸ isWeight_half (by omega)
      · exact (show (d : ℚ) / 2 - p + ((1 : ℤ) : ℚ) = ((d + 2 : ℕ) : ℚ) / 2 - p by
          push_cast; ring) ▸ isWeight_half (by omega)

private lemma wignerSmallD_mul_one_one {d p₁ p₂ : ℕ} (hp₁ : p₁ ≤ d) (hp₂ : p₂ ≤ d) (θ : ℝ) :
    (wignerNormC ((d : ℚ) / 2) ((d : ℚ) / 2 - p₁) *
      wignerNormC ((d : ℚ) / 2) ((d : ℚ) / 2 - p₂) *
      wignerSmallD ((d : ℚ) / 2) ((d : ℚ) / 2 - p₁) ((d : ℚ) / 2 - p₂) θ) *
      Real.cos (θ / 2) ^ 2 =
      ∑ j₀ ∈ ({-1, 0, 1} : Finset ℤ),
        cgVjV1 ((d : ℚ) / 2) ((d : ℚ) / 2 - p₁) j₀ 1 *
        cgVjV1 ((d : ℚ) / 2) ((d : ℚ) / 2 - p₂) j₀ 1 *
        (wignerNormC ((d : ℚ) / 2 + (j₀ : ℚ)) ((d : ℚ) / 2 - p₁ + 1) *
         wignerNormC ((d : ℚ) / 2 + (j₀ : ℚ)) ((d : ℚ) / 2 - p₂ + 1) *
         wignerSmallD ((d : ℚ) / 2 + (j₀ : ℚ)) ((d : ℚ) / 2 - p₁ + 1)
           ((d : ℚ) / 2 - p₂ + 1) θ) := by
  have hsum3 : ∀ f : ℤ → ℝ, ∑ j₀ ∈ ({-1, 0, 1} : Finset ℤ), f j₀ = f (-1) + f 0 + f 1 := fun f ↦ by
    have h12 : ({-1, 0, 1} : Finset ℤ) = insert (-1) {0, 1} := rfl
    rw [h12, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]; ring
  rw [hsum3]
  by_cases hd0 : d = 0
  · subst hd0; obtain rfl : p₁ = 0 := by omega
    obtain rfl : p₂ = 0 := by omega
    have hcg_1 : cgVjV1 ((0 : ℕ) / 2) ((0 : ℕ) / 2 - (0 : ℕ)) 1 1 = 1 := by
      rw [cgVjV1_eq_cgVal le_rfl 1 (Or.inr (Or.inr rfl)) 1 (Or.inr (Or.inr rfl)) (by norm_num)]
      dsimp only [cgVal]; norm_num
    have hd_00 : wignerSmallD ((0 : ℕ) / 2) ((0 : ℕ) / 2 - (0 : ℕ))
        ((0 : ℕ) / 2 - (0 : ℕ)) θ = 1 := by
      rw [wignerSmallD_eq_wTerm_sum (d := 0) le_rfl le_rfl θ (N := 0) le_rfl,
        Finset.sum_eq_single 0]
      · simp [wTerm, invFact]
      · intro q hq hne; rw [Finset.mem_Icc] at hq; omega
      · exact fun h ↦ False.elim (h (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩))
    rw [cgVjV1_zero_of_lt_abs (j₀ := -1) (by norm_num),
      cgVjV1_zero_of_lt_abs (j₀ := 0) (by norm_num), hcg_1,
      wignerNormC_half (d := 0) le_rfl, hd_00,
      show ((0 : ℕ) : ℚ) / 2 + ((1 : ℤ) : ℚ) = 1 by norm_num,
      show ((0 : ℕ) : ℚ) / 2 - (0 : ℕ) + 1 = 1 by norm_num,
      wignerNormC_one_one, wignerSmallD_one_one]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    norm_num; nlinarith
  · have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
    let A : ℤ := (d : ℤ) - p₁; let C : ℤ := (p₁ : ℤ) - p₂; let E : ℤ := (p₂ : ℤ)
    let normL : ℝ := Real.sqrt ((p₁ ! * (d - p₁)! * p₂ ! * (d - p₂)! : ℕ) : ℝ)
    have hnormL : wignerNormC ((d : ℚ) / 2) ((d : ℚ) / 2 - p₁) *
        wignerNormC ((d : ℚ) / 2) ((d : ℚ) / 2 - p₂) = normL := by
      rw [wignerNormC_half hp₁, wignerNormC_half hp₂, ← Real.sqrt_mul (by positivity)]
      dsimp only [normL]; congr 2; push_cast; ring
    have hD_L : wignerSmallD ((d : ℚ) / 2) ((d : ℚ) / 2 - p₁) ((d : ℚ) / 2 - p₂) θ *
          Real.cos (θ / 2) ^ 2 =
        ∑ q ∈ Finset.Icc 0 (d + 2),
          ((A + 2 - (q : ℤ) : ℝ) * (A + 1 - (q : ℤ) : ℝ)) * wTerm (A + 2) C E θ q := by
      rw [wignerSmallD_eq_wTerm_sum hp₁ hp₂ θ (N := d + 2) (by omega), Finset.sum_mul]
      exact Finset.sum_congr rfl fun q _ ↦ wTerm_mul_cos_sq A C E θ q
    have hterm1 : cgVjV1 ((d : ℚ) / 2) ((d : ℚ) / 2 - p₁) 1 1 *
          cgVjV1 ((d : ℚ) / 2) ((d : ℚ) / 2 - p₂) 1 1 *
          (wignerNormC ((d : ℚ) / 2 + ((1 : ℤ) : ℚ)) ((d : ℚ) / 2 - p₁ + 1) *
           wignerNormC ((d : ℚ) / 2 + ((1 : ℤ) : ℚ)) ((d : ℚ) / 2 - p₂ + 1) *
           wignerSmallD ((d : ℚ) / 2 + ((1 : ℤ) : ℚ)) ((d : ℚ) / 2 - p₁ + 1)
             ((d : ℚ) / 2 - p₂ + 1) θ) =
        (normL / (((d + 2 : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ))) *
          ∑ q ∈ Finset.Icc 0 (d + 2),
            (((d - p₁ + 1 : ℕ) : ℝ) * ((d - p₁ + 2 : ℕ) : ℝ) *
              (((d - p₂ + 1 : ℕ) : ℝ) * ((d - p₂ + 2 : ℕ) : ℝ))) * wTerm (A + 2) C E θ q := by
      have habs1 : |(d : ℚ) / 2 - 1| ≤ (d : ℚ) / 2 + (1 : ℤ) := by
        rw [abs_le]; constructor <;> linarith [show (0 : ℚ) ≤ d by positivity]
      rw [cgVjV1_eq_cgVal hp₁ 1 (Or.inr (Or.inr rfl)) 1 (Or.inr (Or.inr rfl)) habs1,
        cgVjV1_eq_cgVal hp₂ 1 (Or.inr (Or.inr rfl)) 1 (Or.inr (Or.inr rfl)) habs1]
      dsimp only [cgVal]
      have hw : ∀ p ≤ d, wignerNormC ((d : ℚ) / 2 + ((1 : ℤ) : ℚ)) ((d : ℚ) / 2 - p + 1) =
          Real.sqrt ((p ! * (d + 2 - p)! : ℕ) : ℝ) := fun p hp ↦ by
        rw [show (d : ℚ) / 2 + ((1 : ℤ) : ℚ) = ((d + 2 : ℕ) : ℚ) / 2 by push_cast; ring,
          show (d : ℚ) / 2 - p + 1 = ((d + 2 : ℕ) : ℚ) / 2 - p by push_cast; ring,
          wignerNormC_half (by omega)]
      have hD1 : wignerSmallD ((d : ℚ) / 2 + ((1 : ℤ) : ℚ)) ((d : ℚ) / 2 - p₁ + 1)
            ((d : ℚ) / 2 - p₂ + 1) θ = ∑ q ∈ Finset.Icc 0 (d + 2), wTerm (A + 2) C E θ q := by
        rw [show (d : ℚ) / 2 + ((1 : ℤ) : ℚ) = ((d + 2 : ℕ) : ℚ) / 2 by push_cast; ring,
          show (d : ℚ) / 2 - p₁ + 1 = ((d + 2 : ℕ) : ℚ) / 2 - p₁ by push_cast; ring,
          show (d : ℚ) / 2 - p₂ + 1 = ((d + 2 : ℕ) : ℚ) / 2 - p₂ by push_cast; ring,
          wignerSmallD_eq_wTerm_sum (d := d + 2) (by omega) (by omega) θ (N := d + 2) (by omega)]
        exact Finset.sum_congr rfl fun q _ ↦ by
          rw [show ((d + 2 : ℕ) : ℤ) - (p₁ : ℤ) = A + 2 by omega]
      rw [hw p₁ hp₁, hw p₂ hp₂, hD1, ← mul_assoc]
      have hrad : ∀ p ≤ d, ((d : ℝ) - p + 1) * ((d : ℝ) - p + 2) / (((d : ℝ) + 2) * (d + 1)) =
          (((d - p + 1 : ℕ) : ℝ) * ((d - p + 2 : ℕ) : ℝ)) /
            (((d + 2 : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ)) := fun p hp ↦ by
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hp]; push_cast; ring
      have hden_ne : (((d + 2 : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
      have hcoef : Real.sqrt (((d : ℝ) - p₁ + 1) * ((d : ℝ) - p₁ + 2) / (((d : ℝ) + 2) * (d + 1))) *
            Real.sqrt (((d : ℝ) - p₂ + 1) * ((d : ℝ) - p₂ + 2) / (((d : ℝ) + 2) * (d + 1))) *
            (Real.sqrt ((p₁ ! * (d + 2 - p₁)! : ℕ) : ℝ) *
              Real.sqrt ((p₂ ! * (d + 2 - p₂)! : ℕ) : ℝ)) =
          (normL / (((d + 2 : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ))) *
            (((d - p₁ + 1 : ℕ) : ℝ) * ((d - p₁ + 2 : ℕ) : ℝ) *
              (((d - p₂ + 1 : ℕ) : ℝ) * ((d - p₂ + 2 : ℕ) : ℝ))) := by
        rw [hrad p₁ hp₁, hrad p₂ hp₂, ← Real.sqrt_mul (by positivity),
          ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
        have hfac : ∀ p ≤ d, (d + 2 - p)! = (d - p + 2) * (d - p + 1) * (d - p)! := fun p hp ↦ by
          rw [show d + 2 - p = (d - p + 1) + 1 by omega, Nat.factorial_succ,
            show d - p + 1 = (d - p) + 1 by omega, Nat.factorial_succ]; ring
        have hnum : (((((d - p₁ + 1 : ℕ) : ℝ) * ((d - p₁ + 2 : ℕ) : ℝ)) /
                (((d + 2 : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ))) *
              ((((d - p₂ + 1 : ℕ) : ℝ) * ((d - p₂ + 2 : ℕ) : ℝ)) /
                (((d + 2 : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ))) *
              (((p₁ ! * (d + 2 - p₁)! : ℕ) : ℝ) * ((p₂ ! * (d + 2 - p₂)! : ℕ) : ℝ))) =
            ((p₁ ! * (d - p₁)! * p₂ ! * (d - p₂)! : ℕ) : ℝ) *
              ((((d - p₁ + 1 : ℕ) : ℝ) * ((d - p₁ + 2 : ℕ) : ℝ) *
                (((d - p₂ + 1 : ℕ) : ℝ) * ((d - p₂ + 2 : ℕ) : ℝ))) /
                (((d + 2 : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ))) ^ 2 := by
          rw [hfac p₁ hp₁, hfac p₂ hp₂]; push_cast; field_simp [hden_ne]
        rw [hnum, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
        dsimp only [normL]; ring
      change Real.sqrt (((d : ℝ) - p₁ + 1) * ((d : ℝ) - p₁ + 2) / (((d : ℝ) + 2) * (d + 1))) *
        Real.sqrt (((d : ℝ) - p₂ + 1) * ((d : ℝ) - p₂ + 2) / (((d : ℝ) + 2) * (d + 1))) * _ * _ = _
      rw [hcoef, mul_assoc, Finset.mul_sum]
    have hterm0 : cgVjV1 ((d : ℚ) / 2) ((d : ℚ) / 2 - p₁) 0 1 *
          cgVjV1 ((d : ℚ) / 2) ((d : ℚ) / 2 - p₂) 0 1 *
          (wignerNormC ((d : ℚ) / 2 + ((0 : ℤ) : ℚ)) ((d : ℚ) / 2 - p₁ + 1) *
           wignerNormC ((d : ℚ) / 2 + ((0 : ℤ) : ℚ)) ((d : ℚ) / 2 - p₂ + 1) *
           wignerSmallD ((d : ℚ) / 2 + ((0 : ℤ) : ℚ)) ((d : ℚ) / 2 - p₁ + 1)
             ((d : ℚ) / 2 - p₂ + 1) θ) =
        (normL / (((d : ℕ) : ℝ) * ((d + 2 : ℕ) : ℝ))) *
          ∑ q ∈ Finset.Icc 0 (d + 2),
            (2 * ((d - p₁ + 1 : ℕ) : ℝ) * ((d - p₂ + 1 : ℕ) : ℝ) *
              ((A + 2 - (q : ℤ) : ℝ) * (E - (q : ℤ) : ℝ) - (q : ℤ) * (C + (q : ℤ) : ℝ))) *
              wTerm (A + 2) C E θ q := by
      have habs0 : |(d : ℚ) / 2 - 1| ≤ (d : ℚ) / 2 + (0 : ℤ) := by
        rw [abs_le]; constructor <;> linarith [show (1 : ℚ) ≤ d by exact_mod_cast hd1]
      rw [cgVjV1_eq_cgVal hp₁ 0 (Or.inr (Or.inl rfl)) 1 (Or.inr (Or.inr rfl)) habs0,
        cgVjV1_eq_cgVal hp₂ 0 (Or.inr (Or.inl rfl)) 1 (Or.inr (Or.inr rfl)) habs0]
      dsimp only [cgVal]
      by_cases hp0 : p₁ = 0 ∨ p₂ = 0
      · have hzero : -Real.sqrt (2 * (p₁ : ℝ) * ((d : ℝ) - p₁ + 1) / ((d : ℝ) * (d + 2))) *
            -Real.sqrt (2 * (p₂ : ℝ) * ((d : ℝ) - p₂ + 1) / ((d : ℝ) * (d + 2))) = 0 := by
          rcases hp0 with rfl | rfl <;> simp
        have hsum0 : ∑ q ∈ Finset.Icc 0 (d + 2),
            (2 * ((d - p₁ + 1 : ℕ) : ℝ) * ((d - p₂ + 1 : ℕ) : ℝ) *
              ((A + 2 - (q : ℤ) : ℝ) * (E - (q : ℤ) : ℝ) - (q : ℤ) * (C + (q : ℤ) : ℝ))) *
              wTerm (A + 2) C E θ q = 0 := by
          refine Finset.sum_eq_zero fun q _ ↦ ?_
          rcases (show C + (q : ℤ) < 0 ∨ E - (q : ℤ) < 0 ∨
              (0 ≤ C + (q : ℤ) ∧ 0 ≤ E - (q : ℤ)) by omega) with h | h | ⟨h1, h2⟩
          · simp only [wTerm, invFact_neg_of_lt_zero h, mul_zero, zero_mul]
          · simp only [wTerm, invFact_neg_of_lt_zero h, mul_zero, zero_mul]
          · rcases hp0 with rfl | rfl
            · rw [show (E - (q : ℤ) : ℝ) = 0 by
                  exact_mod_cast (show E - (q : ℤ) = 0 by dsimp only [C, E] at h1 h2 ⊢; omega),
                show (C + (q : ℤ) : ℝ) = 0 by
                  exact_mod_cast (show C + (q : ℤ) = 0 by dsimp only [C, E] at h1 h2 ⊢; omega)]
              ring
            · obtain rfl : q = 0 := by dsimp only [E] at h2; omega
              simp [E]
        change (-Real.sqrt (2 * (p₁ : ℝ) * ((d : ℝ) - p₁ + 1) / ((d : ℝ) * (d + 2))) *
          -Real.sqrt (2 * (p₂ : ℝ) * ((d : ℝ) - p₂ + 1) / ((d : ℝ) * (d + 2)))) * _ = _
        rw [hzero, zero_mul, hsum0, mul_zero]
      · push Not at hp0
        have hp11 : 1 ≤ p₁ := Nat.one_le_iff_ne_zero.mpr hp0.1
        have hp21 : 1 ≤ p₂ := Nat.one_le_iff_ne_zero.mpr hp0.2
        have hw : ∀ p, 1 ≤ p → p ≤ d →
            wignerNormC ((d : ℚ) / 2 + ((0 : ℤ) : ℚ)) ((d : ℚ) / 2 - p + 1) =
              Real.sqrt (((p - 1)! * (d - (p - 1))! : ℕ) : ℝ) := fun p h1 h2 ↦ by
          rw [Int.cast_zero, add_zero, show (d : ℚ) / 2 - p + 1 =
              (d : ℚ) / 2 - (p - 1 : ℕ) by rw [Nat.cast_sub h1]; push_cast; ring,
            wignerNormC_half (by omega)]
        have hD0 : wignerSmallD ((d : ℚ) / 2 + ((0 : ℤ) : ℚ)) ((d : ℚ) / 2 - p₁ + 1)
              ((d : ℚ) / 2 - p₂ + 1) θ =
            ∑ q ∈ Finset.Icc 0 (d + 2),
              ((A + 2 - (q : ℤ) : ℝ) * (E - (q : ℤ) : ℝ) -
                (q : ℤ) * (C + (q : ℤ) : ℝ)) * wTerm (A + 2) C E θ q := by
          rw [Int.cast_zero, add_zero,
            show (d : ℚ) / 2 - p₁ + 1 = (d : ℚ) / 2 - (p₁ - 1 : ℕ) by
              rw [Nat.cast_sub hp11]; push_cast; ring,
            show (d : ℚ) / 2 - p₂ + 1 = (d : ℚ) / 2 - (p₂ - 1 : ℕ) by
              rw [Nat.cast_sub hp21]; push_cast; ring,
            wignerSmallD_eq_wTerm_sum (d := d) (by omega) (by omega) θ (N := d + 2) (by omega)]
          have hcongr : ∑ q ∈ Finset.Icc 0 (d + 2),
                wTerm ((d : ℤ) - ↑(p₁ - 1)) (↑(p₁ - 1) - ↑(p₂ - 1)) ↑(p₂ - 1) θ q =
              ∑ q ∈ Finset.Icc 0 (d + 2), (1 : ℝ) * wTerm (A + 1) C (E - 1) θ q :=
            Finset.sum_congr rfl fun q _ ↦ by
              rw [show (d : ℤ) - ↑(p₁ - 1) = A + 1 by omega,
                show (↑(p₁ - 1) : ℤ) - ↑(p₂ - 1) = C by omega,
                show (↑(p₂ - 1) : ℤ) = E - 1 by omega, one_mul]
          rw [hcongr, wTerm_sum_shift (A + 1) C (E - 1) (d + 2) (by omega) (by omega) θ (fun _ ↦ 1)]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [show A + 1 + 1 = A + 2 by ring, show E - 1 + 1 = E by ring]; push_cast; ring
        rw [hw p₁ hp11 hp₁, hw p₂ hp21 hp₂, hD0, ← mul_assoc]
        have hrad : ∀ p ≤ d, (2 : ℝ) * p * ((d : ℝ) - p + 1) / ((d : ℝ) * (d + 2)) =
            (2 * (p : ℝ) * ((d - p + 1 : ℕ) : ℝ)) / (((d : ℕ) : ℝ) * ((d + 2 : ℕ) : ℝ)) :=
          fun p hp ↦ by rw [Nat.cast_add, Nat.cast_sub hp]; push_cast; ring
        have hden_ne : (((d : ℕ) : ℝ) * ((d + 2 : ℕ) : ℝ)) ≠ 0 := by positivity
        have hcoef : (-Real.sqrt ((2 : ℝ) * p₁ * ((d : ℝ) - p₁ + 1) / ((d : ℝ) * (d + 2))) *
              -Real.sqrt ((2 : ℝ) * p₂ * ((d : ℝ) - p₂ + 1) / ((d : ℝ) * (d + 2)))) *
              (Real.sqrt (((p₁ - 1)! * (d - (p₁ - 1))! : ℕ) : ℝ) *
                Real.sqrt (((p₂ - 1)! * (d - (p₂ - 1))! : ℕ) : ℝ)) =
            (normL / (((d : ℕ) : ℝ) * ((d + 2 : ℕ) : ℝ))) *
              (2 * ((d - p₁ + 1 : ℕ) : ℝ) * ((d - p₂ + 1 : ℕ) : ℝ)) := by
          rw [neg_mul, mul_neg, neg_neg, hrad p₁ hp₁, hrad p₂ hp₂, ← Real.sqrt_mul (by positivity),
            ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
          have hp_fac : ∀ p, 1 ≤ p → p ! = p * (p - 1)! := fun p h1 ↦ by
            conv_lhs => rw [show p = (p - 1) + 1 by omega]
            rw [Nat.factorial_succ, show p - 1 + 1 = p by omega]
          have hd_fac : ∀ p, 1 ≤ p → p ≤ d → (d - (p - 1))! = (d - p + 1) * (d - p)! :=
            fun p h1 h2 ↦ by rw [show d - (p - 1) = (d - p) + 1 by omega, Nat.factorial_succ]
          have hnum : (((2 * ((p₁ : ℕ) : ℝ) * ((d - p₁ + 1 : ℕ) : ℝ)) /
                (((d : ℕ) : ℝ) * ((d + 2 : ℕ) : ℝ))) *
              ((2 * ((p₂ : ℕ) : ℝ) * ((d - p₂ + 1 : ℕ) : ℝ)) /
                (((d : ℕ) : ℝ) * ((d + 2 : ℕ) : ℝ))) *
              ((((p₁ - 1)! * (d - (p₁ - 1))! : ℕ) : ℝ) *
                (((p₂ - 1)! * (d - (p₂ - 1))! : ℕ) : ℝ))) =
            ((p₁ ! * (d - p₁)! * p₂ ! * (d - p₂)! : ℕ) : ℝ) *
              ((2 * ((d - p₁ + 1 : ℕ) : ℝ) * ((d - p₂ + 1 : ℕ) : ℝ)) /
                (((d : ℕ) : ℝ) * ((d + 2 : ℕ) : ℝ))) ^ 2 := by
            rw [hp_fac p₁ hp11, hp_fac p₂ hp21, hd_fac p₁ hp11 hp₁, hd_fac p₂ hp21 hp₂]
            push_cast; field_simp [hden_ne]
          rw [hnum, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
          dsimp only [normL]; ring
        change (-Real.sqrt ((2 : ℝ) * p₁ * ((d : ℝ) - p₁ + 1) / ((d : ℝ) * (d + 2))) *
          -Real.sqrt ((2 : ℝ) * p₂ * ((d : ℝ) - p₂ + 1) / ((d : ℝ) * (d + 2)))) * _ * _ = _
        rw [hcoef, mul_assoc, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun q _ ↦ by ring
    have htermm1 : cgVjV1 ((d : ℚ) / 2) ((d : ℚ) / 2 - p₁) (-1) 1 *
          cgVjV1 ((d : ℚ) / 2) ((d : ℚ) / 2 - p₂) (-1) 1 *
          (wignerNormC ((d : ℚ) / 2 + ((-1 : ℤ) : ℚ)) ((d : ℚ) / 2 - p₁ + 1) *
           wignerNormC ((d : ℚ) / 2 + ((-1 : ℤ) : ℚ)) ((d : ℚ) / 2 - p₂ + 1) *
           wignerSmallD ((d : ℚ) / 2 + ((-1 : ℤ) : ℚ)) ((d : ℚ) / 2 - p₁ + 1)
             ((d : ℚ) / 2 - p₂ + 1) θ) =
        (normL / (((d : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ))) *
          ∑ q ∈ Finset.Icc 0 (d + 2),
            ((A + 2 - (q : ℤ) : ℝ) * (A + 1 - (q : ℤ) : ℝ) *
              ((E - (q : ℤ) : ℝ) * (E - 1 - (q : ℤ) : ℝ)) -
              2 * (q : ℤ) * (C + (q : ℤ) : ℝ) * ((A + 2 - (q : ℤ) : ℝ) * (E - (q : ℤ) : ℝ)) +
              (q : ℤ) * ((q : ℤ) - 1) * (C + (q : ℤ) : ℝ) * (C + (q : ℤ) - 1 : ℝ)) *
              wTerm (A + 2) C E θ q := by
      by_cases hbad : d ≤ 1 ∨ p₁ ≤ 1 ∨ p₂ ≤ 1
      · have hzero : cgVjV1 ((d : ℚ) / 2) ((d : ℚ) / 2 - p₁) (-1) 1 *
            cgVjV1 ((d : ℚ) / 2) ((d : ℚ) / 2 - p₂) (-1) 1 = 0 := by
          by_cases hd2 : 2 ≤ d
          · have habs : |(d : ℚ) / 2 - 1| ≤ (d : ℚ) / 2 + (-1 : ℤ) := by
              rw [abs_le]; constructor <;> linarith [show (2 : ℚ) ≤ d by exact_mod_cast hd2]
            rw [cgVjV1_eq_cgVal hp₁ (-1) (Or.inl rfl) 1 (Or.inr (Or.inr rfl)) habs,
              cgVjV1_eq_cgVal hp₂ (-1) (Or.inl rfl) 1 (Or.inr (Or.inr rfl)) habs]
            dsimp only [cgVal]
            rcases (show p₁ = 0 ∨ p₁ = 1 ∨ p₂ = 0 ∨ p₂ = 1 by omega) with rfl | rfl | rfl | rfl <;>
              simp
          · have hd_eq : d = 1 := by omega
            rw [hd_eq, cgVjV1_zero_of_lt_abs (by norm_num), zero_mul]
        have hsum0 : ∑ q ∈ Finset.Icc 0 (d + 2),
            ((A + 2 - (q : ℤ) : ℝ) * (A + 1 - (q : ℤ) : ℝ) *
              ((E - (q : ℤ) : ℝ) * (E - 1 - (q : ℤ) : ℝ)) -
              2 * (q : ℤ) * (C + (q : ℤ) : ℝ) * ((A + 2 - (q : ℤ) : ℝ) * (E - (q : ℤ) : ℝ)) +
              (q : ℤ) * ((q : ℤ) - 1) * (C + (q : ℤ) : ℝ) * (C + (q : ℤ) - 1 : ℝ)) *
              wTerm (A + 2) C E θ q = 0 := by
          refine Finset.sum_eq_zero fun q _ ↦ ?_
          rcases (show C + (q : ℤ) < 0 ∨ E - (q : ℤ) < 0 ∨
              (0 ≤ C + (q : ℤ) ∧ 0 ≤ E - (q : ℤ)) by omega) with h | h | ⟨h1, h2⟩
          · simp only [wTerm, invFact_neg_of_lt_zero h, mul_zero, zero_mul]
          · simp only [wTerm, invFact_neg_of_lt_zero h, mul_zero, zero_mul]
          · rcases (show p₁ ≤ 1 ∨ p₂ ≤ 1 by omega) with hp1_le | hp2_le
            · rcases (show (C + (q : ℤ) = 0 ∧ E - (q : ℤ) = 0) ∨
                  (C + (q : ℤ) = 0 ∧ E - 1 - (q : ℤ) = 0) ∨
                  (C + (q : ℤ) - 1 = 0 ∧ E - (q : ℤ) = 0) by
                    dsimp only [C, E] at h1 h2 ⊢; omega) with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
              · rw [show (C + (q : ℤ) : ℝ) = 0 by exact_mod_cast ha,
                  show (E - (q : ℤ) : ℝ) = 0 by exact_mod_cast hb]; ring
              · rw [show (C + (q : ℤ) : ℝ) = 0 by exact_mod_cast ha,
                  show (E - 1 - (q : ℤ) : ℝ) = 0 by exact_mod_cast hb]; ring
              · rw [show (C + (q : ℤ) - 1 : ℝ) = 0 by exact_mod_cast ha,
                  show (E - (q : ℤ) : ℝ) = 0 by exact_mod_cast hb]; ring
            · rcases (show (q = 0 ∧ E - (q : ℤ) = 0) ∨ (q = 0 ∧ E - 1 - (q : ℤ) = 0) ∨
                  (q = 1 ∧ E - (q : ℤ) = 0) by dsimp only [E] at h2 ⊢; omega) with
                ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨rfl, hb⟩
              · rw [show (E - ((0 : ℕ) : ℤ) : ℝ) = 0 by exact_mod_cast hb]; simp
              · rw [show (E - 1 - ((0 : ℕ) : ℤ) : ℝ) = 0 by exact_mod_cast hb]; simp
              · rw [show (E - ((1 : ℕ) : ℤ) : ℝ) = 0 by exact_mod_cast hb]; simp
        rw [hzero, zero_mul, hsum0, mul_zero]
      · push Not at hbad; obtain ⟨hd2, hp12, hp22⟩ := hbad
        have habs : |(d : ℚ) / 2 - 1| ≤ (d : ℚ) / 2 + (-1 : ℤ) := by
          rw [abs_le]; constructor <;> linarith [show (2 : ℚ) ≤ d by exact_mod_cast hd2]
        rw [cgVjV1_eq_cgVal hp₁ (-1) (Or.inl rfl) 1 (Or.inr (Or.inr rfl)) habs,
          cgVjV1_eq_cgVal hp₂ (-1) (Or.inl rfl) 1 (Or.inr (Or.inr rfl)) habs]
        dsimp only [cgVal]
        have hw : ∀ p, 2 ≤ p → p ≤ d →
            wignerNormC ((d : ℚ) / 2 + ((-1 : ℤ) : ℚ)) ((d : ℚ) / 2 - p + 1) =
              Real.sqrt (((p - 2)! * (d - 2 - (p - 2))! : ℕ) : ℝ) := fun p h1 h2 ↦ by
          rw [show (d : ℚ) / 2 + ((-1 : ℤ) : ℚ) = ((d - 2 : ℕ) : ℚ) / 2 by
              rw [Nat.cast_sub hd2]; push_cast; ring,
            show (d : ℚ) / 2 - p + 1 = ((d - 2 : ℕ) : ℚ) / 2 - (p - 2 : ℕ) by
              rw [Nat.cast_sub hd2, Nat.cast_sub h1]; push_cast; ring,
            wignerNormC_half (by omega)]
        have hDm1 : wignerSmallD ((d : ℚ) / 2 + ((-1 : ℤ) : ℚ)) ((d : ℚ) / 2 - p₁ + 1)
              ((d : ℚ) / 2 - p₂ + 1) θ =
            ∑ q ∈ Finset.Icc 0 (d + 2),
              ((A + 2 - (q : ℤ) : ℝ) * (A + 1 - (q : ℤ) : ℝ) *
                ((E - (q : ℤ) : ℝ) * (E - 1 - (q : ℤ) : ℝ)) -
                2 * (q : ℤ) * (C + (q : ℤ) : ℝ) * ((A + 2 - (q : ℤ) : ℝ) * (E - (q : ℤ) : ℝ)) +
                (q : ℤ) * ((q : ℤ) - 1) * (C + (q : ℤ) : ℝ) * (C + (q : ℤ) - 1 : ℝ)) *
                wTerm (A + 2) C E θ q := by
          rw [show (d : ℚ) / 2 + ((-1 : ℤ) : ℚ) = ((d - 2 : ℕ) : ℚ) / 2 by
              rw [Nat.cast_sub hd2]; push_cast; ring,
            show (d : ℚ) / 2 - p₁ + 1 = ((d - 2 : ℕ) : ℚ) / 2 - (p₁ - 2 : ℕ) by
              rw [Nat.cast_sub hd2, Nat.cast_sub hp12]; push_cast; ring,
            show (d : ℚ) / 2 - p₂ + 1 = ((d - 2 : ℕ) : ℚ) / 2 - (p₂ - 2 : ℕ) by
              rw [Nat.cast_sub hd2, Nat.cast_sub hp22]; push_cast; ring,
            wignerSmallD_eq_wTerm_sum (d := d - 2) (by omega) (by omega) θ (N := d + 2) (by omega)]
          have hcongr : ∑ q ∈ Finset.Icc 0 (d + 2),
                wTerm (↑(d - 2) - ↑(p₁ - 2)) (↑(p₁ - 2) - ↑(p₂ - 2)) ↑(p₂ - 2) θ q =
              ∑ q ∈ Finset.Icc 0 (d + 2), (1 : ℝ) * wTerm A C (E - 2) θ q :=
            Finset.sum_congr rfl fun q _ ↦ by
              rw [show (↑(d - 2) : ℤ) - ↑(p₁ - 2) = A by omega,
                show (↑(p₁ - 2) : ℤ) - ↑(p₂ - 2) = C by omega,
                show (↑(p₂ - 2) : ℤ) = E - 2 by omega, one_mul]
          rw [hcongr, wTerm_sum_shift_two A C (E - 2) (d + 2) (by omega) (by omega) θ]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [show E - 2 + 2 = E by ring]; push_cast; ring
        rw [hw p₁ hp12 hp₁, hw p₂ hp22 hp₂, hDm1, ← mul_assoc]
        have hrad : ∀ p : ℕ, 2 ≤ p → (p : ℝ) * ((p : ℝ) - 1) / ((d : ℝ) * (d + 1)) =
            ((p : ℝ) * ((p - 1 : ℕ) : ℝ)) / (((d : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ)) := fun p h2 ↦ by
          rw [Nat.cast_sub (by omega : 1 ≤ p)]; push_cast; ring
        have hden_ne : (((d : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
        have hcoef : Real.sqrt ((p₁ : ℝ) * ((p₁ : ℝ) - 1) / ((d : ℝ) * (d + 1))) *
              Real.sqrt ((p₂ : ℝ) * ((p₂ : ℝ) - 1) / ((d : ℝ) * (d + 1))) *
              (Real.sqrt (((p₁ - 2)! * (d - 2 - (p₁ - 2))! : ℕ) : ℝ) *
                Real.sqrt (((p₂ - 2)! * (d - 2 - (p₂ - 2))! : ℕ) : ℝ)) =
            normL / (((d : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ)) := by
          rw [hrad p₁ hp12, hrad p₂ hp22, ← Real.sqrt_mul (by positivity),
            ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
          have hpf : ∀ p : ℕ, 2 ≤ p → p ! = p * (p - 1) * (p - 2)! := fun p h2 ↦ by
            conv_lhs => rw [show p = (p - 1) + 1 by omega]
            rw [Nat.factorial_succ, show p - 1 + 1 = p by omega]
            conv_lhs => rw [show p - 1 = (p - 2) + 1 by omega]
            rw [Nat.factorial_succ, show p - 2 + 1 = p - 1 by omega]; ring
          have hnum : (((((p₁ : ℕ) : ℝ) * ((p₁ - 1 : ℕ) : ℝ)) /
                  (((d : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ))) *
                ((((p₂ : ℕ) : ℝ) * ((p₂ - 1 : ℕ) : ℝ)) /
                  (((d : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ))) *
                ((((p₁ - 2)! * (d - 2 - (p₁ - 2))! : ℕ) : ℝ) *
                  (((p₂ - 2)! * (d - 2 - (p₂ - 2))! : ℕ) : ℝ))) =
              ((p₁ ! * (d - p₁)! * p₂ ! * (d - p₂)! : ℕ) : ℝ) *
                (1 / (((d : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ))) ^ 2 := by
            rw [hpf p₁ hp12, hpf p₂ hp22, show d - 2 - (p₁ - 2) = d - p₁ by omega,
              show d - 2 - (p₂ - 2) = d - p₂ by omega]; push_cast; field_simp [hden_ne]
          rw [hnum, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
          dsimp only [normL]; ring
        change Real.sqrt ((p₁ : ℝ) * ((p₁ : ℝ) - 1) / ((d : ℝ) * (d + 1))) *
          Real.sqrt ((p₂ : ℝ) * ((p₂ : ℝ) - 1) / ((d : ℝ) * (d + 1))) * _ * _ = _
        rw [hcoef]
    rw [hnormL, mul_assoc normL, hD_L, htermm1, hterm0, hterm1]
    have hpoly : ∀ q : ℕ,
        (((d : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ) * ((d + 2 : ℕ) : ℝ)) *
          ((A + 2 - (q : ℤ) : ℝ) * (A + 1 - (q : ℤ) : ℝ)) =
        ((d : ℕ) : ℝ) * (((d - p₁ + 1 : ℕ) : ℝ) * ((d - p₁ + 2 : ℕ) : ℝ) *
            (((d - p₂ + 1 : ℕ) : ℝ) * ((d - p₂ + 2 : ℕ) : ℝ))) +
          ((d + 1 : ℕ) : ℝ) * (2 * ((d - p₁ + 1 : ℕ) : ℝ) * ((d - p₂ + 1 : ℕ) : ℝ) *
            ((A + 2 - (q : ℤ) : ℝ) * (E - (q : ℤ) : ℝ) - (q : ℤ) * (C + (q : ℤ) : ℝ))) +
          ((d + 2 : ℕ) : ℝ) * ((A + 2 - (q : ℤ) : ℝ) * (A + 1 - (q : ℤ) : ℝ) *
              ((E - (q : ℤ) : ℝ) * (E - 1 - (q : ℤ) : ℝ)) -
            2 * (q : ℤ) * (C + (q : ℤ) : ℝ) * ((A + 2 - (q : ℤ) : ℝ) * (E - (q : ℤ) : ℝ)) +
            (q : ℤ) * ((q : ℤ) - 1) * (C + (q : ℤ) : ℝ) * (C + (q : ℤ) - 1 : ℝ)) := fun q ↦ by
      have hsub : ∀ p ≤ d, ∀ k : ℕ, ((d - p + k : ℕ) : ℝ) = (d : ℝ) - p + k := fun p hp k ↦ by
        rw [Nat.cast_add, Nat.cast_sub hp]
      rw [hsub p₁ hp₁ 1, hsub p₁ hp₁ 2, hsub p₂ hp₂ 1, hsub p₂ hp₂ 2]
      dsimp only [A, C, E]; push_cast; ring
    have hD0 : ((d : ℕ) : ℝ) ≠ 0 := by positivity
    have hD1 : ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hD2 : ((d + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    let S0 := ∑ q ∈ Finset.Icc 0 (d + 2),
      ((A + 2 - (q : ℤ) : ℝ) * (A + 1 - (q : ℤ) : ℝ)) * wTerm (A + 2) C E θ q
    let S1 := ∑ q ∈ Finset.Icc 0 (d + 2),
      (((d - p₁ + 1 : ℕ) : ℝ) * ((d - p₁ + 2 : ℕ) : ℝ) *
        (((d - p₂ + 1 : ℕ) : ℝ) * ((d - p₂ + 2 : ℕ) : ℝ))) * wTerm (A + 2) C E θ q
    let S2 := ∑ q ∈ Finset.Icc 0 (d + 2),
      (2 * ((d - p₁ + 1 : ℕ) : ℝ) * ((d - p₂ + 1 : ℕ) : ℝ) *
        ((A + 2 - (q : ℤ) : ℝ) * (E - (q : ℤ) : ℝ) -
          (q : ℤ) * (C + (q : ℤ) : ℝ))) * wTerm (A + 2) C E θ q
    let S3 := ∑ q ∈ Finset.Icc 0 (d + 2),
      ((A + 2 - (q : ℤ) : ℝ) * (A + 1 - (q : ℤ) : ℝ) *
          ((E - (q : ℤ) : ℝ) * (E - 1 - (q : ℤ) : ℝ)) -
        2 * (q : ℤ) * (C + (q : ℤ) : ℝ) *
          ((A + 2 - (q : ℤ) : ℝ) * (E - (q : ℤ) : ℝ)) +
        (q : ℤ) * ((q : ℤ) - 1) * (C + (q : ℤ) : ℝ) * (C + (q : ℤ) - 1 : ℝ)) *
        wTerm (A + 2) C E θ q
    have hsum_id : (((d : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ) * ((d + 2 : ℕ) : ℝ)) * S0 =
        ((d : ℕ) : ℝ) * S1 + ((d + 1 : ℕ) : ℝ) * S2 + ((d + 2 : ℕ) : ℝ) * S3 := by
      dsimp only [S0, S1, S2, S3]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q _ ↦ by linear_combination wTerm (A + 2) C E θ q * hpoly q
    change normL * S0 = normL / (((d : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ)) * S3 +
      normL / (((d : ℕ) : ℝ) * ((d + 2 : ℕ) : ℝ)) * S2 +
      normL / (((d + 2 : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ)) * S1
    field_simp [hD0, hD1, hD2]; linear_combination normL * hsum_id

private lemma sqrt_two_mul_sqrt_two_mul (x : ℝ) :
    Real.sqrt 2 * Real.sqrt (2 * x) = 2 * Real.sqrt x := by
  rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), show 2 * (2 * x) = 2 ^ 2 * x by ring,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

private lemma cgVjV1_ladder (j m : ℚ) (hj : ∃ d : ℕ, j = (d : ℚ) / 2) (hm : IsWeight j m)
    (j₀ : ℤ) (hj₀ : j₀ = -1 ∨ j₀ = 0 ∨ j₀ = 1) (m₂ : ℤ) (hm₂ : m₂ = 0 ∨ m₂ = 1) :
    Real.sqrt (((1 : ℝ) + m₂) * ((1 : ℝ) - m₂ + 1)) * cgVjV1 j m j₀ (m₂ - 1) =
      Real.sqrt (((j : ℝ) + j₀ + m + m₂) * ((j : ℝ) + j₀ - m - m₂ + 1)) * cgVjV1 j m j₀ m₂ -
        Real.sqrt (((j : ℝ) + m) * ((j : ℝ) - m + 1)) * cgVjV1 j (m - 1) j₀ m₂ := by
  obtain ⟨d, rfl⟩ := hj; obtain ⟨p, hp, rfl⟩ := weight_half_params hm
  by_cases habs : |(d : ℚ) / 2 - 1| ≤ (d : ℚ) / 2 + (j₀ : ℚ)
  · have hm₂_m1 : m₂ - 1 = -1 ∨ m₂ - 1 = 0 ∨ m₂ - 1 = 1 := by rcases hm₂ with rfl | rfl <;> omega
    have hm₂_3 : m₂ = -1 ∨ m₂ = 0 ∨ m₂ = 1 := by rcases hm₂ with rfl | rfl <;> omega
    have hdp : (0 : ℝ) ≤ (d : ℝ) - p := by rw [← Nat.cast_sub hp]; positivity
    have hlhs : Real.sqrt (((1 : ℝ) + m₂) * ((1 : ℝ) - m₂ + 1)) = Real.sqrt 2 := by
      rcases hm₂ with rfl | rfl <;> norm_num
    have hrad_m : ((((d : ℚ) / 2 : ℚ) : ℝ) + (((d : ℚ) / 2 - p : ℚ) : ℝ)) *
        ((((d : ℚ) / 2 : ℚ) : ℝ) - (((d : ℚ) / 2 - p : ℚ) : ℝ) + 1) =
        ((d : ℝ) - p) * ((p : ℝ) + 1) := by push_cast; ring
    have hrad_j : ((((d : ℚ) / 2 : ℚ) : ℝ) + j₀ + (((d : ℚ) / 2 - p : ℚ) : ℝ) + m₂) *
        ((((d : ℚ) / 2 : ℚ) : ℝ) + j₀ - (((d : ℚ) / 2 - p : ℚ) : ℝ) - m₂ + 1) =
        ((d : ℝ) - p + j₀ + m₂) * ((p : ℝ) + j₀ - m₂ + 1) := by push_cast; ring
    have hstep3 : Real.sqrt (((d : ℝ) - p) * ((p : ℝ) + 1)) *
        cgVjV1 ((d : ℚ) / 2) ((d : ℚ) / 2 - p - 1) j₀ m₂ =
        Real.sqrt (((d : ℝ) - p) * ((p : ℝ) + 1)) * cgVal d (p + 1) j₀ m₂ := by
      by_cases hpd : p = d
      · subst hpd; simp
      · rw [show (d : ℚ) / 2 - p - 1 = (d : ℚ) / 2 - (p + 1 : ℕ) by push_cast; ring,
          cgVjV1_eq_cgVal (by omega) j₀ hj₀ m₂ hm₂_3 habs]
    rw [hlhs, cgVjV1_eq_cgVal hp j₀ hj₀ (m₂ - 1) hm₂_m1 habs,
      cgVjV1_eq_cgVal hp j₀ hj₀ m₂ hm₂_3 habs, hrad_m, hrad_j, hstep3]
    rcases hj₀ with rfl | rfl | rfl
    · rcases hm₂ with rfl | rfl
      · rw [show (0 : ℤ) - 1 = -1 from rfl]; dsimp only [cgVal]
        simp only [Int.cast_neg, Int.cast_one, Int.cast_zero, Nat.cast_add, Nat.cast_one]
        by_cases hpd : p = d
        · subst hpd; simp
        · have hdp1 : (0 : ℝ) ≤ (d : ℝ) - p - 1 := by
            rw [show (d : ℝ) - p - 1 = ((d - 1 - p : ℕ) : ℝ) by
              rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring]; positivity
          rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
            show ((d : ℝ) - p + -1 + 0) * ((p : ℝ) + -1 - 0 + 1) =
              (p : ℝ) * ((d : ℝ) - p - 1) by ring,
            show 2 * (p : ℝ) * ((d : ℝ) - p) / ((d : ℝ) * (d + 1)) =
              (p : ℝ) * (2 * ((d : ℝ) - p)) / ((d : ℝ) * (d + 1)) by ring,
            mul_neg, sqrt_mul_sqrt_div_sq (p : ℝ) _ _ _ (by positivity) hdp1,
            show ((d : ℝ) - p) * ((p : ℝ) + 1) = ((p : ℝ) + 1) * ((d : ℝ) - p) by ring,
            show 2 * ((p : ℝ) + 1) * ((d : ℝ) - ((p : ℝ) + 1)) / ((d : ℝ) * (d + 1)) =
              ((p : ℝ) + 1) * (2 * ((d : ℝ) - p - 1)) / ((d : ℝ) * (d + 1)) by ring,
            mul_neg, sqrt_mul_sqrt_div_sq ((p : ℝ) + 1) _ _ _ (by positivity) hdp,
            show 2 * (((d : ℝ) - p) * ((d : ℝ) - p - 1) / ((d : ℝ) * (d + 1))) =
              ((d : ℝ) - p) * (2 * ((d : ℝ) - p - 1)) / ((d : ℝ) * (d + 1)) by ring,
            show ((d : ℝ) - p - 1) * (2 * ((d : ℝ) - p)) / ((d : ℝ) * (d + 1)) =
              ((d : ℝ) - p) * (2 * ((d : ℝ) - p - 1)) / ((d : ℝ) * (d + 1)) by ring]; ring
      · rw [show (1 : ℤ) - 1 = 0 from rfl]; dsimp only [cgVal]
        simp only [Int.cast_neg, Int.cast_one, Nat.cast_add, Nat.cast_one]
        by_cases hp0 : p = 0
        · subst hp0; simp
        · have hp1 : (0 : ℝ) ≤ (p : ℝ) - 1 := by
            rw [show (p : ℝ) - 1 = ((p - 1 : ℕ) : ℝ) by
              rw [Nat.cast_sub (by omega)]; push_cast; ring]; positivity
          rw [mul_neg, show 2 * (p : ℝ) * ((d : ℝ) - p) / ((d : ℝ) * (d + 1)) =
              2 * ((p : ℝ) * ((d : ℝ) - p) / ((d : ℝ) * (d + 1))) by ring,
            sqrt_two_mul_sqrt_two_mul,
            show ((d : ℝ) - p + -1 + 1) * ((p : ℝ) + -1 - 1 + 1) =
              ((p : ℝ) - 1) * ((d : ℝ) - p) by ring,
            show (p : ℝ) * ((p : ℝ) - 1) / ((d : ℝ) * (d + 1)) =
              ((p : ℝ) - 1) * (p : ℝ) / ((d : ℝ) * (d + 1)) by ring,
            sqrt_mul_sqrt_div_sq ((p : ℝ) - 1) _ _ _ hp1 hdp,
            show ((d : ℝ) - p) * ((p : ℝ) + 1) = ((p : ℝ) + 1) * ((d : ℝ) - p) by ring,
            show ((p : ℝ) + 1) * (((p : ℝ) + 1) - 1) / ((d : ℝ) * (d + 1)) =
              ((p : ℝ) + 1) * (p : ℝ) / ((d : ℝ) * (d + 1)) by ring,
            sqrt_mul_sqrt_div_sq ((p : ℝ) + 1) _ _ _ (by positivity) hdp,
            show (p : ℝ) * ((d : ℝ) - p) / ((d : ℝ) * (d + 1)) =
              ((d : ℝ) - p) * (p : ℝ) / ((d : ℝ) * (d + 1)) by ring]; ring
    · have hd1 : 1 ≤ d := by rw [abs_le] at habs; exact_mod_cast show (1 : ℚ) ≤ d by linarith
      have hsqD : Real.sqrt ((d : ℝ) * (d + 2)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      rcases hm₂ with rfl | rfl
      · rw [show (0 : ℤ) - 1 = -1 from rfl]; dsimp only [cgVal]
        simp only [Int.cast_zero, Nat.cast_add, Nat.cast_one]
        rw [show 2 * ((d : ℝ) - p) * ((p : ℝ) + 1) / ((d : ℝ) * (d + 2)) =
            2 * (((d : ℝ) - p) * ((p : ℝ) + 1) / ((d : ℝ) * (d + 2))) by ring,
          sqrt_two_mul_sqrt_two_mul,
          show ((d : ℝ) - p + 0 + 0) * ((p : ℝ) + 0 - 0 + 1) =
            ((d : ℝ) - p) * ((p : ℝ) + 1) by ring,
          Real.sqrt_div (by positivity)]; field_simp [hsqD]; ring
      · rw [show (1 : ℤ) - 1 = 0 from rfl]; dsimp only [cgVal]
        simp only [Int.cast_zero, Int.cast_one, Nat.cast_add, Nat.cast_one]
        rw [mul_neg, mul_neg,
          show ((d : ℝ) - p + 0 + 1) * ((p : ℝ) + 0 - 1 + 1) =
            ((p : ℝ) * ((d : ℝ) - p + 1)) * 1 by ring,
          show 2 * (p : ℝ) * ((d : ℝ) - p + 1) / ((d : ℝ) * (d + 2)) =
            ((p : ℝ) * ((d : ℝ) - p + 1)) * 2 / ((d : ℝ) * (d + 2)) by ring,
          sqrt_mul_sqrt_div_sq ((p : ℝ) * ((d : ℝ) - p + 1)) 1 2 _ (by positivity) (by norm_num),
          show ((d : ℝ) - p) * ((p : ℝ) + 1) = (((d : ℝ) - p) * ((p : ℝ) + 1)) * 1 by ring,
          show 2 * ((p : ℝ) + 1) * ((d : ℝ) - ((p : ℝ) + 1) + 1) / ((d : ℝ) * (d + 2)) =
            (((d : ℝ) - p) * ((p : ℝ) + 1)) * 2 / ((d : ℝ) * (d + 2)) by ring,
          sqrt_mul_sqrt_div_sq (((d : ℝ) - p) * ((p : ℝ) + 1)) 1 2 _ (by positivity) (by norm_num),
          show (1 : ℝ) * 2 / ((d : ℝ) * (d + 2)) = 2 / ((d : ℝ) * (d + 2)) by ring,
          Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]; field_simp [hsqD]; ring
    · rcases hm₂ with rfl | rfl
      · rw [show (0 : ℤ) - 1 = -1 from rfl]; dsimp only [cgVal]
        simp only [Int.cast_one, Int.cast_zero, Nat.cast_add, Nat.cast_one]
        rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
          show ((d : ℝ) - p + 1 + 0) * ((p : ℝ) + 1 - 0 + 1) =
            ((d : ℝ) - p + 1) * ((p : ℝ) + 2) by ring,
          show 2 * ((p : ℝ) + 1) * ((d : ℝ) - p + 1) / (((d : ℝ) + 2) * (d + 1)) =
            ((d : ℝ) - p + 1) * (2 * ((p : ℝ) + 1)) / (((d : ℝ) + 2) * (d + 1)) by ring,
          sqrt_mul_sqrt_div_sq ((d : ℝ) - p + 1) _ _ _ (by linarith) (by positivity),
          show 2 * ((p : ℝ) + 1 + 1) * ((d : ℝ) - ((p : ℝ) + 1) + 1) / (((d : ℝ) + 2) * (d + 1)) =
            ((d : ℝ) - p) * (2 * ((p : ℝ) + 2)) / (((d : ℝ) + 2) * (d + 1)) by ring,
          sqrt_mul_sqrt_div_sq ((d : ℝ) - p) _ _ _ hdp (by positivity),
          show ((p : ℝ) + 2) * (2 * ((p : ℝ) + 1)) / (((d : ℝ) + 2) * (d + 1)) =
            2 * (((p : ℝ) + 1) * ((p : ℝ) + 2) / (((d : ℝ) + 2) * (d + 1))) by ring,
          show ((p : ℝ) + 1) * (2 * ((p : ℝ) + 2)) / (((d : ℝ) + 2) * (d + 1)) =
            2 * (((p : ℝ) + 1) * ((p : ℝ) + 2) / (((d : ℝ) + 2) * (d + 1))) by ring]; ring
      · rw [show (1 : ℤ) - 1 = 0 from rfl]; dsimp only [cgVal]
        simp only [Int.cast_one, Nat.cast_add, Nat.cast_one]
        rw [show 2 * ((p : ℝ) + 1) * ((d : ℝ) - p + 1) / (((d : ℝ) + 2) * (d + 1)) =
            2 * (((p : ℝ) + 1) * ((d : ℝ) - p + 1) / (((d : ℝ) + 2) * (d + 1))) by ring,
          sqrt_two_mul_sqrt_two_mul,
          show ((d : ℝ) - p + 1 + 1) * ((p : ℝ) + 1 - 1 + 1) =
            ((d : ℝ) - p + 2) * ((p : ℝ) + 1) by ring,
          show ((d : ℝ) - p + 1) * ((d : ℝ) - p + 2) / (((d : ℝ) + 2) * (d + 1)) =
            ((d : ℝ) - p + 2) * ((d : ℝ) - p + 1) / (((d : ℝ) + 2) * (d + 1)) by ring,
          sqrt_mul_sqrt_div_sq ((d : ℝ) - p + 2) _ _ _ (by linarith) (by positivity),
          show ((d : ℝ) - ((p : ℝ) + 1) + 1) * ((d : ℝ) - ((p : ℝ) + 1) + 2) /
              (((d : ℝ) + 2) * (d + 1)) =
            ((d : ℝ) - p) * ((d : ℝ) - p + 1) / (((d : ℝ) + 2) * (d + 1)) by ring,
          sqrt_mul_sqrt_div_sq ((d : ℝ) - p) _ _ _ hdp (by positivity)]; ring
  · rw [cgVjV1_zero_of_lt_abs habs, cgVjV1_zero_of_lt_abs habs, cgVjV1_zero_of_lt_abs habs]; ring

/-! ### 2. $V^j \otimes V^1$ Wigner $D$-Product Expansion and Orthogonality -/

private lemma isWeight_one_cases {m : ℚ} (hm : IsWeight 1 m) :
    m = 1 ∨ m = 0 ∨ m = -1 := by
  obtain ⟨h1, _, p, hp⟩ := (isWeight_iff 1 m).mp hm
  have hp_le : p ≤ 2 := by exact_mod_cast show (p : ℚ) ≤ 2 by linarith
  rcases (show p = 0 ∨ p = 1 ∨ p = 2 by omega) with rfl | rfl | rfl <;>
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at hp
  · exact Or.inl (by linarith)
  · exact Or.inr (Or.inl (by linarith))
  · exact Or.inr (Or.inr (by linarith))

private lemma isWeight_one_of_int {m : ℤ} (hm : m = -1 ∨ m = 0 ∨ m = 1) :
    IsWeight 1 (m : ℚ) := by
  rcases hm with rfl | rfl | rfl
  · exact (isWeight_iff 1 (-1 : ℤ)).mpr ⟨by norm_num, by norm_num, 2, by norm_num⟩
  · exact (isWeight_iff 1 (0 : ℤ)).mpr ⟨by norm_num, by norm_num, 1, by norm_num⟩
  · exact (isWeight_iff 1 (1 : ℤ)).mpr ⟨by norm_num, by norm_num, 0, by norm_num⟩

private lemma sqrt_ladder_zero_of_not_isWeight {j m : ℚ} (hj : ∃ d : ℕ, j = (d : ℚ) / 2)
    (hm : IsWeight j m) (hm' : ¬IsWeight j (m - 1)) :
    Real.sqrt (((j : ℝ) + m) * ((j : ℝ) - m + 1)) = 0 := by
  obtain ⟨d, rfl⟩ := hj; obtain ⟨p, hp, rfl⟩ := weight_half_params hm
  have hpd : p = d := by
    by_contra hne; exact hm' (by
      rw [show (d : ℚ) / 2 - p - 1 = (d : ℚ) / 2 - (p + 1 : ℕ) by push_cast; ring]
      exact isWeight_half (by omega))
  rw [hpd, show (((d : ℚ) / 2 : ℚ) : ℝ) + (((d : ℚ) / 2 - d : ℚ) : ℝ) = 0 by push_cast; ring,
    zero_mul, Real.sqrt_zero]

private lemma drU2_const_mul (c : ℂ) {f : Matrix.unitaryGroup (Fin 2) ℂ → ℂ}
    (X : Matrix (Fin 2) (Fin 2) ℂ) (g : Matrix.unitaryGroup (Fin 2) ℂ)
    (hf : ∀ k : Fin 4, DifferentiableAt ℝ (fun t : ℝ ↦ f (g * u2OneParam k t)) 0) :
    drU2 X (fun x ↦ c * f x) g = c * drU2 X f g := by
  simp only [drU2_def, drU2Gen_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [((hf k).hasDerivAt.const_mul c).deriv]; ring

private lemma dlU2_const_mul (c : ℂ) {f : Matrix.unitaryGroup (Fin 2) ℂ → ℂ}
    (X : Matrix (Fin 2) (Fin 2) ℂ) (g : Matrix.unitaryGroup (Fin 2) ℂ)
    (hf : ∀ k : Fin 4, DifferentiableAt ℝ (fun t : ℝ ↦ f (u2OneParam k (-t) * g)) 0) :
    dlU2 X (fun x ↦ c * f x) g = c * dlU2 X f g := by
  simp only [dlU2_def, dlU2Gen_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [((hf k).hasDerivAt.const_mul c).deriv]; ring

private lemma drU2_sum {ι : Type*} (S : Finset ι) (F : ι → Matrix.unitaryGroup (Fin 2) ℂ → ℂ)
    (X : Matrix (Fin 2) (Fin 2) ℂ) (g : Matrix.unitaryGroup (Fin 2) ℂ)
    (hF : ∀ i ∈ S, ∀ k : Fin 4, DifferentiableAt ℝ (fun t : ℝ ↦ F i (g * u2OneParam k t)) 0) :
    drU2 X (fun x ↦ ∑ i ∈ S, F i x) g = ∑ i ∈ S, drU2 X (F i) g := by
  simp only [drU2_def, drU2Gen_def]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [← Finset.mul_sum, (HasDerivAt.fun_sum fun i hi ↦ (hF i hi k).hasDerivAt).deriv]

private lemma dlU2_sum {ι : Type*} (S : Finset ι) (F : ι → Matrix.unitaryGroup (Fin 2) ℂ → ℂ)
    (X : Matrix (Fin 2) (Fin 2) ℂ) (g : Matrix.unitaryGroup (Fin 2) ℂ)
    (hF : ∀ i ∈ S, ∀ k : Fin 4, DifferentiableAt ℝ (fun t : ℝ ↦ F i (u2OneParam k (-t) * g)) 0) :
    dlU2 X (fun x ↦ ∑ i ∈ S, F i x) g = ∑ i ∈ S, dlU2 X (F i) g := by
  simp only [dlU2_def, dlU2Gen_def]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [← Finset.mul_sum, (HasDerivAt.fun_sum fun i hi ↦ (hF i hi k).hasDerivAt).deriv]

private def cgTerm (j n₁ n₂ m₁₁ m₁₂ : ℚ) (m₂₁ m₂₂ j₀ : ℤ)
    (g : Matrix.unitaryGroup (Fin 2) ℂ) : ℂ :=
  (cgVjV1 j m₁₁ j₀ m₂₁ : ℂ) * (cgVjV1 j m₁₂ j₀ m₂₂ : ℂ) *
    wignerD (j + j₀) (n₁ + n₂) (m₁₁ + m₂₁) (m₁₂ + m₂₂) g

private lemma cgVjV1_mul_eq_zero_of_invalid {j m₁₁ m₁₂ : ℚ} {m₂₁ m₂₂ j₀ : ℤ}
    (h : ¬(|j - 1| ≤ j + (j₀ : ℚ) ∧ IsWeight (j + (j₀ : ℚ)) (m₁₁ + (m₂₁ : ℚ)) ∧
      IsWeight (j + (j₀ : ℚ)) (m₁₂ + (m₂₂ : ℚ)))) :
    (cgVjV1 j m₁₁ j₀ m₂₁ : ℂ) * (cgVjV1 j m₁₂ j₀ m₂₂ : ℂ) = 0 := by
  by_cases h1 : |j - 1| ≤ j + (j₀ : ℚ)
  · by_cases h2 : IsWeight (j + (j₀ : ℚ)) (m₁₁ + (m₂₁ : ℚ))
    · simp [cgVjV1_zero_of_not_isWeight (fun h3 ↦ h ⟨h1, h2, h3⟩)]
    · simp [cgVjV1_zero_of_not_isWeight h2]
  · simp [cgVjV1_zero_of_lt_abs h1]

private lemma differentiableAt_cgTerm_right {j n₁ n₂ m₁₁ m₁₂ : ℚ} {m₂₁ m₂₂ j₀ : ℤ}
    (hsc₁ : IsSpinCharge j n₁) (hsc₂ : IsSpinCharge 1 n₂)
    (k : Fin 4) (g : Matrix.unitaryGroup (Fin 2) ℂ) :
    DifferentiableAt ℝ (fun t : ℝ ↦ cgTerm j n₁ n₂ m₁₁ m₁₂ m₂₁ m₂₂ j₀ (g * u2OneParam k t)) 0 := by
  by_cases hok : |j - 1| ≤ j + (j₀ : ℚ) ∧ IsWeight (j + (j₀ : ℚ)) (m₁₁ + (m₂₁ : ℚ)) ∧
      IsWeight (j + (j₀ : ℚ)) (m₁₂ + (m₂₂ : ℚ))
  · exact (differentiableAt_wignerD_right_u2OneParam
      (isSpinCharge_add_int hsc₁ hsc₂ j₀ (le_trans (abs_nonneg _) hok.1))
      hok.2.1 hok.2.2 k g).const_mul _
  · simp only [cgTerm, cgVjV1_mul_eq_zero_of_invalid hok, zero_mul]; exact differentiableAt_const 0

private lemma differentiableAt_cgTerm_left {j n₁ n₂ m₁₁ m₁₂ : ℚ} {m₂₁ m₂₂ j₀ : ℤ}
    (hsc₁ : IsSpinCharge j n₁) (hsc₂ : IsSpinCharge 1 n₂)
    (k : Fin 4) (g : Matrix.unitaryGroup (Fin 2) ℂ) :
    DifferentiableAt ℝ
      (fun t : ℝ ↦ cgTerm j n₁ n₂ m₁₁ m₁₂ m₂₁ m₂₂ j₀ (u2OneParam k (-t) * g)) 0 := by
  by_cases hok : |j - 1| ≤ j + (j₀ : ℚ) ∧ IsWeight (j + (j₀ : ℚ)) (m₁₁ + (m₂₁ : ℚ)) ∧
      IsWeight (j + (j₀ : ℚ)) (m₁₂ + (m₂₂ : ℚ))
  · exact (differentiableAt_wignerD_left_u2OneParam
      (isSpinCharge_add_int hsc₁ hsc₂ j₀ (le_trans (abs_nonneg _) hok.1))
      hok.2.1 hok.2.2 k g).const_mul _
  · simp only [cgTerm, cgVjV1_mul_eq_zero_of_invalid hok, zero_mul]; exact differentiableAt_const 0

private lemma drU2_cgTerm {j n₁ n₂ m₁₁ m₁₂ : ℚ} {m₂₁ m₂₂ j₀ : ℤ}
    (hsc₁ : IsSpinCharge j n₁) (hsc₂ : IsSpinCharge 1 n₂) (g : Matrix.unitaryGroup (Fin 2) ℂ) :
    drU2 (u2Gen 1 + I • u2Gen 2) (cgTerm j n₁ n₂ m₁₁ m₁₂ m₂₁ m₂₂ j₀) g =
      I * (cgVjV1 j m₁₁ j₀ m₂₁ : ℂ) *
        ((Real.sqrt (((j : ℝ) + j₀ + m₁₂ + m₂₂) * ((j : ℝ) + j₀ - m₁₂ - m₂₂ + 1)) : ℂ) *
          (cgVjV1 j m₁₂ j₀ m₂₂ : ℂ)) *
        wignerD (j + j₀) (n₁ + n₂) (m₁₁ + m₂₁) (m₁₂ + (m₂₂ - 1 : ℤ)) g := by
  by_cases hok : |j - 1| ≤ j + (j₀ : ℚ) ∧ IsWeight (j + (j₀ : ℚ)) (m₁₁ + (m₂₁ : ℚ)) ∧
      IsWeight (j + (j₀ : ℚ)) (m₁₂ + (m₂₂ : ℚ))
  · have hsc' := isSpinCharge_add_int hsc₁ hsc₂ j₀ (le_trans (abs_nonneg _) hok.1)
    change drU2 (u2Gen 1 + I • u2Gen 2) (fun x ↦ ((cgVjV1 j m₁₁ j₀ m₂₁ : ℂ) *
      (cgVjV1 j m₁₂ j₀ m₂₂ : ℂ)) * wignerD (j + j₀) (n₁ + n₂) (m₁₁ + m₂₁) (m₁₂ + m₂₂) x) g = _
    rw [drU2_const_mul _ _ g (fun k ↦ differentiableAt_wignerD_right_u2OneParam hsc'
        hok.2.1 hok.2.2 k g), drU2_u2Gen_one_add_I_two hsc' hok.2.1 hok.2.2 g,
      show m₁₂ + (m₂₂ : ℚ) - 1 = m₁₂ + ((m₂₂ - 1 : ℤ) : ℚ) by push_cast; ring,
      show (((j + (j₀ : ℚ) : ℚ) : ℝ) + ((m₁₂ + (m₂₂ : ℚ) : ℚ) : ℝ)) *
          (((j + (j₀ : ℚ) : ℚ) : ℝ) - ((m₁₂ + (m₂₂ : ℚ) : ℚ) : ℝ) + 1) =
        ((j : ℝ) + j₀ + m₁₂ + m₂₂) * ((j : ℝ) + j₀ - m₁₂ - m₂₂ + 1) by push_cast; ring]; ring
  · have hz := cgVjV1_mul_eq_zero_of_invalid hok
    rw [show cgTerm j n₁ n₂ m₁₁ m₁₂ m₂₁ m₂₂ j₀ = fun _ ↦ 0 from
        funext fun _ ↦ by simp only [cgTerm, hz, zero_mul],
      show drU2 (u2Gen 1 + I • u2Gen 2) (fun _ ↦ (0 : ℂ)) g = 0 by simp [drU2_def, drU2Gen_def]]
    linear_combination -I * (Real.sqrt (((j : ℝ) + j₀ + m₁₂ + m₂₂) *
      ((j : ℝ) + j₀ - m₁₂ - m₂₂ + 1)) : ℂ) *
      wignerD (j + j₀) (n₁ + n₂) (m₁₁ + m₂₁) (m₁₂ + (m₂₂ - 1 : ℤ)) g * hz

private lemma dlU2_cgTerm {j n₁ n₂ m₁₁ m₁₂ : ℚ} {m₂₁ m₂₂ j₀ : ℤ}
    (hsc₁ : IsSpinCharge j n₁) (hsc₂ : IsSpinCharge 1 n₂) (g : Matrix.unitaryGroup (Fin 2) ℂ) :
    dlU2 (u2Gen 1 - I • u2Gen 2) (cgTerm j n₁ n₂ m₁₁ m₁₂ m₂₁ m₂₂ j₀) g =
      -I * ((Real.sqrt (((j : ℝ) + j₀ + m₁₁ + m₂₁) * ((j : ℝ) + j₀ - m₁₁ - m₂₁ + 1)) : ℂ) *
        (cgVjV1 j m₁₁ j₀ m₂₁ : ℂ)) * (cgVjV1 j m₁₂ j₀ m₂₂ : ℂ) *
        wignerD (j + j₀) (n₁ + n₂) (m₁₁ + (m₂₁ - 1 : ℤ)) (m₁₂ + m₂₂) g := by
  by_cases hok : |j - 1| ≤ j + (j₀ : ℚ) ∧ IsWeight (j + (j₀ : ℚ)) (m₁₁ + (m₂₁ : ℚ)) ∧
      IsWeight (j + (j₀ : ℚ)) (m₁₂ + (m₂₂ : ℚ))
  · have hsc' := isSpinCharge_add_int hsc₁ hsc₂ j₀ (le_trans (abs_nonneg _) hok.1)
    change dlU2 (u2Gen 1 - I • u2Gen 2) (fun x ↦ ((cgVjV1 j m₁₁ j₀ m₂₁ : ℂ) *
      (cgVjV1 j m₁₂ j₀ m₂₂ : ℂ)) * wignerD (j + j₀) (n₁ + n₂) (m₁₁ + m₂₁) (m₁₂ + m₂₂) x) g = _
    rw [dlU2_const_mul _ _ g (fun k ↦ differentiableAt_wignerD_left_u2OneParam hsc'
        hok.2.1 hok.2.2 k g), dlU2_u2Gen_one_sub_I_two hsc' hok.2.1 hok.2.2 g,
      show m₁₁ + (m₂₁ : ℚ) - 1 = m₁₁ + ((m₂₁ - 1 : ℤ) : ℚ) by push_cast; ring,
      show (((j + (j₀ : ℚ) : ℚ) : ℝ) + ((m₁₁ + (m₂₁ : ℚ) : ℚ) : ℝ)) *
          (((j + (j₀ : ℚ) : ℚ) : ℝ) - ((m₁₁ + (m₂₁ : ℚ) : ℚ) : ℝ) + 1) =
        ((j : ℝ) + j₀ + m₁₁ + m₂₁) * ((j : ℝ) + j₀ - m₁₁ - m₂₁ + 1) by push_cast; ring]; ring
  · have hz := cgVjV1_mul_eq_zero_of_invalid hok
    rw [show cgTerm j n₁ n₂ m₁₁ m₁₂ m₂₁ m₂₂ j₀ = fun _ ↦ 0 from
        funext fun _ ↦ by simp only [cgTerm, hz, zero_mul],
      show dlU2 (u2Gen 1 - I • u2Gen 2) (fun _ ↦ (0 : ℂ)) g = 0 by simp [dlU2_def, dlU2Gen_def]]
    linear_combination I * (Real.sqrt (((j : ℝ) + j₀ + m₁₁ + m₂₁) *
      ((j : ℝ) + j₀ - m₁₁ - m₂₁ + 1)) : ℂ) *
      wignerD (j + j₀) (n₁ + n₂) (m₁₁ + (m₂₁ - 1 : ℤ)) (m₁₂ + m₂₂) g * hz

private lemma wignerD_mul_one_base {j n₁ n₂ m₁₁ m₁₂ : ℚ} (hsc₁ : IsSpinCharge j n₁)
    (hsc₂ : IsSpinCharge 1 n₂) (hm₁₁ : IsWeight j m₁₁) (hm₁₂ : IsWeight j m₁₂)
    (g : Matrix.unitaryGroup (Fin 2) ℂ) :
    wignerD j n₁ m₁₁ m₁₂ g * wignerD 1 n₂ (1 : ℤ) (1 : ℤ) g =
      ∑ j₀ ∈ ({-1, 0, 1} : Finset ℤ), cgTerm j n₁ n₂ m₁₁ m₁₂ 1 1 j₀ g := by
  obtain ⟨ζ, ψ, θ, phi, rfl⟩ := u2Euler_surjective g
  obtain ⟨⟨d, rfl⟩, _⟩ := (isSpinCharge_iff _ _).mp hsc₁
  obtain ⟨p₁, hp₁, rfl⟩ := weight_half_params hm₁₁
  obtain ⟨p₂, hp₂, rfl⟩ := weight_half_params hm₁₂
  have hw1 : IsWeight 1 (1 : ℤ) := isWeight_one_of_int (Or.inr (Or.inr rfl))
  have hc1_sq : (wignerNormC 1 (1 : ℤ) : ℂ) * (wignerNormC 1 (1 : ℤ) : ℂ) *
      (wignerSmallD 1 (1 : ℤ) (1 : ℤ) θ : ℂ) = ((Real.cos (θ / 2) ^ 2 : ℝ) : ℂ) := by
    rw [Int.cast_one, wignerNormC_one_one, wignerSmallD_one_one, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul]
    congr 1; rw [Real.mul_self_sqrt (by norm_num)]; ring
  rw [wignerD_u2Euler hsc₁ hm₁₁ hm₁₂, wignerD_u2Euler hsc₂ hw1 hw1]
  trans cexp (I * ((n₁ + n₂ : ℚ) : ℂ) * ζ) *
      cexp (I * ((((d : ℚ) / 2 - p₁ + (1 : ℤ) : ℚ) : ℂ) * ψ +
        (((d : ℚ) / 2 - p₂ + (1 : ℤ) : ℚ) : ℂ) * phi)) *
      (((wignerNormC ((d : ℚ) / 2) ((d : ℚ) / 2 - p₁) *
        wignerNormC ((d : ℚ) / 2) ((d : ℚ) / 2 - p₂) *
        wignerSmallD ((d : ℚ) / 2) ((d : ℚ) / 2 - p₁) ((d : ℚ) / 2 - p₂) θ) *
        Real.cos (θ / 2) ^ 2 : ℝ) : ℂ)
  · trans (cexp (I * (n₁ : ℂ) * ζ) * cexp (I * (n₂ : ℂ) * ζ)) *
        (cexp (I * ((((d : ℚ) / 2 - p₁ : ℚ) : ℂ) * ψ + (((d : ℚ) / 2 - p₂ : ℚ) : ℂ) * phi)) *
          cexp (I * ((((1 : ℤ) : ℚ) : ℂ) * ψ + (((1 : ℤ) : ℚ) : ℂ) * phi))) *
        ((wignerNormC ((d : ℚ) / 2) ((d : ℚ) / 2 - p₁) : ℂ) *
          (wignerNormC ((d : ℚ) / 2) ((d : ℚ) / 2 - p₂) : ℂ) *
          (wignerSmallD ((d : ℚ) / 2) ((d : ℚ) / 2 - p₁) ((d : ℚ) / 2 - p₂) θ : ℂ) *
          ((wignerNormC 1 (1 : ℤ) : ℂ) * (wignerNormC 1 (1 : ℤ) : ℂ) *
            (wignerSmallD 1 (1 : ℤ) (1 : ℤ) θ : ℂ)))
    · ring
    · rw [hc1_sq, ← Complex.exp_add, ← Complex.exp_add]
      simp only [Complex.ofReal_mul]; congr 2 <;> (congr 1; push_cast; ring)
  · rw [wignerSmallD_mul_one_one hp₁ hp₂ θ]
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
    dsimp only [cgTerm]
    by_cases hok : |(d : ℚ) / 2 - 1| ≤ (d : ℚ) / 2 + (j₀ : ℚ) ∧
        IsWeight ((d : ℚ) / 2 + (j₀ : ℚ)) ((d : ℚ) / 2 - p₁ + (1 : ℤ)) ∧
        IsWeight ((d : ℚ) / 2 + (j₀ : ℚ)) ((d : ℚ) / 2 - p₂ + (1 : ℤ))
    · rw [wignerD_u2Euler (isSpinCharge_add_int hsc₁ hsc₂ j₀ (le_trans (abs_nonneg _) hok.1))
          hok.2.1 hok.2.2]
      simp only [Int.cast_one]; ring
    · rw [cgVjV1_mul_eq_zero_of_invalid hok, zero_mul]; simp only [mul_zero, zero_mul]

private lemma wignerD_mul_one_step_right {j n₁ n₂ m₁₁ : ℚ} {m₂₁ m₂₂ : ℤ}
    (hsc₁ : IsSpinCharge j n₁) (hsc₂ : IsSpinCharge 1 n₂) (hm₁₁ : IsWeight j m₁₁)
    (hm₂₁ : m₂₁ = -1 ∨ m₂₁ = 0 ∨ m₂₁ = 1) (hm₂₂ : m₂₂ = 0 ∨ m₂₂ = 1)
    (ih : ∀ m₁₂', IsWeight j m₁₂' → ∀ x, wignerD j n₁ m₁₁ m₁₂' x * wignerD 1 n₂ m₂₁ m₂₂ x =
      ∑ j₀ ∈ ({-1, 0, 1} : Finset ℤ), cgTerm j n₁ n₂ m₁₁ m₁₂' m₂₁ m₂₂ j₀ x) :
    ∀ m₁₂, IsWeight j m₁₂ → ∀ g, wignerD j n₁ m₁₁ m₁₂ g * wignerD 1 n₂ m₂₁ (m₂₂ - 1 : ℤ) g =
      ∑ j₀ ∈ ({-1, 0, 1} : Finset ℤ), cgTerm j n₁ n₂ m₁₁ m₁₂ m₂₁ (m₂₂ - 1) j₀ g := by
  intro m₁₂ hm₁₂ g
  have hw₂₁ := isWeight_one_of_int hm₂₁
  have hw₂₂ := isWeight_one_of_int (hm₂₂.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr))
  have hdiff := congrFun (congrArg (drU2 (u2Gen 1 + I • u2Gen 2)) (funext (ih m₁₂ hm₁₂))) g
  rw [drU2_mul _ g (fun k ↦ differentiableAt_wignerD_right_u2OneParam hsc₁ hm₁₁ hm₁₂ k g)
      (fun k ↦ differentiableAt_wignerD_right_u2OneParam hsc₂ hw₂₁ hw₂₂ k g),
    drU2_u2Gen_one_add_I_two hsc₁ hm₁₁ hm₁₂ g, drU2_u2Gen_one_add_I_two hsc₂ hw₂₁ hw₂₂ g,
    drU2_sum _ _ _ g (fun j₀ _ k ↦ differentiableAt_cgTerm_right hsc₁ hsc₂ k g)] at hdiff
  have hsub : I * (Real.sqrt (((j : ℝ) + m₁₂) * ((j : ℝ) - m₁₂ + 1)) : ℂ) *
        wignerD j n₁ m₁₁ (m₁₂ - 1) g * wignerD 1 n₂ m₂₁ m₂₂ g =
      ∑ j₀ ∈ ({-1, 0, 1} : Finset ℤ), I * (cgVjV1 j m₁₁ j₀ m₂₁ : ℂ) *
        ((Real.sqrt (((j : ℝ) + m₁₂) * ((j : ℝ) - m₁₂ + 1)) : ℂ) *
          (cgVjV1 j (m₁₂ - 1) j₀ m₂₂ : ℂ)) *
        wignerD (j + j₀) (n₁ + n₂) (m₁₁ + m₂₁) (m₁₂ + (m₂₂ - 1 : ℤ)) g := by
    by_cases hm' : IsWeight j (m₁₂ - 1)
    · rw [mul_assoc, ih (m₁₂ - 1) hm' g, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j₀ _ ↦ by
        dsimp only [cgTerm]
        rw [show m₁₂ - 1 + (m₂₂ : ℚ) = m₁₂ + ((m₂₂ - 1 : ℤ) : ℚ) by push_cast; ring]; ring
    · rw [sqrt_ladder_zero_of_not_isWeight ((isSpinCharge_iff _ _).mp hsc₁).1 hm₁₂ hm']; simp
  apply mul_left_cancel₀ (mul_ne_zero I_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) :
    I * (Real.sqrt 2 : ℂ) ≠ 0)
  rw [Finset.mul_sum]
  have hrhs : ∑ j₀ ∈ ({-1, 0, 1} : Finset ℤ),
        drU2 (u2Gen 1 + I • u2Gen 2) (cgTerm j n₁ n₂ m₁₁ m₁₂ m₂₁ m₂₂ j₀) g -
      ∑ j₀ ∈ ({-1, 0, 1} : Finset ℤ), I * (cgVjV1 j m₁₁ j₀ m₂₁ : ℂ) *
        ((Real.sqrt (((j : ℝ) + m₁₂) * ((j : ℝ) - m₁₂ + 1)) : ℂ) *
          (cgVjV1 j (m₁₂ - 1) j₀ m₂₂ : ℂ)) *
        wignerD (j + j₀) (n₁ + n₂) (m₁₁ + m₂₁) (m₁₂ + (m₂₂ - 1 : ℤ)) g =
      ∑ j₀ ∈ ({-1, 0, 1} : Finset ℤ),
        I * (Real.sqrt 2 : ℂ) * cgTerm j n₁ n₂ m₁₁ m₁₂ m₂₁ (m₂₂ - 1) j₀ g := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j₀ hj₀ ↦ ?_
    have hlad := congrArg Complex.ofReal (cgVjV1_ladder j m₁₂
      ((isSpinCharge_iff _ _).mp hsc₁).1 hm₁₂ j₀ (by simpa using hj₀) m₂₂ hm₂₂)
    rw [show Real.sqrt (((1 : ℝ) + m₂₂) * ((1 : ℝ) - m₂₂ + 1)) = Real.sqrt 2 by
      rcases hm₂₂ with rfl | rfl <;> norm_num] at hlad
    push_cast at hlad; rw [drU2_cgTerm hsc₁ hsc₂ g]; dsimp only [cgTerm]
    linear_combination -I * (cgVjV1 j m₁₁ j₀ m₂₁ : ℂ) *
      wignerD (j + j₀) (n₁ + n₂) (m₁₁ + m₂₁) (m₁₂ + (m₂₂ - 1 : ℤ)) g * hlad
  rw [hsub, show Real.sqrt ((((1 : ℚ) : ℝ) + ((m₂₂ : ℚ) : ℝ)) *
      ((((1 : ℚ) : ℝ) - ((m₂₂ : ℚ) : ℝ)) + 1)) = Real.sqrt 2 by
        rcases hm₂₂ with rfl | rfl <;> norm_num,
    show (m₂₂ : ℚ) - 1 = ((m₂₂ - 1 : ℤ) : ℚ) by push_cast; ring] at hdiff
  rw [← hrhs, ← hdiff]; ring

private lemma wignerD_mul_one_step_left {j n₁ n₂ m₁₂ : ℚ} {m₂₁ m₂₂ : ℤ}
    (hsc₁ : IsSpinCharge j n₁) (hsc₂ : IsSpinCharge 1 n₂) (hm₁₂ : IsWeight j m₁₂)
    (hm₂₁ : m₂₁ = 0 ∨ m₂₁ = 1) (hm₂₂ : m₂₂ = -1 ∨ m₂₂ = 0 ∨ m₂₂ = 1)
    (ih : ∀ m₁₁', IsWeight j m₁₁' → ∀ x, wignerD j n₁ m₁₁' m₁₂ x * wignerD 1 n₂ m₂₁ m₂₂ x =
      ∑ j₀ ∈ ({-1, 0, 1} : Finset ℤ), cgTerm j n₁ n₂ m₁₁' m₁₂ m₂₁ m₂₂ j₀ x) :
    ∀ m₁₁, IsWeight j m₁₁ → ∀ g, wignerD j n₁ m₁₁ m₁₂ g * wignerD 1 n₂ (m₂₁ - 1 : ℤ) m₂₂ g =
      ∑ j₀ ∈ ({-1, 0, 1} : Finset ℤ), cgTerm j n₁ n₂ m₁₁ m₁₂ (m₂₁ - 1) m₂₂ j₀ g := by
  intro m₁₁ hm₁₁ g
  have hw₂₁ := isWeight_one_of_int (hm₂₁.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr))
  have hw₂₂ := isWeight_one_of_int hm₂₂
  have hdiff := congrFun (congrArg (dlU2 (u2Gen 1 - I • u2Gen 2)) (funext (ih m₁₁ hm₁₁))) g
  rw [dlU2_mul _ g (fun k ↦ differentiableAt_wignerD_left_u2OneParam hsc₁ hm₁₁ hm₁₂ k g)
      (fun k ↦ differentiableAt_wignerD_left_u2OneParam hsc₂ hw₂₁ hw₂₂ k g),
    dlU2_u2Gen_one_sub_I_two hsc₁ hm₁₁ hm₁₂ g, dlU2_u2Gen_one_sub_I_two hsc₂ hw₂₁ hw₂₂ g,
    dlU2_sum _ _ _ g (fun j₀ _ k ↦ differentiableAt_cgTerm_left hsc₁ hsc₂ k g)] at hdiff
  have hsub : -I * (Real.sqrt (((j : ℝ) + m₁₁) * ((j : ℝ) - m₁₁ + 1)) : ℂ) *
        wignerD j n₁ (m₁₁ - 1) m₁₂ g * wignerD 1 n₂ m₂₁ m₂₂ g =
      ∑ j₀ ∈ ({-1, 0, 1} : Finset ℤ),
        -I * ((Real.sqrt (((j : ℝ) + m₁₁) * ((j : ℝ) - m₁₁ + 1)) : ℂ) *
          (cgVjV1 j (m₁₁ - 1) j₀ m₂₁ : ℂ)) * (cgVjV1 j m₁₂ j₀ m₂₂ : ℂ) *
          wignerD (j + j₀) (n₁ + n₂) (m₁₁ + (m₂₁ - 1 : ℤ)) (m₁₂ + m₂₂) g := by
    by_cases hm' : IsWeight j (m₁₁ - 1)
    · rw [mul_assoc, ih (m₁₁ - 1) hm' g, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j₀ _ ↦ by
        dsimp only [cgTerm]
        rw [show m₁₁ - 1 + (m₂₁ : ℚ) = m₁₁ + ((m₂₁ - 1 : ℤ) : ℚ) by push_cast; ring]; ring
    · rw [sqrt_ladder_zero_of_not_isWeight ((isSpinCharge_iff _ _).mp hsc₁).1 hm₁₁ hm']; simp
  apply mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.mpr I_ne_zero)
    (Complex.ofReal_ne_zero.mpr (by positivity)) : -I * (Real.sqrt 2 : ℂ) ≠ 0)
  rw [Finset.mul_sum]
  have hrhs : ∑ j₀ ∈ ({-1, 0, 1} : Finset ℤ),
        dlU2 (u2Gen 1 - I • u2Gen 2) (cgTerm j n₁ n₂ m₁₁ m₁₂ m₂₁ m₂₂ j₀) g -
      ∑ j₀ ∈ ({-1, 0, 1} : Finset ℤ),
        -I * ((Real.sqrt (((j : ℝ) + m₁₁) * ((j : ℝ) - m₁₁ + 1)) : ℂ) *
          (cgVjV1 j (m₁₁ - 1) j₀ m₂₁ : ℂ)) * (cgVjV1 j m₁₂ j₀ m₂₂ : ℂ) *
          wignerD (j + j₀) (n₁ + n₂) (m₁₁ + (m₂₁ - 1 : ℤ)) (m₁₂ + m₂₂) g =
      ∑ j₀ ∈ ({-1, 0, 1} : Finset ℤ),
        (-I * (Real.sqrt 2 : ℂ)) * cgTerm j n₁ n₂ m₁₁ m₁₂ (m₂₁ - 1) m₂₂ j₀ g := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j₀ hj₀ ↦ ?_
    have hlad := congrArg Complex.ofReal (cgVjV1_ladder j m₁₁
      ((isSpinCharge_iff _ _).mp hsc₁).1 hm₁₁ j₀ (by simpa using hj₀) m₂₁ hm₂₁)
    rw [show Real.sqrt (((1 : ℝ) + m₂₁) * ((1 : ℝ) - m₂₁ + 1)) = Real.sqrt 2 by
      rcases hm₂₁ with rfl | rfl <;> norm_num] at hlad
    push_cast at hlad; rw [dlU2_cgTerm hsc₁ hsc₂ g]; dsimp only [cgTerm]
    linear_combination I * (cgVjV1 j m₁₂ j₀ m₂₂ : ℂ) *
      wignerD (j + j₀) (n₁ + n₂) (m₁₁ + (m₂₁ - 1 : ℤ)) (m₁₂ + m₂₂) g * hlad
  rw [hsub, show Real.sqrt ((((1 : ℚ) : ℝ) + ((m₂₁ : ℚ) : ℝ)) *
      ((((1 : ℚ) : ℝ) - ((m₂₁ : ℚ) : ℝ)) + 1)) = Real.sqrt 2 by
        rcases hm₂₁ with rfl | rfl <;> norm_num,
    show (m₂₁ : ℚ) - 1 = ((m₂₁ - 1 : ℤ) : ℚ) by push_cast; ring] at hdiff
  rw [← hrhs, ← hdiff]; ring

/-- **$V^j \otimes V^1$ Wigner $D$-product expansion** (,
lines 1938–1943, specialized to $j_2 = 1$). -/
theorem wignerD_mul_one {j n₁ n₂ m₁₁ m₁₂ m₂₁ m₂₂ : ℚ}
    (hsc₁ : IsSpinCharge j n₁) (hsc₂ : IsSpinCharge 1 n₂)
    (hm₁₁ : IsWeight j m₁₁) (hm₁₂ : IsWeight j m₁₂)
    (hm₂₁ : IsWeight 1 m₂₁) (hm₂₂ : IsWeight 1 m₂₂)
    (g : Matrix.unitaryGroup (Fin 2) ℂ) :
    wignerD j n₁ m₁₁ m₁₂ g * wignerD 1 n₂ m₂₁ m₂₂ g =
      ∑ j₀ ∈ ({-1, 0, 1} : Finset ℤ),
        (cgVjV1 j m₁₁ j₀ ⌊m₂₁⌋ : ℂ) * (cgVjV1 j m₁₂ j₀ ⌊m₂₂⌋ : ℂ) *
          wignerD (j + j₀) (n₁ + n₂) (m₁₁ + m₂₁) (m₁₂ + m₂₂) g := by
  let P (k₁ k₂ : ℤ) : Prop := ∀ m₁₁' m₁₂', IsWeight j m₁₁' → IsWeight j m₁₂' → ∀ x,
    wignerD j n₁ m₁₁' m₁₂' x * wignerD 1 n₂ (k₁ : ℚ) (k₂ : ℚ) x =
      ∑ j₀ ∈ ({-1, 0, 1} : Finset ℤ), cgTerm j n₁ n₂ m₁₁' m₁₂' k₁ k₂ j₀ x
  have h11 : P 1 1 := fun _ _ h₁ h₂ x ↦ wignerD_mul_one_base hsc₁ hsc₂ h₁ h₂ x
  have h10 : P 1 0 := fun m₁₁' m₁₂' h₁ h₂ x ↦ wignerD_mul_one_step_right hsc₁ hsc₂ h₁
    (Or.inr (Or.inr rfl)) (Or.inr rfl) (h11 m₁₁' · h₁) m₁₂' h₂ x
  have h1m1 : P 1 (-1) := fun m₁₁' m₁₂' h₁ h₂ x ↦ wignerD_mul_one_step_right hsc₁ hsc₂ h₁
    (Or.inr (Or.inr rfl)) (Or.inl rfl) (h10 m₁₁' · h₁) m₁₂' h₂ x
  have h1_all : ∀ k₂ : ℤ, k₂ = -1 ∨ k₂ = 0 ∨ k₂ = 1 → P 1 k₂ := by
    rintro k₂ (rfl | rfl | rfl) <;> [exact h1m1; exact h10; exact h11]
  have h0_all : ∀ k₂ : ℤ, k₂ = -1 ∨ k₂ = 0 ∨ k₂ = 1 → P 0 k₂ :=
    fun k₂ hk₂ m₁₁' m₁₂' h₁ h₂ x ↦ wignerD_mul_one_step_left hsc₁ hsc₂ h₂
      (Or.inr rfl) hk₂ (fun m₁₁'' h₁'' ↦ h1_all k₂ hk₂ m₁₁'' m₁₂' h₁'' h₂) m₁₁' h₁ x
  have hm1_all : ∀ k₂ : ℤ, k₂ = -1 ∨ k₂ = 0 ∨ k₂ = 1 → P (-1) k₂ :=
    fun k₂ hk₂ m₁₁' m₁₂' h₁ h₂ x ↦ wignerD_mul_one_step_left hsc₁ hsc₂ h₂
      (Or.inl rfl) hk₂ (fun m₁₁'' h₁'' ↦ h0_all k₂ hk₂ m₁₁'' m₁₂' h₁'' h₂) m₁₁' h₁ x
  have hk₁ : m₂₁ = (⌊m₂₁⌋ : ℚ) ∧ (⌊m₂₁⌋ = -1 ∨ ⌊m₂₁⌋ = 0 ∨ ⌊m₂₁⌋ = 1) := by
    rcases isWeight_one_cases hm₂₁ with rfl | rfl | rfl <;> norm_num
  have hk₂ : m₂₂ = (⌊m₂₂⌋ : ℚ) ∧ (⌊m₂₂⌋ = -1 ∨ ⌊m₂₂⌋ = 0 ∨ ⌊m₂₂⌋ = 1) := by
    rcases isWeight_one_cases hm₂₂ with rfl | rfl | rfl <;> norm_num
  conv_lhs => rw [hk₁.1, hk₂.1]
  conv_rhs => enter [2, j₀]; rw [hk₁.1, hk₂.1]
  rcases hk₁.2 with h | h | h <;> rw [h]
  · exact hm1_all ⌊m₂₂⌋ hk₂.2 m₁₁ m₁₂ hm₁₁ hm₁₂ g
  · exact h0_all ⌊m₂₂⌋ hk₂.2 m₁₁ m₁₂ hm₁₁ hm₁₂ g
  · exact h1_all ⌊m₂₂⌋ hk₂.2 m₁₁ m₁₂ hm₁₁ hm₁₂ g

/-- Column orthogonality of the $V^j \otimes V^1$ Clebsch–Gordan table:
summing over $j_0 \in \{-1, 0, 1\}$ at fixed total weight $m_{11} + m_{21} = m_{12} + m_{22}$. -/
theorem cgVjV1_orthog_col {j m₁₁ m₁₂ : ℚ} {m₂₁ m₂₂ : ℤ} (hj : ∃ d : ℕ, j = (d : ℚ) / 2)
    (hm₁₁ : IsWeight j m₁₁) (hm₁₂ : IsWeight j m₁₂)
    (hm₂₁ : m₂₁ = -1 ∨ m₂₁ = 0 ∨ m₂₁ = 1) (hm₂₂ : m₂₂ = -1 ∨ m₂₂ = 0 ∨ m₂₂ = 1)
    (hM : m₁₁ + (m₂₁ : ℚ) = m₁₂ + (m₂₂ : ℚ)) :
    ∑ j₀ ∈ ({-1, 0, 1} : Finset ℤ), cgVjV1 j m₁₁ j₀ m₂₁ * cgVjV1 j m₁₂ j₀ m₂₂ =
      if m₂₁ = m₂₂ then 1 else 0 := by
  obtain ⟨d, rfl⟩ := hj
  have hsc₁ : IsSpinCharge ((d : ℚ) / 2) ((d : ℚ) / 2) :=
    (isSpinCharge_iff _ _).mpr ⟨⟨d, rfl⟩, ⟨d, by push_cast; ring⟩⟩
  have hsc₂ : IsSpinCharge 1 1 := (isSpinCharge_iff 1 1).mpr ⟨⟨2, by norm_num⟩, ⟨2, by norm_num⟩⟩
  have hprod := wignerD_mul_one hsc₁ hsc₂ hm₁₁ hm₁₂
    (isWeight_one_of_int hm₂₁) (isWeight_one_of_int hm₂₂) 1
  rw [Int.floor_intCast, Int.floor_intCast, wignerD_one hsc₁ hm₁₁ hm₁₂,
    wignerD_one hsc₂ (isWeight_one_of_int hm₂₁) (isWeight_one_of_int hm₂₂)] at hprod
  have hlhs : (if m₁₁ = m₁₂ then (1 : ℂ) else 0) * (if (m₂₁ : ℚ) = (m₂₂ : ℚ) then 1 else 0) =
      ((if m₂₁ = m₂₂ then (1 : ℝ) else 0 : ℝ) : ℂ) := by
    by_cases heq : m₂₁ = m₂₂
    · subst heq; rw [ite_true_eq (by linarith : m₁₁ = m₁₂), ite_true_eq rfl, ite_true_eq rfl]; simp
    · rw [ite_false_eq (by exact_mod_cast heq : (m₂₁ : ℚ) ≠ m₂₂), ite_false_eq heq]; simp
  have hrhs : ∑ j₀ ∈ ({-1, 0, 1} : Finset ℤ),
        (cgVjV1 ((d : ℚ) / 2) m₁₁ j₀ m₂₁ : ℂ) * (cgVjV1 ((d : ℚ) / 2) m₁₂ j₀ m₂₂ : ℂ) *
          wignerD ((d : ℚ) / 2 + j₀) ((d : ℚ) / 2 + 1) (m₁₁ + m₂₁) (m₁₂ + m₂₂) 1 =
      (((∑ j₀ ∈ ({-1, 0, 1} : Finset ℤ),
        cgVjV1 ((d : ℚ) / 2) m₁₁ j₀ m₂₁ * cgVjV1 ((d : ℚ) / 2) m₁₂ j₀ m₂₂) : ℝ) : ℂ) := by
    push_cast; refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
    by_cases hok : |(d : ℚ) / 2 - 1| ≤ (d : ℚ) / 2 + (j₀ : ℚ) ∧
        IsWeight ((d : ℚ) / 2 + (j₀ : ℚ)) (m₁₁ + (m₂₁ : ℚ)) ∧
        IsWeight ((d : ℚ) / 2 + (j₀ : ℚ)) (m₁₂ + (m₂₂ : ℚ))
    · rw [wignerD_one (isSpinCharge_add_int hsc₁ hsc₂ j₀ (le_trans (abs_nonneg _) hok.1))
          hok.2.1 hok.2.2, ite_true_eq hM, mul_one]
    · rw [cgVjV1_mul_eq_zero_of_invalid hok, zero_mul]
  rw [hlhs, hrhs] at hprod; exact Complex.ofReal_injective hprod.symm

/-- Row orthogonality of the $V^j \otimes V^1$ Clebsch–Gordan table:
summing over $m_2 \in \{-1, 0, 1\}$ with $m_1 = M - m_2$ for admissible total weight $M$. -/
theorem cgVjV1_orthog_row {j M : ℚ} {j₀₁ j₀₂ : ℤ} (hj : ∃ d : ℕ, j = (d : ℚ) / 2)
    (hj₀₁ : j₀₁ = -1 ∨ j₀₁ = 0 ∨ j₀₁ = 1) (hj₀₂ : j₀₂ = -1 ∨ j₀₂ = 0 ∨ j₀₂ = 1)
    (habs₁ : |j - 1| ≤ j + (j₀₁ : ℚ)) (habs₂ : |j - 1| ≤ j + (j₀₂ : ℚ))
    (hM₁ : IsWeight (j + (j₀₁ : ℚ)) M) (hM₂ : IsWeight (j + (j₀₂ : ℚ)) M) :
    ∑ m₂ ∈ ({-1, 0, 1} : Finset ℤ),
      cgVjV1 j (M - m₂) j₀₁ m₂ * cgVjV1 j (M - m₂) j₀₂ m₂ =
      if j₀₁ = j₀₂ then 1 else 0 := by
  classical
  obtain ⟨d, rfl⟩ := hj
  obtain ⟨K, hKd, hM_eq⟩ : ∃ K : ℕ, K ≤ d + 2 ∧ M = (d : ℚ) / 2 + 1 - K := by
    obtain ⟨hlo, _, p, hp⟩ := (isWeight_iff _ _).mp hM₁
    rcases hj₀₁ with rfl | rfl | rfl <;> push_cast at hp hlo
    · exact ⟨p + 2, by exact_mod_cast (by linarith : (p : ℚ) + 2 ≤ d + 2),
        by push_cast; linarith⟩
    · exact ⟨p + 1, by exact_mod_cast (by linarith : (p : ℚ) + 1 ≤ d + 2),
        by push_cast; linarith⟩
    · exact ⟨p, by exact_mod_cast (by linarith : (p : ℚ) ≤ d + 2), by linarith⟩
  let S : Finset ℤ := {-1, 0, 1}
  let R : Finset ℤ := S.filter fun m₂ ↦ IsWeight ((d : ℚ) / 2) (M - m₂)
  let C : Finset ℤ := S.filter fun j₀ ↦
    |(d : ℚ) / 2 - 1| ≤ (d : ℚ) / 2 + j₀ ∧ IsWeight ((d : ℚ) / 2 + j₀) M
  have hcard_filter : ∀ (P : ℤ → Prop) [DecidablePred P], (S.filter P).card =
      (if P (-1) then 1 else 0) + (if P 0 then 1 else 0) + (if P 1 then 1 else 0) := fun P _ ↦ by
    rw [show S = insert (-1) (insert 0 {1}) from rfl, Finset.filter_insert,
      Finset.filter_insert, Finset.filter_singleton]; split_ifs <;> decide
  have hw_iff : ∀ (n : ℕ) (x : ℚ), IsWeight ((n : ℚ) / 2) x ↔
      ∃ q : ℕ, q ≤ n ∧ x = (n : ℚ) / 2 - q :=
    fun n x ↦ ⟨weight_half_params, fun ⟨q, hq, hx⟩ ↦ hx ▸ isWeight_half hq⟩
  have hR_m1 : IsWeight ((d : ℚ) / 2) (M - (-1 : ℤ)) ↔ 2 ≤ K := by
    rw [hw_iff, hM_eq]; refine ⟨fun ⟨q, _, h⟩ ↦ ?_, fun h2 ↦
      ⟨K - 2, by omega, by rw [Nat.cast_sub h2]; push_cast; ring⟩⟩
    have : K = q + 2 := by exact_mod_cast (by push_cast at h ⊢; linarith : (K : ℚ) = q + 2)
    omega
  have hR_0 : IsWeight ((d : ℚ) / 2) (M - (0 : ℤ)) ↔ 1 ≤ K ∧ K ≤ d + 1 := by
    rw [hw_iff, hM_eq]; refine ⟨fun ⟨q, hq, h⟩ ↦ ?_, fun ⟨h1, _⟩ ↦
      ⟨K - 1, by omega, by rw [Nat.cast_sub h1]; push_cast; ring⟩⟩
    have : K = q + 1 := by exact_mod_cast (by push_cast at h ⊢; linarith : (K : ℚ) = q + 1)
    omega
  have hR_1 : IsWeight ((d : ℚ) / 2) (M - (1 : ℤ)) ↔ K ≤ d := by
    rw [hw_iff, hM_eq]; refine ⟨fun ⟨q, hq, h⟩ ↦ ?_, fun h2 ↦ ⟨K, h2, by push_cast; ring⟩⟩
    have : K = q := by exact_mod_cast (by push_cast at h ⊢; linarith : (K : ℚ) = q)
    omega
  have hC_m1 : (|(d : ℚ) / 2 - 1| ≤ (d : ℚ) / 2 + (-1 : ℤ) ∧
      IsWeight ((d : ℚ) / 2 + (-1 : ℤ)) M) ↔ 2 ≤ d ∧ 2 ≤ K ∧ K ≤ d := by
    constructor
    · rintro ⟨ha, hw⟩
      have hd2 : 2 ≤ d := by rw [abs_le] at ha; exact_mod_cast show (2 : ℚ) ≤ d by linarith
      rw [show (d : ℚ) / 2 + (-1 : ℤ) = ((d - 2 : ℕ) : ℚ) / 2 by
        rw [Nat.cast_sub hd2]; push_cast; ring, hw_iff, hM_eq] at hw
      obtain ⟨q, hq, h⟩ := hw; rw [Nat.cast_sub hd2] at h; push_cast at h
      have : K = q + 2 := by exact_mod_cast (by linarith : (K : ℚ) = q + 2)
      omega
    · rintro ⟨hd2, hK1, _⟩
      refine ⟨by rw [abs_le]; constructor <;> linarith [show (2 : ℚ) ≤ d by exact_mod_cast hd2], ?_⟩
      rw [show (d : ℚ) / 2 + (-1 : ℤ) = ((d - 2 : ℕ) : ℚ) / 2 by
        rw [Nat.cast_sub hd2]; push_cast; ring, hw_iff, hM_eq]
      exact ⟨K - 2, by omega, by rw [Nat.cast_sub hd2, Nat.cast_sub hK1]; push_cast; ring⟩
  have hC_0 : (|(d : ℚ) / 2 - 1| ≤ (d : ℚ) / 2 + (0 : ℤ) ∧
      IsWeight ((d : ℚ) / 2 + (0 : ℤ)) M) ↔ 1 ≤ d ∧ 1 ≤ K ∧ K ≤ d + 1 := by
    refine ⟨fun ⟨ha, hw⟩ ↦ ?_, fun ⟨hd1, hK1, _⟩ ↦
      ⟨by rw [abs_le]; constructor <;> linarith [show (1 : ℚ) ≤ d by exact_mod_cast hd1], by
        rw [Int.cast_zero, add_zero, hw_iff, hM_eq]
        exact ⟨K - 1, by omega, by rw [Nat.cast_sub hK1]; push_cast; ring⟩⟩⟩
    have hd1 : 1 ≤ d := by rw [abs_le] at ha; exact_mod_cast show (1 : ℚ) ≤ d by linarith
    rw [Int.cast_zero, add_zero, hw_iff, hM_eq] at hw; obtain ⟨q, hq, h⟩ := hw
    have : K = q + 1 := by exact_mod_cast show (K : ℚ) = q + 1 by linarith
    omega
  have hC_1 : |(d : ℚ) / 2 - 1| ≤ (d : ℚ) / 2 + (1 : ℤ) ∧
      IsWeight ((d : ℚ) / 2 + (1 : ℤ)) M := by
    refine ⟨by rw [abs_le]; constructor <;> linarith [show (0 : ℚ) ≤ d by positivity], ?_⟩
    rw [show (d : ℚ) / 2 + (1 : ℤ) = ((d + 2 : ℕ) : ℚ) / 2 by push_cast; ring, hw_iff, hM_eq]
    exact ⟨K, hKd, by push_cast; ring⟩
  have hcard : Fintype.card R = Fintype.card C := by
    rw [Fintype.card_coe, Fintype.card_coe,
      show R.card = _ from hcard_filter _, show C.card = _ from hcard_filter _, ite_true_eq hC_1]
    simp only [hR_m1, hR_0, hR_1, hC_m1, hC_0]
    clear hM₁ hM₂ habs₁ habs₂ hM_eq hw_iff hR_m1 hR_0 hR_1 hC_m1 hC_0 hC_1 hcard_filter R C S
    split_ifs <;> omega
  let A : Matrix R C ℝ := Matrix.of fun m₂ j₀ ↦ cgVjV1 ((d : ℚ) / 2) (M - m₂.1) j₀.1 m₂.1
  have hAAt : A * Aᵀ = 1 := by
    ext ⟨m₂₁, hm₂₁⟩ ⟨m₂₂, hm₂₂⟩
    rw [Matrix.mul_apply, Matrix.one_apply,
      show ∑ j₀ : C, A ⟨m₂₁, hm₂₁⟩ j₀ * Aᵀ j₀ ⟨m₂₂, hm₂₂⟩ =
        ∑ j₀ ∈ C, cgVjV1 ((d : ℚ) / 2) (M - m₂₁) j₀ m₂₁ * cgVjV1 ((d : ℚ) / 2) (M - m₂₂) j₀ m₂₂ from
        Finset.sum_coe_sort C fun j₀ ↦
          cgVjV1 ((d : ℚ) / 2) (M - m₂₁) j₀ m₂₁ * cgVjV1 ((d : ℚ) / 2) (M - m₂₂) j₀ m₂₂]
    have hsub_C : ∑ j₀ ∈ C, cgVjV1 ((d : ℚ) / 2) (M - m₂₁) j₀ m₂₁ *
          cgVjV1 ((d : ℚ) / 2) (M - m₂₂) j₀ m₂₂ =
        ∑ j₀ ∈ S, cgVjV1 ((d : ℚ) / 2) (M - m₂₁) j₀ m₂₁ *
          cgVjV1 ((d : ℚ) / 2) (M - m₂₂) j₀ m₂₂ := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j₀ hj₀S hnot ↦ ?_
      have hbad : ¬(|(d : ℚ) / 2 - 1| ≤ (d : ℚ) / 2 + (j₀ : ℚ) ∧
          IsWeight ((d : ℚ) / 2 + (j₀ : ℚ)) (M - m₂₁ + m₂₁)) := by
        rw [sub_add_cancel]; exact fun h ↦ hnot (Finset.mem_filter.mpr ⟨hj₀S, h⟩)
      by_cases ha : |(d : ℚ) / 2 - 1| ≤ (d : ℚ) / 2 + (j₀ : ℚ)
      · rw [cgVjV1_zero_of_not_isWeight (fun hw ↦ hbad ⟨ha, hw⟩), zero_mul]
      · rw [cgVjV1_zero_of_lt_abs ha, zero_mul]
    rw [hsub_C, cgVjV1_orthog_col ⟨d, rfl⟩ (Finset.mem_filter.mp hm₂₁).2
      (Finset.mem_filter.mp hm₂₂).2 (by simpa [S] using (Finset.mem_filter.mp hm₂₁).1)
      (by simpa [S] using (Finset.mem_filter.mp hm₂₂).1) (by ring)]
    simp only [Subtype.mk.injEq]
  have hAtA : Aᵀ * A = 1 :=
    (Matrix.mul_eq_one_comm_of_card_eq (A := A) (B := Aᵀ) (eq := hcard)).mp hAAt
  have hj₁C : j₀₁ ∈ C := Finset.mem_filter.mpr ⟨by simpa [S] using hj₀₁, habs₁, hM₁⟩
  have hj₂C : j₀₂ ∈ C := Finset.mem_filter.mpr ⟨by simpa [S] using hj₀₂, habs₂, hM₂⟩
  have hentry := congrFun (congrFun hAtA ⟨j₀₁, hj₁C⟩) ⟨j₀₂, hj₂C⟩
  rw [Matrix.mul_apply, Matrix.one_apply,
    show ∑ m₂ : R, Aᵀ ⟨j₀₁, hj₁C⟩ m₂ * A m₂ ⟨j₀₂, hj₂C⟩ =
      ∑ m₂ ∈ R, cgVjV1 ((d : ℚ) / 2) (M - m₂) j₀₁ m₂ * cgVjV1 ((d : ℚ) / 2) (M - m₂) j₀₂ m₂ from
      Finset.sum_coe_sort R fun m₂ ↦
        cgVjV1 ((d : ℚ) / 2) (M - m₂) j₀₁ m₂ * cgVjV1 ((d : ℚ) / 2) (M - m₂) j₀₂ m₂] at hentry
  simp only [Subtype.mk.injEq] at hentry
  rw [← hentry]; symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun m₂ hm₂S hnot ↦ ?_
  suffices h : cgVjV1 ((d : ℚ) / 2) (M - m₂) j₀₁ m₂ = 0 by rw [h, zero_mul]
  rw [cgVjV1_def, ite_false_eq fun hc ↦ hnot (Finset.mem_filter.mpr
    ⟨hm₂S, (mem_weightFinset_iff ⟨d, rfl⟩).mp hc.2.2.1⟩)]

end ClebschGordan
end Papers.arxiv_1909_01510

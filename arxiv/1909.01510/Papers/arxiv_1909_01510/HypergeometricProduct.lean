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

public import PaperLib.Analysis.SpecialFunctions.CauchyBeta
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.PartialSum
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# U(2) Change-of-Basis Matrices M and N

Formalization of the $U(2)$ change-of-basis matrices $M^j_{m_3, m_4}$ and $N^j_{m_5, m_2}$
(Proposition 6.1 and Subsection 6.2) from Zhuohui Zhang,
*Intertwining Operator for $Sp(4,\mathbb{R})$ and Orthogonal Polynomials*
(`arXiv:1909.01510v1`, `Sp4.tex`).

## Main declarations

* `weightNorm`, `intWeightNorm`: half-integer and integer-spin weight normalization factors
  $c^j_m = \sqrt{(j+m)!(j-m)!}$.
* `changeOfBasisEntryM`, `changeOfBasisEntryN`, `intChangeM`, `intChangeN`: half-integer and
  integer-spin $U(2)$ change-of-basis matrices, Jacobi $P_n^{(\alpha,\beta)}(0)$ representations,
  `LaurentSeries ℂ` constant-term generating formulas, and orthogonality $M N = I$, $N M = I$.

## Source correspondence

* `Sp4.tex` (`arXiv:1909.01510v1`):
  - Lines 1067–1071, 1205–1231:
    `changeOfBasisEntryM`, `changeOfBasisEntryN`, `intChangeM`, `intChangeN`,
    `changeOfBasisEntryM_eq_jacobiPoly_eval_zero`, `changeOfBasisEntryN_eq_jacobiPoly_eval_zero`,
    `changeOfBasisEntryM_eq_laurentSeries_coeff_zero`,
    `changeOfBasisEntryN_eq_laurentSeries_coeff_zero`, `changeOfBasisEntryM_mul_N`,
    `changeOfBasisEntryN_mul_M`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Finset MeasureTheory Polynomial
open scoped Nat

namespace Papers.arxiv_1909_01510

local instance instCharZeroLaurentSeries {K : Type*} [Ring K] [CharZero K] :
    CharZero (LaurentSeries K) where
  cast_injective m n h := by
    have hc := congrArg (fun s : LaurentSeries K ↦ s.coeff 0) h
    simp only [← HahnSeries.single_zero_natCast, HahnSeries.coeff_single_same] at hc
    exact Nat.cast_injective hc

/-! ### 1. Change-of-Basis Matrices M and N -/

section ChangeOfBasis

/-- Weight normalization factor `c^j_m = √((j + m)! * (j - m)!)` indexed by `d = 2j` and
`p = j - m ∈ {0, ..., d}`. -/
def weightNorm (d : ℕ) (p : Fin (d + 1)) : ℂ :=
  ((Real.sqrt (((d - p.val)! * p.val ! : ℕ) : ℝ) : ℝ) : ℂ)

/-- Definitional expansion of `weightNorm`. -/
theorem weightNorm_def (d : ℕ) (p : Fin (d + 1)) :
    weightNorm d p = ((Real.sqrt (((d - p.val)! * p.val ! : ℕ) : ℝ) : ℝ) : ℂ) := rfl

@[simp, grind =]
theorem weightNorm_zero (p : Fin 1) : weightNorm 0 p = 1 := by
  fin_cases p; simp [weightNorm_def]

private lemma weightNorm_ne_zero (d : ℕ) (p : Fin (d + 1)) : weightNorm d p ≠ 0 := by
  rw [weightNorm_def, ofReal_ne_zero]
  have hpos : (0 : ℝ) < (((d - p.val)! * p.val ! : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  exact (Real.sqrt_pos.mpr hpos).ne'

/-- Integer-weight normalization `c^j_m = √((j + m)! * (j - m)!)` (totalized to `0` outside
`[-j, j]`). -/
def intWeightNorm (j : ℕ) (m : ℤ) : ℂ :=
  if _ : -(j : ℤ) ≤ m ∧ m ≤ j then
    weightNorm (2 * j) ⟨(j - m).toNat, by omega⟩
  else 0

/-- Definitional expansion of `intWeightNorm`. -/
theorem intWeightNorm_def (j : ℕ) (m : ℤ) :
    intWeightNorm j m =
      if _ : -(j : ℤ) ≤ m ∧ m ≤ j then
        weightNorm (2 * j) ⟨(j - m).toNat, by omega⟩
      else 0 := rfl

@[simp, grind =]
theorem intWeightNorm_zero : intWeightNorm 0 0 = 1 := by
  simp [intWeightNorm_def]

private lemma intWeightNorm_ne_zero {j : ℕ} {m : ℤ} (hm1 : -(j : ℤ) ≤ m) (hm2 : m ≤ j) :
    intWeightNorm j m ≠ 0 := by
  rw [intWeightNorm_def]
  simp only [hm1, hm2, and_self, ↓reduceDIte]
  exact weightNorm_ne_zero _ _

/-- Change-of-basis matrix entry `M^j_{m₃, m₄}` from Proposition 6.1, indexed by `d = 2j` and
`p₃ = j - m₃`, `p₄ = j - m₄`. -/
def changeOfBasisEntryM (d : ℕ) (p₃ p₄ : Fin (d + 1)) : ℂ :=
  weightNorm d p₃ * weightNorm d p₄ * (-1 : ℂ) ^ d * (2 : ℂ) ^ (-(d : ℂ) / 2) *
    if p₃ < p₄ then
      I ^ ((p₄ : ℤ) - (p₃ : ℤ)) /
          ((p₃.val ! * (p₄.val - p₃.val)! * (d - p₄.val)! : ℕ) : ℂ) *
        Hypergeometric.terminatingGeneralized p₃.val
          ![-(p₃.val : ℂ), -((d - p₄.val : ℕ) : ℂ)]
          ![1 + ((p₄.val - p₃.val : ℕ) : ℂ)] (-1)
    else
      I ^ ((p₃ : ℤ) - (p₄ : ℤ)) /
          (((d - p₃.val)! * (p₃.val - p₄.val)! * p₄.val ! : ℕ) : ℂ) *
        Hypergeometric.terminatingGeneralized (d - p₃.val)
          ![-((d - p₃.val : ℕ) : ℂ), -(p₄.val : ℂ)]
          ![1 + ((p₃.val - p₄.val : ℕ) : ℂ)] (-1)

/-- Definitional expansion of `changeOfBasisEntryM`. -/
theorem changeOfBasisEntryM_def (d : ℕ) (p₃ p₄ : Fin (d + 1)) :
    changeOfBasisEntryM d p₃ p₄ =
      weightNorm d p₃ * weightNorm d p₄ * (-1 : ℂ) ^ d * (2 : ℂ) ^ (-(d : ℂ) / 2) *
        if p₃ < p₄ then
          I ^ ((p₄ : ℤ) - (p₃ : ℤ)) /
              ((p₃.val ! * (p₄.val - p₃.val)! * (d - p₄.val)! : ℕ) : ℂ) *
            Hypergeometric.terminatingGeneralized p₃.val
              ![-(p₃.val : ℂ), -((d - p₄.val : ℕ) : ℂ)]
              ![1 + ((p₄.val - p₃.val : ℕ) : ℂ)] (-1)
        else
          I ^ ((p₃ : ℤ) - (p₄ : ℤ)) /
              (((d - p₃.val)! * (p₃.val - p₄.val)! * p₄.val ! : ℕ) : ℂ) *
            Hypergeometric.terminatingGeneralized (d - p₃.val)
              ![-((d - p₃.val : ℕ) : ℂ), -(p₄.val : ℂ)]
              ![1 + ((p₃.val - p₄.val : ℕ) : ℂ)] (-1) := rfl

@[simp, grind =]
theorem changeOfBasisEntryM_zero (p₃ p₄ : Fin 1) :
    changeOfBasisEntryM 0 p₃ p₄ = 1 := by
  fin_cases p₃; fin_cases p₄; simp [changeOfBasisEntryM_def]

/-- Inverse change-of-basis matrix entry `N^j_{m₅, m₂}` indexed by `d = 2j` and
`p₅ = j - m₅`, `p₂ = j - m₂`. -/
def changeOfBasisEntryN (d : ℕ) (p₅ p₂ : Fin (d + 1)) : ℂ :=
  weightNorm d p₅ * weightNorm d p₂ * (-1 : ℂ) ^ d * (2 : ℂ) ^ (-(d : ℂ) / 2) *
    if p₅ < p₂ then
      I ^ ((p₅ : ℤ) - (p₂ : ℤ)) /
          ((p₅.val ! * (p₂.val - p₅.val)! * (d - p₂.val)! : ℕ) : ℂ) *
        Hypergeometric.terminatingGeneralized p₅.val
          ![-(p₅.val : ℂ), -((d - p₂.val : ℕ) : ℂ)]
          ![1 + ((p₂.val - p₅.val : ℕ) : ℂ)] (-1)
    else
      I ^ ((p₂ : ℤ) - (p₅ : ℤ)) /
          (((d - p₅.val)! * (p₅.val - p₂.val)! * p₂.val ! : ℕ) : ℂ) *
        Hypergeometric.terminatingGeneralized (d - p₅.val)
          ![-((d - p₅.val : ℕ) : ℂ), -(p₂.val : ℂ)]
          ![1 + ((p₅.val - p₂.val : ℕ) : ℂ)] (-1)

/-- Definitional expansion of `changeOfBasisEntryN`. -/
theorem changeOfBasisEntryN_def (d : ℕ) (p₅ p₂ : Fin (d + 1)) :
    changeOfBasisEntryN d p₅ p₂ =
      weightNorm d p₅ * weightNorm d p₂ * (-1 : ℂ) ^ d * (2 : ℂ) ^ (-(d : ℂ) / 2) *
        if p₅ < p₂ then
          I ^ ((p₅ : ℤ) - (p₂ : ℤ)) /
              ((p₅.val ! * (p₂.val - p₅.val)! * (d - p₂.val)! : ℕ) : ℂ) *
            Hypergeometric.terminatingGeneralized p₅.val
              ![-(p₅.val : ℂ), -((d - p₂.val : ℕ) : ℂ)]
              ![1 + ((p₂.val - p₅.val : ℕ) : ℂ)] (-1)
        else
          I ^ ((p₂ : ℤ) - (p₅ : ℤ)) /
              (((d - p₅.val)! * (p₅.val - p₂.val)! * p₂.val ! : ℕ) : ℂ) *
            Hypergeometric.terminatingGeneralized (d - p₅.val)
              ![-((d - p₅.val : ℕ) : ℂ), -(p₂.val : ℂ)]
              ![1 + ((p₅.val - p₂.val : ℕ) : ℂ)] (-1) := rfl

@[simp, grind =]
theorem changeOfBasisEntryN_zero (p₅ p₂ : Fin 1) :
    changeOfBasisEntryN 0 p₅ p₂ = 1 := by
  fin_cases p₅; fin_cases p₂; simp [changeOfBasisEntryN_def]

private lemma neg_one_zpow_neg_eq (k : ℤ) : (-1 : ℂ) ^ (-k) = (-1 : ℂ) ^ k := by
  rw [zpow_neg, inv_eq_iff_eq_inv]
  rcases Int.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · rw [← two_mul, zpow_mul]; norm_num
  · rw [zpow_add₀ (by norm_num), zpow_one, zpow_mul]; norm_num

private lemma i_zpow_neg_eq (k : ℤ) : I ^ (-k) = (-1 : ℂ) ^ k * I ^ k := by
  have hi2 : (I : ℂ) ^ (-2 : ℤ) = -1 := by norm_num
  rw [show -k = k + (-2) * k by ring, zpow_add₀ I_ne_zero, zpow_mul, hi2, mul_comm]

private lemma changeOfBasisEntryN_eq_neg_one_mul_M (d : ℕ) (p q : Fin (d + 1)) :
    changeOfBasisEntryN d p q = (-1 : ℂ) ^ ((p : ℤ) - (q : ℤ)) * changeOfBasisEntryM d p q := by
  rw [changeOfBasisEntryN_def, changeOfBasisEntryM_def]
  split_ifs with h
  · have hi := i_zpow_neg_eq ((q : ℤ) - (p : ℤ))
    rw [neg_sub, show (-1 : ℂ) ^ ((q : ℤ) - (p : ℤ)) = (-1 : ℂ) ^ ((p : ℤ) - (q : ℤ)) by
      simpa [neg_sub] using neg_one_zpow_neg_eq ((p : ℤ) - (q : ℤ))] at hi
    rw [hi]; ring
  · have hi := i_zpow_neg_eq ((p : ℤ) - (q : ℤ))
    rw [neg_sub] at hi
    rw [hi]; ring

private lemma weightNorm_sq (d : ℕ) (p : Fin (d + 1)) :
    weightNorm d p ^ 2 = (((d - p.val)! * p.val ! : ℕ) : ℂ) := by
  rw [weightNorm_def, ← ofReal_pow, Real.sq_sqrt (by positivity), ofReal_natCast]

private lemma coeff_C_add_C_mul_X_pow (a b : ℂ) (p k : ℕ) :
    ((C a + C b * Polynomial.X) ^ p).coeff k =
      (p.choose k : ℂ) * a ^ (p - k) * b ^ k := by
  rw [add_comm, add_pow, finsetSum_coeff]
  have hterm : ∀ r : ℕ, ((C b * Polynomial.X) ^ r * C a ^ (p - r) * (p.choose r : ℂ[X])).coeff k =
      if r = k then (p.choose k : ℂ) * a ^ (p - k) * b ^ k else 0 := fun r ↦ by
    rw [mul_pow, ← map_pow, ← map_pow, ← C_eq_natCast]
    have hx : C (b ^ r) * Polynomial.X ^ r * C (a ^ (p - r)) * C (p.choose r : ℂ) =
        C ((p.choose r : ℂ) * a ^ (p - r) * b ^ r) * Polynomial.X ^ r := by
      simp only [map_mul]; ring
    rw [hx, coeff_C_mul_X_pow]
    by_cases hr : r = k
    · subst hr; simp
    · simp [hr, Ne.symm hr]
  simp_rw [hterm, Finset.sum_ite_eq', mem_range]
  split_ifs with hk
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul, zero_mul]

private lemma coeff_one_add_pow (p k : ℕ) :
    ((1 + Polynomial.X : ℂ[X]) ^ p).coeff k = (p.choose k : ℂ) := by
  simpa using coeff_C_add_C_mul_X_pow 1 1 p k

private lemma coeff_one_sub_pow (p k : ℕ) :
    ((1 - Polynomial.X : ℂ[X]) ^ p).coeff k = (p.choose k : ℂ) * (-1 : ℂ) ^ k := by
  simpa [sub_eq_add_neg, neg_mul] using coeff_C_add_C_mul_X_pow 1 (-1) p k

private lemma jacobiPoly_eval_zero_eq_polyCoeff (d p q : ℕ) (hp : p ≤ d) :
    (Polynomial.jacobiPoly ℂ ((p : ℂ) - q) ((d : ℂ) - p - q) q).eval 0 =
      (2 : ℂ) ^ (-(q : ℂ)) *
        (((1 + Polynomial.X : ℂ[X]) ^ p * (1 - Polynomial.X : ℂ[X]) ^ (d - p)).coeff q) := by
  have h1 : (2 : ℂ) ^ (-(q : ℂ)) = (2⁻¹ : ℂ) ^ q := by
    rw [show -(q : ℂ) = -((q : ℕ) : ℂ) by rfl, cpow_neg, cpow_natCast, inv_pow]
  rw [h1, Polynomial.jacobiPoly_def, Polynomial.eval_finsetSum, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkq : k ≤ q := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hcp : Ring.choose ((p : ℂ) - q + q) k = (p.choose k : ℂ) := by
    rw [sub_add_cancel, Ring.choose_natCast]
  have hcd : Ring.choose ((d : ℂ) - p - q + q) (q - k) = ((d - p).choose (q - k) : ℂ) := by
    rw [sub_add_cancel, ← Nat.cast_sub hp, Ring.choose_natCast]
  simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_add, eval_X, eval_one, hcp, hcd,
    zero_sub, zero_add, mul_one, coeff_one_add_pow, coeff_one_sub_pow]
  rw [mul_pow]
  have h2k : (2⁻¹ : ℂ) ^ (q - k) * (2⁻¹ : ℂ) ^ k = (2⁻¹ : ℂ) ^ q := by
    rw [← pow_add, Nat.sub_add_cancel hkq]
  linear_combination (p.choose k : ℂ) * ((d - p).choose (q - k) : ℂ) * (-1 : ℂ) ^ (q - k) * h2k

private lemma ascPoch_neg_natCast_eq (n l : ℕ) :
    (ascPochhammer ℂ l).eval (-(n : ℂ)) = (-1 : ℂ) ^ l * (n.choose l : ℂ) * (l ! : ℂ) := by
  rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose]
  push_cast; ring

private lemma ascPoch_one_add_natCast (m l : ℕ) :
    (ascPochhammer ℂ l).eval (1 + (m : ℂ)) = ((m + l)! : ℂ) / (m ! : ℂ) := by
  have hm : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  rw [eq_div_iff hm]
  induction l with
  | zero => simp
  | succ l ih =>
    rw [ascPochhammer_succ_eval, mul_assoc, mul_comm (1 + (m : ℂ) + l), ← mul_assoc, ih,
      show m + (l + 1) = (m + l) + 1 by omega, Nat.factorial_succ]
    push_cast; ring

private lemma polyCoeff_one_add_mul_one_sub_eq (d p q : ℕ) (hp : p ≤ d) (hq : q ≤ d) :
    ((1 + Polynomial.X : ℂ[X]) ^ p * (1 - Polynomial.X : ℂ[X]) ^ (d - p)).coeff q =
      if p < q then
        ((d - p)! * p ! : ℕ) / ((p ! * (q - p)! * (d - q)! : ℕ) : ℂ) * (-1 : ℂ) ^ (q - p) *
          Hypergeometric.terminatingGeneralized p
            ![-(p : ℂ), -((d - q : ℕ) : ℂ)] ![1 + ((q - p : ℕ) : ℂ)] (-1)
      else
        ((d - p)! * p ! : ℕ) / (((d - p)! * (p - q)! * q ! : ℕ) : ℂ) *
          Hypergeometric.terminatingGeneralized (d - p)
            ![-((d - p : ℕ) : ℂ), -(q : ℂ)] ![1 + ((p - q : ℕ) : ℂ)] (-1) := by
  have hjac := jacobiPoly_eval_zero_eq_polyCoeff d p q hp
  split_ifs with hpq
  · have hsum : ((1 + Polynomial.X : ℂ[X]) ^ p * (1 - Polynomial.X : ℂ[X]) ^ (d - p)).coeff q =
        ∑ l ∈ range (p + 1), (p.choose (p - l) : ℂ) * ((d - p).choose (q - p + l) : ℂ) *
          (-1 : ℂ) ^ (q - p + l) := by
      have h0 : ((1 + Polynomial.X : ℂ[X]) ^ p * (1 - Polynomial.X : ℂ[X]) ^ (d - p)).coeff q =
          ∑ k ∈ range (p + 1), (p.choose k : ℂ) * ((d - p).choose (q - k) : ℂ) *
            (-1 : ℂ) ^ (q - k) := by
        rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          ← Finset.sum_subset (range_mono (by omega : p + 1 ≤ q + 1))]
        · refine sum_congr rfl fun k _ ↦ ?_
          rw [coeff_one_add_pow, coeff_one_sub_pow]; ring
        · intro k hk hkn
          have hkp : p < k := by simp only [mem_range] at hk hkn; omega
          rw [coeff_one_add_pow, Nat.choose_eq_zero_of_lt hkp, Nat.cast_zero, zero_mul]
      rw [h0, ← sum_range_reflect _ (p + 1)]
      refine sum_congr rfl fun l hl ↦ ?_
      have hlp : l ≤ p := Nat.lt_succ_iff.mp (mem_range.mp hl)
      rw [show p + 1 - 1 - l = p - l by omega, show q - (p - l) = q - p + l by omega]
    rw [hsum, Hypergeometric.terminatingGeneralized_def, mul_sum]
    refine sum_congr rfl fun l hl ↦ ?_
    have hlp : l ≤ p := Nat.lt_succ_iff.mp (mem_range.mp hl)
    rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_two, Fin.prod_univ_one]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    by_cases hqpl : q - p + l ≤ d - p
    · have hdq : l ≤ d - q := by omega
      rw [ascPoch_neg_natCast_eq, ascPoch_neg_natCast_eq, ascPoch_one_add_natCast,
        Nat.choose_symm hlp, Nat.cast_choose (K := ℂ) hlp, Nat.cast_choose (K := ℂ) hqpl,
        Nat.cast_choose (K := ℂ) hdq, show d - p - (q - p + l) = d - q - l by omega]
      have hpf : (p ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.factorial_ne_zero
      have hlf : (l ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr l.factorial_ne_zero
      have hplf : ((p - l)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (p - l).factorial_ne_zero
      have hqpf : ((q - p)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (q - p).factorial_ne_zero
      have hdqf : ((d - q)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (d - q).factorial_ne_zero
      have hqplf : ((q - p + l)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (q - p + l).factorial_ne_zero
      have hdqlf : ((d - q - l)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (d - q - l).factorial_ne_zero
      push_cast; field_simp [hpf, hlf, hplf, hqpf, hdqf, hqplf, hdqlf]
      have hs3 : (-1 : ℂ) ^ l * (-1 : ℂ) ^ l * (-1 : ℂ) ^ l = (-1 : ℂ) ^ l := by
        rw [← pow_add, ← pow_add, show l + l + l = l + 2 * l by omega, pow_add, pow_mul]; norm_num
      rw [pow_add (M := ℂ) (-1) (q - p) l]
      linear_combination -((d - p)! : ℂ) * (-1 : ℂ) ^ (q - p) * hs3
    · rw [Nat.choose_eq_zero_of_lt (by omega : d - p < q - p + l),
        ascPochhammer_eval_neg_natCast_of_lt (by omega : d - q < l)]
      simp
  · have hqle : q ≤ p := le_of_not_gt hpq
    have hα : ∀ k < q, ((p : ℂ) - q) + 1 + k ≠ 0 := fun k hk ↦ by
      have : (((p - q : ℕ) + 1 + k : ℕ) : ℂ) = ((p : ℂ) - q) + 1 + k := by
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hqle]; push_cast; ring
      rw [← this, Nat.cast_ne_zero]; omega
    have hpfaff := Polynomial.jacobiPoly_eval_eq_terminatingGeneralized_pfaff
      ((p : ℂ) - q) ((d : ℂ) - p - q) (0 : ℂ) q (by norm_num) hα
    simp only [zero_add, zero_sub, neg_div] at hpfaff
    rw [show (q : ℂ) + ((p : ℂ) - q) = (p : ℂ) by ring, Ring.choose_natCast,
      show (1 / 2 : ℂ) ^ q = (2 : ℂ) ^ (-(q : ℂ)) by
        rw [show -(q : ℂ) = -((q : ℕ) : ℂ) by rfl, cpow_neg, cpow_natCast, one_div, inv_pow],
      show -(q : ℂ) - ((d : ℂ) - p - q) = -((d - p : ℕ) : ℂ) by rw [Nat.cast_sub hp]; ring,
      show ((p : ℂ) - q) + 1 = 1 + ((p - q : ℕ) : ℂ) by rw [Nat.cast_sub hqle]; ring,
      show -(1 / 1 : ℂ) = -1 by norm_num] at hpfaff
    have h2ne : (2 : ℂ) ^ (-(q : ℂ)) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl two_ne_zero)
    have hcoeff : ((1 + Polynomial.X : ℂ[X]) ^ p * (1 - Polynomial.X : ℂ[X]) ^ (d - p)).coeff q =
        (p.choose q : ℂ) * Hypergeometric.terminatingGeneralized q
          ![-(q : ℂ), -((d - p : ℕ) : ℂ)] ![1 + ((p - q : ℕ) : ℂ)] (-1) :=
      mul_left_cancel₀ h2ne (by rw [← hjac, hpfaff]; ring)
    have hterm_eq : Hypergeometric.terminatingGeneralized q
          ![-(q : ℂ), -((d - p : ℕ) : ℂ)] ![1 + ((p - q : ℕ) : ℂ)] (-1) =
        Hypergeometric.terminatingGeneralized (d - p)
          ![-((d - p : ℕ) : ℂ), -(q : ℂ)] ![1 + ((p - q : ℕ) : ℂ)] (-1) := by
      let σ : Equiv.Perm (Fin 2) :=
        { toFun := ![1, 0], invFun := ![1, 0],
          left_inv := fun i ↦ by fin_cases i <;> rfl,
          right_inv := fun i ↦ by fin_cases i <;> rfl }
      have hperm : (![-(q : ℂ), -((d - p : ℕ) : ℂ)] : Fin 2 → ℂ) =
          ![-((d - p : ℕ) : ℂ), -(q : ℂ)] ∘ σ := funext fun i ↦ by fin_cases i <;> rfl
      rcases le_or_gt q (d - p) with hle | hlt
      · rw [Hypergeometric.terminatingGeneralized_eq_sum_range_of_le (m := q) (M := d - p)
          (i₀ := 0) _ _ rfl hle, hperm, ← Hypergeometric.terminatingGeneralized_def]
        exact Hypergeometric.terminatingGeneralized_comp_perm_upper _ _ _ _ σ
      · rw [hperm, Hypergeometric.terminatingGeneralized_comp_perm_upper]
        exact (Hypergeometric.terminatingGeneralized_eq_sum_range_of_le (m := d - p) (M := q)
          (i₀ := 0) _ _ rfl hlt.le).symm
    rw [hcoeff, hterm_eq, Nat.cast_choose (K := ℂ) hqle]
    have hdpf : ((d - p)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (d - p).factorial_ne_zero
    have hpf : (p ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.factorial_ne_zero
    have hqpf : ((p - q)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (p - q).factorial_ne_zero
    have hqf : (q ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr q.factorial_ne_zero
    push_cast; field_simp [hdpf, hpf, hqpf, hqf]

private lemma changeOfBasisEntryM_eq_polyCoeff (d : ℕ) (p₃ p₄ : Fin (d + 1)) :
    changeOfBasisEntryM d p₃ p₄ =
      (-1 : ℂ) ^ d * (weightNorm d p₄ / weightNorm d p₃) *
        I ^ ((p₃ : ℤ) - (p₄ : ℤ)) * (2 : ℂ) ^ (-(d : ℂ) / 2) *
        ((1 + Polynomial.X : ℂ[X]) ^ p₃.val * (1 - Polynomial.X : ℂ[X]) ^ (d - p₃.val)).coeff
          p₄.val := by
  have hpc := polyCoeff_one_add_mul_one_sub_eq d p₃.val p₄.val (Nat.lt_succ_iff.mp p₃.isLt)
    (Nat.lt_succ_iff.mp p₄.isLt)
  have hp3 := weightNorm_ne_zero d p₃
  have hden : (((d - p₃.val)! * p₃.val ! : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)).ne'
  rw [changeOfBasisEntryM_def, hpc]
  simp only [Fin.lt_def]
  split_ifs with hlt
  · have hI : I ^ ((p₄ : ℤ) - (p₃ : ℤ)) =
        I ^ ((p₃ : ℤ) - (p₄ : ℤ)) * (-1 : ℂ) ^ (p₄.val - p₃.val) := by
      have hi2 : (I : ℂ) ^ (2 : ℤ) = -1 := by norm_num
      have hk : ((p₄ : ℤ) - (p₃ : ℤ)) =
          ((p₃ : ℤ) - (p₄ : ℤ)) + 2 * ((p₄.val - p₃.val : ℕ) : ℤ) := by omega
      rw [hk, zpow_add₀ I_ne_zero, zpow_mul, hi2, zpow_natCast]
    rw [hI]; field_simp [hp3, hden]; rw [weightNorm_sq]; ring
  · field_simp [hp3, hden]; rw [weightNorm_sq]; ring

private lemma changeOfBasisEntryN_eq_polyCoeff (d : ℕ) (p₅ p₂ : Fin (d + 1)) :
    changeOfBasisEntryN d p₅ p₂ =
      (-1 : ℂ) ^ d * (weightNorm d p₂ / weightNorm d p₅) *
        I ^ ((p₂ : ℤ) - (p₅ : ℤ)) * (2 : ℂ) ^ (-(d : ℂ) / 2) *
        ((1 + Polynomial.X : ℂ[X]) ^ p₅.val * (1 - Polynomial.X : ℂ[X]) ^ (d - p₅.val)).coeff
          p₂.val := by
  rw [changeOfBasisEntryN_eq_neg_one_mul_M, changeOfBasisEntryM_eq_polyCoeff]
  have hI := i_zpow_neg_eq ((p₅ : ℤ) - (p₂ : ℤ))
  rw [neg_sub] at hI
  rw [hI]; ring

/-- Jacobi polynomial evaluation at `0` for `changeOfBasisEntryM` (`Sp4.tex` line 1212). -/
theorem changeOfBasisEntryM_eq_jacobiPoly_eval_zero (d : ℕ) (p₃ p₄ : Fin (d + 1)) :
    changeOfBasisEntryM d p₃ p₄ =
      (weightNorm d p₄ / weightNorm d p₃) * (-1 : ℂ) ^ d * I ^ ((p₃ : ℤ) - (p₄ : ℤ)) *
        (2 : ℂ) ^ (-((d : ℂ) / 2 - (p₄.val : ℂ))) *
        (Polynomial.jacobiPoly ℂ ((p₃.val : ℂ) - p₄.val) ((d : ℂ) - p₃.val - p₄.val)
          p₄.val).eval 0 := by
  rw [changeOfBasisEntryM_eq_polyCoeff,
    jacobiPoly_eval_zero_eq_polyCoeff d p₃.val p₄.val (Nat.lt_succ_iff.mp p₃.isLt)]
  have h2 : (2 : ℂ) ^ (-((d : ℂ) / 2 - (p₄.val : ℂ))) * (2 : ℂ) ^ (-(p₄.val : ℂ)) =
      (2 : ℂ) ^ (-(d : ℂ) / 2) := by
    rw [← cpow_add _ _ two_ne_zero]; congr 1; ring
  linear_combination
    ((-1 : ℂ) ^ d * (weightNorm d p₄ / weightNorm d p₃) * I ^ ((p₃ : ℤ) - (p₄ : ℤ)) *
      ((1 + Polynomial.X : ℂ[X]) ^ p₃.val * (1 - Polynomial.X : ℂ[X]) ^ (d - p₃.val)).coeff
        p₄.val) * h2.symm

/-- Jacobi polynomial evaluation at `0` for `changeOfBasisEntryN` (`Sp4.tex` line 1213). -/
theorem changeOfBasisEntryN_eq_jacobiPoly_eval_zero (d : ℕ) (p₅ p₂ : Fin (d + 1)) :
    changeOfBasisEntryN d p₅ p₂ =
      (weightNorm d p₂ / weightNorm d p₅) * (-1 : ℂ) ^ d * I ^ ((p₂ : ℤ) - (p₅ : ℤ)) *
        (2 : ℂ) ^ (-((d : ℂ) / 2 - (p₂.val : ℂ))) *
        (Polynomial.jacobiPoly ℂ ((p₅.val : ℂ) - p₂.val) ((d : ℂ) - p₅.val - p₂.val)
          p₂.val).eval 0 := by
  rw [changeOfBasisEntryN_eq_neg_one_mul_M, changeOfBasisEntryM_eq_jacobiPoly_eval_zero]
  have hI := i_zpow_neg_eq ((p₅ : ℤ) - (p₂ : ℤ))
  rw [neg_sub] at hI
  rw [hI]; ring

/-- Constant-term `LaurentSeries ℂ` representation `(\ref{MLabel})` of `changeOfBasisEntryM`. -/
theorem changeOfBasisEntryM_eq_laurentSeries_coeff_zero (d : ℕ) (p₃ p₄ : Fin (d + 1)) :
    changeOfBasisEntryM d p₃ p₄ =
      (weightNorm d p₄ / weightNorm d p₃) * (-1 : ℂ) ^ d * I ^ ((p₃ : ℤ) - (p₄ : ℤ)) *
        (2 : ℂ) ^ (-((d : ℂ) / 2 - (p₄.val : ℂ))) *
        ((((PowerSeries.binomialSeries ℂ (p₃.val : ℂ)).rescale (2⁻¹ : ℂ) : LaurentSeries ℂ) *
            ((PowerSeries.binomialSeries ℂ ((d - p₃.val : ℕ) : ℂ)).rescale (-2⁻¹ : ℂ) :
              LaurentSeries ℂ) *
            HahnSeries.single (-(p₄.val : ℤ)) 1).coeff 0) := by
  rw [changeOfBasisEntryM_eq_jacobiPoly_eval_zero]
  have hL := PowerSeries.laurentSeries_coeff_zero_rescale_binomialSeries_mul_single
    (p₃.val : ℂ) ((d - p₃.val : ℕ) : ℂ) (0 : ℂ) p₄.val
  rw [show ((0 + 1 : ℂ) / 2) = 2⁻¹ by norm_num, show ((0 - 1 : ℂ) / 2) = -2⁻¹ by norm_num,
    show (((d - p₃.val : ℕ) : ℂ) - (p₄.val : ℂ)) = (d : ℂ) - p₃.val - p₄.val by
      rw [Nat.cast_sub (Nat.lt_succ_iff.mp p₃.isLt)]] at hL
  rw [hL]

/-- Constant-term `LaurentSeries ℂ` representation `(\ref{NLabel})` of `changeOfBasisEntryN`. -/
theorem changeOfBasisEntryN_eq_laurentSeries_coeff_zero (d : ℕ) (p₅ p₂ : Fin (d + 1)) :
    changeOfBasisEntryN d p₅ p₂ =
      (weightNorm d p₂ / weightNorm d p₅) * (-1 : ℂ) ^ d * I ^ ((p₂ : ℤ) - (p₅ : ℤ)) *
        (2 : ℂ) ^ (-((d : ℂ) / 2 - (p₂.val : ℂ))) *
        ((((PowerSeries.binomialSeries ℂ (p₅.val : ℂ)).rescale (2⁻¹ : ℂ) : LaurentSeries ℂ) *
            ((PowerSeries.binomialSeries ℂ ((d - p₅.val : ℕ) : ℂ)).rescale (-2⁻¹ : ℂ) :
              LaurentSeries ℂ) *
            HahnSeries.single (-(p₂.val : ℤ)) 1).coeff 0) := by
  rw [changeOfBasisEntryN_eq_neg_one_mul_M, changeOfBasisEntryM_eq_laurentSeries_coeff_zero]
  have hI := i_zpow_neg_eq ((p₅ : ℤ) - (p₂ : ℤ))
  rw [neg_sub] at hI
  rw [hI]; ring

private lemma sum_coeff_one_add_mul_one_sub_mul_pow (d p : ℕ) (hp : p ≤ d)
    (u : ℂ[X]) {v : ℂ[X]} (hv : v ≠ 0) :
    ∑ k ∈ range (d + 1),
        C (((1 + Polynomial.X : ℂ[X]) ^ p * (1 - Polynomial.X : ℂ[X]) ^ (d - p)).coeff k) *
          u ^ k * v ^ (d - k) =
      (v + u) ^ p * (v - u) ^ (d - p) := by
  let P : ℂ[X] := (1 + Polynomial.X : ℂ[X]) ^ p * (1 - Polynomial.X : ℂ[X]) ^ (d - p)
  have hdeg : P.natDegree ≤ d := by
    have h1 : ((1 + Polynomial.X : ℂ[X]) ^ p).natDegree ≤ p := by simp
    have h2 : ((1 - Polynomial.X : ℂ[X]) ^ (d - p)).natDegree ≤ d - p := by
      have hx : (1 - Polynomial.X : ℂ[X]).natDegree ≤ 1 := by simp [sub_eq_add_neg]
      exact (natDegree_pow_le).trans (by nlinarith)
    exact (natDegree_mul_le).trans ((Nat.add_le_add h1 h2).trans (by omega))
  let ι : ℂ[X] →+* RatFunc ℂ := algebraMap ℂ[X] (RatFunc ℂ)
  let Q : (RatFunc ℂ)[X] := P.map (algebraMap ℂ (RatFunc ℂ))
  have hQ_deg : Q.natDegree ≤ d := (natDegree_map_le).trans hdeg
  have hv' : ι v ≠ 0 := by simpa [ι] using (IsFractionRing.injective ℂ[X] (RatFunc ℂ)).ne hv
  have hQ_eval : Q.eval (ι u / ι v) = ∑ k ∈ range (d + 1), Q.coeff k * (ι u / ι v) ^ k :=
    eval_eq_sum_range' (Nat.lt_succ_of_le hQ_deg) _
  have hmul : ι v ^ d * Q.eval (ι u / ι v) =
      ∑ k ∈ range (d + 1), Q.coeff k * ι u ^ k * ι v ^ (d - k) := by
    rw [hQ_eval, Finset.mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    have hkd : k ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [div_pow, show ι v ^ d = ι v ^ k * ι v ^ (d - k) by
      rw [← pow_add, Nat.add_sub_of_le hkd]]
    field_simp [pow_ne_zero k hv']
  have hQ_prod : Q = (1 + Polynomial.X) ^ p * (1 - Polynomial.X) ^ (d - p) := by
    simp [Q, P, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_sub]
  have hval : ι v ^ d * Q.eval (ι u / ι v) = (ι v + ι u) ^ p * (ι v - ι u) ^ (d - p) := by
    rw [hQ_prod, eval_mul, eval_pow, eval_pow, eval_add, eval_sub, eval_one, eval_X,
      show ι v ^ d = ι v ^ p * ι v ^ (d - p) by rw [← pow_add, Nat.add_sub_of_le hp],
      mul_mul_mul_comm, ← mul_pow, ← mul_pow, mul_add, mul_sub, mul_one,
      mul_div_cancel₀ _ hv']
  have hsum : ι (∑ k ∈ range (d + 1), C (P.coeff k) * u ^ k * v ^ (d - k)) =
      ∑ k ∈ range (d + 1), Q.coeff k * ι u ^ k * ι v ^ (d - k) := by
    rw [map_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    simp only [map_mul, map_pow, Q, coeff_map]
    rfl
  apply IsFractionRing.injective ℂ[X] (RatFunc ℂ)
  change ι (∑ k ∈ range (d + 1), C (P.coeff k) * u ^ k * v ^ (d - k)) =
    ι ((v + u) ^ p * (v - u) ^ (d - p))
  rw [hsum, ← hmul, hval]
  simp only [map_mul, map_pow, map_add, map_sub]

/-- Orthogonality `M * N = 1` for `changeOfBasisEntryM` and `changeOfBasisEntryN`. -/
theorem changeOfBasisEntryM_mul_N (d : ℕ) (p₃ p₂ : Fin (d + 1)) :
    ∑ p₄ : Fin (d + 1), changeOfBasisEntryM d p₃ p₄ * changeOfBasisEntryN d p₄ p₂ =
      if p₃ = p₂ then 1 else 0 := by
  have hv : (1 - Polynomial.X : ℂ[X]) ≠ 0 := fun h ↦ by
    have := congrArg (eval 0) h; simp at this
  have hsum_poly := sum_coeff_one_add_mul_one_sub_mul_pow d p₃.val
    (Nat.lt_succ_iff.mp p₃.isLt) (-(1 + Polynomial.X : ℂ[X])) hv
  have h1 : (1 - Polynomial.X : ℂ[X]) + -(1 + Polynomial.X) = C (-2 : ℂ) * Polynomial.X := by
    simp only [map_neg, map_ofNat]; ring
  have h2 : (1 - Polynomial.X : ℂ[X]) - -(1 + Polynomial.X) = C (2 : ℂ) := by
    simp only [map_ofNat]; ring
  rw [h1, h2, mul_pow, ← map_pow, ← map_pow] at hsum_poly
  have hcoeff := congrArg (fun Q : ℂ[X] ↦ Q.coeff p₂.val) hsum_poly
  rw [finsetSum_coeff, mul_assoc, mul_comm (Polynomial.X ^ p₃.val), ← mul_assoc,
    ← map_mul, coeff_C_mul_X_pow] at hcoeff
  have hpow2 : (-2 : ℂ) ^ p₃.val * (2 : ℂ) ^ (d - p₃.val) = (-1 : ℂ) ^ p₃.val * (2 : ℂ) ^ d := by
    rw [show (-2 : ℂ) = (-1 : ℂ) * 2 by norm_num, mul_pow, mul_assoc, ← pow_add,
      Nat.add_sub_of_le (Nat.lt_succ_iff.mp p₃.isLt)]
  rw [hpow2] at hcoeff
  have hi2 : (I : ℂ) ^ (2 : ℤ) = -1 := by norm_num
  have hfin : ∑ p₄ : Fin (d + 1), changeOfBasisEntryM d p₃ p₄ * changeOfBasisEntryN d p₄ p₂ =
      (weightNorm d p₂ / weightNorm d p₃) * I ^ ((p₃ : ℤ) + (p₂ : ℤ)) * (2 : ℂ) ^ (-(d : ℂ)) *
        ∑ p₄ : Fin (d + 1),
          ((1 + Polynomial.X : ℂ[X]) ^ p₃.val * (1 - Polynomial.X : ℂ[X]) ^ (d - p₃.val)).coeff
            p₄.val * (-1 : ℂ) ^ p₄.val *
            ((1 + Polynomial.X : ℂ[X]) ^ p₄.val * (1 - Polynomial.X : ℂ[X]) ^ (d - p₄.val)).coeff
              p₂.val := by
    rw [Finset.mul_sum]
    refine sum_congr rfl fun p₄ _ ↦ ?_
    rw [changeOfBasisEntryM_eq_polyCoeff, changeOfBasisEntryN_eq_polyCoeff]
    have hp4 := weightNorm_ne_zero d p₄
    have h2' : (2 : ℂ) ^ (-(d : ℂ) / 2) * (2 : ℂ) ^ (-(d : ℂ) / 2) = (2 : ℂ) ^ (-(d : ℂ)) := by
      rw [← cpow_add _ _ two_ne_zero]; congr 1; ring
    have hI : I ^ ((p₃ : ℤ) - (p₄ : ℤ)) * I ^ ((p₂ : ℤ) - (p₄ : ℤ)) =
        I ^ ((p₃ : ℤ) + (p₂ : ℤ)) * (-1 : ℂ) ^ p₄.val := by
      rw [← zpow_add₀ I_ne_zero,
        show ((p₃ : ℤ) - (p₄ : ℤ)) + ((p₂ : ℤ) - (p₄ : ℤ)) =
          ((p₃ : ℤ) + (p₂ : ℤ)) + 2 * (-p₄.val : ℤ) by ring,
        zpow_add₀ I_ne_zero, zpow_mul, hi2, neg_one_zpow_neg_eq, zpow_natCast]
    have hneg1 : (-1 : ℂ) ^ d * (-1 : ℂ) ^ d = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have hw : (weightNorm d p₄ / weightNorm d p₃) * (weightNorm d p₂ / weightNorm d p₄) =
        weightNorm d p₂ / weightNorm d p₃ := by
      field_simp [hp4, weightNorm_ne_zero d p₃]
    calc _ = ((weightNorm d p₄ / weightNorm d p₃) * (weightNorm d p₂ / weightNorm d p₄)) *
            ((-1 : ℂ) ^ d * (-1 : ℂ) ^ d) *
            (I ^ ((p₃ : ℤ) - (p₄ : ℤ)) * I ^ ((p₂ : ℤ) - (p₄ : ℤ))) *
            ((2 : ℂ) ^ (-(d : ℂ) / 2) * (2 : ℂ) ^ (-(d : ℂ) / 2)) *
            (((1 + Polynomial.X : ℂ[X]) ^ p₃.val * (1 - Polynomial.X : ℂ[X]) ^ (d - p₃.val)).coeff
              p₄.val *
            ((1 + Polynomial.X : ℂ[X]) ^ p₄.val * (1 - Polynomial.X : ℂ[X]) ^ (d - p₄.val)).coeff
              p₂.val) := by ring
      _ = _ := by rw [hw, hneg1, hI, h2']; ring
  have hsum_eq : ∑ p₄ : Fin (d + 1),
        ((1 + Polynomial.X : ℂ[X]) ^ p₃.val * (1 - Polynomial.X : ℂ[X]) ^ (d - p₃.val)).coeff
          p₄.val * (-1 : ℂ) ^ p₄.val *
          ((1 + Polynomial.X : ℂ[X]) ^ p₄.val * (1 - Polynomial.X : ℂ[X]) ^ (d - p₄.val)).coeff
            p₂.val =
      if p₂.val = p₃.val then (-1 : ℂ) ^ p₃.val * (2 : ℂ) ^ d else 0 := by
    rw [← hcoeff, ← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun p₄ _ ↦ ?_
    have hnp : (-(1 + Polynomial.X : ℂ[X])) ^ p₄.val =
        C ((-1 : ℂ) ^ p₄.val) * (1 + Polynomial.X : ℂ[X]) ^ p₄.val := by
      rw [neg_eq_neg_one_mul, mul_pow]; simp
    rw [hnp, mul_assoc (C _), coeff_C_mul, mul_assoc (C _), coeff_C_mul]; ring
  rw [hfin, hsum_eq]
  split_ifs with h1 h2 h2
  · subst h2
    have h2d : (2 : ℂ) ^ (-(d : ℂ)) * (2 : ℂ) ^ d = 1 := by
      rw [show -(d : ℂ) = -((d : ℕ) : ℂ) by rfl, cpow_neg, cpow_natCast,
        inv_mul_cancel₀ (pow_ne_zero d two_ne_zero)]
    have hI : I ^ ((p₃ : ℤ) + (p₃ : ℤ)) * (-1 : ℂ) ^ p₃.val = 1 := by
      rw [← two_mul, zpow_mul, hi2, zpow_natCast, ← pow_add, ← two_mul, pow_mul]; norm_num
    rw [div_self (weightNorm_ne_zero d p₃), one_mul]
    linear_combination (2 : ℂ) ^ (-(d : ℂ)) * (2 : ℂ) ^ d * hI + h2d
  · exact absurd (Fin.ext h1.symm) h2
  · exact absurd (congrArg Fin.val h2).symm h1
  · simp

/-- Orthogonality `N * M = 1` for `changeOfBasisEntryN` and `changeOfBasisEntryM`. -/
theorem changeOfBasisEntryN_mul_M (d : ℕ) (p₃ p₂ : Fin (d + 1)) :
    ∑ p₄ : Fin (d + 1), changeOfBasisEntryN d p₃ p₄ * changeOfBasisEntryM d p₄ p₂ =
      if p₃ = p₂ then 1 else 0 := by
  have hfin : ∑ p₄ : Fin (d + 1), changeOfBasisEntryN d p₃ p₄ * changeOfBasisEntryM d p₄ p₂ =
      (-1 : ℂ) ^ ((p₃ : ℤ) - (p₂ : ℤ)) *
        ∑ p₄ : Fin (d + 1), changeOfBasisEntryM d p₃ p₄ * changeOfBasisEntryN d p₄ p₂ := by
    rw [Finset.mul_sum]
    refine sum_congr rfl fun p₄ _ ↦ ?_
    rw [changeOfBasisEntryN_eq_neg_one_mul_M d p₃ p₄, changeOfBasisEntryN_eq_neg_one_mul_M d p₄ p₂]
    have hneg : (-1 : ℂ) ^ ((p₃ : ℤ) - (p₄ : ℤ)) =
        (-1 : ℂ) ^ ((p₃ : ℤ) - (p₂ : ℤ)) * (-1 : ℂ) ^ ((p₄ : ℤ) - (p₂ : ℤ)) := by
      rw [← zpow_add₀ (by norm_num),
        show ((p₃ : ℤ) - (p₂ : ℤ)) + ((p₄ : ℤ) - (p₂ : ℤ)) =
          ((p₃ : ℤ) - (p₄ : ℤ)) + 2 * ((p₄ : ℤ) - (p₂ : ℤ)) by ring,
        zpow_add₀ (by norm_num), zpow_mul]
      norm_num
    rw [hneg]; ring
  rw [hfin, changeOfBasisEntryM_mul_N]
  split_ifs with h
  · subst h; simp
  · simp

/-- Integer-spin change-of-basis matrix `M^j_{m₃, m₄}` (zero outside `-j ≤ m ≤ j`). -/
def intChangeM (j : ℕ) (m₃ m₄ : ℤ) : ℂ :=
  if _ : -(j : ℤ) ≤ m₃ ∧ m₃ ≤ j then
    if _ : -(j : ℤ) ≤ m₄ ∧ m₄ ≤ j then
      changeOfBasisEntryM (2 * j) ⟨(j - m₃).toNat, by omega⟩ ⟨(j - m₄).toNat, by omega⟩
    else 0
  else 0

/-- Definitional expansion of `intChangeM`. -/
theorem intChangeM_def (j : ℕ) (m₃ m₄ : ℤ) :
    intChangeM j m₃ m₄ =
      if _ : -(j : ℤ) ≤ m₃ ∧ m₃ ≤ j then
        if _ : -(j : ℤ) ≤ m₄ ∧ m₄ ≤ j then
          changeOfBasisEntryM (2 * j) ⟨(j - m₃).toNat, by omega⟩ ⟨(j - m₄).toNat, by omega⟩
        else 0
      else 0 := rfl

@[simp, grind =] theorem intChangeM_zero_zero : intChangeM 0 0 0 = 1 := by simp [intChangeM_def]

@[simp, grind =] theorem intChangeM_eq_zero_of_not_mem_left {j : ℕ} {m₃ m₄ : ℤ}
    (h : ¬(-(j : ℤ) ≤ m₃ ∧ m₃ ≤ j)) : intChangeM j m₃ m₄ = 0 := by simp [intChangeM_def, h]

@[simp, grind =] theorem intChangeM_eq_zero_of_not_mem_right {j : ℕ} {m₃ m₄ : ℤ}
    (h : ¬(-(j : ℤ) ≤ m₄ ∧ m₄ ≤ j)) : intChangeM j m₃ m₄ = 0 := by simp [intChangeM_def, h]

/-- Integer-spin inverse change-of-basis matrix `N^j_{m₅, m₂}` (zero outside `-j ≤ m ≤ j`). -/
def intChangeN (j : ℕ) (m₅ m₂ : ℤ) : ℂ :=
  if _ : -(j : ℤ) ≤ m₅ ∧ m₅ ≤ j then
    if _ : -(j : ℤ) ≤ m₂ ∧ m₂ ≤ j then
      changeOfBasisEntryN (2 * j) ⟨(j - m₅).toNat, by omega⟩ ⟨(j - m₂).toNat, by omega⟩
    else 0
  else 0

/-- Definitional expansion of `intChangeN`. -/
theorem intChangeN_def (j : ℕ) (m₅ m₂ : ℤ) :
    intChangeN j m₅ m₂ =
      if _ : -(j : ℤ) ≤ m₅ ∧ m₅ ≤ j then
        if _ : -(j : ℤ) ≤ m₂ ∧ m₂ ≤ j then
          changeOfBasisEntryN (2 * j) ⟨(j - m₅).toNat, by omega⟩ ⟨(j - m₂).toNat, by omega⟩
        else 0
      else 0 := rfl

@[simp, grind =] theorem intChangeN_zero_zero : intChangeN 0 0 0 = 1 := by simp [intChangeN_def]

@[simp, grind =] theorem intChangeN_eq_zero_of_not_mem_left {j : ℕ} {m₅ m₂ : ℤ}
    (h : ¬(-(j : ℤ) ≤ m₅ ∧ m₅ ≤ j)) : intChangeN j m₅ m₂ = 0 := by simp [intChangeN_def, h]

@[simp, grind =] theorem intChangeN_eq_zero_of_not_mem_right {j : ℕ} {m₅ m₂ : ℤ}
    (h : ¬(-(j : ℤ) ≤ m₂ ∧ m₂ ≤ j)) : intChangeN j m₅ m₂ = 0 := by simp [intChangeN_def, h]

private lemma intChangeN_eq_neg_one_mul_M {j : ℕ} {m₅ m₂ : ℤ}
    (hm₅ : -(j : ℤ) ≤ m₅ ∧ m₅ ≤ j) (hm₂ : -(j : ℤ) ≤ m₂ ∧ m₂ ≤ j) :
    intChangeN j m₅ m₂ = (-1 : ℂ) ^ (m₅ - m₂) * intChangeM j m₅ m₂ := by
  rw [intChangeN_def, intChangeM_def]
  simp only [hm₅, hm₂, and_self, ↓reduceDIte]
  rw [changeOfBasisEntryN_eq_neg_one_mul_M]
  dsimp only
  rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega),
    show ((j : ℤ) - m₅) - ((j : ℤ) - m₂) = -(m₅ - m₂) by ring, neg_one_zpow_neg_eq]

private lemma sum_Icc_int_eq_sum_fin (j : ℕ) (f : ℤ → ℂ) :
    ∑ m ∈ Icc (-(j : ℤ)) j, f m = ∑ p : Fin (2 * j + 1), f ((j : ℤ) - p.val) := by
  refine sum_bij (fun m hm ↦ ⟨(j - m).toNat, by
    have := mem_Icc.mp hm; omega⟩) ?_ ?_ ?_ ?_
  · intro m _; exact mem_univ _
  · intro m₁ hm₁ m₂ hm₂ heq
    have h₁ := mem_Icc.mp hm₁; have h₂ := mem_Icc.mp hm₂
    have hv := congrArg Fin.val heq; dsimp only at hv; omega
  · intro p _
    refine ⟨(j : ℤ) - p.val, mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    ext; dsimp only; omega
  · intro m hm
    have hm' := mem_Icc.mp hm
    dsimp only; rw [Int.toNat_of_nonneg (by omega)]; congr 1; ring

/-- Jacobi evaluation at `0` for `intChangeM`. -/
theorem intChangeM_eq_jacobiPoly_eval_zero {j : ℕ} {m₃ m₄ : ℤ}
    (hm₃ : -(j : ℤ) ≤ m₃ ∧ m₃ ≤ j) (hm₄ : -(j : ℤ) ≤ m₄ ∧ m₄ ≤ j) :
    intChangeM j m₃ m₄ =
      (intWeightNorm j m₄ / intWeightNorm j m₃) * I ^ (-m₃ + m₄) *
        (2 : ℂ) ^ (-((m₄ : ℤ) : ℂ)) *
        (Polynomial.jacobiPoly ℂ ((-m₃ + m₄ : ℤ) : ℂ) ((m₃ + m₄ : ℤ) : ℂ)
          (j - m₄).toNat).eval 0 := by
  rw [intChangeM_def, intWeightNorm_def, intWeightNorm_def]
  simp only [hm₃, hm₄, and_self, ↓reduceDIte]
  rw [changeOfBasisEntryM_eq_jacobiPoly_eval_zero]
  have h3 : ((j - m₃).toNat : ℂ) = (j : ℂ) - m₃ := by
    exact_mod_cast (by omega : ((j - m₃).toNat : ℤ) = (j : ℤ) - m₃)
  have h4 : ((j - m₄).toNat : ℂ) = (j : ℂ) - m₄ := by
    exact_mod_cast (by omega : ((j - m₄).toNat : ℤ) = (j : ℤ) - m₄)
  rw [show (-1 : ℂ) ^ (2 * j) = 1 by rw [pow_mul]; norm_num, mul_one,
    show (((j - m₃).toNat : ℤ) - ((j - m₄).toNat : ℤ)) = -m₃ + m₄ by omega,
    show -((((2 * j : ℕ) : ℂ) / 2) - ((j - m₄).toNat : ℂ)) = -((m₄ : ℤ) : ℂ) by
      rw [h4]; push_cast; ring,
    show (((j - m₃).toNat : ℂ) - ((j - m₄).toNat : ℂ)) = ((-m₃ + m₄ : ℤ) : ℂ) by
      rw [h3, h4]; push_cast; ring,
    show ((2 * j : ℕ) : ℂ) - ((j - m₃).toNat : ℂ) - ((j - m₄).toNat : ℂ) =
        ((m₃ + m₄ : ℤ) : ℂ) by
      rw [h3, h4]; push_cast; ring]

/-- Jacobi evaluation at `0` for `intChangeN`. -/
theorem intChangeN_eq_jacobiPoly_eval_zero {j : ℕ} {m₅ m₂ : ℤ}
    (hm₅ : -(j : ℤ) ≤ m₅ ∧ m₅ ≤ j) (hm₂ : -(j : ℤ) ≤ m₂ ∧ m₂ ≤ j) :
    intChangeN j m₅ m₂ =
      (intWeightNorm j m₂ / intWeightNorm j m₅) * I ^ (m₅ - m₂) *
        (2 : ℂ) ^ (-((m₂ : ℤ) : ℂ)) *
        (Polynomial.jacobiPoly ℂ ((-m₅ + m₂ : ℤ) : ℂ) ((m₅ + m₂ : ℤ) : ℂ)
          (j - m₂).toNat).eval 0 := by
  rw [intChangeN_eq_neg_one_mul_M hm₅ hm₂, intChangeM_eq_jacobiPoly_eval_zero hm₅ hm₂]
  have hI := i_zpow_neg_eq (m₅ - m₂)
  rw [show -(m₅ - m₂) = -m₅ + m₂ by ring] at hI
  have h1 : (-1 : ℂ) ^ (m₅ - m₂) * (-1 : ℂ) ^ (m₅ - m₂) = 1 := by
    rw [← zpow_add₀ (by norm_num), ← two_mul, zpow_mul]; norm_num
  rw [hI]
  linear_combination
    (intWeightNorm j m₂ / intWeightNorm j m₅) * I ^ (m₅ - m₂) * (2 : ℂ) ^ (-((m₂ : ℤ) : ℂ)) *
      (Polynomial.jacobiPoly ℂ ((-m₅ + m₂ : ℤ) : ℂ) ((m₅ + m₂ : ℤ) : ℂ)
        (j - m₂).toNat).eval 0 * h1

/-- `LaurentSeries ℂ` constant-term formula `(\ref{MLabel})` for `intChangeM`. -/
theorem intChangeM_eq_laurentSeries_coeff_zero {j : ℕ} {m₃ m₄ : ℤ}
    (hm₃ : -(j : ℤ) ≤ m₃ ∧ m₃ ≤ j) (hm₄ : -(j : ℤ) ≤ m₄ ∧ m₄ ≤ j) :
    intChangeM j m₃ m₄ =
      (intWeightNorm j m₄ / intWeightNorm j m₃) * I ^ (-m₃ + m₄) *
        (2 : ℂ) ^ (-((m₄ : ℤ) : ℂ)) *
        ((((PowerSeries.binomialSeries ℂ (((j : ℤ) - m₃ : ℤ) : ℂ)).rescale (2⁻¹ : ℂ) :
              LaurentSeries ℂ) *
            ((PowerSeries.binomialSeries ℂ (((j : ℤ) + m₃ : ℤ) : ℂ)).rescale (-2⁻¹ : ℂ) :
              LaurentSeries ℂ) *
            HahnSeries.single (m₄ - j) 1).coeff 0) := by
  rw [intChangeM_eq_jacobiPoly_eval_zero hm₃ hm₄]
  have hL := PowerSeries.laurentSeries_coeff_zero_rescale_binomialSeries_mul_single
    (((j : ℤ) - m₃ : ℤ) : ℂ) (((j : ℤ) + m₃ : ℤ) : ℂ) (0 : ℂ) (j - m₄).toNat
  have h4 : ((j - m₄).toNat : ℂ) = (j : ℂ) - m₄ := by
    exact_mod_cast (by omega : ((j - m₄).toNat : ℤ) = j - m₄)
  rw [show ((0 + 1 : ℂ) / 2) = 2⁻¹ by norm_num, show ((0 - 1 : ℂ) / 2) = -2⁻¹ by norm_num,
    show -((j - m₄).toNat : ℤ) = m₄ - j by omega,
    show (((j : ℤ) - m₃ : ℤ) : ℂ) - ((j - m₄).toNat : ℂ) = ((-m₃ + m₄ : ℤ) : ℂ) by
      rw [h4]; push_cast; ring,
    show (((j : ℤ) + m₃ : ℤ) : ℂ) - ((j - m₄).toNat : ℂ) = ((m₃ + m₄ : ℤ) : ℂ) by
      rw [h4]; push_cast; ring] at hL
  rw [hL]

/-- `LaurentSeries ℂ` constant-term formula `(\ref{NLabel})` for `intChangeN`. -/
theorem intChangeN_eq_laurentSeries_coeff_zero {j : ℕ} {m₅ m₂ : ℤ}
    (hm₅ : -(j : ℤ) ≤ m₅ ∧ m₅ ≤ j) (hm₂ : -(j : ℤ) ≤ m₂ ∧ m₂ ≤ j) :
    intChangeN j m₅ m₂ =
      (intWeightNorm j m₂ / intWeightNorm j m₅) * I ^ (m₅ - m₂) *
        (2 : ℂ) ^ (-((m₂ : ℤ) : ℂ)) *
        ((((PowerSeries.binomialSeries ℂ (((j : ℤ) - m₅ : ℤ) : ℂ)).rescale (2⁻¹ : ℂ) :
              LaurentSeries ℂ) *
            ((PowerSeries.binomialSeries ℂ (((j : ℤ) + m₅ : ℤ) : ℂ)).rescale (-2⁻¹ : ℂ) :
              LaurentSeries ℂ) *
            HahnSeries.single (m₂ - j) 1).coeff 0) := by
  rw [intChangeN_eq_neg_one_mul_M hm₅ hm₂, intChangeM_eq_laurentSeries_coeff_zero hm₅ hm₂]
  have hI := i_zpow_neg_eq (m₅ - m₂)
  rw [show -(m₅ - m₂) = -m₅ + m₂ by ring] at hI
  have h1 : (-1 : ℂ) ^ (m₅ - m₂) * (-1 : ℂ) ^ (m₅ - m₂) = 1 := by
    rw [← zpow_add₀ (by norm_num), ← two_mul, zpow_mul]; norm_num
  rw [hI]
  linear_combination
    (intWeightNorm j m₂ / intWeightNorm j m₅) * I ^ (m₅ - m₂) * (2 : ℂ) ^ (-((m₂ : ℤ) : ℂ)) *
      ((((PowerSeries.binomialSeries ℂ (((j : ℤ) - m₅ : ℤ) : ℂ)).rescale (2⁻¹ : ℂ) :
            LaurentSeries ℂ) *
          ((PowerSeries.binomialSeries ℂ (((j : ℤ) + m₅ : ℤ) : ℂ)).rescale (-2⁻¹ : ℂ) :
            LaurentSeries ℂ) *
          HahnSeries.single (m₂ - j) 1).coeff 0) * h1

/-- Integer-spin orthogonality `M * N = 1`. -/
theorem intChangeM_mul_N {j : ℕ} {m₁ m₂ : ℤ}
    (hm₁ : -(j : ℤ) ≤ m₁ ∧ m₁ ≤ j) (hm₂ : -(j : ℤ) ≤ m₂ ∧ m₂ ≤ j) :
    ∑ m₃ ∈ Icc (-(j : ℤ)) j, intChangeM j m₁ m₃ * intChangeN j m₃ m₂ =
      if m₁ = m₂ then 1 else 0 := by
  rw [sum_Icc_int_eq_sum_fin]
  let p₁ : Fin (2 * j + 1) := ⟨(j - m₁).toNat, by omega⟩
  let p₂ : Fin (2 * j + 1) := ⟨(j - m₂).toNat, by omega⟩
  have hcongr : ∑ p : Fin (2 * j + 1),
        intChangeM j m₁ ((j : ℤ) - p.val) * intChangeN j ((j : ℤ) - p.val) m₂ =
      ∑ p : Fin (2 * j + 1),
        changeOfBasisEntryM (2 * j) p₁ p * changeOfBasisEntryN (2 * j) p p₂ := by
    refine sum_congr rfl fun p _ ↦ ?_
    have hp : -(j : ℤ) ≤ (j : ℤ) - p.val ∧ (j : ℤ) - p.val ≤ j := ⟨by omega, by omega⟩
    rw [intChangeM_def, intChangeN_def]
    simp only [hm₁, hp, hm₂, and_self, ↓reduceDIte]
    have hidx : (⟨(j - ((j : ℤ) - p.val)).toNat, by omega⟩ : Fin (2 * j + 1)) = p := by
      ext; dsimp only; omega
    rw [hidx]
  rw [hcongr, changeOfBasisEntryM_mul_N]
  have heq : p₁ = p₂ ↔ m₁ = m₂ := by simp only [Fin.ext_iff, p₁, p₂]; omega
  simp [heq]

/-- Integer-spin orthogonality `N * M = 1`. -/
theorem intChangeN_mul_M {j : ℕ} {m₁ m₂ : ℤ}
    (hm₁ : -(j : ℤ) ≤ m₁ ∧ m₁ ≤ j) (hm₂ : -(j : ℤ) ≤ m₂ ∧ m₂ ≤ j) :
    ∑ m₃ ∈ Icc (-(j : ℤ)) j, intChangeN j m₁ m₃ * intChangeM j m₃ m₂ =
      if m₁ = m₂ then 1 else 0 := by
  rw [sum_Icc_int_eq_sum_fin]
  let p₁ : Fin (2 * j + 1) := ⟨(j - m₁).toNat, by omega⟩
  let p₂ : Fin (2 * j + 1) := ⟨(j - m₂).toNat, by omega⟩
  have hcongr : ∑ p : Fin (2 * j + 1),
        intChangeN j m₁ ((j : ℤ) - p.val) * intChangeM j ((j : ℤ) - p.val) m₂ =
      ∑ p : Fin (2 * j + 1),
        changeOfBasisEntryN (2 * j) p₁ p * changeOfBasisEntryM (2 * j) p p₂ := by
    refine sum_congr rfl fun p _ ↦ ?_
    have hp : -(j : ℤ) ≤ (j : ℤ) - p.val ∧ (j : ℤ) - p.val ≤ j := ⟨by omega, by omega⟩
    rw [intChangeN_def, intChangeM_def]
    simp only [hm₁, hp, hm₂, and_self, ↓reduceDIte]
    have hidx : (⟨(j - ((j : ℤ) - p.val)).toNat, by omega⟩ : Fin (2 * j + 1)) = p := by
      ext; dsimp only; omega
    rw [hidx]
  rw [hcongr, changeOfBasisEntryN_mul_M]
  have heq : p₁ = p₂ ↔ m₁ = m₂ := by simp only [Fin.ext_iff, p₁, p₂]; omega
  simp [heq]

end ChangeOfBasis

end Papers.arxiv_1909_01510

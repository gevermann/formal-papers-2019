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

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import TauCeti.RingTheory.HahnSeries.Map

/-!
# Srivastava–Manocha Generating Functions and Bivariate ${}_5F_4$ Long Intertwining Series

Formalization of Subsections 6.4–6.5 and the algebraic constant-term theorem for Theorem 1.1
from Zhuohui Zhang,
*Intertwining Operator for $Sp(4,\mathbb{R})$ and Orthogonal Polynomials*
(`arXiv:1909.01510v1`, `Sp4.tex`).

## Main declarations

* `hypergeom2F1PowerSeries`, `generatingH`, `generatingG`, `coeff_zero_generatingH`,
  `coeff_zero_generatingG`: Srivastava–Manocha `LaurentSeries ℂ` generating functions for
  $\mathcal{S}^j_{m_1,m_2}(z)$.
* `normalizedT`, `normalizedT_mul_one_sub_of_even`, `normalizedT_mul_one_sub_of_odd`:
  normalized rank-one $T$-factors and even/odd Euler-reflection identities (`Sp4.tex` line 1701).
* `BivariateLaurentSeries`, `liftLaurent₁`, `liftLaurent₂`, `constLaurent₂`, `parityEps`,
  `longIntertwiningEntry`, `longGeneratingSeries`,
  `longGeneratingSeries_eq_sum_generatingG_mul_T_mul_generatingH`,
  `constCoeff_longGeneratingSeries_eq`: parity-shifted ${}_5F_4$ bivariate
  `LaurentSeries (LaurentSeries ℂ)` generating-function identity ( to
  ) and constant-term theorem.

## Source correspondence

* `Sp4.tex` (`arXiv:1909.01510v1`):
  - Lines 147–162, 1666–1684,
    1700–1864.

## Formalization Notes

None in the formulas formalized here; `normalizedT_mul_one_sub_of_odd` records the odd-parity
reflection factor $\cot^2(\pi z)$, and lines 152 and 1857 of `Sp4.tex` omit the outer Pochhammer
parentheses around `(m_2 - n)/2` present in lines 1701, 1710, 1729, 1803, and 1842.
-/

@[expose] public section

noncomputable section

open Complex Finset
open scoped Nat

namespace Papers.arxiv_1909_01510

local instance instCharZeroLaurentSeries' {K : Type*} [Ring K] [CharZero K] :
    CharZero (LaurentSeries K) where
  cast_injective m n h := by
    have hc := congrArg (fun s : LaurentSeries K ↦ s.coeff 0) h
    simp only [← HahnSeries.single_zero_natCast, HahnSeries.coeff_single_same] at hc
    exact Nat.cast_injective hc

/-! ### 1. Srivastava–Manocha `LaurentSeries` Generating Functions $H$ and $G$ -/

section GeneratingHG

/-- Formal Gauss ${}_2F_1(a, b; c; X)$ power series over `ℂ`. -/
def hypergeom2F1PowerSeries (a b c : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun k ↦
    ((ascPochhammer ℂ k).eval a * (ascPochhammer ℂ k).eval b) /
      ((k ! : ℂ) * (ascPochhammer ℂ k).eval c)

private theorem hypergeom2F1PowerSeries_def (a b c : ℂ) :
    hypergeom2F1PowerSeries a b c = PowerSeries.mk fun k ↦
      ((ascPochhammer ℂ k).eval a * (ascPochhammer ℂ k).eval b) /
        ((k ! : ℂ) * (ascPochhammer ℂ k).eval c) := rfl

/-- First Srivastava–Manocha `LaurentSeries ℂ` generating function `H^j_{m₁, m₂}(z; t)`
(`Sp4.tex` eq. `(\ref{HDef})`). -/
def generatingH (j : ℕ) (m₁ m₂ : ℤ) (z : ℂ) : LaurentSeries ℂ :=
  HahnSeries.C (((2 * j)! * (j + m₁).toNat ! : ℂ) /
      (intWeightNorm j m₁ * intWeightNorm j m₂ * (Real.sqrt Real.pi : ℂ)) *
      Complex.Gamma (((1 - m₁ - m₂ : ℤ) : ℂ) / 2) *
      (Complex.gammaPochhammer (z - 1 / 2) (-(((m₁ - m₂ : ℤ) : ℂ) / 2)) /
        Complex.gammaPochhammer z j) * (-1 : ℂ) ^ (j + m₁).toNat) *
    (((PowerSeries.binomialSeries ℂ (-(((1 - m₁ - m₂ : ℤ) : ℂ) / 2))).rescale (-1 : ℂ) :
        LaurentSeries ℂ) *
      (hypergeom2F1PowerSeries (-(j : ℂ) + m₂) (-1 - j + z) (-((2 * j : ℕ) : ℂ)) :
        LaurentSeries ℂ) * HahnSeries.single (-((j + m₁).toNat : ℤ)) 1)

private theorem generatingH_def (j : ℕ) (m₁ m₂ : ℤ) (z : ℂ) :
    generatingH j m₁ m₂ z = HahnSeries.C (((2 * j)! * (j + m₁).toNat ! : ℂ) /
        (intWeightNorm j m₁ * intWeightNorm j m₂ * (Real.sqrt Real.pi : ℂ)) *
        Complex.Gamma (((1 - m₁ - m₂ : ℤ) : ℂ) / 2) *
        (Complex.gammaPochhammer (z - 1 / 2) (-(((m₁ - m₂ : ℤ) : ℂ) / 2)) /
          Complex.gammaPochhammer z j) * (-1 : ℂ) ^ (j + m₁).toNat) *
      (((PowerSeries.binomialSeries ℂ (-(((1 - m₁ - m₂ : ℤ) : ℂ) / 2))).rescale (-1 : ℂ) :
          LaurentSeries ℂ) *
        (hypergeom2F1PowerSeries (-(j : ℂ) + m₂) (-1 - j + z) (-((2 * j : ℕ) : ℂ)) :
          LaurentSeries ℂ) * HahnSeries.single (-((j + m₁).toNat : ℤ)) 1) := rfl

/-- Second Srivastava–Manocha `LaurentSeries ℂ` generating function `G^j_{m₁, m₂}(z; t)`
(`Sp4.tex` eq. `(\ref{GDef})`). -/
def generatingG (j : ℕ) (m₁ m₂ : ℤ) (z : ℂ) : LaurentSeries ℂ :=
  HahnSeries.C (((2 * j)! * (j - m₂).toNat ! : ℂ) /
      (intWeightNorm j m₁ * intWeightNorm j m₂ * (Real.sqrt Real.pi : ℂ)) *
      Complex.Gamma (((1 + m₁ + m₂ : ℤ) : ℂ) / 2) *
      (Complex.gammaPochhammer (z - 1 / 2) (-(((m₁ - m₂ : ℤ) : ℂ) / 2)) /
        Complex.gammaPochhammer z j) * (-1 : ℂ) ^ (j - m₂).toNat) *
    (((PowerSeries.binomialSeries ℂ (-(((1 + m₁ + m₂ : ℤ) : ℂ) / 2))).rescale (-1 : ℂ) :
        LaurentSeries ℂ) *
      (hypergeom2F1PowerSeries (-(j : ℂ) - m₁) (-1 - j + z) (-((2 * j : ℕ) : ℂ)) :
        LaurentSeries ℂ) * HahnSeries.single (-((j - m₂).toNat : ℤ)) 1)

private theorem generatingG_def (j : ℕ) (m₁ m₂ : ℤ) (z : ℂ) :
    generatingG j m₁ m₂ z = HahnSeries.C (((2 * j)! * (j - m₂).toNat ! : ℂ) /
        (intWeightNorm j m₁ * intWeightNorm j m₂ * (Real.sqrt Real.pi : ℂ)) *
        Complex.Gamma (((1 + m₁ + m₂ : ℤ) : ℂ) / 2) *
        (Complex.gammaPochhammer (z - 1 / 2) (-(((m₁ - m₂ : ℤ) : ℂ) / 2)) /
          Complex.gammaPochhammer z j) * (-1 : ℂ) ^ (j - m₂).toNat) *
      (((PowerSeries.binomialSeries ℂ (-(((1 + m₁ + m₂ : ℤ) : ℂ) / 2))).rescale (-1 : ℂ) :
          LaurentSeries ℂ) *
        (hypergeom2F1PowerSeries (-(j : ℂ) - m₁) (-1 - j + z) (-((2 * j : ℕ) : ℂ)) :
          LaurentSeries ℂ) * HahnSeries.single (-((j - m₂).toNat : ℤ)) 1) := rfl

private lemma neg_one_zpow_even {k : ℤ} (hk : Even k) : (-1 : ℂ) ^ k = 1 := by
  rcases hk with ⟨r, rfl⟩; rw [← two_mul, zpow_mul]; norm_num

private lemma neg_one_zpow_odd {k : ℤ} (hk : Odd k) : (-1 : ℂ) ^ k = -1 := by
  rcases hk with ⟨r, rfl⟩; rw [zpow_add₀ (by norm_num), zpow_one, zpow_mul]; norm_num

private lemma neg_one_zpow_neg (k : ℤ) : (-1 : ℂ) ^ (-k) = (-1 : ℂ) ^ k := by
  rcases Int.even_or_odd k with h | h <;>
    [rw [neg_one_zpow_even h.neg, neg_one_zpow_even h];
     rw [neg_one_zpow_odd h.neg, neg_one_zpow_odd h]]

private lemma gamma_mul_ascPochhammer_halfInt (s : ℤ) (k : ℕ) :
    Complex.Gamma ((s : ℂ) + 1 / 2) * (ascPochhammer ℂ k).eval ((s : ℂ) + 1 / 2) =
      Complex.Gamma (((k : ℤ) + s : ℤ) + 1 / 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hne : (((k : ℤ) + s : ℤ) : ℂ) + (1 / 2 : ℂ) ≠ 0 := fun h0 ↦ by
      have h2 : ((2 * ((k : ℤ) + s) + 1 : ℤ) : ℂ) = ((0 : ℤ) : ℂ) := by
        simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_one]
        simp only [Int.cast_add, Int.cast_natCast] at h0; linear_combination 2 * h0
      have h2z := Int.cast_injective h2; omega
    rw [ascPochhammer_succ_eval, ← mul_assoc, ih, mul_comm, Nat.cast_succ,
      show (((k : ℤ) + 1 + s : ℤ) : ℂ) + 1 / 2 = (((k : ℤ) + s : ℤ) : ℂ) + 1 / 2 + 1 by
        push_cast; ring, Complex.Gamma_add_one _ hne]
    push_cast; ring

private lemma ascPoch_neg_natCast_eq (n l : ℕ) :
    (ascPochhammer ℂ l).eval (-(n : ℂ)) = (-1 : ℂ) ^ l * (n.choose l : ℂ) * (l ! : ℂ) := by
  rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose]; push_cast; ring

private lemma gamma_halfInt_refl (k : ℤ) :
    Complex.Gamma ((k : ℂ) + 1 / 2) * Complex.Gamma (1 - ((k : ℂ) + 1 / 2)) =
      (-1 : ℂ) ^ k * Real.pi := by
  rw [Complex.Gamma_mul_Gamma_one_sub]
  have hsin : Complex.sin (Real.pi * ((k : ℂ) + 1 / 2)) = (-1 : ℂ) ^ k := by
    rw [show (Real.pi : ℂ) * ((k : ℂ) + 1 / 2) = (((k : ℝ) * Real.pi + Real.pi / 2 : ℝ) : ℂ) by
      push_cast; ring, ← ofReal_sin, Real.sin_add_pi_div_two, Real.cos_int_mul_pi, ofReal_zpow]
    push_cast; rfl
  rw [hsin, div_eq_mul_inv, ← zpow_neg_one, ← zpow_mul, mul_neg_one, neg_one_zpow_neg, mul_comm]

private lemma gamma_halfInt_ne_zero (k : ℤ) : Complex.Gamma ((k : ℂ) + 1 / 2) ≠ 0 := fun h0 ↦ by
  have h0' := congrArg (· * Complex.Gamma (1 - ((k : ℂ) + 1 / 2))) h0
  rw [zero_mul, gamma_halfInt_refl] at h0'
  exact mul_ne_zero (zpow_ne_zero k (by norm_num)) (ofReal_ne_zero.mpr Real.pi_ne_zero) h0'

private lemma ascPoch_halfInt_ne_zero (k : ℤ) (n : ℕ) :
    (ascPochhammer ℂ n).eval ((k : ℂ) + 1 / 2) ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨r, _, hr⟩
  have h2 : ((2 * (k + r) + 1 : ℤ) : ℂ) = ((0 : ℤ) : ℂ) := by push_cast; linear_combination 2 * hr
  have h2z := Int.cast_injective h2; omega

private lemma ascPoch_neg_two_j_ne_zero {j n : ℕ} (hn : n ≤ 2 * j) :
    (ascPochhammer ℂ n).eval (-((2 * j : ℕ) : ℂ)) ≠ 0 := by
  rw [ascPoch_neg_natCast_eq]; exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
    (Nat.cast_ne_zero.mpr (Nat.choose_pos hn).ne')) (Nat.cast_ne_zero.mpr n.factorial_ne_zero)

private lemma coeff_zero_C_mul {K : Type*} [Ring K] (c : K) (x : LaurentSeries K) :
    (HahnSeries.C c * x).coeff 0 = c * x.coeff 0 := by
  rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]

private lemma gamma_halfInt_refl_ratio (j m₁ m₂ : ℤ) (n : ℕ) (t₀ : ℤ)
    (ht0 : 2 * ((n : ℤ) + t₀) = 2 * j + m₁ - m₂) :
    Complex.Gamma ((t₀ : ℂ) + 1 / 2) * (ascPochhammer ℂ n).eval ((t₀ : ℂ) + 1 / 2) =
      (-1 : ℂ) ^ ((n : ℤ) + t₀) * Real.pi /
        Complex.Gamma (((1 - 2 * j - m₁ + m₂ : ℤ) : ℂ) / 2) := by
  set k₀ : ℤ := (n : ℤ) + t₀
  rw [gamma_mul_ascPochhammer_halfInt, show (((n : ℤ) + t₀ : ℤ) : ℂ) = (k₀ : ℂ) by rfl]
  have h1 : (((1 - 2 * j - m₁ + m₂ : ℤ) : ℂ) / 2) = 1 - ((k₀ : ℂ) + 1 / 2) := by
    have h2 : (1 - 2 * j - m₁ + m₂ : ℂ) = 1 - 2 * k₀ := by
      dsimp only [k₀]; exact_mod_cast (by omega : 1 - 2 * j - m₁ + m₂ = 1 - 2 * ((n : ℤ) + t₀))
    push_cast; linear_combination h2 / 2
  have hne : Complex.Gamma (1 - ((k₀ : ℂ) + 1 / 2)) ≠ 0 := by
    rw [show 1 - ((k₀ : ℂ) + 1 / 2) = ((-k₀ : ℤ) : ℂ) + 1 / 2 by push_cast; ring]
    exact gamma_halfInt_ne_zero (-k₀)
  rw [h1]; exact eq_div_of_mul_eq hne (gamma_halfInt_refl k₀)

private lemma sqrt_pi_div_eq :
    (Real.pi : ℂ) / (Real.sqrt Real.pi : ℂ) = (Real.sqrt Real.pi : ℂ) :=
  (div_eq_iff (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne')).mpr
    (by rw [← ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le])

private lemma hypergeom2F1PowerSeries_eq_mk_one (a b c : ℂ) :
    hypergeom2F1PowerSeries a b c = PowerSeries.mk fun k ↦
      ((ascPochhammer ℂ k).eval a * (ascPochhammer ℂ k).eval b * (1 : ℂ) ^ k) /
        ((k ! : ℂ) * (ascPochhammer ℂ k).eval c) := by ext k; simp [hypergeom2F1PowerSeries_def]

private lemma coeff_zero_generating_aux {j n : ℕ} {m₁ m₂ s t₀ : ℤ} {z : ℂ}
    (hG_prod : Complex.Gamma ((t₀ : ℂ) + 1 / 2) * (ascPochhammer ℂ n).eval ((t₀ : ℂ) + 1 / 2) =
      (-1 : ℂ) ^ ((n : ℤ) + t₀) * Real.pi /
        Complex.Gamma (((1 - 2 * (j : ℤ) - m₁ + m₂ : ℤ) : ℂ) / 2))
    (hsign : (-1 : ℂ) ^ n * (-1 : ℂ) ^ ((n : ℤ) + t₀) = (-1 : ℂ) ^ s) (T3 : ℂ) :
    (((2 * j)! * n ! : ℂ) / (intWeightNorm j m₁ * intWeightNorm j m₂ * (Real.sqrt Real.pi : ℂ)) *
        Complex.Gamma ((t₀ : ℂ) + 1 / 2) *
        (Complex.gammaPochhammer (z - 1 / 2) (-(((m₁ - m₂ : ℤ) : ℂ) / 2)) /
          Complex.gammaPochhammer z j) * (-1 : ℂ) ^ n) *
        ((ascPochhammer ℂ n).eval ((t₀ : ℂ) + 1 / 2) / (n ! : ℂ) * T3) =
      ((-1 : ℂ) ^ s * ((2 * j)! : ℂ) * (Real.sqrt Real.pi : ℂ) /
          (intWeightNorm j m₁ * intWeightNorm j m₂ *
            Complex.Gamma (((1 - 2 * (j : ℤ) - m₁ + m₂ : ℤ) : ℂ) / 2))) *
        (Complex.gammaPochhammer (z - 1 / 2) (-(((m₁ - m₂ : ℤ) : ℂ) / 2)) /
          Complex.gammaPochhammer z j) * T3 := by
  have hnf : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  calc _ = (((2 * j)! : ℂ) / (intWeightNorm j m₁ * intWeightNorm j m₂ * (Real.sqrt Real.pi : ℂ)) *
          (Complex.Gamma ((t₀ : ℂ) + 1 / 2) * (ascPochhammer ℂ n).eval ((t₀ : ℂ) + 1 / 2)) *
          (-1 : ℂ) ^ n) * (Complex.gammaPochhammer (z - 1 / 2) (-(((m₁ - m₂ : ℤ) : ℂ) / 2)) /
            Complex.gammaPochhammer z j) * T3 := by field_simp [hnf]
    _ = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ ((n : ℤ) + t₀) * ((2 * j)! : ℂ) *
          ((Real.pi : ℂ) / (Real.sqrt Real.pi : ℂ)) / (intWeightNorm j m₁ * intWeightNorm j m₂ *
            Complex.Gamma (((1 - 2 * (j : ℤ) - m₁ + m₂ : ℤ) : ℂ) / 2))) *
          (Complex.gammaPochhammer (z - 1 / 2) (-(((m₁ - m₂ : ℤ) : ℂ) / 2)) /
            Complex.gammaPochhammer z j) * T3 := by rw [hG_prod]; ring
    _ = _ := by rw [hsign, sqrt_pi_div_eq]

/-- Constant-term extraction `(generatingH j m₁ m₂ z).coeff 0 = normalizedS j m₁ m₂ z`. -/
theorem coeff_zero_generatingH {j : ℕ} {m₁ m₂ : ℤ} {z : ℂ}
    (hm₁ : -(j : ℤ) ≤ m₁ ∧ m₁ ≤ j) (hm₂ : -(j : ℤ) ≤ m₂ ∧ m₂ ≤ j)
    (heven : Even (m₁ + m₂)) (hz : ∀ k : ℤ, z ≠ (k : ℂ)) (hz' : ∀ k : ℤ, z - 1 / 2 ≠ (k : ℂ)) :
    (generatingH j m₁ m₂ z).coeff 0 = normalizedS j m₁ m₂ z := by
  rcases heven with ⟨s, hs⟩
  have hlam_eq : (((1 - m₁ - m₂ : ℤ) : ℂ) / 2) = ((-s : ℤ) : ℂ) + 1 / 2 := by
    have h2 : (1 - m₁ - m₂ : ℂ) = 1 - 2 * s := by
      exact_mod_cast (by omega : 1 - m₁ - m₂ = 1 - 2 * s)
    push_cast; linear_combination h2 / 2
  have hSM := PowerSeries.laurentSeries_coeff_zero_rescale_neg_one_binomialSeries_mul_single
    (K := ℂ) (-(j : ℂ) + m₂) (-1 - j + z) (-((2 * j : ℕ) : ℂ)) (((1 - m₁ - m₂ : ℤ) : ℂ) / 2) 1
    (j + m₁).toNat (ascPoch_neg_two_j_ne_zero (by omega))
    (hlam_eq ▸ ascPoch_halfInt_ne_zero (-s) (j + m₁).toNat)
  rw [generatingH_def, coeff_zero_C_mul, hypergeom2F1PowerSeries_eq_mk_one, hSM,
    normalizedS_eq_terminating3F2 hm₁ hm₂ ⟨s, hs⟩ hz hz']
  set n := (j + m₁).toNat
  let σ : Equiv.Perm (Fin 3) :=
    { toFun := ![1, 2, 0], invFun := ![2, 0, 1],
      left_inv := fun i ↦ by fin_cases i <;> rfl, right_inv := fun i ↦ by fin_cases i <;> rfl }
  have hnc : (n : ℂ) = (j : ℂ) + m₁ := by exact_mod_cast (by omega : (n : ℤ) = j + m₁)
  have hu : (![-(n : ℂ), -(j : ℂ) + m₂, -1 - j + z] : Fin 3 → ℂ) =
      ![-(j : ℂ) + z - 1, -(j : ℂ) - m₁, (m₂ : ℂ) - j] ∘ σ := by
    funext i; fin_cases i <;> simp [σ, hnc] <;> ring
  have hl : (![-((2 * j : ℕ) : ℂ), 1 - (n : ℂ) - (((1 - m₁ - m₂ : ℤ) : ℂ) / 2)] : Fin 2 → ℂ) =
      ![-((2 * j : ℕ) : ℂ), -(j : ℂ) - (m₁ : ℂ) / 2 + (m₂ : ℂ) / 2 + 1 / 2] := by
    funext i; fin_cases i
    · rfl
    · rw [hnc]; push_cast; ring
  rw [hu, hl, Hypergeometric.terminatingGeneralized_comp_perm_upper, hlam_eq,
    show (m₁ + m₂) / 2 = s by omega]
  refine coeff_zero_generating_aux (gamma_halfInt_refl_ratio j m₁ m₂ n (-s)
    (by dsimp only [n]; omega)) ?_ _
  rw [← zpow_natCast (-1 : ℂ), ← zpow_add₀ (by norm_num),
    show (n : ℤ) + ((n : ℤ) + (-s)) = 2 * (n : ℤ) - s by ring, zpow_sub₀ (by norm_num),
    zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, one_div, ← zpow_neg,
    neg_one_zpow_neg]

/-- Constant-term extraction `(generatingG j m₁ m₂ z).coeff 0 = normalizedS j m₁ m₂ z`. -/
theorem coeff_zero_generatingG {j : ℕ} {m₁ m₂ : ℤ} {z : ℂ}
    (hm₁ : -(j : ℤ) ≤ m₁ ∧ m₁ ≤ j) (hm₂ : -(j : ℤ) ≤ m₂ ∧ m₂ ≤ j)
    (heven : Even (m₁ + m₂)) (hz : ∀ k : ℤ, z ≠ (k : ℂ)) (hz' : ∀ k : ℤ, z - 1 / 2 ≠ (k : ℂ)) :
    (generatingG j m₁ m₂ z).coeff 0 = normalizedS j m₁ m₂ z := by
  rcases heven with ⟨s, hs⟩
  have hlam_eq : (((1 + m₁ + m₂ : ℤ) : ℂ) / 2) = (s : ℂ) + 1 / 2 := by
    have h2 : (1 + m₁ + m₂ : ℂ) = 2 * s + 1 := by
      exact_mod_cast (by omega : 1 + m₁ + m₂ = 2 * s + 1)
    push_cast; linear_combination h2 / 2
  have hSM := PowerSeries.laurentSeries_coeff_zero_rescale_neg_one_binomialSeries_mul_single
    (K := ℂ) (-(j : ℂ) - m₁) (-1 - j + z) (-((2 * j : ℕ) : ℂ)) (((1 + m₁ + m₂ : ℤ) : ℂ) / 2) 1
    (j - m₂).toNat (ascPoch_neg_two_j_ne_zero (by omega))
    (hlam_eq ▸ ascPoch_halfInt_ne_zero s (j - m₂).toNat)
  rw [generatingG_def, coeff_zero_C_mul, hypergeom2F1PowerSeries_eq_mk_one, hSM,
    normalizedS_eq_terminating3F2 hm₁ hm₂ ⟨s, hs⟩ hz hz']
  set n := (j - m₂).toNat; set q := (j + m₁).toNat
  let σ : Equiv.Perm (Fin 3) :=
    { toFun := ![2, 1, 0], invFun := ![2, 1, 0],
      left_inv := fun i ↦ by fin_cases i <;> rfl, right_inv := fun i ↦ by fin_cases i <;> rfl }
  have hnc : (n : ℂ) = (j : ℂ) - m₂ := by exact_mod_cast (by omega : (n : ℤ) = j - m₂)
  have hqc : (q : ℂ) = (j : ℂ) + m₁ := by exact_mod_cast (by omega : (q : ℤ) = j + m₁)
  have hu : (![-(n : ℂ), -(j : ℂ) - m₁, -1 - j + z] : Fin 3 → ℂ) =
      ![-(j : ℂ) + z - 1, -(j : ℂ) - m₁, (m₂ : ℂ) - j] ∘ σ := by
    funext i; fin_cases i
    · simp [σ, hnc]
    · simp [σ, hnc]
    · simp [σ]; ring
  have hl : (![-((2 * j : ℕ) : ℂ), 1 - (n : ℂ) - (((1 + m₁ + m₂ : ℤ) : ℂ) / 2)] : Fin 2 → ℂ) =
      ![-((2 * j : ℕ) : ℂ), -(j : ℂ) - (m₁ : ℂ) / 2 + (m₂ : ℂ) / 2 + 1 / 2] := by
    funext i; fin_cases i
    · rfl
    · rw [hnc]; push_cast; ring
  set B2 : Fin 2 → ℂ := ![-((2 * j : ℕ) : ℂ), -(j : ℂ) - (m₁ : ℂ) / 2 + (m₂ : ℂ) / 2 + 1 / 2]
  have h3F2_eq : Hypergeometric.terminatingGeneralized n
        ![-(n : ℂ), -(j : ℂ) - m₁, -1 - j + z]
        ![-((2 * j : ℕ) : ℂ), 1 - (n : ℂ) - (((1 + m₁ + m₂ : ℤ) : ℂ) / 2)] 1 =
      Hypergeometric.terminatingGeneralized q
        ![-(j : ℂ) + z - 1, -(j : ℂ) - m₁, (m₂ : ℂ) - j] B2 1 := by
    rw [hu, hl, Hypergeometric.terminatingGeneralized_comp_perm_upper]
    have ha2 : (![-(j : ℂ) + z - 1, -(j : ℂ) - m₁, (m₂ : ℂ) - j] : Fin 3 → ℂ) 2 = -(n : ℂ) := by
      simp [hnc]
    have ha1 : (![-(j : ℂ) + z - 1, -(j : ℂ) - m₁, (m₂ : ℂ) - j] : Fin 3 → ℂ) 1 = -(q : ℂ) := by
      simp [hqc]; ring
    rcases le_or_gt n q with hle | hlt
    · exact (Hypergeometric.terminatingGeneralized_eq_sum_range_of_le (i₀ := 2) (m := n) (M := q)
        B2 1 ha2 hle).trans
        (Hypergeometric.terminatingGeneralized_eq_sum_range_of_le (i₀ := 1) (m := q) (M := q)
          B2 1 ha1 le_rfl).symm
    · exact (Hypergeometric.terminatingGeneralized_eq_sum_range_of_le (i₀ := 2) (m := n) (M := n)
        B2 1 ha2 le_rfl).trans
        (Hypergeometric.terminatingGeneralized_eq_sum_range_of_le (i₀ := 1) (m := q) (M := n)
          B2 1 ha1 hlt.le).symm
  rw [h3F2_eq, hlam_eq, show (m₁ + m₂) / 2 = s by omega]
  refine coeff_zero_generating_aux (gamma_halfInt_refl_ratio j m₁ m₂ n s
    (by dsimp only [n]; omega)) ?_ _
  rw [← zpow_natCast (-1 : ℂ), ← zpow_add₀ (by norm_num),
    show (n : ℤ) + ((n : ℤ) + s) = 2 * (n : ℤ) + s by ring, zpow_add₀ (by norm_num),
    zpow_mul]; norm_num

end GeneratingHG

/-! ### 2. Normalized $T$-Factors and Bivariate ${}_5F_4$ Long Intertwining Generating Function -/

section LongIntertwining5F4

/-- Normalized rank-one simple intertwining diagonal factor `𝒯^n_m(z)` (`Sp4.tex` line 1701). -/
def normalizedT (n m : ℤ) (z : ℂ) : ℂ :=
  I ^ (-n + m) /
    (Complex.gammaPochhammer z (((m - n : ℤ) : ℂ) / 2) *
      Complex.gammaPochhammer z (((-m + n : ℤ) : ℂ) / 2))

/-- Definitional expansion of `normalizedT`. -/
theorem normalizedT_def (n m : ℤ) (z : ℂ) :
    normalizedT n m z = I ^ (-n + m) /
      (Complex.gammaPochhammer z (((m - n : ℤ) : ℂ) / 2) *
        Complex.gammaPochhammer z (((-m + n : ℤ) : ℂ) / 2)) := rfl

private lemma i_zpow_sq_eq_neg_one_zpow (k : ℤ) : I ^ k * I ^ k = (-1 : ℂ) ^ k := by
  have hi2 : (I : ℂ) ^ (2 : ℤ) = -1 := by norm_num
  rw [← zpow_add₀ I_ne_zero, show k + k = 2 * k by ring, zpow_mul, hi2]

private lemma normalizedT_mul_one_sub_eq (n m : ℤ) (z : ℂ) :
    normalizedT n m z * normalizedT n m (1 - z) =
      (-1 : ℂ) ^ (m - n) /
        (Complex.gammaPochhammer z (((m - n : ℤ) : ℂ) / 2) *
          Complex.gammaPochhammer z (-((m - n : ℤ) : ℂ) / 2) *
          Complex.gammaPochhammer (1 - z) (((m - n : ℤ) : ℂ) / 2) *
          Complex.gammaPochhammer (1 - z) (-((m - n : ℤ) : ℂ) / 2)) := by
  rw [normalizedT_def, normalizedT_def, div_mul_div_comm,
    show -n + m = m - n by ring, i_zpow_sq_eq_neg_one_zpow,
    show ((-m + n : ℤ) : ℂ) / 2 = -((m - n : ℤ) : ℂ) / 2 by push_cast; ring, mul_mul_mul_comm]
  congr 1; ring

/-- Even-parity reflection identity `𝒯^n_m(z) * 𝒯^n_m(1 - z) = 1` when `Even (m - n)`. -/
theorem normalizedT_mul_one_sub_of_even {n m : ℤ} (hm : Even (m - n)) {z : ℂ}
    (hz : ∀ k : ℤ, z ≠ (k : ℂ)) :
    normalizedT n m z * normalizedT n m (1 - z) = 1 := by
  rw [normalizedT_mul_one_sub_eq]
  exact Complex.neg_one_zpow_div_gammaPochhammer_refl_of_even hm hz

/-- Odd-parity reflection identity `𝒯^n_m(z) * 𝒯^n_m(1 - z) = cot^2(π z)` when `Odd (m - n)`. -/
theorem normalizedT_mul_one_sub_of_odd {n m : ℤ} (hm : Odd (m - n)) {z : ℂ}
    (hz : ∀ k : ℤ, 2 * z ≠ (k : ℂ)) :
    normalizedT n m z * normalizedT n m (1 - z) =
      (Complex.cos (Real.pi * z) / Complex.sin (Real.pi * z)) ^ 2 := by
  rw [normalizedT_mul_one_sub_eq]
  exact Complex.neg_one_zpow_div_gammaPochhammer_refl_of_odd hm hz

/-- Parity shift `ε^{j,n}_δ ∈ {0, 1}` from `Sp4.tex` lines 160 & 1851. -/
def parityEps (δ j n : ℤ) : ℕ := if Even (j - n - δ) then 0 else 1

/-- Definitional expansion of `parityEps`. -/
theorem parityEps_def (δ j n : ℤ) : parityEps δ j n = if Even (j - n - δ) then 0 else 1 := rfl

/-- Four-factor normalized long intertwining matrix entry `[A'(l)]^{j,n}_{m₁, m₂}`
(`Sp4.tex` eq. `(\ref{ASum})`). -/
def longIntertwiningEntry (δ : ℤ) (j : ℕ) (n m₁ m₂ : ℤ) (l₁ l₂ : ℂ) : ℂ :=
  normalizedT n m₂ ((l₂ + 1) / 2) *
    ∑ m₃ ∈ intWeightParityFinset j n δ,
      normalizedS j m₂ m₃ ((l₁ + l₂ + 1) / 2) *
        normalizedT n m₃ ((l₁ + 1) / 2) *
        normalizedS j m₃ m₁ ((l₁ - l₂ + 1) / 2)

/-- Definitional expansion of `longIntertwiningEntry`. -/
theorem longIntertwiningEntry_def (δ : ℤ) (j : ℕ) (n m₁ m₂ : ℤ) (l₁ l₂ : ℂ) :
    longIntertwiningEntry δ j n m₁ m₂ l₁ l₂ =
      normalizedT n m₂ ((l₂ + 1) / 2) *
        ∑ m₃ ∈ intWeightParityFinset j n δ,
          normalizedS j m₂ m₃ ((l₁ + l₂ + 1) / 2) *
            normalizedT n m₃ ((l₁ + 1) / 2) *
            normalizedS j m₃ m₁ ((l₁ - l₂ + 1) / 2) := rfl

/-- Bivariate formal Laurent series `ℂ⸨t₁⸩⸨t₂⸩ = LaurentSeries (LaurentSeries ℂ)`. -/
abbrev BivariateLaurentSeries : Type := LaurentSeries (LaurentSeries ℂ)

/-- Embedding of inner univariate `LaurentSeries ℂ` (in `t₁`) into `BivariateLaurentSeries`. -/
def liftLaurent₁ : LaurentSeries ℂ →+* BivariateLaurentSeries := HahnSeries.C

/-- Embedding of outer univariate `LaurentSeries ℂ` (in `t₂`) into `BivariateLaurentSeries`. -/
def liftLaurent₂ : LaurentSeries ℂ →+* BivariateLaurentSeries :=
  HahnSeries.mapRingHom (HahnSeries.C : ℂ →+* LaurentSeries ℂ)

/-- Embedding of scalar constants `ℂ` into `BivariateLaurentSeries`. -/
def constLaurent₂ : ℂ →+* BivariateLaurentSeries :=
  HahnSeries.C.comp (HahnSeries.C : ℂ →+* LaurentSeries ℂ)

private lemma liftLaurent₂_C (c : ℂ) : liftLaurent₂ (HahnSeries.C c) = constLaurent₂ c := by
  rw [liftLaurent₂, HahnSeries.mapRingHom_apply, HahnSeries.map_C]; rfl

private lemma liftLaurent₁_C (c : ℂ) : liftLaurent₁ (HahnSeries.C c) = constLaurent₂ c := rfl

private lemma constCoeff_liftLaurent₂_mul_liftLaurent₁ (g h : LaurentSeries ℂ) :
    ((liftLaurent₂ g * liftLaurent₁ h).coeff 0).coeff 0 = g.coeff 0 * h.coeff 0 := by
  rw [liftLaurent₁, mul_comm (liftLaurent₂ g), coeff_zero_C_mul, mul_comm, liftLaurent₂,
    HahnSeries.coeff_mapRingHom, coeff_zero_C_mul]

/-- Closed-form bivariate `${}_5F_4$` Laurent generating series `[A(l)]^{j,n}_{m₁, m₂}(t₁, t₂)` in
`LaurentSeries (LaurentSeries ℂ)` (`Sp4.tex` Theorem 1.1  and eq.
`(\ref{LongSp4R})`), with `t₁` as the inner variable (`liftLaurent₁`) and `t₂` as the outer
variable (`liftLaurent₂`). -/
def longGeneratingSeries (δ : ℤ) (j : ℕ) (n m₁ m₂ : ℤ) (l₁ l₂ : ℂ) :
    BivariateLaurentSeries :=
  let ε : ℕ := parityEps δ j n
  let εz : ℤ := (ε : ℤ)
  let c₀ : ℂ := ((-1 : ℂ) ^ n * (((2 * j)! : ℂ) ^ 2)) /
      (Complex.gammaPochhammer ((l₁ + 1) / 2) (((j : ℤ) + n - εz : ℤ) / 2 : ℂ) *
        Complex.gammaPochhammer ((l₁ + 1) / 2) (-(((j : ℤ) + n - εz : ℤ) / 2 : ℂ)) *
        Complex.gammaPochhammer ((l₁ - l₂ + 1) / 2) j *
        Complex.gammaPochhammer ((l₁ + l₂ + 1) / 2) j) *
      (1 / (intWeightNorm j m₁ * intWeightNorm j m₂)) *
      (Complex.gammaPochhammer ((l₁ - l₂) / 2) (((j : ℤ) + m₁ - εz : ℤ) / 2 : ℂ) *
        Complex.gammaPochhammer ((l₁ + l₂) / 2) (-(((j : ℤ) + m₂ - εz : ℤ) / 2 : ℂ)) /
        (Complex.gammaPochhammer ((l₂ + 1) / 2) (((m₂ - n : ℤ) : ℂ) / 2) *
          Complex.gammaPochhammer ((l₂ + 1) / 2) (-(((m₂ - n : ℤ) : ℂ) / 2)))) *
      (Complex.Gamma (((1 - εz + j - m₁ : ℤ) : ℂ) / 2) /
        Complex.Gamma (((1 - εz + j - m₂ : ℤ) : ℂ) / 2))
  let t1 : BivariateLaurentSeries := liftLaurent₁ (HahnSeries.single 1 1)
  let t2 : BivariateLaurentSeries := liftLaurent₂ (HahnSeries.single 1 1)
  constLaurent₂ c₀ *
    liftLaurent₁ ((PowerSeries.binomialSeries ℂ (((-1 + εz - j + m₁ : ℤ) : ℂ) / 2)).rescale
      (-1 : ℂ) : LaurentSeries ℂ) *
    liftLaurent₂ ((PowerSeries.binomialSeries ℂ (((-1 - εz + j - m₂ : ℤ) : ℂ) / 2)).rescale
      (-1 : ℂ) : LaurentSeries ℂ) *
    liftLaurent₂ (HahnSeries.single (εz - 2 * j) 1) *
    liftLaurent₁ (HahnSeries.single (-εz) 1) *
    liftLaurent₁ (hypergeom2F1PowerSeries (-(j : ℂ) + m₁) ((l₁ - l₂ - 2 * j - 1) / 2)
      (-((2 * j : ℕ) : ℂ)) : LaurentSeries ℂ) *
    liftLaurent₂ (hypergeom2F1PowerSeries (-(j : ℂ) - m₂) ((l₁ + l₂ - 2 * j - 1) / 2)
      (-((2 * j : ℕ) : ℂ)) : LaurentSeries ℂ) *
    Hypergeometric.terminatingGeneralized (j - ε)
      ![constLaurent₂ (-((j - ε : ℕ) : ℂ)), 1,
        constLaurent₂ (((-j + m₂ + 1 + εz : ℤ) : ℂ) / 2),
        constLaurent₂ (((-j - n + 1 + εz : ℤ) : ℂ) / 2 - l₁ / 2),
        constLaurent₂ (((-j - m₂ + εz : ℤ) : ℂ) / 2 + (l₁ + l₂) / 2)]
      ![constLaurent₂ (-((j - ε : ℕ) : ℂ)),
        constLaurent₂ (((-j + m₁ + 1 + εz : ℤ) : ℂ) / 2),
        constLaurent₂ (((-j - n + 1 + εz : ℤ) : ℂ) / 2 + l₁ / 2),
        constLaurent₂ (((-j - m₁ + εz : ℤ) : ℂ) / 2 - (l₁ - l₂) / 2 + 1)]
      ((t2 ^ 2 * (1 - t1)) / (t1 ^ 2 * (1 - t2)))

private theorem longGeneratingSeries_def (δ : ℤ) (j : ℕ) (n m₁ m₂ : ℤ) (l₁ l₂ : ℂ) :
    longGeneratingSeries δ j n m₁ m₂ l₁ l₂ =
      let ε : ℕ := parityEps δ j n; let εz : ℤ := (ε : ℤ)
      let c₀ : ℂ := ((-1 : ℂ) ^ n * (((2 * j)! : ℂ) ^ 2)) /
          (Complex.gammaPochhammer ((l₁ + 1) / 2) (((j : ℤ) + n - εz : ℤ) / 2 : ℂ) *
            Complex.gammaPochhammer ((l₁ + 1) / 2) (-(((j : ℤ) + n - εz : ℤ) / 2 : ℂ)) *
            Complex.gammaPochhammer ((l₁ - l₂ + 1) / 2) j *
            Complex.gammaPochhammer ((l₁ + l₂ + 1) / 2) j) *
          (1 / (intWeightNorm j m₁ * intWeightNorm j m₂)) *
          (Complex.gammaPochhammer ((l₁ - l₂) / 2) (((j : ℤ) + m₁ - εz : ℤ) / 2 : ℂ) *
            Complex.gammaPochhammer ((l₁ + l₂) / 2) (-(((j : ℤ) + m₂ - εz : ℤ) / 2 : ℂ)) /
            (Complex.gammaPochhammer ((l₂ + 1) / 2) (((m₂ - n : ℤ) : ℂ) / 2) *
              Complex.gammaPochhammer ((l₂ + 1) / 2) (-(((m₂ - n : ℤ) : ℂ) / 2)))) *
          (Complex.Gamma (((1 - εz + j - m₁ : ℤ) : ℂ) / 2) /
            Complex.Gamma (((1 - εz + j - m₂ : ℤ) : ℂ) / 2))
      let t1 := liftLaurent₁ (HahnSeries.single 1 1); let t2 := liftLaurent₂ (HahnSeries.single 1 1)
      constLaurent₂ c₀ *
        liftLaurent₁ ((PowerSeries.binomialSeries ℂ (((-1 + εz - j + m₁ : ℤ) : ℂ) / 2)).rescale
          (-1 : ℂ) : LaurentSeries ℂ) *
        liftLaurent₂ ((PowerSeries.binomialSeries ℂ (((-1 - εz + j - m₂ : ℤ) : ℂ) / 2)).rescale
          (-1 : ℂ) : LaurentSeries ℂ) *
        liftLaurent₂ (HahnSeries.single (εz - 2 * j) 1) * liftLaurent₁ (HahnSeries.single (-εz) 1) *
        liftLaurent₁ (hypergeom2F1PowerSeries (-(j : ℂ) + m₁) ((l₁ - l₂ - 2 * j - 1) / 2)
          (-((2 * j : ℕ) : ℂ)) : LaurentSeries ℂ) *
        liftLaurent₂ (hypergeom2F1PowerSeries (-(j : ℂ) - m₂) ((l₁ + l₂ - 2 * j - 1) / 2)
          (-((2 * j : ℕ) : ℂ)) : LaurentSeries ℂ) *
        Hypergeometric.terminatingGeneralized (j - ε)
          ![constLaurent₂ (-((j - ε : ℕ) : ℂ)), 1,
            constLaurent₂ (((-j + m₂ + 1 + εz : ℤ) : ℂ) / 2),
            constLaurent₂ (((-j - n + 1 + εz : ℤ) : ℂ) / 2 - l₁ / 2),
            constLaurent₂ (((-j - m₂ + εz : ℤ) : ℂ) / 2 + (l₁ + l₂) / 2)]
          ![constLaurent₂ (-((j - ε : ℕ) : ℂ)),
            constLaurent₂ (((-j + m₁ + 1 + εz : ℤ) : ℂ) / 2),
            constLaurent₂ (((-j - n + 1 + εz : ℤ) : ℂ) / 2 + l₁ / 2),
            constLaurent₂ (((-j - m₁ + εz : ℤ) : ℂ) / 2 - (l₁ - l₂) / 2 + 1)]
          ((t2 ^ 2 * (1 - t1)) / (t1 ^ 2 * (1 - t2))) := rfl

private lemma oneSubPow_one_eq_one_sub_X :
    ((PowerSeries.binomialSeries ℂ (1 : ℂ)).rescale (-1 : ℂ) : LaurentSeries ℂ) =
      1 - HahnSeries.single 1 1 := by
  have hps : (PowerSeries.binomialSeries ℂ (1 : ℂ)).rescale (-1 : ℂ) = 1 - PowerSeries.X := by
    ext k
    rw [PowerSeries.coeff_rescale, PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one,
      map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X]
    rcases k with _ | _ | k
    · simp
    · simp
    · rw [show (1 : ℂ) = ((1 : ℕ) : ℂ) by norm_num, Ring.choose_natCast,
        Nat.choose_eq_zero_of_lt (by omega)]; simp
  have hcast : ((1 - PowerSeries.X : PowerSeries ℂ) : LaurentSeries ℂ) =
      1 - HahnSeries.single 1 1 := by
    rw [map_sub, map_one, HahnSeries.ofPowerSeries_X]
  rw [hps, hcast]

private lemma oneSubPow_liftLaurent₁_add (a b : ℂ) :
    liftLaurent₁ ((PowerSeries.binomialSeries ℂ a).rescale (-1 : ℂ) : LaurentSeries ℂ) *
      liftLaurent₁ ((PowerSeries.binomialSeries ℂ b).rescale (-1 : ℂ) : LaurentSeries ℂ) =
    liftLaurent₁ ((PowerSeries.binomialSeries ℂ (a + b)).rescale (-1 : ℂ) : LaurentSeries ℂ) := by
  rw [← map_mul, ← map_mul (HahnSeries.ofPowerSeries ℤ ℂ), ← map_mul,
    ← PowerSeries.binomialSeries_add]

private lemma oneSubPow_liftLaurent₂_add (a b : ℂ) :
    liftLaurent₂ ((PowerSeries.binomialSeries ℂ a).rescale (-1 : ℂ) : LaurentSeries ℂ) *
      liftLaurent₂ ((PowerSeries.binomialSeries ℂ b).rescale (-1 : ℂ) : LaurentSeries ℂ) =
    liftLaurent₂ ((PowerSeries.binomialSeries ℂ (a + b)).rescale (-1 : ℂ) : LaurentSeries ℂ) := by
  rw [← map_mul, ← map_mul (HahnSeries.ofPowerSeries ℤ ℂ), ← map_mul,
    ← PowerSeries.binomialSeries_add]

private lemma single_liftLaurent₁_add (a b : ℤ) :
    liftLaurent₁ (HahnSeries.single a 1) * liftLaurent₁ (HahnSeries.single b 1) =
      liftLaurent₁ (HahnSeries.single (a + b) 1) := by
  rw [← map_mul, HahnSeries.single_mul_single, one_mul]
private lemma single_liftLaurent₂_add (a b : ℤ) :
    liftLaurent₂ (HahnSeries.single a 1) * liftLaurent₂ (HahnSeries.single b 1) =
      liftLaurent₂ (HahnSeries.single (a + b) 1) := by
  rw [← map_mul, HahnSeries.single_mul_single, one_mul]
private lemma t_var_div_eq_mul_oneSubPow :
    let t1 : BivariateLaurentSeries := liftLaurent₁ (HahnSeries.single 1 1)
    let t2 : BivariateLaurentSeries := liftLaurent₂ (HahnSeries.single 1 1)
    (t2 ^ 2 * (1 - t1)) / (t1 ^ 2 * (1 - t2)) =
      liftLaurent₂ (HahnSeries.single 2 1) *
        liftLaurent₁ ((PowerSeries.binomialSeries ℂ (1 : ℂ)).rescale (-1 : ℂ) : LaurentSeries ℂ) *
        liftLaurent₁ (HahnSeries.single (-2) 1) *
        liftLaurent₂ ((PowerSeries.binomialSeries ℂ (-1 : ℂ)).rescale (-1 : ℂ) :
          LaurentSeries ℂ) := by
  intro t1 t2
  have h1t : ∀ (f : LaurentSeries ℂ →+* BivariateLaurentSeries),
      1 - f (HahnSeries.single 1 1) =
        f ((PowerSeries.binomialSeries ℂ (1 : ℂ)).rescale (-1 : ℂ) : LaurentSeries ℂ) := fun f ↦ by
    rw [oneSubPow_one_eq_one_sub_X, map_sub, map_one f]
  have h1t2_inv :
      liftLaurent₂ ((PowerSeries.binomialSeries ℂ (1 : ℂ)).rescale (-1 : ℂ) : LaurentSeries ℂ) *
        liftLaurent₂ ((PowerSeries.binomialSeries ℂ (-1 : ℂ)).rescale (-1 : ℂ) :
          LaurentSeries ℂ) = 1 := by
    rw [oneSubPow_liftLaurent₂_add, add_neg_cancel, PowerSeries.binomialSeries_zero, map_one,
      map_one, map_one]
  have ht1_sq : t1 ^ 2 * liftLaurent₁ (HahnSeries.single (-2) 1) = 1 := by
    rw [sq, single_liftLaurent₁_add, single_liftLaurent₁_add, show (1 : ℤ) + 1 + (-2) = 0 by ring,
      HahnSeries.single_zero_one, map_one]
  have ht2_sq : t2 ^ 2 = liftLaurent₂ (HahnSeries.single 2 1) := by
    rw [sq, single_liftLaurent₂_add]; rfl
  have hden_inv : (t1 ^ 2 * (1 - t2))⁻¹ =
      liftLaurent₁ (HahnSeries.single (-2) 1) *
        liftLaurent₂ ((PowerSeries.binomialSeries ℂ (-1 : ℂ)).rescale (-1 : ℂ) :
          LaurentSeries ℂ) := by
    refine inv_eq_of_mul_eq_one_right ?_
    calc (t1 ^ 2 * (1 - t2)) * (liftLaurent₁ (HahnSeries.single (-2) 1) *
            liftLaurent₂ ((PowerSeries.binomialSeries ℂ (-1 : ℂ)).rescale (-1 : ℂ) :
              LaurentSeries ℂ))
        = (t1 ^ 2 * liftLaurent₁ (HahnSeries.single (-2) 1)) *
            (liftLaurent₂ ((PowerSeries.binomialSeries ℂ (1 : ℂ)).rescale (-1 : ℂ) :
                LaurentSeries ℂ) *
              liftLaurent₂ ((PowerSeries.binomialSeries ℂ (-1 : ℂ)).rescale (-1 : ℂ) :
                LaurentSeries ℂ)) := by
          rw [h1t liftLaurent₂]; ring
      _ = 1 := by rw [ht1_sq, h1t2_inv]; norm_num
  rw [div_eq_mul_inv, hden_inv, h1t liftLaurent₁, ht2_sq]; ring
private lemma parityEps_le {δ : ℤ} {j : ℕ} {n m : ℤ} (hm : m ∈ intWeightParityFinset j n δ) :
    parityEps δ j n ≤ j := by
  obtain ⟨hbd, hev⟩ := mem_intWeightParityFinset.mp hm
  rw [parityEps_def]; split_ifs with h
  · exact Nat.zero_le j
  · by_contra hj0; exact h (by
      rw [show (j : ℤ) - n - δ = -(n - m - δ) + 2 * ((j : ℤ) - δ) by omega]
      exact hev.neg.add (even_two_mul _))
private lemma intWeightParityFinset_sum_eq_range {δ : ℤ} {j : ℕ} {n : ℤ}
    (hε : parityEps δ j n ≤ j) (f : ℤ → BivariateLaurentSeries) :
    ∑ m₃ ∈ intWeightParityFinset j n δ, f m₃ =
      ∑ p ∈ range ((j - parityEps δ j n) + 1), f ((j : ℤ) - parityEps δ j n - 2 * (p : ℤ)) := by
  set ε : ℕ := parityEps δ j n
  have hε01 : ε = 0 ∨ ε = 1 := by dsimp only [ε]; rw [parityEps_def]; split_ifs <;> simp
  have hpar : Even ((j : ℤ) - ε - n - δ) := by
    dsimp only [ε]; rw [parityEps_def]; split_ifs with h
    · simpa using h
    · obtain ⟨r, hr⟩ := Int.not_even_iff_odd.mp h
      exact ⟨r, by simp only [Nat.cast_one]; omega⟩
  have hm_ev_of : ∀ x : ℤ, Even (n - x - δ) → Even ((j : ℤ) - ε - x) := fun x hx ↦ by
    rw [show (j : ℤ) - ε - x = ((j : ℤ) - ε - n - δ) + (n - x - δ) + 2 * δ by ring]
    exact (hpar.add hx).add (even_two_mul _)
  refine sum_bij (fun m₃ _ ↦ ((j - ε - m₃) / 2).toNat) ?_ ?_ ?_ ?_
  · intro m₃ hm₃; obtain ⟨hbd, hev⟩ := mem_intWeightParityFinset.mp hm₃
    obtain ⟨t, ht⟩ := hm_ev_of m₃ hev; rw [mem_range]; omega
  · intro a ha b hb heq
    obtain ⟨ha_bd, ha_ev⟩ := mem_intWeightParityFinset.mp ha; obtain ⟨ta, hta⟩ := hm_ev_of a ha_ev
    obtain ⟨hb_bd, hb_ev⟩ := mem_intWeightParityFinset.mp hb; obtain ⟨tb, htb⟩ := hm_ev_of b hb_ev
    omega
  · intro p hp
    have hp_le := Nat.lt_succ_iff.mp (mem_range.mp hp)
    refine ⟨(j : ℤ) - ε - 2 * p, mem_intWeightParityFinset.mpr ⟨⟨by omega, by omega⟩, ?_⟩, ?_⟩
    · rw [show n - ((j : ℤ) - ε - 2 * p) - δ = -((j : ℤ) - ε - n - δ) + 2 * p - 2 * δ by ring]
      exact (hpar.neg.add (even_two_mul _)).sub (even_two_mul _)
    · omega
  · intro m₃ hm₃
    obtain ⟨hbd, hev⟩ := mem_intWeightParityFinset.mp hm₃; obtain ⟨t, ht⟩ := hm_ev_of m₃ hev
    congr 1; omega
private lemma gamma_ne_zero_of_not_halfInt {w : ℂ} (hw : ∀ k : ℤ, 2 * w ≠ (k : ℂ)) :
    Complex.Gamma w ≠ 0 :=
  Complex.Gamma_ne_zero fun m hm ↦ hw (-2 * (m : ℤ)) (by push_cast; linear_combination 2 * hm)

private lemma ascPoch_not_halfInt_ne_zero {w : ℂ} (hw : ∀ k : ℤ, 2 * w ≠ (k : ℂ)) (n : ℕ) :
    (ascPochhammer ℂ n).eval w ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨r, _, hr⟩
  exact hw (-2 * (r : ℤ)) (by push_cast; linear_combination 2 * hr)

private lemma ascPochhammer_eval_constLaurent₂ (k : ℕ) (x : ℂ) :
    (ascPochhammer BivariateLaurentSeries k).eval (constLaurent₂ x) =
      constLaurent₂ ((ascPochhammer ℂ k).eval x) := by
  induction k with
  | zero => simp
  | succ k ih => simp [ascPochhammer_succ_eval, ih]

private lemma constLaurent₂_ne_zero {x : ℂ} (hx : x ≠ 0) : constLaurent₂ x ≠ 0 := fun h0 ↦
  hx (by
    simpa [constLaurent₂] using congrArg (fun s : BivariateLaurentSeries ↦ (s.coeff 0).coeff 0) h0)

private lemma gammaPochhammer_add_nat (a ν : ℂ) (p : ℕ)
    (hG : Complex.Gamma (a + ν) ≠ 0) :
    Complex.gammaPochhammer a (ν + (p : ℂ)) =
      Complex.gammaPochhammer a ν * (ascPochhammer ℂ p).eval (a + ν) := by
  rw [Complex.gammaPochhammer_add a ν p hG, Complex.gammaPochhammer_natCast _ p hG]

private lemma gammaPochhammer_sub_nat (a ν : ℂ) (p : ℕ)
    (hG1 : Complex.Gamma (a + ν - (p : ℂ)) ≠ 0) (hG2 : Complex.Gamma (a + ν) ≠ 0) :
    Complex.gammaPochhammer a (ν - (p : ℂ)) =
      Complex.gammaPochhammer a ν /
        ((-1 : ℂ) ^ p * (ascPochhammer ℂ p).eval (1 - a - ν)) := by
  have hG1' : Complex.Gamma (a + (ν - (p : ℂ))) ≠ 0 := by
    rwa [show a + (ν - (p : ℂ)) = a + ν - (p : ℂ) by ring]
  have hadd := Complex.gammaPochhammer_add a (ν - (p : ℂ)) (p : ℂ) hG1'
  rw [sub_add_cancel, Complex.gammaPochhammer_natCast _ p hG1',
    show a + (ν - (p : ℂ)) = 1 - (1 - a - ν) - (p : ℂ) by ring,
    Hypergeometric.ascPochhammer_eval_one_sub_sub_nat p (1 - a - ν)] at hadd
  have hne : (-1 : ℂ) ^ p * (ascPochhammer ℂ p).eval (1 - a - ν) ≠ 0 := fun h0 ↦ by
    have hmul : Complex.gammaPochhammer (a + (ν - (p : ℂ))) (p : ℂ) = 0 := by
      rw [Complex.gammaPochhammer_natCast _ p hG1',
        show a + (ν - (p : ℂ)) = 1 - (1 - a - ν) - (p : ℂ) by ring,
        Hypergeometric.ascPochhammer_eval_one_sub_sub_nat, h0]
    rw [Complex.gammaPochhammer_def, show a + (ν - (p : ℂ)) + (p : ℂ) = a + ν by ring] at hmul
    exact div_ne_zero hG2 hG1' hmul
  exact (eq_div_iff hne).mpr hadd.symm

private lemma gamma_halfInt_sub_nat (s : ℤ) (p : ℕ) :
    Complex.Gamma ((s : ℂ) + 1 / 2 - (p : ℂ)) =
      Complex.Gamma ((s : ℂ) + 1 / 2) /
        ((-1 : ℂ) ^ p * (ascPochhammer ℂ p).eval (1 - ((s : ℂ) + 1 / 2))) := by
  have hmul := gamma_mul_ascPochhammer_halfInt (s - (p : ℤ)) p
  rw [show (((p : ℤ) + (s - (p : ℤ)) : ℤ) : ℂ) + 1 / 2 = (s : ℂ) + 1 / 2 by push_cast; ring,
    show ((s - (p : ℤ) : ℤ) : ℂ) + 1 / 2 = 1 - (1 - ((s : ℂ) + 1 / 2)) - (p : ℂ) by
      push_cast; ring,
    Hypergeometric.ascPochhammer_eval_one_sub_sub_nat,
    show 1 - (1 - ((s : ℂ) + 1 / 2)) - (p : ℂ) = (s : ℂ) + 1 / 2 - (p : ℂ) by ring] at hmul
  have h1 : 1 - ((s : ℂ) + 1 / 2) = ((-s : ℤ) : ℂ) + 1 / 2 := by push_cast; ring
  have hne : (-1 : ℂ) ^ p * (ascPochhammer ℂ p).eval (1 - ((s : ℂ) + 1 / 2)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero p (by norm_num)) (h1 ▸ ascPoch_halfInt_ne_zero (-s) p)
  exact (eq_div_iff hne).mpr hmul

private lemma intWeightNorm_sq' {j : ℕ} {m : ℤ} (hm : -(j : ℤ) ≤ m ∧ m ≤ j) :
    intWeightNorm j m ^ 2 = (((j + m).toNat ! * (j - m).toNat ! : ℕ) : ℂ) := by
  rw [intWeightNorm_def]; simp only [hm, and_self, ↓reduceDIte, weightNorm_def, ← ofReal_pow]
  rw [Real.sq_sqrt (Nat.cast_nonneg _), ofReal_natCast,
    show 2 * j - (j - m).toNat = (j + m).toNat by omega]

private lemma pow_oneSubPow_liftLaurent₁ (a : ℂ) (p : ℕ) :
    liftLaurent₁ ((PowerSeries.binomialSeries ℂ a).rescale (-1 : ℂ) : LaurentSeries ℂ) ^ p =
      liftLaurent₁ ((PowerSeries.binomialSeries ℂ ((p : ℂ) * a)).rescale (-1 : ℂ) :
        LaurentSeries ℂ) := by
  induction p with
  | zero => simp
  | succ p ih => rw [pow_succ, ih, oneSubPow_liftLaurent₁_add, Nat.cast_succ, add_mul, one_mul]

private lemma pow_oneSubPow_liftLaurent₂ (a : ℂ) (p : ℕ) :
    liftLaurent₂ ((PowerSeries.binomialSeries ℂ a).rescale (-1 : ℂ) : LaurentSeries ℂ) ^ p =
      liftLaurent₂ ((PowerSeries.binomialSeries ℂ ((p : ℂ) * a)).rescale (-1 : ℂ) :
        LaurentSeries ℂ) := by
  induction p with
  | zero => simp
  | succ p ih => rw [pow_succ, ih, oneSubPow_liftLaurent₂_add, Nat.cast_succ, add_mul, one_mul]

private lemma pow_single_liftLaurent₁ (a : ℤ) (p : ℕ) :
    liftLaurent₁ (HahnSeries.single a 1) ^ p =
      liftLaurent₁ (HahnSeries.single ((p : ℤ) * a) 1) := by
  induction p with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul, HahnSeries.single_zero_one, map_one]
  | succ p ih => rw [pow_succ, ih, single_liftLaurent₁_add, Nat.cast_succ, add_mul, one_mul]

private lemma pow_single_liftLaurent₂ (a : ℤ) (p : ℕ) :
    liftLaurent₂ (HahnSeries.single a 1) ^ p =
      liftLaurent₂ (HahnSeries.single ((p : ℤ) * a) 1) := by
  induction p with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul, HahnSeries.single_zero_one, map_one]
  | succ p ih => rw [pow_succ, ih, single_liftLaurent₂_add, Nat.cast_succ, add_mul, one_mul]

private lemma coeff_zero_sum {ι K : Type*} [Ring K] (s : Finset ι) (f : ι → LaurentSeries K) :
    (∑ i ∈ s, f i).coeff 0 = ∑ i ∈ s, (f i).coeff 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [ha, ih]

private def cpreDenom (j : ℕ) (n m₁ m₂ : ℤ) (z₁ z₂ zl₂ : ℂ) : ℂ :=
  Real.pi * intWeightNorm j m₁ * intWeightNorm j m₂ *
    Complex.gammaPochhammer z₁ j * Complex.gammaPochhammer z₂ j *
    Complex.gammaPochhammer zl₂ (((m₂ - n : ℤ) : ℂ) / 2) *
    Complex.gammaPochhammer zl₂ (-(((m₂ - n : ℤ) : ℂ) / 2))

private def cpreGamma (j : ℕ) (n m₁ m₂ εz s₁₀ s₂ : ℤ) (l₁ l₂ zl₁ : ℂ) : ℂ :=
  Complex.Gamma ((s₁₀ : ℂ) + 1 / 2) * Complex.Gamma ((s₂ : ℂ) + 1 / 2) *
    Complex.gammaPochhammer ((l₁ - l₂) / 2) (((m₁ - j + εz : ℤ) : ℂ) / 2) *
    Complex.gammaPochhammer ((l₁ + l₂) / 2) (((j - εz - m₂ : ℤ) : ℂ) / 2) /
    (Complex.gammaPochhammer zl₁ (((j - εz - n : ℤ) : ℂ) / 2) *
      Complex.gammaPochhammer zl₁ (-(((j - εz - n : ℤ) : ℂ) / 2)))

private lemma longGeneratingSeries_term_coeff_eq
    {j p : ℕ} {n m₁ m₂ m₃ εz s₁₀ s₂ : ℤ}
    {l₁ l₂ z₁ z₂ zl₁ zl₂ a₁ a₂ a₃ b₁ b₂ b₃ : ℂ}
    (hfact_m₃ : (((j + m₃).toNat ! : ℂ) * ((j - m₃).toNat ! : ℂ)) /
      (intWeightNorm j m₃ * intWeightNorm j m₃) = 1)
    (hG1 : Complex.Gamma (((1 - m₃ - m₁ : ℤ) : ℂ) / 2) =
      Complex.Gamma ((s₁₀ : ℂ) + 1 / 2) * (ascPochhammer ℂ p).eval a₁)
    (hG2 : Complex.Gamma (((1 + m₂ + m₃ : ℤ) : ℂ) / 2) =
      Complex.Gamma ((s₂ : ℂ) + 1 / 2) / ((-1 : ℂ) ^ p * (ascPochhammer ℂ p).eval b₁))
    (hP_z1 : Complex.gammaPochhammer (z₁ - 1 / 2) (-(((m₃ - m₁ : ℤ) : ℂ) / 2)) =
      Complex.gammaPochhammer ((l₁ - l₂) / 2) (((m₁ - j + εz : ℤ) : ℂ) / 2) *
        (ascPochhammer ℂ p).eval a₂)
    (hP_z2 : Complex.gammaPochhammer (z₂ - 1 / 2) (-(((m₂ - m₃ : ℤ) : ℂ) / 2)) =
      Complex.gammaPochhammer ((l₁ + l₂) / 2) (((j - εz - m₂ : ℤ) : ℂ) / 2) /
        ((-1 : ℂ) ^ p * (ascPochhammer ℂ p).eval b₂))
    (hP_l1a : Complex.gammaPochhammer zl₁ (((m₃ - n : ℤ) : ℂ) / 2) =
      Complex.gammaPochhammer zl₁ (((j - εz - n : ℤ) : ℂ) / 2) /
        ((-1 : ℂ) ^ p * (ascPochhammer ℂ p).eval a₃))
    (hP_l1b : Complex.gammaPochhammer zl₁ (((-m₃ + n : ℤ) : ℂ) / 2) =
      Complex.gammaPochhammer zl₁ (-(((j - εz - n : ℤ) : ℂ) / 2)) *
        (ascPochhammer ℂ p).eval b₃)
    (hsign_m₃ : (-1 : ℂ) ^ (j - m₃).toNat * (-1 : ℂ) ^ (j + m₃).toNat = (-1 : ℂ) ^ (2 * j))
    (hIpow : I ^ (-n + m₃) * I ^ (-n + m₂) = I ^ ((j : ℤ) - εz - 2 * n + m₂) * (-1 : ℂ) ^ p) :
    ((((2 * j)! * (j - m₃).toNat ! : ℂ) /
        (intWeightNorm j m₂ * intWeightNorm j m₃ * (Real.sqrt Real.pi : ℂ)) *
        Complex.Gamma (((1 + m₂ + m₃ : ℤ) : ℂ) / 2) *
        (Complex.gammaPochhammer (z₂ - 1 / 2) (-(((m₂ - m₃ : ℤ) : ℂ) / 2)) /
          Complex.gammaPochhammer z₂ j) * (-1 : ℂ) ^ (j - m₃).toNat) *
      (I ^ (-n + m₃) / (Complex.gammaPochhammer zl₁ (((m₃ - n : ℤ) : ℂ) / 2) *
        Complex.gammaPochhammer zl₁ (((-m₃ + n : ℤ) : ℂ) / 2))) *
      (((2 * j)! * (j + m₃).toNat ! : ℂ) /
        (intWeightNorm j m₃ * intWeightNorm j m₁ * (Real.sqrt Real.pi : ℂ)) *
        Complex.Gamma (((1 - m₃ - m₁ : ℤ) : ℂ) / 2) *
        (Complex.gammaPochhammer (z₁ - 1 / 2) (-(((m₃ - m₁ : ℤ) : ℂ) / 2)) /
          Complex.gammaPochhammer z₁ j) * (-1 : ℂ) ^ (j + m₃).toNat) *
      (I ^ (-n + m₂) / (Complex.gammaPochhammer zl₂ (((m₂ - n : ℤ) : ℂ) / 2) *
        Complex.gammaPochhammer zl₂ (-(((m₂ - n : ℤ) : ℂ) / 2))))) =
    ((I ^ ((j : ℤ) - εz - 2 * n + m₂) * (-1 : ℂ) ^ (2 * j)) *
        (((2 * j)! : ℂ) ^ 2 / cpreDenom j n m₁ m₂ z₁ z₂ zl₂) *
        cpreGamma j n m₁ m₂ εz s₁₀ s₂ l₁ l₂ zl₁) *
      (((ascPochhammer ℂ p).eval a₁ * (ascPochhammer ℂ p).eval a₂ *
          (ascPochhammer ℂ p).eval a₃) /
        ((ascPochhammer ℂ p).eval b₁ * (ascPochhammer ℂ p).eval b₂ *
          (ascPochhammer ℂ p).eval b₃)) := by
  have hpi : (Real.sqrt Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ) = (Real.pi : ℂ) := by
    rw [← ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
  have hp_ne : (-1 : ℂ) ^ p ≠ 0 := pow_ne_zero p (by norm_num)
  have hdiv_recip : ∀ x y : ℂ, (1 : ℂ) / (x / y) = y / x := one_div_div
  rw [hG1, hG2, hP_z1, hP_z2, hP_l1a, hP_l1b]
  calc _ = ((I ^ (-n + m₃) * I ^ (-n + m₂)) *
            ((-1 : ℂ) ^ (j - m₃).toNat * (-1 : ℂ) ^ (j + m₃).toNat) *
            (((2 * j)! : ℂ) ^ 2 * (((j + m₃).toNat ! : ℂ) * ((j - m₃).toNat ! : ℂ) /
              (intWeightNorm j m₃ * intWeightNorm j m₃)) /
              (intWeightNorm j m₁ * intWeightNorm j m₂ *
                ((Real.sqrt Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ)) *
                Complex.gammaPochhammer z₁ j * Complex.gammaPochhammer z₂ j *
                Complex.gammaPochhammer zl₂ (((m₂ - n : ℤ) : ℂ) / 2) *
                Complex.gammaPochhammer zl₂ (-(((m₂ - n : ℤ) : ℂ) / 2)))) *
            cpreGamma j n m₁ m₂ εz s₁₀ s₂ l₁ l₂ zl₁) *
          (((-1 : ℂ) ^ p * ((ascPochhammer ℂ p).eval a₁ * (ascPochhammer ℂ p).eval a₂ *
              (ascPochhammer ℂ p).eval a₃)) /
            ((-1 : ℂ) ^ p * ((-1 : ℂ) ^ p * (ascPochhammer ℂ p).eval b₁ *
              (ascPochhammer ℂ p).eval b₂ * (ascPochhammer ℂ p).eval b₃))) := by
        dsimp only [cpreGamma]
        have h1 : (1 : ℂ) / (Complex.gammaPochhammer zl₁ (((j - εz - n : ℤ) : ℂ) / 2) /
            ((-1 : ℂ) ^ p * (ascPochhammer ℂ p).eval a₃)) =
            ((-1 : ℂ) ^ p * (ascPochhammer ℂ p).eval a₃) /
              Complex.gammaPochhammer zl₁ (((j - εz - n : ℤ) : ℂ) / 2) := hdiv_recip _ _
        rw [show I ^ (-n + m₃) / (Complex.gammaPochhammer zl₁ (((j - εz - n : ℤ) : ℂ) / 2) /
              ((-1 : ℂ) ^ p * (ascPochhammer ℂ p).eval a₃) *
              (Complex.gammaPochhammer zl₁ (-(((j - εz - n : ℤ) : ℂ) / 2)) *
                (ascPochhammer ℂ p).eval b₃)) =
            I ^ (-n + m₃) * ((1 : ℂ) / (Complex.gammaPochhammer zl₁ (((j - εz - n : ℤ) : ℂ) / 2) /
              ((-1 : ℂ) ^ p * (ascPochhammer ℂ p).eval a₃))) /
              (Complex.gammaPochhammer zl₁ (-(((j - εz - n : ℤ) : ℂ) / 2)) *
                (ascPochhammer ℂ p).eval b₃) by ring, h1]; ring
    _ = _ := by
        rw [mul_div_mul_left _ _ hp_ne, hfact_m₃, hpi, hIpow, hsign_m₃]
        have hden : intWeightNorm j m₁ * intWeightNorm j m₂ * (Real.pi : ℂ) *
            Complex.gammaPochhammer z₁ j * Complex.gammaPochhammer z₂ j *
            Complex.gammaPochhammer zl₂ (((m₂ - n : ℤ) : ℂ) / 2) *
            Complex.gammaPochhammer zl₂ (-(((m₂ - n : ℤ) : ℂ) / 2)) =
            cpreDenom j n m₁ m₂ z₁ z₂ zl₂ := by dsimp only [cpreDenom]; ring
        have h2 : ∀ X Y : ℂ, (X * (-1 : ℂ) ^ p) / ((-1 : ℂ) ^ p * Y) = X / Y := fun X Y ↦ by
          rw [mul_comm X, mul_div_mul_left _ _ hp_ne]
        rw [hden, show ((I ^ ((j : ℤ) - εz - 2 * n + m₂) * (-1 : ℂ) ^ p) * (-1 : ℂ) ^ (2 * j) *
              (((2 * j)! : ℂ) ^ 2 * 1 / cpreDenom j n m₁ m₂ z₁ z₂ zl₂) *
              cpreGamma j n m₁ m₂ εz s₁₀ s₂ l₁ l₂ zl₁) *
            (((ascPochhammer ℂ p).eval a₁ * (ascPochhammer ℂ p).eval a₂ *
                (ascPochhammer ℂ p).eval a₃) /
              ((-1 : ℂ) ^ p * (ascPochhammer ℂ p).eval b₁ *
                (ascPochhammer ℂ p).eval b₂ * (ascPochhammer ℂ p).eval b₃)) =
            ((I ^ ((j : ℤ) - εz - 2 * n + m₂) * (-1 : ℂ) ^ (2 * j)) *
              (((2 * j)! : ℂ) ^ 2 / cpreDenom j n m₁ m₂ z₁ z₂ zl₂) *
              cpreGamma j n m₁ m₂ εz s₁₀ s₂ l₁ l₂ zl₁) *
            ((((ascPochhammer ℂ p).eval a₁ * (ascPochhammer ℂ p).eval a₂ *
                (ascPochhammer ℂ p).eval a₃) * (-1 : ℂ) ^ p) /
              ((-1 : ℂ) ^ p * ((ascPochhammer ℂ p).eval b₁ * (ascPochhammer ℂ p).eval b₂ *
                (ascPochhammer ℂ p).eval b₃))) by ring, h2]

private lemma longGeneratingSeries_end_coeff_eq
    {j m : ℕ} {n m₁ m₂ εz s₁₀ t₂ : ℤ}
    {l₁ l₂ z₁ z₂ zl₁ zl₂ a₁ a₂ a₃ b₁ b₂ b₃ : ℂ}
    (hG12_ratio :
      (Complex.Gamma ((s₁₀ : ℂ) + 1 / 2) * (ascPochhammer ℂ m).eval a₁) *
          (Complex.Gamma (((j - εz + m₂) / 2 : ℤ) + 1 / 2) / (ascPochhammer ℂ m).eval b₁) =
        (-1 : ℂ) ^ (m : ℤ) * (-1 : ℂ) ^ (-t₂) * Real.pi *
          (Complex.Gamma (((1 - εz + j - m₁ : ℤ) : ℂ) / 2) /
            Complex.Gamma (((1 - εz + j - m₂ : ℤ) : ℂ) / 2)))
    (hP_z1m :
      Complex.gammaPochhammer ((l₁ - l₂) / 2) (((m₁ - j + εz : ℤ) : ℂ) / 2) *
          (ascPochhammer ℂ m).eval a₂ =
        Complex.gammaPochhammer ((l₁ - l₂) / 2) (((j : ℤ) + m₁ - εz : ℤ) / 2 : ℂ))
    (hP_z2m :
      Complex.gammaPochhammer ((l₁ + l₂) / 2) (((j - εz - m₂ : ℤ) : ℂ) / 2) /
          ((-1 : ℂ) ^ m * (ascPochhammer ℂ m).eval b₂) =
        Complex.gammaPochhammer ((l₁ + l₂) / 2) (-(((j : ℤ) + m₂ - εz : ℤ) / 2 : ℂ)))
    (hP_l1am :
      Complex.gammaPochhammer zl₁ (((j - εz - n : ℤ) : ℂ) / 2) /
          ((-1 : ℂ) ^ m * (ascPochhammer ℂ m).eval a₃) =
        Complex.gammaPochhammer zl₁ (-(((j : ℤ) + n - εz : ℤ) / 2 : ℂ)))
    (hP_l1bm :
      Complex.gammaPochhammer zl₁ (-(((j - εz - n : ℤ) : ℂ) / 2)) *
          (ascPochhammer ℂ m).eval b₃ =
        Complex.gammaPochhammer zl₁ (((j : ℤ) + n - εz : ℤ) / 2 : ℂ))
    (hI_fin :
      I ^ ((j : ℤ) - εz - 2 * n + m₂) * (-1 : ℂ) ^ (2 * j) *
          (-1 : ℂ) ^ (m : ℤ) * (-1 : ℂ) ^ (-t₂) = (-1 : ℂ) ^ n)
    (hz1_eq : z₁ = (l₁ - l₂ + 1) / 2) (hz2_eq : z₂ = (l₁ + l₂ + 1) / 2)
    (hzl1_eq : zl₁ = (l₁ + 1) / 2) (hzl2_eq : zl₂ = (l₂ + 1) / 2) :
    ((I ^ ((j : ℤ) - εz - 2 * n + m₂) * (-1 : ℂ) ^ (2 * j)) *
        (((2 * j)! : ℂ) ^ 2 / cpreDenom j n m₁ m₂ z₁ z₂ zl₂) *
        cpreGamma j n m₁ m₂ εz s₁₀ ((j - εz + m₂) / 2) l₁ l₂ zl₁) *
      (((ascPochhammer ℂ m).eval a₁ * (ascPochhammer ℂ m).eval a₂ *
          (ascPochhammer ℂ m).eval a₃) /
        ((ascPochhammer ℂ m).eval b₁ * (ascPochhammer ℂ m).eval b₂ *
          (ascPochhammer ℂ m).eval b₃)) =
    ((-1 : ℂ) ^ n * (((2 * j)! : ℂ) ^ 2)) /
      (Complex.gammaPochhammer ((l₁ + 1) / 2) (((j : ℤ) + n - εz : ℤ) / 2 : ℂ) *
        Complex.gammaPochhammer ((l₁ + 1) / 2) (-(((j : ℤ) + n - εz : ℤ) / 2 : ℂ)) *
        Complex.gammaPochhammer ((l₁ - l₂ + 1) / 2) j *
        Complex.gammaPochhammer ((l₁ + l₂ + 1) / 2) j) *
      (1 / (intWeightNorm j m₁ * intWeightNorm j m₂)) *
      (Complex.gammaPochhammer ((l₁ - l₂) / 2) (((j : ℤ) + m₁ - εz : ℤ) / 2 : ℂ) *
        Complex.gammaPochhammer ((l₁ + l₂) / 2) (-(((j : ℤ) + m₂ - εz : ℤ) / 2 : ℂ)) /
        (Complex.gammaPochhammer ((l₂ + 1) / 2) (((m₂ - n : ℤ) : ℂ) / 2) *
          Complex.gammaPochhammer ((l₂ + 1) / 2) (-(((m₂ - n : ℤ) : ℂ) / 2)))) *
      (Complex.Gamma (((1 - εz + j - m₁ : ℤ) : ℂ) / 2) /
        Complex.Gamma (((1 - εz + j - m₂ : ℤ) : ℂ) / 2)) := by
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hm_sign_ne : (-1 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  rw [show ((I ^ ((j : ℤ) - εz - 2 * n + m₂) * (-1 : ℂ) ^ (2 * j)) *
        (((2 * j)! : ℂ) ^ 2 / cpreDenom j n m₁ m₂ z₁ z₂ zl₂) *
        cpreGamma j n m₁ m₂ εz s₁₀ ((j - εz + m₂) / 2) l₁ l₂ zl₁) *
      (((ascPochhammer ℂ m).eval a₁ * (ascPochhammer ℂ m).eval a₂ *
          (ascPochhammer ℂ m).eval a₃) /
        ((ascPochhammer ℂ m).eval b₁ * (ascPochhammer ℂ m).eval b₂ *
          (ascPochhammer ℂ m).eval b₃)) =
      ((I ^ ((j : ℤ) - εz - 2 * n + m₂) * (-1 : ℂ) ^ (2 * j) *
          ((2 * j)! : ℂ) ^ 2 / cpreDenom j n m₁ m₂ z₁ z₂ zl₂) *
        ((Complex.Gamma ((s₁₀ : ℂ) + 1 / 2) * (ascPochhammer ℂ m).eval a₁) *
          (Complex.Gamma (((j - εz + m₂) / 2 : ℤ) + 1 / 2) / (ascPochhammer ℂ m).eval b₁)) *
        ((Complex.gammaPochhammer ((l₁ - l₂) / 2) (((m₁ - j + εz : ℤ) : ℂ) / 2) *
            (ascPochhammer ℂ m).eval a₂) *
          ((-1 : ℂ) ^ m * (Complex.gammaPochhammer ((l₁ + l₂) / 2)
            (((j - εz - m₂ : ℤ) : ℂ) / 2) / ((-1 : ℂ) ^ m * (ascPochhammer ℂ m).eval b₂))))) /
        (((-1 : ℂ) ^ m * (Complex.gammaPochhammer zl₁ (((j - εz - n : ℤ) : ℂ) / 2) /
            ((-1 : ℂ) ^ m * (ascPochhammer ℂ m).eval a₃))) *
          (Complex.gammaPochhammer zl₁ (-(((j - εz - n : ℤ) : ℂ) / 2)) *
            (ascPochhammer ℂ m).eval b₃)) by
        dsimp only [cpreGamma]
        have hsc : ∀ X Y : ℂ, (-1 : ℂ) ^ m * (X / ((-1 : ℂ) ^ m * Y)) = X / Y :=
          fun X Y ↦ by rw [← mul_div_assoc, mul_div_mul_left X Y hm_sign_ne]
        have hdiv_denom : ∀ A B C D : ℂ, A / ((B / C) * D) = (A * C) / (B * D) :=
          fun A B C D ↦ by rw [← div_div, div_div_eq_mul_div, div_div]
        simp only [hsc, hdiv_denom]; ring]
  calc _ = ((Real.pi * ((I ^ ((j : ℤ) - εz - 2 * n + m₂) * (-1 : ℂ) ^ (2 * j) *
              (-1 : ℂ) ^ (m : ℤ) * (-1 : ℂ) ^ (-t₂)) * (((2 * j)! : ℂ) ^ 2) *
            Complex.gammaPochhammer ((l₁ - l₂) / 2) (((j : ℤ) + m₁ - εz : ℤ) / 2 : ℂ) *
            Complex.gammaPochhammer ((l₁ + l₂) / 2) (-(((j : ℤ) + m₂ - εz : ℤ) / 2 : ℂ)) *
            Complex.Gamma (((1 - εz + j - m₁ : ℤ) : ℂ) / 2))) /
          (Real.pi * (intWeightNorm j m₁ * intWeightNorm j m₂ *
            Complex.gammaPochhammer ((l₁ - l₂ + 1) / 2) j *
            Complex.gammaPochhammer ((l₁ + l₂ + 1) / 2) j *
            Complex.gammaPochhammer ((l₂ + 1) / 2) (((m₂ - n : ℤ) : ℂ) / 2) *
            Complex.gammaPochhammer ((l₂ + 1) / 2) (-(((m₂ - n : ℤ) : ℂ) / 2)) *
            Complex.gammaPochhammer ((l₁ + 1) / 2) (-(((j : ℤ) + n - εz : ℤ) / 2 : ℂ)) *
            Complex.gammaPochhammer ((l₁ + 1) / 2) (((j : ℤ) + n - εz : ℤ) / 2 : ℂ) *
            Complex.Gamma (((1 - εz + j - m₂ : ℤ) : ℂ) / 2)))) := by
          rw [hG12_ratio, hP_z1m, hP_z2m, hP_l1am, hP_l1bm, hz1_eq, hz2_eq, hzl1_eq, hzl2_eq]
          have hc : ∀ P Q R S U V : ℂ,
              (P * Q * (R * ((-1 : ℂ) ^ m * S))) / (((-1 : ℂ) ^ m * U) * V) =
                (P * Q * (R * S)) / (U * V) := fun P Q R S U V ↦ by
            rw [show P * Q * (R * ((-1 : ℂ) ^ m * S)) = (-1 : ℂ) ^ m * (P * Q * (R * S)) by ring,
              mul_assoc ((-1 : ℂ) ^ m) U V, mul_div_mul_left _ _ hm_sign_ne]
          rw [hc]
          dsimp only [cpreDenom]
          simp only [div_eq_mul_inv, mul_inv]
          ring
      _ = _ := by rw [mul_div_mul_left _ _ hpi_ne, hI_fin]; ring
/-- **Bivariate `${}_5F_4$` generating-function identity** (`Sp4.tex` eq. `(\ref{ASum}) =
(\ref{LongSp4R})`, Theorem 1.1 algebraic/series core): for `m₁, m₂ ∈ intWeightParityFinset j n δ`
and generic `l₁, l₂ : ℂ` (`l₁, l₂, l₁ ± l₂ ∉ ℤ`), `longGeneratingSeries δ j n m₁ m₂ l₁ l₂`
equals the 4-factor product of `generatingG`, `normalizedT`, and `generatingH` in
`BivariateLaurentSeries`. -/
theorem longGeneratingSeries_eq_sum_generatingG_mul_T_mul_generatingH
    {δ : ℤ} {j : ℕ} {n m₁ m₂ : ℤ} {l₁ l₂ : ℂ}
    (hm₁ : m₁ ∈ intWeightParityFinset j n δ) (hm₂ : m₂ ∈ intWeightParityFinset j n δ)
    (hl₁ : ∀ k : ℤ, l₁ ≠ (k : ℂ)) (hl₂ : ∀ k : ℤ, l₂ ≠ (k : ℂ))
    (hsub : ∀ k : ℤ, l₁ - l₂ ≠ (k : ℂ)) (hadd : ∀ k : ℤ, l₁ + l₂ ≠ (k : ℂ)) :
    longGeneratingSeries δ j n m₁ m₂ l₁ l₂ =
      constLaurent₂ (normalizedT n m₂ ((l₂ + 1) / 2)) *
        ∑ m₃ ∈ intWeightParityFinset j n δ,
          liftLaurent₂ (generatingG j m₂ m₃ ((l₁ + l₂ + 1) / 2)) *
            constLaurent₂ (normalizedT n m₃ ((l₁ + 1) / 2)) *
            liftLaurent₁ (generatingH j m₃ m₁ ((l₁ - l₂ + 1) / 2)) := by
  obtain ⟨hm₁_bd, hm₁_ev⟩ := mem_intWeightParityFinset.mp hm₁
  obtain ⟨hm₂_bd, hm₂_ev⟩ := mem_intWeightParityFinset.mp hm₂
  set ε : ℕ := parityEps δ j n
  set εz : ℤ := (ε : ℤ)
  set m : ℕ := j - ε
  have hε_le : ε ≤ j := parityEps_le hm₁
  have hm_eq : (m : ℤ) = (j : ℤ) - εz := by dsimp only [m, εz]; omega
  have hpar : Even ((j : ℤ) - εz - n - δ) := by
    dsimp only [ε, εz]; rw [parityEps_def]; split_ifs with h
    · simpa using h
    · obtain ⟨r, hr⟩ := Int.not_even_iff_odd.mp h
      exact ⟨r, by simp only [Nat.cast_one]; omega⟩
  have hev_jm1 : Even ((j : ℤ) - εz - m₁) := by
    rw [show (j : ℤ) - εz - m₁ = ((j : ℤ) - εz - n - δ) + (n - m₁ - δ) + 2 * δ by ring]
    exact (hpar.add hm₁_ev).add (even_two_mul _)
  have hev_jm2 : Even ((j : ℤ) - εz - m₂) := by
    rw [show (j : ℤ) - εz - m₂ = ((j : ℤ) - εz - n - δ) + (n - m₂ - δ) + 2 * δ by ring]
    exact (hpar.add hm₂_ev).add (even_two_mul _)
  have hev_jm2p : Even ((j : ℤ) - εz + m₂) := by
    rw [show (j : ℤ) - εz + m₂ = ((j : ℤ) - εz - m₂) + 2 * m₂ by ring]
    exact hev_jm2.add (even_two_mul _)
  obtain ⟨s₁', hs₁'⟩ := hev_jm1
  obtain ⟨t₂, ht₂⟩ := hev_jm2
  obtain ⟨s₂, hs₂⟩ := hev_jm2p
  have hs2t2 : s₂ + t₂ = (m : ℤ) := by omega
  set s₁₀ : ℤ := (εz - j - m₁) / 2
  have hs₁₀ : εz - j - m₁ = 2 * s₁₀ := by omega
  have hs₂' : j - εz + m₂ = 2 * s₂ := by omega
  have hs₂_def : s₂ = (j - εz + m₂) / 2 := by omega
  set z₁ : ℂ := (l₁ - l₂ + 1) / 2
  set z₂ : ℂ := (l₁ + l₂ + 1) / 2
  set zl₁ : ℂ := (l₁ + 1) / 2
  set zl₂ : ℂ := (l₂ + 1) / 2
  have hz₁_nh : ∀ r : ℤ, ∀ k : ℤ, 2 * ((l₁ - l₂) / 2 + (r : ℂ) / 2) ≠ (k : ℂ) := fun r k hk ↦
    hsub (k - r) (by push_cast; linear_combination hk)
  have hz₂_nh : ∀ r : ℤ, ∀ k : ℤ, 2 * ((l₁ + l₂) / 2 + (r : ℂ) / 2) ≠ (k : ℂ) := fun r k hk ↦
    hadd (k - r) (by push_cast; linear_combination hk)
  have hzl₁_nh : ∀ r : ℤ, ∀ k : ℤ, 2 * (zl₁ + (r : ℂ) / 2) ≠ (k : ℂ) := fun r k hk ↦
    hl₁ (k - r - 1) (by dsimp only [zl₁] at hk; push_cast; linear_combination hk)
  have hzl₂_nh : ∀ r : ℤ, ∀ k : ℤ, 2 * (zl₂ + (r : ℂ) / 2) ≠ (k : ℂ) := fun r k hk ↦
    hl₂ (k - r - 1) (by dsimp only [zl₂] at hk; push_cast; linear_combination hk)
  let a₁ : ℂ := ((1 + εz - j - m₁ : ℤ) : ℂ) / 2
  let a₂ : ℂ := (((-j + εz + m₁ : ℤ) : ℂ) + l₁ - l₂) / 2
  let a₃ : ℂ := (((1 - j + εz + n : ℤ) : ℂ) - l₁) / 2
  let b₁ : ℂ := ((1 + εz - j - m₂ : ℤ) : ℂ) / 2
  let b₂ : ℂ := 1 - (((j - εz - m₂ : ℤ) : ℂ) + l₁ + l₂) / 2
  let b₃ : ℂ := (((1 + εz - j + n : ℤ) : ℂ) + l₁) / 2
  have ha₁_eq : a₁ = (s₁₀ : ℂ) + 1 / 2 := by
    have h2 : (1 + εz - j - m₁ : ℂ) = 2 * s₁₀ + 1 := by
      exact_mod_cast (by omega : 1 + εz - j - m₁ = 2 * s₁₀ + 1)
    dsimp only [a₁]; push_cast; linear_combination h2 / 2
  have ha₂_eq : a₂ = (l₁ - l₂) / 2 + ((m₁ - j + εz : ℤ) : ℂ) / 2 := by
    dsimp only [a₂]; push_cast; ring
  have ha₃_eq : a₃ = 1 - zl₁ - ((j - εz - n : ℤ) : ℂ) / 2 := by
    dsimp only [a₃, zl₁]; push_cast; ring
  have hb₁_eq : b₁ = 1 - ((s₂ : ℂ) + 1 / 2) := by
    have h2 : (1 + εz - j - m₂ : ℂ) = 1 - 2 * s₂ := by
      exact_mod_cast (by omega : 1 + εz - j - m₂ = 1 - 2 * s₂)
    dsimp only [b₁]; push_cast; linear_combination h2 / 2
  have hb₂_eq : b₂ = 1 - (l₁ + l₂) / 2 - ((j - εz - m₂ : ℤ) : ℂ) / 2 := by
    dsimp only [b₂]; push_cast; ring
  have hb₃_eq : b₃ = zl₁ + ((n - j + εz : ℤ) : ℂ) / 2 := by
    dsimp only [b₃, zl₁]; push_cast; ring
  have ha_c : ∀ p : ℕ,
      (ascPochhammer ℂ p).eval a₁ ≠ 0 ∧ (ascPochhammer ℂ p).eval a₂ ≠ 0 ∧
      (ascPochhammer ℂ p).eval a₃ ≠ 0 ∧ (ascPochhammer ℂ p).eval b₁ ≠ 0 ∧
      (ascPochhammer ℂ p).eval b₂ ≠ 0 ∧ (ascPochhammer ℂ p).eval b₃ ≠ 0 := fun p ↦ by
    refine ⟨ha₁_eq ▸ ascPoch_halfInt_ne_zero s₁₀ p,
      ha₂_eq ▸ ascPoch_not_halfInt_ne_zero (hz₁_nh (m₁ - j + εz)) p, ?_, ?_, ?_,
      hb₃_eq ▸ ascPoch_not_halfInt_ne_zero (hzl₁_nh (n - j + εz)) p⟩
    · rw [show a₃ = (-zl₁) + ((2 - (j - εz - n) : ℤ) : ℂ) / 2 by rw [ha₃_eq]; push_cast; ring]
      exact ascPoch_not_halfInt_ne_zero
        (fun k hk ↦ hzl₁_nh (-(2 - (j - εz - n))) (-k)
          (by push_cast at hk ⊢; linear_combination -hk)) p
    · rw [hb₁_eq, show 1 - ((s₂ : ℂ) + 1 / 2) = ((-s₂ : ℤ) : ℂ) + 1 / 2 by push_cast; ring]
      exact ascPoch_halfInt_ne_zero (-s₂) p
    · rw [show b₂ = (-((l₁ + l₂) / 2)) + ((2 - (j - εz - m₂) : ℤ) : ℂ) / 2 by
        rw [hb₂_eq]; push_cast; ring]
      exact ascPoch_not_halfInt_ne_zero
        (fun k hk ↦ hz₂_nh (-(2 - (j - εz - m₂))) (-k)
          (by push_cast at hk ⊢; linear_combination -hk)) p
  let t1 : BivariateLaurentSeries := liftLaurent₁ (HahnSeries.single 1 1)
  let t2 : BivariateLaurentSeries := liftLaurent₂ (HahnSeries.single 1 1)
  let w : BivariateLaurentSeries := liftLaurent₁ (HahnSeries.single 2 1) *
    liftLaurent₂ ((PowerSeries.binomialSeries ℂ (1 : ℂ)).rescale (-1 : ℂ) : LaurentSeries ℂ) *
    liftLaurent₂ (HahnSeries.single (-2) 1) *
    liftLaurent₁ ((PowerSeries.binomialSeries ℂ (-1 : ℂ)).rescale (-1 : ℂ) : LaurentSeries ℂ)
  have hmul_w : w * (liftLaurent₂ (HahnSeries.single 2 1) *
      liftLaurent₁ ((PowerSeries.binomialSeries ℂ (1 : ℂ)).rescale (-1 : ℂ) : LaurentSeries ℂ) *
      liftLaurent₁ (HahnSeries.single (-2) 1) *
      liftLaurent₂ ((PowerSeries.binomialSeries ℂ (-1 : ℂ)).rescale (-1 : ℂ) : LaurentSeries ℂ)) =
      1 := by
    dsimp only [w]
    calc _ = (liftLaurent₁ (HahnSeries.single 2 1) * liftLaurent₁ (HahnSeries.single (-2) 1)) *
            (liftLaurent₂ (HahnSeries.single (-2) 1) * liftLaurent₂ (HahnSeries.single 2 1)) *
            (liftLaurent₁ ((PowerSeries.binomialSeries ℂ (-1 : ℂ)).rescale (-1 : ℂ) :
                LaurentSeries ℂ) *
              liftLaurent₁ ((PowerSeries.binomialSeries ℂ (1 : ℂ)).rescale (-1 : ℂ) :
                LaurentSeries ℂ)) *
            (liftLaurent₂ ((PowerSeries.binomialSeries ℂ (1 : ℂ)).rescale (-1 : ℂ) :
                LaurentSeries ℂ) *
              liftLaurent₂ ((PowerSeries.binomialSeries ℂ (-1 : ℂ)).rescale (-1 : ℂ) :
                LaurentSeries ℂ)) := by ring
      _ = 1 := by
          rw [single_liftLaurent₁_add, single_liftLaurent₂_add, oneSubPow_liftLaurent₁_add,
            oneSubPow_liftLaurent₂_add]
          simp only [add_neg_cancel, neg_add_cancel, HahnSeries.single_zero_one,
            PowerSeries.binomialSeries_zero, map_one]; norm_num
  have hw_inv : w⁻¹ = (t2 ^ 2 * (1 - t1)) / (t1 ^ 2 * (1 - t2)) := by
    rw [t_var_div_eq_mul_oneSubPow]; exact inv_eq_of_mul_eq_one_right hmul_w
  have hw_ne : w ≠ 0 := fun h0 ↦ by
    have h1 : (0 : BivariateLaurentSeries) * _ = 1 := h0 ▸ hmul_w
    exact zero_ne_one ((zero_mul _).symm.trans h1)
  let F1 : BivariateLaurentSeries :=
    liftLaurent₁ (hypergeom2F1PowerSeries (-(j : ℂ) + m₁) ((l₁ - l₂ - 2 * j - 1) / 2)
      (-((2 * j : ℕ) : ℂ)) : LaurentSeries ℂ)
  let F2 : BivariateLaurentSeries :=
    liftLaurent₂ (hypergeom2F1PowerSeries (-(j : ℂ) - m₂) ((l₁ + l₂ - 2 * j - 1) / 2)
      (-((2 * j : ℕ) : ℂ)) : LaurentSeries ℂ)
  let P0 : BivariateLaurentSeries :=
    liftLaurent₁ ((PowerSeries.binomialSeries ℂ
        (((-1 + (j : ℤ) - εz + m₁ : ℤ) : ℂ) / 2)).rescale (-1 : ℂ) : LaurentSeries ℂ) *
      liftLaurent₂ ((PowerSeries.binomialSeries ℂ
          (((-1 - (j : ℤ) + εz - m₂ : ℤ) : ℂ) / 2)).rescale (-1 : ℂ) : LaurentSeries ℂ) *
      liftLaurent₁ (HahnSeries.single (-2 * (j : ℤ) + εz) 1) *
      liftLaurent₂ (HahnSeries.single (-εz) 1)
  let Cpre : ℂ := (I ^ ((j : ℤ) - εz - 2 * n + m₂) * (-1 : ℂ) ^ (2 * j)) *
    (((2 * j)! : ℂ) ^ 2 / cpreDenom j n m₁ m₂ z₁ z₂ zl₂) *
    cpreGamma j n m₁ m₂ εz s₁₀ s₂ l₁ l₂ zl₁
  have hs₁₀c : (εz : ℂ) - j - m₁ = 2 * s₁₀ := by exact_mod_cast hs₁₀
  have hs₂'c : (j : ℂ) - εz + m₂ = 2 * s₂ := by exact_mod_cast hs₂'
  have hterm : ∀ p ∈ range (m + 1),
      liftLaurent₂ (generatingG j m₂ ((j : ℤ) - εz - 2 * (p : ℤ)) z₂) *
        constLaurent₂ (normalizedT n ((j : ℤ) - εz - 2 * (p : ℤ)) zl₁) *
        liftLaurent₁ (generatingH j ((j : ℤ) - εz - 2 * (p : ℤ)) m₁ z₁) *
      constLaurent₂ (normalizedT n m₂ zl₂) =
      constLaurent₂ Cpre * P0 * F1 * F2 *
        (constLaurent₂ (((ascPochhammer ℂ p).eval a₁ * (ascPochhammer ℂ p).eval a₂ *
            (ascPochhammer ℂ p).eval a₃) /
          ((ascPochhammer ℂ p).eval b₁ * (ascPochhammer ℂ p).eval b₂ *
            (ascPochhammer ℂ p).eval b₃)) * w ^ p) := by
    intro p hp
    have hp_le : p ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hp)
    set m₃ : ℤ := (j : ℤ) - εz - 2 * (p : ℤ)
    have hm₃_bd : -(j : ℤ) ≤ m₃ ∧ m₃ ≤ j := ⟨by omega, by omega⟩
    have hfact_m₃ : (((j + m₃).toNat ! : ℂ) * ((j - m₃).toNat ! : ℂ)) /
        (intWeightNorm j m₃ * intWeightNorm j m₃) = 1 := by
      have hsq : intWeightNorm j m₃ * intWeightNorm j m₃ =
          (((j + m₃).toNat ! * (j - m₃).toNat ! : ℕ) : ℂ) := by
        rw [← sq, intWeightNorm_sq' hm₃_bd]
      rw [hsq, Nat.cast_mul]
      exact div_self (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
    have hG1 : Complex.Gamma (((1 - m₃ - m₁ : ℤ) : ℂ) / 2) =
        Complex.Gamma ((s₁₀ : ℂ) + 1 / 2) * (ascPochhammer ℂ p).eval a₁ := by
      rw [show (((1 - m₃ - m₁ : ℤ) : ℂ) / 2) = (((p : ℤ) + s₁₀ : ℤ) : ℂ) + 1 / 2 by
          dsimp only [m₃]; push_cast; linear_combination hs₁₀c / 2,
        ← gamma_mul_ascPochhammer_halfInt, ha₁_eq]
    have hG2 : Complex.Gamma (((1 + m₂ + m₃ : ℤ) : ℂ) / 2) =
        Complex.Gamma ((s₂ : ℂ) + 1 / 2) /
          ((-1 : ℂ) ^ p * (ascPochhammer ℂ p).eval b₁) := by
      rw [show (((1 + m₂ + m₃ : ℤ) : ℂ) / 2) = (s₂ : ℂ) + 1 / 2 - (p : ℂ) by
          dsimp only [m₃]; push_cast; linear_combination hs₂'c / 2,
        gamma_halfInt_sub_nat s₂ p, hb₁_eq]
    have hP_z1 : Complex.gammaPochhammer (z₁ - 1 / 2) (-(((m₃ - m₁ : ℤ) : ℂ) / 2)) =
        Complex.gammaPochhammer ((l₁ - l₂) / 2) (((m₁ - j + εz : ℤ) : ℂ) / 2) *
          (ascPochhammer ℂ p).eval a₂ := by
      rw [show z₁ - 1 / 2 = (l₁ - l₂) / 2 by dsimp only [z₁]; ring,
        show -(((m₃ - m₁ : ℤ) : ℂ) / 2) = (((m₁ - j + εz : ℤ) : ℂ) / 2) + (p : ℂ) by
          dsimp only [m₃]; push_cast; ring,
        gammaPochhammer_add_nat _ _ p (gamma_ne_zero_of_not_halfInt (hz₁_nh (m₁ - j + εz))),
        ha₂_eq]
    have hP_z2 : Complex.gammaPochhammer (z₂ - 1 / 2) (-(((m₂ - m₃ : ℤ) : ℂ) / 2)) =
        Complex.gammaPochhammer ((l₁ + l₂) / 2) (((j - εz - m₂ : ℤ) : ℂ) / 2) /
          ((-1 : ℂ) ^ p * (ascPochhammer ℂ p).eval b₂) := by
      have hne1 := gamma_ne_zero_of_not_halfInt (hz₂_nh (j - εz - m₂ - 2 * (p : ℤ)))
      have hne2 := gamma_ne_zero_of_not_halfInt (hz₂_nh (j - εz - m₂))
      rw [show z₂ - 1 / 2 = (l₁ + l₂) / 2 by dsimp only [z₂]; ring,
        show -(((m₂ - m₃ : ℤ) : ℂ) / 2) = (((j - εz - m₂ : ℤ) : ℂ) / 2) - (p : ℂ) by
          dsimp only [m₃]; push_cast; ring,
        gammaPochhammer_sub_nat _ _ p (by convert hne1 using 2; push_cast; ring) hne2, hb₂_eq]
    have hP_l1a : Complex.gammaPochhammer zl₁ (((m₃ - n : ℤ) : ℂ) / 2) =
        Complex.gammaPochhammer zl₁ (((j - εz - n : ℤ) : ℂ) / 2) /
          ((-1 : ℂ) ^ p * (ascPochhammer ℂ p).eval a₃) := by
      have hne1 := gamma_ne_zero_of_not_halfInt (hzl₁_nh (j - εz - n - 2 * (p : ℤ)))
      have hne2 := gamma_ne_zero_of_not_halfInt (hzl₁_nh (j - εz - n))
      rw [show (((m₃ - n : ℤ) : ℂ) / 2) = (((j - εz - n : ℤ) : ℂ) / 2) - (p : ℂ) by
          dsimp only [m₃]; push_cast; ring,
        gammaPochhammer_sub_nat _ _ p (by convert hne1 using 2; push_cast; ring) hne2, ha₃_eq]
    have hP_l1b : Complex.gammaPochhammer zl₁ (((-m₃ + n : ℤ) : ℂ) / 2) =
        Complex.gammaPochhammer zl₁ (-(((j - εz - n : ℤ) : ℂ) / 2)) *
          (ascPochhammer ℂ p).eval b₃ := by
      rw [show (((-m₃ + n : ℤ) : ℂ) / 2) = (((n - j + εz : ℤ) : ℂ) / 2) + (p : ℂ) by
          dsimp only [m₃]; push_cast; ring,
        gammaPochhammer_add_nat _ _ p (gamma_ne_zero_of_not_halfInt (hzl₁_nh (n - j + εz))),
        hb₃_eq, show (((n - j + εz : ℤ) : ℂ) / 2) = -(((j - εz - n : ℤ) : ℂ) / 2) by
          push_cast; ring]
    have hsign_m₃ : (-1 : ℂ) ^ (j - m₃).toNat * (-1 : ℂ) ^ (j + m₃).toNat =
        (-1 : ℂ) ^ (2 * j) := by
      rw [← pow_add, show (j - m₃).toNat + (j + m₃).toNat = 2 * j by omega]
    have hIpow : I ^ (-n + m₃) * I ^ (-n + m₂) =
        I ^ ((j : ℤ) - εz - 2 * n + m₂) * (-1 : ℂ) ^ p := by
      have hi2 : (I : ℂ) ^ (-2 : ℤ) = -1 := by norm_num
      rw [← zpow_add₀ I_ne_zero, show (-n + m₃) + (-n + m₂) = ((j : ℤ) - εz - 2 * n + m₂) +
          (-2) * (p : ℤ) by dsimp only [m₃]; ring,
        zpow_add₀ I_ne_zero, zpow_mul, hi2, zpow_natCast]
    have hpow_series :
        liftLaurent₂ ((PowerSeries.binomialSeries ℂ (-(((1 + m₂ + m₃ : ℤ) : ℂ) / 2))).rescale
            (-1 : ℂ) : LaurentSeries ℂ) *
          liftLaurent₂ (HahnSeries.single (-((j - m₃).toNat : ℤ)) 1) *
          (liftLaurent₁ ((PowerSeries.binomialSeries ℂ
              (-(((1 - m₃ - m₁ : ℤ) : ℂ) / 2))).rescale (-1 : ℂ) : LaurentSeries ℂ) *
            liftLaurent₁ (HahnSeries.single (-((j + m₃).toNat : ℤ)) 1)) =
        P0 * w ^ p := by
      have h1 : -(((1 - m₃ - m₁ : ℤ) : ℂ) / 2) =
          (((-1 + (j : ℤ) - εz + m₁ : ℤ) : ℂ) / 2) + (p : ℂ) * (-1 : ℂ) := by
        dsimp only [m₃]; push_cast; ring
      have h2 : -(((1 + m₂ + m₃ : ℤ) : ℂ) / 2) =
          (((-1 - (j : ℤ) + εz - m₂ : ℤ) : ℂ) / 2) + (p : ℂ) * (1 : ℂ) := by
        dsimp only [m₃]; push_cast; ring
      have h3 : -((j + m₃).toNat : ℤ) = (-2 * (j : ℤ) + εz) + (p : ℤ) * 2 := by omega
      have h4 : -((j - m₃).toNat : ℤ) = (-εz) + (p : ℤ) * (-2) := by omega
      rw [h1, h2, h3, h4, ← oneSubPow_liftLaurent₁_add, ← oneSubPow_liftLaurent₂_add,
        ← single_liftLaurent₁_add, ← single_liftLaurent₂_add, ← pow_oneSubPow_liftLaurent₁,
        ← pow_oneSubPow_liftLaurent₂, ← pow_single_liftLaurent₁, ← pow_single_liftLaurent₂]
      dsimp only [P0, w]; ring
    have hF1 : liftLaurent₁ (hypergeom2F1PowerSeries (-(j : ℂ) + m₁) (-1 - j + z₁)
        (-((2 * j : ℕ) : ℂ)) : LaurentSeries ℂ) = F1 := by
      rw [show -1 - (j : ℂ) + z₁ = (l₁ - l₂ - 2 * j - 1) / 2 by dsimp only [z₁]; ring]
    have hF2 : liftLaurent₂ (hypergeom2F1PowerSeries (-(j : ℂ) - m₂) (-1 - j + z₂)
        (-((2 * j : ℕ) : ℂ)) : LaurentSeries ℂ) = F2 := by
      rw [show -1 - (j : ℂ) + z₂ = (l₁ + l₂ - 2 * j - 1) / 2 by dsimp only [z₂]; ring]
    have hcoeff_eq := longGeneratingSeries_term_coeff_eq (zl₂ := zl₂) hfact_m₃ hG1 hG2
      hP_z1 hP_z2 hP_l1a hP_l1b hsign_m₃ hIpow
    rw [generatingG_def, generatingH_def, normalizedT_def, normalizedT_def,
      show ((-m₂ + n : ℤ) : ℂ) / 2 = -(((m₂ - n : ℤ) : ℂ) / 2) by push_cast; ring]
    calc _ = constLaurent₂ (
            (((2 * j)! * (j - m₃).toNat ! : ℂ) /
                (intWeightNorm j m₂ * intWeightNorm j m₃ * (Real.sqrt Real.pi : ℂ)) *
                Complex.Gamma (((1 + m₂ + m₃ : ℤ) : ℂ) / 2) *
                (Complex.gammaPochhammer (z₂ - 1 / 2) (-(((m₂ - m₃ : ℤ) : ℂ) / 2)) /
                  Complex.gammaPochhammer z₂ j) * (-1 : ℂ) ^ (j - m₃).toNat) *
              (I ^ (-n + m₃) / (Complex.gammaPochhammer zl₁ (((m₃ - n : ℤ) : ℂ) / 2) *
                Complex.gammaPochhammer zl₁ (((-m₃ + n : ℤ) : ℂ) / 2))) *
              (((2 * j)! * (j + m₃).toNat ! : ℂ) /
                (intWeightNorm j m₃ * intWeightNorm j m₁ * (Real.sqrt Real.pi : ℂ)) *
                Complex.Gamma (((1 - m₃ - m₁ : ℤ) : ℂ) / 2) *
                (Complex.gammaPochhammer (z₁ - 1 / 2) (-(((m₃ - m₁ : ℤ) : ℂ) / 2)) /
                  Complex.gammaPochhammer z₁ j) * (-1 : ℂ) ^ (j + m₃).toNat) *
              (I ^ (-n + m₂) / (Complex.gammaPochhammer zl₂ (((m₂ - n : ℤ) : ℂ) / 2) *
                Complex.gammaPochhammer zl₂ (-(((m₂ - n : ℤ) : ℂ) / 2))))) *
          (liftLaurent₂ ((PowerSeries.binomialSeries ℂ
              (-(((1 + m₂ + m₃ : ℤ) : ℂ) / 2))).rescale (-1 : ℂ) : LaurentSeries ℂ) *
            liftLaurent₂ (HahnSeries.single (-((j - m₃).toNat : ℤ)) 1) *
            (liftLaurent₁ ((PowerSeries.binomialSeries ℂ
                (-(((1 - m₃ - m₁ : ℤ) : ℂ) / 2))).rescale (-1 : ℂ) : LaurentSeries ℂ) *
              liftLaurent₁ (HahnSeries.single (-((j + m₃).toNat : ℤ)) 1))) * F1 * F2 := by
            simp only [map_mul, liftLaurent₂_C, liftLaurent₁_C, hF1, hF2]; ring
      _ = constLaurent₂ (Cpre * (((ascPochhammer ℂ p).eval a₁ * (ascPochhammer ℂ p).eval a₂ *
              (ascPochhammer ℂ p).eval a₃) /
            ((ascPochhammer ℂ p).eval b₁ * (ascPochhammer ℂ p).eval b₂ *
              (ascPochhammer ℂ p).eval b₃))) * (P0 * w ^ p) * F1 * F2 := by
            dsimp only [Cpre]; rw [hcoeff_eq, hpow_series]
      _ = _ := by rw [map_mul]; ring
  have hsum :
      constLaurent₂ (normalizedT n m₂ zl₂) *
        ∑ m₃ ∈ intWeightParityFinset j n δ,
          liftLaurent₂ (generatingG j m₂ m₃ z₂) * constLaurent₂ (normalizedT n m₃ zl₁) *
            liftLaurent₁ (generatingH j m₃ m₁ z₁) =
      constLaurent₂ Cpre * P0 * F1 * F2 *
        ∑ p ∈ range (m + 1),
          (((ascPochhammer BivariateLaurentSeries p).eval (constLaurent₂ a₁) *
              (ascPochhammer BivariateLaurentSeries p).eval (constLaurent₂ a₂) *
              (ascPochhammer BivariateLaurentSeries p).eval (constLaurent₂ a₃)) /
            ((ascPochhammer BivariateLaurentSeries p).eval (constLaurent₂ b₁) *
              (ascPochhammer BivariateLaurentSeries p).eval (constLaurent₂ b₂) *
              (ascPochhammer BivariateLaurentSeries p).eval (constLaurent₂ b₃))) * w ^ p := by
    rw [intWeightParityFinset_sum_eq_range hε_le, mul_sum, mul_sum]
    refine sum_congr rfl fun p hp ↦ ?_
    rw [mul_comm (constLaurent₂ (normalizedT n m₂ zl₂)), hterm p hp]
    simp only [ascPochhammer_eval_constLaurent₂, ← map_mul, ← map_div₀]
  obtain ⟨ha1m, ha2m, ha3m, hb1m, hb2m, hb3m⟩ := ha_c m
  have hrev := Hypergeometric.sum_range_pochhammer_three_three_eq_terminatingGeneralized
    m (constLaurent₂ a₁) (constLaurent₂ a₂) (constLaurent₂ a₃)
    (constLaurent₂ b₁) (constLaurent₂ b₂) (constLaurent₂ b₃) hw_ne
    (ascPochhammer_eval_constLaurent₂ m a₁ ▸ constLaurent₂_ne_zero ha1m)
    (ascPochhammer_eval_constLaurent₂ m a₂ ▸ constLaurent₂_ne_zero ha2m)
    (ascPochhammer_eval_constLaurent₂ m a₃ ▸ constLaurent₂_ne_zero ha3m)
    (ascPochhammer_eval_constLaurent₂ m b₁ ▸ constLaurent₂_ne_zero hb1m)
    (ascPochhammer_eval_constLaurent₂ m b₂ ▸ constLaurent₂_ne_zero hb2m)
    (ascPochhammer_eval_constLaurent₂ m b₃ ▸ constLaurent₂_ne_zero hb3m)
  rw [hsum, hrev, hw_inv]
  have hm_eqc : (m : ℂ) = (j : ℂ) - (εz : ℂ) := by exact_mod_cast hm_eq
  have hPW : P0 * w ^ m =
      liftLaurent₁ ((PowerSeries.binomialSeries ℂ (((-1 + εz - j + m₁ : ℤ) : ℂ) / 2)).rescale
          (-1 : ℂ) : LaurentSeries ℂ) *
        liftLaurent₂ ((PowerSeries.binomialSeries ℂ (((-1 - εz + j - m₂ : ℤ) : ℂ) / 2)).rescale
            (-1 : ℂ) : LaurentSeries ℂ) *
        liftLaurent₂ (HahnSeries.single (εz - 2 * j) 1) *
        liftLaurent₁ (HahnSeries.single (-εz) 1) := by
    dsimp only [P0, w]
    calc _ = (liftLaurent₁ ((PowerSeries.binomialSeries ℂ
                  (((-1 + (j : ℤ) - εz + m₁ : ℤ) : ℂ) / 2)).rescale (-1 : ℂ) :
                  LaurentSeries ℂ) *
              liftLaurent₁ ((PowerSeries.binomialSeries ℂ ((m : ℂ) * (-1))).rescale (-1 : ℂ) :
                  LaurentSeries ℂ)) *
            (liftLaurent₂ ((PowerSeries.binomialSeries ℂ
                  (((-1 - (j : ℤ) + εz - m₂ : ℤ) : ℂ) / 2)).rescale (-1 : ℂ) :
                  LaurentSeries ℂ) *
              liftLaurent₂ ((PowerSeries.binomialSeries ℂ ((m : ℂ) * 1)).rescale (-1 : ℂ) :
                  LaurentSeries ℂ)) *
            (liftLaurent₁ (HahnSeries.single (-2 * (j : ℤ) + εz) 1) *
              liftLaurent₁ (HahnSeries.single ((m : ℤ) * 2) 1)) *
            (liftLaurent₂ (HahnSeries.single (-εz) 1) *
              liftLaurent₂ (HahnSeries.single ((m : ℤ) * (-2)) 1)) := by
            rw [mul_pow, mul_pow, mul_pow, pow_oneSubPow_liftLaurent₁,
              pow_oneSubPow_liftLaurent₂, pow_single_liftLaurent₁, pow_single_liftLaurent₂]; ring
      _ = _ := by
            rw [oneSubPow_liftLaurent₁_add, oneSubPow_liftLaurent₂_add, single_liftLaurent₁_add,
              single_liftLaurent₂_add,
              show (((-1 + (j : ℤ) - εz + m₁ : ℤ) : ℂ) / 2) + (m : ℂ) * (-1) =
                (((-1 + εz - j + m₁ : ℤ) : ℂ) / 2) by rw [hm_eqc]; push_cast; ring,
              show (((-1 - (j : ℤ) + εz - m₂ : ℤ) : ℂ) / 2) + (m : ℂ) * 1 =
                (((-1 - εz + j - m₂ : ℤ) : ℂ) / 2) by rw [hm_eqc]; push_cast; ring,
              show -2 * (j : ℤ) + εz + (m : ℤ) * 2 = -εz by omega,
              show -εz + (m : ℤ) * (-2) = εz - 2 * (j : ℤ) by omega]
            ring
  have h1m_sub : ∀ x : ℂ, 1 - (m : BivariateLaurentSeries) - constLaurent₂ x =
      constLaurent₂ (1 - (m : ℂ) - x) := fun x ↦ by
    rw [← map_one constLaurent₂, ← map_natCast constLaurent₂, ← map_sub, ← map_sub]
  have hup_eq :
      ![-(m : BivariateLaurentSeries), 1, 1 - (m : BivariateLaurentSeries) - constLaurent₂ b₁,
          1 - (m : BivariateLaurentSeries) - constLaurent₂ b₂,
          1 - (m : BivariateLaurentSeries) - constLaurent₂ b₃] =
        ![constLaurent₂ (-((j - ε : ℕ) : ℂ)), 1,
          constLaurent₂ (((-j + m₂ + 1 + εz : ℤ) : ℂ) / 2),
          constLaurent₂ (((-j - n + 1 + εz : ℤ) : ℂ) / 2 - l₁ / 2),
          constLaurent₂ (((-j - m₂ + εz : ℤ) : ℂ) / 2 + (l₁ + l₂) / 2)] ∘
          ({ toFun := ![0, 1, 2, 4, 3], invFun := ![0, 1, 2, 4, 3],
             left_inv := fun i ↦ by fin_cases i <;> rfl,
             right_inv := fun i ↦ by fin_cases i <;> rfl } : Equiv.Perm (Fin 5)) := by
    funext i; fin_cases i
    · simp [m]
    · rfl
    · dsimp [b₁]; rw [h1m_sub]; congr 1; rw [hm_eqc]; push_cast; ring
    · dsimp [b₂]; rw [h1m_sub]; congr 1; rw [hm_eqc]; push_cast; ring
    · dsimp [b₃]; rw [h1m_sub]; congr 1; rw [hm_eqc]; push_cast; ring
  have hlo_eq :
      ![-(m : BivariateLaurentSeries), 1 - (m : BivariateLaurentSeries) - constLaurent₂ a₁,
          1 - (m : BivariateLaurentSeries) - constLaurent₂ a₂,
          1 - (m : BivariateLaurentSeries) - constLaurent₂ a₃] =
        ![constLaurent₂ (-((j - ε : ℕ) : ℂ)),
          constLaurent₂ (((-j + m₁ + 1 + εz : ℤ) : ℂ) / 2),
          constLaurent₂ (((-j - n + 1 + εz : ℤ) : ℂ) / 2 + l₁ / 2),
          constLaurent₂ (((-j - m₁ + εz : ℤ) : ℂ) / 2 - (l₁ - l₂) / 2 + 1)] ∘
          ({ toFun := ![0, 1, 3, 2], invFun := ![0, 1, 3, 2],
             left_inv := fun i ↦ by fin_cases i <;> rfl,
             right_inv := fun i ↦ by fin_cases i <;> rfl } : Equiv.Perm (Fin 4)) := by
    funext i; fin_cases i
    · simp [m]
    · dsimp [a₁]; rw [h1m_sub]; congr 1; rw [hm_eqc]; push_cast; ring
    · dsimp [a₂]; rw [h1m_sub]; congr 1; rw [hm_eqc]; push_cast; ring
    · dsimp [a₃]; rw [h1m_sub]; congr 1; rw [hm_eqc]; push_cast; ring
  have hGm1 : Complex.Gamma ((s₁₀ : ℂ) + 1 / 2) * (ascPochhammer ℂ m).eval a₁ =
      Complex.Gamma (((1 - εz + j - m₁ : ℤ) : ℂ) / 2) := by
    rw [ha₁_eq, gamma_mul_ascPochhammer_halfInt]; congr 1
    have h2 : (1 - εz + j - m₁ : ℂ) = 2 * ((m : ℤ) + s₁₀) + 1 := by
      exact_mod_cast (by omega : 1 - εz + j - m₁ = 2 * ((m : ℤ) + s₁₀) + 1)
    push_cast; linear_combination -h2 / 2
  have hGm2 : Complex.Gamma ((s₂ : ℂ) + 1 / 2) / ((-1 : ℂ) ^ m * (ascPochhammer ℂ m).eval b₁) =
      (-1 : ℂ) ^ (-t₂) * Real.pi / Complex.Gamma (((1 - εz + j - m₂ : ℤ) : ℂ) / 2) := by
    rw [hb₁_eq, ← gamma_halfInt_sub_nat s₂ m]
    have harg1 : (s₂ : ℂ) + 1 / 2 - (m : ℂ) = ((-t₂ : ℤ) : ℂ) + 1 / 2 := by
      have h2 : (s₂ - (m : ℤ) : ℂ) = -t₂ := by exact_mod_cast (by omega : s₂ - (m : ℤ) = -t₂)
      push_cast at h2 ⊢; linear_combination h2
    have harg2 : (((1 - εz + j - m₂ : ℤ) : ℂ) / 2) = 1 - (((-t₂ : ℤ) : ℂ) + 1 / 2) := by
      have h2 : (1 - εz + j - m₂ : ℂ) = 1 + 2 * t₂ := by
        exact_mod_cast (by omega : 1 - εz + j - m₂ = 1 + 2 * t₂)
      push_cast; linear_combination h2 / 2
    rw [harg1, harg2]
    have hne : Complex.Gamma (1 - (((-t₂ : ℤ) : ℂ) + 1 / 2)) ≠ 0 := by
      rw [show 1 - (((-t₂ : ℤ) : ℂ) + 1 / 2) = (t₂ : ℂ) + 1 / 2 by push_cast; ring]
      exact gamma_halfInt_ne_zero t₂
    exact eq_div_of_mul_eq hne (gamma_halfInt_refl (-t₂))
  have hm_sign_ne : (-1 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  have hG12_ratio :
      (Complex.Gamma ((s₁₀ : ℂ) + 1 / 2) * (ascPochhammer ℂ m).eval a₁) *
          (Complex.Gamma (((j - εz + m₂) / 2 : ℤ) + 1 / 2) / (ascPochhammer ℂ m).eval b₁) =
        (-1 : ℂ) ^ (m : ℤ) * (-1 : ℂ) ^ (-t₂) * Real.pi *
          (Complex.Gamma (((1 - εz + j - m₁ : ℤ) : ℂ) / 2) /
            Complex.Gamma (((1 - εz + j - m₂ : ℤ) : ℂ) / 2)) := by
    rw [← hs₂_def, hGm1, show Complex.Gamma ((s₂ : ℂ) + 1 / 2) / (ascPochhammer ℂ m).eval b₁ =
        (-1 : ℂ) ^ m * (Complex.Gamma ((s₂ : ℂ) + 1 / 2) /
          ((-1 : ℂ) ^ m * (ascPochhammer ℂ m).eval b₁)) by
        rw [← mul_div_assoc, mul_div_mul_left _ _ hm_sign_ne], hGm2, zpow_natCast]; ring
  have hP_z1m :
      Complex.gammaPochhammer ((l₁ - l₂) / 2) (((m₁ - j + εz : ℤ) : ℂ) / 2) *
          (ascPochhammer ℂ m).eval a₂ =
        Complex.gammaPochhammer ((l₁ - l₂) / 2) (((j : ℤ) + m₁ - εz : ℤ) / 2 : ℂ) := by
    rw [ha₂_eq, ← gammaPochhammer_add_nat _ _ m
      (gamma_ne_zero_of_not_halfInt (hz₁_nh (m₁ - j + εz)))]
    congr 1; rw [hm_eqc]; push_cast; ring
  have hP_z2m :
      Complex.gammaPochhammer ((l₁ + l₂) / 2) (((j - εz - m₂ : ℤ) : ℂ) / 2) /
          ((-1 : ℂ) ^ m * (ascPochhammer ℂ m).eval b₂) =
        Complex.gammaPochhammer ((l₁ + l₂) / 2) (-(((j : ℤ) + m₂ - εz : ℤ) / 2 : ℂ)) := by
    have hne1 := gamma_ne_zero_of_not_halfInt (hz₂_nh (j - εz - m₂ - 2 * (m : ℤ)))
    have hne2 := gamma_ne_zero_of_not_halfInt (hz₂_nh (j - εz - m₂))
    rw [hb₂_eq, ← gammaPochhammer_sub_nat _ _ m (by convert hne1 using 2; push_cast; ring) hne2]
    congr 1; rw [hm_eqc]; push_cast; ring
  have hP_l1am :
      Complex.gammaPochhammer zl₁ (((j - εz - n : ℤ) : ℂ) / 2) /
          ((-1 : ℂ) ^ m * (ascPochhammer ℂ m).eval a₃) =
        Complex.gammaPochhammer zl₁ (-(((j : ℤ) + n - εz : ℤ) / 2 : ℂ)) := by
    have hne1 := gamma_ne_zero_of_not_halfInt (hzl₁_nh (j - εz - n - 2 * (m : ℤ)))
    have hne2 := gamma_ne_zero_of_not_halfInt (hzl₁_nh (j - εz - n))
    rw [ha₃_eq, ← gammaPochhammer_sub_nat _ _ m (by convert hne1 using 2; push_cast; ring) hne2]
    congr 1; rw [hm_eqc]; push_cast; ring
  have hP_l1bm :
      Complex.gammaPochhammer zl₁ (-(((j - εz - n : ℤ) : ℂ) / 2)) *
          (ascPochhammer ℂ m).eval b₃ =
        Complex.gammaPochhammer zl₁ (((j : ℤ) + n - εz : ℤ) / 2 : ℂ) := by
    rw [show -(((j - εz - n : ℤ) : ℂ) / 2) = (((n - j + εz : ℤ) : ℂ) / 2) by push_cast; ring,
      hb₃_eq, ← gammaPochhammer_add_nat _ _ m
        (gamma_ne_zero_of_not_halfInt (hzl₁_nh (n - j + εz)))]
    congr 1; rw [hm_eqc]; push_cast; ring
  have hI_fin :
      I ^ ((j : ℤ) - εz - 2 * n + m₂) * (-1 : ℂ) ^ (2 * j) *
          (-1 : ℂ) ^ (m : ℤ) * (-1 : ℂ) ^ (-t₂) = (-1 : ℂ) ^ n := by
    have hi2 : (I : ℂ) ^ (2 : ℤ) = -1 := by norm_num
    have harg_I : ((j : ℤ) - εz - 2 * n + m₂) = 2 * (s₂ - n) := by omega
    rw [harg_I, zpow_mul, hi2, ← zpow_natCast (-1 : ℂ), ← zpow_add₀ (by norm_num),
      ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]
    have hexp : s₂ - n + ((2 * j : ℕ) : ℤ) + (m : ℤ) + (-t₂) =
        n + 2 * ((j : ℤ) + s₂ - n) := by omega
    rw [hexp, zpow_add₀ (by norm_num), zpow_mul]; norm_num
  have hc0 := longGeneratingSeries_end_coeff_eq hG12_ratio hP_z1m hP_z2m
    hP_l1am hP_l1bm hI_fin rfl rfl rfl rfl
  calc longGeneratingSeries δ j n m₁ m₂ l₁ l₂
      = constLaurent₂ (Cpre * (((ascPochhammer ℂ m).eval a₁ * (ascPochhammer ℂ m).eval a₂ *
            (ascPochhammer ℂ m).eval a₃) /
          ((ascPochhammer ℂ m).eval b₁ * (ascPochhammer ℂ m).eval b₂ *
            (ascPochhammer ℂ m).eval b₃))) * (P0 * w ^ m) * F1 * F2 *
          Hypergeometric.terminatingGeneralized m
            ![constLaurent₂ (-((j - ε : ℕ) : ℂ)), 1,
              constLaurent₂ (((-j + m₂ + 1 + εz : ℤ) : ℂ) / 2),
              constLaurent₂ (((-j - n + 1 + εz : ℤ) : ℂ) / 2 - l₁ / 2),
              constLaurent₂ (((-j - m₂ + εz : ℤ) : ℂ) / 2 + (l₁ + l₂) / 2)]
            ![constLaurent₂ (-((j - ε : ℕ) : ℂ)),
              constLaurent₂ (((-j + m₁ + 1 + εz : ℤ) : ℂ) / 2),
              constLaurent₂ (((-j - n + 1 + εz : ℤ) : ℂ) / 2 + l₁ / 2),
              constLaurent₂ (((-j - m₁ + εz : ℤ) : ℂ) / 2 - (l₁ - l₂) / 2 + 1)]
            w⁻¹ := by
          rw [longGeneratingSeries_def]
          dsimp only
          rw [← hw_inv, hPW]
          rw [show zl₁ = (l₁ + 1) / 2 from rfl, show εz = (parityEps δ j n : ℤ) from rfl] at hc0
          rw [show εz = (parityEps δ j n : ℤ) from rfl] at hs₂_def
          dsimp only [Cpre, z₁, z₂, zl₁, zl₂, F1, F2, m, ε, εz]
          rw [hs₂_def, ← hc0]; ring
    _ = _ := by
          have hconst_div : ∀ x y : ℂ, y ≠ 0 →
              constLaurent₂ (x / y) = constLaurent₂ x / constLaurent₂ y := fun x y hy ↦ by
            have hinv : constLaurent₂ y⁻¹ = (constLaurent₂ y)⁻¹ :=
              (inv_eq_of_mul_eq_one_right
                (by rw [← map_mul constLaurent₂ y y⁻¹, mul_inv_cancel₀ hy, map_one])).symm
            rw [div_eq_mul_inv, map_mul constLaurent₂ x y⁻¹, div_eq_mul_inv, hinv]
          rw [hup_eq, hlo_eq, Hypergeometric.terminatingGeneralized_comp_perm_upper,
            Hypergeometric.terminatingGeneralized_comp_perm_lower]
          have hmul3 : ∀ x y z : ℂ,
              constLaurent₂ x * constLaurent₂ y * constLaurent₂ z = constLaurent₂ (x * y * z) :=
            fun x y z ↦ by rw [← map_mul constLaurent₂ x y, ← map_mul constLaurent₂ (x * y) z]
          simp only [ascPochhammer_eval_constLaurent₂, hmul3]
          rw [← hw_inv, ← hconst_div _ _ (mul_ne_zero (mul_ne_zero hb1m hb2m) hb3m),
            map_mul]; ring
/-- **Constant-term theorem for the long intertwining operator** (`Sp4.tex` Theorem 1.1
): extracting the bivariate `[t₁⁰ t₂⁰]` constant Laurent coefficient of
`longGeneratingSeries δ j n m₁ m₂ l₁ l₂` yields `longIntertwiningEntry δ j n m₁ m₂ l₁ l₂`. -/
theorem constCoeff_longGeneratingSeries_eq
    {δ : ℤ} {j : ℕ} {n m₁ m₂ : ℤ} {l₁ l₂ : ℂ}
    (hm₁ : m₁ ∈ intWeightParityFinset j n δ) (hm₂ : m₂ ∈ intWeightParityFinset j n δ)
    (hl₁ : ∀ k : ℤ, l₁ ≠ (k : ℂ)) (hl₂ : ∀ k : ℤ, l₂ ≠ (k : ℂ))
    (hsub : ∀ k : ℤ, l₁ - l₂ ≠ (k : ℂ)) (hadd : ∀ k : ℤ, l₁ + l₂ ≠ (k : ℂ)) :
    ((longGeneratingSeries δ j n m₁ m₂ l₁ l₂).coeff 0).coeff 0 =
      longIntertwiningEntry δ j n m₁ m₂ l₁ l₂ := by
  rw [longGeneratingSeries_eq_sum_generatingG_mul_T_mul_generatingH hm₁ hm₂ hl₁ hl₂ hsub hadd,
    longIntertwiningEntry_def]
  have h0_const : ∀ (c : ℂ) (x : BivariateLaurentSeries),
      ((constLaurent₂ c * x).coeff 0).coeff 0 = c * (x.coeff 0).coeff 0 := fun c x ↦ by
    rw [constLaurent₂, RingHom.comp_apply, coeff_zero_C_mul, coeff_zero_C_mul]
  rw [h0_const, coeff_zero_sum, coeff_zero_sum]; congr 1
  refine sum_congr rfl fun m₃ hm₃ ↦ ?_
  obtain ⟨hm₁_bd, hm₁_ev⟩ := mem_intWeightParityFinset.mp hm₁
  obtain ⟨hm₂_bd, hm₂_ev⟩ := mem_intWeightParityFinset.mp hm₂
  obtain ⟨hm₃_bd, hm₃_ev⟩ := mem_intWeightParityFinset.mp hm₃
  have hev : ∀ x y : ℤ, Even (n - x - δ) → Even (n - y - δ) → Even (x + y) :=
    fun x y ⟨a, ha⟩ ⟨b, hb⟩ ↦ ⟨n - δ - a - b, by omega⟩
  have hsh : ∀ w : ℂ, (∀ k : ℤ, w ≠ (k : ℂ)) →
      (∀ k : ℤ, (w + 1) / 2 ≠ (k : ℂ)) ∧ (∀ k : ℤ, (w + 1) / 2 - 1 / 2 ≠ (k : ℂ)) :=
    fun w hw ↦ ⟨fun k hk ↦ hw (2 * k - 1) (by push_cast; linear_combination 2 * hk),
      fun k hk ↦ hw (2 * k) (by push_cast; linear_combination 2 * hk)⟩
  rw [show liftLaurent₂ (generatingG j m₂ m₃ ((l₁ + l₂ + 1) / 2)) *
        constLaurent₂ (normalizedT n m₃ ((l₁ + 1) / 2)) *
        liftLaurent₁ (generatingH j m₃ m₁ ((l₁ - l₂ + 1) / 2)) =
      constLaurent₂ (normalizedT n m₃ ((l₁ + 1) / 2)) *
        (liftLaurent₂ (generatingG j m₂ m₃ ((l₁ + l₂ + 1) / 2)) *
          liftLaurent₁ (generatingH j m₃ m₁ ((l₁ - l₂ + 1) / 2))) by ring,
    h0_const, constCoeff_liftLaurent₂_mul_liftLaurent₁,
    coeff_zero_generatingG hm₂_bd hm₃_bd (hev m₂ m₃ hm₂_ev hm₃_ev) (hsh _ hadd).1 (hsh _ hadd).2,
    coeff_zero_generatingH hm₃_bd hm₁_bd (hev m₃ m₁ hm₃_ev hm₁_ev)
      (hsh _ hsub).1 (hsh _ hsub).2]; ring
end LongIntertwining5F4
end Papers.arxiv_1909_01510

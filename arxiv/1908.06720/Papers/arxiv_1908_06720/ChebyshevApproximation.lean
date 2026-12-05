module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iordanis Kerenidis, Anupam Prakash, Dániel
   Szilágyi, "Quantum algorithms for Second-Order Cone Programming and Support Vector Machines",
   arXiv:1908.06720, https://arxiv.org/abs/1908.06720, DOI:
   https://doi.org/10.22331/q-2021-04-08-427. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Chebyshev Polynomial Approximations for Quantum Linear Algebra (Theorem 2)

Constructive Chebyshev polynomial approximations supporting Theorem 2 (`qlsa`, `main.tex:358-366`;
Chakraborty–Gilyén–Jeffery 2019, Gilyén–Su–Low–Wiebe 2019):

1. **Exact Chebyshev expansion & binomial tail truncation of `(1 - x²)^j`**:
   For `x ∈ [-1, 1]`, `(1 - x²)^j = 4⁻ʲ ∑_{k=0}^{2j} (-1)^{j+k} C(2j, k) T_{2k-2j}(x)`, and
   truncating to `|k - j| ≤ D` incurs error at most `2 exp(-D² / (4 j))` uniformly on `[-1, 1]`.
2. **Odd Chebyshev inversion polynomial (`invPoly M ε`)**:
   Degree `≤ 2 D + 1 = O(M log(M / ε))`, bounded by `1` on `[-1, 1]`, and approximating `x⁻¹` to
   additive error `ε / 2` on `1 / M ≤ |x| ≤ 1` after scaling by `invPolyScale M ε = 2 √K`.
3. **Uniform singular-value amplification polynomial (`ampPoly ζ ε`)**:
   Degree `≤ 2 D_amp + 1 = O(ζ log(ζ / ε))`, bounded by `1` on `[-1, 1]`, and approximating `ζ x`
   to additive error `ε / 2` on `|x| ≤ 1 / ζ` after scaling by
   `ampPolyScale ζ ε = O(√log(ζ log(1 / ε)))`.

## Main definitions

* `truncPowPoly`: Chebyshev-truncated polynomial approximating `(1 - x²)^j` with degree `≤ 2 D`.
* `invPoly`, `invPolyK`, `invPolyD`, `invPolyScale`: odd Chebyshev inversion polynomial.
* `ampPoly`, `ampPolyM`, `ampPolyP`, `ampPolyD`, `ampPolyScale`: uniform linear amplification
  polynomial.

## Main results

* `invPoly_natDegree_le`, `invPoly_abs_le_one`, `invPoly_approx_inv`.
* `ampPoly_natDegree_le`, `ampPoly_abs_le_one`, `ampPoly_approx_mul`.
-/

public section

namespace Papers.arxiv_1908_06720

open Polynomial

/-! ### Elementary Chebyshev and Exponential Helpers -/

private theorem bernoulli_sub {u : ℝ} (hu1 : u ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * u ≤ (1 - u) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [pow_succ]
    have hmul : (1 - (k : ℝ) * u) * (1 - u) ≤ (1 - u) ^ k * (1 - u) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    nlinarith [mul_nonneg (Nat.cast_nonneg k) (sq_nonneg u)]

private theorem exp_le_one_add_add_sq {u : ℝ} (hu : |u| ≤ 1) :
    Real.exp u ≤ 1 + u + u ^ 2 := by
  have hbound := Real.exp_bound (x := u) hu (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at hbound
  have hfac : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
  have hrem : |u| ^ 3 * ((3 + 1 : ℕ) / ((3 : ℕ).factorial * (3 : ℕ))) ≤ u ^ 2 / 2 := by
    rw [hfac]
    have hsq : |u| ^ 2 = u ^ 2 := sq_abs u
    have hcube : |u| ^ 3 ≤ |u| ^ 2 := by nlinarith [abs_nonneg u, sq_nonneg |u|]
    nlinarith [sq_nonneg u]
  have hle := (abs_le.mp hbound).2
  linarith

/-- Chebyshev polynomials of the first kind satisfy `|T_m(x)| ≤ 1` for all `x ∈ [-1, 1]`. -/
theorem abs_chebyshevT_le_one (m : ℤ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(Polynomial.Chebyshev.T ℝ m).eval x| ≤ 1 := by
  have hcos : Real.cos (Real.arccos x) = x := Real.cos_arccos hx.1 hx.2
  rw [← hcos, Polynomial.Chebyshev.T_real_cos]
  exact Real.abs_cos_le_one _

/-- Exact Chebyshev expansion of `(1 - x²)^j` on `[-1, 1]`. -/
private theorem one_sub_sq_pow_eq_chebyshev (j : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (1 - x ^ 2) ^ j =
      (4 : ℝ)⁻¹ ^ j *
        ∑ k ∈ Finset.range (2 * j + 1),
          (-1 : ℝ) ^ (j + k) * ((2 * j).choose k : ℝ) *
            (Polynomial.Chebyshev.T ℝ (2 * (k : ℤ) - 2 * (j : ℤ))).eval x := by
  set θ : ℝ := Real.arccos x
  have hcos : Real.cos θ = x := Real.cos_arccos hx.1 hx.2
  have hbase : ((1 - x ^ 2 : ℝ) : ℂ) =
      (-(4 : ℂ)⁻¹) * (Complex.exp ((θ : ℂ) * Complex.I) +
        (-Complex.exp (-((θ : ℂ) * Complex.I)))) ^ 2 := by
    rw [← hcos]
    have hcosC : Complex.cos (θ : ℂ) =
        (Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-((θ : ℂ) * Complex.I))) / 2 := by
      rw [Complex.cos]; ring_nf
    have hprod : Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-((θ : ℂ) * Complex.I)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    push_cast
    rw [hcosC]
    linear_combination -hprod
  have hpow : (((1 - x ^ 2) ^ j : ℝ) : ℂ) =
      (4 : ℂ)⁻¹ ^ j *
        ∑ k ∈ Finset.range (2 * j + 1),
          (-1 : ℂ) ^ (j + k) * ((2 * j).choose k : ℂ) *
            Complex.exp ((((2 * (k : ℤ) - 2 * (j : ℤ)) : ℝ) * θ : ℝ) * Complex.I) := by
    rw [Complex.ofReal_pow, hbase, mul_pow, show -(4 : ℂ)⁻¹ = (4 : ℂ)⁻¹ * (-1 : ℂ) by ring,
      mul_pow, ← pow_mul, add_pow, mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ 2 * j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hneg_pow : (-1 : ℂ) ^ (2 * j - k) = (-1 : ℂ) ^ k := by
      have hmul : (-1 : ℂ) ^ (2 * j - k) * (-1 : ℂ) ^ k = 1 := by
        rw [← pow_add, Nat.sub_add_cancel hk_le, pow_mul]
        norm_num
      have hsq : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      calc (-1 : ℂ) ^ (2 * j - k)
          = (-1 : ℂ) ^ (2 * j - k) * ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) := by rw [hsq, mul_one]
        _ = ((-1 : ℂ) ^ (2 * j - k) * (-1 : ℂ) ^ k) * (-1 : ℂ) ^ k := by ring
        _ = (-1 : ℂ) ^ k := by rw [hmul, one_mul]
    have hexp_mul :
        Complex.exp ((θ : ℂ) * Complex.I) ^ k *
          (-Complex.exp (-((θ : ℂ) * Complex.I))) ^ (2 * j - k) =
        (-1 : ℂ) ^ k *
          Complex.exp ((((2 * (k : ℤ) - 2 * (j : ℤ)) : ℝ) * θ : ℝ) * Complex.I) := by
      rw [show -Complex.exp (-((θ : ℂ) * Complex.I)) =
          (-1 : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)) by ring,
        mul_pow, hneg_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
      calc Complex.exp ((k : ℂ) * ((θ : ℂ) * Complex.I)) *
            ((-1 : ℂ) ^ k * Complex.exp (((2 * j - k : ℕ) : ℂ) * -((θ : ℂ) * Complex.I)))
          = (-1 : ℂ) ^ k *
              (Complex.exp ((k : ℂ) * ((θ : ℂ) * Complex.I)) *
                Complex.exp (((2 * j - k : ℕ) : ℂ) * -((θ : ℂ) * Complex.I))) := by ring
        _ = (-1 : ℂ) ^ k *
              Complex.exp ((k : ℂ) * ((θ : ℂ) * Complex.I) +
                ((2 * j - k : ℕ) : ℂ) * -((θ : ℂ) * Complex.I)) := by rw [← Complex.exp_add]
        _ = (-1 : ℂ) ^ k *
              Complex.exp ((((2 * (k : ℤ) - 2 * (j : ℤ)) : ℝ) * θ : ℝ) * Complex.I) := by
            congr 2
            have hcast : ((2 * j - k : ℕ) : ℂ) = 2 * (j : ℂ) - (k : ℂ) := by
              rw [Nat.cast_sub hk_le]; push_cast; ring
            rw [hcast]
            push_cast
            ring
    calc (-1 : ℂ) ^ j * (Complex.exp ((θ : ℂ) * Complex.I) ^ k *
            (-Complex.exp (-((θ : ℂ) * Complex.I))) ^ (2 * j - k) * ((2 * j).choose k : ℂ))
        = (-1 : ℂ) ^ j * ((-1 : ℂ) ^ k *
            Complex.exp ((((2 * (k : ℤ) - 2 * (j : ℤ)) : ℝ) * θ : ℝ) * Complex.I) *
            ((2 * j).choose k : ℂ)) := by rw [hexp_mul]
      _ = (-1 : ℂ) ^ (j + k) * ((2 * j).choose k : ℂ) *
            Complex.exp ((((2 * (k : ℤ) - 2 * (j : ℤ)) : ℝ) * θ : ℝ) * Complex.I) := by
          rw [pow_add]; ring
  have hre := congrArg Complex.re hpow
  simp only [Complex.ofReal_re] at hre
  rw [hre]
  have hfactor : ((4 : ℂ)⁻¹ ^ j : ℂ) = (((4 : ℝ)⁻¹ ^ j : ℝ) : ℂ) := by push_cast; rfl
  rw [hfactor, Complex.re_ofReal_mul, Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcoeff : ((-1 : ℂ) ^ (j + k) * ((2 * j).choose k : ℂ)) =
      (((-1 : ℝ) ^ (j + k) * ((2 * j).choose k : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  rw [hcoeff, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, ← hcos]
  have hcastZ :
      (((2 * (k : ℤ) - 2 * (j : ℤ) : ℤ) : ℝ)) = 2 * ((k : ℤ) : ℝ) - 2 * ((j : ℤ) : ℝ) := by
    push_cast; ring
  rw [← hcastZ, ← Polynomial.Chebyshev.T_real_cos]

/-- Elementary binomial Chernoff tail bound: for `j ≥ 1` and any `D : ℕ`,
`4⁻ʲ ∑_{|k - j| > D} C(2j, k) ≤ 2 exp(-D² / (4 j))`. -/
private theorem binomial_tail_le {j D : ℕ} (hj : 1 ≤ j) :
    (4 : ℝ)⁻¹ ^ j *
      ∑ k ∈ (Finset.range (2 * j + 1)).filter (fun k : ℕ ↦ D < ((k : ℤ) - (j : ℤ)).natAbs),
        ((2 * j).choose k : ℝ) ≤
      2 * Real.exp (-((D : ℝ) ^ 2) / (4 * (j : ℝ))) := by
  by_cases hDj : j ≤ D
  · have hempty :
        (Finset.range (2 * j + 1)).filter (fun k : ℕ ↦ D < ((k : ℤ) - (j : ℤ)).natAbs) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro k hk
      have hk_le : k ≤ 2 * j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      omega
    rw [hempty, Finset.sum_empty, mul_zero]
    positivity
  · have hD_lt : D < j := Nat.lt_of_not_ge hDj
    have hj_pos : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
    set t : ℝ := (D : ℝ) / (2 * (j : ℝ))
    set u : ℝ := t / 2
    have hu_nn : 0 ≤ u := by positivity
    have hu_le1 : u ≤ 1 := by
      have hDj_r : (D : ℝ) ≤ (j : ℝ) := by exact_mod_cast le_of_lt hD_lt
      dsimp only [u, t]
      rw [div_div, div_le_one (by positivity)]
      linarith
    have hcosh : (Real.exp u + Real.exp (-u)) / 2 ≤ Real.exp (u ^ 2) := by
      have h1 : Real.exp u ≤ 1 + u + u ^ 2 :=
        exp_le_one_add_add_sq (by rw [abs_of_nonneg hu_nn]; exact hu_le1)
      have h2 : Real.exp (-u) ≤ 1 + (-u) + (-u) ^ 2 :=
        exp_le_one_add_add_sq (by rw [abs_neg, abs_of_nonneg hu_nn]; exact hu_le1)
      have h3 : 1 + u ^ 2 ≤ Real.exp (u ^ 2) := by linarith [Real.add_one_le_exp (u ^ 2)]
      linarith
    have hmgf_pos : (4 : ℝ)⁻¹ ^ j *
        ∑ k ∈ Finset.range (2 * j + 1),
          ((2 * j).choose k : ℝ) * Real.exp (t * ((k : ℝ) - (j : ℝ))) ≤
        Real.exp ((j : ℝ) * t ^ 2 / 2) := by
      have hexp_eq :
          ((Real.exp u + Real.exp (-u)) / 2) ^ (2 * j) =
            (4 : ℝ)⁻¹ ^ j *
              ∑ k ∈ Finset.range (2 * j + 1),
                ((2 * j).choose k : ℝ) * Real.exp (t * ((k : ℝ) - (j : ℝ))) := by
        rw [div_pow, add_pow, show (2 : ℝ) ^ (2 * j) = (4 : ℝ) ^ j by
            rw [pow_mul]; norm_num,
          div_eq_inv_mul, ← inv_pow]
        congr 1
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_le : k ≤ 2 * j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_comm _ ((2 * j).choose k : ℝ),
          ← Real.exp_add]
        congr 2
        have hcast : ((2 * j - k : ℕ) : ℝ) = 2 * (j : ℝ) - (k : ℝ) := by
          rw [Nat.cast_sub hk_le]; push_cast; ring
        rw [hcast]
        dsimp only [u]
        ring
      rw [← hexp_eq]
      have hnn : 0 ≤ (Real.exp u + Real.exp (-u)) / 2 := by positivity
      calc ((Real.exp u + Real.exp (-u)) / 2) ^ (2 * j)
          ≤ (Real.exp (u ^ 2)) ^ (2 * j) := pow_le_pow_left₀ hnn hcosh (2 * j)
        _ = Real.exp (((2 * j : ℕ) : ℝ) * u ^ 2) := (Real.exp_nat_mul _ (2 * j)).symm
        _ = Real.exp ((j : ℝ) * t ^ 2 / 2) := by
            congr 1; push_cast; dsimp only [u]; ring
    have hmgf_neg : (4 : ℝ)⁻¹ ^ j *
        ∑ k ∈ Finset.range (2 * j + 1),
          ((2 * j).choose k : ℝ) * Real.exp (t * ((j : ℝ) - (k : ℝ))) ≤
        Real.exp ((j : ℝ) * t ^ 2 / 2) := by
      have hexp_eq :
          ((Real.exp (-u) + Real.exp u) / 2) ^ (2 * j) =
            (4 : ℝ)⁻¹ ^ j *
              ∑ k ∈ Finset.range (2 * j + 1),
                ((2 * j).choose k : ℝ) * Real.exp (t * ((j : ℝ) - (k : ℝ))) := by
        rw [div_pow, add_pow, show (2 : ℝ) ^ (2 * j) = (4 : ℝ) ^ j by
            rw [pow_mul]; norm_num,
          div_eq_inv_mul, ← inv_pow]
        congr 1
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_le : k ≤ 2 * j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_comm _ ((2 * j).choose k : ℝ),
          ← Real.exp_add]
        congr 2
        have hcast : ((2 * j - k : ℕ) : ℝ) = 2 * (j : ℝ) - (k : ℝ) := by
          rw [Nat.cast_sub hk_le]; push_cast; ring
        rw [hcast]
        dsimp only [u]
        ring
      rw [← hexp_eq, add_comm]
      have hnn : 0 ≤ (Real.exp u + Real.exp (-u)) / 2 := by positivity
      calc ((Real.exp u + Real.exp (-u)) / 2) ^ (2 * j)
          ≤ (Real.exp (u ^ 2)) ^ (2 * j) := pow_le_pow_left₀ hnn hcosh (2 * j)
        _ = Real.exp (((2 * j : ℕ) : ℝ) * u ^ 2) := (Real.exp_nat_mul _ (2 * j)).symm
        _ = Real.exp ((j : ℝ) * t ^ 2 / 2) := by
            congr 1; push_cast; dsimp only [u]; ring
    set S_up : Finset ℕ := (Finset.range (2 * j + 1)).filter (fun k ↦ j + D < k)
    set S_lo : Finset ℕ := (Finset.range (2 * j + 1)).filter (fun k ↦ k + D < j)
    have hsub :
        (Finset.range (2 * j + 1)).filter (fun k : ℕ ↦ D < ((k : ℤ) - (j : ℤ)).natAbs) ⊆
          S_up ∪ S_lo := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_union, S_up, S_lo] at hk ⊢
      rcases hk with ⟨hr, habs⟩
      by_cases hkj : j ≤ k
      · exact Or.inl ⟨hr, by omega⟩
      · exact Or.inr ⟨hr, by omega⟩
    have hdisj : Disjoint S_up S_lo :=
      Finset.disjoint_filter.mpr fun k _ h1 h2 ↦ by omega
    have hsum_split :
        ∑ k ∈ (Finset.range (2 * j + 1)).filter (fun k : ℕ ↦ D < ((k : ℤ) - (j : ℤ)).natAbs),
            ((2 * j).choose k : ℝ) ≤
          (∑ k ∈ S_up, ((2 * j).choose k : ℝ)) + (∑ k ∈ S_lo, ((2 * j).choose k : ℝ)) := by
      calc ∑ k ∈ (Finset.range (2 * j + 1)).filter (fun k : ℕ ↦ D < ((k : ℤ) - (j : ℤ)).natAbs),
              ((2 * j).choose k : ℝ)
          ≤ ∑ k ∈ S_up ∪ S_lo, ((2 * j).choose k : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.cast_nonneg _
        _ = (∑ k ∈ S_up, ((2 * j).choose k : ℝ)) + (∑ k ∈ S_lo, ((2 * j).choose k : ℝ)) :=
            Finset.sum_union hdisj
    have hbound_one : ∀ (S : Finset ℕ) (g : ℕ → ℝ),
        S ⊆ Finset.range (2 * j + 1) →
        (∀ k ∈ S, (D : ℝ) ≤ g k) →
        ((4 : ℝ)⁻¹ ^ j * ∑ k ∈ Finset.range (2 * j + 1),
          ((2 * j).choose k : ℝ) * Real.exp (t * g k) ≤ Real.exp ((j : ℝ) * t ^ 2 / 2)) →
        (4 : ℝ)⁻¹ ^ j * ∑ k ∈ S, ((2 * j).choose k : ℝ) ≤
          Real.exp (-((D : ℝ) ^ 2) / (4 * (j : ℝ))) := by
      intro S g hS hg hmgf
      have hmark : Real.exp (t * (D : ℝ)) * ((4 : ℝ)⁻¹ ^ j * ∑ k ∈ S, ((2 * j).choose k : ℝ)) ≤
          Real.exp ((j : ℝ) * t ^ 2 / 2) := by
        calc Real.exp (t * (D : ℝ)) * ((4 : ℝ)⁻¹ ^ j * ∑ k ∈ S, ((2 * j).choose k : ℝ))
            = (4 : ℝ)⁻¹ ^ j * ∑ k ∈ S, ((2 * j).choose k : ℝ) * Real.exp (t * (D : ℝ)) := by
              rw [← Finset.sum_mul]; ring
          _ ≤ (4 : ℝ)⁻¹ ^ j * ∑ k ∈ S, ((2 * j).choose k : ℝ) * Real.exp (t * g k) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ ?_) (by positivity)
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg _)
              exact mul_le_mul_of_nonneg_left (hg k hk) (by positivity)
          _ ≤ (4 : ℝ)⁻¹ ^ j * ∑ k ∈ Finset.range (2 * j + 1),
                ((2 * j).choose k : ℝ) * Real.exp (t * g k) :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg hS fun _ _ _ ↦ by positivity)
                (by positivity)
          _ ≤ Real.exp ((j : ℝ) * t ^ 2 / 2) := hmgf
      have hdiv := (le_div_iff₀' (Real.exp_pos (t * (D : ℝ)))).mpr hmark
      rw [← Real.exp_sub] at hdiv
      refine hdiv.trans (Real.exp_le_exp.mpr ?_)
      have hexp_alg : (j : ℝ) * t ^ 2 / 2 - t * (D : ℝ) = -3 * (D : ℝ) ^ 2 / (8 * (j : ℝ)) := by
        dsimp only [t]; field_simp; ring
      rw [hexp_alg]
      have hdiff : -((D : ℝ) ^ 2) / (4 * (j : ℝ)) - (-3 * (D : ℝ) ^ 2 / (8 * (j : ℝ))) =
          (D : ℝ) ^ 2 / (8 * (j : ℝ)) := by ring
      linarith [show (0 : ℝ) ≤ (D : ℝ) ^ 2 / (8 * (j : ℝ)) by positivity]
    have hup := hbound_one S_up (fun k ↦ (k : ℝ) - (j : ℝ)) (Finset.filter_subset _ _)
      (fun k hk ↦ by
        have hlt : j + D < k := (Finset.mem_filter.mp hk).2
        have hcast : (j : ℝ) + (D : ℝ) < (k : ℝ) := by exact_mod_cast hlt
        linarith)
      hmgf_pos
    have hlo := hbound_one S_lo (fun k ↦ (j : ℝ) - (k : ℝ)) (Finset.filter_subset _ _)
      (fun k hk ↦ by
        have hlt : k + D < j := (Finset.mem_filter.mp hk).2
        have hcast : (k : ℝ) + (D : ℝ) < (j : ℝ) := by exact_mod_cast hlt
        linarith)
      hmgf_neg
    have hmul := mul_le_mul_of_nonneg_left hsum_split (by positivity : (0 : ℝ) ≤ (4 : ℝ)⁻¹ ^ j)
    linarith

/-! ### Truncated Chebyshev Power Polynomial (`truncPowPoly`) -/

/-- Degree-`≤ 2 D` Chebyshev polynomial approximating `(1 - x²)^j` on `[-1, 1]`. -/
@[expose] noncomputable def truncPowPoly (j D : ℕ) : Polynomial ℝ :=
  ((4 : ℝ)⁻¹ ^ j) •
    ∑ k ∈ (Finset.range (2 * j + 1)).filter (fun k : ℕ ↦ ((k : ℤ) - (j : ℤ)).natAbs ≤ D),
      (((-1 : ℝ) ^ (j + k) * ((2 * j).choose k : ℝ)) •
        Polynomial.Chebyshev.T ℝ (2 * (k : ℤ) - 2 * (j : ℤ)))

theorem truncPowPoly_natDegree_le (j D : ℕ) : (truncPowPoly j D).natDegree ≤ 2 * D := by
  unfold truncPowPoly
  refine (Polynomial.natDegree_smul_le _ _).trans ?_
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun k hk ↦ ?_⟩
  have hle : ((k : ℤ) - (j : ℤ)).natAbs ≤ D := (Finset.mem_filter.mp hk).2
  refine (Polynomial.natDegree_smul_le _ _).trans ?_
  rw [Polynomial.Chebyshev.natDegree_T]
  have habs : (2 * (k : ℤ) - 2 * (j : ℤ)).natAbs = 2 * ((k : ℤ) - (j : ℤ)).natAbs := by omega
  omega

theorem truncPowPoly_approx (j D : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(1 - x ^ 2) ^ j - (truncPowPoly j D).eval x| ≤
      if j = 0 then 0 else 2 * Real.exp (-((D : ℝ) ^ 2) / (4 * (j : ℝ))) := by
  rw [one_sub_sq_pow_eq_chebyshev j hx]
  unfold truncPowPoly
  rw [Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
    ← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom]
  have hsum_eval :
      ∑ k ∈ (Finset.range (2 * j + 1)).filter (fun k : ℕ ↦ ((k : ℤ) - (j : ℤ)).natAbs ≤ D),
          (((-1 : ℝ) ^ (j + k) * ((2 * j).choose k : ℝ)) •
            Polynomial.Chebyshev.T ℝ (2 * (k : ℤ) - 2 * (j : ℤ))).eval x =
        ∑ k ∈ (Finset.range (2 * j + 1)).filter (fun k : ℕ ↦ ((k : ℤ) - (j : ℤ)).natAbs ≤ D),
          (-1 : ℝ) ^ (j + k) * ((2 * j).choose k : ℝ) *
            (Polynomial.Chebyshev.T ℝ (2 * (k : ℤ) - 2 * (j : ℤ))).eval x := by
    refine Finset.sum_congr rfl fun k _ ↦ by
      rw [Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C]
  rw [hsum_eval, ← mul_sub]
  have hsplit :
      (∑ k ∈ Finset.range (2 * j + 1),
          (-1 : ℝ) ^ (j + k) * ((2 * j).choose k : ℝ) *
            (Polynomial.Chebyshev.T ℝ (2 * (k : ℤ) - 2 * (j : ℤ))).eval x) -
      (∑ k ∈ (Finset.range (2 * j + 1)).filter (fun k : ℕ ↦ ((k : ℤ) - (j : ℤ)).natAbs ≤ D),
          (-1 : ℝ) ^ (j + k) * ((2 * j).choose k : ℝ) *
            (Polynomial.Chebyshev.T ℝ (2 * (k : ℤ) - 2 * (j : ℤ))).eval x) =
      ∑ k ∈ (Finset.range (2 * j + 1)).filter (fun k : ℕ ↦ D < ((k : ℤ) - (j : ℤ)).natAbs),
          (-1 : ℝ) ^ (j + k) * ((2 * j).choose k : ℝ) *
            (Polynomial.Chebyshev.T ℝ (2 * (k : ℤ) - 2 * (j : ℤ))).eval x := by
    have h := (Finset.sum_filter_add_sum_filter_not (Finset.range (2 * j + 1))
      (fun k : ℕ ↦ ((k : ℤ) - (j : ℤ)).natAbs ≤ D)
      (fun k : ℕ ↦ (-1 : ℝ) ^ (j + k) * ((2 * j).choose k : ℝ) *
        (Polynomial.Chebyshev.T ℝ (2 * (k : ℤ) - 2 * (j : ℤ))).eval x)).symm
    have hfilt :
        (Finset.range (2 * j + 1)).filter (fun k : ℕ ↦ ¬ ((k : ℤ) - (j : ℤ)).natAbs ≤ D) =
          (Finset.range (2 * j + 1)).filter (fun k : ℕ ↦ D < ((k : ℤ) - (j : ℤ)).natAbs) := by
      ext k; simp
    rw [hfilt] at h
    linarith
  rw [hsplit, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (4 : ℝ)⁻¹ ^ j)]
  have htri :
      |∑ k ∈ (Finset.range (2 * j + 1)).filter (fun k : ℕ ↦ D < ((k : ℤ) - (j : ℤ)).natAbs),
          (-1 : ℝ) ^ (j + k) * ((2 * j).choose k : ℝ) *
            (Polynomial.Chebyshev.T ℝ (2 * (k : ℤ) - 2 * (j : ℤ))).eval x| ≤
        ∑ k ∈ (Finset.range (2 * j + 1)).filter (fun k : ℕ ↦ D < ((k : ℤ) - (j : ℤ)).natAbs),
          ((2 * j).choose k : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Nat.cast_nonneg _)]
    calc ((2 * j).choose k : ℝ) * |(Polynomial.Chebyshev.T ℝ _).eval x|
        ≤ ((2 * j).choose k : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left (abs_chebyshevT_le_one _ hx) (Nat.cast_nonneg _)
      _ = ((2 * j).choose k : ℝ) := mul_one _
  split_ifs with hj0
  · subst hj0
    have hempty :
        (Finset.range (2 * 0 + 1)).filter
          (fun k : ℕ ↦ D < ((k : ℤ) - ((0 : ℕ) : ℤ)).natAbs) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro k hk
      have hk0 : k = 0 := by simpa using hk
      subst hk0; simp
    rw [hempty]; simp
  · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
    exact (mul_le_mul_of_nonneg_left htri (by positivity)).trans (binomial_tail_le hj1)

/-! ### Odd Chebyshev Inversion Polynomial (`invPoly`) -/

/-- Geometric-series cutoff `K = max 1 ⌈M² ln(4 M / ε)⌉₊` for `invPoly`. -/
@[expose] noncomputable def invPolyK (M ε : ℝ) : ℕ :=
  max 1 ⌈M ^ 2 * Real.log (4 * M / ε)⌉₊

/-- Chebyshev truncation degree parameter `D = ⌈√(4 K ln(8 K / ε))⌉₊` for `invPoly`. -/
@[expose] noncomputable def invPolyD (M ε : ℝ) : ℕ :=
  ⌈Real.sqrt (4 * (invPolyK M ε : ℝ) * Real.log (8 * (invPolyK M ε : ℝ) / ε))⌉₊

/-- Normalization scale `2 √K` of `invPoly M ε`. -/
@[expose] noncomputable def invPolyScale (M ε : ℝ) : ℝ :=
  2 * Real.sqrt (invPolyK M ε : ℝ)

/-- Odd Chebyshev polynomial approximating `(2 √K)⁻¹ x⁻¹` on `1 / M ≤ |x| ≤ 1` while staying
bounded by `1` on `[-1, 1]`. -/
@[expose] noncomputable def invPoly (M ε : ℝ) : Polynomial ℝ :=
  (invPolyScale M ε)⁻¹ •
    (Polynomial.X * ∑ j ∈ Finset.range (invPolyK M ε), truncPowPoly j (invPolyD M ε))

theorem invPolyK_pos (M ε : ℝ) : 0 < invPolyK M ε :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

theorem invPolyScale_pos (M ε : ℝ) : 0 < invPolyScale M ε := by
  unfold invPolyScale
  have hK : (0 : ℝ) < invPolyK M ε := Nat.cast_pos.mpr (invPolyK_pos M ε)
  positivity

theorem invPoly_natDegree_le (M ε : ℝ) : (invPoly M ε).natDegree ≤ 2 * invPolyD M ε + 1 := by
  unfold invPoly
  refine (Polynomial.natDegree_smul_le _ _).trans ?_
  refine (Polynomial.natDegree_mul_le).trans ?_
  rw [Polynomial.natDegree_X]
  have hsum : (∑ j ∈ Finset.range (invPolyK M ε), truncPowPoly j (invPolyD M ε)).natDegree ≤
      2 * invPolyD M ε := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    exact ⟨Nat.zero_le _, fun j _ ↦ truncPowPoly_natDegree_le j (invPolyD M ε)⟩
  omega

/-- Uniform error between the geometric partial sum `x ∑_{j<K} (1 - x²)^j` and its Chebyshev
truncation on `[-1, 1]`. -/
private theorem invPoly_trunc_err {M ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |x * (∑ j ∈ Finset.range (invPolyK M ε), (1 - x ^ 2) ^ j) -
        invPolyScale M ε * (invPoly M ε).eval x| ≤ ε / 4 := by
  set K := invPolyK M ε
  set D := invPolyD M ε
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (invPolyK_pos M ε)
  have hK1 : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr (invPolyK_pos M ε)
  have hscale_ne : invPolyScale M ε ≠ 0 := ne_of_gt (invPolyScale_pos M ε)
  have hval : invPolyScale M ε * (invPoly M ε).eval x =
      x * ∑ j ∈ Finset.range K, (truncPowPoly j D).eval x := by
    unfold invPoly
    rw [Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C, ← mul_assoc,
      mul_inv_cancel₀ hscale_ne, one_mul, Polynomial.eval_mul, Polynomial.eval_X,
      ← Polynomial.coe_evalRingHom, map_sum]
  rw [hval, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul]
  have hx_le : |x| ≤ 1 := abs_le.mpr hx
  have hlog_pos : 0 < Real.log (8 * (K : ℝ) / ε) := by
    apply Real.log_pos
    rw [one_lt_div hε]
    linarith
  have hD_sq : 4 * (K : ℝ) * Real.log (8 * (K : ℝ) / ε) ≤ (D : ℝ) ^ 2 := by
    have hD_ge : Real.sqrt (4 * (K : ℝ) * Real.log (8 * (K : ℝ) / ε)) ≤ (D : ℝ) := Nat.le_ceil _
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hD_ge 2
    rwa [Real.sq_sqrt (by positivity)] at hsq
  have hterm : ∀ j ∈ Finset.range K,
      |(1 - x ^ 2) ^ j - (truncPowPoly j D).eval x| ≤ ε / (4 * (K : ℝ)) := by
    intro j hj
    have hj_lt : j < K := Finset.mem_range.mp hj
    have happrox := truncPowPoly_approx j D hx
    split_ifs at happrox with hj0
    · exact happrox.trans (by positivity)
    · have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj0)
      have hj_le : (j : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_of_lt hj_lt
      have hexp : -((D : ℝ) ^ 2) / (4 * (j : ℝ)) ≤ -Real.log (8 * (K : ℝ) / ε) := by
        have h1 : Real.log (8 * (K : ℝ) / ε) ≤ (D : ℝ) ^ 2 / (4 * (K : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]; linarith
        have h2 : (D : ℝ) ^ 2 / (4 * (K : ℝ)) ≤ (D : ℝ) ^ 2 / (4 * (j : ℝ)) := by
          gcongr
        have hneg : -((D : ℝ) ^ 2) / (4 * (j : ℝ)) = -((D : ℝ) ^ 2 / (4 * (j : ℝ))) := by ring
        linarith
      calc |(1 - x ^ 2) ^ j - (truncPowPoly j D).eval x|
          ≤ 2 * Real.exp (-((D : ℝ) ^ 2) / (4 * (j : ℝ))) := happrox
        _ ≤ 2 * Real.exp (-Real.log (8 * (K : ℝ) / ε)) := by gcongr
        _ = 2 * (8 * (K : ℝ) / ε)⁻¹ := by
            rw [Real.exp_neg, Real.exp_log (by positivity)]
        _ = ε / (4 * (K : ℝ)) := by field_simp; ring
  calc |x| * |∑ j ∈ Finset.range K, ((1 - x ^ 2) ^ j - (truncPowPoly j D).eval x)|
      ≤ 1 * ∑ j ∈ Finset.range K, |(1 - x ^ 2) ^ j - (truncPowPoly j D).eval x| :=
        mul_le_mul hx_le (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) zero_le_one
    _ ≤ ∑ _j ∈ Finset.range K, (ε / (4 * (K : ℝ))) := by
        rw [one_mul]
        exact Finset.sum_le_sum hterm
    _ = (K : ℝ) * (ε / (4 * (K : ℝ))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = ε / 4 := by field_simp

/-- Boundedness of `invPoly M ε` everywhere on `[-1, 1]`: `|(invPoly M ε).eval x| ≤ 1`. -/
theorem invPoly_abs_le_one {M ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(invPoly M ε).eval x| ≤ 1 := by
  set K := invPolyK M ε
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (invPolyK_pos M ε)
  have hK1 : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr (invPolyK_pos M ε)
  have hsqK_ge1 : 1 ≤ Real.sqrt (K : ℝ) := by
    simpa [Real.sqrt_one] using Real.sqrt_le_sqrt hK1
  have h1mx2_nn : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have h1mx2_le : 1 - x ^ 2 ≤ 1 := by nlinarith [sq_nonneg x]
  have hPK : |x * ∑ j ∈ Finset.range K, (1 - x ^ 2) ^ j| ≤ Real.sqrt (K : ℝ) := by
    rw [abs_mul]
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range K, (1 - x ^ 2) ^ j :=
      Finset.sum_nonneg fun _ _ ↦ pow_nonneg h1mx2_nn _
    rw [abs_of_nonneg hsum_nn]
    by_cases hsmall : |x| ≤ (Real.sqrt (K : ℝ))⁻¹
    · have hsum_le : ∑ j ∈ Finset.range K, (1 - x ^ 2) ^ j ≤ (K : ℝ) := by
        calc ∑ j ∈ Finset.range K, (1 - x ^ 2) ^ j
            ≤ ∑ _j ∈ Finset.range K, (1 : ℝ) :=
              Finset.sum_le_sum fun j _ ↦ pow_le_one₀ h1mx2_nn h1mx2_le
          _ = (K : ℝ) := by simp
      calc |x| * ∑ j ∈ Finset.range K, (1 - x ^ 2) ^ j
          ≤ (Real.sqrt (K : ℝ))⁻¹ * (K : ℝ) := mul_le_mul hsmall hsum_le hsum_nn (by positivity)
        _ = Real.sqrt (K : ℝ) := by
            have hsq : Real.sqrt (K : ℝ) * Real.sqrt (K : ℝ) = (K : ℝ) :=
              Real.mul_self_sqrt (le_of_lt hK_pos)
            field_simp [ne_of_gt (Real.sqrt_pos.mpr hK_pos)]; linarith
    · have hbig : (Real.sqrt (K : ℝ))⁻¹ < |x| := lt_of_not_ge hsmall
      have hx_pos : 0 < |x| := lt_trans (by positivity) hbig
      have hgeom : x ^ 2 * ∑ j ∈ Finset.range K, (1 - x ^ 2) ^ j = 1 - (1 - x ^ 2) ^ K := by
        have h := mul_geom_sum (1 - x ^ 2) K
        have hsub : 1 - x ^ 2 - 1 = -(x ^ 2) := by ring
        rw [hsub] at h
        linarith
      have hgeom_le : x ^ 2 * ∑ j ∈ Finset.range K, (1 - x ^ 2) ^ j ≤ 1 := by
        rw [hgeom]; linarith [pow_nonneg h1mx2_nn K]
      have hmul : |x| * (|x| * ∑ j ∈ Finset.range K, (1 - x ^ 2) ^ j) ≤ 1 := by
        have hsq : |x| * (|x| * ∑ j ∈ Finset.range K, (1 - x ^ 2) ^ j) =
            x ^ 2 * ∑ j ∈ Finset.range K, (1 - x ^ 2) ^ j := by
          rw [← mul_assoc, ← sq, sq_abs]
        linarith
      have hle_inv : |x| * ∑ j ∈ Finset.range K, (1 - x ^ 2) ^ j ≤ |x|⁻¹ := by
        rw [← one_div, le_div_iff₀ hx_pos, mul_comm]; exact hmul
      have hinv_le : |x|⁻¹ ≤ Real.sqrt (K : ℝ) := by
        have h1 := inv_anti₀ (by positivity) (le_of_lt hbig)
        rwa [inv_inv] at h1
      exact hle_inv.trans hinv_le
  have herr := invPoly_trunc_err (M := M) hε hε1 hx
  have hS : invPolyScale M ε = 2 * Real.sqrt (K : ℝ) := rfl
  have hscaled : |invPolyScale M ε * (invPoly M ε).eval x| ≤ invPolyScale M ε := by
    have htri := abs_sub_abs_le_abs_sub
      (invPolyScale M ε * (invPoly M ε).eval x)
      (x * ∑ j ∈ Finset.range K, (1 - x ^ 2) ^ j)
    rw [abs_sub_comm] at htri
    linarith [hS, hPK, herr, htri, hsqK_ge1]
  rw [abs_mul, abs_of_pos (invPolyScale_pos M ε)] at hscaled
  exact (mul_le_iff_le_one_right (invPolyScale_pos M ε)).mp hscaled

/-- Pointwise accuracy of `invPoly M ε` on `1 / M ≤ |x| ≤ 1`:
`|invPolyScale M ε * (invPoly M ε).eval x - x⁻¹| ≤ ε / 2`. -/
theorem invPoly_approx_inv {M ε : ℝ} (hM : 1 ≤ M) (hε : 0 < ε) (hε1 : ε ≤ 1)
    {x : ℝ} (hlo : 1 / M ≤ |x|) (hhi : |x| ≤ 1) :
    |invPolyScale M ε * (invPoly M ε).eval x - x⁻¹| ≤ ε / 2 := by
  set K := invPolyK M ε
  have hx : x ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hhi
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hx_pos : 0 < |x| := lt_of_lt_of_le (by positivity) hlo
  have hx_ne : x ≠ 0 := abs_pos.mp hx_pos
  have h1mx2_nn : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hgeom : x * ∑ j ∈ Finset.range K, (1 - x ^ 2) ^ j - x⁻¹ = -((1 - x ^ 2) ^ K / x) := by
    have h := mul_geom_sum (1 - x ^ 2) K
    have hsub : 1 - x ^ 2 - 1 = -(x ^ 2) := by ring
    rw [hsub] at h
    have hsum : x ^ 2 * ∑ j ∈ Finset.range K, (1 - x ^ 2) ^ j = 1 - (1 - x ^ 2) ^ K := by linarith
    field_simp [hx_ne]
    linarith
  have hPK_err : |x * ∑ j ∈ Finset.range K, (1 - x ^ 2) ^ j - x⁻¹| ≤ ε / 4 := by
    rw [hgeom, abs_neg, abs_div, abs_of_nonneg (pow_nonneg h1mx2_nn K)]
    have hxsq : 1 / M ^ 2 ≤ x ^ 2 := by
      have h := pow_le_pow_left₀ (by positivity) hlo 2
      simpa [div_pow, sq_abs] using h
    have h1mx2_exp : 1 - x ^ 2 ≤ Real.exp (-(1 / M ^ 2)) := by
      calc 1 - x ^ 2 ≤ 1 - 1 / M ^ 2 := by linarith
        _ = -(1 / M ^ 2) + 1 := by ring
        _ ≤ Real.exp (-(1 / M ^ 2)) := Real.add_one_le_exp _
    have hpow_exp : (1 - x ^ 2) ^ K ≤ Real.exp (-(K : ℝ) / M ^ 2) := by
      calc (1 - x ^ 2) ^ K
          ≤ (Real.exp (-(1 / M ^ 2))) ^ K := pow_le_pow_left₀ h1mx2_nn h1mx2_exp K
        _ = Real.exp ((K : ℝ) * -(1 / M ^ 2)) := (Real.exp_nat_mul _ K).symm
        _ = Real.exp (-(K : ℝ) / M ^ 2) := by congr 1; ring
    have hK_ge : M ^ 2 * Real.log (4 * M / ε) ≤ (K : ℝ) := by
      calc M ^ 2 * Real.log (4 * M / ε)
          ≤ (⌈M ^ 2 * Real.log (4 * M / ε)⌉₊ : ℝ) := Nat.le_ceil _
        _ ≤ (K : ℝ) := Nat.cast_le.mpr (le_max_right 1 _)
    have hexp_le : -(K : ℝ) / M ^ 2 ≤ -Real.log (4 * M / ε) := by
      have h1 : Real.log (4 * M / ε) ≤ (K : ℝ) / M ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hM_pos)]; linarith
      have hneg : -(K : ℝ) / M ^ 2 = -((K : ℝ) / M ^ 2) := by ring
      linarith
    have hnum : (1 - x ^ 2) ^ K ≤ ε / (4 * M) := by
      calc (1 - x ^ 2) ^ K ≤ Real.exp (-(K : ℝ) / M ^ 2) := hpow_exp
        _ ≤ Real.exp (-Real.log (4 * M / ε)) := Real.exp_le_exp.mpr hexp_le
        _ = (4 * M / ε)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
        _ = ε / (4 * M) := by field_simp
    calc (1 - x ^ 2) ^ K / |x|
        ≤ (ε / (4 * M)) / (1 / M) := by
          exact div_le_div₀ (by positivity) hnum (by positivity) hlo
      _ = ε / 4 := by field_simp
  have htrunc := invPoly_trunc_err (M := M) hε hε1 hx
  rw [abs_sub_comm] at htrunc
  have htri : |invPolyScale M ε * (invPoly M ε).eval x - x⁻¹| ≤
      |invPolyScale M ε * (invPoly M ε).eval x - x * ∑ j ∈ Finset.range K, (1 - x ^ 2) ^ j| +
      |x * ∑ j ∈ Finset.range K, (1 - x ^ 2) ^ j - x⁻¹| :=
    abs_sub_le _ _ _
  linarith

/-! ### Uniform Singular-Value Amplification Polynomial (`ampPoly`) -/

/-- Filter exponent `m = max 1 ⌊ζ² / 2⌋₊` for `ampPoly`. -/
@[expose] noncomputable def ampPolyM (ζ : ℝ) : ℕ :=
  max 1 ⌊ζ ^ 2 / 2⌋₊

/-- Filter repetition count `p = max 1 ⌈2 ln(4 / ε)⌉₊` for `ampPoly`. -/
@[expose] noncomputable def ampPolyP (ε : ℝ) : ℕ :=
  max 1 ⌈2 * Real.log (4 / ε)⌉₊

/-- Chebyshev truncation parameter `D_amp = ⌈√(4 p m ln(8 ζ · 2^p / ε))⌉₊` for `ampPoly`. -/
@[expose] noncomputable def ampPolyD (ζ ε : ℝ) : ℕ :=
  let m := ampPolyM ζ
  let p := ampPolyP ε
  ⌈Real.sqrt (4 * (p : ℝ) * (m : ℝ) * Real.log (8 * ζ * (2 : ℝ) ^ p / ε))⌉₊

/-- Polylogarithmic normalization scale `L = 4 √(ln(4 ζ p) + 1)` of `ampPoly ζ ε`. -/
@[expose] noncomputable def ampPolyScale (ζ ε : ℝ) : ℝ :=
  if ζ < 2 then 2 else 4 * Real.sqrt (Real.log (4 * ζ * (ampPolyP ε : ℝ)) + 1)

/-- Uniform linear amplification polynomial of degree `O(ζ log(ζ / ε))`: bounded by `1` on
`[-1, 1]` and satisfying `|ampPolyScale ζ ε * (ampPoly ζ ε).eval x - ζ x| ≤ ε / 2` for all
`|x| ≤ 1 / ζ`. -/
@[expose] noncomputable def ampPoly (ζ ε : ℝ) : Polynomial ℝ :=
  if ζ < 2 then
    ((ζ / 2 : ℝ)) • Polynomial.X
  else
    let m := ampPolyM ζ
    let p := ampPolyP ε
    let D := ampPolyD ζ ε
    ((ampPolyScale ζ ε)⁻¹ * ζ) •
      (Polynomial.X *
        ∑ r ∈ Finset.Icc 1 p,
          (((-1 : ℝ) ^ (r - 1) * (p.choose r : ℝ)) • truncPowPoly (r * m) D))

theorem ampPolyScale_pos {ζ : ℝ} (hζ : 1 ≤ ζ) (ε : ℝ) : 0 < ampPolyScale ζ ε := by
  unfold ampPolyScale
  split_ifs with hlt
  · norm_num
  · have hp1 : (1 : ℝ) ≤ (ampPolyP ε : ℝ) := Nat.one_le_cast.mpr (le_max_left 1 _)
    have hlog : 0 ≤ Real.log (4 * ζ * (ampPolyP ε : ℝ)) :=
      Real.log_nonneg (by nlinarith)
    positivity

theorem ampPoly_natDegree_le (ζ ε : ℝ) : (ampPoly ζ ε).natDegree ≤ 2 * ampPolyD ζ ε + 1 := by
  unfold ampPoly
  split_ifs
  · refine (Polynomial.natDegree_smul_le _ _).trans ?_
    rw [Polynomial.natDegree_X]; omega
  · refine (Polynomial.natDegree_smul_le _ _).trans ?_
    refine (Polynomial.natDegree_mul_le).trans ?_
    rw [Polynomial.natDegree_X]
    have hsum :
        (∑ r ∈ Finset.Icc 1 (ampPolyP ε),
            (((-1 : ℝ) ^ (r - 1) * ((ampPolyP ε).choose r : ℝ)) •
              truncPowPoly (r * ampPolyM ζ) (ampPolyD ζ ε))).natDegree ≤
          2 * ampPolyD ζ ε := by
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      exact ⟨Nat.zero_le _, fun r _ ↦
        (Polynomial.natDegree_smul_le _ _).trans (truncPowPoly_natDegree_le _ _)⟩
    omega

/-- Binomial expansion `1 - (1 - u)^p = ∑_{r=1}^p (-1)^{r-1} C(p, r) u^r`. -/
private theorem one_sub_one_sub_pow (u : ℝ) (p : ℕ) :
    1 - (1 - u) ^ p = ∑ r ∈ Finset.Icc 1 p, (-1 : ℝ) ^ (r - 1) * (p.choose r : ℝ) * u ^ r := by
  have hexp : (1 - u) ^ p =
      ∑ r ∈ Finset.range (p + 1), (-1 : ℝ) ^ r * (p.choose r : ℝ) * u ^ r := by
    rw [show 1 - u = (-u) + 1 by ring, add_pow]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [show -u = (-1 : ℝ) * u by ring, mul_pow, one_pow, mul_one]; ring
  rw [hexp, Finset.sum_range_succ']
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
  have hshift :
      ∑ r ∈ Finset.range p, (-1 : ℝ) ^ (r + 1) * (p.choose (r + 1) : ℝ) * u ^ (r + 1) =
        -(∑ r ∈ Finset.Icc 1 p, (-1 : ℝ) ^ (r - 1) * (p.choose r : ℝ) * u ^ r) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij (fun r ↦ r + 1) ?_ ?_ ?_ ?_
    · intro r hr; simp only [Finset.mem_range] at hr; simp [Finset.mem_Icc]; omega
    · intro a _ b _ h; dsimp at h; omega
    · intro r hr
      simp only [Finset.mem_coe, Finset.mem_Icc] at hr
      exact ⟨r - 1, Finset.mem_range.mpr (by omega), by dsimp; omega⟩
    · intro r _
      simp only [Nat.add_sub_cancel, pow_succ]
      ring
  rw [hshift]; ring

/-- Truncation error between `ζ x (1 - (1 - (1 - x²)^m)^p)` and `ampPolyScale ζ ε * ampPoly(x)`
when `2 ≤ ζ`. -/
private theorem ampPoly_trunc_err {ζ ε : ℝ} (hζ2 : 2 ≤ ζ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |ζ * x * (1 - (1 - (1 - x ^ 2) ^ ampPolyM ζ) ^ ampPolyP ε) -
        ampPolyScale ζ ε * (ampPoly ζ ε).eval x| ≤ ε / 4 := by
  set m := ampPolyM ζ
  set p := ampPolyP ε
  set D := ampPolyD ζ ε
  have hnot : ¬ ζ < 2 := not_lt.mpr hζ2
  have hm_pos : 0 < m := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hp_pos : 0 < p := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hm_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hp_r : (0 : ℝ) < p := Nat.cast_pos.mpr hp_pos
  have hscale_ne : ampPolyScale ζ ε ≠ 0 := ne_of_gt (ampPolyScale_pos (by linarith) ε)
  have hval : ampPolyScale ζ ε * (ampPoly ζ ε).eval x =
      ζ * x * ∑ r ∈ Finset.Icc 1 p,
        (-1 : ℝ) ^ (r - 1) * (p.choose r : ℝ) * (truncPowPoly (r * m) D).eval x := by
    unfold ampPoly
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), Polynomial.smul_eq_C_mul, Polynomial.eval_mul,
      Polynomial.eval_C, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hscale_ne, one_mul,
      Polynomial.eval_mul, Polynomial.eval_X, ← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom]
    rw [mul_assoc]
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ by
      rw [Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C]
  rw [hval, one_sub_one_sub_pow, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_mul,
    abs_of_pos (by linarith : 0 < ζ)]
  have hx_le : |x| ≤ 1 := abs_le.mpr hx
  have hlog_pos : 0 < Real.log (8 * ζ * (2 : ℝ) ^ p / ε) := by
    apply Real.log_pos
    rw [one_lt_div hε]
    have h2p : (1 : ℝ) ≤ (2 : ℝ) ^ p := one_le_pow₀ (by norm_num)
    nlinarith
  have hD_sq : 4 * (p : ℝ) * (m : ℝ) * Real.log (8 * ζ * (2 : ℝ) ^ p / ε) ≤ (D : ℝ) ^ 2 := by
    have hD_ge : Real.sqrt (4 * (p : ℝ) * (m : ℝ) * Real.log (8 * ζ * (2 : ℝ) ^ p / ε)) ≤
        (D : ℝ) := Nat.le_ceil _
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hD_ge 2
    rwa [Real.sq_sqrt (by positivity)] at hsq
  have hterm : ∀ r ∈ Finset.Icc 1 p,
      |(-1 : ℝ) ^ (r - 1) * (p.choose r : ℝ) * ((1 - x ^ 2) ^ m) ^ r -
        (-1 : ℝ) ^ (r - 1) * (p.choose r : ℝ) * (truncPowPoly (r * m) D).eval x| ≤
        (p.choose r : ℝ) * (ε / (4 * ζ * (2 : ℝ) ^ p)) := by
    intro r hr
    rcases Finset.mem_Icc.mp hr with ⟨hr1, hrp⟩
    rw [← pow_mul, mul_comm m r, ← mul_sub, abs_mul, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hrm_ne : r * m ≠ 0 := Nat.mul_ne_zero (by omega) (Nat.ne_of_gt hm_pos)
    have happrox := truncPowPoly_approx (r * m) D hx
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hrm_ne)] at happrox
    have hrm_pos : (0 : ℝ) < (r * m : ℕ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hrm_ne)
    have hrm_le : ((r * m : ℕ) : ℝ) ≤ (p : ℝ) * (m : ℝ) := by
      push_cast; gcongr
    have hexp : -((D : ℝ) ^ 2) / (4 * ((r * m : ℕ) : ℝ)) ≤
        -Real.log (8 * ζ * (2 : ℝ) ^ p / ε) := by
      have h1 : Real.log (8 * ζ * (2 : ℝ) ^ p / ε) ≤ (D : ℝ) ^ 2 / (4 * ((p : ℝ) * (m : ℝ))) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      have h2 :
          (D : ℝ) ^ 2 / (4 * ((p : ℝ) * (m : ℝ))) ≤ (D : ℝ) ^ 2 / (4 * ((r * m : ℕ) : ℝ)) := by
        gcongr
      have hneg : -((D : ℝ) ^ 2) / (4 * ((r * m : ℕ) : ℝ)) =
          -((D : ℝ) ^ 2 / (4 * ((r * m : ℕ) : ℝ))) := by ring
      linarith
    calc |(1 - x ^ 2) ^ (r * m) - (truncPowPoly (r * m) D).eval x|
        ≤ 2 * Real.exp (-((D : ℝ) ^ 2) / (4 * ((r * m : ℕ) : ℝ))) := happrox
      _ ≤ 2 * Real.exp (-Real.log (8 * ζ * (2 : ℝ) ^ p / ε)) := by gcongr
      _ = 2 * (8 * ζ * (2 : ℝ) ^ p / ε)⁻¹ := by
          rw [Real.exp_neg, Real.exp_log (by positivity)]
      _ = ε / (4 * ζ * (2 : ℝ) ^ p) := by field_simp; ring
  have hsum_choose : ∑ r ∈ Finset.Icc 1 p, (p.choose r : ℝ) ≤ (2 : ℝ) ^ p := by
    have hsub : Finset.Icc 1 p ⊆ Finset.range (p + 1) := by
      intro r hr; simp only [Finset.mem_Icc] at hr; simp [Finset.mem_range]; omega
    calc ∑ r ∈ Finset.Icc 1 p, (p.choose r : ℝ)
        ≤ ∑ r ∈ Finset.range (p + 1), (p.choose r : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.cast_nonneg _
      _ = ((∑ r ∈ Finset.range (p + 1), p.choose r : ℕ) : ℝ) := by push_cast; rfl
      _ = (2 : ℝ) ^ p := by rw [Nat.sum_range_choose]; push_cast; rfl
  calc ζ * |x| *
        |∑ r ∈ Finset.Icc 1 p,
          ((-1 : ℝ) ^ (r - 1) * (p.choose r : ℝ) * ((1 - x ^ 2) ^ m) ^ r -
            (-1 : ℝ) ^ (r - 1) * (p.choose r : ℝ) * (truncPowPoly (r * m) D).eval x)|
      ≤ ζ * 1 *
          ∑ r ∈ Finset.Icc 1 p, ((p.choose r : ℝ) * (ε / (4 * ζ * (2 : ℝ) ^ p))) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hx_le (by linarith))
          ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm))
          (abs_nonneg _) (by positivity)
    _ = ζ * ((∑ r ∈ Finset.Icc 1 p, (p.choose r : ℝ)) * (ε / (4 * ζ * (2 : ℝ) ^ p))) := by
        rw [mul_one, ← Finset.sum_mul]
    _ ≤ ζ * ((2 : ℝ) ^ p * (ε / (4 * ζ * (2 : ℝ) ^ p))) := by
        gcongr
    _ = ε / 4 := by field_simp

theorem ampPolyScale_ge_two {ζ ε : ℝ} (hζ : 2 ≤ ζ) : 2 ≤ ampPolyScale ζ ε := by
  unfold ampPolyScale
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hζ))]
  have hp1 : (1 : ℝ) ≤ ampPolyP ε := Nat.one_le_cast.mpr (le_max_left 1 _)
  have hlog : 0 ≤ Real.log (4 * ζ * (ampPolyP ε : ℝ)) := Real.log_nonneg (by nlinarith)
  have hsq : 1 ≤ Real.sqrt (Real.log (4 * ζ * (ampPolyP ε : ℝ)) + 1) := by
    simpa [Real.sqrt_one] using
      Real.sqrt_le_sqrt (show (1 : ℝ) ≤ Real.log (4 * ζ * (ampPolyP ε : ℝ)) + 1 by linarith)
  linarith

/-- Boundedness of `ampPoly ζ ε` on `[-1, 1]`: `|(ampPoly ζ ε).eval x| ≤ 1`. -/
theorem ampPoly_abs_le_one {ζ ε : ℝ} (hζ : 1 ≤ ζ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(ampPoly ζ ε).eval x| ≤ 1 := by
  by_cases hlt : ζ < 2
  · unfold ampPoly
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h), Polynomial.smul_eq_C_mul, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, abs_mul, abs_of_pos (by positivity : 0 < ζ / 2)]
    have hx_le : |x| ≤ 1 := abs_le.mpr hx
    nlinarith [abs_nonneg x]
  · have hζ2 : 2 ≤ ζ := le_of_not_gt hlt
    set m := ampPolyM ζ
    set p := ampPolyP ε
    set L := ampPolyScale ζ ε
    have hL_eq : L = 4 * Real.sqrt (Real.log (4 * ζ * (p : ℝ)) + 1) := by
      dsimp only [L, ampPolyScale]
      exact ite_eq_right_iff.mpr (fun h ↦ absurd h hlt)
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr (le_max_left 1 _)
    have hlog_nn : 0 ≤ Real.log (4 * ζ * (p : ℝ)) := Real.log_nonneg (by nlinarith)
    have hL_ge4 : 4 ≤ L := by
      rw [hL_eq]
      have hsq : 1 ≤ Real.sqrt (Real.log (4 * ζ * (p : ℝ)) + 1) := by
        simpa [Real.sqrt_one] using
          Real.sqrt_le_sqrt (show (1 : ℝ) ≤ Real.log (4 * ζ * (p : ℝ)) + 1 by linarith)
      linarith
    have h1mx2_nn : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have h1mx2_le : 1 - x ^ 2 ≤ 1 := by nlinarith [sq_nonneg x]
    have hH_nn : 0 ≤ 1 - (1 - (1 - x ^ 2) ^ m) ^ p := by
      have hpow : (1 - x ^ 2) ^ m ≤ 1 := pow_le_one₀ h1mx2_nn h1mx2_le
      have hsub_nn : 0 ≤ 1 - (1 - x ^ 2) ^ m := by linarith
      have hsub_le : 1 - (1 - x ^ 2) ^ m ≤ 1 := by linarith [pow_nonneg h1mx2_nn m]
      linarith [pow_le_one₀ hsub_nn hsub_le (n := p)]
    have hH_le1 : 1 - (1 - (1 - x ^ 2) ^ m) ^ p ≤ 1 := by
      have hpow : (1 - x ^ 2) ^ m ≤ 1 := pow_le_one₀ h1mx2_nn h1mx2_le
      linarith [pow_nonneg (by linarith : 0 ≤ 1 - (1 - x ^ 2) ^ m) p]
    have hmain : |ζ * x * (1 - (1 - (1 - x ^ 2) ^ m) ^ p)| ≤ L / 2 := by
      rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < ζ), abs_of_nonneg hH_nn]
      by_cases hsmall : |x| ≤ L / (2 * ζ)
      · calc ζ * |x| * (1 - (1 - (1 - x ^ 2) ^ m) ^ p)
            ≤ ζ * (L / (2 * ζ)) * 1 := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hsmall (by linarith))
                hH_le1 hH_nn (by positivity)
          _ = L / 2 := by field_simp
      · have hbig : L / (2 * ζ) < |x| := lt_of_not_ge hsmall
        have hm_ge : ζ ^ 2 / 4 ≤ (m : ℝ) := by
          have hfl : ζ ^ 2 / 2 - 1 < (⌊ζ ^ 2 / 2⌋₊ : ℝ) := Nat.sub_one_lt_floor _
          have hle : (⌊ζ ^ 2 / 2⌋₊ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (le_max_right 1 _)
          nlinarith
        have hmx2 : Real.log (4 * ζ * (p : ℝ)) + 1 ≤ (m : ℝ) * x ^ 2 := by
          have hxsq : (L / (2 * ζ)) ^ 2 ≤ x ^ 2 := by
            have h := pow_le_pow_left₀ (by positivity) (le_of_lt hbig) 2
            simpa [sq_abs] using h
          have hLsq : L ^ 2 = 16 * (Real.log (4 * ζ * (p : ℝ)) + 1) := by
            rw [hL_eq, mul_pow, Real.sq_sqrt (by linarith)]; ring
          calc Real.log (4 * ζ * (p : ℝ)) + 1
              = (ζ ^ 2 / 4) * (L / (2 * ζ)) ^ 2 := by
                rw [div_pow, mul_pow, hLsq]; field_simp; ring
            _ ≤ (m : ℝ) * x ^ 2 := mul_le_mul hm_ge hxsq (by positivity) (by positivity)
        have hpow_le : (1 - x ^ 2) ^ m ≤ 1 / (4 * ζ * (p : ℝ)) := by
          have h1 : 1 - x ^ 2 ≤ Real.exp (-(x ^ 2)) := by
            linarith [Real.add_one_le_exp (-(x ^ 2))]
          calc (1 - x ^ 2) ^ m
              ≤ (Real.exp (-(x ^ 2))) ^ m := pow_le_pow_left₀ h1mx2_nn h1 m
            _ = Real.exp (-((m : ℝ) * x ^ 2)) := by
                rw [← Real.exp_nat_mul]; congr 1; ring
            _ ≤ Real.exp (-Real.log (4 * ζ * (p : ℝ))) := Real.exp_le_exp.mpr (by linarith)
            _ = 1 / (4 * ζ * (p : ℝ)) := by
                rw [Real.exp_neg, Real.exp_log (by positivity), one_div]
        have hbern : 1 - (1 - (1 - x ^ 2) ^ m) ^ p ≤ (p : ℝ) * (1 - x ^ 2) ^ m := by
          have h := bernoulli_sub (pow_le_one₀ h1mx2_nn h1mx2_le (n := m)) p
          linarith
        have hH_tiny : 1 - (1 - (1 - x ^ 2) ^ m) ^ p ≤ 1 / (4 * ζ) := by
          calc 1 - (1 - (1 - x ^ 2) ^ m) ^ p
              ≤ (p : ℝ) * (1 - x ^ 2) ^ m := hbern
            _ ≤ (p : ℝ) * (1 / (4 * ζ * (p : ℝ))) := by gcongr
            _ = 1 / (4 * ζ) := by field_simp
        have hx_le : |x| ≤ 1 := abs_le.mpr hx
        calc ζ * |x| * (1 - (1 - (1 - x ^ 2) ^ m) ^ p)
            ≤ ζ * 1 * (1 / (4 * ζ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hx_le (by linarith)) hH_tiny hH_nn
                (by positivity)
          _ = 1 / 4 := by field_simp
          _ ≤ L / 2 := by linarith
    have herr := ampPoly_trunc_err hζ2 hε hε1 hx
    have htri := abs_sub_abs_le_abs_sub
      (L * (ampPoly ζ ε).eval x) (ζ * x * (1 - (1 - (1 - x ^ 2) ^ m) ^ p))
    rw [abs_sub_comm] at htri
    have hscaled : |L * (ampPoly ζ ε).eval x| ≤ L := by linarith
    rw [abs_mul, abs_of_pos (ampPolyScale_pos hζ ε)] at hscaled
    exact (mul_le_iff_le_one_right (ampPolyScale_pos hζ ε)).mp hscaled

/-- Pointwise accuracy of `ampPoly ζ ε` on `|x| ≤ 1 / ζ`:
`|ampPolyScale ζ ε * (ampPoly ζ ε).eval x - ζ * x| ≤ ε / 2`. -/
theorem ampPoly_approx_mul {ζ ε : ℝ} (hζ : 1 ≤ ζ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    {x : ℝ} (hx : |x| ≤ 1 / ζ) :
    |ampPolyScale ζ ε * (ampPoly ζ ε).eval x - ζ * x| ≤ ε / 2 := by
  by_cases hlt : ζ < 2
  · unfold ampPoly ampPolyScale
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hlt h),
      Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have hzero : 2 * (ζ / 2 * x) - ζ * x = 0 := by ring
    rw [hzero, abs_zero]
    linarith
  · have hζ2 : 2 ≤ ζ := le_of_not_gt hlt
    have hx_Icc : x ∈ Set.Icc (-1 : ℝ) 1 := by
      apply abs_le.mp
      exact hx.trans (div_le_one_of_le₀ hζ (by linarith))
    set m := ampPolyM ζ
    set p := ampPolyP ε
    have hm_le : (m : ℝ) ≤ ζ ^ 2 / 2 := by
      dsimp only [m, ampPolyM]
      have hge1 : 1 ≤ ⌊ζ ^ 2 / 2⌋₊ :=
        Nat.le_floor (by push_cast; nlinarith : ((1 : ℕ) : ℝ) ≤ ζ ^ 2 / 2)
      rw [max_eq_right hge1]
      exact Nat.floor_le (by positivity)
    have hmx2_le : (m : ℝ) * x ^ 2 ≤ 1 / 2 := by
      have hxsq : x ^ 2 ≤ 1 / ζ ^ 2 := by
        have h := pow_le_pow_left₀ (abs_nonneg x) hx 2
        simpa [div_pow, sq_abs] using h
      calc (m : ℝ) * x ^ 2 ≤ (ζ ^ 2 / 2) * (1 / ζ ^ 2) :=
            mul_le_mul hm_le hxsq (sq_nonneg x) (by positivity)
        _ = 1 / 2 := by field_simp
    have h1mx2_ge : (1 / 2 : ℝ) ≤ (1 - x ^ 2) ^ m := by
      have hbern := bernoulli_sub (by nlinarith [hx_Icc.1, hx_Icc.2] : x ^ 2 ≤ 1) m
      linarith
    have hbase_le : 1 - (1 - x ^ 2) ^ m ≤ Real.exp (-(1 / 2 : ℝ)) := by
      have hexp1 : Real.exp (1 : ℝ) < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hexp_half : Real.exp (2⁻¹ : ℝ) < 2 := by
        have hsq : Real.exp (2⁻¹ : ℝ) ^ 2 = Real.exp (1 : ℝ) := by
          rw [← Real.exp_nat_mul]; norm_num
        nlinarith [Real.exp_pos (2⁻¹ : ℝ)]
      have hhalf_le : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
        rw [Real.exp_neg, one_div]
        exact (inv_le_inv₀ (by norm_num) (Real.exp_pos _)).mpr (le_of_lt hexp_half)
      linarith
    have hbase_nn : 0 ≤ 1 - (1 - x ^ 2) ^ m := by
      have h1mx2_nn : 0 ≤ 1 - x ^ 2 := by nlinarith [hx_Icc.1, hx_Icc.2]
      have h1mx2_le : 1 - x ^ 2 ≤ 1 := by nlinarith [sq_nonneg x]
      linarith [pow_le_one₀ h1mx2_nn h1mx2_le (n := m)]
    have hp_ge : 2 * Real.log (4 / ε) ≤ (p : ℝ) := by
      calc 2 * Real.log (4 / ε) ≤ (⌈2 * Real.log (4 / ε)⌉₊ : ℝ) := Nat.le_ceil _
        _ ≤ (p : ℝ) := Nat.cast_le.mpr (le_max_right 1 _)
    have hpow_eps : (1 - (1 - x ^ 2) ^ m) ^ p ≤ ε / 4 := by
      calc (1 - (1 - x ^ 2) ^ m) ^ p
          ≤ (Real.exp (-(1 / 2 : ℝ))) ^ p := pow_le_pow_left₀ hbase_nn hbase_le p
        _ = Real.exp (-((p : ℝ) / 2)) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (-Real.log (4 / ε)) := Real.exp_le_exp.mpr (by linarith)
        _ = (4 / ε)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
        _ = ε / 4 := by field_simp
    have hmain_err : |ζ * x * (1 - (1 - (1 - x ^ 2) ^ m) ^ p) - ζ * x| ≤ ε / 4 := by
      have hsub : ζ * x * (1 - (1 - (1 - x ^ 2) ^ m) ^ p) - ζ * x =
          -(ζ * x * (1 - (1 - x ^ 2) ^ m) ^ p) := by ring
      rw [hsub, abs_neg, abs_mul, abs_mul, abs_of_pos (by linarith : 0 < ζ),
        abs_of_nonneg (pow_nonneg hbase_nn p)]
      have hzx : ζ * |x| ≤ 1 := by
        calc ζ * |x| ≤ ζ * (1 / ζ) := mul_le_mul_of_nonneg_left hx (by linarith)
          _ = 1 := by field_simp
      calc ζ * |x| * (1 - (1 - x ^ 2) ^ m) ^ p
          ≤ 1 * (ε / 4) := mul_le_mul hzx hpow_eps (pow_nonneg hbase_nn p) zero_le_one
        _ = ε / 4 := one_mul _
    have htrunc := ampPoly_trunc_err hζ2 hε hε1 hx_Icc
    rw [abs_sub_comm] at htrunc
    have htri : |ampPolyScale ζ ε * (ampPoly ζ ε).eval x - ζ * x| ≤
        |ampPolyScale ζ ε * (ampPoly ζ ε).eval x - ζ * x * (1 - (1 - (1 - x ^ 2) ^ m) ^ p)| +
        |ζ * x * (1 - (1 - (1 - x ^ 2) ^ m) ^ p) - ζ * x| :=
      abs_sub_le _ _ _
    linarith

/-! ### Explicit Asymptotic Degree and Scale Bounds -/

private theorem exp_one_gt_two_point_seven : (2.7 : ℝ) < Real.exp 1 :=
  lt_trans (by norm_num) Real.exp_one_gt_d9

/-- Degree bound `2 * invPolyD M ε + 1 ≤ 12 * M * (ln(M / ε) + 2)` (`O(M log(M / ε))`). -/
theorem invPoly_deg_bound {M ε : ℝ} (hM : 1 ≤ M) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (2 * invPolyD M ε + 1 : ℝ) ≤ 12 * M * (Real.log (M / ε) + 2) := by
  have he : (2.7 : ℝ) < Real.exp 1 := exp_one_gt_two_point_seven
  have hMe1 : 1 ≤ M / ε := (one_le_div hε).mpr (by linarith)
  have hlog_nn : 0 ≤ Real.log (M / ε) := Real.log_nonneg hMe1
  have hlog4 : Real.log 4 ≤ 2 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have hsq : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    nlinarith
  have hlog4Me : Real.log (4 * M / ε) ≤ Real.log (M / ε) + 2 := by
    rw [show 4 * M / ε = 4 * (M / ε) by ring, Real.log_mul (by norm_num) (by positivity)]
    linarith
  have hlog4Me_ge1 : 1 ≤ Real.log (4 * M / ε) := by
    rw [Real.le_log_iff_exp_le (by positivity), show 4 * M / ε = 4 * (M / ε) by ring]
    have he4 : Real.exp 1 ≤ 4 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
    nlinarith
  have hK_le : (invPolyK M ε : ℝ) ≤ 2 * M ^ 2 * (Real.log (M / ε) + 2) := by
    dsimp only [invPolyK]
    rcases max_cases 1 ⌈M ^ 2 * Real.log (4 * M / ε)⌉₊ with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]; simp only [Nat.cast_one]
      have hM2 : 1 ≤ M ^ 2 := one_le_pow₀ hM
      nlinarith
    · rw [h]
      have hlt := Nat.ceil_lt_add_one (show 0 ≤ M ^ 2 * Real.log (4 * M / ε) by positivity)
      have hM2 : 1 ≤ M ^ 2 := one_le_pow₀ hM
      have h1 : M ^ 2 * Real.log (4 * M / ε) ≤ M ^ 2 * (Real.log (M / ε) + 2) := by gcongr
      nlinarith
  have hlog_Me_le : Real.log (M / ε) ≤ M / ε := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < M / ε by positivity)]
  have h8K_le : 8 * (invPolyK M ε : ℝ) / ε ≤ 48 * (M / ε) ^ 3 := by
    have hK_div : 8 * (invPolyK M ε : ℝ) / ε ≤
        16 * M ^ 2 * (Real.log (M / ε) + 2) / ε := by
      have h8 := mul_le_mul_of_nonneg_left hK_le (by norm_num : (0 : ℝ) ≤ 8)
      have hd := div_le_div_of_nonneg_right h8 (le_of_lt hε)
      linarith [show 8 * (2 * M ^ 2 * (Real.log (M / ε) + 2)) / ε =
        16 * M ^ 2 * (Real.log (M / ε) + 2) / ε by ring]
    have hM2_le : M ^ 2 / ε ≤ (M / ε) ^ 2 := by
      rw [div_pow, div_le_div_iff₀ hε (sq_pos_of_pos hε)]
      have hε2 : ε ^ 2 ≤ ε := by nlinarith
      exact mul_le_mul_of_nonneg_left hε2 (sq_nonneg M)
    have h1 : 16 * M ^ 2 * (Real.log (M / ε) + 2) / ε =
        16 * (M ^ 2 / ε) * (Real.log (M / ε) + 2) := by ring
    have h2 : Real.log (M / ε) + 2 ≤ 3 * (M / ε) := by linarith
    have h3 : 16 * (M ^ 2 / ε) * (Real.log (M / ε) + 2) ≤ 16 * (M / ε) ^ 2 * (3 * (M / ε)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hM2_le (by norm_num)) h2 (by positivity) (by positivity)
    linarith [show 16 * (M / ε) ^ 2 * (3 * (M / ε)) = 48 * (M / ε) ^ 3 by ring]
  have hlog8K : Real.log (8 * (invPolyK M ε : ℝ) / ε) ≤ 3 * (Real.log (M / ε) + 2) := by
    have hK_pos : (0 : ℝ) < invPolyK M ε := Nat.cast_pos.mpr (invPolyK_pos M ε)
    have hle1 : Real.log (8 * (invPolyK M ε : ℝ) / ε) ≤ Real.log (48 * (M / ε) ^ 3) :=
      Real.log_le_log (by positivity) h8K_le
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hle1
    have hlog48 : Real.log 48 ≤ 4 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      have h27 : (2.7 : ℝ) ^ 4 < Real.exp 1 ^ 4 :=
        pow_lt_pow_left₀ he (by norm_num) (by norm_num)
      linarith [show (48 : ℝ) ≤ (2.7 : ℝ) ^ 4 by norm_num]
    push_cast at hle1
    linarith
  have hrad : 4 * (invPolyK M ε : ℝ) * Real.log (8 * (invPolyK M ε : ℝ) / ε) ≤
      (5 * M * (Real.log (M / ε) + 2)) ^ 2 := by
    have hK_nn : (0 : ℝ) ≤ invPolyK M ε := Nat.cast_nonneg _
    have hlog8K_nn : 0 ≤ Real.log (8 * (invPolyK M ε : ℝ) / ε) := by
      apply Real.log_nonneg
      rw [one_le_div hε]
      have hK1 : (1 : ℝ) ≤ invPolyK M ε := Nat.one_le_cast.mpr (invPolyK_pos M ε)
      linarith
    calc 4 * (invPolyK M ε : ℝ) * Real.log (8 * (invPolyK M ε : ℝ) / ε)
        ≤ 4 * (2 * M ^ 2 * (Real.log (M / ε) + 2)) * (3 * (Real.log (M / ε) + 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hK_le (by norm_num)) hlog8K hlog8K_nn
            (by positivity)
      _ = 24 * M ^ 2 * (Real.log (M / ε) + 2) ^ 2 := by ring
      _ ≤ 25 * M ^ 2 * (Real.log (M / ε) + 2) ^ 2 := by
          nlinarith [sq_nonneg (M * (Real.log (M / ε) + 2))]
      _ = (5 * M * (Real.log (M / ε) + 2)) ^ 2 := by ring
  have hsqrt : Real.sqrt (4 * (invPolyK M ε : ℝ) * Real.log (8 * (invPolyK M ε : ℝ) / ε)) ≤
      5 * M * (Real.log (M / ε) + 2) := by
    calc Real.sqrt (4 * (invPolyK M ε : ℝ) * Real.log (8 * (invPolyK M ε : ℝ) / ε))
        ≤ Real.sqrt ((5 * M * (Real.log (M / ε) + 2)) ^ 2) := Real.sqrt_le_sqrt hrad
      _ = 5 * M * (Real.log (M / ε) + 2) := Real.sqrt_sq (by positivity)
  have hD_le : (invPolyD M ε : ℝ) ≤ 5 * M * (Real.log (M / ε) + 2) + 1 := by
    have hlt := Nat.ceil_lt_add_one
      (Real.sqrt_nonneg (4 * (invPolyK M ε : ℝ) * Real.log (8 * (invPolyK M ε : ℝ) / ε)))
    dsimp only [invPolyD]; linarith
  nlinarith

/-- Polylogarithmic scale bound `ampPolyScale ζ ε ≤ 8 * (ln(ζ / ε) + 2)`. -/
theorem ampPolyScale_le {ζ ε : ℝ} (hζ : 1 ≤ ζ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ampPolyScale ζ ε ≤ 8 * (Real.log (ζ / ε) + 2) := by
  have he : (2.7 : ℝ) < Real.exp 1 := exp_one_gt_two_point_seven
  have hze1 : 1 ≤ ζ / ε := (one_le_div hε).mpr (by linarith)
  have hlog_nn : 0 ≤ Real.log (ζ / ε) := Real.log_nonneg hze1
  unfold ampPolyScale
  split_ifs with hlt
  · linarith
  · have hlog4 : Real.log 4 ≤ 2 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have hsq : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      nlinarith
    have hlog4e : Real.log (4 / ε) ≤ Real.log (ζ / ε) + 2 := by
      have h1 : 4 / ε ≤ 4 * (ζ / ε) := by
        rw [show 4 * (ζ / ε) = 4 * ζ / ε by ring]
        gcongr; linarith
      calc Real.log (4 / ε) ≤ Real.log (4 * (ζ / ε)) := Real.log_le_log (by positivity) h1
        _ = Real.log 4 + Real.log (ζ / ε) := Real.log_mul (by norm_num) (by positivity)
        _ ≤ Real.log (ζ / ε) + 2 := by linarith
    have hp_le : (ampPolyP ε : ℝ) ≤ 3 * (Real.log (ζ / ε) + 2) := by
      dsimp only [ampPolyP]
      rcases max_cases 1 ⌈2 * Real.log (4 / ε)⌉₊ with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h]; simp only [Nat.cast_one]; linarith
      · rw [h]
        have hlog4e_nn : 0 ≤ Real.log (4 / ε) := Real.log_nonneg ((one_le_div hε).mpr (by linarith))
        have hlt := Nat.ceil_lt_add_one (show 0 ≤ 2 * Real.log (4 / ε) by positivity)
        linarith
    have hlog_le_ze : Real.log (ζ / ε) ≤ ζ / ε := by
      linarith [Real.log_le_sub_one_of_pos (show 0 < ζ / ε by positivity)]
    have h4zp_le : 4 * ζ * (ampPolyP ε : ℝ) ≤ 36 * (ζ / ε) ^ 2 := by
      have hζ_le : ζ ≤ ζ / ε := by rw [le_div_iff₀ hε]; nlinarith
      have h3 : 3 * (Real.log (ζ / ε) + 2) ≤ 9 * (ζ / ε) := by linarith
      calc 4 * ζ * (ampPolyP ε : ℝ)
          ≤ 4 * (ζ / ε) * (9 * (ζ / ε)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hζ_le (by norm_num))
              (hp_le.trans h3) (Nat.cast_nonneg _) (by positivity)
        _ = 36 * (ζ / ε) ^ 2 := by ring
    have hlog4zp : Real.log (4 * ζ * (ampPolyP ε : ℝ)) + 1 ≤ 3 * (Real.log (ζ / ε) + 2) := by
      have hp1 : (1 : ℝ) ≤ ampPolyP ε := Nat.one_le_cast.mpr (le_max_left 1 _)
      have hle := Real.log_le_log (by positivity) h4zp_le
      have hrhs : Real.log (36 * (ζ / ε) ^ 2) = Real.log 36 + 2 * Real.log (ζ / ε) := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
      rw [hrhs] at hle
      have hlog36 : Real.log 36 ≤ 4 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
        have h27 : (2.7 : ℝ) ^ 4 < Real.exp 1 ^ 4 :=
          pow_lt_pow_left₀ he (by norm_num) (by norm_num)
        linarith [show (36 : ℝ) ≤ (2.7 : ℝ) ^ 4 by norm_num]
      linarith
    have hsq : (4 * Real.sqrt (Real.log (4 * ζ * (ampPolyP ε : ℝ)) + 1)) ^ 2 ≤
        (8 * (Real.log (ζ / ε) + 2)) ^ 2 := by
      have hp1 : (1 : ℝ) ≤ ampPolyP ε := Nat.one_le_cast.mpr (le_max_left 1 _)
      have hnn : 0 ≤ Real.log (4 * ζ * (ampPolyP ε : ℝ)) + 1 := by
        linarith [Real.log_nonneg (show 1 ≤ 4 * ζ * (ampPolyP ε : ℝ) by nlinarith)]
      rw [mul_pow, Real.sq_sqrt hnn]
      nlinarith [sq_nonneg (Real.log (ζ / ε))]
    have habs := sq_le_sq.mp hsq
    rwa [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at habs

/-- Degree bound `2 * ampPolyD ζ ε + 1 ≤ 18 * ζ * (ln(ζ / ε) + 2)` (`O(ζ log(ζ / ε))`). -/
theorem ampPoly_deg_bound {ζ ε : ℝ} (hζ : 1 ≤ ζ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (2 * ampPolyD ζ ε + 1 : ℝ) ≤ 18 * ζ * (Real.log (ζ / ε) + 2) := by
  have he : (2.7 : ℝ) < Real.exp 1 := exp_one_gt_two_point_seven
  have hze1 : 1 ≤ ζ / ε := (one_le_div hε).mpr (by linarith)
  have hlog_nn : 0 ≤ Real.log (ζ / ε) := Real.log_nonneg hze1
  have hlog4 : Real.log 4 ≤ 2 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have hsq : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    nlinarith
  have hlog4e : Real.log (4 / ε) ≤ Real.log (ζ / ε) + 2 := by
    have h1 : 4 / ε ≤ 4 * (ζ / ε) := by rw [show 4 * (ζ / ε) = 4 * ζ / ε by ring]; gcongr; linarith
    calc Real.log (4 / ε) ≤ Real.log (4 * (ζ / ε)) := Real.log_le_log (by positivity) h1
      _ = Real.log 4 + Real.log (ζ / ε) := Real.log_mul (by norm_num) (by positivity)
      _ ≤ Real.log (ζ / ε) + 2 := by linarith
  have hp_le : (ampPolyP ε : ℝ) ≤ 3 * (Real.log (ζ / ε) + 2) := by
    dsimp only [ampPolyP]
    rcases max_cases 1 ⌈2 * Real.log (4 / ε)⌉₊ with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]; simp only [Nat.cast_one]; linarith
    · rw [h]
      have hlog4e_nn : 0 ≤ Real.log (4 / ε) := Real.log_nonneg ((one_le_div hε).mpr (by linarith))
      have hlt := Nat.ceil_lt_add_one (show 0 ≤ 2 * Real.log (4 / ε) by positivity)
      linarith
  have hm_le : (ampPolyM ζ : ℝ) ≤ ζ ^ 2 := by
    dsimp only [ampPolyM]
    rcases max_cases 1 ⌊ζ ^ 2 / 2⌋₊ with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]; simp only [Nat.cast_one]; exact one_le_pow₀ hζ
    · rw [h]; exact (Nat.floor_le (by positivity)).trans (by nlinarith)
  have hlog8 : Real.log 8 ≤ 3 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    have h27 : (2.7 : ℝ) ^ 3 < Real.exp 1 ^ 3 :=
      pow_lt_pow_left₀ he (by norm_num) (by norm_num)
    linarith [show (8 : ℝ) ≤ (2.7 : ℝ) ^ 3 by norm_num]
  have hlog2 : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]; linarith
  have hlog_arg : Real.log (8 * ζ * (2 : ℝ) ^ ampPolyP ε / ε) ≤ 5 * (Real.log (ζ / ε) + 2) := by
    rw [show 8 * ζ * (2 : ℝ) ^ ampPolyP ε / ε = 8 * (ζ / ε) * (2 : ℝ) ^ ampPolyP ε by ring,
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have hmul : (ampPolyP ε : ℝ) * Real.log 2 ≤ (ampPolyP ε : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg _)
    linarith
  have hrad :
      4 * (ampPolyP ε : ℝ) * (ampPolyM ζ : ℝ) * Real.log (8 * ζ * (2 : ℝ) ^ ampPolyP ε / ε) ≤
        (8 * ζ * (Real.log (ζ / ε) + 2)) ^ 2 := by
    have hlog_arg_nn : 0 ≤ Real.log (8 * ζ * (2 : ℝ) ^ ampPolyP ε / ε) := by
      apply Real.log_nonneg
      rw [one_le_div hε]
      have h2p : (1 : ℝ) ≤ (2 : ℝ) ^ ampPolyP ε := one_le_pow₀ (by norm_num)
      nlinarith
    have hpm : 4 * (ampPolyP ε : ℝ) * (ampPolyM ζ : ℝ) ≤
        12 * ζ ^ 2 * (Real.log (ζ / ε) + 2) := by
      have h1 : (ampPolyP ε : ℝ) * (ampPolyM ζ : ℝ) ≤
          (3 * (Real.log (ζ / ε) + 2)) * ζ ^ 2 :=
        mul_le_mul hp_le hm_le (Nat.cast_nonneg _) (by positivity)
      linarith
    calc 4 * (ampPolyP ε : ℝ) * (ampPolyM ζ : ℝ) * Real.log (8 * ζ * (2 : ℝ) ^ ampPolyP ε / ε)
        ≤ (12 * ζ ^ 2 * (Real.log (ζ / ε) + 2)) * (5 * (Real.log (ζ / ε) + 2)) :=
          mul_le_mul hpm hlog_arg hlog_arg_nn (by positivity)
      _ = 60 * ζ ^ 2 * (Real.log (ζ / ε) + 2) ^ 2 := by ring
      _ ≤ 64 * ζ ^ 2 * (Real.log (ζ / ε) + 2) ^ 2 := by
          nlinarith [sq_nonneg (ζ * (Real.log (ζ / ε) + 2))]
      _ = (8 * ζ * (Real.log (ζ / ε) + 2)) ^ 2 := by ring
  have hsqrt :
      Real.sqrt (4 * (ampPolyP ε : ℝ) * (ampPolyM ζ : ℝ) *
        Real.log (8 * ζ * (2 : ℝ) ^ ampPolyP ε / ε)) ≤
      8 * ζ * (Real.log (ζ / ε) + 2) := by
    calc Real.sqrt _
        ≤ Real.sqrt ((8 * ζ * (Real.log (ζ / ε) + 2)) ^ 2) := Real.sqrt_le_sqrt hrad
      _ = 8 * ζ * (Real.log (ζ / ε) + 2) := Real.sqrt_sq (by positivity)
  have hD_le : (ampPolyD ζ ε : ℝ) ≤ 8 * ζ * (Real.log (ζ / ε) + 2) + 1 := by
    have hlt := Nat.ceil_lt_add_one
      (Real.sqrt_nonneg (4 * (ampPolyP ε : ℝ) * (ampPolyM ζ : ℝ) *
        Real.log (8 * ζ * (2 : ℝ) ^ ampPolyP ε / ε)))
    dsimp only [ampPolyD]; linarith
  nlinarith

end Papers.arxiv_1908_06720

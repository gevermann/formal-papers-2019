module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Randazzo, "Arboretum for a
   generalization of Ramanujan polynomials", arXiv:1905.02083, https://arxiv.org/abs/1905.02083.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.WellKnown
public import PaperLib.Combinatorics.Enumerative.AssociatedStirling

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cayley, Ramanujan, Greg, and Shifted Generalized Ramanujan Polynomials

This module formalizes the univariate and multivariate polynomial families from Lucas Randazzo,
*"Arboretum for a generalization of Ramanujan polynomials"* (`arXiv:1905.02083v1`), together with
Ramanujan's double polynomial sequence $\psi_k(r, w)$, its formal exponential generating series,
and all recurrence, specialization, and change-of-variables identities relating these families.

## Main declarations

- `Papers.arxiv_1905_02083.cayleyPoly`: the Cayley refinement polynomials
  $C_n(y) \in \mathbb{Z}[y]$, with base cases `cayleyPoly_two`, `cayleyPoly_three`, and evaluation
  `cayleyPoly_eval_one`.
- `Papers.arxiv_1905_02083.ramanujanPoly`: the bivariate Ramanujan polynomials
  $P_n(x, y) \in \mathbb{Z}[x, y]$, with specialization `ramanujanPoly_eval_zero_y`
  ($P_n(0, y) = C_n(y)$) and evaluation `ramanujanPoly_eval_x_one` ($P_n(x, 1) = (x + n)^{n-1}$).
- `Papers.arxiv_1905_02083.ramanujanPsi`, `Papers.arxiv_1905_02083.ramanujanSeriesLHS`:
  Ramanujan's double sequence $\psi_k(r, w)$ and formal power series identity
  `ramanujanSeriesLHS_eq_sum_ramanujanPsi`.
- `Papers.arxiv_1905_02083.genRamanujanPoly`: the four-variable generalized Ramanujan
  polynomials $Q_n(x, y, z, t)$, with `genRamanujanPoly_eval_one_zero` ($Q_n(x, y, 1, 0) = P_n$).
- `Papers.arxiv_1905_02083.gregTreePoly`, `Papers.arxiv_1905_02083.gregTreePolyRaw`:
  the corrected Greg tree polynomials $H_n(y)$ with `gregTreePoly_succ_eq_genRamanujanPoly`, and
  the literal raw recurrence `gregTreePolyRaw` from the paper.
- `Papers.arxiv_1905_02083.shiftGenRamanujanPoly`: the shifted four-variable polynomials
  $R_n(x, y, z, t) = Q_n(x, y + 1, z, t - 1)$, with recurrence `shiftGenRamanujanPoly_succ`,
  specializations `shiftGenRamanujanPoly_eval_one_one`,
  `shiftGenRamanujanPoly_eval_doubleFactorial`, `shiftGenRamanujanPoly_eval_ward` (via
  `Nat.stirlingSecondAssoc2`), and `shiftGenRamanujanPoly_change_prop`.

## Source correspondence

- Section 1 (Eqs. (1)–(2)): `cayleyPoly`, `ramanujanPoly`,
  `ramanujanPsi`, `ramanujanSeriesLHS`, `ramanujanSeriesLHS_eq_sum_ramanujanPsi`,
  `ramanujanPoly_eq_sum_ramanujanPsi`, `cayleyPoly_eval_one`, `genRamanujanPoly`.
- Section 2 (Definition 2.6, Eqs. (3)–(4), Definition 2.8, Eq. (6)):
  `gregTreePoly`, `gregTreePolyRaw`, `gregTreePoly_succ_eq_genRamanujanPoly`,
  `shiftGenRamanujanPoly`, `shiftGenRamanujanPoly_eval_one_one`,
  `shiftGenRamanujanPoly_eval_doubleFactorial`, `shiftGenRamanujanPoly_eval_ward`.
- Section 3 (Eq. (9)): `shiftGenRamanujanPoly_succ`.
- Section 5 (change of variables following Proposition 5.1): `shiftGenRamanujanPoly_change_prop`.

## Formalization notes

Three algebraic formulas in `arXiv:1905.02083v1` contain index/variable shifts relative to the
recurrences:
1. Section 1 asserts $Q_n(x, y, 0, 1) = P_n(x, y)$, whereas the recurrence (Eq. (2)) gives
   $Q_n(x, y, 1, 0) = P_n(x, y)$ (`genRamanujanPoly_eval_one_zero`).
2. Definition 2.6 / Eq. (3) writes $(2n - 1 + (n + 1) y) H_n(x) + (1 + y)^2 H_n'(x)$ instead of
   $(2n - 1 + (n - 1) y) H_n(y) + (1 + y)^2 H_n'(y)$; we formalize the corrected sequence as
   `gregTreePoly` and preserve the literal recurrence coefficient as `gregTreePolyRaw`.
3. Section 2 asserts $R_n(1, y, 1, 1) = H_n(y)$, whereas the true identity is
   $R_n(1, y, 1, 1) = H_{n + 1}(y)$ (`shiftGenRamanujanPoly_eval_one_one`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1905_02083

open Finset MvPolynomial

/-! ### Cayley tree polynomials $C_n$ -/

/-- The univariate Cayley tree refinement polynomial $C_n(y) \in \mathbb{Z}[y]$, defined by
$C_1(y) = 1$ and $C_{n+1}(y) = n(1 + y) C_n(y) + y^2 C_n'(y)$ for $n \ge 1$ (with $C_0 = 0$). -/
def cayleyPoly : ℕ → Polynomial ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 =>
      Polynomial.C ((n + 1 : ℕ) : ℤ) * (1 + Polynomial.X) * cayleyPoly (n + 1) +
        Polynomial.X ^ 2 * Polynomial.derivative (cayleyPoly (n + 1))

/-- Pattern-matching characterization of `cayleyPoly`. -/
theorem cayleyPoly_def (n : ℕ) :
    cayleyPoly n =
      match n with
      | 0 => 0
      | 1 => 1
      | n + 2 =>
          Polynomial.C ((n + 1 : ℕ) : ℤ) * (1 + Polynomial.X) * cayleyPoly (n + 1) +
            Polynomial.X ^ 2 * Polynomial.derivative (cayleyPoly (n + 1)) := by
  rcases n with _ | _ | n <;> rfl

@[simp, grind =]
theorem cayleyPoly_zero : cayleyPoly 0 = 0 := rfl

@[simp, grind =]
theorem cayleyPoly_one : cayleyPoly 1 = 1 := rfl

@[simp, grind =]
theorem cayleyPoly_add_two (n : ℕ) :
    cayleyPoly (n + 2) =
      Polynomial.C ((n + 1 : ℕ) : ℤ) * (1 + Polynomial.X) * cayleyPoly (n + 1) +
        Polynomial.X ^ 2 * Polynomial.derivative (cayleyPoly (n + 1)) := rfl

/-- Recurrence $C_{n+1}(y) = n(1 + y) C_n(y) + y^2 C_n'(y)$ for $n \ge 1$. -/
theorem cayleyPoly_succ {n : ℕ} (hn : 1 ≤ n) :
    cayleyPoly (n + 1) =
      Polynomial.C (n : ℤ) * (1 + Polynomial.X) * cayleyPoly n +
        Polynomial.X ^ 2 * Polynomial.derivative (cayleyPoly n) := by
  cases n with
  | zero => omega
  | succ m => rfl

/-- Explicit value $C_2(y) = y + 1$. -/
theorem cayleyPoly_two : cayleyPoly 2 = Polynomial.X + 1 := by
  change cayleyPoly (0 + 2) = _
  simp only [cayleyPoly_add_two, cayleyPoly_one, zero_add, Nat.cast_one, map_one, one_mul,
    mul_one, Polynomial.derivative_one, mul_zero, add_zero]
  ring

/-- Explicit value $C_3(y) = 3 y^2 + 4 y + 2$. -/
theorem cayleyPoly_three :
    cayleyPoly 3 = 3 * Polynomial.X ^ 2 + 4 * Polynomial.X + 2 := by
  change cayleyPoly (1 + 2) = _
  rw [cayleyPoly_add_two, cayleyPoly_two]
  simp only [Polynomial.derivative_add, Polynomial.derivative_X, Polynomial.derivative_one,
    add_zero, map_natCast]
  push_cast; ring

/-! ### Bivariate Ramanujan polynomials $P_n$ -/

/-- The bivariate Ramanujan polynomial $P_n(x, y)$ in `MvPolynomial (Fin 2) ℤ` with $x = X_0$ and
$y = X_1$, defined by $P_1 = 1$ and $P_{n+1}(x, y) = (x + n + n y) P_n + y^2 \partial_y P_n$ for
$n \ge 1$ (with $P_0 = 0$). -/
def ramanujanPoly : ℕ → MvPolynomial (Fin 2) ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 =>
      (X 0 + C ((n + 1 : ℕ) : ℤ) + X 1 * C ((n + 1 : ℕ) : ℤ)) * ramanujanPoly (n + 1) +
        X 1 ^ 2 * pderiv 1 (ramanujanPoly (n + 1))

/-- Pattern-matching characterization of `ramanujanPoly`. -/
theorem ramanujanPoly_def (n : ℕ) :
    ramanujanPoly n =
      match n with
      | 0 => 0
      | 1 => 1
      | n + 2 =>
          (X 0 + C ((n + 1 : ℕ) : ℤ) + X 1 * C ((n + 1 : ℕ) : ℤ)) * ramanujanPoly (n + 1) +
            X 1 ^ 2 * pderiv 1 (ramanujanPoly (n + 1)) := by
  rcases n with _ | _ | n <;> rfl

@[simp, grind =]
theorem ramanujanPoly_zero : ramanujanPoly 0 = 0 := rfl

@[simp, grind =]
theorem ramanujanPoly_one : ramanujanPoly 1 = 1 := rfl

@[simp, grind =]
theorem ramanujanPoly_add_two (n : ℕ) :
    ramanujanPoly (n + 2) =
      (X 0 + C ((n + 1 : ℕ) : ℤ) + X 1 * C ((n + 1 : ℕ) : ℤ)) * ramanujanPoly (n + 1) +
        X 1 ^ 2 * pderiv 1 (ramanujanPoly (n + 1)) := rfl

/-- Recurrence $P_{n+1}(x, y) = (x + n + n y) P_n(x, y) + y^2 \partial_y P_n(x, y)$ for
$n \ge 1$. -/
theorem ramanujanPoly_succ {n : ℕ} (hn : 1 ≤ n) :
    ramanujanPoly (n + 1) =
      (X 0 + C (n : ℤ) + X 1 * C (n : ℤ)) * ramanujanPoly n +
        X 1 ^ 2 * pderiv 1 (ramanujanPoly n) := by
  cases n with
  | zero => omega
  | succ m => rfl

/-- Explicit value $P_2(x, y) = x + y + 1$. -/
theorem ramanujanPoly_two : ramanujanPoly 2 = X 0 + X 1 + 1 := by
  change ramanujanPoly (0 + 2) = _
  simp only [ramanujanPoly_add_two, ramanujanPoly_one, zero_add, Nat.cast_one, map_one,
    pderiv_one, mul_zero, add_zero, mul_one]
  ring

/-- Explicit value $P_3(x, y) = x^2 + 3 x y + 3 y^2 + 3 x + 4 y + 2$. -/
theorem ramanujanPoly_three :
    ramanujanPoly 3 = X 0 ^ 2 + 3 * X 0 * X 1 + 3 * X 1 ^ 2 + 3 * X 0 + 4 * X 1 + 2 := by
  change ramanujanPoly (1 + 2) = _
  rw [ramanujanPoly_add_two, ramanujanPoly_two]
  simp only [map_add, pderiv_X_self, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
    Derivation.map_one_eq_zero, zero_add, add_zero, map_natCast]
  push_cast; ring

private lemma derivative_eval₂_zero_y (p : MvPolynomial (Fin 2) ℤ) :
    Polynomial.derivative (eval₂ Polynomial.C ![0, Polynomial.X] p) =
      eval₂ Polynomial.C ![0, Polynomial.X] (pderiv 1 p) := by
  induction p using MvPolynomial.induction_on with
  | C r => rw [eval₂_C, Polynomial.derivative_C, pderiv_C, eval₂_zero]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    fin_cases i
    · simp
    · simp [hp]; ring

/-- Specialization $P_n(0, y) = C_n(y)$ for all $n \in \mathbb{N}$. -/
theorem ramanujanPoly_eval_zero_y (n : ℕ) :
    eval₂ Polynomial.C ![0, Polynomial.X] (ramanujanPoly n) = cayleyPoly n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · simp
    · simp
    · rw [ramanujanPoly_add_two, cayleyPoly_add_two]
      have hsub : n + 1 < n + 2 := Nat.lt_succ_self _
      simp only [eval₂_add, eval₂_mul, eval₂_X, Matrix.cons_val_zero, eval₂_C,
        Matrix.cons_val_one, eval₂_pow, ← derivative_eval₂_zero_y, ih _ hsub]
      ring

/-! ### Ramanujan's double sequence $\psi_k(r, w)$ and generating series -/

/-- Ramanujan's polynomial sequence $\psi_k(r, w) \in \mathbb{Z}[w]$ (1-indexed in $k$, with
$\psi_0(r, w) = 0$), satisfying $\psi_1(0, w) = 1$, $\psi_k(0, w) = 0$ for $k \neq 1$, and
$\psi_{k+1}(r+1, w) = (w - 1) \psi_{k+1}(r, w - 1) + (r + k) \psi_k(r, w - 1)$. -/
def ramanujanPsi (r k : ℕ) : Polynomial ℤ :=
  match r with
  | 0 => if k = 1 then 1 else 0
  | r + 1 =>
      match k with
      | 0 => 0
      | k + 1 =>
          (Polynomial.X - 1) * (ramanujanPsi r (k + 1)).comp (Polynomial.X - 1) +
            Polynomial.C ((r + k : ℕ) : ℤ) * (ramanujanPsi r k).comp (Polynomial.X - 1)

/-- Pattern-matching characterization of `ramanujanPsi`. -/
theorem ramanujanPsi_def (r k : ℕ) :
    ramanujanPsi r k =
      match r, k with
      | _, 0 => 0
      | 0, 1 => 1
      | 0, _ + 2 => 0
      | r + 1, k + 1 =>
          (Polynomial.X - 1) * (ramanujanPsi r (k + 1)).comp (Polynomial.X - 1) +
            Polynomial.C ((r + k : ℕ) : ℤ) * (ramanujanPsi r k).comp (Polynomial.X - 1) := by
  cases r <;> rcases k with _ | _ | k <;> rfl

@[simp, grind =]
theorem ramanujanPsi_zero_right (r : ℕ) : ramanujanPsi r 0 = 0 := by
  cases r <;> rfl

@[simp, grind =]
theorem ramanujanPsi_zero_one : ramanujanPsi 0 1 = 1 := rfl

@[simp, grind =]
theorem ramanujanPsi_zero_add_two (k : ℕ) : ramanujanPsi 0 (k + 2) = 0 := rfl

@[simp, grind =]
theorem ramanujanPsi_add_one_add_one (r k : ℕ) :
    ramanujanPsi (r + 1) (k + 1) =
      (Polynomial.X - 1) * (ramanujanPsi r (k + 1)).comp (Polynomial.X - 1) +
        Polynomial.C ((r + k : ℕ) : ℤ) * (ramanujanPsi r k).comp (Polynomial.X - 1) := rfl

/-- Vanishing $\psi_k(r, w) = 0$ for all $k > r + 1$. -/
theorem ramanujanPsi_eq_zero_of_lt : ∀ {r k : ℕ}, r + 1 < k → ramanujanPsi r k = 0
  | 0, 0, h => by omega
  | 0, 1, h => by omega
  | 0, _ + 2, _ => rfl
  | r + 1, 0, _ => ramanujanPsi_zero_right (r + 1)
  | r + 1, k + 1, h => by
    rw [ramanujanPsi_add_one_add_one,
      ramanujanPsi_eq_zero_of_lt (by omega : r + 1 < k + 1),
      ramanujanPsi_eq_zero_of_lt (by omega : r + 1 < k)]
    simp

/-- Explicit value $\psi_1(1, w) = w - 1$. -/
theorem ramanujanPsi_one_one : ramanujanPsi 1 1 = Polynomial.X - 1 := by simp

/-- Explicit value $\psi_2(1, w) = 1$. -/
theorem ramanujanPsi_one_two : ramanujanPsi 1 2 = 1 := by simp

/-- Explicit value $\psi_1(2, w) = w^2 - 3 w + 2$. -/
theorem ramanujanPsi_two_one :
    ramanujanPsi 2 1 = Polynomial.X ^ 2 - 3 * Polynomial.X + 2 := by
  change ramanujanPsi (1 + 1) (0 + 1) = _
  rw [ramanujanPsi_add_one_add_one, ramanujanPsi_one_one, ramanujanPsi_zero_right]
  simp only [Polynomial.zero_comp, mul_zero, add_zero, Polynomial.sub_comp, Polynomial.X_comp,
    Polynomial.one_comp]
  ring

private lemma pderiv_one_polynomial_aeval_zero_add (a : MvPolynomial (Fin 2) ℤ)
    (h : pderiv 1 a = 0) (p : Polynomial ℤ) :
    pderiv 1 (Polynomial.aeval a p) = 0 := by
  induction p using Polynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | monomial n r =>
    simp only [map_mul, Polynomial.aeval_C, algebraMap_eq, map_pow, Polynomial.aeval_X, pderiv_mul,
      pderiv_C, zero_mul, zero_add, pderiv_pow, h, mul_zero]

/-- Expansion $P_n(x, y) = \sum_{k=0}^{n-1} \psi_{k+1}(n - 1, x + n) y^k$ for $n \ge 1$. -/
theorem ramanujanPoly_eq_sum_ramanujanPsi (n : ℕ) (hn : 1 ≤ n) :
    ramanujanPoly n =
      ∑ k ∈ Finset.range n,
        Polynomial.aeval (X 0 + C (n : ℤ)) (ramanujanPsi (n - 1) (k + 1)) * X 1 ^ k := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rcases Nat.exists_eq_add_of_le hn with ⟨r, rfl⟩
    rw [show 1 + r = r + 1 by omega] at ih ⊢
    let A : ℕ → MvPolynomial (Fin 2) ℤ := fun k ↦
      Polynomial.aeval (X 0 + C ((r + 1 : ℕ) : ℤ)) (ramanujanPsi r (k + 1))
    have hA_pderiv : ∀ k, pderiv 1 (A k) = 0 := fun k ↦
      pderiv_one_polynomial_aeval_zero_add _ (by simp) _
    have hA_zero : A (r + 1) = 0 := by
      simp [A, ramanujanPsi_eq_zero_of_lt (by omega : r + 1 < r + 2)]
    rw [ramanujanPoly_succ (by omega : 1 ≤ r + 1), ih]
    simp only [Nat.add_sub_cancel]
    have hpderiv :
        pderiv 1 (∑ k ∈ Finset.range (r + 1), A k * X 1 ^ k) =
          ∑ k ∈ Finset.range (r + 1), (C (k : ℤ) * A k) * X 1 ^ (k - 1) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pderiv_mul, hA_pderiv k, zero_mul, zero_add, pderiv_pow, pderiv_X_self, mul_one,
        ← smul_eq_C_mul, zsmul_eq_mul]
      push_cast
      ring
    have hx2 :
        X 1 ^ 2 * ∑ k ∈ Finset.range (r + 1), (C (k : ℤ) * A k) * X 1 ^ (k - 1) =
          ∑ k ∈ Finset.range (r + 1), (C (k : ℤ) * A k) * X 1 ^ (k + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rcases k with _ | k
      · simp
      · rw [Nat.add_sub_cancel]; ring
    rw [hpderiv, hx2, add_mul (X 0 + C ((r + 1 : ℕ) : ℤ))]
    change
      (X 0 + C ((r + 1 : ℕ) : ℤ)) * (∑ k ∈ Finset.range (r + 1), A k * X 1 ^ k) +
        X 1 * C ((r + 1 : ℕ) : ℤ) * (∑ k ∈ Finset.range (r + 1), A k * X 1 ^ k) +
        (∑ k ∈ Finset.range (r + 1), (C (k : ℤ) * A k) * X 1 ^ (k + 1)) = _
    rw [Finset.mul_sum, Finset.mul_sum]
    have hfirst :
        (∑ k ∈ Finset.range (r + 1), (X 0 + C ((r + 1 : ℕ) : ℤ)) * (A k * X 1 ^ k)) =
          ∑ m ∈ Finset.range (r + 2), (X 0 + C ((r + 1 : ℕ) : ℤ)) * A m * X 1 ^ m := by
      rw [Finset.sum_range_succ _ (r + 1), hA_zero, mul_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hsecond :
        (∑ k ∈ Finset.range (r + 1), X 1 * C ((r + 1 : ℕ) : ℤ) * (A k * X 1 ^ k)) +
          ∑ k ∈ Finset.range (r + 1), (C (k : ℤ) * A k) * X 1 ^ (k + 1) =
          ∑ m ∈ Finset.range (r + 2),
            (if m = 0 then (0 : MvPolynomial (Fin 2) ℤ)
              else C ((r + m : ℕ) : ℤ) * A (m - 1)) * X 1 ^ m := by
      rw [← Finset.sum_add_distrib, Finset.sum_range_succ' _ (r + 1), ite_eq_left rfl, zero_mul,
        add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel, pow_succ,
        show C ((r + (k + 1) : ℕ) : ℤ) = C ((r + 1 : ℕ) : ℤ) + C (k : ℤ) by
          push_cast; simp only [map_add]; ring]
      ring
    rw [add_assoc, hfirst, hsecond, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← add_mul]
    congr 1
    rw [ramanujanPsi_add_one_add_one]
    simp only [map_add, map_mul, map_sub, Polynomial.aeval_X, map_one, Polynomial.aeval_C,
      algebraMap_eq, Polynomial.aeval_comp, Nat.cast_add, Nat.cast_one, add_sub_assoc, sub_self,
      add_zero]
    rcases m with _ | m
    · simp only [A, ramanujanPsi_zero_right, map_zero, mul_zero, add_zero]
      push_cast; simp only [map_add, map_one]; ring
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      simp only [A, Nat.add_assoc, Nat.cast_add, Nat.cast_one, map_add, map_one]

private def lhsTerm (m k : ℕ) : ℚ :=
  (-1 : ℚ) ^ (m - k) / ((k.factorial * (m - k).factorial : ℕ) : ℚ)

/-- Formal power series in $u$ over $\mathbb{Q}[w]$ representing
$\sum_{k=0}^{\infty} \frac{(w + k)^{r + k} e^{-u(w + k)} u^k}{k!}$. -/
def ramanujanSeriesLHS (r : ℕ) : PowerSeries (Polynomial ℚ) :=
  PowerSeries.mk fun m ↦
    ∑ k ∈ Finset.range (m + 1),
      ((-1 : ℚ) ^ (m - k) / ((k.factorial * (m - k).factorial : ℕ) : ℚ)) •
        (Polynomial.X + Polynomial.C (k : ℚ)) ^ (r + m)

@[simp, grind =]
theorem coeff_ramanujanSeriesLHS (r m : ℕ) :
    PowerSeries.coeff m (ramanujanSeriesLHS r) =
      ∑ k ∈ Finset.range (m + 1),
        ((-1 : ℚ) ^ (m - k) / ((k.factorial * (m - k).factorial : ℕ) : ℚ)) •
          (Polynomial.X + Polynomial.C (k : ℚ)) ^ (r + m) :=
  PowerSeries.coeff_mk _ _

private lemma coeff_ramanujanSeriesLHS_eq_lhsTerm (r m : ℕ) :
    PowerSeries.coeff m (ramanujanSeriesLHS r) =
      ∑ k ∈ Finset.range (m + 1),
        lhsTerm m k • (Polynomial.X + Polynomial.C (k : ℚ)) ^ (r + m) := by
  simp only [coeff_ramanujanSeriesLHS, lhsTerm]

/-- Coefficientwise agreement of `ramanujanSeriesLHS r` with the truncated exponential series up to
any order $N \ge m$. -/
theorem coeff_ramanujanSeriesLHS_eq_coeff_sum (r m N : ℕ) (hmN : m ≤ N) :
    PowerSeries.coeff m (ramanujanSeriesLHS r) =
      PowerSeries.coeff m
        (∑ k ∈ Finset.range (N + 1),
          PowerSeries.C
            (((Polynomial.X + Polynomial.C (k : ℚ)) ^ (r + k)) *
              Polynomial.C (1 / (k.factorial : ℚ))) *
            PowerSeries.rescale (-(Polynomial.X + Polynomial.C (k : ℚ)))
              (PowerSeries.exp (Polynomial ℚ)) *
            PowerSeries.X ^ k) := by
  rw [coeff_ramanujanSeriesLHS, map_sum]
  have hterm : ∀ k ∈ Finset.range (N + 1),
      PowerSeries.coeff m (PowerSeries.C (((Polynomial.X + Polynomial.C (k : ℚ)) ^ (r + k)) *
            Polynomial.C (1 / (k.factorial : ℚ))) *
          PowerSeries.rescale (-(Polynomial.X + Polynomial.C (k : ℚ)))
            (PowerSeries.exp (Polynomial ℚ)) * PowerSeries.X ^ k) =
        if k ≤ m then ((-1 : ℚ) ^ (m - k) / ((k.factorial * (m - k).factorial : ℕ) : ℚ)) •
            (Polynomial.X + Polynomial.C (k : ℚ)) ^ (r + m) else 0 := by
    intro k _
    rw [PowerSeries.coeff_mul_X_pow']
    split_ifs with hkm
    · rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
        Polynomial.smul_eq_C_mul, neg_pow,
        show (algebraMap ℚ (Polynomial ℚ)) (1 / ((m - k).factorial : ℚ)) =
          Polynomial.C (1 / ((m - k).factorial : ℚ)) by rfl,
        show (-1 : Polynomial ℚ) ^ (m - k) = Polynomial.C ((-1 : ℚ) ^ (m - k)) by simp]
      have hpow : (Polynomial.X + Polynomial.C (k : ℚ)) ^ (r + k) *
          (Polynomial.X + Polynomial.C (k : ℚ)) ^ (m - k) =
          (Polynomial.X + Polynomial.C (k : ℚ)) ^ (r + m) := by
        rw [← pow_add, show r + k + (m - k) = r + m by omega]
      calc _ = (Polynomial.C (1 / (k.factorial : ℚ)) * Polynomial.C ((-1 : ℚ) ^ (m - k)) *
            Polynomial.C (1 / ((m - k).factorial : ℚ))) *
            ((Polynomial.X + Polynomial.C (k : ℚ)) ^ (r + k) *
              (Polynomial.X + Polynomial.C (k : ℚ)) ^ (m - k)) := by ring
        _ = _ := by rw [hpow, ← Polynomial.C_mul, ← Polynomial.C_mul]; congr 2; push_cast; ring
    · rfl
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter,
    show (Finset.range (N + 1)).filter (fun k ↦ k ≤ m) = Finset.range (m + 1) by
      ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega]

private def fwdDiff (p : Polynomial ℚ) : Polynomial ℚ :=
  p.comp (Polynomial.X + 1) - p

private lemma fwdDiff_iterate_add : ∀ (m : ℕ) (p q : Polynomial ℚ),
    fwdDiff^[m] (p + q) = fwdDiff^[m] p + fwdDiff^[m] q
  | 0, _, _ => rfl
  | m + 1, p, q => by
    have ha : fwdDiff (p + q) = fwdDiff p + fwdDiff q := by
      simp only [fwdDiff, Polynomial.add_comp]; ring
    rw [Function.iterate_succ_apply, ha, fwdDiff_iterate_add m, ← Function.iterate_succ_apply,
      ← Function.iterate_succ_apply]

private lemma fwdDiff_iterate_smul : ∀ (m : ℕ) (c : ℚ) (p : Polynomial ℚ),
    fwdDiff^[m] (c • p) = c • fwdDiff^[m] p
  | 0, _, _ => rfl
  | m + 1, c, p => by
    have hs : fwdDiff (c • p) = c • fwdDiff p := by
      simp only [fwdDiff, Polynomial.smul_eq_C_mul, Polynomial.mul_comp, Polynomial.C_comp]; ring
    rw [Function.iterate_succ_apply, hs, fwdDiff_iterate_smul m, ← Function.iterate_succ_apply]

private lemma fwdDiff_iterate_eq_sum (m : ℕ) (p : Polynomial ℚ) :
    fwdDiff^[m] p =
      ∑ k ∈ Finset.range (m + 1),
        ((-1 : ℚ) ^ (m - k) * (m.choose k : ℚ)) • p.comp (Polynomial.X + Polynomial.C (k : ℚ)) := by
  induction m generalizing p with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, fwdDiff, Polynomial.sum_comp]
    have hcomp : ∀ k : ℕ, (p.comp (Polynomial.X + Polynomial.C (k : ℚ))).comp (Polynomial.X + 1) =
        p.comp (Polynomial.X + Polynomial.C ((k + 1 : ℕ) : ℚ)) := fun k ↦ by
      rw [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
        Nat.cast_add, Nat.cast_one, Polynomial.C_add, Polynomial.C_1]
      congr 1; ring
    have hcongr :
        (∑ k ∈ Finset.range (m + 1),
            (((-1 : ℚ) ^ (m - k) * (m.choose k : ℚ)) •
              p.comp (Polynomial.X + Polynomial.C (k : ℚ))).comp (Polynomial.X + 1)) =
          ∑ k ∈ Finset.range (m + 1), ((-1 : ℚ) ^ (m - k) * (m.choose k : ℚ)) •
            p.comp (Polynomial.X + Polynomial.C ((k + 1 : ℕ) : ℚ)) := by
      refine Finset.sum_congr rfl fun k _ ↦ by
        rw [Polynomial.smul_eq_C_mul, Polynomial.mul_comp, Polynomial.C_comp,
          ← Polynomial.smul_eq_C_mul, hcomp]
    rw [hcongr, Finset.sum_range_succ _ m, Finset.sum_range_succ' _ m]
    conv_rhs => rw [Finset.sum_range_succ, Finset.sum_range_succ']
    have hmid :
        (∑ k ∈ Finset.range m, ((-1 : ℚ) ^ (m - k) * (m.choose k : ℚ)) •
            p.comp (Polynomial.X + Polynomial.C ((k + 1 : ℕ) : ℚ))) -
          ∑ k ∈ Finset.range m, ((-1 : ℚ) ^ (m - (k + 1)) * (m.choose (k + 1) : ℚ)) •
            p.comp (Polynomial.X + Polynomial.C ((k + 1 : ℕ) : ℚ)) =
          ∑ k ∈ Finset.range m,
            ((-1 : ℚ) ^ (m + 1 - (k + 1)) * ((m + 1).choose (k + 1) : ℚ)) •
              p.comp (Polynomial.X + Polynomial.C ((k + 1 : ℕ) : ℚ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k < m := Finset.mem_range.mp hk
      rw [← sub_smul]
      congr 1
      have hpow : (-1 : ℚ) ^ (m - k) = -((-1 : ℚ) ^ (m - (k + 1))) := by
        rw [show m - k = (m - (k + 1)) + 1 by omega, pow_succ]; ring
      rw [Nat.add_sub_add_right, Nat.choose_succ_succ, Nat.cast_add, hpow]; ring
    simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one, Nat.sub_zero,
      Nat.choose_zero_right, Nat.cast_zero, Polynomial.C_0, add_zero, one_smul]
    rw [← hmid, pow_succ, mul_neg_one, neg_smul]
    abel

private lemma coeff_X_add_one_pow (j k : ℕ) :
    ((Polynomial.X + 1 : Polynomial ℚ) ^ j).coeff k = (j.choose k : ℚ) := by
  rw [add_pow]
  simp only [one_pow, mul_one, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow_mul']
  by_cases hkj : k ≤ j
  · rw [Finset.sum_eq_single k (fun i _ hik ↦ by
        rw [← Polynomial.C_eq_natCast, Polynomial.coeff_C]
        split_ifs <;> simp_all [Nat.sub_eq_zero_iff_le]
        omega)
      (fun hk ↦ False.elim (hk (Finset.mem_range.mpr (by omega))))]
    simp
  · rw [Finset.sum_eq_zero, Nat.choose_eq_zero_of_lt (by omega)]
    · simp
    · intro i hi
      have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [← Polynomial.C_eq_natCast, Polynomial.coeff_C]
      split_ifs <;> simp_all
      omega

private lemma fwdDiff_degree_lt {d : ℕ} {p : Polynomial ℚ}
    (hp : p.degree < ((d + 1 : ℕ) : WithBot ℕ)) :
    (fwdDiff p).degree < (d : WithBot ℕ) := by
  rw [Polynomial.degree_lt_iff_coeff_zero] at hp ⊢
  intro k hk
  have hp_sum : p = ∑ j ∈ Finset.range (d + 1), Polynomial.C (p.coeff j) * Polynomial.X ^ j := by
    ext n
    rw [Polynomial.finsetSum_coeff]
    by_cases hn : n < d + 1
    · rw [Finset.sum_eq_single n (fun j _ hjn ↦ by
          rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right hjn.symm])
        (fun h ↦ False.elim (h (Finset.mem_range.mpr hn)))]
      simp
    · rw [hp n (by omega), Finset.sum_eq_zero]
      intro j hj
      have hjd : j < d + 1 := Finset.mem_range.mp hj
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]
  rw [hp_sum, fwdDiff, Polynomial.sum_comp, ← Finset.sum_sub_distrib, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, ← mul_sub,
    Polynomial.coeff_C_mul, Polynomial.coeff_sub, coeff_X_add_one_pow, Polynomial.coeff_X_pow]
  rcases eq_or_ne j k with rfl | hjk
  · simp
  · rw [Nat.choose_eq_zero_of_lt (by omega : j < k), ite_eq_right (Ne.symm hjk), Nat.cast_zero,
      sub_self, mul_zero]

private lemma fwdDiff_iterate_eq_zero_of_degree_lt :
    ∀ {d : ℕ} {p : Polynomial ℚ}, p.degree < (d : WithBot ℕ) → fwdDiff^[d] p = 0
  | 0, p, hp => by
    have hp0 : p = 0 := by
      rw [Polynomial.degree_lt_iff_coeff_zero] at hp
      ext k; exact hp k (Nat.zero_le k)
    simp [hp0]
  | d + 1, p, hp => by
    rw [Function.iterate_succ_apply]
    exact fwdDiff_iterate_eq_zero_of_degree_lt (fwdDiff_degree_lt hp)

private lemma fwdDiff_iterate_X_pow :
    ∀ m : ℕ, fwdDiff^[m] (Polynomial.X ^ m) = Polynomial.C (m.factorial : ℚ)
  | 0 => by simp
  | m + 1 => by
    have hq_deg :
        (fwdDiff (Polynomial.X ^ (m + 1)) - ((m + 1 : ℕ) : ℚ) • Polynomial.X ^ m).degree <
          (m : WithBot ℕ) := by
      rw [Polynomial.degree_lt_iff_coeff_zero]
      intro k hk
      rw [Polynomial.coeff_sub, fwdDiff, Polynomial.pow_comp, Polynomial.X_comp,
        Polynomial.coeff_sub, coeff_X_add_one_pow, Polynomial.coeff_X_pow,
        AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_X_pow]
      rcases eq_or_lt_of_le hk with rfl | hlt
      · simp [Nat.choose_succ_self_right]
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with rfl | hlt2
        · simp
        · rw [ite_eq_right (by omega : k ≠ m + 1), ite_eq_right (by omega : k ≠ m),
            Nat.choose_eq_zero_of_lt hlt2]
          simp
    have hfd :
        fwdDiff (Polynomial.X ^ (m + 1)) =
          ((m + 1 : ℕ) : ℚ) • Polynomial.X ^ m +
            (fwdDiff (Polynomial.X ^ (m + 1)) - ((m + 1 : ℕ) : ℚ) • Polynomial.X ^ m) := by
      ring
    rw [Function.iterate_succ_apply, hfd, fwdDiff_iterate_add, fwdDiff_iterate_smul,
      fwdDiff_iterate_X_pow m, fwdDiff_iterate_eq_zero_of_degree_lt hq_deg, add_zero,
      Polynomial.smul_eq_C_mul, ← Polynomial.C_mul, Nat.factorial_succ, Nat.cast_mul]

private lemma ramanujanSeriesLHS_zero :
    ramanujanSeriesLHS 0 = (PowerSeries.invOneSubPow (Polynomial ℚ) 1).val := by
  refine PowerSeries.ext fun m ↦ ?_
  rw [coeff_ramanujanSeriesLHS, PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose,
    PowerSeries.coeff_mk]
  simp only [Nat.choose_zero_right, Nat.cast_one, zero_add]
  have hm_ne : ((m.factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hfd := fwdDiff_iterate_X_pow m
  rw [fwdDiff_iterate_eq_sum] at hfd
  have hsum_eq :
      Polynomial.C (m.factorial : ℚ) *
          ∑ k ∈ Finset.range (m + 1),
            ((-1 : ℚ) ^ (m - k) / ((k.factorial * (m - k).factorial : ℕ) : ℚ)) •
              (Polynomial.X + Polynomial.C (k : ℚ)) ^ m =
        ∑ k ∈ Finset.range (m + 1),
          ((-1 : ℚ) ^ (m - k) * (m.choose k : ℚ)) •
            (Polynomial.X ^ m).comp (Polynomial.X + Polynomial.C (k : ℚ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Polynomial.pow_comp, Polynomial.X_comp, Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul,
      ← mul_assoc, ← Polynomial.C_mul]
    congr 1
    rw [Polynomial.C_inj]
    have hk_ne : ((k.factorial * (m - k).factorial : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
    have hfact_q : (m.choose k : ℚ) * ((k.factorial * (m - k).factorial : ℕ) : ℚ) =
        (m.factorial : ℚ) := by
      exact_mod_cast (show m.choose k * (k.factorial * (m - k).factorial) = m.factorial by
        rw [← mul_assoc]; exact Nat.choose_mul_factorial_mul_factorial hkm)
    field_simp [hk_ne]
    rw [← hfact_q]; ring
  rw [hfd] at hsum_eq
  conv_rhs at hsum_eq => rw [← mul_one (Polynomial.C (m.factorial : ℚ))]
  exact mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hm_ne) hsum_eq

private def shiftPolyHom : Polynomial ℚ →+* Polynomial ℚ :=
  Polynomial.compRingHom (Polynomial.X + 1)

private def unshiftPolyHom : Polynomial ℚ →+* Polynomial ℚ :=
  Polynomial.compRingHom (Polynomial.X - 1)

private lemma shiftPolyHom_X_add_C (j : ℕ) :
    shiftPolyHom (Polynomial.X + Polynomial.C (j : ℚ)) =
      Polynomial.X + Polynomial.C ((j + 1 : ℕ) : ℚ) := by
  simp only [shiftPolyHom, Polynomial.coe_compRingHom_apply, Polynomial.add_comp,
    Polynomial.X_comp, Polynomial.C_comp, Nat.cast_add, Nat.cast_one, Polynomial.C_add,
    Polynomial.C_1]
  ring

private lemma map_unshift_map_shift (f : PowerSeries (Polynomial ℚ)) :
    PowerSeries.map unshiftPolyHom (PowerSeries.map shiftPolyHom f) = f := by
  have hcomp : unshiftPolyHom.comp shiftPolyHom = RingHom.id (Polynomial ℚ) := by
    ext <;> simp [shiftPolyHom, unshiftPolyHom]
  change (PowerSeries.map unshiftPolyHom).comp (PowerSeries.map shiftPolyHom) f = f
  rw [← PowerSeries.map_comp, hcomp, PowerSeries.map_id]
  rfl

private lemma map_derivative_eq_derivative_map {A B : Type*} [CommSemiring A] [CommSemiring B]
    (φ : A →+* B) (f : PowerSeries A) :
    PowerSeries.map φ (PowerSeries.derivative f) =
      PowerSeries.derivative (PowerSeries.map φ f) := by
  ext n; simp [PowerSeries.coeff_derivative]

private lemma lhsTerm_mul_succ {m k : ℕ} (hkm : k ≤ m + 1) :
    lhsTerm (m + 1) k * ((m + 1 : ℕ) : ℚ) =
      (if k = 0 then 0 else lhsTerm m (k - 1)) - (if k = m + 1 then 0 else lhsTerm m k) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [↓reduceIte, zero_sub, lhsTerm, tsub_zero, Nat.factorial_zero, one_mul,
      ite_eq_right (Nat.zero_ne_add_one m)]
    have hne : ((m.factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hne1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
    field_simp [hne, hne1]
  · rcases eq_or_ne k (m + 1) with rfl | hkm1
    · simp only [hk0, ↓reduceIte, sub_zero, lhsTerm, Nat.add_sub_cancel, tsub_self,
        Nat.factorial_zero, mul_one, pow_zero]
      have hne : ((m.factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hne1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      rw [Nat.factorial_succ, Nat.cast_mul]
      field_simp [hne, hne1]
    · simp only [hk0, ↓reduceIte, hkm1, lhsTerm]
      have hkf : k.factorial = k * (k - 1).factorial := by
        cases k with | zero => contradiction | succ j => exact Nat.factorial_succ j
      have hmf : (m + 1 - k).factorial = (m + 1 - k) * (m - k).factorial := by
        rw [show m + 1 - k = (m - k) + 1 by omega, Nat.factorial_succ]
      have hpow1 : (-1 : ℚ) ^ (m + 1 - k) = (-1 : ℚ) ^ (m - (k - 1)) := by
        rw [show m + 1 - k = m - (k - 1) by omega]
      have hpow2 : (-1 : ℚ) ^ (m - (k - 1)) = -((-1 : ℚ) ^ (m - k)) := by
        rw [← hpow1, show m + 1 - k = (m - k) + 1 by omega, pow_succ]; ring
      have hsub_q : ((m + 1 - k : ℕ) : ℚ) = (m : ℚ) + 1 - (k : ℚ) := by
        rw [Nat.cast_sub hkm]; push_cast; ring
      have hne1 : (((k - 1).factorial : ℕ) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hne2 : (((m - k).factorial : ℕ) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hnek : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
      have hnemk : ((m + 1 - k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hkf, hmf, show (m - (k - 1)).factorial = (m + 1 - k) * (m - k).factorial by
        rw [show m - (k - 1) = m + 1 - k by omega, hmf]]
      push_cast
      rw [hpow1, hpow2]
      field_simp [hne1, hne2, hnek, hnemk]
      rw [hsub_q]; ring

private lemma lhsTerm_succ_mul (m j : ℕ) :
    lhsTerm (m + 1) (j + 1) * ((j + 1 : ℕ) : ℚ) = lhsTerm m j := by
  simp only [lhsTerm, Nat.add_sub_add_right, Nat.factorial_succ, Nat.cast_mul]
  have hj1 : ((j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hjf : ((j.factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hmf : (((m - j).factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hj1, hjf, hmf]

private lemma derivative_ramanujanSeriesLHS (r : ℕ) :
    PowerSeries.derivative (ramanujanSeriesLHS r) =
      PowerSeries.map shiftPolyHom (ramanujanSeriesLHS (r + 1)) -
        ramanujanSeriesLHS (r + 1) := by
  refine PowerSeries.ext fun m ↦ ?_
  rw [PowerSeries.coeff_derivative, map_sub, PowerSeries.coeff_map]
  simp only [coeff_ramanujanSeriesLHS_eq_lhsTerm]
  rw [Finset.sum_mul]
  have hsplit :
      (∑ k ∈ Finset.range (m + 1 + 1),
          lhsTerm (m + 1) k • (Polynomial.X + Polynomial.C (k : ℚ)) ^ (r + (m + 1)) *
            ((m : Polynomial ℚ) + 1)) =
        (∑ k ∈ Finset.range (m + 2),
          (if k = 0 then 0 else lhsTerm m (k - 1)) •
            (Polynomial.X + Polynomial.C (k : ℚ)) ^ (r + 1 + m)) -
        ∑ k ∈ Finset.range (m + 2),
          (if k = m + 1 then 0 else lhsTerm m k) •
            (Polynomial.X + Polynomial.C (k : ℚ)) ^ (r + 1 + m) := by
    rw [show m + 1 + 1 = m + 2 by omega, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show (m : Polynomial ℚ) + 1 = Polynomial.C ((m + 1 : ℕ) : ℚ) by push_cast; simp,
      Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul,
      show r + (m + 1) = r + 1 + m by omega, ← sub_mul]
    calc
      Polynomial.C (lhsTerm (m + 1) k) * (Polynomial.X + Polynomial.C (k : ℚ)) ^ (r + 1 + m) *
          Polynomial.C ((m + 1 : ℕ) : ℚ)
          = Polynomial.C (lhsTerm (m + 1) k * ((m + 1 : ℕ) : ℚ)) *
              (Polynomial.X + Polynomial.C (k : ℚ)) ^ (r + 1 + m) := by
            rw [Polynomial.C_mul]; ring
      _ = _ := by rw [lhsTerm_mul_succ hkm, Polynomial.C_sub]
  rw [hsplit, Finset.sum_range_succ' _ (m + 1), ite_eq_left rfl, zero_smul, add_zero,
    Finset.sum_range_succ _ (m + 1), ite_eq_left rfl, zero_smul, add_zero, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ite_eq_right (Nat.succ_ne_zero j), Nat.add_sub_cancel, Polynomial.smul_eq_C_mul,
      Polynomial.smul_eq_C_mul, map_mul, map_pow, shiftPolyHom_X_add_C,
      show shiftPolyHom (Polynomial.C (lhsTerm m j)) = Polynomial.C (lhsTerm m j) by
        simp [shiftPolyHom]]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k < m + 1 := Finset.mem_range.mp hk
    rw [ite_eq_right (by omega : k ≠ m + 1)]

private lemma ramanujanSeriesLHS_succ_eq (r : ℕ) :
    ramanujanSeriesLHS (r + 1) =
      PowerSeries.C Polynomial.X * ramanujanSeriesLHS r +
        PowerSeries.X * PowerSeries.map shiftPolyHom (ramanujanSeriesLHS (r + 1)) := by
  refine PowerSeries.ext fun m ↦ ?_
  rcases m with _ | m
  · rw [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul, add_zero]
    simp [coeff_ramanujanSeriesLHS, pow_succ']
  · rw [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_map,
      coeff_ramanujanSeriesLHS_eq_lhsTerm, coeff_ramanujanSeriesLHS_eq_lhsTerm,
      coeff_ramanujanSeriesLHS_eq_lhsTerm, Finset.mul_sum, map_sum]
    have h2 :
        (∑ j ∈ Finset.range (m + 1),
            shiftPolyHom
              (lhsTerm m j • (Polynomial.X + Polynomial.C (j : ℚ)) ^ (r + 1 + m))) =
          ∑ k ∈ Finset.range (m + 2),
            if k = 0 then (0 : Polynomial ℚ)
            else lhsTerm (m + 1) k •
              (Polynomial.C (k : ℚ) * (Polynomial.X + Polynomial.C (k : ℚ)) ^ (r + (m + 1))) := by
      rw [Finset.sum_range_succ' _ (m + 1), ite_eq_left rfl, add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ite_eq_right (Nat.succ_ne_zero j), Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul,
        map_mul, map_pow, shiftPolyHom_X_add_C,
        show shiftPolyHom (Polynomial.C (lhsTerm m j)) = Polynomial.C (lhsTerm m j) by
          simp [shiftPolyHom],
        show r + 1 + m = r + (m + 1) by omega, ← lhsTerm_succ_mul m j, Polynomial.C_mul]
      ring
    rw [h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul,
      show r + 1 + (m + 1) = (r + (m + 1)) + 1 by omega, pow_succ']
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [↓reduceIte, add_zero, Nat.cast_zero, Polynomial.C_0]; ring
    · simp only [hk0, ↓reduceIte, Polynomial.smul_eq_C_mul]; ring

private lemma map_unshift_invOneSubPow (d : ℕ) :
    PowerSeries.map unshiftPolyHom (PowerSeries.invOneSubPow (Polynomial ℚ) d).val =
      (PowerSeries.invOneSubPow (Polynomial ℚ) d).val := by
  cases d with
  | zero => rw [PowerSeries.invOneSubPow_zero]; simp
  | succ m =>
    refine PowerSeries.ext fun n ↦ ?_
    rw [PowerSeries.coeff_map, PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose,
      PowerSeries.coeff_mk]
    simp

private lemma derivative_invOneSubPow (m : ℕ) :
    PowerSeries.derivative (PowerSeries.invOneSubPow (Polynomial ℚ) (m + 1)).val =
      PowerSeries.C ((m + 1 : ℕ) : Polynomial ℚ) *
        (PowerSeries.invOneSubPow (Polynomial ℚ) (m + 2)).val := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul,
    PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose,
    PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  norm_cast
  have h := Nat.choose_succ_right_eq (m + 1 + n) m
  rw [show m + 1 + n - m = n + 1 by omega] at h
  rw [show m + 1 + n = m + (n + 1) by omega] at h ⊢
  linarith

private lemma derivative_C_mul_ps (c : Polynomial ℚ) (f : PowerSeries (Polynomial ℚ)) :
    PowerSeries.derivative (PowerSeries.C c * f) =
      PowerSeries.C c * PowerSeries.derivative f := by
  ext n
  simp [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul]

private lemma ramanujanSeriesLHS_step (r : ℕ) :
    ramanujanSeriesLHS (r + 1) =
      (PowerSeries.invOneSubPow (Polynomial ℚ) 1).val *
        (PowerSeries.C (Polynomial.X - 1) *
            PowerSeries.map unshiftPolyHom (ramanujanSeriesLHS r) +
          PowerSeries.derivative (PowerSeries.map unshiftPolyHom (ramanujanSeriesLHS r))) := by
  have hs := ramanujanSeriesLHS_succ_eq r
  have hd := derivative_ramanujanSeriesLHS r
  have h1 : (1 - PowerSeries.X) * PowerSeries.map shiftPolyHom (ramanujanSeriesLHS (r + 1)) =
      PowerSeries.C Polynomial.X * ramanujanSeriesLHS r +
        PowerSeries.derivative (ramanujanSeriesLHS r) := by
    calc (1 - PowerSeries.X) * PowerSeries.map shiftPolyHom (ramanujanSeriesLHS (r + 1))
        = (PowerSeries.map shiftPolyHom (ramanujanSeriesLHS (r + 1)) -
            ramanujanSeriesLHS (r + 1)) + (ramanujanSeriesLHS (r + 1) -
            PowerSeries.X * PowerSeries.map shiftPolyHom (ramanujanSeriesLHS (r + 1))) := by ring
      _ = PowerSeries.derivative (ramanujanSeriesLHS r) +
            PowerSeries.C Polynomial.X * ramanujanSeriesLHS r := by
          rw [← hd]; nth_rw 1 [hs]; rw [add_sub_cancel_right]
      _ = _ := add_comm _ _
  have h2 := congrArg (PowerSeries.map unshiftPolyHom) h1
  simp only [map_mul, map_sub, map_one, PowerSeries.map_X, map_unshift_map_shift, map_add,
    PowerSeries.map_C, map_derivative_eq_derivative_map,
    show unshiftPolyHom Polynomial.X = Polynomial.X - 1 by simp [unshiftPolyHom]] at h2
  have h3 := congrArg (fun f ↦ (PowerSeries.invOneSubPow (Polynomial ℚ) 1).val * f) h2
  have hinv : (PowerSeries.invOneSubPow (Polynomial ℚ) 1).val *
      ((1 - PowerSeries.X) : PowerSeries (Polynomial ℚ)) = 1 := by
    have hv := (PowerSeries.invOneSubPow (Polynomial ℚ) 1).val_inv
    rwa [PowerSeries.invOneSubPow_inv_eq_one_sub_pow, pow_one] at hv
  rw [← mul_assoc, hinv, one_mul, ← map_one PowerSeries.C, ← map_sub] at h3
  exact h3

private lemma unshiftPolyHom_map_int (p : Polynomial ℤ) :
    unshiftPolyHom (p.map (Int.castRingHom ℚ)) =
      (p.comp (Polynomial.X - 1)).map (Int.castRingHom ℚ) := by
  simp only [unshiftPolyHom, Polynomial.coe_compRingHom_apply, Polynomial.map_comp,
    Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one]

/-- Ramanujan's formal power series identity:
$\sum_{k=0}^\infty \frac{(w+k)^{r+k} e^{-u(w+k)} u^k}{k!} =
\sum_{k=1}^{r+1} \frac{\psi_k(r, w)}{(1 - u)^{r + k}}$
in $(\mathbb{Q}[w])\llbracket u \rrbracket$. -/
theorem ramanujanSeriesLHS_eq_sum_ramanujanPsi (r : ℕ) :
    ramanujanSeriesLHS r =
      ∑ k ∈ Finset.Icc 1 (r + 1),
        PowerSeries.C ((ramanujanPsi r k).map (Int.castRingHom ℚ)) *
          (PowerSeries.invOneSubPow (Polynomial ℚ) (r + k)).val := by
  induction r with
  | zero => simp [ramanujanSeriesLHS_zero]
  | succ r ih =>
    let invSub : ℕ → PowerSeries (Polynomial ℚ) := fun d ↦
      (PowerSeries.invOneSubPow (Polynomial ℚ) d).val
    let psiQ : Polynomial ℤ → PowerSeries (Polynomial ℚ) := fun p ↦
      PowerSeries.C (p.map (Int.castRingHom ℚ))
    have hinv_mul : ∀ d, invSub 1 * invSub d = invSub (d + 1) := fun d ↦ by
      simp only [invSub, ← Units.val_mul, ← PowerSeries.invOneSubPow_add, add_comm 1 d]
    rw [ramanujanSeriesLHS_step r, ih]
    change invSub 1 * (PowerSeries.C (Polynomial.X - 1) * PowerSeries.map unshiftPolyHom _ +
      PowerSeries.derivative (PowerSeries.map unshiftPolyHom _)) = _
    have hmap : PowerSeries.map unshiftPolyHom
        (∑ k ∈ Finset.Icc 1 (r + 1), psiQ (ramanujanPsi r k) * invSub (r + k)) =
        ∑ k ∈ Finset.Icc 1 (r + 1),
          psiQ ((ramanujanPsi r k).comp (Polynomial.X - 1)) * invSub (r + k) := by
      rw [map_sum]; refine Finset.sum_congr rfl fun k _ ↦ by
        rw [map_mul, PowerSeries.map_C, unshiftPolyHom_map_int, map_unshift_invOneSubPow]
    rw [hmap, mul_add, Finset.mul_sum, map_sum, Finset.mul_sum, Finset.mul_sum]
    have hsum1 :
        (∑ k ∈ Finset.Icc 1 (r + 1),
            invSub 1 * (PowerSeries.C (Polynomial.X - 1) *
              (psiQ ((ramanujanPsi r k).comp (Polynomial.X - 1)) * invSub (r + k)))) =
          ∑ k ∈ Finset.Icc 1 (r + 2),
            psiQ ((Polynomial.X - 1) * (ramanujanPsi r k).comp (Polynomial.X - 1)) *
              invSub (r + 1 + k) := by
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ r + 2),
        ramanujanPsi_eq_zero_of_lt (by omega : r + 1 < r + 2)]
      simp only [psiQ, Polynomial.zero_comp, mul_zero, Polynomial.map_zero, map_zero, zero_mul,
        add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hre : invSub 1 * (PowerSeries.C (Polynomial.X - 1) *
          (psiQ ((ramanujanPsi r k).comp (Polynomial.X - 1)) * invSub (r + k))) =
          (PowerSeries.C (Polynomial.X - 1) *
            psiQ ((ramanujanPsi r k).comp (Polynomial.X - 1))) * (invSub 1 * invSub (r + k)) := by
        ring
      rw [hre, hinv_mul, show r + k + 1 = r + 1 + k by omega]
      simp only [psiQ, ← map_mul, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X,
        Polynomial.map_one]
    have hsum2 :
        (∑ k ∈ Finset.Icc 1 (r + 1),
            invSub 1 * PowerSeries.derivative
              (psiQ ((ramanujanPsi r k).comp (Polynomial.X - 1)) * invSub (r + k))) =
          ∑ k ∈ Finset.Icc 1 (r + 2),
            psiQ (Polynomial.C ((r + (k - 1) : ℕ) : ℤ) *
              (ramanujanPsi r (k - 1)).comp (Polynomial.X - 1)) * invSub (r + 1 + k) := by
      have hpart :
          (∑ k ∈ Finset.Icc 1 (r + 1),
              invSub 1 * PowerSeries.derivative
                (psiQ ((ramanujanPsi r k).comp (Polynomial.X - 1)) * invSub (r + k))) =
            ∑ k ∈ Finset.Icc 1 (r + 1),
              psiQ (Polynomial.C ((r + k : ℕ) : ℤ) *
                (ramanujanPsi r k).comp (Polynomial.X - 1)) * invSub (r + 1 + (k + 1)) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hrk : r + k = (r + k - 1) + 1 := by omega
        simp only [psiQ, invSub]
        rw [hrk, derivative_C_mul_ps, derivative_invOneSubPow]
        have hre :
            (PowerSeries.invOneSubPow (Polynomial ℚ) 1).val *
                (PowerSeries.C (((ramanujanPsi r k).comp (Polynomial.X - 1)).map
                    (Int.castRingHom ℚ)) *
                  (PowerSeries.C ((r + k - 1 + 1 : ℕ) : Polynomial ℚ) *
                    (PowerSeries.invOneSubPow (Polynomial ℚ) (r + k - 1 + 2)).val)) =
              (PowerSeries.C ((r + k - 1 + 1 : ℕ) : Polynomial ℚ) *
                  PowerSeries.C (((ramanujanPsi r k).comp (Polynomial.X - 1)).map
                    (Int.castRingHom ℚ))) *
                ((PowerSeries.invOneSubPow (Polynomial ℚ) 1).val *
                  (PowerSeries.invOneSubPow (Polynomial ℚ) (r + k - 1 + 2)).val) := by
          ring
        rw [hre, show (PowerSeries.invOneSubPow (Polynomial ℚ) 1).val *
            (PowerSeries.invOneSubPow (Polynomial ℚ) (r + k - 1 + 2)).val =
            invSub (r + k - 1 + 2 + 1) from hinv_mul _,
          show r + k - 1 + 2 + 1 = r + 1 + (k + 1) by omega,
          show r + k - 1 + 1 = r + k by omega]
        simp only [invSub, Polynomial.map_mul, Polynomial.map_natCast, eq_intCast, Int.cast_natCast,
          ← map_mul]
      have hreidx :
          (∑ k ∈ Finset.Icc 1 (r + 1),
              psiQ (Polynomial.C ((r + k : ℕ) : ℤ) *
                (ramanujanPsi r k).comp (Polynomial.X - 1)) * invSub (r + 1 + (k + 1))) =
            ∑ j ∈ Finset.Icc 2 (r + 2),
              psiQ (Polynomial.C ((r + (j - 1) : ℕ) : ℤ) *
                (ramanujanPsi r (j - 1)).comp (Polynomial.X - 1)) * invSub (r + 1 + j) := by
        refine Finset.sum_bij (fun k _ ↦ k + 1)
          (fun k hk ↦ Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hk).1; omega,
            by have := (Finset.mem_Icc.mp hk).2; omega⟩)
          (fun _ _ _ _ h ↦ by omega)
          (fun j hj ↦ ⟨j - 1, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hj).1; omega,
            by have := (Finset.mem_Icc.mp hj).2; omega⟩,
            by have := (Finset.mem_Icc.mp hj).1; omega⟩) (fun k _ ↦ by simp)
      have hIcc : Finset.Icc 1 (r + 2) = insert 1 (Finset.Icc 2 (r + 2)) := by
        ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hpart, hreidx]
      symm
      rw [hIcc, Finset.sum_insert (by simp)]
      simp [psiQ]
    rw [hsum1, hsum2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rcases Nat.exists_eq_add_of_le hk1 with ⟨j, rfl⟩
    rw [show 1 + j = j + 1 by omega, Nat.add_sub_cancel, ← add_mul]
    simp only [psiQ, invSub, ← map_add, ← Polynomial.map_add, ramanujanPsi_add_one_add_one]

/-- Row sum identity $\sum_{k=1}^{r+1} \psi_k(r, w) = w^r$ in $\mathbb{Z}[w]$, obtained from the
constant term in $u$ of `ramanujanSeriesLHS_eq_sum_ramanujanPsi`. -/
theorem sum_ramanujanPsi_eq_X_pow (r : ℕ) :
    ∑ k ∈ Finset.Icc 1 (r + 1), ramanujanPsi r k = Polynomial.X ^ r := by
  have h := congrArg PowerSeries.constantCoeff (ramanujanSeriesLHS_eq_sum_ramanujanPsi r)
  have hlhs : PowerSeries.constantCoeff (ramanujanSeriesLHS r) = Polynomial.X ^ r := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_ramanujanSeriesLHS]
    simp
  have hrhs :
      PowerSeries.constantCoeff
          (∑ k ∈ Finset.Icc 1 (r + 1),
            PowerSeries.C ((ramanujanPsi r k).map (Int.castRingHom ℚ)) *
              (PowerSeries.invOneSubPow (Polynomial ℚ) (r + k)).val) =
        ∑ k ∈ Finset.Icc 1 (r + 1), (ramanujanPsi r k).map (Int.castRingHom ℚ) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hrk : r + k = (r + k - 1) + 1 := by omega
    rw [map_mul, PowerSeries.constantCoeff_C, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      hrk, PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk]
    simp
  rw [hlhs, hrhs, ← Polynomial.map_sum] at h
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  rw [← h]
  simp

/-- Evaluation $P_n(x, 1) = (x + n)^{n - 1}$ for all $n \ge 1$. -/
theorem ramanujanPoly_eval_x_one (n : ℕ) (hn : 1 ≤ n) (x : ℤ) :
    eval ![x, 1] (ramanujanPoly n) = (x + n) ^ (n - 1) := by
  rw [ramanujanPoly_eq_sum_ramanujanPsi n hn, eval_sum]
  have hterm : ∀ k ∈ Finset.range n,
      eval ![x, 1]
          (Polynomial.aeval (X 0 + C (n : ℤ)) (ramanujanPsi (n - 1) (k + 1)) * X 1 ^ k) =
        (ramanujanPsi (n - 1) (k + 1)).eval (x + n) := by
    intro k _
    simp only [eval_mul, eval_pow, eval_X, Matrix.cons_val_one, Matrix.cons_val_zero, one_pow,
      mul_one]
    induction (ramanujanPsi (n - 1) (k + 1)) using Polynomial.induction_on with
    | C r => simp
    | add p q hp hq => rw [map_add, map_add, Polynomial.eval_add, hp, hq]
    | monomial d r =>
      simp [eval_X, Matrix.cons_val_zero]
  rw [Finset.sum_congr rfl hterm]
  have hreidx : (∑ k ∈ Finset.range n, (ramanujanPsi (n - 1) (k + 1)).eval (x + n)) =
      ∑ j ∈ Finset.Icc 1 (n - 1 + 1), (Polynomial.evalRingHom (x + n)) (ramanujanPsi (n - 1) j) :=
    Finset.sum_bij (fun k _ ↦ k + 1)
      (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun j hj ↦ ⟨j - 1, Finset.mem_range.mpr (by simp only [Finset.mem_Icc] at hj; omega),
        by simp only [Finset.mem_Icc] at hj; omega⟩) (fun _ _ ↦ rfl)
  rw [hreidx, ← map_sum, sum_ramanujanPsi_eq_X_pow (n - 1)]
  simp

/-- Evaluation $C_n(1) = n^{n - 1}$ for all $n \ge 1$. -/
theorem cayleyPoly_eval_one (n : ℕ) (hn : 1 ≤ n) :
    (cayleyPoly n).eval 1 = (n : ℤ) ^ (n - 1) := by
  rw [← ramanujanPoly_eval_zero_y n]
  have hev : Polynomial.eval 1 (eval₂ Polynomial.C ![0, Polynomial.X] (ramanujanPoly n)) =
      eval ![0, 1] (ramanujanPoly n) := by
    induction (ramanujanPoly n) using MvPolynomial.induction_on with
    | C r => rw [eval₂_C, Polynomial.eval_C, eval_C]
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => fin_cases i <;> simp [hp]
  rw [hev, ramanujanPoly_eval_x_one n hn 0, zero_add]

/-! ### Four-variable generalized Ramanujan polynomials $Q_n$ -/

/-- The four-variable generalized Ramanujan polynomial $Q_n(x, y, z, t)$ in
`MvPolynomial (Fin 4) ℤ` with $x = X_0$, $y = X_1$, $z = X_2$, $t = X_3$, defined by $Q_1 = 1$
and $Q_{n+1} = (x + n z + n(y + t)) Q_n + (y + t) y \partial_y Q_n$ for $n \ge 1$
(with $Q_0 = 0$). -/
def genRamanujanPoly : ℕ → MvPolynomial (Fin 4) ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 =>
      (X 0 + C ((n + 1 : ℕ) : ℤ) * X 2 + (X 1 + X 3) * C ((n + 1 : ℕ) : ℤ)) *
          genRamanujanPoly (n + 1) +
        (X 1 + X 3) * X 1 * pderiv 1 (genRamanujanPoly (n + 1))

/-- Pattern-matching characterization of `genRamanujanPoly`. -/
theorem genRamanujanPoly_def (n : ℕ) :
    genRamanujanPoly n =
      match n with
      | 0 => 0
      | 1 => 1
      | n + 2 =>
          (X 0 + C ((n + 1 : ℕ) : ℤ) * X 2 + (X 1 + X 3) * C ((n + 1 : ℕ) : ℤ)) *
              genRamanujanPoly (n + 1) +
            (X 1 + X 3) * X 1 * pderiv 1 (genRamanujanPoly (n + 1)) := by
  rcases n with _ | _ | n <;> rfl

@[simp, grind =]
theorem genRamanujanPoly_zero : genRamanujanPoly 0 = 0 := rfl

@[simp, grind =]
theorem genRamanujanPoly_one : genRamanujanPoly 1 = 1 := rfl

@[simp, grind =]
theorem genRamanujanPoly_add_two (n : ℕ) :
    genRamanujanPoly (n + 2) =
      (X 0 + C ((n + 1 : ℕ) : ℤ) * X 2 + (X 1 + X 3) * C ((n + 1 : ℕ) : ℤ)) *
          genRamanujanPoly (n + 1) +
        (X 1 + X 3) * X 1 * pderiv 1 (genRamanujanPoly (n + 1)) := rfl

/-- Recurrence $Q_{n+1}(x, y, z, t) = [x + n z + (y + t)(n + y \partial_y)] Q_n$ for
$n \ge 1$. -/
theorem genRamanujanPoly_succ {n : ℕ} (hn : 1 ≤ n) :
    genRamanujanPoly (n + 1) =
      (X 0 + C (n : ℤ) * X 2 + (X 1 + X 3) * C (n : ℤ)) * genRamanujanPoly n +
        (X 1 + X 3) * X 1 * pderiv 1 (genRamanujanPoly n) := by
  cases n with
  | zero => omega
  | succ m => rfl

/-- Explicit value $Q_2(x, y, z, t) = x + y + t + z$. -/
theorem genRamanujanPoly_two : genRamanujanPoly 2 = X 0 + X 1 + X 3 + X 2 := by
  change genRamanujanPoly (0 + 2) = _
  simp only [genRamanujanPoly_add_two, genRamanujanPoly_one, zero_add, Nat.cast_one, map_one,
    one_mul, pderiv_one, mul_zero, add_zero, mul_one]
  ring

/-- Explicit value
$Q_3(x, y, z, t) = x^2 + 3 x y + 3 x z + 3 x t + 3 y^2 + 4 y z + 5 y t + 2 z^2 + 4 z t + 2 t^2$. -/
theorem genRamanujanPoly_three :
    genRamanujanPoly 3 =
      X 0 ^ 2 + 3 * X 0 * X 1 + 3 * X 0 * X 2 + 3 * X 0 * X 3 +
        3 * X 1 ^ 2 + 4 * X 1 * X 2 + 5 * X 1 * X 3 +
        2 * X 2 ^ 2 + 4 * X 2 * X 3 + 2 * X 3 ^ 2 := by
  change genRamanujanPoly (1 + 2) = _
  rw [genRamanujanPoly_add_two, genRamanujanPoly_two]
  simp only [map_add, pderiv_X_self, pderiv_X_of_ne (by decide : (0 : Fin 4) ≠ 1),
    pderiv_X_of_ne (by decide : (2 : Fin 4) ≠ 1), pderiv_X_of_ne (by decide : (3 : Fin 4) ≠ 1),
    zero_add, add_zero, map_natCast]
  push_cast; ring

private lemma pderiv_one_bind₁_eq {τ : Type*} [OfNat τ 1] (f : Fin 4 → MvPolynomial τ ℤ)
    (hf0 : pderiv 1 (f 0) = 0) (hf1 : pderiv 1 (f 1) = 1)
    (hf2 : pderiv 1 (f 2) = 0) (hf3 : pderiv 1 (f 3) = 0) (p : MvPolynomial (Fin 4) ℤ) :
    pderiv 1 (bind₁ f p) = bind₁ f (pderiv 1 p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    fin_cases i <;> dsimp
    · rw [map_mul, bind₁_X_right, pderiv_mul, pderiv_mul, hp, hf0, pderiv_X_of_ne
        (by decide : (0 : Fin 4) ≠ 1), map_add, map_mul, map_mul, bind₁_X_right, map_zero]
    · rw [map_mul, bind₁_X_right, pderiv_mul, pderiv_mul, hp, hf1, pderiv_X_self, map_add,
        map_mul, map_mul, bind₁_X_right, map_one]
    · rw [map_mul, bind₁_X_right, pderiv_mul, pderiv_mul, hp, hf2, pderiv_X_of_ne
        (by decide : (2 : Fin 4) ≠ 1), map_add, map_mul, map_mul, bind₁_X_right, map_zero]
    · rw [map_mul, bind₁_X_right, pderiv_mul, pderiv_mul, hp, hf3, pderiv_X_of_ne
        (by decide : (3 : Fin 4) ≠ 1), map_add, map_mul, map_mul, bind₁_X_right, map_zero]

/-- Specialization $Q_n(x, y, 1, 0) = P_n(x, y)$ for all $n \in \mathbb{N}$. -/
theorem genRamanujanPoly_eval_one_zero (n : ℕ) :
    bind₁ ![X 0, X 1, (1 : MvPolynomial (Fin 2) ℤ), 0] (genRamanujanPoly n) =
      ramanujanPoly n := by
  have hder : ∀ p,
      pderiv 1 (bind₁ ![X 0, X 1, (1 : MvPolynomial (Fin 2) ℤ), 0] p) =
        bind₁ ![X 0, X 1, (1 : MvPolynomial (Fin 2) ℤ), 0] (pderiv 1 p) :=
    pderiv_one_bind₁_eq _ (by simp [pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)])
      (by simp) (by simp) (by simp)
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · simp
    · simp
    · rw [genRamanujanPoly_add_two, ramanujanPoly_add_two]
      have hsub : n + 1 < n + 2 := Nat.lt_succ_self _
      simp only [map_add, map_mul, bind₁_X_right, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three,
        bind₁_C_right, ← hder, ih _ hsub]
      ring

/-! ### Greg tree polynomials $H_n$ -/

/-- The univariate Greg tree polynomial $H_n(y) \in \mathbb{Z}[y]$ (repaired recurrence), defined
by $H_1 = 1$ and $H_{n+1}(y) = (2n - 1 + (n - 1) y) H_n(y) + (1 + y)^2 H_n'(y)$ for $n \ge 1$
(with $H_0 = 0$). -/
def gregTreePoly : ℕ → Polynomial ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 =>
      (Polynomial.C ((2 * n + 1 : ℕ) : ℤ) + Polynomial.C (n : ℤ) * Polynomial.X) *
          gregTreePoly (n + 1) +
        (1 + Polynomial.X) ^ 2 * Polynomial.derivative (gregTreePoly (n + 1))

/-- Pattern-matching characterization of `gregTreePoly`. -/
theorem gregTreePoly_def (n : ℕ) :
    gregTreePoly n =
      match n with
      | 0 => 0
      | 1 => 1
      | n + 2 =>
          (Polynomial.C ((2 * n + 1 : ℕ) : ℤ) + Polynomial.C (n : ℤ) * Polynomial.X) *
              gregTreePoly (n + 1) +
            (1 + Polynomial.X) ^ 2 * Polynomial.derivative (gregTreePoly (n + 1)) := by
  rcases n with _ | _ | n <;> rfl

@[simp, grind =]
theorem gregTreePoly_zero : gregTreePoly 0 = 0 := rfl

@[simp, grind =]
theorem gregTreePoly_one : gregTreePoly 1 = 1 := rfl

@[simp, grind =]
theorem gregTreePoly_add_two (n : ℕ) :
    gregTreePoly (n + 2) =
      (Polynomial.C ((2 * n + 1 : ℕ) : ℤ) + Polynomial.C (n : ℤ) * Polynomial.X) *
          gregTreePoly (n + 1) +
        (1 + Polynomial.X) ^ 2 * Polynomial.derivative (gregTreePoly (n + 1)) := rfl

/-- Recurrence $H_{n+1}(y) = (2n - 1 + (n - 1) y) H_n(y) + (1 + y)^2 H_n'(y)$ for $n \ge 1$. -/
theorem gregTreePoly_succ {n : ℕ} (hn : 1 ≤ n) :
    gregTreePoly (n + 1) =
      (Polynomial.C ((2 * n - 1 : ℕ) : ℤ) + Polynomial.C ((n - 1 : ℕ) : ℤ) * Polynomial.X) *
          gregTreePoly n +
        (1 + Polynomial.X) ^ 2 * Polynomial.derivative (gregTreePoly n) := by
  cases n with
  | zero => omega
  | succ m => rw [gregTreePoly_add_two]; rfl

/-- Explicit value $H_2(y) = 1$. -/
theorem gregTreePoly_two : gregTreePoly 2 = 1 := by
  change gregTreePoly (0 + 2) = 1
  simp

/-- Explicit value $H_3(y) = y + 3$. -/
theorem gregTreePoly_three : gregTreePoly 3 = Polynomial.X + 3 := by
  change gregTreePoly (1 + 2) = _
  rw [gregTreePoly_add_two, gregTreePoly_two]
  simp only [Polynomial.derivative_one, mul_zero, add_zero, map_natCast]
  push_cast; ring

/-- Explicit value $H_4(y) = 3 y^2 + 13 y + 16$. -/
theorem gregTreePoly_four :
    gregTreePoly 4 = 3 * Polynomial.X ^ 2 + 13 * Polynomial.X + 16 := by
  change gregTreePoly (2 + 2) = _
  rw [gregTreePoly_add_two, gregTreePoly_three]
  simp only [Polynomial.derivative_add, Polynomial.derivative_X, Polynomial.derivative_ofNat,
    add_zero, map_natCast]
  push_cast; ring

private lemma derivative_eval₂_fin4_shift (a b c d : Polynomial ℤ)
    (ha : Polynomial.derivative a = 0) (hb : Polynomial.derivative b = 1)
    (hc : Polynomial.derivative c = 0) (hd : Polynomial.derivative d = 0)
    (p : MvPolynomial (Fin 4) ℤ) :
    Polynomial.derivative (eval₂ Polynomial.C ![a, b, c, d] p) =
      eval₂ Polynomial.C ![a, b, c, d] (pderiv 1 p) := by
  induction p using MvPolynomial.induction_on with
  | C r => rw [eval₂_C, Polynomial.derivative_C, pderiv_C, eval₂_zero]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    fin_cases i
    · simp [hp, ha, pderiv_X_of_ne (by decide : (0 : Fin 4) ≠ 1), mul_comm]
    · simp [hp, hb]; ring
    · simp [hp, hc, pderiv_X_of_ne (by decide : (2 : Fin 4) ≠ 1), mul_comm]
    · simp [hp, hd, pderiv_X_of_ne (by decide : (3 : Fin 4) ≠ 1), mul_comm]

/-- Identity $H_{n+1}(y) = Q_n(1, y + 1, 1, 0)$ for all $n \ge 1$. -/
theorem gregTreePoly_succ_eq_genRamanujanPoly {n : ℕ} (hn : 1 ≤ n) :
    gregTreePoly (n + 1) =
      eval₂ Polynomial.C ![1, Polynomial.X + 1, 1, 0] (genRamanujanPoly n) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hder : ∀ p : MvPolynomial (Fin 4) ℤ,
        Polynomial.derivative (eval₂ Polynomial.C ![1, Polynomial.X + 1, 1, 0] p) =
          eval₂ Polynomial.C ![1, Polynomial.X + 1, 1, 0] (pderiv 1 p) :=
      derivative_eval₂_fin4_shift 1 (Polynomial.X + 1) 1 0 (by simp) (by simp) (by simp) (by simp)
    rw [genRamanujanPoly_succ hn, gregTreePoly_succ (by omega : 1 ≤ n + 1)]
    simp only [eval₂_add, eval₂_mul, eval₂_X, Matrix.cons_val_zero, eval₂_C,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_one,
      Matrix.cons_val_three, ← hder, ← ih]
    rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega, show (n + 1) - 1 = n by omega]
    push_cast
    simp only [Polynomial.C_add, Polynomial.C_1, Polynomial.C_mul,
      show Polynomial.C (2 : ℤ) = 2 from Polynomial.C_ofNat 2]
    ring

/-- Literal raw recurrence from the source paper, with coefficient $(2n - 1 + (n + 1) y)$ in place
of $(2n - 1 + (n - 1) y)$. -/
def gregTreePolyRaw : ℕ → Polynomial ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 =>
      (Polynomial.C ((2 * n + 1 : ℕ) : ℤ) + Polynomial.C ((n + 2 : ℕ) : ℤ) * Polynomial.X) *
          gregTreePolyRaw (n + 1) +
        (1 + Polynomial.X) ^ 2 * Polynomial.derivative (gregTreePolyRaw (n + 1))

/-- Pattern-matching characterization of `gregTreePolyRaw`. -/
theorem gregTreePolyRaw_def (n : ℕ) :
    gregTreePolyRaw n =
      match n with
      | 0 => 0
      | 1 => 1
      | n + 2 =>
          (Polynomial.C ((2 * n + 1 : ℕ) : ℤ) + Polynomial.C ((n + 2 : ℕ) : ℤ) * Polynomial.X) *
              gregTreePolyRaw (n + 1) +
            (1 + Polynomial.X) ^ 2 * Polynomial.derivative (gregTreePolyRaw (n + 1)) := by
  rcases n with _ | _ | n <;> rfl

@[simp, grind =]
theorem gregTreePolyRaw_zero : gregTreePolyRaw 0 = 0 := rfl

@[simp, grind =]
theorem gregTreePolyRaw_one : gregTreePolyRaw 1 = 1 := rfl

@[simp, grind =]
theorem gregTreePolyRaw_add_two (n : ℕ) :
    gregTreePolyRaw (n + 2) =
      (Polynomial.C ((2 * n + 1 : ℕ) : ℤ) + Polynomial.C ((n + 2 : ℕ) : ℤ) * Polynomial.X) *
          gregTreePolyRaw (n + 1) +
        (1 + Polynomial.X) ^ 2 * Polynomial.derivative (gregTreePolyRaw (n + 1)) := rfl

/-- Value of the raw recurrence at $n = 2$: $2 y + 1$. -/
theorem gregTreePolyRaw_two : gregTreePolyRaw 2 = 2 * Polynomial.X + 1 := by
  change gregTreePolyRaw (0 + 2) = _
  simp only [gregTreePolyRaw_add_two, zero_add, gregTreePolyRaw_one, Polynomial.derivative_one,
    mul_zero, add_zero, mul_one, map_natCast]
  push_cast; ring

/-! ### Shifted generalized Ramanujan polynomials $R_n$ -/

/-- The shifted four-variable polynomial $R_n(x, y, z, t) = Q_n(x, y + 1, z, t - 1)$ in
`MvPolynomial (Fin 4) ℤ`. -/
def shiftGenRamanujanPoly (n : ℕ) : MvPolynomial (Fin 4) ℤ :=
  bind₁ ![X 0, X 1 + 1, X 2, X 3 - 1] (genRamanujanPoly n)

/-- Definition characterization of `shiftGenRamanujanPoly`. -/
theorem shiftGenRamanujanPoly_def (n : ℕ) :
    shiftGenRamanujanPoly n =
      bind₁ ![X 0, X 1 + 1, X 2, X 3 - 1] (genRamanujanPoly n) := rfl

@[simp, grind =]
theorem shiftGenRamanujanPoly_zero : shiftGenRamanujanPoly 0 = 0 := by
  simp [shiftGenRamanujanPoly_def]

@[simp, grind =]
theorem shiftGenRamanujanPoly_one : shiftGenRamanujanPoly 1 = 1 := by
  simp [shiftGenRamanujanPoly_def]

/-- Recurrence $R_{n+1} = [x + n z + (y + t)(n + (y + 1) \partial_y)] R_n$ for $n \ge 1$. -/
theorem shiftGenRamanujanPoly_succ {n : ℕ} (hn : 1 ≤ n) :
    shiftGenRamanujanPoly (n + 1) =
      (X 0 + C (n : ℤ) * X 2 + (X 1 + X 3) * C (n : ℤ)) * shiftGenRamanujanPoly n +
        (X 1 + X 3) * (X 1 + 1) * pderiv 1 (shiftGenRamanujanPoly n) := by
  have hder : ∀ p,
      pderiv 1 (bind₁ (![X 0, X 1 + 1, X 2, X 3 - 1] : Fin 4 → MvPolynomial (Fin 4) ℤ) p) =
        bind₁ (![X 0, X 1 + 1, X 2, X 3 - 1] : Fin 4 → MvPolynomial (Fin 4) ℤ) (pderiv 1 p) :=
    pderiv_one_bind₁_eq _ (by simp [pderiv_X_of_ne (by decide : (0 : Fin 4) ≠ 1)])
      (by simp) (by simp [pderiv_X_of_ne (by decide : (2 : Fin 4) ≠ 1)])
      (by simp [pderiv_X_of_ne (by decide : (3 : Fin 4) ≠ 1)])
  rw [shiftGenRamanujanPoly_def, genRamanujanPoly_succ hn]
  simp only [map_add, map_mul, bind₁_C_right, bind₁_X_right, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.cons_val_three, ← hder, ← shiftGenRamanujanPoly_def]
  ring

/-- Explicit value $R_2(x, y, z, t) = x + y + t + z$. -/
theorem shiftGenRamanujanPoly_two :
    shiftGenRamanujanPoly 2 = X 0 + X 1 + X 3 + X 2 := by
  rw [shiftGenRamanujanPoly_def, genRamanujanPoly_two]
  simp only [map_add, bind₁_X_right, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_three, Matrix.tail_cons, Matrix.cons_val_two]
  ring

/-- Specialization $R_n(1, y, 1, 1) = H_{n+1}(y)$ for all $n \ge 1$. -/
theorem shiftGenRamanujanPoly_eval_one_one {n : ℕ} (hn : 1 ≤ n) :
    eval₂ Polynomial.C ![1, Polynomial.X, 1, 1] (shiftGenRamanujanPoly n) =
      gregTreePoly (n + 1) := by
  rw [shiftGenRamanujanPoly_def, gregTreePoly_succ_eq_genRamanujanPoly hn]
  change (eval₂Hom Polynomial.C ![1, Polynomial.X, 1, 1])
      (bind₁ ![X 0, X 1 + 1, X 2, X 3 - 1] (genRamanujanPoly n)) =
    (eval₂Hom Polynomial.C ![1, Polynomial.X + 1, 1, 0]) (genRamanujanPoly n)
  rw [eval₂Hom_bind₁]
  congr 2
  funext i
  fin_cases i <;> simp [map_sub, map_add, map_one]

/-- Double-factorial specialization $R_{n+1}(0, y, 0, 1) = (2n - 1)!! (y + 1)^n$ for $n \ge 1$. -/
theorem shiftGenRamanujanPoly_eval_doubleFactorial {n : ℕ} (hn : 1 ≤ n) :
    eval₂ Polynomial.C ![0, Polynomial.X, 0, 1] (shiftGenRamanujanPoly (n + 1)) =
      ((Nat.doubleFactorial (2 * n - 1) : ℕ) : ℤ) • (Polynomial.X + 1) ^ n := by
  induction n, hn using Nat.le_induction with
  | base => rw [shiftGenRamanujanPoly_two]; simp
  | succ n hn ih =>
    have hder : ∀ p : MvPolynomial (Fin 4) ℤ,
        Polynomial.derivative (eval₂ Polynomial.C ![0, Polynomial.X, 0, 1] p) =
          eval₂ Polynomial.C ![0, Polynomial.X, 0, 1] (pderiv 1 p) :=
      derivative_eval₂_fin4_shift 0 Polynomial.X 0 1 (by simp) (by simp) (by simp) (by simp)
    rw [shiftGenRamanujanPoly_succ (by omega : 1 ≤ n + 1)]
    simp only [eval₂_add, eval₂_mul, eval₂_X, Matrix.cons_val_zero, eval₂_C,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_one,
      Matrix.cons_val_three, eval₂_one, mul_zero, zero_add, ← hder, ih, Polynomial.smul_eq_C_mul]
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_pow, Polynomial.derivative_add,
      Polynomial.derivative_X, Polynomial.derivative_one, add_zero, mul_one]
    have hmul :
        (Polynomial.X + 1) * (Polynomial.X + 1) *
            (Polynomial.C ((Nat.doubleFactorial (2 * n - 1) : ℕ) : ℤ) *
              (Polynomial.C (n : ℤ) * (Polynomial.X + 1) ^ (n - 1))) =
          (Polynomial.X + 1) * Polynomial.C ((Nat.doubleFactorial (2 * n - 1) : ℕ) : ℤ) *
            Polynomial.C (n : ℤ) * ((Polynomial.X + 1) * (Polynomial.X + 1) ^ (n - 1)) := by
      ring
    rw [hmul, ← pow_succ', Nat.sub_add_cancel hn,
      show 2 * (n + 1) - 1 = (2 * n - 1) + 2 by omega, Nat.doubleFactorial_add_two,
      show 2 * n - 1 + 2 = 2 * n + 1 by omega]
    simp only [map_natCast]
    push_cast; ring

/-- Ward-number specialization
$R_n(0, y, 0, 0) = \sum_{k=0}^{n-1} S_2(n - 1 + k, k) y^k$ for $n \ge 1$. -/
theorem shiftGenRamanujanPoly_eval_ward {n : ℕ} (hn : 1 ≤ n) :
    eval₂ Polynomial.C ![0, Polynomial.X, 0, 0] (shiftGenRamanujanPoly n) =
      ∑ k ∈ Finset.range n,
        Polynomial.C (Nat.stirlingSecondAssoc2 (n - 1 + k) k : ℤ) * Polynomial.X ^ k := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hder : ∀ p : MvPolynomial (Fin 4) ℤ,
        Polynomial.derivative (eval₂ Polynomial.C ![0, Polynomial.X, 0, 0] p) =
          eval₂ Polynomial.C ![0, Polynomial.X, 0, 0] (pderiv 1 p) :=
      derivative_eval₂_fin4_shift 0 Polynomial.X 0 0 (by simp) (by simp) (by simp) (by simp)
    rw [shiftGenRamanujanPoly_succ hn]
    simp only [eval₂_add, eval₂_mul, eval₂_X, Matrix.cons_val_zero, eval₂_C,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_one,
      Matrix.cons_val_three, eval₂_one, mul_zero, zero_add, add_zero, ← hder, ih, map_sum,
      Finset.mul_sum]
    let S : ℕ → ℕ := fun k ↦ Nat.stirlingSecondAssoc2 (n - 1 + k) k
    have hdsum :
        (∑ k ∈ Finset.range n, Polynomial.X * (Polynomial.X + 1) *
            Polynomial.derivative (Polynomial.C (S k : ℤ) * Polynomial.X ^ k)) =
          (∑ k ∈ Finset.range n, Polynomial.C ((k : ℤ) * (S k : ℤ)) * Polynomial.X ^ (k + 1)) +
            ∑ k ∈ Finset.range n, Polynomial.C ((k : ℤ) * (S k : ℤ)) * Polynomial.X ^ k := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
      rcases k with _ | k
      · simp
      · rw [Nat.add_sub_cancel, pow_succ]
        simp only [Polynomial.C_mul, map_natCast]; push_cast; ring
    have hnsum :
        (∑ k ∈ Finset.range n,
            Polynomial.X * Polynomial.C (n : ℤ) * (Polynomial.C (S k : ℤ) * Polynomial.X ^ k)) =
          ∑ k ∈ Finset.range n, Polynomial.C ((n : ℤ) * (S k : ℤ)) * Polynomial.X ^ (k + 1) := by
      refine Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ', Polynomial.C_mul]; ring
    rw [hdsum, hnsum, ← add_assoc, ← Finset.sum_add_distrib]
    have hshift_up :
        (∑ k ∈ Finset.range n,
            (Polynomial.C ((n : ℤ) * (S k : ℤ)) * Polynomial.X ^ (k + 1) +
              Polynomial.C ((k : ℤ) * (S k : ℤ)) * Polynomial.X ^ (k + 1))) =
          ∑ j ∈ Finset.range (n + 1),
            (if j = 0 then (0 : Polynomial ℤ)
              else Polynomial.C (((n + j - 1 : ℕ) : ℤ) * (S (j - 1) : ℤ)) * Polynomial.X ^ j) := by
      rw [Finset.sum_range_succ' _ n, ite_eq_left rfl, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel, ← add_mul, ← Polynomial.C_add,
        ← add_mul, show n + (k + 1) - 1 = n + k by omega]
      simp
    have hpad_same :
        (∑ k ∈ Finset.range n, Polynomial.C ((k : ℤ) * (S k : ℤ)) * Polynomial.X ^ k) =
          ∑ j ∈ Finset.range (n + 1),
            (if j = n then (0 : Polynomial ℤ)
              else Polynomial.C ((j : ℤ) * (S j : ℤ)) * Polynomial.X ^ j) := by
      rw [Finset.sum_range_succ _ n, ite_eq_left rfl, add_zero]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k < n := Finset.mem_range.mp hk
      simp [show k ≠ n by omega]
    rw [hshift_up, hpad_same, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases j with _ | j
    · rcases n with _ | m
      · omega
      · simp [S, Nat.stirlingSecondAssoc2_succ_zero]
    · simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, ↓reduceIte]
      have hrec : Nat.stirlingSecondAssoc2 (n + (j + 1)) (j + 1) =
          (j + 1) * Nat.stirlingSecondAssoc2 (n + j) (j + 1) + (n + j) * S j := by
        rw [show n + (j + 1) = (n - 1 + j) + 2 by omega, Nat.stirlingSecondAssoc2_add_two_succ,
          show (n - 1 + j) + 1 = n + j by omega]
      by_cases hjn : j + 1 = n
      · subst hjn; simp only [↓reduceIte, add_zero]
        have hvan : Nat.stirlingSecondAssoc2 (j + 1 + j) (j + 1) = 0 :=
          Nat.stirlingSecondAssoc2_eq_zero_of_lt_two_mul (by omega)
        rw [hrec, hvan, mul_zero, zero_add, show j + 1 + (j + 1) - 1 = j + 1 + j by omega]
        simp
      · simp only [hjn, ↓reduceIte, ← add_mul, ← Polynomial.C_add]
        congr 1
        rw [Polynomial.C_inj]
        dsimp only [S] at hrec ⊢
        rw [hrec, show n - 1 + (j + 1) = n + j by omega,
          show n + (j + 1) - 1 = n + j by omega]
        push_cast; ring

/-- Change of variables $R_n(x, y - 1, z, y t + 1) = Q_n(x, y, z, y t)$ for all
$n \in \mathbb{N}$. -/
theorem shiftGenRamanujanPoly_change_prop (n : ℕ) :
    bind₁ ![X 0, X 1 - 1, X 2, X 1 * X 3 + 1] (shiftGenRamanujanPoly n) =
      bind₁ ![X 0, X 1, X 2, X 1 * X 3] (genRamanujanPoly n) := by
  rw [shiftGenRamanujanPoly_def, bind₁_bind₁]
  congr 2
  funext i
  fin_cases i <;> simp

end Papers.arxiv_1905_02083

end

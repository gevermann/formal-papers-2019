module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Calogero, Farrin Payandeh,
   "Solvable Systems Featuring 2 Dependent Variables Evolving in Discrete-Time via 2
   Nonlinearly-Coupled First-Order Recursion Relations with Polynomial Right-Hand Sides",
   arXiv:1904.02706 (v1), https://arxiv.org/abs/1904.02706, DOI:
   https://doi.org/10.1080/14029251.2019.1591729. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.Polynomial.Vieta

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-!
# Polynomial Root–Coefficient Identities for Continuous- and Discrete-Time Systems

This module formalizes the Vieta polynomial identities from Section 1 and Remark 2-1 of
Calogero and Payandeh (`arXiv:1904.02706v1`):

1. Monic polynomials parameterized by their non-leading coefficients `monicPolyOfCoeffs` and
   signed elementary symmetric polynomials `vietaCoeff` (`Mathlib.RingTheory.Polynomial.Vieta`).
2. The continuous-time identity relating derivatives of roots and polynomial coefficients when
   roots are distinct.
3. The general discrete-time difference identity relating updated roots `xNext` to prior roots `x`
   and coefficient increments `yNext - y`, together with its `N = 2` specialization, quadratic
   polynomial factorization, and explicit algebraic inversion by radicals.

## Main declarations

* `Papers.arxiv_1904_02706.monicPolyOfCoeffs`: monic polynomial `X ^ N + ∑ m, C (y m) * X ^ ...`.
* `Papers.arxiv_1904_02706.vietaCoeff`: `m`-th signed elementary symmetric polynomial of roots.
* `Papers.arxiv_1904_02706.vieta_poly_eq_prod`: Vieta factorization of `monicPolyOfCoeffs`.
* `Papers.arxiv_1904_02706.continuous_time_roots_deriv_eq`: continuous-time derivative identity.
* `Papers.arxiv_1904_02706.discrete_time_roots_coeff_identity`: discrete-time identity for `N`.
* `Papers.arxiv_1904_02706.discrete_time_two_roots_identity`,
  `Papers.arxiv_1904_02706.discrete_time_two_roots_eq_zero`: `N = 2` specializations.
* `Papers.arxiv_1904_02706.quadratic_vieta_poly_eq`,
  `Papers.arxiv_1904_02706.quadratic_vieta_invert_of_sq_eq`: quadratic factorization and
  explicit algebraic inversion of the Vieta map.

## Source correspondence

In `main.tex` (`arXiv:1904.02706v1`):

* Eq. (1a) (lines 150–154): `monicPolyOfCoeffs`, `vieta_poly_eq_prod`, `vieta_eval_eq_prod`.
* Eq. (1b) (lines 166–168, using degree `(m : ℕ) + 1` for the elementary symmetric sum):
  `vietaCoeff`, `vietaCoeff_eq_sum_powersetCard`.
* Eq. (2) (lines 196–198): `continuous_time_roots_deriv_eq`,
  `continuous_time_roots_deriv_mul_eq`.
* Eq. (4) (lines 286–288): `discrete_time_roots_coeff_identity`.
* Eqs. (5a)–(5b) (lines 294–303):
  `discrete_time_two_roots_identity`, `discrete_time_two_roots_eq_zero`.
* Eq. (9), Remark 2-1, and Eq. (10) (lines 345–363): `quadratic_vieta_poly_eq`,
  `quadratic_vieta_eval_eq_zero_iff`, `quadratic_vieta_roots_eq`,
  `quadratic_vieta_invert_of_sq_eq`.
-/

public section

namespace Papers.arxiv_1904_02706

open Polynomial

section Vieta

variable {R : Type*} [CommRing R]

/-- The monic polynomial `z ^ N + ∑ m = 0..N-1, y m * z ^ (N - (m + 1))` parameterized by its
non-leading coefficients `y : Fin N → R`. -/
noncomputable def monicPolyOfCoeffs {N : ℕ} (y : Fin N → R) : R[X] :=
  X ^ N + ∑ m : Fin N, C (y m) * X ^ (N - ((m : ℕ) + 1))

/-- Definitional unfolding of `monicPolyOfCoeffs`. -/
theorem monicPolyOfCoeffs_def {N : ℕ} (y : Fin N → R) :
    monicPolyOfCoeffs y =
      X ^ N + ∑ m : Fin N, C (y m) * X ^ (N - ((m : ℕ) + 1)) := by
  unfold monicPolyOfCoeffs
  rfl

/-- Evaluation of `monicPolyOfCoeffs` at `z : R`. -/
@[simp]
theorem monicPolyOfCoeffs_eval {N : ℕ} (y : Fin N → R) (z : R) :
    (monicPolyOfCoeffs y).eval z =
      z ^ N + ∑ m : Fin N, y m * z ^ (N - ((m : ℕ) + 1)) := by
  rw [monicPolyOfCoeffs_def]
  simp only [← coe_evalRingHom, map_add, map_pow, map_sum, map_mul]
  simp only [coe_evalRingHom, eval_X, eval_C]

/-- The `(m + 1)`-st signed elementary symmetric polynomial `(-1)^(m+1) e_{m+1}(x₀, ..., x_{N-1})`
giving the coefficient of `z^(N-(m+1))` in `∏ j, (z - x j)`. -/
noncomputable def vietaCoeff {N : ℕ} (x : Fin N → R) (m : Fin N) : R :=
  (-1 : R) ^ ((m : ℕ) + 1) * (Finset.univ.val.map x).esymm ((m : ℕ) + 1)

/-- Definitional unfolding of `vietaCoeff`. -/
theorem vietaCoeff_def {N : ℕ} (x : Fin N → R) (m : Fin N) :
    vietaCoeff x m =
      (-1 : R) ^ ((m : ℕ) + 1) * (Finset.univ.val.map x).esymm ((m : ℕ) + 1) := by
  unfold vietaCoeff
  rfl

/-- Expressing `vietaCoeff x m` explicitly as the signed sum over `(m + 1)`-element index subsets
of `Fin N`. -/
theorem vietaCoeff_eq_sum_powersetCard {N : ℕ} (x : Fin N → R) (m : Fin N) :
    vietaCoeff x m =
      (-1 : R) ^ ((m : ℕ) + 1) *
        ∑ t ∈ Finset.univ.powersetCard ((m : ℕ) + 1), ∏ i ∈ t, x i := by
  rw [vietaCoeff_def, ← Finset.esymm_map_val]

/-- **Vieta's polynomial identity**: `monicPolyOfCoeffs (vietaCoeff x)` equals
`∏ j : Fin N, (X - C (x j))`. -/
theorem vieta_poly_eq_prod {N : ℕ} (x : Fin N → R) :
    monicPolyOfCoeffs (vietaCoeff x) = ∏ j : Fin N, (X - C (x j)) := by
  let s : Multiset R := Finset.univ.val.map x
  have hs_card : Multiset.card s = N := by
    simp [s]
  have hprod : ∏ j : Fin N, (X - C (x j)) = (s.map fun t ↦ X - C t).prod := by
    simp [s, Finset.prod_eq_multiset_prod, Function.comp_def]
  rw [hprod, Multiset.prod_X_sub_X_eq_sum_esymm, hs_card, monicPolyOfCoeffs_def]
  rw [Finset.sum_range_succ']
  simp only [pow_zero, one_mul, tsub_zero, Multiset.esymm_zero, map_one, add_comm]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun k ↦ (-1 : R[X]) ^ (k + 1) *
    (C (s.esymm (k + 1)) * X ^ (N - (k + 1))))]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [vietaCoeff_def, map_mul, map_pow, map_neg, map_one, mul_assoc]

/-- Evaluation form of Vieta's identity at any scalar `z : R`. -/
theorem vieta_eval_eq_prod {N : ℕ} (x : Fin N → R) (z : R) :
    z ^ N + ∑ m : Fin N, vietaCoeff x m * z ^ (N - ((m : ℕ) + 1)) =
      ∏ j : Fin N, (z - x j) := by
  have h := congrArg (Polynomial.eval z) (vieta_poly_eq_prod x)
  simpa [eval_prod] using h

end Vieta

section ContinuousTime

/-- **Continuous-time root–coefficient derivative identity (uninverted form)**: if the monic
polynomial with coefficients `y · s` factors at every time `s` with roots `x · s`, and both `x`
and `y` are differentiable at `t`, then for each root index `n`,
`x' n * ∏ l ∈ Finset.univ.erase n, (x n t - x l t) = -∑ m, y' m * (x n t) ^ (N - (m + 1))`. -/
theorem continuous_time_roots_deriv_mul_eq {N : ℕ} {x y : Fin N → ℝ → ℂ} {t : ℝ}
    {x' y' : Fin N → ℂ}
    (hvieta : ∀ s, monicPolyOfCoeffs (fun m ↦ y m s) =
      ∏ j : Fin N, (Polynomial.X - Polynomial.C (x j s)))
    (hx_deriv : ∀ j, HasDerivAt (x j) (x' j) t)
    (hy_deriv : ∀ m, HasDerivAt (y m) (y' m) t)
    (n : Fin N) :
    x' n * ∏ l ∈ Finset.univ.erase n, (x n t - x l t) =
      -∑ m : Fin N, y' m * (x n t) ^ (N - ((m : ℕ) + 1)) := by
  let z : ℂ := x n t
  have hfun :
      (fun s : ℝ ↦ z ^ N + ∑ m : Fin N, y m s * z ^ (N - ((m : ℕ) + 1))) =
        fun s : ℝ ↦ ∏ j : Fin N, (z - x j s) := by
    ext s
    have hs := congrArg (Polynomial.eval z) (hvieta s)
    simpa [eval_prod] using hs
  have hderiv_lhs :
      HasDerivAt (fun s : ℝ ↦ z ^ N + ∑ m : Fin N, y m s * z ^ (N - ((m : ℕ) + 1)))
        (∑ m : Fin N, y' m * z ^ (N - ((m : ℕ) + 1))) t := by
    have hsum :
        HasDerivAt (fun s : ℝ ↦ ∑ m : Fin N, y m s * z ^ (N - ((m : ℕ) + 1)))
          (∑ m : Fin N, y' m * z ^ (N - ((m : ℕ) + 1))) t :=
      HasDerivAt.fun_sum (u := Finset.univ) (A := fun m s ↦ y m s * z ^ (N - ((m : ℕ) + 1)))
        (A' := fun m ↦ y' m * z ^ (N - ((m : ℕ) + 1))) fun m _ ↦
          (hy_deriv m).mul_const (z ^ (N - ((m : ℕ) + 1)))
    simpa [zero_add] using (hasDerivAt_const t (z ^ N)).fun_add hsum
  have hderiv_rhs :
      HasDerivAt (fun s : ℝ ↦ ∏ j : Fin N, (z - x j s))
        (∑ j : Fin N, (∏ l ∈ Finset.univ.erase j, (z - x l t)) * (-x' j)) t := by
    have hprod := HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset (Fin N)))
      (f := fun j s ↦ z - x j s) (f' := fun j ↦ -x' j) fun j _ ↦ by
        simpa [zero_sub] using (hasDerivAt_const t z).fun_sub (hx_deriv j)
    simpa [smul_eq_mul] using hprod
  rw [hfun] at hderiv_lhs
  have heq := hderiv_rhs.unique hderiv_lhs
  have hsingle :
      (∑ j : Fin N, (∏ l ∈ Finset.univ.erase j, (z - x l t)) * (-x' j)) =
        (∏ l ∈ Finset.univ.erase n, (z - x l t)) * (-x' n) := by
    refine Finset.sum_eq_single n (fun j _ hj ↦ ?_) (fun hn ↦ (hn (Finset.mem_univ n)).elim)
    have hprod_zero : (∏ l ∈ Finset.univ.erase j, (z - x l t)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj.symm, Finset.mem_univ n⟩) (sub_self z)
    rw [hprod_zero, zero_mul]
  rw [hsingle] at heq
  linear_combination -heq

/-- **Continuous-time root–coefficient derivative identity**: assuming the roots `x · t` are
pairwise distinct at `t`, the velocity `x' n` satisfies
`x' n = -(∏ l ≠ n, (x n t - x l t))⁻¹ * ∑ m, y' m * (x n t) ^ (N - (m + 1))`. -/
theorem continuous_time_roots_deriv_eq {N : ℕ} {x y : Fin N → ℝ → ℂ} {t : ℝ}
    {x' y' : Fin N → ℂ}
    (hvieta : ∀ s, monicPolyOfCoeffs (fun m ↦ y m s) =
      ∏ j : Fin N, (Polynomial.X - Polynomial.C (x j s)))
    (hx_deriv : ∀ j, HasDerivAt (x j) (x' j) t)
    (hy_deriv : ∀ m, HasDerivAt (y m) (y' m) t)
    (n : Fin N) (hdistinct : ∀ l, l ≠ n → x n t ≠ x l t) :
    x' n =
      -(∏ l ∈ Finset.univ.erase n, (x n t - x l t))⁻¹ *
        ∑ m : Fin N, y' m * (x n t) ^ (N - ((m : ℕ) + 1)) := by
  have hprod_ne : (∏ l ∈ Finset.univ.erase n, (x n t - x l t)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro l hl
    rw [Finset.mem_erase] at hl
    exact sub_ne_zero.mpr (hdistinct l hl.1)
  have hmul := continuous_time_roots_deriv_mul_eq hvieta hx_deriv hy_deriv n
  calc
    x' n = (x' n * ∏ l ∈ Finset.univ.erase n, (x n t - x l t)) *
        (∏ l ∈ Finset.univ.erase n, (x n t - x l t))⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hprod_ne, mul_one]
    _ = (-∑ m : Fin N, y' m * (x n t) ^ (N - ((m : ℕ) + 1))) *
        (∏ l ∈ Finset.univ.erase n, (x n t - x l t))⁻¹ := by rw [hmul]
    _ = -(∏ l ∈ Finset.univ.erase n, (x n t - x l t))⁻¹ *
        ∑ m : Fin N, y' m * (x n t) ^ (N - ((m : ℕ) + 1)) := by ring

end ContinuousTime

section DiscreteTime

variable {R : Type*} [CommRing R]

/-- **Discrete-time polynomial root–coefficient difference identity** for arbitrary degree `N`:
if `monicPolyOfCoeffs y = ∏ j, (X - C (x j))` and
`monicPolyOfCoeffs yNext = ∏ j, (X - C (xNext j))`, then
`∏ j, (xNext n - x j) + ∑ m, (yNext m - y m) * (xNext n) ^ (N - (m + 1)) = 0` for all `n`. -/
theorem discrete_time_roots_coeff_identity {N : ℕ} {x xNext y yNext : Fin N → R}
    (hy : monicPolyOfCoeffs y = ∏ j : Fin N, (X - C (x j)))
    (hyNext : monicPolyOfCoeffs yNext = ∏ j : Fin N, (X - C (xNext j)))
    (n : Fin N) :
    (∏ j : Fin N, (xNext n - x j)) +
      ∑ m : Fin N, (yNext m - y m) * (xNext n) ^ (N - ((m : ℕ) + 1)) = 0 := by
  have heval_y := congrArg (Polynomial.eval (xNext n)) hy
  have heval_yNext := congrArg (Polynomial.eval (xNext n)) hyNext
  simp only [monicPolyOfCoeffs_eval, eval_prod, eval_sub, eval_X, eval_C] at heval_y heval_yNext
  have hprod_zero : (∏ j : Fin N, (xNext n - xNext j)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ n) (sub_self (xNext n))
  rw [hprod_zero] at heval_yNext
  have hsum :
      (∑ m : Fin N, (yNext m - y m) * (xNext n) ^ (N - ((m : ℕ) + 1))) =
        (∑ m : Fin N, yNext m * (xNext n) ^ (N - ((m : ℕ) + 1))) -
          (∑ m : Fin N, y m * (xNext n) ^ (N - ((m : ℕ) + 1))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  rw [← heval_y, hsum]
  linear_combination heval_yNext

/-- **Discrete-time `N = 2` root–coefficient identity**: with `y₁ = -(x₁ + x₂)` and
`y₂ = x₁ * x₂`, the expression `(xNext - x₁) * (xNext - x₂) + (yNext₁ - y₁) * xNext + (yNext₂ - y₂)`
reduces to `xNext ^ 2 + yNext₁ * xNext + yNext₂`. -/
theorem discrete_time_two_roots_identity {x₁ x₂ xNext y₁ y₂ yNext₁ yNext₂ : R}
    (hy₁ : y₁ = -(x₁ + x₂)) (hy₂ : y₂ = x₁ * x₂) :
    (xNext - x₁) * (xNext - x₂) + (yNext₁ - y₁) * xNext + (yNext₂ - y₂) =
      xNext ^ 2 + yNext₁ * xNext + yNext₂ := by
  rw [hy₁, hy₂]
  ring

/-- **Homogeneous vanishing form of the `N = 2` discrete-time root–coefficient identity**: if
`y₁ = -(x 0 + x 1)`, `y₂ = x 0 * x 1`, `yNext₁ = -(xNext 0 + xNext 1)`, and
`yNext₂ = xNext 0 * xNext 1`, then
`(xNext n - x 0) * (xNext n - x 1) + (yNext₁ - y₁) * xNext n + (yNext₂ - y₂) = 0` for each
`n : Fin 2`. -/
theorem discrete_time_two_roots_eq_zero {x xNext : Fin 2 → R} {y₁ y₂ yNext₁ yNext₂ : R}
    (hy₁ : y₁ = -(x 0 + x 1)) (hy₂ : y₂ = x 0 * x 1)
    (hyNext₁ : yNext₁ = -(xNext 0 + xNext 1)) (hyNext₂ : yNext₂ = xNext 0 * xNext 1)
    (n : Fin 2) :
    (xNext n - x 0) * (xNext n - x 1) + (yNext₁ - y₁) * xNext n + (yNext₂ - y₂) = 0 := by
  rw [discrete_time_two_roots_identity hy₁ hy₂, hyNext₁, hyNext₂]
  fin_cases n <;> simp only [Fin.zero_eta, Fin.mk_one] <;> ring

/-- **Monic quadratic Vieta factorization**: if `y₁ = -(x₁ + x₂)` and `y₂ = x₁ * x₂`, then
`X ^ 2 + C y₁ * X + C y₂ = (X - C x₁) * (X - C x₂)`. -/
theorem quadratic_vieta_poly_eq {x₁ x₂ y₁ y₂ : R}
    (hy₁ : y₁ = -(x₁ + x₂)) (hy₂ : y₂ = x₁ * x₂) :
    (X ^ 2 + C y₁ * X + C y₂ : R[X]) = (X - C x₁) * (X - C x₂) := by
  rw [hy₁, hy₂]
  simp only [map_neg, map_add, map_mul]
  ring

/-- Quadratic Vieta root characterization over a domain: `z ^ 2 + y₁ * z + y₂ = 0` if and only if
`z = x₁` or `z = x₂`, where `y₁ = -(x₁ + x₂)` and `y₂ = x₁ * x₂`. -/
theorem quadratic_vieta_eval_eq_zero_iff [IsDomain R] {x₁ x₂ y₁ y₂ z : R}
    (hy₁ : y₁ = -(x₁ + x₂)) (hy₂ : y₂ = x₁ * x₂) :
    z ^ 2 + y₁ * z + y₂ = 0 ↔ z = x₁ ∨ z = x₂ := by
  have hfac : z ^ 2 + y₁ * z + y₂ = (z - x₁) * (z - x₂) := by
    rw [hy₁, hy₂]
    ring
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Quadratic Vieta root-multiset equality over a domain: the roots of `X ^ 2 + C y₁ * X + C y₂`
are precisely `{x₁, x₂}`, where `y₁ = -(x₁ + x₂)` and `y₂ = x₁ * x₂`. -/
theorem quadratic_vieta_roots_eq [IsDomain R] {x₁ x₂ y₁ y₂ : R}
    (hy₁ : y₁ = -(x₁ + x₂)) (hy₂ : y₂ = x₁ * x₂) :
    (X ^ 2 + C y₁ * X + C y₂ : R[X]).roots = {x₁, x₂} := by
  rw [quadratic_vieta_poly_eq hy₁ hy₂, roots_mul, roots_X_sub_C, roots_X_sub_C]
  · simp [Multiset.insert_eq_cons]
  · exact mul_ne_zero (X_sub_C_ne_zero x₁) (X_sub_C_ne_zero x₂)

/-- **Explicit algebraic inversion of the quadratic Vieta map**: over any field of characteristic
not equal to `2`, if `y₁ = -(x₁ + x₂)`, `y₂ = x₁ * x₂`, and `δ ^ 2 = y₁ ^ 2 - 4 * y₂`, then up to
transposition `(x₁, x₂)` equals `((-y₁ + δ) / 2, (-y₁ - δ) / 2)`. -/
theorem quadratic_vieta_invert_of_sq_eq {K : Type*} [Field K] (hchar : (2 : K) ≠ 0)
    {x₁ x₂ y₁ y₂ δ : K} (hy₁ : y₁ = -(x₁ + x₂)) (hy₂ : y₂ = x₁ * x₂)
    (hδ : δ ^ 2 = y₁ ^ 2 - 4 * y₂) :
    (x₁ = (-y₁ + δ) / 2 ∧ x₂ = (-y₁ - δ) / 2) ∨
      (x₁ = (-y₁ - δ) / 2 ∧ x₂ = (-y₁ + δ) / 2) := by
  have hsq : (δ - (x₁ - x₂)) * (δ + (x₁ - x₂)) = 0 := by
    calc
      (δ - (x₁ - x₂)) * (δ + (x₁ - x₂)) = δ ^ 2 - (x₁ - x₂) ^ 2 := by ring
      _ = (y₁ ^ 2 - 4 * y₂) - (x₁ - x₂) ^ 2 := by rw [hδ]
      _ = 0 := by rw [hy₁, hy₂]; ring
  rcases mul_eq_zero.mp hsq with hpos | hneg
  · left
    have hδ_eq : δ = x₁ - x₂ := sub_eq_zero.mp hpos
    rw [hδ_eq, hy₁]
    constructor <;>
    · apply mul_right_cancel₀ hchar
      rw [div_mul_cancel₀ _ hchar]
      ring
  · right
    have hδ_eq : δ = -(x₁ - x₂) := eq_neg_of_add_eq_zero_left hneg
    rw [hδ_eq, hy₁]
    constructor <;>
    · apply mul_right_cancel₀ hchar
      rw [div_mul_cancel₀ _ hchar]
      ring

end DiscreteTime

end Papers.arxiv_1904_02706

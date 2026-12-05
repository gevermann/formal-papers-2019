module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mongkhon Tuntapthai,
"Quadratic addition rules for three q-integers", arXiv:1911.06449 (v1),
https://arxiv.org/abs/1911.06449. Original paper copyright (c) 2019 Mongkhon
Tuntapthai, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Polynomial.AlgebraMap

import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Ring.GeomSum

/-!
# Quadratic Addition Rules for Three $q$-Integers and Two-Variable $q$-Functional Equations

This module formalizes the polynomial $q$-integers, $q$-addition operations, two-variable
$q$-functional equations, and first-kind quadratic addition rules for three $q$-integers from
Sections 1, 2, and 5 of Mongkhon Tuntapthai, *"Quadratic addition rules for three $q$-integers"*
(`arXiv:1911.06449v1`).

Working characteristic-freely over semirings and commutative rings via the polynomial $q$-integers
`Papers.arxiv_1911_06449.polyQInt R n` ($[n]_X = \sum_{i = 0}^{n - 1} X^i \in R[X]$), we establish:

1. The $q$-integers $[n]_q = \sum_{i = 0}^{n - 1} q^i$ and universal polynomial $q$-integers
   $[n]_X \in R[X]$, together with their basic recurrences, telescoping laws, evaluation at $q$,
   monicity, and regularity for $n \ge 1$.
2. The classical linear addition operation $x \oplus_\ell y = x + X^m y$, the two classical
   quadratic addition operations $x \oplus_1 y = x + y + (X - 1) x y$ and
   $x \oplus_2 y = X^n x + X^m y + (1 - X) x y$, and the mixed three-variable quadratic addition
   operation $\oplus(x, y, z) = x + X^m y + X^m z + X^m (X - 1) y z = x \oplus_\ell (y \oplus_1 z)$,
   together with their $q$-integer addition identities $[m + n]_X$ and $[m + n + k]_X$.
3. Complete denominator-cleared and explicit polynomial solution characterizations for the linear
   two-variable functional equation and both classical quadratic two-variable functional equations
   on sequences $f : \mathbb{N} \to R[X]$.
4. The general three-variable quadratic addition rule $\oplus_{\mathcal{S}, \mathcal{T},
   \mathcal{U}, \mathcal{V}}([m]_X, [n]_X, [k]_X)$, the full polynomial uniqueness theorem showing
   that a quadruple $(S, T, U, V)$ defines a first-kind quadratic addition rule for three
   $q$-integers if and only if $S_m = 1$, $T_m = U_m = X^m$, and $V_m = X^m (X - 1)$ for all
   $m \ge 1$, its specialization to constant sequences $S_m = a_m$, and the resulting degree
   obstruction when $\deg S_m > 2$.

## Main declarations

- `Papers.arxiv_1911_06449.qInt`, `Papers.arxiv_1911_06449.polyQInt`: characteristic-free
  $q$-integers $[n]_q = \sum_{i = 0}^{n - 1} q^i$ and universal polynomial $q$-integers
  $[n]_X \in R[X]$, with basic identities, evaluation, monicity, and regularity.
- `Papers.arxiv_1911_06449.linAddOp`, `Papers.arxiv_1911_06449.quadAddOp₁`,
  `Papers.arxiv_1911_06449.quadAddOp₂`, `Papers.arxiv_1911_06449.mixedQuadAddOp`: classical
  two-variable and mixed three-variable polynomial $q$-addition operations, with unfolding lemmas
  and $q$-integer identities `Papers.arxiv_1911_06449.linAddOp_polyQInt`,
  `Papers.arxiv_1911_06449.quadAddOp₁_polyQInt`, `Papers.arxiv_1911_06449.quadAddOp₂_polyQInt`,
  `Papers.arxiv_1911_06449.mixedQuadAddOp_eq_linAddOp_quadAddOp₁`, and
  `Papers.arxiv_1911_06449.mixedQuadAddOp_polyQInt`.
- `Papers.arxiv_1911_06449.IsLinearQFuncEq`,
  `Papers.arxiv_1911_06449.isLinearQFuncEq_polyQInt`,
  `Papers.arxiv_1911_06449.isLinearQFuncEq_iff_eq_polyQInt_mul`: the linear two-variable
  $q$-functional equation and its complete polynomial solution $f_n = [n]_X f_1$.
- `Papers.arxiv_1911_06449.IsQuadraticQFuncEq₁`,
  `Papers.arxiv_1911_06449.isQuadraticQFuncEq₁_polyQInt`,
  `Papers.arxiv_1911_06449.isQuadraticQFuncEq₁_iff_one_sub_X_mul`,
  `Papers.arxiv_1911_06449.isQuadraticQFuncEq₁_iff_eq_mul_qInt`: the first quadratic two-variable
  $q$-functional equation, its denominator-cleared power characterization, and its explicit
  polynomial solution $f_n = f_1 [n]_{1 + (X - 1) f_1}$.
- `Papers.arxiv_1911_06449.IsQuadraticQFuncEq₂`,
  `Papers.arxiv_1911_06449.isQuadraticQFuncEq₂_polyQInt`,
  `Papers.arxiv_1911_06449.isQuadraticQFuncEq₂_iff_one_sub_X_mul`,
  `Papers.arxiv_1911_06449.isQuadraticQFuncEq₂_iff_eq_mul_sum`: the second quadratic two-variable
  $q$-functional equation, its denominator-cleared power characterization, and its explicit
  homogeneous polynomial sum solution.
- `Papers.arxiv_1911_06449.quadAddRule`, `Papers.arxiv_1911_06449.quadAddRule_canonical`,
  `Papers.arxiv_1911_06449.IsFirstKindQuadraticAddRule`,
  `Papers.arxiv_1911_06449.isFirstKindQuadraticAddRule_canonical`: general quadratic addition
  rules for three $q$-integers and the first-kind property
  $\oplus_{\mathcal{S}, \mathcal{T}, \mathcal{U}, \mathcal{V}}([m]_X, [n]_X, [k]_X) =
  [m + n + k]_X$.
- `Papers.arxiv_1911_06449.isFirstKindQuadraticAddRule_iff_eq`,
  `Papers.arxiv_1911_06449.isFirstKindQuadraticAddRule_const_iff`: classification of all
  polynomial quadruples (and constant-first-component quadruples) defining a first-kind quadratic
  addition rule.
- `Papers.arxiv_1911_06449.not_isFirstKindQuadraticAddRule_of_exists_degree_gt_two`,
  `Papers.arxiv_1911_06449.not_isFirstKindQuadraticAddRule_of_exists_natDegree_gt_two`:
  non-existence of first-kind quadratic addition rules when $\deg S_m > 2$ for some $m \ge 1$.

## Source correspondence

- `Quadratic_addition_rules_for_three_q-integers.tex`, Section 1 (lines 123–177):
  - Definition of $[n]_q$ and $[0]_q = 0$ (lines 123–127): `Papers.arxiv_1911_06449.qInt`,
    `Papers.arxiv_1911_06449.polyQInt`.
  - Linear addition rule $\oplus_\ell$ (lines 129–134): `Papers.arxiv_1911_06449.linAddOp`,
    `Papers.arxiv_1911_06449.linAddOp_polyQInt`.
  - Non-linear quadratic addition rules $\oplus_1$, $\oplus_2$ (lines 140–148):
    `Papers.arxiv_1911_06449.quadAddOp₁`, `Papers.arxiv_1911_06449.quadAddOp₁_polyQInt`,
    `Papers.arxiv_1911_06449.quadAddOp₂`, `Papers.arxiv_1911_06449.quadAddOp₂_polyQInt`.
  - Mixed three-variable addition rule $\oplus([m]_q, [n]_q, [k]_q) =
    [m]_q \oplus_\ell ([n]_q \oplus_1 [k]_q)$ (lines 168–177):
    `Papers.arxiv_1911_06449.mixedQuadAddOp`,
    `Papers.arxiv_1911_06449.mixedQuadAddOp_eq_linAddOp_quadAddOp₁`,
    `Papers.arxiv_1911_06449.mixedQuadAddOp_polyQInt`.
- `Quadratic_addition_rules_for_three_q-integers.tex`, Sections 1 & 5 (lines 135–164, 563–579):
  - `(linear functional eq.)` (lines 135–138, 565–568): `Papers.arxiv_1911_06449.IsLinearQFuncEq`,
    `Papers.arxiv_1911_06449.isLinearQFuncEq_iff_eq_polyQInt_mul`.
  - `(quadratic functional eq. I)` (lines 151–152, 159–160, 570–573):
    `Papers.arxiv_1911_06449.IsQuadraticQFuncEq₁`,
    `Papers.arxiv_1911_06449.isQuadraticQFuncEq₁_iff_one_sub_X_mul`,
    `Papers.arxiv_1911_06449.isQuadraticQFuncEq₁_iff_eq_mul_qInt`.
  - `(quadratic functional eq. II)` (lines 154–156, 162–164, 575–579):
    `Papers.arxiv_1911_06449.IsQuadraticQFuncEq₂`,
    `Papers.arxiv_1911_06449.isQuadraticQFuncEq₂_iff_one_sub_X_mul`,
    `Papers.arxiv_1911_06449.isQuadraticQFuncEq₂_iff_eq_mul_sum`.
- `Quadratic_addition_rules_for_three_q-integers.tex`, Section 2 (lines 191–357):
  - General and first-kind quadratic addition rules (lines 191–204):
    `Papers.arxiv_1911_06449.quadAddRule`, `Papers.arxiv_1911_06449.quadAddRule_canonical`,
    `Papers.arxiv_1911_06449.IsFirstKindQuadraticAddRule`,
    `Papers.arxiv_1911_06449.isFirstKindQuadraticAddRule_canonical`.
  - Theorem 1 (lines 206–297, using Eq. (1)):
    `Papers.arxiv_1911_06449.isFirstKindQuadraticAddRule_const_iff` and its full polynomial
    generalization `Papers.arxiv_1911_06449.isFirstKindQuadraticAddRule_iff_eq`.
  - Theorem 2 (lines 301–357):
    `Papers.arxiv_1911_06449.not_isFirstKindQuadraticAddRule_of_exists_degree_gt_two`,
    `Papers.arxiv_1911_06449.not_isFirstKindQuadraticAddRule_of_exists_natDegree_gt_two`.
-/

public section

namespace Papers.arxiv_1911_06449

section QIntegers
open scoped Polynomial

/-- The characteristic-free $q$-integer $[n]_q = \sum_{i = 0}^{n - 1} q^i$ in a semiring `A`. -/
@[expose] def qInt {A : Type*} [Semiring A] (q : A) (n : ℕ) : A :=
  ∑ i ∈ Finset.range n, q ^ i

/-- Explicit unfolding of `Papers.arxiv_1911_06449.qInt` as a finite geometric sum. -/
lemma qInt_def {A : Type*} [Semiring A] (q : A) (n : ℕ) :
    qInt q n = ∑ i ∈ Finset.range n, q ^ i := rfl

/-- Base case $[0]_q = 0$ in a semiring `A`. -/
@[simp, grind =] lemma qInt_zero {A : Type*} [Semiring A] (q : A) : qInt q 0 = 0 := by
  simp [qInt_def]

/-- Evaluation $[1]_q = 1$ in a semiring `A`. -/
@[simp, grind =] lemma qInt_one_right {A : Type*} [Semiring A] (q : A) : qInt q 1 = 1 := by
  simp [qInt_def]

/-- Specialization $[n]_1 = n$ at $q = 1$ in a semiring `A`. -/
@[simp, grind =] lemma qInt_one_left {A : Type*} [Semiring A] (n : ℕ) :
    qInt (1 : A) n = (n : A) :=
  one_geom_sum n

/-- Right-step recurrence $[n + 1]_q = [n]_q + q^n$ in a semiring `A`. -/
@[grind =] lemma qInt_succ {A : Type*} [Semiring A] (q : A) (n : ℕ) :
    qInt q (n + 1) = qInt q n + q ^ n :=
  Finset.sum_range_succ (fun i ↦ q ^ i) n

/-- Addition law $[m + n]_q = [m]_q + q^m [n]_q$ in a semiring `A`. -/
lemma qInt_add {A : Type*} [Semiring A] (q : A) (m n : ℕ) :
    qInt q (m + n) = qInt q m + q ^ m * qInt q n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.add_succ, qInt_succ, ih, qInt_succ, mul_add, ← pow_add, add_assoc]

/-- Left telescoping identity $(1 - q) [n]_q = 1 - q^n$ in a ring `A`. -/
lemma one_sub_mul_qInt {A : Type*} [Ring A] (q : A) (n : ℕ) :
    (1 - q) * qInt q n = 1 - q ^ n :=
  mul_neg_geom_sum q n

/-- Right telescoping identity $[n]_q (q - 1) = q^n - 1$ in a ring `A`. -/
lemma qInt_mul_sub_one {A : Type*} [Ring A] (q : A) (n : ℕ) :
    qInt q n * (q - 1) = q ^ n - 1 :=
  geom_sum_mul q n

/-- The universal polynomial $q$-integer $[n]_X = \sum_{i = 0}^{n - 1} X^i \in R[X]$ over a
semiring `R`. -/
@[expose] noncomputable def polyQInt (R : Type*) [Semiring R] (n : ℕ) : R[X] :=
  qInt (Polynomial.X : R[X]) n

/-- Explicit unfolding of `Papers.arxiv_1911_06449.polyQInt` in terms of `qInt`. -/
lemma polyQInt_def (R : Type*) [Semiring R] (n : ℕ) :
    polyQInt R n = qInt (Polynomial.X : R[X]) n := rfl

/-- Base case $[0]_X = 0$ in $R[X]$. -/
@[simp, grind =] lemma polyQInt_zero (R : Type*) [Semiring R] : polyQInt R 0 = 0 := qInt_zero _

/-- Evaluation $[1]_X = 1$ in $R[X]$. -/
@[simp, grind =] lemma polyQInt_one (R : Type*) [Semiring R] : polyQInt R 1 = 1 := qInt_one_right _

/-- Right-step recurrence $[n + 1]_X = [n]_X + X^n$ in $R[X]$. -/
@[grind =] lemma polyQInt_succ (R : Type*) [Semiring R] (n : ℕ) :
    polyQInt R (n + 1) = polyQInt R n + Polynomial.X ^ n := qInt_succ _ n

/-- Evaluating `Papers.arxiv_1911_06449.polyQInt` at $q \in R$ recovers `qInt q n` over any
semiring `R`. -/
@[simp, grind =] lemma eval_polyQInt {R : Type*} [Semiring R] (q : R) (n : ℕ) :
    (polyQInt R n).eval q = qInt q n := by
  induction n with
  | zero => simp
  | succ n ih => rw [polyQInt_succ, Polynomial.eval_add, ih, Polynomial.eval_X_pow, qInt_succ]

private lemma degree_polyQInt_lt (R : Type*) [Semiring R] (n : ℕ) :
    (polyQInt R n).degree < (n : WithBot ℕ) := by
  induction n with
  | zero =>
    rw [polyQInt_zero, Polynomial.degree_zero]
    exact WithBot.bot_lt_coe 0
  | succ n ih =>
    rw [polyQInt_succ]
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
    · exact lt_trans ih (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n))
    · exact lt_of_le_of_lt (Polynomial.degree_X_pow_le n)
        (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n))

/-- Every positive universal polynomial $q$-integer $[n]_X \in R[X]$ ($n \ge 1$) is monic over
any semiring `R`. -/
lemma monic_polyQInt (R : Type*) [Semiring R] {n : ℕ} (hn : 0 < n) :
    (polyQInt R n).Monic := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [polyQInt_succ, add_comm]
  exact Polynomial.monic_X_pow_add (degree_polyQInt_lt R k)

/-- Every positive universal polynomial $q$-integer $[n]_X \in R[X]$ ($n \ge 1$) is regular over
any ring `R`. -/
lemma isRegular_polyQInt (R : Type*) [Ring R] {n : ℕ} (hn : 0 < n) :
    IsRegular (polyQInt R n) :=
  (monic_polyQInt R hn).isRegular

end QIntegers

section PrivateHelpers
open scoped Polynomial

private lemma polyQInt_two (R : Type*) [Semiring R] :
    polyQInt R 2 = 1 + Polynomial.X := by
  rw [polyQInt_succ, polyQInt_one, pow_one]

private lemma monic_X_sub_one (R : Type*) [CommRing R] :
    (Polynomial.X - 1 : R[X]).Monic := by
  rw [← map_one (Polynomial.C : R →+* R[X])]
  exact Polynomial.monic_X_sub_C (1 : R)

private lemma isRegular_one_sub_X (R : Type*) [CommRing R] :
    IsRegular (1 - Polynomial.X : R[X]) := by
  have heq : (1 - Polynomial.X : R[X]) = (-1 : R[X]) * (Polynomial.X - 1) := by ring
  rw [heq]
  exact isUnit_one.neg.isRegular.mul (monic_X_sub_one R).isRegular

private lemma sub_mul_sum_range_pow {A : Type*} [CommRing A] (a b : A) (n : ℕ) :
    (a - b) * (∑ i ∈ Finset.range n, a ^ i * b ^ (n - 1 - i)) = a ^ n - b ^ n :=
  (Commute.all a b).mul_geom_sum₂ n

end PrivateHelpers

section LinearAddition
open scoped Polynomial

/-- The classical linear $q$-addition operation $x \oplus_\ell y = x + X^m y$ on polynomials in
$R[X]$ over a semiring `R`. -/
@[expose] noncomputable def linAddOp {R : Type*} [Semiring R] (m : ℕ) (x y : R[X]) : R[X] :=
  x + Polynomial.X ^ m * y

/-- Explicit unfolding of `Papers.arxiv_1911_06449.linAddOp`. -/
lemma linAddOp_def {R : Type*} [Semiring R] (m : ℕ) (x y : R[X]) :
    linAddOp m x y = x + Polynomial.X ^ m * y := rfl

/-- Linear addition law $[m]_X \oplus_\ell [n]_X = [m + n]_X$ for universal polynomial $q$-integers
over any semiring `R`. -/
@[simp, grind =] lemma linAddOp_polyQInt (R : Type*) [Semiring R] (m n : ℕ) :
    linAddOp m (polyQInt R m) (polyQInt R n) = polyQInt R (m + n) := by
  rw [linAddOp_def, polyQInt_def, polyQInt_def, polyQInt_def, ← qInt_add]

end LinearAddition

section QuadraticAdditionOps
open scoped Polynomial

/-- The first classical quadratic $q$-addition operation $x \oplus_1 y = x + y + (X - 1) x y$ on
polynomials in $R[X]$ over a commutative ring `R`. -/
@[expose] noncomputable def quadAddOp₁ {R : Type*} [CommRing R] (x y : R[X]) : R[X] :=
  x + y + (Polynomial.X - 1) * x * y

private lemma quadAddOp₁_def {R : Type*} [CommRing R] (x y : R[X]) :
    quadAddOp₁ x y = x + y + (Polynomial.X - 1) * x * y := rfl

/-- First quadratic addition law $[m]_X \oplus_1 [n]_X = [m + n]_X$ for universal polynomial
$q$-integers over any commutative ring `R`. -/
@[simp, grind =] lemma quadAddOp₁_polyQInt (R : Type*) [CommRing R] (m n : ℕ) :
    quadAddOp₁ (polyQInt R m) (polyQInt R n) = polyQInt R (m + n) := by
  calc
    quadAddOp₁ (polyQInt R m) (polyQInt R n)
      = polyQInt R m + (1 + polyQInt R m * (Polynomial.X - 1)) * polyQInt R n := by
          rw [quadAddOp₁_def]
          ring
    _ = polyQInt R m + (1 + (Polynomial.X ^ m - 1)) * polyQInt R n := by
          rw [polyQInt_def R m, qInt_mul_sub_one, ← polyQInt_def R m]
    _ = linAddOp m (polyQInt R m) (polyQInt R n) := by
          rw [linAddOp_def]
          ring
    _ = polyQInt R (m + n) := linAddOp_polyQInt R m n

/-- The second classical quadratic $q$-addition operation
$x \oplus_2 y = X^n x + X^m y + (1 - X) x y$ on polynomials in $R[X]$ over a commutative
ring `R`. -/
@[expose] noncomputable def quadAddOp₂ {R : Type*} [CommRing R] (m n : ℕ) (x y : R[X]) : R[X] :=
  Polynomial.X ^ n * x + Polynomial.X ^ m * y + (1 - Polynomial.X) * x * y

private lemma quadAddOp₂_def {R : Type*} [CommRing R] (m n : ℕ) (x y : R[X]) :
    quadAddOp₂ m n x y =
      Polynomial.X ^ n * x + Polynomial.X ^ m * y + (1 - Polynomial.X) * x * y := rfl

/-- Second quadratic addition law $[m]_X \oplus_2 [n]_X = [m + n]_X$ for universal polynomial
$q$-integers over any commutative ring `R`. -/
@[simp, grind =] lemma quadAddOp₂_polyQInt (R : Type*) [CommRing R] (m n : ℕ) :
    quadAddOp₂ m n (polyQInt R m) (polyQInt R n) = polyQInt R (m + n) := by
  calc
    quadAddOp₂ m n (polyQInt R m) (polyQInt R n)
      = (Polynomial.X ^ n + (1 - Polynomial.X) * polyQInt R n) * polyQInt R m +
          Polynomial.X ^ m * polyQInt R n := by
          rw [quadAddOp₂_def]
          ring
    _ = (Polynomial.X ^ n + (1 - Polynomial.X ^ n)) * polyQInt R m +
          Polynomial.X ^ m * polyQInt R n := by
          rw [polyQInt_def R n, one_sub_mul_qInt, ← polyQInt_def R n]
    _ = linAddOp m (polyQInt R m) (polyQInt R n) := by
          rw [linAddOp_def]
          ring
    _ = polyQInt R (m + n) := linAddOp_polyQInt R m n

/-- The mixed three-variable quadratic $q$-addition operation
$\oplus(x, y, z) = x + X^m y + X^m z + X^m (X - 1) y z$ on polynomials in $R[X]$ over a
commutative ring `R`. -/
@[expose] noncomputable def mixedQuadAddOp {R : Type*} [CommRing R] (m : ℕ) (x y z : R[X]) : R[X] :=
  x + Polynomial.X ^ m * y + Polynomial.X ^ m * z +
    Polynomial.X ^ m * (Polynomial.X - 1) * y * z

/-- Explicit unfolding of `Papers.arxiv_1911_06449.mixedQuadAddOp`. -/
lemma mixedQuadAddOp_def {R : Type*} [CommRing R] (m : ℕ) (x y z : R[X]) :
    mixedQuadAddOp m x y z =
      x + Polynomial.X ^ m * y + Polynomial.X ^ m * z +
        Polynomial.X ^ m * (Polynomial.X - 1) * y * z := rfl

/-- The mixed three-variable quadratic addition operation factors as the composition
$\oplus(x, y, z) = x \oplus_\ell (y \oplus_1 z)$ of `Papers.arxiv_1911_06449.linAddOp` with
`Papers.arxiv_1911_06449.quadAddOp₁`. -/
theorem mixedQuadAddOp_eq_linAddOp_quadAddOp₁ {R : Type*} [CommRing R] (m : ℕ) (x y z : R[X]) :
    mixedQuadAddOp m x y z = linAddOp m x (quadAddOp₁ y z) := by
  rw [mixedQuadAddOp_def, linAddOp_def, quadAddOp₁_def]
  ring

/-- Mixed three-variable quadratic addition law
$\oplus([m]_X, [n]_X, [k]_X) = [m + n + k]_X$ for universal polynomial $q$-integers over any
commutative ring `R`. -/
@[simp, grind =] lemma mixedQuadAddOp_polyQInt (R : Type*) [CommRing R] (m n k : ℕ) :
    mixedQuadAddOp m (polyQInt R m) (polyQInt R n) (polyQInt R k) = polyQInt R (m + n + k) := by
  rw [mixedQuadAddOp_eq_linAddOp_quadAddOp₁, quadAddOp₁_polyQInt, linAddOp_polyQInt, add_assoc]

end QuadraticAdditionOps

section TwoVariableFunctionalEquations
open scoped Polynomial

/-- Predicate stating that a sequence of polynomials $f : \mathbb{N} \to R[X]$ over a semiring `R`
satisfies the linear $q$-functional equation $f_{m + n} = f_m + X^m f_n$ for all positive integers
$m, n \ge 1$. -/
@[expose] def IsLinearQFuncEq {R : Type*} [Semiring R] (f : ℕ → R[X]) : Prop :=
  ∀ ⦃m n : ℕ⦄, 0 < m → 0 < n → f (m + n) = linAddOp m (f m) (f n)

/-- Explicit unfolding of `Papers.arxiv_1911_06449.IsLinearQFuncEq`. -/
lemma isLinearQFuncEq_def {R : Type*} [Semiring R] (f : ℕ → R[X]) :
    IsLinearQFuncEq f = ∀ ⦃m n : ℕ⦄, 0 < m → 0 < n → f (m + n) = linAddOp m (f m) (f n) := rfl

/-- Equivalence unfolding `Papers.arxiv_1911_06449.IsLinearQFuncEq`. -/
@[simp, grind =] lemma isLinearQFuncEq_iff {R : Type*} [Semiring R] {f : ℕ → R[X]} :
    IsLinearQFuncEq f ↔ ∀ ⦃m n : ℕ⦄, 0 < m → 0 < n → f (m + n) = linAddOp m (f m) (f n) :=
  Iff.rfl

/-- The universal polynomial $q$-integer sequence `Papers.arxiv_1911_06449.polyQInt R` satisfies
`Papers.arxiv_1911_06449.IsLinearQFuncEq` over any semiring `R`. -/
theorem isLinearQFuncEq_polyQInt (R : Type*) [Semiring R] : IsLinearQFuncEq (polyQInt R) :=
  fun m n _ _ ↦ (linAddOp_polyQInt R m n).symm

/-- Complete polynomial solution of the linear two-variable $q$-functional equation over a
commutative semiring `R`: a sequence $f : \mathbb{N} \to R[X]$ satisfies
`Papers.arxiv_1911_06449.IsLinearQFuncEq` if and only if $f_n = [n]_X f_1$ for every integer
$n \ge 1$. -/
theorem isLinearQFuncEq_iff_eq_polyQInt_mul {R : Type*} [CommSemiring R] (f : ℕ → R[X]) :
    IsLinearQFuncEq f ↔ ∀ n : ℕ, 0 < n → f n = polyQInt R n * f 1 := by
  constructor
  · intro hf n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        f (k + 1 + 1) = linAddOp (k + 1) (f (k + 1)) (f 1) :=
          hf (Nat.succ_pos k) Nat.one_pos
        _ = polyQInt R (k + 1) * f 1 + Polynomial.X ^ (k + 1) * f 1 := by
          rw [linAddOp_def, ih (Nat.succ_pos k)]
        _ = polyQInt R (k + 2) * f 1 := by
          rw [← add_mul, ← polyQInt_succ]
  · intro h m n hm hn
    rw [h (m + n) (Nat.add_pos_left hm n), ← linAddOp_polyQInt R m n, linAddOp_def, linAddOp_def,
      add_mul, mul_assoc, ← h m hm, ← h n hn]

/-- Predicate stating that a sequence of polynomials $f : \mathbb{N} \to R[X]$ over a commutative
ring `R` satisfies the first quadratic $q$-functional equation
$f_{m + n} = f_m + f_n + (X - 1) f_m f_n$ for all positive integers $m, n \ge 1$. -/
@[expose] def IsQuadraticQFuncEq₁ {R : Type*} [CommRing R] (f : ℕ → R[X]) : Prop :=
  ∀ ⦃m n : ℕ⦄, 0 < m → 0 < n → f (m + n) = quadAddOp₁ (f m) (f n)

/-- Equivalence unfolding `Papers.arxiv_1911_06449.IsQuadraticQFuncEq₁`. -/
@[simp, grind =] lemma isQuadraticQFuncEq₁_iff {R : Type*} [CommRing R] {f : ℕ → R[X]} :
    IsQuadraticQFuncEq₁ f ↔
      ∀ ⦃m n : ℕ⦄, 0 < m → 0 < n → f (m + n) = quadAddOp₁ (f m) (f n) := Iff.rfl

/-- The universal polynomial $q$-integer sequence `Papers.arxiv_1911_06449.polyQInt R` satisfies
`Papers.arxiv_1911_06449.IsQuadraticQFuncEq₁` over any commutative ring `R`. -/
theorem isQuadraticQFuncEq₁_polyQInt (R : Type*) [CommRing R] :
    IsQuadraticQFuncEq₁ (polyQInt R) :=
  fun m n _ _ ↦ (quadAddOp₁_polyQInt R m n).symm

/-- Denominator-cleared characterization of the first quadratic two-variable $q$-functional equation
over any commutative ring `R`: a sequence $f : \mathbb{N} \to R[X]$ satisfies
`Papers.arxiv_1911_06449.IsQuadraticQFuncEq₁` if and only if
$(1 - X) f_n = 1 - (1 + (X - 1) f_1)^n$ for every integer $n \ge 1$. -/
theorem isQuadraticQFuncEq₁_iff_one_sub_X_mul {R : Type*} [CommRing R] (f : ℕ → R[X]) :
    IsQuadraticQFuncEq₁ f ↔
      ∀ n : ℕ, 0 < n → (1 - Polynomial.X) * f n = 1 - (1 + (Polynomial.X - 1) * f 1) ^ n := by
  constructor
  · intro hf n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    induction k with
    | zero =>
      rw [pow_one]
      ring
    | succ k ih =>
      have hstep := hf (Nat.succ_pos k) Nat.one_pos
      calc
        (1 - Polynomial.X) * f (k + 1 + 1)
          = (1 - Polynomial.X) * quadAddOp₁ (f (k + 1)) (f 1) := by rw [hstep]
        _ = ((1 - Polynomial.X) * f (k + 1)) + (1 - Polynomial.X) * f 1 +
              ((1 - Polynomial.X) * f (k + 1)) * ((Polynomial.X - 1) * f 1) := by
            rw [quadAddOp₁_def]
            ring
        _ = (1 - (1 + (Polynomial.X - 1) * f 1) ^ (k + 1)) + (1 - Polynomial.X) * f 1 +
              (1 - (1 + (Polynomial.X - 1) * f 1) ^ (k + 1)) * ((Polynomial.X - 1) * f 1) := by
            rw [ih (Nat.succ_pos k)]
        _ = 1 - (1 + (Polynomial.X - 1) * f 1) ^ (k + 2) := by
            rw [pow_succ _ (k + 1)]
            ring
  · intro h m n hm hn
    refine (isRegular_one_sub_X R).left ?_
    calc
      (1 - Polynomial.X) * f (m + n)
        = 1 - (1 + (Polynomial.X - 1) * f 1) ^ m * (1 + (Polynomial.X - 1) * f 1) ^ n := by
          rw [h (m + n) (Nat.add_pos_left hm n), pow_add]
      _ = (1 - (1 + (Polynomial.X - 1) * f 1) ^ m) +
            (1 - (1 + (Polynomial.X - 1) * f 1) ^ n) -
            (1 - (1 + (Polynomial.X - 1) * f 1) ^ m) *
              (1 - (1 + (Polynomial.X - 1) * f 1) ^ n) := by
          ring
      _ = ((1 - Polynomial.X) * f m) + ((1 - Polynomial.X) * f n) -
            ((1 - Polynomial.X) * f m) * ((1 - Polynomial.X) * f n) := by
          rw [← h m hm, ← h n hn]
      _ = (1 - Polynomial.X) * quadAddOp₁ (f m) (f n) := by
          rw [quadAddOp₁_def]
          ring

/-- Explicit polynomial solution of the first quadratic two-variable $q$-functional equation over
any commutative ring `R`: a sequence $f : \mathbb{N} \to R[X]$ satisfies
`Papers.arxiv_1911_06449.IsQuadraticQFuncEq₁` if and only if
$f_n = f_1 [n]_{1 + (X - 1) f_1}$ for every integer $n \ge 1$. -/
theorem isQuadraticQFuncEq₁_iff_eq_mul_qInt {R : Type*} [CommRing R] (f : ℕ → R[X]) :
    IsQuadraticQFuncEq₁ f ↔
      ∀ n : ℕ, 0 < n → f n = f 1 * qInt (1 + (Polynomial.X - 1) * f 1) n := by
  rw [isQuadraticQFuncEq₁_iff_one_sub_X_mul]
  refine forall₂_congr fun n _ ↦ ?_
  have hrhs : 1 - (1 + (Polynomial.X - 1) * f 1) ^ n =
      (1 - Polynomial.X) * (f 1 * qInt (1 + (Polynomial.X - 1) * f 1) n) := by
    rw [← one_sub_mul_qInt]
    ring
  rw [hrhs, (isRegular_one_sub_X R).left.eq_iff]

/-- Predicate stating that a sequence of polynomials $f : \mathbb{N} \to R[X]$ over a commutative
ring `R` satisfies the second quadratic $q$-functional equation
$f_{m + n} = X^n f_m + X^m f_n + (1 - X) f_m f_n$ for all positive integers $m, n \ge 1$. -/
@[expose] def IsQuadraticQFuncEq₂ {R : Type*} [CommRing R] (f : ℕ → R[X]) : Prop :=
  ∀ ⦃m n : ℕ⦄, 0 < m → 0 < n → f (m + n) = quadAddOp₂ m n (f m) (f n)

/-- Equivalence unfolding `Papers.arxiv_1911_06449.IsQuadraticQFuncEq₂`. -/
@[simp, grind =] lemma isQuadraticQFuncEq₂_iff {R : Type*} [CommRing R] {f : ℕ → R[X]} :
    IsQuadraticQFuncEq₂ f ↔
      ∀ ⦃m n : ℕ⦄, 0 < m → 0 < n → f (m + n) = quadAddOp₂ m n (f m) (f n) := Iff.rfl

/-- The universal polynomial $q$-integer sequence `Papers.arxiv_1911_06449.polyQInt R` satisfies
`Papers.arxiv_1911_06449.IsQuadraticQFuncEq₂` over any commutative ring `R`. -/
theorem isQuadraticQFuncEq₂_polyQInt (R : Type*) [CommRing R] :
    IsQuadraticQFuncEq₂ (polyQInt R) :=
  fun m n _ _ ↦ (quadAddOp₂_polyQInt R m n).symm

/-- Denominator-cleared characterization of the second quadratic two-variable $q$-functional
equation over any commutative ring `R`: a sequence $f : \mathbb{N} \to R[X]$ satisfies
`Papers.arxiv_1911_06449.IsQuadraticQFuncEq₂` if and only if
$(1 - X) f_n = (X + (1 - X) f_1)^n - X^n$ for every integer $n \ge 1$. -/
theorem isQuadraticQFuncEq₂_iff_one_sub_X_mul {R : Type*} [CommRing R] (f : ℕ → R[X]) :
    IsQuadraticQFuncEq₂ f ↔
      ∀ n : ℕ, 0 < n →
        (1 - Polynomial.X) * f n =
          (Polynomial.X + (1 - Polynomial.X) * f 1) ^ n - Polynomial.X ^ n := by
  constructor
  · intro hf n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    induction k with
    | zero =>
      rw [pow_one, pow_one]
      ring
    | succ k ih =>
      have hstep := hf (Nat.succ_pos k) Nat.one_pos
      calc
        (1 - Polynomial.X) * f (k + 1 + 1)
          = (1 - Polynomial.X) * quadAddOp₂ (k + 1) 1 (f (k + 1)) (f 1) := by rw [hstep]
        _ = Polynomial.X * ((1 - Polynomial.X) * f (k + 1)) +
              Polynomial.X ^ (k + 1) * ((1 - Polynomial.X) * f 1) +
              ((1 - Polynomial.X) * f (k + 1)) * ((1 - Polynomial.X) * f 1) := by
            rw [quadAddOp₂_def, pow_one]
            ring
        _ = Polynomial.X * ((Polynomial.X + (1 - Polynomial.X) * f 1) ^ (k + 1) -
                Polynomial.X ^ (k + 1)) +
              Polynomial.X ^ (k + 1) * ((1 - Polynomial.X) * f 1) +
              ((Polynomial.X + (1 - Polynomial.X) * f 1) ^ (k + 1) -
                Polynomial.X ^ (k + 1)) * ((1 - Polynomial.X) * f 1) := by
            rw [ih (Nat.succ_pos k)]
        _ = (Polynomial.X + (1 - Polynomial.X) * f 1) ^ (k + 2) - Polynomial.X ^ (k + 2) := by
            rw [pow_succ _ (k + 1), pow_succ _ (k + 1)]
            ring
  · intro h m n hm hn
    refine (isRegular_one_sub_X R).left ?_
    calc
      (1 - Polynomial.X) * f (m + n)
        = (Polynomial.X + (1 - Polynomial.X) * f 1) ^ m *
            (Polynomial.X + (1 - Polynomial.X) * f 1) ^ n -
            Polynomial.X ^ m * Polynomial.X ^ n := by
          rw [h (m + n) (Nat.add_pos_left hm n), pow_add, pow_add]
      _ = Polynomial.X ^ n * ((Polynomial.X + (1 - Polynomial.X) * f 1) ^ m - Polynomial.X ^ m) +
            Polynomial.X ^ m * ((Polynomial.X + (1 - Polynomial.X) * f 1) ^ n - Polynomial.X ^ n) +
            ((Polynomial.X + (1 - Polynomial.X) * f 1) ^ m - Polynomial.X ^ m) *
              ((Polynomial.X + (1 - Polynomial.X) * f 1) ^ n - Polynomial.X ^ n) := by
          ring
      _ = Polynomial.X ^ n * ((1 - Polynomial.X) * f m) +
            Polynomial.X ^ m * ((1 - Polynomial.X) * f n) +
            ((1 - Polynomial.X) * f m) * ((1 - Polynomial.X) * f n) := by
          rw [← h m hm, ← h n hn]
      _ = (1 - Polynomial.X) * quadAddOp₂ m n (f m) (f n) := by
          rw [quadAddOp₂_def]
          ring

/-- Explicit polynomial solution of the second quadratic two-variable $q$-functional equation over
any commutative ring `R`: a sequence $f : \mathbb{N} \to R[X]$ satisfies
`Papers.arxiv_1911_06449.IsQuadraticQFuncEq₂` if and only if
$f_n = f_1 \sum_{i = 0}^{n - 1} (X + (1 - X) f_1)^i X^{n - 1 - i}$ for every integer $n \ge 1$
(where the exponent $n - 1 - i$ is exact since $0 \le i < n$). -/
theorem isQuadraticQFuncEq₂_iff_eq_mul_sum {R : Type*} [CommRing R] (f : ℕ → R[X]) :
    IsQuadraticQFuncEq₂ f ↔
      ∀ n : ℕ, 0 < n →
        f n = f 1 * ∑ i ∈ Finset.range n,
          (Polynomial.X + (1 - Polynomial.X) * f 1) ^ i * Polynomial.X ^ (n - 1 - i) := by
  rw [isQuadraticQFuncEq₂_iff_one_sub_X_mul]
  refine forall₂_congr fun n _ ↦ ?_
  have hrhs : (Polynomial.X + (1 - Polynomial.X) * f 1) ^ n - Polynomial.X ^ n =
      (1 - Polynomial.X) * (f 1 * ∑ i ∈ Finset.range n,
        (Polynomial.X + (1 - Polynomial.X) * f 1) ^ i * Polynomial.X ^ (n - 1 - i)) := by
    rw [← sub_mul_sum_range_pow (Polynomial.X + (1 - Polynomial.X) * f 1) Polynomial.X n]
    ring
  rw [hrhs, (isRegular_one_sub_X R).left.eq_iff]

end TwoVariableFunctionalEquations

section ThreeVariableAdditionRules
open scoped Polynomial

/-- The general quadratic addition rule for three $q$-integers parameterized by four sequences of
polynomials $S, T, U, V : \mathbb{N} \to R[X]$ over a commutative semiring `R`:
$\oplus_{S, T, U, V}([m]_X, [n]_X, [k]_X) = S_m [m]_X + T_m [n]_X + U_m [k]_X + V_m [n]_X [k]_X$. -/
@[expose] noncomputable def quadAddRule {R : Type*} [CommSemiring R]
    (S T U V : ℕ → R[X]) (m n k : ℕ) : R[X] :=
  S m * polyQInt R m + T m * polyQInt R n + U m * polyQInt R k +
    V m * polyQInt R n * polyQInt R k

/-- Explicit unfolding of `Papers.arxiv_1911_06449.quadAddRule`. -/
lemma quadAddRule_def {R : Type*} [CommSemiring R] (S T U V : ℕ → R[X]) (m n k : ℕ) :
    quadAddRule S T U V m n k =
      S m * polyQInt R m + T m * polyQInt R n + U m * polyQInt R k +
        V m * polyQInt R n * polyQInt R k := rfl

/-- Evaluating `Papers.arxiv_1911_06449.quadAddRule` at the canonical coefficient sequences
$S_m = 1$, $T_m = X^m$, $U_m = X^m$, and $V_m = X^m (X - 1)$ recovers
`Papers.arxiv_1911_06449.mixedQuadAddOp` on universal polynomial $q$-integers over any commutative
ring `R`. -/
theorem quadAddRule_canonical (R : Type*) [CommRing R] (m n k : ℕ) :
    quadAddRule (fun _ ↦ 1) (fun m ↦ Polynomial.X ^ m) (fun m ↦ Polynomial.X ^ m)
        (fun m ↦ Polynomial.X ^ m * (Polynomial.X - 1)) m n k =
      mixedQuadAddOp m (polyQInt R m) (polyQInt R n) (polyQInt R k) := by
  rw [quadAddRule_def, mixedQuadAddOp_def]
  ring

/-- Predicate stating that four polynomial sequences $S, T, U, V : \mathbb{N} \to R[X]$ over a
commutative semiring `R` define a first-kind quadratic addition rule for three $q$-integers, i.e.,
$\oplus_{S, T, U, V}([m]_X, [n]_X, [k]_X) = [m + n + k]_X$ for all positive integers
$m, n, k \ge 1$. -/
@[expose] def IsFirstKindQuadraticAddRule {R : Type*} [CommSemiring R]
    (S T U V : ℕ → R[X]) : Prop :=
  ∀ ⦃m n k : ℕ⦄, 0 < m → 0 < n → 0 < k →
    quadAddRule S T U V m n k = polyQInt R (m + n + k)

/-- Explicit unfolding of `Papers.arxiv_1911_06449.IsFirstKindQuadraticAddRule`. -/
lemma isFirstKindQuadraticAddRule_def {R : Type*} [CommSemiring R] (S T U V : ℕ → R[X]) :
    IsFirstKindQuadraticAddRule S T U V =
      ∀ ⦃m n k : ℕ⦄, 0 < m → 0 < n → 0 < k →
        quadAddRule S T U V m n k = polyQInt R (m + n + k) := rfl

/-- Equivalence unfolding `Papers.arxiv_1911_06449.IsFirstKindQuadraticAddRule`. -/
@[simp, grind =] lemma isFirstKindQuadraticAddRule_iff {R : Type*} [CommSemiring R]
    {S T U V : ℕ → R[X]} :
    IsFirstKindQuadraticAddRule S T U V ↔
      ∀ ⦃m n k : ℕ⦄, 0 < m → 0 < n → 0 < k →
        quadAddRule S T U V m n k = polyQInt R (m + n + k) := Iff.rfl

/-- The canonical coefficient quadruple $S_m = 1$, $T_m = X^m$, $U_m = X^m$, and
$V_m = X^m (X - 1)$ defines a first-kind quadratic addition rule for three $q$-integers over any
commutative ring `R`. -/
theorem isFirstKindQuadraticAddRule_canonical (R : Type*) [CommRing R] :
    IsFirstKindQuadraticAddRule (R := R) (fun _ ↦ 1) (fun m ↦ Polynomial.X ^ m)
      (fun m ↦ Polynomial.X ^ m) (fun m ↦ Polynomial.X ^ m * (Polynomial.X - 1)) := by
  intro m n k _ _ _
  rw [quadAddRule_canonical, mixedQuadAddOp_polyQInt]

/-- Complete polynomial classification of first-kind quadratic addition rules for three
$q$-integers over a commutative ring `R`: four polynomial sequences $S, T, U, V : \mathbb{N} \to
R[X]$ satisfy `Papers.arxiv_1911_06449.IsFirstKindQuadraticAddRule` if and only if $S_m = 1$,
$T_m = X^m$, $U_m = X^m$, and $V_m = X^m (X - 1)$ for every integer $m \ge 1$. -/
theorem isFirstKindQuadraticAddRule_iff_eq {R : Type*} [CommRing R] (S T U V : ℕ → R[X]) :
    IsFirstKindQuadraticAddRule S T U V ↔
      ∀ m : ℕ, 0 < m →
        S m = 1 ∧ T m = Polynomial.X ^ m ∧ U m = Polynomial.X ^ m ∧
          V m = Polynomial.X ^ m * (Polynomial.X - 1) := by
  constructor
  · intro h m hm
    have h1 : 0 < 1 := Nat.one_pos
    have h2 : 0 < 2 := Nat.succ_pos 1
    have hX : IsRegular (Polynomial.X : R[X]) := (Polynomial.monic_X (R := R)).isRegular
    have hX2 : IsRegular (Polynomial.X ^ 2 : R[X]) :=
      (Polynomial.monic_X_pow (R := R) 2).isRegular
    -- Step 1: Compare (m, 2, 1) and (m, 1, 2) to obtain T m = U m.
    have hTU : T m = U m := by
      have heq21 := h hm h2 h1
      have heq12 := h hm h1 h2
      rw [show m + 2 + 1 = m + 1 + 2 by omega, ← heq12, quadAddRule_def, quadAddRule_def,
        polyQInt_one, polyQInt_two] at heq21
      have hdiff : (T m - U m) * Polynomial.X = 0 * Polynomial.X := by
        calc
          (T m - U m) * Polynomial.X
            = (S m * polyQInt R m + T m * (1 + Polynomial.X) + U m * 1 +
                V m * (1 + Polynomial.X) * 1) -
              (S m * polyQInt R m + T m * 1 + U m * (1 + Polynomial.X) +
                V m * 1 * (1 + Polynomial.X)) := by ring
          _ = 0 * Polynomial.X := by rw [heq21, sub_self, zero_mul]
      exact sub_eq_zero.mp (hX.right hdiff)
    -- Step 2: Subtract (m, 1, 1) from (m, 1, 2) to obtain V m = X ^ (m + 1) - U m.
    have h11 := h hm h1 h1
    have h12 := h hm h1 h2
    have hV_prelim : V m = Polynomial.X ^ (m + 1) - U m := by
      have hdiff : (U m + V m) * Polynomial.X = Polynomial.X ^ (m + 1) * Polynomial.X := by
        calc
          (U m + V m) * Polynomial.X
            = quadAddRule S T U V m 1 2 - quadAddRule S T U V m 1 1 := by
              rw [quadAddRule_def, quadAddRule_def, polyQInt_one, polyQInt_two]
              ring
          _ = polyQInt R (m + 1 + 2) - polyQInt R (m + 1 + 1) := by rw [h12, h11]
          _ = (polyQInt R (m + 2) + Polynomial.X ^ (m + 2)) - polyQInt R (m + 2) := by
              rw [show m + 1 + 2 = (m + 2) + 1 by omega, show m + 1 + 1 = m + 2 by omega,
                polyQInt_succ]
          _ = Polynomial.X ^ (m + 1) * Polynomial.X := by rw [add_sub_cancel_left, pow_succ]
      exact eq_sub_of_add_eq' (hX.right hdiff)
    -- Step 3: Substitute into (m, 1, 1) to express U m and V m in terms of S m.
    have hU_expr : U m = Polynomial.X ^ m + (1 - S m) * polyQInt R m := by
      rw [quadAddRule_def, polyQInt_one, hTU, hV_prelim,
        show m + 1 + 1 = (m + 1) + 1 by omega, polyQInt_succ, polyQInt_succ] at h11
      calc
        U m = (S m * polyQInt R m + U m * 1 + U m * 1 +
                (Polynomial.X ^ (m + 1) - U m) * 1 * 1) -
              S m * polyQInt R m - Polynomial.X ^ (m + 1) := by ring
        _ = (polyQInt R m + Polynomial.X ^ m + Polynomial.X ^ (m + 1)) -
              S m * polyQInt R m - Polynomial.X ^ (m + 1) := by rw [h11]
        _ = Polynomial.X ^ m + (1 - S m) * polyQInt R m := by ring
    have hV_expr : V m = Polynomial.X ^ m * (Polynomial.X - 1) + (S m - 1) * polyQInt R m := by
      rw [hV_prelim, hU_expr, pow_succ]
      ring
    -- Step 4: Evaluate at (m, 2, 2) and cancel monic X ^ 2 and [m]_X to force S m = 1.
    have hS : S m = 1 := by
      have h22 := h hm h2 h2
      rw [← mixedQuadAddOp_polyQInt R m 2 2, quadAddRule_def, mixedQuadAddOp_def, polyQInt_two,
        hTU, hU_expr, hV_expr] at h22
      have hzero : ((S m - 1) * polyQInt R m) * Polynomial.X ^ 2 = 0 * Polynomial.X ^ 2 := by
        calc
          ((S m - 1) * polyQInt R m) * Polynomial.X ^ 2
            = (S m * polyQInt R m +
                (Polynomial.X ^ m + (1 - S m) * polyQInt R m) * (1 + Polynomial.X) +
                (Polynomial.X ^ m + (1 - S m) * polyQInt R m) * (1 + Polynomial.X) +
                (Polynomial.X ^ m * (Polynomial.X - 1) + (S m - 1) * polyQInt R m) *
                  (1 + Polynomial.X) * (1 + Polynomial.X)) -
              (polyQInt R m + Polynomial.X ^ m * (1 + Polynomial.X) +
                Polynomial.X ^ m * (1 + Polynomial.X) +
                Polynomial.X ^ m * (Polynomial.X - 1) * (1 + Polynomial.X) *
                  (1 + Polynomial.X)) := by ring
          _ = 0 * Polynomial.X ^ 2 := by rw [h22, sub_self, zero_mul]
      have hzero' : (S m - 1) * polyQInt R m = 0 * polyQInt R m := by
        simpa using hX2.right hzero
      exact sub_eq_zero.mp ((isRegular_polyQInt R hm).right hzero')
    have hU : U m = Polynomial.X ^ m := by
      rw [hU_expr, hS, sub_self, zero_mul, add_zero]
    have hV : V m = Polynomial.X ^ m * (Polynomial.X - 1) := by
      rw [hV_expr, hS, sub_self, zero_mul, add_zero]
    exact ⟨hS, hTU.trans hU, hU, hV⟩
  · intro h m n k hm hn hk
    obtain ⟨hS, hT, hU, hV⟩ := h m hm
    calc
      quadAddRule S T U V m n k
        = quadAddRule (fun _ ↦ 1) (fun m ↦ Polynomial.X ^ m) (fun m ↦ Polynomial.X ^ m)
            (fun m ↦ Polynomial.X ^ m * (Polynomial.X - 1)) m n k := by
          rw [quadAddRule_def, quadAddRule_def, hS, hT, hU, hV]
      _ = polyQInt R (m + n + k) := isFirstKindQuadraticAddRule_canonical R hm hn hk

/-- Classification of first-kind quadratic addition rules for three $q$-integers with constant
first-component sequence $a : \mathbb{N} \to R$ over a commutative ring `R`: the rule
$\oplus_{\mathcal{A}, T, U, V}$ is of the first kind if and only if $a_m = 1$, $T_m = U_m = X^m$,
and $V_m = X^m (X - 1)$ for every integer $m \ge 1$. -/
theorem isFirstKindQuadraticAddRule_const_iff {R : Type*} [CommRing R] (a : ℕ → R)
    (T U V : ℕ → R[X]) :
    IsFirstKindQuadraticAddRule (fun m ↦ Polynomial.C (a m)) T U V ↔
      ∀ m : ℕ, 0 < m →
        a m = 1 ∧ T m = Polynomial.X ^ m ∧ U m = Polynomial.X ^ m ∧
          V m = Polynomial.X ^ m * (Polynomial.X - 1) := by
  rw [isFirstKindQuadraticAddRule_iff_eq]
  refine forall₂_congr fun m _ ↦ ?_
  rw [← map_one (Polynomial.C : R →+* R[X]), Polynomial.C_inj]

/-- Degree obstruction to first-kind quadratic addition rules for three $q$-integers over a
commutative ring `R`: if $\deg S_m > 2$ in `WithBot ℕ` for some integer $m \ge 1$, then
$(S, T, U, V)$ is not a first-kind quadratic addition rule. -/
theorem not_isFirstKindQuadraticAddRule_of_exists_degree_gt_two {R : Type*} [CommRing R]
    {S T U V : ℕ → R[X]} (hdeg : ∃ m : ℕ, 0 < m ∧ 2 < (S m).degree) :
    ¬ IsFirstKindQuadraticAddRule S T U V := by
  intro h
  obtain ⟨m, hm, hmdeg⟩ := hdeg
  have hS : S m = 1 := ((isFirstKindQuadraticAddRule_iff_eq S T U V).mp h m hm).1
  rw [hS] at hmdeg
  exact absurd (lt_of_lt_of_le hmdeg Polynomial.degree_one_le) (by decide)

/-- Natural-degree obstruction to first-kind quadratic addition rules for three $q$-integers over a
commutative ring `R`: if `(S m).natDegree > 2` for some integer $m \ge 1$, then $(S, T, U, V)$ is
not a first-kind quadratic addition rule. -/
theorem not_isFirstKindQuadraticAddRule_of_exists_natDegree_gt_two {R : Type*} [CommRing R]
    {S T U V : ℕ → R[X]} (hdeg : ∃ m : ℕ, 0 < m ∧ 2 < (S m).natDegree) :
    ¬ IsFirstKindQuadraticAddRule S T U V := by
  obtain ⟨m, hm, hmnat⟩ := hdeg
  refine not_isFirstKindQuadraticAddRule_of_exists_degree_gt_two ⟨m, hm, ?_⟩
  have hne : S m ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hmnat
    omega
  rw [Polynomial.degree_eq_natDegree hne]
  exact_mod_cast hmnat

end ThreeVariableAdditionRules

end Papers.arxiv_1911_06449

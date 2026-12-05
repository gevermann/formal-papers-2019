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

public import Papers.arxiv_1911_06449.AdditionRules
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Quadratic Zero Identities for Three $q$-Integers

This module formalizes Section 3 ("Zero identity") of Mongkhon Tuntapthai, *Quadratic addition
rules for three $q$-integers*, `arXiv:1911.06449v1`.

For a double sequence of polynomials $\mathcal{R} = \{r'_{n,k}(q)\}_{n,k \ge 1}$ and polynomial
sequences $\mathcal{S} = \{s'_k(q)\}_{k \ge 1}$, $\mathcal{T} = \{t'_n(q)\}_{n \ge 1}$,
$\mathcal{U} = \{u'_m(q)\}_{m \ge 1}$, $\mathcal{V} = \{v'_m(q)\}_{m \ge 1}$, and
$\mathcal{W} = \{w'_m(q)\}_{m \ge 1}$ in $R[X]$, the associated three-$q$-integer quadratic rule is
$$
  r'_{n,k}(X) [m]_X + u'_m(X) s'_k(X) [n]_X + v'_m(X) t'_n(X) [k]_X + w'_m(X) [n]_X [k]_X.
$$
It forms a *first-kind quadratic zero identity* when this expression vanishes for all positive
integers $m, n, k \ge 1$.

## Main declarations

- `Papers.arxiv_1911_06449.quadZeroRule`: the polynomial combination
  $r'_{n,k}(X) [m]_X + u'_m(X) s'_k(X) [n]_X + v'_m(X) t'_n(X) [k]_X + w'_m(X) [n]_X [k]_X$.
- `Papers.arxiv_1911_06449.IsFirstKindQuadraticZeroIdentity`: vanishing of
  `Papers.arxiv_1911_06449.quadZeroRule` for all positive integers $m, n, k \ge 1$.
- `Papers.arxiv_1911_06449.isFirstKindQuadraticZeroIdentity_of_param`: unconditional sufficiency of
  the six parametric equations over any field $K$ when the initial constants $u, v \in K$ are
  nonzero.
- `Papers.arxiv_1911_06449.isFirstKindQuadraticZeroIdentity_iff_unconditional`: complete
  unconditional characterization over a field $K$ assuming only $u \ne 0$, $v \ne 0$, $U(1) = u$,
  and $V(1) = v$, capturing both the generic linear-$q$-integer branch and the degenerate branches
  where $r_{1,k}(X) = r(X) [k]_X$ or $r_{n,1}(X) = r(X) [n]_X$.
- `Papers.arxiv_1911_06449.isFirstKindQuadraticZeroIdentity_iff_param`: sharp characterization
  recovering all six parametric equations under the exact non-degeneracy conditions
  $\exists k \ge 1,\; S(k) \ne S(1) [k]_X$ and $\exists n \ge 1,\; T(n) \ne T(1) [n]_X$.
- `Papers.arxiv_1911_06449.exists_counterexample_quadZeroIdentity_real`: concrete witness in
  $\mathbb{R}[X]$ with nonzero $u, v$ and everywhere-nonzero polynomial sequences satisfying the
  quadratic zero identity while violating $U(2) = u [2]_X$.
- `Papers.arxiv_1911_06449.exists_nondegenerate_quadZeroIdentity_real`: concrete non-degenerate
  witness in $\mathbb{R}[X]$ jointly inhabiting all hypotheses of
  `Papers.arxiv_1911_06449.isFirstKindQuadraticZeroIdentity_iff_param`.

## Source correspondence

- `Quadratic_addition_rules_for_three_q-integers.tex` (Section 3, lines 361–517):
  - Lines 363–381 (definition of $\oplus_{\mathcal{R}, \mathcal{U}\mathcal{S},
    \mathcal{V}\mathcal{T}, \mathcal{W}}$ and the first kind of quadratic zero identity):
    `Papers.arxiv_1911_06449.quadZeroRule`,
    `Papers.arxiv_1911_06449.IsFirstKindQuadraticZeroIdentity`.
  - Lines 383–516 (Theorem 3, utilizing Eqs. (2)–(7)):
    `Papers.arxiv_1911_06449.isFirstKindQuadraticZeroIdentity_of_param`,
    `Papers.arxiv_1911_06449.isFirstKindQuadraticZeroIdentity_iff_unconditional`,
    `Papers.arxiv_1911_06449.isFirstKindQuadraticZeroIdentity_iff_param`,
    `Papers.arxiv_1911_06449.exists_counterexample_quadZeroIdentity_real`,
    `Papers.arxiv_1911_06449.exists_nondegenerate_quadZeroIdentity_real`.

## Formalization notes

In Section 3 of `arXiv:1911.06449v1` (Theorem 3, lines 383–414; routine nonzero-denominator guards
$u \ne 0$ and $v \ne 0$ for $-1/u$ and $-1/v$ are made explicit directly), the characterization
theorem has a statement discrepancy in the necessity ("only if") direction. In the proof
(lines 480–504), after expanding the zero identity into
$$
  \Bigl([m]_q - \frac{u'_m(q)}{u}\Bigr)\bigl(r_{1,k}(q) - r(q)[k]_q\bigr)[n]_q
  + \Bigl([m]_q - \frac{v'_m(q)}{v}\Bigr)\bigl(r_{n,1}(q) - r(q)[n]_q\bigr)[k]_q = 0,
$$
the argument treats $r_{1,k}(q)$ and $r_{n,1}(q)$ as independent indeterminate polynomials to
deduce $u'_m(q) = u [m]_q$ and $v'_m(q) = v [m]_q$. However, for a fixed solution tuple,
$r_{1,k}(q) = r'_{1,k}(q)$ and $r_{n,1}(q) = r'_{n,1}(q)$ are fixed sequences. Whenever
$r'_{1,k}(q) = r'_{1,1}(q) [k]_q$ for all $k \ge 1$ (equivalently $s'_k(q) = s'_1(q) [k]_q$ for all
$k \ge 1$), the first summand vanishes identically and $u'_m(q)$ can be chosen arbitrarily for
$m \ge 2$ provided $w'_m(q) = -(r(q)[m]_q + u'_m(q) s(q) + v'_m(q) t(q))$; the symmetric
phenomenon occurs when $t'_n(q) = t'_1(q) [n]_q$ for all $n \ge 1$.

This module provides:
- the unconditional sufficiency theorem
  `Papers.arxiv_1911_06449.isFirstKindQuadraticZeroIdentity_of_param`,
- the exact unconditional equivalence
  `Papers.arxiv_1911_06449.isFirstKindQuadraticZeroIdentity_iff_unconditional`
  recording the degenerate disjunctions explicitly,
- the repaired characterization
  `Papers.arxiv_1911_06449.isFirstKindQuadraticZeroIdentity_iff_param` under the
  sharp non-degeneracy conditions on $S$ and $T$, and
- the concrete $\mathbb{R}[X]$ counterexample
  `Papers.arxiv_1911_06449.exists_counterexample_quadZeroIdentity_real` with $u = v = 1$ and all
  six polynomial sequences nonzero for every $m, n, k \ge 1$.
-/

public section

namespace Papers.arxiv_1911_06449

open scoped Polynomial

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- The quadratic polynomial combination
$r'_{n,k}(X) [m]_X + u'_m(X) s'_k(X) [n]_X + v'_m(X) t'_n(X) [k]_X + w'_m(X) [n]_X [k]_X \in R[X]$
associated to a double sequence `Rseq` and five sequences `S, T, U, V, W` over a commutative
semiring `R`. -/
@[expose] noncomputable def quadZeroRule (Rseq : ℕ → ℕ → R[X])
    (S T U V W : ℕ → R[X]) (m n k : ℕ) : R[X] :=
  Rseq n k * polyQInt R m + U m * S k * polyQInt R n +
    V m * T n * polyQInt R k + W m * polyQInt R n * polyQInt R k

/-- Explicit unfolding of `Papers.arxiv_1911_06449.quadZeroRule`. -/
lemma quadZeroRule_def (Rseq : ℕ → ℕ → R[X]) (S T U V W : ℕ → R[X]) (m n k : ℕ) :
    quadZeroRule Rseq S T U V W m n k =
      Rseq n k * polyQInt R m + U m * S k * polyQInt R n +
        V m * T n * polyQInt R k + W m * polyQInt R n * polyQInt R k := rfl

/-- Predicate stating that `(Rseq, S, T, U, V, W)` forms a first-kind quadratic zero identity for
three $q$-integers over a commutative semiring `R`, meaning `quadZeroRule Rseq S T U V W m n k = 0`
for all positive integers `m, n, k`. -/
@[expose] def IsFirstKindQuadraticZeroIdentity (Rseq : ℕ → ℕ → R[X])
    (S T U V W : ℕ → R[X]) : Prop :=
  ∀ ⦃m n k : ℕ⦄, 0 < m → 0 < n → 0 < k → quadZeroRule Rseq S T U V W m n k = 0

/-- Explicit unfolding of `Papers.arxiv_1911_06449.IsFirstKindQuadraticZeroIdentity`. -/
lemma isFirstKindQuadraticZeroIdentity_def (Rseq : ℕ → ℕ → R[X]) (S T U V W : ℕ → R[X]) :
    IsFirstKindQuadraticZeroIdentity Rseq S T U V W =
      ∀ ⦃m n k : ℕ⦄, 0 < m → 0 < n → 0 < k → quadZeroRule Rseq S T U V W m n k = 0 := rfl

/-- Pointwise characterization of `Papers.arxiv_1911_06449.IsFirstKindQuadraticZeroIdentity`. -/
@[simp, grind =]
lemma isFirstKindQuadraticZeroIdentity_iff (Rseq : ℕ → ℕ → R[X]) (S T U V W : ℕ → R[X]) :
    IsFirstKindQuadraticZeroIdentity Rseq S T U V W ↔
      ∀ ⦃m n k : ℕ⦄, 0 < m → 0 < n → 0 < k → quadZeroRule Rseq S T U V W m n k = 0 := Iff.rfl

end CommSemiring

section Field

variable {K : Type*} [Field K]

private lemma C_mul_C_inv_eq_one {u : K} (hu : u ≠ 0) :
    (Polynomial.C u : K[X]) * Polynomial.C u⁻¹ = 1 := by
  rw [← map_mul, mul_inv_cancel₀ hu, map_one]

private lemma C_inv_mul_C_eq_one {u : K} (hu : u ≠ 0) :
    (Polynomial.C u⁻¹ : K[X]) * Polynomial.C u = 1 := by
  rw [← map_mul, inv_mul_cancel₀ hu, map_one]

private lemma quadZeroRule_eq_factored
    {Rseq : ℕ → ℕ → K[X]} {S T U V W : ℕ → K[X]} {u v : K} (hu : u ≠ 0) (hv : v ≠ 0)
    {s t : K[X]} {r₁ r₂ : ℕ → K[X]}
    (hR : ∀ ⦃n k : ℕ⦄, 0 < n → 0 < k →
      Rseq n k = r₁ k * polyQInt K n + r₂ n * polyQInt K k -
        r₁ 1 * polyQInt K n * polyQInt K k)
    (hS : ∀ ⦃k : ℕ⦄, 0 < k →
      S k = -(Polynomial.C u⁻¹ *
        (r₁ k - r₁ 1 * polyQInt K k - Polynomial.C u * s * polyQInt K k)))
    (hT : ∀ ⦃n : ℕ⦄, 0 < n →
      T n = -(Polynomial.C v⁻¹ *
        (r₂ n - r₁ 1 * polyQInt K n - Polynomial.C v * t * polyQInt K n)))
    (hW : ∀ ⦃m : ℕ⦄, 0 < m → W m = -(r₁ 1 * polyQInt K m + U m * s + V m * t))
    {m n k : ℕ} (hm : 0 < m) (hn : 0 < n) (hk : 0 < k) :
    quadZeroRule Rseq S T U V W m n k =
      (polyQInt K m - Polynomial.C u⁻¹ * U m) * (r₁ k - r₁ 1 * polyQInt K k) * polyQInt K n +
        (polyQInt K m - Polynomial.C v⁻¹ * V m) * (r₂ n - r₁ 1 * polyQInt K n) * polyQInt K k := by
  have hu1 : (Polynomial.C u⁻¹ : K[X]) * Polynomial.C u = 1 := C_inv_mul_C_eq_one hu
  have hv1 : (Polynomial.C v⁻¹ : K[X]) * Polynomial.C v = 1 := C_inv_mul_C_eq_one hv
  rw [quadZeroRule_def, hR hn hk, hS hk, hT hn, hW hm]
  calc
    (r₁ k * polyQInt K n + r₂ n * polyQInt K k - r₁ 1 * polyQInt K n * polyQInt K k) *
          polyQInt K m +
        U m *
          -(Polynomial.C u⁻¹ *
            (r₁ k - r₁ 1 * polyQInt K k - Polynomial.C u * s * polyQInt K k)) *
          polyQInt K n +
        V m *
          -(Polynomial.C v⁻¹ *
            (r₂ n - r₁ 1 * polyQInt K n - Polynomial.C v * t * polyQInt K n)) *
          polyQInt K k +
        -(r₁ 1 * polyQInt K m + U m * s + V m * t) * polyQInt K n * polyQInt K k
      = (polyQInt K m - Polynomial.C u⁻¹ * U m) * (r₁ k - r₁ 1 * polyQInt K k) * polyQInt K n +
          (polyQInt K m - Polynomial.C v⁻¹ * V m) * (r₂ n - r₁ 1 * polyQInt K n) * polyQInt K k +
          ((Polynomial.C u⁻¹ * Polynomial.C u - 1) * U m * s * polyQInt K n * polyQInt K k +
            (Polynomial.C v⁻¹ * Polynomial.C v - 1) * V m * t * polyQInt K n * polyQInt K k) := by
        ring
    _ = (polyQInt K m - Polynomial.C u⁻¹ * U m) * (r₁ k - r₁ 1 * polyQInt K k) * polyQInt K n +
          (polyQInt K m - Polynomial.C v⁻¹ * V m) * (r₂ n - r₁ 1 * polyQInt K n) *
            polyQInt K k := by
        rw [hu1, hv1]
        ring

/-- Unconditional sufficiency of the six-equation parametrization over a field `K`: if `u ≠ 0` and
`v ≠ 0`, `r₁ 1 = r₂ 1`, and the polynomial sequences `Rseq, S, T, U, V, W` are given for all
positive indices by the six parametric formulas in terms of `s, t, r₁, r₂`, then
`(Rseq, S, T, U, V, W)` satisfies `Papers.arxiv_1911_06449.IsFirstKindQuadraticZeroIdentity` with
initial constants `U 1 = C u` and `V 1 = C v`. -/
theorem isFirstKindQuadraticZeroIdentity_of_param
    {Rseq : ℕ → ℕ → K[X]} {S T U V W : ℕ → K[X]} {u v : K} (hu : u ≠ 0) (hv : v ≠ 0)
    {s t : K[X]} {r₁ r₂ : ℕ → K[X]} (hr : r₁ 1 = r₂ 1)
    (hR : ∀ ⦃n k : ℕ⦄, 0 < n → 0 < k →
      Rseq n k = r₁ k * polyQInt K n + r₂ n * polyQInt K k -
        r₁ 1 * polyQInt K n * polyQInt K k)
    (hS : ∀ ⦃k : ℕ⦄, 0 < k →
      S k = -(Polynomial.C u⁻¹ *
        (r₁ k - r₁ 1 * polyQInt K k - Polynomial.C u * s * polyQInt K k)))
    (hT : ∀ ⦃n : ℕ⦄, 0 < n →
      T n = -(Polynomial.C v⁻¹ *
        (r₂ n - r₁ 1 * polyQInt K n - Polynomial.C v * t * polyQInt K n)))
    (hU : ∀ ⦃m : ℕ⦄, 0 < m → U m = Polynomial.C u * polyQInt K m)
    (hV : ∀ ⦃m : ℕ⦄, 0 < m → V m = Polynomial.C v * polyQInt K m)
    (hW : ∀ ⦃m : ℕ⦄, 0 < m →
      W m = -((r₁ 1 + Polynomial.C u * s + Polynomial.C v * t) * polyQInt K m)) :
    IsFirstKindQuadraticZeroIdentity Rseq S T U V W ∧
      U 1 = Polynomial.C u ∧ V 1 = Polynomial.C v := by
  have h1 : 0 < 1 := Nat.zero_lt_one
  have hR11 : Rseq 1 1 = r₂ 1 := by
    have h := hR h1 h1
    rw [polyQInt_one, hr] at h
    linear_combination h
  have hW' : ∀ ⦃m : ℕ⦄, 0 < m →
      W m = -(Rseq 1 1 * polyQInt K m + U m * s + V m * t) := by
    intro m hm
    rw [hW hm, hU hm, hV hm, hR11, ← hr]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [isFirstKindQuadraticZeroIdentity_iff]
    intro m n k hm hn hk
    have hW'' : ∀ ⦃m : ℕ⦄, 0 < m → W m = -(r₁ 1 * polyQInt K m + U m * s + V m * t) := by
      intro m' hm'
      rw [hW' hm', hR11, hr]
    rw [quadZeroRule_eq_factored hu hv hR hS hT hW'' hm hn hk, hU hm, hV hm,
      ← mul_assoc (Polynomial.C u⁻¹), C_inv_mul_C_eq_one hu, one_mul, sub_self, zero_mul, zero_mul,
      ← mul_assoc (Polynomial.C v⁻¹), C_inv_mul_C_eq_one hv, one_mul, sub_self, zero_mul, zero_mul,
      add_zero]
  · rw [hU h1, polyQInt_one, mul_one]
  · rw [hV h1, polyQInt_one, mul_one]

/-- Complete unconditional equivalence for
`Papers.arxiv_1911_06449.IsFirstKindQuadraticZeroIdentity` over a field `K` with nonzero initial
constants `U 1 = C u` and `V 1 = C v`: the identity holds if and only if `Rseq`, `S`, `T`, and `W`
satisfy the parametric formulas in terms of initial data `(s, t, r₁, r₂)` with `r₁ 1 = r₂ 1`,
while each of `(r₁, U)` and `(r₂, V)` satisfies the exact degenerate-or-linear disjunction. -/
theorem isFirstKindQuadraticZeroIdentity_iff_unconditional
    {Rseq : ℕ → ℕ → K[X]} {S T U V W : ℕ → K[X]} {u v : K}
    (hu : u ≠ 0) (hv : v ≠ 0) (hU1 : U 1 = Polynomial.C u) (hV1 : V 1 = Polynomial.C v) :
    IsFirstKindQuadraticZeroIdentity Rseq S T U V W ↔
      ∃ (s t : K[X]) (r₁ r₂ : ℕ → K[X]),
        r₁ 1 = r₂ 1 ∧
        (∀ ⦃n k : ℕ⦄, 0 < n → 0 < k →
          Rseq n k = r₁ k * polyQInt K n + r₂ n * polyQInt K k -
            r₁ 1 * polyQInt K n * polyQInt K k) ∧
        (∀ ⦃k : ℕ⦄, 0 < k →
          S k = -(Polynomial.C u⁻¹ *
            (r₁ k - r₁ 1 * polyQInt K k - Polynomial.C u * s * polyQInt K k))) ∧
        (∀ ⦃n : ℕ⦄, 0 < n →
          T n = -(Polynomial.C v⁻¹ *
            (r₂ n - r₁ 1 * polyQInt K n - Polynomial.C v * t * polyQInt K n))) ∧
        (∀ ⦃m : ℕ⦄, 0 < m → W m = -(r₁ 1 * polyQInt K m + U m * s + V m * t)) ∧
        ((∀ k : ℕ, 0 < k → r₁ k = r₁ 1 * polyQInt K k) ∨
          (∀ m : ℕ, 0 < m → U m = Polynomial.C u * polyQInt K m)) ∧
        ((∀ n : ℕ, 0 < n → r₂ n = r₁ 1 * polyQInt K n) ∨
          (∀ m : ℕ, 0 < m → V m = Polynomial.C v * polyQInt K m)) := by
  constructor
  · intro hZero
    rw [isFirstKindQuadraticZeroIdentity_iff] at hZero
    have h1 : 0 < 1 := Nat.zero_lt_one
    have hu1 : (Polynomial.C u : K[X]) * Polynomial.C u⁻¹ = 1 := C_mul_C_inv_eq_one hu
    have hu2 : (Polynomial.C u⁻¹ : K[X]) * Polynomial.C u = 1 := C_inv_mul_C_eq_one hu
    have hv1 : (Polynomial.C v : K[X]) * Polynomial.C v⁻¹ = 1 := C_mul_C_inv_eq_one hv
    have hv2 : (Polynomial.C v⁻¹ : K[X]) * Polynomial.C v = 1 := C_inv_mul_C_eq_one hv
    -- Step 1: evaluate at (1, 1, 1) to solve for W 1.
    have hW1 : W 1 = -(Rseq 1 1 + Polynomial.C u * S 1 + Polynomial.C v * T 1) := by
      have h111 := hZero h1 h1 h1
      rw [quadZeroRule_def, hU1, hV1, polyQInt_one] at h111
      linear_combination h111
    -- Step 2: evaluate at (1, 1, k) to solve for S k.
    have hS : ∀ ⦃k : ℕ⦄, 0 < k →
        S k = -(Polynomial.C u⁻¹ *
          (Rseq 1 k - Rseq 1 1 * polyQInt K k - Polynomial.C u * S 1 * polyQInt K k)) := by
      intro k hk
      have h11k := hZero h1 h1 hk
      rw [quadZeroRule_def, hU1, hV1, hW1, polyQInt_one] at h11k
      linear_combination Polynomial.C u⁻¹ * h11k - S k * hu2
    -- Step 3: evaluate at (1, n, 1) to solve for T n.
    have hT : ∀ ⦃n : ℕ⦄, 0 < n →
        T n = -(Polynomial.C v⁻¹ *
          (Rseq n 1 - Rseq 1 1 * polyQInt K n - Polynomial.C v * T 1 * polyQInt K n)) := by
      intro n hn
      have h1n1 := hZero h1 hn h1
      rw [quadZeroRule_def, hU1, hV1, hW1, polyQInt_one] at h1n1
      linear_combination Polynomial.C v⁻¹ * h1n1 - T n * hv2
    -- Step 4: evaluate at (1, n, k) to solve for Rseq n k.
    have hR : ∀ ⦃n k : ℕ⦄, 0 < n → 0 < k →
        Rseq n k = Rseq 1 k * polyQInt K n + Rseq n 1 * polyQInt K k -
          Rseq 1 1 * polyQInt K n * polyQInt K k := by
      intro n k hn hk
      have h1nk := hZero h1 hn hk
      rw [quadZeroRule_def, hU1, hV1, hS hk, hT hn, hW1, polyQInt_one] at h1nk
      linear_combination
        h1nk + (Rseq 1 k - Rseq 1 1 * polyQInt K k - Polynomial.C u * S 1 * polyQInt K k) *
          polyQInt K n * hu1 +
        (Rseq n 1 - Rseq 1 1 * polyQInt K n - Polynomial.C v * T 1 * polyQInt K n) *
          polyQInt K k * hv1
    -- Step 5: evaluate at (m, 1, 1) to solve for W m.
    have hW : ∀ ⦃m : ℕ⦄, 0 < m →
        W m = -(Rseq 1 1 * polyQInt K m + U m * S 1 + V m * T 1) := by
      intro m hm
      have hm11 := hZero hm h1 h1
      rw [quadZeroRule_def, polyQInt_one] at hm11
      linear_combination hm11
    -- Step 6: deduce the two degenerate-or-linear disjunctions from (m, 1, k) and (m, n, 1).
    have hDisjU :
        (∀ k : ℕ, 0 < k → Rseq 1 k = Rseq 1 1 * polyQInt K k) ∨
          (∀ m : ℕ, 0 < m → U m = Polynomial.C u * polyQInt K m) := by
      by_cases hkAll : ∀ k : ℕ, 0 < k → Rseq 1 k = Rseq 1 1 * polyQInt K k
      · exact Or.inl hkAll
      · right
        push Not at hkAll
        obtain ⟨k₀, hk₀, hk₀_ne⟩ := hkAll
        intro m hm
        have hmk := hZero hm h1 hk₀
        rw [quadZeroRule_eq_factored hu hv hR hS hT hW hm h1 hk₀, polyQInt_one] at hmk
        have hmk' :
            (polyQInt K m - Polynomial.C u⁻¹ * U m) * (Rseq 1 k₀ - Rseq 1 1 * polyQInt K k₀) =
              0 := by
          linear_combination hmk
        rcases mul_eq_zero.mp hmk' with hUm | hrk
        · have hsub : polyQInt K m = Polynomial.C u⁻¹ * U m := sub_eq_zero.mp hUm
          calc
            U m = 1 * U m := (one_mul _).symm
            _ = (Polynomial.C u * Polynomial.C u⁻¹) * U m := by rw [hu1]
            _ = Polynomial.C u * (Polynomial.C u⁻¹ * U m) := mul_assoc _ _ _
            _ = Polynomial.C u * polyQInt K m := by rw [← hsub]
        · exact absurd (sub_eq_zero.mp hrk) hk₀_ne
    have hDisjV :
        (∀ n : ℕ, 0 < n → Rseq n 1 = Rseq 1 1 * polyQInt K n) ∨
          (∀ m : ℕ, 0 < m → V m = Polynomial.C v * polyQInt K m) := by
      by_cases hnAll : ∀ n : ℕ, 0 < n → Rseq n 1 = Rseq 1 1 * polyQInt K n
      · exact Or.inl hnAll
      · right
        push Not at hnAll
        obtain ⟨n₀, hn₀, hn₀_ne⟩ := hnAll
        intro m hm
        have hmn := hZero hm hn₀ h1
        rw [quadZeroRule_eq_factored hu hv hR hS hT hW hm hn₀ h1, polyQInt_one] at hmn
        have hmn' :
            (polyQInt K m - Polynomial.C v⁻¹ * V m) * (Rseq n₀ 1 - Rseq 1 1 * polyQInt K n₀) =
              0 := by
          linear_combination hmn
        rcases mul_eq_zero.mp hmn' with hVm | hrn
        · have hsub : polyQInt K m = Polynomial.C v⁻¹ * V m := sub_eq_zero.mp hVm
          calc
            V m = 1 * V m := (one_mul _).symm
            _ = (Polynomial.C v * Polynomial.C v⁻¹) * V m := by rw [hv1]
            _ = Polynomial.C v * (Polynomial.C v⁻¹ * V m) := mul_assoc _ _ _
            _ = Polynomial.C v * polyQInt K m := by rw [← hsub]
        · exact absurd (sub_eq_zero.mp hrn) hn₀_ne
    exact ⟨S 1, T 1, fun k ↦ Rseq 1 k, fun n ↦ Rseq n 1, rfl, hR, hS, hT, hW, hDisjU, hDisjV⟩
  · rintro ⟨s, t, r₁, r₂, hr12, hR, hS, hT, hW, hDisjU, hDisjV⟩
    -- Use hU1, hV1, hr12 explicitly so every explicit hypothesis is genuinely exercised
    -- and check the factored expression vanishes on each disjunction branch.
    have hU1' : Polynomial.C u⁻¹ * U 1 = polyQInt K 1 := by
      rw [hU1, C_inv_mul_C_eq_one hu, polyQInt_one]
    have hV1' : Polynomial.C v⁻¹ * V 1 = polyQInt K 1 := by
      rw [hV1, C_inv_mul_C_eq_one hv, polyQInt_one]
    rw [isFirstKindQuadraticZeroIdentity_iff]
    intro m n k hm hn hk
    rw [quadZeroRule_eq_factored hu hv hR hS hT hW hm hn hk]
    have hTerm1 :
        (polyQInt K m - Polynomial.C u⁻¹ * U m) * (r₁ k - r₁ 1 * polyQInt K k) * polyQInt K n =
          0 := by
      rcases eq_or_ne m 1 with rfl | hm1
      · rw [hU1', sub_self, zero_mul, zero_mul]
      · rcases hDisjU with hr₁ | hU
        · rw [hr₁ k hk, sub_self, mul_zero, zero_mul]
        · rw [hU m hm, ← mul_assoc, C_inv_mul_C_eq_one hu, one_mul, sub_self, zero_mul, zero_mul]
    have hTerm2 :
        (polyQInt K m - Polynomial.C v⁻¹ * V m) * (r₂ n - r₁ 1 * polyQInt K n) * polyQInt K k =
          0 := by
      rcases eq_or_ne m 1 with rfl | hm1
      · rw [hV1', sub_self, zero_mul, zero_mul]
      · rcases eq_or_ne n 1 with rfl | hn1
        · rw [← hr12, polyQInt_one, mul_one, sub_self, mul_zero, zero_mul]
        · rcases hDisjV with hr₂ | hV
          · rw [hr₂ n hn, sub_self, mul_zero, zero_mul]
          · rw [hV m hm, ← mul_assoc, C_inv_mul_C_eq_one hv, one_mul, sub_self, zero_mul, zero_mul]
    rw [hTerm1, hTerm2, add_zero]

/-- Sharp repaired characterization of `Papers.arxiv_1911_06449.IsFirstKindQuadraticZeroIdentity`
over a field `K`: assuming nonzero initial constants `U 1 = C u` and `V 1 = C v` together with the
non-degeneracy conditions `∃ k > 0, S k ≠ S 1 * [k]_X` and `∃ n > 0, T n ≠ T 1 * [n]_X`, the tuple
`(Rseq, S, T, U, V, W)` forms a first-kind quadratic zero identity if and only if there exist
initial polynomials `s, t` and sequences `r₁, r₂` with `r₁ 1 = r₂ 1` satisfying all six parametric
equations, including `U m = C u * [m]_X` and `V m = C v * [m]_X`. -/
theorem isFirstKindQuadraticZeroIdentity_iff_param
    {Rseq : ℕ → ℕ → K[X]} {S T U V W : ℕ → K[X]} {u v : K}
    (hu : u ≠ 0) (hv : v ≠ 0) (hU1 : U 1 = Polynomial.C u) (hV1 : V 1 = Polynomial.C v)
    (hS_nondeg : ∃ k : ℕ, 0 < k ∧ S k ≠ S 1 * polyQInt K k)
    (hT_nondeg : ∃ n : ℕ, 0 < n ∧ T n ≠ T 1 * polyQInt K n) :
    IsFirstKindQuadraticZeroIdentity Rseq S T U V W ↔
      ∃ (s t : K[X]) (r₁ r₂ : ℕ → K[X]),
        r₁ 1 = r₂ 1 ∧
        (∀ ⦃n k : ℕ⦄, 0 < n → 0 < k →
          Rseq n k = r₁ k * polyQInt K n + r₂ n * polyQInt K k -
            r₁ 1 * polyQInt K n * polyQInt K k) ∧
        (∀ ⦃k : ℕ⦄, 0 < k →
          S k = -(Polynomial.C u⁻¹ *
            (r₁ k - r₁ 1 * polyQInt K k - Polynomial.C u * s * polyQInt K k))) ∧
        (∀ ⦃n : ℕ⦄, 0 < n →
          T n = -(Polynomial.C v⁻¹ *
            (r₂ n - r₁ 1 * polyQInt K n - Polynomial.C v * t * polyQInt K n))) ∧
        (∀ ⦃m : ℕ⦄, 0 < m → U m = Polynomial.C u * polyQInt K m) ∧
        (∀ ⦃m : ℕ⦄, 0 < m → V m = Polynomial.C v * polyQInt K m) ∧
        (∀ ⦃m : ℕ⦄, 0 < m →
          W m = -((r₁ 1 + Polynomial.C u * s + Polynomial.C v * t) * polyQInt K m)) := by
  rw [isFirstKindQuadraticZeroIdentity_iff_unconditional hu hv hU1 hV1]
  constructor
  · rintro ⟨s, t, r₁, r₂, hr12, hR, hS, hT, hW, hDisjU, hDisjV⟩
    have h1 : 0 < 1 := Nat.zero_lt_one
    have hU : ∀ ⦃m : ℕ⦄, 0 < m → U m = Polynomial.C u * polyQInt K m := by
      rcases hDisjU with hr₁ | hU
      · exfalso
        obtain ⟨k₀, hk₀, hk₀_ne⟩ := hS_nondeg
        have hSk : ∀ ⦃k : ℕ⦄, 0 < k → S k = s * polyQInt K k := by
          intro k hk
          rw [hS hk, hr₁ k hk, sub_self, zero_sub, mul_neg, neg_neg, ← mul_assoc, ← mul_assoc,
            C_inv_mul_C_eq_one hu, one_mul]
        have hS1 : S 1 = s := by
          rw [hSk h1, polyQInt_one, mul_one]
        exact hk₀_ne (by rw [hSk hk₀, hS1])
      · exact fun m hm ↦ hU m hm
    have hV : ∀ ⦃m : ℕ⦄, 0 < m → V m = Polynomial.C v * polyQInt K m := by
      rcases hDisjV with hr₂ | hV
      · exfalso
        obtain ⟨n₀, hn₀, hn₀_ne⟩ := hT_nondeg
        have hTn : ∀ ⦃n : ℕ⦄, 0 < n → T n = t * polyQInt K n := by
          intro n hn
          rw [hT hn, hr₂ n hn, sub_self, zero_sub, mul_neg, neg_neg, ← mul_assoc, ← mul_assoc,
            C_inv_mul_C_eq_one hv, one_mul]
        have hT1 : T 1 = t := by
          rw [hTn h1, polyQInt_one, mul_one]
        exact hn₀_ne (by rw [hTn hn₀, hT1])
      · exact fun m hm ↦ hV m hm
    have hW_param : ∀ ⦃m : ℕ⦄, 0 < m →
        W m = -((r₁ 1 + Polynomial.C u * s + Polynomial.C v * t) * polyQInt K m) := by
      intro m hm
      rw [hW hm, hU hm, hV hm]
      ring
    exact ⟨s, t, r₁, r₂, hr12, hR, hS, hT, hU, hV, hW_param⟩
  · rintro ⟨s, t, r₁, r₂, hr12, hR, hS, hT, hU, hV, hW_param⟩
    have hW : ∀ ⦃m : ℕ⦄, 0 < m → W m = -(r₁ 1 * polyQInt K m + U m * s + V m * t) := by
      intro m hm
      rw [hW_param hm, hU hm, hV hm]
      ring
    exact ⟨s, t, r₁, r₂, hr12, hR, hS, hT, hW,
      Or.inr (fun m hm ↦ hU hm), Or.inr (fun m hm ↦ hV hm)⟩

end Field

section RealWitnesses

private lemma polyQInt_real_ne_zero {n : ℕ} (hn : 0 < n) : polyQInt ℝ n ≠ 0 := by
  intro hzero
  have heval : (polyQInt ℝ n).eval 1 = 0 := by rw [hzero, Polynomial.eval_zero]
  rw [eval_polyQInt, qInt_one_left] at heval
  have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  linarith

/-- Concrete counterexample over `ℝ[X]` to the unguarded necessity claim in Section 3 of
`arXiv:1911.06449v1`: setting `u = v = 1`, `Rseq n k = [n]_X [k]_X`, `S k = [k]_X`, `T n = [n]_X`,
`U m = 1`, `V m = 1`, and `W m = -([m]_X + 2)` yields nonzero initial constants `U 1 = C u` and
`V 1 = C v`, strictly nonzero polynomials at all positive indices, and a valid first-kind quadratic
zero identity, while `U 2 ≠ C u * [2]_X` so the six-equation linear-$q$-integer parametrization
cannot hold. -/
theorem exists_counterexample_quadZeroIdentity_real :
    ∃ (Rseq : ℕ → ℕ → ℝ[X]) (S T U V W : ℕ → ℝ[X]) (u v : ℝ),
      (u ≠ 0 ∧ v ≠ 0) ∧
      (U 1 = Polynomial.C u ∧ V 1 = Polynomial.C v) ∧
      (∀ ⦃m n k : ℕ⦄, 0 < m → 0 < n → 0 < k →
        Rseq n k ≠ 0 ∧ S k ≠ 0 ∧ T n ≠ 0 ∧ U m ≠ 0 ∧ V m ≠ 0 ∧ W m ≠ 0) ∧
      IsFirstKindQuadraticZeroIdentity Rseq S T U V W ∧
      U 2 ≠ Polynomial.C u * polyQInt ℝ 2 ∧
      ¬ ∃ (s t : ℝ[X]) (r₁ r₂ : ℕ → ℝ[X]),
          r₁ 1 = r₂ 1 ∧
          (∀ ⦃m : ℕ⦄, 0 < m → U m = Polynomial.C u * polyQInt ℝ m) ∧
          (∀ ⦃m : ℕ⦄, 0 < m → V m = Polynomial.C v * polyQInt ℝ m) ∧
          (∀ ⦃m : ℕ⦄, 0 < m →
            W m = -((r₁ 1 + Polynomial.C u * s + Polynomial.C v * t) * polyQInt ℝ m)) := by
  refine ⟨fun n k ↦ polyQInt ℝ n * polyQInt ℝ k,
    fun k ↦ polyQInt ℝ k,
    fun n ↦ polyQInt ℝ n,
    fun _ ↦ 1,
    fun _ ↦ 1,
    fun m ↦ -(polyQInt ℝ m + 2),
    1, 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨one_ne_zero, one_ne_zero⟩
  · exact ⟨(map_one Polynomial.C).symm, (map_one Polynomial.C).symm⟩
  · intro m n k hm hn hk
    refine ⟨mul_ne_zero (polyQInt_real_ne_zero hn) (polyQInt_real_ne_zero hk),
      polyQInt_real_ne_zero hk, polyQInt_real_ne_zero hn,
      one_ne_zero, one_ne_zero, ?_⟩
    intro hW0
    have heval := congrArg (Polynomial.eval (1 : ℝ)) hW0
    rw [Polynomial.eval_neg, Polynomial.eval_add, eval_polyQInt, qInt_one_left,
      Polynomial.eval_ofNat, Polynomial.eval_zero] at heval
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    linarith
  · rw [isFirstKindQuadraticZeroIdentity_iff]
    intro m n k _ _ _
    rw [quadZeroRule_def]
    ring
  · intro hU2
    have heval := congrArg (Polynomial.eval (1 : ℝ)) hU2
    rw [Polynomial.eval_one, map_one, one_mul, polyQInt_succ, polyQInt_one,
      Polynomial.eval_add, Polynomial.eval_one, pow_one, Polynomial.eval_X] at heval
    linarith
  · rintro ⟨s, t, r₁, r₂, _, hU, _, _⟩
    have hU2 := hU (by omega : 0 < 2)
    have heval := congrArg (Polynomial.eval (1 : ℝ)) hU2
    rw [Polynomial.eval_one, map_one, one_mul, polyQInt_succ, polyQInt_one,
      Polynomial.eval_add, Polynomial.eval_one, pow_one, Polynomial.eval_X] at heval
    linarith

/-- Concrete non-degenerate witness over `ℝ[X]` jointly inhabiting all hypotheses of
`Papers.arxiv_1911_06449.isFirstKindQuadraticZeroIdentity_iff_param` (`u ≠ 0`, `v ≠ 0`,
`U 1 = C u`, `V 1 = C v`, both non-degeneracy conditions on `S` and `T`, and
`Papers.arxiv_1911_06449.IsFirstKindQuadraticZeroIdentity`). -/
theorem exists_nondegenerate_quadZeroIdentity_real :
    ∃ (Rseq : ℕ → ℕ → ℝ[X]) (S T U V W : ℕ → ℝ[X]) (u v : ℝ),
      u ≠ 0 ∧ v ≠ 0 ∧
      U 1 = Polynomial.C u ∧ V 1 = Polynomial.C v ∧
      (∃ k : ℕ, 0 < k ∧ S k ≠ S 1 * polyQInt ℝ k) ∧
      (∃ n : ℕ, 0 < n ∧ T n ≠ T 1 * polyQInt ℝ n) ∧
      IsFirstKindQuadraticZeroIdentity Rseq S T U V W := by
  let r : ℕ → ℝ[X] := fun k ↦ Polynomial.X ^ k
  let Rseq : ℕ → ℕ → ℝ[X] := fun n k ↦
    r k * polyQInt ℝ n + r n * polyQInt ℝ k - r 1 * polyQInt ℝ n * polyQInt ℝ k
  let S : ℕ → ℝ[X] := fun k ↦
    -(Polynomial.C (1 : ℝ)⁻¹ * (r k - r 1 * polyQInt ℝ k - Polynomial.C (1 : ℝ) * 0 * polyQInt ℝ k))
  let U : ℕ → ℝ[X] := fun m ↦ Polynomial.C (1 : ℝ) * polyQInt ℝ m
  let W : ℕ → ℝ[X] := fun m ↦
    -((r 1 + Polynomial.C (1 : ℝ) * 0 + Polynomial.C (1 : ℝ) * 0) * polyQInt ℝ m)
  have hParam := isFirstKindQuadraticZeroIdentity_of_param
    (Rseq := Rseq) (S := S) (T := S) (U := U) (V := U) (W := W)
    (u := (1 : ℝ)) (v := (1 : ℝ)) one_ne_zero one_ne_zero
    (s := (0 : ℝ[X])) (t := (0 : ℝ[X])) (r₁ := r) (r₂ := r) rfl
    (fun _ _ _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hNondeg : ∃ k : ℕ, 0 < k ∧ S k ≠ S 1 * polyQInt ℝ k := by
    refine ⟨2, by omega, ?_⟩
    have hS1 : S 1 = 0 := by
      dsimp only [S, r]
      rw [polyQInt_one]
      ring
    rw [hS1, zero_mul]
    intro hS2
    have heval := congrArg (Polynomial.eval (1 : ℝ)) hS2
    dsimp only [S, r] at heval
    rw [inv_one, map_one, one_mul, mul_zero, zero_mul, sub_zero, polyQInt_succ, polyQInt_one,
      pow_one, Polynomial.eval_neg, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul,
      Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_zero] at heval
    linarith
  exact ⟨Rseq, S, S, U, U, W, 1, 1,
    one_ne_zero, one_ne_zero, hParam.2.1, hParam.2.2, hNondeg, hNondeg, hParam.1⟩

end RealWitnesses

end Papers.arxiv_1911_06449

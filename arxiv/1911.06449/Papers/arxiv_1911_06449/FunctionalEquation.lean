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

import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Monic

/-!
# Three-Variable Mixed Quadratic $q$-Functional Equation

This module formalizes Section 4 of Mongkhon Tuntapthai, *"Quadratic addition rules for three
$q$-integers"* (`arXiv:1911.06449v1`), which determines the polynomial sequence solutions
$f : \mathbb{N} \to R[X]$ of the three-variable functional equation associated with the first-kind
quadratic addition rule for three $q$-integers:
$$f_{m + n + k}(X) = f_m(X) + X^m f_n(X) + X^m f_k(X) + X^m (X - 1) f_n(X) f_k(X)$$
for all positive integers $m, n, k \ge 1$.

Over any commutative ring $R$, the zero sequence $f_n = 0$ and the universal polynomial $q$-integer
sequence $f_n = [n]_X$ (`Papers.arxiv_1911_06449.polyQInt R n`) always satisfy this functional
equation. Over any integral domain $R$, we formalize both the special-family calculation for
sequences of the form $f_n = h \cdot [n]_X$
(`Papers.arxiv_1911_06449.isMixedQuadraticFuncEq_mul_polyQInt_iff`) and the full unconditional
classification (`Papers.arxiv_1911_06449.isMixedQuadraticFuncEq_iff_eq_zero_or_polyQInt`), which
holds without assuming a priori that $f_n(X) = h(X) [n]_X$: comparing the evaluations at
$(1, 2, 1)$ and $(2, 1, 1)$ yields the polynomial factorization
$$(X + 1 - X (f_2 - X f_1)) (1 + X f_1) = X + 1$$
in $R[X]$, forcing either $(f_1, f_2) = (0, 0)$ or $(f_1, f_2) = (1, 1 + X)$, from which strong
induction determines $f_n$ for all $n \ge 1$.

## Main declarations

- `Papers.arxiv_1911_06449.IsMixedQuadraticFuncEq`,
  `Papers.arxiv_1911_06449.isMixedQuadraticFuncEq_def`,
  `Papers.arxiv_1911_06449.isMixedQuadraticFuncEq_iff`: predicate for polynomial sequences
  satisfying the three-variable mixed quadratic $q$-functional equation, defined via
  `Papers.arxiv_1911_06449.mixedQuadAddOp` alongside its expanded polynomial form.
- `Papers.arxiv_1911_06449.isMixedQuadraticFuncEq_zero`,
  `Papers.arxiv_1911_06449.isMixedQuadraticFuncEq_polyQInt`: the two canonical solutions
  $f_n = 0$ and $f_n = [n]_X$ over any commutative ring `R`.
- `Papers.arxiv_1911_06449.isMixedQuadraticFuncEq_mul_polyQInt_iff`: over an integral domain `R`,
  a scalar-multiple sequence $f_n = h \cdot [n]_X$ satisfies
  `Papers.arxiv_1911_06449.IsMixedQuadraticFuncEq` if and only if $h = 0$ or $h = 1$.
- `Papers.arxiv_1911_06449.isMixedQuadraticFuncEq_iff_eq_zero_or_polyQInt`: unconditional complete
  classification of solutions to `Papers.arxiv_1911_06449.IsMixedQuadraticFuncEq` over an integral
  domain `R`.

## Source correspondence

- `Quadratic_addition_rules_for_three_q-integers.tex`, Section 4 (lines 520–558):
  - Functional equation Eq. (8) and trivial solutions (lines 522–528):
    `Papers.arxiv_1911_06449.IsMixedQuadraticFuncEq`,
    `Papers.arxiv_1911_06449.isMixedQuadraticFuncEq_iff`,
    `Papers.arxiv_1911_06449.isMixedQuadraticFuncEq_zero`,
    `Papers.arxiv_1911_06449.isMixedQuadraticFuncEq_polyQInt`.
  - Theorem 4 — uniqueness of trivial solutions (lines 530–557):
    `Papers.arxiv_1911_06449.isMixedQuadraticFuncEq_iff_eq_zero_or_polyQInt` (unconditional
    classification) and `Papers.arxiv_1911_06449.isMixedQuadraticFuncEq_mul_polyQInt_iff`
    (the $f_n = h \cdot [n]_X$ calculation in lines 535–556).
-/

public section

namespace Papers.arxiv_1911_06449

section PrivateHelpers
open scoped Polynomial

private lemma monic_X_sub_one (R : Type*) [CommRing R] :
    (Polynomial.X - 1 : R[X]).Monic := by
  rw [← map_one (Polynomial.C : R →+* R[X])]
  exact Polynomial.monic_X_sub_C (1 : R)

private lemma polyQInt_two (R : Type*) [Semiring R] :
    polyQInt R 2 = 1 + Polynomial.X := by
  rw [polyQInt_succ, polyQInt_one, pow_one]

private lemma eq_one_of_natDegree_eq_zero_of_coeff_zero {R : Type*} [Semiring R] {p : R[X]}
    (hdeg : p.natDegree = 0) (h0 : p.coeff 0 = 1) : p = 1 := by
  rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, h0, map_one]

end PrivateHelpers

section MixedQuadraticFunctionalEquation
open scoped Polynomial

/-- Predicate stating that a sequence of polynomials $f : \mathbb{N} \to R[X]$ over a commutative
ring `R` satisfies the three-variable mixed quadratic $q$-functional equation
$f_{m + n + k} = \oplus(f_m, f_n, f_k) = f_m + X^m f_n + X^m f_k + X^m (X - 1) f_n f_k$
for all positive integers $m, n, k \ge 1$. -/
@[expose] def IsMixedQuadraticFuncEq {R : Type*} [CommRing R] (f : ℕ → R[X]) : Prop :=
  ∀ ⦃m n k : ℕ⦄, 0 < m → 0 < n → 0 < k →
    f (m + n + k) = mixedQuadAddOp m (f m) (f n) (f k)

/-- Explicit unfolding of `Papers.arxiv_1911_06449.IsMixedQuadraticFuncEq` in terms of
`Papers.arxiv_1911_06449.mixedQuadAddOp`. -/
lemma isMixedQuadraticFuncEq_def {R : Type*} [CommRing R] (f : ℕ → R[X]) :
    IsMixedQuadraticFuncEq f =
      ∀ ⦃m n k : ℕ⦄, 0 < m → 0 < n → 0 < k →
        f (m + n + k) = mixedQuadAddOp m (f m) (f n) (f k) := rfl

/-- Expanded polynomial characterization of `Papers.arxiv_1911_06449.IsMixedQuadraticFuncEq` over
any commutative ring `R`. -/
@[simp, grind =] lemma isMixedQuadraticFuncEq_iff {R : Type*} [CommRing R] {f : ℕ → R[X]} :
    IsMixedQuadraticFuncEq f ↔
      ∀ ⦃m n k : ℕ⦄, 0 < m → 0 < n → 0 < k →
        f (m + n + k) =
          f m + Polynomial.X ^ m * f n + Polynomial.X ^ m * f k +
            Polynomial.X ^ m * (Polynomial.X - 1) * f n * f k := by
  simp only [isMixedQuadraticFuncEq_def, mixedQuadAddOp_def]

/-- The identically zero polynomial sequence $f_n = 0$ satisfies
`Papers.arxiv_1911_06449.IsMixedQuadraticFuncEq` over any commutative ring `R`. -/
theorem isMixedQuadraticFuncEq_zero (R : Type*) [CommRing R] :
    IsMixedQuadraticFuncEq (fun _ : ℕ ↦ (0 : R[X])) := by
  intro m n k _ _ _
  simp [mixedQuadAddOp_def]

/-- The universal polynomial $q$-integer sequence `Papers.arxiv_1911_06449.polyQInt R`
($f_n = [n]_X$) satisfies `Papers.arxiv_1911_06449.IsMixedQuadraticFuncEq` over any commutative
ring `R`. -/
theorem isMixedQuadraticFuncEq_polyQInt (R : Type*) [CommRing R] :
    IsMixedQuadraticFuncEq (polyQInt R) :=
  fun m n k _ _ _ ↦ (mixedQuadAddOp_polyQInt R m n k).symm

private lemma eq_of_isMixedQuadraticFuncEq_of_eq_one_two {R : Type*} [CommRing R]
    {f g : ℕ → R[X]} (hf : IsMixedQuadraticFuncEq f) (hg : IsMixedQuadraticFuncEq g)
    (h1 : f 1 = g 1) (h2 : f 2 = g 2) :
    ∀ n : ℕ, 0 < n → f n = g n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    rcases eq_or_ne n 1 with rfl | hn1
    · exact h1
    rcases eq_or_ne n 2 with rfl | hn2
    · exact h2
    have hm_pos : 0 < n - 2 := by omega
    have hm_lt : n - 2 < n := by omega
    have hm_eq : (n - 2) + 1 + 1 = n := by omega
    calc
      f n = f ((n - 2) + 1 + 1) := by rw [hm_eq]
      _ = mixedQuadAddOp (n - 2) (f (n - 2)) (f 1) (f 1) :=
          hf hm_pos Nat.one_pos Nat.one_pos
      _ = mixedQuadAddOp (n - 2) (g (n - 2)) (g 1) (g 1) := by
          rw [ih (n - 2) hm_lt hm_pos, h1]
      _ = g ((n - 2) + 1 + 1) := (hg hm_pos Nat.one_pos Nat.one_pos).symm
      _ = g n := by rw [hm_eq]

/-- Over an integral domain `R`, a scalar-multiple sequence $f_n = h \cdot [n]_X$ satisfies
`Papers.arxiv_1911_06449.IsMixedQuadraticFuncEq` if and only if $h = 0$ or $h = 1$. -/
theorem isMixedQuadraticFuncEq_mul_polyQInt_iff {R : Type*} [CommRing R] [IsDomain R]
    (h : R[X]) :
    IsMixedQuadraticFuncEq (fun n ↦ h * polyQInt R n) ↔ h = 0 ∨ h = 1 := by
  constructor
  · intro hf
    have h111 := hf Nat.one_pos Nat.one_pos Nat.one_pos
    dsimp only at h111
    rw [← mixedQuadAddOp_polyQInt R 1 1 1, mixedQuadAddOp_def, mixedQuadAddOp_def,
      polyQInt_one, pow_one] at h111
    have hX : IsRegular (Polynomial.X : R[X]) := (Polynomial.monic_X (R := R)).isRegular
    have hX1 : IsRegular (Polynomial.X - 1 : R[X]) := (monic_X_sub_one R).isRegular
    have hprod : Polynomial.X * ((Polynomial.X - 1) * (h * (h - 1))) =
        Polynomial.X * ((Polynomial.X - 1) * 0) := by
      calc
        Polynomial.X * ((Polynomial.X - 1) * (h * (h - 1)))
          = (h * 1 + Polynomial.X * (h * 1) + Polynomial.X * (h * 1) +
              Polynomial.X * (Polynomial.X - 1) * (h * 1) * (h * 1)) -
            h * (1 + Polynomial.X * 1 + Polynomial.X * 1 +
              Polynomial.X * (Polynomial.X - 1) * 1 * 1) := by ring
        _ = Polynomial.X * ((Polynomial.X - 1) * 0) := by rw [← h111, sub_self, mul_zero, mul_zero]
    have hquad : h * (h - 1) = 0 := hX1.left (hX.left hprod)
    exact (mul_eq_zero.mp hquad).imp id sub_eq_zero.mp
  · rintro (rfl | rfl)
    · simpa only [zero_mul] using isMixedQuadraticFuncEq_zero R
    · simpa only [one_mul] using isMixedQuadraticFuncEq_polyQInt R

/-- Complete unconditional classification of polynomial solutions to the three-variable mixed
quadratic $q$-functional equation over an integral domain `R`: a sequence $f : \mathbb{N} \to R[X]$
satisfies `Papers.arxiv_1911_06449.IsMixedQuadraticFuncEq` if and only if either $f_n = 0$ for all
$n \ge 1$ or $f_n = [n]_X$ for all $n \ge 1$. -/
theorem isMixedQuadraticFuncEq_iff_eq_zero_or_polyQInt {R : Type*} [CommRing R] [IsDomain R]
    (f : ℕ → R[X]) :
    IsMixedQuadraticFuncEq f ↔
      (∀ n : ℕ, 0 < n → f n = 0) ∨ (∀ n : ℕ, 0 < n → f n = polyQInt R n) := by
  constructor
  · intro hf
    have h1 : 0 < 1 := Nat.one_pos
    have h2 : 0 < 2 := Nat.succ_pos 1
    have hX : IsRegular (Polynomial.X : R[X]) := (Polynomial.monic_X (R := R)).isRegular
    have hXsub : IsRegular (Polynomial.X - 1 : R[X]) := (monic_X_sub_one R).isRegular
    -- Step 1 & 2: Compare (1, 2, 1) and (2, 1, 1) and cancel monic (X - 1).
    have hrel :
        (f 2 - Polynomial.X * f 1) * (1 + Polynomial.X * f 1) = (Polynomial.X + 1) * f 1 := by
      have h121 := hf h1 h2 h1
      have h211 := hf h2 h1 h1
      have heq : mixedQuadAddOp 1 (f 1) (f 2) (f 1) = mixedQuadAddOp 2 (f 2) (f 1) (f 1) := by
        rw [← h121, ← h211]
      have hdiff :
          (Polynomial.X - 1) *
              ((f 2 - Polynomial.X * f 1) * (1 + Polynomial.X * f 1) -
                (Polynomial.X + 1) * f 1) =
            (Polynomial.X - 1) * 0 := by
        calc
          (Polynomial.X - 1) *
              ((f 2 - Polynomial.X * f 1) * (1 + Polynomial.X * f 1) -
                (Polynomial.X + 1) * f 1)
            = mixedQuadAddOp 1 (f 1) (f 2) (f 1) - mixedQuadAddOp 2 (f 2) (f 1) (f 1) := by
              rw [mixedQuadAddOp_def, mixedQuadAddOp_def]
              ring
          _ = (Polynomial.X - 1) * 0 := by rw [heq, sub_self, mul_zero]
      exact sub_eq_zero.mp (hXsub.left hdiff)
    -- Step 3: Deduce the polynomial factorization A * B = X + 1.
    let A : R[X] := Polynomial.X + 1 - Polynomial.X * (f 2 - Polynomial.X * f 1)
    let B : R[X] := 1 + Polynomial.X * f 1
    have hfac : A * B = Polynomial.X + 1 := by
      calc
        A * B
          = (Polynomial.X + 1) * (1 + Polynomial.X * f 1) -
              Polynomial.X * ((f 2 - Polynomial.X * f 1) * (1 + Polynomial.X * f 1)) := by
            dsimp only [A, B]
            ring
        _ = (Polynomial.X + 1) * (1 + Polynomial.X * f 1) -
              Polynomial.X * ((Polynomial.X + 1) * f 1) := by rw [hrel]
        _ = Polynomial.X + 1 := by ring
    -- Step 4: Analyze natDegree of A * B = X + 1 in the domain R[X].
    have hX1_ne : (Polynomial.X + 1 : R[X]) ≠ 0 := by
      rw [← map_one (Polynomial.C : R →+* R[X])]
      exact Polynomial.X_add_C_ne_zero (1 : R)
    have hX1_deg : (Polynomial.X + 1 : R[X]).natDegree = 1 := by
      rw [← map_one (Polynomial.C : R →+* R[X])]
      exact Polynomial.natDegree_X_add_C (1 : R)
    have hAB_ne : A * B ≠ 0 := by rwa [hfac]
    have hA_ne : A ≠ 0 := left_ne_zero_of_mul hAB_ne
    have hB_ne : B ≠ 0 := right_ne_zero_of_mul hAB_ne
    have hdeg_sum : A.natDegree + B.natDegree = 1 := by
      rw [← Polynomial.natDegree_mul hA_ne hB_ne, hfac, hX1_deg]
    rcases (by omega : B.natDegree = 0 ∨ A.natDegree = 0) with hB0 | hA0
    · -- Case B.natDegree = 0: B = 1, hence f 1 = 0 and f 2 = 0.
      have hB_one : B = 1 :=
        eq_one_of_natDegree_eq_zero_of_coeff_zero hB0 (by simp [B])
      have hf1 : f 1 = 0 := by
        apply hX.left
        calc
          Polynomial.X * f 1 = B - 1 := by dsimp only [B]; ring
          _ = Polynomial.X * 0 := by rw [hB_one, sub_self, mul_zero]
      have hf2 : f 2 = 0 := by
        simpa [hf1] using hrel
      exact Or.inl
        (eq_of_isMixedQuadraticFuncEq_of_eq_one_two hf (isMixedQuadraticFuncEq_zero R) hf1 hf2)
    · -- Case A.natDegree = 0: A = 1, hence f 1 = 1 = [1]_X and f 2 = 1 + X = [2]_X.
      have hA_one : A = 1 :=
        eq_one_of_natDegree_eq_zero_of_coeff_zero hA0 (by simp [A])
      have hB_eq : B = Polynomial.X + 1 := by
        simpa [hA_one] using hfac
      have hf1 : f 1 = 1 := by
        apply hX.left
        calc
          Polynomial.X * f 1 = B - 1 := by dsimp only [B]; ring
          _ = Polynomial.X * 1 := by rw [hB_eq]; ring
      have hf2_sub : f 2 - Polynomial.X * f 1 = 1 := by
        apply hX.left
        calc
          Polynomial.X * (f 2 - Polynomial.X * f 1) = Polynomial.X + 1 - A := by
            dsimp only [A]
            ring
          _ = Polynomial.X * 1 := by rw [hA_one]; ring
      have hf1_q : f 1 = polyQInt R 1 := by rw [hf1, polyQInt_one]
      have hf2_q : f 2 = polyQInt R 2 := by
        rw [polyQInt_two]
        calc
          f 2 = (f 2 - Polynomial.X * f 1) + Polynomial.X * f 1 := by ring
          _ = 1 + Polynomial.X := by rw [hf2_sub, hf1, mul_one]
      exact Or.inr
        (eq_of_isMixedQuadraticFuncEq_of_eq_one_two hf (isMixedQuadraticFuncEq_polyQInt R)
          hf1_q hf2_q)
  · rintro (h0 | hq) m n k hm hn hk
    · rw [h0 (m + n + k) (by omega), h0 m hm, h0 n hn, h0 k hk, mixedQuadAddOp_def]
      ring
    · rw [hq (m + n + k) (by omega), hq m hm, hq n hn, hq k hk, mixedQuadAddOp_polyQInt]

end MixedQuadraticFunctionalEquation

end Papers.arxiv_1911_06449

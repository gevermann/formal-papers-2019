module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingbo Liu, Bruce McOsker, "A new proof of
   Legendre's theorem on the Diophantine equation $ax^2+by^2+cz^2=0$", arXiv:1912.11750 (v5),
   https://arxiv.org/abs/1912.11750. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

import TauCeti.NumberTheory.LegendreSymbol.ZModChar

/-!
# Jacobi Symbol Factorization and Elementary Reciprocity Laws

Formalizes the Jacobi-symbol part of Section 2 (`\label{Sec:Hasse&Jacobi}`) of arXiv:1912.11750v5
on top of Mathlib's `jacobiSym` and `TauCeti`'s Jacobi-symbol helpers:

1. **Prime-factorization formula** (`(2.2)`, `\label{Jacobi}`): for positive odd `n`,
   `jacobiSym a n = ∏ p ∈ n.primeFactors, (a / p) ^ (n.factorization p)`.
2. **Elementary properties (Lemma 2.4, `\label{L4}`, `(4-a)`–`(4-e)`)**: sign/vanishing dichotomy
   `(4-a)`, congruence invariance `(4-b)`, multiplicativity in numerator and denominator `(4-c)`,
   first and second supplementary laws `(4-d)`, and quadratic reciprocity product `(4-e)`.
3. **Quadratic-residue Jacobi evaluation**: if `x ≡ d² (mod n)` and `IsCoprime x n`, then
   `jacobiSym x n = 1`.

## Main declarations

* `Papers.arxiv_1912_11750.jacobiSym_eq_prod_primeFactors`.
* `Papers.arxiv_1912_11750.jacobiSym_eq_one_or_neg_one_of_isCoprime`,
  `Papers.arxiv_1912_11750.jacobiSym_eq_zero_of_not_isCoprime`.
* `Papers.arxiv_1912_11750.jacobiSym_eq_of_modEq`.
* `Papers.arxiv_1912_11750.jacobiSym_mul_left`,
  `Papers.arxiv_1912_11750.jacobiSym_mul_right`.
* `Papers.arxiv_1912_11750.jacobiSym_neg_one_eq`,
  `Papers.arxiv_1912_11750.jacobiSym_two_eq`.
* `Papers.arxiv_1912_11750.jacobiSym_mul_comm_odd`.
* `Papers.arxiv_1912_11750.jacobiSym_eq_one_of_modEq_sq`.

## Source correspondence

* `main.tex` (Section 2, `\label{Sec:Hasse&Jacobi}`):
  * Equation `(2.2)` (`\label{Jacobi}`, lines 233–237): `jacobiSym_eq_prod_primeFactors`.
  * Lemma 2.4 (`\label{L4}`, `(4-a)`, line 246): `jacobiSym_eq_one_or_neg_one_of_isCoprime`,
    `jacobiSym_eq_zero_of_not_isCoprime`.
  * Lemma 2.4 (`\label{L4}`, `(4-b)`, line 248): `jacobiSym_eq_of_modEq`.
  * Lemma 2.4 (`\label{L4}`, `(4-c)`, line 250): `jacobiSym_mul_left`, `jacobiSym_mul_right`.
  * Lemma 2.4 (`\label{L4}`, `(4-d)`, line 252): `jacobiSym_neg_one_eq`, `jacobiSym_two_eq`.
  * Lemma 2.4 (`\label{L4}`, `(4-e)`, line 254): `jacobiSym_mul_comm_odd`.
-/

public section

namespace Papers.arxiv_1912_11750

open scoped NumberTheorySymbols

/-- Prime-factorization product formula for the Jacobi symbol: for every integer `a` and positive
integer `n` (in particular every positive odd `n`),
`J(a | n) = ∏ p ∈ n.primeFactors, (a / p) ^ (n.factorization p)`. -/
theorem jacobiSym_eq_prod_primeFactors (a : ℤ) {n : ℕ} (hn : 0 < n) :
    J(a | n) =
      ∏ p ∈ n.primeFactors,
        if hp : p.Prime then @legendreSym p ⟨hp⟩ a ^ n.factorization p else 1 := by
  classical
  have hn0 : n ≠ 0 := hn.ne'
  have hfac : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
    simpa [Finsupp.prod, Nat.support_factorization] using
      (Nat.prod_factorization_pow_eq_self hn0).symm
  conv_lhs => rw [hfac]
  have hprod : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      J(a | ∏ p ∈ s, p ^ n.factorization p) =
        ∏ p ∈ s, if hp : p.Prime then @legendreSym p ⟨hp⟩ a ^ n.factorization p else 1 := by
    intro s hs
    induction s using Finset.induction with
    | empty => simp
    | @insert p s hp_not_mem ih =>
      have hp : p.Prime := hs p (Finset.mem_insert_self p s)
      have hs' : ∀ q ∈ s, q.Prime := fun q hq ↦ hs q (Finset.mem_insert_of_mem hq)
      have hp_ne : p ^ n.factorization p ≠ 0 := pow_ne_zero _ hp.ne_zero
      have hs_ne : ∏ q ∈ s, q ^ n.factorization q ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun q hq ↦ pow_ne_zero _ (hs' q hq).ne_zero
      rw [Finset.prod_insert hp_not_mem, jacobiSym.mul_right' a hp_ne hs_ne,
        jacobiSym.pow_right, ih hs', Finset.prod_insert hp_not_mem, dite_eq_left hp]
      congr 1
      have : Fact p.Prime := ⟨hp⟩
      rw [← jacobiSym.legendreSym.to_jacobiSym]
  exact hprod n.primeFactors fun p hp ↦ Nat.prime_of_mem_primeFactors hp

/-- For `a : ℤ` and `n : ℕ` with `IsCoprime a n`, `J(a | n) = 1` or `J(a | n) = -1`. -/
theorem jacobiSym_eq_one_or_neg_one_of_isCoprime {a : ℤ} {n : ℕ}
    (ha : IsCoprime a (n : ℤ)) :
    J(a | n) = 1 ∨ J(a | n) = -1 :=
  jacobiSym.eq_one_or_neg_one (Int.isCoprime_iff_gcd_eq_one.mp ha)

/-- For `a : ℤ` and positive `n : ℕ` with `¬ IsCoprime a n`, `J(a | n) = 0`. -/
theorem jacobiSym_eq_zero_of_not_isCoprime {a : ℤ} {n : ℕ} (hn : 0 < n)
    (ha : ¬ IsCoprime a (n : ℤ)) :
    J(a | n) = 0 := by
  have : NeZero n := ⟨hn.ne'⟩
  exact jacobiSym.eq_zero_iff_not_coprime.mpr (mt Int.isCoprime_iff_gcd_eq_one.mpr ha)

/-- If `a ≡ b [ZMOD n]`, then `J(a | n) = J(b | n)`. -/
theorem jacobiSym_eq_of_modEq {a b : ℤ} {n : ℕ} (h : a ≡ b [ZMOD n]) :
    J(a | n) = J(b | n) :=
  jacobiSym.mod_left' h.eq

/-- Multiplicativity in the numerator of the Jacobi symbol for any `a, b : ℤ` and `n : ℕ`. -/
theorem jacobiSym_mul_left (a b : ℤ) (n : ℕ) :
    J(a * b | n) = J(a | n) * J(b | n) :=
  jacobiSym.mul_left a b n

/-- Multiplicativity in the denominator of the Jacobi symbol for positive `m, n : ℕ`. -/
theorem jacobiSym_mul_right (a : ℤ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    J(a | m * n) = J(a | m) * J(a | n) :=
  jacobiSym.mul_right' a hm.ne' hn.ne'

/-- First supplementary law for the Jacobi symbol: `J(-1 | n) = (-1) ^ ((n - 1) / 2)` for positive
odd `n`. -/
theorem jacobiSym_neg_one_eq {n : ℕ} (hn : Odd n) :
    J(-1 | n) = (-1 : ℤ) ^ ((n - 1) / 2) := by
  rw [jacobiSym.at_neg_one hn, ZMod.χ₄_eq_neg_one_pow (Nat.odd_iff.mp hn)]
  obtain ⟨k, rfl⟩ := hn
  simp [show (2 * k + 1) / 2 = k by omega]

/-- Second supplementary law for the Jacobi symbol: `J(2 | n) = (-1) ^ ((n² - 1) / 8)` for
positive odd `n`. -/
theorem jacobiSym_two_eq {n : ℕ} (hn : Odd n) :
    J(2 | n) = (-1 : ℤ) ^ ((n ^ 2 - 1) / 8) := by
  have hodd : Odd (n : ℤ) := by
    obtain ⟨k, hk⟩ := hn
    exact ⟨k, by omega⟩
  have hχ : (ZMod.χ₈ n : ℤ) = (ZMod.χ₈ ((n : ℤ) : ZMod 8) : ℤ) := by simp
  rw [jacobiSym.at_two hn, hχ, ZMod.χ₈_intCast_eq_negOnePow hodd]
  have hle : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n hn.pos
  have hcast : (((n : ℤ) ^ 2 - 1) / 8) = (((n ^ 2 - 1) / 8 : ℕ) : ℤ) := by
    rw [Int.natCast_ediv, Int.natCast_sub hle]
    norm_cast
  rw [hcast, Int.coe_negOnePow_natCast]

/-- Quadratic reciprocity product for positive odd coprime `m, n`:
`J(m | n) * J(n | m) = (-1) ^ (((m - 1) / 2) * ((n - 1) / 2))`. -/
theorem jacobiSym_mul_comm_odd {m n : ℕ} (hm : Odd m) (hn : Odd n) (hcop : Nat.Coprime m n) :
    J(m | n) * J(n | m) = (-1 : ℤ) ^ (((m - 1) / 2) * ((n - 1) / 2)) := by
  rw [jacobiSym.quadratic_reciprocity hm hn, mul_assoc, ← sq,
    jacobiSym.sq_one (by simpa [Int.gcd_natCast_natCast] using hcop.symm), mul_one]
  obtain ⟨k, rfl⟩ := hm
  obtain ⟨l, rfl⟩ := hn
  simp [show (2 * k + 1) / 2 = k by omega, show (2 * l + 1) / 2 = l by omega]

/-- If `x ≡ d² [ZMOD n]` and `IsCoprime x n`, then `J(x | n) = 1`. -/
theorem jacobiSym_eq_one_of_modEq_sq {x d : ℤ} {n : ℕ}
    (hx : IsCoprime x (n : ℤ)) (hmod : x ≡ d ^ 2 [ZMOD n]) :
    J(x | n) = 1 := by
  have hd : IsCoprime d (n : ℤ) := by
    obtain ⟨u, v, huv⟩ := hx
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hmod
    refine ⟨u * d, v - u * k, ?_⟩
    linear_combination huv + u * hk
  rw [jacobiSym_eq_of_modEq hmod, jacobiSym.sq_one' (Int.isCoprime_iff_gcd_eq_one.mp hd)]

end Papers.arxiv_1912_11750

module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sean Bibby, Pieter Vyncke, Joshua Zelinsky, "On the third largest prime divisor of an odd perfect
number", arXiv:1908.09420 (v3), https://arxiv.org/abs/1908.09420. Original paper copyright (c)
2019 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Data.Nat.Fib.Basic
public import Papers.arxiv_1908_09420.Defs

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.ArithmeticFunction.Sigma.Basic

/-!
# Further Results on $\sigma_{a,b}$ Pairs (`arXiv:1908.09420`, Section 5)

Formalization of Section 5 (*Further results on $\sigma_{a,b}$ pairs*) from Sean Bibby,
Pieter Vyncke, and Joshua Zelinsky, *On the third largest prime divisor of an odd perfect number*
(`arXiv:1908.09420v3`, `main.tex`). All results are proved under standard Lean axioms.

## Main declarations

- **$\sigma_{1,1}$ classification**:
  `Papers.arxiv_1908_09420.dvd_add_one_symm_classification`,
  `Papers.arxiv_1908_09420.isSigmaPair_one_one_iff`.
- **$\sigma_{3,3}$ case breakdown (case-4 typo counterexample and repair)**:
  `Papers.arxiv_1908_09420.sigma_three_three_literal_case4_counterexample`,
  `Papers.arxiv_1908_09420.isSigmaPair_three_three_cases`.
- **Sequence $s_n$ and symmetric $x \mid y^2 + 1$, $y \mid x^2 + 1$ classification**:
  `Papers.arxiv_1908_09420.sqAddOneSeq`,
  `Papers.arxiv_1908_09420.sqAddOneSeq_mul_eq`,
  `Papers.arxiv_1908_09420.sqAddOneSeq_succ_succ`,
  `Papers.arxiv_1908_09420.sqAddOneSeq_eq_fib`,
  `Papers.arxiv_1908_09420.dvd_sq_add_one_symm_iff`.
- **Period-6 sequence $u_n$ and $b \mid a^2 + 1$, $a \mid b + 1$ classification**:
  `Papers.arxiv_1908_09420.altPairSeq`,
  `Papers.arxiv_1908_09420.altPairSeq_periodic`,
  `Papers.arxiv_1908_09420.altPairSeq_even_rec`,
  `Papers.arxiv_1908_09420.altPairSeq_odd_rec`,
  `Papers.arxiv_1908_09420.dvd_sq_add_one_and_dvd_add_one_classification`.

## Source correspondence

- `main.tex`, Section 5 (lines 740–810): Lemma 34, Proposition 35, Lemma 36, sequence $s_n$ and
  Lemma 37 (with the Fibonacci identity on line 796), and sequence $u_n$ with Lemma 38
  (lines 798–810).

## Formalization notes

- In Lemma 36 (`main.tex` lines 766–775, Item 4 at line 772), Case 4 prints
  "$p \mid (q^2 + 1)$ and $p \mid (q + 1)$" instead of "$p \mid (q^2 + 1)$ and $q \mid (p + 1)$"
  (cf. line 781). The $\sigma_{3,3}$ pair $(5, 3)$ refutes the literal 4-case disjunction while
  satisfying the repaired Case 4 (`sigma_three_three_literal_case4_counterexample` and
  `isSigmaPair_three_three_cases`). See `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1908_09420

open Finset Nat
open scoped ArithmeticFunction.sigma

section SigmaOneOneAndThreeThree

/-- If $p$ and $q$ are positive integers with $p \mid q + 1$ and $q \mid p + 1$, then
$(p, q) \in \{(1, 1), (1, 2), (2, 1), (2, 3), (3, 2)\}$. -/
theorem dvd_add_one_symm_classification {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hpq : p ∣ q + 1) (hqp : q ∣ p + 1) :
    (p, q) ∈ ({(1, 1), (1, 2), (2, 1), (2, 3), (3, 2)} : Finset (ℕ × ℕ)) := by
  obtain ⟨k, hk⟩ := hqp
  obtain ⟨m, hm⟩ := hpq
  have hk_pos : 1 ≤ k := by
    by_contra! h0; rw [Nat.le_zero.mp (by omega : k ≤ 0), mul_zero] at hk; omega
  have hm_pos : 1 ≤ m := by
    by_contra! h0; rw [Nat.le_zero.mp (by omega : m ≤ 0), mul_zero] at hm; omega
  have hp_le : p ≤ q + 1 := Nat.le_of_dvd (by omega) ⟨m, hm⟩
  have hk_le : k ≤ 3 := by
    by_contra! hgt
    have : 4 * q ≤ k * q := Nat.mul_le_mul_right q hgt
    nlinarith
  interval_cases k
  · have hq_gt : 1 < q := by omega
    have hm_le : m ≤ 3 := by nlinarith
    interval_cases m <;> (simp only [mem_insert, mem_singleton, Prod.mk.injEq]; omega)
  · have hm_le : m ≤ 2 := by nlinarith
    interval_cases m <;> (simp only [mem_insert, mem_singleton, Prod.mk.injEq]; omega)
  · have hm_eq : m = 1 := by nlinarith
    subst hm_eq
    simp only [mem_insert, mem_singleton, Prod.mk.injEq]
    omega

/-- The only $\sigma_{1,1}$ pairs are $(2, 3)$ and $(3, 2)$. -/
theorem isSigmaPair_one_one_iff (p q : ℕ) :
    IsSigmaPair 1 1 p q ↔ (p = 2 ∧ q = 3) ∨ (p = 3 ∧ q = 2) := by
  constructor
  · intro h
    obtain ⟨hp, hq, h1, h2⟩ := (isSigmaPair_iff 1 1 p q).mp h
    rw [pow_one, sigma_one_prime_eq hp] at h1
    rw [pow_one, sigma_one_prime_eq hq] at h2
    have hmem := dvd_add_one_symm_classification hp.pos hq.pos h2 h1
    simp only [mem_insert, mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact absurd hq (by decide)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [isSigmaPair_iff, pow_one, pow_one, sigma_one_prime_eq Nat.prime_two,
        sigma_one_prime_eq Nat.prime_three]
      exact ⟨Nat.prime_two, Nat.prime_three, by decide, by decide⟩
    · rw [isSigmaPair_iff, pow_one, pow_one, sigma_one_prime_eq Nat.prime_three,
        sigma_one_prime_eq Nat.prime_two]
      exact ⟨Nat.prime_three, Nat.prime_two, by decide, by decide⟩

private lemma sigma_one_prime_cube_eq {p : ℕ} (hp : p.Prime) :
    σ 1 (p ^ 3) = (p + 1) * (p ^ 2 + 1) := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, ArithmeticFunction.sigma_prime_pow_succ hp 2,
    sigma_one_prime_sq_eq hp]
  ring

/-- Counterexample refuting the literal printed Case 4 ($p \mid q^2 + 1 \land p \mid q + 1$):
$(5, 3)$ is a $\sigma_{3,3}$ pair that satisfies none of Cases 1–3 nor the literal Case 4,
while satisfying the symmetric Case 4 ($5 \mid 3^2 + 1 \land 3 \mid 5 + 1$). -/
theorem sigma_three_three_literal_case4_counterexample :
    IsSigmaPair 3 3 5 3 ∧
      ¬ IsSigmaPair 1 1 5 3 ∧
      ¬ (5 ∣ 3 ^ 2 + 1 ∧ 3 ∣ 5 ^ 2 + 1) ∧
      ¬ (5 ∣ 3 + 1 ∧ 3 ∣ 5 ^ 2 + 1) ∧
      ¬ (5 ∣ 3 ^ 2 + 1 ∧ 5 ∣ 3 + 1) ∧
      (5 ∣ 3 ^ 2 + 1 ∧ 3 ∣ 5 + 1) := by
  refine ⟨?_, ?_, by decide, by decide, by decide, by decide⟩
  · rw [isSigmaPair_iff, sigma_one_prime_cube_eq Nat.prime_five,
      sigma_one_prime_cube_eq Nat.prime_three]
    exact ⟨Nat.prime_five, Nat.prime_three, by decide, by decide⟩
  · rw [isSigmaPair_one_one_iff]
    decide

/-- Repaired four-case breakdown of $\sigma_{3,3}$ pairs: if $(p, q)$ is a $\sigma_{3,3}$ pair,
then one of the four symmetric divisibility configurations holds. -/
theorem isSigmaPair_three_three_cases {p q : ℕ} (h : IsSigmaPair 3 3 p q) :
    IsSigmaPair 1 1 p q ∨
      (p ∣ q ^ 2 + 1 ∧ q ∣ p ^ 2 + 1) ∨
      (p ∣ q + 1 ∧ q ∣ p ^ 2 + 1) ∨
      (p ∣ q ^ 2 + 1 ∧ q ∣ p + 1) := by
  obtain ⟨hp, hq, hqp_sig, hpq_sig⟩ := (isSigmaPair_iff 3 3 p q).mp h
  have hqp : q ∣ (p + 1) * (p ^ 2 + 1) := by
    simpa [sigma_one_prime_cube_eq hp] using hqp_sig
  have hpq : p ∣ (q + 1) * (q ^ 2 + 1) := by
    simpa [sigma_one_prime_cube_eq hq] using hpq_sig
  rcases hp.dvd_mul.mp hpq with hp1 | hp2 <;> rcases hq.dvd_mul.mp hqp with hq1 | hq2
  · left
    rw [isSigmaPair_iff, pow_one, pow_one, sigma_one_prime_eq hp, sigma_one_prime_eq hq]
    exact ⟨hp, hq, hq1, hp1⟩
  · exact Or.inr (Or.inr (Or.inl ⟨hp1, hq2⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hp2, hq1⟩))
  · exact Or.inr (Or.inl ⟨hp2, hq2⟩)

end SigmaOneOneAndThreeThree

section SqAddOneSequence

/-- The sequence $s_n$ defined by $s_0 = s_1 = 1$ and $s_{n+2} = 3 s_{n+1} - s_n =
(s_{n+1}^2 + 1) / s_n$. -/
def sqAddOneSeq : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n + 2 => 3 * sqAddOneSeq (n + 1) - sqAddOneSeq n

/-- `sqAddOneSeq 0 = 1`. -/
@[simp] theorem sqAddOneSeq_zero : sqAddOneSeq 0 = 1 := by rfl

/-- `sqAddOneSeq 1 = 1`. -/
@[simp] theorem sqAddOneSeq_one : sqAddOneSeq 1 = 1 := by rfl

/-- `sqAddOneSeq 2 = 2`. -/
@[simp] theorem sqAddOneSeq_two : sqAddOneSeq 2 = 2 := by rfl

/-- `sqAddOneSeq 3 = 5`. -/
@[simp] theorem sqAddOneSeq_three : sqAddOneSeq 3 = 5 := by rfl

private lemma sqAddOneSeq_pos_and_le (n : ℕ) :
    0 < sqAddOneSeq n ∧ sqAddOneSeq n ≤ sqAddOneSeq (n + 1) := by
  induction n with
  | zero => decide
  | succ k ih =>
    obtain ⟨hpos, hle⟩ := ih
    have hrec : sqAddOneSeq (k + 2) = 3 * sqAddOneSeq (k + 1) - sqAddOneSeq k := rfl
    rw [show k + 1 + 1 = k + 2 from rfl]
    omega

/-- Every term of `sqAddOneSeq` is strictly positive. -/
theorem sqAddOneSeq_pos (n : ℕ) : 0 < sqAddOneSeq n := (sqAddOneSeq_pos_and_le n).1

/-- Linear recurrence $s_{n+2} + s_n = 3 s_{n+1}$ for all $n$. -/
theorem sqAddOneSeq_linear_rec (n : ℕ) :
    sqAddOneSeq (n + 2) + sqAddOneSeq n = 3 * sqAddOneSeq (n + 1) := by
  have ⟨_, hle⟩ := sqAddOneSeq_pos_and_le n
  have hrec : sqAddOneSeq (n + 2) = 3 * sqAddOneSeq (n + 1) - sqAddOneSeq n := rfl
  omega

/-- Quadratic recurrence identity $s_n s_{n+2} = s_{n+1}^2 + 1$ for all $n$. -/
theorem sqAddOneSeq_mul_eq (n : ℕ) :
    sqAddOneSeq n * sqAddOneSeq (n + 2) = sqAddOneSeq (n + 1) ^ 2 + 1 := by
  induction n with
  | zero => decide
  | succ k ih =>
    have h1 := sqAddOneSeq_linear_rec k
    have h2 := sqAddOneSeq_linear_rec (k + 1)
    nlinarith

/-- Exact division recurrence $s_{n+2} = (s_{n+1}^2 + 1) / s_n$ for all $n$. -/
theorem sqAddOneSeq_succ_succ (n : ℕ) :
    sqAddOneSeq (n + 2) = (sqAddOneSeq (n + 1) ^ 2 + 1) / sqAddOneSeq n := by
  rw [← sqAddOneSeq_mul_eq n, Nat.mul_div_cancel_left _ (sqAddOneSeq_pos n)]

/-- Fibonacci identification: $s_n = F_{2n - 1}$ for all $n \ge 1$. -/
theorem sqAddOneSeq_eq_fib {n : ℕ} (hn : 1 ≤ n) :
    sqAddOneSeq n = Nat.fib (2 * n - 1) := by
  suffices h : ∀ k, 1 ≤ k →
      sqAddOneSeq k = Nat.fib (2 * k - 1) ∧ sqAddOneSeq (k + 1) = Nat.fib (2 * k + 1) from
    (h n hn).1
  intro k hk
  induction k with
  | zero => omega
  | succ j ih =>
    rcases eq_or_ne j 0 with rfl | hj0
    · decide
    · obtain ⟨h1, h2⟩ := ih (by omega)
      refine ⟨h2, ?_⟩
      have hlin := sqAddOneSeq_linear_rec j
      have hfib_step : ∀ m, Nat.fib (m + 4) + Nat.fib m = 3 * Nat.fib (m + 2) := by
        intro m
        have f1 : Nat.fib (m + 2) = Nat.fib m + Nat.fib (m + 1) := Nat.fib_add_two
        have f2 : Nat.fib (m + 3) = Nat.fib (m + 1) + Nat.fib (m + 2) := Nat.fib_add_two
        have f3 : Nat.fib (m + 4) = Nat.fib (m + 2) + Nat.fib (m + 3) := Nat.fib_add_two
        omega
      have hf := hfib_step (2 * j - 1)
      have hm1 : 2 * j - 1 + 2 = 2 * j + 1 := by omega
      have hm2 : 2 * j - 1 + 4 = 2 * (j + 1) + 1 := by omega
      rw [hm1, hm2] at hf
      rw [show j + 1 + 1 = j + 2 from rfl]
      omega

private lemma sqAddOneSeq_dvd_pair (n : ℕ) :
    sqAddOneSeq n ∣ sqAddOneSeq (n + 1) ^ 2 + 1 ∧
      sqAddOneSeq (n + 1) ∣ sqAddOneSeq n ^ 2 + 1 := by
  refine ⟨⟨sqAddOneSeq (n + 2), (sqAddOneSeq_mul_eq n).symm⟩, ?_⟩
  cases n with
  | zero => decide
  | succ k =>
    exact ⟨sqAddOneSeq k, by rw [mul_comm]; exact (sqAddOneSeq_mul_eq k).symm⟩

private lemma eq_one_of_coprime_self' {n : ℕ} (h : n.Coprime n) : n = 1 := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_self] at h
  exact h

private lemma dvd_sq_add_one_symm_aux :
    ∀ s x y : ℕ, x + y ≤ s → 0 < x → 0 < y →
      x ∣ y ^ 2 + 1 → y ∣ x ^ 2 + 1 →
      ∃ n, (x = sqAddOneSeq n ∧ y = sqAddOneSeq (n + 1)) ∨
        (x = sqAddOneSeq (n + 1) ∧ y = sqAddOneSeq n) := by
  intro s
  induction s with
  | zero => intro x y hs hx _ _ _; omega
  | succ s ih =>
    intro x y hxy hx hy hxd hyd
    suffices hle : ∀ a b : ℕ, a + b ≤ s + 1 → 0 < a → a ≤ b →
        a ∣ b ^ 2 + 1 → b ∣ a ^ 2 + 1 →
        ∃ n, a = sqAddOneSeq n ∧ b = sqAddOneSeq (n + 1) by
      rcases le_total x y with hle_xy | hle_yx
      · obtain ⟨n, h1, h2⟩ := hle x y hxy hx hle_xy hxd hyd
        exact ⟨n, Or.inl ⟨h1, h2⟩⟩
      · obtain ⟨n, h1, h2⟩ := hle y x (by omega) hy hle_yx hyd hxd
        exact ⟨n, Or.inr ⟨h2, h1⟩⟩
    intro a b hab ha_pos hab_le had hbd
    have hcop : a.Coprime b := by
      rw [Nat.coprime_iff_gcd_eq_one]
      set d := Nat.gcd a b
      have hda : d ∣ a := Nat.gcd_dvd_left a b
      have hdb : d ∣ b := Nat.gcd_dvd_right a b
      have hd1 : d ∣ a ^ 2 + 1 := hdb.trans hbd
      have hd2 : d ∣ a ^ 2 := dvd_pow hda (by decide)
      exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right hd2).mp hd1)
    rcases eq_or_lt_of_le hab_le with rfl | hlt
    · have ha1 : a = 1 := eq_one_of_coprime_self' hcop
      subst ha1
      exact ⟨0, rfl, rfl⟩
    · set z := (a ^ 2 + 1) / b
      have hzb : z * b = a ^ 2 + 1 := Nat.div_mul_cancel hbd
      have hz_pos : 0 < z := by
        by_contra! hz0; rw [Nat.le_zero.mp hz0, zero_mul] at hzb; omega
      have hza_dvd : z ∣ a ^ 2 + 1 := ⟨b, hzb.symm⟩
      have haz_dvd : a ∣ z ^ 2 + 1 := by
        have hid : b ^ 2 * (z ^ 2 + 1) = a * (a ^ 3 + 2 * a) + (b ^ 2 + 1) := by
          have h1 : (z * b) ^ 2 = (a ^ 2 + 1) ^ 2 := by rw [hzb]
          nlinarith
        have hprod : a ∣ b ^ 2 * (z ^ 2 + 1) := by
          rw [hid]
          exact dvd_add (dvd_mul_right a _) had
        exact (hcop.pow_right 2).dvd_of_dvd_mul_left hprod
      have hz_le_a : z ≤ a := by nlinarith
      rcases eq_or_lt_of_le hz_le_a with hz_eq | hz_lt_a
      · have ha_cop : a.Coprime a := by
          rw [Nat.coprime_iff_gcd_eq_one]
          set d := Nat.gcd a a
          have hda : d ∣ a := Nat.gcd_dvd_left a a
          exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right (dvd_pow hda (by decide))).mp
            (hda.trans (hz_eq ▸ haz_dvd)))
        have ha1 : a = 1 := eq_one_of_coprime_self' ha_cop
        have hb2 : b = 2 := by rw [hz_eq, ha1] at hzb; omega
        exact ⟨1, ha1, hb2⟩
      · have hsum_lt : z + a ≤ s := by omega
        obtain ⟨n, hcase⟩ := ih z a hsum_lt hz_pos ha_pos hza_dvd haz_dvd
        rcases hcase with ⟨hzn, han⟩ | ⟨hzn, han⟩
        · refine ⟨n + 1, han, ?_⟩
          have hmul := sqAddOneSeq_mul_eq n
          rw [← hzn, ← han] at hmul
          have : z * b = z * sqAddOneSeq (n + 2) := by rw [hzb, hmul]
          exact Nat.eq_of_mul_eq_mul_left hz_pos this
        · exfalso
          have hle_s := (sqAddOneSeq_pos_and_le n).2
          omega

/-- Complete classification of positive integer pairs with $x \mid y^2 + 1$ and $y \mid x^2 + 1$:
they are precisely the consecutive pairs (in either order) of the sequence $s_n$. -/
theorem dvd_sq_add_one_symm_iff {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    (x ∣ y ^ 2 + 1 ∧ y ∣ x ^ 2 + 1) ↔
      ∃ n, (x = sqAddOneSeq n ∧ y = sqAddOneSeq (n + 1)) ∨
        (x = sqAddOneSeq (n + 1) ∧ y = sqAddOneSeq n) := by
  constructor
  · rintro ⟨h1, h2⟩
    exact dvd_sq_add_one_symm_aux (x + y) x y le_rfl hx hy h1 h2
  · rintro ⟨n, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact sqAddOneSeq_dvd_pair n
    · exact (sqAddOneSeq_dvd_pair n).symm

end SqAddOneSequence

section AltPairSequence

/-- The period-6 sequence $u_n$ taking values $1, 1, 2, 3, 5, 2, 1, 1, \dots$ and satisfying
$u_{2k+2} = (u_{2k+1}^2 + 1) / u_{2k}$ and $u_{2k+3} = (u_{2k+2} + 1) / u_{2k+1}$. -/
def altPairSeq (n : ℕ) : ℕ :=
  match n % 6 with
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 5
  | _ => 2

/-- `altPairSeq 0 = 1`. -/
@[simp] theorem altPairSeq_zero : altPairSeq 0 = 1 := by rfl

/-- `altPairSeq 1 = 1`. -/
@[simp] theorem altPairSeq_one : altPairSeq 1 = 1 := by rfl

/-- `altPairSeq 2 = 2`. -/
@[simp] theorem altPairSeq_two : altPairSeq 2 = 2 := by rfl

/-- `altPairSeq 3 = 3`. -/
@[simp] theorem altPairSeq_three : altPairSeq 3 = 3 := by rfl

/-- `altPairSeq 4 = 5`. -/
@[simp] theorem altPairSeq_four : altPairSeq 4 = 5 := by rfl

/-- `altPairSeq 5 = 2`. -/
@[simp] theorem altPairSeq_five : altPairSeq 5 = 2 := by rfl

/-- `altPairSeq` is periodic with period $6$. -/
theorem altPairSeq_periodic (n : ℕ) : altPairSeq (n + 6) = altPairSeq n := by
  simp [altPairSeq]

/-- Even-step recurrence $u_{2k+2} = (u_{2k+1}^2 + 1) / u_{2k}$. -/
theorem altPairSeq_even_rec (k : ℕ) :
    altPairSeq (2 * k + 2) = (altPairSeq (2 * k + 1) ^ 2 + 1) / altPairSeq (2 * k) := by
  have hk : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hk with h | h | h
  · have h0 : (2 * k) % 6 = 0 := by omega
    have h1 : (2 * k + 1) % 6 = 1 := by omega
    have h2 : (2 * k + 2) % 6 = 2 := by omega
    simp [altPairSeq, h0, h1, h2]
  · have h0 : (2 * k) % 6 = 2 := by omega
    have h1 : (2 * k + 1) % 6 = 3 := by omega
    have h2 : (2 * k + 2) % 6 = 4 := by omega
    simp [altPairSeq, h0, h1, h2]
  · have h0 : (2 * k) % 6 = 4 := by omega
    have h1 : (2 * k + 1) % 6 = 5 := by omega
    have h2 : (2 * k + 2) % 6 = 0 := by omega
    simp [altPairSeq, h0, h1, h2]

/-- Odd-step recurrence $u_{2k+3} = (u_{2k+2} + 1) / u_{2k+1}$. -/
theorem altPairSeq_odd_rec (k : ℕ) :
    altPairSeq (2 * k + 3) = (altPairSeq (2 * k + 2) + 1) / altPairSeq (2 * k + 1) := by
  have hk : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hk with h | h | h
  · have h1 : (2 * k + 1) % 6 = 1 := by omega
    have h2 : (2 * k + 2) % 6 = 2 := by omega
    have h3 : (2 * k + 3) % 6 = 3 := by omega
    simp [altPairSeq, h1, h2, h3]
  · have h1 : (2 * k + 1) % 6 = 3 := by omega
    have h2 : (2 * k + 2) % 6 = 4 := by omega
    have h3 : (2 * k + 3) % 6 = 5 := by omega
    simp [altPairSeq, h1, h2, h3]
  · have h1 : (2 * k + 1) % 6 = 5 := by omega
    have h2 : (2 * k + 2) % 6 = 0 := by omega
    have h3 : (2 * k + 3) % 6 = 1 := by omega
    simp [altPairSeq, h1, h2, h3]

/-- Complete classification of positive integer pairs $(a, b)$ satisfying $b \mid a^2 + 1$ and
$a \mid b + 1$: they are precisely the six pairs
$(1, 1), (1, 2), (2, 1), (2, 5), (3, 2), (3, 5)$, each arising as a consecutive pair of $u_n$. -/
theorem dvd_sq_add_one_and_dvd_add_one_classification {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hb_dvd : b ∣ a ^ 2 + 1) (ha_dvd : a ∣ b + 1) :
    (a, b) ∈ ({(1, 1), (1, 2), (2, 1), (2, 5), (3, 2), (3, 5)} : Finset (ℕ × ℕ)) ∧
      ∃ n, (a = altPairSeq n ∧ b = altPairSeq (n + 1)) ∨
        (a = altPairSeq (n + 1) ∧ b = altPairSeq n) := by
  have hmem : (a, b) ∈ ({(1, 1), (1, 2), (2, 1), (2, 5), (3, 2), (3, 5)} : Finset (ℕ × ℕ)) := by
    have hcop : a.Coprime b := by
      rw [Nat.coprime_iff_gcd_eq_one]
      set d := Nat.gcd a b
      exact Nat.eq_one_of_dvd_one
        ((Nat.dvd_add_right (Nat.gcd_dvd_right a b)).mp ((Nat.gcd_dvd_left a b).trans ha_dvd))
    have ha_sum : a ∣ a ^ 2 + b + 1 := by
      rw [add_assoc]
      exact dvd_add (dvd_pow_self a (by decide)) ha_dvd
    have hb_sum : b ∣ a ^ 2 + b + 1 := by
      have : a ^ 2 + b + 1 = (a ^ 2 + 1) + b := by ring
      rw [this]
      exact dvd_add hb_dvd dvd_rfl
    have hab_dvd : a * b ∣ a ^ 2 + b + 1 := hcop.mul_dvd_of_dvd_of_dvd ha_sum hb_sum
    obtain ⟨k, hk⟩ := hab_dvd
    have hk_pos : 1 ≤ k := by
      by_contra! h0; rw [Nat.le_zero.mp (by omega : k ≤ 0), mul_zero] at hk; omega
    have hk_le : k ≤ 3 := by
      by_contra! hgt
      have hdisc : (2 * (a : ℤ) - (k : ℤ) * (b : ℤ)) ^ 2 =
          ((k : ℤ) * (b : ℤ)) ^ 2 - 4 * ((b : ℤ) + 1) := by
        have hk_z : (a : ℤ) ^ 2 + (b : ℤ) + 1 = (a : ℤ) * (b : ℤ) * (k : ℤ) := by exact_mod_cast hk
        nlinarith
      have hd_abs : |2 * (a : ℤ) - (k : ℤ) * (b : ℤ)| ≤ (k : ℤ) * (b : ℤ) - 1 := by
        have hsq_lt : (2 * (a : ℤ) - (k : ℤ) * (b : ℤ)) ^ 2 < ((k : ℤ) * (b : ℤ)) ^ 2 := by
          linarith
        have hlt_abs : |2 * (a : ℤ) - (k : ℤ) * (b : ℤ)| < (k : ℤ) * (b : ℤ) := by
          have := sq_lt_sq.mp hsq_lt
          rw [abs_of_pos (by positivity : (0 : ℤ) < (k : ℤ) * (b : ℤ))] at this
          exact this
        omega
      have hsq_le : (2 * (a : ℤ) - (k : ℤ) * (b : ℤ)) ^ 2 ≤ ((k : ℤ) * (b : ℤ) - 1) ^ 2 := by
        have h0 : (0 : ℤ) ≤ |2 * (a : ℤ) - (k : ℤ) * (b : ℤ)| := abs_nonneg _
        have h1 : |2 * (a : ℤ) - (k : ℤ) * (b : ℤ)| ^ 2 ≤ ((k : ℤ) * (b : ℤ) - 1) ^ 2 :=
          pow_le_pow_left₀ h0 hd_abs 2
        simpa [sq_abs] using h1
      have hb1 : b = 1 := by
        have hkb_z : 2 * (k : ℤ) * (b : ℤ) ≤ 4 * (b : ℤ) + 5 := by nlinarith
        have h4_z : (4 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hgt
        have hb_z : (1 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb
        nlinarith
      subst hb1
      have ha2 : a ∣ 2 := by
        have : a * k = a ^ 2 + 2 := by linarith
        exact (Nat.dvd_add_right (dvd_pow_self a (by decide))).mp ⟨k, this.symm⟩
      have ha_le : a ≤ 2 := Nat.le_of_dvd (by decide) ha2
      interval_cases a <;> omega
    interval_cases k
    · have ha2 : 2 ≤ a := by
        by_contra! h1; have : a = 1 := by omega
        subst this; omega
      have hmul : (a - 1) * b = a ^ 2 + 1 := by
        zify [show 1 ≤ a by omega] at hk ⊢; linarith
      have hdvd2 : a - 1 ∣ 2 := by
        apply Int.natCast_dvd_natCast.mp
        have hmul_z : ((a - 1 : ℕ) : ℤ) * (b : ℤ) = (a : ℤ) ^ 2 + 1 := by exact_mod_cast hmul
        refine ⟨(b : ℤ) - (a : ℤ) - 1, ?_⟩
        rw [Nat.cast_sub (by omega : 1 ≤ a)] at hmul_z ⊢
        push_cast at hmul_z ⊢
        nlinarith
      have ha_le : a ≤ 3 := by have := Nat.le_of_dvd (by decide) hdvd2; omega
      interval_cases a
      · simp at hmul; simp [hmul]
      · have hb5 : b = 5 := by omega
        simp [hb5]
    · have hmul : (2 * a - 1) * b = a ^ 2 + 1 := by
        zify [show 1 ≤ 2 * a by omega] at hk ⊢; linarith
      have hdvd5 : 2 * a - 1 ∣ 5 := by
        apply Int.natCast_dvd_natCast.mp
        have hmul_z : ((2 * a - 1 : ℕ) : ℤ) * (b : ℤ) = (a : ℤ) ^ 2 + 1 := by exact_mod_cast hmul
        refine ⟨4 * (b : ℤ) - (2 * (a : ℤ) + 1), ?_⟩
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * a)] at hmul_z ⊢
        push_cast at hmul_z ⊢
        nlinarith
      have ha_le : a ≤ 3 := by have := Nat.le_of_dvd (by decide) hdvd5; omega
      interval_cases a
      · simp at hmul; simp [hmul]
      · omega
      · have hb2 : b = 2 := by omega
        simp [hb2]
    · have hmul : (3 * a - 1) * b = a ^ 2 + 1 := by
        zify [show 1 ≤ 3 * a by omega] at hk ⊢; linarith
      have hdvd10 : 3 * a - 1 ∣ 10 := by
        apply Int.natCast_dvd_natCast.mp
        have hmul_z : ((3 * a - 1 : ℕ) : ℤ) * (b : ℤ) = (a : ℤ) ^ 2 + 1 := by exact_mod_cast hmul
        refine ⟨9 * (b : ℤ) - (3 * (a : ℤ) + 1), ?_⟩
        rw [Nat.cast_sub (by omega : 1 ≤ 3 * a)] at hmul_z ⊢
        push_cast at hmul_z ⊢
        nlinarith
      have ha_le : a ≤ 3 := by have := Nat.le_of_dvd (by decide) hdvd10; omega
      interval_cases a
      · have hb1 : b = 1 := by omega
        simp [hb1]
      · have hb1 : b = 1 := by omega
        simp [hb1]
      · omega
  refine ⟨hmem, ?_⟩
  simp only [mem_insert, mem_singleton, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨0, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨1, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨5, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨4, Or.inr ⟨rfl, rfl⟩⟩
  · exact ⟨2, Or.inr ⟨rfl, rfl⟩⟩
  · exact ⟨3, Or.inl ⟨rfl, rfl⟩⟩

end AltPairSequence

end Papers.arxiv_1908_09420

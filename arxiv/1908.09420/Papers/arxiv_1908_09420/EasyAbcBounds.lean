module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sean Bibby, Pieter Vyncke, Joshua Zelinsky, "On the third largest prime divisor of an odd perfect
number", arXiv:1908.09420 (v3), https://arxiv.org/abs/1908.09420. Original paper copyright (c)
2019 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1908_09420.Defs

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.ArithmeticFunction.Sigma.Basic

/-!
# Preliminary $abc$ Bounds and Structural Exact-Divisor Helpers (`arXiv:1908.09420`)

Formalizes the first half of Section 2 (*Bounding $abc$*) of Sean Bibby, Pieter Vyncke, and
Joshua Zelinsky, *On the third largest prime divisor of an odd perfect number*
(`arXiv:1908.09420v3`, `main.tex`, lines 246–330 and 411–415), together with shared exact-divisor
and $m$-type helpers imported by `Papers/arxiv_1908_09420/AbcBounds.lean`.

The proofs rely on standard Lean axioms together with the allowlisted Nielsen prime-factor bound
`Nat.nielsenOddPerfectPrimeFactorBound` (via `Nat.ten_le_card_primeFactors_of_odd_perfect`,
which supplies $\omega(N) \ge 4$).

## Main declarations

- `Papers.arxiv_1908_09420.abc_le_easy_bound_of_cube_sq_mul_le`
- `Papers.arxiv_1908_09420.abc_lt_easy_bound`
- `Papers.arxiv_1908_09420.abc_lt_of_fourth_pow_dvd`
- `Papers.arxiv_1908_09420.abc_lt_sqrt_of_sq_dvd_all`
- `Papers.arxiv_1908_09420.abc_lt_sqrt_of_one_sq_sq`

## Source correspondence

- `main.tex`, Section 2:
  - Lemma 13 (lines 269–275): `abc_le_easy_bound_of_cube_sq_mul_le`.
  - Theorem 12 (lines 250–251, 279–289): `abc_lt_easy_bound`.
  - Proposition 15 (lines 313–323): `abc_lt_of_fourth_pow_dvd`.
  - Proposition 16 (lines 325–330): `abc_lt_sqrt_of_sq_dvd_all`.
  - Proposition 18 (lines 411–415): `abc_lt_sqrt_of_one_sq_sq`.
-/

public section

namespace Papers.arxiv_1908_09420

open Finset Nat TauCeti.Nat
open scoped ArithmeticFunction.sigma TauCeti.ExactDivisor

section SharedHelpers

/-- For an odd perfect number $n$, the third largest prime factor $a$ satisfies $3 < a$. -/
theorem three_lt_thirdGreatestPrimeFactor_of_odd_perfect {n : ℕ} (hp : n.Perfect)
    (ho : Odd n) : 3 < thirdGreatestPrimeFactor n := by
  have h10 := ten_le_card_primeFactors_of_odd_perfect ho hp
  have hn2 := hp.primitiveNonDeficient.two_le
  have hmin_mem : n.minFac ∈ n.primeFactors :=
    mem_primeFactors.mpr ⟨minFac_prime (by omega), minFac_dvd n, hp.2.ne'⟩
  have hmin3 : 3 ≤ n.minFac := (odd_and_three_le_of_odd_of_mem_primeFactors ho hmin_mem).2
  have hlt : n.minFac < thirdGreatestPrimeFactor n := by
    rw [← nthGreatestPrimeFactor_card_sub_one (by omega), ← nthGreatestPrimeFactor_two (by omega)]
    exact nthGreatestPrimeFactor_strictAnti (by omega) (by omega)
  omega

/-- For an odd perfect number $n$, the second largest prime factor $b$ satisfies $5 \le b$. -/
theorem five_le_secondGreatestPrimeFactor_of_odd_perfect {n : ℕ} (hp : n.Perfect)
    (ho : Odd n) : 5 ≤ n.secondGreatestPrimeFactor := by
  have h3 := three_lt_thirdGreatestPrimeFactor_of_odd_perfect hp ho
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hab, _, _, _, _⟩ := top_three_primes_of_odd_perfect hp ho
  omega

private lemma primeFactors_subset_three_lt_n {n ea eb ec : ℕ} (hp : n.Perfect) (ho : Odd n)
    (hea : 1 ≤ ea) (heb : 1 ≤ eb) (hec : 1 ≤ ec)
    (hdvd : thirdGreatestPrimeFactor n ^ ea * n.secondGreatestPrimeFactor ^ eb *
      n.greatestPrimeFactor ^ ec ∣ n) :
    thirdGreatestPrimeFactor n ^ ea * n.secondGreatestPrimeFactor ^ eb *
      n.greatestPrimeFactor ^ ec < n := by
  set a := thirdGreatestPrimeFactor n
  set b := n.secondGreatestPrimeFactor
  set c := n.greatestPrimeFactor
  obtain ⟨_, _, _, ha, hb, hc, _, _, _, _, _, _, _, _, _⟩ := top_three_primes_of_odd_perfect hp ho
  have h10 := ten_le_card_primeFactors_of_odd_perfect ho hp
  refine lt_of_le_of_ne (Nat.le_of_dvd hp.2 hdvd) fun heq ↦ ?_
  have hpf : (a ^ ea * b ^ eb * c ^ ec).primeFactors = {a, b, c} := by
    rw [primeFactors_mul (mul_ne_zero (pow_ne_zero _ ha.ne_zero) (pow_ne_zero _ hb.ne_zero))
        (pow_ne_zero _ hc.ne_zero),
      primeFactors_mul (pow_ne_zero _ ha.ne_zero) (pow_ne_zero _ hb.ne_zero),
      primeFactors_prime_pow (by omega) ha, primeFactors_prime_pow (by omega) hb,
      primeFactors_prime_pow (by omega) hc]
    ext x; simp only [mem_union, mem_singleton, mem_insert]; tauto
  have hcard : n.primeFactors.card ≤ 3 := by
    rw [← heq, hpf]
    exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))
  omega

/-- Product of exact prime-power divisors for the three largest prime factors of $n$ is an exact
divisor of $n$. -/
theorem isExactDivisor_three_top_primes {n ea eb ec : ℕ} (hp : n.Perfect) (ho : Odd n)
    (hea : IsExactDivisor (thirdGreatestPrimeFactor n ^ ea) n)
    (heb : IsExactDivisor (n.secondGreatestPrimeFactor ^ eb) n)
    (hec : IsExactDivisor (n.greatestPrimeFactor ^ ec) n) :
    IsExactDivisor (thirdGreatestPrimeFactor n ^ ea * n.secondGreatestPrimeFactor ^ eb *
      n.greatestPrimeFactor ^ ec) n := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hcop_ab, hcop_ac, hcop_bc⟩ :=
    top_three_primes_of_odd_perfect hp ho
  have hcop1 : (thirdGreatestPrimeFactor n ^ ea).Coprime (n.secondGreatestPrimeFactor ^ eb) :=
    hcop_ab.pow ea eb
  have hcop2 : (thirdGreatestPrimeFactor n ^ ea * n.secondGreatestPrimeFactor ^ eb).Coprime
      (n.greatestPrimeFactor ^ ec) :=
    Nat.coprime_mul_iff_left.mpr ⟨hcop_ac.pow ea ec, hcop_bc.pow eb ec⟩
  exact (hea.mul heb hcop1).mul hec hcop2

private lemma top_three_prime_pow_dvd {n ea eb ec : ℕ} (hp : n.Perfect) (ho : Odd n)
    (ha_dvd : thirdGreatestPrimeFactor n ^ ea ∣ n)
    (hb_dvd : n.secondGreatestPrimeFactor ^ eb ∣ n)
    (hc_dvd : n.greatestPrimeFactor ^ ec ∣ n) :
    thirdGreatestPrimeFactor n ^ ea * n.secondGreatestPrimeFactor ^ eb *
      n.greatestPrimeFactor ^ ec ∣ n := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hcop_ab, hcop_ac, hcop_bc⟩ :=
    top_three_primes_of_odd_perfect hp ho
  have h1 := (hcop_ab.pow ea eb).mul_dvd_of_dvd_of_dvd ha_dvd hb_dvd
  have hcop2 : (thirdGreatestPrimeFactor n ^ ea * n.secondGreatestPrimeFactor ^ eb).Coprime
      (n.greatestPrimeFactor ^ ec) :=
    Nat.coprime_mul_iff_left.mpr ⟨hcop_ac.pow ea ec, hcop_bc.pow eb ec⟩
  exact hcop2.mul_dvd_of_dvd_of_dvd h1 hc_dvd

private lemma top_three_min_primeFactor {n ea eb ec : ℕ} (hp : n.Perfect) (ho : Odd n)
    (hea : 1 ≤ ea) (heb : 1 ≤ eb) (hec : 1 ≤ ec) :
    ∀ p ∈ (thirdGreatestPrimeFactor n ^ ea * n.secondGreatestPrimeFactor ^ eb *
      n.greatestPrimeFactor ^ ec).primeFactors, thirdGreatestPrimeFactor n ≤ p := by
  set a := thirdGreatestPrimeFactor n
  set b := n.secondGreatestPrimeFactor
  set c := n.greatestPrimeFactor
  obtain ⟨_, _, _, ha, hb, hc, _, _, _, _, hab, hbc, _, _, _⟩ :=
    top_three_primes_of_odd_perfect hp ho
  intro p hp_mem
  rw [primeFactors_mul (mul_ne_zero (pow_ne_zero _ ha.ne_zero) (pow_ne_zero _ hb.ne_zero))
      (pow_ne_zero _ hc.ne_zero),
    primeFactors_mul (pow_ne_zero _ ha.ne_zero) (pow_ne_zero _ hb.ne_zero),
    primeFactors_prime_pow (by omega) ha, primeFactors_prime_pow (by omega) hb,
    primeFactors_prime_pow (by omega) hc] at hp_mem
  simp only [mem_union, mem_singleton] at hp_mem
  rcases hp_mem with (rfl | rfl) | rfl <;> omega

/-- Applying the $m$-type argument to the exact divisor $a^{e_a} b^{e_b} c^{e_c} \parallel n$
yields $2 a^{e_a + 1} b^{e_b} c^{e_c} < 3 n$. -/
theorem top_three_exact_mul_lt_three_halves {n ea eb ec : ℕ} (hp : n.Perfect) (ho : Odd n)
    (hea1 : 1 ≤ ea) (heb1 : 1 ≤ eb) (hec1 : 1 ≤ ec)
    (hea : IsExactDivisor (thirdGreatestPrimeFactor n ^ ea) n)
    (heb : IsExactDivisor (n.secondGreatestPrimeFactor ^ eb) n)
    (hec : IsExactDivisor (n.greatestPrimeFactor ^ ec) n) :
    2 * (thirdGreatestPrimeFactor n ^ (ea + 1) * n.secondGreatestPrimeFactor ^ eb *
      n.greatestPrimeFactor ^ ec) < 3 * n := by
  set a := thirdGreatestPrimeFactor n
  set b := n.secondGreatestPrimeFactor
  set c := n.greatestPrimeFactor
  obtain ⟨_, _, _, ha, hb, hc, _, _, _, ha3, _, _, _, _, _⟩ :=
    top_three_primes_of_odd_perfect hp ho
  have hex := isExactDivisor_three_top_primes hp ho hea heb hec
  have hlt := primeFactors_subset_three_lt_n hp ho hea1 heb1 hec1 hex.dvd
  have hgt : 1 < a ^ ea * b ^ eb * c ^ ec := by
    have h1 : 1 < a ^ ea := one_lt_pow₀ ha.one_lt (by omega)
    have h2 : 0 < b ^ eb := pow_pos hb.pos eb
    have h3 : 0 < c ^ ec := pow_pos hc.pos ec
    calc 1 < a ^ ea := h1
      _ ≤ a ^ ea * b ^ eb := Nat.le_mul_of_pos_right _ h2
      _ ≤ a ^ ea * b ^ eb * c ^ ec := Nat.le_mul_of_pos_right _ h3
  have hm := two_mul_mul_lt_three_mul_of_exact_properDivisor hp ho hgt hlt hex
    (top_three_min_primeFactor hp ho hea1 heb1 hec1)
  have heq : a * (a ^ ea * b ^ eb * c ^ ec) = a ^ (ea + 1) * b ^ eb * c ^ ec := by
    rw [_root_.pow_succ']; ring
  rwa [heq] at hm

/-- Euler-factorization case split for the exponents of the three largest prime factors
$a < b < c$ of an odd perfect number $n$. -/
theorem top_three_exponents_structure {n : ℕ} (hp : n.Perfect) (ho : Odd n) :
    let a := thirdGreatestPrimeFactor n
    let b := n.secondGreatestPrimeFactor
    let c := n.greatestPrimeFactor
    let ea := n.factorization a
    let eb := n.factorization b
    let ec := n.factorization c
    1 ≤ ea ∧ 1 ≤ eb ∧ 1 ≤ ec ∧
      IsExactDivisor (a ^ ea) n ∧ IsExactDivisor (b ^ eb) n ∧ IsExactDivisor (c ^ ec) n ∧
      ((Even ea ∧ 2 ≤ ea ∧ Even eb ∧ 2 ≤ eb ∧ Even ec ∧ 2 ≤ ec) ∨
       (ea % 4 = 1 ∧ a % 4 = 1 ∧ Even eb ∧ 2 ≤ eb ∧ Even ec ∧ 2 ≤ ec) ∨
       (Even ea ∧ 2 ≤ ea ∧ eb % 4 = 1 ∧ b % 4 = 1 ∧ Even ec ∧ 2 ≤ ec) ∨
       (Even ea ∧ 2 ≤ ea ∧ Even eb ∧ 2 ≤ eb ∧ ec % 4 = 1 ∧ c % 4 = 1)) := by
  set a := thirdGreatestPrimeFactor n
  set b := n.secondGreatestPrimeFactor
  set c := n.greatestPrimeFactor
  obtain ⟨ha_mem, hb_mem, hc_mem, ha, hb, hc, _, _, _, _, hab, hbc, _, _, _⟩ :=
    top_three_primes_of_odd_perfect hp ho
  obtain ⟨q, e, hq, _, hq4, he4, hqe_ex, heven⟩ := odd_perfect_euler_factorization hp ho
  have hn0 : n ≠ 0 := hp.2.ne'
  have hea1 : 1 ≤ n.factorization a :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (support_factorization n ▸ ha_mem))
  have heb1 : 1 ≤ n.factorization b :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (support_factorization n ▸ hb_mem))
  have hec1 : 1 ≤ n.factorization c :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (support_factorization n ▸ hc_mem))
  have hea_ex : IsExactDivisor (a ^ n.factorization a) n :=
    (isExactDivisor_prime_pow_iff_factorization_eq ha (by omega) hn0).mpr rfl
  have heb_ex : IsExactDivisor (b ^ n.factorization b) n :=
    (isExactDivisor_prime_pow_iff_factorization_eq hb (by omega) hn0).mpr rfl
  have hec_ex : IsExactDivisor (c ^ n.factorization c) n :=
    (isExactDivisor_prime_pow_iff_factorization_eq hc (by omega) hn0).mpr rfl
  have hfac_q : n.factorization q = e :=
    (isExactDivisor_prime_pow_iff_factorization_eq hq (by omega) hn0).mp hqe_ex
  refine ⟨hea1, heb1, hec1, hea_ex, heb_ex, hec_ex, ?_⟩
  by_cases haq : a = q
  · right; left
    have hbq : b ≠ q := by omega
    have hcq : c ≠ q := by omega
    obtain ⟨heb_e, heb2⟩ := heven b hb_mem hbq
    obtain ⟨hec_e, hec2⟩ := heven c hc_mem hcq
    exact ⟨by rw [haq, hfac_q]; exact he4, haq ▸ hq4, heb_e, heb2, hec_e, hec2⟩
  · by_cases hbq : b = q
    · right; right; left
      have hcq : c ≠ q := by omega
      obtain ⟨hea_e, hea2⟩ := heven a ha_mem haq
      obtain ⟨hec_e, hec2⟩ := heven c hc_mem hcq
      exact ⟨hea_e, hea2, by rw [hbq, hfac_q]; exact he4, hbq ▸ hq4, hec_e, hec2⟩
    · by_cases hcq : c = q
      · right; right; right
        obtain ⟨hea_e, hea2⟩ := heven a ha_mem haq
        obtain ⟨heb_e, heb2⟩ := heven b hb_mem hbq
        exact ⟨hea_e, hea2, heb_e, heb2, by rw [hcq, hfac_q]; exact he4, hcq ▸ hq4⟩
      · left
        obtain ⟨hea_e, hea2⟩ := heven a ha_mem haq
        obtain ⟨heb_e, heb2⟩ := heven b hb_mem hbq
        obtain ⟨hec_e, hec2⟩ := heven c hc_mem hcq
        exact ⟨hea_e, hea2, heb_e, heb2, hec_e, hec2⟩

private lemma exists_mem_dvd_of_prime_dvd_prod {q : ℕ} (hq : q.Prime) {s : Finset ℕ} {f : ℕ → ℕ}
    (hd : q ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, q ∣ f i := by
  induction s using Finset.cons_induction with
  | empty => exact absurd (by simpa using hd) hq.not_dvd_one
  | cons x t _ ih =>
    rw [prod_cons] at hd
    rcases hq.dvd_mul.mp hd with hx | ht
    · exact ⟨x, mem_cons_self x t, hx⟩
    · obtain ⟨i, hi, hqi⟩ := ih ht; exact ⟨i, mem_cons_of_mem hi, hqi⟩

/-- Targeted $m$-type inequality: if $M \parallel n$, $p \in n.\mathrm{primeFactors}$, and
$v_p(\sigma_1(M)) < v_p(n)$, then some prime power $q^j \parallel n$ coprime to $M$ satisfies
$p \mid \sigma_1(q^j)$, yielding $2 p M < 3 n$. -/
theorem two_mul_prime_mul_lt_three_mul_of_factorization_lt {n M p : ℕ} (hp : n.Perfect)
    (ho : Odd n) (hM_ex : IsExactDivisor M n) (hp_mem : p ∈ n.primeFactors)
    (hlt : (σ 1 M).factorization p < n.factorization p) :
    2 * (p * M) < 3 * n := by
  have hn0 : n ≠ 0 := hp.2.ne'
  have hM0 : M ≠ 0 := hM_ex.ne_zero
  have hp_pr : p.Prime := prime_of_mem_primeFactors hp_mem
  have hp_odd : Odd p := (odd_and_three_le_of_odd_of_mem_primeFactors ho hp_mem).1
  have hp_ne2 : p ≠ 2 := fun h2 ↦ absurd (h2 ▸ hp_odd) (by decide)
  set K := n / M
  have hMK : M * K = n := Nat.mul_div_cancel' hM_ex.dvd
  have hK0 : K ≠ 0 := fun hK ↦ hn0 (by rw [← hMK, hK, mul_zero])
  have hsig_M0 : σ 1 M ≠ 0 := (ArithmeticFunction.sigma_pos 1 M hM0).ne'
  have hsig_K0 : σ 1 K ≠ 0 := (ArithmeticFunction.sigma_pos 1 K hK0).ne'
  have hsig_prod : σ 1 n = σ 1 M * σ 1 K := by rw [← hMK, hM_ex.coprime.sigma_one_mul]
  have hfac_2n : (σ 1 n).factorization p = n.factorization p := by
    rw [hp.sigma_one_eq_two_mul, factorization_mul (by decide : 2 ≠ 0) hn0,
      Finsupp.add_apply, prime_two.factorization, Finsupp.single_eq_of_ne hp_ne2, zero_add]
  rw [hsig_prod, factorization_mul hsig_M0 hsig_K0, Finsupp.add_apply] at hfac_2n
  have hp_dvd_sigK : p ∣ σ 1 K := by
    rw [hp_pr.dvd_iff_one_le_factorization hsig_K0]; omega
  rw [sigma_one_eq_prod_primeFactors hK0] at hp_dvd_sigK
  obtain ⟨q, hq_mem, hq_dvd⟩ := exists_mem_dvd_of_prime_dvd_prod hp_pr hp_dvd_sigK
  have hq_pr : q.Prime := prime_of_mem_primeFactors hq_mem
  have hqj_dvd_K : q ^ K.factorization q ∣ K := ordProj_dvd K q
  have hq_odd : Odd q :=
    ho.of_dvd_nat (dvd_trans (dvd_of_mem_primeFactors hq_mem) (hMK ▸ dvd_mul_left K M))
  have hp_le_sig : p ≤ σ 1 (q ^ K.factorization q) :=
    Nat.le_of_dvd (ArithmeticFunction.sigma_pos 1 _ (pow_ne_zero _ hq_pr.ne_zero)) hq_dvd
  have hsig_lt : 2 * σ 1 (q ^ K.factorization q) < 3 * q ^ K.factorization q :=
    two_mul_sigma_one_prime_pow_lt_three_mul hq_pr hq_odd _
  have hMq_le : M * q ^ K.factorization q ≤ n :=
    Nat.le_of_dvd hp.2 (hMK ▸ mul_dvd_mul_left M hqj_dvd_K)
  have hM_pos : 0 < M := Nat.pos_of_ne_zero hM0
  calc 2 * (p * M) = (2 * p) * M := by ring
    _ ≤ (2 * σ 1 (q ^ K.factorization q)) * M :=
        Nat.mul_le_mul_right M (Nat.mul_le_mul_left 2 hp_le_sig)
    _ < (3 * q ^ K.factorization q) * M := Nat.mul_lt_mul_of_pos_right hsig_lt hM_pos
    _ = 3 * (M * q ^ K.factorization q) := by ring
    _ ≤ 3 * n := Nat.mul_le_mul_left 3 hMq_le

/-- If $p^2 \nmid m$ for a prime $p$ and $m \ne 0$, then $v_p(m) \le 1$. -/
theorem factorization_le_one_of_not_sq_dvd {p m : ℕ} (hp : p.Prime) (hm : m ≠ 0)
    (hnsq : ¬ p ^ 2 ∣ m) : m.factorization p ≤ 1 := by
  by_contra! hgt
  exact hnsq ((hp.pow_dvd_iff_le_factorization hm).mpr hgt)

private lemma sigma_one_prime_sq_gt {p : ℕ} (hp : p.Prime) : p ^ 2 < σ 1 (p ^ 2) := by
  rw [sigma_one_prime_sq_eq hp]; have := hp.two_le; nlinarith

/-- Any prime $p$ with $p \parallel n$ for an odd perfect number $n$ is the Euler special prime
and therefore satisfies $p \equiv 1 \pmod 4$. -/
theorem isExactDivisor_prime_mod_four_of_odd_perfect {n p : ℕ} (hp : n.Perfect) (ho : Odd n)
    (hp_pr : p.Prime) (hex : IsExactDivisor p n) : p % 4 = 1 := by
  obtain ⟨q, e, hq, _, hq4, _, _, heven⟩ := odd_perfect_euler_factorization hp ho
  have hn0 : n ≠ 0 := hp.2.ne'
  have hfac : n.factorization p = 1 :=
    (isExactDivisor_prime_pow_iff_factorization_eq (k := 1) hp_pr (by decide) hn0).mp
      (by simpa only [pow_one] using hex)
  by_cases hpq : p = q
  · exact hpq ▸ hq4
  · have hp_mem : p ∈ n.primeFactors := mem_primeFactors.mpr ⟨hp_pr, hex.dvd, hn0⟩
    have := (heven p hp_mem hpq).2
    omega

/-- For any prime $p$ and exponent $e$, $v_p(\sigma_1(p^e)) = 0$. -/
theorem factorization_sigma_one_pow_self {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (σ 1 (p ^ e)).factorization p = 0 :=
  factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp (hp.coprime_sigma_one_pow e))

/-- Two-prime specialization of `prod_pow_mul_sigma_one_dvd_two_mul`. -/
theorem prod_two_pow_mul_sigma_dvd_two_mul {n D x y ex ey : ℕ} (hp : n.Perfect)
    (hD : IsExactDivisor D n) (hx : x.Prime) (hy : y.Prime) (hxy : x ≠ y)
    (hex : ex + (σ 1 D).factorization x ≤ n.factorization x)
    (hey : ey + (σ 1 D).factorization y ≤ n.factorization y) :
    x ^ ex * y ^ ey * σ 1 D ∣ 2 * n := by
  let e : ℕ → ℕ := fun p ↦ if p = x then ex else ey
  have h := prod_pow_mul_sigma_one_dvd_two_mul hp hD (S := {x, y})
    (fun p hpS ↦ by
      simp only [mem_insert, mem_singleton] at hpS
      rcases hpS with rfl | rfl <;> assumption)
    e fun p hpS ↦ by
      simp only [mem_insert, mem_singleton] at hpS
      rcases hpS with rfl | rfl
      · simpa only [e, ↓reduceIte] using hex
      · simpa only [e, hxy.symm, ↓reduceIte] using hey
  rw [prod_pair hxy] at h
  simpa only [e, ↓reduceIte, hxy.symm] using h

/-- Odd two-prime specialization of `prod_pow_mul_sigma_one_dvd`. -/
theorem prod_two_pow_mul_sigma_dvd {n D x y ex ey : ℕ} (hp : n.Perfect)
    (hD : IsExactDivisor D n) (hodd : Odd (σ 1 D))
    (hx : x.Prime) (hxo : Odd x) (hy : y.Prime) (hyo : Odd y) (hxy : x ≠ y)
    (hex : ex + (σ 1 D).factorization x ≤ n.factorization x)
    (hey : ey + (σ 1 D).factorization y ≤ n.factorization y) :
    x ^ ex * y ^ ey * σ 1 D ∣ n := by
  have hdvd2 := prod_two_pow_mul_sigma_dvd_two_mul hp hD hx hy hxy hex hey
  have hodd_prod : Odd (x ^ ex * y ^ ey * σ 1 D) := (hxo.pow.mul hyo.pow).mul hodd
  have hcop2 : Nat.Coprime (x ^ ex * y ^ ey * σ 1 D) 2 := by
    have hmod := Nat.odd_iff.mp hodd_prod
    rw [Nat.coprime_comm, prime_two.coprime_iff_not_dvd]; omega
  exact hcop2.dvd_of_dvd_mul_left hdvd2

/-- Three-prime specialization of `prod_pow_mul_sigma_one_dvd_two_mul`. -/
theorem prod_three_pow_mul_sigma_dvd_two_mul {n D x y z ex ey ez : ℕ} (hp : n.Perfect)
    (hD : IsExactDivisor D n) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hex : ex + (σ 1 D).factorization x ≤ n.factorization x)
    (hey : ey + (σ 1 D).factorization y ≤ n.factorization y)
    (hez : ez + (σ 1 D).factorization z ≤ n.factorization z) :
    x ^ ex * y ^ ey * z ^ ez * σ 1 D ∣ 2 * n := by
  let e : ℕ → ℕ := fun p ↦ if p = x then ex else if p = y then ey else ez
  have h := prod_pow_mul_sigma_one_dvd_two_mul hp hD (S := {x, y, z})
    (fun p hpS ↦ by
      simp only [mem_insert, mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl <;> assumption)
    e fun p hpS ↦ by
      simp only [mem_insert, mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl
      · simpa only [e, ↓reduceIte] using hex
      · simpa only [e, hxy.symm, ↓reduceIte] using hey
      · simpa only [e, hxz.symm, hyz.symm, ↓reduceIte] using hez
  have hx_not : x ∉ ({y, z} : Finset ℕ) := by simp [hxy, hxz]
  rw [prod_insert hx_not, prod_pair hyz] at h
  simp only [e, ↓reduceIte, hxy.symm, hxz.symm, hyz.symm] at h
  rwa [← mul_assoc (x ^ ex)] at h

/-- Odd three-prime specialization of `prod_pow_mul_sigma_one_dvd`. -/
theorem prod_three_pow_mul_sigma_dvd {n D x y z ex ey ez : ℕ} (hp : n.Perfect)
    (hD : IsExactDivisor D n) (hodd : Odd (σ 1 D))
    (hx : x.Prime) (hxo : Odd x) (hy : y.Prime) (hyo : Odd y) (hz : z.Prime) (hzo : Odd z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hex : ex + (σ 1 D).factorization x ≤ n.factorization x)
    (hey : ey + (σ 1 D).factorization y ≤ n.factorization y)
    (hez : ez + (σ 1 D).factorization z ≤ n.factorization z) :
    x ^ ex * y ^ ey * z ^ ez * σ 1 D ∣ n := by
  have hdvd2 := prod_three_pow_mul_sigma_dvd_two_mul hp hD hx hy hz hxy hxz hyz hex hey hez
  have hodd_prod : Odd (x ^ ex * y ^ ey * z ^ ez * σ 1 D) :=
    ((hxo.pow.mul hyo.pow).mul hzo.pow).mul hodd
  have hcop2 : Nat.Coprime (x ^ ex * y ^ ey * z ^ ez * σ 1 D) 2 := by
    have hmod := Nat.odd_iff.mp hodd_prod
    rw [Nat.coprime_comm, prime_two.coprime_iff_not_dvd]; omega
  exact hcop2.dvd_of_dvd_mul_left hdvd2

end SharedHelpers

section EasyBound

/-- Lemma 13 (`main.tex` lines 269–275):
if $a^3 b^2 c \le 2 N$, then $a b c \le 2^{5/12} 3^{7/36} N^{11/18}$. -/
theorem abc_le_easy_bound_of_cube_sq_mul_le {n : ℕ} (hp : n.Perfect) (ho : Odd n)
    (h : thirdGreatestPrimeFactor n ^ 3 * n.secondGreatestPrimeFactor ^ 2 *
      n.greatestPrimeFactor ≤ 2 * n) :
    (thirdGreatestPrimeFactor n * n.secondGreatestPrimeFactor * n.greatestPrimeFactor : ℝ) ≤
      (2 : ℝ) ^ ((5 : ℝ) / 12) * (3 : ℝ) ^ ((7 : ℝ) / 36) * (n : ℝ) ^ ((11 : ℝ) / 18) := by
  set a := thirdGreatestPrimeFactor n
  set b := n.secondGreatestPrimeFactor
  set c := n.greatestPrimeFactor
  have hc3 : c ^ 3 < 3 * n := hp.greatestPrimeFactor_cube_lt_three_mul ho
  have hbc4 : (b * c) ^ 4 < 6 * n ^ 2 := by
    rw [mul_comm]
    exact hp.greatestPrimeFactor_mul_secondGreatestPrimeFactor_pow_four_lt_six_mul_sq ho
  have hpow : (a * b * c) ^ 36 ≤ 2 ^ 15 * 3 ^ 7 * n ^ 22 := by
    have hid : (a * b * c) ^ 36 = (c ^ 3) ^ 4 * ((b * c) ^ 4) ^ 3 * (a ^ 3 * b ^ 2 * c) ^ 12 := by
      ring
    have h1 : (c ^ 3) ^ 4 ≤ (3 * n) ^ 4 := Nat.pow_le_pow_left hc3.le 4
    have h2 : ((b * c) ^ 4) ^ 3 ≤ (6 * n ^ 2) ^ 3 := Nat.pow_le_pow_left hbc4.le 3
    have h3 : (a ^ 3 * b ^ 2 * c) ^ 12 ≤ (2 * n) ^ 12 := Nat.pow_le_pow_left h 12
    calc (a * b * c) ^ 36
        = (c ^ 3) ^ 4 * ((b * c) ^ 4) ^ 3 * (a ^ 3 * b ^ 2 * c) ^ 12 := hid
      _ ≤ (3 * n) ^ 4 * (6 * n ^ 2) ^ 3 * (2 * n) ^ 12 :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
      _ = 2 ^ 15 * 3 ^ 7 * n ^ 22 := by ring
  have hreal := cast_le_rpow_three (X := a * b * c) (C₁ := 2) (a₁ := 15) (C₂ := 3) (a₂ := 7)
    (N := n) (p := 22) (q := 36) (by decide) hpow
  have he1 : ((15 : ℕ) : ℝ) / ((36 : ℕ) : ℝ) = (5 : ℝ) / 12 := by norm_num
  have he2 : ((7 : ℕ) : ℝ) / ((36 : ℕ) : ℝ) = (7 : ℝ) / 36 := by norm_num
  have he3 : ((22 : ℕ) : ℝ) / ((36 : ℕ) : ℝ) = (11 : ℝ) / 18 := by norm_num
  rw [he1, he2, he3] at hreal
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using hreal

private lemma abc_lt_easy_bound_of_cube_sq_mul_le {n : ℕ} (hp : n.Perfect) (ho : Odd n)
    (h : thirdGreatestPrimeFactor n ^ 3 * n.secondGreatestPrimeFactor ^ 2 *
      n.greatestPrimeFactor ≤ 2 * n) :
    (thirdGreatestPrimeFactor n * n.secondGreatestPrimeFactor * n.greatestPrimeFactor : ℝ) <
      (2 : ℝ) ^ ((5 : ℝ) / 12) * (3 : ℝ) ^ ((7 : ℝ) / 36) * (n : ℝ) ^ ((11 : ℝ) / 18) := by
  set a := thirdGreatestPrimeFactor n
  set b := n.secondGreatestPrimeFactor
  set c := n.greatestPrimeFactor
  obtain ⟨_, _, _, ha, hb, hc, _, _, _, _, _, _, _, _, _⟩ := top_three_primes_of_odd_perfect hp ho
  have ha0 : 0 < a := ha.pos
  have hb0 : 0 < b := hb.pos
  have hc0 : 0 < c := hc.pos
  have hc3 : c ^ 3 < 3 * n := hp.greatestPrimeFactor_cube_lt_three_mul ho
  have hbc4 : (b * c) ^ 4 < 6 * n ^ 2 := by
    rw [mul_comm]
    exact hp.greatestPrimeFactor_mul_secondGreatestPrimeFactor_pow_four_lt_six_mul_sq ho
  have hpow : (a * b * c) ^ 36 < 2 ^ 15 * 3 ^ 7 * n ^ 22 := by
    have hid : (a * b * c) ^ 36 = (c ^ 3) ^ 4 * ((b * c) ^ 4) ^ 3 * (a ^ 3 * b ^ 2 * c) ^ 12 := by
      ring
    have h1 : (c ^ 3) ^ 4 < (3 * n) ^ 4 := Nat.pow_lt_pow_left hc3 (by decide)
    have h2 : ((b * c) ^ 4) ^ 3 ≤ (6 * n ^ 2) ^ 3 := Nat.pow_le_pow_left hbc4.le 3
    have h3 : (a ^ 3 * b ^ 2 * c) ^ 12 ≤ (2 * n) ^ 12 := Nat.pow_le_pow_left h 12
    have hbc_pos : 0 < ((b * c) ^ 4) ^ 3 := by positivity
    have h3_pos : 0 < (a ^ 3 * b ^ 2 * c) ^ 12 := by positivity
    calc (a * b * c) ^ 36
        = (c ^ 3) ^ 4 * ((b * c) ^ 4) ^ 3 * (a ^ 3 * b ^ 2 * c) ^ 12 := hid
      _ < (3 * n) ^ 4 * ((b * c) ^ 4) ^ 3 * (a ^ 3 * b ^ 2 * c) ^ 12 :=
          Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right h1 hbc_pos) h3_pos
      _ ≤ (3 * n) ^ 4 * (6 * n ^ 2) ^ 3 * (2 * n) ^ 12 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ h2) h3
      _ = 2 ^ 15 * 3 ^ 7 * n ^ 22 := by ring
  have hreal := cast_lt_rpow_three (X := a * b * c) (C₁ := 2) (a₁ := 15) (C₂ := 3) (a₂ := 7)
    (N := n) (p := 22) (q := 36) (by decide) hpow
  have he1 : ((15 : ℕ) : ℝ) / ((36 : ℕ) : ℝ) = (5 : ℝ) / 12 := by norm_num
  have he2 : ((7 : ℕ) : ℝ) / ((36 : ℕ) : ℝ) = (7 : ℝ) / 36 := by norm_num
  have he3 : ((22 : ℕ) : ℝ) / ((36 : ℕ) : ℝ) = (11 : ℝ) / 18 := by norm_num
  rw [he1, he2, he3] at hreal
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using hreal

/-- Proposition 16 (`main.tex` lines 325–330): if $a^2 \mid N$, $b^2 \mid N$, and $c^2 \mid N$,
then $a b c < N^{1/2}$. -/
theorem abc_lt_sqrt_of_sq_dvd_all {n : ℕ} (hp : n.Perfect) (ho : Odd n)
    (ha : thirdGreatestPrimeFactor n ^ 2 ∣ n)
    (hb : n.secondGreatestPrimeFactor ^ 2 ∣ n)
    (hc : n.greatestPrimeFactor ^ 2 ∣ n) :
    (thirdGreatestPrimeFactor n * n.secondGreatestPrimeFactor * n.greatestPrimeFactor : ℝ) <
      (n : ℝ) ^ ((1 : ℝ) / 2) := by
  set a := thirdGreatestPrimeFactor n
  set b := n.secondGreatestPrimeFactor
  set c := n.greatestPrimeFactor
  have hdvd := top_three_prime_pow_dvd hp ho ha hb hc
  have hlt := primeFactors_subset_three_lt_n hp ho (by decide) (by decide) (by decide) hdvd
  have hsq : (a * b * c) ^ 2 < n ^ 1 := by
    calc (a * b * c) ^ 2 = a ^ 2 * b ^ 2 * c ^ 2 := by ring
      _ < n := hlt
      _ = n ^ 1 := (pow_one n).symm
  have hreal := cast_lt_rpow_one (X := a * b * c) (N := n) (p := 1) (q := 2) (by decide) hsq
  simpa only [Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using hreal

/-- Theorem 12 (`main.tex` lines 250–251, 279–289):
for any odd perfect number $N$ with three largest prime factors $a < b < c$,
$a b c < 2^{5/12} 3^{7/36} N^{11/18}$. -/
theorem abc_lt_easy_bound {n : ℕ} (hp : n.Perfect) (ho : Odd n) :
    (thirdGreatestPrimeFactor n * n.secondGreatestPrimeFactor * n.greatestPrimeFactor : ℝ) <
      (2 : ℝ) ^ ((5 : ℝ) / 12) * (3 : ℝ) ^ ((7 : ℝ) / 36) * (n : ℝ) ^ ((11 : ℝ) / 18) := by
  obtain ⟨_, _, _, ha, hb, hc, _, _, _, ha3, hab, hbc, _, _, _⟩ :=
    top_three_primes_of_odd_perfect hp ho
  obtain ⟨hea1, heb1, hec1, hea_ex, heb_ex, hec_ex, hcases⟩ :=
    top_three_exponents_structure hp ho
  set a := thirdGreatestPrimeFactor n
  set b := n.secondGreatestPrimeFactor
  set c := n.greatestPrimeFactor
  set ea := n.factorization a
  set eb := n.factorization b
  set ec := n.factorization c
  have hcube_of_exact : a ^ 3 * b ^ 2 * c ≤ a ^ (ea + 1) * b ^ eb * c ^ ec →
      a ^ 3 * b ^ 2 * c ≤ 2 * n := fun hle ↦ by
    have hm : 2 * (a ^ (ea + 1) * b ^ eb * c ^ ec) < 3 * n :=
      top_three_exact_mul_lt_three_halves hp ho hea1 heb1 hec1 hea_ex heb_ex hec_ex
    omega
  have hfrom_le : a ^ 3 * b ^ 2 * c ≤ 2 * n → _ := abc_lt_easy_bound_of_cube_sq_mul_le hp ho
  rcases hcases with ⟨_, hea2, _, heb2, _, hec2⟩ | ⟨hea4, _, _, heb2, _, hec2⟩ |
      ⟨_, hea2, heb4, _, _, hec2⟩ | ⟨_, hea2, _, heb2, hec4, _⟩
  · have hlt_sq : (a * b * c : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 2) :=
      abc_lt_sqrt_of_sq_dvd_all hp ho
        (dvd_trans (pow_dvd_pow a hea2) hea_ex.dvd)
        (dvd_trans (pow_dvd_pow b heb2) heb_ex.dvd)
        (dvd_trans (pow_dvd_pow c hec2) hec_ex.dvd)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hp.2
    have hpow_le : (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (n : ℝ) ^ ((11 : ℝ) / 18) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    have hc1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((5 : ℝ) / 12) := Real.one_le_rpow (by norm_num) (by norm_num)
    have hc2 : (1 : ℝ) ≤ (3 : ℝ) ^ ((7 : ℝ) / 36) := Real.one_le_rpow (by norm_num) (by norm_num)
    have h12 : (1 : ℝ) ≤ (2 : ℝ) ^ ((5 : ℝ) / 12) * (3 : ℝ) ^ ((7 : ℝ) / 36) := by nlinarith
    calc (a * b * c : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 2) := hlt_sq
      _ ≤ (n : ℝ) ^ ((11 : ℝ) / 18) := hpow_le
      _ ≤ (2 : ℝ) ^ ((5 : ℝ) / 12) * (3 : ℝ) ^ ((7 : ℝ) / 36) * (n : ℝ) ^ ((11 : ℝ) / 18) := by
          have hnn : 0 ≤ (n : ℝ) ^ ((11 : ℝ) / 18) := by positivity
          nlinarith
  · apply hfrom_le
    refine hcube_of_exact ?_
    calc a ^ 3 * b ^ 2 * c = a ^ 2 * b ^ 2 * (a * c) := by ring
      _ ≤ a ^ (ea + 1) * b ^ eb * (c * c) := by
          have h1 : a ^ 2 ≤ a ^ (ea + 1) := Nat.pow_le_pow_right ha.pos (by omega)
          have h2 : b ^ 2 ≤ b ^ eb := Nat.pow_le_pow_right hb.pos heb2
          have h3 : a * c ≤ c * c := Nat.mul_le_mul_right c (by omega)
          exact Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
      _ ≤ a ^ (ea + 1) * b ^ eb * c ^ ec := by
          rw [← sq]
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hc.pos hec2)
  · apply hfrom_le
    refine hcube_of_exact ?_
    calc a ^ 3 * b ^ 2 * c = a ^ 3 * b * (b * c) := by ring
      _ ≤ a ^ (ea + 1) * b ^ eb * (c * c) := by
          have h1 : a ^ 3 ≤ a ^ (ea + 1) := Nat.pow_le_pow_right ha.pos (by omega)
          have h2 : b ≤ b ^ eb := Nat.le_self_pow (by omega) b
          have h3 : b * c ≤ c * c := Nat.mul_le_mul_right c (by omega)
          exact Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
      _ ≤ a ^ (ea + 1) * b ^ eb * c ^ ec := by
          rw [← sq]
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hc.pos hec2)
  · apply hfrom_le
    refine hcube_of_exact ?_
    have h1 : a ^ 3 ≤ a ^ (ea + 1) := Nat.pow_le_pow_right ha.pos (by omega)
    have h2 : b ^ 2 ≤ b ^ eb := Nat.pow_le_pow_right hb.pos heb2
    have h3 : c ≤ c ^ ec := Nat.le_self_pow (by omega) c
    exact Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3

end EasyBound

section FourthPowerAndOneSqSq

/-- Proposition 15 (`main.tex` lines 313–323): if $a^4 \mid N$, $b^4 \mid N$, or $c^4 \mid N$,
then $a b c < 2^{7/20} 3^{13/60} N^{17/30}$. -/
theorem abc_lt_of_fourth_pow_dvd {n : ℕ} (hp : n.Perfect) (ho : Odd n)
    (h4 : thirdGreatestPrimeFactor n ^ 4 ∣ n ∨ n.secondGreatestPrimeFactor ^ 4 ∣ n ∨
      n.greatestPrimeFactor ^ 4 ∣ n) :
    (thirdGreatestPrimeFactor n * n.secondGreatestPrimeFactor * n.greatestPrimeFactor : ℝ) <
      (2 : ℝ) ^ ((7 : ℝ) / 20) * (3 : ℝ) ^ ((13 : ℝ) / 60) * (n : ℝ) ^ ((17 : ℝ) / 30) := by
  obtain ⟨_, _, _, ha, hb, hc, _, _, _, _, hab, hbc, _, _, _⟩ :=
    top_three_primes_of_odd_perfect hp ho
  obtain ⟨hea1, heb1, hec1, hea_ex, heb_ex, hec_ex, hcases⟩ :=
    top_three_exponents_structure hp ho
  set a := thirdGreatestPrimeFactor n
  set b := n.secondGreatestPrimeFactor
  set c := n.greatestPrimeFactor
  set ea := n.factorization a
  set eb := n.factorization b
  set ec := n.factorization c
  have ha0 : 0 < a := ha.pos
  have hb0 : 0 < b := hb.pos
  have hc0 : 0 < c := hc.pos
  have hn0 : n ≠ 0 := hp.2.ne'
  have h4fac : 4 ≤ ea ∨ 4 ≤ eb ∨ 4 ≤ ec := by
    rcases h4 with h | h | h
    · left; exact (ha.pow_dvd_iff_le_factorization hn0).mp h
    · right; left; exact (hb.pow_dvd_iff_le_factorization hn0).mp h
    · right; right; exact (hc.pow_dvd_iff_le_factorization hn0).mp h
  have h521 : a ^ 5 * b ^ 2 * c < 2 * n := by
    have hm : 2 * (a ^ (ea + 1) * b ^ eb * c ^ ec) < 3 * n :=
      top_three_exact_mul_lt_three_halves hp ho hea1 heb1 hec1 hea_ex heb_ex hec_ex
    suffices hle : a ^ 5 * b ^ 2 * c ≤ a ^ (ea + 1) * b ^ eb * c ^ ec by omega
    have hpow_le : ∀ x y k : ℕ, x ≤ y → x ^ k ≤ y ^ k := fun x y k hxy ↦ Nat.pow_le_pow_left hxy k
    have hmon : ∀ (u v w : ℕ), 1 ≤ u → 1 ≤ v → 1 ≤ w → u + v + w ≥ 8 →
        (2 ≤ v ∨ 2 ≤ w) → a ^ 5 * b ^ 2 * c ≤ a ^ u * b ^ v * c ^ w := by
      intro u v w h1 h2 h3 hsum hvw
      by_cases h5 : 5 ≤ u
      · by_cases h2' : 2 ≤ v
        · exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right ha.pos h5)
            (Nat.pow_le_pow_right hb.pos h2')) (Nat.le_self_pow (by omega) c)
        · have hv_eq : v = 1 := by omega
          have hw2 : 2 ≤ w := by omega
          calc a ^ 5 * b ^ 2 * c = a ^ 5 * b * (b * c) := by ring
            _ ≤ a ^ u * b ^ v * c ^ 2 := by
                rw [hv_eq, pow_one, sq]
                exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right ha.pos h5) le_rfl)
                  (Nat.mul_le_mul_right c hbc.le)
            _ ≤ a ^ u * b ^ v * c ^ w :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hc.pos hw2)
      · have hle_a : a ^ (5 - u) ≤ b ^ (5 - u) := hpow_le a b (5 - u) hab.le
        have hsplit_a : a ^ 5 = a ^ u * a ^ (5 - u) := by rw [← pow_add]; congr 1; omega
        rw [hsplit_a]
        by_cases hbe : 5 - u + 2 ≤ v
        · calc a ^ u * a ^ (5 - u) * b ^ 2 * c
              = a ^ u * (a ^ (5 - u) * b ^ 2) * c := by ring
            _ ≤ a ^ u * (b ^ (5 - u) * b ^ 2) * c :=
                Nat.mul_le_mul_right c (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hle_a))
            _ = a ^ u * b ^ (5 - u + 2) * c := by rw [← pow_add]
            _ ≤ a ^ u * b ^ v * c ^ w :=
                Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb.pos hbe))
                  (Nat.le_self_pow (by omega) c)
        · set d := 5 - u + 2 - v
          have hd_eq : v + d = 5 - u + 2 := by omega
          have hcd : d + 1 ≤ w := by omega
          have hle_b : b ^ d ≤ c ^ d := hpow_le b c d hbc.le
          calc a ^ u * a ^ (5 - u) * b ^ 2 * c
              = a ^ u * (a ^ (5 - u) * b ^ 2) * c := by ring
            _ ≤ a ^ u * (b ^ (5 - u) * b ^ 2) * c :=
                Nat.mul_le_mul_right c (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hle_a))
            _ = a ^ u * b ^ v * (b ^ d * c) := by
                rw [← pow_add, ← hd_eq, pow_add]; ring
            _ ≤ a ^ u * b ^ v * (c ^ d * c) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_right c hle_b)
            _ = a ^ u * b ^ v * c ^ (d + 1) := by rw [pow_succ]
            _ ≤ a ^ u * b ^ v * c ^ w :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hc.pos hcd)
    have hsum8 : ea + 1 + eb + ec ≥ 8 := by
      rcases hcases with ⟨_, hea2, _, heb2, _, hec2⟩ | ⟨_, _, _, heb2, _, hec2⟩ |
          ⟨_, hea2, _, _, _, hec2⟩ | ⟨_, hea2, _, heb2, _, _⟩ <;>
        rcases h4fac with h | h | h <;> omega
    have hbc2 : 2 ≤ eb ∨ 2 ≤ ec := by
      rcases hcases with ⟨_, _, _, heb2, _, _⟩ | ⟨_, _, _, heb2, _, _⟩ |
          ⟨_, _, _, _, _, hec2⟩ | ⟨_, _, _, heb2, _, _⟩
      · exact Or.inl heb2
      · exact Or.inl heb2
      · exact Or.inr hec2
      · exact Or.inl heb2
    exact hmon (ea + 1) eb ec (by omega) heb1 hec1 hsum8 hbc2
  have hc3 : c ^ 3 < 3 * n := hp.greatestPrimeFactor_cube_lt_three_mul ho
  have hbc4 : (b * c) ^ 4 < 6 * n ^ 2 := by
    rw [mul_comm]
    exact hp.greatestPrimeFactor_mul_secondGreatestPrimeFactor_pow_four_lt_six_mul_sq ho
  have hpow : (a * b * c) ^ 60 < 2 ^ 21 * 3 ^ 13 * n ^ 34 := by
    have hid : (a * b * c) ^ 60 =
        (c ^ 3) ^ 4 * ((b * c) ^ 4) ^ 9 * (a ^ 5 * b ^ 2 * c) ^ 12 := by ring
    have h1 : (c ^ 3) ^ 4 < (3 * n) ^ 4 := Nat.pow_lt_pow_left hc3 (by decide)
    have h2 : ((b * c) ^ 4) ^ 9 ≤ (6 * n ^ 2) ^ 9 := Nat.pow_le_pow_left hbc4.le 9
    have h3 : (a ^ 5 * b ^ 2 * c) ^ 12 ≤ (2 * n) ^ 12 := Nat.pow_le_pow_left h521.le 12
    have hbc_pos : 0 < ((b * c) ^ 4) ^ 9 := by positivity
    have h3_pos : 0 < (a ^ 5 * b ^ 2 * c) ^ 12 := by positivity
    calc (a * b * c) ^ 60
        = (c ^ 3) ^ 4 * ((b * c) ^ 4) ^ 9 * (a ^ 5 * b ^ 2 * c) ^ 12 := hid
      _ < (3 * n) ^ 4 * ((b * c) ^ 4) ^ 9 * (a ^ 5 * b ^ 2 * c) ^ 12 :=
          Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right h1 hbc_pos) h3_pos
      _ ≤ (3 * n) ^ 4 * (6 * n ^ 2) ^ 9 * (2 * n) ^ 12 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ h2) h3
      _ = 2 ^ 21 * 3 ^ 13 * n ^ 34 := by ring
  have hreal := cast_lt_rpow_three (X := a * b * c) (C₁ := 2) (a₁ := 21) (C₂ := 3) (a₂ := 13)
    (N := n) (p := 34) (q := 60) (by decide) hpow
  have he1 : ((21 : ℕ) : ℝ) / ((60 : ℕ) : ℝ) = (7 : ℝ) / 20 := by norm_num
  have he2 : ((13 : ℕ) : ℝ) / ((60 : ℕ) : ℝ) = (13 : ℝ) / 60 := by norm_num
  have he3 : ((34 : ℕ) : ℝ) / ((60 : ℕ) : ℝ) = (17 : ℝ) / 30 := by norm_num
  rw [he1, he2, he3] at hreal
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using hreal

/-- Proposition 18 (`main.tex` lines 411–415): if $a \parallel N$, $b^2 \parallel N$, and
$c^2 \parallel N$, then $a b c < N^{1/2}$. -/
theorem abc_lt_sqrt_of_one_sq_sq {n : ℕ} (hp : n.Perfect) (ho : Odd n)
    (ha_ex : IsExactDivisor (thirdGreatestPrimeFactor n) n)
    (hb_ex : IsExactDivisor (n.secondGreatestPrimeFactor ^ 2) n)
    (hc_ex : IsExactDivisor (n.greatestPrimeFactor ^ 2) n) :
    (thirdGreatestPrimeFactor n * n.secondGreatestPrimeFactor * n.greatestPrimeFactor : ℝ) <
      (n : ℝ) ^ ((1 : ℝ) / 2) := by
  set a := thirdGreatestPrimeFactor n
  set b := n.secondGreatestPrimeFactor
  set c := n.greatestPrimeFactor
  obtain ⟨_, _, _, ha, hb, hc, ha_odd, hb_odd, hc_odd, _, hab, hbc, _, _, _⟩ :=
    top_three_primes_of_odd_perfect hp ho
  have ha0 : 0 < a := ha.pos
  have hb0 : 0 < b := hb.pos
  have hc0 : 0 < c := hc.pos
  obtain ⟨K, hnK, hcop_K, hsig_eq⟩ := sigma_one_three_components_mul_eq (ea := 1) (eb := 2)
    (ec := 2) hp ha hb hc hab.ne (hab.trans hbc).ne hbc.ne (by decide) (by decide) (by decide)
    (by simpa only [pow_one] using ha_ex) hb_ex hc_ex
  rw [pow_one] at hnK hsig_eq
  have hK_gt : 1 < K := by
    have hlt := primeFactors_subset_three_lt_n (ea := 1) (eb := 2) (ec := 2) hp ho
      (by decide) (by decide) (by decide) ⟨K, by rw [pow_one]; exact hnK⟩
    rw [pow_one] at hlt
    by_contra! hle
    have hK0 : K ≠ 0 := fun h0 ↦ hp.2.ne' (by rw [hnK, h0, mul_zero])
    have hK1 : K = 1 := by omega
    rw [hK1, mul_one] at hnK; omega
  have ha_le_K : a < K := by
    by_contra! hKa
    have h2dvd : 2 ∣ a + 1 := by rcases ha_odd with ⟨m, hm⟩; exact ⟨m + 1, by omega⟩
    have hhalf_dvd_2n : (a + 1) / 2 ∣ n := by
      have h2_eq : 2 * ((a + 1) / 2) = σ 1 a := by
        rw [sigma_one_prime_eq ha, Nat.mul_div_cancel' h2dvd]
      have h2m : 2 * ((a + 1) / 2) ∣ 2 * n :=
        h2_eq ▸ ⟨σ 1 (b ^ 2) * σ 1 (c ^ 2) * σ 1 K, by linarith⟩
      exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp h2m
    have hhalf_lt_a : (a + 1) / 2 < a := by have := ha.two_le; omega
    have hcop_half_a : ((a + 1) / 2).Coprime a :=
      (ha.coprime_iff_not_dvd.mpr fun hd ↦ by
        have hpos : 0 < (a + 1) / 2 := by have := ha.two_le; omega
        have := Nat.le_of_dvd hpos hd; omega).symm
    have hcop_half_b : ((a + 1) / 2).Coprime b :=
      (hb.coprime_iff_not_dvd.mpr fun hd ↦ by
        have hpos : 0 < (a + 1) / 2 := by have := ha.two_le; omega
        have := Nat.le_of_dvd hpos hd; omega).symm
    have hcop_half_c : ((a + 1) / 2).Coprime c :=
      (hc.coprime_iff_not_dvd.mpr fun hd ↦ by
        have hpos : 0 < (a + 1) / 2 := by have := ha.two_le; omega
        have := Nat.le_of_dvd hpos hd; omega).symm
    have hcop_half_abc : ((a + 1) / 2).Coprime (a * b ^ 2 * c ^ 2) :=
      Nat.coprime_mul_iff_right.mpr
        ⟨Nat.coprime_mul_iff_right.mpr ⟨hcop_half_a, hcop_half_b.pow_right 2⟩,
          hcop_half_c.pow_right 2⟩
    have hhalf_dvd_K : (a + 1) / 2 ∣ K :=
      hcop_half_abc.dvd_of_dvd_mul_left (hnK ▸ hhalf_dvd_2n)
    obtain ⟨t, ht⟩ := hhalf_dvd_K
    have ht_pos : 1 ≤ t := by
      by_contra! h0; rw [Nat.le_zero.mp (by omega : t ≤ 0), mul_zero] at ht; omega
    have ht1 : t = 1 := by
      by_contra! hne
      have h2t : 2 ≤ t := by omega
      have : 2 * ((a + 1) / 2) ≤ t * ((a + 1) / 2) := Nat.mul_le_mul_right _ h2t
      rw [Nat.mul_div_cancel' h2dvd, mul_comm] at this
      omega
    have hK_eq : K = (a + 1) / 2 := by rw [ht, ht1, mul_one]
    have hsig_a : σ 1 a = 2 * K := by rw [sigma_one_prime_eq ha, hK_eq, Nat.mul_div_cancel' h2dvd]
    have hcancel : σ 1 (b ^ 2) * σ 1 (c ^ 2) * σ 1 K = a * b ^ 2 * c ^ 2 := by
      have h2K : 0 < 2 * K := by omega
      apply Nat.eq_of_mul_eq_mul_left h2K
      calc 2 * K * (σ 1 (b ^ 2) * σ 1 (c ^ 2) * σ 1 K)
          = σ 1 a * σ 1 (b ^ 2) * σ 1 (c ^ 2) * σ 1 K := by rw [hsig_a]; ring
        _ = 2 * n := hsig_eq
        _ = 2 * K * (a * b ^ 2 * c ^ 2) := by rw [hnK]; ring
    have hsb := sigma_one_prime_sq_gt hb
    have hsc := sigma_one_prime_sq_gt hc
    have hsigK_lt : σ 1 K < a := by
      by_contra! hge
      have h1 : b ^ 2 * c ^ 2 < σ 1 (b ^ 2) * σ 1 (c ^ 2) :=
        Nat.mul_lt_mul'' hsb hsc
      have h2 : a * (b ^ 2 * c ^ 2) < σ 1 K * (σ 1 (b ^ 2) * σ 1 (c ^ 2)) :=
        Nat.mul_lt_mul_of_le_of_lt hge h1 (by positivity)
      linarith
    have hsigK_pos : 0 < σ 1 K := ArithmeticFunction.sigma_pos 1 K (by omega)
    have hcop_sK_a : (σ 1 K).Coprime a :=
      (ha.coprime_iff_not_dvd.mpr fun hd ↦ by
        have := Nat.le_of_dvd hsigK_pos hd; omega).symm
    have hcop_sK_b : (σ 1 K).Coprime b :=
      (hb.coprime_iff_not_dvd.mpr fun hd ↦ by
        have := Nat.le_of_dvd hsigK_pos hd; omega).symm
    have hcop_sK_c : (σ 1 K).Coprime c :=
      (hc.coprime_iff_not_dvd.mpr fun hd ↦ by
        have := Nat.le_of_dvd hsigK_pos hd; omega).symm
    have hcop_sK : (σ 1 K).Coprime (a * b ^ 2 * c ^ 2) :=
      Nat.coprime_mul_iff_right.mpr
        ⟨Nat.coprime_mul_iff_right.mpr ⟨hcop_sK_a, hcop_sK_b.pow_right 2⟩,
          hcop_sK_c.pow_right 2⟩
    have hsK_dvd : σ 1 K ∣ a * b ^ 2 * c ^ 2 :=
      ⟨σ 1 (b ^ 2) * σ 1 (c ^ 2), by linarith⟩
    have hsK_eq1 : σ 1 K = 1 := by
      have hgcd := Nat.dvd_gcd (dvd_refl (σ 1 K)) hsK_dvd
      rw [hcop_sK.gcd_eq_one] at hgcd
      exact Nat.eq_one_of_dvd_one hgcd
    have hK_lt_sig : K < σ 1 K := by
      rw [ArithmeticFunction.sigma_one_apply]
      have hsub : ({1, K} : Finset ℕ) ⊆ K.divisors := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact one_mem_divisors.mpr (by omega)
        · exact mem_divisors.mpr ⟨dvd_rfl, by omega⟩
      have hle := Finset.sum_le_sum_of_subset (f := id) hsub
      rw [Finset.sum_pair (by omega)] at hle
      simp only [id_eq] at hle; omega
    omega
  have hsq : (a * b * c) ^ 2 < n ^ 1 := by
    calc (a * b * c) ^ 2 = a * (a * (b ^ 2 * c ^ 2)) := by ring
      _ < K * (a * (b ^ 2 * c ^ 2)) := Nat.mul_lt_mul_of_pos_right ha_le_K (by positivity)
      _ = a * b ^ 2 * c ^ 2 * K := by ring
      _ = n := hnK.symm
      _ = n ^ 1 := (pow_one n).symm
  have hreal := cast_lt_rpow_one (X := a * b * c) (N := n) (p := 1) (q := 2) (by decide) hsq
  simpa only [Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using hreal

end FourthPowerAndOneSqSq

end Papers.arxiv_1908_09420

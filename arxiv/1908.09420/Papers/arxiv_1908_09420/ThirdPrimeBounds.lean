module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sean Bibby, Pieter Vyncke, Joshua Zelinsky, "On the third largest prime divisor of an odd perfect
number", arXiv:1908.09420 (v3), https://arxiv.org/abs/1908.09420. Original paper copyright (c)
2019 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1908_09420.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_1908_09420.SigmaPairs
import TauCeti.NumberTheory.ArithmeticFunction.Sigma.Basic

/-!
# Bounds on the Third Largest Prime Factor (`arXiv:1908.09420`, Section 3)

Formalization of Section 3 (*Towards an improvement of bounds on $a$*) from Sean Bibby, Pieter
Vyncke, and Joshua Zelinsky, *On the third largest prime divisor of an odd perfect number*
(`arXiv:1908.09420v3`, `main.tex`). All results except `thirdPrime_sq_sq_one_structure` are
proved under standard Lean axioms; `thirdPrime_sq_sq_one_structure` additionally uses
`Nat.ten_le_card_primeFactors_of_odd_perfect` (which depends on
`Nat.nielsenOddPerfectPrimeFactorBound`).

## Main declarations

- `Papers.arxiv_1908_09420.thirdPrime_lt_rpow_one_seventh_of_fourth_pow_dvd`
- `Papers.arxiv_1908_09420.thirdPrime_lt_two_mul_rpow_one_seventh_of_sq_exact_all`
- `Papers.arxiv_1908_09420.thirdPrime_lt_two_mul_rpow_one_seventh_of_one_sq_sq`
- `Papers.arxiv_1908_09420.thirdPrime_lt_two_mul_rpow_one_seventh_of_sq_one_sq`
- `Papers.arxiv_1908_09420.thirdPrime_lt_two_mul_rpow_one_seventh_or_exact`
- `Papers.arxiv_1908_09420.thirdPrime_sq_sq_one_structure`

## Source correspondence

- `main.tex`, Section 3 (lines 528–637): Propositions 21–24, Theorem 25 ($a < (2N)^{1/7}$ or
  $a^2 \parallel N$, $b^2 \parallel N$, $c \parallel N$), and Proposition 26 for the
  $(a^2, b^2, c)$ configuration.
-/

public section

namespace Papers.arxiv_1908_09420

open Finset Nat TauCeti.Nat
open scoped ArithmeticFunction.sigma TauCeti.ExactDivisor

section LocalHelpers

private lemma sigma_one_ne_zero {m : ℕ} (hm : m ≠ 0) : σ 1 m ≠ 0 :=
  (ArithmeticFunction.sigma_pos 1 m hm).ne'

private lemma prime_lt_sigma_one {p : ℕ} (hp : p.Prime) : p < σ 1 p := by
  rw [sigma_one_prime_eq hp]; omega

private lemma prime_sq_lt_sigma_one_sq {p : ℕ} (hp : p.Prime) : p ^ 2 < σ 1 (p ^ 2) := by
  rw [sigma_one_prime_sq_eq hp]; have := hp.two_le; omega

private lemma two_dvd_add_one_of_odd {x : ℕ} (h : Odd x) : 2 ∣ x + 1 := by
  rcases h with ⟨k, rfl⟩; exact ⟨k + 1, by ring⟩

private lemma coprime_two_of_odd {x : ℕ} (h : Odd x) : (2 : ℕ).Coprime x :=
  prime_two.coprime_iff_not_dvd.mpr fun h2 ↦ by
    rcases h2 with ⟨k, rfl⟩; rcases h with ⟨m, hm⟩; omega

private lemma not_dvd_sigma_one_prime_self {p : ℕ} (hp : p.Prime) : ¬ p ∣ σ 1 p := by
  rw [sigma_one_prime_eq hp]
  intro hd
  exact hp.not_dvd_one ((Nat.dvd_add_right dvd_rfl).mp hd)

private lemma not_dvd_sigma_one_prime_sq_self {p : ℕ} (hp : p.Prime) : ¬ p ∣ σ 1 (p ^ 2) := by
  rw [sigma_one_prime_sq_eq hp]
  intro hd
  have h1 : p ∣ p ^ 2 + p := dvd_add (dvd_pow_self p (by decide)) dvd_rfl
  exact hp.not_dvd_one ((Nat.dvd_add_right h1).mp hd)

private lemma not_dvd_sigma_prime_of_dvd_sigma_sq {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpo : Odd p) (hqo : Odd q) (hq_sp : q ∣ σ 1 (p ^ 2)) : ¬ p ∣ σ 1 q := fun hp_sq ↦ by
  rw [sigma_one_prime_sq_eq hp] at hq_sp
  rw [sigma_one_prime_eq hq] at hp_sq
  rcases odd_dvd_add_one_and_dvd_sq_add_add_one hp.pos hq.pos hpo hqo hq_sp hp_sq with
    ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact hp.ne_one h1

private lemma factorization_le_one_of_not_sq_dvd {p m : ℕ} (hp : p.Prime) (hm : m ≠ 0)
    (h : ¬ p ^ 2 ∣ m) : m.factorization p ≤ 1 := by
  by_contra! hge
  exact h ((hp.pow_dvd_iff_le_factorization hm).mpr hge)

private lemma factorization_eq_of_isExactDivisor_prime_pow {p s n : ℕ} (hp : p.Prime)
    (hs : 1 ≤ s) (hn : n ≠ 0) (h : IsExactDivisor (p ^ s) n) : n.factorization p = s :=
  (isExactDivisor_prime_pow_iff_factorization_eq hp (by omega) hn).mp h

private lemma factorization_eq_one_of_isExactDivisor_prime {p n : ℕ} (hp : p.Prime)
    (hn : n ≠ 0) (h : IsExactDivisor p n) : n.factorization p = 1 :=
  factorization_eq_of_isExactDivisor_prime_pow hp le_rfl hn (by simpa using h)

private lemma special_prime_mod_four {n p : ℕ} (hp : n.Perfect) (ho : Odd n)
    (hpr : p.Prime) (hex : IsExactDivisor p n) : p % 4 = 1 := by
  obtain ⟨q, e, _, _, hq4, _, _, hrest⟩ := odd_perfect_euler_factorization hp ho
  have hn0 : n ≠ 0 := hp.2.ne'
  have hfac : n.factorization p = 1 := factorization_eq_one_of_isExactDivisor_prime hpr hn0 hex
  have hmem : p ∈ n.primeFactors := mem_primeFactors.mpr ⟨hpr, hex.dvd, hn0⟩
  by_cases hpq : p = q
  · exact hpq ▸ hq4
  · have := (hrest p hmem hpq).2; omega

private lemma odd_perfect_prime_exponent_cases {n p : ℕ} (hp : n.Perfect) (ho : Odd n)
    (hmem : p ∈ n.primeFactors) :
    IsExactDivisor p n ∨ IsExactDivisor (p ^ 2) n ∨ p ^ 4 ∣ n := by
  obtain ⟨q, e, hq_pr, _, _, he4, hqe_ex, hrest⟩ := odd_perfect_euler_factorization hp ho
  have hn0 : n ≠ 0 := hp.2.ne'
  have hpr : p.Prime := prime_of_mem_primeFactors hmem
  by_cases hpq : p = q
  · subst hpq
    have hfac : n.factorization p = e :=
      factorization_eq_of_isExactDivisor_prime_pow hq_pr (by omega) hn0 hqe_ex
    by_cases he1 : e = 1
    · left; simpa [he1] using hqe_ex
    · right; right
      exact (hq_pr.pow_dvd_iff_le_factorization hn0).mpr (by omega)
  · obtain ⟨⟨k, hk⟩, hge2⟩ := hrest p hmem hpq
    by_cases hk1 : k = 1
    · right; left
      exact (isExactDivisor_prime_pow_iff_factorization_eq hpr (by decide) hn0).mpr (by omega)
    · right; right
      exact (hpr.pow_dvd_iff_le_factorization hn0).mpr (by omega)

private lemma not_both_exact_prime {n p q : ℕ} (hp : n.Perfect) (ho : Odd n)
    (hpr : p.Prime) (hqr : q.Prime) (hne : p ≠ q)
    (hexp : IsExactDivisor p n) (hexq : IsExactDivisor q n) : False := by
  obtain ⟨r, _, _, _, _, _, _, hrest⟩ := odd_perfect_euler_factorization hp ho
  have hn0 : n ≠ 0 := hp.2.ne'
  have hp_mem : p ∈ n.primeFactors := mem_primeFactors.mpr ⟨hpr, hexp.dvd, hn0⟩
  have hq_mem : q ∈ n.primeFactors := mem_primeFactors.mpr ⟨hqr, hexq.dvd, hn0⟩
  have hfp : n.factorization p = 1 := factorization_eq_one_of_isExactDivisor_prime hpr hn0 hexp
  have hfq : n.factorization q = 1 := factorization_eq_one_of_isExactDivisor_prime hqr hn0 hexq
  by_cases hpr_eq : p = r
  · have hqr_ne : q ≠ r := fun h ↦ hne (hpr_eq.trans h.symm)
    have := (hrest q hq_mem hqr_ne).2; omega
  · have := (hrest p hp_mem hpr_eq).2; omega

private lemma cast_lt_two_mul_rpow_one_seventh {a n : ℕ} (h : a ^ 7 < 2 * n) :
    (a : ℝ) < (2 * (n : ℝ)) ^ ((1 : ℝ) / 7) := by
  have h1 := cast_lt_rpow_one (X := a) (N := 2 * n) (p := 1) (q := 7) (by decide) (by simpa using h)
  simpa using h1

private lemma mul_pow_two_mul_sigma_dvd_two_mul {n D p₁ p₂ e₁ e₂ : ℕ} (hp : n.Perfect)
    (hD : IsExactDivisor D n) (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hne : p₁ ≠ p₂)
    (h₁ : e₁ + (σ 1 D).factorization p₁ ≤ n.factorization p₁)
    (h₂ : e₂ + (σ 1 D).factorization p₂ ≤ n.factorization p₂) :
    p₁ ^ e₁ * p₂ ^ e₂ * σ 1 D ∣ 2 * n := by
  classical
  let e : ℕ → ℕ := fun p ↦ if p = p₁ then e₁ else e₂
  have hprod : (∏ p ∈ ({p₁, p₂} : Finset ℕ), p ^ e p) = p₁ ^ e₁ * p₂ ^ e₂ := by
    rw [Finset.prod_pair hne]; simp [e, hne.symm]
  rw [← hprod]
  refine prod_pow_mul_sigma_one_dvd_two_mul hp hD ?_ e ?_
  · intro p hm; simp only [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl <;> assumption
  · intro p hm; simp only [mem_insert, mem_singleton] at hm
    rcases hm with rfl | rfl
    · simpa [e] using h₁
    · simpa [e, hne.symm] using h₂

private lemma mul_pow_three_mul_sigma_dvd_two_mul {n D p₁ p₂ p₃ e₁ e₂ e₃ : ℕ} (hp : n.Perfect)
    (hD : IsExactDivisor D n) (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime)
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃)
    (h₁ : e₁ + (σ 1 D).factorization p₁ ≤ n.factorization p₁)
    (h₂ : e₂ + (σ 1 D).factorization p₂ ≤ n.factorization p₂)
    (h₃ : e₃ + (σ 1 D).factorization p₃ ≤ n.factorization p₃) :
    p₁ ^ e₁ * p₂ ^ e₂ * p₃ ^ e₃ * σ 1 D ∣ 2 * n := by
  classical
  let e : ℕ → ℕ := fun p ↦ if p = p₁ then e₁ else if p = p₂ then e₂ else e₃
  have hprod : (∏ p ∈ ({p₁, p₂, p₃} : Finset ℕ), p ^ e p) = p₁ ^ e₁ * p₂ ^ e₂ * p₃ ^ e₃ := by
    rw [Finset.prod_insert (by simp [h12, h13]), Finset.prod_pair h23]
    simp only [e, ↓reduceIte, h12.symm, h13.symm, h23.symm]; ring
  rw [← hprod]
  refine prod_pow_mul_sigma_one_dvd_two_mul hp hD ?_ e ?_
  · intro p hm; simp only [mem_insert, mem_singleton] at hm
    rcases hm with rfl | rfl | rfl <;> assumption
  · intro p hm; simp only [mem_insert, mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · simpa [e] using h₁
    · simpa [e, h12.symm] using h₂
    · simpa [e, h13.symm, h23.symm] using h₃

private lemma mul_pow_three_mul_sigma_dvd {n D p₁ p₂ p₃ e₁ e₂ e₃ : ℕ} (hp : n.Perfect)
    (hD : IsExactDivisor D n) (hodd : Odd (σ 1 D))
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime)
    (ho₁ : Odd p₁) (ho₂ : Odd p₂) (ho₃ : Odd p₃)
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃)
    (h₁ : e₁ + (σ 1 D).factorization p₁ ≤ n.factorization p₁)
    (h₂ : e₂ + (σ 1 D).factorization p₂ ≤ n.factorization p₂)
    (h₃ : e₃ + (σ 1 D).factorization p₃ ≤ n.factorization p₃) :
    p₁ ^ e₁ * p₂ ^ e₂ * p₃ ^ e₃ * σ 1 D ∣ n := by
  classical
  let e : ℕ → ℕ := fun p ↦ if p = p₁ then e₁ else if p = p₂ then e₂ else e₃
  have hprod : (∏ p ∈ ({p₁, p₂, p₃} : Finset ℕ), p ^ e p) = p₁ ^ e₁ * p₂ ^ e₂ * p₃ ^ e₃ := by
    rw [Finset.prod_insert (by simp [h12, h13]), Finset.prod_pair h23]
    simp only [e, ↓reduceIte, h12.symm, h13.symm, h23.symm]; ring
  rw [← hprod]
  refine prod_pow_mul_sigma_one_dvd hp hD hodd ?_ ?_ e ?_
  · intro p hm; simp only [mem_insert, mem_singleton] at hm
    rcases hm with rfl | rfl | rfl <;> assumption
  · intro p hm; simp only [mem_insert, mem_singleton] at hm
    rcases hm with rfl | rfl | rfl <;> assumption
  · intro p hm; simp only [mem_insert, mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · simpa [e] using h₁
    · simpa [e, h12.symm] using h₂
    · simpa [e, h13.symm, h23.symm] using h₃

private lemma exists_mem_dvd_of_prime_dvd_prod {q : ℕ} (hq : q.Prime) {s : Finset ℕ} {f : ℕ → ℕ}
    (hd : q ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, q ∣ f i := by
  induction s using Finset.cons_induction with
  | empty => exact absurd (by simpa using hd) hq.not_dvd_one
  | cons x t _ ih =>
    rw [prod_cons] at hd
    rcases hq.dvd_mul.mp hd with hx | ht
    · exact ⟨x, mem_cons_self x t, hx⟩
    · obtain ⟨i, hi, hqi⟩ := ih ht; exact ⟨i, mem_cons_of_mem hi, hqi⟩

private lemma primeFactors_sq_sq_one_eq {a b c : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) :
    (a ^ 2 * b ^ 2 * c).primeFactors = {a, b, c} := by
  have ha0 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha.ne_zero
  have hb0 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb.ne_zero
  rw [primeFactors_mul (mul_ne_zero ha0 hb0) hc.ne_zero, primeFactors_mul ha0 hb0,
    primeFactors_prime_pow (by decide) ha, primeFactors_prime_pow (by decide) hb, hc.primeFactors]
  ext x; simp only [mem_union, mem_singleton, mem_insert, or_assoc]

private lemma top_three_primes_setup {n : ℕ} (hp : n.Perfect) (ho : Odd n) :
    let a := thirdGreatestPrimeFactor n
    let b := n.secondGreatestPrimeFactor
    let c := n.greatestPrimeFactor
    a ∈ n.primeFactors ∧ b ∈ n.primeFactors ∧ c ∈ n.primeFactors ∧
      a.Prime ∧ b.Prime ∧ c.Prime ∧ Odd a ∧ Odd b ∧ Odd c ∧
      0 < a ∧ 0 < b ∧ 0 < c ∧ 3 ≤ a ∧ a < b ∧ b < c ∧ a < c ∧
      a.Coprime b ∧ a.Coprime c ∧ b.Coprime c ∧ n ≠ 0 := by
  obtain ⟨h1, h2, h3, ha, hb, hc, h4, h5, h6, h7, hab, hbc, h8, h9, h10⟩ :=
    top_three_primes_of_odd_perfect hp ho
  exact ⟨h1, h2, h3, ha, hb, hc, h4, h5, h6, ha.pos, hb.pos, hc.pos,
    h7, hab, hbc, hab.trans hbc, h8, h9, h10, hp.2.ne'⟩

end LocalHelpers

section ThirdPrimeBounds

/-- If $p^4 \mid n$ for some $p \in \{a, b, c\}$ where $a < b < c$ are the three largest prime
factors of an odd perfect number $n$, then $a < n^{1/7}$. -/
theorem thirdPrime_lt_rpow_one_seventh_of_fourth_pow_dvd {n : ℕ} (hp : n.Perfect) (ho : Odd n)
    (h4 : thirdGreatestPrimeFactor n ^ 4 ∣ n ∨ n.secondGreatestPrimeFactor ^ 4 ∣ n ∨
      n.greatestPrimeFactor ^ 4 ∣ n) :
    (thirdGreatestPrimeFactor n : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 7) := by
  obtain ⟨ha_mem, hb_mem, hc_mem, ha_pr, hb_pr, hc_pr, _, _, _, ha_pos, _, _, ha3, hab, hbc, _,
    hcop_ab, hcop_ac, hcop_bc, hn0⟩ := top_three_primes_setup hp ho
  set a := thirdGreatestPrimeFactor n; set b := n.secondGreatestPrimeFactor
  set c := n.greatestPrimeFactor
  set ea := n.factorization a
  set eb := n.factorization b
  set ec := n.factorization c
  have hea1 : 1 ≤ ea := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
    (support_factorization n ▸ ha_mem))
  have heb1 : 1 ≤ eb := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
    (support_factorization n ▸ hb_mem))
  have hec1 : 1 ≤ ec := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
    (support_factorization n ▸ hc_mem))
  obtain ⟨q, _, _, _, _, _, _, hrest⟩ := odd_perfect_euler_factorization hp ho
  have hge2_pair : (2 ≤ eb ∧ 2 ≤ ec) ∨ (2 ≤ ea ∧ 2 ≤ ec) ∨ (2 ≤ ea ∧ 2 ≤ eb) := by
    by_cases haq : a = q
    · exact Or.inl ⟨(hrest b hb_mem (by omega)).2, (hrest c hc_mem (by omega)).2⟩
    · by_cases hbq : b = q
      · exact Or.inr (Or.inl ⟨(hrest a ha_mem haq).2, (hrest c hc_mem (by omega)).2⟩)
      · exact Or.inr (Or.inr ⟨(hrest a ha_mem haq).2, (hrest b hb_mem hbq).2⟩)
  have hsum : 7 ≤ ea + eb + ec := by
    rcases h4 with ha4 | hb4 | hc4
    · have := (ha_pr.pow_dvd_iff_le_factorization hn0).mp ha4
      rcases hge2_pair with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · have := (hb_pr.pow_dvd_iff_le_factorization hn0).mp hb4
      rcases hge2_pair with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · have := (hc_pr.pow_dvd_iff_le_factorization hn0).mp hc4
      rcases hge2_pair with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  have hdvd : a ^ ea * b ^ eb * c ^ ec ∣ n := by
    have hcop_ab' : (a ^ ea).Coprime (b ^ eb) := hcop_ab.pow ea eb
    have hcop_ab_c : (a ^ ea * b ^ eb).Coprime (c ^ ec) :=
      Nat.coprime_mul_iff_left.mpr ⟨hcop_ac.pow ea ec, hcop_bc.pow eb ec⟩
    exact hcop_ab_c.mul_dvd_of_dvd_of_dvd
      (hcop_ab'.mul_dvd_of_dvd_of_dvd (ordProj_dvd n a) (ordProj_dvd n b)) (ordProj_dvd n c)
  have hle_n : a ^ ea * b ^ eb * c ^ ec ≤ n := Nat.le_of_dvd hp.2 hdvd
  have hpow_le : a ^ 7 ≤ a ^ (ea + eb + ec) := Nat.pow_le_pow_right (by omega) hsum
  have hb_lt : a ^ eb < b ^ eb := Nat.pow_lt_pow_left hab (by omega)
  have hc_lt : a ^ ec < c ^ ec := Nat.pow_lt_pow_left (hab.trans hbc) (by omega)
  have ha7_lt : a ^ 7 < n := calc
    a ^ 7 ≤ a ^ (ea + eb + ec) := hpow_le
    _ = a ^ ea * a ^ eb * a ^ ec := by rw [pow_add, pow_add]
    _ < a ^ ea * b ^ eb * c ^ ec :=
      Nat.mul_lt_mul'' (Nat.mul_lt_mul_of_pos_left hb_lt (by positivity)) hc_lt
    _ ≤ n := hle_n
  simpa using cast_lt_rpow_one (X := a) (N := n) (p := 1) (q := 7) (by decide)
    (by simpa using ha7_lt)

/-- If $a^2 \parallel n$, $b^2 \parallel n$, and $c^2 \parallel n$, then $a < (2n)^{1/7}$. -/
theorem thirdPrime_lt_two_mul_rpow_one_seventh_of_sq_exact_all {n : ℕ} (hp : n.Perfect)
    (ho : Odd n)
    (ha : IsExactDivisor (thirdGreatestPrimeFactor n ^ 2) n)
    (hb : IsExactDivisor (n.secondGreatestPrimeFactor ^ 2) n)
    (hc : IsExactDivisor (n.greatestPrimeFactor ^ 2) n) :
    (thirdGreatestPrimeFactor n : ℝ) < (2 * (n : ℝ)) ^ ((1 : ℝ) / 7) := by
  obtain ⟨_, _, _, ha_pr, hb_pr, hc_pr, _, _, _, ha_pos, hb_pos, hc_pos, _, hab, hbc, _,
    hcop_ab, hcop_ac, hcop_bc, hn0⟩ := top_three_primes_setup hp ho
  set a := thirdGreatestPrimeFactor n; set b := n.secondGreatestPrimeFactor
  set c := n.greatestPrimeFactor
  set M := a ^ 2 * b ^ 2 * c ^ 2
  have hM_ex : IsExactDivisor M n :=
    (ha.mul hb (hcop_ab.pow 2 2)).mul hc
      (Nat.coprime_mul_iff_left.mpr ⟨hcop_ac.pow 2 2, hcop_bc.pow 2 2⟩)
  have hM_gt : 1 < M := by
    have ha2 : 2 ≤ a := ha_pr.two_le
    have hb2 : 2 ≤ b := hb_pr.two_le
    have hc2 : 2 ≤ c := hc_pr.two_le
    have h64 : 2 ^ 2 * 2 ^ 2 * 2 ^ 2 ≤ M :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left ha2 2) (Nat.pow_le_pow_left hb2 2))
        (Nat.pow_le_pow_left hc2 2)
    omega
  have hM_pf : M.primeFactors = {a, b, c} := by
    dsimp [M]
    rw [primeFactors_mul (by positivity) (by positivity),
      primeFactors_mul (by positivity) (by positivity),
      primeFactors_prime_pow (by decide) ha_pr,
      primeFactors_prime_pow (by decide) hb_pr,
      primeFactors_prime_pow (by decide) hc_pr]
    ext x; simp only [mem_union, mem_singleton, mem_insert, or_assoc]
  have hM_lt : M < n := by
    refine lt_of_le_of_ne (Nat.le_of_dvd hp.2 hM_ex.dvd) fun hEq ↦ ?_
    obtain ⟨q, e, hq_pr, _, _, he4, hqe_ex, _⟩ := odd_perfect_euler_factorization hp ho
    have hfq : n.factorization q = e :=
      factorization_eq_of_isExactDivisor_prime_pow hq_pr (by omega) hn0 hqe_ex
    have hq_dvd : q ∣ n := dvd_trans (dvd_pow_self q (by omega)) hqe_ex.dvd
    have hq_mem : q ∈ M.primeFactors := hEq ▸ (mem_primeFactors.mpr ⟨hq_pr, hq_dvd, hn0⟩)
    rw [hM_pf] at hq_mem
    simp only [mem_insert, mem_singleton] at hq_mem
    rcases hq_mem with rfl | rfl | rfl
    · have := factorization_eq_of_isExactDivisor_prime_pow ha_pr (by decide) hn0 ha; omega
    · have := factorization_eq_of_isExactDivisor_prime_pow hb_pr (by decide) hn0 hb; omega
    · have := factorization_eq_of_isExactDivisor_prime_pow hc_pr (by decide) hn0 hc; omega
  have hmin : ∀ p ∈ M.primeFactors, a ≤ p := by
    intro p hm; rw [hM_pf] at hm
    simp only [mem_insert, mem_singleton] at hm
    rcases hm with rfl | rfl | rfl <;> omega
  have hlt := mul_lt_two_mul_of_exact_properDivisor hp ho hM_gt hM_lt hM_ex hmin
  have ha7 : a ^ 7 < a * M := by
    have h1 : a ^ 2 < b ^ 2 := Nat.pow_lt_pow_left hab (by decide)
    have h2 : a ^ 2 < c ^ 2 := Nat.pow_lt_pow_left (hab.trans hbc) (by decide)
    rw [show a ^ 7 = a * (a ^ 2 * a ^ 2 * a ^ 2) by ring]
    exact Nat.mul_lt_mul_of_pos_left
      (Nat.mul_lt_mul'' (Nat.mul_lt_mul_of_pos_left h1 (by positivity)) h2) ha_pos
  exact cast_lt_two_mul_rpow_one_seventh (ha7.trans hlt)

/-- If $a \parallel n$, $b^2 \parallel n$, and $c^2 \parallel n$, then $a < (2n)^{1/7}$. -/
theorem thirdPrime_lt_two_mul_rpow_one_seventh_of_one_sq_sq {n : ℕ} (hp : n.Perfect) (ho : Odd n)
    (ha : IsExactDivisor (thirdGreatestPrimeFactor n) n)
    (hb : IsExactDivisor (n.secondGreatestPrimeFactor ^ 2) n)
    (hc : IsExactDivisor (n.greatestPrimeFactor ^ 2) n) :
    (thirdGreatestPrimeFactor n : ℝ) < (2 * (n : ℝ)) ^ ((1 : ℝ) / 7) := by
  obtain ⟨_, _, _, ha_pr, hb_pr, hc_pr, ha_odd, hb_odd, hc_odd, ha_pos, hb_pos, hc_pos, _,
    hab, hbc, hca, hcop_ab, hcop_ac, hcop_bc, hn0⟩ := top_three_primes_setup hp ho
  set a := thirdGreatestPrimeFactor n; set b := n.secondGreatestPrimeFactor
  set c := n.greatestPrimeFactor
  have hfa : n.factorization a = 1 := factorization_eq_one_of_isExactDivisor_prime ha_pr hn0 ha
  have hfb : n.factorization b = 2 :=
    factorization_eq_of_isExactDivisor_prime_pow hb_pr (by decide) hn0 hb
  have hfc : n.factorization c = 2 :=
    factorization_eq_of_isExactDivisor_prime_pow hc_pr (by decide) hn0 hc
  have hna_sa : ¬ a ∣ σ 1 a := not_dvd_sigma_one_prime_self ha_pr
  have hnb_sa : ¬ b ∣ σ 1 a := not_dvd_sigma_one_of_lt ha_pr ha_odd hb_pr hb_odd hab
  have hnc_sa : ¬ c ∣ σ 1 a := not_dvd_sigma_one_of_lt ha_pr ha_odd hc_pr hc_odd (hab.trans hbc)
  have hnb_sb : ¬ b ∣ σ 1 (b ^ 2) := not_dvd_sigma_one_prime_sq_self hb_pr
  have hnc_sc : ¬ c ∣ σ 1 (c ^ 2) := not_dvd_sigma_one_prime_sq_self hc_pr
  have hcop_a_c2 : a.Coprime (c ^ 2) := hcop_ac.pow_right 2
  have hcop_a_b2 : a.Coprime (b ^ 2) := hcop_ab.pow_right 2
  have hDac : IsExactDivisor (a * c ^ 2) n := ha.mul hc hcop_a_c2
  have hDab : IsExactDivisor (a * b ^ 2) n := ha.mul hb hcop_a_b2
  have hsig_ac : σ 1 (a * c ^ 2) = σ 1 a * σ 1 (c ^ 2) := hcop_a_c2.sigma_one_mul
  have hsig_ab : σ 1 (a * b ^ 2) = σ 1 a * σ 1 (b ^ 2) := hcop_a_b2.sigma_one_mul
  have hsa0 : σ 1 a ≠ 0 := sigma_one_ne_zero ha_pr.ne_zero
  have hsb0 : σ 1 (b ^ 2) ≠ 0 := sigma_one_ne_zero (by positivity)
  have hsc0 : σ 1 (c ^ 2) ≠ 0 := sigma_one_ne_zero (by positivity)
  have hlt_a : a < σ 1 a := prime_lt_sigma_one ha_pr
  have hlt_b2 : b ^ 2 < σ 1 (b ^ 2) := prime_sq_lt_sigma_one_sq hb_pr
  have hlt_c2 : c ^ 2 < σ 1 (c ^ 2) := prime_sq_lt_sigma_one_sq hc_pr
  have hca : a < c := hab.trans hbc
  apply cast_lt_two_mul_rpow_one_seventh
  by_cases hbc_sig : b ∣ σ 1 (c ^ 2)
  · by_cases hsub : ¬ a ∣ σ 1 (c ^ 2) ∧ ¬ b ^ 2 ∣ σ 1 (c ^ 2)
    · have hdvd := mul_pow_three_mul_sigma_dvd_two_mul (D := a * c ^ 2)
        (e₁ := 1) (e₂ := 1) (e₃ := 2) hp hDac ha_pr hb_pr hc_pr hab.ne hca.ne hbc.ne
        (by rw [hsig_ac, factorization_mul hsa0 hsc0, Finsupp.add_apply,
              factorization_eq_zero_of_not_dvd hna_sa,
              factorization_eq_zero_of_not_dvd hsub.1]; omega)
        (by rw [hsig_ac, factorization_mul hsa0 hsc0, Finsupp.add_apply,
              factorization_eq_zero_of_not_dvd hnb_sa]
            have := factorization_le_one_of_not_sq_dvd hb_pr hsc0 hsub.2; omega)
        (by rw [hsig_ac, factorization_mul hsa0 hsc0, Finsupp.add_apply,
              factorization_eq_zero_of_not_dvd hnc_sa,
              factorization_eq_zero_of_not_dvd hnc_sc]; omega)
      have hle := Nat.le_of_dvd (by omega) hdvd
      rw [pow_one, pow_one, hsig_ac] at hle
      have h1 : a ^ 7 < a * b * c ^ 2 * (a * c ^ 2) := by
        rw [show a ^ 7 = a * a * a ^ 2 * (a * a ^ 2) by ring]; gcongr
      have h2 : a * b * c ^ 2 * (a * c ^ 2) < a * b * c ^ 2 * (σ 1 a * σ 1 (c ^ 2)) :=
        Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul'' hlt_a hlt_c2) (by positivity)
      omega
    · by_cases hcb_sig : c ∣ σ 1 (b ^ 2)
      · have hnb2_sc : ¬ b ^ 2 ∣ σ 1 (c ^ 2) := fun hd ↦ by
          rw [sigma_one_prime_sq_eq hc_pr] at hd
          rw [sigma_one_prime_sq_eq hb_pr] at hcb_sig
          exact not_sq_dvd_sigma_two_two hb_pr hc_pr hd hcb_sig
        have ha_sc : a ∣ σ 1 (c ^ 2) := by by_contra hna; exact hsub ⟨hna, hnb2_sc⟩
        have hna_sb : ¬ a ∣ σ 1 (b ^ 2) := fun ha_sb ↦ by
          have hex_bc : IsExactDivisor (b ^ 2 * c ^ 2) n := hb.mul hc (hcop_bc.pow 2 2)
          have hsig_bc_dvd : σ 1 (b ^ 2) * σ 1 (c ^ 2) ∣ 2 * n := by
            rw [← (hcop_bc.pow 2 2).sigma_one_mul, ← hp.sigma_one_eq_two_mul]
            exact ⟨σ 1 (n / (b ^ 2 * c ^ 2)), by
              rw [← hex_bc.coprime.sigma_one_mul, Nat.mul_div_cancel' hex_bc.dvd]⟩
          have ha2_dvd2 : a ^ 2 ∣ 2 * n := by
            rw [sq]; exact (mul_dvd_mul ha_sb ha_sc).trans hsig_bc_dvd
          have ha2_dvd : a ^ 2 ∣ n :=
            (coprime_two_of_odd ha_odd.pow).symm.dvd_of_dvd_mul_left ha2_dvd2
          exact ((isExactDivisor_prime_iff_dvd_and_not_sq_dvd ha_pr).mp ha).2 ha2_dvd
        have hnc2_sb : ¬ c ^ 2 ∣ σ 1 (b ^ 2) := fun hd ↦ by
          rw [sigma_one_prime_sq_eq hb_pr] at hd
          have := three_mul_sq_le_sq_add_add_one_of_sq_dvd hc_pr hd
          nlinarith
        have hdvd := mul_pow_three_mul_sigma_dvd_two_mul (D := a * b ^ 2)
          (e₁ := 1) (e₂ := 2) (e₃ := 1) hp hDab ha_pr hb_pr hc_pr hab.ne hca.ne hbc.ne
          (by rw [hsig_ab, factorization_mul hsa0 hsb0, Finsupp.add_apply,
                factorization_eq_zero_of_not_dvd hna_sa,
                factorization_eq_zero_of_not_dvd hna_sb]; omega)
          (by rw [hsig_ab, factorization_mul hsa0 hsb0, Finsupp.add_apply,
                factorization_eq_zero_of_not_dvd hnb_sa,
                factorization_eq_zero_of_not_dvd hnb_sb]; omega)
          (by rw [hsig_ab, factorization_mul hsa0 hsb0, Finsupp.add_apply,
                factorization_eq_zero_of_not_dvd hnc_sa]
              have := factorization_le_one_of_not_sq_dvd hc_pr hsb0 hnc2_sb; omega)
        have hle := Nat.le_of_dvd (by omega) hdvd
        rw [pow_one, pow_one, hsig_ab] at hle
        have h1 : a ^ 7 < a * b ^ 2 * c * (a * b ^ 2) := by
          rw [show a ^ 7 = a * a ^ 2 * a * (a * a ^ 2) by ring]; gcongr
        have h2 : a * b ^ 2 * c * (a * b ^ 2) < a * b ^ 2 * c * (σ 1 a * σ 1 (b ^ 2)) :=
          Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul'' hlt_a hlt_b2) (by positivity)
        omega
      · have hdvd := mul_pow_two_mul_sigma_dvd_two_mul (D := a * b ^ 2)
          (e₁ := 2) (e₂ := 2) hp hDab hb_pr hc_pr hbc.ne
          (by rw [hsig_ab, factorization_mul hsa0 hsb0, Finsupp.add_apply,
                factorization_eq_zero_of_not_dvd hnb_sa,
                factorization_eq_zero_of_not_dvd hnb_sb]; omega)
          (by rw [hsig_ab, factorization_mul hsa0 hsb0, Finsupp.add_apply,
                factorization_eq_zero_of_not_dvd hnc_sa,
                factorization_eq_zero_of_not_dvd hcb_sig]; omega)
        have hle := Nat.le_of_dvd (by omega) hdvd
        rw [hsig_ab] at hle
        have h1 : a ^ 7 < b ^ 2 * c ^ 2 * (a * b ^ 2) := by
          rw [show a ^ 7 = a ^ 2 * a ^ 2 * (a * a ^ 2) by ring]; gcongr
        have h2 : b ^ 2 * c ^ 2 * (a * b ^ 2) < b ^ 2 * c ^ 2 * (σ 1 a * σ 1 (b ^ 2)) :=
          Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul'' hlt_a hlt_b2) (by positivity)
        omega
  · have hdvd := mul_pow_two_mul_sigma_dvd_two_mul (D := a * c ^ 2)
      (e₁ := 2) (e₂ := 2) hp hDac hb_pr hc_pr hbc.ne
      (by rw [hsig_ac, factorization_mul hsa0 hsc0, Finsupp.add_apply,
            factorization_eq_zero_of_not_dvd hnb_sa,
            factorization_eq_zero_of_not_dvd hbc_sig]; omega)
      (by rw [hsig_ac, factorization_mul hsa0 hsc0, Finsupp.add_apply,
            factorization_eq_zero_of_not_dvd hnc_sa,
            factorization_eq_zero_of_not_dvd hnc_sc]; omega)
    have hle := Nat.le_of_dvd (by omega) hdvd
    rw [hsig_ac] at hle
    have h1 : a ^ 7 < b ^ 2 * c ^ 2 * (a * c ^ 2) := by
      rw [show a ^ 7 = a ^ 2 * a ^ 2 * (a * a ^ 2) by ring]; gcongr
    have h2 : b ^ 2 * c ^ 2 * (a * c ^ 2) < b ^ 2 * c ^ 2 * (σ 1 a * σ 1 (c ^ 2)) :=
      Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul'' hlt_a hlt_c2) (by positivity)
    omega

/-- If $a^2 \parallel n$, $b \parallel n$, and $c^2 \parallel n$, then $a < (2n)^{1/7}$. -/
theorem thirdPrime_lt_two_mul_rpow_one_seventh_of_sq_one_sq {n : ℕ} (hp : n.Perfect) (ho : Odd n)
    (ha : IsExactDivisor (thirdGreatestPrimeFactor n ^ 2) n)
    (hb : IsExactDivisor n.secondGreatestPrimeFactor n)
    (hc : IsExactDivisor (n.greatestPrimeFactor ^ 2) n) :
    (thirdGreatestPrimeFactor n : ℝ) < (2 * (n : ℝ)) ^ ((1 : ℝ) / 7) := by
  obtain ⟨_, _, _, ha_pr, hb_pr, hc_pr, ha_odd, hb_odd, hc_odd, ha_pos, hb_pos, hc_pos, ha3,
    hab, hbc, hca, hcop_ab, hcop_ac, hcop_bc, hn0⟩ := top_three_primes_setup hp ho
  set a := thirdGreatestPrimeFactor n; set b := n.secondGreatestPrimeFactor
  set c := n.greatestPrimeFactor
  have hfa : n.factorization a = 2 :=
    factorization_eq_of_isExactDivisor_prime_pow ha_pr (by decide) hn0 ha
  have hfb : n.factorization b = 1 := factorization_eq_one_of_isExactDivisor_prime hb_pr hn0 hb
  have hfc : n.factorization c = 2 :=
    factorization_eq_of_isExactDivisor_prime_pow hc_pr (by decide) hn0 hc
  have hb4 : b % 4 = 1 := special_prime_mod_four hp ho hb_pr hb
  apply cast_lt_two_mul_rpow_one_seventh
  by_cases ha2_sb : a ^ 2 ∣ σ 1 b
  · rw [sigma_one_prime_eq hb_pr] at ha2_sb
    have h2a2 : 2 * a ^ 2 ≤ b + 1 :=
      Nat.le_of_dvd (by positivity)
        ((coprime_two_of_odd ha_odd.pow).mul_dvd_of_dvd_of_dvd
          (two_dvd_add_one_of_odd hb_odd) ha2_sb)
    have ha2_lt_b : a ^ 2 < b := by nlinarith
    have hb5 : b ^ 5 < 2 * n := hp.secondGreatestPrimeFactor_pow_five_lt_two_mul ho
    have ha7_lt : a ^ 7 < b ^ 5 := calc
      a ^ 7 < a ^ 10 := Nat.pow_lt_pow_right (by omega) (by decide)
      _ = (a ^ 2) ^ 5 := by ring
      _ < b ^ 5 := Nat.pow_lt_pow_left ha2_lt_b (by decide)
    exact ha7_lt.trans hb5
  · have hna_sa : ¬ a ∣ σ 1 (a ^ 2) := not_dvd_sigma_one_prime_sq_self ha_pr
    have hnb_sb : ¬ b ∣ σ 1 b := not_dvd_sigma_one_prime_self hb_pr
    have hnc_sb : ¬ c ∣ σ 1 b := not_dvd_sigma_one_of_lt hb_pr hb_odd hc_pr hc_odd hbc
    have hnc_sc : ¬ c ∣ σ 1 (c ^ 2) := not_dvd_sigma_one_prime_sq_self hc_pr
    have hnbc_sa : ¬ b * c ∣ σ 1 (a ^ 2) :=
      not_mul_dvd_sigma_one_sq_of_lt_of_le ha_pr ha_odd hb_pr hb_odd hab hbc.le
    have hnc2_sa : ¬ c ^ 2 ∣ σ 1 (a ^ 2) := by
      rw [sq]; exact not_mul_dvd_sigma_one_sq_of_lt_of_le ha_pr ha_odd hc_pr hc_odd hca le_rfl
    have hsa0 : σ 1 (a ^ 2) ≠ 0 := sigma_one_ne_zero (by positivity)
    have hsb0 : σ 1 b ≠ 0 := sigma_one_ne_zero hb_pr.ne_zero
    have hsc0 : σ 1 (c ^ 2) ≠ 0 := sigma_one_ne_zero (by positivity)
    have hlt_a2 : a ^ 2 < σ 1 (a ^ 2) := prime_sq_lt_sigma_one_sq ha_pr
    have hlt_b : b < σ 1 b := prime_lt_sigma_one hb_pr
    have hlt_c2 : c ^ 2 < σ 1 (c ^ 2) := prime_sq_lt_sigma_one_sq hc_pr
    have hcop_a2_b : (a ^ 2).Coprime b := hcop_ab.pow_left 2
    have hcop_b_c2 : b.Coprime (c ^ 2) := hcop_bc.pow_right 2
    have hcop_a2b_c2 : (a ^ 2 * b).Coprime (c ^ 2) :=
      Nat.coprime_mul_iff_left.mpr ⟨hcop_ac.pow 2 2, hcop_b_c2⟩
    have hDab : IsExactDivisor (a ^ 2 * b) n := ha.mul hb hcop_a2_b
    have hDbc : IsExactDivisor (b * c ^ 2) n := hb.mul hc hcop_b_c2
    have hDabc : IsExactDivisor (a ^ 2 * b * c ^ 2) n := hDab.mul hc hcop_a2b_c2
    have hsig_ab : σ 1 (a ^ 2 * b) = σ 1 (a ^ 2) * σ 1 b := hcop_a2_b.sigma_one_mul
    have hsig_bc : σ 1 (b * c ^ 2) = σ 1 b * σ 1 (c ^ 2) := hcop_b_c2.sigma_one_mul
    have hsig_abc : σ 1 (a ^ 2 * b * c ^ 2) = σ 1 (a ^ 2) * σ 1 b * σ 1 (c ^ 2) := by
      rw [hcop_a2b_c2.sigma_one_mul, hsig_ab]
    by_cases hb_sa : b ∣ σ 1 (a ^ 2)
    · have hnc_sa : ¬ c ∣ σ 1 (a ^ 2) := fun hc_sa ↦
        hnbc_sa (hcop_bc.mul_dvd_of_dvd_of_dvd hb_sa hc_sa)
      have hna_sb : ¬ a ∣ σ 1 b :=
        not_dvd_sigma_prime_of_dvd_sigma_sq ha_pr hb_pr ha_odd hb_odd hb_sa
      have hdvd := mul_pow_two_mul_sigma_dvd_two_mul (D := a ^ 2 * b)
        (e₁ := 2) (e₂ := 2) hp hDab ha_pr hc_pr hca.ne
        (by rw [hsig_ab, factorization_mul hsa0 hsb0, Finsupp.add_apply,
              factorization_eq_zero_of_not_dvd hna_sa,
              factorization_eq_zero_of_not_dvd hna_sb]; omega)
        (by rw [hsig_ab, factorization_mul hsa0 hsb0, Finsupp.add_apply,
              factorization_eq_zero_of_not_dvd hnc_sa,
              factorization_eq_zero_of_not_dvd hnc_sb]; omega)
      have hle := Nat.le_of_dvd (by omega) hdvd
      rw [hsig_ab] at hle
      have h1 : a ^ 7 < a ^ 2 * c ^ 2 * (a ^ 2 * b) := by
        rw [show a ^ 7 = a ^ 2 * a ^ 2 * (a ^ 2 * a) by ring]; gcongr
      have h2 : a ^ 2 * c ^ 2 * (a ^ 2 * b) < a ^ 2 * c ^ 2 * (σ 1 (a ^ 2) * σ 1 b) :=
        Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul'' hlt_a2 hlt_b) (by positivity)
      omega
    · by_cases hc_sa : c ∣ σ 1 (a ^ 2)
      · by_cases ha_sb : a ∣ σ 1 b
        · by_cases ha_sc : a ∣ σ 1 (c ^ 2)
          · have hnb_sc : ¬ b ∣ σ 1 (c ^ 2) := fun hb_sc ↦ by
              rw [sigma_one_prime_sq_eq hc_pr] at ha_sc hb_sc
              rw [sigma_one_prime_sq_eq ha_pr] at hc_sa
              rw [sigma_one_prime_eq hb_pr] at ha_sb
              exact not_pqr_divisibility ha_pr hc_pr hb_pr
                (hcop_ab.mul_dvd_of_dvd_of_dvd ha_sc hb_sc) hc_sa ha_sb hb4
            have hdvd := mul_pow_two_mul_sigma_dvd_two_mul (D := a ^ 2 * b * c ^ 2)
              (e₁ := 1) (e₂ := 1) hp hDabc hb_pr hc_pr hbc.ne
              (by rw [hsig_abc, factorization_mul (mul_ne_zero hsa0 hsb0) hsc0,
                    factorization_mul hsa0 hsb0, Finsupp.add_apply, Finsupp.add_apply,
                    factorization_eq_zero_of_not_dvd hb_sa,
                    factorization_eq_zero_of_not_dvd hnb_sb,
                    factorization_eq_zero_of_not_dvd hnb_sc]; omega)
              (by rw [hsig_abc, factorization_mul (mul_ne_zero hsa0 hsb0) hsc0,
                    factorization_mul hsa0 hsb0, Finsupp.add_apply, Finsupp.add_apply,
                    factorization_eq_zero_of_not_dvd hnc_sb,
                    factorization_eq_zero_of_not_dvd hnc_sc]
                  have := factorization_le_one_of_not_sq_dvd hc_pr hsa0 hnc2_sa; omega)
            have hle := Nat.le_of_dvd (by omega) hdvd
            rw [pow_one, pow_one, hsig_abc] at hle
            have h1 : a ^ 7 < b * c * (a ^ 2 * b * c ^ 2) := by
              rw [show a ^ 7 = a * a * (a ^ 2 * a * a ^ 2) by ring]; gcongr
            have h2 : b * c * (a ^ 2 * b * c ^ 2) <
                b * c * (σ 1 (a ^ 2) * σ 1 b * σ 1 (c ^ 2)) :=
              Nat.mul_lt_mul_of_pos_left
                (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' hlt_a2 hlt_b) hlt_c2) (by positivity)
            omega
          · by_cases hb_sc : b ∣ σ 1 (c ^ 2)
            · have hdvd := mul_pow_two_mul_sigma_dvd_two_mul (D := a ^ 2 * b * c ^ 2)
                (e₁ := 1) (e₂ := 1) hp hDabc ha_pr hc_pr hca.ne
                (by rw [hsig_abc, factorization_mul (mul_ne_zero hsa0 hsb0) hsc0,
                      factorization_mul hsa0 hsb0, Finsupp.add_apply, Finsupp.add_apply,
                      factorization_eq_zero_of_not_dvd hna_sa,
                      factorization_eq_zero_of_not_dvd ha_sc]
                    have := factorization_le_one_of_not_sq_dvd ha_pr hsb0 ha2_sb; omega)
                (by rw [hsig_abc, factorization_mul (mul_ne_zero hsa0 hsb0) hsc0,
                      factorization_mul hsa0 hsb0, Finsupp.add_apply, Finsupp.add_apply,
                      factorization_eq_zero_of_not_dvd hnc_sb,
                      factorization_eq_zero_of_not_dvd hnc_sc]
                    have := factorization_le_one_of_not_sq_dvd hc_pr hsa0 hnc2_sa; omega)
              have hle := Nat.le_of_dvd (by omega) hdvd
              rw [pow_one, pow_one, hsig_abc] at hle
              have h1 : a ^ 7 < a * c * (a ^ 2 * b * c ^ 2) := by
                rw [show a ^ 7 = a * a * (a ^ 2 * a * a ^ 2) by ring]; gcongr
              have h2 : a * c * (a ^ 2 * b * c ^ 2) <
                  a * c * (σ 1 (a ^ 2) * σ 1 b * σ 1 (c ^ 2)) :=
                Nat.mul_lt_mul_of_pos_left
                  (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' hlt_a2 hlt_b) hlt_c2) (by positivity)
              omega
            · have hdvd := mul_pow_three_mul_sigma_dvd_two_mul (D := b * c ^ 2)
                (e₁ := 1) (e₂ := 1) (e₃ := 2) hp hDbc ha_pr hb_pr hc_pr hab.ne hca.ne hbc.ne
                (by rw [hsig_bc, factorization_mul hsb0 hsc0, Finsupp.add_apply,
                      factorization_eq_zero_of_not_dvd ha_sc]
                    have := factorization_le_one_of_not_sq_dvd ha_pr hsb0 ha2_sb; omega)
                (by rw [hsig_bc, factorization_mul hsb0 hsc0, Finsupp.add_apply,
                      factorization_eq_zero_of_not_dvd hnb_sb,
                      factorization_eq_zero_of_not_dvd hb_sc]; omega)
                (by rw [hsig_bc, factorization_mul hsb0 hsc0, Finsupp.add_apply,
                      factorization_eq_zero_of_not_dvd hnc_sb,
                      factorization_eq_zero_of_not_dvd hnc_sc]; omega)
              have hle := Nat.le_of_dvd (by omega) hdvd
              rw [pow_one, pow_one, hsig_bc] at hle
              have h1 : a ^ 7 < a * b * c ^ 2 * (b * c ^ 2) := by
                rw [show a ^ 7 = a * a * a ^ 2 * (a * a ^ 2) by ring]; gcongr
              have h2 : a * b * c ^ 2 * (b * c ^ 2) < a * b * c ^ 2 * (σ 1 b * σ 1 (c ^ 2)) :=
                Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul'' hlt_b hlt_c2) (by positivity)
              omega
        · have hdvd := mul_pow_three_mul_sigma_dvd_two_mul (D := a ^ 2 * b)
            (e₁ := 2) (e₂ := 1) (e₃ := 1) hp hDab ha_pr hb_pr hc_pr hab.ne hca.ne hbc.ne
            (by rw [hsig_ab, factorization_mul hsa0 hsb0, Finsupp.add_apply,
                  factorization_eq_zero_of_not_dvd hna_sa,
                  factorization_eq_zero_of_not_dvd ha_sb]; omega)
            (by rw [hsig_ab, factorization_mul hsa0 hsb0, Finsupp.add_apply,
                  factorization_eq_zero_of_not_dvd hb_sa,
                  factorization_eq_zero_of_not_dvd hnb_sb]; omega)
            (by rw [hsig_ab, factorization_mul hsa0 hsb0, Finsupp.add_apply,
                  factorization_eq_zero_of_not_dvd hnc_sb]
                have := factorization_le_one_of_not_sq_dvd hc_pr hsa0 hnc2_sa; omega)
          have hle := Nat.le_of_dvd (by omega) hdvd
          rw [pow_one, pow_one, hsig_ab] at hle
          have h1 : a ^ 7 < a ^ 2 * b * c * (a ^ 2 * b) := by
            rw [show a ^ 7 = a ^ 2 * a * a * (a ^ 2 * a) by ring]; gcongr
          have h2 : a ^ 2 * b * c * (a ^ 2 * b) < a ^ 2 * b * c * (σ 1 (a ^ 2) * σ 1 b) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul'' hlt_a2 hlt_b) (by positivity)
          omega
      · have hdvd := mul_pow_three_mul_sigma_dvd_two_mul (D := a ^ 2)
          (e₁ := 2) (e₂ := 1) (e₃ := 2) hp ha ha_pr hb_pr hc_pr hab.ne hca.ne hbc.ne
          (by rw [factorization_eq_zero_of_not_dvd hna_sa]; omega)
          (by rw [factorization_eq_zero_of_not_dvd hb_sa]; omega)
          (by rw [factorization_eq_zero_of_not_dvd hc_sa]; omega)
        have hle := Nat.le_of_dvd (by omega) hdvd
        rw [pow_one] at hle
        have h1 : a ^ 7 < a ^ 2 * b * c ^ 2 * a ^ 2 := by
          rw [show a ^ 7 = a ^ 2 * a * a ^ 2 * a ^ 2 by ring]; gcongr
        have h2 : a ^ 2 * b * c ^ 2 * a ^ 2 < a ^ 2 * b * c ^ 2 * σ 1 (a ^ 2) :=
          Nat.mul_lt_mul_of_pos_left hlt_a2 (by positivity)
        omega

/-- Main dichotomy for the third largest prime factor $a$ of an odd perfect number $n$: either
$a < (2n)^{1/7}$, or $a^2 \parallel n$, $b^2 \parallel n$, and $c \parallel n$. -/
theorem thirdPrime_lt_two_mul_rpow_one_seventh_or_exact {n : ℕ} (hp : n.Perfect) (ho : Odd n) :
    (thirdGreatestPrimeFactor n : ℝ) < (2 * (n : ℝ)) ^ ((1 : ℝ) / 7) ∨
      (IsExactDivisor (thirdGreatestPrimeFactor n ^ 2) n ∧
        IsExactDivisor (n.secondGreatestPrimeFactor ^ 2) n ∧
        IsExactDivisor n.greatestPrimeFactor n) := by
  obtain ⟨ha_mem, hb_mem, hc_mem, ha_pr, hb_pr, hc_pr, _, _, _, _, hab, hbc, _, _, _⟩ :=
    top_three_primes_of_odd_perfect hp ho
  set a := thirdGreatestPrimeFactor n
  set b := n.secondGreatestPrimeFactor
  set c := n.greatestPrimeFactor
  have hlt_of_fourth : a ^ 4 ∣ n ∨ b ^ 4 ∣ n ∨ c ^ 4 ∣ n →
      (a : ℝ) < (2 * (n : ℝ)) ^ ((1 : ℝ) / 7) := by
    intro h4
    have h1 := thirdPrime_lt_rpow_one_seventh_of_fourth_pow_dvd hp ho h4
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hp.2
    have h2 : (n : ℝ) ^ ((1 : ℝ) / 7) < (2 * (n : ℝ)) ^ ((1 : ℝ) / 7) :=
      Real.rpow_lt_rpow hn_pos.le (by linarith) (by norm_num)
    exact h1.trans h2
  rcases odd_perfect_prime_exponent_cases hp ho ha_mem with ha1 | ha2 | ha4
  · rcases odd_perfect_prime_exponent_cases hp ho hb_mem with hb1 | hb2 | hb4
    · exact absurd hb1 fun hb1 ↦ not_both_exact_prime hp ho ha_pr hb_pr hab.ne ha1 hb1
    · rcases odd_perfect_prime_exponent_cases hp ho hc_mem with hc1 | hc2 | hc4
      · exact absurd hc1 fun hc1 ↦
          not_both_exact_prime hp ho ha_pr hc_pr (hab.trans hbc).ne ha1 hc1
      · exact Or.inl (thirdPrime_lt_two_mul_rpow_one_seventh_of_one_sq_sq hp ho ha1 hb2 hc2)
      · exact Or.inl (hlt_of_fourth (Or.inr (Or.inr hc4)))
    · exact Or.inl (hlt_of_fourth (Or.inr (Or.inl hb4)))
  · rcases odd_perfect_prime_exponent_cases hp ho hb_mem with hb1 | hb2 | hb4
    · rcases odd_perfect_prime_exponent_cases hp ho hc_mem with hc1 | hc2 | hc4
      · exact absurd hc1 fun hc1 ↦ not_both_exact_prime hp ho hb_pr hc_pr hbc.ne hb1 hc1
      · exact Or.inl (thirdPrime_lt_two_mul_rpow_one_seventh_of_sq_one_sq hp ho ha2 hb1 hc2)
      · exact Or.inl (hlt_of_fourth (Or.inr (Or.inr hc4)))
    · rcases odd_perfect_prime_exponent_cases hp ho hc_mem with hc1 | hc2 | hc4
      · exact Or.inr ⟨ha2, hb2, hc1⟩
      · exact Or.inl (thirdPrime_lt_two_mul_rpow_one_seventh_of_sq_exact_all hp ho ha2 hb2 hc2)
      · exact Or.inl (hlt_of_fourth (Or.inr (Or.inr hc4)))
    · exact Or.inl (hlt_of_fourth (Or.inr (Or.inl hb4)))
  · exact Or.inl (hlt_of_fourth (Or.inl ha4))

/-- Structural restrictions in the residual configuration $a^2 \parallel n$, $b^2 \parallel n$,
$c \parallel n$: either $a < (2n)^{1/7}$, or $c \mid \sigma_1(a^2)$, $b \mid \sigma_1(c)$,
$a^2 \mid \sigma_1(b^2)$, and there exists an additional prime component $d^j \parallel n$
($d \notin \{a, b, c\}$) with $b \mid \sigma_1(d^j)$, $d \mid \sigma_1(a^2)$,
$d^j \nmid \sigma_1(a^2 b^2 c)$, and $d^j < \tfrac{1}{2} a^2$. -/
theorem thirdPrime_sq_sq_one_structure {n : ℕ} (hp : n.Perfect) (ho : Odd n)
    (ha : IsExactDivisor (thirdGreatestPrimeFactor n ^ 2) n)
    (hb : IsExactDivisor (n.secondGreatestPrimeFactor ^ 2) n)
    (hc : IsExactDivisor n.greatestPrimeFactor n) :
    (thirdGreatestPrimeFactor n : ℝ) < (2 * (n : ℝ)) ^ ((1 : ℝ) / 7) ∨
      (n.greatestPrimeFactor ∣ σ 1 (thirdGreatestPrimeFactor n ^ 2) ∧
        n.secondGreatestPrimeFactor ∣ σ 1 n.greatestPrimeFactor ∧
        thirdGreatestPrimeFactor n ^ 2 ∣ σ 1 (n.secondGreatestPrimeFactor ^ 2) ∧
        ∃ d j : ℕ, d.Prime ∧ 1 ≤ j ∧
          d ≠ thirdGreatestPrimeFactor n ∧
          d ≠ n.secondGreatestPrimeFactor ∧
          d ≠ n.greatestPrimeFactor ∧
          IsExactDivisor (d ^ j) n ∧
          n.secondGreatestPrimeFactor ∣ σ 1 (d ^ j) ∧
          d ∣ σ 1 (thirdGreatestPrimeFactor n ^ 2) ∧
          ¬ d ^ j ∣ σ 1 (thirdGreatestPrimeFactor n ^ 2 *
            n.secondGreatestPrimeFactor ^ 2 * n.greatestPrimeFactor) ∧
          (d ^ j : ℝ) < (1 / 2 : ℝ) * (thirdGreatestPrimeFactor n : ℝ) ^ 2) := by
  obtain ⟨_, _, _, ha_pr, hb_pr, hc_pr, ha_odd, hb_odd, hc_odd, ha_pos, hb_pos, hc_pos, _,
    hab, hbc, hca, hcop_ab, hcop_ac, hcop_bc, hn0⟩ := top_three_primes_setup hp ho
  set a := thirdGreatestPrimeFactor n; set b := n.secondGreatestPrimeFactor
  set c := n.greatestPrimeFactor
  have hfa : n.factorization a = 2 :=
    factorization_eq_of_isExactDivisor_prime_pow ha_pr (by decide) hn0 ha
  have hfb : n.factorization b = 2 :=
    factorization_eq_of_isExactDivisor_prime_pow hb_pr (by decide) hn0 hb
  have hfc : n.factorization c = 1 := factorization_eq_one_of_isExactDivisor_prime hc_pr hn0 hc
  have hc4 : c % 4 = 1 := special_prime_mod_four hp ho hc_pr hc
  have hna_sa : ¬ a ∣ σ 1 (a ^ 2) := not_dvd_sigma_one_prime_sq_self ha_pr
  have hnb_sb : ¬ b ∣ σ 1 (b ^ 2) := not_dvd_sigma_one_prime_sq_self hb_pr
  have hnc_sc : ¬ c ∣ σ 1 c := not_dvd_sigma_one_prime_self hc_pr
  have hnbc_sa : ¬ b * c ∣ σ 1 (a ^ 2) :=
    not_mul_dvd_sigma_one_sq_of_lt_of_le ha_pr ha_odd hb_pr hb_odd hab hbc.le
  have hnb2_sa : ¬ b ^ 2 ∣ σ 1 (a ^ 2) := by
    rw [sq]; exact not_mul_dvd_sigma_one_sq_of_lt_of_le ha_pr ha_odd hb_pr hb_odd hab le_rfl
  have hsa0 : σ 1 (a ^ 2) ≠ 0 := sigma_one_ne_zero (by positivity)
  have hsb0 : σ 1 (b ^ 2) ≠ 0 := sigma_one_ne_zero (by positivity)
  have hsc0 : σ 1 c ≠ 0 := sigma_one_ne_zero hc_pr.ne_zero
  have hlt_a2 : a ^ 2 < σ 1 (a ^ 2) := prime_sq_lt_sigma_one_sq ha_pr
  have hlt_b2 : b ^ 2 < σ 1 (b ^ 2) := prime_sq_lt_sigma_one_sq hb_pr
  have hlt_c : c < σ 1 c := prime_lt_sigma_one hc_pr
  have hcop_a2_b2 : (a ^ 2).Coprime (b ^ 2) := hcop_ab.pow 2 2
  have hcop_a2_c : (a ^ 2).Coprime c := hcop_ac.pow_left 2
  have hcop_a2b2_c : (a ^ 2 * b ^ 2).Coprime c :=
    Nat.coprime_mul_iff_left.mpr ⟨hcop_a2_c, hcop_bc.pow_left 2⟩
  have hDab : IsExactDivisor (a ^ 2 * b ^ 2) n := ha.mul hb hcop_a2_b2
  have hDac : IsExactDivisor (a ^ 2 * c) n := ha.mul hc hcop_a2_c
  have hDabc : IsExactDivisor (a ^ 2 * b ^ 2 * c) n := hDab.mul hc hcop_a2b2_c
  have hsig_ab : σ 1 (a ^ 2 * b ^ 2) = σ 1 (a ^ 2) * σ 1 (b ^ 2) := hcop_a2_b2.sigma_one_mul
  have hsig_ac : σ 1 (a ^ 2 * c) = σ 1 (a ^ 2) * σ 1 c := hcop_a2_c.sigma_one_mul
  have hsig_abc : σ 1 (a ^ 2 * b ^ 2 * c) = σ 1 (a ^ 2) * σ 1 (b ^ 2) * σ 1 c := by
    rw [hcop_a2b2_c.sigma_one_mul, hsig_ab]
  by_cases hb_sa : b ∣ σ 1 (a ^ 2)
  · left; apply cast_lt_two_mul_rpow_one_seventh
    have hnc_sa : ¬ c ∣ σ 1 (a ^ 2) := fun hc_sa ↦
      hnbc_sa (hcop_bc.mul_dvd_of_dvd_of_dvd hb_sa hc_sa)
    by_cases ha_sb : a ∣ σ 1 (b ^ 2)
    · have hna2_sb : ¬ a ^ 2 ∣ σ 1 (b ^ 2) := fun hd ↦ by
        rw [sigma_one_prime_sq_eq hb_pr] at hd
        rw [sigma_one_prime_sq_eq ha_pr] at hb_sa
        exact not_sq_dvd_sigma_two_two ha_pr hb_pr hd hb_sa
      by_cases hc_sb : c ∣ σ 1 (b ^ 2)
      · have hnb_sc : ¬ b ∣ σ 1 c :=
          not_dvd_sigma_prime_of_dvd_sigma_sq hb_pr hc_pr hb_odd hc_odd hc_sb
        have hna_sc : ¬ a ∣ σ 1 c := fun ha_sc ↦ by
          rw [sigma_one_prime_sq_eq hb_pr] at ha_sb hc_sb
          rw [sigma_one_prime_sq_eq ha_pr] at hb_sa
          rw [sigma_one_prime_eq hc_pr] at ha_sc
          exact not_pqr_divisibility ha_pr hb_pr hc_pr
            (hcop_ac.mul_dvd_of_dvd_of_dvd ha_sb hc_sb) hb_sa ha_sc hc4
        have hdvd := mul_pow_two_mul_sigma_dvd_two_mul (D := a ^ 2 * b ^ 2 * c)
          (e₁ := 1) (e₂ := 1) hp hDabc ha_pr hb_pr hab.ne
          (by rw [hsig_abc, factorization_mul (mul_ne_zero hsa0 hsb0) hsc0,
                factorization_mul hsa0 hsb0, Finsupp.add_apply, Finsupp.add_apply,
                factorization_eq_zero_of_not_dvd hna_sa,
                factorization_eq_zero_of_not_dvd hna_sc]
              have := factorization_le_one_of_not_sq_dvd ha_pr hsb0 hna2_sb; omega)
          (by rw [hsig_abc, factorization_mul (mul_ne_zero hsa0 hsb0) hsc0,
                factorization_mul hsa0 hsb0, Finsupp.add_apply, Finsupp.add_apply,
                factorization_eq_zero_of_not_dvd hnb_sb,
                factorization_eq_zero_of_not_dvd hnb_sc]
              have := factorization_le_one_of_not_sq_dvd hb_pr hsa0 hnb2_sa; omega)
        have hle := Nat.le_of_dvd (by omega) hdvd
        rw [pow_one, pow_one, hsig_abc] at hle
        have h1 : a ^ 7 < a * b * (a ^ 2 * b ^ 2 * c) := by
          rw [show a ^ 7 = a * a * (a ^ 2 * a ^ 2 * a) by ring]; gcongr
        have h2 : a * b * (a ^ 2 * b ^ 2 * c) <
            a * b * (σ 1 (a ^ 2) * σ 1 (b ^ 2) * σ 1 c) :=
          Nat.mul_lt_mul_of_pos_left
            (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' hlt_a2 hlt_b2) hlt_c) (by positivity)
        omega
      · have hdvd := mul_pow_three_mul_sigma_dvd_two_mul (D := a ^ 2 * b ^ 2)
          (e₁ := 1) (e₂ := 1) (e₃ := 1) hp hDab ha_pr hb_pr hc_pr hab.ne hca.ne hbc.ne
          (by rw [hsig_ab, factorization_mul hsa0 hsb0, Finsupp.add_apply,
                factorization_eq_zero_of_not_dvd hna_sa]
              have := factorization_le_one_of_not_sq_dvd ha_pr hsb0 hna2_sb; omega)
          (by rw [hsig_ab, factorization_mul hsa0 hsb0, Finsupp.add_apply,
                factorization_eq_zero_of_not_dvd hnb_sb]
              have := factorization_le_one_of_not_sq_dvd hb_pr hsa0 hnb2_sa; omega)
          (by rw [hsig_ab, factorization_mul hsa0 hsb0, Finsupp.add_apply,
                factorization_eq_zero_of_not_dvd hnc_sa,
                factorization_eq_zero_of_not_dvd hc_sb]; omega)
        have hle := Nat.le_of_dvd (by omega) hdvd
        rw [pow_one, pow_one, pow_one, hsig_ab] at hle
        have h1 : a ^ 7 < a * b * c * (a ^ 2 * b ^ 2) := by
          rw [show a ^ 7 = a * a * a * (a ^ 2 * a ^ 2) by ring]; gcongr
        have h2 : a * b * c * (a ^ 2 * b ^ 2) < a * b * c * (σ 1 (a ^ 2) * σ 1 (b ^ 2)) :=
          Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul'' hlt_a2 hlt_b2) (by positivity)
        omega
    · have hdvd := mul_pow_two_mul_sigma_dvd_two_mul (D := a ^ 2 * b ^ 2)
        (e₁ := 2) (e₂ := 1) hp hDab ha_pr hb_pr hab.ne
        (by rw [hsig_ab, factorization_mul hsa0 hsb0, Finsupp.add_apply,
              factorization_eq_zero_of_not_dvd hna_sa,
              factorization_eq_zero_of_not_dvd ha_sb]; omega)
        (by rw [hsig_ab, factorization_mul hsa0 hsb0, Finsupp.add_apply,
              factorization_eq_zero_of_not_dvd hnb_sb]
            have := factorization_le_one_of_not_sq_dvd hb_pr hsa0 hnb2_sa; omega)
      have hle := Nat.le_of_dvd (by omega) hdvd
      rw [pow_one, hsig_ab] at hle
      have h1 : a ^ 7 < a ^ 2 * b * (a ^ 2 * b ^ 2) := by
        rw [show a ^ 7 = a ^ 2 * a * (a ^ 2 * a ^ 2) by ring]; gcongr
      have h2 : a ^ 2 * b * (a ^ 2 * b ^ 2) < a ^ 2 * b * (σ 1 (a ^ 2) * σ 1 (b ^ 2)) :=
        Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul'' hlt_a2 hlt_b2) (by positivity)
      omega
  · by_cases hc_sa : c ∣ σ 1 (a ^ 2)
    · have hna_sc : ¬ a ∣ σ 1 c :=
        not_dvd_sigma_prime_of_dvd_sigma_sq ha_pr hc_pr ha_odd hc_odd hc_sa
      by_cases hb_sc : b ∣ σ 1 c
      · by_cases ha2_sb : a ^ 2 ∣ σ 1 (b ^ 2)
        · have h2_sc : 2 ∣ σ 1 c := by
            rw [sigma_one_prime_eq hc_pr]; exact two_dvd_add_one_of_odd hc_odd
          have hnb2_sc : ¬ b ^ 2 ∣ σ 1 c := by
            intro hb2_sc
            have h2b2_le : 2 * b ^ 2 ≤ σ 1 c :=
              Nat.le_of_dvd (by positivity)
                ((coprime_two_of_odd hb_odd.pow).mul_dvd_of_dvd_of_dvd h2_sc hb2_sc)
            have hc_le : c ≤ σ 1 (a ^ 2) := Nat.le_of_dvd (by positivity) hc_sa
            have ha2_le : a ^ 2 ≤ σ 1 (b ^ 2) := Nat.le_of_dvd (by positivity) ha2_sb
            have hsig_ge : 2 * (a ^ 2 * b ^ 2 * c) ≤ σ 1 (a ^ 2 * b ^ 2 * c) := by
              rw [hsig_abc]
              calc 2 * (a ^ 2 * b ^ 2 * c) = c * a ^ 2 * (2 * b ^ 2) := by ring
                _ ≤ σ 1 (a ^ 2) * σ 1 (b ^ 2) * σ 1 c :=
                  Nat.mul_le_mul (Nat.mul_le_mul hc_le ha2_le) h2b2_le
            have hpf_le : (a ^ 2 * b ^ 2 * c).primeFactors.card ≤ 3 := by
              rw [primeFactors_sq_sq_one_eq ha_pr hb_pr hc_pr]
              exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
                (by simp)))
            have h10 := ten_le_card_primeFactors_of_odd_perfect ho hp
            have hlt_n : a ^ 2 * b ^ 2 * c < n :=
              lt_of_le_of_ne (Nat.le_of_dvd hp.2 hDabc.dvd) (fun hEq ↦ by rw [hEq] at hpf_le; omega)
            have hdef := deficient_iff_sigma_one_lt_two_mul.mp
              (hp.deficient_of_mem_properDivisors (mem_properDivisors.mpr ⟨hDabc.dvd, hlt_n⟩))
            omega
          set M := a ^ 2 * b ^ 2 * c
          set K := n / M
          have hMK : M * K = n := Nat.mul_div_cancel' hDabc.dvd
          have hM0 : M ≠ 0 := by positivity
          have hK0 : K ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hMK; exact hn0 hMK.symm
          have hsig_n : σ 1 M * σ 1 K = 2 * n := by
            rw [← hDabc.coprime.sigma_one_mul, hMK, hp.sigma_one_eq_two_mul]
          have hsigM0 : σ 1 M ≠ 0 := sigma_one_ne_zero hM0
          have hsigK0 : σ 1 K ≠ 0 := sigma_one_ne_zero hK0
          have hfb_sigM : (σ 1 M).factorization b ≤ 1 := by
            rw [hsig_abc, factorization_mul (mul_ne_zero hsa0 hsb0) hsc0,
              factorization_mul hsa0 hsb0, Finsupp.add_apply, Finsupp.add_apply,
              factorization_eq_zero_of_not_dvd hb_sa,
              factorization_eq_zero_of_not_dvd hnb_sb]
            have := factorization_le_one_of_not_sq_dvd hb_pr hsc0 hnb2_sc; omega
          have hb_ne2 : b ≠ 2 := fun h2 ↦ absurd (h2 ▸ hb_odd) (by decide)
          have hfb_2n : (2 * n).factorization b = 2 := by
            rw [factorization_mul (by decide) hn0, Finsupp.add_apply,
              prime_two.factorization, Finsupp.single_eq_of_ne hb_ne2, zero_add, hfb]
          have hfb_sigK : 1 ≤ (σ 1 K).factorization b := by
            rw [← hsig_n, factorization_mul hsigM0 hsigK0, Finsupp.add_apply] at hfb_2n; omega
          have hb_dvd_sigK : b ∣ σ 1 K := (hb_pr.dvd_iff_one_le_factorization hsigK0).mpr hfb_sigK
          rw [sigma_one_eq_prod_primeFactors hK0] at hb_dvd_sigK
          obtain ⟨d, hd_mem, hb_dvd_sd⟩ := exists_mem_dvd_of_prime_dvd_prod hb_pr hb_dvd_sigK
          have hd_pr : d.Prime := prime_of_mem_primeFactors hd_mem
          have hd_pos : 0 < d := hd_pr.pos
          set j := K.factorization d
          have hj1 : 1 ≤ j :=
            Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (support_factorization K ▸ hd_mem))
          have hd_cop_M : M.Coprime d :=
            Nat.Coprime.coprime_dvd_right (dvd_of_mem_primeFactors hd_mem) hDabc.coprime
          have hda : d ≠ a := fun h ↦ by
            have hdM : d ∣ M := by
              rw [h]
              exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self a (by decide)) _) _
            exact hd_pr.not_dvd_one (hd_cop_M ▸ Nat.dvd_gcd hdM dvd_rfl)
          have hdb : d ≠ b := fun h ↦ by
            have hdM : d ∣ M := by
              rw [h]
              exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self b (by decide)) _) _
            exact hd_pr.not_dvd_one (hd_cop_M ▸ Nat.dvd_gcd hdM dvd_rfl)
          have hdc : d ≠ c := fun h ↦ by
            have hdM : d ∣ M := by rw [h]; exact dvd_mul_left c _
            exact hd_pr.not_dvd_one (hd_cop_M ▸ Nat.dvd_gcd hdM dvd_rfl)
          have hfd_M : M.factorization d = 0 :=
            factorization_eq_zero_of_not_dvd fun hdM ↦
              hd_pr.not_dvd_one (hd_cop_M ▸ Nat.dvd_gcd hdM dvd_rfl)
          have hfd_n : n.factorization d = j := by
            rw [← hMK, factorization_mul hM0 hK0, Finsupp.add_apply, hfd_M, zero_add]
          have hdj_ex : IsExactDivisor (d ^ j) n :=
            (isExactDivisor_prime_pow_iff_factorization_eq hd_pr (by omega) hn0).mpr hfd_n
          have hd_odd : Odd d := ho.of_dvd_nat (dvd_trans (dvd_pow_self d (by omega)) hdj_ex.dvd)
          by_cases hd_sa : d ∣ σ 1 (a ^ 2)
          · have hndj_sigM : ¬ d ^ j ∣ σ 1 M := by
              intro hdj_dvd
              set L := M * d ^ j
              have hcop_M_dj : M.Coprime (d ^ j) := hd_cop_M.pow_right j
              have hL_dvd : L ∣ n := hcop_M_dj.mul_dvd_of_dvd_of_dvd hDabc.dvd hdj_ex.dvd
              have hsig_L : σ 1 L = σ 1 M * σ 1 (d ^ j) := hcop_M_dj.sigma_one_mul
              have h2_sigM : 2 ∣ σ 1 M := by
                rw [hsig_abc]; exact dvd_mul_of_dvd_right h2_sc _
              have ha2_sigM : a ^ 2 ∣ σ 1 M := by
                rw [hsig_abc]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ha2_sb _) _
              have hb_sigM : b ∣ σ 1 M := by
                rw [hsig_abc]; exact dvd_mul_of_dvd_right hb_sc _
              have hc_sigM : c ∣ σ 1 M := by
                rw [hsig_abc]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hc_sa _) _
              have hcop_a2_b : (a ^ 2).Coprime b := hcop_ab.pow_left 2
              have hcop_a2b_c : (a ^ 2 * b).Coprime c :=
                Nat.coprime_mul_iff_left.mpr ⟨hcop_a2_c, hcop_bc⟩
              have hcop_2_a2bc : (2 : ℕ).Coprime (a ^ 2 * b * c) :=
                coprime_two_of_odd ((ha_odd.pow.mul hb_odd).mul hc_odd)
              have hcop_2a2bc_dj : (2 * (a ^ 2 * b * c)).Coprime (d ^ j) := by
                refine Nat.coprime_mul_iff_left.mpr ⟨coprime_two_of_odd hd_odd.pow, ?_⟩
                refine Nat.Coprime.coprime_dvd_left ?_ hcop_M_dj
                exact mul_dvd_mul (mul_dvd_mul dvd_rfl (dvd_pow_self b (by decide))) dvd_rfl
              have hprod_dvd : 2 * (a ^ 2 * b * c) * d ^ j ∣ σ 1 M :=
                hcop_2a2bc_dj.mul_dvd_of_dvd_of_dvd
                  (hcop_2_a2bc.mul_dvd_of_dvd_of_dvd h2_sigM
                    (hcop_a2b_c.mul_dvd_of_dvd_of_dvd
                      (hcop_a2_b.mul_dvd_of_dvd_of_dvd ha2_sigM hb_sigM) hc_sigM))
                  hdj_dvd
              have h2L_dvd : 2 * L ∣ σ 1 L := by
                rw [hsig_L, show 2 * L = 2 * (a ^ 2 * b * c) * d ^ j * b by dsimp [L, M]; ring]
                exact mul_dvd_mul hprod_dvd hb_dvd_sd
              have h2L_le : 2 * L ≤ σ 1 L :=
                Nat.le_of_dvd (ArithmeticFunction.sigma_pos 1 L (by positivity)) h2L_dvd
              have hL_card : L.primeFactors.card ≤ 4 := by
                dsimp [L]
                rw [primeFactors_mul hM0 (by positivity),
                  primeFactors_sq_sq_one_eq ha_pr hb_pr hc_pr,
                  primeFactors_prime_pow (by omega) hd_pr]
                have h3 : ({a, b, c} : Finset ℕ).card ≤ 3 :=
                  (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
                    (by simp)))
                exact (Finset.card_union_le _ _).trans (by simp; omega)
              have h10 := ten_le_card_primeFactors_of_odd_perfect ho hp
              have hL_lt : L < n :=
                lt_of_le_of_ne (Nat.le_of_dvd hp.2 hL_dvd) (fun hEq ↦ by rw [hEq] at hL_card; omega)
              have hdef := deficient_iff_sigma_one_lt_two_mul.mp
                (hp.deficient_of_mem_properDivisors (mem_properDivisors.mpr ⟨hL_dvd, hL_lt⟩))
              omega
            by_cases hdj_lt : 2 * d ^ j < a ^ 2
            · right
              refine ⟨hc_sa, hb_sc, ha2_sb, d, j, hd_pr, hj1, hda, hdb, hdc, hdj_ex,
                hb_dvd_sd, hd_sa, hndj_sigM, ?_⟩
              have hcast : (2 : ℝ) * (d ^ j : ℝ) < (a : ℝ) ^ 2 := by exact_mod_cast hdj_lt
              linarith
            · left; apply cast_lt_two_mul_rpow_one_seventh
              have hL_dvd : M * d ^ j ∣ n :=
                (hd_cop_M.pow_right j).mul_dvd_of_dvd_of_dvd hDabc.dvd hdj_ex.dvd
              have hL_le : M * d ^ j ≤ n := Nat.le_of_dvd hp.2 hL_dvd
              have h1 : a ^ 7 < a ^ 2 * M := by
                rw [show a ^ 7 = a ^ 2 * (a ^ 2 * a ^ 2 * a) by ring]; dsimp [M]; gcongr
              have h2 : a ^ 2 * M ≤ 2 * d ^ j * M := Nat.mul_le_mul_right M (by omega)
              have h3 : 2 * d ^ j * M = 2 * (M * d ^ j) := by ring
              omega
          · left; apply cast_lt_two_mul_rpow_one_seventh
            have hb_lt_2dj : b < 2 * d ^ j := by
              have hb_le : b ≤ σ 1 (d ^ j) := Nat.le_of_dvd (by positivity) hb_dvd_sd
              have hsig_lt := two_mul_sigma_one_prime_pow_lt_three_mul hd_pr hd_odd j
              omega
            have hdvd := mul_pow_three_mul_sigma_dvd (D := a ^ 2)
              (e₁ := 2) (e₂ := 2) (e₃ := j) hp ha (odd_sigma_one_prime_sq ha_pr ha_odd)
              ha_pr hb_pr hd_pr ha_odd hb_odd hd_odd hab.ne hda.symm hdb.symm
              (by rw [factorization_eq_zero_of_not_dvd hna_sa]; omega)
              (by rw [factorization_eq_zero_of_not_dvd hb_sa]; omega)
              (by rw [factorization_eq_zero_of_not_dvd hd_sa]; omega)
            have hle := Nat.le_of_dvd hp.2 hdvd
            have h1 : a ^ 7 < a ^ 4 * b ^ 2 * b := by
              rw [show a ^ 7 = a ^ 4 * a ^ 2 * a by ring]; gcongr
            have h2 : a ^ 4 * b ^ 2 * b < a ^ 4 * b ^ 2 * (2 * d ^ j) :=
              Nat.mul_lt_mul_of_pos_left hb_lt_2dj (by positivity)
            have h3 : a ^ 4 * b ^ 2 * (2 * d ^ j) = 2 * (a ^ 2 * b ^ 2 * d ^ j * a ^ 2) := by ring
            have h4 : 2 * (a ^ 2 * b ^ 2 * d ^ j * a ^ 2) <
                2 * (a ^ 2 * b ^ 2 * d ^ j * σ 1 (a ^ 2)) :=
              Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hlt_a2 (by positivity))
                (by decide)
            omega
        · left; apply cast_lt_two_mul_rpow_one_seventh
          have hdvd := mul_pow_two_mul_sigma_dvd_two_mul (D := a ^ 2 * b ^ 2)
            (e₁ := 1) (e₂ := 2) hp hDab ha_pr hb_pr hab.ne
            (by rw [hsig_ab, factorization_mul hsa0 hsb0, Finsupp.add_apply,
                  factorization_eq_zero_of_not_dvd hna_sa]
                have := factorization_le_one_of_not_sq_dvd ha_pr hsb0 ha2_sb; omega)
            (by rw [hsig_ab, factorization_mul hsa0 hsb0, Finsupp.add_apply,
                  factorization_eq_zero_of_not_dvd hb_sa,
                  factorization_eq_zero_of_not_dvd hnb_sb]; omega)
          have hle := Nat.le_of_dvd (by omega) hdvd
          rw [pow_one, hsig_ab] at hle
          have h1 : a ^ 7 < a * b ^ 2 * (a ^ 2 * b ^ 2) := by
            rw [show a ^ 7 = a * a ^ 2 * (a ^ 2 * a ^ 2) by ring]; gcongr
          have h2 : a * b ^ 2 * (a ^ 2 * b ^ 2) < a * b ^ 2 * (σ 1 (a ^ 2) * σ 1 (b ^ 2)) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul'' hlt_a2 hlt_b2) (by positivity)
          omega
      · left; apply cast_lt_two_mul_rpow_one_seventh
        have hdvd := mul_pow_two_mul_sigma_dvd_two_mul (D := a ^ 2 * c)
          (e₁ := 2) (e₂ := 2) hp hDac ha_pr hb_pr hab.ne
          (by rw [hsig_ac, factorization_mul hsa0 hsc0, Finsupp.add_apply,
                factorization_eq_zero_of_not_dvd hna_sa,
                factorization_eq_zero_of_not_dvd hna_sc]; omega)
          (by rw [hsig_ac, factorization_mul hsa0 hsc0, Finsupp.add_apply,
                factorization_eq_zero_of_not_dvd hb_sa,
                factorization_eq_zero_of_not_dvd hb_sc]; omega)
        have hle := Nat.le_of_dvd (by omega) hdvd
        rw [hsig_ac] at hle
        have h1 : a ^ 7 < a ^ 2 * b ^ 2 * (a ^ 2 * c) := by
          rw [show a ^ 7 = a ^ 2 * a ^ 2 * (a ^ 2 * a) by ring]; gcongr
        have h2 : a ^ 2 * b ^ 2 * (a ^ 2 * c) < a ^ 2 * b ^ 2 * (σ 1 (a ^ 2) * σ 1 c) :=
          Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul'' hlt_a2 hlt_c) (by positivity)
        omega
    · left; apply cast_lt_two_mul_rpow_one_seventh
      have hdvd := mul_pow_three_mul_sigma_dvd_two_mul (D := a ^ 2)
        (e₁ := 2) (e₂ := 2) (e₃ := 1) hp ha ha_pr hb_pr hc_pr hab.ne hca.ne hbc.ne
        (by rw [factorization_eq_zero_of_not_dvd hna_sa]; omega)
        (by rw [factorization_eq_zero_of_not_dvd hb_sa]; omega)
        (by rw [factorization_eq_zero_of_not_dvd hc_sa]; omega)
      have hle := Nat.le_of_dvd (by omega) hdvd
      rw [pow_one] at hle
      have h1 : a ^ 7 < a ^ 2 * b ^ 2 * c * a ^ 2 := by
        rw [show a ^ 7 = a ^ 2 * a ^ 2 * a * a ^ 2 by ring]; gcongr
      have h2 : a ^ 2 * b ^ 2 * c * a ^ 2 < a ^ 2 * b ^ 2 * c * σ 1 (a ^ 2) :=
        Nat.mul_lt_mul_of_pos_left hlt_a2 (by positivity)
      omega

end ThirdPrimeBounds

end Papers.arxiv_1908_09420

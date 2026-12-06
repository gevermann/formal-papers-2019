module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sean Bibby, Pieter Vyncke, Joshua Zelinsky, "On the third largest prime divisor of an odd perfect
number", arXiv:1908.09420 (v3), https://arxiv.org/abs/1908.09420. Original paper copyright (c)
2019 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1908_09420.Defs

import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.ArithmeticFunction.Sigma.Basic

/-!
# Structural Lemmas on $\sigma_{m,n}$ Pairs and Quasisolutions (`arXiv:1908.09420`)

Formalization of the Introduction lemmas on $\sigma_{1,2}$, $\sigma_{2,2}$, and $\sigma_{4,1}$
pairs and quasisolutions from Sean Bibby, Pieter Vyncke, and Joshua Zelinsky, *On the third
largest prime divisor of an odd perfect number* (`arXiv:1908.09420v3`, `main.tex`). All results
are proved under standard Lean axioms.

## Main declarations

- **$\sigma_{1,2}$ exclusion**: `odd_dvd_add_one_and_dvd_sq_add_add_one`,
  `not_isSigmaPair_one_two_of_odd`, `not_isSigmaPair_two_one_of_odd`, `isSigmaPair_one_two_iff`.
- **Quasisolutions and $t_n$**: `isQuasisolution_iff_exists_quasisolutionSeq`,
  `isQuasisolution_iff_equation`, `quasisolutionSeq_bounds`, `quasisolutionSeq_mod_three`,
  `quasisolutionSeq_mod_four`, `quasisolutionSeq_mod_five`,
  `sigma_two_two_mod_four_counterexample`, `isSigmaPair_two_two_mod_four`,
  `isSigmaPair_two_two_mod_four_or_three_thirteen`.
- **$\sigma_{2,2}$ structure**: `not_sq_dvd_sigma_two_two`, `not_pqr_divisibility`,
  `linked_sigma_two_two_pairs`, `linked_sigma_two_two_pairs_finset`.
- **$\gcd(p^2 + p + 1, q^2 + q + 1)$ classification and witnesses (Lemma 10)**:
  `sigma_two_two_gcd_eq_twentyOne`, `quasisolution_gcd_eq_seven`,
  `gcd_sq_add_add_one_dvd_twentyOne_of_quasisolution`, `gcd_sq_add_add_one_of_sigma_two_two`.
- **$\sigma_{4,1}$ divisibility**: `not_sq_dvd_add_one_of_dvd_sigma_pow_four`.

## Source correspondence

- `main.tex`, Introduction (lines 103–235): Lemmas 4, 5, 6, 7, 8, 10, and 11, plus the modular
  periodicities on lines 135–137.

## Formalization notes

- For Lemma 10 (`main.tex` lines 204–205) and the remark on line 216 (which in
  `arXiv:1908.09420v3` state $\gcd = 3 \cdot 7^m$ and $\gcd \mid 3 \cdot 7^m$), we prove the
  strengthening $m \in \{0, 1\}$ (`gcd_sq_add_add_one_dvd_twentyOne_of_quasisolution`,
  `gcd_sq_add_add_one_of_sigma_two_two`) and provide concrete $m = 1$ witnesses
  (`sigma_two_two_gcd_eq_twentyOne`, `quasisolution_gcd_eq_seven`).
- For the remark on line 106 (following Lemma 4), `isSigmaPair_one_two_iff` notes the unique even
  prime $\sigma_{1,2}$ pair $(7, 2)$ while `not_isSigmaPair_one_two_of_odd` rules out odd pairs.
- For the remark on line 135 claiming every $\sigma_{2,2}$ pair satisfies
  $p \equiv q \equiv 1 \pmod 4$, the pair $(3, 13)$ (and $(13, 3)$) has $3 \equiv 3 \pmod 4$
  (`sigma_two_two_mod_four_counterexample`, `isSigmaPair_two_two_mod_four_or_three_thirteen`).
- See `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1908_09420

open Finset Nat
open scoped ArithmeticFunction.sigma

section LocalHelpers

private lemma odd_sq_add_add_one (n : ℕ) : Odd (n ^ 2 + n + 1) := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨2 * k ^ 2 + k, by ring⟩
  · exact ⟨2 * k ^ 2 + 3 * k + 1, by ring⟩

private lemma not_dvd_sq_add_add_one_of_mod {m : ℕ} (hm : 0 < m)
    (h : ∀ r < m, (r ^ 2 + r + 1) % m ≠ 0) (n : ℕ) : ¬ m ∣ n ^ 2 + n + 1 := fun hd ↦
  h (n % m) (Nat.mod_lt n hm)
    (by simpa [Nat.add_mod, Nat.mul_mod, sq] using Nat.mod_eq_zero_of_dvd hd)

private lemma not_nine_dvd_sq_add_add_one (n : ℕ) : ¬ 9 ∣ n ^ 2 + n + 1 :=
  not_dvd_sq_add_add_one_of_mod (by decide) (by decide) n

private lemma not_five_dvd_sq_add_add_one (n : ℕ) : ¬ 5 ∣ n ^ 2 + n + 1 :=
  not_dvd_sq_add_add_one_of_mod (by decide) (by decide) n

private lemma even_ge_two_of_odd_mul {a b c : ℕ} (ha : Odd a) (hb : Odd b) (h : b + 1 = a * c) :
    Even c ∧ 2 ≤ c := by
  have hc : Even c := (Nat.even_mul.mp (h ▸ hb.add_one)).resolve_left (Nat.not_even_iff_odd.mpr ha)
  have hc0 : c ≠ 0 := by intro h0; rw [h0, mul_zero] at h; omega
  exact ⟨hc, by rcases hc with ⟨k, rfl⟩; omega⟩

private lemma prime_dvd_sq_add_add_one_mod_three {r q : ℕ} (hr : r.Prime)
    (hdvd : r ∣ q ^ 2 + q + 1) : r = 3 ∨ r % 3 = 1 := by
  have : Fact r.Prime := ⟨hr⟩
  have h0' : (q : ZMod r) ^ 2 + (q : ZMod r) + 1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff (q ^ 2 + q + 1) r).mpr hdvd
  by_cases hq1 : (q : ZMod r) = 1
  · left
    rw [hq1] at h0'
    have h3 : ((3 : ℕ) : ZMod r) = 0 := by norm_num at h0'; exact_mod_cast h0'
    exact (Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp
      ((ZMod.natCast_eq_zero_iff 3 r).mp h3)
  · right
    have hq0 : (q : ZMod r) ≠ 0 := fun h0 ↦ by rw [h0] at h0'; norm_num at h0'
    let u : (ZMod r)ˣ := Units.mk0 (q : ZMod r) hq0
    have hu3 : u ^ 3 = 1 := by
      ext; simp only [Units.val_pow_eq_pow_val, Units.val_one, u, Units.val_mk0]
      linear_combination ((q : ZMod r) - 1) * h0'
    have hu1 : u ≠ 1 := fun h ↦ hq1 (by simpa [u] using congrArg Units.val h)
    have hord : orderOf u = 3 :=
      ((Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one hu3)).resolve_left
        (fun h1 ↦ hu1 (orderOf_eq_one_iff.mp h1))
    have hdvd_card : 3 ∣ Fintype.card (ZMod r)ˣ := hord ▸ orderOf_dvd_card
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hr] at hdvd_card
    have := hr.two_le; omega

private lemma quasisolutionSeq_strictMono {m n : ℕ} (hm : 2 ≤ m) (hmn : m < n) :
    quasisolutionSeq m < quasisolutionSeq n := by
  have hstep : ∀ k, 2 ≤ k → quasisolutionSeq k < quasisolutionSeq (k + 1) := by
    intro k hk
    induction k with
    | zero => omega
    | succ j ih =>
      rcases eq_or_ne j 1 with rfl | hj
      · simp
      · have hlt := ih (by omega)
        have hlin := quasisolutionSeq_linear_rec (n := j) (by omega)
        have hpos := quasisolutionSeq_pos (n := j) (by omega)
        rw [show j + 1 + 1 = j + 2 from rfl]; omega
  have hle : m + 1 ≤ n := hmn
  induction hle with
  | refl => exact hstep m hm
  | @step k hk ih => exact (ih hk).trans (hstep k (by omega))

private lemma quasisolutionSeq_monotone {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    quasisolutionSeq m ≤ quasisolutionSeq n := by
  rcases eq_or_lt_of_le hmn with rfl | hlt
  · exact le_rfl
  · rcases eq_or_ne m 1 with rfl | hm2
    · rcases eq_or_ne n 2 with rfl | hn3
      · simp
      · exact le_of_lt (by
          simpa [quasisolutionSeq_one, quasisolutionSeq_two] using
            quasisolutionSeq_strictMono (m := 2) (n := n) le_rfl (by omega))
    · exact le_of_lt (quasisolutionSeq_strictMono (by omega) hlt)

private lemma eq_one_of_coprime_self {n : ℕ} (h : n.Coprime n) : n = 1 := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_self] at h; exact h

end LocalHelpers

section SigmaOneTwo

/-- If $p$ and $q$ are positive odd integers with $q \mid p^2 + p + 1$ and $p \mid q + 1$, then
$(p, q) = (1, 1)$ or $(p, q) = (1, 3)$. -/
theorem odd_dvd_add_one_and_dvd_sq_add_add_one {p q : ℕ} (hp_pos : 0 < p) (hq_pos : 0 < q)
    (hpo : Odd p) (hqo : Odd q) (hq : q ∣ p ^ 2 + p + 1) (hp : p ∣ q + 1) :
    (p = 1 ∧ q = 1) ∨ (p = 1 ∧ q = 3) := by
  rcases eq_or_ne p 1 with rfl | hp1
  · have hle : q ≤ 3 := Nat.le_of_dvd (by decide) (by simpa using hq)
    rcases hqo with ⟨k, rfl⟩; omega
  · exfalso
    have hp3 : 3 ≤ p := by rcases hpo with ⟨k, rfl⟩; omega
    obtain ⟨a, ha⟩ := hp; obtain ⟨b, hb⟩ := hq
    have ha2 : 2 ≤ a := (even_ge_two_of_odd_mul hpo hqo ha).2
    have hb_odd : Odd b := (hb ▸ odd_sq_add_add_one p).of_dvd_nat (dvd_mul_left b q)
    have hp_dvd_b1 : p ∣ b + 1 := by
      have hd1 : p ∣ p ^ 2 + p + (b + 1) :=
        (show b * (q + 1) = p ^ 2 + p + (b + 1) by linarith) ▸ dvd_mul_of_dvd_right ⟨a, ha⟩ b
      exact (Nat.dvd_add_right ⟨p + 1, by ring⟩).mp hd1
    obtain ⟨c, hc⟩ := hp_dvd_b1
    have hc2 : 2 ≤ c := (even_ge_two_of_odd_mul hpo hb_odd hc).2
    have hq_z : (2 * (p : ℤ) - 1) ≤ (q : ℤ) := by have : 2 * p ≤ q + 1 := by { nlinarith }; omega
    have hb_z : (2 * (p : ℤ) - 1) ≤ (b : ℤ) := by have : 2 * p ≤ b + 1 := by { nlinarith }; omega
    have hprod_z : (q : ℤ) * (b : ℤ) = (p : ℤ) ^ 2 + (p : ℤ) + 1 := by exact_mod_cast hb.symm
    have hp3_z : (3 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp3
    nlinarith

/-- There is no $\sigma_{1,2}$ pair of odd primes. -/
theorem not_isSigmaPair_one_two_of_odd {p q : ℕ} (hpo : Odd p) (hqo : Odd q) :
    ¬ IsSigmaPair 1 2 p q := by
  intro h
  obtain ⟨hp, hq, h1, h2⟩ := (isSigmaPair_iff 1 2 p q).mp h
  rw [pow_one, sigma_one_prime_eq hp] at h1
  rw [sigma_one_prime_sq_eq hq] at h2
  rcases odd_dvd_add_one_and_dvd_sq_add_add_one hq.pos hp.pos hqo hpo h2 h1 with
    ⟨hq1, _⟩ | ⟨hq1, _⟩ <;> exact hq.ne_one hq1

/-- There is no $\sigma_{2,1}$ pair of odd primes. -/
theorem not_isSigmaPair_two_one_of_odd {p q : ℕ} (hpo : Odd p) (hqo : Odd q) :
    ¬ IsSigmaPair 2 1 p q := fun h ↦ not_isSigmaPair_one_two_of_odd hqo hpo h.symm

/-- Complete classification of $\sigma_{1,2}$ pairs over all primes: $(7, 2)$ is the unique
solution (note $q = 2$ is even). -/
theorem isSigmaPair_one_two_iff (p q : ℕ) :
    IsSigmaPair 1 2 p q ↔ p = 7 ∧ q = 2 := by
  constructor
  · intro h
    obtain ⟨hp, hq, h1, h2⟩ := (isSigmaPair_iff 1 2 p q).mp h
    rw [pow_one, sigma_one_prime_eq hp] at h1
    rw [sigma_one_prime_sq_eq hq] at h2
    have hpo : Odd p := (odd_sq_add_add_one q).of_dvd_nat h2
    rcases hq.eq_two_or_odd with rfl | hqodd
    · exact ⟨(Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (by simpa using h2), rfl⟩
    · exact absurd h (not_isSigmaPair_one_two_of_odd hpo (Nat.odd_iff.mpr hqodd))
  · rintro ⟨rfl, rfl⟩
    rw [isSigmaPair_iff, pow_one, sigma_one_prime_eq (by decide),
      sigma_one_prime_sq_eq Nat.prime_two]
    exact ⟨by decide, Nat.prime_two, by decide, by decide⟩

end SigmaOneTwo

section Quasisolutions

private lemma isQuasisolution_coprime {p q : ℕ} (h : IsQuasisolution p q) : p.Coprime q := by
  obtain ⟨_, _, _, hqp⟩ := (isQuasisolution_iff p q).mp h
  rw [Nat.coprime_iff_gcd_eq_one]
  exact Nat.eq_one_of_dvd_one
    ((Nat.dvd_add_right (dvd_add (dvd_pow (Nat.gcd_dvd_left p q) (by decide))
      (Nat.gcd_dvd_left p q))).mp ((Nat.gcd_dvd_right p q).trans hqp))

private lemma isQuasisolution_odd {p q : ℕ} (h : IsQuasisolution p q) : Odd p ∧ Odd q := by
  obtain ⟨_, _, hpq, hqp⟩ := (isQuasisolution_iff p q).mp h
  exact ⟨(odd_sq_add_add_one q).of_dvd_nat hpq, (odd_sq_add_add_one p).of_dvd_nat hqp⟩

private lemma isQuasisolution_exists_seq_aux :
    ∀ s p q : ℕ, p + q ≤ s → IsQuasisolution p q →
      ∃ n, 1 ≤ n ∧
        ((p = quasisolutionSeq n ∧ q = quasisolutionSeq (n + 1)) ∨
          (p = quasisolutionSeq (n + 1) ∧ q = quasisolutionSeq n)) := by
  intro s
  induction s with
  | zero =>
    intro p q hs h
    obtain ⟨hp, _, _, _⟩ := (isQuasisolution_iff p q).mp h; omega
  | succ s ih =>
    intro p q hs h
    suffices hle : ∀ x y : ℕ, x + y ≤ s + 1 → x ≤ y → IsQuasisolution x y →
        ∃ n, 1 ≤ n ∧ x = quasisolutionSeq n ∧ y = quasisolutionSeq (n + 1) by
      rcases le_total p q with hpq | hqp
      · obtain ⟨n, hn, hp, hq⟩ := hle p q hs hpq h; exact ⟨n, hn, Or.inl ⟨hp, hq⟩⟩
      · obtain ⟨n, hn, hq, hp⟩ := hle q p (by omega) hqp h.symm; exact ⟨n, hn, Or.inr ⟨hp, hq⟩⟩
    intro x y hxy_le hxy hqxy
    obtain ⟨hx_pos, _, hxd, hyd⟩ := (isQuasisolution_iff x y).mp hqxy
    have hcop := isQuasisolution_coprime hqxy
    have ⟨hxodd, hyodd⟩ := isQuasisolution_odd hqxy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · have hx1 : x = 1 := eq_one_of_coprime_self hcop
      subst hx1
      exact ⟨1, le_rfl, quasisolutionSeq_one.symm, quasisolutionSeq_two.symm⟩
    · rcases eq_or_ne x 1 with rfl | hx1
      · have hyle : y ≤ 3 := Nat.le_of_dvd (by decide) (by simpa using hyd)
        rcases hyodd with ⟨k, rfl⟩
        exact ⟨2, by omega, quasisolutionSeq_two.symm, by rw [quasisolutionSeq_three]; omega⟩
      · have hx3 : 3 ≤ x := by rcases hxodd with ⟨k, rfl⟩; omega
        have hy_ge : x + 2 ≤ y := by
          rcases hxodd with ⟨a, rfl⟩; rcases hyodd with ⟨b, rfl⟩; omega
        set r := (x ^ 2 + x + 1) / y
        have hry : r * y = x ^ 2 + x + 1 := Nat.div_mul_cancel hyd
        have hr_pos : 0 < r := by
          by_contra! hr0; rw [Nat.le_zero.mp hr0, zero_mul] at hry; omega
        have hx_dvd_r : x ∣ r ^ 2 + r + 1 := by
          have hid : y ^ 2 * (r ^ 2 + r + 1) =
              x * (x ^ 3 + 2 * x ^ 2 + 3 * x + 2 + y * x + y) + (y ^ 2 + y + 1) := by
            have h1 : (r * y) ^ 2 = (x ^ 2 + x + 1) ^ 2 := by rw [hry]
            have h2 : y * (r * y) = y * (x ^ 2 + x + 1) := by rw [hry]
            nlinarith
          exact (hcop.pow_right 2).dvd_of_dvd_mul_left
            (hid ▸ dvd_add (dvd_mul_right x _) hxd)
        have hqr : IsQuasisolution r x :=
          (isQuasisolution_iff r x).mpr ⟨hr_pos, hx_pos, ⟨y, hry.symm⟩, hx_dvd_r⟩
        have hr_lt_x : r < x := lt_of_le_of_ne (by nlinarith) fun hrx ↦ by
          have := eq_one_of_coprime_self (hrx ▸ isQuasisolution_coprime hqr); omega
        obtain ⟨n, hn, hcase⟩ := ih r x (by omega) hqr
        rcases hcase with ⟨hrn, hxn⟩ | ⟨hrn, hxn⟩
        · refine ⟨n + 1, by omega, hxn, ?_⟩
          have hmul := quasisolutionSeq_mul_eq hn
          rw [← hrn, ← hxn] at hmul
          exact Nat.eq_of_mul_eq_mul_left hr_pos (by rw [hry, hmul])
        · have hmono := quasisolutionSeq_monotone hn (by omega : n ≤ n + 1)
          omega

/-- Complete sequence classification of quasisolutions: $(p, q)$ is a quasisolution if and only
if it is a consecutive pair (in either order) of the sequence $t_n$. -/
theorem isQuasisolution_iff_exists_quasisolutionSeq (p q : ℕ) :
    IsQuasisolution p q ↔
      ∃ n, 1 ≤ n ∧
        ((p = quasisolutionSeq n ∧ q = quasisolutionSeq (n + 1)) ∨
          (p = quasisolutionSeq (n + 1) ∧ q = quasisolutionSeq n)) := by
  constructor
  · exact isQuasisolution_exists_seq_aux (p + q) p q le_rfl
  · rintro ⟨n, hn, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact quasisolutionSeq_isQuasisolution hn
    · exact (quasisolutionSeq_isQuasisolution hn).symm

/-- Equation characterization of quasisolutions: for positive integers $p, q$, $(p, q)$ is a
quasisolution if and only if $5 p q = p^2 + q^2 + p + q + 1$. -/
theorem isQuasisolution_iff_equation {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    IsQuasisolution p q ↔ 5 * p * q = p ^ 2 + q ^ 2 + p + q + 1 := by
  constructor
  · intro h
    obtain ⟨n, hn, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ :=
      (isQuasisolution_iff_exists_quasisolutionSeq p q).mp h <;>
    · have hmul := quasisolutionSeq_mul_eq hn
      have hlin := quasisolutionSeq_linear_rec hn
      nlinarith
  · intro heq
    have heq_z : 5 * (p : ℤ) * (q : ℤ) =
        (p : ℤ) ^ 2 + (q : ℤ) ^ 2 + (p : ℤ) + (q : ℤ) + 1 := by exact_mod_cast heq
    rw [isQuasisolution_iff]
    refine ⟨hp, hq, Int.natCast_dvd_natCast.mp ⟨5 * (q : ℤ) - (p : ℤ) - 1, ?_⟩,
      Int.natCast_dvd_natCast.mp ⟨5 * (p : ℤ) - (q : ℤ) - 1, ?_⟩⟩ <;>
      (push_cast; linarith)

/-- Growth bounds $4 t_n < t_{n+1} < 5 t_n$ for all $n \ge 4$ (i.e. $n > 3$). -/
theorem quasisolutionSeq_bounds {n : ℕ} (hn : 4 ≤ n) :
    4 * quasisolutionSeq n < quasisolutionSeq (n + 1) ∧
      quasisolutionSeq (n + 1) < 5 * quasisolutionSeq n := by
  have haux : ∀ k, 3 ≤ k →
      4 * quasisolutionSeq k < quasisolutionSeq (k + 1) ∧
        quasisolutionSeq (k + 1) < 5 * quasisolutionSeq k := by
    intro k hk
    induction k with
    | zero => omega
    | succ j ih =>
      rcases eq_or_ne j 2 with rfl | hj
      · simp
      · obtain ⟨hlo, hhi⟩ := ih (by omega)
        have hlin := quasisolutionSeq_linear_rec (n := j) (by omega)
        have hpos := quasisolutionSeq_pos (n := j) (by omega)
        rw [show j + 1 + 1 = j + 2 from rfl]; omega
  exact haux n (by omega)

private lemma quasisolutionSeq_mod_rec (m : ℕ) (f : ℕ → ℕ)
    (h1 : quasisolutionSeq 1 % m = f 1) (h2 : quasisolutionSeq 2 % m = f 2)
    (hstep : ∀ j, 1 ≤ j → quasisolutionSeq j % m = f j →
      quasisolutionSeq (j + 1) % m = f (j + 1) →
      quasisolutionSeq (j + 2) + quasisolutionSeq j + 1 = 5 * quasisolutionSeq (j + 1) →
      quasisolutionSeq (j + 2) % m = f (j + 2)) :
    ∀ n, 1 ≤ n → quasisolutionSeq n % m = f n := by
  intro n hn
  suffices h : ∀ k, 1 ≤ k →
      quasisolutionSeq k % m = f k ∧ quasisolutionSeq (k + 1) % m = f (k + 1) from (h n hn).1
  intro k hk
  induction k with
  | zero => omega
  | succ j ih =>
    rcases eq_or_ne j 0 with rfl | hj0
    · exact ⟨h1, h2⟩
    · obtain ⟨a, b⟩ := ih (by omega)
      exact ⟨b, hstep j (by omega) a b (quasisolutionSeq_linear_rec (by omega))⟩

/-- Periodicity of $t_n \bmod 3$: for $n \ge 1$, $t_n \equiv 0 \pmod 3$ if $3 \mid n$, and
$t_n \equiv 1 \pmod 3$ otherwise. -/
theorem quasisolutionSeq_mod_three {n : ℕ} (hn : 1 ≤ n) :
    quasisolutionSeq n % 3 = if n % 3 = 0 then 0 else 1 :=
  quasisolutionSeq_mod_rec 3 (fun k ↦ if k % 3 = 0 then 0 else 1) (by simp) (by simp)
    (fun j _ h1 h2 hlin ↦ by split_ifs at h1 h2 ⊢ <;> omega) n hn

/-- Periodicity of $t_n \bmod 4$: for $n \ge 1$, $t_n \equiv 3 \pmod 4$ if $3 \mid n$, and
$t_n \equiv 1 \pmod 4$ otherwise. -/
theorem quasisolutionSeq_mod_four {n : ℕ} (hn : 1 ≤ n) :
    quasisolutionSeq n % 4 = if n % 3 = 0 then 3 else 1 :=
  quasisolutionSeq_mod_rec 4 (fun k ↦ if k % 3 = 0 then 3 else 1) (by simp) (by simp)
    (fun j _ h1 h2 hlin ↦ by split_ifs at h1 h2 ⊢ <;> omega) n hn

/-- Periodicity of $t_n \bmod 5$: for $n \ge 1$, $t_n \equiv 1 \pmod 5$ when
$n \equiv 1, 2 \pmod 4$, and $t_n \equiv 3 \pmod 5$ when $n \equiv 0, 3 \pmod 4$. -/
theorem quasisolutionSeq_mod_five {n : ℕ} (hn : 1 ≤ n) :
    quasisolutionSeq n % 5 = if n % 4 = 1 ∨ n % 4 = 2 then 1 else 3 :=
  quasisolutionSeq_mod_rec 5 (fun k ↦ if k % 4 = 1 ∨ k % 4 = 2 then 1 else 3) (by simp) (by simp)
    (fun j _ h1 h2 hlin ↦ by split_ifs at h1 h2 ⊢ <;> omega) n hn

/-- Counterexample to the literal remark on line 135 of `main.tex` that every $\sigma_{2,2}$ pair
satisfies $p \equiv q \equiv 1 \pmod 4$: $(3, 13)$ is a $\sigma_{2,2}$ pair with $3 \equiv 3
\pmod 4$. -/
theorem sigma_two_two_mod_four_counterexample :
    IsSigmaPair 2 2 3 13 ∧ 3 % 4 ≠ 1 :=
  ⟨isSigmaPair_two_two_three_thirteen, by decide⟩

/-- Every $\sigma_{2,2}$ pair $(p, q)$ with $p \ne 3$ and $q \ne 3$ satisfies
$p \equiv q \equiv 1 \pmod 4$. -/
theorem isSigmaPair_two_two_mod_four {p q : ℕ} (h : IsSigmaPair 2 2 p q)
    (hp3 : p ≠ 3) (hq3 : q ≠ 3) : p % 4 = 1 ∧ q % 4 = 1 := by
  obtain ⟨hp, hq, _, _⟩ := (isSigmaPair_iff 2 2 p q).mp h
  obtain ⟨n, hn, hcase⟩ :=
    (isQuasisolution_iff_exists_quasisolutionSeq p q).mp h.isQuasisolution
  have hmod3_n := quasisolutionSeq_mod_three hn
  have hmod3_n1 := quasisolutionSeq_mod_three (n := n + 1) (by omega)
  have hmod4_n := quasisolutionSeq_mod_four hn
  have hmod4_n1 := quasisolutionSeq_mod_four (n := n + 1) (by omega)
  have hndvd_p : ¬ 3 ∣ p := fun d ↦ hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp d).symm
  have hndvd_q : ¬ 3 ∣ q := fun d ↦ hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp d).symm
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hn3 : n % 3 ≠ 0 := fun h0 ↦
      hndvd_p (Nat.dvd_of_mod_eq_zero (by simpa [h0] using hmod3_n))
    have hn13 : (n + 1) % 3 ≠ 0 := fun h0 ↦
      hndvd_q (Nat.dvd_of_mod_eq_zero (by simpa [h0] using hmod3_n1))
    exact ⟨by simpa [hn3] using hmod4_n, by simpa [hn13] using hmod4_n1⟩
  · have hn13 : (n + 1) % 3 ≠ 0 := fun h0 ↦
      hndvd_p (Nat.dvd_of_mod_eq_zero (by simpa [h0] using hmod3_n1))
    have hn3 : n % 3 ≠ 0 := fun h0 ↦
      hndvd_q (Nat.dvd_of_mod_eq_zero (by simpa [h0] using hmod3_n))
    exact ⟨by simpa [hn13] using hmod4_n1, by simpa [hn3] using hmod4_n⟩

/-- Sharp unconditional classification of $\sigma_{2,2}$ pairs modulo $4$ (clarifying the remark
on line 135 of `main.tex`): every $\sigma_{2,2}$ pair $(p, q)$ satisfies $(p, q) = (3, 13)$,
$(p, q) = (13, 3)$, or $p \equiv q \equiv 1 \pmod 4$. -/
theorem isSigmaPair_two_two_mod_four_or_three_thirteen {p q : ℕ} (h : IsSigmaPair 2 2 p q) :
    (p = 3 ∧ q = 13) ∨ (p = 13 ∧ q = 3) ∨ (p % 4 = 1 ∧ q % 4 = 1) := by
  obtain ⟨hp, hq, hqp, hpq⟩ := (isSigmaPair_two_two_iff p q).mp h
  by_cases hp3 : p = 3
  · subst hp3
    have hq13 : q = 13 := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp (by simpa using hqp)
    exact Or.inl ⟨rfl, hq13⟩
  · by_cases hq3 : q = 3
    · subst hq3
      have hp13 : p = 13 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (by simpa using hpq)
      exact Or.inr (Or.inl ⟨hp13, rfl⟩)
    · exact Or.inr (Or.inr (isSigmaPair_two_two_mod_four h hp3 hq3))

end Quasisolutions

section SigmaTwoTwoStructure

private lemma quotient_eq_three_or_twentyOne_le {q d x : ℕ}
    (hq3 : q % 3 = 1) (hd3 : ¬ 3 ∣ d) (h : q ^ 2 + q + 1 = d * x) :
    (Odd x ∧ 3 ∣ x) ∧ (x = 3 ∨ 21 ≤ x) := by
  have hx_odd : Odd x := (h ▸ odd_sq_add_add_one q).of_dvd_nat (dvd_mul_left x d)
  have h3x : 3 ∣ x := by
    have h3q : 3 ∣ q ^ 2 + q + 1 :=
      Nat.dvd_of_mod_eq_zero (by simp [Nat.add_mod, Nat.mul_mod, sq, hq3])
    exact (Nat.prime_three.coprime_iff_not_dvd.mpr hd3).dvd_of_dvd_mul_left (h ▸ h3q)
  have h9 : ¬ 9 ∣ x := fun hd ↦ not_nine_dvd_sq_add_add_one q (h ▸ dvd_mul_of_dvd_right hd d)
  have h5 : ¬ 5 ∣ x := fun hd ↦ not_five_dvd_sq_add_add_one q (h ▸ dvd_mul_of_dvd_right hd d)
  refine ⟨⟨hx_odd, h3x⟩, ?_⟩
  by_contra! hlt
  rcases hx_odd with ⟨m, rfl⟩
  have h3m : (2 * m + 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd h3x
  have h9m : (2 * m + 1) % 9 ≠ 0 := fun h0 ↦ h9 (Nat.dvd_of_mod_eq_zero h0)
  have h5m : (2 * m + 1) % 5 ≠ 0 := fun h0 ↦ h5 (Nat.dvd_of_mod_eq_zero h0)
  have hm9 : m ≤ 9 := by omega
  interval_cases m <;> omega

/-- There are no primes $p$ and $q$ with $p^2 \mid q^2 + q + 1$ and $q \mid p^2 + p + 1$. -/
theorem not_sq_dvd_sigma_two_two {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ^ 2 ∣ q ^ 2 + q + 1) (hq1 : q ∣ p ^ 2 + p + 1) : False := by
  have hp1 : p ∣ q ^ 2 + q + 1 := dvd_trans (dvd_pow_self p (by decide)) hp2
  have hquasi : IsQuasisolution p q := (isQuasisolution_iff p q).mpr ⟨hp.pos, hq.pos, hp1, hq1⟩
  have h3p2 : 3 * p ^ 2 ≤ q ^ 2 + q + 1 := three_mul_sq_le_sq_add_add_one_of_sq_dvd hp hp2
  have hp_lt_q : p < q := by by_contra! hqp; have := hp.two_le; nlinarith
  have hp_ne3 : p ≠ 3 := fun h3 ↦ not_nine_dvd_sq_add_add_one q (by simpa [h3] using hp2)
  have hp5 : 5 ≤ p := by
    have := hp.two_le; rcases (isQuasisolution_odd hquasi).1 with ⟨m, rfl⟩; omega
  obtain ⟨n, hn, hcase⟩ := (isQuasisolution_iff_exists_quasisolutionSeq p q).mp hquasi
  obtain ⟨rfl, rfl⟩ : p = quasisolutionSeq n ∧ q = quasisolutionSeq (n + 1) :=
    hcase.resolve_right fun ⟨hp', hq'⟩ ↦ by
      have := quasisolutionSeq_monotone hn (by omega : n ≤ n + 1); omega
  have hn4 : 4 ≤ n := by by_contra! hlt; interval_cases n <;> simp at hp5
  obtain ⟨hlo, hhi⟩ := quasisolutionSeq_bounds hn4
  have hmod3_p : quasisolutionSeq n % 3 = 1 :=
    (prime_dvd_sq_add_add_one_mod_three hp hp1).resolve_left hp_ne3
  have hmod3_q : quasisolutionSeq (n + 1) % 3 = 1 :=
    (prime_dvd_sq_add_add_one_mod_three hq hq1).resolve_left (by omega)
  obtain ⟨k, hk⟩ := hp2
  have hnd3 : ¬ 3 ∣ quasisolutionSeq n ^ 2 := fun hd ↦ by
    have := Nat.prime_three.dvd_of_dvd_pow hd; omega
  obtain ⟨⟨hk_odd, h3k⟩, hk_cases⟩ := quotient_eq_three_or_twentyOne_le hmod3_q hnd3 hk
  have hk_lt : k < 27 := by by_contra! hge; nlinarith
  have hk_eq : k = 3 ∨ k = 21 := hk_cases.imp id fun h21 ↦ by
    rcases hk_odd with ⟨m, rfl⟩
    have : (2 * m + 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd h3k; omega
  have heq := (isQuasisolution_iff_equation hp.pos hq.pos).mp hquasi
  rcases hk_eq with rfl | rfl
  · have : 5 * quasisolutionSeq (n + 1) = 4 * quasisolutionSeq n + 1 := by nlinarith
    omega
  · have h5q : 5 * quasisolutionSeq (n + 1) = 22 * quasisolutionSeq n + 1 := by nlinarith
    have h25 : 25 * (21 * quasisolutionSeq n ^ 2) =
        (5 * quasisolutionSeq (n + 1)) ^ 2 + 5 * (5 * quasisolutionSeq (n + 1)) + 25 := by
      nlinarith
    rw [h5q] at h25; nlinarith

/-- There are no primes $p, q, r$ with $p r \mid q^2 + q + 1$, $q \mid p^2 + p + 1$,
$p \mid r + 1$, and $r \equiv 1 \pmod 4$. -/
theorem not_pqr_divisibility {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpr : p * r ∣ q ^ 2 + q + 1) (hqp : q ∣ p ^ 2 + p + 1)
    (hpr1 : p ∣ r + 1) (hr4 : r % 4 = 1) : False := by
  have hp1 : p ∣ q ^ 2 + q + 1 := dvd_trans (dvd_mul_right p r) hpr
  have hr1 : r ∣ q ^ 2 + q + 1 := dvd_trans (dvd_mul_left r p) hpr
  have hquasi : IsQuasisolution p q := (isQuasisolution_iff p q).mpr ⟨hp.pos, hq.pos, hp1, hqp⟩
  have hp_odd : Odd p := (isQuasisolution_odd hquasi).1
  have hr_odd : Odd r := Nat.odd_iff.mpr (by omega)
  have hr5 : 5 ≤ r := by have := hr.two_le; omega
  have ⟨y, hy⟩ := hpr1
  have hy2 : 2 ≤ y := (even_ge_two_of_odd_mul hp_odd hr_odd hy).2
  have hp3 : 3 ≤ p := by have := hp.two_le; rcases hp_odd with ⟨m, rfl⟩; omega
  have hr_ge : 2 * p ≤ r + 1 := by nlinarith
  have hpr_le : p * r ≤ q ^ 2 + q + 1 := Nat.le_of_dvd (by positivity) hpr
  have hp_lt_q : p < q := by by_contra! hqp_le; nlinarith
  obtain ⟨n, hn, hcase⟩ := (isQuasisolution_iff_exists_quasisolutionSeq p q).mp hquasi
  obtain ⟨rfl, rfl⟩ : p = quasisolutionSeq n ∧ q = quasisolutionSeq (n + 1) :=
    hcase.resolve_right fun ⟨hp', hq'⟩ ↦ by
      have := quasisolutionSeq_monotone hn (by omega : n ≤ n + 1); omega
  have hn5 : 5 ≤ n := by
    by_contra! hlt
    interval_cases n
    · simp at hp3
    · simp at hp3
    · simp only [quasisolutionSeq_three] at hpr hpr1
      have hr61 : r ∣ 61 := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)).mp
        (by simpa [quasisolutionSeq_four] using hpr)
      have hreq := (Nat.prime_dvd_prime_iff_eq hr (by decide)).mp hr61
      subst hreq; exact absurd hpr1 (by decide)
    · simp only [quasisolutionSeq_four] at hpr hpr1
      have hr_dvd : r ∣ 3 * 97 := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 13)).mp
        (by simpa [quasisolutionSeq_five] using hpr)
      rcases hr.dvd_mul.mp hr_dvd with h3 | h97
      · have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp h3; omega
      · have hreq := (Nat.prime_dvd_prime_iff_eq hr (by decide)).mp h97
        subst hreq; exact absurd hpr1 (by decide)
  have hp61 : 61 ≤ quasisolutionSeq n := by
    simpa [quasisolutionSeq_five] using quasisolutionSeq_monotone (m := 5) (by decide) hn5
  obtain ⟨hlo, hhi⟩ := quasisolutionSeq_bounds (by omega : 4 ≤ n)
  have hsig : IsSigmaPair 2 2 (quasisolutionSeq n) (quasisolutionSeq (n + 1)) :=
    (isSigmaPair_two_two_iff _ _).mpr ⟨hp, hq, hqp, hp1⟩
  have ⟨hp4, _⟩ := isSigmaPair_two_two_mod_four hsig (by omega) (by omega)
  have hmod3_p : quasisolutionSeq n % 3 = 1 :=
    (prime_dvd_sq_add_add_one_mod_three hp hp1).resolve_left (by omega)
  have hmod3_q : quasisolutionSeq (n + 1) % 3 = 1 :=
    (prime_dvd_sq_add_add_one_mod_three hq hqp).resolve_left (by omega)
  have hmod3_r : r % 3 = 1 :=
    (prime_dvd_sq_add_add_one_mod_three hr hr1).resolve_left (by omega)
  have hy_mod4 : y % 4 = 2 := by
    have : (quasisolutionSeq n * y) % 4 = (r + 1) % 4 := by rw [← hy]
    rw [Nat.mul_mod, hp4] at this; omega
  have hy_mod3 : y % 3 = 2 := by
    have : (quasisolutionSeq n * y) % 3 = (r + 1) % 3 := by rw [← hy]
    rw [Nat.mul_mod, hmod3_p] at this; omega
  obtain ⟨x, hx⟩ := hpr
  have hnd3 : ¬ 3 ∣ quasisolutionSeq n * r := fun hd ↦ by
    rcases Nat.prime_three.dvd_mul.mp hd with h3p | h3r <;> omega
  obtain ⟨_, hx_cases⟩ := quotient_eq_three_or_twentyOne_le hmod3_q hnd3 hx
  have hq_ub : quasisolutionSeq (n + 1) ^ 2 + quasisolutionSeq (n + 1) + 1 <
      25 * quasisolutionSeq n ^ 2 + 5 * quasisolutionSeq n + 1 := by nlinarith
  rcases hx_cases with rfl | hx21
  · rcases (by omega : y = 2 ∨ 14 ≤ y) with rfl | hy14
    · nlinarith
    · have : 14 * quasisolutionSeq n ≤ r + 1 := by nlinarith
      have : 42 * quasisolutionSeq n ^ 2 ≤
          quasisolutionSeq n * r * 3 + 3 * quasisolutionSeq n := by nlinarith
      nlinarith
  · have : quasisolutionSeq n * r * 21 ≤ quasisolutionSeq n * r * x :=
      Nat.mul_le_mul_left _ hx21
    have : 42 * quasisolutionSeq n ^ 2 ≤
        quasisolutionSeq n * r * 21 + 21 * quasisolutionSeq n := by nlinarith
    nlinarith

/-- If $p \ne r$ and both $(p, q)$ and $(q, r)$ are $\sigma_{2,2}$ pairs, then
$(p, q, r) = (3, 13, 61)$ or $(p, q, r) = (61, 13, 3)$. -/
theorem linked_sigma_two_two_pairs {p q r : ℕ} (hpr : p ≠ r)
    (h1 : IsSigmaPair 2 2 p q) (h2 : IsSigmaPair 2 2 q r) :
    (p = 3 ∧ q = 13 ∧ r = 61) ∨ (p = 61 ∧ q = 13 ∧ r = 3) := by
  obtain ⟨hp_pr, hq_pr, _, _⟩ := (isSigmaPair_iff 2 2 p q).mp h1
  obtain ⟨_, hr_pr, _, _⟩ := (isSigmaPair_iff 2 2 q r).mp h2
  have hodd3 : ∀ x : ℕ, x.Prime → Odd x → 3 ≤ x := fun x hx ⟨m, hm⟩ ↦ by
    have := hx.two_le; omega
  have hp3 := hodd3 p hp_pr (isQuasisolution_odd h1.isQuasisolution).1
  have hq3 := hodd3 q hq_pr (isQuasisolution_odd h1.isQuasisolution).2
  have hr3 := hodd3 r hr_pr (isQuasisolution_odd h2.isQuasisolution).2
  have hinj : ∀ a b : ℕ, 2 ≤ a → 2 ≤ b → quasisolutionSeq a = quasisolutionSeq b → a = b :=
    fun a b ha hb heq ↦ (lt_trichotomy a b).elim
      (fun h ↦ absurd heq (quasisolutionSeq_strictMono ha h).ne)
      (fun h ↦ h.elim id fun h ↦ absurd heq.symm (quasisolutionSeq_strictMono hb h).ne)
  have hge3 : ∀ k, 1 ≤ k → 3 ≤ quasisolutionSeq k → 3 ≤ k := fun k hk h3 ↦ by
    by_contra! hlt; interval_cases k <;> simp at h3
  have heq3_of_dvd : ∀ k, 3 ≤ k → (quasisolutionSeq k).Prime → k % 3 = 0 → k = 3 :=
    fun k hk hpk hk3 ↦ (hinj 3 k (by decide) (by omega) <| by
      rw [quasisolutionSeq_three]
      have h3k := quasisolutionSeq_mod_three (n := k) (by omega)
      exact (Nat.prime_dvd_prime_iff_eq Nat.prime_three hpk).mp
        (Nat.dvd_of_mod_eq_zero (by simpa [hk3] using h3k))).symm
  have htriple : ∀ m : ℕ, 3 ≤ m →
      (quasisolutionSeq m).Prime → (quasisolutionSeq (m + 1)).Prime →
      (quasisolutionSeq (m + 2)).Prime → m = 3 := by
    intro m hm h0 h1' h2'
    by_cases hm0 : m % 3 = 0
    · exact heq3_of_dvd m hm h0 hm0
    · by_cases hm1 : (m + 1) % 3 = 0
      · have := heq3_of_dvd (m + 1) (by omega) h1' hm1; omega
      · have := heq3_of_dvd (m + 2) (by omega) h2' (by omega); omega
  obtain ⟨m, hm, hc1⟩ := (isQuasisolution_iff_exists_quasisolutionSeq p q).mp h1.isQuasisolution
  obtain ⟨n, hn, hc2⟩ := (isQuasisolution_iff_exists_quasisolutionSeq q r).mp h2.isQuasisolution
  rcases hc1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hm3 : 3 ≤ m := hge3 m hm hp3
    rcases hc2 with ⟨hqeq, rfl⟩ | ⟨hqeq, rfl⟩
    · have hn3 : 3 ≤ n := hge3 n hn (hqeq ▸ hq3)
      have hnm : n = m + 1 := (hinj (m + 1) n (by omega) (by omega) hqeq).symm
      subst hnm; have := htriple m hm3 hp_pr hq_pr hr_pr; subst this
      exact Or.inl ⟨quasisolutionSeq_three, quasisolutionSeq_four, quasisolutionSeq_five⟩
    · have : m = n := by have := hinj (m + 1) (n + 1) (by omega) (by omega) hqeq; omega
      subst this; exact absurd rfl hpr
  · have hm3 : 3 ≤ m := hge3 m hm hq3
    rcases hc2 with ⟨hqeq, rfl⟩ | ⟨hqeq, rfl⟩
    · have hn3 : 3 ≤ n := hge3 n hn (hqeq ▸ hq3)
      have : m = n := hinj m n (by omega) (by omega) hqeq
      subst this; exact absurd rfl hpr
    · have hn3 : 3 ≤ n := hge3 n hn hr3
      have hmn : m = n + 1 := hinj m (n + 1) (by omega) (by omega) hqeq
      subst hmn; have := htriple n hn3 hr_pr hq_pr hp_pr; subst this
      exact Or.inr ⟨quasisolutionSeq_five, quasisolutionSeq_four, quasisolutionSeq_three⟩

/-- Finset formulation of `linked_sigma_two_two_pairs`: $\{p, q, r\} = \{3, 13, 61\}$. -/
theorem linked_sigma_two_two_pairs_finset {p q r : ℕ} (hpr : p ≠ r)
    (h1 : IsSigmaPair 2 2 p q) (h2 : IsSigmaPair 2 2 q r) :
    ({p, q, r} : Finset ℕ) = {3, 13, 61} := by
  rcases linked_sigma_two_two_pairs hpr h1 h2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · rfl
  · decide

end SigmaTwoTwoStructure

section AlmostRelativelyPrime

private def powFromTable (p : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 1 % p
  | t :: ts, e =>
    if e % 2 = 1 then (t * powFromTable p ts (e / 2)) % p
    else powFromTable p ts (e / 2)

private def checkSqTable (p : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | cur, t :: ts => (cur == t) && checkSqTable p ((t * t) % p) ts

private lemma checkSqTable_sound (p : ℕ) :
    ∀ (ts : List ℕ) (k cur : ℕ),
      (cur : ZMod p) = (2 : ZMod p) ^ (2 ^ k) →
      checkSqTable p cur ts = true →
      ∀ e < 2 ^ ts.length,
        ((powFromTable p ts e : ℕ) : ZMod p) = (2 : ZMod p) ^ (e * 2 ^ k)
  | [], k, cur, _, _, e, he => by
    have he0 : e = 0 := by simpa using he
    subst he0; simp [powFromTable]
  | t :: ts, k, cur, hcur, hchk, e, he => by
    simp only [checkSqTable, Bool.and_eq_true, beq_iff_eq] at hchk
    obtain ⟨hct, hrest⟩ := hchk
    subst hct
    have hnext : (((cur * cur) % p : ℕ) : ZMod p) = (2 : ZMod p) ^ (2 ^ (k + 1)) := by
      rw [ZMod.natCast_mod, Nat.cast_mul, hcur, ← pow_add, pow_succ, mul_two]
    have he_lt : e / 2 < 2 ^ ts.length := by
      simp only [List.length_cons, pow_succ'] at he; omega
    have hih := checkSqTable_sound p ts (k + 1) ((cur * cur) % p) hnext hrest (e / 2) he_lt
    unfold powFromTable
    split_ifs with hodd
    · rw [ZMod.natCast_mod, Nat.cast_mul, hcur, hih, ← pow_add]
      congr 1
      calc 2 ^ k + e / 2 * 2 ^ (k + 1)
          = (1 + 2 * (e / 2)) * 2 ^ k := by rw [_root_.pow_succ']; ring
        _ = e * 2 ^ k := by congr 1; omega
    · rw [hih]
      congr 1
      calc e / 2 * 2 ^ (k + 1)
          = (2 * (e / 2)) * 2 ^ k := by rw [_root_.pow_succ']; ring
        _ = e * 2 ^ k := by congr 1; omega

private lemma mem_of_prime_dvd_list_prod {q : ℕ} (hq : q.Prime) :
    ∀ L : List ℕ, (∀ p ∈ L, p.Prime) → q ∣ L.prod → q ∈ L
  | [], _, hd => absurd hd hq.not_dvd_one
  | a :: t, hL, hd => by
    rw [List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with ha | ht
    · rw [List.mem_cons]; left; exact (Nat.prime_dvd_prime_iff_eq hq (hL a (by simp))).mp ha
    · exact List.mem_cons_of_mem a (mem_of_prime_dvd_list_prod hq t
        (fun p hp ↦ hL p (List.mem_cons_of_mem a hp)) ht)

private def checkLucasDivisors (p : ℕ) (ts qs : List ℕ) : Bool :=
  qs.all fun q ↦ let v := powFromTable p ts ((p - 1) / q); v != 1 && v < p

private lemma lucas_primality_of_table (p : ℕ) (ts L qs : List ℕ)
    (hp1 : 1 < p) (hchk : checkSqTable p 2 ts = true) (hlt : p - 1 < 2 ^ ts.length)
    (hpow : powFromTable p ts (p - 1) = 1) (hdivs : checkLucasDivisors p ts qs = true)
    (hfac : p - 1 = L.prod) (hL : ∀ r ∈ L, r.Prime) (hsub : ∀ r ∈ L, r ∈ qs) : p.Prime := by
  have hcast : ∀ e < 2 ^ ts.length, ((powFromTable p ts e : ℕ) : ZMod p) = (2 : ZMod p) ^ e := by
    intro e he
    simpa only [pow_zero, mul_one] using checkSqTable_sound p ts 0 2 (by simp) hchk e he
  apply lucas_primality p (2 : ZMod p) (by rw [← hcast (p - 1) hlt, hpow]; simp)
  intro q hq hdvd
  have hmem := hsub q (mem_of_prime_dvd_list_prod hq L hL (hfac ▸ hdvd))
  simp only [checkLucasDivisors, List.all_eq_true, Bool.and_eq_true, bne_iff_ne,
    decide_eq_true_eq] at hdivs
  obtain ⟨h1, h2⟩ := hdivs q hmem
  rw [← hcast _ (lt_of_le_of_lt (Nat.div_le_self _ _) hlt)]
  intro heq
  have hc : ((powFromTable p ts ((p - 1) / q) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
    simpa using heq
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt hp1] at hc
  exact h1 hc

private def tableP0 : List ℕ := [
  2, 4, 16, 256, 65536, 4294967296, 5771067824527, 10365259048083, 10733821983680, 145751759378,
  18754959038277, 960961972729, 5825113878752, 10650718802947, 8606462860029, 5078499277511,
  4822624206182, 13611731907566, 13127000094114, 14609766789040, 2709772209552, 8104030005576,
  2365251673067, 13217328221629, 9800100969225, 16359640906365, 11767017277333, 5413181120242,
  20725771059176, 11258192560938, 8852124826046, 18063793755383, 14394801619082, 14461030181515,
  15665587302349, 21002711540358, 9795130389281, 3443400603028, 20820433307520, 20332211990200,
  3500755459971, 2248161640816, 5781395254083, 746113607272, 12303659023291, 13570334235687,
  1222555269563]

private def tableQ0 : List ℕ := [
  2, 4, 16, 256, 65536, 4294967296, 12566589481738, 66168843096019, 6481225513531, 81831265193874,
  60410826676260, 40369775259494, 80931409075027, 69805835780618, 67370538012861, 45032795484156,
  12641996918980, 54791547235751, 13352888111641, 13030682278560, 16065065398037, 40136499877936,
  5705949137624, 89372051257730, 65229530922777, 25099176777715, 22907181134724, 9439761023743,
  4887230511611, 99192931157715, 65253982640592, 11847231244167, 51670759192713, 8320219771205,
  94256622922407, 60764019906303, 40187923130739, 17510703397891, 44383686659099, 96833929179410,
  101639586148683, 32050624415323, 92398505691436, 5454676429950, 23726271398326, 100622520160542,
  74241399713226]

private lemma checkSqTable_p0 : checkSqTable 22419767768701 2 tableP0 = true := by decide

private lemma checkSqTable_q0 : checkSqTable 107419560853453 2 tableQ0 = true := by decide

private lemma prime_9661 : Nat.Prime 9661 := by norm_num

private lemma prime_p0 : Nat.Prime 22419767768701 := by
  refine lucas_primality_of_table 22419767768701 tableP0
    [2, 2, 3, 5, 5, 19, 29, 101, 139, 9661] [2, 3, 5, 19, 29, 101, 139, 9661]
    (by decide) checkSqTable_p0 (by decide) (by decide) (by decide) (by decide) ?_ (by decide)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact prime_9661 | norm_num

private lemma prime_q0 : Nat.Prime 107419560853453 := by
  refine lucas_primality_of_table 107419560853453 tableQ0
    [2, 2, 3, 139, 2089, 3191, 9661] [2, 3, 139, 2089, 3191, 9661]
    (by decide) checkSqTable_q0 (by decide) (by decide) (by decide) (by decide) ?_ (by decide)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact prime_9661 | norm_num

/-- Concrete $\sigma_{2,2}$ pair realizing $m = 1$ in Lemma 10 (`main.tex` lines 204–205):
the pair $(22419767768701, 107419560853453)$ (listed on line 111 of `main.tex`) is a
$\sigma_{2,2}$ pair of primes with $\gcd(p^2 + p + 1, q^2 + q + 1) = 21 = 3 \cdot 7^1$. -/
theorem sigma_two_two_gcd_eq_twentyOne :
    IsSigmaPair 2 2 22419767768701 107419560853453 ∧
      Nat.gcd (22419767768701 ^ 2 + 22419767768701 + 1)
        (107419560853453 ^ 2 + 107419560853453 + 1) = 21 := by
  refine ⟨?_, by decide⟩
  rw [isSigmaPair_two_two_iff]
  exact ⟨prime_p0, prime_q0, ⟨4679277990051, by norm_num⟩, ⟨514678036498563, by norm_num⟩⟩

/-- Concrete quasisolution realizing $m = 1$ in the remark following Lemma 10 (`main.tex`
line 216): $(6673, 31971)$ is a quasisolution with
$\gcd(6673^2 + 6673 + 1, 31971^2 + 31971 + 1) = 7$. -/
theorem quasisolution_gcd_eq_seven :
    IsQuasisolution 6673 31971 ∧
      Nat.gcd (6673 ^ 2 + 6673 + 1) (31971 ^ 2 + 31971 + 1) = 7 := by
  refine ⟨(isQuasisolution_iff 6673 31971).mpr
    ⟨by decide, by decide, ⟨153181, by norm_num⟩, ⟨1393, by norm_num⟩⟩, by decide⟩

private lemma not_fortyNine_dvd_gcd_of_quasisolution {p q : ℕ} (h : IsQuasisolution p q) :
    ¬ 49 ∣ Nat.gcd (p ^ 2 + p + 1) (q ^ 2 + q + 1) := by
  obtain ⟨hp_pos, hq_pos, _, _⟩ := (isQuasisolution_iff p q).mp h
  intro hd
  have hp49 : 49 ∣ p ^ 2 + p + 1 := hd.trans (Nat.gcd_dvd_left _ _)
  have hq49 : 49 ∣ q ^ 2 + q + 1 := hd.trans (Nat.gcd_dvd_right _ _)
  have heq := (isQuasisolution_iff_equation hp_pos hq_pos).mp h
  have h5pq : 49 ∣ 5 * p * q + 1 :=
    (show 5 * p * q + 1 = (p ^ 2 + p + 1) + (q ^ 2 + q + 1) by linarith) ▸ dvd_add hp49 hq49
  have hmod_sol : ∀ n : ℕ, 49 ∣ n ^ 2 + n + 1 → n % 49 = 18 ∨ n % 49 = 30 := by
    intro n hn
    have hm : ((n % 49) ^ 2 + (n % 49) + 1) % 49 = 0 := by
      simpa [Nat.add_mod, Nat.mul_mod, sq] using Nat.mod_eq_zero_of_dvd hn
    have hlt : n % 49 < 49 := Nat.mod_lt n (by decide)
    interval_cases (n % 49) <;> first | (left; rfl) | (right; rfl) | norm_num at hm
  have h5mod : (5 * (p % 49) * (q % 49) + 1) % 49 = 0 := by
    simpa [Nat.add_mod, Nat.mul_mod] using Nat.mod_eq_zero_of_dvd h5pq
  rcases hmod_sol p hp49 with hp | hp <;> rcases hmod_sol q hq49 with hq | hq <;>
    simp [hp, hq] at h5mod

/-- Sharp divisibility bound strengthening the remark following Lemma 10 (`main.tex` line 216):
for every quasisolution $(p, q)$, $\gcd(p^2 + p + 1, q^2 + q + 1) \mid 21$ (so $m \in \{0, 1\}$
in the paper's $3 \cdot 7^m$ bound). -/
theorem gcd_sq_add_add_one_dvd_twentyOne_of_quasisolution {p q : ℕ} (h : IsQuasisolution p q) :
    Nat.gcd (p ^ 2 + p + 1) (q ^ 2 + q + 1) ∣ 21 := by
  obtain ⟨hp_pos, hq_pos, _, _⟩ := (isQuasisolution_iff p q).mp h
  set g := Nat.gcd (p ^ 2 + p + 1) (q ^ 2 + q + 1)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (by positivity)
  have heq := (isQuasisolution_iff_equation hp_pos hq_pos).mp h
  have hprime : ∀ k : ℕ, k.Prime → k ∣ g → k = 3 ∨ k = 7 := by
    intro k hk hkg
    have hkp : k ∣ p ^ 2 + p + 1 := hkg.trans (Nat.gcd_dvd_left _ _)
    have hkq : k ∣ q ^ 2 + q + 1 := hkg.trans (Nat.gcd_dvd_right _ _)
    have hk_odd : k ≠ 2 := fun h2 ↦ by
      subst h2; rcases hkp with ⟨m, hm⟩; rcases odd_sq_add_add_one p with ⟨t, ht⟩; omega
    have hkp_z : (k : ℤ) ∣ (p : ℤ) ^ 2 + (p : ℤ) + 1 := by exact_mod_cast hkp
    have hkq_z : (k : ℤ) ∣ (q : ℤ) ^ 2 + (q : ℤ) + 1 := by exact_mod_cast hkq
    have h5pq_z : (k : ℤ) ∣ 5 * (p : ℤ) * (q : ℤ) + 1 :=
      (show 5 * (p : ℤ) * (q : ℤ) + 1 = ((p : ℤ) ^ 2 + p + 1) + ((q : ℤ) ^ 2 + q + 1) by
        exact_mod_cast (by linarith : 5 * p * q + 1 = (p ^ 2 + p + 1) + (q ^ 2 + q + 1))) ▸
        dvd_add hkp_z hkq_z
    have hdiff_z : (k : ℤ) ∣ ((p : ℤ) - (q : ℤ)) * ((p : ℤ) + (q : ℤ) + 1) :=
      (show ((p : ℤ) - (q : ℤ)) * ((p : ℤ) + (q : ℤ) + 1) =
        ((p : ℤ) ^ 2 + (p : ℤ) + 1) - ((q : ℤ) ^ 2 + (q : ℤ) + 1) by ring) ▸ dvd_sub hkp_z hkq_z
    rcases (Nat.prime_iff_prime_int.mp hk).dvd_or_dvd hdiff_z with hd1 | hd2
    · have h5p2 : (k : ℤ) ∣ 5 * (p : ℤ) ^ 2 + 1 :=
        (show 5 * (p : ℤ) ^ 2 + 1 = (5 * (p : ℤ) * (q : ℤ) + 1) +
          5 * (p : ℤ) * ((p : ℤ) - (q : ℤ)) by ring) ▸ dvd_add h5pq_z (dvd_mul_of_dvd_right hd1 _)
      have h5p4 : (k : ℤ) ∣ 5 * (p : ℤ) + 4 :=
        (show 5 * (p : ℤ) + 4 = 5 * ((p : ℤ) ^ 2 + (p : ℤ) + 1) -
          (5 * (p : ℤ) ^ 2 + 1) by ring) ▸ dvd_sub (dvd_mul_of_dvd_right hkp_z 5) h5p2
      have h21 : k ∣ 3 * 7 := Int.natCast_dvd_natCast.mp <|
        (show ((3 * 7 : ℕ) : ℤ) = 25 * ((p : ℤ) ^ 2 + (p : ℤ) + 1) -
          (5 * (p : ℤ) + 1) * (5 * (p : ℤ) + 4) by push_cast; ring) ▸
          dvd_sub (dvd_mul_of_dvd_right hkp_z 25) (dvd_mul_of_dvd_right h5p4 _)
      exact (hk.dvd_mul.mp h21).imp (Nat.prime_dvd_prime_iff_eq hk Nat.prime_three).mp
        (Nat.prime_dvd_prime_iff_eq hk (by decide)).mp
    · have h6 : k ∣ 2 * 3 := Int.natCast_dvd_natCast.mp <|
        (show ((2 * 3 : ℕ) : ℤ) = (5 * (p : ℤ) * (q : ℤ) + 1) + 5 * ((p : ℤ) ^ 2 + (p : ℤ) + 1) -
          5 * (p : ℤ) * ((p : ℤ) + (q : ℤ) + 1) by push_cast; ring) ▸
          dvd_sub (dvd_add h5pq_z (dvd_mul_of_dvd_right hkp_z 5)) (dvd_mul_of_dvd_right hd2 _)
      rcases hk.dvd_mul.mp h6 with h2 | h3
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hk Nat.prime_two).mp h2) hk_odd
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hk Nat.prime_three).mp h3)
  have hnot9 : ¬ 9 ∣ g := fun hd ↦ not_nine_dvd_sq_add_add_one p (hd.trans (Nat.gcd_dvd_left _ _))
  have hnot49 : ¬ 49 ∣ g := not_fortyNine_dvd_gcd_of_quasisolution h
  have hp7 : Nat.Prime 7 := by decide
  rw [← Nat.factorization_le_iff_dvd hg_pos.ne' (by decide)]
  intro k
  by_cases hk : k.Prime ∧ k ∣ g
  · have h21f : (21 : ℕ).factorization k = (3 : ℕ).factorization k + (7 : ℕ).factorization k := by
      rw [show (21 : ℕ) = 3 * 7 from rfl, Nat.factorization_mul (by decide) (by decide),
        Finsupp.add_apply]
    rcases hprime k hk.1 hk.2 with rfl | rfl
    · have hle : g.factorization 3 ≤ 1 := by
        by_contra! hge
        exact hnot9 ((Nat.prime_three.pow_dvd_iff_le_factorization hg_pos.ne').mpr hge)
      rw [h21f, Nat.prime_three.factorization, hp7.factorization, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide)]; omega
    · have hle : g.factorization 7 ≤ 1 := by
        by_contra! hge; exact hnot49 ((hp7.pow_dvd_iff_le_factorization hg_pos.ne').mpr hge)
      rw [h21f, Nat.prime_three.factorization, hp7.factorization,
        Finsupp.single_eq_of_ne (by decide), Finsupp.single_eq_same]; omega
  · by_cases hkp : k.Prime
    · rw [Nat.factorization_eq_zero_of_not_dvd (fun hd ↦ hk ⟨hkp, hd⟩)]; exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime g hkp]; exact Nat.zero_le _

/-- Sharp classification strengthening Lemma 10 (`main.tex` lines 204–205): for every
$\sigma_{2,2}$ pair $(p, q)$, $\gcd(p^2 + p + 1, q^2 + q + 1) = 1$ if and only if
$\{p, q\} = \{3, 13\}$, and otherwise equals $3$ or $21$ (so $m \in \{0, 1\}$ in $3 \cdot 7^m$),
with equality to $21$ occurring if and only if $p \equiv q \equiv 2 \pmod 7$. -/
theorem gcd_sq_add_add_one_of_sigma_two_two {p q : ℕ} (h : IsSigmaPair 2 2 p q) :
    (({p, q} : Finset ℕ) = {3, 13} ∧ Nat.gcd (p ^ 2 + p + 1) (q ^ 2 + q + 1) = 1) ∨
      (({p, q} : Finset ℕ) ≠ {3, 13} ∧
        ((Nat.gcd (p ^ 2 + p + 1) (q ^ 2 + q + 1) = 3 ∧ ¬ (p % 7 = 2 ∧ q % 7 = 2)) ∨
          (Nat.gcd (p ^ 2 + p + 1) (q ^ 2 + q + 1) = 21 ∧ p % 7 = 2 ∧ q % 7 = 2))) := by
  obtain ⟨hp_pr, hq_pr, _, _⟩ := (isSigmaPair_iff 2 2 p q).mp h
  have hq := h.isQuasisolution
  obtain ⟨hp_pos, hq_pos, hpq_d, hqp_d⟩ := (isQuasisolution_iff p q).mp hq
  have hd21 := gcd_sq_add_add_one_dvd_twentyOne_of_quasisolution hq
  by_cases h313 : ({p, q} : Finset ℕ) = {3, 13}
  · left; refine ⟨h313, ?_⟩
    have hmem : (p = 3 ∧ q = 13) ∨ (p = 13 ∧ q = 3) := by
      have h1 : p ∈ ({3, 13} : Finset ℕ) := h313 ▸ by simp
      have h2 : q ∈ ({3, 13} : Finset ℕ) := h313 ▸ by simp
      have h3 : 3 ∈ ({p, q} : Finset ℕ) := h313.symm ▸ by simp
      have h4 : 13 ∈ ({p, q} : Finset ℕ) := h313.symm ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3 h4; omega
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · right; refine ⟨h313, ?_⟩
    have hpr13 : Nat.Prime 13 := by decide
    have hp_ne3 : p ≠ 3 := fun h3 ↦ by
      subst h3; have := (Nat.prime_dvd_prime_iff_eq hq_pr hpr13).mp (by simpa using hqp_d)
      subst this; exact h313 rfl
    have hq_ne3 : q ≠ 3 := fun h3 ↦ by
      subst h3; have := (Nat.prime_dvd_prime_iff_eq hp_pr hpr13).mp (by simpa using hpq_d)
      subst this; exact h313 (by decide)
    have h3g : 3 ∣ Nat.gcd (p ^ 2 + p + 1) (q ^ 2 + q + 1) := by
      have hp3 := (prime_dvd_sq_add_add_one_mod_three hp_pr hpq_d).resolve_left hp_ne3
      have hq3 := (prime_dvd_sq_add_add_one_mod_three hq_pr hqp_d).resolve_left hq_ne3
      exact Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero (by simp [Nat.add_mod, Nat.mul_mod, sq, hp3]))
        (Nat.dvd_of_mod_eq_zero (by simp [Nat.add_mod, Nat.mul_mod, sq, hq3]))
    have h7_iff : 7 ∣ Nat.gcd (p ^ 2 + p + 1) (q ^ 2 + q + 1) ↔ p % 7 = 2 ∧ q % 7 = 2 := by
      constructor
      · intro h7g
        have h1 := Nat.mod_eq_zero_of_dvd (h7g.trans (Nat.gcd_dvd_left _ _))
        have h2 := Nat.mod_eq_zero_of_dvd (h7g.trans (Nat.gcd_dvd_right _ _))
        have h7p : ((p % 7) ^ 2 + (p % 7) + 1) % 7 = 0 := by
          simpa [Nat.add_mod, Nat.mul_mod, sq] using h1
        have h7q : ((q % 7) ^ 2 + (q % 7) + 1) % 7 = 0 := by
          simpa [Nat.add_mod, Nat.mul_mod, sq] using h2
        have heq := (isQuasisolution_iff_equation hp_pos hq_pos).mp hq
        have h7pq : (5 * (p % 7) * (q % 7) + 1) % 7 = 0 := by
          simpa [Nat.add_mod, Nat.mul_mod] using (by omega : (5 * p * q + 1) % 7 = 0)
        have hltp : p % 7 < 7 := Nat.mod_lt p (by decide)
        have hltq : q % 7 < 7 := Nat.mod_lt q (by decide)
        interval_cases (p % 7) <;> interval_cases (q % 7) <;> first | exact ⟨rfl, rfl⟩ | omega
      · rintro ⟨hp7, hq7⟩
        exact Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero (by simp [Nat.add_mod, Nat.mul_mod, sq, hp7]))
          (Nat.dvd_of_mod_eq_zero (by simp [Nat.add_mod, Nat.mul_mod, sq, hq7]))
    set g := Nat.gcd (p ^ 2 + p + 1) (q ^ 2 + q + 1)
    obtain ⟨k, hk⟩ := h3g
    have hk7 : k ∣ 7 := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)).mp (hk ▸ hd21)
    rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp hk7 with rfl | rfl
    · exact Or.inl ⟨hk, fun h7 ↦ absurd (hk ▸ h7_iff.mpr h7) (by decide)⟩
    · exact Or.inr ⟨hk, h7_iff.mp (hk ▸ ⟨3, by norm_num⟩)⟩

end AlmostRelativelyPrime

section SigmaFourOne

private lemma sigma_one_prime_pow_four_eq {p : ℕ} (hp : p.Prime) :
    σ 1 (p ^ 4) = p ^ 4 + p ^ 3 + p ^ 2 + p + 1 := by
  have h3 : σ 1 (p ^ 3) = p ^ 3 + p ^ 2 + p + 1 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, ArithmeticFunction.sigma_prime_pow_succ hp 2,
      sigma_one_prime_sq_eq hp]; ring
  rw [show (4 : ℕ) = 3 + 1 from rfl, ArithmeticFunction.sigma_prime_pow_succ hp 3, h3]; ring

/-- If $p$ and $q$ are odd primes with $q \mid \sigma_1(p^4)$, then $p^2 \nmid q + 1$
(generalizing Lemma 11, `main.tex` lines 226–227, where $p \mid q + 1$ is redundant). -/
theorem not_sq_dvd_add_one_of_dvd_sigma_pow_four {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpo : Odd p) (hqo : Odd q)
    (hqp : q ∣ σ 1 (p ^ 4)) : ¬ p ^ 2 ∣ q + 1 := by
  rw [sigma_one_prime_pow_four_eq hp] at hqp
  intro hp2
  have hp3 : 3 ≤ p := by have := hp.two_le; rcases hpo with ⟨k, rfl⟩; omega
  have hp7 : 7 ≤ p := by
    by_contra! hlt
    interval_cases p
    · have := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp
        (hq.dvd_of_dvd_pow (by simpa using hqp : q ∣ 11 ^ 2))
      subst this; exact absurd hp2 (by decide)
    · exact absurd hp (by decide)
    · rcases hq.dvd_mul.mp (by simpa using hqp : q ∣ 11 * 71) with h11 | h71
      · have := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h11
        subst this; exact absurd hp2 (by decide)
      · have := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h71
        subst this; exact absurd hp2 (by decide)
    · exact absurd hp (by decide)
  obtain ⟨m, hm⟩ := hp2
  have hm2 : 2 ≤ m := (even_ge_two_of_odd_mul hpo.pow hqo hm).2
  have hq_dvd_rem : q ∣ m * p + m + p ^ 2 + p + 1 := by
    apply Int.natCast_dvd_natCast.mp
    have hqp_z : (q : ℤ) ∣ (p : ℤ) ^ 4 + (p : ℤ) ^ 3 + (p : ℤ) ^ 2 + (p : ℤ) + 1 := by
      exact_mod_cast hqp
    have hm_z : (q : ℤ) = (p : ℤ) ^ 2 * (m : ℤ) - 1 := by
      have : (q : ℤ) + 1 = (p : ℤ) ^ 2 * (m : ℤ) := by exact_mod_cast hm
      linarith
    have hid : ((m * p + m + p ^ 2 + p + 1 : ℕ) : ℤ) =
        (m : ℤ) * ((p : ℤ) ^ 4 + (p : ℤ) ^ 3 + (p : ℤ) ^ 2 + (p : ℤ) + 1) -
          ((p : ℤ) ^ 2 + (p : ℤ) + 1) * (q : ℤ) := by rw [hm_z]; push_cast; ring
    exact hid ▸ dvd_sub (dvd_mul_of_dvd_right hqp_z (m : ℤ)) (dvd_mul_left (q : ℤ) _)
  have hle : q ≤ m * p + m + p ^ 2 + p + 1 := Nat.le_of_dvd (by positivity) hq_dvd_rem
  have hp2m_le : (p : ℤ) ^ 2 * m ≤ m * p + m + p ^ 2 + p + 2 := by
    exact_mod_cast (by omega : p ^ 2 * m ≤ m * p + m + p ^ 2 + p + 2)
  have hp7_z : (7 : ℤ) ≤ p := by exact_mod_cast hp7
  have h1 : (0 : ℤ) ≤ ((m : ℤ) - 2) * ((p : ℤ) ^ 2 - p - 1) := mul_nonneg (by omega) (by nlinarith)
  nlinarith

end SigmaFourOne

end Papers.arxiv_1908_09420

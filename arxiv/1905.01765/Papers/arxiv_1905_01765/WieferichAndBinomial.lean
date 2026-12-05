module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Dular, "Cycles of Sums of Integers",
   arXiv:1905.01765, https://arxiv.org/abs/1905.01765. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Order of 2, Wieferich Primes, and Binomial Congruences

Formalization of the number-theoretic and combinatorial preliminaries from Sections 4 and 5 of
Bruno Dular, *Cycles of Sums of Integers* (`arXiv:1905.01765v2`, May 2020, *The Fibonacci
Quarterly*, vol. 58 no. 2, 126–139), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_1905_01765.orderTwo`: multiplicative order of `2` in `ZMod m`, with
  `orderTwo_pos`, `pow_orderTwo_eq_one`, `orderTwo_dvd_iff_pow_eq_one`,
  `orderTwo_dvd_iff_modEq`, `orderTwo_dvd_totient`, and `orderTwo_dvd_prime_sub_one`.
* `Papers.arxiv_1905_01765.IsWieferichPrime`: predicate for primes `p` satisfying
  `2 ^ (p - 1) ≡ 1 [MOD p ^ 2]`.
* `Papers.arxiv_1905_01765.isWieferichPrime_iff_orderTwo_eq`: characterization of odd
  Wieferich primes by `orderTwo p = orderTwo (p ^ 2)`.
* `Papers.arxiv_1905_01765.orderTwo_pow_succ_eq_or_mul`,
  `Papers.arxiv_1905_01765.orderTwo_pow_succ_succ_of_mul`,
  `Papers.arxiv_1905_01765.orderTwo_pow_of_not_wieferich`: behavior of `orderTwo (p ^ k)`
  along prime powers and exact growth for odd non-Wieferich primes.
* `Papers.arxiv_1905_01765.lem_leg_formula`: characterization of the indices `j ≤ p ^ k` with
  `¬ p ^ s ∣ (p ^ k).choose j` for `1 ≤ s ≤ k`, together with
  `filter_not_pow_dvd_choose_prime_pow_zero` for the empty `s = 0` boundary case.
* `Papers.arxiv_1905_01765.lem_darij_nat`, `Papers.arxiv_1905_01765.lem_darij_not_dvd`,
  `Papers.arxiv_1905_01765.ratChoose`, `Papers.arxiv_1905_01765.lem_darij`:
  Grinberg–Reiner binomial congruence modulo `p ^ (n.factorization p)` via cyclic group actions.
* `Papers.arxiv_1905_01765.lem_babbage`, `Papers.arxiv_1905_01765.lem_wolstenholme`:
  binomial congruences modulo `p ^ 2` and `p ^ 3` deduced from `lem_darij_nat`.

## Source correspondence

* Definition 4.2: `orderTwo`, `orderTwo_def`, `orderTwo_pos`, `pow_orderTwo_eq_one`,
  `orderTwo_dvd_iff_pow_eq_one`, `orderTwo_dvd_iff_modEq`, `orderTwo_dvd_totient`,
  `orderTwo_dvd_prime_sub_one`.
* Definition 4.4: `IsWieferichPrime`, `isWieferichPrime_iff`.
* Lemma 4.5: `isWieferichPrime_iff_orderTwo_eq`.
* Proposition 4.6: `orderTwo_pow_succ_eq_or_mul` (1), `orderTwo_pow_succ_succ_of_mul` (2),
  `orderTwo_pow_of_not_wieferich` (3).
* Lemma 5.5: `lem_leg_formula`, `not_pow_dvd_choose_prime_pow_iff`,
  `filter_not_pow_dvd_choose_prime_pow_zero`.
* Lemma 5.6: `lem_darij_nat`, `lem_darij_not_dvd`, `ratChoose`, `lem_darij`.
* Lemma 5.7: `lem_babbage`.
* Lemma 5.8: `lem_wolstenholme`.
-/

@[expose] public section

namespace Papers.arxiv_1905_01765

/-! ### Order of 2 and Wieferich primes -/

/-- The multiplicative order of `2` modulo `m`, defined as `orderOf (2 : ZMod m)`.
For odd `m ≥ 1`, `2` is a unit modulo `m` so `0 < orderTwo m`. -/
noncomputable def orderTwo (m : ℕ) : ℕ := orderOf (2 : ZMod m)

lemma orderTwo_def (m : ℕ) : orderTwo m = orderOf (2 : ZMod m) := rfl

@[simp]
lemma orderTwo_one : orderTwo 1 = 1 := by
  simp [orderTwo_def, Subsingleton.elim (2 : ZMod 1) 1]

lemma orderTwo_pos {m : ℕ} (hm : Odd m) : 0 < orderTwo m := by
  have hcop : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr hm.not_two_dvd_nat
  rw [orderTwo_def, orderOf_pos_iff, isOfFinOrder_iff_pow_eq_one]
  refine ⟨m.totient, Nat.totient_pos.mpr hm.pos, ?_⟩
  rw [← Nat.cast_two, ← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
  exact Nat.ModEq.pow_totient hcop

@[simp]
lemma pow_orderTwo_eq_one (m : ℕ) : (2 : ZMod m) ^ orderTwo m = 1 :=
  pow_orderOf_eq_one (2 : ZMod m)

lemma two_pow_orderTwo_modEq_one (m : ℕ) : 2 ^ orderTwo m ≡ 1 [MOD m] := by
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  exact pow_orderTwo_eq_one m

lemma orderTwo_dvd_iff_pow_eq_one (m k : ℕ) : orderTwo m ∣ k ↔ (2 : ZMod m) ^ k = 1 :=
  orderOf_dvd_iff_pow_eq_one

lemma orderTwo_dvd_iff_modEq (m k : ℕ) : orderTwo m ∣ k ↔ 2 ^ k ≡ 1 [MOD m] := by
  rw [orderTwo_dvd_iff_pow_eq_one, ← ZMod.natCast_eq_natCast_iff, Nat.cast_pow,
    Nat.cast_ofNat, Nat.cast_one]

lemma orderTwo_dvd_of_dvd {d m : ℕ} (h : d ∣ m) : orderTwo d ∣ orderTwo m :=
  (orderTwo_dvd_iff_modEq d (orderTwo m)).2 ((two_pow_orderTwo_modEq_one m).of_dvd h)

lemma orderTwo_dvd_totient {m : ℕ} (hm : Odd m) : orderTwo m ∣ m.totient := by
  have hcop : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr hm.not_two_dvd_nat
  exact (orderTwo_dvd_iff_modEq m m.totient).2 (Nat.ModEq.pow_totient hcop)

lemma orderTwo_dvd_prime_sub_one {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    orderTwo p ∣ p - 1 := by
  simpa [Nat.totient_prime hp] using orderTwo_dvd_totient (hp.odd_of_ne_two hp2)

/-- A prime `p` is a *Wieferich prime* if `2 ^ (p - 1) ≡ 1 [MOD p ^ 2]`. -/
def IsWieferichPrime (p : ℕ) : Prop :=
  p.Prime ∧ (2 : ZMod (p ^ 2)) ^ (p - 1) = 1

lemma isWieferichPrime_def (p : ℕ) :
    IsWieferichPrime p ↔ p.Prime ∧ (2 : ZMod (p ^ 2)) ^ (p - 1) = 1 :=
  Iff.rfl

lemma isWieferichPrime_iff (p : ℕ) :
    IsWieferichPrime p ↔ p.Prime ∧ 2 ^ (p - 1) ≡ 1 [MOD p ^ 2] := by
  rw [isWieferichPrime_def, ← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_one]

lemma isWieferichPrime_iff_orderTwo_dvd (p : ℕ) :
    IsWieferichPrime p ↔ p.Prime ∧ orderTwo (p ^ 2) ∣ p - 1 := by
  rw [isWieferichPrime_def, orderTwo_dvd_iff_pow_eq_one]

lemma not_isWieferichPrime_two : ¬ IsWieferichPrime 2 := by
  rw [isWieferichPrime_iff]
  decide

private lemma one_add_mul_pow_pow_modEq_one {p k m : ℕ} (hk : 1 ≤ k) :
    (1 + m * p ^ k) ^ p ≡ 1 [MOD p ^ (k + 1)] := by
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_mul,
    Nat.cast_pow, add_comm 1, add_pow]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj0
    rcases Nat.eq_or_lt_of_le (Nat.pos_of_ne_zero hj0) with rfl | hj2
    · simp only [pow_one, Nat.choose_one_right]
      have hz : ((m * p ^ k * p : ℕ) : ZMod (p ^ (k + 1))) = 0 := by
        rw [ZMod.natCast_eq_zero_iff]
        exact ⟨m, by rw [pow_succ]; ring⟩
      simpa [Nat.cast_mul, Nat.cast_pow, mul_assoc] using hz
    · have hkj : k + 1 ≤ k * j := by nlinarith
      have hpow : ((p ^ (k * j) : ℕ) : ZMod (p ^ (k + 1))) = 0 := by
        rw [ZMod.natCast_eq_zero_iff]
        exact pow_dvd_pow p hkj
      have hpow' : (p : ZMod (p ^ (k + 1))) ^ (k * j) = 0 := by
        simpa [Nat.cast_pow] using hpow
      rw [mul_pow, ← pow_mul, hpow', mul_zero, zero_mul, zero_mul]
  · intro h0
    simp at h0

private lemma one_add_mul_pow_pow_modEq_add {p k m : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hk : 1 ≤ k) :
    (1 + m * p ^ k) ^ p ≡ 1 + m * p ^ (k + 1) [MOD p ^ (k + 2)] := by
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_add,
    Nat.cast_one, Nat.cast_mul, Nat.cast_pow, add_comm (1 : ZMod (p ^ (k + 2))), add_pow]
  obtain ⟨q, hq⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
  have hrange : Finset.range (p + 1) = Finset.range (q + 1 + 2) := by
    rw [hq]
  rw [hrange, Finset.sum_range_succ', Finset.sum_range_succ']
  have h0 : (m * p ^ k : ZMod (p ^ (k + 2))) ^ 0 * 1 ^ (p - 0) *
      (p.choose 0 : ZMod (p ^ (k + 2))) = 1 := by simp
  have h1 : (m * p ^ k : ZMod (p ^ (k + 2))) ^ (0 + 1) * 1 ^ (p - (0 + 1)) *
      (p.choose (0 + 1) : ZMod (p ^ (k + 2))) = (m * p ^ (k + 1) : ℕ) := by
    simp only [zero_add, pow_one, one_pow, mul_one, Nat.choose_one_right, Nat.cast_mul,
      Nat.cast_pow]
    rw [pow_succ]
    ring
  have htail : ∑ x ∈ Finset.range (q + 1),
      (m * p ^ k : ZMod (p ^ (k + 2))) ^ (x + 1 + 1) * 1 ^ (p - (x + 1 + 1)) *
        (p.choose (x + 1 + 1) : ZMod (p ^ (k + 2))) = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    rcases x with _ | x
    · have hdvd2 : p ∣ p.choose 2 := hp.dvd_choose_self (by decide) hp2
      have hdiv : p ^ (k + 2) ∣ m ^ 2 * p ^ (2 * k) * p.choose 2 := by
        obtain ⟨c, hc⟩ := hdvd2
        rw [hc]
        refine ⟨m ^ 2 * p ^ (2 * k - (k + 1)) * c, ?_⟩
        have hpow : p ^ (2 * k) * p = p ^ (k + 2) * p ^ (2 * k - (k + 1)) := by
          rw [← pow_succ, ← pow_add]
          congr 1
          omega
        calc
          m ^ 2 * p ^ (2 * k) * (p * c)
            = m ^ 2 * (p ^ (2 * k) * p) * c := by ring
          _ = m ^ 2 * (p ^ (k + 2) * p ^ (2 * k - (k + 1))) * c := by rw [hpow]
          _ = p ^ (k + 2) * (m ^ 2 * p ^ (2 * k - (k + 1)) * c) := by ring
      have hz : ((m ^ 2 * p ^ (2 * k) * p.choose 2 : ℕ) : ZMod (p ^ (k + 2))) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).2 hdiv
      have h2k : k * 2 = 2 * k := mul_comm k 2
      simpa [mul_pow, ← pow_mul, h2k, Nat.cast_mul, Nat.cast_pow, mul_assoc] using hz
    · have hkj : k + 2 ≤ k * (x + 3) := by nlinarith
      have hpow : ((p ^ (k * (x + 3)) : ℕ) : ZMod (p ^ (k + 2))) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).2 (pow_dvd_pow _ hkj)
      have hpow' : (p : ZMod (p ^ (k + 2))) ^ (k * (x + 3)) = 0 := by
        simpa [Nat.cast_pow] using hpow
      rw [show x + 1 + 1 + 1 = x + 3 by ring, mul_pow, ← pow_mul, hpow', mul_zero,
        zero_mul, zero_mul]
  rw [htail, zero_add, h1, h0]
  push_cast
  ring

/-- For an odd prime `p` and `k ≥ 1`, `orderTwo (p ^ (k + 1))` equals either `orderTwo (p ^ k)`
or `p * orderTwo (p ^ k)`. -/
theorem orderTwo_pow_succ_eq_or_mul {p k : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hk : 1 ≤ k) :
    orderTwo (p ^ (k + 1)) = orderTwo (p ^ k) ∨
      orderTwo (p ^ (k + 1)) = p * orderTwo (p ^ k) := by
  have hp_odd : Odd p := hp.odd_of_ne_two hp2.ne'
  set a := orderTwo (p ^ k)
  set b := orderTwo (p ^ (k + 1))
  have ha_pos : 0 < a := orderTwo_pos hp_odd.pow
  have hdvd1 : a ∣ b := orderTwo_dvd_of_dvd (pow_dvd_pow p (Nat.le_succ k))
  have ha_mod : 2 ^ a ≡ 1 [MOD p ^ k] := two_pow_orderTwo_modEq_one (p ^ k)
  obtain ⟨m, hm⟩ := (Nat.modEq_iff_dvd' Nat.one_le_two_pow).1 ha_mod.symm
  have h2a : 2 ^ a = 1 + m * p ^ k := by
    calc
      2 ^ a = 1 + (2 ^ a - 1) := (Nat.add_sub_cancel' Nat.one_le_two_pow).symm
      _ = 1 + m * p ^ k := by rw [hm, mul_comm]
  have hpow : 2 ^ (p * a) ≡ 1 [MOD p ^ (k + 1)] := by
    rw [mul_comm, pow_mul, h2a]
    exact one_add_mul_pow_pow_modEq_one hk
  have hdvd2 : b ∣ p * a := (orderTwo_dvd_iff_modEq (p ^ (k + 1)) (p * a)).2 hpow
  obtain ⟨c, hc⟩ := hdvd1
  have hc_dvd : c ∣ p := by
    rw [hc, mul_comm a c] at hdvd2
    exact (Nat.mul_dvd_mul_iff_right ha_pos).1 hdvd2
  rcases hp.eq_one_or_self_of_dvd c hc_dvd with rfl | rfl
  · exact Or.inl (by omega)
  · exact Or.inr (by rw [hc, mul_comm])

/-- Characterization of odd Wieferich primes via `orderTwo p = orderTwo (p ^ 2)`. -/
theorem isWieferichPrime_iff_orderTwo_eq {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    IsWieferichPrime p ↔ orderTwo p = orderTwo (p ^ 2) := by
  constructor
  · intro hw
    have hdvd : orderTwo (p ^ 2) ∣ p - 1 := (isWieferichPrime_iff_orderTwo_dvd p).1 hw |>.2
    rcases orderTwo_pow_succ_eq_or_mul hp hp2 (le_refl 1) with h | h
    · simpa [pow_one] using h.symm
    · exfalso
      rw [pow_one] at h
      have hpdvd : p ∣ orderTwo (p ^ 2) := ⟨orderTwo p, h⟩
      have hdiv : p ∣ p - 1 := hpdvd.trans hdvd
      have hle : p ≤ p - 1 := Nat.le_of_dvd (by omega) hdiv
      omega
  · intro heq
    rw [isWieferichPrime_iff_orderTwo_dvd]
    refine ⟨hp, ?_⟩
    rw [← heq]
    exact orderTwo_dvd_prime_sub_one hp hp2.ne'

/-- Once `orderTwo (p ^ (k + 1)) = p * orderTwo (p ^ k)` for an odd prime `p` and `k ≥ 1`,
the order keeps multiplying by `p` at the next step:
`orderTwo (p ^ (k + 2)) = p * orderTwo (p ^ (k + 1))`. -/
theorem orderTwo_pow_succ_succ_of_mul {p k : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hk : 1 ≤ k)
    (hstep : orderTwo (p ^ (k + 1)) = p * orderTwo (p ^ k)) :
    orderTwo (p ^ (k + 2)) = p * orderTwo (p ^ (k + 1)) := by
  have hp_odd : Odd p := hp.odd_of_ne_two hp2.ne'
  set a := orderTwo (p ^ k)
  have ha_pos : 0 < a := orderTwo_pos hp_odd.pow
  have hnot_mod : ¬ (2 ^ a ≡ 1 [MOD p ^ (k + 1)]) := by
    intro hmod
    have hdvd : orderTwo (p ^ (k + 1)) ∣ a := (orderTwo_dvd_iff_modEq _ _).2 hmod
    rw [hstep] at hdvd
    have hle : p * a ≤ a := Nat.le_of_dvd ha_pos hdvd
    nlinarith
  have ha_mod : 2 ^ a ≡ 1 [MOD p ^ k] := two_pow_orderTwo_modEq_one (p ^ k)
  obtain ⟨m, hm⟩ := (Nat.modEq_iff_dvd' Nat.one_le_two_pow).1 ha_mod.symm
  have h2a : 2 ^ a = 1 + m * p ^ k := by
    calc
      2 ^ a = 1 + (2 ^ a - 1) := (Nat.add_sub_cancel' Nat.one_le_two_pow).symm
      _ = 1 + m * p ^ k := by rw [hm, mul_comm]
  have hpm : ¬ p ∣ m := by
    intro ⟨t, ht⟩
    apply hnot_mod
    rw [h2a, ht, show p * t * p ^ k = t * p ^ (k + 1) by rw [pow_succ]; ring]
    rw [Nat.ModEq.comm, Nat.modEq_iff_dvd' (Nat.le_add_right 1 _)]
    exact ⟨t, by rw [Nat.add_sub_cancel_left, mul_comm]⟩
  have hpow : 2 ^ (p * a) ≡ 1 + m * p ^ (k + 1) [MOD p ^ (k + 2)] := by
    rw [mul_comm, pow_mul, h2a]
    exact one_add_mul_pow_pow_modEq_add hp hp2 hk
  have hne_mod : ¬ (2 ^ (p * a) ≡ 1 [MOD p ^ (k + 2)]) := by
    intro hmod
    have hmod' : 1 + m * p ^ (k + 1) ≡ 1 [MOD p ^ (k + 2)] := hpow.symm.trans hmod
    have hdvd : p ^ (k + 2) ∣ m * p ^ (k + 1) := by
      have := (Nat.modEq_iff_dvd' (Nat.le_add_right 1 _)).1 hmod'.symm
      simpa using this
    rw [pow_succ'] at hdvd
    have hpm' : p ∣ m := (Nat.mul_dvd_mul_iff_right (pow_pos hp.pos (k + 1))).1 hdvd
    exact hpm hpm'
  have hne : orderTwo (p ^ (k + 2)) ≠ orderTwo (p ^ (k + 1)) := by
    intro heq
    apply hne_mod
    rw [← orderTwo_dvd_iff_modEq, heq, hstep]
  rcases orderTwo_pow_succ_eq_or_mul hp hp2 (by omega : 1 ≤ k + 1) with h | h
  · exact absurd h hne
  · exact h

/-- Auxiliary induction: if `1 ≤ N` and `orderTwo (p ^ (N + 1)) = p * orderTwo (p ^ N)`,
then `orderTwo (p ^ (N + j)) = p ^ j * orderTwo (p ^ N)` for all `j : ℕ`. -/
lemma orderTwo_pow_add_of_mul {p N : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hN : 1 ≤ N)
    (hstep : orderTwo (p ^ (N + 1)) = p * orderTwo (p ^ N)) :
    ∀ j : ℕ, orderTwo (p ^ (N + j)) = p ^ j * orderTwo (p ^ N) := by
  have hconj : ∀ j : ℕ,
      orderTwo (p ^ (N + j)) = p ^ j * orderTwo (p ^ N) ∧
        orderTwo (p ^ (N + j + 1)) = p * orderTwo (p ^ (N + j)) := by
    intro j
    induction j with
    | zero => simpa using hstep
    | succ j ih =>
      refine ⟨?_, ?_⟩
      · rw [show N + (j + 1) = N + j + 1 by ring, ih.2, ih.1, pow_succ', mul_assoc]
      · exact orderTwo_pow_succ_succ_of_mul hp hp2 (Nat.le_trans hN (Nat.le_add_right N j)) ih.2
  exact fun j => (hconj j).1

/-- For an odd non-Wieferich prime `p` and `k ≥ 1`,
`orderTwo (p ^ k) = p ^ (k - 1) * orderTwo p`. -/
theorem orderTwo_pow_of_not_wieferich {p k : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hnw : ¬ IsWieferichPrime p) (hk : 1 ≤ k) :
    orderTwo (p ^ k) = p ^ (k - 1) * orderTwo p := by
  have hne : orderTwo p ≠ orderTwo (p ^ 2) :=
    (isWieferichPrime_iff_orderTwo_eq hp hp2).not.1 hnw
  have hstep1 : orderTwo (p ^ 2) = p * orderTwo p := by
    rcases orderTwo_pow_succ_eq_or_mul hp hp2 (le_refl 1) with h | h
    · exact absurd (by simpa [pow_one] using h.symm) hne
    · simpa [pow_one] using h
  have h := orderTwo_pow_add_of_mul hp hp2 (le_refl 1) (by simpa [pow_one] using hstep1) (k - 1)
  simpa [pow_one, Nat.add_sub_cancel' hk] using h

/-! ### Binomial congruences -/

/-- Exact divisibility characterization for `¬ p ^ s ∣ (p ^ k).choose j` when `1 ≤ s ≤ k` and
`j ≤ p ^ k`. -/
theorem not_pow_dvd_choose_prime_pow_iff {p k s j : ℕ} (hp : p.Prime) (hs : 1 ≤ s) (hsk : s ≤ k)
    (hj : j ≤ p ^ k) :
    ¬ p ^ s ∣ (p ^ k).choose j ↔ p ^ (k - s + 1) ∣ j := by
  rcases eq_or_ne j 0 with rfl | hj0
  · simp only [Nat.choose_zero_right, dvd_zero, iff_true]
    exact mt (Nat.le_of_dvd Nat.zero_lt_one) (not_le_of_gt (one_lt_pow₀ hp.one_lt (by omega)))
  · have hpos : (p ^ k).choose j ≠ 0 := (Nat.choose_pos hj).ne'
    have hsum := Nat.factorization_choose_prime_pow_add_factorization hp hj hj0
    rw [hp.pow_dvd_iff_le_factorization hpos, hp.pow_dvd_iff_le_factorization hj0, not_le]
    omega

/-- Boundary case `s = 0` of `lem_leg_formula`: `p ^ 0 = 1` divides every binomial coefficient,
so the filtered set is empty. -/
theorem filter_not_pow_dvd_choose_prime_pow_zero (p k : ℕ) :
    (Finset.range (p ^ k + 1)).filter (fun j => ¬ p ^ 0 ∣ (p ^ k).choose j) = ∅ := by
  ext j
  simp

/-- Characterization of the indices `j ∈ {0, ..., p ^ k}` such that
`¬ p ^ s ∣ (p ^ k).choose j` for a prime `p` and `1 ≤ s ≤ k` (Lemma 5.5): they are precisely
`m * p ^ (k - s + 1)` for `0 ≤ m ≤ p ^ (s - 1)`. -/
theorem lem_leg_formula {p k s : ℕ} (hp : p.Prime) (hs : 1 ≤ s) (hsk : s ≤ k) :
    (Finset.range (p ^ k + 1)).filter (fun j => ¬ p ^ s ∣ (p ^ k).choose j) =
      (Finset.range (p ^ (s - 1) + 1)).image (fun m => m * p ^ (k - s + 1)) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, Finset.mem_image]
  constructor
  · rintro ⟨hj, hndvd⟩
    have hdvd : p ^ (k - s + 1) ∣ j :=
      (not_pow_dvd_choose_prime_pow_iff hp hs hsk hj).1 hndvd
    obtain ⟨m, rfl⟩ := hdvd
    have hpow_eq : p ^ k = p ^ (s - 1) * p ^ (k - s + 1) := by
      rw [← pow_add]
      congr 1
      omega
    have hm_le : m ≤ p ^ (s - 1) := by
      rw [hpow_eq, mul_comm (p ^ (k - s + 1)) m] at hj
      exact Nat.le_of_mul_le_mul_right hj (pow_pos hp.pos _)
    exact ⟨m, hm_le, mul_comm m _⟩
  · rintro ⟨m, hm, rfl⟩
    have hpow_eq : p ^ k = p ^ (s - 1) * p ^ (k - s + 1) := by
      rw [← pow_add]
      congr 1
      omega
    have hj : m * p ^ (k - s + 1) ≤ p ^ k := by
      rw [hpow_eq]
      exact Nat.mul_le_mul_right _ hm
    exact ⟨hj, (not_pow_dvd_choose_prime_pow_iff hp hs hsk hj).2 (dvd_mul_left _ _)⟩

/-! #### Grinberg–Reiner congruence via cyclic group actions -/

private def darijShiftBase (p v M : ℕ) (hdiv : p ^ v ∣ M) :
    { f : ℤ →+ ZMod M // f (p ^ v) = 0 } :=
  ⟨(AddMonoidHom.mulRight ((M / p ^ v : ℕ) : ZMod M)).comp (Int.castAddHom (ZMod M)), by
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.mulRight_apply,
      Int.coe_castAddHom]
    rw [Int.cast_pow, Int.cast_natCast, ← Nat.cast_pow, ← Nat.cast_mul,
      Nat.mul_div_cancel' hdiv, ZMod.natCast_self]⟩

private def darijShiftHom (p v M : ℕ) (hdiv : p ^ v ∣ M) : ZMod (p ^ v) →+ ZMod M :=
  ZMod.lift (p ^ v) (darijShiftBase p v M hdiv)

private lemma darijShiftHom_natCast (p v M : ℕ) (hdiv : p ^ v ∣ M) (k : ℕ) :
    darijShiftHom p v M hdiv (k : ZMod (p ^ v)) = ((k * (M / p ^ v) : ℕ) : ZMod M) := by
  have h := ZMod.lift_coe (p ^ v) (darijShiftBase p v M hdiv) (k : ℤ)
  simpa [darijShiftHom, darijShiftBase, Nat.cast_mul] using h

private def modProdEquiv (M' p : ℕ) (hM' : 0 < M') (hp : 0 < p) :
    ZMod M' × Fin p ≃ ZMod (M' * p) where
  toFun yk := ((yk.1.val + M' * yk.2.val : ℕ) : ZMod (M' * p))
  invFun x :=
    let : NeZero M' := ⟨hM'.ne'⟩
    ((x.val % M' : ℕ), ⟨x.val / M', Nat.div_lt_of_lt_mul (by
      have : NeZero (M' * p) := ⟨(Nat.mul_pos hM' hp).ne'⟩
      simpa [mul_comm] using x.val_lt)⟩)
  left_inv yk := by
    rcases yk with ⟨y, k⟩
    have : NeZero M' := ⟨hM'.ne'⟩
    have : NeZero (M' * p) := ⟨(Nat.mul_pos hM' hp).ne'⟩
    have hlt : y.val + M' * k.val < M' * p := by
      have hy : y.val < M' := y.val_lt
      have hk : k.val + 1 ≤ p := k.isLt
      nlinarith
    have hval : (((y.val + M' * k.val : ℕ) : ZMod (M' * p)).val) = y.val + M' * k.val :=
      ZMod.val_natCast_of_lt hlt
    ext
    · simp only [hval, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt y.val_lt,
        ZMod.natCast_zmod_val]
    · simp only [hval]
      rw [Nat.add_mul_div_left _ _ hM', Nat.div_eq_of_lt y.val_lt, zero_add]
  right_inv x := by
    have : NeZero M' := ⟨hM'.ne'⟩
    have : NeZero (M' * p) := ⟨(Nat.mul_pos hM' hp).ne'⟩
    have hmod_lt : x.val % M' < M' := Nat.mod_lt _ hM'
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hmod_lt,
      Nat.mod_add_div, ZMod.natCast_zmod_val]

private lemma modProdEquiv_add_one (M' p : ℕ) (hM' : 0 < M') (hp : 0 < p) (y : ZMod M')
    (k : Fin p) :
    modProdEquiv M' p hM' hp (y, ⟨(k.val + 1) % p, Nat.mod_lt _ hp⟩) =
      modProdEquiv M' p hM' hp (y, k) + (M' : ZMod (M' * p)) := by
  simp only [modProdEquiv, Equiv.coe_fn_mk]
  rcases Nat.lt_or_ge (k.val + 1) p with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt]
    push_cast
    ring
  · have hk : k.val + 1 = p := Nat.le_antisymm k.isLt hge
    rw [hk, Nat.mod_self, mul_zero, add_zero, Nat.cast_add, add_assoc]
    have heq : M' * k.val + M' = M' * p := by
      calc
        M' * k.val + M' = M' * (k.val + 1) := by ring
        _ = M' * p := by rw [hk]
    rw [← Nat.cast_add, heq, ZMod.natCast_self, add_zero]

private lemma pow_sub_one_mem_of_ne_zero {p v : ℕ} (hp : p.Prime) (hv : 1 ≤ v)
    (H : AddSubgroup (ZMod (p ^ v))) {g : ZMod (p ^ v)} (hg : g ∈ H) (hg0 : g ≠ 0) :
    ((p ^ (v - 1) : ℕ) : ZMod (p ^ v)) ∈ H := by
  have : NeZero (p ^ v) := ⟨(pow_pos hp.pos v).ne'⟩
  have hval_pos : 0 < g.val := Nat.pos_of_ne_zero (fun h => hg0 (by
    rw [← ZMod.natCast_zmod_val g, h, Nat.cast_zero]))
  have hval_lt : g.val < p ^ v := g.val_lt
  set c := Nat.gcd g.val (p ^ v)
  have hc_dvd_pow : c ∣ p ^ v := Nat.gcd_dvd_right _ _
  have hc_le : c ≤ g.val := Nat.gcd_le_left _ hval_pos
  have hc_lt : c < p ^ v := lt_of_le_of_lt hc_le hval_lt
  obtain ⟨i, -, hi_eq⟩ := (Nat.dvd_prime_pow hp).1 hc_dvd_pow
  have hi_lt : i < v := by
    by_contra! hvi
    have : p ^ v ≤ c := by rw [hi_eq]; exact pow_right_mono₀ hp.one_lt.le hvi
    omega
  have hc_dvd_pred : c ∣ p ^ (v - 1) := by
    rw [hi_eq]
    exact pow_dvd_pow p (by omega)
  obtain ⟨k, hk⟩ := hc_dvd_pred
  have hbez : (c : ℤ) = (g.val : ℤ) * Nat.gcdA g.val (p ^ v) +
      (p ^ v : ℕ) * Nat.gcdB g.val (p ^ v) := Nat.gcd_eq_gcd_ab g.val (p ^ v)
  have hc_cast : (c : ZMod (p ^ v)) = Nat.gcdA g.val (p ^ v) • g := by
    have h1 := congr_arg (Int.cast : ℤ → ZMod (p ^ v)) hbez
    simp only [Int.cast_natCast, Int.cast_add, Int.cast_mul, ZMod.natCast_self, zero_mul,
      add_zero, ZMod.natCast_zmod_val, mul_comm g] at h1
    rwa [zsmul_eq_mul]
  have hc_mem : (c : ZMod (p ^ v)) ∈ H := by
    rw [hc_cast]
    exact H.zsmul_mem hg _
  have hpred_eq : ((p ^ (v - 1) : ℕ) : ZMod (p ^ v)) = k • (c : ZMod (p ^ v)) := by
    rw [hk, nsmul_eq_mul, Nat.cast_mul, mul_comm]
  rw [hpred_eq]
  exact H.nsmul_mem hc_mem k

private lemma card_subsets_split {M : ℕ} [NeZero M] (M' m : ℕ) :
    M.choose m =
      Fintype.card {S : Finset (ZMod M) //
        S.card = m ∧ S.image (· + (M' : ZMod M)) = S} +
      Fintype.card {S : Finset (ZMod M) //
        S.card = m ∧ S.image (· + (M' : ZMod M)) ≠ S} := by
  classical
  have htotal : Fintype.card {S : Finset (ZMod M) // S.card = m} = M.choose m := by
    have heq : {S : Finset (ZMod M) // S.card = m} ≃
        ↥((Finset.univ : Finset (ZMod M)).powersetCard m) :=
      Equiv.subtypeEquivRight (fun S => by simp [Finset.mem_powersetCard])
    rw [Fintype.card_congr heq, Fintype.card_coe, Finset.card_powersetCard,
      Finset.card_univ, ZMod.card]
  let P : {S : Finset (ZMod M) // S.card = m} → Prop :=
    fun S => S.1.image (· + (M' : ZMod M)) = S.1
  have h1 : {S : Finset (ZMod M) // S.card = m ∧ S.image (· + (M' : ZMod M)) = S} ≃
      {S : {S : Finset (ZMod M) // S.card = m} // P S} :=
    { toFun := fun S => ⟨⟨S.1, S.2.1⟩, S.2.2⟩
      invFun := fun S => ⟨S.1.1, S.1.2, S.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h2 : {S : Finset (ZMod M) // S.card = m ∧ S.image (· + (M' : ZMod M)) ≠ S} ≃
      {S : {S : Finset (ZMod M) // S.card = m} // ¬ P S} :=
    { toFun := fun S => ⟨⟨S.1, S.2.1⟩, S.2.2⟩
      invFun := fun S => ⟨S.1.1, S.1.2, S.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← htotal, Fintype.card_congr h1, Fintype.card_congr h2, Fintype.card_subtype_compl]
  have hle := Fintype.card_subtype_le P
  omega

private lemma card_noninvariant_subsets_dvd {n p m M : ℕ} [NeZero M]
    (hn : 0 < n) (hp : p.Prime) (hpn : p ∣ n) (hpvM : p ^ (n.factorization p) ∣ M) :
    let M' := M / p
    p ^ (n.factorization p) ∣
      Fintype.card {S : Finset (ZMod M) // S.card = m ∧ S.image (· + (M' : ZMod M)) ≠ S} := by
  classical
  intro M'
  set v := n.factorization p
  have hv : 1 ≤ v := (hp.pow_dvd_iff_le_factorization hn.ne').1 (by simpa using hpn)
  have : NeZero (p ^ v) := ⟨(pow_pos hp.pos v).ne'⟩
  set φ := darijShiftHom p v M hpvM
  set d := M / p ^ v
  have hM'_eq : M' = p ^ (v - 1) * d := by
    have h1 : M = p ^ v * d := (Nat.mul_div_cancel' hpvM).symm
    have h2 : p ^ v = p * p ^ (v - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hv]
    change M / p = p ^ (v - 1) * d
    rw [h1, h2, mul_assoc, Nat.mul_div_right _ hp.pos]
  have hφ_pred : φ ((p ^ (v - 1) : ℕ) : ZMod (p ^ v)) = (M' : ZMod M) := by
    rw [darijShiftHom_natCast, hM'_eq]
  let N := {S : Finset (ZMod M) // S.card = m ∧ S.image (· + (M' : ZMod M)) ≠ S}
  let act : ZMod (p ^ v) → N → N := fun g S =>
    ⟨S.1.image (· + φ g), by
      refine ⟨(Finset.card_image_of_injective _ (add_left_injective _)).trans S.2.1, ?_⟩
      intro heq
      apply S.2.2
      have hcomm : (S.1.image (· + φ g)).image (· + (M' : ZMod M)) =
          (S.1.image (· + (M' : ZMod M))).image (· + φ g) := by
        simp only [Finset.image_image]
        congr 1
        ext x
        simp only [Function.comp_apply]
        ring
      rw [hcomm] at heq
      have hinj : Function.Injective (fun T : Finset (ZMod M) => T.image (· + φ g)) := by
        intro T₁ T₂ hT
        ext x
        have hx := congr_arg (fun T => x + φ g ∈ T) hT
        simpa [Finset.mem_image] using hx
      exact hinj heq⟩
  let : VAdd (ZMod (p ^ v)) N := ⟨act⟩
  let : AddAction (ZMod (p ^ v)) N :=
    { zero_vadd := fun S => Subtype.ext (by
        change S.1.image (· + φ 0) = S.1
        simp)
      add_vadd := fun g₁ g₂ S => Subtype.ext (by
        change S.1.image (· + φ (g₁ + g₂)) = (S.1.image (· + φ g₂)).image (· + φ g₁)
        ext x
        simp only [Finset.mem_image, map_add]
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact ⟨y + φ g₂, ⟨y, hy, rfl⟩, by ring⟩
        · rintro ⟨w, ⟨z, hz, rfl⟩, rfl⟩
          exact ⟨z, hz, by ring⟩) }
  have hfree : ∀ (g : ZMod (p ^ v)) (S : N), g +ᵥ S = S → g = 0 := by
    intro g S hg
    by_contra hg0
    let H := AddAction.stabilizer (ZMod (p ^ v)) S
    have hmem : g ∈ H := hg
    have hpred := pow_sub_one_mem_of_ne_zero hp hv H hmem hg0
    have hpred_eq : ((p ^ (v - 1) : ℕ) : ZMod (p ^ v)) +ᵥ S = S := hpred
    apply S.2.2
    have hval := congr_arg Subtype.val hpred_eq
    change S.1.image (· + φ ((p ^ (v - 1) : ℕ) : ZMod (p ^ v))) = S.1 at hval
    rwa [hφ_pred] at hval
  let e := AddAction.selfEquivSigmaOrbits (ZMod (p ^ v)) N
  have horb : ∀ ω : Quotient (AddAction.orbitRel (ZMod (p ^ v)) N),
      Fintype.card (AddAction.orbit (ZMod (p ^ v)) ω.out) = p ^ v := by
    intro ω
    have heq : ZMod (p ^ v) ≃ AddAction.orbit (ZMod (p ^ v)) ω.out :=
      Equiv.ofBijective (fun g => ⟨g +ᵥ ω.out, g, rfl⟩)
        ⟨fun g₁ g₂ hg => by
          have hg' : g₁ +ᵥ ω.out = g₂ +ᵥ ω.out := congr_arg Subtype.val hg
          have hsub : (-g₂ + g₁) +ᵥ ω.out = ω.out := by
            rw [add_vadd, hg', ← add_vadd, neg_add_cancel, zero_vadd]
          have hzero := hfree _ _ hsub
          rwa [neg_add_eq_zero, eq_comm] at hzero,
         fun ⟨y, g, hg⟩ => ⟨g, Subtype.ext hg⟩⟩
    rw [← Fintype.card_congr heq, ZMod.card]
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp_rw [horb, Finset.sum_const, smul_eq_mul]
  exact dvd_mul_left _ _

private lemma prod_step_const_iff {M' p : ℕ} (hp : 0 < p) (U : Finset (ZMod M' × Fin p)) :
    (∀ z ∈ U, (z.1, ⟨(z.2.val + 1) % p, Nat.mod_lt _ hp⟩) ∈ U) ↔
      ∀ y k, (y, k) ∈ U ↔ (y, ⟨0, hp⟩) ∈ U := by
  let step : ZMod M' × Fin p → ZMod M' × Fin p := fun ⟨y, k⟩ =>
    (y, ⟨(k.val + 1) % p, Nat.mod_lt _ hp⟩)
  constructor
  · intro hstep y k
    have hiter : ∀ j : ℕ, ∀ y (k : Fin p), (y, k) ∈ U →
        (y, ⟨(k.val + j) % p, Nat.mod_lt _ hp⟩) ∈ U := by
      intro j
      induction j with
      | zero =>
        intro y k hk
        simpa [Nat.mod_eq_of_lt k.isLt] using hk
      | succ j ih =>
        intro y k hk
        simpa [step, Nat.add_mod_mod, add_assoc] using hstep _ (ih y k hk)
    constructor
    · intro hk
      have h1 := hiter (p - k.val) y k hk
      have hmod : (k.val + (p - k.val)) % p = 0 := by
        rw [Nat.add_sub_cancel' k.isLt.le, Nat.mod_self]
      simpa [hmod] using h1
    · intro h0
      simpa [Nat.mod_eq_of_lt k.isLt] using hiter k.val y ⟨0, hp⟩ h0
  · intro hconst ⟨y, k⟩ hyk
    exact (hconst y _).2 ((hconst y k).1 hyk)

private lemma prod_image_step_iff {M' p : ℕ} (hp : 0 < p) (U : Finset (ZMod M' × Fin p)) :
    U.image (fun z => (z.1, ⟨(z.2.val + 1) % p, Nat.mod_lt _ hp⟩)) = U ↔
      ∀ y k, (y, k) ∈ U ↔ (y, ⟨0, hp⟩) ∈ U := by
  let step : ZMod M' × Fin p → ZMod M' × Fin p := fun z =>
    (z.1, ⟨(z.2.val + 1) % p, Nat.mod_lt _ hp⟩)
  rw [← prod_step_const_iff hp U]
  constructor
  · intro hU z hz
    rw [← hU]
    exact Finset.mem_image_of_mem _ hz
  · intro hstep
    have hconst := (prod_step_const_iff hp U).1 hstep
    ext ⟨y, k⟩
    rw [Finset.mem_image]
    constructor
    · rintro ⟨⟨y', k'⟩, hk', heq⟩
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨hy_eq, _⟩
      rw [← hy_eq]
      exact (hconst y' k).2 ((hconst y' k').1 hk')
    · intro hyk
      refine ⟨(y, ⟨(k.val + (p - 1)) % p, Nat.mod_lt _ hp⟩),
        (hconst y _).2 ((hconst y k).1 hyk), ?_⟩
      simp only [Prod.mk.injEq, Fin.ext_iff]
      refine ⟨trivial, ?_⟩
      rw [Nat.mod_add_mod, show k.val + (p - 1) + 1 = k.val + p by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt k.isLt]

private lemma card_invariant_subsets_of_dvd {M M' p m : ℕ} [NeZero M] (hM : M = M' * p)
    (hM' : 0 < M') (hp : 0 < p) (hpm : p ∣ m) :
    Fintype.card {S : Finset (ZMod M) // S.card = m ∧ S.image (· + (M' : ZMod M)) = S} =
      M'.choose (m / p) := by
  subst hM
  have : NeZero M' := ⟨hM'.ne'⟩
  let e := modProdEquiv M' p hM' hp
  let step : ZMod M' × Fin p → ZMod M' × Fin p := fun z =>
    (z.1, ⟨(z.2.val + 1) % p, Nat.mod_lt _ hp⟩)
  have he_step : ∀ z, e (step z) = e z + (M' : ZMod (M' * p)) := fun ⟨y, k⟩ =>
    modProdEquiv_add_one M' p hM' hp y k
  let F₁ := {S : Finset (ZMod (M' * p)) // S.card = m ∧ S.image (· + (M' : ZMod (M' * p))) = S}
  let F₂ := {U : Finset (ZMod M' × Fin p) // U.card = m ∧ ∀ y k, (y, k) ∈ U ↔ (y, ⟨0, hp⟩) ∈ U}
  let F₃ := {T : Finset (ZMod M') // T.card = m / p}
  have e₁₂ : F₁ ≃ F₂ :=
    { toFun := fun S => ⟨S.1.image e.symm, by
        refine ⟨Finset.card_image_of_injective _ e.symm.injective |>.trans S.2.1, ?_⟩
        rw [← prod_image_step_iff hp]
        ext z
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨w, ⟨x, hx, rfl⟩, rfl⟩
          refine ⟨e (step (e.symm x)), ?_, by simp only [step, Equiv.symm_apply_apply]⟩
          rw [he_step, Equiv.apply_symm_apply, ← S.2.2]
          exact Finset.mem_image_of_mem _ hx
        · rintro ⟨x, hx, rfl⟩
          have hx' : x ∈ S.1.image (· + (M' : ZMod (M' * p))) := S.2.2.symm ▸ hx
          rw [Finset.mem_image] at hx'
          obtain ⟨x₀, hx₀, hx₀eq⟩ := hx'
          refine ⟨e.symm x₀, ⟨x₀, hx₀, rfl⟩, ?_⟩
          apply e.injective
          rw [Equiv.apply_symm_apply, he_step, Equiv.apply_symm_apply, hx₀eq]⟩
      invFun := fun U => ⟨U.1.image e, by
        refine ⟨Finset.card_image_of_injective _ e.injective |>.trans U.2.1, ?_⟩
        have hUstep : U.1.image step = U.1 := (prod_image_step_iff hp U.1).2 U.2.2
        ext x
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
          refine ⟨step z, ?_, he_step z⟩
          rw [← hUstep]
          exact Finset.mem_image_of_mem _ hz
        · rintro ⟨z, hz, rfl⟩
          have hz' : z ∈ U.1.image step := hUstep.symm ▸ hz
          rw [Finset.mem_image] at hz'
          obtain ⟨z₀, hz₀, rfl⟩ := hz'
          exact ⟨e z₀, ⟨z₀, hz₀, rfl⟩, (he_step z₀).symm⟩⟩
      left_inv := fun S => Subtype.ext (by simp [Finset.image_image])
      right_inv := fun U => Subtype.ext (by simp [Finset.image_image]) }
  have e₂₃ : F₂ ≃ F₃ :=
    { toFun := fun U => ⟨Finset.univ.filter (fun y => (y, ⟨0, hp⟩) ∈ U.1), by
        have hUeq : U.1 = (Finset.univ.filter (fun y => (y, ⟨0, hp⟩) ∈ U.1)) ×ˢ Finset.univ := by
          ext ⟨y, k⟩
          simp [U.2.2 y k]
        have hcard : U.1.card = (Finset.univ.filter (fun y => (y, ⟨0, hp⟩) ∈ U.1)).card * p := by
          conv_lhs => rw [hUeq]
          rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
        rw [U.2.1] at hcard
        exact Nat.eq_div_of_mul_eq_left hp.ne' hcard.symm⟩
      invFun := fun T => ⟨T.1 ×ˢ Finset.univ, by
        refine ⟨?_, ?_⟩
        · rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, T.2]
          exact Nat.div_mul_cancel hpm
        · intro y k
          simp⟩
      left_inv := fun U => Subtype.ext (by
        ext ⟨y, k⟩
        simp [U.2.2 y k])
      right_inv := fun T => Subtype.ext (by
        ext y
        simp) }
  have e₃₄ : F₃ ≃ ↥((Finset.univ : Finset (ZMod M')).powersetCard (m / p)) :=
    Equiv.subtypeEquivRight (fun T => by simp [Finset.mem_powersetCard])
  rw [Fintype.card_congr (e₁₂.trans (e₂₃.trans e₃₄)), Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_univ, ZMod.card]

private lemma card_invariant_subsets_of_not_dvd {M M' p m : ℕ} [NeZero M] (hM : M = M' * p)
    (hM' : 0 < M') (hp : 0 < p) (hpm : ¬ p ∣ m) :
    IsEmpty {S : Finset (ZMod M) // S.card = m ∧ S.image (· + (M' : ZMod M)) = S} := by
  subst hM
  refine ⟨fun S => ?_⟩
  have : NeZero M' := ⟨hM'.ne'⟩
  let e := modProdEquiv M' p hM' hp
  let U := S.1.image e.symm
  have he_step : ∀ y k,
      e (y, ⟨(k.val + 1) % p, Nat.mod_lt _ hp⟩) = e (y, k) + (M' : ZMod (M' * p)) :=
    modProdEquiv_add_one M' p hM' hp
  have hstep_mem : ∀ z ∈ U, (z.1, ⟨(z.2.val + 1) % p, Nat.mod_lt _ hp⟩) ∈ U := by
    intro ⟨y, k⟩ hz
    rw [Finset.mem_image] at hz ⊢
    obtain ⟨x, hx, hxeq⟩ := hz
    refine ⟨x + (M' : ZMod (M' * p)), S.2.2 ▸ Finset.mem_image_of_mem _ hx, ?_⟩
    apply e.injective
    have hxeq' : x = e (y, k) := by rw [← hxeq, Equiv.apply_symm_apply]
    rw [Equiv.apply_symm_apply, he_step, ← hxeq']
  have hconst := (prod_step_const_iff hp U).1 hstep_mem
  have hUeq : U = (Finset.univ.filter (fun y => (y, ⟨0, hp⟩) ∈ U)) ×ˢ Finset.univ := by
    ext ⟨y, k⟩
    simp [hconst y k]
  have hcard : m = (Finset.univ.filter (fun y => (y, ⟨0, hp⟩) ∈ U)).card * p := by
    rw [← S.2.1, ← Finset.card_image_of_injective S.1 e.symm.injective]
    change U.card = _
    conv_lhs => rw [hUeq]
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
  exact hpm ⟨_, by rw [hcard, mul_comm]⟩

/-- Grinberg–Reiner binomial congruence in the natural-number case `p ∣ m`:
for `0 < n`, prime `p ∣ n`, `q : ℕ`, and `p ∣ m`,
`(q * n).choose m ≡ (q * n / p).choose (m / p) [MOD p ^ (n.factorization p)]`. -/
theorem lem_darij_nat {n p q m : ℕ} (hn : 0 < n) (hp : p.Prime) (hpn : p ∣ n) (hpm : p ∣ m) :
    (q * n).choose m ≡ (q * n / p).choose (m / p) [MOD p ^ (n.factorization p)] := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [Nat.ModEq.rfl]
    · obtain ⟨k, rfl⟩ := hpm
      have hk : 0 < k := Nat.pos_of_mul_pos_left hm
      simp [Nat.mul_div_right _ hp.pos, Nat.choose_eq_zero_of_lt hm,
        Nat.choose_eq_zero_of_lt hk, Nat.ModEq.rfl]
  · set M := q * n
    set M' := M / p
    have hpM : p ∣ M := dvd_mul_of_dvd_right hpn q
    have hM_eq : M = M' * p := (Nat.div_mul_cancel hpM).symm
    have hM_pos : 0 < M := Nat.mul_pos hq hn
    have hM'_pos : 0 < M' := Nat.div_pos (Nat.le_of_dvd hM_pos hpM) hp.pos
    have : NeZero M := ⟨hM_pos.ne'⟩
    have hpvM : p ^ n.factorization p ∣ M := dvd_mul_of_dvd_right (Nat.ordProj_dvd n p) q
    have hinv := card_invariant_subsets_of_dvd hM_eq hM'_pos hp.pos hpm
    obtain ⟨t, ht⟩ := card_noninvariant_subsets_dvd (m := m) hn hp hpn hpvM
    rw [card_subsets_split M' m, hinv, ht]
    rw [Nat.ModEq, Nat.add_mul_mod_self_left]

/-- Grinberg–Reiner binomial congruence in the case `¬ p ∣ m`:
for `0 < n`, prime `p ∣ n`, `q : ℕ`, and `¬ p ∣ m`,
`p ^ (n.factorization p) ∣ (q * n).choose m`. -/
theorem lem_darij_not_dvd {n p q m : ℕ} (hn : 0 < n) (hp : p.Prime) (hpn : p ∣ n)
    (hpm : ¬ p ∣ m) :
    p ^ (n.factorization p) ∣ (q * n).choose m := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have hm : 0 < m := Nat.pos_of_ne_zero (fun h => hpm (h ▸ dvd_zero p))
    simp [Nat.choose_eq_zero_of_lt hm]
  · set M := q * n
    set M' := M / p
    have hpM : p ∣ M := dvd_mul_of_dvd_right hpn q
    have hM_eq : M = M' * p := (Nat.div_mul_cancel hpM).symm
    have hM_pos : 0 < M := Nat.mul_pos hq hn
    have hM'_pos : 0 < M' := Nat.div_pos (Nat.le_of_dvd hM_pos hpM) hp.pos
    have : NeZero M := ⟨hM_pos.ne'⟩
    have hpvM : p ^ n.factorization p ∣ M := dvd_mul_of_dvd_right (Nat.ordProj_dvd n p) q
    have hempty := card_invariant_subsets_of_not_dvd (m := m) hM_eq hM'_pos hp.pos hpm
    have hinv0 : Fintype.card {S : Finset (ZMod M) //
        S.card = m ∧ S.image (· + (M' : ZMod M)) = S} = 0 :=
      Fintype.card_eq_zero
    rw [card_subsets_split M' m, hinv0, zero_add]
    exact card_noninvariant_subsets_dvd hn hp hpn hpvM

/-- Combinatorial binomial coefficient `N.choose x` for `N : ℕ` and `x : ℚ`: equals `N.choose m`
when `x = (m : ℚ)` for a natural number `m : ℕ`, and `0` otherwise. -/
def ratChoose (N : ℕ) (x : ℚ) : ℕ :=
  if x.den = 1 ∧ 0 ≤ x.num then N.choose x.num.natAbs else 0

lemma ratChoose_def (N : ℕ) (x : ℚ) :
    ratChoose N x = if x.den = 1 ∧ 0 ≤ x.num then N.choose x.num.natAbs else 0 := rfl

@[simp]
lemma ratChoose_natCast (N m : ℕ) : ratChoose N (m : ℚ) = N.choose m := by
  simp [ratChoose_def]

lemma ratChoose_of_not_nat {N : ℕ} {x : ℚ} (hx : ¬ ∃ m : ℕ, (m : ℚ) = x) :
    ratChoose N x = 0 := by
  rw [ratChoose_def]
  split_ifs with h
  · exfalso
    apply hx
    refine ⟨x.num.natAbs, ?_⟩
    have hnum : (x.num.natAbs : ℤ) = x.num := Int.natAbs_of_nonneg h.2
    conv_rhs => rw [← Rat.num_div_den x]
    rw [h.1, Nat.cast_one, div_one, ← Int.cast_natCast, hnum]
  · rfl

/-- Grinberg–Reiner binomial congruence for rational multiples: for `0 < n`, prime `p ∣ n`,
`q : ℕ`, and `r : ℚ` with `r * n ∈ ℤ`,
`ratChoose (q * n) (r * n) ≡ ratChoose (q * n / p) (r * n / p) [MOD p ^ (n.factorization p)]`. -/
theorem lem_darij {n p q : ℕ} (hn : 0 < n) (hp : p.Prime) (hpn : p ∣ n)
    (r : ℚ) (hr : ∃ z : ℤ, r * n = z) :
    ratChoose (q * n) (r * n) ≡
      ratChoose (q * n / p) (r * n / p) [MOD p ^ (n.factorization p)] := by
  obtain ⟨z, hz⟩ := hr
  rcases lt_or_ge z 0 with hzneg | hzpos
  · have h1 : ¬ ∃ m : ℕ, (m : ℚ) = r * n := by
      rintro ⟨m, hm⟩
      have : (m : ℤ) = z := by exact_mod_cast hm.trans hz
      omega
    have h2 : ¬ ∃ m : ℕ, (m : ℚ) = r * n / p := by
      rintro ⟨m, hm⟩
      have hpm : (p : ℚ) * m = z := by
        calc
          (p : ℚ) * m = (p : ℚ) * (r * n / p) := by rw [hm]
          _ = r * n := mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hp.ne_zero)
          _ = z := hz
      have : (p * m : ℤ) = z := by exact_mod_cast hpm
      have : 0 ≤ (p * m : ℤ) := by positivity
      omega
    rw [ratChoose_of_not_nat h1, ratChoose_of_not_nat h2]
  · lift z to ℕ using hzpos with m
    rw [hz, Int.cast_natCast, ratChoose_natCast]
    by_cases hpm : p ∣ m
    · obtain ⟨k, rfl⟩ := hpm
      have hdiv : ((p * k : ℕ) : ℚ) / p = k := by
        rw [Nat.cast_mul, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hp.ne_zero)]
      rw [hdiv, ratChoose_natCast]
      simpa [Nat.mul_div_right _ hp.pos] using lem_darij_nat hn hp hpn ⟨k, rfl⟩
    · have hnot : ¬ ∃ k : ℕ, (k : ℚ) = (m : ℚ) / p := by
        rintro ⟨k, hk⟩
        have : (p : ℚ) * k = m := by
          calc
            (p : ℚ) * k = (p : ℚ) * ((m : ℚ) / p) := by rw [hk]
            _ = m := mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hp.ne_zero)
        have : p * k = m := by exact_mod_cast this
        exact hpm ⟨k, this.symm⟩
      rw [ratChoose_of_not_nat hnot]
      exact (lem_darij_not_dvd hn hp hpn hpm).modEq_zero_nat

/-- Babbage-type binomial congruence: for any prime `p`, `k ≥ 1`, and `m : ℕ`,
`(p ^ k).choose (m * p ^ (k - 1)) ≡ p.choose m [MOD p ^ 2]`. -/
theorem lem_babbage {p k m : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    (p ^ k).choose (m * p ^ (k - 1)) ≡ p.choose m [MOD p ^ 2] := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  clear hk
  simp only [Nat.add_sub_cancel]
  induction j with
  | zero => simp [Nat.ModEq.rfl]
  | succ j ih =>
    have hn : 0 < p ^ 2 := pow_pos hp.pos 2
    have hpn : p ∣ p ^ 2 := dvd_pow_self p (by decide)
    have hpm : p ∣ m * p ^ (j + 1) := by
      rw [pow_succ']
      exact dvd_mul_of_dvd_right (dvd_mul_right p _) m
    have hstep := lem_darij_nat (q := p ^ j) hn hp hpn hpm
    have hfac : (p ^ 2).factorization p = 2 := by simp [hp.factorization_pow]
    have hq : p ^ j * p ^ 2 = p ^ (j + 2) := by rw [← pow_add]
    have hqdiv : p ^ (j + 2) / p = p ^ (j + 1) := by
      rw [pow_succ, Nat.mul_div_left _ hp.pos]
    have hmdiv : m * p ^ (j + 1) / p = m * p ^ j := by
      rw [pow_succ, ← mul_assoc, Nat.mul_div_left _ hp.pos]
    rw [hfac, hq, hqdiv, hmdiv] at hstep
    exact hstep.trans ih

/-- Wolstenholme-type binomial congruence: for any prime `p`, `k ≥ 2`, and `m : ℕ`,
`(p ^ k).choose (m * p ^ (k - 2)) ≡ (p ^ 2).choose m [MOD p ^ 3]`. -/
theorem lem_wolstenholme {p k m : ℕ} (hp : p.Prime) (hk : 2 ≤ k) :
    (p ^ k).choose (m * p ^ (k - 2)) ≡ (p ^ 2).choose m [MOD p ^ 3] := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, (Nat.sub_add_cancel hk).symm⟩
  clear hk
  simp only [Nat.add_sub_cancel]
  induction j with
  | zero => simp [Nat.ModEq.rfl]
  | succ j ih =>
    have hn : 0 < p ^ 3 := pow_pos hp.pos 3
    have hpn : p ∣ p ^ 3 := dvd_pow_self p (by decide)
    have hpm : p ∣ m * p ^ (j + 1) := by
      rw [pow_succ']
      exact dvd_mul_of_dvd_right (dvd_mul_right p _) m
    have hstep := lem_darij_nat (q := p ^ j) hn hp hpn hpm
    have hfac : (p ^ 3).factorization p = 3 := by simp [hp.factorization_pow]
    have hq : p ^ j * p ^ 3 = p ^ (j + 3) := by rw [← pow_add]
    have hqdiv : p ^ (j + 3) / p = p ^ (j + 2) := by
      rw [pow_succ, Nat.mul_div_left _ hp.pos]
    have hmdiv : m * p ^ (j + 1) / p = m * p ^ j := by
      rw [pow_succ, ← mul_assoc, Nat.mul_div_left _ hp.pos]
    rw [hfac, hq, hqdiv, hmdiv] at hstep
    exact hstep.trans ih

end Papers.arxiv_1905_01765

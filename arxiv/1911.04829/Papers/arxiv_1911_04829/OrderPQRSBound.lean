module

public import PaperLib.GroupTheory.Finite.LeinsterGroup
public import PaperLib.GroupTheory.LatticeNormalReflection.NormalLattice
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

import PaperLib.GroupTheory.ElementOrderSum.Basic
import PaperLib.GroupTheory.Finite.LeinsterNormalBound
import PaperLib.GroupTheory.Finite.PrimeIndexAbelian
import Mathlib.Data.Nat.Squarefree
import Mathlib.GroupTheory.IndexNormal
import Papers.arxiv_1911_04829.OrderPQRSBase

/-!
# Section 3 (Bound): Normal Subgroup Count Bounds for Order $pqrs$ (`arXiv:1911.04829`)

Normal-sublattice partition and Lemma 3.2 (`\label{52}`, $8 \le \tau(G) \le 10$) for Leinster
groups of squarefree order $pqrs$ ($p < q < r < s$ primes), from Sekhar Jyoti Baishya,
*On Leinster groups of order $pqrs$* (`arXiv:1911.04829v1`, `CC0 1.0`), using standard Lean axioms
only.

## Main declarations

* `Papers.arxiv_1911_04829.lem_52`: every Leinster group of order $pqrs$ ($p < q < r < s$ primes)
  satisfies $8 \le \tau(G) \le 10$.
-/

public section

namespace Papers.arxiv_1911_04829

private abbrev NLat (G : Type*) [Group G] := Subgroup.normalSublattice G

section SquarefreeFourPrimes
open Subgroup

private lemma prime_ge_five {a : ℕ} (ha : a.Prime) (h : 3 < a) : 5 ≤ a := by
  by_contra hlt; interval_cases a; exact absurd ha (by decide)
private lemma prime_ge_seven {a : ℕ} (ha : a.Prime) (h : 5 < a) : 7 ≤ a := by
  by_contra hlt; interval_cases a; exact absurd ha (by decide)
private lemma prime_ge_eleven {a : ℕ} (ha : a.Prime) (h : 7 < a) : 11 ≤ a := by
  by_contra hlt; interval_cases a <;> exact absurd ha (by decide)
private lemma prime_coprime_lt {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (hab : a < b) :
    a.Coprime b := (Nat.coprime_primes ha hb).mpr hab.ne
private lemma squarefree_two_primes {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (hab : a < b) :
    Squarefree (a * b) :=
  (Nat.squarefree_mul (prime_coprime_lt ha hb hab)).mpr ⟨ha.squarefree, hb.squarefree⟩
private lemma isMulCommutative_of_prime_card {G : Type*} [Group G] {p : ℕ}
    (hp : p.Prime) (hcard : Nat.card G = p) : IsMulCommutative G :=
  (@isCyclic_of_prime_card _ _ _ ⟨hp⟩ hcard).isMulCommutative
private lemma disjoint_of_coprime_card {G : Type*} [Group G] {A B : Subgroup G}
    (hcop : (Nat.card A).Coprime (Nat.card B)) : Disjoint A B :=
  disjoint_iff.mpr (eq_bot_of_card_eq _ (Nat.dvd_one.mp (hcop.gcd_eq_one ▸
    Nat.dvd_gcd (card_dvd_of_le inf_le_left) (card_dvd_of_le inf_le_right))))
private lemma isSimpleGroup_of_prime_card' {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hcard : Nat.card G = p) : IsSimpleGroup G :=
  have _ : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (hcard ▸ hp.one_lt)
  ⟨fun N _ ↦ ((Nat.dvd_prime hp).mp (hcard ▸ card_subgroup_dvd_card N)).imp
    (eq_bot_of_card_eq N) (fun h ↦ eq_top_of_card_eq N (h.trans hcard.symm))⟩

private lemma four_primes_card {p q r s : ℕ} (hpq : p < q) (hqr : q < r) (hrs : r < s) :
    ({p, q, r, s} : Finset ℕ).card = 4 := by
  rw [Finset.card_insert_of_notMem (by simp; omega),
    Finset.card_insert_of_notMem (by simp; omega), Finset.card_pair (by omega)]
private lemma four_primes_dvd {p q r s x : ℕ} (hx : x ∈ ({p, q, r, s} : Finset ℕ)) :
    x ∣ p * q * r * s := by
  rcases (by simpa using hx) with rfl | rfl | rfl | rfl <;>
    simp [dvd_mul_of_dvd_left, dvd_mul_left, dvd_mul_right]
private lemma four_primes_mem_prime {p q r s x : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (hx : x ∈ ({p, q, r, s} : Finset ℕ)) : x.Prime := by
  rcases (by simpa using hx) with rfl | rfl | rfl | rfl <;> assumption

/-- If `3 ∣ q * r * s` for ordered primes `3 ≤ q < r < s`, then `q = 3`. -/
lemma prime_three_of_dvd_mul_lt {q r s : ℕ} (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hqr : q < r) (hrs : r < s) (h3 : 3 ∣ q * r * s) (h3q : 3 ≤ q) : q = 3 := by
  simp only [Nat.prime_three.dvd_mul] at h3
  rcases h3 with (h | h) | h
  · exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h).symm
  · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).mp h; omega
  · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hs).mp h; omega

/-- Product of four strictly increasing primes is squarefree. -/
lemma squarefree_four_primes {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (hpq : p < q) (hqr : q < r) (hrs : r < s) : Squarefree (p * q * r * s) :=
  (Nat.squarefree_mul (((prime_coprime_lt hp hs (by omega)).mul_left
    (prime_coprime_lt hq hs (by omega))).mul_left (prime_coprime_lt hr hs hrs))).mpr
    ⟨(Nat.squarefree_mul ((prime_coprime_lt hp hr (by omega)).mul_left
      (prime_coprime_lt hq hr hqr))).mpr ⟨squarefree_two_primes hp hq hpq, hr.squarefree⟩,
      hs.squarefree⟩

/-- Any prime dividing `p * q * r * s` equals `p`, `q`, `r`, or `s`. -/
lemma prime_dvd_four_primes {p q r s x : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hs : s.Prime) (hx : x.Prime) (hdvd : x ∣ p * q * r * s) :
    x = p ∨ x = q ∨ x = r ∨ x = s := by
  simp only [hx.dvd_mul] at hdvd; rcases hdvd with ((h | h) | h) | h
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hx hp).mp h)
  · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hx hq).mp h))
  · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hx hr).mp h)))
  · exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hx hs).mp h)))

private lemma dvd_two_primes_cases {a b k : ℕ} (ha : a.Prime) (hb : b.Prime) (hk : k ∣ a * b) :
    k = 1 ∨ k = a ∨ k = b ∨ k = a * b := by
  by_cases ha_dvd : a ∣ k
  · obtain ⟨m, rfl⟩ := ha_dvd
    rcases (Nat.dvd_prime hb).mp ((Nat.mul_dvd_mul_iff_left ha.pos).mp hk) with rfl | rfl <;> simp
  · rcases (Nat.dvd_prime hb).mp
      ((ha.coprime_iff_not_dvd.mpr ha_dvd).symm.dvd_of_dvd_mul_left hk) with rfl | rfl <;> simp

/-- Explicit `8`-way case split on divisors of `a * b * c` for primes `a, b, c`. -/
lemma dvd_three_primes_cases {a b c k : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hk : k ∣ a * b * c) :
    k = 1 ∨ k = a ∨ k = b ∨ k = c ∨ k = a * b ∨ k = a * c ∨ k = b * c ∨ k = a * b * c := by
  by_cases ha_dvd : a ∣ k
  · obtain ⟨m, rfl⟩ := ha_dvd
    rcases dvd_two_primes_cases hb hc
        ((Nat.mul_dvd_mul_iff_left ha.pos).mp (mul_assoc a b c ▸ hk)) with
      rfl | rfl | rfl | rfl <;> simp [mul_assoc]
  · rcases dvd_two_primes_cases hb hc
        ((ha.coprime_iff_not_dvd.mpr ha_dvd).symm.dvd_of_dvd_mul_left (mul_assoc a b c ▸ hk)) with
      rfl | rfl | rfl | rfl <;> simp

/-- Explicit `16`-way case split on divisors of `p * q * r * s` for primes `p, q, r, s`. -/
lemma dvd_four_primes_cases {p q r s d : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (hd : d ∣ p * q * r * s) :
    d = 1 ∨ d = p ∨ d = q ∨ d = r ∨ d = s ∨ d = p * q ∨ d = p * r ∨ d = p * s ∨
      d = q * r ∨ d = q * s ∨ d = r * s ∨ d = p * q * r ∨ d = p * q * s ∨
      d = p * r * s ∨ d = q * r * s ∨ d = p * q * r * s := by
  by_cases hp_dvd : p ∣ d
  · obtain ⟨m, rfl⟩ := hp_dvd
    rcases dvd_three_primes_cases hq hr hs ((Nat.mul_dvd_mul_iff_left hp.pos).mp
      (by convert hd using 1; ring)) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [mul_assoc]
  · rcases dvd_three_primes_cases hq hr hs
      ((hp.coprime_iff_not_dvd.mpr hp_dvd).symm.dvd_of_dvd_mul_left (by convert hd using 1; ring))
      with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private lemma two_primes_of_dvd_four_primes {p q r s d k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hs : s.Prime) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hdk : d * k = p * q * r * s) (hd1 : d ≠ 1) (hk1 : k ≠ 1)
    (hdp : ¬ d.Prime) (hkp : ¬ k.Prime) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ d = a * b := by
  have hpos : 0 < p * q * r * s := mul_pos (mul_pos (mul_pos hp.pos hq.pos) hr.pos) hs.pos
  have hkl : ∀ y : ℕ, d * y = p * q * r * s → k = y := fun y hy ↦ Nat.eq_of_mul_eq_mul_left
    (Nat.pos_of_ne_zero fun hd0 ↦ by rw [hd0, zero_mul] at hdk; omega) (hdk.trans hy.symm)
  rcases dvd_four_primes_cases hp hq hr hs ⟨k, hdk.symm⟩ with rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    try first
      | exact ⟨_, _, hp, hq, hpq, rfl⟩ | exact ⟨_, _, hp, hr, hpq.trans hqr, rfl⟩
      | exact ⟨_, _, hp, hs, (hpq.trans hqr).trans hrs, rfl⟩ | exact ⟨_, _, hq, hr, hqr, rfl⟩
      | exact ⟨_, _, hq, hs, hqr.trans hrs, rfl⟩ | exact ⟨_, _, hr, hs, hrs, rfl⟩
      | exact (hd1 rfl).elim | exact (hdp hp).elim | exact (hdp hq).elim | exact (hdp hr).elim
      | exact (hdp hs).elim | exact (hk1 (hkl 1 (mul_one _))).elim
      | exact (hkp ((hkl s rfl).symm ▸ hs)).elim
  · exact (hkp ((hkl r (by ring)).symm ▸ hr)).elim
  · exact (hkp ((hkl q (by ring)).symm ▸ hq)).elim
  · exact (hkp ((hkl p (by ring)).symm ▸ hp)).elim

private lemma two_primes_ne_four_primes {p q r s a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hs : s.Prime) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (ha : a.Prime) (hb : b.Prime) (hmul : a * b = p * q * r * s) : False := by
  classical
  have hsub : ({p, q, r, s} : Finset ℕ) ⊆ {a, b} := fun x hx ↦ by
    have hxp := four_primes_mem_prime hp hq hr hs hx
    rcases hxp.dvd_mul.mp (hmul ▸ four_primes_dvd hx) with h | h <;>
      simp [(Nat.prime_dvd_prime_iff_eq hxp (by first | exact ha | exact hb)).mp h]
  have := (four_primes_card hpq hqr hrs).symm.trans_le
    ((Finset.card_le_card hsub).trans Finset.card_le_two); omega

private lemma two_primes_mul_ne_prime {p q r s a b c : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hs : s.Prime) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hmul : a * b * c = p * q * r * s) : False := by
  classical
  have hsub : ({p, q, r, s} : Finset ℕ) ⊆ {a, b, c} := fun x hx ↦ by
    have hxp := four_primes_mem_prime hp hq hr hs hx
    have hxd : x ∣ a * b * c := hmul ▸ four_primes_dvd hx
    simp only [hxp.dvd_mul] at hxd; rcases hxd with (h | h) | h <;>
      simp [(Nat.prime_dvd_prime_iff_eq hxp (by first | exact ha | exact hb | exact hc)).mp h]
  have := (four_primes_card hpq hqr hrs).symm.trans_le
    ((Finset.card_le_card hsub).trans Finset.card_le_three); omega

private lemma fourth_prime_of_three_primes_mul {p q r s l₁ l₂ l₃ l₄ : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hl1 : l₁.Prime) (hl2 : l₂.Prime) (hl3 : l₃.Prime) (hl12 : l₁ ≠ l₂) (hl13 : l₁ ≠ l₃)
    (hl23 : l₂ ≠ l₃) (hmul : l₁ * l₂ * l₃ * l₄ = p * q * r * s) : l₄.Prime := by
  classical
  let P : Finset ℕ := {p, q, r, s}; let Q : Finset ℕ := {l₁, l₂, l₃}
  have hsub : Q ⊆ P := fun x hx ↦ by
    have hxp : x.Prime := by rcases (by simpa [Q] using hx) with rfl | rfl | rfl <;> assumption
    have hxd : x ∣ p * q * r * s := hmul ▸ by
      rcases (by simpa [Q] using hx) with rfl | rfl | rfl <;> simp [dvd_mul_of_dvd_left]
    rcases prime_dvd_four_primes hp hq hr hs hxp hxd with rfl | rfl | rfl | rfl <;> simp [P]
  obtain ⟨t, ht⟩ := Finset.card_eq_one.mp (by
    rw [Finset.card_sdiff_of_subset hsub, four_primes_card hpq hqr hrs,
      Finset.card_insert_of_notMem (by simp [hl12, hl13]), Finset.card_pair hl23])
  have ht_mem := Finset.mem_sdiff.mp (ht ▸ Finset.mem_singleton_self t)
  have hprod : ∏ x ∈ insert t Q, x = ∏ x ∈ P, x := by
    rw [← Finset.singleton_union, ← ht, Finset.sdiff_union_of_subset hsub]
  rw [Finset.prod_insert ht_mem.2, Finset.prod_insert (by simp [hl12, hl13]),
    Finset.prod_pair hl23, Finset.prod_insert (by simp; omega),
    Finset.prod_insert (by simp; omega), Finset.prod_pair hrs.ne] at hprod
  have hl4 : l₄ = t := Nat.eq_of_mul_eq_mul_left (mul_pos (mul_pos hl1.pos hl2.pos) hl3.pos)
    (by linarith only [hmul, hprod])
  exact hl4 ▸ four_primes_mem_prime hp hq hr hs ht_mem.1

/-- Any Leinster group of order `p * q * r * s` (`p < q < r < s` primes) is non-abelian. -/
lemma not_isMulCommutative_of_isLeinster_of_card_eq_four_primes {G : Type*} [Group G]
    {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) (hcard : Nat.card G = p * q * r * s)
    (hL : Group.IsLeinster G) : ¬ IsMulCommutative G := by
  intro _; have := hL.finite
  have hcyc := (Group.isLeinster_iff_isCyclic_and_perfect_of_isMulCommutative.mp hL).1
  have hcop1 : Nat.Coprime (p * q) (r * s) :=
    ((prime_coprime_lt hp hr (by omega)).mul_right (prime_coprime_lt hp hs (by omega))).mul_left
      ((prime_coprime_lt hq hr (by omega)).mul_right (prime_coprime_lt hq hs (by omega)))
  obtain ⟨A, B, _, _, hcomp, hA, hB⟩ :=
    isComplement'_of_cyclic_mul_coprime hcyc hcop1 (by rw [hcard]; ring)
  have heq : (1 + p) * (1 + q) * (1 + r) * (1 + s) = 2 * (p * q * r * s) := by
    have hsum := hL.normalSubgroupOrderSum_eq
    rw [Group.normalSubgroupOrderSum_eq_mul_of_normal_isComplement hcomp (by rwa [hA, hB]),
      normalSubgroupOrderSum_of_cyclic_two_primes (inferInstance : IsCyclic A) hp hq hpq.ne hA,
      normalSubgroupOrderSum_of_cyclic_two_primes (inferInstance : IsCyclic B) hr hs hrs.ne hB,
      hcard] at hsum; linarith only [hsum]
  by_cases hp2 : p = 2
  · subst hp2
    have heq' : 3 * (1 + q) * (1 + r) * (1 + s) = 4 * (q * r * s) := by linarith only [heq]
    have hq3 := prime_three_of_dvd_mul_lt hq hr hs hqr hrs
      ((Nat.prime_three.coprime_iff_not_dvd.mpr (by decide : ¬ 3 ∣ 4)).dvd_of_dvd_mul_left
        ⟨(1 + q) * (1 + r) * (1 + s), by linarith only [heq']⟩) (by omega); subst hq3
    have h2 := Nat.eq_of_mul_eq_mul_left (by decide)
      (by linarith only [heq'] : 12 * ((1 + r) * (1 + s)) = 12 * (r * s)); nlinarith only [h2]
  · have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hq5 := prime_ge_five hq (by omega); have hr7 := prime_ge_seven hr (by omega)
    have hs11 := prime_ge_eleven hs (by omega)
    have hprod : 1155 * ((1 + p) * (1 + q) * (1 + r) * (1 + s)) ≤ 2304 * (p * q * r * s) := by
      have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (show 3 * (1 + p) ≤ 4 * p by omega)
        (show 5 * (1 + q) ≤ 6 * q by omega)) (show 7 * (1 + r) ≤ 8 * r by omega))
        (show 11 * (1 + s) ≤ 12 * s by omega)
      linarith only [this]
    rw [heq] at hprod; have := mul_pos (mul_pos (mul_pos hp.pos hq.pos) hr.pos) hs.pos; omega

/-- Classification of `τ(H)` and `σ(H)` for a group of order `a * b` (`a < b` primes). -/
lemma structure_of_two_primes_group {H : Type*} [Group H] [Finite H] {a b : ℕ}
    (ha : a.Prime) (hb : b.Prime) (hab : a < b) (hcard : Nat.card H = a * b) :
    (IsCyclic H ∧ Group.normalSubgroupCount H = 4 ∧
        Group.normalSubgroupOrderSum H = (1 + a) * (1 + b)) ∨
      (¬ IsCyclic H ∧ Group.normalSubgroupCount H = 3 ∧
        Group.normalSubgroupOrderSum H = 1 + b + a * b) := by
  classical
  have hcop := prime_coprime_lt ha hb hab
  have hsq : Squarefree (Nat.card H) := hcard ▸ squarefree_two_primes ha hb hab
  by_cases hcyc : IsCyclic H
  · obtain ⟨_, _, _, _, hcomp, hA, hB⟩ := isComplement'_of_cyclic_mul_coprime hcyc hcop hcard
    exact Or.inl ⟨hcyc,
      by rw [Group.normalSubgroupCount_eq_mul_of_normal_isComplement hcomp (by rwa [hA, hB]),
          (Group.normalSubgroupCount_eq_two_iff_isSimpleGroup _).mpr
            (isSimpleGroup_of_prime_card' ha hA),
          (Group.normalSubgroupCount_eq_two_iff_isSimpleGroup _).mpr
            (isSimpleGroup_of_prime_card' hb hB)],
      normalSubgroupOrderSum_of_cyclic_two_primes hcyc ha hb hab.ne hcard⟩
  · refine Or.inr ⟨hcyc, ?_⟩
    obtain ⟨Y, hYn, hY_mul⟩ := exists_normal_complement_of_minFac hsq ha
      (by have hm := Nat.minFac_prime (by nlinarith only [ha.two_le, hb.two_le] : a * b ≠ 1)
          rw [hcard]
          rcases hm.dvd_mul.mp (Nat.minFac_dvd _) with h | h
          · exact (Nat.prime_dvd_prime_iff_eq hm ha).mp h
          · have := (Nat.prime_dvd_prime_iff_eq hm hb).mp h
            have := Nat.minFac_le_of_dvd ha.two_le (dvd_mul_right a b); omega)
    have hY_card : Nat.card Y = b := Nat.eq_of_mul_eq_mul_left ha.pos (hY_mul.trans hcard)
    have hno_X : ∀ X : Subgroup H, X.Normal → Nat.card X ≠ a := fun X _ hXc ↦ hcyc <| by
      let e := mulEquivProdOfNormalIsComplement (isComplement'_of_card_mul_and_disjoint
        (H := X) (K := Y) (by rw [hXc, hY_card, hcard])
        (disjoint_of_coprime_card (by rw [hXc, hY_card]; exact hcop)))
      have _ : Fact a.Prime := ⟨ha⟩; have _ : Fact b.Prime := ⟨hb⟩
      obtain ⟨x, hx⟩ := (isCyclic_of_prime_card hXc).exists_generator
      obtain ⟨y, hy⟩ := (isCyclic_of_prime_card hY_card).exists_generator
      exact isCyclic_of_orderOf_eq_card (e (x, y)) (by
        rw [e.orderOf_eq, Prod.orderOf, ← Nat.card_zpowers x,
          (eq_top_iff' _).mpr hx, card_top, hXc, ← Nat.card_zpowers y,
          (eq_top_iff' _).mpr hy, card_top, hY_card, hcop.lcm_eq_mul, hcard])
    have _ := finite_normalSublattice H; have _ := Fintype.ofFinite (NLat H)
    let LY : NLat H := ⟨Y, mem_normalSublattice_iff.mpr hYn⟩
    have huniv : (Finset.univ : Finset (NLat H)) = {⊥, LY, ⊤} := (Finset.eq_univ_iff_forall.mpr
      fun N ↦ by
        rcases dvd_two_primes_cases ha hb (hcard ▸ card_subgroup_dvd_card (N : Subgroup H)) with
          h1 | ha' | hb' | hab' <;> simp only [Finset.mem_insert, Finset.mem_singleton]
        · exact Or.inl (Subtype.ext (eq_bot_of_card_eq _ h1))
        · exact (hno_X _ (mem_normalSublattice_iff.mp N.2) ha').elim
        · exact Or.inr (Or.inl (normalSublattice_ext_of_card_eq hsq (hb'.trans hY_card.symm)))
        · exact Or.inr (Or.inr (Subtype.ext (eq_top_of_card_eq _ (hab'.trans hcard.symm))))).symm
    have hbot_Y : (⊥ : NLat H) ≠ LY := (normalSublattice_ne_bot_of_one_lt_card
      (by change 1 < Nat.card Y; rw [hY_card]; exact hb.one_lt)).symm
    have hbot_top :=
      normalSublattice_bot_ne_top (G := H) (by rw [hcard]; nlinarith [ha.two_le, hb.two_le])
    have hY_top : LY ≠ ⊤ := normalSublattice_ne_top_of_card_lt (by
      change Nat.card Y < Nat.card H; rw [hY_card, hcard]; nlinarith only [ha.two_le, hb.pos])
    exact ⟨by rw [Group.normalSubgroupCount_def, Nat.card_eq_fintype_card, ← Finset.card_univ,
        huniv, Finset.card_insert_of_notMem (by simp [hbot_Y, hbot_top]),
        Finset.card_insert_of_notMem (by simp [hY_top]), Finset.card_singleton],
      by rw [Group.normalSubgroupOrderSum_eq_sum, huniv,
          Finset.sum_insert (by simp [hbot_Y, hbot_top]), Finset.sum_insert (by simp [hY_top]),
          Finset.sum_singleton, show Nat.card ((⊥ : NLat H) : Subgroup H) = 1 from card_bot,
          show Nat.card ((⊤ : NLat H) : Subgroup H) = Nat.card H from card_top, hcard,
          show Nat.card (LY : Subgroup H) = b from hY_card]; ring⟩

/-- Partition of proper nontrivial normal subgroups into prime-order (`S₁`), two-prime (`S₂`), and
prime-index (`S₃`) buckets. -/
lemma normalSublattice_partition_four_primes {G : Type*} [Group G] [Finite G]
    {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) (hcard : Nat.card G = p * q * r * s)
    (hnc : ¬ IsMulCommutative G) :
    ∃ S₁ S₂ S₃ : Finset (Subgroup.normalSublattice G),
      S₁.card + S₂.card + S₃.card + 2 = Group.normalSubgroupCount G ∧
      (∀ N ∈ S₁, (Nat.card (N : Subgroup G)).Prime) ∧
      (∀ N ∈ S₂, ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ Nat.card (N : Subgroup G) = a * b) ∧
      (∀ N ∈ S₃, (N : Subgroup G).index.Prime) ∧
      (∀ N : Subgroup.normalSublattice G,
        N ≠ ⊥ → N ≠ ⊤ → (N : Subgroup G).index.Prime → N ∈ S₃) ∧
      (∀ N : Subgroup.normalSublattice G,
        (∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Nat.card (N : Subgroup G) = a * b) → N ∈ S₂) ∧
      S₁.card ≤ 3 ∧ S₃.card ≤ 3 := by
  classical
  have hsq : Squarefree (Nat.card G) := hcard ▸ squarefree_four_primes hp hq hr hs hpq hqr hrs
  have _ := finite_normalSublattice G; have _ := Fintype.ofFinite (NLat G)
  let U : Finset (NLat G) := Finset.univ \ {⊥, ⊤}
  let S₁ := U.filter fun N : NLat G ↦ (Nat.card (N : Subgroup G)).Prime
  let S₃ := U.filter fun N : NLat G ↦ (N : Subgroup G).index.Prime
  let S₂ := (U \ S₁) \ S₃
  have hG16 : 16 ≤ p * q * r * s :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp.two_le hq.two_le) hr.two_le) hs.two_le
  let Pset : Finset ℕ := {p, q, r, s}; have hP4 : Pset.card = 4 := four_primes_card hpq hqr hrs
  have hmem_P : ∀ {x : ℕ}, x.Prime → x ∣ p * q * r * s → x ∈ Pset := fun hx hxd ↦ by
    rcases prime_dvd_four_primes hp hq hr hs hx hxd with rfl | rfl | rfl | rfl <;> simp [Pset]
  have hdisj13 : Disjoint S₁ S₃ := Finset.disjoint_left.mpr fun N h1 h3 ↦
    two_primes_ne_four_primes hp hq hr hs hpq hqr hrs (Finset.mem_filter.mp h1).2
      (Finset.mem_filter.mp h3).2 (by rw [(N : Subgroup G).card_mul_index, hcard])
  have hcount : S₁.card + S₂.card + S₃.card + 2 = Group.normalSubgroupCount G := by
    have hU_card := (sdiff_card_sum_of_subset _ ({⊥, ⊤} : Finset (NLat G))).1
    rw [Finset.card_pair (normalSublattice_bot_ne_top (by rw [hcard]; omega))] at hU_card
    have hU_eq : U = S₁ ∪ S₂ ∪ S₃ := by
      ext N; simp only [Finset.mem_union, S₂, Finset.mem_sdiff, S₁, S₃, Finset.mem_filter]; tauto
    rw [← show U.card + 2 = _ from hU_card, hU_eq,
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj13,
        Finset.disjoint_left.mpr fun _ h2 h3 ↦ (Finset.mem_sdiff.mp h2).2 h3⟩),
      Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 ↦
        (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h2).1).2 h1)]
  have hS1_le : S₁.card ≤ 3 := by
    by_contra hlt
    have heq_P : (S₁.image fun N : NLat G ↦ Nat.card (N : Subgroup G)) = Pset :=
      Finset.eq_of_subset_of_card_le (fun l hl ↦ by
        obtain ⟨N, hNS, rfl⟩ := Finset.mem_image.mp hl
        exact hmem_P (Finset.mem_filter.mp hNS).2 (hcard ▸ card_subgroup_dvd_card _))
        (by rw [Finset.card_image_of_injOn (injOn_card_normalSublattice hsq S₁)]; omega)
    have hex : ∀ l ∈ Pset, ∃ N : Subgroup G, N.Normal ∧ Nat.card N = l := fun l hl ↦ by
      rw [← heq_P] at hl; obtain ⟨N, _, rfl⟩ := Finset.mem_image.mp hl
      exact ⟨N, mem_normalSublattice_iff.mp N.property, rfl⟩
    obtain ⟨Np, _, hNp⟩ := hex p (by simp [Pset]); obtain ⟨Nq, _, hNq⟩ := hex q (by simp [Pset])
    obtain ⟨Nr, _, hNr⟩ := hex r (by simp [Pset]); obtain ⟨Ns, _, hNs⟩ := hex s (by simp [Pset])
    have mk_sup : ∀ {A B : Subgroup G}, A.Normal → B.Normal → (Nat.card A).Coprime (Nat.card B) →
        IsMulCommutative A → IsMulCommutative B →
        IsMulCommutative ↥(A ⊔ B) ∧ Nat.card ↥(A ⊔ B) = Nat.card A * Nat.card B :=
      fun _ _ hc _ _ ↦ ⟨isMulCommutative_sup_of_normal_disjoint (disjoint_of_coprime_card hc),
        by rw [card_sup_eq_lcm_of_squarefree hsq, hc.lcm_eq_mul]⟩
    obtain ⟨_, hApq⟩ := mk_sup ‹_› ‹_› (by rw [hNp, hNq]; exact prime_coprime_lt hp hq hpq)
      (isMulCommutative_of_prime_card hp hNp) (isMulCommutative_of_prime_card hq hNq)
    obtain ⟨_, hArs⟩ := mk_sup ‹_› ‹_› (by rw [hNr, hNs]; exact prime_coprime_lt hr hs hrs)
      (isMulCommutative_of_prime_card hr hNr) (isMulCommutative_of_prime_card hs hNs)
    rw [hNp, hNq] at hApq; rw [hNr, hNs] at hArs
    have hcop4 : (p * q).Coprime (r * s) :=
      ((prime_coprime_lt hp hr (by omega)).mul_right (prime_coprime_lt hp hs (by omega))).mul_left
        ((prime_coprime_lt hq hr (by omega)).mul_right (prime_coprime_lt hq hs (by omega)))
    obtain ⟨_, hTop⟩ := mk_sup (A := Np ⊔ Nq) (B := Nr ⊔ Ns) inferInstance inferInstance
      (by rwa [hApq, hArs]) inferInstance inferInstance
    have hsup_top : (Np ⊔ Nq) ⊔ (Nr ⊔ Ns) = ⊤ :=
      eq_top_of_card_eq _ (by rw [hTop, hApq, hArs, hcard]; ring)
    exact hnc ⟨⟨fun x y ↦ congrArg Subtype.val (mul_comm'
      (⟨x, hsup_top ▸ mem_top x⟩ : ↥((Np ⊔ Nq) ⊔ (Nr ⊔ Ns))) ⟨y, hsup_top ▸ mem_top y⟩)⟩⟩
  have hS3_le : S₃.card ≤ 3 := by
    by_contra hlt
    have heq_P : (S₃.image fun N : NLat G ↦ (N : Subgroup G).index) = Pset :=
      Finset.eq_of_subset_of_card_le (fun l hl ↦ by
        obtain ⟨N, hNS, rfl⟩ := Finset.mem_image.mp hl
        exact hmem_P (Finset.mem_filter.mp hNS).2
          (hcard ▸ index_dvd_card (H := (N : Subgroup G))))
        (by rw [Finset.card_image_of_injOn (injOn_index_normalSublattice hsq S₃)]; omega)
    have hD1 : Nat.card (_root_.commutator G) ≠ 1 :=
      fun h ↦ hnc ((_root_.commutator_eq_bot_iff G).mp (eq_bot_of_card_eq _ h))
    have hq0_P : (Nat.card (_root_.commutator G)).minFac ∈ Pset :=
      hmem_P (Nat.minFac_prime hD1) ((Nat.minFac_dvd _).trans (hcard ▸ card_subgroup_dvd_card _))
    rw [← heq_P] at hq0_P; obtain ⟨N, hNS, hNq⟩ := Finset.mem_image.mp hq0_P
    have hlp := (Finset.mem_filter.mp hNS).2
    have hmul := (N : Subgroup G).card_mul_index; rw [hcard] at hmul
    exact hlp.not_isUnit (hsq _ (hcard ▸ (Nat.mul_dvd_mul_right ((hNq ▸ Nat.minFac_dvd _).trans
      (card_dvd_of_le (commutator_le_of_prime_index _ hlp))) _).trans hmul.dvd))
  refine ⟨S₁, S₂, S₃, hcount, fun N hN ↦ (Finset.mem_filter.mp hN).2, fun N hN ↦ ?_,
    fun N hN ↦ (Finset.mem_filter.mp hN).2, fun N hb ht hi ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hb, ht]⟩, hi⟩,
    fun N ⟨a, b, ha, hb, hNab⟩ ↦ ?_, hS1_le, hS3_le⟩
  · have hNU := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hN).1).1
    have hnot : N ∉ ({⊥, ⊤} : Finset (NLat G)) := (Finset.mem_sdiff.mp hNU).2
    exact two_primes_of_dvd_four_primes hp hq hr hs hpq hqr hrs
      (by rw [← hcard]; exact (N : Subgroup G).card_mul_index)
      (fun h1 ↦ hnot (by simp [show N = ⊥ from Subtype.ext (eq_bot_of_card_eq _ h1)]))
      (fun h1 ↦ hnot (by simp [show N = ⊤ from Subtype.ext (index_eq_one.mp h1)]))
      (fun h ↦
        (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hN).1).2 (Finset.mem_filter.mpr ⟨hNU, h⟩))
      (fun h ↦ (Finset.mem_sdiff.mp hN).2 (Finset.mem_filter.mpr ⟨hNU, h⟩))
  · have hbot := normalSublattice_ne_bot_of_one_lt_card
      (N := N) (by rw [hNab]; nlinarith only [ha.two_le, hb.two_le])
    have htop := normalSublattice_ne_top_of_card_lt (N := N) (by
      rw [hNab]; exact lt_of_le_of_ne
        (Nat.le_of_dvd Nat.card_pos (hNab ▸ card_subgroup_dvd_card _))
        fun heq ↦ two_primes_ne_four_primes hp hq hr hs hpq hqr hrs ha hb (heq.trans hcard))
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ _, by simp [hbot, htop]⟩,
        fun h1 ↦ Nat.not_prime_mul ha.ne_one hb.ne_one (hNab ▸ (Finset.mem_filter.mp h1).2)⟩,
      fun h3 ↦ two_primes_mul_ne_prime hp hq hr hs hpq hqr hrs ha hb
        (Finset.mem_filter.mp h3).2 (by rw [← hNab, (N : Subgroup G).card_mul_index, hcard])⟩

/-- If `4 ≤ S₂.card`, then `G` splits as a direct product of two-prime Hall subgroups giving
`τ(G) = 9` or `τ(G) = 12`. -/
lemma normalSubgroupCount_eq_nine_or_twelve_of_four_le_S2 {G : Type*} [Group G] [Finite G]
    (hnc : ¬ IsMulCommutative G) {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (hpq : p < q) (hqr : q < r) (hrs : r < s) (hcard : Nat.card G = p * q * r * s)
    {S₂ : Finset (Subgroup.normalSublattice G)}
    (hS2 : ∀ N ∈ S₂, ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ Nat.card (N : Subgroup G) = a * b)
    (hge : 4 ≤ S₂.card) :
    (Group.normalSubgroupCount G = 9 ∧
        ∃ A B : Subgroup G, A.Normal ∧ B.Normal ∧ A.IsComplement' B ∧ ¬ IsCyclic A ∧ ¬ IsCyclic B ∧
          (∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ Nat.card A = a * b) ∧
          (∃ c d : ℕ, c.Prime ∧ d.Prime ∧ c < d ∧ Nat.card B = c * d)) ∨
      (Group.normalSubgroupCount G = 12 ∧
        ∃ A B : Subgroup G, A.Normal ∧ B.Normal ∧ A.IsComplement' B ∧ ¬ IsCyclic A ∧ IsCyclic B ∧
          (∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ Nat.card A = a * b) ∧
          (∃ c d : ℕ, c.Prime ∧ d.Prime ∧ c < d ∧ Nat.card B = c * d)) := by
  classical
  have hsq : Squarefree (Nat.card G) := hcard ▸ squarefree_four_primes hp hq hr hs hpq hqr hrs
  obtain ⟨A, B, hAn, hBn, hcomp, ⟨a, b, ha, hb, hab, hA⟩, ⟨c, d, hc, hd, hcd, hB⟩⟩ :
      ∃ A B : Subgroup G, A.Normal ∧ B.Normal ∧ A.IsComplement' B ∧
        (∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ Nat.card A = a * b) ∧
        (∃ c d : ℕ, c.Prime ∧ d.Prime ∧ c < d ∧ Nat.card B = c * d) := by
    let I := S₂.image fun N : NLat G ↦ Nat.card (N : Subgroup G)
    have hI4 : 4 ≤ I.card := by
      rwa [Finset.card_image_of_injOn (injOn_card_normalSublattice hsq _)]
    have hI_sub : I ⊆ ({p * q, r * s, p * r, q * s, p * s, q * r} : Finset ℕ) := fun d hd ↦ by
      obtain ⟨N, hNS, rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨a, b, ha, hb, hab, hNab⟩ := hS2 N hNS
      have hdvd : a * b ∣ p * q * r * s := hNab ▸ hcard ▸ card_subgroup_dvd_card _
      have ha' := prime_dvd_four_primes hp hq hr hs ha ((dvd_mul_right a b).trans hdvd)
      have hb' := prime_dvd_four_primes hp hq hr hs hb ((dvd_mul_left b a).trans hdvd)
      rw [hNab]; rcases ha' with rfl | rfl | rfl | rfl <;>
        rcases hb' with rfl | rfl | rfl | rfl <;> first | omega | simp
    have hle1 : ∀ {u v : ℕ}, ¬ (u ∈ I ∧ v ∈ I) → (I ∩ ({u, v} : Finset ℕ)).card ≤ 1 :=
      fun hnot ↦ Finset.card_le_one.mpr fun _ hx _ hy ↦ by
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx.2 with rfl | rfl <;> rcases hy.2 with rfl | rfl <;>
          [rfl; exact absurd ⟨hx.1, hy.1⟩ hnot; exact absurd ⟨hy.1, hx.1⟩ hnot; rfl]
    have hunion : I = (I ∩ {p * q, r * s}) ∪ (I ∩ {p * r, q * s}) ∪ (I ∩ {p * s, q * r}) := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter]
      refine ⟨fun hx ↦ ?_, fun h ↦ by rcases h with (⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩ <;> exact hx⟩
      rcases (by simpa using hI_sub hx) with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hx]
    have hpair : (p * q ∈ I ∧ r * s ∈ I) ∨ (p * r ∈ I ∧ q * s ∈ I) ∨ (p * s ∈ I ∧ q * r ∈ I) := by
      by_contra hnone; push Not at hnone
      have hle := (Finset.card_union_le ((I ∩ {p * q, r * s}) ∪ (I ∩ {p * r, q * s}))
        (I ∩ {p * s, q * r})).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
      rw [← hunion] at hle
      have h1 := hle1 fun h ↦ hnone.1 h.1 h.2; have h2 := hle1 fun h ↦ hnone.2.1 h.1 h.2
      have h3 := hle1 fun h ↦ hnone.2.2 h.1 h.2; omega
    obtain ⟨u, v, hu, hv, hmul⟩ : ∃ u v : ℕ, u ∈ I ∧ v ∈ I ∧ u * v = p * q * r * s := by
      rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨_, _, h1, h2, by ring⟩
    obtain ⟨A, hAS, hAu⟩ := Finset.mem_image.mp hu; obtain ⟨B, hBS, hBv⟩ := Finset.mem_image.mp hv
    have hAB : Nat.card (A : Subgroup G) * Nat.card (B : Subgroup G) = Nat.card G := by
      rw [hAu, hBv, hmul, hcard]
    exact ⟨A, B, mem_normalSublattice_iff.mp A.property, mem_normalSublattice_iff.mp B.property,
      isComplement'_of_card_mul_and_disjoint hAB
        (disjoint_of_coprime_card (Nat.squarefree_mul_iff.mp (hAB ▸ hsq)).1),
      hS2 A hAS, hS2 B hBS⟩
  have hcop : (Nat.card A).Coprime (Nat.card B) :=
    (Nat.squarefree_mul_iff.mp (hcomp.card_mul_card.symm ▸ hsq)).1
  have hτ := Group.normalSubgroupCount_eq_mul_of_normal_isComplement hcomp hcop
  let e : A × B ≃* G := mulEquivProdOfNormalIsComplement hcomp
  rcases structure_of_two_primes_group ha hb hab hA with ⟨hA_cyc, hτA, _⟩ | ⟨hA_nc, hτA, _⟩ <;>
    rcases structure_of_two_primes_group hc hd hcd hB with ⟨hB_cyc, hτB, _⟩ | ⟨hB_nc, hτB, _⟩
  · exfalso; apply hnc; have _ := hA_cyc.isMulCommutative; have _ := hB_cyc.isMulCommutative
    exact ⟨⟨fun _ _ ↦ e.symm.injective (by rw [map_mul, map_mul, mul_comm'])⟩⟩
  · exact Or.inr ⟨by rw [hτ, hτA, hτB], B, A, hBn, hAn, hcomp.symm, hB_nc, hA_cyc,
      ⟨c, d, hc, hd, hcd, hB⟩, ⟨a, b, ha, hb, hab, hA⟩⟩
  · exact Or.inr ⟨by rw [hτ, hτA, hτB], A, B, hAn, hBn, hcomp, hA_nc, hB_cyc,
      ⟨a, b, ha, hb, hab, hA⟩, ⟨c, d, hc, hd, hcd, hB⟩⟩
  · exact Or.inl ⟨by rw [hτ, hτA, hτB], A, B, hAn, hBn, hcomp, hA_nc, hB_nc,
      ⟨a, b, ha, hb, hab, hA⟩, ⟨c, d, hc, hd, hcd, hB⟩⟩
end SquarefreeFourPrimes

section Lemma52
open Subgroup

/-- Every Leinster group $G$ of squarefree order $pqrs$ ($p < q < r < s$ primes) has between $8$
and $10$ normal subgroups inclusive. -/
theorem lem_52 {G : Type*} [Group G] {p q r s : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hcard : Nat.card G = p * q * r * s) (hL : Group.IsLeinster G) :
    8 ≤ Group.normalSubgroupCount G ∧ Group.normalSubgroupCount G ≤ 10 := by
  classical
  have := hL.finite
  have hgt7 := Group.seven_lt_normalSubgroupCount_of_isLeinster_of_card_eq_four_distinct_primes
    hp hq hr hs hpq hqr hrs hcard hL
  refine ⟨by omega, ?_⟩
  have hnc := not_isMulCommutative_of_isLeinster_of_card_eq_four_primes
    hp hq hr hs hpq hqr hrs hcard hL
  obtain ⟨S₁, S₂, S₃, hcount, hS1, hS2, hS3, _, hS2_mem, hS1_le, hS3_le⟩ :=
    normalSublattice_partition_four_primes hp hq hr hs hpq hqr hrs hcard hnc
  by_contra h10
  have hsq : Squarefree (Nat.card G) := hcard ▸ squarefree_four_primes hp hq hr hs hpq hqr hrs
  by_cases hS2_ge4 : 4 ≤ S₂.card
  · rcases normalSubgroupCount_eq_nine_or_twelve_of_four_le_S2 hnc hp hq hr hs hpq hqr hrs hcard
        hS2 hS2_ge4 with ⟨h9, _⟩ | ⟨_, A, B, _, _, hcomp, hA_nc, hB_cyc,
          ⟨a, b, ha, hb, hab, hA⟩, ⟨c, d, hc, hd, hcd, hB⟩⟩
    · omega
    · have hcop : (Nat.card A).Coprime (Nat.card B) :=
        (Nat.squarefree_mul_iff.mp (hcomp.card_mul_card.symm ▸ hsq)).1
      have hsumA := (structure_of_two_primes_group ha hb hab hA).elim
        (fun h ↦ (hA_nc h.1).elim) (·.2.2)
      have hsumB := (structure_of_two_primes_group hc hd hcd hB).elim
        (·.2.2) (fun h ↦ (h.1 hB_cyc).elim)
      have hsumG : (1 + b + a * b) * ((1 + c) * (1 + d)) = 2 * (a * b * c * d) := by
        have h1 := hL.normalSubgroupOrderSum_eq
        rw [Group.normalSubgroupOrderSum_eq_mul_of_normal_isComplement hcomp hcop,
          hsumA, hsumB, ← hcomp.card_mul_card, hA, hB] at h1; linarith only [h1]
      have hG_eq : Nat.card G = a * b * c * d := by rw [← hcomp.card_mul_card, hA, hB]; ring
      have two_eq : ∀ {x y : ℕ}, x.Prime → y.Prime → x < y → 2 ∣ x * y → x = 2 :=
        fun hx hy hxy h ↦ (Nat.prime_two.dvd_mul.mp h).elim
          (fun h' ↦ ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hx).mp h').symm)
          fun h' ↦ by have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hy).mp h'
                      have := hx.two_le; omega
      by_cases h2B : 2 ∣ Nat.card B
      · have hc2 := two_eq hc hd hcd (hB ▸ h2B); subst hc2
        have _ : Nontrivial A := Finite.one_lt_card_iff_nontrivial.mp
          (by rw [hA]; nlinarith only [ha.two_le, hb.two_le])
        have hdA : ¬ d ∣ Nat.card A := fun hdvd ↦
          hd.not_dvd_one (hcop.symm.gcd_eq_one ▸ Nat.dvd_gcd (hB ▸ dvd_mul_left d 2) hdvd)
        exact lem_51 (hA ▸ squarefree_two_primes ha hb hab) hd hcd.ne' hdA hB_cyc hB
          ((Group.isLeinster_congr (mulEquivProdOfNormalIsComplement hcomp)).mpr hL)
      · have h4B : 4 ∣ (1 + c) * (1 + d) := mul_dvd_mul
          (odd_one.add_odd (hc.odd_of_ne_two fun h ↦ h2B (hB ▸ h ▸ dvd_mul_right 2 d))).two_dvd
          (odd_one.add_odd (hd.odd_of_ne_two fun h ↦ h2B (hB ▸ h ▸ dvd_mul_left 2 c))).two_dvd
        by_cases h2G : 2 ∣ Nat.card G
        · have ha2 := two_eq ha hb hab ((Nat.prime_two.dvd_mul.mp
            (by rwa [hG_eq, mul_assoc (a * b)] at h2G)).resolve_right fun h ↦ h2B (hB ▸ h))
          subst ha2; obtain ⟨k, hk⟩ := hb.odd_of_ne_two hab.ne'
          obtain ⟨m, hm⟩ := hsumG ▸
            mul_dvd_mul (show 2 ∣ 1 + b + 2 * b from ⟨3 * k + 2, by omega⟩) h4B
          exact Nat.prime_two.not_isUnit (hsq 2 ⟨m, by rw [hG_eq]; linarith only [hm]⟩)
        · obtain ⟨k, hk⟩ := (hsumG ▸ dvd_mul_of_dvd_right h4B _ : 4 ∣ 2 * (a * b * c * d))
          exact h2G ⟨k, by rw [hG_eq]; linarith only [hk]⟩
  · have ⟨hS1_eq, hS2_eq, hS3_eq⟩ : S₁.card = 3 ∧ S₂.card = 3 ∧ S₃.card = 3 :=
      ⟨by omega, by omega, by omega⟩
    obtain ⟨N₁, N₂, N₃, h12', h13', h23', hS3_eq'⟩ := Finset.card_eq_three.mp hS3_eq
    let l₁ := (N₁ : Subgroup G).index; let l₂ := (N₂ : Subgroup G).index
    let l₃ := (N₃ : Subgroup G).index
    have hl1 := hS3 N₁ (hS3_eq' ▸ by simp); have hl2 := hS3 N₂ (hS3_eq' ▸ by simp)
    have hl3 := hS3 N₃ (hS3_eq' ▸ by simp)
    have hne_idx : ∀ {X Y : NLat G}, X ≠ Y → (X : Subgroup G).index ≠ (Y : Subgroup G).index :=
      fun hne h ↦
        hne (injOn_index_normalSublattice hsq Set.univ (Set.mem_univ _) (Set.mem_univ _) h)
    have hl12 := hne_idx h12'; have hl13 := hne_idx h13'; have hl23 := hne_idx h23'
    obtain ⟨l₄, hl4_eq⟩ := (((Nat.coprime_primes hl1 hl3).mpr hl13).mul_left
        ((Nat.coprime_primes hl2 hl3).mpr hl23)).mul_dvd_of_dvd_of_dvd
      (((Nat.coprime_primes hl1 hl2).mpr hl12).mul_dvd_of_dvd_of_dvd
        (index_dvd_card (H := (N₁ : Subgroup G))) (index_dvd_card (H := (N₂ : Subgroup G))))
      (index_dvd_card (H := (N₃ : Subgroup G)))
    have hl4 := fourth_prime_of_three_primes_mul
      hp hq hr hs hpq hqr hrs hl1 hl2 hl3 hl12 hl13 hl23 (by rw [← hcard]; exact hl4_eq.symm)
    have hc1 : Nat.card (N₁ : Subgroup G) = l₄ * l₂ * l₃ := Nat.eq_of_mul_eq_mul_right hl1.pos
      (by linarith only [(N₁ : Subgroup G).card_mul_index, hl4_eq])
    have hc2 : Nat.card (N₂ : Subgroup G) = l₄ * l₁ * l₃ := Nat.eq_of_mul_eq_mul_right hl2.pos
      (by linarith only [(N₂ : Subgroup G).card_mul_index, hl4_eq])
    have hc3 : Nat.card (N₃ : Subgroup G) = l₄ * l₁ * l₂ := Nat.eq_of_mul_eq_mul_right hl3.pos
      (by linarith only [(N₃ : Subgroup G).card_mul_index, hl4_eq])
    have mk_inf : ∀ {X Y : NLat G} {a b c : ℕ}, a.Prime → b.Prime → c.Prime → b ≠ c →
        Nat.card (X : Subgroup G) = l₄ * a * b → Nat.card (Y : Subgroup G) = l₄ * a * c →
        X ⊓ Y ∈ S₂ ∧ Nat.card ((X ⊓ Y : NLat G) : Subgroup G) = l₄ * a :=
      fun {X Y a b c} ha hb hc hbc hX hY ↦ by
        have _ := mem_normalSublattice_iff.mp X.2; have _ := mem_normalSublattice_iff.mp Y.2
        have hinf : Nat.card ((X ⊓ Y : NLat G) : Subgroup G) = l₄ * a := by
          change Nat.card ↥((X : Subgroup G) ⊓ Y) = _
          rw [card_inf_eq_gcd_of_squarefree hsq, hX, hY, Nat.gcd_mul_left,
            ((Nat.coprime_primes hb hc).mpr hbc).gcd_eq_one, mul_one]
        exact ⟨hS2_mem (X ⊓ Y) ⟨l₄, a, hl4, ha, hinf⟩, hinf⟩
    obtain ⟨hK1, hK1_c⟩ := mk_inf hl1 hl3 hl2 hl23.symm hc2 hc3
    obtain ⟨hK2, hK2_c⟩ := mk_inf hl2 hl3 hl1 hl13.symm hc1 (by rw [hc3]; ring)
    obtain ⟨hK3, hK3_c⟩ := mk_inf hl3 hl2 hl1 hl12.symm (by rw [hc1]; ring) (by rw [hc2]; ring)
    let K₁ := N₂ ⊓ N₃; let K₂ := N₁ ⊓ N₃; let K₃ := N₁ ⊓ N₂
    have mk_ne : ∀ {U V : NLat G} {u v : ℕ}, u ≠ v →
        Nat.card (U : Subgroup G) = l₄ * u → Nat.card (V : Subgroup G) = l₄ * v → U ≠ V :=
      fun huv hU hV h ↦ huv (Nat.eq_of_mul_eq_mul_left hl4.pos (by rw [← hU, ← hV, h]))
    have hS2_eq' : S₂ = {K₁, K₂, K₃} := (Finset.eq_of_subset_of_card_le (fun K hK ↦ by
        rcases (by simpa using hK) with rfl | rfl | rfl <;> assumption)
      (by rw [Finset.card_insert_of_notMem
              (by simp [K₁, K₂, K₃, mk_ne hl12 hK1_c hK2_c, mk_ne hl13 hK1_c hK3_c]),
            Finset.card_insert_of_notMem (by simp [K₂, K₃, mk_ne hl23 hK2_c hK3_c]),
            Finset.card_singleton, hS2_eq])).symm
    let Peq : Subgroup.normalSublattice G → Prop := fun N ↦ Nat.card (N : Subgroup G) = l₄
    let Pne : Subgroup.normalSublattice G → Prop := fun N ↦ Nat.card (N : Subgroup G) ≠ l₄
    have hS1_lt : (S₁.filter Peq).card ≤ 1 :=
      Finset.card_le_one.mpr fun _ ha _ hb ↦ normalSublattice_ext_of_card_eq hsq
        ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
    have hne_c : 1 < (S₁.filter Pne).card := by
      have h1 := Finset.card_filter_add_card_filter_not (s := S₁) (p := Peq)
      have h2 : S₁.filter (fun N ↦ ¬ Peq N) = S₁.filter Pne := by ext N; simp [Peq, Pne]
      rw [h2] at h1; omega
    obtain ⟨A, hAf, B, hBf, hAB⟩ := Finset.one_lt_card.mp hne_c
    obtain ⟨hAS1, hAl4⟩ := Finset.mem_filter.mp hAf
    obtain ⟨hBS1, hBl4⟩ := Finset.mem_filter.mp hBf
    have hAp := hS1 A hAS1; have hBp := hS1 B hBS1
    have hJ_card := card_sup_normalSublattice_of_prime hsq hAp hBp hAB
    have hJ_S2 := hS2_mem (A ⊔ B) ⟨_, _, hAp, hBp, hJ_card⟩; rw [hS2_eq'] at hJ_S2
    have hl4_dvd : l₄ ∣ Nat.card (A : Subgroup G) * Nat.card (B : Subgroup G) := by
      rw [← hJ_card]; rcases (by simpa using hJ_S2) with hJ | hJ | hJ <;> rw [hJ] <;>
        [rw [hK1_c]; rw [hK2_c]; rw [hK3_c]] <;> exact dvd_mul_right _ _
    rcases hl4.dvd_mul.mp hl4_dvd with hA' | hB'
    · exact hAl4 ((Nat.prime_dvd_prime_iff_eq hl4 hAp).mp hA').symm
    · exact hBl4 ((Nat.prime_dvd_prime_iff_eq hl4 hBp).mp hB').symm
end Lemma52

end Papers.arxiv_1911_04829

end

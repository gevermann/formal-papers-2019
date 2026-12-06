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
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# General Prime Divisor Upper Bound and Third-Largest Prime Corollary (`arXiv:1908.09420`)

Formalizes the general upper bound on the $(i+1)$-st largest prime factor $p_{k-i}$ of an odd
perfect number $N = p_1^{a_1} \cdots p_k^{a_k}$ ($p_1 < \dots < p_k$) and its corollary for the
third-largest prime factor $a = p_{k-2}$ from Sean Bibby, Pieter Vyncke, and Joshua Zelinsky,
*On the third largest prime divisor of an odd perfect number* (`arXiv:1908.09420v3`,
`main.tex`, lines 79–96).

All proofs rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
In the boundary case $i = k - 1$ (corresponding to $p_1 = N.\mathrm{minFac}$), the proof uses
Servais's inequality $p_1 \le \omega(N)$ together with Euler's factorization theorem for odd
perfect numbers.

## Main declarations

- `Papers.arxiv_1908_09420.nthGreatestPrimeFactor_pow_lt_two_mul`: exact natural-number form
  $p_{k-i}^{2i+2} < 2 N$ for $0 \le i < \omega(N)$.
- `Papers.arxiv_1908_09420.nthGreatestPrimeFactor_lt_two_mul_rpow`: real fractional-power form
  $p_{k-i} < (2 N)^{1/(2i+2)}$ for $0 \le i < \omega(N)$.
- `Papers.arxiv_1908_09420.thirdGreatestPrimeFactor_pow_six_lt_two_mul`: exact sixth-power bound
  $a^6 < 2 N$ for $a = p_{k-2}$.
- `Papers.arxiv_1908_09420.thirdGreatestPrimeFactor_lt_two_mul_rpow_one_sixth`:
  $a < (2 N)^{1/6}$.
- `Papers.arxiv_1908_09420.thirdGreatestPrimeFactor_lt_two_mul_n_rpow_one_sixth`:
  $a < 2 N^{1/6}$.

## Source correspondence

- `main.tex`, lines 79–89 (Theorem 2):
  `nthGreatestPrimeFactor_pow_lt_two_mul` and `nthGreatestPrimeFactor_lt_two_mul_rpow`
  (with index domain $0 \le i < k$ since $p_0$ is undefined for $1$-indexed prime factors
  $p_1 < \dots < p_k$).
- `main.tex`, lines 95–96 (Corollary 3):
  `thirdGreatestPrimeFactor_lt_two_mul_rpow_one_sixth` and
  `thirdGreatestPrimeFactor_lt_two_mul_n_rpow_one_sixth`.
-/

public section

namespace Papers.arxiv_1908_09420

open Finset Nat TauCeti.Nat

private lemma prodPrimePow_eq_prod (n : ℕ) (s : Finset ℕ) :
    prodPrimePow n s = ∏ p ∈ s, p ^ n.factorization p := by
  induction s using Finset.induction_on with
  | empty => rw [prodPrimePow_empty, Finset.prod_empty]
  | insert a s has ih => rw [prodPrimePow_insert has, Finset.prod_insert has, ih]

private lemma card_filter_fin_ge (k a : ℕ) :
    (Finset.univ.filter (fun j : Fin k ↦ a ≤ j.1)).card = k - a := by
  have himg : (Finset.univ.filter (fun j : Fin k ↦ a ≤ j.1)).image Fin.val = Finset.Ico a k := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
    exact ⟨fun ⟨j, hj, h⟩ ↦ h ▸ ⟨hj, j.2⟩, fun ⟨hax, hxk⟩ ↦ ⟨⟨x, hxk⟩, hax, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Ico]

private lemma card_filter_primeFactors_ge {n i : ℕ} (hi : i < n.primeFactors.card) :
    (n.primeFactors.filter (fun p ↦ nthGreatestPrimeFactor n i ≤ p)).card = i + 1 := by
  set k := n.primeFactors.card
  let e := n.primeFactors.orderEmbOfFin rfl
  have hS_eq : n.primeFactors.filter (fun p ↦ nthGreatestPrimeFactor n i ≤ p) =
      (Finset.univ.filter (fun j : Fin k ↦ k - 1 - i ≤ j.1)).image e := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hp, hle⟩
      have hmem : p ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hp
      obtain ⟨j, hj⟩ := hmem
      rw [nthGreatestPrimeFactor_of_lt hi, ← hj, e.le_iff_le] at hle
      exact ⟨j, hle, hj⟩
    · rintro ⟨j, hj, rfl⟩
      refine ⟨Finset.orderEmbOfFin_mem n.primeFactors rfl j, ?_⟩
      rw [nthGreatestPrimeFactor_of_lt hi, e.le_iff_le]
      exact hj
  rw [hS_eq, Finset.card_image_of_injective _ e.injective, card_filter_fin_ge]
  omega

private lemma sum_factorization_ge_of_odd_perfect {n : ℕ} (hp : n.Perfect) (ho : Odd n)
    {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    2 * S.card - 1 ≤ ∑ p ∈ S, n.factorization p := by
  obtain ⟨q, _, _, hq_mem, _, _, _, heven⟩ := odd_perfect_euler_factorization hp ho
  by_cases hqS : q ∈ S
  · rw [← Finset.sum_erase_add S _ hqS]
    have hge2 : ∀ p ∈ S.erase q, 2 ≤ n.factorization p := fun p hpS ↦
      (heven p (hS (Finset.mem_of_mem_erase hpS)) (Finset.ne_of_mem_erase hpS)).2
    have hsum_erase : 2 * (S.erase q).card ≤ ∑ p ∈ S.erase q, n.factorization p := by
      calc 2 * (S.erase q).card = ∑ _p ∈ S.erase q, 2 := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ p ∈ S.erase q, n.factorization p := Finset.sum_le_sum hge2
    have hq_pos : 1 ≤ n.factorization q :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (support_factorization n ▸ hq_mem))
    have hcard_erase : (S.erase q).card = S.card - 1 := Finset.card_erase_of_mem hqS
    have hcard_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨q, hqS⟩
    omega
  · have hge2 : ∀ p ∈ S, 2 ≤ n.factorization p := fun p hpS ↦
      (heven p (hS hpS) (fun hpq ↦ hqS (hpq ▸ hpS))).2
    have hsum : 2 * S.card ≤ ∑ p ∈ S, n.factorization p := by
      calc 2 * S.card = ∑ _p ∈ S, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ p ∈ S, n.factorization p := Finset.sum_le_sum hge2
    omega

private lemma orderEmbOfFin_primeFactors_ge_add_two_mul {n : ℕ} (ho : Odd n)
    (hpos : 0 < n.primeFactors.card) :
    ∀ (m : ℕ) (hm : m < n.primeFactors.card),
      n.minFac + 2 * m ≤ n.primeFactors.orderEmbOfFin rfl ⟨m, hm⟩
  | 0, hm => by
      simpa using (orderEmbOfFin_primeFactors_zero rfl hpos).ge
  | m + 1, hm => by
      have hm_lt : m < n.primeFactors.card := by omega
      have hprev := orderEmbOfFin_primeFactors_ge_add_two_mul ho hpos m hm_lt
      have hlt : n.primeFactors.orderEmbOfFin rfl ⟨m, hm_lt⟩ <
          n.primeFactors.orderEmbOfFin rfl ⟨m + 1, hm⟩ :=
        (n.primeFactors.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))
      have ho1 : Odd (n.primeFactors.orderEmbOfFin rfl ⟨m, hm_lt⟩) :=
        ho.of_dvd_nat (dvd_of_mem_primeFactors (Finset.orderEmbOfFin_mem n.primeFactors rfl _))
      have ho2 : Odd (n.primeFactors.orderEmbOfFin rfl ⟨m + 1, hm⟩) :=
        ho.of_dvd_nat (dvd_of_mem_primeFactors (Finset.orderEmbOfFin_mem n.primeFactors rfl _))
      rcases ho1 with ⟨a, ha⟩
      rcases ho2 with ⟨b, hb⟩
      omega

private lemma two_mul_add_one_lt_four_pow {m : ℕ} (hm : 1 ≤ m) : 2 * m + 1 < 4 ^ m := by
  induction m with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · norm_num
    · have := ih (by omega)
      rw [pow_succ]
      omega

private lemma minFac_pow_two_mul_card_lt_two_mul {n : ℕ} (hp : n.Perfect) (ho : Odd n) :
    n.minFac ^ (2 * n.primeFactors.card) < 2 * n := by
  set k := n.primeFactors.card
  set p₁ := n.minFac
  have h3 : 3 ≤ k :=
    three_le_card_primeFactors_of_odd_of_two_le_abundancyIndex ho hp.abundancyIndex_eq_two.ge
  have hn0 : n ≠ 0 := hp.2.ne'
  have hn1 : n ≠ 1 := by have := hp.primitiveNonDeficient.two_le; omega
  have hp₁_pr : p₁.Prime := Nat.minFac_prime hn1
  have hp₁_mem : p₁ ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp₁_pr, Nat.minFac_dvd n, hn0⟩
  obtain ⟨hp₁_odd, hp₁_ge3⟩ := odd_and_three_le_of_odd_of_mem_primeFactors ho hp₁_mem
  have hservais : p₁ ≤ k := hp.minFac_le_card_primeFactors
  set m := p₁ / 2
  have hp₁_eq : p₁ = 2 * m + 1 := by rcases hp₁_odd with ⟨r, hr⟩; omega
  have hm1 : 1 ≤ m := by omega
  set T := n.primeFactors.filter (fun p ↦ 2 * p₁ ≤ p)
  have hT_sub : T ⊆ n.primeFactors := Finset.filter_subset _ _
  have hT_card : m ≤ T.card := by
    let e := n.primeFactors.orderEmbOfFin rfl
    let J := Finset.univ.filter (fun j : Fin k ↦ m + 1 ≤ j.1)
    have hJ_sub : J.image e ⊆ T := by
      intro p hpJ
      rcases Finset.mem_image.mp hpJ with ⟨j, hj, rfl⟩
      have hj_ge : m + 1 ≤ j.1 := (Finset.mem_filter.mp hj).2
      have hge : p₁ + 2 * j.1 ≤ e j :=
        orderEmbOfFin_primeFactors_ge_add_two_mul ho (by omega) j.1 j.2
      exact Finset.mem_filter.mpr
        ⟨Finset.orderEmbOfFin_mem n.primeFactors rfl j, by omega⟩
    have hJ_card : J.card = k - (m + 1) := card_filter_fin_ge k (m + 1)
    have hle : J.card ≤ T.card := by
      rw [← Finset.card_image_of_injective J e.injective]
      exact Finset.card_le_card hJ_sub
    omega
  obtain ⟨q, _, _, hq_mem, _, _, _, heven⟩ := odd_perfect_euler_factorization hp ho
  let f : ℕ → ℕ := fun p ↦ if p = q then 1 else 2
  have hf_le : ∀ p ∈ n.primeFactors, f p ≤ n.factorization p := by
    intro p hp_mem
    dsimp only [f]
    split_ifs with hpq
    · subst hpq
      exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (support_factorization n ▸ hq_mem))
    · exact (heven p hp_mem hpq).2
  have hsum_all : ∑ p ∈ n.primeFactors, f p = 2 * k - 1 := by
    rw [← Finset.sum_erase_add n.primeFactors f hq_mem]
    have herase : ∑ p ∈ n.primeFactors.erase q, f p = ∑ _p ∈ n.primeFactors.erase q, 2 := by
      refine Finset.sum_congr rfl fun p hp_mem ↦ ?_
      simp [f, Finset.ne_of_mem_erase hp_mem]
    rw [herase, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hq_mem]
    have hfq : f q = 1 := by simp [f]
    rw [hfq]
    omega
  have hsum_T : 2 * m ≤ 1 + ∑ p ∈ T, f p := by
    by_cases hqT : q ∈ T
    · rw [← Finset.sum_erase_add T f hqT]
      have herase : ∑ p ∈ T.erase q, f p = ∑ _p ∈ T.erase q, 2 := by
        refine Finset.sum_congr rfl fun p hpT ↦ ?_
        simp [f, Finset.ne_of_mem_erase hpT]
      rw [herase, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hqT]
      have hfq : f q = 1 := by simp [f]
      rw [hfq]
      omega
    · have hall : ∑ p ∈ T, f p = ∑ _p ∈ T, 2 := by
        refine Finset.sum_congr rfl fun p hpT ↦ ?_
        have hne : p ≠ q := fun hpq ↦ hqT (hpq ▸ hpT)
        simp [f, hne]
      rw [hall, Finset.sum_const, smul_eq_mul]
      omega
  have hn_prod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
    (prodPrimePow_eq_prod n n.primeFactors).symm.trans
      (isExactDivisor_self hn0).prodPrimePow_primeFactors
  have hprod_le_n : ∏ p ∈ n.primeFactors, p ^ f p ≤ n := by
    calc ∏ p ∈ n.primeFactors, p ^ f p
        ≤ ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
          Finset.prod_le_prod fun p hp_mem ↦
            Nat.pow_le_pow_right (prime_of_mem_primeFactors hp_mem).pos (hf_le p hp_mem)
      _ = n := hn_prod
  have hsdiff_le : ∏ p ∈ n.primeFactors \ T, p₁ ^ f p ≤ ∏ p ∈ n.primeFactors \ T, p ^ f p := by
    refine Finset.prod_le_prod fun p hp_mem ↦ Nat.pow_le_pow_left ?_ (f p)
    have hpf := (Finset.mem_sdiff.mp hp_mem).1
    exact Nat.minFac_le_of_dvd (prime_of_mem_primeFactors hpf).two_le (dvd_of_mem_primeFactors hpf)
  have hT_le : (∏ p ∈ T, 2 ^ f p) * (∏ p ∈ T, p₁ ^ f p) ≤ ∏ p ∈ T, p ^ f p := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod fun p hpT ↦ ?_
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (Finset.mem_filter.mp hpT).2 (f p)
  have hpow_le_n : 2 ^ (∑ p ∈ T, f p) * p₁ ^ (2 * k - 1) ≤ n := by
    calc 2 ^ (∑ p ∈ T, f p) * p₁ ^ (2 * k - 1)
        = (∏ p ∈ T, 2 ^ f p) * (∏ p ∈ n.primeFactors, p₁ ^ f p) := by
            rw [← hsum_all, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
      _ = (∏ p ∈ T, 2 ^ f p) * ((∏ p ∈ n.primeFactors \ T, p₁ ^ f p) * (∏ p ∈ T, p₁ ^ f p)) := by
            rw [Finset.prod_sdiff hT_sub]
      _ = (∏ p ∈ n.primeFactors \ T, p₁ ^ f p) * ((∏ p ∈ T, 2 ^ f p) * (∏ p ∈ T, p₁ ^ f p)) := by
            ring
      _ ≤ (∏ p ∈ n.primeFactors \ T, p ^ f p) * (∏ p ∈ T, p ^ f p) :=
            Nat.mul_le_mul hsdiff_le hT_le
      _ = ∏ p ∈ n.primeFactors, p ^ f p := Finset.prod_sdiff hT_sub
      _ ≤ n := hprod_le_n
  have h4m : p₁ < 2 ^ (2 * m) := by
    calc p₁ = 2 * m + 1 := hp₁_eq
      _ < 4 ^ m := two_mul_add_one_lt_four_pow hm1
      _ = (2 ^ 2) ^ m := by norm_num
      _ = 2 ^ (2 * m) := (pow_mul 2 2 m).symm
  have hpow_pos : 0 < p₁ ^ (2 * k - 1) := pow_pos hp₁_pr.pos _
  calc p₁ ^ (2 * k) = p₁ * p₁ ^ (2 * k - 1) := by
        rw [← _root_.pow_succ', show 2 * k - 1 + 1 = 2 * k by omega]
    _ < 2 ^ (2 * m) * p₁ ^ (2 * k - 1) := Nat.mul_lt_mul_of_pos_right h4m hpow_pos
    _ ≤ 2 ^ (1 + ∑ p ∈ T, f p) * p₁ ^ (2 * k - 1) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hsum_T)
    _ = 2 * (2 ^ (∑ p ∈ T, f p) * p₁ ^ (2 * k - 1)) := by rw [pow_add, pow_one, mul_assoc]
    _ ≤ 2 * n := Nat.mul_le_mul_left 2 hpow_le_n

/-- General upper bound on the $(i+1)$-st largest prime divisor $p_{k-i}$ of an odd perfect number
$n$ (exact integer form): for $0 \le i < \omega(n)$, $p_{k-i}^{2i+2} < 2 n$. -/
theorem nthGreatestPrimeFactor_pow_lt_two_mul {n i : ℕ} (hp : n.Perfect) (ho : Odd n)
    (hi : i < n.primeFactors.card) :
    (nthGreatestPrimeFactor n i) ^ (2 * i + 2) < 2 * n := by
  set k := n.primeFactors.card
  have h3 : 3 ≤ k :=
    three_le_card_primeFactors_of_odd_of_two_le_abundancyIndex ho hp.abundancyIndex_eq_two.ge
  rcases eq_or_ne i 0 with rfl | hi0
  · rw [nthGreatestPrimeFactor_zero (by omega)]
    exact hp.primitiveNonDeficient.greatestPrimeFactor_sq_lt_two_mul
  · rcases eq_or_lt_of_le (show i ≤ k - 1 by omega) with rfl | hilt
    · rw [nthGreatestPrimeFactor_card_sub_one (by omega),
        show 2 * (k - 1) + 2 = 2 * k by omega]
      exact minFac_pow_two_mul_card_lt_two_mul hp ho
    · set p₀ := nthGreatestPrimeFactor n i
      set S := n.primeFactors.filter (fun p ↦ p₀ ≤ p)
      set M := prodPrimePow n S
      have hS_sub : S ⊆ n.primeFactors := Finset.filter_subset _ _
      have hS_card : S.card = i + 1 := card_filter_primeFactors_ge hi
      have hM_ex : IsExactDivisor M n := isExactDivisor_prodPrimePow
      have hM_pf : M.primeFactors = S := by
        rw [primeFactors_prodPrimePow, Finset.inter_eq_left.mpr hS_sub]
      have hp₀_mem_S : p₀ ∈ S :=
        Finset.mem_filter.mpr ⟨nthGreatestPrimeFactor_mem_primeFactors hi, le_rfl⟩
      have hp₀_pr : p₀.Prime := nthGreatestPrimeFactor_prime hi
      have hM_gt : 1 < M := by
        have hdvd : p₀ ∣ M := dvd_of_mem_primeFactors (hM_pf ▸ hp₀_mem_S)
        have hle : p₀ ≤ M := Nat.le_of_dvd hM_ex.pos hdvd
        exact lt_of_lt_of_le hp₀_pr.one_lt hle
      have hM_lt : M < n := by
        refine lt_of_le_of_ne (Nat.le_of_dvd hp.2 hM_ex.dvd) fun hMn ↦ ?_
        have hSeq : S = n.primeFactors := by rw [← hM_pf, hMn]
        have : S.card = k := congrArg Finset.card hSeq
        omega
      have hmin : ∀ p ∈ M.primeFactors, p₀ ≤ p := fun p hpM ↦
        (Finset.mem_filter.mp (hM_pf ▸ hpM)).2
      have hmtype : p₀ * M < 2 * n :=
        mul_lt_two_mul_of_exact_properDivisor hp ho hM_gt hM_lt hM_ex hmin
      have hsum_exp : 2 * i + 1 ≤ ∑ p ∈ S, n.factorization p := by
        have := sum_factorization_ge_of_odd_perfect hp ho hS_sub
        omega
      have hp₀_pow_le_M : p₀ ^ (2 * i + 1) ≤ M := by
        calc p₀ ^ (2 * i + 1) ≤ p₀ ^ (∑ p ∈ S, n.factorization p) :=
              Nat.pow_le_pow_right hp₀_pr.pos hsum_exp
          _ = ∏ p ∈ S, p₀ ^ n.factorization p := (Finset.prod_pow_eq_pow_sum S _ p₀).symm
          _ ≤ ∏ p ∈ S, p ^ n.factorization p :=
              Finset.prod_le_prod fun p hpS ↦
                Nat.pow_le_pow_left (Finset.mem_filter.mp hpS).2 _
          _ = M := (prodPrimePow_eq_prod n S).symm
      calc p₀ ^ (2 * i + 2) = p₀ * p₀ ^ (2 * i + 1) := by rw [← _root_.pow_succ']
        _ ≤ p₀ * M := Nat.mul_le_mul_left p₀ hp₀_pow_le_M
        _ < 2 * n := hmtype

/-- General upper bound on the $(i+1)$-st largest prime divisor $p_{k-i}$ of an odd perfect number
$n$ (real fractional-power form): for $0 \le i < \omega(n)$,
$p_{k-i} < (2 n)^{1 / (2 i + 2)}$. -/
theorem nthGreatestPrimeFactor_lt_two_mul_rpow {n i : ℕ} (hp : n.Perfect) (ho : Odd n)
    (hi : i < n.primeFactors.card) :
    (nthGreatestPrimeFactor n i : ℝ) < (2 * (n : ℝ)) ^ ((1 : ℝ) / (2 * (i : ℝ) + 2)) := by
  have h := cast_lt_rpow_one (X := nthGreatestPrimeFactor n i) (N := 2 * n) (p := 1)
    (q := 2 * i + 2) (by omega) (by simpa using nthGreatestPrimeFactor_pow_lt_two_mul hp ho hi)
  simpa [Nat.cast_mul, Nat.cast_add] using h

/-- Sixth-power bound on the third-largest prime factor $a = p_{k-2}$ of an odd perfect number $n$:
$a^6 < 2 n$. -/
theorem thirdGreatestPrimeFactor_pow_six_lt_two_mul {n : ℕ} (hp : n.Perfect) (ho : Odd n) :
    thirdGreatestPrimeFactor n ^ 6 < 2 * n := by
  have h3 : 3 ≤ n.primeFactors.card :=
    three_le_card_primeFactors_of_odd_of_two_le_abundancyIndex ho hp.abundancyIndex_eq_two.ge
  simpa [nthGreatestPrimeFactor_two h3] using
    nthGreatestPrimeFactor_pow_lt_two_mul hp ho (i := 2) (by omega)

/-- Corollary of the general prime-divisor bound at $i = 2$: the third-largest prime factor $a$ of
an odd perfect number $n$ satisfies $a < (2 n)^{1/6}$. -/
theorem thirdGreatestPrimeFactor_lt_two_mul_rpow_one_sixth {n : ℕ} (hp : n.Perfect) (ho : Odd n) :
    (thirdGreatestPrimeFactor n : ℝ) < (2 * (n : ℝ)) ^ ((1 : ℝ) / 6) := by
  have h3 : 3 ≤ n.primeFactors.card :=
    three_le_card_primeFactors_of_odd_of_two_le_abundancyIndex ho hp.abundancyIndex_eq_two.ge
  have h := nthGreatestPrimeFactor_lt_two_mul_rpow hp ho (i := 2) (by omega)
  rw [nthGreatestPrimeFactor_two h3] at h
  norm_num at h
  exact h

/-- Corollary of the general prime-divisor bound: the third-largest prime factor $a$ of an odd
perfect number $n$ satisfies $a < 2 n^{1/6}$. -/
theorem thirdGreatestPrimeFactor_lt_two_mul_n_rpow_one_sixth {n : ℕ} (hp : n.Perfect)
    (ho : Odd n) :
    (thirdGreatestPrimeFactor n : ℝ) < 2 * (n : ℝ) ^ ((1 : ℝ) / 6) := by
  have h6 : thirdGreatestPrimeFactor n ^ 6 < 2 ^ 6 * n ^ 1 := by
    have hlt := thirdGreatestPrimeFactor_pow_six_lt_two_mul hp ho
    have hn : 1 ≤ n := hp.2
    linarith
  have h := cast_lt_mul_rpow_one (X := thirdGreatestPrimeFactor n) (C := 2) (N := n)
    (p := 1) (q := 6) (by decide) h6
  simpa using h

end Papers.arxiv_1908_09420

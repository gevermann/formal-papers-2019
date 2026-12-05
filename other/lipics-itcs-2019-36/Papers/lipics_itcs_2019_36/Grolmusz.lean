module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sumegha Garg and Jon Schneider, "The Space
   Complexity of Mirror Games", lipics-itcs-2019-36, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2019.36. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Factors

import CslibFrontier.Foundations.Data.Nat.Choose
import CslibFrontier.Foundations.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Grolmusz's Superpolynomial Modulo-Composite Set Family (Theorem 6)

Formalizes Theorem 6 (Grolmusz 2000): for every positive integer `k` with `r > 1` distinct prime
divisors, there exist `c > 0` and `N₀` such that for all `N ≥ N₀`, there is a family `ℱ` of
subsets of `Fin N` of size at least `exp (c * (log N)^r / (log log N)^(r - 1))` with
`|B| ≡ 0 (mod k)` for every `B ∈ ℱ` and `|B₁ ∩ B₂| ≢ 0 (mod k)` for all distinct `B₁, B₂ ∈ ℱ`.
Proved unconditionally via Barrington–Beigel–Rudich low-degree prime-power indicator polynomials
(Lucas' theorem + upper-negation binomial identity + CRT) and Grolmusz's multilinear expansion.
Also includes a small-`N` witness (`k = 6`, `N = 3`) showing `N₀ ≤ N` is necessary.
-/

public section

namespace Papers.lipics_itcs_2019_36

open Finset

/-! ### Step 1: Prime-Power Divisibility Indicator via Lucas' Theorem -/

/-- For a prime `p`, any exponent `e`, and any `s : ℕ`,
`C(s + p^e - 1, p^e - 1) ≡ 1 (mod p)` if `p^e ∣ s` and `≡ 0 (mod p)` otherwise. -/
private theorem choose_add_prime_pow_sub_one_modEq {p : ℕ} [Fact p.Prime] :
    ∀ (e s : ℕ),
      (s + p ^ e - 1).choose (p ^ e - 1) ≡ (if p ^ e ∣ s then 1 else 0) [MOD p]
  | 0, s => by
    simp [Nat.ModEq]
  | e + 1, s => by
    have hp : p.Prime := Fact.out
    have hp_pos : 0 < p := hp.pos
    have hq_pos : 0 < p ^ e := pow_pos hp_pos e
    set q := p ^ e
    have hqp : p ^ (e + 1) = q * p := pow_succ p e
    have hqp_sub : q * p - 1 = (q - 1) * p + (p - 1) := by
      have : (q - 1) * p + p = q * p := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel hq_pos]
      omega
    have hk_mod : (q * p - 1) % p = p - 1 := by
      rw [hqp_sub, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hk_div : (q * p - 1) / p = q - 1 := by
      rw [hqp_sub, mul_comm (q - 1) p, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt (by omega),
        add_zero]
    rw [hqp]
    have hluc := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p)
      (n := s + q * p - 1) (k := q * p - 1)
    rw [hk_mod, hk_div] at hluc
    by_cases hps : p ∣ s
    · rcases hps with ⟨s', rfl⟩
      have hsum : p * s' + q * p - 1 = (s' + q - 1) * p + (p - 1) := by
        have h1 : (s' + q - 1) * p + p = (s' + q) * p := by
          rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
        have h2 : (s' + q) * p = p * s' + q * p := by ring
        omega
      have hn_mod : (p * s' + q * p - 1) % p = p - 1 := by
        rw [hsum, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have hn_div : (p * s' + q * p - 1) / p = s' + q - 1 := by
        rw [hsum, mul_comm (s' + q - 1) p, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt (by omega),
          add_zero]
      rw [hn_mod, hn_div, Nat.choose_self, one_mul] at hluc
      have hdvd_iff : q * p ∣ p * s' ↔ q ∣ s' := by
        rw [mul_comm q p]
        exact mul_dvd_mul_iff_left hp.ne_zero
      simp only [hdvd_iff]
      exact hluc.trans (choose_add_prime_pow_sub_one_modEq e s')
    · have hmod_pos : 0 < s % p := Nat.pos_of_ne_zero fun h0 => hps (Nat.dvd_of_mod_eq_zero h0)
      have hmod_lt : s % p < p := Nat.mod_lt s hp_pos
      have hsum : s + q * p - 1 = (s / p + q) * p + (s % p - 1) := by
        have hdiv : p * (s / p) + s % p = s := Nat.div_add_mod s p
        have h1 : (s / p + q) * p = p * (s / p) + q * p := by ring
        omega
      have hn_mod : (s + q * p - 1) % p = s % p - 1 := by
        rw [hsum, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have hlt_ch : s % p - 1 < p - 1 := by omega
      rw [hn_mod, Nat.choose_eq_zero_of_lt hlt_ch, zero_mul] at hluc
      have hndvd : ¬ q * p ∣ s := fun h => hps ((dvd_mul_left p q).trans h)
      simp only [hndvd, ↓reduceIte]
      exact hluc

/-! ### Step 2: Upper-Negation Binomial Identity in `ℤ` -/

/-- Exact integer binomial identity: for `m ≤ a` and `z ≤ a`,
`∑ t ∈ range (m + 1), (-1)^t * C(a - t, m - t) * C(z, t) = C(a - z, m)`. -/
private theorem sum_neg_one_pow_choose_sub_mul_choose :
    ∀ (z a m : ℕ), m ≤ a → z ≤ a →
      ∑ t ∈ range (m + 1), (-1 : ℤ) ^ t * ((a - t).choose (m - t) : ℤ) * (z.choose t : ℤ) =
        ((a - z).choose m : ℤ)
  | 0, a, m, _, _ => by
    rw [sum_eq_single 0]
    · simp
    · intro t _ ht0
      rcases Nat.exists_eq_succ_of_ne_zero ht0 with ⟨u, rfl⟩
      simp
    · intro h0; exact absurd (mem_range.mpr (Nat.succ_pos m)) h0
  | z + 1, a, m, hma, hza => by
    cases m with
    | zero => simp
    | succ m' =>
      rw [sum_range_succ']
      have hsplit : ∑ x ∈ range (m' + 1),
          (-1 : ℤ) ^ (x + 1) * ((a - (x + 1)).choose (m' + 1 - (x + 1)) : ℤ) *
            ((z + 1).choose (x + 1) : ℤ) =
          (∑ x ∈ range (m' + 1),
            (-1 : ℤ) ^ (x + 1) * ((a - (x + 1)).choose (m' + 1 - (x + 1)) : ℤ) *
              (z.choose (x + 1) : ℤ)) -
          (∑ x ∈ range (m' + 1),
            (-1 : ℤ) ^ x * (((a - 1) - x).choose (m' - x) : ℤ) * (z.choose x : ℤ)) := by
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun x _ => ?_
        have hch : ((z + 1).choose (x + 1) : ℤ) = (z.choose (x + 1) : ℤ) + (z.choose x : ℤ) := by
          rw [Nat.choose_succ_succ, add_comm]
          push_cast
          ring
        have hsub1 : a - (x + 1) = (a - 1) - x := by omega
        have hsub2 : m' + 1 - (x + 1) = m' - x := by omega
        rw [hch, pow_succ, hsub1, hsub2]
        ring
      rw [hsplit]
      have hfirst : (∑ x ∈ range (m' + 1),
            (-1 : ℤ) ^ (x + 1) * ((a - (x + 1)).choose (m' + 1 - (x + 1)) : ℤ) *
              (z.choose (x + 1) : ℤ)) +
          (-1 : ℤ) ^ 0 * ((a - 0).choose (m' + 1 - 0) : ℤ) * ((z + 1).choose 0 : ℤ) =
          ((a - z).choose (m' + 1) : ℤ) := by
        have h1 := sum_neg_one_pow_choose_sub_mul_choose z a (m' + 1) hma (by omega)
        rw [sum_range_succ'] at h1
        simpa using h1
      have hsecond : ∑ x ∈ range (m' + 1),
          (-1 : ℤ) ^ x * (((a - 1) - x).choose (m' - x) : ℤ) * (z.choose x : ℤ) =
          (((a - 1) - z).choose m' : ℤ) :=
        sum_neg_one_pow_choose_sub_mul_choose z (a - 1) m' (by omega) (by omega)
      have hpascal : ((a - z).choose (m' + 1) : ℤ) =
          (((a - (z + 1)).choose (m' + 1) : ℤ)) + (((a - (z + 1)).choose m' : ℤ)) := by
        have heq : a - z = (a - (z + 1)) + 1 := by omega
        rw [heq, Nat.choose_succ_succ, add_comm]
        push_cast
        ring
      have hsub_eq : (a - 1) - z = a - (z + 1) := by omega
      rw [hsecond, hsub_eq] at *
      linarith

/-! ### Step 3: Explicit BBR–Grolmusz Set Family Construction -/

/-- Given `k > 0` with `r` distinct prime factors `p : Fin r ≃ k.primeFactors`, exponents
`e : Fin r → ℕ`, `q i = (p i)^(e i)`, `d = sup_i (q i - 1)`, and `w = (∏ i, q i) - 1`,
there exist coefficients `α : ℕ → ℕ` with `α t < k` such that for all `z ≤ w`,
`k ∣ ∑ t ∈ range (d + 1), α t * C(z, t) ↔ z = w`. -/
private theorem exists_bbr_coeffs {k : ℕ} (hk : 0 < k) {r : ℕ}
    (p : Fin r ≃ k.primeFactors) (e : Fin r → ℕ) :
    let q : Fin r → ℕ := fun i => (p i).1 ^ e i
    let d : ℕ := univ.sup fun i => q i - 1
    let w : ℕ := (∏ i : Fin r, q i) - 1
    ∃ α : ℕ → ℕ, (∀ t, α t < k) ∧
      ∀ z ≤ w, k ∣ (∑ t ∈ range (d + 1), α t * z.choose t) ↔ z = w := by
  intro q d w
  have hp_prime : ∀ i : Fin r, (p i).1.Prime := fun i => Nat.prime_of_mem_primeFactors (p i).2
  have hp_dvd : ∀ i : Fin r, (p i).1 ∣ k := fun i => Nat.dvd_of_mem_primeFactors (p i).2
  have hp_inj : Function.Injective fun i : Fin r => (p i).1 := fun i j hij =>
    p.injective (Subtype.ext hij)
  set M : ℕ := ∏ i : Fin r, (p i).1
  have hM_dvd : M ∣ k := by
    have heq : M = ∏ x ∈ k.primeFactors, x := by
      dsimp only [M]
      exact Fintype.prod_equiv p (fun i => (p i).1) (fun x => x.1) (fun _ => rfl)
        |>.trans (prod_coe_sort k.primeFactors id)
    rw [heq]
    exact Nat.prod_primeFactors_dvd k
  have hM_pos : 0 < M := prod_pos fun i _ => (hp_prime i).pos
  have hcoprime : ∀ i : Fin r, Nat.Coprime (∏ j ∈ univ.erase i, (p j).1) (p i).1 := by
    intro i
    refine Nat.Coprime.prod_left fun j hj => ?_
    have hne : (p j).1 ≠ (p i).1 := fun h => (mem_erase.mp hj).1 (hp_inj h)
    exact (hp_prime j).coprime_iff_not_dvd.mpr fun hd =>
      hne (((hp_prime i).dvd_iff_eq (hp_prime j).ne_one).mp hd).symm
  -- CRT multipliers `u i : ℤ` with `u i * (∏ j ≠ i, p j) ≡ 1 (mod p i)`
  let Mi : Fin r → ℕ := fun i => ∏ j ∈ univ.erase i, (p j).1
  let u : Fin r → ℤ := fun i => Nat.gcdA (Mi i) (p i).1
  have hu_self : ∀ i : Fin r, ((p i).1 : ℤ) ∣ u i * (Mi i : ℤ) - 1 := by
    intro i
    have hbez := Nat.gcd_eq_gcd_ab (Mi i) (p i).1
    rw [hcoprime i] at hbez
    push_cast at hbez
    refine ⟨-Nat.gcdB (Mi i) (p i).1, ?_⟩
    dsimp only [u]
    linarith
  have hu_other : ∀ i j : Fin r, i ≠ j → ((p i).1 : ℤ) ∣ (Mi j : ℤ) := by
    intro i j hij
    exact_mod_cast dvd_prod_of_mem (fun x : Fin r => (p x).1) (mem_erase.mpr ⟨hij, mem_univ i⟩)
  -- Per-prime integer coefficients `ci i t` representing `1 - C(w - z + q i - 1, q i - 1)`
  let ci : Fin r → ℕ → ℤ := fun i t =>
    if t = 0 then 1 - ((w + q i - 1).choose (q i - 1) : ℤ)
    else if t ≤ q i - 1 then -((-1 : ℤ) ^ t * ((w + q i - 1 - t).choose (q i - 1 - t) : ℤ))
    else 0
  have hci_eval : ∀ (i : Fin r) (z : ℕ), z ≤ w →
      ∑ t ∈ range (d + 1), ci i t * (z.choose t : ℤ) =
        1 - ((w - z + q i - 1).choose (q i - 1) : ℤ) := by
    intro i z hzw
    have hqi_pos : 1 ≤ q i := one_le_pow₀ (hp_prime i).one_le
    have hqi_le : q i - 1 ≤ d := le_sup (f := fun j => q j - 1) (mem_univ i)
    have hzero : ∀ t ∈ range (d + 1), q i - 1 < t → ci i t * (z.choose t : ℤ) = 0 := by
      intro t _ ht
      have ht0 : t ≠ 0 := by omega
      have hnt : ¬ t ≤ q i - 1 := by omega
      simp only [ci, ht0, hnt, ↓reduceIte, zero_mul]
    have htrunc : ∑ t ∈ range (d + 1), ci i t * (z.choose t : ℤ) =
        ∑ t ∈ range (q i - 1 + 1), ci i t * (z.choose t : ℤ) := by
      symm
      refine sum_subset (range_mono (by omega)) fun t ht hnot => ?_
      rw [mem_range] at ht hnot
      exact hzero t (mem_range.mpr ht) (by omega)
    rw [htrunc]
    have hsum_neg := sum_neg_one_pow_choose_sub_mul_choose z (w + q i - 1) (q i - 1)
      (by omega) (by omega)
    have hrew : ∑ t ∈ range (q i - 1 + 1), ci i t * (z.choose t : ℤ) =
        1 - ∑ t ∈ range (q i - 1 + 1),
          (-1 : ℤ) ^ t * (((w + q i - 1) - t).choose ((q i - 1) - t) : ℤ) * (z.choose t : ℤ) := by
      have h0mem : 0 ∈ range (q i - 1 + 1) := mem_range.mpr (Nat.succ_pos _)
      rw [← add_sum_erase _ _ h0mem, ← add_sum_erase _ _ h0mem]
      have hrest : ∑ t ∈ (range (q i - 1 + 1)).erase 0, ci i t * (z.choose t : ℤ) =
          - ∑ t ∈ (range (q i - 1 + 1)).erase 0,
            (-1 : ℤ) ^ t * (((w + q i - 1) - t).choose ((q i - 1) - t) : ℤ) * (z.choose t : ℤ) := by
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun t ht => ?_
        obtain ⟨ht0, htr⟩ := mem_erase.mp ht
        have htle : t ≤ q i - 1 := Nat.lt_succ_iff.mp (mem_range.mp htr)
        simp only [ci, ht0, htle, ↓reduceIte]
        ring
      rw [hrest]
      simp [ci]
    rw [hrew, hsum_neg]
    have hsub_eq : w + q i - 1 - z = w - z + q i - 1 := by omega
    rw [hsub_eq]
  -- Combine via CRT and scale by `k / M`, then reduce mod `k` into `{0, ..., k - 1}`
  let coeffInt : ℕ → ℤ := fun t =>
    ((k / M : ℕ) : ℤ) * ∑ i : Fin r, u i * (Mi i : ℤ) * ci i t
  let α : ℕ → ℕ := fun t => (coeffInt t % (k : ℤ)).toNat
  have hα_lt : ∀ t, α t < k := by
    intro t
    have hnonneg : 0 ≤ coeffInt t % (k : ℤ) := Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hk.ne')
    have hlt : coeffInt t % (k : ℤ) < (k : ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast hk)
    have hcoe : ((α t : ℕ) : ℤ) = coeffInt t % (k : ℤ) := Int.toNat_of_nonneg hnonneg
    omega
  have hα_mod : ∀ t, ((α t : ℕ) : ℤ) ≡ coeffInt t [ZMOD (k : ℤ)] := by
    intro t
    have hnonneg : 0 ≤ coeffInt t % (k : ℤ) := Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hk.ne')
    have hcoe : ((α t : ℕ) : ℤ) = coeffInt t % (k : ℤ) := Int.toNat_of_nonneg hnonneg
    rw [hcoe]
    exact Int.mod_modEq (coeffInt t) (k : ℤ)
  refine ⟨α, hα_lt, fun z hzw => ?_⟩
  have hsum_mod : ((∑ t ∈ range (d + 1), α t * z.choose t : ℕ) : ℤ) ≡
      ((k / M : ℕ) : ℤ) * ∑ i : Fin r, u i * (Mi i : ℤ) *
        (1 - ((w - z + q i - 1).choose (q i - 1) : ℤ)) [ZMOD (k : ℤ)] := by
    rw [Nat.cast_sum]
    simp_rw [Nat.cast_mul]
    have h1 : ∑ t ∈ range (d + 1), ((α t : ℕ) : ℤ) * (z.choose t : ℤ) ≡
        ∑ t ∈ range (d + 1), coeffInt t * (z.choose t : ℤ) [ZMOD (k : ℤ)] := by
      rw [Int.modEq_iff_dvd, ← sum_sub_distrib]
      refine dvd_sum fun t _ => ?_
      rw [← sub_mul]
      exact dvd_mul_of_dvd_left (Int.modEq_iff_dvd.mp (hα_mod t)) _
    have h2 : ∑ t ∈ range (d + 1), coeffInt t * (z.choose t : ℤ) =
        ((k / M : ℕ) : ℤ) * ∑ i : Fin r, u i * (Mi i : ℤ) *
          (1 - ((w - z + q i - 1).choose (q i - 1) : ℤ)) := by
      simp_rw [coeffInt, mul_assoc, ← mul_sum, sum_mul, mul_assoc]
      congr 1
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [← mul_sum, ← mul_sum, hci_eval i z hzw]
    rwa [← h2]
  set S : ℤ := ∑ i : Fin r, u i * (Mi i : ℤ) * (1 - ((w - z + q i - 1).choose (q i - 1) : ℤ))
  have hk_dvd_iff : k ∣ (∑ t ∈ range (d + 1), α t * z.choose t) ↔ (M : ℤ) ∣ S := by
    have hcast : k ∣ (∑ t ∈ range (d + 1), α t * z.choose t) ↔
        (k : ℤ) ∣ ((∑ t ∈ range (d + 1), α t * z.choose t : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.symm
    rw [hcast, Int.ModEq.dvd_iff hsum_mod]
    have hkm : (k : ℤ) = ((k / M : ℕ) : ℤ) * (M : ℤ) := by
      exact_mod_cast (Nat.div_mul_cancel hM_dvd).symm
    have hkm_ne : ((k / M : ℕ) : ℤ) ≠ 0 := by
      have hpos : 0 < k / M := Nat.div_pos (Nat.le_of_dvd hk hM_dvd) hM_pos
      exact_mod_cast hpos.ne'
    rw [hkm]
    exact mul_dvd_mul_iff_left hkm_ne
  rw [hk_dvd_iff]
  have hprod_dvd_nat : ∀ (f : Fin r → ℕ) (n : ℕ),
      (∀ i j : Fin r, i ≠ j → Nat.Coprime (f i) (f j)) →
      (∀ i : Fin r, f i ∣ n) → (∏ i : Fin r, f i) ∣ n := by
    intro f n hcp hall
    have haux : ∀ s : Finset (Fin r), (∏ i ∈ s, f i) ∣ n := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [prod_insert ha]
        have hcp_a : Nat.Coprime (f a) (∏ i ∈ s, f i) :=
          Nat.Coprime.prod_right fun j hj => hcp a j fun h => ha (h ▸ hj)
        exact hcp_a.mul_dvd_of_dvd_of_dvd (hall a) ih
    exact haux univ
  have hM_dvd_S : (M : ℤ) ∣ S ↔ ∀ i : Fin r, ((p i).1 : ℤ) ∣ S := by
    constructor
    · intro h i
      exact (Int.natCast_dvd_natCast.mpr (dvd_prod_of_mem (fun j : Fin r => (p j).1)
        (mem_univ i))).trans h
    · intro hall
      have hnat : M ∣ S.natAbs := by
        refine hprod_dvd_nat (fun i => (p i).1) S.natAbs (fun i j hij => ?_)
          (fun i => Int.natCast_dvd.mp (hall i))
        have hne : (p i).1 ≠ (p j).1 := fun h => hij (hp_inj h)
        exact (hp_prime i).coprime_iff_not_dvd.mpr fun hd =>
          hne (((hp_prime j).dvd_iff_eq (hp_prime i).ne_one).mp hd).symm
      exact Int.natCast_dvd.mpr hnat
  rw [hM_dvd_S]
  have hpi_iff : ∀ i : Fin r, ((p i).1 : ℤ) ∣ S ↔ q i ∣ (w - z) := by
    intro i
    have hterm : S ≡ (1 - ((w - z + q i - 1).choose (q i - 1) : ℤ)) [ZMOD ((p i).1 : ℤ)] := by
      dsimp only [S]
      rw [← add_sum_erase _ _ (mem_univ i)]
      have hother : ∑ j ∈ univ.erase i,
          u j * (Mi j : ℤ) * (1 - ((w - z + q j - 1).choose (q j - 1) : ℤ)) ≡
          0 [ZMOD ((p i).1 : ℤ)] := by
        rw [Int.modEq_zero_iff_dvd]
        refine dvd_sum fun j hj => ?_
        have hne : i ≠ j := (mem_erase.mp hj).1.symm
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hu_other i j hne) _) _
      have hself : u i * (Mi i : ℤ) * (1 - ((w - z + q i - 1).choose (q i - 1) : ℤ)) ≡
          1 * (1 - ((w - z + q i - 1).choose (q i - 1) : ℤ)) [ZMOD ((p i).1 : ℤ)] := by
        refine Int.ModEq.mul_right _ ?_
        exact Int.modEq_iff_dvd.mpr (by simpa using dvd_neg.mpr (hu_self i))
      simpa using hself.add hother
    have : Fact (p i).1.Prime := ⟨hp_prime i⟩
    have hluc := choose_add_prime_pow_sub_one_modEq (p := (p i).1) (e i) (w - z)
    have hlucZ : ((w - z + q i - 1).choose (q i - 1) : ℤ) ≡
        ((if q i ∣ (w - z) then 1 else 0 : ℕ) : ℤ) [ZMOD ((p i).1 : ℤ)] :=
      Int.natCast_modEq_iff.mpr hluc
    have hS_mod : S ≡ 1 - ((if q i ∣ (w - z) then 1 else 0 : ℕ) : ℤ) [ZMOD ((p i).1 : ℤ)] :=
      hterm.trans (Int.ModEq.sub rfl hlucZ)
    rw [← Int.modEq_zero_iff_dvd]
    constructor
    · intro h0
      have h1 := hS_mod.symm.trans h0
      by_contra hndvd
      simp only [hndvd, ↓reduceIte, Nat.cast_zero, sub_zero] at h1
      have hdvd1 : ((p i).1 : ℤ) ∣ 1 := Int.modEq_zero_iff_dvd.mp h1
      have hdvd1' : (p i).1 ∣ 1 := Int.natCast_dvd_natCast.mp hdvd1
      exact (hp_prime i).not_dvd_one hdvd1'
    · intro hdvd
      simp only [hdvd, ↓reduceIte, Nat.cast_one, sub_self] at hS_mod
      exact hS_mod
  simp_rw [hpi_iff]
  have hprod_dvd : (∀ i : Fin r, q i ∣ (w - z)) ↔ (∏ i : Fin r, q i) ∣ (w - z) := by
    constructor
    · intro hall
      refine hprod_dvd_nat q (w - z) (fun i j hij => ?_) hall
      have hne : (p i).1 ≠ (p j).1 := fun h => hij (hp_inj h)
      have hcp : Nat.Coprime (p i).1 (p j).1 :=
        (hp_prime i).coprime_iff_not_dvd.mpr fun hd =>
          hne (((hp_prime j).dvd_iff_eq (hp_prime i).ne_one).mp hd).symm
      exact hcp.pow _ _
    · intro h i
      exact (dvd_prod_of_mem q (mem_univ i)).trans h
  rw [hprod_dvd]
  have hprod_pos : 0 < ∏ i : Fin r, q i :=
    prod_pos fun i _ => pow_pos (hp_prime i).pos (e i)
  constructor
  · intro hdvd
    have hlt : w - z < ∏ i : Fin r, q i := by omega
    have h0 : w - z = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    omega
  · intro hEq
    subst hEq
    simp

/-- Given `k > 0` with prime factors `p : Fin r ≃ k.primeFactors`, exponents `e : Fin r → ℕ`,
`d = sup_i ((p i)^(e i) - 1)`, `w = (∏ i, (p i)^(e i)) - 1`, and
`N ≥ k * ∑ t ∈ range (d + 1), C(h, t)`, construct a family `ℱ` of `C(h, w)` subsets of `Fin N`
with `k ∣ |B|` for all `B ∈ ℱ` and `¬ k ∣ |B₁ ∩ B₂|` for all distinct `B₁, B₂ ∈ ℱ`. -/
private theorem exists_grolmusz_family_of_params {k : ℕ} (hk : 0 < k) {r : ℕ}
    (p : Fin r ≃ k.primeFactors) (e : Fin r → ℕ)
    (h N : ℕ)
    (hN : k * ∑ t ∈ range ((univ.sup fun i => (p i).1 ^ e i - 1) + 1), h.choose t ≤ N) :
    let w : ℕ := (∏ i : Fin r, (p i).1 ^ e i) - 1
    ∃ ℱ : Finset (Finset (Fin N)),
      ℱ.card = h.choose w ∧
      (∀ B ∈ ℱ, k ∣ B.card) ∧
      (∀ B₁ ∈ ℱ, ∀ B₂ ∈ ℱ, B₁ ≠ B₂ → ¬ k ∣ (B₁ ∩ B₂).card) := by
  intro w
  set d := univ.sup fun i => (p i).1 ^ e i - 1
  obtain ⟨α, hα_lt, hα_spec⟩ := exists_bbr_coeffs hk p e
  let G := Σ (I : {I : Finset (Fin h) // I.card ≤ d}), Fin (α I.1.card)
  have hG_card : Fintype.card G = ∑ t ∈ range (d + 1), h.choose t * α t := by
    rw [Fintype.card_sigma]
    have hsum : ∑ I : {I : Finset (Fin h) // I.card ≤ d}, Fintype.card (Fin (α I.1.card)) =
        ∑ I ∈ (univ : Finset (Finset (Fin h))).filter (fun I => I.card ≤ d), α I.card := by
      simp only [Fintype.card_fin]
      exact (Finset.sum_subtype ((univ : Finset (Finset (Fin h))).filter fun I => I.card ≤ d)
        (p := fun I => I.card ≤ d) (fun I => by simp) (fun I => α I.card)).symm
    rw [hsum]
    have hfiber : (univ : Finset (Finset (Fin h))).filter (fun I => I.card ≤ d) =
        (range (d + 1)).biUnion (fun t => (univ : Finset (Fin h)).powersetCard t) := by
      ext I
      simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_range, mem_powersetCard,
        subset_univ, Nat.lt_succ_iff]
      exact ⟨fun h => ⟨I.card, h, rfl⟩, fun ⟨_, ht, heq⟩ => heq ▸ ht⟩
    rw [hfiber, sum_biUnion]
    · refine sum_congr rfl fun t _ => ?_
      rw [sum_congr rfl fun I hI => by rw [(mem_powersetCard.mp hI).2]]
      simp [card_powersetCard]
    · intro t₁ _ t₂ _ hne
      change Disjoint _ _
      rw [disjoint_left]
      intro I h1 h2
      exact hne ((mem_powersetCard.mp h1).2.symm.trans (mem_powersetCard.mp h2).2)
  have hG_le : Fintype.card G ≤ N := by
    rw [hG_card]
    have h1 : ∑ t ∈ range (d + 1), h.choose t * α t ≤
        ∑ t ∈ range (d + 1), h.choose t * k :=
      sum_le_sum fun t _ => Nat.mul_le_mul_left _ (hα_lt t).le
    rw [← sum_mul, mul_comm] at h1
    exact h1.trans hN
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le (by simpa using hG_le : Fintype.card G ≤
    Fintype.card (Fin N))
  let makeSet : Finset (Fin h) → Finset (Fin N) :=
    fun A => (univ.filter fun g : G => g.1.1 ⊆ A).map emb
  have hcard_inter : ∀ A₁ A₂ : Finset (Fin h),
      (makeSet A₁ ∩ makeSet A₂).card =
        ∑ t ∈ range (d + 1), α t * (A₁ ∩ A₂).card.choose t := by
    intro A₁ A₂
    have heq : makeSet A₁ ∩ makeSet A₂ =
        (univ.filter fun g : G => g.1.1 ⊆ A₁ ∩ A₂).map emb := by
      ext y
      simp only [makeSet, mem_inter, mem_map, mem_filter, mem_univ, true_and, subset_inter_iff]
      constructor
      · rintro ⟨⟨g₁, hg₁, rfl⟩, ⟨g₂, hg₂, heq⟩⟩
        have hgg : g₂ = g₁ := emb.injective heq
        subst hgg
        exact ⟨g₂, ⟨hg₁, hg₂⟩, rfl⟩
      · rintro ⟨g, ⟨hg₁, hg₂⟩, rfl⟩
        exact ⟨⟨g, hg₁, rfl⟩, ⟨g, hg₂, rfl⟩⟩
    rw [heq, card_map]
    have hfilt : (univ.filter fun g : G => g.1.1 ⊆ A₁ ∩ A₂).card =
        ∑ I ∈ (A₁ ∩ A₂).powerset.filter (fun I => I.card ≤ d), α I.card := by
      let S := (A₁ ∩ A₂).powerset.filter (fun I => I.card ≤ d)
      let mkG : (I : Finset (Fin h)) → (hI : I.card ≤ d) → Fin (α I.card) ↪ G :=
        fun I hI => { toFun := fun c => ⟨⟨I, hI⟩, c⟩, inj' := fun _ _ hc => by cases hc; rfl }
      have hbi : (univ.filter fun g : G => g.1.1 ⊆ A₁ ∩ A₂) =
          S.biUnion fun I =>
            if hI : I.card ≤ d then (univ : Finset (Fin (α I.card))).map (mkG I hI) else ∅ := by
        ext ⟨⟨I, hI⟩, c⟩
        simp only [mem_filter, mem_univ, true_and, mem_biUnion, S, mem_powerset]
        constructor
        · intro hsub
          refine ⟨I, ⟨hsub, hI⟩, ?_⟩
          rw [dite_eq_left hI]
          exact mem_map.mpr ⟨c, mem_univ c, rfl⟩
        · rintro ⟨J, ⟨hJsub, hJd⟩, hmem⟩
          rw [dite_eq_left hJd, mem_map] at hmem
          rcases hmem with ⟨c', _, hc'⟩
          cases hc'
          exact hJsub
      rw [hbi, card_biUnion]
      · refine sum_congr rfl fun I hI => ?_
        have hId : I.card ≤ d := (mem_filter.mp hI).2
        rw [dite_eq_left hId, card_map, card_univ, Fintype.card_fin]
      · intro I₁ hI₁ I₂ hI₂ hne
        change Disjoint _ _
        dsimp only
        have hId₁ : I₁.card ≤ d := (mem_filter.mp hI₁).2
        have hId₂ : I₂.card ≤ d := (mem_filter.mp hI₂).2
        rw [dite_eq_left hId₁, dite_eq_left hId₂, disjoint_left]
        intro g hg₁ hg₂
        rcases mem_map.mp hg₁ with ⟨_, _, rfl⟩
        rcases mem_map.mp hg₂ with ⟨_, _, hc⟩
        cases hc
        exact hne rfl
    rw [hfilt]
    have hfiber : (A₁ ∩ A₂).powerset.filter (fun I => I.card ≤ d) =
        (range (d + 1)).biUnion fun t => (A₁ ∩ A₂).powersetCard t := by
      ext I
      simp only [mem_filter, mem_powerset, mem_biUnion, mem_range, mem_powersetCard,
        Nat.lt_succ_iff]
      exact ⟨fun ⟨hsub, hd⟩ => ⟨I.card, hd, hsub, rfl⟩, fun ⟨_, hd, hsub, heq⟩ => ⟨hsub, heq ▸ hd⟩⟩
    rw [hfiber, sum_biUnion]
    · refine sum_congr rfl fun t _ => ?_
      rw [sum_congr rfl fun I hI => by rw [(mem_powersetCard.mp hI).2]]
      simp [card_powersetCard, mul_comm]
    · intro t₁ _ t₂ _ hne
      change Disjoint _ _
      rw [disjoint_left]
      intro I h1 h2
      exact hne ((mem_powersetCard.mp h1).2.symm.trans (mem_powersetCard.mp h2).2)
  set dom := (univ : Finset (Fin h)).powersetCard w
  have hinj : Set.InjOn makeSet (dom : Set (Finset (Fin h))) := by
    intro A₁ hA₁ A₂ hA₂ heq
    have hA₁c : A₁.card = w := (mem_powersetCard.mp hA₁).2
    have hA₂c : A₂.card = w := (mem_powersetCard.mp hA₂).2
    have hle : (A₁ ∩ A₂).card ≤ w := (card_le_card inter_subset_left).trans_eq hA₁c
    have hdvd : k ∣ (makeSet A₁ ∩ makeSet A₂).card := by
      rw [heq, inter_self, ← inter_self (makeSet A₂), hcard_inter, inter_self, hA₂c]
      exact (hα_spec w le_rfl).mpr rfl
    rw [hcard_inter, hα_spec _ hle] at hdvd
    have hcard_eq : (A₁ ∩ A₂).card = w := hdvd
    have hsub1 : A₁ ∩ A₂ = A₁ := eq_of_subset_of_card_le inter_subset_left (by omega)
    have hsub2 : A₁ ∩ A₂ = A₂ := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact hsub1.symm.trans hsub2
  refine ⟨dom.image makeSet, ?_, ?_, ?_⟩
  · rw [card_image_of_injOn hinj, card_powersetCard, card_univ, Fintype.card_fin]
  · intro B hB
    rcases mem_image.mp hB with ⟨A, hA, rfl⟩
    have hAc : A.card = w := (mem_powersetCard.mp hA).2
    rw [← inter_self (makeSet A), hcard_inter, inter_self, hAc]
    exact (hα_spec w le_rfl).mpr rfl
  · intro B₁ hB₁ B₂ hB₂ hne
    rcases mem_image.mp hB₁ with ⟨A₁, hA₁, rfl⟩
    rcases mem_image.mp hB₂ with ⟨A₂, hA₂, rfl⟩
    have hAne : A₁ ≠ A₂ := fun h => hne (congrArg makeSet h)
    have hA₁c : A₁.card = w := (mem_powersetCard.mp hA₁).2
    have hA₂c : A₂.card = w := (mem_powersetCard.mp hA₂).2
    have hlt : (A₁ ∩ A₂).card < w := by
      have hle : (A₁ ∩ A₂).card ≤ w := (card_le_card inter_subset_left).trans_eq hA₁c
      rcases lt_or_eq_of_le hle with h | heq
      · exact h
      · exfalso
        have h1 : A₁ ∩ A₂ = A₁ := eq_of_subset_of_card_le inter_subset_left (by omega)
        have h2 : A₁ ∩ A₂ = A₂ := eq_of_subset_of_card_le inter_subset_right (by omega)
        exact hAne (h1.symm.trans h2)
    rw [hcard_inter, hα_spec _ hlt.le]
    exact hlt.ne

/-! ### Step 4: Asymptotic Parameter Selection (Theorem 6) -/

/-- For any prime `p` and `T ≥ 2`, there exists `e ≥ 1` with `T ≤ p ^ e ≤ p * T`. -/
private theorem exists_prime_pow_between {p T : ℕ} (hp : p.Prime) (hT : 2 ≤ T) :
    ∃ e : ℕ, 1 ≤ e ∧ T ≤ p ^ e ∧ p ^ e ≤ p * T := by
  have hgt : ∃ e : ℕ, T ≤ p ^ e := ⟨T, le_of_lt (lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_left hp.two_le T))⟩
  let e := Nat.find hgt
  have he_spec : T ≤ p ^ e := Nat.find_spec hgt
  have he_pos : 1 ≤ e := by
    by_contra h0
    have he0 : e = 0 := by omega
    rw [he0, pow_zero] at he_spec
    omega
  have hprev : p ^ (e - 1) < T :=
    Nat.lt_of_not_ge (Nat.find_min hgt (Nat.sub_lt he_pos Nat.one_pos))
  have hle : p ^ e ≤ p * T := by
    calc p ^ e = p ^ (e - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel he_pos]
      _ = p * p ^ (e - 1) := mul_comm _ _
      _ ≤ p * T := Nat.mul_le_mul_left p hprev.le
  exact ⟨e, he_pos, he_spec, hle⟩

/-- Theorem 6 (Grolmusz): Let `k > 0` be a positive integer with `r > 1` distinct prime divisors.
Then there exist `c > 0` and `N₀` such that for every `N ≥ N₀`, there exists a family `ℱ` of
subsets of `Fin N` satisfying:
1. `exp (c * (log N)^r / (log log N)^(r - 1)) ≤ |ℱ|`,
2. `k ∣ |B|` for all `B ∈ ℱ`,
3. `¬ k ∣ |B₁ ∩ B₂|` for all distinct `B₁, B₂ ∈ ℱ`. -/
theorem theorem6_grolmusz {k : ℕ} (hk : 0 < k) (hr : 1 < k.primeFactors.card) :
    ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧ ∀ N : ℕ, N₀ ≤ N →
      ∃ ℱ : Finset (Finset (Fin N)),
        Real.exp (c * (Real.log (N : ℝ)) ^ k.primeFactors.card /
          (Real.log (Real.log (N : ℝ))) ^ (k.primeFactors.card - 1)) ≤ (ℱ.card : ℝ) ∧
        (∀ B ∈ ℱ, k ∣ B.card) ∧
        (∀ B₁ ∈ ℱ, ∀ B₂ ∈ ℱ, B₁ ≠ B₂ → ¬ k ∣ (B₁ ∩ B₂).card) := by
  set r := k.primeFactors.card
  let p : Fin r ≃ k.primeFactors := (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
  have hp_prime : ∀ i : Fin r, (p i).1.Prime := fun i => Nat.prime_of_mem_primeFactors (p i).2
  have hp_le_k : ∀ i : Fin r, (p i).1 ≤ k := fun i =>
    Nat.le_of_dvd hk (Nat.dvd_of_mem_primeFactors (p i).2)
  set C₀ : ℝ := 2 * (k : ℝ) * ((r : ℝ) + 3)
  have hC₀_pos : 0 < C₀ := by positivity
  -- Threshold `N₀` ensuring `T ≥ max (2 * k) 4` and `log T ≥ (1 / 2) * log log N`
  have hlog_div : Filter.Tendsto
      (fun N : ℕ => Real.log (N : ℝ) / (2 * C₀ * Real.log (Real.log (N : ℝ))))
      Filter.atTop Filter.atTop := by
    have h1 : Filter.Tendsto (fun x : ℝ => Real.log x / x) Filter.atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h2 : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have h3 : Filter.Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ))
        Filter.atTop (nhds 0) := h1.comp h2
    have h4 : Filter.Tendsto
        (fun N : ℕ => (2 * C₀) * (Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ)))
        Filter.atTop (nhds 0) := by simpa using h3.const_mul (2 * C₀)
    have hpos : ∀ᶠ N : ℕ in Filter.atTop,
        0 < (2 * C₀) * (Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ)) := by
      filter_upwards [Filter.eventually_ge_atTop 16] with N hN
      have hN16 : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hlogN : 1 < Real.log (N : ℝ) := by
        have : Real.exp 1 < (N : ℝ) := lt_of_lt_of_le (by linarith [Real.exp_one_lt_d9]) hN16
        rwa [← Real.log_exp 1, Real.log_lt_log_iff (Real.exp_pos 1) (by positivity)]
      have hll : 0 < Real.log (Real.log (N : ℝ)) := Real.log_pos hlogN
      positivity
    have hinv := Filter.Tendsto.inv_tendsto_nhdsGT_zero
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h4 hpos)
    refine hinv.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 16] with N _
    change (2 * C₀ * (Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ)))⁻¹ =
      Real.log (N : ℝ) / (2 * C₀ * Real.log (Real.log (N : ℝ)))
    rw [mul_inv, inv_div, ← div_eq_inv_mul, div_div,
      mul_comm (Real.log (Real.log (N : ℝ))) (2 * C₀)]
  -- Also `log (log N / (4 * C₀ * log log N)) ≥ (1 / 2) * log log N` eventually, because
  -- `log (4 * C₀) + log log log N ≤ (1 / 2) * log log N` eventually.
  have hlogT_half : ∀ᶠ N : ℕ in Filter.atTop,
      Real.log (4 * C₀) + Real.log (Real.log (Real.log (N : ℝ))) ≤
        (1 / 2 : ℝ) * Real.log (Real.log (N : ℝ)) := by
    have hll :
        Filter.Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have h1 : Filter.Tendsto (fun x : ℝ => Real.log x / x) Filter.atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h2 := (h1.comp hll).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
    have h3 := hll.eventually_ge_atTop (max 4 (4 * Real.log (4 * C₀)))
    filter_upwards [h2, h3] with N hN2 hN3
    have hx4 : 4 ≤ Real.log (Real.log (N : ℝ)) := le_trans (le_max_left _ _) hN3
    have hxc : 4 * Real.log (4 * C₀) ≤ Real.log (Real.log (N : ℝ)) :=
      le_trans (le_max_right _ _) hN3
    have hdiv : Real.log (Real.log (Real.log (N : ℝ))) <
        (1 / 4 : ℝ) * Real.log (Real.log (N : ℝ)) := by
      exact (div_lt_iff₀ (by linarith)).mp hN2
    linarith
  have hT_large := hlog_div.eventually_ge_atTop (max (2 * (k : ℝ) + 4) (4 * C₀ + 4))
  have hll_ge1 : ∀ᶠ N : ℕ in Filter.atTop, (1 : ℝ) ≤ Real.log (Real.log (N : ℝ)) :=
    (Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually_ge_atTop 1
  have hcombined : ∀ᶠ N : ℕ in Filter.atTop,
      16 ≤ N ∧
      (1 : ℝ) ≤ Real.log (Real.log (N : ℝ)) ∧
      max (2 * (k : ℝ) + 4) (4 * C₀ + 4) ≤
        Real.log (N : ℝ) / (2 * C₀ * Real.log (Real.log (N : ℝ))) ∧
      Real.log (4 * C₀) + Real.log (Real.log (Real.log (N : ℝ))) ≤
        (1 / 2 : ℝ) * Real.log (Real.log (N : ℝ)) :=
    (Filter.eventually_ge_atTop 16).and (hll_ge1.and (hT_large.and hlogT_half))
  rw [Filter.eventually_atTop] at hcombined
  rcases hcombined with ⟨N₀, hN₀⟩
  set c : ℝ := 1 / (4 * (4 * C₀) ^ r)
  have hc_pos : 0 < c := by positivity
  refine ⟨c, N₀, hc_pos, fun N hN => ?_⟩
  obtain ⟨hN16, hll_ge1_N, hTreal_ge, hlogT_est⟩ := hN₀ N hN
  have hN16R : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
  have hlogN_gt1 : 1 < Real.log (N : ℝ) := by
    have : Real.exp 1 < (N : ℝ) := lt_of_lt_of_le (by linarith [Real.exp_one_lt_d9]) hN16R
    rwa [← Real.log_exp 1, Real.log_lt_log_iff (Real.exp_pos 1) (by positivity)]
  have hll_pos : 0 < Real.log (Real.log (N : ℝ)) := Real.log_pos hlogN_gt1
  set xT : ℝ := Real.log (N : ℝ) / (2 * C₀ * Real.log (Real.log (N : ℝ)))
  set T : ℕ := Nat.floor xT
  have hxT_ge2k : 2 * (k : ℝ) + 4 ≤ xT := le_trans (le_max_left _ _) hTreal_ge
  have hxT_ge4C : 4 * C₀ + 4 ≤ xT := le_trans (le_max_right _ _) hTreal_ge
  have hT_le_xT : (T : ℝ) ≤ xT := Nat.floor_le (by linarith)
  have hT_gt : xT - 1 < (T : ℝ) := Nat.sub_one_lt_floor xT
  have hT_ge_half : xT / 2 ≤ (T : ℝ) := by linarith
  have hT_ge4 : 4 ≤ T := by
    have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have : (4 : ℝ) ≤ (T : ℝ) := by linarith
    exact_mod_cast this
  have hT_ge2k : 2 * k ≤ T := by
    have : ((2 * k : ℕ) : ℝ) ≤ (T : ℝ) := by
      exact_mod_cast (by linarith : (2 : ℝ) * (k : ℝ) ≤ (T : ℝ))
    exact_mod_cast this
  -- Choose exponents `e i ≥ 1` with `T ≤ (p i)^(e i) ≤ k * T`
  have hex : ∀ i : Fin r, ∃ e : ℕ, 1 ≤ e ∧ T ≤ (p i).1 ^ e ∧ (p i).1 ^ e ≤ (p i).1 * T :=
    fun i => exists_prime_pow_between (hp_prime i) (by omega)
  let e : Fin r → ℕ := fun i => Classical.choose (hex i)
  have hq_ge : ∀ i, T ≤ (p i).1 ^ e i := fun i => (Classical.choose_spec (hex i)).2.1
  have hq_le : ∀ i, (p i).1 ^ e i ≤ k * T := fun i =>
    (Classical.choose_spec (hex i)).2.2.trans (Nat.mul_le_mul_right T (hp_le_k i))
  set d := univ.sup fun i : Fin r => (p i).1 ^ e i - 1
  set w := (∏ i : Fin r, (p i).1 ^ e i) - 1
  set h := w * T
  have hd_le : d ≤ k * T := by
    refine Finset.sup_le fun i _ => (Nat.sub_le _ _).trans (hq_le i)
  have hprod_ge : T ^ r ≤ ∏ i : Fin r, (p i).1 ^ e i := by
    calc T ^ r = ∏ _i : Fin r, T := by simp
      _ ≤ ∏ i : Fin r, (p i).1 ^ e i := Finset.prod_le_prod fun i _ => hq_ge i
  have hprod_le : ∏ i : Fin r, (p i).1 ^ e i ≤ (k * T) ^ r := by
    calc ∏ i : Fin r, (p i).1 ^ e i
        ≤ ∏ _i : Fin r, (k * T) := Finset.prod_le_prod fun i _ => hq_le i
      _ = (k * T) ^ r := by simp
  have hw_le : w ≤ (k * T) ^ r := (Nat.sub_le _ _).trans hprod_le
  -- Bound ground set size `k * ∑ t ≤ d, C(h, t) ≤ N`
  have hground_le : k * ∑ t ∈ range (d + 1), h.choose t ≤ N := by
    have h1 : k * ∑ t ∈ range (d + 1), h.choose t ≤ k * (h + 1) ^ d :=
      Nat.mul_le_mul_left k (Cslib.sum_range_choose_le_add_one_pow h d)
    -- Clean bound using `k * (h + 1)^d ≤ T ^ (k * T * (2 * r + 2) + 1) ≤ N`:
    have hpow_bound : k * (h + 1) ^ d ≤ T ^ (k * T * (2 * r + 2) + 1) := by
      have hknat : k ≤ T := by omega
      have hh_pow : h + 1 ≤ T ^ (2 * r + 2) := by
        have ha : (k * T) ^ r ≤ (T * T) ^ r :=
          Nat.pow_le_pow_left (Nat.mul_le_mul_right T hknat) r
        have hb : (T * T) ^ r = T ^ (2 * r) := by rw [← sq, ← pow_mul, mul_comm 2 r]
        have hc : T ^ (2 * r) * T = T ^ (2 * r + 1) := by rw [pow_succ]
        have hd : 1 ≤ T ^ (2 * r + 1) := one_le_pow₀ (by omega)
        have he' : T ^ (2 * r + 1) + T ^ (2 * r + 1) ≤ T ^ (2 * r + 1) * T := by
          have : 2 ≤ T := by omega
          nlinarith
        have hf : T ^ (2 * r + 1) * T = T ^ (2 * r + 2) := by rw [← pow_succ]
        calc h + 1 ≤ (k * T) ^ r * T + 1 :=
              Nat.add_le_add_right (Nat.mul_le_mul_right T hw_le) 1
          _ ≤ T ^ (2 * r) * T + 1 :=
              Nat.add_le_add_right (Nat.mul_le_mul_right T (ha.trans_eq hb)) 1
          _ ≤ T ^ (2 * r + 1) + T ^ (2 * r + 1) := by rw [hc]; exact Nat.add_le_add_left hd _
          _ ≤ T ^ (2 * r + 2) := he'.trans_eq hf
      calc k * (h + 1) ^ d
          ≤ T * (T ^ (2 * r + 2)) ^ d :=
            Nat.mul_le_mul hknat (Nat.pow_le_pow_left hh_pow d)
        _ = T ^ ((2 * r + 2) * d + 1) := by rw [← pow_mul, pow_succ', mul_comm]
        _ ≤ T ^ (k * T * (2 * r + 2) + 1) := by
            refine Nat.pow_le_pow_right (by omega) ?_
            have : (2 * r + 2) * d ≤ (2 * r + 2) * (k * T) := Nat.mul_le_mul_left _ hd_le
            linarith
    have hT_pow_le_N : ((T ^ (k * T * (2 * r + 2) + 1) : ℕ) : ℝ) ≤ (N : ℝ) := by
      have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
      rw [← Real.exp_log (by positivity : (0 : ℝ) < (N : ℝ)),
        ← Real.exp_log (by positivity : (0 : ℝ) < ((T ^ (k * T * (2 * r + 2) + 1) : ℕ) : ℝ))]
      apply Real.exp_le_exp.mpr
      push_cast
      rw [Real.log_pow]
      have hlogT_le : Real.log (T : ℝ) ≤ Real.log (Real.log (N : ℝ)) := by
        apply Real.log_le_log hTpos
        have h2C : 1 ≤ 2 * C₀ * Real.log (Real.log (N : ℝ)) := by
          have hC1 : (1 : ℝ) ≤ C₀ := by
            have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
            dsimp only [C₀]
            nlinarith
          nlinarith
        exact hT_le_xT.trans (div_le_self (by linarith) h2C)
      have hexp_le : ((k * T * (2 * r + 2) + 1 : ℕ) : ℝ) ≤ C₀ * (T : ℝ) := by
        push_cast
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (by omega : 1 ≤ T)
        dsimp only [C₀]
        nlinarith
      calc ((k * T * (2 * r + 2) + 1 : ℕ) : ℝ) * Real.log (T : ℝ)
          ≤ (C₀ * (T : ℝ)) * Real.log (Real.log (N : ℝ)) :=
            mul_le_mul hexp_le hlogT_le (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ T)))
              (by positivity)
        _ ≤ C₀ * xT * Real.log (Real.log (N : ℝ)) := by
            have : (T : ℝ) ≤ xT := hT_le_xT
            nlinarith [mul_nonneg hC₀_pos.le hll_pos.le]
        _ = Real.log (N : ℝ) / 2 := by
            dsimp only [xT]
            field_simp
        _ ≤ Real.log (N : ℝ) := by linarith
    exact h1.trans (hpow_bound.trans (by exact_mod_cast hT_pow_le_N))
  obtain ⟨ℱ, hℱcard, hℱself, hℱinter⟩ :=
    exists_grolmusz_family_of_params hk p e h N hground_le
  refine ⟨ℱ, ?_, hℱself, hℱinter⟩
  -- Lower bound `|ℱ| = C(w * T, w) ≥ T ^ w ≥ exp (c * (log N)^r / (log log N)^(r - 1))`
  have hchoose_ge : T ^ w ≤ ℱ.card := by
    rw [hℱcard]
    have hmul := Nat.pow_mul_choose_le_choose_mul (q := T) (by omega) w w
    rw [Nat.choose_self, mul_one, mul_comm T w] at hmul
    exact hmul
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hcard_ge_exp : Real.exp ((w : ℝ) * Real.log (T : ℝ)) ≤ (ℱ.card : ℝ) := by
    have h1 : ((T ^ w : ℕ) : ℝ) ≤ (ℱ.card : ℝ) := by exact_mod_cast hchoose_ge
    calc Real.exp ((w : ℝ) * Real.log (T : ℝ))
        = (Real.exp (Real.log (T : ℝ))) ^ w := by rw [← Real.exp_nat_mul]
      _ = (T : ℝ) ^ w := by rw [Real.exp_log hT_pos]
      _ ≤ (ℱ.card : ℝ) := by simpa using h1
  refine le_trans (Real.exp_le_exp.mpr ?_) hcard_ge_exp
  have hw_ge_half : (1 / 2 : ℝ) * (T : ℝ) ^ r ≤ (w : ℝ) := by
    have hprod_geR : (T : ℝ) ^ r ≤ ((∏ i : Fin r, (p i).1 ^ e i : ℕ) : ℝ) := by
      exact_mod_cast hprod_ge
    have hw_cast : (w : ℝ) = ((∏ i : Fin r, (p i).1 ^ e i : ℕ) : ℝ) - 1 := by
      have h1 : 1 ≤ ∏ i : Fin r, (p i).1 ^ e i :=
        le_trans (one_le_pow₀ (by omega)) hprod_ge
      dsimp only [w]
      rw [Nat.cast_sub h1, Nat.cast_one]
    have hTr_ge2 : (2 : ℝ) ≤ (T : ℝ) ^ r := by
      have : 2 ≤ T ^ r := le_trans (by omega : 2 ≤ T) (le_self_pow₀ (by omega) (by omega))
      exact_mod_cast this
    linarith
  have hxT_half_eq : xT / 2 = Real.log (N : ℝ) / (4 * C₀ * Real.log (Real.log (N : ℝ))) := by
    dsimp only [xT]
    field_simp
    ring
  have hlogT_ge : (1 / 2 : ℝ) * Real.log (Real.log (N : ℝ)) ≤ Real.log (T : ℝ) := by
    have hT_ge_div : Real.log (N : ℝ) / (4 * C₀ * Real.log (Real.log (N : ℝ))) ≤ (T : ℝ) := by
      linarith
    have hlog_ge := Real.log_le_log (by positivity) hT_ge_div
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)] at hlog_ge
    linarith
  have hT_pow_ge : (Real.log (N : ℝ) / (4 * C₀ * Real.log (Real.log (N : ℝ)))) ^ r ≤
      (T : ℝ) ^ r := by
    apply pow_le_pow_left₀ (by positivity)
    linarith
  have hcalc : c * (Real.log (N : ℝ)) ^ r / (Real.log (Real.log (N : ℝ))) ^ (r - 1) =
      (1 / 2 : ℝ) * (Real.log (N : ℝ) / (4 * C₀ * Real.log (Real.log (N : ℝ)))) ^ r *
        ((1 / 2 : ℝ) * Real.log (Real.log (N : ℝ))) := by
    have hpow : (Real.log (Real.log (N : ℝ))) ^ r =
        (Real.log (Real.log (N : ℝ))) ^ (r - 1) * Real.log (Real.log (N : ℝ)) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [div_pow, mul_pow (4 * C₀), hpow]
    dsimp only [c]
    field_simp
    ring
  rw [hcalc]
  exact mul_le_mul (le_trans (mul_le_mul_of_nonneg_left hT_pow_ge (by norm_num)) hw_ge_half)
    hlogT_ge (by positivity) (by positivity)

/-- Small-`N` witness for Theorem 6: for `k = 6` (`r = 2 > 1`) and `N = 3`, every family `ℱ` of
subsets of `Fin 3` with `6 ∣ |B|` has cardinality at most `1`, whereas
`1 < exp (c * (log 3)^2 / (log log 3)^1)` for every `c > 0`. Thus Theorem 6 holds for all
sufficiently large `N ≥ N₀`. -/
theorem theorem6_small_N_counterexample :
    ∃ (k N : ℕ), 0 < k ∧ 1 < k.primeFactors.card ∧
      (∀ ℱ : Finset (Finset (Fin N)), (∀ B ∈ ℱ, k ∣ B.card) → ℱ.card ≤ 1) ∧
      ∀ c : ℝ, 0 < c →
        (1 : ℝ) < Real.exp (c * (Real.log (N : ℝ)) ^ k.primeFactors.card /
          (Real.log (Real.log (N : ℝ))) ^ (k.primeFactors.card - 1)) := by
  have hpf6 : (6 : ℕ).primeFactors = {2, 3} := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num,
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.Prime.primeFactors Nat.prime_two, Nat.Prime.primeFactors Nat.prime_three]
    rfl
  have hcard6 : (6 : ℕ).primeFactors.card = 2 := by rw [hpf6]; decide
  refine ⟨6, 3, by norm_num, by omega, ?_, ?_⟩
  · intro ℱ hℱ
    have hsub : ℱ ⊆ {∅} := by
      intro B hB
      rw [mem_singleton]
      have hdvd := hℱ B hB
      have hle : B.card ≤ 3 := by simpa using card_le_univ B
      have h0 : B.card = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
      exact card_eq_zero.mp h0
    exact (card_le_card hsub).trans (by simp)
  · intro c hc
    rw [hcard6]
    have hlog3 : 1 < Real.log (3 : ℝ) := by
      have : Real.exp 1 < (3 : ℝ) := by linarith [Real.exp_one_lt_d9]
      rwa [← Real.log_exp 1, Real.log_lt_log_iff (Real.exp_pos 1) (by norm_num)]
    have hll3 : 0 < Real.log (Real.log (3 : ℝ)) := Real.log_pos hlog3
    rw [Real.one_lt_exp_iff]
    norm_num
    positivity

end Papers.lipics_itcs_2019_36

end

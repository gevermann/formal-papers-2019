module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kedar Tatwawadi, Shubham Chandak, "Tutorial
   on algebraic deletion correction codes", arXiv:1906.07887 (v1),
   https://arxiv.org/abs/1906.07887. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Finset.Card
public import Papers.arxiv_1906_07887.VTDivisorBounds
public import Papers.arxiv_1906_07887.VTRamanujanSum
public import Papers.arxiv_1906_07887.VTRateAndBounds

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Minimality of $VT_1(n)$ Among Binary Varshamov–Tenengolts Codes

This module formalizes the lower-bound half of Section 3.2, item 2 (`main.tex:193–195`) of Kedar
Tatwawadi and Shubham Chandak, *Tutorial on algebraic deletion correction codes*
(`arXiv:1906.07887v1`): among all binary Varshamov–Tenengolts codes $VT_a(n)$ of length $n$,
$VT_1(n)$ achieves the minimum cardinality:
$$|VT_1(n)| \le |VT_a(n)| \quad \text{for all } n \in \mathbb{N}
  \text{ and } a \in \mathbb{Z}_{n+1}.$$

The proof combines the discrete Fourier / Ramanujan-sum divisor expansion of $(n + 1)|VT_a(n)|$
(`fourier_vtCode_divisor_sum` in `VTRamanujanSum.lean`) with Ginzburg's divisor-grouping
comparison (`VTDivisorBounds.lean`) around the smallest odd prime factor $p$ of $n + 1$
dividing $a$.

## Main declarations

* `card_vtCode_one_le`: proof that $|VT_1(n)| \le |VT_a(n)|$ for all $n$ and $a$ (Section 3.2,
  item 2, lines 193–195).
* `card_vtCode_extremal`: combined extremal inequality
  $|VT_1(n)| \le |VT_a(n)| \le |VT_0(n)|$.

## Source correspondence

* `main.tex`:
  * Section 3.2, item 2 (lines 193–195): `card_vtCode_one_le`, `card_vtCode_extremal`
    (repaired from the displayed inequality typo at line 195; see `README.md`).
-/

public section

namespace Papers.arxiv_1906_07887

/-- Helper bound on the bad-divisor sum when $p$ is the smallest odd prime factor of
$\gcd(a, N)$ and $M = N / p \ne 3$. -/
private lemma bad_divisor_sum_bound {N M p : ℕ} (a : ZMod N)
    (hN_pos : 0 < N) (hMp : M * p = N) (hp_gt1 : 1 < p) (hp_odd : Odd p)
    (hp_prime : Nat.Prime p) (hp_ge3 : 3 ≤ p) (hp_dvd_a : p ∣ a.val)
    (ha0 : a ≠ 0) (hM_eq3 : M ≠ 3) :
    ∑ d ∈ N.divisors.filter (fun d ↦ p < d ∧ Odd d ∧ ¬ Nat.Coprime a.val d),
      (2 : ℝ) ^ (N / d - 1) * (2 * ((d - 1 : ℕ) : ℝ)) ≤
    (p : ℝ) * (2 : ℝ) ^ (M - 1) := by
  have hM_pos : 0 < M := by
    by_contra hM0
    have : M = 0 := by omega
    rw [this, zero_mul] at hMp
    omega
  let badDivs := N.divisors.filter fun d ↦ p < d ∧ Odd d ∧ ¬ Nat.Coprime a.val d
  let badMult := badDivs.filter fun d ↦ p ∣ d
  let badNonMult := badDivs.filter fun d ↦ ¬ p ∣ d
  have hbad_union :
      ∑ d ∈ badDivs, (2 : ℝ) ^ (N / d - 1) * (2 * ((d - 1 : ℕ) : ℝ)) =
      (∑ d ∈ badMult, (2 : ℝ) ^ (N / d - 1) * (2 * ((d - 1 : ℕ) : ℝ))) +
      (∑ d ∈ badNonMult, (2 : ℝ) ^ (N / d - 1) * (2 * ((d - 1 : ℕ) : ℝ))) := by
    rw [← Finset.sum_filter_add_sum_filter_not badDivs (fun d ↦ p ∣ d)]
  have hmult_red :
      ∑ d ∈ badMult, (2 : ℝ) ^ (N / d - 1) * (2 * ((d - 1 : ℕ) : ℝ)) ≤
      ((3 : ℝ) / 2) * (p : ℝ) * ∑ k ∈ M.divisors.filter (fun k ↦ 1 < k ∧ Odd k),
        (2 : ℝ) ^ (M / k - 1) * (2 * ((k - 1 : ℕ) : ℝ)) := by
    by_cases hM3 : M < 3
    · have hemp_m : badMult = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro d hd hpd
        rw [Finset.mem_filter, Nat.mem_divisors] at hd
        rcases hd with ⟨⟨hd_dvd, _⟩, hp_lt, hodd_pk, _⟩
        obtain ⟨k, rfl⟩ := hpd
        have hk_dvd : k ∣ M := by
          rw [← hMp, mul_comm M p] at hd_dvd
          exact Nat.dvd_of_mul_dvd_mul_left hp_prime.pos hd_dvd
        have hk_le : k ≤ M := Nat.le_of_dvd hM_pos hk_dvd
        have hk_odd : Odd k := hodd_pk.of_dvd_nat (dvd_mul_left k p)
        obtain ⟨tk, htk⟩ := hk_odd
        have : 1 < k := by
          by_contra hk1
          have : k ≤ 1 := by omega
          nlinarith
        omega
      rw [hemp_m, Finset.sum_empty]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
    · have hsub_m : badMult ⊆
          (M.divisors.filter (fun k ↦ 1 < k ∧ Odd k)).image (fun k ↦ k * p) := by
        intro d hd
        rw [Finset.mem_filter] at hd
        rcases hd with ⟨hd_bad, hpd⟩
        rw [Finset.mem_filter, Nat.mem_divisors] at hd_bad
        rcases hd_bad with ⟨⟨hd_dvd, _⟩, hp_lt, hd_odd, _⟩
        obtain ⟨k, rfl⟩ := hpd
        rw [Finset.mem_image]
        refine ⟨k, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, hM_pos.ne'⟩, ?_, ?_⟩,
          (mul_comm p k).symm⟩
        · rw [← hMp, mul_comm M p] at hd_dvd
          exact Nat.dvd_of_mul_dvd_mul_left hp_prime.pos hd_dvd
        · by_contra hk1
          have : k ≤ 1 := by omega
          nlinarith
        · exact hd_odd.of_dvd_nat ⟨p, mul_comm p k⟩
      calc
        _ ≤ ∑ d ∈ (M.divisors.filter (fun k ↦ 1 < k ∧ Odd k)).image (fun k ↦ k * p),
              (2 : ℝ) ^ (N / d - 1) * (2 * ((d - 1 : ℕ) : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_m (fun _ _ _ ↦ by positivity)
        _ ≤ ∑ k ∈ M.divisors.filter (fun k ↦ 1 < k ∧ Odd k),
              (2 : ℝ) ^ (N / (k * p) - 1) * (2 * ((k * p - 1 : ℕ) : ℝ)) :=
            Finset.sum_image_le_of_nonneg (fun _ _ ↦ by positivity)
        _ ≤ ((3 : ℝ) / 2) * (p : ℝ) * ∑ k ∈ M.divisors.filter (fun k ↦ 1 < k ∧ Odd k),
              (2 : ℝ) ^ (M / k - 1) * (2 * ((k - 1 : ℕ) : ℝ)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun k hk ↦ ?_
            rw [Finset.mem_filter] at hk
            have hdiv_kp : N / (k * p) = M / k := by
              rw [← hMp, Nat.mul_div_mul_right _ _ hp_prime.pos]
            rw [hdiv_kp]
            have hkp1 :
                ((k * p - 1 : ℕ) : ℝ) ≤ ((3 : ℝ) / 2) * (p : ℝ) * ((k - 1 : ℕ) : ℝ) := by
              have hnat : 2 * (k * p - 1) ≤ 3 * (p * (k - 1)) := by
                have hk3 : 3 ≤ k := by
                  obtain ⟨tk, htk⟩ := hk.2.2
                  omega
                have hp1 : 1 ≤ p := by omega
                have hk1 : 1 ≤ k := by omega
                zify [hk1, hp1, (by nlinarith : 1 ≤ k * p)]
                nlinarith
              have hreal : (2 : ℝ) * ((k * p - 1 : ℕ) : ℝ) ≤
                  (3 : ℝ) * ((p : ℝ) * ((k - 1 : ℕ) : ℝ)) := by exact_mod_cast hnat
              linarith
            have hpow_pos : (0 : ℝ) ≤ (2 : ℝ) ^ (M / k - 1) :=
              pow_nonneg (by norm_num) _
            nlinarith
  change ∑ d ∈ badDivs, (2 : ℝ) ^ (N / d - 1) * (2 * ((d - 1 : ℕ) : ℝ)) ≤
    (p : ℝ) * (2 : ℝ) ^ (M - 1)
  rw [hbad_union]
  by_cases hemp_nm : badNonMult = ∅
  · rw [hemp_nm, Finset.sum_empty, add_zero]
    by_cases hM3 : M < 3
    · have hemp_m : badMult = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro d hd hpd
        rw [Finset.mem_filter, Nat.mem_divisors] at hd
        rcases hd with ⟨⟨hd_dvd, _⟩, hp_lt, hodd_pk, _⟩
        obtain ⟨k, rfl⟩ := hpd
        have hk_dvd : k ∣ M := by
          rw [← hMp, mul_comm M p] at hd_dvd
          exact Nat.dvd_of_mul_dvd_mul_left hp_prime.pos hd_dvd
        have hk_le : k ≤ M := Nat.le_of_dvd hM_pos hk_dvd
        have hk_odd : Odd k := hodd_pk.of_dvd_nat (dvd_mul_left k p)
        obtain ⟨tk, htk⟩ := hk_odd
        have : 1 < k := by
          by_contra hk1
          have : k ≤ 1 := by omega
          nlinarith
        omega
      rw [hemp_m, Finset.sum_empty]
      positivity
    · by_cases hM4 : M = 4
      · have hemp_m : badMult = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro d hd hpd
          rw [Finset.mem_filter, Nat.mem_divisors] at hd
          rcases hd with ⟨⟨hd_dvd, _⟩, hp_lt, hd_odd, _⟩
          obtain ⟨k, rfl⟩ := hpd
          have hk_dvd : k ∣ M := by
            rw [← hMp, mul_comm M p] at hd_dvd
            exact Nat.dvd_of_mul_dvd_mul_left hp_prime.pos hd_dvd
          have hk_le : k ≤ 4 := hM4 ▸ Nat.le_of_dvd hM_pos hk_dvd
          have hk_odd : Odd k := hd_odd.of_dvd_nat ⟨p, mul_comm p k⟩
          have hk_gt1 : 1 < k := by
            by_contra hk1
            have : k ≤ 1 := by omega
            nlinarith
          have hk3 : k = 3 := by
            obtain ⟨tk, htk⟩ := hk_odd
            omega
          rw [hk3, hM4] at hk_dvd
          omega
        rw [hemp_m, Finset.sum_empty]
        positivity
      · have hM_ge5 : 5 ≤ M := by omega
        have htail := odd_divisor_tail_bound_five hM_ge5
        have hpow_split : (2 : ℝ) ^ (M - 1) = 2 * (2 : ℝ) ^ (M - 2) := by
          have hsub : M - 1 = (M - 2) + 1 := by omega
          rw [hsub, pow_add]
          norm_num
          ring
        rw [hpow_split]
        have hstep1 := hmult_red.trans
          (mul_le_mul_of_nonneg_left htail (by positivity))
        have hp_nonneg : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
        have h2_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ (M - 2) := pow_nonneg (by norm_num) _
        nlinarith
  · obtain ⟨d₀, hd₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp_nm
    rw [Finset.mem_filter, Finset.mem_filter, Nat.mem_divisors] at hd₀
    rcases hd₀ with ⟨⟨⟨hd₀_dvd, _⟩, hp_lt_d₀, hd₀_odd, hncop_d₀⟩, hndvd_p⟩
    have hcop_d₀p : Nat.Coprime d₀ p :=
      (hp_prime.coprime_iff_not_dvd.mpr hndvd_p).symm
    have hd₀_dvd_M : d₀ ∣ M := by
      rw [← hMp] at hd₀_dvd
      exact hcop_d₀p.dvd_of_dvd_mul_right hd₀_dvd
    have hd₀_le_M : d₀ ≤ M := Nat.le_of_dvd hM_pos hd₀_dvd_M
    have hM_ge_p2 : p + 2 ≤ M := by
      obtain ⟨tp, htp⟩ := hp_odd
      obtain ⟨td₀, htd₀⟩ := hd₀_odd
      omega
    have hnonmult_sub : badNonMult ⊆ M.divisors.filter (fun d ↦ p < d ∧ Odd d) := by
      intro d hd
      rw [Finset.mem_filter, Finset.mem_filter, Nat.mem_divisors] at hd
      rcases hd with ⟨⟨⟨hd_dvd, _⟩, hp_lt_d, hd_odd, _⟩, hnd_p⟩
      have hcop_dp : Nat.Coprime d p := (hp_prime.coprime_iff_not_dvd.mpr hnd_p).symm
      rw [← hMp] at hd_dvd
      exact Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨hcop_dp.dvd_of_dvd_mul_right hd_dvd, hM_pos.ne'⟩,
          hp_lt_d, hd_odd⟩
    have hnonmult_red :
        ∑ d ∈ badNonMult, (2 : ℝ) ^ (N / d - 1) * (2 * ((d - 1 : ℕ) : ℝ)) ≤
        ∑ d ∈ M.divisors.filter (fun d ↦ p < d ∧ Odd d),
          (2 : ℝ) ^ ((M * p) / d - 1) * (2 * ((d - 1 : ℕ) : ℝ)) := by
      have hsub_sum :
          ∑ d ∈ badNonMult, (2 : ℝ) ^ (N / d - 1) * (2 * ((d - 1 : ℕ) : ℝ)) ≤
          ∑ d ∈ M.divisors.filter (fun d ↦ p < d ∧ Odd d),
            (2 : ℝ) ^ (N / d - 1) * (2 * ((d - 1 : ℕ) : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hnonmult_sub (fun _ _ _ ↦ by positivity)
      refine hsub_sum.trans (le_of_eq (Finset.sum_congr rfl fun d _ ↦ ?_))
      rw [hMp]
    by_cases hM_eq_p2 : M = p + 2
    · have hp_ge5 : 5 ≤ p := by
        by_contra hp_lt5
        have hp3 : p = 3 := by
          obtain ⟨tp, htp⟩ := hp_odd
          omega
        have hM5 : M = 5 := by omega
        have hd₀5 : d₀ = 5 := by
          obtain ⟨td₀, htd₀⟩ := hd₀_odd
          omega
        have h5_dvd_a : 5 ∣ a.val := by
          by_contra hnd5
          exact hncop_d₀ (hd₀5 ▸ (Nat.prime_five.coprime_iff_not_dvd.mpr hnd5).symm)
        have h3_dvd_a : 3 ∣ a.val := hp3 ▸ hp_dvd_a
        have h15_dvd_a : 15 ∣ a.val :=
          (show Nat.Coprime 3 5 by decide).mul_dvd_of_dvd_of_dvd h3_dvd_a h5_dvd_a
        have : NeZero N := ⟨hN_pos.ne'⟩
        have hN15 : N = 15 := by rw [← hMp, hM5, hp3]
        have ha_lt15 : a.val < 15 := hN15 ▸ ZMod.val_lt a
        have ha0_val : a.val = 0 := Nat.eq_zero_of_dvd_of_lt h15_dvd_a ha_lt15
        exact ha0 (ZMod.val_injective _ (ha0_val.trans ZMod.val_zero.symm))
      have hnonmult_single :
          ∑ d ∈ M.divisors.filter (fun d ↦ p < d ∧ Odd d),
            (2 : ℝ) ^ ((M * p) / d - 1) * (2 * ((d - 1 : ℕ) : ℝ)) ≤
          (2 : ℝ) ^ (p - 1) * (2 * ((M - 1 : ℕ) : ℝ)) := by
        have hsub_sing : M.divisors.filter (fun d ↦ p < d ∧ Odd d) ⊆ {M} := by
          intro d hd
          rw [Finset.mem_filter, Nat.mem_divisors] at hd
          rw [Finset.mem_singleton]
          have hd_le : d ≤ M := Nat.le_of_dvd hM_pos hd.1.1
          by_contra hne_M
          obtain ⟨k, hkd⟩ := hd.1.1
          have hk2 : 2 ≤ k := by
            by_contra hk1
            have : k = 0 ∨ k = 1 := by omega
            rcases this with rfl | rfl <;> omega
          nlinarith [hd.2.1]
        calc
          _ ≤ ∑ d ∈ ({M} : Finset ℕ),
                (2 : ℝ) ^ ((M * p) / d - 1) * (2 * ((d - 1 : ℕ) : ℝ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_sing (fun _ _ _ ↦ by positivity)
          _ = (2 : ℝ) ^ ((M * p) / M - 1) * (2 * ((M - 1 : ℕ) : ℝ)) := by simp
          _ = (2 : ℝ) ^ (p - 1) * (2 * ((M - 1 : ℕ) : ℝ)) := by
              rw [Nat.mul_div_cancel_left p hM_pos]
      have hnonmult_le := hnonmult_red.trans hnonmult_single
      by_cases hp5 : p = 5
      · have hM7 : M = 7 := by omega
        have hmult_7 :
            ∑ k ∈ M.divisors.filter (fun k ↦ 1 < k ∧ Odd k),
              (2 : ℝ) ^ (M / k - 1) * (2 * ((k - 1 : ℕ) : ℝ)) = 12 := by
          rw [hM7]
          have hnat : (∑ k ∈ (7 : ℕ).divisors.filter (fun k ↦ 1 < k ∧ Odd k),
              2 ^ (7 / k - 1) * (2 * (k - 1))) = 12 := by decide
          exact_mod_cast hnat
        have hmult_le := hmult_red.trans (le_of_eq (by rw [hmult_7]))
        rw [hp5, hM7] at hnonmult_le ⊢
        rw [hp5] at hmult_le
        norm_num at hmult_le hnonmult_le ⊢
        linarith
      · by_cases hp7 : p = 7
        · have hM9 : M = 9 := by omega
          have hmult_9 :
              ∑ k ∈ M.divisors.filter (fun k ↦ 1 < k ∧ Odd k),
                (2 : ℝ) ^ (M / k - 1) * (2 * ((k - 1 : ℕ) : ℝ)) = 32 := by
            rw [hM9]
            have hnat : (∑ k ∈ (9 : ℕ).divisors.filter (fun k ↦ 1 < k ∧ Odd k),
                2 ^ (9 / k - 1) * (2 * (k - 1))) = 32 := by decide
            exact_mod_cast hnat
          have hmult_le := hmult_red.trans (le_of_eq (by rw [hmult_9]))
          rw [hp7, hM9] at hnonmult_le ⊢
          rw [hp7] at hmult_le
          norm_num at hmult_le hnonmult_le ⊢
          linarith
        · have hp_ge11 : 11 ≤ p := by
            have hne9 : p ≠ 9 := fun h9 ↦ by
              have : ¬ Nat.Prime 9 := by decide
              exact this (h9 ▸ hp_prime)
            obtain ⟨tp, htp⟩ := hp_odd
            omega
          have hmult_tail := (odd_divisor_tail_bound_ten (by omega : 10 ≤ M)).trans
            (pow_le_pow_right₀ (by norm_num) (by omega : M - 5 ≤ p - 1))
          have hmult_le := hmult_red.trans
            (mul_le_mul_of_nonneg_left hmult_tail (by positivity))
          have h2p1 : (2 : ℝ) ^ (M - 1) = 4 * (2 : ℝ) ^ (p - 1) := by
            have hsub : M - 1 = (p - 1) + 2 := by omega
            rw [hsub, pow_add]
            norm_num
            ring
          have hM1_r : ((M - 1 : ℕ) : ℝ) = (p : ℝ) + 1 := by
            have hnat : M - 1 = p + 1 := by omega
            exact_mod_cast hnat
          have hp_r : (11 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge11
          have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ (p - 1) := by positivity
          calc
            (∑ d ∈ badMult, (2 : ℝ) ^ (N / d - 1) * (2 * ((d - 1 : ℕ) : ℝ))) +
              (∑ d ∈ badNonMult, (2 : ℝ) ^ (N / d - 1) * (2 * ((d - 1 : ℕ) : ℝ)))
              ≤ ((3 : ℝ) / 2) * (p : ℝ) * (2 : ℝ) ^ (p - 1) +
                  (2 : ℝ) ^ (p - 1) * (2 * ((M - 1 : ℕ) : ℝ)) := by linarith
            _ = ((3 : ℝ) / 2) * (p : ℝ) * (2 : ℝ) ^ (p - 1) +
                  (2 : ℝ) ^ (p - 1) * (2 * ((p : ℝ) + 1)) := by rw [hM1_r]
            _ ≤ (p : ℝ) * (4 * (2 : ℝ) ^ (p - 1)) := by nlinarith
            _ = (p : ℝ) * (2 : ℝ) ^ (M - 1) := by rw [h2p1]
    · have hM_ge_p3 : p + 3 ≤ M := by omega
      by_cases hM10 : 10 ≤ M
      · have hmult_le := hmult_red.trans
          (mul_le_mul_of_nonneg_left (odd_divisor_tail_bound_ten hM10)
            (by positivity))
        have hnonmult_le := hnonmult_red.trans
          (non_multiple_odd_divisor_bound hp_ge3 hp_odd hM_ge_p3)
        have hpow_split1 : (2 : ℝ) ^ (M - 1) = 16 * (2 : ℝ) ^ (M - 5) := by
          have hsub : M - 1 = (M - 5) + 4 := by omega
          rw [hsub, pow_add]
          norm_num
          ring
        have hpow_split3 : (2 : ℝ) ^ (M - 3) = 4 * (2 : ℝ) ^ (M - 5) := by
          have hsub : M - 3 = (M - 5) + 2 := by omega
          rw [hsub, pow_add]
          norm_num
          ring
        have hbase_nonneg : (0 : ℝ) ≤ (p : ℝ) * (2 : ℝ) ^ (M - 5) := by positivity
        calc
          (∑ d ∈ badMult, (2 : ℝ) ^ (N / d - 1) * (2 * ((d - 1 : ℕ) : ℝ))) +
            (∑ d ∈ badNonMult, (2 : ℝ) ^ (N / d - 1) * (2 * ((d - 1 : ℕ) : ℝ)))
            ≤ ((3 : ℝ) / 2) * (p : ℝ) * (2 : ℝ) ^ (M - 5) +
                (3 : ℝ) * (p : ℝ) * (2 : ℝ) ^ (M - 3) := add_le_add hmult_le hnonmult_le
          _ = ((27 : ℝ) / 2) * ((p : ℝ) * (2 : ℝ) ^ (M - 5)) := by
              rw [hpow_split3]
              ring
          _ ≤ 16 * ((p : ℝ) * (2 : ℝ) ^ (M - 5)) := by linarith
          _ = (p : ℝ) * (2 : ℝ) ^ (M - 1) := by
              rw [hpow_split1]
              ring
      · have hmult_le := hmult_red.trans
          (mul_le_mul_of_nonneg_left (odd_divisor_tail_bound_five (by omega))
            (by positivity))
        have hnonmult_sing :
            ∑ d ∈ M.divisors.filter (fun d ↦ p < d ∧ Odd d),
              (2 : ℝ) ^ ((M * p) / d - 1) * (2 * ((d - 1 : ℕ) : ℝ)) ≤
            ((1 : ℝ) / 2) * (p : ℝ) * (2 : ℝ) ^ (M - 2) := by
          have hsub_sing : M.divisors.filter (fun d ↦ p < d ∧ Odd d) ⊆ {M} := by
            intro d hd
            rw [Finset.mem_filter, Nat.mem_divisors] at hd
            rw [Finset.mem_singleton]
            have hd_le : d ≤ M := Nat.le_of_dvd hM_pos hd.1.1
            by_contra hne_M
            obtain ⟨r, hdr⟩ := hd.1.1
            have hr2 : 2 ≤ r := by
              by_contra hr1
              have : r = 0 ∨ r = 1 := by omega
              rcases this with rfl | rfl <;> omega
            have : 2 * d ≤ d * r := by rw [mul_comm 2 d]; exact Nat.mul_le_mul_left d hr2
            obtain ⟨td, htd⟩ := hd.2.2
            omega
          calc
            _ ≤ ∑ d ∈ ({M} : Finset ℕ),
                  (2 : ℝ) ^ ((M * p) / d - 1) * (2 * ((d - 1 : ℕ) : ℝ)) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub_sing (fun _ _ _ ↦ by positivity)
            _ = (2 : ℝ) ^ ((M * p) / M - 1) * (2 * ((M - 1 : ℕ) : ℝ)) := Finset.sum_singleton _ _
            _ = (2 : ℝ) ^ (p - 1) * (2 * ((M - 1 : ℕ) : ℝ)) := by
                rw [Nat.mul_div_cancel_left p hM_pos]
            _ ≤ ((1 : ℝ) / 2) * (p : ℝ) * (2 : ℝ) ^ (M - 2) := by
                have hp_cases : p = 3 ∨ p = 5 := by
                  obtain ⟨tp, htp⟩ := hp_odd
                  omega
                obtain ⟨td₀, htd₀⟩ := hd₀_odd
                rcases hp_cases with rfl | rfl
                · have hM_cases : M = 6 ∨ M = 7 ∨ M = 8 ∨ M = 9 := by omega
                  rcases hM_cases with hM6 | hM7 | hM8 | hM9
                  · have : d₀ ≤ 6 := hM6 ▸ Nat.le_of_dvd (by omega) hd₀_dvd_M
                    have hd₀5 : d₀ = 5 := by omega
                    rw [hM6, hd₀5] at hd₀_dvd_M
                    exact absurd hd₀_dvd_M (by decide)
                  · rw [hM7]
                    norm_num
                  · have : d₀ ≤ 8 := hM8 ▸ Nat.le_of_dvd (by omega) hd₀_dvd_M
                    have hd₀57 : d₀ = 5 ∨ d₀ = 7 := by omega
                    rw [hM8] at hd₀_dvd_M
                    rcases hd₀57 with rfl | rfl <;> exact absurd hd₀_dvd_M (by decide)
                  · rw [hM9]
                    norm_num
                · have hM_cases : M = 8 ∨ M = 9 := by omega
                  rcases hM_cases with hM8 | hM9
                  · have : d₀ ≤ 8 := hM8 ▸ Nat.le_of_dvd (by omega) hd₀_dvd_M
                    have hd₀7 : d₀ = 7 := by omega
                    rw [hM8, hd₀7] at hd₀_dvd_M
                    exact absurd hd₀_dvd_M (by decide)
                  · rw [hM9]
                    norm_num
        have hnonmult_le := hnonmult_red.trans hnonmult_sing
        have hpow_split : (2 : ℝ) ^ (M - 1) = 2 * (2 : ℝ) ^ (M - 2) := by
          have hsub : M - 1 = (M - 2) + 1 := by omega
          rw [hsub, pow_add]
          norm_num
          ring
        rw [hpow_split]
        linarith

/-- **Section 3.2, item 2 (lower bound)**: For all $n \in \mathbb{N}$ and all
$a \in \mathbb{Z}_{n+1}$, $|VT_1(n)| \le |VT_a(n)|$. -/
theorem card_vtCode_one_le (n : ℕ) (a : ZMod (n + 1)) :
    (vtCodeFinset n 1).card ≤ (vtCodeFinset n a).card := by
  cases n with
  | zero =>
    fin_cases a
    exact le_rfl
  | succ m =>
    let n := m + 1
    have h1_val : (1 : ZMod (n + 1)).val = 1 := ZMod.val_one'' (by omega : n + 1 ≠ 1)
    have hN_pos : 0 < n + 1 := Nat.succ_pos n
    have ha := fourier_vtCode_divisor_sum n a
    have h1 := fourier_vtCode_divisor_sum n 1
    rw [h1_val] at h1
    let oddDivs := (n + 1).divisors.filter fun d ↦ 1 < d ∧ Odd d ∧ ¬ Nat.Coprime a.val d
    by_cases hemp : oddDivs = ∅
    · have hsum_eq :
          (∑ d ∈ (n + 1).divisors,
            if Odd d then (2 : ℝ) ^ ((n + 1) / d - 1) *
              (∑ u ∈ (Finset.range d).filter (fun u ↦ Nat.Coprime u d),
                ((vtPrimRoot d) ^ (u * ((d - a.val % d) % d))).re) else 0) =
          (∑ d ∈ (n + 1).divisors,
            if Odd d then (2 : ℝ) ^ ((n + 1) / d - 1) *
              (∑ u ∈ (Finset.range d).filter (fun u ↦ Nat.Coprime u d),
                ((vtPrimRoot d) ^ (u * ((d - 1 % d) % d))).re) else 0) := by
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        split_ifs with hodd
        · by_cases hd1 : d = 1
          · subst hd1
            simp
          · have hd_gt1 : 1 < d := by
              have hd0 : d ≠ 0 := ne_of_gt (Nat.pos_of_mem_divisors hd)
              omega
            have hcop : Nat.Coprime a.val d := by
              by_contra hncop
              have hmem : d ∈ oddDivs := Finset.mem_filter.mpr ⟨hd, hd_gt1, hodd, hncop⟩
              rw [hemp] at hmem
              exact Finset.notMem_empty d hmem
            have hram := congrArg Complex.re (ramanujan_sum_coprime_eq (by omega) hcop)
            simp only [Complex.re_sum] at hram
            rw [hram]
        · rfl
      have hcard_eq : (vtCodeFinset n a).card = (vtCodeFinset n 1).card := by
        have hmul : ((n + 1 : ℝ) * ((vtCodeFinset n a).card : ℝ)) =
            ((n + 1 : ℝ) * ((vtCodeFinset n 1).card : ℝ)) := by
          rw [ha, h1, hsum_eq]
        have hpos : (n + 1 : ℝ) ≠ 0 := by positivity
        exact Nat.cast_injective (mul_left_cancel₀ hpos hmul)
      exact hcard_eq.ge
    · have hne : oddDivs.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
      let p := oddDivs.min' hne
      have hp_mem_orig : p ∈ oddDivs := Finset.min'_mem oddDivs hne
      have hp_mem := hp_mem_orig
      rw [Finset.mem_filter, Nat.mem_divisors] at hp_mem
      rcases hp_mem with ⟨⟨hp_dvd, _⟩, hp_gt1, hp_odd, hp_ncop⟩
      have hp_prime : Nat.Prime p := by
        let g := Nat.gcd a.val p
        have hg_ne1 : g ≠ 1 := fun h1 ↦ hp_ncop (Nat.coprime_iff_gcd_eq_one.mpr h1)
        have hg_ne0 : g ≠ 0 := Nat.gcd_ne_zero_right (by omega)
        let q := g.minFac
        have hq_prime : Nat.Prime q := Nat.minFac_prime (by omega)
        have hq_dvd_g : q ∣ g := Nat.minFac_dvd g
        have hq_dvd_a : q ∣ a.val := dvd_trans hq_dvd_g (Nat.gcd_dvd_left a.val p)
        have hq_dvd_p : q ∣ p := dvd_trans hq_dvd_g (Nat.gcd_dvd_right a.val p)
        have hq_odd : Odd q := hp_odd.of_dvd_nat hq_dvd_p
        have hq_ncop : ¬ Nat.Coprime a.val q := fun hcop ↦ by
          have hq1 : q ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd hq_dvd_a (dvd_refl q)
          exact hq_prime.not_dvd_one hq1
        have hq_mem : q ∈ oddDivs := Finset.mem_filter.mpr
          ⟨Nat.mem_divisors.mpr ⟨dvd_trans hq_dvd_p hp_dvd, Nat.succ_ne_zero n⟩,
            hq_prime.one_lt, hq_odd, hq_ncop⟩
        have hp_le_q : p ≤ q := Finset.min'_le oddDivs q hq_mem
        have hq_le_p : q ≤ p := Nat.le_of_dvd (by omega) hq_dvd_p
        have hpq : p = q := le_antisymm hp_le_q hq_le_p
        rwa [hpq]
      have hp_ge3 : 3 ≤ p := by
        obtain ⟨k, hk⟩ := hp_odd
        omega
      have hp_dvd_a : p ∣ a.val := by
        by_contra hndvd
        exact hp_ncop (hp_prime.coprime_iff_not_dvd.mpr hndvd).symm
      let M := (n + 1) / p
      have hMp : M * p = n + 1 := Nat.div_mul_cancel hp_dvd
      have hM_pos : 0 < M := Nat.div_pos (Nat.le_of_dvd hN_pos hp_dvd) hp_prime.pos
      by_cases ha0 : a = 0
      · subst ha0
        exact card_vtCode_le_zero n 1
      by_cases hN9 : n + 1 = 9
      · have hp3 : p = 3 := by
          have hp_dvd9 : p ∣ 3 ^ 2 := by simpa [hN9] using hp_dvd
          rcases (Nat.dvd_prime_pow Nat.prime_three).mp hp_dvd9 with ⟨k, hk2, hpk⟩
          have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
          rcases hk_cases with rfl | rfl | rfl
          · omega
          · simpa using hpk
          · exact absurd (hpk ▸ hp_prime) (by decide)
        have h3a : 3 ∣ a.val := hp3 ▸ hp_dvd_a
        have hdiv_eq : (n + 1).divisors = {1, 3, 9} := by
          rw [hN9]
          decide
        have ha3 := congrArg Complex.re (ramanujan_sum_prime_eq Nat.prime_three h3a)
        have h13 := congrArg Complex.re (ramanujan_sum_prime_one Nat.prime_three)
        simp only [Complex.re_sum, Complex.sub_re, Complex.natCast_re, Complex.one_re,
          Complex.neg_re] at ha3 h13
        have hphi9 : ((Finset.range 9).filter (fun u ↦ Nat.Coprime u 9)).card = 6 := by decide
        have hbound9 : ∀ b : ℕ,
            |∑ u ∈ (Finset.range 9).filter (fun u ↦ Nat.Coprime u 9),
              ((vtPrimRoot 9) ^ (u * ((9 - b % 9) % 9))).re| ≤ 6 := by
          intro b
          calc
            _ ≤ ∑ u ∈ (Finset.range 9).filter (fun u ↦ Nat.Coprime u 9),
                  |((vtPrimRoot 9) ^ (u * ((9 - b % 9) % 9))).re| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _u ∈ (Finset.range 9).filter (fun u ↦ Nat.Coprime u 9), (1 : ℝ) := by
                refine Finset.sum_le_sum fun u _ ↦ ?_
                have hnorm : ‖(vtPrimRoot 9) ^ (u * ((9 - b % 9) % 9))‖ = 1 := by
                  rw [norm_pow, norm_vtPrimRoot, one_pow]
                exact (Complex.abs_re_le_norm _).trans hnorm.le
            _ = 6 := by simp [hphi9]
        have ha9 := abs_le.mp (hbound9 a.val)
        have h19 := abs_le.mp (hbound9 1)
        norm_num at h19
        have hdiv91 : (n + 1) / 1 = 9 := by omega
        have hdiv93 : (n + 1) / 3 = 3 := by omega
        have hdiv99 : (n + 1) / 9 = 1 := by omega
        rw [hdiv_eq, Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at ha h1
        rw [hdiv91, hdiv93, hdiv99] at ha h1
        norm_num at ha h1
        rw [ha3] at ha
        rw [h13] at h1
        simp only [show Odd 3 by decide, show Odd 9 by decide, ↓reduceIte] at ha h1
        norm_num at ha h1
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hmul_le9 :
            ((n + 1 : ℝ) * ((vtCodeFinset (m + 1) 1).card : ℝ)) ≤
              ((n + 1 : ℝ) * ((vtCodeFinset (m + 1) a).card : ℝ)) := by
          have h9_r : (n : ℝ) + 1 = 9 := by exact_mod_cast hN9
          dsimp only [n] at ha h1 h9_r
          rw [h9_r] at ha h1 ⊢
          linarith
        exact Nat.cast_le.mp (le_of_mul_le_mul_left hmul_le9 hpos)
      by_cases hM_eq3 : M = 3
      · have hp_ne3 : p ≠ 3 := by
          intro hp3
          apply hN9
          rw [← hMp, hM_eq3, hp3]
        have hN3p : n + 1 = 3 * p := by rw [← hMp, hM_eq3]
        have hdiff_ge3 :
            0 ≤ ((n + 1 : ℝ) * ((vtCodeFinset n a).card : ℝ)) -
                  ((n + 1 : ℝ) * ((vtCodeFinset n 1).card : ℝ)) := by
          rw [ha, h1, ← Finset.sum_sub_distrib]
          have hsplit := Finset.add_sum_erase (n + 1).divisors
            (fun d ↦
              (if Odd d then (2 : ℝ) ^ ((n + 1) / d - 1) *
                (∑ u ∈ (Finset.range d).filter (fun u ↦ Nat.Coprime u d),
                  ((vtPrimRoot d) ^ (u * ((d - a.val % d) % d))).re) else 0) -
              (if Odd d then (2 : ℝ) ^ ((n + 1) / d - 1) *
                (∑ u ∈ (Finset.range d).filter (fun u ↦ Nat.Coprime u d),
                  ((vtPrimRoot d) ^ (u * ((d - 1 % d) % d))).re) else 0))
            (Nat.mem_divisors.mpr ⟨hp_dvd, Nat.succ_ne_zero n⟩)
          rw [← hsplit]
          have hp_term :
              (if Odd p then (2 : ℝ) ^ ((n + 1) / p - 1) *
                (∑ u ∈ (Finset.range p).filter (fun u ↦ Nat.Coprime u p),
                  ((vtPrimRoot p) ^ (u * ((p - a.val % p) % p))).re) else 0) -
              (if Odd p then (2 : ℝ) ^ ((n + 1) / p - 1) *
                (∑ u ∈ (Finset.range p).filter (fun u ↦ Nat.Coprime u p),
                  ((vtPrimRoot p) ^ (u * ((p - 1 % p) % p))).re) else 0) =
              4 * (p : ℝ) := by
            simp only [hp_odd, ↓reduceIte]
            have ha_p := congrArg Complex.re (ramanujan_sum_prime_eq hp_prime hp_dvd_a)
            have h1_p := congrArg Complex.re (ramanujan_sum_prime_one hp_prime)
            simp only [Complex.re_sum, Complex.sub_re, Complex.natCast_re, Complex.one_re,
              Complex.neg_re] at ha_p h1_p
            rw [ha_p, h1_p]
            have hdivp : (n + 1) / p = 3 := hM_eq3
            rw [hdivp]
            norm_num
            ring
          rw [hp_term]
          have hrest : ∀ d ∈ (n + 1).divisors.erase p,
              -(if d = n + 1 then 3 * (p : ℝ) else 0) ≤
              (if Odd d then (2 : ℝ) ^ ((n + 1) / d - 1) *
                (∑ u ∈ (Finset.range d).filter (fun u ↦ Nat.Coprime u d),
                  ((vtPrimRoot d) ^ (u * ((d - a.val % d) % d))).re) else 0) -
              (if Odd d then (2 : ℝ) ^ ((n + 1) / d - 1) *
                (∑ u ∈ (Finset.range d).filter (fun u ↦ Nat.Coprime u d),
                  ((vtPrimRoot d) ^ (u * ((d - 1 % d) % d))).re) else 0) := by
            intro d hd
            rw [Finset.mem_erase, Nat.mem_divisors] at hd
            rcases hd with ⟨hd_ne_p, hd_dvd, _⟩
            by_cases hdN : d = n + 1
            · subst hdN
              simp only [↓reduceIte]
              have hoddN : Odd (n + 1) := hN3p ▸ Odd.mul (by decide) hp_odd
              simp only [hoddN, ↓reduceIte, Nat.div_self hN_pos, Nat.sub_self, pow_zero, one_mul]
              have h1_3p :
                  (∑ u ∈ (Finset.range (n + 1)).filter (fun u ↦ Nat.Coprime u (n + 1)),
                    ((vtPrimRoot (n + 1)) ^ (u * (((n + 1) - 1 % (n + 1)) % (n + 1)))).re) = 1 := by
                have hc := congrArg Complex.re (ramanujan_sum_three_mul_prime_one hp_prime hp_ne3)
                simp only [Complex.re_sum, Complex.one_re] at hc
                simpa only [hN3p] using hc
              rw [h1_3p]
              have ha_lo : -((n + 1 - 1 : ℕ) : ℝ) ≤
                  ∑ u ∈ (Finset.range (n + 1)).filter (fun u ↦ Nat.Coprime u (n + 1)),
                    ((vtPrimRoot (n + 1)) ^ (u * (((n + 1) - a.val % (n + 1)) % (n + 1)))).re := by
                have h1 : ∀ u ∈ (Finset.range (n + 1)).filter (fun u ↦ Nat.Coprime u (n + 1)),
                    (-1 : ℝ) ≤ ((vtPrimRoot (n + 1)) ^
                      (u * (((n + 1) - a.val % (n + 1)) % (n + 1)))).re := by
                  intro u _
                  have hnorm : ‖(vtPrimRoot (n + 1)) ^
                      (u * (((n + 1) - a.val % (n + 1)) % (n + 1)))‖ = 1 := by
                    rw [norm_pow, norm_vtPrimRoot, one_pow]
                  exact neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans hnorm.le)
                calc
                  -((n + 1 - 1 : ℕ) : ℝ) ≤ -(((Finset.range (n + 1)).filter
                      (fun u ↦ Nat.Coprime u (n + 1))).card : ℝ) := by
                    have hsub_er :
                        (Finset.range (n + 1)).filter (fun u ↦ Nat.Coprime u (n + 1)) ⊆
                          (Finset.range (n + 1)).erase 0 := by
                      intro u hu
                      rw [Finset.mem_filter, Finset.mem_range] at hu
                      rw [Finset.mem_erase]
                      refine ⟨?_, Finset.mem_range.mpr hu.1⟩
                      rintro rfl
                      rw [Nat.coprime_zero_left] at hu
                      omega
                    have hcard_er : ((Finset.range (n + 1)).erase 0).card = n + 1 - 1 := by
                      rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hN_pos),
                        Finset.card_range]
                    have hle := (Finset.card_le_card hsub_er).trans hcard_er.le
                    have : (((Finset.range (n + 1)).filter
                        (fun u ↦ Nat.Coprime u (n + 1))).card : ℝ) ≤
                        ((n + 1 - 1 : ℕ) : ℝ) := by exact_mod_cast hle
                    linarith
                  _ = ∑ _u ∈ (Finset.range (n + 1)).filter (fun u ↦ Nat.Coprime u (n + 1)),
                        (-1 : ℝ) := by simp
                  _ ≤ _ := Finset.sum_le_sum h1
              have hN1_r : ((n + 1 - 1 : ℕ) : ℝ) = 3 * (p : ℝ) - 1 := by
                have hnat : n + 1 - 1 = 3 * p - 1 := by omega
                have h3p1 : 1 ≤ 3 * p := by omega
                rw [hnat, Nat.cast_sub h3p1]
                push_cast
                ring
              linarith
            · simp only [hdN, ↓reduceIte, neg_zero]
              by_cases hd1 : d = 1
              · subst hd1
                simp
              · have hd_dvd3p : d ∣ 3 * p := hN3p ▸ hd_dvd
                have hd3 : d = 3 := by
                  by_cases h3d : 3 ∣ d
                  · obtain ⟨k, rfl⟩ := h3d
                    have hkp : k ∣ p := Nat.dvd_of_mul_dvd_mul_left (by omega) hd_dvd3p
                    rcases hp_prime.eq_one_or_self_of_dvd k hkp with rfl | rfl
                    · ring
                    · exact absurd hN3p.symm hdN
                  · have hcop3d : Nat.Coprime d 3 :=
                      (Nat.prime_three.coprime_iff_not_dvd.mpr h3d).symm
                    have hdp : d ∣ p := hcop3d.dvd_of_dvd_mul_left hd_dvd3p
                    rcases hp_prime.eq_one_or_self_of_dvd d hdp with rfl | rfl
                    · exact absurd rfl hd1
                    · exact absurd rfl hd_ne_p
                subst hd3
                have hcop_a3 : Nat.Coprime a.val 3 := by
                  refine (Nat.prime_three.coprime_iff_not_dvd.mpr fun h3a ↦ ?_).symm
                  have hcop3p : Nat.Coprime 3 p :=
                    Nat.prime_three.coprime_iff_not_dvd.mpr fun h3p ↦
                      hp_ne3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp_prime).mp h3p).symm
                  have h3p_a : 3 * p ∣ a.val := hcop3p.mul_dvd_of_dvd_of_dvd h3a hp_dvd_a
                  have ha_lt : a.val < 3 * p := hN3p ▸ ZMod.val_lt a
                  have ha0_val : a.val = 0 := Nat.eq_zero_of_dvd_of_lt h3p_a ha_lt
                  exact ha0 (ZMod.val_injective _ (ha0_val.trans ZMod.val_zero.symm))
                have hsum_eq := congrArg Complex.re (ramanujan_sum_coprime_eq (by omega) hcop_a3)
                simp only [Complex.re_sum] at hsum_eq
                rw [hsum_eq]
                simp
          have hsum_ge := Finset.sum_le_sum hrest
          rw [Finset.sum_neg_distrib] at hsum_ge
          have hN_mem_er : n + 1 ∈ (n + 1).divisors.erase p :=
            Finset.mem_erase.mpr ⟨by omega, Nat.mem_divisors.mpr ⟨dvd_refl _, hN_pos.ne'⟩⟩
          have hsum_N :
              (∑ d ∈ (n + 1).divisors.erase p, if d = n + 1 then 3 * (p : ℝ) else 0) =
                3 * (p : ℝ) := by
            simp only [Finset.sum_ite_eq', hN_mem_er, ↓reduceIte]
          rw [hsum_N] at hsum_ge
          have hp_nonneg : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
          linarith
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hmul_le3 :
            ((n + 1 : ℝ) * ((vtCodeFinset (m + 1) 1).card : ℝ)) ≤
              ((n + 1 : ℝ) * ((vtCodeFinset (m + 1) a).card : ℝ)) := by linarith
        exact Nat.cast_le.mp (le_of_mul_le_mul_left hmul_le3 hpos)
      · have hdiff_ge :
            0 ≤ ((n + 1 : ℝ) * ((vtCodeFinset n a).card : ℝ)) -
                  ((n + 1 : ℝ) * ((vtCodeFinset n 1).card : ℝ)) := by
          rw [ha, h1, ← Finset.sum_sub_distrib]
          have hsplit := Finset.add_sum_erase (n + 1).divisors
            (fun d ↦
              (if Odd d then (2 : ℝ) ^ ((n + 1) / d - 1) *
                (∑ u ∈ (Finset.range d).filter (fun u ↦ Nat.Coprime u d),
                  ((vtPrimRoot d) ^ (u * ((d - a.val % d) % d))).re) else 0) -
              (if Odd d then (2 : ℝ) ^ ((n + 1) / d - 1) *
                (∑ u ∈ (Finset.range d).filter (fun u ↦ Nat.Coprime u d),
                  ((vtPrimRoot d) ^ (u * ((d - 1 % d) % d))).re) else 0))
            (Nat.mem_divisors.mpr ⟨hp_dvd, Nat.succ_ne_zero n⟩)
          rw [← hsplit]
          have hp_term :
              (if Odd p then (2 : ℝ) ^ ((n + 1) / p - 1) *
                (∑ u ∈ (Finset.range p).filter (fun u ↦ Nat.Coprime u p),
                  ((vtPrimRoot p) ^ (u * ((p - a.val % p) % p))).re) else 0) -
              (if Odd p then (2 : ℝ) ^ ((n + 1) / p - 1) *
                (∑ u ∈ (Finset.range p).filter (fun u ↦ Nat.Coprime u p),
                  ((vtPrimRoot p) ^ (u * ((p - 1 % p) % p))).re) else 0) =
              (p : ℝ) * (2 : ℝ) ^ (M - 1) := by
            simp only [hp_odd, ↓reduceIte]
            have ha_p := congrArg Complex.re (ramanujan_sum_prime_eq hp_prime hp_dvd_a)
            have h1_p := congrArg Complex.re (ramanujan_sum_prime_one hp_prime)
            simp only [Complex.re_sum, Complex.sub_re, Complex.natCast_re, Complex.one_re,
              Complex.neg_re] at ha_p h1_p
            rw [ha_p, h1_p]
            change (2 : ℝ) ^ (M - 1) * ((p : ℝ) - 1) - (2 : ℝ) ^ (M - 1) * (-1) =
              (p : ℝ) * (2 : ℝ) ^ (M - 1)
            ring
          rw [hp_term]
          let badDivs := (n + 1).divisors.filter fun d ↦ p < d ∧ Odd d ∧ ¬ Nat.Coprime a.val d
          have hterm_ge : ∀ d ∈ (n + 1).divisors.erase p,
              -(if d ∈ badDivs then
                  (2 : ℝ) ^ ((n + 1) / d - 1) * (2 * ((d - 1 : ℕ) : ℝ)) else 0) ≤
              (if Odd d then (2 : ℝ) ^ ((n + 1) / d - 1) *
                (∑ u ∈ (Finset.range d).filter (fun u ↦ Nat.Coprime u d),
                  ((vtPrimRoot d) ^ (u * ((d - a.val % d) % d))).re) else 0) -
              (if Odd d then (2 : ℝ) ^ ((n + 1) / d - 1) *
                (∑ u ∈ (Finset.range d).filter (fun u ↦ Nat.Coprime u d),
                  ((vtPrimRoot d) ^ (u * ((d - 1 % d) % d))).re) else 0) := by
            intro d hd
            rw [Finset.mem_erase] at hd
            split_ifs with hmem_bad hodd₁ hodd₂
            · have hbound_ram : ∀ b : ℕ,
                  -((d - 1 : ℕ) : ℝ) ≤ ∑ u ∈ (Finset.range d).filter (fun u ↦ Nat.Coprime u d),
                    ((vtPrimRoot d) ^ (u * ((d - b % d) % d))).re := by
                intro b
                have hd_gt : 1 < d := by
                  rw [Finset.mem_filter] at hmem_bad
                  omega
                have h1 : ∀ u ∈ (Finset.range d).filter (fun u ↦ Nat.Coprime u d),
                    (-1 : ℝ) ≤ ((vtPrimRoot d) ^ (u * ((d - b % d) % d))).re := by
                  intro u _
                  have hnorm : ‖(vtPrimRoot d) ^ (u * ((d - b % d) % d))‖ = 1 := by
                    rw [norm_pow, norm_vtPrimRoot, one_pow]
                  exact neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans hnorm.le)
                calc
                  -((d - 1 : ℕ) : ℝ) ≤
                      -(((Finset.range d).filter (fun u ↦ Nat.Coprime u d)).card : ℝ) := by
                    have hle :
                        ((Finset.range d).filter (fun u ↦ Nat.Coprime u d)).card ≤ d - 1 := by
                      have hsub_er : (Finset.range d).filter (fun u ↦ Nat.Coprime u d) ⊆
                          (Finset.range d).erase 0 := by
                        intro u hu
                        rw [Finset.mem_filter, Finset.mem_range] at hu
                        rw [Finset.mem_erase]
                        refine ⟨?_, Finset.mem_range.mpr hu.1⟩
                        rintro rfl
                        rw [Nat.coprime_zero_left] at hu
                        omega
                      have hcard_er : ((Finset.range d).erase 0).card = d - 1 := by
                        rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)),
                          Finset.card_range]
                      exact (Finset.card_le_card hsub_er).trans hcard_er.le
                    have : (((Finset.range d).filter (fun u ↦ Nat.Coprime u d)).card : ℝ) ≤
                        ((d - 1 : ℕ) : ℝ) := by exact_mod_cast hle
                    linarith
                  _ = ∑ _u ∈ (Finset.range d).filter (fun u ↦ Nat.Coprime u d), (-1 : ℝ) := by simp
                  _ ≤ _ := Finset.sum_le_sum h1
              have hbound_ram_up : ∀ b : ℕ,
                  (∑ u ∈ (Finset.range d).filter (fun u ↦ Nat.Coprime u d),
                    ((vtPrimRoot d) ^ (u * ((d - b % d) % d))).re) ≤ ((d - 1 : ℕ) : ℝ) := by
                intro b
                have hd_gt : 1 < d := by
                  rw [Finset.mem_filter] at hmem_bad
                  omega
                have h1 : ∀ u ∈ (Finset.range d).filter (fun u ↦ Nat.Coprime u d),
                    ((vtPrimRoot d) ^ (u * ((d - b % d) % d))).re ≤ 1 := by
                  intro u _
                  have hnorm : ‖(vtPrimRoot d) ^ (u * ((d - b % d) % d))‖ = 1 := by
                    rw [norm_pow, norm_vtPrimRoot, one_pow]
                  exact (Complex.re_le_norm _).trans hnorm.le
                calc
                  _ ≤ ∑ _u ∈ (Finset.range d).filter (fun u ↦ Nat.Coprime u d), (1 : ℝ) :=
                    Finset.sum_le_sum h1
                  _ = (((Finset.range d).filter (fun u ↦ Nat.Coprime u d)).card : ℝ) := by simp
                  _ ≤ ((d - 1 : ℕ) : ℝ) := by
                    have hsub_er : (Finset.range d).filter (fun u ↦ Nat.Coprime u d) ⊆
                        (Finset.range d).erase 0 := by
                      intro u hu
                      rw [Finset.mem_filter, Finset.mem_range] at hu
                      rw [Finset.mem_erase]
                      refine ⟨?_, Finset.mem_range.mpr hu.1⟩
                      rintro rfl
                      rw [Nat.coprime_zero_left] at hu
                      omega
                    have hcard_er : ((Finset.range d).erase 0).card = d - 1 := by
                      rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)),
                        Finset.card_range]
                    have hle : ((Finset.range d).filter (fun u ↦ Nat.Coprime u d)).card ≤ d - 1 :=
                      (Finset.card_le_card hsub_er).trans hcard_er.le
                    exact_mod_cast hle
              have ha_lo := hbound_ram a.val
              have h1_hi := hbound_ram_up 1
              have hpow_pos : (0 : ℝ) ≤ (2 : ℝ) ^ ((n + 1) / d - 1) :=
                pow_nonneg (by norm_num) _
              nlinarith
            · rw [Finset.mem_filter] at hmem_bad
              exact absurd hmem_bad.2.2.1 hodd₁
            · by_cases hd1 : d = 1
              · subst hd1
                simp
              · have hd_gt1 : 1 < d := by
                  have hd0 : d ≠ 0 := ne_of_gt (Nat.pos_of_mem_divisors hd.2)
                  omega
                have hp_pos : 0 < p := hp_prime.pos
                have hcop : Nat.Coprime a.val d := by
                  by_contra hncop
                  have hgt_p : p < d := by
                    have hmem : d ∈ oddDivs :=
                      Finset.mem_filter.mpr ⟨hd.2, hd_gt1, hodd₂, hncop⟩
                    have hp_le := Finset.min'_le oddDivs d hmem
                    omega
                  exact hmem_bad (Finset.mem_filter.mpr ⟨hd.2, hgt_p, hodd₂, hncop⟩)
                have hsum_eq := congrArg Complex.re (ramanujan_sum_coprime_eq (by omega) hcop)
                simp only [Complex.re_sum] at hsum_eq
                rw [hsum_eq]
                simp
            · norm_num
          have hsum_le := Finset.sum_le_sum hterm_ge
          rw [Finset.sum_neg_distrib] at hsum_le
          have hbad_sub : badDivs ⊆ (n + 1).divisors.erase p := by
            intro d hd
            rw [Finset.mem_filter] at hd
            exact Finset.mem_erase.mpr ⟨by omega, hd.1⟩
          have hbad_sum :
              (∑ d ∈ (n + 1).divisors.erase p,
                if d ∈ badDivs then
                  (2 : ℝ) ^ ((n + 1) / d - 1) * (2 * ((d - 1 : ℕ) : ℝ)) else 0) =
              ∑ d ∈ badDivs, (2 : ℝ) ^ ((n + 1) / d - 1) * (2 * ((d - 1 : ℕ) : ℝ)) := by
            rw [← Finset.sum_filter]
            congr 1
            ext d
            simp only [Finset.mem_filter, and_iff_right_iff_imp]
            exact fun hd ↦ hbad_sub hd
          rw [hbad_sum] at hsum_le
          have hbad_bound := bad_divisor_sum_bound a hN_pos hMp hp_gt1 hp_odd hp_prime hp_ge3
            hp_dvd_a ha0 hM_eq3
          linarith
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hmul_le :
            ((n + 1 : ℝ) * ((vtCodeFinset (m + 1) 1).card : ℝ)) ≤
              ((n + 1 : ℝ) * ((vtCodeFinset (m + 1) a).card : ℝ)) := by linarith
        exact Nat.cast_le.mp (le_of_mul_le_mul_left hmul_le hpos)

/-- **Section 3.2, item 2 (complete repaired inequality, `main.tex:193–195`)**: For all
$n \in \mathbb{N}$ and all $a \in \mathbb{Z}_{n+1}$,
$|VT_1(n)| \le |VT_a(n)| \le |VT_0(n)|$. -/
theorem card_vtCode_extremal (n : ℕ) (a : ZMod (n + 1)) :
    (vtCodeFinset n 1).card ≤ (vtCodeFinset n a).card ∧
      (vtCodeFinset n a).card ≤ (vtCodeFinset n 0).card :=
  ⟨card_vtCode_one_le n a, card_vtCode_le_zero n a⟩

end Papers.arxiv_1906_07887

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
public import Papers.arxiv_1906_07887.VTRamanujanSum

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.Divisors
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Odd-Divisor Tail Bounds and Multiplicative Ramanujan Evaluation for VT Cardinalities

This module provides the divisor-sum tail inequalities and the Chinese-remainder evaluation
$c_{3p}(-1) = 1$ (`ramanujan_sum_three_mul_prime_one`) used in `VTMinCardinality.lean` to prove
that $|VT_1(n)| \le |VT_a(n)|$ (`main.tex:193–195`).

## Main declarations

* `odd_divisor_tail_bound_ten`, `odd_divisor_tail_bound_five`: upper bounds on odd-divisor tails
  for multiples of the smallest odd prime factor $p \mid \gcd(a, n + 1)$.
* `non_multiple_odd_divisor_bound`: upper bound on odd-divisor tails for divisors not divisible
  by $p$.
* `ramanujan_sum_three_mul_prime_one`: evaluation $c_{3p}(-1) = 1$ for any prime $p \ne 3$.

## Source correspondence

* `main.tex`:
  * Section 3.2, item 2 (lines 193–195): divisor-sum tail estimates for `card_vtCode_one_le`.
-/

public section

namespace Papers.arxiv_1906_07887

/-- Odd-divisor tail bound for $M \ge 22$. -/
private lemma odd_divisor_tail_bound_sixteen {M : ℕ} (hM : 22 ≤ M) :
    ∑ k ∈ M.divisors.filter (fun k ↦ 1 < k ∧ Odd k),
      (2 : ℝ) ^ (M / k - 1) * (2 * ((k - 1 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (M - 5) := by
  have hM0 : M ≠ 0 := by omega
  have hsub : M.divisors.filter (fun k ↦ 1 < k ∧ Odd k) ⊆
      (Finset.Icc 1 (M / 3)).image (fun m ↦ M / m) := by
    intro k hk
    rw [Finset.mem_filter, Nat.mem_divisors] at hk
    rw [Finset.mem_image]
    refine ⟨M / k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, Nat.div_div_self hk.1.1 hM0⟩
    · exact Nat.div_pos (Nat.le_of_dvd (by omega) hk.1.1) (by omega)
    · have hk3 : 3 ≤ k := by
        obtain ⟨t, ht⟩ := hk.2.2
        omega
      exact Nat.div_le_div_left hk3 (by omega)
  calc
    ∑ k ∈ M.divisors.filter (fun k ↦ 1 < k ∧ Odd k),
        (2 : ℝ) ^ (M / k - 1) * (2 * ((k - 1 : ℕ) : ℝ))
      ≤ ∑ k ∈ (Finset.Icc 1 (M / 3)).image (fun m ↦ M / m),
          (2 : ℝ) ^ (M / k - 1) * (2 * ((k - 1 : ℕ) : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ ≤ ∑ m ∈ Finset.Icc 1 (M / 3),
          (2 : ℝ) ^ (M / (M / m) - 1) * (2 * ((M / m - 1 : ℕ) : ℝ)) :=
        Finset.sum_image_le_of_nonneg fun m _ ↦ by positivity
    _ ≤ ∑ m ∈ Finset.Icc 1 (M / 3), (2 : ℝ) ^ (M / 3 - 1) * (2 * (M : ℝ)) := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        rw [Finset.mem_Icc] at hm
        have h3m : 3 * m ≤ M := by
          have := Nat.mul_div_le M 3
          omega
        have hMm3 : 3 ≤ M / m := (Nat.le_div_iff_mul_le (by omega)).mpr h3m
        have hdiv_le : M / (M / m) ≤ M / 3 := Nat.div_le_div_left hMm3 (by omega)
        have hmul_le : ((M / m - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by
          exact_mod_cast le_trans (Nat.sub_le _ _) (Nat.div_le_self M m)
        have hpow_le : (2 : ℝ) ^ (M / (M / m) - 1) ≤ (2 : ℝ) ^ (M / 3 - 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) (M / 3 - 1)]
    _ ≤ (2 : ℝ) ^ (M - 5) := by
        have hcard : (Finset.Icc 1 (M / 3)).card ≤ M := by
          simp only [Nat.card_Icc]
          omega
        have hcard_r : ((Finset.Icc 1 (M / 3)).card : ℝ) ≤ (M : ℝ) := by exact_mod_cast hcard
        rw [Finset.sum_const, nsmul_eq_mul]
        have hM_nat : 2 * M ^ 2 ≤ 2 ^ (M - M / 3 - 4) := by
          have hind : ∀ d : ℕ, ∀ r ∈ ({22, 23, 24} : Finset ℕ),
              2 * (r + 3 * d) ^ 2 ≤ 2 ^ ((r + 3 * d) - (r + 3 * d) / 3 - 4) := by
            intro d
            induction d with
            | zero =>
              intro r hr
              simp only [Finset.mem_insert, Finset.mem_singleton] at hr
              rcases hr with rfl | rfl | rfl <;> decide
            | succ d ih =>
              intro r hr
              have ihr := ih r hr
              have hr22 : 22 ≤ r := by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hr
                rcases hr with rfl | rfl | rfl <;> omega
              let k := r + 3 * d
              have hk22 : 22 ≤ k := by omega
              have hk_eq : r + 3 * (d + 1) = k + 3 := by ring
              rw [hk_eq]
              have hdiv3 : (k + 3) / 3 = k / 3 + 1 := Nat.add_div_right k (by decide : 0 < 3)
              have hle3 : k / 3 + 4 ≤ k := by
                have := Nat.div_mul_le_self k 3
                omega
              have hexp : (k + 3) - (k + 3) / 3 - 4 = (k - k / 3 - 4) + 2 := by
                rw [hdiv3]
                omega
              calc
                2 * (k + 3) ^ 2 ≤ 4 * (2 * k ^ 2) := by nlinarith
                _ ≤ 4 * 2 ^ (k - k / 3 - 4) := Nat.mul_le_mul_left 4 ihr
                _ = 2 ^ ((k - k / 3 - 4) + 2) := by
                  rw [pow_add]
                  ring
                _ = 2 ^ ((k + 3) - (k + 3) / 3 - 4) := by rw [hexp]
          have hr_mem : 22 + (M - 22) % 3 ∈ ({22, 23, 24} : Finset ℕ) := by
            have : (M - 22) % 3 < 3 := Nat.mod_lt _ (by decide : 0 < 3)
            simp only [Finset.mem_insert, Finset.mem_singleton]
            omega
          have hdecomp : (22 + (M - 22) % 3) + 3 * ((M - 22) / 3) = M := by
            have := Nat.mod_add_div (M - 22) 3
            omega
          simpa [hdecomp] using hind ((M - 22) / 3) (22 + (M - 22) % 3) hr_mem
        have hM_le_pow : 2 * (M : ℝ) ^ 2 ≤ (2 : ℝ) ^ (M - M / 3 - 4) := by exact_mod_cast hM_nat
        have hdiv0 : M / 3 + 4 ≤ M := by omega
        have hexp2 : (M / 3 - 1) + (M - M / 3 - 4) ≤ M - 5 := by omega
        calc
          ((Finset.Icc 1 (M / 3)).card : ℝ) * ((2 : ℝ) ^ (M / 3 - 1) * (2 * (M : ℝ)))
            ≤ (M : ℝ) * ((2 : ℝ) ^ (M / 3 - 1) * (2 * (M : ℝ))) := by gcongr
          _ = (2 * (M : ℝ) ^ 2) * (2 : ℝ) ^ (M / 3 - 1) := by ring
          _ ≤ (2 : ℝ) ^ (M - M / 3 - 4) * (2 : ℝ) ^ (M / 3 - 1) := by gcongr
          _ = (2 : ℝ) ^ ((M / 3 - 1) + (M - M / 3 - 4)) := by rw [mul_comm, ← pow_add]
          _ ≤ (2 : ℝ) ^ (M - 5) := pow_le_pow_right₀ (by norm_num) hexp2

/-- Odd-divisor tail bound for $M \ge 10$. -/
theorem odd_divisor_tail_bound_ten {M : ℕ} (hM : 10 ≤ M) :
    ∑ k ∈ M.divisors.filter (fun k ↦ 1 < k ∧ Odd k),
      (2 : ℝ) ^ (M / k - 1) * (2 * ((k - 1 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (M - 5) := by
  by_cases hM22 : 22 ≤ M
  · exact odd_divisor_tail_bound_sixteen hM22
  · interval_cases M
    · have h : (∑ k ∈ (10 : ℕ).divisors.filter (fun k ↦ 1 < k ∧ Odd k),
          2 ^ (10 / k - 1) * (2 * (k - 1))) ≤ 2 ^ (10 - 5) := by decide
      exact_mod_cast h
    · have h : (∑ k ∈ (11 : ℕ).divisors.filter (fun k ↦ 1 < k ∧ Odd k),
          2 ^ (11 / k - 1) * (2 * (k - 1))) ≤ 2 ^ (11 - 5) := by decide
      exact_mod_cast h
    · have h : (∑ k ∈ (12 : ℕ).divisors.filter (fun k ↦ 1 < k ∧ Odd k),
          2 ^ (12 / k - 1) * (2 * (k - 1))) ≤ 2 ^ (12 - 5) := by decide
      exact_mod_cast h
    · have h : (∑ k ∈ (13 : ℕ).divisors.filter (fun k ↦ 1 < k ∧ Odd k),
          2 ^ (13 / k - 1) * (2 * (k - 1))) ≤ 2 ^ (13 - 5) := by decide
      exact_mod_cast h
    · have h : (∑ k ∈ (14 : ℕ).divisors.filter (fun k ↦ 1 < k ∧ Odd k),
          2 ^ (14 / k - 1) * (2 * (k - 1))) ≤ 2 ^ (14 - 5) := by decide
      exact_mod_cast h
    · have h : (∑ k ∈ (15 : ℕ).divisors.filter (fun k ↦ 1 < k ∧ Odd k),
          2 ^ (15 / k - 1) * (2 * (k - 1))) ≤ 2 ^ (15 - 5) := by decide
      exact_mod_cast h
    · have h : (∑ k ∈ (16 : ℕ).divisors.filter (fun k ↦ 1 < k ∧ Odd k),
          2 ^ (16 / k - 1) * (2 * (k - 1))) ≤ 2 ^ (16 - 5) := by decide
      exact_mod_cast h
    · have h : (∑ k ∈ (17 : ℕ).divisors.filter (fun k ↦ 1 < k ∧ Odd k),
          2 ^ (17 / k - 1) * (2 * (k - 1))) ≤ 2 ^ (17 - 5) := by decide
      exact_mod_cast h
    · have h : (∑ k ∈ (18 : ℕ).divisors.filter (fun k ↦ 1 < k ∧ Odd k),
          2 ^ (18 / k - 1) * (2 * (k - 1))) ≤ 2 ^ (18 - 5) := by decide
      exact_mod_cast h
    · have h : (∑ k ∈ (19 : ℕ).divisors.filter (fun k ↦ 1 < k ∧ Odd k),
          2 ^ (19 / k - 1) * (2 * (k - 1))) ≤ 2 ^ (19 - 5) := by decide
      exact_mod_cast h
    · have h : (∑ k ∈ (20 : ℕ).divisors.filter (fun k ↦ 1 < k ∧ Odd k),
          2 ^ (20 / k - 1) * (2 * (k - 1))) ≤ 2 ^ (20 - 5) := by decide
      exact_mod_cast h
    · have h : (∑ k ∈ (21 : ℕ).divisors.filter (fun k ↦ 1 < k ∧ Odd k),
          2 ^ (21 / k - 1) * (2 * (k - 1))) ≤ 2 ^ (21 - 5) := by decide
      exact_mod_cast h

/-- Odd-divisor tail bound for $M \ge 5$. -/
theorem odd_divisor_tail_bound_five {M : ℕ} (hM : 5 ≤ M) :
    ∑ k ∈ M.divisors.filter (fun k ↦ 1 < k ∧ Odd k),
      (2 : ℝ) ^ (M / k - 1) * (2 * ((k - 1 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (M - 2) := by
  by_cases hM10 : 10 ≤ M
  · exact (odd_divisor_tail_bound_ten hM10).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  · interval_cases M
    · have h : (∑ k ∈ (5 : ℕ).divisors.filter (fun k ↦ 1 < k ∧ Odd k),
          2 ^ (5 / k - 1) * (2 * (k - 1))) ≤ 2 ^ (5 - 2) := by decide
      exact_mod_cast h
    · have h : (∑ k ∈ (6 : ℕ).divisors.filter (fun k ↦ 1 < k ∧ Odd k),
          2 ^ (6 / k - 1) * (2 * (k - 1))) ≤ 2 ^ (6 - 2) := by decide
      exact_mod_cast h
    · have h : (∑ k ∈ (7 : ℕ).divisors.filter (fun k ↦ 1 < k ∧ Odd k),
          2 ^ (7 / k - 1) * (2 * (k - 1))) ≤ 2 ^ (7 - 2) := by decide
      exact_mod_cast h
    · have h : (∑ k ∈ (8 : ℕ).divisors.filter (fun k ↦ 1 < k ∧ Odd k),
          2 ^ (8 / k - 1) * (2 * (k - 1))) ≤ 2 ^ (8 - 2) := by decide
      exact_mod_cast h
    · have h : (∑ k ∈ (9 : ℕ).divisors.filter (fun k ↦ 1 < k ∧ Odd k),
          2 ^ (9 / k - 1) * (2 * (k - 1))) ≤ 2 ^ (9 - 2) := by decide
      exact_mod_cast h

private lemma geom_pow_two_sum_le_succ (p K : ℕ) (hp : 1 ≤ p) :
    ∑ k ∈ Finset.Icc 1 K, ((2 : ℝ) ^ p) ^ k ≤ (2 : ℝ) ^ ((K + 1) * p) := by
  have hsub : Finset.Icc 1 K ⊆ Finset.range (K + 1) := by
    intro x hx
    rw [Finset.mem_Icc] at hx
    exact Finset.mem_range.mpr (by omega)
  have h2p : (2 : ℝ) ≤ (2 : ℝ) ^ p := by
    have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ p := pow_le_pow_right₀ (by norm_num) hp
    simpa using this
  have hne : (2 : ℝ) ^ p ≠ 1 := by linarith
  calc
    ∑ k ∈ Finset.Icc 1 K, ((2 : ℝ) ^ p) ^ k
      ≤ ∑ k ∈ Finset.range (K + 1), ((2 : ℝ) ^ p) ^ k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ = (((2 : ℝ) ^ p) ^ (K + 1) - 1) / ((2 : ℝ) ^ p - 1) := geom_sum_eq hne _
    _ ≤ ((2 : ℝ) ^ p) ^ (K + 1) := by
        have hden : (1 : ℝ) ≤ (2 : ℝ) ^ p - 1 := by linarith
        have hnum_nonneg : (0 : ℝ) ≤ ((2 : ℝ) ^ p) ^ (K + 1) - 1 := by
          have h1 : (1 : ℝ) ≤ ((2 : ℝ) ^ p) ^ (K + 1) := one_le_pow₀ (by linarith)
          linarith
        have hnum : ((2 : ℝ) ^ p) ^ (K + 1) - 1 ≤ ((2 : ℝ) ^ p) ^ (K + 1) := by linarith
        exact (div_le_self hnum_nonneg hden).trans hnum
    _ = (2 : ℝ) ^ ((K + 1) * p) := by rw [← pow_mul, mul_comm p]

/-- Upper bound on the odd-divisor contribution from divisors $d > p$ of $M$ when $M \ge p + 3$. -/
theorem non_multiple_odd_divisor_bound {M p : ℕ} (hp : 3 ≤ p) (hp_odd : Odd p)
    (hM : p + 3 ≤ M) :
    ∑ d ∈ M.divisors.filter (fun d ↦ p < d ∧ Odd d),
      (2 : ℝ) ^ ((M * p) / d - 1) * (2 * ((d - 1 : ℕ) : ℝ)) ≤
    (3 : ℝ) * (p : ℝ) * (2 : ℝ) ^ (M - 3) := by
  have hM_pos : 0 < M := by omega
  let K := (M - 3) / p
  have hK_pos : 1 ≤ K := Nat.div_pos (by omega) (by omega)
  have hKp_le : K * p ≤ M - 3 := Nat.div_mul_le_self (M - 3) p
  have hKp_gt : M - 3 < (K + 1) * p := by
    rw [Nat.mul_comm]
    exact Nat.lt_mul_div_succ (M - 3) (by omega : 0 < p)
  have hM_le_Kp2 : M ≤ (K + 2) * p := by
    have : (K + 1) * p + p = (K + 2) * p := by ring
    omega
  let S := M.divisors.filter (fun d ↦ p < d ∧ Odd d)
  let T := S.image (fun d ↦ M / d)
  have hT_sub : T ⊆ Finset.Icc 1 K := by
    intro k hk
    rw [Finset.mem_image] at hk
    rcases hk with ⟨d, hd, rfl⟩
    rw [Finset.mem_filter, Nat.mem_divisors] at hd
    rcases hd with ⟨⟨hd_dvd, _⟩, hp_lt_d, hd_odd⟩
    have hkd : (M / d) * d = M := Nat.div_mul_cancel hd_dvd
    have hk_pos : 1 ≤ M / d := Nat.div_pos (Nat.le_of_dvd hM_pos hd_dvd) (by omega)
    have hkp_lt : (M / d) * p < M := by
      conv_rhs => rw [← hkd]
      exact Nat.mul_lt_mul_of_pos_left hp_lt_d hk_pos
    have hkp_le : (M / d) * p ≤ M - 3 := by
      by_contra hgt
      have hcases : (M / d) * p = M - 1 ∨ (M / d) * p = M - 2 := by omega
      rcases hcases with h1 | h2
      · have hk_dvd1 : M / d ∣ 1 := by
          have hkM : M / d ∣ M := ⟨d, hkd.symm⟩
          have hsub1 : M / d ∣ M - (M / d) * p := Nat.dvd_sub hkM (dvd_mul_right _ p)
          have heq1 : M - (M / d) * p = 1 := by omega
          rwa [heq1] at hsub1
        have hk1 : M / d = 1 := Nat.eq_one_of_dvd_one hk_dvd1
        rw [hk1, one_mul] at h1
        omega
      · have hk_dvd2 : M / d ∣ 2 := by
          have hkM : M / d ∣ M := ⟨d, hkd.symm⟩
          have hsub2 : M / d ∣ M - (M / d) * p := Nat.dvd_sub hkM (dvd_mul_right _ p)
          have heq2 : M - (M / d) * p = 2 := by omega
          rwa [heq2] at hsub2
        have hk_le2 : M / d ≤ 2 := Nat.le_of_dvd (by omega) hk_dvd2
        have hk12 : M / d = 1 ∨ M / d = 2 := by omega
        rcases hk12 with hk1 | hk2
        · rw [hk1, one_mul] at h2
          omega
        · rw [hk2] at hkd h2
          obtain ⟨tp, htp⟩ := hp_odd
          obtain ⟨td, htd⟩ := hd_odd
          omega
    exact Finset.mem_Icc.mpr ⟨hk_pos, Nat.le_div_iff_mul_le (by omega) |>.mpr hkp_le⟩
  have hsum_eq :
      ∑ d ∈ S, (2 : ℝ) ^ ((M * p) / d - 1) * (2 * ((d - 1 : ℕ) : ℝ)) =
      ∑ k ∈ T, (2 : ℝ) ^ (k * p - 1) * (2 * ((M / k - 1 : ℕ) : ℝ)) := by
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun d hd ↦ ?_
      rw [Finset.mem_filter, Nat.mem_divisors] at hd
      have hd_dvd : d ∣ M := hd.1.1
      have hd_pos : 0 < d := by omega
      have hkd : (M / d) * d = M := Nat.div_mul_cancel hd_dvd
      have hdiv_d : M / (M / d) = d := Nat.div_div_self hd_dvd hM_pos.ne'
      have hdiv_mp : (M * p) / d = (M / d) * p := by
        have hmul : M * p = d * ((M / d) * p) := by
          calc
            M * p = ((M / d) * d) * p := by rw [hkd]
            _ = d * ((M / d) * p) := by ring
        rw [hmul, Nat.mul_div_cancel_left _ hd_pos]
      rw [hdiv_d, hdiv_mp]
    · intro d₁ hd₁ d₂ hd₂ heq
      dsimp only at heq
      have hd₁' := Finset.mem_coe.mp hd₁
      have hd₂' := Finset.mem_coe.mp hd₂
      rw [Finset.mem_filter, Nat.mem_divisors] at hd₁' hd₂'
      calc
        d₁ = M / (M / d₁) := (Nat.div_div_self hd₁'.1.1 hM_pos.ne').symm
        _ = M / (M / d₂) := by rw [heq]
        _ = d₂ := Nat.div_div_self hd₂'.1.1 hM_pos.ne'
  have hterm_k : ∀ k ∈ Finset.Icc 1 K,
      (2 : ℝ) ^ (k * p - 1) * (2 * ((M / k - 1 : ℕ) : ℝ)) ≤
      ((M / k : ℕ) : ℝ) * ((2 : ℝ) ^ p) ^ k := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hkp_pos : 1 ≤ k * p := by nlinarith
    have h2kp : (2 : ℝ) ^ (k * p) = 2 * (2 : ℝ) ^ (k * p - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hkp_pos, pow_succ']
    have hsub_le : ((M / k - 1 : ℕ) : ℝ) ≤ ((M / k : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_le (M / k) 1
    rw [← pow_mul, mul_comm p k]
    nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) (k * p - 1)]
  have hbound_Icc :
      ∑ k ∈ Finset.Icc 1 K, ((M / k : ℕ) : ℝ) * ((2 : ℝ) ^ p) ^ k ≤
      (3 : ℝ) * (p : ℝ) * (2 : ℝ) ^ (M - 3) := by
    by_cases hK1 : K = 1
    · rw [hK1] at hM_le_Kp2 ⊢
      simp only [Finset.Icc_self, Finset.sum_singleton, Nat.div_one, pow_one]
      have hM_le_3p : (M : ℝ) ≤ (3 : ℝ) * (p : ℝ) := by exact_mod_cast hM_le_Kp2
      have hpow_le : (2 : ℝ) ^ p ≤ (2 : ℝ) ^ (M - 3) := by
        have h1p : 1 * p ≤ M - 3 := by simpa [hK1] using hKp_le
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) p]
    · have hK2 : 2 ≤ K := by omega
      have hsplit_K :
          ∑ k ∈ Finset.Icc 1 K, ((M / k : ℕ) : ℝ) * ((2 : ℝ) ^ p) ^ k =
          (∑ k ∈ Finset.Icc 1 (K - 1), ((M / k : ℕ) : ℝ) * ((2 : ℝ) ^ p) ^ k) +
          ((M / K : ℕ) : ℝ) * ((2 : ℝ) ^ p) ^ K := by
        have hIcc : Finset.Icc 1 K = insert K (Finset.Icc 1 (K - 1)) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        rw [hIcc, Finset.sum_insert (by simp; omega), add_comm]
      have hinit_le :
          ∑ k ∈ Finset.Icc 1 (K - 1), ((M / k : ℕ) : ℝ) * ((2 : ℝ) ^ p) ^ k ≤
          (p : ℝ) * (2 : ℝ) ^ (M - 3) := by
        have hterm_init : ∀ k ∈ Finset.Icc 1 (K - 1),
            ((M / k : ℕ) : ℝ) * ((2 : ℝ) ^ p) ^ k ≤
            ((1 / 2 : ℝ) ^ (K - 1 - k + 1)) * ((p : ℝ) * (2 : ℝ) ^ (K * p)) := by
          intro k hk
          rw [Finset.mem_Icc] at hk
          let j := K - 1 - k
          have hkj : k + j + 1 = K := by omega
          have hlin : K + 2 ≤ 4 * k * 2 ^ j := by
            have hj_pow : j + 1 ≤ 2 ^ j := by
              induction j with
              | zero => decide
              | succ j ih =>
                have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
                rw [pow_succ']
                omega
            have h1 : K + 2 = k + (j + 1) + 2 := by omega
            have h2 : k + 2 ^ j + 2 ≤ 4 * k * 2 ^ j := by
              have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
              nlinarith
            omega
          have hM_div : M / k ≤ 4 * p * 2 ^ j := by
            refine Nat.div_le_of_le_mul ?_
            calc
              M ≤ (K + 2) * p := hM_le_Kp2
              _ ≤ (4 * k * 2 ^ j) * p := Nat.mul_le_mul_right p hlin
              _ = k * (4 * p * 2 ^ j) := by ring
          have hpow_j : 4 * 2 ^ j * 2 ^ (j + 1) ≤ 2 ^ ((j + 1) * p) := by
            have h3j : 4 * 2 ^ j * 2 ^ (j + 1) ≤ 2 ^ (3 * (j + 1)) := by
              induction j with
              | zero => decide
              | succ j ih =>
                have hstep :
                    4 * 2 ^ (j + 1) * 2 ^ (j + 1 + 1) = 4 * (4 * 2 ^ j * 2 ^ (j + 1)) := by
                  rw [pow_succ' _ j, pow_succ' _ (j + 1)]
                  ring
                have hpow3 : 2 ^ (3 * (j + 1 + 1)) = 8 * 2 ^ (3 * (j + 1)) := by
                  have : 3 * (j + 1 + 1) = 3 * (j + 1) + 3 := by ring
                  rw [this, pow_add]
                  ring
                rw [hstep, hpow3]
                omega
            exact h3j.trans (Nat.pow_le_pow_right (by omega) (by nlinarith))
          have hM_div_r : ((M / k : ℕ) : ℝ) ≤ (4 : ℝ) * (p : ℝ) * (2 : ℝ) ^ j := by
            exact_mod_cast hM_div
          have hpow_jr : (4 : ℝ) * (2 : ℝ) ^ j * (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ ((j + 1) * p) := by
            exact_mod_cast hpow_j
          have hKp_split : K * p = k * p + (j + 1) * p := by
            calc
              K * p = (k + j + 1) * p := by rw [hkj]
              _ = k * p + (j + 1) * p := by ring
          rw [← pow_mul, mul_comm p k, hKp_split, pow_add]
          have h2j1_pos : (0 : ℝ) < (2 : ℝ) ^ (j + 1) := by positivity
          have hp_nonneg : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
          have h2kp_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ (k * p) := by positivity
          have hdiv_bound :
              (4 : ℝ) * (p : ℝ) * (2 : ℝ) ^ j ≤
              ((1 / 2 : ℝ) ^ (j + 1)) * ((p : ℝ) * (2 : ℝ) ^ ((j + 1) * p)) := by
            rw [one_div, inv_pow, inv_mul_eq_div, le_div_iff₀ h2j1_pos]
            calc
              (4 : ℝ) * (p : ℝ) * (2 : ℝ) ^ j * (2 : ℝ) ^ (j + 1)
                = (p : ℝ) * ((4 : ℝ) * (2 : ℝ) ^ j * (2 : ℝ) ^ (j + 1)) := by ring
              _ ≤ (p : ℝ) * (2 : ℝ) ^ ((j + 1) * p) := by gcongr
          calc
            ((M / k : ℕ) : ℝ) * (2 : ℝ) ^ (k * p)
              ≤ ((4 : ℝ) * (p : ℝ) * (2 : ℝ) ^ j) * (2 : ℝ) ^ (k * p) := by gcongr
            _ ≤ (((1 / 2 : ℝ) ^ (j + 1)) * ((p : ℝ) * (2 : ℝ) ^ ((j + 1) * p))) *
                  (2 : ℝ) ^ (k * p) := by gcongr
            _ = ((1 / 2 : ℝ) ^ (K - 1 - k) * (1 / 2) ^ 1) *
                  ((p : ℝ) * (2 : ℝ) ^ (k * p + (j + 1) * p)) := by
                rw [pow_add]
                dsimp only [j]
                ring
        have hgeom_sum :
            ∑ k ∈ Finset.Icc 1 (K - 1), ((1 / 2 : ℝ) ^ (K - 1 - k + 1)) ≤ 1 := by
          have hbij :
              ∑ k ∈ Finset.Icc 1 (K - 1), ((1 / 2 : ℝ) ^ (K - 1 - k + 1)) =
              ∑ j ∈ Finset.range (K - 1), ((1 / 2 : ℝ) ^ (j + 1)) := by
            refine Finset.sum_bij (fun k _ ↦ K - 1 - k) ?_ ?_ ?_ ?_
            · intro k hk
              rw [Finset.mem_Icc] at hk
              exact Finset.mem_range.mpr (by omega)
            · intro k₁ hk₁ k₂ hk₂ heq
              rw [Finset.mem_Icc] at hk₁ hk₂
              omega
            · intro j hj
              rw [Finset.mem_range] at hj
              refine ⟨K - 1 - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro k _
              rfl
          rw [hbij]
          have hfactor :
              ∑ j ∈ Finset.range (K - 1), ((1 / 2 : ℝ) ^ (j + 1)) =
              (1 / 2 : ℝ) * ∑ j ∈ Finset.range (K - 1), ((1 / 2 : ℝ) ^ j) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [pow_succ']
          rw [hfactor, geom_sum_eq (by norm_num)]
          have hpow_nonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (K - 1) := by positivity
          have hsimp :
              (1 / 2 : ℝ) * (((1 / 2 : ℝ) ^ (K - 1) - 1) / (1 / 2 - 1)) =
              1 - (1 / 2 : ℝ) ^ (K - 1) := by ring
          linarith
        calc
          ∑ k ∈ Finset.Icc 1 (K - 1), ((M / k : ℕ) : ℝ) * ((2 : ℝ) ^ p) ^ k
            ≤ ∑ k ∈ Finset.Icc 1 (K - 1),
                ((1 / 2 : ℝ) ^ (K - 1 - k + 1)) * ((p : ℝ) * (2 : ℝ) ^ (K * p)) :=
              Finset.sum_le_sum hterm_init
          _ = (∑ k ∈ Finset.Icc 1 (K - 1), ((1 / 2 : ℝ) ^ (K - 1 - k + 1))) *
                ((p : ℝ) * (2 : ℝ) ^ (K * p)) := by rw [← Finset.sum_mul]
          _ ≤ 1 * ((p : ℝ) * (2 : ℝ) ^ (K * p)) := by
              gcongr
          _ = (p : ℝ) * (2 : ℝ) ^ (K * p) := one_mul _
          _ ≤ (p : ℝ) * (2 : ℝ) ^ (M - 3) := by
              gcongr
              norm_num
      have hlast_le :
          ((M / K : ℕ) : ℝ) * ((2 : ℝ) ^ p) ^ K ≤ (2 : ℝ) * (p : ℝ) * (2 : ℝ) ^ (M - 3) := by
        have hMK_le : M / K ≤ 2 * p := by
          refine Nat.div_le_of_le_mul ?_
          have hK_lin : K + 2 ≤ 2 * K := by omega
          calc
            M ≤ (K + 2) * p := hM_le_Kp2
            _ ≤ (2 * K) * p := Nat.mul_le_mul_right p hK_lin
            _ = K * (2 * p) := by ring
        have hMK_r : ((M / K : ℕ) : ℝ) ≤ (2 : ℝ) * (p : ℝ) := by exact_mod_cast hMK_le
        rw [← pow_mul, mul_comm p K]
        have hpow_le : (2 : ℝ) ^ (K * p) ≤ (2 : ℝ) ^ (M - 3) :=
          pow_le_pow_right₀ (by norm_num) hKp_le
        nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) (K * p)]
      linarith
  calc
    ∑ d ∈ S, (2 : ℝ) ^ ((M * p) / d - 1) * (2 * ((d - 1 : ℕ) : ℝ))
      = ∑ k ∈ T, (2 : ℝ) ^ (k * p - 1) * (2 * ((M / k - 1 : ℕ) : ℝ)) := hsum_eq
    _ ≤ ∑ k ∈ Finset.Icc 1 K, (2 : ℝ) ^ (k * p - 1) * (2 * ((M / k - 1 : ℕ) : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hT_sub fun _ _ _ ↦ by positivity
    _ ≤ ∑ k ∈ Finset.Icc 1 K, ((M / k : ℕ) : ℝ) * ((2 : ℝ) ^ p) ^ k :=
        Finset.sum_le_sum hterm_k
    _ ≤ (3 : ℝ) * (p : ℝ) * (2 : ℝ) ^ (M - 3) := hbound_Icc

/-- For any prime $p \ne 3$, the Ramanujan sum $c_{3p}(-1)$ equals $1$. -/
theorem ramanujan_sum_three_mul_prime_one {p : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3) :
    (∑ u ∈ (Finset.range (3 * p)).filter (fun u ↦ Nat.Coprime u (3 * p)),
      (vtPrimRoot (3 * p)) ^ (u * (((3 * p) - 1 % (3 * p)) % (3 * p)))) = 1 := by
  have hp_pos := hp.pos
  have h3p_pos : 0 < 3 * p := by omega
  have hcop3p : Nat.Coprime 3 p := Nat.prime_three.coprime_iff_not_dvd.mpr fun h ↦
    hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
  have hprim3 := isPrimitiveRoot_vtPrimRoot (by decide : 3 ≠ 0)
  have hprimp := isPrimitiveRoot_vtPrimRoot hp.ne_zero
  have hprim3p := isPrimitiveRoot_vtPrimRoot h3p_pos.ne'
  have hpow_mod3 : ∀ k : ℕ, (vtPrimRoot 3) ^ (k % 3) = (vtPrimRoot 3) ^ k := by
    intro k
    conv_rhs => rw [← Nat.mod_add_div k 3, pow_add, pow_mul, hprim3.pow_eq_one, one_pow, mul_one]
  have hpow_modp : ∀ k : ℕ, (vtPrimRoot p) ^ (k % p) = (vtPrimRoot p) ^ k := by
    intro k
    conv_rhs => rw [← Nat.mod_add_div k p, pow_add, pow_mul, hprimp.pow_eq_one, one_pow, mul_one]
  have hpow_mod3p : ∀ k : ℕ, (vtPrimRoot (3 * p)) ^ (k % (3 * p)) = (vtPrimRoot (3 * p)) ^ k := by
    intro k
    conv_rhs =>
      rw [← Nat.mod_add_div k (3 * p), pow_add, pow_mul, hprim3p.pow_eq_one, one_pow, mul_one]
  have hexp_p : (vtPrimRoot (3 * p)) ^ p = vtPrimRoot 3 := by
    simp only [vtPrimRoot_def, ← Complex.exp_nat_mul]
    congr 1
    have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    push_cast
    field_simp [hp_ne]
  have hexp_3 : (vtPrimRoot (3 * p)) ^ 3 = vtPrimRoot p := by
    simp only [vtPrimRoot_def, ← Complex.exp_nat_mul]
    congr 1
    have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    push_cast
    field_simp [hp_ne]
  obtain ⟨invp, hinvp⟩ := exists_mul_mod_eq_one hp.two_le hcop3p
  obtain ⟨inv3, hinv3⟩ := exists_mul_mod_eq_one (by decide : 2 ≤ 3) hcop3p.symm
  have : NeZero p := ⟨hp.ne_zero⟩
  have hcrt_iff : ∀ a b : ℕ,
      a % (3 * p) = b % (3 * p) ↔ (a : ZMod 3) = (b : ZMod 3) ∧ (a : ZMod p) = (b : ZMod p) := by
    intro a b
    constructor
    · intro h
      have hmod : a ≡ b [MOD 3 * p] := h
      have h3p := (Nat.modEq_and_modEq_iff_modEq_mul hcop3p).mpr hmod
      refine ⟨?_, ?_⟩
      · rw [← ZMod.natCast_mod a 3, ← ZMod.natCast_mod b 3, h3p.1]
      · rw [← ZMod.natCast_mod a p, ← ZMod.natCast_mod b p, h3p.2]
    · rintro ⟨h3, hp'⟩
      have hm3 : a % 3 = b % 3 := by
        have hv := congrArg ZMod.val h3
        rwa [ZMod.val_natCast, ZMod.val_natCast] at hv
      have hmp : a % p = b % p := by
        have hv := congrArg ZMod.val hp'
        rwa [ZMod.val_natCast, ZMod.val_natCast] at hv
      exact (Nat.modEq_and_modEq_iff_modEq_mul hcop3p).mp ⟨hm3, hmp⟩
  have hz3_zero : (3 : ZMod 3) = 0 := by decide
  have hz3_two : (2 : ZMod 3) = -1 := by decide
  have hzp_zero : (p : ZMod p) = 0 := ZMod.natCast_self p
  have hz_inv3 : (p : ZMod 3) * (inv3 : ZMod 3) = 1 := by
    have hv : ((p * inv3 : ℕ) : ZMod 3) = ((1 : ℕ) : ZMod 3) := by
      rw [← ZMod.natCast_mod (p * inv3) 3, hinv3]
    push_cast at hv
    simpa using hv
  have hz_invp : (3 : ZMod p) * (invp : ZMod p) = 1 := by
    have hv : ((3 * invp : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [← ZMod.natCast_mod (3 * invp) p, hinvp]
    push_cast at hv
    simpa using hv
  have hcast_mod3 : ∀ x : ℕ, ((x % (3 * p) : ℕ) : ZMod 3) = (x : ZMod 3) := by
    intro x
    have hdiv := congrArg (fun n : ℕ ↦ (n : ZMod 3)) (Nat.mod_add_div x (3 * p))
    push_cast at hdiv
    rw [hz3_zero] at hdiv
    linear_combination hdiv
  have hcast_modp : ∀ x : ℕ, ((x % (3 * p) : ℕ) : ZMod p) = (x : ZMod p) := by
    intro x
    have hdiv := congrArg (fun n : ℕ ↦ (n : ZMod p)) (Nat.mod_add_div x (3 * p))
    push_cast at hdiv
    rw [hzp_zero] at hdiv
    linear_combination hdiv
  let f : ℕ × ℕ → ℕ := fun uv ↦ (uv.1 * p + uv.2 * 3) % (3 * p)
  have hf_mod3 : ∀ uv : ℕ × ℕ, ((f uv : ℕ) : ZMod 3) = (uv.1 : ZMod 3) * (p : ZMod 3) := by
    intro uv
    dsimp only [f]
    rw [hcast_mod3]
    push_cast
    rw [hz3_zero]
    ring
  have hf_modp : ∀ uv : ℕ × ℕ, ((f uv : ℕ) : ZMod p) = (uv.2 : ZMod p) * 3 := by
    intro uv
    dsimp only [f]
    rw [hcast_modp]
    push_cast
    rw [hzp_zero]
    ring
  have hprod_eq :
      (∑ u ∈ (Finset.range 3).filter (fun u ↦ Nat.Coprime u 3),
        (vtPrimRoot 3) ^ (u * ((3 - 1 % 3) % 3))) *
      (∑ v ∈ (Finset.range p).filter (fun v ↦ Nat.Coprime v p),
        (vtPrimRoot p) ^ (v * ((p - 1 % p) % p))) =
      ∑ w ∈ (Finset.range (3 * p)).filter (fun w ↦ Nat.Coprime w (3 * p)),
        (vtPrimRoot (3 * p)) ^ (w * (((3 * p) - 1 % (3 * p)) % (3 * p))) := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_bij (fun (uv : ℕ × ℕ) _ ↦ f uv) ?_ ?_ ?_ ?_
    · intro uv huv
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_range, Finset.mem_filter,
        Finset.mem_range] at huv
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.mod_lt _ h3p_pos, ?_⟩
      obtain ⟨inv_u, hinv_u⟩ := exists_mul_mod_eq_one (by decide : 2 ≤ 3) huv.1.2
      obtain ⟨inv_v, hinv_v⟩ := exists_mul_mod_eq_one hp.two_le huv.2.2
      refine coprime_of_mul_mod_eq_one
        (a := (inv3 * inv3 * inv_u) * p + (invp * invp * inv_v) * 3) (inv := f uv) ?_
      rw [← Nat.mod_eq_of_lt (by omega : 1 < 3 * p), hcrt_iff]
      constructor
      · push_cast
        rw [hf_mod3, hz3_zero]
        have hu1 : ((uv.1 * inv_u : ℕ) : ZMod 3) = ((1 : ℕ) : ZMod 3) := by
          rw [← ZMod.natCast_mod, hinv_u]
        push_cast at hu1
        calc
          ((inv3 : ZMod 3) * (inv3 : ZMod 3) * (inv_u : ZMod 3) * (p : ZMod 3) +
              (invp : ZMod 3) * (invp : ZMod 3) * (inv_v : ZMod 3) * 0) *
              ((uv.1 : ZMod 3) * (p : ZMod 3))
            = ((p : ZMod 3) * (inv3 : ZMod 3)) * ((p : ZMod 3) * (inv3 : ZMod 3)) *
                ((uv.1 : ZMod 3) * (inv_u : ZMod 3)) := by ring
          _ = 1 := by rw [hz_inv3, hu1]; ring
      · push_cast
        rw [hf_modp, hzp_zero]
        have hv1 : ((uv.2 * inv_v : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
          rw [← ZMod.natCast_mod, hinv_v]
        push_cast at hv1
        calc
          ((inv3 : ZMod p) * (inv3 : ZMod p) * (inv_u : ZMod p) * 0 +
              (invp : ZMod p) * (invp : ZMod p) * (inv_v : ZMod p) * 3) *
              ((uv.2 : ZMod p) * 3)
            = (3 * (invp : ZMod p)) * (3 * (invp : ZMod p)) *
                ((uv.2 : ZMod p) * (inv_v : ZMod p)) := by ring
          _ = 1 := by rw [hz_invp, hv1]; ring
    · intro uv₁ huv₁ uv₂ huv₂ heq
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_range, Finset.mem_filter,
        Finset.mem_range] at huv₁ huv₂
      have hmod := (hcrt_iff (f uv₁) (f uv₂)).mp (by rw [heq])
      rw [hf_mod3, hf_mod3] at hmod
      have hmodp := (hcrt_iff (f uv₁) (f uv₂)).mp (by rw [heq])
      rw [hf_modp, hf_modp] at hmodp
      have hu_z : (uv₁.1 : ZMod 3) = (uv₂.1 : ZMod 3) := by
        calc
          (uv₁.1 : ZMod 3) = ((uv₁.1 : ZMod 3) * (p : ZMod 3)) * (inv3 : ZMod 3) := by
            rw [mul_assoc, hz_inv3, mul_one]
          _ = ((uv₂.1 : ZMod 3) * (p : ZMod 3)) * (inv3 : ZMod 3) := by rw [hmod.1]
          _ = (uv₂.1 : ZMod 3) := by rw [mul_assoc, hz_inv3, mul_one]
      have hv_z : (uv₁.2 : ZMod p) = (uv₂.2 : ZMod p) := by
        calc
          (uv₁.2 : ZMod p) = ((uv₁.2 : ZMod p) * 3) * (invp : ZMod p) := by
            rw [mul_assoc, hz_invp, mul_one]
          _ = ((uv₂.2 : ZMod p) * 3) * (invp : ZMod p) := by rw [hmodp.2]
          _ = (uv₂.2 : ZMod p) := by rw [mul_assoc, hz_invp, mul_one]
      have hu_eq : uv₁.1 = uv₂.1 := by
        have hv := congrArg ZMod.val hu_z
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt huv₁.1.1,
          Nat.mod_eq_of_lt huv₂.1.1] at hv
        exact hv
      have hv_eq : uv₁.2 = uv₂.2 := by
        have hv := congrArg ZMod.val hv_z
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt huv₁.2.1,
          Nat.mod_eq_of_lt huv₂.2.1] at hv
        exact hv
      exact Prod.ext hu_eq hv_eq
    · intro w hw
      rw [Finset.mem_filter, Finset.mem_range] at hw
      refine ⟨((w * inv3) % 3, (w * invp) % p), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by decide : 0 < 3)), ?_⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.mod_lt _ hp.pos), ?_⟩⟩, ?_⟩
      · obtain ⟨inv_w, hinv_w⟩ := exists_mul_mod_eq_one (by omega : 2 ≤ 3 * p) hw.2
        refine coprime_of_mul_mod_eq_one (a := p * inv_w) (inv := (w * inv3) % 3) ?_
        have h1 : (p * inv_w * (w * inv3 % 3)) % 3 = ((w * inv_w) * (p * inv3)) % 3 := by
          have hz : ((p * inv_w * (w * inv3 % 3) : ℕ) : ZMod 3) =
              ((w * inv_w * (p * inv3) : ℕ) : ZMod 3) := by
            push_cast
            rw [ZMod.natCast_mod]
            push_cast
            ring
          have hv := congrArg ZMod.val hz
          rwa [ZMod.val_natCast, ZMod.val_natCast] at hv
        rw [h1]
        have hinv_mod : w * inv_w ≡ 1 [MOD 3 * p] := by
          rw [Nat.ModEq, hinv_w, Nat.mod_eq_of_lt (by omega : 1 < 3 * p)]
        have h3p := (Nat.modEq_and_modEq_iff_modEq_mul hcop3p).mpr hinv_mod
        rw [Nat.mul_mod, h3p.1, hinv3]
      · obtain ⟨inv_w, hinv_w⟩ := exists_mul_mod_eq_one (by omega : 2 ≤ 3 * p) hw.2
        refine coprime_of_mul_mod_eq_one (a := 3 * inv_w) (inv := (w * invp) % p) ?_
        have h1 : (3 * inv_w * (w * invp % p)) % p = ((w * inv_w) * (3 * invp)) % p := by
          have hz : ((3 * inv_w * (w * invp % p) : ℕ) : ZMod p) =
              ((w * inv_w * (3 * invp) : ℕ) : ZMod p) := by
            push_cast
            rw [ZMod.natCast_mod]
            push_cast
            ring
          have hv := congrArg ZMod.val hz
          rwa [ZMod.val_natCast, ZMod.val_natCast] at hv
        rw [h1]
        have hinv_mod : w * inv_w ≡ 1 [MOD 3 * p] := by
          rw [Nat.ModEq, hinv_w, Nat.mod_eq_of_lt (by omega : 1 < 3 * p)]
        have h3p := (Nat.modEq_and_modEq_iff_modEq_mul hcop3p).mpr hinv_mod
        rw [Nat.mul_mod, h3p.2, hinvp, Nat.mod_eq_of_lt hp.one_lt, one_mul,
          Nat.mod_eq_of_lt hp.one_lt]
      · conv_rhs => rw [← Nat.mod_eq_of_lt hw.1]
        rw [hcrt_iff]
        refine ⟨?_, ?_⟩
        · push_cast
          rw [hz3_zero, ZMod.natCast_mod]
          push_cast
          calc
            (w : ZMod 3) * (inv3 : ZMod 3) * (p : ZMod 3) +
                ((w * invp % p : ℕ) : ZMod 3) * 0
              = (w : ZMod 3) * ((p : ZMod 3) * (inv3 : ZMod 3)) := by ring
            _ = (w : ZMod 3) := by rw [hz_inv3, mul_one]
        · push_cast
          rw [hzp_zero, ZMod.natCast_mod]
          push_cast
          calc
            ((w * inv3 % 3 : ℕ) : ZMod p) * 0 +
                (w : ZMod p) * (invp : ZMod p) * 3
              = (w : ZMod p) * (3 * (invp : ZMod p)) := by ring
            _ = (w : ZMod p) := by rw [hz_invp, mul_one]
    · intro uv _
      have h1_3p : ((3 * p) - 1 % (3 * p)) % (3 * p) = 3 * p - 1 := by
        have h3p_gt1 : 1 < 3 * p := by omega
        have h3p_lt : 3 * p - 1 < 3 * p := by omega
        rw [Nat.mod_eq_of_lt h3p_gt1, Nat.mod_eq_of_lt h3p_lt]
      have h1_3 : (3 - 1 % 3) % 3 = 2 := by decide
      have h1_p : (p - 1 % p) % p = p - 1 := by
        have h1 : 1 % p = 1 := Nat.mod_eq_of_lt hp.one_lt
        have hlt : p - 1 < p := Nat.sub_lt hp.pos zero_lt_one
        rw [h1, Nat.mod_eq_of_lt hlt]
      have h3p_ge1 : 1 ≤ 3 * p := by omega
      have hp_ge1 : 1 ≤ p := hp.one_lt.le
      rw [h1_3p, h1_3, h1_p, ← hexp_p, ← hexp_3, ← pow_mul, ← pow_mul, ← pow_add,
        ← hpow_mod3p (p * (uv.1 * 2) + 3 * (uv.2 * (p - 1))),
        ← hpow_mod3p (f uv * (3 * p - 1))]
      congr 1
      rw [hcrt_iff]
      constructor
      · push_cast
        rw [hf_mod3, Nat.cast_sub h3p_ge1]
        push_cast
        rw [hz3_zero, hz3_two]
        ring
      · push_cast
        rw [hf_modp, Nat.cast_sub hp_ge1, Nat.cast_sub h3p_ge1]
        push_cast
        rw [hzp_zero]
        ring
  rw [← hprod_eq, ramanujan_sum_prime_one Nat.prime_three, ramanujan_sum_prime_one hp]
  ring

end Papers.arxiv_1906_07887

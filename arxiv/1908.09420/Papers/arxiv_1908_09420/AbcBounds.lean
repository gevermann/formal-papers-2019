module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sean Bibby, Pieter Vyncke, Joshua Zelinsky, "On the third largest prime divisor of an odd perfect
number", arXiv:1908.09420 (v3), https://arxiv.org/abs/1908.09420. Original paper copyright (c)
2019 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1908_09420.EasyAbcBounds

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_1908_09420.SigmaPairs
import TauCeti.NumberTheory.ArithmeticFunction.Sigma.Basic

/-!
# Upper Bounds on the Product of the Three Largest Prime Factors (`arXiv:1908.09420`)

Completes Section 2 (*Bounding $abc$*) of Sean Bibby, Pieter Vyncke, and Joshua Zelinsky,
*On the third largest prime divisor of an odd perfect number* (`arXiv:1908.09420v3`,
`main.tex`, lines 246–525), building on `Papers/arxiv_1908_09420/EasyAbcBounds.lean` (which is
publicly re-exported here).

For an odd perfect number $N$ with three largest prime factors $a < b < c$, we prove the
case propositions for $(a^2, b^2, c^2)$, $(a^2, b, c^2)$, and $(a^2, b^2, c)$ and assemble
the main bound $a b c < (2 N)^{3/5}$. The proofs rely on standard Lean axioms together with the
allowlisted Nielsen prime-factor bound `Nat.nielsenOddPerfectPrimeFactorBound` (via
`Nat.ten_le_card_primeFactors_of_odd_perfect`).

## Main declarations

- `Papers.arxiv_1908_09420.abc_lt_of_sq_exact_all`
- `Papers.arxiv_1908_09420.abc_lt_of_sq_one_sq`
- `Papers.arxiv_1908_09420.abc_lt_of_sq_sq_one`
- `Papers.arxiv_1908_09420.abc_lt_two_mul_rpow_three_fifths`

Together with the declarations re-exported from `Papers/arxiv_1908_09420/EasyAbcBounds.lean`:
- `Papers.arxiv_1908_09420.abc_le_easy_bound_of_cube_sq_mul_le`
- `Papers.arxiv_1908_09420.abc_lt_easy_bound`
- `Papers.arxiv_1908_09420.abc_lt_of_fourth_pow_dvd`
- `Papers.arxiv_1908_09420.abc_lt_sqrt_of_sq_dvd_all`
- `Papers.arxiv_1908_09420.abc_lt_sqrt_of_one_sq_sq`

## Source correspondence

- `main.tex`, Section 2:
  - Proposition 17 (lines 334–406): `abc_lt_of_sq_exact_all`.
  - Proposition 19 (lines 417–463): `abc_lt_of_sq_one_sq`.
  - Proposition 20 (lines 467–525): `abc_lt_of_sq_sq_one`.
  - Theorem 14 (lines 294–295): `abc_lt_two_mul_rpow_three_fifths`.
-/

public section

namespace Papers.arxiv_1908_09420

open Finset Nat TauCeti.Nat
open scoped ArithmeticFunction.sigma TauCeti.ExactDivisor

section SqExactAllAndSqOneSq

private lemma sigma_one_prime_sq_gt {p : ℕ} (hp : p.Prime) : p ^ 2 < σ 1 (p ^ 2) := by
  rw [sigma_one_prime_sq_eq hp]; have := hp.two_le; nlinarith

private lemma sigma_one_prime_gt {p : ℕ} (hp : p.Prime) : p < σ 1 p := by
  rw [sigma_one_prime_eq hp]; omega

private lemma factorization_sigma_one_self {p : ℕ} (hp : p.Prime) :
    (σ 1 p).factorization p = 0 := by
  simpa only [pow_one] using factorization_sigma_one_pow_self hp 1

/-- Proposition 17 (`main.tex` lines 334–406): if $a^2 \parallel N$, $b^2 \parallel N$, and
$c^2 \parallel N$, then $a b c < 2^{1/3} 3^{1/18} N^{17/36}$. -/
theorem abc_lt_of_sq_exact_all {n : ℕ} (hp : n.Perfect) (ho : Odd n)
    (ha_ex : IsExactDivisor (thirdGreatestPrimeFactor n ^ 2) n)
    (hb_ex : IsExactDivisor (n.secondGreatestPrimeFactor ^ 2) n)
    (hc_ex : IsExactDivisor (n.greatestPrimeFactor ^ 2) n) :
    (thirdGreatestPrimeFactor n * n.secondGreatestPrimeFactor * n.greatestPrimeFactor : ℝ) <
      (2 : ℝ) ^ ((1 : ℝ) / 3) * (3 : ℝ) ^ ((1 : ℝ) / 18) * (n : ℝ) ^ ((17 : ℝ) / 36) := by
  obtain ⟨ha_mem, hb_mem, hc_mem, ha, hb, hc, ha_odd, hb_odd, hc_odd, _, hab, hbc,
    hcop_ab, hcop_ac, hcop_bc⟩ := top_three_primes_of_odd_perfect hp ho
  have ha_gt3 : 3 < thirdGreatestPrimeFactor n :=
    three_lt_thirdGreatestPrimeFactor_of_odd_perfect hp ho
  have hc3 : n.greatestPrimeFactor ^ 3 < 3 * n := hp.greatestPrimeFactor_cube_lt_three_mul ho
  set a := thirdGreatestPrimeFactor n
  set b := n.secondGreatestPrimeFactor
  set c := n.greatestPrimeFactor
  have ⟨ha0, hb0, hc0, hn0⟩ : 0 < a ∧ 0 < b ∧ 0 < c ∧ n ≠ 0 := ⟨ha.pos, hb.pos, hc.pos, hp.2.ne'⟩
  have h945 : 945 ≤ n :=
    nine_hundred_forty_five_le_of_odd_of_two_le_abundancyIndex ho hp.abundancyIndex_eq_two.ge
  have hfac_a : n.factorization a = 2 :=
    (isExactDivisor_prime_pow_iff_factorization_eq ha (by decide) hn0).mp ha_ex
  have hfac_b : n.factorization b = 2 :=
    (isExactDivisor_prime_pow_iff_factorization_eq hb (by decide) hn0).mp hb_ex
  have hfac_c : n.factorization c = 2 :=
    (isExactDivisor_prime_pow_iff_factorization_eq hc (by decide) hn0).mp hc_ex
  have ha322 : a ^ 3 * b ^ 2 * c ^ 2 < 2 * n := by
    have hm : 2 * (a ^ 3 * b ^ 2 * c ^ 2) < 3 * n :=
      top_three_exact_mul_lt_three_halves (ea := 2) (eb := 2) (ec := 2) hp ho
        (by decide) (by decide) (by decide) ha_ex hb_ex hc_ex
    omega
  have hnc2_b : ¬ c ^ 2 ∣ σ 1 (b ^ 2) := by
    rw [sq]; exact not_mul_dvd_sigma_one_sq_of_lt_of_le hb hb_odd hc hc_odd hbc le_rfl
  have hsig_a0 : σ 1 (a ^ 2) ≠ 0 := (ArithmeticFunction.sigma_pos 1 _ (by positivity)).ne'
  have hsig_b0 : σ 1 (b ^ 2) ≠ 0 := (ArithmeticFunction.sigma_pos 1 _ (by positivity)).ne'
  have hsig_c0 : σ 1 (c ^ 2) ≠ 0 := (ArithmeticFunction.sigma_pos 1 _ (by positivity)).ne'
  have hpow36 : (a * b * c) ^ 36 < 2 ^ 12 * 3 ^ 2 * n ^ 17 := by
    by_cases hcb : c ∣ σ 1 (b ^ 2)
    · have hex_bc : IsExactDivisor (b ^ 2 * c ^ 2) n := hb_ex.mul hc_ex (hcop_bc.pow 2 2)
      have hsig_bc : σ 1 (b ^ 2 * c ^ 2) = σ 1 (b ^ 2) * σ 1 (c ^ 2) :=
        (hcop_bc.pow 2 2).sigma_one_mul
      have hodd_bc : Odd (σ 1 (b ^ 2 * c ^ 2)) := by
        rw [hsig_bc]
        exact (odd_sigma_one_prime_sq hb hb_odd).mul (odd_sigma_one_prime_sq hc hc_odd)
      by_cases hbc_dvd : b ∣ σ 1 (c ^ 2)
      · have hpair_bc : IsSigmaPair 2 2 b c := (isSigmaPair_iff 2 2 b c).mpr ⟨hb, hc, hcb, hbc_dvd⟩
        have hnb2_c : ¬ b ^ 2 ∣ σ 1 (c ^ 2) := fun hd ↦ by
          rw [sigma_one_prime_sq_eq hc] at hd
          rw [sigma_one_prime_sq_eq hb] at hcb
          exact not_sq_dvd_sigma_two_two hb hc hd hcb
        have hex_abc : IsExactDivisor (a ^ 2 * b ^ 2 * c ^ 2) n :=
          isExactDivisor_three_top_primes hp ho ha_ex hb_ex hc_ex
        have hsig_abc : σ 1 (a ^ 2 * b ^ 2 * c ^ 2) =
            σ 1 (a ^ 2) * σ 1 (b ^ 2) * σ 1 (c ^ 2) := by
          have hcop2 : (a ^ 2 * b ^ 2).Coprime (c ^ 2) :=
            Nat.coprime_mul_iff_left.mpr ⟨hcop_ac.pow 2 2, hcop_bc.pow 2 2⟩
          rw [hcop2.sigma_one_mul, (hcop_ab.pow 2 2).sigma_one_mul]
        by_cases hac_dvd : a ∣ σ 1 (c ^ 2)
        · have hnca : ¬ c ∣ σ 1 (a ^ 2) := fun hd ↦ by
            have hpair_ac : IsSigmaPair 2 2 a c :=
              (isSigmaPair_iff 2 2 a c).mpr ⟨ha, hc, hd, hac_dvd⟩
            rcases linked_sigma_two_two_pairs (by omega : a ≠ b) hpair_ac hpair_bc.symm with
              ⟨h3, _, _⟩ | ⟨_, _, h3⟩ <;> omega
          have hvc_lt : (σ 1 (a ^ 2 * b ^ 2 * c ^ 2)).factorization c < n.factorization c := by
            rw [hsig_abc, factorization_mul (mul_ne_zero hsig_a0 hsig_b0) hsig_c0,
              factorization_mul hsig_a0 hsig_b0, Finsupp.add_apply, Finsupp.add_apply,
              factorization_eq_zero_of_not_dvd hnca, factorization_sigma_one_pow_self hc 2, hfac_c]
            have := factorization_le_one_of_not_sq_dvd hc hsig_b0 hnc2_b; omega
          have h223 : a ^ 2 * b ^ 2 * c ^ 3 < 2 * n := by
            have hm := two_mul_prime_mul_lt_three_mul_of_factorization_lt hp ho hex_abc
              hc_mem hvc_lt
            have heq : c * (a ^ 2 * b ^ 2 * c ^ 2) = a ^ 2 * b ^ 2 * c ^ 3 := by ring
            rw [heq] at hm; omega
          have h7 : (a * b * c) ^ 7 < (2 * n) ^ 3 := by
            have hab_lt_c2 : a * b < c ^ 2 := by nlinarith
            calc (a * b * c) ^ 7 = (a * b) * (a ^ 6 * b ^ 6 * c ^ 7) := by ring
              _ < c ^ 2 * (a ^ 6 * b ^ 6 * c ^ 7) :=
                  Nat.mul_lt_mul_of_pos_right hab_lt_c2 (by positivity)
              _ = (a ^ 2 * b ^ 2 * c ^ 3) ^ 3 := by ring
              _ < (2 * n) ^ 3 := Nat.pow_lt_pow_left h223 (by decide)
          refine lt_of_pow_lt_pow_left₀ 7 (Nat.zero_le _) ?_
          have hnum : 2 ^ 24 < 3 ^ 14 * n ^ 11 := by
            calc 2 ^ 24 < 3 ^ 14 * 945 ^ 11 := by norm_num
              _ ≤ 3 ^ 14 * n ^ 11 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h945 11)
          calc ((a * b * c) ^ 36) ^ 7 = ((a * b * c) ^ 7) ^ 36 := by ring
            _ < ((2 * n) ^ 3) ^ 36 := Nat.pow_lt_pow_left h7 (by decide)
            _ = 2 ^ 24 * (2 ^ 84 * n ^ 108) := by ring
            _ < (3 ^ 14 * n ^ 11) * (2 ^ 84 * n ^ 108) :=
                Nat.mul_lt_mul_of_pos_right hnum (by positivity)
            _ = (2 ^ 12 * 3 ^ 2 * n ^ 17) ^ 7 := by ring
        · by_cases hab_dvd : a ∣ σ 1 (b ^ 2)
          · have hnba : ¬ b ∣ σ 1 (a ^ 2) := fun hd ↦ by
              have hpair_ab : IsSigmaPair 2 2 a b :=
                (isSigmaPair_iff 2 2 a b).mpr ⟨ha, hb, hd, hab_dvd⟩
              rcases linked_sigma_two_two_pairs (by omega : a ≠ c) hpair_ab hpair_bc with
                ⟨h3, _, _⟩ | ⟨_, _, h3⟩ <;> omega
            have hvb_lt : (σ 1 (a ^ 2 * b ^ 2 * c ^ 2)).factorization b < n.factorization b := by
              rw [hsig_abc, factorization_mul (mul_ne_zero hsig_a0 hsig_b0) hsig_c0,
                factorization_mul hsig_a0 hsig_b0, Finsupp.add_apply, Finsupp.add_apply,
                factorization_eq_zero_of_not_dvd hnba, factorization_sigma_one_pow_self hb 2,
                hfac_b]
              have := factorization_le_one_of_not_sq_dvd hb hsig_c0 hnb2_c; omega
            have h232 : 2 * (a ^ 2 * b ^ 3 * c ^ 2) < 3 * n := by
              have hm := two_mul_prime_mul_lt_three_mul_of_factorization_lt hp ho hex_abc
                hb_mem hvb_lt
              have heq : b * (a ^ 2 * b ^ 2 * c ^ 2) = a ^ 2 * b ^ 3 * c ^ 2 := by ring
              rwa [heq] at hm
            have h15 : 2 ^ 6 * (a * b * c) ^ 15 < 3 ^ 7 * n ^ 7 := by
              have ha3_lt_b3 : a ^ 3 < b ^ 3 := Nat.pow_lt_pow_left hab (by decide)
              calc 2 ^ 6 * (a * b * c) ^ 15
                  = a ^ 3 * (2 ^ 6 * a ^ 12 * b ^ 15 * c ^ 15) := by ring
                _ < b ^ 3 * (2 ^ 6 * a ^ 12 * b ^ 15 * c ^ 15) :=
                    Nat.mul_lt_mul_of_pos_right ha3_lt_b3 (by positivity)
                _ = (2 * (a ^ 2 * b ^ 3 * c ^ 2)) ^ 6 * c ^ 3 := by ring
                _ < (3 * n) ^ 6 * (3 * n) :=
                    Nat.mul_lt_mul'' (Nat.pow_lt_pow_left h232 (by decide)) hc3
                _ = 3 ^ 7 * n ^ 7 := by ring
            refine lt_of_pow_lt_pow_left₀ 5 (Nat.zero_le _)
              (Nat.lt_of_mul_lt_mul_left (a := 2 ^ 72) ?_)
            have hnum : 3 ^ 74 < 2 ^ 132 := by norm_num
            calc 2 ^ 72 * ((a * b * c) ^ 36) ^ 5 = (2 ^ 6 * (a * b * c) ^ 15) ^ 12 := by ring
              _ < (3 ^ 7 * n ^ 7) ^ 12 := Nat.pow_lt_pow_left h15 (by decide)
              _ = 3 ^ 74 * (3 ^ 10 * n ^ 84) := by ring
              _ < 2 ^ 132 * (3 ^ 10 * n ^ 84) := Nat.mul_lt_mul_of_pos_right hnum (by positivity)
              _ ≤ 2 ^ 132 * (3 ^ 10 * n ^ 84) * n := Nat.le_mul_of_pos_right _ hp.2
              _ = 2 ^ 72 * (2 ^ 12 * 3 ^ 2 * n ^ 17) ^ 5 := by ring
          · have hdvd := prod_three_pow_mul_sigma_dvd hp hex_bc hodd_bc ha ha_odd hb hb_odd
              hc hc_odd hab.ne (hab.trans hbc).ne hbc.ne (ex := 2) (ey := 1) (ez := 1)
              (by rw [hsig_bc, factorization_mul hsig_b0 hsig_c0, Finsupp.add_apply,
                    factorization_eq_zero_of_not_dvd hab_dvd,
                    factorization_eq_zero_of_not_dvd hac_dvd, hfac_a]; omega)
              (by rw [hsig_bc, factorization_mul hsig_b0 hsig_c0, Finsupp.add_apply,
                    factorization_sigma_one_pow_self hb 2, hfac_b]
                  have := factorization_le_one_of_not_sq_dvd hb hsig_c0 hnb2_c; omega)
              (by rw [hsig_bc, factorization_mul hsig_b0 hsig_c0, Finsupp.add_apply,
                    factorization_sigma_one_pow_self hc 2, hfac_c]
                  have := factorization_le_one_of_not_sq_dvd hc hsig_b0 hnc2_b; omega)
            rw [pow_one, pow_one, hsig_bc] at hdvd
            have h233 : a ^ 2 * b ^ 3 * c ^ 3 < n := by
              have h1 := Nat.mul_lt_mul'' (sigma_one_prime_sq_gt hb) (sigma_one_prime_sq_gt hc)
              calc a ^ 2 * b ^ 3 * c ^ 3 = (a ^ 2 * b * c) * (b ^ 2 * c ^ 2) := by ring
                _ < (a ^ 2 * b * c) * (σ 1 (b ^ 2) * σ 1 (c ^ 2)) :=
                    Nat.mul_lt_mul_of_pos_left h1 (by positivity)
                _ ≤ n := Nat.le_of_dvd hp.2 hdvd
            have h8 : (a * b * c) ^ 8 < n ^ 3 := by
              have ha2_lt_bc : a ^ 2 < b * c := by nlinarith
              calc (a * b * c) ^ 8 = a ^ 2 * (a ^ 6 * b ^ 8 * c ^ 8) := by ring
                _ < (b * c) * (a ^ 6 * b ^ 8 * c ^ 8) :=
                    Nat.mul_lt_mul_of_pos_right ha2_lt_bc (by positivity)
                _ = (a ^ 2 * b ^ 3 * c ^ 3) ^ 3 := by ring
                _ < n ^ 3 := Nat.pow_lt_pow_left h233 (by decide)
            refine lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) ?_
            have hn27 : n ^ 27 < (2 ^ 12 * 3 ^ 2) ^ 2 * n ^ 34 := by
              calc n ^ 27 = 1 * n ^ 27 := (one_mul _).symm
                _ < (2 ^ 12 * 3 ^ 2) ^ 2 * n ^ 27 :=
                    Nat.mul_lt_mul_of_pos_right (by norm_num) (pow_pos hp.2 27)
                _ ≤ (2 ^ 12 * 3 ^ 2) ^ 2 * n ^ 34 :=
                    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.2 (by decide))
            calc ((a * b * c) ^ 36) ^ 2 = ((a * b * c) ^ 8) ^ 9 := by ring
              _ < (n ^ 3) ^ 9 := Nat.pow_lt_pow_left h8 (by decide)
              _ = n ^ 27 := by ring
              _ < (2 ^ 12 * 3 ^ 2) ^ 2 * n ^ 34 := hn27
              _ = (2 ^ 12 * 3 ^ 2 * n ^ 17) ^ 2 := by ring
      · have hdvd := prod_two_pow_mul_sigma_dvd hp hex_bc hodd_bc hb hb_odd hc hc_odd hbc.ne
          (ex := 2) (ey := 1)
          (by rw [hsig_bc, factorization_mul hsig_b0 hsig_c0, Finsupp.add_apply,
                factorization_sigma_one_pow_self hb 2,
                factorization_eq_zero_of_not_dvd hbc_dvd, hfac_b]; omega)
          (by rw [hsig_bc, factorization_mul hsig_b0 hsig_c0, Finsupp.add_apply,
                factorization_sigma_one_pow_self hc 2, hfac_c]
              have := factorization_le_one_of_not_sq_dvd hc hsig_b0 hnc2_b; omega)
        rw [pow_one, hsig_bc] at hdvd
        have h33 : b ^ 3 * c ^ 3 < n := by
          have h1 := Nat.mul_lt_mul'' (sigma_one_prime_sq_gt hb) (sigma_one_prime_sq_gt hc)
          calc b ^ 3 * c ^ 3 ≤ b ^ 4 * c ^ 3 :=
                Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hb.pos (by decide))
            _ = (b ^ 2 * c) * (b ^ 2 * c ^ 2) := by ring
            _ < (b ^ 2 * c) * (σ 1 (b ^ 2) * σ 1 (c ^ 2)) :=
                Nat.mul_lt_mul_of_pos_left h1 (by positivity)
            _ ≤ n := Nat.le_of_dvd hp.2 hdvd
        have h9 : (a * b * c) ^ 9 < (2 * n) ^ 3 * n := by
          calc (a * b * c) ^ 9 = (a ^ 3 * b ^ 2 * c ^ 2) ^ 3 * (b ^ 3 * c ^ 3) := by ring
            _ < (2 * n) ^ 3 * n := Nat.mul_lt_mul'' (Nat.pow_lt_pow_left ha322 (by decide)) h33
        calc (a * b * c) ^ 36 = ((a * b * c) ^ 9) ^ 4 := by ring
          _ < ((2 * n) ^ 3 * n) ^ 4 := Nat.pow_lt_pow_left h9 (by decide)
          _ = 2 ^ 12 * 1 * n ^ 16 := by ring
          _ < 2 ^ 12 * 3 ^ 2 * n ^ 16 :=
              Nat.mul_lt_mul_of_pos_right (by norm_num) (pow_pos hp.2 16)
          _ ≤ 2 ^ 12 * 3 ^ 2 * n ^ 17 :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.2 (by decide))
    · have hdvd := prod_two_pow_mul_sigma_dvd hp hb_ex (odd_sigma_one_prime_sq hb hb_odd)
        hb hb_odd hc hc_odd hbc.ne (ex := 2) (ey := 2)
        (by rw [factorization_sigma_one_pow_self hb 2, hfac_b])
        (by rw [factorization_eq_zero_of_not_dvd hcb, hfac_c])
      have h42 : b ^ 4 * c ^ 2 < n := by
        calc b ^ 4 * c ^ 2 = (b ^ 2 * c ^ 2) * b ^ 2 := by ring
          _ < (b ^ 2 * c ^ 2) * σ 1 (b ^ 2) :=
              Nat.mul_lt_mul_of_pos_left (sigma_one_prime_sq_gt hb) (by positivity)
          _ ≤ n := Nat.le_of_dvd hp.2 hdvd
      calc (a * b * c) ^ 36
          = (c ^ 3) ^ 2 * (a ^ 3 * b ^ 2 * c ^ 2) ^ 12 * (b ^ 4 * c ^ 2) ^ 3 := by ring
        _ < (3 * n) ^ 2 * (2 * n) ^ 12 * n ^ 3 :=
            Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.pow_lt_pow_left hc3 (by decide))
              (Nat.pow_lt_pow_left ha322 (by decide))) (Nat.pow_lt_pow_left h42 (by decide))
        _ = 2 ^ 12 * 3 ^ 2 * n ^ 17 := by ring
  have hreal := cast_lt_rpow_three (X := a * b * c) (C₁ := 2) (a₁ := 12) (C₂ := 3) (a₂ := 2)
    (N := n) (p := 17) (q := 36) (by decide) hpow36
  have he1 : ((12 : ℕ) : ℝ) / ((36 : ℕ) : ℝ) = (1 : ℝ) / 3 := by norm_num
  have he2 : ((2 : ℕ) : ℝ) / ((36 : ℕ) : ℝ) = (1 : ℝ) / 18 := by norm_num
  have he3 : ((17 : ℕ) : ℝ) / ((36 : ℕ) : ℝ) = (17 : ℝ) / 36 := by norm_num
  rw [he1, he2, he3] at hreal
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using hreal

/-- Proposition 19 (`main.tex` lines 417–463): if $a^2 \parallel N$, $b \parallel N$, and
$c^2 \parallel N$, then $a b c < 2 N^{11/20}$. -/
theorem abc_lt_of_sq_one_sq {n : ℕ} (hp : n.Perfect) (ho : Odd n)
    (ha_ex : IsExactDivisor (thirdGreatestPrimeFactor n ^ 2) n)
    (hb_ex : IsExactDivisor n.secondGreatestPrimeFactor n)
    (hc_ex : IsExactDivisor (n.greatestPrimeFactor ^ 2) n) :
    (thirdGreatestPrimeFactor n * n.secondGreatestPrimeFactor * n.greatestPrimeFactor : ℝ) <
      2 * (n : ℝ) ^ ((11 : ℝ) / 20) := by
  obtain ⟨_, _, _, ha, hb, hc, ha_odd, hb_odd, hc_odd, _, hab, hbc,
    hcop_ab, hcop_ac, hcop_bc⟩ := top_three_primes_of_odd_perfect hp ho
  have ha_gt3 : 3 < thirdGreatestPrimeFactor n :=
    three_lt_thirdGreatestPrimeFactor_of_odd_perfect hp ho
  have hb4 : n.secondGreatestPrimeFactor % 4 = 1 :=
    isExactDivisor_prime_mod_four_of_odd_perfect hp ho hb hb_ex
  set a := thirdGreatestPrimeFactor n
  set b := n.secondGreatestPrimeFactor
  set c := n.greatestPrimeFactor
  have ⟨ha0, hb0, hc0, hn0⟩ : 0 < a ∧ 0 < b ∧ 0 < c ∧ n ≠ 0 := ⟨ha.pos, hb.pos, hc.pos, hp.2.ne'⟩
  have hfac_a : n.factorization a = 2 :=
    (isExactDivisor_prime_pow_iff_factorization_eq ha (by decide) hn0).mp ha_ex
  have hfac_b : n.factorization b = 1 :=
    (isExactDivisor_prime_pow_iff_factorization_eq (k := 1) hb (by decide) hn0).mp
      (by simpa only [pow_one] using hb_ex)
  have hfac_c : n.factorization c = 2 :=
    (isExactDivisor_prime_pow_iff_factorization_eq hc (by decide) hn0).mp hc_ex
  have hnc_b : ¬ c ∣ σ 1 b := not_dvd_sigma_one_of_lt hb hb_odd hc hc_odd hbc
  have hsig_a0 : σ 1 (a ^ 2) ≠ 0 := (ArithmeticFunction.sigma_pos 1 _ (by positivity)).ne'
  have hsig_b0 : σ 1 b ≠ 0 := (ArithmeticFunction.sigma_pos 1 _ hb0.ne').ne'
  have hsig_c0 : σ 1 (c ^ 2) ≠ 0 := (ArithmeticFunction.sigma_pos 1 _ (by positivity)).ne'
  have hsq_lt : (a * b * c) ^ 2 < 2 * n := by
    have hex_ab : IsExactDivisor (a ^ 2 * b) n := ha_ex.mul hb_ex (hcop_ab.pow_left 2)
    have hsig_ab : σ 1 (a ^ 2 * b) = σ 1 (a ^ 2) * σ 1 b := (hcop_ab.pow_left 2).sigma_one_mul
    by_cases ha2b : a ^ 2 ∣ σ 1 b
    · have h2a2 : 2 * a ^ 2 ≤ b + 1 := by
        rw [sigma_one_prime_eq hb] at ha2b
        obtain ⟨k, hk⟩ := ha2b
        have hk_even : Even k :=
          (Nat.even_mul.mp (hk ▸ hb_odd.add_one)).resolve_left
            (Nat.not_even_iff_odd.mpr ha_odd.pow)
        have hk0 : k ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hk; omega
        have hk2 : 2 ≤ k := by rcases hk_even with ⟨m, rfl⟩; omega
        calc 2 * a ^ 2 ≤ k * a ^ 2 := Nat.mul_le_mul_right _ hk2
          _ = b + 1 := by linarith
      have hnb_a : ¬ b ∣ σ 1 (a ^ 2) := fun hd ↦ by
        rw [sigma_one_prime_sq_eq ha] at hd
        have := Nat.le_of_dvd (by positivity) hd; nlinarith
      have hnc_a : ¬ c ∣ σ 1 (a ^ 2) := fun hd ↦ by
        rw [sigma_one_prime_sq_eq ha] at hd
        have := Nat.le_of_dvd (by positivity) hd; nlinarith
      have hdvd := prod_two_pow_mul_sigma_dvd_two_mul hp hex_ab hb hc hbc.ne (ex := 1) (ey := 2)
        (by rw [hsig_ab, factorization_mul hsig_a0 hsig_b0, Finsupp.add_apply,
              factorization_eq_zero_of_not_dvd hnb_a, factorization_sigma_one_self hb, hfac_b]
            omega)
        (by rw [hsig_ab, factorization_mul hsig_a0 hsig_b0, Finsupp.add_apply,
              factorization_eq_zero_of_not_dvd hnc_a, factorization_eq_zero_of_not_dvd hnc_b,
              hfac_c]; omega)
      rw [pow_one, hsig_ab] at hdvd
      have h1 := Nat.mul_lt_mul'' (sigma_one_prime_sq_gt ha) (sigma_one_prime_gt hb)
      calc (a * b * c) ^ 2 = (b * c ^ 2) * (a ^ 2 * b) := by ring
        _ < (b * c ^ 2) * (σ 1 (a ^ 2) * σ 1 b) := Nat.mul_lt_mul_of_pos_left h1 (by positivity)
        _ ≤ 2 * n := Nat.le_of_dvd (by omega) hdvd
    · by_cases hab_dvd : a ∣ σ 1 b
      · have hnb_a : ¬ b ∣ σ 1 (a ^ 2) := fun hd ↦ by
          rw [sigma_one_prime_sq_eq ha] at hd
          rw [sigma_one_prime_eq hb] at hab_dvd
          rcases odd_dvd_add_one_and_dvd_sq_add_add_one ha0 hb0 ha_odd hb_odd hd hab_dvd with
            ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
        have hnc2_a : ¬ c ^ 2 ∣ σ 1 (a ^ 2) := by
          rw [sq]
          exact not_mul_dvd_sigma_one_sq_of_lt_of_le ha ha_odd hc hc_odd (hab.trans hbc) le_rfl
        by_cases hca_dvd : c ∣ σ 1 (a ^ 2)
        · by_cases hac_dvd : a ∣ σ 1 (c ^ 2)
          · have hna2_c : ¬ a ^ 2 ∣ σ 1 (c ^ 2) := fun hd ↦ by
              rw [sigma_one_prime_sq_eq hc] at hd; rw [sigma_one_prime_sq_eq ha] at hca_dvd
              exact not_sq_dvd_sigma_two_two ha hc hd hca_dvd
            have hnb_c : ¬ b ∣ σ 1 (c ^ 2) := fun hd ↦ by
              rw [sigma_one_prime_sq_eq hc] at hac_dvd hd
              rw [sigma_one_prime_sq_eq ha] at hca_dvd; rw [sigma_one_prime_eq hb] at hab_dvd
              exact not_pqr_divisibility ha hc hb (hcop_ab.mul_dvd_of_dvd_of_dvd hac_dvd hd)
                hca_dvd hab_dvd hb4
            have hex_ac : IsExactDivisor (a ^ 2 * c ^ 2) n := ha_ex.mul hc_ex (hcop_ac.pow 2 2)
            have hsig_ac : σ 1 (a ^ 2 * c ^ 2) = σ 1 (a ^ 2) * σ 1 (c ^ 2) :=
              (hcop_ac.pow 2 2).sigma_one_mul
            have hodd_ac : Odd (σ 1 (a ^ 2 * c ^ 2)) := by
              rw [hsig_ac]
              exact (odd_sigma_one_prime_sq ha ha_odd).mul (odd_sigma_one_prime_sq hc hc_odd)
            have hdvd := prod_three_pow_mul_sigma_dvd hp hex_ac hodd_ac ha ha_odd hb hb_odd
              hc hc_odd hab.ne (hab.trans hbc).ne hbc.ne (ex := 1) (ey := 1) (ez := 1)
              (by rw [hsig_ac, factorization_mul hsig_a0 hsig_c0, Finsupp.add_apply,
                    factorization_sigma_one_pow_self ha 2, hfac_a]
                  have := factorization_le_one_of_not_sq_dvd ha hsig_c0 hna2_c; omega)
              (by rw [hsig_ac, factorization_mul hsig_a0 hsig_c0, Finsupp.add_apply,
                    factorization_eq_zero_of_not_dvd hnb_a,
                    factorization_eq_zero_of_not_dvd hnb_c, hfac_b]; omega)
              (by rw [hsig_ac, factorization_mul hsig_a0 hsig_c0, Finsupp.add_apply,
                    factorization_sigma_one_pow_self hc 2, hfac_c]
                  have := factorization_le_one_of_not_sq_dvd hc hsig_a0 hnc2_a; omega)
            rw [pow_one, pow_one, pow_one, hsig_ac] at hdvd
            have h1 := Nat.mul_lt_mul'' (sigma_one_prime_sq_gt ha) (sigma_one_prime_sq_gt hc)
            have h313 : a ^ 3 * b * c ^ 3 < n := by
              calc a ^ 3 * b * c ^ 3 = (a * b * c) * (a ^ 2 * c ^ 2) := by ring
                _ < (a * b * c) * (σ 1 (a ^ 2) * σ 1 (c ^ 2)) :=
                    Nat.mul_lt_mul_of_pos_left h1 (by positivity)
                _ ≤ n := Nat.le_of_dvd hp.2 hdvd
            have hb_lt_ac : b < a * c := by nlinarith
            calc (a * b * c) ^ 2 = b * (a ^ 2 * b * c ^ 2) := by ring
              _ < (a * c) * (a ^ 2 * b * c ^ 2) :=
                  Nat.mul_lt_mul_of_pos_right hb_lt_ac (by positivity)
              _ = a ^ 3 * b * c ^ 3 := by ring
              _ < 2 * n := by omega
          · have hcop_abc : (a ^ 2 * b).Coprime (c ^ 2) :=
              Nat.coprime_mul_iff_left.mpr ⟨hcop_ac.pow 2 2, hcop_bc.pow_right 2⟩
            have hex_abc : IsExactDivisor (a ^ 2 * b * c ^ 2) n := hex_ab.mul hc_ex hcop_abc
            have hsig_abc : σ 1 (a ^ 2 * b * c ^ 2) = σ 1 (a ^ 2) * σ 1 b * σ 1 (c ^ 2) := by
              rw [hcop_abc.sigma_one_mul, hsig_ab]
            have hdvd := prod_two_pow_mul_sigma_dvd_two_mul hp hex_abc ha hc (hab.trans hbc).ne
              (ex := 1) (ey := 1)
              (by rw [hsig_abc, factorization_mul (mul_ne_zero hsig_a0 hsig_b0) hsig_c0,
                    factorization_mul hsig_a0 hsig_b0, Finsupp.add_apply, Finsupp.add_apply,
                    factorization_sigma_one_pow_self ha 2,
                    factorization_eq_zero_of_not_dvd hac_dvd, hfac_a]
                  have := factorization_le_one_of_not_sq_dvd ha hsig_b0 ha2b; omega)
              (by rw [hsig_abc, factorization_mul (mul_ne_zero hsig_a0 hsig_b0) hsig_c0,
                    factorization_mul hsig_a0 hsig_b0, Finsupp.add_apply, Finsupp.add_apply,
                    factorization_eq_zero_of_not_dvd hnc_b,
                    factorization_sigma_one_pow_self hc 2, hfac_c]
                  have := factorization_le_one_of_not_sq_dvd hc hsig_a0 hnc2_a; omega)
            rw [pow_one, pow_one, hsig_abc] at hdvd
            have h1 := Nat.mul_lt_mul''
              (Nat.mul_lt_mul'' (sigma_one_prime_sq_gt ha) (sigma_one_prime_gt hb))
              (sigma_one_prime_sq_gt hc)
            have h313 : a ^ 3 * b * c ^ 3 < 2 * n := by
              calc a ^ 3 * b * c ^ 3 = (a * c) * (a ^ 2 * b * c ^ 2) := by ring
                _ < (a * c) * (σ 1 (a ^ 2) * σ 1 b * σ 1 (c ^ 2)) :=
                    Nat.mul_lt_mul_of_pos_left h1 (by positivity)
                _ ≤ 2 * n := Nat.le_of_dvd (by omega) hdvd
            have hb_lt_ac : b < a * c := by nlinarith
            calc (a * b * c) ^ 2 = b * (a ^ 2 * b * c ^ 2) := by ring
              _ < (a * c) * (a ^ 2 * b * c ^ 2) :=
                  Nat.mul_lt_mul_of_pos_right hb_lt_ac (by positivity)
              _ = a ^ 3 * b * c ^ 3 := by ring
              _ < 2 * n := h313
        · have hdvd := prod_three_pow_mul_sigma_dvd_two_mul hp hex_ab ha hb hc
            hab.ne (hab.trans hbc).ne hbc.ne (ex := 1) (ey := 1) (ez := 2)
            (by rw [hsig_ab, factorization_mul hsig_a0 hsig_b0, Finsupp.add_apply,
                  factorization_sigma_one_pow_self ha 2, hfac_a]
                have := factorization_le_one_of_not_sq_dvd ha hsig_b0 ha2b; omega)
            (by rw [hsig_ab, factorization_mul hsig_a0 hsig_b0, Finsupp.add_apply,
                  factorization_eq_zero_of_not_dvd hnb_a, factorization_sigma_one_self hb, hfac_b]
                omega)
            (by rw [hsig_ab, factorization_mul hsig_a0 hsig_b0, Finsupp.add_apply,
                  factorization_eq_zero_of_not_dvd hca_dvd,
                  factorization_eq_zero_of_not_dvd hnc_b, hfac_c]; omega)
          rw [pow_one, pow_one, hsig_ab] at hdvd
          have h1 := Nat.mul_lt_mul'' (sigma_one_prime_sq_gt ha) (sigma_one_prime_gt hb)
          calc (a * b * c) ^ 2 = a ^ 2 * (b ^ 2 * c ^ 2) := by ring
            _ ≤ a ^ 3 * (b ^ 2 * c ^ 2) :=
                Nat.mul_le_mul_right _ (Nat.pow_le_pow_right ha.pos (by decide))
            _ = (a * b * c ^ 2) * (a ^ 2 * b) := by ring
            _ < (a * b * c ^ 2) * (σ 1 (a ^ 2) * σ 1 b) :=
                Nat.mul_lt_mul_of_pos_left h1 (by positivity)
            _ ≤ 2 * n := Nat.le_of_dvd (by omega) hdvd
      · have hdvd := prod_three_pow_mul_sigma_dvd_two_mul hp hb_ex ha hb hc
          hab.ne (hab.trans hbc).ne hbc.ne (ex := 2) (ey := 1) (ez := 2)
          (by rw [factorization_eq_zero_of_not_dvd hab_dvd, hfac_a])
          (by rw [factorization_sigma_one_self hb, hfac_b])
          (by rw [factorization_eq_zero_of_not_dvd hnc_b, hfac_c])
        rw [pow_one] at hdvd
        calc (a * b * c) ^ 2 = (a ^ 2 * b * c ^ 2) * b := by ring
          _ < (a ^ 2 * b * c ^ 2) * σ 1 b :=
              Nat.mul_lt_mul_of_pos_left (sigma_one_prime_gt hb) (by positivity)
          _ ≤ 2 * n := Nat.le_of_dvd (by omega) hdvd
  have hpow20 : (a * b * c) ^ 20 < 2 ^ 20 * n ^ 11 := by
    calc (a * b * c) ^ 20 = ((a * b * c) ^ 2) ^ 10 := by ring
      _ < (2 * n) ^ 10 := Nat.pow_lt_pow_left hsq_lt (by decide)
      _ = 2 ^ 10 * n ^ 10 := by ring
      _ ≤ 2 ^ 20 * n ^ 11 :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by decide))
            (Nat.pow_le_pow_right hp.2 (by decide))
  have hreal := cast_lt_mul_rpow_one (X := a * b * c) (C := 2) (N := n) (p := 11) (q := 20)
    (by decide) hpow20
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using hreal

end SqExactAllAndSqOneSq

section SqSqOneAndMain

/-- Proposition 20 (`main.tex` lines 467–525): if $a^2 \parallel N$, $b^2 \parallel N$, and
$c \parallel N$, then $a b c < (2 N)^{3/5}$. -/
theorem abc_lt_of_sq_sq_one {n : ℕ} (hp : n.Perfect) (ho : Odd n)
    (ha_ex : IsExactDivisor (thirdGreatestPrimeFactor n ^ 2) n)
    (hb_ex : IsExactDivisor (n.secondGreatestPrimeFactor ^ 2) n)
    (hc_ex : IsExactDivisor n.greatestPrimeFactor n) :
    (thirdGreatestPrimeFactor n * n.secondGreatestPrimeFactor * n.greatestPrimeFactor : ℝ) <
      (2 * (n : ℝ)) ^ ((3 : ℝ) / 5) := by
  obtain ⟨_, hb_mem, _, ha, hb, hc, ha_odd, hb_odd, hc_odd, _, hab, hbc,
    hcop_ab, hcop_ac, hcop_bc⟩ := top_three_primes_of_odd_perfect hp ho
  have hb5 : 5 ≤ n.secondGreatestPrimeFactor :=
    five_le_secondGreatestPrimeFactor_of_odd_perfect hp ho
  have hc3 : n.greatestPrimeFactor ^ 3 < 3 * n := hp.greatestPrimeFactor_cube_lt_three_mul ho
  have hbc4 : (n.secondGreatestPrimeFactor * n.greatestPrimeFactor) ^ 4 < 4 * n ^ 2 := by
    rw [mul_comm]
    exact hp.greatestPrimeFactor_mul_secondGreatestPrimeFactor_pow_four_lt_four_mul_sq ho
  set a := thirdGreatestPrimeFactor n
  set b := n.secondGreatestPrimeFactor
  set c := n.greatestPrimeFactor
  have ⟨ha0, hb0, hc0, hn0⟩ : 0 < a ∧ 0 < b ∧ 0 < c ∧ n ≠ 0 := ⟨ha.pos, hb.pos, hc.pos, hp.2.ne'⟩
  have h945 : 945 ≤ n :=
    nine_hundred_forty_five_le_of_odd_of_two_le_abundancyIndex ho hp.abundancyIndex_eq_two.ge
  have hfac_a : n.factorization a = 2 :=
    (isExactDivisor_prime_pow_iff_factorization_eq ha (by decide) hn0).mp ha_ex
  have hfac_b : n.factorization b = 2 :=
    (isExactDivisor_prime_pow_iff_factorization_eq hb (by decide) hn0).mp hb_ex
  have hfac_c : n.factorization c = 1 :=
    (isExactDivisor_prime_pow_iff_factorization_eq (k := 1) hc (by decide) hn0).mp
      (by simpa only [pow_one] using hc_ex)
  have h2321 : 2 * (a ^ 3 * b ^ 2 * c) < 3 * n := by
    have hm : 2 * (a ^ 3 * b ^ 2 * c ^ 1) < 3 * n :=
      top_three_exact_mul_lt_three_halves (ea := 2) (eb := 2) (ec := 1) hp ho
        (by decide) (by decide) (by decide) ha_ex hb_ex (by simpa only [pow_one] using hc_ex)
    simpa only [pow_one] using hm
  have hsig_a0 : σ 1 (a ^ 2) ≠ 0 := (ArithmeticFunction.sigma_pos 1 _ (by positivity)).ne'
  have hsig_b0 : σ 1 (b ^ 2) ≠ 0 := (ArithmeticFunction.sigma_pos 1 _ (by positivity)).ne'
  have hsig_c0 : σ 1 c ≠ 0 := (ArithmeticFunction.sigma_pos 1 _ hc0.ne').ne'
  have hfrom_sq : (a * b * c) ^ 2 < 2 * n → (a * b * c) ^ 5 < (2 * n) ^ 3 := fun hsq ↦ by
    refine lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) ?_
    calc ((a * b * c) ^ 5) ^ 2 = ((a * b * c) ^ 2) ^ 5 := by ring
      _ < (2 * n) ^ 5 := Nat.pow_lt_pow_left hsq (by decide)
      _ ≤ (2 * n) ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
      _ = ((2 * n) ^ 3) ^ 2 := by ring
  have hpow5 : (a * b * c) ^ 5 < (2 * n) ^ 3 := by
    by_cases hcb : c ∣ σ 1 (b ^ 2)
    · have hnb_c : ¬ b ∣ σ 1 c := fun hd ↦ by
        rw [sigma_one_prime_sq_eq hb] at hcb; rw [sigma_one_prime_eq hc] at hd
        rcases odd_dvd_add_one_and_dvd_sq_add_add_one hb0 hc0 hb_odd hc_odd hcb hd with
          ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
      have hb2c2 : b ^ 2 * c ^ 2 < 2 * n := by
        have hdvd := prod_two_pow_mul_sigma_dvd_two_mul hp hc_ex hb hc hbc.ne (ex := 2) (ey := 1)
          (by rw [factorization_eq_zero_of_not_dvd hnb_c, hfac_b])
          (by rw [factorization_sigma_one_self hc, hfac_c])
        rw [pow_one] at hdvd
        calc b ^ 2 * c ^ 2 = (b ^ 2 * c) * c := by ring
          _ < (b ^ 2 * c) * σ 1 c :=
              Nat.mul_lt_mul_of_pos_left (sigma_one_prime_gt hc) (by positivity)
          _ ≤ 2 * n := Nat.le_of_dvd (by omega) hdvd
      by_cases hab_dvd : a ∣ σ 1 (b ^ 2)
      · have hac_le : a * c ≤ b ^ 2 + b + 1 := by
          rw [sigma_one_prime_sq_eq hb] at hab_dvd hcb
          exact Nat.le_of_dvd (by positivity) (hcop_ac.mul_dvd_of_dvd_of_dvd hab_dvd hcb)
        have hpoly : 27 * (b ^ 2 + b + 1) < 64 * b ^ 2 := by nlinarith
        refine lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _)
          (Nat.lt_of_mul_lt_mul_left (a := 8) (Nat.lt_of_mul_lt_mul_right (a := b ^ 2) ?_))
        have h1 : (b ^ 2 * c ^ 2) ^ 3 * (2 * (a ^ 3 * b ^ 2 * c)) ^ 3 < (2 * n) ^ 3 * (3 * n) ^ 3 :=
          Nat.mul_lt_mul'' (Nat.pow_lt_pow_left hb2c2 (by decide))
            (Nat.pow_lt_pow_left h2321 (by decide))
        calc 8 * ((a * b * c) ^ 5) ^ 2 * b ^ 2
            = (b ^ 2 * c ^ 2) ^ 3 * (2 * (a ^ 3 * b ^ 2 * c)) ^ 3 * (a * c) := by ring
          _ < (2 * n) ^ 3 * (3 * n) ^ 3 * (a * c) :=
              Nat.mul_lt_mul_of_pos_right h1 (by positivity)
          _ ≤ (2 * n) ^ 3 * (3 * n) ^ 3 * (b ^ 2 + b + 1) :=
              Nat.mul_le_mul_left _ hac_le
          _ = 8 * n ^ 6 * (27 * (b ^ 2 + b + 1)) := by ring
          _ < 8 * n ^ 6 * (64 * b ^ 2) :=
              Nat.mul_lt_mul_of_pos_left hpoly (by positivity)
          _ = 8 * ((2 * n) ^ 3) ^ 2 * b ^ 2 := by ring
      · have hnb2_a : ¬ b ^ 2 ∣ σ 1 (a ^ 2) := by
          rw [sq]; exact not_mul_dvd_sigma_one_sq_of_lt_of_le ha ha_odd hb hb_odd hab le_rfl
        have hex_abc : IsExactDivisor (a ^ 2 * b ^ 2 * c) n := by
          simpa only [pow_one] using isExactDivisor_three_top_primes (ea := 2) (eb := 2) (ec := 1)
            hp ho ha_ex hb_ex (by simpa only [pow_one] using hc_ex)
        have hsig_abc : σ 1 (a ^ 2 * b ^ 2 * c) = σ 1 (a ^ 2) * σ 1 (b ^ 2) * σ 1 c := by
          have hcop2 : (a ^ 2 * b ^ 2).Coprime c :=
            Nat.coprime_mul_iff_left.mpr ⟨hcop_ac.pow_left 2, hcop_bc.pow_left 2⟩
          rw [hcop2.sigma_one_mul, (hcop_ab.pow 2 2).sigma_one_mul]
        have hdvd := prod_pow_mul_sigma_one_dvd_two_mul hp hex_abc (S := {b})
          (fun p hpS ↦ by simp only [mem_singleton] at hpS; exact hpS ▸ hb) (fun _ ↦ 1)
          fun p hpS ↦ by
            simp only [mem_singleton] at hpS; subst hpS
            rw [hsig_abc, factorization_mul (mul_ne_zero hsig_a0 hsig_b0) hsig_c0,
              factorization_mul hsig_a0 hsig_b0, Finsupp.add_apply, Finsupp.add_apply,
              factorization_sigma_one_pow_self hb 2, factorization_eq_zero_of_not_dvd hnb_c, hfac_b]
            have := factorization_le_one_of_not_sq_dvd hb hsig_a0 hnb2_a; omega
        rw [prod_singleton, pow_one, hsig_abc] at hdvd
        have ha231 : a ^ 2 * b ^ 3 * c < 2 * n := by
          have h1 := Nat.mul_lt_mul''
            (Nat.mul_lt_mul'' (sigma_one_prime_sq_gt ha) (sigma_one_prime_sq_gt hb))
            (sigma_one_prime_gt hc)
          calc a ^ 2 * b ^ 3 * c = b * (a ^ 2 * b ^ 2 * c) := by ring
            _ < b * (σ 1 (a ^ 2) * σ 1 (b ^ 2) * σ 1 c) := Nat.mul_lt_mul_of_pos_left h1 hb0
            _ ≤ 2 * n := Nat.le_of_dvd (by omega) hdvd
        have hc_le : c ≤ b ^ 2 + b + 1 := by
          rw [sigma_one_prime_sq_eq hb] at hcb; exact Nat.le_of_dvd (by positivity) hcb
        have h12 : (a * b * c) ^ 12 * b ^ 8 < 128 * n ^ 7 * (b ^ 2 + b + 1) ^ 4 := by
          have h1 := Nat.mul_lt_mul'' (Nat.pow_lt_pow_left (n := 6) ha231 (by decide)) hb2c2
          have h2 : c ^ 4 ≤ (b ^ 2 + b + 1) ^ 4 := Nat.pow_le_pow_left hc_le 4
          calc (a * b * c) ^ 12 * b ^ 8 = (a ^ 2 * b ^ 3 * c) ^ 6 * (b ^ 2 * c ^ 2) * c ^ 4 := by
                ring
            _ < (2 * n) ^ 6 * (2 * n) * c ^ 4 :=
                Nat.mul_lt_mul_of_pos_right h1 (by positivity)
            _ ≤ (2 * n) ^ 6 * (2 * n) * (b ^ 2 + b + 1) ^ 4 :=
                Nat.mul_le_mul_left _ h2
            _ = 128 * n ^ 7 * (b ^ 2 + b + 1) ^ 4 := by ring
        have hpoly : 25 * (b ^ 2 + b + 1) ≤ 31 * b ^ 2 := by nlinarith
        have hnum : 128 ^ 5 * 31 ^ 20 < 2 ^ 36 * 945 * 25 ^ 20 := by norm_num
        refine lt_of_pow_lt_pow_left₀ 12 (Nat.zero_le _)
          (Nat.lt_of_mul_lt_mul_right (a := 25 ^ 20 * b ^ 40) ?_)
        calc ((a * b * c) ^ 5) ^ 12 * (25 ^ 20 * b ^ 40)
            = ((a * b * c) ^ 12 * b ^ 8) ^ 5 * 25 ^ 20 := by ring
          _ < (128 * n ^ 7 * (b ^ 2 + b + 1) ^ 4) ^ 5 * 25 ^ 20 :=
              Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left h12 (by decide)) (by positivity)
          _ = 128 ^ 5 * n ^ 35 * (25 * (b ^ 2 + b + 1)) ^ 20 := by ring
          _ ≤ 128 ^ 5 * n ^ 35 * (31 * b ^ 2) ^ 20 :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpoly 20)
          _ = (128 ^ 5 * 31 ^ 20) * (n ^ 35 * b ^ 40) := by ring
          _ < (2 ^ 36 * 945 * 25 ^ 20) * (n ^ 35 * b ^ 40) :=
              Nat.mul_lt_mul_of_pos_right hnum (by positivity)
          _ ≤ (2 ^ 36 * n * 25 ^ 20) * (n ^ 35 * b ^ 40) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h945))
          _ = ((2 * n) ^ 3) ^ 12 * (25 ^ 20 * b ^ 40) := by ring
    · by_cases hab_dvd : a ∣ σ 1 (b ^ 2)
      · by_cases ha2b : a ^ 2 ∣ σ 1 (b ^ 2)
        · have hnba : ¬ b ∣ σ 1 (a ^ 2) := fun hd ↦ by
            rw [sigma_one_prime_sq_eq hb] at ha2b; rw [sigma_one_prime_sq_eq ha] at hd
            exact not_sq_dvd_sigma_two_two ha hb ha2b hd
          by_cases hca_dvd : c ∣ σ 1 (a ^ 2)
          · have hna_c : ¬ a ∣ σ 1 c := fun hd ↦ by
              rw [sigma_one_prime_sq_eq ha] at hca_dvd; rw [sigma_one_prime_eq hc] at hd
              rcases odd_dvd_add_one_and_dvd_sq_add_add_one ha0 hc0 ha_odd hc_odd hca_dvd hd with
                ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
            by_cases hbc_dvd : b ∣ σ 1 c
            · have hnb2_c : ¬ b ^ 2 ∣ σ 1 c := fun hd ↦ by
                rw [sigma_one_prime_eq hc] at hd; rw [sigma_one_prime_sq_eq ha] at hca_dvd
                obtain ⟨k, hk⟩ := hd
                have hk_even : Even k :=
                  (Nat.even_mul.mp (hk ▸ hc_odd.add_one)).resolve_left
                    (Nat.not_even_iff_odd.mpr hb_odd.pow)
                have hk0 : k ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hk; omega
                have hk2 : 2 ≤ k := by rcases hk_even with ⟨m, rfl⟩; omega
                have hc_le : c ≤ a ^ 2 + a + 1 := Nat.le_of_dvd (by positivity) hca_dvd
                have hb_ge : a + 2 ≤ b := by
                  rcases ha_odd with ⟨u, hu⟩; rcases hb_odd with ⟨v, hv⟩; omega
                nlinarith
              have hex_abc : IsExactDivisor (a ^ 2 * b ^ 2 * c) n := by
                simpa only [pow_one] using isExactDivisor_three_top_primes (ea := 2) (eb := 2)
                  (ec := 1) hp ho ha_ex hb_ex (by simpa only [pow_one] using hc_ex)
              have hsig_abc : σ 1 (a ^ 2 * b ^ 2 * c) = σ 1 (a ^ 2) * σ 1 (b ^ 2) * σ 1 c := by
                have hcop2 : (a ^ 2 * b ^ 2).Coprime c :=
                  Nat.coprime_mul_iff_left.mpr ⟨hcop_ac.pow_left 2, hcop_bc.pow_left 2⟩
                rw [hcop2.sigma_one_mul, (hcop_ab.pow 2 2).sigma_one_mul]
              have hvb_lt : (σ 1 (a ^ 2 * b ^ 2 * c)).factorization b < n.factorization b := by
                rw [hsig_abc, factorization_mul (mul_ne_zero hsig_a0 hsig_b0) hsig_c0,
                  factorization_mul hsig_a0 hsig_b0, Finsupp.add_apply, Finsupp.add_apply,
                  factorization_eq_zero_of_not_dvd hnba, factorization_sigma_one_pow_self hb 2,
                  hfac_b]
                have := factorization_le_one_of_not_sq_dvd hb hsig_c0 hnb2_c; omega
              have h231 : 2 * (a ^ 2 * b ^ 3 * c) < 3 * n := by
                have hm := two_mul_prime_mul_lt_three_mul_of_factorization_lt hp ho hex_abc
                  hb_mem hvb_lt
                have heq : b * (a ^ 2 * b ^ 2 * c) = a ^ 2 * b ^ 3 * c := by ring
                rwa [heq] at hm
              refine Nat.lt_of_mul_lt_mul_left (a := 4) (Nat.lt_of_mul_lt_mul_right (a := b) ?_)
              calc 4 * (a * b * c) ^ 5 * b = (2 * (a ^ 2 * b ^ 3 * c)) ^ 2 * c ^ 3 * a := by ring
                _ < (3 * n) ^ 2 * (3 * n) * b :=
                    Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.pow_lt_pow_left h231 (by decide)) hc3)
                      hab
                _ = 27 * (n ^ 3 * b) := by ring
                _ < 32 * (n ^ 3 * b) := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
                _ = 4 * (2 * n) ^ 3 * b := by ring
            · apply hfrom_sq
              have hdvd := prod_three_pow_mul_sigma_dvd_two_mul hp hc_ex ha hb hc
                hab.ne (hab.trans hbc).ne hbc.ne (ex := 2) (ey := 2) (ez := 1)
                (by rw [factorization_eq_zero_of_not_dvd hna_c, hfac_a])
                (by rw [factorization_eq_zero_of_not_dvd hbc_dvd, hfac_b])
                (by rw [factorization_sigma_one_self hc, hfac_c])
              rw [pow_one] at hdvd
              calc (a * b * c) ^ 2 = (a ^ 2 * b ^ 2 * c) * c := by ring
                _ < (a ^ 2 * b ^ 2 * c) * σ 1 c :=
                    Nat.mul_lt_mul_of_pos_left (sigma_one_prime_gt hc) (by positivity)
                _ ≤ 2 * n := Nat.le_of_dvd (by omega) hdvd
          · have hdvd := prod_three_pow_mul_sigma_dvd hp ha_ex (odd_sigma_one_prime_sq ha ha_odd)
              ha ha_odd hb hb_odd hc hc_odd hab.ne (hab.trans hbc).ne hbc.ne
              (ex := 2) (ey := 2) (ez := 1)
              (by rw [factorization_sigma_one_pow_self ha 2, hfac_a])
              (by rw [factorization_eq_zero_of_not_dvd hnba, hfac_b])
              (by rw [factorization_eq_zero_of_not_dvd hca_dvd, hfac_c])
            rw [pow_one] at hdvd
            have h421 : a ^ 4 * b ^ 2 * c < n := by
              calc a ^ 4 * b ^ 2 * c = (a ^ 2 * b ^ 2 * c) * a ^ 2 := by ring
                _ < (a ^ 2 * b ^ 2 * c) * σ 1 (a ^ 2) :=
                    Nat.mul_lt_mul_of_pos_left (sigma_one_prime_sq_gt ha) (by positivity)
                _ ≤ n := Nat.le_of_dvd hp.2 hdvd
            have h24 : (a * b * c) ^ 24 < 576 * n ^ 14 := by
              calc (a * b * c) ^ 24
                  = (a ^ 4 * b ^ 2 * c) ^ 6 * ((b * c) ^ 4) ^ 3 * (c ^ 3) ^ 2 := by ring
                _ < n ^ 6 * (4 * n ^ 2) ^ 3 * (3 * n) ^ 2 :=
                    Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.pow_lt_pow_left h421 (by decide))
                      (Nat.pow_lt_pow_left hbc4 (by decide))) (Nat.pow_lt_pow_left hc3 (by decide))
                _ = 576 * n ^ 14 := by ring
            refine lt_of_pow_lt_pow_left₀ 24 (Nat.zero_le _) ?_
            have hnum : 576 ^ 5 < 2 ^ 72 := by norm_num
            calc ((a * b * c) ^ 5) ^ 24 = ((a * b * c) ^ 24) ^ 5 := by ring
              _ < (576 * n ^ 14) ^ 5 := Nat.pow_lt_pow_left h24 (by decide)
              _ = 576 ^ 5 * n ^ 70 := by ring
              _ < 2 ^ 72 * n ^ 70 := Nat.mul_lt_mul_of_pos_right hnum (pow_pos hp.2 70)
              _ ≤ 2 ^ 72 * n ^ 72 :=
                  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.2 (by decide))
              _ = ((2 * n) ^ 3) ^ 24 := by ring
        · have hdvd := prod_three_pow_mul_sigma_dvd hp hb_ex (odd_sigma_one_prime_sq hb hb_odd)
            ha ha_odd hb hb_odd hc hc_odd hab.ne (hab.trans hbc).ne hbc.ne
            (ex := 1) (ey := 2) (ez := 1)
            (by rw [hfac_a]; have := factorization_le_one_of_not_sq_dvd ha hsig_b0 ha2b; omega)
            (by rw [factorization_sigma_one_pow_self hb 2, hfac_b])
            (by rw [factorization_eq_zero_of_not_dvd hcb, hfac_c])
          rw [pow_one, pow_one] at hdvd
          have h231 : a ^ 2 * b ^ 3 * c < n := by
            calc a ^ 2 * b ^ 3 * c = a * (a * b ^ 3 * c) := by ring
              _ < b * (a * b ^ 3 * c) := Nat.mul_lt_mul_of_pos_right hab (by positivity)
              _ = (a * b ^ 2 * c) * b ^ 2 := by ring
              _ < (a * b ^ 2 * c) * σ 1 (b ^ 2) :=
                  Nat.mul_lt_mul_of_pos_left (sigma_one_prime_sq_gt hb) (by positivity)
              _ ≤ n := Nat.le_of_dvd hp.2 hdvd
          refine Nat.lt_of_mul_lt_mul_right (a := b) ?_
          calc (a * b * c) ^ 5 * b = (a ^ 2 * b ^ 3 * c) ^ 2 * c ^ 3 * a := by ring
            _ < n ^ 2 * (3 * n) * b :=
                Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.pow_lt_pow_left h231 (by decide)) hc3) hab
            _ = 3 * (n ^ 3 * b) := by ring
            _ < 8 * (n ^ 3 * b) := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
            _ = (2 * n) ^ 3 * b := by ring
      · have hdvd := prod_three_pow_mul_sigma_dvd hp hb_ex (odd_sigma_one_prime_sq hb hb_odd)
          ha ha_odd hb hb_odd hc hc_odd hab.ne (hab.trans hbc).ne hbc.ne
          (ex := 2) (ey := 2) (ez := 1)
          (by rw [factorization_eq_zero_of_not_dvd hab_dvd, hfac_a])
          (by rw [factorization_sigma_one_pow_self hb 2, hfac_b])
          (by rw [factorization_eq_zero_of_not_dvd hcb, hfac_c])
        rw [pow_one] at hdvd
        have h241 : a ^ 2 * b ^ 4 * c < n := by
          calc a ^ 2 * b ^ 4 * c = (a ^ 2 * b ^ 2 * c) * b ^ 2 := by ring
            _ < (a ^ 2 * b ^ 2 * c) * σ 1 (b ^ 2) :=
                Nat.mul_lt_mul_of_pos_left (sigma_one_prime_sq_gt hb) (by positivity)
            _ ≤ n := Nat.le_of_dvd hp.2 hdvd
        have h9 : (a * b * c) ^ 9 < 9 * n ^ 5 := by
          refine Nat.lt_of_mul_lt_mul_right (a := b ^ 3) ?_
          calc (a * b * c) ^ 9 * b ^ 3 = (c ^ 3) ^ 2 * (a ^ 2 * b ^ 4 * c) ^ 3 * a ^ 3 := by ring
            _ < (3 * n) ^ 2 * n ^ 3 * b ^ 3 :=
                Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.pow_lt_pow_left hc3 (by decide))
                  (Nat.pow_lt_pow_left h241 (by decide))) (Nat.pow_lt_pow_left hab (by decide))
            _ = 9 * n ^ 5 * b ^ 3 := by ring
        refine lt_of_pow_lt_pow_left₀ 9 (Nat.zero_le _) ?_
        have hnum : 9 ^ 5 < 2 ^ 27 := by norm_num
        calc ((a * b * c) ^ 5) ^ 9 = ((a * b * c) ^ 9) ^ 5 := by ring
          _ < (9 * n ^ 5) ^ 5 := Nat.pow_lt_pow_left h9 (by decide)
          _ = 9 ^ 5 * n ^ 25 := by ring
          _ < 2 ^ 27 * n ^ 25 := Nat.mul_lt_mul_of_pos_right hnum (pow_pos hp.2 25)
          _ ≤ 2 ^ 27 * n ^ 27 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.2 (by decide))
          _ = ((2 * n) ^ 3) ^ 9 := by ring
  have hreal := cast_lt_rpow_one (X := a * b * c) (N := 2 * n) (p := 3) (q := 5) (by decide) hpow5
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using hreal

/-- Theorem 14 (`main.tex` lines 294–295):
for every odd perfect number $N$ with three largest prime factors $a < b < c$,
$a b c < (2 N)^{3/5}$. -/
theorem abc_lt_two_mul_rpow_three_fifths {n : ℕ} (hp : n.Perfect) (ho : Odd n) :
    (thirdGreatestPrimeFactor n * n.secondGreatestPrimeFactor * n.greatestPrimeFactor : ℝ) <
      (2 * (n : ℝ)) ^ ((3 : ℝ) / 5) := by
  obtain ⟨_, _, _, ha, hb, hc, _, _, _, _, _, _, _, _, _⟩ := top_three_primes_of_odd_perfect hp ho
  obtain ⟨hea1, heb1, hec1, hea_ex, heb_ex, hec_ex, hcases⟩ :=
    top_three_exponents_structure hp ho
  set a := thirdGreatestPrimeFactor n
  set b := n.secondGreatestPrimeFactor
  set c := n.greatestPrimeFactor
  set ea := n.factorization a
  set eb := n.factorization b
  set ec := n.factorization c
  have h945 : 945 ≤ n :=
    nine_hundred_forty_five_le_of_odd_of_two_le_abundancyIndex ho hp.abundancyIndex_eq_two.ge
  have hsqrt_le : (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (2 * (n : ℝ)) ^ ((3 : ℝ) / 5) := by
    refine le_of_pow_le_pow_left₀ (by decide : (10 : ℕ) ≠ 0) (by positivity) ?_
    have hl : ((n : ℝ) ^ ((1 : ℝ) / 2)) ^ 10 = (n : ℝ) ^ 5 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
      norm_num
    have hr : ((2 * (n : ℝ)) ^ ((3 : ℝ) / 5)) ^ 10 = (2 * (n : ℝ)) ^ 6 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [hl, hr]
    have hnat : n ^ 5 ≤ (2 * n) ^ 6 := by
      calc n ^ 5 ≤ n ^ 6 := Nat.pow_le_pow_right hp.2 (by decide)
        _ ≤ 2 ^ 6 * n ^ 6 := Nat.le_mul_of_pos_left _ (by decide)
        _ = (2 * n) ^ 6 := by ring
    exact_mod_cast hnat
  by_cases h4 : 4 ≤ ea ∨ 4 ≤ eb ∨ 4 ≤ ec
  · have h4dvd : a ^ 4 ∣ n ∨ b ^ 4 ∣ n ∨ c ^ 4 ∣ n := by
      rcases h4 with h | h | h
      · exact Or.inl (dvd_trans (pow_dvd_pow a h) hea_ex.dvd)
      · exact Or.inr (Or.inl (dvd_trans (pow_dvd_pow b h) heb_ex.dvd))
      · exact Or.inr (Or.inr (dvd_trans (pow_dvd_pow c h) hec_ex.dvd))
    have hlt := abc_lt_of_fourth_pow_dvd hp ho h4dvd
    refine hlt.trans_le (le_of_pow_le_pow_left₀ (by decide : (60 : ℕ) ≠ 0) (by positivity) ?_)
    have hl : ((2 : ℝ) ^ ((7 : ℝ) / 20) * (3 : ℝ) ^ ((13 : ℝ) / 60) *
        (n : ℝ) ^ ((17 : ℝ) / 30)) ^ 60 = ((2 ^ 21 * 3 ^ 13 * n ^ 34 : ℕ) : ℝ) := by
      rw [mul_pow, mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast ((3 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg n)]
      norm_num
    have hr : ((2 * (n : ℝ)) ^ ((3 : ℝ) / 5)) ^ 60 = (((2 * n) ^ 36 : ℕ) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [hl, hr]
    have hnat : 2 ^ 21 * 3 ^ 13 * n ^ 34 ≤ (2 * n) ^ 36 := by
      have hnum : 3 ^ 13 ≤ 2 ^ 15 * 945 ^ 2 := by norm_num
      have hsq : 945 ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left h945 2
      calc 2 ^ 21 * 3 ^ 13 * n ^ 34 = 3 ^ 13 * (2 ^ 21 * n ^ 34) := by ring
        _ ≤ (2 ^ 15 * 945 ^ 2) * (2 ^ 21 * n ^ 34) := Nat.mul_le_mul_right _ hnum
        _ ≤ (2 ^ 15 * n ^ 2) * (2 ^ 21 * n ^ 34) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsq)
        _ = (2 * n) ^ 36 := by ring
    exact_mod_cast hnat
  · push Not at h4
    rcases hcases with ⟨hea_e, hea2, heb_e, heb2, hec_e, hec2⟩ |
        ⟨hea4, _, heb_e, heb2, hec_e, hec2⟩ |
        ⟨hea_e, hea2, heb4, _, hec_e, hec2⟩ |
        ⟨hea_e, hea2, heb_e, heb2, hec4, _⟩
    · exact (abc_lt_sqrt_of_sq_dvd_all hp ho (dvd_trans (pow_dvd_pow a hea2) hea_ex.dvd)
        (dvd_trans (pow_dvd_pow b heb2) heb_ex.dvd)
        (dvd_trans (pow_dvd_pow c hec2) hec_ex.dvd)).trans_le hsqrt_le
    · have hea_eq : ea = 1 := by omega
      have heb_eq : eb = 2 := by rcases heb_e with ⟨k, hk⟩; omega
      have hec_eq : ec = 2 := by rcases hec_e with ⟨k, hk⟩; omega
      rw [hea_eq, pow_one] at hea_ex; rw [heb_eq] at heb_ex; rw [hec_eq] at hec_ex
      exact (abc_lt_sqrt_of_one_sq_sq hp ho hea_ex heb_ex hec_ex).trans_le hsqrt_le
    · have hea_eq : ea = 2 := by rcases hea_e with ⟨k, hk⟩; omega
      have heb_eq : eb = 1 := by omega
      have hec_eq : ec = 2 := by rcases hec_e with ⟨k, hk⟩; omega
      rw [hea_eq] at hea_ex; rw [heb_eq, pow_one] at heb_ex; rw [hec_eq] at hec_ex
      refine (abc_lt_of_sq_one_sq hp ho hea_ex heb_ex hec_ex).trans_le
        (le_of_pow_le_pow_left₀ (by decide : (20 : ℕ) ≠ 0) (by positivity) ?_)
      have hl : (2 * (n : ℝ) ^ ((11 : ℝ) / 20)) ^ 20 = ((2 ^ 20 * n ^ 11 : ℕ) : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg n)]
        norm_num
      have hr : ((2 * (n : ℝ)) ^ ((3 : ℝ) / 5)) ^ 20 = (((2 * n) ^ 12 : ℕ) : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      rw [hl, hr]
      have hnat : 2 ^ 20 * n ^ 11 ≤ (2 * n) ^ 12 := by
        calc 2 ^ 20 * n ^ 11 = 2 ^ 8 * (2 ^ 12 * n ^ 11) := by ring
          _ ≤ 945 * (2 ^ 12 * n ^ 11) := Nat.mul_le_mul_right _ (by norm_num)
          _ ≤ n * (2 ^ 12 * n ^ 11) := Nat.mul_le_mul_right _ h945
          _ = (2 * n) ^ 12 := by ring
      exact_mod_cast hnat
    · have hea_eq : ea = 2 := by rcases hea_e with ⟨k, hk⟩; omega
      have heb_eq : eb = 2 := by rcases heb_e with ⟨k, hk⟩; omega
      have hec_eq : ec = 1 := by omega
      rw [hea_eq] at hea_ex; rw [heb_eq] at heb_ex; rw [hec_eq, pow_one] at hec_ex
      exact abc_lt_of_sq_sq_one hp ho hea_ex heb_ex hec_ex

end SqSqOneAndMain

end Papers.arxiv_1908_09420

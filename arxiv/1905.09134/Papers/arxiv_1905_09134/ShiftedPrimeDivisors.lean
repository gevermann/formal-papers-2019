module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.PrimeCounting

import PaperLib.NumberTheory.ArithmeticFunction.NormalOrder
import PaperLib.NumberTheory.SelbergDelange.PrimePowerSums
import PaperLib.NumberTheory.Sieve.PrimeModulusEquidistribution
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient

/-!
# Shifted Primes with a Divisor in a Short Dyadic Interval

Defines the divisor-in-interval counting functions $\tau(n; y, z)$, $H(x, y, z)$, and
$P(x, y, z)$ from Hanson--Petridis (Proof of Shakan's almost-all Sárközy corollary), and proves
unconditionally under standard Lean axioms that for every $A \in \mathbb{R}$,
$$P\!\left(x,\, \frac{\sqrt{x}}{(\log x)^A},\, \sqrt{x}\right)
  = o\bigl(\pi(\lfloor x \rfloor_+)\bigr)$$
as $x \to \infty$, together with the constant-factor specialization
$P(x, \sqrt{x} / c, \sqrt{x}) = o(\pi(\lfloor x \rfloor_+))$ for every $c > 0$.

The proof avoids Ford's divisor theorem and Bombieri--Vinogradov entirely: primes $p \le x$ with
a divisor of $p - 1$ in $(\sqrt{x} / (\log x)^{A'}, \sqrt{x}]$ (where $A' = \max(A, 1)$) are
decomposed into five subsets controlled via Chebyshev's upper bound, reciprocal-square tail
summation, the unconditional Brun--Titchmarsh inequality, a divisor-moment Markov bound on
$\omega(p - 1)$, and a logarithmic-weighted Rankin trick over the remaining smooth-$\omega$
divisors, combined with the Prime Number Theorem $\pi(\lfloor x \rfloor_+) \sim x / \log x$.

## Main declarations

All declarations below reside inside `namespace Papers.arxiv_1905_09134`:

- `Nat.tauInterval`, `Nat.tauInterval_def`, `Nat.tauInterval_zero`, `Nat.one_le_tauInterval_iff`:
  number $\tau(n; y, z)$ of positive divisors $d \mid n$ satisfying $y < d \le z$.
- `Nat.divisorIntervalCount`, `Nat.divisorIntervalCount_def`, `Nat.divisorIntervalCount_mono`:
  integer count $H(x, y, z) = \#\{1 \le n \le \lfloor x \rfloor_+ : \tau(n; y, z) \ge 1\}$.
- `Nat.shiftedPrimeDivisorCount`, `Nat.shiftedPrimeDivisorCount_def`,
  `Nat.shiftedPrimeDivisorCount_mono`:
  shifted-prime count
  $P(x, y, z) = \#\{p \le \lfloor x \rfloor_+ \text{ prime} : \tau(p - 1; y, z) \ge 1\}$.
- `Nat.tauInterval_twelve_two_five`, `Nat.one_le_divisorIntervalCount_twelve`,
  `Nat.one_le_shiftedPrimeDivisorCount_fifteen`: concrete non-vacuity witnesses.
- `Nat.shiftedPrimeDivisorCount_isLittleO_primeCounting`:
  unconditional $P(x, \sqrt{x} / (\log x)^A, \sqrt{x}) = o(\pi(\lfloor x \rfloor_+))$
  for all $A \in \mathbb{R}$.
- `Nat.shiftedPrimeDivisorCount_const_isLittleO_primeCounting`:
  unconditional $P(x, \sqrt{x} / c, \sqrt{x}) = o(\pi(\lfloor x \rfloor_+))$ for all $c > 0$.

## Source correspondence

Corresponds to Brandon Hanson and Giorgis Petridis,
*Refined Estimates Concerning Sumsets Contained in the Roots of Unity* (arXiv:1905.09134v3),
`main.tex` (Corollary 1.4 [Shakan], lines 206--221):
definitions of $\tau(n; y, z)$, $H(x, y, z)$ (with monotonicity `Nat.divisorIntervalCount_mono`
and witness `Nat.one_le_divisorIntervalCount_twelve`), and $P(x, y, z)$ (lines 213--215), and
the asymptotic bound $P(x, \sqrt{x} / 100, \sqrt{x}) = o(\pi(\lfloor x \rfloor_+))$
(lines 216--221), here established in the stronger polylogarithmic form
`Nat.shiftedPrimeDivisorCount_isLittleO_primeCounting` and specialized to every $c > 0$ in
`Nat.shiftedPrimeDivisorCount_const_isLittleO_primeCounting`.
-/

public section

namespace Papers.arxiv_1905_09134

open Filter Finset
open scoped Asymptotics Topology

namespace Nat

/-! ### Divisor-in-interval counting functions $\tau(n; y, z)$, $H(x, y, z)$, and $P(x, y, z)$ -/

/-- The number $\tau(n; y, z)$ of positive divisors $d$ of $n$ satisfying $y < d \le z$. -/
@[expose] noncomputable def tauInterval (n : ℕ) (y z : ℝ) : ℕ :=
  (n.divisors.filter fun d : ℕ ↦ y < (d : ℝ) ∧ (d : ℝ) ≤ z).card

/-- Definitional equation for `Nat.tauInterval`. -/
theorem tauInterval_def (n : ℕ) (y z : ℝ) :
    tauInterval n y z = (n.divisors.filter fun d : ℕ ↦ y < (d : ℝ) ∧ (d : ℝ) ≤ z).card := rfl

/-- At $n = 0$, `Nat.tauInterval` vanishes. -/
@[simp, grind =]
theorem tauInterval_zero (y z : ℝ) : tauInterval 0 y z = 0 := by simp [tauInterval_def]

/-- Positivity characterization of `Nat.tauInterval`: $\tau(n; y, z) \ge 1$ iff $n$ has a divisor
$d \in n.\mathrm{divisors}$ with $y < d \le z$. -/
@[simp, grind =]
theorem one_le_tauInterval_iff {n : ℕ} {y z : ℝ} :
    1 ≤ tauInterval n y z ↔ ∃ d ∈ n.divisors, y < (d : ℝ) ∧ (d : ℝ) ≤ z := by
  rw [tauInterval_def, Nat.one_le_iff_ne_zero, Finset.card_ne_zero]
  simp only [Finset.Nonempty, Finset.mem_filter]

/-- Monotonicity of `Nat.tauInterval` under enlarging the interval $(y, z]$. -/
theorem tauInterval_mono {n : ℕ} {y₁ y₂ z₁ z₂ : ℝ} (hy : y₂ ≤ y₁) (hz : z₁ ≤ z₂) :
    tauInterval n y₁ z₁ ≤ tauInterval n y₂ z₂ := by
  rw [tauInterval_def, tauInterval_def]
  exact Finset.card_le_card fun d hd ↦ by
    rcases Finset.mem_filter.mp hd with ⟨hd_mem, hlo, hhi⟩
    exact Finset.mem_filter.mpr ⟨hd_mem, lt_of_le_of_lt hy hlo, hhi.trans hz⟩

/-- The count $H(x, y, z) = \#\{1 \le n \le \lfloor x \rfloor_+ : \tau(n; y, z) \ge 1\}$ of
positive integers up to $x$ having at least one divisor in $(y, z]$. -/
@[expose] noncomputable def divisorIntervalCount (x y z : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊x⌋₊).filter fun n ↦ 1 ≤ tauInterval n y z).card

/-- Definitional equation for `Nat.divisorIntervalCount`. -/
theorem divisorIntervalCount_def (x y z : ℝ) :
    divisorIntervalCount x y z =
      ((Finset.Icc 1 ⌊x⌋₊).filter fun n ↦ 1 ≤ tauInterval n y z).card := rfl

/-- At cutoff $x = 0$, `Nat.divisorIntervalCount` vanishes. -/
@[simp, grind =]
theorem divisorIntervalCount_zero_left (y z : ℝ) : divisorIntervalCount 0 y z = 0 := by
  simp [divisorIntervalCount_def]

/-- Monotonicity of `Nat.divisorIntervalCount`: nondecreasing in $x$ and $z$, and
nonincreasing in $y$. -/
theorem divisorIntervalCount_mono {x₁ x₂ y₁ y₂ z₁ z₂ : ℝ}
    (hx : x₁ ≤ x₂) (hy : y₂ ≤ y₁) (hz : z₁ ≤ z₂) :
    divisorIntervalCount x₁ y₁ z₁ ≤ divisorIntervalCount x₂ y₂ z₂ := by
  rw [divisorIntervalCount_def, divisorIntervalCount_def]
  exact Finset.card_le_card fun n hn ↦ by
    rcases Finset.mem_filter.mp hn with ⟨hn_mem, htau⟩
    rcases Finset.mem_Icc.mp hn_mem with ⟨h1, hnx⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨h1, hnx.trans (Nat.floor_mono hx)⟩, htau.trans (tauInterval_mono hy hz)⟩

/-- The count $P(x, y, z) = \#\{p \le \lfloor x \rfloor_+ \text{ prime} : \tau(p - 1; y, z) \ge 1\}$
of primes up to $x$ for which $p - 1$ has at least one divisor in $(y, z]$. -/
@[expose] noncomputable def shiftedPrimeDivisorCount (x y z : ℝ) : ℕ :=
  ((Nat.primesLE ⌊x⌋₊).filter fun p ↦ 1 ≤ tauInterval (p - 1) y z).card

/-- Definitional equation for `Nat.shiftedPrimeDivisorCount`. -/
theorem shiftedPrimeDivisorCount_def (x y z : ℝ) :
    shiftedPrimeDivisorCount x y z =
      ((Nat.primesLE ⌊x⌋₊).filter fun p ↦ 1 ≤ tauInterval (p - 1) y z).card := rfl

/-- At cutoff $x = 0$, `Nat.shiftedPrimeDivisorCount` vanishes. -/
@[simp, grind =]
theorem shiftedPrimeDivisorCount_zero_left (y z : ℝ) : shiftedPrimeDivisorCount 0 y z = 0 := by
  simp [shiftedPrimeDivisorCount_def]

/-- Monotonicity of `Nat.shiftedPrimeDivisorCount`: nondecreasing in $x$ and $z$, and
nonincreasing in $y$. -/
theorem shiftedPrimeDivisorCount_mono {x₁ x₂ y₁ y₂ z₁ z₂ : ℝ}
    (hx : x₁ ≤ x₂) (hy : y₂ ≤ y₁) (hz : z₁ ≤ z₂) :
    shiftedPrimeDivisorCount x₁ y₁ z₁ ≤ shiftedPrimeDivisorCount x₂ y₂ z₂ := by
  rw [shiftedPrimeDivisorCount_def, shiftedPrimeDivisorCount_def]
  exact Finset.card_le_card fun p hp ↦ by
    rcases Finset.mem_filter.mp hp with ⟨hp_pr, htau⟩
    rcases Nat.mem_primesLE.mp hp_pr with ⟨hpx, hprime⟩
    exact Finset.mem_filter.mpr
      ⟨Nat.mem_primesLE.mpr ⟨hpx.trans (Nat.floor_mono hx), hprime⟩,
        htau.trans (tauInterval_mono hy hz)⟩

/-- Concrete witness: the divisors of $12$ in $(2, 5]$ are $3$ and $4$, so $\tau(12; 2, 5) = 2$. -/
theorem tauInterval_twelve_two_five : tauInterval 12 2 5 = 2 := by
  rw [tauInterval_def]
  have hset : ((12 : ℕ).divisors.filter fun d : ℕ ↦ (2 : ℝ) < (d : ℝ) ∧ (d : ℝ) ≤ 5) = {3, 4} := by
    ext d; simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨⟨hd, _⟩, hlo, hhi⟩ ↦ ?_, fun h ↦ ?_⟩
    · have : 2 < d := by exact_mod_cast hlo
      have : d ≤ 5 := by exact_mod_cast hhi
      rcases (by omega : d = 3 ∨ d = 4 ∨ d = 5) with rfl | rfl | rfl <;> omega
    · rcases h with rfl | rfl <;> exact ⟨⟨by decide, by decide⟩, by norm_num, by norm_num⟩
  rw [hset]; decide

/-- Concrete non-vacuity witness: $1 \le 12 \le 12$ and $\tau(12; 2, 5) = 2 \ge 1$, so
$H(12, 2, 5) \ge 1$. -/
theorem one_le_divisorIntervalCount_twelve : 1 ≤ divisorIntervalCount 12 2 5 := by
  rw [divisorIntervalCount_def, Nat.one_le_iff_ne_zero, Finset.card_ne_zero]
  refine ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
    ⟨by omega, (Nat.le_floor_iff (by norm_num)).mpr (by norm_num)⟩, ?_⟩⟩
  rw [tauInterval_twelve_two_five]; omega

/-- Concrete non-vacuity witness: $13 \le 15$ is prime and $13 - 1 = 12$ has a divisor in $(2, 5]$,
so $P(15, 2, 5) \ge 1$. -/
theorem one_le_shiftedPrimeDivisorCount_fifteen : 1 ≤ shiftedPrimeDivisorCount 15 2 5 := by
  rw [shiftedPrimeDivisorCount_def, Nat.one_le_iff_ne_zero, Finset.card_ne_zero]
  refine ⟨13, Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr
    ⟨(Nat.le_floor_iff (by norm_num)).mpr (by norm_num), by decide⟩, ?_⟩⟩
  change 1 ≤ tauInterval 12 2 5; rw [tauInterval_twelve_two_five]; omega

/-! ### Elementary reciprocal-square, totient-reciprocal, and divisor-sum helpers -/

private lemma sum_Ioc_inv_sq_le {M : ℕ} (hM : 1 ≤ M) (N : ℕ) :
    ∑ k ∈ Finset.Ioc M N, ((k : ℝ) ^ 2)⁻¹ ≤ (M : ℝ)⁻¹ := by
  by_cases hMN : M ≤ N
  · have hstrong : ∀ n : ℕ, M ≤ n →
        ∑ k ∈ Finset.Ioc M n, ((k : ℝ) ^ 2)⁻¹ ≤ (M : ℝ)⁻¹ - (n : ℝ)⁻¹ := by
      refine Nat.le_induction (by simp) fun n hn ih ↦ ?_
      rw [show Finset.Ioc M (n + 1) = insert (n + 1) (Finset.Ioc M n) by
        ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hstep : (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ (n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹ := by
        rw [inv_sub_inv hn_pos.ne' hn1_pos.ne',
          show ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 by push_cast; ring, one_div]
        exact inv_anti₀ (mul_pos hn_pos hn1_pos) (by push_cast; nlinarith)
      linarith
    linarith [hstrong N hMN, show (0 : ℝ) ≤ (N : ℝ)⁻¹ by positivity]
  · rw [Finset.Ioc_eq_empty_of_le (by omega), Finset.sum_empty]; positivity

private lemma card_primesLE_filter_dvd_sub_one_eq (x : ℝ) (d : ℕ) :
    ((Nat.primesLE ⌊x⌋₊).filter fun p ↦ d ∣ p - 1).card = Nat.primeCountingMod x d 1 := by
  rw [Nat.primeCountingMod_one_right]; congr 1; ext p
  rw [Finset.mem_filter, Nat.mem_primesLE, Nat.mem_primesCongrOne_iff_le_floor]
  exact ⟨fun ⟨⟨hpx, hp⟩, hdvd⟩ ↦
      ⟨hp, hpx, (Nat.isPrimeCongrOne_iff_prime_and_dvd_sub_one.mpr ⟨hp, hdvd⟩).modEq⟩,
    fun ⟨hp, hpx, hmod⟩ ↦ ⟨⟨hpx, hp⟩,
      (Nat.isPrimeCongrOne_iff_prime_and_dvd_sub_one.mp
        (Nat.isPrimeCongrOne_iff.mpr ⟨hp, hmod⟩)).2⟩⟩

private lemma div_totient_le_sum_divisors {d : ℕ} (hd : d ≠ 0) :
    (d : ℝ) / (d.totient : ℝ) ≤ ∑ a ∈ d.divisors, (2 : ℝ) ^ a.primeFactors.card / (a : ℝ) := by
  rw [Nat.div_totient_eq_prod_primeFactors hd]
  calc ∏ p ∈ d.primeFactors, (p : ℝ) / ((p : ℝ) - 1)
      ≤ ∏ p ∈ d.primeFactors, (1 + 2 / (p : ℝ)) := Finset.prod_le_prod₀
        (fun p hp ↦ by
          have : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
          exact div_nonneg (by linarith) (by linarith))
        (fun p hp ↦ by
          have : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
          rw [one_add_div (by linarith), div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith)
    _ = ∑ a ∈ d.divisors.filter Squarefree, (2 : ℝ) ^ a.primeFactors.card / (a : ℝ) :=
        Nat.prod_primeFactors_one_add_div_eq_sum_filter_squarefree 2 hd
    _ ≤ ∑ a ∈ d.divisors, (2 : ℝ) ^ a.primeFactors.card / (a : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity

private lemma sum_Icc_inv_totient_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ d ∈ Finset.Icc 1 N, (d.totient : ℝ)⁻¹ ≤
      (3 * Nat.divisorRpowBoundConst (1 / 2)) * (Real.log (N : ℝ) + 1) := by
  have h1 : ∑ d ∈ Finset.Icc 1 N, (d.totient : ℝ)⁻¹ ≤
      ∑ d ∈ Finset.Icc 1 N, ∑ a ∈ d.divisors,
        ((2 : ℝ) ^ a.primeFactors.card / (a : ℝ) ^ 2) * ((d / a : ℕ) : ℝ)⁻¹ := by
    refine Finset.sum_le_sum fun d hd ↦ ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1; have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
    calc (d.totient : ℝ)⁻¹ = ((d : ℝ) / (d.totient : ℝ)) / (d : ℝ) := by field_simp [hd_pos.ne']
      _ ≤ (∑ a ∈ d.divisors, (2 : ℝ) ^ a.primeFactors.card / (a : ℝ)) / (d : ℝ) :=
        div_le_div_of_nonneg_right (div_totient_le_sum_divisors (by omega)) hd_pos.le
      _ = ∑ a ∈ d.divisors, ((2 : ℝ) ^ a.primeFactors.card / (a : ℝ) ^ 2) *
            ((d / a : ℕ) : ℝ)⁻¹ := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun a ha ↦ ?_
        have had : a ∣ d := Nat.dvd_of_mem_divisors ha
        have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (Nat.pos_of_dvd_of_pos had hd1)
        have hq_pos : (0 : ℝ) < (d / a : ℕ) :=
          Nat.cast_pos.mpr (Nat.div_pos (Nat.le_of_dvd hd1 had) (Nat.pos_of_dvd_of_pos had hd1))
        rw [show (d : ℝ) = (a : ℝ) * ((d / a : ℕ) : ℝ) by
          exact_mod_cast (Nat.mul_div_cancel' had).symm]
        field_simp [ha_pos.ne', hq_pos.ne']
  rw [Nat.sum_Icc_sum_divisors N fun a q ↦
    ((2 : ℝ) ^ a.primeFactors.card / (a : ℝ) ^ 2) * (q : ℝ)⁻¹] at h1
  have h2 : ∑ a ∈ Finset.Icc 1 N, ∑ q ∈ Finset.Icc 1 (N / a),
      ((2 : ℝ) ^ a.primeFactors.card / (a : ℝ) ^ 2) * (q : ℝ)⁻¹ ≤
      (∑ a ∈ Finset.Icc 1 N, (2 : ℝ) ^ a.primeFactors.card / (a : ℝ) ^ 2) *
        (Real.log (N : ℝ) + 1) := by
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun a _ ↦ ?_; rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc_right (Nat.div_le_self N a)) fun _ _ _ ↦ by positivity).trans
      (Nat.sum_Icc_inv_le_log_add_one hN)) (by positivity)
  have hC : 0 < Nat.divisorRpowBoundConst (1 / 2) := Nat.divisorRpowBoundConst_pos (by norm_num)
  have ha_sum : ∑ a ∈ Finset.Icc 1 N, (2 : ℝ) ^ a.primeFactors.card / (a : ℝ) ^ 2 ≤
      3 * Nat.divisorRpowBoundConst (1 / 2) := by
    calc ∑ a ∈ Finset.Icc 1 N, (2 : ℝ) ^ a.primeFactors.card / (a : ℝ) ^ 2
        ≤ ∑ a ∈ Finset.Icc 1 N,
            Nat.divisorRpowBoundConst (1 / 2) * (1 / ((a : ℝ) * Real.sqrt a)) := by
          refine Finset.sum_le_sum fun a ha ↦ ?_
          have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
          have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha1
          have h2le : (2 : ℝ) ^ a.primeFactors.card ≤ (a.divisors.card : ℝ) := by
            exact_mod_cast Nat.two_pow_card_primeFactors_le_card_divisors (by omega)
          have htau := Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow
            (by norm_num : (0 : ℝ) < 1 / 2) a
          rw [← Real.sqrt_eq_rpow] at htau
          exact (div_le_div_of_nonneg_right (h2le.trans htau) (sq_nonneg _)).trans_eq <| by
            field_simp [ha_pos.ne', (Real.sqrt_pos.mpr ha_pos).ne']
            nlinarith [Real.mul_self_sqrt ha_pos.le]
      _ = Nat.divisorRpowBoundConst (1 / 2) *
            ∑ a ∈ Finset.Icc 1 N, 1 / ((a : ℝ) * Real.sqrt a) := (Finset.mul_sum _ _ _).symm
      _ ≤ Nat.divisorRpowBoundConst (1 / 2) * 3 :=
          mul_le_mul_of_nonneg_left (Real.sum_Icc_one_inv_mul_sqrt_le N) hC.le
      _ = 3 * Nat.divisorRpowBoundConst (1 / 2) := by ring
  exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right ha_sum
    (add_nonneg (Real.log_natCast_nonneg N) zero_le_one)))

private lemma card_divisors_le_two_mul_filter_le_sqrt {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hnx : (n : ℝ) ≤ x) :
    n.divisors.card ≤ 2 * (n.divisors.filter fun d ↦ d ≤ ⌊Real.sqrt x⌋₊).card := by
  have hx_nn : 0 ≤ x := (Nat.cast_nonneg n).trans hnx
  have hsplit := (Finset.card_filter_add_card_filter_not (s := n.divisors)
    (fun d ↦ d ≤ ⌊Real.sqrt x⌋₊)).symm
  have hgt : (n.divisors.filter fun d ↦ ¬ d ≤ ⌊Real.sqrt x⌋₊).card ≤
      (n.divisors.filter fun d ↦ d ≤ ⌊Real.sqrt x⌋₊).card := Finset.card_le_card_of_injOn
    (fun d ↦ n / d)
    (fun d hd ↦ by
      simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hd ⊢
      rcases hd with ⟨⟨hdn, hn0⟩, hnotle⟩
      refine ⟨⟨Nat.div_dvd_of_dvd hdn, hn0⟩, (Nat.le_floor_iff (Real.sqrt_nonneg x)).mpr ?_⟩
      have hd_gt : Real.sqrt x < (d : ℝ) := (Nat.lt_floor_add_one (Real.sqrt x)).trans_le
        (by exact_mod_cast (by omega : ⌊Real.sqrt x⌋₊ + 1 ≤ d))
      have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr ((Nat.cast_pos.mpr hn).trans_le hnx)
      have hmul : ((n / d : ℕ) : ℝ) * (d : ℝ) = (n : ℝ) := by exact_mod_cast Nat.div_mul_cancel hdn
      nlinarith [Real.mul_self_sqrt hx_nn])
    (fun d₁ hd₁ d₂ hd₂ heq ↦ by
      simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hd₁ hd₂
      dsimp only at heq
      have h1 := Nat.div_mul_cancel hd₁.1.1; have h2 := Nat.div_mul_cancel hd₂.1.1; rw [heq] at h1
      exact Nat.eq_of_mul_eq_mul_left
        (Nat.div_pos (Nat.le_of_dvd hn hd₂.1.1) (Nat.pos_of_dvd_of_pos hd₂.1.1 hn))
        (h1.trans h2.symm))
  omega

private lemma sum_primesLE_card_divisors_sub_one_le {x : ℝ} (hx : 16 ≤ x) :
    ∑ p ∈ Nat.primesLE ⌊x⌋₊, ((p - 1).divisors.card : ℝ) ≤
      (216 * Nat.divisorRpowBoundConst (1 / 2)) * x := by
  have hx_pos : 0 < x := by linarith
  have hsq_ge : 4 ≤ Real.sqrt x := by
    rw [show (4 : ℝ) = Real.sqrt 16 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hx
  have hfl_sq_ge : 1 ≤ ⌊Real.sqrt x⌋₊ := (Nat.one_le_floor_iff _).mpr (by linarith)
  have hlogx_gt : 1 < Real.log x := by
    have he : Real.exp 1 < 16 := by linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) (he.trans_le hx)
  have h1 : ∑ p ∈ Nat.primesLE ⌊x⌋₊, ((p - 1).divisors.card : ℝ) ≤
      2 * ∑ d ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊, (Nat.primeCountingMod x d 1 : ℝ) := by
    calc ∑ p ∈ Nat.primesLE ⌊x⌋₊, ((p - 1).divisors.card : ℝ)
        ≤ ∑ p ∈ Nat.primesLE ⌊x⌋₊,
            2 * ∑ d ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊, (if d ∣ p - 1 then (1 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          rcases Nat.mem_primesLE.mp hp with ⟨hpx, hprime⟩; have hp2 : 2 ≤ p := hprime.two_le
          have hcard := card_divisors_le_two_mul_filter_le_sqrt (by omega : 1 ≤ p - 1)
            (((Nat.cast_le.mpr (by omega : p - 1 ≤ p)).trans (Nat.cast_le.mpr hpx)).trans
              (Nat.floor_le hx_pos.le))
          rw [show (p - 1).divisors.filter (fun d ↦ d ≤ ⌊Real.sqrt x⌋₊) =
              (Finset.Icc 1 ⌊Real.sqrt x⌋₊).filter (fun d ↦ d ∣ p - 1) by
            ext d; simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
            exact ⟨fun ⟨⟨hd, _⟩, hle⟩ ↦ ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega), hle⟩, hd⟩,
              fun ⟨⟨_, hle⟩, hd⟩ ↦ ⟨⟨hd, by omega⟩, hle⟩⟩] at hcard
          have hcard_r : ((p - 1).divisors.card : ℝ) ≤
              2 * (((Finset.Icc 1 ⌊Real.sqrt x⌋₊).filter (fun d ↦ d ∣ p - 1)).card : ℝ) := by
            exact_mod_cast hcard
          simpa [Finset.sum_boole] using hcard_r
      _ = 2 * ∑ d ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊,
            ∑ p ∈ Nat.primesLE ⌊x⌋₊, (if d ∣ p - 1 then (1 : ℝ) else 0) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ = 2 * ∑ d ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊, (Nat.primeCountingMod x d 1 : ℝ) := by
          congr 1; refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
            card_primesLE_filter_dvd_sub_one_eq x d]
  have hbt : ∑ d ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊, (Nat.primeCountingMod x d 1 : ℝ) ≤
      (18 * x / Real.log x) * ∑ d ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊, (d.totient : ℝ)⁻¹ := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun d hd ↦ ?_
    rcases Finset.mem_Icc.mp hd with ⟨hd1, hd_le⟩; have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
    have hd_le_sq : (d : ℝ) ≤ Real.sqrt x :=
      (Nat.cast_le.mpr hd_le).trans (Nat.floor_le (Real.sqrt_nonneg x))
    have hsq2 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
    have hlog_xd : (1 / 2 : ℝ) * Real.log x ≤ Real.log (x / (d : ℝ)) := by
      rw [show (1 / 2 : ℝ) * Real.log x = Real.log (Real.sqrt x) by
        rw [Real.log_sqrt hx_pos.le]; ring]
      exact Real.log_le_log (by linarith) ((le_div_iff₀ hd_pos).mpr (by nlinarith))
    have htot_pos : (0 : ℝ) < d.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hd1)
    calc (Nat.primeCountingMod x d 1 : ℝ)
        ≤ 9 * (x / ((d.totient : ℝ) * Real.log (x / (d : ℝ)))) :=
          Nat.primeCountingMod_le_nine_mul_div hd1 1 (hd_le_sq.trans_lt (by nlinarith))
      _ ≤ 9 * (x / ((d.totient : ℝ) * ((1 / 2 : ℝ) * Real.log x))) := by gcongr
      _ = 18 * x / Real.log x * (d.totient : ℝ)⁻¹ := by
          field_simp [htot_pos.ne', (by linarith : 0 < Real.log x).ne']; ring
  have hlog_fl : Real.log (⌊Real.sqrt x⌋₊ : ℝ) + 1 ≤ 2 * Real.log x := by
    have hle := Real.log_le_log (by exact_mod_cast hfl_sq_ge) (Nat.floor_le (Real.sqrt_nonneg x))
    rw [Real.log_sqrt hx_pos.le] at hle; linarith
  have hC_pos : 0 < Nat.divisorRpowBoundConst (1 / 2) := Nat.divisorRpowBoundConst_pos (by norm_num)
  calc
    ∑ p ∈ Nat.primesLE ⌊x⌋₊, ((p - 1).divisors.card : ℝ)
      ≤ 2 * ((18 * x / Real.log x) *
          ((3 * Nat.divisorRpowBoundConst (1 / 2)) * (2 * Real.log x))) := by
        have htot_le := (sum_Icc_inv_totient_le hfl_sq_ge).trans
          (mul_le_mul_of_nonneg_left hlog_fl (by positivity))
        linarith [hbt.trans (mul_le_mul_of_nonneg_left htot_le (by positivity))]
    _ = (216 * Nat.divisorRpowBoundConst (1 / 2)) * x := by
        field_simp [(by linarith : 0 < Real.log x).ne']; ring

/-! ### Rankin-trick Euler product and log-weighted totient-reciprocal bounds -/

private lemma sum_Icc_two_div_pow_le (N : ℕ) {q : ℕ} (hq : 2 ≤ q) :
    ∑ a ∈ Finset.Icc 2 N, (a : ℝ) / (q : ℝ) ^ (a - 1) ≤ 6 / (q : ℝ) := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < q := by linarith
  have htele : ∀ n : ℕ, ∑ j ∈ Finset.range n, ((j : ℝ) + 2) / (2 : ℝ) ^ j ≤ 6 := fun n ↦ by
    have heq : ∀ m : ℕ, ∑ j ∈ Finset.range m, ((j : ℝ) + 2) / (2 : ℝ) ^ j =
        6 - (2 * (m : ℝ) + 6) / (2 : ℝ) ^ m := fun m ↦ by
      induction m with
      | zero => norm_num
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]; push_cast; rw [pow_succ]
        field_simp [(by positivity : (2 : ℝ) ^ m ≠ 0)]; ring
    rw [heq n]; linarith [show (0 : ℝ) ≤ (2 * (n : ℝ) + 6) / (2 : ℝ) ^ n by positivity]
  by_cases hN : 2 ≤ N
  · rw [show Finset.Icc 2 N = (Finset.range (N - 1)).image (· + 2) by
      ext a; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨h2, hle⟩ ↦ ⟨a - 2, by omega, by omega⟩, by rintro ⟨j, hj, rfl⟩; omega⟩,
      Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
    calc ∑ j ∈ Finset.range (N - 1), ((j + 2 : ℕ) : ℝ) / (q : ℝ) ^ (j + 2 - 1)
        ≤ ∑ j ∈ Finset.range (N - 1), (1 / (q : ℝ)) * (((j : ℝ) + 2) / (2 : ℝ) ^ j) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [show j + 2 - 1 = j + 1 by omega, pow_succ]; push_cast
          rw [one_div, inv_mul_eq_div, div_div, mul_comm ((2 : ℝ) ^ j), mul_comm ((q : ℝ) ^ j)]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hq2 j) hq_pos.le)
      _ = (1 / (q : ℝ)) * ∑ j ∈ Finset.range (N - 1), ((j : ℝ) + 2) / (2 : ℝ) ^ j :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (1 / (q : ℝ)) * 6 := mul_le_mul_of_nonneg_left (htele (N - 1)) (by positivity)
      _ = 6 / (q : ℝ) := by ring
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity

private lemma sum_Icc_one_inv_totient_prime_pow_le (E : ℕ) {q : ℕ} (hq : q.Prime) :
    ∑ e ∈ Finset.Icc 1 E, ((q ^ e).totient : ℝ)⁻¹ ≤ (q : ℝ) / ((q : ℝ) - 1) ^ 2 := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
  have hq_pos : (0 : ℝ) < q := by linarith
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hgeom : ∑ j ∈ Finset.range E, ((q : ℝ)⁻¹) ^ j ≤ (q : ℝ) / ((q : ℝ) - 1) := by
    have hne : (q : ℝ)⁻¹ ≠ 1 := fun h ↦ by
      linarith [show (q : ℝ) = 1 by simpa using congr_arg Inv.inv h]
    rw [geom_sum_eq hne,
      show ((q : ℝ)⁻¹ ^ E - 1) / ((q : ℝ)⁻¹ - 1) = (1 - (q : ℝ)⁻¹ ^ E) / (1 - (q : ℝ)⁻¹) by
        rw [← neg_sub 1 ((q : ℝ)⁻¹ ^ E), ← neg_sub 1 (q : ℝ)⁻¹, neg_div_neg_eq],
      show 1 - (q : ℝ)⁻¹ = ((q : ℝ) - 1) / (q : ℝ) by field_simp [hq_pos.ne'],
      div_div_eq_mul_div, mul_comm, div_eq_mul_inv]
    have hle1 : 1 - (q : ℝ)⁻¹ ^ E ≤ 1 := by linarith [show (0 : ℝ) ≤ (q : ℝ)⁻¹ ^ E by positivity]
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle1 hq_pos.le)
      (by positivity : 0 ≤ ((q : ℝ) - 1)⁻¹)
    linarith [show (q : ℝ) * 1 * ((q : ℝ) - 1)⁻¹ = (q : ℝ) / ((q : ℝ) - 1) by ring]
  rw [show Finset.Icc 1 E = (Finset.range E).image (· + 1) by
    ext e; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨h1, hle⟩ ↦ ⟨e - 1, by omega, by omega⟩, by rintro ⟨j, hj, rfl⟩; omega⟩,
    Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
  calc ∑ j ∈ Finset.range E, ((q ^ (j + 1)).totient : ℝ)⁻¹
      = ((q : ℝ) - 1)⁻¹ * ∑ j ∈ Finset.range E, ((q : ℝ)⁻¹) ^ j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Nat.totient_prime_pow hq (by omega), Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_pow,
          Nat.cast_sub hq.one_le, Nat.cast_one, inv_pow, mul_inv, mul_comm]
    _ ≤ ((q : ℝ) - 1)⁻¹ * ((q : ℝ) / ((q : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = (q : ℝ) / ((q : ℝ) - 1) ^ 2 := by field_simp [hq1_pos.ne']

private lemma strip_prime_pow_spec {q E r : ℕ} {P : Finset ℕ} (hq : q.Prime) (hr1 : 1 ≤ r)
    (hr_pf : r.primeFactors ⊆ insert q P) (hr_exp : ∀ p ∈ r.primeFactors, r.factorization p ≤ E) :
    let s := r / q ^ (r.factorization q)
    1 ≤ s ∧ s.primeFactors ⊆ P ∧ (∀ p ∈ s.primeFactors, s.factorization p ≤ E) ∧
      (q ^ (r.factorization q)).Coprime s ∧ q ^ (r.factorization q) * s = r := by
  intro s; have hr0 : r ≠ 0 := by omega
  have hdvd : q ^ (r.factorization q) ∣ r := Nat.ordProj_dvd r q
  have hmul : q ^ (r.factorization q) * s = r := Nat.mul_div_cancel' hdvd
  have hs1 : 1 ≤ s := Nat.div_pos (Nat.le_of_dvd hr1 hdvd) (Nat.pow_pos hq.pos)
  have hndvd : ¬ q ∣ s := fun hqs ↦ by
    have h1 := mul_dvd_mul_left (q ^ (r.factorization q)) hqs; rw [← pow_succ, hmul] at h1
    have := (hq.pow_dvd_iff_le_factorization hr0).mp h1; omega
  have hsub_r : s.primeFactors ⊆ r.primeFactors := fun p hp ↦ by
    rcases Nat.mem_primeFactors.mp hp with ⟨hpp, hp_dvd, _⟩
    exact Nat.mem_primeFactors.mpr ⟨hpp, hp_dvd.trans (Nat.div_dvd_of_dvd hdvd), hr0⟩
  exact ⟨hs1, fun p hp ↦ (Finset.mem_insert.mp (hr_pf (hsub_r hp))).resolve_left fun hEq ↦
      hndvd (hEq ▸ Nat.dvd_of_mem_primeFactors hp),
    fun p hp ↦ ((Nat.factorization_le_iff_dvd (by omega) hr0).mpr
      (Nat.div_dvd_of_dvd hdvd) p).trans (hr_exp p (hsub_r hp)),
    (hq.coprime_iff_not_dvd.mpr hndvd).pow_left _, hmul⟩

private lemma sum_rpow_omega_div_totient_le_prod {α : ℝ} (hα : 0 ≤ α) (E : ℕ) :
    ∀ (P : Finset ℕ), (∀ q ∈ P, q.Prime) →
      ∀ (S : Finset ℕ), (∀ r ∈ S, 1 ≤ r) →
        (∀ r ∈ S, r.primeFactors ⊆ P) →
        (∀ r ∈ S, ∀ q ∈ r.primeFactors, r.factorization q ≤ E) →
        ∑ r ∈ S, α ^ r.primeFactors.card / (r.totient : ℝ) ≤
          ∏ q ∈ P, (1 + α * ((q : ℝ) / ((q : ℝ) - 1) ^ 2)) := by
  intro P
  induction P using Finset.induction_on with
  | empty =>
    intro _ S hS_pos hS_pf _
    have hsub : S ⊆ {1} := fun r hr ↦ by
      rw [Finset.mem_singleton]; have h1 := hS_pos r hr
      have hpf : r.primeFactors = ∅ := Finset.subset_empty.mp (hS_pf r hr)
      by_contra hne
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
      exact Finset.notMem_empty p (hpf ▸ Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩)
    calc ∑ r ∈ S, α ^ r.primeFactors.card / (r.totient : ℝ)
        ≤ ∑ r ∈ ({1} : Finset ℕ), α ^ r.primeFactors.card / (r.totient : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ = ∏ q ∈ (∅ : Finset ℕ), (1 + α * ((q : ℝ) / ((q : ℝ) - 1) ^ 2)) := by simp
  | @insert q P hqP ih =>
    intro hP_prime S hS_pos hS_pf hS_exp
    have hq_pr : q.Prime := hP_prime q (Finset.mem_insert_self q P)
    let strip (r : ℕ) : ℕ := r / q ^ (r.factorization q)
    let S' : Finset ℕ := S.image strip
    have hspec : ∀ r ∈ S, _ := fun r hr ↦
      strip_prime_pow_spec hq_pr (hS_pos r hr) (hS_pf r hr) (hS_exp r hr)
    have hmaps : ∀ r ∈ S, r.factorization q ∈ Finset.range (E + 1) := fun r hr ↦ by
      rw [Finset.mem_range]
      by_cases hqr : q ∈ r.primeFactors
      · exact Nat.lt_succ_of_le (hS_exp r hr q hqr)
      · have hr0 : r ≠ 0 := by have := hS_pos r hr; omega
        have : r.factorization q = 0 := by
          by_contra hne
          exact hqr (Nat.mem_primeFactors.mpr
            ⟨hq_pr, (hq_pr.dvd_iff_one_le_factorization hr0).mpr (by omega), hr0⟩)
        omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps,
      show Finset.range (E + 1) = insert 0 (Finset.Icc 1 E) by
        ext e; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp)]
    let T : ℝ := ∑ s ∈ S', α ^ s.primeFactors.card / (s.totient : ℝ)
    have h0 : ∑ r ∈ S.filter (fun r ↦ r.factorization q = 0),
        α ^ r.primeFactors.card / (r.totient : ℝ) ≤ T :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun r hr ↦ by
        rcases Finset.mem_filter.mp hr with ⟨hrS, hf0⟩
        exact Finset.mem_image.mpr ⟨r, hrS, by simp [strip, hf0]⟩) fun _ _ _ ↦ by positivity
    have he_bound : ∀ e ∈ Finset.Icc 1 E,
        ∑ r ∈ S.filter (fun r ↦ r.factorization q = e),
          α ^ r.primeFactors.card / (r.totient : ℝ) ≤ (α / ((q ^ e).totient : ℝ)) * T := by
      intro e he; have he1 : 1 ≤ e := (Finset.mem_Icc.mp he).1; rw [Finset.mul_sum]
      let F := S.filter (fun r ↦ r.factorization q = e)
      have hinj : Set.InjOn strip (F : Set ℕ) := fun r₁ hr₁ r₂ hr₂ hEq ↦ by
        rcases Finset.mem_filter.mp hr₁ with ⟨h1S, hf1⟩
        rcases Finset.mem_filter.mp hr₂ with ⟨h2S, hf2⟩
        dsimp only [strip] at hEq
        rw [← (hspec r₁ h1S).2.2.2.2, ← (hspec r₂ h2S).2.2.2.2, hf1, hf2]
        rw [hf1, hf2] at hEq; rw [hEq]
      let g (s : ℕ) : ℝ := (α / ((q ^ e).totient : ℝ)) * (α ^ s.primeFactors.card / (s.totient : ℝ))
      calc ∑ r ∈ F, α ^ r.primeFactors.card / (r.totient : ℝ)
          = ∑ r ∈ F, g (strip r) := Finset.sum_congr rfl fun r hr ↦ by
            rcases Finset.mem_filter.mp hr with ⟨hrS, hfe⟩
            obtain ⟨_, hspf, _, hcop, hmul⟩ := hspec r hrS
            have htot : r.totient = (q ^ e).totient * (strip r).totient := by
              dsimp only [strip]; (conv_lhs => rw [← hmul]); rw [Nat.totient_mul hcop, hfe]
            have hpf : r.primeFactors = insert q (strip r).primeFactors := by
              dsimp only [strip]; conv_lhs => rw [← hmul]
              rw [hcop.primeFactors_mul, hfe, Nat.primeFactors_pow q (by omega),
                hq_pr.primeFactors, Finset.singleton_union]
            dsimp only [g]
            rw [hpf, Finset.card_insert_of_notMem (fun hm ↦ hqP (hspf hm)), htot,
              pow_succ, Nat.cast_mul]; ring
        _ = ∑ s ∈ F.image strip, g s :=
            (Finset.sum_image (f := g) (fun r₁ hr₁ r₂ hr₂ h ↦ hinj hr₁ hr₂ h)).symm
        _ ≤ ∑ s ∈ S', g s := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.image_subset_image (Finset.filter_subset _ _)) fun _ _ _ ↦ by positivity
    have hsum_e : ∑ e ∈ Finset.Icc 1 E,
        ∑ r ∈ S.filter (fun r ↦ r.factorization q = e),
          α ^ r.primeFactors.card / (r.totient : ℝ) ≤ (α * ((q : ℝ) / ((q : ℝ) - 1) ^ 2)) * T := by
      have hT_nn : 0 ≤ T := Finset.sum_nonneg fun _ _ ↦ by positivity
      calc _ ≤ ∑ e ∈ Finset.Icc 1 E, (α / ((q ^ e).totient : ℝ)) * T := Finset.sum_le_sum he_bound
        _ = (α * ∑ e ∈ Finset.Icc 1 E, ((q ^ e).totient : ℝ)⁻¹) * T := by
            rw [← Finset.sum_mul]; congr 1; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ (α * ((q : ℝ) / ((q : ℝ) - 1) ^ 2)) * T := by
            gcongr; exact sum_Icc_one_inv_totient_prime_pow_le E hq_pr
    have hT_le : T ≤ ∏ p ∈ P, (1 + α * ((p : ℝ) / ((p : ℝ) - 1) ^ 2)) :=
      ih (fun p hp ↦ hP_prime p (Finset.mem_insert_of_mem hp)) S'
        (fun s hs ↦ by rcases Finset.mem_image.mp hs with ⟨r, hr, rfl⟩; exact (hspec r hr).1)
        (fun s hs ↦ by rcases Finset.mem_image.mp hs with ⟨r, hr, rfl⟩; exact (hspec r hr).2.1)
        (fun s hs ↦ by rcases Finset.mem_image.mp hs with ⟨r, hr, rfl⟩; exact (hspec r hr).2.2.1)
    rw [Finset.prod_insert hqP]
    exact (_root_.add_le_add h0 hsum_e).trans
      ((by ring : T + α * ((q : ℝ) / ((q : ℝ) - 1) ^ 2) * T =
        (1 + α * ((q : ℝ) / ((q : ℝ) - 1) ^ 2)) * T) ▸
        mul_le_mul_of_nonneg_left hT_le (by positivity))

private lemma sum_Icc_filter_omega_le_inv_totient_le {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {N : ℕ} (hN : 2 ≤ N) (K : ℕ) :
    ∑ r ∈ (Finset.Icc 1 N).filter (fun r ↦ r.primeFactors.card ≤ K), (r.totient : ℝ)⁻¹ ≤
      Real.exp (22 * α) * (α⁻¹) ^ K * (Real.log (N : ℝ)) ^ α := by
  let R := (Finset.Icc 1 N).filter (fun r ↦ r.primeFactors.card ≤ K)
  have hrankin : ∑ r ∈ R, (r.totient : ℝ)⁻¹ ≤
      (α⁻¹) ^ K * ∑ r ∈ R, α ^ r.primeFactors.card / (r.totient : ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun r hr ↦ ?_
    have h1 : 1 ≤ (α⁻¹) ^ K * α ^ r.primeFactors.card :=
      (by rw [← mul_pow, inv_mul_cancel₀ hα0.ne', one_pow] : (1 : ℝ) = (α⁻¹) ^ K * α ^ K).trans_le
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hα0.le hα1 (Finset.mem_filter.mp hr).2)
          (by positivity))
    calc (r.totient : ℝ)⁻¹ = 1 * (r.totient : ℝ)⁻¹ := (one_mul _).symm
      _ ≤ ((α⁻¹) ^ K * α ^ r.primeFactors.card) * (r.totient : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (α⁻¹) ^ K * (α ^ r.primeFactors.card / (r.totient : ℝ)) := by ring
  have hprod_le : ∑ r ∈ R, α ^ r.primeFactors.card / (r.totient : ℝ) ≤
      ∏ q ∈ Nat.primesLE N, (1 + α * ((q : ℝ) / ((q : ℝ) - 1) ^ 2)) :=
    sum_rpow_omega_div_totient_le_prod hα0.le N (Nat.primesLE N)
      (fun _ hq ↦ Nat.prime_of_mem_primesLE hq) R
      (fun _ hr ↦ (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1)
      (fun r hr p hp ↦ by
        rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1 with ⟨hr1, hrN⟩
        exact Nat.mem_primesLE.mpr
          ⟨(Nat.le_of_dvd hr1 (Nat.dvd_of_mem_primeFactors hp)).trans hrN,
            Nat.prime_of_mem_primeFactors hp⟩)
      (fun r hr q hq ↦ by
        rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1 with ⟨hr1, hrN⟩
        have h1 : r.factorization q ≤ 2 ^ (r.factorization q) := Nat.lt_two_pow_self.le
        have h2 := Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hq).two_le (r.factorization q)
        have h3 := Nat.le_of_dvd hr1 (Nat.ordProj_dvd r q)
        omega)
  have hexp_bound : ∏ q ∈ Nat.primesLE N, (1 + α * ((q : ℝ) / ((q : ℝ) - 1) ^ 2)) ≤
      Real.exp (22 * α) * (Real.log (N : ℝ)) ^ α := by
    have h1 : ∏ q ∈ Nat.primesLE N, (1 + α * ((q : ℝ) / ((q : ℝ) - 1) ^ 2)) ≤
        Real.exp (∑ q ∈ Nat.primesLE N, α * ((q : ℝ) / ((q : ℝ) - 1) ^ 2)) := by
      rw [Real.exp_sum]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun q _ ↦
        by linarith [Real.add_one_le_exp (α * ((q : ℝ) / ((q : ℝ) - 1) ^ 2))]
    have hsum : ∑ q ∈ Nat.primesLE N, α * ((q : ℝ) / ((q : ℝ) - 1) ^ 2) ≤
        22 * α + α * Real.log (Real.log (N : ℝ)) := by
      calc
        ∑ q ∈ Nat.primesLE N, α * ((q : ℝ) / ((q : ℝ) - 1) ^ 2)
          ≤ ∑ q ∈ Nat.primesLE N, α * ((q : ℝ)⁻¹ + 8 * ((q : ℝ) ^ 2)⁻¹) :=
            Finset.sum_le_sum fun q hq ↦ mul_le_mul_of_nonneg_left (by
              have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (Nat.prime_of_mem_primesLE hq).two_le
              have hq_pos : (0 : ℝ) < q := by linarith
              have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
              rw [show (q : ℝ)⁻¹ + 8 * ((q : ℝ) ^ 2)⁻¹ = ((q : ℝ) + 8) / (q : ℝ) ^ 2 by
                field_simp [hq_pos.ne'],
                div_le_div_iff₀ (sq_pos_of_pos hq1_pos) (sq_pos_of_pos hq_pos)]
              nlinarith [sq_nonneg ((q : ℝ) - 2)]) hα0.le
        _ = α * ((∑ q ∈ Nat.primesLE N, (q : ℝ)⁻¹) +
              8 * ∑ q ∈ Nat.primesLE N, ((q : ℝ) ^ 2)⁻¹) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ α * ((Real.log (Real.log (N : ℝ)) + 6) + 8 * 2) := by
            gcongr
            · exact Nat.sum_primesLE_inv_le hN
            · exact ArithmeticFunction.sum_primesLE_inv_sq_le_two N
        _ = 22 * α + α * Real.log (Real.log (N : ℝ)) := by ring
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    calc ∏ q ∈ Nat.primesLE N, (1 + α * ((q : ℝ) / ((q : ℝ) - 1) ^ 2))
        ≤ Real.exp (22 * α + α * Real.log (Real.log (N : ℝ))) := h1.trans (Real.exp_le_exp.mpr hsum)
      _ = Real.exp (22 * α) * (Real.log (N : ℝ)) ^ α := by
          rw [Real.exp_add, mul_comm α, Real.rpow_def_of_pos hlogN_pos]
  calc ∑ r ∈ R, (r.totient : ℝ)⁻¹
      ≤ (α⁻¹) ^ K * (Real.exp (22 * α) * (Real.log (N : ℝ)) ^ α) :=
        hrankin.trans (mul_le_mul_of_nonneg_left (hprod_le.trans hexp_bound) (by positivity))
    _ = Real.exp (22 * α) * (α⁻¹) ^ K * (Real.log (N : ℝ)) ^ α := by ring

private lemma sum_primes_Ioc_log_div_pred_le {y z : ℝ} (hy : 0 < y) (hyz : y ≤ z) :
    ∑ q ∈ (Nat.primesLE ⌊z⌋₊).filter (fun q : ℕ ↦ y < (q : ℝ)),
        Real.log (q : ℝ) / ((q : ℝ) - 1) ≤ 2 * (Real.log (z / y) + 14) := by
  have hz_pos : 0 < z := hy.trans_le hyz
  have hlog_zy_nn : 0 ≤ Real.log (z / y) := Real.log_nonneg ((one_le_div hy).mpr hyz)
  have h2 : ∑ q ∈ (Nat.primesLE ⌊z⌋₊).filter (fun q : ℕ ↦ y < (q : ℝ)),
      Real.log (q : ℝ) / ((q : ℝ) - 1) ≤
      2 * ∑ q ∈ (Nat.primesLE ⌊z⌋₊).filter (fun q : ℕ ↦ y < (q : ℝ)),
        Real.log (q : ℝ) / (q : ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun q hq ↦ ?_
    have hq2 : (2 : ℝ) ≤ q := by
      exact_mod_cast (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hq).1).two_le
    rw [mul_div_assoc', div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [Real.log_natCast_nonneg q]
  refine h2.trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  by_cases hz1 : z < 1
  · have hemp : Nat.primesLE ⌊z⌋₊ = ∅ := by
      rw [Nat.floor_eq_zero.mpr hz1, Finset.eq_empty_iff_forall_notMem]
      intro q hq; have := (Nat.mem_primesLE.mp hq).1
      have := (Nat.mem_primesLE.mp hq).2.two_le; omega
    rw [hemp, Finset.filter_empty, Finset.sum_empty]; linarith
  · push Not at hz1
    by_cases hy1 : y < 1
    · have hsub := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset (fun q : ℕ ↦ y < (q : ℝ)) (Nat.primesLE ⌊z⌋₊))
        (fun q _ _ ↦ div_nonneg (Real.log_natCast_nonneg q) (Nat.cast_nonneg q))
      have hm := (abs_le.mp
        (ArithmeticFunction.abs_sum_primesLE_log_div_sub_log_le_of_one_le hz1)).2
      have hlog_le : Real.log z ≤ Real.log (z / y) :=
        Real.log_le_log hz_pos ((le_div_iff₀ hy).mpr (by nlinarith))
      linarith
    · push Not at hy1
      have hsdiff : (Nat.primesLE ⌊z⌋₊).filter (fun q : ℕ ↦ y < (q : ℝ)) =
          Nat.primesLE ⌊z⌋₊ \ Nat.primesLE ⌊y⌋₊ := by
        ext q; simp only [Finset.mem_filter, Finset.mem_sdiff, Nat.mem_primesLE]
        refine ⟨fun ⟨⟨hqz, hqp⟩, hyq⟩ ↦ ⟨⟨hqz, hqp⟩, fun ⟨hqy, _⟩ ↦
            by linarith [(Nat.cast_le.mpr hqy).trans (Nat.floor_le hy.le)]⟩,
          fun ⟨⟨hqz, hqp⟩, hnot⟩ ↦ ⟨⟨hqz, hqp⟩, by
            by_contra hle; push Not at hle; exact hnot ⟨(Nat.le_floor_iff hy.le).mpr hle, hqp⟩⟩⟩
      have hsub_pr : Nat.primesLE ⌊y⌋₊ ⊆ Nat.primesLE ⌊z⌋₊ := fun q hq ↦
        Nat.mem_primesLE.mpr
          ⟨(Nat.mem_primesLE.mp hq).1.trans (Nat.floor_mono hyz), (Nat.mem_primesLE.mp hq).2⟩
      rw [hsdiff, Finset.sum_sdiff_eq_sub hsub_pr, Real.log_div hz_pos.ne' hy.ne']
      have hmz := (abs_le.mp
        (ArithmeticFunction.abs_sum_primesLE_log_div_sub_log_le_of_one_le hz1)).2
      have hmy := (abs_le.mp
        (ArithmeticFunction.abs_sum_primesLE_log_div_sub_log_le_of_one_le hy1)).1
      linarith

private lemma sum_Ioc_filter_omega_part1_le {y z : ℝ} (hy_pos : 0 < y) (hyz : y ≤ z) (K : ℕ) :
    let M := (Finset.Icc 1 ⌊z⌋₊).filter (fun m : ℕ ↦ y < (m : ℝ) ∧ m.primeFactors.card ≤ K)
    let R := (Finset.Icc 1 ⌊z⌋₊).filter (fun r ↦ r.primeFactors.card ≤ K)
    ∑ m ∈ M, ∑ q ∈ m.primeFactors.filter (fun q ↦ m.factorization q = 1),
        Real.log (q : ℝ) / (m.totient : ℝ) ≤
      (2 * (Real.log (z / y) + 14)) * ∑ r ∈ R, (r.totient : ℝ)⁻¹ := by
  intro M R; have hz_pos : 0 < z := hy_pos.trans_le hyz
  let S₁ : Finset (Σ _ : ℕ, ℕ) :=
    M.sigma fun m ↦ m.primeFactors.filter (fun q ↦ m.factorization q = 1)
  let T₁ : Finset (Σ _ : ℕ, ℕ) :=
    R.sigma fun r ↦ (Nat.primesLE ⌊z / (r : ℝ)⌋₊).filter (fun q : ℕ ↦ y / (r : ℝ) < (q : ℝ))
  let φ₁ : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun p ↦ ⟨p.1 / p.2, p.2⟩
  let g₁ : (Σ _ : ℕ, ℕ) → ℝ :=
    fun p ↦ (p.1.totient : ℝ)⁻¹ * (Real.log (p.2 : ℝ) / ((p.2 : ℝ) - 1))
  have hφ₁_mem : ∀ p ∈ S₁, φ₁ p ∈ T₁ := fun ⟨m, q⟩ hp ↦ by
    rcases Finset.mem_sigma.mp hp with ⟨hmM, hqf⟩; dsimp only at hmM hqf
    rcases Finset.mem_filter.mp hmM with ⟨hmI, hm_gt, hm_ω⟩
    rcases Finset.mem_Icc.mp hmI with ⟨hm1, hmz⟩; rcases Finset.mem_filter.mp hqf with ⟨hqpf, _⟩
    have hq_pr := Nat.prime_of_mem_primeFactors hqpf; have hqdvd := Nat.dvd_of_mem_primeFactors hqpf
    have hr1 : 1 ≤ m / q := Nat.div_pos (Nat.le_of_dvd hm1 hqdvd) hq_pr.pos
    have hr_pos : (0 : ℝ) < ((m / q : ℕ) : ℝ) := Nat.cast_pos.mpr hr1
    have hmul_r : (q : ℝ) * ((m / q : ℕ) : ℝ) = (m : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' hqdvd
    refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hr1, (Nat.div_le_self m q).trans hmz⟩, (Finset.card_le_card fun p hp ↦ by
        rcases Nat.mem_primeFactors.mp hp with ⟨hpp, hpd, _⟩
        exact Nat.mem_primeFactors.mpr ⟨hpp, hpd.trans (Nat.div_dvd_of_dvd hqdvd), by omega⟩).trans
        hm_ω⟩, Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff (by positivity)).mpr
        ((le_div_iff₀ hr_pos).mpr (hmul_r.trans_le ((Nat.cast_le.mpr hmz).trans
          (Nat.floor_le hz_pos.le)))), hq_pr⟩, (div_lt_iff₀ hr_pos).mpr (hmul_r ▸ hm_gt)⟩⟩
  have hφ₁_inj : Set.InjOn φ₁ (S₁ : Set (Σ _ : ℕ, ℕ)) := fun ⟨m₁, q₁⟩ h₁ ⟨m₂, q₂⟩ h₂ hEq ↦ by
    have hq_eq : q₁ = q₂ := by simpa [φ₁] using congrArg Sigma.snd hEq
    have hr_eq : m₁ / q₁ = m₂ / q₂ := by simpa [φ₁] using congrArg Sigma.fst hEq
    have h1d : q₁ ∣ m₁ :=
      Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_sigma.mp h₁).2).1
    have h2d : q₂ ∣ m₂ :=
      Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_sigma.mp h₂).2).1
    subst hq_eq
    have hm_eq : m₁ = m₂ := by rw [← Nat.mul_div_cancel' h1d, hr_eq, Nat.mul_div_cancel' h2d]
    subst hm_eq; rfl
  have hφ₁_val : ∀ p ∈ S₁, Real.log (p.2 : ℝ) / (p.1.totient : ℝ) = g₁ (φ₁ p) := fun ⟨m, q⟩ hp ↦ by
    rcases Finset.mem_sigma.mp hp with ⟨hmM, hqf⟩; dsimp only at hmM hqf
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmM).1).1
    rcases Finset.mem_filter.mp hqf with ⟨hqpf, hqfac1⟩
    have hq_pr := Nat.prime_of_mem_primeFactors hqpf; have hqdvd := Nat.dvd_of_mem_primeFactors hqpf
    have hr_mul : q * (m / q) = m := Nat.mul_div_cancel' hqdvd
    have hndvd : ¬ q ∣ m / q := fun hq2 ↦ by
      have hd2 : q ^ 2 ∣ m := by have := mul_dvd_mul_left q hq2; rwa [← sq, hr_mul] at this
      have := (hq_pr.pow_dvd_iff_le_factorization (by omega)).mp hd2; omega
    have htot : m.totient = (q - 1) * (m / q).totient := by
      conv_lhs => rw [← hr_mul]
      rw [Nat.totient_mul (hq_pr.coprime_iff_not_dvd.mpr hndvd), Nat.totient_prime hq_pr]
    have hq1_ne : ((q : ℝ) - 1) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hq_pr.ne_one)
    have hrtot_ne : ((m / q).totient : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
      (Nat.totient_pos.mpr (Nat.div_pos (Nat.le_of_dvd hm1 hqdvd) hq_pr.pos)).ne'
    dsimp [g₁, φ₁]; rw [htot, Nat.cast_mul, Nat.cast_sub hq_pr.one_le, Nat.cast_one]
    field_simp [hq1_ne, hrtot_ne]
  calc ∑ m ∈ M, ∑ q ∈ m.primeFactors.filter (fun q ↦ m.factorization q = 1),
        Real.log (q : ℝ) / (m.totient : ℝ)
      = ∑ p ∈ S₁, Real.log (p.2 : ℝ) / (p.1.totient : ℝ) := by dsimp [S₁]; rw [Finset.sum_sigma']
    _ = ∑ p ∈ S₁, g₁ (φ₁ p) := Finset.sum_congr rfl hφ₁_val
    _ = ∑ p ∈ S₁.image φ₁, g₁ p :=
        (Finset.sum_image (f := g₁) (fun a ha b hb h ↦ hφ₁_inj ha hb h)).symm
    _ ≤ ∑ p ∈ T₁, g₁ p := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.image_subset_iff.mpr hφ₁_mem) fun ⟨r, q⟩ hT _ ↦ by
          have hq2 : (2 : ℝ) ≤ q := by
            exact_mod_cast (Nat.prime_of_mem_primesLE
              (Finset.mem_filter.mp (Finset.mem_sigma.mp hT).2).1).two_le
          exact mul_nonneg (by positivity) (div_nonneg (Real.log_natCast_nonneg q) (by linarith))
    _ = ∑ r ∈ R, (r.totient : ℝ)⁻¹ *
          ∑ q ∈ (Nat.primesLE ⌊z / (r : ℝ)⌋₊).filter (fun q : ℕ ↦ y / (r : ℝ) < (q : ℝ)),
            Real.log (q : ℝ) / ((q : ℝ) - 1) := by
        rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun r _ ↦ ?_
        dsimp only [g₁]; exact (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ r ∈ R, (r.totient : ℝ)⁻¹ * (2 * (Real.log (z / y) + 14)) := by
        refine Finset.sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hr_pos : (0 : ℝ) < r :=
          Nat.cast_pos.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
        have hrat : (z / (r : ℝ)) / (y / (r : ℝ)) = z / y := by field_simp [hr_pos.ne', hy_pos.ne']
        simpa [hrat] using sum_primes_Ioc_log_div_pred_le
          (_root_.div_pos hy_pos hr_pos) (div_le_div_of_nonneg_right hyz hr_pos.le)
    _ = (2 * (Real.log (z / y) + 14)) * ∑ r ∈ R, (r.totient : ℝ)⁻¹ := by
        rw [← Finset.sum_mul, mul_comm]

private lemma sum_Ioc_filter_omega_part2_le {y z : ℝ} (K : ℕ) :
    let M := (Finset.Icc 1 ⌊z⌋₊).filter (fun m : ℕ ↦ y < (m : ℝ) ∧ m.primeFactors.card ≤ K)
    let R := (Finset.Icc 1 ⌊z⌋₊).filter (fun r ↦ r.primeFactors.card ≤ K)
    ∑ m ∈ M, ∑ q ∈ m.primeFactors.filter (fun q ↦ 2 ≤ m.factorization q),
        ((m.factorization q : ℝ) * Real.log (q : ℝ)) / (m.totient : ℝ) ≤
      (12 * (4 * Real.log 4)) * ∑ r ∈ R, (r.totient : ℝ)⁻¹ := by
  intro M R
  let S₂ : Finset (Σ _ : ℕ, ℕ) :=
    M.sigma fun m ↦ m.primeFactors.filter (fun q ↦ 2 ≤ m.factorization q)
  let Q₂ : Finset (ℕ × ℕ) := (Nat.primesLE ⌊z⌋₊) ×ˢ (Finset.Icc 2 ⌊z⌋₊)
  let T₂ : Finset (ℕ × (ℕ × ℕ)) := R ×ˢ Q₂
  let φ₂ : (Σ _ : ℕ, ℕ) → ℕ × (ℕ × ℕ) :=
    fun p ↦ (p.1 / p.2 ^ (p.1.factorization p.2), (p.2, p.1.factorization p.2))
  let g₂ : ℕ × (ℕ × ℕ) → ℝ := fun t ↦ (t.1.totient : ℝ)⁻¹ *
    (((t.2.2 : ℝ) * Real.log (t.2.1 : ℝ)) / ((t.2.1 ^ t.2.2).totient : ℝ))
  have hφ₂_mem : ∀ p ∈ S₂, φ₂ p ∈ T₂ := fun ⟨m, q⟩ hp ↦ by
    rcases Finset.mem_sigma.mp hp with ⟨hmM, hqf⟩; dsimp only at hmM hqf
    rcases Finset.mem_filter.mp hmM with ⟨hmI, _, hm_ω⟩
    rcases Finset.mem_Icc.mp hmI with ⟨hm1, hmz⟩
    rcases Finset.mem_filter.mp hqf with ⟨hqpf, hqfac2⟩
    have hq_pr := Nat.prime_of_mem_primeFactors hqpf; have hpow_dvd := Nat.ordProj_dvd m q
    have hr1 : 1 ≤ m / q ^ (m.factorization q) :=
      Nat.div_pos (Nat.le_of_dvd hm1 hpow_dvd) (Nat.pow_pos hq_pr.pos)
    have hfac_le : m.factorization q ≤ ⌊z⌋₊ := by
      have h1 : m.factorization q ≤ 2 ^ (m.factorization q) := Nat.lt_two_pow_self.le
      have h2 := Nat.pow_le_pow_left hq_pr.two_le (m.factorization q)
      have h3 := Nat.le_of_dvd hm1 hpow_dvd; omega
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hr1, (Nat.div_le_self m _).trans hmz⟩, (Finset.card_le_card fun p hp ↦ by
        rcases Nat.mem_primeFactors.mp hp with ⟨hpp, hpd, _⟩
        exact Nat.mem_primeFactors.mpr
          ⟨hpp, hpd.trans (Nat.div_dvd_of_dvd hpow_dvd), by omega⟩).trans hm_ω⟩,
      Finset.mem_product.mpr ⟨Nat.mem_primesLE.mpr
        ⟨(Nat.le_of_dvd hm1 (Nat.dvd_of_mem_primeFactors hqpf)).trans hmz, hq_pr⟩,
        Finset.mem_Icc.mpr ⟨hqfac2, hfac_le⟩⟩⟩
  have hφ₂_inj : Set.InjOn φ₂ (S₂ : Set (Σ _ : ℕ, ℕ)) := fun ⟨m₁, q₁⟩ _ ⟨m₂, q₂⟩ _ hEq ↦ by
    have hq_eq : q₁ = q₂ := congrArg (fun t ↦ t.2.1) hEq
    have ha_eq : m₁.factorization q₁ = m₂.factorization q₂ := congrArg (fun t ↦ t.2.2) hEq
    have hr_eq : m₁ / q₁ ^ (m₁.factorization q₁) = m₂ / q₂ ^ (m₂.factorization q₂) :=
      congrArg Prod.fst hEq
    subst hq_eq
    have hm_eq : m₁ = m₂ := by
      rw [← Nat.mul_div_cancel' (Nat.ordProj_dvd m₁ q₁), hr_eq, ha_eq,
        Nat.mul_div_cancel' (Nat.ordProj_dvd m₂ q₁)]
    subst hm_eq; rfl
  have hφ₂_val : ∀ p ∈ S₂,
      ((p.1.factorization p.2 : ℝ) * Real.log (p.2 : ℝ)) / (p.1.totient : ℝ) = g₂ (φ₂ p) := by
    intro ⟨m, q⟩ hp; rcases Finset.mem_sigma.mp hp with ⟨hmM, hqf⟩; dsimp only at hmM hqf
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmM).1).1
    have hqpf := (Finset.mem_filter.mp hqf).1; have hq_pr := Nat.prime_of_mem_primeFactors hqpf
    have hr_mul : q ^ (m.factorization q) * (m / q ^ (m.factorization q)) = m :=
      Nat.mul_div_cancel' (Nat.ordProj_dvd m q)
    have hndvd : ¬ q ∣ m / q ^ (m.factorization q) := fun hqdiv ↦ by
      have h1 := mul_dvd_mul_left (q ^ (m.factorization q)) hqdiv; rw [← pow_succ, hr_mul] at h1
      have := (hq_pr.pow_dvd_iff_le_factorization (by omega)).mp h1; omega
    have htot : m.totient = (q ^ (m.factorization q)).totient *
        (m / q ^ (m.factorization q)).totient := by
      conv_lhs => rw [← hr_mul]
      exact Nat.totient_mul ((hq_pr.coprime_iff_not_dvd.mpr hndvd).pow_left _)
    dsimp [g₂, φ₂]; rw [htot, Nat.cast_mul]; ring
  have hQ₂_bound : ∑ t ∈ Q₂,
      ((t.2 : ℝ) * Real.log (t.1 : ℝ)) / ((t.1 ^ t.2).totient : ℝ) ≤ 12 * (4 * Real.log 4) := by
    dsimp [Q₂]; rw [Finset.sum_product]
    calc ∑ q ∈ Nat.primesLE ⌊z⌋₊, ∑ a ∈ Finset.Icc 2 ⌊z⌋₊,
          ((a : ℝ) * Real.log (q : ℝ)) / ((q ^ a).totient : ℝ)
        ≤ ∑ q ∈ Nat.primesLE ⌊z⌋₊, 12 * (Real.log (q : ℝ) / (q : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun q hq ↦ ?_
          have hq_pr := Nat.prime_of_mem_primesLE hq
          have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq_pr.two_le
          have hq_pos : (0 : ℝ) < q := by linarith
          have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
          rw [show ∑ a ∈ Finset.Icc 2 ⌊z⌋₊, ((a : ℝ) * Real.log (q : ℝ)) / ((q ^ a).totient : ℝ) =
              (Real.log (q : ℝ) / ((q : ℝ) - 1)) *
                ∑ a ∈ Finset.Icc 2 ⌊z⌋₊, (a : ℝ) / (q : ℝ) ^ (a - 1) by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a ha ↦ ?_
            rw [Nat.totient_prime_pow hq_pr (by have := (Finset.mem_Icc.mp ha).1; omega),
              Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hq_pr.one_le, Nat.cast_one]
            field_simp [hq1_pos.ne', (by positivity : (q : ℝ) ^ (a - 1) ≠ 0)]]
          refine (mul_le_mul_of_nonneg_left (sum_Icc_two_div_pow_le ⌊z⌋₊ hq_pr.two_le)
            (div_nonneg (Real.log_natCast_nonneg q) hq1_pos.le)).trans ?_
          rw [show Real.log (q : ℝ) / ((q : ℝ) - 1) * (6 / (q : ℝ)) =
              (6 * Real.log (q : ℝ)) / (((q : ℝ) - 1) * (q : ℝ)) by
                field_simp [hq1_pos.ne', hq_pos.ne'],
            show 12 * (Real.log (q : ℝ) / (q : ℝ) ^ 2) = (12 * Real.log (q : ℝ)) / (q : ℝ) ^ 2 by
              ring, div_le_div_iff₀ (mul_pos hq1_pos hq_pos) (sq_pos_of_pos hq_pos)]
          nlinarith [mul_le_mul_of_nonneg_left (show 6 * (q : ℝ) ^ 2 ≤
            12 * (((q : ℝ) - 1) * (q : ℝ)) by nlinarith) (Real.log_natCast_nonneg q)]
      _ = 12 * ∑ q ∈ Nat.primesLE ⌊z⌋₊, Real.log (q : ℝ) / (q : ℝ) ^ 2 := (Finset.mul_sum ..).symm
      _ ≤ 12 * (4 * Real.log 4) := mul_le_mul_of_nonneg_left (by
          have hts := ArithmeticFunction.tsum_prime_gt_log_div_sq_le zero_lt_one
          have hsum_le : ∑ q ∈ Nat.primesLE ⌊z⌋₊, Real.log (q : ℝ) / (q : ℝ) ^ 2 ≤
              ∑' p : ℕ, if p.Prime ∧ (1 : ℝ) < (p : ℝ) then
                Real.log (p : ℝ) / (p : ℝ) ^ 2 else 0 := by
            rw [show ∑ q ∈ Nat.primesLE ⌊z⌋₊, Real.log (q : ℝ) / (q : ℝ) ^ 2 =
                ∑ q ∈ Nat.primesLE ⌊z⌋₊, if q.Prime ∧ (1 : ℝ) < (q : ℝ) then
                  Real.log (q : ℝ) / (q : ℝ) ^ 2 else 0 from Finset.sum_congr rfl fun q hq ↦ by
                have hqp := Nat.prime_of_mem_primesLE hq
                have hq1 : (1 : ℝ) < q := by exact_mod_cast hqp.one_lt
                simp [hqp, hq1]]
            exact (ArithmeticFunction.summable_prime_gt_log_div_sq 1).sum_le_tsum _
              fun p _ ↦ by split_ifs <;> positivity
          linarith [show 4 * Real.log 4 / (1 : ℝ) = 4 * Real.log 4 by ring]) (by norm_num)
  calc ∑ m ∈ M, ∑ q ∈ m.primeFactors.filter (fun q ↦ 2 ≤ m.factorization q),
        ((m.factorization q : ℝ) * Real.log (q : ℝ)) / (m.totient : ℝ)
      = ∑ p ∈ S₂, ((p.1.factorization p.2 : ℝ) * Real.log (p.2 : ℝ)) / (p.1.totient : ℝ) := by
        dsimp [S₂]; rw [Finset.sum_sigma']
    _ = ∑ p ∈ S₂, g₂ (φ₂ p) := Finset.sum_congr rfl hφ₂_val
    _ = ∑ t ∈ S₂.image φ₂, g₂ t :=
        (Finset.sum_image (f := g₂) (fun a ha b hb h ↦ hφ₂_inj ha hb h)).symm
    _ ≤ ∑ t ∈ T₂, g₂ t :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hφ₂_mem) fun t _ _ ↦
          mul_nonneg (by positivity)
            (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _))
              (Nat.cast_nonneg _))
    _ = (∑ r ∈ R, (r.totient : ℝ)⁻¹) *
          ∑ t ∈ Q₂, ((t.2 : ℝ) * Real.log (t.1 : ℝ)) / ((t.1 ^ t.2).totient : ℝ) := by
        dsimp [T₂, g₂]; rw [Finset.sum_product, Finset.sum_mul]
        exact Finset.sum_congr rfl fun r _ ↦ (Finset.mul_sum Q₂ _ (r.totient : ℝ)⁻¹).symm
    _ ≤ (∑ r ∈ R, (r.totient : ℝ)⁻¹) * (12 * (4 * Real.log 4)) :=
        mul_le_mul_of_nonneg_left hQ₂_bound (Finset.sum_nonneg fun _ _ ↦ by positivity)
    _ = (12 * (4 * Real.log 4)) * ∑ r ∈ R, (r.totient : ℝ)⁻¹ := mul_comm ..

private lemma sum_Ioc_filter_omega_inv_totient_le {y z : ℝ} (hy : 2 ≤ y) (hyz : y ≤ z) (K : ℕ) :
    ∑ m ∈ (Finset.Icc 1 ⌊z⌋₊).filter
        (fun m : ℕ ↦ y < (m : ℝ) ∧ m.primeFactors.card ≤ K), (m.totient : ℝ)⁻¹ ≤
      (2 * (Real.log (z / y) + 14) + 12 * (4 * Real.log 4)) / Real.log y *
        (∑ r ∈ (Finset.Icc 1 ⌊z⌋₊).filter (fun r ↦ r.primeFactors.card ≤ K),
          (r.totient : ℝ)⁻¹) := by
  have hy_pos : 0 < y := by linarith
  have hlog_y_pos : 0 < Real.log y := Real.log_pos (by linarith)
  let M := (Finset.Icc 1 ⌊z⌋₊).filter (fun m : ℕ ↦ y < (m : ℝ) ∧ m.primeFactors.card ≤ K)
  let R := (Finset.Icc 1 ⌊z⌋₊).filter (fun r ↦ r.primeFactors.card ≤ K)
  have hweight : Real.log y * ∑ m ∈ M, (m.totient : ℝ)⁻¹ ≤
      ∑ m ∈ M, Real.log (m : ℝ) / (m.totient : ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun m hm ↦ ?_; rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right
      (Real.log_le_log hy_pos (Finset.mem_filter.mp hm).2.1.le) (by positivity)
  have hsplit : ∑ m ∈ M, Real.log (m : ℝ) / (m.totient : ℝ) =
      (∑ m ∈ M, ∑ q ∈ m.primeFactors.filter (fun q ↦ m.factorization q = 1),
          Real.log (q : ℝ) / (m.totient : ℝ)) +
      (∑ m ∈ M, ∑ q ∈ m.primeFactors.filter (fun q ↦ 2 ≤ m.factorization q),
          ((m.factorization q : ℝ) * Real.log (q : ℝ)) / (m.totient : ℝ)) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
    have hm0 : m ≠ 0 := by omega
    have hlog_m : Real.log (m : ℝ) =
        ∑ q ∈ m.primeFactors, (m.factorization q : ℝ) * Real.log (q : ℝ) := by
      have hfac : (m : ℝ) = ∏ q ∈ m.primeFactors, ((q : ℝ) ^ (m.factorization q)) := by
        simpa [Nat.cast_prod, Nat.cast_pow] using
          congrArg (Nat.cast : ℕ → ℝ) (Nat.prod_primeFactors_pow_factorization hm0)
      rw [hfac, Real.log_prod (fun q hq ↦ pow_ne_zero _
        (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hq).ne_zero))]
      exact Finset.sum_congr rfl fun q _ ↦ Real.log_pow (q : ℝ) _
    rw [hlog_m, Finset.sum_div,
      ← Finset.sum_filter_add_sum_filter_not m.primeFactors (fun q ↦ m.factorization q = 1)]
    congr 1
    · exact Finset.sum_congr rfl fun q hq ↦ by
        rw [(Finset.mem_filter.mp hq).2, Nat.cast_one, one_mul]
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext q; simp only [Finset.mem_filter]; refine and_congr_right fun hqm ↦ ?_
      have := (Nat.prime_of_mem_primeFactors hqm).factorization_pos_of_dvd hm0
        (Nat.dvd_of_mem_primeFactors hqm); omega
  have hcomb : Real.log y * ∑ m ∈ M, (m.totient : ℝ)⁻¹ ≤
      (2 * (Real.log (z / y) + 14) + 12 * (4 * Real.log 4)) * ∑ r ∈ R, (r.totient : ℝ)⁻¹ := by
    linarith [hweight, hsplit, _root_.add_le_add (sum_Ioc_filter_omega_part1_le hy_pos hyz K)
      (sum_Ioc_filter_omega_part2_le (y := y) (z := z) K)]
  rw [div_mul_eq_mul_div, le_div_iff₀ hlog_y_pos]; linarith

/-! ### Five-subset decomposition bounds ($S_1$ through $S_5$) -/

private lemma card_small_primes_le {x : ℝ} (hx : 16 ≤ x) (h4 : 4 ≤ x / Real.log x)
    (hsq : Real.sqrt x ≤ x / Real.log x) :
    (((Nat.primesLE ⌊x⌋₊).filter fun p : ℕ ↦ (p : ℝ) ≤ x / Real.log x).card : ℝ) ≤
      (16 / Real.log x) * (x / Real.log x) := by
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hcard : (((Nat.primesLE ⌊x⌋₊).filter fun p : ℕ ↦ (p : ℝ) ≤ x / Real.log x).card : ℝ) ≤
      (Nat.primeCounting ⌊x / Real.log x⌋₊ : ℝ) := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact_mod_cast Finset.card_le_card fun p hp ↦ by
      rcases Finset.mem_filter.mp hp with ⟨hpr, hple⟩
      exact Nat.mem_primesLE.mpr
        ⟨(Nat.le_floor_iff (by positivity)).mpr hple, (Nat.mem_primesLE.mp hpr).2⟩
  have hlog_ge : (1 / 2 : ℝ) * Real.log x ≤ Real.log (x / Real.log x) := by
    rw [show (1 / 2 : ℝ) * Real.log x = Real.log (Real.sqrt x) by
      rw [Real.log_sqrt hx_pos.le]; ring]
    exact Real.log_le_log (Real.sqrt_pos.mpr hx_pos) hsq
  calc (((Nat.primesLE ⌊x⌋₊).filter fun p : ℕ ↦ (p : ℝ) ≤ x / Real.log x).card : ℝ)
      ≤ 8 * (x / Real.log x) / Real.log (x / Real.log x) :=
        hcard.trans (Nat.primeCounting_floor_le_mul_div_log h4)
    _ ≤ 8 * (x / Real.log x) / ((1 / 2 : ℝ) * Real.log x) := by gcongr
    _ = (16 / Real.log x) * (x / Real.log x) := by field_simp [hlogx_pos.ne']; ring

private lemma card_large_sq_factor_le {x : ℝ} (hx : 16 ≤ x) (hlog2 : 2 ≤ (Real.log x) ^ 2) :
    (((Nat.primesLE ⌊x⌋₊).filter fun p : ℕ ↦
        ∃ q ∈ (p - 1).primeFactors, (Real.log x) ^ 2 < (q : ℝ) ∧ q ^ 2 ∣ p - 1).card : ℝ) ≤
      (2 / Real.log x) * (x / Real.log x) := by
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  set M : ℕ := ⌊(Real.log x) ^ 2⌋₊
  have hM1 : 1 ≤ M := (Nat.one_le_floor_iff _).mpr (by linarith)
  let S₂ := (Nat.primesLE ⌊x⌋₊).filter fun p : ℕ ↦
    ∃ q ∈ (p - 1).primeFactors, (Real.log x) ^ 2 < (q : ℝ) ∧ q ^ 2 ∣ p - 1
  let U := (Finset.Ioc M ⌊Real.sqrt x⌋₊).biUnion
    fun q ↦ (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ q ^ 2 ∣ n)
  have hcard_le : S₂.card ≤ U.card := Finset.card_le_card_of_injOn (fun p ↦ p - 1)
    (fun p hp ↦ by
      rcases Finset.mem_filter.mp hp with ⟨hpr, q, _, hq_gt, hq2_dvd⟩
      rcases Nat.mem_primesLE.mp hpr with ⟨hpx, hprime⟩; have hp2 : 2 ≤ p := hprime.two_le
      have hq2_le : q ^ 2 ≤ p - 1 := Nat.le_of_dvd (by omega) hq2_dvd
      have hq_le_sq : (q : ℝ) ≤ Real.sqrt x := by
        have hq2_x : (q : ℝ) ^ 2 ≤ x := by
          have : ((q ^ 2 : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast (hq2_le.trans (by omega))
          simpa using this.trans (Nat.floor_le hx_pos.le)
        rw [← Real.sqrt_sq (Nat.cast_nonneg q)]; exact Real.sqrt_le_sqrt hq2_x
      dsimp only
      exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨q,
        Finset.mem_Ioc.mpr ⟨(Nat.floor_lt (sq_nonneg _)).mpr hq_gt,
          (Nat.le_floor_iff (Real.sqrt_nonneg x)).mpr hq_le_sq⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hq2_dvd⟩⟩))
    (fun p₁ hp₁ p₂ hp₂ heq ↦ by
      have h1 := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp₁).1).2.two_le
      have h2 := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp₂).1).2.two_le
      dsimp only at heq; omega)
  have hU_le : (U.card : ℝ) ≤ x * ∑ q ∈ Finset.Ioc M ⌊Real.sqrt x⌋₊, ((q : ℝ) ^ 2)⁻¹ := by
    have hbi_r : (U.card : ℝ) ≤ ∑ q ∈ Finset.Ioc M ⌊Real.sqrt x⌋₊,
        (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ q ^ 2 ∣ n)).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le (s := Finset.Ioc M ⌊Real.sqrt x⌋₊)
        (t := fun q ↦ (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ q ^ 2 ∣ n))
    refine hbi_r.trans ?_; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun q hq ↦ ?_
    have hq1 : 1 ≤ q := by have := (Finset.mem_Ioc.mp hq).1; omega
    simpa [div_eq_mul_inv, Nat.cast_pow] using
      Nat.card_filter_dvd_Icc_le (by nlinarith : 1 ≤ q ^ 2) hx_pos.le
  calc (S₂.card : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hcard_le
    _ ≤ x * ∑ q ∈ Finset.Ioc M ⌊Real.sqrt x⌋₊, ((q : ℝ) ^ 2)⁻¹ := hU_le
    _ ≤ x * (M : ℝ)⁻¹ := mul_le_mul_of_nonneg_left (sum_Ioc_inv_sq_le hM1 _) hx_pos.le
    _ ≤ x * ((Real.log x) ^ 2 / 2)⁻¹ := mul_le_mul_of_nonneg_left
        (inv_anti₀ (by positivity)
          (by linarith [Nat.lt_floor_add_one ((Real.log x) ^ 2)])) hx_pos.le
    _ = (2 / Real.log x) * (x / Real.log x) := by field_simp [hlogx_pos.ne']

private lemma card_many_small_sq_factors_le {x : ℝ} (hx : 16 ≤ x)
    (hll : 1 < Real.log (Real.log x)) (hlog4 : (Real.log x) ^ 4 ≤ Real.sqrt x) :
    (((Nat.primesLE ⌊x⌋₊).filter fun p : ℕ ↦
        (1 / 100 : ℝ) * Real.log (Real.log x) <
          (((p - 1).primeFactors.filter fun q : ℕ ↦
            (q : ℝ) ≤ (Real.log x) ^ 2 ∧ q ^ 2 ∣ p - 1).card : ℝ)).card : ℝ) ≤
      (7200 / Real.log (Real.log x)) * (x / Real.log x) := by
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  let S₃ := (Nat.primesLE ⌊x⌋₊).filter fun p : ℕ ↦
    (1 / 100 : ℝ) * Real.log (Real.log x) <
      (((p - 1).primeFactors.filter fun q : ℕ ↦
        (q : ℝ) ≤ (Real.log x) ^ 2 ∧ q ^ 2 ∣ p - 1).card : ℝ)
  have hmarkov : ((1 / 100 : ℝ) * Real.log (Real.log x)) * (S₃.card : ℝ) ≤
      ∑ q ∈ Nat.primesLE ⌊(Real.log x) ^ 2⌋₊, (Nat.primeCountingMod x (q ^ 2) 1 : ℝ) := by
    have h1 : ((1 / 100 : ℝ) * Real.log (Real.log x)) * (S₃.card : ℝ) ≤
        ∑ p ∈ Nat.primesLE ⌊x⌋₊, (((p - 1).primeFactors.filter fun q : ℕ ↦
          (q : ℝ) ≤ (Real.log x) ^ 2 ∧ q ^ 2 ∣ p - 1).card : ℝ) := by
      calc ((1 / 100 : ℝ) * Real.log (Real.log x)) * (S₃.card : ℝ)
          = ∑ _p ∈ S₃, (1 / 100 : ℝ) * Real.log (Real.log x) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ p ∈ S₃, _ := Finset.sum_le_sum fun p hp ↦ (Finset.mem_filter.mp hp).2.le
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ ↦ Nat.cast_nonneg _
    refine h1.trans_eq ?_
    rw [Finset.sum_congr rfl fun p hp ↦ (show (((p - 1).primeFactors.filter fun q : ℕ ↦
        (q : ℝ) ≤ (Real.log x) ^ 2 ∧ q ^ 2 ∣ p - 1).card : ℝ) =
        ∑ q ∈ Nat.primesLE ⌊(Real.log x) ^ 2⌋₊, (if q ^ 2 ∣ p - 1 then (1 : ℝ) else 0) by
      have hp2 : 2 ≤ p := (Nat.mem_primesLE.mp hp).2.two_le
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; congr 2; ext q
      simp only [Finset.mem_filter, Nat.mem_primeFactors, Nat.mem_primesLE]
      exact ⟨fun ⟨⟨hq_pr, _, _⟩, hq_le, hq2⟩ ↦
          ⟨⟨(Nat.le_floor_iff (sq_nonneg _)).mpr hq_le, hq_pr⟩, hq2⟩,
        fun ⟨⟨hq_le, hq_pr⟩, hq2⟩ ↦ ⟨⟨hq_pr, (dvd_pow_self q (by decide)).trans hq2, by omega⟩,
          (Nat.cast_le.mpr hq_le).trans (Nat.floor_le (sq_nonneg _)), hq2⟩⟩), Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
      card_primesLE_filter_dvd_sub_one_eq x (q ^ 2)]
  have hbt : ∑ q ∈ Nat.primesLE ⌊(Real.log x) ^ 2⌋₊, (Nat.primeCountingMod x (q ^ 2) 1 : ℝ) ≤
      72 * (x / Real.log x) := by
    have hsq_lt_x : Real.sqrt x < x := by
      have : 4 ≤ Real.sqrt x := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
      nlinarith [Real.mul_self_sqrt hx_pos.le]
    calc ∑ q ∈ Nat.primesLE ⌊(Real.log x) ^ 2⌋₊, (Nat.primeCountingMod x (q ^ 2) 1 : ℝ)
        ≤ ∑ q ∈ Nat.primesLE ⌊(Real.log x) ^ 2⌋₊, (36 * (x / Real.log x)) * ((q : ℝ) ^ 2)⁻¹ := by
          refine Finset.sum_le_sum fun q hq ↦ ?_
          rcases Nat.mem_primesLE.mp hq with ⟨hq_le, hq_pr⟩
          have hq2_le : (q : ℝ) ^ 2 ≤ Real.sqrt x :=
            ((pow_le_pow_left₀ (Nat.cast_nonneg q) ((Nat.cast_le.mpr hq_le).trans
              (Nat.floor_le (sq_nonneg _))) 2).trans_eq (by ring)).trans hlog4
          have hq_real : (2 : ℝ) ≤ q := by exact_mod_cast hq_pr.two_le
          have hq_pos : (0 : ℝ) < q := by linarith
          have htot_ge : (q : ℝ) ^ 2 / 2 ≤ ((q ^ 2).totient : ℝ) := by
            rw [Nat.totient_prime_pow hq_pr (by decide), show 2 - 1 = 1 by decide, pow_one,
              Nat.cast_mul, Nat.cast_sub hq_pr.one_le, Nat.cast_one]; nlinarith
          have hlog_ge : (1 / 2 : ℝ) * Real.log x ≤ Real.log (x / ((q ^ 2 : ℕ) : ℝ)) := by
            rw [show (1 / 2 : ℝ) * Real.log x = Real.log (Real.sqrt x) by
              rw [Real.log_sqrt hx_pos.le]; ring]
            refine Real.log_le_log (Real.sqrt_pos.mpr hx_pos) ?_
            rw [Nat.cast_pow, le_div_iff₀ (sq_pos_of_pos hq_pos)]
            nlinarith [Real.mul_self_sqrt hx_pos.le]
          calc (Nat.primeCountingMod x (q ^ 2) 1 : ℝ)
              ≤ 9 * (x / (((q ^ 2).totient : ℝ) * Real.log (x / ((q ^ 2 : ℕ) : ℝ)))) :=
                Nat.primeCountingMod_le_nine_mul_div (Nat.one_le_pow 2 q hq_pr.pos) 1
                  (by exact_mod_cast hq2_le.trans_lt hsq_lt_x)
            _ ≤ 9 * (x / (((q : ℝ) ^ 2 / 2) * ((1 / 2 : ℝ) * Real.log x))) := by gcongr
            _ = 36 * (x / Real.log x) * ((q : ℝ) ^ 2)⁻¹ := by
                field_simp [hq_pos.ne', hlogx_pos.ne']; ring
      _ = (36 * (x / Real.log x)) * ∑ q ∈ Nat.primesLE ⌊(Real.log x) ^ 2⌋₊, ((q : ℝ) ^ 2)⁻¹ :=
          (Finset.mul_sum ..).symm
      _ ≤ (36 * (x / Real.log x)) * 2 :=
          mul_le_mul_of_nonneg_left (ArithmeticFunction.sum_primesLE_inv_sq_le_two _)
            (by positivity)
      _ = 72 * (x / Real.log x) := by ring
  change (S₃.card : ℝ) ≤ (7200 / Real.log (Real.log x)) * (x / Real.log x)
  rw [show (7200 / Real.log (Real.log x)) * (x / Real.log x) =
      (7200 * (x / Real.log x)) / Real.log (Real.log x) by ring, le_div_iff₀ (by linarith)]
  linarith [hmarkov.trans hbt]

private lemma card_many_primeFactors_le {x : ℝ} (hx : 16 ≤ x) :
    (((Nat.primesLE ⌊x⌋₊).filter fun p : ℕ ↦
        (3 / 2 : ℝ) * Real.log (Real.log x) < ((p - 1).primeFactors.card : ℝ)).card : ℝ) ≤
      (216 * Nat.divisorRpowBoundConst (1 / 2) / (Real.log x) ^ (3 / 100 : ℝ)) *
        (x / Real.log x) := by
  have hlogx_gt : 1 < Real.log x := by
    have he : Real.exp 1 < 16 := by linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) (he.trans_le hx)
  have hlogx_pos : 0 < Real.log x := by linarith
  let S₄ := (Nat.primesLE ⌊x⌋₊).filter fun p : ℕ ↦
    (3 / 2 : ℝ) * Real.log (Real.log x) < ((p - 1).primeFactors.card : ℝ)
  have hstep : ∀ p ∈ S₄,
      Real.log x * (Real.log x) ^ (3 / 100 : ℝ) ≤ ((p - 1).divisors.card : ℝ) := fun p hp ↦ by
    rcases Finset.mem_filter.mp hp with ⟨hpr, hω⟩
    have hp2 : 2 ≤ p := (Nat.mem_primesLE.mp hpr).2.two_le
    have h2pow : (2 : ℝ) ^ (p - 1).primeFactors.card ≤ ((p - 1).divisors.card : ℝ) := by
      exact_mod_cast Nat.two_pow_card_primeFactors_le_card_divisors (by omega)
    have hexp_ge : (Real.log x) ^ (103 / 100 : ℝ) ≤ (2 : ℝ) ^ (p - 1).primeFactors.card := by
      calc (Real.log x) ^ (103 / 100 : ℝ)
          ≤ (Real.log x) ^ ((3 / 2 : ℝ) * Real.log 2) :=
            Real.rpow_le_rpow_of_exponent_le hlogx_gt.le (by linarith [Real.log_two_gt_d9])
        _ = Real.exp (Real.log 2 * ((3 / 2 : ℝ) * Real.log (Real.log x))) := by
            rw [Real.rpow_def_of_pos hlogx_pos]; ring_nf
        _ ≤ Real.exp (Real.log 2 * ((p - 1).primeFactors.card : ℝ)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω.le (Real.log_nonneg (by norm_num)))
        _ = (2 : ℝ) ^ (p - 1).primeFactors.card := by
            rw [← Real.rpow_def_of_pos two_pos, Real.rpow_natCast]
    have hpow_split : Real.log x * (Real.log x) ^ (3 / 100 : ℝ) =
        (Real.log x) ^ (103 / 100 : ℝ) := by
      rw [show (103 / 100 : ℝ) = 1 + 3 / 100 by norm_num, Real.rpow_add hlogx_pos, Real.rpow_one]
    linarith
  have hmarkov : (Real.log x * (Real.log x) ^ (3 / 100 : ℝ)) * (S₄.card : ℝ) ≤
      (216 * Nat.divisorRpowBoundConst (1 / 2)) * x := by
    calc (Real.log x * (Real.log x) ^ (3 / 100 : ℝ)) * (S₄.card : ℝ)
        = ∑ _p ∈ S₄, Real.log x * (Real.log x) ^ (3 / 100 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ p ∈ S₄, ((p - 1).divisors.card : ℝ) := Finset.sum_le_sum hstep
      _ ≤ ∑ p ∈ Nat.primesLE ⌊x⌋₊, ((p - 1).divisors.card : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ ↦ Nat.cast_nonneg _
      _ ≤ (216 * Nat.divisorRpowBoundConst (1 / 2)) * x := sum_primesLE_card_divisors_sub_one_le hx
  have hrpow_pos : 0 < (Real.log x) ^ (3 / 100 : ℝ) := Real.rpow_pos_of_pos hlogx_pos _
  rw [show (216 * Nat.divisorRpowBoundConst (1 / 2) / (Real.log x) ^ (3 / 100 : ℝ)) *
      (x / Real.log x) = (216 * Nat.divisorRpowBoundConst (1 / 2) * x) /
        (Real.log x * (Real.log x) ^ (3 / 100 : ℝ)) by field_simp [hlogx_pos.ne', hrpow_pos.ne'],
    le_div_iff₀ (mul_pos hlogx_pos hrpow_pos)]
  linarith

private lemma card_smooth_omega_divisor_le {A x : ℝ} (hA : 1 ≤ A) (hx : 16 ≤ x)
    (hee : Real.exp (Real.exp 1) < x) (h2A : 2 * (Real.log x) ^ A ≤ x ^ (1 / 4 : ℝ)) :
    let y₂ := Real.sqrt x / (2 * (Real.log x) ^ A)
    let z₂ := Real.sqrt x * (Real.log x) ^ A
    let K := ⌊(19 / 25 : ℝ) * Real.log (Real.log x)⌋₊
    let M := (Finset.Icc 1 ⌊z₂⌋₊).filter (fun m : ℕ ↦ y₂ < (m : ℝ) ∧ m.primeFactors.card ≤ K)
    (((Nat.primesLE ⌊x⌋₊).filter fun p : ℕ ↦ ∃ m ∈ M, m ∣ p - 1).card : ℝ) ≤
      ((144 * Real.exp (22 * (19 / 25 : ℝ))) *
          (2 * (2 * A * Real.log (Real.log x) + 15) + 12 * (4 * Real.log 4)) /
            (Real.log x) ^ (1 / 100 : ℝ)) * (x / Real.log x) := by
  intro y₂ z₂ K M
  have hx_pos : 0 < x := by linarith
  have hll_gt : 1 < Real.log (Real.log x) := Real.one_lt_log_log_of_exp_exp_lt hee
  have hlogx_gt : 1 < Real.log x := by
    have := Real.log_lt_log (Real.exp_pos (Real.exp 1)) hee
    rw [Real.log_exp] at this; linarith [Real.one_lt_exp_iff.mpr one_pos]
  have hlogx_pos : 0 < Real.log x := by linarith
  have hlogA_ge : 1 ≤ (Real.log x) ^ A := Real.one_le_rpow hlogx_gt.le (by linarith)
  have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hx14_ge : (2 : ℝ) ≤ x ^ (1 / 4 : ℝ) := by
    calc (2 : ℝ) = ((2 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ x ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (by positivity) (by norm_num; linarith) (by norm_num)
  have hy2_ge_pow : x ^ (1 / 4 : ℝ) ≤ y₂ := by
    dsimp [y₂]; rw [le_div_iff₀ (by positivity)]
    calc x ^ (1 / 4 : ℝ) * (2 * (Real.log x) ^ A)
        ≤ x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) := by gcongr
      _ = Real.sqrt x := by rw [← Real.rpow_add hx_pos, Real.sqrt_eq_rpow]; norm_num
  have hy2_ge2 : 2 ≤ y₂ := hx14_ge.trans hy2_ge_pow
  have hz2_le_pow : z₂ ≤ x ^ (3 / 4 : ℝ) := by
    dsimp [z₂]
    calc Real.sqrt x * (Real.log x) ^ A
        ≤ x ^ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ) := by
          rw [Real.sqrt_eq_rpow]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = x ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hx_pos]; norm_num
  have hz2_lt_x : z₂ < x := hz2_le_pow.trans_lt <| by
    simpa [Real.rpow_one] using
      Real.rpow_lt_rpow_of_exponent_lt (by linarith : 1 < x) (by norm_num : (3 / 4 : ℝ) < 1)
  have hy2_le_z2 : y₂ ≤ z₂ := (_root_.div_le_self hsq_pos.le (by linarith)).trans
    (le_mul_of_one_le_right hsq_pos.le hlogA_ge)
  have hS5_bt : ((((Nat.primesLE ⌊x⌋₊).filter fun p : ℕ ↦ ∃ m ∈ M, m ∣ p - 1).card : ℝ)) ≤
      (36 * (x / Real.log x)) * ∑ m ∈ M, (m.totient : ℝ)⁻¹ := by
    have hbi : ((((Nat.primesLE ⌊x⌋₊).filter fun p : ℕ ↦ ∃ m ∈ M, m ∣ p - 1).card : ℝ)) ≤
        ∑ m ∈ M, (Nat.primeCountingMod x m 1 : ℝ) := by
      have hcr : ((((Nat.primesLE ⌊x⌋₊).filter fun p : ℕ ↦ ∃ m ∈ M, m ∣ p - 1).card : ℝ)) ≤
          ∑ m ∈ M, (((Nat.primesLE ⌊x⌋₊).filter (fun p ↦ m ∣ p - 1)).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card fun p hp ↦ by
          rcases Finset.mem_filter.mp hp with ⟨hpr, m, hmM, hmdvd⟩
          exact Finset.mem_biUnion.mpr ⟨m, hmM, Finset.mem_filter.mpr ⟨hpr, hmdvd⟩⟩).trans
          Finset.card_biUnion_le
      exact hcr.trans_eq
        (Finset.sum_congr rfl fun m _ ↦ by rw [card_primesLE_filter_dvd_sub_one_eq])
    refine hbi.trans ?_; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun m hm ↦ ?_
    rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1 with ⟨hm1, hmz⟩
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
    have hm_le_z2 : (m : ℝ) ≤ z₂ := (Nat.cast_le.mpr hmz).trans (Nat.floor_le (by linarith))
    have htot_pos : (0 : ℝ) < m.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hm1)
    have hlog_xm : (1 / 4 : ℝ) * Real.log x ≤ Real.log (x / (m : ℝ)) := by
      have hx14 : x ^ (1 / 4 : ℝ) ≤ x / (m : ℝ) := (le_div_iff₀ hm_pos).mpr <|
        (mul_le_mul_of_nonneg_left (hm_le_z2.trans hz2_le_pow) (by positivity)).trans_eq
          (by rw [← Real.rpow_add hx_pos]; norm_num)
      simpa [Real.log_rpow hx_pos] using Real.log_le_log (Real.rpow_pos_of_pos hx_pos _) hx14
    calc (Nat.primeCountingMod x m 1 : ℝ)
        ≤ 9 * (x / ((m.totient : ℝ) * Real.log (x / (m : ℝ)))) :=
          Nat.primeCountingMod_le_nine_mul_div hm1 1 (hm_le_z2.trans_lt hz2_lt_x)
      _ ≤ 9 * (x / ((m.totient : ℝ) * ((1 / 4 : ℝ) * Real.log x))) := by gcongr
      _ = 36 * (x / Real.log x) * (m.totient : ℝ)⁻¹ := by
          field_simp [htot_pos.ne', hlogx_pos.ne']; ring
  have hlog_y2 : (1 / 4 : ℝ) * Real.log x ≤ Real.log y₂ := by
    simpa [Real.log_rpow hx_pos] using Real.log_le_log (Real.rpow_pos_of_pos hx_pos _) hy2_ge_pow
  have hlog_rat : Real.log (z₂ / y₂) ≤ 2 * A * Real.log (Real.log x) + 1 := by
    have hrat : z₂ / y₂ = 2 * (Real.log x) ^ (2 * A) := by
      dsimp [y₂, z₂]
      rw [div_div_eq_mul_div, mul_assoc (Real.sqrt x), mul_div_cancel_left₀ _ hsq_pos.ne',
        show (Real.log x) ^ A * (2 * (Real.log x) ^ A) =
          2 * ((Real.log x) ^ A * (Real.log x) ^ A) by ring,
        ← Real.rpow_add hlogx_pos, show A + A = 2 * A by ring]
    rw [hrat, Real.log_mul two_ne_zero (Real.rpow_pos_of_pos hlogx_pos _).ne',
      Real.log_rpow hlogx_pos]; linarith [Real.log_two_le_one]
  have hfl_ge2 : 2 ≤ ⌊z₂⌋₊ :=
    (Nat.le_floor_iff (by linarith)).mpr (by exact_mod_cast hy2_ge2.trans hy2_le_z2)
  have hrankin_pow : (((19 / 25 : ℝ)⁻¹) ^ K) * (Real.log (⌊z₂⌋₊ : ℝ)) ^ (19 / 25 : ℝ) ≤
      (Real.log x) ^ (99 / 100 : ℝ) := by
    have hlog25_19 : Real.log (25 / 19 : ℝ) ≤ 23 / 76 := by
      rw [show (25 / 19 : ℝ) = (5 / 4) * (20 / 19) by norm_num,
        Real.log_mul (by norm_num) (by norm_num)]
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 4),
        Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 20 / 19)]
    have hinv_pow : ((19 / 25 : ℝ)⁻¹) ^ K ≤ (Real.log x) ^ (23 / 100 : ℝ) := by
      rw [show (19 / 25 : ℝ)⁻¹ = 25 / 19 by norm_num, ← Real.rpow_natCast,
        Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos hlogx_pos]
      refine Real.exp_le_exp.mpr <| (mul_le_mul hlog25_19
        (Nat.floor_le (by positivity) : (K : ℝ) ≤ (19 / 25 : ℝ) * Real.log (Real.log x))
        (Nat.cast_nonneg K) (by norm_num)).trans_eq (by ring)
    have hlogN_le : (Real.log (⌊z₂⌋₊ : ℝ)) ^ (19 / 25 : ℝ) ≤ (Real.log x) ^ (19 / 25 : ℝ) :=
      Real.rpow_le_rpow (Real.log_natCast_nonneg _)
        (Real.log_le_log (by exact_mod_cast (by omega : 0 < ⌊z₂⌋₊))
          ((Nat.floor_le (by linarith)).trans hz2_lt_x.le)) (by norm_num)
    exact (mul_le_mul hinv_pow hlogN_le (by positivity) (by positivity)).trans_eq
      (by rw [← Real.rpow_add hlogx_pos]; norm_num)
  have hM_sum : ∑ m ∈ M, (m.totient : ℝ)⁻¹ ≤
      (4 * Real.exp (22 * (19 / 25 : ℝ))) *
        (2 * (2 * A * Real.log (Real.log x) + 15) + 12 * (4 * Real.log 4)) /
          (Real.log x) ^ (1 / 100 : ℝ) := by
    have hR : ∑ r ∈ (Finset.Icc 1 ⌊z₂⌋₊).filter (fun r ↦ r.primeFactors.card ≤ K),
        (r.totient : ℝ)⁻¹ ≤ Real.exp (22 * (19 / 25 : ℝ)) * (Real.log x) ^ (99 / 100 : ℝ) :=
      ((sum_Icc_filter_omega_le_inv_totient_le (by norm_num : (0 : ℝ) < 19 / 25)
        (by norm_num) hfl_ge2 K).trans_eq (mul_assoc _ _ _)).trans
        (mul_le_mul_of_nonneg_left hrankin_pow (Real.exp_pos _).le)
    have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hfrac : (Real.log x) ^ (99 / 100 : ℝ) / ((1 / 4 : ℝ) * Real.log x) =
        4 / (Real.log x) ^ (1 / 100 : ℝ) := by
      have hm : (Real.log x) ^ (99 / 100 : ℝ) * (Real.log x) ^ (1 / 100 : ℝ) = Real.log x := by
        rw [← Real.rpow_add hlogx_pos]; norm_num
      field_simp [hlogx_pos.ne', (Real.rpow_pos_of_pos hlogx_pos (1 / 100 : ℝ)).ne']; nlinarith
    have hnum_le : 2 * (Real.log (z₂ / y₂) + 14) + 12 * (4 * Real.log 4) ≤
        2 * (2 * A * Real.log (Real.log x) + 15) + 12 * (4 * Real.log 4) := by linarith
    calc ∑ m ∈ M, (m.totient : ℝ)⁻¹
        ≤ (2 * (Real.log (z₂ / y₂) + 14) + 12 * (4 * Real.log 4)) / Real.log y₂ *
            (Real.exp (22 * (19 / 25 : ℝ)) * (Real.log x) ^ (99 / 100 : ℝ)) :=
          (sum_Ioc_filter_omega_inv_totient_le hy2_ge2 hy2_le_z2 K).trans
            (mul_le_mul_of_nonneg_left hR (div_nonneg
              (by linarith [Real.log_nonneg ((one_le_div (by linarith)).mpr hy2_le_z2)])
              (Real.log_pos (by linarith)).le))
      _ ≤ (2 * (2 * A * Real.log (Real.log x) + 15) + 12 * (4 * Real.log 4)) /
            ((1 / 4 : ℝ) * Real.log x) *
            (Real.exp (22 * (19 / 25 : ℝ)) * (Real.log x) ^ (99 / 100 : ℝ)) := by gcongr
      _ = (4 * Real.exp (22 * (19 / 25 : ℝ))) *
            (2 * (2 * A * Real.log (Real.log x) + 15) + 12 * (4 * Real.log 4)) /
              (Real.log x) ^ (1 / 100 : ℝ) := by
          rw [show _ / ((1 / 4 : ℝ) * Real.log x) *
              (Real.exp (22 * (19 / 25 : ℝ)) * (Real.log x) ^ (99 / 100 : ℝ)) =
            Real.exp (22 * (19 / 25 : ℝ)) *
              (2 * (2 * A * Real.log (Real.log x) + 15) + 12 * (4 * Real.log 4)) *
              ((Real.log x) ^ (99 / 100 : ℝ) / ((1 / 4 : ℝ) * Real.log x)) by ring, hfrac]; ring
  exact (hS5_bt.trans (mul_le_mul_of_nonneg_left hM_sum (by positivity))).trans_eq (by ring)

/-! ### Main unconditional little-$o$ theorems -/

private lemma shiftedPrimeDivisorCount_le_five_sets {A x : ℝ} (hA : 1 ≤ A) (hx : 16 ≤ x)
    (hee : Real.exp (Real.exp 1) < x) (hlog4 : (Real.log x) ^ 4 ≤ Real.sqrt x)
    (h2A : 2 * (Real.log x) ^ A ≤ x ^ (1 / 4 : ℝ)) :
    (shiftedPrimeDivisorCount x (Real.sqrt x / (Real.log x) ^ A) (Real.sqrt x) : ℝ) ≤
      (16 / Real.log x + 2 / Real.log x + 7200 / Real.log (Real.log x) +
        (216 * Nat.divisorRpowBoundConst (1 / 2)) / (Real.log x) ^ (3 / 100 : ℝ) +
        (144 * Real.exp (22 * (19 / 25 : ℝ))) *
          (2 * (2 * A * Real.log (Real.log x) + 15) + 12 * (4 * Real.log 4)) /
            (Real.log x) ^ (1 / 100 : ℝ)) * (x / Real.log x) := by
  have hx_pos : 0 < x := by linarith
  have hll_gt : 1 < Real.log (Real.log x) := Real.one_lt_log_log_of_exp_exp_lt hee
  have hlogx_gt : 2 ≤ Real.log x := by
    have := Real.log_lt_log (Real.exp_pos (Real.exp 1)) hee
    rw [Real.log_exp] at this; linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlogx_pos : 0 < Real.log x := by linarith
  have hsq_ge4 : 4 ≤ Real.sqrt x := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hlog_le_sq : Real.log x ≤ Real.sqrt x := by
    simpa only [pow_one] using (pow_le_pow_right₀ (by linarith) (by omega : 1 ≤ 4)).trans hlog4
  have hsq_le : Real.sqrt x ≤ x / Real.log x :=
    (le_div_iff₀ hlogx_pos).mpr (by nlinarith [Real.mul_self_sqrt hx_pos.le])
  let y₂ := Real.sqrt x / (2 * (Real.log x) ^ A)
  let z₂ := Real.sqrt x * (Real.log x) ^ A
  let K := ⌊(19 / 25 : ℝ) * Real.log (Real.log x)⌋₊
  let M := (Finset.Icc 1 ⌊z₂⌋₊).filter (fun m : ℕ ↦ y₂ < (m : ℝ) ∧ m.primeFactors.card ≤ K)
  let S₁ := (Nat.primesLE ⌊x⌋₊).filter fun p : ℕ ↦ (p : ℝ) ≤ x / Real.log x
  let S₂ := (Nat.primesLE ⌊x⌋₊).filter fun p : ℕ ↦
    ∃ q ∈ (p - 1).primeFactors, (Real.log x) ^ 2 < (q : ℝ) ∧ q ^ 2 ∣ p - 1
  let S₃ := (Nat.primesLE ⌊x⌋₊).filter fun p : ℕ ↦
    (1 / 100 : ℝ) * Real.log (Real.log x) <
      (((p - 1).primeFactors.filter fun q : ℕ ↦
        (q : ℝ) ≤ (Real.log x) ^ 2 ∧ q ^ 2 ∣ p - 1).card : ℝ)
  let S₄ := (Nat.primesLE ⌊x⌋₊).filter fun p : ℕ ↦
    (3 / 2 : ℝ) * Real.log (Real.log x) < ((p - 1).primeFactors.card : ℝ)
  let S₅ := (Nat.primesLE ⌊x⌋₊).filter fun p : ℕ ↦ ∃ m ∈ M, m ∣ p - 1
  have hcover : (Nat.primesLE ⌊x⌋₊).filter
      (fun p ↦ 1 ≤ tauInterval (p - 1) (Real.sqrt x / (Real.log x) ^ A) (Real.sqrt x)) ⊆
      (((S₁ ∪ S₂) ∪ S₃) ∪ S₄) ∪ S₅ := fun p hp ↦ by
    rcases Finset.mem_filter.mp hp with ⟨hpr, htau⟩
    by_cases h1 : p ∈ S₁; · simp [h1]
    by_cases h2 : p ∈ S₂; · simp [h2]
    by_cases h3 : p ∈ S₃; · simp [h3]
    by_cases h4 : p ∈ S₄; · simp [h4]
    refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpr, ?_⟩)
    rcases Nat.mem_primesLE.mp hpr with ⟨hpx, hprime⟩; have hp2 : 2 ≤ p := hprime.two_le
    have hp_gt : x / Real.log x < (p : ℝ) := not_le.mp fun h ↦ h1 (Finset.mem_filter.mpr ⟨hpr, h⟩)
    rcases one_le_tauInterval_iff.mp htau with ⟨d, hd_mem, hd_lo, hd_hi⟩
    rcases Nat.mem_divisors.mp hd_mem with ⟨hd_dvd, hp1_ne⟩
    set d' : ℕ := (p - 1) / d
    have hd_mul : d * d' = p - 1 := Nat.mul_div_cancel' hd_dvd
    have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
    have hd'1 : 1 ≤ d' := Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd) hd1
    have hlogA_ge : 1 ≤ (Real.log x) ^ A := Real.one_le_rpow (by linarith) (by linarith)
    have hlogA_ge_log : Real.log x ≤ (Real.log x) ^ A := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ Real.log x) hA
    have hd_y2 : y₂ < (d : ℝ) := lt_trans (by
      dsimp [y₂]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [Real.sqrt_pos.mpr hx_pos, show (0 : ℝ) < (Real.log x) ^ A by positivity]) hd_lo
    have hd_z2 : (d : ℝ) ≤ z₂ := hd_hi.trans (le_mul_of_one_le_right (Real.sqrt_nonneg x) hlogA_ge)
    have hmul_r : (d : ℝ) * (d' : ℝ) = (p : ℝ) - 1 := by
      simpa [Nat.cast_sub hprime.one_le] using congrArg (Nat.cast : ℕ → ℝ) hd_mul
    have hd'_y2 : y₂ < (d' : ℝ) := by
      have hp1_gt : x / (2 * Real.log x) < (p : ℝ) - 1 := by
        have : x / Real.log x = 2 * (x / (2 * Real.log x)) := by field_simp [hlogx_pos.ne']
        linarith [hsq_ge4.trans hsq_le]
      have hdd' : Real.sqrt x * y₂ ≤ x / (2 * Real.log x) := by
        dsimp [y₂]; rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        have hsq2 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
        nlinarith [show x * (2 * Real.log x) ≤ x * (2 * (Real.log x) ^ A) by nlinarith]
      nlinarith [mul_le_mul_of_nonneg_right hd_hi (show (0 : ℝ) ≤ y₂ by dsimp [y₂]; positivity)]
    have hd'_z2 : (d' : ℝ) ≤ z₂ := by
      have hp_le_x : (p : ℝ) ≤ x := (Nat.cast_le.mpr hpx).trans (Nat.floor_le hx_pos.le)
      have h1 : (Real.sqrt x / (Real.log x) ^ A) * (d' : ℝ) ≤ x := by
        nlinarith [Nat.cast_nonneg (α := ℝ) d']
      have h2 : (Real.sqrt x / (Real.log x) ^ A) * z₂ = x := by
        dsimp [z₂]; field_simp [show (Real.log x) ^ A ≠ 0 by positivity]
        exact Real.sq_sqrt hx_pos.le
      exact le_of_mul_le_mul_left (h1.trans_eq h2.symm) (by positivity)
    have hinter_le : ((d.primeFactors ∩ d'.primeFactors).card : ℝ) ≤
        (1 / 100 : ℝ) * Real.log (Real.log x) := by
      refine (Nat.cast_le.mpr (Finset.card_le_card (t := (p - 1).primeFactors.filter fun q : ℕ ↦
          (q : ℝ) ≤ (Real.log x) ^ 2 ∧ q ^ 2 ∣ p - 1) fun q hq ↦ by
        rcases Finset.mem_inter.mp hq with ⟨hqd, hqd'⟩
        have hq2 : q ^ 2 ∣ p - 1 := by
          rw [sq, ← hd_mul]
          exact mul_dvd_mul (Nat.dvd_of_mem_primeFactors hqd) (Nat.dvd_of_mem_primeFactors hqd')
        have hqpf : q ∈ (p - 1).primeFactors := Nat.mem_primeFactors.mpr
          ⟨Nat.prime_of_mem_primeFactors hqd, (dvd_pow_self q (by decide)).trans hq2, hp1_ne⟩
        refine Finset.mem_filter.mpr ⟨hqpf, ?_, hq2⟩
        by_contra hgt; push Not at hgt
        exact h2 (Finset.mem_filter.mpr ⟨hpr, q, hqpf, hgt, hq2⟩))).trans
        (not_lt.mp fun hlt ↦ h3 (Finset.mem_filter.mpr ⟨hpr, hlt⟩))
    have hsum_ω : (d.primeFactors.card : ℝ) + (d'.primeFactors.card : ℝ) ≤
        (151 / 100 : ℝ) * Real.log (Real.log x) := by
      have hu : d.primeFactors ∪ d'.primeFactors = (p - 1).primeFactors := by
        rw [← hd_mul, Nat.primeFactors_mul (by omega) (by omega)]
      have hcie : (d.primeFactors.card : ℝ) + (d'.primeFactors.card : ℝ) =
          ((p - 1).primeFactors.card : ℝ) + ((d.primeFactors ∩ d'.primeFactors).card : ℝ) := by
        rw [← hu]
        exact_mod_cast (Finset.card_union_add_card_inter d.primeFactors d'.primeFactors).symm
      linarith [not_lt.mp fun hlt ↦ h4 (Finset.mem_filter.mpr ⟨hpr, hlt⟩)]
    by_cases hle_ω : d.primeFactors.card ≤ d'.primeFactors.card
    · have hω : (d.primeFactors.card : ℝ) ≤ d'.primeFactors.card := by exact_mod_cast hle_ω
      exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨hd1, (Nat.le_floor_iff (by dsimp [z₂]; positivity)).mpr hd_z2⟩, hd_y2,
        (Nat.le_floor_iff (by positivity)).mpr (by linarith)⟩, hd_dvd⟩
    · have hω : (d'.primeFactors.card : ℝ) ≤ d.primeFactors.card := by
        exact_mod_cast (by omega : d'.primeFactors.card ≤ d.primeFactors.card)
      exact ⟨d', Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨hd'1, (Nat.le_floor_iff (by dsimp [z₂]; positivity)).mpr hd'_z2⟩, hd'_y2,
        (Nat.le_floor_iff (by positivity)).mpr (by linarith)⟩, Nat.div_dvd_of_dvd hd_dvd⟩
  have hcard_sum : (shiftedPrimeDivisorCount x (Real.sqrt x / (Real.log x) ^ A) (Real.sqrt x) : ℝ) ≤
      (S₁.card : ℝ) + (S₂.card : ℝ) + (S₃.card : ℝ) + (S₄.card : ℝ) + (S₅.card : ℝ) := by
    rw [shiftedPrimeDivisorCount_def]; norm_cast
    exact (Finset.card_le_card hcover).trans <| (Finset.card_union_le _ _).trans <| by
      have := Finset.card_union_le ((S₁ ∪ S₂) ∪ S₃) S₄
      have := Finset.card_union_le (S₁ ∪ S₂) S₃; have := Finset.card_union_le S₁ S₂; omega
  linarith [card_small_primes_le hx (hsq_ge4.trans hsq_le) hsq_le,
    card_large_sq_factor_le hx (by nlinarith), card_many_small_sq_factors_le hx hll_gt hlog4,
    card_many_primeFactors_le hx, card_smooth_omega_divisor_le hA hx hee h2A]

private lemma shiftedPrimeDivisorCount_isLittleO_div_log_of_one_le {A : ℝ} (hA : 1 ≤ A) :
    (fun x : ℝ ↦ (shiftedPrimeDivisorCount x (Real.sqrt x / (Real.log x) ^ A)
        (Real.sqrt x) : ℝ)) =o[Filter.atTop] (fun x : ℝ ↦ x / Real.log x) := by
  let C₄ : ℝ := 216 * Nat.divisorRpowBoundConst (1 / 2)
  let C₅ : ℝ := 144 * Real.exp (22 * (19 / 25 : ℝ))
  let E (x : ℝ) : ℝ :=
    16 / Real.log x + 2 / Real.log x + 7200 / Real.log (Real.log x) +
      C₄ / (Real.log x) ^ (3 / 100 : ℝ) +
      C₅ * (2 * (2 * A * Real.log (Real.log x) + 15) + 12 * (4 * Real.log 4)) /
        (Real.log x) ^ (1 / 100 : ℝ)
  have hE_lim : Tendsto E Filter.atTop (𝓝 0) := by
    have hlog := Real.tendsto_log_atTop; have hinv_log := tendsto_inv_atTop_zero.comp hlog
    have h12 : Tendsto (fun x : ℝ ↦ 16 / Real.log x + 2 / Real.log x) atTop (𝓝 0) := by
      have h := hinv_log.const_mul (18 : ℝ); simp only [mul_zero] at h
      exact h.congr fun x ↦ by dsimp only [Function.comp_apply]; ring
    have h3 : Tendsto (fun x : ℝ ↦ 7200 / Real.log (Real.log x)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp (hlog.comp hlog)).const_mul 7200
    have h4 : Tendsto (fun x : ℝ ↦ C₄ / (Real.log x) ^ (3 / 100 : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 100)).comp hlog)).const_mul C₄
    have h5 : Tendsto (fun x : ℝ ↦
        C₅ * (2 * (2 * A * Real.log (Real.log x) + 15) + 12 * (4 * Real.log 4)) /
          (Real.log x) ^ (1 / 100 : ℝ)) atTop (𝓝 0) := by
      have h5a := ((isLittleO_log_rpow_atTop
        (by norm_num : (0 : ℝ) < 1 / 100)).tendsto_div_nhds_zero).comp hlog
      have h5b := tendsto_inv_atTop_zero.comp
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).comp hlog)
      have hcomb := (h5a.const_mul (C₅ * (4 * A))).add
        (h5b.const_mul (C₅ * (30 + 12 * (4 * Real.log 4))))
      simp only [mul_zero, add_zero] at hcomb
      exact hcomb.congr fun x ↦ by dsimp only [Function.comp_apply]; ring
    simpa [E] using ((h12.add h3).add h4).add h5
  have hev_log4 : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ 4 ≤ Real.sqrt x := by
    filter_upwards [(isLittleO_log_rpow_rpow_atTop 4 (by norm_num : (0 : ℝ) < 1 / 2)).bound
      zero_lt_one, eventually_ge_atTop (1 : ℝ)] with x hbd hx1
    have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul,
      ← Real.sqrt_eq_rpow] at hbd; exact_mod_cast hbd
  have hev_2A : ∀ᶠ x : ℝ in atTop, 2 * (Real.log x) ^ A ≤ x ^ (1 / 4 : ℝ) := by
    filter_upwards [(isLittleO_log_rpow_rpow_atTop A (by norm_num : (0 : ℝ) < 1 / 4)).bound
      (by norm_num : (0 : ℝ) < 1 / 2), eventually_ge_atTop (1 : ℝ)] with x hbd hx1
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hx1) A),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hbd; linarith
  rw [Asymptotics.isLittleO_iff]; intro c hc
  filter_upwards [eventually_ge_atTop (16 : ℝ), eventually_gt_atTop (Real.exp (Real.exp 1)),
    hev_log4, hev_2A, hE_lim.eventually (Metric.ball_mem_nhds 0 hc)] with x hx hee hlog4 h2A hxE
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hE_lt : E x < c := by rw [Real.dist_eq, sub_zero] at hxE; exact (le_abs_self _).trans_lt hxE
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact (shiftedPrimeDivisorCount_le_five_sets hA hx hee hlog4 h2A).trans
    (mul_le_mul_of_nonneg_right hE_lt.le (by positivity))

/-- Unconditional bound (under standard Lean axioms) on shifted primes with a divisor in a
  polylogarithmic dyadic
interval below $\sqrt{x}$: for every real $A \in \mathbb{R}$ (in particular every $A > 0$),
$P(x, \sqrt{x} / (\log x)^A, \sqrt{x}) = o(\pi(\lfloor x \rfloor_+))$ as $x \to \infty$. -/
theorem shiftedPrimeDivisorCount_isLittleO_primeCounting (A : ℝ) :
    (fun x : ℝ ↦ (shiftedPrimeDivisorCount x (Real.sqrt x / (Real.log x) ^ A)
        (Real.sqrt x) : ℝ)) =o[Filter.atTop] (fun x : ℝ ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ)) := by
  let A' : ℝ := max A 1
  have h_le : (fun x : ℝ ↦ (shiftedPrimeDivisorCount x (Real.sqrt x / (Real.log x) ^ A)
      (Real.sqrt x) : ℝ)) =O[Filter.atTop]
      (fun x : ℝ ↦ (shiftedPrimeDivisorCount x (Real.sqrt x / (Real.log x) ^ A')
        (Real.sqrt x) : ℝ)) := by
    rw [Asymptotics.isBigO_iff]; refine ⟨1, ?_⟩
    filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
    have hlogx : 1 ≤ Real.log x := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hx
    have hy : Real.sqrt x / (Real.log x) ^ A' ≤ Real.sqrt x / (Real.log x) ^ A :=
      div_le_div_of_nonneg_left (Real.sqrt_nonneg x) (Real.rpow_pos_of_pos (by linarith) A)
        (Real.rpow_le_rpow_of_exponent_le hlogx (le_max_left A 1))
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul]
    exact_mod_cast shiftedPrimeDivisorCount_mono le_rfl hy le_rfl
  exact (h_le.trans_isLittleO
    (shiftedPrimeDivisorCount_isLittleO_div_log_of_one_le (le_max_right A 1))).trans_isBigO
    ArithmeticFunction.primeCounting_floor_isEquivalent_div_log.symm.isBigO

/-- Constant-factor specialization: for every real $c > 0$,
$P(x, \sqrt{x} / c, \sqrt{x}) = o(\pi(\lfloor x \rfloor_+))$ as $x \to \infty$ (covering in
particular Hanson--Petridis / Shakan's $y = \sqrt{x} / 100$, $z = \sqrt{x}$). -/
theorem shiftedPrimeDivisorCount_const_isLittleO_primeCounting {c : ℝ} (hc : 0 < c) :
    (fun x : ℝ ↦ (shiftedPrimeDivisorCount x (Real.sqrt x / c) (Real.sqrt x) : ℝ))
      =o[Filter.atTop] (fun x : ℝ ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ)) := by
  have h_le : (fun x : ℝ ↦ (shiftedPrimeDivisorCount x (Real.sqrt x / c) (Real.sqrt x) : ℝ))
      =O[Filter.atTop]
      (fun x : ℝ ↦ (shiftedPrimeDivisorCount x (Real.sqrt x / (Real.log x) ^ (1 : ℝ))
        (Real.sqrt x) : ℝ)) := by
    rw [Asymptotics.isBigO_iff]; refine ⟨1, ?_⟩
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop c] with x hx
    have hy : Real.sqrt x / (Real.log x) ^ (1 : ℝ) ≤ Real.sqrt x / c := by
      rw [Real.rpow_one]; exact div_le_div_of_nonneg_left (Real.sqrt_nonneg x) hc hx
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul]
    exact_mod_cast shiftedPrimeDivisorCount_mono le_rfl hy le_rfl
  exact h_le.trans_isLittleO (shiftedPrimeDivisorCount_isLittleO_primeCounting 1)

end Nat

end Papers.arxiv_1905_09134

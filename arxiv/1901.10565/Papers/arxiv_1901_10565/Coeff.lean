module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mike Warburton,
"Ulam-Warburton Automaton - Counting Cells with Quadratics", arXiv:1901.10565 (v2),
https://arxiv.org/abs/1901.10565. Original paper copyright (c) 2019 Mike Warburton,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import PaperLib.Data.Nat.Popcount

import Mathlib.Tactic.Positivity

/-!
# Ulam–Warburton Cumulative Coefficients, Dyadic Sequences, and Leading Quadratic Bounds

This module formalizes the OEIS A130665 cumulative Hamming-weight power sum
$$a_m = \sum_{i=0}^{m-1} 3^{\mathrm{wt}(i)},$$
its binary and dyadic block recurrences, the sharp quadratic upper bound $a_n \le n^2$ with
equality solely at powers of two, the dyadic generation sequences $n_m = m \cdot 2^k$ together
with unique odd-times-power-of-two decomposition, and the rational leading quadratic coefficients
$\frac{a_m}{m^2} \cdot \frac{4}{3}$ together with unconditional 10-decimal-digit bounds certifying
the constant $0.9026116569\ldots$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1901_10565.ulamCoeff`: the cumulative three-power Hamming-weight sum
  $a_m = \sum_{i=0}^{m-1} 3^{\mathrm{wt}(i)}$ (OEIS A130665), with binary recurrences
  `ulamCoeff_two_mul`, `ulamCoeff_two_mul_add_one`, `ulamCoeff_two_pow_mul_add`, multiplicative
  dyadic scaling `ulamCoeff_mul_two_pow` and `sum_pow_popcount_mul_two_pow`, monotonicity
  `strictMono_ulamCoeff`, and small odd values `ulamCoeff_three`, `ulamCoeff_five`,
  `ulamCoeff_seven`.
* `Papers.arxiv_1901_10565.ulamCoeff_le_sq`,
  `Papers.arxiv_1901_10565.ulamCoeff_lt_sq_of_not_two_pow`,
  `Papers.arxiv_1901_10565.ulamCoeff_eq_sq_iff`: sharp upper bound $a_n \le n^2$ and
  characterization of equality by $n = 2^k$.
* `Papers.arxiv_1901_10565.ulamDyadicSeq`,
  `Papers.arxiv_1901_10565.existsUnique_odd_ulamDyadicSeq`:
  dyadic generation family $n_m = m \cdot 2^k$ and unique factorization of every positive integer
  into an odd base index and a power of two.
* `Papers.arxiv_1901_10565.ulamQuadLeadCoeff`: rational leading quadratic coefficient
  $\frac{a_m}{m^2} \cdot \frac{4}{3}$, dyadic invariance `ulamQuadLeadCoeff_mul_two_pow`, and
  sharp upper bound `ulamQuadLeadCoeff_le_four_thirds` with equality characterization
  `ulamQuadLeadCoeff_eq_four_thirds_iff`.
* `Papers.arxiv_1901_10565.ulamQuadLeadCoeff_gt_lower`,
  `Papers.arxiv_1901_10565.nine_tenths_bound_lt_ulamQuadLeadCoeff`,
  `Papers.arxiv_1901_10565.ulamMinWitness`,
  `Papers.arxiv_1901_10565.ulamQuadLeadCoeff_ulamMinWitness_lt`: unconditional rational lower bound
  $0.902611656901 < \frac{a_m}{m^2} \cdot \frac{4}{3}$ for all $m \ge 1$ and explicit witness
  $m = 6130855341$ satisfying $\frac{a_m}{m^2} \cdot \frac{4}{3} < 0.9026116570$.

## Source correspondence

* `UWCA_3.tex` / `uwca_4.tex` (`arXiv:1901.10565v2`):
  * Section 2, lines 73–108, Equations (1)–(3) — `ulamDyadicSeq`, `existsUnique_odd_ulamDyadicSeq`,
    `ulamCoeff`, `ulamCoeff_two_pow`, `ulamCoeff_mul_two_pow`, `sum_pow_popcount_mul_two_pow`.
  * Section 2, lines 109–146, Equation (4) and Table 1 — `ulamQuadLeadCoeff`,
    `ulamQuadLeadCoeff_one`, `ulamQuadLeadCoeff_mul_two_pow`, `ulamCoeff_three`, `ulamCoeff_five`,
    `ulamCoeff_seven`, `ulamCoeff_le_sq`, `ulamCoeff_eq_sq_iff`,
    `ulamQuadLeadCoeff_le_four_thirds`.
  * Section 3, lines 148–157 — `ulamQuadLeadCoeff_gt_lower`,
    `nine_tenths_bound_lt_ulamQuadLeadCoeff`, `ulamMinWitness`,
    `ulamQuadLeadCoeff_ulamMinWitness_lt`.
-/

public section

namespace Papers.arxiv_1901_10565

/-! ### OEIS A130665 cumulative Hamming-weight sum `ulamCoeff` -/

/-- The cumulative Hamming-weight power sum $a_m = \sum_{i=0}^{m-1} 3^{\mathrm{wt}(i)}$
(OEIS A130665), governing the quadratic growth coefficients of the Ulam–Warburton cellular
automaton. -/
def ulamCoeff (m : ℕ) : ℕ :=
  ∑ i ∈ Finset.range m, 3 ^ i.popcount

/-- Definitional expansion of `Papers.arxiv_1901_10565.ulamCoeff` as a finite range sum. -/
theorem ulamCoeff_def (m : ℕ) : ulamCoeff m = ∑ i ∈ Finset.range m, 3 ^ i.popcount := by
  rfl

/-- At $m = 0$, the empty cumulative sum `ulamCoeff 0` equals `0`. -/
@[simp, grind =]
theorem ulamCoeff_zero : ulamCoeff 0 = 0 := by
  simp [ulamCoeff_def]

/-- Single-step recurrence $a_{m+1} = a_m + 3^{\mathrm{wt}(m)}$ for `ulamCoeff`. -/
theorem ulamCoeff_succ (m : ℕ) : ulamCoeff (m + 1) = ulamCoeff m + 3 ^ m.popcount := by
  rw [ulamCoeff_def, ulamCoeff_def, Finset.sum_range_succ]

/-- At $m = 1$, `ulamCoeff 1` equals `1`. -/
@[simp, grind =]
theorem ulamCoeff_one : ulamCoeff 1 = 1 := by
  rw [ulamCoeff_succ, ulamCoeff_zero, Nat.popcount_zero, pow_zero, zero_add]

/-- For every positive integer $m \ge 1$, `ulamCoeff m` is strictly positive. -/
theorem ulamCoeff_pos {m : ℕ} (hm : 1 ≤ m) : 0 < ulamCoeff m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [ulamCoeff_succ]
  have hpow : 0 < 3 ^ k.popcount := pow_pos (by omega) _
  omega

/-- The sequence `ulamCoeff` is strictly increasing on `ℕ`. -/
theorem strictMono_ulamCoeff : StrictMono ulamCoeff :=
  strictMono_nat_of_lt_succ fun m ↦ by
    rw [ulamCoeff_succ]
    exact Nat.lt_add_of_pos_right (pow_pos (by omega) _)

/-- Doubling the index multiplies `ulamCoeff` by `4`: $a_{2m} = 4 a_m$. -/
@[simp, grind =]
theorem ulamCoeff_two_mul (m : ℕ) : ulamCoeff (2 * m) = 4 * ulamCoeff m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    rw [hstep, ulamCoeff_succ, ulamCoeff_succ, ih, Nat.popcount_two_mul,
      Nat.popcount_two_mul_add_one, pow_succ, ulamCoeff_succ]
    ring

/-- Odd-index binary recurrence $a_{2m+1} = 4 a_m + 3^{\mathrm{wt}(m)}$ for `ulamCoeff`. -/
@[simp, grind =]
theorem ulamCoeff_two_mul_add_one (m : ℕ) :
    ulamCoeff (2 * m + 1) = 4 * ulamCoeff m + 3 ^ m.popcount := by
  rw [ulamCoeff_succ, ulamCoeff_two_mul, Nat.popcount_two_mul]

/-- Binary block decomposition for `ulamCoeff`: whenever $r \le 2^k$,
$a_{2^k q + r} = 4^k a_q + 3^{\mathrm{wt}(q)} a_r$. -/
theorem ulamCoeff_two_pow_mul_add (k q : ℕ) {r : ℕ} (hr : r ≤ 2 ^ k) :
    ulamCoeff (2 ^ k * q + r) = 4 ^ k * ulamCoeff q + 3 ^ q.popcount * ulamCoeff r := by
  induction k generalizing q r with
  | zero =>
    simp only [pow_zero, one_mul] at hr ⊢
    interval_cases r
    · simp
    · rw [ulamCoeff_succ, ulamCoeff_one, mul_one]
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    by_cases hle : r ≤ 2 ^ k
    · have hsplit : 2 ^ (k + 1) * q + r = 2 ^ k * (2 * q) + r := by ring
      rw [hsplit, ih (2 * q) hle, ulamCoeff_two_mul, Nat.popcount_two_mul]
      ring
    · push Not at hle
      set r' : ℕ := r - 2 ^ k
      have hr' : r' ≤ 2 ^ k := by omega
      have hr_eq : r = 2 ^ k * 1 + r' := by omega
      have hsplit : 2 ^ (k + 1) * q + r = 2 ^ k * (2 * q + 1) + r' := by
        rw [show r = 2 ^ k + r' by omega]
        ring
      rw [hsplit, ih (2 * q + 1) hr', hr_eq, ih 1 hr', ulamCoeff_two_mul_add_one,
        Nat.popcount_two_mul_add_one, ulamCoeff_one, Nat.popcount_one, pow_one, pow_succ]
      ring

/-- Scaling the index by $2^k$ scales `ulamCoeff` by $4^k$: $a_{m \cdot 2^k} = a_m \cdot 4^k$. -/
@[simp, grind =]
theorem ulamCoeff_mul_two_pow (m k : ℕ) : ulamCoeff (m * 2 ^ k) = ulamCoeff m * 4 ^ k := by
  have h := ulamCoeff_two_pow_mul_add k m (Nat.zero_le (2 ^ k))
  rw [add_zero, mul_comm (2 ^ k) m, ulamCoeff_zero, mul_zero, add_zero, mul_comm (4 ^ k)] at h
  exact h

/-- At a pure power of two $2^k$, `ulamCoeff (2 ^ k)` equals $4^k$. -/
@[simp, grind =]
theorem ulamCoeff_two_pow (k : ℕ) : ulamCoeff (2 ^ k) = 4 ^ k := by
  simpa using ulamCoeff_mul_two_pow 1 k

/-- Multiplicative dyadic splitting of the Hamming-weight power sum:
$\sum_{i=0}^{m 2^k - 1} 3^{\mathrm{wt}(i)} =
  \left(\sum_{i=0}^{m-1} 3^{\mathrm{wt}(i)}\right)
  \left(\sum_{i=0}^{2^k-1} 3^{\mathrm{wt}(i)}\right)$. -/
theorem sum_pow_popcount_mul_two_pow (m k : ℕ) :
    ∑ i ∈ Finset.range (m * 2 ^ k), 3 ^ i.popcount =
      (∑ i ∈ Finset.range m, 3 ^ i.popcount) * ∑ i ∈ Finset.range (2 ^ k), 3 ^ i.popcount := by
  simp only [← ulamCoeff_def, ulamCoeff_mul_two_pow, ulamCoeff_two_pow]

/-- Evaluation $a_3 = 7$ corresponding to the odd base sequence $n_3$. -/
theorem ulamCoeff_three : ulamCoeff 3 = 7 := by
  rw [show (3 : ℕ) = 2 * 1 + 1 from rfl, ulamCoeff_two_mul_add_one, ulamCoeff_one,
    Nat.popcount_one]
  norm_num

/-- Evaluation $a_5 = 19$ corresponding to the odd base sequence $n_5$. -/
theorem ulamCoeff_five : ulamCoeff 5 = 19 := by
  rw [show (5 : ℕ) = 2 * (2 * 1) + 1 from rfl, ulamCoeff_two_mul_add_one, ulamCoeff_two_mul,
    ulamCoeff_one, Nat.popcount_two_mul, Nat.popcount_one]
  norm_num

/-- Evaluation $a_7 = 37$ corresponding to the odd base sequence $n_7$. -/
theorem ulamCoeff_seven : ulamCoeff 7 = 37 := by
  rw [show (7 : ℕ) = 2 * 3 + 1 from rfl, ulamCoeff_two_mul_add_one, ulamCoeff_three,
    show (3 : ℕ) = 2 * 1 + 1 from rfl, Nat.popcount_two_mul_add_one, Nat.popcount_one]
  norm_num

/-! ### Sharp upper bound $a_n \le n^2$ and power-of-two attainment -/

/-- Sharp quadratic upper bound $a_n \le n^2$ for all natural numbers $n$. -/
theorem ulamCoeff_le_sq (n : ℕ) : ulamCoeff n ≤ n ^ 2 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · set k : ℕ := Nat.log 2 n
      have hk_le : 2 ^ k ≤ n := Nat.pow_log_le_self 2 hn0
      have hk_lt : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) n
      have hpow_pos : 0 < 2 ^ k := by positivity
      set r : ℕ := n - 2 ^ k
      have hr_lt_pow : r < 2 ^ k := by
        have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        omega
      have hr_lt_n : r < n := by omega
      have hn_eq : n = 2 ^ k * 1 + r := by omega
      have h_ih : ulamCoeff r ≤ r ^ 2 := ih r hr_lt_n
      have h4 : 4 ^ k = (2 ^ k) ^ 2 := by
        rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul, mul_comm, pow_mul]
      have hexp := ulamCoeff_two_pow_mul_add k 1 (le_of_lt hr_lt_pow)
      rw [ ← hn_eq, ulamCoeff_one, mul_one, Nat.popcount_one, pow_one, h4] at hexp
      have h_sq : (2 ^ k + r) ^ 2 = n ^ 2 := by
        congr 1
        omega
      nlinarith

/-- Strict inequality $a_n < n^2$ whenever $n \ge 1$ is not a power of two. -/
theorem ulamCoeff_lt_sq_of_not_two_pow {n : ℕ} (hn : 1 ≤ n) (hpow : ∀ k : ℕ, n ≠ 2 ^ k) :
    ulamCoeff n < n ^ 2 := by
  have hn0 : n ≠ 0 := by omega
  set k : ℕ := Nat.log 2 n
  have hk_le : 2 ^ k ≤ n := Nat.pow_log_le_self 2 hn0
  have hk_lt : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) n
  have hne : n ≠ 2 ^ k := hpow k
  set r : ℕ := n - 2 ^ k
  have hr_pos : 1 ≤ r := by omega
  have hr_lt_pow : r < 2 ^ k := by
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    omega
  have hn_eq : n = 2 ^ k * 1 + r := by omega
  have h_le : ulamCoeff r ≤ r ^ 2 := ulamCoeff_le_sq r
  have h4 : 4 ^ k = (2 ^ k) ^ 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul, mul_comm, pow_mul]
  have hexp := ulamCoeff_two_pow_mul_add k 1 (le_of_lt hr_lt_pow)
  rw [← hn_eq, ulamCoeff_one, mul_one, Nat.popcount_one, pow_one, h4] at hexp
  have h_sq : (2 ^ k + r) ^ 2 = n ^ 2 := by
    congr 1
    omega
  nlinarith

/-- For $n \ge 1$, the upper bound $a_n = n^2$ is attained if and only if $n$ is a power of two. -/
theorem ulamCoeff_eq_sq_iff {n : ℕ} (hn : 1 ≤ n) :
    ulamCoeff n = n ^ 2 ↔ ∃ k : ℕ, n = 2 ^ k := by
  constructor
  · intro heq
    by_contra hpow
    push Not at hpow
    exact (ulamCoeff_lt_sq_of_not_two_pow hn hpow).ne heq
  · rintro ⟨k, rfl⟩
    rw [ulamCoeff_two_pow, show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul, mul_comm, pow_mul]

/-! ### Dyadic generation sequences $n_m = m \cdot 2^k$ and leading quadratic coefficients -/

/-- The dyadic generation sequence $n_m(k) = m \cdot 2^k$ indexing quadratic subsequences of the
Ulam–Warburton cellular automaton. -/
def ulamDyadicSeq (m k : ℕ) : ℕ :=
  m * 2 ^ k

/-- Definitional expansion of `Papers.arxiv_1901_10565.ulamDyadicSeq`. -/
theorem ulamDyadicSeq_def (m k : ℕ) : ulamDyadicSeq m k = m * 2 ^ k := by
  rfl

/-- For base index $m = 1$, `ulamDyadicSeq 1 k` is the pure power-of-two sequence $2^k$. -/
@[simp, grind =]
theorem ulamDyadicSeq_one_left (k : ℕ) : ulamDyadicSeq 1 k = 2 ^ k := by
  simp [ulamDyadicSeq_def]

/-- At dyadic exponent $k = 0$, `ulamDyadicSeq m 0` equals the base index $m$. -/
@[simp, grind =]
theorem ulamDyadicSeq_zero_right (m : ℕ) : ulamDyadicSeq m 0 = m := by
  simp [ulamDyadicSeq_def]

/-- Every term of `ulamDyadicSeq m k` with $m \ge 1$ is a positive generation index. -/
theorem ulamDyadicSeq_pos {m : ℕ} (hm : 1 ≤ m) (k : ℕ) : 1 ≤ ulamDyadicSeq m k := by
  rw [ulamDyadicSeq_def]
  have hk : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  exact Nat.mul_le_mul hm hk

private lemma exists_odd_ulamDyadicSeq {n : ℕ} (hn : 1 ≤ n) :
    ∃ p : ℕ × ℕ, Odd p.1 ∧ ulamDyadicSeq p.1 p.2 = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | hodd
    · have hm_pos : 1 ≤ m := by omega
      have hm_lt : m < m + m := by omega
      obtain ⟨⟨q, k⟩, hq_odd, hqk⟩ := ih m hm_lt hm_pos
      refine ⟨(q, k + 1), hq_odd, ?_⟩
      rw [ulamDyadicSeq_def] at hqk ⊢
      dsimp only at hqk ⊢
      rw [pow_succ, ← mul_assoc, hqk]
      omega
    · exact ⟨(n, 0), hodd, by simp⟩

private lemma odd_mul_two_pow_unique {m₁ k₁ m₂ k₂ : ℕ} (hm₁ : Odd m₁) (hm₂ : Odd m₂)
    (heq : m₁ * 2 ^ k₁ = m₂ * 2 ^ k₂) : m₁ = m₂ ∧ k₁ = k₂ := by
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exfalso
    obtain ⟨d, hd_pos, rfl⟩ : ∃ d, 1 ≤ d ∧ k₂ = k₁ + d := ⟨k₂ - k₁, by omega, by omega⟩
    have hpow : 0 < 2 ^ k₁ := by positivity
    have hcancel : m₁ = m₂ * 2 ^ d := by
      apply Nat.mul_right_cancel hpow
      rw [heq, pow_add, ← mul_assoc, mul_right_comm m₂ (2 ^ k₁) (2 ^ d)]
    have heven : Even m₁ := by
      obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le' hd_pos
      refine ⟨m₂ * 2 ^ d', ?_⟩
      rw [hcancel, pow_succ]
      ring
    exact (Nat.not_even_iff_odd.mpr hm₁) heven
  · exact ⟨Nat.mul_right_cancel (by positivity) heq, rfl⟩
  · exfalso
    obtain ⟨d, hd_pos, rfl⟩ : ∃ d, 1 ≤ d ∧ k₁ = k₂ + d := ⟨k₁ - k₂, by omega, by omega⟩
    have hpow : 0 < 2 ^ k₂ := by positivity
    have hcancel : m₂ = m₁ * 2 ^ d := by
      apply Nat.mul_right_cancel hpow
      rw [← heq, pow_add, ← mul_assoc, mul_right_comm m₁ (2 ^ k₂) (2 ^ d)]
    have heven : Even m₂ := by
      obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le' hd_pos
      refine ⟨m₁ * 2 ^ d', ?_⟩
      rw [hcancel, pow_succ]
      ring
    exact (Nat.not_even_iff_odd.mpr hm₂) heven

/-- Every positive integer $n \ge 1$ admits a unique representation $n = m \cdot 2^k$ with $m$ odd
and $k \in \mathbb{N}$, partitioning all positive generations into disjoint odd-indexed dyadic
sequences. -/
theorem existsUnique_odd_ulamDyadicSeq {n : ℕ} (hn : 1 ≤ n) :
    ∃! p : ℕ × ℕ, Odd p.1 ∧ ulamDyadicSeq p.1 p.2 = n := by
  obtain ⟨p, hp⟩ := exists_odd_ulamDyadicSeq hn
  refine ⟨p, hp, ?_⟩
  rintro ⟨m', k'⟩ ⟨hm', hk'⟩
  have heq : m' * 2 ^ k' = p.1 * 2 ^ p.2 := by
    simpa only [ulamDyadicSeq_def] using hk'.trans hp.2.symm
  obtain ⟨hm_eq, hk_eq⟩ := odd_mul_two_pow_unique hm' hp.1 heq
  exact Prod.ext hm_eq hk_eq

/-- The rational leading quadratic coefficient $\frac{a_m}{m^2} \cdot \frac{4}{3}$ governing the
dyadic quadratic $U_m(n_m) = \left(\frac{a_m}{m^2} \cdot \frac{4}{3}\right) n_m^2 - \frac{1}{3}$. -/
def ulamQuadLeadCoeff (m : ℕ) : ℚ :=
  (ulamCoeff m : ℚ) / (m : ℚ) ^ 2 * (4 / 3)

/-- Definitional expansion of `Papers.arxiv_1901_10565.ulamQuadLeadCoeff`. -/
theorem ulamQuadLeadCoeff_def (m : ℕ) :
    ulamQuadLeadCoeff m = (ulamCoeff m : ℚ) / (m : ℚ) ^ 2 * (4 / 3) := by
  rfl

/-- At $m = 0$, `ulamQuadLeadCoeff 0` evaluates to `0`. -/
@[simp, grind =]
theorem ulamQuadLeadCoeff_zero : ulamQuadLeadCoeff 0 = 0 := by
  simp [ulamQuadLeadCoeff_def]

/-- At $m = 1$, the leading quadratic coefficient `ulamQuadLeadCoeff 1` equals $\frac{4}{3}$. -/
@[simp, grind =]
theorem ulamQuadLeadCoeff_one : ulamQuadLeadCoeff 1 = 4 / 3 := by
  simp [ulamQuadLeadCoeff_def]

/-- Dyadic scale invariance: multiplying $m$ by $2^k$ leaves `ulamQuadLeadCoeff` unchanged. -/
@[simp, grind =]
theorem ulamQuadLeadCoeff_mul_two_pow (m k : ℕ) :
    ulamQuadLeadCoeff (m * 2 ^ k) = ulamQuadLeadCoeff m := by
  rw [ulamQuadLeadCoeff_def, ulamQuadLeadCoeff_def, ulamCoeff_mul_two_pow]
  push_cast
  have hsq : ((m : ℚ) * (2 : ℚ) ^ k) ^ 2 = (m : ℚ) ^ 2 * (4 : ℚ) ^ k := by
    rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
    norm_num
  have h4 : (4 : ℚ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  rw [hsq, mul_div_mul_right _ _ h4]

/-- At any power of two $2^k$, `ulamQuadLeadCoeff (2 ^ k)` equals $\frac{4}{3}$. -/
@[simp, grind =]
theorem ulamQuadLeadCoeff_two_pow (k : ℕ) : ulamQuadLeadCoeff (2 ^ k) = 4 / 3 := by
  simpa using ulamQuadLeadCoeff_mul_two_pow 1 k

/-- For every natural number $m$, `ulamQuadLeadCoeff m` is bounded above by $\frac{4}{3}$. -/
theorem ulamQuadLeadCoeff_le_four_thirds (m : ℕ) : ulamQuadLeadCoeff m ≤ 4 / 3 := by
  rcases eq_or_ne m 0 with rfl | hm0
  · norm_num [ulamQuadLeadCoeff_zero]
  · rw [ulamQuadLeadCoeff_def]
    have hm_sq_pos : (0 : ℚ) < (m : ℚ) ^ 2 := by positivity
    have hle : (ulamCoeff m : ℚ) ≤ (m : ℚ) ^ 2 := by exact_mod_cast ulamCoeff_le_sq m
    have hdiv : (ulamCoeff m : ℚ) / (m : ℚ) ^ 2 ≤ 1 := (div_le_one hm_sq_pos).mpr hle
    linarith

/-- Strict upper bound $\mathrm{ulamQuadLeadCoeff}(m) < \frac{4}{3}$ whenever $m \ge 1$ is not a
power of two. -/
theorem ulamQuadLeadCoeff_lt_four_thirds_of_not_two_pow {m : ℕ} (hm : 1 ≤ m)
    (hpow : ∀ k : ℕ, m ≠ 2 ^ k) : ulamQuadLeadCoeff m < 4 / 3 := by
  rw [ulamQuadLeadCoeff_def]
  have hm_sq_pos : (0 : ℚ) < (m : ℚ) ^ 2 := by positivity
  have hlt : (ulamCoeff m : ℚ) < (m : ℚ) ^ 2 := by
    exact_mod_cast ulamCoeff_lt_sq_of_not_two_pow hm hpow
  have hdiv : (ulamCoeff m : ℚ) / (m : ℚ) ^ 2 < 1 := (div_lt_one hm_sq_pos).mpr hlt
  linarith

/-- For $m \ge 1$, the leading coefficient `ulamQuadLeadCoeff m` equals $\frac{4}{3}$ if and only
if $m$ is a power of two. -/
theorem ulamQuadLeadCoeff_eq_four_thirds_iff {m : ℕ} (hm : 1 ≤ m) :
    ulamQuadLeadCoeff m = 4 / 3 ↔ ∃ k : ℕ, m = 2 ^ k := by
  constructor
  · intro heq
    by_contra hpow
    push Not at hpow
    exact (ulamQuadLeadCoeff_lt_four_thirds_of_not_two_pow hm hpow).ne heq
  · rintro ⟨k, rfl⟩
    exact ulamQuadLeadCoeff_two_pow k

/-- For every positive integer $m \ge 1$, `ulamQuadLeadCoeff m` is strictly positive. -/
theorem ulamQuadLeadCoeff_pos {m : ℕ} (hm : 1 ≤ m) : 0 < ulamQuadLeadCoeff m := by
  rw [ulamQuadLeadCoeff_def]
  have ha : 0 < ulamCoeff m := ulamCoeff_pos hm
  positivity

/-! ### Exact 10-decimal-digit rational bounds on `ulamQuadLeadCoeff` -/

private inductive PrefixTree : Type
  | leaf : PrefixTree
  | branch : PrefixTree → PrefixTree → PrefixTree

private def ulamPrefixTree : PrefixTree :=
  .branch
    (.branch .leaf
      (.branch .leaf
        (.branch
          (.branch .leaf
            (.branch
              (.branch .leaf .leaf)
              (.branch
                (.branch .leaf
                  (.branch
                    (.branch .leaf
                      (.branch .leaf
                        (.branch
                          (.branch .leaf
                            (.branch
                              (.branch .leaf .leaf)
                              (.branch
                                (.branch .leaf
                                  (.branch
                                    (.branch .leaf
                                      (.branch .leaf
                                        (.branch
                                          (.branch .leaf
                                            (.branch .leaf
                                              (.branch
                                                (.branch .leaf
                                                  (.branch
                                                    (.branch .leaf .leaf)
                                                    (.branch
                                                      (.branch .leaf
                                                        (.branch
                                                          (.branch .leaf .leaf)
                                                          .leaf))
                                                      .leaf)))
                                                .leaf)))
                                          .leaf)))
                                    .leaf))
                                .leaf)))
                          .leaf)))
                    .leaf))
                .leaf)))
          .leaf)))
    .leaf

private def checkPrefixTree : PrefixTree → ℕ → ℕ → ℕ → Bool
  | .leaf, q, aq, p3 =>
    if p3 ≤ q + 1 then
      decide (2707834970703 * ((q + 1) ^ 2 - p3) < 4000000000000 * aq)
    else
      decide (2707834970703 * q ^ 2 * p3 < 4000000000000 * aq * (p3 - 1))
  | .branch l r, q, aq, p3 =>
    decide (2707834970703 * q ^ 2 < 4000000000000 * aq) &&
      checkPrefixTree l (2 * q) (4 * aq) p3 &&
      checkPrefixTree r (2 * q + 1) (4 * aq + p3) (3 * p3)

private lemma checkPrefixTree_root : checkPrefixTree ulamPrefixTree 1 1 3 = true :=
  rfl

private abbrev ulamLowerRatio : ℚ := 2707834970703 / 4000000000000

private lemma checkPrefixTree_leaf_sound {q s r : ℕ}
    (hcheck : checkPrefixTree .leaf q (ulamCoeff q) (3 ^ q.popcount) = true)
    (hq2 : 2 ≤ q) (hr : r < 2 ^ s)
    (hIH : ∀ m < 2 ^ s * q + r, ulamLowerRatio * (m : ℚ) ^ 2 ≤ (ulamCoeff m : ℚ)) :
    ulamLowerRatio * ((2 ^ s * q + r : ℕ) : ℚ) ^ 2 < (ulamCoeff (2 ^ s * q + r) : ℚ) := by
  have hs_pos : 0 < 2 ^ s := by positivity
  have hr_lt_n : r < 2 ^ s * q + r := by nlinarith
  have hr_ih : ulamLowerRatio * (r : ℚ) ^ 2 ≤ (ulamCoeff r : ℚ) := hIH r hr_lt_n
  have hexp := ulamCoeff_two_pow_mul_add s q (le_of_lt hr)
  have h4 : 4 ^ s = (2 ^ s) ^ 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul, mul_comm, pow_mul]
  rw [h4] at hexp
  let p3 : ℕ := 3 ^ q.popcount
  have hp3_pos : 1 ≤ p3 := Nat.one_le_pow _ 3 (by decide)
  let x : ℚ := (2 : ℚ) ^ s
  let rq : ℚ := (r : ℚ)
  let qq : ℚ := (q : ℚ)
  let aqq : ℚ := (ulamCoeff q : ℚ)
  let p3q : ℚ := (p3 : ℚ)
  have hx_pos : 0 < x := by positivity
  have hrq_nonneg : 0 ≤ rq := by positivity
  have hrq_lt_x : rq < x := by
    change (r : ℚ) < (2 : ℚ) ^ s
    exact_mod_cast hr
  have hc0_pos : 0 < ulamLowerRatio := by norm_num [ulamLowerRatio]
  have hp3q_ge_one : 1 ≤ p3q := by
    change ((1 : ℕ) : ℚ) ≤ (p3 : ℚ)
    exact_mod_cast hp3_pos
  have ha_ge : x ^ 2 * aqq + p3q * (ulamLowerRatio * rq ^ 2) ≤
      (ulamCoeff (2 ^ s * q + r) : ℚ) := by
    have hexp_q : (ulamCoeff (2 ^ s * q + r) : ℚ) = x ^ 2 * aqq + p3q * (ulamCoeff r : ℚ) := by
      have hq : ((ulamCoeff (2 ^ s * q + r) : ℕ) : ℚ) =
          (((2 ^ s) ^ 2 * ulamCoeff q + p3 * ulamCoeff r : ℕ) : ℚ) := by
        exact_mod_cast hexp
      push_cast at hq
      exact hq
    rw [hexp_q]
    have hp3q_nonneg : 0 ≤ p3q := by linarith
    nlinarith
  have hcast_lhs : ((2 ^ s * q + r : ℕ) : ℚ) = x * qq + rq := by push_cast; ring
  rw [hcast_lhs]
  suffices hD : 0 < x ^ 2 * (aqq - ulamLowerRatio * qq ^ 2) -
      2 * ulamLowerRatio * qq * x * rq + ulamLowerRatio * (p3q - 1) * rq ^ 2 by
    linarith
  dsimp only [checkPrefixTree] at hcheck
  split_ifs at hcheck with hp3_le
  · have hnat : 2707834970703 * ((q + 1) ^ 2 - p3) < 4000000000000 * ulamCoeff q :=
      of_decide_eq_true hcheck
    have hp3_le' : p3 ≤ q + 1 := hp3_le
    have hsub_le : p3 ≤ (q + 1) ^ 2 := by nlinarith
    have hnat_q : (2707834970703 : ℚ) * ((qq + 1) ^ 2 - p3q) < 4000000000000 * aqq := by
      have hcast_sub : (((q + 1) ^ 2 - p3 : ℕ) : ℚ) = (qq + 1) ^ 2 - p3q := by
        rw [Nat.cast_sub hsub_le]
        push_cast
        ring
      have hq_ineq : ((2707834970703 * ((q + 1) ^ 2 - p3) : ℕ) : ℚ) <
          ((4000000000000 * ulamCoeff q : ℕ) : ℚ) := by exact_mod_cast hnat
      push_cast at hq_ineq
      rw [hcast_sub] at hq_ineq
      exact hq_ineq
    have hmargin : 0 < aqq - ulamLowerRatio * ((qq + 1) ^ 2 - p3q) := by
      dsimp only [ulamLowerRatio]
      linarith
    have hp3q_le : p3q - 1 ≤ qq := by
      have hp3_q : (p3 : ℚ) ≤ ((q + 1 : ℕ) : ℚ) := by exact_mod_cast hp3_le
      push_cast at hp3_q
      linarith
    have hterm2_inner : 0 ≤ 2 * qq * x - (p3q - 1) * (x + rq) := by
      have hsum_le : x + rq ≤ 2 * x := by linarith
      nlinarith
    have hterm1 : 0 < x ^ 2 * (aqq - ulamLowerRatio * ((qq + 1) ^ 2 - p3q)) :=
      mul_pos (sq_pos_of_pos hx_pos) hmargin
    have hterm2 : 0 ≤ ulamLowerRatio * (x - rq) * (2 * qq * x - (p3q - 1) * (x + rq)) :=
      mul_nonneg (mul_nonneg (le_of_lt hc0_pos) (by linarith)) hterm2_inner
    have hident : x ^ 2 * (aqq - ulamLowerRatio * qq ^ 2) -
        2 * ulamLowerRatio * qq * x * rq + ulamLowerRatio * (p3q - 1) * rq ^ 2 =
        x ^ 2 * (aqq - ulamLowerRatio * ((qq + 1) ^ 2 - p3q)) +
          ulamLowerRatio * (x - rq) * (2 * qq * x - (p3q - 1) * (x + rq)) := by
      ring
    linarith
  · push Not at hp3_le
    have hnat : 2707834970703 * q ^ 2 * p3 < 4000000000000 * ulamCoeff q * (p3 - 1) :=
      of_decide_eq_true hcheck
    have hnat_q : (2707834970703 : ℚ) * qq ^ 2 * p3q < 4000000000000 * aqq * (p3q - 1) := by
      have hcast_sub : ((p3 - 1 : ℕ) : ℚ) = p3q - 1 := by
        rw [Nat.cast_sub hp3_pos, Nat.cast_one]
      have hq_ineq : ((2707834970703 * q ^ 2 * p3 : ℕ) : ℚ) <
          ((4000000000000 * ulamCoeff q * (p3 - 1) : ℕ) : ℚ) := by exact_mod_cast hnat
      push_cast at hq_ineq
      rw [hcast_sub] at hq_ineq
      exact hq_ineq
    have hmargin : 0 < aqq * (p3q - 1) - ulamLowerRatio * qq ^ 2 * p3q := by
      dsimp only [ulamLowerRatio]
      linarith
    have hp3q_gt_one : 0 < p3q - 1 := by
      have hp3_gt : ((q + 1 : ℕ) : ℚ) < (p3 : ℚ) := by exact_mod_cast hp3_le
      push_cast at hp3_gt
      have hqq_nonneg : 0 ≤ qq := by positivity
      linarith
    have hterm1 : 0 ≤ ulamLowerRatio * ((p3q - 1) * rq - qq * x) ^ 2 :=
      mul_nonneg (le_of_lt hc0_pos) (sq_nonneg _)
    have hterm2 : 0 < x ^ 2 * (aqq * (p3q - 1) - ulamLowerRatio * qq ^ 2 * p3q) :=
      mul_pos (sq_pos_of_pos hx_pos) hmargin
    have hident : (p3q - 1) * (x ^ 2 * (aqq - ulamLowerRatio * qq ^ 2) -
        2 * ulamLowerRatio * qq * x * rq + ulamLowerRatio * (p3q - 1) * rq ^ 2) =
        ulamLowerRatio * ((p3q - 1) * rq - qq * x) ^ 2 +
          x ^ 2 * (aqq * (p3q - 1) - ulamLowerRatio * qq ^ 2 * p3q) := by
      ring
    have hprod_pos : 0 < (p3q - 1) * (x ^ 2 * (aqq - ulamLowerRatio * qq ^ 2) -
        2 * ulamLowerRatio * qq * x * rq + ulamLowerRatio * (p3q - 1) * rq ^ 2) := by
      linarith
    exact (mul_pos_iff_of_pos_left hp3q_gt_one).mp hprod_pos

private lemma checkPrefixTree_sound :
    ∀ (t : PrefixTree) (q s r : ℕ),
      checkPrefixTree t q (ulamCoeff q) (3 ^ q.popcount) = true →
      1 ≤ q →
      (t = .leaf → 2 ≤ q) →
      r < 2 ^ s →
      (∀ m < 2 ^ s * q + r, ulamLowerRatio * (m : ℚ) ^ 2 ≤ (ulamCoeff m : ℚ)) →
      ulamLowerRatio * ((2 ^ s * q + r : ℕ) : ℚ) ^ 2 < (ulamCoeff (2 ^ s * q + r) : ℚ)
  | .leaf, q, s, r, hcheck, _, hleaf, hr, hIH =>
    checkPrefixTree_leaf_sound hcheck (hleaf rfl) hr hIH
  | .branch l tr, q, s, r, hcheck, hq, _, hr, hIH => by
    dsimp only [checkPrefixTree] at hcheck
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
    rcases hcheck with ⟨⟨hnode, hl⟩, hr_tree⟩
    cases s with
    | zero =>
      have hr0 : r = 0 := by simpa using hr
      subst hr0
      simp only [pow_zero, one_mul, add_zero]
      have hq_ineq : (2707834970703 : ℚ) * (q : ℚ) ^ 2 < 4000000000000 * (ulamCoeff q : ℚ) := by
        exact_mod_cast hnode
      dsimp only [ulamLowerRatio]
      linarith
    | succ s' =>
      have hpow : 2 ^ (s' + 1) = 2 * 2 ^ s' := by ring
      by_cases hlt : r < 2 ^ s'
      · have hsplit : 2 ^ (s' + 1) * q + r = 2 ^ s' * (2 * q) + r := by ring
        have hl' : checkPrefixTree l (2 * q) (ulamCoeff (2 * q)) (3 ^ (2 * q).popcount) = true := by
          rwa [ulamCoeff_two_mul, Nat.popcount_two_mul]
        rw [hsplit]
        exact checkPrefixTree_sound l (2 * q) s' r hl' (by omega) (fun _ ↦ by omega) hlt
          (by rwa [← hsplit])
      · push Not at hlt
        set r' : ℕ := r - 2 ^ s'
        have hr'_lt : r' < 2 ^ s' := by omega
        have hsplit : 2 ^ (s' + 1) * q + r = 2 ^ s' * (2 * q + 1) + r' := by
          rw [show r = 2 ^ s' + r' by omega]
          ring
        have hr_tree' : checkPrefixTree tr (2 * q + 1) (ulamCoeff (2 * q + 1))
            (3 ^ (2 * q + 1).popcount) = true := by
          rwa [ulamCoeff_two_mul_add_one, Nat.popcount_two_mul_add_one, pow_succ']
        rw [hsplit]
        exact checkPrefixTree_sound tr (2 * q + 1) s' r' hr_tree' (by omega) (fun _ ↦ by omega)
          hr'_lt (by rwa [← hsplit])

private lemma ulamLowerRatio_mul_sq_lt_ulamCoeff :
    ∀ n : ℕ, (ulamLowerRatio * (n : ℚ) ^ 2 ≤ (ulamCoeff n : ℚ)) ∧
      (1 ≤ n → ulamLowerRatio * (n : ℚ) ^ 2 < (ulamCoeff n : ℚ)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · refine ⟨by simp [ulamLowerRatio], fun h ↦ by omega⟩
    · have hstrict : ulamLowerRatio * (n : ℚ) ^ 2 < (ulamCoeff n : ℚ) := by
        set s : ℕ := Nat.log 2 n
        have hs_le : 2 ^ s ≤ n := Nat.pow_log_le_self 2 hn0
        have hs_lt : n < 2 ^ (s + 1) := Nat.lt_pow_succ_log_self (by decide) n
        set r : ℕ := n - 2 ^ s
        have hr_lt : r < 2 ^ s := by
          have h2 : 2 ^ (s + 1) = 2 * 2 ^ s := by ring
          omega
        have hn_eq : 2 ^ s * 1 + r = n := by omega
        have hroot : checkPrefixTree ulamPrefixTree 1 (ulamCoeff 1) (3 ^ (1 : ℕ).popcount) =
            true := by
          rw [ulamCoeff_one, Nat.popcount_one, pow_one]
          exact checkPrefixTree_root
        have hres := checkPrefixTree_sound ulamPrefixTree 1 s r hroot le_rfl
          (by rintro ⟨⟩) hr_lt (fun m hm ↦ (ih m (by omega)).1)
        rwa [hn_eq] at hres
      exact ⟨le_of_lt hstrict, fun _ ↦ hstrict⟩

/-- Strict rational lower bound $\frac{902611656901}{10^{12}} < \mathrm{ulamQuadLeadCoeff}(m)$
valid unconditionally for every positive integer $m \ge 1$. -/
theorem ulamQuadLeadCoeff_gt_lower {m : ℕ} (hm : 1 ≤ m) :
    (902611656901 : ℚ) / 10 ^ 12 < ulamQuadLeadCoeff m := by
  have hlt := (ulamLowerRatio_mul_sq_lt_ulamCoeff m).2 hm
  rw [ulamQuadLeadCoeff_def]
  have hm_sq_pos : (0 : ℚ) < (m : ℚ) ^ 2 := by positivity
  have hdiv : ulamLowerRatio < (ulamCoeff m : ℚ) / (m : ℚ) ^ 2 :=
    (lt_div_iff₀ hm_sq_pos).mpr hlt
  have hconst : (902611656901 : ℚ) / 10 ^ 12 = ulamLowerRatio * (4 / 3) := by
    norm_num [ulamLowerRatio]
  linarith

/-- Strict 10-decimal-digit lower bound
$\frac{9026116569}{10^{10}} < \mathrm{ulamQuadLeadCoeff}(m)$ for every positive integer
$m \ge 1$. -/
theorem nine_tenths_bound_lt_ulamQuadLeadCoeff {m : ℕ} (hm : 1 ≤ m) :
    (9026116569 : ℚ) / 10 ^ 10 < ulamQuadLeadCoeff m := by
  have h := ulamQuadLeadCoeff_gt_lower hm
  have hstep : (9026116569 : ℚ) / 10 ^ 10 < (902611656901 : ℚ) / 10 ^ 12 := by norm_num
  exact hstep.trans h

/-! ### Explicit upper-bound witness `ulamMinWitness = 6130855341` -/

/-- Explicit positive integer witness $m = 6130855341$ whose dyadic leading coefficient satisfies
$\mathrm{ulamQuadLeadCoeff}(m) < \frac{9026116570}{10^{10}}$, certifying the tenth decimal digit
of $0.9026116569\ldots$. -/
def ulamMinWitness : ℕ :=
  6130855341

/-- Definitional value of `Papers.arxiv_1901_10565.ulamMinWitness`. -/
theorem ulamMinWitness_def : ulamMinWitness = 6130855341 := by
  rfl

/-- Positivity bound $1 \le \mathrm{ulamMinWitness}$. -/
theorem ulamMinWitness_pos : 1 ≤ ulamMinWitness := by
  rw [ulamMinWitness_def]
  decide

private def popcountFast : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n =>
    cond (n == 0) 0 <|
      cond (n % 2 == 0) (popcountFast fuel (n / 2)) (popcountFast fuel (n / 2) + 1)

private lemma popcountFast_eq :
    ∀ (fuel n : ℕ), n < 2 ^ fuel → popcountFast fuel n = n.popcount
  | 0, n, hn => by
    have hn0 : n = 0 := by simpa using hn
    subst hn0
    simp [popcountFast]
  | fuel + 1, n, hn => by
    dsimp only [popcountFast]
    cases hbeq0 : (n == 0)
    · have hn0 : n ≠ 0 := beq_eq_false_iff_ne.mp hbeq0
      have hhalf : n / 2 < 2 ^ fuel := by
        have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      have ih := popcountFast_eq fuel (n / 2) hhalf
      rw [Bool.cond_false, ih]
      cases hbeqm : (n % 2 == 0)
      · have hmod : n % 2 ≠ 0 := beq_eq_false_iff_ne.mp hbeqm
        have hn_eq : n = 2 * (n / 2) + 1 := by omega
        rw [Bool.cond_false]
        conv_rhs => rw [hn_eq]
        rw [Nat.popcount_two_mul_add_one]
      · have hmod : n % 2 = 0 := beq_iff_eq.mp hbeqm
        have hn_eq : n = 2 * (n / 2) := by omega
        rw [Bool.cond_true]
        conv_rhs => rw [hn_eq]
        rw [Nat.popcount_two_mul]
    · have hn0 : n = 0 := beq_iff_eq.mp hbeq0
      subst hn0
      simp

private def ulamCoeffFast : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n =>
    cond (n == 0) 0 <|
      cond (n % 2 == 0) (4 * ulamCoeffFast fuel (n / 2))
        (4 * ulamCoeffFast fuel (n / 2) + 3 ^ popcountFast fuel (n / 2))

private lemma ulamCoeffFast_eq :
    ∀ (fuel n : ℕ), n < 2 ^ fuel → ulamCoeffFast fuel n = ulamCoeff n
  | 0, n, hn => by
    have hn0 : n = 0 := by simpa using hn
    subst hn0
    simp [ulamCoeffFast]
  | fuel + 1, n, hn => by
    dsimp only [ulamCoeffFast]
    cases hbeq0 : (n == 0)
    · have hn0 : n ≠ 0 := beq_eq_false_iff_ne.mp hbeq0
      have hhalf : n / 2 < 2 ^ fuel := by
        have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      have ih := ulamCoeffFast_eq fuel (n / 2) hhalf
      have ihp := popcountFast_eq fuel (n / 2) hhalf
      rw [Bool.cond_false, ih, ihp]
      cases hbeqm : (n % 2 == 0)
      · have hmod : n % 2 ≠ 0 := beq_eq_false_iff_ne.mp hbeqm
        have hn_eq : n = 2 * (n / 2) + 1 := by omega
        rw [Bool.cond_false]
        conv_rhs => rw [hn_eq]
        rw [ulamCoeff_two_mul_add_one]
      · have hmod : n % 2 = 0 := beq_iff_eq.mp hbeqm
        have hn_eq : n = 2 * (n / 2) := by omega
        rw [Bool.cond_true]
        conv_rhs => rw [hn_eq]
        rw [ulamCoeff_two_mul]
    · have hn0 : n = 0 := beq_iff_eq.mp hbeq0
      subst hn0
      simp

/-- Exact evaluation $a_{6130855341} = 25445110390171498369$ at `ulamMinWitness`. -/
theorem ulamCoeff_ulamMinWitness : ulamCoeff ulamMinWitness = 25445110390171498369 := by
  have hlt : 6130855341 < 2 ^ 33 := by norm_num
  have hfast := ulamCoeffFast_eq 33 6130855341 hlt
  have heval : ulamCoeffFast 33 6130855341 = 25445110390171498369 := by rfl
  rw [ulamMinWitness_def, ← hfast, heval]

/-- At `ulamMinWitness = 6130855341`, the leading quadratic coefficient strictly precedes
$\frac{9026116570}{10^{10}}$, matching `nine_tenths_bound_lt_ulamQuadLeadCoeff` to 10 decimal
places. -/
theorem ulamQuadLeadCoeff_ulamMinWitness_lt :
    ulamQuadLeadCoeff ulamMinWitness < (9026116570 : ℚ) / 10 ^ 10 := by
  rw [ulamQuadLeadCoeff_def, ulamCoeff_ulamMinWitness, ulamMinWitness_def]
  norm_num

end Papers.arxiv_1901_10565

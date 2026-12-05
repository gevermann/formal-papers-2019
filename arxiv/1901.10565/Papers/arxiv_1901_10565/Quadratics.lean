module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mike Warburton,
"Ulam-Warburton Automaton - Counting Cells with Quadratics", arXiv:1901.10565 (v2),
https://arxiv.org/abs/1901.10565. Original paper copyright (c) 2019 Mike Warburton,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_1901_10565.Automaton
public import Papers.arxiv_1901_10565.Coeff

/-!
# Quadratic Cell-Counting Sequences of the Ulam–Warburton Cellular Automaton

This module formalizes Section 1 (lines 35, 40–47) and Section 2 (lines 73–146, Equations (1)–(4)
and Table 1) of Mike Warburton, *Ulam-Warburton Automaton - Counting Cells with Quadratics*
(`arXiv:1901.10565v2`), under standard Lean axioms.

Connecting the genuine two-dimensional grid cellular automaton counts `ulamStageCount` and
`ulamTotalCount` (`Papers.arxiv_1901_10565.Automaton`) with the OEIS A130665 cumulative
Hamming-weight coefficients `ulamCoeff`, dyadic sequences `ulamDyadicSeq`, and leading quadratic
coefficients `ulamQuadLeadCoeff` (`Papers.arxiv_1901_10565.Coeff`), we prove:
1. The universal sharp upper bound $U(n) \le U_{\mathrm{sub}}(n) = \frac{4}{3} n^2 - \frac{1}{3}$
   for all $n \ge 1$, attained if and only if $n = 2^k$.
2. Every numbered and unnumbered algebraic step in Section 2 (Equations (1)–(4)), culminating in
   the dyadic quadratic enumeration theorem
   $$U(m \cdot 2^k) = \frac{a_m}{m^2} \frac{4}{3} (m \cdot 2^k)^2 - \frac{1}{3}
     = a_m \frac{4}{3} 2^{2k} - \frac{1}{3} \qquad (m \ge 1, \; k \ge 0),$$
   together with the unique odd-branch quadratic partition of all positive generations $n \ge 1$.
3. Explicit closed-form quadratics for the odd base branches $m = 1, 3, 5, 7$, exact verification
   of Figure 1 ($U(14) = 197$), and complete kernel-checked verification of all rows $k = 0, \dots,
   8$ of Table 1.

## Main declarations

- `Papers.arxiv_1901_10565.ulamSharpUpperBound`,
  `Papers.arxiv_1901_10565.cast_ulamTotalCount_le_ulamSharpUpperBound`,
  `Papers.arxiv_1901_10565.cast_ulamTotalCount_lt_ulamSharpUpperBound_of_not_two_pow`,
  `Papers.arxiv_1901_10565.cast_ulamTotalCount_two_pow_eq_ulamSharpUpperBound`,
  `Papers.arxiv_1901_10565.cast_ulamTotalCount_eq_ulamSharpUpperBound_iff`:
  the sharp upper bound $U_{\mathrm{sub}}(n) = \frac{4}{3} n^2 - \frac{1}{3}$ and its exact
  attainment solely at powers of two.
- `Papers.arxiv_1901_10565.ulamQuadratic`, `Papers.arxiv_1901_10565.ulamDyadicQuadratic`,
  `Papers.arxiv_1901_10565.cast_ulamTotalCount_ulamDyadicSeq_eq_sum`,
  `Papers.arxiv_1901_10565.four_thirds_sum_two_pow_sub_one_third`,
  `Papers.arxiv_1901_10565.four_thirds_sum_mul_two_pow_sub_one_third`,
  `Papers.arxiv_1901_10565.cast_ulamTotalCount_ulamDyadicSeq_eq_ulamCoeff_mul_sum`,
  `Papers.arxiv_1901_10565.cast_ulamTotalCount_ulamDyadicSeq`,
  `Papers.arxiv_1901_10565.cast_ulamTotalCount_ulamDyadicSeq_eq_ulamQuadratic`,
  `Papers.arxiv_1901_10565.cast_ulamTotalCount_ulamDyadicSeq_eq_two_pow`,
  `Papers.arxiv_1901_10565.existsUnique_odd_branch_ulamQuadratic`:
  the quadratic family $U_m(n_m)$, $k$-indexed form $U_m(k)$, Equations (1)–(4), and unique
  odd-branch quadratic representation of all positive generations.
- `Papers.arxiv_1901_10565.ulamTotalCount_two_pow`,
  `Papers.arxiv_1901_10565.ulamTotalCount_three_mul_two_pow`,
  `Papers.arxiv_1901_10565.ulamTotalCount_five_mul_two_pow`,
  `Papers.arxiv_1901_10565.ulamTotalCount_seven_mul_two_pow`,
  `Papers.arxiv_1901_10565.ulamTotalCount_fourteen`,
  `Papers.arxiv_1901_10565.table_ulamDyadicSeq_one`,
  `Papers.arxiv_1901_10565.table_ulamDyadicSeq_three`,
  `Papers.arxiv_1901_10565.table_ulamDyadicSeq_five`,
  `Papers.arxiv_1901_10565.table_ulamDyadicSeq_seven`:
  closed-form odd-branch formulas, Figure 1 ($n = 14$), and Table 1 ($U_1, U_3, U_5, U_7$ for
  $0 \le k \le 8$).

## Source correspondence

- `UWCA_3.tex` / `uwca_4.tex` (`arXiv:1901.10565v2`):
  - Section 1, Figure 1 (line 35): `ulamTotalCount_fourteen`.
  - Section 1, lines 40–47: `ulamSharpUpperBound`, `cast_ulamTotalCount_le_ulamSharpUpperBound`,
    `cast_ulamTotalCount_two_pow_eq_ulamSharpUpperBound`,
    `cast_ulamTotalCount_eq_ulamSharpUpperBound_iff`, `existsUnique_odd_branch_ulamQuadratic`.
  - Section 2, Equation (1) (line 76): `cast_ulamTotalCount_ulamDyadicSeq_eq_sum`.
  - Section 2, Equation (2) & $k$-form (lines 83, 90): `four_thirds_sum_two_pow_sub_one_third`,
    `cast_ulamTotalCount_two_pow_eq_two_pow_two_mul`.
  - Section 2, Equation (3) & line 112 (lines 98, 112):
    `four_thirds_sum_mul_two_pow_sub_one_third`,
    `cast_ulamTotalCount_ulamDyadicSeq_eq_ulamCoeff_mul_sum`.
  - Section 2, Equation (4) & $k$-form (lines 119, 127): `ulamQuadratic`, `ulamDyadicQuadratic`,
    `cast_ulamTotalCount_ulamDyadicSeq`, `cast_ulamTotalCount_ulamDyadicSeq_eq_ulamQuadratic`,
    `cast_ulamTotalCount_ulamDyadicSeq_eq_two_pow`, `cast_ulamTotalCount_ulamDyadicSeq_real`,
    `three_mul_ulamTotalCount_ulamDyadicSeq_add_one`.
  - Section 2, Table 1 (lines 130–146): `ulamTotalCount_two_pow`,
    `ulamTotalCount_three_mul_two_pow`, `ulamTotalCount_five_mul_two_pow`,
    `ulamTotalCount_seven_mul_two_pow`, `table_ulamDyadicSeq_one`, `table_ulamDyadicSeq_three`,
    `table_ulamDyadicSeq_five`, `table_ulamDyadicSeq_seven`.
-/

public section

namespace Papers.arxiv_1901_10565

/-! ### 1. Sharp upper bound function $U_{\mathrm{sub}}(n)$ and `ulamCoeff` bridge -/

/-- The sharp upper bound quadratic $U_{\mathrm{sub}}(x) = \frac{4}{3} x^2 - \frac{1}{3}$ for total
active cells of the Ulam–Warburton cellular automaton. -/
def ulamSharpUpperBound (x : ℚ) : ℚ :=
  4 / 3 * x ^ 2 - 1 / 3

/-- Definitional expansion of `Papers.arxiv_1901_10565.ulamSharpUpperBound`. -/
theorem ulamSharpUpperBound_def (x : ℚ) :
    ulamSharpUpperBound x = 4 / 3 * x ^ 2 - 1 / 3 := by rfl

/-- Evaluation $U_{\mathrm{sub}}(0) = -\frac{1}{3}$. -/
@[simp, grind =] theorem ulamSharpUpperBound_zero : ulamSharpUpperBound 0 = -1 / 3 := by
  rw [ulamSharpUpperBound_def]; norm_num

/-- Evaluation $U_{\mathrm{sub}}(1) = 1$, matching $U(1) = 1$ at generation $1$. -/
@[simp, grind =] theorem ulamSharpUpperBound_one : ulamSharpUpperBound 1 = 1 := by
  rw [ulamSharpUpperBound_def]; norm_num

/-- Integer identity $3 U(n) + 1 = 4 a_n$ linking `Papers.arxiv_1901_10565.ulamTotalCount` to
`Papers.arxiv_1901_10565.ulamCoeff` for $n \ge 1$. -/
theorem three_mul_ulamTotalCount_add_one_eq_four_mul_ulamCoeff {n : ℕ} (hn : 1 ≤ n) :
    3 * ulamTotalCount n + 1 = 4 * ulamCoeff n := by
  rw [three_mul_ulamTotalCount_add_one hn, ulamCoeff_def]

/-- Rational identity $U(n) = \frac{4}{3} a_n - \frac{1}{3}$ for $n \ge 1$. -/
theorem cast_ulamTotalCount_eq_ulamCoeff_rat {n : ℕ} (hn : 1 ≤ n) :
    (ulamTotalCount n : ℚ) = 4 / 3 * (ulamCoeff n : ℚ) - 1 / 3 := by
  have h : (3 : ℚ) * (ulamTotalCount n : ℚ) + 1 = 4 * (ulamCoeff n : ℚ) := by
    exact_mod_cast three_mul_ulamTotalCount_add_one_eq_four_mul_ulamCoeff hn
  linarith

/-- Real identity $U(n) = \frac{4}{3} a_n - \frac{1}{3}$ for $n \ge 1$. -/
theorem cast_ulamTotalCount_eq_ulamCoeff_real {n : ℕ} (hn : 1 ≤ n) :
    (ulamTotalCount n : ℝ) = 4 / 3 * (ulamCoeff n : ℝ) - 1 / 3 := by
  have h : (3 : ℝ) * (ulamTotalCount n : ℝ) + 1 = 4 * (ulamCoeff n : ℝ) := by
    exact_mod_cast three_mul_ulamTotalCount_add_one_eq_four_mul_ulamCoeff hn
  linarith

/-- Universal sharp upper bound $U(n) \le \frac{4}{3} n^2 - \frac{1}{3}$ for all $n \ge 1$. -/
theorem cast_ulamTotalCount_le_ulamSharpUpperBound {n : ℕ} (hn : 1 ≤ n) :
    (ulamTotalCount n : ℚ) ≤ ulamSharpUpperBound n := by
  rw [cast_ulamTotalCount_eq_ulamCoeff_rat hn, ulamSharpUpperBound_def]
  have hle : (ulamCoeff n : ℚ) ≤ (n : ℚ) ^ 2 := by exact_mod_cast ulamCoeff_le_sq n
  linarith

/-- Strict inequality $U(n) < \frac{4}{3} n^2 - \frac{1}{3}$ whenever $n \ge 1$ is not a power of
two. -/
theorem cast_ulamTotalCount_lt_ulamSharpUpperBound_of_not_two_pow {n : ℕ} (hn : 1 ≤ n)
    (hpow : ∀ k : ℕ, n ≠ 2 ^ k) :
    (ulamTotalCount n : ℚ) < ulamSharpUpperBound n := by
  rw [cast_ulamTotalCount_eq_ulamCoeff_rat hn, ulamSharpUpperBound_def]
  have hlt : (ulamCoeff n : ℚ) < (n : ℚ) ^ 2 := by
    exact_mod_cast ulamCoeff_lt_sq_of_not_two_pow hn hpow
  linarith

/-- At every power-of-two generation $n = 2^k$, total active cells attain the sharp upper bound
$U(2^k) = U_{\mathrm{sub}}(2^k) = \frac{4}{3} (2^k)^2 - \frac{1}{3}$. -/
theorem cast_ulamTotalCount_two_pow_eq_ulamSharpUpperBound (k : ℕ) :
    (ulamTotalCount (2 ^ k) : ℚ) = ulamSharpUpperBound (2 ^ k : ℕ) := by
  have hk : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  rw [cast_ulamTotalCount_eq_ulamCoeff_rat hk, ulamSharpUpperBound_def]
  have heq : (ulamCoeff (2 ^ k) : ℚ) = ((2 ^ k : ℕ) : ℚ) ^ 2 := by
    exact_mod_cast (ulamCoeff_eq_sq_iff hk).mpr ⟨k, rfl⟩
  rw [heq]

/-- For $n \ge 1$, the sharp upper bound $U(n) = U_{\mathrm{sub}}(n)$ is attained if and only if
$n$ is a power of two. -/
theorem cast_ulamTotalCount_eq_ulamSharpUpperBound_iff {n : ℕ} (hn : 1 ≤ n) :
    (ulamTotalCount n : ℚ) = ulamSharpUpperBound n ↔ ∃ k : ℕ, n = 2 ^ k := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · by_contra hpow
    push Not at hpow
    exact (cast_ulamTotalCount_lt_ulamSharpUpperBound_of_not_two_pow hn hpow).ne heq
  · rintro ⟨k, rfl⟩
    exact cast_ulamTotalCount_two_pow_eq_ulamSharpUpperBound k

/-! ### 2. Quadratic family $U_m(n_m)$, $k$-form $U_m(k)$, and Equations (1)–(4) -/

/-- The $m$-th quadratic counting function
$U_m(x) = \frac{a_m}{m^2} \frac{4}{3} x^2 - \frac{1}{3}$ enumerating total active cells along the
dyadic sequence $n_m = m \cdot 2^k$. -/
def ulamQuadratic (m : ℕ) (x : ℚ) : ℚ :=
  (ulamCoeff m : ℚ) / (m : ℚ) ^ 2 * (4 / 3) * x ^ 2 - 1 / 3

/-- Definitional expansion of `Papers.arxiv_1901_10565.ulamQuadratic`. -/
theorem ulamQuadratic_def (m : ℕ) (x : ℚ) :
    ulamQuadratic m x = (ulamCoeff m : ℚ) / (m : ℚ) ^ 2 * (4 / 3) * x ^ 2 - 1 / 3 := by rfl

/-- Representation of `Papers.arxiv_1901_10565.ulamQuadratic` in terms of the leading quadratic
coefficient `Papers.arxiv_1901_10565.ulamQuadLeadCoeff`. -/
theorem ulamQuadratic_eq_ulamQuadLeadCoeff (m : ℕ) (x : ℚ) :
    ulamQuadratic m x = ulamQuadLeadCoeff m * x ^ 2 - 1 / 3 := by
  rw [ulamQuadratic_def, ulamQuadLeadCoeff_def]

/-- For $m = 1$, `ulamQuadratic 1` coincides with `ulamSharpUpperBound`. -/
@[simp, grind =] theorem ulamQuadratic_one (x : ℚ) :
    ulamQuadratic 1 x = ulamSharpUpperBound x := by
  rw [ulamQuadratic_eq_ulamQuadLeadCoeff, ulamQuadLeadCoeff_one, ulamSharpUpperBound_def]

/-- Dyadic index invariance: scaling $m$ by $2^k$ leaves the quadratic function `ulamQuadratic`
unchanged. -/
@[simp, grind =] theorem ulamQuadratic_mul_two_pow (m k : ℕ) (x : ℚ) :
    ulamQuadratic (m * 2 ^ k) x = ulamQuadratic m x := by
  rw [ulamQuadratic_eq_ulamQuadLeadCoeff, ulamQuadratic_eq_ulamQuadLeadCoeff,
    ulamQuadLeadCoeff_mul_two_pow]

/-- The $k$-parameterized dyadic counting function
$U_m(k) = a_m \frac{4}{3} 2^{2k} - \frac{1}{3}$. -/
def ulamDyadicQuadratic (m k : ℕ) : ℚ :=
  (ulamCoeff m : ℚ) * (4 / 3) * (2 : ℚ) ^ (2 * k) - 1 / 3

/-- Definitional expansion of `Papers.arxiv_1901_10565.ulamDyadicQuadratic`. -/
theorem ulamDyadicQuadratic_def (m k : ℕ) :
    ulamDyadicQuadratic m k = (ulamCoeff m : ℚ) * (4 / 3) * (2 : ℚ) ^ (2 * k) - 1 / 3 := by rfl

/-- At base index $m = 1$, $U_1(k) = \frac{4}{3} 2^{2k} - \frac{1}{3}$. -/
@[simp, grind =] theorem ulamDyadicQuadratic_one (k : ℕ) :
    ulamDyadicQuadratic 1 k = 4 / 3 * (2 : ℚ) ^ (2 * k) - 1 / 3 := by
  rw [ulamDyadicQuadratic_def, ulamCoeff_one]
  ring

/-- Evaluating `ulamQuadratic m` at $n_m = m \cdot 2^k$ (`ulamDyadicSeq m k`) yields
`ulamDyadicQuadratic m k` for every $m \ge 1$. -/
theorem ulamQuadratic_ulamDyadicSeq {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    ulamQuadratic m (ulamDyadicSeq m k) = ulamDyadicQuadratic m k := by
  rw [ulamQuadratic_def, ulamDyadicQuadratic_def, ulamDyadicSeq_def]
  have hm0 : (m : ℚ) ≠ 0 := by positivity
  push_cast
  rw [mul_pow, ← pow_mul, mul_comm k 2]
  field_simp

/-- Total active cells along $n_m = m \cdot 2^k$ ($m \ge 1$) expressed via the cumulative
Hamming-weight power sum:
$U(n_m) = \frac{4}{3} \sum_{i=0}^{m 2^k - 1} 3^{\mathrm{wt}(i)} - \frac{1}{3}$. -/
theorem cast_ulamTotalCount_ulamDyadicSeq_eq_sum {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    (ulamTotalCount (ulamDyadicSeq m k) : ℚ) =
      4 / 3 * (∑ i ∈ Finset.range (m * 2 ^ k), (3 : ℚ) ^ i.popcount) - 1 / 3 := by
  rw [cast_ulamTotalCount_rat (ulamDyadicSeq_pos hm k), ulamDyadicSeq_def]

/-- Power-of-two quadratic evaluation of the Hamming-weight power sum: for $n_1 = 2^k$,
$\frac{4}{3} \sum_{i=0}^{2^k - 1} 3^{\mathrm{wt}(i)} - \frac{1}{3} = \frac{4}{3} n_1^2 -
\frac{1}{3}$. -/
theorem four_thirds_sum_two_pow_sub_one_third (k : ℕ) :
    4 / 3 * (∑ i ∈ Finset.range (2 ^ k), (3 : ℚ) ^ i.popcount) - 1 / 3 =
      4 / 3 * ((ulamDyadicSeq 1 k : ℕ) : ℚ) ^ 2 - 1 / 3 := by
  have hsum : ∑ i ∈ Finset.range (2 ^ k), (3 : ℚ) ^ i.popcount = (ulamCoeff (2 ^ k) : ℚ) := by
    rw [ulamCoeff_def]
    push_cast
    rfl
  rw [hsum, ulamCoeff_two_pow, ulamDyadicSeq_one_left]
  push_cast
  rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2 k, pow_mul]

/-- Power-of-two quadratic formula in terms of $k$:
$U(n_1) = \frac{4}{3} 2^{2k} - \frac{1}{3}$ for $n_1 = 2^k$. -/
theorem cast_ulamTotalCount_two_pow_eq_two_pow_two_mul (k : ℕ) :
    (ulamTotalCount (ulamDyadicSeq 1 k) : ℚ) = 4 / 3 * (2 : ℚ) ^ (2 * k) - 1 / 3 := by
  rw [cast_ulamTotalCount_rat (ulamDyadicSeq_pos le_rfl k), ulamDyadicSeq_one_left,
    four_thirds_sum_two_pow_sub_one_third, ulamDyadicSeq_one_left]
  push_cast
  rw [← pow_mul, mul_comm k 2]

/-- Multiplicative splitting of the dyadic Hamming-weight sum inside the rational cell-count
formula:
$\frac{4}{3} \sum_{i=0}^{m 2^k - 1} 3^{\mathrm{wt}(i)} - \frac{1}{3} =
  \left(\sum_{i=0}^{m-1} 3^{\mathrm{wt}(i)}\right) \frac{4}{3}
  \left(\sum_{i=0}^{2^k-1} 3^{\mathrm{wt}(i)}\right) - \frac{1}{3}$. -/
theorem four_thirds_sum_mul_two_pow_sub_one_third (m k : ℕ) :
    4 / 3 * (∑ i ∈ Finset.range (m * 2 ^ k), (3 : ℚ) ^ i.popcount) - 1 / 3 =
      (∑ i ∈ Finset.range m, (3 : ℚ) ^ i.popcount) * (4 / 3) *
        (∑ i ∈ Finset.range (2 ^ k), (3 : ℚ) ^ i.popcount) - 1 / 3 := by
  have hmul : ∑ i ∈ Finset.range (m * 2 ^ k), (3 : ℚ) ^ i.popcount =
      (∑ i ∈ Finset.range m, (3 : ℚ) ^ i.popcount) *
        ∑ i ∈ Finset.range (2 ^ k), (3 : ℚ) ^ i.popcount := by
    exact_mod_cast sum_pow_popcount_mul_two_pow m k
  rw [hmul]
  ring

/-- Factored dyadic cell-count formula in terms of $a_m = \sum_{i=0}^{m-1} 3^{\mathrm{wt}(i)}$:
$U(n_m) = a_m \frac{4}{3} \sum_{i=0}^{2^k - 1} 3^{\mathrm{wt}(i)} - \frac{1}{3}$ for $m \ge 1$. -/
theorem cast_ulamTotalCount_ulamDyadicSeq_eq_ulamCoeff_mul_sum {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    (ulamTotalCount (ulamDyadicSeq m k) : ℚ) =
      (ulamCoeff m : ℚ) * (4 / 3) *
        (∑ i ∈ Finset.range (2 ^ k), (3 : ℚ) ^ i.popcount) - 1 / 3 := by
  have ha : ∑ i ∈ Finset.range m, (3 : ℚ) ^ i.popcount = (ulamCoeff m : ℚ) := by
    rw [ulamCoeff_def]
    push_cast
    rfl
  rw [cast_ulamTotalCount_ulamDyadicSeq_eq_sum hm k,
    four_thirds_sum_mul_two_pow_sub_one_third, ha]

/-- Exact integer form of the dyadic quadratic enumeration theorem:
$3 U(m \cdot 2^k) + 1 = 4 a_m \cdot 2^{2k}$ for $m \ge 1$ and $k \ge 0$. -/
theorem three_mul_ulamTotalCount_ulamDyadicSeq_add_one {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    3 * ulamTotalCount (ulamDyadicSeq m k) + 1 = 4 * ulamCoeff m * 2 ^ (2 * k) := by
  rw [three_mul_ulamTotalCount_add_one_eq_four_mul_ulamCoeff (ulamDyadicSeq_pos hm k),
    ulamDyadicSeq_def, ulamCoeff_mul_two_pow, show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul, mul_assoc]

/-- Exponent-$k$ form of the dyadic quadratic enumeration theorem:
$U(n_m) = a_m \frac{4}{3} 2^{2k} - \frac{1}{3}$ in $\mathbb{Q}$ for $m \ge 1$ and $k \ge 0$. -/
theorem cast_ulamTotalCount_ulamDyadicSeq_eq_two_pow {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    (ulamTotalCount (ulamDyadicSeq m k) : ℚ) =
      (ulamCoeff m : ℚ) * (4 / 3) * (2 : ℚ) ^ (2 * k) - 1 / 3 := by
  have h : (3 : ℚ) * (ulamTotalCount (ulamDyadicSeq m k) : ℚ) + 1 =
      4 * (ulamCoeff m : ℚ) * (2 : ℚ) ^ (2 * k) := by
    exact_mod_cast three_mul_ulamTotalCount_ulamDyadicSeq_add_one hm k
  linarith

/-- Evaluation of `ulamTotalCount` along `ulamDyadicSeq m k` via `ulamQuadratic m` ($m \ge 1$). -/
theorem cast_ulamTotalCount_ulamDyadicSeq_eq_ulamQuadratic {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    (ulamTotalCount (ulamDyadicSeq m k) : ℚ) = ulamQuadratic m (ulamDyadicSeq m k) := by
  rw [cast_ulamTotalCount_ulamDyadicSeq_eq_two_pow hm k, ← ulamDyadicQuadratic_def,
    ← ulamQuadratic_ulamDyadicSeq hm k]

/-- Dyadic quadratic enumeration theorem over $\mathbb{Q}$: for every $m \ge 1$ and $k \ge 0$,
$U(n_m) = \frac{a_m}{m^2} \frac{4}{3} n_m^2 - \frac{1}{3}$, where $n_m = m \cdot 2^k$. -/
theorem cast_ulamTotalCount_ulamDyadicSeq {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    (ulamTotalCount (ulamDyadicSeq m k) : ℚ) =
      (ulamCoeff m : ℚ) / (m : ℚ) ^ 2 * (4 / 3) * (ulamDyadicSeq m k : ℚ) ^ 2 - 1 / 3 := by
  rw [cast_ulamTotalCount_ulamDyadicSeq_eq_ulamQuadratic hm k, ulamQuadratic_def]

/-- Dyadic quadratic enumeration theorem over $\mathbb{R}$: for every $m \ge 1$ and $k \ge 0$,
$U(n_m) = \frac{a_m}{m^2} \frac{4}{3} n_m^2 - \frac{1}{3}$, where $n_m = m \cdot 2^k$. -/
theorem cast_ulamTotalCount_ulamDyadicSeq_real {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    (ulamTotalCount (ulamDyadicSeq m k) : ℝ) =
      (ulamCoeff m : ℝ) / (m : ℝ) ^ 2 * (4 / 3) * (ulamDyadicSeq m k : ℝ) ^ 2 - 1 / 3 := by
  have h := congrArg (Rat.cast (K := ℝ)) (cast_ulamTotalCount_ulamDyadicSeq hm k)
  push_cast at h
  exact h

/-- Every positive generation $n \ge 1$ belongs to a unique odd-indexed dyadic branch
$n = m \cdot 2^k$ ($m$ odd) on which total active cells are given by `ulamQuadratic m n`. -/
theorem existsUnique_odd_branch_ulamQuadratic {n : ℕ} (hn : 1 ≤ n) :
    ∃! p : ℕ × ℕ, Odd p.1 ∧ ulamDyadicSeq p.1 p.2 = n ∧
      (ulamTotalCount n : ℚ) = ulamQuadratic p.1 n := by
  obtain ⟨p, ⟨hp_odd, hp_eq⟩, hp_uniq⟩ := existsUnique_odd_ulamDyadicSeq hn
  refine ⟨p, ⟨hp_odd, hp_eq, ?_⟩, fun q ⟨hq_odd, hq_eq, _⟩ ↦ hp_uniq q ⟨hq_odd, hq_eq⟩⟩
  rw [← hp_eq]
  exact cast_ulamTotalCount_ulamDyadicSeq_eq_ulamQuadratic hp_odd.pos p.2

/-! ### 3. Odd-branch closed forms ($m = 1, 3, 5, 7$), Figure 1 ($n = 14$), and Table 1 -/

/-- Exact natural-number division formula for total active cells along $n_m = m \cdot 2^k$:
$U(m \cdot 2^k) = (4 a_m \cdot 4^k - 1) / 3$ for $m \ge 1$ and $k \ge 0$. -/
theorem ulamTotalCount_ulamDyadicSeq {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    ulamTotalCount (ulamDyadicSeq m k) = (4 * ulamCoeff m * 4 ^ k - 1) / 3 := by
  have h := three_mul_ulamTotalCount_ulamDyadicSeq_add_one hm k
  rw [show 2 ^ (2 * k) = 4 ^ k by rw [pow_mul]; rfl] at h
  omega

/-- Closed-form natural-number cell count along $n_1 = 2^k$:
$U(2^k) = (4 \cdot 4^k - 1) / 3$. -/
theorem ulamTotalCount_two_pow (k : ℕ) :
    ulamTotalCount (2 ^ k) = (4 * 4 ^ k - 1) / 3 := by
  have h := ulamTotalCount_ulamDyadicSeq (m := 1) le_rfl k
  rwa [ulamDyadicSeq_one_left, ulamCoeff_one, mul_one] at h

/-- Explicit rational quadratic for $m = 3$: $U_3(x) = \frac{28}{27} x^2 - \frac{1}{3}$. -/
theorem ulamQuadratic_three (x : ℚ) : ulamQuadratic 3 x = 28 / 27 * x ^ 2 - 1 / 3 := by
  rw [ulamQuadratic_def, ulamCoeff_three]
  ring

/-- Explicit rational quadratic for $m = 5$: $U_5(x) = \frac{76}{75} x^2 - \frac{1}{3}$. -/
theorem ulamQuadratic_five (x : ℚ) : ulamQuadratic 5 x = 76 / 75 * x ^ 2 - 1 / 3 := by
  rw [ulamQuadratic_def, ulamCoeff_five]
  ring

/-- Explicit rational quadratic for $m = 7$: $U_7(x) = \frac{148}{147} x^2 - \frac{1}{3}$. -/
theorem ulamQuadratic_seven (x : ℚ) : ulamQuadratic 7 x = 148 / 147 * x ^ 2 - 1 / 3 := by
  rw [ulamQuadratic_def, ulamCoeff_seven]
  ring

/-- Closed-form natural-number cell count along the $m = 3$ branch $n_3 = 3 \cdot 2^k$:
$U(3 \cdot 2^k) = (28 \cdot 4^k - 1) / 3$. -/
theorem ulamTotalCount_three_mul_two_pow (k : ℕ) :
    ulamTotalCount (3 * 2 ^ k) = (28 * 4 ^ k - 1) / 3 := by
  have h := ulamTotalCount_ulamDyadicSeq (m := 3) (by decide) k
  rwa [ulamDyadicSeq_def, ulamCoeff_three] at h

/-- Closed-form rational quadratic along $n_3 = 3 \cdot 2^k$:
$U(3 \cdot 2^k) = \frac{28}{27} (3 \cdot 2^k)^2 - \frac{1}{3}$. -/
theorem cast_ulamTotalCount_three_mul_two_pow (k : ℕ) :
    (ulamTotalCount (3 * 2 ^ k) : ℚ) = 28 / 27 * ((3 * 2 ^ k : ℕ) : ℚ) ^ 2 - 1 / 3 := by
  have h := cast_ulamTotalCount_ulamDyadicSeq_eq_ulamQuadratic (m := 3) (by decide) k
  rwa [ulamDyadicSeq_def, ulamQuadratic_three] at h

/-- Closed-form natural-number cell count along the $m = 5$ branch $n_5 = 5 \cdot 2^k$:
$U(5 \cdot 2^k) = (76 \cdot 4^k - 1) / 3$. -/
theorem ulamTotalCount_five_mul_two_pow (k : ℕ) :
    ulamTotalCount (5 * 2 ^ k) = (76 * 4 ^ k - 1) / 3 := by
  have h := ulamTotalCount_ulamDyadicSeq (m := 5) (by decide) k
  rwa [ulamDyadicSeq_def, ulamCoeff_five] at h

/-- Closed-form rational quadratic along $n_5 = 5 \cdot 2^k$:
$U(5 \cdot 2^k) = \frac{76}{75} (5 \cdot 2^k)^2 - \frac{1}{3}$. -/
theorem cast_ulamTotalCount_five_mul_two_pow (k : ℕ) :
    (ulamTotalCount (5 * 2 ^ k) : ℚ) = 76 / 75 * ((5 * 2 ^ k : ℕ) : ℚ) ^ 2 - 1 / 3 := by
  have h := cast_ulamTotalCount_ulamDyadicSeq_eq_ulamQuadratic (m := 5) (by decide) k
  rwa [ulamDyadicSeq_def, ulamQuadratic_five] at h

/-- Closed-form natural-number cell count along the $m = 7$ branch $n_7 = 7 \cdot 2^k$:
$U(7 \cdot 2^k) = (148 \cdot 4^k - 1) / 3$. -/
theorem ulamTotalCount_seven_mul_two_pow (k : ℕ) :
    ulamTotalCount (7 * 2 ^ k) = (148 * 4 ^ k - 1) / 3 := by
  have h := ulamTotalCount_ulamDyadicSeq (m := 7) (by decide) k
  rwa [ulamDyadicSeq_def, ulamCoeff_seven] at h

/-- Closed-form rational quadratic along $n_7 = 7 \cdot 2^k$:
$U(7 \cdot 2^k) = \frac{148}{147} (7 \cdot 2^k)^2 - \frac{1}{3}$. -/
theorem cast_ulamTotalCount_seven_mul_two_pow (k : ℕ) :
    (ulamTotalCount (7 * 2 ^ k) : ℚ) = 148 / 147 * ((7 * 2 ^ k : ℕ) : ℚ) ^ 2 - 1 / 3 := by
  have h := cast_ulamTotalCount_ulamDyadicSeq_eq_ulamQuadratic (m := 7) (by decide) k
  rwa [ulamDyadicSeq_def, ulamQuadratic_seven] at h

/-- Exact total active cell count $U(14) = 197$ at generation $n = 14 = 7 \cdot 2^1$. -/
theorem ulamTotalCount_fourteen : ulamTotalCount 14 = 197 := by
  have h := ulamTotalCount_seven_mul_two_pow 1
  norm_num at h ⊢
  exact h

/-- Explicit values of $(n_1, U(n_1))$ along $n_1 = 2^k$ for $k = 0, \dots, 8$. -/
theorem table_ulamDyadicSeq_one :
    (List.range 9).map (fun k ↦ (ulamDyadicSeq 1 k, ulamTotalCount (ulamDyadicSeq 1 k))) =
      [(1, 1), (2, 5), (4, 21), (8, 85), (16, 341), (32, 1365), (64, 5461), (128, 21845),
        (256, 87381)] := by
  have hfn : (fun k ↦ (ulamDyadicSeq 1 k, ulamTotalCount (ulamDyadicSeq 1 k))) =
      fun k ↦ (2 ^ k, (4 * 4 ^ k - 1) / 3) :=
    funext fun k ↦ by rw [ulamDyadicSeq_one_left, ulamTotalCount_two_pow]
  rw [hfn]
  rfl

/-- Explicit values of $(n_3, U(n_3))$ along $n_3 = 3 \cdot 2^k$ for $k = 0, \dots, 8$. -/
theorem table_ulamDyadicSeq_three :
    (List.range 9).map (fun k ↦ (ulamDyadicSeq 3 k, ulamTotalCount (ulamDyadicSeq 3 k))) =
      [(3, 9), (6, 37), (12, 149), (24, 597), (48, 2389), (96, 9557), (192, 38229),
        (384, 152917), (768, 611669)] := by
  have hfn : (fun k ↦ (ulamDyadicSeq 3 k, ulamTotalCount (ulamDyadicSeq 3 k))) =
      fun k ↦ (3 * 2 ^ k, (28 * 4 ^ k - 1) / 3) :=
    funext fun k ↦ by rw [ulamDyadicSeq_def, ulamTotalCount_three_mul_two_pow]
  rw [hfn]
  rfl

/-- Explicit values of $(n_5, U(n_5))$ along $n_5 = 5 \cdot 2^k$ for $k = 0, \dots, 8$. -/
theorem table_ulamDyadicSeq_five :
    (List.range 9).map (fun k ↦ (ulamDyadicSeq 5 k, ulamTotalCount (ulamDyadicSeq 5 k))) =
      [(5, 25), (10, 101), (20, 405), (40, 1621), (80, 6485), (160, 25941), (320, 103765),
        (640, 415061), (1280, 1660245)] := by
  have hfn : (fun k ↦ (ulamDyadicSeq 5 k, ulamTotalCount (ulamDyadicSeq 5 k))) =
      fun k ↦ (5 * 2 ^ k, (76 * 4 ^ k - 1) / 3) :=
    funext fun k ↦ by rw [ulamDyadicSeq_def, ulamTotalCount_five_mul_two_pow]
  rw [hfn]
  rfl

/-- Explicit values of $(n_7, U(n_7))$ along $n_7 = 7 \cdot 2^k$ for $k = 0, \dots, 8$. -/
theorem table_ulamDyadicSeq_seven :
    (List.range 9).map (fun k ↦ (ulamDyadicSeq 7 k, ulamTotalCount (ulamDyadicSeq 7 k))) =
      [(7, 49), (14, 197), (28, 789), (56, 3157), (112, 12629), (224, 50517), (448, 202069),
        (896, 808277), (1792, 3233109)] := by
  have hfn : (fun k ↦ (ulamDyadicSeq 7 k, ulamTotalCount (ulamDyadicSeq 7 k))) =
      fun k ↦ (7 * 2 ^ k, (148 * 4 ^ k - 1) / 3) :=
    funext fun k ↦ by rw [ulamDyadicSeq_def, ulamTotalCount_seven_mul_two_pow]
  rw [hfn]
  rfl

end Papers.arxiv_1901_10565

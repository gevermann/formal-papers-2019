module

public import PaperLib.NumberTheory.LegendreSymbol.SarkozyConjecture
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.NumberTheory.PrimeCounting

import PaperLib.NumberTheory.SelbergDelange.PrimePowerSums
import PaperLib.NumberTheory.Sieve.PrimeModulusEquidistribution
import Papers.arxiv_1905_09134.PaleyAndDifferenceCorollaries
import Papers.arxiv_1905_09134.QuadraticResidueWindow
import Papers.arxiv_1905_09134.ShiftedPrimeDivisors

/-!
# Shakan's Almost-All Primes Result for Sárközy's Conjecture

This module proves unconditionally under standard Lean axioms that Sárközy's conjecture holds for
almost all
primes: as $x \to \infty$, the number of primes $p \le x$ for which the finset
$R(\mathbb{F}_p)$ of nonzero quadratic residues (equivalently $Z_{(p - 1) / 2} \subseteq
\mathbb{F}_p$ for odd primes $p$) admits a nontrivial additive sumset decomposition $A + B$ with
$|A|, |B| \ge 2$ is $o(\pi(\lfloor x \rfloor_+))$.

Combining the unique-sumset factorization $|A||B| = (p - 1) / 2$ from
`ZMod.card_mul_card_eq_and_injOn_add_of_add_eq_rootsOfUnity`, the Stepanov–Weil size window
$|A|, |B| \ge \sqrt{p} / (\log p)^3$ from `ZMod.exists_sarkozy_decomp_card_bounds`, and the
unconditional shifted-prime divisor count
$P(x, \sqrt{x} / (\log x)^4, \sqrt{x}) = o(\pi(\lfloor x \rfloor_+))$ from
`Nat.shiftedPrimeDivisorCount_isLittleO_primeCounting`, every large bad prime
$p \in (x / \log x, x]$ yields a divisor $d = \min(|A|, |B|)$ of $p - 1$ in the interval
$(\sqrt{x} / (\log x)^4, \sqrt{x}]$.

## Main declarations

All declarations below reside inside `namespace Papers.arxiv_1905_09134`:

- `Nat.HasSarkozySumsetDecomp`, `Nat.hasSarkozySumsetDecomp_def`,
  `Nat.hasSarkozySumsetDecomp_iff_not_sarkozyConjectureAt`,
  `Nat.hasSarkozySumsetDecomp_iff`, `Nat.hasSarkozySumsetDecomp_iff_rootsOfUnity`,
  `Nat.not_hasSarkozySumsetDecomp_of_not_prime`:
  bad-prime predicate asserting existence of a nontrivial sumset decomposition of
  `FiniteField.nonzeroSquaresFinset (ZMod p)` (equivalently $Z_{(p - 1) / 2}$ for odd $p$), and
  exact equivalence with failure of `FiniteField.SarkozyConjectureAt p`.
- `Nat.not_hasSarkozySumsetDecomp_two`, `Nat.not_hasSarkozySumsetDecomp_three`,
  `Nat.not_hasSarkozySumsetDecomp_five`, `Nat.not_hasSarkozySumsetDecomp_seven`,
  `Nat.not_hasSarkozySumsetDecomp_eleven`:
  unconditional non-badness witnesses at $p = 2, 3, 5, 7, 11$.
- `Nat.sarkozyBadPrimeCount`, `Nat.sarkozyBadPrimeCount_def`,
  `Nat.sarkozyBadPrimeCount_zero`, `Nat.sarkozyBadPrimeCount_eq_card_odd_rootsOfUnity`,
  `Nat.sarkozyConjecture_iff_not_exists_hasSarkozySumsetDecomp`,
  `Nat.sarkozyConjecture_iff_forall_sarkozyBadPrimeCount_eq_zero`,
  `Nat.sarkozyOddBadPrimeCount`, `Nat.sarkozyOddBadPrimeCount_def`,
  `Nat.sarkozyOddBadPrimeCount_zero`, `Nat.sarkozyOddBadPrimeCount_eq`:
  counting functions for primes $p \le x$ (and primes $3 < p \le x$) satisfying
  `Nat.HasSarkozySumsetDecomp`, identification with odd primes admitting a nontrivial sumset
  decomposition of $Z_{(p - 1) / 2}$, and exact equivalence between global vanishing and the open
  `FiniteField.SarkozyConjecture`.
- `Nat.sarkozyBadPrimeCount_isLittleO_primeCounting`,
  `Nat.sarkozyOddBadPrimeCount_isLittleO_primeCounting`,
  `Nat.tendsto_sarkozyBadPrimeCount_div_primeCounting_zero`:
  almost-all primes theorem stating that the count of bad primes up to $x$ is
  $o(\pi(\lfloor x \rfloor_+))$ and its density relative to $\pi(\lfloor x \rfloor_+)$ tends to $0$.

## Source correspondence

Corresponds to Brandon Hanson and Giorgis Petridis,
*Refined Estimates Concerning Sumsets Contained in the Roots of Unity* (arXiv:1905.09134v3),
`main.tex`:
- Corollary 1.4 [Shakan] (lines 206–221): `Nat.HasSarkozySumsetDecomp`,
  `Nat.sarkozyBadPrimeCount`, `Nat.sarkozyOddBadPrimeCount`,
  `Nat.sarkozyBadPrimeCount_eq_card_odd_rootsOfUnity`,
  `Nat.sarkozyBadPrimeCount_isLittleO_primeCounting`,
  `Nat.sarkozyOddBadPrimeCount_isLittleO_primeCounting`,
  `Nat.tendsto_sarkozyBadPrimeCount_div_primeCounting_zero`.
-/

public section

namespace Papers.arxiv_1905_09134

open scoped Asymptotics Pointwise

namespace Nat

/-! ### Bad-Prime Predicate, Open-Conjecture Equivalences, and Counting Functions -/

section BadPrimeCount

/-- Predicate asserting that `p` is a prime for which the finset
`FiniteField.nonzeroSquaresFinset (ZMod p)` of nonzero quadratic residues in `ZMod p` admits a
nontrivial sumset decomposition `A + B` with `2 ≤ A.card` and `2 ≤ B.card`. -/
@[expose] def HasSarkozySumsetDecomp (p : ℕ) : Prop :=
  ∃ hp : p.Prime,
    have : Fact p.Prime := ⟨hp⟩
    FiniteField.HasNontrivialSumsetDecomp (FiniteField.nonzeroSquaresFinset (ZMod p))

/-- Definitional unfolding of `Nat.HasSarkozySumsetDecomp`. -/
lemma hasSarkozySumsetDecomp_def (p : ℕ) :
    HasSarkozySumsetDecomp p =
      (∃ hp : p.Prime,
        have : Fact p.Prime := ⟨hp⟩
        FiniteField.HasNontrivialSumsetDecomp (FiniteField.nonzeroSquaresFinset (ZMod p))) :=
  rfl

/-- For any prime `p`, `Nat.HasSarkozySumsetDecomp p` holds if and only if
`FiniteField.SarkozyConjectureAt p` fails. -/
@[simp, grind =]
theorem hasSarkozySumsetDecomp_iff_not_sarkozyConjectureAt {p : ℕ} [Fact p.Prime] :
    HasSarkozySumsetDecomp p ↔ ¬ FiniteField.SarkozyConjectureAt p := by
  rw [hasSarkozySumsetDecomp_def, FiniteField.sarkozyConjectureAt_def, not_not]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨Fact.out, h⟩⟩

/-- Characterization of `Nat.HasSarkozySumsetDecomp p` at a prime `p` via `Finset` sumsets in
`ZMod p`. -/
theorem hasSarkozySumsetDecomp_iff {p : ℕ} [Fact p.Prime] :
    HasSarkozySumsetDecomp p ↔
      ∃ A B : Finset (ZMod p),
        2 ≤ A.card ∧ 2 ≤ B.card ∧ A + B = FiniteField.nonzeroSquaresFinset (ZMod p) := by
  rw [hasSarkozySumsetDecomp_iff_not_sarkozyConjectureAt, FiniteField.sarkozyConjectureAt_def,
    not_not, FiniteField.hasNontrivialSumsetDecomp_iff_finset]

/-- For every odd prime `p` (`p ≠ 2`), `Nat.HasSarkozySumsetDecomp p` holds if and only if the
multiplicative subgroup `Z_{(p - 1) / 2}` of `ZMod p` admits a nontrivial sumset decomposition. -/
theorem hasSarkozySumsetDecomp_iff_rootsOfUnity {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    HasSarkozySumsetDecomp p ↔
      ∃ A B : Finset (ZMod p),
        2 ≤ A.card ∧ 2 ≤ B.card ∧
          A + B = FiniteField.rootsOfUnityFinset (ZMod p) ((p - 1) / 2) := by
  rw [hasSarkozySumsetDecomp_iff_not_sarkozyConjectureAt,
    FiniteField.sarkozyConjectureAt_iff_rootsOfUnity hp, not_not,
    FiniteField.hasNontrivialSumsetDecomp_iff_finset]

/-- Composite integers (and `0`, `1`) do not satisfy `Nat.HasSarkozySumsetDecomp`. -/
theorem not_hasSarkozySumsetDecomp_of_not_prime {p : ℕ} (hp : ¬ p.Prime) :
    ¬ HasSarkozySumsetDecomp p :=
  fun ⟨hpr, _⟩ ↦ hp hpr

/-- Unconditional small-prime witness at `p = 2`: `nonzeroSquaresFinset (ZMod 2) = {1}` admits no
nontrivial sumset decomposition. -/
theorem not_hasSarkozySumsetDecomp_two : ¬ HasSarkozySumsetDecomp 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [hasSarkozySumsetDecomp_iff_not_sarkozyConjectureAt, not_not]
  exact FiniteField.sarkozyConjectureAt_two

/-- Unconditional small-prime witness at `p = 3`: `nonzeroSquaresFinset (ZMod 3) = {1}` admits no
nontrivial sumset decomposition. -/
theorem not_hasSarkozySumsetDecomp_three : ¬ HasSarkozySumsetDecomp 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [hasSarkozySumsetDecomp_iff_not_sarkozyConjectureAt, not_not]
  exact FiniteField.sarkozyConjectureAt_three

/-- Concrete negative witness at `p = 5`: `Z_2(ZMod 5)` admits no nontrivial sumset
decomposition. -/
theorem not_hasSarkozySumsetDecomp_five : ¬ HasSarkozySumsetDecomp 5 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  rw [hasSarkozySumsetDecomp_iff_not_sarkozyConjectureAt, not_not]
  exact FiniteField.sarkozyConjectureAt_five

/-- Concrete negative witness at `p = 7`: `Z_3(ZMod 7)` admits no nontrivial sumset
decomposition. -/
theorem not_hasSarkozySumsetDecomp_seven : ¬ HasSarkozySumsetDecomp 7 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  rw [hasSarkozySumsetDecomp_iff_not_sarkozyConjectureAt, not_not]
  exact FiniteField.sarkozyConjectureAt_seven

/-- Concrete negative witness at `p = 11`: `Z_5(ZMod 11)` admits no nontrivial sumset
decomposition. -/
theorem not_hasSarkozySumsetDecomp_eleven : ¬ HasSarkozySumsetDecomp 11 := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  rw [hasSarkozySumsetDecomp_iff_not_sarkozyConjectureAt, not_not]
  exact ZMod.sarkozyConjectureAt_eleven

/-- Number of primes `p ≤ x` satisfying `Nat.HasSarkozySumsetDecomp p`. -/
@[expose] noncomputable def sarkozyBadPrimeCount (x : ℝ) : ℕ := by
  classical exact ((Nat.primesLE ⌊x⌋₊).filter HasSarkozySumsetDecomp).card

/-- Definitional characterization of `Nat.sarkozyBadPrimeCount`. -/
lemma sarkozyBadPrimeCount_def (x : ℝ) [DecidablePred HasSarkozySumsetDecomp] :
    sarkozyBadPrimeCount x = ((Nat.primesLE ⌊x⌋₊).filter HasSarkozySumsetDecomp).card := by
  classical
  simp only [sarkozyBadPrimeCount]
  congr 1
  ext p
  simp

/-- At cutoff `x = 0`, `Nat.sarkozyBadPrimeCount` vanishes. -/
@[simp, grind =]
theorem sarkozyBadPrimeCount_zero : sarkozyBadPrimeCount 0 = 0 := by
  classical
  simp [sarkozyBadPrimeCount_def]

/-- Exact identification with odd primes `2 < p ≤ x` for which the multiplicative subgroup
`Z_{(p - 1) / 2}` in `ZMod p` admits a nontrivial sumset decomposition. -/
theorem sarkozyBadPrimeCount_eq_card_odd_rootsOfUnity (x : ℝ)
    [DecidablePred fun p : ℕ ↦
      2 < p ∧ ∃ hp : Nat.Prime p,
        have : Fact (Nat.Prime p) := ⟨hp⟩
        FiniteField.HasNontrivialSumsetDecomp
          (FiniteField.rootsOfUnityFinset (ZMod p) ((p - 1) / 2))] :
    sarkozyBadPrimeCount x =
      ((Nat.primesLE ⌊x⌋₊).filter fun p : ℕ ↦
        2 < p ∧ ∃ hp : Nat.Prime p,
          have : Fact (Nat.Prime p) := ⟨hp⟩
          FiniteField.HasNontrivialSumsetDecomp
            (FiniteField.rootsOfUnityFinset (ZMod p) ((p - 1) / 2))).card := by
  classical
  rw [sarkozyBadPrimeCount_def]
  congr 1
  ext p
  simp only [Finset.mem_filter, Nat.mem_primesLE]
  refine ⟨fun ⟨⟨hpx, hpr⟩, hbad⟩ ↦ ⟨⟨hpx, hpr⟩, ?_, hpr, ?_⟩,
    fun ⟨⟨hpx, hpr⟩, hp2, _, hdecomp⟩ ↦ ⟨⟨hpx, hpr⟩, ?_⟩⟩
  · have := hpr.two_le
    by_contra hle
    have hp2 : p = 2 := by omega
    subst hp2
    exact not_hasSarkozySumsetDecomp_two hbad
  · have hp_ne_two : p ≠ 2 := fun h2 ↦ not_hasSarkozySumsetDecomp_two (h2 ▸ hbad)
    have : Fact (Nat.Prime p) := ⟨hpr⟩
    rw [FiniteField.hasNontrivialSumsetDecomp_iff_finset]
    exact (hasSarkozySumsetDecomp_iff_rootsOfUnity hp_ne_two).mp hbad
  · have : Fact (Nat.Prime p) := ⟨hpr⟩
    rw [hasSarkozySumsetDecomp_iff_rootsOfUnity (by omega)]
    rwa [← FiniteField.hasNontrivialSumsetDecomp_iff_finset]

/-- Sárközy's open conjecture holds globally if and only if no natural number satisfies
`Nat.HasSarkozySumsetDecomp`. -/
theorem sarkozyConjecture_iff_not_exists_hasSarkozySumsetDecomp :
    FiniteField.SarkozyConjecture ↔ ¬ ∃ p : ℕ, HasSarkozySumsetDecomp p := by
  rw [FiniteField.sarkozyConjecture_def]
  constructor
  · rintro h ⟨p, hp, hdecomp⟩
    have : Fact (Nat.Prime p) := ⟨hp⟩
    have hp2 : p ≠ 2 := fun h2 ↦ not_hasSarkozySumsetDecomp_two (h2 ▸ ⟨hp, hdecomp⟩)
    have hp3 : p ≠ 3 := fun h3 ↦ not_hasSarkozySumsetDecomp_three (h3 ▸ ⟨hp, hdecomp⟩)
    have hp_gt : 3 < p := by have := hp.two_le; omega
    exact h p hp_gt hdecomp
  · intro hno p _ _
    by_contra hnot
    exact hno ⟨p, hasSarkozySumsetDecomp_iff_not_sarkozyConjectureAt.mpr hnot⟩

/-- Sárközy's open conjecture holds globally if and only if `Nat.sarkozyBadPrimeCount x = 0` for
every real cutoff `x`. -/
theorem sarkozyConjecture_iff_forall_sarkozyBadPrimeCount_eq_zero :
    FiniteField.SarkozyConjecture ↔ ∀ x : ℝ, sarkozyBadPrimeCount x = 0 := by
  classical
  rw [sarkozyConjecture_iff_not_exists_hasSarkozySumsetDecomp]
  constructor
  · intro hno x
    rw [sarkozyBadPrimeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun p _ hbad ↦ hno ⟨p, hbad⟩
  · intro hall ⟨p, hbad⟩
    have hp : p.Prime := hbad.1
    have h0 := hall (p : ℝ)
    rw [sarkozyBadPrimeCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at h0
    refine h0 p (Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨?_, hp⟩, hbad⟩)
    exact (Nat.le_floor_iff (Nat.cast_nonneg p)).mpr le_rfl

/-- Number of primes `3 < p ≤ x` satisfying `Nat.HasSarkozySumsetDecomp p`. -/
@[expose] noncomputable def sarkozyOddBadPrimeCount (x : ℝ) : ℕ := by
  classical exact ((Nat.primesLE ⌊x⌋₊).filter fun p ↦ 3 < p ∧ HasSarkozySumsetDecomp p).card

/-- Definitional characterization of `Nat.sarkozyOddBadPrimeCount`. -/
lemma sarkozyOddBadPrimeCount_def (x : ℝ)
    [DecidablePred fun p ↦ 3 < p ∧ HasSarkozySumsetDecomp p] :
    sarkozyOddBadPrimeCount x =
      ((Nat.primesLE ⌊x⌋₊).filter fun p ↦ 3 < p ∧ HasSarkozySumsetDecomp p).card := by
  classical
  simp only [sarkozyOddBadPrimeCount]
  congr 1
  ext p
  simp

/-- At cutoff `x = 0`, `Nat.sarkozyOddBadPrimeCount` vanishes. -/
@[simp, grind =]
theorem sarkozyOddBadPrimeCount_zero : sarkozyOddBadPrimeCount 0 = 0 := by
  classical
  simp [sarkozyOddBadPrimeCount_def]

/-- Since `p = 2` and `p = 3` unconditionally satisfy Sárközy's conjecture,
`Nat.sarkozyOddBadPrimeCount x` equals `Nat.sarkozyBadPrimeCount x` for every `x : ℝ`. -/
theorem sarkozyOddBadPrimeCount_eq (x : ℝ) :
    sarkozyOddBadPrimeCount x = sarkozyBadPrimeCount x := by
  classical
  rw [sarkozyOddBadPrimeCount_def, sarkozyBadPrimeCount_def]
  congr 1
  ext p
  simp only [Finset.mem_filter, Nat.mem_primesLE]
  refine ⟨fun ⟨hpr, _, hbad⟩ ↦ ⟨hpr, hbad⟩, fun ⟨hpr, hbad⟩ ↦ ⟨hpr, ?_, hbad⟩⟩
  have hp2 : p ≠ 2 := fun h2 ↦ not_hasSarkozySumsetDecomp_two (h2 ▸ hbad)
  have hp3 : p ≠ 3 := fun h3 ↦ not_hasSarkozySumsetDecomp_three (h3 ▸ hbad)
  have := hpr.2.two_le
  omega

end BadPrimeCount

/-! ### Almost-All Primes Asymptotics -/

section AlmostAllPrimes

private lemma log_div_log_ge_half_log {x : ℝ} (hx : Real.exp 4 ≤ x) :
    4 ≤ Real.log x ∧ 4 ≤ x / Real.log x ∧ Real.log x / 2 ≤ Real.log (x / Real.log x) := by
  have hx_pos : 0 < x := (Real.exp_pos 4).trans_le hx
  have hL4 : 4 ≤ Real.log x := (Real.le_log_iff_exp_le hx_pos).mpr hx
  have hL_pos : 0 < Real.log x := by linarith
  have hlog2 : Real.log 2 < 1 := by
    have h2_lt_exp : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr h2_lt_exp
  have hlogL_le : Real.log (Real.log x) ≤ Real.log x / 2 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < Real.log x / 2 by linarith)
    rw [Real.log_div hL_pos.ne' two_ne_zero] at h
    linarith
  have hlog_div : Real.log x / 2 ≤ Real.log (x / Real.log x) := by
    rw [Real.log_div hx_pos.ne' hL_pos.ne']
    linarith
  have h4_le_div : 4 ≤ x / Real.log x := by
    have h2_le_exp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h4_le_exp2 : (4 : ℝ) ≤ Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith
    have hexp2_le : Real.exp 2 ≤ x / Real.log x :=
      (Real.le_log_iff_exp_le (_root_.div_pos hx_pos hL_pos)).mp (by linarith)
    exact h4_le_exp2.trans hexp2_le
  exact ⟨hL4, h4_le_div, hlog_div⟩

private lemma one_le_tauInterval_of_hasSarkozySumsetDecomp {P₀ : ℕ}
    (hP₀ : ∀ (p : ℕ) [Fact p.Prime], P₀ ≤ p →
      ∀ (A B : Finset (ZMod p)), 2 ≤ A.card → 2 ≤ B.card →
        (∀ z : ZMod p, (∃ a ∈ A, ∃ b ∈ B, a + b = z) ↔ z ≠ 0 ∧ IsSquare z) →
        Real.sqrt p / (Real.log p) ^ 3 ≤ (A.card : ℝ) ∧
          (A.card : ℝ) ≤ Real.sqrt p * (Real.log p) ^ 3 ∧
        Real.sqrt p / (Real.log p) ^ 3 ≤ (B.card : ℝ) ∧
          (B.card : ℝ) ≤ Real.sqrt p * (Real.log p) ^ 3)
    {x : ℝ} (hx : Real.exp 4 ≤ x) {p : ℕ} (hp_prime : p.Prime)
    (hp_ge : max P₀ 3 ≤ p) (hxp : x / Real.log x < (p : ℝ)) (hpx : (p : ℝ) ≤ x)
    (hdecomp : HasSarkozySumsetDecomp p) :
    1 ≤ Nat.tauInterval (p - 1) (Real.sqrt x / (Real.log x) ^ (4 : ℝ)) (Real.sqrt x) := by
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp3 : 3 ≤ p := (le_max_right P₀ 3).trans hp_ge
  obtain ⟨A, B, hA2, hB2, hAB⟩ := (hasSarkozySumsetDecomp_iff_rootsOfUnity (by omega)).mp hdecomp
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp_prime.odd_of_ne_two (by omega))
  have hd_dvd : (p - 1) / 2 ∣ p - 1 := ⟨2, by omega⟩
  have hd_lt : (p - 1) / 2 < p - 1 := by omega
  have hprod : A.card * B.card = (p - 1) / 2 :=
    (ZMod.card_mul_card_eq_and_injOn_add_of_add_eq_rootsOfUnity hd_dvd hd_lt hAB).1
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    omega
  have hAB_sq : ∀ z : ZMod p, (∃ a ∈ A, ∃ b ∈ B, a + b = z) ↔ z ≠ 0 ∧ IsSquare z := fun z ↦ by
    rw [← Finset.mem_add, hAB]
    simpa only [ZMod.card] using
      FiniteField.mem_rootsOfUnityFinset_half_iff_isSquare (F := ZMod p) hchar (z := z)
  obtain ⟨hA_lo, _, hB_lo, _⟩ := hP₀ p ((le_max_left P₀ 3).trans hp_ge) A B hA2 hB2 hAB_sq
  set d : ℕ := min A.card B.card
  have hd_dvd_p1 : d ∣ p - 1 := by
    have hd_dvd_prod : d ∣ A.card * B.card := by
      rcases le_total A.card B.card with hle | hle
      · rw [show d = A.card from min_eq_left hle]
        exact dvd_mul_right _ _
      · rw [show d = B.card from min_eq_right hle]
        exact dvd_mul_left _ _
    exact (hprod ▸ hd_dvd_prod).trans hd_dvd
  have hd_sq_le : d ^ 2 ≤ p := by
    have h1 : d * d ≤ A.card * B.card := Nat.mul_le_mul (min_le_left _ _) (min_le_right _ _)
    rw [sq]
    omega
  have hd_le_sqrt : (d : ℝ) ≤ Real.sqrt x := by
    refine Real.le_sqrt_of_sq_le ?_
    exact (show (d : ℝ) ^ 2 ≤ (p : ℝ) by exact_mod_cast hd_sq_le).trans hpx
  have hlo_p : Real.sqrt (p : ℝ) / (Real.log (p : ℝ)) ^ 3 ≤ (d : ℝ) := by
    rcases le_total A.card B.card with hle | hle
    · rwa [show d = A.card from min_eq_left hle]
    · rwa [show d = B.card from min_eq_right hle]
  have hx_pos : 0 < x := (Real.exp_pos 4).trans_le hx
  have hL4 : 4 ≤ Real.log x := (Real.le_log_iff_exp_le hx_pos).mpr hx
  have hL_pos : 0 < Real.log x := by linarith
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  have hlogp_le : Real.log (p : ℝ) ≤ Real.log x := Real.log_le_log (by linarith) hpx
  have hsqrt_log_le : Real.sqrt (Real.log x) ≤ Real.log x :=
    Real.sqrt_le_iff.mpr ⟨hL_pos.le, by nlinarith⟩
  have hsqrt_div_lt : Real.sqrt x / Real.sqrt (Real.log x) < Real.sqrt (p : ℝ) := by
    rw [← Real.sqrt_div hx_pos.le (Real.log x)]
    exact Real.sqrt_lt_sqrt (div_nonneg hx_pos.le hL_pos.le) hxp
  have hlt : Real.sqrt x / (Real.log x) ^ (4 : ℝ) < Real.sqrt (p : ℝ) / (Real.log (p : ℝ)) ^ 3 :=
    calc Real.sqrt x / (Real.log x) ^ (4 : ℝ)
        = Real.sqrt x / (Real.log x * (Real.log x) ^ 3) := by
          rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          ring
      _ ≤ Real.sqrt x / (Real.sqrt (Real.log x) * (Real.log x) ^ 3) :=
          div_le_div_of_nonneg_left (Real.sqrt_nonneg x)
            (mul_pos (Real.sqrt_pos.mpr hL_pos) (pow_pos hL_pos 3))
            (mul_le_mul_of_nonneg_right hsqrt_log_le (pow_nonneg hL_pos.le 3))
      _ = (Real.sqrt x / Real.sqrt (Real.log x)) / (Real.log x) ^ 3 := by rw [div_div]
      _ < Real.sqrt (p : ℝ) / (Real.log x) ^ 3 :=
          div_lt_div_of_pos_right hsqrt_div_lt (pow_pos hL_pos 3)
      _ ≤ Real.sqrt (p : ℝ) / (Real.log (p : ℝ)) ^ 3 :=
          div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (pow_pos hlogp_pos 3)
            (pow_le_pow_left₀ hlogp_pos.le hlogp_le 3)
  rw [Nat.one_le_tauInterval_iff]
  exact ⟨d, Nat.mem_divisors.mpr ⟨hd_dvd_p1, by omega⟩, hlt.trans_le hlo_p, hd_le_sqrt⟩

private lemma sarkozyBadPrimeCount_le_three_terms {P₀ : ℕ}
    (hP₀ : ∀ (p : ℕ) [Fact p.Prime], P₀ ≤ p →
      ∀ (A B : Finset (ZMod p)), 2 ≤ A.card → 2 ≤ B.card →
        (∀ z : ZMod p, (∃ a ∈ A, ∃ b ∈ B, a + b = z) ↔ z ≠ 0 ∧ IsSquare z) →
        Real.sqrt p / (Real.log p) ^ 3 ≤ (A.card : ℝ) ∧
          (A.card : ℝ) ≤ Real.sqrt p * (Real.log p) ^ 3 ∧
        Real.sqrt p / (Real.log p) ^ 3 ≤ (B.card : ℝ) ∧
          (B.card : ℝ) ≤ Real.sqrt p * (Real.log p) ^ 3)
    {x : ℝ} (hx : Real.exp 4 ≤ x) :
    (sarkozyBadPrimeCount x : ℝ) ≤
      (max P₀ 3 : ℝ) + (Nat.primeCounting ⌊x / Real.log x⌋₊ : ℝ) +
        (Nat.shiftedPrimeDivisorCount x (Real.sqrt x / (Real.log x) ^ (4 : ℝ))
          (Real.sqrt x) : ℝ) := by
  classical
  have hx_pos : 0 < x := (Real.exp_pos 4).trans_le hx
  set P₁ : ℕ := max P₀ 3
  set y : ℝ := Real.sqrt x / (Real.log x) ^ (4 : ℝ)
  set z : ℝ := Real.sqrt x
  have hsub : (Nat.primesLE ⌊x⌋₊).filter HasSarkozySumsetDecomp ⊆
      Finset.range P₁ ∪ Nat.primesLE ⌊x / Real.log x⌋₊ ∪
        ((Nat.primesLE ⌊x⌋₊).filter fun p ↦ 1 ≤ Nat.tauInterval (p - 1) y z) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp_pr, hdecomp⟩
    rcases Nat.mem_primesLE.mp hp_pr with ⟨hpx_fl, hprime⟩
    by_cases hlt1 : p < P₁
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_range.mpr hlt1))
    · by_cases hle2 : p ≤ ⌊x / Real.log x⌋₊
      · exact Finset.mem_union_left _
          (Finset.mem_union_right _ (Nat.mem_primesLE.mpr ⟨hle2, hprime⟩))
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp_pr, ?_⟩)
        have hxp : x / Real.log x < (p : ℝ) :=
          (Nat.lt_floor_add_one (x / Real.log x)).trans_le
            (by exact_mod_cast (by omega : ⌊x / Real.log x⌋₊ + 1 ≤ p))
        have hpx : (p : ℝ) ≤ x := (Nat.cast_le.mpr hpx_fl).trans (Nat.floor_le hx_pos.le)
        exact one_le_tauInterval_of_hasSarkozySumsetDecomp hP₀ hx hprime (by omega) hxp hpx hdecomp
  have hcard : sarkozyBadPrimeCount x ≤
      P₁ + Nat.primeCounting ⌊x / Real.log x⌋₊ + Nat.shiftedPrimeDivisorCount x y z := by
    rw [sarkozyBadPrimeCount_def, Nat.shiftedPrimeDivisorCount_def]
    calc ((Nat.primesLE ⌊x⌋₊).filter HasSarkozySumsetDecomp).card
        ≤ (Finset.range P₁ ∪ Nat.primesLE ⌊x / Real.log x⌋₊ ∪
            ((Nat.primesLE ⌊x⌋₊).filter fun p ↦ 1 ≤ Nat.tauInterval (p - 1) y z)).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.range P₁ ∪ Nat.primesLE ⌊x / Real.log x⌋₊).card +
            ((Nat.primesLE ⌊x⌋₊).filter fun p ↦ 1 ≤ Nat.tauInterval (p - 1) y z).card :=
          Finset.card_union_le _ _
      _ ≤ (Finset.range P₁).card + (Nat.primesLE ⌊x / Real.log x⌋₊).card +
            ((Nat.primesLE ⌊x⌋₊).filter fun p ↦ 1 ≤ Nat.tauInterval (p - 1) y z).card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ = P₁ + Nat.primeCounting ⌊x / Real.log x⌋₊ +
            ((Nat.primesLE ⌊x⌋₊).filter fun p ↦ 1 ≤ Nat.tauInterval (p - 1) y z).card := by
          rw [Finset.card_range, Nat.primesLE_card_eq_primeCounting]
  exact_mod_cast hcard

private lemma const_isLittleO_div_log (C : ℝ) :
    (fun _ : ℝ ↦ C) =o[Filter.atTop] (fun x : ℝ ↦ x / Real.log x) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Filter.eventually_ge_atTop (max (Real.exp 1) ((2 * |C| / c) ^ 2))] with x hx
  have hx_exp : Real.exp 1 ≤ x := (le_max_left _ _).trans hx
  have hx_pos : 0 < x := (Real.exp_pos 1).trans_le hx_exp
  have hL_ge1 : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx_pos).mpr hx_exp
  have hL_pos : 0 < Real.log x := by linarith
  have hlog_le : Real.log x ≤ 2 * Real.sqrt x := by
    have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx_pos)
    rw [Real.log_sqrt hx_pos.le] at h
    linarith
  have hC_le : 2 * |C| / c ≤ Real.sqrt x :=
    Real.le_sqrt_of_sq_le ((le_max_right _ _).trans hx)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (div_nonneg hx_pos.le hL_pos.le),
    mul_div_assoc', le_div_iff₀ hL_pos]
  calc |C| * Real.log x
      ≤ |C| * (2 * Real.sqrt x) := mul_le_mul_of_nonneg_left hlog_le (abs_nonneg C)
    _ = c * ((2 * |C| / c) * Real.sqrt x) := by field_simp [hc.ne']
    _ ≤ c * (Real.sqrt x * Real.sqrt x) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC_le (Real.sqrt_nonneg x)) hc.le
    _ = c * x := by rw [Real.mul_self_sqrt hx_pos.le]

private lemma primeCounting_div_log_isLittleO_div_log :
    (fun x : ℝ ↦ (Nat.primeCounting ⌊x / Real.log x⌋₊ : ℝ)) =o[Filter.atTop]
      (fun x : ℝ ↦ x / Real.log x) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Filter.eventually_ge_atTop (max (Real.exp 4) (Real.exp (16 / c)))] with x hx
  have hx4 : Real.exp 4 ≤ x := (le_max_left _ _).trans hx
  have hx_pos : 0 < x := (Real.exp_pos 4).trans_le hx4
  obtain ⟨hL4, h4_div, hlog_div⟩ := log_div_log_ge_half_log hx4
  have hL_pos : 0 < Real.log x := by linarith
  have h16_le : 16 / c ≤ Real.log x :=
    (Real.le_log_iff_exp_le hx_pos).mpr ((le_max_right _ _).trans hx)
  have h16_div : 16 / Real.log x ≤ c := by
    rw [div_le_iff₀ hL_pos]
    have hmul := (div_le_iff₀ hc).mp h16_le
    linarith
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (div_nonneg hx_pos.le hL_pos.le)]
  calc (Nat.primeCounting ⌊x / Real.log x⌋₊ : ℝ)
      ≤ 8 * (x / Real.log x) / Real.log (x / Real.log x) :=
        Nat.primeCounting_floor_le_mul_div_log h4_div
    _ ≤ 8 * (x / Real.log x) / (Real.log x / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by linarith) hlog_div
    _ = (16 / Real.log x) * (x / Real.log x) := by
        field_simp [hL_pos.ne']
        ring
    _ ≤ c * (x / Real.log x) :=
        mul_le_mul_of_nonneg_right h16_div (div_nonneg hx_pos.le hL_pos.le)

/-- **Almost-all primes theorem for Sárközy's conjecture (Shakan)**: as `x → ∞`, the number of
primes `p ≤ x` for which `nonzeroSquaresFinset (ZMod p)` (equivalently `Z_{(p - 1) / 2}` for odd
`p`) admits a nontrivial additive sumset decomposition is `o(π(⌊x⌋₊))`. -/
theorem sarkozyBadPrimeCount_isLittleO_primeCounting :
    (fun x : ℝ ↦ (sarkozyBadPrimeCount x : ℝ)) =o[Filter.atTop]
      (fun x : ℝ ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ)) := by
  obtain ⟨P₀, hP₀⟩ := ZMod.exists_sarkozy_decomp_card_bounds
  have h1 : (fun _ : ℝ ↦ (max P₀ 3 : ℝ)) =o[Filter.atTop]
      (fun x : ℝ ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ)) :=
    (const_isLittleO_div_log (max P₀ 3 : ℝ)).trans_isEquivalent
      ArithmeticFunction.primeCounting_floor_isEquivalent_div_log.symm
  have h2 : (fun x : ℝ ↦ (Nat.primeCounting ⌊x / Real.log x⌋₊ : ℝ)) =o[Filter.atTop]
      (fun x : ℝ ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ)) :=
    primeCounting_div_log_isLittleO_div_log.trans_isEquivalent
      ArithmeticFunction.primeCounting_floor_isEquivalent_div_log.symm
  have h3 := Nat.shiftedPrimeDivisorCount_isLittleO_primeCounting 4
  have hrhs : (fun x : ℝ ↦
      (max P₀ 3 : ℝ) + (Nat.primeCounting ⌊x / Real.log x⌋₊ : ℝ) +
        (Nat.shiftedPrimeDivisorCount x (Real.sqrt x / (Real.log x) ^ (4 : ℝ))
          (Real.sqrt x) : ℝ)) =o[Filter.atTop]
      (fun x : ℝ ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ)) :=
    (h1.add h2).add h3
  have hbigO : (fun x : ℝ ↦ (sarkozyBadPrimeCount x : ℝ)) =O[Filter.atTop]
      (fun x : ℝ ↦
        (max P₀ 3 : ℝ) + (Nat.primeCounting ⌊x / Real.log x⌋₊ : ℝ) +
          (Nat.shiftedPrimeDivisorCount x (Real.sqrt x / (Real.log x) ^ (4 : ℝ))
            (Real.sqrt x) : ℝ)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop (Real.exp 4)] with x hx
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity), one_mul]
    exact sarkozyBadPrimeCount_le_three_terms hP₀ hx
  exact hbigO.trans_isLittleO hrhs

/-- As `x → ∞`, the number of primes `3 < p ≤ x` for which `Z_{(p - 1) / 2}` in `ZMod p` admits a
nontrivial additive sumset decomposition is `o(π(⌊x⌋₊))`. -/
theorem sarkozyOddBadPrimeCount_isLittleO_primeCounting :
    (fun x : ℝ ↦ (sarkozyOddBadPrimeCount x : ℝ)) =o[Filter.atTop]
      (fun x : ℝ ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ)) := by
  simp_rw [sarkozyOddBadPrimeCount_eq]
  exact sarkozyBadPrimeCount_isLittleO_primeCounting

/-- The relative density of bad primes up to `x` among all primes up to `x` tends to `0` as
`x → ∞`. -/
theorem tendsto_sarkozyBadPrimeCount_div_primeCounting_zero :
    Filter.Tendsto (fun x : ℝ ↦ (sarkozyBadPrimeCount x : ℝ) / (Nat.primeCounting ⌊x⌋₊ : ℝ))
      Filter.atTop (nhds 0) :=
  sarkozyBadPrimeCount_isLittleO_primeCounting.tendsto_div_nhds_zero

end AlmostAllPrimes

end Nat

end Papers.arxiv_1905_09134

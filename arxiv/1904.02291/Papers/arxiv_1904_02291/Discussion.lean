module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rohit Agrawal, "Finite-Sample Concentration
   of the Multinomial in Relative Entropy", arXiv:1904.02291 (v4),
   https://arxiv.org/abs/1904.02291, DOI: https://doi.org/10.1109/TIT.2020.2996134. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1904_02291.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_1904_02291.BinomialBound
import Papers.arxiv_1904_02291.MultinomialReduction

/-!
# Discussion: MGF Bounds, Conjectural Improvements, and Tail Bound Comparisons

Formalization of Section IV and Remark 3 (following Proposition II.3) of Rohit Agrawal,
*Finite-Sample Concentration of the Multinomial in Relative Entropy* (`arXiv:1904.02291v4`,
under standard Lean axioms):

1. **Hoeffding weaker bound remark** (Remark 3, following Proposition II.3):
   $f(x) = \frac{2^x}{1 - x}$ is a sample-independent MGF bound for the binomial KL divergence.
2. **Counterexample to the asymptotic bound** (Section IV.A):
   $f(x) = (1 - x)^{-1/2}$ is *not* a sample-independent MGF bound for the binomial KL divergence,
   violated already at $(n, p, x) = (2, 1/2, 1/2)$ where the MGF equals $3/2 > \sqrt{2}$.
3. **Bracket inequality** (Remark 5, following Conjecture IV.1):
   $\frac{1}{\sqrt{1 - x}} \le \frac{2}{\sqrt{1 - x}} - 1 \le \frac{1}{1 - x}$ for all
   $x \in [0, 1)$.
4. **Conditional proof of `BetterBinaryMGFConjecture` from `HalfChiSquaredBinomialConjecture`**
   (Section IV.A):
   Decomposing $D_{\mathrm{bin}}(p \Vert q) = D_>(p \Vert q) + D_>(1 - p \Vert 1 - q)$ shows
   that `HalfChiSquaredBinomialConjecture` (Conjecture IV.2) implies
   `BetterBinaryMGFConjecture` (Conjecture IV.1), yielding the conjectured multinomial MGF bound
   $(2 / \sqrt{1 - t/n} - 1)^{k - 1}$.
5. **Tail bound comparisons** (Section IV.C):
   Exact characterization (Eq. (IV.2)) of the regime of $\varepsilon > (k - 1)/n$ where
   the finite-sample tail bound improves on the method of types bound, non-emptiness of this
   interval whenever $n \ge k \ge 2$ via $e^{k - 1} < \binom{n + k - 1}{k - 1}$, and comparison
   against the interpretable bound of Mardia et al.

## Source correspondence

* Agrawal (`arXiv:1904.02291v4`):
  * Remark 3 (following Proposition II.3):
    `isSampleIndepBinomialKLMGFBound_two_rpow_div_one_sub`.
  * Section IV.A counterexample: `mgf_empiricalKLDiv_two_half_one`,
    `one_div_sqrt_one_sub_half_lt_mgf`, `not_isSampleIndepBinomialKLMGFBound_inv_sqrt`.
  * Remark 5 (following Conjecture IV.1):
    `inv_sqrt_le_two_div_sqrt_sub_one`, `two_div_sqrt_sub_one_le_inv_one_sub`.
  * Proof of Conjecture IV.1 given Conjecture IV.2 (Section IV.A):
    `binaryKLDiv_eq_add_oneSidedBinaryKLDiv`, `exp_mul_binaryKLDiv_eq_add_sub_one`,
    `mgf_oneSidedBinaryKLDiv_one_sub_eq`,
    `betterBinaryMGFConjecture_of_halfChiSquaredBinomialConjecture`,
    `mgf_empiricalKLDiv_le_of_betterBinaryMGFConjecture`,
    `mgf_empiricalKLDiv_le_of_halfChiSquaredBinomialConjecture`.
  * Section IV.C (Eq. (IV.2) and Mardia et al. comparison):
    `tailBound_lt_methodOfTypesBound_iff`, `exp_pow_lt_choose_of_le`,
    `tailBound_lt_mardiaBound_of_lt`.
-/

public section

open Convexity InformationTheory MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_1904_02291

/-! ### Hoeffding weaker bound remark (Remark 3) -/

section HoeffdingRemark

/-- Monotonicity of `IsSampleIndepBinomialKLMGFBound` under pointwise dominance on `[0, 1)`. -/
private theorem isSampleIndepBinomialKLMGFBound_of_le {f g : ℝ → ℝ}
    (hf : IsSampleIndepBinomialKLMGFBound f)
    (hfg : ∀ {x : ℝ}, 0 ≤ x → x < 1 → f x ≤ g x) :
    IsSampleIndepBinomialKLMGFBound g := by
  rw [isSampleIndepBinomialKLMGFBound_def] at hf ⊢
  intro n hn t ht0 htn p hp0 hp1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  exact le_trans (hf n hn t ht0 htn p hp0 hp1)
    (hfg (div_nonneg ht0 hn_pos.le) ((div_lt_one hn_pos).mpr htn))

/-- Remark 3 (following Proposition II.3): the weaker function
$f(x) = \frac{2^x}{1 - x}$ is a sample-independent MGF bound for the binomial KL divergence. -/
theorem isSampleIndepBinomialKLMGFBound_two_rpow_div_one_sub :
    IsSampleIndepBinomialKLMGFBound (fun x ↦ (2 : ℝ) ^ x / (1 - x)) := by
  refine isSampleIndepBinomialKLMGFBound_of_le isSampleIndepBinomialKLMGFBound_inv_one_sub ?_
  intro x hx0 hx1
  have h1x_pos : 0 < 1 - x := sub_pos.mpr hx1
  have hone_le : (1 : ℝ) ≤ (2 : ℝ) ^ x := Real.one_le_rpow (by norm_num) hx0
  exact div_le_div_of_nonneg_right hone_le h1x_pos.le

end HoeffdingRemark

/-! ### Counterexample to the asymptotic bound $(1 - x)^{-1/2}$ (Section IV.A) -/

section AsymptoticCounterexample

/-- Explicit MGF evaluation at $(n, p, t) = (2, 1/2, 1)$ (Section IV.A):
$\mathbb{E}[\exp(1 \cdot V_{2, 2, (1/2, 1/2)})] = 3 / 2$. -/
theorem mgf_empiricalKLDiv_two_half_one :
    mgf (empiricalKLDiv 2 (binomialSimplex (1 / 2)))
      (multinomialMeasure 2 (binomialSimplex (1 / 2))) 1 = 3 / 2 := by
  rw [mgf_empiricalKLDiv_binomialSimplex_eq_sum (by decide : 1 ≤ 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) 1]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add]
  have h0 : binaryKLDiv (((0 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) (1 / 2) = Real.log 2 := by
    rw [Nat.cast_zero, zero_div, binaryKLDiv_zero_left]
    have hsub : (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ := by norm_num
    rw [hsub, Real.log_inv, neg_neg]
  have h1 : binaryKLDiv (((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) (1 / 2) = 0 := by
    have hdiv : ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
    rw [hdiv]
    exact binaryKLDiv_self (1 / 2)
  have h2 : binaryKLDiv (((2 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) (1 / 2) = Real.log 2 := by
    have hdiv : ((2 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = 1 := by norm_num
    rw [hdiv, binaryKLDiv_one_left]
    have hinv : (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
    rw [hinv, Real.log_inv, neg_neg]
  rw [h0, h1, h2, one_mul, mul_zero, Real.exp_zero, Real.exp_log (by norm_num)]
  norm_num

/-- At $(n, p, x) = (2, 1/2, 1/2)$, the asymptotic bound $(1 - 1/2)^{-1/2} = \sqrt{2}$ is strictly
smaller than the true MGF $3 / 2$ (Section IV.A). -/
theorem one_div_sqrt_one_sub_half_lt_mgf :
    1 / Real.sqrt (1 - 1 / 2) <
      mgf (empiricalKLDiv 2 (binomialSimplex (1 / 2)))
        (multinomialMeasure 2 (binomialSimplex (1 / 2))) 1 := by
  rw [mgf_empiricalKLDiv_two_half_one]
  have hsub : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hsub]
  have hsqrt_pos : 0 < Real.sqrt (1 / 2) := Real.sqrt_pos.mpr (by norm_num)
  rw [div_lt_iff₀ hsqrt_pos]
  have hlt : (2 / 3 : ℝ) < Real.sqrt (1 / 2) := Real.lt_sqrt_of_sq_lt (by norm_num)
  linarith

/-- The asymptotic bound $f(x) = (1 - x)^{-1/2}$ is not a sample-independent MGF bound for the
binomial KL divergence (Section IV.A). -/
theorem not_isSampleIndepBinomialKLMGFBound_inv_sqrt :
    ¬ IsSampleIndepBinomialKLMGFBound (fun x ↦ 1 / Real.sqrt (1 - x)) := by
  intro hf
  rw [isSampleIndepBinomialKLMGFBound_def] at hf
  have hle := hf 2 (by decide) 1 zero_le_one (by norm_num) (1 / 2) (by norm_num) (by norm_num)
  have hlt := one_div_sqrt_one_sub_half_lt_mgf
  norm_num at hle hlt
  linarith

end AsymptoticCounterexample

/-! ### Bracket inequality (Remark 5) -/

section BracketInequality

/-- Lower bracket inequality (Remark 5):
$\frac{1}{\sqrt{1 - x}} \le \frac{2}{\sqrt{1 - x}} - 1$ for all $x \in [0, 1)$. -/
theorem inv_sqrt_le_two_div_sqrt_sub_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    1 / Real.sqrt (1 - x) ≤ 2 / Real.sqrt (1 - x) - 1 := by
  have h1x_pos : 0 < 1 - x := sub_pos.mpr hx1
  have hsqrt_pos : 0 < Real.sqrt (1 - x) := Real.sqrt_pos.mpr h1x_pos
  have hsqrt_le : Real.sqrt (1 - x) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hone_le : 1 ≤ 1 / Real.sqrt (1 - x) := (one_le_div hsqrt_pos).mpr hsqrt_le
  have htwo : 2 / Real.sqrt (1 - x) = 1 / Real.sqrt (1 - x) + 1 / Real.sqrt (1 - x) := by ring
  linarith

/-- Upper bracket inequality (Remark 5):
$\frac{2}{\sqrt{1 - x}} - 1 \le \frac{1}{1 - x}$ for all $x < 1$. -/
theorem two_div_sqrt_sub_one_le_inv_one_sub {x : ℝ} (hx1 : x < 1) :
    2 / Real.sqrt (1 - x) - 1 ≤ 1 / (1 - x) := by
  have h1x_pos : 0 < 1 - x := sub_pos.mpr hx1
  have hsqrt_pos : 0 < Real.sqrt (1 - x) := Real.sqrt_pos.mpr h1x_pos
  have hsq : Real.sqrt (1 - x) ^ 2 = 1 - x := Real.sq_sqrt h1x_pos.le
  rw [div_sub_one hsqrt_pos.ne', div_le_div_iff₀ hsqrt_pos h1x_pos]
  have hdiff : Real.sqrt (1 - x) - (2 - Real.sqrt (1 - x)) * (1 - x) =
      Real.sqrt (1 - x) * (1 - Real.sqrt (1 - x)) ^ 2 := by
    nlinarith [hsq]
  have hnonneg : 0 ≤ Real.sqrt (1 - x) * (1 - Real.sqrt (1 - x)) ^ 2 := by positivity
  linarith

end BracketInequality

/-! ### Conditional proof of `BetterBinaryMGFConjecture` (Section IV.A) -/

section ConjectureImplication

/-- Decomposition of the binary KL divergence into its two one-sided branches (Section IV.A):
$D_{\mathrm{bin}}(p \Vert q) = D_>(p \Vert q) + D_>(1 - p \Vert 1 - q)$. -/
theorem binaryKLDiv_eq_add_oneSidedBinaryKLDiv (p q : ℝ) :
    binaryKLDiv p q = oneSidedBinaryKLDiv p q + oneSidedBinaryKLDiv (1 - p) (1 - q) := by
  rcases lt_trichotomy p q with hpq | rfl | hqp
  · have hqp' : 1 - q < 1 - p := by linarith
    rw [oneSidedBinaryKLDiv_of_le hpq.le, oneSidedBinaryKLDiv_of_lt hqp',
      binaryKLDiv_one_sub, zero_add]
  · simp [binaryKLDiv_self]
  · have hpq' : 1 - p ≤ 1 - q := by linarith
    rw [oneSidedBinaryKLDiv_of_lt hqp, oneSidedBinaryKLDiv_of_le hpq', add_zero]

/-- Exponential identity for the two-branch decomposition of `binaryKLDiv` (Section IV.A):
$\exp(t D_{\mathrm{bin}}(p \Vert q)) =
  \exp(t D_>(p \Vert q)) + \exp(t D_>(1 - p \Vert 1 - q)) - 1$. -/
theorem exp_mul_binaryKLDiv_eq_add_sub_one (t p q : ℝ) :
    Real.exp (t * binaryKLDiv p q) =
      Real.exp (t * oneSidedBinaryKLDiv p q) +
        Real.exp (t * oneSidedBinaryKLDiv (1 - p) (1 - q)) - 1 := by
  have hdecomp := binaryKLDiv_eq_add_oneSidedBinaryKLDiv p q
  by_cases hpq : p ≤ q
  · rw [oneSidedBinaryKLDiv_of_le hpq, mul_zero, Real.exp_zero]
    rw [oneSidedBinaryKLDiv_of_le hpq, zero_add] at hdecomp
    rw [hdecomp]
    ring
  · have hpq' : 1 - p ≤ 1 - q := by linarith
    rw [oneSidedBinaryKLDiv_of_le hpq', mul_zero, Real.exp_zero]
    rw [oneSidedBinaryKLDiv_of_le hpq', add_zero] at hdecomp
    rw [hdecomp]
    ring

private lemma multinomial_finTwo_pair (i m : ℕ) :
    Nat.multinomial Finset.univ (![i, m] : Fin 2 → ℕ) = (i + m).choose i := by
  have huniv : (Finset.univ : Finset (Fin 2)) = insert 0 {1} := by decide
  rw [huniv, Nat.multinomial_insert (by decide), Nat.multinomial_singleton]
  simp

private lemma mgf_binomialSimplex_eq_sum (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (g : (Fin 2 → ℕ) → ℝ) (t : ℝ) :
    mgf g (multinomialMeasure n (binomialSimplex p)) t =
      ∑ i ∈ Finset.range (n + 1),
        (Nat.choose n i : ℝ) * p ^ i * (1 - p) ^ (n - i) * Real.exp (t * g ![i, n - i]) := by
  rw [mgf, integral_multinomialMeasure]
  symm
  refine Finset.sum_nbij (fun i ↦ (![i, n - i] : Fin 2 → ℕ)) ?_ ?_ ?_ ?_
  · intro i hi
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp only [Finset.mem_piAntidiag, Finset.mem_univ, implies_true, and_true, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    omega
  · intro i₁ _ i₂ _ heq
    exact congrFun heq 0
  · intro c hc
    simp only [Finset.mem_coe, Finset.mem_piAntidiag, Fin.sum_univ_two] at hc
    refine ⟨c 0, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), ?_⟩
    ext j
    fin_cases j
    · rfl
    · simp only [Fin.isValue, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      omega
  · intro i hi
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [multinomialWeightReal_def, multinomial_finTwo_pair, Nat.add_sub_of_le hi_le,
      Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      binomialSimplex_apply_zero hp0 hp1, binomialSimplex_apply_one hp0 hp1]
    ring

/-- Symmetry of the one-sided binary KL MGF under $B \mapsto n - B \sim \mathrm{Binom}(n, 1 - p)$
(Section IV.A). -/
theorem mgf_oneSidedBinaryKLDiv_one_sub_eq {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ) :
    mgf (fun c : Fin 2 → ℕ ↦ oneSidedBinaryKLDiv (1 - (c 0 : ℝ) / (n : ℝ)) (1 - p))
        (multinomialMeasure n (binomialSimplex p)) t =
      mgf (fun c : Fin 2 → ℕ ↦ oneSidedBinaryKLDiv ((c 0 : ℝ) / (n : ℝ)) (1 - p))
        (multinomialMeasure n (binomialSimplex (1 - p))) t := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1p0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have h1p1 : 1 - p ≤ 1 := sub_le_self 1 hp0
  rw [mgf_binomialSimplex_eq_sum n hp0 hp1, mgf_binomialSimplex_eq_sum n h1p0 h1p1]
  simp only [Matrix.cons_val_zero]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hni : n + 1 - 1 - i = n - i := by omega
  have hchoose : Nat.choose n (n - i) = Nat.choose n i := Nat.choose_symm hi_le
  have hsub_sub : n - (n - i) = i := Nat.sub_sub_self hi_le
  have hdiv : ((n - i : ℕ) : ℝ) / (n : ℝ) = 1 - (i : ℝ) / (n : ℝ) := by
    rw [Nat.cast_sub hi_le, sub_div, div_self hn0]
  rw [hni, hchoose, hsub_sub, sub_sub_cancel, hdiv]
  ring

/-- Conditional implication (Section IV.A): `HalfChiSquaredBinomialConjecture` (Conjecture IV.2)
implies `BetterBinaryMGFConjecture` (Conjecture IV.1). -/
theorem betterBinaryMGFConjecture_of_halfChiSquaredBinomialConjecture :
    HalfChiSquaredBinomialConjecture → BetterBinaryMGFConjecture := by
  intro hconj
  rw [halfChiSquaredBinomialConjecture_def] at hconj
  rw [betterBinaryMGFConjecture_def, isSampleIndepBinomialKLMGFBound_def]
  intro n hn t ht0 htn p hp0 hp1
  have h1p0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have h1p1 : 1 - p ≤ 1 := sub_le_self 1 hp0
  rw [mgf_empiricalKLDiv_binomialSimplex_eq_sum hn hp0 hp1 t]
  have hterm : ∀ i ∈ Finset.range (n + 1),
      (Nat.choose n i : ℝ) * p ^ i * (1 - p) ^ (n - i) *
          Real.exp (t * binaryKLDiv ((i : ℝ) / (n : ℝ)) p) =
        ((Nat.choose n i : ℝ) * p ^ i * (1 - p) ^ (n - i) *
            Real.exp (t * oneSidedBinaryKLDiv ((i : ℝ) / (n : ℝ)) p) +
          (Nat.choose n i : ℝ) * p ^ i * (1 - p) ^ (n - i) *
            Real.exp (t * oneSidedBinaryKLDiv (1 - (i : ℝ) / (n : ℝ)) (1 - p))) -
        (Nat.choose n i : ℝ) * p ^ i * (1 - p) ^ (n - i) := by
    intro i _
    rw [exp_mul_binaryKLDiv_eq_add_sub_one]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hmgf1 :
      (∑ i ∈ Finset.range (n + 1),
        (Nat.choose n i : ℝ) * p ^ i * (1 - p) ^ (n - i) *
          Real.exp (t * oneSidedBinaryKLDiv ((i : ℝ) / (n : ℝ)) p)) =
      mgf (fun c : Fin 2 → ℕ ↦ oneSidedBinaryKLDiv ((c 0 : ℝ) / (n : ℝ)) p)
        (multinomialMeasure n (binomialSimplex p)) t := by
    rw [mgf_binomialSimplex_eq_sum n hp0 hp1]
    simp only [Matrix.cons_val_zero]
  have hmgf2 :
      (∑ i ∈ Finset.range (n + 1),
        (Nat.choose n i : ℝ) * p ^ i * (1 - p) ^ (n - i) *
          Real.exp (t * oneSidedBinaryKLDiv (1 - (i : ℝ) / (n : ℝ)) (1 - p))) =
      mgf (fun c : Fin 2 → ℕ ↦ oneSidedBinaryKLDiv ((c 0 : ℝ) / (n : ℝ)) (1 - p))
        (multinomialMeasure n (binomialSimplex (1 - p))) t := by
    rw [← mgf_oneSidedBinaryKLDiv_one_sub_eq hn hp0 hp1 t,
      mgf_binomialSimplex_eq_sum n hp0 hp1]
    simp only [Matrix.cons_val_zero]
  have hsum1 :
      (∑ i ∈ Finset.range (n + 1), (Nat.choose n i : ℝ) * p ^ i * (1 - p) ^ (n - i)) = 1 := by
    trans ∑ i ∈ Finset.range (n + 1), p ^ i * (1 - p) ^ (n - i) * (Nat.choose n i : ℝ)
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    · simpa only [add_sub_cancel, one_pow] using (add_pow p (1 - p) n).symm
  rw [hmgf1, hmgf2, hsum1]
  have hb1 := hconj n hn t ht0 htn p hp0 hp1
  have hb2 := hconj n hn t ht0 htn (1 - p) h1p0 h1p1
  have htwo : 2 / Real.sqrt (1 - t / (n : ℝ)) =
      1 / Real.sqrt (1 - t / (n : ℝ)) + 1 / Real.sqrt (1 - t / (n : ℝ)) := by ring
  linarith

/-- Conjectured multinomial MGF bound $\mathbb{E}[\exp(t \cdot V_{n, k, P})] \le
(2 / \sqrt{1 - t/n} - 1)^{k - 1}$ assuming `BetterBinaryMGFConjecture` (Conjecture IV.1). -/
theorem mgf_empiricalKLDiv_le_of_betterBinaryMGFConjecture
    (hconj : BetterBinaryMGFConjecture) {ι : Type*} [Fintype ι] {n : ℕ}
    (hk : 2 ≤ Fintype.card ι) (hn : 1 ≤ n) (P : StdSimplex NNReal ι) {t : ℝ}
    (ht0 : 0 ≤ t) (htn : t < (n : ℝ)) :
    mgf (empiricalKLDiv n P) (multinomialMeasure n P) t ≤
      (2 / Real.sqrt (1 - t / (n : ℝ)) - 1) ^ (Fintype.card ι - 1) := by
  rw [betterBinaryMGFConjecture_def] at hconj
  exact mgf_empiricalKLDiv_le_pow_of_isSampleIndepBinomialKLMGFBound hk hn P hconj ht0 htn

/-- Conjectured multinomial MGF bound $\mathbb{E}[\exp(t \cdot V_{n, k, P})] \le
(2 / \sqrt{1 - t/n} - 1)^{k - 1}$ assuming `HalfChiSquaredBinomialConjecture`
(Conjecture IV.2). -/
theorem mgf_empiricalKLDiv_le_of_halfChiSquaredBinomialConjecture
    (hconj : HalfChiSquaredBinomialConjecture) {ι : Type*} [Fintype ι] {n : ℕ}
    (hk : 2 ≤ Fintype.card ι) (hn : 1 ≤ n) (P : StdSimplex NNReal ι) {t : ℝ}
    (ht0 : 0 ≤ t) (htn : t < (n : ℝ)) :
    mgf (empiricalKLDiv n P) (multinomialMeasure n P) t ≤
      (2 / Real.sqrt (1 - t / (n : ℝ)) - 1) ^ (Fintype.card ι - 1) :=
  mgf_empiricalKLDiv_le_of_betterBinaryMGFConjecture
    (betterBinaryMGFConjecture_of_halfChiSquaredBinomialConjecture hconj) hk hn P ht0 htn

end ConjectureImplication

/-! ### Tail bound comparisons in Section IV.C -/

section TailBoundComparisons

private lemma tailBound_lt_mul_iff {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    {ε B : ℝ} (hB : 0 < B) (hε : ((k : ℝ) - 1) / (n : ℝ) < ε) :
    Real.exp (-(n : ℝ) * ε) * ((Real.exp 1 * ε * (n : ℝ)) / ((k : ℝ) - 1)) ^ (k - 1) <
        Real.exp (-(n : ℝ) * ε) * B ↔
      ε < (((k : ℝ) - 1) / (n : ℝ)) * ((1 / Real.exp 1) * B ^ (1 / ((k : ℝ) - 1))) := by
  have hk_cast : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hε_pos : 0 < ε := lt_trans (div_pos hk1_pos hn_pos) hε
  have hbase_pos : 0 < (Real.exp 1 * ε * (n : ℝ)) / ((k : ℝ) - 1) := by positivity
  have hk1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  rw [mul_lt_mul_iff_right₀ (Real.exp_pos _)]
  rw [← Real.rpow_natCast ((Real.exp 1 * ε * (n : ℝ)) / ((k : ℝ) - 1)) (k - 1), hk1_cast]
  rw [← Real.lt_rpow_inv_iff_of_pos hbase_pos.le hB.le hk1_pos, ← one_div]
  rw [div_lt_iff₀ hk1_pos]
  have hrhs : (((k : ℝ) - 1) / (n : ℝ)) * ((1 / Real.exp 1) * B ^ (1 / ((k : ℝ) - 1))) =
      (B ^ (1 / ((k : ℝ) - 1)) * ((k : ℝ) - 1)) / (Real.exp 1 * (n : ℝ)) := by
    field_simp [hn_pos.ne', hexp_pos.ne']
  rw [hrhs, lt_div_iff₀ (mul_pos hexp_pos hn_pos)]
  have hmul_eq : ε * (Real.exp 1 * (n : ℝ)) = Real.exp 1 * ε * (n : ℝ) := by ring
  rw [hmul_eq]

/-- Comparison with the method of types bound (Eq. (IV.2), Section IV.C):
for $k \ge 2$, $n \ge 1$, and $\varepsilon > (k - 1)/n$, the finite-sample tail bound
$e^{-n \varepsilon} (e \varepsilon n / (k - 1))^{k - 1}$ is strictly smaller than
$e^{-n \varepsilon} \binom{n + k - 1}{k - 1}$ if and only if
$\varepsilon < \frac{k - 1}{n} \cdot \left(\frac{1}{e} \binom{n + k - 1}{k - 1}^{1/(k - 1)}\right)$.
-/
theorem tailBound_lt_methodOfTypesBound_iff {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    {ε : ℝ} (hε : ((k : ℝ) - 1) / (n : ℝ) < ε) :
    Real.exp (-(n : ℝ) * ε) * ((Real.exp 1 * ε * (n : ℝ)) / ((k : ℝ) - 1)) ^ (k - 1) <
        Real.exp (-(n : ℝ) * ε) * (Nat.choose (n + k - 1) (k - 1) : ℝ) ↔
      ε < (((k : ℝ) - 1) / (n : ℝ)) *
        ((1 / Real.exp 1) * (Nat.choose (n + k - 1) (k - 1) : ℝ) ^ (1 / ((k : ℝ) - 1))) := by
  have hchoose_pos : (0 : ℝ) < (Nat.choose (n + k - 1) (k - 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  exact tailBound_lt_mul_iff hk hn hchoose_pos hε

private lemma three_pow_le_choose_two_mul_add_one :
    ∀ m : ℕ, 1 ≤ m → 3 ^ m ≤ Nat.choose (2 * m + 1) m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have hbinom : (m + 2) * Nat.choose (2 * m + 3) (m + 1) =
        2 * (2 * m + 3) * Nat.choose (2 * m + 1) m := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : m + 1 ≤ 2 * m + 3)
      have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m + 1)
      have hsub1 : 2 * m + 3 - (m + 1) = m + 2 := by omega
      have hsub2 : 2 * m + 1 - m = m + 1 := by omega
      rw [hsub1] at h1
      rw [hsub2] at h2
      have hD_pos : 0 < (m + 1).factorial * (m + 1).factorial :=
        Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
      apply Nat.eq_of_mul_eq_mul_right hD_pos
      calc
        (m + 2) * Nat.choose (2 * m + 3) (m + 1) * ((m + 1).factorial * (m + 1).factorial)
          = Nat.choose (2 * m + 3) (m + 1) * (m + 1).factorial *
              ((m + 2) * (m + 1).factorial) := by ring
        _ = Nat.choose (2 * m + 3) (m + 1) * (m + 1).factorial * (m + 2).factorial := by
              rw [Nat.factorial_succ (m + 1)]
        _ = (2 * m + 3).factorial := h1
        _ = (2 * m + 3) * (2 * m + 2).factorial := Nat.factorial_succ (2 * m + 2)
        _ = (2 * m + 3) * ((2 * m + 2) * (2 * m + 1).factorial) := by
              rw [Nat.factorial_succ (2 * m + 1)]
        _ = (2 * m + 3) * (2 * m + 2) *
              (Nat.choose (2 * m + 1) m * m.factorial * (m + 1).factorial) := by
              rw [← h2]
              ring
        _ = 2 * (2 * m + 3) * Nat.choose (2 * m + 1) m *
              (((m + 1) * m.factorial) * (m + 1).factorial) := by ring
        _ = 2 * (2 * m + 3) * Nat.choose (2 * m + 1) m *
              ((m + 1).factorial * (m + 1).factorial) := by
              rw [Nat.factorial_succ m]
    have hmul_le : (m + 2) * 3 ^ (m + 1) ≤ (m + 2) * Nat.choose (2 * m + 3) (m + 1) := by
      rw [hbinom]
      calc
        (m + 2) * 3 ^ (m + 1) = (3 * (m + 2)) * 3 ^ m := by ring
        _ ≤ (2 * (2 * m + 3)) * Nat.choose (2 * m + 1) m :=
            Nat.mul_le_mul (by omega) ih
    have hstep : 3 ^ (m + 1) ≤ Nat.choose (2 * m + 3) (m + 1) :=
      Nat.le_of_mul_le_mul_left hmul_le (by omega)
    simpa [Nat.mul_add, Nat.add_assoc] using hstep

/-- Non-emptiness of the comparison interval (Section IV.C): whenever $n \ge k \ge 2$,
$e^{k - 1} < \binom{n + k - 1}{k - 1}$, so $\frac{1}{e} \binom{n + k - 1}{k - 1}^{1/(k - 1)} > 1$.
-/
theorem exp_pow_lt_choose_of_le {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    Real.exp 1 ^ (k - 1) < (Nat.choose (n + k - 1) (k - 1) : ℝ) := by
  have hm_pos : 1 ≤ k - 1 := by omega
  have h3_le : 3 ^ (k - 1) ≤ Nat.choose (2 * (k - 1) + 1) (k - 1) :=
    three_pow_le_choose_two_mul_add_one (k - 1) hm_pos
  have hchoose_le : Nat.choose (2 * (k - 1) + 1) (k - 1) ≤ Nat.choose (n + k - 1) (k - 1) :=
    Nat.choose_le_choose (k - 1) (by omega)
  have h3_cast : (3 : ℝ) ^ (k - 1) ≤ (Nat.choose (n + k - 1) (k - 1) : ℝ) := by
    exact_mod_cast le_trans h3_le hchoose_le
  have hexp_lt3 : Real.exp 1 < 3 := by
    have hb := Real.exp_bound (x := (1 : ℝ)) (by norm_num) (n := 3) (by decide)
    rw [abs_le] at hb
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hb
    norm_num at hb
    linarith
  have hpow_lt : Real.exp 1 ^ (k - 1) < (3 : ℝ) ^ (k - 1) :=
    pow_lt_pow_left₀ hexp_lt3 (Real.exp_pos 1).le (by omega)
  exact lt_of_lt_of_le hpow_lt h3_cast

/-- Comparison with the interpretable tail bound of Mardia et al. (Section IV.C):
for $k \ge 2$, $n \ge 1$, and $(k - 1)/n < \varepsilon < \frac{k - 1}{n} \cdot \frac{1}{e}
\left(\frac{6 e^2}{\pi^{3/2}} \left(\frac{e^3 n}{2 \pi k}\right)^{k / 2}\right)^{1 / (k - 1)}$,
the finite-sample tail bound $e^{-n \varepsilon} (e \varepsilon n / (k - 1))^{k - 1}$ is strictly
smaller than $e^{-n \varepsilon} \cdot \frac{6 e^2}{\pi^{3/2}}
\left(\frac{e^3 n}{2 \pi k}\right)^{k / 2}$. -/
theorem tailBound_lt_mardiaBound_of_lt {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    {ε : ℝ} (hε : ((k : ℝ) - 1) / (n : ℝ) < ε)
    (hε_ub : ε < (((k : ℝ) - 1) / (n : ℝ)) * (1 / Real.exp 1) *
      ((6 * Real.exp 1 ^ 2 / Real.pi ^ (3 / 2 : ℝ)) *
        ((Real.exp 1 ^ 3 * (n : ℝ)) / (2 * Real.pi * (k : ℝ))) ^ ((k : ℝ) / 2)) ^
        (1 / ((k : ℝ) - 1))) :
    Real.exp (-(n : ℝ) * ε) * ((Real.exp 1 * ε * (n : ℝ)) / ((k : ℝ) - 1)) ^ (k - 1) <
      Real.exp (-(n : ℝ) * ε) *
        ((6 * Real.exp 1 ^ 2 / Real.pi ^ (3 / 2 : ℝ)) *
          ((Real.exp 1 ^ 3 * (n : ℝ)) / (2 * Real.pi * (k : ℝ))) ^ ((k : ℝ) / 2)) := by
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hB_pos : 0 < (6 * Real.exp 1 ^ 2 / Real.pi ^ (3 / 2 : ℝ)) *
      ((Real.exp 1 ^ 3 * (n : ℝ)) / (2 * Real.pi * (k : ℝ))) ^ ((k : ℝ) / 2) := by
    positivity
  refine (tailBound_lt_mul_iff hk hn hB_pos hε).mpr ?_
  simpa only [mul_assoc] using hε_ub

end TailBoundComparisons

end Papers.arxiv_1904_02291

end

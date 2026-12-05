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

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Nat.Choose.Sum

/-!
# Sample-Independent MGF Bound for the Binomial KL Divergence

Formalization of Section II.B ("Bounding the Binomial") of Rohit Agrawal,
*Finite-Sample Concentration of the Multinomial in Relative Entropy* (`arXiv:1904.02291v4`).

## Main declarations

* `Papers.arxiv_1904_02291.rPoly` and `Papers.arxiv_1904_02291.gPoly`: Polynomials $R_n(q, x)$
  and $G_n(p, x) = R_n((1 - x) p, x)$ majorizing the binomial KL moment generating function.
* `Papers.arxiv_1904_02291.rPoly_eq_rPoly_zero` and
  `Papers.arxiv_1904_02291.gPoly_eq_gPoly_zero`: Independence of $R_n(q, x)$ and $G_n(p, x)$
  from $q$ and $p$ (Lemma II.4).
* `Papers.arxiv_1904_02291.gPoly_eq_sum_factorial`: Coefficient expansion
  $G_n(p, x) = \sum_{i=0}^n \frac{n!}{n^i (n - i)!} x^i$ (Lemma II.5).
* `Papers.arxiv_1904_02291.mgf_empiricalKLDiv_binomialSimplex_eq_sum`: Binomial sum expansion of
  the MGF of $V_{n, 2, (p, 1-p)}$.
* `Papers.arxiv_1904_02291.isSampleIndepBinomialKLMGFBound_inv_one_sub`: Proof that
  $f(x) = \frac{1}{1 - x}$ is a sample-independent MGF bound for the binomial KL
  (Proposition II.3).

## Source correspondence

* Agrawal (`arXiv:1904.02291v4`, Section II.B):
  * Lemma II.4: `rPoly`, `gPoly`, `rPoly_eq_rPoly_zero`, `gPoly_eq_gPoly_zero`.
  * Lemma II.5: `gPoly_eq_sum_factorial`.
  * Proposition II.3: `mgf_empiricalKLDiv_binomialSimplex_eq_sum`,
    `isSampleIndepBinomialKLMGFBound_inv_one_sub`.
-/

public section

open Convexity InformationTheory MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_1904_02291

/-! ### Polynomial majorants $R_n(q, x)$ and $G_n(p, x)$ (Section II.B) -/

section BinomialPolynomials

/-- Auxiliary polynomial $R_n(q, x) = \sum_{i=0}^n \binom{n}{i} (q + i x / n)^i
(1 - q - i x / n)^{n - i}$ used in Lemma II.4. -/
noncomputable def rPoly (n : ℕ) (q x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1),
    (Nat.choose n i : ℝ) * (q + (i : ℝ) * x / (n : ℝ)) ^ i *
      (1 - q - (i : ℝ) * x / (n : ℝ)) ^ (n - i)

/-- Definitional unfolding of `rPoly`. -/
theorem rPoly_def (n : ℕ) (q x : ℝ) :
    rPoly n q x =
      ∑ i ∈ Finset.range (n + 1),
        (Nat.choose n i : ℝ) * (q + (i : ℝ) * x / (n : ℝ)) ^ i *
          (1 - q - (i : ℝ) * x / (n : ℝ)) ^ (n - i) := (rfl)

/-- Pointwise evaluation of `rPoly`. -/
@[simp]
theorem rPoly_apply (n : ℕ) (q x : ℝ) :
    rPoly n q x =
      ∑ i ∈ Finset.range (n + 1),
        (Nat.choose n i : ℝ) * (q + (i : ℝ) * x / (n : ℝ)) ^ i *
          (1 - q - (i : ℝ) * x / (n : ℝ)) ^ (n - i) := (rfl)

/-- Majorizing polynomial $G_n(p, x) = R_n((1 - x) p, x)$ for the binomial KL MGF. -/
noncomputable def gPoly (n : ℕ) (p x : ℝ) : ℝ :=
  rPoly n ((1 - x) * p) x

/-- Definitional unfolding of `gPoly`. -/
theorem gPoly_def (n : ℕ) (p x : ℝ) :
    gPoly n p x = rPoly n ((1 - x) * p) x := (rfl)

/-- Pointwise evaluation of `gPoly`. -/
@[simp]
theorem gPoly_apply (n : ℕ) (p x : ℝ) :
    gPoly n p x = rPoly n ((1 - x) * p) x := (rfl)

private lemma choose_succ_mul_succ (n j : ℕ) :
    (Nat.choose (n + 1) (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
      ((n + 1 : ℕ) : ℝ) * (Nat.choose n j : ℝ) := by
  by_cases hj : j ≤ n
  · have hnat : Nat.choose (n + 1) (j + 1) * (j + 1) = (n + 1) * Nat.choose n j := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.succ_le_succ hj)
      have h2 := Nat.choose_mul_factorial_mul_factorial hj
      have hpos : 0 < j.factorial * (n - j).factorial :=
        Nat.mul_pos (Nat.factorial_pos j) (Nat.factorial_pos (n - j))
      apply Nat.eq_of_mul_eq_mul_right hpos
      have hsub : n + 1 - (j + 1) = n - j := Nat.succ_sub_succ n j
      rw [hsub] at h1
      calc
        Nat.choose (n + 1) (j + 1) * (j + 1) * (j.factorial * (n - j).factorial)
          = Nat.choose (n + 1) (j + 1) * ((j + 1) * j.factorial) * (n - j).factorial := by ring
        _ = Nat.choose (n + 1) (j + 1) * (j + 1).factorial * (n - j).factorial := by
              rw [Nat.factorial_succ]
        _ = (n + 1).factorial := h1
        _ = (n + 1) * n.factorial := Nat.factorial_succ n
        _ = (n + 1) * (Nat.choose n j * j.factorial * (n - j).factorial) := by rw [← h2]
        _ = (n + 1) * Nat.choose n j * (j.factorial * (n - j).factorial) := by ring
    exact_mod_cast hnat
  · have h1 : Nat.choose (n + 1) (j + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have h2 : Nat.choose n j = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h1, h2]

private lemma choose_succ_mul_sub (n i : ℕ) :
    (Nat.choose (n + 1) i : ℝ) * ((n + 1 - i : ℕ) : ℝ) =
      ((n + 1 : ℕ) : ℝ) * (Nat.choose n i : ℝ) := by
  have hnat : Nat.choose (n + 1) i * (n + 1 - i) = (n + 1) * Nat.choose n i := by
    rw [← Nat.choose_mul_succ_eq n i]
    ring
  exact_mod_cast hnat

private lemma hasDerivAt_rPoly_succ (n : ℕ) (q x : ℝ) :
    HasDerivAt (fun r ↦ rPoly (n + 1) r x)
      (((n + 1 : ℕ) : ℝ) *
        (rPoly n (q + x / ((n + 1 : ℕ) : ℝ)) (x * (n : ℝ) / ((n + 1 : ℕ) : ℝ)) -
          rPoly n q (x * (n : ℝ) / ((n + 1 : ℕ) : ℝ)))) q := by
  have hN_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hterm : ∀ i ∈ Finset.range (n + 1 + 1),
      HasDerivAt
        (fun r ↦ (Nat.choose (n + 1) i : ℝ) *
          (r + (i : ℝ) * x / ((n + 1 : ℕ) : ℝ)) ^ i *
          (1 - r - (i : ℝ) * x / ((n + 1 : ℕ) : ℝ)) ^ (n + 1 - i))
        ((Nat.choose (n + 1) i : ℝ) *
            ((i : ℝ) * (q + (i : ℝ) * x / ((n + 1 : ℕ) : ℝ)) ^ (i - 1) *
              (1 - q - (i : ℝ) * x / ((n + 1 : ℕ) : ℝ)) ^ (n + 1 - i)) -
          (Nat.choose (n + 1) i : ℝ) *
            (((n + 1 - i : ℕ) : ℝ) * (q + (i : ℝ) * x / ((n + 1 : ℕ) : ℝ)) ^ i *
              (1 - q - (i : ℝ) * x / ((n + 1 : ℕ) : ℝ)) ^ (n + 1 - i - 1))) q := by
    intro i _
    have ha : HasDerivAt (fun r ↦ r + (i : ℝ) * x / ((n + 1 : ℕ) : ℝ)) 1 q :=
      (hasDerivAt_id q).add_const _
    have hb : HasDerivAt (fun r ↦ 1 - r - (i : ℝ) * x / ((n + 1 : ℕ) : ℝ)) (-1) q := by
      simpa using ((hasDerivAt_const q (1 : ℝ)).sub (hasDerivAt_id q)).sub_const
        ((i : ℝ) * x / ((n + 1 : ℕ) : ℝ))
    have hprod := ((ha.pow i).mul (hb.pow (n + 1 - i))).const_mul (Nat.choose (n + 1) i : ℝ)
    have hfun : (fun y ↦ (Nat.choose (n + 1) i : ℝ) *
        (((fun r ↦ r + (i : ℝ) * x / ((n + 1 : ℕ) : ℝ)) ^ i *
          (fun r ↦ 1 - r - (i : ℝ) * x / ((n + 1 : ℕ) : ℝ)) ^ (n + 1 - i)) y)) =
        (fun r ↦ (Nat.choose (n + 1) i : ℝ) *
          (r + (i : ℝ) * x / ((n + 1 : ℕ) : ℝ)) ^ i *
          (1 - r - (i : ℝ) * x / ((n + 1 : ℕ) : ℝ)) ^ (n + 1 - i)) := by
      ext r
      simp only [Pi.mul_apply, Pi.pow_apply]
      ring
    rw [hfun] at hprod
    refine hprod.congr_deriv ?_
    simp only [Pi.pow_apply]
    ring
  have hsum := HasDerivAt.sum hterm
  have hsum_fun : (∑ i ∈ Finset.range (n + 1 + 1),
      fun r ↦ (Nat.choose (n + 1) i : ℝ) *
        (r + (i : ℝ) * x / ((n + 1 : ℕ) : ℝ)) ^ i *
        (1 - r - (i : ℝ) * x / ((n + 1 : ℕ) : ℝ)) ^ (n + 1 - i)) =
      (fun r ↦ rPoly (n + 1) r x) := by
    ext r
    simp only [Finset.sum_apply, rPoly_def]
  rw [hsum_fun] at hsum
  refine hsum.congr_deriv ?_
  rw [Finset.sum_sub_distrib]
  have hS1 :
      (∑ i ∈ Finset.range (n + 1 + 1),
        (Nat.choose (n + 1) i : ℝ) *
          ((i : ℝ) * (q + (i : ℝ) * x / ((n + 1 : ℕ) : ℝ)) ^ (i - 1) *
            (1 - q - (i : ℝ) * x / ((n + 1 : ℕ) : ℝ)) ^ (n + 1 - i))) =
      ((n + 1 : ℕ) : ℝ) *
        rPoly n (q + x / ((n + 1 : ℕ) : ℝ)) (x * (n : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, rPoly_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have ha_eq : q + ((j + 1 : ℕ) : ℝ) * x / ((n + 1 : ℕ) : ℝ) =
        q + x / ((n + 1 : ℕ) : ℝ) +
          (j : ℝ) * (x * (n : ℝ) / ((n + 1 : ℕ) : ℝ)) / (n : ℝ) := by
      rcases eq_or_ne n 0 with rfl | hn0
      · have hj0 : j = 0 := Nat.le_zero.mp (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
        simp [hj0]
      · have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
        push_cast
        field_simp [hN_ne, hne]
        ring
    have hb_eq : 1 - q - ((j + 1 : ℕ) : ℝ) * x / ((n + 1 : ℕ) : ℝ) =
        1 - (q + x / ((n + 1 : ℕ) : ℝ)) -
          (j : ℝ) * (x * (n : ℝ) / ((n + 1 : ℕ) : ℝ)) / (n : ℝ) := by
      linarith
    have hsub : n + 1 - (j + 1) = n - j := Nat.succ_sub_succ n j
    rw [Nat.add_sub_cancel, hsub, ha_eq, hb_eq, ← mul_assoc, ← mul_assoc, choose_succ_mul_succ]
    ring
  have hS2 :
      (∑ i ∈ Finset.range (n + 1 + 1),
        (Nat.choose (n + 1) i : ℝ) *
          (((n + 1 - i : ℕ) : ℝ) * (q + (i : ℝ) * x / ((n + 1 : ℕ) : ℝ)) ^ i *
            (1 - q - (i : ℝ) * x / ((n + 1 : ℕ) : ℝ)) ^ (n + 1 - i - 1))) =
      ((n + 1 : ℕ) : ℝ) * rPoly n q (x * (n : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
    rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, add_zero, rPoly_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have ha_eq : q + (i : ℝ) * x / ((n + 1 : ℕ) : ℝ) =
        q + (i : ℝ) * (x * (n : ℝ) / ((n + 1 : ℕ) : ℝ)) / (n : ℝ) := by
      rcases eq_or_ne n 0 with rfl | hn0
      · have hi0 : i = 0 := Nat.le_zero.mp hi_le
        simp [hi0]
      · have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
        field_simp [hN_ne, hne]
    have hb_eq : 1 - q - (i : ℝ) * x / ((n + 1 : ℕ) : ℝ) =
        1 - q - (i : ℝ) * (x * (n : ℝ) / ((n + 1 : ℕ) : ℝ)) / (n : ℝ) := by
      linarith
    have hsub : n + 1 - i - 1 = n - i := by omega
    rw [hsub, ha_eq, hb_eq, ← mul_assoc, ← mul_assoc, choose_succ_mul_sub]
    ring
  rw [hS1, hS2, mul_sub]

/-- Lemma II.4: $R_n(q, x) = R_n(0, x)$ for all $n \in \mathbb{N}$ and
$q, x \in \mathbb{R}$. -/
theorem rPoly_eq_rPoly_zero (n : ℕ) (q x : ℝ) : rPoly n q x = rPoly n 0 x := by
  induction n generalizing q x with
  | zero =>
    simp
  | succ n ih =>
    have hderiv : ∀ r : ℝ, HasDerivAt (fun s ↦ rPoly (n + 1) s x) 0 r := by
      intro r
      have h := hasDerivAt_rPoly_succ n r x
      rw [ih (r + x / ((n + 1 : ℕ) : ℝ)) (x * (n : ℝ) / ((n + 1 : ℕ) : ℝ)),
        ih r (x * (n : ℝ) / ((n + 1 : ℕ) : ℝ)), sub_self, mul_zero] at h
      exact h
    have hmono : Monotone (fun s ↦ rPoly (n + 1) s x) :=
      monotone_of_hasDerivAt_nonneg hderiv (fun _ ↦ le_rfl)
    have hanti : Antitone (fun s ↦ rPoly (n + 1) s x) :=
      antitone_of_hasDerivAt_nonpos hderiv (fun _ ↦ le_rfl)
    rcases le_total q 0 with hq | hq
    · exact le_antisymm (hmono hq) (hanti hq)
    · exact le_antisymm (hanti hq) (hmono hq)

/-- Lemma II.4: $G_n(p, x) = G_n(0, x)$ for all $n \in \mathbb{N}$ and
$p, x \in \mathbb{R}$. -/
theorem gPoly_eq_gPoly_zero (n : ℕ) (p x : ℝ) : gPoly n p x = gPoly n 0 x := by
  simp only [gPoly_def, mul_zero]
  exact rPoly_eq_rPoly_zero n ((1 - x) * p) x

private lemma alternating_choose_pow_eq (i : ℕ) :
    ∀ m ≤ i,
      (∑ j ∈ Finset.range (i + 1),
        (-1 : ℝ) ^ (i - j) * (Nat.choose i j : ℝ) * (j : ℝ) ^ m) =
      if m = i then (i.factorial : ℝ) else 0 := by
  induction i with
  | zero =>
    intro m hm
    have hm0 : m = 0 := Nat.le_zero.mp hm
    subst hm0
    simp
  | succ i ih =>
    intro m hm
    rcases m with _ | k
    · simp only [pow_zero, mul_one]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero i).symm)]
      have hbin := add_pow (1 : ℝ) (-1 : ℝ) (i + 1)
      simp only [add_neg_cancel, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        not_false_eq_true, zero_pow, one_pow, one_mul] at hbin
      exact hbin.symm
    · have hk : k ≤ i := Nat.lt_succ_iff.mp hm
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        not_false_eq_true, zero_pow, mul_zero, add_zero, Nat.succ_sub_succ_eq_sub]
      have hstep :
          (∑ j ∈ Finset.range (i + 1),
            (-1 : ℝ) ^ (i - j) * (Nat.choose (i + 1) (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) ^ (k + 1)) =
          ((i + 1 : ℕ) : ℝ) *
            ∑ r ∈ Finset.range (k + 1), (Nat.choose k r : ℝ) *
              ∑ j ∈ Finset.range (i + 1),
                (-1 : ℝ) ^ (i - j) * (Nat.choose i j : ℝ) * (j : ℝ) ^ r := by
        have hterm : ∀ j ∈ Finset.range (i + 1),
            (-1 : ℝ) ^ (i - j) * (Nat.choose (i + 1) (j + 1) : ℝ) *
              ((j + 1 : ℕ) : ℝ) ^ (k + 1) =
            ((i + 1 : ℕ) : ℝ) *
              ∑ r ∈ Finset.range (k + 1), (Nat.choose k r : ℝ) *
                ((-1 : ℝ) ^ (i - j) * (Nat.choose i j : ℝ) * (j : ℝ) ^ r) := by
          intro j _
          have hpow : ((j + 1 : ℕ) : ℝ) ^ (k + 1) =
              ((j + 1 : ℕ) : ℝ) * ((j : ℝ) + 1) ^ k := by
            push_cast
            rw [pow_succ']
          rw [hpow, ← mul_assoc, mul_assoc ((-1 : ℝ) ^ (i - j)), choose_succ_mul_succ,
            add_pow (j : ℝ) (1 : ℝ) k, Finset.mul_sum]
          simp only [one_pow, mul_one]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          ring
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.mul_sum]
      rw [hstep]
      split_ifs with hki
      · have hk_eq : k = i := Nat.succ.inj hki
        subst k
        rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, ih i le_rfl]
        simp only [↓reduceIte]
        have hprev :
            (∑ r ∈ Finset.range i, (Nat.choose i r : ℝ) *
              ∑ j ∈ Finset.range (i + 1),
                (-1 : ℝ) ^ (i - j) * (Nat.choose i j : ℝ) * (j : ℝ) ^ r) = 0 := by
          refine Finset.sum_eq_zero fun r hr ↦ ?_
          have hr_lt : r < i := Finset.mem_range.mp hr
          rw [ih r hr_lt.le, ite_eq_right_iff.mpr (fun h ↦ absurd h hr_lt.ne), mul_zero]
        rw [hprev, zero_add, Nat.factorial_succ, Nat.cast_mul]
      · have hk_lt : k < i := lt_of_le_of_ne hk (fun h ↦ hki (congrArg Nat.succ h))
        have hzero :
            (∑ r ∈ Finset.range (k + 1), (Nat.choose k r : ℝ) *
              ∑ j ∈ Finset.range (i + 1),
                (-1 : ℝ) ^ (i - j) * (Nat.choose i j : ℝ) * (j : ℝ) ^ r) = 0 := by
          refine Finset.sum_eq_zero fun r hr ↦ ?_
          have hr_le : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          have hr_lt : r < i := lt_of_le_of_lt hr_le hk_lt
          rw [ih r hr_lt.le, ite_eq_right_iff.mpr (fun h ↦ absurd h hr_lt.ne), mul_zero]
        rw [hzero, mul_zero]

/-- Lemma II.5: Explicit polynomial expansion
$G_n(p, x) = \sum_{i=0}^n \frac{n!}{n^i (n - i)!} x^i$. -/
theorem gPoly_eq_sum_factorial (n : ℕ) (p x : ℝ) :
    gPoly n p x =
      ∑ i ∈ Finset.range (n + 1),
        ((n.factorial : ℝ) / ((n : ℝ) ^ i * ((n - i).factorial : ℝ))) * x ^ i := by
  rw [gPoly_eq_gPoly_zero, gPoly_def, rPoly_def]
  simp only [mul_zero, zero_add, sub_zero]
  have hexp :
      (∑ j ∈ Finset.range (n + 1),
        (Nat.choose n j : ℝ) * ((j : ℝ) * x / (n : ℝ)) ^ j *
          (1 - (j : ℝ) * x / (n : ℝ)) ^ (n - j)) =
      ∑ j ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n - j + 1),
        (Nat.choose n j : ℝ) * (Nat.choose (n - j) m : ℝ) *
          (-1 : ℝ) ^ m * ((j : ℝ) / (n : ℝ)) ^ (j + m) * x ^ (j + m) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sub_eq_neg_add, add_pow (-((j : ℝ) * x / (n : ℝ))) (1 : ℝ) (n - j), Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hpow : (-((j : ℝ) * x / (n : ℝ))) ^ m =
        (-1 : ℝ) ^ m * ((j : ℝ) / (n : ℝ)) ^ m * x ^ m := by
      rw [neg_eq_neg_one_mul, mul_pow, div_pow, mul_pow, div_pow]
      ring
    rw [one_pow, mul_one, hpow, div_pow, div_pow, pow_add, pow_add]
    ring
  rw [hexp, Finset.sum_sigma']
  have hswap :
      (∑ u ∈ (Finset.range (n + 1)).sigma (fun j ↦ Finset.range (n - j + 1)),
        (Nat.choose n u.1 : ℝ) * (Nat.choose (n - u.1) u.2 : ℝ) *
          (-1 : ℝ) ^ u.2 * ((u.1 : ℝ) / (n : ℝ)) ^ (u.1 + u.2) * x ^ (u.1 + u.2)) =
      ∑ v ∈ (Finset.range (n + 1)).sigma (fun i ↦ Finset.range (i + 1)),
        (Nat.choose n v.2 : ℝ) * (Nat.choose (n - v.2) (v.1 - v.2) : ℝ) *
          (-1 : ℝ) ^ (v.1 - v.2) * ((v.2 : ℝ) / (n : ℝ)) ^ v.1 * x ^ v.1 := by
    refine Finset.sum_nbij (fun u ↦ ⟨u.1 + u.2, u.1⟩) ?_ ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_sigma, Finset.mem_range] at hu ⊢
      omega
    · rintro ⟨j₁, m₁⟩ _ ⟨j₂, m₂⟩ _ heq
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      rcases heq with ⟨h1, h2⟩
      subst h2
      congr 1
      omega
    · rintro ⟨i, j⟩ hv
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hv
      refine ⟨⟨j, i - j⟩, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]
        omega
      · simp only [Sigma.mk.inj_iff, heq_eq_eq]
        exact ⟨by omega, trivial⟩
    · intro u _
      simp only [Nat.add_sub_cancel_left]
  rw [hswap]
  have hunsig :
      (∑ v ∈ (Finset.range (n + 1)).sigma (fun i ↦ Finset.range (i + 1)),
        (Nat.choose n v.2 : ℝ) * (Nat.choose (n - v.2) (v.1 - v.2) : ℝ) *
          (-1 : ℝ) ^ (v.1 - v.2) * ((v.2 : ℝ) / (n : ℝ)) ^ v.1 * x ^ v.1) =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (i + 1),
        (Nat.choose n j : ℝ) * (Nat.choose (n - j) (i - j) : ℝ) *
          (-1 : ℝ) ^ (i - j) * ((j : ℝ) / (n : ℝ)) ^ i * x ^ i :=
    (Finset.sum_sigma' (Finset.range (n + 1)) (fun i ↦ Finset.range (i + 1))
      fun i j ↦ (Nat.choose n j : ℝ) * (Nat.choose (n - j) (i - j) : ℝ) *
        (-1 : ℝ) ^ (i - j) * ((j : ℝ) / (n : ℝ)) ^ i * x ^ i).symm
  rw [hunsig]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hchoose_prod : ∀ j ∈ Finset.range (i + 1),
      (Nat.choose n j : ℝ) * (Nat.choose (n - j) (i - j) : ℝ) =
        (Nat.choose n i : ℝ) * (Nat.choose i j : ℝ) := by
    intro j hj
    have hj_le : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hnat : Nat.choose n j * Nat.choose (n - j) (i - j) = Nat.choose n i * Nat.choose i j :=
      (Nat.choose_mul hj_le).symm
    exact_mod_cast hnat
  have hchoose_ni : (Nat.choose n i : ℝ) =
      (n.factorial : ℝ) / ((i.factorial : ℝ) * ((n - i).factorial : ℝ)) := by
    have hden : (i.factorial : ℝ) * ((n - i).factorial : ℝ) ≠ 0 := by positivity
    rw [eq_div_iff hden, ← mul_assoc]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi_le
  have hinner :
      (∑ j ∈ Finset.range (i + 1),
        (Nat.choose n j : ℝ) * (Nat.choose (n - j) (i - j) : ℝ) *
          (-1 : ℝ) ^ (i - j) * ((j : ℝ) / (n : ℝ)) ^ i * x ^ i) =
      ((Nat.choose n i : ℝ) * x ^ i / (n : ℝ) ^ i) *
        ∑ j ∈ Finset.range (i + 1),
          (-1 : ℝ) ^ (i - j) * (Nat.choose i j : ℝ) * (j : ℝ) ^ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hchoose_prod j hj, div_pow]
    ring
  rw [hinner, alternating_choose_pow_eq i i le_rfl, hchoose_ni]
  simp only [↓reduceIte]
  have hifac : (i.factorial : ℝ) ≠ 0 := by positivity
  field_simp [hifac]

end BinomialPolynomials

/-! ### Finite-sample MGF bound $f(x) = \frac{1}{1 - x}$ (Proposition II.3) -/

section BinomialMGFBound

private lemma multinomial_finTwo_pair (i m : ℕ) :
    Nat.multinomial Finset.univ (![i, m] : Fin 2 → ℕ) = (i + m).choose i := by
  have huniv : (Finset.univ : Finset (Fin 2)) = insert 0 {1} := by decide
  rw [huniv, Nat.multinomial_insert (by decide), Nat.multinomial_singleton]
  simp

/-- Exact binomial sum expansion of the MGF of `empiricalKLDiv` on `binomialSimplex p`. -/
theorem mgf_empiricalKLDiv_binomialSimplex_eq_sum {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ) :
    mgf (empiricalKLDiv n (binomialSimplex p)) (multinomialMeasure n (binomialSimplex p)) t =
      ∑ i ∈ Finset.range (n + 1),
        (Nat.choose n i : ℝ) * p ^ i * (1 - p) ^ (n - i) *
          Real.exp (t * binaryKLDiv ((i : ℝ) / (n : ℝ)) p) := by
  rw [mgf_empiricalKLDiv_eq_sum]
  symm
  refine Finset.sum_nbij (fun i ↦ (![i, n - i] : Fin 2 → ℕ)) ?_ ?_ ?_ ?_
  · intro i hi
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp only [Finset.mem_piAntidiag, Finset.mem_univ, implies_true, and_true, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    omega
  · intro i₁ _ i₂ _ heq
    have h0 := congrFun heq 0
    simpa using h0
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
    have hsum : ∑ j : Fin 2, (![i, n - i] : Fin 2 → ℕ) j = n := by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      omega
    have hkl := empiricalKLDiv_binomialSimplex_eq_binaryKLDiv hn hp0 hp1 hsum
    simp only [Matrix.cons_val_zero] at hkl
    rw [hkl, multinomialWeightReal_def, multinomial_finTwo_pair, Nat.add_sub_of_le hi_le,
      Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      binomialSimplex_apply_zero hp0 hp1, binomialSimplex_apply_one hp0 hp1]
    ring

private lemma binomial_term_le_rPoly_term {n i : ℕ} (hn : 1 ≤ n) (hi : i ≤ n)
    {x p : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (Nat.choose n i : ℝ) * p ^ i * (1 - p) ^ (n - i) *
        Real.exp (x * (n : ℝ) * binaryKLDiv ((i : ℝ) / (n : ℝ)) p) ≤
      (Nat.choose n i : ℝ) * ((1 - x) * p + (i : ℝ) * x / (n : ℝ)) ^ i *
        (1 - (1 - x) * p - (i : ℝ) * x / (n : ℝ)) ^ (n - i) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have h1x_pos : 0 < 1 - x := sub_pos.mpr hx1
  have hqi_nn : 0 ≤ (i : ℝ) / (n : ℝ) := by positivity
  have hqi_le : (i : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hi)
  have hq_nn : 0 ≤ (1 - x) * p + (i : ℝ) * x / (n : ℝ) := by positivity
  have h1q_nn : 0 ≤ 1 - (1 - x) * p - (i : ℝ) * x / (n : ℝ) := by
    have hix_le : (i : ℝ) * x / (n : ℝ) ≤ x := by
      rw [mul_comm, mul_div_assoc]
      exact mul_le_of_le_one_right hx0 hqi_le
    nlinarith
  have hchoose_nn : (0 : ℝ) ≤ (Nat.choose n i : ℝ) := Nat.cast_nonneg _
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · rcases eq_or_ne i 0 with rfl | hi0
    · simp [binaryKLDiv_self]
    · simp only [zero_pow hi0, mul_zero, zero_mul]
      have hq0 : 0 ≤ 0 + (i : ℝ) * x / (n : ℝ) := by positivity
      exact mul_nonneg (mul_nonneg hchoose_nn (pow_nonneg hq0 i))
        (pow_nonneg (by simpa only [mul_zero, sub_zero] using h1q_nn) (n - i))
  · rcases eq_or_lt_of_le hp1 with rfl | hp_lt1
    · rcases eq_or_ne i n with hin | hin
      · subst i
        simp [div_self hn_ne, mul_div_cancel_left₀ x hn_ne, binaryKLDiv_self]
      · have hsub0 : n - i ≠ 0 := by omega
        simp only [sub_self, zero_pow hsub0, mul_zero, zero_mul]
        exact mul_nonneg (mul_nonneg hchoose_nn (pow_nonneg hq_nn i)) (pow_nonneg h1q_nn (n - i))
    · have h1p_pos : 0 < 1 - p := sub_pos.mpr hp_lt1
      rcases eq_or_ne i 0 with rfl | hi0
      · simp only [Nat.cast_zero, zero_div, binaryKLDiv_zero_left, zero_mul, sub_zero,
          Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero, add_zero]
        have hexp : Real.exp (x * (n : ℝ) * -Real.log (1 - p)) =
            (1 - p) ^ (-x * (n : ℝ)) := by
          rw [Real.rpow_def_of_pos h1p_pos]
          congr 1
          ring
        rw [hexp, ← Real.rpow_natCast (1 - p) n, ← Real.rpow_add h1p_pos]
        have hexp_eq : (n : ℝ) + -x * (n : ℝ) = (1 - x) * (n : ℝ) := by ring
        rw [hexp_eq, Real.rpow_mul h1p_pos.le, Real.rpow_natCast]
        refine pow_le_pow_left₀ (Real.rpow_nonneg h1p_pos.le _) ?_ n
        have hamgm := Real.geom_mean_le_arith_mean2_weighted h1x_pos.le hx0 h1p_pos.le
          zero_le_one (sub_add_cancel 1 x)
        rw [Real.one_rpow, mul_one] at hamgm
        linarith
      · rcases eq_or_ne i n with hin | hin
        · subst i
          simp only [div_self hn_ne, mul_div_cancel_left₀ x hn_ne, binaryKLDiv_one_left,
            Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one]
          have hexp : Real.exp (x * (n : ℝ) * -Real.log p) = p ^ (-x * (n : ℝ)) := by
            rw [Real.rpow_def_of_pos hp_pos]
            congr 1
            ring
          rw [hexp, ← Real.rpow_natCast p n, ← Real.rpow_add hp_pos]
          have hexp_eq : (n : ℝ) + -x * (n : ℝ) = (1 - x) * (n : ℝ) := by ring
          rw [hexp_eq, Real.rpow_mul hp_pos.le, Real.rpow_natCast]
          refine pow_le_pow_left₀ (Real.rpow_nonneg hp_pos.le _) ?_ n
          have hamgm := Real.geom_mean_le_arith_mean2_weighted h1x_pos.le hx0 hp_pos.le
            zero_le_one (sub_add_cancel 1 x)
          rw [Real.one_rpow, mul_one] at hamgm
          linarith
        · have hi_lt : i < n := lt_of_le_of_ne hi hin
          have hqi_pos : 0 < (i : ℝ) / (n : ℝ) := div_pos (Nat.cast_pos.mpr (by omega)) hn_pos
          have h1qi_eq : 1 - (i : ℝ) / (n : ℝ) = ((n - i : ℕ) : ℝ) / (n : ℝ) := by
            rw [Nat.cast_sub hi, sub_div, div_self hn_ne]
          have h1qi_pos : 0 < 1 - (i : ℝ) / (n : ℝ) := by
            rw [h1qi_eq]
            exact div_pos (Nat.cast_pos.mpr (by omega)) hn_pos
          have hr1_pos : 0 < ((i : ℝ) / (n : ℝ)) / p := div_pos hqi_pos hp_pos
          have hr2_pos : 0 < (1 - (i : ℝ) / (n : ℝ)) / (1 - p) := div_pos h1qi_pos h1p_pos
          have harg : x * (n : ℝ) * binaryKLDiv ((i : ℝ) / (n : ℝ)) p =
              Real.log (((i : ℝ) / (n : ℝ)) / p) * (x * (i : ℝ)) +
                Real.log ((1 - (i : ℝ) / (n : ℝ)) / (1 - p)) * (x * ((n - i : ℕ) : ℝ)) := by
            rw [binaryKLDiv_def, h1qi_eq]
            field_simp [hn_ne]
          have hfac1 : p ^ i * (((i : ℝ) / (n : ℝ)) ^ (x * (i : ℝ)) / p ^ (x * (i : ℝ))) =
              (p ^ (1 - x) * ((i : ℝ) / (n : ℝ)) ^ x) ^ i := by
            calc
              p ^ i * (((i : ℝ) / (n : ℝ)) ^ (x * (i : ℝ)) / p ^ (x * (i : ℝ)))
                = (p ^ (i : ℝ) / p ^ (x * (i : ℝ))) * ((i : ℝ) / (n : ℝ)) ^ (x * (i : ℝ)) := by
                    rw [Real.rpow_natCast]
                    ring
              _ = p ^ ((i : ℝ) - x * (i : ℝ)) * ((i : ℝ) / (n : ℝ)) ^ (x * (i : ℝ)) := by
                    rw [← Real.rpow_sub hp_pos]
              _ = (p ^ (1 - x)) ^ (i : ℝ) * (((i : ℝ) / (n : ℝ)) ^ x) ^ (i : ℝ) := by
                    have he1 : (i : ℝ) - x * (i : ℝ) = (1 - x) * (i : ℝ) := by ring
                    rw [he1, Real.rpow_mul hp_pos.le, Real.rpow_mul hqi_nn]
              _ = (p ^ (1 - x) * ((i : ℝ) / (n : ℝ)) ^ x) ^ i := by
                    rw [Real.rpow_natCast, Real.rpow_natCast, ← mul_pow]
          have hfac2 : (1 - p) ^ (n - i) *
              ((1 - (i : ℝ) / (n : ℝ)) ^ (x * ((n - i : ℕ) : ℝ)) /
                (1 - p) ^ (x * ((n - i : ℕ) : ℝ))) =
              ((1 - p) ^ (1 - x) * (1 - (i : ℝ) / (n : ℝ)) ^ x) ^ (n - i) := by
            calc
              (1 - p) ^ (n - i) *
                  ((1 - (i : ℝ) / (n : ℝ)) ^ (x * ((n - i : ℕ) : ℝ)) /
                    (1 - p) ^ (x * ((n - i : ℕ) : ℝ)))
                = ((1 - p) ^ ((n - i : ℕ) : ℝ) / (1 - p) ^ (x * ((n - i : ℕ) : ℝ))) *
                    (1 - (i : ℝ) / (n : ℝ)) ^ (x * ((n - i : ℕ) : ℝ)) := by
                    rw [Real.rpow_natCast]
                    ring
              _ = (1 - p) ^ (((n - i : ℕ) : ℝ) - x * ((n - i : ℕ) : ℝ)) *
                    (1 - (i : ℝ) / (n : ℝ)) ^ (x * ((n - i : ℕ) : ℝ)) := by
                    rw [← Real.rpow_sub h1p_pos]
              _ = ((1 - p) ^ (1 - x)) ^ ((n - i : ℕ) : ℝ) *
                    ((1 - (i : ℝ) / (n : ℝ)) ^ x) ^ ((n - i : ℕ) : ℝ) := by
                    have he1 : ((n - i : ℕ) : ℝ) - x * ((n - i : ℕ) : ℝ) =
                        (1 - x) * ((n - i : ℕ) : ℝ) := by ring
                    rw [he1, Real.rpow_mul h1p_pos.le, Real.rpow_mul h1qi_pos.le]
              _ = ((1 - p) ^ (1 - x) * (1 - (i : ℝ) / (n : ℝ)) ^ x) ^ (n - i) := by
                    rw [Real.rpow_natCast, Real.rpow_natCast, ← mul_pow]
          have hprod_eq :
              (Nat.choose n i : ℝ) * p ^ i * (1 - p) ^ (n - i) *
                Real.exp (x * (n : ℝ) * binaryKLDiv ((i : ℝ) / (n : ℝ)) p) =
              (Nat.choose n i : ℝ) *
                ((p ^ (1 - x) * ((i : ℝ) / (n : ℝ)) ^ x) ^ i *
                  ((1 - p) ^ (1 - x) * (1 - (i : ℝ) / (n : ℝ)) ^ x) ^ (n - i)) := by
            rw [harg, Real.exp_add, ← Real.rpow_def_of_pos hr1_pos,
              ← Real.rpow_def_of_pos hr2_pos,
              Real.div_rpow hqi_nn hp_pos.le, Real.div_rpow h1qi_pos.le h1p_pos.le,
              ← hfac1, ← hfac2]
            ring
          rw [hprod_eq]
          have ham1 := Real.geom_mean_le_arith_mean2_weighted h1x_pos.le hx0 hp_pos.le hqi_nn
            (sub_add_cancel 1 x)
          have ham2 := Real.geom_mean_le_arith_mean2_weighted h1x_pos.le hx0 h1p_pos.le
            h1qi_pos.le (sub_add_cancel 1 x)
          have hpow1 : (p ^ (1 - x) * ((i : ℝ) / (n : ℝ)) ^ x) ^ i ≤
              ((1 - x) * p + (i : ℝ) * x / (n : ℝ)) ^ i := by
            refine pow_le_pow_left₀ (by positivity) ?_ i
            linarith [show x * ((i : ℝ) / (n : ℝ)) = (i : ℝ) * x / (n : ℝ) by ring]
          have hpow2 : ((1 - p) ^ (1 - x) * (1 - (i : ℝ) / (n : ℝ)) ^ x) ^ (n - i) ≤
              (1 - (1 - x) * p - (i : ℝ) * x / (n : ℝ)) ^ (n - i) := by
            refine pow_le_pow_left₀ (by positivity) ?_ (n - i)
            linarith [show x * ((i : ℝ) / (n : ℝ)) = (i : ℝ) * x / (n : ℝ) by ring]
          have hnonneg1 : 0 ≤ (p ^ (1 - x) * ((i : ℝ) / (n : ℝ)) ^ x) ^ i := by positivity
          have hnonneg2 : 0 ≤ ((1 - p) ^ (1 - x) * (1 - (i : ℝ) / (n : ℝ)) ^ x) ^ (n - i) := by
            positivity
          exact (mul_le_mul_of_nonneg_left
            (mul_le_mul hpow1 hpow2 hnonneg2 (pow_nonneg hq_nn i)) hchoose_nn).trans_eq
            (mul_assoc _ _ _).symm

private lemma factorial_le_pow_mul_factorial (n i : ℕ) (hi : i ≤ n) :
    n.factorial ≤ n ^ i * (n - i).factorial := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hprev := ih (Nat.le_of_succ_le hi)
    have hsub : n - i = (n - (i + 1)) + 1 := by omega
    have hfac : (n - i).factorial ≤ n * (n - (i + 1)).factorial := by
      rw [hsub, Nat.factorial_succ]
      exact Nat.mul_le_mul_right _ (by omega)
    calc
      n.factorial ≤ n ^ i * (n - i).factorial := hprev
      _ ≤ n ^ i * (n * (n - (i + 1)).factorial) := Nat.mul_le_mul_left _ hfac
      _ = n ^ (i + 1) * (n - (i + 1)).factorial := by
            rw [pow_succ']
            ring

private lemma geom_sum_le_inv_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (m : ℕ) :
    ∑ i ∈ Finset.range m, x ^ i ≤ 1 / (1 - x) := by
  rw [geom_sum_eq hx1.ne m]
  have h1x_pos : 0 < 1 - x := sub_pos.mpr hx1
  have hrewrite : (x ^ m - 1) / (x - 1) = (1 - x ^ m) / (1 - x) := by
    have hneg1 : x ^ m - 1 = -(1 - x ^ m) := by ring
    have hneg2 : x - 1 = -(1 - x) := by ring
    rw [hneg1, hneg2, neg_div_neg_eq]
  rw [hrewrite]
  exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hx0 m)) h1x_pos.le

/-- Proposition II.3: The function $f(x) = \frac{1}{1 - x}$ is a
sample-independent MGF bound for the binomial KL divergence. -/
theorem isSampleIndepBinomialKLMGFBound_inv_one_sub :
    IsSampleIndepBinomialKLMGFBound (fun x ↦ 1 / (1 - x)) := by
  rw [isSampleIndepBinomialKLMGFBound_def]
  intro n hn t ht0 htn p hp0 hp1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  set x : ℝ := t / (n : ℝ)
  have hx0 : 0 ≤ x := div_nonneg ht0 hn_pos.le
  have hx1 : x < 1 := (div_lt_one hn_pos).mpr htn
  have ht_eq : t = x * (n : ℝ) := (div_mul_cancel₀ t hn_ne).symm
  rw [mgf_empiricalKLDiv_binomialSimplex_eq_sum hn hp0 hp1]
  have hle_g :
      (∑ i ∈ Finset.range (n + 1),
        (Nat.choose n i : ℝ) * p ^ i * (1 - p) ^ (n - i) *
          Real.exp (t * binaryKLDiv ((i : ℝ) / (n : ℝ)) p)) ≤
      gPoly n p x := by
    rw [gPoly_def, rPoly_def]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [ht_eq]
    exact binomial_term_le_rPoly_term hn hi_le hx0 hx1 hp0 hp1
  have hg_le : gPoly n p x ≤ 1 / (1 - x) := by
    rw [gPoly_eq_sum_factorial]
    refine le_trans (Finset.sum_le_sum fun i hi ↦ ?_) (geom_sum_le_inv_one_sub hx0 hx1 (n + 1))
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hcoeff : (n.factorial : ℝ) / ((n : ℝ) ^ i * ((n - i).factorial : ℝ)) ≤ 1 := by
      refine div_le_one_of_le₀ ?_ (by positivity)
      exact_mod_cast factorial_le_pow_mul_factorial n i hi_le
    exact mul_le_of_le_one_left (pow_nonneg hx0 i) hcoeff
  exact le_trans hle_g hg_le

end BinomialMGFBound

end Papers.arxiv_1904_02291

end

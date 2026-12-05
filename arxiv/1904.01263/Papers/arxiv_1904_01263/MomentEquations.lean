module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolay Kazimirow, "On some estimates for
   Erd\"os-R\`enyi random graph", arXiv:1904.01263, https://arxiv.org/abs/1904.01263. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1904_01263.BasicRelations
public import Papers.arxiv_1904_01263.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Section 3: SG-Function Identities and Differential Equations for Factorial Moments

Formalizes Section 3 (*Several Equations*, Lemmas 8–12) and the SG-function recurrence used in
Section 5.2 (`main.tex:611-614`) of Nikolay Kazimirow, *On some estimates for Erdős–Rényi random
graph* (`arXiv:1904.01263v1`):

1. **Lemma 8 (`main.tex:338-343`)**: $M_s = A B^s$ for all $s \ge 0$, and $E = A B$.
2. **Lemma 9 (`main.tex:358-365`)**: $M_s = \mathcal{M}_s + s \mathcal{M}_{s-1}$
   for $s \ge 1$ and $\frac{(-1)^s}{s!} \mathcal{M}_s = \sum_{k=0}^s \frac{(-1)^k}{k!} M_k$.
3. **Lemma 10 (`main.tex:373-378`)**: $x$-derivative equations for $M_s$ and
   $\mathcal{M}_s$, in particular $\mathcal{M}_s' = B' M_s$.
4. **Lemma 11 (*Derivative Relationship Formula*, `main.tex:381-385`)**:
   $\widehat{R} = R'_q + \frac{x^2}{2q} R''$ for any differentiable SG-function family $R(x, q)$.
5. **Lemma 12 (`main.tex:389-394`)**: $\widehat{M}_s$ and
   $\widehat{\mathcal{M}}_s$ expressed via $B'$, $M_{s-1}$, $M_{s-2}$, $\mathcal{M}_{s-1}$, and
   $\mathcal{M}_{s-2}$.
6. **Section 5.2 moment recurrence (`main.tex:611-614`)**:
   $x \mathcal{M}_{s+1}' = B x \mathcal{M}_s'$ and its coefficient-level convolution recurrence for
   $\mathsf{E}(\nu_n - 1)^{\underline{s+1}}$.

## Main declarations

- `Papers.arxiv_1904_01263.sgM_eq_sgA_mul_sgB_pow`,
  `Papers.arxiv_1904_01263.sgE_eq_sgA_mul_sgB`
- `Papers.arxiv_1904_01263.compFactorialMomentPoly_eq_add_compSubOneFactorialMomentPoly`,
  `Papers.arxiv_1904_01263.sgM_eq_sgCalM_add`,
  `Papers.arxiv_1904_01263.sgCalM_eq_sum_sgM`
- `Papers.arxiv_1904_01263.derivative_sgM`,
  `Papers.arxiv_1904_01263.derivative_sgM_div_factorial`,
  `Papers.arxiv_1904_01263.derivative_sgCalM_eq_derivative_sgB_mul_sgM`,
  `Papers.arxiv_1904_01263.derivative_sgCalM_div_factorial`
- `Papers.arxiv_1904_01263.sgHat_eq_sgDerivQ_add`,
  `Papers.arxiv_1904_01263.differentiable_componentProbPoly`,
  `Papers.arxiv_1904_01263.differentiable_connectedProbPoly`,
  `Papers.arxiv_1904_01263.differentiable_compFactorialMomentPoly`,
  `Papers.arxiv_1904_01263.differentiable_compSubOneFactorialMomentPoly`
- `Papers.arxiv_1904_01263.sgHat_sgM_div_factorial_eq_deriv`,
  `Papers.arxiv_1904_01263.sgHat_sgM_div_factorial`,
  `Papers.arxiv_1904_01263.sgHat_sgCalM_eq`,
  `Papers.arxiv_1904_01263.sgHat_sgCalM_div_factorial_eq_sgM`,
  `Papers.arxiv_1904_01263.sgHat_sgCalM_div_factorial_eq_deriv`,
  `Papers.arxiv_1904_01263.sgHat_sgCalM_div_factorial`
- `Papers.arxiv_1904_01263.X_mul_derivative_sgCalM_succ`,
  `Papers.arxiv_1904_01263.compSubOneFactorialMomentPoly_succ_recurrence`

## Source correspondence

`main.tex` (`arXiv:1904.01263v1`):
- Section 3 (*Several Equations*, lines 336–414): Lemmas 8–12.
- Section 5.2 (lines 611–614): recurrence for $\mathsf{E}(\nu_n - 1)^{\underline{s}}$.
-/

public section

namespace Papers.arxiv_1904_01263

open Polynomial
open scoped BigOperators Nat

/-! ### 1. Lemma 8: $M_s = A B^s$ and $E = A B$ (`main.tex:338-355`) -/

private lemma derivative_C_mul' (c : ℝ) (F : PowerSeries ℝ) :
    PowerSeries.derivative (PowerSeries.C c * F) =
      PowerSeries.C c * PowerSeries.derivative F := by
  ext n
  simp only [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul]
  ring

private lemma coeff_sgB_pow_of_lt {k n : ℕ} (h : n < k) (q : ℝ) :
    PowerSeries.coeff n ((sgB q) ^ k) = 0 := by
  by_cases hq : q = 0
  · subst hq
    have hB : sgB 0 = PowerSeries.X := by
      ext m
      rcases m with _ | _ | m
      · simp [sgB_def]
      · simp [sgB_def, coeff_sgSeries, connectedProbPoly_one]
      · have hch : 0 < (m + 2).choose 2 := by
          rw [Nat.choose_two_right]
          have hsub : m + 2 - 1 = m + 1 := by omega
          rw [hsub]
          exact Nat.div_pos (by nlinarith) (by decide)
        rw [sgB_def, coeff_sgSeries, zero_pow hch.ne', mul_zero, div_zero, PowerSeries.coeff_X]
        simp
    rw [hB, PowerSeries.coeff_X_pow]
    simp [show n ≠ k by omega]
  · have hBs := sgBs_eq_div_factorial_mul_sgB_pow k hq
    have hcoeff := congrArg (PowerSeries.coeff n) hBs
    rw [sgBs_def, coeff_sgSeries, componentProbPoly_of_gt h, zero_div,
      PowerSeries.coeff_C_mul] at hcoeff
    have hfac : (1 : ℝ) / (k.factorial : ℝ) ≠ 0 :=
      one_div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
    exact (mul_eq_zero.mp hcoeff.symm).resolve_left hfac

private lemma coeff_sgA_eq_sum_sgB_pow (n : ℕ) {q : ℝ} (hq : q ≠ 0) :
    PowerSeries.coeff n (sgA q) =
      ∑ k ∈ Finset.range (n + 1), (1 / (k.factorial : ℝ)) * PowerSeries.coeff n ((sgB q) ^ k) := by
  have hsum : sgA q = sgSeries q (fun m ↦ ∑ k ∈ Finset.range (m + 1), componentProbPoly m k q) := by
    ext m
    rw [sgA_def, coeff_sgSeries, coeff_sgSeries, sum_componentProbPoly]
  rw [hsum, coeff_sgSeries, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hBs := congrArg (PowerSeries.coeff n) (sgBs_eq_div_factorial_mul_sgB_pow k hq)
  rw [sgBs_def, coeff_sgSeries, PowerSeries.coeff_C_mul] at hBs
  exact hBs

/-- **Lemma 8** (`main.tex:338-343`): For every $s \ge 0$ and $q \ne 0$, $M_s = A B^s$. -/
theorem sgM_eq_sgA_mul_sgB_pow (s : ℕ) {q : ℝ} (hq : q ≠ 0) :
    sgM s q = sgA q * (sgB q) ^ s := by
  ext n
  rw [sgM_def, coeff_sgSeries, compFactorialMomentPoly_def, Finset.sum_div]
  have hL :
      ∑ k ∈ Finset.range (n + 1),
          (descPochhammer ℝ s).eval (k : ℝ) * componentProbPoly n k q /
            ((n.factorial : ℝ) * q ^ n.choose 2) =
        ∑ k ∈ Finset.range (n + 1),
          (k.descFactorial s : ℝ) *
            ((1 / (k.factorial : ℝ)) * PowerSeries.coeff n ((sgB q) ^ k)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [descPochhammer_eval_eq_descFactorial, mul_div_assoc]
    have hBs := congrArg (PowerSeries.coeff n) (sgBs_eq_div_factorial_mul_sgB_pow k hq)
    rw [sgBs_def, coeff_sgSeries, PowerSeries.coeff_C_mul] at hBs
    rw [hBs]
  rw [hL]
  have hshift :
      ∑ k ∈ Finset.range (n + 1),
          (k.descFactorial s : ℝ) *
            ((1 / (k.factorial : ℝ)) * PowerSeries.coeff n ((sgB q) ^ k)) =
        ∑ j ∈ Finset.range (n + 1),
          (1 / (j.factorial : ℝ)) * PowerSeries.coeff n ((sgB q) ^ (j + s)) := by
    by_cases hsn : s ≤ n
    · have hsplit :
          Finset.range (n + 1) =
            Finset.range s ∪ Finset.Ico s (n + 1) := by
        ext k
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
        omega
      have hdisj1 : Disjoint (Finset.range s) (Finset.Ico s (n + 1)) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [Finset.mem_range, Finset.mem_Ico] at hk1 hk2
        omega
      have hzero :
          ∑ k ∈ Finset.range s,
              (k.descFactorial s : ℝ) *
                ((1 / (k.factorial : ℝ)) * PowerSeries.coeff n ((sgB q) ^ k)) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [Nat.descFactorial_of_lt (Finset.mem_range.mp hk)]
        simp
      have hsplit2 :
          Finset.range (n + 1) =
            Finset.range (n + 1 - s) ∪ Finset.Ico (n + 1 - s) (n + 1) := by
        ext j
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
        omega
      have hdisj2 : Disjoint (Finset.range (n + 1 - s)) (Finset.Ico (n + 1 - s) (n + 1)) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2
        omega
      have hzero2 :
          ∑ j ∈ Finset.Ico (n + 1 - s) (n + 1),
              (1 / (j.factorial : ℝ)) * PowerSeries.coeff n ((sgB q) ^ (j + s)) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [Finset.mem_Ico] at hj
        rw [coeff_sgB_pow_of_lt (by omega), mul_zero]
      conv_lhs => rw [hsplit, Finset.sum_union hdisj1, hzero, zero_add]
      conv_rhs => rw [hsplit2, Finset.sum_union hdisj2, hzero2, add_zero]
      refine Finset.sum_bij (fun k _ ↦ k - s) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢
        omega
      · intro k₁ hk₁ k₂ hk₂ heq
        simp only [Finset.mem_Ico] at hk₁ hk₂
        omega
      · intro j hj
        refine ⟨j + s, ?_, by omega⟩
        simp only [Finset.mem_range, Finset.mem_Ico] at hj ⊢
        omega
      · intro k hk
        simp only [Finset.mem_Ico] at hk
        have hks : k - s + s = k := Nat.sub_add_cancel hk.1
        have hfac : k.descFactorial s * (k - s).factorial = k.factorial := by
          rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm s.factorial,
            Nat.choose_mul_factorial_mul_factorial hk.1]
        have hfacR : (k.descFactorial s : ℝ) * ((k - s).factorial : ℝ) = (k.factorial : ℝ) := by
          exact_mod_cast hfac
        have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        have hksf : ((k - s).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - s))
        rw [hks, ← mul_assoc]
        congr 1
        field_simp [hkf, hksf]
        linarith
    · have hL0 :
          ∑ k ∈ Finset.range (n + 1),
              (k.descFactorial s : ℝ) *
                ((1 / (k.factorial : ℝ)) * PowerSeries.coeff n ((sgB q) ^ k)) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [Nat.descFactorial_of_lt (by have := Finset.mem_range.mp hk; omega)]
        simp
      have hR0 :
          ∑ j ∈ Finset.range (n + 1),
              (1 / (j.factorial : ℝ)) * PowerSeries.coeff n ((sgB q) ^ (j + s)) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [coeff_sgB_pow_of_lt (by omega), mul_zero]
      rw [hL0, hR0]
  rw [hshift]
  have htrunc :
      PowerSeries.coeff n (sgA q * (sgB q) ^ s) =
        PowerSeries.coeff n
          ((∑ j ∈ Finset.range (n + 1), PowerSeries.C (1 / (j.factorial : ℝ)) * (sgB q) ^ j) *
            (sgB q) ^ s) := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    congr 1
    rw [Finset.mem_antidiagonal] at hp
    rw [coeff_sgA_eq_sum_sgB_pow p.1 hq, map_sum]
    have hsub : Finset.range (p.1 + 1) ⊆ Finset.range (n + 1) :=
      Finset.range_mono (by omega)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [PowerSeries.coeff_C_mul]
    · intro j _ hjnot
      rw [PowerSeries.coeff_C_mul, coeff_sgB_pow_of_lt (by
        simp only [Finset.mem_range] at hjnot; omega), mul_zero]
  rw [htrunc, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_assoc, ← pow_add, PowerSeries.coeff_C_mul]

/-- **Lemma 8 (particular case)** (`main.tex:342`): For $q \ne 0$, $E = A B$. -/
theorem sgE_eq_sgA_mul_sgB {q : ℝ} (hq : q ≠ 0) :
    sgE q = sgA q * sgB q := by
  simpa [sgM_one] using sgM_eq_sgA_mul_sgB_pow 1 hq

/-! ### 2. Lemma 9: Relation Between $M_s$ and $\mathcal{M}_s$ (`main.tex:357-372`) -/

private lemma descPochhammer_eval_eq_sub_one_add (s : ℕ) (x : ℝ) :
    (descPochhammer ℝ (s + 1)).eval x =
      (descPochhammer ℝ (s + 1)).eval (x - 1) +
        ((s + 1 : ℕ) : ℝ) * (descPochhammer ℝ s).eval (x - 1) := by
  have h1 : (descPochhammer ℝ (s + 1)).eval x = x * (descPochhammer ℝ s).eval (x - 1) := by
    rw [descPochhammer_succ_left, eval_mul, eval_X, eval_comp, eval_sub, eval_X, eval_one]
  have h2 : (descPochhammer ℝ (s + 1)).eval (x - 1) =
      (x - 1 - (s : ℝ)) * (descPochhammer ℝ s).eval (x - 1) := by
    rw [descPochhammer_succ_right, eval_mul, eval_sub, eval_X, eval_natCast]
    ring
  rw [h1, h2]
  push_cast
  ring

/-- Pointwise identity underlying **Lemma 9** (`main.tex:369`):
$\mathsf{E}(\nu_n)^{\underline{s}} = \mathsf{E}(\nu_n - 1)^{\underline{s}} +
s \mathsf{E}(\nu_n - 1)^{\underline{s-1}}$ for $s \ge 1$. -/
theorem compFactorialMomentPoly_eq_add_compSubOneFactorialMomentPoly
    (n : ℕ) {s : ℕ} (hs : 1 ≤ s) (q : ℝ) :
    compFactorialMomentPoly n s q =
      compSubOneFactorialMomentPoly n s q +
        (s : ℝ) * compSubOneFactorialMomentPoly n (s - 1) q := by
  rcases s with _ | m
  · omega
  · simp only [Nat.add_sub_cancel, compFactorialMomentPoly_def, compSubOneFactorialMomentPoly_def]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [descPochhammer_eval_eq_sub_one_add m (k : ℝ)]
    ring

/-- **Lemma 9, Part 1** (`main.tex:360`): For $s \ge 1$,
$M_s = \mathcal{M}_s + s \mathcal{M}_{s-1}$. -/
theorem sgM_eq_sgCalM_add {s : ℕ} (hs : 1 ≤ s) (q : ℝ) :
    sgM s q = sgCalM s q + PowerSeries.C (s : ℝ) * sgCalM (s - 1) q := by
  ext n
  rw [sgM_def, sgCalM_def, sgCalM_def, map_add, PowerSeries.coeff_C_mul,
    coeff_sgSeries, coeff_sgSeries, coeff_sgSeries,
    compFactorialMomentPoly_eq_add_compSubOneFactorialMomentPoly n hs q]
  ring

/-- **Lemma 9, Part 2** (`main.tex:363`): For all $s \ge 0$ (in particular
$s \ge 1$), $\frac{(-1)^s}{s!} \mathcal{M}_s = \sum_{k=0}^s \frac{(-1)^k}{k!} M_k$. -/
theorem sgCalM_eq_sum_sgM (s : ℕ) (q : ℝ) :
    PowerSeries.C ((-1 : ℝ) ^ s / (s.factorial : ℝ)) * sgCalM s q =
      ∑ k ∈ Finset.range (s + 1), PowerSeries.C ((-1 : ℝ) ^ k / (k.factorial : ℝ)) * sgM k q := by
  induction s with
  | zero =>
    simp
  | succ m ih =>
    have hM := sgM_eq_sgCalM_add (s := m + 1) (by omega) q
    rw [Nat.add_sub_cancel] at hM
    rw [Finset.sum_range_succ, ← ih, hM, mul_add, ← mul_assoc, ← map_mul]
    have hfac : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; rfl
    have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hcancel :
        (-1 : ℝ) ^ m / (m.factorial : ℝ) +
          (-1 : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ) * ((m + 1 : ℕ) : ℝ) = 0 := by
      rw [hfac, pow_succ]
      field_simp [hmf, hm1]
      ring
    calc
      PowerSeries.C ((-1 : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) * sgCalM (m + 1) q
          = (PowerSeries.C ((-1 : ℝ) ^ m / (m.factorial : ℝ)) +
              PowerSeries.C (((-1 : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) * ((m + 1 : ℕ) : ℝ))) *
              sgCalM m q +
            PowerSeries.C ((-1 : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) * sgCalM (m + 1) q := by
        rw [← map_add, hcancel, map_zero, zero_mul, zero_add]
      _ = PowerSeries.C ((-1 : ℝ) ^ m / (m.factorial : ℝ)) * sgCalM m q +
          (PowerSeries.C ((-1 : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) * sgCalM (m + 1) q +
            PowerSeries.C ((-1 : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ) * ((m + 1 : ℕ) : ℝ)) *
              sgCalM m q) := by
        ring

/-! ### 3. Lemma 10: $x$-Derivative Equations for $M_s$ and $\mathcal{M}_s$ (`main.tex:373-378`) -/

private lemma derivative_pow_series (F : PowerSeries ℝ) (s : ℕ) :
    PowerSeries.derivative (F ^ (s + 1)) =
      PowerSeries.C ((s + 1 : ℕ) : ℝ) * F ^ s * PowerSeries.derivative F := by
  rw [PowerSeries.derivative_pow]
  simp only [Nat.add_sub_cancel]
  have hcast : ((s + 1 : ℕ) : PowerSeries ℝ) = PowerSeries.C ((s + 1 : ℕ) : ℝ) := by
    rw [map_natCast]
  rw [hcast]

/-- Unscaled form of **Lemma 10, Part 1** (`main.tex:375`):
For $s \ge 1$ and $q \ne 0$, $M_s' = B' (M_s + s M_{s-1})$. -/
theorem derivative_sgM {s : ℕ} (hs : 1 ≤ s) {q : ℝ} (hq : q ≠ 0) :
    PowerSeries.derivative (sgM s q) =
      PowerSeries.derivative (sgB q) *
        (sgM s q + PowerSeries.C (s : ℝ) * sgM (s - 1) q) := by
  rcases s with _ | m
  · omega
  · simp only [Nat.add_sub_cancel]
    rw [sgM_eq_sgA_mul_sgB_pow (m + 1) hq, sgM_eq_sgA_mul_sgB_pow m hq,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      derivative_sgA_eq_sgA_mul_derivative_sgB hq, derivative_pow_series]
    ring

private lemma inv_factorial_succ_mul (m : ℕ) :
    (((m + 1).factorial : ℝ)⁻¹) * ((m + 1 : ℕ) : ℝ) = (m.factorial : ℝ)⁻¹ := by
  rw [Nat.factorial_succ]; push_cast
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  field_simp [hm1, hmf]

/-- **Lemma 10, Part 1** (`main.tex:375`): For $s \ge 1$ and $q \ne 0$,
$\frac{M_s'}{s!} = B' \left(\frac{M_s}{s!} + \frac{M_{s-1}}{(s-1)!}\right)$. -/
theorem derivative_sgM_div_factorial {s : ℕ} (hs : 1 ≤ s) {q : ℝ} (hq : q ≠ 0) :
    PowerSeries.C ((s.factorial : ℝ)⁻¹) * PowerSeries.derivative (sgM s q) =
      PowerSeries.derivative (sgB q) *
        (PowerSeries.C ((s.factorial : ℝ)⁻¹) * sgM s q +
          PowerSeries.C (((s - 1).factorial : ℝ)⁻¹) * sgM (s - 1) q) := by
  rcases s with _ | m
  · omega
  · simp only [Nat.add_sub_cancel]
    rw [derivative_sgM (s := m + 1) (by omega) hq, Nat.add_sub_cancel]
    calc
      PowerSeries.C (((m + 1).factorial : ℝ)⁻¹) *
          (PowerSeries.derivative (sgB q) *
            (sgM (m + 1) q + PowerSeries.C ((m + 1 : ℕ) : ℝ) * sgM m q))
          = PowerSeries.derivative (sgB q) *
            (PowerSeries.C (((m + 1).factorial : ℝ)⁻¹) * sgM (m + 1) q +
              PowerSeries.C ((((m + 1).factorial : ℝ)⁻¹) * ((m + 1 : ℕ) : ℝ)) * sgM m q) := by
        rw [map_mul]; ring
      _ = PowerSeries.derivative (sgB q) *
            (PowerSeries.C (((m + 1).factorial : ℝ)⁻¹) * sgM (m + 1) q +
              PowerSeries.C ((m.factorial : ℝ)⁻¹) * sgM m q) := by
        rw [inv_factorial_succ_mul]

/-- **Lemma 10, Part 2** (unscaled, `main.tex:376`):
For all $s \ge 0$ and $q \ne 0$, $\mathcal{M}_s' = B' M_s$. -/
theorem derivative_sgCalM_eq_derivative_sgB_mul_sgM (s : ℕ) {q : ℝ} (hq : q ≠ 0) :
    PowerSeries.derivative (sgCalM s q) = PowerSeries.derivative (sgB q) * sgM s q := by
  induction s with
  | zero =>
    rw [sgCalM_zero, sgM_zero, derivative_sgA_eq_sgA_mul_derivative_sgB hq, mul_comm]
  | succ m ih =>
    have hM := sgM_eq_sgCalM_add (s := m + 1) (by omega) q
    rw [Nat.add_sub_cancel] at hM
    have hderiv : PowerSeries.derivative (sgM (m + 1) q) =
        PowerSeries.derivative (sgCalM (m + 1) q) +
          PowerSeries.C ((m + 1 : ℕ) : ℝ) * PowerSeries.derivative (sgCalM m q) := by
      rw [hM, map_add, derivative_C_mul']
    have h1 := derivative_sgM (s := m + 1) (by omega) hq
    rw [Nat.add_sub_cancel] at h1
    rw [ih] at hderiv
    have heq : PowerSeries.derivative (sgCalM (m + 1) q) +
        PowerSeries.C ((m + 1 : ℕ) : ℝ) * (PowerSeries.derivative (sgB q) * sgM m q) =
        PowerSeries.derivative (sgB q) * sgM (m + 1) q +
          PowerSeries.C ((m + 1 : ℕ) : ℝ) * (PowerSeries.derivative (sgB q) * sgM m q) := by
      rw [← hderiv, h1]; ring
    exact add_right_cancel heq

/-- **Lemma 10, Part 2** (`main.tex:376`): For $s \ge 1$ and $q \ne 0$,
$\frac{\mathcal{M}_s'}{s!} = B' \left(\frac{\mathcal{M}_s}{s!} +
\frac{\mathcal{M}_{s-1}}{(s-1)!}\right) = B' \frac{M_s}{s!}$. -/
theorem derivative_sgCalM_div_factorial {s : ℕ} (hs : 1 ≤ s) {q : ℝ} (hq : q ≠ 0) :
    PowerSeries.C ((s.factorial : ℝ)⁻¹) * PowerSeries.derivative (sgCalM s q) =
      PowerSeries.derivative (sgB q) *
        (PowerSeries.C ((s.factorial : ℝ)⁻¹) * sgCalM s q +
          PowerSeries.C (((s - 1).factorial : ℝ)⁻¹) * sgCalM (s - 1) q) ∧
    PowerSeries.C ((s.factorial : ℝ)⁻¹) * PowerSeries.derivative (sgCalM s q) =
      PowerSeries.derivative (sgB q) * (PowerSeries.C ((s.factorial : ℝ)⁻¹) * sgM s q) := by
  have h2 : PowerSeries.C ((s.factorial : ℝ)⁻¹) * PowerSeries.derivative (sgCalM s q) =
      PowerSeries.derivative (sgB q) * (PowerSeries.C ((s.factorial : ℝ)⁻¹) * sgM s q) := by
    rw [derivative_sgCalM_eq_derivative_sgB_mul_sgM s hq]; ring
  refine ⟨?_, h2⟩
  rcases s with _ | m
  · omega
  · simp only [Nat.add_sub_cancel] at h2 ⊢
    have hM := sgM_eq_sgCalM_add (s := m + 1) (by omega) q
    rw [Nat.add_sub_cancel] at hM
    rw [h2, hM]
    calc
      PowerSeries.derivative (sgB q) *
          (PowerSeries.C (((m + 1).factorial : ℝ)⁻¹) *
            (sgCalM (m + 1) q + PowerSeries.C ((m + 1 : ℕ) : ℝ) * sgCalM m q))
          = PowerSeries.derivative (sgB q) *
            (PowerSeries.C (((m + 1).factorial : ℝ)⁻¹) * sgCalM (m + 1) q +
              PowerSeries.C ((((m + 1).factorial : ℝ)⁻¹) * ((m + 1 : ℕ) : ℝ)) * sgCalM m q) := by
        rw [map_mul]; ring
      _ = PowerSeries.derivative (sgB q) *
            (PowerSeries.C (((m + 1).factorial : ℝ)⁻¹) * sgCalM (m + 1) q +
              PowerSeries.C ((m.factorial : ℝ)⁻¹) * sgCalM m q) := by
        rw [inv_factorial_succ_mul]

/-! ### 4. Lemma 11: Derivative Relationship Formula (`main.tex:380-386`) -/

private lemma hasDerivAt_sgCoeff_fn {r : ℝ → ℝ} {q : ℝ} (hq : q ≠ 0) (hr : DifferentiableAt ℝ r q)
    (n : ℕ) :
    HasDerivAt (fun t ↦ r t / ((n.factorial : ℝ) * t ^ n.choose 2))
      (deriv r q / ((n.factorial : ℝ) * q ^ n.choose 2) -
        ((n.choose 2 : ℕ) : ℝ) * r q / ((n.factorial : ℝ) * q ^ (n.choose 2 + 1))) q := by
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hden : HasDerivAt (fun t : ℝ ↦ (n.factorial : ℝ) * t ^ n.choose 2)
      ((n.factorial : ℝ) * (((n.choose 2 : ℕ) : ℝ) * q ^ (n.choose 2 - 1))) q :=
    (hasDerivAt_pow (n.choose 2) q).const_mul (n.factorial : ℝ)
  have hden_ne : (n.factorial : ℝ) * q ^ n.choose 2 ≠ 0 := mul_ne_zero hfac (pow_ne_zero _ hq)
  have hquot := hr.hasDerivAt.div hden hden_ne
  refine hquot.congr_deriv ?_
  cases hch : n.choose 2 with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, mul_zero, sub_zero, pow_zero, mul_one, zero_div]
    field_simp [hfac]
  | succ m =>
    simp only [Nat.add_sub_cancel]
    have hqm : q ^ m ≠ 0 := pow_ne_zero _ hq
    rw [pow_succ, pow_succ]
    field_simp [hfac, hq, hqm]
    ring

/-- **Lemma 11 (Derivative Relationship Formula)** (`main.tex:381-385`):
If $r_n(q)$ is differentiable at $q \ne 0$ for all $n \ge 0$, then
$\widehat{R} = R'_q + \frac{x^2}{2q} R''$. -/
theorem sgHat_eq_sgDerivQ_add {r : ℕ → ℝ → ℝ} {q : ℝ} (hq : q ≠ 0)
    (hr : ∀ n, DifferentiableAt ℝ (r n) q) :
    sgHat r q =
      sgDerivQ r q +
        PowerSeries.C (1 / (2 * q)) * PowerSeries.X ^ 2 *
          PowerSeries.derivative (PowerSeries.derivative (sgSeries q (fun n ↦ r n q))) := by
  ext n
  rw [sgHat_def, coeff_sgSeries, map_add, coeff_sgDerivQ,
    (hasDerivAt_sgCoeff_fn hq (hr n) n).deriv]
  have hX2 : PowerSeries.C (1 / (2 * q)) * PowerSeries.X ^ 2 *
      PowerSeries.derivative (PowerSeries.derivative (sgSeries q (fun m ↦ r m q))) =
      PowerSeries.X * (PowerSeries.X *
        (PowerSeries.C (1 / (2 * q)) *
          PowerSeries.derivative (PowerSeries.derivative (sgSeries q (fun m ↦ r m q))))) := by
    ring
  rw [hX2]
  rcases n with _ | _ | m
  · simp
  · simp
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_derivative, PowerSeries.coeff_derivative, coeff_sgSeries]
    have hch : (((m + 2).choose 2 : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) / 2 := by
      have hsub : m + 2 - 1 = m + 1 := by omega
      have hnat : (m + 2).choose 2 * 2 = (m + 2) * (m + 1) := by
        rw [Nat.choose_two_right, hsub]
        exact Nat.div_mul_cancel (Nat.even_mul_pred_self (m + 2) |>.two_dvd)
      have hreal : (((m + 2).choose 2 : ℕ) : ℝ) * 2 = ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) := by
        exact_mod_cast hnat
      linarith
    have hfac : (((m + 2).factorial : ℝ)) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 2))
    have hqpow : q ^ (m + 2).choose 2 ≠ 0 := pow_ne_zero _ hq
    rw [hch, pow_succ]
    push_cast
    field_simp [hq, hfac, hqpow]
    ring

/-! ### 5. Differentiability of Moment Polynomials and Termwise $q$-Derivatives -/

/-- The component-count probability polynomial `componentProbPoly n s` is differentiable on `ℝ`. -/
theorem differentiable_componentProbPoly (n s : ℕ) :
    Differentiable ℝ (componentProbPoly n s) := by
  have heq : componentProbPoly n s = fun q : ℝ ↦
      ∑ k ∈ Finset.range (n.choose 2 + 1),
        (graphCount n k s : ℝ) * (1 - q) ^ k * q ^ (n.choose 2 - k) := by
    ext q; exact componentProbPoly_def n s q
  rw [heq]
  exact Differentiable.fun_sum fun k _ ↦
    (((differentiable_const (1 : ℝ)).sub differentiable_id).pow k |>.const_mul _).mul
      (differentiable_id.pow _)

/-- The connectivity probability polynomial `connectedProbPoly n` is differentiable on `ℝ`. -/
theorem differentiable_connectedProbPoly (n : ℕ) :
    Differentiable ℝ (connectedProbPoly n) := by
  have heq : connectedProbPoly n = componentProbPoly n 1 := by
    ext q; exact connectedProbPoly_eq_componentProbPoly_one n q
  rw [heq]
  exact differentiable_componentProbPoly n 1

/-- The factorial moment polynomial `compFactorialMomentPoly n s` is differentiable on `ℝ`. -/
theorem differentiable_compFactorialMomentPoly (n s : ℕ) :
    Differentiable ℝ (compFactorialMomentPoly n s) := by
  have heq : compFactorialMomentPoly n s = fun q : ℝ ↦
      ∑ k ∈ Finset.range (n + 1),
        (descPochhammer ℝ s).eval (k : ℝ) * componentProbPoly n k q := by
    ext q; exact compFactorialMomentPoly_def n s q
  rw [heq]
  exact Differentiable.fun_sum fun k _ ↦
    (differentiable_componentProbPoly n k).const_mul _

/-- The shifted factorial moment polynomial `compSubOneFactorialMomentPoly n s` is differentiable
on `ℝ`. -/
theorem differentiable_compSubOneFactorialMomentPoly (n s : ℕ) :
    Differentiable ℝ (compSubOneFactorialMomentPoly n s) := by
  have heq : compSubOneFactorialMomentPoly n s = fun q : ℝ ↦
      ∑ k ∈ Finset.range (n + 1),
        (descPochhammer ℝ s).eval ((k : ℝ) - 1) * componentProbPoly n k q := by
    ext q; exact compSubOneFactorialMomentPoly_def n s q
  rw [heq]
  exact Differentiable.fun_sum fun k _ ↦
    (differentiable_componentProbPoly n k).const_mul _

/-- Termwise $q$-derivative of a family of formal power series `F : ℝ → PowerSeries ℝ`. -/
private noncomputable def coeffDerivQ (F : ℝ → PowerSeries ℝ) (q : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n ↦ deriv (fun t ↦ PowerSeries.coeff n (F t)) q

private lemma coeff_coeffDerivQ (F : ℝ → PowerSeries ℝ) (q : ℝ) (n : ℕ) :
    PowerSeries.coeff n (coeffDerivQ F q) = deriv (fun t ↦ PowerSeries.coeff n (F t)) q := by
  simp [coeffDerivQ]

private lemma sgDerivQ_eq_coeffDerivQ (r : ℕ → ℝ → ℝ) (q : ℝ) :
    sgDerivQ r q = coeffDerivQ (fun t ↦ sgSeries t (fun m ↦ r m t)) q := by
  ext n
  simp [coeff_sgDerivQ, coeff_coeffDerivQ, coeff_sgSeries]

private lemma coeff_sgSeries_differentiableAt {r : ℕ → ℝ → ℝ} {q : ℝ} (hq : q ≠ 0)
    (hr : ∀ n, DifferentiableAt ℝ (r n) q) (n : ℕ) :
    DifferentiableAt ℝ (fun t ↦ PowerSeries.coeff n (sgSeries t (fun m ↦ r m t))) q := by
  simp_rw [coeff_sgSeries]
  exact (hasDerivAt_sgCoeff_fn hq (hr n) n).differentiableAt

private lemma coeffDerivQ_mul {F G : ℝ → PowerSeries ℝ} {q : ℝ}
    (hF : ∀ n, DifferentiableAt ℝ (fun t ↦ PowerSeries.coeff n (F t)) q)
    (hG : ∀ n, DifferentiableAt ℝ (fun t ↦ PowerSeries.coeff n (G t)) q) :
    coeffDerivQ (fun t ↦ F t * G t) q =
      coeffDerivQ F q * G q + F q * coeffDerivQ G q := by
  ext n
  rw [coeff_coeffDerivQ, map_add, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  have hfun : (fun t ↦ PowerSeries.coeff n (F t * G t)) =
      fun t ↦ ∑ p ∈ Finset.antidiagonal n,
        PowerSeries.coeff p.1 (F t) * PowerSeries.coeff p.2 (G t) := by
    ext t; exact PowerSeries.coeff_mul n (F t) (G t)
  rw [hfun]
  have hhas : HasDerivAt
      (fun t ↦ ∑ p ∈ Finset.antidiagonal n,
        PowerSeries.coeff p.1 (F t) * PowerSeries.coeff p.2 (G t))
      (∑ p ∈ Finset.antidiagonal n,
        (deriv (fun t ↦ PowerSeries.coeff p.1 (F t)) q * PowerSeries.coeff p.2 (G q) +
          PowerSeries.coeff p.1 (F q) * deriv (fun t ↦ PowerSeries.coeff p.2 (G t)) q)) q :=
    HasDerivAt.fun_sum fun p _ ↦ (hF p.1).hasDerivAt.mul (hG p.2).hasDerivAt
  rw [hhas.deriv, Finset.sum_add_distrib]
  simp_rw [coeff_coeffDerivQ]

private lemma differentiableAt_coeff_mul {F G : ℝ → PowerSeries ℝ} {q : ℝ}
    (hF : ∀ n, DifferentiableAt ℝ (fun t ↦ PowerSeries.coeff n (F t)) q)
    (hG : ∀ n, DifferentiableAt ℝ (fun t ↦ PowerSeries.coeff n (G t)) q) (n : ℕ) :
    DifferentiableAt ℝ (fun t ↦ PowerSeries.coeff n (F t * G t)) q := by
  have hfun : (fun t ↦ PowerSeries.coeff n (F t * G t)) =
      fun t ↦ ∑ p ∈ Finset.antidiagonal n,
        PowerSeries.coeff p.1 (F t) * PowerSeries.coeff p.2 (G t) := by
    ext t; exact PowerSeries.coeff_mul n (F t) (G t)
  rw [hfun]
  exact DifferentiableAt.fun_sum fun p _ ↦ (hF p.1).mul (hG p.2)

private lemma differentiableAt_coeff_pow {F : ℝ → PowerSeries ℝ} {q : ℝ}
    (hF : ∀ n, DifferentiableAt ℝ (fun t ↦ PowerSeries.coeff n (F t)) q) (s n : ℕ) :
    DifferentiableAt ℝ (fun t ↦ PowerSeries.coeff n ((F t) ^ s)) q := by
  induction s generalizing n with
  | zero =>
    have hfun : (fun t ↦ PowerSeries.coeff n ((F t) ^ 0)) =
        fun _ ↦ PowerSeries.coeff n (1 : PowerSeries ℝ) := by
      ext t; simp
    rw [hfun]; exact differentiableAt_const _
  | succ m ih =>
    simp_rw [pow_succ]
    exact differentiableAt_coeff_mul ih hF n

private lemma coeffDerivQ_pow {F : ℝ → PowerSeries ℝ} {q : ℝ}
    (hF : ∀ n, DifferentiableAt ℝ (fun t ↦ PowerSeries.coeff n (F t)) q) (s : ℕ) :
    coeffDerivQ (fun t ↦ (F t) ^ (s + 1)) q =
      PowerSeries.C ((s + 1 : ℕ) : ℝ) * (F q) ^ s * coeffDerivQ F q := by
  induction s with
  | zero =>
    ext n; simp [coeff_coeffDerivQ]
  | succ m ih =>
    have hmul := coeffDerivQ_mul (differentiableAt_coeff_pow hF (m + 1)) hF
    have hpow_eq : (fun t ↦ (F t) ^ (m + 2)) = fun t ↦ (F t) ^ (m + 1) * F t :=
      funext fun t ↦ pow_succ (F t) (m + 1)
    rw [hpow_eq, hmul, ih]
    have hcast : PowerSeries.C ((m + 2 : ℕ) : ℝ) = PowerSeries.C ((m + 1 : ℕ) : ℝ) + 1 := by
      rw [← map_one (PowerSeries.C (R := ℝ)), ← map_add]
      congr 1; push_cast; ring
    rw [hcast, pow_succ]
    ring

private lemma coeffDerivQ_sgA_eq_neg {q : ℝ} (hq : q ≠ 0) :
    coeffDerivQ sgA q =
      -(PowerSeries.C (1 / (2 * q)) * PowerSeries.X ^ 2 *
        PowerSeries.derivative (PowerSeries.derivative (sgA q))) := by
  have h1 := sgHat_eq_sgDerivQ_add (r := fun _ _ ↦ (1 : ℝ)) hq
    (fun _ ↦ differentiableAt_const (1 : ℝ))
  have hhat : sgHat (fun _ _ ↦ (1 : ℝ)) q = 0 := by
    ext n; simp [sgHat_def, coeff_sgSeries]
  rw [hhat, sgDerivQ_eq_coeffDerivQ] at h1
  have hA : (fun t ↦ sgSeries t (fun _ ↦ (1 : ℝ))) = sgA := by
    ext t n; rw [sgA_def]
  rw [hA, ← sgA_def] at h1
  exact eq_neg_of_add_eq_zero_left h1.symm

private lemma coeffDerivQ_sgA_eq_sgA_mul_coeffDerivQ_sgB {q : ℝ} (hq : q ≠ 0) :
    coeffDerivQ sgA q = sgA q * coeffDerivQ sgB q := by
  have hB : ∀ n, DifferentiableAt ℝ (fun t ↦ PowerSeries.coeff n (sgB t)) q := by
    intro n
    have heq : (fun t ↦ PowerSeries.coeff n (sgB t)) =
        fun t ↦ PowerSeries.coeff n (sgSeries t (fun m ↦ connectedProbPoly m t)) := by
      ext t; rw [sgB_def]
    rw [heq]
    exact coeff_sgSeries_differentiableAt hq
      (fun m ↦ (differentiable_connectedProbPoly m).differentiableAt) n
  ext n
  rw [coeff_coeffDerivQ]
  have hev : (fun t ↦ PowerSeries.coeff n (sgA t)) =ᶠ[nhds q]
      fun t ↦ ∑ k ∈ Finset.range (n + 1),
        (1 / (k.factorial : ℝ)) * PowerSeries.coeff n ((sgB t) ^ k) := by
    filter_upwards [isOpen_ne.mem_nhds hq] with t ht
    exact coeff_sgA_eq_sum_sgB_pow n ht
  rw [hev.deriv_eq]
  have hhas : HasDerivAt
      (fun t ↦ ∑ k ∈ Finset.range (n + 1),
        (1 / (k.factorial : ℝ)) * PowerSeries.coeff n ((sgB t) ^ k))
      (∑ k ∈ Finset.range (n + 1),
        (1 / (k.factorial : ℝ)) * deriv (fun t ↦ PowerSeries.coeff n ((sgB t) ^ k)) q) q :=
    HasDerivAt.fun_sum fun k _ ↦
      (differentiableAt_coeff_pow hB k n).hasDerivAt.const_mul _
  rw [hhas.deriv, Finset.sum_range_succ']
  have h0 : deriv (fun t ↦ PowerSeries.coeff n ((sgB t) ^ 0)) q = 0 := by
    have hconst : (fun t ↦ PowerSeries.coeff n ((sgB t) ^ 0)) =
        fun _ ↦ PowerSeries.coeff n (1 : PowerSeries ℝ) := by ext t; simp
    rw [hconst, deriv_const]
  rw [h0, mul_zero, add_zero]
  have hsum_eq :
      ∑ k ∈ Finset.range n,
          (1 / ((k + 1).factorial : ℝ)) *
            deriv (fun t ↦ PowerSeries.coeff n ((sgB t) ^ (k + 1))) q =
        PowerSeries.coeff n
          ((∑ k ∈ Finset.range n, PowerSeries.C (1 / (k.factorial : ℝ)) * (sgB q) ^ k) *
            coeffDerivQ sgB q) := by
    rw [Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hpow := congrArg (PowerSeries.coeff n) (coeffDerivQ_pow hB k)
    rw [coeff_coeffDerivQ] at hpow
    rw [hpow, mul_assoc (PowerSeries.C ((k + 1 : ℕ) : ℝ)), PowerSeries.coeff_C_mul,
      mul_assoc (PowerSeries.C (1 / (k.factorial : ℝ))), PowerSeries.coeff_C_mul]
    have hfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; rfl
    have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    rw [hfac, ← mul_assoc]
    congr 1
    field_simp [hkf, hk1]
  rw [hsum_eq, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.mem_antidiagonal] at hp
  have h0B : PowerSeries.coeff 0 (coeffDerivQ sgB q) = 0 := by
    rw [coeff_coeffDerivQ]
    have hconst : (fun t ↦ PowerSeries.coeff 0 (sgB t)) = fun _ ↦ (0 : ℝ) := by
      ext t; simp [PowerSeries.coeff_zero_eq_constantCoeff]
    rw [hconst, deriv_const]
  by_cases hp2 : p.2 = 0
  · rw [hp2, h0B, mul_zero, mul_zero]
  · congr 1
    have hp1 : p.1 < n := by omega
    rw [coeff_sgA_eq_sum_sgB_pow p.1 hq, map_sum]
    have hsub : Finset.range (p.1 + 1) ⊆ Finset.range n := Finset.range_mono (by omega)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [PowerSeries.coeff_C_mul]
    · intro k _ hknot
      rw [PowerSeries.coeff_C_mul, coeff_sgB_pow_of_lt (by
        simp only [Finset.mem_range] at hknot; omega), mul_zero]

/-! ### 6. Lemma 12: $\widehat{M}_s$ and $\widehat{\mathcal{M}}_s$ (`main.tex:389-413`) -/

private lemma sgHat_sgM_eq_aux (s : ℕ) {q : ℝ} (hq : q ≠ 0) :
    sgHat (fun n t ↦ compFactorialMomentPoly n (s + 1) t) q =
      PowerSeries.C (1 / (2 * q)) * PowerSeries.X ^ 2 *
        PowerSeries.derivative (sgB q) *
        PowerSeries.C ((s + 1 : ℕ) : ℝ) * PowerSeries.derivative (sgM s q) := by
  have hMdiff : ∀ n, DifferentiableAt ℝ (fun t ↦ compFactorialMomentPoly n (s + 1) t) q :=
    fun n ↦ (differentiable_compFactorialMomentPoly n (s + 1)).differentiableAt
  rw [sgHat_eq_sgDerivQ_add hq hMdiff, sgDerivQ_eq_coeffDerivQ]
  have hA : ∀ n, DifferentiableAt ℝ (fun t ↦ PowerSeries.coeff n (sgA t)) q := by
    intro n
    have heq : (fun t ↦ PowerSeries.coeff n (sgA t)) =
        fun t ↦ PowerSeries.coeff n (sgSeries t (fun _ ↦ (1 : ℝ))) := by
      ext t; rw [sgA_def]
    rw [heq]
    exact coeff_sgSeries_differentiableAt hq (fun _ ↦ differentiableAt_const (1 : ℝ)) n
  have hB : ∀ n, DifferentiableAt ℝ (fun t ↦ PowerSeries.coeff n (sgB t)) q := by
    intro n
    have heq : (fun t ↦ PowerSeries.coeff n (sgB t)) =
        fun t ↦ PowerSeries.coeff n (sgSeries t (fun m ↦ connectedProbPoly m t)) := by
      ext t; rw [sgB_def]
    rw [heq]
    exact coeff_sgSeries_differentiableAt hq
      (fun m ↦ (differentiable_connectedProbPoly m).differentiableAt) n
  have hDerivM : coeffDerivQ (fun t ↦ sgM (s + 1) t) q =
      coeffDerivQ (fun t ↦ sgA t * (sgB t) ^ (s + 1)) q := by
    ext n
    rw [coeff_coeffDerivQ, coeff_coeffDerivQ]
    have hevn : (fun t ↦ PowerSeries.coeff n (sgM (s + 1) t)) =ᶠ[nhds q]
        fun t ↦ PowerSeries.coeff n (sgA t * (sgB t) ^ (s + 1)) := by
      filter_upwards [isOpen_ne.mem_nhds hq] with t ht
      exact congrArg (PowerSeries.coeff n) (sgM_eq_sgA_mul_sgB_pow (s + 1) ht)
    exact hevn.deriv_eq
  have hM_def : (fun t ↦ sgSeries t (fun n ↦ compFactorialMomentPoly n (s + 1) t)) =
      fun t ↦ sgM (s + 1) t := by ext t n; rw [sgM_def]
  rw [hM_def, hDerivM, coeffDerivQ_mul hA (differentiableAt_coeff_pow hB (s + 1)),
    coeffDerivQ_pow hB s]
  have hABq : sgA q * (PowerSeries.C ((s + 1 : ℕ) : ℝ) * (sgB q) ^ s * coeffDerivQ sgB q) =
      coeffDerivQ sgA q * (PowerSeries.C ((s + 1 : ℕ) : ℝ) * (sgB q) ^ s) := by
    rw [coeffDerivQ_sgA_eq_sgA_mul_coeffDerivQ_sgB hq]; ring
  rw [hABq, coeffDerivQ_sgA_eq_neg hq]
  have hM_sec :
      PowerSeries.derivative (PowerSeries.derivative (sgM (s + 1) q)) =
        PowerSeries.derivative (PowerSeries.derivative (sgA q)) *
          ((sgB q) ^ (s + 1) + PowerSeries.C ((s + 1 : ℕ) : ℝ) * (sgB q) ^ s) +
        PowerSeries.derivative (sgB q) *
          (PowerSeries.C ((s + 1 : ℕ) : ℝ) * PowerSeries.derivative (sgM s q)) := by
    have h1 : PowerSeries.derivative (sgM (s + 1) q) =
        PowerSeries.derivative (sgA q) *
          ((sgB q) ^ (s + 1) + PowerSeries.C ((s + 1 : ℕ) : ℝ) * (sgB q) ^ s) := by
      have hd := derivative_sgM (s := s + 1) (by omega) hq
      rw [Nat.add_sub_cancel] at hd
      rw [hd, sgM_eq_sgA_mul_sgB_pow (s + 1) hq, sgM_eq_sgA_mul_sgB_pow s hq,
        derivative_sgA_eq_sgA_mul_derivative_sgB hq]
      ring
    rw [h1, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, derivative_pow_series,
      derivative_C_mul']
    have hderivMs : PowerSeries.derivative (sgM s q) =
        PowerSeries.derivative (sgA q) * (sgB q) ^ s +
          sgA q * PowerSeries.derivative ((sgB q) ^ s) := by
      rw [sgM_eq_sgA_mul_sgB_pow s hq, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      ring
    rw [hderivMs, derivative_sgA_eq_sgA_mul_derivative_sgB hq]
    ring
  rw [← sgM_def, hM_sec]
  ring

/-- **Lemma 12, Part 1** (derivative form, `main.tex:391`):
For $s \ge 1$ and $q \ne 0$,
$\frac{\widehat{M}_s}{s!} = \frac{x^2}{2q} B' \frac{M'_{s-1}}{(s-1)!}$. -/
theorem sgHat_sgM_div_factorial_eq_deriv {s : ℕ} (hs : 1 ≤ s) {q : ℝ} (hq : q ≠ 0) :
    PowerSeries.C ((s.factorial : ℝ)⁻¹) *
        sgHat (fun n t ↦ compFactorialMomentPoly n s t) q =
      PowerSeries.C (1 / (2 * q)) * PowerSeries.X ^ 2 * PowerSeries.derivative (sgB q) *
        (PowerSeries.C (((s - 1).factorial : ℝ)⁻¹) * PowerSeries.derivative (sgM (s - 1) q)) := by
  rcases s with _ | m
  · omega
  · simp only [Nat.add_sub_cancel]
    rw [sgHat_sgM_eq_aux m hq]
    calc
      PowerSeries.C (((m + 1).factorial : ℝ)⁻¹) *
          (PowerSeries.C (1 / (2 * q)) * PowerSeries.X ^ 2 * PowerSeries.derivative (sgB q) *
            PowerSeries.C ((m + 1 : ℕ) : ℝ) * PowerSeries.derivative (sgM m q))
          = PowerSeries.C (1 / (2 * q)) * PowerSeries.X ^ 2 * PowerSeries.derivative (sgB q) *
            (PowerSeries.C ((((m + 1).factorial : ℝ)⁻¹) * ((m + 1 : ℕ) : ℝ)) *
              PowerSeries.derivative (sgM m q)) := by
        rw [map_mul]; ring
      _ = PowerSeries.C (1 / (2 * q)) * PowerSeries.X ^ 2 * PowerSeries.derivative (sgB q) *
            (PowerSeries.C ((m.factorial : ℝ)⁻¹) * PowerSeries.derivative (sgM m q)) := by
        rw [inv_factorial_succ_mul]

/-- **Lemma 12, Part 1** (expanded form, `main.tex:391`):
For $s \ge 2$ and $q \ne 0$,
$\frac{\widehat{M}_s}{s!} = \frac{x^2}{2q} (B')^2 \left(\frac{M_{s-1}}{(s-1)!} +
\frac{M_{s-2}}{(s-2)!}\right)$. -/
theorem sgHat_sgM_div_factorial {s : ℕ} (hs : 2 ≤ s) {q : ℝ} (hq : q ≠ 0) :
    PowerSeries.C ((s.factorial : ℝ)⁻¹) *
        sgHat (fun n t ↦ compFactorialMomentPoly n s t) q =
      PowerSeries.C (1 / (2 * q)) * PowerSeries.X ^ 2 * (PowerSeries.derivative (sgB q)) ^ 2 *
        (PowerSeries.C (((s - 1).factorial : ℝ)⁻¹) * sgM (s - 1) q +
          PowerSeries.C (((s - 2).factorial : ℝ)⁻¹) * sgM (s - 2) q) := by
  rw [sgHat_sgM_div_factorial_eq_deriv (by omega) hq,
    derivative_sgM_div_factorial (s := s - 1) (by omega) hq]
  have hsub : s - 1 - 1 = s - 2 := by omega
  rw [hsub]
  ring

private lemma sgHat_compSubOne_add (s : ℕ) (q : ℝ) :
    sgHat (fun n t ↦ compFactorialMomentPoly n (s + 1) t) q =
      sgHat (fun n t ↦ compSubOneFactorialMomentPoly n (s + 1) t) q +
        PowerSeries.C ((s + 1 : ℕ) : ℝ) *
          sgHat (fun n t ↦ compSubOneFactorialMomentPoly n s t) q := by
  ext n
  rw [sgHat_def, sgHat_def, sgHat_def, map_add, PowerSeries.coeff_C_mul,
    coeff_sgSeries, coeff_sgSeries, coeff_sgSeries]
  have hfun : (fun t ↦ compFactorialMomentPoly n (s + 1) t) =
      fun t ↦ compSubOneFactorialMomentPoly n (s + 1) t +
        ((s + 1 : ℕ) : ℝ) * compSubOneFactorialMomentPoly n s t := by
    ext t
    have h := compFactorialMomentPoly_eq_add_compSubOneFactorialMomentPoly n (s := s + 1)
      (by omega) t
    rwa [Nat.add_sub_cancel] at h
  rw [hfun]
  have hd : HasDerivAt
      (fun t ↦ compSubOneFactorialMomentPoly n (s + 1) t +
        ((s + 1 : ℕ) : ℝ) * compSubOneFactorialMomentPoly n s t)
      (deriv (fun t ↦ compSubOneFactorialMomentPoly n (s + 1) t) q +
        ((s + 1 : ℕ) : ℝ) * deriv (fun t ↦ compSubOneFactorialMomentPoly n s t) q) q :=
    (differentiable_compSubOneFactorialMomentPoly n (s + 1)).differentiableAt.hasDerivAt.add
      ((differentiable_compSubOneFactorialMomentPoly n s).differentiableAt.hasDerivAt.const_mul _)
  rw [hd.deriv]
  ring

/-- **Lemma 12, Part 2** (unscaled, `main.tex:392`):
For $s \ge 1$ and $q \ne 0$,
$\widehat{\mathcal{M}}_s = \frac{s x^2}{2q} (B')^2 M_{s-1}$. -/
theorem sgHat_sgCalM_eq {s : ℕ} (hs : 1 ≤ s) {q : ℝ} (hq : q ≠ 0) :
    sgHat (fun n t ↦ compSubOneFactorialMomentPoly n s t) q =
      PowerSeries.C ((s : ℝ) / (2 * q)) * PowerSeries.X ^ 2 *
        (PowerSeries.derivative (sgB q)) ^ 2 * sgM (s - 1) q := by
  rcases s with _ | m
  · omega
  · clear hs
    simp only [Nat.add_sub_cancel]
    induction m with
    | zero =>
      have h0 : sgHat (fun n t ↦ compSubOneFactorialMomentPoly n 0 t) q = 0 := by
        ext n
        simp only [sgHat_def, coeff_sgSeries, map_zero]
        have hconst : (fun t ↦ compSubOneFactorialMomentPoly n 0 t) = fun _ ↦ (1 : ℝ) := by
          ext t; exact compSubOneFactorialMomentPoly_zero_right n t
        rw [hconst, deriv_const, zero_div]
      have h1 := sgHat_compSubOne_add 0 q
      rw [h0, mul_zero, add_zero] at h1
      rw [← h1, sgHat_sgM_eq_aux 0 hq, sgM_zero, derivative_sgA_eq_sgA_mul_derivative_sgB hq]
      change PowerSeries.C (1 / (2 * q)) * PowerSeries.X ^ 2 * PowerSeries.derivative (sgB q) *
          PowerSeries.C ((1 : ℕ) : ℝ) * (sgA q * PowerSeries.derivative (sgB q)) =
        PowerSeries.C (((1 : ℕ) : ℝ) / (2 * q)) * PowerSeries.X ^ 2 *
          PowerSeries.derivative (sgB q) ^ 2 * sgA q
      simp only [Nat.cast_one, map_one]
      ring
    | succ k ih =>
      have hadd := sgHat_compSubOne_add (k + 1) q
      have hM := sgHat_sgM_eq_aux (k + 1) hq
      rw [ih] at hadd
      have hderivM := derivative_sgM (s := k + 1) (by omega) hq
      rw [Nat.add_sub_cancel] at hderivM
      rw [hderivM] at hM
      have hC1 : PowerSeries.C (((k + 2 : ℕ) : ℝ) / (2 * q)) =
          PowerSeries.C (1 / (2 * q)) * PowerSeries.C ((k + 2 : ℕ) : ℝ) := by
        rw [← map_mul]; congr 1; ring
      have hC2 : PowerSeries.C (((k + 1 : ℕ) : ℝ) / (2 * q)) =
          PowerSeries.C (1 / (2 * q)) * PowerSeries.C ((k + 1 : ℕ) : ℝ) := by
        rw [← map_mul]; congr 1; ring
      have hlin : sgHat (fun n t ↦ compSubOneFactorialMomentPoly n (k + 2) t) q +
          PowerSeries.C ((k + 2 : ℕ) : ℝ) *
            (PowerSeries.C (((k + 1 : ℕ) : ℝ) / (2 * q)) * PowerSeries.X ^ 2 *
              (PowerSeries.derivative (sgB q)) ^ 2 * sgM k q) =
          PowerSeries.C (((k + 2 : ℕ) : ℝ) / (2 * q)) * PowerSeries.X ^ 2 *
            (PowerSeries.derivative (sgB q)) ^ 2 * sgM (k + 1) q +
          PowerSeries.C ((k + 2 : ℕ) : ℝ) *
            (PowerSeries.C (((k + 1 : ℕ) : ℝ) / (2 * q)) * PowerSeries.X ^ 2 *
              (PowerSeries.derivative (sgB q)) ^ 2 * sgM k q) := by
        rw [← hadd, hM, hC1, hC2]
        ring
      exact add_right_cancel hlin

/-- **Lemma 12, Part 2** ($M_{s-1}$ form, `main.tex:392`):
For $s \ge 1$ and $q \ne 0$,
$\frac{\widehat{\mathcal{M}}_s}{s!} = \frac{x^2}{2q} (B')^2 \frac{M_{s-1}}{(s-1)!}$. -/
theorem sgHat_sgCalM_div_factorial_eq_sgM {s : ℕ} (hs : 1 ≤ s) {q : ℝ} (hq : q ≠ 0) :
    PowerSeries.C ((s.factorial : ℝ)⁻¹) *
        sgHat (fun n t ↦ compSubOneFactorialMomentPoly n s t) q =
      PowerSeries.C (1 / (2 * q)) * PowerSeries.X ^ 2 * (PowerSeries.derivative (sgB q)) ^ 2 *
        (PowerSeries.C (((s - 1).factorial : ℝ)⁻¹) * sgM (s - 1) q) := by
  rcases s with _ | m
  · omega
  · simp only [Nat.add_sub_cancel]
    rw [sgHat_sgCalM_eq (s := m + 1) (by omega) hq, Nat.add_sub_cancel]
    have hfac : (((m + 1).factorial : ℝ)⁻¹) * (((m + 1 : ℕ) : ℝ) / (2 * q)) =
        (1 / (2 * q)) * (m.factorial : ℝ)⁻¹ := by
      rw [Nat.factorial_succ]; push_cast
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      field_simp [hm1, hmf, hq]
    calc
      PowerSeries.C (((m + 1).factorial : ℝ)⁻¹) *
          (PowerSeries.C (((m + 1 : ℕ) : ℝ) / (2 * q)) * PowerSeries.X ^ 2 *
            (PowerSeries.derivative (sgB q)) ^ 2 * sgM m q)
          = PowerSeries.C ((((m + 1).factorial : ℝ)⁻¹) * (((m + 1 : ℕ) : ℝ) / (2 * q))) *
            PowerSeries.X ^ 2 * (PowerSeries.derivative (sgB q)) ^ 2 * sgM m q := by
        rw [map_mul]; ring
      _ = PowerSeries.C (1 / (2 * q)) * PowerSeries.X ^ 2 * (PowerSeries.derivative (sgB q)) ^ 2 *
            (PowerSeries.C ((m.factorial : ℝ)⁻¹) * sgM m q) := by
        rw [hfac, map_mul]; ring

/-- **Lemma 12, Part 2** (derivative form, `main.tex:392`):
For $s \ge 1$ and $q \ne 0$,
$\frac{\widehat{\mathcal{M}}_s}{s!} = \frac{x^2}{2q} B' \frac{\mathcal{M}'_{s-1}}{(s-1)!}$. -/
theorem sgHat_sgCalM_div_factorial_eq_deriv {s : ℕ} (hs : 1 ≤ s) {q : ℝ} (hq : q ≠ 0) :
    PowerSeries.C ((s.factorial : ℝ)⁻¹) *
        sgHat (fun n t ↦ compSubOneFactorialMomentPoly n s t) q =
      PowerSeries.C (1 / (2 * q)) * PowerSeries.X ^ 2 * PowerSeries.derivative (sgB q) *
        (PowerSeries.C (((s - 1).factorial : ℝ)⁻¹) *
          PowerSeries.derivative (sgCalM (s - 1) q)) := by
  rw [sgHat_sgCalM_div_factorial_eq_sgM hs hq,
    derivative_sgCalM_eq_derivative_sgB_mul_sgM (s - 1) hq]
  ring

/-- **Lemma 12, Part 2** (expanded form, `main.tex:392`):
For $s \ge 2$ and $q \ne 0$,
$\frac{\widehat{\mathcal{M}}_s}{s!} = \frac{x^2}{2q} (B')^2 \left(\frac{\mathcal{M}_{s-1}}{(s-1)!} +
\frac{\mathcal{M}_{s-2}}{(s-2)!}\right)$. -/
theorem sgHat_sgCalM_div_factorial {s : ℕ} (hs : 2 ≤ s) {q : ℝ} (hq : q ≠ 0) :
    PowerSeries.C ((s.factorial : ℝ)⁻¹) *
        sgHat (fun n t ↦ compSubOneFactorialMomentPoly n s t) q =
      PowerSeries.C (1 / (2 * q)) * PowerSeries.X ^ 2 * (PowerSeries.derivative (sgB q)) ^ 2 *
        (PowerSeries.C (((s - 1).factorial : ℝ)⁻¹) * sgCalM (s - 1) q +
          PowerSeries.C (((s - 2).factorial : ℝ)⁻¹) * sgCalM (s - 2) q) := by
  rw [sgHat_sgCalM_div_factorial_eq_deriv (by omega) hq,
    (derivative_sgCalM_div_factorial (s := s - 1) (by omega) hq).1]
  have hsub : s - 1 - 1 = s - 2 := by omega
  rw [hsub]
  ring

/-! ### 7. Moment Recurrence for Section 5.2 (`main.tex:611-614`) -/

/-- SG-function recurrence (`main.tex:611`):
For all $s \ge 0$ and $q \ne 0$, $x \mathcal{M}_{s+1}' = B \cdot x \mathcal{M}_s'$. -/
theorem X_mul_derivative_sgCalM_succ (s : ℕ) {q : ℝ} (hq : q ≠ 0) :
    PowerSeries.X * PowerSeries.derivative (sgCalM (s + 1) q) =
      sgB q * (PowerSeries.X * PowerSeries.derivative (sgCalM s q)) := by
  rw [derivative_sgCalM_eq_derivative_sgB_mul_sgM (s + 1) hq,
    derivative_sgCalM_eq_derivative_sgB_mul_sgM s hq,
    sgM_eq_sgA_mul_sgB_pow (s + 1) hq, sgM_eq_sgA_mul_sgB_pow s hq, pow_succ]
  ring

/-- Coefficient-level recurrence (`main.tex:613-614`): For all $n \ge 1$, $s \ge 0$, and
$q \in \mathbb{R}$,
$\mathsf{E}(\nu_n - 1)^{\underline{s+1}} = \sum_{k=0}^{n-1} \binom{n-1}{k} q^{k(n-k)} p_k
\mathsf{E}(\nu_{n-k} - 1)^{\underline{s}}$. -/
theorem compSubOneFactorialMomentPoly_succ_recurrence {n : ℕ} (hn : 1 ≤ n) (s : ℕ) (q : ℝ) :
    compSubOneFactorialMomentPoly n (s + 1) q =
      ∑ k ∈ Finset.range n,
        ((n - 1).choose k : ℝ) * q ^ (k * (n - k)) * connectedProbPoly k q *
          compSubOneFactorialMomentPoly (n - k) s q := by
  have hne : ∀ q' : ℝ, q' ≠ 0 →
      compSubOneFactorialMomentPoly n (s + 1) q' =
        ∑ k ∈ Finset.range n,
          ((n - 1).choose k : ℝ) * q' ^ (k * (n - k)) * connectedProbPoly k q' *
            compSubOneFactorialMomentPoly (n - k) s q' := by
    intro q' hq'
    have hX := X_mul_derivative_sgCalM_succ s hq'
    rw [sgCalM_def, sgCalM_def, sgB_def, X_mul_derivative_sgSeries, X_mul_derivative_sgSeries] at hX
    have hcoeff := congrArg (sgCoeff q' · n) hX
    rw [sgCoeff_sgSeries hq', sgCoeff_mul hq'] at hcoeff
    rw [Finset.sum_range_succ] at hcoeff
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, add_zero] at hcoeff
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    apply mul_left_cancel₀ hn_ne
    rw [hcoeff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < n := Finset.mem_range.mp hk
    have hch : n * (n - 1).choose k = n.choose k * (n - k) := by
      rcases n with _ | m
      · omega
      · simp only [Nat.add_sub_cancel]
        have h1 := Nat.choose_mul_succ_eq m k
        linarith
    have hchR : (n : ℝ) * ((n - 1).choose k : ℝ) = (n.choose k : ℝ) * ((n - k : ℕ) : ℝ) := by
      exact_mod_cast hch
    calc
      (n.choose k : ℝ) * q' ^ (k * (n - k)) * connectedProbPoly k q' *
          (((n - k : ℕ) : ℝ) * compSubOneFactorialMomentPoly (n - k) s q')
          = ((n.choose k : ℝ) * ((n - k : ℕ) : ℝ)) * q' ^ (k * (n - k)) *
            connectedProbPoly k q' * compSubOneFactorialMomentPoly (n - k) s q' := by ring
      _ = ((n : ℝ) * ((n - 1).choose k : ℝ)) * q' ^ (k * (n - k)) *
            connectedProbPoly k q' * compSubOneFactorialMomentPoly (n - k) s q' := by rw [← hchR]
      _ = (n : ℝ) * (((n - 1).choose k : ℝ) * q' ^ (k * (n - k)) *
            connectedProbPoly k q' * compSubOneFactorialMomentPoly (n - k) s q') := by ring
  by_cases hq : q = 0
  · subst hq
    have hLcont : Continuous (compSubOneFactorialMomentPoly n (s + 1)) :=
      (differentiable_compSubOneFactorialMomentPoly n (s + 1)).continuous
    have hRdiff : Differentiable ℝ (fun q' : ℝ ↦
        ∑ k ∈ Finset.range n,
          ((n - 1).choose k : ℝ) * q' ^ (k * (n - k)) * connectedProbPoly k q' *
            compSubOneFactorialMomentPoly (n - k) s q') :=
      Differentiable.fun_sum fun k _ ↦
        (((differentiable_id.pow _).const_mul _).mul
          (differentiable_connectedProbPoly k)).mul
          (differentiable_compSubOneFactorialMomentPoly (n - k) s)
    have hseq : Filter.Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h1 : Filter.Tendsto
        (fun m : ℕ ↦ compSubOneFactorialMomentPoly n (s + 1) (1 / ((m : ℝ) + 1)))
        Filter.atTop (nhds (compSubOneFactorialMomentPoly n (s + 1) 0)) :=
      hLcont.continuousAt.tendsto.comp hseq
    have h2 : Filter.Tendsto
        (fun m : ℕ ↦ ∑ k ∈ Finset.range n,
          ((n - 1).choose k : ℝ) * (1 / ((m : ℝ) + 1)) ^ (k * (n - k)) *
            connectedProbPoly k (1 / ((m : ℝ) + 1)) *
            compSubOneFactorialMomentPoly (n - k) s (1 / ((m : ℝ) + 1)))
        Filter.atTop
        (nhds (∑ k ∈ Finset.range n,
          ((n - 1).choose k : ℝ) * (0 : ℝ) ^ (k * (n - k)) * connectedProbPoly k 0 *
            compSubOneFactorialMomentPoly (n - k) s 0)) :=
      hRdiff.continuous.continuousAt.tendsto.comp hseq
    have heq : (fun m : ℕ ↦ compSubOneFactorialMomentPoly n (s + 1) (1 / ((m : ℝ) + 1))) =
        fun m : ℕ ↦ ∑ k ∈ Finset.range n,
          ((n - 1).choose k : ℝ) * (1 / ((m : ℝ) + 1)) ^ (k * (n - k)) *
            connectedProbPoly k (1 / ((m : ℝ) + 1)) *
            compSubOneFactorialMomentPoly (n - k) s (1 / ((m : ℝ) + 1)) := by
      ext m
      exact hne _ (by positivity)
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  · exact hne q hq

end Papers.arxiv_1904_01263

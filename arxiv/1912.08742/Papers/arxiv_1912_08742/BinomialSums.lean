module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nima Moshayedi, Fabio Musio, "Computation
   of Kontsevich Weights of Connection and Curvature Graphs for Symplectic Poisson Structures",
   arXiv:1912.08742, https://arxiv.org/abs/1912.08742, DOI:
   https://doi.org/10.4310/ATMP.2021.v25.n5.a5. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Contiguous
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Binomial Sums and Hypergeometric Weight Formulas for Symplectic Kontsevich Graphs

Combinatorial, binomial, and terminating hypergeometric (`₂F₁`) identities for `w_{\Gamma_n}`,
`w_{\Upsilon_n}`, and Tables 1–2 (`Kontsevich_weights.tex`, `arXiv:1912.08742v2`,
Sections 2.1–2.2, Appendix A).

## Main declarations

* Appendix A: `sumB`, `sumB_def`, `sumC`, `sumC_def`, `sumA`, `sumA_def`,
  `sum_neg_one_pow_choose_succ`, `sumB_eq`, `sumC_eq`, `sumA_eq`, `sumA_sub_sumB_add_sumC`,
  `sumA_sub_sumB_add_sumC_odd`.
* Step 2 & Step 3 (`₂F₁`): `step2Coeff`, `step2Coeff_def`, `step3Coeff`, `step3Coeff_def`,
  `sum_choose_div_eq_ordinaryHypergeometric`, `sum_choose_pred_div_eq_ordinaryHypergeometric`,
  `step2Coeff_one`, `step2Coeff_self`, `step2Coeff_swap`, `step3Coeff_swap`,
  `step2Coeff_eq_hypergeometric`, `step3Coeff_eq_hypergeometric`.
* `w_{\Gamma_n}` & Tables 1–2: `gammaWeightHypergeom`, `gammaWeightHypergeom_def`,
  `gammaWeightHypergeom_eq_sum_stepCoeff`, `gammaWeightHypergeom_even`,
  `gammaWeightHypergeom_eq_closed`, `upsilonWeightFormula`, `upsilonWeightFormula_def`,
  `sumA_sub_sumB_add_sumC_eq_upsilonWeightFormula`, `upsilonWeightFormula_odd`,
  `gammaWeightHypergeom_zero`–`gammaWeightHypergeom_nine`,
  `upsilonWeightFormula_zero`–`upsilonWeightFormula_nine`.

## Source correspondence

* Appendix A (`\label{Appendix:Binomial sums}`, Eqs. `(108)`–`(126)`, `arXiv:1912.08742v2`):
  `sumB`, `sumC`, `sumA`, `sum_neg_one_pow_choose_succ`, `sumB_eq`, `sumC_eq`, `sumA_eq`.
* Section 2.1 (`\label{result step 2}`–`\label{table: Kontsevich weights 1}`): `step2Coeff`,
  `step3Coeff`, `sum_choose_div_eq_ordinaryHypergeometric`,
  `sum_choose_pred_div_eq_ordinaryHypergeometric`, `step2Coeff_one`, `step2Coeff_self`,
  `step2Coeff_swap`, `step3Coeff_swap`, `step2Coeff_eq_hypergeometric`,
  `step3Coeff_eq_hypergeometric`, `gammaWeightHypergeom`, `gammaWeightHypergeom_eq_sum_stepCoeff`,
  `gammaWeightHypergeom_even`, `gammaWeightHypergeom_eq_closed`, `gammaWeightHypergeom_zero`–`nine`.
* Section 2.2 (`\label{intermediate step family 2}`–`\label{table: Kontsevich weights 2}`):
  `sumA_sub_sumB_add_sumC`, `sumA_sub_sumB_add_sumC_odd`, `upsilonWeightFormula`,
  `upsilonWeightFormula_zero`–`nine`.

## Formalization notes

None for the formalized identities; the prose definition of `_2F_1` prints `(a,b;z;c)` instead of
`(a,b;c;z)`, and an intermediate display in the `A(n)` derivation includes a stray intermediate
term before recovering the correct final equality.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1912_08742

/-! ### 1. Appendix A Binomial Sums -/
section AppendixA

/-- Appendix A binomial sum `B(n)` appearing in the evaluation of `w_{\Upsilon_n}`. -/
def sumB (n : ℕ) : ℝ :=
  ∑ l ∈ Finset.range (n + 1),
    (n.choose l : ℝ) * ((-1 : ℝ) ^ l / ((2 : ℝ) ^ (n + 1) * ((n - l + 1 : ℕ) : ℝ)))

/-- Definitional expansion of `sumB`. -/
theorem sumB_def (n : ℕ) :
    sumB n = ∑ l ∈ Finset.range (n + 1),
      (n.choose l : ℝ) * ((-1 : ℝ) ^ l / ((2 : ℝ) ^ (n + 1) * ((n - l + 1 : ℕ) : ℝ))) := rfl

/-- Appendix A binomial sum `C(n)` appearing in the evaluation of `w_{\Upsilon_n}`. -/
def sumC (n : ℕ) : ℝ :=
  ∑ l ∈ Finset.range (n + 1),
    (n.choose l : ℝ) * ((-1 : ℝ) ^ l / ((2 : ℝ) ^ l * ((n - l + 1 : ℕ) : ℝ)))

/-- Definitional expansion of `sumC`. -/
theorem sumC_def (n : ℕ) :
    sumC n = ∑ l ∈ Finset.range (n + 1),
      (n.choose l : ℝ) * ((-1 : ℝ) ^ l / ((2 : ℝ) ^ l * ((n - l + 1 : ℕ) : ℝ))) := rfl

/-- Appendix A triple binomial sum `A(n)` appearing in the evaluation of `w_{\Upsilon_n}`. -/
def sumA (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n - k + 1),
    ∑ s ∈ Finset.range (n - k - l + 1),
      (n.choose k : ℝ) * ((n - k).choose l : ℝ) * ((n - k - l).choose s : ℝ) *
        ((-1 : ℝ) ^ (l + s) / ((2 : ℝ) ^ (n - k - s + 1) * ((n - k - l - s + 1 : ℕ) : ℝ)))

/-- Definitional expansion of `sumA`. -/
theorem sumA_def (n : ℕ) :
    sumA n = ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n - k + 1),
      ∑ s ∈ Finset.range (n - k - l + 1),
        (n.choose k : ℝ) * ((n - k).choose l : ℝ) * ((n - k - l).choose s : ℝ) *
          ((-1 : ℝ) ^ (l + s) / ((2 : ℝ) ^ (n - k - s + 1) * ((n - k - l - s + 1 : ℕ) : ℝ))) :=
  rfl

private lemma choose_div_sub_add_one {m l : ℕ} (hl : l ≤ m) :
    (m.choose l : ℝ) / ((m - l + 1 : ℕ) : ℝ) = ((m + 1).choose l : ℝ) / ((m : ℝ) + 1) := by
  have hnat : m.choose l * (m + 1) = (m + 1).choose l * (m - l + 1) := by
    have h := Nat.choose_mul_succ_eq m l; rwa [show m + 1 - l = m - l + 1 by omega] at h
  have hreal : (m.choose l : ℝ) * ((m : ℝ) + 1) =
      ((m + 1).choose l : ℝ) * ((m - l + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
  rw [div_eq_div_iff (by positivity) (by positivity)]; exact hreal

private lemma sum_range_choose_succ_mul_pow (m : ℕ) (x : ℝ) :
    ∑ l ∈ Finset.range (m + 1), ((m + 1).choose l : ℝ) * x ^ l =
      (1 + x) ^ (m + 1) - x ^ (m + 1) := by
  have h := add_pow x 1 (m + 1)
  rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, mul_one,
    mul_one, add_comm x 1] at h
  have hc : ∑ i ∈ Finset.range (m + 1), x ^ i * (1 : ℝ) ^ (m + 1 - i) *
      ((m + 1).choose i : ℝ) = ∑ l ∈ Finset.range (m + 1), ((m + 1).choose l : ℝ) * x ^ l :=
    Finset.sum_congr rfl fun l _ ↦ by rw [one_pow, mul_one, mul_comm]
  linarith

private lemma sum_range_choose_succ_mul_pow_sub (m : ℕ) (x : ℝ) :
    ∑ l ∈ Finset.range (m + 1), ((m + 1).choose l : ℝ) * x ^ (m + 1 - l) =
      (1 + x) ^ (m + 1) - 1 := by
  have h := add_pow (1 : ℝ) x (m + 1)
  rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, one_pow,
    mul_one, mul_one] at h
  have hc : ∑ i ∈ Finset.range (m + 1), (1 : ℝ) ^ i * x ^ (m + 1 - i) *
      ((m + 1).choose i : ℝ) =
      ∑ l ∈ Finset.range (m + 1), ((m + 1).choose l : ℝ) * x ^ (m + 1 - l) :=
    Finset.sum_congr rfl fun l _ ↦ by rw [one_pow, one_mul, mul_comm]
  linarith

/-- Truncated alternating binomial identity `∑_{l=0}^n (-1)^l \binom{n+1}{l} = (-1)^n`. -/
theorem sum_neg_one_pow_choose_succ (n : ℕ) :
    ∑ l ∈ Finset.range (n + 1), (-1 : ℝ) ^ l * ((n + 1).choose l : ℝ) = (-1 : ℝ) ^ n := by
  have hc : ∑ l ∈ Finset.range (n + 1), (-1 : ℝ) ^ l * ((n + 1).choose l : ℝ) =
      ∑ l ∈ Finset.range (n + 1), ((n + 1).choose l : ℝ) * (-1 : ℝ) ^ l :=
    Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
  rw [hc, sum_range_choose_succ_mul_pow n (-1), add_neg_cancel,
    zero_pow (Nat.succ_ne_zero n), zero_sub, pow_succ, mul_neg_one, neg_neg]

/-- Closed-form evaluation of `sumB n`: `(-1)^n / (2^{n+1} (n + 1))`. -/
theorem sumB_eq (n : ℕ) : sumB n = (-1 : ℝ) ^ n / ((2 : ℝ) ^ (n + 1) * (n + 1)) := by
  rw [sumB_def]
  have hterm : ∑ l ∈ Finset.range (n + 1),
      (n.choose l : ℝ) * ((-1 : ℝ) ^ l / ((2 : ℝ) ^ (n + 1) * ((n - l + 1 : ℕ) : ℝ))) =
      (1 / ((2 : ℝ) ^ (n + 1) * ((n : ℝ) + 1))) *
        ∑ l ∈ Finset.range (n + 1), (-1 : ℝ) ^ l * ((n + 1).choose l : ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hbin := choose_div_sub_add_one (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))
    rw [show (n.choose l : ℝ) * ((-1 : ℝ) ^ l / ((2 : ℝ) ^ (n + 1) * ((n - l + 1 : ℕ) : ℝ))) =
        ((n.choose l : ℝ) / ((n - l + 1 : ℕ) : ℝ)) * ((-1 : ℝ) ^ l / (2 : ℝ) ^ (n + 1)) by ring,
      hbin]; field_simp
  rw [hterm, sum_neg_one_pow_choose_succ]; field_simp

/-- Closed-form evaluation of `sumC n`: `(1 + (-1)^n) / (2^{n+1} (n + 1))`. -/
theorem sumC_eq (n : ℕ) : sumC n = (1 + (-1 : ℝ) ^ n) / ((2 : ℝ) ^ (n + 1) * (n + 1)) := by
  rw [sumC_def]
  have hterm : ∑ l ∈ Finset.range (n + 1),
      (n.choose l : ℝ) * ((-1 : ℝ) ^ l / ((2 : ℝ) ^ l * ((n - l + 1 : ℕ) : ℝ))) =
      (1 / ((n : ℝ) + 1)) *
        ∑ l ∈ Finset.range (n + 1), ((n + 1).choose l : ℝ) * (-1 / 2 : ℝ) ^ l := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hbin := choose_div_sub_add_one (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))
    rw [show (n.choose l : ℝ) * ((-1 : ℝ) ^ l / ((2 : ℝ) ^ l * ((n - l + 1 : ℕ) : ℝ))) =
        ((n.choose l : ℝ) / ((n - l + 1 : ℕ) : ℝ)) * ((-1 : ℝ) ^ l / (2 : ℝ) ^ l) by ring,
      hbin, ← div_pow]; ring
  rw [hterm, sum_range_choose_succ_mul_pow, show (1 + (-1 / 2 : ℝ)) = 1 / 2 by norm_num,
    div_pow, div_pow, one_pow, pow_succ (-1 : ℝ) n, mul_neg_one]; field_simp; ring

private lemma sumA_inner_s {n k l : ℕ} (hkl : k + l ≤ n) :
    ∑ s ∈ Finset.range (n - k - l + 1), ((n - k - l).choose s : ℝ) *
        ((-1 : ℝ) ^ (l + s) / ((2 : ℝ) ^ (n - k - s + 1) * ((n - k - l - s + 1 : ℕ) : ℝ))) =
      (-1 : ℝ) ^ (n - k + 1) / ((2 : ℝ) ^ (n - k + 1) * ((n - k - l + 1 : ℕ) : ℝ)) *
        (1 - (2 : ℝ) ^ (n - k - l + 1)) := by
  set m := n - k - l
  have hfact : ∑ s ∈ Finset.range (m + 1), (m.choose s : ℝ) *
      ((-1 : ℝ) ^ (l + s) / ((2 : ℝ) ^ (n - k - s + 1) * ((m - s + 1 : ℕ) : ℝ))) =
      ((-1 : ℝ) ^ l / ((2 : ℝ) ^ (n - k + 1) * ((m : ℝ) + 1))) *
        ∑ s ∈ Finset.range (m + 1), ((m + 1).choose s : ℝ) * (-2 : ℝ) ^ s := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsm : s ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have h2 : (2 : ℝ) ^ (n - k + 1) = (2 : ℝ) ^ s * (2 : ℝ) ^ (n - k - s + 1) := by
      rw [← pow_add]; congr 1; dsimp only [m] at hsm; omega
    rw [pow_add, show (-2 : ℝ) ^ s = (-1 : ℝ) ^ s * (2 : ℝ) ^ s by
        rw [show (-2 : ℝ) = (-1) * 2 by norm_num, mul_pow],
      show (m.choose s : ℝ) * ((-1 : ℝ) ^ l * (-1 : ℝ) ^ s /
          ((2 : ℝ) ^ (n - k - s + 1) * ((m - s + 1 : ℕ) : ℝ))) =
        ((m.choose s : ℝ) / ((m - s + 1 : ℕ) : ℝ)) *
          ((-1 : ℝ) ^ l * (-1 : ℝ) ^ s / (2 : ℝ) ^ (n - k - s + 1)) by ring,
      choose_div_sub_add_one hsm, h2]; field_simp
  rw [hfact, sum_range_choose_succ_mul_pow, show (1 + (-2 : ℝ)) = -1 by norm_num,
    show (-2 : ℝ) ^ (m + 1) = (-1 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (m + 1) by
      rw [show (-2 : ℝ) = (-1) * 2 by norm_num, mul_pow],
    show ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 by push_cast; ring]
  have hsign : (-1 : ℝ) ^ l * (-1 : ℝ) ^ (m + 1) = (-1 : ℝ) ^ (n - k + 1) := by
    rw [← pow_add]; congr 1; dsimp only [m]; omega
  linear_combination (1 - (2 : ℝ) ^ (m + 1)) / ((2 : ℝ) ^ (n - k + 1) * ((m : ℝ) + 1)) * hsign

private lemma sumA_mid_l {n k : ℕ} (hk : k ≤ n) :
    ∑ l ∈ Finset.range (n - k + 1), ((n - k).choose l : ℝ) *
        ((-1 : ℝ) ^ (n - k + 1) / ((2 : ℝ) ^ (n - k + 1) * ((n - k - l + 1 : ℕ) : ℝ)) *
          (1 - (2 : ℝ) ^ (n - k - l + 1))) =
      (-1 : ℝ) ^ (n + 1) *
        ((-1 : ℝ) ^ k * (1 - (3 / 2 : ℝ) ^ (n - k + 1)) / ((n - k + 1 : ℕ) : ℝ)) := by
  set r := n - k
  have hfact : ∑ l ∈ Finset.range (r + 1), (r.choose l : ℝ) *
      ((-1 : ℝ) ^ (r + 1) / ((2 : ℝ) ^ (r + 1) * ((r - l + 1 : ℕ) : ℝ)) *
        (1 - (2 : ℝ) ^ (r - l + 1))) =
      ((-1 : ℝ) ^ (r + 1) / ((2 : ℝ) ^ (r + 1) * ((r : ℝ) + 1))) *
        ((∑ l ∈ Finset.range (r + 1), ((r + 1).choose l : ℝ) * (1 : ℝ) ^ l) -
          ∑ l ∈ Finset.range (r + 1), ((r + 1).choose l : ℝ) * (2 : ℝ) ^ (r + 1 - l)) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlr : l ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    rw [one_pow, mul_one, show (r.choose l : ℝ) *
        ((-1 : ℝ) ^ (r + 1) / ((2 : ℝ) ^ (r + 1) * ((r - l + 1 : ℕ) : ℝ)) *
          (1 - (2 : ℝ) ^ (r - l + 1))) = ((r.choose l : ℝ) / ((r - l + 1 : ℕ) : ℝ)) *
          ((-1 : ℝ) ^ (r + 1) / (2 : ℝ) ^ (r + 1) * (1 - (2 : ℝ) ^ (r - l + 1))) by ring,
      choose_div_sub_add_one hlr, show r - l + 1 = r + 1 - l by omega]; field_simp
  have hsign : (-1 : ℝ) ^ (r + 1) = (-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ k := by
    rw [← pow_add (-1 : ℝ) (n + 1) k, show (n + 1) + k = (r + 1) + 2 * k by dsimp only [r]; omega]
    conv_rhs => rw [pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  rw [hfact, sum_range_choose_succ_mul_pow, sum_range_choose_succ_mul_pow_sub,
    show (1 + (1 : ℝ)) = 2 by norm_num, show (1 + (2 : ℝ)) = 3 by norm_num, one_pow, hsign,
    div_pow, show ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 by push_cast; ring]; field_simp; ring

/-- Closed-form evaluation of `sumA n`: `(-1)^n / (2^{n+1} (n + 1))`. -/
theorem sumA_eq (n : ℕ) : sumA n = (-1 : ℝ) ^ n / ((2 : ℝ) ^ (n + 1) * (n + 1)) := by
  rw [sumA_def]
  have h1 : ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n - k + 1),
      ∑ s ∈ Finset.range (n - k - l + 1),
        (n.choose k : ℝ) * ((n - k).choose l : ℝ) * ((n - k - l).choose s : ℝ) *
          ((-1 : ℝ) ^ (l + s) / ((2 : ℝ) ^ (n - k - s + 1) * ((n - k - l - s + 1 : ℕ) : ℝ))) =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * ((-1 : ℝ) ^ (n + 1) *
        ((-1 : ℝ) ^ k * (1 - (3 / 2 : ℝ) ^ (n - k + 1)) / ((n - k + 1 : ℕ) : ℝ))) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [← sumA_mid_l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hln : l ≤ n - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    rw [← sumA_inner_s (by omega : k + l ≤ n), Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  have h2 : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * ((-1 : ℝ) ^ (n + 1) *
        ((-1 : ℝ) ^ k * (1 - (3 / 2 : ℝ) ^ (n - k + 1)) / ((n - k + 1 : ℕ) : ℝ))) =
      ((-1 : ℝ) ^ (n + 1) / ((n : ℝ) + 1)) *
        ((∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * ((n + 1).choose k : ℝ)) -
          (-1 : ℝ) ^ (n + 1) *
            ∑ k ∈ Finset.range (n + 1), ((n + 1).choose k : ℝ) * (-3 / 2 : ℝ) ^ (n + 1 - k)) := by
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsign : (-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ (n + 1 - k) = (-1 : ℝ) ^ k := by
      rw [← pow_add, show (n + 1) + (n + 1 - k) = 2 * (n + 1 - k) + k by omega, pow_add,
        pow_mul, neg_one_sq, one_pow, one_mul]
    rw [show (-3 / 2 : ℝ) ^ (n + 1 - k) = (-1 : ℝ) ^ (n + 1 - k) * (3 / 2 : ℝ) ^ (n + 1 - k) by
        rw [show (-3 / 2 : ℝ) = (-1) * (3 / 2) by norm_num, mul_pow],
      show (n.choose k : ℝ) * ((-1 : ℝ) ^ (n + 1) *
        ((-1 : ℝ) ^ k * (1 - (3 / 2 : ℝ) ^ (n - k + 1)) / ((n - k + 1 : ℕ) : ℝ))) =
        ((n.choose k : ℝ) / ((n - k + 1 : ℕ) : ℝ)) *
          ((-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ k * (1 - (3 / 2 : ℝ) ^ (n + 1 - k))) by
        rw [show n - k + 1 = n + 1 - k by omega]; ring,
      choose_div_sub_add_one hkn, ← hsign]; ring
  have hmid : (-1 : ℝ) ^ (n + 1) * ((1 + (-3 / 2 : ℝ)) ^ (n + 1) - 1) =
      1 / (2 : ℝ) ^ (n + 1) + (-1 : ℝ) ^ n := by
    rw [show (1 + (-3 / 2 : ℝ)) ^ (n + 1) = (-1 : ℝ) ^ (n + 1) / (2 : ℝ) ^ (n + 1) by
        rw [show (1 + (-3 / 2 : ℝ)) = (-1 : ℝ) / 2 by norm_num, div_pow],
      mul_sub, mul_div_assoc', ← pow_add, show (n + 1) + (n + 1) = 2 * (n + 1) by omega,
      pow_mul, neg_one_sq, one_pow, mul_one, pow_succ (-1 : ℝ) n]; ring
  rw [h1, h2, sum_neg_one_pow_choose_succ, sum_range_choose_succ_mul_pow_sub, hmid,
    pow_succ (-1 : ℝ) n]; field_simp; ring

/-- Cancellation `A(n) - B(n) + C(n) = (1 + (-1)^n) / (2^{n+1} (n + 1))`. -/
theorem sumA_sub_sumB_add_sumC (n : ℕ) :
    sumA n - sumB n + sumC n = (1 + (-1 : ℝ) ^ n) / ((2 : ℝ) ^ (n + 1) * (n + 1)) := by
  rw [sumA_eq, sumB_eq, sumC_eq, sub_self, zero_add]

/-- Odd-index vanishing `A(n) - B(n) + C(n) = 0` for odd `n`. -/
theorem sumA_sub_sumB_add_sumC_odd {n : ℕ} (hn : Odd n) :
    sumA n - sumB n + sumC n = 0 := by
  rw [sumA_sub_sumB_add_sumC, hn.neg_one_pow]; norm_num

end AppendixA

/-! ### 2. Case 1 Step 2 & Step 3 Coefficients and Hypergeometric Identities -/
section StepCoeffs

/-- Normalized Case 1 Step 2 integral coefficient (omitting the `π^{m+n}` factor). -/
def step2Coeff (m n : ℕ) : ℝ :=
  (2 : ℝ) ^ m -
    (∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * (n : ℝ) / ((m : ℝ) + n - k)) -
    (∑ l ∈ Finset.range n, ((n - 1).choose l : ℝ) * (n : ℝ) / ((m : ℝ) + n - l))

/-- Definitional expansion of `step2Coeff`. -/
theorem step2Coeff_def (m n : ℕ) :
    step2Coeff m n = (2 : ℝ) ^ m -
      (∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * (n : ℝ) / ((m : ℝ) + n - k)) -
      (∑ l ∈ Finset.range n, ((n - 1).choose l : ℝ) * (n : ℝ) / ((m : ℝ) + n - l)) := rfl

/-- Normalized Case 1 Step 3 integral coefficient (omitting the `π^{m+n}` factor). -/
def step3Coeff (m n : ℕ) : ℝ :=
  -(2 : ℝ) ^ m +
    (∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * (n : ℝ) / ((m : ℝ) + n - k)) -
    (∑ l ∈ Finset.range n, ((n - 1).choose l : ℝ) * (n : ℝ) / ((m : ℝ) + n - l))

/-- Definitional expansion of `step3Coeff`. -/
theorem step3Coeff_def (m n : ℕ) :
    step3Coeff m n = -(2 : ℝ) ^ m +
      (∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * (n : ℝ) / ((m : ℝ) + n - k)) -
      (∑ l ∈ Finset.range n, ((n - 1).choose l : ℝ) * (n : ℝ) / ((m : ℝ) + n - l)) := rfl

private lemma ascPochhammer_eval_div_succ (k : ℕ) (c : ℝ) (hc : ∀ j ≤ k, c + j ≠ 0) :
    (ascPochhammer ℝ k).eval c / (ascPochhammer ℝ k).eval (c + 1) = c / (c + k) := by
  have hne : (ascPochhammer ℝ k).eval (c + 1) ≠ 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ascPochhammer_succ_eval]
      exact mul_ne_zero (ih fun j hj ↦ hc j (by omega))
        fun h ↦ hc (k + 1) le_rfl (by push_cast; linear_combination h)
  rw [div_eq_div_iff hne (hc k le_rfl)]
  exact (ascPochhammer_eval_succ k c).symm

/-- Hypergeometric evaluation of `∑_{k=0}^m \binom{m}{k} / (m + n - k)` for `1 ≤ n`. -/
theorem sum_choose_div_eq_ordinaryHypergeometric (m n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) / ((m : ℝ) + n - k) =
      ordinaryHypergeometric (-(m : ℝ)) (-(m : ℝ) - n) (1 - (m : ℝ) - n) (-1 : ℝ) /
        ((m : ℝ) + n) := by
  rw [Hypergeometric.ordinaryHypergeometric_neg_natCast_eq_sum_choose, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnz : ∀ j ≤ k, -(m : ℝ) - n + j ≠ 0 := fun j hj ↦ by
    have hjm : (j : ℝ) ≤ m := by exact_mod_cast (hj.trans hkm)
    linarith
  have hpoch := ascPochhammer_eval_div_succ k (-(m : ℝ) - n) hnz
  rw [show -(m : ℝ) - n + 1 = 1 - (m : ℝ) - n by ring] at hpoch
  have hmn_ne : (m : ℝ) + n ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hneg : (-(m : ℝ) - n) / (-(m : ℝ) - n + k) = ((m : ℝ) + n) / ((m : ℝ) + n - k) := by
    rw [show -(m : ℝ) - n + k = -((m : ℝ) + n - k) by ring,
      show -(m : ℝ) - n = -((m : ℝ) + n) by ring, neg_div_neg_eq]
  rw [hpoch, hneg, show (-1 : ℝ) ^ k * (m.choose k : ℝ) * (((m : ℝ) + n) / ((m : ℝ) + n - k)) *
        (-1 : ℝ) ^ k / ((m : ℝ) + n) = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) *
        ((m.choose k : ℝ) / ((m : ℝ) + n - k)) * (((m : ℝ) + n) / ((m : ℝ) + n)) by ring,
    hsign, div_self hmn_ne, one_mul, mul_one]

/-- Hypergeometric evaluation of `∑_{k=0}^{n-1} \binom{n-1}{k} / (m + n - k)`
for `1 ≤ m, 1 ≤ n`. -/
theorem sum_choose_pred_div_eq_ordinaryHypergeometric (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range n, ((n - 1).choose k : ℝ) / ((m : ℝ) + n - k) =
      ordinaryHypergeometric (1 - (n : ℝ)) (-(m : ℝ) - n) (1 - (m : ℝ) - n) (-1 : ℝ) /
        ((m : ℝ) + n) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  have h := sum_choose_div_eq_ordinaryHypergeometric (n - 1) (m' + 1 + 1) (by omega)
  have hn_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
  rw [show n - 1 + 1 = n by omega, hn_cast] at h; push_cast at h ⊢
  rw [show -((n : ℝ) - 1) = 1 - (n : ℝ) by ring,
    show (1 : ℝ) - n - (m' + 1 + 1) = -(m' + 1) - n by ring,
    show (1 : ℝ) - (n - 1) - (m' + 1 + 1) = 1 - (m' + 1) - n by ring,
    show (n : ℝ) - 1 + (m' + 1 + 1) = m' + 1 + n by ring] at h
  simpa only [show ∀ k : ℕ, (m' : ℝ) + 1 + n - k = (n : ℝ) - 1 + (m' + 1 + 1) - k from
    fun k ↦ by ring] using h

/-- Evaluation of `step2Coeff m 1` for `1 ≤ m`. -/
theorem step2Coeff_one (m : ℕ) (hm : 1 ≤ m) :
    step2Coeff m 1 = (2 : ℝ) ^ m * (1 - 2 / ((m : ℝ) + 1)) := by
  rw [step2Coeff_def, Finset.range_one, Finset.sum_singleton]
  have hsum : ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * (1 : ℝ) / ((m : ℝ) + 1 - k) =
      ((2 : ℝ) ^ (m + 1) - 1) / ((m : ℝ) + 1) := by
    have hfact : ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * (1 : ℝ) / ((m : ℝ) + 1 - k) =
        (1 / ((m : ℝ) + 1)) * ∑ k ∈ Finset.range (m + 1), ((m + 1).choose k : ℝ) * (1 : ℝ) ^ k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hcast : ((m - k + 1 : ℕ) : ℝ) = (m : ℝ) + 1 - k := by
        rw [Nat.cast_add, Nat.cast_sub hkm, Nat.cast_one]; ring
      rw [one_pow, mul_one, mul_one, ← hcast, choose_div_sub_add_one hkm]; ring
    rw [hfact, sum_range_choose_succ_mul_pow, one_pow, show (1 + (1 : ℝ)) = 2 by norm_num]; ring
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  rw [Nat.cast_one, Nat.cast_zero, sub_zero, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one,
    mul_one, hsum, pow_succ]; field_simp; ring

/-- Diagonal vanishing `step2Coeff m m = 0` for `1 ≤ m`. -/
theorem step2Coeff_self (m : ℕ) (hm : 1 ≤ m) : step2Coeff m m = 0 := by
  rw [step2Coeff_def, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul]
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  have hself : (m : ℝ) / ((m : ℝ) + m - m) = 1 := by rw [add_sub_cancel_right, div_self hm_ne]
  have hcomb : (∑ k ∈ Finset.range m, (m.choose k : ℝ) * (m : ℝ) / ((m : ℝ) + m - k)) +
      (∑ l ∈ Finset.range m, ((m - 1).choose l : ℝ) * (m : ℝ) / ((m : ℝ) + m - l)) =
      ∑ k ∈ Finset.range m, (m.choose k : ℝ) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k < m := Finset.mem_range.mp hk
    have hnat : (m - 1).choose k * m = m.choose k * (m - k) := by
      have h := Nat.choose_mul_succ_eq (m - 1) k; rwa [Nat.sub_add_cancel hm] at h
    have hreal : ((m - 1).choose k : ℝ) * (m : ℝ) = (m.choose k : ℝ) * ((m : ℝ) - k) := by
      have h' := congrArg (Nat.cast : ℕ → ℝ) hnat
      rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hkm.le] at h'
    have hden : (m : ℝ) + m - k ≠ 0 := by
      have hk' : (k : ℝ) < m := by exact_mod_cast hkm
      linarith
    rw [← add_div, hreal, show (m.choose k : ℝ) * (m : ℝ) + (m.choose k : ℝ) * ((m : ℝ) - k) =
        (m.choose k : ℝ) * ((m : ℝ) + m - k) by ring, mul_div_cancel_right₀ _ hden]
  have hbinom : (∑ k ∈ Finset.range m, (m.choose k : ℝ)) + 1 = (2 : ℝ) ^ m := by
    have h := Nat.sum_range_choose m
    rw [Finset.sum_range_succ, Nat.choose_self] at h; exact_mod_cast h
  rw [hself]; linarith

private lemma sum_choose_mul_div_eq_integral (m n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * (n : ℝ) / ((m : ℝ) + n - k) =
      (n : ℝ) * ∫ x in (0 : ℝ)..1, (1 + x) ^ m * x ^ (n - 1) := by
  have hexp : (fun x : ℝ ↦ (1 + x) ^ m * x ^ (n - 1)) =
      fun x : ℝ ↦ ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * x ^ (m - k + (n - 1)) := by
    ext x; rw [add_pow 1 x m, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [one_pow, one_mul, mul_comm _ (m.choose k : ℝ), mul_assoc, ← pow_add]
  rw [hexp, intervalIntegral.integral_finsetSum (fun k _ ↦
    Continuous.intervalIntegrable (by fun_prop) 0 1), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [intervalIntegral.integral_const_mul, integral_pow, one_pow,
    zero_pow (Nat.succ_ne_zero _), sub_zero, ← Nat.cast_add_one,
    show m - k + (n - 1) + 1 = m + n - k by omega, Nat.cast_sub (by omega : k ≤ m + n)]
  push_cast; ring

private lemma sum_choose_pred_mul_div_eq_integral (m n : ℕ) (hn : 1 ≤ n) :
    ∑ l ∈ Finset.range n, ((n - 1).choose l : ℝ) * (n : ℝ) / ((m : ℝ) + n - l) =
      (n : ℝ) * ∫ x in (0 : ℝ)..1, x ^ m * (1 + x) ^ (n - 1) := by
  have h := sum_choose_mul_div_eq_integral (n - 1) (m + 1) (Nat.le_add_left 1 m)
  have hL : ∑ l ∈ Finset.range n, ((n - 1).choose l : ℝ) * (n : ℝ) / ((m : ℝ) + n - l) =
      ((n : ℝ) / ((m + 1 : ℕ) : ℝ)) * ∑ k ∈ Finset.range (n - 1 + 1),
        ((n - 1).choose k : ℝ) * ((m + 1 : ℕ) : ℝ) / (((n - 1 : ℕ) : ℝ) + (m + 1 : ℕ) - k) := by
    rw [show n - 1 + 1 = n by omega, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Nat.cast_sub hn, show ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 by push_cast; ring]
    field_simp; ring
  rw [hL, h, show (∫ x in (0 : ℝ)..1, (1 + x) ^ (n - 1) * x ^ (m + 1 - 1)) =
      ∫ x in (0 : ℝ)..1, x ^ m * (1 + x) ^ (n - 1) from
    intervalIntegral.integral_congr fun x _ ↦ by rw [Nat.add_sub_cancel, mul_comm]]
  field_simp

private lemma integral_by_parts_pow_one_add (m n : ℕ) (hm : 1 ≤ m) :
    (n : ℝ) * ∫ x in (0 : ℝ)..1, x ^ m * (1 + x) ^ (n - 1) =
      (2 : ℝ) ^ n - (m : ℝ) * ∫ x in (0 : ℝ)..1, (1 + x) ^ n * x ^ (m - 1) := by
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun x : ℝ ↦ x ^ m) (u' := fun x : ℝ ↦ (m : ℝ) * x ^ (m - 1))
    (v := fun x : ℝ ↦ (1 + x) ^ n) (v' := fun x : ℝ ↦ (n : ℝ) * (1 + x) ^ (n - 1))
    (fun x _ ↦ hasDerivAt_pow m x)
    (fun x _ ↦ by simpa [Function.comp_def] using
      (hasDerivAt_pow n (1 + x)).comp x ((hasDerivAt_id x).const_add 1))
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  rw [one_pow, one_mul, zero_pow (by omega : m ≠ 0), zero_mul, sub_zero,
    show (1 + (1 : ℝ)) = 2 by norm_num] at hibp
  have hL : (∫ x in (0 : ℝ)..1, x ^ m * ((n : ℝ) * (1 + x) ^ (n - 1))) =
      (n : ℝ) * ∫ x in (0 : ℝ)..1, x ^ m * (1 + x) ^ (n - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  have hR : (∫ x in (0 : ℝ)..1, (m : ℝ) * x ^ (m - 1) * (1 + x) ^ n) =
      (m : ℝ) * ∫ x in (0 : ℝ)..1, (1 + x) ^ n * x ^ (m - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  rw [hL, hR] at hibp; exact hibp

/-- Antisymmetry `step2Coeff m n = -step2Coeff n m` for `1 ≤ m, 1 ≤ n`. -/
theorem step2Coeff_swap (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    step2Coeff m n = -step2Coeff n m := by
  rw [step2Coeff_def, step2Coeff_def, sum_choose_mul_div_eq_integral m n hn,
    sum_choose_pred_mul_div_eq_integral m n hn, sum_choose_mul_div_eq_integral n m hm,
    sum_choose_pred_mul_div_eq_integral n m hm, integral_by_parts_pow_one_add m n hm,
    integral_by_parts_pow_one_add n m hn]; ring

/-- Symmetry `step3Coeff m n = step3Coeff n m` for `1 ≤ m, 1 ≤ n`. -/
theorem step3Coeff_swap (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    step3Coeff m n = step3Coeff n m := by
  rw [step3Coeff_def, step3Coeff_def, sum_choose_mul_div_eq_integral m n hn,
    sum_choose_pred_mul_div_eq_integral m n hn, sum_choose_mul_div_eq_integral n m hm,
    sum_choose_pred_mul_div_eq_integral n m hm, integral_by_parts_pow_one_add m n hm,
    integral_by_parts_pow_one_add n m hn]; ring

/-- Hypergeometric form of `step2Coeff m n` for `1 ≤ m, 1 ≤ n`. -/
theorem step2Coeff_eq_hypergeometric (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    step2Coeff m n = (2 : ℝ) ^ m - (n : ℝ) / ((m : ℝ) + n) *
      (ordinaryHypergeometric (-(m : ℝ)) (-(m : ℝ) - n) (1 - (m : ℝ) - n) (-1 : ℝ) +
        ordinaryHypergeometric (1 - (n : ℝ)) (-(m : ℝ) - n) (1 - (m : ℝ) - n) (-1 : ℝ)) := by
  rw [step2Coeff_def]
  simp_rw [mul_div_right_comm _ (n : ℝ), mul_comm _ (n : ℝ), ← Finset.mul_sum]
  rw [sum_choose_div_eq_ordinaryHypergeometric m n hn,
    sum_choose_pred_div_eq_ordinaryHypergeometric m n hm hn]; ring

/-- Hypergeometric form of `step3Coeff m n` for `1 ≤ m, 1 ≤ n`. -/
theorem step3Coeff_eq_hypergeometric (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    step3Coeff m n = -(2 : ℝ) ^ m + (n : ℝ) / ((m : ℝ) + n) *
      (ordinaryHypergeometric (-(m : ℝ)) (-(m : ℝ) - n) (1 - (m : ℝ) - n) (-1 : ℝ) -
        ordinaryHypergeometric (1 - (n : ℝ)) (-(m : ℝ) - n) (1 - (m : ℝ) - n) (-1 : ℝ)) := by
  rw [step3Coeff_def]
  simp_rw [mul_div_right_comm _ (n : ℝ), mul_comm _ (n : ℝ), ← Finset.mul_sum]
  rw [sum_choose_div_eq_ordinaryHypergeometric m n hn,
    sum_choose_pred_div_eq_ordinaryHypergeometric m n hm hn]; ring

end StepCoeffs

/-! ### 3. Hypergeometric Weight Formula for `w_{\Gamma_n}` and Closed-Form Identity -/
section GammaWeight

/-- Hypergeometric expression for the Kontsevich weight `w_{\Gamma_n}` of Case 1. -/
def gammaWeightHypergeom (n : ℕ) : ℝ :=
  (1 / (2 : ℝ) ^ (n + 2)) *
    ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n - k + 1),
      (n.choose k : ℝ) * ((n - k).choose l : ℝ) *
        ((-1 : ℝ) ^ l / (((n - k - l + 1 : ℕ) : ℝ) * ((l + 1 : ℕ) : ℝ))) *
        ((-1 : ℝ) ^ k * (2 : ℝ) ^ (n - k - l + 1) -
          (((l + 1 : ℕ) : ℝ) / ((n - k + 2 : ℕ) : ℝ)) *
            (ordinaryHypergeometric (-(l : ℝ)) (-(n : ℝ) + k - 2) (-(n : ℝ) + k - 1) (-1 : ℝ) +
              (-1 : ℝ) ^ k *
                ordinaryHypergeometric (-(n : ℝ) + k + l - 1) (-(n : ℝ) + k - 2)
                  (-(n : ℝ) + k - 1) (-1 : ℝ)))

/-- Definitional expansion of `gammaWeightHypergeom`. -/
theorem gammaWeightHypergeom_def (n : ℕ) :
    gammaWeightHypergeom n = (1 / (2 : ℝ) ^ (n + 2)) *
      ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n - k + 1),
        (n.choose k : ℝ) * ((n - k).choose l : ℝ) *
          ((-1 : ℝ) ^ l / (((n - k - l + 1 : ℕ) : ℝ) * ((l + 1 : ℕ) : ℝ))) *
          ((-1 : ℝ) ^ k * (2 : ℝ) ^ (n - k - l + 1) -
            (((l + 1 : ℕ) : ℝ) / ((n - k + 2 : ℕ) : ℝ)) *
              (ordinaryHypergeometric (-(l : ℝ)) (-(n : ℝ) + k - 2) (-(n : ℝ) + k - 1) (-1 : ℝ) +
                (-1 : ℝ) ^ k *
                  ordinaryHypergeometric (-(n : ℝ) + k + l - 1) (-(n : ℝ) + k - 2)
                    (-(n : ℝ) + k - 1) (-1 : ℝ))) := rfl

/-- Reduction of `gammaWeightHypergeom n` to the Step 2 / Step 3 coefficient sum. -/
theorem gammaWeightHypergeom_eq_sum_stepCoeff (n : ℕ) :
    gammaWeightHypergeom n = (1 / (2 : ℝ) ^ (n + 2)) *
      ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n - k + 1),
        (n.choose k : ℝ) * ((n - k).choose l : ℝ) *
          ((-1 : ℝ) ^ l / (((n - k - l + 1 : ℕ) : ℝ) * ((l + 1 : ℕ) : ℝ))) *
          (if Even k then step2Coeff (n - k - l + 1) (l + 1)
            else step3Coeff (n - k - l + 1) (l + 1)) := by
  rw [gammaWeightHypergeom_def]; congr 1
  refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun l hl ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hln : l ≤ n - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have hm_cast : ((n - k - l + 1 : ℕ) : ℝ) = (n : ℝ) - k - l + 1 := by
    rw [Nat.cast_add, Nat.cast_sub hln, Nat.cast_sub hkn, Nat.cast_one]
  have hr_cast : ((l + 1 : ℕ) : ℝ) = (l : ℝ) + 1 := by push_cast; ring
  have hsum_cast : ((n - k - l + 1 : ℕ) : ℝ) + ((l + 1 : ℕ) : ℝ) = ((n - k + 2 : ℕ) : ℝ) := by
    rw [hm_cast, hr_cast, Nat.cast_add, Nat.cast_sub hkn]; push_cast; ring
  have hb : -((n - k - l + 1 : ℕ) : ℝ) - ((l + 1 : ℕ) : ℝ) = -(n : ℝ) + k - 2 := by
    rw [hm_cast, hr_cast]; ring
  have hc : 1 - ((n - k - l + 1 : ℕ) : ℝ) - ((l + 1 : ℕ) : ℝ) = -(n : ℝ) + k - 1 := by
    rw [hm_cast, hr_cast]; ring
  have ha1 : -((n - k - l + 1 : ℕ) : ℝ) = -(n : ℝ) + k + l - 1 := by rw [hm_cast]; ring
  have ha2 : 1 - ((l + 1 : ℕ) : ℝ) = -(l : ℝ) := by rw [hr_cast]; ring
  split_ifs with he
  · rw [step2Coeff_eq_hypergeometric _ _ (Nat.le_add_left 1 _) (Nat.le_add_left 1 _),
      he.neg_one_pow, one_mul, one_mul, hsum_cast, hb, hc, ha1, ha2]; ring
  · rw [step3Coeff_eq_hypergeometric _ _ (Nat.le_add_left 1 _) (Nat.le_add_left 1 _),
      (Nat.not_even_iff_odd.mp he).neg_one_pow, hsum_cast, hb, hc, ha1, ha2]; ring

private lemma intervalIntegrable_one_add_mul (m r : ℕ) :
    IntervalIntegrable (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, (1 + t) ^ (m - 1) * s ^ (r - 1))
      MeasureTheory.volume 0 1 := by
  rw [show (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, (1 + t) ^ (m - 1) * s ^ (r - 1)) =
      fun t : ℝ ↦ (1 + t) ^ (m - 1) * (t ^ (r - 1 + 1) / ((r - 1 : ℕ) + 1 : ℝ)) from
    funext fun t ↦ by rw [intervalIntegral.integral_const_mul, integral_pow,
      zero_pow (Nat.succ_ne_zero _), sub_zero]]
  exact Continuous.intervalIntegrable (by fun_prop) 0 1

private lemma intervalIntegrable_mul_one_add (m r : ℕ) :
    IntervalIntegrable (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, s ^ (m - 1) * (1 + t) ^ (r - 1))
      MeasureTheory.volume 0 1 := by
  rw [show (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, s ^ (m - 1) * (1 + t) ^ (r - 1)) =
      fun t : ℝ ↦ (t ^ (m - 1 + 1) / ((m - 1 : ℕ) + 1 : ℝ)) * (1 + t) ^ (r - 1) from
    funext fun t ↦ by rw [intervalIntegral.integral_mul_const, integral_pow,
      zero_pow (Nat.succ_ne_zero _), sub_zero]]
  exact Continuous.intervalIntegrable (by fun_prop) 0 1

private lemma iterated_integral_one_add_mul (m r : ℕ) (hm : 1 ≤ m) (hr : 1 ≤ r) :
    (∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..t, (1 + t) ^ (m - 1) * s ^ (r - 1)) =
      ((2 : ℝ) ^ m - (r : ℝ) * ∫ t in (0 : ℝ)..1, (1 + t) ^ m * t ^ (r - 1)) /
        ((m : ℝ) * r) := by
  have h1 : ∀ t : ℝ, (∫ s in (0 : ℝ)..t, (1 + t) ^ (m - 1) * s ^ (r - 1)) =
      (1 + t) ^ (m - 1) * (t ^ r / (r : ℝ)) := fun t ↦ by
    rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero _),
      sub_zero, ← Nat.cast_add_one, show r - 1 + 1 = r by omega]
  have ha : (∫ t in (0 : ℝ)..1, (1 + t) ^ (m - 1) * (t ^ r / (r : ℝ))) =
      (1 / (r : ℝ)) * ∫ t in (0 : ℝ)..1, t ^ r * (1 + t) ^ (m - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  simp_rw [h1]; rw [ha]; field_simp [hm_ne, hr_ne]
  rw [mul_comm _ (m : ℝ), integral_by_parts_pow_one_add r m hr]

private lemma iterated_integral_mul_one_add (m r : ℕ) (hm : 1 ≤ m) (hr : 1 ≤ r) :
    (∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..t, s ^ (m - 1) * (1 + t) ^ (r - 1)) =
      ((r : ℝ) * ∫ t in (0 : ℝ)..1, t ^ m * (1 + t) ^ (r - 1)) / ((m : ℝ) * r) := by
  have h2 : ∀ t : ℝ, (∫ s in (0 : ℝ)..t, s ^ (m - 1) * (1 + t) ^ (r - 1)) =
      (t ^ m / (m : ℝ)) * (1 + t) ^ (r - 1) := fun t ↦ by
    rw [intervalIntegral.integral_mul_const, integral_pow, zero_pow (Nat.succ_ne_zero _),
      sub_zero, ← Nat.cast_add_one, show m - 1 + 1 = m by omega]
  have hb : (∫ t in (0 : ℝ)..1, (t ^ m / (m : ℝ)) * (1 + t) ^ (r - 1)) =
      (1 / (m : ℝ)) * ∫ t in (0 : ℝ)..1, t ^ m * (1 + t) ^ (r - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  simp_rw [h2]; rw [hb]; field_simp [hm_ne, hr_ne]

private lemma stepCoeff_term_eq_iterated_integral (n k l : ℕ) :
    ((-1 : ℝ) ^ l / (((n - k - l + 1 : ℕ) : ℝ) * ((l + 1 : ℕ) : ℝ))) *
        (if Even k then step2Coeff (n - k - l + 1) (l + 1)
          else step3Coeff (n - k - l + 1) (l + 1)) =
      ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..t,
        ((-1 : ℝ) ^ k * (1 + t) ^ (n - k - l) * (-s) ^ l - s ^ (n - k - l) * (-(1 + t)) ^ l) := by
  set m := n - k - l + 1; set r := l + 1
  have hm : 1 ≤ m := Nat.le_add_left 1 _
  have hr : 1 ≤ r := Nat.le_add_left 1 _
  have hs1 : ∀ s : ℝ, (-1 : ℝ) ^ l * s ^ l = (-s) ^ l := fun s ↦ by rw [← mul_pow, neg_one_mul]
  have hs2 : ∀ t : ℝ, (-1 : ℝ) ^ l * (1 + t) ^ l = (-(1 + t)) ^ l := fun t ↦ by
    rw [← mul_pow, neg_one_mul]
  have hsub : step2Coeff m r / ((m : ℝ) * r) = ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..t,
      ((1 + t) ^ (m - 1) * s ^ (r - 1) - s ^ (m - 1) * (1 + t) ^ (r - 1)) := by
    have hsub_in : ∀ t : ℝ, (∫ s in (0 : ℝ)..t,
        ((1 + t) ^ (m - 1) * s ^ (r - 1) - s ^ (m - 1) * (1 + t) ^ (r - 1))) =
        (∫ s in (0 : ℝ)..t, (1 + t) ^ (m - 1) * s ^ (r - 1)) -
        (∫ s in (0 : ℝ)..t, s ^ (m - 1) * (1 + t) ^ (r - 1)) := fun t ↦
      intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 t)
        (Continuous.intervalIntegrable (by fun_prop) 0 t)
    simp_rw [hsub_in]
    rw [intervalIntegral.integral_sub (intervalIntegrable_one_add_mul m r)
        (intervalIntegrable_mul_one_add m r), iterated_integral_one_add_mul m r hm hr,
      iterated_integral_mul_one_add m r hm hr, step2Coeff_def,
      sum_choose_mul_div_eq_integral m r hr, sum_choose_pred_mul_div_eq_integral m r hr]; ring
  have hadd : step3Coeff m r / ((m : ℝ) * r) = -∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..t,
      ((1 + t) ^ (m - 1) * s ^ (r - 1) + s ^ (m - 1) * (1 + t) ^ (r - 1)) := by
    have hadd_in : ∀ t : ℝ, (∫ s in (0 : ℝ)..t,
        ((1 + t) ^ (m - 1) * s ^ (r - 1) + s ^ (m - 1) * (1 + t) ^ (r - 1))) =
        (∫ s in (0 : ℝ)..t, (1 + t) ^ (m - 1) * s ^ (r - 1)) +
        (∫ s in (0 : ℝ)..t, s ^ (m - 1) * (1 + t) ^ (r - 1)) := fun t ↦
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 t)
        (Continuous.intervalIntegrable (by fun_prop) 0 t)
    simp_rw [hadd_in]
    rw [intervalIntegral.integral_add (intervalIntegrable_one_add_mul m r)
        (intervalIntegrable_mul_one_add m r), iterated_integral_one_add_mul m r hm hr,
      iterated_integral_mul_one_add m r hm hr, step3Coeff_def,
      sum_choose_mul_div_eq_integral m r hr, sum_choose_pred_mul_div_eq_integral m r hr]; ring
  split_ifs with hk
  · rw [show ((-1 : ℝ) ^ l / ((m : ℝ) * r)) * step2Coeff m r =
        (-1 : ℝ) ^ l * (step2Coeff m r / ((m : ℝ) * r)) by ring, hsub,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [Nat.add_sub_cancel, Nat.add_sub_cancel, hk.neg_one_pow, one_mul, mul_sub,
      show (-1 : ℝ) ^ l * ((1 + t) ^ (n - k - l) * s ^ l) =
        (1 + t) ^ (n - k - l) * ((-1 : ℝ) ^ l * s ^ l) by ring,
      show (-1 : ℝ) ^ l * (s ^ (n - k - l) * (1 + t) ^ l) =
        s ^ (n - k - l) * ((-1 : ℝ) ^ l * (1 + t) ^ l) by ring, hs1 s, hs2 t]
  · rw [show ((-1 : ℝ) ^ l / ((m : ℝ) * r)) * step3Coeff m r =
        (-1 : ℝ) ^ l * (step3Coeff m r / ((m : ℝ) * r)) by ring, hadd, mul_neg,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [Nat.add_sub_cancel, Nat.add_sub_cancel, (Nat.not_even_iff_odd.mp hk).neg_one_pow,
      neg_one_mul, show -((-1 : ℝ) ^ l * ((1 + t) ^ (n - k - l) * s ^ l +
        s ^ (n - k - l) * (1 + t) ^ l)) = -((1 + t) ^ (n - k - l) * ((-1 : ℝ) ^ l * s ^ l)) -
        s ^ (n - k - l) * ((-1 : ℝ) ^ l * (1 + t) ^ l) by ring, hs1 s, hs2 t]; ring

private lemma trinomial_pow (a b c : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n - k + 1),
      (n.choose k : ℝ) * ((n - k).choose l : ℝ) * a ^ k * b ^ l * c ^ (n - k - l) =
      (a + b + c) ^ n := by
  rw [add_assoc, add_pow a (b + c) n]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [add_pow b c (n - k), Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

/-- Closed-form evaluation of `gammaWeightHypergeom n`:
`(1 - (-1)^n) / (2^{n+2} * (n + 1) * (n + 2))`. -/
theorem gammaWeightHypergeom_eq_closed (n : ℕ) :
    gammaWeightHypergeom n = (1 - (-1 : ℝ) ^ n) / ((2 : ℝ) ^ (n + 2) * (n + 1) * (n + 2)) := by
  rw [gammaWeightHypergeom_eq_sum_stepCoeff]
  let g : ℕ → ℕ → ℝ → ℝ → ℝ := fun k l t s ↦ (n.choose k : ℝ) * ((n - k).choose l : ℝ) *
    ((-1 : ℝ) ^ k * (1 + t) ^ (n - k - l) * (-s) ^ l - s ^ (n - k - l) * (-(1 + t)) ^ l)
  have hstep : ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n - k + 1),
      (n.choose k : ℝ) * ((n - k).choose l : ℝ) *
        ((-1 : ℝ) ^ l / (((n - k - l + 1 : ℕ) : ℝ) * ((l + 1 : ℕ) : ℝ))) *
        (if Even k then step2Coeff (n - k - l + 1) (l + 1)
          else step3Coeff (n - k - l + 1) (l + 1)) =
      ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n - k + 1),
        ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..t, g k l t s := by
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [mul_assoc, stepCoeff_term_eq_iterated_integral, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ by rw [← intervalIntegral.integral_const_mul]
  have houter_int : ∀ k l, IntervalIntegrable (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, g k l t s)
      MeasureTheory.volume 0 1 := fun k l ↦ by
    rw [show (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, g k l t s) = fun t : ℝ ↦
        (n.choose k : ℝ) * ((n - k).choose l : ℝ) *
          ((-1 : ℝ) ^ k * (1 + t) ^ (n - k - l) * ((-1 : ℝ) ^ l * t ^ (l + 1) / ((l : ℝ) + 1)) -
            t ^ (n - k - l + 1) / ((n - k - l : ℕ) + 1 : ℝ) * (-(1 + t)) ^ l) from funext fun t ↦ by
      have hpow1 : (∫ s in (0 : ℝ)..t, (-s) ^ l) = (-1 : ℝ) ^ l * t ^ (l + 1) / ((l : ℝ) + 1) := by
        rw [show (fun s : ℝ ↦ (-s) ^ l) = fun s : ℝ ↦ (-1 : ℝ) ^ l * s ^ l from funext fun s ↦ by
            rw [← mul_pow, neg_one_mul], intervalIntegral.integral_const_mul, integral_pow,
          zero_pow (Nat.succ_ne_zero l), sub_zero]; ring
      rw [show (fun s : ℝ ↦ g k l t s) = fun s : ℝ ↦
          ((n.choose k : ℝ) * ((n - k).choose l : ℝ) * (-1 : ℝ) ^ k * (1 + t) ^ (n - k - l)) *
            (-s) ^ l - ((n.choose k : ℝ) * ((n - k).choose l : ℝ) * (-(1 + t)) ^ l) *
            s ^ (n - k - l) from funext fun s ↦ by dsimp only [g]; ring,
        intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 t)
          (Continuous.intervalIntegrable (by fun_prop) 0 t),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hpow1,
        integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]; ring]
    exact Continuous.intervalIntegrable (by fun_prop) 0 1
  have hswap : ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n - k + 1),
      (∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..t, g k l t s) =
      ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..t,
        ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n - k + 1), g k l t s := by
    have hswap_l : ∀ k, (∑ l ∈ Finset.range (n - k + 1),
        ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..t, g k l t s) =
        ∫ t in (0 : ℝ)..1, ∑ l ∈ Finset.range (n - k + 1), ∫ s in (0 : ℝ)..t, g k l t s :=
      fun k ↦ (intervalIntegral.integral_finsetSum fun l _ ↦ houter_int k l).symm
    rw [Finset.sum_congr rfl fun k _ ↦ hswap_l k]
    have hsum_eq : (∑ k ∈ Finset.range (n + 1),
        ∫ t in (0 : ℝ)..1, ∑ l ∈ Finset.range (n - k + 1), ∫ s in (0 : ℝ)..t, g k l t s) =
        ∫ t in (0 : ℝ)..1, ∑ k ∈ Finset.range (n + 1),
          ∑ l ∈ Finset.range (n - k + 1), ∫ s in (0 : ℝ)..t, g k l t s := by
      have hi := intervalIntegral.integral_finsetSum (s := Finset.range (n + 1))
        (f := fun k t ↦ ∑ l ∈ Finset.range (n - k + 1), ∫ s in (0 : ℝ)..t, g k l t s)
        fun k _ ↦ by
          have hs := IntervalIntegrable.sum (Finset.range (n - k + 1))
            (f := fun l t ↦ ∫ s in (0 : ℝ)..t, g k l t s) fun l _ ↦ houter_int k l
          simpa only [Finset.sum_fn] using hs
      simpa only [Finset.sum_apply] using hi.symm
    rw [hsum_eq]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hinner_l : ∀ k, (∑ l ∈ Finset.range (n - k + 1), ∫ s in (0 : ℝ)..t, g k l t s) =
        ∫ s in (0 : ℝ)..t, ∑ l ∈ Finset.range (n - k + 1), g k l t s := fun k ↦
      (intervalIntegral.integral_finsetSum fun l _ ↦
        Continuous.intervalIntegrable (by fun_prop) 0 t).symm
    rw [Finset.sum_congr rfl fun k _ ↦ hinner_l k]
    have hi2 := intervalIntegral.integral_finsetSum (s := Finset.range (n + 1))
      (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := t)
      (f := fun k s ↦ ∑ l ∈ Finset.range (n - k + 1), g k l t s)
      fun k _ ↦ by
        have hs : IntervalIntegrable (∑ l ∈ Finset.range (n - k + 1), fun s ↦ g k l t s)
            MeasureTheory.volume 0 t :=
          IntervalIntegrable.sum (Finset.range (n - k + 1))
            (f := fun l s ↦ g k l t s) fun l _ ↦ Continuous.intervalIntegrable (by fun_prop) 0 t
        simpa only [Finset.sum_fn] using hs
    simpa only [Finset.sum_apply] using hi2.symm
  have hsum_g : ∀ t s : ℝ, ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n - k + 1), g k l t s =
      (1 - (-1 : ℝ) ^ n) * (t - s) ^ n := fun t s ↦ by
    have h1 := trinomial_pow (-1) (-s) (1 + t) n
    have h2 := trinomial_pow 1 (-(1 + t)) s n
    rw [show (-1 + -s + (1 + t)) = t - s by ring] at h1
    rw [show (1 + -(1 + t) + s) = -(t - s) by ring, neg_pow] at h2
    have hsplit : ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n - k + 1), g k l t s =
        (∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n - k + 1),
          (n.choose k : ℝ) * ((n - k).choose l : ℝ) * (-1 : ℝ) ^ k * (-s) ^ l *
            (1 + t) ^ (n - k - l)) -
        (∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n - k + 1),
          (n.choose k : ℝ) * ((n - k).choose l : ℝ) * (1 : ℝ) ^ k * (-(1 + t)) ^ l *
            s ^ (n - k - l)) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      dsimp only [g]; rw [one_pow, mul_one]; ring
    rw [hsplit, h1, h2]; ring
  have hint_ts : (∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..t, (t - s) ^ n) =
      1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
    have hinner : ∀ t : ℝ, (∫ s in (0 : ℝ)..t, (t - s) ^ n) = t ^ (n + 1) / ((n : ℝ) + 1) :=
      fun t ↦ by rw [intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ n) t, sub_self, sub_zero,
        integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero]
    simp_rw [hinner, div_eq_mul_inv]
    rw [intervalIntegral.integral_mul_const, integral_pow, one_pow,
      zero_pow (Nat.succ_ne_zero (n + 1)), sub_zero]
    push_cast; field_simp; ring
  rw [hstep, hswap]; simp_rw [hsum_g, intervalIntegral.integral_const_mul]
  rw [hint_ts, pow_add (2 : ℝ) n 2, show (2 : ℝ) ^ 2 = 4 by norm_num]; field_simp

/-- Vanishing of `gammaWeightHypergeom n` for even `n`. -/
theorem gammaWeightHypergeom_even {n : ℕ} (hn : Even n) : gammaWeightHypergeom n = 0 := by
  rw [gammaWeightHypergeom_eq_closed, hn.neg_one_pow]; norm_num

end GammaWeight

/-! ### 4. Tables 1 and 2 Explicit Values -/
section Tables

/-- Closed-form Kontsevich weight `w_{\Upsilon_n}` of Case 2 (Table 2 formula). -/
def upsilonWeightFormula (n : ℕ) : ℝ :=
  (1 + (-1 : ℝ) ^ n) / ((2 : ℝ) ^ (n + 1) * (n + 1))

/-- Definitional expansion of `upsilonWeightFormula`. -/
theorem upsilonWeightFormula_def (n : ℕ) :
    upsilonWeightFormula n = (1 + (-1 : ℝ) ^ n) / ((2 : ℝ) ^ (n + 1) * (n + 1)) := rfl

/-- Equality between the Appendix A combination `A(n) - B(n) + C(n)` and
`upsilonWeightFormula n`. -/
theorem sumA_sub_sumB_add_sumC_eq_upsilonWeightFormula (n : ℕ) :
    sumA n - sumB n + sumC n = upsilonWeightFormula n := by
  rw [sumA_sub_sumB_add_sumC, upsilonWeightFormula_def]

/-- Odd-index vanishing of `upsilonWeightFormula n`. -/
theorem upsilonWeightFormula_odd {n : ℕ} (hn : Odd n) : upsilonWeightFormula n = 0 := by
  rw [upsilonWeightFormula_def, hn.neg_one_pow]; norm_num

/-- Table 1 entry `w_{\Gamma_0} = 0`. -/
theorem gammaWeightHypergeom_zero : gammaWeightHypergeom 0 = 0 := by
  rw [gammaWeightHypergeom_eq_closed]; norm_num
/-- Table 1 entry `w_{\Gamma_1} = 1/24`. -/
theorem gammaWeightHypergeom_one : gammaWeightHypergeom 1 = 1 / 24 := by
  rw [gammaWeightHypergeom_eq_closed]; norm_num
/-- Table 1 entry `w_{\Gamma_2} = 0`. -/
theorem gammaWeightHypergeom_two : gammaWeightHypergeom 2 = 0 := by
  rw [gammaWeightHypergeom_eq_closed]; norm_num
/-- Table 1 entry `w_{\Gamma_3} = 1/320`. -/
theorem gammaWeightHypergeom_three : gammaWeightHypergeom 3 = 1 / 320 := by
  rw [gammaWeightHypergeom_eq_closed]; norm_num
/-- Table 1 entry `w_{\Gamma_4} = 0`. -/
theorem gammaWeightHypergeom_four : gammaWeightHypergeom 4 = 0 := by
  rw [gammaWeightHypergeom_eq_closed]; norm_num
/-- Table 1 entry `w_{\Gamma_5} = 1/2688`. -/
theorem gammaWeightHypergeom_five : gammaWeightHypergeom 5 = 1 / 2688 := by
  rw [gammaWeightHypergeom_eq_closed]; norm_num
/-- Table 1 entry `w_{\Gamma_6} = 0`. -/
theorem gammaWeightHypergeom_six : gammaWeightHypergeom 6 = 0 := by
  rw [gammaWeightHypergeom_eq_closed]; norm_num
/-- Table 1 entry `w_{\Gamma_7} = 1/18432`. -/
theorem gammaWeightHypergeom_seven : gammaWeightHypergeom 7 = 1 / 18432 := by
  rw [gammaWeightHypergeom_eq_closed]; norm_num
/-- Table 1 entry `w_{\Gamma_8} = 0`. -/
theorem gammaWeightHypergeom_eight : gammaWeightHypergeom 8 = 0 := by
  rw [gammaWeightHypergeom_eq_closed]; norm_num
/-- Table 1 entry `w_{\Gamma_9} = 1/112640`. -/
theorem gammaWeightHypergeom_nine : gammaWeightHypergeom 9 = 1 / 112640 := by
  rw [gammaWeightHypergeom_eq_closed]; norm_num

/-- Table 2 entry `w_{\Upsilon_0} = 1`. -/
theorem upsilonWeightFormula_zero : upsilonWeightFormula 0 = 1 := by
  rw [upsilonWeightFormula_def]; norm_num
/-- Table 2 entry `w_{\Upsilon_1} = 0`. -/
theorem upsilonWeightFormula_one : upsilonWeightFormula 1 = 0 := by
  rw [upsilonWeightFormula_def]; norm_num
/-- Table 2 entry `w_{\Upsilon_2} = 1/12`. -/
theorem upsilonWeightFormula_two : upsilonWeightFormula 2 = 1 / 12 := by
  rw [upsilonWeightFormula_def]; norm_num
/-- Table 2 entry `w_{\Upsilon_3} = 0`. -/
theorem upsilonWeightFormula_three : upsilonWeightFormula 3 = 0 := by
  rw [upsilonWeightFormula_def]; norm_num
/-- Table 2 entry `w_{\Upsilon_4} = 1/80`. -/
theorem upsilonWeightFormula_four : upsilonWeightFormula 4 = 1 / 80 := by
  rw [upsilonWeightFormula_def]; norm_num
/-- Table 2 entry `w_{\Upsilon_5} = 0`. -/
theorem upsilonWeightFormula_five : upsilonWeightFormula 5 = 0 := by
  rw [upsilonWeightFormula_def]; norm_num
/-- Table 2 entry `w_{\Upsilon_6} = 1/448`. -/
theorem upsilonWeightFormula_six : upsilonWeightFormula 6 = 1 / 448 := by
  rw [upsilonWeightFormula_def]; norm_num
/-- Table 2 entry `w_{\Upsilon_7} = 0`. -/
theorem upsilonWeightFormula_seven : upsilonWeightFormula 7 = 0 := by
  rw [upsilonWeightFormula_def]; norm_num
/-- Table 2 entry `w_{\Upsilon_8} = 1/2304`. -/
theorem upsilonWeightFormula_eight : upsilonWeightFormula 8 = 1 / 2304 := by
  rw [upsilonWeightFormula_def]; norm_num
/-- Table 2 entry `w_{\Upsilon_9} = 0`. -/
theorem upsilonWeightFormula_nine : upsilonWeightFormula 9 = 0 := by
  rw [upsilonWeightFormula_def]; norm_num

end Tables

end Papers.arxiv_1912_08742

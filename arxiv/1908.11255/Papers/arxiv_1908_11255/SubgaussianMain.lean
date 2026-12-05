module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vishesh Jain, "Quantitative invertibility of random matrices: a combinatorial perspective",
arXiv:1908.11255v3 (2021-09-03), https://arxiv.org/abs/1908.11255, published in Discrete Analysis
2021:10 (doi:10.19086/da.27994, published 2021-09-06). Original paper copyright (c) 2019-2021
Vishesh Jain, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_1908_11255.SubgaussianStrata

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Set.Card

/-!
# Subgaussian Counting, Dyadic Rich-Stratum Elimination, and Main Subgaussian Theorem

Counting bound for Gaussian-integer approximations of subgaussian rich vectors, exponential
elimination of individual dyadic rich strata and the full rich stratum, and the main subgaussian
smoothed-analysis least-singular-value theorem of Vishesh Jain, *Quantitative invertibility of
random matrices: a combinatorial perspective* (`arXiv:1908.11255v3`, Section 3).

## Main declarations

* `counting_subgaussian`: upper bound on the cardinality of `approxRichSubgJL` via the continuous
  inverse Littlewood–Offord theorem and mod-`p` injectivity.
* `jl_subgaussian`: exponential probability bound for each dyadic rich stratum `richSubgJL`.
* `eliminate_rich_subgaussian`: exponential probability bound for the entire rich stratum
  `richSubg`.
* `main_subgaussian`, `main_subgaussian_of_le_inv_sq`: main smoothed-analysis invertibility
  theorem for i.i.d. centered unit-variance subgaussian complex random matrices.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1908.11255v3`), Section 3:
- Proposition 3.15: `counting_subgaussian`.
- Proposition 3.12: `jl_subgaussian`.
- Proposition 3.8: `eliminate_rich_subgaussian`.
- Theorem 3.2: `main_subgaussian` (for the full range of `α`) and
  `main_subgaussian_of_le_inv_sq` (with the literal exponent `-300 * log(α⁻¹) / log n` when
  `α ≤ n⁻¹`).

## Formalization notes

See `README.md` (`## Formalization Notes`) for the exponent repair `-300 * (1 + log(α⁻¹)/log n)`
in `main_subgaussian` when `α > n⁻¹`.
-/

public section
noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_1908_11255

open ProbabilityTheory

/-! ### 1. Elementary asymptotic helper lemmas -/

section AsymptoticHelpers

private lemma log_two_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
  have h2 : (1 : ℝ) < Real.log 4 :=
    (Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 4)).mpr (by linarith [Real.exp_one_lt_d9])
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
  linarith

private lemma log_two_le_one : Real.log 2 ≤ 1 := by
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

private lemma exp_half_le_two_rpow {u : ℝ} (hu : 0 ≤ u) : Real.exp (u / 2) ≤ (2 : ℝ) ^ u := by
  rw [Real.rpow_def_of_pos zero_lt_two]; exact Real.exp_le_exp.mpr (by nlinarith [log_two_gt_half])

private lemma exp_neg_le_two_rpow_neg {u : ℝ} (hu : 0 ≤ u) : Real.exp (-u) ≤ (2 : ℝ) ^ (-u) := by
  rw [Real.rpow_def_of_pos zero_lt_two]; exact Real.exp_le_exp.mpr (by nlinarith [log_two_le_one])

private lemma two_rpow_le_exp {u : ℝ} (hu : 0 ≤ u) : (2 : ℝ) ^ u ≤ Real.exp u := by
  rw [Real.rpow_def_of_pos zero_lt_two]; exact Real.exp_le_exp.mpr (by nlinarith [log_two_le_one])

private lemma sq_div_four_le_exp {u : ℝ} (hu : 0 ≤ u) : u ^ 2 / 4 ≤ Real.exp u := by
  have h2 := pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (u / 2)] :
    1 + u / 2 ≤ Real.exp (u / 2)) 2
  rw [← Real.exp_nat_mul, show (2 : ℕ) * (u / 2) = u by push_cast; ring] at h2; nlinarith

private lemma nat_choose_le_pow (n m : ℕ) : Nat.choose n m ≤ n ^ m := by
  have h1 : Nat.choose n m ≤ Nat.choose n m * m.factorial :=
    Nat.le_mul_of_pos_right _ (Nat.factorial_pos m)
  rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose] at h1
  exact h1.trans (Nat.descFactorial_le_pow n m)

private lemma floor_ge_half {x : ℝ} (hx : 2 ≤ x) : (1 / 2 : ℝ) * x ≤ (Nat.floor x : ℝ) := by
  linarith [Nat.lt_floor_add_one x]

private lemma beta_le_two_rpow_neg_ell {β : ℝ} {ℓ : ℕ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hℓ : ℓ ≤ subgL β) : β ≤ (2 : ℝ) ^ (-(ℓ : ℝ)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [subgL_def] at hℓ
  have hℓ_r : (ℓ : ℝ) ≤ Real.log β⁻¹ / Real.log 2 := (Nat.cast_le.mpr hℓ).trans
    (Nat.floor_le (div_nonneg (Real.log_nonneg ((one_le_inv₀ hβ0).mpr hβ1)) hlog2.le))
  have hmul : (ℓ : ℝ) * Real.log 2 ≤ Real.log β⁻¹ := (le_div_iff₀ hlog2).mp hℓ_r
  rw [Real.log_inv] at hmul
  rw [Real.rpow_def_of_pos zero_lt_two, ← Real.exp_log hβ0]
  exact Real.exp_le_exp.mpr (by linarith)

private lemma two_pow_ell_le_inv_beta {β : ℝ} {ℓ : ℕ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hℓ : ℓ ≤ subgL β) : (2 : ℝ) ^ ℓ ≤ β⁻¹ := by
  have h := beta_le_two_rpow_neg_ell hβ0 hβ1 hℓ
  rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at h
  have hinv := inv_anti₀ hβ0 h; rwa [inv_inv] at hinv

private lemma exists_rpow_thousand_threshold (M : ℝ) (hM : 0 ≤ M) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ {n : ℕ}, N₀ ≤ n → M ≤ (n : ℝ) ^ ((1 : ℝ) / 1000) := by
  refine ⟨max 2 (Nat.ceil (M ^ (1000 : ℕ))), le_max_left _ _, fun {n} hn ↦ ?_⟩
  have h1 : M ^ (1000 : ℕ) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 2 _).trans hn)
  have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 1000)
  rwa [← Real.rpow_natCast, ← Real.rpow_mul hM, show ((1000 : ℕ) : ℝ) * (1 / 1000) = 1 by norm_num,
    Real.rpow_one] at h2

private lemma rpow_mono_of_ge_one {x a b : ℝ} (hx : 1 ≤ x) (hab : a ≤ b) : x ^ a ≤ x ^ b :=
  Real.rpow_le_rpow_of_exponent_le hx hab

private lemma rpow_mul_rpow_eq {x a b c : ℝ} (hx : 0 < x) (h : a + b = c) :
    x ^ a * x ^ b = x ^ c := by rw [← Real.rpow_add hx, h]

private lemma rpow_div_rpow_eq {x a b c : ℝ} (hx : 0 < x) (h : a - b = c) :
    x ^ a / x ^ b = x ^ c := by rw [← Real.rpow_sub hx, h]

private lemma rpow_step_thousand {n : ℕ} (hn : 1 ≤ n)
    (hy : 1000 ≤ (n : ℝ) ^ ((1 : ℝ) / 1000)) {a b : ℝ} (hab : a + (1 : ℝ) / 1000 ≤ b) :
    1000 * (n : ℝ) ^ a ≤ (n : ℝ) ^ b := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  calc 1000 * (n : ℝ) ^ a ≤ (n : ℝ) ^ ((1 : ℝ) / 1000) * (n : ℝ) ^ a := by gcongr
    _ = (n : ℝ) ^ ((1 : ℝ) / 1000 + a) := (Real.rpow_add hn_pos _ _).symm
    _ ≤ (n : ℝ) ^ b := rpow_mono_of_ge_one (by exact_mod_cast hn) (by linarith)

private lemma rpow_inv_two_le {u x : ℝ} (h : (2 : ℝ) ^ (-u) ≤ x) : x⁻¹ ≤ (2 : ℝ) ^ u := by
  have h1 := inv_anti₀ (Real.rpow_pos_of_pos zero_lt_two _) h
  rwa [← Real.rpow_neg zero_le_two, neg_neg] at h1

private lemma exp_log_le_two_rpow_of_le {x u : ℝ} (hx : 0 < x) (hu : 0 ≤ u)
    (h : Real.log x ≤ u / 2) : x ≤ (2 : ℝ) ^ u :=
  (Real.exp_log hx).symm.trans_le ((Real.exp_le_exp.mpr h).trans (exp_half_le_two_rpow hu))

private lemma exp_neg_le_two_rpow_of_mul_le {C c x u : ℝ} (hC : 0 < C) (hu : 0 ≤ u)
    (h : Real.log C + u ≤ c * x) : C * Real.exp (-c * x) ≤ (2 : ℝ) ^ (-u) := by
  refine le_trans ?_ (exp_neg_le_two_rpow_neg hu)
  rw [← Real.exp_log hC, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)

private lemma exp_const_decay_le {n : ℕ} (hn1 : 1 ≤ n) {C c a b : ℝ}
    (hC : 0 < C) (hc : 0 < c) (hab : a + (1 : ℝ) / 1000 ≤ b) (hb : (1 : ℝ) / 1000 ≤ b)
    (hM1 : 2 / c ≤ (n : ℝ) ^ ((1 : ℝ) / 1000))
    (hM2 : 2 * Real.log C / c ≤ (n : ℝ) ^ ((1 : ℝ) / 1000)) :
    C * Real.exp (-c * (n : ℝ) ^ b) ≤ (2 : ℝ) ^ (-(n : ℝ) ^ a) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hp1 : 2 ≤ c * (n : ℝ) ^ ((1 : ℝ) / 1000) := by
    have := mul_le_mul_of_nonneg_left hM1 hc.le; rwa [mul_div_cancel₀ _ hc.ne'] at this
  have hp2 : 2 * Real.log C ≤ c * (n : ℝ) ^ ((1 : ℝ) / 1000) := by
    have := mul_le_mul_of_nonneg_left hM2 hc.le; rwa [mul_div_cancel₀ _ hc.ne'] at this
  have hc1 : 2 * (n : ℝ) ^ a ≤ c * (n : ℝ) ^ b :=
    calc 2 * (n : ℝ) ^ a ≤ c * (n : ℝ) ^ ((1 : ℝ) / 1000) * (n : ℝ) ^ a := by gcongr
      _ = c * (n : ℝ) ^ ((1 : ℝ) / 1000 + a) := by rw [mul_assoc, ← Real.rpow_add hn_pos]
      _ ≤ c * (n : ℝ) ^ b := mul_le_mul_of_nonneg_left (rpow_mono_of_ge_one hn_ge1 (by linarith))
            hc.le
  have hc2 : 2 * Real.log C ≤ c * (n : ℝ) ^ b :=
    hp2.trans (mul_le_mul_of_nonneg_left (rpow_mono_of_ge_one hn_ge1 hb) hc.le)
  exact exp_neg_le_two_rpow_of_mul_le hC (by positivity) (by linarith)

private lemma log_le_rpow_mul {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    Real.log (n : ℝ) ≤ (1 / ε) * (n : ℝ) ^ ε := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : Real.log ((n : ℝ) ^ ε) ≤ (n : ℝ) ^ ε := by
    linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos ε)]
  rw [Real.log_rpow hn_pos] at h1
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hε]; linarith

private lemma log_le_seventy_rpow {n : ℕ} (hn : 1 ≤ n)
    (hy1000 : 1000 ≤ (n : ℝ) ^ ((1 : ℝ) / 1000)) :
    Real.log (n : ℝ) ≤ 70 * (n : ℝ) ^ ((1 : ℝ) / 1000) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hln := log_le_rpow_mul hn (ε := (1 : ℝ) / 2000) (by norm_num)
  norm_num at hln
  have hsq : ((n : ℝ) ^ ((1 : ℝ) / 2000)) ^ 2 = (n : ℝ) ^ ((1 : ℝ) / 1000) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
  have hrt : (30 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2000) :=
    (pow_le_pow_iff_left₀ (by norm_num) (by positivity) two_ne_zero).mp (by rw [hsq]; linarith)
  have hsub : 30 * (n : ℝ) ^ ((1 : ℝ) / 2000) ≤ (n : ℝ) ^ ((1 : ℝ) / 1000) := by
    calc 30 * (n : ℝ) ^ ((1 : ℝ) / 2000)
        ≤ (n : ℝ) ^ ((1 : ℝ) / 2000) * (n : ℝ) ^ ((1 : ℝ) / 2000) := by gcongr
      _ = (n : ℝ) ^ ((1 : ℝ) / 1000) := rpow_mul_rpow_eq hn_pos (by norm_num)
  linarith

end AsymptoticHelpers

/-! ### 2. Counting Gaussian-integer approximations of scaled rich vectors -/

section CountingSubgaussian

private lemma counting_level_inclusion {n : ℕ} (hn : 1 ≤ n) {C : ℝ} {μ : Measure ℂ}
    [IsProbabilityMeasure μ] (hsub : IsSubgaussianComplexLaw μ C) (hmean : ∫ z : ℂ, z ∂μ = 0)
    {K β η f : ℝ} {j ℓ : ℕ}
    (hη : 0 < η) (hf : 0 < f) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hβ_lb : (2 : ℝ) ^ (-(n : ℝ) ^ ((2 : ℝ) / 1000)) ≤ β)
    (hKf : 1 ≤ 2 * K * f⁻¹) (hℓ : ℓ ≤ subgL β)
    (htail : 12 * Real.exp (-subgaussianConcConst C * (n : ℝ) ^ ((1 : ℝ) / 5)) ≤
      (2 : ℝ) ^ (-(n : ℝ) ^ ((2 : ℝ) / 1000))) :
    approxRichSubgJL n μ K β η f j ℓ ⊆
      latticeLevelSet n μ ((2 : ℝ) ^ (-(ℓ : ℝ)) / (256 * (n : ℝ) ^ ((3 : ℝ) / 10))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  intro v' hv'
  obtain ⟨a, ha, D, hD_lo, hD_hi, hdist⟩ := mem_approxRichSubgJL.mp hv'
  let s : ℝ := (2 * η * Real.sqrt (n : ℝ))⁻¹ * (2 * K * f⁻¹) ^ (-(j : ℤ))
  have hs_pos : 0 < s := by
    have : 0 < (2 * K * f⁻¹) ^ (-(j : ℤ)) := zpow_pos (zero_lt_one.trans_le hKf) _
    dsimp [s]; positivity
  have hD_pos : 0 < ‖D‖ := hf.trans_le hD_lo
  let v : Fin n → ℂ := (s : ℂ) • (D • a)
  have hpert := lawLevyConc_le_add_exp_of_dist_le hsub hmean hdist
    (Real.rpow_nonneg hn_pos.le ((3 : ℝ) / 20)) (Real.rpow_nonneg hn_pos.le ((3 : ℝ) / 20))
  rw [show (n : ℝ) ^ ((3 : ℝ) / 20) + (n : ℝ) ^ ((3 : ℝ) / 20) =
      2 * (n : ℝ) ^ ((3 : ℝ) / 20) by ring] at hpert
  have hratio : ((n : ℝ) ^ ((3 : ℝ) / 20)) ^ 2 / ((n : ℝ) ^ ((1 : ℝ) / 20)) ^ 2 =
      (n : ℝ) ^ ((1 : ℝ) / 5) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le,
      ← Real.rpow_mul hn_pos.le, ← Real.rpow_sub hn_pos]
    congr 1; norm_num
  have htail_le : 3 * Real.exp (-subgaussianConcConst C * ((n : ℝ) ^ ((3 : ℝ) / 20)) ^ 2 /
      ((n : ℝ) ^ ((1 : ℝ) / 20)) ^ 2) ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ (-(ℓ : ℝ)) := by
    rw [mul_div_assoc, hratio]
    have h1 := htail.trans (hβ_lb.trans (beta_le_two_rpow_neg_ell hβ0 hβ1 hℓ))
    linarith
  have hv_lb : (2 : ℝ) ^ (-(ℓ : ℝ) - 1) ≤ lawLevyConc v μ ((n : ℝ) ^ ((3 : ℝ) / 20)) := by
    have hv_smul : v = ((s : ℂ) * D) • a := by ext i; simp [v, mul_assoc]
    rw [hv_smul, lawLevyConc_smul a μ (mul_ne_zero (Complex.ofReal_ne_zero.mpr hs_pos.ne')
      (norm_pos_iff.mp hD_pos)), norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
    have hs_inv : s⁻¹ = 2 * η * Real.sqrt (n : ℝ) * (2 * K * f⁻¹) ^ j := by
      dsimp [s]; rw [mul_inv, inv_inv, zpow_neg, zpow_natCast, inv_inv]
    have hD_le : ‖D‖ ≤ (n : ℝ) ^ ((3 : ℝ) / 20) :=
      hD_hi.trans (rpow_mono_of_ge_one hn_ge1 (by norm_num))
    have hrad_ge : 2 * η * Real.sqrt (n : ℝ) * (2 * K * f⁻¹) ^ j ≤
        (n : ℝ) ^ ((3 : ℝ) / 20) / (s * ‖D‖) := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 20) / ‖D‖ := (one_le_div hD_pos).mpr hD_le
      calc 2 * η * Real.sqrt (n : ℝ) * (2 * K * f⁻¹) ^ j
          = s⁻¹ * 1 := by rw [hs_inv, mul_one]
        _ ≤ s⁻¹ * ((n : ℝ) ^ ((3 : ℝ) / 20) / ‖D‖) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hs_pos.le)
        _ = (n : ℝ) ^ ((3 : ℝ) / 20) / (s * ‖D‖) := by field_simp [hs_pos.ne', hD_pos.ne']
    exact (mem_richSubgJL.mp ha).2.1.le.trans (lawLevyConc_mono a μ hrad_ge)
  have h2_half : (2 : ℝ) ^ (-(ℓ : ℝ) - 1) = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(ℓ : ℝ)) := by
    rw [sub_eq_add_neg, Real.rpow_add zero_lt_two, Real.rpow_neg_one]; ring
  have hv'_ge : (1 / 4 : ℝ) * (2 : ℝ) ^ (-(ℓ : ℝ)) ≤
      lawLevyConc (gaussianIntVecToComplex v') μ (2 * (n : ℝ) ^ ((3 : ℝ) / 20)) := by
    linarith [hpert, htail_le, hv_lb, h2_half]
  have hcov := lawLevyConc_le_sixteen_mul_sq (gaussianIntVecToComplex v') μ
    (R := 2 * (n : ℝ) ^ ((3 : ℝ) / 20)) (r := 1)
    (by linarith [Real.one_le_rpow hn_ge1 (by norm_num : (0 : ℝ) ≤ 3 / 20)]) zero_lt_one
  have hsq16 : 16 * (2 * (n : ℝ) ^ ((3 : ℝ) / 20) / 1) ^ 2 = 64 * (n : ℝ) ^ ((3 : ℝ) / 10) := by
    rw [div_one, mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((3 : ℝ) / 20)) 2,
      ← Real.rpow_mul hn_pos.le]
    norm_num; ring
  rw [hsq16] at hcov
  rw [mem_latticeLevelSet, div_le_iff₀ (by positivity)]
  linarith

private lemma counting_modPrime_injOn {n p : ℕ} (hn : 1 ≤ n)
    {μ : Measure ℂ} {K β η f : ℝ} {j ℓ : ℕ}
    (hη_lb : (2 : ℝ) ^ (-(n : ℝ) ^ ((1 : ℝ) / 100)) ≤ η)
    (hKf : 1 ≤ 2 * K * f⁻¹)
    (hp_ge : (1 / 2 : ℝ) * (2 : ℝ) ^ ((n : ℝ) ^ ((4 : ℝ) / 100)) ≤ (p : ℝ))
    (hy1000 : 1000 ≤ (n : ℝ) ^ ((1 : ℝ) / 1000)) :
    Set.InjOn (modPrime p (n := n)) (approxRichSubgJL n μ K β η f j ℓ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hη_pos : 0 < η := (Real.rpow_pos_of_pos zero_lt_two _).trans_le hη_lb
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by simpa using Real.sqrt_le_sqrt hn_ge1
  have hη_inv : (2 * η * Real.sqrt (n : ℝ))⁻¹ ≤ (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 100)) :=
    rpow_inv_two_le (by nlinarith [hη_lb, hsqrt_ge1])
  have h16_le : 16 * (n : ℝ) ^ ((1 : ℝ) / 20) ≤
      (2 : ℝ) ^ ((n : ℝ) ^ ((4 : ℝ) / 100) - (n : ℝ) ^ ((1 : ℝ) / 100)) := by
    have h2 := rpow_step_thousand hn hy1000 (a := (1 : ℝ) / 100) (b := (4 : ℝ) / 100) (by norm_num)
    have hlog16 : Real.log 16 ≤ 16 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 16)]
    have hln := log_le_seventy_rpow hn hy1000
    have h4_ge_y := rpow_mono_of_ge_one hn_ge1 (a := (1 : ℝ) / 1000) (b := (1 : ℝ) / 100)
      (by norm_num)
    refine exp_log_le_two_rpow_of_le (by positivity) (by linarith) ?_
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hn_pos]; linarith
  have hbound_lt : (2 * η * Real.sqrt (n : ℝ))⁻¹ * (n : ℝ) ^ ((1 : ℝ) / 20) +
      (n : ℝ) ^ ((1 : ℝ) / 20) < (p : ℝ) / 2 := by
    have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 100)) :=
      Real.one_le_rpow one_le_two (by positivity)
    have h1 : (2 * η * Real.sqrt (n : ℝ))⁻¹ * (n : ℝ) ^ ((1 : ℝ) / 20) +
        (n : ℝ) ^ ((1 : ℝ) / 20) ≤
        2 * (n : ℝ) ^ ((1 : ℝ) / 20) * (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 100)) := by
      have hm := mul_le_mul_of_nonneg_right hη_inv (Real.rpow_nonneg hn_pos.le ((1 : ℝ) / 20))
      nlinarith [Real.rpow_nonneg hn_pos.le ((1 : ℝ) / 20)]
    have h2 : 16 * (n : ℝ) ^ ((1 : ℝ) / 20) * (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 100)) ≤
        (2 : ℝ) ^ ((n : ℝ) ^ ((4 : ℝ) / 100)) := by
      calc 16 * (n : ℝ) ^ ((1 : ℝ) / 20) * (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 100))
          ≤ (2 : ℝ) ^ ((n : ℝ) ^ ((4 : ℝ) / 100) - (n : ℝ) ^ ((1 : ℝ) / 100)) *
              (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 100)) := by gcongr
        _ = (2 : ℝ) ^ ((n : ℝ) ^ ((4 : ℝ) / 100)) := by
            rw [← Real.rpow_add zero_lt_two, sub_add_cancel]
    have hpos : 0 < (n : ℝ) ^ ((1 : ℝ) / 20) * (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 100)) := by
      positivity
    linarith
  refine (modPrime_injOn_abs_lt_half p n).mono fun w hw ↦ ?_
  intro i
  have hcoord : ‖gaussianIntToComplex (w i)‖ ≤
      (2 * η * Real.sqrt (n : ℝ))⁻¹ * (n : ℝ) ^ ((1 : ℝ) / 20) + (n : ℝ) ^ ((1 : ℝ) / 20) := by
    have h1 := PiLp.norm_apply_le (WithLp.toLp 2 (gaussianIntVecToComplex w)) i
    rw [WithLp.ofLp_toLp, gaussianIntVecToComplex_apply] at h1
    exact h1.trans (norm_le_of_mem_approxRichSubgJL hη_pos hKf hw)
  exact ⟨by simpa [gaussianIntToComplex_re] using
      ((Complex.abs_re_le_norm (gaussianIntToComplex (w i))).trans hcoord).trans_lt hbound_lt,
    by simpa [gaussianIntToComplex_im] using
      ((Complex.abs_im_le_norm (gaussianIntToComplex (w i))).trans hcoord).trans_lt hbound_lt⟩

private lemma counting_term_bounds {n s k p ℓ : ℕ} (hn1 : 1 ≤ n) {Ccnt : ℝ}
    (hCcnt1 : 1 ≤ Ccnt) (hy1000 : 1000 ≤ (n : ℝ) ^ ((1 : ℝ) / 1000))
    (hs_le : (s : ℝ) ≤ (n : ℝ) ^ ((9 : ℝ) / 10))
    (hs_ge : (1 / 2 : ℝ) * (n : ℝ) ^ ((9 : ℝ) / 10) ≤ (s : ℝ))
    (hk_le : (k : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 10))
    (hk_pos : (0 : ℝ) < (k : ℝ))
    (hp_le : (p : ℝ) ≤ 2 * (2 : ℝ) ^ ((n : ℝ) ^ ((4 : ℝ) / 100))) :
    let ρ : ℝ := (2 : ℝ) ^ (-(ℓ : ℝ)) / (256 * (n : ℝ) ^ ((3 : ℝ) / 10))
    (5 * (n : ℝ) * (p : ℝ) ^ 2 / (s : ℝ)) ^ s ≤ (2 : ℝ) ^ ((n : ℝ) ^ ((99 : ℝ) / 100)) ∧
      ((Ccnt / 16) * ρ⁻¹ / Real.sqrt ((s : ℝ) / (k : ℝ))) ^ n ≤
        (64 * Ccnt * (2 : ℝ) ^ ℓ / (n : ℝ) ^ ((1 : ℝ) / 10)) ^ n := by
  intro ρ
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hs_pos : (0 : ℝ) < (s : ℝ) := lt_of_lt_of_le (by positivity) hs_ge
  constructor
  · have hns_le : 5 * (n : ℝ) / (s : ℝ) ≤ 10 * (n : ℝ) ^ ((1 : ℝ) / 10) := by
      rw [div_le_iff₀ hs_pos]
      have hm := rpow_mul_rpow_eq hn_pos (a := (1 : ℝ) / 10) (b := (9 : ℝ) / 10) (c := 1)
        (by norm_num)
      rw [Real.rpow_one] at hm
      have h1 : 10 * (n : ℝ) ^ ((1 : ℝ) / 10) * ((1 / 2 : ℝ) * (n : ℝ) ^ ((9 : ℝ) / 10)) =
          5 * (n : ℝ) := by
        calc _ = 5 * ((n : ℝ) ^ ((1 : ℝ) / 10) * (n : ℝ) ^ ((9 : ℝ) / 10)) := by ring
          _ = 5 * (n : ℝ) := by rw [hm]
      have h2 := mul_le_mul_of_nonneg_left hs_ge
        (by positivity : 0 ≤ 10 * (n : ℝ) ^ ((1 : ℝ) / 10))
      linarith
    have hbase : 5 * (n : ℝ) * (p : ℝ) ^ 2 / (s : ℝ) ≤
        (2 : ℝ) ^ (4 * (n : ℝ) ^ ((4 : ℝ) / 100)) := by
      have h10n : 10 * (n : ℝ) ^ ((1 : ℝ) / 10) ≤ (2 : ℝ) ^ ((n : ℝ) ^ ((4 : ℝ) / 100)) := by
        have hlog10 : Real.log 10 ≤ 10 := by
          linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10)]
        have hln := log_le_seventy_rpow hn1 hy1000
        have h1 := rpow_step_thousand hn1 hy1000 (a := (1 : ℝ) / 1000) (b := (4 : ℝ) / 100)
          (by norm_num)
        refine exp_log_le_two_rpow_of_le (by positivity) (by positivity) ?_
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hn_pos]; linarith
      have hp2_le : (p : ℝ) ^ 2 ≤ (2 : ℝ) ^ (3 * (n : ℝ) ^ ((4 : ℝ) / 100)) := by
        have h4_le : (4 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ ((4 : ℝ) / 100)) := by
          have : (2 : ℝ) ≤ (n : ℝ) ^ ((4 : ℝ) / 100) :=
            (by linarith : (2 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 1000)).trans
              (rpow_mono_of_ge_one hn_ge1 (by norm_num))
          simpa [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num] using
            Real.rpow_le_rpow_of_exponent_le one_le_two this
        calc (p : ℝ) ^ 2 ≤ (2 * (2 : ℝ) ^ ((n : ℝ) ^ ((4 : ℝ) / 100))) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg p) hp_le 2
          _ = 4 * ((2 : ℝ) ^ ((n : ℝ) ^ ((4 : ℝ) / 100))) ^ 2 := by ring
          _ ≤ (2 : ℝ) ^ ((n : ℝ) ^ ((4 : ℝ) / 100)) *
                ((2 : ℝ) ^ ((n : ℝ) ^ ((4 : ℝ) / 100))) ^ 2 := by gcongr
          _ = (2 : ℝ) ^ (3 * (n : ℝ) ^ ((4 : ℝ) / 100)) := by
              rw [← Real.rpow_natCast ((2 : ℝ) ^ ((n : ℝ) ^ ((4 : ℝ) / 100))) 2,
                ← Real.rpow_mul zero_le_two, ← Real.rpow_add zero_lt_two]
              congr 1; push_cast; ring
      calc 5 * (n : ℝ) * (p : ℝ) ^ 2 / (s : ℝ) = (5 * (n : ℝ) / (s : ℝ)) * (p : ℝ) ^ 2 := by ring
        _ ≤ (10 * (n : ℝ) ^ ((1 : ℝ) / 10)) * (2 : ℝ) ^ (3 * (n : ℝ) ^ ((4 : ℝ) / 100)) :=
            mul_le_mul hns_le hp2_le (sq_nonneg _) (by positivity)
        _ ≤ (2 : ℝ) ^ ((n : ℝ) ^ ((4 : ℝ) / 100)) * (2 : ℝ) ^ (3 * (n : ℝ) ^ ((4 : ℝ) / 100)) := by
            gcongr
        _ = (2 : ℝ) ^ (4 * (n : ℝ) ^ ((4 : ℝ) / 100)) := by
            rw [← Real.rpow_add zero_lt_two]; congr 1; ring
    have hexp_s : 4 * (n : ℝ) ^ ((4 : ℝ) / 100) * (s : ℝ) ≤ (n : ℝ) ^ ((99 : ℝ) / 100) := by
      have hm := rpow_mul_rpow_eq hn_pos (a := (4 : ℝ) / 100) (b := (9 : ℝ) / 10)
        (c := (94 : ℝ) / 100) (by norm_num)
      have h94 := rpow_step_thousand hn1 hy1000 (a := (94 : ℝ) / 100) (b := (99 : ℝ) / 100)
        (by norm_num)
      calc 4 * (n : ℝ) ^ ((4 : ℝ) / 100) * (s : ℝ)
          ≤ 4 * (n : ℝ) ^ ((4 : ℝ) / 100) * (n : ℝ) ^ ((9 : ℝ) / 10) := by gcongr
        _ = 4 * (n : ℝ) ^ ((94 : ℝ) / 100) := by rw [mul_assoc, hm]
        _ ≤ (n : ℝ) ^ ((99 : ℝ) / 100) := by
            linarith [Real.rpow_nonneg hn_pos.le ((94 : ℝ) / 100)]
    calc (5 * (n : ℝ) * (p : ℝ) ^ 2 / (s : ℝ)) ^ s
        ≤ ((2 : ℝ) ^ (4 * (n : ℝ) ^ ((4 : ℝ) / 100))) ^ s :=
          pow_le_pow_left₀ (by positivity) hbase s
      _ = (2 : ℝ) ^ (4 * (n : ℝ) ^ ((4 : ℝ) / 100) * (s : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
      _ ≤ (2 : ℝ) ^ ((n : ℝ) ^ ((99 : ℝ) / 100)) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two hexp_s
  · refine pow_le_pow_left₀ (by positivity) ?_ n
    have hsqrt_sk : (1 / 2 : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 5) ≤ Real.sqrt ((s : ℝ) / (k : ℝ)) := by
      have hsq : ((1 / 2 : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 5)) ^ 2 ≤ (s : ℝ) / (k : ℝ) := by
        rw [le_div_iff₀ hk_pos]
        have hm1 : ((n : ℝ) ^ ((2 : ℝ) / 5)) ^ 2 = (n : ℝ) ^ ((4 : ℝ) / 5) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
        have hm2 := rpow_mul_rpow_eq hn_pos (a := (4 : ℝ) / 5) (b := (1 : ℝ) / 10)
          (c := (9 : ℝ) / 10) (by norm_num)
        calc ((1 / 2 : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 5)) ^ 2 * (k : ℝ)
            ≤ (1 / 4 : ℝ) * (n : ℝ) ^ ((4 : ℝ) / 5) * (n : ℝ) ^ ((1 : ℝ) / 10) := by
              rw [mul_pow, hm1]; norm_num; gcongr
          _ = (1 / 4 : ℝ) * (n : ℝ) ^ ((9 : ℝ) / 10) := by rw [mul_assoc, hm2]
          _ ≤ (s : ℝ) := by linarith
      have := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by positivity)] at this
    have hρ_inv_eq : (Ccnt / 16) * ρ⁻¹ = 16 * Ccnt * (n : ℝ) ^ ((3 : ℝ) / 10) * (2 : ℝ) ^ ℓ := by
      dsimp [ρ]; rw [inv_div, Real.rpow_neg zero_le_two, Real.rpow_natCast, div_inv_eq_mul]; ring
    have hdiv_rpow := rpow_div_rpow_eq hn_pos (a := (2 : ℝ) / 5) (b := (3 : ℝ) / 10)
      (c := (1 : ℝ) / 10) (by norm_num)
    rw [hρ_inv_eq]
    calc 16 * Ccnt * (n : ℝ) ^ ((3 : ℝ) / 10) * (2 : ℝ) ^ ℓ / Real.sqrt ((s : ℝ) / (k : ℝ))
        ≤ 16 * Ccnt * (n : ℝ) ^ ((3 : ℝ) / 10) * (2 : ℝ) ^ ℓ /
            ((1 / 2 : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 5)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hsqrt_sk
      _ = 32 * Ccnt * (2 : ℝ) ^ ℓ / ((n : ℝ) ^ ((2 : ℝ) / 5) / (n : ℝ) ^ ((3 : ℝ) / 10)) := by
          have h30 : (n : ℝ) ^ ((3 : ℝ) / 10) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
          have h40 : (n : ℝ) ^ ((2 : ℝ) / 5) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
          field_simp [h30, h40]; ring
      _ = 32 * Ccnt * (2 : ℝ) ^ ℓ / (n : ℝ) ^ ((1 : ℝ) / 10) := by rw [hdiv_rpow]
      _ ≤ 64 * Ccnt * (2 : ℝ) ^ ℓ / (n : ℝ) ^ ((1 : ℝ) / 10) := by gcongr; norm_num

/-- **Counting bound for subgaussian Gaussian-integer approximations.**
For `n ≥ N₀(μ, C)` and parameters in range (`η ≥ 2 ^ (-n^{1/100})`, `β ≥ 2 ^ (-n^{2/1000})`,
`β < 1`, `1 ≤ 2 * K * f⁻¹`, `j ≤ subgJ β n`, `ℓ ≤ subgL β`), `approxRichSubgJL` is finite and
satisfies
`|(approxRichSubgJL)| ≤ 2 ^ (n^{99/100}) +`
`(64 * countingContinuousConst hgood.one_le * 2^ℓ / n^{1/10})^n`.
-/
theorem counting_subgaussian {C Cξ : ℝ} {μ : Measure ℂ} [IsProbabilityMeasure μ]
    (hsub : IsSubgaussianComplexLaw μ C) (hmean : ∫ z : ℂ, z ∂μ = 0)
    (hgood : IsGoodComplexLaw μ Cξ) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧
      ∀ {n : ℕ}, N₀ ≤ n → ∀ {K β η : ℝ} {j ℓ : ℕ},
        (2 : ℝ) ^ (-(n : ℝ) ^ ((1 : ℝ) / 100)) ≤ η →
        (2 : ℝ) ^ (-(n : ℝ) ^ ((2 : ℝ) / 1000)) ≤ β →
        β < 1 →
        1 ≤ 2 * K * (subgF hgood.one_le β)⁻¹ →
        j ≤ subgJ β n → ℓ ≤ subgL β →
        (approxRichSubgJL n μ K β η (subgF hgood.one_le β) j ℓ).Finite ∧
        ((approxRichSubgJL n μ K β η (subgF hgood.one_le β) j ℓ).ncard : ℝ) ≤
          (2 : ℝ) ^ ((n : ℝ) ^ ((99 : ℝ) / 100)) +
            (64 * countingContinuousConst hgood.one_le * (2 : ℝ) ^ ℓ /
              (n : ℝ) ^ ((1 : ℝ) / 10)) ^ n := by
  let c : ℝ := subgaussianConcConst C
  let Ccnt : ℝ := countingContinuousConst hgood.one_le
  have hc_pos : 0 < c := subgaussianConcConst_pos hsub.pos
  have hCcnt1 : 1 ≤ Ccnt := countingContinuousConst_one_le hgood.one_le
  have hCξ1 : 1 ≤ Cξ := hgood.one_le
  let M : ℝ := max 1000 (max (1000 * Cξ + 2)
    (max (24 * Real.log (512 * Ccnt) + 24)
      (max (2 / c) (2 * Real.log 12 / c))))
  have hM_ge1000 : 1000 ≤ M := le_max_left _ _
  obtain ⟨N₀, hN₀_ge2, hN₀_spec⟩ := exists_rpow_thousand_threshold M (by linarith)
  refine ⟨N₀, hN₀_ge2, fun {n} hn {K β η} {j ℓ} hη_lb hβ_lb hβ1 hKf _ hℓ ↦ ?_⟩
  have hn2 : 2 ≤ n := hN₀_ge2.trans hn
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hη_pos : 0 < η := (Real.rpow_pos_of_pos zero_lt_two _).trans_le hη_lb
  have hβ0 : 0 < β := (Real.rpow_pos_of_pos zero_lt_two _).trans_le hβ_lb
  let f : ℝ := subgF hgood.one_le β
  refine ⟨approxRichSubgJL_finite hη_pos hKf, ?_⟩
  have hy_ge_M : M ≤ (n : ℝ) ^ ((1 : ℝ) / 1000) := hN₀_spec hn
  have hy1000 : 1000 ≤ (n : ℝ) ^ ((1 : ℝ) / 1000) := hM_ge1000.trans hy_ge_M
  have hy_ge2 : (2 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 1000) := by linarith
  -- Step 1: Inclusion into `latticeLevelSet n μ ρ`.
  let ρ : ℝ := (2 : ℝ) ^ (-(ℓ : ℝ)) / (256 * (n : ℝ) ^ ((3 : ℝ) / 10))
  have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
  have hρ_lt1 : ρ < 1 := by
    dsimp [ρ]
    have h2le1 : (2 : ℝ) ^ (-(ℓ : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg zero_le_two, Real.rpow_natCast]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
    have hden : (256 : ℝ) ≤ 256 * (n : ℝ) ^ ((3 : ℝ) / 10) := by
      linarith [Real.one_le_rpow hn_ge1 (by norm_num : (0 : ℝ) ≤ 3 / 10)]
    rw [div_lt_one (by positivity)]; linarith
  have htail12 : 12 * Real.exp (-c * (n : ℝ) ^ ((1 : ℝ) / 5)) ≤
      (2 : ℝ) ^ (-(n : ℝ) ^ ((2 : ℝ) / 1000)) :=
    exp_const_decay_le hn1 (by norm_num) hc_pos (by norm_num) (by norm_num)
      (((le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))).trans hy_ge_M)
      (((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))).trans hy_ge_M)
  have hsub_level := counting_level_inclusion (j := j) hn1 hsub hmean hη_pos
    (subgF_pos hgood.one_le hβ0) hβ0 hβ1.le hβ_lb hKf hℓ htail12
  -- Step 2: Parameters `s`, `k`, and odd prime `p`.
  let s : ℕ := Nat.floor ((n : ℝ) ^ ((9 : ℝ) / 10))
  let k : ℕ := Nat.floor ((n : ℝ) ^ ((1 : ℝ) / 10))
  let m : ℕ := Nat.floor ((2 : ℝ) ^ ((n : ℝ) ^ ((4 : ℝ) / 100)))
  have hs_le : (s : ℝ) ≤ (n : ℝ) ^ ((9 : ℝ) / 10) := Nat.floor_le (by positivity)
  have hs_ge : (1 / 2 : ℝ) * (n : ℝ) ^ ((9 : ℝ) / 10) ≤ (s : ℝ) :=
    floor_ge_half (hy_ge2.trans (rpow_mono_of_ge_one hn_ge1 (by norm_num)))
  have hk_le : (k : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 10) := Nat.floor_le (by positivity)
  have hk_ge : (1 / 2 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 10) ≤ (k : ℝ) :=
    floor_ge_half (hy_ge2.trans (rpow_mono_of_ge_one hn_ge1 (by norm_num)))
  have h2m_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ ((4 : ℝ) / 100)) := by
    simpa using Real.rpow_le_rpow_of_exponent_le one_le_two
      (Real.one_le_rpow hn_ge1 (by norm_num : (0 : ℝ) ≤ 4 / 100))
  have hm_ge2 : 2 ≤ m := Nat.le_floor h2m_ge2
  obtain ⟨p, hp_prime, hp2, hmp, hp2m⟩ := exists_odd_prime_Ioc hm_ge2
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp_ge : (1 / 2 : ℝ) * (2 : ℝ) ^ ((n : ℝ) ^ ((4 : ℝ) / 100)) ≤ (p : ℝ) :=
    (floor_ge_half h2m_ge2).trans (by exact_mod_cast hmp.le)
  have hp_le : (p : ℝ) ≤ 2 * (2 : ℝ) ^ ((n : ℝ) ^ ((4 : ℝ) / 100)) := by
    have h1 : (p : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hp2m
    have hm_le : (m : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ ((4 : ℝ) / 100)) := Nat.floor_le (by positivity)
    linarith
  -- Step 3: Verify hypotheses of `countingContinuousConst_spec_div_sixteen`.
  have hkC : 1000 * Cξ ≤ (k : ℝ) := by
    have hM_Cξ : 1000 * Cξ + 2 ≤ (n : ℝ) ^ ((1 : ℝ) / 1000) :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hy_ge_M
    have h2 := rpow_step_thousand hn1 hy1000 (a := (1 : ℝ) / 1000) (b := (1 : ℝ) / 10) (by norm_num)
    linarith
  have hks : (k : ℝ) ≤ Real.sqrt (s : ℝ) := by
    have hsq : ((n : ℝ) ^ ((1 : ℝ) / 10)) ^ 2 ≤ (s : ℝ) := by
      have h1 : ((n : ℝ) ^ ((1 : ℝ) / 10)) ^ 2 = (n : ℝ) ^ ((1 : ℝ) / 5) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
      have h2 := rpow_step_thousand hn1 hy1000 (a := (1 : ℝ) / 5) (b := (9 : ℝ) / 10) (by norm_num)
      rw [h1]; linarith
    have := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (by positivity)] at this; exact hk_le.trans this
  have hs_ge3 : (3 : ℝ) ≤ (s : ℝ) := by
    linarith [hy1000.trans (rpow_mono_of_ge_one hn_ge1 (a := (1 : ℝ) / 1000) (b := (9 : ℝ) / 10)
      (by norm_num))]
  have hss : Real.sqrt (s : ℝ) ≤ (s : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith [hs_ge3]⟩
  have hsn : (s : ℝ) ≤ (n : ℝ) / Real.log (n : ℝ) := by
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    rw [le_div_iff₀ hlogn_pos]
    have hlogn : Real.log (n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 10) := by
      have h1 := log_le_seventy_rpow hn1 hy1000
      have h2 := rpow_step_thousand hn1 hy1000 (a := (1 : ℝ) / 1000) (b := (1 : ℝ) / 10)
        (by norm_num)
      linarith
    calc (s : ℝ) * Real.log (n : ℝ)
        ≤ (n : ℝ) ^ ((9 : ℝ) / 10) * (n : ℝ) ^ ((1 : ℝ) / 10) := by gcongr
      _ = (n : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
  have hlog_Ccnt : 24 * Real.log (512 * Ccnt) + 24 ≤ (n : ℝ) ^ ((1 : ℝ) / 1000) :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hy_ge_M
  have hlog30 : Real.log ((n : ℝ) ^ ((3 : ℝ) / 10)) ≤ 300 * (n : ℝ) ^ ((1 : ℝ) / 1000) := by
    rw [Real.log_rpow hn_pos]; linarith [log_le_seventy_rpow hn1 hy1000]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    linarith [hy1000.trans (rpow_mono_of_ge_one hn_ge1 (a := (1 : ℝ) / 1000) (b := (1 : ℝ) / 10)
      (by norm_num))]
  have hρ_lb : Ccnt * max (Real.exp (-(s : ℝ) / (k : ℝ))) ((s : ℝ) ^ (-(k : ℝ) / 4)) ≤ ρ := by
    have hsk_ge : (1 / 8 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 10) ≤ (s : ℝ) / (k : ℝ) := by
      rw [le_div_iff₀ hk_pos]
      have hprod : (n : ℝ) ^ ((1 : ℝ) / 10) * (n : ℝ) ^ ((1 : ℝ) / 10) =
          (n : ℝ) ^ ((1 : ℝ) / 5) := rpow_mul_rpow_eq hn_pos (by norm_num)
      have hle9 : (n : ℝ) ^ ((1 : ℝ) / 5) ≤ (n : ℝ) ^ ((9 : ℝ) / 10) :=
        rpow_mono_of_ge_one hn_ge1 (by norm_num)
      have h1 : (1 / 8 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 10) * (k : ℝ) ≤
          (1 / 8 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 5) := by
        calc (1 / 8 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 10) * (k : ℝ)
            ≤ (1 / 8 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 10) * (n : ℝ) ^ ((1 : ℝ) / 10) := by gcongr
          _ = (1 / 8 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 5) := by rw [mul_assoc, hprod]
      linarith
    have hmax_le : max (Real.exp (-(s : ℝ) / (k : ℝ))) ((s : ℝ) ^ (-(k : ℝ) / 4)) ≤
        Real.exp (-(1 / 8 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 10)) := by
      refine max_le (Real.exp_le_exp.mpr (by rw [neg_div]; linarith)) ?_
      have hlogs_ge1 : (1 : ℝ) ≤ Real.log (s : ℝ) := by
        rw [Real.le_log_iff_exp_le (by linarith)]; linarith [Real.exp_one_lt_d9]
      rw [Real.rpow_def_of_pos (by linarith)]
      apply Real.exp_le_exp.mpr
      have h1 : (1 / 8 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 10) ≤ (k : ℝ) / 4 := by linarith
      have h2 := mul_le_mul_of_nonneg_left hlogs_ge1 (by linarith : (0 : ℝ) ≤ (k : ℝ) / 4)
      linarith
    have hmain_exp : 256 * Ccnt * (n : ℝ) ^ ((3 : ℝ) / 10) *
        Real.exp (-(1 / 8 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 10)) ≤
        (2 : ℝ) ^ (-(n : ℝ) ^ ((2 : ℝ) / 1000)) := by
      have h256_le : Real.log (256 * Ccnt) ≤ Real.log (512 * Ccnt) :=
        Real.log_le_log (by positivity) (by linarith)
      have h1a := rpow_step_thousand hn1 hy1000 (a := (1 : ℝ) / 1000) (b := (2 : ℝ) / 1000)
        (by norm_num)
      have h1b := rpow_step_thousand hn1 hy1000 (a := (2 : ℝ) / 1000) (b := (1 : ℝ) / 10)
        (by norm_num)
      refine exp_neg_le_two_rpow_of_mul_le (by positivity) (by positivity) ?_
      rw [Real.log_mul (by positivity) (by positivity)]
      linarith
    calc Ccnt * max (Real.exp (-(s : ℝ) / (k : ℝ))) ((s : ℝ) ^ (-(k : ℝ) / 4))
        ≤ Ccnt * Real.exp (-(1 / 8 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 10)) :=
          mul_le_mul_of_nonneg_left hmax_le (by positivity)
      _ ≤ (2 : ℝ) ^ (-(n : ℝ) ^ ((2 : ℝ) / 1000)) / (256 * (n : ℝ) ^ ((3 : ℝ) / 10)) := by
          rw [le_div_iff₀ (by positivity)]; linarith
      _ ≤ ρ :=
          div_le_div_of_nonneg_right (hβ_lb.trans (beta_le_two_rpow_neg_ell hβ0 hβ1.le hℓ))
            (by positivity)
  have hp_lb : Ccnt * ρ⁻¹ ≤ (p : ℝ) := by
    have h2ℓ_le : (2 : ℝ) ^ ℓ ≤ (2 : ℝ) ^ ((n : ℝ) ^ ((2 : ℝ) / 1000)) :=
      (two_pow_ell_le_inv_beta hβ0 hβ1.le hℓ).trans (rpow_inv_two_le hβ_lb)
    have hρ_inv : Ccnt * ρ⁻¹ ≤
        256 * Ccnt * (n : ℝ) ^ ((3 : ℝ) / 10) * (2 : ℝ) ^ ((n : ℝ) ^ ((2 : ℝ) / 1000)) := by
      dsimp [ρ]; rw [inv_div, Real.rpow_neg zero_le_two, Real.rpow_natCast, div_inv_eq_mul]
      calc Ccnt * (256 * (n : ℝ) ^ ((3 : ℝ) / 10) * (2 : ℝ) ^ ℓ)
          = 256 * Ccnt * (n : ℝ) ^ ((3 : ℝ) / 10) * (2 : ℝ) ^ ℓ := by ring
        _ ≤ 256 * Ccnt * (n : ℝ) ^ ((3 : ℝ) / 10) * (2 : ℝ) ^ ((n : ℝ) ^ ((2 : ℝ) / 1000)) := by
            gcongr
    have h512 : 512 * Ccnt * (n : ℝ) ^ ((3 : ℝ) / 10) ≤
        (2 : ℝ) ^ ((n : ℝ) ^ ((4 : ℝ) / 100) - (n : ℝ) ^ ((2 : ℝ) / 1000)) := by
      have h1a := rpow_step_thousand hn1 hy1000 (a := (1 : ℝ) / 1000) (b := (2 : ℝ) / 1000)
        (by norm_num)
      have h1b := rpow_step_thousand hn1 hy1000 (a := (2 : ℝ) / 1000) (b := (4 : ℝ) / 100)
        (by norm_num)
      refine exp_log_le_two_rpow_of_le (by positivity) (by linarith) ?_
      rw [Real.log_mul (by positivity) (by positivity)]
      linarith
    have hprod : 512 * Ccnt * (n : ℝ) ^ ((3 : ℝ) / 10) *
        (2 : ℝ) ^ ((n : ℝ) ^ ((2 : ℝ) / 1000)) ≤ (2 : ℝ) ^ ((n : ℝ) ^ ((4 : ℝ) / 100)) := by
      calc 512 * Ccnt * (n : ℝ) ^ ((3 : ℝ) / 10) * (2 : ℝ) ^ ((n : ℝ) ^ ((2 : ℝ) / 1000))
          ≤ (2 : ℝ) ^ ((n : ℝ) ^ ((4 : ℝ) / 100) - (n : ℝ) ^ ((2 : ℝ) / 1000)) *
              (2 : ℝ) ^ ((n : ℝ) ^ ((2 : ℝ) / 1000)) := by gcongr
        _ = (2 : ℝ) ^ ((n : ℝ) ^ ((4 : ℝ) / 100)) := by
            rw [← Real.rpow_add zero_lt_two, sub_add_cancel]
    linarith
  have hp_ub : (p : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / (s : ℝ)) := by
    have hns : 1 + (n : ℝ) ^ ((4 : ℝ) / 100) ≤ (n : ℝ) / (s : ℝ) := by
      rw [le_div_iff₀ (by linarith)]
      have h1 : (1 + (n : ℝ) ^ ((4 : ℝ) / 100)) * (s : ℝ) ≤
          (1 + (n : ℝ) ^ ((4 : ℝ) / 100)) * (n : ℝ) ^ ((9 : ℝ) / 10) := by gcongr
      have hm := rpow_mul_rpow_eq hn_pos (a := (4 : ℝ) / 100) (b := (9 : ℝ) / 10)
        (c := (94 : ℝ) / 100) (by norm_num)
      have h90 := rpow_mono_of_ge_one hn_ge1 (a := (9 : ℝ) / 10) (b := (94 : ℝ) / 100) (by norm_num)
      have h94 := rpow_step_thousand hn1 hy1000 (a := (94 : ℝ) / 100) (b := 1) (by norm_num)
      rw [Real.rpow_one] at h94
      have hexp : (1 + (n : ℝ) ^ ((4 : ℝ) / 100)) * (n : ℝ) ^ ((9 : ℝ) / 10) =
          (n : ℝ) ^ ((9 : ℝ) / 10) + (n : ℝ) ^ ((94 : ℝ) / 100) := by rw [add_mul, one_mul, hm]
      linarith
    calc (p : ℝ) ≤ 2 * (2 : ℝ) ^ ((n : ℝ) ^ ((4 : ℝ) / 100)) := hp_le
      _ = (2 : ℝ) ^ (1 + (n : ℝ) ^ ((4 : ℝ) / 100)) := by
          rw [Real.rpow_add zero_lt_two, Real.rpow_one]
      _ ≤ (2 : ℝ) ^ ((n : ℝ) / (s : ℝ)) := Real.rpow_le_rpow_of_exponent_le one_le_two hns
  -- Step 4: Apply `countingContinuousConst_spec_div_sixteen` and bound both terms.
  have hcnt := countingContinuousConst_spec_div_sixteen hgood n s k p hp2
    hkC hks hss hsn hρ_pos hρ_lt1 hρ_lb hp_lb hp_ub
  obtain ⟨hterm1, hterm2⟩ := counting_term_bounds (ℓ := ℓ) hn1 hCcnt1 hy1000 hs_le hs_ge hk_le
    hk_pos hp_le
  -- Step 5: Mod-`p` injectivity on `approxRichSubgJL`.
  have hinj := counting_modPrime_injOn (μ := μ) (K := K) (β := β) (f := f) (j := j) (ℓ := ℓ)
    hn1 hη_lb hKf hp_ge hy1000
  have hncard_le : ((approxRichSubgJL n μ K β η f j ℓ).ncard : ℝ) ≤
      ((modPrime p '' latticeLevelSet n μ ρ).ncard : ℝ) := by
    have h1 := hinj.ncard_image.symm
    have h2 : (modPrime p '' approxRichSubgJL n μ K β η f j ℓ).ncard ≤
        (modPrime p '' latticeLevelSet n μ ρ).ncard :=
      Set.ncard_le_ncard (Set.image_mono hsub_level) (Set.toFinite _)
    exact_mod_cast h1.trans_le h2
  dsimp only [f, Ccnt, ρ] at hncard_le hcnt hterm2 ⊢
  linarith [hncard_le, hcnt, hterm1, hterm2]

end CountingSubgaussian

/-! ### 3. Elimination of dyadic rich strata and the full rich stratum -/

section EliminateRichSubgaussian

private lemma jl_term_bounds {n ℓ : ℕ} (hn1 : 1 ≤ n) {u₀ Ccnt β c_jl B : ℝ}
    (hu₀_pos : 0 < u₀) (hCcnt1 : 1 ≤ Ccnt) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hβ_lb : (2 : ℝ) ^ (-(n : ℝ) ^ ((2 : ℝ) / 1000)) ≤ β)
    (hℓ : ℓ ≤ subgL β)
    (hc_le_u8 : c_jl ≤ u₀ / 8) (hc_le_half : c_jl ≤ 1 / 2)
    (hB_nn : 0 ≤ B)
    (hB1 : B ≤ 1 - u₀ / 2)
    (hB2 : B ≤ 8 * (n : ℝ) ^ ((1 : ℝ) / 100) * (2 : ℝ) ^ (-(ℓ : ℝ)))
    (hy1000 : 1000 ≤ (n : ℝ) ^ ((1 : ℝ) / 1000))
    (hy_u0 : 16 / u₀ ≤ (n : ℝ) ^ ((1 : ℝ) / 1000))
    (hy_cnt : 512 * Ccnt * Real.exp 2 ≤ (n : ℝ) ^ ((1 : ℝ) / 1000))
    (hy_log : 2 * Real.log (64 * Ccnt) + 2 ≤ (n : ℝ) ^ ((1 : ℝ) / 1000)) :
    let m : ℕ := Nat.floor ((n : ℝ) ^ ((1 : ℝ) / 10))
    (Nat.choose n m : ℝ) * (2 : ℝ) ^ ((n : ℝ) ^ ((99 : ℝ) / 100)) * B ^ (n - m) ≤
        Real.exp (-c_jl * (n : ℝ)) ∧
      (Nat.choose n m : ℝ) *
        (64 * Ccnt * (2 : ℝ) ^ ℓ / (n : ℝ) ^ ((1 : ℝ) / 10)) ^ n * B ^ (n - m) ≤
        Real.exp (-c_jl * (n : ℝ)) := by
  intro m
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hm_le_r : (m : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 10) := Nat.floor_le (by positivity)
  have hm_le_half : (m : ℝ) ≤ (n : ℝ) / 2 := by
    have h1 := rpow_step_thousand hn1 hy1000 (a := (1 : ℝ) / 10) (b := 1) (by norm_num)
    rw [Real.rpow_one] at h1; linarith
  have hm_le_n : m ≤ n := by
    have : (m : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast this
  have hnm_ge : (n : ℝ) / 2 ≤ ((n - m : ℕ) : ℝ) := by rw [Nat.cast_sub hm_le_n]; linarith
  have hchoose_le : (Nat.choose n m : ℝ) ≤ Real.exp ((n : ℝ) ^ ((1 : ℝ) / 5)) := by
    have h1 : (Nat.choose n m : ℝ) ≤ (n : ℝ) ^ m := by exact_mod_cast nat_choose_le_pow n m
    refine h1.trans ?_
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hn_pos]
    apply Real.exp_le_exp.mpr
    have hln := log_le_rpow_mul hn1 (ε := (1 : ℝ) / 1000) (by norm_num)
    norm_num at hln
    have hm_prod : Real.log (n : ℝ) * (m : ℝ) ≤
        1000 * (n : ℝ) ^ ((1 : ℝ) / 1000) * (n : ℝ) ^ ((1 : ℝ) / 10) :=
      mul_le_mul hln hm_le_r (Nat.cast_nonneg m) (by positivity)
    have hmul := rpow_mul_rpow_eq hn_pos (a := (1 : ℝ) / 1000) (b := (1 : ℝ) / 10)
      (c := (101 : ℝ) / 1000) (by norm_num)
    have hstep := rpow_step_thousand hn1 hy1000 (a := (101 : ℝ) / 1000) (b := (1 : ℝ) / 5)
      (by norm_num)
    rw [mul_assoc, hmul] at hm_prod
    exact hm_prod.trans hstep
  constructor
  · have hB_pow : B ^ (n - m) ≤ Real.exp (-(u₀ / 4) * (n : ℝ)) := by
      have h1 : B ≤ Real.exp (-u₀ / 2) := hB1.trans (by linarith [Real.add_one_le_exp (-u₀ / 2)])
      calc B ^ (n - m) ≤ (Real.exp (-u₀ / 2)) ^ (n - m) := pow_le_pow_left₀ hB_nn h1 _
        _ = Real.exp (-(u₀ / 2) * ((n - m : ℕ) : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (-(u₀ / 4) * (n : ℝ)) := Real.exp_le_exp.mpr (by nlinarith)
    have h2exp : (2 : ℝ) ^ ((n : ℝ) ^ ((99 : ℝ) / 100)) ≤ Real.exp ((n : ℝ) ^ ((99 : ℝ) / 100)) :=
      two_rpow_le_exp (by positivity)
    have hsum_exp : (n : ℝ) ^ ((1 : ℝ) / 5) + (n : ℝ) ^ ((99 : ℝ) / 100) ≤ (u₀ / 8) * (n : ℝ) := by
      have hprod : 16 ≤ u₀ * (n : ℝ) ^ ((1 : ℝ) / 1000) := by
        have := mul_le_mul_of_nonneg_left hy_u0 hu₀_pos.le
        rwa [mul_div_cancel₀ _ hu₀_pos.ne'] at this
      have h1 : (n : ℝ) ^ ((1 : ℝ) / 5) ≤ (n : ℝ) ^ ((99 : ℝ) / 100) :=
        rpow_mono_of_ge_one hn_ge1 (by norm_num)
      have hm := rpow_mul_rpow_eq hn_pos (a := (1 : ℝ) / 1000) (b := (99 : ℝ) / 100)
        (c := (991 : ℝ) / 1000) (by norm_num)
      have h2 : (n : ℝ) ^ ((991 : ℝ) / 1000) ≤ (n : ℝ) := by
        simpa using rpow_mono_of_ge_one hn_ge1 (a := (991 : ℝ) / 1000) (b := 1) (by norm_num)
      have h3 : 16 * (n : ℝ) ^ ((99 : ℝ) / 100) ≤ u₀ * (n : ℝ) := by
        calc 16 * (n : ℝ) ^ ((99 : ℝ) / 100)
            ≤ (u₀ * (n : ℝ) ^ ((1 : ℝ) / 1000)) * (n : ℝ) ^ ((99 : ℝ) / 100) := by gcongr
          _ = u₀ * (n : ℝ) ^ ((991 : ℝ) / 1000) := by rw [mul_assoc, hm]
          _ ≤ u₀ * (n : ℝ) := by gcongr
      linarith
    calc (Nat.choose n m : ℝ) * (2 : ℝ) ^ ((n : ℝ) ^ ((99 : ℝ) / 100)) * B ^ (n - m)
        ≤ Real.exp ((n : ℝ) ^ ((1 : ℝ) / 5)) * Real.exp ((n : ℝ) ^ ((99 : ℝ) / 100)) *
            Real.exp (-(u₀ / 4) * (n : ℝ)) := by gcongr
      _ = Real.exp ((n : ℝ) ^ ((1 : ℝ) / 5) + (n : ℝ) ^ ((99 : ℝ) / 100) - (u₀ / 4) * (n : ℝ)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-c_jl * (n : ℝ)) := Real.exp_le_exp.mpr (by nlinarith)
  · let Q : ℝ := 64 * Ccnt * (2 : ℝ) ^ ℓ / (n : ℝ) ^ ((1 : ℝ) / 10)
    have hQ_nn : 0 ≤ Q := by dsimp [Q]; positivity
    have hQ_split : Q ^ n = Q ^ m * Q ^ (n - m) := by
      rw [← pow_add, Nat.add_sub_of_le hm_le_n]
    have hprod_nm : Q ^ (n - m) * B ^ (n - m) ≤ Real.exp (-(n : ℝ)) := by
      rw [← mul_pow]
      have hcancel : Q * B ≤ 512 * Ccnt / (n : ℝ) ^ ((9 : ℝ) / 100) := by
        have h2c : (2 : ℝ) ^ ℓ * (2 : ℝ) ^ (-(ℓ : ℝ)) = 1 := by
          rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, mul_inv_cancel₀ (by positivity)]
        have hdiv := rpow_div_rpow_eq hn_pos (a := (1 : ℝ) / 10) (b := (1 : ℝ) / 100)
          (c := (9 : ℝ) / 100) (by norm_num)
        calc Q * B ≤ Q * (8 * (n : ℝ) ^ ((1 : ℝ) / 100) * (2 : ℝ) ^ (-(ℓ : ℝ))) :=
              mul_le_mul_of_nonneg_left hB2 hQ_nn
          _ = 512 * Ccnt * ((2 : ℝ) ^ ℓ * (2 : ℝ) ^ (-(ℓ : ℝ))) /
              ((n : ℝ) ^ ((1 : ℝ) / 10) / (n : ℝ) ^ ((1 : ℝ) / 100)) := by
              dsimp [Q]
              have h10 : (n : ℝ) ^ ((1 : ℝ) / 10) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
              have h100 : (n : ℝ) ^ ((1 : ℝ) / 100) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
              field_simp [h10, h100]; ring
          _ = 512 * Ccnt / (n : ℝ) ^ ((9 : ℝ) / 100) := by rw [h2c, mul_one, hdiv]
      have hbase_le : 512 * Ccnt / (n : ℝ) ^ ((9 : ℝ) / 100) ≤ Real.exp (-2) := by
        have hy_le90 : (n : ℝ) ^ ((1 : ℝ) / 1000) ≤ (n : ℝ) ^ ((9 : ℝ) / 100) :=
          rpow_mono_of_ge_one hn_ge1 (by norm_num)
        rw [div_le_iff₀ (by positivity), Real.exp_neg, inv_mul_eq_div, le_div_iff₀ (Real.exp_pos 2)]
        linarith
      calc (Q * B) ^ (n - m) ≤ (Real.exp (-2)) ^ (n - m) :=
            pow_le_pow_left₀ (mul_nonneg hQ_nn hB_nn) (hcancel.trans hbase_le) _
        _ = Real.exp (-2 * ((n - m : ℕ) : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (-(n : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    have hQ_m : Q ^ m ≤ Real.exp ((n : ℝ) ^ ((1 : ℝ) / 5)) := by
      have hQ_le : Q ≤ 64 * Ccnt * (2 : ℝ) ^ ((n : ℝ) ^ ((2 : ℝ) / 1000)) := by
        have h1 := div_le_self (by positivity : 0 ≤ 64 * Ccnt * (2 : ℝ) ^ ℓ)
          (Real.one_le_rpow hn_ge1 (by norm_num : (0 : ℝ) ≤ 1 / 10))
        have h2ℓ : (2 : ℝ) ^ ℓ ≤ (2 : ℝ) ^ ((n : ℝ) ^ ((2 : ℝ) / 1000)) :=
          (two_pow_ell_le_inv_beta hβ0 hβ1.le hℓ).trans (rpow_inv_two_le hβ_lb)
        exact h1.trans (by gcongr)
      have hQ_exp : 64 * Ccnt * (2 : ℝ) ^ ((n : ℝ) ^ ((2 : ℝ) / 1000)) ≤
          Real.exp ((n : ℝ) ^ ((1 : ℝ) / 10)) := by
        have h2e := two_rpow_le_exp (Real.rpow_nonneg hn_pos.le ((2 : ℝ) / 1000))
        have h1 := rpow_step_thousand hn1 hy1000 (a := (1 : ℝ) / 1000) (b := (1 : ℝ) / 10)
          (by norm_num)
        have h2 := rpow_step_thousand hn1 hy1000 (a := (2 : ℝ) / 1000) (b := (1 : ℝ) / 10)
          (by norm_num)
        have h3 : 64 * Ccnt * Real.exp ((n : ℝ) ^ ((2 : ℝ) / 1000)) ≤
            Real.exp ((n : ℝ) ^ ((1 : ℝ) / 10)) := by
          rw [← Real.exp_log (by positivity : 0 < 64 * Ccnt), ← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith)
        exact (mul_le_mul_of_nonneg_left h2e (by positivity)).trans h3
      have hm_mul := rpow_mul_rpow_eq hn_pos (a := (1 : ℝ) / 10) (b := (1 : ℝ) / 10)
        (c := (1 : ℝ) / 5) (by norm_num)
      calc Q ^ m ≤ (Real.exp ((n : ℝ) ^ ((1 : ℝ) / 10))) ^ m :=
            pow_le_pow_left₀ hQ_nn (hQ_le.trans hQ_exp) m
        _ = Real.exp ((m : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 10)) := by rw [← Real.exp_nat_mul]
        _ ≤ Real.exp ((n : ℝ) ^ ((1 : ℝ) / 5)) := by
            apply Real.exp_le_exp.mpr
            calc (m : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 10)
                ≤ (n : ℝ) ^ ((1 : ℝ) / 10) * (n : ℝ) ^ ((1 : ℝ) / 10) := by gcongr
              _ = (n : ℝ) ^ ((1 : ℝ) / 5) := hm_mul
    have h2_le : 2 * (n : ℝ) ^ ((1 : ℝ) / 5) ≤ (n : ℝ) / 2 := by
      have h1 := rpow_step_thousand hn1 hy1000 (a := (1 : ℝ) / 5) (b := 1) (by norm_num)
      rw [Real.rpow_one] at h1; linarith
    calc (Nat.choose n m : ℝ) * Q ^ n * B ^ (n - m)
        = (Nat.choose n m : ℝ) * Q ^ m * (Q ^ (n - m) * B ^ (n - m)) := by rw [hQ_split]; ring
      _ ≤ Real.exp ((n : ℝ) ^ ((1 : ℝ) / 5)) * Real.exp ((n : ℝ) ^ ((1 : ℝ) / 5)) *
            Real.exp (-(n : ℝ)) := by gcongr
      _ = Real.exp (2 * (n : ℝ) ^ ((1 : ℝ) / 5) - (n : ℝ)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-c_jl * (n : ℝ)) := Real.exp_le_exp.mpr (by nlinarith)

/-- **Dyadic rich-stratum elimination.** There exist `C_jl ≥ 1` and `c_jl > 0` depending only on
`μ` and `C` such that every dyadic rich stratum `richSubgJL` satisfies
`P(∃ a ∈ richSubgJL, ‖(M + N) a‖₂ ≤ η) ≤ C_jl * exp(-c_jl * n)`. -/
theorem jl_subgaussian {C Cξ : ℝ} {μ : Measure ℂ} [IsProbabilityMeasure μ]
    (hsub : IsSubgaussianComplexLaw μ C) (hmean : ∫ z : ℂ, z ∂μ = 0)
    (hgood : IsGoodComplexLaw μ Cξ) :
    ∃ C_jl : ℝ, 1 ≤ C_jl ∧ ∃ c_jl : ℝ, 0 < c_jl ∧
      ∀ (n : ℕ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        (M : Matrix (Fin n) (Fin n) ℂ) {N : Ω → Matrix (Fin n) (Fin n) ℂ},
        IsIIDComplexMatrix N μ P →
        ∀ {K β η : ℝ} {j ℓ : ℕ},
          1 ≤ n →
          (2 : ℝ) ^ (-(n : ℝ) ^ ((1 : ℝ) / 100)) ≤ η →
          (2 : ℝ) ^ (-(n : ℝ) ^ ((2 : ℝ) / 1000)) ≤ β →
          β < 1 →
          1 ≤ 2 * K * (subgF hgood.one_le β)⁻¹ →
          2 * subgOpNormConst hsub.pos * Real.sqrt (n : ℝ) ≤ K →
          ‖M‖ ≤ K →
          j ≤ subgJ β n → ℓ ≤ subgL β →
          4 * η * Real.sqrt (n : ℝ) *
              (2 * K * (subgF hgood.one_le β)⁻¹) ^ (subgJ β n + 1) ≤
            subgAntiConcConst hgood →
          P.real {ω | ∃ a ∈ richSubgJL n μ K β η (subgF hgood.one_le β) j ℓ,
              ‖WithLp.toLp 2 ((M + N ω) *ᵥ a)‖ ≤ η} ≤
            C_jl * Real.exp (-c_jl * (n : ℝ)) := by
  obtain ⟨N_cnt, _, hcnt⟩ := counting_subgaussian hsub hmean hgood
  obtain ⟨N_sbp, _, hsbp⟩ := exists_control_sbp_subgaussian hsub hmean hgood
  let u₀ : ℝ := subgAntiConcConst hgood
  have hu₀_pos : 0 < u₀ := subgAntiConcConst_pos hgood
  have hu₀_lt1 : u₀ < 1 := subgAntiConcConst_lt_one hgood
  let Ccnt : ℝ := countingContinuousConst hgood.one_le
  have hCcnt1 : 1 ≤ Ccnt := countingContinuousConst_one_le hgood.one_le
  let c_jl : ℝ := min (u₀ / 8) (1 / 2)
  have hc_pos : 0 < c_jl := lt_min (by linarith) (by norm_num)
  let M_thr : ℝ := max 1000 (max (16 / u₀) (max (512 * Ccnt * Real.exp 2)
    (2 * Real.log (64 * Ccnt) + 2)))
  obtain ⟨N_asym, _, hN_asym⟩ := exists_rpow_thousand_threshold M_thr (by positivity)
  let N_all : ℕ := max (max N_cnt N_sbp) (max (subgApproxN0 hgood.one_le) N_asym)
  let C_jl : ℝ := max 4 (Real.exp (c_jl * (N_all : ℝ)))
  refine ⟨C_jl, by linarith [le_max_left (4 : ℝ) (Real.exp (c_jl * (N_all : ℝ)))],
    c_jl, hc_pos, fun n Ω _ P _ M N hN {K β η} {j ℓ} hn1 hη_lb hβ_lb hβ1 hKf hK hM hj hℓ hrad ↦ ?_⟩
  by_cases hn_lt : n < N_all
  · have hle1 : P.real {ω | ∃ a ∈ richSubgJL n μ K β η (subgF hgood.one_le β) j ℓ,
        ‖WithLp.toLp 2 ((M + N ω) *ᵥ a)‖ ≤ η} ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    have hge1 : 1 ≤ C_jl * Real.exp (-c_jl * (n : ℝ)) := by
      have hn_le : (n : ℝ) ≤ (N_all : ℝ) := by exact_mod_cast hn_lt.le
      have h1 : Real.exp (c_jl * (n : ℝ)) ≤ C_jl :=
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hn_le hc_pos.le)).trans (le_max_right _ _)
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-c_jl * (n : ℝ))).le
      rwa [← Real.exp_add, show c_jl * (n : ℝ) + -c_jl * (n : ℝ) = 0 by ring, Real.exp_zero] at h2
    exact hle1.trans hge1
  · push Not at hn_lt
    have hn_cnt : N_cnt ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn_lt
    have hn_sbp : N_sbp ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn_lt
    have hn_app : subgApproxN0 hgood.one_le ≤ n :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hn_lt
    have hn_asym : N_asym ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn_lt
    have hη_pos : 0 < η := (Real.rpow_pos_of_pos zero_lt_two _).trans_le hη_lb
    have hβ0 : 0 < β := (Real.rpow_pos_of_pos zero_lt_two _).trans_le hβ_lb
    have hK_2sqrt : 2 * Real.sqrt (n : ℝ) ≤ K := by
      nlinarith [subgOpNormConst_one_le hsub.pos, Real.sqrt_nonneg (n : ℝ)]
    let B : ℝ := min (1 - u₀ / 2) (8 * (n : ℝ) ^ ((1 : ℝ) / 100) * (2 : ℝ) ^ (-(ℓ : ℝ)))
    have hB_nn : 0 ≤ B := le_min (by linarith) (by positivity)
    have hub := union_bound_subgaussian_of_le (B := B) hsub hmean hgood hn_app M hN hη_pos hβ_lb
      hKf hK hM (hsbp hn_sbp hη_pos hβ_lb hKf hK_2sqrt hj hℓ hrad)
    have hcard := (hcnt hn_cnt hη_lb hβ_lb hβ1 hKf hj hℓ).2
    have hy_ge : M_thr ≤ (n : ℝ) ^ ((1 : ℝ) / 1000) := hN_asym hn_asym
    obtain ⟨hterm1, hterm2⟩ := jl_term_bounds hn1 hu₀_pos hCcnt1 hβ0 hβ1 hβ_lb hℓ
      (min_le_left _ _) (min_le_right _ _) hB_nn (min_le_left _ _) (min_le_right _ _)
      ((le_max_left _ _).trans hy_ge)
      (((le_max_left _ _).trans (le_max_right _ _)).trans hy_ge)
      (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hy_ge)
      (((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hy_ge)
    let m : ℕ := Nat.floor ((n : ℝ) ^ ((1 : ℝ) / 10))
    have hmain : (Nat.choose n m : ℝ) *
        ((approxRichSubgJL n μ K β η (subgF hgood.one_le β) j ℓ).ncard : ℝ) * B ^ (n - m) ≤
        2 * Real.exp (-c_jl * (n : ℝ)) := by
      have h1 : (Nat.choose n m : ℝ) *
          ((approxRichSubgJL n μ K β η (subgF hgood.one_le β) j ℓ).ncard : ℝ) * B ^ (n - m) ≤
          (Nat.choose n m : ℝ) *
            ((2 : ℝ) ^ ((n : ℝ) ^ ((99 : ℝ) / 100)) +
              (64 * Ccnt * (2 : ℝ) ^ ℓ / (n : ℝ) ^ ((1 : ℝ) / 10)) ^ n) * B ^ (n - m) := by
        gcongr
      linarith [h1, hterm1, hterm2]
    have hexp_n : Real.exp (-(n : ℝ)) ≤ Real.exp (-c_jl * (n : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_right (u₀ / 8) (1 / 2)])
    have h4_le : 4 * Real.exp (-c_jl * (n : ℝ)) ≤ C_jl * Real.exp (-c_jl * (n : ℝ)) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    linarith [hub, hmain, hexp_n, h4_le]

/-- **Rich-stratum elimination.** Union bound over all dyadic strata `(j, ℓ)`:
`P(∃ v ∈ richSubg n μ β η, ‖(M + N) v‖₂ ≤ η) ≤ C_rich * exp(-c_rich * n)`. -/
theorem eliminate_rich_subgaussian {C Cξ : ℝ} {μ : Measure ℂ} [IsProbabilityMeasure μ]
    (hsub : IsSubgaussianComplexLaw μ C) (hmean : ∫ z : ℂ, z ∂μ = 0)
    (hgood : IsGoodComplexLaw μ Cξ) :
    ∃ C_rich : ℝ, 1 ≤ C_rich ∧ ∃ c_rich : ℝ, 0 < c_rich ∧
      ∀ (n : ℕ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        (M : Matrix (Fin n) (Fin n) ℂ) {N : Ω → Matrix (Fin n) (Fin n) ℂ},
        IsIIDComplexMatrix N μ P →
        ∀ {K β η : ℝ},
          2 ≤ n →
          (2 : ℝ) ^ (-(n : ℝ) ^ ((1 : ℝ) / 100)) ≤ η →
          (2 : ℝ) ^ (-(n : ℝ) ^ ((2 : ℝ) / 1000)) ≤ β →
          β < 1 →
          1 ≤ 2 * K * (subgF hgood.one_le β)⁻¹ →
          2 * subgOpNormConst hsub.pos * Real.sqrt (n : ℝ) ≤ K →
          ‖M‖ ≤ K →
          4 * η * Real.sqrt (n : ℝ) *
              (2 * K * (subgF hgood.one_le β)⁻¹) ^ (subgJ β n + 1) ≤
            subgAntiConcConst hgood →
          P.real {ω | ∃ v ∈ richSubg n μ β η, ‖WithLp.toLp 2 ((M + N ω) *ᵥ v)‖ ≤ η} ≤
            C_rich * Real.exp (-c_rich * (n : ℝ)) := by
  obtain ⟨C_jl, hC_jl1, c_jl, hc_jl_pos, hjl⟩ := jl_subgaussian hsub hmean hgood
  let a : ℝ := c_jl / 2
  have ha_pos : 0 < a := half_pos hc_jl_pos
  let C_rich : ℝ := max 1 (C_jl * (1632 / a ^ 2))
  refine ⟨C_rich, le_max_left _ _, a, ha_pos,
    fun n Ω _ P _ M N hN {K β η} hn2 hη_lb hβ_lb hβ1 hKf hK hM hrad ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hη_pos : 0 < η := (Real.rpow_pos_of_pos zero_lt_two _).trans_le hη_lb
  have hβ0 : 0 < β := (Real.rpow_pos_of_pos zero_lt_two _).trans_le hβ_lb
  let f : ℝ := subgF hgood.one_le β
  let idx : Finset (ℕ × ℕ) := Finset.range (subgJ β n + 1) ×ˢ Finset.range (subgL β + 1)
  have hcover : {ω | ∃ v ∈ richSubg n μ β η, ‖WithLp.toLp 2 ((M + N ω) *ᵥ v)‖ ≤ η} ⊆
      ⋃ p ∈ idx, {ω | ∃ a ∈ richSubgJL n μ K β η f p.1 p.2,
        ‖WithLp.toLp 2 ((M + N ω) *ᵥ a)‖ ≤ η} := by
    rintro ω ⟨v, hv, hv_norm⟩
    obtain ⟨j, hj, ℓ, hℓ, hvJL⟩ := exists_richSubgJL_of_mem_richSubg hn2 hβ0 hη_pos hKf hv
    have hp_mem : (j, ℓ) ∈ idx := Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj), Finset.mem_range.mpr (Nat.lt_succ_of_le hℓ)⟩
    exact Set.mem_biUnion hp_mem ⟨v, hvJL, hv_norm⟩
  have hunion : P.real {ω | ∃ v ∈ richSubg n μ β η, ‖WithLp.toLp 2 ((M + N ω) *ᵥ v)‖ ≤ η} ≤
      ((subgJ β n + 1 : ℕ) : ℝ) * ((subgL β + 1 : ℕ) : ℝ) *
        (C_jl * Real.exp (-c_jl * (n : ℝ))) := by
    calc P.real {ω | ∃ v ∈ richSubg n μ β η, ‖WithLp.toLp 2 ((M + N ω) *ᵥ v)‖ ≤ η}
        ≤ P.real (⋃ p ∈ idx, {ω | ∃ a ∈ richSubgJL n μ K β η f p.1 p.2,
            ‖WithLp.toLp 2 ((M + N ω) *ᵥ a)‖ ≤ η}) :=
          measureReal_mono hcover (measure_ne_top P _)
      _ ≤ ∑ p ∈ idx, P.real {ω | ∃ a ∈ richSubgJL n μ K β η f p.1 p.2,
            ‖WithLp.toLp 2 ((M + N ω) *ᵥ a)‖ ≤ η} :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _p ∈ idx, (C_jl * Real.exp (-c_jl * (n : ℝ))) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hp' := Finset.mem_product.mp hp
          exact hjl n M hN hn1 hη_lb hβ_lb hβ1 hKf hK hM
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp'.1))
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp'.2)) hrad
      _ = ((subgJ β n + 1 : ℕ) : ℝ) * ((subgL β + 1 : ℕ) : ℝ) *
            (C_jl * Real.exp (-c_jl * (n : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product, Finset.card_range,
            Finset.card_range, Nat.cast_mul]
  have hlogβ : Real.log β⁻¹ / Real.log 2 ≤ (n : ℝ) := by
    rw [div_le_iff₀ (Real.log_pos one_lt_two)]
    have hlog_inv : Real.log β⁻¹ ≤ (n : ℝ) ^ ((2 : ℝ) / 1000) * Real.log 2 := by
      have := Real.log_le_log (inv_pos.mpr hβ0) (rpow_inv_two_le hβ_lb)
      rwa [Real.log_rpow zero_lt_two] at this
    have hrpow_le : (n : ℝ) ^ ((2 : ℝ) / 1000) ≤ (n : ℝ) := by
      simpa using rpow_mono_of_ge_one (by exact_mod_cast hn1 : (1 : ℝ) ≤ (n : ℝ))
        (a := (2 : ℝ) / 1000) (b := 1) (by norm_num)
    nlinarith [Real.log_pos one_lt_two]
  have hlogβ_nn : 0 ≤ Real.log β⁻¹ := Real.log_nonneg ((one_le_inv₀ hβ0).mpr hβ1.le)
  have hL_le : (subgL β : ℝ) ≤ (n : ℝ) := by
    rw [subgL_def]
    exact (Nat.floor_le (div_nonneg hlogβ_nn (Real.log_pos one_lt_two).le)).trans hlogβ
  have hJ_le : (subgJ β n : ℝ) ≤ 100 * (n : ℝ) := by
    rw [subgJ_def]
    have hlog2_le_n : Real.log 2 ≤ Real.log (n : ℝ) :=
      Real.log_le_log zero_lt_two (by exact_mod_cast hn2)
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hdiv_le : 100 * Real.log β⁻¹ / Real.log (n : ℝ) ≤ 100 * (Real.log β⁻¹ / Real.log 2) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left hlogβ_nn (Real.log_pos one_lt_two) hlog2_le_n) (by norm_num)
    linarith [Nat.floor_le (by positivity : 0 ≤ 100 * Real.log β⁻¹ / Real.log (n : ℝ))]
  have hpoly : ((subgJ β n + 1 : ℕ) : ℝ) * ((subgL β + 1 : ℕ) : ℝ) ≤ 408 * (n : ℝ) ^ 2 := by
    push_cast; nlinarith [(by exact_mod_cast hn1 : (1 : ℝ) ≤ (n : ℝ))]
  have hquad_exp : (n : ℝ) ^ 2 * Real.exp (-a * (n : ℝ)) ≤ 4 / a ^ 2 := by
    have h2 : a ^ 2 * (n : ℝ) ^ 2 / 4 ≤ Real.exp (a * (n : ℝ)) := by
      simpa [mul_pow] using sq_div_four_le_exp (u := a * (n : ℝ)) (by positivity)
    have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-a * (n : ℝ))).le
    rw [← Real.exp_add, show a * (n : ℝ) + -a * (n : ℝ) = 0 by ring, Real.exp_zero] at h3
    rw [le_div_iff₀ (sq_pos_of_pos ha_pos)]; linarith
  have hsplit_exp : Real.exp (-c_jl * (n : ℝ)) =
      Real.exp (-a * (n : ℝ)) * Real.exp (-a * (n : ℝ)) := by
    rw [← Real.exp_add]; congr 1; dsimp [a]; ring
  calc P.real {ω | ∃ v ∈ richSubg n μ β η, ‖WithLp.toLp 2 ((M + N ω) *ᵥ v)‖ ≤ η}
      ≤ (408 * (n : ℝ) ^ 2) * (C_jl * Real.exp (-c_jl * (n : ℝ))) :=
        hunion.trans (mul_le_mul_of_nonneg_right hpoly (by positivity))
    _ = 408 * C_jl * ((n : ℝ) ^ 2 * Real.exp (-a * (n : ℝ))) * Real.exp (-a * (n : ℝ)) := by
        rw [hsplit_exp]; ring
    _ ≤ 408 * C_jl * (4 / a ^ 2) * Real.exp (-a * (n : ℝ)) := by gcongr
    _ = C_jl * (1632 / a ^ 2) * Real.exp (-a * (n : ℝ)) := by ring
    _ ≤ C_rich * Real.exp (-a * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

end EliminateRichSubgaussian

/-! ### 4. Main subgaussian smoothed-analysis theorem -/

section MainSubgaussianTheorem

private lemma one_le_main_base {n : ℕ} (hn2 : 2 ≤ n) {C_thm mnorm α : ℝ}
    (hC : 1 ≤ C_thm) (hm : 0 ≤ mnorm) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    1 ≤ C_thm * (mnorm + Real.sqrt (n : ℝ)) * α⁻¹ * (n : ℝ) ^ 2 := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hsqrt1 : 1 ≤ Real.sqrt (n : ℝ) := by simpa using Real.sqrt_le_sqrt hn1
  have h2 : 1 ≤ α⁻¹ := (one_le_inv₀ hα0).mpr hα1
  have h4 : 1 ≤ C_thm * (mnorm + Real.sqrt (n : ℝ)) := by nlinarith
  have h5 : 1 ≤ C_thm * (mnorm + Real.sqrt (n : ℝ)) * α⁻¹ := by nlinarith
  nlinarith

private lemma main_subg_beta_lb {n : ℕ} (hn2 : 2 ≤ n) {α : ℝ}
    (hα_lb : (2 : ℝ) ^ (-(n : ℝ) ^ ((1 : ℝ) / 1000)) ≤ α)
    (hy1000 : 1000 ≤ (n : ℝ) ^ ((1 : ℝ) / 1000)) :
    (2 : ℝ) ^ (-(n : ℝ) ^ ((2 : ℝ) / 1000)) ≤ subgBeta α n := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  rw [subgBeta_def, le_div_iff₀ hn_pos]
  have hn_le : (n : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ ((2 : ℝ) / 1000) - (n : ℝ) ^ ((1 : ℝ) / 1000)) := by
    have hln := log_le_seventy_rpow hn1 hy1000
    have hstep := rpow_step_thousand hn1 hy1000 (a := (1 : ℝ) / 1000) (b := (2 : ℝ) / 1000)
      (by norm_num)
    have hmono := rpow_mono_of_ge_one hn_ge1 (a := (1 : ℝ) / 1000) (b := (2 : ℝ) / 1000)
      (by norm_num)
    exact exp_log_le_two_rpow_of_le hn_pos (by linarith) (by linarith)
  calc (2 : ℝ) ^ (-(n : ℝ) ^ ((2 : ℝ) / 1000)) * (n : ℝ)
      ≤ (2 : ℝ) ^ (-(n : ℝ) ^ ((2 : ℝ) / 1000)) *
          (2 : ℝ) ^ ((n : ℝ) ^ ((2 : ℝ) / 1000) - (n : ℝ) ^ ((1 : ℝ) / 1000)) := by gcongr
    _ = (2 : ℝ) ^ (-(n : ℝ) ^ ((1 : ℝ) / 1000)) := by
        rw [← Real.rpow_add zero_lt_two]; congr 1; ring
    _ ≤ α := hα_lb

private lemma main_subg_rad_floor {n : ℕ} (hn2 : 2 ≤ n)
    {Cop Cd c₀ α β K f mnorm : ℝ}
    (hCop1 : 1 ≤ Cop) (hCd1 : 1 ≤ Cd) (hc₀_pos : 0 < c₀)
    (hβ_pos : 0 < β) (hβ_lt1 : β < 1)
    (hm_nn : 0 ≤ mnorm) (hm_ub : mnorm ≤ (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 1000)))
    (hα_lb : (2 : ℝ) ^ (-(n : ℝ) ^ ((1 : ℝ) / 1000)) ≤ α)
    (hβ_lb : (2 : ℝ) ^ (-(n : ℝ) ^ ((2 : ℝ) / 1000)) ≤ β)
    (hKf_lb : 1 ≤ 2 * K * f⁻¹)
    (hKf_ub : 2 * K * f⁻¹ ≤ 400 * Cop * Cd * (mnorm + Real.sqrt (n : ℝ)) * α⁻¹ * (n : ℝ))
    (hy1000 : 1000 ≤ (n : ℝ) ^ ((1 : ℝ) / 1000))
    (hy_cc : 4 * Real.log (800 * Cop * Cd) + 4 ≤ (n : ℝ) ^ ((1 : ℝ) / 1000))
    (hy_c0 : 4 * Real.log (1 / c₀) + 4 ≤ (n : ℝ) ^ ((1 : ℝ) / 1000)) :
    4 * (2 : ℝ) ^ (-(n : ℝ) ^ ((1 : ℝ) / 100)) * Real.sqrt (n : ℝ) *
      (2 * K * f⁻¹) ^ (subgJ β n + 1) ≤ c₀ := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hα_pos : 0 < α := (Real.rpow_pos_of_pos zero_lt_two _).trans_le hα_lb
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hsqrt_le_n : Real.sqrt (n : ℝ) ≤ (n : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨hn_pos.le, by nlinarith⟩
  have hM_plus : mnorm + Real.sqrt (n : ℝ) ≤
      2 * (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 1000)) * (n : ℝ) := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 1000)) :=
      Real.one_le_rpow one_le_two (by positivity)
    nlinarith
  have hα_inv : α⁻¹ ≤ (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 1000)) := rpow_inv_two_le hα_lb
  have hln := log_le_seventy_rpow hn1 hy1000
  have hKf_2 : 2 * K * f⁻¹ ≤ (2 : ℝ) ^ (3 * (n : ℝ) ^ ((2 : ℝ) / 1000)) := by
    have hconst : 800 * Cop * Cd * (n : ℝ) ^ 2 ≤
        (2 : ℝ) ^ (3 * (n : ℝ) ^ ((2 : ℝ) / 1000) - 2 * (n : ℝ) ^ ((1 : ℝ) / 1000)) := by
      have hstep := rpow_step_thousand hn1 hy1000 (a := (1 : ℝ) / 1000) (b := (2 : ℝ) / 1000)
        (by norm_num)
      refine exp_log_le_two_rpow_of_le (by positivity) (by linarith) ?_
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      push_cast; linarith
    calc 2 * K * f⁻¹
        ≤ 400 * Cop * Cd * (2 * (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 1000)) * (n : ℝ)) *
            (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 1000)) * (n : ℝ) := hKf_ub.trans (by gcongr)
      _ = (800 * Cop * Cd * (n : ℝ) ^ 2) * (2 : ℝ) ^ (2 * (n : ℝ) ^ ((1 : ℝ) / 1000)) := by
          have h2y : (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 1000)) *
              (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 1000)) =
              (2 : ℝ) ^ (2 * (n : ℝ) ^ ((1 : ℝ) / 1000)) := by
            rw [← Real.rpow_add zero_lt_two]; congr 1; ring
          rw [← h2y]; ring
      _ ≤ (2 : ℝ) ^ (3 * (n : ℝ) ^ ((2 : ℝ) / 1000) - 2 * (n : ℝ) ^ ((1 : ℝ) / 1000)) *
            (2 : ℝ) ^ (2 * (n : ℝ) ^ ((1 : ℝ) / 1000)) := by gcongr
      _ = (2 : ℝ) ^ (3 * (n : ℝ) ^ ((2 : ℝ) / 1000)) := by
          rw [← Real.rpow_add zero_lt_two, sub_add_cancel]
  have hJ_le : (subgJ β n : ℝ) + 1 ≤ 101 * (n : ℝ) ^ ((2 : ℝ) / 1000) := by
    have hlog2_le_n : Real.log 2 ≤ Real.log (n : ℝ) :=
      Real.log_le_log zero_lt_two (by exact_mod_cast hn2)
    have hlog_inv : Real.log β⁻¹ ≤ (n : ℝ) ^ ((2 : ℝ) / 1000) * Real.log 2 := by
      have := Real.log_le_log (inv_pos.mpr hβ_pos) (rpow_inv_two_le hβ_lb)
      rwa [Real.log_rpow zero_lt_two] at this
    have h1 : (subgJ β n : ℝ) ≤ 100 * (n : ℝ) ^ ((2 : ℝ) / 1000) := by
      rw [subgJ_def]
      refine (Nat.floor_le (div_nonneg (mul_nonneg (by norm_num)
        (Real.log_nonneg ((one_le_inv₀ hβ_pos).mpr hβ_lt1.le))) hlogn_pos.le)).trans ?_
      rw [div_le_iff₀ hlogn_pos]
      nlinarith [Real.log_pos one_lt_two, Real.rpow_nonneg hn_pos.le ((2 : ℝ) / 1000)]
    linarith [Real.one_le_rpow hn_ge1 (by norm_num : (0 : ℝ) ≤ 2 / 1000)]
  have hpow_le : (2 * K * f⁻¹) ^ (subgJ β n + 1) ≤
      (2 : ℝ) ^ (303 * (n : ℝ) ^ ((4 : ℝ) / 1000)) := by
    have hm := rpow_mul_rpow_eq hn_pos (a := (2 : ℝ) / 1000) (b := (2 : ℝ) / 1000)
      (c := (4 : ℝ) / 1000) (by norm_num)
    calc (2 * K * f⁻¹) ^ (subgJ β n + 1)
        ≤ ((2 : ℝ) ^ (3 * (n : ℝ) ^ ((2 : ℝ) / 1000))) ^ (subgJ β n + 1) :=
          pow_le_pow_left₀ (by linarith) hKf_2 _
      _ = (2 : ℝ) ^ (3 * (n : ℝ) ^ ((2 : ℝ) / 1000) * ((subgJ β n : ℝ) + 1)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; push_cast; ring_nf
      _ ≤ (2 : ℝ) ^ (303 * (n : ℝ) ^ ((4 : ℝ) / 1000)) := by
          apply Real.rpow_le_rpow_of_exponent_le one_le_two
          calc 3 * (n : ℝ) ^ ((2 : ℝ) / 1000) * ((subgJ β n : ℝ) + 1)
              ≤ 3 * (n : ℝ) ^ ((2 : ℝ) / 1000) * (101 * (n : ℝ) ^ ((2 : ℝ) / 1000)) := by gcongr
            _ = 303 * ((n : ℝ) ^ ((2 : ℝ) / 1000) * (n : ℝ) ^ ((2 : ℝ) / 1000)) := by ring
            _ = 303 * (n : ℝ) ^ ((4 : ℝ) / 1000) := by rw [hm]
  have h4sqrt : 4 * Real.sqrt (n : ℝ) / c₀ ≤
      (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 100) - 303 * (n : ℝ) ^ ((4 : ℝ) / 1000)) := by
    have hlog4 : Real.log 4 ≤ 4 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hstep1 := rpow_step_thousand hn1 hy1000 (a := (1 : ℝ) / 1000) (b := (4 : ℝ) / 1000)
      (by norm_num)
    have hstep2 := rpow_step_thousand hn1 hy1000 (a := (4 : ℝ) / 1000) (b := (1 : ℝ) / 100)
      (by norm_num)
    have h4n_le : 4 * (n : ℝ) / c₀ ≤
        (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 100) - 303 * (n : ℝ) ^ ((4 : ℝ) / 1000)) := by
      refine exp_log_le_two_rpow_of_le (by positivity) (by linarith) ?_
      rw [div_eq_mul_inv, Real.log_mul (by positivity) (inv_ne_zero hc₀_pos.ne'),
        Real.log_mul (by norm_num) hn_pos.ne', ← one_div]
      linarith
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_le_n (by norm_num))
      hc₀_pos.le).trans h4n_le
  have hdiv_le : 4 * (2 : ℝ) ^ (-(n : ℝ) ^ ((1 : ℝ) / 100)) * Real.sqrt (n : ℝ) *
      (2 * K * f⁻¹) ^ (subgJ β n + 1) / c₀ ≤ 1 := by
    calc 4 * (2 : ℝ) ^ (-(n : ℝ) ^ ((1 : ℝ) / 100)) * Real.sqrt (n : ℝ) *
          (2 * K * f⁻¹) ^ (subgJ β n + 1) / c₀
        = (2 : ℝ) ^ (-(n : ℝ) ^ ((1 : ℝ) / 100)) * (4 * Real.sqrt (n : ℝ) / c₀) *
          (2 * K * f⁻¹) ^ (subgJ β n + 1) := by ring
      _ ≤ (2 : ℝ) ^ (-(n : ℝ) ^ ((1 : ℝ) / 100)) *
          (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 100) - 303 * (n : ℝ) ^ ((4 : ℝ) / 1000)) *
          (2 : ℝ) ^ (303 * (n : ℝ) ^ ((4 : ℝ) / 1000)) := by gcongr
      _ = 1 := by
          rw [← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]
          convert Real.rpow_zero (2 : ℝ) using 2; ring
  rwa [div_le_one hc₀_pos] at hdiv_le

private lemma main_subg_rad_upper {n : ℕ} (hn2 : 2 ≤ n)
    {C_thm Cop Cd c₀ α η K f mnorm : ℝ}
    (hC_ge2 : 2 ≤ C_thm) (hC_ge_Kf : 400 * Cop * Cd ≤ C_thm) (hC_ge_c0 : 4 / c₀ ≤ C_thm)
    (hc₀_pos : 0 < c₀) (hm_nn : 0 ≤ mnorm) (hα_pos : 0 < α) (hα_lt : α < 1 / 2)
    (hKf_lb : 1 ≤ 2 * K * f⁻¹)
    (hKf_ub : 2 * K * f⁻¹ ≤ 400 * Cop * Cd * (mnorm + Real.sqrt (n : ℝ)) * α⁻¹ * (n : ℝ))
    (hη_cond : η ≤ (C_thm * (mnorm + Real.sqrt (n : ℝ)) * α⁻¹ * (n : ℝ) ^ 2) ^
      (-(100 * (Real.log α⁻¹ / Real.log (n : ℝ)) + 102))) :
    4 * η * Real.sqrt (n : ℝ) * (2 * K * f⁻¹) ^ (subgJ (subgBeta α n) n + 1) ≤ c₀ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hsqrt1 : 1 ≤ Real.sqrt (n : ℝ) := by simpa using Real.sqrt_le_sqrt hn_ge1
  let B : ℝ := C_thm * (mnorm + Real.sqrt (n : ℝ)) * α⁻¹ * (n : ℝ) ^ 2
  have hB_ge1 : 1 ≤ B := one_le_main_base hn2 (by linarith) hm_nn hα_pos (by linarith)
  have hKf_le_B : 2 * K * f⁻¹ ≤ B := by
    have h1 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have h2 : 0 ≤ mnorm + Real.sqrt (n : ℝ) := by positivity
    have h3 : 0 ≤ α⁻¹ := inv_nonneg.mpr hα_pos.le
    calc 2 * K * f⁻¹
        ≤ (400 * Cop * Cd) * (mnorm + Real.sqrt (n : ℝ)) * α⁻¹ * (n : ℝ) := by
          simpa [mul_assoc] using hKf_ub
      _ ≤ C_thm * (mnorm + Real.sqrt (n : ℝ)) * α⁻¹ * (n : ℝ) ^ 2 := by gcongr
  have h4_le_B : 4 * Real.sqrt (n : ℝ) / c₀ ≤ B := by
    have hsqrt_le_n2 : Real.sqrt (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      have h1 : Real.sqrt (n : ℝ) ≤ (n : ℝ) := Real.sqrt_le_iff.mpr ⟨hn_pos.le, by nlinarith⟩
      nlinarith
    have h1 : 1 ≤ mnorm + Real.sqrt (n : ℝ) := by linarith
    have h2 : 1 ≤ α⁻¹ := (one_le_inv₀ hα_pos).mpr (by linarith)
    calc 4 * Real.sqrt (n : ℝ) / c₀ = (4 / c₀) * Real.sqrt (n : ℝ) := by ring
      _ ≤ C_thm * (n : ℝ) ^ 2 :=
          mul_le_mul hC_ge_c0 hsqrt_le_n2 (Real.sqrt_nonneg _) (by linarith)
      _ = C_thm * 1 * 1 * (n : ℝ) ^ 2 := by ring
      _ ≤ C_thm * (mnorm + Real.sqrt (n : ℝ)) * α⁻¹ * (n : ℝ) ^ 2 := by gcongr
  have hβ_pos : 0 < subgBeta α n := subgBeta_pos hα_pos (by omega)
  have hβ_lt1 : subgBeta α n < 1 := by
    rw [subgBeta_def, div_lt_one hn_pos]; linarith [(by exact_mod_cast hn2 : (2 : ℝ) ≤ (n : ℝ))]
  have hexp_le : ((subgJ (subgBeta α n) n : ℝ) + 2) ≤
      100 * (Real.log α⁻¹ / Real.log (n : ℝ)) + 102 := by
    have hlogβ_eq : Real.log (subgBeta α n)⁻¹ = Real.log α⁻¹ + Real.log (n : ℝ) := by
      rw [subgBeta_def, inv_div, div_eq_mul_inv, mul_comm,
        Real.log_mul (inv_ne_zero hα_pos.ne') hn_pos.ne']
    have hnn : 0 ≤ 100 * Real.log (subgBeta α n)⁻¹ / Real.log (n : ℝ) :=
      div_nonneg (mul_nonneg (by norm_num)
        (Real.log_nonneg ((one_le_inv₀ hβ_pos).mpr hβ_lt1.le))) hlogn_pos.le
    have hJ : (subgJ (subgBeta α n) n : ℝ) ≤
        100 * Real.log (subgBeta α n)⁻¹ / Real.log (n : ℝ) := by
      rw [subgJ_def]; exact Nat.floor_le hnn
    rw [hlogβ_eq, mul_add, add_div, mul_div_assoc, mul_div_assoc, div_self hlogn_pos.ne',
      mul_one] at hJ
    linarith
  have hdiv_le : 4 * η * Real.sqrt (n : ℝ) *
      (2 * K * f⁻¹) ^ (subgJ (subgBeta α n) n + 1) / c₀ ≤ 1 := by
    calc 4 * η * Real.sqrt (n : ℝ) * (2 * K * f⁻¹) ^ (subgJ (subgBeta α n) n + 1) / c₀
        = η * ((4 * Real.sqrt (n : ℝ) / c₀) *
            (2 * K * f⁻¹) ^ (subgJ (subgBeta α n) n + 1)) := by ring
      _ ≤ B ^ (-(100 * (Real.log α⁻¹ / Real.log (n : ℝ)) + 102)) *
            (B * B ^ (subgJ (subgBeta α n) n + 1)) := by
          refine mul_le_mul hη_cond ?_ (by positivity) (by positivity)
          exact mul_le_mul h4_le_B (pow_le_pow_left₀ (by linarith) hKf_le_B _)
            (by positivity) (by linarith)
      _ = B ^ (-(100 * (Real.log α⁻¹ / Real.log (n : ℝ)) + 102)) *
            B ^ ((subgJ (subgBeta α n) n : ℝ) + 2) := by
          congr 1; rw [← pow_succ', ← Real.rpow_natCast]; congr 1; push_cast; ring
      _ ≤ B ^ (-(100 * (Real.log α⁻¹ / Real.log (n : ℝ)) + 102)) *
            B ^ (100 * (Real.log α⁻¹ / Real.log (n : ℝ)) + 102) := by gcongr
      _ = 1 := by
          rw [← Real.rpow_add (zero_lt_one.trans_le hB_ge1), neg_add_cancel, Real.rpow_zero]
  rwa [div_le_one hc₀_pos] at hdiv_le

private lemma main_subgaussian_core {μ : Measure ℂ} {C_subg : ℝ}
    (hμ : IsCenteredUnitVarComplexLaw μ) (hsub : IsSubgaussianComplexLaw μ C_subg) :
    ∃ C_thm : ℝ, 1 ≤ C_thm ∧
      ∀ (n : ℕ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        (M : Matrix (Fin n) (Fin n) ℂ) {N : Ω → Matrix (Fin n) (Fin n) ℂ},
        IsIIDComplexMatrix N μ P →
        ∀ {α η : ℝ},
          ‖M‖ ≤ (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 1000)) →
          (2 : ℝ) ^ (-(n : ℝ) ^ ((1 : ℝ) / 1000)) ≤ α →
          (2 ≤ n → α < 1 / 2 →
            η ≤ (C_thm * (‖M‖ + Real.sqrt (n : ℝ)) * α⁻¹ * (n : ℝ) ^ 2) ^
              (-(100 * (Real.log α⁻¹ / Real.log (n : ℝ)) + 102))) →
          P.real {ω | (M + N ω).minSingularValue ≤ η} ≤ C_thm * α := by
  have : IsProbabilityMeasure μ := (isCenteredUnitVarComplexLaw_def μ |>.mp hμ).1
  have hmean : ∫ z : ℂ, z ∂μ = 0 := (isCenteredUnitVarComplexLaw_def μ |>.mp hμ).2.2.1
  obtain ⟨Cξ, hgood⟩ := hμ.exists_isGoodComplexLaw
  obtain ⟨C_rich, hC_rich1, c_rich, hc_rich_pos, hrich⟩ :=
    eliminate_rich_subgaussian hsub hmean hgood
  let Cop : ℝ := subgOpNormConst hsub.pos
  have hCop1 : 1 ≤ Cop := subgOpNormConst_one_le hsub.pos
  let Cd : ℝ := diophantineConstC hgood.one_le
  have hCd1 : 1 ≤ Cd := one_le_diophantineConstC hgood.one_le
  let c₀ : ℝ := subgAntiConcConst hgood
  have hc₀_pos : 0 < c₀ := subgAntiConcConst_pos hgood
  let M_thr : ℝ := max 1000 (max (4 * Real.log (800 * Cop * Cd) + 4)
    (max (4 * Real.log (1 / c₀) + 4)
      (max (2 / c_rich) (2 * Real.log C_rich / c_rich))))
  obtain ⟨N_thr, hN_ge2, hN_spec⟩ := exists_rpow_thousand_threshold M_thr (by positivity)
  let C_thm : ℝ := max (max 2 (2 ^ ((N_thr : ℝ) ^ ((1 : ℝ) / 1000))))
    (max (400 * Cop * Cd) (4 / c₀))
  have hC_ge2 : 2 ≤ C_thm := (le_max_left _ _).trans (le_max_left _ _)
  have hC_ge_small : (2 : ℝ) ^ ((N_thr : ℝ) ^ ((1 : ℝ) / 1000)) ≤ C_thm :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hC_ge_Kf : 400 * Cop * Cd ≤ C_thm := (le_max_left _ _).trans (le_max_right _ _)
  have hC_ge_c0 : 4 / c₀ ≤ C_thm := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C_thm, by linarith, fun n Ω _ P _ M N hN {α η} hM_ub hα_lb hη_ub ↦ ?_⟩
  by_cases hn_lt : n < N_thr
  · have hle1 : P.real {ω | (M + N ω).minSingularValue ≤ η} ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    have hpow_le : (n : ℝ) ^ ((1 : ℝ) / 1000) ≤ (N_thr : ℝ) ^ ((1 : ℝ) / 1000) :=
      Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast hn_lt.le) (by norm_num)
    have hα_ge : (2 : ℝ) ^ (-(N_thr : ℝ) ^ ((1 : ℝ) / 1000)) ≤ α :=
      (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)).trans hα_lb
    have hge1 : 1 ≤ C_thm * α := by
      have h1 := mul_le_mul hC_ge_small hα_ge (Real.rpow_nonneg zero_le_two _) (by linarith)
      rwa [← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero] at h1
    exact hle1.trans hge1
  · push Not at hn_lt
    by_cases hα_big : 1 / 2 ≤ α
    · have hle1 : P.real {ω | (M + N ω).minSingularValue ≤ η} ≤ 1 :=
        (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
      linarith [mul_le_mul hC_ge2 hα_big (by norm_num) (by linarith)]
    · push Not at hα_big
      have hn2 : 2 ≤ n := hN_ge2.trans hn_lt
      have hn1 : 1 ≤ n := by omega
      have : NeZero n := ⟨by omega⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have hα_pos : 0 < α := (Real.rpow_pos_of_pos zero_lt_two _).trans_le hα_lb
      have hy_ge : M_thr ≤ (n : ℝ) ^ ((1 : ℝ) / 1000) := hN_spec hn_lt
      have hy1000 : 1000 ≤ (n : ℝ) ^ ((1 : ℝ) / 1000) := (le_max_left _ _).trans hy_ge
      let β : ℝ := subgBeta α n
      have hβ_pos : 0 < β := subgBeta_pos hα_pos (by omega)
      have hβ_lt1 : β < 1 := by
        dsimp [β]; rw [subgBeta_def, div_lt_one hn_pos]
        linarith [(by exact_mod_cast hn2 : (2 : ℝ) ≤ (n : ℝ))]
      have hβ_lb : (2 : ℝ) ^ (-(n : ℝ) ^ ((2 : ℝ) / 1000)) ≤ β :=
        main_subg_beta_lb hn2 hα_lb hy1000
      let f : ℝ := subgF hgood.one_le β
      have hf_pos : 0 < f := subgF_pos hgood.one_le hβ_pos
      let K : ℝ := max ‖M‖ (2 * Cop * Real.sqrt (n : ℝ))
      have hM_le_K : ‖M‖ ≤ K := le_max_left _ _
      have hK_ge : 2 * Cop * Real.sqrt (n : ℝ) ≤ K := le_max_right _ _
      have hK_le : K ≤ 2 * Cop * (‖M‖ + Real.sqrt (n : ℝ)) := by
        have h1 : ‖M‖ ≤ 2 * Cop * (‖M‖ + Real.sqrt (n : ℝ)) := by
          have : ‖M‖ ≤ ‖M‖ + Real.sqrt (n : ℝ) := le_add_of_nonneg_right (Real.sqrt_nonneg _)
          have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 2 * Cop by linarith)
            (add_nonneg (norm_nonneg M) (Real.sqrt_nonneg (n : ℝ)))
          linarith
        have h2 : 2 * Cop * Real.sqrt (n : ℝ) ≤ 2 * Cop * (‖M‖ + Real.sqrt (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg M)) (by linarith)
        exact max_le h1 h2
      have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by simpa using Real.sqrt_le_sqrt hn_ge1
      have hKf : 1 ≤ 2 * K * f⁻¹ := by
        have hK2 : 2 ≤ K := (show 2 ≤ 2 * Cop * Real.sqrt (n : ℝ) by
          have := mul_le_mul hCop1 hsqrt1 zero_le_one (by linarith); linarith).trans hK_ge
        have hf1 : 1 ≤ f⁻¹ := (one_le_inv₀ hf_pos).mpr (subgF_lt_one hgood.one_le hβ_lt1.le).le
        have := mul_le_mul (show 1 ≤ 2 * K by linarith) hf1 zero_le_one (by linarith)
        linarith
      let η' : ℝ := max η ((2 : ℝ) ^ (-(n : ℝ) ^ ((1 : ℝ) / 100)))
      have hη_le_η' : η ≤ η' := le_max_left _ _
      have hη'_lb : (2 : ℝ) ^ (-(n : ℝ) ^ ((1 : ℝ) / 100)) ≤ η' := le_max_right _ _
      have hη'_pos : 0 < η' := (Real.rpow_pos_of_pos zero_lt_two _).trans_le hη'_lb
      have hKf_ub : 2 * K * f⁻¹ ≤ 400 * Cop * Cd * (‖M‖ + Real.sqrt (n : ℝ)) * α⁻¹ * (n : ℝ) := by
        have hf_inv : f⁻¹ = 100 * Cd * (n : ℝ) * α⁻¹ := by
          dsimp [f, β, Cd]; rw [subgF_def, subgBeta_def]
          field_simp [hα_pos.ne', hn_pos.ne', (zero_lt_one.trans_le hCd1).ne']
        rw [hf_inv]
        calc 2 * K * (100 * Cd * (n : ℝ) * α⁻¹)
            ≤ 2 * (2 * Cop * (‖M‖ + Real.sqrt (n : ℝ))) * (100 * Cd * (n : ℝ) * α⁻¹) := by gcongr
          _ = 400 * Cop * Cd * (‖M‖ + Real.sqrt (n : ℝ)) * α⁻¹ * (n : ℝ) := by ring
      have hrad_η' : 4 * η' * Real.sqrt (n : ℝ) * (2 * K * f⁻¹) ^ (subgJ β n + 1) ≤ c₀ := by
        rcases le_total η ((2 : ℝ) ^ (-(n : ℝ) ^ ((1 : ℝ) / 100))) with hle | hge
        · rw [show η' = (2 : ℝ) ^ (-(n : ℝ) ^ ((1 : ℝ) / 100)) from max_eq_right hle]
          exact main_subg_rad_floor hn2 hCop1 hCd1 hc₀_pos hβ_pos hβ_lt1
            (norm_nonneg M) hM_ub hα_lb hβ_lb hKf hKf_ub hy1000
            (((le_max_left _ _).trans (le_max_right _ _)).trans hy_ge)
            (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hy_ge)
        · rw [show η' = η from max_eq_left hge]
          exact main_subg_rad_upper hn2 hC_ge2 hC_ge_Kf hC_ge_c0 hc₀_pos (norm_nonneg M) hα_pos
            hα_big hKf hKf_ub (hη_ub hn2 hα_big)
      have hsub_pr : {ω | (M + N ω).minSingularValue ≤ η} ⊆
          {ω | ∃ v ∈ poorSubg n μ β η', ‖WithLp.toLp 2 ((M + N ω) *ᵥ v)‖ ≤ η'} ∪
            {ω | ∃ v ∈ richSubg n μ β η', ‖WithLp.toLp 2 ((M + N ω) *ᵥ v)‖ ≤ η'} := by
        intro ω hω
        obtain ⟨v, hv1, hv_norm⟩ :=
          (minSingularValue_le_iff_exists_unit (M + N ω)).mp (le_trans hω hη_le_η')
        by_cases hpoor : lawLevyConc v μ (2 * η' * Real.sqrt (n : ℝ)) ≤ β
        · exact Or.inl ⟨v, mem_poorSubg.mpr ⟨hv1, hpoor⟩, hv_norm⟩
        · exact Or.inr ⟨v, mem_richSubg.mpr ⟨hv1, lt_of_not_ge hpoor⟩, hv_norm⟩
      have hpoor_le : P.real {ω | ∃ v ∈ poorSubg n μ β η',
            ‖WithLp.toLp 2 ((M + N ω) *ᵥ v)‖ ≤ η'} ≤ α := by
        have h1 := eliminate_poor_subgaussian M hN hη'_pos hβ_pos.le
        have h2 : (n : ℝ) * β = α := by dsimp [β]; rw [subgBeta_def]; field_simp [hn_pos.ne']
        rwa [h2] at h1
      have hrich_le : P.real {ω | ∃ v ∈ richSubg n μ β η',
            ‖WithLp.toLp 2 ((M + N ω) *ᵥ v)‖ ≤ η'} ≤ C_rich * Real.exp (-c_rich * (n : ℝ)) :=
        hrich n M hN hn2 hη'_lb hβ_lb hβ_lt1 hKf hK_ge hM_le_K hrad_η'
      have hrich_le_α : C_rich * Real.exp (-c_rich * (n : ℝ)) ≤ α := by
        have hdec := exp_const_decay_le hn1 (zero_lt_one.trans_le hC_rich1) hc_rich_pos
          (a := (1 : ℝ) / 1000) (b := 1) (by norm_num) (by norm_num)
          (((le_max_left _ _).trans ((le_max_right _ _).trans
            ((le_max_right _ _).trans (le_max_right _ _)))).trans hy_ge)
          (((le_max_right _ _).trans ((le_max_right _ _).trans
            ((le_max_right _ _).trans (le_max_right _ _)))).trans hy_ge)
        rw [Real.rpow_one] at hdec
        exact hdec.trans hα_lb
      calc P.real {ω | (M + N ω).minSingularValue ≤ η}
          ≤ P.real {ω | ∃ v ∈ poorSubg n μ β η', ‖WithLp.toLp 2 ((M + N ω) *ᵥ v)‖ ≤ η'} +
              P.real {ω | ∃ v ∈ richSubg n μ β η', ‖WithLp.toLp 2 ((M + N ω) *ᵥ v)‖ ≤ η'} :=
            (measureReal_mono hsub_pr (measure_ne_top P _)).trans (measureReal_union_le _ _)
        _ ≤ α + α := add_le_add hpoor_le (hrich_le.trans hrich_le_α)
        _ ≤ C_thm * α := by
            have := mul_le_mul_of_nonneg_right hC_ge2 hα_pos.le; linarith

/-- **Subgaussian smoothed-analysis invertibility theorem (full `α` range).**
For every centered unit-variance `C_subg`-subgaussian complex law `μ`, there exists `C_thm ≥ 1`
depending only on `μ` and `C_subg` such that for every `n : ℕ`, deterministic `M` with
`‖M‖ ≤ 2 ^ (n^{1/1000})`, i.i.d. `N` with entry law `μ`, `α ≥ 2 ^ (-n^{1/1000})`, and
`η ≤ (C_thm * (‖M‖ + √n) * α⁻¹ * n^2) ^ (-300 * (1 + log(α⁻¹) / log n))`,
we have `P(s_n(M + N) ≤ η) ≤ C_thm * α`. -/
theorem main_subgaussian {μ : Measure ℂ} {C_subg : ℝ}
    (hμ : IsCenteredUnitVarComplexLaw μ) (hsub : IsSubgaussianComplexLaw μ C_subg) :
    ∃ C_thm : ℝ, 1 ≤ C_thm ∧
      ∀ (n : ℕ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        (M : Matrix (Fin n) (Fin n) ℂ) {N : Ω → Matrix (Fin n) (Fin n) ℂ},
        IsIIDComplexMatrix N μ P →
        ∀ {α η : ℝ},
          ‖M‖ ≤ (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 1000)) →
          (2 : ℝ) ^ (-(n : ℝ) ^ ((1 : ℝ) / 1000)) ≤ α →
          η ≤ (C_thm * (‖M‖ + Real.sqrt (n : ℝ)) * α⁻¹ * (n : ℝ) ^ 2) ^
            (-300 * (1 + Real.log α⁻¹ / Real.log (n : ℝ))) →
          P.real {ω | (M + N ω).minSingularValue ≤ η} ≤ C_thm * α := by
  obtain ⟨C_thm, hC1, hcore⟩ := main_subgaussian_core hμ hsub
  refine ⟨C_thm, hC1,
    fun n Ω _ P _ M N hN {α η} hM hα hη ↦ hcore n M hN hM hα fun hn2 hα_lt ↦ ?_⟩
  have hα_pos : 0 < α := (Real.rpow_pos_of_pos zero_lt_two _).trans_le hα
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlogα_nn : 0 ≤ Real.log α⁻¹ := Real.log_nonneg ((one_le_inv₀ hα_pos).mpr (by linarith))
  have hB1 := one_le_main_base hn2 hC1 (norm_nonneg M) hα_pos (by linarith)
  have hexp : -300 * (1 + Real.log α⁻¹ / Real.log (n : ℝ)) ≤
      -(100 * (Real.log α⁻¹ / Real.log (n : ℝ)) + 102) := by
    have : 0 ≤ Real.log α⁻¹ / Real.log (n : ℝ) := div_nonneg hlogα_nn hlogn_pos.le
    linarith
  exact hη.trans (Real.rpow_le_rpow_of_exponent_le hB1 hexp)

/-- **Subgaussian smoothed-analysis invertibility theorem (literal exponent for `α ≤ n⁻¹`).**
Under the additional condition `α ≤ (n : ℝ)⁻¹`, the conclusion holds with the literal exponent
`-300 * Real.log α⁻¹ / Real.log n`. -/
theorem main_subgaussian_of_le_inv_sq {μ : Measure ℂ} {C_subg : ℝ}
    (hμ : IsCenteredUnitVarComplexLaw μ) (hsub : IsSubgaussianComplexLaw μ C_subg) :
    ∃ C_thm : ℝ, 1 ≤ C_thm ∧
      ∀ (n : ℕ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        (M : Matrix (Fin n) (Fin n) ℂ) {N : Ω → Matrix (Fin n) (Fin n) ℂ},
        IsIIDComplexMatrix N μ P →
        ∀ {α η : ℝ},
          ‖M‖ ≤ (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 1000)) →
          (2 : ℝ) ^ (-(n : ℝ) ^ ((1 : ℝ) / 1000)) ≤ α →
          α ≤ (n : ℝ)⁻¹ →
          η ≤ (C_thm * (‖M‖ + Real.sqrt (n : ℝ)) * α⁻¹ * (n : ℝ) ^ 2) ^
            (-300 * Real.log α⁻¹ / Real.log (n : ℝ)) →
          P.real {ω | (M + N ω).minSingularValue ≤ η} ≤ C_thm * α := by
  obtain ⟨C_thm, hC1, hcore⟩ := main_subgaussian_core hμ hsub
  refine ⟨C_thm, hC1,
    fun n Ω _ P _ M N hN {α η} hM hα hα_le hη ↦ hcore n M hN hM hα fun hn2 hα_lt ↦ ?_⟩
  have hα_pos : 0 < α := (Real.rpow_pos_of_pos zero_lt_two _).trans_le hα
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hratio_ge1 : 1 ≤ Real.log α⁻¹ / Real.log (n : ℝ) := by
    rw [one_le_div hlogn_pos]
    have hinv : (n : ℝ) ≤ α⁻¹ := by
      have := inv_anti₀ hα_pos hα_le; rwa [inv_inv] at this
    exact Real.log_le_log hn_pos hinv
  have hB1 := one_le_main_base hn2 hC1 (norm_nonneg M) hα_pos (by linarith)
  have hexp : -300 * Real.log α⁻¹ / Real.log (n : ℝ) ≤
      -(100 * (Real.log α⁻¹ / Real.log (n : ℝ)) + 102) := by
    rw [mul_div_assoc]; linarith
  exact hη.trans (Real.rpow_le_rpow_of_exponent_le hB1 hexp)

end MainSubgaussianTheorem

end Papers.arxiv_1908_11255

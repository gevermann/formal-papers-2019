module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vishesh Jain, "Quantitative invertibility of random matrices: a combinatorial perspective",
arXiv:1908.11255v3 (2021-09-03), https://arxiv.org/abs/1908.11255, published in Discrete Analysis
2021:10 (doi:10.19086/da.27994, published 2021-09-06). Original paper copyright (c) 2019-2021
Vishesh Jain, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_1908_11255.SmoothedDefs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Bounds
import Papers.arxiv_1908_11255.AntiConcentration
import Papers.arxiv_1908_11255.SphereNets
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Eliminating Poor Vectors in the Heavy-Tailed Smoothed-Analysis Regime

Compressible-transpose invertibility via volumetric sparse nets and single-vector invertibility,
together with poor-vector elimination in the heavy-tailed smoothed-analysis regime via row
regularization and row-exposure conditioning, for Vishesh Jain, *Quantitative invertibility of
random matrices: a combinatorial perspective* (`arXiv:1908.11255v3`), under standard Lean axioms.

## Main declarations

* `compressibleTransposeEvent`: the event `𝒞_{ε, β}` that there exists a
  `(2 * n^(1 - ε), S⁻¹)`-compressible complex unit vector `v` with `‖(M + N ω)ᵀ *ᵥ v‖₂ ≤ η`.
* `invertibility_compressible`: compressible-transpose tail bound
  `P.real (compressibleTransposeEvent M N smoothedEps (smoothedScale M β) η) ≤ β + C exp(-c n)`
  for `‖M‖ ≤ 2^(n^(1/1000))`, `2^(-n^(1/1000)) ≤ α ≤ 1`, and `η ≤ 1` (`Lemma 4.12`).
* `eliminate_poor`: heavy-tailed poor-vector elimination bound
  `P.real {ω | ∃ v ∈ poorHeavy n μ ε S β η, ‖(M + N ω) *ᵥ v‖₂ ≤ η} ≤ 2 n β + C exp(-c n^(2/3))`
  (`Proposition 4.7`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:1908.11255v3`), Section 4.4:
- Lemma 4.12: `compressibleTransposeEvent`,
  `invertibility_compressible`.
- Proposition 4.7: `eliminate_poor`.

-/

public section
noncomputable section

open Finset Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_1908_11255

open ProbabilityTheory

/-! ### 1. Compressible-transpose event `𝒞_{ε, β}` -/

section CompressibleEvent

/-- The compressible-transpose event: there exists a `(2 * n^(1 - ε), S⁻¹)`-compressible complex
unit vector `v` satisfying `‖(M + N ω)ᵀ *ᵥ v‖₂ ≤ η`. -/
def compressibleTransposeEvent {Ω : Type*} {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℂ) (N : Ω → Matrix (Fin n) (Fin n) ℂ)
    (ε S η : ℝ) : Set Ω :=
  {ω | ∃ v ∈ complexCompressibleVectors n (2 * (n : ℝ) ^ (1 - ε)) S⁻¹,
    ‖WithLp.toLp 2 ((M + N ω)ᵀ *ᵥ v)‖ ≤ η}

/-- Definitional expansion of `compressibleTransposeEvent`. -/
theorem compressibleTransposeEvent_def {Ω : Type*} {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℂ) (N : Ω → Matrix (Fin n) (Fin n) ℂ)
    (ε S η : ℝ) :
    compressibleTransposeEvent M N ε S η =
      {ω | ∃ v ∈ complexCompressibleVectors n (2 * (n : ℝ) ^ (1 - ε)) S⁻¹,
        ‖WithLp.toLp 2 ((M + N ω)ᵀ *ᵥ v)‖ ≤ η} := by
  rfl

@[simp, grind =]
theorem mem_compressibleTransposeEvent {Ω : Type*} {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℂ} {N : Ω → Matrix (Fin n) (Fin n) ℂ}
    {ε S η : ℝ} {ω : Ω} :
    ω ∈ compressibleTransposeEvent M N ε S η ↔
      ∃ v ∈ complexCompressibleVectors n (2 * (n : ℝ) ^ (1 - ε)) S⁻¹,
        ‖WithLp.toLp 2 ((M + N ω)ᵀ *ᵥ v)‖ ≤ η :=
  Iff.rfl

end CompressibleEvent

/-! ### 2. Compressible-transpose invertibility (Lemma 4.12) -/

section InvertibilityCompressible

private lemma norm_mulVec_le_l2_opNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) :
    ‖WithLp.toLp 2 (A *ᵥ x)‖ ≤ ‖A‖ * ‖WithLp.toLp 2 x‖ := by
  change ‖A.toEuclideanLin (WithLp.toLp 2 x)‖ ≤
    ‖A.toEuclideanLin.toContinuousLinearMap‖ * ‖WithLp.toLp 2 x‖
  exact (A.toEuclideanLin.toContinuousLinearMap).le_opNorm (WithLp.toLp 2 x)

private lemma nat_choose_le_pow (n s : ℕ) : (Nat.choose n s : ℝ) ≤ (n : ℝ) ^ s := by
  have hnat : n.choose s ≤ n ^ s := by
    calc n.choose s ≤ s.factorial * n.choose s :=
          Nat.le_mul_of_pos_left _ (Nat.factorial_pos s)
      _ = n.descFactorial s := (Nat.descFactorial_eq_factorial_mul_choose n s).symm
      _ ≤ n ^ s := Nat.descFactorial_le_pow n s
  exact_mod_cast hnat

private lemma log_natCast_le_rpow {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n : ℝ) ≤ 1000 * (n : ℝ) ^ ((1 : ℝ) / 1000) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hrpow_pos : 0 < (n : ℝ) ^ ((1 : ℝ) / 1000) := Real.rpow_pos_of_pos hn_pos _
  have hlog := Real.log_le_sub_one_of_pos hrpow_pos
  rw [Real.log_rpow hn_pos] at hlog
  linarith

private lemma smoothedScale_ge_natCast {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    (n : ℝ) ≤ smoothedScale M β := by
  rw [smoothedScale_def]
  have hinv : 1 ≤ β⁻¹ := (one_le_inv₀ hβ0).mpr hβ1
  have hrpow : 1 ≤ β ^ (-(1 : ℝ) / 2) := by
    have heq : β ^ (-(1 : ℝ) / 2) = (β⁻¹) ^ ((1 : ℝ) / 2) := by
      rw [Real.inv_rpow hβ0.le, ← Real.rpow_neg hβ0.le]
      congr 1; ring
    rw [heq]
    exact Real.one_le_rpow hinv (by norm_num)
  have hnorm : 0 ≤ ‖M‖ := norm_nonneg M
  have hmul : (n : ℝ) ≤ β ^ (-(1 : ℝ) / 2) * (n : ℝ) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  linarith

private lemma smoothedScale_le_bound {n : ℕ} (hn : 1 ≤ n)
    {M : Matrix (Fin n) (Fin n) ℂ} (hM : ‖M‖ ≤ (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 1000)))
    {α : ℝ} (hα_lo : (2 : ℝ) ^ (-(n : ℝ) ^ ((1 : ℝ) / 1000)) ≤ α) (hα_hi : α ≤ 1) :
    1 + 4 * smoothedScale M (smoothedBeta α n) ≤
      17 * (n : ℝ) ^ 2 * (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 1000)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hexp_pos : 0 < (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 1000)) :=
    Real.rpow_pos_of_pos zero_lt_two _
  have hexp_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 1000)) :=
    Real.one_le_rpow one_le_two (Real.rpow_nonneg hn_pos.le _)
  have hα_pos : 0 < α := (Real.rpow_pos_of_pos zero_lt_two _).trans_le hα_lo
  set β := smoothedBeta α n
  have hβ0 : 0 < β := smoothedBeta_pos hα_pos n
  have hβ1 : β ≤ 1 := (smoothedBeta_le_self hα_pos.le n).trans hα_hi
  have hβ_inv_ge1 : 1 ≤ β⁻¹ := (one_le_inv₀ hβ0).mpr hβ1
  have hβ_rpow_le : β ^ (-(1 : ℝ) / 2) ≤ β⁻¹ := by
    have heq : β ^ (-(1 : ℝ) / 2) = (β⁻¹) ^ ((1 : ℝ) / 2) := by
      rw [Real.inv_rpow hβ0.le, ← Real.rpow_neg hβ0.le]
      congr 1; ring
    rw [heq]
    exact (Real.rpow_le_rpow_of_exponent_le hβ_inv_ge1 (by norm_num : (1 : ℝ) / 2 ≤ 1)).trans_eq
      (Real.rpow_one _)
  have hα_inv_le : α⁻¹ ≤ (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 1000)) := by
    have hneg : ((2 : ℝ) ^ (-(n : ℝ) ^ ((1 : ℝ) / 1000)))⁻¹ =
        (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 1000)) := by
      rw [Real.rpow_neg zero_le_two, inv_inv]
    exact (inv_anti₀ (Real.rpow_pos_of_pos zero_lt_two _) hα_lo).trans_eq hneg
  have hβ_inv_le : β⁻¹ ≤ 3 * (n : ℝ) * (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 1000)) := by
    have hdef : β⁻¹ = (2 * (n : ℝ) + 1) * α⁻¹ := by
      rw [show β = α / (2 * (n : ℝ) + 1) from smoothedBeta_def α n, inv_div, div_eq_mul_inv]
    rw [hdef]
    calc (2 * (n : ℝ) + 1) * α⁻¹
        ≤ (3 * (n : ℝ)) * (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 1000)) :=
          mul_le_mul (by linarith) hα_inv_le (inv_nonneg.mpr hα_pos.le) (by positivity)
      _ = 3 * (n : ℝ) * (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 1000)) := rfl
  have hS_le : smoothedScale M β ≤
      (1 + 3 * (n : ℝ) ^ 2) * (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 1000)) := by
    rw [smoothedScale_def]
    have hterm : β ^ (-(1 : ℝ) / 2) * (n : ℝ) ≤
        3 * (n : ℝ) ^ 2 * (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 1000)) := by
      calc β ^ (-(1 : ℝ) / 2) * (n : ℝ)
          ≤ β⁻¹ * (n : ℝ) := mul_le_mul_of_nonneg_right hβ_rpow_le hn_pos.le
        _ ≤ (3 * (n : ℝ) * (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 1000))) * (n : ℝ) :=
            mul_le_mul_of_nonneg_right hβ_inv_le hn_pos.le
        _ = 3 * (n : ℝ) ^ 2 * (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 1000)) := by ring
    linarith
  have hnsq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  nlinarith

private lemma net_card_le_exp {c : ℝ} (hc : 0 < c) {n : ℕ}
    (hn_big : (max 1 (10080 / c)) ^ 50 ≤ (n : ℝ))
    {M : Matrix (Fin n) (Fin n) ℂ} (hM : ‖M‖ ≤ (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 1000)))
    {α : ℝ} (hα_lo : (2 : ℝ) ^ (-(n : ℝ) ^ ((1 : ℝ) / 1000)) ≤ α) (hα_hi : α ≤ 1) :
    let s := Nat.floor (2 * (n : ℝ) ^ (1 - smoothedEps))
    let S := smoothedScale M (smoothedBeta α n)
    (Nat.choose n s : ℝ) * (1 + 4 / S⁻¹) ^ (2 * s) ≤ Real.exp (c * (n : ℝ)) := by
  intro s S
  have h1_le_n : (1 : ℝ) ≤ (n : ℝ) := by
    have hpow1 : (1 : ℝ) ≤ (max 1 (10080 / c)) ^ 50 := one_le_pow₀ (le_max_left _ _)
    exact hpow1.trans hn_big
  have hn : 1 ≤ n := Nat.one_le_cast.mp h1_le_n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hα_pos : 0 < α := (Real.rpow_pos_of_pos zero_lt_two _).trans_le hα_lo
  have hβ0 : 0 < smoothedBeta α n := smoothedBeta_pos hα_pos n
  have hβ1 : smoothedBeta α n ≤ 1 := (smoothedBeta_le_self hα_pos.le n).trans hα_hi
  have hS_ge : (1 : ℝ) ≤ S := h1_le_n.trans (smoothedScale_ge_natCast M hβ0 hβ1)
  have hS_pos : 0 < S := zero_lt_one.trans_le hS_ge
  have h4S_pos : 0 < 1 + 4 * S := by positivity
  have hdiv_eq : 1 + 4 / S⁻¹ = 1 + 4 * S := by rw [div_inv_eq_mul]
  rw [hdiv_eq]
  have hstep1 : (Nat.choose n s : ℝ) * (1 + 4 * S) ^ (2 * s) ≤
      (n : ℝ) ^ s * (1 + 4 * S) ^ (2 * s) :=
    mul_le_mul_of_nonneg_right (nat_choose_le_pow n s) (pow_nonneg h4S_pos.le _)
  refine hstep1.trans ?_
  have hprod_pos : 0 < (n : ℝ) ^ s * (1 + 4 * S) ^ (2 * s) := by positivity
  rw [← Real.log_le_iff_le_exp hprod_pos, Real.log_mul (pow_pos hn_pos _).ne'
    (pow_pos h4S_pos _).ne', Real.log_pow, Real.log_pow]
  have hrpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 1000) :=
    Real.one_le_rpow h1_le_n (by norm_num)
  have hlog_n : Real.log (n : ℝ) ≤ 1000 * (n : ℝ) ^ ((1 : ℝ) / 1000) :=
    log_natCast_le_rpow hn
  have hlog_4S : Real.log (1 + 4 * S) ≤ 2020 * (n : ℝ) ^ ((1 : ℝ) / 1000) := by
    have hS_ub := smoothedScale_le_bound hn hM hα_lo hα_hi
    have hlog_ub : Real.log (1 + 4 * S) ≤
        Real.log (17 * (n : ℝ) ^ 2 * (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 1000))) :=
      Real.log_le_log h4S_pos hS_ub
    have h17n_pos : (0 : ℝ) < 17 * (n : ℝ) ^ 2 := by positivity
    have h2pow_pos : 0 < (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 1000)) :=
      Real.rpow_pos_of_pos zero_lt_two _
    rw [Real.log_mul h17n_pos.ne' h2pow_pos.ne',
      Real.log_mul (by norm_num) (pow_pos hn_pos 2).ne',
      Real.log_pow, Real.log_rpow zero_lt_two] at hlog_ub
    have hlog17 : Real.log 17 ≤ 17 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 17)]
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
    push_cast at hlog_ub
    have hlog17' : Real.log 17 ≤ 17 * (n : ℝ) ^ ((1 : ℝ) / 1000) := by nlinarith
    have hlog2' : (n : ℝ) ^ ((1 : ℝ) / 1000) * Real.log 2 ≤
        (n : ℝ) ^ ((1 : ℝ) / 1000) := by nlinarith
    linarith
  have hs_le : (s : ℝ) ≤ 2 * (n : ℝ) ^ (1 - smoothedEps) :=
    Nat.floor_le (by positivity)
  have hsum_log : (s : ℝ) * Real.log (n : ℝ) + ((2 * s : ℕ) : ℝ) * Real.log (1 + 4 * S) ≤
      10080 * (n : ℝ) ^ ((976 : ℝ) / 1000) := by
    have h1 : (s : ℝ) * Real.log (n : ℝ) ≤ (s : ℝ) * (1000 * (n : ℝ) ^ ((1 : ℝ) / 1000)) :=
      mul_le_mul_of_nonneg_left hlog_n (Nat.cast_nonneg s)
    have h2 : ((2 * s : ℕ) : ℝ) * Real.log (1 + 4 * S) ≤
        2 * (s : ℝ) * (2020 * (n : ℝ) ^ ((1 : ℝ) / 1000)) := by
      push_cast
      exact mul_le_mul_of_nonneg_left hlog_4S (by positivity)
    have h3 : (s : ℝ) * (1000 * (n : ℝ) ^ ((1 : ℝ) / 1000)) +
        2 * (s : ℝ) * (2020 * (n : ℝ) ^ ((1 : ℝ) / 1000)) =
        5040 * (s : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 1000) := by ring
    have h4 : 5040 * (s : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 1000) ≤
        5040 * (2 * (n : ℝ) ^ (1 - smoothedEps)) * (n : ℝ) ^ ((1 : ℝ) / 1000) := by
      have hr_nn : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 1000) := Real.rpow_nonneg hn_pos.le _
      nlinarith
    have h5 : 5040 * (2 * (n : ℝ) ^ (1 - smoothedEps)) * (n : ℝ) ^ ((1 : ℝ) / 1000) =
        10080 * (n : ℝ) ^ ((976 : ℝ) / 1000) := by
      rw [mul_assoc, mul_assoc, ← Real.rpow_add hn_pos, smoothedEps_def]
      ring_nf
    linarith
  refine hsum_log.trans ?_
  have hM_ge1 : (1 : ℝ) ≤ max 1 (10080 / c) := le_max_left _ _
  have hM_ge : 10080 / c ≤ max 1 (10080 / c) := le_max_right _ _
  have hrpow_lb : 10080 / c ≤ (n : ℝ) ^ ((24 : ℝ) / 1000) := by
    have h1 : (max 1 (10080 / c)) ^ ((6 : ℝ) / 5) ≤ (n : ℝ) ^ ((24 : ℝ) / 1000) := by
      have hpow_eq : (max 1 (10080 / c)) ^ ((6 : ℝ) / 5) =
          ((max 1 (10080 / c)) ^ (50 : ℕ)) ^ ((24 : ℝ) / 1000) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 1; norm_num
      rw [hpow_eq]
      exact Real.rpow_le_rpow (by positivity) hn_big (by norm_num)
    have h2 : max 1 (10080 / c) ≤ (max 1 (10080 / c)) ^ ((6 : ℝ) / 5) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hM_ge1 (by norm_num : (1 : ℝ) ≤ 6 / 5)
    exact hM_ge.trans (h2.trans h1)
  have hmul_c : 10080 ≤ c * (n : ℝ) ^ ((24 : ℝ) / 1000) :=
    (div_le_iff₀ hc).mp hrpow_lb |> fun h ↦ by linarith
  calc 10080 * (n : ℝ) ^ ((976 : ℝ) / 1000)
      ≤ (c * (n : ℝ) ^ ((24 : ℝ) / 1000)) * (n : ℝ) ^ ((976 : ℝ) / 1000) :=
        mul_le_mul_of_nonneg_right hmul_c (Real.rpow_nonneg hn_pos.le _)
    _ = c * ((n : ℝ) ^ ((24 : ℝ) / 1000) * (n : ℝ) ^ ((976 : ℝ) / 1000)) := by ring
    _ = c * (n : ℝ) := by
        rw [← Real.rpow_add hn_pos]
        norm_num

private lemma floor_two_rpow_le_self {n : ℕ} (hn : 2 ^ 40 ≤ n) :
    Nat.floor (2 * (n : ℝ) ^ (1 - smoothedEps)) ≤ n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := lt_of_lt_of_le (by positivity) hn
    exact Nat.cast_pos.mpr this
  have h2_le : (2 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 40) := by
    have hcast : ((2 : ℝ) ^ (40 : ℕ)) ≤ (n : ℝ) := by exact_mod_cast hn
    have h1 := Real.rpow_le_rpow (by positivity) hcast (by norm_num : (0 : ℝ) ≤ 1 / 40)
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two] at h1
    simpa using h1
  have hprod : 2 * (n : ℝ) ^ (1 - smoothedEps) ≤ (n : ℝ) := by
    calc 2 * (n : ℝ) ^ (1 - smoothedEps)
        ≤ (n : ℝ) ^ ((1 : ℝ) / 40) * (n : ℝ) ^ (1 - smoothedEps) :=
          mul_le_mul_of_nonneg_right h2_le (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) ^ ((1 : ℝ) / 40 + (1 - smoothedEps)) := (Real.rpow_add hn_pos _ _).symm
      _ = (n : ℝ) := by rw [smoothedEps_def]; norm_num
  exact (Nat.floor_mono hprod).trans_eq (Nat.floor_natCast n)

/-- Compressible-transpose invertibility bound: for any centered unit-variance complex law `μ`,
there exist constants `C ≥ 1` and `c > 0` depending only on `μ` such that for all `n ≥ 1`,
`‖M‖ ≤ 2^(n^(1/1000))`, `2^(-n^(1/1000)) ≤ α ≤ 1`, and `η ≤ 1`, the compressible-transpose event
`𝒞_{ε, β}` has probability at most `β + C * exp(-c * n)`. -/
theorem invertibility_compressible {μ : Measure ℂ} (hμ : IsCenteredUnitVarComplexLaw μ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ), 1 ≤ n →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        (M : Matrix (Fin n) (Fin n) ℂ) (N : Ω → Matrix (Fin n) (Fin n) ℂ),
        IsIIDComplexMatrix N μ P →
        ‖M‖ ≤ (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 1000)) →
        ∀ {α η : ℝ},
          (2 : ℝ) ^ (-(n : ℝ) ^ ((1 : ℝ) / 1000)) ≤ α → α ≤ 1 → η ≤ 1 →
          P.real (compressibleTransposeEvent M N smoothedEps
              (smoothedScale M (smoothedBeta α n)) η) ≤
            smoothedBeta α n + C * Real.exp (-c * (n : ℝ)) := by
  obtain ⟨c₀, hc₀_pos, hc₀_lt1, hsingle⟩ :=
    exists_invertibility_single_vector hμ.hasFiniteNonzeroVar
  let c : ℝ := c₀ / 2
  have hc_pos : 0 < c := half_pos hc₀_pos
  let N₀ : ℕ := max (2 ^ 40)
    (max (Nat.ceil ((4 / c₀) ^ 2)) (Nat.ceil ((max 1 (10080 / c)) ^ 50)))
  let C : ℝ := Real.exp (c * (N₀ : ℝ))
  have hC_ge1 : 1 ≤ C := Real.one_le_exp (by positivity)
  refine ⟨C, hC_ge1, c, hc_pos, ?_⟩
  intro n hn Ω _ P _ M N hN hM α η hα_lo hα_hi hη_le
  have : NeZero n := ⟨by omega⟩
  set β : ℝ := smoothedBeta α n
  set S : ℝ := smoothedScale M β
  set ε : ℝ := smoothedEps
  have hα_pos : 0 < α := (Real.rpow_pos_of_pos zero_lt_two _).trans_le hα_lo
  have hβ_pos : 0 < β := smoothedBeta_pos hα_pos n
  have hβ_le1 : β ≤ 1 := (smoothedBeta_le_self hα_pos.le n).trans hα_hi
  by_cases hn_small : n < N₀
  · have hprob_le1 : P.real (compressibleTransposeEvent M N ε S η) ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    have hexp_ge1 : 1 ≤ C * Real.exp (-c * (n : ℝ)) := by
      dsimp only [C]
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have hn_le : (n : ℝ) ≤ (N₀ : ℝ) := Nat.cast_le.mpr hn_small.le
      nlinarith
    linarith
  · push Not at hn_small
    have hn_pow40 : 2 ^ 40 ≤ n := le_trans (le_max_left _ _) hn_small
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by
      have : 2 ≤ n := le_trans (by norm_num) hn_pow40
      exact_mod_cast this
    have hn_sqrt : 4 ≤ c₀ * Real.sqrt (n : ℝ) := by
      have hceil_le : (4 / c₀) ^ 2 ≤ (n : ℝ) := by
        have h1 : Nat.ceil ((4 / c₀) ^ 2) ≤ n :=
          le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn_small
        exact (Nat.le_ceil _).trans (Nat.cast_le.mpr h1)
      have hsq : 4 / c₀ ≤ Real.sqrt (n : ℝ) := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 4 / c₀)]
        exact Real.sqrt_le_sqrt hceil_le
      exact (div_le_iff₀ hc₀_pos).mp hsq |> fun h ↦ by linarith
    have hn_big : (max 1 (10080 / c)) ^ 50 ≤ (n : ℝ) := by
      have h1 : Nat.ceil ((max 1 (10080 / c)) ^ 50) ≤ n :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn_small
      exact (Nat.le_ceil _).trans (Nat.cast_le.mpr h1)
    have hS_ge2 : (2 : ℝ) ≤ S := hn_ge2.trans (smoothedScale_ge_natCast M hβ_pos hβ_le1)
    have hS_pos : 0 < S := by linarith
    have hS_inv_pos : 0 < S⁻¹ := inv_pos.mpr hS_pos
    have hS_inv_lt1 : S⁻¹ < 1 := (inv_lt_one_iff₀.mpr (Or.inr (by linarith)))
    let s : ℕ := Nat.floor (2 * (n : ℝ) ^ (1 - ε))
    have hs_le_n : s ≤ n := floor_two_rpow_le_self hn_pow40
    obtain ⟨𝒩, h𝒩_unit, h𝒩_cov, h𝒩_card⟩ :=
      exists_net_sparse_unitSphere_complex hs_le_n hS_inv_pos
    have hsplit : compressibleTransposeEvent M N ε S η ⊆
        (compressibleTransposeEvent M N ε S η ∩ opNormBoundEvent N β) ∪
          (opNormBoundEvent N β)ᶜ := fun ω hω ↦ by
      by_cases ho : ω ∈ opNormBoundEvent N β
      · exact Or.inl ⟨hω, ho⟩
      · exact Or.inr ho
    have hcompl_le : P.real (opNormBoundEvent N β)ᶜ ≤ β :=
      measureReal_compl_opNormBoundEvent_le hμ hN hβ_pos hβ_le1
    have hgood_sub : compressibleTransposeEvent M N ε S η ∩ opNormBoundEvent N β ⊆
        ⋃ v'' ∈ 𝒩, {ω | ‖WithLp.toLp 2 ((Mᵀ + (N ω)ᵀ) *ᵥ v'')‖ ≤ c₀ * Real.sqrt (n : ℝ)} := by
      rintro ω ⟨hω_comp, hω_op⟩
      rcases mem_compressibleTransposeEvent.mp hω_comp with ⟨v, hv_comp, hv_le⟩
      obtain ⟨v', hv'_sparse, hv'_unit, hvv'⟩ :=
        exists_unit_sparse_of_mem_complexCompressibleVectors hS_inv_lt1 hv_comp
      have hv'_s : v' ∈ complexSparseVectors n (s : ℝ) := by
        rw [mem_complexSparseVectors] at hv'_sparse ⊢
        exact Nat.cast_le.mpr (Nat.le_floor hv'_sparse)
      obtain ⟨v'', hv''_mem, hv'v''⟩ := h𝒩_cov v' hv'_unit hv'_s
      refine Set.mem_biUnion hv''_mem ?_
      simp only [Set.mem_ofPred_eq]
      have hdiff : ‖WithLp.toLp 2 (v'' - v)‖ ≤ 3 * S⁻¹ := by
        have htri : ‖WithLp.toLp 2 (v - v'')‖ ≤
            ‖WithLp.toLp 2 (v - v')‖ + ‖WithLp.toLp 2 (v' - v'')‖ := by
          have heq : WithLp.toLp 2 (v - v'') =
              WithLp.toLp 2 (v - v') + WithLp.toLp 2 (v' - v'') := by
            ext i; simp
          rw [heq]
          exact norm_add_le _ _
        have hsqrt2 : Real.sqrt 2 ≤ 2 := by
          rw [Real.sqrt_le_left (by norm_num)]
          norm_num
        have hrev : ‖WithLp.toLp 2 (v'' - v)‖ = ‖WithLp.toLp 2 (v - v'')‖ := by
          have heq : WithLp.toLp 2 (v'' - v) = -(WithLp.toLp 2 (v - v'')) := by
            ext i; simp
          rw [heq, norm_neg]
        rw [hrev]
        nlinarith
      have hop_le : ‖(M + N ω)ᵀ‖ ≤ S := by
        rw [l2_opNorm_transpose]
        have hN_op : ‖N ω‖ ≤ β ^ (-(1 : ℝ) / 2) * (n : ℝ) := mem_opNormBoundEvent.mp hω_op
        calc ‖M + N ω‖ ≤ ‖M‖ + ‖N ω‖ := norm_add_le M (N ω)
          _ ≤ ‖M‖ + β ^ (-(1 : ℝ) / 2) * (n : ℝ) := by linarith
          _ = S := (smoothedScale_def M β).symm
      have hmul_tri : ‖WithLp.toLp 2 ((Mᵀ + (N ω)ᵀ) *ᵥ v'')‖ ≤
          ‖WithLp.toLp 2 ((M + N ω)ᵀ *ᵥ v)‖ + ‖WithLp.toLp 2 ((M + N ω)ᵀ *ᵥ (v'' - v))‖ := by
        have heq : WithLp.toLp 2 ((Mᵀ + (N ω)ᵀ) *ᵥ v'') =
            WithLp.toLp 2 ((M + N ω)ᵀ *ᵥ v) + WithLp.toLp 2 ((M + N ω)ᵀ *ᵥ (v'' - v)) := by
          rw [← Matrix.transpose_add]
          ext i
          simp [Matrix.mulVec_sub]
        rw [heq]
        exact norm_add_le _ _
      have herr : ‖WithLp.toLp 2 ((M + N ω)ᵀ *ᵥ (v'' - v))‖ ≤ 3 := by
        calc ‖WithLp.toLp 2 ((M + N ω)ᵀ *ᵥ (v'' - v))‖
            ≤ ‖(M + N ω)ᵀ‖ * ‖WithLp.toLp 2 (v'' - v)‖ :=
              norm_mulVec_le_l2_opNorm (M + N ω)ᵀ (v'' - v)
          _ ≤ S * (3 * S⁻¹) :=
              mul_le_mul hop_le hdiff (norm_nonneg _) hS_pos.le
          _ = 3 := by field_simp [hS_pos.ne']
      linarith
    have hgood_le : P.real (compressibleTransposeEvent M N ε S η ∩ opNormBoundEvent N β) ≤
        C * Real.exp (-c * (n : ℝ)) := by
      have hunion : P.real (compressibleTransposeEvent M N ε S η ∩ opNormBoundEvent N β) ≤
          ∑ v'' ∈ 𝒩, P.real {ω | ‖WithLp.toLp 2 ((Mᵀ + (N ω)ᵀ) *ᵥ v'')‖ ≤
            c₀ * Real.sqrt (n : ℝ)} :=
        (measureReal_mono hgood_sub (measure_ne_top P _)).trans (measureReal_biUnion_finset_le 𝒩 _)
      have hterm : ∀ v'' ∈ 𝒩,
          P.real {ω | ‖WithLp.toLp 2 ((Mᵀ + (N ω)ᵀ) *ᵥ v'')‖ ≤ c₀ * Real.sqrt (n : ℝ)} ≤
            (1 - c₀) ^ n := fun v'' hv'' ↦
        hsingle n Mᵀ (fun ω ↦ (N ω)ᵀ) hN.transpose v'' (h𝒩_unit v'' hv'').1
      have hsum_le :
          P.real (compressibleTransposeEvent M N ε S η ∩ opNormBoundEvent N β) ≤
            (𝒩.card : ℝ) * (1 - c₀) ^ n := by
        calc P.real (compressibleTransposeEvent M N ε S η ∩ opNormBoundEvent N β)
            ≤ ∑ _v'' ∈ 𝒩, (1 - c₀) ^ n := hunion.trans (Finset.sum_le_sum hterm)
          _ = (𝒩.card : ℝ) * (1 - c₀) ^ n := by simp [nsmul_eq_mul]
      have hcard_exp : (𝒩.card : ℝ) ≤ Real.exp (c * (n : ℝ)) :=
        h𝒩_card.trans (net_card_le_exp hc_pos hn_big hM hα_lo hα_hi)
      have hpow_exp : (1 - c₀) ^ n ≤ Real.exp (-2 * c * (n : ℝ)) := by
        have h1 : 1 - c₀ ≤ Real.exp (-c₀) := by linarith [Real.add_one_le_exp (-c₀)]
        have h2 : (1 - c₀) ^ n ≤ (Real.exp (-c₀)) ^ n :=
          pow_le_pow_left₀ (by linarith) h1 n
        rw [← Real.exp_nat_mul] at h2
        have harg : (n : ℝ) * (-c₀) = -2 * c * (n : ℝ) := by dsimp only [c]; ring
        rwa [harg] at h2
      have hprod_exp : (𝒩.card : ℝ) * (1 - c₀) ^ n ≤ Real.exp (-c * (n : ℝ)) := by
        calc (𝒩.card : ℝ) * (1 - c₀) ^ n
            ≤ Real.exp (c * (n : ℝ)) * Real.exp (-2 * c * (n : ℝ)) :=
              mul_le_mul hcard_exp hpow_exp (pow_nonneg (by linarith) n) (Real.exp_pos _).le
          _ = Real.exp (c * (n : ℝ) + -2 * c * (n : ℝ)) := (Real.exp_add _ _).symm
          _ = Real.exp (-c * (n : ℝ)) := by congr 1; ring
      calc P.real (compressibleTransposeEvent M N ε S η ∩ opNormBoundEvent N β)
          ≤ Real.exp (-c * (n : ℝ)) := hsum_le.trans hprod_exp
        _ ≤ C * Real.exp (-c * (n : ℝ)) :=
            le_mul_of_one_le_left (Real.exp_pos _).le hC_ge1
    calc P.real (compressibleTransposeEvent M N ε S η)
        ≤ P.real ((compressibleTransposeEvent M N ε S η ∩ opNormBoundEvent N β) ∪
            (opNormBoundEvent N β)ᶜ) := measureReal_mono hsplit
      _ ≤ P.real (compressibleTransposeEvent M N ε S η ∩ opNormBoundEvent N β) +
            P.real (opNormBoundEvent N β)ᶜ := measureReal_union_le _ _
      _ ≤ C * Real.exp (-c * (n : ℝ)) + β := add_le_add hgood_le hcompl_le
      _ = β + C * Real.exp (-c * (n : ℝ)) := add_comm _ _

end InvertibilityCompressible

/-! ### 3. Heavy-tailed poor-vector elimination (Proposition 4.7) -/

section EliminatePoor

/-- Heavy-tailed poor-vector elimination bound: for any centered unit-variance complex law `μ`,
there exist constants `C ≥ 1` and `c > 0` depending only on `μ` such that for all `n ≥ 1`,
`‖M‖ ≤ 2^(n^(1/1000))`, `2^(-n^(1/1000)) ≤ α ≤ 1`, and `0 < η ≤ 1`, letting
`β := smoothedBeta α n`, `S := smoothedScale M β`, and `ε := smoothedEps`,
`P.real {ω | ∃ v ∈ poorHeavy n μ ε S β η, ‖(M + N ω) *ᵥ v‖₂ ≤ η} ≤ 2 n β + C exp(-c n^(2/3))`. -/
theorem eliminate_poor {μ : Measure ℂ} (hμ : IsCenteredUnitVarComplexLaw μ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ), 1 ≤ n →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        (M : Matrix (Fin n) (Fin n) ℂ) (N : Ω → Matrix (Fin n) (Fin n) ℂ),
        IsIIDComplexMatrix N μ P →
        ‖M‖ ≤ (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 1000)) →
        ∀ {α η : ℝ},
          (2 : ℝ) ^ (-(n : ℝ) ^ ((1 : ℝ) / 1000)) ≤ α → α ≤ 1 → 0 < η → η ≤ 1 →
          P.real {ω | ∃ v ∈ poorHeavy n μ smoothedEps
              (smoothedScale M (smoothedBeta α n)) (smoothedBeta α n) η,
            ‖WithLp.toLp 2 ((M + N ω) *ᵥ v)‖ ≤ η} ≤
            2 * (n : ℝ) * smoothedBeta α n + C * Real.exp (-c * (n : ℝ) ^ ((2 : ℝ) / 3)) := by
  obtain ⟨C₁, hC₁, c₁, hc₁, hcomp⟩ := invertibility_compressible hμ
  let C : ℝ := C₁ + 2
  let c : ℝ := min c₁ ((1 : ℝ) / 4)
  have hC_ge1 : 1 ≤ C := by dsimp only [C]; linarith
  have hc_pos : 0 < c := lt_min hc₁ (by norm_num)
  refine ⟨C, hC_ge1, c, hc_pos, ?_⟩
  intro n hn Ω _ P _ M N hN hM α η hα_lo hα_hi hη_pos hη_le
  have : NeZero n := ⟨by omega⟩
  set β : ℝ := smoothedBeta α n
  set S : ℝ := smoothedScale M β
  set ε : ℝ := smoothedEps
  have hα_pos : 0 < α := (Real.rpow_pos_of_pos zero_lt_two _).trans_le hα_lo
  have hβ_pos : 0 < β := smoothedBeta_pos hα_pos n
  have hS_pos : 0 < S := smoothedScale_pos M hβ_pos
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  let E_poor : Set Ω :=
    {ω | ∃ v ∈ poorHeavy n μ ε S β η, ‖WithLp.toLp 2 ((M + N ω) *ᵥ v)‖ ≤ η}
  let E_comp : Set Ω := compressibleTransposeEvent M N ε S η
  have hsplit : E_poor ⊆ (E_poor ∩ E_compᶜ) ∪ E_comp := fun ω hω ↦ by
    by_cases hc : ω ∈ E_comp
    · exact Or.inr hc
    · exact Or.inl ⟨hω, hc⟩
  have hcomp_le : P.real E_comp ≤ β + C₁ * Real.exp (-c₁ * (n : ℝ)) :=
    hcomp n hn M N hN hM hα_lo hα_hi hη_le
  have hincomp_le : P.real (E_poor ∩ E_compᶜ) ≤
      (n : ℝ) * β + 2 * Real.exp (-(n : ℝ) ^ (1 - ε) / 4) := by
    refine measureReal_le_add_exp_of_cond_regRowsExactEvent hμ hN smoothedEps_pos
      smoothedEps_lt_half (E_poor ∩ E_compᶜ) (by positivity) ?_
    intro I hI_card hpos
    have : IsProbabilityMeasure (P[|regRowsExactEvent N ε I]) := cond_isProbabilityMeasure hpos
    have hrow_elim := eliminate_poor_incompressible M (isIIDComplexMatrix_iff.mp hN).1 I hI_card
      (fun i _ ↦ indepFun_row_rest_cond_regRowsExactEvent hN ε I hpos i)
      (S := poorHeavy n μ ε S β η) (fun v hv ↦ (mem_poorHeavy.mp hv).1)
      hS_pos hη_pos hβ_pos.le (fun i hiI v hv ↦ by
        rw [vecLevyConc_row_cond_regRowsExactEvent_eq hN ε hpos hiI v _]
        exact (mem_poorHeavy.mp hv).2)
    have hcard_le : (I.card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Finset.card_le_univ I).trans_eq (Fintype.card_fin n)
    have hset_eq : E_poor ∩ E_compᶜ =
        {ω | ∃ v ∈ poorHeavy n μ ε S β η, ‖WithLp.toLp 2 ((M + N ω) *ᵥ v)‖ ≤ η} ∩
          {ω | ¬ ∃ w ∈ complexCompressibleVectors n (2 * (n : ℝ) ^ (1 - ε)) S⁻¹,
            ‖WithLp.toLp 2 ((M + N ω)ᵀ *ᵥ w)‖ ≤ η} := by
      ext ω; simp [E_poor, E_comp]
    rw [hset_eq]
    exact hrow_elim.trans (mul_le_mul_of_nonneg_right hcard_le hβ_pos.le)
  have hrpow_le_reg : (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (n : ℝ) ^ (1 - ε) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by rw [show ε = 1 / 40 from smoothedEps_def]; norm_num)
  have hrpow_le_n : (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (n : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (2 : ℝ) / 3 ≤ 1)
  have hexp1 : Real.exp (-(n : ℝ) ^ (1 - ε) / 4) ≤
      Real.exp (-c * (n : ℝ) ^ ((2 : ℝ) / 3)) := by
    refine Real.exp_le_exp.mpr ?_
    have hc_le : c ≤ (1 : ℝ) / 4 := min_le_right _ _
    have hrpow_nn : 0 ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_nonneg (by positivity) _
    nlinarith
  have hexp2 : Real.exp (-c₁ * (n : ℝ)) ≤ Real.exp (-c * (n : ℝ) ^ ((2 : ℝ) / 3)) := by
    refine Real.exp_le_exp.mpr ?_
    have hc_le : c ≤ c₁ := min_le_left _ _
    have hrpow_nn : 0 ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_nonneg (by positivity) _
    nlinarith
  have hβ_le_nβ : β ≤ (n : ℝ) * β := le_mul_of_one_le_left hβ_pos.le hn1
  have hmain : P.real E_poor ≤ P.real (E_poor ∩ E_compᶜ) + P.real E_comp :=
    (measureReal_mono hsplit).trans (measureReal_union_le _ _)
  dsimp only [C]
  nlinarith

end EliminatePoor

end Papers.arxiv_1908_11255

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Elsholtz, Clemens Heuberger,
   Daniel Krenn, "Algorithmic counting of nonequivalent compact Huffman codes", arXiv:1901.11343
   (v4), https://arxiv.org/abs/1901.11343, DOI: https://doi.org/10.1007/s00200-022-00593-0.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.Nat.LogStar
public import Papers.arxiv_1901_11343.Algorithm

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2 Table 2.1 Cost Analysis, Theorem 1, and Section 6 Remarks

This module formalizes the ring- and bit-operation cost translation, **Theorem 1**
(`\label{thm:extract-coeff}`), the Abstract's `O(N^{1+ε})` / `O(N^{2+ε})` corollaries,
**Remark 6.1** (outer loop vs. division cost comparison), **Remark 6.2** (`\label{rem:space}`), and
joint non-vacuity witness of Elsholtz, Heuberger, and Krenn, `arXiv:1901.11343v4`, under standard
Lean axioms:

* `table21RingOps`, `table21BitOps`: Section 2 Table 2.1 (`\label{tab:cost-ops}`,
  `unit-fractions-calc-time.tex:368-451`) cost translation using `Nat.logStar` from
  `CslibFrontier.Foundations.Data.Nat.LogStar`.
* `thm_extract_coeff` (**Theorem 1**, `\label{thm:extract-coeff}`,
  `unit-fractions-calc-time.tex:524-543`): proof of `\eqref{eq:cost-ps-operations}`,
  `O(N (log N)^2 2^{c log* N})` ring operations, and `O(N^2 (log N)^4 2^{c log* N})` bit
  operations (`\eqref{eq:cost-bit-operations}`).
* `thm_extract_coeff_rpow_eps`: `O(N^{1+ε})` ring and `O(N^{2+ε})` bit operations for every `ε > 0`
  (`unit-fractions-calc-time.tex:135-138, 925`).
* `rem_cost_comparison` (**Remark 6.1**) and `rem_space` (**Remark 6.2**, `\label{rem:space}`).
* `witness_nonvacuous_ternary`: unconditional joint non-vacuity witness for `t = 3`, `r = 7`,
  `N = 12`.
-/

public section

namespace Papers.arxiv_1901_11343

open Asymptotics Filter

/-- Ring-operation count of an execution trace `tr` at precision `N` under the Section 2 Table 2.1
cost model (`\label{tab:cost-ops}`, `unit-fractions-calc-time.tex:370-378, 430-440`), parameterized
by the Fürer `log*` exponent `c : ℕ` (`c = 0` corresponds to Harvey–van der Hoeven). -/
noncomputable def table21RingOps (c N : ℕ) (tr : AlgTrace) : ℝ :=
  let mulRing : ℝ := (N : ℝ) * Real.log (N : ℝ) * (2 : ℝ) ^ (c * Nat.logStar N)
  (tr.countA : ℝ) * (N : ℝ) +
    (tr.countM : ℝ) * mulRing +
    (tr.countD : ℝ) * (4 * mulRing + (N : ℝ))

/-- Bit-operation count of an execution trace `tr` at precision `N` under the Section 2 Table 2.1
cost model (`\label{tab:cost-ops}`, `unit-fractions-calc-time.tex:370-378, 442-451, 758-829`),
evaluated at the live operand bit-size `M = max 1 tr.maxOperandBits`. -/
noncomputable def table21BitOps (c N : ℕ) (tr : AlgTrace) : ℝ :=
  let M : ℝ := ((max 1 tr.maxOperandBits : ℕ) : ℝ)
  let logN : ℝ := max 1 (Real.log (N : ℝ))
  let logM : ℝ := max 1 (Real.log M)
  let logNM : ℝ := max 1 (Real.log ((N : ℝ) * M))
  let mulRing : ℝ := (N : ℝ) * Real.log (N : ℝ) * (2 : ℝ) ^ (c * Nat.logStar N)
  (tr.countA : ℝ) * ((N : ℝ) * M) +
    (tr.countM : ℝ) * (mulRing * (M * logM)) +
    (tr.countD : ℝ) * (mulRing * (((N : ℝ) * M) * logNM)) +
    (tr.countS : ℝ) * (N : ℝ) +
    (tr.countO : ℝ) * logN

private lemma one_le_log_of_four_le {N : ℕ} (hN : 4 ≤ N) : (1 : ℝ) ≤ Real.log (N : ℝ) := by
  have hhalf : Real.log ((2 : ℝ)⁻¹) ≤ (2 : ℝ)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (by norm_num)
  rw [Real.log_inv] at hhalf
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith
  have h4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog4 : Real.log 4 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) h4
  have h4_eq : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat]
  linarith

private lemma operand_bits_and_log_bound {t N m : ℕ} (ht : 2 ≤ t) (hN : 4 ≤ N)
    {C_bits : ℝ} (hC : 0 < C_bits)
    (hm_raw : (m : ℝ) ≤
      (Real.log (N : ℝ)) ^ 2 / (2 * Real.log 2 * Real.log (t : ℝ)) +
        C_bits * Real.log (N : ℝ)) :
    let K_M : ℝ := 1 / (2 * Real.log 2 * Real.log (t : ℝ)) + C_bits / Real.log 2 +
      1 / (Real.log 2) ^ 2 + 2
    let M_val : ℝ := ((max 1 m : ℕ) : ℝ)
    2 ≤ K_M ∧
    M_val ≤ K_M * (Real.log (N : ℝ)) ^ 2 ∧
    max 1 (Real.log M_val) ≤ K_M * Real.log (N : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogt : 0 < Real.log (t : ℝ) := Real.log_pos (by exact_mod_cast ht)
  have hN2 : 2 ≤ N := by omega
  have hlogN_ge1 : (1 : ℝ) ≤ Real.log (N : ℝ) := one_le_log_of_four_le hN
  have hlogN : Real.log 2 ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hN2)
  set K_M : ℝ := 1 / (2 * Real.log 2 * Real.log (t : ℝ)) + C_bits / Real.log 2 +
    1 / (Real.log 2) ^ 2 + 2
  set M_val : ℝ := ((max 1 m : ℕ) : ℝ)
  have hM_pos : 0 < M_val := by
    have : (1 : ℝ) ≤ M_val := by dsimp only [M_val]; exact_mod_cast le_max_left 1 m
    linarith
  have hKM_ge2 : (2 : ℝ) ≤ K_M := by
    dsimp only [K_M]
    have : 0 ≤ 1 / (2 * Real.log 2 * Real.log (t : ℝ)) + C_bits / Real.log 2 +
        1 / (Real.log 2) ^ 2 := by positivity
    linarith
  have hM_le : M_val ≤ K_M * (Real.log (N : ℝ)) ^ 2 := by
    have h1_sq : (1 : ℝ) ≤ (1 / (Real.log 2) ^ 2 + 2) * (Real.log (N : ℝ)) ^ 2 := by
      have hsub : (1 : ℝ) ≤ (1 / (Real.log 2) ^ 2) * (Real.log (N : ℝ)) ^ 2 := by
        rw [one_div_mul_eq_div, one_le_div (by positivity)]
        exact pow_le_pow_left₀ (by positivity) hlogN 2
      have h2_nn : 0 ≤ 2 * (Real.log (N : ℝ)) ^ 2 := by positivity
      rw [add_mul]
      linarith
    have hC_sq : C_bits * Real.log (N : ℝ) ≤
        (C_bits / Real.log 2) * (Real.log (N : ℝ)) ^ 2 := by
      have h1 : (1 : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := (one_le_div hlog2).mpr hlogN
      calc C_bits * Real.log (N : ℝ) = C_bits * Real.log (N : ℝ) * 1 := (mul_one _).symm
        _ ≤ C_bits * Real.log (N : ℝ) * (Real.log (N : ℝ) / Real.log 2) := by gcongr
        _ = (C_bits / Real.log 2) * (Real.log (N : ℝ)) ^ 2 := by ring
    dsimp only [M_val]
    by_cases hgt : 1 ≤ m
    · rw [Nat.max_eq_right hgt]
      have hexpK : K_M * (Real.log (N : ℝ)) ^ 2 =
          (Real.log (N : ℝ)) ^ 2 / (2 * Real.log 2 * Real.log (t : ℝ)) +
            (C_bits / Real.log 2) * (Real.log (N : ℝ)) ^ 2 +
            (1 / (Real.log 2) ^ 2 + 2) * (Real.log (N : ℝ)) ^ 2 := by
        dsimp only [K_M]; ring
      rw [hexpK]
      linarith
    · rw [Nat.max_eq_left (by omega), Nat.cast_one]
      have hexpK : K_M * (Real.log (N : ℝ)) ^ 2 =
          (1 / (2 * Real.log 2 * Real.log (t : ℝ)) + C_bits / Real.log 2) *
            (Real.log (N : ℝ)) ^ 2 +
          (1 / (Real.log 2) ^ 2 + 2) * (Real.log (N : ℝ)) ^ 2 := by
        dsimp only [K_M]; ring
      have hnn : 0 ≤ (1 / (2 * Real.log 2 * Real.log (t : ℝ)) + C_bits / Real.log 2) *
          (Real.log (N : ℝ)) ^ 2 := by positivity
      rw [hexpK]
      linarith
  have h1_le_KM_log : (1 : ℝ) ≤ K_M * Real.log (N : ℝ) := by
    calc (1 : ℝ) ≤ 2 * 1 := by norm_num
      _ ≤ K_M * Real.log (N : ℝ) :=
          mul_le_mul hKM_ge2 hlogN_ge1 (by norm_num) (by linarith)
  refine ⟨hKM_ge2, hM_le, max_le h1_le_KM_log ?_⟩
  have hlog1 : Real.log M_val ≤ Real.log (K_M * (Real.log (N : ℝ)) ^ (2 : ℕ)) :=
    Real.log_le_log hM_pos hM_le
  rw [Real.log_mul (by linarith) (by positivity), Real.log_pow, Nat.cast_ofNat] at hlog1
  have hlogK : Real.log K_M ≤ K_M - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hloglog : Real.log (Real.log (N : ℝ)) ≤ Real.log (N : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (by linarith)
  have hprod_nn : 0 ≤ (K_M - 2) * (Real.log (N : ℝ) - 1) :=
    mul_nonneg (by linarith) (by linarith)
  have hprod_eq : (K_M - 2) * (Real.log (N : ℝ) - 1) =
      K_M * Real.log (N : ℝ) - K_M - 2 * Real.log (N : ℝ) + 2 := by ring
  linarith

/-- **Theorem 1 (`\label{thm:extract-coeff}`, `unit-fractions-calc-time.tex:524-543`)**:
for any fixed radix `t ≥ 2`, Algorithm 1 (`runAlgorithm1`) and Algorithm 2 (`runAlgorithm2`)
compute the first `N` terms `[g_t(0), …, g_t(N - 1)]` using:
1. `1` power series division (`\mathbf{D}`), `log_t N + O(1)` power series multiplications
   (`\mathbf{M}`), `2 log_t N + O(1)` power series additions/subtractions (`\mathbf{A}`),
   `O(log N)` auxiliary power series operations (`\mathbf{S}`), and `O(log N)` scalar operations
   (`\mathbf{O}`) (`\eqref{eq:cost-ps-operations}`);
2. `O(N (log N)^2 2^{c log* N})` ring operations (`unit-fractions-calc-time.tex:535`); and
3. `O(N^2 (log N)^4 2^{c log* N})` bit operations (`\eqref{eq:cost-bit-operations}`). -/
theorem thm_extract_coeff {t : ℕ} (ht : 2 ≤ t) :
    (∀ N : ℕ, ∀ i : Fin N,
      (runAlgorithm1 t N).result i = (gSeq t i.val : ℤ) ∧
      (runAlgorithm2 t N).result i = (gSeq t i.val : ℤ)) ∧
    (∀ N : ℕ, 2 ≤ N → (runAlgorithm2 t N).trace.countD = 1) ∧
    ((fun N : ℕ ↦ ((runAlgorithm2 t N).trace.countM : ℝ) - Real.logb (t : ℝ) (N : ℝ))
      =O[atTop] fun _ : ℕ ↦ (1 : ℝ)) ∧
    ((fun N : ℕ ↦ ((runAlgorithm2 t N).trace.countA : ℝ) - 2 * Real.logb (t : ℝ) (N : ℝ))
      =O[atTop] fun _ : ℕ ↦ (1 : ℝ)) ∧
    ((fun N : ℕ ↦ ((runAlgorithm2 t N).trace.countS : ℝ))
      =O[atTop] fun N : ℕ ↦ Real.log (N : ℝ)) ∧
    ((fun N : ℕ ↦ ((runAlgorithm2 t N).trace.countO : ℝ))
      =O[atTop] fun N : ℕ ↦ Real.log (N : ℝ)) ∧
    (∀ c : ℕ,
      (fun N : ℕ ↦ table21RingOps c N (runAlgorithm2 t N).trace)
        =O[atTop] fun N : ℕ ↦
          (N : ℝ) * (Real.log (N : ℝ)) ^ 2 * (2 : ℝ) ^ (c * Nat.logStar N)) ∧
    (∀ c : ℕ,
      (fun N : ℕ ↦ table21BitOps c N (runAlgorithm2 t N).trace)
        =O[atTop] fun N : ℕ ↦
          (N : ℝ) ^ 2 * (Real.log (N : ℝ)) ^ 4 * (2 : ℝ) ^ (c * Nat.logStar N)) := by
  rcases alg2_trace_bounds ht with ⟨C_bits, hC_bits_pos, htr⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogt : 0 < Real.log (t : ℝ) := Real.log_pos (by exact_mod_cast ht)
  set A_J : ℝ := 1 / Real.log (t : ℝ) + 2 / Real.log 2
  have hJ_log : ∀ N : ℕ, 2 ≤ N → (truncIndex t N : ℝ) ≤ A_J * Real.log (N : ℝ) := by
    intro N hN
    have habs := (abs_le.mp (abs_truncIndex_sub_logb_le_two ht (by omega : 1 ≤ N))).2
    rw [Real.logb] at habs
    have hlogN : Real.log 2 ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hN)
    have h2 : (2 : ℝ) ≤ (2 / Real.log 2) * Real.log (N : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]; linarith
    have hexp : A_J * Real.log (N : ℝ) =
        Real.log (N : ℝ) / Real.log (t : ℝ) + (2 / Real.log 2) * Real.log (N : ℝ) := by
      dsimp only [A_J]; ring
    rw [hexp]
    linarith
  refine ⟨fun N i ↦ ⟨runAlgorithm1_result_eq ht N i, runAlgorithm2_result_eq ht N i⟩,
    fun N hN ↦ (htr N hN).1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Asymptotics.isBigO_iff]
    refine ⟨2, Filter.eventually_atTop.mpr ⟨2, fun N hN ↦ ?_⟩⟩
    rw [(htr N hN).2.1]
    simp only [Real.norm_eq_abs, abs_one, mul_one]
    exact abs_truncIndex_sub_logb_le_two ht (by omega)
  · rw [Asymptotics.isBigO_iff]
    refine ⟨5, Filter.eventually_atTop.mpr ⟨2, fun N hN ↦ ?_⟩⟩
    rcases htr N hN with ⟨_, _, ha_lo, ha_hi, _⟩
    have habs := abs_le.mp (abs_truncIndex_sub_logb_le_two ht (by omega : 1 ≤ N))
    have hhi : ((runAlgorithm2 t N).trace.countA : ℝ) ≤ 2 * (truncIndex t N : ℝ) := by
      exact_mod_cast ha_hi
    have hlo : 2 * (truncIndex t N : ℝ) - 1 ≤ ((runAlgorithm2 t N).trace.countA : ℝ) := by
      by_cases hJ0 : truncIndex t N = 0
      · rw [hJ0, Nat.cast_zero, mul_zero, zero_sub]
        have hA_nn : (0 : ℝ) ≤ ((runAlgorithm2 t N).trace.countA : ℝ) := Nat.cast_nonneg _
        linarith
      · have h1 : 1 ≤ 2 * truncIndex t N := by omega
        have hcast : ((2 * truncIndex t N - 1 : ℕ) : ℝ) ≤
            ((runAlgorithm2 t N).trace.countA : ℝ) := by exact_mod_cast ha_lo
        rw [Nat.cast_sub h1] at hcast
        push_cast at hcast
        exact hcast
    simp only [Real.norm_eq_abs, abs_one, mul_one]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [Asymptotics.isBigO_iff]
    refine ⟨6 * A_J + 16 / Real.log 2, Filter.eventually_atTop.mpr ⟨2, fun N hN ↦ ?_⟩⟩
    have hs := (htr N hN).2.2.2.2.1
    have hs_real : ((runAlgorithm2 t N).trace.countS : ℝ) ≤
        6 * (truncIndex t N : ℝ) + 16 := by exact_mod_cast hs
    have hlogN : Real.log 2 ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hN)
    have h16 : (16 : ℝ) ≤ (16 / Real.log 2) * Real.log (N : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]; linarith
    have hJl := hJ_log N hN
    have hs_nn : (0 : ℝ) ≤ ((runAlgorithm2 t N).trace.countS : ℝ) := Nat.cast_nonneg _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs_nn,
      abs_of_pos (lt_of_lt_of_le hlog2 hlogN), add_mul, mul_assoc]
    linarith
  · rw [Asymptotics.isBigO_iff]
    refine ⟨9 * A_J + 10 / Real.log 2, Filter.eventually_atTop.mpr ⟨2, fun N hN ↦ ?_⟩⟩
    have ho := (htr N hN).2.2.2.2.2.1
    have ho_real : ((runAlgorithm2 t N).trace.countO : ℝ) =
        9 * (truncIndex t N : ℝ) + 10 := by exact_mod_cast ho
    have hlogN : Real.log 2 ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hN)
    have h10 : (10 : ℝ) ≤ (10 / Real.log 2) * Real.log (N : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]; linarith
    have hJl := hJ_log N hN
    have ho_nn : (0 : ℝ) ≤ ((runAlgorithm2 t N).trace.countO : ℝ) := Nat.cast_nonneg _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ho_nn,
      abs_of_pos (lt_of_lt_of_le hlog2 hlogN), add_mul, mul_assoc]
    linarith
  · intro c
    rw [Asymptotics.isBigO_iff]
    set C_ring : ℝ := A_J + 4 / Real.log 2 + 2 * A_J / Real.log 2 + 1 / (Real.log 2) ^ 2
    refine ⟨C_ring, Filter.eventually_atTop.mpr ⟨2, fun N hN ↦ ?_⟩⟩
    rcases htr N hN with ⟨hd, hm, _, ha_hi, _⟩
    have hlogN : Real.log 2 ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hN)
    have hlogN_pos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le hlog2 hlogN
    have h2pow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (c * Nat.logStar N) :=
      one_le_pow₀ (by norm_num)
    have hJl := hJ_log N hN
    have ha_real : ((runAlgorithm2 t N).trace.countA : ℝ) ≤ 2 * A_J * Real.log (N : ℝ) := by
      have : ((runAlgorithm2 t N).trace.countA : ℝ) ≤ 2 * (truncIndex t N : ℝ) := by
        exact_mod_cast ha_hi
      linarith
    have h1_log : (1 : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := (one_le_div hlog2).mpr hlogN
    have h1_log2 : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 / (Real.log 2) ^ 2 := by
      rw [← div_pow]
      exact one_le_pow₀ h1_log
    set E := (N : ℝ) * (Real.log (N : ℝ)) ^ 2 * (2 : ℝ) ^ (c * Nat.logStar N)
    have hE_nonneg : 0 ≤ E := by positivity
    have hring_nonneg : 0 ≤ table21RingOps c N (runAlgorithm2 t N).trace := by
      unfold table21RingOps; positivity
    simp only [Real.norm_eq_abs, abs_of_nonneg hring_nonneg, abs_of_nonneg hE_nonneg]
    unfold table21RingOps
    rw [hd, hm]
    push_cast
    have hA_term : ((runAlgorithm2 t N).trace.countA : ℝ) * (N : ℝ) ≤
        (2 * A_J / Real.log 2) * E := by
      calc ((runAlgorithm2 t N).trace.countA : ℝ) * (N : ℝ)
          ≤ (2 * A_J * Real.log (N : ℝ)) * (N : ℝ) * 1 * 1 := by rw [mul_one, mul_one]; gcongr
        _ ≤ (2 * A_J * Real.log (N : ℝ)) * (N : ℝ) *
              (Real.log (N : ℝ) / Real.log 2) * (2 : ℝ) ^ (c * Nat.logStar N) := by gcongr
        _ = (2 * A_J / Real.log 2) * E := by dsimp only [E]; ring
    have hM_term : (truncIndex t N : ℝ) *
        ((N : ℝ) * Real.log (N : ℝ) * (2 : ℝ) ^ (c * Nat.logStar N)) ≤ A_J * E := by
      calc (truncIndex t N : ℝ) *
              ((N : ℝ) * Real.log (N : ℝ) * (2 : ℝ) ^ (c * Nat.logStar N))
          ≤ (A_J * Real.log (N : ℝ)) *
              ((N : ℝ) * Real.log (N : ℝ) * (2 : ℝ) ^ (c * Nat.logStar N)) := by gcongr
        _ = A_J * E := by dsimp only [E]; ring
    have hD_term : 1 * (4 * ((N : ℝ) * Real.log (N : ℝ) * (2 : ℝ) ^ (c * Nat.logStar N)) +
        (N : ℝ)) ≤ (4 / Real.log 2 + 1 / (Real.log 2) ^ 2) * E := by
      have hd1 : 4 * ((N : ℝ) * Real.log (N : ℝ) * (2 : ℝ) ^ (c * Nat.logStar N)) ≤
          (4 / Real.log 2) * E := by
        calc 4 * ((N : ℝ) * Real.log (N : ℝ) * (2 : ℝ) ^ (c * Nat.logStar N))
            = 4 * ((N : ℝ) * Real.log (N : ℝ) * (2 : ℝ) ^ (c * Nat.logStar N)) * 1 :=
              (mul_one _).symm
          _ ≤ 4 * ((N : ℝ) * Real.log (N : ℝ) * (2 : ℝ) ^ (c * Nat.logStar N)) *
                (Real.log (N : ℝ) / Real.log 2) := by gcongr
          _ = (4 / Real.log 2) * E := by dsimp only [E]; ring
      have hd2 : (N : ℝ) ≤ (1 / (Real.log 2) ^ 2) * E := by
        calc (N : ℝ) = (N : ℝ) * 1 * 1 := by ring
          _ ≤ (N : ℝ) * ((Real.log (N : ℝ)) ^ 2 / (Real.log 2) ^ 2) *
                (2 : ℝ) ^ (c * Nat.logStar N) := by gcongr
          _ = (1 / (Real.log 2) ^ 2) * E := by dsimp only [E]; ring
      linarith
    dsimp only [C_ring]
    rw [add_mul, add_mul, add_mul]
    linarith
  · intro c
    rw [Asymptotics.isBigO_iff]
    have hAJ_pos : 0 < A_J := by positivity
    set K_M : ℝ := 1 / (2 * Real.log 2 * Real.log (t : ℝ)) + C_bits / Real.log 2 +
      1 / (Real.log 2) ^ 2 + 2
    have hKM_pos : 0 < K_M := by positivity
    set K_logNM : ℝ := 3 + K_M / Real.log 2
    set C_bit : ℝ :=
      2 * A_J * K_M + A_J * K_M ^ 2 + K_M * K_logNM + (6 * A_J + 16 / Real.log 2) +
        (9 * A_J + 10 / Real.log 2) * (1 / Real.log 2)
    refine ⟨C_bit, Filter.eventually_atTop.mpr ⟨4, fun N hN ↦ ?_⟩⟩
    have hN2 : 2 ≤ N := by omega
    rcases htr N hN2 with ⟨hd, hm, _, ha_hi, hs_hi, ho_eq, _, hM_raw, _⟩
    have hlogN_ge1 : (1 : ℝ) ≤ Real.log (N : ℝ) := one_le_log_of_four_le hN
    have h2pow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (c * Nat.logStar N) := one_le_pow₀ (by norm_num)
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    set M_val : ℝ := ((max 1 (runAlgorithm2 t N).trace.maxOperandBits : ℕ) : ℝ)
    have hM_pos : (0 : ℝ) < M_val := by
      have : (1 : ℝ) ≤ M_val := by dsimp only [M_val]; exact_mod_cast le_max_left 1 _
      linarith
    rcases operand_bits_and_log_bound ht hN hC_bits_pos hM_raw with ⟨_, hM_le, hlogM_le⟩
    have hlogNM_le : max 1 (Real.log ((N : ℝ) * M_val)) ≤ K_logNM * Real.log (N : ℝ) := by
      apply max_le
      · have hK_ge3 : (3 : ℝ) ≤ K_logNM := by
          dsimp only [K_logNM]
          have : 0 ≤ K_M / Real.log 2 := by positivity
          linarith
        calc (1 : ℝ) ≤ 3 * 1 := by norm_num
          _ ≤ K_logNM * Real.log (N : ℝ) :=
              mul_le_mul hK_ge3 hlogN_ge1 (by norm_num) (by linarith)
      · have hNM : Real.log ((N : ℝ) * M_val) = Real.log (N : ℝ) + Real.log M_val :=
          Real.log_mul hN_pos.ne' hM_pos.ne'
        rw [hNM]
        have h1 : Real.log M_val ≤ K_M * Real.log (N : ℝ) :=
          le_trans (le_max_right 1 _) hlogM_le
        have hlog2_lt1 : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
          linarith
        have hKM_div : K_M ≤ K_M / Real.log 2 := by
          rw [le_div_iff₀ hlog2]
          exact mul_le_of_le_one_right hKM_pos.le hlog2_lt1
        calc Real.log (N : ℝ) + Real.log M_val
            ≤ 3 * Real.log (N : ℝ) + K_M * Real.log (N : ℝ) := by linarith
          _ ≤ 3 * Real.log (N : ℝ) + (K_M / Real.log 2) * Real.log (N : ℝ) := by gcongr
          _ = K_logNM * Real.log (N : ℝ) := by dsimp only [K_logNM]; ring
    set F := (N : ℝ) ^ 2 * (Real.log (N : ℝ)) ^ 4 * (2 : ℝ) ^ (c * Nat.logStar N)
    have hF_nonneg : 0 ≤ F := by positivity
    have hbit_nonneg : 0 ≤ table21BitOps c N (runAlgorithm2 t N).trace := by
      unfold table21BitOps; positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hbit_nonneg, abs_of_nonneg hF_nonneg]
    have hJl := hJ_log N hN2
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have hN_le_sq : (N : ℝ) ≤ (N : ℝ) ^ 2 := by
      simpa only [pow_one] using pow_le_pow_right₀ hN_ge1 (by decide : 1 ≤ 2)
    have hlog_le_pow4 : ∀ r : ℕ, r ≤ 4 → (Real.log (N : ℝ)) ^ r ≤ (Real.log (N : ℝ)) ^ 4 :=
      fun r hr ↦ pow_le_pow_right₀ hlogN_ge1 hr
    have hd_r : ((runAlgorithm2 t N).trace.countD : ℝ) = 1 := by exact_mod_cast hd
    have hm_r : ((runAlgorithm2 t N).trace.countM : ℝ) = (truncIndex t N : ℝ) := by
      exact_mod_cast hm
    have ho_r_eq : ((runAlgorithm2 t N).trace.countO : ℝ) =
        9 * (truncIndex t N : ℝ) + 10 := by exact_mod_cast ho_eq
    unfold table21BitOps
    dsimp only
    rw [hd_r, hm_r, ho_r_eq, max_eq_right hlogN_ge1]
    have ha_real : ((runAlgorithm2 t N).trace.countA : ℝ) ≤ 2 * A_J * Real.log (N : ℝ) := by
      have : ((runAlgorithm2 t N).trace.countA : ℝ) ≤ 2 * (truncIndex t N : ℝ) := by
        exact_mod_cast ha_hi
      linarith
    have hs_real : ((runAlgorithm2 t N).trace.countS : ℝ) ≤
        (6 * A_J + 16 / Real.log 2) * Real.log (N : ℝ) := by
      have h1 : ((runAlgorithm2 t N).trace.countS : ℝ) ≤ 6 * (truncIndex t N : ℝ) + 16 := by
        exact_mod_cast hs_hi
      have h16 : (16 : ℝ) ≤ (16 / Real.log 2) * Real.log (N : ℝ) := by
        have hlogN : Real.log 2 ≤ Real.log (N : ℝ) :=
          Real.log_le_log (by norm_num) (by exact_mod_cast hN2)
        rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]; linarith
      rw [add_mul, mul_assoc]
      linarith
    have ho_real : 9 * (truncIndex t N : ℝ) + 10 ≤
        (9 * A_J + 10 / Real.log 2) * Real.log (N : ℝ) := by
      have h10 : (10 : ℝ) ≤ (10 / Real.log 2) * Real.log (N : ℝ) := by
        have hlogN : Real.log 2 ≤ Real.log (N : ℝ) :=
          Real.log_le_log (by norm_num) (by exact_mod_cast hN2)
        rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]; linarith
      rw [add_mul, mul_assoc]
      linarith
    have htermA : ((runAlgorithm2 t N).trace.countA : ℝ) * ((N : ℝ) * M_val) ≤
        (2 * A_J * K_M) * F := by
      calc ((runAlgorithm2 t N).trace.countA : ℝ) * ((N : ℝ) * M_val)
          ≤ (2 * A_J * Real.log (N : ℝ)) * ((N : ℝ) * (K_M * (Real.log (N : ℝ)) ^ 2)) := by
            gcongr
        _ = (2 * A_J * K_M) * ((N : ℝ) * (Real.log (N : ℝ)) ^ 3 * 1) := by ring
        _ ≤ (2 * A_J * K_M) *
              ((N : ℝ) ^ 2 * (Real.log (N : ℝ)) ^ 4 * (2 : ℝ) ^ (c * Nat.logStar N)) := by
            have := hlog_le_pow4 3 (by decide)
            gcongr
        _ = (2 * A_J * K_M) * F := rfl
    have htermM : (truncIndex t N : ℝ) *
        (((N : ℝ) * Real.log (N : ℝ) * (2 : ℝ) ^ (c * Nat.logStar N)) *
          (M_val * max 1 (Real.log M_val))) ≤ (A_J * K_M ^ 2) * F := by
      have hlog_le_N : Real.log (N : ℝ) ≤ (N : ℝ) := by
        have := Real.log_le_sub_one_of_pos hN_pos
        linarith
      calc (truncIndex t N : ℝ) *
              (((N : ℝ) * Real.log (N : ℝ) * (2 : ℝ) ^ (c * Nat.logStar N)) *
                (M_val * max 1 (Real.log M_val)))
          ≤ (A_J * Real.log (N : ℝ)) *
              (((N : ℝ) * Real.log (N : ℝ) * (2 : ℝ) ^ (c * Nat.logStar N)) *
                ((K_M * (Real.log (N : ℝ)) ^ 2) * (K_M * Real.log (N : ℝ)))) := by gcongr
        _ = (A_J * K_M ^ 2) *
              (((N : ℝ) * Real.log (N : ℝ)) * (Real.log (N : ℝ)) ^ 4 *
                (2 : ℝ) ^ (c * Nat.logStar N)) := by ring
        _ ≤ (A_J * K_M ^ 2) *
              (((N : ℝ) * (N : ℝ)) * (Real.log (N : ℝ)) ^ 4 *
                (2 : ℝ) ^ (c * Nat.logStar N)) := by gcongr
        _ = (A_J * K_M ^ 2) * F := by dsimp only [F]; ring
    have htermD : 1 *
        (((N : ℝ) * Real.log (N : ℝ) * (2 : ℝ) ^ (c * Nat.logStar N)) *
          (((N : ℝ) * M_val) * max 1 (Real.log ((N : ℝ) * M_val)))) ≤
        (K_M * K_logNM) * F := by
      calc 1 * (((N : ℝ) * Real.log (N : ℝ) * (2 : ℝ) ^ (c * Nat.logStar N)) *
              (((N : ℝ) * M_val) * max 1 (Real.log ((N : ℝ) * M_val))))
          ≤ 1 * (((N : ℝ) * Real.log (N : ℝ) * (2 : ℝ) ^ (c * Nat.logStar N)) *
              (((N : ℝ) * (K_M * (Real.log (N : ℝ)) ^ 2)) *
                (K_logNM * Real.log (N : ℝ)))) := by gcongr
        _ = (K_M * K_logNM) * F := by dsimp only [F]; ring
    have htermS : ((runAlgorithm2 t N).trace.countS : ℝ) * (N : ℝ) ≤
        (6 * A_J + 16 / Real.log 2) * F := by
      have := hlog_le_pow4 1 (by decide)
      calc ((runAlgorithm2 t N).trace.countS : ℝ) * (N : ℝ)
          ≤ ((6 * A_J + 16 / Real.log 2) * Real.log (N : ℝ)) * (N : ℝ) := by gcongr
        _ = (6 * A_J + 16 / Real.log 2) * ((N : ℝ) * (Real.log (N : ℝ)) ^ 1 * 1) := by ring
        _ ≤ (6 * A_J + 16 / Real.log 2) *
              ((N : ℝ) ^ 2 * (Real.log (N : ℝ)) ^ 4 * (2 : ℝ) ^ (c * Nat.logStar N)) := by gcongr
        _ = (6 * A_J + 16 / Real.log 2) * F := rfl
    have htermO : (9 * (truncIndex t N : ℝ) + 10) * Real.log (N : ℝ) ≤
        ((9 * A_J + 10 / Real.log 2) * (1 / Real.log 2)) * F := by
      have h1_N2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ hN_ge1
      have h2_4 : (Real.log (N : ℝ)) ^ 2 ≤ (Real.log (N : ℝ)) ^ 4 := hlog_le_pow4 2 (by decide)
      have h1_div2 : (1 : ℝ) ≤ 1 / Real.log 2 := by
        rw [one_le_div hlog2]
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        linarith
      have hF_ge : (Real.log (N : ℝ)) ^ 2 ≤ F := by
        dsimp only [F]
        calc (Real.log (N : ℝ)) ^ 2 = 1 * (Real.log (N : ℝ)) ^ 2 * 1 := by ring
          _ ≤ (N : ℝ) ^ 2 * (Real.log (N : ℝ)) ^ 4 * (2 : ℝ) ^ (c * Nat.logStar N) :=
              mul_le_mul (mul_le_mul h1_N2 h2_4 (by positivity) (by positivity))
                h2pow_ge1 (by positivity) (by positivity)
      have hcoef_nn : 0 ≤ 9 * A_J + 10 / Real.log 2 := by positivity
      calc (9 * (truncIndex t N : ℝ) + 10) * Real.log (N : ℝ)
          ≤ ((9 * A_J + 10 / Real.log 2) * Real.log (N : ℝ)) * Real.log (N : ℝ) :=
            mul_le_mul_of_nonneg_right ho_real (by positivity)
        _ = ((9 * A_J + 10 / Real.log 2) * 1) * (Real.log (N : ℝ)) ^ 2 := by ring
        _ ≤ ((9 * A_J + 10 / Real.log 2) * (1 / Real.log 2)) * F :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1_div2 hcoef_nn) hF_ge
              (by positivity) (by positivity)
    calc _ ≤ (2 * A_J * K_M) * F + (A_J * K_M ^ 2) * F + (K_M * K_logNM) * F +
            (6 * A_J + 16 / Real.log 2) * F +
            ((9 * A_J + 10 / Real.log 2) * (1 / Real.log 2)) * F :=
          add_le_add (add_le_add (add_le_add (add_le_add htermA htermM) htermD) htermS) htermO
      _ = C_bit * F := by dsimp only [C_bit]; ring

private lemma two_pow_logStar_le_mul_log {N : ℕ} (hN : 3 ≤ N) :
    ((2 : ℝ) ^ (Nat.logStar N)) ≤ (16 / Real.log 2) * Real.log (N : ℝ) := by
  have hstar : Nat.logStar N ≤ Nat.clog 2 (Nat.clog 2 N) + 2 := by
    set u := Nat.clog 2 (Nat.clog 2 N)
    rw [Nat.logStar_le_iff]
    calc N ≤ 2 ^ (2 ^ u) :=
          (Nat.le_pow_clog Nat.one_lt_two N).trans
            (Nat.pow_le_pow_right Nat.two_pos (Nat.le_pow_clog Nat.one_lt_two _))
      _ ≤ 2 ^ (2 ^ Nat.twoTower u) :=
          Nat.pow_le_pow_right Nat.two_pos
            (Nat.pow_le_pow_right Nat.two_pos (Nat.lt_twoTower u).le)
      _ = Nat.twoTower (u + 2) := by rw [Nat.twoTower_succ, Nat.twoTower_succ]
  have hm_ge2 : 2 ≤ Nat.clog 2 N := by
    by_contra hlt
    have hle1 : Nat.clog 2 N ≤ 1 := by omega
    rw [Nat.clog_le_iff_le_pow (by decide)] at hle1
    omega
  have h2u_le : 2 ^ Nat.clog 2 (Nat.clog 2 N) ≤ 2 * Nat.clog 2 N := by
    set m := Nat.clog 2 N
    have hu_pos : 1 ≤ Nat.clog 2 m :=
      Nat.succ_le_iff.mpr (Nat.clog_pos (by decide) (by omega))
    have hlt : 2 ^ (Nat.clog 2 m - 1) < m := by
      by_contra hge
      push Not at hge
      have := (Nat.clog_le_iff_le_pow (by decide)).mpr hge
      omega
    have hpow : 2 ^ Nat.clog 2 m = 2 * 2 ^ (Nat.clog 2 m - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hu_pos, pow_succ']
    omega
  have h2star_nat : 2 ^ Nat.logStar N ≤ 8 * Nat.clog 2 N := by
    calc 2 ^ Nat.logStar N ≤ 2 ^ (Nat.clog 2 (Nat.clog 2 N) + 2) :=
          Nat.pow_le_pow_right (by decide) hstar
      _ = 4 * 2 ^ Nat.clog 2 (Nat.clog 2 N) := by rw [pow_add]; ring
      _ ≤ 4 * (2 * Nat.clog 2 N) := Nat.mul_le_mul_left 4 h2u_le
      _ = 8 * Nat.clog 2 N := by ring
  have hclog_real : (Nat.clog 2 N : ℝ) ≤ (2 / Real.log 2) * Real.log (N : ℝ) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlt : 2 ^ (Nat.clog 2 N - 1) < N := by
      by_contra hge
      push Not at hge
      have := (Nat.clog_le_iff_le_pow (by decide)).mpr hge
      omega
    have hpow_r : ((2 ^ (Nat.clog 2 N - 1) : ℕ) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast le_of_lt hlt
    have hlog_le := Real.log_le_log (by positivity) hpow_r
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_sub (by omega : 1 ≤ Nat.clog 2 N),
      Nat.cast_one] at hlog_le
    have hdiv : (Nat.clog 2 N : ℝ) - 1 ≤ Real.log (N : ℝ) / Real.log 2 :=
      (le_div_iff₀ hlog2).mpr hlog_le
    have hlogN : Real.log 2 ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ N))
    have h1 : (1 : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := (one_le_div hlog2).mpr hlogN
    have : Real.log (N : ℝ) / Real.log 2 + Real.log (N : ℝ) / Real.log 2 =
        (2 / Real.log 2) * Real.log (N : ℝ) := by ring
    linarith
  have hcast : ((2 : ℝ) ^ Nat.logStar N) ≤ 8 * (Nat.clog 2 N : ℝ) := by
    exact_mod_cast h2star_nat
  calc ((2 : ℝ) ^ Nat.logStar N) ≤ 8 * (Nat.clog 2 N : ℝ) := hcast
    _ ≤ 8 * ((2 / Real.log 2) * Real.log (N : ℝ)) := by gcongr
    _ = (16 / Real.log 2) * Real.log (N : ℝ) := by ring

private lemma log_pow_le_rpow_eps {x ε : ℝ} (hx : 1 ≤ x) (hε : 0 < ε) (k : ℕ) (hk : 1 ≤ k) :
    (Real.log x) ^ k ≤ ((k : ℝ) / ε) ^ k * x ^ ε := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  set δ : ℝ := ε / (k : ℝ)
  have hδ_pos : 0 < δ := div_pos hε hk_pos
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hlog_rpow : δ * Real.log x ≤ x ^ δ := by
    rw [← Real.log_rpow hx_pos]
    have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos δ)
    linarith
  have hlog_le : Real.log x ≤ ((k : ℝ) / ε) * x ^ δ := by
    have hinv : 1 / δ = (k : ℝ) / ε := one_div_div ε (k : ℝ)
    rw [← hinv, one_div_mul_eq_div, le_div_iff₀ hδ_pos, mul_comm]
    exact hlog_rpow
  calc (Real.log x) ^ k
      ≤ (((k : ℝ) / ε) * x ^ δ) ^ k :=
        pow_le_pow_left₀ (Real.log_nonneg hx) hlog_le k
    _ = ((k : ℝ) / ε) ^ k * (x ^ δ) ^ k := mul_pow _ _ k
    _ = ((k : ℝ) / ε) ^ k * x ^ ε := by
        rw [← Real.rpow_natCast (x ^ δ) k, ← Real.rpow_mul (le_of_lt hx_pos)]
        dsimp only [δ]
        rw [div_mul_cancel₀ ε (ne_of_gt hk_pos)]

/-- **Abstract `O(N^{1 + ε})` Ring & `O(N^{2 + ε})` Bit Complexity Corollaries
(`unit-fractions-calc-time.tex:135-138, 925`)**: for every `t ≥ 2`, `c : ℕ`, and `ε > 0`, the ring
operations are `O(N^{1 + ε})` and the bit operations are `O(N^{2 + ε})`. -/
theorem thm_extract_coeff_rpow_eps {t : ℕ} (ht : 2 ≤ t) (c : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ((fun N : ℕ ↦ table21RingOps c N (runAlgorithm2 t N).trace)
      =O[atTop] fun N : ℕ ↦ (N : ℝ) ^ ((1 : ℝ) + ε)) ∧
    ((fun N : ℕ ↦ table21BitOps c N (runAlgorithm2 t N).trace)
      =O[atTop] fun N : ℕ ↦ (N : ℝ) ^ ((2 : ℝ) + ε)) := by
  rcases thm_extract_coeff ht with ⟨_, _, _, _, _, _, hring, hbit⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdom_ring : (fun N : ℕ ↦ (N : ℝ) * (Real.log (N : ℝ)) ^ 2 *
      (2 : ℝ) ^ (c * Nat.logStar N)) =O[atTop]
      (fun N : ℕ ↦ (N : ℝ) ^ ((1 : ℝ) + ε)) := by
    rw [Asymptotics.isBigO_iff]
    set K_c : ℝ := (16 / Real.log 2) ^ c * (((c + 2 : ℕ) : ℝ) / ε) ^ (c + 2)
    refine ⟨K_c, Filter.eventually_atTop.mpr ⟨3, fun N hN ↦ ?_⟩⟩
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have hstar := two_pow_logStar_le_mul_log hN
    have hpow_c : (2 : ℝ) ^ (c * Nat.logStar N) ≤
        (16 / Real.log 2) ^ c * (Real.log (N : ℝ)) ^ c := by
      rw [mul_comm c, pow_mul, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hstar c
    have hlog_eps := log_pow_le_rpow_eps hN1 hε (c + 2) (by omega)
    have hlhs_nn : 0 ≤ (N : ℝ) * (Real.log (N : ℝ)) ^ 2 * (2 : ℝ) ^ (c * Nat.logStar N) := by
      positivity
    have hrhs_nn : 0 ≤ (N : ℝ) ^ ((1 : ℝ) + ε) := Real.rpow_nonneg (by positivity) _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlhs_nn, abs_of_nonneg hrhs_nn]
    calc (N : ℝ) * (Real.log (N : ℝ)) ^ 2 * (2 : ℝ) ^ (c * Nat.logStar N)
        ≤ (N : ℝ) * (Real.log (N : ℝ)) ^ 2 *
            ((16 / Real.log 2) ^ c * (Real.log (N : ℝ)) ^ c) := by gcongr
      _ = (16 / Real.log 2) ^ c * (N : ℝ) * (Real.log (N : ℝ)) ^ (c + 2) := by
          rw [pow_add]; ring
      _ ≤ (16 / Real.log 2) ^ c * (N : ℝ) *
            ((((c + 2 : ℕ) : ℝ) / ε) ^ (c + 2) * (N : ℝ) ^ ε) := by gcongr
      _ = K_c * ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ ε) := by
          rw [Real.rpow_one]; dsimp only [K_c]; ring
      _ = K_c * (N : ℝ) ^ ((1 : ℝ) + ε) := by
          rw [← Real.rpow_add (by positivity)]
  have hdom_bit : (fun N : ℕ ↦ (N : ℝ) ^ 2 * (Real.log (N : ℝ)) ^ 4 *
      (2 : ℝ) ^ (c * Nat.logStar N)) =O[atTop]
      (fun N : ℕ ↦ (N : ℝ) ^ ((2 : ℝ) + ε)) := by
    rw [Asymptotics.isBigO_iff]
    set K_c : ℝ := (16 / Real.log 2) ^ c * (((c + 4 : ℕ) : ℝ) / ε) ^ (c + 4)
    refine ⟨K_c, Filter.eventually_atTop.mpr ⟨3, fun N hN ↦ ?_⟩⟩
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have hstar := two_pow_logStar_le_mul_log hN
    have hpow_c : (2 : ℝ) ^ (c * Nat.logStar N) ≤
        (16 / Real.log 2) ^ c * (Real.log (N : ℝ)) ^ c := by
      rw [mul_comm c, pow_mul, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hstar c
    have hlog_eps := log_pow_le_rpow_eps hN1 hε (c + 4) (by omega)
    have hlhs_nn : 0 ≤ (N : ℝ) ^ 2 * (Real.log (N : ℝ)) ^ 4 * (2 : ℝ) ^ (c * Nat.logStar N) := by
      positivity
    have hrhs_nn : 0 ≤ (N : ℝ) ^ ((2 : ℝ) + ε) := Real.rpow_nonneg (by positivity) _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlhs_nn, abs_of_nonneg hrhs_nn]
    calc (N : ℝ) ^ 2 * (Real.log (N : ℝ)) ^ 4 * (2 : ℝ) ^ (c * Nat.logStar N)
        ≤ (N : ℝ) ^ 2 * (Real.log (N : ℝ)) ^ 4 *
            ((16 / Real.log 2) ^ c * (Real.log (N : ℝ)) ^ c) := by gcongr
      _ = (16 / Real.log 2) ^ c * (N : ℝ) ^ 2 * (Real.log (N : ℝ)) ^ (c + 4) := by
          rw [pow_add]; ring
      _ ≤ (16 / Real.log 2) ^ c * (N : ℝ) ^ 2 *
            ((((c + 4 : ℕ) : ℝ) / ε) ^ (c + 4) * (N : ℝ) ^ ε) := by gcongr
      _ = K_c * ((N : ℝ) ^ (2 : ℝ) * (N : ℝ) ^ ε) := by
          rw [show (N : ℝ) ^ (2 : ℝ) = (N : ℝ) ^ (2 : ℕ) by norm_cast]
          dsimp only [K_c]; ring
      _ = K_c * (N : ℝ) ^ ((2 : ℝ) + ε) := by
          rw [← Real.rpow_add (by positivity)]
  exact ⟨(hring c).trans hdom_ring, (hbit c).trans hdom_bit⟩

/-- **Remark 6.1 (`unit-fractions-calc-time.tex:838-858`)**: asymptotic comparison between the
outer-loop phase (`runAlgorithm2Loop`, computing numerator and denominator plus overhead) and the
division phase (`runAlgorithm2Div`):
1. In bit operations, the outer loop + overhead costs `O(N (log N)^5 2^{c log* N})` (roughly a
   factor `N` smaller than the `N^2 (log N)^4 2^{c log* N}` division bound);
2. In ring operations, the division phase costs `O(N log N 2^{c log* N})`, whereas the outer-loop
   phase requires `Ω(N (log N)^2 2^{c log* N})` (taking the asymptotically leading role by a factor
   `log N`). -/
theorem rem_cost_comparison {t : ℕ} (ht : 2 ≤ t) (c : ℕ) :
    ((fun N : ℕ ↦ table21BitOps c N (runAlgorithm2Loop t N).2.2)
      =O[atTop] fun N : ℕ ↦
        (N : ℝ) * (Real.log (N : ℝ)) ^ 5 * (2 : ℝ) ^ (c * Nat.logStar N)) ∧
    ((fun N : ℕ ↦
        let loopOut := runAlgorithm2Loop t N
        table21RingOps c N (runAlgorithm2Div N loopOut.1 loopOut.2.1).trace)
      =O[atTop] fun N : ℕ ↦
        (N : ℝ) * Real.log (N : ℝ) * (2 : ℝ) ^ (c * Nat.logStar N)) ∧
    (∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ N : ℕ in atTop,
      c₀ * ((N : ℝ) * (Real.log (N : ℝ)) ^ 2 * (2 : ℝ) ^ (c * Nat.logStar N)) ≤
        table21RingOps c N (runAlgorithm2Loop t N).2.2) := by
  rcases alg2_trace_bounds ht with ⟨C_bits, hC_bits_pos, htr⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogt : 0 < Real.log (t : ℝ) := Real.log_pos (by exact_mod_cast ht)
  set A_J : ℝ := 1 / Real.log (t : ℝ) + 2 / Real.log 2
  have hAJ_pos : 0 < A_J := by positivity
  set K_M : ℝ := 1 / (2 * Real.log 2 * Real.log (t : ℝ)) + C_bits / Real.log 2 +
    1 / (Real.log 2) ^ 2 + 2
  have hKM_pos : 0 < K_M := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [Asymptotics.isBigO_iff]
    set C_loop : ℝ := 2 * A_J * K_M + A_J * K_M ^ 2 + (6 * A_J + 10 / Real.log 2) +
      (9 * A_J + 10 / Real.log 2)
    refine ⟨C_loop, Filter.eventually_atTop.mpr ⟨4, fun N hN ↦ ?_⟩⟩
    have hN2 : 2 ≤ N := by omega
    rcases htr N hN2 with ⟨_, _, _, _, _, _, _, _, hdL, hmL, _, haL, hsL, hoL, hML_raw⟩
    have hlogN_ge1 : (1 : ℝ) ≤ Real.log (N : ℝ) := one_le_log_of_four_le hN
    have hlogN : Real.log 2 ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hN2)
    have h2pow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (c * Nat.logStar N) := one_le_pow₀ (by norm_num)
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have hJ_log : (truncIndex t N : ℝ) ≤ A_J * Real.log (N : ℝ) := by
      have habs := (abs_le.mp (abs_truncIndex_sub_logb_le_two ht (by omega : 1 ≤ N))).2
      rw [Real.logb] at habs
      have h2 : (2 : ℝ) ≤ (2 / Real.log 2) * Real.log (N : ℝ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]; linarith
      have hexp : A_J * Real.log (N : ℝ) =
          Real.log (N : ℝ) / Real.log (t : ℝ) + (2 / Real.log 2) * Real.log (N : ℝ) := by
        dsimp only [A_J]; ring
      rw [hexp]
      linarith
    set M_L : ℝ := ((max 1 (runAlgorithm2Loop t N).2.2.maxOperandBits : ℕ) : ℝ)
    rcases operand_bits_and_log_bound ht hN hC_bits_pos hML_raw with ⟨_, hML_le, hlogML_le⟩
    set G := (N : ℝ) * (Real.log (N : ℝ)) ^ 5 * (2 : ℝ) ^ (c * Nat.logStar N)
    have hbitL_nn : 0 ≤ table21BitOps c N (runAlgorithm2Loop t N).2.2 := by
      unfold table21BitOps; positivity
    have hG_nn : 0 ≤ G := by positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hbitL_nn, abs_of_nonneg hG_nn]
    have hdL_r : ((runAlgorithm2Loop t N).2.2.countD : ℝ) = 0 := by exact_mod_cast hdL
    have hmL_r : ((runAlgorithm2Loop t N).2.2.countM : ℝ) = (truncIndex t N : ℝ) := by
      exact_mod_cast hmL
    have hoL_r : ((runAlgorithm2Loop t N).2.2.countO : ℝ) =
        9 * (truncIndex t N : ℝ) + 10 := by exact_mod_cast hoL
    unfold table21BitOps
    dsimp only
    rw [hdL_r, hmL_r, hoL_r, max_eq_right hlogN_ge1, zero_mul, add_zero]
    have ha_r : ((runAlgorithm2Loop t N).2.2.countA : ℝ) ≤ 2 * A_J * Real.log (N : ℝ) := by
      have : ((runAlgorithm2Loop t N).2.2.countA : ℝ) ≤ 2 * (truncIndex t N : ℝ) := by
        exact_mod_cast haL
      linarith
    have hs_r : ((runAlgorithm2Loop t N).2.2.countS : ℝ) ≤
        (6 * A_J + 10 / Real.log 2) * Real.log (N : ℝ) := by
      have h1 : ((runAlgorithm2Loop t N).2.2.countS : ℝ) ≤ 6 * (truncIndex t N : ℝ) + 10 := by
        exact_mod_cast hsL
      have h10 : (10 : ℝ) ≤ (10 / Real.log 2) * Real.log (N : ℝ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]; linarith
      rw [add_mul, mul_assoc]
      linarith
    have ho_r : 9 * (truncIndex t N : ℝ) + 10 ≤
        (9 * A_J + 10 / Real.log 2) * Real.log (N : ℝ) := by
      have h10 : (10 : ℝ) ≤ (10 / Real.log 2) * Real.log (N : ℝ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]; linarith
      rw [add_mul, mul_assoc]
      linarith
    have hpow3_5 : (Real.log (N : ℝ)) ^ 3 ≤ (Real.log (N : ℝ)) ^ 5 :=
      pow_le_pow_right₀ hlogN_ge1 (by decide)
    have hpow1_5 : Real.log (N : ℝ) ≤ (Real.log (N : ℝ)) ^ 5 := by
      simpa only [pow_one] using pow_le_pow_right₀ hlogN_ge1 (by decide : 1 ≤ 5)
    have hpow2_5 : (Real.log (N : ℝ)) ^ 2 ≤ (Real.log (N : ℝ)) ^ 5 :=
      pow_le_pow_right₀ hlogN_ge1 (by decide)
    have h1 : ((runAlgorithm2Loop t N).2.2.countA : ℝ) * ((N : ℝ) * M_L) ≤
        (2 * A_J * K_M) * G := by
      calc ((runAlgorithm2Loop t N).2.2.countA : ℝ) * ((N : ℝ) * M_L)
          ≤ (2 * A_J * Real.log (N : ℝ)) * ((N : ℝ) * (K_M * (Real.log (N : ℝ)) ^ 2)) := by gcongr
        _ = (2 * A_J * K_M) * ((N : ℝ) * (Real.log (N : ℝ)) ^ 3 * 1) := by ring
        _ ≤ (2 * A_J * K_M) * G := by dsimp only [G]; gcongr
    have h2 : (truncIndex t N : ℝ) *
        (((N : ℝ) * Real.log (N : ℝ) * (2 : ℝ) ^ (c * Nat.logStar N)) *
          (M_L * max 1 (Real.log M_L))) ≤ (A_J * K_M ^ 2) * G := by
      calc (truncIndex t N : ℝ) *
              (((N : ℝ) * Real.log (N : ℝ) * (2 : ℝ) ^ (c * Nat.logStar N)) *
                (M_L * max 1 (Real.log M_L)))
          ≤ (A_J * Real.log (N : ℝ)) *
              (((N : ℝ) * Real.log (N : ℝ) * (2 : ℝ) ^ (c * Nat.logStar N)) *
                ((K_M * (Real.log (N : ℝ)) ^ 2) * (K_M * Real.log (N : ℝ)))) := by gcongr
        _ = (A_J * K_M ^ 2) * G := by dsimp only [G]; ring
    have h3 : ((runAlgorithm2Loop t N).2.2.countS : ℝ) * (N : ℝ) ≤
        (6 * A_J + 10 / Real.log 2) * G := by
      calc ((runAlgorithm2Loop t N).2.2.countS : ℝ) * (N : ℝ)
          ≤ ((6 * A_J + 10 / Real.log 2) * Real.log (N : ℝ)) * (N : ℝ) := by gcongr
        _ = (6 * A_J + 10 / Real.log 2) * ((N : ℝ) * Real.log (N : ℝ) * 1) := by ring
        _ ≤ (6 * A_J + 10 / Real.log 2) * G := by dsimp only [G]; gcongr
    have h4 : (9 * (truncIndex t N : ℝ) + 10) * Real.log (N : ℝ) ≤
        (9 * A_J + 10 / Real.log 2) * G := by
      calc (9 * (truncIndex t N : ℝ) + 10) * Real.log (N : ℝ)
          ≤ ((9 * A_J + 10 / Real.log 2) * Real.log (N : ℝ)) * Real.log (N : ℝ) := by gcongr
        _ = (9 * A_J + 10 / Real.log 2) * (1 * (Real.log (N : ℝ)) ^ 2 * 1) := by ring
        _ ≤ (9 * A_J + 10 / Real.log 2) * G := by dsimp only [G]; gcongr
    calc _ ≤ (2 * A_J * K_M) * G + (A_J * K_M ^ 2) * G +
            (6 * A_J + 10 / Real.log 2) * G + (9 * A_J + 10 / Real.log 2) * G :=
          add_le_add (add_le_add (add_le_add h1 h2) h3) h4
      _ = C_loop * G := by dsimp only [C_loop]; ring
  · rw [Asymptotics.isBigO_iff]
    refine ⟨4 + 1 / Real.log 2, Filter.eventually_atTop.mpr ⟨2, fun N hN ↦ ?_⟩⟩
    have hlogN : Real.log 2 ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hN)
    have h2pow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (c * Nat.logStar N) := one_le_pow₀ (by norm_num)
    have h1_log : (1 : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := (one_le_div hlog2).mpr hlogN
    rcases runAlgorithm2Div_trace_counts N (runAlgorithm2Loop t N).1 (runAlgorithm2Loop t N).2.1
      with ⟨hdD, hmD, haD⟩
    dsimp only [table21RingOps]
    rw [haD, hmD, hdD]
    push_cast
    rw [zero_mul, zero_mul, zero_add, zero_add, one_mul]
    set D_ring := (N : ℝ) * Real.log (N : ℝ) * (2 : ℝ) ^ (c * Nat.logStar N)
    simp only [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 4 * D_ring + (N : ℝ)),
      abs_of_nonneg (by positivity : 0 ≤ D_ring)]
    have hN_le : (N : ℝ) ≤ (1 / Real.log 2) * D_ring := by
      calc (N : ℝ) = (N : ℝ) * 1 * 1 := by ring
        _ ≤ (N : ℝ) * (Real.log (N : ℝ) / Real.log 2) * (2 : ℝ) ^ (c * Nat.logStar N) := by gcongr
        _ = (1 / Real.log 2) * D_ring := by dsimp only [D_ring]; ring
    rw [add_mul]
    linarith
  · refine ⟨1 / (2 * Real.log (t : ℝ)), by positivity,
      Filter.eventually_atTop.mpr ⟨t ^ 4, fun N hN ↦ ?_⟩⟩
    have hN2 : 2 ≤ N := by
      have : 2 ^ 4 ≤ t ^ 4 := Nat.pow_le_pow_left ht 4
      omega
    rcases htr N hN2 with ⟨_, _, _, _, _, _, _, _, hdL, hmL, _⟩
    have habs_lo := (abs_le.mp (abs_truncIndex_sub_logb_le_two ht (by omega : 1 ≤ N))).1
    have hlogb_ge4 : (4 : ℝ) ≤ Real.logb (t : ℝ) (N : ℝ) := by
      have ht_gt1 : (1 : ℝ) < (t : ℝ) := by exact_mod_cast ht
      have hself : Real.logb (t : ℝ) (t : ℝ) = 1 := by
        rw [Real.logb, div_self (ne_of_gt hlogt)]
      have hpow : (t : ℝ) ^ 4 ≤ (N : ℝ) := by exact_mod_cast hN
      have := Real.logb_le_logb_of_le ht_gt1 (by positivity) hpow
      rwa [Real.logb_pow, hself, mul_one, Nat.cast_ofNat] at this
    have hJ_ge : (1 / (2 * Real.log (t : ℝ))) * Real.log (N : ℝ) ≤ (truncIndex t N : ℝ) := by
      have hhalf : (1 / 2 : ℝ) * Real.logb (t : ℝ) (N : ℝ) ≤ Real.logb (t : ℝ) (N : ℝ) - 2 := by
        linarith
      have hrew : (1 / 2 : ℝ) * Real.logb (t : ℝ) (N : ℝ) =
          (1 / (2 * Real.log (t : ℝ))) * Real.log (N : ℝ) := by
        rw [Real.logb]
        ring
      linarith
    unfold table21RingOps
    rw [hdL, hmL]
    push_cast
    rw [zero_mul, add_zero]
    have hA_nn : 0 ≤ ((runAlgorithm2Loop t N).2.2.countA : ℝ) * (N : ℝ) := by positivity
    have hM_ge : (1 / (2 * Real.log (t : ℝ))) *
        ((N : ℝ) * (Real.log (N : ℝ)) ^ 2 * (2 : ℝ) ^ (c * Nat.logStar N)) ≤
        (truncIndex t N : ℝ) *
          ((N : ℝ) * Real.log (N : ℝ) * (2 : ℝ) ^ (c * Nat.logStar N)) := by
      calc (1 / (2 * Real.log (t : ℝ))) *
              ((N : ℝ) * (Real.log (N : ℝ)) ^ 2 * (2 : ℝ) ^ (c * Nat.logStar N))
          = ((1 / (2 * Real.log (t : ℝ))) * Real.log (N : ℝ)) *
              ((N : ℝ) * Real.log (N : ℝ) * (2 : ℝ) ^ (c * Nat.logStar N)) := by ring
        _ ≤ (truncIndex t N : ℝ) *
              ((N : ℝ) * Real.log (N : ℝ) * (2 : ℝ) ^ (c * Nat.logStar N)) := by gcongr
    linarith

/-- **Remark 6.2 (`\label{rem:space}`, `unit-fractions-calc-time.tex:864-874`)**: Algorithm 2
maintains `7` allocated polynomial registers (`O(N)` units of memory), and the combined bit-size
required to store all live loop and output registers is `O(N^2)` bits. -/
theorem rem_space {t : ℕ} (ht : 2 ≤ t) :
    (∀ N : ℕ, 2 ≤ N → (runAlgorithm2 t N).trace.peakSeriesRegs = 7) ∧
    ((fun N : ℕ ↦
        let loopOut := runAlgorithm2Loop t N
        (seriesTotalBits (runAlgorithm2 t N).result +
          seriesTotalBits loopOut.1 +
          seriesTotalBits loopOut.2.1 +
          5 * N * max 1 loopOut.2.2.maxOperandBits : ℕ) : ℕ → ℝ)
      =O[atTop] fun N : ℕ ↦ (N : ℝ) ^ 2) := by
  rcases alg2_trace_bounds ht with ⟨C_bits, hC_bits_pos, htr⟩
  rcases exists_const_lt_one_gSeq_bitLength ht with ⟨c_out, hc0, _, B_out, hB_out, hout_bits⟩
  refine ⟨fun N hN ↦ (htr N hN).2.2.2.2.2.2.1, ?_⟩
  rw [Asymptotics.isBigO_iff]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogt : 0 < Real.log (t : ℝ) := Real.log_pos (by exact_mod_cast ht)
  set K_M : ℝ := 1 / (2 * Real.log 2 * Real.log (t : ℝ)) + C_bits / Real.log 2 + 1
  refine ⟨(c_out + B_out + 1) + 28 * K_M, Filter.eventually_atTop.mpr ⟨2, fun N hN ↦ ?_⟩⟩
  have hM_tr_raw := (htr N hN).2.2.2.2.2.2.2.1
  have hout_total : (seriesTotalBits (runAlgorithm2 t N).result : ℝ) ≤
      (c_out + B_out + 1) * (N : ℝ) ^ 2 := by
    have hmax_out : ((max 1 (seriesMaxBits (runAlgorithm2 t N).result) : ℕ) : ℝ) ≤
        (c_out + B_out + 1) * (N : ℝ) := by
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
      by_cases hgt : 1 ≤ seriesMaxBits (runAlgorithm2 t N).result
      · rw [Nat.max_eq_right hgt]
        have hsup : seriesMaxBits (runAlgorithm2 t N).result ≤
            Nat.floor (c_out * (N : ℝ) + B_out) + 1 := by
          rw [seriesMaxBits_le_iff]
          intro i
          rw [runAlgorithm2_result_eq ht N i]
          have hb := hout_bits N i.val i.isLt
          exact le_trans (Nat.le_floor hb) (Nat.le_succ _)
        have hfl : (Nat.floor (c_out * (N : ℝ) + B_out) : ℝ) ≤ c_out * (N : ℝ) + B_out :=
          Nat.floor_le (by positivity)
        have hcast : (seriesMaxBits (runAlgorithm2 t N).result : ℝ) ≤
            (Nat.floor (c_out * (N : ℝ) + B_out) : ℝ) + 1 := by exact_mod_cast hsup
        nlinarith
      · rw [Nat.max_eq_left (by omega), Nat.cast_one]
        nlinarith
    have h1 : (seriesTotalBits (runAlgorithm2 t N).result : ℝ) ≤
        (N : ℝ) * ((max 1 (seriesMaxBits (runAlgorithm2 t N).result) : ℕ) : ℝ) := by
      exact_mod_cast seriesTotalBits_le_mul_max (runAlgorithm2 t N).result
    calc (seriesTotalBits (runAlgorithm2 t N).result : ℝ)
        ≤ (N : ℝ) * ((c_out + B_out + 1) * (N : ℝ)) :=
          le_trans h1 (mul_le_mul_of_nonneg_left hmax_out (by positivity))
      _ = (c_out + B_out + 1) * (N : ℝ) ^ 2 := by ring
  have hlog_sq_le_4N : (Real.log (N : ℝ)) ^ 2 ≤ 4 * (N : ℝ) := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have h1 := log_pow_le_rpow_eps hN1 (by norm_num : (0 : ℝ) < 1) 2 (by decide)
    norm_num at h1
    simpa only [Real.rpow_one] using h1
  set M_tr := (runAlgorithm2 t N).trace.maxOperandBits
  have hMtr_le_N : ((max 1 M_tr : ℕ) : ℝ) ≤ (4 * K_M) * (N : ℝ) := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have hlogN_le_N : Real.log (N : ℝ) ≤ (N : ℝ) := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (N : ℝ))
      linarith
    have hlog2_lt1 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hC_le : C_bits ≤ C_bits / Real.log 2 := by
      rw [le_div_iff₀ hlog2]; exact mul_le_of_le_one_right (by positivity) hlog2_lt1
    by_cases hgt : 1 ≤ M_tr
    · rw [Nat.max_eq_right hgt]
      have h1 : (Real.log (N : ℝ)) ^ 2 / (2 * Real.log 2 * Real.log (t : ℝ)) ≤
          (4 / (2 * Real.log 2 * Real.log (t : ℝ))) * (N : ℝ) := by
        rw [div_eq_inv_mul]
        calc (2 * Real.log 2 * Real.log (t : ℝ))⁻¹ * (Real.log (N : ℝ)) ^ 2
            ≤ (2 * Real.log 2 * Real.log (t : ℝ))⁻¹ * (4 * (N : ℝ)) := by gcongr
          _ = (4 / (2 * Real.log 2 * Real.log (t : ℝ))) * (N : ℝ) := by ring
      have h2 : C_bits * Real.log (N : ℝ) ≤ (4 * (C_bits / Real.log 2)) * (N : ℝ) := by
        nlinarith
      have hexpK : (4 * K_M) * (N : ℝ) =
          (4 / (2 * Real.log 2 * Real.log (t : ℝ))) * (N : ℝ) +
            (4 * (C_bits / Real.log 2)) * (N : ℝ) + 4 * (N : ℝ) := by
        dsimp only [K_M]; ring
      rw [hexpK]
      linarith
    · rw [Nat.max_eq_left (by omega), Nat.cast_one]
      have hexpK : (4 * K_M) * (N : ℝ) =
          4 * ((1 / (2 * Real.log 2 * Real.log (t : ℝ)) + C_bits / Real.log 2) * (N : ℝ)) +
            4 * (N : ℝ) := by
        dsimp only [K_M]; ring
      have : 0 ≤ (1 / (2 * Real.log 2 * Real.log (t : ℝ)) + C_bits / Real.log 2) * (N : ℝ) := by
        positivity
      rw [hexpK]
      linarith
  set loopOut := runAlgorithm2Loop t N
  rcases alg2_loopOut_bits_le_trace t N with ⟨hsub1, hsub2, hsub3⟩
  have hrest_nat : seriesTotalBits loopOut.1 + seriesTotalBits loopOut.2.1 +
      5 * N * max 1 loopOut.2.2.maxOperandBits ≤ 7 * N * max 1 M_tr := by
    have h1 : seriesTotalBits loopOut.1 ≤ N * max 1 M_tr :=
      le_trans (seriesTotalBits_le_mul_max loopOut.1)
        (Nat.mul_le_mul_left N (max_le_max (le_refl 1) hsub1))
    have h2 : seriesTotalBits loopOut.2.1 ≤ N * max 1 M_tr :=
      le_trans (seriesTotalBits_le_mul_max loopOut.2.1)
        (Nat.mul_le_mul_left N (max_le_max (le_refl 1) hsub2))
    have h3 : 5 * N * max 1 loopOut.2.2.maxOperandBits ≤ 5 * N * max 1 M_tr :=
      Nat.mul_le_mul_left (5 * N) (max_le_max (le_refl 1) hsub3)
    calc seriesTotalBits loopOut.1 + seriesTotalBits loopOut.2.1 +
            5 * N * max 1 loopOut.2.2.maxOperandBits
        ≤ N * max 1 M_tr + N * max 1 M_tr + 5 * N * max 1 M_tr :=
          Nat.add_le_add (Nat.add_le_add h1 h2) h3
      _ = 7 * N * max 1 M_tr := by ring
  have hrest_real : ((seriesTotalBits loopOut.1 + seriesTotalBits loopOut.2.1 +
      5 * N * max 1 loopOut.2.2.maxOperandBits : ℕ) : ℝ) ≤ (28 * K_M) * (N : ℝ) ^ 2 := by
    have hcast : ((seriesTotalBits loopOut.1 + seriesTotalBits loopOut.2.1 +
        5 * N * max 1 loopOut.2.2.maxOperandBits : ℕ) : ℝ) ≤
        7 * (N : ℝ) * ((max 1 M_tr : ℕ) : ℝ) := by exact_mod_cast hrest_nat
    calc ((seriesTotalBits loopOut.1 + seriesTotalBits loopOut.2.1 +
            5 * N * max 1 loopOut.2.2.maxOperandBits : ℕ) : ℝ)
        ≤ 7 * (N : ℝ) * ((max 1 M_tr : ℕ) : ℝ) := hcast
      _ ≤ 7 * (N : ℝ) * ((4 * K_M) * (N : ℝ)) := by gcongr
      _ = (28 * K_M) * (N : ℝ) ^ 2 := by ring
  have htot_nn : (0 : ℝ) ≤ ((seriesTotalBits (runAlgorithm2 t N).result +
      seriesTotalBits loopOut.1 + seriesTotalBits loopOut.2.1 +
      5 * N * max 1 loopOut.2.2.maxOperandBits : ℕ) : ℝ) := Nat.cast_nonneg _
  dsimp only
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg htot_nn,
    abs_of_nonneg (sq_nonneg (N : ℝ))]
  have hsplit : ((seriesTotalBits (runAlgorithm2 t N).result +
      seriesTotalBits loopOut.1 + seriesTotalBits loopOut.2.1 +
      5 * N * max 1 loopOut.2.2.maxOperandBits : ℕ) : ℝ) =
      (seriesTotalBits (runAlgorithm2 t N).result : ℝ) +
        ((seriesTotalBits loopOut.1 + seriesTotalBits loopOut.2.1 +
          5 * N * max 1 loopOut.2.2.maxOperandBits : ℕ) : ℝ) := by
    push_cast; ring
  rw [hsplit]
  calc (seriesTotalBits (runAlgorithm2 t N).result : ℝ) +
          ((seriesTotalBits loopOut.1 + seriesTotalBits loopOut.2.1 +
            5 * N * max 1 loopOut.2.2.maxOperandBits : ℕ) : ℝ)
      ≤ (c_out + B_out + 1) * (N : ℝ) ^ 2 + (28 * K_M) * (N : ℝ) ^ 2 :=
        add_le_add hout_total hrest_real
    _ = ((c_out + B_out + 1) + 28 * K_M) * (N : ℝ) ^ 2 := by ring

/-- Non-degenerate joint non-vacuity witness (`t = 3`, `r = 7`, `N = 12`): there are `2`
nonequivalent ternary compact Huffman codes of length `7`, and Algorithm 1, Algorithm 2, and
`extractCoeffsKaratsubaProg` all evaluate `g_3(5) = 7`. -/
theorem witness_nonvacuous_ternary :
    Nat.card (NonequivCompactHuffmanCode (Fin 3) 7) = 2 ∧
    (runAlgorithm1 3 12).result ⟨5, by decide⟩ = 7 ∧
    (runAlgorithm2 3 12).result ⟨5, by decide⟩ = 7 ∧
    ((extractCoeffsKaratsubaProg 3 12).eval Cslib.Query.ArithQuery.honest) ⟨5, by decide⟩ = 7 := by
  have hg3_3 : gSeq 3 3 = 2 := by
    have := congrArg (fun l ↦ l.getD 3 0) gSeq_three_oeis_A176485
    simpa using this
  have hg3_5 : gSeq 3 5 = 7 := by
    have := congrArg (fun l ↦ l.getD 5 0) gSeq_three_oeis_A176485
    simpa using this
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [card_nonequivCompactHuffmanCode_eq_fSeq (Fintype.card_fin 3) (by decide) 7,
      show (7 : ℕ) = 1 + 3 * (3 - 1) from rfl, fSeq_one_add_mul_sub_one 3 3, hg3_3]
  · rw [runAlgorithm1_result_eq (by decide) 12 ⟨5, by decide⟩, hg3_5]; rfl
  · rw [runAlgorithm2_result_eq (by decide) 12 ⟨5, by decide⟩, hg3_5]; rfl
  · rw [(extractCoeffsKaratsubaProg_spec (t := 3) (by decide)).1 12 ⟨5, by decide⟩, hg3_5]; rfl

end Papers.arxiv_1901_11343

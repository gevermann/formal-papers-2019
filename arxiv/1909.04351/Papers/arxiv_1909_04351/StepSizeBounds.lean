module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Licio Romao, Kostas Margellos, Giuseppe
   Notarstefano, Antonis Papachristodoulou, "Subgradient averaging for multi-agent optimisation
   with different constraint sets", arXiv:1909.04351v2, https://arxiv.org/abs/1909.04351. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1909_04351.Defs

/-!
# Step-Size Partial-Sum and Asymptotic Rate-Limit Bounds

This module establishes the step-size partial-sum estimates for `sqrtStepSize ηStep` and the
asymptotic rate-limit lemmas used in the `O(log k / √k)` convergence-rate analysis under standard
Lean axioms:

1. Square-root and harmonic partial-sum bounds (`sum_Icc_one_succ_eq_sum_range`,
   `sum_Icc_one_div_sqrt_succ_ge`, `stepSum_sqrtStepSize_ge`, `sum_Icc_one_div_le`,
   `sum_range_sqrtStepSize_sq_le`).
2. Asymptotic decay of `1 / √k`, `log k / √k`, and linear combinations thereof
   (`tendsto_one_div_sqrt_atTop`, `tendsto_log_div_sqrt_atTop`, `tendsto_rate_bound_zero`).

## Main declarations

* `sum_Icc_one_succ_eq_sum_range`: reindexing identity between `Icc 1 (N + 1)` and
  `range (N + 1)`.
* `sum_Icc_one_div_sqrt_succ_ge`, `stepSum_sqrtStepSize_ge`: square-root step-size sum lower
  bounds.
* `sum_Icc_one_div_le`, `sum_range_sqrtStepSize_sq_le`: harmonic and squared step-size sum upper
  bounds.
* `tendsto_one_div_sqrt_atTop`, `tendsto_log_div_sqrt_atTop`, `tendsto_rate_bound_zero`:
  convergence to `0` of `1 / √k`, `log k / √k`, and `B₁ / √k + B₂ * (log k / √k)`.

## Source correspondence

Formalizes the step-size partial-sum estimates and asymptotic rate-limit bounds used in
Section 3.2.2 (Theorem 2) and Appendix 7.6 of Romao, Margellos, Notarstefano, and
Papachristodoulou (`arXiv:1909.04351v2`).
-/

@[expose] public section

namespace Papers.arxiv_1909_04351

/-! ### 1. Elementary Harmonic and Square-Root Sum Bounds -/

section StepSizeSums

/-- Reindex a sum over `Finset.Icc 1 (N + 1)` to a sum over `Finset.range (N + 1)` via
`t ↦ t + 1`. -/
theorem sum_Icc_one_succ_eq_sum_range (g : ℕ → ℝ) (N : ℕ) :
    ∑ r ∈ Finset.Icc 1 (N + 1), g r = ∑ t ∈ Finset.range (N + 1), g (t + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 2), ih]
    exact (Finset.sum_range_succ (fun t ↦ g (t + 1)) (N + 1)).symm

/-- Lower bound `(2 - √2) * √k ≤ ∑ r ∈ Icc 1 k, 1 / √(r + 1)` for all `k : ℕ`. -/
theorem sum_Icc_one_div_sqrt_succ_ge (k : ℕ) :
    (2 - Real.sqrt 2) * Real.sqrt k ≤ ∑ r ∈ Finset.Icc 1 k, 1 / Real.sqrt ((r : ℝ) + 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have htele : ∀ m : ℕ, 1 ≤ m →
        ∑ r ∈ Finset.Icc 1 m, (Real.sqrt ((r : ℝ) + 2) - Real.sqrt ((r : ℝ) + 1)) =
          Real.sqrt ((m : ℝ) + 2) - Real.sqrt 2 := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih]
        push_cast
        rw [show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring,
          show (m : ℝ) + 1 + 2 = (m : ℝ) + 3 by ring]
        ring
    have hpt : ∀ r : ℕ,
        2 * (Real.sqrt ((r : ℝ) + 2) - Real.sqrt ((r : ℝ) + 1)) ≤
          1 / Real.sqrt ((r : ℝ) + 1) := by
      intro r
      set a : ℝ := Real.sqrt ((r : ℝ) + 2)
      set b : ℝ := Real.sqrt ((r : ℝ) + 1)
      have hb_pos : 0 < b := Real.sqrt_pos.mpr (by positivity)
      have hba : b ≤ a := Real.sqrt_le_sqrt (by linarith)
      have hdiff_mul : (a - b) * (a + b) = 1 := by
        have ha2 : a ^ 2 = (r : ℝ) + 2 := Real.sq_sqrt (by positivity)
        have hb2 : b ^ 2 = (r : ℝ) + 1 := Real.sq_sqrt (by positivity)
        nlinarith
      have hsub_le : a - b ≤ 1 / (2 * b) := by
        rw [le_div_iff₀ (by positivity), ← hdiff_mul]
        nlinarith [show 0 ≤ a - b from sub_nonneg.mpr hba]
      have hhalf : 2 * (1 / (2 * b)) = 1 / b := by
        field_simp [hb_pos.ne']
      linarith
    have hsum_tele : 2 * (Real.sqrt ((k : ℝ) + 2) - Real.sqrt 2) ≤
        ∑ r ∈ Finset.Icc 1 k, 1 / Real.sqrt ((r : ℝ) + 1) := by
      calc 2 * (Real.sqrt ((k : ℝ) + 2) - Real.sqrt 2)
          = ∑ r ∈ Finset.Icc 1 k,
              2 * (Real.sqrt ((r : ℝ) + 2) - Real.sqrt ((r : ℝ) + 1)) := by
            rw [← Finset.mul_sum, htele k hk]
        _ ≤ ∑ r ∈ Finset.Icc 1 k, 1 / Real.sqrt ((r : ℝ) + 1) :=
            Finset.sum_le_sum fun r _ ↦ hpt r
    set s2 : ℝ := Real.sqrt 2
    set sk : ℝ := Real.sqrt k
    have hs2_sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs2_nn : 0 ≤ s2 := Real.sqrt_nonneg 2
    have hs2_gt : 1 < s2 := by nlinarith
    have hs2_lt : s2 < 3 / 2 := by nlinarith
    have hsk_nn : 0 ≤ sk := Real.sqrt_nonneg k
    have hsk_sq : sk ^ 2 = (k : ℝ) := Real.sq_sqrt (Nat.cast_nonneg k)
    have h1_le_k : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h1_le_sk : 1 ≤ sk := Real.one_le_sqrt.mpr h1_le_k
    have hsk_le_k : sk ≤ (k : ℝ) := by nlinarith
    have hsq_bound : ((2 - s2) * sk + 2 * s2) ^ 2 ≤ (2 * Real.sqrt ((k : ℝ) + 2)) ^ 2 := by
      have hexp : ((2 - s2) * sk + 2 * s2) ^ 2 =
          (6 - 4 * s2) * (k : ℝ) + (8 * s2 - 8) * sk + 8 := by
        calc ((2 - s2) * sk + 2 * s2) ^ 2
            = (4 - 4 * s2 + s2 ^ 2) * sk ^ 2 + (8 * s2 - 4 * s2 ^ 2) * sk + 4 * s2 ^ 2 := by
              ring
          _ = (6 - 4 * s2) * (k : ℝ) + (8 * s2 - 8) * sk + 8 := by
              rw [hs2_sq, hsk_sq]; ring
      have hle1 : (8 * s2 - 8) * sk ≤ (8 * s2 - 8) * (k : ℝ) :=
        mul_le_mul_of_nonneg_left hsk_le_k (by linarith)
      have hle2 : (4 * s2 - 2) * (k : ℝ) + 8 ≤ 4 * (k : ℝ) + 8 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have hrhs_sq : (2 * Real.sqrt ((k : ℝ) + 2)) ^ 2 = 4 * (k : ℝ) + 8 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      linarith
    have hlin_bound : (2 - s2) * sk + 2 * s2 ≤ 2 * Real.sqrt ((k : ℝ) + 2) := by
      have hlhs_nn : 0 ≤ (2 - s2) * sk + 2 * s2 := by nlinarith
      have hrhs_nn : 0 ≤ 2 * Real.sqrt ((k : ℝ) + 2) := by positivity
      nlinarith
    linarith

/-- Lower bound `ηStep * (2 - √2) * √k ≤ stepSum (sqrtStepSize ηStep) k` for `0 ≤ ηStep`. -/
theorem stepSum_sqrtStepSize_ge {ηStep : ℝ} (hη : 0 ≤ ηStep) (k : ℕ) :
    ηStep * (2 - Real.sqrt 2) * Real.sqrt k ≤ stepSum (sqrtStepSize ηStep) k := by
  rw [stepSum_def, mul_assoc]
  have hrew : ∑ r ∈ Finset.Icc 1 k, sqrtStepSize ηStep r =
      ηStep * ∑ r ∈ Finset.Icc 1 k, 1 / Real.sqrt ((r : ℝ) + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [sqrtStepSize_apply, mul_one_div]
  rw [hrew]
  exact mul_le_mul_of_nonneg_left (sum_Icc_one_div_sqrt_succ_ge k) hη

/-- Logarithmic upper bound `∑ r ∈ Icc 1 k, 1 / r ≤ 1 + log k` for `1 ≤ k`. -/
theorem sum_Icc_one_div_le {k : ℕ} (hk : 1 ≤ k) :
    ∑ r ∈ Finset.Icc 1 k, 1 / (r : ℝ) ≤ 1 + Real.log k := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hlog_step : 1 / ((k : ℝ) + 1) ≤ Real.log ((k : ℝ) + 1) - Real.log k := by
      have h := Real.one_sub_inv_le_log_of_pos (div_pos hk1_pos hk_pos)
      rw [inv_div, Real.log_div hk1_pos.ne' hk_pos.ne'] at h
      have hid : 1 - (k : ℝ) / ((k : ℝ) + 1) = 1 / ((k : ℝ) + 1) := by
        field_simp [hk1_pos.ne']
        ring
      linarith
    push_cast
    linarith

/-- Logarithmic upper bound on the partial sums of squared square-root step sizes:
`∑ r ∈ range k, sqrtStepSize ηStep r ^ 2 ≤ ηStep ^ 2 * (1 + log k)` for `1 ≤ k`. -/
theorem sum_range_sqrtStepSize_sq_le (ηStep : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∑ r ∈ Finset.range k, sqrtStepSize ηStep r ^ 2 ≤ ηStep ^ 2 * (1 + Real.log k) := by
  obtain ⟨N, rfl⟩ : ∃ N, k = N + 1 := ⟨k - 1, by omega⟩
  have hsum_eq : ∑ r ∈ Finset.range (N + 1), sqrtStepSize ηStep r ^ 2 =
      ηStep ^ 2 * ∑ r ∈ Finset.Icc 1 (N + 1), 1 / (r : ℝ) := by
    calc ∑ r ∈ Finset.range (N + 1), sqrtStepSize ηStep r ^ 2
        = ∑ r ∈ Finset.range (N + 1), ηStep ^ 2 * (1 / ((r + 1 : ℕ) : ℝ)) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [sqrtStepSize_sq, mul_one_div]
          push_cast
          rfl
      _ = ηStep ^ 2 * ∑ r ∈ Finset.range (N + 1), 1 / ((r + 1 : ℕ) : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ = ηStep ^ 2 * ∑ r ∈ Finset.Icc 1 (N + 1), 1 / (r : ℝ) := by
          rw [sum_Icc_one_succ_eq_sum_range (fun r : ℕ ↦ (1 : ℝ) / (r : ℝ)) N]
  rw [hsum_eq]
  exact mul_le_mul_of_nonneg_left (sum_Icc_one_div_le hk) (sq_nonneg ηStep)

end StepSizeSums

/-! ### 2. Asymptotic Rate-Limit Bounds -/

section AsymptoticRateLimits

private lemma sqrt_sqrt_pow_four (k : ℕ) : (Real.sqrt (Real.sqrt k)) ^ 4 = (k : ℝ) := by
  have hsq : (Real.sqrt (Real.sqrt k)) ^ 2 = Real.sqrt k := Real.sq_sqrt (Real.sqrt_nonneg k)
  calc (Real.sqrt (Real.sqrt k)) ^ 4 = ((Real.sqrt (Real.sqrt k)) ^ 2) ^ 2 := by ring
    _ = (Real.sqrt k) ^ 2 := by rw [hsq]
    _ = k := Real.sq_sqrt (Nat.cast_nonneg k)

/-- Asymptotic decay `1 / √k → 0` as `k → ∞`. -/
theorem tendsto_one_div_sqrt_atTop :
    Filter.Tendsto (fun k : ℕ ↦ 1 / Real.sqrt k) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε ^ 2)
  refine ⟨max N 1, fun k hk ↦ ?_⟩
  have hk1 : (1 : ℕ) ≤ k := le_trans (le_max_right N 1) hk
  have hkN : (N : ℝ) ≤ k := by exact_mod_cast le_trans (le_max_left N 1) hk
  have hgt : 1 / ε ^ 2 < k := lt_of_lt_of_le hN hkN
  have hsqrt_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr (by exact_mod_cast hk1)
  have hlt : 1 / Real.sqrt k < ε := by
    rw [div_lt_iff₀ hsqrt_pos]
    have hsq : 1 < ε ^ 2 * (k : ℝ) := by
      have hmul := mul_lt_mul_of_pos_left hgt (sq_pos_of_pos hε)
      simpa only [mul_one_div, div_self (sq_pos_of_pos hε).ne'] using hmul
    have hsq' : (1 : ℝ) ^ 2 < (ε * Real.sqrt k) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k), one_pow]
      exact hsq
    have hpos : 0 < ε * Real.sqrt k := by positivity
    nlinarith
  rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos one_pos hsqrt_pos)]
  exact hlt

/-- Asymptotic decay `log k / √k → 0` as `k → ∞`. -/
theorem tendsto_log_div_sqrt_atTop :
    Filter.Tendsto (fun k : ℕ ↦ Real.log k / Real.sqrt k) Filter.atTop (nhds 0) := by
  have hbd :
      ∀ᶠ k : ℕ in Filter.atTop, Real.log k / Real.sqrt k ≤ 4 / Real.sqrt (Real.sqrt k) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    have hsk_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
    set y : ℝ := Real.sqrt (Real.sqrt k)
    have hy_pos : 0 < y := Real.sqrt_pos.mpr hsk_pos
    have hy_sq : y ^ 2 = Real.sqrt k := Real.sq_sqrt hsk_pos.le
    have hy_pow4 : y ^ 4 = (k : ℝ) := sqrt_sqrt_pow_four k
    have hlog_le : Real.log k ≤ 4 * y := by
      have h1 : Real.log k = 4 * Real.log y := by
        rw [← hy_pow4, Real.log_pow]
        norm_num
      have h2 := Real.log_le_sub_one_of_pos hy_pos
      linarith
    calc Real.log k / Real.sqrt k
        ≤ (4 * y) / y ^ 2 := by
          rw [hy_sq]
          exact div_le_div_of_nonneg_right hlog_le hsk_pos.le
      _ = 4 / y := by field_simp [hy_pos.ne']
  have hnn : ∀ᶠ k : ℕ in Filter.atTop, 0 ≤ Real.log k / Real.sqrt k := by
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast hk)) (Real.sqrt_nonneg k)
  have h4_tendsto : Filter.Tendsto (fun k : ℕ ↦ 4 / Real.sqrt (Real.sqrt k))
      Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ((4 / ε) ^ 4)
    refine ⟨max N 1, fun k hk ↦ ?_⟩
    have hk1 : (1 : ℕ) ≤ k := le_trans (le_max_right N 1) hk
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
    have hy_pos : 0 < Real.sqrt (Real.sqrt k) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hk_pos)
    have hgt : (4 / ε) ^ 4 < (k : ℝ) :=
      lt_of_lt_of_le hN (by exact_mod_cast le_trans (le_max_left N 1) hk)
    have hy_pow4 : (Real.sqrt (Real.sqrt k)) ^ 4 = (k : ℝ) := sqrt_sqrt_pow_four k
    have hy_gt : 4 / ε < Real.sqrt (Real.sqrt k) := by
      by_contra! hle
      have hpow : (Real.sqrt (Real.sqrt k)) ^ 4 ≤ (4 / ε) ^ 4 :=
        pow_le_pow_left₀ hy_pos.le hle 4
      linarith
    have hlt : 4 / Real.sqrt (Real.sqrt k) < ε := by
      rw [div_lt_iff₀ hy_pos]
      have := (div_lt_iff₀ hε).mp hy_gt
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos (by norm_num) hy_pos)]
    exact hlt
  exact squeeze_zero' hnn hbd h4_tendsto

/-- Asymptotic decay `B₁ / √k + B₂ * (log k / √k) → 0` as `k → ∞`. -/
theorem tendsto_rate_bound_zero (B₁ B₂ : ℝ) :
    Filter.Tendsto (fun k : ℕ ↦ B₁ / Real.sqrt k + B₂ * (Real.log k / Real.sqrt k))
      Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun k : ℕ ↦ B₁ * (1 / Real.sqrt k)) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using tendsto_one_div_sqrt_atTop.const_mul B₁
  have h2 : Filter.Tendsto (fun k : ℕ ↦ B₂ * (Real.log k / Real.sqrt k))
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using tendsto_log_div_sqrt_atTop.const_mul B₂
  have hadd := h1.add h2
  rw [zero_add] at hadd
  refine hadd.congr fun k ↦ ?_
  rw [mul_one_div]

end AsymptoticRateLimits

end Papers.arxiv_1909_04351

module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
József Balogh, Wojciech Samotij, "An efficient container lemma", arXiv:1910.09208 (v2),
https://arxiv.org/abs/1910.09208. Original paper copyright (c) 2019 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Probability.Combinatorics.SetBernoulli.Janson
public import PaperLib.Probability.Percolation.BernoulliProduct
public import Mathlib.Probability.Distributions.Binomial

import PaperLib.Probability.Combinatorics.SchwartzJanson
import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import PaperLib.Probability.Concentration.MultiplicativeChernoff
import PaperLib.Probability.Percolation.CorrelationInequality

/-!
# Probabilistic Inequalities for Efficient Hypergraph Containers

This module formalizes Section 5 of Balogh and Samotij, *An efficient container lemma*
(`arXiv:1910.09208v2`), together with finite-support set-Bernoulli and counting specializations
used in the downstream applications:

1. **Binomial tail bounds** (Lemma 5.1): multiplicative Chernoff lower- and
   upper-tail bounds for `Bin(n, p)` and `HasLaw X Bin(n, p) μ`, real-parameter monotonicity
   generalizations for upper bounds `n ≤ M` and lower bounds `0 ≤ M ≤ n`, and specializations to
   subset-intersection cardinalities under `setBer(u, p)`.
2. **Janson's inequality** (Theorem 5.2): heterogeneous Janson lower-tail inequality on
   `bernoulliProdMeasure p` over a finite set `Ω` with unordered-pair correlation parameter
   `jansonHetDelta`, both for `0 < Δ` and `Δ = 0`, together with uniform-`p` `setBer(u, p)` and
   `p = 1/2` finite-subset counting specializations.
3. **Markov's inequality helpers**: general upper-tail Markov bound, unconditional strict
   two-expectation tail bound `μ.real {ω | 2 * E[f] < f ω} < 1 / 2`, and finite-support
   integrability, expectation, and Markov helpers for `setBer(u, p)`.

## Main declarations

- `Papers.arxiv_1910_09208.lemma_binomial_tails`,
  `Papers.arxiv_1910_09208.lemma_binomial_tails_of_hasLaw`,
  `Papers.arxiv_1910_09208.binomial_lower_tail_of_le_hasLaw`,
  `Papers.arxiv_1910_09208.binomial_upper_tail_of_le_hasLaw`,
  `Papers.arxiv_1910_09208.setBernoulli_card_filter_lower_tail`,
  `Papers.arxiv_1910_09208.setBernoulli_card_filter_upper_tail`,
  `Papers.arxiv_1910_09208.setBernoulli_card_filter_lower_tail_of_le`,
  `Papers.arxiv_1910_09208.setBernoulli_card_filter_upper_tail_of_le`: binomial and
  set-Bernoulli Chernoff tail bounds.
- `Papers.arxiv_1910_09208.jansonHetMean`, `Papers.arxiv_1910_09208.jansonHetMean_def`,
  `Papers.arxiv_1910_09208.jansonHetMean_nonneg`,
  `Papers.arxiv_1910_09208.jansonHetDelta`,
  `Papers.arxiv_1910_09208.jansonHetDelta_def`,
  `Papers.arxiv_1910_09208.jansonHetDelta_nonneg`,
  `Papers.arxiv_1910_09208.thm_janson`,
  `Papers.arxiv_1910_09208.thm_janson_of_delta_eq_zero`,
  `Papers.arxiv_1910_09208.thm_janson_half_of_delta_eq_zero`,
  `Papers.arxiv_1910_09208.setBernoulli_janson_min_le`,
  `Papers.arxiv_1910_09208.setBernoulli_janson_of_delta_eq_zero`,
  `Papers.arxiv_1910_09208.setBernoulli_janson_half_of_delta_eq_zero`,
  `Papers.arxiv_1910_09208.finset_janson_card_div_pow_le`,
  `Papers.arxiv_1910_09208.finset_janson_card_div_pow_le_of_delta_eq_zero`,
  `Papers.arxiv_1910_09208.finset_janson_card_div_pow_le_half_of_delta_eq_zero`,
  `Papers.arxiv_1910_09208.exp_neg_min_janson_mono`: heterogeneous, set-Bernoulli, and
  uniform-counting versions of Janson's inequality.
- `Papers.arxiv_1910_09208.markov_ge_le`,
  `Papers.arxiv_1910_09208.markov_gt_two_mul_lt_half`,
  `Papers.arxiv_1910_09208.integrable_setBernoulli_of_finite`,
  `Papers.arxiv_1910_09208.integral_setBernoulli_of_finite`,
  `Papers.arxiv_1910_09208.setBernoulli_markov_ge_le`,
  `Papers.arxiv_1910_09208.setBernoulli_markov_gt_two_mul_lt_half`: general and
  finite-support set-Bernoulli Markov inequalities.

## Source correspondence

`balogh2020.tex` (Section 5):
- Lemma 5.1: `Papers.arxiv_1910_09208.lemma_binomial_tails`,
  `Papers.arxiv_1910_09208.lemma_binomial_tails_of_hasLaw`,
  `Papers.arxiv_1910_09208.binomial_lower_tail_of_le_hasLaw`,
  `Papers.arxiv_1910_09208.binomial_upper_tail_of_le_hasLaw`,
  `Papers.arxiv_1910_09208.setBernoulli_card_filter_lower_tail`,
  `Papers.arxiv_1910_09208.setBernoulli_card_filter_upper_tail`,
  `Papers.arxiv_1910_09208.setBernoulli_card_filter_lower_tail_of_le`,
  `Papers.arxiv_1910_09208.setBernoulli_card_filter_upper_tail_of_le`.
- Theorem 5.2: `Papers.arxiv_1910_09208.jansonHetMean`,
  `Papers.arxiv_1910_09208.jansonHetDelta`, `Papers.arxiv_1910_09208.thm_janson`,
  `Papers.arxiv_1910_09208.thm_janson_of_delta_eq_zero`,
  `Papers.arxiv_1910_09208.thm_janson_half_of_delta_eq_zero`,
  `Papers.arxiv_1910_09208.setBernoulli_janson_min_le`,
  `Papers.arxiv_1910_09208.setBernoulli_janson_of_delta_eq_zero`,
  `Papers.arxiv_1910_09208.setBernoulli_janson_half_of_delta_eq_zero`,
  `Papers.arxiv_1910_09208.finset_janson_card_div_pow_le`,
  `Papers.arxiv_1910_09208.finset_janson_card_div_pow_le_of_delta_eq_zero`,
  `Papers.arxiv_1910_09208.finset_janson_card_div_pow_le_half_of_delta_eq_zero`.


## Implementation notes

In Theorem 5.2, the source writes `exp(-min{μ / 2, μ^2 / (4 * Δ)})` under the standard
probabilistic convention `μ^2 / (4 * 0) = +∞` when `Δ = 0`. Here `thm_janson` states the bound for
`0 < Δ`, while `thm_janson_of_delta_eq_zero` and `thm_janson_half_of_delta_eq_zero` handle `Δ = 0`
with the stronger bound `Real.exp (-μ) ≤ Real.exp (-μ / 2)`.
-/

@[expose] public section

namespace Papers.arxiv_1910_09208

open MeasureTheory ProbabilityTheory unitInterval
open scoped ProbabilityTheory ENNReal Finset

/-! ### 1. Binomial tail bounds -/

section BinomialTails

private lemma hasLaw_natCast_of_hasLaw_binomial {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {X : Ω → ℕ} {n : ℕ} {p : unitInterval} (hX : HasLaw X Bin(n, p) μ) :
    HasLaw (fun ω ↦ (X ω : ℝ)) Bin(ℝ, n, p) μ :=
  (⟨Measurable.of_discrete.aemeasurable, rfl⟩ :
    HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, n, p) Bin(n, p)).fun_comp hX

/-- **Binomial lower- and upper-tail bounds** directly on `Bin(n, p)`: for every `n : ℕ`,
`p : unitInterval`, and `δ ∈ [0, 1]`,
`Bin(n, p).real {k | k ≤ (1 - δ) n p} ≤ exp (-(δ^2 n p) / 2)` and
`Bin(n, p).real {k | (1 + δ) n p ≤ k} ≤ exp (-(δ^2 n p) / 3)`. -/
theorem lemma_binomial_tails (n : ℕ) (p : unitInterval) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    Bin(n, p).real {k : ℕ | (k : ℝ) ≤ (1 - δ) * (n : ℝ) * (p : ℝ)} ≤
        Real.exp (-(δ ^ 2 * (n : ℝ) * (p : ℝ)) / 2) ∧
      Bin(n, p).real {k : ℕ | (1 + δ) * (n : ℝ) * (p : ℝ) ≤ (k : ℝ)} ≤
        Real.exp (-(δ ^ 2 * (n : ℝ) * (p : ℝ)) / 3) := by
  constructor
  · have h := binomial_real_le_one_sub_mul_le_exp n p hδ0
    have hset : {k : ℕ | (k : ℝ) ≤ (1 - δ) * (n : ℝ) * (p : ℝ)} =
        {k : ℕ | (k : ℝ) ≤ (1 - δ) * ((p : ℝ) * (n : ℝ))} := by
      ext k; simp only [Set.mem_ofPred_eq]; rw [show (1 - δ) * (n : ℝ) * (p : ℝ) =
        (1 - δ) * ((p : ℝ) * (n : ℝ)) by ring]
    have hexp : -(δ ^ 2 * (n : ℝ) * (p : ℝ)) / 2 = -((p : ℝ) * (n : ℝ)) * δ ^ 2 / 2 := by ring
    rwa [hset, hexp]
  · have h := binomial_real_ge_one_add_mul_le_exp_div_three n p hδ0 hδ1
    have hset : {k : ℕ | (1 + δ) * (n : ℝ) * (p : ℝ) ≤ (k : ℝ)} =
        {k : ℕ | (1 + δ) * ((p : ℝ) * (n : ℝ)) ≤ (k : ℝ)} := by
      ext k; simp only [Set.mem_ofPred_eq]; rw [show (1 + δ) * (n : ℝ) * (p : ℝ) =
        (1 + δ) * ((p : ℝ) * (n : ℝ)) by ring]
    have hexp : -(δ ^ 2 * (n : ℝ) * (p : ℝ)) / 3 = -((p : ℝ) * (n : ℝ)) * δ ^ 2 / 3 := by ring
    rwa [hset, hexp]

/-- **Binomial lower- and upper-tail bounds** for any random variable `X` with law `Bin(n, p)`
under `μ` and any `δ ∈ [0, 1]`. -/
theorem lemma_binomial_tails_of_hasLaw {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {X : Ω → ℕ} {n : ℕ} {p : unitInterval} {δ : ℝ}
    (hX : HasLaw X Bin(n, p) μ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    μ.real {ω | (X ω : ℝ) ≤ (1 - δ) * (n : ℝ) * (p : ℝ)} ≤
        Real.exp (-(δ ^ 2 * (n : ℝ) * (p : ℝ)) / 2) ∧
      μ.real {ω | (1 + δ) * (n : ℝ) * (p : ℝ) ≤ (X ω : ℝ)} ≤
        Real.exp (-(δ ^ 2 * (n : ℝ) * (p : ℝ)) / 3) := by
  have h := lemma_binomial_tails n p hδ0 hδ1
  constructor
  · rw [hX.measureReal_eq (p := fun k : ℕ ↦ (k : ℝ) ≤ (1 - δ) * (n : ℝ) * (p : ℝ)) .of_discrete]
    exact h.1
  · rw [hX.measureReal_eq (p := fun k : ℕ ↦ (1 + δ) * (n : ℝ) * (p : ℝ) ≤ (k : ℝ)) .of_discrete]
    exact h.2

/-- **Monotone lower-tail binomial bound**: if `X` has law `Bin(n, p)` under `μ`, `0 ≤ M ≤ n`, and
`0 ≤ δ`, then `μ.real {ω | (X ω : ℝ) ≤ (1 - δ) * M * p} ≤ exp (-(δ^2 * M * p) / 2)`. -/
theorem binomial_lower_tail_of_le_hasLaw {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {X : Ω → ℕ} {n : ℕ} {p : unitInterval} {M δ : ℝ}
    (hX : HasLaw X Bin(n, p) μ) (hM0 : 0 ≤ M) (hMn : M ≤ (n : ℝ)) (hδ0 : 0 ≤ δ) :
    μ.real {ω | (X ω : ℝ) ≤ (1 - δ) * M * (p : ℝ)} ≤
      Real.exp (-(δ ^ 2 * M * (p : ℝ)) / 2) := by
  have : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  have hY : HasLaw (fun ω ↦ (X ω : ℝ)) Bin(ℝ, n, p) μ := hasLaw_natCast_of_hasLaw_binomial hX
  set m : ℝ := M * (p : ℝ)
  have hm0 : 0 ≤ m := mul_nonneg hM0 p.2.1
  have hmgf_le : ∀ t : ℝ, t ≤ 0 →
      mgf (fun ω ↦ (X ω : ℝ)) μ t ≤ Real.exp (m * (Real.exp t - 1)) := fun t ht ↦ by
    refine (mgf_le_exp_of_hasLaw_map_cast_binomial hY t).trans (Real.exp_le_exp.mpr ?_)
    have hexp_le : Real.exp t - 1 ≤ 0 := sub_nonpos.mpr (Real.exp_le_one_iff.mpr ht)
    have hmul : m ≤ (p : ℝ) * (n : ℝ) := by
      dsimp only [m]; rw [mul_comm (p : ℝ) (n : ℝ)]
      exact mul_le_mul_of_nonneg_right hMn p.2.1
    nlinarith
  rcases lt_trichotomy δ 1 with hδ_lt | rfl | hδ_gt
  · have h1d : 0 < 1 - δ := sub_pos.mpr hδ_lt
    set t : ℝ := Real.log (1 - δ)
    have ht : t ≤ 0 := Real.log_nonpos h1d.le (by linarith)
    have h1 : μ.real {ω | (X ω : ℝ) ≤ (1 - δ) * m} ≤
        Real.exp (-m * bennettRate (-δ)) := by
      calc μ.real {ω | (X ω : ℝ) ≤ (1 - δ) * m}
          ≤ Real.exp (-t * ((1 - δ) * m)) * mgf (fun ω ↦ (X ω : ℝ)) μ t :=
            measure_le_le_exp_mul_mgf ((1 - δ) * m) ht
              (integrable_exp_mul_of_hasLaw_map_cast_binomial hY t)
        _ ≤ Real.exp (-t * ((1 - δ) * m)) * Real.exp (m * (Real.exp t - 1)) := by
            gcongr; exact hmgf_le t ht
        _ = Real.exp (-m * bennettRate (-δ)) := by
            rw [← Real.exp_add]; congr 1; dsimp only [t]
            have harg : 1 + -δ = 1 - δ := (sub_eq_add_neg 1 δ).symm
            rw [Real.exp_log h1d, bennettRate_def (-δ), harg]; ring
    have hset : {ω | (X ω : ℝ) ≤ (1 - δ) * M * (p : ℝ)} =
        {ω | (X ω : ℝ) ≤ (1 - δ) * m} := by ext ω; simp [m, mul_assoc]
    rw [hset]
    refine h1.trans (Real.exp_le_exp.mpr ?_)
    have hrate := mul_le_mul_of_nonneg_left (sq_div_two_le_bennettRate_neg hδ0 hδ_lt) hm0
    have halg : -(δ ^ 2 * M * (p : ℝ)) / 2 = -(m * (δ ^ 2 / 2)) := by dsimp only [m]; ring
    linarith
  · simp only [sub_self, zero_mul, one_pow, one_mul]
    have hstep : ∀ k : ℕ,
        μ.real {ω | (X ω : ℝ) ≤ 0} ≤ Real.exp (m * (Real.exp (-(k : ℝ)) - 1)) := fun k ↦ by
      have hk : -(k : ℝ) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg k)
      calc μ.real {ω | (X ω : ℝ) ≤ 0}
          ≤ Real.exp (-(-(k : ℝ)) * 0) * mgf (fun ω ↦ (X ω : ℝ)) μ (-(k : ℝ)) :=
            measure_le_le_exp_mul_mgf 0 hk
              (integrable_exp_mul_of_hasLaw_map_cast_binomial hY (-(k : ℝ)))
        _ ≤ 1 * Real.exp (m * (Real.exp (-(k : ℝ)) - 1)) := by
            rw [mul_zero, Real.exp_zero]; gcongr; exact hmgf_le (-(k : ℝ)) hk
        _ = Real.exp (m * (Real.exp (-(k : ℝ)) - 1)) := one_mul _
    have hexp0 : Filter.Tendsto (fun k : ℕ ↦ Real.exp (-(k : ℝ))) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    have hlin : Filter.Tendsto (fun k : ℕ ↦ m * (Real.exp (-(k : ℝ)) - 1))
        Filter.atTop (nhds (-m)) := by
      have h := (hexp0.sub (tendsto_const_nhds (x := (1 : ℝ)))).const_mul m
      rwa [show m * ((0 : ℝ) - 1) = -m by ring] at h
    have hzero : μ.real {ω | (X ω : ℝ) ≤ 0} ≤ Real.exp (-m) :=
      ge_of_tendsto (Real.continuous_exp.continuousAt.tendsto.comp hlin)
        (Filter.Eventually.of_forall hstep)
    exact hzero.trans (Real.exp_le_exp.mpr (by dsimp only [m]; linarith))
  · rcases hm0.eq_or_lt with hm_zero | hm_pos
    · have h0 : M * (p : ℝ) = 0 := hm_zero.symm
      rw [show -(δ ^ 2 * M * (p : ℝ)) / 2 = -(δ ^ 2 * (M * (p : ℝ))) / 2 by ring, h0]
      simp only [mul_zero, neg_zero, zero_div, Real.exp_zero]
      exact measureReal_le_one
    · have hneg : (1 - δ) * M * (p : ℝ) < 0 := by
        rw [mul_assoc]; exact mul_neg_of_neg_of_pos (sub_neg.mpr hδ_gt) hm_pos
      have hempty : {ω | (X ω : ℝ) ≤ (1 - δ) * M * (p : ℝ)} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        exact hneg.trans_le (Nat.cast_nonneg (X ω))
      rw [hempty, measureReal_empty]
      exact (Real.exp_pos _).le

/-- **Monotone upper-tail binomial bound**: if `X` has law `Bin(n, p)` under `μ`, `n ≤ M`, and
`δ ∈ [0, 1]`, then `μ.real {ω | (1 + δ) * M * p ≤ (X ω : ℝ)} ≤ exp (-(δ^2 * M * p) / 3)`. -/
theorem binomial_upper_tail_of_le_hasLaw {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {X : Ω → ℕ} {n : ℕ} {p : unitInterval} {M δ : ℝ}
    (hX : HasLaw X Bin(n, p) μ) (hnM : (n : ℝ) ≤ M) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    μ.real {ω | (1 + δ) * M * (p : ℝ) ≤ (X ω : ℝ)} ≤
      Real.exp (-(δ ^ 2 * M * (p : ℝ)) / 3) := by
  have : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  have hY : HasLaw (fun ω ↦ (X ω : ℝ)) Bin(ℝ, n, p) μ := hasLaw_natCast_of_hasLaw_binomial hX
  set m : ℝ := M * (p : ℝ)
  have hM0 : 0 ≤ M := (Nat.cast_nonneg n).trans hnM
  have hm0 : 0 ≤ m := mul_nonneg hM0 p.2.1
  have h1d : 0 < 1 + δ := by linarith
  set t : ℝ := Real.log (1 + δ)
  have ht : 0 ≤ t := Real.log_nonneg (by linarith)
  have hmgf_le : mgf (fun ω ↦ (X ω : ℝ)) μ t ≤ Real.exp (m * (Real.exp t - 1)) := by
    refine (mgf_le_exp_of_hasLaw_map_cast_binomial hY t).trans (Real.exp_le_exp.mpr ?_)
    have hexp_ge : 0 ≤ Real.exp t - 1 := sub_nonneg.mpr (Real.one_le_exp ht)
    have hmul : (p : ℝ) * (n : ℝ) ≤ m := by
      dsimp only [m]; rw [mul_comm (p : ℝ) (n : ℝ)]
      exact mul_le_mul_of_nonneg_right hnM p.2.1
    exact mul_le_mul_of_nonneg_right hmul hexp_ge
  have hben : μ.real {ω | (1 + δ) * m ≤ (X ω : ℝ)} ≤ Real.exp (-m * bennettRate δ) := by
    calc μ.real {ω | (1 + δ) * m ≤ (X ω : ℝ)}
        ≤ Real.exp (-t * ((1 + δ) * m)) * mgf (fun ω ↦ (X ω : ℝ)) μ t :=
          measure_ge_le_exp_mul_mgf ((1 + δ) * m) ht
            (integrable_exp_mul_of_hasLaw_map_cast_binomial hY t)
      _ ≤ Real.exp (-t * ((1 + δ) * m)) * Real.exp (m * (Real.exp t - 1)) := by
          gcongr
      _ = Real.exp (-m * bennettRate δ) := by
          rw [← Real.exp_add]; congr 1; dsimp only [t]
          rw [Real.exp_log h1d, bennettRate_def]; ring
  have hset : {ω | (1 + δ) * M * (p : ℝ) ≤ (X ω : ℝ)} =
      {ω | (1 + δ) * m ≤ (X ω : ℝ)} := by ext ω; simp [m, mul_assoc]
  rw [hset]
  refine hben.trans (Real.exp_le_exp.mpr ?_)
  have hrate1 := mul_le_mul_of_nonneg_left (bernstein_rate_le_bennettRate hδ0) hm0
  have hrate2 : m * (δ ^ 2 / 3) ≤ m * (δ ^ 2 / (2 * (1 + δ / 3))) :=
    mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (sq_nonneg δ) (by positivity) (by linarith)) hm0
  have halg : -(δ ^ 2 * M * (p : ℝ)) / 3 = -(m * (δ ^ 2 / 3)) := by dsimp only [m]; ring
  linarith

/-- **Set-Bernoulli subset-size lower-tail bound**: for `T : Finset ι` with `T ⊆ u` and `0 ≤ δ`,
`(setBer(u, p)).real {S | #(T.filter (· ∈ S)) ≤ (1 - δ) * #T * p} ≤ exp (-(δ^2 * #T * p) / 2)`. -/
theorem setBernoulli_card_filter_lower_tail {ι : Type*} {u : Set ι} (p : unitInterval)
    {T : Finset ι} (hTu : (T : Set ι) ⊆ u) {δ : ℝ} (hδ0 : 0 ≤ δ) :
    (setBer(u, p)).real
        {S : Set ι | ((by classical exact #(T.filter (· ∈ S)) : ℕ) : ℝ) ≤
          (1 - δ) * (#T : ℝ) * (p : ℝ)} ≤
      Real.exp (-(δ ^ 2 * (#T : ℝ) * (p : ℝ)) / 2) :=
  binomial_lower_tail_of_le_hasLaw (hasLaw_card_filter_mem_setBernoulli p hTu)
    (Nat.cast_nonneg #T) le_rfl hδ0

/-- **Set-Bernoulli subset-size upper-tail bound**: for `T : Finset ι` with `T ⊆ u` and
`δ ∈ [0, 1]`,
`(setBer(u, p)).real {S | (1 + δ) * #T * p ≤ #(T.filter (· ∈ S))} ≤ exp (-(δ^2 * #T * p) / 3)`. -/
theorem setBernoulli_card_filter_upper_tail {ι : Type*} {u : Set ι} (p : unitInterval)
    {T : Finset ι} (hTu : (T : Set ι) ⊆ u) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (setBer(u, p)).real
        {S : Set ι | (1 + δ) * (#T : ℝ) * (p : ℝ) ≤
          ((by classical exact #(T.filter (· ∈ S)) : ℕ) : ℝ)} ≤
      Real.exp (-(δ ^ 2 * (#T : ℝ) * (p : ℝ)) / 3) :=
  binomial_upper_tail_of_le_hasLaw (hasLaw_card_filter_mem_setBernoulli p hTu)
    le_rfl hδ0 hδ1

/-- **Monotone set-Bernoulli subset-size lower-tail bound**: for `T : Finset ι` with `T ⊆ u`,
`0 ≤ M ≤ #T`, and `0 ≤ δ`,
`(setBer(u, p)).real {S | #(T.filter (· ∈ S)) ≤ (1 - δ) * M * p} ≤ exp (-(δ^2 * M * p) / 2)`. -/
theorem setBernoulli_card_filter_lower_tail_of_le {ι : Type*} {u : Set ι} (p : unitInterval)
    {T : Finset ι} (hTu : (T : Set ι) ⊆ u) {M δ : ℝ}
    (hM0 : 0 ≤ M) (hMT : M ≤ (#T : ℝ)) (hδ0 : 0 ≤ δ) :
    (setBer(u, p)).real
        {S : Set ι | ((by classical exact #(T.filter (· ∈ S)) : ℕ) : ℝ) ≤
          (1 - δ) * M * (p : ℝ)} ≤
      Real.exp (-(δ ^ 2 * M * (p : ℝ)) / 2) :=
  binomial_lower_tail_of_le_hasLaw (hasLaw_card_filter_mem_setBernoulli p hTu) hM0 hMT hδ0

/-- **Monotone set-Bernoulli subset-size upper-tail bound**: for `T : Finset ι` with `T ⊆ u`,
`#T ≤ M`, and `δ ∈ [0, 1]`,
`(setBer(u, p)).real {S | (1 + δ) * M * p ≤ #(T.filter (· ∈ S))} ≤ exp (-(δ^2 * M * p) / 3)`. -/
theorem setBernoulli_card_filter_upper_tail_of_le {ι : Type*} {u : Set ι} (p : unitInterval)
    {T : Finset ι} (hTu : (T : Set ι) ⊆ u) {M δ : ℝ}
    (hTM : (#T : ℝ) ≤ M) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (setBer(u, p)).real
        {S : Set ι | (1 + δ) * M * (p : ℝ) ≤
          ((by classical exact #(T.filter (· ∈ S)) : ℕ) : ℝ)} ≤
      Real.exp (-(δ ^ 2 * M * (p : ℝ)) / 3) :=
  binomial_upper_tail_of_le_hasLaw (hasLaw_card_filter_mem_setBernoulli p hTu) hTM hδ0 hδ1

end BinomialTails

/-! ### 2. Janson's inequality -/

section JansonInequality

/-- Expected count $\mu = \sum_{i : \mathrm{Fin}\,k} \prod_{x \in B_i} p_x$ for heterogeneous
Janson's inequality on `bernoulliProdMeasure p`. -/
noncomputable def jansonHetMean {Ω : Type*} {k : ℕ}
    (p : Ω → unitInterval) (B : Fin k → Finset Ω) : ℝ :=
  ∑ i : Fin k, ∏ x ∈ B i, (p x : ℝ)

/-- Definitional expansion of `jansonHetMean`. -/
theorem jansonHetMean_def {Ω : Type*} {k : ℕ}
    (p : Ω → unitInterval) (B : Fin k → Finset Ω) :
    jansonHetMean p B = ∑ i : Fin k, ∏ x ∈ B i, (p x : ℝ) := rfl

/-- `jansonHetMean` is always nonnegative. -/
theorem jansonHetMean_nonneg {Ω : Type*} {k : ℕ}
    (p : Ω → unitInterval) (B : Fin k → Finset Ω) :
    0 ≤ jansonHetMean p B :=
  Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun x _ ↦ (p x).2.1

/-- Unordered-pair correlation parameter
$\Delta = \sum_{i < j,\, B_i \cap B_j \ne \emptyset} \prod_{x \in B_i \cup B_j} p_x$ for
heterogeneous Janson's inequality on `bernoulliProdMeasure p`. -/
noncomputable def jansonHetDelta {Ω : Type*} [DecidableEq Ω] {k : ℕ}
    (p : Ω → unitInterval) (B : Fin k → Finset Ω) : ℝ :=
  ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ i < j ∧ ¬ Disjoint (B i) (B j)),
    ∏ x ∈ B i ∪ B j, (p x : ℝ)

/-- Definitional expansion of `jansonHetDelta`. -/
theorem jansonHetDelta_def {Ω : Type*} [DecidableEq Ω] {k : ℕ}
    (p : Ω → unitInterval) (B : Fin k → Finset Ω) :
    jansonHetDelta p B =
      ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ i < j ∧ ¬ Disjoint (B i) (B j)),
        ∏ x ∈ B i ∪ B j, (p x : ℝ) := rfl

/-- `jansonHetDelta` is always nonnegative. -/
theorem jansonHetDelta_nonneg {Ω : Type*} [DecidableEq Ω] {k : ℕ}
    (p : Ω → unitInterval) (B : Fin k → Finset Ω) :
    0 ≤ jansonHetDelta p B :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.prod_nonneg fun x _ ↦ (p x).2.1

private lemma measurableSet_pi_bool {Ω : Type*} [Finite Ω] (A : Set (Ω → Bool)) :
    MeasurableSet A := by
  rw [measurableSpace_pi_bool_eq_top]; trivial

private lemma isUpperSet_subset_trueSet {Ω : Type*} (A : Finset Ω) :
    IsUpperSet {ω : Ω → Bool | (A : Set Ω) ⊆ {x : Ω | ω x = true}} := by
  intro ω ω' hle hA x hx
  have h1 : ω x = true := hA hx
  have h2 : ω x ≤ ω' x := hle x
  rw [h1] at h2
  cases h : ω' x
  · rw [h] at h2; exact absurd h2 (by decide)
  · exact h

private lemma bernoulliProdMeasure_real_subset_trueSet {Ω : Type*}
    (p : Ω → unitInterval) (A : Finset Ω) :
    (bernoulliProdMeasure p).real {ω : Ω → Bool | (A : Set Ω) ⊆ {x : Ω | ω x = true}} =
      ∏ x ∈ A, (p x : ℝ) := by
  have heq : {ω : Ω → Bool | (A : Set Ω) ⊆ {x : Ω | ω x = true}} =
      ⋂ x ∈ A, (fun ω : Ω → Bool ↦ ω x) ⁻¹' ({true} : Set Bool) := by
    ext ω; simp [Set.subset_def]
  rw [heq, measureReal_def,
    (iIndepFun_eval_bernoulliProdMeasure p).measure_inter_preimage_eq_mul A
      (fun _ _ ↦ measurableSet_singleton true),
    ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  rw [← measureReal_def]
  exact bernoulliProdMeasure_real_eval_true p x

private lemma boppana_spencer_step_het {Ω α : Type*} [Finite Ω] [DecidableEq Ω]
    (p : Ω → unitInterval) (t : Finset α) (B : α → Finset Ω) (a : α) :
    (bernoulliProdMeasure p).real
        ({ω : Ω → Bool | (B a : Set Ω) ⊆ {x | ω x = true}}ᶜ ∩
          ⋂ j ∈ t, {ω : Ω → Bool | (B j : Set Ω) ⊆ {x | ω x = true}}ᶜ) ≤
      (bernoulliProdMeasure p).real
          (⋂ j ∈ t, {ω : Ω → Bool | (B j : Set Ω) ⊆ {x | ω x = true}}ᶜ) *
        (1 - (bernoulliProdMeasure p).real {ω : Ω → Bool | (B a : Set Ω) ⊆ {x | ω x = true}} +
          ∑ j ∈ t.filter (fun j ↦ ¬ Disjoint (B a) (B j)),
            (bernoulliProdMeasure p).real
              {ω : Ω → Bool | ((B a ∪ B j : Finset Ω) : Set Ω) ⊆ {x | ω x = true}}) := by
  let P := bernoulliProdMeasure p
  let E : α → Set (Ω → Bool) := fun j ↦ {ω | (B j : Set Ω) ⊆ {x | ω x = true}}
  let W : Set (Ω → Bool) := ⋂ j ∈ t, (E j)ᶜ
  by_cases hW0 : P.real W = 0
  · rw [hW0, zero_mul]
    exact (measureReal_mono Set.inter_subset_right (measure_ne_top _ _)).trans_eq hW0
  · have hW_pos : 0 < P.real W := lt_of_le_of_ne measureReal_nonneg (Ne.symm hW0)
    let t₁ : Finset α := t.filter (fun j ↦ Disjoint (B a) (B j))
    let t₂ : Finset α := t.filter (fun j ↦ ¬ Disjoint (B a) (B j))
    let D₁ : Set (Ω → Bool) := ⋂ j ∈ t₁, (E j)ᶜ
    let D₂ : Set (Ω → Bool) := ⋂ j ∈ t₂, (E j)ᶜ
    have hmE : ∀ j, MeasurableSet (E j) := fun j ↦ measurableSet_pi_bool (E j)
    have hmD₁ : MeasurableSet D₁ := measurableSet_pi_bool D₁
    have hmD₂ : MeasurableSet D₂ := measurableSet_pi_bool D₂
    have hWD : W = D₁ ∩ D₂ := by
      ext ω; simp only [W, D₁, D₂, t₁, t₂, Set.mem_iInter, Finset.mem_filter, Set.mem_inter_iff]
      exact ⟨fun h ↦ ⟨fun j hj ↦ h j hj.1, fun j hj ↦ h j hj.1⟩,
        fun ⟨h1, h2⟩ j hj ↦ if hdj : Disjoint (B a) (B j) then h1 j ⟨hj, hdj⟩ else h2 j ⟨hj, hdj⟩⟩
    have hW_le_D₁ : P.real W ≤ P.real D₁ :=
      measureReal_mono (hWD ▸ Set.inter_subset_left) (measure_ne_top _ _)
    have hpart : P.real ((E a)ᶜ ∩ W) + P.real (E a ∩ W) = P.real W := by
      rw [Set.inter_comm (E a)ᶜ W, Set.inter_comm (E a) W, ← Set.sdiff_eq]
      linarith [measureReal_inter_add_sdiff (μ := P) (s := W) (hmE a)]
    have hdiff : E a ∩ D₁ = (E a ∩ W) ∪ ((E a ∩ D₁) ∩ D₂ᶜ) := by
      ext ω; simp only [hWD, Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff]; tauto
    have hdisj_union : Disjoint (E a ∩ W) ((E a ∩ D₁) ∩ D₂ᶜ) := by
      rw [Set.disjoint_left]; rintro ω ⟨_, hW⟩ ⟨_, hD₂c⟩; rw [hWD] at hW; exact hD₂c hW.2
    have hadd_ED₁ : P.real (E a ∩ D₁) = P.real (E a ∩ W) + P.real ((E a ∩ D₁) ∩ D₂ᶜ) := by
      conv_lhs => rw [hdiff]
      exact measureReal_union hdisj_union (((hmE a).inter hmD₁).inter hmD₂.compl)
    have hind_Ea_D₁ : P.real (E a ∩ D₁) = P.real (E a) * P.real D₁ := by
      let v₁ : Set Ω := (B a : Set Ω)
      let v₂ : Set Ω := ⋃ j ∈ t₁, (B j : Set Ω)
      have hv12 : Disjoint v₁ v₂ := Set.disjoint_iUnion₂_right.mpr
        fun j hj ↦ Finset.disjoint_coe.mpr (Finset.mem_filter.mp hj).2
      have hind := indepFun_domRestrict_bernoulliProdMeasure p hv12
      let A₁ : Set (v₁ → Bool) := {f | ∀ x : v₁, f x = true}
      let A₂ : Set (v₂ → Bool) :=
        {g | ∀ j (hj : j ∈ t₁), ¬ ∀ x (hx : x ∈ B j),
          g ⟨x, Set.mem_biUnion hj (Finset.mem_coe.mpr hx)⟩ = true}
      have hEa_pre : v₁.domRestrict ⁻¹' A₁ = E a := by
        ext ω; simp [A₁, E, v₁, Set.subset_def]
      have hD₁_pre : v₂.domRestrict ⁻¹' A₂ = D₁ := by
        ext ω; simp [A₂, D₁, E, Set.subset_def]
      have hprob := hind.measure_inter_preimage_eq_mul A₁ A₂
        (measurableSet_pi_bool A₁) (measurableSet_pi_bool A₂)
      rw [hEa_pre, hD₁_pre] at hprob
      rw [measureReal_def, hprob, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
    have hD₂c : (E a ∩ D₁) ∩ D₂ᶜ = ⋃ j ∈ t₂, ((E a ∩ E j) ∩ D₁) := by
      ext ω
      simp only [D₂, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_iInter, Set.mem_iUnion,
        not_forall, Classical.not_not]
      exact ⟨fun ⟨⟨h1, h2⟩, j, hj, h3⟩ ↦ ⟨j, hj, ⟨h1, h3⟩, h2⟩,
        fun ⟨j, hj, ⟨h1, h3⟩, h2⟩ ↦ ⟨⟨h1, h2⟩, j, hj, h3⟩⟩
    have hunion_le : P.real ((E a ∩ D₁) ∩ D₂ᶜ) ≤ ∑ j ∈ t₂, P.real ((E a ∩ E j) ∩ D₁) := by
      rw [hD₂c]; exact measureReal_biUnion_finset_le _ _
    have hfkg_each : ∀ j ∈ t₂,
        P.real ((E a ∩ E j) ∩ D₁) ≤
          P.real {ω : Ω → Bool | ((B a ∪ B j : Finset Ω) : Set Ω) ⊆ {x | ω x = true}} *
            P.real D₁ := fun j _ ↦ by
      have hEaEj : E a ∩ E j =
          {ω : Ω → Bool | ((B a ∪ B j : Finset Ω) : Set Ω) ⊆ {x | ω x = true}} := by
        ext ω; simp [E, Finset.coe_union]
      rw [hEaEj]
      exact bernoulliProdMeasure_real_inter_le_mul_of_isUpperSet_of_isLowerSet p
        (isUpperSet_subset_trueSet (B a ∪ B j))
        (isLowerSet_iInter₂ fun k _ ↦ (isUpperSet_subset_trueSet (B k)).compl)
        (measurableSet_pi_bool _) hmD₁
    have hsum_le : P.real ((E a ∩ D₁) ∩ D₂ᶜ) ≤
        (∑ j ∈ t₂,
          P.real {ω : Ω → Bool | ((B a ∪ B j : Finset Ω) : Set Ω) ⊆ {x | ω x = true}}) *
          P.real D₁ :=
      hunion_le.trans ((Finset.sum_le_sum hfkg_each).trans (by rw [Finset.sum_mul]))
    set S₂ := ∑ j ∈ t₂,
      P.real {ω : Ω → Bool | ((B a ∪ B j : Finset Ω) : Set Ω) ⊆ {x | ω x = true}}
    by_cases hpos_diff : 0 ≤ P.real (E a) - S₂
    · have hlow_W : (P.real (E a) - S₂) * P.real W ≤ P.real (E a ∩ W) :=
        (mul_le_mul_of_nonneg_left hW_le_D₁ hpos_diff).trans (by linarith)
      linarith
    · push Not at hpos_diff
      have hge1 : 1 ≤ 1 - P.real (E a) + S₂ := by linarith
      have hleW : P.real ((E a)ᶜ ∩ W) ≤ P.real W :=
        measureReal_mono Set.inter_subset_right (measure_ne_top _ _)
      calc P.real ((E a)ᶜ ∩ W)
          ≤ P.real W * 1 := by linarith
        _ ≤ P.real W * (1 - P.real (E a) + S₂) := mul_le_mul_of_nonneg_left hge1 hW_pos.le

private lemma ordered_delta_insert_eq {Ω α : Type*} [DecidableEq Ω] [DecidableEq α]
    (p : Ω → unitInterval) {a : α} {t : Finset α} (hat : a ∉ t) (B : α → Finset Ω)
    {Sh : ℝ}
    (hSh : 2 * Sh = ∑ i ∈ t, ∑ j ∈ t.filter (fun j ↦ j ≠ i ∧ ¬ Disjoint (B i) (B j)),
      ∏ x ∈ B i ∪ B j, (p x : ℝ)) :
    2 * (Sh + ∑ j ∈ t.filter (fun j ↦ ¬ Disjoint (B a) (B j)), ∏ x ∈ B a ∪ B j, (p x : ℝ)) =
      ∑ i ∈ insert a t,
        ∑ j ∈ (insert a t).filter (fun j ↦ j ≠ i ∧ ¬ Disjoint (B i) (B j)),
          ∏ x ∈ B i ∪ B j, (p x : ℝ) := by
  simp_rw [Finset.sum_filter] at hSh ⊢
  rw [Finset.sum_insert hat, Finset.sum_insert hat]
  simp only [ne_self_iff_false, false_and, ↓reduceIte, zero_add]
  have ha_sum : (∑ j ∈ t, if j ≠ a ∧ ¬ Disjoint (B a) (B j) then
        ∏ x ∈ B a ∪ B j, (p x : ℝ) else 0) =
      ∑ j ∈ t, if ¬ Disjoint (B a) (B j) then ∏ x ∈ B a ∪ B j, (p x : ℝ) else 0 :=
    Finset.sum_congr rfl fun j hjt ↦ by
      have hne : j ≠ a := fun heq ↦ hat (heq ▸ hjt)
      simp [hne]
  have h_each : ∀ i ∈ t,
      (∑ j ∈ insert a t, if j ≠ i ∧ ¬ Disjoint (B i) (B j) then
        ∏ x ∈ B i ∪ B j, (p x : ℝ) else 0) =
      (∑ j ∈ t, if j ≠ i ∧ ¬ Disjoint (B i) (B j) then
        ∏ x ∈ B i ∪ B j, (p x : ℝ) else 0) +
      if ¬ Disjoint (B a) (B i) then ∏ x ∈ B a ∪ B i, (p x : ℝ) else 0 := fun i hit ↦ by
    rw [Finset.sum_insert hat]
    have hne : a ≠ i := fun heq ↦ hat (heq ▸ hit)
    by_cases hdj : Disjoint (B a) (B i)
    · have hdj' : Disjoint (B i) (B a) := hdj.symm; simp [hdj, hdj']
    · have hdj' : ¬ Disjoint (B i) (B a) := fun h ↦ hdj h.symm
      simp [hne, hdj, hdj', Finset.union_comm (B i) (B a), add_comm]
  rw [ha_sum, Finset.sum_congr rfl h_each, Finset.sum_add_distrib]
  linarith

private lemma janson_het_exp_sub_half_delta_le {Ω α : Type*} [Finite Ω] [DecidableEq Ω]
    [DecidableEq α] (p : Ω → unitInterval) (s : Finset α) (B : α → Finset Ω) :
    (bernoulliProdMeasure p).real
        (⋂ i ∈ s, {ω : Ω → Bool | (B i : Set Ω) ⊆ {x | ω x = true}}ᶜ) ≤
      Real.exp (-(∑ i ∈ s, ∏ x ∈ B i, (p x : ℝ)) +
        (∑ i ∈ s, ∑ j ∈ s.filter (fun j ↦ j ≠ i ∧ ¬ Disjoint (B i) (B j)),
          ∏ x ∈ B i ∪ B j, (p x : ℝ)) / 2) := by
  have hind : ∀ K : Finset α,
      ∃ S_half : ℝ,
        2 * S_half =
          (∑ i ∈ K, ∑ j ∈ K.filter (fun j ↦ j ≠ i ∧ ¬ Disjoint (B i) (B j)),
            ∏ x ∈ B i ∪ B j, (p x : ℝ)) ∧
        (bernoulliProdMeasure p).real
            (⋂ i ∈ K, {ω : Ω → Bool | (B i : Set Ω) ⊆ {x | ω x = true}}ᶜ) ≤
          Real.exp (-(∑ i ∈ K, ∏ x ∈ B i, (p x : ℝ)) + S_half) := by
    intro K
    induction K using Finset.induction with
    | empty => exact ⟨0, by simp, by simp [probReal_univ]⟩
    | insert a t hat ih =>
      obtain ⟨Sh, hSh_eq, hSh_le⟩ := ih
      let stepSum : ℝ := ∑ j ∈ t.filter (fun j ↦ ¬ Disjoint (B a) (B j)),
        ∏ x ∈ B a ∪ B j, (p x : ℝ)
      refine ⟨Sh + stepSum, ordered_delta_insert_eq p hat B hSh_eq, ?_⟩
      let pa : ℝ := ∏ x ∈ B a, (p x : ℝ)
      have hpa_eq : (bernoulliProdMeasure p).real
          {ω : Ω → Bool | (B a : Set Ω) ⊆ {x | ω x = true}} = pa :=
        bernoulliProdMeasure_real_subset_trueSet p (B a)
      have hstep_eq : (∑ j ∈ t.filter (fun j ↦ ¬ Disjoint (B a) (B j)),
          (bernoulliProdMeasure p).real
            {ω : Ω → Bool | ((B a ∪ B j : Finset Ω) : Set Ω) ⊆ {x | ω x = true}}) = stepSum :=
        Finset.sum_congr rfl fun j _ ↦ bernoulliProdMeasure_real_subset_trueSet p (B a ∪ B j)
      have hpa_le1 : pa ≤ 1 := hpa_eq ▸ measureReal_le_one
      have hstep_nn : 0 ≤ stepSum :=
        Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun x _ ↦ (p x).2.1
      have hfac_exp : 1 - pa + stepSum ≤ Real.exp (-pa + stepSum) := by
        linarith [Real.add_one_le_exp (-pa + stepSum)]
      have hstep_bs := boppana_spencer_step_het p t B a
      rw [hpa_eq, hstep_eq] at hstep_bs
      rw [Finset.set_biInter_insert, Finset.sum_insert hat]
      calc (bernoulliProdMeasure p).real
              ({ω : Ω → Bool | (B a : Set Ω) ⊆ {x | ω x = true}}ᶜ ∩
                ⋂ i ∈ t, {ω : Ω → Bool | (B i : Set Ω) ⊆ {x | ω x = true}}ᶜ)
          ≤ (bernoulliProdMeasure p).real
              (⋂ i ∈ t, {ω : Ω → Bool | (B i : Set Ω) ⊆ {x | ω x = true}}ᶜ) *
              (1 - pa + stepSum) := hstep_bs
        _ ≤ Real.exp (-(∑ i ∈ t, ∏ x ∈ B i, (p x : ℝ)) + Sh) * Real.exp (-pa + stepSum) :=
            mul_le_mul hSh_le hfac_exp (by linarith) (Real.exp_pos _).le
        _ = Real.exp (-(pa + ∑ i ∈ t, ∏ x ∈ B i, (p x : ℝ)) + (Sh + stepSum)) := by
            rw [← Real.exp_add]; congr 1; ring
  obtain ⟨S_half, hSh_eq, hSh_le⟩ := hind s
  have hSh_div : S_half =
      (∑ i ∈ s, ∑ j ∈ s.filter (fun j ↦ j ≠ i ∧ ¬ Disjoint (B i) (B j)),
        ∏ x ∈ B i ∪ B j, (p x : ℝ)) / 2 := by linarith
  rwa [hSh_div] at hSh_le

private lemma exists_subset_subsample_het {α : Type*} [DecidableEq α] (s : Finset α)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (m : α → ℝ) (d : α → α → ℝ) :
    ∃ J ⊆ s,
      -(∑ i ∈ J, m i) + (∑ i ∈ J, ∑ j ∈ J.filter (· ≠ i), d i j) / 2 ≤
        -q * (∑ i ∈ s, m i) + q ^ 2 * (∑ i ∈ s, ∑ j ∈ s.filter (· ≠ i), d i j) / 2 := by
  let qI : unitInterval := ⟨q, hq0, hq1⟩
  let Pq : Measure (s → Bool) := bernoulliProdMeasure (fun _ : s ↦ qI)
  let ind1 : s → (s → Bool) → ℝ := fun x ω ↦ if ω x = true then 1 else 0
  let ind2 : s → s → (s → Bool) → ℝ := fun x y ω ↦ if ω x = true ∧ ω y = true then 1 else 0
  have h_ind1 : ∀ x : s, ∫ ω, ind1 x ω ∂Pq = q := fun x ↦ by
    have hm : MeasurableSet {ω : s → Bool | ω x = true} :=
      (measurableSet_singleton true).preimage (measurable_pi_apply x)
    have heq : ind1 x = {ω : s → Bool | ω x = true}.indicator (1 : (s → Bool) → ℝ) := by
      ext ω; by_cases h : ω x = true <;> simp [ind1, h]
    rw [heq, integral_indicator_one hm]
    exact bernoulliProdMeasure_real_eval_true (fun _ : s ↦ qI) x
  have h_ind2 : ∀ x y : s, y ≠ x → ∫ ω, ind2 x y ω ∂Pq = q ^ 2 := fun x y hxy ↦ by
    have hmx : MeasurableSet {ω : s → Bool | ω x = true} :=
      (measurableSet_singleton true).preimage (measurable_pi_apply x)
    have hmy : MeasurableSet {ω : s → Bool | ω y = true} :=
      (measurableSet_singleton true).preimage (measurable_pi_apply y)
    have heq : ind2 x y =
        ({ω : s → Bool | ω x = true} ∩ {ω : s → Bool | ω y = true}).indicator
          (1 : (s → Bool) → ℝ) := by
      ext ω; by_cases hx : ω x = true <;> by_cases hy : ω y = true <;> simp [ind2, hx, hy]
    have hind := (iIndepFun_eval_bernoulliProdMeasure (fun _ : s ↦ qI)).indepFun hxy.symm
    have hprob := hind.measure_inter_preimage_eq_mul {true} {true}
      (measurableSet_singleton true) (measurableSet_singleton true)
    rw [heq, integral_indicator_one (hmx.inter hmy), measureReal_def]
    change (Pq ((fun ω : s → Bool ↦ ω x) ⁻¹' {true} ∩
      (fun ω : s → Bool ↦ ω y) ⁻¹' {true})).toReal = q ^ 2
    rw [hprob, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
    have hx_ev := bernoulliProdMeasure_real_eval_true (fun _ : s ↦ qI) x
    have hy_ev := bernoulliProdMeasure_real_eval_true (fun _ : s ↦ qI) y
    change Pq.real {ω | ω x = true} * Pq.real {ω | ω y = true} = q ^ 2
    rw [hx_ev, hy_ev]; change q * q = q ^ 2; ring
  let Φ : (s → Bool) → ℝ := fun ω ↦
    -(∑ x : s, m x * ind1 x ω) +
      (∑ x : s, ∑ y ∈ Finset.univ.filter (· ≠ x), d x y * ind2 x y ω) / 2
  have hint_Φ : ∫ ω, Φ ω ∂Pq =
      -q * (∑ i ∈ s, m i) + q ^ 2 * (∑ i ∈ s, ∑ j ∈ s.filter (· ≠ i), d i j) / 2 := by
    dsimp only [Φ]
    rw [integral_add Integrable.of_finite Integrable.of_finite, integral_neg, integral_div,
      integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite),
      integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
    congr 1
    · simp_rw [integral_const_mul, h_ind1, ← Finset.sum_mul, Finset.sum_coe_sort s]; ring
    · congr 1
      simp_rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite), integral_const_mul]
      have h2 : (∑ x : s, ∑ y ∈ Finset.univ.filter (· ≠ x), d x y * ∫ ω, ind2 x y ω ∂Pq) =
          ∑ x : s, ∑ y ∈ Finset.univ.filter (· ≠ x), d x y * q ^ 2 :=
        Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y hy ↦ by
          rw [h_ind2 x y (Finset.mem_filter.mp hy).2]
      rw [h2]
      have hpull : (∑ x : s, ∑ y ∈ Finset.univ.filter (· ≠ x), d x y * q ^ 2) =
          q ^ 2 * ∑ x : s, ∑ y ∈ Finset.univ.filter (· ≠ x), d x y := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [hpull]
      congr 1
      rw [← Finset.sum_coe_sort s]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_coe_sort s]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hyx : y = x
      · subst hyx; simp
      · simp [hyx, Subtype.val_injective.ne hyx]
  obtain ⟨ω₀, -, hmin⟩ := Finset.exists_min_image Finset.univ Φ Finset.univ_nonempty
  have hω₀ : Φ ω₀ ≤ ∫ ω, Φ ω ∂Pq := by
    have hle : ∫ _, Φ ω₀ ∂Pq ≤ ∫ ω, Φ ω ∂Pq :=
      integral_mono Integrable.of_finite Integrable.of_finite fun ω ↦ hmin ω (Finset.mem_univ ω)
    simpa [probReal_univ] using hle
  let Jsub : Finset s := Finset.univ.filter (fun x : s ↦ ω₀ x = true)
  let J : Finset α := Jsub.map ⟨Subtype.val, Subtype.val_injective⟩
  have hJs : J ⊆ s := fun a ha ↦ by rcases Finset.mem_map.mp ha with ⟨x, _, rfl⟩; exact x.2
  refine ⟨J, hJs, ?_⟩
  have hval_eq : -(∑ i ∈ J, m i) + (∑ i ∈ J, ∑ j ∈ J.filter (· ≠ i), d i j) / 2 = Φ ω₀ := by
    dsimp only [Φ, J, Jsub, ind1, ind2]
    congr 1
    · congr 1
      rw [Finset.sum_map, Finset.sum_filter]
      exact Finset.sum_congr rfl fun x _ ↦ by
        dsimp only [Function.Embedding.coeFn_mk]; split_ifs <;> ring
    · congr 1
      rw [Finset.sum_map, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      dsimp only [Function.Embedding.coeFn_mk]
      cases hx : ω₀ x
      · simp
      · simp only [↓reduceIte, true_and]
        rw [Finset.sum_filter, Finset.sum_map, Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        dsimp only [Function.Embedding.coeFn_mk]
        by_cases hyx : y = x
        · subst hyx; simp [hx]
        · have hval : (y : α) ≠ (x : α) := Subtype.val_injective.ne hyx
          cases hy : ω₀ y <;> simp [hyx, hval]
  rw [hval_eq, ← hint_Φ]
  exact hω₀

private lemma two_mul_jansonHetDelta_eq {Ω : Type*} [DecidableEq Ω] {k : ℕ}
    (p : Ω → unitInterval) (B : Fin k → Finset Ω) :
    2 * jansonHetDelta p B =
      ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j ≠ i ∧ ¬ Disjoint (B i) (B j)),
        ∏ x ∈ B i ∪ B j, (p x : ℝ) := by
  rw [jansonHetDelta_def]
  simp_rw [Finset.sum_filter]
  have hswap : (∑ i : Fin k, ∑ j : Fin k,
        if j < i ∧ ¬ Disjoint (B i) (B j) then ∏ x ∈ B i ∪ B j, (p x : ℝ) else 0) =
      ∑ i : Fin k, ∑ j : Fin k,
        if i < j ∧ ¬ Disjoint (B i) (B j) then ∏ x ∈ B i ∪ B j, (p x : ℝ) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hdj : Disjoint (B j) (B i)
    · simp [hdj, hdj.symm]
    · have hdj' : ¬ Disjoint (B i) (B j) := fun h ↦ hdj h.symm
      simp [hdj, hdj', Finset.union_comm (B j) (B i)]
  have hsplit : (∑ i : Fin k, ∑ j : Fin k,
        if j ≠ i ∧ ¬ Disjoint (B i) (B j) then ∏ x ∈ B i ∪ B j, (p x : ℝ) else 0) =
      (∑ i : Fin k, ∑ j : Fin k,
        if i < j ∧ ¬ Disjoint (B i) (B j) then ∏ x ∈ B i ∪ B j, (p x : ℝ) else 0) +
      (∑ i : Fin k, ∑ j : Fin k,
        if j < i ∧ ¬ Disjoint (B i) (B j) then ∏ x ∈ B i ∪ B j, (p x : ℝ) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have hne : j ≠ i := ne_of_gt hlt
      have hng : ¬ j < i := not_lt_of_gt hlt
      simp [hne, hlt, hng]
    · simp
    · have hne : j ≠ i := ne_of_lt hgt
      have hnl : ¬ i < j := not_lt_of_gt hgt
      simp [hne, hgt, hnl]
  linarith

private lemma janson_min_of_exp_bounds {P μ Δ : ℝ} (hμ0 : 0 ≤ μ) (hΔ_pos : 0 < Δ)
    (h1 : P ≤ Real.exp (-μ + Δ))
    (h2 : μ ≤ 2 * Δ → P ≤ Real.exp (-μ ^ 2 / (4 * Δ))) :
    P ≤ Real.exp (-min (μ / 2) (μ ^ 2 / (4 * Δ))) := by
  by_cases hle : μ ≤ 2 * Δ
  · have hmin : min (μ / 2) (μ ^ 2 / (4 * Δ)) = μ ^ 2 / (4 * Δ) := by
      refine min_eq_right ?_
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    rw [hmin, ← neg_div]
    exact h2 hle
  · push Not at hle
    have hmin : min (μ / 2) (μ ^ 2 / (4 * Δ)) = μ / 2 := by
      refine min_eq_left ?_
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    rw [hmin]
    exact h1.trans (Real.exp_le_exp.mpr (by linarith))

/-- **Janson's inequality** (Theorem 5.2, positive-correlation case `0 < Δ`): for a finite
set `Ω`, independent inclusion probabilities `p : Ω → unitInterval`, and subsets
`B : Fin k → Finset Ω` with `0 < jansonHetDelta p B`,
`Pr(∀ i, ¬ B i ⊆ R) ≤ exp (-min (μ / 2) (μ^2 / (4 * Δ)))`. -/
theorem thm_janson {Ω : Type*} [Finite Ω] [DecidableEq Ω] {k : ℕ}
    (p : Ω → unitInterval) (B : Fin k → Finset Ω) (hΔ_pos : 0 < jansonHetDelta p B) :
    (bernoulliProdMeasure p).real
        {ω : Ω → Bool | ∀ i : Fin k, ¬ ((B i : Set Ω) ⊆ {x : Ω | ω x = true})} ≤
      Real.exp (-min (jansonHetMean p B / 2)
        ((jansonHetMean p B) ^ 2 / (4 * jansonHetDelta p B))) := by
  set μ := jansonHetMean p B
  set Δ := jansonHetDelta p B
  have hset : {ω : Ω → Bool | ∀ i : Fin k, ¬ ((B i : Set Ω) ⊆ {x : Ω | ω x = true})} =
      ⋂ i ∈ (Finset.univ : Finset (Fin k)),
        {ω : Ω → Bool | (B i : Set Ω) ⊆ {x : Ω | ω x = true}}ᶜ := by
    ext ω; simp
  rw [hset]
  refine janson_min_of_exp_bounds (jansonHetMean_nonneg p B) hΔ_pos ?_ ?_
  · have h := janson_het_exp_sub_half_delta_le p Finset.univ B
    rw [← jansonHetMean_def, ← two_mul_jansonHetDelta_eq] at h
    have halg : -μ + 2 * Δ / 2 = -μ + Δ := by ring
    rwa [halg] at h
  · intro hμ_le
    let q : ℝ := μ / (2 * Δ)
    have hq0 : 0 ≤ q := div_nonneg (jansonHetMean_nonneg p B) (by positivity)
    have hq1 : q ≤ 1 := (div_le_one (by positivity)).mpr hμ_le
    let m : Fin k → ℝ := fun i ↦ ∏ x ∈ B i, (p x : ℝ)
    let d : Fin k → Fin k → ℝ := fun i j ↦
      if ¬ Disjoint (B i) (B j) then ∏ x ∈ B i ∪ B j, (p x : ℝ) else 0
    obtain ⟨J, -, hJ_le⟩ := exists_subset_subsample_het Finset.univ hq0 hq1 m d
    have hd_eq : ∀ K : Finset (Fin k),
        (∑ i ∈ K, ∑ j ∈ K.filter (· ≠ i), d i j) =
          ∑ i ∈ K, ∑ j ∈ K.filter (fun j ↦ j ≠ i ∧ ¬ Disjoint (B i) (B j)),
            ∏ x ∈ B i ∪ B j, (p x : ℝ) := fun K ↦ by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [d]; split_ifs <;> tauto
    rw [hd_eq J, hd_eq Finset.univ, ← two_mul_jansonHetDelta_eq] at hJ_le
    have hq_opt : -q * μ + q ^ 2 * (2 * Δ) / 2 = -μ ^ 2 / (4 * Δ) := by
      dsimp only [q]; field_simp [hΔ_pos.ne']; ring
    change -(∑ i ∈ J, ∏ x ∈ B i, (p x : ℝ)) +
        (∑ i ∈ J, ∑ j ∈ J.filter (fun j ↦ j ≠ i ∧ ¬ Disjoint (B i) (B j)),
          ∏ x ∈ B i ∪ B j, (p x : ℝ)) / 2 ≤ -q * μ + q ^ 2 * (2 * Δ) / 2 at hJ_le
    rw [hq_opt] at hJ_le
    have hmono : (bernoulliProdMeasure p).real
          (⋂ i ∈ (Finset.univ : Finset (Fin k)),
            {ω : Ω → Bool | (B i : Set Ω) ⊆ {x : Ω | ω x = true}}ᶜ) ≤
        (bernoulliProdMeasure p).real
          (⋂ i ∈ J, {ω : Ω → Bool | (B i : Set Ω) ⊆ {x : Ω | ω x = true}}ᶜ) := by
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro ω hω; simp only [Set.mem_iInter] at hω ⊢
      exact fun i _ ↦ hω i (Finset.mem_univ i)
    exact hmono.trans
      ((janson_het_exp_sub_half_delta_le p J B).trans (Real.exp_le_exp.mpr hJ_le))

/-- **Janson's inequality** (Theorem 5.2, zero-correlation case `Δ = 0`): when
`jansonHetDelta p B = 0`, `Pr(∀ i, ¬ B i ⊆ R) ≤ exp (-μ)`. -/
theorem thm_janson_of_delta_eq_zero {Ω : Type*} [Finite Ω] [DecidableEq Ω] {k : ℕ}
    (p : Ω → unitInterval) (B : Fin k → Finset Ω) (hΔ0 : jansonHetDelta p B = 0) :
    (bernoulliProdMeasure p).real
        {ω : Ω → Bool | ∀ i : Fin k, ¬ ((B i : Set Ω) ⊆ {x : Ω | ω x = true})} ≤
      Real.exp (-jansonHetMean p B) := by
  have hset : {ω : Ω → Bool | ∀ i : Fin k, ¬ ((B i : Set Ω) ⊆ {x : Ω | ω x = true})} =
      ⋂ i ∈ (Finset.univ : Finset (Fin k)),
        {ω : Ω → Bool | (B i : Set Ω) ⊆ {x : Ω | ω x = true}}ᶜ := by
    ext ω; simp
  rw [hset]
  have h := janson_het_exp_sub_half_delta_le p Finset.univ B
  rw [← jansonHetMean_def, ← two_mul_jansonHetDelta_eq, hΔ0] at h
  simpa using h

/-- **Janson's inequality** (Theorem 5.2, zero-correlation half-mean bound): when
`jansonHetDelta p B = 0`, `Pr(∀ i, ¬ B i ⊆ R) ≤ exp (-μ / 2)`. -/
theorem thm_janson_half_of_delta_eq_zero {Ω : Type*} [Finite Ω] [DecidableEq Ω] {k : ℕ}
    (p : Ω → unitInterval) (B : Fin k → Finset Ω) (hΔ0 : jansonHetDelta p B = 0) :
    (bernoulliProdMeasure p).real
        {ω : Ω → Bool | ∀ i : Fin k, ¬ ((B i : Set Ω) ⊆ {x : Ω | ω x = true})} ≤
      Real.exp (-jansonHetMean p B / 2) :=
  (thm_janson_of_delta_eq_zero p B hΔ0).trans
    (Real.exp_le_exp.mpr (by linarith [jansonHetMean_nonneg p B]))

/-- **Monotonicity of Janson's exponential bound**: `exp (-min (μ / 2) (μ^2 / (4 * Δ)))` is
antitone in `μ ≥ 0` and monotone in `Δ > 0`. -/
theorem exp_neg_min_janson_mono {μ₀ μ Δ Δ₀ : ℝ}
    (hμ₀ : 0 ≤ μ₀) (hμ : μ₀ ≤ μ) (hΔ : 0 < Δ) (hΔ₀ : Δ ≤ Δ₀) :
    Real.exp (-min (μ / 2) (μ ^ 2 / (4 * Δ))) ≤
      Real.exp (-min (μ₀ / 2) (μ₀ ^ 2 / (4 * Δ₀))) := by
  refine Real.exp_le_exp.mpr (neg_le_neg (min_le_min ?_ ?_))
  · linarith
  · have hsq : μ₀ ^ 2 ≤ μ ^ 2 := pow_le_pow_left₀ hμ₀ hμ 2
    have hden : 0 < 4 * Δ := by positivity
    calc μ₀ ^ 2 / (4 * Δ₀) ≤ μ₀ ^ 2 / (4 * Δ) :=
          div_le_div_of_nonneg_left (sq_nonneg μ₀) hden (by linarith)
      _ ≤ μ ^ 2 / (4 * Δ) := div_le_div_of_nonneg_right hsq hden.le

/-- **Uniform-`p` set-Bernoulli Janson inequality** (`0 < Δ`): for `2 * Δ = jansonDelta u p s B`
with `0 < Δ`, `(setBer(u, p)).real {S | ∀ i ∈ s, ¬ B i ⊆ S} ≤
  exp (-min (jansonMean u p s B / 2) ((jansonMean u p s B)^2 / (4 * Δ)))`. -/
theorem setBernoulli_janson_min_le {ι α : Type*} (u : Set ι) (p : unitInterval)
    (s : Finset α) (B : α → Finset ι) {Δ : ℝ}
    (hΔ : 2 * Δ = jansonDelta u p s B) (hΔ_pos : 0 < Δ) :
    (setBer(u, p)).real {S : Set ι | ∀ i ∈ s, ¬ ((B i : Set ι) ⊆ S)} ≤
      Real.exp (-min (jansonMean u p s B / 2) ((jansonMean u p s B) ^ 2 / (4 * Δ))) := by
  have hset : {S : Set ι | ∀ i ∈ s, ¬ ((B i : Set ι) ⊆ S)} =
      ⋂ i ∈ s, {S : Set ι | (B i : Set ι) ⊆ S}ᶜ := by
    ext S; simp
  rw [hset]
  refine janson_min_of_exp_bounds (jansonMean_nonneg u p s B) hΔ_pos ?_ ?_
  · have h := janson_exp_sub_half_delta_le u p s B
    rw [← hΔ, show 2 * Δ / 2 = Δ by ring] at h
    exact h
  · intro hμ_le
    have h := janson_exp_sq_div_two_delta_le u p s B (by linarith) (by linarith)
    rw [← hΔ, show 2 * (2 * Δ) = 4 * Δ by ring] at h
    exact h

/-- **Uniform-`p` set-Bernoulli Janson inequality** (`Δ = 0` case): when `jansonDelta u p s B = 0`,
`(setBer(u, p)).real {S | ∀ i ∈ s, ¬ B i ⊆ S} ≤ exp (-jansonMean u p s B)`. -/
theorem setBernoulli_janson_of_delta_eq_zero {ι α : Type*} (u : Set ι) (p : unitInterval)
    (s : Finset α) (B : α → Finset ι) (hΔ0 : jansonDelta u p s B = 0) :
    (setBer(u, p)).real {S : Set ι | ∀ i ∈ s, ¬ ((B i : Set ι) ⊆ S)} ≤
      Real.exp (-jansonMean u p s B) := by
  have hset : {S : Set ι | ∀ i ∈ s, ¬ ((B i : Set ι) ⊆ S)} =
      ⋂ i ∈ s, {S : Set ι | (B i : Set ι) ⊆ S}ᶜ := by
    ext S; simp
  rw [hset]
  simpa [hΔ0] using janson_exp_sub_half_delta_le u p s B

/-- **Uniform-`p` set-Bernoulli Janson inequality** (`Δ = 0` half-mean bound): when
`jansonDelta u p s B = 0`, `(setBer(u, p)).real {S | ∀ i ∈ s, ¬ B i ⊆ S} ≤
  exp (-jansonMean u p s B / 2)`. -/
theorem setBernoulli_janson_half_of_delta_eq_zero {ι α : Type*} (u : Set ι) (p : unitInterval)
    (s : Finset α) (B : α → Finset ι) (hΔ0 : jansonDelta u p s B = 0) :
    (setBer(u, p)).real {S : Set ι | ∀ i ∈ s, ¬ ((B i : Set ι) ⊆ S)} ≤
      Real.exp (-jansonMean u p s B / 2) :=
  (setBernoulli_janson_of_delta_eq_zero u p s B hΔ0).trans
    (Real.exp_le_exp.mpr (by linarith [jansonMean_nonneg u p s B]))

private noncomputable def halfUnit : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

private lemma setBernoulli_half_avoid_eq_card_div_pow {Ω α : Type*} [Fintype Ω] [DecidableEq Ω]
    (s : Finset α) (B : α → Finset Ω) :
    (setBer((Set.univ : Set Ω), halfUnit)).real {S : Set Ω | ∀ i ∈ s, ¬ ((B i : Set Ω) ⊆ S)} =
      (#((Finset.univ : Finset (Finset Ω)).filter (fun R ↦ ∀ i ∈ s, ¬ B i ⊆ R)) : ℝ) /
        (2 ^ Fintype.card Ω : ℝ) := by
  let E_set : Set (Set Ω) := {S : Set Ω | ∀ i ∈ s, ¬ ((B i : Set Ω) ⊆ S)}
  have hE_eq : E_set = ⋂ i ∈ s, {S : Set Ω | (B i : Set Ω) ⊆ S}ᶜ := by ext S; simp [E_set]
  have hm_Eset : MeasurableSet E_set := by
    rw [hE_eq]; exact s.measurableSet_biInter fun i _ ↦ (measurableSet_subset_finset (B i)).compl
  have hmap := map_trueSet_bernoulliHomMeasure_eq_setBernoulli Ω halfUnit
  have hmeas_toSet : Measurable (fun ω : Ω → Bool ↦ {x : Ω | ω x = true}) :=
    (trueSetMeasurableEquiv Ω).measurable
  let P : Finset Ω → Prop := fun R ↦ ∀ i ∈ s, ¬ B i ⊆ R
  have hreal_hom : (setBer((Set.univ : Set Ω), halfUnit)).real E_set =
      (bernoulliHomMeasure Ω halfUnit).real
        {ω : Ω → Bool | P (Finset.univ.filter (fun x : Ω ↦ ω x = true))} := by
    rw [← hmap, map_measureReal_apply hmeas_toSet hm_Eset]
    congr 1; ext ω
    simp [E_set, P, Set.subset_def, Finset.subset_iff]
  rw [hreal_hom, bernoulliHomMeasure_def]
  let A_bool : Finset (Ω → Bool) :=
    Finset.univ.filter (fun ω : Ω → Bool ↦ P (Finset.univ.filter (fun x : Ω ↦ ω x = true)))
  have hA_coe : (A_bool : Set (Ω → Bool)) =
      {ω : Ω → Bool | P (Finset.univ.filter (fun x : Ω ↦ ω x = true))} := by
    ext ω; simp [A_bool]
  rw [← hA_coe, bernoulliProdMeasure_real_apply_finset]
  have hterm : ∀ ω : Ω → Bool,
      (∏ x : Ω, (halfUnit : ℝ) ^ (ω x).toNat * (1 - (halfUnit : ℝ)) ^ (1 - (ω x).toNat)) =
        ((2 : ℝ) ^ Fintype.card Ω)⁻¹ := fun ω ↦ by
    have h1 : ∀ x : Ω,
        (halfUnit : ℝ) ^ (ω x).toNat * (1 - (halfUnit : ℝ)) ^ (1 - (ω x).toNat) = 1 / 2 :=
      fun x ↦ by cases ω x <;> norm_num [halfUnit]
    rw [Finset.prod_congr rfl (fun x _ ↦ h1 x), Finset.prod_const, Finset.card_univ, one_div,
      inv_pow]
  have hsum : (∑ ω ∈ A_bool, ∏ x : Ω,
        (halfUnit : ℝ) ^ (ω x).toNat * (1 - (halfUnit : ℝ)) ^ (1 - (ω x).toNat)) =
      (#A_bool : ℝ) / ((2 : ℝ) ^ Fintype.card Ω) := by
    rw [Finset.sum_congr rfl (fun ω _ ↦ hterm ω), Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  rw [hsum]
  have hcard : #A_bool = #((Finset.univ : Finset (Finset Ω)).filter P) := by
    refine Finset.card_bij (fun (ω : Ω → Bool) _ ↦ Finset.univ.filter (fun x : Ω ↦ ω x = true))
      (fun ω hω ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hω).2⟩)
      (fun ω₁ _ ω₂ _ heq ↦ ?_) (fun R hR ↦ ?_)
    · ext x
      have hx : x ∈ Finset.univ.filter (fun y : Ω ↦ ω₁ y = true) ↔
          x ∈ Finset.univ.filter (fun y : Ω ↦ ω₂ y = true) := by rw [heq]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      cases h1 : ω₁ x <;> cases h2 : ω₂ x <;> simp_all
    · refine ⟨fun x ↦ decide (x ∈ R), ?_, ?_⟩
      · have hR_eq : Finset.univ.filter (fun x : Ω ↦ decide (x ∈ R) = true) = R := by
          ext x; simp
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simpa [hR_eq] using (Finset.mem_filter.mp hR).2
      · ext x; simp
  rw [hcard]

private lemma jansonMean_half_eq {Ω α : Type*} (s : Finset α) (B : α → Finset Ω) :
    jansonMean (Set.univ : Set Ω) halfUnit s B = ∑ i ∈ s, (1 / 2 : ℝ) ^ #(B i) := by
  rw [jansonMean_eq_sum_pow halfUnit (fun _ _ ↦ Set.subset_univ _)]
  rfl

private lemma jansonDelta_half_eq {Ω α : Type*} [DecidableEq Ω] [DecidableEq α]
    (s : Finset α) (B : α → Finset Ω) :
    jansonDelta (Set.univ : Set Ω) halfUnit s B =
      ∑ i ∈ s, ∑ j ∈ s.filter (fun j ↦ j ≠ i ∧ ¬ Disjoint (B i) (B j)),
        (1 / 2 : ℝ) ^ #(B i ∪ B j) := by
  rw [jansonDelta_eq_sum_pow halfUnit (fun _ _ ↦ Set.subset_univ _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> rfl

/-- **Finite-counting Janson inequality at `p = 1/2`** (`0 < Δ`): the fraction of subsets
`R : Finset Ω` containing none of `(B i)_{i ∈ s}` is at most
`exp (-min (μ / 2) (μ^2 / (4 * Δ)))`, where `μ = ∑ i ∈ s, (1/2)^#(B i)` and
`2 * Δ = ∑ i ∈ s, ∑ j ∈ s with j ≠ i ∧ ¬ Disjoint (B i) (B j), (1/2)^#(B i ∪ B j)`. -/
theorem finset_janson_card_div_pow_le {Ω α : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq α]
    (s : Finset α) (B : α → Finset Ω) {μ Δ : ℝ}
    (hμ : μ = ∑ i ∈ s, (1 / 2 : ℝ) ^ #(B i))
    (hΔ : 2 * Δ = ∑ i ∈ s, ∑ j ∈ s.filter (fun j ↦ j ≠ i ∧ ¬ Disjoint (B i) (B j)),
      (1 / 2 : ℝ) ^ #(B i ∪ B j))
    (hΔ_pos : 0 < Δ) :
    (#((Finset.univ : Finset (Finset Ω)).filter (fun R ↦ ∀ i ∈ s, ¬ B i ⊆ R)) : ℝ) /
        (2 ^ Fintype.card Ω : ℝ) ≤
      Real.exp (-min (μ / 2) (μ ^ 2 / (4 * Δ))) := by
  rw [← setBernoulli_half_avoid_eq_card_div_pow, hμ, ← jansonMean_half_eq]
  exact setBernoulli_janson_min_le (Set.univ : Set Ω) halfUnit s B
    (hΔ.trans (jansonDelta_half_eq s B).symm) hΔ_pos

/-- **Finite-counting Janson inequality at `p = 1/2`** (`Δ = 0` case): when the off-diagonal
correlation sum vanishes, the fraction of subsets avoiding all `(B i)_{i ∈ s}` is at most
`exp (-μ)`. -/
theorem finset_janson_card_div_pow_le_of_delta_eq_zero {Ω α : Type*} [Fintype Ω] [DecidableEq Ω]
    [DecidableEq α] (s : Finset α) (B : α → Finset Ω) {μ Δ : ℝ}
    (hμ : μ = ∑ i ∈ s, (1 / 2 : ℝ) ^ #(B i))
    (hΔ : 2 * Δ = ∑ i ∈ s, ∑ j ∈ s.filter (fun j ↦ j ≠ i ∧ ¬ Disjoint (B i) (B j)),
      (1 / 2 : ℝ) ^ #(B i ∪ B j))
    (hΔ0 : Δ = 0) :
    (#((Finset.univ : Finset (Finset Ω)).filter (fun R ↦ ∀ i ∈ s, ¬ B i ⊆ R)) : ℝ) /
        (2 ^ Fintype.card Ω : ℝ) ≤
      Real.exp (-μ) := by
  rw [← setBernoulli_half_avoid_eq_card_div_pow, hμ, ← jansonMean_half_eq]
  exact setBernoulli_janson_of_delta_eq_zero (Set.univ : Set Ω) halfUnit s B
    (by rw [jansonDelta_half_eq, ← hΔ, hΔ0, mul_zero])

/-- **Finite-counting Janson inequality at `p = 1/2`** (`Δ = 0` half-mean bound): when the
off-diagonal correlation sum vanishes, the fraction of subsets avoiding all `(B i)_{i ∈ s}` is at
most `exp (-μ / 2)`. -/
theorem finset_janson_card_div_pow_le_half_of_delta_eq_zero {Ω α : Type*} [Fintype Ω]
    [DecidableEq Ω] [DecidableEq α] (s : Finset α) (B : α → Finset Ω) {μ Δ : ℝ}
    (hμ : μ = ∑ i ∈ s, (1 / 2 : ℝ) ^ #(B i))
    (hΔ : 2 * Δ = ∑ i ∈ s, ∑ j ∈ s.filter (fun j ↦ j ≠ i ∧ ¬ Disjoint (B i) (B j)),
      (1 / 2 : ℝ) ^ #(B i ∪ B j))
    (hΔ0 : Δ = 0) :
    (#((Finset.univ : Finset (Finset Ω)).filter (fun R ↦ ∀ i ∈ s, ¬ B i ⊆ R)) : ℝ) /
        (2 ^ Fintype.card Ω : ℝ) ≤
      Real.exp (-μ / 2) := by
  have hμ0 : 0 ≤ μ := hμ ▸ Finset.sum_nonneg fun _ _ ↦ by positivity
  exact (finset_janson_card_div_pow_le_of_delta_eq_zero s B hμ hΔ hΔ0).trans
    (Real.exp_le_exp.mpr (by linarith))

end JansonInequality

/-! ### 3. Markov's inequality helpers -/

section MarkovHelpers

/-- **Markov's inequality** (`ℝ`-valued): for any integrable a.e.-nonnegative function `f : Ω → ℝ`
and any `t > 0`, `μ.real {ω | t ≤ f ω} ≤ (∫ ω, f ω ∂μ) / t`. -/
theorem markov_ge_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ}
    (hf : Integrable f μ) (hnn : 0 ≤ᵐ[μ] f) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ f ω} ≤ (∫ ω, f ω ∂μ) / t := by
  rw [le_div_iff₀ ht, mul_comm]
  exact mul_meas_ge_le_integral_of_nonneg hnn hf t

/-- **Strict two-expectation Markov bound**: for any integrable a.e.-nonnegative function
`f : Ω → ℝ`, `μ.real {ω | 2 * (∫ x, f x ∂μ) < f ω} < 1 / 2`. -/
theorem markov_gt_two_mul_lt_half {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ}
    (hf : Integrable f μ) (hnn : 0 ≤ᵐ[μ] f) :
    μ.real {ω | 2 * (∫ x, f x ∂μ) < f ω} < 1 / 2 := by
  let g : Ω → ℝ := fun ω ↦ max (hf.aestronglyMeasurable.mk f ω) 0
  have hg_meas : Measurable g := hf.aestronglyMeasurable.measurable_mk.max measurable_const
  have hg_nn : ∀ ω, 0 ≤ g ω := fun _ ↦ le_max_right _ _
  have hfg : f =ᵐ[μ] g := by
    filter_upwards [hf.aestronglyMeasurable.ae_eq_mk, hnn] with ω hmk hω
    have hω' : 0 ≤ f ω := hω
    rw [hmk]; exact (max_eq_left (hmk ▸ hω')).symm
  have hg_int : Integrable g μ := hf.congr hfg
  set m : ℝ := ∫ x, f x ∂μ
  have hm_eq : ∫ x, g x ∂μ = m := (integral_congr_ae hfg).symm
  have hm0 : 0 ≤ m := integral_nonneg_of_ae hnn
  let S : Set Ω := {ω | 2 * m < g ω}
  have hmS : MeasurableSet S := measurableSet_lt measurable_const hg_meas
  have hS_ae : {ω | 2 * m < f ω} =ᵐ[μ] S := by
    filter_upwards [hfg] with ω hω
    exact Iff.of_eq (congrArg (2 * m < ·) hω)
  have hreal_eq : μ.real {ω | 2 * m < f ω} = μ.real S := by
    rw [measureReal_def, measureReal_def, measure_congr hS_ae]
  rw [hreal_eq]
  by_cases hS0 : μ S = 0
  · rw [measureReal_def, hS0, ENNReal.toReal_zero]; norm_num
  · have hm_pos : 0 < m := by
      rcases hm0.eq_or_lt with hm_zero | hm_pos
      · exfalso
        have hg0 : g =ᵐ[μ] 0 :=
          (integral_eq_zero_iff_of_nonneg hg_nn hg_int).mp (hm_eq.trans hm_zero.symm)
        have hnull : μ S = 0 := by
          refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 hg0)
          simp only [S, Set.mem_ofPred_eq, Pi.zero_apply] at hω ⊢
          linarith
        exact hS0 hnull
      · exact hm_pos
    have hS_ne_top : μ S ≠ ⊤ := by
      have hsub : S ⊆ {ω | 2 * m ≤ g ω} := fun ω (hω : 2 * m < g ω) ↦ le_of_lt hω
      have hlt : ∫⁻ ω, ENNReal.ofReal (g ω) ∂μ < ⊤ := by
        have hnorm : ∀ ω, ENNReal.ofReal (g ω) = ‖g ω‖ₑ := fun ω ↦ by
          rw [Real.eNorm_eq_ofReal (hg_nn ω)]
        simp_rw [hnorm]
        exact hg_int.2
      have hmul : ENNReal.ofReal (2 * m) * μ {ω | 2 * m ≤ g ω} ≤
          ∫⁻ ω, ENNReal.ofReal (g ω) ∂μ := by
        have hle := mul_meas_ge_le_lintegral₀ (μ := μ) (hg_meas.ennreal_ofReal.aemeasurable)
          (ENNReal.ofReal (2 * m))
        calc ENNReal.ofReal (2 * m) * μ {ω | 2 * m ≤ g ω}
            ≤ ENNReal.ofReal (2 * m) * μ {ω | ENNReal.ofReal (2 * m) ≤ ENNReal.ofReal (g ω)} := by
              gcongr; intro hω; exact ENNReal.ofReal_le_ofReal hω
          _ ≤ ∫⁻ ω, ENNReal.ofReal (g ω) ∂μ := hle
      have hlt_mul : ENNReal.ofReal (2 * m) * μ {ω | 2 * m ≤ g ω} < ⊤ := hmul.trans_lt hlt
      have hfin : μ {ω | 2 * m ≤ g ω} ≠ ⊤ := by
        intro htop
        rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne'] at hlt_mul
        exact lt_irrefl ⊤ hlt_mul
      exact ne_top_of_le_ne_top hfin (measure_mono hsub)
    have hint_diff : IntegrableOn (fun ω ↦ g ω - 2 * m) S μ :=
      hg_int.integrableOn.sub (integrableOn_const hS_ne_top)
    have hdiff_pos : 0 < ∫ ω in S, (g ω - 2 * m) ∂μ := by
      have hnn_S : ∀ᵐ ω ∂(μ.restrict S), 0 ≤ g ω - 2 * m := by
        filter_upwards [ae_restrict_mem hmS] with ω hω
        have hω' : 2 * m < g ω := hω
        linarith
      have hge0 : 0 ≤ ∫ ω in S, (g ω - 2 * m) ∂μ := integral_nonneg_of_ae hnn_S
      refine lt_of_le_of_ne hge0 (fun h0 ↦ hS0 ?_)
      have hae0 : (fun ω ↦ g ω - 2 * m) =ᵐ[μ.restrict S] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae hnn_S hint_diff).mp h0.symm
      have hnull : (μ.restrict S) S = 0 := by
        refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 hae0)
        simp only [S, Set.mem_ofPred_eq, Pi.zero_apply] at hω ⊢
        linarith
      rwa [Measure.restrict_apply_self] at hnull
    have hsplit : ∫ ω in S, (g ω - 2 * m) ∂μ =
        (∫ ω in S, g ω ∂μ) - μ.real S * (2 * m) := by
      rw [integral_sub hg_int.integrableOn (integrableOn_const hS_ne_top), setIntegral_const,
        smul_eq_mul]
    have hle_m : ∫ ω in S, g ω ∂μ ≤ m := by
      rw [← hm_eq]
      exact setIntegral_le_integral hg_int (ae_of_all _ hg_nn)
    have hmul_lt : μ.real S * (2 * m) < m := by linarith
    have hdiv : μ.real S < m / (2 * m) := (lt_div_iff₀ (by positivity)).mpr hmul_lt
    have hhalf : m / (2 * m) = 1 / 2 := by field_simp [hm_pos.ne']
    rwa [hhalf] at hdiv

private lemma cell_eq_subset_inter_disjoint {ι : Type*} [DecidableEq ι] {u : Set ι}
    (hu : u.Finite) {A : Finset ι} (hAU : A ⊆ hu.toFinset) :
    {S : Set ι | S ∩ u = (A : Set ι)} =
      {S : Set ι | (A : Set ι) ⊆ S ∧ Disjoint ((hu.toFinset \ A : Finset ι) : Set ι) S} := by
  ext S
  simp only [Set.mem_ofPred_eq, Set.ext_iff, Set.mem_inter_iff, Finset.mem_coe, Set.subset_def,
    Set.disjoint_left, Finset.mem_sdiff, Set.Finite.mem_toFinset]
  refine ⟨fun h ↦ ⟨fun x hx ↦ ((h x).mpr hx).1, fun x ⟨hxu, hxA⟩ hxS ↦ hxA ((h x).mp ⟨hxS, hxu⟩)⟩,
    fun ⟨h1, h2⟩ x ↦ ⟨fun ⟨hxS, hxu⟩ ↦ ?_, fun hxA ↦ ⟨h1 x hxA, hu.mem_toFinset.mp (hAU hxA)⟩⟩⟩
  by_contra hxA
  exact h2 ⟨hxu, hxA⟩ hxS

private lemma eq_sum_indicator_of_inter_finite {ι : Type*} {u : Set ι} (hu : u.Finite)
    {f : Set ι → ℝ} (hf : ∀ S : Set ι, f (S ∩ u) = f S) :
    f = fun S ↦ ∑ A ∈ hu.toFinset.powerset,
      ({T : Set ι | T ∩ u = (A : Set ι)}).indicator (fun _ ↦ f (A : Set ι)) S := by
  classical
  ext S
  let A₀ : Finset ι := hu.toFinset.filter (· ∈ S)
  have hA₀_mem : A₀ ∈ hu.toFinset.powerset := Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  have hA₀_eq : S ∩ u = (A₀ : Set ι) := by
    ext x; simp [A₀, And.comm]
  rw [Finset.sum_eq_single A₀]
  · simp only [Set.indicator_of_mem (show S ∈ {T : Set ι | T ∩ u = (A₀ : Set ι)} from hA₀_eq)]
    exact (hf S).symm.trans (congrArg f hA₀_eq)
  · intro A _ hAne
    have hne : S ∩ u ≠ (A : Set ι) := fun h ↦ hAne (Finset.coe_injective (h.symm.trans hA₀_eq))
    simp [hne]
  · intro hnot; exact False.elim (hnot hA₀_mem)

/-- **Finite-support integrability on `setBer(u, p)`**: if `u : Set ι` is finite and `f : Set ι → ℝ`
depends only on `S ∩ u`, then `f` is integrable under `setBer(u, p)`. -/
theorem integrable_setBernoulli_of_finite {ι : Type*} {u : Set ι} (hu : u.Finite)
    (p : unitInterval) {f : Set ι → ℝ} (hf : ∀ S : Set ι, f (S ∩ u) = f S) :
    Integrable f setBer(u, p) := by
  classical
  have hcell_meas : ∀ A ∈ hu.toFinset.powerset,
      MeasurableSet {S : Set ι | S ∩ u = (A : Set ι)} := by
    intro A hA
    rw [cell_eq_subset_inter_disjoint hu (Finset.mem_powerset.mp hA)]
    exact (measurableSet_subset_finset A).inter (measurableSet_disjoint_finset (hu.toFinset \ A))
  rw [eq_sum_indicator_of_inter_finite hu hf]
  exact integrable_finsetSum hu.toFinset.powerset fun A hA ↦
    (integrable_const (f (A : Set ι))).indicator (hcell_meas A hA)

/-- **Finite-support expectation formula on `setBer(u, p)`**: if `u : Set ι` is finite and
`f : Set ι → ℝ` depends only on `S ∩ u`, then
`∫ S, f S ∂setBer(u, p) = ∑ A ∈ hu.toFinset.powerset, p^#A * (1 - p)^(#hu.toFinset - #A) * f A`. -/
theorem integral_setBernoulli_of_finite {ι : Type*} {u : Set ι} (hu : u.Finite)
    (p : unitInterval) {f : Set ι → ℝ} (hf : ∀ S : Set ι, f (S ∩ u) = f S) :
    ∫ S, f S ∂setBer(u, p) =
      ∑ A ∈ hu.toFinset.powerset,
        (p : ℝ) ^ #A * (1 - (p : ℝ)) ^ (#hu.toFinset - #A) * f (A : Set ι) := by
  classical
  have hcell_meas : ∀ A ∈ hu.toFinset.powerset,
      MeasurableSet {S : Set ι | S ∩ u = (A : Set ι)} := by
    intro A hA
    rw [cell_eq_subset_inter_disjoint hu (Finset.mem_powerset.mp hA)]
    exact (measurableSet_subset_finset A).inter (measurableSet_disjoint_finset (hu.toFinset \ A))
  conv_lhs => rw [eq_sum_indicator_of_inter_finite hu hf]
  rw [integral_finsetSum hu.toFinset.powerset fun A hA ↦
    (integrable_const (f (A : Set ι))).indicator (hcell_meas A hA)]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  have hAU : A ⊆ hu.toFinset := Finset.mem_powerset.mp hA
  rw [integral_indicator_const _ (hcell_meas A hA), smul_eq_mul,
    cell_eq_subset_inter_disjoint hu hAU]
  have hAu : (A : Set ι) ⊆ u := fun x hx ↦ hu.mem_toFinset.mp (hAU hx)
  have hCu : ((hu.toFinset \ A : Finset ι) : Set ι) ⊆ u := fun x hx ↦
    hu.mem_toFinset.mp (Finset.mem_sdiff.mp (Finset.mem_coe.mp hx)).1
  rw [setBernoulli_real_subset_inter_disjoint_finset p hAu hCu Finset.disjoint_sdiff,
    Finset.card_sdiff, Finset.inter_eq_left.mpr hAU]

/-- **Markov's inequality on `setBer(u, p)`** for finite `u`: if `f : Set ι → ℝ` is nonnegative,
depends only on `S ∩ u`, and `0 < t`, then
`(setBer(u, p)).real {S | t ≤ f S} ≤ (∫ S, f S ∂setBer(u, p)) / t`. -/
theorem setBernoulli_markov_ge_le {ι : Type*} {u : Set ι} (hu : u.Finite) (p : unitInterval)
    {f : Set ι → ℝ} (hf : ∀ S : Set ι, f (S ∩ u) = f S) (hnn : ∀ S : Set ι, 0 ≤ f S)
    {t : ℝ} (ht : 0 < t) :
    (setBer(u, p)).real {S : Set ι | t ≤ f S} ≤ (∫ S, f S ∂setBer(u, p)) / t :=
  markov_ge_le (integrable_setBernoulli_of_finite hu p hf) (ae_of_all _ hnn) ht

/-- **Strict two-expectation Markov bound on `setBer(u, p)`** for finite `u`: if `f : Set ι → ℝ`
is nonnegative and depends only on `S ∩ u`, then
`(setBer(u, p)).real {S | 2 * (∫ T, f T ∂setBer(u, p)) < f S} < 1 / 2`. -/
theorem setBernoulli_markov_gt_two_mul_lt_half {ι : Type*} {u : Set ι} (hu : u.Finite)
    (p : unitInterval) {f : Set ι → ℝ} (hf : ∀ S : Set ι, f (S ∩ u) = f S)
    (hnn : ∀ S : Set ι, 0 ≤ f S) :
    (setBer(u, p)).real {S : Set ι | 2 * (∫ T, f T ∂setBer(u, p)) < f S} < 1 / 2 :=
  markov_gt_two_mul_lt_half (integrable_setBernoulli_of_finite hu p hf) (ae_of_all _ hnn)

end MarkovHelpers

end Papers.arxiv_1910_09208

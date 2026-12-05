module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Ganesa Moorthy, "Novel Approach to
   Infinite Products Using Multiplicative Modulus Function", arXiv:1912.03410 (v1),
   https://arxiv.org/abs/1912.03410v1. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_1912_03410.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Convergence Tests for Infinite Products

This module formalizes Section 5 of C. Ganesa Moorthy, *Novel Approach to Infinite Products
Using Multiplicative Modulus Function* (`arXiv:1912.03410v1`):

- Comparison test with `liminf`/`limsup` of `a_n^{1/t_n}` for summable positive weights `t_n`
  and its one-sided corollaries for `a_n ≥ 1` and `a_n ≤ 1`.
- Cauchy condensation test for decreasing sequences `a_n ≥ 1`.
- Alternating infinite products `∏_{n=0}^∞ a_n^{(-1)^n}` for strictly decreasing sequences
  converging to `1`, and the corollary for `1 - a_n`.
- Weighted and unweighted geometric means of partial products (Cesàro-type product means).
- Abel summation-by-parts convergence test for `∏_{k=0}^∞ b_k^{a_k}`.

## Main declarations

- `Papers.arxiv_1912_03410.hasSeqProd_of_liminf_limsup_rpow`: `liminf`/`limsup` power test
  with summable weights.
- `Papers.arxiv_1912_03410.hasSeqProd_of_one_le_limsup_rpow`,
  `Papers.arxiv_1912_03410.hasSeqProd_of_le_one_liminf_rpow`: one-sided corollaries for
  `a_n ≥ 1` and `a_n ≤ 1`.
- `Papers.arxiv_1912_03410.cauchy_condensation_prod`: Cauchy condensation test for antitone
  sequences `a_n ≥ 1`.
- `Papers.arxiv_1912_03410.altProdTerm`: alternating product term `a_n^{(-1)^n}`.
- `Papers.arxiv_1912_03410.seqMultipliable_altProdTerm`: convergence of alternating products
  for strictly antitone sequences tending to `1`.
- `Papers.arxiv_1912_03410.seqMultipliable_altProdTerm_one_sub`: alternating product test for
  `1 - a_n` with `a_n ∈ (0, 1)` strictly antitone to `0`.
- `Papers.arxiv_1912_03410.tendsto_weighted_geom_mean_partialProd`,
  `Papers.arxiv_1912_03410.tendsto_geom_mean_partialProd`: Cesàro-type convergence of
  weighted and unweighted geometric means of partial products.
- `Papers.arxiv_1912_03410.abel_summation_by_parts_prod`: Abel summation-by-parts convergence
  test for `∏_{k=0}^∞ b_k^{a_k}`.

## Source correspondence

- `main.tex`, Section 5 (Proposition 5.1, Corollary 5.2,
  Theorem 5.3, Definition 5.4, Theorem 5.5, Corollary 5.6, Theorem 5.7, Corollary 5.8,
  Theorem 5.9).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1912_03410

open Filter Finset
open scoped Topology ENNReal

private lemma finset_prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hag : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsg : ∀ i ∈ s, f i ≤ g i := fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hag (ih hs0 hsg) (Finset.prod_nonneg hs0) (le_trans ha0 hag)

private lemma finset_one_le_prod_of_le {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  simpa using finset_prod_le_prod_of_nonneg s (fun _ _ ↦ zero_le_one) hf

private lemma finset_prod_rpow_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    ∏ i ∈ s, f i ^ r = (∏ i ∈ s, f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [ih hs0, Real.mul_rpow ha0 (Finset.prod_nonneg hs0)]

private lemma summable_vanishing_Icc {t : ℕ → ℝ} (ht_pos : ∀ n, 0 < t n)
    (ht_sum : Summable t) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n₁, ∀ m n, n₁ ≤ m → m ≤ n → ∑ k ∈ Finset.Icc m n, t k < δ := by
  have hlim := ht_sum.hasSum.tendsto_sum_nat
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨n₁, hn₁⟩ := hlim (δ / 2) (half_pos hδ)
  refine ⟨n₁, fun m n hm hmn ↦ ?_⟩
  have hsub : Finset.Icc m n ⊆ Finset.Ico m (n + 1) := by
    intro k hk
    simp only [Finset.mem_Icc, Finset.mem_Ico] at hk ⊢
    omega
  have hsum_eq : ∑ k ∈ Finset.Ico m (n + 1), t k =
      (∑ k ∈ Finset.range (n + 1), t k) - (∑ k ∈ Finset.range m, t k) := by
    have hsplit : Finset.range (n + 1) = Finset.range m ∪ Finset.Ico m (n + 1) := by
      ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range m) (Finset.Ico m (n + 1)) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_range, Finset.mem_Ico] at hk1 hk2
      omega
    rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left]
  have hn_dist := hn₁ (n + 1) (by omega)
  have hm_dist := hn₁ m hm
  rw [Real.dist_eq, abs_lt] at hn_dist hm_dist
  calc ∑ k ∈ Finset.Icc m n, t k
      ≤ ∑ k ∈ Finset.Ico m (n + 1), t k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ (ht_pos k).le
    _ = (∑ k ∈ Finset.range (n + 1), t k) - (∑ k ∈ Finset.range m, t k) := hsum_eq
    _ < δ / 2 + δ / 2 := by linarith
    _ = δ := add_halves δ

/-- If `t` is a summable sequence of positive reals and `a` is a sequence of positive reals
such that `0 < liminf (a_n^{1/t_n})` and `limsup (a_n^{1/t_n}) < ∞`, then `∏_{n=0}^∞ a_n`
converges sequentially. -/
theorem hasSeqProd_of_liminf_limsup_rpow {a t : ℕ → ℝ} (ht_pos : ∀ n, 0 < t n)
    (ht_sum : Summable t) (ha_pos : ∀ n, 0 < a n)
    (hliminf : 0 < Filter.liminf (fun n ↦ ENNReal.ofReal (a n ^ (1 / t n))) atTop)
    (hlimsup : Filter.limsup (fun n ↦ ENNReal.ofReal (a n ^ (1 / t n))) atTop < ⊤) :
    SeqMultipliable a := by
  let f : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (a n ^ (1 / t n))
  have hle_lim : Filter.liminf f atTop ≤ Filter.limsup f atTop :=
    Filter.liminf_le_limsup
  obtain ⟨α_enn, hα_pos_enn, hα_lt⟩ := exists_between hliminf
  have hα_ne_top : α_enn ≠ ⊤ :=
    (lt_trans (lt_of_lt_of_le hα_lt hle_lim) hlimsup).ne
  let α' : ℝ := α_enn.toReal
  have hα'_pos : 0 < α' := ENNReal.toReal_pos hα_pos_enn.ne' hα_ne_top
  have hα'_eq : ENNReal.ofReal α' = α_enn := ENNReal.ofReal_toReal hα_ne_top
  obtain ⟨β_enn, hβ_gt, hβ_lt_top⟩ := exists_between hlimsup
  have hβ_pos_enn : 0 < β_enn :=
    lt_of_lt_of_le (lt_of_lt_of_le hα_pos_enn (le_trans hα_lt.le hle_lim)) hβ_gt.le
  let β' : ℝ := β_enn.toReal
  have hβ'_pos : 0 < β' := ENNReal.toReal_pos hβ_pos_enn.ne' hβ_lt_top.ne
  have hβ'_eq : ENNReal.ofReal β' = β_enn := ENNReal.ofReal_toReal hβ_lt_top.ne
  have hev_low : ∀ᶠ n in atTop, α' < a n ^ (1 / t n) := by
    have h1 := Filter.eventually_lt_of_lt_liminf (hα'_eq ▸ hα_lt)
    refine h1.mono fun n hn ↦ ?_
    exact (ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos (ha_pos n) _)).mp hn
  have hev_upp : ∀ᶠ n in atTop, a n ^ (1 / t n) < β' := by
    have h1 := Filter.eventually_lt_of_limsup_lt (hβ'_eq ▸ hβ_gt)
    refine h1.mono fun n hn ↦ ?_
    exact (ENNReal.ofReal_lt_ofReal_iff hβ'_pos).mp hn
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp (hev_low.and hev_upp)
  have hterm_bounds : ∀ n, n₀ ≤ n → α' ^ t n ≤ a n ∧ a n ≤ β' ^ t n := by
    intro n hn
    obtain ⟨hlow, hupp⟩ := hn₀ n hn
    have hpow_eq : (a n ^ (1 / t n)) ^ t n = a n := by
      rw [← Real.rpow_mul (ha_pos n).le, one_div_mul_cancel (ht_pos n).ne', Real.rpow_one]
    refine ⟨?_, ?_⟩
    · rw [← hpow_eq]
      exact Real.rpow_le_rpow hα'_pos.le hlow.le (ht_pos n).le
    · rw [← hpow_eq]
      exact Real.rpow_le_rpow (Real.rpow_nonneg (ha_pos n).le _) hupp.le (ht_pos n).le
  rw [hasSeqProd_iff_cauchy ha_pos]
  intro ε hε
  have hcont_α : ContinuousAt (fun x : ℝ ↦ α' ^ x) 0 :=
    (Real.continuous_const_rpow hα'_pos.ne').continuousAt
  have hcont_β : ContinuousAt (fun x : ℝ ↦ β' ^ x) 0 :=
    (Real.continuous_const_rpow hβ'_pos.ne').continuousAt
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hcont_α ε hε
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp hcont_β ε hε
  obtain ⟨n₁, hn₁⟩ := summable_vanishing_Icc ht_pos ht_sum (lt_min hδ₁_pos hδ₂_pos)
  refine ⟨max n₀ n₁, fun m n hm hmn ↦ ?_⟩
  let S : ℝ := ∑ k ∈ Finset.Icc m n, t k
  have hS_pos : 0 < S :=
    Finset.sum_pos (fun k _ ↦ ht_pos k) ⟨m, Finset.mem_Icc.mpr ⟨le_rfl, hmn⟩⟩
  have hS_lt : S < min δ₁ δ₂ := hn₁ m n (le_trans (le_max_right _ _) hm) hmn
  have hprod_low : α' ^ S ≤ ∏ k ∈ Finset.Icc m n, a k := by
    rw [Real.rpow_sum_of_pos hα'_pos]
    exact finset_prod_le_prod_of_nonneg _
      (fun k _ ↦ Real.rpow_nonneg hα'_pos.le _)
      (fun k hk ↦ (hterm_bounds k (le_trans (le_trans (le_max_left _ _) hm)
        (Finset.mem_Icc.mp hk).1)).1)
  have hprod_upp : ∏ k ∈ Finset.Icc m n, a k ≤ β' ^ S := by
    rw [Real.rpow_sum_of_pos hβ'_pos]
    exact finset_prod_le_prod_of_nonneg _
      (fun k _ ↦ (ha_pos k).le)
      (fun k hk ↦ (hterm_bounds k (le_trans (le_trans (le_max_left _ _) hm)
        (Finset.mem_Icc.mp hk).1)).2)
  have hα_close : 1 - ε < α' ^ S := by
    have h1 := hδ₁ (x := S) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hS_pos]
      exact lt_of_lt_of_le hS_lt (min_le_left _ _))
    rw [Real.dist_eq, Real.rpow_zero, abs_lt] at h1
    linarith
  have hβ_close : β' ^ S < 1 + ε := by
    have h1 := hδ₂ (x := S) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hS_pos]
      exact lt_of_lt_of_le hS_lt (min_le_right _ _))
    rw [Real.dist_eq, Real.rpow_zero, abs_lt] at h1
    linarith
  rw [abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- One-sided power convergence test for `a_n ≥ 1`: if `t_n > 0` is summable and
`limsup (a_n^{1/t_n}) < ∞`, then `∏_{n=0}^∞ a_n` converges sequentially. -/
theorem hasSeqProd_of_one_le_limsup_rpow {a t : ℕ → ℝ} (ht_pos : ∀ n, 0 < t n)
    (ht_sum : Summable t) (ha_one : ∀ n, 1 ≤ a n)
    (hlimsup : Filter.limsup (fun n ↦ ENNReal.ofReal (a n ^ (1 / t n))) atTop < ⊤) :
    SeqMultipliable a := by
  have ha_pos : ∀ n, 0 < a n := fun n ↦ lt_of_lt_of_le zero_lt_one (ha_one n)
  have hliminf : 0 < Filter.liminf (fun n ↦ ENNReal.ofReal (a n ^ (1 / t n))) atTop := by
    have hge : (1 : ℝ≥0∞) ≤
        Filter.liminf (fun n ↦ ENNReal.ofReal (a n ^ (1 / t n))) atTop := by
      refine Filter.le_liminf_of_le (h := Eventually.of_forall fun n ↦ ?_)
      have h1 : 1 ≤ a n ^ (1 / t n) :=
        Real.one_le_rpow (ha_one n) (one_div_nonneg.mpr (ht_pos n).le)
      simpa using ENNReal.ofReal_le_ofReal h1
    exact lt_of_lt_of_le zero_lt_one hge
  exact hasSeqProd_of_liminf_limsup_rpow ht_pos ht_sum ha_pos hliminf hlimsup

/-- One-sided power convergence test for `0 < a_n ≤ 1`: if `t_n > 0` is summable and
`0 < liminf (a_n^{1/t_n})`, then `∏_{n=0}^∞ a_n` converges sequentially. -/
theorem hasSeqProd_of_le_one_liminf_rpow {a t : ℕ → ℝ} (ht_pos : ∀ n, 0 < t n)
    (ht_sum : Summable t) (ha_pos : ∀ n, 0 < a n) (ha_one : ∀ n, a n ≤ 1)
    (hliminf : 0 < Filter.liminf (fun n ↦ ENNReal.ofReal (a n ^ (1 / t n))) atTop) :
    SeqMultipliable a := by
  have hlimsup : Filter.limsup (fun n ↦ ENNReal.ofReal (a n ^ (1 / t n))) atTop < ⊤ := by
    have hle : Filter.limsup (fun n ↦ ENNReal.ofReal (a n ^ (1 / t n))) atTop ≤ 1 := by
      refine Filter.limsup_le_of_le (h := Eventually.of_forall fun n ↦ ?_)
      have h1 : a n ^ (1 / t n) ≤ 1 :=
        Real.rpow_le_one (ha_pos n).le (ha_one n) (one_div_nonneg.mpr (ht_pos n).le)
      simpa using ENNReal.ofReal_le_ofReal h1
    exact lt_of_le_of_lt hle ENNReal.one_lt_top
  exact hasSeqProd_of_liminf_limsup_rpow ht_pos ht_sum ha_pos hliminf hlimsup

private lemma partialProd_le_condensed {a : ℕ → ℝ} (hant : Antitone a) (ha : ∀ n, 1 ≤ a n) :
    ∀ k, partialProd a (2 ^ (k + 1) - 2) ≤ partialProd (fun j ↦ a (2 ^ j - 1) ^ (2 ^ j)) k := by
  intro k
  induction k with
  | zero =>
    simp [partialProd_zero]
  | succ k ih =>
    have hsplit : Finset.range (2 ^ (k + 2) - 2 + 1) =
        Finset.range (2 ^ (k + 1) - 2 + 1) ∪ Finset.Ico (2 ^ (k + 1) - 1) (2 ^ (k + 2) - 1) := by
      have hp1 : 2 ≤ 2 ^ (k + 1) := Nat.le_self_pow (by omega) 2
      have hp2 : 2 ^ (k + 1) ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      ext i
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    have hdisj : Disjoint (Finset.range (2 ^ (k + 1) - 2 + 1))
        (Finset.Ico (2 ^ (k + 1) - 1) (2 ^ (k + 2) - 1)) := by
      have hp1 : 2 ≤ 2 ^ (k + 1) := Nat.le_self_pow (by omega) 2
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [Finset.mem_range, Finset.mem_Ico] at hi1 hi2
      omega
    have hblock : ∏ i ∈ Finset.Ico (2 ^ (k + 1) - 1) (2 ^ (k + 2) - 1), a i ≤
        a (2 ^ (k + 1) - 1) ^ (2 ^ (k + 1)) := by
      have hcard : (Finset.Ico (2 ^ (k + 1) - 1) (2 ^ (k + 2) - 1)).card = 2 ^ (k + 1) := by
        have hp1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
        have hpow : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by
          rw [pow_succ, mul_two]
        rw [Nat.card_Ico]
        omega
      calc ∏ i ∈ Finset.Ico (2 ^ (k + 1) - 1) (2 ^ (k + 2) - 1), a i
          ≤ ∏ _i ∈ Finset.Ico (2 ^ (k + 1) - 1) (2 ^ (k + 2) - 1), a (2 ^ (k + 1) - 1) :=
            finset_prod_le_prod_of_nonneg _
              (fun i _ ↦ le_trans zero_le_one (ha i))
              (fun i hi ↦ hant (Finset.mem_Ico.mp hi).1)
        _ = a (2 ^ (k + 1) - 1) ^ (2 ^ (k + 1)) := by
            rw [Finset.prod_const, hcard]
    rw [partialProd_def, hsplit, Finset.prod_union hdisj, ← partialProd_def, partialProd_succ]
    exact mul_le_mul ih hblock
      (Finset.prod_nonneg fun i _ ↦ le_trans zero_le_one (ha i))
      (Finset.prod_nonneg fun j _ ↦ pow_nonneg (le_trans zero_le_one (ha _)) _)

private lemma condensed_le_partialProd_sq {a : ℕ → ℝ} (hant : Antitone a) (ha : ∀ n, 1 ≤ a n) :
    ∀ k, partialProd (fun j ↦ a (2 ^ j - 1) ^ (2 ^ j)) k ≤ (partialProd a (2 ^ k - 1)) ^ 2 := by
  intro k
  induction k with
  | zero =>
    simp only [partialProd_zero, pow_zero, Nat.sub_self, pow_one]
    nlinarith [ha 0]
  | succ k ih =>
    have hsplit : Finset.range (2 ^ (k + 1) - 1 + 1) =
        Finset.range (2 ^ k - 1 + 1) ∪ Finset.Icc (2 ^ k) (2 ^ (k + 1) - 1) := by
      have hp1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have hp2 : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      ext i
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
      omega
    have hdisj : Disjoint (Finset.range (2 ^ k - 1 + 1))
        (Finset.Icc (2 ^ k) (2 ^ (k + 1) - 1)) := by
      have hp1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [Finset.mem_range, Finset.mem_Icc] at hi1 hi2
      omega
    have hblock : a (2 ^ (k + 1) - 1) ^ (2 ^ k) ≤
        ∏ i ∈ Finset.Icc (2 ^ k) (2 ^ (k + 1) - 1), a i := by
      have hcard : (Finset.Icc (2 ^ k) (2 ^ (k + 1) - 1)).card = 2 ^ k := by
        have hp1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
          rw [pow_succ, mul_two]
        rw [Nat.card_Icc]
        omega
      calc a (2 ^ (k + 1) - 1) ^ (2 ^ k)
          = ∏ _i ∈ Finset.Icc (2 ^ k) (2 ^ (k + 1) - 1), a (2 ^ (k + 1) - 1) := by
            rw [Finset.prod_const, hcard]
        _ ≤ ∏ i ∈ Finset.Icc (2 ^ k) (2 ^ (k + 1) - 1), a i :=
            finset_prod_le_prod_of_nonneg _
              (fun _ _ ↦ le_trans zero_le_one (ha _))
              (fun i hi ↦ hant (Finset.mem_Icc.mp hi).2)
    have hblock_sq : a (2 ^ (k + 1) - 1) ^ (2 ^ (k + 1)) ≤
        (∏ i ∈ Finset.Icc (2 ^ k) (2 ^ (k + 1) - 1), a i) ^ 2 := by
      have hpow : a (2 ^ (k + 1) - 1) ^ (2 ^ (k + 1)) =
          (a (2 ^ (k + 1) - 1) ^ (2 ^ k)) ^ 2 := by
        rw [← pow_mul, ← pow_succ]
      rw [hpow]
      exact pow_le_pow_left₀ (pow_nonneg (le_trans zero_le_one (ha _)) _) hblock 2
    rw [partialProd_succ, partialProd_def (a := a), hsplit, Finset.prod_union hdisj,
      ← partialProd_def, mul_pow]
    exact mul_le_mul ih hblock_sq
      (pow_nonneg (le_trans zero_le_one (ha _)) _)
      (sq_nonneg _)

/-- Cauchy condensation test for infinite products: for a nonincreasing sequence `a_n ≥ 1`,
`∏_{n=0}^∞ a_n` converges sequentially if and only if `∏_{k=0}^∞ a_{2^k - 1}^{2^k}`
converges sequentially. -/
theorem cauchy_condensation_prod {a : ℕ → ℝ} (hant : Antitone a) (ha : ∀ n, 1 ≤ a n) :
    SeqMultipliable a ↔ SeqMultipliable (fun k ↦ a (2 ^ k - 1) ^ (2 ^ k)) := by
  let b : ℕ → ℝ := fun k ↦ a (2 ^ k - 1) ^ (2 ^ k)
  have hb_ge : ∀ k, 1 ≤ b k := fun k ↦ one_le_pow₀ (ha (2 ^ k - 1))
  have ha_pos : ∀ n, 0 < a n := fun n ↦ lt_of_lt_of_le zero_lt_one (ha n)
  have ha_mono : Monotone (partialProd a) := by
    refine monotone_nat_of_le_succ fun n ↦ ?_
    rw [partialProd_succ]
    exact le_mul_of_one_le_right (partialProd_pos ha_pos n).le (ha (n + 1))
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨M, hM⟩ := hp.tendsto.bddAbove_range
    refine seqMultipliable_of_monotone_bddAbove hb_ge ⟨M ^ 2, fun k ↦ ?_⟩
    have hk1 := condensed_le_partialProd_sq hant ha k
    have hk2 : partialProd a (2 ^ k - 1) ≤ M := hM ⟨2 ^ k - 1, rfl⟩
    have hk3 : (partialProd a (2 ^ k - 1)) ^ 2 ≤ M ^ 2 :=
      pow_le_pow_left₀ (partialProd_pos ha_pos _).le hk2 2
    exact le_trans hk1 hk3
  · rintro ⟨q, hq⟩
    obtain ⟨M, hM⟩ := hq.tendsto.bddAbove_range
    refine seqMultipliable_of_monotone_bddAbove ha ⟨M, fun n ↦ ?_⟩
    have hn_le : n ≤ 2 ^ (n + 1) - 2 := by
      induction n with
      | zero => norm_num
      | succ n ih =>
        have hp : 2 ≤ 2 ^ (n + 1) := Nat.le_self_pow (by omega) 2
        have hpow : 2 ^ (n + 2) = 2 ^ (n + 1) + 2 ^ (n + 1) := by
          rw [pow_succ, mul_two]
        omega
    exact le_trans (le_trans (ha_mono hn_le) (partialProd_le_condensed hant ha n))
      (hM ⟨n, rfl⟩)

/-- The `n`-th term `a_n^{(-1)^n}` of an alternating infinite product. -/
@[expose] noncomputable def altProdTerm (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  a n ^ ((-1 : ℝ) ^ n)

lemma altProdTerm_def (a : ℕ → ℝ) (n : ℕ) :
    altProdTerm a n = a n ^ ((-1 : ℝ) ^ n) :=
  rfl

@[simp]
lemma altProdTerm_even (a : ℕ → ℝ) (k : ℕ) :
    altProdTerm a (2 * k) = a (2 * k) := by
  simp [altProdTerm, pow_mul]

@[simp]
lemma altProdTerm_odd (a : ℕ → ℝ) (k : ℕ) :
    altProdTerm a (2 * k + 1) = (a (2 * k + 1))⁻¹ := by
  simp [altProdTerm, pow_add, pow_mul, Real.rpow_neg_one]

lemma altProdTerm_pos {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) (n : ℕ) :
    0 < altProdTerm a n :=
  Real.rpow_pos_of_pos (ha n) _

/-- Leibniz-type alternating product test: if `(a_n)` is strictly decreasing and converges to
`1`, then the alternating infinite product `∏_{n=0}^∞ a_n^{(-1)^n}` converges sequentially. -/
theorem seqMultipliable_altProdTerm {a : ℕ → ℝ} (hant : StrictAnti a)
    (hlim : Tendsto a atTop (𝓝 1)) :
    SeqMultipliable (altProdTerm a) := by
  have ha_gt : ∀ n, 1 < a n := by
    intro n
    have hshift : Tendsto (fun m ↦ a (m + (n + 1))) atTop (𝓝 1) :=
      hlim.comp (tendsto_add_atTop_nat (n + 1))
    have hge : 1 ≤ a (n + 1) := le_of_tendsto hshift
      (Eventually.of_forall fun m ↦ hant.antitone (Nat.le_add_left (n + 1) m))
    exact lt_of_le_of_lt hge (hant (Nat.lt_succ_self n))
  have ha_pos : ∀ n, 0 < a n := fun n ↦ lt_trans zero_lt_one (ha_gt n)
  let b : ℕ → ℝ := fun k ↦ a (2 * k) / a (2 * k + 1)
  have hb_ge : ∀ k, 1 ≤ b k := by
    intro k
    dsimp [b]
    rw [one_le_div (ha_pos (2 * k + 1))]
    exact (hant (by omega : 2 * k < 2 * k + 1)).le
  have htel : ∀ n,
      partialProd b n * (∏ k ∈ Finset.range n, a (2 * k + 1) / a (2 * k + 2)) *
        a (2 * n + 1) = a 0 := by
    intro n
    induction n with
    | zero =>
      simp only [partialProd_zero, mul_zero, zero_add, Finset.range_zero, Finset.prod_empty,
        mul_one, b]
      exact div_mul_cancel₀ _ (ha_pos 1).ne'
    | succ n ih =>
      rw [partialProd_succ, Finset.prod_range_succ]
      have hb_eq : b (n + 1) = a (2 * n + 2) / a (2 * (n + 1) + 1) := by
        dsimp [b]
        have heq : 2 * (n + 1) = 2 * n + 2 := by omega
        rw [heq]
      rw [hb_eq]
      have hrearr :
          partialProd b n * (a (2 * n + 2) / a (2 * (n + 1) + 1)) *
            ((∏ k ∈ Finset.range n, a (2 * k + 1) / a (2 * k + 2)) *
              (a (2 * n + 1) / a (2 * n + 2))) * a (2 * (n + 1) + 1) =
          partialProd b n * (∏ k ∈ Finset.range n, a (2 * k + 1) / a (2 * k + 2)) *
            a (2 * n + 1) := by
        have hne1 : a (2 * n + 2) ≠ 0 := (ha_pos _).ne'
        have hne2 : a (2 * (n + 1) + 1) ≠ 0 := (ha_pos _).ne'
        field_simp [hne1, hne2]
      rw [hrearr, ih]
  have hb_bdd : ∀ n, partialProd b n ≤ a 0 := by
    intro n
    have hprod_ge : 1 ≤ ∏ k ∈ Finset.range n, a (2 * k + 1) / a (2 * k + 2) := by
      refine finset_one_le_prod_of_le _ fun k _ ↦ ?_
      rw [one_le_div (ha_pos _)]
      exact (hant (by omega : 2 * k + 1 < 2 * k + 2)).le
    have hb_nn : 0 ≤ partialProd b n :=
      Finset.prod_nonneg fun k _ ↦ le_trans zero_le_one (hb_ge k)
    calc partialProd b n
        ≤ partialProd b n * (∏ k ∈ Finset.range n, a (2 * k + 1) / a (2 * k + 2)) :=
          le_mul_of_one_le_right hb_nn hprod_ge
      _ ≤ partialProd b n * (∏ k ∈ Finset.range n, a (2 * k + 1) / a (2 * k + 2)) *
            a (2 * n + 1) :=
          le_mul_of_one_le_right (mul_nonneg hb_nn (le_trans zero_le_one hprod_ge)) (ha_gt _).le
      _ = a 0 := htel n
  obtain ⟨p, hp⟩ := seqMultipliable_of_monotone_bddAbove hb_ge ⟨a 0, hb_bdd⟩
  have hodd_prod : ∀ k, partialProd (altProdTerm a) (2 * k + 1) = partialProd b k := by
    intro k
    induction k with
    | zero =>
      have h0 : altProdTerm a 0 = a 0 := by simpa using altProdTerm_even a 0
      have h1 : altProdTerm a 1 = (a 1)⁻¹ := by simpa using altProdTerm_odd a 0
      simp [partialProd_succ, div_eq_mul_inv, b, h0, h1]
    | succ k ih =>
      have heq : 2 * (k + 1) + 1 = ((2 * k + 1) + 1) + 1 := by omega
      have heq2 : (2 * k + 1) + 1 = 2 * (k + 1) := by omega
      rw [heq, partialProd_succ, partialProd_succ, ih, partialProd_succ,
        heq2, altProdTerm_even, altProdTerm_odd]
      dsimp [b]
      rw [div_eq_mul_inv, mul_assoc]
  have heven_prod : ∀ k, partialProd (altProdTerm a) (2 * k) = partialProd b k * a (2 * k + 1) := by
    intro k
    have hstep := partialProd_succ (altProdTerm a) (2 * k)
    rw [altProdTerm_odd, hodd_prod k] at hstep
    rw [hstep, inv_mul_cancel_right₀ (ha_pos (2 * k + 1)).ne']
  have hodd_lim : Tendsto (fun k ↦ partialProd (altProdTerm a) (2 * k + 1)) atTop (𝓝 p) := by
    simp_rw [hodd_prod]
    exact hp.tendsto
  have heven_lim : Tendsto (fun k ↦ partialProd (altProdTerm a) (2 * k)) atTop (𝓝 p) := by
    simp_rw [heven_prod]
    have ha_sub : Tendsto (fun k ↦ a (2 * k + 1)) atTop (𝓝 1) :=
      hlim.comp (tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ by omega) fun m ↦ ⟨m, by omega⟩)
    simpa using hp.tendsto.mul ha_sub
  refine ⟨p, fun n ↦ altProdTerm_pos ha_pos n, hp.pos_limit, ?_⟩
  rw [Metric.tendsto_atTop] at hodd_lim heven_lim ⊢
  intro ε hε
  obtain ⟨k₁, hk₁⟩ := heven_lim ε hε
  obtain ⟨k₂, hk₂⟩ := hodd_lim ε hε
  refine ⟨2 * max k₁ k₂, fun n hn ↦ ?_⟩
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hk : k₁ ≤ k := by have := le_max_left k₁ k₂; omega
    simpa [two_mul] using hk₁ k hk
  · have hk : k₂ ≤ k := by have := le_max_right k₁ k₂; omega
    exact hk₂ k hk

/-- Alternating product test for `1 - a_n`: if `(a_n)` is strictly decreasing in `(0, 1)` and
converges to `0`, then `∏_{n=0}^∞ (1 - a_n)^{(-1)^n}` converges sequentially. -/
theorem seqMultipliable_altProdTerm_one_sub {a : ℕ → ℝ} (hant : StrictAnti a)
    (ha_mem : ∀ n, a n ∈ Set.Ioo (0 : ℝ) 1) (hlim : Tendsto a atTop (𝓝 0)) :
    SeqMultipliable (altProdTerm (fun n ↦ 1 - a n)) := by
  let c : ℕ → ℝ := fun n ↦ (1 - a n)⁻¹
  have hc_anti : StrictAnti c := by
    intro m n hmn
    have hm1 : 0 < 1 - a m := sub_pos.mpr (ha_mem m).2
    exact inv_strictAnti₀ hm1 (sub_lt_sub_left (hant hmn) 1)
  have hc_lim : Tendsto c atTop (𝓝 1) := by
    have h1 : Tendsto (fun n ↦ 1 - a n) atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub hlim
    rw [sub_zero] at h1
    simpa [c] using h1.inv₀ one_ne_zero
  obtain ⟨p, hp⟩ := seqMultipliable_altProdTerm hc_anti hc_lim
  have heq : altProdTerm (fun n ↦ 1 - a n) = fun n ↦ (altProdTerm c n)⁻¹ := by
    ext n
    have hn1 : 0 ≤ 1 - a n := (sub_pos.mpr (ha_mem n).2).le
    rw [altProdTerm_def, altProdTerm_def, Real.inv_rpow hn1, inv_inv]
  rw [heq]
  exact ⟨p⁻¹, hp.inv⟩

/-- Cesàro-type weighted geometric mean theorem: if `∏_{n=0}^∞ a_n` converges sequentially to
`p > 0` with partial products `u_n` and `t_n > 0` has divergent sum, then the weighted
geometric means `(∏_{k=0}^n u_k^{t_k})^{1 / ∑_{k=0}^n t_k}` converge to `p`. -/
theorem tendsto_weighted_geom_mean_partialProd {a t : ℕ → ℝ} {p : ℝ}
    (ha : HasSeqProd a p) (ht : ∀ n, 0 < t n)
    (hsum : Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1), t k) atTop atTop) :
    Tendsto (fun n ↦ (∏ k ∈ Finset.range (n + 1), partialProd a k ^ t k) ^
      (1 / ∑ k ∈ Finset.range (n + 1), t k)) atTop (𝓝 p) :=
  tendsto_weighted_geom_mean
    (fun k ↦ partialProd_pos ha.pos_terms k) ha.tendsto ha.pos_limit ht hsum

/-- Unweighted geometric mean theorem for partial products: if `∏_{n=0}^∞ a_n` converges
sequentially to `p > 0`, then `(∏_{k=0}^n u_k)^{1 / (n + 1)} → p`. -/
theorem tendsto_geom_mean_partialProd {a : ℕ → ℝ} {p : ℝ} (ha : HasSeqProd a p) :
    Tendsto (fun n ↦ (∏ k ∈ Finset.range (n + 1), partialProd a k) ^
      (1 / ((n : ℝ) + 1))) atTop (𝓝 p) := by
  have h1 := tendsto_weighted_geom_mean_partialProd ha (fun _ ↦ zero_lt_one) (by
    have hsum_eq : (fun n : ℕ ↦ ∑ _k ∈ Finset.range (n + 1), (1 : ℝ)) =
        fun n : ℕ ↦ (n : ℝ) + 1 := by
      ext n
      simp [Nat.cast_add]
    rw [hsum_eq]
    exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine h1.congr fun n ↦ ?_
  have hsum_eq : ∑ _k ∈ Finset.range (n + 1), (1 : ℝ) = (n : ℝ) + 1 := by
    simp [Nat.cast_add]
  simp [hsum_eq]

private lemma abel_summation_by_parts_Icc {a b : ℕ → ℝ} (hb : ∀ n, 0 < b n) {m n : ℕ}
    (hmn : m ≤ n) :
    ∏ k ∈ Finset.Icc m n, b k ^ a k =
      (∏ k ∈ Finset.Ico m n, (b k / b (k + 1)) ^ (∑ j ∈ Finset.Icc m k, a j)) *
        b n ^ (∑ j ∈ Finset.Icc m n, a j) := by
  induction n, hmn using Nat.le_induction with
  | base =>
    simp
  | succ n hmn ih =>
    have hIcc : Finset.Icc m (n + 1) = insert (n + 1) (Finset.Icc m n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot_Icc : n + 1 ∉ Finset.Icc m n := by simp
    have hIco : Finset.Ico m (n + 1) = insert n (Finset.Ico m n) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot_Ico : n ∉ Finset.Ico m n := by simp
    rw [hIcc, Finset.prod_insert hnot_Icc, Finset.sum_insert hnot_Icc,
      mul_comm (b (n + 1) ^ a (n + 1)), ih, hIco, Finset.prod_insert hnot_Ico]
    have hsplit_bn : b n ^ (∑ j ∈ Finset.Icc m n, a j) =
        (b n / b (n + 1)) ^ (∑ j ∈ Finset.Icc m n, a j) *
          b (n + 1) ^ (∑ j ∈ Finset.Icc m n, a j) := by
      rw [Real.div_rpow (hb n).le (hb (n + 1)).le,
        div_mul_cancel₀ _ (Real.rpow_pos_of_pos (hb (n + 1)) _).ne']
    rw [hsplit_bn, Real.rpow_add (hb (n + 1))]
    ring

/-- Abel summation-by-parts test for infinite products: if `(b_n)` is positive with `b_n → 1`,
`∏_{n=0}^∞ (b_n / b_{n+1})` converges `m`-absolutely, and the partial sums `∑_{k=n}^m a_k` are
uniformly bounded, then `∏_{k=0}^∞ b_k^{a_k}` converges sequentially. -/
theorem abel_summation_by_parts_prod {a b : ℕ → ℝ} (hb : ∀ n, 0 < b n)
    (hmabs : MAbsMultipliable (fun n ↦ b n / b (n + 1)))
    (hb_lim : Tendsto b atTop (𝓝 1))
    (hbdd : ∃ M, ∀ n m, n ≤ m → |∑ k ∈ Finset.Icc n m, a k| ≤ M) :
    SeqMultipliable (fun k ↦ b k ^ a k) := by
  obtain ⟨M, hM⟩ := hbdd
  have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg _) (by simpa using hM 0 0 le_rfl)
  let q : ℕ → ℝ := fun k ↦ mulModulus (b k / b (k + 1))
  have hq_pos : ∀ k, 0 < q k := fun k ↦ mulModulus_pos (div_pos (hb k) (hb (k + 1)))
  have hq_ge : ∀ k, 1 ≤ q k := fun k ↦ one_le_mulModulus (div_pos (hb k) (hb (k + 1)))
  rw [hasSeqProd_iff_cauchy (fun k ↦ Real.rpow_pos_of_pos (hb k) (a k))]
  intro ε hε
  have hcont_pow : ContinuousAt (fun x : ℝ ↦ x ^ M) 1 :=
    Real.continuousAt_rpow_const 1 M (Or.inl one_ne_zero)
  have hcont_mul : ContinuousAt (fun p : ℝ × ℝ ↦ p.1 ^ M * p.2 ^ M) (1, 1) :=
    (hcont_pow.comp_of_eq (f := fun p : ℝ × ℝ ↦ p.1) continuous_fst.continuousAt rfl).mul
      (hcont_pow.comp_of_eq (f := fun p : ℝ × ℝ ↦ p.2) continuous_snd.continuousAt rfl)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont_mul (min (1 / 2) (ε / 2))
    (lt_min (by norm_num) (half_pos hε))
  obtain ⟨n₁, hn₁⟩ := (hasSeqProd_iff_cauchy hq_pos).mp hmabs.seqMultipliable_mulModulus
    δ hδ_pos
  have hm_lim : Tendsto (fun n ↦ mulModulus (b n)) atTop (𝓝 1) :=
    (tendsto_mulModulus_one_iff hb).mpr hb_lim
  obtain ⟨n₂, hn₂⟩ := Metric.tendsto_atTop.mp hm_lim δ hδ_pos
  refine ⟨max n₁ n₂, fun m n hm hmn ↦ ?_⟩
  let Q : ℝ := ∏ k ∈ Finset.Ico m n, q k
  let R : ℝ := mulModulus (b n)
  have hQ_ge : 1 ≤ Q :=
    finset_one_le_prod_of_le _ fun k _ ↦ hq_ge k
  have hR_ge : 1 ≤ R := one_le_mulModulus (hb n)
  have hQ_close : |Q - 1| < δ := by
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · simp [Q, hδ_pos]
    · obtain ⟨n', hn_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have hIco_eq : Finset.Ico m n = Finset.Icc m n' := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
      dsimp [Q]
      rw [hIco_eq]
      exact hn₁ m n' (le_trans (le_max_left _ _) hm) (by omega)
  have hR_close : |R - 1| < δ := by
    simpa [R, Real.dist_eq] using hn₂ n (le_trans (le_trans (le_max_right _ _) hm) hmn)
  have hU_close : |Q ^ M * R ^ M - 1| < min (1 / 2) (ε / 2) := by
    have hdist : dist (Q, R) (1, 1) < δ := by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨hQ_close, hR_close⟩
    simpa [Real.dist_eq] using hδ hdist
  have hU_ge : 1 ≤ Q ^ M * R ^ M :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hQ_ge hM_nonneg)
      (Real.one_le_rpow hR_ge hM_nonneg)
  have hU_lt : Q ^ M * R ^ M < 1 + min (1 / 2) (ε / 2) := by
    rw [abs_of_nonneg (sub_nonneg.mpr hU_ge)] at hU_close
    linarith
  have hm_prod : mulModulus (∏ k ∈ Finset.Icc m n, b k ^ a k) ≤ Q ^ M * R ^ M := by
    rw [abel_summation_by_parts_Icc hb hmn]
    have hpos1 : 0 < ∏ k ∈ Finset.Ico m n, (b k / b (k + 1)) ^ (∑ j ∈ Finset.Icc m k, a j) :=
      Finset.prod_pos fun k _ ↦ Real.rpow_pos_of_pos (div_pos (hb k) (hb (k + 1))) _
    have hpos2 : 0 < b n ^ (∑ j ∈ Finset.Icc m n, a j) :=
      Real.rpow_pos_of_pos (hb n) _
    refine le_trans (mulModulus_mul_le hpos1 hpos2) (mul_le_mul ?_ ?_ (mulModulus_pos hpos2).le
      (Real.rpow_nonneg (lt_of_lt_of_le zero_lt_one hQ_ge).le _))
    · calc mulModulus (∏ k ∈ Finset.Ico m n, (b k / b (k + 1)) ^ (∑ j ∈ Finset.Icc m k, a j))
          ≤ ∏ k ∈ Finset.Ico m n,
              mulModulus ((b k / b (k + 1)) ^ (∑ j ∈ Finset.Icc m k, a j)) :=
            mulModulus_prod_le _ fun k _ ↦
              Real.rpow_pos_of_pos (div_pos (hb k) (hb (k + 1))) _
        _ ≤ ∏ k ∈ Finset.Ico m n, q k ^ M :=
            finset_prod_le_prod_of_nonneg _
              (fun k _ ↦ (mulModulus_pos
                (Real.rpow_pos_of_pos (div_pos (hb k) (hb (k + 1))) _)).le)
              (fun k hk ↦ mulModulus_rpow_le (div_pos (hb k) (hb (k + 1)))
                (hM m k (Finset.mem_Ico.mp hk).1))
        _ = Q ^ M := by
            rw [finset_prod_rpow_of_nonneg _ (fun k _ ↦ (hq_pos k).le)]
    · exact mulModulus_rpow_le (hb n) (hM m n hmn)
  have hprod_pos : 0 < ∏ k ∈ Finset.Icc m n, b k ^ a k :=
    Finset.prod_pos fun k _ ↦ Real.rpow_pos_of_pos (hb k) _
  have hupp : ∏ k ∈ Finset.Icc m n, b k ^ a k ≤ Q ^ M * R ^ M :=
    le_trans (le_mulModulus _) hm_prod
  have hlow : (Q ^ M * R ^ M)⁻¹ ≤ ∏ k ∈ Finset.Icc m n, b k ^ a k :=
    le_trans (inv_anti₀ (mulModulus_pos hprod_pos) hm_prod) (inv_mulModulus_le hprod_pos)
  have hm1 : min (1 / 2) (ε / 2) ≤ 1 / 2 := min_le_left _ _
  have hm2 : min (1 / 2) (ε / 2) ≤ ε / 2 := min_le_right _ _
  rw [abs_lt]
  refine ⟨?_, by linarith⟩
  have hinv_gt : 1 - ε < (Q ^ M * R ^ M)⁻¹ := by
    rw [← one_div, lt_div_iff₀ (lt_of_lt_of_le zero_lt_one hU_ge)]
    nlinarith
  linarith

end Papers.arxiv_1912_03410
end

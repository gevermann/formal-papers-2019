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

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_1904_01263.AsymptoticsZone2
public import Papers.arxiv_1904_01263.AsymptoticsZone3
public import Papers.arxiv_1904_01263.Consequences
public import Papers.arxiv_1904_01263.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Sequences

/-!
# Section 6 (Part 1): Unified Asymptotics of $\mathsf{E}(\nu_n - 1)^{\underline{s}}$

Formalizes the Abstract universal asymptotic formula (`main.tex:73-75`) and the unified
all-zone asymptotic formulas in Section 6 (`main.tex:755-764`) of Nikolay Kazimirow,
*On some estimates for Erdős–Rényi random graph* (`arXiv:1904.01263v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1904_01263.continuousOn_treeBeta`
- `Papers.arxiv_1904_01263.mul_p_mul_q_pow_le_exp_neg_one`
- `Papers.arxiv_1904_01263.tendsto_mul_p_mul_q_pow_zero_of_pow_zero`
- `Papers.arxiv_1904_01263.tendsto_mul_p_mul_q_pow_zero_of_mul_p_atTop`
- `Papers.arxiv_1904_01263.tendsto_mul_p_mul_q_pow_zero_of_mul_p_zero`
- `Papers.arxiv_1904_01263.isEquivalent_treeBeta_div_p_of_mul_p_mul_q_pow_zero`
- `Papers.arxiv_1904_01263.isEquivalent_compSubOneFactorialMoment_unified`
- `Papers.arxiv_1904_01263.tendsto_compSubOneFactorialMoment_sub_unified`
- `Papers.arxiv_1904_01263.compSubOneFactorialMoment_abstract_asymptotic`

## Source correspondence

`main.tex` (`arXiv:1904.01263v1`):
- Abstract (lines 73–75),
- Section 6 (*Several Consequences*, lines 755–764).
-/

public section

namespace Papers.arxiv_1904_01263

open Asymptotics Filter MeasureTheory Polynomial ProbabilityTheory
open scoped BigOperators Nat Topology

/-! ### 1. Continuity of $\beta(x)$ and Universal Bounds on $n p q^n$ -/

private lemma tree_coeff_le_exp_pow_div_sq' {k : ℕ} (hk : 1 ≤ k) :
    ((k : ℝ) ^ (k - 2) / (k.factorial : ℝ)) ≤ Real.exp (k : ℝ) / (k : ℝ) ^ 2 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hexp : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg k) (k + 1)
    have hmem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
    have hnn : ∀ i ∈ Finset.range (k + 1), (0 : ℝ) ≤ (k : ℝ) ^ i / (i.factorial : ℝ) :=
      fun _ _ ↦ by positivity
    exact (Finset.single_le_sum hnn hmem).trans hsum
  have hpow : (k : ℝ) ^ (k - 2) * (k : ℝ) ^ 2 = (k : ℝ) ^ k := by
    rcases k with _ | _ | m
    · omega
    · simp
    · rw [← pow_add]; congr 1
  rw [div_le_div_iff₀ hfac_pos (pow_pos hk_pos 2)]
  have h1 := mul_le_mul_of_nonneg_right hexp hfac_pos.le
  rw [div_mul_cancel₀ _ hfac_pos.ne'] at h1
  linarith [hpow]

/-- The labeled-tree generating function $\beta(x) = \sum_{k=1}^\infty \frac{k^{k-2}}{k!} x^k$ is
continuous on its closed disk of convergence $[-e^{-1}, e^{-1}]$. -/
theorem continuousOn_treeBeta :
    ContinuousOn treeBeta (Set.Icc (-Real.exp (-1)) (Real.exp (-1))) := by
  have hu : Summable (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2) := by
    have h2 := Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 2)
    refine h2.congr fun k ↦ ?_
    simp
  have hcont : ContinuousOn
      (fun x : ℝ ↦ ∑' k : ℕ, if k = 0 then (0 : ℝ) else
        (((k ^ (k - 2) : ℕ) : ℝ) / (k.factorial : ℝ)) * x ^ k)
      (Set.Icc (-Real.exp (-1)) (Real.exp (-1))) := by
    refine continuousOn_tsum
      (fun k ↦ by
        by_cases hk : k = 0
        · simp [hk, continuousOn_const]
        · simp only [hk, ↓reduceIte]
          exact (continuous_const.mul (continuous_pow k)).continuousOn)
      hu fun k x hx ↦ ?_
    by_cases hk : k = 0
    · simp [hk]
    · simp only [hk, ↓reduceIte]
      have hax : |x| ≤ Real.exp (-1) := abs_le.mpr hx
      have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      have hcoeff := tree_coeff_le_exp_pow_div_sq' hk1
      have hpow : |x| ^ k ≤ Real.exp (-(k : ℝ)) := by
        calc
          |x| ^ k ≤ (Real.exp (-1)) ^ k := pow_le_pow_left₀ (abs_nonneg x) hax _
          _ = Real.exp (-(k : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      rw [Real.norm_eq_abs, abs_mul, abs_pow, Nat.cast_pow, abs_of_nonneg (by positivity)]
      calc
        (k : ℝ) ^ (k - 2) / (k.factorial : ℝ) * |x| ^ k ≤
            (Real.exp (k : ℝ) / (k : ℝ) ^ 2) * Real.exp (-(k : ℝ)) :=
          mul_le_mul hcoeff hpow (by positivity) (by positivity)
        _ = 1 / (k : ℝ) ^ 2 := by
          rw [div_mul_eq_mul_div, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  refine hcont.congr fun x _ ↦ ?_
  rw [treeBeta_def]

/-- For every $n \ge 0$ and $p \in [0, 1]$, $n p (1 - p)^n \le e^{-1}$. -/
theorem mul_p_mul_q_pow_le_exp_neg_one (n : ℕ) (p : unitInterval) :
    (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) ^ n ≤ Real.exp (-1) := by
  have hq : 1 - (p : ℝ) ≤ Real.exp (-(p : ℝ)) := by
    linarith [Real.add_one_le_exp (-(p : ℝ))]
  have hpow : (1 - (p : ℝ)) ^ n ≤ Real.exp (-((n : ℝ) * (p : ℝ))) := by
    calc
      (1 - (p : ℝ)) ^ n ≤ (Real.exp (-(p : ℝ))) ^ n :=
        pow_le_pow_left₀ (unitInterval.one_sub_nonneg p) hq n
      _ = Real.exp (-((n : ℝ) * (p : ℝ))) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
  have hnp_nn : 0 ≤ (n : ℝ) * (p : ℝ) := mul_nonneg (Nat.cast_nonneg n) p.2.1
  have h1 : (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) ^ n ≤
      ((n : ℝ) * (p : ℝ)) * Real.exp (-((n : ℝ) * (p : ℝ))) :=
    mul_le_mul_of_nonneg_left hpow hnp_nn
  have h2 : ((n : ℝ) * (p : ℝ)) * Real.exp (-((n : ℝ) * (p : ℝ))) ≤ Real.exp (-1) := by
    have hexp : (n : ℝ) * (p : ℝ) ≤ Real.exp ((n : ℝ) * (p : ℝ) - 1) := by
      linarith [Real.add_one_le_exp ((n : ℝ) * (p : ℝ) - 1)]
    calc
      (n : ℝ) * (p : ℝ) * Real.exp (-((n : ℝ) * (p : ℝ))) ≤
          Real.exp ((n : ℝ) * (p : ℝ) - 1) * Real.exp (-((n : ℝ) * (p : ℝ))) :=
        mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
      _ = Real.exp (-1) := by rw [← Real.exp_add]; congr 1; ring
  exact h1.trans h2

private lemma mul_p_mul_q_pow_le_neg_log_mul (n : ℕ) {q : ℝ} (hq0 : 0 < q) :
    (n : ℝ) * (1 - q) * q ^ n ≤ (-Real.log (q ^ n)) * q ^ n := by
  have h1q : 1 - q ≤ -Real.log q := by linarith [Real.log_le_sub_one_of_pos hq0]
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hmul := mul_le_mul_of_nonneg_left h1q hn_nn
  have hpow : -Real.log (q ^ n) = (n : ℝ) * (-Real.log q) := by
    rw [Real.log_pow]; ring
  rw [hpow]
  exact mul_le_mul_of_nonneg_right hmul (pow_nonneg hq0.le n)

/-- If $q_n^n = (1 - p_n)^n \to 0$, then $n p_n q_n^n \to 0$ (`main.tex:764`). -/
theorem tendsto_mul_p_mul_q_pow_zero_of_pow_zero (p : ℕ → unitInterval)
    (hq0 : Tendsto (fun n : ℕ ↦ (1 - (p n : ℝ)) ^ n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) * (1 - (p n : ℝ)) ^ n) atTop (𝓝 0) := by
  have hneglog : Tendsto (fun ε : ℝ ↦ (-Real.log ε) * ε) (𝓝[>] 0) (𝓝 0) := by
    have hzero : Tendsto (fun ε : ℝ ↦ 2 * Real.sqrt ε) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun ε : ℝ ↦ 2 * Real.sqrt ε) :=
        continuous_const.mul Real.continuous_sqrt
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    refine squeeze_zero' ?_ ?_ hzero
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
      exact mul_nonneg (neg_nonneg.mpr (Real.log_neg hε.1 hε.2).le) hε.1.le
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
      set y : ℝ := 1 / Real.sqrt ε
      have hs0 : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε.1
      have hy0 : 0 < y := one_div_pos.mpr hs0
      have hy2 : y ^ 2 = ε⁻¹ := by
        dsimp only [y]
        rw [div_pow, one_pow, Real.sq_sqrt hε.1.le, one_div]
      have hlog : -Real.log ε ≤ 2 * y := by
        have h1 : -Real.log ε = Real.log (y ^ 2) := by rw [hy2, Real.log_inv]
        rw [h1, Real.log_pow]; norm_num
        linarith [Real.log_le_sub_one_of_pos hy0]
      have hmul := mul_le_mul_of_nonneg_right hlog hε.1.le
      have hdiv : ε / Real.sqrt ε = Real.sqrt ε := by
        rw [div_eq_iff hs0.ne', Real.mul_self_sqrt hε.1.le]
      have hrew : 2 * y * ε = 2 * Real.sqrt ε := by
        dsimp only [y]
        rw [mul_assoc, div_mul_eq_mul_div, one_mul, hdiv]
      linarith
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have h1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, (-Real.log ε) * ε < δ :=
    hneglog.eventually (Iio_mem_nhds hδ)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h1
  obtain ⟨r, hr0, hr⟩ := h1
  have hq_ev : ∀ᶠ n : ℕ in atTop, (1 - (p n : ℝ)) ^ n < r ∧ 1 ≤ n :=
    (hq0.eventually (Iio_mem_nhds hr0)).and (eventually_ge_atTop 1)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hq_ev
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hqr, hn1⟩ := hN n hn
  have hnn : 0 ≤ (n : ℝ) * (p n : ℝ) * (1 - (p n : ℝ)) ^ n :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (p n).2.1)
      (pow_nonneg (unitInterval.one_sub_nonneg (p n)) n)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  rcases eq_or_lt_of_le (unitInterval.one_sub_nonneg (p n)) with h0 | hqpos
  · rw [← h0, zero_pow (by omega : n ≠ 0), mul_zero]
    exact hδ
  · have hbd := mul_p_mul_q_pow_le_neg_log_mul n hqpos
    have hp_eq : 1 - (1 - (p n : ℝ)) = (p n : ℝ) := by ring
    rw [hp_eq] at hbd
    have hpow_pos : 0 < (1 - (p n : ℝ)) ^ n := pow_pos hqpos n
    have hdist : dist ((1 - (p n : ℝ)) ^ n) 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hpow_pos.le]
      exact hqr
    exact hbd.trans_lt (hr hdist hpow_pos)

/-- If $n p_n \to \infty$, then $q_n^n \to 0$ and $n p_n q_n^n \to 0$ (`main.tex:764`). -/
theorem tendsto_mul_p_mul_q_pow_zero_of_mul_p_atTop (p : ℕ → unitInterval)
    (hinf : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) atTop atTop) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) * (1 - (p n : ℝ)) ^ n) atTop (𝓝 0) := by
  have hq0 : Tendsto (fun n : ℕ ↦ (1 - (p n : ℝ)) ^ n) atTop (𝓝 0) := by
    have hexp0 : Tendsto (fun n : ℕ ↦ Real.exp (-((n : ℝ) * (p n : ℝ)))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp hinf)
    refine squeeze_zero (fun n ↦ pow_nonneg (unitInterval.one_sub_nonneg (p n)) n) (fun n ↦ ?_)
      hexp0
    have hq : 1 - (p n : ℝ) ≤ Real.exp (-(p n : ℝ)) := by
      linarith [Real.add_one_le_exp (-(p n : ℝ))]
    calc
      (1 - (p n : ℝ)) ^ n ≤ (Real.exp (-(p n : ℝ))) ^ n :=
        pow_le_pow_left₀ (unitInterval.one_sub_nonneg (p n)) hq n
      _ = Real.exp (-((n : ℝ) * (p n : ℝ))) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
  exact tendsto_mul_p_mul_q_pow_zero_of_pow_zero p hq0

/-- If $n p_n \to 0$, then $n p_n q_n^n \to 0$ (`main.tex:764`). -/
theorem tendsto_mul_p_mul_q_pow_zero_of_mul_p_zero (p : ℕ → unitInterval)
    (h0 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) * (1 - (p n : ℝ)) ^ n) atTop (𝓝 0) := by
  refine squeeze_zero
    (fun n ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (p n).2.1)
      (pow_nonneg (unitInterval.one_sub_nonneg (p n)) n))
    (fun n ↦ ?_) h0
  have hle1 : (1 - (p n : ℝ)) ^ n ≤ 1 :=
    pow_le_one₀ (unitInterval.one_sub_nonneg (p n)) (sub_le_self 1 (p n).2.1)
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (p n).2.1]

/-- **Section 6 remark (`main.tex:764`)**: whenever $n p_n q_n^n \to 0$ with $0 < p_n$ and
$0 < q_n$ eventually, $\beta(n p_n q_n^n) / p_n \sim n q_n^n$. -/
theorem isEquivalent_treeBeta_div_p_of_mul_p_mul_q_pow_zero (p : ℕ → unitInterval)
    (hp_pos : ∀ᶠ n : ℕ in atTop, 0 < (p n : ℝ))
    (hq_pos : ∀ᶠ n : ℕ in atTop, 0 < 1 - (p n : ℝ))
    (h0 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) * (1 - (p n : ℝ)) ^ n) atTop (𝓝 0)) :
    (fun n : ℕ ↦ treeBeta ((n : ℝ) * (p n : ℝ) * (1 - (p n : ℝ)) ^ n) / (p n : ℝ)) ~[atTop]
      fun n : ℕ ↦ (n : ℝ) * (1 - (p n : ℝ)) ^ n := by
  have hwithin :
      Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) * (1 - (p n : ℝ)) ^ n) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0 ?_
    filter_upwards [hp_pos, hq_pos, eventually_ge_atTop 1] with n hp hq hn
    exact Set.mem_compl_singleton_iff.mpr
      (mul_pos (mul_pos (Nat.cast_pos.mpr hn) hp) (pow_pos hq n)).ne'
  have hratio : Tendsto
      (fun n : ℕ ↦
        (treeBeta ((n : ℝ) * (p n : ℝ) * (1 - (p n : ℝ)) ^ n) / (p n : ℝ)) /
          ((n : ℝ) * (1 - (p n : ℝ)) ^ n))
      atTop (𝓝 1) := by
    refine (tendsto_treeBeta_div_self.comp hwithin).congr' ?_
    filter_upwards [hp_pos, hq_pos, eventually_ge_atTop 1] with n hp hq hn
    have h1 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2 : (1 - (p n : ℝ)) ^ n ≠ 0 := (pow_pos hq n).ne'
    dsimp only [Function.comp_apply]
    field_simp [hp.ne', h1, h2]
  rw [isEquivalent_iff_tendsto_one]
  · exact hratio
  · filter_upwards [hq_pos, eventually_ge_atTop 1] with n hq hn hzero
    exact (mul_pos (Nat.cast_pos.mpr hn) (pow_pos hq n)).ne' hzero

/-! ### 2. Unified Asymptotics Across All Zones (`main.tex:73-75, 755-764`) -/

private lemma exists_large_preimage_of_tendsto {sub : ℕ → ℕ} {P : ℕ → Prop}
    (hP : ∀ᶠ k : ℕ in atTop, P (sub k)) :
    ∀ᶠ m : ℕ in atTop, m ∈ Set.range sub → P m := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp hP
  refine eventually_atTop.mpr ⟨(Finset.range K).sup sub + 1, fun m hm ⟨k, hkm⟩ ↦ ?_⟩
  have hk : K ≤ k := by
    by_contra hlt
    have hle : sub k ≤ (Finset.range K).sup sub :=
      Finset.le_sup (f := sub) (Finset.mem_range.mpr (by omega))
    omega
  exact hkm ▸ hK k hk

private lemma tendsto_ratio_of_subseq_ge_const (p : ℕ → unitInterval) {C : ℝ} (hC : 0 < C)
    (hp_pos : ∀ᶠ n : ℕ in atTop, 0 < (p n : ℝ))
    (hC_ev : ∀ᶠ n : ℕ in atTop, C ≤ (n : ℝ) * (1 - (p n : ℝ)) ^ n) (s : ℕ) :
    Tendsto
      (fun n : ℕ ↦
        compSubOneFactorialMoment n s (p n) /
          (treeBeta ((n : ℝ) * (p n : ℝ) * (1 - (p n : ℝ)) ^ n) / (p n : ℝ)) ^ s)
      atTop (𝓝 1) := by
  classical
  refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  have hmem : ∀ k : ℕ, (1 - (p (ns k) : ℝ)) ^ (ns k) ∈ Set.Icc (0 : ℝ) 1 := fun k ↦
    ⟨pow_nonneg (unitInterval.one_sub_nonneg _) _,
      pow_le_one₀ (unitInterval.one_sub_nonneg _) (sub_le_self 1 (p (ns k)).2.1)⟩
  obtain ⟨L, hLmem, ms, hms_mono, hLlim⟩ := isCompact_Icc.tendsto_subseq hmem
  refine ⟨ms, ?_⟩
  let sub : ℕ → ℕ := ns ∘ ms
  have hsub_top : Tendsto sub atTop atTop := hns.comp hms_mono.tendsto_atTop
  have hsub_pow : Tendsto (fun k : ℕ ↦ (1 - (p (sub k) : ℝ)) ^ (sub k)) atTop (𝓝 L) := hLlim
  have hsub_hp : ∀ᶠ k : ℕ in atTop, 0 < (p (sub k) : ℝ) := hsub_top.eventually hp_pos
  have hsub_C : ∀ᶠ k : ℕ in atTop, C ≤ (sub k : ℝ) * (1 - (p (sub k) : ℝ)) ^ (sub k) :=
    hsub_top.eventually hC_ev
  have hsub_qpos : ∀ᶠ k : ℕ in atTop, 0 < 1 - (p (sub k) : ℝ) := by
    filter_upwards [hsub_C, hsub_top.eventually (eventually_ge_atTop 1)] with k hk h1
    rcases eq_or_lt_of_le (unitInterval.one_sub_nonneg (p (sub k))) with h0 | hlt
    · rw [← h0, zero_pow (by omega : sub k ≠ 0), mul_zero] at hk; linarith
    · exact hlt
  rcases eq_or_lt_of_le hLmem.1 with rfl | hL_pos
  · -- Case 1: `L = 0`, apply Theorem 3 (`AsymptoticsZone3`) to an extended sequence `pTilde`.
    let qAlt : ℕ → ℝ := fun m ↦ (C / (m : ℝ)) ^ (1 / (m : ℝ))
    have hqAlt_mem : ∀ {m : ℕ}, 1 ≤ m → C ≤ (m : ℝ) → 0 < qAlt m ∧ qAlt m ≤ 1 :=
      fun {m} hm hCm ↦ by
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
        have hpos : 0 < C / (m : ℝ) := div_pos hC hm_pos
        have hle1 : C / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr hCm
        exact ⟨Real.rpow_pos_of_pos hpos _, Real.rpow_le_one hpos.le hle1 (by positivity)⟩
    let pTilde : ℕ → unitInterval := fun m ↦
      if m ∈ Set.range sub then p m
      else if h : 1 ≤ m ∧ C ≤ (m : ℝ) then
        ⟨1 - qAlt m, ⟨sub_nonneg.mpr (hqAlt_mem h.1 h.2).2,
          by linarith [(hqAlt_mem h.1 h.2).1]⟩⟩
      else 0
    have hpTilde_on : ∀ k : ℕ, pTilde (sub k) = p (sub k) := fun k ↦ by
      simp [pTilde]
    have hqAlt_pow : ∀ {m : ℕ}, 1 ≤ m → C ≤ (m : ℝ) → (qAlt m) ^ m = C / (m : ℝ) :=
      fun {m} hm hCm ↦ by
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
        dsimp only [qAlt]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hC hm_pos).le,
          one_div_mul_cancel hm_pos.ne', Real.rpow_one]
    have hqTilde0 : Tendsto (fun m : ℕ ↦ (1 - (pTilde m : ℝ)) ^ m) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have h1 : ∀ᶠ m : ℕ in atTop, m ∈ Set.range sub → (1 - (p m : ℝ)) ^ m < ε :=
        exists_large_preimage_of_tendsto (P := fun m ↦ (1 - (p m : ℝ)) ^ m < ε)
          (hsub_pow.eventually (Iio_mem_nhds hε))
      have h2 : ∀ᶠ m : ℕ in atTop, C / (m : ℝ) < ε := by
        have hdiv : Tendsto (fun m : ℕ ↦ C / (m : ℝ)) atTop (𝓝 0) := by
          simpa [div_eq_mul_inv] using
            (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul C
        exact hdiv.eventually (Iio_mem_nhds hε)
      have h3 : ∀ᶠ m : ℕ in atTop, 1 ≤ m ∧ C ≤ (m : ℝ) :=
        (eventually_ge_atTop 1).and (tendsto_natCast_atTop_atTop.eventually (Ici_mem_atTop C))
      obtain ⟨N, hN⟩ := eventually_atTop.mp (h1.and (h2.and h3))
      refine ⟨N, fun m hm ↦ ?_⟩
      obtain ⟨h1m, h2m, hm1, hmC⟩ := hN m hm
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (unitInterval.one_sub_nonneg _) _)]
      by_cases hmemsub : m ∈ Set.range sub
      · simp only [pTilde, hmemsub, ↓reduceIte]; exact h1m hmemsub
      · simp only [pTilde, hmemsub, ↓reduceIte, hm1, hmC, and_self, ↓reduceDIte]
        change (1 - (1 - qAlt m)) ^ m < ε
        rw [sub_sub_cancel, hqAlt_pow hm1 hmC]
        exact h2m
    have hC_tilde : ∀ᶠ m : ℕ in atTop, C ≤ (m : ℝ) * (1 - (pTilde m : ℝ)) ^ m := by
      have h1 := exists_large_preimage_of_tendsto
        (P := fun m ↦ C ≤ (m : ℝ) * (1 - (p m : ℝ)) ^ m) hsub_C
      have h3 : ∀ᶠ m : ℕ in atTop, 1 ≤ m ∧ C ≤ (m : ℝ) :=
        (eventually_ge_atTop 1).and (tendsto_natCast_atTop_atTop.eventually (Ici_mem_atTop C))
      filter_upwards [h1, h3] with m hm ⟨hm1, hmC⟩
      by_cases hmemsub : m ∈ Set.range sub
      · simp only [pTilde, hmemsub, ↓reduceIte]; exact hm hmemsub
      · simp only [pTilde, hmemsub, ↓reduceIte, hm1, hmC, and_self, ↓reduceDIte]
        change C ≤ (m : ℝ) * (1 - (1 - qAlt m)) ^ m
        rw [sub_sub_cancel, hqAlt_pow hm1 hmC, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]
    have hmom := (tendsto_compSubOneFactorialMoment_div_zone3 pTilde hC hqTilde0 hC_tilde s).comp
      hsub_top
    have hmom' : Tendsto
        (fun k : ℕ ↦ compSubOneFactorialMoment (sub k) s (p (sub k)) /
          ((sub k : ℝ) * (1 - (p (sub k) : ℝ)) ^ (sub k)) ^ s) atTop (𝓝 1) := by
      refine hmom.congr' (Filter.Eventually.of_forall fun k ↦ ?_)
      dsimp only [Function.comp_apply]; rw [hpTilde_on k]
    have hnpq0 : Tendsto
        (fun k : ℕ ↦ (sub k : ℝ) * (p (sub k) : ℝ) * (1 - (p (sub k) : ℝ)) ^ (sub k))
        atTop (𝓝 0) := by
      have h := (tendsto_mul_p_mul_q_pow_zero_of_pow_zero pTilde hqTilde0).comp hsub_top
      refine h.congr' (Filter.Eventually.of_forall fun k ↦ ?_)
      dsimp only [Function.comp_apply]; rw [hpTilde_on k]
    have hwithin : Tendsto
        (fun k : ℕ ↦ (sub k : ℝ) * (p (sub k) : ℝ) * (1 - (p (sub k) : ℝ)) ^ (sub k))
        atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hnpq0 ?_
      filter_upwards [hsub_hp, hsub_qpos, hsub_top.eventually (eventually_ge_atTop 1)]
        with k hp hq h1
      exact Set.mem_compl_singleton_iff.mpr
        (mul_pos (mul_pos (Nat.cast_pos.mpr h1) hp) (pow_pos hq _)).ne'
    have hbeta : Tendsto
        (fun k : ℕ ↦
          ((sub k : ℝ) * (1 - (p (sub k) : ℝ)) ^ (sub k)) /
            (treeBeta ((sub k : ℝ) * (p (sub k) : ℝ) * (1 - (p (sub k) : ℝ)) ^ (sub k)) /
              (p (sub k) : ℝ))) atTop (𝓝 1) := by
      have hinv := (tendsto_treeBeta_div_self.comp hwithin).inv₀ one_ne_zero
      rw [inv_one] at hinv
      refine hinv.congr' ?_
      filter_upwards [hsub_hp, hsub_qpos, hsub_top.eventually (eventually_ge_atTop 1)]
        with k hp hq h1
      have hne1 : (sub k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hne2 : (1 - (p (sub k) : ℝ)) ^ (sub k) ≠ 0 := (pow_pos hq _).ne'
      dsimp only [Function.comp_apply]
      field_simp [hp.ne', hne1, hne2]
    have hprod := hmom'.mul (hbeta.pow s)
    rw [one_pow, one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [hsub_C] with k hCk
    have hpos : ((sub k : ℝ) * (1 - (p (sub k) : ℝ)) ^ (sub k)) ^ s ≠ 0 :=
      (pow_pos (lt_of_lt_of_le hC hCk) s).ne'
    dsimp only [sub, Function.comp_apply] at hpos ⊢
    rw [div_pow]
    field_simp [hpos]
  · rcases eq_or_lt_of_le hLmem.2 with rfl | hL_lt1
    · -- Case 2: `L = 1`, apply Theorem 2 (`α = 0`) to `pTilde`.
      let pTilde : ℕ → unitInterval := fun m ↦ if m ∈ Set.range sub then p m else 0
      have hpTilde_on : ∀ k : ℕ, pTilde (sub k) = p (sub k) := fun k ↦ by
        simp [pTilde]
      have hqTilde1 : Tendsto (fun m : ℕ ↦ (1 - (pTilde m : ℝ)) ^ m) atTop (𝓝 1) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        have h1 : ∀ᶠ m : ℕ in atTop, m ∈ Set.range sub →
            dist ((1 - (p m : ℝ)) ^ m) 1 < ε :=
          exists_large_preimage_of_tendsto (P := fun m ↦ dist ((1 - (p m : ℝ)) ^ m) 1 < ε)
            (Metric.tendsto_atTop.mp hsub_pow ε hε |> fun ⟨K, hK⟩ ↦ eventually_atTop.mpr ⟨K, hK⟩)
        obtain ⟨N, hN⟩ := eventually_atTop.mp h1
        refine ⟨N, fun m hm ↦ ?_⟩
        by_cases hmemsub : m ∈ Set.range sub
        · simp only [pTilde, hmemsub, ↓reduceIte]; exact hN m hm hmemsub
        · simp only [pTilde, hmemsub, ↓reduceIte]; simp [hε]
      have hmom := (tendsto_compSubOneFactorialMoment_div_zone2_zero pTilde hqTilde1 s).comp
        hsub_top
      have hmom' : Tendsto
          (fun k : ℕ ↦ compSubOneFactorialMoment (sub k) s (p (sub k)) / ((sub k : ℝ)) ^ s)
          atTop (𝓝 1) := by
        refine hmom.congr' (Filter.Eventually.of_forall fun k ↦ ?_)
        dsimp only [Function.comp_apply]; rw [hpTilde_on k]
      have hnpq0 : Tendsto
          (fun k : ℕ ↦ (sub k : ℝ) * (p (sub k) : ℝ) * (1 - (p (sub k) : ℝ)) ^ (sub k))
          atTop (𝓝 0) := by
        have hqTilde1_exp :
            Tendsto (fun m : ℕ ↦ (1 - (pTilde m : ℝ)) ^ m) atTop (𝓝 (Real.exp (-0))) := by
          simpa using hqTilde1
        have h := (tendsto_mul_p_mul_q_pow_of_pow_tendsto_exp hqTilde1_exp).comp hsub_top
        rw [zero_mul] at h
        refine h.congr' (Filter.Eventually.of_forall fun k ↦ ?_)
        dsimp only [Function.comp_apply]; rw [hpTilde_on k]
      have hwithin : Tendsto
          (fun k : ℕ ↦ (sub k : ℝ) * (p (sub k) : ℝ) * (1 - (p (sub k) : ℝ)) ^ (sub k))
          atTop (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hnpq0 ?_
        filter_upwards [hsub_hp, hsub_qpos, hsub_top.eventually (eventually_ge_atTop 1)]
          with k hp hq h1
        exact Set.mem_compl_singleton_iff.mpr
          (mul_pos (mul_pos (Nat.cast_pos.mpr h1) hp) (pow_pos hq _)).ne'
      have hbeta_inv : Tendsto
          (fun k : ℕ ↦
            (sub k : ℝ) /
              (treeBeta ((sub k : ℝ) * (p (sub k) : ℝ) * (1 - (p (sub k) : ℝ)) ^ (sub k)) /
                (p (sub k) : ℝ))) atTop (𝓝 1) := by
        have h1 := ((tendsto_treeBeta_div_self.comp hwithin).mul hsub_pow).inv₀ (by norm_num)
        rw [one_mul, inv_one] at h1
        refine h1.congr' ?_
        filter_upwards [hsub_hp, hsub_qpos, hsub_top.eventually (eventually_ge_atTop 1)]
          with k hp hq h1k
        have hne1 : (sub k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hne2 : (1 - (p (sub k) : ℝ)) ^ (sub k) ≠ 0 := (pow_pos hq _).ne'
        dsimp only [Function.comp_apply]
        field_simp [hp.ne', hne1, hne2]
      have hprod := hmom'.mul (hbeta_inv.pow s)
      rw [one_pow, one_mul] at hprod
      refine hprod.congr' ?_
      filter_upwards [hsub_top.eventually (eventually_ge_atTop 1)] with k hk
      have hne : ((sub k : ℝ)) ^ s ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
      dsimp only [sub, Function.comp_apply] at hne ⊢
      rw [div_pow]
      field_simp [hne]
    · -- Case 3: `0 < L < 1`, let `α = -log L > 0` and apply Theorem 2 (`α > 0`).
      set α : ℝ := -Real.log L
      have hα_pos : 0 < α := neg_pos.mpr (Real.log_neg hL_pos hL_lt1)
      have hexp_neg_α : Real.exp (-α) = L := by
        dsimp only [α]; rw [neg_neg, Real.exp_log hL_pos]
      let qAlt : ℕ → ℝ := fun m ↦ L ^ (1 / (m : ℝ))
      have hqAlt_mem : ∀ {m : ℕ}, 1 ≤ m → 0 < qAlt m ∧ qAlt m ≤ 1 := fun {m} _ ↦
        ⟨Real.rpow_pos_of_pos hL_pos _,
          Real.rpow_le_one hL_pos.le hL_lt1.le (by positivity)⟩
      let pTilde : ℕ → unitInterval := fun m ↦
        if m ∈ Set.range sub then p m
        else if h : 1 ≤ m then
          ⟨1 - qAlt m, ⟨sub_nonneg.mpr (hqAlt_mem h).2, by linarith [(hqAlt_mem h).1]⟩⟩
        else 0
      have hpTilde_on : ∀ k : ℕ, pTilde (sub k) = p (sub k) := fun k ↦ by
        simp [pTilde]
      have hqAlt_pow : ∀ {m : ℕ}, 1 ≤ m → (qAlt m) ^ m = L := fun {m} hm ↦ by
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
        dsimp only [qAlt]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le,
          one_div_mul_cancel hm_pos.ne', Real.rpow_one]
      have hqTilde :
          Tendsto (fun m : ℕ ↦ (1 - (pTilde m : ℝ)) ^ m) atTop (𝓝 (Real.exp (-α))) := by
        rw [hexp_neg_α, Metric.tendsto_atTop]
        intro ε hε
        have h1 : ∀ᶠ m : ℕ in atTop, m ∈ Set.range sub →
            dist ((1 - (p m : ℝ)) ^ m) L < ε :=
          exists_large_preimage_of_tendsto (P := fun m ↦ dist ((1 - (p m : ℝ)) ^ m) L < ε)
            (Metric.tendsto_atTop.mp hsub_pow ε hε |> fun ⟨K, hK⟩ ↦ eventually_atTop.mpr ⟨K, hK⟩)
        obtain ⟨N, hN⟩ := eventually_atTop.mp (h1.and (eventually_ge_atTop 1))
        refine ⟨N, fun m hm ↦ ?_⟩
        obtain ⟨h1m, hm1⟩ := hN m hm
        by_cases hmemsub : m ∈ Set.range sub
        · simp only [pTilde, hmemsub, ↓reduceIte]; exact h1m hmemsub
        · simp only [pTilde, hmemsub, ↓reduceIte, hm1, ↓reduceDIte]
          rw [sub_sub_cancel, hqAlt_pow hm1, dist_self]
          exact hε
      have hmom := (tendsto_compSubOneFactorialMoment_div_zone2_pos pTilde hα_pos hqTilde s).comp
        hsub_top
      have hmom' : Tendsto
          (fun k : ℕ ↦ compSubOneFactorialMoment (sub k) s (p (sub k)) /
            ((sub k : ℝ) / α * treeBeta (α * Real.exp (-α))) ^ s) atTop (𝓝 1) := by
        refine hmom.congr' (Filter.Eventually.of_forall fun k ↦ ?_)
        dsimp only [Function.comp_apply]; rw [hpTilde_on k]
      have hnp_lim : Tendsto (fun k : ℕ ↦ (sub k : ℝ) * (p (sub k) : ℝ)) atTop (𝓝 α) := by
        have h := (tendsto_mul_p_of_pow_tendsto_exp hqTilde).comp hsub_top
        refine h.congr' (Filter.Eventually.of_forall fun k ↦ ?_)
        dsimp only [Function.comp_apply]; rw [hpTilde_on k]
      have hnpq_lim : Tendsto
          (fun k : ℕ ↦ (sub k : ℝ) * (p (sub k) : ℝ) * (1 - (p (sub k) : ℝ)) ^ (sub k))
          atTop (𝓝 (α * Real.exp (-α))) := by
        have h := (tendsto_mul_p_mul_q_pow_of_pow_tendsto_exp hqTilde).comp hsub_top
        refine h.congr' (Filter.Eventually.of_forall fun k ↦ ?_)
        dsimp only [Function.comp_apply]; rw [hpTilde_on k]
      have hαe_le : α * Real.exp (-α) ≤ Real.exp (-1) := by
        have h1 : α ≤ Real.exp (α - 1) := by linarith [Real.add_one_le_exp (α - 1)]
        calc
          α * Real.exp (-α) ≤ Real.exp (α - 1) * Real.exp (-α) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
          _ = Real.exp (-1) := by rw [← Real.exp_add]; congr 1; ring
      have hαe_mem : α * Real.exp (-α) ∈ Set.Icc (-Real.exp (-1)) (Real.exp (-1)) :=
        ⟨by linarith [mul_pos hα_pos (Real.exp_pos (-α)), Real.exp_pos (-1)], hαe_le⟩
      have hbeta_lim : Tendsto
          (fun k : ℕ ↦ treeBeta ((sub k : ℝ) * (p (sub k) : ℝ) * (1 - (p (sub k) : ℝ)) ^ (sub k)))
          atTop (𝓝 (treeBeta (α * Real.exp (-α)))) := by
        have hwithin : Tendsto
            (fun k : ℕ ↦ (sub k : ℝ) * (p (sub k) : ℝ) * (1 - (p (sub k) : ℝ)) ^ (sub k))
            atTop (𝓝[Set.Icc (-Real.exp (-1)) (Real.exp (-1))] (α * Real.exp (-α))) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hnpq_lim ?_
          refine Filter.Eventually.of_forall fun k ↦ ⟨?_, mul_p_mul_q_pow_le_exp_neg_one (sub k) _⟩
          have hnn : 0 ≤ (sub k : ℝ) * (p (sub k) : ℝ) * (1 - (p (sub k) : ℝ)) ^ (sub k) := by
            have := (p (sub k)).2.1
            have := unitInterval.one_sub_nonneg (p (sub k))
            positivity
          linarith [Real.exp_pos (-1)]
        exact (continuousOn_treeBeta _ hαe_mem).tendsto.comp hwithin
      have hbeta_pos : 0 < treeBeta (α * Real.exp (-α)) :=
        treeBeta_pos (mul_pos hα_pos (Real.exp_pos (-α))) hαe_le
      have hratio_scale : Tendsto
          (fun k : ℕ ↦
            ((sub k : ℝ) / α * treeBeta (α * Real.exp (-α))) /
              (treeBeta ((sub k : ℝ) * (p (sub k) : ℝ) * (1 - (p (sub k) : ℝ)) ^ (sub k)) /
                (p (sub k) : ℝ))) atTop (𝓝 1) := by
        have h1 := (hnp_lim.div_const α).mul
          ((tendsto_const_nhds (x := treeBeta (α * Real.exp (-α)))).div hbeta_lim hbeta_pos.ne')
        rw [div_self hα_pos.ne', div_self hbeta_pos.ne', one_mul] at h1
        refine h1.congr' ?_
        filter_upwards [hsub_hp] with k hp
        dsimp only [Pi.div_apply]
        field_simp [hp.ne', hα_pos.ne']
      have hprod := hmom'.mul (hratio_scale.pow s)
      rw [one_pow, one_mul] at hprod
      refine hprod.congr' ?_
      filter_upwards [hsub_top.eventually (eventually_ge_atTop 1)] with k hk
      have hne : ((sub k : ℝ) / α * treeBeta (α * Real.exp (-α))) ^ s ≠ 0 :=
        pow_ne_zero _ (mul_pos (div_pos (Nat.cast_pos.mpr hk) hα_pos) hbeta_pos).ne'
      dsimp only [sub, Function.comp_apply] at hne ⊢
      rw [div_pow, div_mul_div_cancel₀ hne]

/-- **Section 6 unified asymptotic formula (`main.tex:757`)**:
if $n q_n^n \to \infty$ (with $p_n > 0$ eventually), then for every $s \ge 0$,
$\mathsf{E}(\nu_n - 1)^{\underline{s}} \sim (\beta(n p_n q_n^n) / p_n)^s$. -/
theorem isEquivalent_compSubOneFactorialMoment_unified (p : ℕ → unitInterval)
    (hp_pos : ∀ᶠ n : ℕ in atTop, 0 < (p n : ℝ))
    (hinf : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - (p n : ℝ)) ^ n) atTop atTop) (s : ℕ) :
    (fun n : ℕ ↦ compSubOneFactorialMoment n s (p n)) ~[atTop]
      fun n : ℕ ↦ (treeBeta ((n : ℝ) * (p n : ℝ) * (1 - (p n : ℝ)) ^ n) / (p n : ℝ)) ^ s := by
  have hC_ev : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ (n : ℝ) * (1 - (p n : ℝ)) ^ n :=
    hinf.eventually (Ici_mem_atTop 1)
  rw [isEquivalent_iff_tendsto_one]
  · exact tendsto_ratio_of_subseq_ge_const p one_pos hp_pos hC_ev s
  · filter_upwards [hp_pos, hC_ev, eventually_ge_atTop 1] with n hp h1 hn hzero
    have hq_pos : 0 < 1 - (p n : ℝ) := by
      rcases eq_or_lt_of_le (unitInterval.one_sub_nonneg (p n)) with h0 | hlt
      · rw [← h0, zero_pow (by omega : n ≠ 0), mul_zero] at h1; linarith
      · exact hlt
    have harg_pos : 0 < (n : ℝ) * (p n : ℝ) * (1 - (p n : ℝ)) ^ n :=
      mul_pos (mul_pos (Nat.cast_pos.mpr hn) hp) (pow_pos hq_pos n)
    have htb_pos : 0 < treeBeta ((n : ℝ) * (p n : ℝ) * (1 - (p n : ℝ)) ^ n) :=
      treeBeta_pos harg_pos (mul_p_mul_q_pow_le_exp_neg_one n (p n))
    exact (pow_pos (div_pos htb_pos hp) s).ne' hzero

/-- **Section 6 unified bounded-$n q^n$ formula (`main.tex:761`)**:
if $n q_n^n = O(1)$ (with $p_n > 0$ eventually), then for every $s \ge 0$,
$\mathsf{E}(\nu_n - 1)^{\underline{s}} - (\beta(n p_n q_n^n) / p_n)^s \to 0$. -/
theorem tendsto_compSubOneFactorialMoment_sub_unified (p : ℕ → unitInterval)
    (hp_pos : ∀ᶠ n : ℕ in atTop, 0 < (p n : ℝ))
    (hbdd : (fun n : ℕ ↦ (n : ℝ) * (1 - (p n : ℝ)) ^ n) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)))
    (s : ℕ) :
    Tendsto
      (fun n : ℕ ↦
        compSubOneFactorialMoment n s (p n) -
          (treeBeta ((n : ℝ) * (p n : ℝ) * (1 - (p n : ℝ)) ^ n) / (p n : ℝ)) ^ s)
      atTop (𝓝 0) := by
  classical
  rcases eq_or_ne s 0 with rfl | hs0
  · refine tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun n ↦ ?_)
    simp [compSubOneFactorialMoment_zero_right]
  · have hs1 : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr hs0
    obtain ⟨M, hM_ev⟩ := hbdd.bound
    have hM_nn : ∀ᶠ n : ℕ in atTop, (n : ℝ) * (1 - (p n : ℝ)) ^ n ≤ max M 1 := by
      filter_upwards [hM_ev] with n hn
      rw [Real.norm_eq_abs, norm_one, mul_one] at hn
      exact (le_abs_self _).trans (hn.trans (le_max_left M 1))
    have hq0 : Tendsto (fun n : ℕ ↦ (1 - (p n : ℝ)) ^ n) atTop (𝓝 0) := by
      have hdiv : Tendsto (fun n : ℕ ↦ max M 1 / (n : ℝ)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (max M 1)
      refine squeeze_zero' (Filter.Eventually.of_forall fun n ↦
        pow_nonneg (unitInterval.one_sub_nonneg _) _) ?_ hdiv
      filter_upwards [hM_nn, eventually_ge_atTop 1] with n hn h1
      exact (le_div_iff₀ (Nat.cast_pos.mpr h1)).mpr (by linarith)
    have hnpq0 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) * (1 - (p n : ℝ)) ^ n) atTop (𝓝 0) :=
      tendsto_mul_p_mul_q_pow_zero_of_pow_zero p hq0
    have hbeta_diff : Tendsto
        (fun n : ℕ ↦
          treeBeta ((n : ℝ) * (p n : ℝ) * (1 - (p n : ℝ)) ^ n) / (p n : ℝ) -
            (n : ℝ) * (1 - (p n : ℝ)) ^ n) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hrat := Metric.tendsto_nhdsWithin_nhds.mp tendsto_treeBeta_div_self
        (ε / max M 1) (div_pos hε (lt_of_lt_of_le zero_lt_one (le_max_right M 1)))
      obtain ⟨δ, hδ0, hδ⟩ := hrat
      have hEv := (hnpq0.eventually (Iio_mem_nhds hδ0)).and (hp_pos.and (hM_nn.and
        (eventually_ge_atTop 1)))
      obtain ⟨N, hN⟩ := eventually_atTop.mp hEv
      refine ⟨N, fun n hn ↦ ?_⟩
      obtain ⟨hlt, hp, hMle, h1⟩ := hN n hn
      rw [Real.dist_eq, sub_zero]
      rcases eq_or_lt_of_le (unitInterval.one_sub_nonneg (p n)) with hqzero | hqpos
      · rw [← hqzero, zero_pow (by omega : n ≠ 0), mul_zero, mul_zero, treeBeta_zero, zero_div,
          sub_self, abs_zero]
        exact hε
      · set x : ℝ := (n : ℝ) * (p n : ℝ) * (1 - (p n : ℝ)) ^ n
        have hx_pos : 0 < x := mul_pos (mul_pos (Nat.cast_pos.mpr h1) hp) (pow_pos hqpos n)
        have hdist_x : dist x 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos]; exact hlt
        have htb := hδ (Set.mem_compl_singleton_iff.mpr hx_pos.ne') hdist_x
        rw [Real.dist_eq] at htb
        have hrew : treeBeta x / (p n : ℝ) - (n : ℝ) * (1 - (p n : ℝ)) ^ n =
            (treeBeta x / x - 1) * ((n : ℝ) * (1 - (p n : ℝ)) ^ n) := by
          have hx_ne : x ≠ 0 := hx_pos.ne'
          dsimp only [x] at hx_ne ⊢
          field_simp [hp.ne', hx_ne]
        rw [hrew, abs_mul, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hqpos.le n))]
        have hM_pos : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
        calc
          |treeBeta x / x - 1| * ((n : ℝ) * (1 - (p n : ℝ)) ^ n) ≤
              |treeBeta x / x - 1| * max M 1 :=
            mul_le_mul_of_nonneg_left hMle (abs_nonneg _)
          _ < (ε / max M 1) * max M 1 := mul_lt_mul_of_pos_right htb hM_pos
          _ = ε := div_mul_cancel₀ ε hM_pos.ne'
    refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
    obtain ⟨K0, hK0⟩ := eventually_atTop.mp (hns.eventually hM_nn)
    let aSeq : ℕ → ℝ := fun k ↦ (ns (k + K0) : ℝ) * (1 - (p (ns (k + K0)) : ℝ)) ^ (ns (k + K0))
    have ha_mem : ∀ k : ℕ, aSeq k ∈ Set.Icc (0 : ℝ) (max M 1) := fun k ↦
      ⟨mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (unitInterval.one_sub_nonneg _) _),
        hK0 (k + K0) (Nat.le_add_left K0 k)⟩
    obtain ⟨a, hamem, ms', hms'_mono, halim⟩ := isCompact_Icc.tendsto_subseq ha_mem
    let ms : ℕ → ℕ := fun k ↦ ms' k + K0
    refine ⟨ms, ?_⟩
    let sub : ℕ → ℕ := ns ∘ ms
    have hsub_top : Tendsto sub atTop atTop :=
      hns.comp ((tendsto_add_atTop_nat K0).comp hms'_mono.tendsto_atTop)
    have hsub_a : Tendsto (fun k : ℕ ↦ (sub k : ℝ) * (1 - (p (sub k) : ℝ)) ^ (sub k)) atTop (𝓝 a) :=
      halim
    have hbeta_a : Tendsto
        (fun k : ℕ ↦ treeBeta ((sub k : ℝ) * (p (sub k) : ℝ) * (1 - (p (sub k) : ℝ)) ^ (sub k)) /
          (p (sub k) : ℝ)) atTop (𝓝 a) := by
      have h := (hbeta_diff.comp hsub_top).add hsub_a
      rw [zero_add] at h
      refine h.congr' (Filter.Eventually.of_forall fun k ↦ ?_)
      dsimp only [Function.comp_apply]; ring
    have hmom_a : Tendsto (fun k : ℕ ↦ compSubOneFactorialMoment (sub k) s (p (sub k)))
        atTop (𝓝 (a ^ s)) := by
      rcases eq_or_lt_of_le hamem.1 with rfl | ha_pos
      · let pTilde : ℕ → unitInterval := fun m ↦ if m ∈ Set.range sub then p m else 1
        have hpTilde_on : ∀ k : ℕ, pTilde (sub k) = p (sub k) := fun k ↦ by
          simp [pTilde]
        have h0_tilde : Tendsto (fun m : ℕ ↦ (m : ℝ) * (1 - (pTilde m : ℝ)) ^ m) atTop (𝓝 0) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          have h1 : ∀ᶠ m : ℕ in atTop, m ∈ Set.range sub →
              (m : ℝ) * (1 - (p m : ℝ)) ^ m < ε :=
            exists_large_preimage_of_tendsto (P := fun m ↦ (m : ℝ) * (1 - (p m : ℝ)) ^ m < ε)
              (hsub_a.eventually (Iio_mem_nhds hε))
          obtain ⟨N, hN⟩ := eventually_atTop.mp (h1.and (eventually_ge_atTop 1))
          refine ⟨N, fun m hm ↦ ?_⟩
          obtain ⟨h1m, hm1⟩ := hN m hm
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg m)
            (pow_nonneg (unitInterval.one_sub_nonneg _) m))]
          by_cases hmemsub : m ∈ Set.range sub
          · simp only [pTilde, hmemsub, ↓reduceIte]; exact h1m hmemsub
          · simp only [pTilde, hmemsub, ↓reduceIte]
            simp [zero_pow (by omega : m ≠ 0), hε]
        have h :=
          (tendsto_compSubOneFactorialMoment_of_tendsto_mul_pow_zero pTilde h0_tilde hs1).comp
            hsub_top
        rw [zero_pow hs0]
        refine h.congr' (Filter.Eventually.of_forall fun k ↦ ?_)
        dsimp only [Function.comp_apply]; rw [hpTilde_on k]
      · let qAlt : ℕ → ℝ := fun m ↦ (a / (m : ℝ)) ^ (1 / (m : ℝ))
        have hqAlt_mem : ∀ {m : ℕ}, 1 ≤ m → a ≤ (m : ℝ) → 0 < qAlt m ∧ qAlt m ≤ 1 :=
          fun {m} hm ham ↦ by
            have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
            have hpos : 0 < a / (m : ℝ) := div_pos ha_pos hm_pos
            have hle1 : a / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr ham
            exact ⟨Real.rpow_pos_of_pos hpos _, Real.rpow_le_one hpos.le hle1 (by positivity)⟩
        let pTilde : ℕ → unitInterval := fun m ↦
          if m ∈ Set.range sub then p m
          else if h : 1 ≤ m ∧ a ≤ (m : ℝ) then
            ⟨1 - qAlt m, ⟨sub_nonneg.mpr (hqAlt_mem h.1 h.2).2,
              by linarith [(hqAlt_mem h.1 h.2).1]⟩⟩
          else 0
        have hpTilde_on : ∀ k : ℕ, pTilde (sub k) = p (sub k) := fun k ↦ by
          simp [pTilde]
        have hqAlt_pow : ∀ {m : ℕ}, 1 ≤ m → a ≤ (m : ℝ) → (qAlt m) ^ m = a / (m : ℝ) :=
          fun {m} hm ham ↦ by
            have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
            dsimp only [qAlt]
            rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos ha_pos hm_pos).le,
              one_div_mul_cancel hm_pos.ne', Real.rpow_one]
        have hqTilde0 : Tendsto (fun m : ℕ ↦ (1 - (pTilde m : ℝ)) ^ m) atTop (𝓝 0) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          have h1 : ∀ᶠ m : ℕ in atTop, m ∈ Set.range sub → (1 - (p m : ℝ)) ^ m < ε :=
            exists_large_preimage_of_tendsto (P := fun m ↦ (1 - (p m : ℝ)) ^ m < ε)
              ((hq0.comp hsub_top).eventually (Iio_mem_nhds hε))
          have h2 : ∀ᶠ m : ℕ in atTop, a / (m : ℝ) < ε := by
            have hdiv : Tendsto (fun m : ℕ ↦ a / (m : ℝ)) atTop (𝓝 0) := by
              simpa [div_eq_mul_inv] using
                (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul a
            exact hdiv.eventually (Iio_mem_nhds hε)
          have h3 : ∀ᶠ m : ℕ in atTop, 1 ≤ m ∧ a ≤ (m : ℝ) :=
            (eventually_ge_atTop 1).and (tendsto_natCast_atTop_atTop.eventually (Ici_mem_atTop a))
          obtain ⟨N, hN⟩ := eventually_atTop.mp (h1.and (h2.and h3))
          refine ⟨N, fun m hm ↦ ?_⟩
          obtain ⟨h1m, h2m, hm1, hma⟩ := hN m hm
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (unitInterval.one_sub_nonneg _) _)]
          by_cases hmemsub : m ∈ Set.range sub
          · simp only [pTilde, hmemsub, ↓reduceIte]; exact h1m hmemsub
          · simp only [pTilde, hmemsub, ↓reduceIte, hm1, hma, and_self, ↓reduceDIte]
            change (1 - (1 - qAlt m)) ^ m < ε
            rw [sub_sub_cancel, hqAlt_pow hm1 hma]; exact h2m
        have hC_tilde : ∀ᶠ m : ℕ in atTop, a / 2 ≤ (m : ℝ) * (1 - (pTilde m : ℝ)) ^ m := by
          have h1 := exists_large_preimage_of_tendsto
            (P := fun m ↦ a / 2 ≤ (m : ℝ) * (1 - (p m : ℝ)) ^ m)
            (hsub_a.eventually (Ici_mem_nhds (half_lt_self ha_pos)))
          have h3 : ∀ᶠ m : ℕ in atTop, 1 ≤ m ∧ a ≤ (m : ℝ) :=
            (eventually_ge_atTop 1).and (tendsto_natCast_atTop_atTop.eventually (Ici_mem_atTop a))
          filter_upwards [h1, h3] with m hm ⟨hm1, hma⟩
          by_cases hmemsub : m ∈ Set.range sub
          · simp only [pTilde, hmemsub, ↓reduceIte]; exact hm hmemsub
          · simp only [pTilde, hmemsub, ↓reduceIte, hm1, hma, and_self, ↓reduceDIte]
            change a / 2 ≤ (m : ℝ) * (1 - (1 - qAlt m)) ^ m
            rw [sub_sub_cancel, hqAlt_pow hm1 hma,
              mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]
            linarith
        have hdiv := (tendsto_compSubOneFactorialMoment_div_zone3 pTilde (half_pos ha_pos) hqTilde0
          hC_tilde s).comp hsub_top
        have hmul := hdiv.mul (hsub_a.pow s)
        rw [one_mul] at hmul
        refine hmul.congr' ?_
        filter_upwards [hsub_a.eventually (Ioi_mem_nhds (half_lt_self ha_pos))] with k hk
        have hk_pos : 0 < (sub k : ℝ) * (1 - (p (sub k) : ℝ)) ^ (sub k) := by linarith
        dsimp only [Function.comp_apply]
        rw [hpTilde_on k, div_mul_cancel₀ _ (pow_pos hk_pos s).ne']
    simpa [sub_self, sub, Function.comp_apply] using hmom_a.sub (hbeta_a.pow s)

/-- **Abstract universal asymptotic formula (`main.tex:73-75`)**:
for every sequence $p_n \in (0, 1]$ (eventually) and every fixed $s \ge 0$, there exist
sequences $\varepsilon_1, \varepsilon_2 \to 0$ such that eventually
$\mathsf{E}(\nu_n - 1)^{\underline{s}} = (1 + \varepsilon_1(n))(\beta(n p_n q_n^n)/p_n)^s +
\varepsilon_2(n)$. -/
theorem compSubOneFactorialMoment_abstract_asymptotic (p : ℕ → unitInterval)
    (hp_pos : ∀ᶠ n : ℕ in atTop, 0 < (p n : ℝ)) (s : ℕ) :
    ∃ (ε₁ ε₂ : ℕ → ℝ),
      Tendsto ε₁ atTop (𝓝 0) ∧ Tendsto ε₂ atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop,
        compSubOneFactorialMoment n s (p n) =
          (1 + ε₁ n) *
              (treeBeta ((n : ℝ) * (p n : ℝ) * (1 - (p n : ℝ)) ^ n) / (p n : ℝ)) ^ s +
            ε₂ n := by
  classical
  let M : ℕ → ℝ := fun n ↦
    (treeBeta ((n : ℝ) * (p n : ℝ) * (1 - (p n : ℝ)) ^ n) / (p n : ℝ)) ^ s
  let ε₁ : ℕ → ℝ := fun n ↦
    if 1 ≤ (n : ℝ) * (1 - (p n : ℝ)) ^ n then
      compSubOneFactorialMoment n s (p n) / M n - 1
    else 0
  let ε₂ : ℕ → ℝ := fun n ↦
    if 1 ≤ (n : ℝ) * (1 - (p n : ℝ)) ^ n then 0
    else compSubOneFactorialMoment n s (p n) - M n
  refine ⟨ε₁, ε₂, ?_, ?_, ?_⟩
  · let qAlt : ℕ → ℝ := fun m ↦ (1 / (m : ℝ)) ^ (1 / (m : ℝ))
    have hqAlt_mem : ∀ {m : ℕ}, 2 ≤ m → 0 < qAlt m ∧ qAlt m < 1 := fun {m} hm ↦ by
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlt1 : 1 / (m : ℝ) < 1 := (div_lt_one hm_pos).mpr (by exact_mod_cast (by omega : 1 < m))
      exact ⟨Real.rpow_pos_of_pos (div_pos one_pos hm_pos) _,
        Real.rpow_lt_one (div_pos one_pos hm_pos).le hlt1 (div_pos one_pos hm_pos)⟩
    let pBig : ℕ → unitInterval := fun m ↦
      if 1 ≤ (m : ℝ) * (1 - (p m : ℝ)) ^ m then p m
      else if h : 2 ≤ m then
        ⟨1 - qAlt m, ⟨sub_nonneg.mpr (hqAlt_mem h).2.le, by linarith [(hqAlt_mem h).1]⟩⟩
      else 1
    have hpBig_pos : ∀ᶠ m : ℕ in atTop, 0 < (pBig m : ℝ) := by
      filter_upwards [hp_pos, eventually_ge_atTop 2] with m hp hm
      by_cases h1 : 1 ≤ (m : ℝ) * (1 - (p m : ℝ)) ^ m
      · simp only [pBig, h1, ↓reduceIte]; exact hp
      · simp only [pBig, h1, ↓reduceIte, hm, ↓reduceDIte]
        linarith [(hqAlt_mem hm).2]
    have hCBig : ∀ᶠ m : ℕ in atTop, (1 : ℝ) ≤ (m : ℝ) * (1 - (pBig m : ℝ)) ^ m := by
      filter_upwards [eventually_ge_atTop 2] with m hm
      by_cases h1 : 1 ≤ (m : ℝ) * (1 - (p m : ℝ)) ^ m
      · simp only [pBig, h1, ↓reduceIte]
      · simp only [pBig, h1, ↓reduceIte, hm, ↓reduceDIte]
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
        have hpow : (qAlt m) ^ m = 1 / (m : ℝ) := by
          dsimp only [qAlt]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos one_pos hm_pos).le,
            one_div_mul_cancel hm_pos.ne', Real.rpow_one]
        rw [sub_sub_cancel, hpow, mul_one_div_cancel hm_pos.ne']
    have hrat := (tendsto_ratio_of_subseq_ge_const pBig one_pos hpBig_pos hCBig s).sub_const 1
    rw [sub_self] at hrat
    rw [Metric.tendsto_atTop] at hrat ⊢
    intro δ hδ
    obtain ⟨N, hN⟩ := hrat δ hδ
    refine ⟨N, fun n hn ↦ ?_⟩
    by_cases h1 : 1 ≤ (n : ℝ) * (1 - (p n : ℝ)) ^ n
    · have hEq : ε₁ n = compSubOneFactorialMoment n s (pBig n) /
          (treeBeta ((n : ℝ) * (pBig n : ℝ) * (1 - (pBig n : ℝ)) ^ n) / (pBig n : ℝ)) ^ s - 1 := by
        simp [ε₁, pBig, M, h1]
      rw [hEq]
      exact hN n hn
    · simp [ε₁, h1, hδ]
  · let pSmall : ℕ → unitInterval := fun m ↦
      if 1 ≤ (m : ℝ) * (1 - (p m : ℝ)) ^ m then 1 else p m
    have hpSmall_pos : ∀ᶠ m : ℕ in atTop, 0 < (pSmall m : ℝ) := by
      filter_upwards [hp_pos] with m hp
      by_cases h1 : 1 ≤ (m : ℝ) * (1 - (p m : ℝ)) ^ m
      · simp [pSmall, h1]
      · simp [pSmall, h1, hp]
    have hbddSmall : (fun m : ℕ ↦ (m : ℝ) * (1 - (pSmall m : ℝ)) ^ m) =O[atTop]
        (fun _ : ℕ ↦ (1 : ℝ)) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨1, ?_⟩
      filter_upwards [eventually_ge_atTop 1] with m hm
      rw [Real.norm_eq_abs, norm_one, mul_one,
        abs_of_nonneg (mul_nonneg (Nat.cast_nonneg m)
          (pow_nonneg (unitInterval.one_sub_nonneg _) m))]
      by_cases h1 : 1 ≤ (m : ℝ) * (1 - (p m : ℝ)) ^ m
      · simp [pSmall, h1, zero_pow (by omega : m ≠ 0)]
      · simp only [pSmall, h1, ↓reduceIte]; linarith
    have hsub := tendsto_compSubOneFactorialMoment_sub_unified pSmall hpSmall_pos hbddSmall s
    rw [Metric.tendsto_atTop] at hsub ⊢
    intro δ hδ
    obtain ⟨N, hN⟩ := hsub δ hδ
    refine ⟨N, fun n hn ↦ ?_⟩
    by_cases h1 : 1 ≤ (n : ℝ) * (1 - (p n : ℝ)) ^ n
    · simp [ε₂, h1, hδ]
    · have hEq : ε₂ n = compSubOneFactorialMoment n s (pSmall n) -
          (treeBeta ((n : ℝ) * (pSmall n : ℝ) * (1 - (pSmall n : ℝ)) ^ n) /
            (pSmall n : ℝ)) ^ s := by
        simp [ε₂, pSmall, M, h1]
      rw [hEq]
      exact hN n hn
  · filter_upwards [hp_pos, eventually_ge_atTop 1] with n hp hn
    by_cases h1 : 1 ≤ (n : ℝ) * (1 - (p n : ℝ)) ^ n
    · have hq_pos : 0 < 1 - (p n : ℝ) := by
        rcases eq_or_lt_of_le (unitInterval.one_sub_nonneg (p n)) with h0 | hlt
        · rw [← h0, zero_pow (by omega : n ≠ 0), mul_zero] at h1; linarith
        · exact hlt
      have harg_pos : 0 < (n : ℝ) * (p n : ℝ) * (1 - (p n : ℝ)) ^ n :=
        mul_pos (mul_pos (Nat.cast_pos.mpr hn) hp) (pow_pos hq_pos n)
      have hM_ne : M n ≠ 0 :=
        (pow_pos (div_pos (treeBeta_pos harg_pos
          (mul_p_mul_q_pow_le_exp_neg_one n (p n))) hp) s).ne'
      simp only [ε₁, ε₂, h1, ↓reduceIte, add_zero]
      dsimp only [M] at hM_ne ⊢
      field_simp [hM_ne]
      ring
    · simp only [ε₁, ε₂, h1, ↓reduceIte, add_zero, one_mul]
      dsimp only [M]; ring

end Papers.arxiv_1904_01263

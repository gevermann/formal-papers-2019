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
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_1904_01263.BasicRelations
public import Papers.arxiv_1904_01263.Consequences
public import Papers.arxiv_1904_01263.Defs
public import Papers.arxiv_1904_01263.MomentEquations

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.Order.Field

/-!
# Section 5.2: Asymptotics for $q^n \to e^{-\alpha}$ (Theorem 2)

Formalizes Section 5.2 (*Asymptotics for $q^n \to e^{-\alpha}$*, Theorem 2,
`main.tex:593-647`) and its Section 5.3 specialization (`main.tex:716, 723`) of Nikolay Kazimirow,
*On some estimates for Erdős–Rényi random graph* (`arXiv:1904.01263v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1904_01263.tendsto_q_one_of_pow_tendsto_exp`,
  `Papers.arxiv_1904_01263.tendsto_p_zero_of_pow_tendsto_exp`,
  `Papers.arxiv_1904_01263.tendsto_mul_p_of_pow_tendsto_exp`,
  `Papers.arxiv_1904_01263.tendsto_mul_p_mul_q_pow_of_pow_tendsto_exp`
- `Papers.arxiv_1904_01263.tendsto_compSubOneFactorialMoment_div_zone2_pos`,
  `Papers.arxiv_1904_01263.isEquivalent_compSubOneFactorialMoment_zone2_pos`
- `Papers.arxiv_1904_01263.tendsto_compSubOneFactorialMoment_div_zone2_zero`,
  `Papers.arxiv_1904_01263.isEquivalent_compSubOneFactorialMoment_zone2_zero`
- `Papers.arxiv_1904_01263.tendsto_compSubOneFactorialMomentPoly_rpow_inv_pred`,
  `Papers.arxiv_1904_01263.tendsto_compSubOneFactorialMomentPoly_pred_rpow_inv_pred`

## Source correspondence

`main.tex` (`arXiv:1904.01263v1`):
- Section 5.2 (Theorem 2, lines 593–647),
- Section 5.3 specialization with $q_1^{n-1} = \varepsilon$ (lines 714–725).
-/

public section

namespace Papers.arxiv_1904_01263

open Asymptotics Filter MeasureTheory Polynomial
open scoped BigOperators Nat Topology

private lemma tendsto_sum_atTop {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {g : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_prod_atTop {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {g : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun n ↦ ∏ i ∈ s, f i n) atTop (𝓝 (∏ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### 1. Preliminary Limits from $q_n^n \to e^{-\alpha}$ -/

private lemma eventually_q_pos_of_pow_tendsto_exp {p : ℕ → unitInterval} {α : ℝ}
    (hq : Tendsto (fun n ↦ (1 - (p n : ℝ)) ^ n) atTop (𝓝 (Real.exp (-α)))) :
    ∀ᶠ n : ℕ in atTop, 0 < 1 - (p n : ℝ) := by
  filter_upwards [hq.eventually (Ioi_mem_nhds (Real.exp_pos (-α))), eventually_ge_atTop 1]
    with n hn h1
  rcases eq_or_lt_of_le (sub_nonneg.mpr (p n).2.2) with h0 | hlt
  · rw [← h0, zero_pow (by omega : n ≠ 0)] at hn
    exact False.elim (lt_irrefl 0 hn)
  · exact hlt

private lemma tendsto_mul_log_q_of_pow_tendsto_exp {p : ℕ → unitInterval} {α : ℝ}
    (hq : Tendsto (fun n ↦ (1 - (p n : ℝ)) ^ n) atTop (𝓝 (Real.exp (-α)))) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.log (1 - (p n : ℝ))) atTop (𝓝 (-α)) := by
  have hlog := (Real.continuousAt_log (Real.exp_pos (-α)).ne').tendsto.comp hq
  rw [Real.log_exp] at hlog
  exact hlog.congr' (Filter.Eventually.of_forall fun n ↦ Real.log_pow (1 - (p n : ℝ)) n)

/-- If $q_n^n = (1 - p_n)^n \to e^{-\alpha}$, then $q_n = 1 - p_n \to 1$. -/
theorem tendsto_q_one_of_pow_tendsto_exp {p : ℕ → unitInterval} {α : ℝ}
    (hq : Tendsto (fun n ↦ (1 - (p n : ℝ)) ^ n) atTop (𝓝 (Real.exp (-α)))) :
    Tendsto (fun n ↦ 1 - (p n : ℝ)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlog0 : Tendsto (fun n : ℕ ↦ Real.log (1 - (p n : ℝ))) atTop (𝓝 0) := by
    have hmul := (tendsto_mul_log_q_of_pow_tendsto_exp hq).mul hinv
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn0]
  have hexp := Real.continuous_exp.continuousAt.tendsto.comp hlog0
  rw [Real.exp_zero] at hexp
  refine hexp.congr' ?_
  filter_upwards [eventually_q_pos_of_pow_tendsto_exp hq] with n hn
  exact Real.exp_log hn

/-- If $q_n^n = (1 - p_n)^n \to e^{-\alpha}$, then $p_n \to 0$. -/
theorem tendsto_p_zero_of_pow_tendsto_exp {p : ℕ → unitInterval} {α : ℝ}
    (hq : Tendsto (fun n ↦ (1 - (p n : ℝ)) ^ n) atTop (𝓝 (Real.exp (-α)))) :
    Tendsto (fun n ↦ (p n : ℝ)) atTop (𝓝 0) := by
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_q_one_of_pow_tendsto_exp hq)

/-- If $q_n^n = (1 - p_n)^n \to e^{-\alpha}$, then $n p_n \to \alpha$ (`main.tex:628`). -/
theorem tendsto_mul_p_of_pow_tendsto_exp {p : ℕ → unitInterval} {α : ℝ}
    (hq : Tendsto (fun n ↦ (1 - (p n : ℝ)) ^ n) atTop (𝓝 (Real.exp (-α)))) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) atTop (𝓝 α) := by
  have hneg : Tendsto (fun n : ℕ ↦ -((n : ℝ) * Real.log (1 - (p n : ℝ)))) atTop (𝓝 α) := by
    simpa using (tendsto_mul_log_q_of_pow_tendsto_exp hq).neg
  have hlow :
      Tendsto (fun n : ℕ ↦ (1 - (p n : ℝ)) * (-((n : ℝ) * Real.log (1 - (p n : ℝ)))))
        atTop (𝓝 α) := by
    simpa using (tendsto_q_one_of_pow_tendsto_exp hq).mul hneg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hneg ?_ ?_
  · filter_upwards [eventually_q_pos_of_pow_tendsto_exp hq] with n hqn
    have hlog_inv := Real.log_le_sub_one_of_pos (inv_pos.mpr hqn)
    rw [Real.log_inv] at hlog_inv
    have hmul := mul_le_mul_of_nonneg_left hlog_inv hqn.le
    have hsimp : (1 - (p n : ℝ)) * ((1 - (p n : ℝ))⁻¹ - 1) = (p n : ℝ) := by
      have hne : 1 - (p n : ℝ) ≠ 0 := hqn.ne'
      field_simp [hne]; ring
    rw [hsimp] at hmul
    have := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (α := ℝ) n)
    linarith
  · filter_upwards [eventually_q_pos_of_pow_tendsto_exp hq] with n hqn
    have hlog := Real.log_le_sub_one_of_pos hqn
    have := mul_le_mul_of_nonneg_left (show (p n : ℝ) ≤ -Real.log (1 - (p n : ℝ)) by linarith)
      (Nat.cast_nonneg (α := ℝ) n)
    linarith

/-- If $q_n^n = (1 - p_n)^n \to e^{-\alpha}$, then $n p_n q_n^n \to \alpha e^{-\alpha}$
(`main.tex:628`). -/
theorem tendsto_mul_p_mul_q_pow_of_pow_tendsto_exp {p : ℕ → unitInterval} {α : ℝ}
    (hq : Tendsto (fun n ↦ (1 - (p n : ℝ)) ^ n) atTop (𝓝 (Real.exp (-α)))) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) * (1 - (p n : ℝ)) ^ n)
      atTop (𝓝 (α * Real.exp (-α))) :=
  (tendsto_mul_p_of_pow_tendsto_exp hq).mul hq

private lemma mul_exp_neg_le_exp_neg_one (α : ℝ) : α * Real.exp (-α) ≤ Real.exp (-1) := by
  have h1 : α ≤ Real.exp (α - 1) := by linarith [Real.add_one_le_exp (α - 1)]
  calc
    α * Real.exp (-α) ≤ Real.exp (α - 1) * Real.exp (-α) :=
      mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-α)).le
    _ = Real.exp (-1) := by rw [← Real.exp_add]; congr 1; ring

/-! ### 2. Moment Bounds and Termwise Limits for the Inductive Step -/

private lemma descFactorial_le_pow (a s : ℕ) : a.descFactorial s ≤ a ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.descFactorial_succ, pow_succ']
    exact Nat.mul_le_mul (Nat.sub_le a s) ih

private lemma compSubOneFactorialMomentPoly_nonneg {m : ℕ} (hm : 1 ≤ m) (s : ℕ)
    (p : unitInterval) :
    0 ≤ compSubOneFactorialMomentPoly m s (1 - (p : ℝ)) := by
  rw [compSubOneFactorialMomentPoly_def]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  rcases k with _ | k
  · simp [componentProbPoly_zero_right_of_ne (by omega : m ≠ 0)]
  · have hprob : 0 ≤ componentProbPoly m (k + 1) (1 - (p : ℝ)) := by
      rw [← componentProb_eq_componentProbPoly, componentProb_def]
      exact measureReal_nonneg
    have hpoch : (descPochhammer ℝ s).eval (((k + 1 : ℕ) : ℝ) - 1) =
        ((k.descFactorial s : ℕ) : ℝ) := by
      push_cast; rw [add_sub_cancel_right, descPochhammer_eval_eq_descFactorial]
    rw [hpoch]
    exact mul_nonneg (Nat.cast_nonneg _) hprob

private lemma compSubOneFactorialMomentPoly_le_pow {m : ℕ} (hm : 1 ≤ m) (s : ℕ)
    (p : unitInterval) :
    compSubOneFactorialMomentPoly m s (1 - (p : ℝ)) ≤ (m : ℝ) ^ s := by
  rw [compSubOneFactorialMomentPoly_def]
  have hsum : ∑ k ∈ Finset.range (m + 1),
      (descPochhammer ℝ s).eval ((k : ℝ) - 1) * componentProbPoly m k (1 - (p : ℝ)) ≤
      ∑ k ∈ Finset.range (m + 1), (m : ℝ) ^ s * componentProbPoly m k (1 - (p : ℝ)) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rcases k with _ | k
    · simp [componentProbPoly_zero_right_of_ne (by omega : m ≠ 0)]
    · have hprob : 0 ≤ componentProbPoly m (k + 1) (1 - (p : ℝ)) := by
        rw [← componentProb_eq_componentProbPoly, componentProb_def]
        exact measureReal_nonneg
      have hpoch : (descPochhammer ℝ s).eval (((k + 1 : ℕ) : ℝ) - 1) =
          ((k.descFactorial s : ℕ) : ℝ) := by
        push_cast; rw [add_sub_cancel_right, descPochhammer_eval_eq_descFactorial]
      rw [hpoch]
      refine mul_le_mul_of_nonneg_right ?_ hprob
      exact_mod_cast (descFactorial_le_pow k s).trans (Nat.pow_le_pow_left (by omega) s)
  exact hsum.trans (by rw [← Finset.mul_sum, sum_componentProbPoly, mul_one])

private lemma connectedProbPoly_nonneg (k : ℕ) (p : unitInterval) :
    0 ≤ connectedProbPoly k (1 - (p : ℝ)) := by
  rw [← connectedProb_eq_connectedProbPoly, connectedProb_def]
  exact measureReal_nonneg

private lemma tail_sum_nonneg {n : ℕ} (k₀ s : ℕ) (p : unitInterval) :
    0 ≤ ∑ k ∈ Finset.Ico (k₀ + 1) n,
      ((n - 1).choose k : ℝ) * (1 - (p : ℝ)) ^ (k * (n - k)) *
        connectedProbPoly k (1 - (p : ℝ)) *
        compSubOneFactorialMomentPoly (n - k) s (1 - (p : ℝ)) := by
  refine Finset.sum_nonneg fun k hk ↦ ?_
  have hkn : k < n := (Finset.mem_Ico.mp hk).2
  exact mul_nonneg
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.mpr p.2.2) _))
      (connectedProbPoly_nonneg k p))
    (compSubOneFactorialMomentPoly_nonneg (by omega) s p)

private lemma tail_sum_le {n : ℕ} (hn : 1 ≤ n) (k₀ s : ℕ) (p : unitInterval) :
    (∑ k ∈ Finset.Ico (k₀ + 1) n,
      ((n - 1).choose k : ℝ) * (1 - (p : ℝ)) ^ (k * (n - k)) *
        connectedProbPoly k (1 - (p : ℝ)) *
        compSubOneFactorialMomentPoly (n - k) s (1 - (p : ℝ))) ≤
      (n : ℝ) ^ (s + 1) / ((k₀ + 1 : ℕ) : ℝ) := by
  set q : ℝ := 1 - (p : ℝ)
  have hq0 : 0 ≤ q := sub_nonneg.mpr p.2.2
  have hq1 : q ≤ 1 := sub_le_self 1 p.2.1
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < ((k₀ + 1 : ℕ) : ℝ)), mul_comm, Finset.mul_sum]
  have hterm :
      ∑ k ∈ Finset.Ico (k₀ + 1) n,
        ((k₀ + 1 : ℕ) : ℝ) *
          (((n - 1).choose k : ℝ) * q ^ (k * (n - k)) * connectedProbPoly k q *
            compSubOneFactorialMomentPoly (n - k) s q) ≤
      ∑ k ∈ Finset.Ico (k₀ + 1) n,
        (n : ℝ) ^ s *
          (((n - 1).choose k : ℝ) * q ^ (k * (n - 1 - k)) * (k : ℝ) * connectedProbPoly k q) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk_lo : k₀ + 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hk_hi : k < n := (Finset.mem_Ico.mp hk).2
    have hmom : compSubOneFactorialMomentPoly (n - k) s q ≤ (n : ℝ) ^ s :=
      (compSubOneFactorialMomentPoly_le_pow (by omega) s p).trans
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le n k) s)
    have hqpow : q ^ (k * (n - k)) ≤ q ^ (k * (n - 1 - k)) := by
      have hexp : k * (n - k) = k * (n - 1 - k) + k := by
        rw [show n - k = (n - 1 - k) + 1 by omega, mul_add, mul_one]
      rw [hexp, pow_add]
      exact mul_le_of_le_one_right (pow_nonneg hq0 _) (pow_le_one₀ hq0 hq1)
    have hpk := connectedProbPoly_nonneg k p
    have hmom0 := compSubOneFactorialMomentPoly_nonneg (m := n - k) (by omega) s p
    have hstep :
        ((k₀ + 1 : ℕ) : ℝ) *
          (((n - 1).choose k : ℝ) * q ^ (k * (n - k)) * connectedProbPoly k q *
            compSubOneFactorialMomentPoly (n - k) s q) ≤
        (k : ℝ) *
          (((n - 1).choose k : ℝ) * q ^ (k * (n - 1 - k)) * connectedProbPoly k q *
            (n : ℝ) ^ s) := by
      refine mul_le_mul (by exact_mod_cast hk_lo) ?_
        (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0 _)) hpk) hmom0)
        (Nat.cast_nonneg k)
      exact mul_le_mul
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqpow (Nat.cast_nonneg _)) hpk)
        hmom hmom0 (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0 _)) hpk)
    exact hstep.trans_eq (by ring)
  have hsum_le :
      ∑ k ∈ Finset.Ico (k₀ + 1) n,
        ((n - 1).choose k : ℝ) * q ^ (k * (n - 1 - k)) * (k : ℝ) * connectedProbPoly k q ≤
      ((n - 1 : ℕ) : ℝ) := by
    rw [sum_choose_mul_connectedProbPoly (n - 1) q]
    refine Finset.sum_le_sum_of_subset_of_nonneg
      (fun k hk ↦ Finset.mem_range.mpr (by have := (Finset.mem_Ico.mp hk).2; omega))
      fun k _ _ ↦ mul_nonneg
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0 _)) (Nat.cast_nonneg _))
        (connectedProbPoly_nonneg k p)
  calc
    _ ≤ (n : ℝ) ^ s * ∑ k ∈ Finset.Ico (k₀ + 1) n,
          ((n - 1).choose k : ℝ) * q ^ (k * (n - 1 - k)) * (k : ℝ) * connectedProbPoly k q := by
      rw [Finset.mul_sum]; exact hterm
    _ ≤ (n : ℝ) ^ s * ((n - 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ ≤ (n : ℝ) ^ s * (n : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le n 1) (by positivity)
    _ = (n : ℝ) ^ (s + 1) := (pow_succ (n : ℝ) s).symm

private lemma tendsto_choose_pred_div_pow (k : ℕ) :
    Tendsto (fun n : ℕ ↦ ((n - 1).choose k : ℝ) / (n : ℝ) ^ k)
      atTop (𝓝 (1 / (k.factorial : ℝ))) := by
  have hprod :
      Tendsto (fun n : ℕ ↦ ∏ i ∈ Finset.range k, (((n - 1 - i : ℕ) : ℝ) / (n : ℝ)))
        atTop (𝓝 (∏ _i ∈ Finset.range k, (1 : ℝ))) := by
    refine tendsto_prod_atTop _ fun i _ ↦ ?_
    have hinv : Tendsto (fun n : ℕ ↦ ((i + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul ((i + 1 : ℕ) : ℝ)
    have h1 := tendsto_const_nhds (x := (1 : ℝ)).sub hinv
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (i + 1)] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsub : ((n - 1 - i : ℕ) : ℝ) = (n : ℝ) - ((i + 1 : ℕ) : ℝ) := by
      have hcast : ((n - 1 - i : ℕ) : ℝ) + ((i + 1 : ℕ) : ℝ) = (n : ℝ) := by
        exact_mod_cast (show n - 1 - i + (i + 1) = n by omega)
      linarith
    rw [hsub]; field_simp [hn0]
  rw [Finset.prod_const_one] at hprod
  refine (hprod.div_const (k.factorial : ℝ)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hch : (((n - 1).descFactorial k : ℕ) : ℝ) =
      (k.factorial : ℝ) * ((n - 1).choose k : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose (n - 1) k
  have hdesc : (((n - 1).descFactorial k : ℕ) : ℝ) =
      ∏ i ∈ Finset.range k, ((n - 1 - i : ℕ) : ℝ) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnp : (n : ℝ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr (by omega))
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range, ← hdesc, hch]
  field_simp [hkf, hnp]

private lemma tendsto_q_pow_mul_sub {p : ℕ → unitInterval} {α : ℝ}
    (hq : Tendsto (fun n ↦ (1 - (p n : ℝ)) ^ n) atTop (𝓝 (Real.exp (-α)))) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (1 - (p n : ℝ)) ^ (k * (n - k)))
      atTop (𝓝 ((Real.exp (-α)) ^ k)) := by
  have hden := (tendsto_q_one_of_pow_tendsto_exp hq).pow (k * k)
  rw [one_pow] at hden
  have hdiv := (hq.pow k).div hden one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop k, eventually_q_pos_of_pow_tendsto_exp hq] with n hnk hqn
  simp only [Pi.div_apply]
  rw [div_eq_iff (pow_ne_zero _ hqn.ne'), ← pow_add, ← pow_mul]
  congr 1
  rw [← mul_add, Nat.sub_add_cancel hnk, mul_comm]

private lemma tendsto_connectedProbPoly_mul_pow {p : ℕ → unitInterval} {α : ℝ}
    (hq : Tendsto (fun n ↦ (1 - (p n : ℝ)) ^ n) atTop (𝓝 (Real.exp (-α))))
    {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ ↦ connectedProbPoly k (1 - (p n : ℝ)) * (n : ℝ) ^ (k - 1))
      atTop (𝓝 (((k ^ (k - 2) : ℕ) : ℝ) * α ^ (k - 1))) := by
  have hp0 := tendsto_p_zero_of_pow_tendsto_exp hq
  have hnp := tendsto_mul_p_of_pow_tendsto_exp hq
  obtain ⟨C, hC⟩ := ((isBigO_connectedProbPoly_sub_treeCount hk).comp_tendsto hp0).bound
  have hdiff :
      Tendsto (fun n : ℕ ↦
        connectedProbPoly k (1 - (p n : ℝ)) * (n : ℝ) ^ (k - 1) -
          ((k ^ (k - 2) : ℕ) : ℝ) * ((n : ℝ) * (p n : ℝ)) ^ (k - 1))
        atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun n : ℕ ↦ C * ((n : ℝ) * (p n : ℝ)) ^ (k - 1) * (p n : ℝ))
      ?_ (by simpa using ((hnp.pow (k - 1)).const_mul C).mul hp0)
    filter_upwards [hC] with n hn
    have hp_nn : 0 ≤ (p n : ℝ) := (p n).2.1
    have hrew : connectedProbPoly k (1 - (p n : ℝ)) * (n : ℝ) ^ (k - 1) -
        ((k ^ (k - 2) : ℕ) : ℝ) * ((n : ℝ) * (p n : ℝ)) ^ (k - 1) =
      (connectedProbPoly k (1 - (p n : ℝ)) -
        ((k ^ (k - 2) : ℕ) : ℝ) * (p n : ℝ) ^ (k - 1)) * (n : ℝ) ^ (k - 1) := by
      rw [mul_pow]; ring
    rw [hrew, norm_mul, Real.norm_of_nonneg (show 0 ≤ (n : ℝ) ^ (k - 1) by positivity)]
    calc
      _ ≤ (C * ‖(p n : ℝ) ^ k‖) * (n : ℝ) ^ (k - 1) :=
        mul_le_mul_of_nonneg_right hn (by positivity)
      _ = C * ((n : ℝ) * (p n : ℝ)) ^ (k - 1) * (p n : ℝ) := by
        rw [Real.norm_of_nonneg (pow_nonneg hp_nn k), mul_pow]
        have hpow : (p n : ℝ) ^ k = (p n : ℝ) ^ (k - 1) * (p n : ℝ) := by
          conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
        rw [hpow]; ring
  simpa using hdiff.add ((hnp.pow (k - 1)).const_mul ((k ^ (k - 2) : ℕ) : ℝ))

private lemma tendsto_pow_shift_of_pow_tendsto_exp {p : ℕ → unitInterval} {α : ℝ}
    (hq : Tendsto (fun n ↦ (1 - (p n : ℝ)) ^ n) atTop (𝓝 (Real.exp (-α)))) (k : ℕ) :
    Tendsto (fun m : ℕ ↦ (1 - (p (m + k) : ℝ)) ^ m) atTop (𝓝 (Real.exp (-α))) := by
  have hden := ((tendsto_q_one_of_pow_tendsto_exp hq).comp (tendsto_add_atTop_nat k)).pow k
  rw [one_pow] at hden
  have hdiv := (hq.comp (tendsto_add_atTop_nat k)).div hden one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [(tendsto_add_atTop_nat k).eventually (eventually_q_pos_of_pow_tendsto_exp hq)]
    with m hm
  simp only [Pi.div_apply, Function.comp_apply]
  rw [pow_add, mul_div_cancel_right₀ _ (pow_ne_zero k hm.ne')]

private lemma tendsto_sub_div_pow (k s : ℕ) :
    Tendsto (fun n : ℕ ↦ (((n - k : ℕ) : ℝ) / (n : ℝ)) ^ s) atTop (𝓝 1) := by
  have hinv : Tendsto (fun n : ℕ ↦ (k : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (k : ℝ)
  have h1 : Tendsto (fun n : ℕ ↦ (((n - k : ℕ) : ℝ) / (n : ℝ))) atTop (𝓝 1) := by
    have hsub := tendsto_const_nhds (x := (1 : ℝ)).sub hinv
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop (k + 1)] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_sub (by omega : k ≤ n)]
    field_simp [hn0]
  simpa using h1.pow s

/-! ### 3. Unified Inductive Proof of Theorem 2 -/

private lemma tendsto_compSubOneFactorialMoment_div_mul_pow
    {α c : ℝ} (hc : 0 < c)
    (hsum : Tendsto (fun k₀ : ℕ ↦ ∑ k ∈ Finset.Icc 1 k₀,
      ((k ^ (k - 2) : ℕ) : ℝ) / (k.factorial : ℝ) * α ^ (k - 1) * (Real.exp (-α)) ^ k / c)
      atTop (𝓝 1))
    (s : ℕ) :
    ∀ (p : ℕ → unitInterval),
      Tendsto (fun n ↦ (1 - (p n : ℝ)) ^ n) atTop (𝓝 (Real.exp (-α))) →
      Tendsto (fun n ↦ compSubOneFactorialMoment n s (p n) / ((n : ℝ) * c) ^ s)
        atTop (𝓝 1) := by
  induction s with
  | zero =>
    intro p _
    simp only [compSubOneFactorialMoment_zero_right, pow_zero, div_one]
    exact tendsto_const_nhds
  | succ s ih =>
    intro p hq
    rw [Metric.tendsto_atTop]
    intro ε hε
    let L : ℕ → ℝ := fun k₀ ↦ ∑ k ∈ Finset.Icc 1 k₀,
      ((k ^ (k - 2) : ℕ) : ℝ) / (k.factorial : ℝ) * α ^ (k - 1) * (Real.exp (-α)) ^ k / c
    obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hsum (ε / 3) (by positivity)
    obtain ⟨K₂, hK₂⟩ := exists_nat_gt (3 / (ε * c ^ (s + 1)))
    let k₀ : ℕ := max K₁ K₂
    have hLk₀ : |L k₀ - 1| < ε / 3 := by
      have h := hK₁ k₀ (le_max_left K₁ K₂)
      rwa [Real.dist_eq] at h
    have htail_eps : 1 / (((k₀ + 1 : ℕ) : ℝ) * c ^ (s + 1)) < ε / 3 := by
      have hk₀_gt : 3 / (ε * c ^ (s + 1)) < ((k₀ + 1 : ℕ) : ℝ) :=
        hK₂.trans_le (by exact_mod_cast (le_max_right K₁ K₂).trans (Nat.le_succ k₀))
      have hprod := (div_lt_iff₀ (by positivity : 0 < ε * c ^ (s + 1))).mp hk₀_gt
      rw [div_lt_div_iff₀ (by positivity) (by positivity : (0 : ℝ) < 3)]
      linarith
    let term : ℕ → ℕ → ℝ := fun n k ↦
      ((n - 1).choose k : ℝ) * (1 - (p n : ℝ)) ^ (k * (n - k)) *
        connectedProbPoly k (1 - (p n : ℝ)) *
        compSubOneFactorialMomentPoly (n - k) s (1 - (p n : ℝ))
    have hterm_lim : ∀ k ∈ Finset.Icc 1 k₀,
        Tendsto (fun n : ℕ ↦ term n k / ((n : ℝ) * c) ^ (s + 1)) atTop
          (𝓝 (((k ^ (k - 2) : ℕ) : ℝ) / (k.factorial : ℝ) *
            α ^ (k - 1) * (Real.exp (-α)) ^ k / c)) := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hD_shift := ih (fun m ↦ p (m + k)) (tendsto_pow_shift_of_pow_tendsto_exp hq k)
      have hD_comp :
          Tendsto (fun n : ℕ ↦
            compSubOneFactorialMoment (n - k) s (p n) / (((n - k : ℕ) : ℝ) * c) ^ s)
            atTop (𝓝 1) := by
        refine (hD_shift.comp (tendsto_sub_atTop_nat k)).congr' ?_
        filter_upwards [eventually_ge_atTop k] with n hnk
        simp only [Function.comp_apply, Nat.sub_add_cancel hnk]
      have hD :
          Tendsto (fun n : ℕ ↦
            compSubOneFactorialMomentPoly (n - k) s (1 - (p n : ℝ)) / ((n : ℝ) * c) ^ s)
            atTop (𝓝 1) := by
        have hmul := hD_comp.mul (tendsto_sub_div_pow k s)
        rw [mul_one] at hmul
        refine hmul.congr' ?_
        filter_upwards [eventually_ge_atTop (k + 1)] with n hnk
        rw [compSubOneFactorialMoment_eq_compSubOneFactorialMomentPoly, mul_pow, mul_pow, div_pow]
        have hnk0 : ((n - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hnk0, hn0, hc.ne']
      have hprod := ((((tendsto_choose_pred_div_pow k).mul (tendsto_q_pow_mul_sub hq k)).mul
        (tendsto_connectedProbPoly_mul_pow hq hk1)).mul hD).div_const c
      have hlim_eq :
          1 / (k.factorial : ℝ) * (Real.exp (-α)) ^ k *
              (((k ^ (k - 2) : ℕ) : ℝ) * α ^ (k - 1)) * 1 / c =
            ((k ^ (k - 2) : ℕ) : ℝ) / (k.factorial : ℝ) *
              α ^ (k - 1) * (Real.exp (-α)) ^ k / c := by ring
      rw [hlim_eq] at hprod
      refine hprod.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hnk : (n : ℝ) ^ k = (n : ℝ) ^ (k - 1) * (n : ℝ) := by
        conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ]
      dsimp only [term]
      rw [pow_succ ((n : ℝ) * c) s, hnk]
      field_simp [hn0, hc.ne']
    have hS1 :
        Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 k₀, term n k) / ((n : ℝ) * c) ^ (s + 1))
          atTop (𝓝 (L k₀)) :=
      (tendsto_sum_atTop (Finset.Icc 1 k₀) hterm_lim).congr fun n ↦ (Finset.sum_div _ _ _).symm
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hS1 (ε / 3) (by positivity)
    refine ⟨max N₁ (k₀ + 1), fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := by omega
    have hnk₀ : k₀ + 1 ≤ n := (le_max_right N₁ (k₀ + 1)).trans hn
    have hsplit :
        compSubOneFactorialMoment n (s + 1) (p n) =
          (∑ k ∈ Finset.Icc 1 k₀, term n k) + (∑ k ∈ Finset.Ico (k₀ + 1) n, term n k) := by
      rw [compSubOneFactorialMoment_eq_compSubOneFactorialMomentPoly,
        compSubOneFactorialMomentPoly_succ_recurrence hn1 s (1 - (p n : ℝ))]
      change ∑ k ∈ Finset.range n, term n k = _
      rw [← Finset.sum_range_add_sum_Ico (f := term n) hnk₀]
      have hrange : Finset.range (k₀ + 1) = insert 0 (Finset.Icc 1 k₀) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hrange, Finset.sum_insert (by simp), show term n 0 = 0 by simp [term], zero_add]
    have hden_pos : 0 < ((n : ℝ) * c) ^ (s + 1) := by
      have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity
    have hS1_err :
        |(∑ k ∈ Finset.Icc 1 k₀, term n k) / ((n : ℝ) * c) ^ (s + 1) - L k₀| < ε / 3 := by
      simpa [Real.dist_eq] using hN₁ n ((le_max_left N₁ (k₀ + 1)).trans hn)
    have hS2_le :
        (∑ k ∈ Finset.Ico (k₀ + 1) n, term n k) / ((n : ℝ) * c) ^ (s + 1) ≤
          1 / (((k₀ + 1 : ℕ) : ℝ) * c ^ (s + 1)) := by
      calc
        _ ≤ ((n : ℝ) ^ (s + 1) / ((k₀ + 1 : ℕ) : ℝ)) / ((n : ℝ) * c) ^ (s + 1) :=
          div_le_div_of_nonneg_right (tail_sum_le hn1 k₀ s (p n)) hden_pos.le
        _ = 1 / (((k₀ + 1 : ℕ) : ℝ) * c ^ (s + 1)) := by
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hk0 : ((k₀ + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          rw [mul_pow]; field_simp [hn0, hc.ne', hk0]
    have hS2_err :
        |(∑ k ∈ Finset.Ico (k₀ + 1) n, term n k) / ((n : ℝ) * c) ^ (s + 1)| < ε / 3 := by
      rw [abs_of_nonneg (div_nonneg (tail_sum_nonneg k₀ s (p n)) hden_pos.le)]
      exact hS2_le.trans_lt htail_eps
    rw [Real.dist_eq, hsplit, add_div]
    have hdecomp :
        (∑ k ∈ Finset.Icc 1 k₀, term n k) / ((n : ℝ) * c) ^ (s + 1) +
            (∑ k ∈ Finset.Ico (k₀ + 1) n, term n k) / ((n : ℝ) * c) ^ (s + 1) - 1 =
          ((∑ k ∈ Finset.Icc 1 k₀, term n k) / ((n : ℝ) * c) ^ (s + 1) - L k₀) + (L k₀ - 1) +
            (∑ k ∈ Finset.Ico (k₀ + 1) n, term n k) / ((n : ℝ) * c) ^ (s + 1) := by ring
    rw [hdecomp]
    have h1 := abs_add_le
      (((∑ k ∈ Finset.Icc 1 k₀, term n k) / ((n : ℝ) * c) ^ (s + 1) - L k₀) + (L k₀ - 1))
      ((∑ k ∈ Finset.Ico (k₀ + 1) n, term n k) / ((n : ℝ) * c) ^ (s + 1))
    have h2 := abs_add_le
      ((∑ k ∈ Finset.Icc 1 k₀, term n k) / ((n : ℝ) * c) ^ (s + 1) - L k₀) (L k₀ - 1)
    linarith

/-! ### 4. Theorem 2 for $\alpha > 0$ and $\alpha = 0$ (`main.tex:601-646`) -/

/-- **Theorem 2 (`main.tex:601-644`)**, ratio limit form for $\alpha > 0$:
if $q_n^n = (1 - p_n)^n \to e^{-\alpha}$ with $\alpha > 0$, then for every $s \ge 0$,
$\mathsf{E}(\nu_n - 1)^{\underline{s}} / \left(\frac{n}{\alpha}
\beta(\alpha e^{-\alpha})\right)^s \to 1$. -/
theorem tendsto_compSubOneFactorialMoment_div_zone2_pos
    (p : ℕ → unitInterval) {α : ℝ} (hα : 0 < α)
    (hq : Tendsto (fun n ↦ (1 - (p n : ℝ)) ^ n) atTop (𝓝 (Real.exp (-α)))) (s : ℕ) :
    Tendsto
      (fun n ↦ compSubOneFactorialMoment n s (p n) /
        ((n : ℝ) / α * treeBeta (α * Real.exp (-α))) ^ s)
      atTop (𝓝 1) := by
  have hx_pos : 0 < α * Real.exp (-α) := mul_pos hα (Real.exp_pos (-α))
  have hx_le : α * Real.exp (-α) ≤ Real.exp (-1) := mul_exp_neg_le_exp_neg_one α
  have hx_abs : |α * Real.exp (-α)| ≤ Real.exp (-1) := by rwa [abs_of_pos hx_pos]
  have hbeta_pos : 0 < treeBeta (α * Real.exp (-α)) := treeBeta_pos hx_pos hx_le
  set c : ℝ := treeBeta (α * Real.exp (-α)) / α
  have htsum :
      Tendsto (fun k₀ : ℕ ↦ ∑ k ∈ Finset.range (k₀ + 1),
          if k = 0 then (0 : ℝ)
          else ((k ^ (k - 2) : ℕ) : ℝ) / (k.factorial : ℝ) * (α * Real.exp (-α)) ^ k)
        atTop (𝓝 (treeBeta (α * Real.exp (-α)))) := by
    rw [treeBeta_def]
    exact (summable_treeBeta hx_abs).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hsum :
      Tendsto (fun k₀ : ℕ ↦ ∑ k ∈ Finset.Icc 1 k₀,
          ((k ^ (k - 2) : ℕ) : ℝ) / (k.factorial : ℝ) * α ^ (k - 1) * (Real.exp (-α)) ^ k / c)
        atTop (𝓝 1) := by
    have hdiv := htsum.div_const (treeBeta (α * Real.exp (-α)))
    rw [div_self hbeta_pos.ne'] at hdiv
    refine hdiv.congr fun k₀ ↦ ?_
    have hrange : Finset.range (k₀ + 1) = insert 0 (Finset.Icc 1 k₀) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrange, Finset.sum_insert (by simp)]
    simp only [↓reduceIte, zero_add, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk0 : k ≠ 0 := by omega
    simp only [hk0, ↓reduceIte, mul_pow]
    have hαk : α ^ k = α ^ (k - 1) * α := by
      conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ]
    rw [hαk]
    dsimp only [c]
    have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp [hα.ne', hkf, hbeta_pos.ne']
  refine (tendsto_compSubOneFactorialMoment_div_mul_pow (div_pos hbeta_pos hα) hsum s p hq).congr
    fun n ↦ ?_
  rw [show (n : ℝ) * c = (n : ℝ) / α * treeBeta (α * Real.exp (-α)) by dsimp only [c]; ring]

/-- **Theorem 2 (`main.tex:601-644`)**, asymptotic equivalence form for
$\alpha > 0$: if $q_n^n = (1 - p_n)^n \to e^{-\alpha}$ with $\alpha > 0$, then for every
$s \ge 0$,
$\mathsf{E}(\nu_n - 1)^{\underline{s}} \sim
\left(\frac{n}{\alpha} \beta(\alpha e^{-\alpha})\right)^s$. -/
theorem isEquivalent_compSubOneFactorialMoment_zone2_pos
    (p : ℕ → unitInterval) {α : ℝ} (hα : 0 < α)
    (hq : Tendsto (fun n ↦ (1 - (p n : ℝ)) ^ n) atTop (𝓝 (Real.exp (-α)))) (s : ℕ) :
    (fun n ↦ compSubOneFactorialMoment n s (p n)) ~[atTop]
      fun n ↦ ((n : ℝ) / α * treeBeta (α * Real.exp (-α))) ^ s := by
  have hbeta_pos : 0 < treeBeta (α * Real.exp (-α)) :=
    treeBeta_pos (mul_pos hα (Real.exp_pos (-α))) (mul_exp_neg_le_exp_neg_one α)
  rw [isEquivalent_iff_tendsto_one]
  · exact tendsto_compSubOneFactorialMoment_div_zone2_pos p hα hq s
  · filter_upwards [eventually_ge_atTop 1] with n hn h0
    have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    exact False.elim ((by positivity : 0 < ((n : ℝ) / α * treeBeta (α * Real.exp (-α))) ^ s).ne' h0)

/-- **Theorem 2 (`main.tex:606, 645`)**, ratio limit form for $\alpha = 0$:
if $q_n^n = (1 - p_n)^n \to 1$, then for every $s \ge 0$,
$\mathsf{E}(\nu_n - 1)^{\underline{s}} / n^s \to 1$. -/
theorem tendsto_compSubOneFactorialMoment_div_zone2_zero
    (p : ℕ → unitInterval)
    (hq : Tendsto (fun n ↦ (1 - (p n : ℝ)) ^ n) atTop (𝓝 1)) (s : ℕ) :
    Tendsto (fun n ↦ compSubOneFactorialMoment n s (p n) / (n : ℝ) ^ s) atTop (𝓝 1) := by
  have hq0 : Tendsto (fun n ↦ (1 - (p n : ℝ)) ^ n) atTop (𝓝 (Real.exp (-(0 : ℝ)))) := by
    simpa using hq
  have hsum :
      Tendsto (fun k₀ : ℕ ↦ ∑ k ∈ Finset.Icc 1 k₀,
          ((k ^ (k - 2) : ℕ) : ℝ) / (k.factorial : ℝ) * (0 : ℝ) ^ (k - 1) *
            (Real.exp (-(0 : ℝ))) ^ k / 1)
        atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k₀ hk₀
    rw [Finset.sum_eq_single 1]
    · simp
    · intro k hk hne
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      simp [zero_pow (by omega : k - 1 ≠ 0)]
    · intro hnot
      exact False.elim (hnot (Finset.mem_Icc.mpr ⟨le_rfl, hk₀⟩))
  simpa using tendsto_compSubOneFactorialMoment_div_mul_pow one_pos hsum s p hq0

/-- **Theorem 2 (`main.tex:606, 645`)**, asymptotic equivalence form for
$\alpha = 0$: if $q_n^n = (1 - p_n)^n \to 1$, then for every $s \ge 0$,
$\mathsf{E}(\nu_n - 1)^{\underline{s}} \sim n^s$. -/
theorem isEquivalent_compSubOneFactorialMoment_zone2_zero
    (p : ℕ → unitInterval)
    (hq : Tendsto (fun n ↦ (1 - (p n : ℝ)) ^ n) atTop (𝓝 1)) (s : ℕ) :
    (fun n ↦ compSubOneFactorialMoment n s (p n)) ~[atTop] fun n ↦ (n : ℝ) ^ s := by
  rw [isEquivalent_iff_tendsto_one]
  · exact tendsto_compSubOneFactorialMoment_div_zone2_zero p hq s
  · filter_upwards [eventually_ge_atTop 1] with n hn h0
    have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    exact False.elim ((by positivity : 0 < (n : ℝ) ^ s).ne' h0)

/-! ### 5. Helper Corollaries for Section 5.3 (`main.tex:716, 723`) -/

private noncomputable def rpowInvPredUnit {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (n : ℕ) :
    unitInterval :=
  if hn : 2 ≤ n then
    ⟨1 - ε ^ (1 / ((n - 1 : ℕ) : ℝ)), by
      have : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hq_pos := Real.rpow_pos_of_pos hε0 (1 / ((n - 1 : ℕ) : ℝ))
      have hq_le := Real.rpow_le_one hε0.le hε1.le (by positivity : 0 ≤ 1 / ((n - 1 : ℕ) : ℝ))
      exact ⟨by linarith, by linarith⟩⟩
  else
    0

private lemma one_sub_rpowInvPredUnit {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {n : ℕ} (hn : 2 ≤ n) :
    1 - (rpowInvPredUnit hε0 hε1 n : ℝ) = ε ^ (1 / ((n - 1 : ℕ) : ℝ)) := by
  simp [rpowInvPredUnit, hn]

private lemma rpow_inv_pred_pow_pred {ε : ℝ} (hε0 : 0 < ε) {n : ℕ} (hn : 2 ≤ n) :
    (ε ^ (1 / ((n - 1 : ℕ) : ℝ))) ^ (n - 1) = ε := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hε0.le]
  rw [one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]

private lemma treeBeta_neg_log_mul_pos {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    0 < treeBeta ((-Real.log ε) * ε) := by
  have hα : 0 < -Real.log ε := by linarith [Real.log_neg hε0 hε1]
  have hx_le : (-Real.log ε) * ε ≤ Real.exp (-1) := by
    have h := mul_exp_neg_le_exp_neg_one (-Real.log ε)
    rwa [neg_neg, Real.exp_log hε0] at h
  exact treeBeta_pos (mul_pos hα hε0) hx_le

/-- Section 5.3 specialization (`main.tex:716`): for fixed $\varepsilon \in (0, 1)$,
$q_1(n) = \varepsilon^{1/(n-1)}$, $\alpha = -\ln \varepsilon$, and $s \ge 0$,
$\mathsf{E}_1(\nu_n - 1)^{\underline{s}} / n^s \to (\beta(\alpha \varepsilon) / \alpha)^s$. -/
theorem tendsto_compSubOneFactorialMomentPoly_rpow_inv_pred
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (s : ℕ) :
    Tendsto
      (fun n : ℕ ↦ compSubOneFactorialMomentPoly n s (ε ^ (1 / ((n - 1 : ℕ) : ℝ))) / (n : ℝ) ^ s)
      atTop (𝓝 ((treeBeta ((-Real.log ε) * ε) / (-Real.log ε)) ^ s)) := by
  set α : ℝ := -Real.log ε
  have hα : 0 < α := by dsimp only [α]; linarith [Real.log_neg hε0 hε1]
  have hexp : Real.exp (-α) = ε := by dsimp only [α]; rw [neg_neg, Real.exp_log hε0]
  have hq1_lim : Tendsto (fun n : ℕ ↦ ε ^ (1 / ((n - 1 : ℕ) : ℝ))) atTop (𝓝 1) := by
    have hnat : Tendsto (fun n : ℕ ↦ ((n - 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat 1)
    have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n - 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp hnat).congr fun n ↦ (one_div _).symm
    have hcont : Continuous (fun x : ℝ ↦ ε ^ x) :=
      continuous_const.rpow continuous_id fun _ ↦ Or.inl hε0.ne'
    have h0 : Tendsto (fun x : ℝ ↦ ε ^ x) (𝓝 0) (𝓝 1) := by
      simpa [Real.rpow_zero] using hcont.tendsto 0
    exact h0.comp hinv
  have hq : Tendsto (fun n : ℕ ↦ (1 - (rpowInvPredUnit hε0 hε1 n : ℝ)) ^ n)
      atTop (𝓝 (Real.exp (-α))) := by
    rw [hexp]
    have hmul := hq1_lim.const_mul ε
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    set x : ℝ := ε ^ (1 / ((n - 1 : ℕ) : ℝ))
    have hpow : x ^ n = x ^ (n - 1) * x := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ]
    rw [one_sub_rpowInvPredUnit hε0 hε1 hn, hpow, rpow_inv_pred_pow_pred hε0 hn]
  have hdiv := tendsto_compSubOneFactorialMoment_div_zone2_pos (rpowInvPredUnit hε0 hε1) hα hq s
  rw [hexp] at hdiv
  have hscale := hdiv.mul_const ((treeBeta (α * ε) / α) ^ s)
  rw [one_mul] at hscale
  refine hscale.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [compSubOneFactorialMoment_eq_compSubOneFactorialMomentPoly,
    one_sub_rpowInvPredUnit hε0 hε1 hn]
  have hc_ne : (treeBeta (α * ε) / α) ^ s ≠ 0 :=
    pow_ne_zero s (div_pos (treeBeta_neg_log_mul_pos hε0 hε1) hα).ne'
  have hn0 : (n : ℝ) ^ s ≠ 0 := pow_ne_zero s (Nat.cast_ne_zero.mpr (by omega))
  have hrewrite :
      ((n : ℝ) / α * treeBeta (α * ε)) ^ s = (n : ℝ) ^ s * (treeBeta (α * ε) / α) ^ s := by
    rw [← mul_pow]; congr 1; ring
  rw [hrewrite]
  field_simp [hc_ne, hn0]

/-- Section 5.3 specialization (`main.tex:723`): for fixed $\varepsilon \in (0, 1)$,
$q_1(n) = \varepsilon^{1/(n-1)}$, $\alpha = -\ln \varepsilon$, and $s \ge 0$,
$\mathsf{E}_1(\nu_{n-1} - 1)^{\underline{s}} / n^s \to (\beta(\alpha \varepsilon) / \alpha)^s$. -/
theorem tendsto_compSubOneFactorialMomentPoly_pred_rpow_inv_pred
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (s : ℕ) :
    Tendsto
      (fun n : ℕ ↦
        compSubOneFactorialMomentPoly (n - 1) s (ε ^ (1 / ((n - 1 : ℕ) : ℝ))) / (n : ℝ) ^ s)
      atTop (𝓝 ((treeBeta ((-Real.log ε) * ε) / (-Real.log ε)) ^ s)) := by
  set α : ℝ := -Real.log ε
  have hα : 0 < α := by dsimp only [α]; linarith [Real.log_neg hε0 hε1]
  have hexp : Real.exp (-α) = ε := by dsimp only [α]; rw [neg_neg, Real.exp_log hε0]
  let p₂ : ℕ → unitInterval := fun m ↦ rpowInvPredUnit hε0 hε1 (m + 1)
  have hq : Tendsto (fun m : ℕ ↦ (1 - (p₂ m : ℝ)) ^ m) atTop (𝓝 (Real.exp (-α))) := by
    rw [hexp]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    dsimp only [p₂]
    rw [one_sub_rpowInvPredUnit hε0 hε1 (by omega : 2 ≤ m + 1)]
    have h := rpow_inv_pred_pow_pred hε0 (n := m + 1) (by omega)
    simpa [Nat.add_sub_cancel] using h.symm
  have hdiv := tendsto_compSubOneFactorialMoment_div_zone2_pos p₂ hα hq s
  rw [hexp] at hdiv
  have hscale := ((hdiv.comp (tendsto_sub_atTop_nat 1)).mul (tendsto_sub_div_pow 1 s)).mul_const
    ((treeBeta (α * ε) / α) ^ s)
  rw [mul_one, one_mul] at hscale
  refine hscale.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  simp only [Function.comp_apply, p₂, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  rw [compSubOneFactorialMoment_eq_compSubOneFactorialMomentPoly,
    one_sub_rpowInvPredUnit hε0 hε1 hn]
  have hc_ne : (treeBeta (α * ε) / α) ^ s ≠ 0 :=
    pow_ne_zero s (div_pos (treeBeta_neg_log_mul_pos hε0 hε1) hα).ne'
  have hnm1 : (((n - 1 : ℕ) : ℝ)) ^ s ≠ 0 := pow_ne_zero s (Nat.cast_ne_zero.mpr (by omega))
  have hn0 : (n : ℝ) ^ s ≠ 0 := pow_ne_zero s (Nat.cast_ne_zero.mpr (by omega))
  have hrewrite :
      (((n - 1 : ℕ) : ℝ) / α * treeBeta (α * ε)) ^ s =
        (((n - 1 : ℕ) : ℝ)) ^ s * (treeBeta (α * ε) / α) ^ s := by
    rw [← mul_pow]; congr 1; ring
  rw [hrewrite, div_pow (((n - 1 : ℕ) : ℝ)) (n : ℝ) s]
  field_simp [hc_ne, hnm1, hn0]

end Papers.arxiv_1904_01263

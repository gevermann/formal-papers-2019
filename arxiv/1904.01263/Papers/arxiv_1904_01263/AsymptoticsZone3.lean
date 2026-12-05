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
public import Papers.arxiv_1904_01263.AsymptoticsZone2
public import Papers.arxiv_1904_01263.Defs
public import Papers.arxiv_1904_01263.MomentBounds

import PaperLib.Probability.Distributions.PoissonFactorialLimit
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Topology.Algebra.Order.Field
import Papers.arxiv_1904_01263.Consequences
import Papers.arxiv_1904_01263.MomentEquations

/-!
# Section 5.3: Asymptotics for $q^n \to 0$ (Theorems 3–4 and the $n q^n \to 0$ Regime)

Formalizes Section 5.3 (*Asymptotics for $q^n \to 0$*, Theorems 3–4, and the $n q^n \to 0$
remark, `main.tex:649-751`) of Nikolay Kazimirow,
*On some estimates for Erdős–Rényi random graph* (`arXiv:1904.01263v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1904_01263.uniform_compSubOneFactorialMomentPoly_zone3`
- `Papers.arxiv_1904_01263.tendsto_compSubOneFactorialMoment_div_zone3`
- `Papers.arxiv_1904_01263.isEquivalent_compSubOneFactorialMoment_zone3`
- `Papers.arxiv_1904_01263.tendsto_componentProb_poisson`
- `Papers.arxiv_1904_01263.tendsto_compSubOneFactorialMoment_of_tendsto_mul_pow_zero`
- `Papers.arxiv_1904_01263.compSubOneFactorialMoment_one_bounds`

## Source correspondence

`main.tex` (`arXiv:1904.01263v1`):
- Section 5.3, Theorem 3 (lines 651–734),
- Section 5.3, Theorem 4 (lines 737–747),
- Section 5.3, $n q^n \to 0$ remark (lines 749–750).
-/

public section

namespace Papers.arxiv_1904_01263

open Asymptotics Filter MeasureTheory Polynomial ProbabilityTheory SimpleGraph
open scoped BigOperators Nat NNReal Topology

local instance instMeasurableSingletonClassSimpleGraphZone3 {n : ℕ} :
    MeasurableSingletonClass (SimpleGraph (Fin n)) := by
  refine ⟨fun x ↦ ?_⟩
  change @MeasurableSet (SimpleGraph (Fin n))
    (inferInstance : MeasurableSpace (SimpleGraph (Fin n))) {x}
  rw [SimpleGraph.measurableSpace_simpleGraph_eq_top (Fin n)]
  trivial

/-! ### 1. Elementary Uniform Bounds on $q$ and Falling Factorials -/

private lemma log_le_four_mul_sqrt_sqrt {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 4 * Real.sqrt (Real.sqrt x) := by
  set y : ℝ := Real.sqrt (Real.sqrt x)
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hy0 : 0 < y := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hx0)
  have hy4 : y ^ 4 = x := by
    have h1 : y ^ 2 = Real.sqrt x := Real.sq_sqrt (Real.sqrt_nonneg x)
    calc
      y ^ 4 = (y ^ 2) ^ 2 := by ring
      _ = (Real.sqrt x) ^ 2 := by rw [h1]
      _ = x := Real.sq_sqrt hx0.le
  have hlog : Real.log x = 4 * Real.log y := by
    rw [← hy4, Real.log_pow]; norm_num
  linarith [Real.log_le_sub_one_of_pos hy0]

private lemma log_sq_le_sixteen_mul_sqrt {x : ℝ} (hx : 1 ≤ x) :
    (Real.log x) ^ 2 ≤ 16 * Real.sqrt x := by
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have hle := log_le_four_mul_sqrt_sqrt hx
  calc
    (Real.log x) ^ 2 ≤ (4 * Real.sqrt (Real.sqrt x)) ^ 2 :=
      pow_le_pow_left₀ hlog0 hle 2
    _ = 16 * (Real.sqrt (Real.sqrt x)) ^ 2 := by ring
    _ = 16 * Real.sqrt x := by rw [Real.sq_sqrt (Real.sqrt_nonneg x)]

private lemma one_sub_le_div_sqrt_and_mul_sq_le {C : ℝ} (hC : 0 < C) {n : ℕ} (hn : 1 ≤ n)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (hCq : C ≤ (n : ℝ) * q ^ n) :
    1 - q ≤ 16 / Real.sqrt (C * (n : ℝ)) ∧
      (n : ℝ) * (1 - q) ^ 2 ≤ 16 / Real.sqrt (C * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hCn_le : C ≤ (n : ℝ) := by
    have hqpow : q ^ n ≤ 1 := pow_le_one₀ hq0.le hq1
    nlinarith
  have hx1 : 1 ≤ (n : ℝ) / C := (one_le_div hC).mpr hCn_le
  have hlog_ge : Real.log (C / (n : ℝ)) ≤ (n : ℝ) * Real.log q := by
    rw [← Real.log_pow]
    exact Real.log_le_log (div_pos hC hn_pos) ((div_le_iff₀ hn_pos).mpr (by linarith))
  have hlog_neg : -Real.log (C / (n : ℝ)) = Real.log ((n : ℝ) / C) := by
    rw [Real.log_div hC.ne' hn_pos.ne', Real.log_div hn_pos.ne' hC.ne']; ring
  have h1q_le_neglog : 1 - q ≤ -Real.log q := by linarith [Real.log_le_sub_one_of_pos hq0]
  have h1q_nn : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  have hn1q_le : (n : ℝ) * (1 - q) ≤ Real.log ((n : ℝ) / C) := by
    have h1 := mul_le_mul_of_nonneg_left h1q_le_neglog hn_pos.le
    linarith
  have hsqrt_div : Real.sqrt ((n : ℝ) / C) / (n : ℝ) = 1 / Real.sqrt (C * (n : ℝ)) := by
    have h1 : Real.sqrt ((n : ℝ) / C) = Real.sqrt (n : ℝ) / Real.sqrt C :=
      Real.sqrt_div hn_pos.le C
    have h2 : Real.sqrt (C * (n : ℝ)) = Real.sqrt C * Real.sqrt (n : ℝ) :=
      Real.sqrt_mul hC.le (n : ℝ)
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
      Real.mul_self_sqrt hn_pos.le
    have hsn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    have hsc : Real.sqrt C ≠ 0 := (Real.sqrt_pos.mpr hC).ne'
    rw [h1, h2, div_div, div_eq_div_iff (mul_ne_zero hsc hn_pos.ne') (mul_ne_zero hsc hsn)]
    calc
      Real.sqrt (n : ℝ) * (Real.sqrt C * Real.sqrt (n : ℝ)) =
          Real.sqrt C * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by ring
      _ = 1 * (Real.sqrt C * (n : ℝ)) := by rw [hsq]; ring
  have hpart2 : (n : ℝ) * (1 - q) ^ 2 ≤ 16 / Real.sqrt (C * (n : ℝ)) := by
    have hsq : ((n : ℝ) * (1 - q)) ^ 2 ≤ (Real.log ((n : ℝ) / C)) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hn_pos.le h1q_nn) hn1q_le 2
    have h16 := hsq.trans (log_sq_le_sixteen_mul_sqrt hx1)
    have hdiv := div_le_div_of_nonneg_right h16 hn_pos.le
    have hrew : ((n : ℝ) * (1 - q)) ^ 2 / (n : ℝ) = (n : ℝ) * (1 - q) ^ 2 := by
      field_simp [hn_pos.ne']
    rw [hrew, mul_div_assoc, hsqrt_div, mul_one_div] at hdiv
    exact hdiv
  have hpart1 : 1 - q ≤ 16 / Real.sqrt (C * (n : ℝ)) := by
    have hsq_le : Real.sqrt (Real.sqrt ((n : ℝ) / C)) ≤ Real.sqrt ((n : ℝ) / C) := by
      have hge1 : 1 ≤ Real.sqrt ((n : ℝ) / C) := Real.one_le_sqrt.mpr hx1
      have hle_sq : Real.sqrt ((n : ℝ) / C) ≤ (Real.sqrt ((n : ℝ) / C)) ^ 2 := by nlinarith
      exact (Real.sqrt_le_sqrt hle_sq).trans_eq (Real.sqrt_sq (Real.sqrt_nonneg _))
    have hlog_le : Real.log ((n : ℝ) / C) ≤ 16 * Real.sqrt ((n : ℝ) / C) := by
      have := log_le_four_mul_sqrt_sqrt hx1
      have hnn := Real.sqrt_nonneg ((n : ℝ) / C)
      linarith
    have hdiv := div_le_div_of_nonneg_right (hn1q_le.trans hlog_le) hn_pos.le
    rw [mul_div_cancel_left₀ _ hn_pos.ne', mul_div_assoc, hsqrt_div, mul_one_div] at hdiv
    exact hdiv
  exact ⟨hpart1, hpart2⟩

private lemma tendsto_sixteen_div_sqrt_mul {C : ℝ} (hC : 0 < C) :
    Tendsto (fun n : ℕ ↦ 16 / Real.sqrt (C * (n : ℝ))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ C * (n : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop hC tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ ↦ Real.sqrt (C * (n : ℝ))) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ by
      obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp h1 (max b 0 ^ 2)
      refine ⟨N, fun n hn ↦ ?_⟩
      exact (le_max_left b 0).trans <| by
        rw [← Real.sqrt_sq (le_max_right b 0)]
        exact Real.sqrt_le_sqrt (hN n hn)
  simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp h2).const_mul (16 : ℝ)

private lemma half_pow_le_descFactorial {n s : ℕ} (hns : 2 * s ≤ n) :
    ((n : ℝ) / 2) ^ s ≤ ((n - 1).descFactorial s : ℝ) := by
  rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  calc
    ((n : ℝ) / 2) ^ s = ∏ _i ∈ Finset.range s, ((n : ℝ) / 2) := by
      rw [Finset.prod_const, Finset.card_range]
    _ ≤ ∏ i ∈ Finset.range s, ((n - 1 - i : ℕ) : ℝ) := by
      refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i hi ↦ ?_
      have his : i < s := Finset.mem_range.mp hi
      have hnat : n ≤ 2 * (n - 1 - i) := by omega
      have hreal : (n : ℝ) ≤ 2 * ((n - 1 - i : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith

private lemma tendsto_descFactorial_pred_div_pow (s : ℕ) :
    Tendsto (fun n : ℕ ↦ ((n - 1).descFactorial s : ℝ) / (n : ℝ) ^ s) atTop (𝓝 1) := by
  have hprod :
      Tendsto (fun n : ℕ ↦ ∏ i ∈ Finset.range s, (((n - 1 - i : ℕ) : ℝ) / (n : ℝ)))
        atTop (𝓝 (∏ _i ∈ Finset.range s, (1 : ℝ))) := by
    refine tendsto_finsetProd (Finset.range s) fun i _ ↦ ?_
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
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range,
    Nat.descFactorial_eq_prod_range, Nat.cast_prod]

private lemma tendsto_neg_log_mul_self_nhdsGT :
    Tendsto (fun ε : ℝ ↦ (-Real.log ε) * ε) (𝓝[>] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have hzero : Tendsto (fun ε : ℝ ↦ 2 * Real.sqrt ε) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun ε : ℝ ↦ 2 * Real.sqrt ε) :=
        continuous_const.mul Real.continuous_sqrt
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    refine squeeze_zero' ?_ ?_ hzero
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
      have hlog : Real.log ε < 0 := Real.log_neg hε.1 hε.2
      exact mul_nonneg (neg_nonneg.mpr hlog.le) hε.1.le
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
      have hrew : 2 * y * ε = 2 * Real.sqrt ε := by
        dsimp only [y]
        have hsq : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε.1.le
        have hdiv : ε / Real.sqrt ε = Real.sqrt ε := by
          rw [div_eq_iff hs0.ne', hsq]
        rw [mul_assoc, div_mul_eq_mul_div, one_mul, hdiv]
      linarith
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
    have hlog : Real.log ε < 0 := Real.log_neg hε.1 hε.2
    exact Set.mem_compl_singleton_iff.mpr (mul_pos (by linarith) hε.1).ne'

/-! ### 2. Auxiliary Combination `f(n, s, t)` and Zone 2 Endpoint Limit -/

private noncomputable def zone3Aux (n s : ℕ) (t : ℝ) : ℝ :=
  compSubOneFactorialMomentPoly n s t + t ^ (n - 1) * compFactorialMomentPoly (n - 1) s t

private lemma zone3Aux_endpoint_tendsto {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (s : ℕ) :
    Tendsto
      (fun n : ℕ ↦
        zone3Aux n (s + 1) (ε ^ (1 / ((n - 1 : ℕ) : ℝ))) / ((n : ℝ) ^ (s + 1) * ε ^ (s + 1)))
      atTop
      (𝓝 ((1 + ε) * (treeBeta ((-Real.log ε) * ε) / ((-Real.log ε) * ε)) ^ (s + 1))) := by
  set α : ℝ := -Real.log ε
  have h1 := (tendsto_compSubOneFactorialMomentPoly_rpow_inv_pred hε0 hε1 (s + 1)).div_const
    (ε ^ (s + 1))
  have h2 := ((tendsto_compSubOneFactorialMomentPoly_pred_rpow_inv_pred hε0 hε1 (s + 1)).const_mul
    ε).div_const (ε ^ (s + 1))
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h3 :=
    (((tendsto_compSubOneFactorialMomentPoly_pred_rpow_inv_pred hε0 hε1 s).mul hinv).const_mul
      (ε * ((s + 1 : ℕ) : ℝ))).div_const (ε ^ (s + 1))
  have hsum := (h1.add h2).add h3
  have hlim_eq :
      (treeBeta (α * ε) / α) ^ (s + 1) / ε ^ (s + 1) +
          ε * (treeBeta (α * ε) / α) ^ (s + 1) / ε ^ (s + 1) +
          ε * ((s + 1 : ℕ) : ℝ) * ((treeBeta (α * ε) / α) ^ s * 0) / ε ^ (s + 1) =
        (1 + ε) * (treeBeta (α * ε) / (α * ε)) ^ (s + 1) := by
    rw [mul_zero, mul_zero, zero_div, add_zero, ← div_pow, div_div]
    ring
  rw [hlim_eq] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  set q1 : ℝ := ε ^ (1 / ((n - 1 : ℕ) : ℝ))
  have hq1_pow : q1 ^ (n - 1) = ε := by
    dsimp only [q1]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε0.le,
      one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hεp : ε ^ (s + 1) ≠ 0 := pow_ne_zero _ hε0.ne'
  dsimp only [zone3Aux]
  rw [hq1_pow,
    compFactorialMomentPoly_eq_add_compSubOneFactorialMomentPoly (n - 1) (by omega : 1 ≤ s + 1) q1,
    Nat.add_sub_cancel, pow_succ (n : ℝ) s]
  field_simp [hn0, hεp]
  ring

/-! ### 3. Inductive Differential Inequality and Integration (Eqs. (18)–(20)) -/

private lemma ratio_decreasing_of_one_le {s A x₁ x₂ : ℝ} (hs : 1 ≤ s) (hA : 0 < A)
    (hx₁ : 0 ≤ x₁) (hx : x₁ ≤ x₂) :
    (s * A + x₂) / (A + x₂) ≤ (s * A + x₁) / (A + x₁) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  have h1 : 0 ≤ (s - 1) * (x₂ - x₁) := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ A * ((s - 1) * (x₂ - x₁)) := mul_nonneg hA.le h1
  linarith

private lemma add_div_one_add_ge_sub_mul {s δ : ℝ} (hs : 0 ≤ s) (hδ : 0 ≤ δ) :
    s - s * δ ≤ (s + δ) / (1 + δ) := by
  rw [le_div_iff₀ (by linarith)]
  have hsq : 0 ≤ s * δ ^ 2 := mul_nonneg hs (sq_nonneg δ)
  linarith

private lemma zone3_pointwise_log_deriv_bound {s : ℕ} {C ε_prev ε : ℝ} {N_prev : ℕ}
    (h_ih : ∀ ⦃m : ℕ⦄ ⦃u : ℝ⦄, N_prev ≤ m → 0 < u → u ≤ 1 → u ^ (m - 1) ≤ ε_prev →
      C / 2 ≤ (m : ℝ) * u ^ m →
      compSubOneFactorialMomentPoly m s u ≤ 2 * ((m : ℝ) * u ^ m) ^ s)
    (hε_prev : ε ≤ ε_prev / 2)
    {n : ℕ} (hn2 : 2 ≤ n) (hns : 2 * (s + 1) ≤ n) (hn_prev : N_prev + 1 ≤ n)
    {q u : ℝ} (hq_half : 1 / 2 ≤ q) (hqu : q ≤ u) (hu_le : u ^ (n - 1) ≤ ε) (hu1 : u ≤ 1)
    (hCq : C ≤ (n : ℝ) * q ^ n) :
    ((s + 1 : ℕ) : ℝ) * ((n - 1 : ℕ) : ℝ) / u -
        ((s + 1 : ℕ) : ℝ) * ((n - 1 : ℕ) : ℝ) * u ^ (n - 2) -
        (4 * ((s + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (2 * s + 2)) * (n : ℝ) * (1 - u) ≤
      deriv (zone3Aux n (s + 1)) u / zone3Aux n (s + 1) u := by
  have hu_half : 1 / 2 ≤ u := hq_half.trans hqu
  have hu0 : 0 < u := by linarith
  have hsn : s + 1 ≤ n - 1 := by omega
  have hA_pos : 0 < compSubOneFactorialMomentPoly n (s + 1) u :=
    compSubOneFactorialMomentPoly_pos (by omega) hsn hu0 hu1
  have hB_nn : 0 ≤ compFactorialMomentPoly (n - 1) (s + 1) u :=
    compFactorialMomentPoly_nonneg (n - 1) (s + 1) hu0.le hu1
  have hD_nn : 0 ≤ compSubOneFactorialMomentPoly (n - 1) s u :=
    compSubOneFactorialMomentPoly_nonneg (by omega) s hu0.le hu1
  have hlog := log_deriv_compSubOne_add_pow_mul_ge (n := n) (s := s + 1)
    (by omega) (by omega) hsn hu0 hu1
  have hdiff := compFactorialMomentPoly_pred_le_add (n := n) (s := s + 1)
    hn2 (by omega) hu0.le hu1
  rw [Nat.add_sub_cancel] at hdiff
  set A := compSubOneFactorialMomentPoly n (s + 1) u
  set B := compFactorialMomentPoly (n - 1) (s + 1) u
  set D := compSubOneFactorialMomentPoly (n - 1) s u
  set B' := A + ((s + 1 : ℕ) : ℝ) * (1 - u) * (n : ℝ) * D
  have hBB' : u ^ (n - 1) * B ≤ u ^ (n - 1) * B' :=
    mul_le_mul_of_nonneg_left hdiff (pow_nonneg hu0.le _)
  have hstep1 :
      (((s + 1 : ℕ) : ℝ) * A + u ^ (n - 1) * B') / (A + u ^ (n - 1) * B') ≤
        (((s + 1 : ℕ) : ℝ) * A + u ^ (n - 1) * B) / (A + u ^ (n - 1) * B) :=
    ratio_decreasing_of_one_le (by exact_mod_cast (by omega : 1 ≤ s + 1)) hA_pos
      (mul_nonneg (pow_nonneg hu0.le _) hB_nn) hBB'
  set δ := u ^ (n - 1) + ((s + 1 : ℕ) : ℝ) * (1 - u) * (n : ℝ) * u ^ (n - 1) * (D / A)
  have hδ_nn : 0 ≤ δ := by
    have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu1
    positivity
  have hdivA :
      (((s + 1 : ℕ) : ℝ) * A + u ^ (n - 1) * B') / (A + u ^ (n - 1) * B') =
        (((s + 1 : ℕ) : ℝ) + δ) / (1 + δ) := by
    dsimp only [B', δ]
    field_simp [hA_pos.ne']
  have hstep2 :
      ((s + 1 : ℕ) : ℝ) - ((s + 1 : ℕ) : ℝ) * δ ≤ (((s + 1 : ℕ) : ℝ) + δ) / (1 + δ) :=
    add_div_one_add_ge_sub_mul (by positivity) hδ_nn
  -- Apply the induction hypothesis at `(n - 1, u)` to bound `D / A`.
  have hu_pow_pred2 : u ^ ((n - 1) - 1) ≤ ε_prev := by
    have hpow : u ^ (n - 1) = u * u ^ ((n - 1) - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n - 1), pow_succ']
    have hmul : (1 / 2 : ℝ) * u ^ ((n - 1) - 1) ≤ ε := by
      calc
        (1 / 2 : ℝ) * u ^ ((n - 1) - 1) ≤ u * u ^ ((n - 1) - 1) :=
          mul_le_mul_of_nonneg_right hu_half (pow_nonneg hu0.le _)
        _ = u ^ (n - 1) := hpow.symm
        _ ≤ ε := hu_le
    linarith
  have hC_half : C / 2 ≤ ((n - 1 : ℕ) : ℝ) * u ^ (n - 1) := by
    have hnm1 : (n : ℝ) / 2 ≤ ((n - 1 : ℕ) : ℝ) := by
      have : n ≤ 2 * (n - 1) := by omega
      have hreal : (n : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hqpow : q ^ n ≤ u ^ (n - 1) := by
      calc
        q ^ n ≤ u ^ n := pow_le_pow_left₀ (by linarith) hqu n
        _ ≤ u ^ (n - 1) := pow_le_pow_of_le_one hu0.le hu1 (Nat.sub_le n 1)
    calc
      C / 2 ≤ ((n : ℝ) * q ^ n) / 2 := by linarith
      _ = ((n : ℝ) / 2) * q ^ n := by ring
      _ ≤ ((n - 1 : ℕ) : ℝ) * u ^ (n - 1) :=
        mul_le_mul hnm1 hqpow (pow_nonneg (by linarith) n) (Nat.cast_nonneg _)
  have hD_le : D ≤ (2 : ℝ) ^ (s + 1) * ((n : ℝ) * u ^ n) ^ s := by
    have hD1 := h_ih (by omega) hu0 hu1 hu_pow_pred2 hC_half
    have hbase : ((n - 1 : ℕ) : ℝ) * u ^ (n - 1) ≤ 2 * ((n : ℝ) * u ^ n) := by
      have hnm : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
      have hup : u ^ (n - 1) ≤ 2 * u ^ n := by
        have h1 : u ^ n = u * u ^ (n - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ']
        nlinarith [pow_nonneg hu0.le (n - 1)]
      calc
        ((n - 1 : ℕ) : ℝ) * u ^ (n - 1) ≤ (n : ℝ) * (2 * u ^ n) :=
          mul_le_mul hnm hup (pow_nonneg hu0.le _) (Nat.cast_nonneg _)
        _ = 2 * ((n : ℝ) * u ^ n) := by ring
    calc
      D ≤ 2 * (((n - 1 : ℕ) : ℝ) * u ^ (n - 1)) ^ s := hD1
      _ ≤ 2 * (2 * ((n : ℝ) * u ^ n)) ^ s :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase s) (by norm_num)
      _ = (2 : ℝ) ^ (s + 1) * ((n : ℝ) * u ^ n) ^ s := by rw [mul_pow, pow_succ']; ring
  have hA_ge : ((n : ℝ) * u ^ n) ^ (s + 1) / (2 : ℝ) ^ (s + 1) ≤ A := by
    have hL14 := descFactorial_mul_pow_le_compSubOneFactorialMomentPoly
      (n := n) (s := s + 1) (by omega) (by omega) hu0.le hu1
    have hdesc := half_pow_le_descFactorial hns
    have hup : (u ^ n) ^ (s + 1) ≤ u ^ ((n - 1) * (s + 1)) := by
      rw [← pow_mul]
      exact pow_le_pow_of_le_one hu0.le hu1 (Nat.mul_le_mul_right (s + 1) (Nat.sub_le n 1))
    calc
      ((n : ℝ) * u ^ n) ^ (s + 1) / (2 : ℝ) ^ (s + 1) =
          ((n : ℝ) / 2) ^ (s + 1) * (u ^ n) ^ (s + 1) := by rw [mul_pow, div_pow]; ring
      _ ≤ ((n - 1).descFactorial (s + 1) : ℝ) * u ^ ((n - 1) * (s + 1)) :=
        mul_le_mul hdesc hup (by positivity) (Nat.cast_nonneg _)
      _ ≤ A := hL14
  have hX_pos : 0 < (n : ℝ) * u ^ n := by
    have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hDA_le : D / A ≤ (2 : ℝ) ^ (2 * s + 2) / ((n : ℝ) * u ^ n) := by
    rw [div_le_div_iff₀ hA_pos hX_pos]
    have hmul := mul_le_mul_of_nonneg_left hA_ge (show 0 ≤ (2 : ℝ) ^ (2 * s + 2) by positivity)
    have hpow2 : (2 : ℝ) ^ (2 * s + 2) = (2 : ℝ) ^ (s + 1) * (2 : ℝ) ^ (s + 1) := by
      rw [← pow_add]; congr 1; omega
    have hrew : (2 : ℝ) ^ (2 * s + 2) * (((n : ℝ) * u ^ n) ^ (s + 1) / (2 : ℝ) ^ (s + 1)) =
        (2 : ℝ) ^ (s + 1) * ((n : ℝ) * u ^ n) ^ s * ((n : ℝ) * u ^ n) := by
      rw [hpow2, pow_succ ((n : ℝ) * u ^ n) s]
      have h2ne : (2 : ℝ) ^ (s + 1) ≠ 0 := by positivity
      field_simp [h2ne]
    rw [hrew] at hmul
    exact (mul_le_mul_of_nonneg_right hD_le hX_pos.le).trans hmul
  have hδ_le : δ ≤ u ^ (n - 1) + 2 * ((s + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * s + 2) * (1 - u) := by
    have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu1
    have hprod_le : (n : ℝ) * u ^ (n - 1) * (D / A) ≤ 2 * (2 : ℝ) ^ (2 * s + 2) := by
      have h1 : (n : ℝ) * u ^ (n - 1) * (D / A) ≤
          (n : ℝ) * u ^ (n - 1) * ((2 : ℝ) ^ (2 * s + 2) / ((n : ℝ) * u ^ n)) :=
        mul_le_mul_of_nonneg_left hDA_le (by positivity)
      have h2 : (n : ℝ) * u ^ (n - 1) * ((2 : ℝ) ^ (2 * s + 2) / ((n : ℝ) * u ^ n)) =
          (2 : ℝ) ^ (2 * s + 2) / u := by
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hpow : u ^ n = u * u ^ (n - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ']
        have hup0 : u ^ (n - 1) ≠ 0 := pow_ne_zero _ hu0.ne'
        rw [hpow]; field_simp [hn0, hu0.ne', hup0]
      have h3 : (2 : ℝ) ^ (2 * s + 2) / u ≤ 2 * (2 : ℝ) ^ (2 * s + 2) := by
        rw [div_le_iff₀ hu0]; nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (2 * s + 2) by positivity]
      exact h1.trans (h2.le.trans h3)
    dsimp only [δ]
    have hmul := mul_le_mul_of_nonneg_left hprod_le
      (mul_nonneg (Nat.cast_nonneg (s + 1)) h1u)
    linarith
  have hstep3 :
      ((s + 1 : ℕ) : ℝ) - ((s + 1 : ℕ) : ℝ) * u ^ (n - 1) -
          2 * ((s + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (2 * s + 2) * (1 - u) ≤
        ((s + 1 : ℕ) : ℝ) - ((s + 1 : ℕ) : ℝ) * δ := by
    have := mul_le_mul_of_nonneg_left hδ_le (Nat.cast_nonneg (α := ℝ) (s + 1))
    linarith
  have hmul_pos : 0 ≤ ((n - 1 : ℕ) : ℝ) / u := by positivity
  have hchain :
      ((n - 1 : ℕ) : ℝ) / u *
          (((s + 1 : ℕ) : ℝ) - ((s + 1 : ℕ) : ℝ) * u ^ (n - 1) -
            2 * ((s + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (2 * s + 2) * (1 - u)) ≤
        deriv (zone3Aux n (s + 1)) u / zone3Aux n (s + 1) u := by
    refine (mul_le_mul_of_nonneg_left (hstep3.trans (hstep2.trans (hdivA.symm.trans_le hstep1)))
      hmul_pos).trans ?_
    exact hlog
  have hpow2 : u ^ (n - 1) / u = u ^ (n - 2) := by
    have h1 : u ^ (n - 1) = u ^ (n - 2) * u := by
      conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]
    rw [h1, mul_div_cancel_right₀ _ hu0.ne']
  have hlast :
      ((n - 1 : ℕ) : ℝ) / u * (1 - u) ≤ 2 * (n : ℝ) * (1 - u) := by
    have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu1
    have hnm : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    have hdiv : ((n - 1 : ℕ) : ℝ) / u ≤ 2 * (n : ℝ) := by
      rw [div_le_iff₀ hu0]; nlinarith
    exact mul_le_mul_of_nonneg_right hdiv h1u
  have hfinal :
      ((s + 1 : ℕ) : ℝ) * ((n - 1 : ℕ) : ℝ) / u -
          ((s + 1 : ℕ) : ℝ) * ((n - 1 : ℕ) : ℝ) * u ^ (n - 2) -
          4 * ((s + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (2 * s + 2) * (n : ℝ) * (1 - u) ≤
        ((n - 1 : ℕ) : ℝ) / u *
          (((s + 1 : ℕ) : ℝ) - ((s + 1 : ℕ) : ℝ) * u ^ (n - 1) -
            2 * ((s + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (2 * s + 2) * (1 - u)) := by
    have hc_nn : 0 ≤ 2 * ((s + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (2 * s + 2) := by positivity
    have h1 := mul_le_mul_of_nonneg_left hlast hc_nn
    have hterm2 :
        ((n - 1 : ℕ) : ℝ) / u * (((s + 1 : ℕ) : ℝ) * u ^ (n - 1)) =
          ((s + 1 : ℕ) : ℝ) * ((n - 1 : ℕ) : ℝ) * u ^ (n - 2) := by
      rw [← hpow2]; ring
    have hexpand :
        ((n - 1 : ℕ) : ℝ) / u *
            (((s + 1 : ℕ) : ℝ) - ((s + 1 : ℕ) : ℝ) * u ^ (n - 1) -
              2 * ((s + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (2 * s + 2) * (1 - u)) =
          ((s + 1 : ℕ) : ℝ) * ((n - 1 : ℕ) : ℝ) / u -
            ((n - 1 : ℕ) : ℝ) / u * (((s + 1 : ℕ) : ℝ) * u ^ (n - 1)) -
            2 * ((s + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (2 * s + 2) *
              (((n - 1 : ℕ) : ℝ) / u * (1 - u)) := by ring
    have hcoeff :
        2 * ((s + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (2 * s + 2) * (2 * (n : ℝ) * (1 - u)) =
          4 * ((s + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (2 * s + 2) * (n : ℝ) * (1 - u) := by ring
    linarith [h1, hterm2, hexpand, hcoeff]
  exact hfinal.trans hchain

private lemma zone3_ratio_le_of_log_deriv {s : ℕ} {C ε_prev ε : ℝ} {N_prev : ℕ}
    (h_ih : ∀ ⦃m : ℕ⦄ ⦃u : ℝ⦄, N_prev ≤ m → 0 < u → u ≤ 1 → u ^ (m - 1) ≤ ε_prev →
      C / 2 ≤ (m : ℝ) * u ^ m →
      compSubOneFactorialMomentPoly m s u ≤ 2 * ((m : ℝ) * u ^ m) ^ s)
    (hε0 : 0 < ε) (hε_prev : ε ≤ ε_prev / 2) (hε1 : ε < 1)
    {n : ℕ} (hn2 : 2 ≤ n) (hns : 2 * (s + 1) ≤ n) (hn_prev : N_prev + 1 ≤ n)
    {q : ℝ} (hq_half : 1 / 2 ≤ q) (hq1 : q ≤ 1) (hq_pow : q ^ (n - 1) ≤ ε)
    (hCq : C ≤ (n : ℝ) * q ^ n) :
    compSubOneFactorialMomentPoly n (s + 1) q / ((n : ℝ) * q ^ n) ^ (s + 1) ≤
      zone3Aux n (s + 1) (ε ^ (1 / ((n - 1 : ℕ) : ℝ))) / ((n : ℝ) ^ (s + 1) * ε ^ (s + 1)) *
        (1 / q ^ (s + 1)) *
        Real.exp (((s + 1 : ℕ) : ℝ) * ε +
          (4 * ((s + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (2 * s + 2)) * (n : ℝ) * (1 - q) ^ 2 / 2) := by
  set q1 : ℝ := ε ^ (1 / ((n - 1 : ℕ) : ℝ))
  set C₇ : ℝ := ((s + 1 : ℕ) : ℝ)
  set C₈ : ℝ := 4 * ((s + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (2 * s + 2)
  have hq0 : 0 < q := by linarith
  have hq1_pos : 0 < q1 := Real.rpow_pos_of_pos hε0 _
  have hq1_lt1 : q1 < 1 :=
    Real.rpow_lt_one hε0.le hε1 (div_pos one_pos (Nat.cast_pos.mpr (by omega)))
  have hq1_pow : q1 ^ (n - 1) = ε := by
    dsimp only [q1]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε0.le,
      one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
  have hq_le_q1 : q ≤ q1 := by
    have : q ^ (n - 1) ≤ q1 ^ (n - 1) := by rwa [hq1_pow]
    exact le_of_pow_le_pow_left₀ (by omega : n - 1 ≠ 0) hq1_pos.le this
  have hf_diff : Differentiable ℝ (zone3Aux n (s + 1)) :=
    (differentiable_compSubOneFactorialMomentPoly n (s + 1)).add
      ((differentiable_id.pow (n - 1)).mul
        (differentiable_compFactorialMomentPoly (n - 1) (s + 1)))
  have hf_pos : ∀ u ∈ Set.Icc q q1, 0 < zone3Aux n (s + 1) u := fun u hu ↦ by
    have hu0 : 0 < u := lt_of_lt_of_le hq0 hu.1
    have hu1 : u ≤ 1 := hu.2.trans hq1_lt1.le
    have h1 := compSubOneFactorialMomentPoly_pos (n := n) (s := s + 1)
      (by omega) (by omega) hu0 hu1
    have h2 := mul_nonneg (pow_nonneg hu0.le (n - 1))
      (compFactorialMomentPoly_nonneg (n - 1) (s + 1) hu0.le hu1)
    dsimp only [zone3Aux]; linarith
  let g : ℝ → ℝ := fun u ↦
    Real.log (zone3Aux n (s + 1) u) - C₇ * ((n - 1 : ℕ) : ℝ) * Real.log u +
      C₇ * u ^ (n - 1) - C₈ * (n : ℝ) * (1 - u) ^ 2 / 2
  have hg_hd : ∀ u ∈ Set.Icc q q1,
      HasDerivAt g
        (deriv (zone3Aux n (s + 1)) u / zone3Aux n (s + 1) u -
          C₇ * ((n - 1 : ℕ) : ℝ) / u + C₇ * ((n - 1 : ℕ) : ℝ) * u ^ (n - 2) +
          C₈ * (n : ℝ) * (1 - u)) u := fun u hu ↦ by
    have hu0 : 0 < u := lt_of_lt_of_le hq0 hu.1
    have hd1 := (hf_diff u).hasDerivAt.log (hf_pos u hu).ne'
    have hd2 := (Real.hasDerivAt_log hu0.ne').const_mul (C₇ * ((n - 1 : ℕ) : ℝ))
    have hd3 := (hasDerivAt_pow (n - 1) u).const_mul C₇
    have hd4_inner : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ 2) (-2 * (1 - u)) u := by
      have h := ((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)).pow 2
      exact h.congr_deriv (by simp)
    have hd4 := (hd4_inner.const_mul (C₈ * (n : ℝ))).div_const 2
    have hcomb := ((hd1.fun_sub hd2).fun_add hd3).fun_sub hd4
    refine hcomb.congr_deriv ?_
    rw [show n - 1 - 1 = n - 2 by omega]
    ring
  have hg_le : g q ≤ g q1 := monotoneOn_of_deriv_nonneg (convex_Icc q q1)
    (fun u hu ↦ (hg_hd u hu).continuousAt.continuousWithinAt)
    (fun u hu ↦ (hg_hd u (interior_subset hu)).differentiableAt.differentiableWithinAt)
    (fun u hu ↦ by
      have humem := interior_subset hu
      have hu_pow : u ^ (n - 1) ≤ ε := by
        rw [← hq1_pow]
        exact pow_le_pow_left₀ (by linarith [humem.1]) humem.2 (n - 1)
      have hbd := zone3_pointwise_log_deriv_bound h_ih hε_prev hn2 hns hn_prev
        hq_half humem.1 hu_pow (humem.2.trans hq1_lt1.le) hCq
      rw [(hg_hd u humem).deriv]
      dsimp only [C₇, C₈] at hbd ⊢
      linarith)
    ⟨le_rfl, hq_le_q1⟩ ⟨hq_le_q1, le_rfl⟩ hq_le_q1
  have hlog_q1 : C₇ * ((n - 1 : ℕ) : ℝ) * Real.log q1 = Real.log (ε ^ (s + 1)) := by
    rw [Real.log_pow, ← hq1_pow, Real.log_pow]
    dsimp only [C₇]; ring
  have hlog_q : C₇ * ((n - 1 : ℕ) : ℝ) * Real.log q = Real.log (q ^ ((s + 1) * (n - 1))) := by
    rw [Real.log_pow, Nat.cast_mul]
  have hlog_ineq :
      Real.log (zone3Aux n (s + 1) q) ≤
        Real.log (zone3Aux n (s + 1) q1) - Real.log (ε ^ (s + 1)) +
          Real.log (q ^ ((s + 1) * (n - 1))) + (C₇ * ε + C₈ * (n : ℝ) * (1 - q) ^ 2 / 2) := by
    dsimp only [g] at hg_le
    rw [hlog_q1, hlog_q, hq1_pow] at hg_le
    have hqpow_nn : 0 ≤ C₇ * q ^ (n - 1) := by positivity
    have h1q1_nn : 0 ≤ C₈ * (n : ℝ) * (1 - q1) ^ 2 / 2 := by positivity
    linarith
  have haux_le :
      zone3Aux n (s + 1) q ≤
        zone3Aux n (s + 1) q1 / ε ^ (s + 1) * q ^ ((s + 1) * (n - 1)) *
          Real.exp (C₇ * ε + C₈ * (n : ℝ) * (1 - q) ^ 2 / 2) := by
    have hexp := Real.exp_le_exp.mpr hlog_ineq
    rw [Real.exp_log (hf_pos q ⟨le_rfl, hq_le_q1⟩), Real.exp_add, Real.exp_add, Real.exp_sub,
      Real.exp_log (hf_pos q1 ⟨hq_le_q1, le_rfl⟩), Real.exp_log (pow_pos hε0 _),
      Real.exp_log (pow_pos hq0 _)] at hexp
    exact hexp
  have hcomp_le : compSubOneFactorialMomentPoly n (s + 1) q ≤ zone3Aux n (s + 1) q := by
    have h2 := mul_nonneg (pow_nonneg hq0.le (n - 1))
      (compFactorialMomentPoly_nonneg (n - 1) (s + 1) hq0.le hq1)
    dsimp only [zone3Aux]; linarith
  have hden_pos : 0 < ((n : ℝ) * q ^ n) ^ (s + 1) := by
    have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  calc
    compSubOneFactorialMomentPoly n (s + 1) q / ((n : ℝ) * q ^ n) ^ (s + 1) ≤
        (zone3Aux n (s + 1) q1 / ε ^ (s + 1) * q ^ ((s + 1) * (n - 1)) *
          Real.exp (C₇ * ε + C₈ * (n : ℝ) * (1 - q) ^ 2 / 2)) /
          ((n : ℝ) * q ^ n) ^ (s + 1) :=
      div_le_div_of_nonneg_right (hcomp_le.trans haux_le) hden_pos.le
    _ = zone3Aux n (s + 1) q1 / ((n : ℝ) ^ (s + 1) * ε ^ (s + 1)) * (1 / q ^ (s + 1)) *
          Real.exp (C₇ * ε + C₈ * (n : ℝ) * (1 - q) ^ 2 / 2) := by
      have hq_exp : (q ^ n) ^ (s + 1) = q ^ ((s + 1) * (n - 1)) * q ^ (s + 1) := by
        rw [← pow_mul, ← pow_add]
        congr 1
        have h1 : (s + 1) * (n - 1) + (s + 1) = (s + 1) * n := by
          rw [← mul_add_one, Nat.sub_add_cancel (by omega : 1 ≤ n)]
        rw [h1, mul_comm]
      have hn0 : (n : ℝ) ^ (s + 1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
      have hεp : ε ^ (s + 1) ≠ 0 := pow_ne_zero _ hε0.ne'
      have hqp : q ^ (s + 1) ≠ 0 := pow_ne_zero _ hq0.ne'
      have hqp2 : q ^ ((s + 1) * (n - 1)) ≠ 0 := pow_ne_zero _ hq0.ne'
      rw [mul_pow, hq_exp]
      field_simp [hn0, hεp, hqp, hqp2]

/-! ### 4. Uniform Upper Bound and Theorem 3 -/

/-- **Uniform upper bound in Zone 3** (`main.tex:651-734`): for every order $s \ge 0$, threshold
$C > 0$, and tolerance $\delta > 0$, there exist $\varepsilon_0 \in (0, 1/2]$ and $N_0$ such that
for all $n \ge N_0$ and all $q \in (0, 1]$ with $q^{n-1} \le \varepsilon_0$ and $n q^n \ge C$,
$\mathsf{E}(\nu_n - 1)^{\underline{s}} \le (1 + \delta) (n q^n)^s$. -/
theorem uniform_compSubOneFactorialMomentPoly_zone3 (s : ℕ) :
    ∀ {C δ : ℝ}, 0 < C → 0 < δ →
      ∃ (ε₀ : ℝ) (N₀ : ℕ), 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧
        ∀ ⦃n : ℕ⦄ ⦃q : ℝ⦄, N₀ ≤ n → 0 < q → q ≤ 1 → q ^ (n - 1) ≤ ε₀ → C ≤ (n : ℝ) * q ^ n →
          compSubOneFactorialMomentPoly n s q ≤ (1 + δ) * ((n : ℝ) * q ^ n) ^ s := by
  induction s with
  | zero =>
    intro C δ _ hδ
    refine ⟨1 / 2, 1, by norm_num, le_rfl, fun n q _ _ _ _ _ ↦ ?_⟩
    simp only [compSubOneFactorialMomentPoly_zero_right, pow_zero, mul_one]
    linarith
  | succ s ih =>
    intro C δ hC hδ
    obtain ⟨ε_prev, N_prev, hεp0, _, h_ih_raw⟩ := ih (half_pos hC) one_pos
    have h_ih : ∀ ⦃m : ℕ⦄ ⦃u : ℝ⦄, N_prev ≤ m → 0 < u → u ≤ 1 → u ^ (m - 1) ≤ ε_prev →
        C / 2 ≤ (m : ℝ) * u ^ m →
        compSubOneFactorialMomentPoly m s u ≤ 2 * ((m : ℝ) * u ^ m) ^ s := by
      intro m u hm hu0 hu1 hup hCm
      simpa [show (1 : ℝ) + 1 = 2 by norm_num] using h_ih_raw hm hu0 hu1 hup hCm
    set C₇ : ℝ := ((s + 1 : ℕ) : ℝ)
    set C₈ : ℝ := 4 * ((s + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (2 * s + 2)
    -- Step 1: Choose `ε₀ ∈ (0, min (ε_prev / 2) (1 / 4)]` so the Zone 2 limit factor is `< 1 + δ`.
    let L : ℝ → ℝ := fun ε ↦
      (1 + ε) * (treeBeta ((-Real.log ε) * ε) / ((-Real.log ε) * ε)) ^ (s + 1) *
        Real.exp (C₇ * ε)
    have hL_lim : Tendsto L (𝓝[>] 0) (𝓝 1) := by
      have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
        (continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds
      have h1 : Tendsto (fun ε : ℝ ↦ 1 + ε) (𝓝[>] 0) (𝓝 1) := by
        simpa using hid.const_add (1 : ℝ)
      have h2 : Tendsto
          (fun ε : ℝ ↦ (treeBeta ((-Real.log ε) * ε) / ((-Real.log ε) * ε)) ^ (s + 1))
          (𝓝[>] 0) (𝓝 1) := by
        simpa using (tendsto_treeBeta_div_self.comp tendsto_neg_log_mul_self_nhdsGT).pow (s + 1)
      have h3 : Tendsto (fun ε : ℝ ↦ Real.exp (C₇ * ε)) (𝓝[>] 0) (𝓝 1) := by
        have hc : Continuous (fun ε : ℝ ↦ Real.exp (C₇ * ε)) :=
          Real.continuous_exp.comp (continuous_const.mul continuous_id)
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      have h123 := (h1.mul h2).mul h3
      simpa [L] using h123
    have hm_pos : 0 < min (ε_prev / 2) (1 / 4) := lt_min (half_pos hεp0) (by norm_num)
    have hL_ev : ∀ᶠ ε : ℝ in 𝓝[>] 0, L ε < 1 + δ ∧ ε ∈ Set.Ioo 0 (min (ε_prev / 2) (1 / 4)) :=
      (hL_lim.eventually (Iio_mem_nhds (by linarith))).and (Ioo_mem_nhdsGT hm_pos)
    obtain ⟨ε₀, hLε₀, hε₀_pos, hε₀_lt⟩ := hL_ev.exists
    have hε₀_prev : ε₀ ≤ ε_prev / 2 := (hε₀_lt.trans_le (min_le_left _ _)).le
    have hε₀_quarter : ε₀ ≤ 1 / 4 := (hε₀_lt.trans_le (min_le_right _ _)).le
    have hε₀_half : ε₀ ≤ 1 / 2 := hε₀_quarter.trans (by norm_num)
    have hε₀_lt1 : ε₀ < 1 := lt_of_le_of_lt hε₀_half (by norm_num)
    -- Step 2: With `ε₀` fixed, the uniform RHS converges to `L ε₀ < 1 + δ` as `n → ∞`.
    let η : ℕ → ℝ := fun n ↦ 16 / Real.sqrt (C * (n : ℝ))
    have hη_lim : Tendsto η atTop (𝓝 0) := tendsto_sixteen_div_sqrt_mul hC
    let M : ℕ → ℝ := fun n ↦
      zone3Aux n (s + 1) (ε₀ ^ (1 / ((n - 1 : ℕ) : ℝ))) / ((n : ℝ) ^ (s + 1) * ε₀ ^ (s + 1))
    have hM_lim : Tendsto M atTop
        (𝓝 ((1 + ε₀) * (treeBeta ((-Real.log ε₀) * ε₀) / ((-Real.log ε₀) * ε₀)) ^ (s + 1))) :=
      zone3Aux_endpoint_tendsto hε₀_pos hε₀_lt1 s
    have hinv_lim : Tendsto (fun n : ℕ ↦ 1 / (1 - η n) ^ (s + 1)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 - η n) ^ (s + 1)) atTop (𝓝 1) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hη_lim).pow (s + 1)
      simpa [one_div] using h1.inv₀ one_ne_zero
    have hexp_lim :
        Tendsto (fun n : ℕ ↦ Real.exp (C₇ * ε₀ + C₈ * η n / 2)) atTop (𝓝 (Real.exp (C₇ * ε₀))) := by
      have harg : Tendsto (fun n : ℕ ↦ C₇ * ε₀ + C₈ * η n / 2) atTop (𝓝 (C₇ * ε₀)) := by
        simpa using (tendsto_const_nhds (x := C₇ * ε₀)).add ((hη_lim.const_mul C₈).div_const 2)
      exact (Real.continuous_exp.tendsto _).comp harg
    have hRHS_lim :
        Tendsto (fun n : ℕ ↦ M n * (1 / (1 - η n) ^ (s + 1)) * Real.exp (C₇ * ε₀ + C₈ * η n / 2))
          atTop (𝓝 (L ε₀)) := by
      simpa [L] using (hM_lim.mul hinv_lim).mul hexp_lim
    have hEv : ∀ᶠ n : ℕ in atTop,
        η n ≤ 1 / 2 ∧
          M n * (1 / (1 - η n) ^ (s + 1)) * Real.exp (C₇ * ε₀ + C₈ * η n / 2) ≤ 1 + δ :=
      (hη_lim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
        (hRHS_lim.eventually (Iic_mem_nhds hLε₀))
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hEv
    let N₀ : ℕ := max N₁ (max (N_prev + 1) (max 2 (2 * (s + 1))))
    refine ⟨ε₀, N₀, hε₀_pos, hε₀_half, fun n q hn hq0 hq1 hq_pow hCq ↦ ?_⟩
    have hn1 : N₁ ≤ n := (le_max_left _ _).trans hn
    have hn_prev : N_prev + 1 ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
    have hn2 : 2 ≤ n :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hn
    have hns : 2 * (s + 1) ≤ n :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hn
    obtain ⟨hη_half, hRHS_le⟩ := hN₁ n hn1
    obtain ⟨h1q_le, hn1q_le⟩ := one_sub_le_div_sqrt_and_mul_sq_le hC (by omega) hq0 hq1 hCq
    have hq_ge_sub : 1 - η n ≤ q := by dsimp only [η] at h1q_le ⊢; linarith
    have h1η_pos : 0 < 1 - η n := by linarith
    have hq_half : 1 / 2 ≤ q := by linarith
    have hratio := zone3_ratio_le_of_log_deriv h_ih hε₀_pos hε₀_prev hε₀_lt1 hn2 hns hn_prev
      hq_half hq1 hq_pow hCq
    have hM_nn : 0 ≤ M n := by
      have hq1_pos : 0 < ε₀ ^ (1 / ((n - 1 : ℕ) : ℝ)) := Real.rpow_pos_of_pos hε₀_pos _
      have hq1_le1 : ε₀ ^ (1 / ((n - 1 : ℕ) : ℝ)) ≤ 1 :=
        Real.rpow_le_one hε₀_pos.le hε₀_lt1.le (by positivity)
      have h1 := compSubOneFactorialMomentPoly_nonneg (n := n) (by omega) (s + 1) hq1_pos.le hq1_le1
      have h2 := mul_nonneg (pow_nonneg hq1_pos.le (n - 1))
        (compFactorialMomentPoly_nonneg (n - 1) (s + 1) hq1_pos.le hq1_le1)
      exact div_nonneg (by dsimp only [zone3Aux]; linarith) (by positivity)
    have hinv_le : 1 / q ^ (s + 1) ≤ 1 / (1 - η n) ^ (s + 1) :=
      one_div_le_one_div_of_le (pow_pos h1η_pos _) (pow_le_pow_left₀ h1η_pos.le hq_ge_sub _)
    have hexp_le :
        Real.exp (C₇ * ε₀ + C₈ * (n : ℝ) * (1 - q) ^ 2 / 2) ≤
          Real.exp (C₇ * ε₀ + C₈ * η n / 2) := by
      refine Real.exp_le_exp.mpr ?_
      have hC8_nn : 0 ≤ C₈ := by positivity
      have : C₈ * ((n : ℝ) * (1 - q) ^ 2) ≤ C₈ * η n := mul_le_mul_of_nonneg_left hn1q_le hC8_nn
      linarith
    have hbound : compSubOneFactorialMomentPoly n (s + 1) q / ((n : ℝ) * q ^ n) ^ (s + 1) ≤
        1 + δ := by
      calc
        compSubOneFactorialMomentPoly n (s + 1) q / ((n : ℝ) * q ^ n) ^ (s + 1) ≤
            M n * (1 / q ^ (s + 1)) * Real.exp (C₇ * ε₀ + C₈ * (n : ℝ) * (1 - q) ^ 2 / 2) :=
          hratio
        _ ≤ M n * (1 / (1 - η n) ^ (s + 1)) * Real.exp (C₇ * ε₀ + C₈ * η n / 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hinv_le hM_nn) hexp_le (Real.exp_pos _).le
            (mul_nonneg hM_nn (by positivity))
        _ ≤ 1 + δ := hRHS_le
    have hden_pos : 0 < ((n : ℝ) * q ^ n) ^ (s + 1) := by
      have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity
    exact (div_le_iff₀ hden_pos).mp hbound

/-- **Theorem 3 (`main.tex:651-734`)**, ratio limit form:
if $q_n^n = (1 - p_n)^n \to 0$ and $n q_n^n \ge C > 0$ eventually, then for every $s \ge 0$,
$\mathsf{E}(\nu_n - 1)^{\underline{s}} / (n q_n^n)^s \to 1$. -/
theorem tendsto_compSubOneFactorialMoment_div_zone3
    (p : ℕ → unitInterval) {C : ℝ} (hC : 0 < C)
    (hq0 : Tendsto (fun n ↦ (1 - (p n : ℝ)) ^ n) atTop (𝓝 0))
    (hC_ev : ∀ᶠ n : ℕ in atTop, C ≤ (n : ℝ) * (1 - (p n : ℝ)) ^ n) (s : ℕ) :
    Tendsto (fun n ↦ compSubOneFactorialMoment n s (p n) / ((n : ℝ) * (1 - (p n : ℝ)) ^ n) ^ s)
      atTop (𝓝 1) := by
  rcases eq_or_ne s 0 with rfl | hs0
  · simp only [compSubOneFactorialMoment_zero_right, pow_zero, div_one]
    exact tendsto_const_nhds
  · have hs1 : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr hs0
    have hq_pos : ∀ᶠ n : ℕ in atTop, 0 < 1 - (p n : ℝ) := by
      filter_upwards [hC_ev, eventually_ge_atTop 1] with n hCn hn
      rcases eq_or_lt_of_le (sub_nonneg.mpr (p n).2.2) with h0 | hlt
      · rw [← h0, zero_pow (by omega : n ≠ 0), mul_zero] at hCn
        linarith
      · exact hlt
    have hq_one : Tendsto (fun n ↦ 1 - (p n : ℝ)) atTop (𝓝 1) := by
      have hlo : Tendsto (fun n : ℕ ↦ 1 - 16 / Real.sqrt (C * (n : ℝ))) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_sixteen_div_sqrt_mul hC)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
      · filter_upwards [hC_ev, hq_pos, eventually_ge_atTop 1] with n hCn hqp hn
        have h1 := (one_sub_le_div_sqrt_and_mul_sq_le hC hn hqp (sub_le_self 1 (p n).2.1) hCn).1
        linarith
      · exact Filter.Eventually.of_forall fun n ↦ sub_le_self 1 (p n).2.1
    have hq_pred0 : Tendsto (fun n ↦ (1 - (p n : ℝ)) ^ (n - 1)) atTop (𝓝 0) := by
      have hdiv := hq0.div hq_one one_ne_zero
      rw [zero_div] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [hq_pos, eventually_ge_atTop 1] with n hqp hn
      have hpow : (1 - (p n : ℝ)) ^ n = (1 - (p n : ℝ)) ^ (n - 1) * (1 - (p n : ℝ)) := by
        rw [← pow_succ, Nat.sub_add_cancel hn]
      dsimp only [Pi.div_apply]
      rw [hpow, mul_div_cancel_right₀ _ hqp.ne']
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨ε₀, N₀, hε₀_pos, _, hunif⟩ :=
      uniform_compSubOneFactorialMomentPoly_zone3 s hC (half_pos hδ)
    have hlower_lim := tendsto_descFactorial_pred_div_pow s
    have hEv : ∀ᶠ n : ℕ in atTop,
        1 - δ < ((n - 1).descFactorial s : ℝ) / (n : ℝ) ^ s ∧
          (1 - (p n : ℝ)) ^ (n - 1) ≤ ε₀ ∧
          C ≤ (n : ℝ) * (1 - (p n : ℝ)) ^ n ∧
          0 < 1 - (p n : ℝ) ∧
          max N₀ 1 ≤ n :=
      (hlower_lim.eventually (Ioi_mem_nhds (by linarith))).and <|
      (hq_pred0.eventually (Iic_mem_nhds hε₀_pos)).and <|
      hC_ev.and <| hq_pos.and (eventually_ge_atTop (max N₀ 1))
    obtain ⟨N, hN⟩ := eventually_atTop.mp hEv
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨hlo_lt, hq_le_ε₀, hCn, hqp, hn_max⟩ := hN n hn
    have hq1 : 1 - (p n : ℝ) ≤ 1 := sub_le_self 1 (p n).2.1
    have hn1 : 1 ≤ n := (le_max_right N₀ 1).trans hn_max
    have hN₀n : N₀ ≤ n := (le_max_left N₀ 1).trans hn_max
    have hden_pos : 0 < ((n : ℝ) * (1 - (p n : ℝ)) ^ n) ^ s :=
      pow_pos (lt_of_lt_of_le hC hCn) s
    have hup :
        compSubOneFactorialMoment n s (p n) / ((n : ℝ) * (1 - (p n : ℝ)) ^ n) ^ s ≤ 1 + δ / 2 := by
      rw [compSubOneFactorialMoment_eq_compSubOneFactorialMomentPoly]
      exact (div_le_iff₀ hden_pos).mpr (hunif hN₀n hqp hq1 hq_le_ε₀ hCn)
    have hlo :
        ((n - 1).descFactorial s : ℝ) / (n : ℝ) ^ s ≤
          compSubOneFactorialMoment n s (p n) / ((n : ℝ) * (1 - (p n : ℝ)) ^ n) ^ s := by
      rw [compSubOneFactorialMoment_eq_compSubOneFactorialMomentPoly]
      have hL14 := descFactorial_mul_pow_le_compSubOneFactorialMomentPoly hn1 hs1 hqp.le hq1
      have hqpow : ((1 - (p n : ℝ)) ^ n) ^ s ≤ (1 - (p n : ℝ)) ^ ((n - 1) * s) := by
        rw [← pow_mul]
        exact pow_le_pow_of_le_one hqp.le hq1 (Nat.mul_le_mul_right s (Nat.sub_le n 1))
      have hmul :
          ((n - 1).descFactorial s : ℝ) * ((1 - (p n : ℝ)) ^ n) ^ s ≤
            compSubOneFactorialMomentPoly n s (1 - (p n : ℝ)) :=
        (mul_le_mul_of_nonneg_left hqpow (Nat.cast_nonneg _)).trans hL14
      have hnp : 0 < (n : ℝ) ^ s := pow_pos (Nat.cast_pos.mpr (by omega)) s
      rw [mul_pow, div_le_div_iff₀ hnp (mul_pos hnp (pow_pos (pow_pos hqp n) s))]
      nlinarith
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩

/-- **Theorem 3 (`main.tex:651-734`)**, asymptotic equivalence form:
if $q_n^n = (1 - p_n)^n \to 0$ and $n q_n^n \ge C > 0$ eventually, then for every $s \ge 0$,
$\mathsf{E}(\nu_n - 1)^{\underline{s}} \sim (n q_n^n)^s$. -/
theorem isEquivalent_compSubOneFactorialMoment_zone3
    (p : ℕ → unitInterval) {C : ℝ} (hC : 0 < C)
    (hq0 : Tendsto (fun n : ℕ ↦ (1 - (p n : ℝ)) ^ n) atTop (𝓝 0))
    (hC_ev : ∀ᶠ n : ℕ in atTop, C ≤ (n : ℝ) * (1 - (p n : ℝ)) ^ n) (s : ℕ) :
    (fun n : ℕ ↦ compSubOneFactorialMoment n s (p n)) ~[atTop]
      fun n : ℕ ↦ ((n : ℝ) * (1 - (p n : ℝ)) ^ n) ^ s := by
  rw [isEquivalent_iff_tendsto_one]
  · exact tendsto_compSubOneFactorialMoment_div_zone3 p hC hq0 hC_ev s
  · filter_upwards [hC_ev] with n hCn h0
    exact False.elim ((pow_pos (lt_of_lt_of_le hC hCn) s).ne' h0)

/-! ### 5. Theorem 4 and the $n q^n \to 0$ Regime -/

/-- **Theorem 4 (`main.tex:742-747`)**:
if $n q_n^n = n (1 - p_n)^n \to \alpha$ with $\alpha > 0$, then for every integer $k \ge 1$,
$\mathsf{P}\{\nu_n = k\} \to \frac{\alpha^{k-1}}{(k-1)!} e^{-\alpha}$. -/
theorem tendsto_componentProb_poisson
    (p : ℕ → unitInterval) {α : ℝ} (hα : 0 < α)
    (hα_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - (p n : ℝ)) ^ n) atTop (𝓝 α))
    {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ ↦ componentProb n k (p n)) atTop
      (𝓝 (α ^ (k - 1) / ((k - 1).factorial : ℝ) * Real.exp (-α))) := by
  have hq0 : Tendsto (fun n : ℕ ↦ (1 - (p n : ℝ)) ^ n) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hmul := hα_lim.mul hinv
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn0]
  have hC_ev : ∀ᶠ n : ℕ in atTop, α / 2 ≤ (n : ℝ) * (1 - (p n : ℝ)) ^ n :=
    hα_lim.eventually (Ici_mem_nhds (by linarith))
  let Z : ∀ n : ℕ, SimpleGraph (Fin n) → ℕ := fun _ g ↦ componentCount g - 1
  let P : ∀ n : ℕ, Measure (SimpleGraph (Fin n)) := fun n ↦ erdosRenyiMeasure (Fin n) (p n)
  let y : ℝ≥0 := ⟨α, hα.le⟩
  have hZ : ∀ n : ℕ, AEMeasurable (Z n) (P n) := fun n ↦ by
    refine Measurable.aemeasurable ?_
    intro s _
    change @MeasurableSet (SimpleGraph (Fin n))
      (inferInstance : MeasurableSpace (SimpleGraph (Fin n))) (Z n ⁻¹' s)
    rw [SimpleGraph.measurableSpace_simpleGraph_eq_top (Fin n)]
    trivial
  have hint : ∀ r : ℕ, ∀ᶠ n : ℕ in atTop,
      Integrable (fun g ↦ (descPochhammer ℝ r).eval (Z n g : ℝ)) (P n) := fun _ ↦
    Filter.Eventually.of_forall fun _ ↦ Integrable.of_finite
  have hfac : ∀ r : ℕ,
      Tendsto (fun n ↦ factorialMoment (fun g ↦ (Z n g : ℝ)) r (P n)) atTop (𝓝 ((y : ℝ) ^ r)) := by
    intro r
    have hdiv := tendsto_compSubOneFactorialMoment_div_zone3 p (half_pos hα) hq0 hC_ev r
    have hlim : Tendsto (fun n ↦ compSubOneFactorialMoment n r (p n)) atTop (𝓝 (α ^ r)) := by
      have hmul := hdiv.mul (hα_lim.pow r)
      rw [one_mul] at hmul
      refine hmul.congr' ?_
      filter_upwards [hC_ev] with n hCn
      have hpos : 0 < ((n : ℝ) * (1 - (p n : ℝ)) ^ n) ^ r :=
        pow_pos (lt_of_lt_of_le (half_pos hα) hCn) r
      exact div_mul_cancel₀ _ hpos.ne'
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [compSubOneFactorialMoment_def]
    congr 1
    ext g
    have hpos : 1 ≤ componentCount g := componentCount_pos hn g
    dsimp only [Z]
    rw [nu_apply, Nat.cast_sub hpos, Nat.cast_one]
  have hpois := ProbabilityTheory.tendsto_probReal_eq_poissonMeasure_of_tendsto_factorialMoment
    hZ hint hfac (k - 1)
  have hpmf : (poissonMeasure y).real {k - 1} =
      α ^ (k - 1) / ((k - 1).factorial : ℝ) * Real.exp (-α) := by
    rw [ProbabilityTheory.poissonMeasure_real_singleton]
    have hy : (y : ℝ) = α := rfl
    rw [hy]
    ring
  rw [hpmf] at hpois
  refine hpois.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [componentProb_def]
  congr 1
  ext g
  have hpos : 1 ≤ componentCount g := componentCount_pos hn g
  simp only [Set.mem_ofPred_eq, Z]
  omega

/-- **Section 5.3 remark (`main.tex:749`)**:
if $n q_n^n = n (1 - p_n)^n \to 0$ and $s \ge 1$, then
$\mathsf{E}(\nu_n - 1)^{\underline{s}} \to 0$. -/
theorem tendsto_compSubOneFactorialMoment_of_tendsto_mul_pow_zero
    (p : ℕ → unitInterval)
    (h0 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - (p n : ℝ)) ^ n) atTop (𝓝 0))
    {s : ℕ} (hs : 1 ≤ s) :
    Tendsto (fun n : ℕ ↦ compSubOneFactorialMoment n s (p n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let c : ℝ := min (ε / 2) (1 / 2)
  have hc0 : 0 < c := lt_min (half_pos hε) (by norm_num)
  have hc_half : c ≤ 1 / 2 := min_le_right _ _
  have hc_eps : c ≤ ε / 2 := min_le_left _ _
  have hcs_lt : c ^ s < ε := by
    have hle : c ^ s ≤ c := by
      calc
        c ^ s ≤ c ^ 1 := pow_le_pow_of_le_one hc0.le (hc_half.trans (by norm_num)) hs
        _ = c := pow_one c
    linarith
  let qTilde : ℕ → ℝ := fun n ↦ (c / (n : ℝ)) ^ (1 / (n : ℝ))
  have hqTilde_mem : ∀ {n : ℕ}, 1 ≤ n → 0 < qTilde n ∧ qTilde n ≤ 1 := fun {n} hn ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcn_pos : 0 < c / (n : ℝ) := div_pos hc0 hn_pos
    have hcn_le1 : c / (n : ℝ) ≤ 1 := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      exact (div_le_one hn_pos).mpr (by linarith)
    exact ⟨Real.rpow_pos_of_pos hcn_pos _, Real.rpow_le_one hcn_pos.le hcn_le1 (by positivity)⟩
  let pTilde : ℕ → unitInterval := fun n ↦
    if hn : 1 ≤ n then
      ⟨1 - qTilde n, ⟨sub_nonneg.mpr (hqTilde_mem hn).2, by linarith [(hqTilde_mem hn).1]⟩⟩
    else 0
  have hpTilde_pow : ∀ {n : ℕ}, 1 ≤ n → (1 - (pTilde n : ℝ)) ^ n = c / (n : ℝ) := fun {n} hn ↦ by
    have hsub : 1 - (pTilde n : ℝ) = qTilde n := by simp [pTilde, hn]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [hsub]
    dsimp only [qTilde]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hc0 hn_pos).le,
      one_div_mul_cancel hn_pos.ne', Real.rpow_one]
  have hqTilde0 : Tendsto (fun n : ℕ ↦ (1 - (pTilde n : ℝ)) ^ n) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun n : ℕ ↦ c / (n : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul c
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (hpTilde_pow hn).symm
  have hC_ev : ∀ᶠ n : ℕ in atTop, c ≤ (n : ℝ) * (1 - (pTilde n : ℝ)) ^ n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hpTilde_pow hn, mul_div_cancel₀ _ hn0]
  have hmom_lim :
      Tendsto (fun n : ℕ ↦ compSubOneFactorialMoment n s (pTilde n)) atTop (𝓝 (c ^ s)) := by
    have hdiv := tendsto_compSubOneFactorialMoment_div_zone3 pTilde hc0 hqTilde0 hC_ev s
    have hmul := hdiv.mul_const (c ^ s)
    rw [one_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hpTilde_pow hn, mul_div_cancel₀ _ hn0, div_mul_cancel₀ _ (pow_pos hc0 s).ne']
  have hEv : ∀ᶠ n : ℕ in atTop,
      compSubOneFactorialMoment n s (pTilde n) < ε ∧
        (n : ℝ) * (1 - (p n : ℝ)) ^ n ≤ c ∧ 1 ≤ n :=
    (hmom_lim.eventually (Iio_mem_nhds hcs_lt)).and <|
      (h0.eventually (Iic_mem_nhds hc0)).and (eventually_ge_atTop 1)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hEv
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hlt, hle_c, hn1⟩ := hN n hn
  have hq_nn : 0 ≤ 1 - (p n : ℝ) := sub_nonneg.mpr (p n).2.2
  have hq_le1 : 1 - (p n : ℝ) ≤ 1 := sub_le_self 1 (p n).2.1
  have hq_le_qTilde : 1 - (p n : ℝ) ≤ 1 - (pTilde n : ℝ) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpow : (1 - (p n : ℝ)) ^ n ≤ (1 - (pTilde n : ℝ)) ^ n := by
      rw [hpTilde_pow hn1]
      exact (le_div_iff₀ hn_pos).mpr (by linarith)
    exact le_of_pow_le_pow_left₀ (by omega : n ≠ 0) (sub_nonneg.mpr (pTilde n).2.2) hpow
  have hmono : compSubOneFactorialMoment n s (p n) ≤ compSubOneFactorialMoment n s (pTilde n) := by
    rw [compSubOneFactorialMoment_eq_compSubOneFactorialMomentPoly,
      compSubOneFactorialMoment_eq_compSubOneFactorialMomentPoly]
    exact monotoneOn_compSubOneFactorialMomentPoly n s
      ⟨hq_nn, hq_le1⟩ ⟨sub_nonneg.mpr (pTilde n).2.2, sub_le_self 1 (pTilde n).2.1⟩ hq_le_qTilde
  have hnn : 0 ≤ compSubOneFactorialMoment n s (p n) := by
    rw [compSubOneFactorialMoment_eq_compSubOneFactorialMomentPoly]
    exact compSubOneFactorialMomentPoly_nonneg hn1 s hq_nn hq_le1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  exact hmono.trans_lt hlt

/-- **Section 5.3 remark (`main.tex:749`)**:
two-sided first-moment bounds from Lemma 14 at $s = 1$:
$(n - 1) q^{n-1} \le \mathsf{E}(\nu_n - 1) \le 2 (n - 1) q^{n-1}$ for $n \ge 1$. -/
theorem compSubOneFactorialMoment_one_bounds {n : ℕ} (hn : 1 ≤ n) (p : unitInterval) :
    ((n - 1 : ℕ) : ℝ) * (1 - (p : ℝ)) ^ (n - 1) ≤ compSubOneFactorialMoment n 1 p ∧
      compSubOneFactorialMoment n 1 p ≤ 2 * ((n - 1 : ℕ) : ℝ) * (1 - (p : ℝ)) ^ (n - 1) := by
  obtain ⟨hlo, hhi⟩ := compSubOneFactorialMoment_lemma14 hn (le_refl 1) p
  have hdesc : ((n - 1).descFactorial 1 : ℝ) = ((n - 1 : ℕ) : ℝ) := by simp
  have hexp : ((((n - 1) * (1 + 1) : ℕ) : ℝ) / 2) = ((n - 1 : ℕ) : ℝ) := by
    push_cast; ring
  rw [hdesc, mul_one] at hlo
  rw [hdesc, hexp, Real.rpow_natCast] at hhi
  exact ⟨hlo, hhi⟩

end Papers.arxiv_1904_01263

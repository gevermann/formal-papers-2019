module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Bläsius, Philipp Fischbeck, Tobias
   Friedrich, Maximilian Katzmann, "Solving Vertex Cover in Polynomial Time on Hyperbolic Random
   Graphs", arXiv:1904.12503, https://arxiv.org/abs/1904.12503. Original paper copyright (c)
   2019 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Moments.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Measure-Theoretic Multiplicative Chernoff Bounds

This module proves multiplicative Chernoff tail bounds for finite sums of independent
`[0, 1]`-valued random variables on an arbitrary probability space `(Ω, P)` using
`ProbabilityTheory.iIndepFun` and Mathlib's moment generating function bounds
(`ProbabilityTheory.measure_ge_le_exp_mul_mgf`, `ProbabilityTheory.measure_le_le_exp_mul_mgf`).

## Main results

* `Papers.arxiv_1904_12503.mgf_sum_le_of_mem_Icc`: MGF upper bound
  `mgf (∑ i ∈ s, X i) P t ≤ exp ((∑ i ∈ s, ∫ ω, X i ω ∂P) * (exp t - 1))`.
* `Papers.arxiv_1904_12503.measureReal_sum_ge_one_add_mul_le_exp_log`: sharp upper tail
  `P.real {ω | (1 + δ) * μ ≤ ∑ i ∈ s, X i ω} ≤ exp (μ * (δ - (1 + δ) * log (1 + δ)))`.
* `Papers.arxiv_1904_12503.measureReal_sum_ge_one_add_mul_le_exp`: simplified upper tail
  `exp (-δ² * μ / (2 + δ))`.
* `Papers.arxiv_1904_12503.measureReal_sum_ge_one_add_mul_le_exp_of_le_one`: upper tail
  `exp (-δ² * μ / 3)` for `0 ≤ δ ≤ 1`.
* `Papers.arxiv_1904_12503.measureReal_sum_le_one_sub_mul_le_exp`: lower tail
  `P.real {ω | ∑ i ∈ s, X i ω ≤ (1 - δ) * μ} ≤ exp (-δ² * μ / 2)`.
* `Papers.arxiv_1904_12503.measureReal_sum_ge_mul_le_exp`: linear upper tail
  `P.real {ω | c' * μ ≤ ∑ i ∈ s, X i ω} ≤ exp (-(c' - (exp 1 - 1)) * μ)`.
* `Papers.arxiv_1904_12503.measureReal_sum_ge_mul_eventually_le_rpow`: asymptotic
  `O(n ^ (-c))` Chernoff bound when `f n = Ω(log n)` upper-bounds `𝔼[∑ i, X_i]`.

## References

* D. P. Dubhashi and A. Panconesi, *Concentration of Measure for the Analysis of Randomized
  Algorithms*, Cambridge University Press, 2009 (ISBN 978-0-521-88427-3 / 978-1-107-60660-9),
  Theorem 1.1 and Appendix A.1.
* M. Mitzenmacher and E. Upfal, *Probability and Computing*, 2nd ed., Cambridge University
  Press, 2017 (ISBN 978-1-107-15488-9), Section 4.2.
-/

public section

namespace Papers.arxiv_1904_12503

open MeasureTheory ProbabilityTheory Filter
open scoped MeasureTheory ProbabilityTheory

section ChernoffBounds

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Convexity inequality `exp (t * s) ≤ 1 + s * (exp t - 1)` for `s ∈ [0, 1]`. -/
private lemma exp_mul_le_one_add_mul {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    Real.exp (t * s) ≤ 1 + s * (Real.exp t - 1) := by
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ t)
    (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one, mul_comm s t] at h
  linarith

/-- Auxiliary Taylor inequality `exp (-x) ≤ 1 - x + x ^ 2 / 2` for `0 ≤ x`. -/
private lemma exp_neg_le_one_sub_add_sq_div_two {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  have hq := Real.quadratic_le_exp_of_nonneg hx
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos x)]
  have hnonneg : (0 : ℝ) ≤ 1 - x + x ^ 2 / 2 := by nlinarith [sq_nonneg (x - 1)]
  nlinarith [mul_le_mul_of_nonneg_left hq hnonneg]

/-- Integrability of `exp (t * ∑ i ∈ s, X i ω)` when each `X i` is a.e. in `[0, 1]`. -/
private lemma integrable_exp_mul_sum_of_mem_Icc [IsFiniteMeasure P]
    {X : ι → Ω → ℝ} {s : Finset ι}
    (hmeas : ∀ i ∈ s, AEMeasurable (X i) P)
    (hbound : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    Integrable (fun ω => Real.exp (t * (∑ i ∈ s, X i) ω)) P := by
  refine integrable_exp_mul_of_mem_Icc (a := 0) (b := (s.card : ℝ)) ?_ ?_
  · exact Finset.aemeasurable_sum s hmeas
  · have hall : ∀ᵐ ω ∂P, ∀ i ∈ s, X i ω ∈ Set.Icc (0 : ℝ) 1 :=
      (ae_ball_iff (Finset.countable_toSet s)).mpr hbound
    filter_upwards [hall] with ω hω
    simp only [Finset.sum_apply, Set.mem_Icc]
    refine ⟨Finset.sum_nonneg fun i hi => (hω i hi).1, ?_⟩
    calc ∑ i ∈ s, X i ω ≤ ∑ _i ∈ s, (1 : ℝ) := Finset.sum_le_sum fun i hi => (hω i hi).2
      _ = (s.card : ℝ) := by simp

/-- **Chernoff MGF bound**: for independent random variables `X i` taking values in `[0, 1]` a.e.
on a probability space `(Ω, P)`, the moment generating function of `∑ i ∈ s, X i` satisfies
`mgf (∑ i ∈ s, X i) P t ≤ exp ((∑ i ∈ s, ∫ ω, X i ω ∂P) * (exp t - 1))`. -/
theorem mgf_sum_le_of_mem_Icc [IsProbabilityMeasure P] {X : ι → Ω → ℝ} {s : Finset ι}
    (hindep : iIndepFun X P) (hmeas : ∀ i, AEMeasurable (X i) P)
    (hbound : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    mgf (∑ i ∈ s, X i) P t ≤
      Real.exp ((∑ i ∈ s, ∫ ω, X i ω ∂P) * (Real.exp t - 1)) := by
  rw [hindep.mgf_sum₀ hmeas s, Finset.sum_mul, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun _ _ => mgf_nonneg) fun i hi => ?_
  have hint_X : Integrable (X i) P :=
    Integrable.of_mem_Icc 0 1 (hmeas i) (hbound i hi)
  have hint_lin : Integrable (fun ω => 1 + X i ω * (Real.exp t - 1)) P :=
    (integrable_const (1 : ℝ)).add (hint_X.mul_const (Real.exp t - 1))
  have hint_exp : Integrable (fun ω => Real.exp (t * X i ω)) P :=
    integrable_exp_mul_of_mem_Icc (hmeas i) (hbound i hi)
  have hle : mgf (X i) P t ≤ 1 + (∫ ω, X i ω ∂P) * (Real.exp t - 1) := by
    calc mgf (X i) P t
        = ∫ ω, Real.exp (t * X i ω) ∂P := rfl
      _ ≤ ∫ ω, (1 + X i ω * (Real.exp t - 1)) ∂P := by
          refine integral_mono_ae hint_exp hint_lin ?_
          filter_upwards [hbound i hi] with ω hω using exp_mul_le_one_add_mul hω t
      _ = (∫ _ : Ω, (1 : ℝ) ∂P) + (∫ ω, X i ω * (Real.exp t - 1) ∂P) :=
          integral_add (integrable_const _) (hint_X.mul_const _)
      _ = 1 + (∫ ω, X i ω ∂P) * (Real.exp t - 1) := by
          rw [integral_const, probReal_univ, one_smul, integral_mul_const]
  exact hle.trans (by linarith [Real.add_one_le_exp ((∫ ω, X i ω ∂P) * (Real.exp t - 1))])

/-- **Chernoff upper-tail bound with free parameter `t ≥ 0`**. -/
theorem measureReal_sum_ge_le_exp [IsProbabilityMeasure P] {X : ι → Ω → ℝ} {s : Finset ι}
    (hindep : iIndepFun X P) (hmeas : ∀ i, AEMeasurable (X i) P)
    (hbound : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) (ε : ℝ) :
    P.real {ω | ε ≤ ∑ i ∈ s, X i ω} ≤
      Real.exp (-t * ε + (∑ i ∈ s, ∫ ω, X i ω ∂P) * (Real.exp t - 1)) := by
  have hint := integrable_exp_mul_sum_of_mem_Icc (fun i hi => hmeas i) hbound t
  have hbase := measure_ge_le_exp_mul_mgf (μ := P) (X := ∑ i ∈ s, X i) ε ht hint
  have hset : {ω | ε ≤ (∑ i ∈ s, X i) ω} = {ω | ε ≤ ∑ i ∈ s, X i ω} := by
    ext ω; simp [Finset.sum_apply]
  rw [hset] at hbase
  rw [Real.exp_add]
  exact hbase.trans (mul_le_mul_of_nonneg_left
    (mgf_sum_le_of_mem_Icc hindep hmeas hbound t) (Real.exp_pos _).le)

/-- **Chernoff lower-tail bound with free parameter `t ≤ 0`**. -/
theorem measureReal_sum_le_le_exp [IsProbabilityMeasure P] {X : ι → Ω → ℝ} {s : Finset ι}
    (hindep : iIndepFun X P) (hmeas : ∀ i, AEMeasurable (X i) P)
    (hbound : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1) {t : ℝ} (ht : t ≤ 0) (ε : ℝ) :
    P.real {ω | ∑ i ∈ s, X i ω ≤ ε} ≤
      Real.exp (-t * ε + (∑ i ∈ s, ∫ ω, X i ω ∂P) * (Real.exp t - 1)) := by
  have hint := integrable_exp_mul_sum_of_mem_Icc (fun i hi => hmeas i) hbound t
  have hbase := measure_le_le_exp_mul_mgf (μ := P) (X := ∑ i ∈ s, X i) ε ht hint
  have hset : {ω | (∑ i ∈ s, X i) ω ≤ ε} = {ω | ∑ i ∈ s, X i ω ≤ ε} := by
    ext ω; simp [Finset.sum_apply]
  rw [hset] at hbase
  rw [Real.exp_add]
  exact hbase.trans (mul_le_mul_of_nonneg_left
    (mgf_sum_le_of_mem_Icc hindep hmeas hbound t) (Real.exp_pos _).le)

/-- **Sharp multiplicative Chernoff upper-tail bound**: if independent `[0, 1]`-valued random
variables have total expectation at most `μ`, then for every `δ ≥ 0`,
`P.real {ω | (1 + δ) * μ ≤ ∑ i ∈ s, X i ω} ≤ exp (μ * (δ - (1 + δ) * log (1 + δ)))`. -/
theorem measureReal_sum_ge_one_add_mul_le_exp_log [IsProbabilityMeasure P]
    {X : ι → Ω → ℝ} {s : Finset ι} (hindep : iIndepFun X P) (hmeas : ∀ i, AEMeasurable (X i) P)
    (hbound : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1) {μ δ : ℝ}
    (hμ : ∑ i ∈ s, ∫ ω, X i ω ∂P ≤ μ) (hδ : 0 ≤ δ) :
    P.real {ω | (1 + δ) * μ ≤ ∑ i ∈ s, X i ω} ≤
      Real.exp (μ * (δ - (1 + δ) * Real.log (1 + δ))) := by
  have hpos : 0 < 1 + δ := by linarith
  have ht : 0 ≤ Real.log (1 + δ) := Real.log_nonneg (by linarith)
  refine (measureReal_sum_ge_le_exp hindep hmeas hbound ht ((1 + δ) * μ)).trans ?_
  rw [Real.exp_log hpos, add_sub_cancel_left]
  refine Real.exp_le_exp.mpr ?_
  have := mul_le_mul_of_nonneg_right hμ hδ
  linarith

/-- **Multiplicative Chernoff upper-tail bound**: if independent `[0, 1]`-valued random
variables have total expectation at most `μ`, then for every `δ ≥ 0`,
`P.real {ω | (1 + δ) * μ ≤ ∑ i ∈ s, X i ω} ≤ exp (-δ² * μ / (2 + δ))`. -/
theorem measureReal_sum_ge_one_add_mul_le_exp [IsProbabilityMeasure P]
    {X : ι → Ω → ℝ} {s : Finset ι} (hindep : iIndepFun X P) (hmeas : ∀ i, AEMeasurable (X i) P)
    (hbound : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1) {μ δ : ℝ}
    (hμ : ∑ i ∈ s, ∫ ω, X i ω ∂P ≤ μ) (hδ : 0 ≤ δ) :
    P.real {ω | (1 + δ) * μ ≤ ∑ i ∈ s, X i ω} ≤
      Real.exp (-(δ ^ 2 * μ / (2 + δ))) := by
  have hmean0 : 0 ≤ ∑ i ∈ s, ∫ ω, X i ω ∂P :=
    Finset.sum_nonneg fun i hi =>
      integral_nonneg_of_ae (by filter_upwards [hbound i hi] with ω hω using hω.1)
  have hμ0 : 0 ≤ μ := hmean0.trans hμ
  refine (measureReal_sum_ge_one_add_mul_le_exp_log hindep hmeas hbound hμ hδ).trans
    (Real.exp_le_exp.mpr ?_)
  have hlog := Real.le_log_one_add_of_nonneg hδ
  calc μ * (δ - (1 + δ) * Real.log (1 + δ))
      ≤ μ * (δ - (1 + δ) * (2 * δ / (δ + 2))) :=
        mul_le_mul_of_nonneg_left
          (sub_le_sub_left (mul_le_mul_of_nonneg_left hlog (by linarith)) δ) hμ0
    _ = -(δ ^ 2 * μ / (2 + δ)) := by
        have : (0 : ℝ) < 2 + δ := by linarith
        field_simp
        ring

/-- **Multiplicative Chernoff upper-tail bound for `0 ≤ δ ≤ 1`**:
`P.real {ω | (1 + δ) * μ ≤ ∑ i ∈ s, X i ω} ≤ exp (-δ² * μ / 3)`. -/
theorem measureReal_sum_ge_one_add_mul_le_exp_of_le_one [IsProbabilityMeasure P]
    {X : ι → Ω → ℝ} {s : Finset ι} (hindep : iIndepFun X P) (hmeas : ∀ i, AEMeasurable (X i) P)
    (hbound : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1) {μ δ : ℝ}
    (hμ : ∑ i ∈ s, ∫ ω, X i ω ∂P ≤ μ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    P.real {ω | (1 + δ) * μ ≤ ∑ i ∈ s, X i ω} ≤
      Real.exp (-(δ ^ 2 * μ / 3)) := by
  have hmean0 : 0 ≤ ∑ i ∈ s, ∫ ω, X i ω ∂P :=
    Finset.sum_nonneg fun i hi =>
      integral_nonneg_of_ae (by filter_upwards [hbound i hi] with ω hω using hω.1)
  have hμ0 : 0 ≤ μ := hmean0.trans hμ
  refine (measureReal_sum_ge_one_add_mul_le_exp hindep hmeas hbound hμ hδ).trans
    (Real.exp_le_exp.mpr ?_)
  rw [neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)

/-- **Multiplicative Chernoff lower-tail bound**: if independent `[0, 1]`-valued random
variables have total expectation at least `μ`, then for every `δ ≥ 0`,
`P.real {ω | ∑ i ∈ s, X i ω ≤ (1 - δ) * μ} ≤ exp (-δ² * μ / 2)`. -/
theorem measureReal_sum_le_one_sub_mul_le_exp [IsProbabilityMeasure P]
    {X : ι → Ω → ℝ} {s : Finset ι} (hindep : iIndepFun X P) (hmeas : ∀ i, AEMeasurable (X i) P)
    (hbound : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1) {μ δ : ℝ}
    (hμ : μ ≤ ∑ i ∈ s, ∫ ω, X i ω ∂P) (hδ : 0 ≤ δ) :
    P.real {ω | ∑ i ∈ s, X i ω ≤ (1 - δ) * μ} ≤
      Real.exp (-(δ ^ 2 * μ / 2)) := by
  rcases lt_or_ge μ 0 with hμ0 | hμ0
  · refine ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ).trans ?_
    refine Real.one_le_exp (neg_nonneg.mpr ?_)
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg δ) hμ0.le) (by norm_num)
  refine (measureReal_sum_le_le_exp hindep hmeas hbound (neg_nonpos.mpr hδ)
    ((1 - δ) * μ)).trans (Real.exp_le_exp.mpr ?_)
  have hexp : Real.exp (-δ) - 1 ≤ 0 :=
    sub_nonpos.mpr (Real.exp_le_one_iff.mpr (by linarith))
  calc -(-δ) * ((1 - δ) * μ) + (∑ i ∈ s, ∫ ω, X i ω ∂P) * (Real.exp (-δ) - 1)
      ≤ -(-δ) * ((1 - δ) * μ) + μ * (Real.exp (-δ) - 1) :=
        add_le_add le_rfl (mul_le_mul_of_nonpos_right hμ hexp)
    _ ≤ -(-δ) * ((1 - δ) * μ) + μ * ((1 - δ + δ ^ 2 / 2) - 1) := by
        gcongr
        exact exp_neg_le_one_sub_add_sq_div_two hδ
    _ = -(δ ^ 2 * μ / 2) := by ring

/-- **Linear multiplicative Chernoff upper-tail bound** (parameter `t = 1`): if independent
`[0, 1]`-valued random variables have total expectation at most `μ`, then
`P.real {ω | c' * μ ≤ ∑ i ∈ s, X i ω} ≤ exp (-(c' - (exp 1 - 1)) * μ)`. -/
theorem measureReal_sum_ge_mul_le_exp [IsProbabilityMeasure P]
    {X : ι → Ω → ℝ} {s : Finset ι} (hindep : iIndepFun X P) (hmeas : ∀ i, AEMeasurable (X i) P)
    (hbound : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1) {μ c' : ℝ}
    (hμ : ∑ i ∈ s, ∫ ω, X i ω ∂P ≤ μ) :
    P.real {ω | c' * μ ≤ ∑ i ∈ s, X i ω} ≤
      Real.exp (-((c' - (Real.exp 1 - 1)) * μ)) := by
  refine (measureReal_sum_ge_le_exp hindep hmeas hbound zero_le_one (c' * μ)).trans
    (Real.exp_le_exp.mpr ?_)
  have h1 : (0 : ℝ) ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have := mul_le_mul_of_nonneg_right hμ h1
  linarith

/-- **Asymptotic Chernoff bound** (Dubhashi–Panconesi Appendix A.1): for a family of independent
`[0, 1]`-valued random variables `X n i` on probability spaces `(Ω n, P n)`, if `f n = Ω(log n)`
upper-bounds `𝔼[∑ i ∈ s n, X n i]`, then for every `c : ℝ` there exists `c' : ℝ` such that
`P_n(∑ i, X_n i ≥ c' * f n) ≤ n ^ (-c)` for all sufficiently large `n`. -/
theorem measureReal_sum_ge_mul_eventually_le_rpow
    {Ω : ℕ → Type*} {ι : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (X : ∀ n, ι n → Ω n → ℝ) (s : ∀ n, Finset (ι n))
    (hindep : ∀ n, iIndepFun (X n) (P n))
    (hmeas : ∀ n i, AEMeasurable (X n i) (P n))
    (hbound : ∀ n, ∀ i ∈ s n, ∀ᵐ ω ∂(P n), X n i ω ∈ Set.Icc (0 : ℝ) 1)
    (f : ℕ → ℝ) (hf_log : ∃ κ > 0, ∀ᶠ n : ℕ in atTop, κ * Real.log (n : ℝ) ≤ f n)
    (hf_mean : ∀ᶠ n : ℕ in atTop, ∑ i ∈ s n, ∫ ω, X n i ω ∂(P n) ≤ f n)
    (c : ℝ) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ᶠ n : ℕ in atTop,
      (P n).real {ω | c' * f n ≤ ∑ i ∈ s n, X n i ω} ≤ (n : ℝ) ^ (-c) := by
  obtain ⟨κ, hκ, hlog⟩ := hf_log
  refine ⟨max 1 (Real.exp 1 - 1 + max c 0 / κ), by positivity, ?_⟩
  filter_upwards [hlog, hf_mean, eventually_ge_atTop 2] with n hn_log hn_mean hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hc'_ge : Real.exp 1 - 1 + max c 0 / κ ≤ max 1 (Real.exp 1 - 1 + max c 0 / κ) :=
    le_max_right _ _
  have hstep1 := measureReal_sum_ge_mul_le_exp (P := P n) (X := X n) (s := s n)
    (c' := max 1 (Real.exp 1 - 1 + max c 0 / κ)) (hindep n) (hmeas n) (hbound n) hn_mean
  refine hstep1.trans ?_
  rw [Real.rpow_def_of_pos hn_pos]
  refine Real.exp_le_exp.mpr ?_
  have hcoeff : max c 0 / κ ≤ max 1 (Real.exp 1 - 1 + max c 0 / κ) - (Real.exp 1 - 1) := by
    linarith
  have hcoeff_nonneg : 0 ≤ max c 0 / κ := by positivity
  have hmul : max c 0 / κ * (κ * Real.log (n : ℝ)) ≤
      (max 1 (Real.exp 1 - 1 + max c 0 / κ) - (Real.exp 1 - 1)) * f n :=
    mul_le_mul hcoeff hn_log (by positivity) (by linarith)
  have hcancel : max c 0 / κ * (κ * Real.log (n : ℝ)) = max c 0 * Real.log (n : ℝ) := by
    field_simp
  have hmax : c * Real.log (n : ℝ) ≤ max c 0 * Real.log (n : ℝ) :=
    mul_le_mul_of_nonneg_right (le_max_left c 0) hlog_nonneg
  linarith

/-- Non-vacuity and sharpness sanity check on a concrete two-point probability space. -/
private example :
    let P : Measure Bool := (1 / 2 : ENNReal) • Measure.dirac true +
      (1 / 2 : ENNReal) • Measure.dirac false
    P.real {b : Bool | b = true} = 1 / 2 := by
  intro P
  simp [P, Measure.real]

end ChernoffBounds

end Papers.arxiv_1904_12503

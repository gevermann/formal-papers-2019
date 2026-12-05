module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angelia Nedich, Ion Necoara, "Random
   minibatch subgradient algorithms for convex problems with functional constraints",
   arXiv:1903.02117 (v2), https://arxiv.org/abs/1903.02117, DOI:
   https://doi.org/10.1007/s00245-019-09609-7. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1903_02117.ParallelConv

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Ideal-Case Parallel Minibatch Convergence (Remark 3)

Formalization of Remark 3 (`q_N ≥ 1`) for the parallel random minibatch subgradient method on
`EuclideanSpace ℝ (Fin n)`, under standard Lean axioms.

When `q_N = β * (2 - β * L) / (c * Mg ^ 2) ≥ 1`, conditional distance contraction yields almost sure
feasibility after a single iteration (`E[dist^2(x_t, X)] = 0` and `E[dist^2(weightedAvgX t x, X)]
= 0` for all `t ≥ 1`), and diminishing stepsizes `α_k = 4 / (μ * (k + 1))` achieve `O(1 / t)`
expected suboptimality `E[|f(weightedAvgX t x) - f*|] ≤ (15 * Mf ^ 2 / μ) / t` for all `t ≥ 1`.

## Main declarations

- `rem_idealcase_feas_ae`: almost sure feasibility of `x t` and `weightedAvgX t x`, with zero
  expected squared distance to `feasibleSet Y g`, for all `t ≥ 1`.
- `rem_idealcase_explicit`: Remark 3 with explicit constant `15 * Mf ^ 2 / μ`.
- `rem_idealcase`: Remark 3 in `O(1 / t)` form together with zero expected squared feasibility
  violation for both `x t` and `weightedAvgX t x`.

## Source correspondence

Read against `random-projection_rate_final.tex` (`arXiv:1903.02117v2`, lines 663–674): Remark 3
(`rem_idealcase_feas_ae`, `rem_idealcase_explicit`, `rem_idealcase`).
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped InnerProductSpace MeasureTheory Topology

namespace Papers.arxiv_1903_02117

section IdealCase

variable {n N : ℕ} {𝒜 Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω} {ℱ : Filtration ℕ m₀}
  {Y : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {g : 𝒜 → EuclideanSpace ℝ (Fin n) → ℝ} {μ Mf Mg c β L : ℝ} {α : ℕ → ℝ}
  {sf : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {x v : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {ω : ℕ → Fin N → Ω → 𝒜}
  {z d : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin n)}

private lemma ae_ball_finset_ideal {ι : Type*} (S : Finset ι) {p : ι → Ω → Prop}
    (hp : ∀ i ∈ S, ∀ᵐ s ∂P, p i s) : ∀ᵐ s ∂P, ∀ i ∈ S, p i s := by
  classical
  induction S using Finset.induction_on with
  | empty => exact Eventually.of_forall fun _ _ hi ↦ by simp at hi
  | @insert a s ha ih =>
    filter_upwards [hp a (Finset.mem_insert_self a s),
      ih fun i hi ↦ hp i (Finset.mem_insert_of_mem hi)] with u hu1 hu2 i hi
    rcases Finset.mem_insert.mp hi with rfl | his <;> [exact hu1; exact hu2 i his]

private lemma ideal_step_div (hμ : 0 < μ) {k : ℕ} {a₁ a₀ f₁ : ℝ} (ha₀ : 0 ≤ a₀)
    (hstep : a₁ + (2 / μ) * (2 / ((k : ℝ) + 1)) * f₁ ≤
      (1 - 2 / ((k : ℝ) + 1)) * a₀ + (4 / μ ^ 2) * (2 / ((k : ℝ) + 1)) ^ 2 * Mf ^ 2) :
    ((k : ℝ) + 1) ^ 2 / 4 * a₁ + (1 / μ) * (((k : ℝ) + 1) * f₁) ≤
      (k : ℝ) ^ 2 / 4 * a₀ + 4 / μ ^ 2 * Mf ^ 2 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hdiv := div_le_div_of_nonneg_right hstep (by positivity : 0 ≤ (2 / ((k : ℝ) + 1)) ^ 2)
  have hmono := mul_le_mul_of_nonneg_right (show (1 - 2 / ((k : ℝ) + 1)) /
      (2 / ((k : ℝ) + 1)) ^ 2 ≤ (k : ℝ) ^ 2 / 4 by
    rw [show (1 - 2 / ((k : ℝ) + 1)) / (2 / ((k : ℝ) + 1)) ^ 2 = ((k : ℝ) ^ 2 - 1) / 4 by
      field_simp [hk_pos.ne']; ring]; linarith) ha₀
  rw [show (a₁ + (2 / μ) * (2 / ((k : ℝ) + 1)) * f₁) / (2 / ((k : ℝ) + 1)) ^ 2 =
      ((k : ℝ) + 1) ^ 2 / 4 * a₁ + (1 / μ) * (((k : ℝ) + 1) * f₁) by
      field_simp [hk_pos.ne', hμ.ne']; ring,
    show ((1 - 2 / ((k : ℝ) + 1)) * a₀ + (4 / μ ^ 2) * (2 / ((k : ℝ) + 1)) ^ 2 * Mf ^ 2) /
        (2 / ((k : ℝ) + 1)) ^ 2 =
      ((1 - 2 / ((k : ℝ) + 1)) / (2 / ((k : ℝ) + 1)) ^ 2) * a₀ + 4 / μ ^ 2 * Mf ^ 2 by
      field_simp [hk_pos.ne', hμ.ne']] at hdiv
  linarith

private lemma ideal_telescope (hAssump : IsProblemAssumption Y f g μ Mf Mg)
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hstep : ∀ k : ℕ, 1 ≤ k →
      ∫ s, ‖v (k + 1) s - xStar‖ ^ 2 ∂P + (2 / μ) * (2 / ((k : ℝ) + 1)) *
          ∫ s, (f (Optimization.metricProj (feasibleSet Y g) (x k s)) - optVal Y f g) ∂P ≤
        (1 - 2 / ((k : ℝ) + 1)) * ∫ s, ‖v k s - xStar‖ ^ 2 ∂P +
          (4 / μ ^ 2) * (2 / ((k : ℝ) + 1)) ^ 2 * Mf ^ 2) :
    ∀ t : ℕ, 1 ≤ t →
      ((t : ℝ) + 1) ^ 2 / 4 * ∫ s, ‖v (t + 1) s - xStar‖ ^ 2 ∂P +
          (1 / μ) * ∑ k ∈ Finset.Icc 1 t, ((k : ℝ) + 1) *
            ∫ s, (f (Optimization.metricProj (feasibleSet Y g) (x k s)) - optVal Y f g) ∂P ≤
        (1 / 4) * ∫ s, ‖v 1 s - xStar‖ ^ 2 ∂P + (t : ℝ) * (4 / μ ^ 2 * Mf ^ 2) := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    simpa only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, one_pow, one_mul] using
      ideal_step_div hAssump.mu_pos (integral_nonneg fun _ ↦ sq_nonneg _) (hstep 1 le_rfl)
  | succ m hm ih =>
    have hd := ideal_step_div hAssump.mu_pos (integral_nonneg fun _ ↦ sq_nonneg _)
      (hstep (m + 1) (Nat.le_succ_of_le hm))
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), mul_add]
    push_cast at hd ⊢
    linarith

/-- Almost sure feasibility in the ideal case `q_N ≥ 1` (Remark 3): for every `t ≥ 1`, both `x t`
and `weightedAvgX t x` lie in `feasibleSet Y g` almost surely and have zero expected squared
distance to `feasibleSet Y g`. -/
theorem rem_idealcase_feas_ae [IsProbabilityMeasure P]
    (hAssump : IsProblemAssumption Y f g μ Mf Mg) (hReg : HasCondRegularity P ℱ Y g N ω c)
    (hN : 0 < N) (hTraj : IsParallelTraj P ℱ Y f g α β sf x v ω z d)
    (hL : L ∈ Set.Ioc (0 : ℝ) 1)
    (hL_ge : ∀ k : ℕ, 1 ≤ k → ∀ s,
      stepOverlapCoeff g (v k s) (fun i ↦ ω k i s) (fun i ↦ d k i s) ≤ L)
    (hβ : β ∈ Set.Ioo (0 : ℝ) (2 / L)) (hqN_ge : 1 ≤ β * (2 - β * L) / (c * Mg ^ 2)) :
    (∀ t : ℕ, 1 ≤ t →
      (∀ᵐ s ∂P, x t s ∈ feasibleSet Y g) ∧
      (∫ s, Metric.infDist (x t s) (feasibleSet Y g) ^ 2 ∂P = 0)) ∧
    (∀ t : ℕ, 1 ≤ t →
      (∀ᵐ s ∂P, weightedAvgX t x s ∈ feasibleSet Y g) ∧
      (∫ s, Metric.infDist (weightedAvgX t x s) (feasibleSet Y g) ^ 2 ∂P = 0)) := by
  set qN := β * (2 - β * L) / (c * Mg ^ 2)
  have h1q_nonpos : 1 - qN ≤ 0 := sub_nonpos.mpr hqN_ge
  have hX_cl : IsClosed (feasibleSet Y g) :=
    isClosed_feasibleSet hAssump.isClosed_Y hAssump.convexOn_g
  have hx_feas : ∀ t : ℕ, 1 ≤ t →
      (∀ᵐ s ∂P, x t s ∈ feasibleSet Y g) ∧
      (∫ s, Metric.infDist (x t s) (feasibleSet Y g) ^ 2 ∂P = 0) := fun t ht ↦ by
    have hce := (condExp_infDist_sq_le_one_sub_qN_mul hAssump hReg hN hTraj ht hL (hL_ge t ht) hβ).2
    have hce_nonpos :
        P[fun s ↦ Metric.infDist (x t s) (feasibleSet Y g) ^ 2 | ℱ (t - 1)] ≤ᵐ[P]
          fun _ ↦ (0 : ℝ) := by
      filter_upwards [hce] with s hs
      exact hs.trans (mul_nonpos_of_nonpos_of_nonneg h1q_nonpos (sq_nonneg _))
    have hint_le := integral_mono_ae
      (integrable_condExp (m := ℱ (t - 1)) (μ := P)
        (f := fun s ↦ Metric.infDist (x t s) (feasibleSet Y g) ^ 2))
      (integrable_const (0 : ℝ)) hce_nonpos
    rw [integral_condExp (ℱ.le (t - 1)), integral_const, smul_zero] at hint_le
    have hint_eq : ∫ s, Metric.infDist (x t s) (feasibleSet Y g) ^ 2 ∂P = 0 :=
      le_antisymm hint_le (integral_nonneg fun _ ↦ sq_nonneg _)
    have hint_xt := integrable_infDist_sq_of_mem_Y hAssump
      (hTraj.x_mem_Y hAssump.isClosed_Y hAssump.convex_Y t) ((hTraj.x_meas t).mono (ℱ.le t))
    have hae_sq : (fun s ↦ Metric.infDist (x t s) (feasibleSet Y g) ^ 2) =ᵐ[P] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_xt).mp hint_eq
    refine ⟨?_, hint_eq⟩
    filter_upwards [hae_sq] with s hs
    have hd0 : Metric.infDist (x t s) (feasibleSet Y g) = 0 := sq_eq_zero_iff.mp hs
    exact (hX_cl.mem_iff_infDist_zero hAssump.nonempty_feasibleSet).mpr hd0
  refine ⟨hx_feas, fun t ht ↦ ?_⟩
  have havg_ae : ∀ᵐ s ∂P, weightedAvgX t x s ∈ feasibleSet Y g := by
    have hall := ae_ball_finset_ideal (P := P) (Finset.Icc 1 t)
      fun k hk ↦ (hx_feas k (Finset.mem_Icc.mp hk).1).1
    filter_upwards [hall] with s hs
    exact (convex_feasibleSet hAssump.convex_Y hAssump.convexOn_g).sum_mem
      (fun k _ ↦ parWeight_nonneg t k) (sum_parWeight_eq_one ht) fun k hk ↦ hs k hk
  refine ⟨havg_ae, ?_⟩
  have hae_zero :
      (fun s ↦ Metric.infDist (weightedAvgX t x s) (feasibleSet Y g) ^ 2) =ᵐ[P]
        fun _ ↦ (0 : ℝ) := by
    filter_upwards [havg_ae] with s hs
    simp [Metric.infDist_zero_of_mem hs]
  rw [integral_congr_ae hae_zero, integral_zero]

/-- Explicit finite-time ideal-case convergence (Remark 3): when `q_N ≥ 1` and
`α k = 4 / (μ * (k + 1))`, `E[dist^2(x_t, X)] = 0`, `E[dist^2(weightedAvgX t x, X)] = 0`, and
`E[|f(weightedAvgX t x) - f*|] ≤ (15 * Mf ^ 2 / μ) / t` for every `t ≥ 1`. -/
theorem rem_idealcase_explicit [IsProbabilityMeasure P]
    (hAssump : IsProblemAssumption Y f g μ Mf Mg) (hReg : HasCondRegularity P ℱ Y g N ω c)
    (hN : 0 < N) (hTraj : IsParallelTraj P ℱ Y f g α β sf x v ω z d)
    (hα : ∀ k : ℕ, α k = 4 / (μ * ((k : ℝ) + 1))) (hL : L ∈ Set.Ioc (0 : ℝ) 1)
    (hL_ge : ∀ k : ℕ, 1 ≤ k → ∀ s,
      stepOverlapCoeff g (v k s) (fun i ↦ ω k i s) (fun i ↦ d k i s) ≤ L)
    (hβ : β ∈ Set.Ioo (0 : ℝ) (2 / L)) (hqN_ge : 1 ≤ β * (2 - β * L) / (c * Mg ^ 2)) :
    ∀ t : ℕ, 1 ≤ t →
      (∫ s, Metric.infDist (x t s) (feasibleSet Y g) ^ 2 ∂P = 0) ∧
      (∫ s, Metric.infDist (weightedAvgX t x s) (feasibleSet Y g) ^ 2 ∂P = 0) ∧
      (∫ s, |f (weightedAvgX t x s) - optVal Y f g| ∂P) ≤ (15 * Mf ^ 2 / μ) / (t : ℝ) := by
  obtain ⟨hx_feas, havg_feas⟩ :=
    rem_idealcase_feas_ae hAssump hReg hN hTraj hL hL_ge hβ hqN_ge
  obtain ⟨xStar, hxStar⟩ := hAssump.nonempty_optSet
  have hmu := hAssump.mu_pos; have hmf := hAssump.mf_pos
  have hstep : ∀ k : ℕ, 1 ≤ k →
      ∫ s, ‖v (k + 1) s - xStar‖ ^ 2 ∂P + (2 / μ) * (2 / ((k : ℝ) + 1)) *
          ∫ s, (f (Optimization.metricProj (feasibleSet Y g) (x k s)) - optVal Y f g) ∂P ≤
        (1 - 2 / ((k : ℝ) + 1)) * ∫ s, ‖v k s - xStar‖ ^ 2 ∂P +
          (4 / μ ^ 2) * (2 / ((k : ℝ) + 1)) ^ 2 * Mf ^ 2 := fun k hk ↦ by
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    have hα_nn : 0 ≤ α k := by rw [hα k]; positivity
    have hα_mul : α k * μ / 2 = 2 / ((k : ℝ) + 1) := by
      rw [hα k]; field_simp [hmu.ne', hk1_ne]; ring
    have hα_fact : α k = (2 / μ) * (2 / ((k : ℝ) + 1)) := by
      rw [hα k]; field_simp [hmu.ne', hk1_ne]; ring
    have h1_sub_nn : 0 ≤ 1 - α k * μ / 2 := by
      rw [hα_mul, sub_nonneg, div_le_one (by positivity)]; linarith
    have hint_vk1 := integrable_norm_sub_sq_of_mem_Y hAssump
      (hTraj.v_mem_Y hAssump.isClosed_Y hAssump.convex_Y (Nat.le_add_left 1 k))
      ((hTraj.v_meas (Nat.le_add_left 1 k)).mono (ℱ.le k)) xStar
    have hint_vk := integrable_norm_sub_sq_of_mem_Y hAssump
      (hTraj.v_mem_Y hAssump.isClosed_Y hAssump.convex_Y hk)
      ((hTraj.v_meas hk).mono (ℱ.le (k - 1))) xStar
    have hint_fx :=
      integrable_f_metricProj_sub_optVal_of_mem_Y hAssump ((hTraj.x_meas k).mono (ℱ.le k))
    have hae_step :
        (fun s ↦ ‖v (k + 1) s - xStar‖ ^ 2 +
            α k * (f (Optimization.metricProj (feasibleSet Y g) (x k s)) - optVal Y f g)) ≤ᵐ[P]
          fun s ↦ (1 - α k * μ / 2) * ‖v k s - xStar‖ ^ 2 + α k ^ 2 * Mf ^ 2 := by
      filter_upwards [(hx_feas k hk).1] with s hs_mem
      have hxkY := hTraj.x_mem_Y hAssump.isClosed_Y hAssump.convex_Y k s
      have hv1 : v (k + 1) s = Optimization.metricProj Y (x k s - α k • sf (x k s)) := by
        simpa only [Nat.add_sub_cancel] using hTraj.v_eq (Nat.le_add_left 1 k) s
      have hv := hAssump.lem_viter hxkY (hTraj.sf_mem hxkY) hα_nn hv1 hxStar (ρ := 1 / 2)
        (by norm_num)
      have hproj_self : Optimization.metricProj (feasibleSet Y g) (x k s) = x k s :=
        Optimization.metricProj_eq_self hs_mem
      have hx_pt := lem_xiter1_point hN hAssump.isClosed_Y hAssump.convex_Y hAssump.convexOn_g
        hAssump.hasBoundedSubgradOn_g (hTraj.feasStep hk s)
        (hTraj.v_mem_Y hAssump.isClosed_Y hAssump.convex_Y hk s) hL (hL_ge k hk s) hβ
        (mem_optSet_iff.mp hxStar).1
      have hβL : β * L < 2 := (lt_div_iff₀ hL.1).mp hβ.2
      have hsum_nn : 0 ≤ (β * (2 - β * L) / ((N : ℝ) * Mg ^ 2)) *
          ∑ i : Fin N, (posPart (g (ω k i s) (v k s))) ^ 2 :=
        mul_nonneg (div_nonneg (mul_nonneg hβ.1.le (sub_nonneg.mpr hβL.le)) (by positivity))
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hx_le : ‖x k s - xStar‖ ^ 2 ≤ ‖v k s - xStar‖ ^ 2 := by linarith
      have hx_mul := mul_le_mul_of_nonneg_left hx_le h1_sub_nn
      rw [hproj_self, sub_self, norm_zero, mul_zero] at hv
      rw [hproj_self]
      nlinarith
    have hmono := integral_mono_ae (hint_vk1.add (hint_fx.const_mul (α k)))
      ((hint_vk.const_mul (1 - α k * μ / 2)).add (integrable_const (α k ^ 2 * Mf ^ 2))) hae_step
    change (∫ s, (‖v (k + 1) s - xStar‖ ^ 2 +
        α k * (f (Optimization.metricProj (feasibleSet Y g) (x k s)) - optVal Y f g)) ∂P) ≤
      ∫ s, ((1 - α k * μ / 2) * ‖v k s - xStar‖ ^ 2 + α k ^ 2 * Mf ^ 2) ∂P at hmono
    rw [integral_add hint_vk1 (hint_fx.const_mul (α k)), integral_const_mul,
      integral_add (hint_vk.const_mul (1 - α k * μ / 2)) (integrable_const _),
      integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul] at hmono
    have hα_sq : α k ^ 2 = (4 / μ ^ 2) * (2 / ((k : ℝ) + 1)) ^ 2 := by
      rw [hα k]; field_simp [hmu.ne', hk1_ne]; ring
    rw [hα_mul, hα_sq] at hmono
    rw [hα_fact] at hmono
    exact hmono
  have htele := ideal_telescope hAssump hstep
  intro t ht
  refine ⟨(hx_feas t ht).2, (havg_feas t ht).2, ?_⟩
  have hS_pos := sumSqSucc_pos ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hv1_bd : ∫ s, ‖v 1 s - xStar‖ ^ 2 ∂P ≤ (2 * Mf / μ) ^ 2 := by
    simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using integral_mono
      (integrable_norm_sub_sq_of_mem_Y hAssump (hTraj.v_mem_Y hAssump.isClosed_Y hAssump.convex_Y
        (k := 1) le_rfl) ((hTraj.v_meas (k := 1) le_rfl).mono (ℱ.le 0)) xStar)
      (integrable_const ((2 * Mf / μ) ^ 2)) fun s ↦ pow_le_pow_left₀ (norm_nonneg _)
        (norm_sub_opt_le_of_mem hAssump (hTraj.v_mem_Y hAssump.isClosed_Y hAssump.convex_Y
          (k := 1) le_rfl s) hxStar) 2
  have hv_nn : 0 ≤ ((t : ℝ) + 1) ^ 2 / 4 * ∫ s, ‖v (t + 1) s - xStar‖ ^ 2 ∂P :=
    mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hsum_bd : (1 / μ) * ∑ k ∈ Finset.Icc 1 t, ((k : ℝ) + 1) *
        ∫ s, (f (Optimization.metricProj (feasibleSet Y g) (x k s)) - optVal Y f g) ∂P ≤
      5 * (t : ℝ) * (Mf ^ 2 / μ ^ 2) := by
    have h0 : (1 / 4) * ∫ s, ‖v 1 s - xStar‖ ^ 2 ∂P ≤ (t : ℝ) * (Mf ^ 2 / μ ^ 2) :=
      ((mul_le_mul_of_nonneg_left hv1_bd (by norm_num)).trans_eq (by ring)).trans
        (le_mul_of_one_le_left (by positivity) ht1)
    linarith [htele t ht, show (t : ℝ) * (4 / μ ^ 2 * Mf ^ 2) = 4 * (t : ℝ) * (Mf ^ 2 / μ ^ 2)
      by ring]
  have hf_sum_le : (1 / (((t : ℝ) + 1) * μ)) * ∑ k ∈ Finset.Icc 1 t, ((k : ℝ) + 1) ^ 2 *
        ∫ s, (f (Optimization.metricProj (feasibleSet Y g) (x k s)) - optVal Y f g) ∂P ≤
      (1 / μ) * ∑ k ∈ Finset.Icc 1 t, ((k : ℝ) + 1) *
        ∫ s, (f (Optimization.metricProj (feasibleSet Y g) (x k s)) - optVal Y f g) ∂P := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hnn : 0 ≤ ∫ s, (f (Optimization.metricProj (feasibleSet Y g) (x k s)) -
        optVal Y f g) ∂P := integral_nonneg fun s ↦ sub_nonneg.mpr (optVal_le_of_mem_feasibleSet
      hAssump (metricProj_feasibleSet_mem hAssump.isClosed_Y hAssump.convex_Y
        hAssump.nonempty_feasibleSet hAssump.convexOn_g _))
    have hkt : (k : ℝ) + 1 ≤ (t : ℝ) + 1 := by
      exact_mod_cast Nat.succ_le_succ (Finset.mem_Icc.mp hk).2
    have hcoef : (1 / (((t : ℝ) + 1) * μ)) * ((k : ℝ) + 1) ^ 2 ≤ (1 / μ) * ((k : ℝ) + 1) := by
      rw [show (1 / (((t : ℝ) + 1) * μ)) * ((k : ℝ) + 1) ^ 2 =
          ((k : ℝ) + 1) ^ 2 / (((t : ℝ) + 1) * μ) by ring,
        div_le_iff₀ (by positivity)]
      nlinarith [show (1 / μ) * ((k : ℝ) + 1) * (((t : ℝ) + 1) * μ) =
        ((k : ℝ) + 1) * ((t : ℝ) + 1) by field_simp [hmu.ne']]
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hcoef hnn
  have hw_ae_eq : weightedAvgW t Y g x =ᵐ[P] weightedAvgX t x := by
    have hall := ae_ball_finset_ideal (P := P) (Finset.Icc 1 t)
      fun k hk ↦ (hx_feas k (Finset.mem_Icc.mp hk).1).1
    filter_upwards [hall] with s hs
    simp only [weightedAvgW_def, weightedAvgX_def]
    exact Finset.sum_congr rfl fun k hk ↦ by rw [Optimization.metricProj_eq_self (hs k hk)]
  have hjensen : ∫ s, (f (weightedAvgW t Y g x s) - optVal Y f g) ∂P ≤
      ∑ k ∈ Finset.Icc 1 t, parWeight t k *
        ∫ s, (f (Optimization.metricProj (feasibleSet Y g) (x k s)) - optVal Y f g) ∂P := by
    have hpt : ∀ s, f (weightedAvgW t Y g x s) - optVal Y f g ≤
        ∑ k ∈ Finset.Icc 1 t, parWeight t k *
          (f (Optimization.metricProj (feasibleSet Y g) (x k s)) - optVal Y f g) := fun s ↦ by
      have hconv := hAssump.convexOn_f.map_sum_le (t := Finset.Icc 1 t)
        (w := fun k ↦ parWeight t k)
        (p := fun k ↦ Optimization.metricProj (feasibleSet Y g) (x k s))
        (fun k _ ↦ parWeight_nonneg t k) (sum_parWeight_eq_one ht) fun _ _ ↦ Set.mem_univ _
      have hsub_sum : ∑ k ∈ Finset.Icc 1 t, parWeight t k *
            (f (Optimization.metricProj (feasibleSet Y g) (x k s)) - optVal Y f g) =
          (∑ k ∈ Finset.Icc 1 t, parWeight t k *
            f (Optimization.metricProj (feasibleSet Y g) (x k s))) - optVal Y f g := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_parWeight_eq_one ht,
          one_mul]
      rw [hsub_sum]; simpa only [weightedAvgW_def, smul_eq_mul] using sub_le_sub_right hconv _
    have hint_w : Integrable (fun s ↦ f (weightedAvgW t Y g x s) - optVal Y f g) P := by
      have hmeas_w := weightedAvgW_meas (P := P) (t := t) Y g
        fun k hk ↦ (hTraj.x_meas k).mono (ℱ.le k)
      have hmem_w : ∀ s, weightedAvgW t Y g x s ∈ feasibleSet Y g := fun s ↦
        weightedAvgW_mem_feasibleSet hAssump.isClosed_Y hAssump.convex_Y
          hAssump.nonempty_feasibleSet hAssump.convexOn_g ht x s
      have hproj_w : (fun s ↦ f (weightedAvgW t Y g x s) - optVal Y f g) =
          fun s ↦ f (Optimization.metricProj (feasibleSet Y g) (weightedAvgW t Y g x s)) -
            optVal Y f g := funext fun s ↦ by rw [Optimization.metricProj_eq_self (hmem_w s)]
      rw [hproj_w]
      exact integrable_f_metricProj_sub_optVal_of_mem_Y hAssump hmeas_w
    have hint_k : ∀ k ∈ Finset.Icc 1 t,
        Integrable (fun s ↦ parWeight t k *
          (f (Optimization.metricProj (feasibleSet Y g) (x k s)) - optVal Y f g)) P :=
      fun k hk ↦ (integrable_f_metricProj_sub_optVal_of_mem_Y hAssump
        ((hTraj.x_meas k).mono (ℱ.le k))).const_mul (parWeight t k)
    have hint_sum : Integrable (fun s ↦ ∑ k ∈ Finset.Icc 1 t, parWeight t k *
        (f (Optimization.metricProj (feasibleSet Y g) (x k s)) - optVal Y f g)) P := by
      have h := integrable_finsetSum' (Finset.Icc 1 t) hint_k
      rwa [show (∑ k ∈ Finset.Icc 1 t, fun s ↦ parWeight t k *
          (f (Optimization.metricProj (feasibleSet Y g) (x k s)) - optVal Y f g)) =
        fun s ↦ ∑ k ∈ Finset.Icc 1 t, parWeight t k *
          (f (Optimization.metricProj (feasibleSet Y g) (x k s)) - optVal Y f g) from
        funext fun _ ↦ Finset.sum_apply _ _ _] at h
    have hsum : ∫ s, ∑ k ∈ Finset.Icc 1 t, parWeight t k *
          (f (Optimization.metricProj (feasibleSet Y g) (x k s)) - optVal Y f g) ∂P =
        ∑ k ∈ Finset.Icc 1 t, ∫ s, parWeight t k *
          (f (Optimization.metricProj (feasibleSet Y g) (x k s)) - optVal Y f g) ∂P := by
      simpa only [Finset.sum_apply] using integral_finsetSum (Finset.Icc 1 t) hint_k
    exact ((integral_mono hint_w hint_sum hpt).trans_eq hsum).trans_eq
      (Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _)
  have habs_eq : ∫ s, |f (weightedAvgX t x s) - optVal Y f g| ∂P =
      ∫ s, (f (weightedAvgW t Y g x s) - optVal Y f g) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hw_ae_eq, (havg_feas t ht).1] with s hweq hmem
    rw [hweq, abs_of_nonneg (sub_nonneg.mpr (optVal_le_of_mem_feasibleSet hAssump hmem))]
  have hmul_j : sumSqSucc t / (((t : ℝ) + 1) * μ) *
        ∫ s, |f (weightedAvgX t x s) - optVal Y f g| ∂P ≤
      5 * (t : ℝ) * (Mf ^ 2 / μ ^ 2) := by
    rw [habs_eq]
    have h1 : sumSqSucc t / (((t : ℝ) + 1) * μ) *
          ∫ s, (f (weightedAvgW t Y g x s) - optVal Y f g) ∂P ≤
        (1 / (((t : ℝ) + 1) * μ)) * ∑ k ∈ Finset.Icc 1 t, ((k : ℝ) + 1) ^ 2 *
          ∫ s, (f (Optimization.metricProj (feasibleSet Y g) (x k s)) - optVal Y f g) ∂P :=
      (mul_le_mul_of_nonneg_left hjensen (by positivity :
        0 ≤ sumSqSucc t / (((t : ℝ) + 1) * μ))).trans_eq (by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [parWeight_def]
          field_simp [hS_pos.ne', hmu.ne', (show (t : ℝ) + 1 ≠ 0 by positivity)])
    exact (h1.trans hf_sum_le).trans hsum_bd
  have hnn_abs : 0 ≤ ∫ s, |f (weightedAvgX t x s) - optVal Y f g| ∂P :=
    integral_nonneg fun _ ↦ abs_nonneg _
  have hS_ratio : (t : ℝ) ^ 2 / (3 * μ) ≤ sumSqSucc t / (((t : ℝ) + 1) * μ) := by
    have hr := div_le_div_of_nonneg_right (sumSqSucc_div_succ_ge t) hmu.le
    simpa only [div_div] using hr
  have hfinal := (mul_le_mul_of_nonneg_right hS_ratio hnn_abs).trans hmul_j
  rw [le_div_iff₀ ht_pos]
  have hmul_pos := mul_le_mul_of_nonneg_left hfinal (by positivity : 0 ≤ 3 * μ)
  have hlhs : 3 * μ * ((t : ℝ) ^ 2 / (3 * μ) *
      ∫ s, |f (weightedAvgX t x s) - optVal Y f g| ∂P) =
      (t : ℝ) * ((∫ s, |f (weightedAvgX t x s) - optVal Y f g| ∂P) * (t : ℝ)) := by
    field_simp [hmu.ne']
  have hrhs : 3 * μ * (5 * (t : ℝ) * (Mf ^ 2 / μ ^ 2)) = (t : ℝ) * (15 * Mf ^ 2 / μ) := by
    field_simp [hmu.ne']; ring
  rw [hlhs, hrhs] at hmul_pos
  exact le_of_mul_le_mul_left hmul_pos ht_pos

/-- Remark 3 (`q_N ≥ 1`, ideal case): almost sure feasibility after one step
(`E[dist^2(x_t, X)] = 0` and `E[dist^2(weightedAvgX t x, X)] = 0` for all `t ≥ 1`) and `O(1 / t)`
expected suboptimality for the weighted average iterates `weightedAvgX t x`. -/
theorem rem_idealcase [IsProbabilityMeasure P]
    (hAssump : IsProblemAssumption Y f g μ Mf Mg) (hReg : HasCondRegularity P ℱ Y g N ω c)
    (hN : 0 < N) (hTraj : IsParallelTraj P ℱ Y f g α β sf x v ω z d)
    (hα : ∀ k : ℕ, α k = 4 / (μ * ((k : ℝ) + 1))) (hL : L ∈ Set.Ioc (0 : ℝ) 1)
    (hL_ge : ∀ k : ℕ, 1 ≤ k → ∀ s,
      stepOverlapCoeff g (v k s) (fun i ↦ ω k i s) (fun i ↦ d k i s) ≤ L)
    (hβ : β ∈ Set.Ioo (0 : ℝ) (2 / L)) (hqN_ge : 1 ≤ β * (2 - β * L) / (c * Mg ^ 2)) :
    (∀ t : ℕ, 1 ≤ t →
      ∫ s, Metric.infDist (x t s) (feasibleSet Y g) ^ 2 ∂P = 0 ∧
      ∫ s, Metric.infDist (weightedAvgX t x s) (feasibleSet Y g) ^ 2 ∂P = 0) ∧
    (∃ C > 0, ∀ t : ℕ, 1 ≤ t →
      (∫ s, |f (weightedAvgX t x s) - optVal Y f g| ∂P) ≤ C / (t : ℝ)) := by
  have h := rem_idealcase_explicit hAssump hReg hN hTraj hα hL hL_ge hβ hqN_ge
  have hmu := hAssump.mu_pos; have hmf := hAssump.mf_pos
  exact ⟨fun t ht ↦ ⟨(h t ht).1, (h t ht).2.1⟩,
    ⟨15 * Mf ^ 2 / μ, by positivity, fun t ht ↦ (h t ht).2.2⟩⟩

end IdealCase

end Papers.arxiv_1903_02117

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zaiwei Chen, Sheng Zhang, Thinh T. Doan,
   John-Paul Clarke, Siva Theja Maguluri, "Finite-Sample Analysis of Nonlinear Stochastic
   Approximation with Applications in Reinforcement Learning", arXiv:1905.11425v7,
   https://arxiv.org/abs/1905.11425. Original paper copyright (c) 2019-2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1905_11425.StochasticApproximation
public import TauCeti.Probability.MarkovChain.Filtered.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Finite-Sample Mean-Square Error Bounds for Nonlinear Stochastic Approximation

Pathwise iterate growth and difference estimates, multi-step Markov-chain expectation bounds,
filtered conditional expectation bridges on general measurable state spaces, martingale difference
orthogonality, and finite-sample mean-square error bounds for the noisy nonlinear stochastic
approximation recursion $\theta_{k+1} = \theta_k + \alpha_k (F(X_k, \theta_k) + w_k)$.

## Main declarations

* `Papers.arxiv_1905_11425.saIter_norm_add_one_le`,
  `Papers.arxiv_1905_11425.saIter_norm_sub_le_left`,
  `Papers.arxiv_1905_11425.saIter_norm_sub_le_right`,
  `Papers.arxiv_1905_11425.saIter_init_norm_sub_sq_le`: pathwise growth and difference bounds
  for $\theta_{k_2} - \theta_{k_1}$ (Lemma 2.3).
* `Papers.arxiv_1905_11425.markovExpectation`,
  `Papers.arxiv_1905_11425.norm_markovExpectation_sub_barF_le`: $k$-step transition expectation
  and mixing-time bias bound $\|\mathbb{E}[F(X_k, \theta) \mid X_0 = x] - \bar{F}(\theta)\| \le
  2 L_1 \delta (\|\theta\| + 1)$ for $k \ge t_\delta$ (Lemma 2.2).
* `Papers.arxiv_1905_11425.saIter_stronglyMeasurable`,
  `Papers.arxiv_1905_11425.integral_inner_saIter_sub_barF_le`: $\mathcal{F}_m$-measurability of
  $\theta_m$ and filtered Markov conditioning bound on $\mathbb{E}[\langle \theta_m - \theta^*,
  F(X_{m+t}, \theta_m) - \bar{F}(\theta_m) \rangle]$ on a general measurable state space.
* `Papers.arxiv_1905_11425.saIter_term_c_bound`,
  `Papers.arxiv_1905_11425.saIter_term_b_bound`,
  `Papers.arxiv_1905_11425.saIter_one_step_mse_bound`,
  `Papers.arxiv_1905_11425.saIter_mse_bound`: discretization, Markov-bias, one-step Lyapunov
  recursion, and general finite-sample convergence bound
  (Lemmas 2.1, 2.4, 2.5 and Theorem 2.1).

## Source correspondence

Corresponds to `QLFA_Paper.tex` (`arXiv:1905.11425v7`, updated
2022-01-26, Section 2 and Appendix A):
* Theorem 2.1: `saIter_mse_bound`.
* Lemma 2.1: `saIter_term_c_bound`.
* Lemma 2.2: `norm_markovExpectation_sub_barF_le`.
* Lemma 2.3: `saIter_norm_add_one_le`, `saIter_norm_sub_le_left`, `saIter_norm_sub_le_right`.
* Lemma 2.4: `saIter_term_b_bound`.
* Lemma 2.5: `saIter_one_step_mse_bound`.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_1905_11425

/-! ### 1. Pathwise Iterate Growth and Difference Bounds (Lemma 2.3) -/

section IterateDifferenceBounds

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {d : ℕ}

private lemma exp_le_one_add_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp u ≤ 1 + 2 * u := by
  have h1 : 1 - u ≤ (Real.exp u)⁻¹ := by
    rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-u)]
  have h2 : Real.exp u * (1 - u) ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos u).le
    rwa [mul_inv_cancel₀ (Real.exp_pos u).ne'] at hmul
  have h3 : 1 ≤ (1 - u) * (1 + 2 * u) := by nlinarith
  have h4 : Real.exp u * ((1 - u) * (1 + 2 * u)) ≤ 1 + 2 * u := by
    calc Real.exp u * ((1 - u) * (1 + 2 * u)) = (Real.exp u * (1 - u)) * (1 + 2 * u) := by ring
      _ ≤ 1 * (1 + 2 * u) := mul_le_mul_of_nonneg_right h2 (by linarith)
      _ = 1 + 2 * u := one_mul _
  nlinarith [Real.exp_pos u]

private lemma norm_F_sub_barF_le
    {F : 𝒳 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L₁ : ℝ}
    (hL₁ : IsUniformLipschitzSA F L₁) {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    (x : 𝒳) (θ : EuclideanSpace ℝ (Fin d)) :
    ‖F x θ - barF F μ θ‖ ≤ 2 * (L₁ * (‖θ‖ + 1)) := by
  linarith [norm_sub_le (F x θ) (barF F μ θ), hL₁.norm_F_le x θ, hL₁.norm_barF_le (μ := μ) θ]

omit [MeasurableSpace 𝒳] in
private lemma saIter_sub_eq_sum
    (F : 𝒳 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (α : ℕ → ℝ) (w : ℕ → EuclideanSpace ℝ (Fin d))
    (θ₀ : EuclideanSpace ℝ (Fin d)) (x : ℕ → 𝒳) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    saIter F α w θ₀ x k₂ - saIter F α w θ₀ x k₁ =
      ∑ t ∈ Finset.Ico k₁ k₂, (saIter F α w θ₀ x (t + 1) - saIter F α w θ₀ x t) := by
  induction k₂, hk using Nat.le_induction with
  | base => simp
  | succ s hs ih => rw [Finset.sum_Ico_succ_top hs, ← ih]; abel

private lemma saIter_norm_add_one_le_exp_sum
    {F : 𝒳 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L₁ L₂ : ℝ}
    (hL₁ : IsUniformLipschitzSA F L₁) {α : ℕ → ℝ} (hα : ∀ k, 0 ≤ α k)
    (w : ℕ → EuclideanSpace ℝ (Fin d)) (θ₀ : EuclideanSpace ℝ (Fin d)) (x : ℕ → 𝒳)
    (hw : ∀ k, ‖w k‖ ≤ L₂ * (‖saIter F α w θ₀ x k‖ + 1)) {k₁ t : ℕ} (hk : k₁ ≤ t) :
    ‖saIter F α w θ₀ x t‖ + 1 ≤
      Real.exp ((L₁ + L₂) * ∑ j ∈ Finset.Ico k₁ t, α j) *
        (‖saIter F α w θ₀ x k₁‖ + 1) := by
  induction t, hk using Nat.le_induction with
  | base => simp
  | succ s hs ih =>
    have hFw : ‖F (x s) (saIter F α w θ₀ x s) + w s‖ ≤
        (L₁ + L₂) * (‖saIter F α w θ₀ x s‖ + 1) := by
      linarith [norm_add_le (F (x s) (saIter F α w θ₀ x s)) (w s),
        hL₁.norm_F_le (x s) (saIter F α w θ₀ x s), hw s]
    have hdiff : ‖α s • (F (x s) (saIter F α w θ₀ x s) + w s)‖ ≤
        (L₁ + L₂) * α s * (‖saIter F α w θ₀ x s‖ + 1) := by
      rw [norm_smul, Real.norm_of_nonneg (hα s)]
      nlinarith [mul_le_mul_of_nonneg_left hFw (hα s)]
    have hstep : ‖saIter F α w θ₀ x (s + 1)‖ + 1 ≤
        Real.exp ((L₁ + L₂) * α s) * (‖saIter F α w θ₀ x s‖ + 1) := by
      rw [saIter_succ]
      have htri := norm_add_le (saIter F α w θ₀ x s) (α s • (F (x s) (saIter F α w θ₀ x s) + w s))
      have hlin : ‖saIter F α w θ₀ x s + α s • (F (x s) (saIter F α w θ₀ x s) + w s)‖ + 1 ≤
          ((L₁ + L₂) * α s + 1) * (‖saIter F α w θ₀ x s‖ + 1) := by linarith
      exact hlin.trans (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (by positivity))
    calc ‖saIter F α w θ₀ x (s + 1)‖ + 1
        ≤ Real.exp ((L₁ + L₂) * α s) * (‖saIter F α w θ₀ x s‖ + 1) := hstep
      _ ≤ Real.exp ((L₁ + L₂) * α s) *
            (Real.exp ((L₁ + L₂) * ∑ j ∈ Finset.Ico k₁ s, α j) *
              (‖saIter F α w θ₀ x k₁‖ + 1)) :=
          mul_le_mul_of_nonneg_left ih (Real.exp_nonneg _)
      _ = Real.exp ((L₁ + L₂) * ∑ j ∈ Finset.Ico k₁ (s + 1), α j) *
            (‖saIter F α w θ₀ x k₁‖ + 1) := by
          rw [← mul_assoc, ← Real.exp_add, ← mul_add, Finset.sum_Ico_succ_top hs, add_comm (α s)]

/-- **Lemma 2.3 (iterate growth bound)**: with $L = L_1 + L_2$, if
$\alpha_{k_1, k_2 - 1} \le \frac{1}{4L}$, then $\|\theta_t\| + 1 \le 2(\|\theta_{k_1}\| + 1)$ for
all $t \in [k_1, k_2]$. -/
theorem saIter_norm_add_one_le
    {F : 𝒳 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L₁ L₂ : ℝ}
    (hL₁ : IsUniformLipschitzSA F L₁) (hL₂ : 0 ≤ L₂) {α : ℕ → ℝ} (hα : ∀ k, 0 ≤ α k)
    (w : ℕ → EuclideanSpace ℝ (Fin d)) (θ₀ : EuclideanSpace ℝ (Fin d)) (x : ℕ → 𝒳)
    (hw : ∀ k, ‖w k‖ ≤ L₂ * (‖saIter F α w θ₀ x k‖ + 1)) {k₁ k₂ t : ℕ}
    (hstep : stepSum α k₁ (k₂ - 1) ≤ 1 / (4 * (L₁ + L₂))) (ht : t ∈ Finset.Icc k₁ k₂) :
    ‖saIter F α w θ₀ x t‖ + 1 ≤ 2 * (‖saIter F α w θ₀ x k₁‖ + 1) := by
  have hL_pos : 0 < L₁ + L₂ := by linarith [hL₁.pos]
  rw [Finset.mem_Icc] at ht
  have hsum_le : ∑ j ∈ Finset.Ico k₁ t, α j ≤ stepSum α k₁ (k₂ - 1) := by
    rcases eq_or_lt_of_le ht.1 with rfl | hlt
    · simp [stepSum_nonneg hα]
    · have hIco : Finset.Ico k₁ t = Finset.Icc k₁ (t - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ t)]
        exact Finset.Ico_succ_right_eq_Icc k₁ (t - 1)
      rw [hIco, ← stepSum_def]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega))
        fun j _ _ ↦ hα j
  have hu0 : 0 ≤ (L₁ + L₂) * ∑ j ∈ Finset.Ico k₁ t, α j :=
    mul_nonneg hL_pos.le (Finset.sum_nonneg fun j _ ↦ hα j)
  have hu1 : (L₁ + L₂) * ∑ j ∈ Finset.Ico k₁ t, α j ≤ 1 / 4 := by
    calc (L₁ + L₂) * ∑ j ∈ Finset.Ico k₁ t, α j
        ≤ (L₁ + L₂) * stepSum α k₁ (k₂ - 1) := mul_le_mul_of_nonneg_left hsum_le hL_pos.le
      _ ≤ (L₁ + L₂) * (1 / (4 * (L₁ + L₂))) := mul_le_mul_of_nonneg_left hstep hL_pos.le
      _ = 1 / 4 := by field_simp [hL_pos.ne']
  have hexp : Real.exp ((L₁ + L₂) * ∑ j ∈ Finset.Ico k₁ t, α j) ≤ 2 := by
    linarith [exp_le_one_add_two_mul hu0 (by linarith : _ ≤ (1 : ℝ) / 2)]
  exact (saIter_norm_add_one_le_exp_sum hL₁ hα w θ₀ x hw ht.1).trans
    (mul_le_mul_of_nonneg_right hexp (by positivity))

/-- **Lemma 2.3 (left-anchored difference bound)**: for $k_1 < k_2$ with
$\alpha_{k_1, k_2 - 1} \le \frac{1}{4L}$ ($L = L_1 + L_2$),
$\|\theta_{k_2} - \theta_{k_1}\| \le 2 L \alpha_{k_1, k_2 - 1} (\|\theta_{k_1}\| + 1)$. -/
theorem saIter_norm_sub_le_left
    {F : 𝒳 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L₁ L₂ : ℝ}
    (hL₁ : IsUniformLipschitzSA F L₁) (hL₂ : 0 ≤ L₂) {α : ℕ → ℝ} (hα : ∀ k, 0 ≤ α k)
    (w : ℕ → EuclideanSpace ℝ (Fin d)) (θ₀ : EuclideanSpace ℝ (Fin d)) (x : ℕ → 𝒳)
    (hw : ∀ k, ‖w k‖ ≤ L₂ * (‖saIter F α w θ₀ x k‖ + 1)) {k₁ k₂ : ℕ}
    (hk : k₁ < k₂) (hstep : stepSum α k₁ (k₂ - 1) ≤ 1 / (4 * (L₁ + L₂))) :
    ‖saIter F α w θ₀ x k₂ - saIter F α w θ₀ x k₁‖ ≤
      2 * (L₁ + L₂) * stepSum α k₁ (k₂ - 1) * (‖saIter F α w θ₀ x k₁‖ + 1) := by
  have hL_pos : 0 < L₁ + L₂ := by linarith [hL₁.pos]
  have hIco : Finset.Ico k₁ k₂ = Finset.Icc k₁ (k₂ - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k₂)]
    exact Finset.Ico_succ_right_eq_Icc k₁ (k₂ - 1)
  calc ‖saIter F α w θ₀ x k₂ - saIter F α w θ₀ x k₁‖
      = ‖∑ t ∈ Finset.Ico k₁ k₂,
            (saIter F α w θ₀ x (t + 1) - saIter F α w θ₀ x t)‖ := by
          rw [saIter_sub_eq_sum F α w θ₀ x hk.le]
    _ ≤ ∑ t ∈ Finset.Ico k₁ k₂, ‖saIter F α w θ₀ x (t + 1) - saIter F α w θ₀ x t‖ :=
        norm_sum_le _ _
    _ ≤ ∑ t ∈ Finset.Ico k₁ k₂, (2 * (L₁ + L₂) * (‖saIter F α w θ₀ x k₁‖ + 1)) * α t := by
        refine Finset.sum_le_sum fun t ht ↦ ?_
        rw [Finset.mem_Ico] at ht
        rw [saIter_succ, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hα t)]
        have hFw : ‖F (x t) (saIter F α w θ₀ x t) + w t‖ ≤
            2 * (L₁ + L₂) * (‖saIter F α w θ₀ x k₁‖ + 1) := by
          have h1 : ‖F (x t) (saIter F α w θ₀ x t) + w t‖ ≤
              (L₁ + L₂) * (‖saIter F α w θ₀ x t‖ + 1) := by
            linarith [norm_add_le (F (x t) (saIter F α w θ₀ x t)) (w t),
              hL₁.norm_F_le (x t) (saIter F α w θ₀ x t), hw t]
          have h2 := mul_le_mul_of_nonneg_left
            (saIter_norm_add_one_le hL₁ hL₂ hα w θ₀ x hw hstep
              (Finset.mem_Icc.mpr ⟨ht.1, ht.2.le⟩)) hL_pos.le
          linarith
        nlinarith [mul_le_mul_of_nonneg_left hFw (hα t)]
    _ = 2 * (L₁ + L₂) * stepSum α k₁ (k₂ - 1) * (‖saIter F α w θ₀ x k₁‖ + 1) := by
        rw [← Finset.mul_sum, hIco, ← stepSum_def]; ring

/-- **Lemma 2.3 (right-anchored difference bound)**: for $k_1 < k_2$ with
$\alpha_{k_1, k_2 - 1} \le \frac{1}{4L}$ ($L = L_1 + L_2$),
$\|\theta_{k_2} - \theta_{k_1}\| \le 4 L \alpha_{k_1, k_2 - 1} (\|\theta_{k_2}\| + 1)$. -/
theorem saIter_norm_sub_le_right
    {F : 𝒳 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L₁ L₂ : ℝ}
    (hL₁ : IsUniformLipschitzSA F L₁) (hL₂ : 0 ≤ L₂) {α : ℕ → ℝ} (hα : ∀ k, 0 ≤ α k)
    (w : ℕ → EuclideanSpace ℝ (Fin d)) (θ₀ : EuclideanSpace ℝ (Fin d)) (x : ℕ → 𝒳)
    (hw : ∀ k, ‖w k‖ ≤ L₂ * (‖saIter F α w θ₀ x k‖ + 1)) {k₁ k₂ : ℕ}
    (hk : k₁ < k₂) (hstep : stepSum α k₁ (k₂ - 1) ≤ 1 / (4 * (L₁ + L₂))) :
    ‖saIter F α w θ₀ x k₂ - saIter F α w θ₀ x k₁‖ ≤
      4 * (L₁ + L₂) * stepSum α k₁ (k₂ - 1) * (‖saIter F α w θ₀ x k₂‖ + 1) := by
  have hL_pos : 0 < L₁ + L₂ := by linarith [hL₁.pos]
  set Δ := ‖saIter F α w θ₀ x k₂ - saIter F α w θ₀ x k₁‖
  set s := stepSum α k₁ (k₂ - 1)
  have hs0 : 0 ≤ s := stepSum_nonneg hα k₁ (k₂ - 1)
  have h1 := saIter_norm_sub_le_left hL₁ hL₂ hα w θ₀ x hw hk hstep
  have htri : ‖saIter F α w θ₀ x k₁‖ ≤ Δ + ‖saIter F α w θ₀ x k₂‖ := by
    have h := norm_add_le (saIter F α w θ₀ x k₁ - saIter F α w θ₀ x k₂) (saIter F α w θ₀ x k₂)
    rw [sub_add_cancel, norm_sub_rev] at h
    exact h
  have h2 : Δ ≤ 2 * (L₁ + L₂) * s * (Δ + ‖saIter F α w θ₀ x k₂‖ + 1) :=
    h1.trans (mul_le_mul_of_nonneg_left (by linarith)
      (mul_nonneg (mul_nonneg two_pos.le hL_pos.le) hs0))
  have hLs : 2 * (L₁ + L₂) * s ≤ 1 / 2 := by
    calc 2 * (L₁ + L₂) * s ≤ 2 * (L₁ + L₂) * (1 / (4 * (L₁ + L₂))) :=
          mul_le_mul_of_nonneg_left hstep (mul_nonneg two_pos.le hL_pos.le)
      _ = 1 / 2 := by field_simp [hL_pos.ne']; norm_num
  have h3 : 2 * (L₁ + L₂) * s * Δ ≤ (1 / 2) * Δ := mul_le_mul_of_nonneg_right hLs (norm_nonneg _)
  linarith [show 2 * (L₁ + L₂) * s * (Δ + ‖saIter F α w θ₀ x k₂‖ + 1) =
    2 * (L₁ + L₂) * s * Δ + 2 * (L₁ + L₂) * s * (‖saIter F α w θ₀ x k₂‖ + 1) by ring]

/-- Initial-segment squared deviation bound $\|\theta_K - \theta^*\|^2 \le
(\|\theta_0\| + \|\theta_0 - \theta^*\| + 1)^2$ under $\alpha_{0, K - 1} \le \frac{1}{4L}$. -/
theorem saIter_init_norm_sub_sq_le
    {F : 𝒳 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L₁ L₂ : ℝ}
    (hL₁ : IsUniformLipschitzSA F L₁) (hL₂ : 0 ≤ L₂) {α : ℕ → ℝ} (hα : ∀ k, 0 ≤ α k)
    (w : ℕ → EuclideanSpace ℝ (Fin d)) (θ₀ θStar : EuclideanSpace ℝ (Fin d)) (x : ℕ → 𝒳)
    (hw : ∀ k, ‖w k‖ ≤ L₂ * (‖saIter F α w θ₀ x k‖ + 1)) {K : ℕ}
    (hK : 0 < K) (hstep : stepSum α 0 (K - 1) ≤ 1 / (4 * (L₁ + L₂))) :
    ‖saIter F α w θ₀ x K - θStar‖ ^ 2 ≤ (‖θ₀‖ + ‖θ₀ - θStar‖ + 1) ^ 2 := by
  have hL_pos : 0 < L₁ + L₂ := by linarith [hL₁.pos]
  have h1 := saIter_norm_sub_le_left hL₁ hL₂ hα w θ₀ x hw hK hstep
  rw [saIter_zero] at h1
  have h2 : 2 * (L₁ + L₂) * stepSum α 0 (K - 1) ≤ 1 := by
    calc 2 * (L₁ + L₂) * stepSum α 0 (K - 1)
        ≤ 2 * (L₁ + L₂) * (1 / (4 * (L₁ + L₂))) :=
          mul_le_mul_of_nonneg_left hstep (mul_nonneg two_pos.le hL_pos.le)
      _ = 1 / 2 := by field_simp [hL_pos.ne']; norm_num
      _ ≤ 1 := by norm_num
  have hdiff : ‖saIter F α w θ₀ x K - θ₀‖ ≤ ‖θ₀‖ + 1 :=
    h1.trans (mul_le_of_le_one_left (by positivity) h2)
  have htri : ‖saIter F α w θ₀ x K - θStar‖ ≤ ‖θ₀‖ + ‖θ₀ - θStar‖ + 1 := by
    linarith [norm_sub_le_norm_sub_add_norm_sub (saIter F α w θ₀ x K) θ₀ θStar]
  exact pow_le_pow_left₀ (norm_nonneg _) htri 2

end IterateDifferenceBounds

/-! ### 2. Multi-Step Markov Expectation and Mixing-Time Bias Bound (Lemma 2.2) -/

section MarkovExpectationBound

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {d : ℕ}

/-- $k$-step transition expectation $\mathbb{E}[g(X_k) \mid X_0 = x] =
\int_{\mathcal{X}} g(y)\,\kappa^k(x, dy)$ for a Markov kernel $\kappa$. -/
noncomputable def markovExpectation (κ : Kernel 𝒳 𝒳) (k : ℕ)
    (g : 𝒳 → EuclideanSpace ℝ (Fin d)) (x : 𝒳) : EuclideanSpace ℝ (Fin d) :=
  ∫ y, g y ∂((κ ^ k) x)

/-- Definitional unfolding of `markovExpectation`. -/
theorem markovExpectation_def (κ : Kernel 𝒳 𝒳) (k : ℕ)
    (g : 𝒳 → EuclideanSpace ℝ (Fin d)) (x : 𝒳) :
    markovExpectation κ k g x = ∫ y, g y ∂((κ ^ k) x) := rfl

/-- Pointwise evaluation of `markovExpectation`. -/
@[simp]
theorem markovExpectation_apply (κ : Kernel 𝒳 𝒳) (k : ℕ)
    (g : 𝒳 → EuclideanSpace ℝ (Fin d)) (x : 𝒳) :
    markovExpectation κ k g x = ∫ y, g y ∂((κ ^ k) x) := rfl

/-- **Lemma 2.2**: for any $\delta > 0$, $x \in \mathcal{X}$,
$\theta \in \mathbb{R}^d$, and $k \ge t_\delta$,
$\|\mathbb{E}[F(X_k, \theta) \mid X_0 = x] - \bar{F}(\theta)\| \le
2 L_1 \delta (\|\theta\| + 1)$. -/
theorem norm_markovExpectation_sub_barF_le
    {κ : Kernel 𝒳 𝒳} [IsMarkovKernel κ] {μ : Measure 𝒳} [IsProbabilityMeasure μ] {C ρ : ℝ}
    (hMC : IsGeomErgodicChain κ μ C ρ)
    {F : 𝒳 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L₁ δ : ℝ}
    (hL₁ : IsUniformLipschitzSA F L₁) (hδ : 0 < δ)
    (θ : EuclideanSpace ℝ (Fin d)) (x : 𝒳) {k : ℕ}
    (hk : saMixingTime κ μ δ ≤ k) :
    ‖markovExpectation κ k (fun y ↦ F y θ) x - barF F μ θ‖ ≤
      2 * L₁ * δ * (‖θ‖ + 1) := by
  rw [markovExpectation_def, barF_def]
  have hnonneg : 0 ≤ 2 * (L₁ * (‖θ‖ + 1)) :=
    mul_nonneg two_pos.le (mul_nonneg hL₁.pos.le (by positivity))
  calc ‖∫ y, F y θ ∂((κ ^ k) x) - ∫ y, F y θ ∂μ‖
      ≤ 2 * (L₁ * (‖θ‖ + 1)) * saTvNorm ((κ ^ k) x) μ :=
        norm_integral_sub_integral_le_two_mul_saTvNorm
          (hL₁.measurable θ).stronglyMeasurable fun y ↦ hL₁.norm_F_le y θ
    _ ≤ 2 * (L₁ * (‖θ‖ + 1)) * δ :=
        mul_le_mul_of_nonneg_left (hMC.saTvNorm_pow_le_of_saMixingTime_le hδ hk x) hnonneg
    _ = 2 * L₁ * δ * (‖θ‖ + 1) := by ring

end MarkovExpectationBound

/-! ### 3. Filtered Markov-Chain Measurability and Conditional Expectation Bridge -/

section SubSigmaCaratheodory

private noncomputable def simpleFuncRange {Ω β : Type*} (m : MeasurableSpace Ω)
    (s : @MeasureTheory.SimpleFunc Ω m β) : Finset β := by
  let : MeasurableSpace Ω := m
  exact s.range

private lemma simpleFunc_measurableSet_fiber {Ω β : Type*} (m : MeasurableSpace Ω)
    (s : @MeasureTheory.SimpleFunc Ω m β) (v : β) :
    MeasurableSet[m] (s ⁻¹' {v}) := by
  let : MeasurableSpace Ω := m
  exact s.measurableSet_fiber v

private lemma simpleFunc_eq_sum_mul {Ω β : Type*} (m : MeasurableSpace Ω)
    (s : @MeasureTheory.SimpleFunc Ω m β) (f : Ω → β → ℝ) :
    (fun ω ↦ f ω (s ω)) =
      ∑ v ∈ simpleFuncRange m s,
        fun ω ↦ (s ⁻¹' {v}).indicator (fun _ ↦ (1 : ℝ)) ω * f ω v := by
  let : MeasurableSpace Ω := m
  ext ω
  rw [Finset.sum_apply, Finset.sum_eq_single (s ω)]
  · simp
  · intro v _ hv; simp [Set.indicator_of_notMem, Ne.symm hv]
  · intro hnot; exact absurd (MeasureTheory.SimpleFunc.mem_range_self s ω) hnot

private lemma stronglyMeasurable_caratheodory_comp
    {Ω 𝒳 : Type*} (m : MeasurableSpace Ω) [MeasurableSpace 𝒳] {d : ℕ}
    {X : Ω → 𝒳} (hX : @Measurable Ω 𝒳 m _ X)
    {G : 𝒳 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hG_meas : ∀ v, Measurable (fun x ↦ G x v)) (hG_cont : ∀ x, Continuous (G x))
    {g : Ω → EuclideanSpace ℝ (Fin d)} (hg : StronglyMeasurable[m] g)
    {C : ℝ} (hC : ∀ ω, ‖g ω‖ ≤ C) :
    StronglyMeasurable[m] (fun ω ↦ G (X ω) (g ω)) := by
  let : MeasurableSpace Ω := m
  let s : ℕ → SimpleFunc Ω (EuclideanSpace ℝ (Fin d)) := hg.approxBounded C
  let Gn : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun n ω ↦ G (X ω) (s n ω)
  have hGn_sm : ∀ n, StronglyMeasurable (Gn n) := by
    intro n
    have heq : Gn n = ∑ v ∈ (s n).range, ((s n) ⁻¹' {v}).indicator (fun ω ↦ G (X ω) v) := by
      ext ω
      rw [Finset.sum_apply, Finset.sum_eq_single (s n ω)]
      · simp [Gn]
      · intro v _ hv; simp [Set.indicator_of_notMem, Ne.symm hv]
      · intro hnot; exact absurd (SimpleFunc.mem_range_self (s n) ω) hnot
    rw [heq]
    exact Finset.stronglyMeasurable_sum _ fun v _ ↦
      ((hG_meas v).comp hX).stronglyMeasurable.indicator ((s n).measurableSet_fiber v)
  refine stronglyMeasurable_of_tendsto atTop hGn_sm (tendsto_pi_nhds.mpr fun ω ↦ ?_)
  exact ((hG_cont (X ω)).continuousAt.tendsto).comp (hg.tendsto_approxBounded_of_norm_le (hC ω))

end SubSigmaCaratheodory

section FilteredMarkovBridge

variable {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
  {prob : Measure Ω} {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
  {X : ℕ → Ω → 𝒳} {d : ℕ}

private lemma continuous_F_apply
    {F : 𝒳 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L₁ : ℝ}
    (hL₁ : IsUniformLipschitzSA F L₁) (y : 𝒳) : Continuous (F y) := by
  refine Metric.continuous_iff.mpr fun θ ε hε ↦ ⟨ε / L₁, div_pos hε hL₁.pos, fun θ' hθ' ↦ ?_⟩
  rw [dist_eq_norm] at hθ' ⊢
  calc ‖F y θ' - F y θ‖ ≤ L₁ * ‖θ' - θ‖ := hL₁.norm_sub_le y θ' θ
    _ < L₁ * (ε / L₁) := mul_lt_mul_of_pos_left hθ' hL₁.pos
    _ = ε := mul_div_cancel₀ ε hL₁.pos.ne'

private lemma continuous_markovExpectation_F
    {κ : Kernel 𝒳 𝒳} [IsMarkovKernel κ]
    {F : 𝒳 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L₁ : ℝ}
    (hL₁ : IsUniformLipschitzSA F L₁) (t : ℕ) (x : 𝒳) :
    Continuous (fun θ ↦ markovExpectation κ t (fun y ↦ F y θ) x) := by
  refine Metric.continuous_iff.mpr fun θ ε hε ↦ ⟨ε / L₁, div_pos hε hL₁.pos, fun θ' hθ' ↦ ?_⟩
  rw [dist_eq_norm] at hθ' ⊢
  have hle : ‖markovExpectation κ t (fun y ↦ F y θ') x -
      markovExpectation κ t (fun y ↦ F y θ) x‖ ≤ L₁ * ‖θ' - θ‖ := by
    rw [markovExpectation_def, markovExpectation_def,
      ← integral_sub (hL₁.integrable _ _) (hL₁.integrable _ _)]
    calc ‖∫ y, F y θ' - F y θ ∂((κ ^ t) x)‖
        ≤ ∫ y, ‖F y θ' - F y θ‖ ∂((κ ^ t) x) := norm_integral_le_integral_norm _
      _ ≤ ∫ _y, L₁ * ‖θ' - θ‖ ∂((κ ^ t) x) :=
          integral_mono ((hL₁.integrable _ _).sub (hL₁.integrable _ _)).norm
            (integrable_const _) fun y ↦ hL₁.norm_sub_le y θ' θ
      _ = L₁ * ‖θ' - θ‖ := by simp
  calc ‖markovExpectation κ t (fun y ↦ F y θ') x -
        markovExpectation κ t (fun y ↦ F y θ) x‖ ≤ L₁ * ‖θ' - θ‖ := hle
    _ < L₁ * (ε / L₁) := mul_lt_mul_of_pos_left hθ' hL₁.pos
    _ = ε := mul_div_cancel₀ ε hL₁.pos.ne'

private lemma saIter_norm_le_const
    {F : 𝒳 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L₁ L₂ : ℝ}
    (hL₁ : IsUniformLipschitzSA F L₁) (hL₂ : 0 ≤ L₂)
    (α : ℕ → ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : ℕ → EuclideanSpace ℝ (Fin d)) (x : ℕ → 𝒳),
      (∀ k, ‖w k‖ ≤ L₂ * (‖saIter F α w θ₀ x k‖ + 1)) →
      ‖saIter F α w θ₀ x m‖ ≤ C := by
  have hL_nn : 0 ≤ L₁ + L₂ := by linarith [hL₁.pos]
  induction m with
  | zero => exact ⟨‖θ₀‖, norm_nonneg _, fun _ _ _ ↦ by simp⟩
  | succ k ih =>
    obtain ⟨C, hC0, hC⟩ := ih
    refine ⟨C + |α k| * ((L₁ + L₂) * (C + 1)), by positivity, fun w x hw ↦ ?_⟩
    rw [saIter_succ]
    have h1 := hC w x hw
    have hFw : ‖F (x k) (saIter F α w θ₀ x k) + w k‖ ≤ (L₁ + L₂) * (C + 1) := by
      have h0 : ‖F (x k) (saIter F α w θ₀ x k) + w k‖ ≤
          (L₁ + L₂) * (‖saIter F α w θ₀ x k‖ + 1) := by
        linarith [norm_add_le (F (x k) (saIter F α w θ₀ x k)) (w k),
          hL₁.norm_F_le (x k) (saIter F α w θ₀ x k), hw k]
      exact h0.trans (mul_le_mul_of_nonneg_left (by linarith) hL_nn)
    calc ‖saIter F α w θ₀ x k + α k • (F (x k) (saIter F α w θ₀ x k) + w k)‖
        ≤ ‖saIter F α w θ₀ x k‖ + |α k| * ‖F (x k) (saIter F α w θ₀ x k) + w k‖ := by
          have htri := norm_add_le (saIter F α w θ₀ x k)
            (α k • (F (x k) (saIter F α w θ₀ x k) + w k))
          rw [norm_smul, Real.norm_eq_abs] at htri
          exact htri
      _ ≤ C + |α k| * ((L₁ + L₂) * (C + 1)) := by gcongr

private lemma stronglyMeasurable_F_comp_of_bound
    {F : 𝒳 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L₁ : ℝ}
    (hL₁ : IsUniformLipschitzSA F L₁) (hX : Adapted ℱ X) {m j : ℕ}
    {g : Ω → EuclideanSpace ℝ (Fin d)} (hg : StronglyMeasurable[ℱ m] g)
    {C : ℝ} (hC : ∀ ω, ‖g ω‖ ≤ C) :
    StronglyMeasurable[ℱ (max j m)] (fun ω ↦ F (X j ω) (g ω)) :=
  stronglyMeasurable_caratheodory_comp (ℱ (max j m))
    ((hX j).mono (ℱ.mono (le_max_left j m)) le_rfl)
    hL₁.measurable (continuous_F_apply hL₁)
    (hg.mono (ℱ.mono (le_max_right j m))) hC

private lemma stronglyMeasurable_markovExpectation_comp
    {κ : Kernel 𝒳 𝒳} [IsMarkovKernel κ]
    {F : 𝒳 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L₁ : ℝ}
    (hL₁ : IsUniformLipschitzSA F L₁) (hX : Adapted ℱ X) {m t : ℕ}
    {g : Ω → EuclideanSpace ℝ (Fin d)} (hg : StronglyMeasurable[ℱ m] g)
    {C : ℝ} (hC : ∀ ω, ‖g ω‖ ≤ C) :
    StronglyMeasurable[ℱ m] (fun ω ↦ markovExpectation κ t (fun y ↦ F y (g ω)) (X m ω)) :=
  stronglyMeasurable_caratheodory_comp (ℱ m) (hX m)
    (fun v ↦ ((hL₁.measurable v).stronglyMeasurable.integral_kernel (κ := κ ^ t)).measurable)
    (continuous_markovExpectation_F hL₁ t) hg hC

/-- Every iterate $\theta_m$ of `saIter` is $\mathcal{F}_m$-strongly measurable when `X` is
adapted to `ℱ`, $F$ satisfies `IsUniformLipschitzSA`, and $w$ satisfies `IsMartingaleDiffNoise`.
-/
theorem saIter_stronglyMeasurable
    {F : 𝒳 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L₁ L₂ : ℝ}
    (hL₁ : IsUniformLipschitzSA F L₁) (hX : Adapted ℱ X) (α : ℕ → ℝ)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (θ₀ : EuclideanSpace ℝ (Fin d))
    (hW : IsMartingaleDiffNoise ℱ prob F α w θ₀ X L₂) (m : ℕ) :
    StronglyMeasurable[ℱ m] (fun ω ↦ saIter F α (fun n ↦ w n ω) θ₀ (fun n ↦ X n ω) m) := by
  induction m with
  | zero =>
    simpa [saIter_zero] using
      (stronglyMeasurable_const : StronglyMeasurable[ℱ 0] (fun _ : Ω ↦ θ₀))
  | succ k ih =>
    obtain ⟨C, _, hC⟩ := saIter_norm_le_const hL₁ hW.1 α θ₀ k
    have hFk := stronglyMeasurable_F_comp_of_bound hL₁ hX (j := k) (m := k) ih
      fun ω ↦ hC _ _ fun n ↦ hW.2.2.2 n ω
    rw [max_self] at hFk
    have hFw : StronglyMeasurable[ℱ (k + 1)]
        (fun ω ↦ F (X k ω) (saIter F α (fun n ↦ w n ω) θ₀ (fun n ↦ X n ω) k) + w k ω) :=
      (hFk.mono (ℱ.mono (Nat.le_succ k))).add (hW.2.1 k)
    simp only [saIter_succ]
    exact (ih.mono (ℱ.mono (Nat.le_succ k))).add (hFw.const_smul (α k))

private lemma saIter_integrable_norm_sub_sq [IsProbabilityMeasure prob]
    {F : 𝒳 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L₁ L₂ : ℝ}
    (hL₁ : IsUniformLipschitzSA F L₁) (hX : Adapted ℱ X) (α : ℕ → ℝ)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (θ₀ θStar : EuclideanSpace ℝ (Fin d))
    (hW : IsMartingaleDiffNoise ℱ prob F α w θ₀ X L₂) (m : ℕ) :
    Integrable
      (fun ω ↦ ‖saIter F α (fun n ↦ w n ω) θ₀ (fun n ↦ X n ω) m - θStar‖ ^ 2) prob := by
  obtain ⟨C, _, hC⟩ := saIter_norm_le_const hL₁ hW.1 α θ₀ m
  have hsm : StronglyMeasurable
      (fun ω ↦ saIter F α (fun n ↦ w n ω) θ₀ (fun n ↦ X n ω) m) :=
    (saIter_stronglyMeasurable hL₁ hX α θ₀ hW m).mono (ℱ.le m)
  refine Integrable.of_bound ((hsm.sub stronglyMeasurable_const).norm.pow 2).aestronglyMeasurable
    ((C + ‖θStar‖) ^ 2) (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((norm_sub_le _ _).trans (add_le_add_left (hC _ _ fun n ↦ hW.2.2.2 n ω) _)) 2

end FilteredMarkovBridge

section FilteredMarkovCorrelation

variable {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
  {prob : Measure Ω} [IsProbabilityMeasure prob]
  {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
  {X : ℕ → Ω → 𝒳} {d : ℕ}

/-- Conditional Markov-chain correlation bound: for $t \ge t_\delta$,
$\mathbb{E}[\langle \theta_m - \theta^*, F(X_{m+t}, \theta_m) - \bar{F}(\theta_m) \rangle] \le
2 L_1 \delta\,\mathbb{E}[\|\theta_m - \theta^*\|(\|\theta_m\| + 1)]$. -/
theorem integral_inner_saIter_sub_barF_le
    {κ : Kernel 𝒳 𝒳} [IsMarkovKernel κ]
    (hMC_proc : TauCeti.Probability.IsMarkovChain ℱ X κ prob)
    {F : 𝒳 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L₁ L₂ : ℝ}
    (hL₁ : IsUniformLipschitzSA F L₁) {μ : Measure 𝒳} [IsProbabilityMeasure μ] {C ρ : ℝ}
    (hMC : IsGeomErgodicChain κ μ C ρ) (α : ℕ → ℝ)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (θ₀ θStar : EuclideanSpace ℝ (Fin d))
    (hW : IsMartingaleDiffNoise ℱ prob F α w θ₀ X L₂)
    {δ : ℝ} (hδ : 0 < δ) (m t : ℕ) (ht : saMixingTime κ μ δ ≤ t) :
    ∫ ω, ⟪saIter F α (fun n ↦ w n ω) θ₀ (fun n ↦ X n ω) m - θStar,
          F (X (m + t) ω) (saIter F α (fun n ↦ w n ω) θ₀ (fun n ↦ X n ω) m) -
            barF F μ (saIter F α (fun n ↦ w n ω) θ₀ (fun n ↦ X n ω) m)⟫_ℝ ∂prob ≤
      2 * L₁ * δ * ∫ ω, ‖saIter F α (fun n ↦ w n ω) θ₀ (fun n ↦ X n ω) m - θStar‖ *
            (‖saIter F α (fun n ↦ w n ω) θ₀ (fun n ↦ X n ω) m‖ + 1) ∂prob := by
  have hL₁0 : 0 ≤ L₁ := hL₁.pos.le
  have hδ0 : 0 ≤ δ := hδ.le
  let θ : Ω → EuclideanSpace ℝ (Fin d) :=
    fun ω ↦ saIter F α (fun n ↦ w n ω) θ₀ (fun n ↦ X n ω) m
  have hθ_sm : StronglyMeasurable[ℱ m] θ :=
    saIter_stronglyMeasurable hL₁ hMC_proc.adapted α θ₀ hW m
  obtain ⟨Cm, hCm0, hCm⟩ := saIter_norm_le_const hL₁ hW.1 α θ₀ m
  have hθ_bd : ∀ ω, ‖θ ω‖ ≤ Cm := fun ω ↦ hCm _ _ fun n ↦ hW.2.2.2 n ω
  have hdiff_bd : ∀ ω, ‖θ ω - θStar‖ ≤ Cm + ‖θStar‖ := fun ω ↦
    (norm_sub_le _ _).trans (add_le_add_left (hθ_bd ω) _)
  have hbarF_sm : StronglyMeasurable[ℱ m] (fun ω ↦ barF F μ (θ ω)) :=
    hL₁.continuous_barF.comp_stronglyMeasurable hθ_sm
  have hM_sm : StronglyMeasurable[ℱ m]
      (fun ω ↦ markovExpectation κ t (fun y ↦ F y (θ ω)) (X m ω)) :=
    stronglyMeasurable_markovExpectation_comp hL₁ hMC_proc.adapted hθ_sm hθ_bd
  have hM_norm_le : ∀ (z : 𝒳) (θ' : EuclideanSpace ℝ (Fin d)),
      ‖markovExpectation κ t (fun y ↦ F y θ') z‖ ≤ L₁ * (‖θ'‖ + 1) := by
    intro z θ'
    rw [markovExpectation_def]
    calc ‖∫ y, F y θ' ∂((κ ^ t) z)‖ ≤ ∫ y, ‖F y θ'‖ ∂((κ ^ t) z) := norm_integral_le_integral_norm _
      _ ≤ ∫ _y, L₁ * (‖θ'‖ + 1) ∂((κ ^ t) z) :=
          integral_mono (hL₁.integrable _ θ').norm (integrable_const _) fun y ↦ hL₁.norm_F_le y θ'
      _ = L₁ * (‖θ'‖ + 1) := by simp
  let lhsFn : Ω → ℝ := fun ω ↦ ⟪θ ω - θStar, F (X (m + t) ω) (θ ω) - barF F μ (θ ω)⟫_ℝ
  let rhsFn : Ω → ℝ := fun ω ↦
    ⟪θ ω - θStar, markovExpectation κ t (fun y ↦ F y (θ ω)) (X m ω) - barF F μ (θ ω)⟫_ℝ
  have hrhs_int : Integrable rhsFn prob := by
    have hsm : StronglyMeasurable rhsFn :=
      ((hθ_sm.sub stronglyMeasurable_const).inner (hM_sm.sub hbarF_sm)).mono (ℱ.le m)
    refine Integrable.of_bound hsm.aestronglyMeasurable
      ((Cm + ‖θStar‖) * (2 * L₁ * δ * (Cm + 1))) (Eventually.of_forall fun ω ↦ ?_)
    refine (norm_inner_le_norm _ _).trans
      (mul_le_mul (hdiff_bd ω) ?_ (norm_nonneg _) (by positivity))
    exact (norm_markovExpectation_sub_barF_le hMC hL₁ hδ (θ ω) (X m ω) ht).trans
      (mul_le_mul_of_nonneg_left (by linarith [hθ_bd ω]) (by positivity))
  let s : ℕ → @MeasureTheory.SimpleFunc Ω (ℱ m) (EuclideanSpace ℝ (Fin d)) :=
    hθ_sm.approxBounded Cm
  let lhsN : ℕ → Ω → ℝ :=
    fun n ω ↦ ⟪s n ω - θStar, F (X (m + t) ω) (s n ω) - barF F μ (s n ω)⟫_ℝ
  let rhsN : ℕ → Ω → ℝ := fun n ω ↦
    ⟪s n ω - θStar, markovExpectation κ t (fun y ↦ F y (s n ω)) (X m ω) - barF F μ (s n ω)⟫_ℝ
  have hs_bd : ∀ n ω, ‖s n ω‖ ≤ Cm := fun n ω ↦ hθ_sm.norm_approxBounded_le hCm0 n ω
  let C_unif : ℝ := (Cm + ‖θStar‖) * (2 * (L₁ * (Cm + 1)))
  have hlhs_int_eq : ∀ n, ∫ ω, lhsN n ω ∂prob = ∫ ω, rhsN n ω ∂prob := by
    intro n
    have hlhs_decomp :
        (fun ω ↦ ⟪s n ω - θStar, F (X (m + t) ω) (s n ω) - barF F μ (s n ω)⟫_ℝ) =
          fun ω ↦ ∑ v ∈ simpleFuncRange (ℱ m) (s n),
            (s n ⁻¹' {v}).indicator (fun _ ↦ (1 : ℝ)) ω *
              ⟪v - θStar, F (X (m + t) ω) v - barF F μ v⟫_ℝ := by
      ext ω
      simpa [Finset.sum_apply] using congr_fun
        (simpleFunc_eq_sum_mul (ℱ m) (s n)
          (fun ω v ↦ ⟪v - θStar, F (X (m + t) ω) v - barF F μ v⟫_ℝ)) ω
    have hrhs_decomp :
        (fun ω ↦ ⟪s n ω - θStar,
          markovExpectation κ t (fun y ↦ F y (s n ω)) (X m ω) - barF F μ (s n ω)⟫_ℝ) =
          fun ω ↦ ∑ v ∈ simpleFuncRange (ℱ m) (s n),
            (s n ⁻¹' {v}).indicator (fun _ ↦ (1 : ℝ)) ω *
              ⟪v - θStar, markovExpectation κ t (fun y ↦ F y v) (X m ω) - barF F μ v⟫_ℝ := by
      ext ω
      simpa [Finset.sum_apply] using congr_fun
        (simpleFunc_eq_sum_mul (ℱ m) (s n)
          (fun ω v ↦ ⟪v - θStar, markovExpectation κ t (fun y ↦ F y v) (X m ω) - barF F μ v⟫_ℝ)) ω
    have hXmt : Measurable (X (m + t)) := (hMC_proc.adapted (m + t)).mono (ℱ.le (m + t)) le_rfl
    have hXm : Measurable (X m) := (hMC_proc.adapted m).mono (ℱ.le m) le_rfl
    have hterm_l : ∀ v ∈ simpleFuncRange (ℱ m) (s n), Integrable
        (fun ω ↦ (s n ⁻¹' {v}).indicator (fun _ ↦ (1 : ℝ)) ω *
          ⟪v - θStar, F (X (m + t) ω) v - barF F μ v⟫_ℝ) prob := by
      intro v _
      have hind : StronglyMeasurable ((s n ⁻¹' {v}).indicator (fun _ : Ω ↦ (1 : ℝ))) :=
        stronglyMeasurable_const.indicator (ℱ.le m _ (simpleFunc_measurableSet_fiber (ℱ m) (s n) v))
      have hgv : StronglyMeasurable (fun ω ↦ ⟪v - θStar, F (X (m + t) ω) v - barF F μ v⟫_ℝ) :=
        ((continuous_const.inner (continuous_id.sub continuous_const)).measurable.comp
          ((hL₁.measurable v).comp hXmt)).stronglyMeasurable
      refine Integrable.of_bound (hind.mul hgv).aestronglyMeasurable
        (‖v - θStar‖ * (2 * (L₁ * (‖v‖ + 1)))) (Eventually.of_forall fun ω ↦ ?_)
      rw [norm_mul]
      have h1 : ‖(s n ⁻¹' {v}).indicator (fun _ ↦ (1 : ℝ)) ω‖ ≤ 1 := by
        by_cases hω : ω ∈ s n ⁻¹' {v} <;> simp [hω]
      have h2 : ‖⟪v - θStar, F (X (m + t) ω) v - barF F μ v⟫_ℝ‖ ≤
          ‖v - θStar‖ * (2 * (L₁ * (‖v‖ + 1))) :=
        (norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (norm_F_sub_barF_le hL₁ (X (m + t) ω) v) (norm_nonneg _))
      exact (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hterm_r : ∀ v ∈ simpleFuncRange (ℱ m) (s n), Integrable
        (fun ω ↦ (s n ⁻¹' {v}).indicator (fun _ ↦ (1 : ℝ)) ω *
          ⟪v - θStar, markovExpectation κ t (fun y ↦ F y v) (X m ω) - barF F μ v⟫_ℝ) prob := by
      intro v _
      have hind : StronglyMeasurable ((s n ⁻¹' {v}).indicator (fun _ : Ω ↦ (1 : ℝ))) :=
        stronglyMeasurable_const.indicator (ℱ.le m _ (simpleFunc_measurableSet_fiber (ℱ m) (s n) v))
      have hker : StronglyMeasurable (fun x ↦ markovExpectation κ t (fun y ↦ F y v) x) := by
        simpa only [markovExpectation_def] using
          ((hL₁.measurable v).stronglyMeasurable.integral_kernel (κ := κ ^ t))
      have hgm : StronglyMeasurable
          (fun ω ↦ ⟪v - θStar,
            markovExpectation κ t (fun y ↦ F y v) (X m ω) - barF F μ v⟫_ℝ) :=
        ((continuous_const.inner
          (continuous_id.sub continuous_const)).stronglyMeasurable).comp_measurable
            (hker.measurable.comp hXm)
      refine Integrable.of_bound (hind.mul hgm).aestronglyMeasurable
        (‖v - θStar‖ * (2 * (L₁ * (‖v‖ + 1)))) (Eventually.of_forall fun ω ↦ ?_)
      rw [norm_mul]
      have h1 : ‖(s n ⁻¹' {v}).indicator (fun _ ↦ (1 : ℝ)) ω‖ ≤ 1 := by
        by_cases hω : ω ∈ s n ⁻¹' {v} <;> simp [hω]
      have h2 : ‖⟪v - θStar,
          markovExpectation κ t (fun y ↦ F y v) (X m ω) - barF F μ v⟫_ℝ‖ ≤
          ‖v - θStar‖ * (2 * (L₁ * (‖v‖ + 1))) := by
        refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        linarith [norm_sub_le (markovExpectation κ t (fun y ↦ F y v) (X m ω)) (barF F μ v),
          hM_norm_le (X m ω) v, hL₁.norm_barF_le (μ := μ) v]
      exact (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    change ∫ ω, (fun ω v ↦ ⟪v - θStar, F (X (m + t) ω) v - barF F μ v⟫_ℝ) ω (s n ω) ∂prob =
      ∫ ω, (fun ω v ↦ ⟪v - θStar,
        markovExpectation κ t (fun y ↦ F y v) (X m ω) - barF F μ v⟫_ℝ) ω (s n ω) ∂prob
    rw [hlhs_decomp, hrhs_decomp]
    rw [integral_finsetSum _ hterm_l, integral_finsetSum _ hterm_r]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    let ind : Ω → ℝ := (s n ⁻¹' {v}).indicator (fun _ ↦ (1 : ℝ))
    have hind_sm : StronglyMeasurable[ℱ m] ind :=
      stronglyMeasurable_const.indicator (simpleFunc_measurableSet_fiber (ℱ m) (s n) v)
    let gv : 𝒳 → ℝ := fun y ↦ ⟪v - θStar, F y v - barF F μ v⟫_ℝ
    have hgv_meas : Measurable gv :=
      (continuous_const.inner (continuous_id.sub continuous_const)).measurable.comp
        (hL₁.measurable v)
    have hgv_bd : ∃ B : ℝ, ∀ y, ‖gv y‖ ≤ B :=
      ⟨‖v - θStar‖ * (2 * (L₁ * (‖v‖ + 1))), fun y ↦ (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (norm_F_sub_barF_le hL₁ y v) (norm_nonneg _))⟩
    have hgv_int : Integrable (fun ω ↦ gv (X (m + t) ω)) prob := by
      obtain ⟨B, hB⟩ := hgv_bd
      exact Integrable.of_bound (hgv_meas.comp hXmt).stronglyMeasurable.aestronglyMeasurable
        B (Eventually.of_forall fun ω ↦ hB (X (m + t) ω))
    have hmul := condExp_mul_of_stronglyMeasurable_left hind_sm (hterm_l v hv) hgv_int
    have hce_mc := hMC_proc.condExp_add m t hgv_meas hgv_bd
    have hker_eq : ∀ x₀ : 𝒳, ∫ y, gv y ∂((κ ^ t) x₀) =
        ⟪v - θStar, markovExpectation κ t (fun y ↦ F y v) x₀ - barF F μ v⟫_ℝ := by
      intro x₀
      have hint_sub : Integrable (fun y ↦ F y v - barF F μ v) ((κ ^ t) x₀) :=
        (hL₁.integrable _ v).sub (integrable_const _)
      have hcomm := (innerSL ℝ (v - θStar)).integral_comp_comm hint_sub
      simp only [innerSL_apply_apply] at hcomm
      rw [hcomm, integral_sub (hL₁.integrable _ v) (integrable_const _), integral_const]
      simp
    calc ∫ ω, ind ω * gv (X (m + t) ω) ∂prob
        = ∫ ω, prob[fun ω' ↦ ind ω' * gv (X (m + t) ω') | ℱ m] ω ∂prob :=
          (integral_condExp (ℱ.le m)).symm
      _ = ∫ ω, ind ω *
            ⟪v - θStar, markovExpectation κ t (fun y ↦ F y v) (X m ω) - barF F μ v⟫_ℝ ∂prob := by
          refine integral_congr_ae ?_
          filter_upwards [hmul, hce_mc] with ω hω1 hω2
          have hω1' : prob[fun ω' ↦ ind ω' * gv (X (m + t) ω') | ℱ m] ω =
              ind ω * prob[fun ω' ↦ gv (X (m + t) ω') | ℱ m] ω := hω1
          rw [hω1', hω2, hker_eq]
  have hlhs_tend : Tendsto (fun n ↦ ∫ ω, lhsN n ω ∂prob) atTop (𝓝 (∫ ω, lhsFn ω ∂prob)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ C_unif) ?_ (integrable_const _)
      (fun n ↦ Eventually.of_forall fun ω ↦ ?_)
      (Eventually.of_forall fun ω ↦ ?_)
    · intro n
      have hF_sn := (stronglyMeasurable_F_comp_of_bound hL₁ hMC_proc.adapted (j := m + t) (m := m)
        (s n).stronglyMeasurable (hs_bd n)).mono (ℱ.le (max (m + t) m))
      have hbar_sn := ((hL₁.continuous_barF (μ := μ)).comp_stronglyMeasurable
        (s n).stronglyMeasurable).mono (ℱ.le m)
      exact ((((s n).stronglyMeasurable.mono (ℱ.le m)).sub stronglyMeasurable_const).inner
        (hF_sn.sub hbar_sn)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, ← Real.norm_eq_abs]
      have h1 : ‖s n ω - θStar‖ ≤ Cm + ‖θStar‖ :=
        (norm_sub_le _ _).trans (add_le_add_left (hs_bd n ω) _)
      have h2 : ‖F (X (m + t) ω) (s n ω) - barF F μ (s n ω)‖ ≤ 2 * (L₁ * (Cm + 1)) :=
        (norm_F_sub_barF_le hL₁ (X (m + t) ω) _).trans
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add_left (hs_bd n ω) 1)
            hL₁0) two_pos.le)
      exact (norm_inner_le_norm _ _).trans (mul_le_mul h1 h2 (norm_nonneg _) (by positivity))
    · have hts := hθ_sm.tendsto_approxBounded_of_norm_le (hθ_bd ω)
      exact ((hts.sub tendsto_const_nhds).inner
        (((continuous_F_apply hL₁ (X (m + t) ω)).continuousAt.tendsto.comp hts).sub
          ((hL₁.continuous_barF (μ := μ)).continuousAt.tendsto.comp hts)))
  have hrhs_tend : Tendsto (fun n ↦ ∫ ω, rhsN n ω ∂prob) atTop (𝓝 (∫ ω, rhsFn ω ∂prob)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ C_unif) ?_ (integrable_const _)
      (fun n ↦ Eventually.of_forall fun ω ↦ ?_)
      (Eventually.of_forall fun ω ↦ ?_)
    · intro n
      have hM_sn := (stronglyMeasurable_markovExpectation_comp (κ := κ) (t := t) hL₁
        hMC_proc.adapted (s n).stronglyMeasurable (hs_bd n)).mono (ℱ.le m)
      have hbar_sn := ((hL₁.continuous_barF (μ := μ)).comp_stronglyMeasurable
        (s n).stronglyMeasurable).mono (ℱ.le m)
      exact ((((s n).stronglyMeasurable.mono (ℱ.le m)).sub stronglyMeasurable_const).inner
        (hM_sn.sub hbar_sn)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, ← Real.norm_eq_abs]
      have h1 : ‖s n ω - θStar‖ ≤ Cm + ‖θStar‖ :=
        (norm_sub_le _ _).trans (add_le_add_left (hs_bd n ω) _)
      have h2 : ‖markovExpectation κ t (fun y ↦ F y (s n ω)) (X m ω) - barF F μ (s n ω)‖ ≤
          2 * (L₁ * (Cm + 1)) := by
        have hM := (hM_norm_le (X m ω) (s n ω)).trans
          (mul_le_mul_of_nonneg_left (add_le_add_left (hs_bd n ω) 1) hL₁0)
        have hb := (hL₁.norm_barF_le (μ := μ) (s n ω)).trans
          (mul_le_mul_of_nonneg_left (add_le_add_left (hs_bd n ω) 1) hL₁0)
        linarith [norm_sub_le (markovExpectation κ t (fun y ↦ F y (s n ω)) (X m ω))
          (barF F μ (s n ω))]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul h1 h2 (norm_nonneg _) (by positivity))
    · have hts := hθ_sm.tendsto_approxBounded_of_norm_le (hθ_bd ω)
      have htM :=
        ((continuous_markovExpectation_F (κ := κ) hL₁ t (X m ω)).continuousAt.tendsto).comp hts
      exact ((hts.sub tendsto_const_nhds).inner
        (htM.sub ((hL₁.continuous_barF (μ := μ)).continuousAt.tendsto.comp hts)))
  have hlim_eq : ∫ ω, lhsFn ω ∂prob = ∫ ω, rhsFn ω ∂prob :=
    tendsto_nhds_unique hlhs_tend (by simpa only [hlhs_int_eq] using hrhs_tend)
  have hrhs_bound_int : Integrable (fun ω ↦ 2 * L₁ * δ * (‖θ ω - θStar‖ * (‖θ ω‖ + 1))) prob := by
    have hsm : StronglyMeasurable (fun ω ↦ 2 * L₁ * δ * (‖θ ω - θStar‖ * (‖θ ω‖ + 1))) :=
      (((hθ_sm.mono (ℱ.le m)).sub stronglyMeasurable_const).norm.mul
        ((hθ_sm.mono (ℱ.le m)).norm.add stronglyMeasurable_const)).const_mul _
    refine Integrable.of_bound hsm.aestronglyMeasurable
      (2 * L₁ * δ * ((Cm + ‖θStar‖) * (Cm + 1))) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hdiff_bd ω) (by linarith [hθ_bd ω]) (by positivity) (by positivity))
      (by positivity)
  calc ∫ ω, lhsFn ω ∂prob = ∫ ω, rhsFn ω ∂prob := hlim_eq
    _ ≤ ∫ ω, 2 * L₁ * δ * (‖θ ω - θStar‖ * (‖θ ω‖ + 1)) ∂prob := by
        refine integral_mono hrhs_int hrhs_bound_int fun ω ↦ ?_
        have h1 : rhsFn ω ≤ ‖θ ω - θStar‖ * (2 * L₁ * δ * (‖θ ω‖ + 1)) :=
          (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
            (norm_markovExpectation_sub_barF_le hMC hL₁ hδ (θ ω) (X m ω) ht) (norm_nonneg _))
        linarith
    _ = 2 * L₁ * δ * ∫ ω, ‖θ ω - θStar‖ * (‖θ ω‖ + 1) ∂prob := integral_const_mul _ _

end FilteredMarkovCorrelation

/-! ### 4. Error Term Bounds and Theorem 2.1 -/

section DiscretizationBound

variable {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
  {prob : Measure Ω} [IsProbabilityMeasure prob]
  {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
  {X : ℕ → Ω → 𝒳} {d : ℕ}

private lemma norm_add_one_sq_le_two_mul {θ θStar : EuclideanSpace ℝ (Fin d)} :
    (‖θ‖ + 1) ^ 2 ≤ 2 * (‖θ - θStar‖ ^ 2 + (‖θStar‖ + 1) ^ 2) := by
  have h1 : ‖θ‖ + 1 ≤ ‖θ - θStar‖ + (‖θStar‖ + 1) := by
    have := norm_sub_le_norm_sub_add_norm_sub θ θStar 0
    simp only [sub_zero] at this; linarith
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  nlinarith [sq_nonneg (‖θ - θStar‖ - (‖θStar‖ + 1))]

/-- **Lemma 2.1**: discretization variance bound with $L = L_1 + L_2$:
$\alpha_k^2 \mathbb{E}[\|F(X_k, \theta_k) + w_k\|^2] \le 2 L^2 \alpha_k^2
(\mathbb{E}[\|\theta_k - \theta^*\|^2] + (\|\theta^*\| + 1)^2)$. -/
theorem saIter_term_c_bound
    (hX : Adapted ℱ X)
    {F : 𝒳 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L₁ L₂ : ℝ}
    (hL₁ : IsUniformLipschitzSA F L₁) (α : ℕ → ℝ)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (θ₀ θStar : EuclideanSpace ℝ (Fin d))
    (hW : IsMartingaleDiffNoise ℱ prob F α w θ₀ X L₂) (k : ℕ) :
    α k ^ 2 *
        ∫ ω, ‖F (X k ω) (saIter F α (fun n ↦ w n ω) θ₀ (fun n ↦ X n ω) k) + w k ω‖ ^ 2 ∂prob ≤
      2 * (L₁ + L₂) ^ 2 * α k ^ 2 *
        (∫ ω, ‖saIter F α (fun n ↦ w n ω) θ₀ (fun n ↦ X n ω) k - θStar‖ ^ 2 ∂prob +
          (‖θStar‖ + 1) ^ 2) := by
  let θ : Ω → EuclideanSpace ℝ (Fin d) :=
    fun ω ↦ saIter F α (fun n ↦ w n ω) θ₀ (fun n ↦ X n ω) k
  have hθ_sm := saIter_stronglyMeasurable hL₁ hX α θ₀ hW k
  obtain ⟨C, _, hC⟩ := saIter_norm_le_const hL₁ hW.1 α θ₀ k
  have hθ_bd : ∀ ω, ‖θ ω‖ ≤ C := fun ω ↦ hC _ _ fun n ↦ hW.2.2.2 n ω
  have hF_sm := (stronglyMeasurable_F_comp_of_bound hL₁ hX (j := k) (m := k) hθ_sm hθ_bd).mono
    (ℱ.le (max k k))
  have hw_sm := (hW.2.1 k).mono (ℱ.le (k + 1))
  have hint1 : Integrable (fun ω ↦ ‖F (X k ω) (θ ω) + w k ω‖ ^ 2) prob := by
    refine Integrable.of_bound ((hF_sm.add hw_sm).norm.pow 2).aestronglyMeasurable
      (((L₁ + L₂) * (C + 1)) ^ 2) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hFw : ‖F (X k ω) (θ ω) + w k ω‖ ≤ (L₁ + L₂) * (C + 1) := by
      have h1 := (hL₁.norm_F_le (X k ω) (θ ω)).trans
        (mul_le_mul_of_nonneg_left (add_le_add_left (hθ_bd ω) 1) hL₁.pos.le)
      have h2 := (hW.2.2.2 k ω).trans (mul_le_mul_of_nonneg_left (add_le_add_left (hθ_bd ω) 1) hW.1)
      linarith [norm_add_le (F (X k ω) (θ ω)) (w k ω)]
    exact pow_le_pow_left₀ (norm_nonneg _) hFw 2
  have hint2 : Integrable
      (fun ω ↦ 2 * (L₁ + L₂) ^ 2 * (‖θ ω - θStar‖ ^ 2 + (‖θStar‖ + 1) ^ 2)) prob :=
    ((saIter_integrable_norm_sub_sq hL₁ hX α θ₀ θStar hW k).add (integrable_const _)).const_mul _
  have hint_le : ∫ ω, ‖F (X k ω) (θ ω) + w k ω‖ ^ 2 ∂prob ≤
      2 * (L₁ + L₂) ^ 2 * (∫ ω, ‖θ ω - θStar‖ ^ 2 ∂prob + (‖θStar‖ + 1) ^ 2) := by
    calc ∫ ω, ‖F (X k ω) (θ ω) + w k ω‖ ^ 2 ∂prob
        ≤ ∫ ω, 2 * (L₁ + L₂) ^ 2 * (‖θ ω - θStar‖ ^ 2 + (‖θStar‖ + 1) ^ 2) ∂prob := by
          refine integral_mono hint1 hint2 fun ω ↦ ?_
          have hFw : ‖F (X k ω) (θ ω) + w k ω‖ ≤ (L₁ + L₂) * (‖θ ω‖ + 1) := by
            linarith [norm_add_le (F (X k ω) (θ ω)) (w k ω),
              hL₁.norm_F_le (X k ω) (θ ω), hW.2.2.2 k ω]
          have h1 := pow_le_pow_left₀ (norm_nonneg _) hFw 2
          have h2 := mul_le_mul_of_nonneg_left
            (norm_add_one_sq_le_two_mul (θ := θ ω) (θStar := θStar)) (sq_nonneg (L₁ + L₂))
          linarith [show ((L₁ + L₂) * (‖θ ω‖ + 1)) ^ 2 = (L₁ + L₂) ^ 2 * (‖θ ω‖ + 1) ^ 2 by ring,
            show (L₁ + L₂) ^ 2 * (2 * (‖θ ω - θStar‖ ^ 2 + (‖θStar‖ + 1) ^ 2)) =
              2 * (L₁ + L₂) ^ 2 * (‖θ ω - θStar‖ ^ 2 + (‖θStar‖ + 1) ^ 2) by ring]
      _ = 2 * (L₁ + L₂) ^ 2 * ∫ ω, (‖θ ω - θStar‖ ^ 2 + (‖θStar‖ + 1) ^ 2) ∂prob :=
          integral_const_mul _ _
      _ = 2 * (L₁ + L₂) ^ 2 * (∫ ω, ‖θ ω - θStar‖ ^ 2 ∂prob + (‖θStar‖ + 1) ^ 2) := by
          rw [integral_add (saIter_integrable_norm_sub_sq hL₁ hX α θ₀ θStar hW k)
            (integrable_const _), integral_const]
          simp [θ]
  calc α k ^ 2 * ∫ ω, ‖F (X k ω) (θ ω) + w k ω‖ ^ 2 ∂prob
      ≤ α k ^ 2 * (2 * (L₁ + L₂) ^ 2 * (∫ ω, ‖θ ω - θStar‖ ^ 2 ∂prob + (‖θStar‖ + 1) ^ 2)) :=
        mul_le_mul_of_nonneg_left hint_le (sq_nonneg _)
    _ = 2 * (L₁ + L₂) ^ 2 * α k ^ 2 * (∫ ω, ‖θ ω - θStar‖ ^ 2 ∂prob + (‖θStar‖ + 1) ^ 2) := by
        ring

end DiscretizationBound

section MainTheorem

variable {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
  {prob : Measure Ω} [IsProbabilityMeasure prob]
  {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
  {X : ℕ → Ω → 𝒳} {d : ℕ}

/-- **Lemma 2.4**: Markovian cross-term bound with $L = L_1 + L_2 \ge 1$:
$2 \alpha_k \mathbb{E}[\langle \theta_k - \theta^*, F(X_k, \theta_k) - \bar{F}(\theta_k) \rangle]
\le 128 L^2 \hat{\alpha}_k (\mathbb{E}[\|\theta_k - \theta^*\|^2] + (\|\theta^*\| + 1)^2)$. -/
theorem saIter_term_b_bound [Nontrivial 𝒳] [MeasurableSingletonClass 𝒳]
    {κ : Kernel 𝒳 𝒳} [IsMarkovKernel κ]
    (hMC_proc : TauCeti.Probability.IsMarkovChain ℱ X κ prob)
    {F : 𝒳 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L₁ L₂ : ℝ}
    (hL₁ : IsUniformLipschitzSA F L₁) (hL1 : 1 ≤ L₁ + L₂)
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] {C ρ : ℝ}
    (hMC : IsGeomErgodicChain κ μ C ρ)
    {α : ℕ → ℝ} (hα_anti : Antitone α) (hα_nonneg : ∀ n, 0 ≤ α n) (hα0 : α 0 < 1 / 2)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (θ₀ θStar : EuclideanSpace ℝ (Fin d))
    (hW : IsMartingaleDiffNoise ℱ prob F α w θ₀ X L₂) (k : ℕ)
    (hk_mix : saMixingTime κ μ (α k) ≤ k)
    (hstep : stepSum α (k - saMixingTime κ μ (α k)) (k - 1) ≤ 1 / (4 * (L₁ + L₂))) :
    2 * α k * ∫ ω, ⟪saIter F α (fun n ↦ w n ω) θ₀ (fun n ↦ X n ω) k - θStar,
        F (X k ω) (saIter F α (fun n ↦ w n ω) θ₀ (fun n ↦ X n ω) k) -
          barF F μ (saIter F α (fun n ↦ w n ω) θ₀ (fun n ↦ X n ω) k)⟫_ℝ ∂prob ≤
      128 * (L₁ + L₂) ^ 2 * effectiveStepSize κ μ α k *
        (∫ ω, ‖saIter F α (fun n ↦ w n ω) θ₀ (fun n ↦ X n ω) k - θStar‖ ^ 2 ∂prob +
          (‖θStar‖ + 1) ^ 2) := by
  by_cases hαk : α k = 0
  · simp [hαk, effectiveStepSize_def]
  have hαk_pos : 0 < α k := lt_of_le_of_ne (hα_nonneg k) (Ne.symm hαk)
  have hαk_nn : 0 ≤ α k := hαk_pos.le
  have hL₁_nn : 0 ≤ L₁ := hL₁.pos.le
  have hL_pos : 0 < L₁ + L₂ := by linarith
  have hL₁_le : L₁ ≤ L₁ + L₂ := by linarith [hW.1]
  set t := saMixingTime κ μ (α k)
  have ht_pos : 1 ≤ t := one_le_saMixingTime hMC hαk_pos ((hα_anti (Nat.zero_le k)).trans_lt hα0)
  set m := k - t
  have hm_add : m + t = k := Nat.sub_add_cancel hk_mix
  have hm_lt : m < k := by omega
  set S := stepSum α m (k - 1)
  have hS_nn : 0 ≤ S := stepSum_nonneg hα_nonneg m (k - 1)
  have hαk_le_S : α k ≤ S := by
    calc α k ≤ α (k - 1) := hα_anti (Nat.sub_le k 1)
      _ ≤ ∑ j ∈ Finset.Icc m (k - 1), α j :=
          Finset.single_le_sum (fun j _ ↦ hα_nonneg j) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
      _ = S := (stepSum_def α m (k - 1)).symm
  let θk : Ω → EuclideanSpace ℝ (Fin d) :=
    fun ω ↦ saIter F α (fun n ↦ w n ω) θ₀ (fun n ↦ X n ω) k
  let θm : Ω → EuclideanSpace ℝ (Fin d) :=
    fun ω ↦ saIter F α (fun n ↦ w n ω) θ₀ (fun n ↦ X n ω) m
  have hθk_sm := saIter_stronglyMeasurable hL₁ hMC_proc.adapted α θ₀ hW k
  have hθm_sm := saIter_stronglyMeasurable hL₁ hMC_proc.adapted α θ₀ hW m
  obtain ⟨Ck, _, hCk⟩ := saIter_norm_le_const hL₁ hW.1 α θ₀ k
  obtain ⟨Cm, _, hCm⟩ := saIter_norm_le_const hL₁ hW.1 α θ₀ m
  have hθk_bd : ∀ ω, ‖θk ω‖ ≤ Ck := fun ω ↦ hCk _ _ fun n ↦ hW.2.2.2 n ω
  have hθm_bd : ∀ ω, ‖θm ω‖ ≤ Cm := fun ω ↦ hCm _ _ fun n ↦ hW.2.2.2 n ω
  have hFk_sm := (stronglyMeasurable_F_comp_of_bound hL₁ hMC_proc.adapted (j := k) (m := k)
    hθk_sm hθk_bd).mono (ℱ.le (max k k))
  have hFkm_sm := (stronglyMeasurable_F_comp_of_bound hL₁ hMC_proc.adapted (j := m + t) (m := m)
    hθm_sm hθm_bd).mono (ℱ.le (max (m + t) m))
  have hbarFk_sm := ((hL₁.continuous_barF (μ := μ)).comp_stronglyMeasurable hθk_sm).mono (ℱ.le k)
  have hbarFm_sm := ((hL₁.continuous_barF (μ := μ)).comp_stronglyMeasurable hθm_sm).mono (ℱ.le m)
  let T1 : Ω → ℝ := fun ω ↦ ⟪θk ω - θm ω, F (X k ω) (θk ω) - barF F μ (θk ω)⟫_ℝ
  let T21 : Ω → ℝ := fun ω ↦ ⟪θm ω - θStar, F (X (m + t) ω) (θm ω) - barF F μ (θm ω)⟫_ℝ
  let T22 : Ω → ℝ := fun ω ↦
    ⟪θm ω - θStar,
      (F (X k ω) (θk ω) - barF F μ (θk ω)) - (F (X k ω) (θm ω) - barF F μ (θm ω))⟫_ℝ
  have hdecomp : ∀ ω, ⟪θk ω - θStar, F (X k ω) (θk ω) - barF F μ (θk ω)⟫_ℝ =
      T1 ω + T21 ω + T22 ω := by
    intro ω
    have hv : θk ω - θStar = (θk ω - θm ω) + (θm ω - θStar) := by abel
    have hw : F (X k ω) (θk ω) - barF F μ (θk ω) =
        (F (X (m + t) ω) (θm ω) - barF F μ (θm ω)) +
          ((F (X k ω) (θk ω) - barF F μ (θk ω)) - (F (X k ω) (θm ω) - barF F μ (θm ω))) := by
      rw [hm_add]; abel
    calc ⟪θk ω - θStar, F (X k ω) (θk ω) - barF F μ (θk ω)⟫_ℝ
        = T1 ω + ⟪θm ω - θStar, F (X k ω) (θk ω) - barF F μ (θk ω)⟫_ℝ := by
          rw [hv, inner_add_left]
      _ = T1 ω + T21 ω + T22 ω := by
          conv_lhs => arg 2; rw [hw, inner_add_right]
          dsimp only [T21, T22]; ring
  have hT1_int : Integrable T1 prob := by
    have hsm : StronglyMeasurable T1 :=
      ((hθk_sm.mono (ℱ.le k)).sub (hθm_sm.mono (ℱ.le m))).inner (hFk_sm.sub hbarFk_sm)
    refine Integrable.of_bound hsm.aestronglyMeasurable
      ((Ck + Cm) * (2 * (L₁ * (Ck + 1)))) (Eventually.of_forall fun ω ↦ ?_)
    refine (norm_inner_le_norm _ _).trans (mul_le_mul
      ((norm_sub_le _ _).trans (add_le_add (hθk_bd ω) (hθm_bd ω)))
      ((norm_F_sub_barF_le hL₁ (X k ω) (θk ω)).trans (by gcongr; exact hθk_bd ω))
      (norm_nonneg _) (by positivity))
  have hT21_int : Integrable T21 prob := by
    have hsm : StronglyMeasurable T21 :=
      ((hθm_sm.mono (ℱ.le m)).sub stronglyMeasurable_const).inner (hFkm_sm.sub hbarFm_sm)
    refine Integrable.of_bound hsm.aestronglyMeasurable
      ((Cm + ‖θStar‖) * (2 * (L₁ * (Cm + 1)))) (Eventually.of_forall fun ω ↦ ?_)
    refine (norm_inner_le_norm _ _).trans (mul_le_mul
      ((norm_sub_le _ _).trans (add_le_add_left (hθm_bd ω) _))
      ((norm_F_sub_barF_le hL₁ (X (m + t) ω) (θm ω)).trans (by gcongr; exact hθm_bd ω))
      (norm_nonneg _) (by positivity))
  have hT22_int : Integrable T22 prob := by
    have hsm : StronglyMeasurable T22 :=
      ((hθm_sm.mono (ℱ.le m)).sub stronglyMeasurable_const).inner
        ((hFk_sm.sub hbarFk_sm).sub ((hm_add ▸ hFkm_sm).sub hbarFm_sm))
    refine Integrable.of_bound hsm.aestronglyMeasurable
      ((Cm + ‖θStar‖) * (2 * (L₁ * (Ck + 1)) + 2 * (L₁ * (Cm + 1))))
      (Eventually.of_forall fun ω ↦ ?_)
    refine (norm_inner_le_norm _ _).trans (mul_le_mul
      ((norm_sub_le _ _).trans (add_le_add_left (hθm_bd ω) _)) ?_
      (norm_nonneg _) (by positivity))
    have hA : ‖F (X k ω) (θk ω) - barF F μ (θk ω)‖ ≤ 2 * (L₁ * (Ck + 1)) :=
      (norm_F_sub_barF_le hL₁ (X k ω) (θk ω)).trans (by gcongr; exact hθk_bd ω)
    have hB : ‖F (X k ω) (θm ω) - barF F μ (θm ω)‖ ≤ 2 * (L₁ * (Cm + 1)) :=
      (norm_F_sub_barF_le hL₁ (X k ω) (θm ω)).trans (by gcongr; exact hθm_bd ω)
    linarith [norm_sub_le (F (X k ω) (θk ω) - barF F μ (θk ω))
      (F (X k ω) (θm ω) - barF F μ (θm ω))]
  let sqBase : Ω → ℝ := fun ω ↦ ‖θk ω - θStar‖ ^ 2 + (‖θStar‖ + 1) ^ 2
  have hsqBase_int : Integrable sqBase prob :=
    (saIter_integrable_norm_sub_sq hL₁ hMC_proc.adapted α θ₀ θStar hW k).add (integrable_const _)
  have hsqBase_eq : ∫ ω, sqBase ω ∂prob = ∫ ω, ‖θk ω - θStar‖ ^ 2 ∂prob + (‖θStar‖ + 1) ^ 2 := by
    rw [integral_add (saIter_integrable_norm_sub_sq hL₁ hMC_proc.adapted α θ₀ θStar hW k)
      (integrable_const _), integral_const]
    simp [θk]
  have hdiff_r : ∀ ω, ‖θk ω - θm ω‖ ≤ 4 * (L₁ + L₂) * S * (‖θk ω‖ + 1) := fun ω ↦
    saIter_norm_sub_le_right hL₁ hW.1 hα_nonneg (fun n ↦ w n ω) θ₀ (fun n ↦ X n ω)
      (fun n ↦ hW.2.2.2 n ω) hm_lt hstep
  have hdiff_r1 : ∀ ω, ‖θk ω - θm ω‖ ≤ ‖θk ω‖ + 1 := fun ω ↦ by
    have h4 : 4 * (L₁ + L₂) * S ≤ 1 := by
      calc 4 * (L₁ + L₂) * S ≤ 4 * (L₁ + L₂) * (1 / (4 * (L₁ + L₂))) :=
            mul_le_mul_of_nonneg_left hstep (by positivity)
        _ = 1 := by field_simp [hL_pos.ne']
    exact (hdiff_r ω).trans (mul_le_of_le_one_left (by positivity) h4)
  have hT1_bound : ∫ ω, T1 ω ∂prob ≤ 16 * (L₁ + L₂) ^ 2 * S * ∫ ω, sqBase ω ∂prob := by
    rw [← integral_const_mul]
    refine integral_mono hT1_int (hsqBase_int.const_mul _) fun ω ↦ ?_
    have h1 : ‖F (X k ω) (θk ω) - barF F μ (θk ω)‖ ≤ 2 * (L₁ + L₂) * (‖θk ω‖ + 1) :=
      (norm_F_sub_barF_le hL₁ (X k ω) (θk ω)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL₁_le two_pos.le) (by positivity)
          |>.trans_eq' (mul_assoc _ _ _))
    have h2 : T1 ω ≤ 8 * (L₁ + L₂) ^ 2 * S * (‖θk ω‖ + 1) ^ 2 := by
      calc T1 ω ≤ ‖θk ω - θm ω‖ * ‖F (X k ω) (θk ω) - barF F μ (θk ω)‖ := real_inner_le_norm _ _
        _ ≤ (4 * (L₁ + L₂) * S * (‖θk ω‖ + 1)) * (2 * (L₁ + L₂) * (‖θk ω‖ + 1)) :=
            mul_le_mul (hdiff_r ω) h1 (norm_nonneg _) (by positivity)
        _ = 8 * (L₁ + L₂) ^ 2 * S * (‖θk ω‖ + 1) ^ 2 := by ring
    exact h2.trans (by
      linarith [mul_le_mul_of_nonneg_left (norm_add_one_sq_le_two_mul (θ := θk ω) (θStar := θStar))
        (by positivity : 0 ≤ 8 * (L₁ + L₂) ^ 2 * S)])
  have hT22_bound : ∫ ω, T22 ω ∂prob ≤ 32 * (L₁ + L₂) ^ 2 * S * ∫ ω, sqBase ω ∂prob := by
    rw [← integral_const_mul]
    refine integral_mono hT22_int (hsqBase_int.const_mul _) fun ω ↦ ?_
    have h1 : ‖(F (X k ω) (θk ω) - barF F μ (θk ω)) -
        (F (X k ω) (θm ω) - barF F μ (θm ω))‖ ≤ 2 * (L₁ + L₂) * ‖θk ω - θm ω‖ := by
      have heq : (F (X k ω) (θk ω) - barF F μ (θk ω)) - (F (X k ω) (θm ω) - barF F μ (θm ω)) =
          (F (X k ω) (θk ω) - F (X k ω) (θm ω)) - (barF F μ (θk ω) - barF F μ (θm ω)) := by abel
      rw [heq]
      have hFsub := (hL₁.norm_sub_le (X k ω) (θk ω) (θm ω)).trans
        (mul_le_mul_of_nonneg_right hL₁_le (norm_nonneg _))
      have hbsub := (hL₁.norm_barF_sub_le (μ := μ) (θk ω) (θm ω)).trans
        (mul_le_mul_of_nonneg_right hL₁_le (norm_nonneg _))
      linarith [norm_sub_le (F (X k ω) (θk ω) - F (X k ω) (θm ω))
        (barF F μ (θk ω) - barF F μ (θm ω))]
    have hk_norm : ‖θk ω‖ ≤ ‖θk ω - θStar‖ + ‖θStar‖ := by
      simpa using norm_sub_le_norm_sub_add_norm_sub (θk ω) θStar 0
    have hθm_sub : ‖θm ω - θStar‖ ≤ 2 * ‖θk ω - θStar‖ + (‖θStar‖ + 1) := by
      have htri : ‖θm ω - θStar‖ ≤ ‖θk ω - θm ω‖ + ‖θk ω - θStar‖ := by
        simpa [norm_sub_rev] using norm_sub_le_norm_sub_add_norm_sub (θm ω) (θk ω) θStar
      linarith [hdiff_r1 ω]
    have hprod : ‖θm ω - θStar‖ * (‖θk ω‖ + 1) ≤ 4 * sqBase ω := by
      have hmul := mul_le_mul hθm_sub (by linarith : ‖θk ω‖ + 1 ≤ ‖θk ω - θStar‖ + (‖θStar‖ + 1))
        (by positivity) (by positivity)
      exact hmul.trans (by dsimp [sqBase]; nlinarith [sq_nonneg (‖θk ω - θStar‖ - (‖θStar‖ + 1))])
    calc T22 ω ≤ ‖θm ω - θStar‖ *
          ‖(F (X k ω) (θk ω) - barF F μ (θk ω)) - (F (X k ω) (θm ω) - barF F μ (θm ω))‖ :=
          real_inner_le_norm _ _
      _ ≤ ‖θm ω - θStar‖ * (2 * (L₁ + L₂) * (4 * (L₁ + L₂) * S * (‖θk ω‖ + 1))) :=
          mul_le_mul_of_nonneg_left
            (h1.trans (mul_le_mul_of_nonneg_left (hdiff_r ω) (by positivity))) (norm_nonneg _)
      _ = (8 * (L₁ + L₂) ^ 2 * S) * (‖θm ω - θStar‖ * (‖θk ω‖ + 1)) := by ring
      _ ≤ (8 * (L₁ + L₂) ^ 2 * S) * (4 * sqBase ω) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = 32 * (L₁ + L₂) ^ 2 * S * sqBase ω := by ring
  have hT21_bound : ∫ ω, T21 ω ∂prob ≤ 16 * (L₁ + L₂) ^ 2 * S * ∫ ω, sqBase ω ∂prob := by
    have hce := integral_inner_saIter_sub_barF_le hMC_proc hL₁ hMC α θ₀ θStar hW hαk_pos m t le_rfl
    have hprod_int : Integrable (fun ω ↦ ‖θm ω - θStar‖ * (‖θm ω‖ + 1)) prob := by
      have hsm : StronglyMeasurable (fun ω ↦ ‖θm ω - θStar‖ * (‖θm ω‖ + 1)) :=
        ((hθm_sm.mono (ℱ.le m)).sub stronglyMeasurable_const).norm.mul
          ((hθm_sm.mono (ℱ.le m)).norm.add stronglyMeasurable_const)
      refine Integrable.of_bound hsm.aestronglyMeasurable ((Cm + ‖θStar‖) * (Cm + 1))
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul ((norm_sub_le _ _).trans (add_le_add_left (hθm_bd ω) _))
        (by linarith [hθm_bd ω]) (by positivity) (by positivity)
    have hprod_le : ∫ ω, ‖θm ω - θStar‖ * (‖θm ω‖ + 1) ∂prob ≤ 8 * ∫ ω, sqBase ω ∂prob := by
      rw [← integral_const_mul]
      refine integral_mono hprod_int (hsqBase_int.const_mul _) fun ω ↦ ?_
      have hk_norm : ‖θk ω‖ ≤ ‖θk ω - θStar‖ + ‖θStar‖ := by
        simpa using norm_sub_le_norm_sub_add_norm_sub (θk ω) θStar 0
      have hθm_sub : ‖θm ω - θStar‖ ≤ 2 * ‖θk ω - θStar‖ + (‖θStar‖ + 1) := by
        have htri : ‖θm ω - θStar‖ ≤ ‖θk ω - θm ω‖ + ‖θk ω - θStar‖ := by
          simpa [norm_sub_rev] using norm_sub_le_norm_sub_add_norm_sub (θm ω) (θk ω) θStar
        linarith [hdiff_r1 ω]
      have hθm_norm : ‖θm ω‖ + 1 ≤ 2 * (‖θk ω - θStar‖ + (‖θStar‖ + 1)) := by
        have htri : ‖θm ω‖ ≤ ‖θk ω - θm ω‖ + ‖θk ω‖ := by
          simpa [norm_sub_rev] using norm_sub_le_norm_sub_add_norm_sub (θm ω) (θk ω) 0
        linarith [hdiff_r1 ω]
      have hmul := mul_le_mul hθm_sub hθm_norm (by positivity) (by positivity)
      exact hmul.trans (by dsimp [sqBase]; nlinarith [sq_nonneg (‖θk ω - θStar‖ - (‖θStar‖ + 1))])
    have hsq_nn : 0 ≤ ∫ ω, sqBase ω ∂prob := integral_nonneg fun ω ↦ by positivity
    have hL2 : L₁ ≤ (L₁ + L₂) ^ 2 := by nlinarith
    calc ∫ ω, T21 ω ∂prob ≤ 2 * L₁ * α k * ∫ ω, ‖θm ω - θStar‖ * (‖θm ω‖ + 1) ∂prob := hce
      _ ≤ 2 * L₁ * α k * (8 * ∫ ω, sqBase ω ∂prob) :=
          mul_le_mul_of_nonneg_left hprod_le (by positivity)
      _ = (16 * L₁ * α k) * ∫ ω, sqBase ω ∂prob := by ring
      _ ≤ (16 * (L₁ + L₂) ^ 2 * S) * ∫ ω, sqBase ω ∂prob :=
          mul_le_mul_of_nonneg_right (by nlinarith) hsq_nn
  have hsum_int : ∫ ω, ⟪θk ω - θStar, F (X k ω) (θk ω) - barF F μ (θk ω)⟫_ℝ ∂prob =
      ∫ ω, T1 ω ∂prob + ∫ ω, T21 ω ∂prob + ∫ ω, T22 ω ∂prob := by
    rw [integral_congr_ae (Eventually.of_forall fun ω ↦ hdecomp ω)]
    have h12 : Integrable (fun ω ↦ T1 ω + T21 ω) prob := hT1_int.add hT21_int
    rw [integral_add h12 hT22_int, integral_add hT1_int hT21_int]
  calc 2 * α k * ∫ ω, ⟪θk ω - θStar, F (X k ω) (θk ω) - barF F μ (θk ω)⟫_ℝ ∂prob
      = 2 * α k * (∫ ω, T1 ω ∂prob + ∫ ω, T21 ω ∂prob + ∫ ω, T22 ω ∂prob) := by rw [hsum_int]
    _ ≤ 2 * α k * (16 * (L₁ + L₂) ^ 2 * S * ∫ ω, sqBase ω ∂prob +
          16 * (L₁ + L₂) ^ 2 * S * ∫ ω, sqBase ω ∂prob +
          32 * (L₁ + L₂) ^ 2 * S * ∫ ω, sqBase ω ∂prob) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 128 * (L₁ + L₂) ^ 2 * effectiveStepSize κ μ α k *
          (∫ ω, ‖θk ω - θStar‖ ^ 2 ∂prob + (‖θStar‖ + 1) ^ 2) := by
        rw [effectiveStepSize_def, hsqBase_eq]; dsimp [S, t]; ring

/-- **Lemma 2.5**: one-step
mean-square error recursion with $L = L_1 + L_2 \ge 1$:
$\mathbb{E}[\|\theta_{k+1} - \theta^*\|^2] \le
(1 - 2 c_0 \alpha_k + 130 L^2 \hat{\alpha}_k)\mathbb{E}[\|\theta_k - \theta^*\|^2] +
130 L^2 \hat{\alpha}_k (\|\theta^*\| + 1)^2$. -/
theorem saIter_one_step_mse_bound [Nontrivial 𝒳] [MeasurableSingletonClass 𝒳]
    {κ : Kernel 𝒳 𝒳} [IsMarkovKernel κ]
    (hMC_proc : TauCeti.Probability.IsMarkovChain ℱ X κ prob)
    {F : 𝒳 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L₁ L₂ c₀ : ℝ}
    (hL₁ : IsUniformLipschitzSA F L₁) (hL1 : 1 ≤ L₁ + L₂)
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] {C ρ : ℝ}
    (hMC : IsGeomErgodicChain κ μ C ρ)
    {θStar : EuclideanSpace ℝ (Fin d)}
    (hc₀ : IsExponentiallyDissipativeSA (barF F μ) θStar c₀)
    {α : ℕ → ℝ} (hα_anti : Antitone α) (hα_nonneg : ∀ n, 0 ≤ α n) (hα0 : α 0 < 1 / 2)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (θ₀ : EuclideanSpace ℝ (Fin d))
    (hW : IsMartingaleDiffNoise ℱ prob F α w θ₀ X L₂) (k : ℕ)
    (hk_mix : saMixingTime κ μ (α k) ≤ k)
    (hstep : stepSum α (k - saMixingTime κ μ (α k)) (k - 1) ≤ 1 / (4 * (L₁ + L₂))) :
    ∫ ω, ‖saIter F α (fun n ↦ w n ω) θ₀ (fun n ↦ X n ω) (k + 1) - θStar‖ ^ 2 ∂prob ≤
      (1 - 2 * c₀ * α k + 130 * (L₁ + L₂) ^ 2 * effectiveStepSize κ μ α k) *
        ∫ ω, ‖saIter F α (fun n ↦ w n ω) θ₀ (fun n ↦ X n ω) k - θStar‖ ^ 2 ∂prob +
        130 * (L₁ + L₂) ^ 2 * effectiveStepSize κ μ α k * (‖θStar‖ + 1) ^ 2 := by
  have hαk := hα_nonneg k
  let θk : Ω → EuclideanSpace ℝ (Fin d) :=
    fun ω ↦ saIter F α (fun n ↦ w n ω) θ₀ (fun n ↦ X n ω) k
  have hθk_sm := saIter_stronglyMeasurable hL₁ hMC_proc.adapted α θ₀ hW k
  obtain ⟨Ck, _, hCk⟩ := saIter_norm_le_const hL₁ hW.1 α θ₀ k
  have hθk_bd : ∀ ω, ‖θk ω‖ ≤ Ck := fun ω ↦ hCk _ _ fun n ↦ hW.2.2.2 n ω
  have hFk_sm := (stronglyMeasurable_F_comp_of_bound hL₁ hMC_proc.adapted (j := k) (m := k)
    hθk_sm hθk_bd).mono (ℱ.le (max k k))
  have hw_sm := (hW.2.1 k).mono (ℱ.le (k + 1))
  have hbarFk_sm := ((hL₁.continuous_barF (μ := μ)).comp_stronglyMeasurable hθk_sm).mono (ℱ.le k)
  let term0 : Ω → ℝ := fun ω ↦ ‖θk ω - θStar‖ ^ 2
  let termA : Ω → ℝ := fun ω ↦ 2 * α k * ⟪θk ω - θStar, barF F μ (θk ω)⟫_ℝ
  let termM : Ω → ℝ := fun ω ↦ 2 * α k * ⟪θk ω - θStar, w k ω⟫_ℝ
  let termB : Ω → ℝ := fun ω ↦ 2 * α k * ⟪θk ω - θStar, F (X k ω) (θk ω) - barF F μ (θk ω)⟫_ℝ
  let termC : Ω → ℝ := fun ω ↦ α k ^ 2 * ‖F (X k ω) (θk ω) + w k ω‖ ^ 2
  have hexpand : ∀ ω, ‖saIter F α (fun n ↦ w n ω) θ₀ (fun n ↦ X n ω) (k + 1) - θStar‖ ^ 2 =
      term0 ω + termA ω + termM ω + termB ω + termC ω := by
    intro ω
    have hvec : saIter F α (fun n ↦ w n ω) θ₀ (fun n ↦ X n ω) (k + 1) - θStar =
        (θk ω - θStar) + α k • (F (X k ω) (θk ω) + w k ω) := by rw [saIter_succ]; abel
    rw [hvec, norm_add_sq_real]
    have hinner : ⟪θk ω - θStar, α k • (F (X k ω) (θk ω) + w k ω)⟫_ℝ =
        α k * ⟪θk ω - θStar, barF F μ (θk ω)⟫_ℝ + α k * ⟪θk ω - θStar, w k ω⟫_ℝ +
          α k * ⟪θk ω - θStar, F (X k ω) (θk ω) - barF F μ (θk ω)⟫_ℝ := by
      rw [inner_smul_right, inner_add_right]
      have hid : F (X k ω) (θk ω) = barF F μ (θk ω) + (F (X k ω) (θk ω) - barF F μ (θk ω)) := by
        abel
      conv_lhs => arg 2; arg 1; rw [hid]
      rw [inner_add_right]; ring
    have hnorm_smul : ‖α k • (F (X k ω) (θk ω) + w k ω)‖ ^ 2 =
        α k ^ 2 * ‖F (X k ω) (θk ω) + w k ω‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    simp only [term0, termA, termM, termB, termC] at hinner ⊢
    rw [hinner, hnorm_smul]; ring
  have hint0 : Integrable term0 prob :=
    saIter_integrable_norm_sub_sq hL₁ hMC_proc.adapted α θ₀ θStar hW k
  have hintA : Integrable termA prob := by
    have hsm : StronglyMeasurable termA :=
      (((hθk_sm.mono (ℱ.le k)).sub stronglyMeasurable_const).inner hbarFk_sm).const_mul _
    refine Integrable.of_bound hsm.aestronglyMeasurable
      (2 * α k * ((Ck + ‖θStar‖) * (L₁ * (Ck + 1)))) (Eventually.of_forall fun ω ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
      (mul_le_mul ((norm_sub_le _ _).trans (add_le_add_left (hθk_bd ω) _))
        ((hL₁.norm_barF_le (μ := μ) (θk ω)).trans
          (mul_le_mul_of_nonneg_left (add_le_add_left (hθk_bd ω) 1) hL₁.pos.le))
        (norm_nonneg _) (by positivity))) (by positivity)
  have hintM : Integrable termM prob := by
    have hsm : StronglyMeasurable termM :=
      (((hθk_sm.mono (ℱ.le k)).sub stronglyMeasurable_const).inner hw_sm).const_mul _
    refine Integrable.of_bound hsm.aestronglyMeasurable
      (2 * α k * ((Ck + ‖θStar‖) * (L₂ * (Ck + 1)))) (Eventually.of_forall fun ω ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
      (mul_le_mul ((norm_sub_le _ _).trans (add_le_add_left (hθk_bd ω) _))
        ((hW.2.2.2 k ω).trans (mul_le_mul_of_nonneg_left (add_le_add_left (hθk_bd ω) 1) hW.1))
        (norm_nonneg _) (by positivity))) (by positivity)
  have hintB : Integrable termB prob := by
    refine Integrable.of_bound
      ((((hθk_sm.mono (ℱ.le k)).sub stronglyMeasurable_const).inner
        (hFk_sm.sub hbarFk_sm)).const_mul _).aestronglyMeasurable
      (2 * α k * ((Ck + ‖θStar‖) * (2 * (L₁ * (Ck + 1))))) (Eventually.of_forall fun ω ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
      (mul_le_mul ((norm_sub_le _ _).trans (add_le_add_left (hθk_bd ω) _))
        ((norm_F_sub_barF_le hL₁ (X k ω) (θk ω)).trans
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (add_le_add_left (hθk_bd ω) 1) hL₁.pos.le) two_pos.le))
        (norm_nonneg _) (by positivity))) (by positivity)
  have hintC : Integrable termC prob := by
    refine Integrable.of_bound (((hFk_sm.add hw_sm).norm.pow 2).const_mul _).aestronglyMeasurable
      (α k ^ 2 * ((L₁ + L₂) * (Ck + 1)) ^ 2) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (sq_nonneg _)
    have ha := (hL₁.norm_F_le (X k ω) (θk ω)).trans
      (mul_le_mul_of_nonneg_left (add_le_add_left (hθk_bd ω) 1) hL₁.pos.le)
    have hb := (hW.2.2.2 k ω).trans (mul_le_mul_of_nonneg_left (add_le_add_left (hθk_bd ω) 1) hW.1)
    linarith [norm_add_le (F (X k ω) (θk ω)) (w k ω)]
  have hM_zero : ∫ ω, termM ω ∂prob = 0 := by
    have hw_int : Integrable (w k) prob :=
      Integrable.of_bound hw_sm.aestronglyMeasurable (L₂ * (Ck + 1))
        (Eventually.of_forall fun ω ↦
          (hW.2.2.2 k ω).trans (mul_le_mul_of_nonneg_left (add_le_add_left (hθk_bd ω) 1) hW.1))
    have hcoord_int : ∀ i : Fin d,
        Integrable (fun ω ↦ (θk ω - θStar).ofLp i * (w k ω).ofLp i) prob := by
      intro i
      have ha_sm : StronglyMeasurable (fun ω ↦ (θk ω - θStar).ofLp i) :=
        (EuclideanSpace.proj i :
          EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous.comp_stronglyMeasurable
          ((hθk_sm.mono (ℱ.le k)).sub stronglyMeasurable_const)
      have hb_sm : StronglyMeasurable (fun ω ↦ (w k ω).ofLp i) :=
        (EuclideanSpace.proj i :
          EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous.comp_stronglyMeasurable hw_sm
      refine Integrable.of_bound (ha_sm.mul hb_sm).aestronglyMeasurable
        ((Ck + ‖θStar‖) * (L₂ * (Ck + 1))) (Eventually.of_forall fun ω ↦ ?_)
      rw [norm_mul]
      exact mul_le_mul
        ((PiLp.norm_apply_le _ i).trans ((norm_sub_le _ _).trans (add_le_add_left (hθk_bd ω) _)))
        ((PiLp.norm_apply_le _ i).trans
          ((hW.2.2.2 k ω).trans (mul_le_mul_of_nonneg_left (add_le_add_left (hθk_bd ω) 1) hW.1)))
        (norm_nonneg _) (by positivity)
    have hce_zero : ∀ i : Fin d, ∫ ω, (θk ω - θStar).ofLp i * (w k ω).ofLp i ∂prob = 0 := by
      intro i
      have ha_sm : StronglyMeasurable[ℱ k] (fun ω ↦ (θk ω - θStar).ofLp i) :=
        (EuclideanSpace.proj i :
          EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous.comp_stronglyMeasurable
          (hθk_sm.sub stronglyMeasurable_const)
      have hb_int : Integrable (fun ω ↦ (w k ω).ofLp i) prob :=
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).integrable_comp hw_int
      have hmul := condExp_mul_of_stronglyMeasurable_left ha_sm (hcoord_int i) hb_int
      have hcomm := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).comp_condExp_comm
        (m := ℱ k) hw_int
      have hce_i : prob[fun ω ↦ (w k ω).ofLp i | ℱ k] =ᵐ[prob] 0 := by
        filter_upwards [hcomm, hW.2.2.1 k] with ω h1 h2
        have h1' : prob[fun ω' ↦ (w k ω').ofLp i | ℱ k] ω = (prob[w k | ℱ k] ω).ofLp i := h1.symm
        rw [h1', h2]; simp
      calc ∫ ω, (θk ω - θStar).ofLp i * (w k ω).ofLp i ∂prob
          = ∫ ω, prob[fun ω' ↦ (θk ω' - θStar).ofLp i * (w k ω').ofLp i | ℱ k] ω ∂prob :=
            (integral_condExp (ℱ.le k)).symm
        _ = ∫ _ω, (0 : ℝ) ∂prob := by
            refine integral_congr_ae ?_
            filter_upwards [hmul, hce_i] with ω hω1 hω2
            have hω1' : prob[fun ω' ↦ (θk ω' - θStar).ofLp i * (w k ω').ofLp i | ℱ k] ω =
                (θk ω - θStar).ofLp i * prob[fun ω' ↦ (w k ω').ofLp i | ℱ k] ω := hω1
            rw [hω1', hω2]; simp
        _ = 0 := by simp
    have hinner_sum : (fun ω ↦ ⟪θk ω - θStar, w k ω⟫_ℝ) =
        fun ω ↦ ∑ i : Fin d, (θk ω - θStar).ofLp i * (w k ω).ofLp i := by
      ext ω; simp [PiLp.inner_apply, mul_comm]
    calc ∫ ω, termM ω ∂prob = 2 * α k * ∫ ω, ⟪θk ω - θStar, w k ω⟫_ℝ ∂prob :=
          integral_const_mul _ _
      _ = 2 * α k * ∑ i : Fin d, ∫ ω, (θk ω - θStar).ofLp i * (w k ω).ofLp i ∂prob := by
          rw [hinner_sum, integral_finsetSum _ fun i _ ↦ hcoord_int i]
      _ = 0 := by rw [Finset.sum_congr rfl fun i _ ↦ hce_zero i, Finset.sum_const_zero, mul_zero]
  have hA_bound : ∫ ω, termA ω ∂prob ≤ (-2 * c₀ * α k) * ∫ ω, term0 ω ∂prob := by
    rw [← integral_const_mul]
    refine integral_mono hintA (hint0.const_mul _) fun ω ↦ ?_
    have h1 := mul_le_mul_of_nonneg_left (hc₀.inner_le (θk ω)) (by positivity : 0 ≤ 2 * α k)
    dsimp [termA, term0]; linarith
  have hB_bound : ∫ ω, termB ω ∂prob ≤
      128 * (L₁ + L₂) ^ 2 * effectiveStepSize κ μ α k *
        (∫ ω, term0 ω ∂prob + (‖θStar‖ + 1) ^ 2) := by
    simpa only [termB, term0, θk, integral_const_mul] using
      saIter_term_b_bound hMC_proc hL₁ hL1 hMC hα_anti hα_nonneg hα0 θ₀ θStar hW k hk_mix hstep
  have hC_bound : ∫ ω, termC ω ∂prob ≤
      2 * (L₁ + L₂) ^ 2 * effectiveStepSize κ μ α k *
        (∫ ω, term0 ω ∂prob + (‖θStar‖ + 1) ^ 2) := by
    have hC1 : ∫ ω, termC ω ∂prob ≤
        2 * (L₁ + L₂) ^ 2 * α k ^ 2 * (∫ ω, term0 ω ∂prob + (‖θStar‖ + 1) ^ 2) := by
      simpa only [termC, term0, θk, integral_const_mul] using
        saIter_term_c_bound (prob := prob) hMC_proc.adapted hL₁ α θ₀ θStar hW k
    have hsq_le_eff : α k ^ 2 ≤ effectiveStepSize κ μ α k := by
      by_cases hαk0 : α k = 0
      · simp [hαk0, effectiveStepSize_def]
      have hαk_pos : 0 < α k := lt_of_le_of_ne (hα_nonneg k) (Ne.symm hαk0)
      have ht_pos := one_le_saMixingTime hMC hαk_pos ((hα_anti (Nat.zero_le k)).trans_lt hα0)
      have hαk_le_sum : α k ≤ stepSum α (k - saMixingTime κ μ (α k)) (k - 1) := by
        calc α k ≤ α (k - 1) := hα_anti (Nat.sub_le k 1)
          _ ≤ ∑ j ∈ Finset.Icc (k - saMixingTime κ μ (α k)) (k - 1), α j :=
              Finset.single_le_sum (fun j _ ↦ hα_nonneg j) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
          _ = stepSum α (k - saMixingTime κ μ (α k)) (k - 1) := (stepSum_def _ _ _).symm
      rw [effectiveStepSize_def, sq]
      exact mul_le_mul_of_nonneg_left hαk_le_sum (hα_nonneg k)
    have hbase_nn : 0 ≤ ∫ ω, term0 ω ∂prob + (‖θStar‖ + 1) ^ 2 :=
      add_nonneg (integral_nonneg fun ω ↦ sq_nonneg _) (sq_nonneg _)
    exact hC1.trans (by gcongr)
  have hsum : ∫ ω, ‖saIter F α (fun n ↦ w n ω) θ₀ (fun n ↦ X n ω) (k + 1) - θStar‖ ^ 2 ∂prob =
      ∫ ω, term0 ω ∂prob + ∫ ω, termA ω ∂prob + ∫ ω, termM ω ∂prob +
        ∫ ω, termB ω ∂prob + ∫ ω, termC ω ∂prob := by
    rw [integral_congr_ae (Eventually.of_forall fun ω ↦ hexpand ω)]
    have h01 : Integrable (fun ω ↦ term0 ω + termA ω) prob := hint0.add hintA
    have h012 : Integrable (fun ω ↦ term0 ω + termA ω + termM ω) prob := h01.add hintM
    have h0123 : Integrable (fun ω ↦ term0 ω + termA ω + termM ω + termB ω) prob := h012.add hintB
    rw [integral_add h0123 hintC, integral_add h012 hintB,
      integral_add h01 hintM, integral_add hint0 hintA]
  rw [hsum, hM_zero, add_zero]
  linarith [show (1 - 2 * c₀ * α k + 130 * (L₁ + L₂) ^ 2 * effectiveStepSize κ μ α k) *
      ∫ ω, term0 ω ∂prob + 130 * (L₁ + L₂) ^ 2 * effectiveStepSize κ μ α k * (‖θStar‖ + 1) ^ 2 =
    ∫ ω, term0 ω ∂prob + (-2 * c₀ * α k) * ∫ ω, term0 ω ∂prob +
      128 * (L₁ + L₂) ^ 2 * effectiveStepSize κ μ α k * (∫ ω, term0 ω ∂prob + (‖θStar‖ + 1) ^ 2) +
      2 * (L₁ + L₂) ^ 2 * effectiveStepSize κ μ α k *
        (∫ ω, term0 ω ∂prob + (‖θStar‖ + 1) ^ 2) by ring]

/-- **Theorem 2.1**: general finite-sample
mean-square error bound for noisy nonlinear stochastic approximation under Markovian and
martingale difference noise ($L = L_1 + L_2 \ge 1$):
$$\mathbb{E}[\|\theta_k - \theta^*\|^2] \le
\beta_1 \prod_{j=K}^{k-1} (1 - c_0 \alpha_j) +
\beta_2 \sum_{i=K}^{k-1} \hat{\alpha}_i \prod_{j=i+1}^{k-1} (1 - c_0 \alpha_j)$$
for all $k \ge K$, where $\beta_1 = (\|\theta_0\| + \|\theta_0 - \theta^*\| + 1)^2$ and
$\beta_2 = 130 L^2 (\|\theta^*\| + 1)^2$. -/
theorem saIter_mse_bound [Nontrivial 𝒳] [MeasurableSingletonClass 𝒳] [NeZero d]
    {κ : Kernel 𝒳 𝒳} [IsMarkovKernel κ]
    (hMC_proc : TauCeti.Probability.IsMarkovChain ℱ X κ prob)
    {F : 𝒳 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L₁ L₂ c₀ : ℝ}
    (hL₁ : IsUniformLipschitzSA F L₁) (hL1 : 1 ≤ L₁ + L₂)
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] {C ρ : ℝ}
    (hMC : IsGeomErgodicChain κ μ C ρ)
    {θStar : EuclideanSpace ℝ (Fin d)}
    (hc₀ : IsExponentiallyDissipativeSA (barF F μ) θStar c₀)
    {α : ℕ → ℝ} {K : ℕ}
    (hα : IsValidSAStepSize κ μ (L₁ + L₂) c₀ α K)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (θ₀ : EuclideanSpace ℝ (Fin d))
    (hW : IsMartingaleDiffNoise ℱ prob F α w θ₀ X L₂) {k : ℕ} (hk : K ≤ k) :
    ∫ ω, ‖saIter F α (fun n ↦ w n ω) θ₀ (fun n ↦ X n ω) k - θStar‖ ^ 2 ∂prob ≤
      (‖θ₀‖ + ‖θ₀ - θStar‖ + 1) ^ 2 * (∏ j ∈ Finset.Ico K k, (1 - c₀ * α j)) +
        (130 * (L₁ + L₂) ^ 2 * (‖θStar‖ + 1) ^ 2) *
          ∑ i ∈ Finset.Ico K k,
            effectiveStepSize κ μ α i * ∏ j ∈ Finset.Ico (i + 1) k, (1 - c₀ * α j) := by
  obtain ⟨hα_pos, hα_anti, _, hK_pos, hstep0, hK_mix, hstep_ge⟩ := hα
  have hα_nonneg : ∀ n, 0 ≤ α n := fun n ↦ (hα_pos n).le
  have hα0_le : α 0 ≤ 1 / (4 * (L₁ + L₂)) := by
    calc α 0 ≤ ∑ n ∈ Finset.Icc 0 (K - 1), α n :=
          Finset.single_le_sum (fun n _ ↦ hα_nonneg n) (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩)
      _ = stepSum α 0 (K - 1) := (stepSum_def α 0 (K - 1)).symm
      _ ≤ 1 / (4 * (L₁ + L₂)) := hstep0
  have hα0_half : α 0 < 1 / 2 := by
    have hquarter : 1 / (4 * (L₁ + L₂)) ≤ 1 / 4 := by
      rw [one_div_le_one_div (by positivity) (by positivity)]; linarith
    linarith
  have hc₀_le_L : c₀ ≤ L₁ + L₂ := by linarith [hc₀.alpha_le_L hL₁ (μ := μ), hW.1]
  have hfactor_nn : ∀ j, 0 ≤ 1 - c₀ * α j := by
    intro j
    have hL_pos : 0 < L₁ + L₂ := by linarith
    have hprod : c₀ * α j ≤ 1 / 4 := by
      calc c₀ * α j ≤ (L₁ + L₂) * (1 / (4 * (L₁ + L₂))) :=
            mul_le_mul hc₀_le_L ((hα_anti (Nat.zero_le j)).trans hα0_le) (hα_nonneg j) hL_pos.le
        _ = 1 / 4 := by field_simp [hL_pos.ne']
    linarith
  let u : ℕ → ℝ := fun m ↦ ∫ ω, ‖saIter F α (fun n ↦ w n ω) θ₀ (fun n ↦ X n ω) m - θStar‖ ^ 2 ∂prob
  let β₁ : ℝ := (‖θ₀‖ + ‖θ₀ - θStar‖ + 1) ^ 2
  let β₂ : ℝ := 130 * (L₁ + L₂) ^ 2 * (‖θStar‖ + 1) ^ 2
  have hrec : ∀ m ≥ K, u (m + 1) ≤ (1 - c₀ * α m) * u m + β₂ * effectiveStepSize κ μ α m := by
    intro m hm
    have hsm_lt := hstep_ge m hm
    have hsm_le : stepSum α (m - saMixingTime κ μ (α m)) (m - 1) ≤ 1 / (4 * (L₁ + L₂)) := by
      have h1 : c₀ / (130 * (L₁ + L₂) ^ 2) ≤ 1 / (4 * (L₁ + L₂)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      exact hsm_lt.le.trans h1
    have h1 := saIter_one_step_mse_bound hMC_proc hL₁ hL1 hMC hc₀ hα_anti hα_nonneg hα0_half
      θ₀ hW m (hK_mix m hm) hsm_le
    have heff_le : 130 * (L₁ + L₂) ^ 2 * effectiveStepSize κ μ α m ≤ c₀ * α m := by
      rw [effectiveStepSize_def]
      have h2 := (le_div_iff₀' (by positivity : 0 < 130 * (L₁ + L₂) ^ 2)).mp hsm_lt.le
      nlinarith [hα_nonneg m]
    have hu_nn : 0 ≤ u m := integral_nonneg fun ω ↦ sq_nonneg _
    dsimp [u, β₂] at h1 ⊢
    nlinarith
  have hind : u k ≤ u K * (∏ j ∈ Finset.Ico K k, (1 - c₀ * α j)) +
      β₂ * ∑ i ∈ Finset.Ico K k,
        effectiveStepSize κ μ α i * ∏ j ∈ Finset.Ico (i + 1) k, (1 - c₀ * α j) := by
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hprod_eq : (1 - c₀ * α m) * ∏ j ∈ Finset.Ico K m, (1 - c₀ * α j) =
          ∏ j ∈ Finset.Ico K (m + 1), (1 - c₀ * α j) := by
        rw [Finset.prod_Ico_succ_top hm, mul_comm]
      have hsum_eq : (1 - c₀ * α m) *
          (∑ i ∈ Finset.Ico K m,
            effectiveStepSize κ μ α i * ∏ j ∈ Finset.Ico (i + 1) m, (1 - c₀ * α j)) +
          effectiveStepSize κ μ α m =
          ∑ i ∈ Finset.Ico K (m + 1),
            effectiveStepSize κ μ α i * ∏ j ∈ Finset.Ico (i + 1) (m + 1), (1 - c₀ * α j) := by
        rw [Finset.sum_Ico_succ_top hm, Finset.Ico_self, Finset.prod_empty, mul_one,
          Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_Ico] at hi
        rw [Finset.prod_Ico_succ_top (by omega)]; ring
      calc u (m + 1) ≤ (1 - c₀ * α m) * u m + β₂ * effectiveStepSize κ μ α m := hrec m hm
        _ ≤ (1 - c₀ * α m) * (u K * (∏ j ∈ Finset.Ico K m, (1 - c₀ * α j)) +
              β₂ * ∑ i ∈ Finset.Ico K m,
                effectiveStepSize κ μ α i * ∏ j ∈ Finset.Ico (i + 1) m, (1 - c₀ * α j)) +
              β₂ * effectiveStepSize κ μ α m := by gcongr; exact hfactor_nn m
        _ = u K * (∏ j ∈ Finset.Ico K (m + 1), (1 - c₀ * α j)) +
              β₂ * ∑ i ∈ Finset.Ico K (m + 1),
                effectiveStepSize κ μ α i *
                  ∏ j ∈ Finset.Ico (i + 1) (m + 1), (1 - c₀ * α j) := by
            rw [← hprod_eq, ← hsum_eq]; ring
  have huK_le : u K ≤ β₁ := by
    calc u K ≤ ∫ _ω : Ω, β₁ ∂prob := by
          refine integral_mono
            (saIter_integrable_norm_sub_sq hL₁ hMC_proc.adapted α θ₀ θStar hW K)
            (integrable_const β₁) fun ω ↦ ?_
          exact saIter_init_norm_sub_sq_le hL₁ hW.1 hα_nonneg (fun n ↦ w n ω) θ₀ θStar
            (fun n ↦ X n ω) (fun n ↦ hW.2.2.2 n ω) hK_pos hstep0
      _ = β₁ := by simp
  have hprod_nn : 0 ≤ ∏ j ∈ Finset.Ico K k, (1 - c₀ * α j) :=
    Finset.prod_nonneg fun j _ ↦ hfactor_nn j
  exact hind.trans (add_le_add (mul_le_mul_of_nonneg_right huK_le hprod_nn) le_rfl)

end MainTheorem

end Papers.arxiv_1905_11425

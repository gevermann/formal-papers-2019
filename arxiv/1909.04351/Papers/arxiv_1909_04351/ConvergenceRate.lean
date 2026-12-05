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

public import Papers.arxiv_1909_04351.MainInequality

import Papers.arxiv_1909_04351.StepSizeBounds

/-!
# Convergence Rate of Running Averages for Distributed Subgradient Averaging

This module formalizes the `O(log k / √k)` convergence rate results for the running averages of
the distributed subgradient averaging iterates under the square-root diminishing step size
`sqrtStepSize ηStep k = ηStep / √(k + 1)`, building on the step-size partial sums and asymptotic
rate limits in `StepSizeBounds.lean`:

* Running-average consensus bounds (`theo2_i`, `theo2_i_bigO`, `theo2_i_tendsto`), feasibility of
  all cluster points (`theo2_ii`), objective-value convergence rate (`theo2_iii`), and the combined
  statements (`theo2_convergence_rate`, `theo2_of_infOften`).

## Main declarations

* `theo2_i`, `theo2_i_bigO`, `theo2_i_tendsto`: consensus of agent running averages at rate
  `O(log k / √k)`.
* `theo2_ii`: every cluster point of each agent's running average is feasible.
* `theo2_iii`: `O(log k / √k)` convergence rate for the sum of local objective values at the
  running averages.
* `theo2_convergence_rate`, `theo2_of_infOften`: combined convergence rate theorems under periodic
  and infinitely-often strong connectivity.

## Source correspondence

Formalizes Theorem 2 (Section 3.2.2, Equation (5)) and its proof in Appendix 7.6 of Romao,
Margellos, Notarstefano, and Papachristodoulou (`arXiv:1909.04351v2`).

## Formalization notes

In Appendix 7.6 (Equations (48)–(49)), the proof sets `α(r) = a (1 - 1 / √(r + 1))` and sums
`c(r)^2 / α(r)` over `r = 0, …, k`, which vanishes in the denominator at `r = 0`.
`theo2_vhat_bounds` instead fixes `α₁ k = α₂ k = 1 / 8` and `β₁ = 1 / 2` in
`alg1_sum_ineq_individual` and bounds running-average consensus without dividing by `L_ind`.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_1909_04351

/-! ### 1. Convergence Rate and Feasibility of Cluster Points -/

section ConvergenceRate

private lemma theo2_vhat_bounds {m n T : ℕ} [NeZero m]
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    {A : ℕ → Matrix (Fin m) (Fin m) ℝ} {η : ℝ}
    {x z g d : ℕ → Fin m → EuclideanSpace ℝ (Fin n)}
    (hprob : ConvexCompactProblem f X) (hA : NetworkWeightAssump A T η)
    {ηStep : ℝ} (hηStep : 0 < ηStep)
    (htraj : IsAlg1Trajectory f X A (sqrtStepSize ηStep) x z g d) :
    ∃ x₀Star : EuclideanSpace ℝ (Fin n), ∃ vhat : ℕ → EuclideanSpace ℝ (Fin n),
      ∃ C_A1 > 0, ∃ C_A2 > 0, ∃ C_B1 > 0, ∃ C_B2 > 0,
        IsMinimizer f X x₀Star ∧
        (∀ k, vhat k ∈ feasibleSet X) ∧
        (∀ k ≥ 1, totalObj f (vhat k) - totalObj f x₀Star ≤
          C_A1 / Real.sqrt k + C_A2 * (Real.log k / Real.sqrt k)) ∧
        (∀ k ≥ 1, ∑ i, ‖runningAvg (sqrtStepSize ηStep) x k i - vhat k‖ ≤
          C_B1 / Real.sqrt k + C_B2 * (Real.log k / Real.sqrt k)) := by
  let c : ℕ → ℝ := sqrtStepSize ηStep
  have hc_pos : ∀ r, 0 < c r := sqrtStepSize_pos hηStep
  have hc_nn : ∀ r, 0 ≤ c r := sqrtStepSize_nonneg hηStep.le
  have hc_anti : Antitone c := sqrtStepSize_antitone hηStep.le
  have hX' : ∀ i, (X i).Nonempty ∧ IsClosed (X i) ∧ Convex ℝ (X i) :=
    fun i ↦ ⟨hprob.nonempty_set i, hprob.isClosed i, hprob.convex i⟩
  obtain ⟨xbar, ρ, hρ, hball⟩ := exists_closedBall_subset_feasibleSet hprob
  obtain ⟨x₀Star, hx₀Star⟩ := exists_minimizer_of_convexCompactProblem hprob
  obtain ⟨L_ind, -, hLind⟩ := exists_individual_subgradBoundOn_convexHull hprob
  obtain ⟨D, -, hD⟩ := exists_union_diam_bound hprob.isCompact
  let vbar : ℕ → EuclideanSpace ℝ (Fin n) := fun r ↦ feasibleAvg X xbar ρ x r
  let vhat : ℕ → EuclideanSpace ℝ (Fin n) :=
    fun k ↦ runningAvg c (fun r (_ : Fin m) ↦ vbar r) k 0
  have hvbar_mem : ∀ r, vbar r ∈ feasibleSet X := fun r ↦
    feasibleAvg_mem_feasibleSet (fun i ↦ ⟨hprob.isClosed i, hprob.convex i⟩) hρ hball x r
  have hvhat_mem : ∀ k, vhat k ∈ feasibleSet X := fun k ↦
    runningAvg_mem_convex_of_pos hprob.convex_feasibleSet hc_pos
      (fun r (_ : Fin m) ↦ vbar r) k 0 (fun r ↦ hvbar_mem r)
  obtain ⟨β₂, hβ₂, β₃, hβ₃, hineq⟩ := alg1_sum_ineq_individual hprob hA htraj hc_nn hc_anti
    hx₀Star.mem hρ hball hLind (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨β₂', hβ₂', β₃', hβ₃', hweighted⟩ := weighted_sum_norm_sub_feasibleAvg_lt hρ hball hD hA
    (fun k i ↦ htraj.mem hX' k i) htraj.z_eq hc_nn hc_anti
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 2)
  set I₀ : ℝ := ∑ i, ‖x 0 i - x₀Star‖ ^ 2
  have hI₀_nn : 0 ≤ I₀ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  set M_coeff : ℝ := (m : ℝ) * L_ind ^ 2 * 16 + β₂
  have hM_pos : 0 < M_coeff := by
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
    have hL_nn : 0 ≤ (m : ℝ) * L_ind ^ 2 * 16 := by positivity
    linarith
  have hkey : ∀ N : ℕ,
      2 * ∑ t ∈ Finset.range (N + 1), c t * (totalObj f (vbar (t + 1)) - totalObj f x₀Star) +
        (1 / 4) * ∑ t ∈ Finset.range (N + 1), ∑ i, ‖alg1Error x z (t + 1) i‖ ^ 2 ≤
          I₀ + M_coeff * ∑ t ∈ Finset.range (N + 1), c t ^ 2 + β₃ := by
    intro N
    have hbase := hineq (fun _ ↦ 1 / 8) (fun _ ↦ 1 / 8)
      (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) N
    have hcoeff1 : (1 : ℝ) - 1 / 8 - 1 / 8 - 1 / 2 = 1 / 4 := by norm_num
    have hcoeff2 : (m : ℝ) * L_ind ^ 2 * ((1 / 8 + 1 / 8) / (1 / 8 * (1 / 8))) + β₂ =
        M_coeff := by
      dsimp only [M_coeff]; ring
    have hsum1 : ∑ k ∈ Finset.range (N + 1),
          ((1 : ℝ) - 1 / 8 - 1 / 8 - 1 / 2) * ∑ i, ‖alg1Error x z (k + 1) i‖ ^ 2 =
        (1 / 4) * ∑ t ∈ Finset.range (N + 1), ∑ i, ‖alg1Error x z (t + 1) i‖ ^ 2 := by
      rw [hcoeff1, ← Finset.mul_sum]
    have hsum2 : ∑ k ∈ Finset.range (N + 1),
          ((m : ℝ) * L_ind ^ 2 * ((1 / 8 + 1 / 8) / (1 / 8 * (1 / 8))) + β₂) *
            sqrtStepSize ηStep k ^ 2 =
        M_coeff * ∑ t ∈ Finset.range (N + 1), c t ^ 2 := by
      rw [hcoeff2, ← Finset.mul_sum]
    have hobj_eq : ∑ t ∈ Finset.range (N + 1),
          sqrtStepSize ηStep t * ∑ i, (f i (feasibleAvg X xbar ρ x (t + 1)) - f i x₀Star) =
        ∑ t ∈ Finset.range (N + 1), c t * (totalObj f (vbar (t + 1)) - totalObj f x₀Star) := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp only [totalObj_apply, Finset.sum_sub_distrib]
      rfl
    let F : ℕ → ℝ := fun t ↦ ∑ i, ‖x t i - x₀Star‖ ^ 2
    have hF_nn : 0 ≤ F (N + 1) := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have htele_eq : (∑ t ∈ Finset.range (N + 1), F t) -
        ∑ t ∈ Finset.range (N + 1), F (t + 1) = I₀ - F (N + 1) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ]
      dsimp only [F, I₀]
      ring
    rw [hsum1, hsum2, hobj_eq] at hbase
    have htele_le : (∑ t ∈ Finset.range (N + 1), ∑ i, ‖x t i - x₀Star‖ ^ 2) -
        ∑ t ∈ Finset.range (N + 1), ∑ i, ‖x (t + 1) i - x₀Star‖ ^ 2 ≤ I₀ := by
      change (∑ t ∈ Finset.range (N + 1), F t) - ∑ t ∈ Finset.range (N + 1), F (t + 1) ≤ I₀
      linarith
    linarith
  have hobj_sum_le : ∀ N : ℕ,
      ∑ t ∈ Finset.range (N + 1), c t * (totalObj f (vbar (t + 1)) - totalObj f x₀Star) ≤
        (I₀ + β₃) / 2 + (M_coeff / 2) * ∑ t ∈ Finset.range (N + 1), c t ^ 2 := by
    intro N
    have herr_nn :
        0 ≤ (1 / 4 : ℝ) * ∑ t ∈ Finset.range (N + 1), ∑ i, ‖alg1Error x z (t + 1) i‖ ^ 2 :=
      mul_nonneg (by norm_num)
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    linarith [hkey N]
  have herr_sum_le : ∀ N : ℕ,
      ∑ t ∈ Finset.range (N + 1), ∑ i, ‖alg1Error x z (t + 1) i‖ ^ 2 ≤
        4 * (I₀ + β₃) + 4 * M_coeff * ∑ t ∈ Finset.range (N + 1), c t ^ 2 := by
    intro N
    have hterm_nn : 0 ≤ ∑ t ∈ Finset.range (N + 1),
        c t * (totalObj f (vbar (t + 1)) - totalObj f x₀Star) :=
      Finset.sum_nonneg fun t _ ↦
        mul_nonneg (hc_nn t) (sub_nonneg.mpr (hx₀Star.le (hvbar_mem (t + 1))))
    linarith [hkey N]
  have hcons_sum_le : ∀ N : ℕ,
      ∑ t ∈ Finset.range (N + 1), c t * ∑ i, ‖x (t + 1) i - vbar (t + 1)‖ ≤
        (I₀ + β₃ + β₃' / 2) + (M_coeff + β₂' / 2) * ∑ t ∈ Finset.range (N + 1), c t ^ 2 := by
    intro N
    have hwt := (hweighted N).le
    have herr := herr_sum_le N
    linarith
  set ν : ℝ := ηStep * (2 - Real.sqrt 2)
  have hs2_lt2 : Real.sqrt 2 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hν_pos : 0 < ν := mul_pos hηStep (sub_pos.mpr hs2_lt2)
  set C_A1 : ℝ := ((I₀ + β₃) / 2 + (M_coeff / 2) * ηStep ^ 2) / ν
  set C_A2 : ℝ := ((M_coeff / 2) * ηStep ^ 2) / ν
  set K₁ : ℝ := I₀ + β₃ + β₃' / 2
  set K₂ : ℝ := M_coeff + β₂' / 2
  set C_B1 : ℝ := (K₁ + K₂ * ηStep ^ 2) / ν
  set C_B2 : ℝ := (K₂ * ηStep ^ 2) / ν
  have hCA1 : 0 < C_A1 := by positivity
  have hCA2 : 0 < C_A2 := by positivity
  have hK1 : 0 < K₁ := by positivity
  have hK2 : 0 < K₂ := by positivity
  have hCB1 : 0 < C_B1 := by positivity
  have hCB2 : 0 < C_B2 := by positivity
  refine ⟨x₀Star, vhat, C_A1, hCA1, C_A2, hCA2, C_B1, hCB1, C_B2, hCB2,
    hx₀Star, hvhat_mem, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · obtain ⟨N, rfl⟩ : ∃ N, k = N + 1 := ⟨k - 1, by omega⟩
    have hS_pos : 0 < stepSum c (N + 1) := stepSum_pos hc_pos hk
    have hS_ge : ν * Real.sqrt (N + 1 : ℕ) ≤ stepSum c (N + 1) := by
      simpa only [ν] using stepSum_sqrtStepSize_ge hηStep.le (N + 1)
    have hsqrt_pos : 0 < Real.sqrt (N + 1 : ℕ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast hk)
    have hinv_le : (stepSum c (N + 1))⁻¹ ≤ (ν * Real.sqrt (N + 1 : ℕ))⁻¹ :=
      inv_anti₀ (mul_pos hν_pos hsqrt_pos) hS_ge
    have hvhat_eq : vhat (N + 1) =
        ∑ r ∈ Finset.Icc 1 (N + 1), ((stepSum c (N + 1))⁻¹ * c r) • vbar r := by
      dsimp only [vhat]
      rw [runningAvg_of_pos c (fun r _ ↦ vbar r) hk 0, Finset.smul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [smul_smul]
    have hw_nn : ∀ r ∈ Finset.Icc 1 (N + 1), 0 ≤ (stepSum c (N + 1))⁻¹ * c r :=
      fun r _ ↦ mul_nonneg (inv_nonneg.mpr hS_pos.le) (hc_nn r)
    have hw_sum : ∑ r ∈ Finset.Icc 1 (N + 1), (stepSum c (N + 1))⁻¹ * c r = 1 := by
      rw [← Finset.mul_sum, ← stepSum_def, inv_mul_cancel₀ hS_pos.ne']
    have hjensen : totalObj f (vhat (N + 1)) ≤
        ∑ r ∈ Finset.Icc 1 (N + 1), ((stepSum c (N + 1))⁻¹ * c r) * totalObj f (vbar r) := by
      rw [hvhat_eq]
      simpa only [smul_eq_mul] using hprob.convexOn_totalObj.map_sum_le hw_nn hw_sum
        (fun r _ ↦ Set.mem_univ (vbar r))
    have hdiff_le : totalObj f (vhat (N + 1)) - totalObj f x₀Star ≤
        (stepSum c (N + 1))⁻¹ *
          ∑ r ∈ Finset.Icc 1 (N + 1), c r * (totalObj f (vbar r) - totalObj f x₀Star) := by
      have hstar_sum : totalObj f x₀Star =
          ∑ r ∈ Finset.Icc 1 (N + 1), ((stepSum c (N + 1))⁻¹ * c r) * totalObj f x₀Star := by
        rw [← Finset.sum_mul, hw_sum, one_mul]
      calc totalObj f (vhat (N + 1)) - totalObj f x₀Star
          = totalObj f (vhat (N + 1)) -
              ∑ r ∈ Finset.Icc 1 (N + 1), ((stepSum c (N + 1))⁻¹ * c r) * totalObj f x₀Star := by
            rw [← hstar_sum]
        _ ≤ (∑ r ∈ Finset.Icc 1 (N + 1), ((stepSum c (N + 1))⁻¹ * c r) * totalObj f (vbar r)) -
              ∑ r ∈ Finset.Icc 1 (N + 1), ((stepSum c (N + 1))⁻¹ * c r) * totalObj f x₀Star :=
            sub_le_sub_right hjensen _
        _ = (stepSum c (N + 1))⁻¹ *
              ∑ r ∈ Finset.Icc 1 (N + 1), c r * (totalObj f (vbar r) - totalObj f x₀Star) := by
            rw [← Finset.sum_sub_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            ring
    have hshift : ∑ r ∈ Finset.Icc 1 (N + 1), c r * (totalObj f (vbar r) - totalObj f x₀Star) ≤
        ∑ t ∈ Finset.range (N + 1), c t * (totalObj f (vbar (t + 1)) - totalObj f x₀Star) := by
      rw [sum_Icc_one_succ_eq_sum_range
        (fun r ↦ c r * (totalObj f (vbar r) - totalObj f x₀Star)) N]
      refine Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_right
        (hc_anti (Nat.le_succ t)) (sub_nonneg.mpr (hx₀Star.le (hvbar_mem (t + 1))))
    have hsq_sum := sum_range_sqrtStepSize_sq_le ηStep hk
    have hnum_le :
        ∑ t ∈ Finset.range (N + 1), c t * (totalObj f (vbar (t + 1)) - totalObj f x₀Star) ≤
          (I₀ + β₃) / 2 + (M_coeff / 2) * ηStep ^ 2 * (1 + Real.log (N + 1 : ℕ)) := by
      have h1 := hobj_sum_le N
      have h2 : (M_coeff / 2) * ∑ t ∈ Finset.range (N + 1), c t ^ 2 ≤
          (M_coeff / 2) * (ηStep ^ 2 * (1 + Real.log (N + 1 : ℕ))) :=
        mul_le_mul_of_nonneg_left hsq_sum (by positivity)
      linarith
    have hnum_nn : 0 ≤ ∑ r ∈ Finset.Icc 1 (N + 1),
        c r * (totalObj f (vbar r) - totalObj f x₀Star) :=
      Finset.sum_nonneg fun r _ ↦ mul_nonneg (hc_nn r) (sub_nonneg.mpr (hx₀Star.le (hvbar_mem r)))
    have hdiv_le : (stepSum c (N + 1))⁻¹ *
          ∑ r ∈ Finset.Icc 1 (N + 1), c r * (totalObj f (vbar r) - totalObj f x₀Star) ≤
        (ν * Real.sqrt (N + 1 : ℕ))⁻¹ *
          ((I₀ + β₃) / 2 + (M_coeff / 2) * ηStep ^ 2 * (1 + Real.log (N + 1 : ℕ))) :=
      mul_le_mul hinv_le (hshift.trans hnum_le) hnum_nn (by positivity)
    refine hdiff_le.trans (hdiv_le.trans_eq ?_)
    dsimp only [C_A1, C_A2]
    field_simp [hν_pos.ne', hsqrt_pos.ne']
    ring
  · obtain ⟨N, rfl⟩ : ∃ N, k = N + 1 := ⟨k - 1, by omega⟩
    have hS_pos : 0 < stepSum c (N + 1) := stepSum_pos hc_pos hk
    have hS_ge : ν * Real.sqrt (N + 1 : ℕ) ≤ stepSum c (N + 1) := by
      simpa only [ν] using stepSum_sqrtStepSize_ge hηStep.le (N + 1)
    have hsqrt_pos : 0 < Real.sqrt (N + 1 : ℕ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast hk)
    have hinv_le : (stepSum c (N + 1))⁻¹ ≤ (ν * Real.sqrt (N + 1 : ℕ))⁻¹ :=
      inv_anti₀ (mul_pos hν_pos hsqrt_pos) hS_ge
    have hpt : ∀ i : Fin m, ‖runningAvg c x (N + 1) i - vhat (N + 1)‖ ≤
        (stepSum c (N + 1))⁻¹ * ∑ r ∈ Finset.Icc 1 (N + 1), c r * ‖x r i - vbar r‖ := by
      intro i
      have hsub_eq : runningAvg c x (N + 1) i - vhat (N + 1) =
          (stepSum c (N + 1))⁻¹ • ∑ r ∈ Finset.Icc 1 (N + 1), c r • (x r i - vbar r) := by
        dsimp only [vhat]
        rw [runningAvg_of_pos c x hk i, runningAvg_of_pos c (fun r _ ↦ vbar r) hk 0,
          ← smul_sub, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun r _ ↦ (smul_sub _ _ _).symm
      rw [hsub_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hS_pos.le)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hS_pos.le)
      calc ‖∑ r ∈ Finset.Icc 1 (N + 1), c r • (x r i - vbar r)‖
          ≤ ∑ r ∈ Finset.Icc 1 (N + 1), ‖c r • (x r i - vbar r)‖ := norm_sum_le _ _
        _ = ∑ r ∈ Finset.Icc 1 (N + 1), c r * ‖x r i - vbar r‖ :=
            Finset.sum_congr rfl fun r _ ↦ by
              rw [norm_smul, Real.norm_of_nonneg (hc_nn r)]
    have hsum_i : ∑ i, ‖runningAvg c x (N + 1) i - vhat (N + 1)‖ ≤
        (stepSum c (N + 1))⁻¹ *
          ∑ r ∈ Finset.Icc 1 (N + 1), c r * ∑ i, ‖x r i - vbar r‖ := by
      calc ∑ i, ‖runningAvg c x (N + 1) i - vhat (N + 1)‖
          ≤ ∑ i, (stepSum c (N + 1))⁻¹ *
              ∑ r ∈ Finset.Icc 1 (N + 1), c r * ‖x r i - vbar r‖ :=
            Finset.sum_le_sum fun i _ ↦ hpt i
        _ = (stepSum c (N + 1))⁻¹ *
              ∑ i, ∑ r ∈ Finset.Icc 1 (N + 1), c r * ‖x r i - vbar r‖ :=
            (Finset.mul_sum _ _ _).symm
        _ = (stepSum c (N + 1))⁻¹ *
              ∑ r ∈ Finset.Icc 1 (N + 1), c r * ∑ i, ‖x r i - vbar r‖ := by
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ ↦ (Finset.mul_sum _ _ _).symm
    have hshift : ∑ r ∈ Finset.Icc 1 (N + 1), c r * ∑ i, ‖x r i - vbar r‖ ≤
        ∑ t ∈ Finset.range (N + 1), c t * ∑ i, ‖x (t + 1) i - vbar (t + 1)‖ := by
      rw [sum_Icc_one_succ_eq_sum_range (fun r ↦ c r * ∑ i, ‖x r i - vbar r‖) N]
      refine Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_right
        (hc_anti (Nat.le_succ t)) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    have hsq_sum := sum_range_sqrtStepSize_sq_le ηStep hk
    have hnum_le : ∑ t ∈ Finset.range (N + 1), c t * ∑ i, ‖x (t + 1) i - vbar (t + 1)‖ ≤
        K₁ + K₂ * ηStep ^ 2 * (1 + Real.log (N + 1 : ℕ)) := by
      have h1 := hcons_sum_le N
      have h2 : K₂ * ∑ t ∈ Finset.range (N + 1), c t ^ 2 ≤
          K₂ * (ηStep ^ 2 * (1 + Real.log (N + 1 : ℕ))) :=
        mul_le_mul_of_nonneg_left hsq_sum hK2.le
      dsimp only [K₁, K₂] at h1 h2 ⊢
      have h2' : (M_coeff + β₂' / 2) * ∑ t ∈ Finset.range (N + 1), c t ^ 2 ≤
          (M_coeff + β₂' / 2) * ηStep ^ 2 * (1 + Real.log (N + 1 : ℕ)) :=
        h2.trans_eq (by ring)
      linarith
    have hnum_nn : 0 ≤ ∑ r ∈ Finset.Icc 1 (N + 1), c r * ∑ i, ‖x r i - vbar r‖ :=
      Finset.sum_nonneg fun r _ ↦
        mul_nonneg (hc_nn r) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    have hdiv_le : (stepSum c (N + 1))⁻¹ *
          ∑ r ∈ Finset.Icc 1 (N + 1), c r * ∑ i, ‖x r i - vbar r‖ ≤
        (ν * Real.sqrt (N + 1 : ℕ))⁻¹ * (K₁ + K₂ * ηStep ^ 2 * (1 + Real.log (N + 1 : ℕ))) :=
      mul_le_mul hinv_le (hshift.trans hnum_le) hnum_nn (by positivity)
    refine hsum_i.trans (hdiv_le.trans_eq ?_)
    dsimp only [C_B1, C_B2]
    field_simp [hν_pos.ne', hsqrt_pos.ne']
    ring

/-- Explicit `O(1 / √k + log k / √k)` consensus bound for the running averages of distributed
subgradient averaging under `sqrtStepSize ηStep`. -/
theorem theo2_i {m n T : ℕ} [NeZero m]
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    {A : ℕ → Matrix (Fin m) (Fin m) ℝ} {η : ℝ}
    {x z g d : ℕ → Fin m → EuclideanSpace ℝ (Fin n)}
    (hprob : ConvexCompactProblem f X) (hA : NetworkWeightAssump A T η)
    {ηStep : ℝ} (hηStep : 0 < ηStep)
    (htraj : IsAlg1Trajectory f X A (sqrtStepSize ηStep) x z g d) :
    ∃ B₁ > 0, ∃ B₂ > 0, ∀ i j : Fin m, ∀ k ≥ 1,
      ‖runningAvg (sqrtStepSize ηStep) x k i - runningAvg (sqrtStepSize ηStep) x k j‖ ≤
        B₁ / Real.sqrt k + B₂ * (Real.log k / Real.sqrt k) := by
  obtain ⟨_, vhat, _, _, _, _, C_B1, hCB1, C_B2, hCB2, _, _, _, hvhat_bd⟩ :=
    theo2_vhat_bounds hprob hA hηStep htraj
  refine ⟨2 * C_B1, by positivity, 2 * C_B2, by positivity, fun i j k hk ↦ ?_⟩
  have hi : ‖runningAvg (sqrtStepSize ηStep) x k i - vhat k‖ ≤
      ∑ l, ‖runningAvg (sqrtStepSize ηStep) x k l - vhat k‖ :=
    Finset.single_le_sum
      (f := fun l ↦ ‖runningAvg (sqrtStepSize ηStep) x k l - vhat k‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
  have hj : ‖runningAvg (sqrtStepSize ηStep) x k j - vhat k‖ ≤
      ∑ l, ‖runningAvg (sqrtStepSize ηStep) x k l - vhat k‖ :=
    Finset.single_le_sum
      (f := fun l ↦ ‖runningAvg (sqrtStepSize ηStep) x k l - vhat k‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
  have htri : ‖runningAvg (sqrtStepSize ηStep) x k i - runningAvg (sqrtStepSize ηStep) x k j‖ ≤
      2 * ∑ l, ‖runningAvg (sqrtStepSize ηStep) x k l - vhat k‖ := by
    calc ‖runningAvg (sqrtStepSize ηStep) x k i - runningAvg (sqrtStepSize ηStep) x k j‖
        ≤ ‖runningAvg (sqrtStepSize ηStep) x k i - vhat k‖ +
            ‖vhat k - runningAvg (sqrtStepSize ηStep) x k j‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ (vhat k) _
      _ = ‖runningAvg (sqrtStepSize ηStep) x k i - vhat k‖ +
            ‖runningAvg (sqrtStepSize ηStep) x k j - vhat k‖ := by
          rw [norm_sub_rev (vhat k)]
      _ ≤ 2 * ∑ l, ‖runningAvg (sqrtStepSize ηStep) x k l - vhat k‖ := by linarith
  calc ‖runningAvg (sqrtStepSize ηStep) x k i - runningAvg (sqrtStepSize ηStep) x k j‖
      ≤ 2 * (C_B1 / Real.sqrt k + C_B2 * (Real.log k / Real.sqrt k)) :=
        htri.trans (mul_le_mul_of_nonneg_left (hvhat_bd k hk) (by norm_num))
    _ = 2 * C_B1 / Real.sqrt k + 2 * C_B2 * (Real.log k / Real.sqrt k) := by ring

/-- Pure `O(log k / √k)` consensus bound for the running averages for `k ≥ 2`. -/
theorem theo2_i_bigO {m n T : ℕ} [NeZero m]
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    {A : ℕ → Matrix (Fin m) (Fin m) ℝ} {η : ℝ}
    {x z g d : ℕ → Fin m → EuclideanSpace ℝ (Fin n)}
    (hprob : ConvexCompactProblem f X) (hA : NetworkWeightAssump A T η)
    {ηStep : ℝ} (hηStep : 0 < ηStep)
    (htraj : IsAlg1Trajectory f X A (sqrtStepSize ηStep) x z g d) :
    ∃ C > 0, ∀ i j : Fin m, ∀ k ≥ 2,
      ‖runningAvg (sqrtStepSize ηStep) x k i - runningAvg (sqrtStepSize ηStep) x k j‖ ≤
        C * (Real.log k / Real.sqrt k) := by
  obtain ⟨B₁, hB₁, B₂, hB₂, hbd⟩ := theo2_i hprob hA hηStep htraj
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨B₁ * (Real.log 2)⁻¹ + B₂, by positivity, fun i j k hk ↦ ?_⟩
  have hk1 : 1 ≤ k := by omega
  have hlog_le : Real.log 2 ≤ Real.log k := Real.log_le_log (by norm_num) (by exact_mod_cast hk)
  have hsqrt_nn : 0 ≤ Real.sqrt k := Real.sqrt_nonneg k
  have hone_le : 1 / Real.sqrt k ≤ (Real.log 2)⁻¹ * (Real.log k / Real.sqrt k) := by
    have hmul : 1 ≤ (Real.log 2)⁻¹ * Real.log k := by
      calc (1 : ℝ) = (Real.log 2)⁻¹ * Real.log 2 := (inv_mul_cancel₀ hlog2.ne').symm
        _ ≤ (Real.log 2)⁻¹ * Real.log k :=
            mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr hlog2.le)
    calc 1 / Real.sqrt k ≤ ((Real.log 2)⁻¹ * Real.log k) / Real.sqrt k :=
          div_le_div_of_nonneg_right hmul hsqrt_nn
      _ = (Real.log 2)⁻¹ * (Real.log k / Real.sqrt k) := by ring
  calc ‖runningAvg (sqrtStepSize ηStep) x k i - runningAvg (sqrtStepSize ηStep) x k j‖
      ≤ B₁ / Real.sqrt k + B₂ * (Real.log k / Real.sqrt k) := hbd i j k hk1
    _ = B₁ * (1 / Real.sqrt k) + B₂ * (Real.log k / Real.sqrt k) := by rw [mul_one_div]
    _ ≤ B₁ * ((Real.log 2)⁻¹ * (Real.log k / Real.sqrt k)) + B₂ * (Real.log k / Real.sqrt k) :=
        add_le_add (mul_le_mul_of_nonneg_left hone_le hB₁.le) le_rfl
    _ = (B₁ * (Real.log 2)⁻¹ + B₂) * (Real.log k / Real.sqrt k) := by ring

/-- Asymptotic consensus of agent running averages: `‖runningAvg c x k i - runningAvg c x k j‖ → 0`
as `k → ∞`. -/
theorem theo2_i_tendsto {m n T : ℕ} [NeZero m]
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    {A : ℕ → Matrix (Fin m) (Fin m) ℝ} {η : ℝ}
    {x z g d : ℕ → Fin m → EuclideanSpace ℝ (Fin n)}
    (hprob : ConvexCompactProblem f X) (hA : NetworkWeightAssump A T η)
    {ηStep : ℝ} (hηStep : 0 < ηStep)
    (htraj : IsAlg1Trajectory f X A (sqrtStepSize ηStep) x z g d) :
    ∀ i j : Fin m,
      Filter.Tendsto
        (fun k ↦ ‖runningAvg (sqrtStepSize ηStep) x k i -
          runningAvg (sqrtStepSize ηStep) x k j‖)
        Filter.atTop (nhds 0) := by
  obtain ⟨B₁, _, B₂, _, hbd⟩ := theo2_i hprob hA hηStep htraj
  intro i j
  have hnn : ∀ᶠ k : ℕ in Filter.atTop,
      0 ≤ ‖runningAvg (sqrtStepSize ηStep) x k i - runningAvg (sqrtStepSize ηStep) x k j‖ :=
    Filter.Eventually.of_forall fun _ ↦ norm_nonneg _
  have hle : ∀ᶠ k : ℕ in Filter.atTop,
      ‖runningAvg (sqrtStepSize ηStep) x k i - runningAvg (sqrtStepSize ηStep) x k j‖ ≤
        B₁ / Real.sqrt k + B₂ * (Real.log k / Real.sqrt k) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    exact hbd i j k hk
  exact squeeze_zero' hnn hle (tendsto_rate_bound_zero B₁ B₂)

/-- Every cluster point of any agent's running-average sequence belongs to `feasibleSet X`. -/
theorem theo2_ii {m n T : ℕ} [NeZero m]
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    {A : ℕ → Matrix (Fin m) (Fin m) ℝ} {η : ℝ}
    {x z g d : ℕ → Fin m → EuclideanSpace ℝ (Fin n)}
    (hprob : ConvexCompactProblem f X) (hA : NetworkWeightAssump A T η)
    {ηStep : ℝ} (hηStep : 0 < ηStep)
    (htraj : IsAlg1Trajectory f X A (sqrtStepSize ηStep) x z g d) :
    ∀ i : Fin m, ∀ a : EuclideanSpace ℝ (Fin n),
      MapClusterPt a Filter.atTop (fun k ↦ runningAvg (sqrtStepSize ηStep) x k i) →
        a ∈ feasibleSet X := by
  obtain ⟨_, vhat, _, _, _, _, C_B1, _, C_B2, _, _, hvhat_mem, _, hvhat_bd⟩ :=
    theo2_vhat_bounds hprob hA hηStep htraj
  intro i a ha
  have hdiff_tendsto : Filter.Tendsto
      (fun k ↦ vhat k - runningAvg (sqrtStepSize ηStep) x k i) Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnn : ∀ᶠ k : ℕ in Filter.atTop,
        0 ≤ ‖vhat k - runningAvg (sqrtStepSize ηStep) x k i‖ :=
      Filter.Eventually.of_forall fun _ ↦ norm_nonneg _
    have hle : ∀ᶠ k : ℕ in Filter.atTop,
        ‖vhat k - runningAvg (sqrtStepSize ηStep) x k i‖ ≤
          C_B1 / Real.sqrt k + C_B2 * (Real.log k / Real.sqrt k) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      rw [norm_sub_rev]
      exact (Finset.single_le_sum
        (f := fun l ↦ ‖runningAvg (sqrtStepSize ηStep) x k l - vhat k‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)).trans (hvhat_bd k hk)
    exact squeeze_zero' hnn hle (tendsto_rate_bound_zero C_B1 C_B2)
  rw [← hprob.isClosed_feasibleSet.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  have hfreq : ∃ᶠ k in Filter.atTop,
      runningAvg (sqrtStepSize ηStep) x k i ∈ Metric.ball a (ε / 2) :=
    (mapClusterPt_iff_frequently.mp ha) (Metric.ball a (ε / 2))
      (Metric.ball_mem_nhds a (half_pos hε))
  have hev : ∀ᶠ k in Filter.atTop,
      ‖vhat k - runningAvg (sqrtStepSize ηStep) x k i‖ < ε / 2 :=
    (tendsto_zero_iff_norm_tendsto_zero.mp hdiff_tendsto).eventually
      (Metric.ball_mem_nhds 0 (half_pos hε)) |>.mono fun k hk ↦ by
        simpa only [Metric.mem_ball, dist_zero_right, norm_norm] using hk
  obtain ⟨k, hk_ball, hk_diff⟩ := (hfreq.and_eventually hev).exists
  refine ⟨vhat k, hvhat_mem k, ?_⟩
  rw [Metric.mem_ball] at hk_ball
  rw [dist_comm]
  calc dist (vhat k) a
      ≤ dist (vhat k) (runningAvg (sqrtStepSize ηStep) x k i) +
          dist (runningAvg (sqrtStepSize ηStep) x k i) a := dist_triangle _ _ _
    _ = ‖vhat k - runningAvg (sqrtStepSize ηStep) x k i‖ +
          dist (runningAvg (sqrtStepSize ηStep) x k i) a := by rw [dist_eq_norm]
    _ < ε / 2 + ε / 2 := add_lt_add hk_diff hk_ball
    _ = ε := add_halves ε

/-- Objective-value convergence rate along the running averages:
`|∑ i, f i (runningAvg c x k i) - totalObj f xStar| ≤ B₁ / √k + B₂ * (log k / √k)`. -/
theorem theo2_iii {m n T : ℕ} [NeZero m]
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    {A : ℕ → Matrix (Fin m) (Fin m) ℝ} {η : ℝ}
    {x z g d : ℕ → Fin m → EuclideanSpace ℝ (Fin n)}
    (hprob : ConvexCompactProblem f X) (hA : NetworkWeightAssump A T η)
    {ηStep : ℝ} (hηStep : 0 < ηStep)
    (htraj : IsAlg1Trajectory f X A (sqrtStepSize ηStep) x z g d) :
    ∃ B₁ > 0, ∃ B₂ > 0, ∀ {xStar : EuclideanSpace ℝ (Fin n)}, IsMinimizer f X xStar →
      ∀ k ≥ 1,
        |∑ i, f i (runningAvg (sqrtStepSize ηStep) x k i) - totalObj f xStar| ≤
          B₁ / Real.sqrt k + B₂ * (Real.log k / Real.sqrt k) := by
  obtain ⟨x₀Star, vhat, C_A1, hCA1, C_A2, hCA2, C_B1, hCB1, C_B2, hCB2,
      hx₀Star, hvhat_mem, hvhat_obj, hvhat_bd⟩ :=
    theo2_vhat_bounds hprob hA hηStep htraj
  obtain ⟨L_ind, hL0, hLind⟩ := exists_individual_subgradBoundOn_convexHull hprob
  have hX' : ∀ i, (X i).Nonempty ∧ IsClosed (X i) ∧ Convex ℝ (X i) :=
    fun i ↦ ⟨hprob.nonempty_set i, hprob.isClosed i, hprob.convex i⟩
  have hconv_hull : Convex ℝ (convexHull ℝ (⋃ j, X j)) := convex_convexHull ℝ _
  have hc_pos : ∀ r, 0 < sqrtStepSize ηStep r := sqrtStepSize_pos hηStep
  have hx_avg_ch : ∀ k i,
      runningAvg (sqrtStepSize ηStep) x k i ∈ convexHull ℝ (⋃ j, X j) := fun k i ↦
    runningAvg_mem_convex_of_pos hconv_hull hc_pos x k i fun r ↦
      subset_convexHull ℝ (⋃ j, X j) (Set.mem_iUnion.mpr ⟨i, htraj.mem hX' r i⟩)
  have hvhat_ch : ∀ k, vhat k ∈ convexHull ℝ (⋃ j, X j) := fun k ↦
    subset_convexHull ℝ (⋃ j, X j)
      (Set.mem_iUnion.mpr ⟨0, feasibleSet_subset X 0 (hvhat_mem k)⟩)
  refine ⟨C_A1 + L_ind * C_B1, by positivity, C_A2 + L_ind * C_B2, by positivity,
    fun {xStar} hxStar k hk ↦ ?_⟩
  have hobj_eq : totalObj f xStar = totalObj f x₀Star :=
    le_antisymm (hxStar.le hx₀Star.mem) (hx₀Star.le hxStar.mem)
  have hdiff_split : ∑ i, f i (runningAvg (sqrtStepSize ηStep) x k i) - totalObj f x₀Star =
      (totalObj f (vhat k) - totalObj f x₀Star) +
        ∑ i, (f i (runningAvg (sqrtStepSize ηStep) x k i) - f i (vhat k)) := by
    simp only [totalObj_apply, Finset.sum_sub_distrib]
    ring
  have hobj_nn : 0 ≤ totalObj f (vhat k) - totalObj f x₀Star :=
    sub_nonneg.mpr (hx₀Star.le (hvhat_mem k))
  have hlip_sum : ∑ i, |f i (runningAvg (sqrtStepSize ηStep) x k i) - f i (vhat k)| ≤
      L_ind * ∑ i, ‖runningAvg (sqrtStepSize ηStep) x k i - vhat k‖ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact lipschitzOn_of_subgradBoundOn_convex (hprob.convexOn i) (hLind i)
      (runningAvg (sqrtStepSize ηStep) x k i) (hx_avg_ch k i) (vhat k) (hvhat_ch k)
  rw [hobj_eq, hdiff_split]
  calc |totalObj f (vhat k) - totalObj f x₀Star +
          ∑ i, (f i (runningAvg (sqrtStepSize ηStep) x k i) - f i (vhat k))|
      ≤ |totalObj f (vhat k) - totalObj f x₀Star| +
          |∑ i, (f i (runningAvg (sqrtStepSize ηStep) x k i) - f i (vhat k))| :=
        abs_add_le _ _
    _ ≤ (totalObj f (vhat k) - totalObj f x₀Star) +
          ∑ i, |f i (runningAvg (sqrtStepSize ηStep) x k i) - f i (vhat k)| := by
        rw [abs_of_nonneg hobj_nn]
        exact add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _)
    _ ≤ (totalObj f (vhat k) - totalObj f x₀Star) +
          L_ind * ∑ i, ‖runningAvg (sqrtStepSize ηStep) x k i - vhat k‖ :=
        add_le_add le_rfl hlip_sum
    _ ≤ (C_A1 / Real.sqrt k + C_A2 * (Real.log k / Real.sqrt k)) +
          L_ind * (C_B1 / Real.sqrt k + C_B2 * (Real.log k / Real.sqrt k)) :=
        add_le_add (hvhat_obj k hk) (mul_le_mul_of_nonneg_left (hvhat_bd k hk) hL0)
    _ = (C_A1 + L_ind * C_B1) / Real.sqrt k +
          (C_A2 + L_ind * C_B2) * (Real.log k / Real.sqrt k) := by ring

/-- Combined convergence-rate theorem for running averages under `sqrtStepSize ηStep`:
`O(log k / √k)` consensus, feasibility of all cluster points, and `O(log k / √k)`
objective-value suboptimality. -/
theorem theo2_convergence_rate {m n T : ℕ} [NeZero m]
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    {A : ℕ → Matrix (Fin m) (Fin m) ℝ} {η : ℝ}
    {x z g d : ℕ → Fin m → EuclideanSpace ℝ (Fin n)}
    (hprob : ConvexCompactProblem f X) (hA : NetworkWeightAssump A T η)
    {ηStep : ℝ} (hηStep : 0 < ηStep)
    (htraj : IsAlg1Trajectory f X A (sqrtStepSize ηStep) x z g d) :
    (∃ C > 0, ∀ i j : Fin m, ∀ k ≥ 2,
      ‖runningAvg (sqrtStepSize ηStep) x k i - runningAvg (sqrtStepSize ηStep) x k j‖ ≤
        C * (Real.log k / Real.sqrt k)) ∧
    (∀ i j : Fin m,
      Filter.Tendsto
        (fun k ↦ ‖runningAvg (sqrtStepSize ηStep) x k i -
          runningAvg (sqrtStepSize ηStep) x k j‖)
        Filter.atTop (nhds 0)) ∧
    (∀ i : Fin m, ∀ a : EuclideanSpace ℝ (Fin n),
      MapClusterPt a Filter.atTop (fun k ↦ runningAvg (sqrtStepSize ηStep) x k i) →
        a ∈ feasibleSet X) ∧
    (∃ B₁ > 0, ∃ B₂ > 0, ∀ {xStar : EuclideanSpace ℝ (Fin n)}, IsMinimizer f X xStar →
      ∀ k ≥ 1,
        |∑ i, f i (runningAvg (sqrtStepSize ηStep) x k i) - totalObj f xStar| ≤
          B₁ / Real.sqrt k + B₂ * (Real.log k / Real.sqrt k)) :=
  ⟨theo2_i_bigO hprob hA hηStep htraj, theo2_i_tendsto hprob hA hηStep htraj,
    theo2_ii hprob hA hηStep htraj, theo2_iii hprob hA hηStep htraj⟩

/-- Corollary of `theo2_convergence_rate` assuming infinitely-often strong connectivity
`InfOftenStronglyConnected A T`. -/
theorem theo2_of_infOften {m n T : ℕ} [NeZero m]
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    {A : ℕ → Matrix (Fin m) (Fin m) ℝ} {η : ℝ}
    {x z g d : ℕ → Fin m → EuclideanSpace ℝ (Fin n)}
    (hprob : ConvexCompactProblem f X)
    (hη₀ : 0 < η) (hη₁ : η < 1) (hds : ∀ k, A k ∈ doublyStochastic ℝ (Fin m))
    (hdiag : ∀ k i, η ≤ A k i i) (hpos : ∀ k i j, 0 < A k i j → η ≤ A k i j)
    (hinf : InfOftenStronglyConnected A T)
    {ηStep : ℝ} (hηStep : 0 < ηStep)
    (htraj : IsAlg1Trajectory f X A (sqrtStepSize ηStep) x z g d) :
    (∃ C > 0, ∀ i j : Fin m, ∀ k ≥ 2,
      ‖runningAvg (sqrtStepSize ηStep) x k i - runningAvg (sqrtStepSize ηStep) x k j‖ ≤
        C * (Real.log k / Real.sqrt k)) ∧
    (∀ i j : Fin m,
      Filter.Tendsto
        (fun k ↦ ‖runningAvg (sqrtStepSize ηStep) x k i -
          runningAvg (sqrtStepSize ηStep) x k j‖)
        Filter.atTop (nhds 0)) ∧
    (∀ i : Fin m, ∀ a : EuclideanSpace ℝ (Fin n),
      MapClusterPt a Filter.atTop (fun k ↦ runningAvg (sqrtStepSize ηStep) x k i) →
        a ∈ feasibleSet X) ∧
    (∃ B₁ > 0, ∃ B₂ > 0, ∀ {xStar : EuclideanSpace ℝ (Fin n)}, IsMinimizer f X xStar →
      ∀ k ≥ 1,
        |∑ i, f i (runningAvg (sqrtStepSize ηStep) x k i) - totalObj f xStar| ≤
          B₁ / Real.sqrt k + B₂ * (Real.log k / Real.sqrt k)) :=
  theo2_convergence_rate hprob (NetworkWeightAssump.of_infOften hη₀ hη₁ hds hdiag hpos hinf)
    hηStep htraj

end ConvergenceRate

end Papers.arxiv_1909_04351

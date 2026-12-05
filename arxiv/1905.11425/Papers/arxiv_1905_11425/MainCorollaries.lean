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

public import Papers.arxiv_1905_11425.FiniteSampleBounds
public import Papers.arxiv_1905_11425.QLearningBounds
public import Papers.arxiv_1905_11425.StepSizeSchedules

/-!
# Explicit Finite-Sample Rate Corollaries for Nonlinear SA and Linear $Q$-Learning

Combines the general finite-sample mean-square error bound (`saIter_mse_bound`), the constant and
diminishing step-size schedule analyses (`StepSizeSchedules`), and the linear $Q$-learning
stochastic approximation reduction (`QLearningBounds`) to establish explicit finite-sample
convergence bounds for constant and diminishing step sizes.

## Main declarations

* `Papers.arxiv_1905_11425.saIter_constant_step_size_bound`: explicit geometric convergence to a
  ball of radius proportional to $\epsilon t_\epsilon$ for constant step sizes (Corollary 1).
* `Papers.arxiv_1905_11425.saIter_diminishing_step_size_xi_one_lt`,
  `Papers.arxiv_1905_11425.saIter_diminishing_step_size_xi_one_eq`,
  `Papers.arxiv_1905_11425.saIter_diminishing_step_size_xi_one_gt`,
  `Papers.arxiv_1905_11425.saIter_diminishing_step_size_xi_lt_one`: existential and explicit
  polynomial and sub-geometric convergence rates for diminishing step sizes
  $\epsilon_k = \epsilon / (k + h)^\xi$ with $\xi \in (0, 1]$ (Corollary 2).
* `Papers.arxiv_1905_11425.qLearning_constant_step_size_bound`: explicit finite-sample MSE bound
  for $Q$-learning with linear function approximation under constant step sizes (Theorem 3.1 (1)).
* `Papers.arxiv_1905_11425.qLearning_diminishing_step_size_bound`: existential $O(\ln(k) / k)$
  finite-sample MSE bound for $Q$-learning with linear function approximation under diminishing
  step sizes $\epsilon_k = \epsilon / (k + h)$ with $\epsilon > 2 / \kappa$ (Theorem 3.1 (2)).

## Source correspondence

Corresponds to `QLFA_Paper.tex` (`arXiv:1905.11425v7`,
Subsections 2.1 and 3.2):
* Corollary 1 (`saIter_constant_step_size_bound`).
* Corollary 2 (`saIter_diminishing_step_size_xi_one_lt`,
  `saIter_diminishing_step_size_xi_one_eq`, `saIter_diminishing_step_size_xi_one_gt`,
  `saIter_diminishing_step_size_xi_lt_one`).
* Theorem 3.1 (1) (`qLearning_constant_step_size_bound`).
* Theorem 3.1 (2) (`qLearning_diminishing_step_size_bound`).
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_1905_11425

private lemma c0_mul_diminishing_le_one {𝒳 : Type*} [MeasurableSpace 𝒳]
    {κ : Kernel 𝒳 𝒳} {μ : Measure 𝒳} {L c₀ ε h ξ : ℝ} {K : ℕ}
    (hL : 0 < L) (hc₀L : c₀ ≤ L) (hε0 : 0 < ε) (hh : 0 < h) (hξ : 0 < ξ)
    (hvalid : IsValidSAStepSize κ μ L c₀ (diminishingStepSize ε h ξ) K) :
    c₀ * ε / ((K : ℝ) + h) ^ ξ ≤ 1 := by
  have hε_anti : Antitone (diminishingStepSize ε h ξ) := diminishingStepSize_antitone hε0 hh hξ
  have hK_le : diminishingStepSize ε h ξ K ≤ 1 / (4 * L) := by
    have h0_mem : 0 ∈ Finset.Icc 0 (K - 1) := Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩
    calc diminishingStepSize ε h ξ K
        ≤ diminishingStepSize ε h ξ 0 := hε_anti (Nat.zero_le K)
      _ ≤ ∑ n ∈ Finset.Icc 0 (K - 1), diminishingStepSize ε h ξ n :=
          Finset.single_le_sum (fun n _ ↦ (diminishingStepSize_pos hε0 hh n).le) h0_mem
      _ = stepSum (diminishingStepSize ε h ξ) 0 (K - 1) := (stepSum_def _ _ _).symm
      _ ≤ 1 / (4 * L) := hvalid.2.2.2.2.1
  rw [diminishingStepSize_apply] at hK_le
  have hprod : c₀ * (ε / ((K : ℝ) + h) ^ ξ) ≤ L * (1 / (4 * L)) :=
    mul_le_mul hc₀L hK_le (by positivity) hL.le
  have hquarter : L * (1 / (4 * L)) = 1 / 4 := by field_simp [hL.ne']
  rw [mul_div_assoc]
  linarith

/-! ### 1. Explicit Rate Corollaries for Nonlinear SA (Corollaries 1 & 2) -/

section NonlinearSACorollaries

variable {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
  [Nontrivial 𝒳] [MeasurableSingletonClass 𝒳]
  {prob : Measure Ω} [IsProbabilityMeasure prob]
  {ℱ : Filtration ℕ ‹MeasurableSpace Ω›} {X : ℕ → Ω → 𝒳}

/-- **Corollary 1**: when using a constant step size $\epsilon_k \equiv \epsilon \in (0, 1/2)$
satisfying $\epsilon t_\epsilon < c_0 / (130 L^2)$ with $L = L_1 + L_2 \ge 1$, the iterates of
nonlinear stochastic approximation satisfy
$$\mathbb{E}[\|\theta_k - \theta^*\|^2] \le
\beta_1 (1 - c_0 \epsilon)^{k - t_\epsilon} + \beta_2 \epsilon t_\epsilon / c_0$$
for all $k \ge t_\epsilon$, where $\beta_1 = (\|\theta_0\| + \|\theta_0 - \theta^*\| + 1)^2$ and
$\beta_2 = 130 L^2 (\|\theta^*\| + 1)^2$. -/
theorem saIter_constant_step_size_bound
    {κ : Kernel 𝒳 𝒳} [IsMarkovKernel κ]
    (hMC_proc : TauCeti.Probability.IsMarkovChain ℱ X κ prob)
    {d : ℕ} [NeZero d] {F : 𝒳 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L₁ L₂ c₀ ε : ℝ}
    (hL₁ : IsUniformLipschitzSA F L₁) (hL1 : 1 ≤ L₁ + L₂)
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] {C ρ : ℝ}
    (hMC : IsGeomErgodicChain κ μ C ρ)
    {θStar : EuclideanSpace ℝ (Fin d)}
    (hc₀ : IsExponentiallyDissipativeSA (barF F μ) θStar c₀)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (θ₀ : EuclideanSpace ℝ (Fin d))
    (hW : IsMartingaleDiffNoise ℱ prob F (fun _ ↦ ε) w θ₀ X L₂)
    (hε0 : 0 < ε) (hε_half : ε < 1 / 2)
    (ht_bound : ε * (saMixingTime κ μ ε : ℝ) < c₀ / (130 * (L₁ + L₂) ^ 2))
    {k : ℕ} (hk : saMixingTime κ μ ε ≤ k) :
    ∫ ω, ‖saIter F (fun _ ↦ ε) (fun n ↦ w n ω) θ₀ (fun n ↦ X n ω) k - θStar‖ ^ 2 ∂prob ≤
      (‖θ₀‖ + ‖θ₀ - θStar‖ + 1) ^ 2 * (1 - c₀ * ε) ^ (k - saMixingTime κ μ ε) +
        (130 * (L₁ + L₂) ^ 2 * (‖θStar‖ + 1) ^ 2) * ε * (saMixingTime κ μ ε : ℝ) / c₀ := by
  have hc₀L : c₀ ≤ L₁ + L₂ := by linarith [hc₀.alpha_le_L hL₁, hW.1]
  have ht_pos : 0 < saMixingTime κ μ ε :=
    Nat.succ_le_iff.mp (one_le_saMixingTime hMC hε0 hε_half)
  have hε1 : ε < 1 := by linarith
  have hvalid : IsValidSAStepSize κ μ (L₁ + L₂) c₀ (fun _ ↦ ε) (saMixingTime κ μ ε) :=
    constantStepSize_isValidSAStepSize κ μ hL1 hc₀L hε0 hε1 ht_pos ht_bound
  have hmse := saIter_mse_bound hMC_proc hL₁ hL1 hMC hc₀ hvalid θ₀ hW hk
  have hc₀ε : c₀ * ε ≤ 1 := by
    have ht1 : (1 : ℝ) ≤ (saMixingTime κ μ ε : ℝ) := by exact_mod_cast ht_pos
    have hL_pos : 0 < L₁ + L₂ := by linarith
    have hε_le : ε ≤ c₀ / (130 * (L₁ + L₂) ^ 2) := by nlinarith
    have hsmall : c₀ / (130 * (L₁ + L₂) ^ 2) ≤ 1 / (4 * (L₁ + L₂)) := by
      have ha : c₀ / (130 * (L₁ + L₂) ^ 2) ≤ (L₁ + L₂) / (130 * (L₁ + L₂) ^ 2) :=
        div_le_div_of_nonneg_right hc₀L (by positivity)
      have hb : (L₁ + L₂) / (130 * (L₁ + L₂) ^ 2) = 1 / (130 * (L₁ + L₂)) := by
        field_simp [hL_pos.ne']
      have hc : 1 / (130 * (L₁ + L₂)) ≤ 1 / (4 * (L₁ + L₂)) :=
        one_div_le_one_div_of_le (by linarith) (by linarith)
      linarith
    have hprod : c₀ * ε ≤ (L₁ + L₂) * (1 / (4 * (L₁ + L₂))) :=
      mul_le_mul hc₀L (hε_le.trans hsmall) hε0.le hL_pos.le
    have hquarter : (L₁ + L₂) * (1 / (4 * (L₁ + L₂))) = 1 / 4 := by
      field_simp [hL_pos.ne']
    linarith
  have hrhs := constantStepSize_rhs_le
    (β₁ := (‖θ₀‖ + ‖θ₀ - θStar‖ + 1) ^ 2)
    (β₂ := 130 * (L₁ + L₂) ^ 2 * (‖θStar‖ + 1) ^ 2)
    hc₀.pos hε0 hc₀ε (by positivity) ht_pos hk
  have heff :
      ∑ i ∈ Finset.Ico (saMixingTime κ μ ε) k,
        effectiveStepSize κ μ (fun _ ↦ ε) i *
          ∏ _j ∈ Finset.Ico (i + 1) k, (1 - c₀ * ε) =
      ∑ i ∈ Finset.Ico (saMixingTime κ μ ε) k,
        (ε * stepSum (fun _ ↦ ε) (i - saMixingTime κ μ ε) (i - 1)) *
          ∏ _j ∈ Finset.Ico (i + 1) k, (1 - c₀ * ε) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [effectiveStepSize_def]
  rw [heff] at hmse
  exact hmse.trans hrhs

private lemma saIter_mse_le_diminishingBoundRHS
    {κ : Kernel 𝒳 𝒳} [IsMarkovKernel κ]
    (hMC_proc : TauCeti.Probability.IsMarkovChain ℱ X κ prob)
    {d : ℕ} [NeZero d] {F : 𝒳 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L₁ L₂ c₀ ε h ξ L₃ : ℝ} {K k : ℕ}
    (hL₁ : IsUniformLipschitzSA F L₁) (hL1 : 1 ≤ L₁ + L₂)
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] {C ρ : ℝ}
    (hMC : IsGeomErgodicChain κ μ C ρ)
    {θStar : EuclideanSpace ℝ (Fin d)}
    (hc₀ : IsExponentiallyDissipativeSA (barF F μ) θStar c₀)
    (hε0 : 0 < ε) (hh : 1 ≤ h) (hξ : ξ ∈ Set.Ioc (0 : ℝ) 1) (hL₃_pos : 0 < L₃)
    (hmix_log : ∀ δ ∈ Set.Ioc (0 : ℝ) 1,
      (saMixingTime κ μ δ : ℝ) ≤ L₃ * (Real.log (1 / δ) + 1))
    (hvalid : IsValidSAStepSize κ μ (L₁ + L₂) c₀ (diminishingStepSize ε h ξ) K)
    (heff_le : ∀ m ≥ K, effectiveStepSize κ μ (diminishingStepSize ε h ξ) m ≤
      2 * (saMixingTime κ μ (diminishingStepSize ε h ξ m) : ℝ) *
        (diminishingStepSize ε h ξ m) ^ 2)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (θ₀ : EuclideanSpace ℝ (Fin d))
    (hW : IsMartingaleDiffNoise ℱ prob F (diminishingStepSize ε h ξ) w θ₀ X L₂)
    (hk : K ≤ k) :
    ∫ ω, ‖saIter F (diminishingStepSize ε h ξ) (fun n ↦ w n ω) θ₀
        (fun n ↦ X n ω) k - θStar‖ ^ 2 ∂prob ≤
      diminishingBoundRHS
        ((‖θ₀‖ + ‖θ₀ - θStar‖ + 1) ^ 2) (130 * (L₁ + L₂) ^ 2 * (‖θStar‖ + 1) ^ 2)
        ε h ξ c₀ L₃ K k := by
  have hh_pos : 0 < h := by linarith
  have hε_pos : ∀ n, 0 < diminishingStepSize ε h ξ n :=
    fun n ↦ diminishingStepSize_pos hε0 hh_pos n
  have hε_anti : Antitone (diminishingStepSize ε h ξ) :=
    diminishingStepSize_antitone hε0 hh_pos hξ.1
  have hmse := saIter_mse_bound hMC_proc hL₁ hL1 hMC hc₀ hvalid θ₀ hW hk
  have hc₀L : c₀ ≤ L₁ + L₂ := by linarith [hc₀.alpha_le_L hL₁, hW.1]
  have hL_pos : 0 < L₁ + L₂ := by linarith
  have hfactor_nn : ∀ j, 0 ≤ 1 - c₀ * diminishingStepSize ε h ξ j := by
    intro j
    have hj_le : diminishingStepSize ε h ξ j ≤ 1 / (4 * (L₁ + L₂)) := by
      have h0_mem : (0 : ℕ) ∈ Finset.Icc (0 : ℕ) (K - 1) :=
        Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le (K - 1)⟩
      calc diminishingStepSize ε h ξ j
          ≤ diminishingStepSize ε h ξ 0 := hε_anti (Nat.zero_le j)
        _ ≤ ∑ n ∈ Finset.Icc 0 (K - 1), diminishingStepSize ε h ξ n :=
            Finset.single_le_sum (fun n _ ↦ (hε_pos n).le) h0_mem
        _ = stepSum (diminishingStepSize ε h ξ) 0 (K - 1) := (stepSum_def _ _ _).symm
        _ ≤ 1 / (4 * (L₁ + L₂)) := hvalid.2.2.2.2.1
    have hprod : c₀ * diminishingStepSize ε h ξ j ≤ 1 / 4 := by
      calc c₀ * diminishingStepSize ε h ξ j
          ≤ (L₁ + L₂) * (1 / (4 * (L₁ + L₂))) :=
            mul_le_mul hc₀L hj_le (hε_pos j).le hL_pos.le
        _ = 1 / 4 := by field_simp [hL_pos.ne']
    linarith
  rw [diminishingBoundRHS_def]
  refine hmse.trans ?_
  refine add_le_add_right ?_ _
  have hβ₂_nn : 0 ≤ 130 * (L₁ + L₂) ^ 2 * (‖θStar‖ + 1) ^ 2 := by positivity
  have hsum_bound :
      ∑ i ∈ Finset.Ico K k,
        effectiveStepSize κ μ (diminishingStepSize ε h ξ) i *
          ∏ j ∈ Finset.Ico (i + 1) k, (1 - c₀ * diminishingStepSize ε h ξ j) ≤
      ∑ i ∈ Finset.Ico K k,
        (2 * ε ^ 2 * L₃ * (Real.log (((k : ℝ) + h) / ε) + 1)) *
          ((1 / ((i : ℝ) + h) ^ (2 * ξ)) *
            ∏ j ∈ Finset.Ico (i + 1) k, (1 - c₀ * diminishingStepSize ε h ξ j)) := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [Finset.mem_Ico] at hi
    have hprod_nn :
        0 ≤ ∏ j ∈ Finset.Ico (i + 1) k, (1 - c₀ * diminishingStepSize ε h ξ j) :=
      Finset.prod_nonneg fun j _ ↦ hfactor_nn j
    have hδ_mem : diminishingStepSize ε h ξ i ∈ Set.Ioc (0 : ℝ) 1 :=
      ⟨hε_pos i, (hε_anti (Nat.zero_le i)).trans hvalid.2.2.1.le⟩
    have ht_le : (saMixingTime κ μ (diminishingStepSize ε h ξ i) : ℝ) ≤
        L₃ * (Real.log (((k : ℝ) + h) / ε) + 1) := by
      refine (hmix_log _ hδ_mem).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hL₃_pos.le
      refine add_le_add_left (Real.log_le_log (div_pos zero_lt_one (hε_pos i)) ?_) 1
      rw [diminishingStepSize_apply, one_div_div]
      have hik_real : (i : ℝ) + h ≤ (k : ℝ) + h := by
        have hik : (i : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hi.2.le
        linarith
      have hpow_le : ((i : ℝ) + h) ^ ξ ≤ ((k : ℝ) + h) ^ (1 : ℝ) := by
        calc ((i : ℝ) + h) ^ ξ ≤ ((k : ℝ) + h) ^ ξ :=
              Real.rpow_le_rpow (by positivity) hik_real hξ.1.le
          _ ≤ ((k : ℝ) + h) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) k]) hξ.2
      rw [Real.rpow_one] at hpow_le
      exact div_le_div_of_nonneg_right hpow_le hε0.le
    have hstep_sq :
        (diminishingStepSize ε h ξ i) ^ 2 = ε ^ 2 * (1 / ((i : ℝ) + h) ^ (2 * ξ)) := by
      rw [diminishingStepSize_apply, div_pow, ← Real.rpow_natCast (((i : ℝ) + h) ^ ξ) 2,
        ← Real.rpow_mul (by positivity)]
      ring_nf
    calc effectiveStepSize κ μ (diminishingStepSize ε h ξ) i *
          ∏ j ∈ Finset.Ico (i + 1) k, (1 - c₀ * diminishingStepSize ε h ξ j)
        ≤ (2 * (saMixingTime κ μ (diminishingStepSize ε h ξ i) : ℝ) *
            (diminishingStepSize ε h ξ i) ^ 2) *
          ∏ j ∈ Finset.Ico (i + 1) k, (1 - c₀ * diminishingStepSize ε h ξ j) :=
          mul_le_mul_of_nonneg_right (heff_le i hi.1) hprod_nn
      _ ≤ (2 * (L₃ * (Real.log (((k : ℝ) + h) / ε) + 1)) *
            (ε ^ 2 * (1 / ((i : ℝ) + h) ^ (2 * ξ)))) *
          ∏ j ∈ Finset.Ico (i + 1) k, (1 - c₀ * diminishingStepSize ε h ξ j) := by
          refine mul_le_mul_of_nonneg_right ?_ hprod_nn
          rw [← hstep_sq]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left ht_le zero_le_two) (sq_nonneg _)
      _ = (2 * ε ^ 2 * L₃ * (Real.log (((k : ℝ) + h) / ε) + 1)) *
          ((1 / ((i : ℝ) + h) ^ (2 * ξ)) *
            ∏ j ∈ Finset.Ico (i + 1) k, (1 - c₀ * diminishingStepSize ε h ξ j)) := by ring
  calc (130 * (L₁ + L₂) ^ 2 * (‖θStar‖ + 1) ^ 2) *
        ∑ i ∈ Finset.Ico K k,
          effectiveStepSize κ μ (diminishingStepSize ε h ξ) i *
            ∏ j ∈ Finset.Ico (i + 1) k, (1 - c₀ * diminishingStepSize ε h ξ j)
      ≤ (130 * (L₁ + L₂) ^ 2 * (‖θStar‖ + 1) ^ 2) *
        ∑ i ∈ Finset.Ico K k,
          (2 * ε ^ 2 * L₃ * (Real.log (((k : ℝ) + h) / ε) + 1)) *
            ((1 / ((i : ℝ) + h) ^ (2 * ξ)) *
              ∏ j ∈ Finset.Ico (i + 1) k, (1 - c₀ * diminishingStepSize ε h ξ j)) :=
        mul_le_mul_of_nonneg_left hsum_bound hβ₂_nn
    _ = 2 * (130 * (L₁ + L₂) ^ 2 * (‖θStar‖ + 1) ^ 2) * ε ^ 2 * L₃ *
          (Real.log (((k : ℝ) + h) / ε) + 1) *
          ∑ i ∈ Finset.Ico K k,
            (1 / ((i : ℝ) + h) ^ (2 * ξ)) *
              ∏ j ∈ Finset.Ico (i + 1) k, (1 - c₀ * diminishingStepSize ε h ξ j) := by
        rw [← Finset.mul_sum]; ring

private lemma saIter_diminishing_xi_one_setup
    {κ : Kernel 𝒳 𝒳} [IsMarkovKernel κ]
    (hMC_proc : TauCeti.Probability.IsMarkovChain ℱ X κ prob)
    {d : ℕ} [NeZero d] {F : 𝒳 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L₁ L₂ c₀ ε : ℝ}
    (hL₁ : IsUniformLipschitzSA F L₁) (hL1 : 1 ≤ L₁ + L₂)
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] {C ρ : ℝ}
    (hMC : IsGeomErgodicChain κ μ C ρ)
    {θStar : EuclideanSpace ℝ (Fin d)}
    (hc₀ : IsExponentiallyDissipativeSA (barF F μ) θStar c₀)
    (w : ℝ → ℕ → Ω → EuclideanSpace ℝ (Fin d)) (θ₀ : EuclideanSpace ℝ (Fin d))
    (hW : ∀ h ≥ 1,
      IsMartingaleDiffNoise ℱ prob F (diminishingStepSize ε h 1) (w h) θ₀ X L₂)
    (hε0 : 0 < ε) :
    ∃ L₃ > 0, ∃ h ≥ 1, ∃ K : ℕ, 0 < K ∧ ε ≤ h ∧
      (∀ δ ∈ Set.Ioc (0 : ℝ) 1, (saMixingTime κ μ δ : ℝ) ≤ L₃ * (Real.log (1 / δ) + 1)) ∧
      c₀ * ε / ((K : ℝ) + h) ^ (1 : ℝ) ≤ 1 ∧
      ∀ {k : ℕ}, K ≤ k →
        ∫ ω, ‖saIter F (diminishingStepSize ε h 1) (fun n ↦ w h n ω) θ₀
            (fun n ↦ X n ω) k - θStar‖ ^ 2 ∂prob ≤
          diminishingBoundRHS
            ((‖θ₀‖ + ‖θ₀ - θStar‖ + 1) ^ 2) (130 * (L₁ + L₂) ^ 2 * (‖θStar‖ + 1) ^ 2)
            ε h 1 c₀ L₃ K k := by
  have hL₂_nn : 0 ≤ L₂ := (hW 1 le_rfl).1
  have hc₀L : c₀ ≤ L₁ + L₂ := by linarith [hc₀.alpha_le_L hL₁]
  obtain ⟨L₃, hL₃, h, hh1, K, hK_pos, hεh, _, hmix_log, hvalid, heff⟩ :=
    exists_diminishingStepSize_isValidSAStepSize hMC hL1 hc₀.pos hc₀L hε0
      ⟨zero_lt_one, le_rfl⟩
  have hK_bound := c0_mul_diminishing_le_one (L := L₁ + L₂) (by linarith) hc₀L hε0
    (by linarith) zero_lt_one hvalid
  exact ⟨L₃, hL₃, h, hh1, K, hK_pos, hεh, hmix_log, hK_bound, fun {k} hk ↦
    saIter_mse_le_diminishingBoundRHS hMC_proc hL₁ hL1 hMC hc₀ hε0 hh1
      ⟨zero_lt_one, le_rfl⟩ hL₃ hmix_log hvalid heff θ₀ (hW h hh1) hk⟩

/-- **Corollary 2 (1)(a), case $c_0 \epsilon \in (0, 1)$**:
for $\epsilon_k = \epsilon / (k + h)$ with $c_0 \epsilon < 1$, there exist $L_3 > 0$, $h \ge 1$,
and $K > 0$ such that for all $k \ge K$,
$$\mathbb{E}[\|\theta_k - \theta^*\|^2] \le
\beta_1 \left(\frac{K + h}{k + h}\right)^{c_0 \epsilon} +
\frac{8 \beta_2 \epsilon^2 L_3}{1 - c_0 \epsilon}
\frac{\ln((k + h)/\epsilon) + 1}{(k + h)^{c_0 \epsilon}}.$$ -/
theorem saIter_diminishing_step_size_xi_one_lt
    {κ : Kernel 𝒳 𝒳} [IsMarkovKernel κ]
    (hMC_proc : TauCeti.Probability.IsMarkovChain ℱ X κ prob)
    {d : ℕ} [NeZero d] {F : 𝒳 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L₁ L₂ c₀ ε : ℝ}
    (hL₁ : IsUniformLipschitzSA F L₁) (hL1 : 1 ≤ L₁ + L₂)
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] {C ρ : ℝ}
    (hMC : IsGeomErgodicChain κ μ C ρ)
    {θStar : EuclideanSpace ℝ (Fin d)}
    (hc₀ : IsExponentiallyDissipativeSA (barF F μ) θStar c₀)
    (w : ℝ → ℕ → Ω → EuclideanSpace ℝ (Fin d)) (θ₀ : EuclideanSpace ℝ (Fin d))
    (hW : ∀ h ≥ 1,
      IsMartingaleDiffNoise ℱ prob F (diminishingStepSize ε h 1) (w h) θ₀ X L₂)
    (hε0 : 0 < ε) (hc₀ε : c₀ * ε < 1) :
    ∃ L₃ > 0, ∃ h ≥ 1, ∃ K : ℕ, 0 < K ∧
      (∀ δ ∈ Set.Ioc (0 : ℝ) 1, (saMixingTime κ μ δ : ℝ) ≤ L₃ * (Real.log (1 / δ) + 1)) ∧
      ∀ {k : ℕ}, K ≤ k →
        ∫ ω, ‖saIter F (diminishingStepSize ε h 1) (fun n ↦ w h n ω) θ₀
            (fun n ↦ X n ω) k - θStar‖ ^ 2 ∂prob ≤
          (‖θ₀‖ + ‖θ₀ - θStar‖ + 1) ^ 2 * (((K : ℝ) + h) / ((k : ℝ) + h)) ^ (c₀ * ε) +
            (8 * (130 * (L₁ + L₂) ^ 2 * (‖θStar‖ + 1) ^ 2) * ε ^ 2 * L₃ / (1 - c₀ * ε)) *
              ((Real.log (((k : ℝ) + h) / ε) + 1) / ((k : ℝ) + h) ^ (c₀ * ε)) := by
  obtain ⟨L₃, hL₃, h, hh1, K, hK_pos, hεh, hmix_log, hK_bound, hbound⟩ :=
    saIter_diminishing_xi_one_setup hMC_proc hL₁ hL1 hMC hc₀ w θ₀ hW hε0
  refine ⟨L₃, hL₃, h, hh1, K, hK_pos, hmix_log, fun {k} hk ↦ ?_⟩
  exact (hbound hk).trans (diminishingBoundRHS_xi_one_lt (by positivity) (by positivity) hL₃.le
    hc₀.pos hε0 hh1 hεh hk hK_bound hc₀ε)

/-- **Corollary 2 (1)(b), case $c_0 \epsilon = 1$**:
for $\epsilon_k = \epsilon / (k + h)$ with $c_0 \epsilon = 1$, there exist $L_3 > 0$, $h \ge 1$,
and $K > 0$ such that for all $k \ge K$,
$$\mathbb{E}[\|\theta_k - \theta^*\|^2] \le
\beta_1 \left(\frac{K + h}{k + h}\right) +
8 \beta_2 \epsilon^2 L_3 \frac{\ln((k + h)/(K + h))[\ln((k + h)/\epsilon) + 1]}{k + h}.$$ -/
theorem saIter_diminishing_step_size_xi_one_eq
    {κ : Kernel 𝒳 𝒳} [IsMarkovKernel κ]
    (hMC_proc : TauCeti.Probability.IsMarkovChain ℱ X κ prob)
    {d : ℕ} [NeZero d] {F : 𝒳 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L₁ L₂ c₀ ε : ℝ}
    (hL₁ : IsUniformLipschitzSA F L₁) (hL1 : 1 ≤ L₁ + L₂)
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] {C ρ : ℝ}
    (hMC : IsGeomErgodicChain κ μ C ρ)
    {θStar : EuclideanSpace ℝ (Fin d)}
    (hc₀ : IsExponentiallyDissipativeSA (barF F μ) θStar c₀)
    (w : ℝ → ℕ → Ω → EuclideanSpace ℝ (Fin d)) (θ₀ : EuclideanSpace ℝ (Fin d))
    (hW : ∀ h ≥ 1,
      IsMartingaleDiffNoise ℱ prob F (diminishingStepSize ε h 1) (w h) θ₀ X L₂)
    (hε0 : 0 < ε) (hc₀ε : c₀ * ε = 1) :
    ∃ L₃ > 0, ∃ h ≥ 1, ∃ K : ℕ, 0 < K ∧
      (∀ δ ∈ Set.Ioc (0 : ℝ) 1, (saMixingTime κ μ δ : ℝ) ≤ L₃ * (Real.log (1 / δ) + 1)) ∧
      ∀ {k : ℕ}, K ≤ k →
        ∫ ω, ‖saIter F (diminishingStepSize ε h 1) (fun n ↦ w h n ω) θ₀
            (fun n ↦ X n ω) k - θStar‖ ^ 2 ∂prob ≤
          (‖θ₀‖ + ‖θ₀ - θStar‖ + 1) ^ 2 * (((K : ℝ) + h) / ((k : ℝ) + h)) +
            8 * (130 * (L₁ + L₂) ^ 2 * (‖θStar‖ + 1) ^ 2) * ε ^ 2 * L₃ *
              (Real.log (((k : ℝ) + h) / ((K : ℝ) + h)) *
                (Real.log (((k : ℝ) + h) / ε) + 1) / ((k : ℝ) + h)) := by
  obtain ⟨L₃, hL₃, h, hh1, K, hK_pos, hεh, hmix_log, hK_bound, hbound⟩ :=
    saIter_diminishing_xi_one_setup hMC_proc hL₁ hL1 hMC hc₀ w θ₀ hW hε0
  refine ⟨L₃, hL₃, h, hh1, K, hK_pos, hmix_log, fun {k} hk ↦ ?_⟩
  exact (hbound hk).trans (diminishingBoundRHS_xi_one_eq (by positivity) (by positivity) hL₃.le
    hc₀.pos hε0 hh1 hεh hk hK_bound hc₀ε)

/-- **Corollary 2 (1)(c), case $c_0 \epsilon > 1$**:
for $\epsilon_k = \epsilon / (k + h)$ with $c_0 \epsilon > 1$, there exist $L_3 > 0$, $h \ge 1$,
and $K > 0$ such that for all $k \ge K$,
$$\mathbb{E}[\|\theta_k - \theta^*\|^2] \le
\beta_1 \left(\frac{K + h}{k + h}\right)^{c_0 \epsilon} +
\frac{8 e \beta_2 \epsilon^2 L_3}{c_0 \epsilon - 1}
\frac{\ln((k + h)/\epsilon) + 1}{k + h}.$$ -/
theorem saIter_diminishing_step_size_xi_one_gt
    {κ : Kernel 𝒳 𝒳} [IsMarkovKernel κ]
    (hMC_proc : TauCeti.Probability.IsMarkovChain ℱ X κ prob)
    {d : ℕ} [NeZero d] {F : 𝒳 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L₁ L₂ c₀ ε : ℝ}
    (hL₁ : IsUniformLipschitzSA F L₁) (hL1 : 1 ≤ L₁ + L₂)
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] {C ρ : ℝ}
    (hMC : IsGeomErgodicChain κ μ C ρ)
    {θStar : EuclideanSpace ℝ (Fin d)}
    (hc₀ : IsExponentiallyDissipativeSA (barF F μ) θStar c₀)
    (w : ℝ → ℕ → Ω → EuclideanSpace ℝ (Fin d)) (θ₀ : EuclideanSpace ℝ (Fin d))
    (hW : ∀ h ≥ 1,
      IsMartingaleDiffNoise ℱ prob F (diminishingStepSize ε h 1) (w h) θ₀ X L₂)
    (hε0 : 0 < ε) (hc₀ε : 1 < c₀ * ε) :
    ∃ L₃ > 0, ∃ h ≥ 1, ∃ K : ℕ, 0 < K ∧
      (∀ δ ∈ Set.Ioc (0 : ℝ) 1, (saMixingTime κ μ δ : ℝ) ≤ L₃ * (Real.log (1 / δ) + 1)) ∧
      ∀ {k : ℕ}, K ≤ k →
        ∫ ω, ‖saIter F (diminishingStepSize ε h 1) (fun n ↦ w h n ω) θ₀
            (fun n ↦ X n ω) k - θStar‖ ^ 2 ∂prob ≤
          (‖θ₀‖ + ‖θ₀ - θStar‖ + 1) ^ 2 * (((K : ℝ) + h) / ((k : ℝ) + h)) ^ (c₀ * ε) +
            (8 * Real.exp 1 * (130 * (L₁ + L₂) ^ 2 * (‖θStar‖ + 1) ^ 2) *
                ε ^ 2 * L₃ / (c₀ * ε - 1)) *
              ((Real.log (((k : ℝ) + h) / ε) + 1) / ((k : ℝ) + h)) := by
  obtain ⟨L₃, hL₃, h, hh1, K, hK_pos, hεh, hmix_log, hK_bound, hbound⟩ :=
    saIter_diminishing_xi_one_setup hMC_proc hL₁ hL1 hMC hc₀ w θ₀ hW hε0
  refine ⟨L₃, hL₃, h, hh1, K, hK_pos, hmix_log, fun {k} hk ↦ ?_⟩
  exact (hbound hk).trans (diminishingBoundRHS_xi_one_gt (by positivity) (by positivity) hL₃.le
    hc₀.pos hε0 hh1 hεh hk hK_bound hc₀ε)

/-- **Corollary 2 (2), case $\xi \in (0, 1)$**:
for $\epsilon_k = \epsilon / (k + h)^\xi$ with $\xi \in (0, 1)$, there exist $L_3 > 0$,
$h \ge 1$, and $K > 0$ such that for all $k \ge K$,
$$\mathbb{E}[\|\theta_k - \theta^*\|^2] \le
\beta_1 \exp\!\left[-\frac{c_0 \epsilon}{1 - \xi}((k + h)^{1 - \xi} - (K + h)^{1 - \xi})\right] +
\frac{4 \beta_2 \epsilon L_3}{c_0} \frac{\ln((k + h)/\epsilon) + 1}{(k + h)^\xi}.$$ -/
theorem saIter_diminishing_step_size_xi_lt_one
    {κ : Kernel 𝒳 𝒳} [IsMarkovKernel κ]
    (hMC_proc : TauCeti.Probability.IsMarkovChain ℱ X κ prob)
    {d : ℕ} [NeZero d] {F : 𝒳 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L₁ L₂ c₀ ε ξ : ℝ}
    (hL₁ : IsUniformLipschitzSA F L₁) (hL1 : 1 ≤ L₁ + L₂)
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] {C ρ : ℝ}
    (hMC : IsGeomErgodicChain κ μ C ρ)
    {θStar : EuclideanSpace ℝ (Fin d)}
    (hc₀ : IsExponentiallyDissipativeSA (barF F μ) θStar c₀)
    (w : ℝ → ℕ → Ω → EuclideanSpace ℝ (Fin d)) (θ₀ : EuclideanSpace ℝ (Fin d))
    (hW : ∀ h ≥ 1,
      IsMartingaleDiffNoise ℱ prob F (diminishingStepSize ε h ξ) (w h) θ₀ X L₂)
    (hε0 : 0 < ε) (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ L₃ > 0, ∃ h ≥ 1, ∃ K : ℕ, 0 < K ∧
      (∀ δ ∈ Set.Ioc (0 : ℝ) 1, (saMixingTime κ μ δ : ℝ) ≤ L₃ * (Real.log (1 / δ) + 1)) ∧
      ∀ {k : ℕ}, K ≤ k →
        ∫ ω, ‖saIter F (diminishingStepSize ε h ξ) (fun n ↦ w h n ω) θ₀
            (fun n ↦ X n ω) k - θStar‖ ^ 2 ∂prob ≤
          (‖θ₀‖ + ‖θ₀ - θStar‖ + 1) ^ 2 *
              Real.exp (-(c₀ * ε / (1 - ξ)) *
                (((k : ℝ) + h) ^ (1 - ξ) - ((K : ℝ) + h) ^ (1 - ξ))) +
            (4 * (130 * (L₁ + L₂) ^ 2 * (‖θStar‖ + 1) ^ 2) * ε * L₃ / c₀) *
              ((Real.log (((k : ℝ) + h) / ε) + 1) / ((k : ℝ) + h) ^ ξ) := by
  have hL₂_nn : 0 ≤ L₂ := (hW 1 le_rfl).1
  have hc₀L : c₀ ≤ L₁ + L₂ := by linarith [hc₀.alpha_le_L hL₁]
  obtain ⟨L₃, hL₃, h, hh1, K, hK_pos, hεh, hK_thresh, hmix_log, hvalid, heff⟩ :=
    exists_diminishingStepSize_isValidSAStepSize hMC hL1 hc₀.pos hc₀L hε0 ⟨hξ.1, hξ.2.le⟩
  refine ⟨L₃, hL₃, h, hh1, K, hK_pos, hmix_log, fun {k} hk ↦ ?_⟩
  have hK_bound := c0_mul_diminishing_le_one (L := L₁ + L₂) (by linarith) hc₀L hε0
    (by linarith) hξ.1 hvalid
  have hres := (saIter_mse_le_diminishingBoundRHS hMC_proc hL₁ hL1 hMC hc₀ hε0 hh1
    ⟨hξ.1, hξ.2.le⟩ hL₃ hmix_log hvalid heff θ₀ (hW h hh1) hk).trans
    (diminishingBoundRHS_xi_lt_one (by positivity) (by positivity) hL₃.le
      hc₀.pos hε0 hh1 hεh hξ hk hK_bound (hK_thresh hξ.2))
  have hrew : 4 * (130 * (L₁ + L₂) ^ 2 * (‖θStar‖ + 1) ^ 2) * ε ^ 2 * L₃ / (c₀ * ε) =
      4 * (130 * (L₁ + L₂) ^ 2 * (‖θStar‖ + 1) ^ 2) * ε * L₃ / c₀ := by
    field_simp [hc₀.pos.ne', hε0.ne']
  rwa [hrew] at hres

end NonlinearSACorollaries

/-! ### 2. Finite-Sample Bounds for $Q$-Learning with Linear Function Approximation
(Theorem 3.1 (1)–(2)) -/

section QLearningCorollaries

variable {Ω S A : Type*} [MeasurableSpace Ω] [Fintype S] [DecidableEq S]
  [Fintype A] [DecidableEq A] [Nonempty A]
  {prob : Measure Ω} [IsProbabilityMeasure prob]
  {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}

/-- **Theorem 3.1 (1)**: under Assumptions 3.1 and 3.2, when $Q$-learning with
linear function approximation uses a constant step size $\epsilon_k \equiv \epsilon \in (0, 1/2)$
satisfying $\epsilon t_\epsilon < \kappa / (260 M^2)$ where $M = 1 + \gamma + r_{\max}$,
$$\mathbb{E}[\|\theta_k - \theta^*\|^2] \le
\eta_1 \left(1 - \frac{\kappa \epsilon}{2}\right)^{k - t_\epsilon} +
\frac{2 \eta_2 \epsilon t_\epsilon}{\kappa}$$
for all $k \ge t_\epsilon$, where $\eta_1 = (\|\theta_0\| + \|\theta_0 - \theta^*\| + 1)^2$ and
$\eta_2 = 130 M^2 (\|\theta^*\| + 1)^2$. -/
theorem qLearning_constant_step_size_bound
    {P : A → Matrix S S ℝ} {π : S → A → ℝ} {μ : S → ℝ}
    (hNontriv : Nontrivial (QTransition S A P π))
    {X : ℕ → Ω → QTransition S A P π}
    (hMC : IsExploratoryBehaviorPolicy P π μ)
    (hMC_proc : TauCeti.Probability.IsMarkovChain ℱ X
      (Matrix.rowStochastic.toKernel
        (toRowStochasticMatrix (jointChain_isIrreducibleAperiodic hMC).1)) prob)
    {d : ℕ} [NeZero d] {φ : S → A → EuclideanSpace ℝ (Fin d)} {R : S → A → ℝ}
    {γ rMax κ ε : ℝ} {θStar : EuclideanSpace ℝ (Fin d)}
    (hφ : IsNormalizedLinearlyIndependentFeatures φ)
    (hκ : HasBehaviorPolicyContraction φ γ π μ κ)
    (hγ : 0 < γ) (hrMax : 0 ≤ rMax) (hR : ∀ s a, 0 ≤ R s a ∧ R s a ≤ rMax)
    (hθStar : qLearningBarF (P := P) φ R γ π μ θStar = 0)
    (hUniq : ∀ θ, qLearningBarF (P := P) φ R γ π μ θ = 0 → θ = θStar)
    (hε0 : 0 < ε) (hε_half : ε < 1 / 2)
    (ht_bound : ε * ((jointTransitionMatrix P π).mixingTime
      (jointStationaryDist P π μ) ε : ℝ) < κ / (260 * (1 + γ + rMax) ^ 2))
    (θ₀ : EuclideanSpace ℝ (Fin d))
    {k : ℕ}
    (hk : (jointTransitionMatrix P π).mixingTime (jointStationaryDist P π μ) ε ≤ k) :
    ∫ ω, ‖saIter (qLearningF (P := P) (π := π) φ R γ) (fun _ ↦ ε) 0
      θ₀ (fun n ↦ X n ω) k - θStar‖ ^ 2 ∂prob ≤
      (‖θ₀‖ + ‖θ₀ - θStar‖ + 1) ^ 2 *
          (1 - κ * ε / 2) ^ (k - (jointTransitionMatrix P π).mixingTime
            (jointStationaryDist P π μ) ε) +
        2 * (130 * (1 + γ + rMax) ^ 2 * (‖θStar‖ + 1) ^ 2) * ε *
          ((jointTransitionMatrix P π).mixingTime (jointStationaryDist P π μ) ε : ℝ) / κ := by
  let _ : Nontrivial (QTransition S A P π) := hNontriv
  have hκ0 : 0 < κ := (hasBehaviorPolicyContraction_iff.mp hκ).1
  have hL := qLearningF_isUniformLipschitz (P := P) (π := π) hφ hγ hrMax hR
  have hL1 : 1 ≤ (1 + γ + rMax) + 0 := by linarith
  have hJoint := jointChain_isIrreducibleAperiodic hMC
  obtain ⟨C, ρ, hGeom⟩ := hJoint.exists_isGeomErgodicChain
  have hmix_eq : ∀ δ : ℝ,
      saMixingTime (Matrix.rowStochastic.toKernel (toRowStochasticMatrix hJoint.1))
        (probDistMeasure hJoint.2.2.2.1) δ =
      (jointTransitionMatrix P π).mixingTime (jointStationaryDist P π μ) δ :=
    saMixingTime_toKernel_eq_mixingTime hJoint.1 hJoint.2.2.2.1
  have hfun : qLearningBarF (P := P) φ R γ π μ =
      barF (qLearningF (P := P) (π := π) φ R γ) (probDistMeasure hJoint.2.2.2.1) :=
    funext fun θ ↦ qLearningBarF_eq_barF_probDistMeasure φ R γ π hJoint.2.2.2.1 θ
  have hc₀ : IsExponentiallyDissipativeSA
      (barF (qLearningF (P := P) (π := π) φ R γ) (probDistMeasure hJoint.2.2.2.1))
      θStar (κ / 2) := by
    rw [← hfun]
    exact qLearningBarF_isExponentiallyDissipative hMC hκ hγ hθStar hUniq
  have hW := isMartingaleDiffNoise_zero ℱ prob (qLearningF (P := P) (π := π) φ R γ)
    (fun _ ↦ ε) θ₀ X
  have ht_bound' :
      ε * (saMixingTime (Matrix.rowStochastic.toKernel (toRowStochasticMatrix hJoint.1))
        (probDistMeasure hJoint.2.2.2.1) ε : ℝ) <
      (κ / 2) / (130 * ((1 + γ + rMax) + 0) ^ 2) := by
    rw [hmix_eq ε]
    have heq : (κ / 2) / (130 * ((1 + γ + rMax) + 0) ^ 2) = κ / (260 * (1 + γ + rMax) ^ 2) := by
      field_simp
      ring
    rwa [heq]
  have hk' :
      saMixingTime (Matrix.rowStochastic.toKernel (toRowStochasticMatrix hJoint.1))
        (probDistMeasure hJoint.2.2.2.1) ε ≤ k := by
    simpa [hmix_eq ε] using hk
  have hres := saIter_constant_step_size_bound hMC_proc hL hL1 hGeom hc₀ θ₀ hW
    hε0 hε_half ht_bound' hk'
  have h1 : 1 - (κ / 2) * ε = 1 - κ * ε / 2 := by ring
  have h2 : (130 * ((1 + γ + rMax) + 0) ^ 2 * (‖θStar‖ + 1) ^ 2) * ε *
      ((jointTransitionMatrix P π).mixingTime (jointStationaryDist P π μ) ε : ℝ) / (κ / 2) =
      2 * (130 * (1 + γ + rMax) ^ 2 * (‖θStar‖ + 1) ^ 2) * ε *
      ((jointTransitionMatrix P π).mixingTime (jointStationaryDist P π μ) ε : ℝ) / κ := by
    field_simp [hκ0.ne']
    ring
  rw [hmix_eq ε] at hres
  rwa [h1, h2] at hres

/-- **Theorem 3.1 (2)**: under Assumptions 3.1 and 3.2, when $Q$-learning
with linear function approximation uses diminishing step sizes $\epsilon_k = \epsilon / (k + h)$
with $\epsilon > 2 / \kappa$, there exist $M_1 > 0$, $h \ge 1$, and $K' > 0$ such that
$t_\delta \le M_1 (\ln(1/\delta) + 1)$ for all $\delta \in (0, 1]$ and, for all $k \ge K'$,
$$\mathbb{E}[\|\theta_k - \theta^*\|^2] \le
\eta_1 \left(\frac{K' + h}{k + h}\right)^{\kappa \epsilon / 2} +
\frac{16 e \eta_2 \epsilon^2 M_1}{\kappa \epsilon - 2}
\frac{\ln((k + h)/\epsilon) + 1}{k + h}.$$ -/
theorem qLearning_diminishing_step_size_bound
    {P : A → Matrix S S ℝ} {π : S → A → ℝ} {μ : S → ℝ}
    (hNontriv : Nontrivial (QTransition S A P π))
    {X : ℕ → Ω → QTransition S A P π}
    (hMC : IsExploratoryBehaviorPolicy P π μ)
    (hMC_proc : TauCeti.Probability.IsMarkovChain ℱ X
      (Matrix.rowStochastic.toKernel
        (toRowStochasticMatrix (jointChain_isIrreducibleAperiodic hMC).1)) prob)
    {d : ℕ} [NeZero d] {φ : S → A → EuclideanSpace ℝ (Fin d)} {R : S → A → ℝ}
    {γ rMax κ ε : ℝ} {θStar : EuclideanSpace ℝ (Fin d)}
    (hφ : IsNormalizedLinearlyIndependentFeatures φ)
    (hκ : HasBehaviorPolicyContraction φ γ π μ κ)
    (hγ : 0 < γ) (hrMax : 0 ≤ rMax) (hR : ∀ s a, 0 ≤ R s a ∧ R s a ≤ rMax)
    (hθStar : qLearningBarF (P := P) φ R γ π μ θStar = 0)
    (hUniq : ∀ θ, qLearningBarF (P := P) φ R γ π μ θ = 0 → θ = θStar)
    (hε_gt : 2 / κ < ε) (θ₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ M₁ > 0, ∃ h ≥ 1, ∃ K' : ℕ, 0 < K' ∧
      (∀ δ ∈ Set.Ioc (0 : ℝ) 1,
        ((jointTransitionMatrix P π).mixingTime (jointStationaryDist P π μ) δ : ℝ) ≤
          M₁ * (Real.log (1 / δ) + 1)) ∧
      ∀ {k : ℕ}, K' ≤ k →
        ∫ ω, ‖saIter (qLearningF (P := P) (π := π) φ R γ)
            (diminishingStepSize ε h 1) 0 θ₀ (fun n ↦ X n ω) k - θStar‖ ^ 2 ∂prob ≤
          (‖θ₀‖ + ‖θ₀ - θStar‖ + 1) ^ 2 *
              (((K' : ℝ) + h) / ((k : ℝ) + h)) ^ (κ * ε / 2) +
            (16 * Real.exp 1 * (130 * (1 + γ + rMax) ^ 2 * (‖θStar‖ + 1) ^ 2) *
                ε ^ 2 * M₁ / (κ * ε - 2)) *
              ((Real.log (((k : ℝ) + h) / ε) + 1) / ((k : ℝ) + h)) := by
  let _ : Nontrivial (QTransition S A P π) := hNontriv
  have hκ0 : 0 < κ := (hasBehaviorPolicyContraction_iff.mp hκ).1
  have hε0 : 0 < ε := lt_trans (div_pos zero_lt_two hκ0) hε_gt
  have hc₀ε : 1 < (κ / 2) * ε := by
    have hmul := (div_lt_iff₀ hκ0).mp hε_gt
    linarith
  have hL := qLearningF_isUniformLipschitz (P := P) (π := π) hφ hγ hrMax hR
  have hL1 : 1 ≤ (1 + γ + rMax) + 0 := by linarith
  have hJoint := jointChain_isIrreducibleAperiodic hMC
  obtain ⟨C, ρ, hGeom⟩ := hJoint.exists_isGeomErgodicChain
  have hmix_eq : ∀ δ : ℝ,
      saMixingTime (Matrix.rowStochastic.toKernel (toRowStochasticMatrix hJoint.1))
        (probDistMeasure hJoint.2.2.2.1) δ =
      (jointTransitionMatrix P π).mixingTime (jointStationaryDist P π μ) δ :=
    saMixingTime_toKernel_eq_mixingTime hJoint.1 hJoint.2.2.2.1
  have hfun : qLearningBarF (P := P) φ R γ π μ =
      barF (qLearningF (P := P) (π := π) φ R γ) (probDistMeasure hJoint.2.2.2.1) :=
    funext fun θ ↦ qLearningBarF_eq_barF_probDistMeasure φ R γ π hJoint.2.2.2.1 θ
  have hc₀ : IsExponentiallyDissipativeSA
      (barF (qLearningF (P := P) (π := π) φ R γ) (probDistMeasure hJoint.2.2.2.1))
      θStar (κ / 2) := by
    rw [← hfun]
    exact qLearningBarF_isExponentiallyDissipative hMC hκ hγ hθStar hUniq
  have hW : ∀ h ≥ 1,
      IsMartingaleDiffNoise ℱ prob (qLearningF (P := P) (π := π) φ R γ)
        (diminishingStepSize ε h 1) (fun _ _ ↦ 0) θ₀ X 0 :=
    fun h _ ↦ isMartingaleDiffNoise_zero ℱ prob _ (diminishingStepSize ε h 1) θ₀ X
  obtain ⟨M₁, hM₁, h, hh1, K', hK'_pos, hmix_log, hbound⟩ :=
    saIter_diminishing_step_size_xi_one_gt hMC_proc hL hL1 hGeom hc₀ (fun _ _ _ ↦ 0) θ₀ hW
      hε0 hc₀ε
  refine ⟨M₁, hM₁, h, hh1, K', hK'_pos, fun δ hδ ↦ ?_, fun {k} hk ↦ ?_⟩
  · simpa [hmix_eq δ] using hmix_log δ hδ
  · have hres := hbound hk
    have h1 : (κ / 2) * ε = κ * ε / 2 := by ring
    have hne : κ * ε - 2 ≠ 0 := by linarith
    have hne2 : κ * ε / 2 - 1 ≠ 0 := by linarith
    have h2 : 8 * Real.exp 1 * (130 * ((1 + γ + rMax) + 0) ^ 2 * (‖θStar‖ + 1) ^ 2) *
          ε ^ 2 * M₁ / (κ * ε / 2 - 1) =
        16 * Real.exp 1 * (130 * (1 + γ + rMax) ^ 2 * (‖θStar‖ + 1) ^ 2) *
          ε ^ 2 * M₁ / (κ * ε - 2) := by
      field_simp [hne, hne2]
      ring
    rw [h1] at hres
    rwa [h2] at hres

end QLearningCorollaries

end Papers.arxiv_1905_11425

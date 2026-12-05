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

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Step-Size Schedules and Explicit Finite-Sample Convergence Rates

Verification of Condition 2.1 (`IsValidSAStepSize`) and explicit right-hand side convergence rate
bounds for constant and polynomially diminishing step-size schedules
$\alpha_k = \alpha / (k + h)^\xi$ ($\xi \in (0, 1]$).

## Main declarations

* `Papers.arxiv_1905_11425.constantStepSize_isValidSAStepSize`,
  `Papers.arxiv_1905_11425.constantStepSize_rhs_le`: verification of Condition 2.1 and the
  exponential-plus-ball upper bound for constant step sizes $\alpha_k = \alpha$
  (Corollary 1).
* `Papers.arxiv_1905_11425.diminishingStepSize`,
  `Papers.arxiv_1905_11425.exists_diminishingStepSize_isValidSAStepSize_of_mixingBound`,
  `Papers.arxiv_1905_11425.exists_diminishingStepSize_isValidSAStepSize`: polynomial step-size
  schedule $\alpha_k = \alpha / (k + h)^\xi$ and existence of $h \ge 1$ and $K > 0$
  satisfying Condition 2.1 and $\hat{\alpha}_k \le 2 t_k \alpha_k^2$ for all $k \ge K$.
* `Papers.arxiv_1905_11425.diminishingBoundRHS`,
  `Papers.arxiv_1905_11425.diminishingBoundRHS_xi_one_lt`,
  `Papers.arxiv_1905_11425.diminishingBoundRHS_xi_one_eq`,
  `Papers.arxiv_1905_11425.diminishingBoundRHS_xi_one_gt`,
  `Papers.arxiv_1905_11425.diminishingBoundRHS_xi_lt_one`: explicit convergence rate bounds for
  the diminishing step-size bound expression across $\xi = 1$ ($c_0\alpha < 1$,
  $c_0\alpha = 1$, $c_0\alpha > 1$) and $\xi \in (0, 1)$ (Corollary 2).

## Source correspondence

Corresponds to `QLFA_Paper.tex` (`arXiv:1905.11425v7`,
Section 2.2 Corollaries 1 and 2, and Appendix A.1–A.2).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_1905_11425

/-! ### 1. Mean-Value Telescoping Bounds for Discrete Sums -/

section TelescopingComparison

private lemma exists_deriv_eq_sub_on_Ico {f F : ℝ → ℝ} {m k : ℕ}
    (hFc : ContinuousOn F (Icc (m : ℝ) (k : ℝ)))
    (hFd : ∀ x ∈ Ioo (m : ℝ) (k : ℝ), HasDerivAt F (f x) x)
    {j : ℕ} (hj : j ∈ Finset.Ico m k) :
    ∃ c ∈ Icc (j : ℝ) ((j : ℝ) + 1),
      Icc (j : ℝ) ((j : ℝ) + 1) ⊆ Icc (m : ℝ) (k : ℝ) ∧
        f c = F ((j + 1 : ℕ) : ℝ) - F (j : ℝ) := by
  rw [Finset.mem_Ico] at hj
  have hj0 : (m : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj.1
  have hj1 : ((j + 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hj.2
  have hlt : (j : ℝ) < ((j + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hsub : Icc (j : ℝ) ((j + 1 : ℕ) : ℝ) ⊆ Icc (m : ℝ) (k : ℝ) := Icc_subset_Icc hj0 hj1
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F f hlt (hFc.mono hsub)
    fun x hx ↦ hFd x ⟨lt_of_le_of_lt hj0 hx.1, lt_of_lt_of_le hx.2 hj1⟩
  have hdiff : ((j + 1 : ℕ) : ℝ) - (j : ℝ) = 1 := by push_cast; ring
  rw [hdiff, div_one] at hslope
  have hsub' : Icc (j : ℝ) ((j : ℝ) + 1) ⊆ Icc (m : ℝ) (k : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_one] using hsub
  have hc' : c ∈ Icc (j : ℝ) ((j : ℝ) + 1) := by
    simpa [Nat.cast_add, Nat.cast_one] using Ioo_subset_Icc_self hc
  exact ⟨c, hc', hsub', hslope⟩

private lemma sum_Ico_le_of_antitoneOn_hasDerivAt {f F : ℝ → ℝ} {m k : ℕ} (hmk : m ≤ k)
    (hf : AntitoneOn f (Icc (m : ℝ) (k : ℝ)))
    (hFc : ContinuousOn F (Icc (m : ℝ) (k : ℝ)))
    (hFd : ∀ x ∈ Ioo (m : ℝ) (k : ℝ), HasDerivAt F (f x) x) :
    ∑ j ∈ Finset.Ico m k, f ((j : ℝ) + 1) ≤ F (k : ℝ) - F (m : ℝ) := by
  calc ∑ j ∈ Finset.Ico m k, f ((j : ℝ) + 1)
      ≤ ∑ j ∈ Finset.Ico m k, (F ((j + 1 : ℕ) : ℝ) - F (j : ℝ)) := by
        refine sum_le_sum fun j hj ↦ ?_
        obtain ⟨c, hc, hsub, hslope⟩ := exists_deriv_eq_sub_on_Ico hFc hFd hj
        have h1 : f ((j : ℝ) + 1) ≤ f c :=
          hf (hsub hc) (hsub ⟨by linarith [hc.1, hc.2], le_rfl⟩) hc.2
        linarith
    _ = F (k : ℝ) - F (m : ℝ) := sum_Ico_sub (fun n ↦ F (n : ℝ)) hmk

private lemma sub_le_sum_Ico_of_antitoneOn_hasDerivAt {f F : ℝ → ℝ} {m k : ℕ} (hmk : m ≤ k)
    (hf : AntitoneOn f (Icc (m : ℝ) (k : ℝ)))
    (hFc : ContinuousOn F (Icc (m : ℝ) (k : ℝ)))
    (hFd : ∀ x ∈ Ioo (m : ℝ) (k : ℝ), HasDerivAt F (f x) x) :
    F (k : ℝ) - F (m : ℝ) ≤ ∑ j ∈ Finset.Ico m k, f (j : ℝ) := by
  calc F (k : ℝ) - F (m : ℝ)
      = ∑ j ∈ Finset.Ico m k, (F ((j + 1 : ℕ) : ℝ) - F (j : ℝ)) :=
          (sum_Ico_sub (fun n ↦ F (n : ℝ)) hmk).symm
    _ ≤ ∑ j ∈ Finset.Ico m k, f (j : ℝ) := by
        refine sum_le_sum fun j hj ↦ ?_
        obtain ⟨c, hc, hsub, hslope⟩ := exists_deriv_eq_sub_on_Ico hFc hFd hj
        have h1 : f c ≤ f (j : ℝ) :=
          hf (hsub ⟨le_rfl, by linarith [hc.1, hc.2]⟩) (hsub hc) hc.1
        linarith

private lemma sum_Ico_le_of_monotoneOn_hasDerivAt {f F : ℝ → ℝ} {m k : ℕ} (hmk : m ≤ k)
    (hf : MonotoneOn f (Icc (m : ℝ) (k : ℝ)))
    (hFc : ContinuousOn F (Icc (m : ℝ) (k : ℝ)))
    (hFd : ∀ x ∈ Ioo (m : ℝ) (k : ℝ), HasDerivAt F (f x) x) :
    ∑ j ∈ Finset.Ico m k, f (j : ℝ) ≤ F (k : ℝ) - F (m : ℝ) := by
  calc ∑ j ∈ Finset.Ico m k, f (j : ℝ)
      ≤ ∑ j ∈ Finset.Ico m k, (F ((j + 1 : ℕ) : ℝ) - F (j : ℝ)) := by
        refine sum_le_sum fun j hj ↦ ?_
        obtain ⟨c, hc, hsub, hslope⟩ := exists_deriv_eq_sub_on_Ico hFc hFd hj
        have h1 : f (j : ℝ) ≤ f c :=
          hf (hsub ⟨le_rfl, by linarith [hc.1, hc.2]⟩) (hsub hc) hc.1
        linarith
    _ = F (k : ℝ) - F (m : ℝ) := sum_Ico_sub (fun n ↦ F (n : ℝ)) hmk

private lemma sub_log_le_sum_Ico_inv {c : ℝ} {m k : ℕ} (hc : 0 < (m : ℝ) + c) (hmk : m ≤ k) :
    Real.log ((k : ℝ) + c) - Real.log ((m : ℝ) + c) ≤ ∑ j ∈ Finset.Ico m k, 1 / ((j : ℝ) + c) := by
  have hd : ∀ x ∈ Icc (m : ℝ) (k : ℝ),
      HasDerivAt (fun y ↦ Real.log (y + c)) (1 / (x + c)) x := by
    intro x hx
    have hpos : x + c ≠ 0 := by linarith [hx.1]
    simpa [Function.comp_def, one_div] using
      (Real.hasDerivAt_log hpos).comp x ((hasDerivAt_id x).add_const c)
  refine sub_le_sum_Ico_of_antitoneOn_hasDerivAt (f := fun x ↦ 1 / (x + c))
    (F := fun x ↦ Real.log (x + c)) hmk ?_
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ hd x (Ioo_subset_Icc_self hx))
  intro x hx y hy hxy
  exact one_div_le_one_div_of_le (by linarith [hx.1]) (by linarith)

private lemma sum_Ico_inv_add_one_le_sub_log {c : ℝ} {m k : ℕ}
    (hc : 0 < (m : ℝ) + c) (hmk : m ≤ k) :
    ∑ j ∈ Finset.Ico m k, 1 / ((j : ℝ) + 1 + c) ≤
      Real.log ((k : ℝ) + c) - Real.log ((m : ℝ) + c) := by
  have hd : ∀ x ∈ Icc (m : ℝ) (k : ℝ),
      HasDerivAt (fun y ↦ Real.log (y + c)) (1 / (x + c)) x := by
    intro x hx
    have hpos : x + c ≠ 0 := by linarith [hx.1]
    simpa [Function.comp_def, one_div] using
      (Real.hasDerivAt_log hpos).comp x ((hasDerivAt_id x).add_const c)
  refine sum_Ico_le_of_antitoneOn_hasDerivAt (f := fun x ↦ 1 / (x + c))
    (F := fun x ↦ Real.log (x + c)) hmk ?_
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ hd x (Ioo_subset_Icc_self hx))
  intro x hx y hy hxy
  exact one_div_le_one_div_of_le (by linarith [hx.1]) (by linarith)

private lemma sub_rpow_div_le_sum_Ico_rpow {c p : ℝ} {m k : ℕ}
    (hc : 0 < (m : ℝ) + c) (hp0 : 0 < p) (hp1 : p ≠ 1) (hmk : m ≤ k) :
    (((k : ℝ) + c) ^ (1 - p) - ((m : ℝ) + c) ^ (1 - p)) / (1 - p) ≤
      ∑ j ∈ Finset.Ico m k, 1 / ((j : ℝ) + c) ^ p := by
  rw [sub_div]
  have hd : ∀ x ∈ Icc (m : ℝ) (k : ℝ),
      HasDerivAt (fun y ↦ (y + c) ^ (1 - p) / (1 - p)) (1 / (x + c) ^ p) x := by
    intro x hx
    have hpos : 0 < x + c := by linarith [hx.1]
    have h1 := ((Real.hasDerivAt_rpow_const (p := 1 - p) (Or.inl hpos.ne')).comp x
      ((hasDerivAt_id x).add_const c)).div_const (1 - p)
    convert h1 using 1
    · rfl
    · have hne : 1 - p ≠ 0 := sub_ne_zero.mpr hp1.symm
      have hneg : (x + c) ^ (-p) = 1 / (x + c) ^ p := by rw [Real.rpow_neg hpos.le, one_div]
      rw [mul_one, show 1 - p - 1 = -p by ring, hneg, mul_div_cancel_left₀ _ hne]
  refine sub_le_sum_Ico_of_antitoneOn_hasDerivAt (f := fun x ↦ 1 / (x + c) ^ p)
    (F := fun x ↦ (x + c) ^ (1 - p) / (1 - p)) hmk ?_
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ hd x (Ioo_subset_Icc_self hx))
  intro x hx y hy hxy
  have hx0 : 0 < x + c := by linarith [hx.1]
  exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hx0 p)
    (Real.rpow_le_rpow hx0.le (by linarith) hp0.le)

private lemma sum_Ico_rpow_add_one_le_sub_rpow_div {c p : ℝ} {m k : ℕ}
    (hc : 0 < (m : ℝ) + c) (hp0 : 0 < p) (hp1 : p ≠ 1) (hmk : m ≤ k) :
    ∑ j ∈ Finset.Ico m k, 1 / ((j : ℝ) + 1 + c) ^ p ≤
      (((k : ℝ) + c) ^ (1 - p) - ((m : ℝ) + c) ^ (1 - p)) / (1 - p) := by
  rw [sub_div]
  have hd : ∀ x ∈ Icc (m : ℝ) (k : ℝ),
      HasDerivAt (fun y ↦ (y + c) ^ (1 - p) / (1 - p)) (1 / (x + c) ^ p) x := by
    intro x hx
    have hpos : 0 < x + c := by linarith [hx.1]
    have h1 := ((Real.hasDerivAt_rpow_const (p := 1 - p) (Or.inl hpos.ne')).comp x
      ((hasDerivAt_id x).add_const c)).div_const (1 - p)
    convert h1 using 1
    · rfl
    · have hne : 1 - p ≠ 0 := sub_ne_zero.mpr hp1.symm
      have hneg : (x + c) ^ (-p) = 1 / (x + c) ^ p := by rw [Real.rpow_neg hpos.le, one_div]
      rw [mul_one, show 1 - p - 1 = -p by ring, hneg, mul_div_cancel_left₀ _ hne]
  refine sum_Ico_le_of_antitoneOn_hasDerivAt (f := fun x ↦ 1 / (x + c) ^ p)
    (F := fun x ↦ (x + c) ^ (1 - p) / (1 - p)) hmk ?_
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ hd x (Ioo_subset_Icc_self hx))
  intro x hx y hy hxy
  have hx0 : 0 < x + c := by linarith [hx.1]
  exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hx0 p)
    (Real.rpow_le_rpow hx0.le (by linarith) hp0.le)

private lemma sum_Ico_rpow_le_sub_rpow_div {c q : ℝ} {m k : ℕ}
    (hc : 0 < (m : ℝ) + c) (hq0 : 0 < q) (hmk : m ≤ k) :
    ∑ j ∈ Finset.Ico m k, ((j : ℝ) + c) ^ q ≤
      (((k : ℝ) + c) ^ (q + 1) - ((m : ℝ) + c) ^ (q + 1)) / (q + 1) := by
  rw [sub_div]
  have hd : ∀ x ∈ Icc (m : ℝ) (k : ℝ),
      HasDerivAt (fun y ↦ (y + c) ^ (q + 1) / (q + 1)) ((x + c) ^ q) x := by
    intro x hx
    have hpos : 0 < x + c := by linarith [hx.1]
    have h1 := ((Real.hasDerivAt_rpow_const (p := q + 1) (Or.inl hpos.ne')).comp x
      ((hasDerivAt_id x).add_const c)).div_const (q + 1)
    convert h1 using 1
    · rfl
    · have hne : q + 1 ≠ 0 := by linarith
      rw [mul_one, show q + 1 - 1 = q by ring, mul_div_cancel_left₀ _ hne]
  refine sum_Ico_le_of_monotoneOn_hasDerivAt (f := fun x ↦ (x + c) ^ q)
    (F := fun x ↦ (x + c) ^ (q + 1) / (q + 1)) hmk ?_
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ hd x (Ioo_subset_Icc_self hx))
  intro x hx y hy hxy
  exact Real.rpow_le_rpow (by linarith [hx.1]) (by linarith) hq0.le

end TelescopingComparison

/-! ### 2. Constant Step Size Schedule (Corollary 1, Appendix A.1) -/

section ConstantStepSize

private lemma stepSum_const_window {ε : ℝ} {t i : ℕ} (ht : 0 < t) (hti : t ≤ i) :
    stepSum (fun _ ↦ ε) (i - t) (i - 1) = (t : ℝ) * ε := by
  rw [stepSum_def, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
  have hcard : i - 1 + 1 - (i - t) = t := by omega
  rw [hcard]

/-- **Condition 2.1 verification for constant step sizes (Appendix A.1)**: when $\alpha_k =
$\epsilon \in (0, 1)$ satisfies $t_\epsilon > 0$ and
$\epsilon t_\epsilon < c_0 / (130 L^2)$, the constant schedule satisfies `IsValidSAStepSize`
with threshold $K = t_\epsilon$. -/
theorem constantStepSize_isValidSAStepSize {𝒳 : Type*} [MeasurableSpace 𝒳]
    (κ : Kernel 𝒳 𝒳) (μ : Measure 𝒳) {L c ε : ℝ}
    (hL : 1 ≤ L) (hcL : c ≤ L) (hε0 : 0 < ε) (hε1 : ε < 1)
    (ht_pos : 0 < saMixingTime κ μ ε)
    (ht_bound : ε * (saMixingTime κ μ ε : ℝ) < c / (130 * L ^ 2)) :
    IsValidSAStepSize κ μ L c (fun _ ↦ ε) (saMixingTime κ μ ε) := by
  rw [isValidSAStepSize_iff]
  have hsmall : c / (130 * L ^ 2) ≤ 1 / (4 * L) := by
    have h1 : c / (130 * L ^ 2) ≤ L / (130 * L ^ 2) :=
      div_le_div_of_nonneg_right hcL (by positivity)
    have h2 : L / (130 * L ^ 2) = 1 / (130 * L) := by
      have hLne : L ≠ 0 := by linarith
      field_simp [hLne]
    have h3 : 1 / (130 * L) ≤ 1 / (4 * L) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    linarith
  refine ⟨fun _ ↦ hε0, antitone_const, hε1, ht_pos, ?_, fun _ hk ↦ hk, ?_⟩
  · have h0 : stepSum (fun _ ↦ ε) 0 (saMixingTime κ μ ε - 1) =
        ε * (saMixingTime κ μ ε : ℝ) := by
      simpa [Nat.sub_self, mul_comm] using stepSum_const_window (ε := ε) ht_pos (le_refl _)
    linarith
  · intro k hk
    rw [stepSum_const_window (ε := ε) ht_pos hk, mul_comm]
    exact ht_bound

/-- **Explicit finite-sample rate bound for constant step sizes (Corollary 1)**: for all
$k \ge t_\epsilon$,
$\beta_1 \prod_{j=t_\epsilon}^{k-1}(1 - c_0 \epsilon) + \beta_2 \sum_{i=t_\epsilon}^{k-1}
\epsilon\,\epsilon_{i-t_\epsilon, i-1} \prod_{j=i+1}^{k-1}(1 - c_0 \epsilon) \le
\beta_1 (1 - c_0 \epsilon)^{k - t_\epsilon} + \beta_2 \epsilon t_\epsilon / c_0$. -/
theorem constantStepSize_rhs_le {α ε β₁ β₂ : ℝ} {t_ε k : ℕ}
    (hα : 0 < α) (hε : 0 < ε) (hαε : α * ε ≤ 1)
    (hβ₂ : 0 ≤ β₂) (ht_pos : 0 < t_ε) (hk : t_ε ≤ k) :
    β₁ * (∏ _j ∈ Finset.Ico t_ε k, (1 - α * ε)) +
      β₂ * ∑ i ∈ Finset.Ico t_ε k,
        (ε * stepSum (fun _ ↦ ε) (i - t_ε) (i - 1)) *
          ∏ _j ∈ Finset.Ico (i + 1) k, (1 - α * ε) ≤
      β₁ * (1 - α * ε) ^ (k - t_ε) + β₂ * ε * (t_ε : ℝ) / α := by
  have hprod1 : ∏ _j ∈ Finset.Ico t_ε k, (1 - α * ε) = (1 - α * ε) ^ (k - t_ε) := by
    rw [Finset.prod_const, Nat.card_Ico]
  have hr0 : 0 ≤ 1 - α * ε := sub_nonneg.mpr hαε
  have hr1 : 1 - α * ε < 1 := sub_lt_self 1 (mul_pos hα hε)
  have hsum_eq :
      ∑ i ∈ Finset.Ico t_ε k,
        (ε * stepSum (fun _ ↦ ε) (i - t_ε) (i - 1)) *
          ∏ _j ∈ Finset.Ico (i + 1) k, (1 - α * ε) =
      (ε ^ 2 * (t_ε : ℝ)) * ∑ m ∈ Finset.range (k - t_ε), (1 - α * ε) ^ m := by
    have hterm :
        ∑ i ∈ Finset.Ico t_ε k,
          (ε * stepSum (fun _ ↦ ε) (i - t_ε) (i - 1)) *
            ∏ _j ∈ Finset.Ico (i + 1) k, (1 - α * ε) =
        ∑ i ∈ Finset.Ico t_ε k, (ε ^ 2 * (t_ε : ℝ)) * (1 - α * ε) ^ (k - (i + 1)) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Ico] at hi
      rw [stepSum_const_window ht_pos hi.1, Finset.prod_const, Nat.card_Ico]
      ring
    rw [hterm, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_bij (fun i _ ↦ k - 1 - i) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_Ico] at hi; rw [Finset.mem_range]; omega
    · intro i₁ hi₁ i₂ hi₂ h; rw [Finset.mem_Ico] at hi₁ hi₂; omega
    · intro m hm; rw [Finset.mem_range] at hm
      exact ⟨k - 1 - m, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro i hi; rw [Finset.mem_Ico] at hi; congr 1; omega
  have hgeom : ∑ m ∈ Finset.range (k - t_ε), (1 - α * ε) ^ m ≤ 1 / (α * ε) := by
    rw [geom_sum_eq hr1.ne]
    have hrew : ((1 - α * ε) ^ (k - t_ε) - 1) / (1 - α * ε - 1) =
        (1 - (1 - α * ε) ^ (k - t_ε)) / (α * ε) := by
      have hne : α * ε ≠ 0 := (mul_pos hα hε).ne'
      field_simp [hne]; ring
    rw [hrew]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 (k - t_ε)]) (mul_pos hα hε).le
  have hsum_le :
      ∑ i ∈ Finset.Ico t_ε k,
        (ε * stepSum (fun _ ↦ ε) (i - t_ε) (i - 1)) *
          ∏ _j ∈ Finset.Ico (i + 1) k, (1 - α * ε) ≤
      ε * (t_ε : ℝ) / α := by
    rw [hsum_eq]
    calc (ε ^ 2 * (t_ε : ℝ)) * ∑ m ∈ Finset.range (k - t_ε), (1 - α * ε) ^ m
        ≤ (ε ^ 2 * (t_ε : ℝ)) * (1 / (α * ε)) := mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = ε * (t_ε : ℝ) / α := by field_simp [hα.ne', hε.ne']
  rw [hprod1]
  have h2 : β₂ * ∑ i ∈ Finset.Ico t_ε k,
      (ε * stepSum (fun _ ↦ ε) (i - t_ε) (i - 1)) *
        ∏ _j ∈ Finset.Ico (i + 1) k, (1 - α * ε) ≤
      β₂ * ε * (t_ε : ℝ) / α := by
    calc β₂ * _ ≤ β₂ * (ε * (t_ε : ℝ) / α) := mul_le_mul_of_nonneg_left hsum_le hβ₂
      _ = β₂ * ε * (t_ε : ℝ) / α := by ring
  linarith [le_refl (β₁ * (1 - α * ε) ^ (k - t_ε))]

end ConstantStepSize

/-! ### 3. Diminishing Step Size Schedule and Existence (Appendix A.3) -/

section DiminishingSchedule

/-- Polynomially diminishing step-size schedule $\epsilon_k = \epsilon / (k + h)^\xi$. -/
@[expose] noncomputable def diminishingStepSize (ε h ξ : ℝ) (k : ℕ) : ℝ :=
  ε / ((k : ℝ) + h) ^ ξ

/-- Definitional unfolding of `diminishingStepSize`. -/
theorem diminishingStepSize_def (ε h ξ : ℝ) (k : ℕ) :
    diminishingStepSize ε h ξ k = ε / ((k : ℝ) + h) ^ ξ := rfl

/-- Pointwise evaluation of `diminishingStepSize`. -/
@[simp]
theorem diminishingStepSize_apply (ε h ξ : ℝ) (k : ℕ) :
    diminishingStepSize ε h ξ k = ε / ((k : ℝ) + h) ^ ξ := rfl

/-- Positivity of `diminishingStepSize` when $\epsilon > 0$ and $h > 0$. -/
theorem diminishingStepSize_pos {ε h ξ : ℝ} (hε : 0 < ε) (hh : 0 < h) (k : ℕ) :
    0 < diminishingStepSize ε h ξ k :=
  div_pos hε (Real.rpow_pos_of_pos (by positivity) ξ)

/-- Antitonicity of `diminishingStepSize` when $\epsilon > 0$, $h > 0$, and $\xi > 0$. -/
theorem diminishingStepSize_antitone {ε h ξ : ℝ} (hε : 0 < ε) (hh : 0 < h) (hξ : 0 < ξ) :
    Antitone (diminishingStepSize ε h ξ) := by
  intro i j hij
  dsimp only [diminishingStepSize]
  refine div_le_div_of_nonneg_left hε.le (Real.rpow_pos_of_pos (by positivity) ξ) ?_
  exact Real.rpow_le_rpow (by positivity) (by gcongr) hξ.le

private lemma stepSum_le_mul_of_antitone {ε : ℕ → ℝ} (hε0 : ∀ k, 0 ≤ ε k)
    (hanti : Antitone ε) (m k : ℕ) (hk : 1 ≤ k) :
    stepSum ε (k - m) (k - 1) ≤ (m : ℝ) * ε (k - m) := by
  rw [stepSum_def]
  calc ∑ j ∈ Finset.Icc (k - m) (k - 1), ε j
      ≤ ∑ _j ∈ Finset.Icc (k - m) (k - 1), ε (k - m) :=
        Finset.sum_le_sum fun j hj ↦ hanti (Finset.mem_Icc.mp hj).1
    _ = ((Finset.Icc (k - m) (k - 1)).card : ℝ) * ε (k - m) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (m : ℝ) * ε (k - m) := by
        refine mul_le_mul_of_nonneg_right ?_ (hε0 (k - m))
        rw [Nat.card_Icc]
        exact Nat.cast_le.mpr (by omega)

private lemma rpow_base_ge_of_inv_rpow_le {a b ξ : ℝ} (ha : 0 ≤ a) (hξ : 0 < ξ)
    (hle : a ^ (1 / ξ) ≤ b) : a ≤ b ^ ξ := by
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg ha _) hle hξ.le
  rw [← Real.rpow_mul ha, one_div_mul_cancel hξ.ne', Real.rpow_one] at hpow
  exact hpow

private lemma rpow_half_ge_of_two_div_le {a b ξ : ℝ} (ha : 0 ≤ a) (hξ : 0 < ξ)
    (hle : a ^ (2 / ξ) ≤ b) : a ≤ b ^ (ξ / 2) := by
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg ha _) hle (by positivity : 0 ≤ ξ / 2)
  rw [← Real.rpow_mul ha] at hpow
  have hexp : (2 / ξ) * (ξ / 2) = 1 := by field_simp [hξ.ne']
  rw [hexp, Real.rpow_one] at hpow
  exact hpow

private lemma two_mul_L1_rpow_half_le_quarter {L₁ u ξ : ℝ}
    (hL₁ : 0 < L₁) (hu1 : 1 ≤ u) (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) (hge : 8 * L₁ ≤ u ^ (ξ / 2)) :
    2 * L₁ * u ^ (ξ / 2) ≤ u / 4 := by
  have hu_pos : 0 < u := by linarith
  have hhalf_le : u ^ (ξ / 2) ≤ u ^ ξ := Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
  have hrpow_le : u ^ ξ ≤ u := by simpa using Real.rpow_le_rpow_of_exponent_le hu1 hξ1
  have hsq : u ^ (ξ / 2) * u ^ (ξ / 2) = u ^ ξ := by
    rw [← Real.rpow_add hu_pos]; congr 1; ring
  have h1 : 2 * L₁ * u ^ (ξ / 2) ≤ (1 / 4 : ℝ) * u ^ ξ := by nlinarith
  linarith

private lemma two_mul_L1_add_rpow_half_le_half {L₁ h K ξ : ℝ}
    (hL₁ : 0 < L₁) (hh1 : 1 ≤ h) (hK1 : 1 ≤ K) (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1)
    (hL₁_sq : (8 * L₁) ^ 2 ≤ h) (h_small : 4 * L₁ * h ^ (ξ / 2) ≤ K / 2) :
    2 * L₁ * (K + h) ^ (ξ / 2) ≤ K / 2 := by
  have hh_pos : 0 < h := by linarith
  have hK_pos : 0 < K := by linarith
  by_cases hKh : K ≤ h
  · have h1 : (K + h) ^ (ξ / 2) ≤ (2 * h) ^ (ξ / 2) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
    have h2 : (2 : ℝ) ^ (ξ / 2) ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le
        (show (1 : ℝ) ≤ 2 by norm_num) (show ξ / 2 ≤ 1 by linarith)
    have h3 : (2 * h) ^ (ξ / 2) ≤ 2 * h ^ (ξ / 2) := by
      rw [Real.mul_rpow zero_le_two hh_pos.le]
      exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hh_pos.le _)
    have h4 : (K + h) ^ (ξ / 2) ≤ 2 * h ^ (ξ / 2) := h1.trans h3
    nlinarith
  · push Not at hKh
    have h1 : (K + h) ^ (ξ / 2) ≤ (2 * K) ^ (ξ / 2) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
    have h2 : (2 * K) ^ (ξ / 2) ≤ (2 * K) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h2h : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le
        (show (1 : ℝ) ≤ 2 by norm_num) (show (1 / 2 : ℝ) ≤ 1 by norm_num)
    have h3 : (2 * K) ^ (1 / 2 : ℝ) ≤ 2 * K ^ (1 / 2 : ℝ) := by
      rw [Real.mul_rpow zero_le_two hK_pos.le]
      exact mul_le_mul_of_nonneg_right h2h (Real.rpow_nonneg hK_pos.le _)
    have hK_half : 8 * L₁ ≤ K ^ (1 / 2 : ℝ) := by
      have ha : (8 * L₁) ^ 2 ≤ K := hL₁_sq.trans hKh.le
      have hb := Real.rpow_le_rpow (by positivity) ha (by norm_num : 0 ≤ (1 / 2 : ℝ))
      rw [← Real.rpow_natCast (8 * L₁) 2, ← Real.rpow_mul (by positivity)] at hb
      simpa using hb
    have hsqK : K ^ (1 / 2 : ℝ) * K ^ (1 / 2 : ℝ) = K := by
      rw [← Real.rpow_add hK_pos]; norm_num
    have h4L₁K : 4 * L₁ * K ^ (1 / 2 : ℝ) ≤ K / 2 := by
      have hm := mul_le_mul_of_nonneg_right hK_half (Real.rpow_nonneg hK_pos.le (1 / 2 : ℝ))
      rw [hsqK] at hm
      linarith
    have h4 : (K + h) ^ (ξ / 2) ≤ 2 * K ^ (1 / 2 : ℝ) := h1.trans (h2.trans h3)
    nlinarith

/-- **Existence of offset $h \ge 1$ and threshold $K > 0$ for diminishing step sizes
(Appendix A.2)**: given a logarithmic mixing-time bound $t_\delta \le L_3(\ln(1/\delta) + 1)$,
for any $\epsilon > 0$ and $\xi \in (0, 1]$ there exist $h \ge 1$ and $K > 0$ such that
$\epsilon \le h$, $\epsilon_k = \epsilon / (k + h)^\xi$ satisfies `IsValidSAStepSize`, and
$\hat{\epsilon}_k \le 2 t_k \epsilon_k^2$ for all $k \ge K$. -/
theorem exists_diminishingStepSize_isValidSAStepSize_of_mixingBound
    {𝒳 : Type*} [MeasurableSpace 𝒳]
    (κ : Kernel 𝒳 𝒳) (μ : Measure 𝒳) {L α ε ξ L₃ : ℝ}
    (hL : 1 ≤ L) (hα0 : 0 < α) (hαL : α ≤ L) (hε0 : 0 < ε) (hξ : ξ ∈ Set.Ioc (0 : ℝ) 1)
    (hL₃ : 0 < L₃)
    (hmix : ∀ δ ∈ Set.Ioc (0 : ℝ) 1, (saMixingTime κ μ δ : ℝ) ≤ L₃ * (Real.log (1 / δ) + 1)) :
    ∃ h ≥ 1, ∃ K : ℕ, 0 < K ∧
      ε ≤ h ∧
      (ξ < 1 → (2 * ξ / (α * ε)) ^ (1 / (1 - ξ)) ≤ (K : ℝ) + h) ∧
      IsValidSAStepSize κ μ L α (diminishingStepSize ε h ξ) K ∧
      ∀ k ≥ K, effectiveStepSize κ μ (diminishingStepSize ε h ξ) k ≤
        2 * (saMixingTime κ μ (diminishingStepSize ε h ξ k) : ℝ) *
          (diminishingStepSize ε h ξ k) ^ 2 := by
  have hξ0 : 0 < ξ := hξ.1
  have hξ1 : ξ ≤ 1 := hξ.2
  let C₀ : ℝ := L₃ * max 0 (1 - Real.log ε)
  have hC₀ : 0 ≤ C₀ := mul_nonneg hL₃.le (le_max_left _ _)
  let H₀ : ℝ := max 1 (max ((ε + 1) ^ (1 / ξ)) (max (4 * C₀) ((8 * L₃) ^ 2)))
  let H₁ : ℝ := max ((8 * L₃) ^ (2 / ξ))
    (max ((16 * ε * L₃ * 130 * L ^ 2 / α) ^ (2 / ξ))
      (max ((2080 * ε * L₃ * L ^ 2 / α) ^ (2 / ξ))
        (max ((8 * ε * C₀ * 130 * L ^ 2 / α) ^ (1 / ξ))
          (max ((520 * ε * C₀ * L ^ 2 / α) ^ (1 / ξ))
            ((260 * ε * L ^ 2 / α) ^ (1 / ξ))))))
  let H₂ : ℝ := if ξ < 1 then (2 * ξ / (α * ε)) ^ (1 / (1 - ξ)) else 0
  obtain ⟨h, hh_H₀, hh_H₁, hh_H₂⟩ : ∃ h, H₀ ≤ h ∧ H₁ ≤ h ∧ H₂ ≤ h :=
    ⟨max (max H₀ H₁) H₂,
      (le_max_left _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _),
      le_max_right _ _⟩
  have hh1 : 1 ≤ h := (le_max_left _ _).trans hh_H₀
  have hh_pos : 0 < h := by linarith
  have hh_eps : ε + 1 ≤ h ^ ξ := rpow_base_ge_of_inv_rpow_le (by positivity) hξ0
    ((le_max_left _ _).trans ((le_max_right _ _).trans hh_H₀))
  have hh_C₀ : 4 * C₀ ≤ h :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hh_H₀))
  have hh_L₁_sq : (8 * L₃) ^ 2 ≤ h :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hh_H₀))
  have hh_half_L₁ : 8 * L₃ ≤ h ^ (ξ / 2) := rpow_half_ge_of_two_div_le (by positivity) hξ0
    ((le_max_left _ _).trans hh_H₁)
  have hh_half_bound : 16 * ε * L₃ * 130 * L ^ 2 / α ≤ h ^ (ξ / 2) :=
    rpow_half_ge_of_two_div_le (by positivity) hξ0
      ((le_max_left _ _).trans ((le_max_right _ _).trans hh_H₁))
  have hh_half_K : 2080 * ε * L₃ * L ^ 2 / α ≤ h ^ (ξ / 2) :=
    rpow_half_ge_of_two_div_le (by positivity) hξ0
      ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hh_H₁)))
  have hh_C₀_bound : 8 * ε * C₀ * 130 * L ^ 2 / α ≤ h ^ ξ :=
    rpow_base_ge_of_inv_rpow_le (by positivity) hξ0
      ((le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans hh_H₁))))
  have hh_C₀_K : 520 * ε * C₀ * L ^ 2 / α ≤ h ^ ξ :=
    rpow_base_ge_of_inv_rpow_le (by positivity) hξ0
      ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans hh_H₁)))))
  have hh_K_min : 260 * ε * L ^ 2 / α ≤ h ^ ξ :=
    rpow_base_ge_of_inv_rpow_le (by positivity) hξ0
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans hh_H₁)))))
  have hεh : ε ≤ h := by
    have hpow : h ^ ξ ≤ h ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hh1 hξ1
    rw [Real.rpow_one] at hpow
    linarith
  let step : ℕ → ℝ := diminishingStepSize ε h ξ
  have hstep_pos : ∀ k, 0 < step k := diminishingStepSize_pos hε0 hh_pos
  have hstep_anti : Antitone step := diminishingStepSize_antitone hε0 hh_pos hξ0
  have hstep0_lt : step 0 < 1 := by
    dsimp [step, diminishingStepSize]
    rw [Nat.cast_zero, zero_add, div_lt_one (by positivity)]
    linarith
  have hmix_log : ∀ k : ℕ,
      (saMixingTime κ μ (step k) : ℝ) ≤ 2 * L₃ * ((k : ℝ) + h) ^ (ξ / 2) + C₀ := by
    intro k
    let u : ℝ := (k : ℝ) + h
    have hu_pos : 0 < u := by dsimp [u]; positivity
    have hk_mem : step k ∈ Set.Ioc (0 : ℝ) 1 :=
      ⟨hstep_pos k, (hstep_anti (Nat.zero_le k)).trans hstep0_lt.le⟩
    have ht1 := hmix (step k) hk_mem
    have hlog_eq : Real.log (1 / step k) + 1 = ξ * Real.log u + (1 - Real.log ε) := by
      dsimp [step, diminishingStepSize, u]
      rw [one_div_div, Real.log_div (by positivity) hε0.ne', Real.log_rpow hu_pos]
      ring
    have hlog_le : ξ * Real.log u ≤ 2 * u ^ (ξ / 2) := by
      have h1 : Real.log (u ^ (ξ / 2)) ≤ u ^ (ξ / 2) - 1 :=
        Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu_pos _)
      rw [Real.log_rpow hu_pos] at h1
      linarith
    calc (saMixingTime κ μ (step k) : ℝ)
        ≤ L₃ * (Real.log (1 / step k) + 1) := ht1
      _ = L₃ * (ξ * Real.log u) + L₃ * (1 - Real.log ε) := by rw [hlog_eq]; ring
      _ ≤ 2 * L₃ * u ^ (ξ / 2) + C₀ := by
          have hC : L₃ * (1 - Real.log ε) ≤ C₀ :=
            mul_le_mul_of_nonneg_left (le_max_right _ _) hL₃.le
          nlinarith
  have hmix_half : ∀ k : ℕ, (saMixingTime κ μ (step k) : ℝ) ≤ ((k : ℝ) + h) / 2 := by
    intro k
    have hu1 : 1 ≤ (k : ℝ) + h := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hu_ge : 8 * L₃ ≤ ((k : ℝ) + h) ^ (ξ / 2) :=
      hh_half_L₁.trans (Real.rpow_le_rpow hh_pos.le
        (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity))
    have hA := two_mul_L1_rpow_half_le_quarter hL₃ hu1 hξ0 hξ1 hu_ge
    have hB : C₀ ≤ ((k : ℝ) + h) / 4 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    linarith [hmix_log k]
  let K : ℕ := Nat.floor (α * h ^ ξ / (130 * ε * L ^ 2))
  have hK_ge_two : 2 ≤ K := by
    rw [Nat.le_floor_iff (by positivity)]
    have hdiv : 2 ≤ α * h ^ ξ / (130 * ε * L ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have hmul := (div_le_iff₀ hα0).mp hh_K_min
      linarith
    exact_mod_cast hdiv
  have hK_pos : 0 < K := by omega
  have hK_le : (K : ℝ) ≤ α * h ^ ξ / (130 * ε * L ^ 2) := Nat.floor_le (by positivity)
  have hK_half_ge : α * h ^ ξ / (260 * ε * L ^ 2) ≤ (K : ℝ) := by
    have h1 : α * h ^ ξ / (130 * ε * L ^ 2) - 1 ≤ (K : ℝ) := (Nat.sub_one_lt_floor _).le
    have h2 : 2 ≤ α * h ^ ξ / (130 * ε * L ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have hmul := (div_le_iff₀ hα0).mp hh_K_min
      linarith
    have h3 : α * h ^ ξ / (260 * ε * L ^ 2) = (α * h ^ ξ / (130 * ε * L ^ 2)) / 2 := by ring
    linarith
  have hstep_ratio : ∀ k ≥ K, step (k - saMixingTime κ μ (step k)) ≤ 2 * step k := by
    intro k hk
    let tk : ℕ := saMixingTime κ μ (step k)
    have htk_half : (tk : ℝ) ≤ ((k : ℝ) + h) / 2 := hmix_half k
    have hdiff_ge : ((k : ℝ) + h) / 2 ≤ ((k - tk : ℕ) : ℝ) + h := by
      by_cases hle : tk ≤ k
      · rw [Nat.cast_sub hle]; linarith
      · push Not at hle
        have h1 : (k : ℝ) < (tk : ℝ) := Nat.cast_lt.mpr hle
        linarith
    dsimp [step, diminishingStepSize]
    have hden1 : 0 < ((k : ℝ) + h) / 2 := by positivity
    have hrpow : (((k : ℝ) + h) / 2) ^ ξ ≤ (((k - tk : ℕ) : ℝ) + h) ^ ξ :=
      Real.rpow_le_rpow hden1.le hdiff_ge hξ0.le
    have h2pow : (2 : ℝ) ^ ξ ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) hξ1
    calc ε / (((k - tk : ℕ) : ℝ) + h) ^ ξ
        ≤ ε / (((k : ℝ) + h) / 2) ^ ξ :=
          div_le_div_of_nonneg_left hε0.le (Real.rpow_pos_of_pos hden1 ξ) hrpow
      _ = (2 : ℝ) ^ ξ * (ε / ((k : ℝ) + h) ^ ξ) := by
          rw [Real.div_rpow (by positivity) zero_le_two]
          field_simp [(Real.rpow_pos_of_pos (show (0 : ℝ) < 2 by norm_num) ξ).ne']
      _ ≤ 2 * (ε / ((k : ℝ) + h) ^ ξ) := mul_le_mul_of_nonneg_right h2pow (by positivity)
  have hC₀_half : C₀ ≤ (K : ℝ) / 2 := by
    have hmul := (div_le_iff₀ hα0).mp hh_C₀_K
    have hC_bound : C₀ ≤ α * h ^ ξ / (520 * ε * L ^ 2) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have hhalf : α * h ^ ξ / (520 * ε * L ^ 2) = (α * h ^ ξ / (260 * ε * L ^ 2)) / 2 := by ring
    linarith
  have h4L₁ : 4 * L₃ * h ^ (ξ / 2) ≤ (K : ℝ) / 2 := by
    have hmul := (div_le_iff₀ hα0).mp hh_half_K
    have hsplit : h ^ ξ = h ^ (ξ / 2) * h ^ (ξ / 2) := by
      rw [← Real.rpow_add hh_pos]; congr 1; ring
    have hbound : 4 * L₃ * h ^ (ξ / 2) ≤ α * h ^ ξ / (520 * ε * L ^ 2) := by
      rw [le_div_iff₀ (by positivity), hsplit]
      have hpos_half : 0 < h ^ (ξ / 2) := Real.rpow_pos_of_pos hh_pos _
      nlinarith
    have hhalf : α * h ^ ξ / (520 * ε * L ^ 2) = (α * h ^ ξ / (260 * ε * L ^ 2)) / 2 := by ring
    linarith
  have hmix_le : ∀ k ≥ K, saMixingTime κ μ (step k) ≤ k := by
    intro k hk
    have hk_ge_real : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have hL₁_half := two_mul_L1_add_rpow_half_le_half hL₃ hh1 hk1 hξ0 hξ1 hh_L₁_sq
      (h4L₁.trans (by linarith))
    have hle_real : (saMixingTime κ μ (step k) : ℝ) ≤ (k : ℝ) :=
      (hmix_log k).trans (by linarith)
    exact_mod_cast hle_real
  have hK_thresh : ξ < 1 → (2 * ξ / (α * ε)) ^ (1 / (1 - ξ)) ≤ (K : ℝ) + h := by
    intro hξlt
    have hH₂ : (2 * ξ / (α * ε)) ^ (1 / (1 - ξ)) ≤ h := by
      simpa [H₂, hξlt] using hh_H₂
    linarith [Nat.cast_nonneg (α := ℝ) K]
  refine ⟨h, hh1, K, hK_pos, hεh, hK_thresh, ?_, ?_⟩
  · rw [isValidSAStepSize_iff]
    refine ⟨hstep_pos, hstep_anti, hstep0_lt, hK_pos, ?_, hmix_le, ?_⟩
    · have hsum0 : stepSum step 0 (K - 1) ≤ (K : ℝ) * step 0 := by
        simpa [Nat.sub_self] using
          stepSum_le_mul_of_antitone (fun k ↦ (hstep_pos k).le) hstep_anti K K (by omega)
      have hstep0_eq : step 0 = ε / h ^ ξ := by simp [step]
      have hK_bound : (K : ℝ) * (ε / h ^ ξ) ≤ α / (130 * L ^ 2) := by
        calc (K : ℝ) * (ε / h ^ ξ)
            ≤ (α * h ^ ξ / (130 * ε * L ^ 2)) * (ε / h ^ ξ) :=
              mul_le_mul_of_nonneg_right hK_le (by positivity)
          _ = α / (130 * L ^ 2) := by
              have hne : h ^ ξ ≠ 0 := (Real.rpow_pos_of_pos hh_pos ξ).ne'
              field_simp [hε0.ne', hne]
      have hsmall : α / (130 * L ^ 2) ≤ 1 / (4 * L) := by
        have h1 : α / (130 * L ^ 2) ≤ L / (130 * L ^ 2) :=
          div_le_div_of_nonneg_right hαL (by positivity)
        have h2 : L / (130 * L ^ 2) = 1 / (130 * L) := by
          have hLne : L ≠ 0 := by linarith
          field_simp [hLne]
        have h3 : 1 / (130 * L) ≤ 1 / (4 * L) :=
          one_div_le_one_div_of_le (by linarith) (by linarith)
        linarith
      rw [hstep0_eq] at hsum0
      linarith
    · intro k hk
      let tk : ℕ := saMixingTime κ μ (step k)
      have hsum_le : stepSum step (k - tk) (k - 1) ≤ (tk : ℝ) * step (k - tk) :=
        stepSum_le_mul_of_antitone (fun m ↦ (hstep_pos m).le) hstep_anti tk k (by omega)
      let u : ℝ := (k : ℝ) + h
      have hu_ge_h : h ≤ u := by dsimp [u]; linarith [Nat.cast_nonneg (α := ℝ) k]
      have hu_pos : 0 < u := by linarith
      have hterm1 : 4 * ε * L₃ * u ^ (ξ / 2) / u ^ ξ ≤ α / (4 * 130 * L ^ 2) := by
        have hsplit : u ^ ξ = u ^ (ξ / 2) * u ^ (ξ / 2) := by
          rw [← Real.rpow_add hu_pos]; congr 1; ring
        have hpos_half : 0 < u ^ (ξ / 2) := Real.rpow_pos_of_pos hu_pos _
        rw [hsplit, mul_div_mul_right _ _ hpos_half.ne']
        have hge : 16 * ε * L₃ * 130 * L ^ 2 / α ≤ u ^ (ξ / 2) :=
          hh_half_bound.trans (Real.rpow_le_rpow hh_pos.le hu_ge_h (by positivity))
        rw [div_le_div_iff₀ hpos_half (by positivity)]
        have hmul := (div_le_iff₀ hα0).mp hge
        linarith
      have hterm2 : 2 * ε * C₀ / u ^ ξ ≤ α / (4 * 130 * L ^ 2) := by
        have hpos_xi : 0 < u ^ ξ := Real.rpow_pos_of_pos hu_pos ξ
        have hge : 8 * ε * C₀ * 130 * L ^ 2 / α ≤ u ^ ξ :=
          hh_C₀_bound.trans (Real.rpow_le_rpow hh_pos.le hu_ge_h hξ0.le)
        rw [div_le_div_iff₀ hpos_xi (by positivity)]
        have hmul := (div_le_iff₀ hα0).mp hge
        linarith
      have hq : α / (4 * 130 * L ^ 2) = (α / (130 * L ^ 2)) / 4 := by ring
      have hpos : 0 < α / (130 * L ^ 2) := div_pos hα0 (by positivity)
      calc stepSum step (k - tk) (k - 1)
          ≤ (tk : ℝ) * step (k - tk) := hsum_le
        _ ≤ (tk : ℝ) * (2 * step k) :=
            mul_le_mul_of_nonneg_left (hstep_ratio k hk) (Nat.cast_nonneg tk)
        _ ≤ (2 * L₃ * u ^ (ξ / 2) + C₀) * (2 * (ε / u ^ ξ)) := by
            have hstep_u : step k = ε / u ^ ξ := rfl
            rw [hstep_u]
            exact mul_le_mul_of_nonneg_right (hmix_log k) (by positivity)
        _ = 4 * ε * L₃ * u ^ (ξ / 2) / u ^ ξ + 2 * ε * C₀ / u ^ ξ := by ring
        _ ≤ α / (4 * 130 * L ^ 2) + α / (4 * 130 * L ^ 2) := add_le_add hterm1 hterm2
        _ < α / (130 * L ^ 2) := by linarith
  · intro k hk
    rw [effectiveStepSize_def]
    let tk : ℕ := saMixingTime κ μ (step k)
    have hsum_le : stepSum step (k - tk) (k - 1) ≤ (tk : ℝ) * step (k - tk) :=
      stepSum_le_mul_of_antitone (fun m ↦ (hstep_pos m).le) hstep_anti tk k (by omega)
    calc step k * stepSum step (k - tk) (k - 1)
        ≤ step k * ((tk : ℝ) * step (k - tk)) :=
          mul_le_mul_of_nonneg_left hsum_le (hstep_pos k).le
      _ ≤ step k * ((tk : ℝ) * (2 * step k)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hstep_ratio k hk) (Nat.cast_nonneg tk))
            (hstep_pos k).le
      _ = 2 * (tk : ℝ) * (step k) ^ 2 := by ring

/-- **Existence of offset $h \ge 1$ and threshold $K > 0$ for diminishing step sizes
(Appendix A.2)**: for any uniformly geometrically ergodic Markov kernel `κ`, $\epsilon > 0$,
and $\xi \in (0, 1]$, there exist $h \ge 1$ and $K > 0$ such that $\epsilon \le h$,
$\epsilon_k = \epsilon / (k + h)^\xi$ satisfies `IsValidSAStepSize`, and
$\hat{\epsilon}_k \le 2 t_k \epsilon_k^2$ for all $k \ge K$. -/
theorem exists_diminishingStepSize_isValidSAStepSize
    {𝒳 : Type*} [MeasurableSpace 𝒳]
    {κ : Kernel 𝒳 𝒳} [IsMarkovKernel κ] {μ : Measure 𝒳} [IsProbabilityMeasure μ] {C ρ : ℝ}
    (hMC : IsGeomErgodicChain κ μ C ρ) {L α ε ξ : ℝ}
    (hL : 1 ≤ L) (hα0 : 0 < α) (hαL : α ≤ L) (hε0 : 0 < ε) (hξ : ξ ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ L₃ > 0, ∃ h ≥ 1, ∃ K : ℕ, 0 < K ∧
      ε ≤ h ∧
      (ξ < 1 → (2 * ξ / (α * ε)) ^ (1 / (1 - ξ)) ≤ (K : ℝ) + h) ∧
      (∀ δ ∈ Set.Ioc (0 : ℝ) 1, (saMixingTime κ μ δ : ℝ) ≤ L₃ * (Real.log (1 / δ) + 1)) ∧
      IsValidSAStepSize κ μ L α (diminishingStepSize ε h ξ) K ∧
      ∀ k ≥ K, effectiveStepSize κ μ (diminishingStepSize ε h ξ) k ≤
        2 * (saMixingTime κ μ (diminishingStepSize ε h ξ k) : ℝ) *
          (diminishingStepSize ε h ξ k) ^ 2 := by
  obtain ⟨L₃, hL₃, hmix⟩ := hMC.exists_mixingTime_le_log_add_one
  obtain ⟨h, hh1, K, hK, hεh, hK_thresh, hvalid, heff⟩ :=
    exists_diminishingStepSize_isValidSAStepSize_of_mixingBound κ μ hL hα0 hαL hε0 hξ hL₃ hmix
  exact ⟨L₃, hL₃, h, hh1, K, hK, hεh, hK_thresh, hmix, hvalid, heff⟩

end DiminishingSchedule

/-! ### 4. Explicit Convergence Rate Bounds for Diminishing Step Sizes (Appendix A.2) -/

section DiminishingRates

/-- Right-hand side bound expression `diminishingBoundRHS` from Appendix A.2 for the
diminishing step-size schedule $\epsilon_k = \epsilon / (k + h)^\xi$. -/
@[expose] noncomputable def diminishingBoundRHS (β₁ β₂ ε h ξ α L₃ : ℝ) (K k : ℕ) : ℝ :=
  β₁ * (∏ j ∈ Finset.Ico K k, (1 - α * diminishingStepSize ε h ξ j)) +
    2 * β₂ * ε ^ 2 * L₃ * (Real.log (((k : ℝ) + h) / ε) + 1) *
      ∑ i ∈ Finset.Ico K k, (1 / ((i : ℝ) + h) ^ (2 * ξ)) *
        ∏ j ∈ Finset.Ico (i + 1) k, (1 - α * diminishingStepSize ε h ξ j)

/-- Definitional unfolding of `diminishingBoundRHS`. -/
theorem diminishingBoundRHS_def (β₁ β₂ ε h ξ α L₁ : ℝ) (K k : ℕ) :
    diminishingBoundRHS β₁ β₂ ε h ξ α L₁ K k =
      β₁ * (∏ j ∈ Finset.Ico K k, (1 - α * diminishingStepSize ε h ξ j)) +
        2 * β₂ * ε ^ 2 * L₁ * (Real.log (((k : ℝ) + h) / ε) + 1) *
          ∑ i ∈ Finset.Ico K k, (1 / ((i : ℝ) + h) ^ (2 * ξ)) *
            ∏ j ∈ Finset.Ico (i + 1) k, (1 - α * diminishingStepSize ε h ξ j) :=
  rfl

private lemma diminishingBoundRHS_le_of_bounds {β₁ β₂ ε h ξ α L₁ A₁_ub A₂_ub : ℝ} {K k : ℕ}
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hL₁ : 0 ≤ L₁) (hε : 0 < ε) (hεh : ε ≤ h)
    (hA₁ : ∏ j ∈ Finset.Ico K k, (1 - α * diminishingStepSize ε h ξ j) ≤ A₁_ub)
    (hA₂ : ∑ i ∈ Finset.Ico K k, (1 / ((i : ℝ) + h) ^ (2 * ξ)) *
        ∏ j ∈ Finset.Ico (i + 1) k, (1 - α * diminishingStepSize ε h ξ j) ≤ A₂_ub) :
    diminishingBoundRHS β₁ β₂ ε h ξ α L₁ K k ≤
      β₁ * A₁_ub + 2 * β₂ * ε ^ 2 * L₁ * (Real.log (((k : ℝ) + h) / ε) + 1) * A₂_ub := by
  rw [diminishingBoundRHS_def]
  have hlog : 0 ≤ Real.log (((k : ℝ) + h) / ε) + 1 := by
    have h1 : 1 ≤ ((k : ℝ) + h) / ε := by
      rw [one_le_div hε]; linarith [Nat.cast_nonneg (α := ℝ) k]
    linarith [Real.log_nonneg h1]
  have hterm1 := mul_le_mul_of_nonneg_left hA₁ hβ₁
  have hpref : 0 ≤ 2 * β₂ * ε ^ 2 * L₁ * (Real.log (((k : ℝ) + h) / ε) + 1) :=
    mul_nonneg (by positivity) hlog
  have hterm2 := mul_le_mul_of_nonneg_left hA₂ hpref
  linarith

private lemma prod_one_sub_diminishing_le_exp_neg_sum {ε h ξ α : ℝ} {m k : ℕ}
    (hα : 0 < α) (hε : 0 < ε) (hh : 0 < h) (hξ : 0 ≤ ξ)
    (hm_bound : α * ε / ((m : ℝ) + h) ^ ξ ≤ 1) :
    ∏ j ∈ Finset.Ico m k, (1 - α * diminishingStepSize ε h ξ j) ≤
      Real.exp (-α * ε * ∑ j ∈ Finset.Ico m k, 1 / ((j : ℝ) + h) ^ ξ) := by
  have hnonneg : ∀ j ∈ Finset.Ico m k, 0 ≤ 1 - α * diminishingStepSize ε h ξ j := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    dsimp [diminishingStepSize]
    have hj_ge : (m : ℝ) + h ≤ (j : ℝ) + h := by gcongr; exact hj.1
    have hrpow : ((m : ℝ) + h) ^ ξ ≤ ((j : ℝ) + h) ^ ξ :=
      Real.rpow_le_rpow (by positivity) hj_ge hξ
    have hle : α * (ε / ((j : ℝ) + h) ^ ξ) ≤ α * ε / ((m : ℝ) + h) ^ ξ := by
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_left (by positivity)
        (Real.rpow_pos_of_pos (by positivity) ξ) hrpow
    linarith
  have hle_exp : ∀ j ∈ Finset.Ico m k,
      1 - α * diminishingStepSize ε h ξ j ≤
        Real.exp (-(α * ε * (1 / ((j : ℝ) + h) ^ ξ))) := by
    intro j _
    dsimp [diminishingStepSize]
    have h1 := Real.add_one_le_exp (-(α * ε * (1 / ((j : ℝ) + h) ^ ξ)))
    linarith [show -(α * ε * (1 / ((j : ℝ) + h) ^ ξ)) + 1 = 1 - α * (ε / ((j : ℝ) + h) ^ ξ) by
      ring]
  have hsum_neg : ∑ j ∈ Finset.Ico m k, -(α * ε * (1 / ((j : ℝ) + h) ^ ξ)) =
      ∑ j ∈ Finset.Ico m k, (-α * ε) * (1 / ((j : ℝ) + h) ^ ξ) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  have hprod_le : ∀ s : Finset ℕ,
      (∀ j ∈ s, 0 ≤ 1 - α * diminishingStepSize ε h ξ j) →
      (∀ j ∈ s, 1 - α * diminishingStepSize ε h ξ j ≤
        Real.exp (-(α * ε * (1 / ((j : ℝ) + h) ^ ξ)))) →
      ∏ j ∈ s, (1 - α * diminishingStepSize ε h ξ j) ≤
        ∏ j ∈ s, Real.exp (-(α * ε * (1 / ((j : ℝ) + h) ^ ξ))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _ _; simp
    | insert a s ha ih =>
        intro h0 h1
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (h1 a (Finset.mem_insert_self a s))
          (ih (fun j hj ↦ h0 j (Finset.mem_insert_of_mem hj))
            (fun j hj ↦ h1 j (Finset.mem_insert_of_mem hj)))
          (Finset.prod_nonneg fun j hj ↦ h0 j (Finset.mem_insert_of_mem hj))
          (Real.exp_pos _).le
  calc ∏ j ∈ Finset.Ico m k, (1 - α * diminishingStepSize ε h ξ j)
      ≤ ∏ j ∈ Finset.Ico m k, Real.exp (-(α * ε * (1 / ((j : ℝ) + h) ^ ξ))) :=
        hprod_le (Finset.Ico m k) hnonneg hle_exp
    _ = Real.exp (∑ j ∈ Finset.Ico m k, -(α * ε * (1 / ((j : ℝ) + h) ^ ξ))) :=
        (Real.exp_sum _ _).symm
    _ = Real.exp (-α * ε * ∑ j ∈ Finset.Ico m k, 1 / ((j : ℝ) + h) ^ ξ) := by
        rw [hsum_neg, ← Finset.mul_sum]

private lemma prod_one_sub_diminishing_xi_one_le {ε h α : ℝ} {m k : ℕ}
    (hα : 0 < α) (hε : 0 < ε) (hh : 0 < h)
    (hm_bound : α * ε / ((m : ℝ) + h) ≤ 1) (hmk : m ≤ k) :
    ∏ j ∈ Finset.Ico m k, (1 - α * diminishingStepSize ε h 1 j) ≤
      (((m : ℝ) + h) / ((k : ℝ) + h)) ^ (α * ε) := by
  have hm_pos : 0 < (m : ℝ) + h := by positivity
  have hk_pos : 0 < (k : ℝ) + h := by positivity
  have h1 := prod_one_sub_diminishing_le_exp_neg_sum (ξ := 1) (k := k) hα hε hh zero_le_one
    (by simpa using hm_bound)
  have hsum := sub_log_le_sum_Ico_inv hm_pos hmk
  have hsum1 : ∑ j ∈ Finset.Ico m k, 1 / ((j : ℝ) + h) ^ (1 : ℝ) =
      ∑ j ∈ Finset.Ico m k, 1 / ((j : ℝ) + h) :=
    Finset.sum_congr rfl fun _ _ ↦ by rw [Real.rpow_one]
  rw [hsum1] at h1
  have hexp_le : -α * ε * ∑ j ∈ Finset.Ico m k, 1 / ((j : ℝ) + h) ≤
      (α * ε) * Real.log (((m : ℝ) + h) / ((k : ℝ) + h)) := by
    rw [Real.log_div hm_pos.ne' hk_pos.ne']
    nlinarith [mul_pos hα hε]
  calc ∏ j ∈ Finset.Ico m k, (1 - α * diminishingStepSize ε h 1 j)
      ≤ Real.exp (-α * ε * ∑ j ∈ Finset.Ico m k, 1 / ((j : ℝ) + h)) := h1
    _ ≤ Real.exp ((α * ε) * Real.log (((m : ℝ) + h) / ((k : ℝ) + h))) :=
        Real.exp_le_exp.mpr hexp_le
    _ = (((m : ℝ) + h) / ((k : ℝ) + h)) ^ (α * ε) := by
        rw [mul_comm (α * ε), Real.rpow_def_of_pos (div_pos hm_pos hk_pos)]

private lemma A2_xi_one_le_A3 {ε h α : ℝ} {K k : ℕ}
    (hα : 0 < α) (hε : 0 < ε) (hh1 : 1 ≤ h)
    (hK_bound : α * ε / ((K : ℝ) + h) ≤ 1) :
    ∑ i ∈ Finset.Ico K k, (1 / ((i : ℝ) + h) ^ (2 * (1 : ℝ))) *
      ∏ j ∈ Finset.Ico (i + 1) k, (1 - α * diminishingStepSize ε h 1 j) ≤
    (4 / ((k : ℝ) + h) ^ (α * ε)) *
      ∑ i ∈ Finset.Ico K k, 1 / ((i : ℝ) + 1 + h) ^ (2 - α * ε) := by
  have hh_pos : 0 < h := by linarith
  have hk_pos : 0 < (k : ℝ) + h := by positivity
  calc ∑ i ∈ Finset.Ico K k, (1 / ((i : ℝ) + h) ^ (2 * (1 : ℝ))) *
        ∏ j ∈ Finset.Ico (i + 1) k, (1 - α * diminishingStepSize ε h 1 j)
      ≤ ∑ i ∈ Finset.Ico K k, (1 / ((i : ℝ) + h) ^ (2 : ℝ)) *
          ((((i + 1 : ℕ) : ℝ) + h) / ((k : ℝ) + h)) ^ (α * ε) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        rw [Finset.mem_Ico] at hi
        have hi_bound : α * ε / (((i + 1 : ℕ) : ℝ) + h) ≤ 1 := by
          have hden : (K : ℝ) + h ≤ ((i + 1 : ℕ) : ℝ) + h := by
            push_cast; linarith [show (K : ℝ) ≤ (i : ℝ) from Nat.cast_le.mpr hi.1]
          exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hden).trans hK_bound
        have hprod := prod_one_sub_diminishing_xi_one_le hα hε hh_pos hi_bound hi.2
        rw [show (2 : ℝ) * 1 = 2 by ring]
        exact mul_le_mul_of_nonneg_left hprod (by positivity)
    _ ≤ ∑ i ∈ Finset.Ico K k, (4 / ((k : ℝ) + h) ^ (α * ε)) *
          (1 / ((i : ℝ) + 1 + h) ^ (2 - α * ε)) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hi0 : 0 < (i : ℝ) + h := by positivity
        have hi1 : 0 < (i : ℝ) + 1 + h := by positivity
        have hcast : ((i + 1 : ℕ) : ℝ) + h = (i : ℝ) + 1 + h := by push_cast; ring
        rw [hcast, Real.div_rpow hi1.le hk_pos.le]
        have hratio_le : ((i : ℝ) + 1 + h) / ((i : ℝ) + h) ≤ 2 := by
          rw [div_le_iff₀ hi0]; linarith [Nat.cast_nonneg (α := ℝ) i]
        have hratio_sq : (((i : ℝ) + 1 + h) / ((i : ℝ) + h)) ^ (2 : ℝ) ≤ 4 := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          nlinarith [hratio_le, show 0 ≤ ((i : ℝ) + 1 + h) / ((i : ℝ) + h) by positivity]
        have hrewrite : (1 / ((i : ℝ) + h) ^ (2 : ℝ)) *
              (((i : ℝ) + 1 + h) ^ (α * ε) / ((k : ℝ) + h) ^ (α * ε)) =
            (((i : ℝ) + 1 + h) / ((i : ℝ) + h)) ^ (2 : ℝ) *
              ((1 / ((k : ℝ) + h) ^ (α * ε)) * (1 / ((i : ℝ) + 1 + h) ^ (2 - α * ε))) := by
          rw [Real.div_rpow hi1.le hi0.le, Real.rpow_sub hi1]
          have h1 : ((i : ℝ) + 1 + h) ^ (2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hi1 2).ne'
          have h2 : ((i : ℝ) + 1 + h) ^ (α * ε) ≠ 0 := (Real.rpow_pos_of_pos hi1 _).ne'
          field_simp [h1, h2]
        rw [hrewrite]
        calc (((i : ℝ) + 1 + h) / ((i : ℝ) + h)) ^ (2 : ℝ) *
              ((1 / ((k : ℝ) + h) ^ (α * ε)) * (1 / ((i : ℝ) + 1 + h) ^ (2 - α * ε)))
            ≤ 4 * ((1 / ((k : ℝ) + h) ^ (α * ε)) * (1 / ((i : ℝ) + 1 + h) ^ (2 - α * ε))) :=
              mul_le_mul_of_nonneg_right hratio_sq (by positivity)
          _ = (4 / ((k : ℝ) + h) ^ (α * ε)) * (1 / ((i : ℝ) + 1 + h) ^ (2 - α * ε)) := by ring
    _ = (4 / ((k : ℝ) + h) ^ (α * ε)) *
          ∑ i ∈ Finset.Ico K k, 1 / ((i : ℝ) + 1 + h) ^ (2 - α * ε) :=
        (Finset.mul_sum _ _ _).symm

/-- **Explicit diminishing step-size bound ($\xi = 1$, $\alpha\epsilon < 1$, Corollary 2 (1)(a))**:
for $k \ge K$, the bound decays as $O(\ln(k) / k^{\alpha\epsilon})$. -/
theorem diminishingBoundRHS_xi_one_lt {β₁ β₂ ε h α L₃ : ℝ} {K k : ℕ}
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hL₃ : 0 ≤ L₃)
    (hα : 0 < α) (hε : 0 < ε) (hh : 1 ≤ h) (hεh : ε ≤ h) (hKk : K ≤ k)
    (hK_bound : α * ε / ((K : ℝ) + h) ^ (1 : ℝ) ≤ 1) (hαε : α * ε < 1) :
    diminishingBoundRHS β₁ β₂ ε h 1 α L₃ K k ≤
      β₁ * (((K : ℝ) + h) / ((k : ℝ) + h)) ^ (α * ε) +
        (8 * β₂ * ε ^ 2 * L₃ / (1 - α * ε)) *
          ((Real.log (((k : ℝ) + h) / ε) + 1) / ((k : ℝ) + h) ^ (α * ε)) := by
  have hh_pos : 0 < h := by linarith
  have hK_pos : 0 < (K : ℝ) + h := by positivity
  have hK_bound' : α * ε / ((K : ℝ) + h) ≤ 1 := by simpa using hK_bound
  have hA₁ := prod_one_sub_diminishing_xi_one_le hα hε hh_pos hK_bound' hKk
  have hA₂ : ∑ i ∈ Finset.Ico K k, (1 / ((i : ℝ) + h) ^ (2 * (1 : ℝ))) *
        ∏ j ∈ Finset.Ico (i + 1) k, (1 - α * diminishingStepSize ε h 1 j) ≤
      (4 / ((k : ℝ) + h) ^ (α * ε)) * (1 / (1 - α * ε)) := by
    refine (A2_xi_one_le_A3 hα hε hh hK_bound').trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hsum := sum_Ico_rpow_add_one_le_sub_rpow_div (c := h) (p := 2 - α * ε)
      hK_pos (by linarith) (by linarith) hKk
    refine hsum.trans ?_
    rw [show 1 - (2 - α * ε) = -(1 - α * ε) by ring, div_neg, neg_div', neg_sub]
    have hK_rpow_le : ((K : ℝ) + h) ^ (-(1 - α * ε)) ≤ 1 := by
      rw [Real.rpow_neg hK_pos.le]
      exact inv_le_one_of_one_le₀
        (Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) K]) (by linarith))
    have hk_rpow_nn : 0 ≤ ((k : ℝ) + h) ^ (-(1 - α * ε)) := by positivity
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  refine (diminishingBoundRHS_le_of_bounds hβ₁ hβ₂ hL₃ hε hεh hA₁ hA₂).trans_eq ?_
  ring

/-- **Explicit diminishing step-size bound ($\xi = 1$, $\alpha\epsilon = 1$, Corollary 2 (1)(b))**:
for $k \ge K$, the bound decays as $O(\ln(k)^2 / k)$. -/
theorem diminishingBoundRHS_xi_one_eq {β₁ β₂ ε h α L₃ : ℝ} {K k : ℕ}
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hL₃ : 0 ≤ L₃)
    (hα : 0 < α) (hε : 0 < ε) (hh : 1 ≤ h) (hεh : ε ≤ h) (hKk : K ≤ k)
    (hK_bound : α * ε / ((K : ℝ) + h) ^ (1 : ℝ) ≤ 1) (hαε : α * ε = 1) :
    diminishingBoundRHS β₁ β₂ ε h 1 α L₃ K k ≤
      β₁ * (((K : ℝ) + h) / ((k : ℝ) + h)) +
        8 * β₂ * ε ^ 2 * L₃ *
          (Real.log (((k : ℝ) + h) / ((K : ℝ) + h)) *
            (Real.log (((k : ℝ) + h) / ε) + 1) / ((k : ℝ) + h)) := by
  have hh_pos : 0 < h := by linarith
  have hK_pos : 0 < (K : ℝ) + h := by positivity
  have hk_pos : 0 < (k : ℝ) + h := by positivity
  have hK_bound' : α * ε / ((K : ℝ) + h) ≤ 1 := by simpa using hK_bound
  have hA₁ : ∏ j ∈ Finset.Ico K k, (1 - α * diminishingStepSize ε h 1 j) ≤
      ((K : ℝ) + h) / ((k : ℝ) + h) := by
    have h1 := prod_one_sub_diminishing_xi_one_le hα hε hh_pos hK_bound' hKk
    rwa [hαε, Real.rpow_one] at h1
  have hA₂ : ∑ i ∈ Finset.Ico K k, (1 / ((i : ℝ) + h) ^ (2 * (1 : ℝ))) *
        ∏ j ∈ Finset.Ico (i + 1) k, (1 - α * diminishingStepSize ε h 1 j) ≤
      (4 / ((k : ℝ) + h)) * Real.log (((k : ℝ) + h) / ((K : ℝ) + h)) := by
    have h1 := A2_xi_one_le_A3 (k := k) hα hε hh hK_bound'
    rw [hαε, Real.rpow_one, show (2 : ℝ) - 1 = 1 by ring] at h1
    refine h1.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hsum_eq : ∑ i ∈ Finset.Ico K k, 1 / ((i : ℝ) + 1 + h) ^ (1 : ℝ) =
        ∑ i ∈ Finset.Ico K k, 1 / ((i : ℝ) + 1 + h) :=
      Finset.sum_congr rfl fun _ _ ↦ by rw [Real.rpow_one]
    rw [hsum_eq]
    exact (sum_Ico_inv_add_one_le_sub_log hK_pos hKk).trans_eq
      (Real.log_div hk_pos.ne' hK_pos.ne').symm
  refine (diminishingBoundRHS_le_of_bounds hβ₁ hβ₂ hL₃ hε hεh hA₁ hA₂).trans_eq ?_
  ring

/-- **Explicit diminishing step-size bound ($\xi = 1$, $\alpha\epsilon > 1$, Corollary 2 (1)(c))**:
for $k \ge K$, the bound decays at the optimal $O(\ln(k) / k)$ rate. -/
theorem diminishingBoundRHS_xi_one_gt {β₁ β₂ ε h α L₃ : ℝ} {K k : ℕ}
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hL₃ : 0 ≤ L₃)
    (hα : 0 < α) (hε : 0 < ε) (hh : 1 ≤ h) (hεh : ε ≤ h) (hKk : K ≤ k)
    (hK_bound : α * ε / ((K : ℝ) + h) ^ (1 : ℝ) ≤ 1) (hαε : 1 < α * ε) :
    diminishingBoundRHS β₁ β₂ ε h 1 α L₃ K k ≤
      β₁ * (((K : ℝ) + h) / ((k : ℝ) + h)) ^ (α * ε) +
        (8 * Real.exp 1 * β₂ * ε ^ 2 * L₃ / (α * ε - 1)) *
          ((Real.log (((k : ℝ) + h) / ε) + 1) / ((k : ℝ) + h)) := by
  have hh_pos : 0 < h := by linarith
  have hK_pos : 0 < (K : ℝ) + h := by positivity
  have hk_pos : 0 < (k : ℝ) + h := by positivity
  have hK_bound' : α * ε / ((K : ℝ) + h) ≤ 1 := by simpa using hK_bound
  have hA₁ := prod_one_sub_diminishing_xi_one_le hα hε hh_pos hK_bound' hKk
  have hexp1 : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hA₃ : ∑ i ∈ Finset.Ico K k, 1 / ((i : ℝ) + 1 + h) ^ (2 - α * ε) ≤
      Real.exp 1 / (α * ε - 1) * ((k : ℝ) + h) ^ (α * ε - 1) := by
    rcases lt_trichotomy (α * ε) 2 with hlt2 | heq2 | hgt2
    · have hsum := sum_Ico_rpow_add_one_le_sub_rpow_div (c := h) (p := 2 - α * ε)
        hK_pos (by linarith) (by linarith) hKk
      rw [show 1 - (2 - α * ε) = α * ε - 1 by ring] at hsum
      have hk_sub_le : (((k : ℝ) + h) ^ (α * ε - 1) - ((K : ℝ) + h) ^ (α * ε - 1)) /
          (α * ε - 1) ≤ ((k : ℝ) + h) ^ (α * ε - 1) / (α * ε - 1) :=
        div_le_div_of_nonneg_right (by linarith [Real.rpow_nonneg hK_pos.le (α * ε - 1)])
          (by linarith)
      have h1 : ((k : ℝ) + h) ^ (α * ε - 1) / (α * ε - 1) ≤
          Real.exp 1 / (α * ε - 1) * ((k : ℝ) + h) ^ (α * ε - 1) := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (le_mul_of_one_le_left (by positivity) hexp1) (by linarith)
      exact hsum.trans (hk_sub_le.trans h1)
    · have hpow0 : ∀ i ∈ Finset.Ico K k, 1 / ((i : ℝ) + 1 + h) ^ (2 - α * ε) = 1 := fun _ _ ↦ by
        rw [heq2, sub_self, Real.rpow_zero, div_one]
      rw [Finset.sum_congr rfl hpow0, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one, heq2]
      norm_num
      have hk_ge : ((k - K : ℕ) : ℝ) ≤ (k : ℝ) + h := by
        rw [Nat.cast_sub hKk]; linarith [Nat.cast_nonneg (α := ℝ) K]
      exact hk_ge.trans (le_mul_of_one_le_left (by positivity) hexp1)
    · have hrew : ∀ i ∈ Finset.Ico K k,
          1 / ((i : ℝ) + 1 + h) ^ (2 - α * ε) = ((i : ℝ) + (1 + h)) ^ (α * ε - 2) := by
        intro i _
        have hi_pos : 0 < (i : ℝ) + (1 + h) := by positivity
        rw [show (i : ℝ) + 1 + h = (i : ℝ) + (1 + h) by ring,
          one_div, ← Real.rpow_neg hi_pos.le, neg_sub]
      rw [Finset.sum_congr rfl hrew]
      have hsum := sum_Ico_rpow_le_sub_rpow_div (c := 1 + h) (q := α * ε - 2)
        (by positivity) (by linarith) hKk
      rw [show α * ε - 2 + 1 = α * ε - 1 by ring] at hsum
      have h1 : (((k : ℝ) + (1 + h)) ^ (α * ε - 1) - ((K : ℝ) + (1 + h)) ^ (α * ε - 1)) /
          (α * ε - 1) ≤ ((k : ℝ) + 1 + h) ^ (α * ε - 1) / (α * ε - 1) := by
        rw [show (k : ℝ) + (1 + h) = (k : ℝ) + 1 + h by ring]
        exact div_le_div_of_nonneg_right
          (by linarith [Real.rpow_nonneg (show 0 ≤ (K : ℝ) + (1 + h) by positivity) (α * ε - 1)])
          (by linarith)
      have hratio_exp : ((k : ℝ) + 1 + h) ^ (α * ε - 1) ≤
          Real.exp 1 * ((k : ℝ) + h) ^ (α * ε - 1) := by
        have hstep1 : ((k : ℝ) + 1 + h) / ((k : ℝ) + h) ≤ Real.exp (1 / ((k : ℝ) + h)) := by
          have hadd : 1 + 1 / ((k : ℝ) + h) = ((k : ℝ) + 1 + h) / ((k : ℝ) + h) := by
            field_simp [hk_pos.ne']; ring
          rw [← hadd, add_comm (1 : ℝ)]
          exact Real.add_one_le_exp (1 / ((k : ℝ) + h))
        have hstep2 : (((k : ℝ) + 1 + h) / ((k : ℝ) + h)) ^ (α * ε - 1) ≤
            (Real.exp (1 / ((k : ℝ) + h))) ^ (α * ε - 1) :=
          Real.rpow_le_rpow (by positivity) hstep1 (by linarith)
        rw [← Real.exp_mul, Real.div_rpow (by positivity) hk_pos.le] at hstep2
        have harg : (1 / ((k : ℝ) + h)) * (α * ε - 1) ≤ 1 := by
          have hkK : α * ε ≤ (k : ℝ) + h :=
            ((div_le_one hK_pos).mp hK_bound').trans (by gcongr)
          rw [one_div, inv_mul_le_iff₀ hk_pos]
          linarith
        have hle := (div_le_iff₀ (Real.rpow_pos_of_pos hk_pos _)).mp
          (hstep2.trans (Real.exp_le_exp.mpr harg))
        simpa [mul_comm] using hle
      have h2 : ((k : ℝ) + 1 + h) ^ (α * ε - 1) / (α * ε - 1) ≤
          Real.exp 1 / (α * ε - 1) * ((k : ℝ) + h) ^ (α * ε - 1) := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right hratio_exp (by linarith)
      exact hsum.trans (h1.trans h2)
  have hA₂ : ∑ i ∈ Finset.Ico K k, (1 / ((i : ℝ) + h) ^ (2 * (1 : ℝ))) *
        ∏ j ∈ Finset.Ico (i + 1) k, (1 - α * diminishingStepSize ε h 1 j) ≤
      (4 * Real.exp 1 / (α * ε - 1)) * (1 / ((k : ℝ) + h)) := by
    refine (A2_xi_one_le_A3 hα hε hh hK_bound').trans ?_
    calc (4 / ((k : ℝ) + h) ^ (α * ε)) *
          ∑ i ∈ Finset.Ico K k, 1 / ((i : ℝ) + 1 + h) ^ (2 - α * ε)
        ≤ (4 / ((k : ℝ) + h) ^ (α * ε)) *
            (Real.exp 1 / (α * ε - 1) * ((k : ℝ) + h) ^ (α * ε - 1)) :=
          mul_le_mul_of_nonneg_left hA₃ (by positivity)
      _ = (4 * Real.exp 1 / (α * ε - 1)) * (1 / ((k : ℝ) + h)) := by
          rw [Real.rpow_sub hk_pos, Real.rpow_one]
          have h1 : ((k : ℝ) + h) ^ (α * ε) ≠ 0 := (Real.rpow_pos_of_pos hk_pos _).ne'
          field_simp [h1, hk_pos.ne', (show α * ε - 1 ≠ 0 by linarith)]
  refine (diminishingBoundRHS_le_of_bounds hβ₁ hβ₂ hL₃ hε hεh hA₁ hA₂).trans_eq ?_
  ring

private lemma A2_xi_lt_one_le {ε h ξ α : ℝ} {K : ℕ}
    (hα : 0 < α) (hε : 0 < ε) (hh : 0 < h) (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1)
    (hK_bound : α * ε / ((K : ℝ) + h) ^ ξ ≤ 1)
    (hK_thresh : (2 * ξ / (α * ε)) ^ (1 / (1 - ξ)) ≤ (K : ℝ) + h) :
    ∀ k ≥ K,
      ∑ i ∈ Finset.Ico K k, (1 / ((i : ℝ) + h) ^ (2 * ξ)) *
        ∏ j ∈ Finset.Ico (i + 1) k, (1 - α * diminishingStepSize ε h ξ j) ≤
      (2 / (α * ε)) * (1 / ((k : ℝ) + h) ^ ξ) := by
  have hξ0 : 0 < ξ := hξ.1
  let u : ℕ → ℝ := fun n ↦
    ∑ i ∈ Finset.Ico K n, (1 / ((i : ℝ) + h) ^ (2 * ξ)) *
      ∏ j ∈ Finset.Ico (i + 1) n, (1 - α * diminishingStepSize ε h ξ j)
  change ∀ k ≥ K, u k ≤ (2 / (α * ε)) * (1 / ((k : ℝ) + h) ^ ξ)
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
      simp only [u, Finset.Ico_self, Finset.sum_empty]
      positivity
  | succ k hk ih =>
      have hu_rec : u (k + 1) =
          (1 - α * diminishingStepSize ε h ξ k) * u k + 1 / ((k : ℝ) + h) ^ (2 * ξ) := by
        dsimp [u]
        rw [Finset.sum_Ico_succ_top hk, Finset.Ico_self, Finset.prod_empty, mul_one]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_Ico] at hi
        rw [Finset.prod_Ico_succ_top (by omega : i + 1 ≤ k)]
        ring
      have hk_pos : 0 < (k : ℝ) + h := by positivity
      have hk_bound : 0 ≤ 1 - α * diminishingStepSize ε h ξ k := by
        dsimp [diminishingStepSize]
        have h1 : (K : ℝ) + h ≤ (k : ℝ) + h := by gcongr
        have h2 : ((K : ℝ) + h) ^ ξ ≤ ((k : ℝ) + h) ^ ξ :=
          Real.rpow_le_rpow (by positivity) h1 hξ0.le
        have h3 : α * (ε / ((k : ℝ) + h) ^ ξ) ≤ α * ε / ((K : ℝ) + h) ^ ξ := by
          rw [mul_div_assoc']
          exact div_le_div_of_nonneg_left (by positivity)
            (Real.rpow_pos_of_pos (by positivity) ξ) h2
        linarith
      have hsplit : ((k : ℝ) + h) ^ (2 * ξ) = ((k : ℝ) + h) ^ ξ * ((k : ℝ) + h) ^ ξ := by
        rw [← Real.rpow_add hk_pos]; congr 1; ring
      have hstep1 : u (k + 1) ≤ (2 / (α * ε)) * (1 / ((k : ℝ) + h) ^ ξ) -
          1 / ((k : ℝ) + h) ^ (2 * ξ) := by
        rw [hu_rec]
        have hmul := mul_le_mul_of_nonneg_left ih hk_bound
        have hrew : (1 - α * diminishingStepSize ε h ξ k) *
              ((2 / (α * ε)) * (1 / ((k : ℝ) + h) ^ ξ)) + 1 / ((k : ℝ) + h) ^ (2 * ξ) =
            (2 / (α * ε)) * (1 / ((k : ℝ) + h) ^ ξ) - 1 / ((k : ℝ) + h) ^ (2 * ξ) := by
          dsimp [diminishingStepSize]
          rw [hsplit]
          have hne : ((k : ℝ) + h) ^ ξ ≠ 0 := (Real.rpow_pos_of_pos hk_pos ξ).ne'
          field_simp [hα.ne', hε.ne', hne]
          ring
        linarith
      have hk1_pos : 0 < (k : ℝ) + 1 + h := by positivity
      have hexp_inv : Real.exp (-1 / ((k : ℝ) + h)) ≤ ((k : ℝ) + h) / ((k : ℝ) + 1 + h) := by
        have hadd : 1 + 1 / ((k : ℝ) + h) = ((k : ℝ) + 1 + h) / ((k : ℝ) + h) := by
          field_simp [hk_pos.ne']; ring
        have h1 : ((k : ℝ) + 1 + h) / ((k : ℝ) + h) ≤ Real.exp (1 / ((k : ℝ) + h)) := by
          rw [← hadd, add_comm (1 : ℝ)]
          exact Real.add_one_le_exp (1 / ((k : ℝ) + h))
        have hinv := inv_anti₀ (div_pos hk1_pos hk_pos) h1
        rw [inv_div, ← Real.exp_neg] at hinv
        simpa [neg_div] using hinv
      have hrpow_ge : 1 - ξ / ((k : ℝ) + h) ≤ (((k : ℝ) + h) / ((k : ℝ) + 1 + h)) ^ ξ := by
        have h1 : (Real.exp (-1 / ((k : ℝ) + h))) ^ ξ ≤ (((k : ℝ) + h) / ((k : ℝ) + 1 + h)) ^ ξ :=
          Real.rpow_le_rpow (Real.exp_pos _).le hexp_inv hξ0.le
        rw [← Real.exp_mul] at h1
        have h2 : 1 - ξ / ((k : ℝ) + h) ≤ Real.exp ((-1 / ((k : ℝ) + h)) * ξ) := by
          have hadd := Real.add_one_le_exp ((-1 / ((k : ℝ) + h)) * ξ)
          linarith [show (-1 / ((k : ℝ) + h)) * ξ + 1 = 1 - ξ / ((k : ℝ) + h) by ring]
        exact h2.trans h1
      have hk_thresh : 2 * ξ / (α * ε) ≤ ((k : ℝ) + h) ^ (1 - ξ) := by
        have h1 : (2 * ξ / (α * ε)) ^ (1 / (1 - ξ)) ≤ (k : ℝ) + h :=
          hK_thresh.trans (by gcongr)
        exact rpow_base_ge_of_inv_rpow_le (by positivity) (sub_pos.mpr hξ.2) h1
      have hdiff_le : ((k : ℝ) + h) ^ ξ *
          (1 - (((k : ℝ) + h) / ((k : ℝ) + 1 + h)) ^ ξ) ≤ α * ε / 2 := by
        have h1 : 1 - (((k : ℝ) + h) / ((k : ℝ) + 1 + h)) ^ ξ ≤ ξ / ((k : ℝ) + h) := by linarith
        have h2 : ((k : ℝ) + h) ^ ξ * (1 - (((k : ℝ) + h) / ((k : ℝ) + 1 + h)) ^ ξ) ≤
            ((k : ℝ) + h) ^ ξ * (ξ / ((k : ℝ) + h)) :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hk_pos.le ξ)
        have h3 : ((k : ℝ) + h) ^ ξ * (ξ / ((k : ℝ) + h)) = ξ / ((k : ℝ) + h) ^ (1 - ξ) := by
          rw [Real.rpow_sub hk_pos, Real.rpow_one]
          have hne : ((k : ℝ) + h) ^ ξ ≠ 0 := (Real.rpow_pos_of_pos hk_pos ξ).ne'
          field_simp [hne, hk_pos.ne']
        have h4 : ξ / ((k : ℝ) + h) ^ (1 - ξ) ≤ α * ε / 2 := by
          have hpos_r : 0 < ((k : ℝ) + h) ^ (1 - ξ) := Real.rpow_pos_of_pos hk_pos _
          rw [div_le_div_iff₀ hpos_r zero_lt_two]
          have hmul := (div_le_iff₀ (mul_pos hα hε)).mp hk_thresh
          linarith
        exact h2.trans (h3.le.trans h4)
      have hcast : ((k + 1 : ℕ) : ℝ) + h = (k : ℝ) + 1 + h := by push_cast; ring
      rw [hcast]
      have hpos_xi : 0 < ((k : ℝ) + h) ^ ξ := Real.rpow_pos_of_pos hk_pos ξ
      have hnn_inv : 0 ≤ 1 / ((k : ℝ) + h) ^ (2 * ξ) :=
        div_nonneg zero_le_one (Real.rpow_nonneg hk_pos.le _)
      have hgap : (2 / (α * ε)) * (1 / ((k : ℝ) + h) ^ ξ) - 1 / ((k : ℝ) + h) ^ (2 * ξ) ≤
          (2 / (α * ε)) * (1 / ((k : ℝ) + 1 + h) ^ ξ) := by
        have hrew1 : (2 / (α * ε)) * (1 / ((k : ℝ) + h) ^ ξ) -
            (2 / (α * ε)) * (1 / ((k : ℝ) + 1 + h) ^ ξ) =
            (2 / (α * ε)) * ((1 / ((k : ℝ) + h) ^ (2 * ξ)) *
              (((k : ℝ) + h) ^ ξ * (1 - (((k : ℝ) + h) / ((k : ℝ) + 1 + h)) ^ ξ))) := by
          rw [Real.div_rpow hk_pos.le hk1_pos.le, hsplit]
          have hne1 : ((k : ℝ) + h) ^ ξ ≠ 0 := hpos_xi.ne'
          have hne2 : ((k : ℝ) + 1 + h) ^ ξ ≠ 0 := (Real.rpow_pos_of_pos hk1_pos ξ).ne'
          field_simp [hα.ne', hε.ne', hne1, hne2]
        have hle_diff : (2 / (α * ε)) * (1 / ((k : ℝ) + h) ^ ξ) -
            (2 / (α * ε)) * (1 / ((k : ℝ) + 1 + h) ^ ξ) ≤ 1 / ((k : ℝ) + h) ^ (2 * ξ) := by
          rw [hrew1]
          calc (2 / (α * ε)) * ((1 / ((k : ℝ) + h) ^ (2 * ξ)) *
                (((k : ℝ) + h) ^ ξ * (1 - (((k : ℝ) + h) / ((k : ℝ) + 1 + h)) ^ ξ)))
              ≤ (2 / (α * ε)) * ((1 / ((k : ℝ) + h) ^ (2 * ξ)) * (α * ε / 2)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hdiff_le hnn_inv) (by positivity)
            _ = 1 / ((k : ℝ) + h) ^ (2 * ξ) := by field_simp [hα.ne', hε.ne']
        linarith
      exact hstep1.trans hgap

/-- **Explicit diminishing step-size bound ($\xi \in (0, 1)$, Corollary 2 (2))**:
when $K + h \ge [2\xi / (\alpha\epsilon)]^{1/(1 - \xi)}$, for all $k \ge K$ the bound decays as
$O(\ln(k) / k^\xi)$. -/
theorem diminishingBoundRHS_xi_lt_one {β₁ β₂ ε h ξ α L₃ : ℝ} {K k : ℕ}
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hL₃ : 0 ≤ L₃)
    (hα : 0 < α) (hε : 0 < ε) (hh : 1 ≤ h) (hεh : ε ≤ h)
    (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) (hKk : K ≤ k)
    (hK_bound : α * ε / ((K : ℝ) + h) ^ ξ ≤ 1)
    (hK_thresh : (2 * ξ / (α * ε)) ^ (1 / (1 - ξ)) ≤ (K : ℝ) + h) :
    diminishingBoundRHS β₁ β₂ ε h ξ α L₃ K k ≤
      β₁ * Real.exp (-(α * ε / (1 - ξ)) *
          (((k : ℝ) + h) ^ (1 - ξ) - ((K : ℝ) + h) ^ (1 - ξ))) +
        (4 * β₂ * ε ^ 2 * L₃ / (α * ε)) *
          ((Real.log (((k : ℝ) + h) / ε) + 1) / ((k : ℝ) + h) ^ ξ) := by
  have hh_pos : 0 < h := by linarith
  have hK_pos : 0 < (K : ℝ) + h := by positivity
  have hA₁ : ∏ j ∈ Finset.Ico K k, (1 - α * diminishingStepSize ε h ξ j) ≤
      Real.exp (-(α * ε / (1 - ξ)) *
        (((k : ℝ) + h) ^ (1 - ξ) - ((K : ℝ) + h) ^ (1 - ξ))) := by
    have h1 := prod_one_sub_diminishing_le_exp_neg_sum (k := k) hα hε hh_pos hξ.1.le hK_bound
    have hsum := sub_rpow_div_le_sum_Ico_rpow (c := h) (p := ξ) hK_pos hξ.1 hξ.2.ne hKk
    have hexp_le : -α * ε * ∑ j ∈ Finset.Ico K k, 1 / ((j : ℝ) + h) ^ ξ ≤
        -(α * ε / (1 - ξ)) * (((k : ℝ) + h) ^ (1 - ξ) - ((K : ℝ) + h) ^ (1 - ξ)) := by
      have hmul := mul_le_mul_of_nonneg_left hsum (mul_pos hα hε).le
      have heq : -(α * ε / (1 - ξ)) * (((k : ℝ) + h) ^ (1 - ξ) - ((K : ℝ) + h) ^ (1 - ξ)) =
          -(α * ε * ((((k : ℝ) + h) ^ (1 - ξ) - ((K : ℝ) + h) ^ (1 - ξ)) / (1 - ξ))) := by ring
      rw [heq]; linarith
    exact h1.trans (Real.exp_le_exp.mpr hexp_le)
  have hA₂ := A2_xi_lt_one_le hα hε hh_pos hξ hK_bound hK_thresh k hKk
  refine (diminishingBoundRHS_le_of_bounds hβ₁ hβ₂ hL₃ hε hεh hA₁ hA₂).trans_eq ?_
  ring

end DiminishingRates

end Papers.arxiv_1905_11425

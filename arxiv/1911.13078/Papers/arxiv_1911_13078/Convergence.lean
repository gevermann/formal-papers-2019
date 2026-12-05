module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. V. Castelani, R. Lopes, W. V. I.
   Shirabayashi, F. N. C. Sobral, "A robust method based on LOVO functions for solving least
   squares problems", arXiv:1911.13078, https://arxiv.org/abs/1911.13078. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1911_13078.AlgorithmLMLOVO

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Global Convergence of LM-LOVO to Weakly Critical Points

Formalization of weak and strong LOVO criticality, step-length descent bounds, global
convergence along infinitely repeated active index subsets, cluster-point criticality, finite
termination under positive gradient tolerance, and a concrete nonlinear least-squares
convergence witness from Section 2 of Castelani–Lopes–Shirabayashi–Sobral (`arXiv:1911.13078`).

## Main declarations

- **Criticality (`def:w/s stationarity`)**: `Papers.arxiv_1911_13078.IsWeaklyCritical`,
  `Papers.arxiv_1911_13078.IsStronglyCritical`,
  `Papers.arxiv_1911_13078.isWeaklyCritical_iff`,
  `Papers.arxiv_1911_13078.isStronglyCritical_iff`,
  `Papers.arxiv_1911_13078.IsStronglyCritical.isWeaklyCritical`.
- **Step-length descent bound**:
  `Papers.arxiv_1911_13078.combLeastSquaresObj_sub_succ_ge_mul_norm_step_of_bound`,
  `Papers.arxiv_1911_13078.combLeastSquaresObj_sub_succ_ge_mul_norm_step`.
- **Global convergence (`maintheorem`)**:
  `Papers.arxiv_1911_13078.tendsto_norm_gradient_of_isLMLOVOSeq`,
  `Papers.arxiv_1911_13078.tendsto_norm_lovoLMGrad_of_isLMLOVOSeq`.
- **Corollaries & non-vacuity witness**:
  `Papers.arxiv_1911_13078.exists_infinite_active_subset_of_isLMLOVOSeq`,
  `Papers.arxiv_1911_13078.exists_cluster_point_isWeaklyCritical_of_isLMLOVOSeq`,
  `Papers.arxiv_1911_13078.not_infinite_isLMLOVOSeq_of_pos_tol`,
  `Papers.arxiv_1911_13078.exists_canonicalLMLOVOStopped_of_pos_tol`,
  `Papers.arxiv_1911_13078.exists_nonvacuous_isLMLOVOSeq_converges`.

## Source correspondence

- `clss.tex`:
  - Section 2: Definition `\ref{def:w/s stationarity}`
    (`IsWeaklyCritical`, `IsStronglyCritical`, `IsStronglyCritical.isWeaklyCritical`) and
    Theorem `\ref{maintheorem}` (`tendsto_norm_gradient_of_isLMLOVOSeq`,
    `exists_infinite_active_subset_of_isLMLOVOSeq`,
    `exists_cluster_point_isWeaklyCritical_of_isLMLOVOSeq`,
    `not_infinite_isLMLOVOSeq_of_pos_tol`, `exists_canonicalLMLOVOStopped_of_pos_tol`).

## Formalization Notes

None.
-/

public section

open Filter Matrix Set
open scoped Topology RealInnerProductSpace

namespace Papers.arxiv_1911_13078

/-! ### 1. Weak and Strong LOVO Stationarity -/

section Stationarity

variable {n r : ℕ}

/-- A point `x` is *weakly critical* for the LOVO least-squares problem `(F, p)` if `x` is a
stationary point of `subsetResidualObj F C` for some `C ∈ minimalSubsetFamily F p x`. -/
def IsWeaklyCritical (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)) (p : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  Optimization.IsLovoWeaklyCritical (residualSq F) p x

/-- A point `x` is *strongly critical* for the LOVO least-squares problem `(F, p)` if `x` is a
stationary point of `subsetResidualObj F C` for every `C ∈ minimalSubsetFamily F p x`. -/
def IsStronglyCritical (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)) (p : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  Optimization.IsLovoStronglyCritical (residualSq F) p x

/-- Definitional unfolding of `IsWeaklyCritical`. -/
theorem isWeaklyCritical_def (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (p : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    IsWeaklyCritical F p x = Optimization.IsLovoWeaklyCritical (residualSq F) p x := by
  rfl

/-- Definitional unfolding of `IsStronglyCritical`. -/
theorem isStronglyCritical_def (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (p : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    IsStronglyCritical F p x = Optimization.IsLovoStronglyCritical (residualSq F) p x := by
  rfl

private lemma mem_lovoMinimalSet_iff_mem_minimalSubsetFamily
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)) (p : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) (C : Finset (Fin r)) :
    C ∈ Optimization.lovoMinimalSet (residualSq F) p x ↔ C ∈ minimalSubsetFamily F p x := by
  rw [Optimization.mem_lovoMinimalSet_iff, mem_minimalSubsetFamily_iff, combLeastSquaresObj_def]
  simp_rw [subsetResidualObj_def, residualSq_apply]

private lemma subsetResidualObj_eq_sum_residualSq
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)) (C : Finset (Fin r)) :
    (fun z ↦ ∑ i ∈ C, residualSq F i z) = subsetResidualObj F C := by
  ext z
  rw [subsetResidualObj_def]
  simp_rw [residualSq_apply]

/-- Characterization of weak LOVO criticality in terms of `minimalSubsetFamily` and
`subsetResidualObj`. -/
theorem isWeaklyCritical_iff (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (p : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    IsWeaklyCritical F p x ↔
      ∃ C ∈ minimalSubsetFamily F p x, gradient (subsetResidualObj F C) x = 0 := by
  rw [isWeaklyCritical_def, Optimization.isLovoWeaklyCritical_def]
  constructor
  · rintro ⟨C, hC, hgrad⟩
    refine ⟨C, (mem_lovoMinimalSet_iff_mem_minimalSubsetFamily F p x C).mp hC, ?_⟩
    rwa [subsetResidualObj_eq_sum_residualSq] at hgrad
  · rintro ⟨C, hC, hgrad⟩
    refine ⟨C, (mem_lovoMinimalSet_iff_mem_minimalSubsetFamily F p x C).mpr hC, ?_⟩
    rwa [subsetResidualObj_eq_sum_residualSq]

/-- Characterization of strong LOVO criticality in terms of `minimalSubsetFamily` and
`subsetResidualObj`. -/
theorem isStronglyCritical_iff (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (p : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    IsStronglyCritical F p x ↔
      ∀ C ∈ minimalSubsetFamily F p x, gradient (subsetResidualObj F C) x = 0 := by
  rw [isStronglyCritical_def, Optimization.isLovoStronglyCritical_def]
  constructor
  · intro h C hC
    have hgrad := h C ((mem_lovoMinimalSet_iff_mem_minimalSubsetFamily F p x C).mpr hC)
    rwa [subsetResidualObj_eq_sum_residualSq] at hgrad
  · intro h C hC
    have hgrad := h C ((mem_lovoMinimalSet_iff_mem_minimalSubsetFamily F p x C).mp hC)
    rwa [subsetResidualObj_eq_sum_residualSq]

/-- Every strongly critical point is weakly critical whenever `p ≤ r`. -/
theorem IsStronglyCritical.isWeaklyCritical
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)} {p : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} (hp : p ≤ r) (hstrong : IsStronglyCritical F p x) :
    IsWeaklyCritical F p x := by
  rw [isWeaklyCritical_def]
  rw [isStronglyCritical_def] at hstrong
  exact Optimization.IsLovoStronglyCritical.isLovoWeaklyCritical (by simpa using hp) hstrong

private lemma norm_gradient_subsetResidualObj_eq
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)}
    {x : EuclideanSpace ℝ (Fin n)} (hF : DifferentiableAt ℝ F x) (C : Finset (Fin r)) :
    ‖gradient (subsetResidualObj F C) x‖ = ‖WithLp.toLp 2 (lovoLMGrad F C x)‖ := by
  rw [gradient_subsetResidualObj hF C]

private lemma lovoLMStep_eq_zero_iff
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)) (C : Finset (Fin r))
    (x : EuclideanSpace ℝ (Fin n)) {γ : ℝ} (hγ : 0 < γ) :
    lovoLMStep F C x γ = 0 ↔ lovoLMGrad F C x = 0 := by
  rw [lovoLMStep_def, lovoLMGrad_def, PaperLib.Optimization.lmGrad_def]
  constructor
  · intro h
    have h0 :
        PaperLib.Optimization.lmStep (subsetJacobian F C x) (subsetResidualVec F C x) γ = 0 := by
      ext i
      exact congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp i) h
    exact (PaperLib.Optimization.lmStep_eq_zero_iff _ _ hγ).mp h0
  · intro h
    have h0 :
        PaperLib.Optimization.lmStep (subsetJacobian F C x) (subsetResidualVec F C x) γ = 0 :=
      (PaperLib.Optimization.lmStep_eq_zero_iff _ _ hγ).mpr h
    rw [h0]
    rfl

end Stationarity

/-! ### 2. Step-Length Descent Bound -/

section StepDescent

variable {n r : ℕ}

/-- Explicit quantitative descent bound in terms of the step length `‖x (m + 1) - x m‖` given a
uniform Jacobian norm bound `M` on `C(x₀)`. -/
theorem combLeastSquaresObj_sub_succ_ge_mul_norm_step_of_bound
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)} {p : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {lamMin lamBar μ eps : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {idx : ℕ → Finset (Fin r)}
    {lam : ℕ → ℝ} {accExp : ℕ → ℕ}
    (h : IsLMLOVOSeq F p x₀ lamMin lamBar μ eps x idx lam accExp)
    {M : ℝ}
    (hM : ∀ z ∈ Optimization.lovoLevelSet (residualSq F) p x₀,
      ∀ C : Finset (Fin r), ‖subsetJacobianCLM F C z‖ ≤ M)
    {η : ℝ} (hη : 0 < η) {m : ℕ}
    (hm : η ≤ ‖WithLp.toLp 2 (lovoLMGrad F (idx m) (x m))‖) :
    let lamLow := min (lam 0) lamMin
    let c := μ * η / (2 * (1 + M ^ 2 / (lamLow * η ^ 2)))
    c * ‖x (m + 1) - x m‖ ≤
      combLeastSquaresObj F p (x m) - combLeastSquaresObj F p (x (m + 1)) := by
  intro lamLow c
  set g := WithLp.toLp 2 (lovoLMGrad F (idx m) (x m))
  set lamAcc := lamBar ^ accExp m * lam m
  set γ := lamAcc * ‖g‖ ^ 2
  set d := lovoLMStep F (idx m) (x m) γ
  have hlamLow_pos : 0 < lamLow := lt_min h.lam_zero_pos h.lamMin_pos
  have hlamLow_le_lam : lamLow ≤ lam m := h.min_lam_le m
  have h1_le_pow : (1 : ℝ) ≤ lamBar ^ accExp m := one_le_pow₀ h.one_lt_lamBar.le
  have hlamLow_le_acc : lamLow ≤ lamAcc := by
    calc lamLow ≤ lam m := hlamLow_le_lam
      _ = 1 * lam m := (one_mul _).symm
      _ ≤ lamBar ^ accExp m * lam m :=
        mul_le_mul_of_nonneg_right h1_le_pow (h.lam_pos m).le
  have hlamAcc_pos : 0 < lamAcc := lt_of_lt_of_le hlamLow_pos hlamLow_le_acc
  have hg_pos : 0 < ‖g‖ := lt_of_lt_of_le hη hm
  have hγ_pos : 0 < γ := by positivity
  have hstep_eq : x (m + 1) - x m = d := by
    rw [h.x_succ_eq m]
    exact add_sub_cancel_left (x m) d
  have hd_norm : ‖d‖ ≤ ‖g‖ / γ := norm_lovoLMStep_le F (idx m) (x m) hγ_pos
  have hd_mul_le : ‖d‖ * η * lamAcc ≤ 1 := by
    have hd1 : ‖d‖ ≤ 1 / (lamAcc * ‖g‖) := by
      calc ‖d‖ ≤ ‖g‖ / (lamAcc * ‖g‖ ^ 2) := hd_norm
        _ = 1 / (lamAcc * ‖g‖) := by field_simp [hlamAcc_pos.ne', hg_pos.ne']
    have hη_le_den : ‖d‖ * (lamAcc * η) ≤ ‖d‖ * (lamAcc * ‖g‖) := by gcongr
    have hd2 : ‖d‖ * (lamAcc * ‖g‖) ≤ 1 := by
      calc ‖d‖ * (lamAcc * ‖g‖)
          ≤ (1 / (lamAcc * ‖g‖)) * (lamAcc * ‖g‖) :=
            mul_le_mul_of_nonneg_right hd1 (by positivity)
        _ = 1 := div_mul_cancel₀ 1 (by positivity)
    linarith [hη_le_den, hd2]
  have hJM : ‖subsetJacobianCLM F (idx m) (x m)‖ ^ 2 ≤ M ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hM (x m) (h.mem_lovoLevelSet m) (idx m)) 2
  have hγ_low : lamLow * η ^ 2 ≤ γ := by
    have hη_sq : η ^ 2 ≤ ‖g‖ ^ 2 := pow_le_pow_left₀ hη.le hm 2
    exact mul_le_mul hlamLow_le_acc hη_sq (by positivity) hlamAcc_pos.le
  have hden_le : M ^ 2 + γ ≤ γ * (1 + M ^ 2 / (lamLow * η ^ 2)) := by
    have hM_le : M ^ 2 ≤ γ * (M ^ 2 / (lamLow * η ^ 2)) := by
      calc M ^ 2 = (lamLow * η ^ 2) * (M ^ 2 / (lamLow * η ^ 2)) := by
            field_simp [hlamLow_pos.ne', hη.ne']
        _ ≤ γ * (M ^ 2 / (lamLow * η ^ 2)) :=
            mul_le_mul_of_nonneg_right hγ_low (by positivity)
    linarith
  have hJden_le :
      ‖subsetJacobianCLM F (idx m) (x m)‖ ^ 2 + γ ≤ γ * (1 + M ^ 2 / (lamLow * η ^ 2)) := by
    linarith [hJM, hden_le]
  have hK_pos : 0 < 1 + M ^ 2 / (lamLow * η ^ 2) := by positivity
  have hqm_ge :
      ‖g‖ ^ 2 / (2 * (γ * (1 + M ^ 2 / (lamLow * η ^ 2)))) ≤
        lovoQuadModel F (idx m) (x m) γ 0 - lovoQuadModel F (idx m) (x m) γ d := by
    have hC := lovoQuadModel_zero_sub_lovoLMStep_ge F (idx m) (x m) hγ_pos (θ := 1) le_rfl
    rw [one_mul] at hC
    refine le_trans ?_ hC
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by gcongr)
  have hqm_simp :
      η * ‖d‖ / (2 * (1 + M ^ 2 / (lamLow * η ^ 2))) ≤
        ‖g‖ ^ 2 / (2 * (γ * (1 + M ^ 2 / (lamLow * η ^ 2)))) := by
    have heq :
        ‖g‖ ^ 2 / (2 * (γ * (1 + M ^ 2 / (lamLow * η ^ 2)))) =
          1 / (2 * lamAcc * (1 + M ^ 2 / (lamLow * η ^ 2))) := by
      dsimp [γ]; field_simp [hlamAcc_pos.ne', hg_pos.ne', hK_pos.ne']
    rw [heq]
    calc η * ‖d‖ / (2 * (1 + M ^ 2 / (lamLow * η ^ 2)))
        = (‖d‖ * η * lamAcc) / (2 * lamAcc * (1 + M ^ 2 / (lamLow * η ^ 2))) := by
          field_simp [hlamAcc_pos.ne', hK_pos.ne']
      _ ≤ 1 / (2 * lamAcc * (1 + M ^ 2 / (lamLow * η ^ 2))) :=
          div_le_div_of_nonneg_right hd_mul_le (by positivity)
  have hactual := combLeastSquaresObj_sub_add_lovoLMStep_ge F hγ_pos
    (h.grad_ne_zero m) (h.mu_le_ratio m)
  rw [← h.x_succ_eq m] at hactual
  have hmul :
      c * ‖d‖ ≤ μ * (lovoQuadModel F (idx m) (x m) γ 0 - lovoQuadModel F (idx m) (x m) γ d) := by
    calc c * ‖d‖ = μ * (η * ‖d‖ / (2 * (1 + M ^ 2 / (lamLow * η ^ 2)))) := by
          dsimp [c]; ring
      _ ≤ μ * (lovoQuadModel F (idx m) (x m) γ 0 - lovoQuadModel F (idx m) (x m) γ d) :=
          mul_le_mul_of_nonneg_left (hqm_simp.trans hqm_ge) h.mu_pos.le
  rw [hstep_eq]
  exact hmul.trans hactual

/-- Uniform step-length descent bound under `HasLipschitzGradLevelSet`: for any gradient floor
`η > 0`, there is `c > 0` such that every step `m` with `η ≤ ‖lovoLMGrad F (idx m) (x m)‖`
reduces `combLeastSquaresObj F p` by at least `c * ‖x (m + 1) - x m‖`. -/
theorem combLeastSquaresObj_sub_succ_ge_mul_norm_step
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)} {p : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {lamMin lamBar μ eps : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {idx : ℕ → Finset (Fin r)}
    {lam : ℕ → ℝ} {accExp : ℕ → ℕ}
    (h : IsLMLOVOSeq F p x₀ lamMin lamBar μ eps x idx lam accExp)
    (hLip : HasLipschitzGradLevelSet F p x₀) {η : ℝ} (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, η ≤ ‖WithLp.toLp 2 (lovoLMGrad F (idx m) (x m))‖ →
      c * ‖x (m + 1) - x m‖ ≤
        combLeastSquaresObj F p (x m) - combLeastSquaresObj F p (x (m + 1)) := by
  obtain ⟨M, _, hM⟩ := exists_jacobian_norm_bound_on_levelSet hLip
  let lamLow := min (lam 0) lamMin
  let c := μ * η / (2 * (1 + M ^ 2 / (lamLow * η ^ 2)))
  have hlamLow_pos : 0 < lamLow := lt_min h.lam_zero_pos h.lamMin_pos
  have hc_pos : 0 < c := by
    have hμ := h.mu_pos
    positivity
  exact ⟨c, hc_pos, fun m hm ↦ combLeastSquaresObj_sub_succ_ge_mul_norm_step_of_bound h hM hη hm⟩

end StepDescent

/-! ### 3. Global Convergence Along Infinitely Active Subsets -/

section GlobalConvergence

variable {n r : ℕ}

private lemma sum_Ico_sub_succ {E : Type*} [AddCommGroup E] (f : ℕ → E) {a b : ℕ}
    (hab : a ≤ b) : ∑ j ∈ Finset.Ico a b, (f (j + 1) - f j) = f b - f a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top hab, ih]
    abel

private lemma false_of_exists_drop
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)} {p : ℕ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hanti : Antitone (fun k ↦ combLeastSquaresObj F p (x k)))
    {δ : ℝ} (hδ : 0 < δ)
    (hdrop : ∀ M : ℕ, ∃ k₁ k₂ : ℕ, M ≤ k₁ ∧ k₁ < k₂ ∧
      δ ≤ combLeastSquaresObj F p (x k₁) - combLeastSquaresObj F p (x k₂)) : False := by
  have hind : ∀ N : ℕ, ∃ k : ℕ,
      combLeastSquaresObj F p (x k) ≤ combLeastSquaresObj F p (x 0) - (N : ℝ) * δ := by
    intro N
    induction N with
    | zero => exact ⟨0, by simp⟩
    | succ N ih =>
      obtain ⟨k, hk⟩ := ih
      obtain ⟨k₁, k₂, hk_le, _, hstep⟩ := hdrop k
      have hk₁_le : combLeastSquaresObj F p (x k₁) ≤ combLeastSquaresObj F p (x k) :=
        hanti hk_le
      refine ⟨k₂, ?_⟩
      push_cast
      linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (combLeastSquaresObj F p (x 0) / δ)
  have hN_mul : combLeastSquaresObj F p (x 0) < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN
  obtain ⟨k, hk⟩ := hind N
  have hnn := combLeastSquaresObj_nonneg F p (x k)
  linarith

private lemma subsetResidualObj_sub_le_of_ball
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)} (hC1 : ContDiff ℝ 1 F)
    (D : Finset (Fin r)) {yBar : EuclideanSpace ℝ (Fin n)} {R K : ℝ}
    (hK : ∀ z ∈ Metric.ball yBar R, ‖gradient (subsetResidualObj F D) z‖ ≤ K)
    {a b : EuclideanSpace ℝ (Fin n)} (ha : a ∈ Metric.ball yBar R)
    (hb : b ∈ Metric.ball yBar R) :
    subsetResidualObj F D a - subsetResidualObj F D b ≤ K * ‖b - a‖ := by
  have hdiff : ∀ z ∈ Metric.ball yBar R, DifferentiableAt ℝ (subsetResidualObj F D) z := fun z _ ↦
    (hasGradientAt_subsetResidualObj (hC1.differentiable one_ne_zero z) D).differentiableAt
  have hnorm : ∀ z ∈ Metric.ball yBar R, ‖fderiv ℝ (subsetResidualObj F D) z‖ ≤ K := by
    intro z hz
    have hfg := (hasGradientAt_subsetResidualObj (hC1.differentiable one_ne_zero z) D).hasFDerivAt
    rw [hfg.fderiv, LinearIsometryEquiv.norm_map,
      ← gradient_subsetResidualObj (hC1.differentiable one_ne_zero z) D]
    exact hK z hz
  have hmvt := (convex_ball yBar R).norm_image_sub_le_of_norm_fderiv_le hdiff hnorm hb ha
  rw [Real.norm_eq_abs, norm_sub_rev] at hmvt
  exact (le_abs_self _).trans hmvt

private lemma exists_radius_minimalSubsetFamily_subset
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)} (hC1 : ContDiff ℝ 1 F)
    {p : ℕ} (hp : p ≤ r) (yBar : EuclideanSpace ℝ (Fin n)) :
    ∃ r₁ : ℝ, 0 < r₁ ∧
      ∀ z ∈ Metric.ball yBar r₁, minimalSubsetFamily F p z ⊆ minimalSubsetFamily F p yBar := by
  classical
  let S := (Finset.univ : Finset (Fin r)).powersetCard p
  let I := minimalSubsetFamily F p yBar
  let diff := S \ I
  have hrad : ∀ D ∈ diff, ∃ rD : ℝ, 0 < rD ∧
      ∀ z ∈ Metric.ball yBar rD, combLeastSquaresObj F p z < subsetResidualObj F D z := by
    intro D hD
    have hDS : D ∈ S := (Finset.mem_sdiff.mp hD).1
    have hDI : D ∉ I := (Finset.mem_sdiff.mp hD).2
    have hle := combLeastSquaresObj_le_subsetResidualObj F hp hDS yBar
    have hne : combLeastSquaresObj F p yBar ≠ subsetResidualObj F D yBar := fun heq ↦
      hDI ((mem_minimalSubsetFamily_iff F).mpr ⟨hDS, heq⟩)
    have hpos : 0 < subsetResidualObj F D yBar - combLeastSquaresObj F p yBar :=
      sub_pos.mpr (lt_of_le_of_ne hle hne)
    have hcont : Continuous (fun z ↦ subsetResidualObj F D z - combLeastSquaresObj F p z) :=
      (continuous_subsetResidualObj hC1.continuous D).sub
        (continuous_combLeastSquaresObj hC1.continuous p)
    have hev : ∀ᶠ z in 𝓝 yBar, 0 < subsetResidualObj F D z - combLeastSquaresObj F p z :=
      hcont.continuousAt.eventually (lt_mem_nhds hpos)
    obtain ⟨rD, hrD_pos, hrD⟩ := Metric.eventually_nhds_iff.mp hev
    refine ⟨rD, hrD_pos, fun z hz ↦ sub_pos.mp (hrD hz)⟩
  choose r_of hr_pos hr_lt using hrad
  let r₁ : ℝ :=
    if hne : diff.Nonempty then diff.inf' hne fun D ↦ if hD : D ∈ diff then r_of D hD else 1
    else 1
  have hr₁_pos : 0 < r₁ := by
    by_cases hne : diff.Nonempty
    · simp only [r₁, hne, ↓reduceDIte, Finset.lt_inf'_iff]
      intro D hD
      simp only [hD, ↓reduceDIte]
      exact hr_pos D hD
    · simp only [r₁, hne, ↓reduceDIte]
      exact zero_lt_one
  refine ⟨r₁, hr₁_pos, fun z hz D hDz ↦ ?_⟩
  have hD_mem := (mem_minimalSubsetFamily_iff F).mp hDz
  by_contra hD_not
  have hD_diff : D ∈ diff := Finset.mem_sdiff.mpr ⟨hD_mem.1, hD_not⟩
  have hne : diff.Nonempty := ⟨D, hD_diff⟩
  have hr₁_le : r₁ ≤ r_of D hD_diff := by
    simp only [r₁, hne, ↓reduceDIte]
    have hinf := Finset.inf'_le (fun E ↦ if hE : E ∈ diff then r_of E hE else 1) hD_diff
    simpa only [hD_diff, ↓reduceDIte] using hinf
  have hzD : z ∈ Metric.ball yBar (r_of D hD_diff) := Metric.ball_subset_ball hr₁_le hz
  have hlt := hr_lt D hD_diff z hzD
  linarith [hD_mem.2]

private lemma exists_radius_norm_gradient_ge_of_finset
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)} (hC1 : ContDiff ℝ 1 F)
    (yBar : EuclideanSpace ℝ (Fin n)) (J₁ : Finset (Finset (Fin r))) (hJ₁_ne : J₁.Nonempty)
    (hJ₁ : ∀ D ∈ J₁, gradient (subsetResidualObj F D) yBar ≠ 0) :
    ∃ η r₂ : ℝ, 0 < η ∧ 0 < r₂ ∧
      ∀ z ∈ Metric.ball yBar r₂, ∀ D ∈ J₁, η ≤ ‖gradient (subsetResidualObj F D) z‖ := by
  classical
  let m₁ : ℝ := J₁.inf' hJ₁_ne fun D ↦ ‖gradient (subsetResidualObj F D) yBar‖
  have hm₁_pos : 0 < m₁ := by
    rw [Finset.lt_inf'_iff]
    intro D hD
    exact norm_pos_iff.mpr (hJ₁ D hD)
  let η : ℝ := m₁ / 2
  have hη_pos : 0 < η := half_pos hm₁_pos
  have hrad : ∀ D ∈ J₁, ∃ rD : ℝ, 0 < rD ∧
      ∀ z ∈ Metric.ball yBar rD, η ≤ ‖gradient (subsetResidualObj F D) z‖ := by
    intro D hD
    have hle : m₁ ≤ ‖gradient (subsetResidualObj F D) yBar‖ := Finset.inf'_le _ hD
    have hlt : η < ‖gradient (subsetResidualObj F D) yBar‖ := by dsimp [η]; linarith
    have hcont : Continuous (fun z ↦ ‖gradient (subsetResidualObj F D) z‖) :=
      (continuous_gradient_subsetResidualObj hC1 D).norm
    have hev : ∀ᶠ z in 𝓝 yBar, η < ‖gradient (subsetResidualObj F D) z‖ :=
      hcont.continuousAt.eventually (lt_mem_nhds hlt)
    obtain ⟨rD, hrD_pos, hrD⟩ := Metric.eventually_nhds_iff.mp hev
    exact ⟨rD, hrD_pos, fun z hz ↦ (hrD hz).le⟩
  choose r_of hr_pos hr_ge using hrad
  let r₂ : ℝ := J₁.inf' hJ₁_ne fun D ↦ if hD : D ∈ J₁ then r_of D hD else 1
  have hr₂_pos : 0 < r₂ := by
    rw [Finset.lt_inf'_iff]
    intro D hD
    simp only [hD, ↓reduceDIte]
    exact hr_pos D hD
  refine ⟨η, r₂, hη_pos, hr₂_pos, fun z hz D hD ↦ ?_⟩
  have hr₂_le : r₂ ≤ r_of D hD := by
    have hinf := Finset.inf'_le (fun E ↦ if hE : E ∈ J₁ then r_of E hE else 1) hD
    simpa only [hD, ↓reduceDIte] using hinf
  exact hr_ge D hD z (Metric.ball_subset_ball hr₂_le hz)

private lemma exists_radius_norm_gradient_le_of_finset
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)} (hC1 : ContDiff ℝ 1 F)
    (yBar : EuclideanSpace ℝ (Fin n)) (J₀ : Finset (Finset (Fin r)))
    (hJ₀ : ∀ D ∈ J₀, gradient (subsetResidualObj F D) yBar = 0)
    {c : ℝ} (hc : 0 < c) :
    ∃ r₃ : ℝ, 0 < r₃ ∧
      ∀ z ∈ Metric.ball yBar r₃, ∀ D ∈ J₀, ‖gradient (subsetResidualObj F D) z‖ ≤ c / 2 := by
  classical
  have hrad : ∀ D ∈ J₀, ∃ rD : ℝ, 0 < rD ∧
      ∀ z ∈ Metric.ball yBar rD, ‖gradient (subsetResidualObj F D) z‖ ≤ c / 2 := by
    intro D hD
    have h0 : ‖gradient (subsetResidualObj F D) yBar‖ < c / 2 := by
      rw [hJ₀ D hD, norm_zero]
      exact half_pos hc
    have hcont : Continuous (fun z ↦ ‖gradient (subsetResidualObj F D) z‖) :=
      (continuous_gradient_subsetResidualObj hC1 D).norm
    have hev : ∀ᶠ z in 𝓝 yBar, ‖gradient (subsetResidualObj F D) z‖ < c / 2 :=
      hcont.continuousAt.eventually (gt_mem_nhds h0)
    obtain ⟨rD, hrD_pos, hrD⟩ := Metric.eventually_nhds_iff.mp hev
    exact ⟨rD, hrD_pos, fun z hz ↦ (hrD hz).le⟩
  choose r_of hr_pos hr_le using hrad
  let r₃ : ℝ :=
    if hne : J₀.Nonempty then J₀.inf' hne fun D ↦ if hD : D ∈ J₀ then r_of D hD else 1 else 1
  have hr₃_pos : 0 < r₃ := by
    by_cases hne : J₀.Nonempty
    · simp only [r₃, hne, ↓reduceDIte, Finset.lt_inf'_iff]
      intro D hD
      simp only [hD, ↓reduceDIte]
      exact hr_pos D hD
    · simp only [r₃, hne, ↓reduceDIte]
      exact zero_lt_one
  refine ⟨r₃, hr₃_pos, fun z hz D hD ↦ ?_⟩
  have hne : J₀.Nonempty := ⟨D, hD⟩
  have hr₃_le : r₃ ≤ r_of D hD := by
    simp only [r₃, hne, ↓reduceDIte]
    have hinf := Finset.inf'_le (fun E ↦ if hE : E ∈ J₀ then r_of E hE else 1) hD
    simpa only [hD, ↓reduceDIte] using hinf
  exact hr_le D hD z (Metric.ball_subset_ball hr₃_le hz)

private lemma mem_J1_succ_of_ball
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)} {p : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {lamMin lamBar μ eps : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {idx : ℕ → Finset (Fin r)}
    {lam : ℕ → ℝ} {accExp : ℕ → ℕ}
    (h : IsLMLOVOSeq F p x₀ lamMin lamBar μ eps x idx lam accExp)
    (hC1 : ContDiff ℝ 1 F)
    {yBar : EuclideanSpace ℝ (Fin n)}
    {J₀ J₁ : Finset (Finset (Fin r))}
    (hJ₀_sub : ∀ D ∈ J₀, D ∈ minimalSubsetFamily F p yBar)
    {r₁ r₂ r₃ ρ η c : ℝ}
    (hr_sub₁ : 2 * ρ ≤ r₁) (hr_sub₂ : 2 * ρ ≤ r₂) (hr_sub₃ : 2 * ρ ≤ r₃)
    (hc : 0 < c)
    (hsub₁ : ∀ z ∈ Metric.ball yBar r₁,
      minimalSubsetFamily F p z ⊆ minimalSubsetFamily F p yBar)
    (hpart : ∀ D ∈ minimalSubsetFamily F p yBar, D ∈ J₀ ∨ D ∈ J₁)
    (hge : ∀ z ∈ Metric.ball yBar r₂, ∀ D ∈ J₁, η ≤ ‖gradient (subsetResidualObj F D) z‖)
    (hle : ∀ z ∈ Metric.ball yBar r₃, ∀ D ∈ J₀, ‖gradient (subsetResidualObj F D) z‖ ≤ c / 2)
    (hdesc : ∀ m : ℕ, η ≤ ‖WithLp.toLp 2 (lovoLMGrad F (idx m) (x m))‖ →
      c * ‖x (m + 1) - x m‖ ≤
        combLeastSquaresObj F p (x m) - combLeastSquaresObj F p (x (m + 1)))
    {s : ℕ} (hs₀ : x s ∈ Metric.ball yBar (2 * ρ))
    (hs₁ : x (s + 1) ∈ Metric.ball yBar (2 * ρ))
    (hidx_s : idx s ∈ J₁) : idx (s + 1) ∈ J₁ := by
  have hxs₁_r₁ : x (s + 1) ∈ Metric.ball yBar r₁ := Metric.ball_subset_ball hr_sub₁ hs₁
  have hmem_succ : idx (s + 1) ∈ minimalSubsetFamily F p yBar :=
    hsub₁ (x (s + 1)) hxs₁_r₁ (h.idx_mem (s + 1))
  rcases hpart (idx (s + 1)) hmem_succ with hD0 | hD1
  · exfalso
    set D := idx (s + 1)
    have hxs_r₂ : x s ∈ Metric.ball yBar r₂ := Metric.ball_subset_ball hr_sub₂ hs₀
    have hgrad_ge : η ≤ ‖WithLp.toLp 2 (lovoLMGrad F (idx s) (x s))‖ := by
      rw [← norm_gradient_subsetResidualObj_eq (hC1.differentiable one_ne_zero (x s)) (idx s)]
      exact hge (x s) hxs_r₂ (idx s) hidx_s
    have hfmin_drop :
        c * ‖x (s + 1) - x s‖ ≤
          combLeastSquaresObj F p (x s) - combLeastSquaresObj F p (x (s + 1)) :=
      hdesc s hgrad_ge
    have hD_pow : D ∈ (Finset.univ : Finset (Fin r)).powersetCard p :=
      ((mem_minimalSubsetFamily_iff F).mp (hJ₀_sub D hD0)).1
    have hD_min_succ :
        combLeastSquaresObj F p (x (s + 1)) = subsetResidualObj F D (x (s + 1)) :=
      ((mem_minimalSubsetFamily_iff F).mp (h.idx_mem (s + 1))).2
    have hD_le_s : combLeastSquaresObj F p (x s) ≤ subsetResidualObj F D (x s) :=
      combLeastSquaresObj_le_subsetResidualObj F h.p_le hD_pow (x s)
    have hfD_drop :
        c * ‖x (s + 1) - x s‖ ≤
          subsetResidualObj F D (x s) - subsetResidualObj F D (x (s + 1)) := by
      linarith
    have hmvt :
        subsetResidualObj F D (x s) - subsetResidualObj F D (x (s + 1)) ≤
          (c / 2) * ‖x (s + 1) - x s‖ :=
      subsetResidualObj_sub_le_of_ball hC1 D
        (fun z hz ↦ hle z (Metric.ball_subset_ball hr_sub₃ hz) D hD0) hs₀ hs₁
    have hstep_ne : x (s + 1) - x s ≠ 0 := by
      rw [h.x_succ_eq s, add_sub_cancel_left]
      have hg_ne : WithLp.toLp 2 (lovoLMGrad F (idx s) (x s)) ≠ 0 :=
        fun h0 ↦ h.grad_ne_zero s (congrArg WithLp.ofLp h0)
      have hγ_pos : 0 < lamBar ^ accExp s * lam s *
          ‖WithLp.toLp 2 (lovoLMGrad F (idx s) (x s))‖ ^ 2 := by
        have hlam := h.lam_pos s
        have hlamBar := h.one_lt_lamBar
        positivity
      exact mt (lovoLMStep_eq_zero_iff F (idx s) (x s) hγ_pos).mp (h.grad_ne_zero s)
    have hstep_pos : 0 < ‖x (s + 1) - x s‖ := norm_pos_iff.mpr hstep_ne
    have hcle : c * ‖x (s + 1) - x s‖ ≤ (c / 2) * ‖x (s + 1) - x s‖ := hfD_drop.trans hmvt
    nlinarith
  · exact hD1

/-- Global convergence of LM-LOVO: along any infinite index subsequence where subset `C` is
selected (`idx k = C`), the subset gradient norm `‖∇ f_C(x_k)‖` converges to `0`. -/
theorem tendsto_norm_gradient_of_isLMLOVOSeq
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)} {p : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {lamMin lamBar μ eps : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {idx : ℕ → Finset (Fin r)}
    {lam : ℕ → ℝ} {accExp : ℕ → ℕ}
    (h : IsLMLOVOSeq F p x₀ lamMin lamBar μ eps x idx lam accExp)
    (hLip : HasLipschitzGradLevelSet F p x₀)
    {C : Finset (Fin r)} (hinf : {k : ℕ | idx k = C}.Infinite) :
    Tendsto (fun k ↦ ‖gradient (subsetResidualObj F C) (x k)‖)
      (atTop ⊓ 𝓟 {k : ℕ | idx k = C}) (𝓝 0) := by
  classical
  by_contra hnot
  rw [Metric.tendsto_nhds] at hnot
  push Not at hnot
  obtain ⟨δ, hδ_pos, hfreq⟩ := hnot
  have hfreq' : ∀ N : ℕ, ∃ k ≥ N, idx k = C ∧ δ ≤ ‖gradient (subsetResidualObj F C) (x k)‖ := by
    intro N
    have hmem : {k : ℕ | N ≤ k} ∈ (atTop : Filter ℕ) := eventually_ge_atTop N
    have hmemS : {k : ℕ | idx k = C} ∈ 𝓟 {k : ℕ | idx k = C} := mem_principal_self _
    have hnot_all : ¬ ∀ k : ℕ, k ∈ {k | N ≤ k} ∩ {k | idx k = C} →
        dist ‖gradient (subsetResidualObj F C) (x k)‖ 0 < δ := by
      intro hall
      exact hfreq (Filter.mem_of_superset (Filter.inter_mem_inf hmem hmemS)
        fun k hk ↦ not_le.mpr (hall k hk))
    push Not at hnot_all
    obtain ⟨k, ⟨hkN, hkC⟩, hkδ⟩ := hnot_all
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hkδ
    exact ⟨k, hkN, hkC, hkδ⟩
  choose next hnext_ge hnext_C hnext_δ using hfreq'
  let kSeq : ℕ → ℕ := Nat.rec (next 0) (fun _ prev ↦ next (prev + 1))
  have hkSeq_strictMono : StrictMono kSeq := strictMono_nat_of_lt_succ fun t ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (kSeq t)) (hnext_ge (kSeq t + 1))
  have hkSeq_C : ∀ t : ℕ, idx (kSeq t) = C := fun t ↦ by
    cases t with
    | zero => exact hnext_C 0
    | succ t => exact hnext_C (kSeq t + 1)
  have hkSeq_δ : ∀ t : ℕ, δ ≤ ‖gradient (subsetResidualObj F C) (x (kSeq t))‖ := fun t ↦ by
    cases t with
    | zero => exact hnext_δ 0
    | succ t => exact hnext_δ (kSeq t + 1)
  have hC1 : ContDiff ℝ 1 F := (hasLipschitzGradLevelSet_iff F p x₀).mp hLip |>.1
  have hbdd : Bornology.IsBounded (Optimization.lovoLevelSet (residualSq F) p x₀) :=
    (hasLipschitzGradLevelSet_iff F p x₀).mp hLip |>.2.1
  have hcomp : IsCompact (Optimization.lovoLevelSet (residualSq F) p x₀) :=
    isCompact_lovoLeastSquaresLevelSet hC1.continuous hbdd
  obtain ⟨yBar, hyBar_mem, φ, hφ_mono, hφ_tend⟩ :=
    hcomp.tendsto_subseq (fun t ↦ h.mem_lovoLevelSet (kSeq t))
  let a : ℕ → ℕ := kSeq ∘ φ
  have ha_mono : StrictMono a := hkSeq_strictMono.comp hφ_mono
  have ha_tend : Tendsto (fun t ↦ x (a t)) atTop (𝓝 yBar) := hφ_tend
  obtain ⟨k_wit, hk_wit⟩ := hinf.nonempty
  have hk_wit_eq : idx k_wit = C := hk_wit
  have hC_mem_pow : C ∈ (Finset.univ : Finset (Fin r)).powersetCard p :=
    ((mem_minimalSubsetFamily_iff F).mp (hk_wit_eq ▸ h.idx_mem k_wit)).1
  have hC_min_yBar : C ∈ minimalSubsetFamily F p yBar := by
    rw [mem_minimalSubsetFamily_iff]
    refine ⟨hC_mem_pow, ?_⟩
    have hcont_fmin : Continuous (combLeastSquaresObj F p) :=
      continuous_combLeastSquaresObj hC1.continuous p
    have hcont_fC : Continuous (subsetResidualObj F C) :=
      continuous_subsetResidualObj hC1.continuous C
    have h1 : Tendsto (fun t ↦ combLeastSquaresObj F p (x (a t))) atTop
        (𝓝 (combLeastSquaresObj F p yBar)) := hcont_fmin.continuousAt.tendsto.comp ha_tend
    have h2 : Tendsto (fun t ↦ subsetResidualObj F C (x (a t))) atTop
        (𝓝 (subsetResidualObj F C yBar)) := hcont_fC.continuousAt.tendsto.comp ha_tend
    have heq_t : (fun t ↦ combLeastSquaresObj F p (x (a t))) =
        fun t ↦ subsetResidualObj F C (x (a t)) := by
      ext t
      have hmt := h.idx_mem (a t)
      have hidx_at : idx (a t) = C := hkSeq_C (φ t)
      rw [hidx_at, mem_minimalSubsetFamily_iff] at hmt
      exact hmt.2
    rw [heq_t] at h1
    exact tendsto_nhds_unique h1 h2
  have hgrad_C_yBar : δ ≤ ‖gradient (subsetResidualObj F C) yBar‖ := by
    have hcont_g : Continuous (fun z ↦ ‖gradient (subsetResidualObj F C) z‖) :=
      (continuous_gradient_subsetResidualObj hC1 C).norm
    exact ge_of_tendsto (hcont_g.continuousAt.tendsto.comp ha_tend)
      (Eventually.of_forall fun t ↦ by simpa [a] using hkSeq_δ (φ t))
  let I := minimalSubsetFamily F p yBar
  let J₀ := I.filter (fun D ↦ gradient (subsetResidualObj F D) yBar = 0)
  let J₁ := I.filter (fun D ↦ gradient (subsetResidualObj F D) yBar ≠ 0)
  have hJ₀_sub : ∀ D ∈ J₀, D ∈ I := fun D hD ↦ (Finset.mem_filter.mp hD).1
  have hpart : ∀ D ∈ I, D ∈ J₀ ∨ D ∈ J₁ := fun D hD ↦ by
    by_cases hg : gradient (subsetResidualObj F D) yBar = 0
    · exact Or.inl (Finset.mem_filter.mpr ⟨hD, hg⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hD, hg⟩)
  have hC_J₁ : C ∈ J₁ := by
    refine Finset.mem_filter.mpr ⟨hC_min_yBar, ?_⟩
    intro h0
    rw [h0, norm_zero] at hgrad_C_yBar
    linarith
  obtain ⟨r₁, hr₁_pos, hsub₁⟩ := exists_radius_minimalSubsetFamily_subset hC1 h.p_le yBar
  obtain ⟨η, r₂, hη_pos, hr₂_pos, hge⟩ := exists_radius_norm_gradient_ge_of_finset hC1 yBar J₁
    ⟨C, hC_J₁⟩ (fun D hD ↦ (Finset.mem_filter.mp hD).2)
  obtain ⟨c, hc_pos, hdesc⟩ := combLeastSquaresObj_sub_succ_ge_mul_norm_step h hLip hη_pos
  obtain ⟨r₃, hr₃_pos, hle⟩ := exists_radius_norm_gradient_le_of_finset hC1 yBar J₀
    (fun D hD ↦ (Finset.mem_filter.mp hD).2) hc_pos
  let ρ : ℝ := min (min r₁ r₂) r₃ / 2
  have hρ_pos : 0 < ρ := by positivity
  have hr_sub₁ : 2 * ρ ≤ r₁ := by
    calc 2 * ρ = min (min r₁ r₂) r₃ := by dsimp [ρ]; ring
      _ ≤ min r₁ r₂ := min_le_left _ _
      _ ≤ r₁ := min_le_left _ _
  have hr_sub₂ : 2 * ρ ≤ r₂ := by
    calc 2 * ρ = min (min r₁ r₂) r₃ := by dsimp [ρ]; ring
      _ ≤ min r₁ r₂ := min_le_left _ _
      _ ≤ r₂ := min_le_right _ _
  have hr_sub₃ : 2 * ρ ≤ r₃ := by
    calc 2 * ρ = min (min r₁ r₂) r₃ := by dsimp [ρ]; ring
      _ ≤ r₃ := min_le_right _ _
  have hev_ball : ∀ᶠ t in atTop, x (a t) ∈ Metric.ball yBar ρ :=
    ha_tend (Metric.ball_mem_nhds yBar hρ_pos)
  obtain ⟨T, hT⟩ := eventually_atTop.mp hev_ball
  by_cases hCaseA :
      ∃ K₀ : ℕ, x K₀ ∈ Metric.ball yBar ρ ∧ idx K₀ ∈ J₁ ∧
        ∀ k : ℕ, K₀ ≤ k → x k ∈ Metric.ball yBar (2 * ρ)
  · obtain ⟨K₀, _, hK₀_J₁, hK₀_ball⟩ := hCaseA
    have hidx_J₁ : ∀ d : ℕ, idx (K₀ + d) ∈ J₁ := by
      intro d
      induction d with
      | zero => exact hK₀_J₁
      | succ d ih =>
        rw [← Nat.add_assoc]
        exact mem_J1_succ_of_ball h hC1 hJ₀_sub hr_sub₁ hr_sub₂ hr_sub₃ hc_pos
          hsub₁ hpart hge hle hdesc (hK₀_ball _ (Nat.le_add_right K₀ d))
          (hK₀_ball _ (Nat.le_add_right K₀ (d + 1))) ih
    have hgrad_ge_tail : ∀ k : ℕ, K₀ ≤ k →
        η ≤ ‖WithLp.toLp 2 (lovoLMGrad F (idx k) (x k))‖ := by
      intro k hk
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
      have hball₂ : x (K₀ + d) ∈ Metric.ball yBar r₂ :=
        Metric.ball_subset_ball hr_sub₂ (hK₀_ball _ hk)
      rw [← norm_gradient_subsetResidualObj_eq (hC1.differentiable one_ne_zero (x (K₀ + d)))
        (idx (K₀ + d))]
      exact hge (x (K₀ + d)) hball₂ (idx (K₀ + d)) (hidx_J₁ d)
    obtain ⟨lamMax, hlamMax_pos, hlamMax⟩ :=
      h.lamAcc_le_max_of_ge_Ici hLip hη_pos hgrad_ge_tail
    obtain ⟨M, _, hM⟩ := exists_jacobian_norm_bound_on_levelSet hLip
    let κ : ℝ := μ / (2 * (M ^ 2 / η ^ 2 + lamMax))
    have hκ_pos : 0 < κ := by
      have hμ := h.mu_pos
      positivity
    refine false_of_exists_drop h.antitone_obj hκ_pos fun m ↦ ?_
    let k := max m K₀
    refine ⟨k, k + 1, le_max_left _ _, Nat.lt_succ_self k, ?_⟩
    have hk_ge : K₀ ≤ k := le_max_right _ _
    set g := WithLp.toLp 2 (lovoLMGrad F (idx k) (x k))
    set lamAcc := lamBar ^ accExp k * lam k
    set γ := lamAcc * ‖g‖ ^ 2
    have hg_ge : η ≤ ‖g‖ := hgrad_ge_tail k hk_ge
    have hg_pos : 0 < ‖g‖ := lt_of_lt_of_le hη_pos hg_ge
    have hlamAcc_pos : 0 < lamAcc := by
      have hlam := h.lam_pos k
      have hlamBar := h.one_lt_lamBar
      positivity
    have hγ_pos : 0 < γ := by positivity
    have hqm := lovoQuadModel_zero_sub_lovoLMStep_ge F (idx k) (x k) hγ_pos (θ := 1) le_rfl
    rw [one_mul] at hqm
    have hJM : ‖subsetJacobianCLM F (idx k) (x k)‖ ^ 2 ≤ M ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hM (x k) (h.mem_lovoLevelSet k) (idx k)) 2
    have hden_le : M ^ 2 + γ ≤ (M ^ 2 / η ^ 2 + lamMax) * ‖g‖ ^ 2 := by
      have hM_le : M ^ 2 ≤ (M ^ 2 / η ^ 2) * ‖g‖ ^ 2 := by
        have h1 : 1 ≤ ‖g‖ ^ 2 / η ^ 2 := (one_le_div (by positivity)).mpr
          (pow_le_pow_left₀ hη_pos.le hg_ge 2)
        calc M ^ 2 = M ^ 2 * 1 := (mul_one _).symm
          _ ≤ M ^ 2 * (‖g‖ ^ 2 / η ^ 2) := mul_le_mul_of_nonneg_left h1 (sq_nonneg M)
          _ = (M ^ 2 / η ^ 2) * ‖g‖ ^ 2 := by ring
      have hacc_le : γ ≤ lamMax * ‖g‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (hlamMax k hk_ge) (sq_nonneg _)
      linarith
    have hJden_le :
        ‖subsetJacobianCLM F (idx k) (x k)‖ ^ 2 + γ ≤ (M ^ 2 / η ^ 2 + lamMax) * ‖g‖ ^ 2 := by
      linarith [hJM, hden_le]
    have hK_pos : 0 < M ^ 2 / η ^ 2 + lamMax := by positivity
    have hqm_κ :
        1 / (2 * (M ^ 2 / η ^ 2 + lamMax)) ≤
          lovoQuadModel F (idx k) (x k) γ 0 -
            lovoQuadModel F (idx k) (x k) γ (lovoLMStep F (idx k) (x k) γ) := by
      have heq : 1 / (2 * (M ^ 2 / η ^ 2 + lamMax)) =
          ‖g‖ ^ 2 / (2 * ((M ^ 2 / η ^ 2 + lamMax) * ‖g‖ ^ 2)) := by
        field_simp [hg_pos.ne', hK_pos.ne']
      rw [heq]
      exact (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by gcongr)).trans hqm
    have hactual := combLeastSquaresObj_sub_add_lovoLMStep_ge F hγ_pos
      (h.grad_ne_zero k) (h.mu_le_ratio k)
    rw [← h.x_succ_eq k] at hactual
    calc κ = μ * (1 / (2 * (M ^ 2 / η ^ 2 + lamMax))) := by dsimp [κ]; ring
      _ ≤ μ * (lovoQuadModel F (idx k) (x k) γ 0 -
          lovoQuadModel F (idx k) (x k) γ (lovoLMStep F (idx k) (x k) γ)) :=
        mul_le_mul_of_nonneg_left hqm_κ h.mu_pos.le
      _ ≤ combLeastSquaresObj F p (x k) - combLeastSquaresObj F p (x (k + 1)) := hactual
  · push Not at hCaseA
    refine false_of_exists_drop h.antitone_obj (mul_pos hc_pos hρ_pos) fun m ↦ ?_
    let t := max T m
    have ht_T : T ≤ t := le_max_left T m
    have hm_le_t : m ≤ t := le_max_right T m
    have hk₁_ge : m ≤ a t := hm_le_t.trans (ha_mono.id_le t)
    let k₁ := a t
    have hk₁_ball : x k₁ ∈ Metric.ball yBar ρ := hT t ht_T
    have hk₁_J₁ : idx k₁ ∈ J₁ := by
      dsimp [k₁, a]
      rw [hkSeq_C (φ t)]
      exact hC_J₁
    obtain ⟨k₂', hk₂'_ge, hk₂'_out⟩ := hCaseA k₁ hk₁_ball hk₁_J₁
    have hex_out : ∃ k : ℕ, k₁ ≤ k ∧ x k ∉ Metric.ball yBar (2 * ρ) := ⟨k₂', hk₂'_ge, hk₂'_out⟩
    let k₂ := Nat.find hex_out
    have hk₂_spec : k₁ ≤ k₂ ∧ x k₂ ∉ Metric.ball yBar (2 * ρ) := Nat.find_spec hex_out
    have hk₁_ball₂ : x k₁ ∈ Metric.ball yBar (2 * ρ) :=
      Metric.ball_subset_ball (by linarith) hk₁_ball
    have hk₁_lt_k₂ : k₁ < k₂ := by
      refine lt_of_le_of_ne hk₂_spec.1 ?_
      intro heq
      rw [← heq] at hk₂_spec
      exact hk₂_spec.2 hk₁_ball₂
    have hball_ico : ∀ j : ℕ, k₁ ≤ j → j < k₂ → x j ∈ Metric.ball yBar (2 * ρ) := by
      intro j hj₁ hj₂
      by_contra hnot_ball
      exact Nat.find_min hex_out hj₂ ⟨hj₁, hnot_ball⟩
    have hidx_ico : ∀ d : ℕ, k₁ + d < k₂ → idx (k₁ + d) ∈ J₁ := by
      intro d hd
      induction d with
      | zero => simpa using hk₁_J₁
      | succ d ih =>
        have hprev_lt : k₁ + d < k₂ := Nat.lt_of_succ_lt hd
        rw [← Nat.add_assoc]
        exact mem_J1_succ_of_ball h hC1 hJ₀_sub hr_sub₁ hr_sub₂ hr_sub₃ hc_pos
          hsub₁ hpart hge hle hdesc (hball_ico _ (Nat.le_add_right k₁ d) hprev_lt)
          (hball_ico _ (Nat.le_add_right k₁ (d + 1)) hd) (ih hprev_lt)
    have hstep_ico : ∀ j ∈ Finset.Ico k₁ k₂,
        c * ‖x (j + 1) - x j‖ ≤
          combLeastSquaresObj F p (x j) - combLeastSquaresObj F p (x (j + 1)) := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj.1
      have hj_J₁ : idx (k₁ + d) ∈ J₁ := hidx_ico d hj.2
      have hj_r₂ : x (k₁ + d) ∈ Metric.ball yBar r₂ :=
        Metric.ball_subset_ball hr_sub₂ (hball_ico _ hj.1 hj.2)
      have hgrad_ge : η ≤ ‖WithLp.toLp 2 (lovoLMGrad F (idx (k₁ + d)) (x (k₁ + d)))‖ := by
        rw [← norm_gradient_subsetResidualObj_eq
          (hC1.differentiable one_ne_zero (x (k₁ + d))) (idx (k₁ + d))]
        exact hge (x (k₁ + d)) hj_r₂ (idx (k₁ + d)) hj_J₁
      exact hdesc (k₁ + d) hgrad_ge
    have hsum_drop :
        c * ∑ j ∈ Finset.Ico k₁ k₂, ‖x (j + 1) - x j‖ ≤
          combLeastSquaresObj F p (x k₁) - combLeastSquaresObj F p (x k₂) := by
      calc c * ∑ j ∈ Finset.Ico k₁ k₂, ‖x (j + 1) - x j‖
          = ∑ j ∈ Finset.Ico k₁ k₂, c * ‖x (j + 1) - x j‖ := Finset.mul_sum _ _ _
        _ ≤ ∑ j ∈ Finset.Ico k₁ k₂,
            (combLeastSquaresObj F p (x j) - combLeastSquaresObj F p (x (j + 1))) :=
          Finset.sum_le_sum hstep_ico
        _ = combLeastSquaresObj F p (x k₁) - combLeastSquaresObj F p (x k₂) := by
          have hsub : ∀ j ∈ Finset.Ico k₁ k₂,
              combLeastSquaresObj F p (x j) - combLeastSquaresObj F p (x (j + 1)) =
                -(combLeastSquaresObj F p (x (j + 1)) - combLeastSquaresObj F p (x j)) :=
            fun j _ ↦ by ring
          rw [Finset.sum_congr rfl hsub, Finset.sum_neg_distrib,
            sum_Ico_sub_succ (fun j ↦ combLeastSquaresObj F p (x j)) hk₁_lt_k₂.le]
          ring
    have htri_sum : ‖x k₂ - x k₁‖ ≤ ∑ j ∈ Finset.Ico k₁ k₂, ‖x (j + 1) - x j‖ := by
      have htele : ∑ j ∈ Finset.Ico k₁ k₂, (x (j + 1) - x j) = x k₂ - x k₁ :=
        sum_Ico_sub_succ x hk₁_lt_k₂.le
      rw [← htele]
      exact norm_sum_le _ _
    have hdist_ge : ρ ≤ ‖x k₂ - x k₁‖ := by
      rw [Metric.mem_ball, dist_eq_norm] at hk₁_ball hk₂_spec
      have h2ρ : 2 * ρ ≤ ‖x k₂ - yBar‖ := not_lt.mp hk₂_spec.2
      have htri : ‖x k₂ - yBar‖ ≤ ‖x k₂ - x k₁‖ + ‖x k₁ - yBar‖ := by
        simpa [sub_eq_add_neg, add_assoc] using norm_add_le (x k₂ - x k₁) (x k₁ - yBar)
      linarith
    refine ⟨k₁, k₂, hk₁_ge, hk₁_lt_k₂, ?_⟩
    calc c * ρ ≤ c * ‖x k₂ - x k₁‖ := mul_le_mul_of_nonneg_left hdist_ge hc_pos.le
      _ ≤ c * ∑ j ∈ Finset.Ico k₁ k₂, ‖x (j + 1) - x j‖ :=
        mul_le_mul_of_nonneg_left htri_sum hc_pos.le
      _ ≤ combLeastSquaresObj F p (x k₁) - combLeastSquaresObj F p (x k₂) := hsum_drop

/-- Equivalent `lovoLMGrad` formulation of global LM-LOVO convergence along an infinitely
repeated active subset `C`. -/
theorem tendsto_norm_lovoLMGrad_of_isLMLOVOSeq
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)} {p : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {lamMin lamBar μ eps : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {idx : ℕ → Finset (Fin r)}
    {lam : ℕ → ℝ} {accExp : ℕ → ℕ}
    (h : IsLMLOVOSeq F p x₀ lamMin lamBar μ eps x idx lam accExp)
    (hLip : HasLipschitzGradLevelSet F p x₀)
    {C : Finset (Fin r)} (hinf : {k : ℕ | idx k = C}.Infinite) :
    Tendsto (fun k ↦ ‖WithLp.toLp 2 (lovoLMGrad F C (x k))‖)
      (atTop ⊓ 𝓟 {k : ℕ | idx k = C}) (𝓝 0) := by
  have hC1 : ContDiff ℝ 1 F := (hasLipschitzGradLevelSet_iff F p x₀).mp hLip |>.1
  have heq : (fun k ↦ ‖WithLp.toLp 2 (lovoLMGrad F C (x k))‖) =
      fun k ↦ ‖gradient (subsetResidualObj F C) (x k)‖ := by
    ext k
    exact (norm_gradient_subsetResidualObj_eq (hC1.differentiable one_ne_zero (x k)) C).symm
  rw [heq]
  exact tendsto_norm_gradient_of_isLMLOVOSeq h hLip hinf

end GlobalConvergence

/-! ### 4. Cluster-Point Criticality, Finite Termination, and Non-Vacuity Witness -/

section CorollariesAndWitness

variable {n r : ℕ}

/-- Every infinite LM-LOVO sequence chooses at least one `p`-element subset `C` infinitely many
times. -/
theorem exists_infinite_active_subset_of_isLMLOVOSeq
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)} {p : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {lamMin lamBar μ eps : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {idx : ℕ → Finset (Fin r)}
    {lam : ℕ → ℝ} {accExp : ℕ → ℕ}
    (h : IsLMLOVOSeq F p x₀ lamMin lamBar μ eps x idx lam accExp) :
    ∃ C ∈ (Finset.univ : Finset (Fin r)).powersetCard p, {k : ℕ | idx k = C}.Infinite := by
  obtain ⟨C, hC_inf_coe⟩ := Finite.exists_infinite_fiber idx
  have hC_inf : {k : ℕ | idx k = C}.Infinite := Set.infinite_coe_iff.mp hC_inf_coe
  obtain ⟨k, hk⟩ := hC_inf.nonempty
  have hk_eq : idx k = C := hk
  have hC_mem : C ∈ (Finset.univ : Finset (Fin r)).powersetCard p :=
    ((mem_minimalSubsetFamily_iff F).mp (hk_eq ▸ h.idx_mem k)).1
  exact ⟨C, hC_mem, hC_inf⟩

private lemma exists_strictMono_mem_of_infinite {S : Set ℕ} (hS : S.Infinite) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ ∀ t : ℕ, a t ∈ S := by
  have hfreq : ∀ N : ℕ, ∃ k ≥ N, k ∈ S := fun N ↦ by
    by_contra hnot
    push Not at hnot
    have hsub : S ⊆ ↑(Finset.range N) := fun k hk ↦ by
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hle
      exact hnot k (not_lt.mp hle) hk
    exact hS ((Finset.finite_toSet _).subset hsub)
  choose next hnext_ge hnext_S using hfreq
  let a : ℕ → ℕ := Nat.rec (next 0) (fun _ prev ↦ next (prev + 1))
  refine ⟨a, strictMono_nat_of_lt_succ fun t ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (a t)) (hnext_ge (a t + 1)), fun t ↦ ?_⟩
  cases t with
  | zero => exact hnext_S 0
  | succ t => exact hnext_S (a t + 1)

/-- Under `HasLipschitzGradLevelSet`, every infinite LM-LOVO sequence admits a cluster point in
the level set `C(x₀)` that is weakly critical for `(F, p)`. -/
theorem exists_cluster_point_isWeaklyCritical_of_isLMLOVOSeq
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)} {p : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {lamMin lamBar μ eps : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {idx : ℕ → Finset (Fin r)}
    {lam : ℕ → ℝ} {accExp : ℕ → ℕ}
    (h : IsLMLOVOSeq F p x₀ lamMin lamBar μ eps x idx lam accExp)
    (hLip : HasLipschitzGradLevelSet F p x₀) :
    ∃ xStar ∈ Optimization.lovoLevelSet (residualSq F) p x₀,
      MapClusterPt xStar atTop x ∧ IsWeaklyCritical F p xStar := by
  obtain ⟨C, hC_pow, hC_inf⟩ := exists_infinite_active_subset_of_isLMLOVOSeq h
  obtain ⟨a, ha_mono, ha_mem⟩ := exists_strictMono_mem_of_infinite hC_inf
  have hC1 : ContDiff ℝ 1 F := (hasLipschitzGradLevelSet_iff F p x₀).mp hLip |>.1
  have hbdd : Bornology.IsBounded (Optimization.lovoLevelSet (residualSq F) p x₀) :=
    (hasLipschitzGradLevelSet_iff F p x₀).mp hLip |>.2.1
  have hcomp : IsCompact (Optimization.lovoLevelSet (residualSq F) p x₀) :=
    isCompact_lovoLeastSquaresLevelSet hC1.continuous hbdd
  obtain ⟨xStar, hxStar_mem, φ, hφ_mono, hφ_tend⟩ :=
    hcomp.tendsto_subseq (fun t ↦ h.mem_lovoLevelSet (a t))
  let b : ℕ → ℕ := a ∘ φ
  have hb_mono : StrictMono b := ha_mono.comp hφ_mono
  have hb_tend : Tendsto (fun t ↦ x (b t)) atTop (𝓝 xStar) := hφ_tend
  have hb_cluster : MapClusterPt xStar atTop x := by
    rw [MapClusterPt, ClusterPt]
    have hle_nhds : map (fun t ↦ x (b t)) atTop ≤ 𝓝 xStar := hb_tend
    have hle_map : map (fun t ↦ x (b t)) atTop ≤ map x atTop := by
      change map x (map b atTop) ≤ map x atTop
      exact map_mono hb_mono.tendsto_atTop
    have hle_inf : map (fun t ↦ x (b t)) atTop ≤ 𝓝 xStar ⊓ map x atTop := le_inf hle_nhds hle_map
    exact neBot_of_le hle_inf
  have hC_min : C ∈ minimalSubsetFamily F p xStar := by
    rw [mem_minimalSubsetFamily_iff]
    refine ⟨hC_pow, ?_⟩
    have h1 : Tendsto (fun t ↦ combLeastSquaresObj F p (x (b t))) atTop
        (𝓝 (combLeastSquaresObj F p xStar)) :=
      (continuous_combLeastSquaresObj hC1.continuous p).continuousAt.tendsto.comp hb_tend
    have h2 : Tendsto (fun t ↦ subsetResidualObj F C (x (b t))) atTop
        (𝓝 (subsetResidualObj F C xStar)) :=
      (continuous_subsetResidualObj hC1.continuous C).continuousAt.tendsto.comp hb_tend
    have heq : (fun t ↦ combLeastSquaresObj F p (x (b t))) =
        fun t ↦ subsetResidualObj F C (x (b t)) := by
      ext t
      have hmt := h.idx_mem (b t)
      have hbt_eq : idx (b t) = C := ha_mem (φ t)
      rw [hbt_eq, mem_minimalSubsetFamily_iff] at hmt
      exact hmt.2
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  have hgrad_zero : gradient (subsetResidualObj F C) xStar = 0 := by
    have hb_filt : Tendsto b atTop (atTop ⊓ 𝓟 {k : ℕ | idx k = C}) :=
      tendsto_inf.mpr ⟨hb_mono.tendsto_atTop, tendsto_principal.mpr
        (Eventually.of_forall fun t ↦ ha_mem (φ t))⟩
    have hlim0 : Tendsto (fun t ↦ ‖gradient (subsetResidualObj F C) (x (b t))‖) atTop (𝓝 0) :=
      (tendsto_norm_gradient_of_isLMLOVOSeq h hLip hC_inf).comp hb_filt
    have hlim_star : Tendsto (fun t ↦ ‖gradient (subsetResidualObj F C) (x (b t))‖) atTop
        (𝓝 ‖gradient (subsetResidualObj F C) xStar‖) :=
      (continuous_gradient_subsetResidualObj hC1 C).norm.continuousAt.tendsto.comp hb_tend
    exact norm_eq_zero.mp (tendsto_nhds_unique hlim_star hlim0)
  exact ⟨xStar, hxStar_mem, hb_cluster,
    (isWeaklyCritical_iff F p xStar).mpr ⟨C, hC_min, hgrad_zero⟩⟩

/-- Under `HasLipschitzGradLevelSet`, no infinite `IsLMLOVOSeq` exists when `0 < eps`. -/
theorem not_infinite_isLMLOVOSeq_of_pos_tol
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)} {p : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {lamMin lamBar μ eps : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {idx : ℕ → Finset (Fin r)}
    {lam : ℕ → ℝ} {accExp : ℕ → ℕ}
    (h : IsLMLOVOSeq F p x₀ lamMin lamBar μ eps x idx lam accExp)
    (hLip : HasLipschitzGradLevelSet F p x₀) (heps : 0 < eps) : False := by
  obtain ⟨C, _, hC_inf⟩ := exists_infinite_active_subset_of_isLMLOVOSeq h
  obtain ⟨a, ha_mono, ha_mem⟩ := exists_strictMono_mem_of_infinite hC_inf
  have ha_filt : Tendsto a atTop (atTop ⊓ 𝓟 {k : ℕ | idx k = C}) :=
    tendsto_inf.mpr ⟨ha_mono.tendsto_atTop, tendsto_principal.mpr (Eventually.of_forall ha_mem)⟩
  have hlim := (tendsto_norm_lovoLMGrad_of_isLMLOVOSeq h hLip hC_inf).comp ha_filt
  obtain ⟨t, ht⟩ := eventually_atTop.mp (hlim (Metric.ball_mem_nhds 0 heps))
  have ht0 := ht t le_rfl
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht0
  dsimp only [Function.comp_def] at ht0
  rw [abs_of_nonneg (norm_nonneg _)] at ht0
  have hge := h.eps_le_norm_grad (a t)
  have ha_eq : idx (a t) = C := ha_mem t
  rw [ha_eq] at hge
  linarith

private lemma canonicalLMLOVOState_shift_one
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)) (p : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (lamMin lam₀ lamBar μ eps : ℝ) (k : ℕ) :
    canonicalLMLOVOState F p x₀ lamMin lam₀ lamBar μ eps (k + 1) =
      canonicalLMLOVOState F p
        (canonicalLMLOVOSeq F p x₀ lamMin lam₀ lamBar μ eps 1)
        lamMin (canonicalLMLOVOLam F p x₀ lamMin lam₀ lamBar μ eps 1) lamBar μ eps k := by
  induction k with
  | zero =>
    rw [canonicalLMLOVOState_zero, canonicalLMLOVOSeq_def, canonicalLMLOVOLam_def]
  | succ k ih =>
    by_cases hstop : canonicalLMLOVOStopped F p x₀ lamMin lam₀ lamBar μ eps (k + 1)
    · have hstop' : canonicalLMLOVOStopped F p
          (canonicalLMLOVOSeq F p x₀ lamMin lam₀ lamBar μ eps 1)
          lamMin (canonicalLMLOVOLam F p x₀ lamMin lam₀ lamBar μ eps 1) lamBar μ eps k := by
        rwa [canonicalLMLOVOStopped_iff, canonicalLMLOVOIdx_def, canonicalLMLOVOSeq_def, ← ih,
          ← canonicalLMLOVOSeq_def, ← canonicalLMLOVOIdx_def, ← canonicalLMLOVOStopped_iff]
      rw [canonicalLMLOVOState_succ_of_stopped hstop,
        canonicalLMLOVOState_succ_of_stopped hstop', ih]
    · have hstop' : ¬ canonicalLMLOVOStopped F p
          (canonicalLMLOVOSeq F p x₀ lamMin lam₀ lamBar μ eps 1)
          lamMin (canonicalLMLOVOLam F p x₀ lamMin lam₀ lamBar μ eps 1) lamBar μ eps k := by
        intro hs
        apply hstop
        rwa [canonicalLMLOVOStopped_iff, canonicalLMLOVOIdx_def, canonicalLMLOVOSeq_def, ih,
          ← canonicalLMLOVOSeq_def, ← canonicalLMLOVOIdx_def, ← canonicalLMLOVOStopped_iff]
      have h1 := canonicalLMLOVOState_succ_of_not_stopped hstop
      have h2 := canonicalLMLOVOState_succ_of_not_stopped hstop'
      dsimp only at h1 h2
      have hseq : canonicalLMLOVOSeq F p x₀ lamMin lam₀ lamBar μ eps (k + 1) =
          canonicalLMLOVOSeq F p
            (canonicalLMLOVOSeq F p x₀ lamMin lam₀ lamBar μ eps 1)
            lamMin (canonicalLMLOVOLam F p x₀ lamMin lam₀ lamBar μ eps 1) lamBar μ eps k := by
        rw [canonicalLMLOVOSeq_def, ih, ← canonicalLMLOVOSeq_def]
      have hlam : canonicalLMLOVOLam F p x₀ lamMin lam₀ lamBar μ eps (k + 1) =
          canonicalLMLOVOLam F p
            (canonicalLMLOVOSeq F p x₀ lamMin lam₀ lamBar μ eps 1)
            lamMin (canonicalLMLOVOLam F p x₀ lamMin lam₀ lamBar μ eps 1) lamBar μ eps k := by
        rw [canonicalLMLOVOLam_def, ih, ← canonicalLMLOVOLam_def]
      have hidx : canonicalLMLOVOIdx F p x₀ lamMin lam₀ lamBar μ eps (k + 1) =
          canonicalLMLOVOIdx F p
            (canonicalLMLOVOSeq F p x₀ lamMin lam₀ lamBar μ eps 1)
            lamMin (canonicalLMLOVOLam F p x₀ lamMin lam₀ lamBar μ eps 1) lamBar μ eps k := by
        rw [canonicalLMLOVOIdx_def, canonicalLMLOVOIdx_def, hseq]
      rw [h1, h2, hseq, hlam, hidx]

private lemma hasLipschitzGradLevelSet_of_mem_lovoLevelSet
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)} {p : ℕ}
    {x₀ x₁ : EuclideanSpace ℝ (Fin n)} (hLip : HasLipschitzGradLevelSet F p x₀)
    (hx₁ : x₁ ∈ Optimization.lovoLevelSet (residualSq F) p x₀) :
    HasLipschitzGradLevelSet F p x₁ := by
  rw [hasLipschitzGradLevelSet_iff] at hLip ⊢
  obtain ⟨hC1, hbdd, U, hU_open, hU_sub, hLipU⟩ := hLip
  have hsub : Optimization.lovoLevelSet (residualSq F) p x₁ ⊆
      Optimization.lovoLevelSet (residualSq F) p x₀ := by
    intro z hz
    rw [Optimization.mem_lovoLevelSet_iff] at hx₁ hz ⊢
    exact hz.trans hx₁
  exact ⟨hC1, hbdd.subset hsub, U, hU_open, hsub.trans hU_sub, hLipU⟩

/-- Finite termination of the canonical LM-LOVO runner under `HasLipschitzGradLevelSet` and
positive gradient tolerance `0 < eps`. -/
theorem exists_canonicalLMLOVOStopped_of_pos_tol
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)} {p : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {lamMin lam₀ lamBar μ eps : ℝ}
    (hLip : HasLipschitzGradLevelSet F p x₀) (hp : p ≤ r)
    (hlamMin : 0 < lamMin) (hlam₀ : 0 < lam₀) (hlamBar : 1 < lamBar)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (heps : 0 < eps) :
    ∃ k : ℕ,
      canonicalLMLOVOStopped F p x₀ lamMin lam₀ lamBar μ eps k ∧
        ‖WithLp.toLp 2 (lovoLMGrad F
          (canonicalLMLOVOIdx F p x₀ lamMin lam₀ lamBar μ eps k)
          (canonicalLMLOVOSeq F p x₀ lamMin lam₀ lamBar μ eps k))‖ < eps := by
  by_contra hnone
  push Not at hnone
  have hnever : ∀ k : ℕ, ¬ canonicalLMLOVOStopped F p x₀ lamMin lam₀ lamBar μ eps k := by
    intro k hk
    exact (not_lt.mpr (hnone k hk)) ((canonicalLMLOVOStopped_iff_norm_lt heps k).mp hk)
  by_cases hle : lamMin ≤ lam₀
  · exact not_infinite_isLMLOVOSeq_of_pos_tol
      (isLMLOVOSeq_canonicalLMLOVOSeq hLip hp hlamMin hle hlamBar hμ0 hμ1 heps.le hnever)
      hLip heps
  · have hinv := canonicalLMLOVOState_mem_lovoLevelSet (eps := eps)
      hLip hp hlamMin hlam₀ hlamBar hμ0 hμ1 1
    set x₁ := canonicalLMLOVOSeq F p x₀ lamMin lam₀ lamBar μ eps 1
    set lam₁ := canonicalLMLOVOLam F p x₀ lamMin lam₀ lamBar μ eps 1
    have hLip₁ : HasLipschitzGradLevelSet F p x₁ :=
      hasLipschitzGradLevelSet_of_mem_lovoLevelSet hLip hinv.1
    have hst1 := canonicalLMLOVOState_succ_of_not_stopped (hnever 0)
    dsimp only at hst1
    have hlam₁_ge : lamMin ≤ lam₁ := by
      dsimp only [lam₁]
      rw [canonicalLMLOVOLam_def, hst1]
      exact le_max_left _ _
    have hnever₁ : ∀ k : ℕ, ¬ canonicalLMLOVOStopped F p x₁ lamMin lam₁ lamBar μ eps k := by
      intro k hk
      apply hnever (k + 1)
      have hsh := canonicalLMLOVOState_shift_one F p x₀ lamMin lam₀ lamBar μ eps k
      rwa [canonicalLMLOVOStopped_iff, canonicalLMLOVOIdx_def, canonicalLMLOVOSeq_def, hsh,
        ← canonicalLMLOVOSeq_def, ← canonicalLMLOVOIdx_def, ← canonicalLMLOVOStopped_iff]
    exact not_infinite_isLMLOVOSeq_of_pos_tol
      (isLMLOVOSeq_canonicalLMLOVOSeq hLip₁ hp hlamMin hlam₁_ge hlamBar hμ0 hμ1 heps.le hnever₁)
      hLip₁ heps

private noncomputable def witnessSeq (k : ℕ) : ℝ :=
  match k with
  | 0 => 1
  | k + 1 => (witnessSeq k) ^ 3 / (1 + (witnessSeq k) ^ 2)

private lemma witnessSeq_pos_le_one (k : ℕ) : 0 < witnessSeq k ∧ witnessSeq k ≤ 1 := by
  induction k with
  | zero => simp [witnessSeq]
  | succ k ih =>
    have h1 : 0 < witnessSeq k := ih.1
    have h2 : witnessSeq k ≤ 1 := ih.2
    have hden : 0 < 1 + (witnessSeq k) ^ 2 := by positivity
    rw [witnessSeq]
    refine ⟨div_pos (pow_pos h1 3) hden, (div_le_one hden).mpr ?_⟩
    have hpow : (witnessSeq k) ^ 3 ≤ 1 := by nlinarith [sq_nonneg (witnessSeq k)]
    nlinarith [sq_nonneg (witnessSeq k)]

private lemma witnessF_hasFDerivAt :
    let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) :=
      fun z ↦ WithLp.toLp 2 ![z 0, 2]
    let A : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ WithLp.toLp 2 ![v 0, 0]
          map_add' := fun u v ↦ by
            ext i; fin_cases i <;> simp
          map_smul' := fun c v ↦ by
            ext i; fin_cases i <;> simp }
    ∀ z : EuclideanSpace ℝ (Fin 1), HasFDerivAt F A z := by
  intro F A z
  have hconst : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin 1) ↦ WithLp.toLp 2 ![0, (2 : ℝ)])
      (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2)) z := hasFDerivAt_const _ _
  have hadd := A.hasFDerivAt.add hconst
  rw [add_zero] at hadd
  have heq : (⇑A + fun _ : EuclideanSpace ℝ (Fin 1) ↦ WithLp.toLp 2 ![0, (2 : ℝ)]) = F := by
    ext w i
    fin_cases i <;> simp [A, F]
  rwa [heq] at hadd

/-- Concrete nonlinear least-squares non-vacuity witness (`n = 1`, `r = 2`, `p = 1`) satisfying
`HasLipschitzGradLevelSet` and admitting an explicit infinite `IsLMLOVOSeq` whose subset-`{0}`
gradient norm converges to `0` and whose limit `0` is weakly critical. -/
theorem exists_nonvacuous_isLMLOVOSeq_converges :
    let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) :=
      fun z ↦ WithLp.toLp 2 ![z 0, 2]
    let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    HasLipschitzGradLevelSet F 1 x₀ ∧
      ∃ (x : ℕ → EuclideanSpace ℝ (Fin 1)) (idx : ℕ → Finset (Fin 2))
        (lam : ℕ → ℝ) (accExp : ℕ → ℕ),
        IsLMLOVOSeq F 1 x₀ 1 2 (1 / 2) 0 x idx lam accExp ∧
          (∀ k, idx k = {0}) ∧
          Tendsto (fun k ↦ ‖gradient (subsetResidualObj F {0}) (x k)‖) atTop (𝓝 0) ∧
          IsWeaklyCritical F 1 (0 : EuclideanSpace ℝ (Fin 1)) := by
  intro F x₀
  have hF_diff : ∀ z, DifferentiableAt ℝ F z := fun z ↦ (witnessF_hasFDerivAt z).differentiableAt
  have hF_C1 : ContDiff ℝ 1 F := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨hF_diff, ?_⟩
    have heq : fderiv ℝ F = fun _ ↦ LinearMap.toContinuousLinearMap
        { toFun := fun v : EuclideanSpace ℝ (Fin 1) ↦ WithLp.toLp 2 ![v 0, 0]
          map_add' := fun u v ↦ by ext i; fin_cases i <;> simp
          map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp } := by
      ext z v i
      rw [(witnessF_hasFDerivAt z).fderiv]
    rw [heq]
    exact continuous_const
  have hsub0 : ∀ z : EuclideanSpace ℝ (Fin 1),
      subsetResidualObj F {0} z = (1 / 2 : ℝ) * (z 0) ^ 2 := fun z ↦ by
    rw [subsetResidualObj_def, Finset.sum_singleton]
    have hF0 : (F z).ofLp 0 = z.ofLp 0 := rfl
    rw [hF0]
  have hsub1 : ∀ z : EuclideanSpace ℝ (Fin 1), subsetResidualObj F {1} z = 2 := fun z ↦ by
    rw [subsetResidualObj_def, Finset.sum_singleton]
    have h1 : F z 1 = 2 := rfl
    rw [h1]
    norm_num
  have hcomb : ∀ z : EuclideanSpace ℝ (Fin 1),
      combLeastSquaresObj F 1 z = min ((1 / 2 : ℝ) * (z 0) ^ 2) 2 := fun z ↦ by
    rw [combLeastSquaresObj_def, Optimization.lovoCombObj_def, Optimization.lovoCombValue_def]
    simp only [show (1 : ℕ) ≤ Fintype.card (Fin 2) by decide, ↓reduceDIte]
    have hpow : (Finset.univ : Finset (Fin 2)).powersetCard 1 = {{0}, {1}} := by decide
    have hinf : ((Finset.univ : Finset (Fin 2)).powersetCard 1).inf'
        (Finset.powersetCard_nonempty.mpr (by decide)) (Optimization.subsetValueSum
          fun i ↦ residualSq F i z) =
        ({{0}, {1}} : Finset (Finset (Fin 2))).inf' (by simp) (Optimization.subsetValueSum
          fun i ↦ residualSq F i z) := by
      congr 1
    rw [hinf, Finset.inf'_insert (H := Finset.singleton_nonempty _), Finset.inf'_singleton]
    simp only [Optimization.subsetValueSum_def, Finset.sum_singleton, residualSq_apply]
    have hF0 : (F z).ofLp 0 = z.ofLp 0 := rfl
    have hF1 : (F z).ofLp 1 = 2 := rfl
    rw [hF0, hF1]
    norm_num
  have hbdd : Bornology.IsBounded (Optimization.lovoLevelSet (residualSq F) 1 x₀) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 1))]
    refine ⟨1, fun z hz ↦ ?_⟩
    rw [Optimization.mem_lovoLevelSet_iff, ← combLeastSquaresObj_def, ← combLeastSquaresObj_def,
      hcomb z, hcomb x₀] at hz
    have hx₀0 : x₀ 0 = 1 := rfl
    rw [hx₀0] at hz
    have hmin_x₀ : min ((1 / 2 : ℝ) * (1 : ℝ) ^ 2) 2 = 1 / 2 := by norm_num
    rw [hmin_x₀] at hz
    have hz_le : (1 / 2 : ℝ) * (z 0) ^ 2 ≤ 1 / 2 := by
      rcases le_total ((1 / 2 : ℝ) * (z 0) ^ 2) 2 with h1 | h1
      · rwa [min_eq_left h1] at hz
      · rw [min_eq_right h1] at hz; linarith
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnorm : ‖z‖ ^ 2 = (z 0) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
    have hsq : ‖z‖ ^ 2 ≤ 1 := by linarith
    nlinarith [norm_nonneg z]
  have hJ00_fn : ∀ z : EuclideanSpace ℝ (Fin 1),
      subsetJacobian F {0} z ⟨0, Finset.mem_singleton_self 0⟩ 0 = 1 := fun z ↦ by
    rw [subsetJacobian_def, PaperLib.Optimization.subsampledMatrix_apply, jacobianMatrix_def,
      LinearMap.toMatrix_apply, EuclideanSpace.basisFun_toBasis, PiLp.basisFun_repr]
    change (fderiv ℝ F z (EuclideanSpace.basisFun (Fin 1) ℝ 0)).ofLp 0 = 1
    rw [(witnessF_hasFDerivAt z).fderiv]
    simp
  have hgrad0 : ∀ z : EuclideanSpace ℝ (Fin 1), gradient (subsetResidualObj F {0}) z = z := by
    intro z
    rw [gradient_subsetResidualObj (hF_diff z) {0}]
    ext i
    obtain rfl : i = 0 := Fin.eq_zero i
    change lovoLMGrad F {0} z 0 = z.ofLp 0
    rw [lovoLMGrad_def, PaperLib.Optimization.lmGrad_apply, Fintype.sum_unique]
    change subsetJacobian F {0} z ⟨0, Finset.mem_singleton_self 0⟩ 0 *
        subsetResidualVec F {0} z ⟨0, Finset.mem_singleton_self 0⟩ = z.ofLp 0
    rw [hJ00_fn z, subsetResidualVec_apply, one_mul]
    rfl
  have hgrad1 : ∀ z : EuclideanSpace ℝ (Fin 1), gradient (subsetResidualObj F {1}) z = 0 := by
    intro z
    have hconst : subsetResidualObj F {1} = fun _ ↦ (2 : ℝ) := funext hsub1
    rw [hconst]
    exact (hasFDerivAt_const (2 : ℝ) z).hasGradientAt.gradient.trans (map_zero _)
  have hLip : HasLipschitzGradLevelSet F 1 x₀ := by
    rw [hasLipschitzGradLevelSet_iff]
    refine ⟨hF_C1, hbdd, Set.univ, isOpen_univ, Set.subset_univ _, fun C hC ↦ ?_⟩
    have hpow : (Finset.univ : Finset (Fin 2)).powersetCard 1 = {{0}, {1}} := by decide
    rw [hpow] at hC
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    refine ⟨1, zero_lt_one, fun y _ z _ ↦ ?_⟩
    rcases hC with rfl | rfl
    · rw [hgrad0 y, hgrad0 z, one_mul]
    · rw [hgrad1 y, hgrad1 z, sub_self, norm_zero, one_mul]
      exact norm_nonneg _
  let x : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ WithLp.toLp 2 ![witnessSeq k]
  let idx : ℕ → Finset (Fin 2) := fun _ ↦ {0}
  let lam : ℕ → ℝ := fun _ ↦ 1
  let accExp : ℕ → ℕ := fun _ ↦ 0
  have hseq : IsLMLOVOSeq F 1 x₀ 1 2 (1 / 2) 0 x idx lam accExp := by
    have hx0 : x 0 = x₀ := by
      ext i; fin_cases i; rfl
    rw [isLMLOVOSeq_iff]
    refine ⟨hx0, zero_lt_one, zero_lt_one, one_lt_two, by norm_num, by norm_num, le_rfl,
      by decide, fun k ↦ ?_⟩
    set u := witnessSeq k
    have hu_pos : 0 < u := (witnessSeq_pos_le_one k).1
    have hu_le : u ≤ 1 := (witnessSeq_pos_le_one k).2
    have hpow1 : ({0} : Finset (Fin 2)) ∈ (Finset.univ : Finset (Fin 2)).powersetCard 1 := by
      decide
    have hcomb_xk : combLeastSquaresObj F 1 (x k) = (1 / 2 : ℝ) * u ^ 2 := by
      rw [hcomb (x k)]
      have hxk0 : (x k) 0 = u := rfl
      rw [hxk0]
      exact min_eq_left (by nlinarith [sq_nonneg u])
    have hmem_k : idx k ∈ minimalSubsetFamily F 1 (x k) := by
      rw [mem_minimalSubsetFamily_iff]
      refine ⟨hpow1, ?_⟩
      dsimp [idx]
      rw [hcomb_xk, hsub0 (x k)]
      rfl
    have hg_eq : WithLp.toLp 2 (lovoLMGrad F {0} (x k)) = x k := by
      rw [← gradient_subsetResidualObj (hF_diff (x k)) {0}, hgrad0 (x k)]
    have hg_coord : lovoLMGrad F {0} (x k) = ![u] := by
      ext i; fin_cases i
      exact congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hg_eq
    have hg_ne : lovoLMGrad F (idx k) (x k) ≠ 0 := by
      intro h0
      have h00 := congrFun h0 0
      dsimp [idx] at h00
      rw [hg_coord] at h00
      simp only [Matrix.cons_val_zero] at h00
      linarith
    have hg_norm : ‖WithLp.toLp 2 (lovoLMGrad F {0} (x k))‖ = u := by
      rw [hg_eq, EuclideanSpace.norm_eq, Fin.sum_univ_one]
      simp only [Real.norm_eq_abs, sq_abs]
      change √((x k).ofLp 0 ^ 2) = u
      exact Real.sqrt_sq hu_pos.le
    have hγ_eq : (2 : ℝ) ^ accExp k * lam k * ‖WithLp.toLp 2 (lovoLMGrad F (idx k) (x k))‖ ^ 2 =
        u ^ 2 := by
      dsimp [accExp, lam, idx]
      rw [hg_norm]
      ring
    have hγ_pos : 0 < u ^ 2 := sq_pos_of_pos hu_pos
    let d_cand : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-u / (1 + u ^ 2)]
    have hJ00 : subsetJacobian F {0} (x k) ⟨0, Finset.mem_singleton_self 0⟩ 0 = 1 := by
      rw [subsetJacobian_def, PaperLib.Optimization.subsampledMatrix_apply, jacobianMatrix_def,
        LinearMap.toMatrix_apply, EuclideanSpace.basisFun_toBasis, PiLp.basisFun_repr]
      change (fderiv ℝ F (x k) (EuclideanSpace.basisFun (Fin 1) ℝ 0)).ofLp 0 = 1
      rw [(witnessF_hasFDerivAt (x k)).fderiv]
      simp
    have hmul_dcand :
        PaperLib.Optimization.lmMatrix (subsetJacobian F {0} (x k)) (u ^ 2) *ᵥ d_cand.ofLp =
          -(lovoLMGrad F {0} (x k)) := by
      ext i
      obtain rfl : i = 0 := Fin.eq_zero i
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one]
      have hM00 :
          PaperLib.Optimization.lmMatrix (subsetJacobian F {0} (x k)) (u ^ 2) 0 0 =
            1 + u ^ 2 := by
        rw [PaperLib.Optimization.lmMatrix_apply]
        simp only [↓reduceIte, Fintype.sum_unique]
        change subsetJacobian F {0} (x k) ⟨0, Finset.mem_singleton_self 0⟩ 0 *
            subsetJacobian F {0} (x k) ⟨0, Finset.mem_singleton_self 0⟩ 0 + u ^ 2 = 1 + u ^ 2
        rw [hJ00]
        ring
      rw [hM00, hg_coord]
      have hd0 : d_cand.ofLp 0 = -u / (1 + u ^ 2) := rfl
      rw [hd0]
      simp only [Pi.neg_apply, Matrix.cons_val_zero]
      have hden : 1 + u ^ 2 ≠ 0 := by positivity
      field_simp [hden]
    have hd_eq : lovoLMStep F {0} (x k) (u ^ 2) = d_cand :=
      (lovoLMStep_eq_of_mulVec hγ_pos hmul_dcand).symm
    have hx_add : x k + lovoLMStep F {0} (x k) (u ^ 2) = x (k + 1) := by
      rw [hd_eq]
      ext i; fin_cases i
      change u + (-u / (1 + u ^ 2)) = witnessSeq (k + 1)
      rw [witnessSeq]
      have hden : 1 + u ^ 2 ≠ 0 := by positivity
      field_simp [hden]
      ring
    have hu_succ_le : witnessSeq (k + 1) ≤ 1 := (witnessSeq_pos_le_one (k + 1)).2
    have hcomb_succ : combLeastSquaresObj F 1 (x (k + 1)) =
        (1 / 2 : ℝ) * (witnessSeq (k + 1)) ^ 2 := by
      rw [hcomb (x (k + 1))]
      have hxk1 : (x (k + 1)) 0 = witnessSeq (k + 1) := rfl
      rw [hxk1]
      exact min_eq_left (by nlinarith [(witnessSeq_pos_le_one (k + 1)).1.le])
    have hratio : 1 / 2 ≤ lovoRatio F 1 {0} (x k) (u ^ 2) := by
      rw [lovoRatio_def, hx_add, hcomb_xk, hcomb_succ, lovoQuadModel_zero, hsub0 (x k),
        lovoQuadModel_eq_half_norm_sq, hd_eq]
      have hxk0 : (x k) 0 = u := rfl
      rw [hxk0]
      have hsub_res : (WithLp.toLp 2 (subsetResidualVec F {0} (x k)) +
          subsetJacobianCLM F {0} (x k) d_cand) =
          WithLp.toLp 2 (fun _ : ({0} : Finset (Fin 2)) ↦ u ^ 3 / (1 + u ^ 2)) := by
        ext ⟨i, hi⟩
        simp only [Finset.mem_singleton] at hi
        subst hi
        change subsetResidualVec F {0} (x k) ⟨0, Finset.mem_singleton_self 0⟩ +
            (subsetJacobianCLM F {0} (x k) d_cand).ofLp ⟨0, Finset.mem_singleton_self 0⟩ =
          u ^ 3 / (1 + u ^ 2)
        rw [subsetResidualVec_apply, subsetJacobianCLM_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_one, hJ00]
        have hFxk0 : (F (x k)).ofLp 0 = u := rfl
        have hd0 : d_cand.ofLp 0 = -u / (1 + u ^ 2) := rfl
        change (F (x k)).ofLp 0 + 1 * d_cand.ofLp 0 = u ^ 3 / (1 + u ^ 2)
        rw [hFxk0, hd0]
        have hden : 1 + u ^ 2 ≠ 0 := by positivity
        field_simp [hden]
        ring
      have hnorm_res :
          ‖WithLp.toLp 2 (subsetResidualVec F {0} (x k)) +
              subsetJacobianCLM F {0} (x k) d_cand‖ ^ 2 =
            (u ^ 3 / (1 + u ^ 2)) ^ 2 := by
        rw [hsub_res, EuclideanSpace.real_norm_sq_eq]
        simp
      have hnorm_dcand : ‖d_cand‖ ^ 2 = (-u / (1 + u ^ 2)) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
        rfl
      rw [hnorm_res, hnorm_dcand, witnessSeq]
      have hden : 1 + u ^ 2 ≠ 0 := by positivity
      have hqm_pos : 0 < (1 / 2 : ℝ) * u ^ 2 -
          ((1 / 2 : ℝ) * (u ^ 3 / (1 + u ^ 2)) ^ 2 + u ^ 2 / 2 * (-u / (1 + u ^ 2)) ^ 2) := by
        have hid : (1 / 2 : ℝ) * u ^ 2 -
            ((1 / 2 : ℝ) * (u ^ 3 / (1 + u ^ 2)) ^ 2 + u ^ 2 / 2 * (-u / (1 + u ^ 2)) ^ 2) =
            u ^ 2 / (2 * (1 + u ^ 2)) := by
          field_simp [hden]; ring
        rw [hid]
        positivity
      rw [le_div_iff₀ hqm_pos]
      have hnum_id : (1 / 2 : ℝ) * u ^ 2 - (1 / 2 : ℝ) * (u ^ 3 / (1 + u ^ 2)) ^ 2 =
          u ^ 2 * (1 + 2 * u ^ 2) / (2 * (1 + u ^ 2) ^ 2) := by
        field_simp [hden]; ring
      have hqm_id : (1 / 2 : ℝ) * u ^ 2 -
          ((1 / 2 : ℝ) * (u ^ 3 / (1 + u ^ 2)) ^ 2 + u ^ 2 / 2 * (-u / (1 + u ^ 2)) ^ 2) =
          u ^ 2 / (2 * (1 + u ^ 2)) := by
        field_simp [hden]; ring
      rw [hnum_id, hqm_id]
      have hdiff_nn : 0 ≤ u ^ 2 * (1 + 2 * u ^ 2) / (2 * (1 + u ^ 2) ^ 2) -
          (1 / 2 : ℝ) * (u ^ 2 / (2 * (1 + u ^ 2))) := by
        have hid : u ^ 2 * (1 + 2 * u ^ 2) / (2 * (1 + u ^ 2) ^ 2) -
            (1 / 2 : ℝ) * (u ^ 2 / (2 * (1 + u ^ 2))) =
            u ^ 2 * (1 + 3 * u ^ 2) / (4 * (1 + u ^ 2) ^ 2) := by
          field_simp [hden]; ring
        rw [hid]
        positivity
      linarith
    refine ⟨hmem_k, hg_ne, by dsimp [idx]; rw [hg_norm]; exact hu_pos.le, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp [idx]; rw [hγ_eq]; exact hratio
    · intro m hm; exact absurd hm (Nat.not_lt_zero m)
    · norm_num [accExp, lam]
    · norm_num [accExp, lam]
    · dsimp [idx]; rw [hγ_eq]; exact hx_add.symm
  have hinf : {k : ℕ | idx k = ({0} : Finset (Fin 2))}.Infinite := by
    have heq : {k : ℕ | idx k = ({0} : Finset (Fin 2))} = Set.univ := by
      ext k; simp [idx]
    rw [heq]
    exact Set.infinite_univ
  have htend : Tendsto (fun k ↦ ‖gradient (subsetResidualObj F {0}) (x k)‖) atTop (𝓝 0) := by
    have hconv := tendsto_norm_gradient_of_isLMLOVOSeq hseq hLip hinf
    have heq : {k : ℕ | idx k = ({0} : Finset (Fin 2))} = Set.univ := by
      ext k; simp [idx]
    simpa [heq] using hconv
  have hcrit : IsWeaklyCritical F 1 (0 : EuclideanSpace ℝ (Fin 1)) := by
    rw [isWeaklyCritical_iff]
    refine ⟨{0}, (mem_minimalSubsetFamily_iff F).mpr ⟨by decide, ?_⟩, ?_⟩
    · rw [hcomb 0, hsub0 0]
      have h00 : (0 : EuclideanSpace ℝ (Fin 1)) 0 = 0 := rfl
      rw [h00]
      norm_num
    · rw [hgrad0 0]
  exact ⟨hLip, x, idx, lam, accExp, hseq, fun _ ↦ rfl, htend, hcrit⟩

end CorollariesAndWitness

end Papers.arxiv_1911_13078

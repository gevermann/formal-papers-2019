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

public import Papers.arxiv_1905_11425.QLearningBounds

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Behavior-Policy Stability Examples in Extreme Feature Dimensions

Analysis of the linear $Q$-learning behavior-policy contraction condition in the two extreme
feature dimensions $d = 1$ (Example 1, Proposition 3.2) and
$d = |\mathcal{S}||\mathcal{A}|$ (Example 2, Proposition 3.3).

## Main declarations

* `Papers.arxiv_1905_11425.oneDimWeakerCondition`,
  `Papers.arxiv_1905_11425.oneDimRewardMean`,
  `Papers.arxiv_1905_11425.oneDimDriftPos`,
  `Papers.arxiv_1905_11425.oneDimDriftNeg`,
  `Papers.arxiv_1905_11425.oneDimWeakerCondition_imp_drift_neg`,
  `Papers.arxiv_1905_11425.qLearningBarF_fin_one_of_nonneg`,
  `Papers.arxiv_1905_11425.qLearningBarF_fin_one_of_nonpos`,
  `Papers.arxiv_1905_11425.oneDimODE_isGloballyAsymptoticallyStableIn_iff`:
  one-dimensional contraction condition, piecewise-linear ODE drifts
  $h^+, h^-$ and mean reward $r_\pi$, and necessary and sufficient conditions for global
  asymptotic stability of the 1D $Q$-learning ODE (Example 1, Proposition 3.2).
* `Papers.arxiv_1905_11425.fullDimension_infeasible_of_gamma_sq_ge_inv_card`:
  infeasibility of strict behavior-policy contraction in the full-dimension case
  $d = |\mathcal{S}||\mathcal{A}|$ whenever $\gamma^2 \ge 1 / |\mathcal{A}|$
  (Example 2, Proposition 3.3).

## Source correspondence

Corresponds to `QLFA_Paper.tex` (`arXiv:1905.11425v7`,
Subsection 3.3 and Appendix B.2–B.3):
* Example 1 & Proposition 3.2:
  `oneDimWeakerCondition`, `oneDimRewardMean`, `oneDimDriftPos`, `oneDimDriftNeg`,
  `oneDimWeakerCondition_imp_drift_neg`, `oneDimODE_isGloballyAsymptoticallyStableIn_iff`.
* Example 2 & Proposition 3.3:
  `fullDimension_infeasible_of_gamma_sq_ge_inv_card`.
-/

public section

open Filter Finset Matrix ODE ProbabilityTheory Set Topology
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_1905_11425

/-! ### 1. Private Helpers for `Finset.sup'` / `Finset.inf'` and 1D ODEs -/

section Helpers

private lemma sup'_mul_of_nonneg {ι : Type*} {t : Finset ι} (ht : t.Nonempty)
    {c : ℝ} (hc : 0 ≤ c) (f : ι → ℝ) :
    t.sup' ht (fun i ↦ f i * c) = t.sup' ht f * c := by
  refine le_antisymm ?_ ?_
  · exact Finset.sup'_le ht _ fun i hi ↦ mul_le_mul_of_nonneg_right (Finset.le_sup' f hi) hc
  · obtain ⟨i₀, hi₀, heq⟩ := Finset.exists_mem_eq_sup' ht f
    rw [heq]
    exact Finset.le_sup' (fun i ↦ f i * c) hi₀

private lemma sup'_mul_of_nonpos {ι : Type*} {t : Finset ι} (ht : t.Nonempty)
    {c : ℝ} (hc : c ≤ 0) (f : ι → ℝ) :
    t.sup' ht (fun i ↦ f i * c) = t.inf' ht f * c := by
  refine le_antisymm ?_ ?_
  · exact Finset.sup'_le ht _ fun i hi ↦ mul_le_mul_of_nonpos_right (Finset.inf'_le f hi) hc
  · obtain ⟨i₀, hi₀, heq⟩ := Finset.exists_mem_eq_inf' ht f
    rw [heq]
    exact Finset.le_sup' (fun i ↦ f i * c) hi₀

private lemma sup'_sq_le_sup'_sq {ι : Type*} {t : Finset ι} (ht : t.Nonempty) (f : ι → ℝ) :
    (t.sup' ht f) ^ 2 ≤ t.sup' ht (fun i ↦ f i ^ 2) := by
  obtain ⟨i₀, hi₀, heq⟩ := Finset.exists_mem_eq_sup' ht f
  rw [heq]
  exact Finset.le_sup' (fun i ↦ f i ^ 2) hi₀

private lemma inf'_sq_le_sup'_sq {ι : Type*} {t : Finset ι} (ht : t.Nonempty) (f : ι → ℝ) :
    (t.inf' ht f) ^ 2 ≤ t.sup' ht (fun i ↦ f i ^ 2) := by
  obtain ⟨i₀, hi₀, heq⟩ := Finset.exists_mem_eq_inf' ht f
  rw [heq]
  exact Finset.le_sup' (fun i ↦ f i ^ 2) hi₀

private lemma sum_qTransition_prod {S A : Type*} [Fintype S] [Fintype A]
    {M : Type*} [AddCommMonoid M] {P : A → Matrix S S ℝ} {π : S → A → ℝ}
    (f : S × A × S → M)
    (hf : ∀ z : S × A × S, ¬(0 < π z.1 z.2.1 ∧ 0 < P z.2.1 z.1 z.2.2) → f z = 0) :
    ∑ x : QTransition S A P π, f x.1 = ∑ s : S, ∑ a : A, ∑ s' : S, f (s, a, s') := by
  classical
  have hsub : (∑ x : QTransition S A P π, f x.1) =
      ∑ z ∈ Finset.univ.filter (fun z : S × A × S ↦ 0 < π z.1 z.2.1 ∧ 0 < P z.2.1 z.1 z.2.2),
        f z := by
    change ∑ x : {z : S × A × S // 0 < π z.1 z.2.1 ∧ 0 < P z.2.1 z.1 z.2.2}, f x.1 = _
    rw [← Finset.sum_subtype _ (fun z ↦ ⟨fun h ↦ (Finset.mem_filter.mp h).2,
      fun h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ z, h⟩⟩) f]
  rw [hsub, Finset.sum_subset (Finset.filter_subset _ _)]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Fintype.sum_prod_type]
  · intro z _ hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    exact hf z hz

private lemma inner_fin_one_eq (u v : EuclideanSpace ℝ (Fin 1)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 := by
  simp [PiLp.inner_apply, mul_comm]

private lemma norm_fin_one_eq (u : EuclideanSpace ℝ (Fin 1)) :
    ‖u‖ = |u 0| := by
  have hsq : ‖u‖ ^ 2 = |u 0| ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_fin_one_eq, sq_abs, sq]
  exact le_antisymm (le_of_pow_le_pow_left₀ two_ne_zero (abs_nonneg _) (le_of_eq hsq))
    (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) (le_of_eq hsq.symm))

private lemma eq_of_apply_zero_eq {u v : EuclideanSpace ℝ (Fin 1)} (h : u 0 = v 0) : u = v := by
  ext i
  fin_cases i
  exact h

private lemma single_zero_apply (y : ℝ) :
    (EuclideanSpace.single 0 y : EuclideanSpace ℝ (Fin 1)) 0 = y := by
  simp [EuclideanSpace.single]

end Helpers

/-! ### 2. Example 1 and Proposition 3.2: One-Dimensional Feature Space ($d = 1$) -/

section OneDimensional

variable {S A : Type*}

/-- **One-dimensional contraction condition (Section 3.3, Example 1)**: when $d = 1$,
$\gamma^2 \mathbb{E}_\mu[\max_{a \in \mathcal{A}} \phi(s, a)^2] <
\mathbb{E}_\mu[\phi(s, a)^2]$. -/
def oneDimWeakerCondition [Fintype S] [Fintype A] [Nonempty A]
    (φ : S → A → EuclideanSpace ℝ (Fin 1)) (γ : ℝ) (π : S → A → ℝ) (μ : S → ℝ) : Prop :=
  γ ^ 2 * ∑ s : S, μ s * Finset.univ.sup' Finset.univ_nonempty (fun a ↦ (φ s a 0) ^ 2) <
    ∑ s : S, μ s * ∑ a : A, π s a * (φ s a 0) ^ 2

/-- Definitional unfolding of `oneDimWeakerCondition`. -/
theorem oneDimWeakerCondition_def [Fintype S] [Fintype A] [Nonempty A]
    (φ : S → A → EuclideanSpace ℝ (Fin 1)) (γ : ℝ) (π : S → A → ℝ) (μ : S → ℝ) :
    oneDimWeakerCondition φ γ π μ =
      (γ ^ 2 * ∑ s : S, μ s * Finset.univ.sup' Finset.univ_nonempty (fun a ↦ (φ s a 0) ^ 2) <
        ∑ s : S, μ s * ∑ a : A, π s a * (φ s a 0) ^ 2) := by
  unfold oneDimWeakerCondition
  rfl

/-- Characterization of `oneDimWeakerCondition`. -/
@[simp]
theorem oneDimWeakerCondition_iff [Fintype S] [Fintype A] [Nonempty A]
    {φ : S → A → EuclideanSpace ℝ (Fin 1)} {γ : ℝ} {π : S → A → ℝ} {μ : S → ℝ} :
    oneDimWeakerCondition φ γ π μ ↔
      γ ^ 2 * ∑ s : S, μ s * Finset.univ.sup' Finset.univ_nonempty (fun a ↦ (φ s a 0) ^ 2) <
        ∑ s : S, μ s * ∑ a : A, π s a * (φ s a 0) ^ 2 := by
  unfold oneDimWeakerCondition
  exact Iff.rfl

/-- Stationary mean reward projection $r_\pi = \mathbb{E}_\mu[\phi(s, a)\mathcal{R}(s, a)]$ in
dimension $d = 1$. -/
def oneDimRewardMean [Fintype S] [Fintype A]
    (φ : S → A → EuclideanSpace ℝ (Fin 1)) (R : S → A → ℝ) (π : S → A → ℝ) (μ : S → ℝ) : ℝ :=
  ∑ s : S, μ s * ∑ a : A, π s a * φ s a 0 * R s a

/-- Definitional unfolding of `oneDimRewardMean`. -/
theorem oneDimRewardMean_def [Fintype S] [Fintype A]
    (φ : S → A → EuclideanSpace ℝ (Fin 1)) (R : S → A → ℝ) (π : S → A → ℝ) (μ : S → ℝ) :
    oneDimRewardMean φ R π μ = ∑ s : S, μ s * ∑ a : A, π s a * φ s a 0 * R s a := by
  unfold oneDimRewardMean
  rfl

/-- Pointwise evaluation of `oneDimRewardMean`. -/
@[simp]
theorem oneDimRewardMean_apply [Fintype S] [Fintype A]
    (φ : S → A → EuclideanSpace ℝ (Fin 1)) (R : S → A → ℝ) (π : S → A → ℝ) (μ : S → ℝ) :
    oneDimRewardMean φ R π μ = ∑ s : S, μ s * ∑ a : A, π s a * φ s a 0 * R s a := by
  unfold oneDimRewardMean
  rfl

/-- Positive half-line drift slope
$h^+ = \mathbb{E}_\mu[\gamma \phi(s, a) \max_{a'} \phi(s', a') - \phi(s, a)^2]$ in dimension
$d = 1$. -/
def oneDimDriftPos [Fintype S] [Fintype A] [Nonempty A]
    (P : A → Matrix S S ℝ) (φ : S → A → EuclideanSpace ℝ (Fin 1)) (γ : ℝ)
    (π : S → A → ℝ) (μ : S → ℝ) : ℝ :=
  ∑ s : S, μ s * ∑ a : A, π s a * ∑ s' : S,
      P a s s' * (γ * φ s a 0 * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ φ s' a' 0)) -
    ∑ s : S, μ s * ∑ a : A, π s a * (φ s a 0) ^ 2

/-- Definitional unfolding of `oneDimDriftPos`. -/
theorem oneDimDriftPos_def [Fintype S] [Fintype A] [Nonempty A]
    (P : A → Matrix S S ℝ) (φ : S → A → EuclideanSpace ℝ (Fin 1)) (γ : ℝ)
    (π : S → A → ℝ) (μ : S → ℝ) :
    oneDimDriftPos P φ γ π μ =
      ∑ s : S, μ s * ∑ a : A, π s a * ∑ s' : S,
          P a s s' * (γ * φ s a 0 * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ φ s' a' 0)) -
        ∑ s : S, μ s * ∑ a : A, π s a * (φ s a 0) ^ 2 := by
  unfold oneDimDriftPos
  rfl

/-- Pointwise evaluation of `oneDimDriftPos`. -/
@[simp]
theorem oneDimDriftPos_apply [Fintype S] [Fintype A] [Nonempty A]
    (P : A → Matrix S S ℝ) (φ : S → A → EuclideanSpace ℝ (Fin 1)) (γ : ℝ)
    (π : S → A → ℝ) (μ : S → ℝ) :
    oneDimDriftPos P φ γ π μ =
      ∑ s : S, μ s * ∑ a : A, π s a * ∑ s' : S,
          P a s s' * (γ * φ s a 0 * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ φ s' a' 0)) -
        ∑ s : S, μ s * ∑ a : A, π s a * (φ s a 0) ^ 2 := by
  unfold oneDimDriftPos
  rfl

/-- Negative half-line drift slope
$h^- = \mathbb{E}_\mu[\gamma \phi(s, a) \min_{a'} \phi(s', a') - \phi(s, a)^2]$ in dimension
$d = 1$. -/
def oneDimDriftNeg [Fintype S] [Fintype A] [Nonempty A]
    (P : A → Matrix S S ℝ) (φ : S → A → EuclideanSpace ℝ (Fin 1)) (γ : ℝ)
    (π : S → A → ℝ) (μ : S → ℝ) : ℝ :=
  ∑ s : S, μ s * ∑ a : A, π s a * ∑ s' : S,
      P a s s' * (γ * φ s a 0 * Finset.univ.inf' Finset.univ_nonempty (fun a' ↦ φ s' a' 0)) -
    ∑ s : S, μ s * ∑ a : A, π s a * (φ s a 0) ^ 2

/-- Definitional unfolding of `oneDimDriftNeg`. -/
theorem oneDimDriftNeg_def [Fintype S] [Fintype A] [Nonempty A]
    (P : A → Matrix S S ℝ) (φ : S → A → EuclideanSpace ℝ (Fin 1)) (γ : ℝ)
    (π : S → A → ℝ) (μ : S → ℝ) :
    oneDimDriftNeg P φ γ π μ =
      ∑ s : S, μ s * ∑ a : A, π s a * ∑ s' : S,
          P a s s' * (γ * φ s a 0 * Finset.univ.inf' Finset.univ_nonempty (fun a' ↦ φ s' a' 0)) -
        ∑ s : S, μ s * ∑ a : A, π s a * (φ s a 0) ^ 2 := by
  unfold oneDimDriftNeg
  rfl

/-- Pointwise evaluation of `oneDimDriftNeg`. -/
@[simp]
theorem oneDimDriftNeg_apply [Fintype S] [Fintype A] [Nonempty A]
    (P : A → Matrix S S ℝ) (φ : S → A → EuclideanSpace ℝ (Fin 1)) (γ : ℝ)
    (π : S → A → ℝ) (μ : S → ℝ) :
    oneDimDriftNeg P φ γ π μ =
      ∑ s : S, μ s * ∑ a : A, π s a * ∑ s' : S,
          P a s s' * (γ * φ s a 0 * Finset.univ.inf' Finset.univ_nonempty (fun a' ↦ φ s' a' 0)) -
        ∑ s : S, μ s * ∑ a : A, π s a * (φ s a 0) ^ 2 := by
  unfold oneDimDriftNeg
  rfl

private lemma oneDim_weighted_cross_lt_of_weaker [Fintype S] [DecidableEq S] [Fintype A]
    [Nonempty A] {P : A → Matrix S S ℝ} {φ : S → A → EuclideanSpace ℝ (Fin 1)}
    {γ : ℝ} {π : S → A → ℝ} {μ : S → ℝ}
    (hMC : IsExploratoryBehaviorPolicy P π μ) (hγ : 0 < γ)
    (hWeak : oneDimWeakerCondition φ γ π μ)
    (ψ : S → ℝ)
    (hψ : ∀ s', ψ s' ^ 2 ≤ Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ (φ s' a' 0) ^ 2)) :
    (∑ s : S, μ s * ∑ a : A, π s a * ∑ s' : S, P a s s' * (γ * φ s a 0 * ψ s')) -
      ∑ s : S, μ s * ∑ a : A, π s a * (φ s a 0) ^ 2 < 0 := by
  obtain ⟨hP, hπ, hChain⟩ := isExploratoryBehaviorPolicy_iff.mp hMC
  have hμ := hChain.2.2.2.1
  have hstat := hChain.2.2.2.2
  rw [isStationaryMeasure_iff] at hstat
  let w : S × A × S → ℝ := fun z ↦ μ z.1 * π z.1 z.2.1 * P z.2.1 z.1 z.2.2
  have hw_nonneg : ∀ z : S × A × S, 0 ≤ w z := fun z ↦
    mul_nonneg (mul_nonneg (hμ.nonneg z.1) ((hπ z.1).nonneg z.2.1)) ((hP z.2.1).nonneg z.1 z.2.2)
  let A2 : ℝ := ∑ s : S, μ s * ∑ a : A, π s a * (φ s a 0) ^ 2
  let B2 : ℝ := ∑ s : S, μ s * Finset.univ.sup' Finset.univ_nonempty (fun a ↦ (φ s a 0) ^ 2)
  let C2 : ℝ := ∑ s' : S, μ s' * ψ s' ^ 2
  have hA2_eq : (∑ s : S, ∑ a : A, ∑ s' : S, w (s, a, s') * (φ s a 0) ^ 2) = A2 := by
    dsimp only [A2]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have h1 : (∑ s' : S, w (s, a, s') * (φ s a 0) ^ 2) =
        (μ s * π s a * (φ s a 0) ^ 2) * ∑ s' : S, P a s s' := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s' _ ↦ by dsimp only [w]; ring
    rw [h1, (hP a).row_sum s]
    ring
  have hC2_eq : (∑ s : S, ∑ a : A, ∑ s' : S, w (s, a, s') * ψ s' ^ 2) = C2 := by
    have hswap : (∑ s : S, ∑ a : A, ∑ s' : S, w (s, a, s') * ψ s' ^ 2) =
        ∑ s' : S, (∑ s : S, μ s * ∑ a : A, π s a * P a s s') * ψ s' ^ 2 := by
      calc (∑ s : S, ∑ a : A, ∑ s' : S, w (s, a, s') * ψ s' ^ 2)
          = ∑ s : S, ∑ s' : S, ∑ a : A, w (s, a, s') * ψ s' ^ 2 :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ s' : S, ∑ s : S, ∑ a : A, w (s, a, s') * ψ s' ^ 2 := Finset.sum_comm
        _ = ∑ s' : S, (∑ s : S, μ s * ∑ a : A, π s a * P a s s') * ψ s' ^ 2 := by
            refine Finset.sum_congr rfl fun s' _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ ↦ by dsimp only [w]; ring
    rw [hswap]
    dsimp only [C2]
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    have hrow : (∑ s : S, μ s * ∑ a : A, π s a * P a s s') = μ s' := by
      simpa [vecMul, dotProduct, stateTransitionMatrix_apply] using congr_fun hstat s'
    rw [hrow]
  have hA2_nonneg : 0 ≤ A2 := Finset.sum_nonneg fun s _ ↦
    mul_nonneg (hμ.nonneg s)
      (Finset.sum_nonneg fun a _ ↦ mul_nonneg ((hπ s).nonneg a) (sq_nonneg _))
  have hC2_nonneg : 0 ≤ C2 := Finset.sum_nonneg fun s' _ ↦ mul_nonneg (hμ.nonneg s') (sq_nonneg _)
  have hC2_le_B2 : C2 ≤ B2 := Finset.sum_le_sum fun s' _ ↦
    mul_le_mul_of_nonneg_left (hψ s') (hμ.nonneg s')
  let f : S × A × S → ℝ := fun u ↦ √(w u) * |φ u.1 u.2.1 0|
  let g : S × A × S → ℝ := fun u ↦ √(w u) * |ψ u.2.2|
  have hf2 : (∑ u : S × A × S, f u ^ 2) = A2 := by
    rw [← hA2_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun s' _ ↦ ?_
    dsimp only [f]
    rw [mul_pow, Real.sq_sqrt (hw_nonneg (s, a, s')), sq_abs]
  have hg2 : (∑ u : S × A × S, g u ^ 2) = C2 := by
    rw [← hC2_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun s' _ ↦ ?_
    dsimp only [g]
    rw [mul_pow, Real.sq_sqrt (hw_nonneg (s, a, s')), sq_abs]
  have hcs : ∑ u : S × A × S, f u * g u ≤ √A2 * √C2 := by
    have hsq_le : (∑ u : S × A × S, f u * g u) ^ 2 ≤ (√A2 * √C2) ^ 2 := by
      calc (∑ u : S × A × S, f u * g u) ^ 2
          ≤ (∑ u : S × A × S, f u ^ 2) * (∑ u : S × A × S, g u ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
        _ = A2 * C2 := by rw [hf2, hg2]
        _ = (√A2 * √C2) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hA2_nonneg, Real.sq_sqrt hC2_nonneg]
    exact le_of_pow_le_pow_left₀ two_ne_zero
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hsq_le
  have hcross_le :
      (∑ s : S, μ s * ∑ a : A, π s a * ∑ s' : S, P a s s' * (γ * φ s a 0 * ψ s')) ≤
        γ * (√A2 * √C2) := by
    have hrew :
        (∑ s : S, μ s * ∑ a : A, π s a * ∑ s' : S, P a s s' * (γ * φ s a 0 * ψ s')) =
          γ * ∑ s : S, ∑ a : A, ∑ s' : S, w (s, a, s') * (φ s a 0 * ψ s') := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦
        Finset.sum_congr rfl fun s' _ ↦ by dsimp only [w]; ring
    rw [hrew]
    refine mul_le_mul_of_nonneg_left ?_ hγ.le
    calc (∑ s : S, ∑ a : A, ∑ s' : S, w (s, a, s') * (φ s a 0 * ψ s'))
        ≤ ∑ s : S, ∑ a : A, ∑ s' : S, w (s, a, s') * (|φ s a 0| * |ψ s'|) := by
          refine Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun a _ ↦
            Finset.sum_le_sum fun s' _ ↦ ?_
          refine mul_le_mul_of_nonneg_left ?_ (hw_nonneg (s, a, s'))
          rw [← abs_mul]
          exact le_abs_self _
      _ = ∑ u : S × A × S, f u * g u := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun s' _ ↦ ?_
          dsimp only [f, g]
          have hsq := Real.mul_self_sqrt (hw_nonneg (s, a, s'))
          calc w (s, a, s') * (|φ s a 0| * |ψ s'|)
              = (√(w (s, a, s')) * √(w (s, a, s'))) * (|φ s a 0| * |ψ s'|) := by rw [hsq]
            _ = (√(w (s, a, s')) * |φ s a 0|) * (√(w (s, a, s')) * |ψ s'|) := by ring
      _ ≤ √A2 * √C2 := hcs
  have hB2_nonneg : 0 ≤ B2 := le_trans hC2_nonneg hC2_le_B2
  have hA2_pos : 0 < A2 := by
    have h0 : 0 ≤ γ ^ 2 * B2 := mul_nonneg (sq_nonneg γ) hB2_nonneg
    have hlt : γ ^ 2 * B2 < A2 := hWeak
    linarith
  have hsqrt_lt : γ * √C2 < √A2 := by
    have hsq_lt : (γ * √C2) ^ 2 < (√A2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hC2_nonneg, Real.sq_sqrt hA2_nonneg]
      calc γ ^ 2 * C2 ≤ γ ^ 2 * B2 := mul_le_mul_of_nonneg_left hC2_le_B2 (sq_nonneg γ)
        _ < A2 := hWeak
    exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) hsq_lt
  have hprod_lt : γ * (√A2 * √C2) < A2 := by
    have h1 : γ * (√A2 * √C2) = √A2 * (γ * √C2) := by ring
    rw [h1]
    calc √A2 * (γ * √C2) < √A2 * √A2 := mul_lt_mul_of_pos_left hsqrt_lt (Real.sqrt_pos.mpr hA2_pos)
      _ = A2 := Real.mul_self_sqrt hA2_nonneg
  dsimp only [A2] at hprod_lt
  linarith

/-- **Proposition 3.2 (first part)**: in dimension $d = 1$, the weaker
contraction condition (`oneDimWeakerCondition`) implies that both half-line drift slopes $h^+$ and
$h^-$ are strictly negative. -/
theorem oneDimWeakerCondition_imp_drift_neg [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    {P : A → Matrix S S ℝ} {φ : S → A → EuclideanSpace ℝ (Fin 1)}
    {γ : ℝ} {π : S → A → ℝ} {μ : S → ℝ}
    (hMC : IsExploratoryBehaviorPolicy P π μ) (hγ : 0 < γ)
    (hWeak : oneDimWeakerCondition φ γ π μ) :
    oneDimDriftPos P φ γ π μ < 0 ∧ oneDimDriftNeg P φ γ π μ < 0 :=
  ⟨oneDim_weighted_cross_lt_of_weaker hMC hγ hWeak _
      (fun s' ↦ sup'_sq_le_sup'_sq Finset.univ_nonempty (fun a' ↦ φ s' a' 0)),
    oneDim_weighted_cross_lt_of_weaker hMC hγ hWeak _
      (fun s' ↦ inf'_sq_le_sup'_sq Finset.univ_nonempty (fun a' ↦ φ s' a' 0))⟩

private lemma qLearningBarF_fin_one_coord [Fintype S] [Fintype A] [Nonempty A]
    {P : A → Matrix S S ℝ} {φ : S → A → EuclideanSpace ℝ (Fin 1)}
    {R : S → A → ℝ} {γ : ℝ} {π : S → A → ℝ} {μ : S → ℝ}
    (hP : ∀ a, IsStochasticMatrix (P a)) (hπ : ∀ s, IsProbDist (π s))
    (θ : EuclideanSpace ℝ (Fin 1)) :
    qLearningBarF (P := P) φ R γ π μ θ 0 =
      ∑ s : S, μ s * ∑ a : A, π s a * ∑ s' : S,
        P a s s' * ((R s a +
          γ * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ φ s' a' 0 * θ 0) -
          φ s a 0 * θ 0) * φ s a 0) := by
  rw [qLearningBarF_apply]
  have hcoord : (∑ x : QTransition S A P π,
      (jointStationaryDist P π μ x • qLearningF (P := P) (π := π) φ R γ x θ)) 0 =
      ∑ x : QTransition S A P π,
        jointStationaryDist P π μ x * qLearningF (P := P) (π := π) φ R γ x θ 0 := by
    simp [PiLp.smul_apply]
  rw [hcoord]
  simp_rw [jointStationaryDist_apply, qLearningF_apply, PiLp.smul_apply, smul_eq_mul,
    inner_fin_one_eq]
  rw [sum_qTransition_prod
    (fun z ↦ μ z.1 * π z.1 z.2.1 * P z.2.1 z.1 z.2.2 *
      ((R z.1 z.2.1 + γ * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ φ z.2.2 a' 0 * θ 0) -
        φ z.1 z.2.1 0 * θ 0) * φ z.1 z.2.1 0)) ?_]
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun s' _ ↦ ?_
    ring
  · intro z hz
    have h0 : π z.1 z.2.1 ≤ 0 ∨ P z.2.1 z.1 z.2.2 ≤ 0 := by
      by_contra! hpos
      exact hz hpos
    rcases h0 with h1 | h2
    · rw [le_antisymm h1 ((hπ z.1).nonneg z.2.1), mul_zero, zero_mul, zero_mul]
    · rw [le_antisymm h2 ((hP z.2.1).nonneg z.1 z.2.2), mul_zero, zero_mul]

/-- Piecewise-linear representation of the 1D $Q$-learning mean field $\bar{F}(\theta)$ on
$\theta \ge 0$: $\bar{F}(\theta) = h^+ \theta + r_\pi$. -/
theorem qLearningBarF_fin_one_of_nonneg [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    {P : A → Matrix S S ℝ} {φ : S → A → EuclideanSpace ℝ (Fin 1)}
    {R : S → A → ℝ} {γ : ℝ} {π : S → A → ℝ} {μ : S → ℝ}
    (hMC : IsExploratoryBehaviorPolicy P π μ)
    {θ : EuclideanSpace ℝ (Fin 1)} (hθ : 0 ≤ θ 0) :
    qLearningBarF (P := P) φ R γ π μ θ 0 =
      oneDimDriftPos P φ γ π μ * θ 0 + oneDimRewardMean φ R π μ := by
  obtain ⟨hP, hπ, _⟩ := isExploratoryBehaviorPolicy_iff.mp hMC
  rw [qLearningBarF_fin_one_coord hP hπ θ]
  simp_rw [sup'_mul_of_nonneg Finset.univ_nonempty hθ]
  have h1 :
      (∑ s : S, μ s * ∑ a : A, π s a * ∑ s' : S,
        P a s s' * ((R s a +
          γ * (Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ φ s' a' 0) * θ 0) -
          φ s a 0 * θ 0) * φ s a 0)) =
      (∑ s : S, μ s * ∑ a : A, π s a * ∑ s' : S, P a s s' * (R s a * φ s a 0)) +
      (∑ s : S, μ s * ∑ a : A, π s a * ∑ s' : S,
          P a s s' * (γ * φ s a 0 * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ φ s' a' 0))) *
        θ 0 -
      (∑ s : S, μ s * ∑ a : A, π s a * ∑ s' : S, P a s s' * (φ s a 0) ^ 2) * θ 0 := by
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦
      Finset.sum_congr rfl fun s' _ ↦ by ring
  have hrew : (∑ s : S, μ s * ∑ a : A, π s a * ∑ s' : S, P a s s' * (R s a * φ s a 0)) =
      oneDimRewardMean φ R π μ := by
    dsimp only [oneDimRewardMean]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_mul, (hP a).row_sum s, one_mul]
    ring
  have hsq : (∑ s : S, μ s * ∑ a : A, π s a * ∑ s' : S, P a s s' * (φ s a 0) ^ 2) =
      ∑ s : S, μ s * ∑ a : A, π s a * (φ s a 0) ^ 2 := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_mul, (hP a).row_sum s, one_mul]
  rw [h1, hrew, hsq, oneDimDriftPos_apply]
  ring

/-- Piecewise-linear representation of the 1D $Q$-learning mean field $\bar{F}(\theta)$ on
$\theta \le 0$: $\bar{F}(\theta) = h^- \theta + r_\pi$. -/
theorem qLearningBarF_fin_one_of_nonpos [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    {P : A → Matrix S S ℝ} {φ : S → A → EuclideanSpace ℝ (Fin 1)}
    {R : S → A → ℝ} {γ : ℝ} {π : S → A → ℝ} {μ : S → ℝ}
    (hMC : IsExploratoryBehaviorPolicy P π μ)
    {θ : EuclideanSpace ℝ (Fin 1)} (hθ : θ 0 ≤ 0) :
    qLearningBarF (P := P) φ R γ π μ θ 0 =
      oneDimDriftNeg P φ γ π μ * θ 0 + oneDimRewardMean φ R π μ := by
  obtain ⟨hP, hπ, _⟩ := isExploratoryBehaviorPolicy_iff.mp hMC
  rw [qLearningBarF_fin_one_coord hP hπ θ]
  simp_rw [sup'_mul_of_nonpos Finset.univ_nonempty hθ]
  have h1 :
      (∑ s : S, μ s * ∑ a : A, π s a * ∑ s' : S,
        P a s s' * ((R s a +
          γ * (Finset.univ.inf' Finset.univ_nonempty (fun a' ↦ φ s' a' 0) * θ 0) -
          φ s a 0 * θ 0) * φ s a 0)) =
      (∑ s : S, μ s * ∑ a : A, π s a * ∑ s' : S, P a s s' * (R s a * φ s a 0)) +
      (∑ s : S, μ s * ∑ a : A, π s a * ∑ s' : S,
          P a s s' * (γ * φ s a 0 * Finset.univ.inf' Finset.univ_nonempty (fun a' ↦ φ s' a' 0))) *
        θ 0 -
      (∑ s : S, μ s * ∑ a : A, π s a * ∑ s' : S, P a s s' * (φ s a 0) ^ 2) * θ 0 := by
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦
      Finset.sum_congr rfl fun s' _ ↦ by ring
  have hrew : (∑ s : S, μ s * ∑ a : A, π s a * ∑ s' : S, P a s s' * (R s a * φ s a 0)) =
      oneDimRewardMean φ R π μ := by
    dsimp only [oneDimRewardMean]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_mul, (hP a).row_sum s, one_mul]
    ring
  have hsq : (∑ s : S, μ s * ∑ a : A, π s a * ∑ s' : S, P a s s' * (φ s a 0) ^ 2) =
      ∑ s : S, μ s * ∑ a : A, π s a * (φ s a 0) ^ 2 := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_mul, (hP a).row_sum s, one_mul]
  rw [h1, hrew, hsq, oneDimDriftNeg_apply]
  ring

private lemma isGlobalForwardODESol_fin_one_of_scalar
    {Fbar : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    {x : ℝ → ℝ} (hx : ∀ t ≥ (0 : ℝ), HasDerivAt x (Fbar (EuclideanSpace.single 0 (x t)) 0) t) :
    IsGlobalForwardODESol Fbar univ (EuclideanSpace.single 0 (x 0))
      (fun t ↦ EuclideanSpace.single 0 (x t)) := by
  refine ⟨rfl, fun _ _ ↦ mem_univ _, fun t ht ↦ ?_⟩
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single 0 (1 : ℝ))
  have hL : ∀ r : ℝ, L r = EuclideanSpace.single 0 r := fun r ↦ by
    ext i
    fin_cases i
    simp [L]
  have hcomp : HasDerivAt (fun u ↦ L (x u)) (L (Fbar (EuclideanSpace.single 0 (x t)) 0)) t :=
    L.hasFDerivAt.comp_hasDerivAt t (hx t ht)
  have hfun : (fun u ↦ L (x u)) = fun u ↦ EuclideanSpace.single 0 (x u) :=
    funext fun u ↦ hL (x u)
  have hval : L (Fbar (EuclideanSpace.single 0 (x t)) 0) =
      Fbar (EuclideanSpace.single 0 (x t)) := by
    rw [hL]
    exact eq_of_apply_zero_eq (by simp)
  rw [hfun, hval] at hcomp
  exact hcomp.hasDerivWithinAt

private lemma not_tendsto_of_ge_const {θ : ℝ → EuclideanSpace ℝ (Fin 1)}
    {θStar : EuclideanSpace ℝ (Fin 1)} {c : ℝ}
    (hc : θStar 0 < c) (hge : ∀ t ≥ (0 : ℝ), c ≤ θ t 0) :
    ¬ Tendsto θ atTop (𝓝 θStar) := by
  intro hlim
  have heval : Continuous (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)
  have h0 : Tendsto (fun t ↦ θ t 0) atTop (𝓝 (θStar 0)) := (heval.tendsto θStar).comp hlim
  have hlt : θStar 0 < (θStar 0 + c) / 2 := by linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h0.eventually (Iio_mem_nhds hlt))
  have h1 := hN (max N 0) (le_max_left _ _)
  have h2 := hge (max N 0) (le_max_right _ _)
  linarith

private lemma not_tendsto_of_le_const {θ : ℝ → EuclideanSpace ℝ (Fin 1)}
    {θStar : EuclideanSpace ℝ (Fin 1)} {c : ℝ}
    (hc : c < θStar 0) (hle : ∀ t ≥ (0 : ℝ), θ t 0 ≤ c) :
    ¬ Tendsto θ atTop (𝓝 θStar) := by
  intro hlim
  have heval : Continuous (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)
  have h0 : Tendsto (fun t ↦ θ t 0) atTop (𝓝 (θStar 0)) := (heval.tendsto θStar).comp hlim
  have hgt : (c + θStar 0) / 2 < θStar 0 := by linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h0.eventually (Ioi_mem_nhds hgt))
  have h1 := hN (max N 0) (le_max_left _ _)
  have h2 := hle (max N 0) (le_max_right _ _)
  linarith

private lemma isGloballyAsymptoticallyStableIn_fin_one_of_quad_drift
    {Fbar : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    {θStar : EuclideanSpace ℝ (Fin 1)}
    (heq : Fbar θStar = 0)
    (hnonpos : ∀ θ : EuclideanSpace ℝ (Fin 1), (θ 0 - θStar 0) * Fbar θ 0 ≤ 0)
    (hcoerc : ∀ R : ℝ, 0 ≤ R → ∃ c > 0, ∀ θ : EuclideanSpace ℝ (Fin 1),
      |θ 0 - θStar 0| ≤ R → (θ 0 - θStar 0) * Fbar θ 0 ≤ -c * (θ 0 - θStar 0) ^ 2) :
    IsGloballyAsymptoticallyStableIn Fbar univ θStar := by
  refine ⟨mem_univ θStar, ⟨heq, fun ε hε ↦ ⟨ε, hε, fun T hT θ hθ hinit t ht ↦ ?_⟩⟩, ?_⟩
  · have hmono : AntitoneOn (fun u ↦ (θ u 0 - θStar 0) ^ 2) (Icc 0 T) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos
        (f' := fun u ↦ 2 * ((θ u 0 - θStar 0) * Fbar (θ u) 0)) (convex_Icc 0 T)
        (fun u hu ↦
          (((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).continuousAt.comp_continuousWithinAt
            (hθ.continuousOn u hu)).sub continuousWithinAt_const).pow 2)
        (fun u hu ↦ ?_) (fun u hu ↦ ?_)
      · have hdu :
            HasDerivWithinAt (fun s ↦ θ s 0 - θStar 0) (Fbar (θ u) 0) (interior (Icc 0 T)) u :=
          (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
            (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).toContinuousLinearMap
              ).hasFDerivAt.comp_hasDerivWithinAt u
                ((hθ.hasDerivWithinAt (interior_subset hu)).mono interior_subset)).sub_const
                  (θStar 0)
        convert hdu.pow 2 using 1
        ring
      · exact mul_nonpos_of_nonneg_of_nonpos zero_le_two (hnonpos (θ u))
    have hsq_le : (θ t 0 - θStar 0) ^ 2 ≤ (θ 0 0 - θStar 0) ^ 2 :=
      hmono ⟨le_rfl, hT⟩ ht ht.1
    rw [norm_fin_one_eq, PiLp.sub_apply] at hinit ⊢
    have hlt : |θ t 0 - θStar 0| ^ 2 < ε ^ 2 := by
      rw [sq_abs]
      calc (θ t 0 - θStar 0) ^ 2 ≤ (θ 0 0 - θStar 0) ^ 2 := hsq_le
        _ = |θ 0 0 - θStar 0| ^ 2 := (sq_abs _).symm
        _ < ε ^ 2 := pow_lt_pow_left₀ hinit (abs_nonneg _) two_ne_zero
    nlinarith [abs_nonneg (θ t 0 - θStar 0)]
  · intro θ hθ _
    let g : ℝ → ℝ := fun u ↦ (θ u 0 - θStar 0) ^ 2
    have hg_cont : ContinuousOn g (Ici 0) :=
      (((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).continuousOn.comp hθ.continuousOn
        (fun _ _ ↦ mem_univ _)).sub continuousOn_const).pow 2
    have hg_deriv : ∀ u ∈ Ici (0 : ℝ),
        HasDerivWithinAt g (2 * ((θ u 0 - θStar 0) * Fbar (θ u) 0)) (Ici 0) u := by
      intro u hu
      have hdu : HasDerivWithinAt (fun s ↦ θ s 0 - θStar 0) (Fbar (θ u) 0) (Ici 0) u :=
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).toContinuousLinearMap
            ).hasFDerivAt.comp_hasDerivWithinAt u (hθ.hasDerivWithinAt hu)).sub_const (θStar 0)
      convert hdu.pow 2 using 1
      ring
    have hmono0 : AntitoneOn g (Ici 0) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hg_cont
        (fun u hu ↦ (hg_deriv u (interior_subset hu)).mono interior_subset)
        (fun u hu ↦ mul_nonpos_of_nonneg_of_nonpos zero_le_two (hnonpos (θ u)))
    have hstay : ∀ u ≥ (0 : ℝ), |θ u 0 - θStar 0| ≤ |θ 0 0 - θStar 0| := by
      intro u hu
      have hsq : |θ u 0 - θStar 0| ^ 2 ≤ |θ 0 0 - θStar 0| ^ 2 := by
        rw [sq_abs, sq_abs]
        exact hmono0 le_rfl hu hu
      exact le_of_pow_le_pow_left₀ two_ne_zero (abs_nonneg _) hsq
    obtain ⟨c, hc_pos, hc_bound⟩ := hcoerc |θ 0 0 - θStar 0| (abs_nonneg _)
    have hgron : ∀ u ≥ (0 : ℝ), g u ≤ g 0 * Real.exp (-(2 * c) * u) := by
      intro u hu
      have h := le_mul_exp_of_hasDerivWithinAt_le_neg_mul (lam := 2 * c) hg_cont
        (fun s hs ↦ (hg_deriv s hs).mono (Set.Ici_subset_Ici.mpr hs)) (fun s hs ↦ ?_) hu
      · simpa only [sub_zero] using h
      · have hb := hc_bound (θ s) (hstay s hs)
        dsimp only [g]
        linarith
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun u : ℝ ↦ |θ 0 0 - θStar 0| * Real.exp (-c * u)) atTop (𝓝 0) := by
      have hneg : Tendsto (fun u : ℝ ↦ -c * u) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc_pos) tendsto_id
      simpa only [Function.comp_def, mul_zero] using
        (Real.tendsto_exp_atBot.comp hneg).const_mul |θ 0 0 - θStar 0|
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    rw [Real.norm_of_nonneg (norm_nonneg _), norm_fin_one_eq, PiLp.sub_apply]
    have hsq : |θ u 0 - θStar 0| ^ 2 ≤ (|θ 0 0 - θStar 0| * Real.exp (-c * u)) ^ 2 := by
      rw [sq_abs, mul_pow, sq_abs, ← Real.exp_nat_mul]
      have hr : (2 : ℕ) * (-c * u) = -(2 * c) * u := by push_cast; ring
      rw [hr]
      exact hgron u hu
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

/-- **Proposition 3.2**: in dimension $d = 1$, under Assumption 3.1 and
$\gamma > 0$, the $Q$-learning mean-field ODE $\dot{\theta}(t) = \bar{F}(\theta(t))$ admits a
globally asymptotically stable equilibrium $\theta^* \in \mathbb{R}$ if and only if
* $r_\pi = 0$ and $h^+ < 0, h^- < 0$; or
* $r_\pi > 0$ and $h^+ < 0, h^- \le 0$; or
* $r_\pi < 0$ and $h^+ \le 0, h^- < 0$. -/
theorem oneDimODE_isGloballyAsymptoticallyStableIn_iff
    [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    {P : A → Matrix S S ℝ} {φ : S → A → EuclideanSpace ℝ (Fin 1)}
    {R : S → A → ℝ} {γ : ℝ} {π : S → A → ℝ} {μ : S → ℝ}
    (hMC : IsExploratoryBehaviorPolicy P π μ) :
    (∃ θStar : EuclideanSpace ℝ (Fin 1),
        IsGloballyAsymptoticallyStableIn (qLearningBarF (P := P) φ R γ π μ) univ θStar) ↔
      (oneDimRewardMean φ R π μ = 0 ∧
        oneDimDriftPos P φ γ π μ < 0 ∧ oneDimDriftNeg P φ γ π μ < 0) ∨
      (0 < oneDimRewardMean φ R π μ ∧
        oneDimDriftPos P φ γ π μ < 0 ∧ oneDimDriftNeg P φ γ π μ ≤ 0) ∨
      (oneDimRewardMean φ R π μ < 0 ∧
        oneDimDriftPos P φ γ π μ ≤ 0 ∧ oneDimDriftNeg P φ γ π μ < 0) := by
  set Fbar := qLearningBarF (P := P) φ R γ π μ
  set r := oneDimRewardMean φ R π μ with hr_def
  set hp := oneDimDriftPos P φ γ π μ with hp_def
  set hm := oneDimDriftNeg P φ γ π μ with hm_def
  constructor
  · rintro ⟨θStar, hGAS⟩
    have heq0 : Fbar θStar 0 = 0 := by rw [hGAS.2.1.1]; simp
    set xs := θStar 0
    have hhp_le : hp ≤ 0 := by
      by_contra! hhp_pos
      let x0 : ℝ := max 1 (max (xs + 1) (-r / hp + 1))
      have hx0_pos : 0 < x0 := by positivity
      have hx0_gt_xs : xs < x0 := lt_of_lt_of_le (by linarith)
        ((le_max_left _ _).trans (le_max_right _ _))
      have hx0_gt_root : -r / hp < x0 := lt_of_lt_of_le (by linarith)
        ((le_max_right _ _).trans (le_max_right _ _))
      have hamp_pos : 0 < x0 + r / hp := by
        have h1 : -r / hp = -(r / hp) := neg_div hp r
        linarith
      let x : ℝ → ℝ := fun t ↦ -r / hp + (x0 + r / hp) * Real.exp (hp * t)
      have hx_ge : ∀ t ≥ (0 : ℝ), x0 ≤ x t := by
        intro t ht
        have hexp : 1 ≤ Real.exp (hp * t) := Real.one_le_exp (mul_nonneg hhp_pos.le ht)
        have h1 : x0 = -r / hp + (x0 + r / hp) * 1 := by ring
        dsimp only [x]
        nlinarith
      have hderiv : ∀ t ≥ (0 : ℝ), HasDerivAt x (Fbar (EuclideanSpace.single 0 (x t)) 0) t := by
        intro t ht
        have hxt_nonneg : 0 ≤ (EuclideanSpace.single 0 (x t) : EuclideanSpace ℝ (Fin 1)) 0 := by
          rw [single_zero_apply]
          linarith [hx_ge t ht, hx0_pos]
        rw [qLearningBarF_fin_one_of_nonneg hMC hxt_nonneg, single_zero_apply, ← hp_def, ← hr_def]
        have hd : HasDerivAt x ((x0 + r / hp) * (Real.exp (hp * t) * hp)) t := by
          have hmul : HasDerivAt (fun u ↦ hp * u) hp t := by
            simpa using (hasDerivAt_id t).const_mul hp
          exact ((Real.hasDerivAt_exp (hp * t)).comp t hmul).const_mul (x0 + r / hp) |>.const_add
            (-r / hp)
        convert hd using 1
        dsimp only [x]
        field_simp [hhp_pos.ne']
        ring
      have hsol : IsGlobalForwardODESol Fbar univ (EuclideanSpace.single 0 (x 0))
          (fun t ↦ EuclideanSpace.single 0 (x t)) := isGlobalForwardODESol_fin_one_of_scalar hderiv
      exact not_tendsto_of_ge_const hx0_gt_xs
        (fun t ht ↦ by rw [single_zero_apply]; exact hx_ge t ht)
        (hGAS.2.2 (fun t ↦ EuclideanSpace.single 0 (x t)) hsol (mem_univ _))
    have hhm_le : hm ≤ 0 := by
      by_contra! hhm_pos
      let x0 : ℝ := min (-1) (min (xs - 1) (-r / hm - 1))
      have hx0_lt_xs : x0 < xs := lt_of_le_of_lt
        ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
      have hx0_lt_root : x0 < -r / hm := lt_of_le_of_lt
        ((min_le_right _ _).trans (min_le_right _ _)) (by linarith)
      have hamp_neg : x0 + r / hm < 0 := by
        have h1 : -r / hm = -(r / hm) := neg_div hm r
        linarith
      let x : ℝ → ℝ := fun t ↦ -r / hm + (x0 + r / hm) * Real.exp (hm * t)
      have hx_le : ∀ t ≥ (0 : ℝ), x t ≤ x0 := by
        intro t ht
        have hexp : 1 ≤ Real.exp (hm * t) := Real.one_le_exp (mul_nonneg hhm_pos.le ht)
        have h1 : x0 = -r / hm + (x0 + r / hm) * 1 := by ring
        dsimp only [x]
        nlinarith
      have hderiv : ∀ t ≥ (0 : ℝ), HasDerivAt x (Fbar (EuclideanSpace.single 0 (x t)) 0) t := by
        intro t ht
        have hxt_nonpos : (EuclideanSpace.single 0 (x t) : EuclideanSpace ℝ (Fin 1)) 0 ≤ 0 := by
          rw [single_zero_apply]
          have h1 : x0 ≤ -1 := min_le_left _ _
          linarith [hx_le t ht]
        rw [qLearningBarF_fin_one_of_nonpos hMC hxt_nonpos, single_zero_apply, ← hm_def, ← hr_def]
        have hd : HasDerivAt x ((x0 + r / hm) * (Real.exp (hm * t) * hm)) t := by
          have hmul : HasDerivAt (fun u ↦ hm * u) hm t := by
            simpa using (hasDerivAt_id t).const_mul hm
          exact ((Real.hasDerivAt_exp (hm * t)).comp t hmul).const_mul (x0 + r / hm) |>.const_add
            (-r / hm)
        convert hd using 1
        dsimp only [x]
        field_simp [hhm_pos.ne']
        ring
      have hsol : IsGlobalForwardODESol Fbar univ (EuclideanSpace.single 0 (x 0))
          (fun t ↦ EuclideanSpace.single 0 (x t)) := isGlobalForwardODESol_fin_one_of_scalar hderiv
      exact not_tendsto_of_le_const hx0_lt_xs
        (fun t ht ↦ by rw [single_zero_apply]; exact hx_le t ht)
        (hGAS.2.2 (fun t ↦ EuclideanSpace.single 0 (x t)) hsol (mem_univ _))
    have hhp_lt_of_nonneg : 0 ≤ r → hp < 0 := by
      intro hr
      refine lt_of_le_of_ne hhp_le fun hhp0 ↦ ?_
      let x0 : ℝ := max 1 (xs + 1)
      let x : ℝ → ℝ := fun t ↦ x0 + r * t
      have hx_ge : ∀ t ≥ (0 : ℝ), x0 ≤ x t := fun t ht ↦ by
        dsimp only [x]
        nlinarith
      have hderiv : ∀ t ≥ (0 : ℝ), HasDerivAt x (Fbar (EuclideanSpace.single 0 (x t)) 0) t := by
        intro t ht
        have hxt_nonneg : 0 ≤ (EuclideanSpace.single 0 (x t) : EuclideanSpace ℝ (Fin 1)) 0 := by
          rw [single_zero_apply]
          have h1 : 1 ≤ x0 := le_max_left _ _
          linarith [hx_ge t ht]
        rw [qLearningBarF_fin_one_of_nonneg hMC hxt_nonneg, single_zero_apply, ← hp_def, ← hr_def,
          hhp0, zero_mul, zero_add]
        simpa [x] using ((hasDerivAt_id t).const_mul r).const_add x0
      have hsol : IsGlobalForwardODESol Fbar univ (EuclideanSpace.single 0 (x 0))
          (fun t ↦ EuclideanSpace.single 0 (x t)) := isGlobalForwardODESol_fin_one_of_scalar hderiv
      exact not_tendsto_of_ge_const (lt_of_lt_of_le (by linarith) (le_max_right 1 (xs + 1)))
        (fun t ht ↦ by rw [single_zero_apply]; exact hx_ge t ht)
        (hGAS.2.2 (fun t ↦ EuclideanSpace.single 0 (x t)) hsol (mem_univ _))
    have hhm_lt_of_nonpos : r ≤ 0 → hm < 0 := by
      intro hr
      refine lt_of_le_of_ne hhm_le fun hhm0 ↦ ?_
      let x0 : ℝ := min (-1) (xs - 1)
      let x : ℝ → ℝ := fun t ↦ x0 + r * t
      have hx_le : ∀ t ≥ (0 : ℝ), x t ≤ x0 := fun t ht ↦ by
        dsimp only [x]
        nlinarith
      have hderiv : ∀ t ≥ (0 : ℝ), HasDerivAt x (Fbar (EuclideanSpace.single 0 (x t)) 0) t := by
        intro t ht
        have hxt_nonpos : (EuclideanSpace.single 0 (x t) : EuclideanSpace ℝ (Fin 1)) 0 ≤ 0 := by
          rw [single_zero_apply]
          have h1 : x0 ≤ -1 := min_le_left _ _
          linarith [hx_le t ht]
        rw [qLearningBarF_fin_one_of_nonpos hMC hxt_nonpos, single_zero_apply, ← hm_def, ← hr_def,
          hhm0, zero_mul, zero_add]
        simpa [x] using ((hasDerivAt_id t).const_mul r).const_add x0
      have hsol : IsGlobalForwardODESol Fbar univ (EuclideanSpace.single 0 (x 0))
          (fun t ↦ EuclideanSpace.single 0 (x t)) := isGlobalForwardODESol_fin_one_of_scalar hderiv
      exact not_tendsto_of_le_const (lt_of_le_of_lt (min_le_right (-1) (xs - 1)) (by linarith))
        (fun t ht ↦ by rw [single_zero_apply]; exact hx_le t ht)
        (hGAS.2.2 (fun t ↦ EuclideanSpace.single 0 (x t)) hsol (mem_univ _))
    rcases lt_trichotomy r 0 with hr_neg | hr_zero | hr_pos
    · exact Or.inr (Or.inr ⟨hr_neg, hhp_le, hhm_lt_of_nonpos hr_neg.le⟩)
    · exact Or.inl
        ⟨hr_zero, hhp_lt_of_nonneg (ge_of_eq hr_zero), hhm_lt_of_nonpos (le_of_eq hr_zero)⟩
    · exact Or.inr (Or.inl ⟨hr_pos, hhp_lt_of_nonneg hr_pos.le, hhm_le⟩)
  · rintro (⟨hr0, hhp, hhm⟩ | ⟨hr_pos, hhp, hhm⟩ | ⟨hr_neg, hhp, hhm⟩)
    · refine ⟨0, isGloballyAsymptoticallyStableIn_fin_one_of_quad_drift ?_ ?_ ?_⟩
      · refine eq_of_apply_zero_eq ?_
        rw [qLearningBarF_fin_one_of_nonneg hMC (by simp), ← hr_def, hr0]
        simp
      · intro θ
        simp only [PiLp.zero_apply, sub_zero]
        rcases le_total 0 (θ 0) with hge | hle
        · rw [qLearningBarF_fin_one_of_nonneg hMC hge, ← hr_def, ← hp_def, hr0, add_zero]
          nlinarith [sq_nonneg (θ 0)]
        · rw [qLearningBarF_fin_one_of_nonpos hMC hle, ← hr_def, ← hm_def, hr0, add_zero]
          nlinarith [sq_nonneg (θ 0)]
      · intro R _
        refine ⟨min (-hp) (-hm), lt_min (neg_pos.mpr hhp) (neg_pos.mpr hhm), fun θ _ ↦ ?_⟩
        simp only [PiLp.zero_apply, sub_zero]
        rcases le_total 0 (θ 0) with hge | hle
        · rw [qLearningBarF_fin_one_of_nonneg hMC hge, ← hr_def, ← hp_def, hr0, add_zero]
          have hc : min (-hp) (-hm) ≤ -hp := min_le_left _ _
          nlinarith [sq_nonneg (θ 0)]
        · rw [qLearningBarF_fin_one_of_nonpos hMC hle, ← hr_def, ← hm_def, hr0, add_zero]
          have hc : min (-hp) (-hm) ≤ -hm := min_le_right _ _
          nlinarith [sq_nonneg (θ 0)]
    · let xs : ℝ := -r / hp
      have hxs_pos : 0 < xs := div_pos_of_neg_of_neg (neg_lt_zero.mpr hr_pos) hhp
      let θStar : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 xs
      have hθStar0 : θStar 0 = xs := single_zero_apply xs
      refine ⟨θStar, isGloballyAsymptoticallyStableIn_fin_one_of_quad_drift ?_ ?_ ?_⟩
      · refine eq_of_apply_zero_eq ?_
        rw [qLearningBarF_fin_one_of_nonneg hMC (by simp [hθStar0, hxs_pos.le]), hθStar0,
          ← hr_def, ← hp_def]
        simp only [PiLp.zero_apply, xs, neg_div, mul_neg, mul_div_cancel₀ r hhp.ne]
        ring
      · intro θ
        rw [hθStar0]
        rcases le_total 0 (θ 0) with hge | hle
        · rw [qLearningBarF_fin_one_of_nonneg hMC hge, ← hr_def, ← hp_def]
          have hfac : hp * θ 0 + r = hp * (θ 0 - xs) := by
            simp only [xs, neg_div, sub_neg_eq_add, mul_add, mul_div_cancel₀ r hhp.ne]
          rw [hfac]
          nlinarith [sq_nonneg (θ 0 - xs)]
        · rw [qLearningBarF_fin_one_of_nonpos hMC hle, ← hr_def, ← hm_def]
          have hsub_neg : θ 0 - xs < 0 := by linarith
          have hrhs_pos : 0 < hm * θ 0 + r := by nlinarith
          nlinarith
      · intro R hR
        let M : ℝ := max R xs
        have hM_pos : 0 < M := lt_of_lt_of_le hxs_pos (le_max_right _ _)
        refine ⟨min (-hp) (r / M), lt_min (neg_pos.mpr hhp) (div_pos hr_pos hM_pos),
          fun θ hθR ↦ ?_⟩
        rw [hθStar0] at hθR ⊢
        rcases le_total 0 (θ 0) with hge | hle
        · rw [qLearningBarF_fin_one_of_nonneg hMC hge, ← hr_def, ← hp_def]
          have hfac : hp * θ 0 + r = hp * (θ 0 - xs) := by
            simp only [xs, neg_div, sub_neg_eq_add, mul_add, mul_div_cancel₀ r hhp.ne]
          rw [hfac]
          have hc : min (-hp) (r / M) ≤ -hp := min_le_left _ _
          nlinarith [sq_nonneg (θ 0 - xs)]
        · rw [qLearningBarF_fin_one_of_nonpos hMC hle, ← hr_def, ← hm_def]
          have hsub_neg : θ 0 - xs < 0 := by linarith
          have habs_eq : xs - θ 0 = |θ 0 - xs| := by rw [abs_sub_comm, abs_of_pos (by linarith)]
          have hle_M : xs - θ 0 ≤ M := habs_eq ▸ hθR.trans (le_max_left _ _)
          have hhm_θ : 0 ≤ hm * θ 0 := mul_nonneg_of_nonpos_of_nonpos hhm hle
          have h1 : (θ 0 - xs) * (hm * θ 0 + r) ≤ (θ 0 - xs) * r := by
            nlinarith
          have h2 : (r / M) * (xs - θ 0) ≤ r := by
            rw [div_mul_eq_mul_div, div_le_iff₀ hM_pos]
            nlinarith
          have hc : min (-hp) (r / M) ≤ r / M := min_le_right _ _
          nlinarith [sq_nonneg (θ 0 - xs)]
    · let xs : ℝ := -r / hm
      have hxs_neg : xs < 0 := div_neg_of_pos_of_neg (neg_pos.mpr hr_neg) hhm
      let θStar : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 xs
      have hθStar0 : θStar 0 = xs := single_zero_apply xs
      refine ⟨θStar, isGloballyAsymptoticallyStableIn_fin_one_of_quad_drift ?_ ?_ ?_⟩
      · refine eq_of_apply_zero_eq ?_
        rw [qLearningBarF_fin_one_of_nonpos hMC (by simp [hθStar0, hxs_neg.le]), hθStar0,
          ← hr_def, ← hm_def]
        simp only [PiLp.zero_apply, xs, neg_div, mul_neg, mul_div_cancel₀ r hhm.ne]
        ring
      · intro θ
        rw [hθStar0]
        rcases le_total 0 (θ 0) with hge | hle
        · rw [qLearningBarF_fin_one_of_nonneg hMC hge, ← hr_def, ← hp_def]
          have hsub_pos : 0 < θ 0 - xs := by linarith
          have hrhs_neg : hp * θ 0 + r < 0 := by nlinarith
          nlinarith
        · rw [qLearningBarF_fin_one_of_nonpos hMC hle, ← hr_def, ← hm_def]
          have hfac : hm * θ 0 + r = hm * (θ 0 - xs) := by
            simp only [xs, neg_div, sub_neg_eq_add, mul_add, mul_div_cancel₀ r hhm.ne]
          rw [hfac]
          nlinarith [sq_nonneg (θ 0 - xs)]
      · intro R hR
        let M : ℝ := max R (-xs)
        have hM_pos : 0 < M := lt_of_lt_of_le (neg_pos.mpr hxs_neg) (le_max_right _ _)
        refine ⟨min (-hm) (-r / M), lt_min (neg_pos.mpr hhm) (div_pos (neg_pos.mpr hr_neg) hM_pos),
          fun θ hθR ↦ ?_⟩
        rw [hθStar0] at hθR ⊢
        rcases le_total 0 (θ 0) with hge | hle
        · rw [qLearningBarF_fin_one_of_nonneg hMC hge, ← hr_def, ← hp_def]
          have hsub_pos : 0 < θ 0 - xs := by linarith
          have habs_eq : θ 0 - xs = |θ 0 - xs| := (abs_of_pos hsub_pos).symm
          have hle_M : θ 0 - xs ≤ M := habs_eq ▸ hθR.trans (le_max_left _ _)
          have hhp_θ : hp * θ 0 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hhp hge
          have h1 : (θ 0 - xs) * (hp * θ 0 + r) ≤ (θ 0 - xs) * r := by
            nlinarith
          have h2 : (-r / M) * (θ 0 - xs) ≤ -r := by
            rw [div_mul_eq_mul_div, div_le_iff₀ hM_pos]
            nlinarith
          have hc : min (-hm) (-r / M) ≤ -r / M := min_le_right _ _
          nlinarith [sq_nonneg (θ 0 - xs)]
        · rw [qLearningBarF_fin_one_of_nonpos hMC hle, ← hr_def, ← hm_def]
          have hfac : hm * θ 0 + r = hm * (θ 0 - xs) := by
            simp only [xs, neg_div, sub_neg_eq_add, mul_add, mul_div_cancel₀ r hhm.ne]
          rw [hfac]
          have hc : min (-hm) (-r / M) ≤ -hm := min_le_left _ _
          nlinarith [sq_nonneg (θ 0 - xs)]

end OneDimensional

/-! ### 3. Example 2 and Proposition 3.3: Full-Dimension Feature Space -/

section FullDimension

variable {S A : Type*} {d : ℕ}

/-- **Proposition 3.3**: in the full-dimension case
$d = |\mathcal{S}||\mathcal{A}|$, whenever $\gamma^2 \ge 1 / |\mathcal{A}|$, no behavior policy
$\pi$ can satisfy the strict contraction condition (Assumption 3.2). -/
theorem fullDimension_infeasible_of_gamma_sq_ge_inv_card
    [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    {P : A → Matrix S S ℝ} {φ : S → A → EuclideanSpace ℝ (Fin d)}
    {γ : ℝ} {π : S → A → ℝ} {μ : S → ℝ}
    (hd : d = Fintype.card S * Fintype.card A)
    (hφ : IsNormalizedLinearlyIndependentFeatures φ)
    (hMC : IsExploratoryBehaviorPolicy P π μ)
    (hγ : 1 / (Fintype.card A : ℝ) ≤ γ ^ 2) :
    ¬ HasStrictBehaviorPolicyContraction φ γ π μ := by
  classical
  rw [hasStrictBehaviorPolicyContraction_iff]
  intro hContr
  have hMC_parts := isExploratoryBehaviorPolicy_iff.mp hMC
  have hπ := hMC_parts.2.1
  have hChain : IsIrreducibleAperiodicChain (stateTransitionMatrix P π) μ := hMC_parts.2.2
  have hne_S : Nonempty S := (isIrreducibleAperiodicChain_iff.mp hChain).2.2.2.1.nonempty
  have hd_pos : 0 < d := by
    rw [hd]
    exact mul_pos Fintype.card_pos Fintype.card_pos
  let _ : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
  let v : Fin d → (S × A → ℝ) := fun i p ↦ φ p.1 p.2 i
  have hli : LinearIndependent ℝ v := hφ.linearIndependent
  have hcard : Fintype.card (Fin d) = Module.finrank ℝ (S × A → ℝ) := by
    rw [Fintype.card_fin, Module.finrank_pi, Fintype.card_prod, hd]
  let b : Module.Basis (Fin d) ℝ (S × A → ℝ) :=
    Module.Basis.mk hli (hli.span_eq_top_of_card_eq_finrank hcard).ge
  have hb_apply : ∀ i : Fin d, (b i : S × A → ℝ) = v i := fun i ↦ Module.Basis.mk_apply _ _ i
  have hpair_lt : ∀ (s₀ : S) (a₀ : A), γ ^ 2 < π s₀ a₀ := by
    intro s₀ a₀
    let δ : S × A → ℝ := Pi.single (s₀, a₀) 1
    let c : Fin d → ℝ := fun i ↦ b.repr δ i
    let θ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 c
    have hinner : ∀ (s : S) (a : A), ⟪φ s a, θ⟫_ℝ = δ (s, a) := by
      intro s a
      have hsum : (∑ i : Fin d, c i • b i) (s, a) = δ (s, a) :=
        congr_fun (b.sum_repr δ) (s, a)
      rw [Finset.sum_apply] at hsum
      simp only [Pi.smul_apply, hb_apply, v, smul_eq_mul] at hsum
      calc ⟪φ s a, θ⟫_ℝ = ∑ i : Fin d, c i * φ s a i := by
            simp [θ, PiLp.inner_apply, mul_comm]
        _ = δ (s, a) := hsum
    have hθ_ne : θ ≠ 0 := by
      intro h0
      have h1 := hinner s₀ a₀
      simp [h0, δ] at h1
    have hlt := hContr θ hθ_ne
    have hlhs :
        (∑ s : S, μ s * Finset.univ.sup' Finset.univ_nonempty (fun a ↦ ⟪φ s a, θ⟫_ℝ ^ 2)) =
          μ s₀ := by
      rw [Finset.sum_eq_single s₀]
      · have hsup : Finset.univ.sup' Finset.univ_nonempty (fun a ↦ ⟪φ s₀ a, θ⟫_ℝ ^ 2) = 1 := by
          refine le_antisymm ?_ ?_
          · refine Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_
            rw [hinner s₀ a]
            by_cases ha : a = a₀ <;> simp [δ, ha]
          · have h1 : ⟪φ s₀ a₀, θ⟫_ℝ ^ 2 = 1 := by simp [hinner s₀ a₀, δ]
            exact h1 ▸ Finset.le_sup' (fun a ↦ ⟪φ s₀ a, θ⟫_ℝ ^ 2) (Finset.mem_univ a₀)
        rw [hsup, mul_one]
      · intro s _ hs
        have hsup0 : Finset.univ.sup' Finset.univ_nonempty (fun a ↦ ⟪φ s a, θ⟫_ℝ ^ 2) = 0 := by
          refine le_antisymm ?_ ?_
          · refine Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_
            rw [hinner s a]
            simp [δ, hs]
          · have h0 : ⟪φ s a₀, θ⟫_ℝ ^ 2 = 0 := by simp [hinner s a₀, δ, hs]
            exact h0 ▸ Finset.le_sup' (fun a ↦ ⟪φ s a, θ⟫_ℝ ^ 2) (Finset.mem_univ a₀)
        rw [hsup0, mul_zero]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    have hrhs :
        (∑ s : S, μ s * ∑ a : A, π s a * ⟪φ s a, θ⟫_ℝ ^ 2) = μ s₀ * π s₀ a₀ := by
      rw [Finset.sum_eq_single s₀]
      · rw [Finset.sum_eq_single a₀]
        · simp [hinner s₀ a₀, δ]
        · intro a _ ha
          simp [hinner s₀ a, δ, ha]
        · intro hnot
          exact absurd (Finset.mem_univ _) hnot
      · intro s _ hs
        have hzero : (∑ a : A, π s a * ⟪φ s a, θ⟫_ℝ ^ 2) = 0 :=
          Finset.sum_eq_zero fun a _ ↦ by simp [hinner s a, δ, hs]
        rw [hzero, mul_zero]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    rw [hlhs, hrhs, mul_comm (γ ^ 2)] at hlt
    exact lt_of_mul_lt_mul_left hlt (hChain.stationary_pos s₀).le
  obtain ⟨s₀⟩ := hne_S
  have hsum_lt : ∑ _a : A, γ ^ 2 < ∑ a : A, π s₀ a :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun a _ ↦ hpair_lt s₀ a
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, (hπ s₀).sum_eq_one] at hsum_lt
  have hcardA_pos : (0 : ℝ) < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hlt_inv : γ ^ 2 < 1 / (Fintype.card A : ℝ) := (lt_div_iff₀' hcardA_pos).mpr hsum_lt
  linarith

end FullDimension

end Papers.arxiv_1905_11425

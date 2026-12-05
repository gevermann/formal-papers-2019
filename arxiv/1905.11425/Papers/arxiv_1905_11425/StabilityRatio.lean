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

public import PaperLib.Analysis.Matrix.FractionalPower
public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.RayleighBound
public import Papers.arxiv_1905_11425.StabilityExamples

import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Topology.Compactness.Compact

/-!
# Behavior-Policy Stability Ratio $\omega(\pi)$ and Intended-Domain Non-Vacuity Witness

Variational and generalized eigenvalue characterizations of the linear $Q$-learning stability ratio
$\omega(\pi)$ and a concrete non-degenerate 2-state,
2-action, $d = 1$ MDP witness verifying joint satisfiability of all $Q$-learning hypotheses.

## Main declarations

* `Papers.arxiv_1905_11425.stabilityRatio`,
  `Papers.arxiv_1905_11425.exists_hasBehaviorPolicyContraction_iff_gamma_sq_lt_stabilityRatio`,
  `Papers.arxiv_1905_11425.featureCovPolicy`,
  `Papers.arxiv_1905_11425.featureCovDetPolicy`,
  `Papers.arxiv_1905_11425.featureCovPolicy_posDef`,
  `Papers.arxiv_1905_11425.featureCovDetPolicy_posSemidef`,
  `Papers.arxiv_1905_11425.normalizedCovMatrix`,
  `Papers.arxiv_1905_11425.normalizedCovMatrix_posSemidef`,
  `Papers.arxiv_1905_11425.normalizedCovMatrix_isHermitian`,
  `Papers.arxiv_1905_11425.stabilityRatio_eq_inf_inv_maxEigenvalue`:
  variational stability ratio $\omega(\pi)$ and exact generalized eigenvalue
  formula over deterministic policies (Section 3.4 & Appendix B.4, Lemma 6.1).
* `Papers.arxiv_1905_11425.exists_nondegenerate_qLearning_witness`:
  joint non-vacuity witness on a concrete 2-state, 2-action, $d = 1$ MDP with nonzero rewards
  verifying feature linear independence, ergodic exploration, behavior-policy contraction,
  equilibrium uniqueness, and exponential dissipativeness.

## Source correspondence

Corresponds to `QLFA_Paper.tex` (`arXiv:1905.11425v7`,
Subsections 3.3 and 3.4, and Appendix B.4):
* Section 3.4 & Appendix B.4 (Lemma 6.1):
  `stabilityRatio`, `exists_hasBehaviorPolicyContraction_iff_gamma_sq_lt_stabilityRatio`,
  `featureCovPolicy`, `featureCovDetPolicy`, `normalizedCovMatrix`,
  `stabilityRatio_eq_inf_inv_maxEigenvalue`.
-/

public section

open Filter Finset Matrix ODE ProbabilityTheory Set Topology
open scoped BigOperators InnerProductSpace MatrixOrder

namespace Papers.arxiv_1905_11425

/-! ### 1. Private Helpers for `Finset.sup'` and `EuclideanSpace ℝ (Fin 1)` -/

section Helpers

private lemma sup'_mul_of_nonneg {ι : Type*} {t : Finset ι} (ht : t.Nonempty)
    {c : ℝ} (hc : 0 ≤ c) (f : ι → ℝ) :
    t.sup' ht (fun i ↦ f i * c) = t.sup' ht f * c := by
  refine le_antisymm ?_ ?_
  · exact Finset.sup'_le ht _ fun i hi ↦ mul_le_mul_of_nonneg_right (Finset.le_sup' f hi) hc
  · obtain ⟨i₀, hi₀, heq⟩ := Finset.exists_mem_eq_sup' ht f
    rw [heq]
    exact Finset.le_sup' (fun i ↦ f i * c) hi₀

private lemma continuous_sup'_helper {ι X : Type*} [TopologicalSpace X]
    {t : Finset ι} (ht : t.Nonempty) {f : ι → X → ℝ} (hf : ∀ i ∈ t, Continuous (f i)) :
    Continuous (fun x ↦ t.sup' ht (fun i ↦ f i x)) := by
  induction ht using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    have hcons :
        (fun x ↦ (Finset.cons a s ha).sup' (Finset.cons_nonempty ha) (fun i ↦ f i x)) =
          fun x ↦ max (f a x) (s.sup' hs (fun i ↦ f i x)) := by
      ext x
      exact Finset.sup'_cons (H := hs) (fun i ↦ f i x)
    rw [hcons]
    exact (hf a (Finset.mem_cons_self a s)).max
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma continuous_sum_helper {ι X : Type*} [TopologicalSpace X]
    (t : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ t, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ t, f i x) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact continuous_const
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x
      simp [Finset.sum_insert ha]
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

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

end Helpers

/-! ### 4. Stability Ratio $\omega(\pi)$ and Generalized Eigenvalue Formula
(Section 3.4 & Appendix B.4) -/

section StabilityRatioAndSpectrum

variable {S A : Type*} {d : ℕ}

/-- **Stability ratio (Section 3.4)**:
$\omega(\pi) = \inf_{\|\theta\| = 1}
\mathbb{E}_\mu[(\phi(s, a)^\top \theta)^2] /
\mathbb{E}_\mu[\max_{a} (\phi(s, a)^\top \theta)^2]$. -/
noncomputable def stabilityRatio [Fintype S] [Fintype A] [Nonempty A]
    (φ : S → A → EuclideanSpace ℝ (Fin d)) (π : S → A → ℝ) (μ : S → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ θ : EuclideanSpace ℝ (Fin d), ‖θ‖ = 1 ∧
    r = (∑ s : S, μ s * ∑ a : A, π s a * ⟪φ s a, θ⟫_ℝ ^ 2) /
      (∑ s : S, μ s * Finset.univ.sup' Finset.univ_nonempty (fun a ↦ ⟪φ s a, θ⟫_ℝ ^ 2))}

/-- Definitional unfolding of `stabilityRatio`. -/
theorem stabilityRatio_def [Fintype S] [Fintype A] [Nonempty A]
    (φ : S → A → EuclideanSpace ℝ (Fin d)) (π : S → A → ℝ) (μ : S → ℝ) :
    stabilityRatio φ π μ =
      sInf {r : ℝ | ∃ θ : EuclideanSpace ℝ (Fin d), ‖θ‖ = 1 ∧
        r = (∑ s : S, μ s * ∑ a : A, π s a * ⟪φ s a, θ⟫_ℝ ^ 2) /
          (∑ s : S, μ s * Finset.univ.sup' Finset.univ_nonempty (fun a ↦ ⟪φ s a, θ⟫_ℝ ^ 2))} := by
  unfold stabilityRatio
  rfl

/-- Pointwise evaluation of `stabilityRatio`. -/
@[simp]
theorem stabilityRatio_apply [Fintype S] [Fintype A] [Nonempty A]
    (φ : S → A → EuclideanSpace ℝ (Fin d)) (π : S → A → ℝ) (μ : S → ℝ) :
    stabilityRatio φ π μ =
      sInf {r : ℝ | ∃ θ : EuclideanSpace ℝ (Fin d), ‖θ‖ = 1 ∧
        r = (∑ s : S, μ s * ∑ a : A, π s a * ⟪φ s a, θ⟫_ℝ ^ 2) /
          (∑ s : S, μ s * Finset.univ.sup' Finset.univ_nonempty (fun a ↦ ⟪φ s a, θ⟫_ℝ ^ 2))} := by
  unfold stabilityRatio
  rfl

private lemma exists_inner_ne_zero_of_linearIndependent
    {φ : S → A → EuclideanSpace ℝ (Fin d)}
    (hφ : IsNormalizedLinearlyIndependentFeatures φ)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ≠ 0) :
    ∃ s : S, ∃ a : A, ⟪φ s a, θ⟫_ℝ ≠ 0 := by
  by_contra! hall
  have hlin : (∑ i : Fin d, (θ i) • (fun p : S × A ↦ φ p.1 p.2 i)) = 0 := by
    ext p
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have hp := hall p.1 p.2
    simpa [PiLp.inner_apply, mul_comm] using hp
  have hzero := Fintype.linearIndependent_iff.mp hφ.linearIndependent (fun i ↦ θ i) hlin
  apply hθ
  ext i
  exact hzero i

private lemma denom_pos_of_ne_zero [Fintype S] [Fintype A] [Nonempty A]
    {φ : S → A → EuclideanSpace ℝ (Fin d)} {μ : S → ℝ}
    (hφ : IsNormalizedLinearlyIndependentFeatures φ)
    (hμ : ∀ s, 0 < μ s)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ≠ 0) :
    0 < ∑ s : S, μ s * Finset.univ.sup' Finset.univ_nonempty (fun a ↦ ⟪φ s a, θ⟫_ℝ ^ 2) := by
  obtain ⟨s₀, a₀, hne⟩ := exists_inner_ne_zero_of_linearIndependent hφ hθ
  refine Finset.sum_pos' (fun s _ ↦ ?_) ⟨s₀, Finset.mem_univ s₀, ?_⟩
  · refine mul_nonneg (hμ s).le ?_
    exact le_trans (sq_nonneg _)
      (Finset.le_sup' (fun a ↦ ⟪φ s a, θ⟫_ℝ ^ 2) (Finset.mem_univ (Classical.arbitrary A)))
  · refine mul_pos (hμ s₀) ?_
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hne)
      (Finset.le_sup' (fun a ↦ ⟪φ s₀ a, θ⟫_ℝ ^ 2) (Finset.mem_univ a₀))

private lemma num_pos_of_ne_zero [Fintype S] [Fintype A]
    {φ : S → A → EuclideanSpace ℝ (Fin d)} {π : S → A → ℝ} {μ : S → ℝ}
    (hφ : IsNormalizedLinearlyIndependentFeatures φ)
    (hμ : ∀ s, 0 < μ s) (hπ : ∀ s a, 0 < π s a)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ≠ 0) :
    0 < ∑ s : S, μ s * ∑ a : A, π s a * ⟪φ s a, θ⟫_ℝ ^ 2 := by
  obtain ⟨s₀, a₀, hne⟩ := exists_inner_ne_zero_of_linearIndependent hφ hθ
  refine Finset.sum_pos' (fun s _ ↦ mul_nonneg (hμ s).le
    (Finset.sum_nonneg fun a _ ↦ mul_nonneg (hπ s a).le (sq_nonneg _)))
    ⟨s₀, Finset.mem_univ s₀, mul_pos (hμ s₀) ?_⟩
  exact Finset.sum_pos' (fun a _ ↦ mul_nonneg (hπ s₀ a).le (sq_nonneg _))
    ⟨a₀, Finset.mem_univ a₀, mul_pos (hπ s₀ a₀) (sq_pos_of_ne_zero hne)⟩

private lemma ratio_smul_eq [Fintype S] [Fintype A] [Nonempty A]
    (φ : S → A → EuclideanSpace ℝ (Fin d)) (π : S → A → ℝ) (μ : S → ℝ)
    {c : ℝ} (hc : c ≠ 0) (θ : EuclideanSpace ℝ (Fin d)) :
    (∑ s : S, μ s * ∑ a : A, π s a * ⟪φ s a, c • θ⟫_ℝ ^ 2) /
        (∑ s : S, μ s * Finset.univ.sup' Finset.univ_nonempty (fun a ↦ ⟪φ s a, c • θ⟫_ℝ ^ 2)) =
      (∑ s : S, μ s * ∑ a : A, π s a * ⟪φ s a, θ⟫_ℝ ^ 2) /
        (∑ s : S, μ s * Finset.univ.sup' Finset.univ_nonempty (fun a ↦ ⟪φ s a, θ⟫_ℝ ^ 2)) := by
  have hnum : (∑ s : S, μ s * ∑ a : A, π s a * ⟪φ s a, c • θ⟫_ℝ ^ 2) =
      c ^ 2 * ∑ s : S, μ s * ∑ a : A, π s a * ⟪φ s a, θ⟫_ℝ ^ 2 := by
    simp only [inner_smul_right, mul_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
  have hden :
      (∑ s : S, μ s * Finset.univ.sup' Finset.univ_nonempty (fun a ↦ ⟪φ s a, c • θ⟫_ℝ ^ 2)) =
      c ^ 2 * ∑ s : S, μ s * Finset.univ.sup' Finset.univ_nonempty (fun a ↦ ⟪φ s a, θ⟫_ℝ ^ 2) := by
    have hsup : ∀ s : S,
        Finset.univ.sup' Finset.univ_nonempty (fun a ↦ ⟪φ s a, c • θ⟫_ℝ ^ 2) =
          Finset.univ.sup' Finset.univ_nonempty (fun a ↦ ⟪φ s a, θ⟫_ℝ ^ 2) * c ^ 2 := by
      intro s
      have heq : (fun a ↦ ⟪φ s a, c • θ⟫_ℝ ^ 2) = fun a ↦ ⟪φ s a, θ⟫_ℝ ^ 2 * c ^ 2 := by
        ext a
        rw [inner_smul_right, mul_pow, mul_comm]
      rw [heq, sup'_mul_of_nonneg Finset.univ_nonempty (sq_nonneg c)]
    simp_rw [hsup, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ by ring
  rw [hnum, hden, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

private lemma stabilityRatio_mem_image_sphere [Fintype S] [Fintype A] [Nonempty A]
    {φ : S → A → EuclideanSpace ℝ (Fin d)} {π : S → A → ℝ} {μ : S → ℝ}
    (hd : 0 < d) (hφ : IsNormalizedLinearlyIndependentFeatures φ)
    (hμ : ∀ s, 0 < μ s) (_hπ : ∀ s a, 0 ≤ π s a) :
    ∃ θ₀ : EuclideanSpace ℝ (Fin d), ‖θ₀‖ = 1 ∧
      stabilityRatio φ π μ =
        (∑ s : S, μ s * ∑ a : A, π s a * ⟪φ s a, θ₀⟫_ℝ ^ 2) /
          (∑ s : S, μ s * Finset.univ.sup' Finset.univ_nonempty (fun a ↦ ⟪φ s a, θ₀⟫_ℝ ^ 2)) := by
  let q : EuclideanSpace ℝ (Fin d) → ℝ := fun θ ↦
    (∑ s : S, μ s * ∑ a : A, π s a * ⟪φ s a, θ⟫_ℝ ^ 2) /
      (∑ s : S, μ s * Finset.univ.sup' Finset.univ_nonempty (fun a ↦ ⟪φ s a, θ⟫_ℝ ^ 2))
  have hq_cont : ContinuousOn q (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    refine ContinuousOn.div ?_ ?_ ?_
    · refine (continuous_sum_helper Finset.univ fun s _ ↦ continuous_const.mul ?_).continuousOn
      refine continuous_sum_helper Finset.univ fun a _ ↦ continuous_const.mul ?_
      exact ((innerSL ℝ (φ s a)).continuous).pow 2
    · refine (continuous_sum_helper Finset.univ fun s _ ↦ continuous_const.mul ?_).continuousOn
      refine continuous_sup'_helper Finset.univ_nonempty fun a _ ↦ ?_
      exact ((innerSL ℝ (φ s a)).continuous).pow 2
    · intro θ hθ
      have hθ_ne : θ ≠ 0 := by
        intro h0
        simp [h0] at hθ
      exact (denom_pos_of_ne_zero hφ hμ hθ_ne).ne'
  have hS_ne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1).Nonempty := by
    refine ⟨EuclideanSpace.single ⟨0, hd⟩ 1, ?_⟩
    simp
  have hcomp : IsCompact (q '' Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).image_of_continuousOn hq_cont
  have himg_eq :
      {r : ℝ | ∃ θ : EuclideanSpace ℝ (Fin d), ‖θ‖ = 1 ∧ r = q θ} =
        q '' Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_image, Metric.mem_sphere, dist_zero_right]
    exact ⟨fun ⟨θ, h1, h2⟩ ↦ ⟨θ, h1, h2.symm⟩, fun ⟨θ, h1, h2⟩ ↦ ⟨θ, h1, h2.symm⟩⟩
  rw [stabilityRatio_apply]
  obtain ⟨θ₀, hθ₀_mem, hθ₀_eq⟩ := hcomp.sInf_mem (hS_ne.image q)
  rw [Metric.mem_sphere, dist_zero_right] at hθ₀_mem
  refine ⟨θ₀, hθ₀_mem, ?_⟩
  rw [himg_eq]
  exact hθ₀_eq.symm

/-- **Stability ratio characterization (Section 3.4)**: when $d > 0$, under
Assumptions 3.1 and normalized linear independence, when $\pi(a \mid s) > 0$, the behavior-policy
contraction condition holds for some $\kappa > 0$ if and only if $\gamma^2 < \omega(\pi)$. -/
theorem exists_hasBehaviorPolicyContraction_iff_gamma_sq_lt_stabilityRatio
    [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    {P : A → Matrix S S ℝ} {φ : S → A → EuclideanSpace ℝ (Fin d)}
    {γ : ℝ} {π : S → A → ℝ} {μ : S → ℝ}
    (hd : 0 < d) (hφ : IsNormalizedLinearlyIndependentFeatures φ)
    (hMC : IsExploratoryBehaviorPolicy P π μ) (hπ : ∀ s a, 0 < π s a) :
    (∃ κ, HasBehaviorPolicyContraction φ γ π μ κ) ↔ γ ^ 2 < stabilityRatio φ π μ := by
  rw [exists_hasBehaviorPolicyContraction_iff_strict, hasStrictBehaviorPolicyContraction_iff]
  have hμ_pos : ∀ s, 0 < μ s := (isExploratoryBehaviorPolicy_iff.mp hMC).2.2.stationary_pos
  constructor
  · intro hStrict
    obtain ⟨θ₀, hθ₀_norm, hδ_eq⟩ :=
      stabilityRatio_mem_image_sphere hd hφ hμ_pos (fun s a ↦ (hπ s a).le)
    have hθ₀_ne : θ₀ ≠ 0 := by
      intro h0
      simp [h0] at hθ₀_norm
    have hden_pos := denom_pos_of_ne_zero hφ hμ_pos hθ₀_ne
    rw [hδ_eq, lt_div_iff₀ hden_pos]
    exact hStrict θ₀ hθ₀_ne
  · intro hlt θ hθ_ne
    have hnorm_pos : 0 < ‖θ‖ := norm_pos_iff.mpr hθ_ne
    let u : EuclideanSpace ℝ (Fin d) := ‖θ‖⁻¹ • θ
    have hu_norm : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
    have hbdd : BddBelow {r : ℝ | ∃ w : EuclideanSpace ℝ (Fin d), ‖w‖ = 1 ∧
        r = (∑ s : S, μ s * ∑ a : A, π s a * ⟪φ s a, w⟫_ℝ ^ 2) /
          (∑ s : S, μ s * Finset.univ.sup' Finset.univ_nonempty (fun a ↦ ⟪φ s a, w⟫_ℝ ^ 2))} :=
      ⟨0, by
        rintro r ⟨w, _, rfl⟩
        exact div_nonneg
          (Finset.sum_nonneg fun s _ ↦ mul_nonneg (hμ_pos s).le
            (Finset.sum_nonneg fun a _ ↦ mul_nonneg (hπ s a).le (sq_nonneg _)))
          (Finset.sum_nonneg fun s _ ↦ mul_nonneg (hμ_pos s).le
            (le_trans (sq_nonneg _)
              (Finset.le_sup' (fun a ↦ ⟪φ s a, w⟫_ℝ ^ 2)
                (Finset.mem_univ (Classical.arbitrary A)))))⟩
    have hle : stabilityRatio φ π μ ≤
        (∑ s : S, μ s * ∑ a : A, π s a * ⟪φ s a, u⟫_ℝ ^ 2) /
          (∑ s : S, μ s * Finset.univ.sup' Finset.univ_nonempty (fun a ↦ ⟪φ s a, u⟫_ℝ ^ 2)) :=
      csInf_le hbdd ⟨u, hu_norm, rfl⟩
    rw [ratio_smul_eq φ π μ (inv_ne_zero hnorm_pos.ne') θ] at hle
    have hγ_lt : γ ^ 2 <
        (∑ s : S, μ s * ∑ a : A, π s a * ⟪φ s a, θ⟫_ℝ ^ 2) /
          (∑ s : S, μ s * Finset.univ.sup' Finset.univ_nonempty (fun a ↦ ⟪φ s a, θ⟫_ℝ ^ 2)) :=
      lt_of_lt_of_le hlt hle
    exact (lt_div_iff₀ (denom_pos_of_ne_zero hφ hμ_pos hθ_ne)).mp hγ_lt

/-- **Policy-weighted feature covariance matrix (Appendix B.4)**:
$\Sigma_{\mu,\pi} = \Phi^\top D_{\mu,\pi} \Phi =
\sum_{s, a} \mu(s)\pi(a \mid s)\phi(s, a)\phi(s, a)^\top \in \mathbb{R}^{d \times d}$. -/
def featureCovPolicy [Fintype S] [Fintype A]
    (φ : S → A → EuclideanSpace ℝ (Fin d)) (π : S → A → ℝ) (μ : S → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ ∑ s : S, μ s * ∑ a : A, π s a * φ s a i * φ s a j

/-- Definitional unfolding of `featureCovPolicy`. -/
theorem featureCovPolicy_def [Fintype S] [Fintype A]
    (φ : S → A → EuclideanSpace ℝ (Fin d)) (π : S → A → ℝ) (μ : S → ℝ) :
    featureCovPolicy φ π μ =
      Matrix.of fun i j ↦ ∑ s : S, μ s * ∑ a : A, π s a * φ s a i * φ s a j := by
  unfold featureCovPolicy
  rfl

/-- Entrywise evaluation of `featureCovPolicy`. -/
@[simp]
theorem featureCovPolicy_apply [Fintype S] [Fintype A]
    (φ : S → A → EuclideanSpace ℝ (Fin d)) (π : S → A → ℝ) (μ : S → ℝ) (i j : Fin d) :
    featureCovPolicy φ π μ i j = ∑ s : S, μ s * ∑ a : A, π s a * φ s a i * φ s a j := by
  unfold featureCovPolicy
  rfl

/-- **Deterministic-policy feature covariance matrix (Appendix B.4)**:
$\Sigma_{\mu,b} = \Phi_b^\top D_\mu \Phi_b =
\sum_{s \in \mathcal{S}} \mu(s)\phi(s, b(s))\phi(s, b(s))^\top \in \mathbb{R}^{d \times d}$. -/
def featureCovDetPolicy [Fintype S]
    (φ : S → A → EuclideanSpace ℝ (Fin d)) (μ : S → ℝ) (b : S → A) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ ∑ s : S, μ s * φ s (b s) i * φ s (b s) j

/-- Definitional unfolding of `featureCovDetPolicy`. -/
theorem featureCovDetPolicy_def [Fintype S]
    (φ : S → A → EuclideanSpace ℝ (Fin d)) (μ : S → ℝ) (b : S → A) :
    featureCovDetPolicy φ μ b =
      Matrix.of fun i j ↦ ∑ s : S, μ s * φ s (b s) i * φ s (b s) j := by
  unfold featureCovDetPolicy
  rfl

/-- Entrywise evaluation of `featureCovDetPolicy`. -/
@[simp]
theorem featureCovDetPolicy_apply [Fintype S]
    (φ : S → A → EuclideanSpace ℝ (Fin d)) (μ : S → ℝ) (b : S → A) (i j : Fin d) :
    featureCovDetPolicy φ μ b i j = ∑ s : S, μ s * φ s (b s) i * φ s (b s) j := by
  unfold featureCovDetPolicy
  rfl

private lemma dotProduct_featureCovPolicy_mulVec [Fintype S] [Fintype A]
    (φ : S → A → EuclideanSpace ℝ (Fin d)) (π : S → A → ℝ) (μ : S → ℝ) (x : Fin d → ℝ) :
    x ⬝ᵥ (featureCovPolicy φ π μ *ᵥ x) =
      ∑ s : S, μ s * ∑ a : A, π s a * (∑ i : Fin d, φ s a i * x i) ^ 2 := by
  symm
  calc ∑ s : S, μ s * ∑ a : A, π s a * (∑ i : Fin d, φ s a i * x i) ^ 2
      = ∑ s : S, ∑ a : A, ∑ i : Fin d, ∑ j : Fin d,
          x i * (μ s * (π s a * φ s a i * φ s a j) * x j) := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hsq : (∑ i : Fin d, φ s a i * x i) ^ 2 =
            ∑ i : Fin d, ∑ j : Fin d, (φ s a i * x i) * (φ s a j * x j) := by
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
        rw [hsq, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ i : Fin d, ∑ j : Fin d, ∑ s : S, ∑ a : A,
          x i * (μ s * (π s a * φ s a i * φ s a j) * x j) := by
        calc ∑ s : S, ∑ a : A, ∑ i : Fin d, ∑ j : Fin d,
                x i * (μ s * (π s a * φ s a i * φ s a j) * x j)
            = ∑ s : S, ∑ i : Fin d, ∑ a : A, ∑ j : Fin d,
                x i * (μ s * (π s a * φ s a i * φ s a j) * x j) :=
              Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm
          _ = ∑ i : Fin d, ∑ s : S, ∑ a : A, ∑ j : Fin d,
                x i * (μ s * (π s a * φ s a i * φ s a j) * x j) := Finset.sum_comm
          _ = ∑ i : Fin d, ∑ s : S, ∑ j : Fin d, ∑ a : A,
                x i * (μ s * (π s a * φ s a i * φ s a j) * x j) :=
              Finset.sum_congr rfl fun i _ ↦
                Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm
          _ = ∑ i : Fin d, ∑ j : Fin d, ∑ s : S, ∑ a : A,
                x i * (μ s * (π s a * φ s a i * φ s a j) * x j) :=
              Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = x ⬝ᵥ (featureCovPolicy φ π μ *ᵥ x) := by
        simp [dotProduct, mulVec, featureCovPolicy_apply, Finset.mul_sum, Finset.sum_mul]

private lemma dotProduct_featureCovDetPolicy_mulVec [Fintype S]
    (φ : S → A → EuclideanSpace ℝ (Fin d)) (μ : S → ℝ) (b : S → A) (x : Fin d → ℝ) :
    x ⬝ᵥ (featureCovDetPolicy φ μ b *ᵥ x) =
      ∑ s : S, μ s * (∑ i : Fin d, φ s (b s) i * x i) ^ 2 := by
  symm
  calc ∑ s : S, μ s * (∑ i : Fin d, φ s (b s) i * x i) ^ 2
      = ∑ s : S, ∑ i : Fin d, ∑ j : Fin d,
          x i * (μ s * φ s (b s) i * φ s (b s) j * x j) := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hsq : (∑ i : Fin d, φ s (b s) i * x i) ^ 2 =
            ∑ i : Fin d, ∑ j : Fin d, (φ s (b s) i * x i) * (φ s (b s) j * x j) := by
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
        rw [hsq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ i : Fin d, ∑ j : Fin d, ∑ s : S,
          x i * (μ s * φ s (b s) i * φ s (b s) j * x j) := by
        calc ∑ s : S, ∑ i : Fin d, ∑ j : Fin d,
                x i * (μ s * φ s (b s) i * φ s (b s) j * x j)
            = ∑ i : Fin d, ∑ s : S, ∑ j : Fin d,
                x i * (μ s * φ s (b s) i * φ s (b s) j * x j) := Finset.sum_comm
          _ = ∑ i : Fin d, ∑ j : Fin d, ∑ s : S,
                x i * (μ s * φ s (b s) i * φ s (b s) j * x j) :=
              Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = x ⬝ᵥ (featureCovDetPolicy φ μ b *ᵥ x) := by
        simp [dotProduct, mulVec, featureCovDetPolicy_apply, Finset.mul_sum, Finset.sum_mul]

/-- **Positive definiteness of $\Sigma_{\mu,\pi}$ (Appendix B.4)**: when the feature columns are
linearly independent and $\mu(s) > 0$, $\pi(a \mid s) > 0$, the matrix `featureCovPolicy φ π μ`
is symmetric positive definite. -/
theorem featureCovPolicy_posDef [Fintype S] [Fintype A]
    {φ : S → A → EuclideanSpace ℝ (Fin d)} {π : S → A → ℝ} {μ : S → ℝ}
    (hφ : IsNormalizedLinearlyIndependentFeatures φ)
    (hμ : ∀ s, 0 < μ s) (hπ : ∀ s a, 0 < π s a) :
    (featureCovPolicy φ π μ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j
    simp only [conjTranspose_apply, star_trivial, featureCovPolicy_apply]
    refine Finset.sum_congr rfl fun s _ ↦ congrArg (μ s * ·) ?_
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  · rw [star_trivial, dotProduct_featureCovPolicy_mulVec]
    have hθ_ne : (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d)) ≠ 0 := by
      intro h0
      apply hx
      ext i
      exact congrArg (fun u : EuclideanSpace ℝ (Fin d) ↦ u i) h0
    obtain ⟨s₀, a₀, hne⟩ := exists_inner_ne_zero_of_linearIndependent hφ hθ_ne
    have hsum_ne : (∑ i : Fin d, φ s₀ a₀ i * x i) ≠ 0 := by
      simpa [PiLp.inner_apply, mul_comm] using hne
    refine Finset.sum_pos' (fun s _ ↦ mul_nonneg (hμ s).le
      (Finset.sum_nonneg fun a _ ↦ mul_nonneg (hπ s a).le (sq_nonneg _)))
      ⟨s₀, Finset.mem_univ s₀, mul_pos (hμ s₀) ?_⟩
    exact Finset.sum_pos' (fun a _ ↦ mul_nonneg (hπ s₀ a).le (sq_nonneg _))
      ⟨a₀, Finset.mem_univ a₀, mul_pos (hπ s₀ a₀) (sq_pos_of_ne_zero hsum_ne)⟩

/-- **Positive semidefiniteness of $\Sigma_{\mu,b}$ (Appendix B.4)**: when $\mu(s) \ge 0$, the
deterministic-policy covariance matrix `featureCovDetPolicy φ μ b` is symmetric positive
semidefinite. -/
theorem featureCovDetPolicy_posSemidef [Fintype S]
    {φ : S → A → EuclideanSpace ℝ (Fin d)} {μ : S → ℝ}
    (hμ : ∀ s, 0 ≤ μ s) (b : S → A) :
    (featureCovDetPolicy φ μ b).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    simp only [conjTranspose_apply, star_trivial, featureCovDetPolicy_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    ring
  · rw [star_trivial, dotProduct_featureCovDetPolicy_mulVec]
    exact Finset.sum_nonneg fun s _ ↦ mul_nonneg (hμ s) (sq_nonneg _)

/-- **Normalized deterministic-policy covariance matrix (Appendix B.4)**:
$\Sigma_{\mu,\pi}^{-1/2} \Sigma_{\mu,b} \Sigma_{\mu,\pi}^{-1/2} \in \mathbb{R}^{d \times d}$. -/
noncomputable def normalizedCovMatrix [Fintype S] [Fintype A]
    (φ : S → A → EuclideanSpace ℝ (Fin d)) (π : S → A → ℝ) (μ : S → ℝ) (b : S → A) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.posSemidefRpow (-1 / 2) (featureCovPolicy φ π μ) *
    featureCovDetPolicy φ μ b *
    Matrix.posSemidefRpow (-1 / 2) (featureCovPolicy φ π μ)

/-- Definitional unfolding of `normalizedCovMatrix`. -/
theorem normalizedCovMatrix_def [Fintype S] [Fintype A]
    (φ : S → A → EuclideanSpace ℝ (Fin d)) (π : S → A → ℝ) (μ : S → ℝ) (b : S → A) :
    normalizedCovMatrix φ π μ b =
      Matrix.posSemidefRpow (-1 / 2) (featureCovPolicy φ π μ) *
        featureCovDetPolicy φ μ b *
        Matrix.posSemidefRpow (-1 / 2) (featureCovPolicy φ π μ) := by
  unfold normalizedCovMatrix
  rfl

/-- Positive semidefiniteness of `normalizedCovMatrix` when $\mu(s) \ge 0$. -/
theorem normalizedCovMatrix_posSemidef [Fintype S] [Fintype A]
    (φ : S → A → EuclideanSpace ℝ (Fin d)) (π : S → A → ℝ) {μ : S → ℝ}
    (hμ : ∀ s, 0 ≤ μ s) (b : S → A) :
    (normalizedCovMatrix φ π μ b).PosSemidef := by
  rw [normalizedCovMatrix_def]
  have hH : (Matrix.posSemidefRpow (-1 / 2) (featureCovPolicy φ π μ)).IsHermitian :=
    Matrix.isHermitian_posSemidefRpow (-1 / 2) _
  simpa only [hH.eq] using
    (featureCovDetPolicy_posSemidef hμ b).conjTranspose_mul_mul_same
      (Matrix.posSemidefRpow (-1 / 2) (featureCovPolicy φ π μ))

/-- Hermitian symmetry of `normalizedCovMatrix` when $\mu(s) \ge 0$. -/
theorem normalizedCovMatrix_isHermitian [Fintype S] [Fintype A]
    (φ : S → A → EuclideanSpace ℝ (Fin d)) (π : S → A → ℝ) {μ : S → ℝ}
    (hμ : ∀ s, 0 ≤ μ s) (b : S → A) :
    (normalizedCovMatrix φ π μ b).IsHermitian :=
  (normalizedCovMatrix_posSemidef φ π hμ b).isHermitian

/-- **Lemma 6.1 (Appendix B.4)**: when $d > 0$, under linear independence of
features and positivity of $\mu(s)$ and $\pi(a \mid s)$, provided every deterministic policy
$b \in \mathcal{A}^{\mathcal{S}}$ satisfies $\lambda_{\max}(\Sigma_{\mu,\pi}^{-1/2}
\Sigma_{\mu,b} \Sigma_{\mu,\pi}^{-1/2}) > 0$, the stability ratio $\omega(\pi)$ equals
$\min_{b \in \mathcal{A}^{\mathcal{S}}}
\bigl(1 / \lambda_{\max}(\Sigma_{\mu,\pi}^{-1/2} \Sigma_{\mu,b} \Sigma_{\mu,\pi}^{-1/2})\bigr)$. -/
theorem stabilityRatio_eq_inf_inv_maxEigenvalue
    [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    {φ : S → A → EuclideanSpace ℝ (Fin d)} {π : S → A → ℝ} {μ : S → ℝ}
    (hd : 0 < d)
    (hφ : IsNormalizedLinearlyIndependentFeatures φ)
    (hμ : ∀ s, 0 < μ s)
    (hπ : ∀ s a, 0 < π s a)
    (hmaxPos : ∀ b : S → A,
      0 < @Matrix.IsHermitian.maxEigenvalue ℝ (Fin d) _ _ _ ⟨⟨0, hd⟩⟩ _
        (normalizedCovMatrix_isHermitian φ π (fun s ↦ (hμ s).le) b)) :
    stabilityRatio φ π μ =
      let _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
      let _ : DecidableEq (S → A) := Classical.decEq (S → A)
      Finset.univ.inf' Finset.univ_nonempty
        (fun b : S → A ↦
          1 / (normalizedCovMatrix_isHermitian φ π (fun s ↦ (hμ s).le) b).maxEigenvalue) := by
  let _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let _ : DecidableEq (S → A) := Classical.decEq (S → A)
  let covπ := featureCovPolicy φ π μ
  have hcovπ_pd : covπ.PosDef := featureCovPolicy_posDef hφ hμ hπ
  let A_neg := Matrix.posSemidefRpow (-1 / 2) covπ
  let A_pos := Matrix.posSemidefRpow (1 / 2) covπ
  have hA_neg_pd : A_neg.PosDef := Matrix.posSemidefRpow_posDef hcovπ_pd (-1 / 2)
  have hA_pos_pd : A_pos.PosDef := Matrix.posSemidefRpow_posDef hcovπ_pd (1 / 2)
  have hA_neg_symm : A_neg.IsHermitian := hA_neg_pd.isHermitian
  have hA_pos_symm : A_pos.IsHermitian := hA_pos_pd.isHermitian
  have hmul_neg_pos : A_neg * A_pos = 1 := by
    calc A_neg * A_pos = Matrix.posSemidefRpow ((-1 / 2) + (1 / 2)) covπ :=
          Matrix.posSemidefRpow_mul_posSemidefRpow hcovπ_pd.posSemidef (-1 / 2) (1 / 2)
      _ = Matrix.posSemidefRpow 0 covπ := by ring_nf
      _ = 1 := Matrix.posSemidefRpow_zero_of_posDef hcovπ_pd
  have hmul_pos_neg : A_pos * A_neg = 1 := by
    calc A_pos * A_neg = Matrix.posSemidefRpow ((1 / 2) + (-1 / 2)) covπ :=
          Matrix.posSemidefRpow_mul_posSemidefRpow hcovπ_pd.posSemidef (1 / 2) (-1 / 2)
      _ = Matrix.posSemidefRpow 0 covπ := by ring_nf
      _ = 1 := Matrix.posSemidefRpow_zero_of_posDef hcovπ_pd
  have hmul_pos_pos : A_pos * A_pos = covπ := by
    calc A_pos * A_pos = Matrix.posSemidefRpow ((1 / 2) + (1 / 2)) covπ :=
          Matrix.posSemidefRpow_mul_posSemidefRpow hcovπ_pd.posSemidef (1 / 2) (1 / 2)
      _ = Matrix.posSemidefRpow 1 covπ := by ring_nf
      _ = covπ := Matrix.posSemidefRpow_one hcovπ_pd.isHermitian
  have hquad_num : ∀ θ : EuclideanSpace ℝ (Fin d),
      ⟪θ, covπ.toEuclideanLin θ⟫_ℝ = ∑ s : S, μ s * ∑ a : A, π s a * ⟪φ s a, θ⟫_ℝ ^ 2 := by
    intro θ
    have hdot : ⟪θ, covπ.toEuclideanLin θ⟫_ℝ = θ.ofLp ⬝ᵥ (covπ *ᵥ θ.ofLp) := by
      simp [PiLp.inner_apply, dotProduct, Matrix.toEuclideanLin, Matrix.toLpLin_apply, mul_comm]
    rw [hdot, dotProduct_featureCovPolicy_mulVec]
    refine Finset.sum_congr rfl fun s _ ↦ congrArg (μ s * ·) ?_
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    congr 2
    simp [PiLp.inner_apply, mul_comm]
  have hquad_det : ∀ (b : S → A) (θ : EuclideanSpace ℝ (Fin d)),
      ⟪θ, (featureCovDetPolicy φ μ b).toEuclideanLin θ⟫_ℝ =
        ∑ s : S, μ s * ⟪φ s (b s), θ⟫_ℝ ^ 2 := by
    intro b θ
    have hdot : ⟪θ, (featureCovDetPolicy φ μ b).toEuclideanLin θ⟫_ℝ =
        θ.ofLp ⬝ᵥ (featureCovDetPolicy φ μ b *ᵥ θ.ofLp) := by
      simp [PiLp.inner_apply, dotProduct, Matrix.toEuclideanLin, Matrix.toLpLin_apply, mul_comm]
    rw [hdot, dotProduct_featureCovDetPolicy_mulVec]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    congr 2
    simp [PiLp.inner_apply, mul_comm]
  have hquad_B : ∀ (b : S → A) (x : EuclideanSpace ℝ (Fin d)),
      ⟪x, (normalizedCovMatrix φ π μ b).toEuclideanLin x⟫_ℝ =
        ∑ s : S, μ s * ⟪φ s (b s), A_neg.toEuclideanLin x⟫_ℝ ^ 2 := by
    intro b x
    have hlin : (normalizedCovMatrix φ π μ b).toEuclideanLin x =
        A_neg.toEuclideanLin
          ((featureCovDetPolicy φ μ b).toEuclideanLin (A_neg.toEuclideanLin x)) := by
      rw [normalizedCovMatrix_def]
      change (A_neg * featureCovDetPolicy φ μ b * A_neg).toEuclideanLin x = _
      rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same]
      rfl
    rw [hlin, ← (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA_neg_symm) x _, hquad_det]
  have hnorm_x : ∀ x : EuclideanSpace ℝ (Fin d),
      ‖x‖ ^ 2 = ∑ s : S, μ s * ∑ a : A, π s a * ⟪φ s a, A_neg.toEuclideanLin x⟫_ℝ ^ 2 := by
    intro x
    have hx_eq : x = A_pos.toEuclideanLin (A_neg.toEuclideanLin x) := by
      change x = (A_pos.toEuclideanLin ∘ₗ A_neg.toEuclideanLin) x
      rw [← Matrix.toLpLin_mul_same, hmul_pos_neg, Matrix.toLpLin_one, LinearMap.id_apply]
    calc ‖x‖ ^ 2 = ⟪x, x⟫_ℝ := (real_inner_self_eq_norm_sq x).symm
      _ = ⟪A_pos.toEuclideanLin (A_neg.toEuclideanLin x),
            A_pos.toEuclideanLin (A_neg.toEuclideanLin x)⟫_ℝ := by
          conv_lhs => rw [hx_eq]
      _ = ⟪A_neg.toEuclideanLin x,
            A_pos.toEuclideanLin (A_pos.toEuclideanLin (A_neg.toEuclideanLin x))⟫_ℝ :=
          (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA_pos_symm) _ _
      _ = ⟪A_neg.toEuclideanLin x, covπ.toEuclideanLin (A_neg.toEuclideanLin x)⟫_ℝ := by
          congr 1
          change (A_pos.toEuclideanLin ∘ₗ A_pos.toEuclideanLin) (A_neg.toEuclideanLin x) = _
          rw [← Matrix.toLpLin_mul_same, hmul_pos_pos]
      _ = ∑ s : S, μ s * ∑ a : A, π s a * ⟪φ s a, A_neg.toEuclideanLin x⟫_ℝ ^ 2 := hquad_num _
  dsimp only
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' Finset.univ_nonempty _ fun b _ ↦ ?_
    let hB := normalizedCovMatrix_isHermitian φ π (fun s ↦ (hμ s).le) b
    obtain ⟨i₀, hi₀⟩ := hB.isGreatest_range_eigenvalues_maxEigenvalue.1
    let v : EuclideanSpace ℝ (Fin d) := hB.eigenvectorBasis i₀
    have hv_norm : ‖v‖ = 1 := hB.eigenvectorBasis.norm_eq_one i₀
    have hv_ne : v ≠ 0 := by
      intro h0
      simp [h0] at hv_norm
    have hv_eig : (normalizedCovMatrix φ π μ b).toEuclideanLin v = hB.maxEigenvalue • v := by
      have hmul := hB.mulVec_eigenvectorBasis i₀
      rw [← hi₀]
      ext j
      simpa [v, Matrix.toEuclideanLin, Matrix.toLpLin_apply] using congrFun hmul j
    have hv_quad : ⟪v, (normalizedCovMatrix φ π μ b).toEuclideanLin v⟫_ℝ = hB.maxEigenvalue := by
      rw [hv_eig, real_inner_smul_right, real_inner_self_eq_norm_sq, hv_norm]
      ring
    let θ : EuclideanSpace ℝ (Fin d) := A_neg.toEuclideanLin v
    have hθ_ne : θ ≠ 0 := by
      intro h0
      have hv0 : v = 0 := by
        calc v = (A_pos.toEuclideanLin ∘ₗ A_neg.toEuclideanLin) v := by
              rw [← Matrix.toLpLin_mul_same, hmul_pos_neg, Matrix.toLpLin_one, LinearMap.id_apply]
          _ = A_pos.toEuclideanLin θ := rfl
          _ = 0 := by rw [h0, map_zero]
      exact hv_ne hv0
    have hθ_norm_pos : 0 < ‖θ‖ := norm_pos_iff.mpr hθ_ne
    let u : EuclideanSpace ℝ (Fin d) := ‖θ‖⁻¹ • θ
    have hu_norm : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hθ_norm_pos.ne']
    have hbdd : BddBelow {r : ℝ | ∃ w : EuclideanSpace ℝ (Fin d), ‖w‖ = 1 ∧
        r = (∑ s : S, μ s * ∑ a : A, π s a * ⟪φ s a, w⟫_ℝ ^ 2) /
          (∑ s : S, μ s * Finset.univ.sup' Finset.univ_nonempty (fun a ↦ ⟪φ s a, w⟫_ℝ ^ 2))} :=
      ⟨0, by
        rintro r ⟨w, _, rfl⟩
        exact div_nonneg
          (Finset.sum_nonneg fun s _ ↦ mul_nonneg (hμ s).le
            (Finset.sum_nonneg fun a _ ↦ mul_nonneg (hπ s a).le (sq_nonneg _)))
          (Finset.sum_nonneg fun s _ ↦ mul_nonneg (hμ s).le
            (le_trans (sq_nonneg _)
              (Finset.le_sup' (fun a ↦ ⟪φ s a, w⟫_ℝ ^ 2)
                (Finset.mem_univ (Classical.arbitrary A)))))⟩
    have hnum_θ : (∑ s : S, μ s * ∑ a : A, π s a * ⟪φ s a, θ⟫_ℝ ^ 2) = 1 := by
      have h1 := hnorm_x v
      rw [hv_norm, one_pow] at h1
      exact h1.symm
    have hden_ge : hB.maxEigenvalue ≤
        ∑ s : S, μ s * Finset.univ.sup' Finset.univ_nonempty (fun a ↦ ⟪φ s a, θ⟫_ℝ ^ 2) := by
      rw [← hv_quad, hquad_B b v]
      exact Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun a ↦ ⟪φ s a, θ⟫_ℝ ^ 2) (Finset.mem_univ (b s))) (hμ s).le
    have hmax_pos : 0 < hB.maxEigenvalue := hmaxPos b
    calc stabilityRatio φ π μ
        ≤ (∑ s : S, μ s * ∑ a : A, π s a * ⟪φ s a, u⟫_ℝ ^ 2) /
            (∑ s : S, μ s * Finset.univ.sup' Finset.univ_nonempty (fun a ↦ ⟪φ s a, u⟫_ℝ ^ 2)) :=
          csInf_le hbdd ⟨u, hu_norm, rfl⟩
      _ = (∑ s : S, μ s * ∑ a : A, π s a * ⟪φ s a, θ⟫_ℝ ^ 2) /
            (∑ s : S, μ s * Finset.univ.sup' Finset.univ_nonempty (fun a ↦ ⟪φ s a, θ⟫_ℝ ^ 2)) :=
          ratio_smul_eq φ π μ (inv_ne_zero hθ_norm_pos.ne') θ
      _ = 1 /
            (∑ s : S, μ s * Finset.univ.sup' Finset.univ_nonempty (fun a ↦ ⟪φ s a, θ⟫_ℝ ^ 2)) := by
          rw [hnum_θ]
      _ ≤ 1 / hB.maxEigenvalue := one_div_le_one_div_of_le hmax_pos hden_ge
  · obtain ⟨θ₀, hθ₀_norm, hδ_eq⟩ :=
      stabilityRatio_mem_image_sphere hd hφ hμ (fun s a ↦ (hπ s a).le)
    rw [hδ_eq]
    have hθ₀_ne : θ₀ ≠ 0 := by
      intro h0
      simp [h0] at hθ₀_norm
    have hchoice : ∀ s : S, ∃ a : A,
        Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ ⟪φ s a', θ₀⟫_ℝ ^ 2) =
          ⟪φ s a, θ₀⟫_ℝ ^ 2 := by
      intro s
      obtain ⟨a, _, ha⟩ :=
        Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun a' ↦ ⟪φ s a', θ₀⟫_ℝ ^ 2)
      exact ⟨a, ha⟩
    choose bStar hbStar using hchoice
    let x : EuclideanSpace ℝ (Fin d) := A_pos.toEuclideanLin θ₀
    have hAx : A_neg.toEuclideanLin x = θ₀ := by
      change (A_neg.toEuclideanLin ∘ₗ A_pos.toEuclideanLin) θ₀ = θ₀
      rw [← Matrix.toLpLin_mul_same, hmul_neg_pos, Matrix.toLpLin_one, LinearMap.id_apply]
    let hB := normalizedCovMatrix_isHermitian φ π (fun s ↦ (hμ s).le) bStar
    have hden_eq :
        (∑ s : S, μ s * Finset.univ.sup' Finset.univ_nonempty (fun a ↦ ⟪φ s a, θ₀⟫_ℝ ^ 2)) =
          ⟪x, (normalizedCovMatrix φ π μ bStar).toEuclideanLin x⟫_ℝ := by
      rw [hquad_B bStar x, hAx]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [hbStar s]
    have hnum_eq :
        (∑ s : S, μ s * ∑ a : A, π s a * ⟪φ s a, θ₀⟫_ℝ ^ 2) = ‖x‖ ^ 2 := by
      rw [hnorm_x x, hAx]
    have hrayleigh :
        ⟪x, (normalizedCovMatrix φ π μ bStar).toEuclideanLin x⟫_ℝ ≤
          hB.maxEigenvalue * ‖x‖ ^ 2 := by
      rw [Matrix.IsHermitian.maxEigenvalue_def]
      exact hB.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq x
    have hden_pos : 0 < ∑ s : S, μ s *
        Finset.univ.sup' Finset.univ_nonempty (fun a ↦ ⟪φ s a, θ₀⟫_ℝ ^ 2) :=
      denom_pos_of_ne_zero hφ hμ hθ₀_ne
    have hmax_pos : 0 < hB.maxEigenvalue := hmaxPos bStar
    have hinv_le : 1 / hB.maxEigenvalue ≤
        (∑ s : S, μ s * ∑ a : A, π s a * ⟪φ s a, θ₀⟫_ℝ ^ 2) /
          (∑ s : S, μ s * Finset.univ.sup' Finset.univ_nonempty (fun a ↦ ⟪φ s a, θ₀⟫_ℝ ^ 2)) := by
      rw [hden_eq, hnum_eq, div_le_div_iff₀ hmax_pos (hden_eq ▸ hden_pos), one_mul, mul_comm]
      exact hrayleigh
    exact (Finset.inf'_le
      (fun b : S → A ↦
        1 / (normalizedCovMatrix_isHermitian φ π (fun s ↦ (hμ s).le) b).maxEigenvalue)
      (Finset.mem_univ bStar)).trans hinv_le

end StabilityRatioAndSpectrum

/-! ### 5. Concrete Intended-Domain Non-Vacuity Witness -/

section NonVacuityWitness

/-- Transition matrices $P_0 = \begin{pmatrix} 3/4 & 1/4 \\ 1/4 & 3/4 \end{pmatrix}$ and
$P_1 = \begin{pmatrix} 1/2 & 1/2 \\ 1/2 & 1/2 \end{pmatrix}$ for the 2-state, 2-action witness
MDP. -/
noncomputable def witnessTransitionMatrices : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => !![(3 / 4 : ℝ), 1 / 4; 1 / 4, 3 / 4]
  | 1 => !![(1 / 2 : ℝ), 1 / 2; 1 / 2, 1 / 2]

/-- Uniform behavior policy $\pi(a \mid s) = 1/2$ on `Fin 2`. -/
noncomputable def witnessBehaviorPolicy (_s _a : Fin 2) : ℝ := 1 / 2

/-- Uniform stationary distribution $\mu(s) = 1/2$ on `Fin 2`. -/
noncomputable def witnessStationaryDist (_s : Fin 2) : ℝ := 1 / 2

/-- Nonzero reward table $\mathcal{R}(0, 0) = 1$, $\mathcal{R}(0, 1) = 0$,
$\mathcal{R}(1, 0) = 1/2$, $\mathcal{R}(1, 1) = 0$. -/
noncomputable def witnessReward : Fin 2 → Fin 2 → ℝ
  | 0, 0 => 1
  | 0, 1 => 0
  | 1, 0 => 1 / 2
  | 1, 1 => 0

/-- Linearly independent normalized 1D features $\phi(s, 0) = 1$, $\phi(s, 1) = 1/2$. -/
noncomputable def witnessFeatures (_s : Fin 2) : Fin 2 → EuclideanSpace ℝ (Fin 1)
  | 0 => EuclideanSpace.single 0 1
  | 1 => EuclideanSpace.single 0 (1 / 2)

/-- Unique equilibrium $\theta^* = 3/2 \in \mathbb{R}^1$ for the witness MDP with
$\gamma = 1/2$. -/
noncomputable def witnessEquilibrium : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 (3 / 2)

/-- **Intended-domain non-vacuity witness**: the concrete 2-state, 2-action, $d = 1$ MDP with
discount factor $\gamma = 1/2$, uniform behavior policy $\pi(a \mid s) = 1/2$, symmetric transition
kernels `witnessTransitionMatrices`, nonzero rewards `witnessReward`, and features
`witnessFeatures` simultaneously satisfies normalized linear independence and Assumption 3.2
(`HasBehaviorPolicyContraction` with $\kappa = 1/8$), Assumption 3.1
(`IsExploratoryBehaviorPolicy`), unique equilibrium $\bar{F}(\theta^*) = 0$ at $\theta^* = 3/2$,
and Assumption 2.2 (`IsExponentiallyDissipativeSA` with $c_0 = 1/16$). -/
theorem exists_nondegenerate_qLearning_witness :
    let P := witnessTransitionMatrices
    let φ := witnessFeatures
    let R := witnessReward
    let γ : ℝ := 1 / 2
    let π := witnessBehaviorPolicy
    let μ := witnessStationaryDist
    let θStar := witnessEquilibrium
    IsNormalizedLinearlyIndependentFeatures φ ∧
      IsExploratoryBehaviorPolicy P π μ ∧
      HasBehaviorPolicyContraction φ γ π μ (1 / 8) ∧
      qLearningBarF (P := P) φ R γ π μ θStar = 0 ∧
      (∀ θ, qLearningBarF (P := P) φ R γ π μ θ = 0 → θ = θStar) ∧
      IsExponentiallyDissipativeSA (qLearningBarF (P := P) φ R γ π μ) θStar ((1 / 8) / 2) := by
  dsimp only
  set P := witnessTransitionMatrices
  set φ := witnessFeatures
  set R := witnessReward
  set γ : ℝ := 1 / 2
  set π := witnessBehaviorPolicy
  set μ := witnessStationaryDist
  set θStar := witnessEquilibrium
  have hφ : IsNormalizedLinearlyIndependentFeatures φ := by
    rw [isNormalizedLinearlyIndependentFeatures_iff]
    refine ⟨Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_, fun s a ↦ ?_⟩
    · fin_cases i
      have h00 := congr_fun hg (0, 0)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Fin.sum_univ_one, Fin.isValue, φ, witnessFeatures, EuclideanSpace.single] at h00
      simpa using h00
    · fin_cases s <;> fin_cases a <;>
        simp [φ, witnessFeatures, EuclideanSpace.single] <;> norm_num
  have hP : ∀ a : Fin 2, IsStochasticMatrix (P a) := by
    intro a
    refine ⟨fun s s' ↦ ?_, fun s ↦ ?_⟩
    · fin_cases a <;> fin_cases s <;> fin_cases s' <;>
        simp [P, witnessTransitionMatrices] <;> norm_num
    · fin_cases a <;> fin_cases s <;>
        simp [P, witnessTransitionMatrices] <;> norm_num
  have hπ : ∀ s : Fin 2, IsProbDist (π s) := fun s ↦
    ⟨fun a ↦ by norm_num [π, witnessBehaviorPolicy], by simp [π, witnessBehaviorPolicy]⟩
  have hμ : IsProbDist μ :=
    ⟨fun s ↦ by norm_num [μ, witnessStationaryDist], by simp [μ, witnessStationaryDist]⟩
  have hPπ_pos : ∀ s s' : Fin 2, 0 < stateTransitionMatrix P π s s' := by
    intro s s'
    fin_cases s <;> fin_cases s' <;>
      simp [stateTransitionMatrix_apply, P, π, witnessTransitionMatrices, witnessBehaviorPolicy,
        Fin.sum_univ_two] <;> norm_num
  have hPrim : (stateTransitionMatrix P π).IsPrimitive := by
    refine ⟨stateTransitionMatrix_nonneg (fun a s s' ↦ (hP a).nonneg s s')
      (fun s a ↦ (hπ s).nonneg a), 1, Nat.one_pos, fun s s' ↦ ?_⟩
    simpa only [pow_one] using hPπ_pos s s'
  have hStat : IsStationaryMeasure (stateTransitionMatrix P π) μ := by
    rw [isStationaryMeasure_iff]
    ext s'
    fin_cases s' <;>
      simp [vecMul, dotProduct, stateTransitionMatrix_apply, P, π, μ,
        witnessTransitionMatrices, witnessBehaviorPolicy, witnessStationaryDist,
        Fin.sum_univ_two] <;> norm_num
  have hMC : IsExploratoryBehaviorPolicy P π μ :=
    isExploratoryBehaviorPolicy_iff.mpr
      ⟨hP, hπ, isStochasticMatrix_stateTransitionMatrix hP hπ, hPrim.isIrreducible,
        ((isPrimitive_iff_isIrreducible_and_isAperiodic _).mp hPrim).2, hμ, hStat⟩
  have hκ : HasBehaviorPolicyContraction φ γ π μ (1 / 8) := by
    rw [hasBehaviorPolicyContraction_iff]
    refine ⟨by norm_num, fun θ ↦ ?_⟩
    have hsup : ∀ s : Fin 2,
        Finset.univ.sup' Finset.univ_nonempty (fun a ↦ ⟪φ s a, θ⟫_ℝ ^ 2) = θ 0 ^ 2 := by
      intro s
      fin_cases s
      · refine le_antisymm ?_ ?_
        · refine Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_
          fin_cases a <;>
            simp [φ, witnessFeatures, inner_fin_one_eq]; nlinarith [sq_nonneg (θ 0)]
        · have h0 : ⟪φ 0 0, θ⟫_ℝ ^ 2 = θ 0 ^ 2 := by
            simp [φ, witnessFeatures, inner_fin_one_eq]
          exact h0 ▸ Finset.le_sup' (fun a ↦ ⟪φ 0 a, θ⟫_ℝ ^ 2) (Finset.mem_univ 0)
      · refine le_antisymm ?_ ?_
        · refine Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_
          fin_cases a <;>
            simp [φ, witnessFeatures, inner_fin_one_eq]; nlinarith [sq_nonneg (θ 0)]
        · have h0 : ⟪φ 1 0, θ⟫_ℝ ^ 2 = θ 0 ^ 2 := by
            simp [φ, witnessFeatures, inner_fin_one_eq]
          exact h0 ▸ Finset.le_sup' (fun a ↦ ⟪φ 1 a, θ⟫_ℝ ^ 2) (Finset.mem_univ 0)
    have hnorm : ‖θ‖ ^ 2 = θ 0 ^ 2 := by
      rw [norm_fin_one_eq, sq_abs]
    simp_rw [hsup]
    simp [Fin.sum_univ_two, φ, π, μ, γ, witnessFeatures, witnessBehaviorPolicy,
      witnessStationaryDist, inner_fin_one_eq, hnorm]
    nlinarith [sq_nonneg (θ 0)]
  have hr_val : oneDimRewardMean φ R π μ = 3 / 8 := by
    simp [oneDimRewardMean_apply, Fin.sum_univ_two, φ, R, π, μ,
      witnessFeatures, witnessReward, witnessBehaviorPolicy, witnessStationaryDist]
    norm_num
  have hsup_f : ∀ s' : Fin 2,
      Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ φ s' a' 0) = 1 := by
    intro s'
    fin_cases s'
    · refine le_antisymm ?_ ?_
      · refine Finset.sup'_le Finset.univ_nonempty _ fun a' _ ↦ ?_
        fin_cases a' <;> simp [φ, witnessFeatures]; norm_num
      · have h0 : φ 0 0 0 = 1 := by simp [φ, witnessFeatures]
        exact h0 ▸ Finset.le_sup' (fun a' ↦ φ 0 a' 0) (Finset.mem_univ 0)
    · refine le_antisymm ?_ ?_
      · refine Finset.sup'_le Finset.univ_nonempty _ fun a' _ ↦ ?_
        fin_cases a' <;> simp [φ, witnessFeatures]; norm_num
      · have h0 : φ 1 0 0 = 1 := by simp [φ, witnessFeatures]
        exact h0 ▸ Finset.le_sup' (fun a' ↦ φ 1 a' 0) (Finset.mem_univ 0)
  have hinf_f : ∀ s' : Fin 2,
      Finset.univ.inf' Finset.univ_nonempty (fun a' ↦ φ s' a' 0) = 1 / 2 := by
    intro s'
    fin_cases s'
    · refine le_antisymm ?_ ?_
      · have h1 : φ 0 1 0 = 1 / 2 := by simp [φ, witnessFeatures]
        exact h1 ▸ Finset.inf'_le (fun a' ↦ φ 0 a' 0) (Finset.mem_univ 1)
      · refine Finset.le_inf' Finset.univ_nonempty _ fun a' _ ↦ ?_
        fin_cases a' <;> simp [φ, witnessFeatures]; norm_num
    · refine le_antisymm ?_ ?_
      · have h1 : φ 1 1 0 = 1 / 2 := by simp [φ, witnessFeatures]
        exact h1 ▸ Finset.inf'_le (fun a' ↦ φ 1 a' 0) (Finset.mem_univ 1)
      · refine Finset.le_inf' Finset.univ_nonempty _ fun a' _ ↦ ?_
        fin_cases a' <;> simp [φ, witnessFeatures]; norm_num
  have hhp_val : oneDimDriftPos P φ γ π μ = -(1 / 4) := by
    simp only [oneDimDriftPos_apply, hsup_f]
    simp [Fin.sum_univ_two, P, φ, γ, π, μ, witnessTransitionMatrices, witnessFeatures,
      witnessBehaviorPolicy, witnessStationaryDist]
    norm_num
  have hhm_val : oneDimDriftNeg P φ γ π μ = -(7 / 16) := by
    simp only [oneDimDriftNeg_apply, hinf_f]
    simp [Fin.sum_univ_two, P, φ, γ, π, μ, witnessTransitionMatrices, witnessFeatures,
      witnessBehaviorPolicy, witnessStationaryDist]
    norm_num
  have hθStar_eq : qLearningBarF (P := P) φ R γ π μ θStar = 0 := by
    refine eq_of_apply_zero_eq ?_
    rw [qLearningBarF_fin_one_of_nonneg hMC (by simp [θStar, witnessEquilibrium]; norm_num),
      hhp_val, hr_val]
    simp [θStar, witnessEquilibrium]
    norm_num
  have hUniq : ∀ θ, qLearningBarF (P := P) φ R γ π μ θ = 0 → θ = θStar := by
    intro θ hθ0
    have hc : qLearningBarF (P := P) φ R γ π μ θ 0 = 0 := by rw [hθ0]; simp
    refine eq_of_apply_zero_eq ?_
    simp only [θStar, witnessEquilibrium, EuclideanSpace.single]
    simp only [Fin.isValue, PiLp.single_apply, ite_true]
    rcases le_total 0 (θ 0) with hge | hle
    · rw [qLearningBarF_fin_one_of_nonneg hMC hge, hhp_val, hr_val] at hc
      linarith
    · rw [qLearningBarF_fin_one_of_nonpos hMC hle, hhm_val, hr_val] at hc
      linarith
  exact ⟨hφ, hMC, hκ, hθStar_eq, hUniq,
    qLearningBarF_isExponentiallyDissipative hMC hκ (by norm_num [γ]) hθStar_eq hUniq⟩

end NonVacuityWitness

end Papers.arxiv_1905_11425

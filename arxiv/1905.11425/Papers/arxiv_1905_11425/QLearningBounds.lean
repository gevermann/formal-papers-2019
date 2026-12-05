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

import Mathlib.Topology.Compactness.Compact

/-!
# $Q$-Learning with Linear Function Approximation: Verification of SA Assumptions

Reformulation of the $Q$-learning algorithm with linear function approximation as a nonlinear
stochastic approximation scheme driven by the augmented state-action-next-state Markov chain
$X_k = (s_k, a_k, s_{k+1})$, together with verification of the structural assumptions (irreducible
aperiodic chain with 1-step total variation inheritance, uniform Lipschitz continuity, and
exponential dissipativeness) and equivalence of the behavior-policy contraction conditions.

## Main declarations

* `Papers.arxiv_1905_11425.stateTransitionMatrix`: state transition matrix
  $P_\pi(s, s') = \sum_{a \in \mathcal{A}} \pi(a \mid s) P_a(s, s')$ induced by policy $\pi$.
* `Papers.arxiv_1905_11425.QTransition`, `Papers.arxiv_1905_11425.jointTransitionMatrix`,
  `Papers.arxiv_1905_11425.jointStationaryDist`: augmented Markov chain state space
  $\mathcal{X} = \{(s, a, s') \mid \pi(a \mid s) > 0,\, P_a(s, s') > 0\}$, transition matrix,
  and stationary distribution $\mu(s) \pi(a \mid s) P_a(s, s')$.
* `Papers.arxiv_1905_11425.qLearningF`, `Papers.arxiv_1905_11425.qLearningBarF`,
  `Papers.arxiv_1905_11425.qLearningBarF_eq_barF_probDistMeasure`: $Q$-learning
  stochastic approximation update field $F(x, \theta)$ and stationary mean field $\bar{F}(\theta)$.
* `Papers.arxiv_1905_11425.IsNormalizedLinearlyIndependentFeatures`,
  `Papers.arxiv_1905_11425.IsExploratoryBehaviorPolicy`,
  `Papers.arxiv_1905_11425.HasBehaviorPolicyContraction`,
  `Papers.arxiv_1905_11425.HasStrictBehaviorPolicyContraction`,
  `Papers.arxiv_1905_11425.exists_hasBehaviorPolicyContraction_iff_strict`: feature normalization,
  ergodic behavior policy, and equivalent contraction conditions.
* `Papers.arxiv_1905_11425.jointChain_isIrreducibleAperiodic`,
  `Papers.arxiv_1905_11425.jointTransitionMatrix_tvDistVec_pow_succ_eq`,
  `Papers.arxiv_1905_11425.jointTransitionMatrix_tvDistVec_succ_le`,
  `Papers.arxiv_1905_11425.qLearningF_isUniformLipschitz`,
  `Papers.arxiv_1905_11425.qLearningBarF_isExponentiallyDissipative`: verification of the three
  stochastic approximation hypotheses for linear $Q$-learning (Proposition 3.1).

## Source correspondence

Corresponds to `QLFA_Paper.tex` (`arXiv:1905.11425v7`,
Section 3 and Appendix B):
* Section 3.1: `qLearningF`, `qLearningBarF`, `IsNormalizedLinearlyIndependentFeatures`,
  `IsExploratoryBehaviorPolicy` (Assumption 3.1), `HasBehaviorPolicyContraction` (Assumption 3.2).
* Section 3.2 (Proposition 3.1): `jointChain_isIrreducibleAperiodic`,
  `jointTransitionMatrix_tvDistVec_pow_succ_eq`, `jointTransitionMatrix_tvDistVec_succ_le`,
  `qLearningF_isUniformLipschitz`, `qLearningBarF_isExponentiallyDissipative`.
* Section 3.3: `HasStrictBehaviorPolicyContraction`,
  `exists_hasBehaviorPolicyContraction_iff_strict`.
-/

public section

open Filter Finset Matrix ProbabilityTheory Set Topology
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_1905_11425

/-! ### 1. Private Helpers for `Finset.sup'` and Continuity -/

section Helpers

private lemma abs_sup'_sub_sup'_le {ι : Type*} {t : Finset ι} (ht : t.Nonempty) (f g : ι → ℝ) :
    |t.sup' ht f - t.sup' ht g| ≤ t.sup' ht (fun i ↦ |f i - g i|) := by
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · rw [sub_le_iff_le_add]
    refine Finset.sup'_le ht _ fun i hi ↦ ?_
    have h1 : f i ≤ g i + |f i - g i| := by linarith [le_abs_self (f i - g i)]
    have h2 : g i ≤ t.sup' ht g := Finset.le_sup' g hi
    have h3 : |f i - g i| ≤ t.sup' ht (fun j ↦ |f j - g j|) :=
      Finset.le_sup' (fun j ↦ |f j - g j|) hi
    linarith
  · rw [sub_le_iff_le_add]
    refine Finset.sup'_le ht _ fun i hi ↦ ?_
    have h1 : g i ≤ f i + |f i - g i| := by linarith [neg_le_abs (f i - g i)]
    have h2 : f i ≤ t.sup' ht f := Finset.le_sup' f hi
    have h3 : |f i - g i| ≤ t.sup' ht (fun j ↦ |f j - g j|) :=
      Finset.le_sup' (fun j ↦ |f j - g j|) hi
    linarith

private lemma sq_sup'_abs_eq_sup'_sq {ι : Type*} {t : Finset ι} (ht : t.Nonempty) (f : ι → ℝ) :
    (t.sup' ht (fun i ↦ |f i|)) ^ 2 = t.sup' ht (fun i ↦ f i ^ 2) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨i₀, hi₀, heq⟩ := Finset.exists_mem_eq_sup' ht (fun i ↦ |f i|)
    rw [heq, sq_abs]
    exact Finset.le_sup' (fun i ↦ f i ^ 2) hi₀
  · refine Finset.sup'_le ht _ fun i hi ↦ ?_
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Finset.le_sup' (fun j ↦ |f j|) hi) 2

private lemma sup'_mul_nonneg {ι : Type*} {t : Finset ι} (ht : t.Nonempty)
    {c : ℝ} (hc : 0 ≤ c) (f : ι → ℝ) :
    t.sup' ht (fun i ↦ c * f i) = c * t.sup' ht f := by
  refine le_antisymm ?_ ?_
  · exact Finset.sup'_le ht _ fun i hi ↦ mul_le_mul_of_nonneg_left (Finset.le_sup' f hi) hc
  · obtain ⟨i₀, hi₀, heq⟩ := Finset.exists_mem_eq_sup' ht f
    rw [heq]
    exact Finset.le_sup' (fun i ↦ c * f i) hi₀

private lemma continuous_sup' {ι X : Type*} [TopologicalSpace X]
    {t : Finset ι} (ht : t.Nonempty) {f : ι → X → ℝ} (hf : ∀ i ∈ t, Continuous (f i)) :
    Continuous (fun x ↦ t.sup' ht (fun i ↦ f i x)) := by
  induction ht using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    have hcons :
        (fun x ↦ (Finset.cons a s ha).sup' (Finset.cons_nonempty ha) (fun i ↦ f i x)) =
          fun x ↦ max (f a x) (s.sup' hs (fun i ↦ f i x)) := by
      ext x
      exact Finset.sup'_cons (H := hs) (fun i ↦ f i x)
    rw [hcons]
    exact (hf a (Finset.mem_cons_self a s)).max
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma continuous_sum_finset {ι X : Type*} [TopologicalSpace X]
    (t : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ t, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ t, f i x) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    exact continuous_const
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x
      simp [Finset.sum_insert ha]
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

end Helpers

/-! ### 2. MDP, Augmented Markov Chain, and $Q$-Learning Field -/

section QLearningSetup

/-- State space $\mathcal{X} = \{(s, a, s') \mid \pi(a \mid s) > 0,\, P_a(s, s') > 0\}$ of the
augmented Markov chain $X_k = (s_k, a_k, s_{k+1})$ for $Q$-learning. -/
@[expose] def QTransition (S A : Type*) (P : A → Matrix S S ℝ) (π : S → A → ℝ) :=
  {x : S × A × S // 0 < π x.1 x.2.1 ∧ 0 < P x.2.1 x.1 x.2.2}

/-- Finiteness of `QTransition S A P π` when `S` and `A` are finite. -/
noncomputable instance instFintypeQTransition {S A : Type*} [Fintype S] [Fintype A]
    (P : A → Matrix S S ℝ) (π : S → A → ℝ) : Fintype (QTransition S A P π) := by
  classical
  exact Subtype.fintype _

/-- Decidable equality on `QTransition S A P π` when `S` and `A` have decidable equality. -/
instance instDecidableEqQTransition {S A : Type*} [DecidableEq S] [DecidableEq A]
    (P : A → Matrix S S ℝ) (π : S → A → ℝ) : DecidableEq (QTransition S A P π) :=
  inferInstanceAs (DecidableEq {x : S × A × S // 0 < π x.1 x.2.1 ∧ 0 < P x.2.1 x.1 x.2.2})

/-- Discrete measurable space on `QTransition S A P π`. -/
instance instMeasurableSpaceQTransition {S A : Type*}
    (P : A → Matrix S S ℝ) (π : S → A → ℝ) : MeasurableSpace (QTransition S A P π) := ⊤

/-- All subsets of `QTransition S A P π` are measurable. -/
instance instDiscreteMeasurableSpaceQTransition {S A : Type*}
    (P : A → Matrix S S ℝ) (π : S → A → ℝ) : DiscreteMeasurableSpace (QTransition S A P π) :=
  inferInstanceAs (@DiscreteMeasurableSpace (QTransition S A P π) ⊤)

variable {S A : Type*} {d : ℕ}

/-- State transition matrix $P_\pi(s, s') = \sum_{a \in \mathcal{A}} \pi(a \mid s) P_a(s, s')$
induced on the state space $\mathcal{S}$ by behavior policy $\pi$. -/
def stateTransitionMatrix [Fintype A] (P : A → Matrix S S ℝ) (π : S → A → ℝ) :
    Matrix S S ℝ :=
  Matrix.of fun s s' ↦ ∑ a : A, π s a * P a s s'

/-- Definitional unfolding of `stateTransitionMatrix`. -/
theorem stateTransitionMatrix_def [Fintype A] (P : A → Matrix S S ℝ) (π : S → A → ℝ) :
    stateTransitionMatrix P π = Matrix.of fun s s' ↦ ∑ a : A, π s a * P a s s' := by
  unfold stateTransitionMatrix
  rfl

/-- Pointwise entry of `stateTransitionMatrix`. -/
@[simp]
theorem stateTransitionMatrix_apply [Fintype A] (P : A → Matrix S S ℝ) (π : S → A → ℝ)
    (s s' : S) :
    stateTransitionMatrix P π s s' = ∑ a : A, π s a * P a s s' := by
  unfold stateTransitionMatrix
  rfl

/-- Entrywise nonnegativity of `stateTransitionMatrix` when action kernels and policy weights are
nonnegative. -/
theorem stateTransitionMatrix_nonneg [Fintype A] {P : A → Matrix S S ℝ} {π : S → A → ℝ}
    (hP : ∀ a s s', 0 ≤ P a s s') (hπ : ∀ s a, 0 ≤ π s a) (s s' : S) :
    0 ≤ stateTransitionMatrix P π s s' :=
  Finset.sum_nonneg fun a _ ↦ mul_nonneg (hπ s a) (hP a s s')

/-- The state transition matrix $P_\pi$ is row-stochastic whenever each $P_a$ is row-stochastic
and $\pi(\cdot \mid s)$ is a probability distribution for each state $s$. -/
theorem isStochasticMatrix_stateTransitionMatrix [Fintype S] [Fintype A]
    {P : A → Matrix S S ℝ} {π : S → A → ℝ}
    (hP : ∀ a, IsStochasticMatrix (P a)) (hπ : ∀ s, IsProbDist (π s)) :
    IsStochasticMatrix (stateTransitionMatrix P π) := by
  refine ⟨stateTransitionMatrix_nonneg (fun a s s' ↦ (hP a).nonneg s s')
    (fun s a ↦ (hπ s).nonneg a), fun s ↦ ?_⟩
  simp only [stateTransitionMatrix_apply]
  rw [Finset.sum_comm]
  have hrowP : ∀ a : A, ∑ s' : S, P a s s' = 1 := fun a ↦ (hP a).row_sum s
  simp_rw [← Finset.mul_sum, hrowP, mul_one]
  exact (hπ s).sum_eq_one

private lemma sum_qTransition_eq_sum_prod [Fintype S] [Fintype A]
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

/-- Transition matrix of the augmented Markov chain $X_k = (s_k, a_k, s_{k+1})$ on
`QTransition S A P π`. -/
def jointTransitionMatrix [DecidableEq S] (P : A → Matrix S S ℝ) (π : S → A → ℝ) :
    Matrix (QTransition S A P π) (QTransition S A P π) ℝ :=
  Matrix.of fun x₁ x₂ ↦
    if x₁.1.2.2 = x₂.1.1 then π x₂.1.1 x₂.1.2.1 * P x₂.1.2.1 x₂.1.1 x₂.1.2.2 else 0

/-- Definitional unfolding of `jointTransitionMatrix`. -/
theorem jointTransitionMatrix_def [DecidableEq S] (P : A → Matrix S S ℝ) (π : S → A → ℝ) :
    jointTransitionMatrix P π =
      Matrix.of fun x₁ x₂ ↦
        if x₁.1.2.2 = x₂.1.1 then π x₂.1.1 x₂.1.2.1 * P x₂.1.2.1 x₂.1.1 x₂.1.2.2 else 0 := by
  unfold jointTransitionMatrix
  rfl

/-- Pointwise entry of `jointTransitionMatrix`. -/
@[simp]
theorem jointTransitionMatrix_apply [DecidableEq S] (P : A → Matrix S S ℝ) (π : S → A → ℝ)
    (x₁ x₂ : QTransition S A P π) :
    jointTransitionMatrix P π x₁ x₂ =
      if x₁.1.2.2 = x₂.1.1 then π x₂.1.1 x₂.1.2.1 * P x₂.1.2.1 x₂.1.1 x₂.1.2.2 else 0 := by
  unfold jointTransitionMatrix
  rfl

/-- Stationary distribution $\mu(s)\pi(a \mid s)P_a(s, s')$ of the augmented chain
$X_k = (s_k, a_k, s_{k+1})$ on `QTransition S A P π`. -/
def jointStationaryDist (P : A → Matrix S S ℝ) (π : S → A → ℝ) (μ : S → ℝ)
    (x : QTransition S A P π) : ℝ :=
  μ x.1.1 * π x.1.1 x.1.2.1 * P x.1.2.1 x.1.1 x.1.2.2

/-- Definitional unfolding of `jointStationaryDist`. -/
theorem jointStationaryDist_def (P : A → Matrix S S ℝ) (π : S → A → ℝ) (μ : S → ℝ)
    (x : QTransition S A P π) :
    jointStationaryDist P π μ x = μ x.1.1 * π x.1.1 x.1.2.1 * P x.1.2.1 x.1.1 x.1.2.2 := by
  unfold jointStationaryDist
  rfl

/-- Pointwise evaluation of `jointStationaryDist`. -/
@[simp]
theorem jointStationaryDist_apply (P : A → Matrix S S ℝ) (π : S → A → ℝ) (μ : S → ℝ)
    (x : QTransition S A P π) :
    jointStationaryDist P π μ x = μ x.1.1 * π x.1.1 x.1.2.1 * P x.1.2.1 x.1.1 x.1.2.2 := by
  unfold jointStationaryDist
  rfl

/-- **$Q$-learning stochastic approximation field**:
$F((s, a, s'), \theta) = \phi(s, a)\bigl(\mathcal{R}(s, a) + \gamma \max_{a' \in \mathcal{A}}
\phi(s', a')^\top \theta - \phi(s, a)^\top \theta\bigr)$. -/
noncomputable def qLearningF [Fintype A] [Nonempty A] {P : A → Matrix S S ℝ} {π : S → A → ℝ}
    (φ : S → A → EuclideanSpace ℝ (Fin d)) (R : S → A → ℝ) (γ : ℝ)
    (x : QTransition S A P π) (θ : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (R x.1.1 x.1.2.1 +
      γ * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ ⟪φ x.1.2.2 a', θ⟫_ℝ) -
      ⟪φ x.1.1 x.1.2.1, θ⟫_ℝ) •
    φ x.1.1 x.1.2.1

/-- Definitional unfolding of `qLearningF`. -/
theorem qLearningF_def [Fintype A] [Nonempty A] {P : A → Matrix S S ℝ} {π : S → A → ℝ}
    (φ : S → A → EuclideanSpace ℝ (Fin d)) (R : S → A → ℝ) (γ : ℝ)
    (x : QTransition S A P π) (θ : EuclideanSpace ℝ (Fin d)) :
    qLearningF φ R γ x θ =
      (R x.1.1 x.1.2.1 +
          γ * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ ⟪φ x.1.2.2 a', θ⟫_ℝ) -
          ⟪φ x.1.1 x.1.2.1, θ⟫_ℝ) •
        φ x.1.1 x.1.2.1 := by
  unfold qLearningF
  rfl

/-- Pointwise evaluation of `qLearningF`. -/
@[simp]
theorem qLearningF_apply [Fintype A] [Nonempty A] {P : A → Matrix S S ℝ} {π : S → A → ℝ}
    (φ : S → A → EuclideanSpace ℝ (Fin d)) (R : S → A → ℝ) (γ : ℝ)
    (x : QTransition S A P π) (θ : EuclideanSpace ℝ (Fin d)) :
    qLearningF φ R γ x θ =
      (R x.1.1 x.1.2.1 +
          γ * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ ⟪φ x.1.2.2 a', θ⟫_ℝ) -
          ⟪φ x.1.1 x.1.2.1, θ⟫_ℝ) •
        φ x.1.1 x.1.2.1 := by
  unfold qLearningF
  rfl

/-- **Stationary mean field for linear $Q$-learning**:
$\bar{F}(\theta) = \mathbb{E}_{\mu_X}[F(X, \theta)]$. -/
noncomputable def qLearningBarF [Fintype S] [Fintype A] [Nonempty A]
    {P : A → Matrix S S ℝ} (φ : S → A → EuclideanSpace ℝ (Fin d)) (R : S → A → ℝ)
    (γ : ℝ) (π : S → A → ℝ) (μ : S → ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ∑ x : QTransition S A P π,
    jointStationaryDist P π μ x • qLearningF (P := P) (π := π) φ R γ x θ

/-- Definitional unfolding of `qLearningBarF`. -/
theorem qLearningBarF_def [Fintype S] [Fintype A] [Nonempty A]
    {P : A → Matrix S S ℝ} (φ : S → A → EuclideanSpace ℝ (Fin d)) (R : S → A → ℝ)
    (γ : ℝ) (π : S → A → ℝ) (μ : S → ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    qLearningBarF (P := P) φ R γ π μ θ =
      ∑ x : QTransition S A P π,
        jointStationaryDist P π μ x • qLearningF (P := P) (π := π) φ R γ x θ := by
  unfold qLearningBarF
  rfl

/-- Pointwise evaluation of `qLearningBarF`. -/
@[simp]
theorem qLearningBarF_apply [Fintype S] [Fintype A] [Nonempty A]
    {P : A → Matrix S S ℝ} (φ : S → A → EuclideanSpace ℝ (Fin d)) (R : S → A → ℝ)
    (γ : ℝ) (π : S → A → ℝ) (μ : S → ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    qLearningBarF (P := P) φ R γ π μ θ =
      ∑ x : QTransition S A P π,
        jointStationaryDist P π μ x • qLearningF (P := P) (π := π) φ R γ x θ := by
  unfold qLearningBarF
  rfl

/-- Equivalence between `qLearningBarF` and `barF` against `probDistMeasure hDist`. -/
theorem qLearningBarF_eq_barF_probDistMeasure [Fintype S] [Fintype A] [Nonempty A]
    {P : A → Matrix S S ℝ} (φ : S → A → EuclideanSpace ℝ (Fin d)) (R : S → A → ℝ)
    (γ : ℝ) (π : S → A → ℝ) {μ : S → ℝ}
    (hDist : IsProbDist (jointStationaryDist P π μ)) (θ : EuclideanSpace ℝ (Fin d)) :
    qLearningBarF (P := P) φ R γ π μ θ =
      barF (qLearningF (P := P) (π := π) φ R γ) (probDistMeasure hDist) θ := by
  rw [qLearningBarF_apply, barF_probDistMeasure]

end QLearningSetup

/-! ### 3. Assumptions 3.1, 3.2 and Behavior-Policy Contraction Equivalence -/

section Assumptions

variable {S A : Type*} {d : ℕ}

/-- Linearly independent and normalized basis functions $\{\phi_i\}_{1 \le i \le d}$ with
$\|\phi(s, a)\| \le 1$ for all $(s, a)$ (Section 3.1). -/
def IsNormalizedLinearlyIndependentFeatures
    (φ : S → A → EuclideanSpace ℝ (Fin d)) : Prop :=
  LinearIndependent ℝ (fun i : Fin d ↦ fun p : S × A ↦ φ p.1 p.2 i) ∧
    ∀ s a, ‖φ s a‖ ≤ 1

/-- Characterization of `IsNormalizedLinearlyIndependentFeatures`. -/
@[simp]
theorem isNormalizedLinearlyIndependentFeatures_iff
    {φ : S → A → EuclideanSpace ℝ (Fin d)} :
    IsNormalizedLinearlyIndependentFeatures φ ↔
      LinearIndependent ℝ (fun i : Fin d ↦ fun p : S × A ↦ φ p.1 p.2 i) ∧
        ∀ s a, ‖φ s a‖ ≤ 1 :=
  Iff.rfl

/-- Linear independence of the feature columns $\{\phi_i\}_{1 \le i \le d}$. -/
theorem IsNormalizedLinearlyIndependentFeatures.linearIndependent
    {φ : S → A → EuclideanSpace ℝ (Fin d)}
    (hφ : IsNormalizedLinearlyIndependentFeatures φ) :
    LinearIndependent ℝ (fun i : Fin d ↦ fun p : S × A ↦ φ p.1 p.2 i) :=
  hφ.1

/-- Feature normalization bound $\|\phi(s, a)\| \le 1$. -/
theorem IsNormalizedLinearlyIndependentFeatures.norm_le
    {φ : S → A → EuclideanSpace ℝ (Fin d)}
    (hφ : IsNormalizedLinearlyIndependentFeatures φ) (s : S) (a : A) :
    ‖φ s a‖ ≤ 1 :=
  hφ.2 s a

/-- **Assumption 3.1**: each action transition matrix $P_a$ is row-stochastic, $\pi(\cdot \mid s)$
is strictly exploratory ($\pi(a \mid s) > 0$), and the induced state chain $P_\pi$ is irreducible
and aperiodic with stationary distribution $\mu$. -/
def IsExploratoryBehaviorPolicy [Fintype S] [DecidableEq S] [Fintype A]
    (P : A → Matrix S S ℝ) (π : S → A → ℝ) (μ : S → ℝ) : Prop :=
  (∀ a, IsStochasticMatrix (P a)) ∧
    (∀ s, IsProbDist (π s)) ∧
    IsIrreducibleAperiodicChain (stateTransitionMatrix P π) μ

/-- Characterization of `IsExploratoryBehaviorPolicy`. -/
@[simp]
theorem isExploratoryBehaviorPolicy_iff [Fintype S] [DecidableEq S] [Fintype A]
    {P : A → Matrix S S ℝ} {π : S → A → ℝ} {μ : S → ℝ} :
    IsExploratoryBehaviorPolicy P π μ ↔
      (∀ a, IsStochasticMatrix (P a)) ∧
        (∀ s, IsProbDist (π s)) ∧
        IsIrreducibleAperiodicChain (stateTransitionMatrix P π) μ :=
  Iff.rfl

/-- **Assumption 3.2 contraction condition**: there exists $\kappa > 0$ such that
$\gamma^2 \mathbb{E}_\mu[\max_a (\phi(s, a)^\top \theta)^2] -
\mathbb{E}_\mu[(\phi(s, a)^\top \theta)^2] \le -\kappa \|\theta\|^2$ for all $\theta$. -/
def HasBehaviorPolicyContraction [Fintype S] [Fintype A] [Nonempty A]
    (φ : S → A → EuclideanSpace ℝ (Fin d)) (γ : ℝ) (π : S → A → ℝ) (μ : S → ℝ)
    (κ : ℝ) : Prop :=
  0 < κ ∧
    ∀ θ : EuclideanSpace ℝ (Fin d),
      γ ^ 2 * ∑ s : S, μ s *
          Finset.univ.sup' Finset.univ_nonempty (fun a ↦ ⟪φ s a, θ⟫_ℝ ^ 2) -
        ∑ s : S, μ s * ∑ a : A, π s a * ⟪φ s a, θ⟫_ℝ ^ 2 ≤
      -κ * ‖θ‖ ^ 2

/-- Characterization of `HasBehaviorPolicyContraction`. -/
@[simp]
theorem hasBehaviorPolicyContraction_iff [Fintype S] [Fintype A] [Nonempty A]
    {φ : S → A → EuclideanSpace ℝ (Fin d)} {γ : ℝ} {π : S → A → ℝ} {μ : S → ℝ} {κ : ℝ} :
    HasBehaviorPolicyContraction φ γ π μ κ ↔
      0 < κ ∧
        ∀ θ : EuclideanSpace ℝ (Fin d),
          γ ^ 2 * ∑ s : S, μ s *
              Finset.univ.sup' Finset.univ_nonempty (fun a ↦ ⟪φ s a, θ⟫_ℝ ^ 2) -
            ∑ s : S, μ s * ∑ a : A, π s a * ⟪φ s a, θ⟫_ℝ ^ 2 ≤
          -κ * ‖θ‖ ^ 2 :=
  Iff.rfl

/-- **Strict behavior-policy contraction condition (Section 3.3)**:
$\gamma^2 \mathbb{E}_\mu[\max_a (\phi(s, a)^\top \theta)^2] <
\mathbb{E}_\mu[(\phi(s, a)^\top \theta)^2]$ for all $\theta \ne 0$. -/
def HasStrictBehaviorPolicyContraction [Fintype S] [Fintype A] [Nonempty A]
    (φ : S → A → EuclideanSpace ℝ (Fin d)) (γ : ℝ) (π : S → A → ℝ) (μ : S → ℝ) :
    Prop :=
  ∀ θ : EuclideanSpace ℝ (Fin d), θ ≠ 0 →
    γ ^ 2 * ∑ s : S, μ s *
        Finset.univ.sup' Finset.univ_nonempty (fun a ↦ ⟪φ s a, θ⟫_ℝ ^ 2) <
      ∑ s : S, μ s * ∑ a : A, π s a * ⟪φ s a, θ⟫_ℝ ^ 2

/-- Characterization of `HasStrictBehaviorPolicyContraction`. -/
@[simp]
theorem hasStrictBehaviorPolicyContraction_iff [Fintype S] [Fintype A] [Nonempty A]
    {φ : S → A → EuclideanSpace ℝ (Fin d)} {γ : ℝ} {π : S → A → ℝ} {μ : S → ℝ} :
    HasStrictBehaviorPolicyContraction φ γ π μ ↔
      ∀ θ : EuclideanSpace ℝ (Fin d), θ ≠ 0 →
        γ ^ 2 * ∑ s : S, μ s *
            Finset.univ.sup' Finset.univ_nonempty (fun a ↦ ⟪φ s a, θ⟫_ℝ ^ 2) <
          ∑ s : S, μ s * ∑ a : A, π s a * ⟪φ s a, θ⟫_ℝ ^ 2 :=
  Iff.rfl

/-- **Equivalence of contraction conditions (Section 3.3)**:
there exists $\kappa > 0$ satisfying `HasBehaviorPolicyContraction` if and only if
`HasStrictBehaviorPolicyContraction` holds, proved via the Weierstrass extreme value theorem on
the unit sphere $\{\theta \in \mathbb{R}^d : \|\theta\| = 1\}$. -/
theorem exists_hasBehaviorPolicyContraction_iff_strict [Fintype S] [Fintype A] [Nonempty A]
    (φ : S → A → EuclideanSpace ℝ (Fin d)) (γ : ℝ) (π : S → A → ℝ) (μ : S → ℝ) :
    (∃ κ, HasBehaviorPolicyContraction φ γ π μ κ) ↔
      HasStrictBehaviorPolicyContraction φ γ π μ := by
  let G : EuclideanSpace ℝ (Fin d) → ℝ := fun θ ↦
    γ ^ 2 * ∑ s : S, μ s *
        Finset.univ.sup' Finset.univ_nonempty (fun a ↦ ⟪φ s a, θ⟫_ℝ ^ 2) -
      ∑ s : S, μ s * ∑ a : A, π s a * ⟪φ s a, θ⟫_ℝ ^ 2
  have hG_smul : ∀ (c : ℝ) (θ : EuclideanSpace ℝ (Fin d)), G (c • θ) = c ^ 2 * G θ := by
    intro c θ
    have hsup : ∀ s : S,
        Finset.univ.sup' Finset.univ_nonempty (fun a ↦ ⟪φ s a, c • θ⟫_ℝ ^ 2) =
          c ^ 2 * Finset.univ.sup' Finset.univ_nonempty (fun a ↦ ⟪φ s a, θ⟫_ℝ ^ 2) := by
      intro s
      have heq : (fun a ↦ ⟪φ s a, c • θ⟫_ℝ ^ 2) = fun a ↦ c ^ 2 * ⟪φ s a, θ⟫_ℝ ^ 2 := by
        ext a
        rw [inner_smul_right, mul_pow]
      rw [heq, sup'_mul_nonneg Finset.univ_nonempty (sq_nonneg c)]
    have h1 :
        (∑ s : S, μ s *
            (c ^ 2 * Finset.univ.sup' Finset.univ_nonempty (fun a ↦ ⟪φ s a, θ⟫_ℝ ^ 2))) =
          c ^ 2 * ∑ s : S, μ s *
            Finset.univ.sup' Finset.univ_nonempty (fun a ↦ ⟪φ s a, θ⟫_ℝ ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ by ring
    have h2 :
        (∑ s : S, μ s * ∑ a : A, π s a * (c ^ 2 * ⟪φ s a, θ⟫_ℝ ^ 2)) =
        c ^ 2 * ∑ s : S, μ s * ∑ a : A, π s a * ⟪φ s a, θ⟫_ℝ ^ 2 := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
    dsimp only [G]
    simp_rw [hsup, inner_smul_right, mul_pow]
    rw [h1, h2]
    ring
  constructor
  · rintro ⟨κ, hκ_pos, hκ_bound⟩ θ hθ
    have hnorm_pos : 0 < ‖θ‖ := norm_pos_iff.mpr hθ
    have hneg : -κ * ‖θ‖ ^ 2 < 0 :=
      mul_neg_of_neg_of_pos (neg_lt_zero.mpr hκ_pos) (sq_pos_of_pos hnorm_pos)
    linarith [hκ_bound θ]
  · intro hStrict
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · refine ⟨1, zero_lt_one, fun θ ↦ ?_⟩
      have hθ0 : θ = 0 := Subsingleton.elim θ 0
      subst hθ0
      simp
    · have hG_cont : Continuous G := by
        dsimp only [G]
        refine Continuous.sub ?_ ?_
        · refine continuous_const.mul (continuous_sum_finset _ fun s _ ↦ ?_)
          refine continuous_const.mul (continuous_sup' Finset.univ_nonempty fun a _ ↦ ?_)
          exact ((innerSL ℝ (φ s a)).continuous).pow 2
        · refine continuous_sum_finset _ fun s _ ↦ continuous_const.mul ?_
          refine continuous_sum_finset _ fun a _ ↦ continuous_const.mul ?_
          exact ((innerSL ℝ (φ s a)).continuous).pow 2
      have hS_ne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1).Nonempty := by
        refine ⟨EuclideanSpace.single ⟨0, hd⟩ 1, ?_⟩
        simp
      obtain ⟨θ₀, hθ₀_mem, hθ₀_max⟩ :=
        (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).exists_isMaxOn
          hS_ne hG_cont.continuousOn
      have hθ₀_norm : ‖θ₀‖ = 1 := by simpa using hθ₀_mem
      have hθ₀_ne : θ₀ ≠ 0 := by
        intro h0
        simp [h0] at hθ₀_norm
      have hG_neg : G θ₀ < 0 := by
        dsimp only [G]
        linarith [hStrict θ₀ hθ₀_ne]
      refine ⟨-G θ₀, neg_pos.mpr hG_neg, fun θ ↦ ?_⟩
      rcases eq_or_ne θ 0 with rfl | hθ
      · simp [G]
      · have hnorm_pos : 0 < ‖θ‖ := norm_pos_iff.mpr hθ
        let u : EuclideanSpace ℝ (Fin d) := ‖θ‖⁻¹ • θ
        have hu_mem : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
          simp [u, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
        have hu_le : G u ≤ G θ₀ := hθ₀_max hu_mem
        have hθ_eq : θ = ‖θ‖ • u := by
          simp [u, smul_smul, mul_inv_cancel₀ hnorm_pos.ne']
        have hGθ : G θ = ‖θ‖ ^ 2 * G u := by
          conv_lhs => rw [hθ_eq]
          exact hG_smul ‖θ‖ u
        have hmul : ‖θ‖ ^ 2 * G u ≤ ‖θ‖ ^ 2 * G θ₀ :=
          mul_le_mul_of_nonneg_left hu_le (sq_nonneg _)
        dsimp only [G] at hGθ hmul ⊢
        linarith

end Assumptions

/-! ### 4. Proposition 3.1: Verification of SA Hypotheses for Linear $Q$-Learning -/

section Proposition31

variable {S A : Type*} {d : ℕ}

private lemma jointTransitionMatrix_nonneg [DecidableEq S]
    {P : A → Matrix S S ℝ} {π : S → A → ℝ}
    (hP : ∀ a s s', 0 ≤ P a s s') (hπ : ∀ s a, 0 ≤ π s a)
    (x₁ x₂ : QTransition S A P π) :
    0 ≤ jointTransitionMatrix P π x₁ x₂ := by
  simp only [jointTransitionMatrix_apply]
  split_ifs
  · exact mul_nonneg (hπ _ _) (hP _ _ _)
  · exact le_rfl

private lemma isStochasticMatrix_jointTransitionMatrix
    [Fintype S] [DecidableEq S] [Fintype A]
    {P : A → Matrix S S ℝ} {π : S → A → ℝ}
    (hP : ∀ a, IsStochasticMatrix (P a)) (hπ : ∀ s, IsProbDist (π s)) :
    IsStochasticMatrix (jointTransitionMatrix P π) := by
  refine ⟨jointTransitionMatrix_nonneg (fun a s s' ↦ (hP a).nonneg s s')
    (fun s a ↦ (hπ s).nonneg a), fun x₁ ↦ ?_⟩
  simp only [jointTransitionMatrix_apply]
  rw [sum_qTransition_eq_sum_prod
    (fun z ↦ if x₁.1.2.2 = z.1 then π z.1 z.2.1 * P z.2.1 z.1 z.2.2 else 0) ?_]
  · rw [Finset.sum_eq_single x₁.1.2.2]
    · simp only [↓reduceIte]
      have hrowP : ∀ a : A, ∑ s' : S, P a x₁.1.2.2 s' = 1 := fun a ↦ (hP a).row_sum x₁.1.2.2
      simp_rw [← Finset.mul_sum, hrowP, mul_one]
      exact (hπ x₁.1.2.2).sum_eq_one
    · intro s _ hs
      simp [Ne.symm hs]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  · intro z hz
    split_ifs with heq
    · have h0 : π z.1 z.2.1 ≤ 0 ∨ P z.2.1 z.1 z.2.2 ≤ 0 := by
        by_contra! hpos
        exact hz hpos
      rcases h0 with h1 | h2
      · rw [le_antisymm h1 ((hπ z.1).nonneg z.2.1), zero_mul]
      · rw [le_antisymm h2 ((hP z.2.1).nonneg z.1 z.2.2), mul_zero]
    · rfl

private lemma jointStationaryDist_isProbDist
    [Fintype S] [Fintype A]
    {P : A → Matrix S S ℝ} {π : S → A → ℝ} {μ : S → ℝ}
    (hP : ∀ a, IsStochasticMatrix (P a)) (hπ : ∀ s, IsProbDist (π s)) (hμ : IsProbDist μ) :
    IsProbDist (jointStationaryDist P π μ) := by
  refine ⟨fun x ↦ mul_nonneg (mul_nonneg (hμ.nonneg _) ((hπ _).nonneg _)) ((hP _).nonneg _ _), ?_⟩
  simp only [jointStationaryDist_apply]
  rw [sum_qTransition_eq_sum_prod (fun z ↦ μ z.1 * π z.1 z.2.1 * P z.2.1 z.1 z.2.2) ?_]
  · refine (Finset.sum_congr rfl fun s _ ↦ ?_).trans hμ.sum_eq_one
    have ha : ∀ a : A, (∑ s' : S, μ s * π s a * P a s s') = μ s * π s a := fun a ↦ by
      rw [← Finset.mul_sum, (hP a).row_sum s, mul_one]
    simp_rw [ha, ← Finset.mul_sum, (hπ s).sum_eq_one, mul_one]
  · intro z hz
    have h0 : π z.1 z.2.1 ≤ 0 ∨ P z.2.1 z.1 z.2.2 ≤ 0 := by
      by_contra! hpos
      exact hz hpos
    rcases h0 with h1 | h2
    · rw [le_antisymm h1 ((hπ z.1).nonneg z.2.1), mul_zero, zero_mul]
    · rw [le_antisymm h2 ((hP z.2.1).nonneg z.1 z.2.2), mul_zero]

private lemma jointStationaryDist_isStationaryMeasure
    [Fintype S] [DecidableEq S] [Fintype A]
    {P : A → Matrix S S ℝ} {π : S → A → ℝ} {μ : S → ℝ}
    (hP : ∀ a, IsStochasticMatrix (P a)) (hπ : ∀ s, IsProbDist (π s))
    (hstat : IsStationaryMeasure (stateTransitionMatrix P π) μ) :
    IsStationaryMeasure (jointTransitionMatrix P π) (jointStationaryDist P π μ) := by
  rw [isStationaryMeasure_iff] at hstat ⊢
  ext x₂
  simp only [vecMul, dotProduct, jointStationaryDist_apply, jointTransitionMatrix_apply]
  rw [sum_qTransition_eq_sum_prod
    (fun z ↦ (μ z.1 * π z.1 z.2.1 * P z.2.1 z.1 z.2.2) *
      (if z.2.2 = x₂.1.1 then π x₂.1.1 x₂.1.2.1 * P x₂.1.2.1 x₂.1.1 x₂.1.2.2 else 0)) ?_]
  · have hinner : ∀ s a,
        (∑ s' : S, (μ s * π s a * P a s s') *
          (if s' = x₂.1.1 then π x₂.1.1 x₂.1.2.1 * P x₂.1.2.1 x₂.1.1 x₂.1.2.2 else 0)) =
        (μ s * π s a * P a s x₂.1.1) * (π x₂.1.1 x₂.1.2.1 * P x₂.1.2.1 x₂.1.1 x₂.1.2.2) := by
      intro s a
      rw [Finset.sum_eq_single x₂.1.1]
      · simp
      · intro s' _ hs'
        simp [hs']
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    simp_rw [hinner, ← Finset.sum_mul, mul_assoc, ← Finset.mul_sum]
    have hrow : (∑ s : S, μ s * ∑ a : A, π s a * P a s x₂.1.1) = μ x₂.1.1 := by
      simpa [vecMul, dotProduct, stateTransitionMatrix_apply] using congr_fun hstat x₂.1.1
    rw [hrow]
  · intro z hz
    have h0 : π z.1 z.2.1 ≤ 0 ∨ P z.2.1 z.1 z.2.2 ≤ 0 := by
      by_contra! hpos
      exact hz hpos
    rcases h0 with h1 | h2
    · rw [le_antisymm h1 ((hπ z.1).nonneg z.2.1), mul_zero, zero_mul, zero_mul]
    · rw [le_antisymm h2 ((hP z.2.1).nonneg z.1 z.2.2), mul_zero, zero_mul]

private lemma jointTransitionMatrix_pow_succ
    [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    {P : A → Matrix S S ℝ} {π : S → A → ℝ}
    (hP : ∀ a, IsStochasticMatrix (P a)) (hπ : ∀ s, IsProbDist (π s))
    (k : ℕ) (x₁ x₂ : QTransition S A P π) :
    ((jointTransitionMatrix P π) ^ (k + 1)) x₁ x₂ =
      ((stateTransitionMatrix P π) ^ k) x₁.1.2.2 x₂.1.1 *
        (π x₂.1.1 x₂.1.2.1 * P x₂.1.2.1 x₂.1.1 x₂.1.2.2) := by
  induction k generalizing x₁ x₂ with
  | zero =>
    rw [zero_add, pow_one, pow_zero, jointTransitionMatrix_apply, Matrix.one_apply]
    by_cases h : x₁.1.2.2 = x₂.1.1 <;> simp [h]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih, jointTransitionMatrix_apply]
    rw [sum_qTransition_eq_sum_prod
      (fun z ↦ (((stateTransitionMatrix P π) ^ k) x₁.1.2.2 z.1 *
        (π z.1 z.2.1 * P z.2.1 z.1 z.2.2)) *
        (if z.2.2 = x₂.1.1 then π x₂.1.1 x₂.1.2.1 * P x₂.1.2.1 x₂.1.1 x₂.1.2.2 else 0)) ?_]
    · have hinner : ∀ s a,
          (∑ s' : S, (((stateTransitionMatrix P π) ^ k) x₁.1.2.2 s *
            (π s a * P a s s')) *
            (if s' = x₂.1.1 then π x₂.1.1 x₂.1.2.1 * P x₂.1.2.1 x₂.1.1 x₂.1.2.2 else 0)) =
          (((stateTransitionMatrix P π) ^ k) x₁.1.2.2 s * (π s a * P a s x₂.1.1)) *
            (π x₂.1.1 x₂.1.2.1 * P x₂.1.2.1 x₂.1.1 x₂.1.2.2) := by
        intro s a
        rw [Finset.sum_eq_single x₂.1.1]
        · simp
        · intro s' _ hs'
          simp [hs']
        · intro hnot
          exact absurd (Finset.mem_univ _) hnot
      simp_rw [hinner, ← Finset.sum_mul]
      congr 1
      simp_rw [← Finset.mul_sum]
      rw [pow_succ, Matrix.mul_apply]
      rfl
    · intro z hz
      have h0 : π z.1 z.2.1 ≤ 0 ∨ P z.2.1 z.1 z.2.2 ≤ 0 := by
        by_contra! hpos
        exact hz hpos
      rcases h0 with h1 | h2
      · rw [le_antisymm h1 ((hπ z.1).nonneg z.2.1), zero_mul, mul_zero, zero_mul]
      · rw [le_antisymm h2 ((hP z.2.1).nonneg z.1 z.2.2), mul_zero, mul_zero, zero_mul]

/-- **Proposition 3.1 (1)**: under Assumption 3.1, the augmented Markov chain
$X_k = (s_k, a_k, s_{k+1})$ with transition matrix `jointTransitionMatrix` is irreducible and
aperiodic with stationary distribution `jointStationaryDist`. -/
theorem jointChain_isIrreducibleAperiodic
    [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    {P : A → Matrix S S ℝ} {π : S → A → ℝ} {μ : S → ℝ}
    (hMC : IsExploratoryBehaviorPolicy P π μ) :
    IsIrreducibleAperiodicChain (jointTransitionMatrix P π) (jointStationaryDist P π μ) := by
  obtain ⟨hP, hπ, hChain⟩ := hMC
  have hStoch := isStochasticMatrix_jointTransitionMatrix hP hπ
  have hDist := jointStationaryDist_isProbDist hP hπ hChain.2.2.2.1
  have hStat := jointStationaryDist_isStationaryMeasure hP hπ hChain.2.2.2.2
  obtain ⟨m, hm_pos, hm_all⟩ := hChain.isPrimitive.exists_pos_pow
  have hPrim : (jointTransitionMatrix P π).IsPrimitive := by
    refine ⟨hStoch.nonneg, m + 1, Nat.succ_pos m, fun x₁ x₂ ↦ ?_⟩
    rw [jointTransitionMatrix_pow_succ hP hπ m x₁ x₂]
    exact mul_pos (hm_all x₁.1.2.2 x₂.1.1) (mul_pos x₂.2.1 x₂.2.2)
  refine ⟨hStoch, hPrim.isIrreducible, ?_, hDist, hStat⟩
  exact ((isPrimitive_iff_isIrreducible_and_isAperiodic _).mp hPrim).2

/-- **Exact 1-step total variation inheritance (Proposition 3.1 (1))**: for every starting
augmented state $x = (s, a, s') \in \mathcal{X}$ and $k \ge 0$, the $(k + 1)$-step total variation
distance of the augmented Markov chain equals the $k$-step total variation distance of the state
chain $\{S_k\}$ from $s'$. -/
theorem jointTransitionMatrix_tvDistVec_pow_succ_eq
    [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    {P : A → Matrix S S ℝ} {π : S → A → ℝ} {μ : S → ℝ}
    (hP : ∀ a, IsStochasticMatrix (P a)) (hπ : ∀ s, IsProbDist (π s))
    (k : ℕ) (x : QTransition S A P π) :
    tvDistVec (((jointTransitionMatrix P π) ^ (k + 1)) x) (jointStationaryDist P π μ) =
      tvDistVec (((stateTransitionMatrix P π) ^ k) x.1.2.2) μ := by
  rw [tvDistVec_apply, tvDistVec_apply]
  congr 1
  have hfn : ∀ y : QTransition S A P π,
      |((jointTransitionMatrix P π) ^ (k + 1)) x y - jointStationaryDist P π μ y| =
        |((stateTransitionMatrix P π) ^ k) x.1.2.2 y.1.1 - μ y.1.1| *
          (π y.1.1 y.1.2.1 * P y.1.2.1 y.1.1 y.1.2.2) := by
    intro y
    rw [jointTransitionMatrix_pow_succ hP hπ k x y, jointStationaryDist_apply]
    have hnn : 0 ≤ π y.1.1 y.1.2.1 * P y.1.2.1 y.1.1 y.1.2.2 :=
      mul_nonneg ((hπ _).nonneg _) ((hP _).nonneg _ _)
    calc |((stateTransitionMatrix P π) ^ k) x.1.2.2 y.1.1 *
            (π y.1.1 y.1.2.1 * P y.1.2.1 y.1.1 y.1.2.2) -
          μ y.1.1 * π y.1.1 y.1.2.1 * P y.1.2.1 y.1.1 y.1.2.2|
        = |(((stateTransitionMatrix P π) ^ k) x.1.2.2 y.1.1 - μ y.1.1) *
            (π y.1.1 y.1.2.1 * P y.1.2.1 y.1.1 y.1.2.2)| := by ring_nf
      _ = |((stateTransitionMatrix P π) ^ k) x.1.2.2 y.1.1 - μ y.1.1| *
            |π y.1.1 y.1.2.1 * P y.1.2.1 y.1.1 y.1.2.2| := abs_mul _ _
      _ = |((stateTransitionMatrix P π) ^ k) x.1.2.2 y.1.1 - μ y.1.1| *
            (π y.1.1 y.1.2.1 * P y.1.2.1 y.1.1 y.1.2.2) := by rw [abs_of_nonneg hnn]
  simp_rw [hfn]
  rw [sum_qTransition_eq_sum_prod (fun z ↦
    |((stateTransitionMatrix P π) ^ k) x.1.2.2 z.1 - μ z.1| *
      (π z.1 z.2.1 * P z.2.1 z.1 z.2.2)) ?_]
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    have ha : ∀ a : A, (∑ s' : S,
        |((stateTransitionMatrix P π) ^ k) x.1.2.2 s - μ s| * (π s a * P a s s')) =
        |((stateTransitionMatrix P π) ^ k) x.1.2.2 s - μ s| * π s a := fun a ↦ by
      simp_rw [← mul_assoc, ← Finset.mul_sum, (hP a).row_sum s, mul_one]
    simp_rw [ha, ← Finset.mul_sum, (hπ s).sum_eq_one, mul_one]
  · intro z hz
    have h0 : π z.1 z.2.1 ≤ 0 ∨ P z.2.1 z.1 z.2.2 ≤ 0 := by
      by_contra! hpos
      exact hz hpos
    rcases h0 with h1 | h2
    · rw [le_antisymm h1 ((hπ z.1).nonneg z.2.1), zero_mul, mul_zero]
    · rw [le_antisymm h2 ((hP z.2.1).nonneg z.1 z.2.2), mul_zero, mul_zero]

/-- **Geometric mixing inheritance (Proposition 3.1 (1))**: if the state Markov chain
$\{S_k\}$ satisfies $\max_{s \in \mathcal{S}} \|P_\pi^k(s, \cdot) - \mu_S\|_{\mathrm{TV}}
\le C' (\rho')^k$, then the augmented chain $\{X_k\}$ satisfies the shifted geometric bound
$\max_{x \in \mathcal{X}} \|P_X^{k+1}(x, \cdot) - \mu_X\|_{\mathrm{TV}} \le C' (\rho')^k$
with the same constants $(C', \rho')$. -/
theorem jointTransitionMatrix_tvDistVec_succ_le
    [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    {P : A → Matrix S S ℝ} {π : S → A → ℝ} {μ : S → ℝ}
    (hMC : IsExploratoryBehaviorPolicy P π μ)
    {C' ρ' : ℝ}
    (hS_mix : ∀ k s, tvDistVec (((stateTransitionMatrix P π) ^ k) s) μ ≤ C' * ρ' ^ k)
    (k : ℕ) (x : QTransition S A P π) :
    tvDistVec (((jointTransitionMatrix P π) ^ (k + 1)) x) (jointStationaryDist P π μ) ≤
      C' * ρ' ^ k := by
  rw [jointTransitionMatrix_tvDistVec_pow_succ_eq hMC.1 hMC.2.1 k x]
  exact hS_mix k x.1.2.2

/-- **Proposition 3.1 (2)**: under normalized features and $\mathcal{R}(s, a) \in [0, r_{\max}]$,
the $Q$-learning operator $F(x, \theta)$ is uniformly $M$-Lipschitz in $\theta$ with
$M = 1 + \gamma + r_{\max}$ and satisfies $\max_{x \in \mathcal{X}} \|F(x, 0)\| \le M$. -/
theorem qLearningF_isUniformLipschitz [Fintype A] [Nonempty A]
    {P : A → Matrix S S ℝ} {π : S → A → ℝ}
    {φ : S → A → EuclideanSpace ℝ (Fin d)} {R : S → A → ℝ} {γ rMax : ℝ}
    (hφ : IsNormalizedLinearlyIndependentFeatures φ) (hγ : 0 < γ) (hrMax : 0 ≤ rMax)
    (hR : ∀ s a, 0 ≤ R s a ∧ R s a ≤ rMax) :
    IsUniformLipschitzSA (qLearningF (P := P) (π := π) φ R γ) (1 + γ + rMax) := by
  refine ⟨by linarith, fun _ ↦ Measurable.of_discrete, fun x θ₁ θ₂ ↦ ?_, fun x ↦ ?_⟩
  · set s := x.1.1
    set a := x.1.2.1
    set s' := x.1.2.2
    have hdiff : qLearningF (P := P) (π := π) φ R γ x θ₁ -
        qLearningF (P := P) (π := π) φ R γ x θ₂ =
        (γ * (Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ ⟪φ s' a', θ₁⟫_ℝ) -
            Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ ⟪φ s' a', θ₂⟫_ℝ)) -
          ⟪φ s a, θ₁ - θ₂⟫_ℝ) • φ s a := by
      simp only [qLearningF_apply, ← sub_smul, inner_sub_right]
      congr 1
      ring
    rw [hdiff, norm_smul, Real.norm_eq_abs]
    have hsup_bound :
        |Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ ⟪φ s' a', θ₁⟫_ℝ) -
          Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ ⟪φ s' a', θ₂⟫_ℝ)| ≤
        ‖θ₁ - θ₂‖ := by
      refine (abs_sup'_sub_sup'_le Finset.univ_nonempty _ _).trans ?_
      refine Finset.sup'_le Finset.univ_nonempty _ fun a' _ ↦ ?_
      rw [← inner_sub_right]
      calc |⟪φ s' a', θ₁ - θ₂⟫_ℝ| ≤ ‖φ s' a'‖ * ‖θ₁ - θ₂‖ := abs_real_inner_le_norm _ _
        _ ≤ 1 * ‖θ₁ - θ₂‖ := mul_le_mul_of_nonneg_right (hφ.norm_le s' a') (norm_nonneg _)
        _ = ‖θ₁ - θ₂‖ := one_mul _
    have hcur_bound : |⟪φ s a, θ₁ - θ₂⟫_ℝ| ≤ ‖θ₁ - θ₂‖ := by
      calc |⟪φ s a, θ₁ - θ₂⟫_ℝ| ≤ ‖φ s a‖ * ‖θ₁ - θ₂‖ := abs_real_inner_le_norm _ _
        _ ≤ 1 * ‖θ₁ - θ₂‖ := mul_le_mul_of_nonneg_right (hφ.norm_le s a) (norm_nonneg _)
        _ = ‖θ₁ - θ₂‖ := one_mul _
    have hscalar :
        |γ * (Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ ⟪φ s' a', θ₁⟫_ℝ) -
            Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ ⟪φ s' a', θ₂⟫_ℝ)) -
          ⟪φ s a, θ₁ - θ₂⟫_ℝ| ≤
        (1 + γ + rMax) * ‖θ₁ - θ₂‖ := by
      calc |γ * (Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ ⟪φ s' a', θ₁⟫_ℝ) -
              Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ ⟪φ s' a', θ₂⟫_ℝ)) -
            ⟪φ s a, θ₁ - θ₂⟫_ℝ|
          ≤ |γ * (Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ ⟪φ s' a', θ₁⟫_ℝ) -
              Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ ⟪φ s' a', θ₂⟫_ℝ))| +
            |⟪φ s a, θ₁ - θ₂⟫_ℝ| := abs_sub _ _
        _ = γ * |Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ ⟪φ s' a', θ₁⟫_ℝ) -
              Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ ⟪φ s' a', θ₂⟫_ℝ)| +
            |⟪φ s a, θ₁ - θ₂⟫_ℝ| := by
              rw [abs_mul, abs_of_pos hγ]
        _ ≤ γ * ‖θ₁ - θ₂‖ + ‖θ₁ - θ₂‖ :=
              add_le_add (mul_le_mul_of_nonneg_left hsup_bound hγ.le) hcur_bound
        _ = (1 + γ) * ‖θ₁ - θ₂‖ := by ring
        _ ≤ (1 + γ + rMax) * ‖θ₁ - θ₂‖ :=
              mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    calc |γ * (Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ ⟪φ s' a', θ₁⟫_ℝ) -
            Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ ⟪φ s' a', θ₂⟫_ℝ)) -
          ⟪φ s a, θ₁ - θ₂⟫_ℝ| * ‖φ s a‖
        ≤ ((1 + γ + rMax) * ‖θ₁ - θ₂‖) * 1 :=
          mul_le_mul hscalar (hφ.norm_le s a) (norm_nonneg _)
            (mul_nonneg (by linarith) (norm_nonneg _))
      _ = (1 + γ + rMax) * ‖θ₁ - θ₂‖ := mul_one _
  · have hzero : qLearningF (P := P) (π := π) φ R γ x 0 =
        R x.1.1 x.1.2.1 • φ x.1.1 x.1.2.1 := by
      simp [qLearningF_apply]
    rw [hzero, norm_smul, Real.norm_of_nonneg (hR x.1.1 x.1.2.1).1]
    calc R x.1.1 x.1.2.1 * ‖φ x.1.1 x.1.2.1‖
        ≤ rMax * 1 := mul_le_mul (hR x.1.1 x.1.2.1).2 (hφ.norm_le x.1.1 x.1.2.1)
          (norm_nonneg _) hrMax
      _ = rMax := mul_one _
      _ ≤ 1 + γ + rMax := by linarith

/-- **Proposition 3.1 (3)**: under Assumptions 3.1–3.2, if
$\theta^*$ is the unique solution to $\bar{F}(\theta^*) = 0$, then the stationary mean field
$\bar{F}$ is exponentially dissipative at $\theta^*$ with parameter $\alpha = \kappa / 2$. -/
theorem qLearningBarF_isExponentiallyDissipative
    [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    {P : A → Matrix S S ℝ} {φ : S → A → EuclideanSpace ℝ (Fin d)} {R : S → A → ℝ}
    {γ κ : ℝ} {π : S → A → ℝ} {μ : S → ℝ} {θStar : EuclideanSpace ℝ (Fin d)}
    (hMC : IsExploratoryBehaviorPolicy P π μ)
    (hκ : HasBehaviorPolicyContraction φ γ π μ κ)
    (hγ : 0 < γ)
    (hθStar : qLearningBarF (P := P) φ R γ π μ θStar = 0)
    (hUniq : ∀ θ, qLearningBarF (P := P) φ R γ π μ θ = 0 → θ = θStar) :
    IsExponentiallyDissipativeSA (qLearningBarF (P := P) φ R γ π μ) θStar (κ / 2) := by
  classical
  obtain ⟨hP, hπ, hChain⟩ := hMC
  have hμ := hChain.2.2.2.1
  have hstat := hChain.2.2.2.2
  rw [isStationaryMeasure_iff] at hstat
  refine ⟨half_pos hκ.1, hθStar, hUniq, fun θ ↦ ?_⟩
  let Δ : EuclideanSpace ℝ (Fin d) := θ - θStar
  let w : S × A × S → ℝ := fun z ↦ μ z.1 * π z.1 z.2.1 * P z.2.1 z.1 z.2.2
  have hw_nonneg : ∀ z : S × A × S, 0 ≤ w z := fun z ↦
    mul_nonneg (mul_nonneg (hμ.nonneg z.1) ((hπ z.1).nonneg z.2.1)) ((hP z.2.1).nonneg z.1 z.2.2)
  have hw_zero : ∀ z : S × A × S, ¬(0 < π z.1 z.2.1 ∧ 0 < P z.2.1 z.1 z.2.2) → w z = 0 := by
    intro z hz
    have h0 : π z.1 z.2.1 ≤ 0 ∨ P z.2.1 z.1 z.2.2 ≤ 0 := by
      by_contra! hpos
      exact hz hpos
    rcases h0 with h1 | h2
    · simp [w, le_antisymm h1 ((hπ z.1).nonneg z.2.1)]
    · simp [w, le_antisymm h2 ((hP z.2.1).nonneg z.1 z.2.2)]
  have hdiff_barF :
      qLearningBarF (P := P) φ R γ π μ θ - qLearningBarF (P := P) φ R γ π μ θStar =
        ∑ s : S, ∑ a : A, ∑ s' : S,
          w (s, a, s') •
            ((γ * (Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ ⟪φ s' a', θ⟫_ℝ) -
                Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ ⟪φ s' a', θStar⟫_ℝ)) -
              ⟪φ s a, Δ⟫_ℝ) • φ s a) := by
    rw [qLearningBarF_apply, qLearningBarF_apply, ← Finset.sum_sub_distrib]
    have hterm_eq : ∀ x : QTransition S A P π,
        jointStationaryDist P π μ x • qLearningF (P := P) (π := π) φ R γ x θ -
          jointStationaryDist P π μ x • qLearningF (P := P) (π := π) φ R γ x θStar =
        w x.1 •
          ((γ * (Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ ⟪φ x.1.2.2 a', θ⟫_ℝ) -
              Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ ⟪φ x.1.2.2 a', θStar⟫_ℝ)) -
            ⟪φ x.1.1 x.1.2.1, Δ⟫_ℝ) • φ x.1.1 x.1.2.1) := by
      intro x
      simp only [jointStationaryDist_apply, qLearningF_apply, w, Δ, ← smul_sub, ← sub_smul,
        inner_sub_right]
      congr 2
      ring
    simp_rw [hterm_eq]
    exact sum_qTransition_eq_sum_prod
      (fun z ↦ w z •
        ((γ * (Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ ⟪φ z.2.2 a', θ⟫_ℝ) -
            Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ ⟪φ z.2.2 a', θStar⟫_ℝ)) -
          ⟪φ z.1 z.2.1, Δ⟫_ℝ) • φ z.1 z.2.1))
      fun z hz ↦ by rw [hw_zero z hz, zero_smul]
  have hinner_eq :
      ⟪Δ, qLearningBarF (P := P) φ R γ π μ θ⟫_ℝ =
        ∑ s : S, ∑ a : A, ∑ s' : S,
          w (s, a, s') *
            (γ * (Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ ⟪φ s' a', θ⟫_ℝ) -
                Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ ⟪φ s' a', θStar⟫_ℝ)) *
              ⟪φ s a, Δ⟫_ℝ - ⟪φ s a, Δ⟫_ℝ ^ 2) := by
    have hsub0 : qLearningBarF (P := P) φ R γ π μ θ =
        qLearningBarF (P := P) φ R γ π μ θ - qLearningBarF (P := P) φ R γ π μ θStar := by
      rw [hθStar, sub_zero]
    rw [hsub0, hdiff_barF]
    simp only [inner_sum, inner_smul_right, real_inner_comm Δ]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦
      Finset.sum_congr rfl fun s' _ ↦ ?_
    ring
  have hterm_le : ∀ s a s',
      w (s, a, s') *
        (γ * (Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ ⟪φ s' a', θ⟫_ℝ) -
            Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ ⟪φ s' a', θStar⟫_ℝ)) *
          ⟪φ s a, Δ⟫_ℝ - ⟪φ s a, Δ⟫_ℝ ^ 2) ≤
      γ * (w (s, a, s') * |⟪φ s a, Δ⟫_ℝ| *
        Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ |⟪φ s' a', Δ⟫_ℝ|)) -
        w (s, a, s') * ⟪φ s a, Δ⟫_ℝ ^ 2 := by
    intro s a s'
    have hsup_diff :
        |Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ ⟪φ s' a', θ⟫_ℝ) -
          Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ ⟪φ s' a', θStar⟫_ℝ)| ≤
        Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ |⟪φ s' a', Δ⟫_ℝ|) := by
      refine (abs_sup'_sub_sup'_le Finset.univ_nonempty _ _).trans_eq ?_
      congr 1
      ext a'
      rw [← inner_sub_right (φ s' a') θ θStar]
    have hprod_le :
        (Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ ⟪φ s' a', θ⟫_ℝ) -
            Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ ⟪φ s' a', θStar⟫_ℝ)) *
          ⟪φ s a, Δ⟫_ℝ ≤
        |⟪φ s a, Δ⟫_ℝ| * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ |⟪φ s' a', Δ⟫_ℝ|) := by
      calc (Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ ⟪φ s' a', θ⟫_ℝ) -
              Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ ⟪φ s' a', θStar⟫_ℝ)) *
            ⟪φ s a, Δ⟫_ℝ
          ≤ |(Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ ⟪φ s' a', θ⟫_ℝ) -
                Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ ⟪φ s' a', θStar⟫_ℝ)) *
              ⟪φ s a, Δ⟫_ℝ| := le_abs_self _
        _ = |Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ ⟪φ s' a', θ⟫_ℝ) -
              Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ ⟪φ s' a', θStar⟫_ℝ)| *
            |⟪φ s a, Δ⟫_ℝ| := abs_mul _ _
        _ ≤ Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ |⟪φ s' a', Δ⟫_ℝ|) *
            |⟪φ s a, Δ⟫_ℝ| :=
              mul_le_mul_of_nonneg_right hsup_diff (abs_nonneg _)
        _ = |⟪φ s a, Δ⟫_ℝ| * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ |⟪φ s' a', Δ⟫_ℝ|) :=
              mul_comm _ _
    have h1 := mul_le_mul_of_nonneg_left hprod_le (mul_nonneg (hw_nonneg (s, a, s')) hγ.le)
    linarith
  let A2 : ℝ := ∑ s : S, μ s * ∑ a : A, π s a * ⟪φ s a, Δ⟫_ℝ ^ 2
  let B2 : ℝ := ∑ s : S, μ s *
    Finset.univ.sup' Finset.univ_nonempty (fun a ↦ ⟪φ s a, Δ⟫_ℝ ^ 2)
  have hA2_eq :
      (∑ s : S, ∑ a : A, ∑ s' : S, w (s, a, s') * ⟪φ s a, Δ⟫_ℝ ^ 2) = A2 := by
    have hinner : ∀ (s : S) (a : A),
        (∑ s' : S, w (s, a, s') * ⟪φ s a, Δ⟫_ℝ ^ 2) = μ s * (π s a * ⟪φ s a, Δ⟫_ℝ ^ 2) := by
      intro s a
      have h1 : (∑ s' : S, w (s, a, s') * ⟪φ s a, Δ⟫_ℝ ^ 2) =
          (μ s * π s a * ⟪φ s a, Δ⟫_ℝ ^ 2) * ∑ s' : S, P a s s' := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s' _ ↦ by dsimp only [w]; ring
      rw [h1, (hP a).row_sum s]
      ring
    dsimp only [A2]
    simp_rw [hinner, ← Finset.mul_sum]
  have hB2_eq :
      (∑ s : S, ∑ a : A, ∑ s' : S,
        w (s, a, s') * (Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ |⟪φ s' a', Δ⟫_ℝ|)) ^ 2) =
      B2 := by
    simp_rw [sq_sup'_abs_eq_sup'_sq Finset.univ_nonempty]
    have hswap' :
        (∑ s : S, ∑ a : A, ∑ s' : S,
          w (s, a, s') * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ ⟪φ s' a', Δ⟫_ℝ ^ 2)) =
        ∑ s' : S, (∑ s : S, μ s * ∑ a : A, π s a * P a s s') *
          Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ ⟪φ s' a', Δ⟫_ℝ ^ 2) := by
      calc (∑ s : S, ∑ a : A, ∑ s' : S,
              w (s, a, s') * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ ⟪φ s' a', Δ⟫_ℝ ^ 2))
          = ∑ s : S, ∑ s' : S, ∑ a : A,
              w (s, a, s') * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ ⟪φ s' a', Δ⟫_ℝ ^ 2) :=
            Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm
        _ = ∑ s' : S, ∑ s : S, ∑ a : A,
              w (s, a, s') * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ ⟪φ s' a', Δ⟫_ℝ ^ 2) :=
            Finset.sum_comm
        _ = ∑ s' : S, (∑ s : S, μ s * ∑ a : A, π s a * P a s s') *
              Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ ⟪φ s' a', Δ⟫_ℝ ^ 2) := by
            refine Finset.sum_congr rfl fun s' _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ ↦ by dsimp only [w]; ring
    rw [hswap']
    dsimp only [B2]
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    have hrow : (∑ s : S, μ s * ∑ a : A, π s a * P a s s') = μ s' := by
      simpa [vecMul, dotProduct, stateTransitionMatrix_apply] using congr_fun hstat s'
    rw [hrow]
  have hA2_nonneg : 0 ≤ A2 := by
    rw [← hA2_eq]
    exact Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun s' _ ↦
      mul_nonneg (hw_nonneg (s, a, s')) (sq_nonneg _)
  have hB2_nonneg : 0 ≤ B2 := by
    rw [← hB2_eq]
    exact Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun s' _ ↦
      mul_nonneg (hw_nonneg (s, a, s')) (sq_nonneg _)
  let f : S × A × S → ℝ := fun u ↦ √(w u) * |⟪φ u.1 u.2.1, Δ⟫_ℝ|
  let g : S × A × S → ℝ := fun u ↦
    √(w u) * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ |⟪φ u.2.2 a', Δ⟫_ℝ|)
  have hfg_sum :
      (∑ s : S, ∑ a : A, ∑ s' : S,
        w (s, a, s') * |⟪φ s a, Δ⟫_ℝ| *
          Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ |⟪φ s' a', Δ⟫_ℝ|)) =
      ∑ u : S × A × S, f u * g u := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun s' _ ↦ ?_
    dsimp only [f, g]
    have hsq : √(w (s, a, s')) * √(w (s, a, s')) = w (s, a, s') :=
      Real.mul_self_sqrt (hw_nonneg (s, a, s'))
    calc w (s, a, s') * |⟪φ s a, Δ⟫_ℝ| *
            Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ |⟪φ s' a', Δ⟫_ℝ|)
        = (√(w (s, a, s')) * √(w (s, a, s'))) * |⟪φ s a, Δ⟫_ℝ| *
            Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ |⟪φ s' a', Δ⟫_ℝ|) := by rw [hsq]
      _ = (√(w (s, a, s')) * |⟪φ s a, Δ⟫_ℝ|) *
            (√(w (s, a, s')) *
              Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ |⟪φ s' a', Δ⟫_ℝ|)) := by ring
  have hf2_sum : (∑ u : S × A × S, f u ^ 2) = A2 := by
    rw [← hA2_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun s' _ ↦ ?_
    dsimp only [f]
    rw [mul_pow, Real.sq_sqrt (hw_nonneg (s, a, s')), sq_abs]
  have hg2_sum : (∑ u : S × A × S, g u ^ 2) = B2 := by
    rw [← hB2_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun s' _ ↦ ?_
    dsimp only [g]
    rw [mul_pow, Real.sq_sqrt (hw_nonneg (s, a, s'))]
  have hcs : ∑ u : S × A × S, f u * g u ≤ √A2 * √B2 := by
    have hsq_le : (∑ u : S × A × S, f u * g u) ^ 2 ≤ (√A2 * √B2) ^ 2 := by
      calc (∑ u : S × A × S, f u * g u) ^ 2
          ≤ (∑ u : S × A × S, f u ^ 2) * (∑ u : S × A × S, g u ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
        _ = A2 * B2 := by rw [hf2_sum, hg2_sum]
        _ = (√A2 * √B2) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hA2_nonneg, Real.sq_sqrt hB2_nonneg]
    exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      hsq_le
  have hsum_le :
      ⟪Δ, qLearningBarF (P := P) φ R γ π μ θ⟫_ℝ ≤ γ * (√A2 * √B2) - A2 := by
    rw [hinner_eq]
    calc (∑ s : S, ∑ a : A, ∑ s' : S,
            w (s, a, s') *
              (γ * (Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ ⟪φ s' a', θ⟫_ℝ) -
                  Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ ⟪φ s' a', θStar⟫_ℝ)) *
                ⟪φ s a, Δ⟫_ℝ - ⟪φ s a, Δ⟫_ℝ ^ 2))
        ≤ ∑ s : S, ∑ a : A, ∑ s' : S,
            (γ * (w (s, a, s') * |⟪φ s a, Δ⟫_ℝ| *
              Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ |⟪φ s' a', Δ⟫_ℝ|)) -
              w (s, a, s') * ⟪φ s a, Δ⟫_ℝ ^ 2) :=
          Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun a _ ↦
            Finset.sum_le_sum fun s' _ ↦ hterm_le s a s'
      _ = γ * (∑ s : S, ∑ a : A, ∑ s' : S,
            w (s, a, s') * |⟪φ s a, Δ⟫_ℝ| *
              Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ |⟪φ s' a', Δ⟫_ℝ|)) -
          (∑ s : S, ∑ a : A, ∑ s' : S, w (s, a, s') * ⟪φ s a, Δ⟫_ℝ ^ 2) := by
          simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = γ * (∑ u : S × A × S, f u * g u) - A2 := by rw [hfg_sum, hA2_eq]
      _ ≤ γ * (√A2 * √B2) - A2 :=
          sub_le_sub_right (mul_le_mul_of_nonneg_left hcs hγ.le) A2
  have hsq_A : √A2 ^ 2 = A2 := Real.sq_sqrt hA2_nonneg
  have hsq_B : √B2 ^ 2 = B2 := Real.sq_sqrt hB2_nonneg
  have hcontr : γ ^ 2 * B2 - A2 ≤ -κ * ‖Δ‖ ^ 2 := hκ.2 Δ
  have hnonneg_sq : 0 ≤ (γ * √B2 - √A2) ^ 2 := sq_nonneg _
  have hhalf : γ * (√A2 * √B2) - A2 ≤ (γ ^ 2 * B2 - A2) / 2 := by
    nlinarith
  linarith

end Proposition31

end Papers.arxiv_1905_11425

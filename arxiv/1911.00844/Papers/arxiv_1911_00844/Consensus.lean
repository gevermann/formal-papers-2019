module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vyacheslav Kungurtsev, "Distributed
   Stochastic Nonsmooth Nonconvex Optimization", arXiv:1911.00844v1,
   https://arxiv.org/abs/1911.00844. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.StochasticConsensus
public import PaperLib.Probability.StochasticApproximation.StepSize

/-!
# Algorithm 1, Mean Iterate Update, and Consensus Convergence (`arXiv:1911.00844v1`)

Formalization of the distributed stochastic subgradient iteration (Algorithm 1), the mean iterate
recurrence, and deterministic and almost-sure consensus convergence (Lemma 1) for
symmetric row-sum-one mixing matrices `W` on `PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m))`.

## Main declarations

* `algoStep`, `algoStep_def`, `algoStep_apply`, `algoStep_eq_self_add_erase`,
  `algoStep_apply_eq_self_add_erase`, `algoStep_apply_neighbor`: single iteration of the
  distributed subgradient update `(W ⊗ I_m)(x - γ • y)` and its componentwise/neighbor-sum forms.
* `IsAlgoTrajectory`, `isAlgoTrajectory_def`, `isAlgoTrajectory_iff`: deterministic trajectory
  predicate `∀ k, x (k + 1) = algoStep W (γ k) (x k) (y k)`.
* `agentMean_eq_inv_smul_sum`, `agentMean_algoStep`, `agentMean_algo_succ`,
  `agentMean_algo_succ_sum`, `IsAlgoTrajectory.agentMean_succ`: exact network-mean update identity
  `agentMean (x (k + 1)) = agentMean (x k) - γ k • agentMean (y k)`.
* `disagreementSpectralRadius_eq_paper_beta`, `disagreementCoord_eq_zero_of_const_init`,
  `apply_eq_agentMean_of_const_init`: eigenvalue-radius bridge and identical-initialization
  consensus properties.
* `tendsto_consensus_of_algo_norm`, `tendsto_consensus_of_algo`,
  `tendsto_consensus_of_algo_robbinsMonro`, `IsAlgoTrajectory.tendsto_consensus`,
  `tendsto_consensus_of_eigenvalues_algo`: deterministic consensus convergence of disagreement
  coordinates and agentwise deviations `‖agentMean (x k) - x k i‖ → 0`.
* `ae_tendsto_disagreement_and_consensus_of_algo`, `ae_tendsto_consensus_of_algo`,
  `forall_tendsto_consensus_of_uniform_algo`, `ae_tendsto_consensus_of_uniform_algo`,
  `ae_tendsto_consensus_of_ae_uniform_algo`, `ae_tendsto_consensus_of_eigenvalues_algo`,
  `ae_tendsto_consensus_of_algo_init`: almost-sure consensus under realization bounds and
  Robbins–Monro step sizes, together with identical-initialization and eigenvalue-radius forms.
* `finThreeCycleAvgMatrix_algo_consensus`, `exists_finThreeCycleAvgMatrix_algo_consensus`:
  concrete 3-agent non-vacuity and inhabited-trajectory witnesses.

## Source correspondence

Corresponds to `main.tex`:
* `ll. 141–163` (Assumption 1): symmetric doubly stochastic mixing matrix `W` with
  disagreement spectral radius bound `β < 1` (`disagreementSpectralRadius_eq_paper_beta`,
  `ae_tendsto_consensus_of_eigenvalues_algo`).
* `ll. 275–297` (Algorithm 1, Eqs. (4)–(5)): `algoStep`, `algoStep_apply`,
  `algoStep_eq_self_add_erase`, `algoStep_apply_neighbor`, `IsAlgoTrajectory`.
* `ll. 300–307` (Assumption 4) & `l. 180` (Assumption 2):
  `ProbabilityTheory.IsRobbinsMonroStepSize γ` and bounded-realization subgradients `‖y k ω i‖ ≤ B`.
* `ll. 357–360`, `390–395` (Eq. (8)): `agentMean_eq_inv_smul_sum`, `agentMean_algoStep`,
  `agentMean_algo_succ`, `agentMean_algo_succ_sum`.
* `ll. 370–379` (Lemma 1): `tendsto_consensus_of_algo`,
  `ae_tendsto_consensus_of_algo`, `ae_tendsto_consensus_of_uniform_algo`.

## Formalization Notes

This module formalizes the mathematically repaired forms of Eqs. (4)–(5) and Eq. (8) (see
`README.md`, `## Formalization Notes`, for full details):
* In Eq. (4) (`l. 285`) and Eq. (5) (`l. 296`), each neighbor term uses `y_{(j)}^ν`
  rather than `y_{(i)}^ν`, and the mixing operator is the doubly stochastic symmetric matrix `W`
  rather than `I_n - W`.
* In Eq. (8) (`ll. 359, 392–393`), the agent mean carries the normalizing factor `1 / n`
  (rather than unnormalized `1_n 1_nᵀ ⊗ I_m` or `1 / m`) and the step-size factor `γ^k`.
-/

@[expose] public section

namespace Papers.arxiv_1911_00844

open Filter MeasureTheory
open scoped InnerProductSpace Matrix Topology

/-! ### 1. Algorithm 1 Step, Trajectory Relation, and Mean Iterate Update -/

section AlgorithmStep

/-- Single step of the distributed stochastic subgradient algorithm: applies the Kronecker lift
`W ⊗ I_m` of the mixing matrix `W` to `x - γ • y` on
`PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m))`. -/
noncomputable def algoStep {n m : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ)
    (x y : PiLp 2 fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)) :
    PiLp 2 fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m) :=
  Matrix.kronIdMap W (x - γ • y)

/-- Definitional expansion of `algoStep` via `Matrix.kronIdMap`. -/
theorem algoStep_def {n m : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ)
    (x y : PiLp 2 fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)) :
    algoStep W γ x y = Matrix.kronIdMap W (x - γ • y) := rfl

/-- Componentwise expansion of `algoStep` at agent `i` as a weighted sum over all agents `j`. -/
@[simp, grind =]
theorem algoStep_apply {n m : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ)
    (x y : PiLp 2 fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)) (i : Fin n) :
    algoStep W γ x y i = ∑ j : Fin n, W i j • (x j - γ • y j) := by
  simp only [algoStep_def, Matrix.kronIdMap_apply, PiLp.sub_apply, PiLp.smul_apply]

/-- Self-plus-neighbor decomposition of `algoStep` in `PiLp 2`. -/
theorem algoStep_eq_self_add_erase {n m : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ)
    (x y : PiLp 2 fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)) :
    algoStep W γ x y =
      WithLp.toLp 2 (fun i : Fin n ↦
        W i i • (x i - γ • y i) +
          ∑ j ∈ Finset.univ.erase i, W i j • (x j - γ • y j)) := by
  ext i
  rw [algoStep_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]

/-- Componentwise self-plus-neighbor decomposition of `algoStep` at agent `i`. -/
theorem algoStep_apply_eq_self_add_erase {n m : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ)
    (x y : PiLp 2 fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)) (i : Fin n) :
    algoStep W γ x y i =
      W i i • (x i - γ • y i) + ∑ j ∈ Finset.univ.erase i, W i j • (x j - γ • y j) := by
  rw [algoStep_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]

/-- Neighbor-set expansion of `algoStep` at agent `i` when off-diagonal weights outside `N i`
vanish. -/
theorem algoStep_apply_neighbor {n m : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ)
    (x y : PiLp 2 fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m))
    (N : Fin n → Finset (Fin n)) (i : Fin n) (hi : i ∉ N i)
    (hzero : ∀ j ≠ i, j ∉ N i → W i j = 0) :
    algoStep W γ x y i =
      W i i • (x i - γ • y i) + ∑ j ∈ N i, W i j • (x j - γ • y j) := by
  rw [algoStep_apply_eq_self_add_erase]
  congr 1
  symm
  refine Finset.sum_subset (Finset.subset_erase.mpr ⟨Finset.subset_univ _, hi⟩) ?_
  intro j hj hjN
  rw [Finset.mem_erase] at hj
  rw [hzero j hj.1 hjN, zero_smul]

/-- Trajectory predicate stating that `x` evolves from step sizes `γ` and subgradient estimates
`y` according to `algoStep` with mixing matrix `W`. -/
def IsAlgoTrajectory {n m : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (γ : ℕ → ℝ)
    (x y : ℕ → PiLp 2 fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ k : ℕ, x (k + 1) = algoStep W (γ k) (x k) (y k)

/-- Definitional expansion of `IsAlgoTrajectory`. -/
theorem isAlgoTrajectory_def {n m : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (γ : ℕ → ℝ)
    (x y : ℕ → PiLp 2 fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)) :
    IsAlgoTrajectory W γ x y ↔ ∀ k : ℕ, x (k + 1) = algoStep W (γ k) (x k) (y k) :=
  Iff.rfl

/-- Characterization of `IsAlgoTrajectory`. -/
@[simp, grind =]
theorem isAlgoTrajectory_iff {n m : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (γ : ℕ → ℝ)
    (x y : ℕ → PiLp 2 fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)) :
    IsAlgoTrajectory W γ x y ↔ ∀ k : ℕ, x (k + 1) = algoStep W (γ k) (x k) (y k) :=
  Iff.rfl

/-- Explicit `1 / n` sum expression for `Matrix.agentMean` over `Fin n`. -/
theorem agentMean_eq_inv_smul_sum {n m : ℕ}
    (z : PiLp 2 fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)) :
    Matrix.agentMean z = (n : ℝ)⁻¹ • ∑ i : Fin n, z i := by
  simp [Matrix.agentMean_apply]

/-- Mean preservation for a single step `algoStep`: for symmetric row-sum-one `W`,
`Matrix.agentMean (algoStep W γ x y) = Matrix.agentMean x - γ • Matrix.agentMean y`. -/
theorem agentMean_algoStep {n m : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsHermitian)
    (hW1 : W *ᵥ (fun _ ↦ 1) = fun _ ↦ 1) (γ : ℝ)
    (x y : PiLp 2 fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)) :
    Matrix.agentMean (algoStep W γ x y) = Matrix.agentMean x - γ • Matrix.agentMean y := by
  rw [algoStep_def, Matrix.agentMean_kronIdMap_of_rowSum hW hW1]
  simp only [Matrix.agentMean_apply, PiLp.sub_apply, PiLp.smul_apply, Finset.sum_sub_distrib,
    ← Finset.smul_sum, smul_sub, smul_comm _ γ]

/-- Mean iterate recurrence along any step `x (k + 1) = algoStep W (γ k) (x k) (y k)`. -/
theorem agentMean_algo_succ {n m : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsHermitian)
    (hW1 : W *ᵥ (fun _ ↦ 1) = fun _ ↦ 1) {γ : ℕ → ℝ}
    {x y : ℕ → PiLp 2 fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)} {k : ℕ}
    (hx : x (k + 1) = algoStep W (γ k) (x k) (y k)) :
    Matrix.agentMean (x (k + 1)) = Matrix.agentMean (x k) - γ k • Matrix.agentMean (y k) := by
  rw [hx, agentMean_algoStep hW hW1]

/-- Expanded mean iterate recurrence with `(n : ℝ)⁻¹ • ∑ i : Fin n, y k i`. -/
theorem agentMean_algo_succ_sum {n m : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsHermitian)
    (hW1 : W *ᵥ (fun _ ↦ 1) = fun _ ↦ 1) {γ : ℕ → ℝ}
    {x y : ℕ → PiLp 2 fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)} {k : ℕ}
    (hx : x (k + 1) = algoStep W (γ k) (x k) (y k)) :
    Matrix.agentMean (x (k + 1)) =
      Matrix.agentMean (x k) - γ k • ((n : ℝ)⁻¹ • ∑ i : Fin n, y k i) := by
  rw [agentMean_algo_succ hW hW1 hx, agentMean_eq_inv_smul_sum (y k)]

/-- Mean iterate recurrence along an `IsAlgoTrajectory`. -/
theorem IsAlgoTrajectory.agentMean_succ {n m : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsHermitian) (hW1 : W *ᵥ (fun _ ↦ 1) = fun _ ↦ 1) {γ : ℕ → ℝ}
    {x y : ℕ → PiLp 2 fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)}
    (hx : IsAlgoTrajectory W γ x y) (k : ℕ) :
    Matrix.agentMean (x (k + 1)) = Matrix.agentMean (x k) - γ k • Matrix.agentMean (y k) :=
  agentMean_algo_succ hW hW1 (hx k)

end AlgorithmStep

/-! ### 2. Spectral-Radius Bridge and Initialization Helpers -/

section Helpers

private lemma norm_piLp_le_sqrt_mul {n m : ℕ} {B : ℝ}
    (v : PiLp 2 fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)) (hv : ∀ i : Fin n, ‖v i‖ ≤ B) :
    ‖v‖ ≤ Real.sqrt n * B := by
  cases Nat.eq_zero_or_pos n with
  | inl hn =>
    subst hn
    have hv0 : ‖v‖ = 0 := by
      have hsq : ‖v‖ ^ 2 = 0 := by
        rw [PiLp.norm_sq_eq_of_L2]
        simp
      exact sq_eq_zero_iff.mp hsq
    simp [hv0]
  | inr hn =>
    have hB : 0 ≤ B := (norm_nonneg (v ⟨0, hn⟩)).trans (hv ⟨0, hn⟩)
    have hsq : ‖v‖ ^ 2 ≤ (Real.sqrt n * B) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      calc ∑ i : Fin n, ‖v i‖ ^ 2
          ≤ ∑ _ : Fin n, B ^ 2 := Finset.sum_le_sum fun i _ ↦
              pow_le_pow_left₀ (norm_nonneg _) (hv i) 2
        _ = (n : ℝ) * B ^ 2 := by simp
    exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg n) hB)

/-- For a nonnegative symmetric row-sum-one `n × n` matrix (`1 < n`), `disagreementSpectralRadius`
equals `max |λ₁(W)| |λ_{n-1}(W)|` in nonincreasing eigenvalue order `hW.eigenvalues₀`. -/
theorem disagreementSpectralRadius_eq_paper_beta {n : ℕ} (hn : 1 < n) {κ : Type*} [Fintype κ]
    [DecidableEq κ] {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsHermitian)
    (hW_nn : ∀ i j, 0 ≤ W i j) (hW1 : W *ᵥ (fun _ ↦ 1) = fun _ ↦ 1)
    {R : Matrix (Fin n) κ ℝ} (hR : Matrix.IsDisagreementBasis R) :
    Matrix.disagreementSpectralRadius W R hW =
      max |hW.eigenvalues₀ ⟨1, by rw [Fintype.card_fin]; exact hn⟩|
        |hW.eigenvalues₀ ⟨n - 1, by rw [Fintype.card_fin]; omega⟩| := by
  have hle : ∀ i : Fin n, hW.eigenvalues i ≤ 1 := fun i ↦
    (abs_le.mp (Matrix.abs_eigenvalues_le_one_of_nonneg_rowSum hW hW_nn hW1 i)).2
  convert Matrix.disagreementSpectralRadius_eq_max_abs_eigenvalues₀
    (by rw [Fintype.card_fin]; exact hn) hW hW1 hR hle; simp

/-- Identical agent initialization implies vanishing initial disagreement coordinates. -/
theorem disagreementCoord_eq_zero_of_const_init {n m : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {R : Matrix (Fin n) κ ℝ} (hR : Matrix.IsDisagreementBasis R)
    {x₀ : PiLp 2 fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)} (hconst : ∀ i j, x₀ i = x₀ j) :
    Matrix.disagreementCoord R x₀ = 0 := by
  cases Nat.eq_zero_or_pos n with
  | inl hn =>
    subst hn
    ext k
    simp [Matrix.disagreementCoord_apply]
  | inr hn =>
    ext k
    have hrow : ∀ i : Fin n, x₀ i = x₀ ⟨0, hn⟩ := fun i ↦ hconst i ⟨0, hn⟩
    simp only [Matrix.disagreementCoord_apply, hrow, ← Finset.sum_smul,
      hR.col_sum_eq_zero k, zero_smul, PiLp.zero_apply]

/-- When `0 < n`, identical agent initialization implies every agent equals `Matrix.agentMean`. -/
theorem apply_eq_agentMean_of_const_init {n m : ℕ} (hn : 0 < n)
    {x₀ : PiLp 2 fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)} (hconst : ∀ i j, x₀ i = x₀ j)
    (i : Fin n) : x₀ i = Matrix.agentMean x₀ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let z : EuclideanSpace ℝ (Fin m) := x₀ ⟨0, hn⟩
  have hx₀ : x₀ = WithLp.toLp 2 (fun _ : Fin n ↦ z) := by
    ext j m_idx
    exact congrArg (fun v ↦ v m_idx) (hconst j ⟨0, hn⟩)
  rw [hx₀, Matrix.agentMean_replicate]

end Helpers

/-! ### 3. Deterministic Consensus Convergence -/

section DeterministicConsensus

/-- Deterministic consensus convergence from stacked perturbation bounds `‖y k‖ ≤ B`,
nonnegative vanishing step sizes `γ k → 0`, and `disagreementSpectralRadius W R hW ≤ β < 1`. -/
theorem tendsto_consensus_of_algo_norm {n m : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsHermitian)
    (hW1 : W *ᵥ (fun _ ↦ 1) = fun _ ↦ 1) {R : Matrix (Fin n) κ ℝ}
    (hR : Matrix.IsDisagreementBasis R) {β B : ℝ} (hβ : β < 1)
    (hspec : Matrix.disagreementSpectralRadius W R hW ≤ β) {γ : ℕ → ℝ} (hγ₀ : ∀ k, 0 ≤ γ k)
    (hγ_lim : Tendsto γ atTop (𝓝 0))
    {x y : ℕ → PiLp 2 fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)}
    (hx : ∀ k, x (k + 1) = algoStep W (γ k) (x k) (y k)) (hy : ∀ k, ‖y k‖ ≤ B) :
    Tendsto (fun k ↦ ‖Matrix.disagreementCoord R (x k)‖) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun k ↦ ‖Matrix.agentMean (x k) - x k i‖) atTop (𝓝 0) := by
  have hx' : ∀ k, x (k + 1) = Matrix.kronIdMap W (x k - γ k • y k) := fun k ↦ by
    rw [hx k, algoStep_def]
  obtain ⟨hdis, hagent⟩ :=
    Matrix.tendsto_disagreement_zero_of_perturbed_averaging hW hW1 hR hβ hspec hγ₀ hγ_lim hx' hy
  refine ⟨hdis, fun i ↦ ?_⟩
  have hnorm := tendsto_zero_iff_norm_tendsto_zero.mp (hagent i)
  exact hnorm.congr fun k ↦ norm_sub_rev (x k i) (Matrix.agentMean (x k))

/-- Deterministic consensus convergence from agentwise subgradient bounds `∀ k i, ‖y k i‖ ≤ B`,
nonnegative vanishing step sizes `γ k → 0`, and `disagreementSpectralRadius W R hW ≤ β < 1`. -/
theorem tendsto_consensus_of_algo {n m : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsHermitian)
    (hW1 : W *ᵥ (fun _ ↦ 1) = fun _ ↦ 1) {R : Matrix (Fin n) κ ℝ}
    (hR : Matrix.IsDisagreementBasis R) {β B : ℝ} (hβ : β < 1)
    (hspec : Matrix.disagreementSpectralRadius W R hW ≤ β) {γ : ℕ → ℝ} (hγ₀ : ∀ k, 0 ≤ γ k)
    (hγ_lim : Tendsto γ atTop (𝓝 0))
    {x y : ℕ → PiLp 2 fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)}
    (hx : ∀ k, x (k + 1) = algoStep W (γ k) (x k) (y k)) (hy : ∀ k i, ‖y k i‖ ≤ B) :
    Tendsto (fun k ↦ ‖Matrix.disagreementCoord R (x k)‖) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun k ↦ ‖Matrix.agentMean (x k) - x k i‖) atTop (𝓝 0) :=
  tendsto_consensus_of_algo_norm hW hW1 hR hβ hspec hγ₀ hγ_lim hx
    fun k ↦ norm_piLp_le_sqrt_mul (y k) (hy k)

/-- Deterministic consensus convergence under Robbins–Monro step sizes and agentwise bounds
`∀ k i, ‖y k i‖ ≤ B`. -/
theorem tendsto_consensus_of_algo_robbinsMonro {n m : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsHermitian)
    (hW1 : W *ᵥ (fun _ ↦ 1) = fun _ ↦ 1) {R : Matrix (Fin n) κ ℝ}
    (hR : Matrix.IsDisagreementBasis R) {β B : ℝ} (hβ : β < 1)
    (hspec : Matrix.disagreementSpectralRadius W R hW ≤ β) {γ : ℕ → ℝ}
    (hγ : ProbabilityTheory.IsRobbinsMonroStepSize γ)
    {x y : ℕ → PiLp 2 fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)}
    (hx : ∀ k, x (k + 1) = algoStep W (γ k) (x k) (y k)) (hy : ∀ k i, ‖y k i‖ ≤ B) :
    Tendsto (fun k ↦ ‖Matrix.disagreementCoord R (x k)‖) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun k ↦ ‖Matrix.agentMean (x k) - x k i‖) atTop (𝓝 0) :=
  tendsto_consensus_of_algo hW hW1 hR hβ hspec hγ.nonneg hγ.tendsto_zero hx hy

/-- Deterministic consensus convergence along an `IsAlgoTrajectory` with Robbins–Monro step
sizes and agentwise subgradient bounds. -/
theorem IsAlgoTrajectory.tendsto_consensus {n m : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {W : Matrix (Fin n) (Fin n) ℝ} {γ : ℕ → ℝ}
    {x y : ℕ → PiLp 2 fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)}
    (hx : IsAlgoTrajectory W γ x y) (hW : W.IsHermitian)
    (hW1 : W *ᵥ (fun _ ↦ 1) = fun _ ↦ 1) {R : Matrix (Fin n) κ ℝ}
    (hR : Matrix.IsDisagreementBasis R) {β B : ℝ} (hβ : β < 1)
    (hspec : Matrix.disagreementSpectralRadius W R hW ≤ β)
    (hγ : ProbabilityTheory.IsRobbinsMonroStepSize γ) (hy : ∀ k i, ‖y k i‖ ≤ B) :
    Tendsto (fun k ↦ ‖Matrix.disagreementCoord R (x k)‖) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun k ↦ ‖Matrix.agentMean (x k) - x k i‖) atTop (𝓝 0) :=
  tendsto_consensus_of_algo_robbinsMonro hW hW1 hR hβ hspec hγ hx hy

/-- Basis-free deterministic consensus convergence for nonnegative symmetric row-sum-one `W`
(`1 < n`) satisfying `max |λ₁(W)| |λ_{n-1}(W)| < 1`. -/
theorem tendsto_consensus_of_eigenvalues_algo {n m : ℕ} (hn : 1 < n)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsHermitian) (hW_nn : ∀ i j, 0 ≤ W i j)
    (hW1 : W *ᵥ (fun _ ↦ 1) = fun _ ↦ 1)
    (hβ : max |hW.eigenvalues₀ ⟨1, by rw [Fintype.card_fin]; exact hn⟩|
      |hW.eigenvalues₀ ⟨n - 1, by rw [Fintype.card_fin]; omega⟩| < 1)
    {γ : ℕ → ℝ} (hγ : ProbabilityTheory.IsRobbinsMonroStepSize γ)
    {x y : ℕ → PiLp 2 fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)}
    (hx : ∀ k, x (k + 1) = algoStep W (γ k) (x k) (y k)) {B : ℝ} (hy : ∀ k i, ‖y k i‖ ≤ B) :
    ∀ i, Tendsto (fun k ↦ ‖Matrix.agentMean (x k) - x k i‖) atTop (𝓝 0) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨R, hR⟩ := Matrix.exists_isDisagreementBasis_fin n
  have hspec : Matrix.disagreementSpectralRadius W R hW =
      max |hW.eigenvalues₀ ⟨1, by rw [Fintype.card_fin]; exact hn⟩|
        |hW.eigenvalues₀ ⟨n - 1, by rw [Fintype.card_fin]; omega⟩| :=
    disagreementSpectralRadius_eq_paper_beta hn hW hW_nn hW1 hR
  exact (tendsto_consensus_of_algo_robbinsMonro hW hW1 hR hβ hspec.le hγ hx hy).2

end DeterministicConsensus

/-! ### 4. Almost-Sure Stochastic Consensus Convergence -/

section StochasticConsensus

/-- Almost-sure disagreement and agentwise consensus convergence for stochastic iterates under
`∀ᵐ ω ∂μ, ∃ B : ℝ, ∀ k i, ‖y k ω i‖ ≤ B` and Robbins–Monro step sizes. -/
theorem ae_tendsto_disagreement_and_consensus_of_algo {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n m : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsHermitian)
    (hW1 : W *ᵥ (fun _ ↦ 1) = fun _ ↦ 1) {R : Matrix (Fin n) κ ℝ}
    (hR : Matrix.IsDisagreementBasis R) {β : ℝ} (hβ : β < 1)
    (hspec : Matrix.disagreementSpectralRadius W R hW ≤ β) {γ : ℕ → ℝ}
    (hγ : ProbabilityTheory.IsRobbinsMonroStepSize γ)
    {x y : ℕ → Ω → PiLp 2 fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)}
    (hx : ∀ k ω, x (k + 1) ω = algoStep W (γ k) (x k ω) (y k ω))
    (hae : ∀ᵐ ω ∂μ, ∃ B : ℝ, ∀ k i, ‖y k ω i‖ ≤ B) :
    ∀ᵐ ω ∂μ, Tendsto (fun k ↦ ‖Matrix.disagreementCoord R (x k ω)‖) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun k ↦ ‖Matrix.agentMean (x k ω) - x k ω i‖) atTop (𝓝 0) :=
  hae.mono fun ω ⟨_, hB⟩ ↦
    tendsto_consensus_of_algo_robbinsMonro hW hW1 hR hβ hspec hγ (fun k ↦ hx k ω) hB

/-- Almost-sure agentwise consensus convergence `∀ᵐ ω ∂μ, ∀ i, ‖agentMean (x k ω) - x k ω i‖ → 0`
under `∀ᵐ ω ∂μ, ∃ B : ℝ, ∀ k i, ‖y k ω i‖ ≤ B` and Robbins–Monro step sizes. -/
theorem ae_tendsto_consensus_of_algo {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n m : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsHermitian)
    (hW1 : W *ᵥ (fun _ ↦ 1) = fun _ ↦ 1) {R : Matrix (Fin n) κ ℝ}
    (hR : Matrix.IsDisagreementBasis R) {β : ℝ} (hβ : β < 1)
    (hspec : Matrix.disagreementSpectralRadius W R hW ≤ β) {γ : ℕ → ℝ}
    (hγ : ProbabilityTheory.IsRobbinsMonroStepSize γ)
    {x y : ℕ → Ω → PiLp 2 fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)}
    (hx : ∀ k ω, x (k + 1) ω = algoStep W (γ k) (x k ω) (y k ω))
    (hae : ∀ᵐ ω ∂μ, ∃ B : ℝ, ∀ k i, ‖y k ω i‖ ≤ B) :
    ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun k ↦ ‖Matrix.agentMean (x k ω) - x k ω i‖) atTop (𝓝 0) :=
  (ae_tendsto_disagreement_and_consensus_of_algo hW hW1 hR hβ hspec hγ hx hae).mono
    fun _ hω ↦ hω.2

/-- Realization-wise consensus convergence for every sample point `ω` under a uniform
realization bound `∀ k ω i, ‖y k ω i‖ ≤ B`. -/
theorem forall_tendsto_consensus_of_uniform_algo {Ω : Type*} {n m : ℕ} {κ : Type*} [Fintype κ]
    [DecidableEq κ] {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsHermitian)
    (hW1 : W *ᵥ (fun _ ↦ 1) = fun _ ↦ 1) {R : Matrix (Fin n) κ ℝ}
    (hR : Matrix.IsDisagreementBasis R) {β B : ℝ} (hβ : β < 1)
    (hspec : Matrix.disagreementSpectralRadius W R hW ≤ β) {γ : ℕ → ℝ}
    (hγ : ProbabilityTheory.IsRobbinsMonroStepSize γ)
    {x y : ℕ → Ω → PiLp 2 fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)}
    (hx : ∀ k ω, x (k + 1) ω = algoStep W (γ k) (x k ω) (y k ω))
    (hy : ∀ k ω i, ‖y k ω i‖ ≤ B) :
    ∀ ω i, Tendsto (fun k ↦ ‖Matrix.agentMean (x k ω) - x k ω i‖) atTop (𝓝 0) :=
  fun ω ↦
    (tendsto_consensus_of_algo_robbinsMonro hW hW1 hR hβ hspec hγ (fun k ↦ hx k ω)
      (fun k i ↦ hy k ω i)).2

/-- Almost-sure consensus convergence directly from a uniform realization bound
`∀ k ω i, ‖y k ω i‖ ≤ B` and Robbins–Monro step sizes. -/
theorem ae_tendsto_consensus_of_uniform_algo {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n m : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsHermitian)
    (hW1 : W *ᵥ (fun _ ↦ 1) = fun _ ↦ 1) {R : Matrix (Fin n) κ ℝ}
    (hR : Matrix.IsDisagreementBasis R) {β B : ℝ} (hβ : β < 1)
    (hspec : Matrix.disagreementSpectralRadius W R hW ≤ β) {γ : ℕ → ℝ}
    (hγ : ProbabilityTheory.IsRobbinsMonroStepSize γ)
    {x y : ℕ → Ω → PiLp 2 fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)}
    (hx : ∀ k ω, x (k + 1) ω = algoStep W (γ k) (x k ω) (y k ω))
    (hy : ∀ k ω i, ‖y k ω i‖ ≤ B) :
    ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun k ↦ ‖Matrix.agentMean (x k ω) - x k ω i‖) atTop (𝓝 0) :=
  ae_tendsto_consensus_of_algo hW hW1 hR hβ hspec hγ hx
    (Eventually.of_forall fun ω ↦ ⟨B, fun k i ↦ hy k ω i⟩)

/-- Almost-sure consensus convergence under an almost-everywhere uniform realization bound
`∀ᵐ ω ∂μ, ∀ k i, ‖y k ω i‖ ≤ B`. -/
theorem ae_tendsto_consensus_of_ae_uniform_algo {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n m : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsHermitian)
    (hW1 : W *ᵥ (fun _ ↦ 1) = fun _ ↦ 1) {R : Matrix (Fin n) κ ℝ}
    (hR : Matrix.IsDisagreementBasis R) {β B : ℝ} (hβ : β < 1)
    (hspec : Matrix.disagreementSpectralRadius W R hW ≤ β) {γ : ℕ → ℝ}
    (hγ : ProbabilityTheory.IsRobbinsMonroStepSize γ)
    {x y : ℕ → Ω → PiLp 2 fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)}
    (hx : ∀ k ω, x (k + 1) ω = algoStep W (γ k) (x k ω) (y k ω))
    (hy : ∀ᵐ ω ∂μ, ∀ k i, ‖y k ω i‖ ≤ B) :
    ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun k ↦ ‖Matrix.agentMean (x k ω) - x k ω i‖) atTop (𝓝 0) :=
  ae_tendsto_consensus_of_algo hW hW1 hR hβ hspec hγ hx (hy.mono fun _ hω ↦ ⟨B, hω⟩)

/-- Basis-free almost-sure consensus convergence for nonnegative symmetric row-sum-one `W`
(`1 < n`) satisfying `max |λ₁(W)| |λ_{n-1}(W)| < 1`. -/
theorem ae_tendsto_consensus_of_eigenvalues_algo {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n m : ℕ} (hn : 1 < n) {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsHermitian)
    (hW_nn : ∀ i j, 0 ≤ W i j) (hW1 : W *ᵥ (fun _ ↦ 1) = fun _ ↦ 1)
    (hβ : max |hW.eigenvalues₀ ⟨1, by rw [Fintype.card_fin]; exact hn⟩|
      |hW.eigenvalues₀ ⟨n - 1, by rw [Fintype.card_fin]; omega⟩| < 1)
    {γ : ℕ → ℝ} (hγ : ProbabilityTheory.IsRobbinsMonroStepSize γ)
    {x y : ℕ → Ω → PiLp 2 fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)}
    (hx : ∀ k ω, x (k + 1) ω = algoStep W (γ k) (x k ω) (y k ω))
    (hae : ∀ᵐ ω ∂μ, ∃ B : ℝ, ∀ k i, ‖y k ω i‖ ≤ B) :
    ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun k ↦ ‖Matrix.agentMean (x k ω) - x k ω i‖) atTop (𝓝 0) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨R, hR⟩ := Matrix.exists_isDisagreementBasis_fin n
  have hspec : Matrix.disagreementSpectralRadius W R hW =
      max |hW.eigenvalues₀ ⟨1, by rw [Fintype.card_fin]; exact hn⟩|
        |hW.eigenvalues₀ ⟨n - 1, by rw [Fintype.card_fin]; omega⟩| :=
    disagreementSpectralRadius_eq_paper_beta hn hW hW_nn hW1 hR
  exact ae_tendsto_consensus_of_algo hW hW1 hR hβ hspec.le hγ hx hae

/-- Almost-sure consensus convergence together with exact initial consensus when all agents start
at the same point `x 0 ω i = x 0 ω j`. -/
theorem ae_tendsto_consensus_of_algo_init {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n m : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsHermitian)
    (hW1 : W *ᵥ (fun _ ↦ 1) = fun _ ↦ 1) {R : Matrix (Fin n) κ ℝ}
    (hR : Matrix.IsDisagreementBasis R) {β : ℝ} (hβ : β < 1)
    (hspec : Matrix.disagreementSpectralRadius W R hW ≤ β) {γ : ℕ → ℝ}
    (hγ : ProbabilityTheory.IsRobbinsMonroStepSize γ)
    {x y : ℕ → Ω → PiLp 2 fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)}
    (hinit : ∀ ω i j, x 0 ω i = x 0 ω j)
    (hx : ∀ k ω, x (k + 1) ω = algoStep W (γ k) (x k ω) (y k ω))
    (hae : ∀ᵐ ω ∂μ, ∃ B : ℝ, ∀ k i, ‖y k ω i‖ ≤ B) :
    (∀ ω, Matrix.disagreementCoord R (x 0 ω) = 0) ∧
      ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun k ↦ ‖Matrix.agentMean (x k ω) - x k ω i‖) atTop (𝓝 0) :=
  ⟨fun ω ↦ disagreementCoord_eq_zero_of_const_init hR (hinit ω),
    ae_tendsto_consensus_of_algo hW hW1 hR hβ hspec hγ hx hae⟩

end StochasticConsensus

/-! ### 5. Three-Agent Non-Vacuity Witnesses -/

section Witness

/-- Non-vacuity witness: a 3-agent trajectory using `Matrix.finThreeCycleAvgMatrix` and the
harmonic step size `1 / (k + 1)` under bounded perturbations satisfies both the exact mean-iterate
update and asymptotic consensus. -/
theorem finThreeCycleAvgMatrix_algo_consensus {m : ℕ} {B : ℝ}
    {x y : ℕ → PiLp 2 fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin m)}
    (hx : IsAlgoTrajectory Matrix.finThreeCycleAvgMatrix (fun k ↦ 1 / ((k : ℝ) + 1)) x y)
    (hy : ∀ k i, ‖y k i‖ ≤ B) :
    (∀ k, Matrix.agentMean (x (k + 1)) =
        Matrix.agentMean (x k) - (1 / ((k : ℝ) + 1)) • Matrix.agentMean (y k)) ∧
      Tendsto (fun k ↦ ‖Matrix.disagreementCoord (Matrix.householderDisagreementBasis 2) (x k)‖)
        atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun k ↦ ‖Matrix.agentMean (x k) - x k i‖) atTop (𝓝 0) := by
  have hcons := hx.tendsto_consensus Matrix.isHermitian_finThreeCycleAvgMatrix
    Matrix.finThreeCycleAvgMatrix_mulVec_one
    (Matrix.isDisagreementBasis_householderDisagreementBasis 2)
    (by norm_num : (1 / 4 : ℝ) < 1) Matrix.finThreeCycleAvgMatrix_disagreementSpectralRadius.1.le
    ProbabilityTheory.isRobbinsMonroStepSize_one_div_succ hy
  exact ⟨fun k ↦ hx.agentMean_succ Matrix.isHermitian_finThreeCycleAvgMatrix
    Matrix.finThreeCycleAvgMatrix_mulVec_one k, hcons.1, hcons.2⟩

/-- Explicit inhabited non-degenerate trajectory witness on `Fin 3` over `ℝ` (`m = 1`): distinct
initial agent states and nonzero bounded perturbations satisfy `IsAlgoTrajectory` and achieve
asymptotic consensus. -/
theorem exists_finThreeCycleAvgMatrix_algo_consensus :
    ∃ x y : ℕ → PiLp 2 fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 1),
      x 0 0 ≠ x 0 1 ∧ y 0 0 ≠ 0 ∧
        IsAlgoTrajectory Matrix.finThreeCycleAvgMatrix (fun k ↦ 1 / ((k : ℝ) + 1)) x y ∧
        (∀ k i, ‖y k i‖ ≤ 1) ∧
        (∀ k, Matrix.agentMean (x (k + 1)) =
          Matrix.agentMean (x k) - (1 / ((k : ℝ) + 1)) • Matrix.agentMean (y k)) ∧
        ∀ i, Tendsto (fun k ↦ ‖Matrix.agentMean (x k) - x k i‖) atTop (𝓝 0) := by
  let x₀ : PiLp 2 fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 1) :=
    WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun _ ↦ if i = 0 then (1 : ℝ) else if i = 1 then -1 else 0
  let y₀ : PiLp 2 fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 1) :=
    WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun _ ↦ if i = 0 then (1 : ℝ) else 0
  let x : ℕ → PiLp 2 fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 1) :=
    Nat.rec x₀ fun k acc ↦ algoStep Matrix.finThreeCycleAvgMatrix (1 / ((k : ℝ) + 1)) acc y₀
  let y : ℕ → PiLp 2 fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 1) := fun _ ↦ y₀
  have htraj : IsAlgoTrajectory Matrix.finThreeCycleAvgMatrix (fun k ↦ 1 / ((k : ℝ) + 1)) x y :=
    fun _ ↦ rfl
  have hy : ∀ k i, ‖y k i‖ ≤ 1 := fun _ i ↦ by
    have hsq : ‖y₀ i‖ ^ 2 ≤ 1 ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      fin_cases i <;> simp [y₀]
    exact le_of_sq_le_sq hsq zero_le_one
  have hx01 : x 0 0 ≠ x 0 1 := fun h ↦ by
    have hval := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    simp [x, x₀] at hval
    norm_num at hval
  have hy00 : y 0 0 ≠ 0 := fun h ↦ by
    have hval := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    simp [y, y₀] at hval
  obtain ⟨hmean, _, hcons⟩ := finThreeCycleAvgMatrix_algo_consensus htraj hy
  exact ⟨x, y, hx01, hy00, htraj, hy, hmean, hcons⟩

end Witness

end Papers.arxiv_1911_00844

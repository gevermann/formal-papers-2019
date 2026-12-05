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
public import PaperLib.Optimization.NonsmoothOptimization.WeakClarkeCalculus
public import PaperLib.Probability.StochasticApproximation.Pseudotrajectory
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Distributed Optimization Problem, Finite-Max Structure, and Stochastic Oracle

Formalization of the problem setup, network spectral assumptions, finite-max $C^{1,1}$ local
structure, and stochastic martingale-difference oracle framework from Vyacheslav Kungurtsev,
*Distributed Stochastic Nonsmooth Nonconvex Optimization* (`arXiv:1911.00844v1`).

## Main declarations

* `Papers.arxiv_1911_00844.globalObjective`, `Papers.arxiv_1911_00844.stackedObjective`,
  `Papers.arxiv_1911_00844.distributedSubgradStep`: the finite-sum problem $F(\theta)$, the
  auxiliary stacked objective $F_d(x)$, and the distributed averaging subgradient step.
* `Papers.arxiv_1911_00844.agentMean_fin_apply`, `Papers.arxiv_1911_00844.agentMean_zero`,
  `Papers.arxiv_1911_00844.agentMean_neg`, `Papers.arxiv_1911_00844.agentMean_add`,
  `Papers.arxiv_1911_00844.agentMean_sub`, `Papers.arxiv_1911_00844.agentMean_kronIdMap_sub_smul`,
  `Papers.arxiv_1911_00844.norm_agentMean_sq_le`,
  `Papers.arxiv_1911_00844.norm_agentMean_le_of_forall`: `agentMean` linearity, update, and
  norm bounds on `PiLp 2 (fun _ : Fin n ↦ E)`.
* `Papers.arxiv_1911_00844.disagreementSpectralRadius_one_sub_laplacian_lt_one`,
  `Papers.arxiv_1911_00844.eq_replicate_agentMean_of_kronIdMap_eq`: spectral contraction bounds
  for symmetric row-sum-one mixing matrices and graph Laplacians.
* `Papers.arxiv_1911_00844.localMaxObjective`, `Papers.arxiv_1911_00844.activeSet`,
  `Papers.arxiv_1911_00844.IsNonDegenerateActivePoint`,
  `Papers.arxiv_1911_00844.HasLocallyConstantActiveSet`,
  `Papers.arxiv_1911_00844.clarkeGradSet_singleton_of_locallyConstant_activeSet`,
  `Papers.arxiv_1911_00844.norm_sub_le_of_mem_clarkeGradSet_of_locallyConstant_activeSet`:
  finite-max $C^{1,1}$ active-set calculus, local agreement, and Clarke singleton collapse at
  nondegenerate points.
* `Papers.arxiv_1911_00844.isWeaklyConvex_globalObjective_finset_sup'`,
  `Papers.arxiv_1911_00844.clarkeGradSet_globalObjective_finset_sup'`,
  `Papers.arxiv_1911_00844.isMarchaudMap_clarkeGradSet_globalObjective_finset_sup'`,
  `Papers.arxiv_1911_00844.isDiffInclusionLyapunov_clarkeGradSet_globalObjective_finset_sup'`:
  weak convexity, exact Clarke sum rule, Marchaud property, and Lyapunov structure for $F$.
* `Papers.arxiv_1911_00844.isMartingaleDifference_agentMean_of_forall`,
  `Papers.arxiv_1911_00844.integral_norm_agentMean_sq_le`,
  `Papers.arxiv_1911_00844.ae_isKushnerClarkNoise_agentMean`: agent-mean martingale-difference
  and Kushner–Clark noise bounds under Robbins–Monro step sizes and bounded iterates.

## Source correspondence

* Problem Eq. (1) (`main.tex` ll. 79–81): `globalObjective`.
* Auxiliary stacked problem $F_d$ (Eq. (3), `main.tex` ll. 239–243): `stackedObjective`.
* Algorithm 1 update (Eqs. (4)–(5), `main.tex` ll. 280–297) and mean iterate (Eq. (8), `main.tex`
  ll. 357–360, 389–395): `distributedSubgradStep`, `agentMean_kronIdMap_sub_smul`.
* Assumption 1 (`main.tex` ll. 141–163):
  `disagreementSpectralRadius_eq_max_abs_eigenvalues₀_of_nonneg`,
  `disagreementSpectralRadius_one_sub_laplacian_lt_one`.
* Assumption 2 (`main.tex` ll. 170–183):
  `isMartingaleDifference_agentMean_of_forall`, `integral_norm_agentMean_sq_le`,
  `ae_isKushnerClarkNoise_agentMean`.
* Assumption 3 (`main.tex` ll. 192–210): `localMaxObjective`,
  `activeSet`, `IsNonDegenerateActivePoint`, `HasLocallyConstantActiveSet`,
  `clarkeGradSet_singleton_of_locallyConstant_activeSet`,
  `isWeaklyConvex_globalObjective_finset_sup'`, `clarkeGradSet_globalObjective_finset_sup'`,
  `isMarchaudMap_clarkeGradSet_globalObjective_finset_sup'`,
  `isDiffInclusionLyapunov_clarkeGradSet_globalObjective_finset_sup'`.
* Assumption 4 (`main.tex` ll. 301–307) & Assumption 5
  (`main.tex` ll. 364–366): `ProbabilityTheory.IsRobbinsMonroStepSize`,
  `ae_isBounded_range_iff_forall`, `ae_isBounded_range_agentMean_of_forall`.

## Formalization Notes

This module formalizes the pointwise neighborhood-constancy formulation of Assumption 3 (with
radius `D > 0` depending on `x`) and symmetric row-sum-one network weights `W`; see `README.md`
(`## Formalization Notes`) for details.
-/

@[expose] public section

open Filter Finset MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal InnerProductSpace Topology Matrix Pointwise

namespace Papers.arxiv_1911_00844

private lemma continuous_finset_sum' {α X : Type*} [TopologicalSpace X] (s : Finset α)
    {f : α → X → ℝ} (hcont : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t hat ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x :=
      funext fun x ↦ Finset.sum_insert hat
    rw [hfun]
    exact (hcont a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hcont i (Finset.mem_insert_of_mem hi))

private lemma convexOn_finset_sum' {α E : Type*} [AddCommMonoid E] [Module ℝ E]
    (s : Finset α) {S : Set E} (hS : Convex ℝ S) {f : α → E → ℝ}
    (hf : ∀ i ∈ s, ConvexOn ℝ S (f i)) :
    ConvexOn ℝ S (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) hS
  | insert a t hat ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a t, f i x) = f a + fun x ↦ ∑ i ∈ t, f i x :=
      funext fun x ↦ Finset.sum_insert hat
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### 1. Global Objective, Stacked Objective, and Agent Mean Calculus -/

section Objectives

/-- Global finite-sum objective `F θ = ∑ i : Fin n, f i θ` over `n` agents on
`EuclideanSpace ℝ (Fin m)`. -/
def globalObjective {n m : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin m) → ℝ)
    (θ : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∑ i : Fin n, f i θ

/-- Definitional expansion of `globalObjective`. -/
theorem globalObjective_def {n m : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin m) → ℝ)
    (θ : EuclideanSpace ℝ (Fin m)) :
    globalObjective f θ = ∑ i : Fin n, f i θ := rfl

/-- Evaluation formula for `globalObjective`. -/
@[simp, grind =]
theorem globalObjective_apply {n m : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin m) → ℝ)
    (θ : EuclideanSpace ℝ (Fin m)) :
    globalObjective f θ = ∑ i : Fin n, f i θ := rfl

/-- Evaluation of `globalObjective` on a family of pointwise finite maxima. -/
theorem globalObjective_finset_sup' {n m : ℕ} {ι : Type*} (s : Fin n → Finset ι)
    (hs : ∀ i, (s i).Nonempty) (f : Fin n → ι → EuclideanSpace ℝ (Fin m) → ℝ)
    (θ : EuclideanSpace ℝ (Fin m)) :
    globalObjective (fun i x ↦ (s i).sup' (hs i) (fun j ↦ f i j x)) θ =
      ∑ i : Fin n, (s i).sup' (hs i) (fun j ↦ f i j θ) := rfl

/-- Auxiliary stacked objective `F_d x = ∑ i : Fin n, f i (x i)` on
`PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m))`. -/
def stackedObjective {n m : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : PiLp 2 fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∑ i : Fin n, f i (x i)

/-- Definitional expansion of `stackedObjective`. -/
theorem stackedObjective_def {n m : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : PiLp 2 fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)) :
    stackedObjective f x = ∑ i : Fin n, f i (x i) := rfl

/-- Evaluation formula for `stackedObjective`. -/
@[simp, grind =]
theorem stackedObjective_apply {n m : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : PiLp 2 fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)) :
    stackedObjective f x = ∑ i : Fin n, f i (x i) := rfl

/-- On consensus vectors `WithLp.toLp 2 (fun _ ↦ θ)`, `stackedObjective` equals
`globalObjective`. -/
@[simp]
theorem stackedObjective_replicate {n m : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin m) → ℝ)
    (θ : EuclideanSpace ℝ (Fin m)) :
    stackedObjective f (WithLp.toLp 2 fun _ : Fin n ↦ θ) = globalObjective f θ := rfl

/-- Symmetry phrasing: `globalObjective f θ` equals `stackedObjective` at the consensus vector. -/
theorem globalObjective_eq_stackedObjective_replicate {n m : ℕ}
    (f : Fin n → EuclideanSpace ℝ (Fin m) → ℝ) (θ : EuclideanSpace ℝ (Fin m)) :
    globalObjective f θ = stackedObjective f (WithLp.toLp 2 fun _ : Fin n ↦ θ) := rfl

/-- Continuity of `stackedObjective f` when every agent objective `f i` is continuous. -/
theorem continuous_stackedObjective {n m : ℕ} {f : Fin n → EuclideanSpace ℝ (Fin m) → ℝ}
    (hcont : ∀ i : Fin n, Continuous (f i)) : Continuous (stackedObjective f) := by
  refine continuous_finset_sum' Finset.univ fun i _ ↦ ?_
  exact (hcont i).comp (PiLp.continuous_apply 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)) i)

/-- If each agent objective `f i` is `ρ`-weakly convex on `EuclideanSpace ℝ (Fin m)`, then
`stackedObjective f` is `ρ`-weakly convex on `PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m))`
with the same modulus `ρ`. -/
theorem isWeaklyConvex_stackedObjective {n m : ℕ} {ρ : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : ∀ i : Fin n, NonsmoothOptimization.IsWeaklyConvex ρ (f i)) :
    NonsmoothOptimization.IsWeaklyConvex ρ (stackedObjective f) := by
  rw [NonsmoothOptimization.isWeaklyConvex_iff]
  have hsum_eq : (fun x : PiLp 2 fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m) ↦
      stackedObjective f x + (ρ / 2) * ‖x‖ ^ 2) =
      fun x ↦ ∑ i : Fin n, (f i (x i) + (ρ / 2) * ‖x i‖ ^ 2) := by
    ext x
    rw [stackedObjective_apply, PiLp.norm_sq_eq_of_L2, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [hsum_eq]
  refine convexOn_finset_sum' Finset.univ convex_univ fun i _ ↦ ?_
  have hi := NonsmoothOptimization.isWeaklyConvex_iff.1 (hf i)
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
    hi.2 (Set.mem_univ (x i)) (Set.mem_univ (y i)) ha hb hab

/-- Distributed consensus-subgradient update step `(W ⊗ I_m) (x - γ • y)` on the stacked space
`PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m))`. -/
noncomputable def distributedSubgradStep {n m : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ)
    (x y : PiLp 2 fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)) :
    PiLp 2 fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m) :=
  Matrix.kronIdMap W (x - γ • y)

/-- Definitional expansion of `distributedSubgradStep`. -/
theorem distributedSubgradStep_def {n m : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ)
    (x y : PiLp 2 fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)) :
    distributedSubgradStep W γ x y = Matrix.kronIdMap W (x - γ • y) := rfl

/-- Coordinatewise formula for `distributedSubgradStep`. -/
@[simp, grind =]
theorem distributedSubgradStep_apply {n m : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ)
    (x y : PiLp 2 fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)) (i : Fin n) :
    distributedSubgradStep W γ x y i = ∑ j : Fin n, W i j • (x j - γ • y j) := rfl

end Objectives

section AgentMeanHelpers

variable {E : Type*} [NormedAddCommGroup E]

/-- Specialization of `Matrix.agentMean` to `Fin n` indices. -/
theorem agentMean_fin_apply [InnerProductSpace ℝ E] {n : ℕ} (x : PiLp 2 fun _ : Fin n ↦ E) :
    Matrix.agentMean x = (n : ℝ)⁻¹ • ∑ i : Fin n, x i := by
  simp [Matrix.agentMean_apply]

/-- `Matrix.agentMean` vanishes on zero. -/
theorem agentMean_zero [InnerProductSpace ℝ E] {n : ℕ} :
    Matrix.agentMean (0 : PiLp 2 fun _ : Fin n ↦ E) = 0 := by
  simp [Matrix.agentMean_apply]

/-- `Matrix.agentMean` commutes with negation. -/
theorem agentMean_neg [InnerProductSpace ℝ E] {n : ℕ} (x : PiLp 2 fun _ : Fin n ↦ E) :
    Matrix.agentMean (-x) = -Matrix.agentMean x := by
  simp [Matrix.agentMean_apply, Finset.sum_neg_distrib]

/-- `Matrix.agentMean` is additive. -/
theorem agentMean_add [InnerProductSpace ℝ E] {n : ℕ} (x y : PiLp 2 fun _ : Fin n ↦ E) :
    Matrix.agentMean (x + y) = Matrix.agentMean x + Matrix.agentMean y := by
  simp [Matrix.agentMean_apply, Finset.sum_add_distrib, smul_add]

/-- `Matrix.agentMean` commutes with subtraction. -/
theorem agentMean_sub [InnerProductSpace ℝ E] {n : ℕ} (x y : PiLp 2 fun _ : Fin n ↦ E) :
    Matrix.agentMean (x - y) = Matrix.agentMean x - Matrix.agentMean y := by
  simp [Matrix.agentMean_apply, Finset.sum_sub_distrib, smul_sub]

/-- `Matrix.agentMean` is homogeneous with respect to real scalars. -/
theorem agentMean_smul [InnerProductSpace ℝ E] {n : ℕ} (c : ℝ)
    (x : PiLp 2 fun _ : Fin n ↦ E) :
    Matrix.agentMean (c • x) = c • Matrix.agentMean x := by
  rw [agentMean_fin_apply, agentMean_fin_apply]
  simp_rw [PiLp.smul_apply, ← Finset.smul_sum, smul_comm (n : ℝ)⁻¹ c]

/-- Mean iterate update identity for symmetric row-sum-one matrices `W`:
`agentMean (kronIdMap W (x - γ • y)) = agentMean x - γ • agentMean y`. -/
theorem agentMean_kronIdMap_sub_smul [InnerProductSpace ℝ E] {n : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsHermitian)
    (hW1 : W *ᵥ (fun _ ↦ 1) = fun _ ↦ 1) (γ : ℝ) (x y : PiLp 2 fun _ : Fin n ↦ E) :
    Matrix.agentMean (Matrix.kronIdMap W (x - γ • y)) =
      Matrix.agentMean x - γ • Matrix.agentMean y := by
  rw [Matrix.agentMean_kronIdMap_of_rowSum hW hW1, agentMean_sub, agentMean_smul]

/-- Mean iterate update identity for `distributedSubgradStep`. -/
theorem agentMean_distributedSubgradStep {n m : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsHermitian) (hW1 : W *ᵥ (fun _ ↦ 1) = fun _ ↦ 1) (γ : ℝ)
    (x y : PiLp 2 fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)) :
    Matrix.agentMean (distributedSubgradStep W γ x y) =
      Matrix.agentMean x - γ • Matrix.agentMean y :=
  agentMean_kronIdMap_sub_smul hW hW1 γ x y

/-- Squared norm bound for `Matrix.agentMean`:
`‖Matrix.agentMean x‖ ^ 2 ≤ (n : ℝ)⁻¹ * ∑ i, ‖x i‖ ^ 2`. -/
theorem norm_agentMean_sq_le [InnerProductSpace ℝ E] {n : ℕ} (x : PiLp 2 fun _ : Fin n ↦ E) :
    ‖Matrix.agentMean x‖ ^ 2 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Matrix.agentMean_apply]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnorm : ‖Matrix.agentMean x‖ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i‖ := by
    rw [agentMean_fin_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
    exact mul_le_mul_of_nonneg_left (norm_sum_le Finset.univ fun i ↦ x i)
      (inv_nonneg.mpr hn_pos.le)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖x i‖)
  have hsq_sum : (∑ i : Fin n, ‖x i‖) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, ‖x i‖ ^ 2 := by
    simpa [Finset.card_univ, Fintype.card_fin] using hcs
  calc ‖Matrix.agentMean x‖ ^ 2
      ≤ ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ = (n : ℝ)⁻¹ ^ 2 * (∑ i : Fin n, ‖x i‖) ^ 2 := by ring
    _ ≤ (n : ℝ)⁻¹ ^ 2 * ((n : ℝ) * ∑ i : Fin n, ‖x i‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsq_sum (sq_nonneg _)
    _ = (n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i‖ ^ 2 := by field_simp [hn_pos.ne']

/-- `‖Matrix.agentMean x‖ ≤ ‖x‖` in `PiLp 2`. -/
theorem norm_agentMean_le_norm [InnerProductSpace ℝ E] {n : ℕ} (x : PiLp 2 fun _ : Fin n ↦ E) :
    ‖Matrix.agentMean x‖ ≤ ‖x‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Matrix.agentMean_apply]
  have h1 : (n : ℝ)⁻¹ ≤ 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact inv_le_one_of_one_le₀ this
  have hsq : ‖Matrix.agentMean x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    refine (norm_agentMean_sq_le x).trans ?_
    rw [PiLp.norm_sq_eq_of_L2]
    exact mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) h1
  exact le_of_sq_le_sq hsq (norm_nonneg x)

/-- If every component satisfies `‖x i‖ ≤ B` with `0 ≤ B`, then `‖Matrix.agentMean x‖ ≤ B`. -/
theorem norm_agentMean_le_of_forall [InnerProductSpace ℝ E] {n : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (x : PiLp 2 fun _ : Fin n ↦ E) (hx : ∀ i : Fin n, ‖x i‖ ≤ B) :
    ‖Matrix.agentMean x‖ ≤ B := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa [Matrix.agentMean_apply] using hB
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [agentMean_fin_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
  calc (n : ℝ)⁻¹ * ‖∑ i : Fin n, x i‖
      ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn_pos.le)
    _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, B :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hx i) (inv_nonneg.mpr hn_pos.le)
    _ = B := by simp [hn_pos.ne']

/-- Componentwise uniform norm bound `∀ i, ‖x i‖ ≤ B` implies `‖x‖ ≤ Real.sqrt n * B` in
`PiLp 2`. -/
theorem norm_piLp_le_sqrt_mul_of_forall {n : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (x : PiLp 2 fun _ : Fin n ↦ E) (hx : ∀ i : Fin n, ‖x i‖ ≤ B) :
    ‖x‖ ≤ Real.sqrt n * B := by
  have hsq : ‖x‖ ^ 2 ≤ (Real.sqrt n * B) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    calc ∑ i : Fin n, ‖x i‖ ^ 2
        ≤ ∑ _i : Fin n, B ^ 2 := Finset.sum_le_sum fun i _ ↦
          pow_le_pow_left₀ (norm_nonneg _) (hx i) 2
      _ = (n : ℝ) * B ^ 2 := by simp
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) hB)

end AgentMeanHelpers

/-! ### 2. Network Mixing Matrices and Disagreement Spectral Contraction -/

section NetworkSpectral

/-- For a nonnegative Hermitian row-sum-one matrix `W` on `Fin n` with `1 < n`, its
disagreement spectral radius equals `max |λ₁(W)| |λ_{n-1}(W)|`. -/
theorem disagreementSpectralRadius_eq_max_abs_eigenvalues₀_of_nonneg {κ : Type*} [Fintype κ]
    [DecidableEq κ] {n : ℕ} (hcard : 1 < n) {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsHermitian)
    (hW_nn : ∀ i j, 0 ≤ W i j) (hW1 : W *ᵥ (fun _ ↦ 1) = fun _ ↦ 1)
    {R : Matrix (Fin n) κ ℝ} (hR : Matrix.IsDisagreementBasis R) :
    Matrix.disagreementSpectralRadius W R hW =
      max |hW.eigenvalues₀ ⟨1, by simpa using hcard⟩|
        |hW.eigenvalues₀ ⟨n - 1, by simp only [Fintype.card_fin]; omega⟩| := by
  have h := Matrix.disagreementSpectralRadius_eq_max_abs_eigenvalues₀
    (by simpa using hcard) hW hW1 hR
    fun i ↦ (le_abs_self _).trans (Matrix.abs_eigenvalues_le_one_of_nonneg_rowSum hW hW_nn hW1 i)
  simpa only [Fintype.card_fin] using h

/-- Spectral contraction bound for `W = 1 - L` from a connected symmetric PSD graph Laplacian `L`.
-/
theorem disagreementSpectralRadius_one_sub_laplacian_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Nonempty ι] (hcard : 2 ≤ Fintype.card ι)
    {L : Matrix ι ι ℝ} (hL : L.PosSemidef) (hL1 : L *ᵥ (fun _ ↦ 1) = 0)
    (hker : ∀ x : ι → ℝ, L *ᵥ x = 0 → ∀ i j, x i = x j)
    {R : Matrix ι κ ℝ} (hR : Matrix.IsDisagreementBasis R) :
    Matrix.disagreementSpectralRadius (1 - L) R (Matrix.isHermitian_one.sub hL.isHermitian) ≤
      max |1 - Matrix.secondSmallestEigenvalue hL.isHermitian hcard|
        |1 - Matrix.largestEigenvalue hL.isHermitian| := by
  set β₀ : ℝ :=
    max |1 - Matrix.secondSmallestEigenvalue hL.isHermitian hcard|
      |1 - Matrix.largestEigenvalue hL.isHermitian|
  have hβ₀ : 0 ≤ β₀ := le_max_of_le_left (abs_nonneg _)
  refine Matrix.disagreementSpectralRadius_le_of_spectral
    (Matrix.isHermitian_one.sub hL.isHermitian) hR hβ₀ fun y hy ↦ ?_
  have hy_eq : y = R *ᵥ (Rᵀ *ᵥ y) := by
    have hdec := hR.eq_consensus_add_mulVec y
    have hdot : Matrix.consensusUnitVec ι ⬝ᵥ y = 0 := by
      rw [Matrix.dotProduct_consensusUnitVec_eq_div, hy, zero_div]
    simpa [hdot] using hdec
  set w : κ → ℝ := Rᵀ *ᵥ y
  have hyy : y ⬝ᵥ y = w ⬝ᵥ w := by
    conv_lhs => rw [hy_eq]
    exact hR.dotProduct_mulVec_self w
  have hquad : y ⬝ᵥ ((1 - L) *ᵥ y) = w ⬝ᵥ w - w ⬝ᵥ ((Rᵀ * L * R) *ᵥ w) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hyy]
    congr 1
    conv_lhs => rw [hy_eq]
    calc (R *ᵥ w) ⬝ᵥ (L *ᵥ (R *ᵥ w))
        = (Rᵀᵀ *ᵥ w) ⬝ᵥ (L *ᵥ (R *ᵥ w)) := by rw [Matrix.transpose_transpose]
      _ = (w ᵥ* Rᵀ) ⬝ᵥ (L *ᵥ (R *ᵥ w)) := by rw [Matrix.mulVec_transpose]
      _ = w ⬝ᵥ (Rᵀ *ᵥ (L *ᵥ (R *ᵥ w))) := by rw [← Matrix.dotProduct_mulVec]
      _ = w ⬝ᵥ ((Rᵀ * L * R) *ᵥ w) := by
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hsand := Matrix.reducedMatrix_rayleigh_sandwich hL hL1 hker hcard hR w
  have hww : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hlo : -β₀ ≤ 1 - Matrix.largestEigenvalue hL.isHermitian := by
    have h1 : -|1 - Matrix.largestEigenvalue hL.isHermitian| ≤
        1 - Matrix.largestEigenvalue hL.isHermitian := neg_abs_le _
    linarith [le_max_right |1 - Matrix.secondSmallestEigenvalue hL.isHermitian hcard|
      |1 - Matrix.largestEigenvalue hL.isHermitian|]
  have hhi : 1 - Matrix.secondSmallestEigenvalue hL.isHermitian hcard ≤ β₀ :=
    (le_abs_self _).trans (le_max_left _ _)
  rw [hquad, hyy, abs_le]
  constructor
  · calc -(β₀ * (w ⬝ᵥ w)) = (-β₀) * (w ⬝ᵥ w) := by ring
      _ ≤ (1 - Matrix.largestEigenvalue hL.isHermitian) * (w ⬝ᵥ w) :=
          mul_le_mul_of_nonneg_right hlo hww
      _ = w ⬝ᵥ w - Matrix.largestEigenvalue hL.isHermitian * (w ⬝ᵥ w) := by ring
      _ ≤ w ⬝ᵥ w - w ⬝ᵥ ((Rᵀ * L * R) *ᵥ w) := sub_le_sub_left hsand.2 _
  · calc w ⬝ᵥ w - w ⬝ᵥ ((Rᵀ * L * R) *ᵥ w)
        ≤ w ⬝ᵥ w - Matrix.secondSmallestEigenvalue hL.isHermitian hcard * (w ⬝ᵥ w) :=
          sub_le_sub_left hsand.1 _
      _ = (1 - Matrix.secondSmallestEigenvalue hL.isHermitian hcard) * (w ⬝ᵥ w) := by ring
      _ ≤ β₀ * (w ⬝ᵥ w) := mul_le_mul_of_nonneg_right hhi hww

/-- When `L` is a connected symmetric PSD graph Laplacian with
`largestEigenvalue hL.isHermitian < 2`, the matrix `W = 1 - L` satisfies
`disagreementSpectralRadius W R < 1`. -/
theorem disagreementSpectralRadius_one_sub_laplacian_lt_one {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Nonempty ι] (hcard : 2 ≤ Fintype.card ι)
    {L : Matrix ι ι ℝ} (hL : L.PosSemidef) (hL1 : L *ᵥ (fun _ ↦ 1) = 0)
    (hker : ∀ x : ι → ℝ, L *ᵥ x = 0 → ∀ i j, x i = x j)
    (hL_top : Matrix.largestEigenvalue hL.isHermitian < 2)
    {R : Matrix ι κ ℝ} (hR : Matrix.IsDisagreementBasis R) :
    Matrix.disagreementSpectralRadius (1 - L) R (Matrix.isHermitian_one.sub hL.isHermitian) <
      1 := by
  have h2_pos : 0 < Matrix.secondSmallestEigenvalue hL.isHermitian hcard :=
    Matrix.secondSmallestEigenvalue_pos hL hL1 hker hcard
  have h2_le : Matrix.secondSmallestEigenvalue hL.isHermitian hcard ≤
      Matrix.largestEigenvalue hL.isHermitian :=
    Matrix.secondSmallestEigenvalue_le_largestEigenvalue hL.isHermitian hcard
  have h1 : |1 - Matrix.secondSmallestEigenvalue hL.isHermitian hcard| < 1 :=
    abs_lt.mpr ⟨by linarith, by linarith⟩
  have h2 : |1 - Matrix.largestEigenvalue hL.isHermitian| < 1 :=
    abs_lt.mpr ⟨by linarith, by linarith⟩
  exact (disagreementSpectralRadius_one_sub_laplacian_le hcard hL hL1 hker hR).trans_lt
    (max_lt h1 h2)

/-- Fixed points of `kronIdMap W` are consensus vectors whenever
`disagreementSpectralRadius W R hW < 1`. -/
theorem eq_replicate_agentMean_of_kronIdMap_eq {ι κ E : Type*} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq ι] [DecidableEq κ]
    {W : Matrix ι ι ℝ} (hW : W.IsHermitian) (hW1 : W *ᵥ (fun _ ↦ 1) = fun _ ↦ 1)
    {R : Matrix ι κ ℝ} (hR : Matrix.IsDisagreementBasis R)
    (hspec : Matrix.disagreementSpectralRadius W R hW < 1)
    {x : PiLp 2 fun _ : ι ↦ E} (hx : Matrix.kronIdMap W x = x) :
    x = WithLp.toLp 2 fun _ : ι ↦ Matrix.agentMean x := by
  have hle : ‖Matrix.disagreementCoord R x‖ ≤
      Matrix.disagreementSpectralRadius W R hW * ‖Matrix.disagreementCoord R x‖ := by
    conv_lhs => rw [← hx]
    exact hR.norm_disagreementCoord_kronIdMap_le hW hW1 x
  have h0 : ‖Matrix.disagreementCoord R x‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖Matrix.disagreementCoord R x‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    nlinarith [mul_lt_mul_of_pos_right hspec hpos]
  rw [← hR.norm_sub_agentMean_eq_norm_disagreementCoord, norm_eq_zero, sub_eq_zero] at h0
  exact h0

end NetworkSpectral

/-! ### 3. Finite-Max $C^{1,1}$ Structure, Active Sets, and Clarke Calculus -/

section LocalMaxActiveSet

/-- Pointwise finite maximum `x ↦ s.sup' hs (fun j ↦ f j x)` of a nonempty finite family. -/
def localMaxObjective {ι E : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → E → ℝ) (x : E) : ℝ :=
  s.sup' hs (fun j ↦ f j x)

/-- Definitional expansion of `localMaxObjective`. -/
theorem localMaxObjective_def {ι E : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → E → ℝ) (x : E) :
    localMaxObjective s hs f x = s.sup' hs (fun j ↦ f j x) := rfl

/-- Evaluation formula for `localMaxObjective`. -/
@[simp, grind =]
theorem localMaxObjective_apply {ι E : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → E → ℝ) (x : E) :
    localMaxObjective s hs f x = s.sup' hs (fun j ↦ f j x) := rfl

/-- Each branch `f j x` (`j ∈ s`) is bounded above by `localMaxObjective s hs f x`. -/
theorem le_localMaxObjective {ι E : Type*} {s : Finset ι} (hs : s.Nonempty)
    (f : ι → E → ℝ) (x : E) {j : ι} (hj : j ∈ s) :
    f j x ≤ localMaxObjective s hs f x :=
  Finset.le_sup' (fun k ↦ f k x) hj

/-- Active index set `{j ∈ s | f j x = localMaxObjective s hs f x}` at `x`. -/
noncomputable def activeSet {ι E : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → E → ℝ) (x : E) : Finset ι := by
  classical exact s.filter (fun j ↦ f j x = localMaxObjective s hs f x)

/-- Membership characterization for `activeSet`. -/
@[simp, grind =]
theorem mem_activeSet_iff {ι E : Type*} {s : Finset ι} {hs : s.Nonempty}
    {f : ι → E → ℝ} {x : E} {j : ι} :
    j ∈ activeSet s hs f x ↔ j ∈ s ∧ f j x = localMaxObjective s hs f x := by
  dsimp [activeSet]
  exact Finset.mem_filter

/-- Every active index lies in `s`. -/
theorem activeSet_subset {ι E : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → E → ℝ) (x : E) :
    activeSet s hs f x ⊆ s := by
  intro j hj; exact (mem_activeSet_iff.mp hj).1

/-- The active index set is always nonempty. -/
theorem activeSet_nonempty {ι E : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → E → ℝ) (x : E) :
    (activeSet s hs f x).Nonempty := by
  obtain ⟨j₀, hj₀, hj₀_eq⟩ := s.exists_mem_eq_sup' hs (fun j ↦ f j x)
  exact ⟨j₀, mem_activeSet_iff.mpr ⟨hj₀, hj₀_eq.symm⟩⟩

/-- Every active index attains `localMaxObjective s hs f x`. -/
theorem eq_localMaxObjective_of_mem_activeSet {ι E : Type*} {s : Finset ι} {hs : s.Nonempty}
    {f : ι → E → ℝ} {x : E} {j : ι} (hj : j ∈ activeSet s hs f x) :
    f j x = localMaxObjective s hs f x :=
  (mem_activeSet_iff.mp hj).2

/-- Continuity of `localMaxObjective s hs f` when all branches `f j` (`j ∈ s`) are continuous. -/
theorem continuous_localMaxObjective {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    (hs : s.Nonempty) {f : ι → X → ℝ} (hcont : ∀ j ∈ s, Continuous (f j)) :
    Continuous (localMaxObjective s hs f) :=
  Continuous.finset_sup'_apply hs hcont

section HilbertFiniteMax

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Continuity of `localMaxObjective s hs f` when every branch admits a gradient everywhere. -/
theorem continuous_localMaxObjective_of_hasGradientAt {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {f : ι → E → ℝ} {g : ι → E → E}
    (hgrad : ∀ j ∈ s, ∀ x, HasGradientAt (f j) (g j x) x) :
    Continuous (localMaxObjective s hs f) :=
  continuous_localMaxObjective s hs fun j hj ↦
    continuous_iff_continuousAt.mpr fun x ↦ (hgrad j hj x).hasFDerivAt.continuousAt

/-- Every finite maximum of $C^{1,1}$ functions with `L`-Lipschitz gradients is `L`-weakly convex.
-/
theorem isWeaklyConvex_localMaxObjective {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {f : ι → E → ℝ} {g : ι → E → E} {L : ℝ}
    (hgrad : ∀ j ∈ s, ∀ x, HasGradientAt (f j) (g j x) x)
    (hlip : ∀ j ∈ s, ∀ x y, ‖g j x - g j y‖ ≤ L * ‖x - y‖) :
    NonsmoothOptimization.IsWeaklyConvex L (localMaxObjective s hs f) :=
  NonsmoothOptimization.isWeaklyConvex_finset_sup' s hs hgrad hlip

/-- Local Lipschitz continuity of `localMaxObjective s hs f` for $C^{1,1}$ branches. -/
theorem isLocallyLipschitzAt_localMaxObjective {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {f : ι → E → ℝ} {g : ι → E → E} {L : ℝ}
    (hgrad : ∀ j ∈ s, ∀ x, HasGradientAt (f j) (g j x) x)
    (hlip : ∀ j ∈ s, ∀ x y, ‖g j x - g j y‖ ≤ L * ‖x - y‖) (x : E) :
    VariationalAnalysis.IsLocallyLipschitzAt (localMaxObjective s hs f) x :=
  (isWeaklyConvex_localMaxObjective s hs hgrad hlip).isLocallyLipschitzAt
    (continuous_localMaxObjective_of_hasGradientAt s hs hgrad) x

/-- Danskin–Clarke formula for `localMaxObjective s hs f` expressed via `activeSet`. -/
theorem clarkeGradSet_localMaxObjective {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {f : ι → E → ℝ} {g : ι → E → E} {L : ℝ}
    (hgrad : ∀ j ∈ s, ∀ x, HasGradientAt (f j) (g j x) x)
    (hlip : ∀ j ∈ s, ∀ x y, ‖g j x - g j y‖ ≤ L * ‖x - y‖) (x : E) :
    NonsmoothOptimization.clarkeGradSet (localMaxObjective s hs f) x =
      convexHull ℝ ((fun j ↦ g j x) '' (activeSet s hs f x : Set ι)) := by
  have hset : (activeSet s hs f x : Set ι) =
      {j | j ∈ s ∧ f j x = s.sup' hs (fun k ↦ f k x)} := by
    ext j; simp [mem_activeSet_iff, localMaxObjective_apply]
  rw [hset]
  exact NonsmoothOptimization.clarkeGradSet_finset_sup' s hs hgrad hlip x

/-- Every active branch gradient `g j x` lies in `clarkeGradSet (localMaxObjective s hs f) x`. -/
theorem grad_mem_clarkeGradSet_of_mem_activeSet {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {f : ι → E → ℝ} {g : ι → E → E} {L : ℝ}
    (hgrad : ∀ j ∈ s, ∀ x, HasGradientAt (f j) (g j x) x)
    (hlip : ∀ j ∈ s, ∀ x y, ‖g j x - g j y‖ ≤ L * ‖x - y‖) {x : E} {j : ι}
    (hj : j ∈ activeSet s hs f x) :
    g j x ∈ NonsmoothOptimization.clarkeGradSet (localMaxObjective s hs f) x := by
  rw [clarkeGradSet_localMaxObjective s hs hgrad hlip x]
  exact subset_convexHull ℝ _ ⟨j, hj, rfl⟩

/-- If `activeSet s hs f x = {j₀}`, then `clarkeGradSet (localMaxObjective s hs f) x = {g j₀ x}`.
-/
theorem clarkeGradSet_localMaxObjective_eq_singleton_of_activeSet_singleton {ι : Type*}
    (s : Finset ι) (hs : s.Nonempty) {f : ι → E → ℝ} {g : ι → E → E} {L : ℝ}
    (hgrad : ∀ j ∈ s, ∀ x, HasGradientAt (f j) (g j x) x)
    (hlip : ∀ j ∈ s, ∀ x y, ‖g j x - g j y‖ ≤ L * ‖x - y‖) {x : E} {j₀ : ι}
    (hact : activeSet s hs f x = {j₀}) :
    NonsmoothOptimization.clarkeGradSet (localMaxObjective s hs f) x = {g j₀ x} := by
  rw [clarkeGradSet_localMaxObjective s hs hgrad hlip x, hact, Finset.coe_singleton,
    Set.image_singleton, convexHull_singleton]

end HilbertFiniteMax

/-- A point `x` is nondegenerate for the finite-max family `f` over `s` if `activeSet s hs f` is
constant on some open ball `Metric.ball x D` (`D > 0`). -/
def IsNonDegenerateActivePoint {ι E : Type*} [PseudoMetricSpace E] (s : Finset ι)
    (hs : s.Nonempty) (f : ι → E → ℝ) (x : E) : Prop :=
  ∃ D > 0, ∀ z ∈ Metric.ball x D, activeSet s hs f z = activeSet s hs f x

/-- Definitional characterization of `IsNonDegenerateActivePoint`. -/
theorem isNonDegenerateActivePoint_def {ι E : Type*} [PseudoMetricSpace E] (s : Finset ι)
    (hs : s.Nonempty) (f : ι → E → ℝ) (x : E) :
    IsNonDegenerateActivePoint s hs f x ↔
      ∃ D > 0, ∀ z ∈ Metric.ball x D, activeSet s hs f z = activeSet s hs f x :=
  Iff.rfl

/-- Logical characterization of `IsNonDegenerateActivePoint`. -/
@[simp, grind =]
theorem isNonDegenerateActivePoint_iff {ι E : Type*} [PseudoMetricSpace E] (s : Finset ι)
    (hs : s.Nonempty) (f : ι → E → ℝ) (x : E) :
    IsNonDegenerateActivePoint s hs f x ↔
      ∃ D > 0, ∀ z ∈ Metric.ball x D, activeSet s hs f z = activeSet s hs f x :=
  Iff.rfl

/-- The set of points at which `activeSet s hs f` is locally constant is open. -/
theorem isOpen_isNonDegenerateActivePoint {ι E : Type*} [PseudoMetricSpace E] (s : Finset ι)
    (hs : s.Nonempty) (f : ι → E → ℝ) :
    IsOpen {x : E | IsNonDegenerateActivePoint s hs f x} := by
  rw [Metric.isOpen_iff]
  intro x hx
  obtain ⟨D, hD_pos, hD⟩ := hx
  refine ⟨D, hD_pos, fun z hz ↦ ?_⟩
  have hDz : 0 < D - dist z x := sub_pos.mpr (Metric.mem_ball.mp hz)
  refine ⟨D - dist z x, hDz, fun w hw ↦ ?_⟩
  have hwx : w ∈ Metric.ball x D := by
    rw [Metric.mem_ball] at hw hz ⊢
    exact (dist_triangle w z x).trans_lt (by linarith)
  rw [hD w hwx, hD z hz]

/-- On an open ball around a nondegenerate point `x`, both `localMaxObjective s hs f` and every
active branch `f j` (`j ∈ activeSet s hs f x`) agree with `f j₀` for any
`j₀ ∈ activeSet s hs f x`. -/
theorem IsNonDegenerateActivePoint.eq_on_ball_of_mem_activeSet {ι E : Type*}
    [PseudoMetricSpace E] {s : Finset ι} {hs : s.Nonempty} {f : ι → E → ℝ} {x : E}
    {D : ℝ} (hD : ∀ z ∈ Metric.ball x D, activeSet s hs f z = activeSet s hs f x)
    {j₀ : ι} (hj₀ : j₀ ∈ activeSet s hs f x) {z : E} (hz : z ∈ Metric.ball x D) :
    localMaxObjective s hs f z = f j₀ z ∧
      ∀ j ∈ activeSet s hs f x, f j z = f j₀ z := by
  have hj₀_z : j₀ ∈ activeSet s hs f z := by rwa [hD z hz]
  have hmax : f j₀ z = localMaxObjective s hs f z := eq_localMaxObjective_of_mem_activeSet hj₀_z
  refine ⟨hmax.symm, fun j hj ↦ ?_⟩
  have hj_z : j ∈ activeSet s hs f z := by rwa [hD z hz]
  rw [eq_localMaxObjective_of_mem_activeSet hj_z, hmax]

/-- Filter-neighborhood agreement at a nondegenerate point `x`. -/
theorem IsNonDegenerateActivePoint.eventuallyEq_of_mem_activeSet {ι E : Type*}
    [PseudoMetricSpace E] {s : Finset ι} {hs : s.Nonempty} {f : ι → E → ℝ} {x : E}
    (hx : IsNonDegenerateActivePoint s hs f x) {j₀ : ι} (hj₀ : j₀ ∈ activeSet s hs f x) :
    localMaxObjective s hs f =ᶠ[𝓝 x] f j₀ ∧
      ∀ j ∈ activeSet s hs f x, f j =ᶠ[𝓝 x] f j₀ := by
  obtain ⟨D, hD_pos, hD⟩ := hx
  refine ⟨?_, fun j hj ↦ ?_⟩
  · filter_upwards [Metric.ball_mem_nhds x hD_pos] with z hz
    exact (IsNonDegenerateActivePoint.eq_on_ball_of_mem_activeSet hD hj₀ hz).1
  · filter_upwards [Metric.ball_mem_nhds x hD_pos] with z hz
    exact (IsNonDegenerateActivePoint.eq_on_ball_of_mem_activeSet hD hj₀ hz).2 j hj

/-- At a nondegenerate point `x`, all active smooth branches share the exact same gradient at `x`.
-/
theorem IsNonDegenerateActivePoint.grad_eq_of_mem_activeSet {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {s : Finset ι} {hs : s.Nonempty}
    {f : ι → E → ℝ} {g : ι → E → E}
    (hgrad : ∀ j ∈ s, ∀ y, HasGradientAt (f j) (g j y) y) {x : E}
    (hx : IsNonDegenerateActivePoint s hs f x) {j₁ j₂ : ι}
    (hj₁ : j₁ ∈ activeSet s hs f x) (hj₂ : j₂ ∈ activeSet s hs f x) :
    g j₁ x = g j₂ x := by
  have hev := (hx.eventuallyEq_of_mem_activeSet hj₂).2 j₁ hj₁
  have hg₁ : HasGradientAt (f j₁) (g j₁ x) x :=
    hgrad j₁ (activeSet_subset s hs f x hj₁) x
  have hg₂ : HasGradientAt (f j₁) (g j₂ x) x :=
    (hgrad j₂ (activeSet_subset s hs f x hj₂) x).congr_of_eventuallyEq hev
  exact hg₁.unique hg₂

/-- At a nondegenerate point `x`, `localMaxObjective s hs f` is differentiable at `x` with
gradient `g j₀ x` for any active index `j₀ ∈ activeSet s hs f x`. -/
theorem IsNonDegenerateActivePoint.hasGradientAt_localMaxObjective {ι E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {s : Finset ι}
    {hs : s.Nonempty} {f : ι → E → ℝ} {g : ι → E → E}
    (hgrad : ∀ j ∈ s, ∀ y, HasGradientAt (f j) (g j y) y) {x : E}
    (hx : IsNonDegenerateActivePoint s hs f x) {j₀ : ι} (hj₀ : j₀ ∈ activeSet s hs f x) :
    HasGradientAt (localMaxObjective s hs f) (g j₀ x) x := by
  have hev := (hx.eventuallyEq_of_mem_activeSet hj₀).1
  exact (hgrad j₀ (activeSet_subset s hs f x hj₀) x).congr_of_eventuallyEq hev

/-- At any nondegenerate point `x` where `activeSet` is locally constant on a ball around `x`,
every active branch gradient coincides at `x`, so `clarkeGradSet (localMaxObjective s hs f) x`
collapses to the singleton `{g j₀ x}` for any `j₀ ∈ activeSet s hs f x`. -/
theorem clarkeGradSet_singleton_of_locallyConstant_activeSet {ι E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (s : Finset ι) (hs : s.Nonempty) {f : ι → E → ℝ} {g : ι → E → E} {L : ℝ}
    (hgrad : ∀ j ∈ s, ∀ y, HasGradientAt (f j) (g j y) y)
    (hlip : ∀ j ∈ s, ∀ y₁ y₂, ‖g j y₁ - g j y₂‖ ≤ L * ‖y₁ - y₂‖) {x : E}
    (hx : IsNonDegenerateActivePoint s hs f x) {j₀ : ι} (hj₀ : j₀ ∈ activeSet s hs f x) :
    NonsmoothOptimization.clarkeGradSet (localMaxObjective s hs f) x = {g j₀ x} := by
  rw [clarkeGradSet_localMaxObjective s hs hgrad hlip x]
  have himg : (fun j ↦ g j x) '' (activeSet s hs f x : Set ι) = {g j₀ x} := by
    ext v
    simp only [Set.mem_image, Finset.mem_coe, Set.mem_singleton_iff]
    refine ⟨?_, fun hv ↦ ⟨j₀, hj₀, hv.symm⟩⟩
    rintro ⟨j, hj, rfl⟩
    exact hx.grad_eq_of_mem_activeSet hgrad hj hj₀
  rw [himg, convexHull_singleton]

/-- On any open ball `Metric.ball x D` where `activeSet s hs f` is constant, any Clarke
subgradients `v ∈ clarkeGradSet (localMaxObjective s hs f) z` and
`u ∈ clarkeGradSet (localMaxObjective s hs f) x` satisfy the `L`-Lipschitz bound
`‖v - u‖ ≤ L * ‖z - x‖`. -/
theorem norm_sub_le_of_mem_clarkeGradSet_of_locallyConstant_activeSet {ι E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (s : Finset ι) (hs : s.Nonempty) {f : ι → E → ℝ} {g : ι → E → E} {L : ℝ}
    (hgrad : ∀ j ∈ s, ∀ y, HasGradientAt (f j) (g j y) y)
    (hlip : ∀ j ∈ s, ∀ y₁ y₂, ‖g j y₁ - g j y₂‖ ≤ L * ‖y₁ - y₂‖) {x : E} {D : ℝ}
    (hD : ∀ w ∈ Metric.ball x D, activeSet s hs f w = activeSet s hs f x) {z : E}
    (hz : z ∈ Metric.ball x D) {v u : E}
    (hv : v ∈ NonsmoothOptimization.clarkeGradSet (localMaxObjective s hs f) z)
    (hu : u ∈ NonsmoothOptimization.clarkeGradSet (localMaxObjective s hs f) x) :
    ‖v - u‖ ≤ L * ‖z - x‖ := by
  have hD_pos : 0 < D := dist_nonneg.trans_lt (Metric.mem_ball.mp hz)
  have hx_nd : IsNonDegenerateActivePoint s hs f x := ⟨D, hD_pos, hD⟩
  have hz_nd : IsNonDegenerateActivePoint s hs f z :=
    ⟨D - dist z x, sub_pos.mpr (Metric.mem_ball.mp hz), fun y hy ↦ by
      have hyx : y ∈ Metric.ball x D := by
        rw [Metric.mem_ball] at hy hz ⊢
        exact (dist_triangle y z x).trans_lt (by linarith)
      rw [hD y hyx, hD z hz]⟩
  obtain ⟨j₀, hj₀⟩ := activeSet_nonempty s hs f x
  have hj₀_z : j₀ ∈ activeSet s hs f z := by rwa [hD z hz]
  rw [clarkeGradSet_singleton_of_locallyConstant_activeSet s hs hgrad hlip hz_nd hj₀_z,
    Set.mem_singleton_iff] at hv
  rw [clarkeGradSet_singleton_of_locallyConstant_activeSet s hs hgrad hlip hx_nd hj₀,
    Set.mem_singleton_iff] at hu
  rw [hv, hu]
  exact hlip j₀ (activeSet_subset s hs f x hj₀) z x

/-- A finite-max family has an almost-everywhere locally constant active set if there exists a
volume-zero singular set `𝒵` outside which `activeSet` is constant on some open ball around
each point. -/
def HasLocallyConstantActiveSet {ι E : Type*} [PseudoMetricSpace E] [MeasureSpace E]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → E → ℝ) : Prop :=
  ∃ 𝒵 : Set E, MeasureTheory.volume 𝒵 = 0 ∧ ∀ x ∉ 𝒵, IsNonDegenerateActivePoint s hs f x

/-- Definitional characterization of `HasLocallyConstantActiveSet`. -/
theorem hasLocallyConstantActiveSet_def {ι E : Type*} [PseudoMetricSpace E] [MeasureSpace E]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → E → ℝ) :
    HasLocallyConstantActiveSet s hs f ↔
      ∃ 𝒵 : Set E, MeasureTheory.volume 𝒵 = 0 ∧ ∀ x ∉ 𝒵, IsNonDegenerateActivePoint s hs f x :=
  Iff.rfl

/-- Logical characterization of `HasLocallyConstantActiveSet`. -/
@[simp, grind =]
theorem hasLocallyConstantActiveSet_iff {ι E : Type*} [PseudoMetricSpace E] [MeasureSpace E]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → E → ℝ) :
    HasLocallyConstantActiveSet s hs f ↔
      ∃ 𝒵 : Set E, MeasureTheory.volume 𝒵 = 0 ∧ ∀ x ∉ 𝒵, IsNonDegenerateActivePoint s hs f x :=
  Iff.rfl

/-- Almost-everywhere nondegeneracy under `HasLocallyConstantActiveSet`. -/
theorem HasLocallyConstantActiveSet.ae_isNonDegenerateActivePoint {ι E : Type*}
    [PseudoMetricSpace E] [MeasureSpace E] {s : Finset ι} {hs : s.Nonempty}
    {f : ι → E → ℝ} (hf : HasLocallyConstantActiveSet s hs f) :
    ∀ᵐ x ∂(MeasureTheory.volume : Measure E), IsNonDegenerateActivePoint s hs f x := by
  obtain ⟨𝒵, h𝒵_zero, h𝒵⟩ := hf
  rw [MeasureTheory.ae_iff]
  exact MeasureTheory.measure_mono_null (fun x hx ↦ by_contra fun hnot ↦ hx (h𝒵 x hnot)) h𝒵_zero

/-- Almost everywhere, `clarkeGradSet (localMaxObjective s hs f) x` is a singleton `{g j₀ x}` for
any active branch `j₀ ∈ activeSet s hs f x`. -/
theorem HasLocallyConstantActiveSet.ae_clarkeGradSet_singleton {ι E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasureSpace E]
    {s : Finset ι} {hs : s.Nonempty} {f : ι → E → ℝ} {g : ι → E → E} {L : ℝ}
    (hgrad : ∀ j ∈ s, ∀ y, HasGradientAt (f j) (g j y) y)
    (hlip : ∀ j ∈ s, ∀ y₁ y₂, ‖g j y₁ - g j y₂‖ ≤ L * ‖y₁ - y₂‖)
    (hf : HasLocallyConstantActiveSet s hs f) :
    ∀ᵐ x ∂(MeasureTheory.volume : Measure E),
      ∀ j₀ ∈ activeSet s hs f x,
        NonsmoothOptimization.clarkeGradSet (localMaxObjective s hs f) x = {g j₀ x} :=
  hf.ae_isNonDegenerateActivePoint.mono fun _ hx _ hj₀ ↦
    clarkeGradSet_singleton_of_locallyConstant_activeSet s hs hgrad hlip hx hj₀

end LocalMaxActiveSet

section GlobalObjectiveProperties

/-- Continuity of `globalObjective f` from continuity of each agent objective `f i`. -/
theorem continuous_globalObjective {n m : ℕ} {f : Fin n → EuclideanSpace ℝ (Fin m) → ℝ}
    (hcont : ∀ i : Fin n, Continuous (f i)) : Continuous (globalObjective f) :=
  continuous_finset_sum' Finset.univ fun i _ ↦ hcont i

/-- Weak convexity of `globalObjective f` with modulus `∑ i, ρ i`. -/
theorem isWeaklyConvex_globalObjective {n m : ℕ} {ρ : Fin n → ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : ∀ i : Fin n, NonsmoothOptimization.IsWeaklyConvex (ρ i) (f i)) :
    NonsmoothOptimization.IsWeaklyConvex (∑ i : Fin n, ρ i) (globalObjective f) :=
  NonsmoothOptimization.IsWeaklyConvex.finset_sum Finset.univ fun i _ ↦ hf i

/-- Weak convexity of `globalObjective f` with uniform modulus `(n : ℝ) * ρ`. -/
theorem isWeaklyConvex_globalObjective_const {n m : ℕ} {ρ : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : ∀ i : Fin n, NonsmoothOptimization.IsWeaklyConvex ρ (f i)) :
    NonsmoothOptimization.IsWeaklyConvex ((n : ℝ) * ρ) (globalObjective f) := by
  simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
    isWeaklyConvex_globalObjective hf

/-- Local Lipschitz continuity of `globalObjective f` for continuous weakly convex agent
objectives. -/
theorem isLocallyLipschitzAt_globalObjective {n m : ℕ} {ρ : Fin n → ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : ∀ i : Fin n, NonsmoothOptimization.IsWeaklyConvex (ρ i) (f i))
    (hcont : ∀ i : Fin n, Continuous (f i)) (θ : EuclideanSpace ℝ (Fin m)) :
    VariationalAnalysis.IsLocallyLipschitzAt (globalObjective f) θ :=
  (isWeaklyConvex_globalObjective hf).isLocallyLipschitzAt (continuous_globalObjective hcont) θ

/-- Exact Clarke subdifferential sum rule for `globalObjective f` when each `f i` is continuous
and weakly convex. -/
theorem clarkeGradSet_globalObjective {n m : ℕ} {ρ : Fin n → ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : ∀ i : Fin n, NonsmoothOptimization.IsWeaklyConvex (ρ i) (f i))
    (hcont : ∀ i : Fin n, Continuous (f i)) (θ : EuclideanSpace ℝ (Fin m)) :
    NonsmoothOptimization.clarkeGradSet (globalObjective f) θ =
      ∑ i : Fin n, NonsmoothOptimization.clarkeGradSet (f i) θ :=
  NonsmoothOptimization.clarkeGradSet_finset_sum_of_isWeaklyConvex Finset.univ
    (fun i _ ↦ hf i) (fun i _ ↦ hcont i) θ

/-- `clarkeGradSet (globalObjective f)` is a Marchaud map on `EuclideanSpace ℝ (Fin m)`. -/
theorem isMarchaudMap_clarkeGradSet_globalObjective {n m : ℕ} {ρ : Fin n → ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : ∀ i : Fin n, NonsmoothOptimization.IsWeaklyConvex (ρ i) (f i))
    (hcont : ∀ i : Fin n, Continuous (f i)) :
    ODE.IsMarchaudMap (NonsmoothOptimization.clarkeGradSet (globalObjective f)) :=
  (isWeaklyConvex_globalObjective hf).isMarchaudMap_clarkeGradSet
    (continuous_globalObjective hcont)

/-- `clarkeGradSet (globalObjective f)` is a Bolte–Pauwels conservative field for
`globalObjective f`. -/
theorem isConservativeField_clarkeGradSet_globalObjective {n m : ℕ} {ρ : Fin n → ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : ∀ i : Fin n, NonsmoothOptimization.IsWeaklyConvex (ρ i) (f i))
    (hcont : ∀ i : Fin n, Continuous (f i)) :
    ODE.IsConservativeField (globalObjective f)
      (NonsmoothOptimization.clarkeGradSet (globalObjective f)) :=
  (isWeaklyConvex_globalObjective hf).isConservativeField_clarkeGradSet
    (continuous_globalObjective hcont)

/-- `globalObjective f` is a global differential-inclusion Lyapunov function for
`clarkeGradSet (globalObjective f)` relative to its Clarke critical set. -/
theorem isDiffInclusionLyapunov_clarkeGradSet_globalObjective {n m : ℕ} {ρ : Fin n → ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : ∀ i : Fin n, NonsmoothOptimization.IsWeaklyConvex (ρ i) (f i))
    (hcont : ∀ i : Fin n, Continuous (f i)) :
    ODE.IsDiffInclusionLyapunov (NonsmoothOptimization.clarkeGradSet (globalObjective f))
      {θ | (0 : EuclideanSpace ℝ (Fin m)) ∈
        NonsmoothOptimization.clarkeGradSet (globalObjective f) θ}
      (globalObjective f) :=
  (isWeaklyConvex_globalObjective hf).isDiffInclusionLyapunov_clarkeGradSet
    (continuous_globalObjective hcont)

section FiniteMaxGlobal

variable {n m : ℕ} {ι : Type*} (s : Fin n → Finset ι) (hs : ∀ i, (s i).Nonempty)
  {f : Fin n → ι → EuclideanSpace ℝ (Fin m) → ℝ}
  {g : Fin n → ι → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} {L : ℝ}

/-- Continuity of the global objective formed by summing finite maxima of $C^{1,1}$ functions. -/
theorem continuous_globalObjective_finset_sup'
    (hgrad : ∀ i, ∀ j ∈ s i, ∀ x, HasGradientAt (f i j) (g i j x) x) :
    Continuous (globalObjective fun i ↦ localMaxObjective (s i) (hs i) (f i)) :=
  continuous_globalObjective fun i ↦ continuous_localMaxObjective_of_hasGradientAt (s i) (hs i)
    (hgrad i)

/-- The global finite-sum objective of finite maxima of `L`-smooth functions is `(n * L)`-weakly
convex. -/
theorem isWeaklyConvex_globalObjective_finset_sup'
    (hgrad : ∀ i, ∀ j ∈ s i, ∀ x, HasGradientAt (f i j) (g i j x) x)
    (hlip : ∀ i, ∀ j ∈ s i, ∀ x y, ‖g i j x - g i j y‖ ≤ L * ‖x - y‖) :
    NonsmoothOptimization.IsWeaklyConvex ((n : ℝ) * L)
      (globalObjective fun i ↦ localMaxObjective (s i) (hs i) (f i)) :=
  isWeaklyConvex_globalObjective_const fun i ↦
    isWeaklyConvex_localMaxObjective (s i) (hs i) (hgrad i) (hlip i)

/-- Local Lipschitz continuity of the global finite-max objective. -/
theorem isLocallyLipschitzAt_globalObjective_finset_sup'
    (hgrad : ∀ i, ∀ j ∈ s i, ∀ x, HasGradientAt (f i j) (g i j x) x)
    (hlip : ∀ i, ∀ j ∈ s i, ∀ x y, ‖g i j x - g i j y‖ ≤ L * ‖x - y‖)
    (θ : EuclideanSpace ℝ (Fin m)) :
    VariationalAnalysis.IsLocallyLipschitzAt
      (globalObjective fun i ↦ localMaxObjective (s i) (hs i) (f i)) θ :=
  isLocallyLipschitzAt_globalObjective
    (fun i ↦ isWeaklyConvex_localMaxObjective (s i) (hs i) (hgrad i) (hlip i))
    (fun i ↦ continuous_localMaxObjective_of_hasGradientAt (s i) (hs i) (hgrad i)) θ

/-- Exact Danskin–Clarke sum formula for the global finite-max objective. -/
theorem clarkeGradSet_globalObjective_finset_sup'
    (hgrad : ∀ i, ∀ j ∈ s i, ∀ x, HasGradientAt (f i j) (g i j x) x)
    (hlip : ∀ i, ∀ j ∈ s i, ∀ x y, ‖g i j x - g i j y‖ ≤ L * ‖x - y‖)
    (θ : EuclideanSpace ℝ (Fin m)) :
    NonsmoothOptimization.clarkeGradSet
        (globalObjective fun i ↦ localMaxObjective (s i) (hs i) (f i)) θ =
      ∑ i : Fin n, convexHull ℝ ((fun j ↦ g i j θ) ''
        (activeSet (s i) (hs i) (f i) θ : Set ι)) := by
  rw [clarkeGradSet_globalObjective
    (fun i ↦ isWeaklyConvex_localMaxObjective (s i) (hs i) (hgrad i) (hlip i))
    (fun i ↦ continuous_localMaxObjective_of_hasGradientAt (s i) (hs i) (hgrad i)) θ]
  exact Finset.sum_congr rfl fun i _ ↦
    clarkeGradSet_localMaxObjective (s i) (hs i) (hgrad i) (hlip i) θ

/-- `clarkeGradSet` of the global finite-max objective is a Marchaud map. -/
theorem isMarchaudMap_clarkeGradSet_globalObjective_finset_sup'
    (hgrad : ∀ i, ∀ j ∈ s i, ∀ x, HasGradientAt (f i j) (g i j x) x)
    (hlip : ∀ i, ∀ j ∈ s i, ∀ x y, ‖g i j x - g i j y‖ ≤ L * ‖x - y‖) :
    ODE.IsMarchaudMap (NonsmoothOptimization.clarkeGradSet
      (globalObjective fun i ↦ localMaxObjective (s i) (hs i) (f i))) :=
  isMarchaudMap_clarkeGradSet_globalObjective
    (fun i ↦ isWeaklyConvex_localMaxObjective (s i) (hs i) (hgrad i) (hlip i))
    (fun i ↦ continuous_localMaxObjective_of_hasGradientAt (s i) (hs i) (hgrad i))

/-- `clarkeGradSet` of the global finite-max objective is a conservative field. -/
theorem isConservativeField_clarkeGradSet_globalObjective_finset_sup'
    (hgrad : ∀ i, ∀ j ∈ s i, ∀ x, HasGradientAt (f i j) (g i j x) x)
    (hlip : ∀ i, ∀ j ∈ s i, ∀ x y, ‖g i j x - g i j y‖ ≤ L * ‖x - y‖) :
    ODE.IsConservativeField
      (globalObjective fun i ↦ localMaxObjective (s i) (hs i) (f i))
      (NonsmoothOptimization.clarkeGradSet
        (globalObjective fun i ↦ localMaxObjective (s i) (hs i) (f i))) :=
  isConservativeField_clarkeGradSet_globalObjective
    (fun i ↦ isWeaklyConvex_localMaxObjective (s i) (hs i) (hgrad i) (hlip i))
    (fun i ↦ continuous_localMaxObjective_of_hasGradientAt (s i) (hs i) (hgrad i))

/-- Global differential-inclusion Lyapunov property for the finite-max global objective. -/
theorem isDiffInclusionLyapunov_clarkeGradSet_globalObjective_finset_sup'
    (hgrad : ∀ i, ∀ j ∈ s i, ∀ x, HasGradientAt (f i j) (g i j x) x)
    (hlip : ∀ i, ∀ j ∈ s i, ∀ x y, ‖g i j x - g i j y‖ ≤ L * ‖x - y‖) :
    ODE.IsDiffInclusionLyapunov
      (NonsmoothOptimization.clarkeGradSet
        (globalObjective fun i ↦ localMaxObjective (s i) (hs i) (f i)))
      {θ | (0 : EuclideanSpace ℝ (Fin m)) ∈ NonsmoothOptimization.clarkeGradSet
        (globalObjective fun i ↦ localMaxObjective (s i) (hs i) (f i)) θ}
      (globalObjective fun i ↦ localMaxObjective (s i) (hs i) (f i)) :=
  isDiffInclusionLyapunov_clarkeGradSet_globalObjective
    (fun i ↦ isWeaklyConvex_localMaxObjective (s i) (hs i) (hgrad i) (hlip i))
    (fun i ↦ continuous_localMaxObjective_of_hasGradientAt (s i) (hs i) (hgrad i))

private lemma finset_sum_singleton_set {α E : Type*} [AddCommMonoid E]
    (t : Finset α) (a : α → E) :
    (∑ i ∈ t, ({a i} : Set E)) = {∑ i ∈ t, a i} := by
  classical
  induction t using Finset.induction_on with
  | empty => ext y; simp
  | insert x u hxu ih =>
    rw [Finset.sum_insert hxu, ih, Finset.sum_insert hxu, Set.singleton_add_singleton]

/-- When every local active set is locally constant around `θ`, the global Clarke subdifferential
collapses to the singleton `{∑ i, g i (j₀ i) θ}` for any active selection `j₀`. -/
theorem clarkeGradSet_globalObjective_singleton_of_locallyConstant_activeSet
    (hgrad : ∀ i, ∀ j ∈ s i, ∀ x, HasGradientAt (f i j) (g i j x) x)
    (hlip : ∀ i, ∀ j ∈ s i, ∀ x y, ‖g i j x - g i j y‖ ≤ L * ‖x - y‖)
    {θ : EuclideanSpace ℝ (Fin m)}
    (hθ : ∀ i : Fin n, IsNonDegenerateActivePoint (s i) (hs i) (f i) θ)
    {j₀ : Fin n → ι} (hj₀ : ∀ i : Fin n, j₀ i ∈ activeSet (s i) (hs i) (f i) θ) :
    NonsmoothOptimization.clarkeGradSet
        (globalObjective fun i ↦ localMaxObjective (s i) (hs i) (f i)) θ =
      {∑ i : Fin n, g i (j₀ i) θ} := by
  rw [clarkeGradSet_globalObjective
    (fun i ↦ isWeaklyConvex_localMaxObjective (s i) (hs i) (hgrad i) (hlip i))
    (fun i ↦ continuous_localMaxObjective_of_hasGradientAt (s i) (hs i) (hgrad i)) θ]
  have hsingle : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      NonsmoothOptimization.clarkeGradSet (localMaxObjective (s i) (hs i) (f i)) θ =
        {g i (j₀ i) θ} := fun i _ ↦
    clarkeGradSet_singleton_of_locallyConstant_activeSet (s i) (hs i) (hgrad i) (hlip i)
      (hθ i) (hj₀ i)
  rw [Finset.sum_congr rfl hsingle, finset_sum_singleton_set]

end FiniteMaxGlobal

end GlobalObjectiveProperties

/-! ### 4. Boundedness, Martingale-Difference Noise, and Non-Vacuity Witness -/

section StochasticHelpers

/-- A sequence of stacked vectors `x : ℕ → PiLp 2 (fun _ : Fin n ↦ E)` has bounded range if
and only if each coordinate sequence `k ↦ x k i` has bounded range. -/
theorem isBounded_range_piLp_iff_forall {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    (x : ℕ → PiLp 2 fun _ : Fin n ↦ E) :
    Bornology.IsBounded (Set.range x) ↔
      ∀ i : Fin n, Bornology.IsBounded (Set.range fun k ↦ x k i) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : PiLp 2 fun _ : Fin n ↦ E)]
  simp only [Metric.isBounded_iff_subset_closedBall (0 : E), Set.range_subset_iff,
    Metric.mem_closedBall, dist_zero_right]
  refine ⟨fun ⟨C, hC⟩ i ↦ ⟨C, fun k ↦ (PiLp.norm_apply_le (x k) i).trans (hC k)⟩, fun h ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, fun k ↦ ?_⟩
    have hx0 : x k = 0 := by ext i; exact Fin.elim0 i
    simp [hx0]
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    choose B hB using h
    let M : ℝ := max 0 (Finset.univ.sup' Finset.univ_nonempty B)
    have hM : 0 ≤ M := le_max_left _ _
    refine ⟨Real.sqrt n * M, fun k ↦ ?_⟩
    have hle : ∀ i : Fin n, ‖x k i‖ ≤ M := fun i ↦
      (hB i k).trans ((Finset.le_sup' B (Finset.mem_univ i)).trans (le_max_right _ _))
    exact norm_piLp_le_sqrt_mul_of_forall hM (x k) hle

/-- Almost-everywhere boundedness of stacked iterates is equivalent to almost-everywhere
componentwise boundedness. -/
theorem ae_isBounded_range_iff_forall {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    (x : ℕ → Ω → PiLp 2 fun _ : Fin n ↦ E) :
    (∀ᵐ ω ∂μ, Bornology.IsBounded (Set.range fun k ↦ x k ω)) ↔
      ∀ᵐ ω ∂μ, ∀ i : Fin n, Bornology.IsBounded (Set.range fun k ↦ x k ω i) :=
  eventually_congr (Eventually.of_forall fun ω ↦ isBounded_range_piLp_iff_forall fun k ↦ x k ω)

/-- Boundedness of stacked iterates implies boundedness of the agent mean sequence. -/
theorem isBounded_range_agentMean_of_isBounded {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x : ℕ → PiLp 2 fun _ : Fin n ↦ E}
    (hx : Bornology.IsBounded (Set.range x)) :
    Bornology.IsBounded (Set.range fun k ↦ Matrix.agentMean (x k)) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : E)]
  obtain ⟨C, hC⟩ :=
    (Metric.isBounded_iff_subset_closedBall (0 : PiLp 2 fun _ : Fin n ↦ E)).mp hx
  refine ⟨C, Set.range_subset_iff.mpr fun k ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_agentMean_le_norm (x k)).trans
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hC (Set.mem_range_self k))

/-- Almost-everywhere boundedness of each agent's iterates implies almost-everywhere boundedness
of the agent mean iterates. -/
theorem ae_isBounded_range_agentMean_of_forall {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x : ℕ → Ω → PiLp 2 fun _ : Fin n ↦ E}
    (hx : ∀ᵐ ω ∂μ, ∀ i : Fin n, Bornology.IsBounded (Set.range fun k ↦ x k ω i)) :
    ∀ᵐ ω ∂μ, Bornology.IsBounded (Set.range fun k ↦ Matrix.agentMean (x k ω)) := by
  filter_upwards [(ae_isBounded_range_iff_forall x).mpr hx] with ω hω
  exact isBounded_range_agentMean_of_isBounded hω

/-- If each agent's noise sequence `k ω ↦ d k ω i` is a martingale-difference sequence, then the
agent-mean noise sequence `k ω ↦ Matrix.agentMean (d k ω)` is also a martingale-difference
sequence. -/
theorem isMartingaleDifference_agentMean_of_forall {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ℱ : MeasureTheory.Filtration ℕ mΩ} {μ : MeasureTheory.Measure Ω} {n : ℕ}
    {d : ℕ → Ω → PiLp 2 fun _ : Fin n ↦ E}
    (hd : ∀ i : Fin n, MeasureTheory.IsMartingaleDifference (fun k ω ↦ d k ω i) ℱ μ) :
    MeasureTheory.IsMartingaleDifference (fun k ω ↦ Matrix.agentMean (d k ω)) ℱ μ := by
  have hsum : ∀ s : Finset (Fin n),
      MeasureTheory.IsMartingaleDifference (fun k ω ↦ ∑ i ∈ s, d k ω i) ℱ μ := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      exact MeasureTheory.isMartingaleDifference_zero (E := E) ℱ μ
    | insert a t hat ih =>
      have heq : (fun k ω ↦ ∑ i ∈ insert a t, d k ω i) =
          fun k ω ↦ d k ω a + ∑ i ∈ t, d k ω i := by
        ext k ω; exact Finset.sum_insert hat
      rw [heq]
      exact (hd a).add ih
  have hsmul := (hsum Finset.univ).const_smul (n : ℝ)⁻¹
  simpa only [agentMean_fin_apply] using hsmul

/-- If each agent's noise `ω ↦ v ω i` belongs to `L^2(μ; E)`, then `ω ↦ Matrix.agentMean (v ω)`
belongs to `L^2(μ; E)`. -/
theorem memLp_agentMean_of_forall {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : MeasureTheory.Measure Ω} {n : ℕ}
    {v : Ω → PiLp 2 fun _ : Fin n ↦ E}
    (hv : ∀ i : Fin n, MeasureTheory.MemLp (fun ω ↦ v ω i) 2 μ) :
    MeasureTheory.MemLp (fun ω ↦ Matrix.agentMean (v ω)) 2 μ := by
  have hsum : MeasureTheory.MemLp (fun ω ↦ ∑ i : Fin n, v ω i) 2 μ :=
    MeasureTheory.memLp_finsetSum Finset.univ fun i _ ↦ hv i
  convert hsum.const_smul (n : ℝ)⁻¹ using 1
  ext ω
  simp

/-- Second-moment bound for the agent mean: if `0 ≤ R` and `∫ ω, ‖v ω i‖ ^ 2 ∂μ ≤ R` for each
agent `i`, then `∫ ω, ‖Matrix.agentMean (v ω)‖ ^ 2 ∂μ ≤ R`. -/
theorem integral_norm_agentMean_sq_le {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : MeasureTheory.Measure Ω} {n : ℕ}
    {R : ℝ} (hR : 0 ≤ R) {v : Ω → PiLp 2 fun _ : Fin n ↦ E}
    (hv_L2 : ∀ i : Fin n, MeasureTheory.MemLp (fun ω ↦ v ω i) 2 μ)
    (hv_bdd : ∀ i : Fin n, ∫ ω, ‖v ω i‖ ^ 2 ∂μ ≤ R) :
    ∫ ω, ‖Matrix.agentMean (v ω)‖ ^ 2 ∂μ ≤ R := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa [Matrix.agentMean_apply] using hR
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hi_int : ∀ i : Fin n, MeasureTheory.Integrable (fun ω ↦ ‖v ω i‖ ^ 2) μ := fun i ↦
    (hv_L2 i).integrable_norm_pow (by norm_num)
  have hm_int : MeasureTheory.Integrable (fun ω ↦ ‖Matrix.agentMean (v ω)‖ ^ 2) μ :=
    (memLp_agentMean_of_forall hv_L2).integrable_norm_pow (by norm_num)
  have hrhs_int : MeasureTheory.Integrable (fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖v ω i‖ ^ 2) μ :=
    (MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦ hi_int i).const_mul (n : ℝ)⁻¹
  calc ∫ ω, ‖Matrix.agentMean (v ω)‖ ^ 2 ∂μ
      ≤ ∫ ω, (n : ℝ)⁻¹ * ∑ i : Fin n, ‖v ω i‖ ^ 2 ∂μ :=
        MeasureTheory.integral_mono hm_int hrhs_int fun ω ↦ norm_agentMean_sq_le (v ω)
    _ = (n : ℝ)⁻¹ * ∫ ω, ∑ i : Fin n, ‖v ω i‖ ^ 2 ∂μ :=
        MeasureTheory.integral_const_mul _ _
    _ = (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, ‖v ω i‖ ^ 2 ∂μ := by
        rw [MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦ hi_int i]
    _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, R :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hv_bdd i) (inv_nonneg.mpr hn_pos.le)
    _ = R := by simp [hn_pos.ne']

/-- Under Robbins–Monro step sizes and bounded agentwise second moments, the agent-mean
martingale-difference noise satisfies `IsKushnerClarkNoise` almost surely. -/
theorem ae_isKushnerClarkNoise_agentMean {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ℱ : MeasureTheory.Filtration ℕ mΩ} {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsFiniteMeasure μ] {n : ℕ} {γ : ℕ → ℝ}
    (hγ : ProbabilityTheory.IsRobbinsMonroStepSize γ)
    {δM : ℕ → Ω → PiLp 2 fun _ : Fin n ↦ E}
    (hδM : ∀ i : Fin n, MeasureTheory.IsMartingaleDifference (fun k ω ↦ δM k ω i) ℱ μ)
    (hδM_L2 : ∀ i : Fin n, ∀ k : ℕ, MeasureTheory.MemLp (fun ω ↦ δM k ω i) 2 μ)
    {R : ℝ} (hR : 0 ≤ R) (hδM_bdd : ∀ i : Fin n, ∀ k : ℕ, ∫ ω, ‖δM k ω i‖ ^ 2 ∂μ ≤ R) :
    ∀ᵐ ω ∂μ, ProbabilityTheory.IsKushnerClarkNoise γ (fun k ↦ Matrix.agentMean (δM k ω)) :=
  ProbabilityTheory.ae_isKushnerClarkNoise_of_bdd_second_moment
    (isMartingaleDifference_agentMean_of_forall hδM)
    (fun k ↦ memLp_agentMean_of_forall fun i ↦ hδM_L2 i k)
    hγ
    ⟨R, fun k ↦ integral_norm_agentMean_sq_le hR (fun i ↦ hδM_L2 i k) (fun i ↦ hδM_bdd i k)⟩

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 1)`: the nonconvex finite-max $C^{1,1}$
objective `x ↦ |x 0| - (1 / 2) * ‖x‖ ^ 2` is `1`-weakly convex, not convex, and satisfies
`HasLocallyConstantActiveSet` with singular set `{0}` of volume zero. -/
theorem exists_nonconvex_localMaxObjective_locallyConstant_activeSet :
    ∃ (f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (g : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
      (∀ j ∈ (Finset.univ : Finset (Fin 2)), ∀ x, HasGradientAt (f j) (g j x) x) ∧
      (∀ j ∈ (Finset.univ : Finset (Fin 2)), ∀ x y, ‖g j x - g j y‖ ≤ 1 * ‖x - y‖) ∧
      NonsmoothOptimization.IsWeaklyConvex 1
        (localMaxObjective Finset.univ Finset.univ_nonempty f) ∧
      ¬ ConvexOn ℝ Set.univ (localMaxObjective Finset.univ Finset.univ_nonempty f) ∧
      HasLocallyConstantActiveSet Finset.univ Finset.univ_nonempty f := by
  let e : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun j x ↦
    (if j = 0 then x 0 else -x 0) - (1 / 2 : ℝ) * ‖x‖ ^ 2
  let g : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun j x ↦
    (if j = 0 then e else -e) - x
  have hinner_e : ∀ x : EuclideanSpace ℝ (Fin 1), ⟪e, x⟫_ℝ = x 0 := fun x ↦ by
    simp [e, PiLp.inner_apply]
  have hgrad_e : ∀ x : EuclideanSpace ℝ (Fin 1),
      HasGradientAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ (y 0 : ℝ)) e x := fun x ↦ by
    let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0
    have hL : L = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) e := by
      ext y; simp [L, InnerProductSpace.toDual_apply_apply, hinner_e]
    rw [hasGradientAt_iff_hasFDerivAt, ← hL]
    exact L.hasFDerivAt
  have hnorm_sq : ∀ y : EuclideanSpace ℝ (Fin 1), ‖y‖ ^ 2 = y 0 ^ 2 := fun y ↦ by
    rw [PiLp.norm_sq_eq_of_L2]; simp
  have hgrad_sq : ∀ x : EuclideanSpace ℝ (Fin 1),
      HasGradientAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) x x := fun x ↦ by
    have hmul := ((hgrad_e x).hasFDerivAt.mul (hgrad_e x).hasFDerivAt).const_mul (1 / 2 : ℝ)
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hmul using 1
    · ext y; simp [hnorm_sq y, sq]
    · ext y
      have hx_eq : x = (x 0) • e := by ext i; fin_cases i; simp [e]
      conv_lhs => rw [hx_eq]
      simp [InnerProductSpace.toDual_apply_apply, hinner_e]
      ring
  have hgrad : ∀ j ∈ (Finset.univ : Finset (Fin 2)), ∀ x, HasGradientAt (f j) (g j x) x := by
    intro j _ x
    fin_cases j
    · dsimp [f, g]
      rw [hasGradientAt_iff_hasFDerivAt, map_sub]
      exact (hgrad_e x).hasFDerivAt.sub (hgrad_sq x).hasFDerivAt
    · dsimp [f, g]
      rw [hasGradientAt_iff_hasFDerivAt, map_sub, map_neg]
      exact (hgrad_e x).hasFDerivAt.neg.sub (hgrad_sq x).hasFDerivAt
  have hlip : ∀ j ∈ (Finset.univ : Finset (Fin 2)), ∀ x y, ‖g j x - g j y‖ ≤ 1 * ‖x - y‖ := by
    intro j _ x y
    fin_cases j <;> simp [g, norm_sub_rev]
  have he1 : ‖e‖ = 1 := by
    have hsq : ‖e‖ ^ 2 = 1 := by rw [PiLp.norm_sq_eq_of_L2]; simp [e]
    nlinarith [norm_nonneg e]
  have hnot_conv :
      ¬ ConvexOn ℝ Set.univ (localMaxObjective Finset.univ Finset.univ_nonempty f) := by
    intro hc
    have hineq := hc.2 (Set.mem_univ (0 : EuclideanSpace ℝ (Fin 1)))
      (Set.mem_univ ((2 : ℝ) • e)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hval0 : localMaxObjective Finset.univ Finset.univ_nonempty f 0 = 0 := by
      simp [localMaxObjective_apply, f]
    have hval2 : localMaxObjective Finset.univ Finset.univ_nonempty f ((2 : ℝ) • e) = 0 := by
      have h0 : f 0 ((2 : ℝ) • e) = 0 := by
        simp [f, e, norm_smul, he1]; norm_num
      have h1 : f 1 ((2 : ℝ) • e) = -4 := by
        simp [f, e, norm_smul, he1]; norm_num
      have hsup : Finset.univ.sup' Finset.univ_nonempty (fun j ↦ f j ((2 : ℝ) • e)) =
          max (f 0 ((2 : ℝ) • e)) (f 1 ((2 : ℝ) • e)) := by
        rw [le_antisymm_iff]
        refine ⟨Finset.sup'_le _ _ fun j _ ↦ ?_, max_le ?_ ?_⟩
        · fin_cases j <;> simp
        · exact Finset.le_sup' (fun j ↦ f j _) (Finset.mem_univ 0)
        · exact Finset.le_sup' (fun j ↦ f j _) (Finset.mem_univ 1)
      rw [localMaxObjective_apply, hsup, h0, h1]
      norm_num
    have hval1 : localMaxObjective Finset.univ Finset.univ_nonempty f e = (1 / 2 : ℝ) := by
      have h0 : f 0 e = 1 / 2 := by simp [f, e, he1]; norm_num
      have h1 : f 1 e = -3 / 2 := by simp [f, e, he1]; norm_num
      have hsup : Finset.univ.sup' Finset.univ_nonempty (fun j ↦ f j e) =
          max (f 0 e) (f 1 e) := by
        rw [le_antisymm_iff]
        refine ⟨Finset.sup'_le _ _ fun j _ ↦ ?_, max_le ?_ ?_⟩
        · fin_cases j <;> simp
        · exact Finset.le_sup' (fun j ↦ f j _) (Finset.mem_univ 0)
        · exact Finset.le_sup' (fun j ↦ f j _) (Finset.mem_univ 1)
      rw [localMaxObjective_apply, hsup, h0, h1]
      norm_num
    have hmid : (1 / 2 : ℝ) • (0 : EuclideanSpace ℝ (Fin 1)) + (1 / 2 : ℝ) • ((2 : ℝ) • e) = e := by
      simp [smul_smul]
    rw [hmid, hval1, hval0, hval2] at hineq
    norm_num at hineq
  have hloc : HasLocallyConstantActiveSet Finset.univ Finset.univ_nonempty f := by
    refine ⟨{0}, MeasureTheory.measure_singleton (0 : EuclideanSpace ℝ (Fin 1)), fun x hx ↦ ?_⟩
    have hx0 : x 0 ≠ 0 := by
      intro h0; apply hx; ext i; fin_cases i; exact h0
    have hact_pos : ∀ y : EuclideanSpace ℝ (Fin 1), 0 < y 0 →
        activeSet Finset.univ Finset.univ_nonempty f y = {0} := by
      intro y hy
      ext j
      rw [mem_activeSet_iff, Finset.mem_singleton]
      have hlt : f 1 y < f 0 y := by simp [f]; linarith
      have hmax : localMaxObjective Finset.univ Finset.univ_nonempty f y = f 0 y := by
        refine le_antisymm (Finset.sup'_le _ _ fun k _ ↦ ?_)
          (Finset.le_sup' (fun k ↦ f k y) (Finset.mem_univ 0))
        fin_cases k
        · exact le_rfl
        · exact hlt.le
      rw [hmax]
      fin_cases j
      · simp
      · simp [hlt.ne]
    have hact_neg : ∀ y : EuclideanSpace ℝ (Fin 1), y 0 < 0 →
        activeSet Finset.univ Finset.univ_nonempty f y = {1} := by
      intro y hy
      ext j
      rw [mem_activeSet_iff, Finset.mem_singleton]
      have hlt : f 0 y < f 1 y := by simp [f]; linarith
      have hmax : localMaxObjective Finset.univ Finset.univ_nonempty f y = f 1 y := by
        refine le_antisymm (Finset.sup'_le _ _ fun k _ ↦ ?_)
          (Finset.le_sup' (fun k ↦ f k y) (Finset.mem_univ 1))
        fin_cases k
        · exact hlt.le
        · exact le_rfl
      rw [hmax]
      fin_cases j
      · simp [hlt.ne]
      · simp
    rcases lt_or_gt_of_ne hx0 with hxneg | hxpos
    · refine ⟨-x 0, neg_pos.mpr hxneg, fun z hz ↦ ?_⟩
      have hdist : |z 0 - x 0| < -x 0 :=
        (PiLp.norm_apply_le (z - x) 0).trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hz)
      have hzneg : z 0 < 0 := by linarith [(abs_lt.mp hdist).2]
      rw [hact_neg z hzneg, hact_neg x hxneg]
    · refine ⟨x 0, hxpos, fun z hz ↦ ?_⟩
      have hdist : |z 0 - x 0| < x 0 :=
        (PiLp.norm_apply_le (z - x) 0).trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hz)
      have hzpos : 0 < z 0 := by linarith [(abs_lt.mp hdist).1]
      rw [hact_pos z hzpos, hact_pos x hxpos]
  exact ⟨f, g, hgrad, hlip, isWeaklyConvex_localMaxObjective Finset.univ Finset.univ_nonempty hgrad
    hlip, hnot_conv, hloc⟩

end StochasticHelpers

end Papers.arxiv_1911_00844

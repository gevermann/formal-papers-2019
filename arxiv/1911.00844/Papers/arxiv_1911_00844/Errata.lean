module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vyacheslav Kungurtsev, "Distributed
   Stochastic Nonsmooth Nonconvex Optimization", arXiv:1911.00844v1,
   https://arxiv.org/abs/1911.00844. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.InclusionInvariance.LyapunovConvergence
public import PaperLib.LinearAlgebra.Matrix.StochasticConsensus
public import PaperLib.Optimization.NonsmoothOptimization.WeakClarkeCalculus
public import PaperLib.Probability.StochasticApproximation.MartingaleDifference
public import PaperLib.Probability.StochasticApproximation.StepSize
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi

/-!
# Formalization Notes Counterexamples for `arXiv:1911.00844v1`

Concrete, compiling Lean 4 counterexamples on genuine canonical carriers demonstrating six
mathematical discrepancies in the compiled source text of Vyacheslav Kungurtsev,
*Distributed Stochastic Nonsmooth Nonconvex Optimization*, `arXiv:1911.00844v1`
(`main.tex`, `ll. 1–589`), together with the repaired conditions
where applicable:

1. **Graph / weight matrix sign and algorithm update errors**
   (Eqs. (4)–(5), `ll. 146–156, 285, 296, 392`):
   - `not_doublyStochastic_sub_weight_and_kronIdMap_one_sub`: setting `L = I - W` where `W` has
     positive off-diagonals and row sums `1` yields negative off-diagonals and zero row sums,
     failing double stochasticity and annihilating consensus vectors under `(I_n - W) ⊗ I_m`.
   - `algstep_duplicate_y_ne_kronIdMap`: Eq. (4) (`l. 285`) uses agent `i`'s own gradient
     estimate `y_{(i)}^ν` inside the neighbor sum instead of `y_{(j)}^ν`, disagreeing with the
     intended Kronecker mixing step `(W ⊗ I_m)(x^ν - γ^ν y^ν)`.
2. **Mean iterate normalization, dimension, stepsize, and sign errors**
   (Eq. (8), `ll. 359, 392–395, 405–410, 429`):
   - `agentMean_eq_replicate_ne_kronIdMap_one_one_transpose`: `l. 359` omits `1 / n` in
     `\bar{x}^k = (1_n 1_n^T ⊗ I_m) x^k`, scaling consensus iterates by `n`.
   - `agentMean_update_missing_stepsize_and_dim`: `ll. 393, 405, 408` sum over `1 / m ∑_{i=1}^m`
     instead of `1 / n ∑_{i=1}^n`, omit `γ^k`, and flip the drift sign relative to `l. 429`.
3. **Quantifier swap in Assumption 3** (`ll. 201–207`):
   - `not_assumption3_literal_abs_real`: `|x| = max(x, -x)` satisfies the intended pointwise
     active-set regularity and measure-zero singular set, yet refutes the literal second disjunct
     (`∃ D > 0, ∀ x, ∀ z ∈ B_o(x, D), A(x) = A(z)`) at smooth points `x = 1`.
4. **Missing equicontinuity / uniform Cesàro convergence in Theorem 1** (`ll. 424–461`):
   - `kushner_literal_counterexample`: deterministic bounded process `X^k = 1 + 1 / (k + 1)` with
     Marchaud `G(x) = {x}`, Robbins–Monro slowly varying `γ^k = 1 / (k + 1)`, continuous
     uniformly locally bounded `g_k` satisfying `g_k(x) → x` pointwise everywhere (hence exact
     pointwise Cesàro limit to `G(x)`), yet `X^k → 1` is neither a trajectory of `\dot{X} ∈ -G(X)`
     nor convergent to any internally chain transitive set of `G`.
5. **Failure of discrete zero-set avoidance under nonzero martingale noise**
   (Theorem 2, `ll. 497–504`):
   - `exists_nonzero_martingale_noise_always_in_singular_set`: on `3` agents in `ℝ²` with
     `f_i(u, v) = |u| + v² / 2`, singular hyperplane `Z = {0} × ℝ` of measure zero,
     initialization outside `Z`, and strictly nonzero Rademacher martingale-difference noise
     along the `v`-axis, all standing assumptions hold while `x^k_{(i)} ∈ Z` and
     `agentMean (x^k) ∈ Z` for every `k ≥ 1` with probability `1`.
6. **Misstated Davis–Drusvyatskiy Sard condition in Theorem 3** (`ll. 516–530`):
   - `not_dense_criticalSet_quadratic_and_empty_interior_criticalValues`: smooth strongly convex
     quadratic `F(θ) = (3 / 2) θ²` satisfies Assumption 3 everywhere, yet its stationary set `{0}`
     is not dense in `ℝ`, whereas the true Sard condition `interior (F '' criticalSet) = ∅`
     holds.

## Main declarations

- `Papers.arxiv_1911_00844.algstepUpdate`
- `Papers.arxiv_1911_00844.not_doublyStochastic_sub_weight_and_kronIdMap_one_sub`
- `Papers.arxiv_1911_00844.algstep_duplicate_y_ne_kronIdMap`
- `Papers.arxiv_1911_00844.agentMean_eq_replicate_ne_kronIdMap_one_one_transpose`
- `Papers.arxiv_1911_00844.agentMean_update_missing_stepsize_and_dim`
- `Papers.arxiv_1911_00844.activeFinset`
- `Papers.arxiv_1911_00844.not_assumption3_literal_abs_real`
- `Papers.arxiv_1911_00844.kushner_literal_counterexample`
- `Papers.arxiv_1911_00844.exists_nonzero_martingale_noise_always_in_singular_set`
- `Papers.arxiv_1911_00844.not_dense_criticalSet_quadratic_and_empty_interior_criticalValues`

## Source correspondence

- Compiled source `main.tex` (`ll. 1–589`):
  - `ll. 146–156, 296, 392`: `not_doublyStochastic_sub_weight_and_kronIdMap_one_sub`.
  - `l. 285` (Eq. (4)) vs `l. 296` (Eq. (5)): `algstepUpdate`, `algstep_duplicate_y_ne_kronIdMap`.
  - `ll. 359, 392–395, 405–410, 429` (Eq. (8) and following display):
    `agentMean_eq_replicate_ne_kronIdMap_one_one_transpose`,
    `agentMean_update_missing_stepsize_and_dim`.
  - `ll. 201–207` (Assumption 3): `activeFinset`, `not_assumption3_literal_abs_real`.
  - `ll. 424–461` (Theorem 1): `kushner_literal_counterexample`.
  - `ll. 497–504` (Theorem 2): `exists_nonzero_martingale_noise_always_in_singular_set`.
  - `ll. 516–530` (Theorem 3): `not_dense_criticalSet_quadratic_and_empty_interior_criticalValues`.

## Formalization Notes

All six documented discrepancies above are formalized with self-contained counterexamples; see
`README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_1911_00844

open Filter Finset Function MeasureTheory Metric ProbabilityTheory Set
open scoped NNReal ENNReal Topology InnerProductSpace Matrix

/-! ### 1. Graph Matrix Sign, Kronecker Update, and Mean-Iterate Discrepancies -/

section GraphAndMeanErrata

/-- Literal coordinate-wise neighbor update from the paper's per-agent algorithm step, using
agent `i`'s own gradient estimate `y i` across all neighbor terms weighted by `W i j`. -/
def algstepUpdate {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (W : Matrix ι ι ℝ) (x y : PiLp 2 fun _ : ι ↦ E) (γ : ℝ) :
    PiLp 2 fun _ : ι ↦ E :=
  WithLp.toLp 2 fun i ↦ W i i • (x i - γ • y i) +
    ∑ j ∈ Finset.univ.erase i, W i j • (x j - γ • y i)

/-- Definitional unfolding of `algstepUpdate`. -/
lemma algstepUpdate_def {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (W : Matrix ι ι ℝ) (x y : PiLp 2 fun _ : ι ↦ E) (γ : ℝ) :
    algstepUpdate W x y γ = WithLp.toLp 2 fun i ↦
      W i i • (x i - γ • y i) + ∑ j ∈ Finset.univ.erase i, W i j • (x j - γ • y i) := rfl

/-- Coordinate formula for `algstepUpdate`. -/
@[simp, grind =]
lemma algstepUpdate_apply {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (W : Matrix ι ι ℝ) (x y : PiLp 2 fun _ : ι ↦ E) (γ : ℝ) (i : ι) :
    algstepUpdate W x y γ i =
      W i i • (x i - γ • y i) + ∑ j ∈ Finset.univ.erase i, W i j • (x j - γ • y i) := rfl

/-- Counterexample for setting `L = I - A` doubly stochastic and using `(I - A) ⊗ I` in the
Kronecker update: for any nonempty row-sum-one matrix `A`, `1 - A` has zero row sums (not `1`)
and negative off-diagonals wherever `A` has positive off-diagonals, and on `Fin 3` the symmetric
doubly stochastic matrix `Matrix.finThreeCycleAvgMatrix` (with `disagreementSpectralRadius < 1`)
produces `(1 - W) 0 1 = -1 / 4 < 0`, `(1 - W) *ᵥ 1 = 0`, and annihilates consensus vectors. -/
theorem not_doublyStochastic_sub_weight_and_kronIdMap_one_sub :
    (∀ {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (A : Matrix ι ι ℝ),
      Matrix.mulVec A (fun _ ↦ 1) = (fun _ ↦ 1) →
      Matrix.mulVec (1 - A) (fun _ ↦ 1) = 0 ∧
        Matrix.mulVec (1 - A) (fun _ ↦ 1) ≠ (fun _ ↦ 1) ∧
        ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (z : E),
          Matrix.kronIdMap (1 - A) (WithLp.toLp 2 fun _ : ι ↦ z) = 0) ∧
    (∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ),
      (∃ i j : ι, i ≠ j ∧ 0 < A i j) → ∃ i j : ι, (1 - A) i j < 0) ∧
    (let W := Matrix.finThreeCycleAvgMatrix
     let L : Matrix (Fin 3) (Fin 3) ℝ := 1 - W
     let x₀ : PiLp 2 (fun _ : Fin 3 ↦ ℝ) := WithLp.toLp 2 (fun _ ↦ 1)
     (∀ i j, 0 ≤ W i j) ∧ (∀ i j, i ≠ j → 0 < W i j) ∧
       Matrix.mulVec W (fun _ ↦ 1) = (fun _ ↦ 1) ∧
       Matrix.disagreementSpectralRadius W (Matrix.householderDisagreementBasis 2)
         Matrix.isHermitian_finThreeCycleAvgMatrix < 1 ∧
       L 0 1 = -1 / 4 ∧ L 0 1 < 0 ∧ Matrix.mulVec L (fun _ ↦ 1) = 0 ∧
       Matrix.kronIdMap L (x₀ - (1 / 2 : ℝ) • 0) = 0 ∧
       Matrix.kronIdMap L (x₀ - (1 / 2 : ℝ) • 0) ≠ x₀ ∧
       Matrix.kronIdMap W (x₀ - (1 / 2 : ℝ) • 0) = x₀) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ι _ _ _ A hA1
    have hrow : Matrix.mulVec (1 - A) (fun _ ↦ 1) = 0 := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, hA1, sub_self]
    refine ⟨hrow, fun heq ↦ ?_, fun z ↦ ?_⟩
    · obtain ⟨i₀⟩ := ‹Nonempty ι›
      have h01 := congrFun (hrow.symm.trans heq) i₀
      change (0 : ℝ) = 1 at h01
      norm_num at h01
    · ext i
      have hi : ∑ j : ι, A i j = 1 := by
        simpa [Matrix.mulVec, dotProduct] using congrFun hA1 i
      simp only [Matrix.kronIdMap_apply, Matrix.sub_apply, Matrix.one_apply, sub_smul, ite_smul,
        one_smul, zero_smul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte, ← Finset.sum_smul, hi, sub_self, PiLp.zero_apply]
  · intro ι _ _ A ⟨i, j, hij, hpos⟩
    refine ⟨i, j, ?_⟩
    simp [Matrix.sub_apply, hij, hpos]
  · dsimp only
    let W := Matrix.finThreeCycleAvgMatrix
    let L : Matrix (Fin 3) (Fin 3) ℝ := 1 - W
    let x₀ : PiLp 2 (fun _ : Fin 3 ↦ ℝ) := WithLp.toLp 2 (fun _ ↦ 1)
    have hnn : ∀ i j, 0 ≤ W i j := fun i j ↦ by
      rw [show W i j = Matrix.finThreeCycleAvgMatrix i j from rfl,
        Matrix.finThreeCycleAvgMatrix_apply]
      split_ifs <;> norm_num
    have hoff : ∀ i j, i ≠ j → 0 < W i j := fun i j hij ↦ by
      rw [show W i j = Matrix.finThreeCycleAvgMatrix i j from rfl,
        Matrix.finThreeCycleAvgMatrix_apply, ite_eq_right hij]
      norm_num
    have hW1 : Matrix.mulVec W (fun _ ↦ 1) = fun _ ↦ 1 :=
      Matrix.finThreeCycleAvgMatrix_mulVec_one
    have hβ := Matrix.finThreeCycleAvgMatrix_disagreementSpectralRadius.2
    have hL01 : L 0 1 = -1 / 4 := by
      simp [L, W]; norm_num
    have hL1 : Matrix.mulVec L (fun _ ↦ 1) = 0 := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, hW1, sub_self]
    have hkL : Matrix.kronIdMap L (x₀ - (1 / 2 : ℝ) • 0) = 0 := by
      rw [smul_zero, sub_zero]
      ext i
      fin_cases i <;>
        simp [L, W, x₀, Matrix.kronIdMap_apply, Fin.sum_univ_three] <;> norm_num
    have hkL_ne : Matrix.kronIdMap L (x₀ - (1 / 2 : ℝ) • 0) ≠ x₀ := fun h ↦ by
      rw [hkL] at h
      have h0 : (0 : ℝ) = 1 := congrFun (congrArg WithLp.ofLp h) 0
      norm_num at h0
    have hkW : Matrix.kronIdMap W (x₀ - (1 / 2 : ℝ) • 0) = x₀ := by
      rw [smul_zero, sub_zero]
      ext i
      fin_cases i <;>
        simp [W, x₀, Matrix.kronIdMap_apply, Fin.sum_univ_three] <;> norm_num
    exact ⟨hnn, hoff, hW1, hβ, hL01, by linarith, hL1, hkL, hkL_ne, hkW⟩

/-- Counterexample showing that the coordinate-wise update `algstepUpdate` (using `y_{(i)}^ν` inside
the neighbor sum) differs from the intended Kronecker mixing step `Matrix.kronIdMap W (x - γ • y)`
even for smooth convex quadratic agent objectives on `Fin 3` initialized at consensus `0`. -/
theorem algstep_duplicate_y_ne_kronIdMap :
    let W := Matrix.finThreeCycleAvgMatrix
    let c : Fin 3 → ℝ := ![0, 3, 1]
    let f : Fin 3 → ℝ → ℝ := fun i θ ↦ c i * θ + (1 / 2) * θ ^ 2
    let x₀ : PiLp 2 (fun _ : Fin 3 ↦ ℝ) := WithLp.toLp 2 (fun _ ↦ 0)
    let y₀ : PiLp 2 (fun _ : Fin 3 ↦ ℝ) := WithLp.toLp 2 c
    (∀ i, HasGradientAt (f i) (y₀ i) (x₀ i)) ∧
      algstepUpdate W x₀ y₀ 1 0 = 0 ∧
      Matrix.kronIdMap W (x₀ - (1 : ℝ) • y₀) 0 = -1 ∧
      algstepUpdate W x₀ y₀ 1 ≠ Matrix.kronIdMap W (x₀ - (1 : ℝ) • y₀) := by
  dsimp only
  let W := Matrix.finThreeCycleAvgMatrix
  let c : Fin 3 → ℝ := ![0, 3, 1]
  let f : Fin 3 → ℝ → ℝ := fun i θ ↦ c i * θ + (1 / 2) * θ ^ 2
  let x₀ : PiLp 2 (fun _ : Fin 3 ↦ ℝ) := WithLp.toLp 2 (fun _ ↦ 0)
  let y₀ : PiLp 2 (fun _ : Fin 3 ↦ ℝ) := WithLp.toLp 2 c
  have hgrad : ∀ i, HasGradientAt (f i) (y₀ i) (x₀ i) := fun i ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    have h1 : HasFDerivAt (fun θ : ℝ ↦ c i * θ) ((c i) • ContinuousLinearMap.id ℝ ℝ) 0 :=
      (hasFDerivAt_id (0 : ℝ)).const_mul (c i)
    have h2 : HasFDerivAt (fun θ : ℝ ↦ (1 / 2 : ℝ) * θ ^ 2) (0 : ℝ →L[ℝ] ℝ) 0 := by
      refine (((hasFDerivAt_id (0 : ℝ)).pow 2).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
      ext
      simp
    have h12 : HasFDerivAt (f i) (InnerProductSpace.toDual ℝ ℝ (y₀ i)) (x₀ i) := by
      refine (h1.add h2).congr_fderiv ?_
      ext
      simp [y₀, InnerProductSpace.toDual_apply_apply, mul_comm]
    exact h12
  have halg : algstepUpdate W x₀ y₀ 1 0 = 0 := by
    simp [algstepUpdate_apply, W, x₀, y₀, c]
  have hkron : Matrix.kronIdMap W (x₀ - (1 : ℝ) • y₀) 0 = -1 := by
    simp [W, x₀, y₀, c, Matrix.kronIdMap_apply, Fin.sum_univ_three]
    norm_num
  refine ⟨hgrad, halg, hkron, fun heq ↦ ?_⟩
  have h0 := congrFun (congrArg WithLp.ofLp heq) 0
  rw [halg, hkron] at h0
  norm_num at h0

/-- Counterexample showing that `(1_n 1_nᵀ ⊗ I_m) x` without the normalizing factor `1 / n`
scales consensus iterates by `n` (`3 ≠ 1` on `3` agents in `ℝ²`), violating consensus-error
vanishing `‖\bar{x}^k - x^k_{(i)}‖ → 0` even at exact consensus. -/
theorem agentMean_eq_replicate_ne_kronIdMap_one_one_transpose :
    let J : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of (fun _ _ ↦ 1)
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let x₀ : PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 2)) := WithLp.toLp 2 (fun _ ↦ v)
    Matrix.agentMean x₀ = v ∧
      Matrix.kronIdMap J x₀ = (3 : ℝ) • x₀ ∧
      Matrix.kronIdMap J x₀ 0 ≠ x₀ 0 ∧
      ‖Matrix.kronIdMap J x₀ 0 - x₀ 0‖ = 2 := by
  dsimp only
  let J : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of (fun _ _ ↦ 1)
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let x₀ : PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 2)) := WithLp.toLp 2 (fun _ ↦ v)
  have hmean : Matrix.agentMean x₀ = v := Matrix.agentMean_replicate v
  have hkron : Matrix.kronIdMap J x₀ = (3 : ℝ) • x₀ := by
    ext i j
    simp [J, x₀, Matrix.kronIdMap_apply]
  have hne : Matrix.kronIdMap J x₀ 0 ≠ x₀ 0 := fun h ↦ by
    have h0 := congrFun (congrArg WithLp.ofLp h) 0
    simp [hkron, x₀, v] at h0
  have hnorm : ‖Matrix.kronIdMap J x₀ 0 - x₀ 0‖ = 2 := by
    rw [hkron]
    have hdiff : ((3 : ℝ) • x₀) 0 - x₀ 0 = (2 : ℝ) • v := by
      ext j
      simp [x₀, v]
      ring
    rw [hdiff, norm_smul, Real.norm_of_nonneg (by norm_num)]
    have hv : ‖v‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, PiLp.norm_sq_eq_of_L2]
      simp [v, Fin.sum_univ_two]
    rw [hv, mul_one]
  exact ⟨hmean, hkron, hne, hnorm⟩

/-- Counterexample for the mean-iterate update formulas (`n = 3` agents, `m = 2` dimension,
`γ = 1 / 2`): dividing by `m` and summing over `Fin m`, omitting `γ`, or dropping the minus sign
relative to the differential-inclusion drift each yield an incorrect mean iterate. -/
theorem agentMean_update_missing_stepsize_and_dim :
    let W := Matrix.finThreeCycleAvgMatrix
    let γ : ℝ := 1 / 2
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let x₀ : PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 2)) := WithLp.toLp 2 (fun _ ↦ v)
    let y₀ : PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 2)) := WithLp.toLp 2 (fun _ ↦ v)
    let trueNext := Matrix.agentMean (Matrix.kronIdMap W (x₀ - γ • y₀))
    let literalNoStepDimM :=
      Matrix.agentMean x₀ - (2 : ℝ)⁻¹ • ∑ i : Fin 2, y₀ ⟨i.val, by omega⟩
    let literalNoStepDimN :=
      Matrix.agentMean x₀ - (3 : ℝ)⁻¹ • ∑ i : Fin 3, y₀ i
    let literalWrongSign := Matrix.agentMean x₀ + γ • Matrix.agentMean y₀
    trueNext = WithLp.toLp 2 ![1 / 2, 0] ∧
      literalNoStepDimM = 0 ∧ literalNoStepDimM ≠ trueNext ∧
      literalNoStepDimN = 0 ∧ literalNoStepDimN ≠ trueNext ∧
      literalWrongSign = WithLp.toLp 2 ![3 / 2, 0] ∧ literalWrongSign ≠ trueNext := by
  dsimp only
  let W := Matrix.finThreeCycleAvgMatrix
  let γ : ℝ := 1 / 2
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let x₀ : PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 2)) := WithLp.toLp 2 (fun _ ↦ v)
  let y₀ : PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 2)) := WithLp.toLp 2 (fun _ ↦ v)
  have htrue : Matrix.agentMean (Matrix.kronIdMap W (x₀ - γ • y₀)) =
      WithLp.toLp 2 ![1 / 2, 0] := by
    rw [Matrix.agentMean_kronIdMap_of_rowSum Matrix.isHermitian_finThreeCycleAvgMatrix
      Matrix.finThreeCycleAvgMatrix_mulVec_one]
    ext j
    fin_cases j <;> simp [Matrix.agentMean_apply, x₀, y₀, v, γ]; norm_num
  have hdimM : Matrix.agentMean x₀ - (2 : ℝ)⁻¹ • ∑ i : Fin 2, y₀ ⟨i.val, by omega⟩ = 0 := by
    ext j
    fin_cases j <;> simp [Matrix.agentMean_apply, x₀, y₀, v]
  have hdimN : Matrix.agentMean x₀ - (3 : ℝ)⁻¹ • ∑ i : Fin 3, y₀ i = 0 := by
    ext j
    fin_cases j <;> simp [Matrix.agentMean_apply, x₀, y₀, v]
  have hsign : Matrix.agentMean x₀ + γ • Matrix.agentMean y₀ = WithLp.toLp 2 ![3 / 2, 0] := by
    ext j
    fin_cases j <;> simp [Matrix.agentMean_apply, x₀, y₀, v, γ]; norm_num
  have hne0 : (0 : EuclideanSpace ℝ (Fin 2)) ≠ WithLp.toLp 2 ![1 / 2, 0] := fun h ↦ by
    have h0 := congrFun (congrArg WithLp.ofLp h) 0
    simp at h0
  have hneSign : WithLp.toLp 2 (![3 / 2, 0] : Fin 2 → ℝ) ≠ WithLp.toLp 2 ![1 / 2, 0] := fun h ↦ by
    have h0 := congrFun (congrArg WithLp.ofLp h) 0
    simp at h0
    norm_num at h0
  exact ⟨htrue, hdimM, hdimM.symm ▸ htrue.symm ▸ hne0, hdimN, hdimN.symm ▸ htrue.symm ▸ hne0,
    hsign, hsign.symm ▸ htrue.symm ▸ hneSign⟩

end GraphAndMeanErrata

/-! ### 2. Assumption 3 Quantifier Order Counterexample (`|x| = max(x, -x)`) -/

section Assumption3Erratum

/-- Finite active index set `{j ∈ s | sup_{k ∈ s} f k x = f j x}` at `x`. -/
noncomputable def activeFinset {ι E : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → E → ℝ)
    (x : E) : Finset ι :=
  let : DecidablePred (fun j ↦ s.sup' hs (fun k ↦ f k x) = f j x) := Classical.decPred _
  s.filter (fun j ↦ s.sup' hs (fun k ↦ f k x) = f j x)

/-- Definitional unfolding of `activeFinset`. -/
lemma activeFinset_def {ι E : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → E → ℝ) (x : E) :
    activeFinset s hs f x =
      let : DecidablePred (fun j ↦ s.sup' hs (fun k ↦ f k x) = f j x) := Classical.decPred _
      s.filter (fun j ↦ s.sup' hs (fun k ↦ f k x) = f j x) := rfl

/-- Membership characterization for `activeFinset`. -/
@[simp, grind =]
lemma mem_activeFinset_iff {ι E : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → E → ℝ)
    (x : E) (j : ι) :
    j ∈ activeFinset s hs f x ↔ j ∈ s ∧ s.sup' hs (fun k ↦ f k x) = f j x := by
  simp [activeFinset]

/-- Two linear branches `x` and `-x` on `Fin 2` whose pointwise supremum is `|x|`. -/
def absBranch (j : Fin 2) (x : ℝ) : ℝ :=
  if j = 0 then x else -x

private lemma sup_absBranch_eq_abs (x : ℝ) :
    (Finset.univ : Finset (Fin 2)).sup' Finset.univ_nonempty (fun j ↦ absBranch j x) = |x| := by
  have hmax :
      (Finset.univ : Finset (Fin 2)).sup' Finset.univ_nonempty (fun j ↦ absBranch j x) =
        max x (-x) := by
    refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_) (max_le ?_ ?_)
    · fin_cases j <;> simp [absBranch]
    · exact Finset.le_sup' (fun k : Fin 2 ↦ absBranch k x) (Finset.mem_univ 0)
    · exact Finset.le_sup' (fun k : Fin 2 ↦ absBranch k x) (Finset.mem_univ 1)
  exact hmax.trans (abs_eq_max_neg (a := x)).symm

private lemma activeFinset_absBranch_pos {x : ℝ} (hx : 0 < x) :
    activeFinset Finset.univ Finset.univ_nonempty absBranch x = {0} := by
  ext j
  rw [mem_activeFinset_iff, Finset.mem_singleton, sup_absBranch_eq_abs, abs_of_pos hx]
  fin_cases j
  · simp [absBranch]
  · simp only [Finset.mem_univ, true_and, absBranch]
    exact ⟨fun h ↦ by simp at h; linarith, fun h ↦ absurd h (by decide)⟩

private lemma activeFinset_absBranch_neg {x : ℝ} (hx : x < 0) :
    activeFinset Finset.univ Finset.univ_nonempty absBranch x = {1} := by
  ext j
  rw [mem_activeFinset_iff, Finset.mem_singleton, sup_absBranch_eq_abs, abs_of_neg hx]
  fin_cases j
  · simp only [Finset.mem_univ, true_and, absBranch]
    exact ⟨fun h ↦ by simp at h; linarith, fun h ↦ absurd h (by decide)⟩
  · simp [absBranch]

private lemma activeFinset_absBranch_zero :
    activeFinset Finset.univ Finset.univ_nonempty absBranch 0 = {0, 1} := by
  ext j
  rw [mem_activeFinset_iff, sup_absBranch_eq_abs]
  fin_cases j <;> simp [absBranch]

/-- Counterexample refuting the literal quantifier order in the second disjunct of the paper's
active-set assumption: `f(x) = |x| = max(x, -x)` has smooth `0`-Lipschitz-gradient components,
satisfies the intended local active-set condition at every `x : ℝ` with zero-measure singular set
`{0}`, yet at `x = 1` the first disjunct fails along `1 + 1 / (k + 1)` and the literal second
disjunct (`∃ D > 0, ∀ y, ∀ z ∈ B_o(y, D), A(y) = A(z)`) forces `A` constant on `ℝ`, contradicting
`A(-1) = {1} ≠ {0} = A(1)`. -/
theorem not_assumption3_literal_abs_real :
    let s : Finset (Fin 2) := Finset.univ
    let hs := Finset.univ_nonempty (α := Fin 2)
    let f : Fin 2 → ℝ → ℝ := absBranch
    let g : Fin 2 → ℝ → ℝ := fun j _ ↦ if j = 0 then 1 else -1
    let A : ℝ → Finset (Fin 2) := activeFinset s hs f
    (∀ x, s.sup' hs (fun j ↦ f j x) = |x|) ∧
      (∀ j x, HasGradientAt (f j) (g j x) x) ∧
      (∀ j x y, ‖g j x - g j y‖ ≤ (0 : ℝ) * ‖x - y‖) ∧
      (∀ x : ℝ,
        (∀ seq : ℕ → ℝ, Tendsto seq atTop (𝓝 x) → (∀ k, seq k ≠ x) → ∀ k, A x ≠ A (seq k)) ∨
        (∃ D > (0 : ℝ), ∀ z ∈ Metric.ball x D, A x = A z)) ∧
      MeasureTheory.volume {x : ℝ | ¬ ∃ D > (0 : ℝ), ∀ z ∈ Metric.ball x D, A x = A z} = 0 ∧
      (∃ seq : ℕ → ℝ, Tendsto seq atTop (𝓝 1) ∧ (∀ k, seq k ≠ 1) ∧ ∀ k, A 1 = A (seq k)) ∧
      ¬ (∃ D > (0 : ℝ), ∀ y : ℝ, ∀ z ∈ Metric.ball y D, A y = A z) := by
  dsimp only
  let s : Finset (Fin 2) := Finset.univ
  let hs := Finset.univ_nonempty (α := Fin 2)
  let f : Fin 2 → ℝ → ℝ := absBranch
  let g : Fin 2 → ℝ → ℝ := fun j _ ↦ if j = 0 then 1 else -1
  let A : ℝ → Finset (Fin 2) := activeFinset s hs f
  have hsup : ∀ x, s.sup' hs (fun j ↦ f j x) = |x| := sup_absBranch_eq_abs
  have hgrad : ∀ j x, HasGradientAt (f j) (g j x) x := fun j x ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    fin_cases j
    · change HasFDerivAt (absBranch 0) (InnerProductSpace.toDual ℝ ℝ 1) x
      have hfun : absBranch 0 = fun z : ℝ ↦ z := funext fun z ↦ by simp [absBranch]
      rw [hfun]
      refine (hasFDerivAt_id x).congr_fderiv ?_
      ext
      simp [InnerProductSpace.toDual_apply_apply]
    · change HasFDerivAt (absBranch 1) (InnerProductSpace.toDual ℝ ℝ (-1)) x
      have hfun : absBranch 1 = fun z : ℝ ↦ -z := funext fun z ↦ by simp [absBranch]
      rw [hfun]
      refine (hasFDerivAt_id x).neg.congr_fderiv ?_
      ext
      simp [InnerProductSpace.toDual_apply_apply]
  have hlip : ∀ j x y, ‖g j x - g j y‖ ≤ (0 : ℝ) * ‖x - y‖ := fun j x y ↦ by simp [g]
  have hintended : ∀ x : ℝ,
      (∀ seq : ℕ → ℝ, Tendsto seq atTop (𝓝 x) → (∀ k, seq k ≠ x) → ∀ k, A x ≠ A (seq k)) ∨
      (∃ D > (0 : ℝ), ∀ z ∈ Metric.ball x D, A x = A z) := fun x ↦ by
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · refine Or.inr ⟨-x, neg_pos.mpr hx, fun z hz ↦ ?_⟩
      rw [Metric.mem_ball, Real.dist_eq] at hz
      have hz_neg : z < 0 := by linarith [(abs_lt.mp hz).2]
      exact (activeFinset_absBranch_neg hx).trans (activeFinset_absBranch_neg hz_neg).symm
    · refine Or.inl fun seq _ hne k heq ↦ ?_
      change activeFinset Finset.univ Finset.univ_nonempty absBranch 0 =
        activeFinset Finset.univ Finset.univ_nonempty absBranch (seq k) at heq
      rcases lt_trichotomy (seq k) 0 with hk | hk | hk
      · rw [activeFinset_absBranch_zero, activeFinset_absBranch_neg hk] at heq
        have h0 : (0 : Fin 2) ∈ ({1} : Finset (Fin 2)) := heq ▸ by simp
        simp at h0
      · exact hne k hk
      · rw [activeFinset_absBranch_zero, activeFinset_absBranch_pos hk] at heq
        have h1 : (1 : Fin 2) ∈ ({0} : Finset (Fin 2)) := heq ▸ by simp
        simp at h1
    · refine Or.inr ⟨x, hx, fun z hz ↦ ?_⟩
      rw [Metric.mem_ball, Real.dist_eq] at hz
      have hz_pos : 0 < z := by linarith [(abs_lt.mp hz).1]
      exact (activeFinset_absBranch_pos hx).trans (activeFinset_absBranch_pos hz_pos).symm
  have hsing_eq : {x : ℝ | ¬ ∃ D > (0 : ℝ), ∀ z ∈ Metric.ball x D, A x = A z} = {0} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro hnot
      by_contra hx0
      rcases lt_or_gt_of_ne hx0 with hx | hx
      · apply hnot
        refine ⟨-x, neg_pos.mpr hx, fun z hz ↦ ?_⟩
        rw [Metric.mem_ball, Real.dist_eq] at hz
        exact (activeFinset_absBranch_neg hx).trans
          (activeFinset_absBranch_neg (by linarith [(abs_lt.mp hz).2])).symm
      · apply hnot
        refine ⟨x, hx, fun z hz ↦ ?_⟩
        rw [Metric.mem_ball, Real.dist_eq] at hz
        exact (activeFinset_absBranch_pos hx).trans
          (activeFinset_absBranch_pos (by linarith [(abs_lt.mp hz).1])).symm
    · rintro rfl ⟨D, hD, hball⟩
      have hmem : D / 2 ∈ Metric.ball (0 : ℝ) D := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hD)]
        exact half_lt_self hD
      have heq := hball (D / 2) hmem
      change activeFinset Finset.univ Finset.univ_nonempty absBranch 0 =
        activeFinset Finset.univ Finset.univ_nonempty absBranch (D / 2) at heq
      rw [activeFinset_absBranch_zero, activeFinset_absBranch_pos (half_pos hD)] at heq
      have h1 : (1 : Fin 2) ∈ ({0} : Finset (Fin 2)) := heq ▸ by simp
      simp at h1
  have hvol : MeasureTheory.volume
      {x : ℝ | ¬ ∃ D > (0 : ℝ), ∀ z ∈ Metric.ball x D, A x = A z} = 0 := by
    rw [hsing_eq, MeasureTheory.measure_singleton]
  have hfail1 : ∃ seq : ℕ → ℝ, Tendsto seq atTop (𝓝 1) ∧ (∀ k, seq k ≠ 1) ∧
      ∀ k, A 1 = A (seq k) := by
    refine ⟨fun k ↦ 1 + 1 / ((k : ℝ) + 1), ?_, fun k ↦ ?_, fun k ↦ ?_⟩
    · simpa only [one_div, add_zero] using
        (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
    · have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    · exact (activeFinset_absBranch_pos zero_lt_one).trans
        (activeFinset_absBranch_pos (by positivity)).symm
  have hfail2 : ¬ (∃ D > (0 : ℝ), ∀ y : ℝ, ∀ z ∈ Metric.ball y D, A y = A z) := by
    rintro ⟨D, hD, hconst⟩
    let S : Set ℝ := {y : ℝ | A y = A (-1)}
    have hS_open : IsOpen S := Metric.isOpen_iff.mpr fun y hy ↦ ⟨D, hD, fun z hz ↦ by
      change A z = A (-1)
      exact (hconst y z hz).symm.trans hy⟩
    have hS_closed : IsClosed S := isOpen_compl_iff.mp <|
      Metric.isOpen_iff.mpr fun y hy ↦ ⟨D, hD, fun z hz hmem ↦ by
        change A z = A (-1) at hmem
        exact hy ((hconst y z hz).trans hmem)⟩
    have hS_clopen : IsClopen S := ⟨hS_closed, hS_open⟩
    have hS_univ : S = Set.univ := (isClopen_iff.mp hS_clopen).resolve_left fun h0 ↦ by
      have hm1 : (-1 : ℝ) ∈ S := rfl
      rw [h0] at hm1
      exact hm1
    have h1_mem : (1 : ℝ) ∈ S := hS_univ ▸ Set.mem_univ 1
    change activeFinset Finset.univ Finset.univ_nonempty absBranch 1 =
      activeFinset Finset.univ Finset.univ_nonempty absBranch (-1) at h1_mem
    rw [activeFinset_absBranch_pos zero_lt_one, activeFinset_absBranch_neg (by norm_num)] at h1_mem
    have h0 : (0 : Fin 2) ∈ ({1} : Finset (Fin 2)) := h1_mem ▸ by simp
    simp at h0
  exact ⟨hsup, hgrad, hlip, hintended, hvol, hfail1, hfail2⟩

end Assumption3Erratum

/-! ### 3. Kushner–Yin Theorem Counterexample (Theorem 1) -/

section KushnerCounterexample

/-- Counterexample refuting the literal Kushner–Yin theorem statement when equicontinuity and
uniform Cesàro convergence on compacts are omitted: for `G(x) = {x}`, Robbins–Monro slowly varying
step size `γ k = 1 / (k + 1)`, zero martingale and bias terms `δM k = 0`, `β k = 0`, continuous
uniformly locally bounded `g k` satisfying `g k x → x` pointwise everywhere (so the pointwise
Cesàro distance to `G x` vanishes identically in the limit), and bounded iterates
`X k = 1 + 1 / (k + 1) ∈ [1, 2]`, the limit `1` of `X` fails to be a solution of `\dot{X} ∈ -G(X)`,
`{1}` is not internally chain transitive, and `X` fails to converge to any internally chain
transitive set of `G`. -/
theorem kushner_literal_counterexample :
    let γ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    let G : ℝ → Set ℝ := fun x ↦ {x}
    let X : ℕ → ℝ := fun k ↦ 1 + 1 / ((k : ℝ) + 1)
    let β : ℕ → ℝ := fun _ ↦ 0
    let δM : ℕ → ℝ := fun _ ↦ 0
    let g : ℕ → ℝ → ℝ := fun k x ↦
      x * min 1 (2 * ((k : ℝ) + 2) * |x - X k|) +
        (1 / ((k : ℝ) + 2)) * (1 - min 1 (2 * ((k : ℝ) + 2) * |x - X k|))
    let Y : ℕ → ℝ := fun k ↦ -g k (X k) + β k + δM k
    (∀ k, 0 < γ k) ∧ ProbabilityTheory.IsRobbinsMonroStepSize γ ∧
      (∀ ε > (0 : ℝ), ∃ Δ > (0 : ℝ), ∃ K₀ : ℕ, ∀ k ≥ K₀, ∀ j ≥ k,
        ProbabilityTheory.stepClock γ j ≤ ProbabilityTheory.stepClock γ k + Δ →
          |γ j - γ k| ≤ ε * γ k) ∧
      (∀ k, X (k + 1) = X k + γ k * Y k) ∧
      (∀ k, |Y k| ≤ 1) ∧
      ProbabilityTheory.IsKushnerClarkNoise γ δM ∧ ProbabilityTheory.IsKushnerClarkNoise γ β ∧
      (∀ k, Continuous (g k)) ∧ ODE.IsMarchaudMap G ∧
      (∀ R ≥ (0 : ℝ), ∀ k x, |x| ≤ R → |g k x| ≤ R + 1) ∧
      (∀ x : ℝ, Tendsto (fun k ↦ g k x) atTop (𝓝 x)) ∧
      (∀ x : ℝ, ∀ ε > (0 : ℝ), ∃ K₀ : ℕ, ∀ k ≥ K₀, ∀ j : ℕ, 1 ≤ j →
        Metric.infDist ((j : ℝ)⁻¹ * ∑ l ∈ Finset.Ico k (k + j), g l x) (G x) < ε) ∧
      (∀ k, X k ∈ Set.Icc (1 : ℝ) 2) ∧
      Tendsto X atTop (𝓝 1) ∧
      ¬ ODE.IsDiffInclusionSolOn G 1 (fun _ ↦ 1) ∧
      ¬ ODE.IsDiffInclusionICT G ({1} : Set ℝ) ∧
      (∀ L : Set ℝ, ODE.IsDiffInclusionICT G L →
        L ⊆ {0} ∧ ¬ Tendsto (fun k ↦ Metric.infDist (X k) L) atTop (𝓝 0)) := by
  dsimp only
  let γ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  let G : ℝ → Set ℝ := fun x ↦ {x}
  let X : ℕ → ℝ := fun k ↦ 1 + 1 / ((k : ℝ) + 1)
  let β : ℕ → ℝ := fun _ ↦ 0
  let δM : ℕ → ℝ := fun _ ↦ 0
  let g : ℕ → ℝ → ℝ := fun k x ↦
    x * min 1 (2 * ((k : ℝ) + 2) * |x - X k|) +
      (1 / ((k : ℝ) + 2)) * (1 - min 1 (2 * ((k : ℝ) + 2) * |x - X k|))
  let Y : ℕ → ℝ := fun k ↦ -g k (X k) + β k + δM k
  have hγ_pos : ∀ k, 0 < γ k := fun k ↦ by dsimp only [γ]; positivity
  have hγ_rm : ProbabilityTheory.IsRobbinsMonroStepSize γ :=
    ProbabilityTheory.isRobbinsMonroStepSize_one_div_succ
  have hγ_var : ∀ ε > (0 : ℝ), ∃ Δ > (0 : ℝ), ∃ K₀ : ℕ, ∀ k ≥ K₀, ∀ j ≥ k,
      ProbabilityTheory.stepClock γ j ≤ ProbabilityTheory.stepClock γ k + Δ →
        |γ j - γ k| ≤ ε * γ k := fun ε hε ↦ by
    refine ⟨ε, hε, 0, fun k _ j hkj hclk ↦ ?_⟩
    have hanti : ∀ l ∈ Finset.Ico k j, γ j ≤ γ l := fun l hl ↦ by
      dsimp only [γ]
      exact one_div_le_one_div_of_le (by positivity)
        (by gcongr; exact (Finset.mem_Ico.mp hl).2.le)
    have hsum_ge : ((j - k : ℕ) : ℝ) * γ j ≤
        ProbabilityTheory.stepClock γ j - ProbabilityTheory.stepClock γ k := by
      rw [ProbabilityTheory.stepClock_sub_of_le hkj]
      calc ((j - k : ℕ) : ℝ) * γ j = ∑ _l ∈ Finset.Ico k j, γ j := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ ≤ ∑ l ∈ Finset.Ico k j, γ l := Finset.sum_le_sum hanti
    have hdiff_le : ((j - k : ℕ) : ℝ) * γ j ≤ ε := by linarith
    have hγ_le : γ j ≤ γ k := by
      dsimp only [γ]; exact one_div_le_one_div_of_le (by positivity) (by gcongr)
    rw [abs_of_nonpos (sub_nonpos.mpr hγ_le), neg_sub]
    have heq : γ k - γ j = (((j - k : ℕ) : ℝ) * γ j) * γ k := by
      dsimp only [γ]; rw [Nat.cast_sub hkj]
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
      field_simp; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right hdiff_le (hγ_pos k).le
  have hg_self : ∀ k, g k (X k) = 1 / ((k : ℝ) + 2) := fun k ↦ by
    simp [g]
  have hY_eq : ∀ k, Y k = -(1 / ((k : ℝ) + 2)) := fun k ↦ by
    simp [Y, hg_self, β, δM]
  have hstep : ∀ k, X (k + 1) = X k + γ k * Y k := fun k ↦ by
    rw [hY_eq]
    dsimp only [X, γ]
    push_cast
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hk2 : (k : ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp
    ring
  have hY_bdd : ∀ k, |Y k| ≤ 1 := fun k ↦ by
    rw [hY_eq, abs_neg, abs_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
  have hδM : ProbabilityTheory.IsKushnerClarkNoise γ δM :=
    ODE.isKushnerClarkNoise_of_tendsto_zero (fun k ↦ (hγ_pos k).le) tendsto_const_nhds
  have hβ : ProbabilityTheory.IsKushnerClarkNoise γ β :=
    ODE.isKushnerClarkNoise_of_tendsto_zero (fun k ↦ (hγ_pos k).le) tendsto_const_nhds
  have hg_cont : ∀ k, Continuous (g k) := fun k ↦ by dsimp only [g]; fun_prop
  obtain ⟨hG_mar, hG_lyap, _, _, _⟩ := ODE.exists_isDiffInclusionICT_and_not
  have hg_bdd : ∀ R ≥ (0 : ℝ), ∀ k x, |x| ≤ R → |g k x| ≤ R + 1 := fun R hR k x hxR ↦ by
    let t := min 1 (2 * ((k : ℝ) + 2) * |x - X k|)
    have ht0 : 0 ≤ t := le_min zero_le_one (by positivity)
    have ht1 : t ≤ 1 := min_le_left _ _
    have hk2 : 1 / ((k : ℝ) + 2) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
    have hk2_nn : (0 : ℝ) ≤ 1 / ((k : ℝ) + 2) := by positivity
    have hg_eq : g k x = t * x + (1 - t) * (1 / ((k : ℝ) + 2)) := by
      dsimp only [g, t]; ring
    rw [hg_eq]
    calc |t * x + (1 - t) * (1 / ((k : ℝ) + 2))|
        ≤ |t * x| + |(1 - t) * (1 / ((k : ℝ) + 2))| := abs_add_le _ _
      _ = t * |x| + (1 - t) * (1 / ((k : ℝ) + 2)) := by
          rw [abs_mul, abs_mul, abs_of_nonneg ht0, abs_of_nonneg (sub_nonneg.mpr ht1),
            abs_of_nonneg hk2_nn]
      _ ≤ t * R + (1 - t) * 1 := by gcongr
      _ ≤ 1 * R + 1 * 1 := by
          gcongr
          linarith
      _ = R + 1 := by ring
  have hg_ev : ∀ x : ℝ, ∃ K₀ : ℕ, ∀ k ≥ K₀, g k x = x := fun x ↦ by
    by_cases hx1 : x = 1
    · subst hx1
      refine ⟨0, fun k _ ↦ ?_⟩
      have hge : 1 ≤ 2 * ((k : ℝ) + 2) * |1 - X k| := by
        have heq : |1 - X k| = 1 / ((k : ℝ) + 1) := by
          dsimp only [X]
          rw [show (1 : ℝ) - (1 + 1 / ((k : ℝ) + 1)) = -(1 / ((k : ℝ) + 1)) by ring,
            abs_neg, abs_of_nonneg (by positivity)]
        rw [heq]
        have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        rw [mul_one_div, le_div_iff₀ hk1]
        linarith [Nat.cast_nonneg (α := ℝ) k]
      simp [g, min_eq_left hge]
    · have hpos : 0 < |x - 1| := abs_pos.mpr (sub_ne_zero.mpr hx1)
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hpos)
      refine ⟨N, fun k hk ↦ ?_⟩
      have h1k : 1 / ((k : ℝ) + 1) < |x - 1| / 2 := by
        have hle : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by gcongr)
        exact hle.trans_lt hN
      have h2k : 1 / (2 * ((k : ℝ) + 2)) < |x - 1| / 2 := by
        have hle : 1 / (2 * ((k : ℝ) + 2)) ≤ 1 / ((k : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) k])
        exact hle.trans_lt h1k
      have hdiff : |x - 1| / 2 < |x - X k| := by
        have htri := abs_sub_le x (X k) 1
        have hX1 : |X k - 1| = 1 / ((k : ℝ) + 1) := by
          dsimp only [X]
          rw [add_sub_cancel_left, abs_of_nonneg (by positivity)]
        linarith
      have hge : 1 ≤ 2 * ((k : ℝ) + 2) * |x - X k| := by
        have hk2 : (0 : ℝ) < 2 * ((k : ℝ) + 2) := by positivity
        have hmul := mul_le_mul_of_nonneg_left (h2k.le.trans hdiff.le) hk2.le
        rwa [mul_one_div_cancel hk2.ne'] at hmul
      simp [g, min_eq_left hge]
  have hg_tend : ∀ x : ℝ, Tendsto (fun k ↦ g k x) atTop (𝓝 x) := fun x ↦ by
    obtain ⟨K₀, hK₀⟩ := hg_ev x
    exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨K₀, fun k hk ↦ (hK₀ k hk).symm⟩)
  have hg_cesaro : ∀ x : ℝ, ∀ ε > (0 : ℝ), ∃ K₀ : ℕ, ∀ k ≥ K₀, ∀ j : ℕ, 1 ≤ j →
      Metric.infDist ((j : ℝ)⁻¹ * ∑ l ∈ Finset.Ico k (k + j), g l x) (G x) < ε := by
    intro x ε hε
    obtain ⟨K₀, hK₀⟩ := hg_ev x
    refine ⟨K₀, fun k hk j hj ↦ ?_⟩
    have hsum : ∑ l ∈ Finset.Ico k (k + j), g l x = (j : ℝ) * x := by
      calc ∑ l ∈ Finset.Ico k (k + j), g l x
          = ∑ _l ∈ Finset.Ico k (k + j), x :=
            Finset.sum_congr rfl fun l hl ↦ hK₀ l (hk.trans (Finset.mem_Ico.mp hl).1)
        _ = (j : ℝ) * x := by rw [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left,
            nsmul_eq_mul]
    have hj_ne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hsum, ← mul_assoc, inv_mul_cancel₀ hj_ne, one_mul]
    simpa [G, Metric.infDist_singleton] using hε
  have hX_Icc : ∀ k, X k ∈ Set.Icc (1 : ℝ) 2 := fun k ↦ by
    dsimp only [X]
    have h0 : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
    have h1 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
    exact ⟨by linarith, by linarith⟩
  have hX_tend : Tendsto X atTop (𝓝 1) := by
    dsimp only [X]
    simpa only [one_div, add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
  have hnot_sol : ¬ ODE.IsDiffInclusionSolOn G 1 (fun _ ↦ 1) := by
    rintro ⟨v, hv_int, hrep, hae⟩
    have hv_eq : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), v t = -1 :=
      hae.mono fun t ht ↦ by rw [Set.mem_singleton_iff] at ht; linarith
    have hint : ∫ s in (0 : ℝ)..1, v s = -1 := by
      have hcongr : ∫ s in (0 : ℝ)..1, v s = ∫ _s in (0 : ℝ)..1, (-1 : ℝ) := by
        refine intervalIntegral.integral_congr_ae ?_
        rw [ae_restrict_iff' measurableSet_Icc] at hv_eq
        filter_upwards [hv_eq] with t ht htmem
        rw [Set.uIoc_of_le zero_le_one] at htmem
        exact ht ⟨htmem.1.le, htmem.2⟩
      rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
    have h1 := hrep 1 ⟨zero_le_one, le_rfl⟩
    rw [hint] at h1
    norm_num at h1
  have hICT_sub : ∀ L : Set ℝ, ODE.IsDiffInclusionICT G L →
      L ⊆ {0} ∧ ¬ Tendsto (fun k ↦ Metric.infDist (X k) L) atTop (𝓝 0) := by
    intro L hL
    have hSard : interior ((fun x : ℝ ↦ x ^ 2) '' ({0} ∩ L)) = ∅ := by
      rw [← Set.subset_empty_iff]
      refine (interior_mono (show (fun x : ℝ ↦ x ^ 2) '' ({0} ∩ L) ⊆ {0} by
        rintro _ ⟨x, ⟨hx0, _⟩, rfl⟩
        rw [Set.mem_singleton_iff.mp hx0]; simp)).trans ?_
      intro u hu
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hu)
      have h1 : u = 0 := hball (Metric.mem_ball_self hr)
      have h2 : u + r / 2 = 0 := hball (by
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hr)]
        exact half_lt_self hr)
      linarith
    have hL_sub : L ⊆ {0} :=
      (hL.const_and_subset_of_lyapunov hG_mar (Set.subset_univ L)
        (hG_lyap.isDiffInclusionLyapunovOn Set.univ) hSard).2
    have hL_eq : L = {0} := by
      obtain ⟨x₀, hx₀⟩ := hL.nonempty
      have hx0 : x₀ = 0 := Set.mem_singleton_iff.mp (hL_sub hx₀)
      subst hx0
      exact Set.Subset.antisymm hL_sub (Set.singleton_subset_iff.mpr hx₀)
    refine ⟨hL_sub, fun htend ↦ ?_⟩
    have hdist_ge : ∀ k, 1 ≤ Metric.infDist (X k) L := fun k ↦ by
      rw [hL_eq, Metric.infDist_singleton, Real.dist_eq, sub_zero,
        abs_of_nonneg (by dsimp only [X]; positivity)]
      exact (hX_Icc k).1
    have hlim_ge : 1 ≤ (0 : ℝ) :=
      le_of_tendsto_of_tendsto tendsto_const_nhds htend (Eventually.of_forall hdist_ge)
    norm_num at hlim_ge
  have hnot_ICT1 : ¬ ODE.IsDiffInclusionICT G ({1} : Set ℝ) := fun hL ↦ by
    have h10 : (1 : ℝ) ∈ ({0} : Set ℝ) := (hICT_sub {1} hL).1 (Set.mem_singleton 1)
    norm_num at h10
  exact ⟨hγ_pos, hγ_rm, hγ_var, hstep, hY_bdd, hδM, hβ, hg_cont, hG_mar, hg_bdd, hg_tend,
    hg_cesaro, hX_Icc, hX_tend, hnot_sol, hnot_ICT1, hICT_sub⟩

end KushnerCounterexample

/-! ### 4. Discrete Zero-Set Avoidance Counterexample -/

section SingularSetCounterexample

private noncomputable def coinBoolMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_coinBoolMeasure : IsProbabilityMeasure coinBoolMeasure where
  measure_univ := by
    simp only [coinBoolMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    exact ENNReal.inv_two_add_inv_two

private lemma integral_coinBoolMeasure (f : Bool → ℝ) :
    ∫ b, f b ∂coinBoolMeasure = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
  rw [coinBoolMeasure, integral_add_measure
      (Integrable.smul_measure Integrable.of_finite (by simp))
      (Integrable.smul_measure Integrable.of_finite (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  norm_num [ENNReal.toReal_inv, smul_eq_mul]

private noncomputable def coinSeqMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ ↦ coinBoolMeasure)

private noncomputable def coinStep (k : ℕ) (ω : ℕ → Bool) : ℝ :=
  if ω k then (1 / 2 : ℝ) else (-1 / 2 : ℝ)

private lemma stronglyMeasurable_coinStep (k : ℕ) : StronglyMeasurable (coinStep k) :=
  Measurable.stronglyMeasurable (by
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (measurableSet_singleton true).preimage (measurable_pi_apply k))

private noncomputable def coinFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)) where
  seq
    | 0 => ⊥
    | k + 1 => Filtration.natural coinStep stronglyMeasurable_coinStep k
  mono' i j hij := by
    cases i with
    | zero => exact bot_le
    | succ i =>
      cases j with
      | zero => omega
      | succ j => exact (Filtration.natural coinStep stronglyMeasurable_coinStep).mono (by omega)
  le' i := by
    cases i with
    | zero => exact bot_le
    | succ i => exact (Filtration.natural coinStep stronglyMeasurable_coinStep).le i

private lemma coinStep_isMartingaleDifference :
    let : IsProbabilityMeasure coinBoolMeasure := isProbabilityMeasure_coinBoolMeasure
    IsMartingaleDifference coinStep coinFiltration coinSeqMeasure := by
  let : IsProbabilityMeasure coinBoolMeasure := isProbabilityMeasure_coinBoolMeasure
  let : IsProbabilityMeasure coinSeqMeasure := by dsimp only [coinSeqMeasure]; infer_instance
  have hm_bool : ∀ _ : ℕ, Measurable (fun b : Bool ↦ if b then (1 / 2 : ℝ) else (-1 / 2 : ℝ)) :=
    fun _ ↦ Measurable.of_discrete
  have hind : iIndepFun coinStep coinSeqMeasure :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ coinBoolMeasure) hm_bool
  have hint : ∀ k, Integrable (coinStep k) coinSeqMeasure := fun k ↦
    Integrable.of_mem_Icc (-1 / 2) (1 / 2) (stronglyMeasurable_coinStep k).aemeasurable
      (Eventually.of_forall fun ω ↦ by
        dsimp only [coinStep]; split_ifs <;> norm_num)
  have heq0 : ∀ k, ∫ ω, coinStep k ω ∂coinSeqMeasure = 0 := fun k ↦ by
    have hmap : Measure.map (fun ω : ℕ → Bool ↦ ω k) coinSeqMeasure = coinBoolMeasure :=
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ coinBoolMeasure) k
    have hint_eq : ∫ ω, coinStep k ω ∂coinSeqMeasure =
        ∫ b : Bool, (if b then (1 / 2 : ℝ) else (-1 / 2 : ℝ)) ∂coinBoolMeasure := by
      rw [← hmap, integral_map (measurable_pi_apply k).aemeasurable
        (Measurable.of_discrete : Measurable (fun b : Bool ↦
          if b then (1 / 2 : ℝ) else (-1 / 2 : ℝ))).aestronglyMeasurable]
      rfl
    rw [hint_eq, integral_coinBoolMeasure]
    norm_num
  rw [isMartingaleDifference_iff]
  refine ⟨fun k ↦ ?_, hint, fun k ↦ ?_⟩
  · have hle : MeasurableSpace.comap (coinStep k) inferInstance ≤ coinFiltration (k + 1) :=
      le_iSup₂ (f := fun j _ ↦ MeasurableSpace.comap (coinStep j) inferInstance) k (le_refl k)
    exact Measurable.stronglyMeasurable ((comap_measurable (coinStep k)).mono hle le_rfl)
  · cases k with
    | zero =>
      change coinSeqMeasure[coinStep 0 | ⊥] =ᵐ[coinSeqMeasure] 0
      rw [condExp_bot]
      exact ae_of_all _ fun _ ↦ by simp [heq0 0]
    | succ m =>
      change coinSeqMeasure[coinStep (m + 1) |
        Filtration.natural coinStep stronglyMeasurable_coinStep m] =ᵐ[coinSeqMeasure] 0
      have hce := hind.condExp_natural_ae_eq_of_lt stronglyMeasurable_coinStep (Nat.lt_succ_self m)
      exact hce.trans (ae_of_all _ fun _ ↦ heq0 (m + 1))

private noncomputable def absQuadBranch (j : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (if j = 0 then x 0 else -x 0) + (1 / 2) * (x 1) ^ 2

private lemma sup_absQuadBranch_eq (x : EuclideanSpace ℝ (Fin 2)) :
    (Finset.univ : Finset (Fin 2)).sup' Finset.univ_nonempty (fun j ↦ absQuadBranch j x) =
      |x 0| + (1 / 2) * (x 1) ^ 2 := by
  have hmax :
      (Finset.univ : Finset (Fin 2)).sup' Finset.univ_nonempty (fun j ↦ absQuadBranch j x) =
        max (x 0 + (1 / 2) * (x 1) ^ 2) (-x 0 + (1 / 2) * (x 1) ^ 2) := by
    refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_) (max_le ?_ ?_)
    · fin_cases j <;> simp [absQuadBranch]
    · exact Finset.le_sup' (fun k : Fin 2 ↦ absQuadBranch k x) (Finset.mem_univ 0)
    · exact Finset.le_sup' (fun k : Fin 2 ↦ absQuadBranch k x) (Finset.mem_univ 1)
  rw [hmax, abs_eq_max_neg]
  rcases le_total (x 0) (-x 0) with h | h
  · rw [max_eq_right h, max_eq_right (by linarith)]
  · rw [max_eq_left h, max_eq_left (by linarith)]

private lemma hasGradientAt_absQuadBranch (j : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (absQuadBranch j)
      (WithLp.toLp 2 ![if j = 0 then (1 : ℝ) else -1, x 1]) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let e₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let e₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have h0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ if j = 0 then z 0 else -z 0)
      (if j = 0 then e₀ else -e₀) x := by
    fin_cases j
    · exact e₀.hasFDerivAt
    · change HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ -(e₀ z)) (-e₀) x
      exact e₀.hasFDerivAt.neg
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * (z 1) ^ 2)
      ((x 1) • e₁) x := by
    have hhalf := ((e₁.hasFDerivAt (x := x)).pow 2).const_mul (1 / 2 : ℝ)
    refine hhalf.congr_fderiv ?_
    ext u
    simp [e₁, smul_smul]
  have hsum : HasFDerivAt (absQuadBranch j) ((if j = 0 then e₀ else -e₀) + (x 1) • e₁) x :=
    h0.add h1
  refine hsum.congr_fderiv ?_
  ext u
  dsimp only [e₀, e₁]
  fin_cases j
  · simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
    ring
  · simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
    ring

private lemma clarkeGradSet_absQuad_smooth (v : ℝ) :
    WithLp.toLp 2 (![1, v] : Fin 2 → ℝ) ∈
      NonsmoothOptimization.clarkeGradSet
        (fun z : EuclideanSpace ℝ (Fin 2) ↦ |z 0| + (1 / 2) * (z 1) ^ 2)
        (WithLp.toLp 2 ![1 / 2, v]) := by
  let f := absQuadBranch
  let g : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun j z ↦ WithLp.toLp 2 ![if j = 0 then (1 : ℝ) else -1, z 1]
  have hgrad : ∀ j ∈ (Finset.univ : Finset (Fin 2)),
      ∀ z, HasGradientAt (f j) (g j z) z := fun j _ z ↦ hasGradientAt_absQuadBranch j z
  have hlip : ∀ j ∈ (Finset.univ : Finset (Fin 2)), ∀ z₁ z₂,
      ‖g j z₁ - g j z₂‖ ≤ (1 : ℝ) * ‖z₁ - z₂‖ := fun j _ z₁ z₂ ↦ by
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2]
    simp only [g, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_add]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hclarke := NonsmoothOptimization.clarkeGradSet_finset_sup'
    Finset.univ Finset.univ_nonempty hgrad hlip (WithLp.toLp 2 ![1 / 2, v])
  have hfun : (fun z : EuclideanSpace ℝ (Fin 2) ↦ Finset.univ.sup' Finset.univ_nonempty
      (fun j ↦ f j z)) = fun z ↦ |z 0| + (1 / 2) * (z 1) ^ 2 :=
    funext sup_absQuadBranch_eq
  rw [hfun] at hclarke
  rw [hclarke]
  refine subset_convexHull ℝ _ ⟨0, ?_, ?_⟩
  · refine ⟨Finset.mem_univ 0, ?_⟩
    rw [sup_absQuadBranch_eq]
    simp [f, absQuadBranch]
  · ext k; fin_cases k <;> simp [g]

private lemma clarkeGradSet_absQuad_kink (v : ℝ) :
    WithLp.toLp 2 (![0, v] : Fin 2 → ℝ) ∈
      NonsmoothOptimization.clarkeGradSet
        (fun z : EuclideanSpace ℝ (Fin 2) ↦ |z 0| + (1 / 2) * (z 1) ^ 2)
        (WithLp.toLp 2 ![0, v]) := by
  let f := absQuadBranch
  let g : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun j z ↦ WithLp.toLp 2 ![if j = 0 then (1 : ℝ) else -1, z 1]
  have hgrad : ∀ j ∈ (Finset.univ : Finset (Fin 2)),
      ∀ z, HasGradientAt (f j) (g j z) z := fun j _ z ↦ hasGradientAt_absQuadBranch j z
  have hlip : ∀ j ∈ (Finset.univ : Finset (Fin 2)), ∀ z₁ z₂,
      ‖g j z₁ - g j z₂‖ ≤ (1 : ℝ) * ‖z₁ - z₂‖ := fun j _ z₁ z₂ ↦ by
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2]
    simp only [g, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_add]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hclarke := NonsmoothOptimization.clarkeGradSet_finset_sup'
    Finset.univ Finset.univ_nonempty hgrad hlip (WithLp.toLp 2 ![0, v])
  have hfun : (fun z : EuclideanSpace ℝ (Fin 2) ↦ Finset.univ.sup' Finset.univ_nonempty
      (fun j ↦ f j z)) = fun z ↦ |z 0| + (1 / 2) * (z 1) ^ 2 :=
    funext sup_absQuadBranch_eq
  rw [hfun] at hclarke
  rw [hclarke]
  have hmem0 : g 0 (WithLp.toLp 2 ![0, v]) ∈
      (fun j ↦ g j (WithLp.toLp 2 ![0, v])) ''
        {j ∈ (Finset.univ : Finset (Fin 2)) |
          f j (WithLp.toLp 2 ![0, v]) =
            Finset.univ.sup' Finset.univ_nonempty (fun k ↦ f k (WithLp.toLp 2 ![0, v]))} := by
    refine ⟨0, ⟨Finset.mem_univ 0, ?_⟩, rfl⟩
    rw [sup_absQuadBranch_eq]
    simp [f, absQuadBranch]
  have hmem1 : g 1 (WithLp.toLp 2 ![0, v]) ∈
      (fun j ↦ g j (WithLp.toLp 2 ![0, v])) ''
        {j ∈ (Finset.univ : Finset (Fin 2)) |
          f j (WithLp.toLp 2 ![0, v]) =
            Finset.univ.sup' Finset.univ_nonempty (fun k ↦ f k (WithLp.toLp 2 ![0, v]))} := by
    refine ⟨1, ⟨Finset.mem_univ 1, ?_⟩, rfl⟩
    rw [sup_absQuadBranch_eq]
    simp [f, absQuadBranch]
  have hconv := (convex_convexHull ℝ _) (subset_convexHull ℝ _ hmem0)
    (subset_convexHull ℝ _ hmem1) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  convert hconv using 1
  ext k
  fin_cases k <;> simp [g]; ring

/-- Counterexample refuting discrete zero-set avoidance under nonzero martingale-difference noise:
with `3` agents in `ℝ²`, objective `f_i(u, v) = |u| + v² / 2` having measure-zero singular
hyperplane `Z = {0} × ℝ`, symmetric doubly stochastic matrix `Matrix.finThreeCycleAvgMatrix`,
Robbins–Monro step size `γ k = 1 / (2 (k + 1))`, smooth initialization `(1 / 2, 0) ∉ Z`, and
strictly nonzero Rademacher martingale-difference noise along `(0, 1)`, the iterates satisfy all
standing assumptions (`0 < γ`, bounded `y`, bounded `x`, `IsMartingaleDifference` noise with
`‖δM k ω i‖ = 1 / 2 > 0`), yet `x k ω i ∈ Z` and `Matrix.agentMean (x k ω) ∈ Z` for every `k ≥ 1`
and every `ω` (with probability `1`). -/
theorem exists_nonzero_martingale_noise_always_in_singular_set :
    let E := EuclideanSpace ℝ (Fin 2)
    let W := Matrix.finThreeCycleAvgMatrix
    let F : Fin 3 → E → ℝ := fun _ z ↦ |z 0| + (1 / 2) * (z 1) ^ 2
    let Z : Set E := {z : E | z 0 = 0}
    let γ : ℕ → ℝ := fun k ↦ 1 / (2 * ((k : ℝ) + 1))
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω) (ℱ : Filtration ℕ mΩ)
      (x g δM y : ℕ → Ω → PiLp 2 fun _ : Fin 3 ↦ E),
      IsProbabilityMeasure μ ∧
      MeasureTheory.volume Z = 0 ∧
      ProbabilityTheory.IsRobbinsMonroStepSize γ ∧
      (∀ k, 0 < γ k) ∧
      Matrix.disagreementSpectralRadius W (Matrix.householderDisagreementBasis 2)
        Matrix.isHermitian_finThreeCycleAvgMatrix < 1 ∧
      (∀ ω i, x 0 ω i = WithLp.toLp 2 ![1 / 2, 0] ∧ x 0 ω i ∉ Z) ∧
      (∀ k ω i, g k ω i ∈ NonsmoothOptimization.clarkeGradSet (F i) (x k ω i)) ∧
      (∀ i, IsMartingaleDifference (fun k ω ↦ δM k ω i) ℱ μ) ∧
      (∀ k ω i, δM k ω i ≠ 0 ∧ ‖δM k ω i‖ = 1 / 2) ∧
      (∀ k ω, y k ω = g k ω + δM k ω) ∧
      (∀ k ω, x (k + 1) ω = Matrix.kronIdMap W (x k ω - γ k • y k ω)) ∧
      (∀ k ω i, ‖y k ω i‖ ≤ 2) ∧
      (∀ k ω i, ‖x k ω i‖ ≤ 1 / 2) ∧
      (∀ k ≥ 1, ∀ ω i, x k ω i ∈ Z ∧ Matrix.agentMean (x k ω) ∈ Z) := by
  dsimp only
  let E := EuclideanSpace ℝ (Fin 2)
  let W := Matrix.finThreeCycleAvgMatrix
  let F : Fin 3 → E → ℝ := fun _ z ↦ |z 0| + (1 / 2) * (z 1) ^ 2
  let Z : Set E := {z : E | z 0 = 0}
  let γ : ℕ → ℝ := fun k ↦ 1 / (2 * ((k : ℝ) + 1))
  let : IsProbabilityMeasure coinBoolMeasure := isProbabilityMeasure_coinBoolMeasure
  let : IsProbabilityMeasure coinSeqMeasure := by dsimp only [coinSeqMeasure]; infer_instance
  let e₂ : E := WithLp.toLp 2 ![0, 1]
  let vseq : ℕ → (ℕ → Bool) → ℝ :=
    Nat.rec 0 fun k prev ω ↦
      if k = 0 then -(1 / 2) * coinStep 0 ω else (1 - γ k) * prev ω - γ k * coinStep k ω
  let x : ℕ → (ℕ → Bool) → PiLp 2 fun _ : Fin 3 ↦ E := fun k ω ↦
    WithLp.toLp 2 fun _ ↦
      if k = 0 then WithLp.toLp 2 ![1 / 2, 0] else WithLp.toLp 2 ![0, vseq k ω]
  let g : ℕ → (ℕ → Bool) → PiLp 2 fun _ : Fin 3 ↦ E := fun k ω ↦
    WithLp.toLp 2 fun _ ↦
      if k = 0 then WithLp.toLp 2 ![1, 0] else WithLp.toLp 2 ![0, vseq k ω]
  let δM : ℕ → (ℕ → Bool) → PiLp 2 fun _ : Fin 3 ↦ E := fun k ω ↦
    WithLp.toLp 2 fun _ ↦ coinStep k ω • e₂
  let y : ℕ → (ℕ → Bool) → PiLp 2 fun _ : Fin 3 ↦ E := fun k ω ↦ g k ω + δM k ω
  have hv_bdd : ∀ k ω, |vseq k ω| ≤ 1 / 2 := fun k ω ↦ by
    induction k with
    | zero => simp [vseq]
    | succ k ih =>
      have hcoin : |coinStep k ω| = 1 / 2 := by
        dsimp only [coinStep]; split_ifs <;> norm_num
      by_cases hk0 : k = 0
      · subst hk0
        change |-(1 / 2) * coinStep 0 ω| ≤ 1 / 2
        rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num), hcoin]
        norm_num
      · have hx_succ : vseq (k + 1) ω = (1 - γ k) * vseq k ω - γ k * coinStep k ω := by
          change (if k = 0 then -(1 / 2) * coinStep 0 ω else
            (1 - γ k) * vseq k ω - γ k * coinStep k ω) = _
          rw [ite_eq_right hk0]
        have hγ0 : 0 ≤ γ k := by dsimp only [γ]; positivity
        have hγ1 : γ k ≤ 1 := by
          dsimp only [γ]
          exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
        rw [hx_succ]
        calc |(1 - γ k) * vseq k ω - γ k * coinStep k ω|
            ≤ |(1 - γ k) * vseq k ω| + |γ k * coinStep k ω| := abs_sub _ _
          _ = (1 - γ k) * |vseq k ω| + γ k * |coinStep k ω| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hγ1), abs_of_nonneg hγ0]
          _ ≤ (1 - γ k) * (1 / 2) + γ k * (1 / 2) := by
              gcongr
              exact le_of_eq hcoin
          _ = 1 / 2 := by ring
  refine ⟨ℕ → Bool, inferInstance, coinSeqMeasure, coinFiltration, x, g, δM, y,
    inferInstance, ?_, ?_, fun k ↦ by positivity,
    Matrix.finThreeCycleAvgMatrix_disagreementSpectralRadius.2, ?_, ?_, ?_, ?_,
    fun _ _ ↦ rfl, ?_, ?_, ?_, ?_⟩
  · let S : Submodule ℝ E :=
      { carrier := Z
        add_mem' := fun {a b} ha hb ↦ by
          change a.ofLp 0 = 0 at ha; change b.ofLp 0 = 0 at hb
          change a.ofLp 0 + b.ofLp 0 = 0
          rw [ha, hb, add_zero]
        zero_mem' := rfl
        smul_mem' := fun c {a} ha ↦ by
          change a.ofLp 0 = 0 at ha; change c * a.ofLp 0 = 0
          rw [ha, mul_zero] }
    have hSne : S ≠ ⊤ := fun htop ↦ by
      have hmem : (WithLp.toLp 2 ![1, 0] : E) ∈ S := htop ▸ Submodule.mem_top
      change (WithLp.toLp 2 ![1, 0] : E) 0 = 0 at hmem
      simp at hmem
    exact Measure.addHaar_submodule volume S hSne
  · have hrm : (fun k : ℕ ↦ 1 / (2 * ((k : ℝ) + 1))) =
        ProbabilityTheory.polyStepSize (1 / 2) 1 1 := by
      ext k
      rw [ProbabilityTheory.polyStepSize_apply, Real.rpow_one]
      field_simp
    rw [hrm, ProbabilityTheory.isRobbinsMonroStepSize_polyStepSize_iff (by norm_num) zero_lt_one]
    norm_num
  · intro ω i
    refine ⟨rfl, fun hmem ↦ ?_⟩
    change (WithLp.toLp 2 (![1 / 2, 0] : Fin 2 → ℝ) : E) 0 = 0 at hmem
    simp at hmem
  · intro k ω i
    cases k with
    | zero => simpa [x, g, F] using clarkeGradSet_absQuad_smooth 0
    | succ m => simpa [x, g, F] using clarkeGradSet_absQuad_kink (vseq (m + 1) ω)
  · intro _
    have hsm := coinStep_isMartingaleDifference
    rw [isMartingaleDifference_iff]
    refine ⟨fun k ↦ (hsm.stronglyMeasurable_succ k).smul_const e₂,
      fun k ↦ (hsm.integrable k).smul_const e₂, fun k ↦ ?_⟩
    let T : ℝ →L[ℝ] E := ContinuousLinearMap.toSpanSingleton ℝ e₂
    have hT_comp : (fun ω ↦ coinStep k ω • e₂) = T ∘ coinStep k := by
      ext ω
      simp [T]
    change coinSeqMeasure[(fun ω ↦ coinStep k ω • e₂) | coinFiltration k] =ᵐ[coinSeqMeasure] 0
    rw [hT_comp]
    have hsm_k := T.comp_condExp_comm (hsm.integrable k) (m := coinFiltration k)
    filter_upwards [hsm_k, hsm.condExp_ae_eq_zero k] with ω h1 h2
    simp only [Pi.zero_apply] at h2 ⊢
    change T (coinSeqMeasure[coinStep k | coinFiltration k] ω) =
      coinSeqMeasure[T ∘ coinStep k | coinFiltration k] ω at h1
    rw [← h1, h2, map_zero]
  · intro k ω i
    have he2 : ‖e₂‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, PiLp.norm_sq_eq_of_L2]
      simp [e₂, Fin.sum_univ_two]
    have hcoin : |coinStep k ω| = 1 / 2 := by
      dsimp only [coinStep]; split_ifs <;> norm_num
    have hnorm : ‖δM k ω i‖ = 1 / 2 := by
      change ‖coinStep k ω • e₂‖ = 1 / 2
      rw [norm_smul, Real.norm_eq_abs, hcoin, he2, mul_one]
    exact ⟨fun h0 ↦ by rw [h0, norm_zero] at hnorm; norm_num at hnorm, hnorm⟩
  · have hsum1 : ∀ i : Fin 3, ∑ l : Fin 3, W i l = 1 := fun i ↦ by
      simpa [W, Matrix.mulVec, dotProduct] using
        congrFun Matrix.finThreeCycleAvgMatrix_mulVec_one i
    have hkron_const : ∀ c : E,
        Matrix.kronIdMap W (WithLp.toLp 2 fun _ : Fin 3 ↦ c) =
          WithLp.toLp 2 fun _ : Fin 3 ↦ c := fun c ↦ by
      ext i j
      simp only [Matrix.kronIdMap_apply, ← Finset.sum_smul, hsum1 i, one_smul]
    have hδM0 : ∀ k ω i, (δM k ω i).ofLp 0 = 0 := fun k ω i ↦ by
      change coinStep k ω * (e₂.ofLp 0) = 0
      simp [e₂]
    have hδM1 : ∀ k ω i, (δM k ω i).ofLp 1 = coinStep k ω := fun k ω i ↦ by
      change coinStep k ω * (e₂.ofLp 1) = coinStep k ω
      simp [e₂]
    intro k ω
    cases k with
    | zero =>
      have h0 : γ 0 = 1 / 2 := by simp [γ]
      have hx1 : vseq 1 ω = -(1 / 2) * coinStep 0 ω := rfl
      have hdiff : x 0 ω - γ 0 • y 0 ω =
          WithLp.toLp 2 fun _ : Fin 3 ↦ (WithLp.toLp 2 ![0, vseq 1 ω] : E) := by
        ext i j
        fin_cases j
        · change (x 0 ω i).ofLp 0 - γ 0 * ((g 0 ω i).ofLp 0 + (δM 0 ω i).ofLp 0) = 0
          rw [hδM0]
          simp [x, g, h0]
        · change (x 0 ω i).ofLp 1 - γ 0 * ((g 0 ω i).ofLp 1 + (δM 0 ω i).ofLp 1) = vseq 1 ω
          rw [hδM1]
          simp [x, g, h0, hx1]
      rw [hdiff, hkron_const]
      rfl
    | succ m =>
      have hx_succ : vseq (m + 2) ω = (1 - γ (m + 1)) * vseq (m + 1) ω -
          γ (m + 1) * coinStep (m + 1) ω := rfl
      have hdiff : x (m + 1) ω - γ (m + 1) • y (m + 1) ω =
          WithLp.toLp 2 fun _ : Fin 3 ↦ (WithLp.toLp 2 ![0, vseq (m + 2) ω] : E) := by
        ext i j
        fin_cases j
        · change (x (m + 1) ω i).ofLp 0 -
              γ (m + 1) * ((g (m + 1) ω i).ofLp 0 + (δM (m + 1) ω i).ofLp 0) = 0
          rw [hδM0]
          simp [x, g]
        · change (x (m + 1) ω i).ofLp 1 -
              γ (m + 1) * ((g (m + 1) ω i).ofLp 1 + (δM (m + 1) ω i).ofLp 1) = vseq (m + 2) ω
          rw [hδM1]
          simp [x, g, hx_succ]
          ring
      rw [hdiff, hkron_const]
      rfl
  · have hnorm_le : ∀ (a b : ℝ), |a| ≤ 1 → |b| ≤ 1 → ‖(WithLp.toLp 2 ![a, b] : E)‖ ≤ 2 :=
      fun a b ha hb ↦ by
        rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), PiLp.norm_sq_eq_of_L2]
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
        have ha2 : a ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg a, ha]
        have hb2 : b ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg b, hb]
        linarith
    have hδM0 : ∀ k ω i, (δM k ω i).ofLp 0 = 0 := fun k ω i ↦ by
      change coinStep k ω * (e₂.ofLp 0) = 0
      simp [e₂]
    have hδM1 : ∀ k ω i, (δM k ω i).ofLp 1 = coinStep k ω := fun k ω i ↦ by
      change coinStep k ω * (e₂.ofLp 1) = coinStep k ω
      simp [e₂]
    intro k ω i
    have hcoin : |coinStep k ω| ≤ 1 / 2 := by
      dsimp only [coinStep]; split_ifs <;> norm_num
    have hv : |vseq k ω| ≤ 1 / 2 := hv_bdd k ω
    cases k with
    | zero =>
      have heq : y 0 ω i = WithLp.toLp 2 ![1, coinStep 0 ω] := by
        ext j
        fin_cases j
        · change (g 0 ω i).ofLp 0 + (δM 0 ω i).ofLp 0 = 1
          rw [hδM0]; simp [g]
        · change (g 0 ω i).ofLp 1 + (δM 0 ω i).ofLp 1 = coinStep 0 ω
          rw [hδM1]; simp [g]
      rw [heq]
      exact hnorm_le 1 (coinStep 0 ω) (by norm_num) (by linarith)
    | succ m =>
      have heq : y (m + 1) ω i = WithLp.toLp 2 ![0, vseq (m + 1) ω + coinStep (m + 1) ω] := by
        ext j
        fin_cases j
        · change (g (m + 1) ω i).ofLp 0 + (δM (m + 1) ω i).ofLp 0 = 0
          rw [hδM0]; simp [g]
        · change (g (m + 1) ω i).ofLp 1 + (δM (m + 1) ω i).ofLp 1 =
              vseq (m + 1) ω + coinStep (m + 1) ω
          rw [hδM1]; simp [g]
      rw [heq]
      exact hnorm_le 0 _ (by norm_num)
        ((abs_add_le _ _).trans (by linarith [hv, hcoin]))
  · intro k ω i
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), PiLp.norm_sq_eq_of_L2]
    cases k with
    | zero => simp [x, Fin.sum_univ_two]
    | succ m =>
      have hv := hv_bdd (m + 1) ω
      have hvsq : (vseq (m + 1) ω) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hv 2
      simpa [x, Fin.sum_univ_two] using hvsq
  · intro k hk ω i
    have hk0 : k ≠ 0 := Nat.ne_of_gt hk
    refine ⟨?_, ?_⟩
    · change (x k ω i).ofLp 0 = 0
      simp [x, hk0]
    · have hmean : Matrix.agentMean (x k ω) = WithLp.toLp 2 ![0, vseq k ω] := by
        have hx_rep : x k ω = WithLp.toLp 2 fun _ : Fin 3 ↦ (WithLp.toLp 2 ![0, vseq k ω] : E) := by
          ext i' j; simp [x, hk0]
        rw [hx_rep, Matrix.agentMean_replicate]
      change (Matrix.agentMean (x k ω)).ofLp 0 = 0
      rw [hmean]
      simp

end SingularSetCounterexample

/-! ### 5. Theorem 3 / Sard Critical-Value Counterexample -/

section SardCounterexample

/-- Counterexample refuting the claim that active-set regularity implies density of stationary
points: for `3` agents with `f_i(θ) = (1 / 2) θ²` (`C_i = Fin 1`, single `1`-Lipschitz-gradient
component, globally constant active set `{0}`, empty singular set), the objective
`F(θ) = (3 / 2) θ²` satisfies all standing assumptions and the intended Davis–Drusvyatskiy Sard
condition `interior (F '' criticalSet) = ∅`, yet `criticalSet = {0}` is not dense in `ℝ`. -/
theorem not_dense_criticalSet_quadratic_and_empty_interior_criticalValues :
    let f : Fin 3 → Fin 1 → ℝ → ℝ := fun _ _ θ ↦ (1 / 2 : ℝ) * θ ^ 2
    let fAgent : Fin 3 → ℝ → ℝ :=
      fun i θ ↦ (Finset.univ : Finset (Fin 1)).sup' Finset.univ_nonempty (fun j ↦ f i j θ)
    let F : ℝ → ℝ := fun θ ↦ ∑ i : Fin 3, fAgent i θ
    let criticalSet : Set ℝ := {θ : ℝ | (0 : ℝ) ∈ NonsmoothOptimization.clarkeGradSet F θ}
    (∀ i j θ, HasGradientAt (f i j) θ θ) ∧
      (∀ (i : Fin 3) (x z : ℝ),
        activeFinset Finset.univ Finset.univ_nonempty (f i) x =
          activeFinset Finset.univ Finset.univ_nonempty (f i) z) ∧
      (∀ θ, F θ = (3 / 2) * θ ^ 2) ∧
      (∀ θ, NonsmoothOptimization.clarkeGradSet F θ = {3 * θ}) ∧
      criticalSet = {0} ∧
      ¬ Dense criticalSet ∧
      interior (F '' criticalSet) = ∅ ∧
      ODE.IsDiffInclusionLyapunov (NonsmoothOptimization.clarkeGradSet F) criticalSet F := by
  dsimp only
  let f : Fin 3 → Fin 1 → ℝ → ℝ := fun _ _ θ ↦ (1 / 2 : ℝ) * θ ^ 2
  let fAgent : Fin 3 → ℝ → ℝ :=
    fun i θ ↦ (Finset.univ : Finset (Fin 1)).sup' Finset.univ_nonempty (fun j ↦ f i j θ)
  let F : ℝ → ℝ := fun θ ↦ ∑ i : Fin 3, fAgent i θ
  let criticalSet : Set ℝ := {θ : ℝ | (0 : ℝ) ∈ NonsmoothOptimization.clarkeGradSet F θ}
  have hgrad : ∀ i j θ, HasGradientAt (f i j) θ θ := fun _ _ θ ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (((hasFDerivAt_id θ).pow 2).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
    ext
    simp [InnerProductSpace.toDual_apply_apply]
  have hact : ∀ (i : Fin 3) (x z : ℝ),
      activeFinset Finset.univ Finset.univ_nonempty (f i) x =
        activeFinset Finset.univ Finset.univ_nonempty (f i) z := fun i x z ↦ by
    ext j
    fin_cases j
    simp [f]
  have hF_eq : ∀ θ, F θ = (3 / 2) * θ ^ 2 := fun θ ↦ by
    have hfA : ∀ i : Fin 3, fAgent i θ = (1 / 2 : ℝ) * θ ^ 2 := fun i ↦ by
      simp [fAgent, f]
    simp [F, hfA, Fin.sum_univ_three]
    ring
  have hclarke : ∀ θ, NonsmoothOptimization.clarkeGradSet F θ = {3 * θ} := fun θ ↦ by
    have hF_fun : F = fun t : ℝ ↦ (3 / 2 : ℝ) * t ^ 2 := funext hF_eq
    have hstrict : HasStrictFDerivAt F (InnerProductSpace.toDual ℝ ℝ (3 * θ)) θ := by
      rw [hF_fun]
      refine (((hasStrictFDerivAt_id θ).pow 2).const_mul (3 / 2 : ℝ)).congr_fderiv ?_
      ext
      simp [InnerProductSpace.toDual_apply_apply]
      ring
    exact hstrict.clarkeGradSet_eq_singleton
  have hcrit : criticalSet = {0} := by
    ext θ
    rw [Set.mem_ofPred_eq, hclarke θ, Set.mem_singleton_iff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hnot_dense : ¬ Dense criticalSet := fun hdense ↦ by
    rw [hcrit, dense_iff_inter_open] at hdense
    obtain ⟨θ, hIoo, h0⟩ :=
      hdense (Set.Ioo (1 / 2) (3 / 2)) isOpen_Ioo ⟨1, by norm_num, by norm_num⟩
    rw [Set.mem_singleton_iff.mp h0] at hIoo
    norm_num at hIoo
  have hSard : interior (F '' criticalSet) = ∅ := by
    rw [hcrit, Set.image_singleton, hF_eq 0]
    norm_num
  have hwc : NonsmoothOptimization.IsWeaklyConvex 0 F := by
    rw [NonsmoothOptimization.isWeaklyConvex_iff]
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, zero_div, zero_mul, add_zero, hF_eq]
    have hid : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
      calc a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2
          = (a * x ^ 2 + b * y ^ 2) * (a + b) - (a * x + b * y) ^ 2 := by rw [hab, mul_one]
        _ = a * b * (x - y) ^ 2 := by ring
    have hnn : 0 ≤ a * b * (x - y) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    nlinarith
  have hcont : Continuous F := by
    have heq : F = fun θ : ℝ ↦ (3 / 2 : ℝ) * θ ^ 2 := funext hF_eq
    rw [heq]
    fun_prop
  have hlyap : ODE.IsDiffInclusionLyapunov (NonsmoothOptimization.clarkeGradSet F) criticalSet F :=
    hwc.isDiffInclusionLyapunov_clarkeGradSet hcont
  exact ⟨hgrad, hact, hF_eq, hclarke, hcrit, hnot_dense, hSard, hlyap⟩

end SardCounterexample

end Papers.arxiv_1911_00844

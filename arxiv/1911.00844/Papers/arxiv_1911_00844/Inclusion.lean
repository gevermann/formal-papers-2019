module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vyacheslav Kungurtsev, "Distributed
   Stochastic Nonsmooth Nonconvex Optimization", arXiv:1911.00844v1,
   https://arxiv.org/abs/1911.00844. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1911_00844.Consensus
public import Papers.arxiv_1911_00844.Problem
public import PaperLib.Analysis.ODE.InclusionInvariance.CesaroAveraging

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Probability.Independence.InfinitePi

/-!
# Differential Inclusion Tracking and Mean-Iterate Convergence for `arXiv:1911.00844v1`

Formalization of the differential-inclusion formulation, averaged-drift perturbation
decomposition, Kushner–Yin/Kushner–Clark invariance theorem (Theorem 1), and mean-iterate
convergence theorem (Theorem 2) from Vyacheslav Kungurtsev, *Distributed Stochastic
Nonsmooth Nonconvex Optimization*, `arXiv:1911.00844v1` (`main.tex`, `ll. 326–506`):

1. **Averaged-drift & perturbation decomposition (`ll. 389–421`, Eq. (8))**:
   - `sumGradMap`, `meanGradMap`, `consensusDriftError`, `sumConsensusDriftError`: exact
     decomposition of `Matrix.agentMean (y k)` and `Matrix.agentMean (x (k + 1))` into
     mean-evaluated active gradients, consensus drift error `β_k`, and mean martingale-difference
     noise `Matrix.agentMean (δM k)`.
   - `exists_activeConvexWeights_of_mem_clarkeGradSet_localMaxObjective`, `norm_convexGrad_sub_le`,
     `norm_consensusDriftError_le`, `tendsto_consensusDriftError_zero`, and
     `isKushnerClarkNoise_neg_consensusDriftError_sub_agentMean`: active convex representations,
     Lipschitz consensus discrepancy vanishing, and Kushner–Clark noise inheritance.
2. **Time-rescaling & Kushner–Yin differential inclusion theorem (`ll. 424–461`, Theorem 1)**:
   - `stepClockIndex_const_mul`, `interpolatedPath_const_mul`,
     `aptOmegaLimit_interpolatedPath_const_mul`, `isDiffInclusionSol_const_smul_iff`,
     `isDiffInclusionICT_const_smul_iff`: invariance of `aptOmegaLimit`, differential inclusion
     solutions, and internally chain transitive sets under positive clock/field rescaling.
   - `kushnerYin_inclusion_compact`, `ae_kushnerYin_inclusion_of_isBounded`: repaired Kushner–Yin
     differential inclusion theorem on compact sets and almost surely for bounded iterates, adding
     the uniform equicontinuity and uniform Cesàro convergence hypotheses on compact subsets shown
     necessary in `Papers/arxiv_1911_00844/Errata.lean`.
3. **Mean-iterate differential inclusion convergence (`ll. 469–505`, Theorem 2)**:
   - `HasShiftedDILimitCurves`, `TracksInclusionICT`, `tracksInclusionICT_of_perturbed`,
     `meanIterate_inclusion_of_weaklyConvex`, `ae_meanIterate_inclusion_of_weaklyConvex`,
     `ae_meanIterate_inclusion_of_finset_sup'`,
     `ae_meanIterate_inclusion_of_finset_sup'_of_eigenvalues`: unconditional almost-sure tracking of
     `\dot{θ} ∈ -clarkeGradSet F θ` under Assumptions 1–5 via upper hemicontinuity / closed-graph
     of `clarkeGradSet (f i)` and the exact sum rule `clarkeGradSet F = ∑ i, clarkeGradSet (f i)`,
     avoiding the unproved zero-set avoidance claim refuted in
     `Papers/arxiv_1911_00844/Errata.lean`.
   - The active-set Cesàro-averaging bridge (`isKushnerClarkNoise_of_cesaro_zero`,
     `isKushnerClarkNoise_indicator_bad_of_cesaro`, `meanIterate_inclusion_of_cesaro_activeSet`)
     resides in `Papers/arxiv_1911_00844/CesaroTracking.lean`, and end-to-end concrete witnesses
     appear in `Papers/arxiv_1911_00844/Examples.lean`.

## Main declarations

- `Papers.arxiv_1911_00844.sumGradMap`, `Papers.arxiv_1911_00844.meanGradMap`
- `Papers.arxiv_1911_00844.consensusDriftError`,
  `Papers.arxiv_1911_00844.sumConsensusDriftError`
- `Papers.arxiv_1911_00844.agentMean_y_eq_meanGradMap_add`
- `Papers.arxiv_1911_00844.agentMean_algo_succ_eq_sumGradMap`
- `Papers.arxiv_1911_00844.kushnerYin_inclusion_compact`
- `Papers.arxiv_1911_00844.ae_kushnerYin_inclusion_of_isBounded`
- `Papers.arxiv_1911_00844.HasShiftedDILimitCurves`
- `Papers.arxiv_1911_00844.TracksInclusionICT`
- `Papers.arxiv_1911_00844.tracksInclusionICT_of_perturbed`
- `Papers.arxiv_1911_00844.meanIterate_inclusion_of_weaklyConvex`
- `Papers.arxiv_1911_00844.ae_meanIterate_inclusion_of_weaklyConvex`
- `Papers.arxiv_1911_00844.ae_meanIterate_inclusion_of_finset_sup'`
- `Papers.arxiv_1911_00844.ae_meanIterate_inclusion_of_finset_sup'_of_eigenvalues`

## Source correspondence

- `main.tex`:
  - `ll. 326–341` (Eq. (6), ICT definition): `ODE.IsDiffInclusionSol`,
    `ODE.IsDiffInclusionICT`.
  - `ll. 357–386` (Assumption 5, Lemma 1, Eq. (7)): `Consensus.lean`,
    `Problem.isMarchaudMap_clarkeGradSet_globalObjective_finset_sup'`.
  - `ll. 389–421` (Eq. (8) decomposition): Section 1.
  - `ll. 424–461` (Theorem 1): Section 2 (`kushnerYin_inclusion_compact`,
    `ae_kushnerYin_inclusion_of_isBounded`).
  - `ll. 469–505` (Theorem 2): Section 3 (`ae_meanIterate_inclusion_of_finset_sup'`,
    and `Papers/arxiv_1911_00844/CesaroTracking.lean`).

## Formalization Notes

- See `README.md` (`## Formalization Notes`) and `Papers/arxiv_1911_00844/Errata.lean`:
  1. Eq. (8) (`ll. 393, 405, 408`) and the following unnumbered display (`l. 410`) use `1 / m`
     instead of `1 / n`, omit `γ^k`, and flip signs relative to Theorem 1 (`l. 429`); Section 1
     uses the corrected `1 / n` average and `(n : ℝ)⁻¹ * γ k` clock rescaling.
  2. Theorem 1 (`ll. 424–461`) requires uniform equicontinuity and uniform Cesàro
     convergence on compacts in addition to pointwise Cesàro limits.
  3. Theorem 2 (`ll. 497–504`) claims nonzero noise forces `x^k_{(i)} ∉ Z` and active
     set Cesàro agreement; Section 3 proves Theorem 2 unconditionally in full
     generality via closed-graph enlargement and also formalizes the Cesàro bridge under explicit
     active-set Cesàro agreement.
-/

@[expose] public section

namespace Papers.arxiv_1911_00844

open Filter Finset Function MeasureTheory Metric ProbabilityTheory Set
open scoped NNReal ENNReal Topology InnerProductSpace Matrix Pointwise

/-! ### 1. Averaged-Drift & Perturbation Decomposition -/

section AveragedDriftDecomposition

/-- Unnormalized sum of per-agent local drift maps at step `k` and parameter `θ`. -/
def sumGradMap {n : ℕ} {E : Type*} [AddCommMonoid E]
    (g_loc : ℕ → Fin n → E → E) (k : ℕ) (θ : E) : E :=
  ∑ i : Fin n, g_loc k i θ

/-- Definitional expansion of `sumGradMap`. -/
lemma sumGradMap_def {n : ℕ} {E : Type*} [AddCommMonoid E]
    (g_loc : ℕ → Fin n → E → E) (k : ℕ) (θ : E) :
    sumGradMap g_loc k θ = ∑ i : Fin n, g_loc k i θ := rfl

/-- Evaluation formula for `sumGradMap`. -/
@[simp, grind =]
lemma sumGradMap_apply {n : ℕ} {E : Type*} [AddCommMonoid E]
    (g_loc : ℕ → Fin n → E → E) (k : ℕ) (θ : E) :
    sumGradMap g_loc k θ = ∑ i : Fin n, g_loc k i θ := rfl

/-- Agent-averaged local drift map `(n : ℝ)⁻¹ • ∑ i, g_loc k i θ` at step `k` and `θ`. -/
noncomputable def meanGradMap {n : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (g_loc : ℕ → Fin n → E → E) (k : ℕ) (θ : E) : E :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, g_loc k i θ

/-- Definitional expansion of `meanGradMap`. -/
lemma meanGradMap_def {n : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (g_loc : ℕ → Fin n → E → E) (k : ℕ) (θ : E) :
    meanGradMap g_loc k θ = (n : ℝ)⁻¹ • ∑ i : Fin n, g_loc k i θ := rfl

/-- Evaluation formula for `meanGradMap`. -/
@[simp, grind =]
lemma meanGradMap_apply {n : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (g_loc : ℕ → Fin n → E → E) (k : ℕ) (θ : E) :
    meanGradMap g_loc k θ = (n : ℝ)⁻¹ • ∑ i : Fin n, g_loc k i θ := rfl

/-- Relation between `meanGradMap` and `sumGradMap` for `0 < n`. -/
lemma smul_meanGradMap_eq_sumGradMap {n : ℕ} (hn : 0 < n) {E : Type*} [AddCommGroup E]
    [Module ℝ E] (g_loc : ℕ → Fin n → E → E) (k : ℕ) (θ : E) :
    (n : ℝ) • meanGradMap g_loc k θ = sumGradMap g_loc k θ := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [meanGradMap_apply, sumGradMap_apply, smul_smul, mul_inv_cancel₀ hn_ne, one_smul]

/-- Agent-averaged consensus drift discrepancy between local gradient evaluations `g_est k i` and
mean-evaluated local drift maps `g_loc k i (Matrix.agentMean (x k))`. -/
noncomputable def consensusDriftError {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (g_loc : ℕ → Fin n → E → E)
    (x g_est : ℕ → PiLp 2 fun _ : Fin n ↦ E) (k : ℕ) : E :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, (g_est k i - g_loc k i (Matrix.agentMean (x k)))

/-- Definitional expansion of `consensusDriftError`. -/
lemma consensusDriftError_def {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g_loc : ℕ → Fin n → E → E) (x g_est : ℕ → PiLp 2 fun _ : Fin n ↦ E) (k : ℕ) :
    consensusDriftError g_loc x g_est k =
      (n : ℝ)⁻¹ • ∑ i : Fin n, (g_est k i - g_loc k i (Matrix.agentMean (x k))) := rfl

/-- Evaluation formula for `consensusDriftError`. -/
@[simp, grind =]
lemma consensusDriftError_apply {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g_loc : ℕ → Fin n → E → E) (x g_est : ℕ → PiLp 2 fun _ : Fin n ↦ E) (k : ℕ) :
    consensusDriftError g_loc x g_est k =
      (n : ℝ)⁻¹ • ∑ i : Fin n, (g_est k i - g_loc k i (Matrix.agentMean (x k))) := rfl

/-- Unnormalized sum of consensus drift discrepancies at step `k`. -/
noncomputable def sumConsensusDriftError {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (g_loc : ℕ → Fin n → E → E)
    (x g_est : ℕ → PiLp 2 fun _ : Fin n ↦ E) (k : ℕ) : E :=
  ∑ i : Fin n, (g_est k i - g_loc k i (Matrix.agentMean (x k)))

/-- Definitional expansion of `sumConsensusDriftError`. -/
lemma sumConsensusDriftError_def {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g_loc : ℕ → Fin n → E → E) (x g_est : ℕ → PiLp 2 fun _ : Fin n ↦ E) (k : ℕ) :
    sumConsensusDriftError g_loc x g_est k =
      ∑ i : Fin n, (g_est k i - g_loc k i (Matrix.agentMean (x k))) := rfl

/-- Evaluation formula for `sumConsensusDriftError`. -/
@[simp, grind =]
lemma sumConsensusDriftError_apply {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (g_loc : ℕ → Fin n → E → E)
    (x g_est : ℕ → PiLp 2 fun _ : Fin n ↦ E) (k : ℕ) :
    sumConsensusDriftError g_loc x g_est k =
      ∑ i : Fin n, (g_est k i - g_loc k i (Matrix.agentMean (x k))) := rfl

/-- Any element of `clarkeGradSet (localMaxObjective s hs f) x` can be written as a convex
combination of active component gradients `g j x` over `j ∈ activeSet s hs f x`. -/
theorem exists_activeConvexWeights_of_mem_clarkeGradSet_localMaxObjective
    {m : ℕ} {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {f : ι → EuclideanSpace ℝ (Fin m) → ℝ}
    {g : ι → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} {L : ℝ}
    (hgrad : ∀ j ∈ s, ∀ x, HasGradientAt (f j) (g j x) x)
    (hlip : ∀ j ∈ s, ∀ x y, ‖g j x - g j y‖ ≤ L * ‖x - y‖)
    {x v : EuclideanSpace ℝ (Fin m)}
    (hv : v ∈ NonsmoothOptimization.clarkeGradSet (localMaxObjective s hs f) x) :
    ∃ w : ι → ℝ, (∀ j ∈ activeSet s hs f x, 0 ≤ w j) ∧
      (∑ j ∈ activeSet s hs f x, w j = 1) ∧
      v = ∑ j ∈ activeSet s hs f x, w j • g j x := by
  classical
  rw [clarkeGradSet_localMaxObjective s hs hgrad hlip x, mem_convexHull_iff_exists_fintype] at hv
  obtain ⟨κ, _, wκ, zκ, hw₀, hw₁, hzκ, hsum⟩ := hv
  have hzκ' : ∀ a : κ, ∃ j ∈ activeSet s hs f x, g j x = zκ a := fun a ↦ by
    simpa only [Set.mem_image, Finset.mem_coe] using hzκ a
  choose jκ hjκ_act hjκ_eq using hzκ'
  let w : ι → ℝ := fun j ↦ ∑ a : κ, if jκ a = j then wκ a else 0
  refine ⟨w, fun j _ ↦ Finset.sum_nonneg fun a _ ↦ ?_, ?_, ?_⟩
  · split_ifs
    · exact hw₀ a
    · exact le_rfl
  · calc ∑ j ∈ activeSet s hs f x, w j
        = ∑ j ∈ activeSet s hs f x, ∑ a : κ, if jκ a = j then wκ a else 0 := rfl
      _ = ∑ a : κ, ∑ j ∈ activeSet s hs f x, if jκ a = j then wκ a else 0 := Finset.sum_comm
      _ = ∑ a : κ, wκ a := Finset.sum_congr rfl fun a _ ↦ by simp [hjκ_act a]
      _ = 1 := hw₁
  · calc v = ∑ a : κ, wκ a • zκ a := hsum.symm
      _ = ∑ a : κ, wκ a • g (jκ a) x := Finset.sum_congr rfl fun a _ ↦ by rw [hjκ_eq a]
      _ = ∑ a : κ, ∑ j ∈ activeSet s hs f x, (if jκ a = j then wκ a else 0) • g j x := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          simp [ite_smul, hjκ_act a]
      _ = ∑ j ∈ activeSet s hs f x, ∑ a : κ, (if jκ a = j then wκ a else 0) • g j x :=
          Finset.sum_comm
      _ = ∑ j ∈ activeSet s hs f x, w j • g j x := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_smul]

/-- A fixed convex combination of `L`-Lipschitz gradient maps is `L`-Lipschitz. -/
theorem norm_convexGrad_sub_le {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : Finset ι) {w : ι → ℝ} (hw₀ : ∀ j ∈ t, 0 ≤ w j) (hw₁ : ∑ j ∈ t, w j = 1)
    {g : ι → E → E} {L : ℝ} (hlip : ∀ j ∈ t, ∀ θ₁ θ₂, ‖g j θ₁ - g j θ₂‖ ≤ L * ‖θ₁ - θ₂‖)
    (θ₁ θ₂ : E) :
    ‖(∑ j ∈ t, w j • g j θ₁) - ∑ j ∈ t, w j • g j θ₂‖ ≤ L * ‖θ₁ - θ₂‖ := by
  calc ‖(∑ j ∈ t, w j • g j θ₁) - ∑ j ∈ t, w j • g j θ₂‖
      = ‖∑ j ∈ t, w j • (g j θ₁ - g j θ₂)‖ := by
        rw [← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_sub]
    _ ≤ ∑ j ∈ t, ‖w j • (g j θ₁ - g j θ₂)‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ t, w j * (L * ‖θ₁ - θ₂‖) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (hw₀ j hj)]
        exact mul_le_mul_of_nonneg_left (hlip j hj θ₁ θ₂) (hw₀ j hj)
    _ = (∑ j ∈ t, w j) * (L * ‖θ₁ - θ₂‖) := (Finset.sum_mul t w _).symm
    _ = L * ‖θ₁ - θ₂‖ := by rw [hw₁, one_mul]

/-- Uniform Lipschitz bound for `sumGradMap` when each local drift map is `L`-Lipschitz. -/
theorem norm_sumGradMap_sub_le {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    {g_loc : ℕ → Fin n → E → E} {L : ℝ}
    (hlip : ∀ k i θ₁ θ₂, ‖g_loc k i θ₁ - g_loc k i θ₂‖ ≤ L * ‖θ₁ - θ₂‖)
    (k : ℕ) (θ₁ θ₂ : E) :
    ‖sumGradMap g_loc k θ₁ - sumGradMap g_loc k θ₂‖ ≤ (n : ℝ) * L * ‖θ₁ - θ₂‖ := by
  calc ‖sumGradMap g_loc k θ₁ - sumGradMap g_loc k θ₂‖
      = ‖∑ i : Fin n, (g_loc k i θ₁ - g_loc k i θ₂)‖ := by
        simp only [sumGradMap_apply, Finset.sum_sub_distrib]
    _ ≤ ∑ i : Fin n, ‖g_loc k i θ₁ - g_loc k i θ₂‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin n, L * ‖θ₁ - θ₂‖ := Finset.sum_le_sum fun i _ ↦ hlip k i θ₁ θ₂
    _ = (n : ℝ) * L * ‖θ₁ - θ₂‖ := by simp [mul_assoc]

/-- Uniform Lipschitz bound for `meanGradMap` when each local drift map is `L`-Lipschitz (`0 < n`).
-/
theorem norm_meanGradMap_sub_le {n : ℕ} (hn : 0 < n) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g_loc : ℕ → Fin n → E → E} {L : ℝ}
    (hlip : ∀ k i θ₁ θ₂, ‖g_loc k i θ₁ - g_loc k i θ₂‖ ≤ L * ‖θ₁ - θ₂‖)
    (k : ℕ) (θ₁ θ₂ : E) :
    ‖meanGradMap g_loc k θ₁ - meanGradMap g_loc k θ₂‖ ≤ L * ‖θ₁ - θ₂‖ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  calc ‖meanGradMap g_loc k θ₁ - meanGradMap g_loc k θ₂‖
      = (n : ℝ)⁻¹ * ‖sumGradMap g_loc k θ₁ - sumGradMap g_loc k θ₂‖ := by
        rw [meanGradMap_apply, meanGradMap_apply, ← smul_sub, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le), sumGradMap_apply, sumGradMap_apply]
    _ ≤ (n : ℝ)⁻¹ * ((n : ℝ) * L * ‖θ₁ - θ₂‖) :=
        mul_le_mul_of_nonneg_left (norm_sumGradMap_sub_le hlip k θ₁ θ₂) (inv_nonneg.mpr hn_pos.le)
    _ = L * ‖θ₁ - θ₂‖ := by
        rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]

/-- Exact decomposition of the averaged stochastic gradient estimate `Matrix.agentMean (y k)` into
mean-evaluated drift `meanGradMap`, consensus discrepancy `consensusDriftError`, and mean noise
`Matrix.agentMean (δM k)`. -/
theorem agentMean_y_eq_meanGradMap_add {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (g_loc : ℕ → Fin n → E → E)
    {x g_est δM y : ℕ → PiLp 2 fun _ : Fin n ↦ E} (hy : ∀ k, y k = g_est k + δM k) (k : ℕ) :
    Matrix.agentMean (y k) =
      meanGradMap g_loc k (Matrix.agentMean (x k)) +
        consensusDriftError g_loc x g_est k + Matrix.agentMean (δM k) := by
  simp only [hy k, meanGradMap_apply, consensusDriftError_apply, agentMean_fin_apply,
    PiLp.add_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  module

/-- Exact mean-iterate recurrence in normalized `γ k` time clock with `1 / n` agent averaging. -/
theorem agentMean_algo_succ_eq_meanGradMap {n m : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsHermitian) (hW1 : W *ᵥ (fun _ ↦ 1) = fun _ ↦ 1) {γ : ℕ → ℝ}
    (g_loc : ℕ → Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    {x g_est δM y : ℕ → PiLp 2 fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)}
    (hx : ∀ k, x (k + 1) = algoStep W (γ k) (x k) (y k))
    (hy : ∀ k, y k = g_est k + δM k) (k : ℕ) :
    Matrix.agentMean (x (k + 1)) = Matrix.agentMean (x k) +
      γ k • (-meanGradMap g_loc k (Matrix.agentMean (x k)) +
        (-consensusDriftError g_loc x g_est k - Matrix.agentMean (δM k))) := by
  rw [agentMean_algo_succ hW hW1 (hx k), agentMean_y_eq_meanGradMap_add g_loc hy k]
  module

/-- Exact mean-iterate recurrence in rescaled `((n : ℝ)⁻¹ * γ k)` time clock matching the unscaled
global subdifferential drift `sumGradMap`. -/
theorem agentMean_algo_succ_eq_sumGradMap {n m : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsHermitian) (hW1 : W *ᵥ (fun _ ↦ 1) = fun _ ↦ 1) {γ : ℕ → ℝ}
    (g_loc : ℕ → Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    {x g_est δM y : ℕ → PiLp 2 fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)}
    (hx : ∀ k, x (k + 1) = algoStep W (γ k) (x k) (y k))
    (hy : ∀ k, y k = g_est k + δM k) (k : ℕ) :
    Matrix.agentMean (x (k + 1)) = Matrix.agentMean (x k) +
      ((n : ℝ)⁻¹ * γ k) • (-sumGradMap g_loc k (Matrix.agentMean (x k)) +
        (-sumConsensusDriftError g_loc x g_est k - ∑ i : Fin n, δM k i)) := by
  rw [agentMean_algo_succ_eq_meanGradMap hW hW1 g_loc hx hy k]
  simp only [meanGradMap_apply, consensusDriftError_apply, agentMean_fin_apply, sumGradMap_apply,
    sumConsensusDriftError_apply]
  module

/-- Direct unscaled mean-iterate recurrence without choosing local extensions `g_loc`. -/
theorem agentMean_algo_succ_eq_sum_clarke {n m : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsHermitian) (hW1 : W *ᵥ (fun _ ↦ 1) = fun _ ↦ 1) {γ : ℕ → ℝ}
    {x g_est δM y : ℕ → PiLp 2 fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)}
    (hx : ∀ k, x (k + 1) = algoStep W (γ k) (x k) (y k))
    (hy : ∀ k, y k = g_est k + δM k) (k : ℕ) :
    Matrix.agentMean (x (k + 1)) = Matrix.agentMean (x k) +
      ((n : ℝ)⁻¹ * γ k) • (-(∑ i : Fin n, g_est k i) + (-∑ i : Fin n, δM k i)) := by
  rw [agentMean_algo_succ hW hW1 (hx k), hy k]
  simp_rw [agentMean_fin_apply, PiLp.add_apply, Finset.sum_add_distrib]
  module

/-- Lipschitz bound on `consensusDriftError` in terms of per-agent consensus errors
`‖Matrix.agentMean (x k) - x k i‖`. -/
theorem norm_consensusDriftError_le {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {g_loc : ℕ → Fin n → E → E}
    {x g_est : ℕ → PiLp 2 fun _ : Fin n ↦ E} {L : ℝ}
    (hmatch : ∀ k i, g_est k i = g_loc k i (x k i))
    (hlip : ∀ k i θ₁ θ₂, ‖g_loc k i θ₁ - g_loc k i θ₂‖ ≤ L * ‖θ₁ - θ₂‖) (k : ℕ) :
    ‖consensusDriftError g_loc x g_est k‖ ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n, L * ‖Matrix.agentMean (x k) - x k i‖ := by
  rw [consensusDriftError_apply, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg n))
  calc ‖∑ i : Fin n, (g_est k i - g_loc k i (Matrix.agentMean (x k)))‖
      ≤ ∑ i : Fin n, ‖g_est k i - g_loc k i (Matrix.agentMean (x k))‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin n, L * ‖Matrix.agentMean (x k) - x k i‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [hmatch k i, norm_sub_rev (Matrix.agentMean (x k)) (x k i)]
        exact hlip k i (x k i) (Matrix.agentMean (x k))

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have hsum : (fun k ↦ ∑ i ∈ insert a t, f i k) = fun k ↦ f a k + ∑ i ∈ t, f i k :=
      funext fun k ↦ Finset.sum_insert hat
    rw [hsum]
    simpa only [add_zero] using
      (hf a (Finset.mem_insert_self a t)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Under asymptotic consensus `‖Matrix.agentMean (x k) - x k i‖ → 0`, both `consensusDriftError`
and `sumConsensusDriftError` converge to `0`. -/
theorem tendsto_consensusDriftError_zero {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {g_loc : ℕ → Fin n → E → E}
    {x g_est : ℕ → PiLp 2 fun _ : Fin n ↦ E} {L : ℝ}
    (hmatch : ∀ k i, g_est k i = g_loc k i (x k i))
    (hlip : ∀ k i θ₁ θ₂, ‖g_loc k i θ₁ - g_loc k i θ₂‖ ≤ L * ‖θ₁ - θ₂‖)
    (hcons : ∀ i : Fin n, Tendsto (fun k ↦ ‖Matrix.agentMean (x k) - x k i‖) atTop (𝓝 0)) :
    Tendsto (consensusDriftError g_loc x g_est) atTop (𝓝 0) ∧
      Tendsto (sumConsensusDriftError g_loc x g_est) atTop (𝓝 0) := by
  have hsum_tend : Tendsto (fun k ↦ ∑ i : Fin n, L * ‖Matrix.agentMean (x k) - x k i‖)
      atTop (𝓝 0) :=
    tendsto_finset_sum_zero Finset.univ fun i _ ↦ by
      simpa only [mul_zero] using (hcons i).const_mul L
  have hsum_err : Tendsto (sumConsensusDriftError g_loc x g_est) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ ?_) hsum_tend
    calc ‖sumConsensusDriftError g_loc x g_est k‖
        ≤ ∑ i : Fin n, ‖g_est k i - g_loc k i (Matrix.agentMean (x k))‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin n, L * ‖Matrix.agentMean (x k) - x k i‖ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [hmatch k i, norm_sub_rev (Matrix.agentMean (x k)) (x k i)]
          exact hlip k i (x k i) (Matrix.agentMean (x k))
  have hmean_err : Tendsto (consensusDriftError g_loc x g_est) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun k ↦ norm_nonneg _)
      (fun k ↦ norm_consensusDriftError_le hmatch hlip k)
      (by simpa only [mul_zero] using hsum_tend.const_mul (n : ℝ)⁻¹)
  exact ⟨hmean_err, hsum_err⟩

/-- Scaling step sizes by `c > 0` and noise by `c⁻¹` leaves `IsKushnerClarkNoise` invariant. -/
theorem isKushnerClarkNoise_const_mul_inv_smul_iff {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {γ : ℕ → ℝ} {ζ : ℕ → E} {c : ℝ} (hc : 0 < c) :
    ProbabilityTheory.IsKushnerClarkNoise (fun k ↦ c * γ k) (fun k ↦ c⁻¹ • ζ k) ↔
      ProbabilityTheory.IsKushnerClarkNoise γ ζ := by
  have hterm : ∀ k, (c * γ k) • (c⁻¹ • ζ k) = γ k • ζ k := fun k ↦ by
    rw [smul_smul, mul_comm c (γ k), mul_assoc, mul_inv_cancel₀ hc.ne', mul_one]
  rw [ProbabilityTheory.isKushnerClarkNoise_iff, ProbabilityTheory.isKushnerClarkNoise_iff]
  constructor
  · intro h T hT ε hε
    obtain ⟨N, hN⟩ := h (c * T) (mul_pos hc hT) ε hε
    refine ⟨N, fun p hp q hpq hqT ↦ ?_⟩
    have hwin : ProbabilityTheory.stepClock (fun k ↦ c * γ k) q ≤
        ProbabilityTheory.stepClock (fun k ↦ c * γ k) p + c * T := by
      rw [ProbabilityTheory.stepClock_const_mul, ProbabilityTheory.stepClock_const_mul,
        ← mul_add]
      exact mul_le_mul_of_nonneg_left hqT hc.le
    simpa only [hterm] using hN p hp q hpq hwin
  · intro h T hT ε hε
    obtain ⟨N, hN⟩ := h (T / c) (div_pos hT hc) ε hε
    refine ⟨N, fun p hp q hpq hqT ↦ ?_⟩
    have hwin : ProbabilityTheory.stepClock γ q ≤ ProbabilityTheory.stepClock γ p + T / c := by
      rw [ProbabilityTheory.stepClock_const_mul, ProbabilityTheory.stepClock_const_mul] at hqT
      have hmul := mul_le_mul_of_nonneg_left hqT (inv_pos.mpr hc).le
      simpa only [mul_add, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul, div_eq_inv_mul] using hmul
    simpa only [hterm] using hN p hp q hpq hwin

/-- Combining vanishing consensus drift discrepancy and Kushner–Clark mean noise yields
`IsKushnerClarkNoise` for the combined perturbation `-consensusDriftError - agentMean δM` (and its
rescaled sum). -/
theorem isKushnerClarkNoise_neg_consensusDriftError_sub_agentMean {n : ℕ} (hn : 0 < n)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {γ : ℕ → ℝ} (hγ_nn : ∀ k, 0 ≤ γ k) {g_loc : ℕ → Fin n → E → E}
    {x g_est δM : ℕ → PiLp 2 fun _ : Fin n ↦ E} {L : ℝ}
    (hmatch : ∀ k i, g_est k i = g_loc k i (x k i))
    (hlip : ∀ k i θ₁ θ₂, ‖g_loc k i θ₁ - g_loc k i θ₂‖ ≤ L * ‖θ₁ - θ₂‖)
    (hcons : ∀ i : Fin n, Tendsto (fun k ↦ ‖Matrix.agentMean (x k) - x k i‖) atTop (𝓝 0))
    (hδM_kc : ProbabilityTheory.IsKushnerClarkNoise γ (fun k ↦ Matrix.agentMean (δM k))) :
    ProbabilityTheory.IsKushnerClarkNoise γ
        (fun k ↦ -consensusDriftError g_loc x g_est k - Matrix.agentMean (δM k)) ∧
      ProbabilityTheory.IsKushnerClarkNoise (fun k ↦ (n : ℝ)⁻¹ * γ k)
        (fun k ↦ -sumConsensusDriftError g_loc x g_est k - ∑ i : Fin n, δM k i) := by
  obtain ⟨hmean_err, hsum_err⟩ := tendsto_consensusDriftError_zero hmatch hlip hcons
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc_inv : 0 < (n : ℝ)⁻¹ := inv_pos.mpr hn_pos
  have h1 : ProbabilityTheory.IsKushnerClarkNoise γ
      (fun k ↦ -consensusDriftError g_loc x g_est k - Matrix.agentMean (δM k)) :=
    ODE.isKushnerClarkNoise_sub
      (ODE.isKushnerClarkNoise_neg (ODE.isKushnerClarkNoise_of_tendsto_zero hγ_nn hmean_err))
      hδM_kc
  have hδM_sum_kc : ProbabilityTheory.IsKushnerClarkNoise (fun k ↦ (n : ℝ)⁻¹ * γ k)
      (fun k ↦ ∑ i : Fin n, δM k i) := by
    have heq : (fun k ↦ ∑ i : Fin n, δM k i) =
        fun k ↦ ((n : ℝ)⁻¹)⁻¹ • Matrix.agentMean (δM k) := by
      ext k
      rw [inv_inv, agentMean_fin_apply, smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul]
    rw [heq]
    exact (isKushnerClarkNoise_const_mul_inv_smul_iff hc_inv).mpr hδM_kc
  have h2 : ProbabilityTheory.IsKushnerClarkNoise (fun k ↦ (n : ℝ)⁻¹ * γ k)
      (fun k ↦ -sumConsensusDriftError g_loc x g_est k - ∑ i : Fin n, δM k i) :=
    ODE.isKushnerClarkNoise_sub
      (ODE.isKushnerClarkNoise_neg
        (ODE.isKushnerClarkNoise_of_tendsto_zero
          (fun k ↦ mul_nonneg hc_inv.le (hγ_nn k)) hsum_err))
      hδM_sum_kc
  exact ⟨h1, h2⟩

end AveragedDriftDecomposition

/-! ### 2. Time-Rescaling Invariance & Kushner–Yin Theorem (Theorem 1) -/

section TimeRescalingAndKushnerYin

/-- Scaling step sizes by `c > 0` scales the time coordinate of `stepClockIndex` by `c`. -/
lemma stepClockIndex_const_mul {γ : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (t : ℝ) :
    ProbabilityTheory.stepClockIndex (fun k ↦ c * γ k) (c * t) =
      ProbabilityTheory.stepClockIndex γ t := by
  classical
  rw [ProbabilityTheory.stepClockIndex_def, ProbabilityTheory.stepClockIndex_def]
  have hcond :
      (0 < c * t ∧ ∃ m : ℕ, c * t < ProbabilityTheory.stepClock (fun k ↦ c * γ k) (m + 1)) ↔
        (0 < t ∧ ∃ m : ℕ, t < ProbabilityTheory.stepClock γ (m + 1)) := by
    simp only [ProbabilityTheory.stepClock_const_mul, mul_pos_iff_of_pos_left hc,
      mul_lt_mul_iff_right₀ hc]
  by_cases h : 0 < t ∧ ∃ m : ℕ, t < ProbabilityTheory.stepClock γ (m + 1)
  · have h' : 0 < c * t ∧
        ∃ m : ℕ, c * t < ProbabilityTheory.stepClock (fun k ↦ c * γ k) (m + 1) :=
      hcond.mpr h
    rw [dite_eq_left h', dite_eq_left h]
    congr 1
    ext m
    rw [ProbabilityTheory.stepClock_const_mul, mul_lt_mul_iff_right₀ hc]
  · have h' : ¬ (0 < c * t ∧ ∃ m : ℕ,
        c * t < ProbabilityTheory.stepClock (fun k ↦ c * γ k) (m + 1)) := by
      rwa [hcond]
    rw [dite_eq_right h', dite_eq_right h]

/-- Scaling step sizes by `c > 0` rescales `ProbabilityTheory.interpolatedPath` linearly in time. -/
theorem interpolatedPath_const_mul {E : Type*} [AddCommGroup E] [Module ℝ E]
    (γ : ℕ → ℝ) (z : ℕ → E) {c : ℝ} (hc : 0 < c) (t : ℝ) :
    ProbabilityTheory.interpolatedPath (fun k ↦ c * γ k) z (c * t) =
      ProbabilityTheory.interpolatedPath γ z t := by
  rw [ProbabilityTheory.interpolatedPath_def, ProbabilityTheory.interpolatedPath_def]
  by_cases ht : t ≤ 0
  · have hct : c * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc.le ht
    rw [ite_eq_left hct, ite_eq_left ht]
  · have hct : ¬ (c * t ≤ 0) := not_le.mpr (mul_pos hc (not_le.mp ht))
    rw [ite_eq_right hct, ite_eq_right ht]
    dsimp only
    rw [stepClockIndex_const_mul hc t, ProbabilityTheory.stepClock_const_mul, ← mul_sub,
      mul_div_mul_left _ _ hc.ne']

/-- Scaling step sizes by `c > 0` leaves `ProbabilityTheory.aptOmegaLimit (interpolatedPath γ z)`
unchanged. -/
theorem aptOmegaLimit_interpolatedPath_const_mul {E : Type*} [NormedAddCommGroup E]
    [Module ℝ E] (γ : ℕ → ℝ) (z : ℕ → E) {c : ℝ} (hc : 0 < c) :
    ProbabilityTheory.aptOmegaLimit (ProbabilityTheory.interpolatedPath (fun k ↦ c * γ k) z) =
      ProbabilityTheory.aptOmegaLimit (ProbabilityTheory.interpolatedPath γ z) := by
  ext w
  rw [ProbabilityTheory.mem_aptOmegaLimit_iff, ProbabilityTheory.mem_aptOmegaLimit_iff]
  constructor
  · rintro ⟨τ, hτ_top, hτ_lim⟩
    refine ⟨fun k ↦ τ k / c, ?_, ?_⟩
    · have hc_inv : 0 < c⁻¹ := inv_pos.mpr hc
      simpa only [div_eq_mul_inv] using hτ_top.atTop_mul_const hc_inv
    · refine hτ_lim.congr fun k ↦ ?_
      rw [← interpolatedPath_const_mul γ z hc (τ k / c), mul_div_cancel₀ _ hc.ne']
  · rintro ⟨τ, hτ_top, hτ_lim⟩
    refine ⟨fun k ↦ c * τ k, hτ_top.const_mul_atTop hc, ?_⟩
    exact hτ_lim.congr fun k ↦ (interpolatedPath_const_mul γ z hc (τ k)).symm

private lemma not_summable_const_mul_iff {γ : ℕ → ℝ} {c : ℝ} (hc : 0 < c) :
    ¬ Summable (fun k ↦ c * γ k) ↔ ¬ Summable γ := by
  refine not_congr ⟨fun h ↦ ?_, fun h ↦ h.mul_left c⟩
  exact (h.mul_left c⁻¹).congr fun k ↦ inv_mul_cancel_left₀ hc.ne' (γ k)

/-- Time-rescaling equivalence for finite-horizon differential inclusion solutions under
positive field scaling `x ↦ c • H x`. -/
theorem isDiffInclusionSolOn_const_smul_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : E → Set E} {c : ℝ} (hc : 0 < c) {T : ℝ} {γ : ℝ → E} :
    ODE.IsDiffInclusionSolOn (fun x ↦ c • H x) T γ ↔
      ODE.IsDiffInclusionSolOn H (c * T) (fun u ↦ γ (u / c)) := by
  have hc_inv : c⁻¹ ≠ 0 := inv_ne_zero hc.ne'
  constructor
  · rintro ⟨v, hv_int, hv_rep, hv_ae⟩
    refine ⟨fun u ↦ c⁻¹ • v (u / c), ?_, fun t ht ↦ ?_, ?_⟩
    · have hv' := hv_int.comp_mul_right (c := c⁻¹)
      rw [zero_div, div_inv_eq_mul, mul_comm T c] at hv'
      exact (hv'.congr_ae (ae_of_all _ fun u ↦ by
        simp only [div_eq_mul_inv])).smul c⁻¹
    · dsimp only
      have ht_mem : t / c ∈ Set.Icc 0 T := ⟨div_nonneg ht.1 hc.le, (div_le_iff₀ hc).mpr
        (by simpa [mul_comm] using ht.2)⟩
      rw [zero_div, hv_rep (t / c) ht_mem]
      congr 1
      rw [intervalIntegral.integral_smul, intervalIntegral.integral_comp_div v hc.ne',
        zero_div, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
    · have hq : MeasureTheory.QuasiMeasurePreserving (fun u : ℝ ↦ c⁻¹ • u) volume volume :=
        MeasureTheory.Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hc_inv
      rw [ae_restrict_iff' measurableSet_Icc] at hv_ae ⊢
      filter_upwards [hq.ae hv_ae] with u hu hu_mem
      have hu_mem' : u / c ∈ Set.Icc 0 T := ⟨div_nonneg hu_mem.1 hc.le, (div_le_iff₀ hc).mpr
        (by simpa [mul_comm] using hu_mem.2)⟩
      have hmem := hu (by simpa [smul_eq_mul, div_eq_inv_mul] using hu_mem')
      rw [smul_eq_mul, mul_comm c⁻¹ u, ← div_eq_mul_inv] at hmem
      obtain ⟨w, hw, hweq⟩ := Set.mem_smul_set.mp hmem
      have hneg : -(c⁻¹ • v (u / c)) = w := by
        rw [← smul_neg, ← hweq, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
      rwa [hneg]
  · rintro ⟨v, hv_int, hv_rep, hv_ae⟩
    refine ⟨fun t ↦ c • v (c * t), ?_, fun t ht ↦ ?_, ?_⟩
    · have hv' : IntervalIntegrable (fun t ↦ v (c * t)) volume (0 / c) ((c * T) / c) :=
        hv_int.comp_mul_left
      rw [zero_div, mul_div_cancel_left₀ _ hc.ne'] at hv'
      exact hv'.smul c
    · have hct_mem : c * t ∈ Set.Icc 0 (c * T) := ⟨mul_nonneg hc.le ht.1,
        mul_le_mul_of_nonneg_left ht.2 hc.le⟩
      have h0 := hv_rep (c * t) hct_mem
      dsimp only at h0
      rw [zero_div, mul_div_cancel_left₀ _ hc.ne'] at h0
      rw [h0, intervalIntegral.integral_smul, intervalIntegral.smul_integral_comp_mul_left,
        mul_zero]
    · have hq : MeasureTheory.QuasiMeasurePreserving (fun t : ℝ ↦ c • t) volume volume :=
        MeasureTheory.Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hc.ne'
      rw [ae_restrict_iff' measurableSet_Icc] at hv_ae ⊢
      filter_upwards [hq.ae hv_ae] with t ht ht_mem
      have hct_mem : c * t ∈ Set.Icc 0 (c * T) := ⟨mul_nonneg hc.le ht_mem.1,
        mul_le_mul_of_nonneg_left ht_mem.2 hc.le⟩
      have hmem := ht hct_mem
      rw [smul_eq_mul, mul_div_cancel_left₀ _ hc.ne'] at hmem
      rw [← smul_neg]
      exact Set.smul_mem_smul_set hmem

/-- Time-rescaling equivalence for global differential inclusion solutions under `x ↦ c • H x`. -/
theorem isDiffInclusionSol_const_smul_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : E → Set E} {c : ℝ} (hc : 0 < c) {γ : ℝ → E} :
    ODE.IsDiffInclusionSol (fun x ↦ c • H x) γ ↔
      ODE.IsDiffInclusionSol H (fun u ↦ γ (u / c)) := by
  constructor
  · rintro ⟨hcont, hsol⟩
    refine ⟨hcont.comp (continuous_id.div_const c).continuousOn fun u hu ↦
      div_nonneg hu hc.le, fun T hT ↦ ?_⟩
    have hT' : 0 < T / c := div_pos hT hc
    have heq : T = c * (T / c) := (mul_div_cancel₀ T hc.ne').symm
    rw [heq]
    exact (isDiffInclusionSolOn_const_smul_iff hc).mp (hsol (T / c) hT')
  · rintro ⟨hcont, hsol⟩
    refine ⟨?_, fun T hT ↦ (isDiffInclusionSolOn_const_smul_iff hc).mpr
      (hsol (c * T) (mul_pos hc hT))⟩
    have heq : EqOn (fun t ↦ γ ((c * t) / c)) γ (Set.Ici 0) := fun t _ ↦ by
      dsimp only
      rw [mul_div_cancel_left₀ _ hc.ne']
    exact (hcont.comp (continuous_const.mul continuous_id).continuousOn fun t ht ↦
      mul_nonneg hc.le ht).congr heq.symm

/-- Invariance of internal chain transitivity under positive scalar rescaling `x ↦ c • H x`. -/
theorem isDiffInclusionICT_const_smul_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : E → Set E} {c : ℝ} (hc : 0 < c) {L : Set E} :
    ODE.IsDiffInclusionICT (fun x ↦ c • H x) L ↔ ODE.IsDiffInclusionICT H L := by
  rw [ODE.isDiffInclusionICT_iff, ODE.isDiffInclusionICT_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h ε hε T hT z₁ hz₁ z₂ hz₂ ↦ ?_,
    fun h ε hε T hT z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  · obtain ⟨k, γ, t, ht, hsol, hmem, h0, hlast, hjump⟩ :=
      h hε (div_pos hT hc) z₁ hz₁ z₂ hz₂
    refine ⟨k, fun i u ↦ γ i (u / c), fun i ↦ c * t i, fun i ↦ ?_, fun i ↦ ?_,
      fun i s hs ↦ ?_, ?_, ?_, fun i ↦ ?_⟩
    · exact (div_lt_iff₀' hc).mp (ht i)
    · exact (isDiffInclusionSolOn_const_smul_iff hc).mp (hsol i)
    · refine hmem i (s / c) ⟨div_nonneg hs.1 hc.le, (div_le_iff₀ hc).mpr ?_⟩
      simpa [mul_comm] using hs.2
    · simpa [zero_div] using h0
    · simpa [mul_div_cancel_left₀ _ hc.ne'] using hlast
    · simpa [mul_div_cancel_left₀ _ hc.ne', zero_div] using hjump i
  · obtain ⟨k, γ, t, ht, hsol, hmem, h0, hlast, hjump⟩ :=
      h hε (mul_pos hc hT) z₁ hz₁ z₂ hz₂
    refine ⟨k, fun i s ↦ γ i (c * s), fun i ↦ t i / c, fun i ↦ ?_, fun i ↦ ?_,
      fun i s hs ↦ ?_, ?_, ?_, fun i ↦ ?_⟩
    · exact (lt_div_iff₀ hc).mpr (by simpa [mul_comm] using ht i)
    · refine (isDiffInclusionSolOn_const_smul_iff hc).mpr ?_
      simpa only [mul_div_cancel₀ _ hc.ne'] using hsol i
    · refine hmem i (c * s) ⟨mul_nonneg hc.le hs.1, ?_⟩
      exact (le_div_iff₀' hc).mp hs.2
    · simpa [mul_zero] using h0
    · simpa [mul_div_cancel₀ _ hc.ne'] using hlast
    · simpa [mul_div_cancel₀ _ hc.ne', mul_zero] using hjump i

/-- **Kushner–Yin / Kushner–Clark differential inclusion theorem** on a compact invariant region
`K` (with the uniform equicontinuity and uniform Cesàro convergence hypotheses on `K`): for
`X (k + 1) = X k + γ k • (-g k (X k) + β k + δM k)` with Marchaud `G`, diminishing slowly
varying positive non-summable `γ`, and Kushner–Clark `β` and `δM`, `aptOmegaLimit` is a nonempty
compact internally chain transitive set of `G`, `X k` and its interpolation converge in distance to
`aptOmegaLimit`, and every convergent shifted subsequence of interpolants converges uniformly on
compacts to a solution of `\dot{X} ∈ -G(X)` remaining in `aptOmegaLimit`. -/
theorem kushnerYin_inclusion_compact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {G : E → Set E} (hG : ODE.IsMarchaudMap G) {K : Set E}
    (hK : IsCompact K) {X β δM : ℕ → E} {g : ℕ → E → E} {γ : ℕ → ℝ}
    (hγ_pos : ∀ k, 0 < γ k) (hγ_div : ¬ Summable γ) (hγ_zero : Tendsto γ atTop (𝓝 0))
    (hγ_var : ∀ ε > (0 : ℝ), ∃ Δ > (0 : ℝ), ∃ K₀ : ℕ, ∀ k ≥ K₀, ∀ j ≥ k,
      ProbabilityTheory.stepClock γ j ≤ ProbabilityTheory.stepClock γ k + Δ →
        |γ j - γ k| ≤ ε * γ k)
    (hstep : ∀ k, X (k + 1) = X k + γ k • (-g k (X k) + β k + δM k))
    (hXK : ∀ k, X k ∈ K)
    (hg_bdd : ∃ M_g : ℝ, ∀ k, ∀ x ∈ K, ‖g k x‖ ≤ M_g)
    (hg_equi : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ k, ∀ x ∈ K, ∀ y ∈ K,
      dist x y < δ → dist (g k x) (g k y) < ε)
    (hg_cesaro : ∀ ε > (0 : ℝ), ∃ J₀ K₀ : ℕ, ∀ k ≥ K₀, ∀ j ≥ J₀, ∀ x ∈ K,
      Metric.infDist ((j : ℝ)⁻¹ • ∑ l ∈ Finset.Ico k (k + j), g l x) (G x) < ε)
    (hβ : ProbabilityTheory.IsKushnerClarkNoise γ β)
    (hδM : ProbabilityTheory.IsKushnerClarkNoise γ δM) :
    let L := ProbabilityTheory.aptOmegaLimit (ProbabilityTheory.interpolatedPath γ X)
    L.Nonempty ∧ L ⊆ K ∧ IsCompact L ∧ ODE.IsDiffInclusionICT G L ∧
      Tendsto (fun k ↦ Metric.infDist (X k) L) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ Metric.infDist (ProbabilityTheory.interpolatedPath γ X t) L) atTop (𝓝 0) ∧
      ∀ {τ : ℕ → ℝ}, Tendsto τ atTop atTop →
        ∃ (φ : ℕ → ℕ) (γ_lim : ℝ → E), StrictMono φ ∧ ODE.IsDiffInclusionSol G γ_lim ∧
          (∀ s ≥ (0 : ℝ), γ_lim s ∈ L) ∧
          ∀ T ≥ (0 : ℝ),
            TendstoUniformlyOn (fun m s ↦ ProbabilityTheory.interpolatedPath γ X (τ (φ m) + s))
              γ_lim atTop (Set.Icc 0 T) := by
  have hstep' : ∀ k, X (k + 1) = X k + γ k • (-g k (X k) + (β k + δM k)) := fun k ↦ by
    rw [hstep k, add_assoc]
  have hζ : ProbabilityTheory.IsKushnerClarkNoise γ (fun k ↦ β k + δM k) :=
    ODE.isKushnerClarkNoise_add hβ hδM
  obtain ⟨hne, hsub, hcomp⟩ := ODE.aptOmegaLimit_nonempty_and_subset_of_cesaro_perturbed
    hG hK hγ_pos hγ_div hγ_zero hγ_var hstep' hXK hg_bdd hg_equi hg_cesaro hζ
  obtain ⟨hdist_d, hdist_c⟩ := ODE.tendsto_infDist_aptOmegaLimit_of_cesaro_perturbed
    hG hK hγ_pos hγ_div hγ_zero hγ_var hstep' hXK hg_bdd hg_equi hg_cesaro hζ
  have hict := ODE.aptOmegaLimit_isDiffInclusionICT_of_cesaro_perturbed
    hG hK hγ_pos hγ_div hγ_zero hγ_var hstep' hXK hg_bdd hg_equi hg_cesaro hζ
  refine ⟨hne, hsub, hcomp, hict, hdist_d, hdist_c, fun {τ} hτ ↦ ?_⟩
  exact ODE.exists_subseq_tendstoUniformlyOn_shift_of_cesaro_perturbed
    hG hK hγ_pos hγ_div hγ_zero hγ_var hstep' hXK hg_bdd hg_equi hg_cesaro hζ hτ

/-- Almost-sure Kushner–Yin differential inclusion theorem for bounded stochastic iterates `X k ω`
when `g` is uniformly bounded, equicontinuous, and uniformly Cesàro convergent to `G` on every
compact subset `K ⊆ E`. -/
theorem ae_kushnerYin_inclusion_of_isBounded {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {G : E → Set E} (hG : ODE.IsMarchaudMap G)
    {X β δM : ℕ → Ω → E} {g : ℕ → E → E} {γ : ℕ → ℝ}
    (hγ_pos : ∀ k, 0 < γ k) (hγ_div : ¬ Summable γ) (hγ_zero : Tendsto γ atTop (𝓝 0))
    (hγ_var : ∀ ε > (0 : ℝ), ∃ Δ > (0 : ℝ), ∃ K₀ : ℕ, ∀ k ≥ K₀, ∀ j ≥ k,
      ProbabilityTheory.stepClock γ j ≤ ProbabilityTheory.stepClock γ k + Δ →
        |γ j - γ k| ≤ ε * γ k)
    (hstep : ∀ k ω, X (k + 1) ω = X k ω + γ k • (-g k (X k ω) + β k ω + δM k ω))
    (hX_bdd : ∀ᵐ ω ∂μ, Bornology.IsBounded (Set.range fun k ↦ X k ω))
    (hg_bdd : ∀ K : Set E, IsCompact K → ∃ M_g : ℝ, ∀ k, ∀ x ∈ K, ‖g k x‖ ≤ M_g)
    (hg_equi : ∀ K : Set E, IsCompact K → ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ k, ∀ x ∈ K, ∀ y ∈ K, dist x y < δ → dist (g k x) (g k y) < ε)
    (hg_cesaro : ∀ K : Set E, IsCompact K → ∀ ε > (0 : ℝ), ∃ J₀ K₀ : ℕ,
      ∀ k ≥ K₀, ∀ j ≥ J₀, ∀ x ∈ K,
        Metric.infDist ((j : ℝ)⁻¹ • ∑ l ∈ Finset.Ico k (k + j), g l x) (G x) < ε)
    (hβ : ∀ᵐ ω ∂μ, ProbabilityTheory.IsKushnerClarkNoise γ (fun k ↦ β k ω))
    (hδM : ∀ᵐ ω ∂μ, ProbabilityTheory.IsKushnerClarkNoise γ (fun k ↦ δM k ω)) :
    ∀ᵐ ω ∂μ,
      let L := ProbabilityTheory.aptOmegaLimit (ProbabilityTheory.interpolatedPath γ fun k ↦ X k ω)
      L.Nonempty ∧ IsCompact L ∧ Bornology.IsBounded L ∧ ODE.IsDiffInclusionICT G L ∧
        Tendsto (fun k ↦ Metric.infDist (X k ω) L) atTop (𝓝 0) ∧
        Tendsto (fun t ↦ Metric.infDist
          (ProbabilityTheory.interpolatedPath γ (fun k ↦ X k ω) t) L) atTop (𝓝 0) ∧
        ∀ {τ : ℕ → ℝ}, Tendsto τ atTop atTop →
          ∃ (φ : ℕ → ℕ) (γ_lim : ℝ → E), StrictMono φ ∧ ODE.IsDiffInclusionSol G γ_lim ∧
            (∀ s ≥ (0 : ℝ), γ_lim s ∈ L) ∧
            ∀ T ≥ (0 : ℝ),
              TendstoUniformlyOn
                (fun m s ↦ ProbabilityTheory.interpolatedPath γ (fun k ↦ X k ω) (τ (φ m) + s))
                γ_lim atTop (Set.Icc 0 T) := by
  filter_upwards [hX_bdd, hβ, hδM] with ω hω_bdd hω_β hω_δM
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp hω_bdd
  have hK : IsCompact (Metric.closedBall (0 : E) R) := isCompact_closedBall 0 R
  have hXK : ∀ k, X k ω ∈ Metric.closedBall (0 : E) R := fun k ↦ hR (Set.mem_range_self k)
  obtain ⟨hne, _, hcomp, hict, hdist_d, hdist_c, hshift⟩ := kushnerYin_inclusion_compact
    hG hK hγ_pos hγ_div hγ_zero hγ_var (fun k ↦ hstep k ω) hXK (hg_bdd _ hK)
    (hg_equi _ hK) (hg_cesaro _ hK) hω_β hω_δM
  exact ⟨hne, hcomp, hcomp.isBounded, hict, hdist_d, hdist_c, hshift⟩

end TimeRescalingAndKushnerYin

/-! ### 3. Mean-Iterate Differential Inclusion Convergence (Theorem 2) -/

section MeanIterateConvergence

private lemma finset_sum_mem_finset_sum_set {ι E : Type*} [AddCommMonoid E]
    (s : Finset ι) {S : ι → Set E} {v : ι → E} (hv : ∀ i ∈ s, v i ∈ S i) :
    (∑ i ∈ s, v i) ∈ ∑ i ∈ s, S i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    exact Set.add_mem_add (hv a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ hv i (Finset.mem_insert_of_mem hi))

private lemma tendsto_finset_sum_nhds {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset ι) {f : ι → ℕ → E} {l : ι → E}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact tendsto_const_nhds
  | insert a t hat ih =>
    have hsum : (fun k ↦ ∑ i ∈ insert a t, f i k) = fun k ↦ f a k + ∑ i ∈ t, f i k :=
      funext fun k ↦ Finset.sum_insert hat
    rw [hsum, Finset.sum_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma exists_closedBall_covering_of_consensus {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : Set E} (hK : IsCompact K)
    {x : ℕ → PiLp 2 fun _ : Fin n ↦ E} (hxK : ∀ k, Matrix.agentMean (x k) ∈ K)
    (hcons : ∀ i : Fin n, Tendsto (fun k ↦ ‖Matrix.agentMean (x k) - x k i‖) atTop (𝓝 0)) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ k (i : Fin n), x k i ∈ Metric.closedBall (0 : E) R := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, le_rfl, fun _ i ↦ Fin.elim0 i⟩
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : E)
  have hb_each : ∀ i : Fin n, ∃ B_i : ℝ, ∀ k, ‖x k i‖ ≤ B_i := fun i ↦ by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hcons i) 1 zero_lt_one
    have hpre : ∀ k < N, ‖x k i‖ ≤
        (Finset.range (N + 1)).sup' (Finset.nonempty_range_add_one) (fun j ↦ ‖x j i‖) :=
      fun k hk ↦ Finset.le_sup' (fun j ↦ ‖x j i‖) (Finset.mem_range.mpr (by omega))
    refine ⟨max (max 0 R₀ + 1)
      ((Finset.range (N + 1)).sup' (Finset.nonempty_range_add_one) (fun j ↦ ‖x j i‖)), fun k ↦ ?_⟩
    by_cases hk : k < N
    · exact (hpre k hk).trans (le_max_right _ _)
    · have hk_ge : N ≤ k := not_lt.mp hk
      have hdist := hN k hk_ge
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hdist
      have hmean : ‖Matrix.agentMean (x k)‖ ≤ max 0 R₀ := by
        have hmem := hR₀ (hxK k)
        rw [Metric.mem_closedBall, dist_zero_right] at hmem
        exact hmem.trans (le_max_right _ _)
      calc ‖x k i‖ = ‖Matrix.agentMean (x k) - (Matrix.agentMean (x k) - x k i)‖ := by
            congr 1; abel
        _ ≤ ‖Matrix.agentMean (x k)‖ + ‖Matrix.agentMean (x k) - x k i‖ := norm_sub_le _ _
        _ ≤ max 0 R₀ + 1 := add_le_add hmean hdist.le
        _ ≤ _ := le_max_left _ _
  choose B hB using hb_each
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let R : ℝ := max 0 (Finset.univ.sup' hne B)
  refine ⟨R, le_max_left _ _, fun k i ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (hB i k).trans ((Finset.le_sup' B (Finset.mem_univ i)).trans (le_max_right _ _))

/-- Under asymptotic consensus `‖Matrix.agentMean (x k) - x k i‖ → 0` and closed-graph locally
bounded local maps `H i` with `(∑ i, H i θ) ⊆ H_sum θ`, any selection `g_est k i ∈ H i (x k i)`
satisfies `(∑ i, g_est k i) ∈ ODE.setValuedEnlargement H_sum ε (Matrix.agentMean (x k))`
eventually for every `ε > 0`. -/
theorem eventually_sum_mem_setValuedEnlargement_of_tendsto_consensus {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Fin n → E → Set E} {H_sum : E → Set E}
    (hH_closed : ∀ i : Fin n, ODE.HasClosedGraphSetValued (H i))
    (hH_locbdd : ∀ i : Fin n, ODE.IsLocallyBoundedSetValued (H i))
    (hH_sum_sup : ∀ θ : E, (∑ i : Fin n, H i θ) ⊆ H_sum θ)
    {K : Set E} (hK : IsCompact K) {x g_est : ℕ → PiLp 2 fun _ : Fin n ↦ E}
    (hxK : ∀ k, Matrix.agentMean (x k) ∈ K)
    (hg_mem : ∀ k i, g_est k i ∈ H i (x k i))
    (hcons : ∀ i : Fin n, Tendsto (fun k ↦ ‖Matrix.agentMean (x k) - x k i‖) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ k ≥ N,
      (∑ i : Fin n, g_est k i) ∈ ODE.setValuedEnlargement H_sum ε (Matrix.agentMean (x k)) := by
  by_contra hnot
  push Not at hnot
  choose k_next hk_ge hk_bad using hnot
  let φ : ℕ → ℕ := Nat.rec (k_next 0) fun _ prev ↦ k_next (prev + 1)
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun m ↦ by
    change φ m < k_next (φ m + 1)
    exact Nat.lt_of_succ_le (hk_ge (φ m + 1))
  have hφ_bad : ∀ m, (∑ i : Fin n, g_est (φ m) i) ∉
      ODE.setValuedEnlargement H_sum ε (Matrix.agentMean (x (φ m))) := fun m ↦ by
    cases m with
    | zero => exact hk_bad 0
    | succ m => exact hk_bad (φ m + 1)
  obtain ⟨R, _, hR⟩ := exists_closedBall_covering_of_consensus hK hxK hcons
  have hK_ball : IsCompact (Metric.closedBall (0 : E) R) := isCompact_closedBall 0 R
  have hM_each : ∀ i : Fin n, ∃ M_i : ℝ, 0 ≤ M_i ∧ ∀ y ∈ Metric.closedBall (0 : E) R,
      ∀ v ∈ H i y, ‖v‖ ≤ M_i := fun i ↦ (hH_locbdd i).exists_bound_on_isCompact hK_ball
  choose M hM0 hM using hM_each
  let P : Set (E × (Fin n → E)) :=
    K ×ˢ Set.pi Set.univ (fun i : Fin n ↦ Metric.closedBall (0 : E) (M i))
  have hP : IsCompact P := hK.prod (isCompact_univ_pi fun i ↦ isCompact_closedBall 0 (M i))
  let seq : ℕ → E × (Fin n → E) := fun m ↦ (Matrix.agentMean (x (φ m)), fun i ↦ g_est (φ m) i)
  have hseq_mem : ∀ m, seq m ∈ P := fun m ↦ by
    refine ⟨hxK (φ m), fun i _ ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hM i (x (φ m) i) (hR (φ m) i) (g_est (φ m) i) (hg_mem (φ m) i)
  obtain ⟨⟨x_lim, v_lim⟩, _, ψ, hψ_mono, hψ_lim⟩ := hP.tendsto_subseq hseq_mem
  have hxmean_lim : Tendsto (fun j ↦ Matrix.agentMean (x (φ (ψ j)))) atTop (𝓝 x_lim) :=
    continuous_fst.continuousAt.tendsto.comp hψ_lim
  have hg_lim : ∀ i : Fin n, Tendsto (fun j ↦ g_est (φ (ψ j)) i) atTop (𝓝 (v_lim i)) := fun i ↦
    ((continuous_apply i).comp continuous_snd).continuousAt.tendsto.comp hψ_lim
  have hφψ_top : Tendsto (fun j ↦ φ (ψ j)) atTop atTop :=
    (hφ_strict.comp hψ_mono).tendsto_atTop
  have hx_lim : ∀ i : Fin n, Tendsto (fun j ↦ x (φ (ψ j)) i) atTop (𝓝 x_lim) := fun i ↦ by
    have hdiff0 : Tendsto (fun j ↦ x (φ (ψ j)) i - Matrix.agentMean (x (φ (ψ j))))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact ((hcons i).comp hφψ_top).congr fun j ↦ norm_sub_rev _ _
    have hadd := hdiff0.add hxmean_lim
    rw [zero_add] at hadd
    exact hadd.congr fun j ↦ sub_add_cancel (x (φ (ψ j)) i) (Matrix.agentMean (x (φ (ψ j))))
  have hv_mem : ∀ i : Fin n, v_lim i ∈ H i x_lim := fun i ↦
    (hH_closed i).mem_of_tendsto (hx_lim i) (hg_lim i) fun j ↦ hg_mem (φ (ψ j)) i
  have hv_sum_mem : (∑ i : Fin n, v_lim i) ∈ H_sum x_lim :=
    hH_sum_sup x_lim (finset_sum_mem_finset_sum_set Finset.univ fun i _ ↦ hv_mem i)
  have hsum_lim : Tendsto (fun j ↦ ∑ i : Fin n, g_est (φ (ψ j)) i) atTop
      (𝓝 (∑ i : Fin n, v_lim i)) :=
    tendsto_finset_sum_nhds Finset.univ fun i _ ↦ hg_lim i
  obtain ⟨J₁, hJ₁⟩ := Metric.tendsto_atTop.mp hxmean_lim ε hε
  obtain ⟨J₂, hJ₂⟩ := Metric.tendsto_atTop.mp hsum_lim ε hε
  let j := max J₁ J₂
  have h1 : dist x_lim (Matrix.agentMean (x (φ (ψ j)))) ≤ ε := by
    rw [dist_comm]
    exact (hJ₁ j (le_max_left _ _)).le
  have h2 : dist (∑ i : Fin n, g_est (φ (ψ j)) i) (∑ i : Fin n, v_lim i) ≤ ε :=
    (hJ₂ j (le_max_right _ _)).le
  exact hφ_bad (ψ j) ⟨x_lim, h1, ∑ i : Fin n, v_lim i, hv_sum_mem, h2⟩

/-- Existence of a vanishing enlargement schedule `δ k → 0` such that
`(∑ i, g_est k i) ∈ ODE.setValuedEnlargement H_sum (δ k) (Matrix.agentMean (x k))` for every `k`.
-/
theorem exists_tendsto_zero_setValuedEnlargement_of_consensus {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Fin n → E → Set E} {H_sum : E → Set E}
    (hH_nonempty : ∀ i : Fin n, ∀ θ : E, (H i θ).Nonempty)
    (hH_closed : ∀ i : Fin n, ODE.HasClosedGraphSetValued (H i))
    (hH_locbdd : ∀ i : Fin n, ODE.IsLocallyBoundedSetValued (H i))
    (hH_sum_sup : ∀ θ : E, (∑ i : Fin n, H i θ) ⊆ H_sum θ)
    {K : Set E} (hK : IsCompact K) {x g_est : ℕ → PiLp 2 fun _ : Fin n ↦ E}
    (hxK : ∀ k, Matrix.agentMean (x k) ∈ K)
    (hg_mem : ∀ k i, g_est k i ∈ H i (x k i))
    (hcons : ∀ i : Fin n, Tendsto (fun k ↦ ‖Matrix.agentMean (x k) - x k i‖) atTop (𝓝 0)) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ k, (∑ i : Fin n, g_est k i) ∈
        ODE.setValuedEnlargement H_sum (δ k) (Matrix.agentMean (x k)) := by
  have hN_ex : ∀ m : ℕ, ∃ N : ℕ, ∀ k ≥ N,
      (∑ i : Fin n, g_est k i) ∈
        ODE.setValuedEnlargement H_sum (1 / ((m : ℝ) + 1)) (Matrix.agentMean (x k)) := fun m ↦
    eventually_sum_mem_setValuedEnlargement_of_tendsto_consensus hH_closed hH_locbdd hH_sum_sup
      hK hxK hg_mem hcons (by positivity)
  choose N₀ hN₀ using hN_ex
  let N : ℕ → ℕ := Nat.rec (N₀ 0) fun m prev ↦ max (prev + 1) (N₀ (m + 1))
  have hN_strict : StrictMono N := strictMono_nat_of_lt_succ fun m ↦ by
    change N m < max (N m + 1) (N₀ (m + 1))
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hN_ge : ∀ m, N₀ m ≤ N m := fun m ↦ by
    cases m with
    | zero => exact le_rfl
    | succ m => exact le_max_right _ _
  have hH_sum_ne : ∀ θ : E, (H_sum θ).Nonempty := fun θ ↦ by
    choose w hw using fun i : Fin n ↦ hH_nonempty i θ
    exact ⟨∑ i : Fin n, w i,
      hH_sum_sup θ (finset_sum_mem_finset_sum_set Finset.univ fun i _ ↦ hw i)⟩
  let w0 : ℕ → E := fun k ↦ (hH_sum_ne (Matrix.agentMean (x k))).some
  have hw0 : ∀ k, w0 k ∈ H_sum (Matrix.agentMean (x k)) := fun k ↦
    (hH_sum_ne (Matrix.agentMean (x k))).some_mem
  let m_of_k : ℕ → ℕ := Nat.rec 0 fun k acc ↦
    @ite ℕ (N (acc + 1) ≤ k + 1) (Nat.decLe (N (acc + 1)) (k + 1)) (acc + 1) acc
  have hm_mono : Monotone m_of_k := monotone_nat_of_le_succ fun k ↦ by
    change m_of_k k ≤ @ite ℕ (N (m_of_k k + 1) ≤ k + 1) _ (m_of_k k + 1) (m_of_k k)
    split_ifs <;> omega
  have hm_N_le : ∀ k, N 0 ≤ k → N (m_of_k k) ≤ k := fun k ↦ by
    induction k with
    | zero =>
      intro h0
      simpa [m_of_k] using h0
    | succ k ih =>
      intro hk1
      change N (@ite ℕ (N (m_of_k k + 1) ≤ k + 1) _ (m_of_k k + 1) (m_of_k k)) ≤ k + 1
      split_ifs with h
      · exact h
      · by_cases hk0 : N 0 ≤ k
        · exact (ih hk0).trans (Nat.le_succ k)
        · have hm0 : m_of_k k = 0 := by
            by_contra hne
            have hpos : 1 ≤ m_of_k k := Nat.pos_of_ne_zero hne
            have hle : ∀ j, 1 ≤ m_of_k j → N 1 ≤ j := fun j ↦ by
              induction j with
              | zero => simp [m_of_k]
              | succ j ihj =>
                change 1 ≤ @ite ℕ (N (m_of_k j + 1) ≤ j + 1) _ (m_of_k j + 1) (m_of_k j) → _
                split_ifs with hj
                · intro _
                  rcases Nat.eq_zero_or_pos (m_of_k j) with h0 | hposj
                  · simpa [h0] using hj
                  · exact (ihj hposj).trans (Nat.le_succ j)
                · intro hposj; exact (ihj hposj).trans (Nat.le_succ j)
            have hN1 : N 1 ≤ k := hle k hpos
            have hN01 : N 0 < N 1 := hN_strict (by decide : 0 < 1)
            omega
          simpa [hm0] using hk1
  have hm_ge : ∀ M k, N M ≤ k → M ≤ m_of_k k := fun M ↦ by
    induction M with
    | zero => intro _ _; exact Nat.zero_le _
    | succ M ih =>
      intro k hk
      have hNM_lt : N M < N (M + 1) := hN_strict (Nat.lt_succ_self M)
      have hk_pos : 0 < k := lt_of_le_of_lt (Nat.zero_le (N M)) (lt_of_lt_of_le hNM_lt hk)
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
      have hj : N M ≤ j := by omega
      have hmj : M ≤ m_of_k j := ih j hj
      change M + 1 ≤ @ite ℕ (N (m_of_k j + 1) ≤ j + 1) _ (m_of_k j + 1) (m_of_k j)
      split_ifs with h
      · omega
      · rcases lt_or_eq_of_le hmj with hgt | heq
        · exact hgt
        · exfalso; apply h; rw [← heq]; exact hk
  let δ : ℕ → ℝ := fun k ↦
    @ite ℝ (k < N 0) (Nat.decLt k (N 0))
      (dist (∑ i : Fin n, g_est k i) (w0 k))
      (1 / ((Nat.cast (m_of_k k) : ℝ) + 1))
  have hδ_tend : Tendsto δ atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
    refine ⟨N M, fun k hk ↦ ?_⟩
    have hge0 : N 0 ≤ k := (hN_strict.monotone (Nat.zero_le M)).trans hk
    have hk_not : ¬ k < N 0 := not_lt.mpr hge0
    have hM_le_max : M ≤ m_of_k k := hm_ge M k hk
    have hδ_eq : δ k = 1 / ((Nat.cast (m_of_k k) : ℝ) + 1) := by dsimp only [δ]; split_ifs; rfl
    rw [dist_zero_right, hδ_eq, Real.norm_of_nonneg (by positivity)]
    have hle : (1 : ℝ) / ((Nat.cast (m_of_k k) : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hM_le_max)
    exact hle.trans_lt hM
  refine ⟨δ, hδ_tend, ?_⟩
  intro k
  rcases Nat.lt_or_ge k (N 0) with hk | hge0
  · have hδ_eq : δ k = dist (∑ i : Fin n, g_est k i) (w0 k) := by
      dsimp only [δ]
      exact ite_eq_left_of_eq_true _ _ (eq_true hk)
    rw [hδ_eq]
    exact ⟨Matrix.agentMean (x k), by simp, w0 k, hw0 k, le_rfl⟩
  · have hδ_eq : δ k = 1 / ((Nat.cast (m_of_k k) : ℝ) + 1) := by
      dsimp only [δ]
      exact ite_eq_right_of_eq_false _ _ (eq_false (not_lt.mpr hge0))
    rw [hδ_eq]
    exact hN₀ (m_of_k k) k ((hN_ge (m_of_k k)).trans (hm_N_le k hge0))

/-- Shifted uniform limit-curve extraction property for `ProbabilityTheory.interpolatedPath γ z`
with respect to a set-valued field `H` and compact invariant set `L`. -/
def HasShiftedDILimitCurves {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : E → Set E) (γ : ℕ → ℝ) (z : ℕ → E) (L : Set E) : Prop :=
  ∀ {τ : ℕ → ℝ}, Tendsto τ atTop atTop →
    ∃ (φ : ℕ → ℕ) (γ_lim : ℝ → E),
      StrictMono φ ∧ ODE.IsDiffInclusionSol H γ_lim ∧ (∀ s ≥ (0 : ℝ), γ_lim s ∈ L) ∧
      ∀ T ≥ (0 : ℝ),
        TendstoUniformlyOn (fun m s ↦ ProbabilityTheory.interpolatedPath γ z (τ (φ m) + s))
          γ_lim atTop (Set.Icc 0 T)

/-- Definitional expansion of `HasShiftedDILimitCurves`. -/
lemma hasShiftedDILimitCurves_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : E → Set E) (γ : ℕ → ℝ) (z : ℕ → E) (L : Set E) :
    HasShiftedDILimitCurves H γ z L ↔
      ∀ {τ : ℕ → ℝ}, Tendsto τ atTop atTop →
        ∃ (φ : ℕ → ℕ) (γ_lim : ℝ → E),
          StrictMono φ ∧ ODE.IsDiffInclusionSol H γ_lim ∧ (∀ s ≥ (0 : ℝ), γ_lim s ∈ L) ∧
          ∀ T ≥ (0 : ℝ),
            TendstoUniformlyOn (fun m s ↦ ProbabilityTheory.interpolatedPath γ z (τ (φ m) + s))
              γ_lim atTop (Set.Icc 0 T) :=
  Iff.rfl

/-- Characterization of `HasShiftedDILimitCurves`. -/
@[simp, grind =]
lemma hasShiftedDILimitCurves_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : E → Set E) (γ : ℕ → ℝ) (z : ℕ → E) (L : Set E) :
    HasShiftedDILimitCurves H γ z L ↔
      ∀ {τ : ℕ → ℝ}, Tendsto τ atTop atTop →
        ∃ (φ : ℕ → ℕ) (γ_lim : ℝ → E),
          StrictMono φ ∧ ODE.IsDiffInclusionSol H γ_lim ∧ (∀ s ≥ (0 : ℝ), γ_lim s ∈ L) ∧
          ∀ T ≥ (0 : ℝ),
            TendstoUniformlyOn (fun m s ↦ ProbabilityTheory.interpolatedPath γ z (τ (φ m) + s))
              γ_lim atTop (Set.Icc 0 T) :=
  Iff.rfl

/-- Mean-iterate and per-agent differential-inclusion tracking conclusion: `L = aptOmegaLimit` of
the mean interpolated path is a nonempty compact internally chain transitive set of `H`, both
`Matrix.agentMean (x k)`, each `x k i`, and the continuous interpolant converge in distance to `L`,
and shifted interpolants extract limit solutions of `\dot{θ} ∈ -(n⁻¹ • H)(θ)` inside `L`. -/
def TracksInclusionICT {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (H : E → Set E) (γ : ℕ → ℝ) (x : ℕ → PiLp 2 fun _ : Fin n ↦ E) : Prop :=
  let z : ℕ → E := fun k ↦ Matrix.agentMean (x k)
  let L := ProbabilityTheory.aptOmegaLimit (ProbabilityTheory.interpolatedPath γ z)
  L.Nonempty ∧ IsCompact L ∧ Bornology.IsBounded L ∧ ODE.IsDiffInclusionICT H L ∧
    Tendsto (fun k ↦ Metric.infDist (z k) L) atTop (𝓝 0) ∧
    (∀ i : Fin n, Tendsto (fun k ↦ Metric.infDist (x k i) L) atTop (𝓝 0)) ∧
    Tendsto (fun t ↦ Metric.infDist (ProbabilityTheory.interpolatedPath γ z t) L) atTop (𝓝 0) ∧
    HasShiftedDILimitCurves (fun θ ↦ (n : ℝ)⁻¹ • H θ) γ z L

/-- Definitional expansion of `TracksInclusionICT`. -/
lemma tracksInclusionICT_def {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (H : E → Set E) (γ : ℕ → ℝ) (x : ℕ → PiLp 2 fun _ : Fin n ↦ E) :
    TracksInclusionICT H γ x ↔
      let z : ℕ → E := fun k ↦ Matrix.agentMean (x k)
      let L := ProbabilityTheory.aptOmegaLimit (ProbabilityTheory.interpolatedPath γ z)
      L.Nonempty ∧ IsCompact L ∧ Bornology.IsBounded L ∧ ODE.IsDiffInclusionICT H L ∧
        Tendsto (fun k ↦ Metric.infDist (z k) L) atTop (𝓝 0) ∧
        (∀ i : Fin n, Tendsto (fun k ↦ Metric.infDist (x k i) L) atTop (𝓝 0)) ∧
        Tendsto (fun t ↦ Metric.infDist (ProbabilityTheory.interpolatedPath γ z t) L)
          atTop (𝓝 0) ∧
        HasShiftedDILimitCurves (fun θ ↦ (n : ℝ)⁻¹ • H θ) γ z L :=
  Iff.rfl

/-- Characterization of `TracksInclusionICT`. -/
@[simp, grind =]
lemma tracksInclusionICT_iff {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (H : E → Set E) (γ : ℕ → ℝ) (x : ℕ → PiLp 2 fun _ : Fin n ↦ E) :
    TracksInclusionICT H γ x ↔
      let z : ℕ → E := fun k ↦ Matrix.agentMean (x k)
      let L := ProbabilityTheory.aptOmegaLimit (ProbabilityTheory.interpolatedPath γ z)
      L.Nonempty ∧ IsCompact L ∧ Bornology.IsBounded L ∧ ODE.IsDiffInclusionICT H L ∧
        Tendsto (fun k ↦ Metric.infDist (z k) L) atTop (𝓝 0) ∧
        (∀ i : Fin n, Tendsto (fun k ↦ Metric.infDist (x k i) L) atTop (𝓝 0)) ∧
        Tendsto (fun t ↦ Metric.infDist (ProbabilityTheory.interpolatedPath γ z t) L)
          atTop (𝓝 0) ∧
        HasShiftedDILimitCurves (fun θ ↦ (n : ℝ)⁻¹ • H θ) γ z L :=
  Iff.rfl

/-- General perturbed mean-iterate tracking reduction: given rescaled step dynamics
`z (k + 1) = z k + (n⁻¹ * γ k) • (-d k + ζ k)` remaining in compact `K` with
`d k ∈ ODE.setValuedEnlargement H (δ k) (z k)`, `δ k → 0`, Kushner–Clark `ζ`, and consensus
`‖z k - x k i‖ → 0`, `TracksInclusionICT H γ x` holds. -/
theorem tracksInclusionICT_of_perturbed {n m : ℕ} (hn : 0 < n)
    {H : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m))} (hH_mar : ODE.IsMarchaudMap H)
    {γ : ℕ → ℝ} (hγ_pos : ∀ k, 0 < γ k) (hγ_div : ¬ Summable γ) (hγ_zero : Tendsto γ atTop (𝓝 0))
    {x : ℕ → PiLp 2 fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)}
    {d ζ : ℕ → EuclideanSpace ℝ (Fin m)} {δ : ℕ → ℝ}
    (hstep : ∀ k, Matrix.agentMean (x (k + 1)) =
      Matrix.agentMean (x k) + ((n : ℝ)⁻¹ * γ k) • (-d k + ζ k))
    {K : Set (EuclideanSpace ℝ (Fin m))} (hK : IsCompact K)
    (hzK : ∀ k, Matrix.agentMean (x k) ∈ K)
    (hd_pert : ∀ k, d k ∈ ODE.setValuedEnlargement H (δ k) (Matrix.agentMean (x k)))
    (hδ_zero : Tendsto δ atTop (𝓝 0))
    (hζ_kc : ProbabilityTheory.IsKushnerClarkNoise (fun k ↦ (n : ℝ)⁻¹ * γ k) ζ)
    (hcons : ∀ i : Fin n, Tendsto (fun k ↦ ‖Matrix.agentMean (x k) - x k i‖) atTop (𝓝 0)) :
    TracksInclusionICT H γ x := by
  let z : ℕ → EuclideanSpace ℝ (Fin m) := fun k ↦ Matrix.agentMean (x k)
  let η : ℕ → ℝ := fun k ↦ (n : ℝ)⁻¹ * γ k
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc_inv : 0 < (n : ℝ)⁻¹ := inv_pos.mpr hn_pos
  have hη_pos : ∀ k, 0 < η k := fun k ↦ mul_pos hc_inv (hγ_pos k)
  have hη_div : ¬ Summable η := (not_summable_const_mul_iff hc_inv).mpr hγ_div
  have hη_zero : Tendsto η atTop (𝓝 0) := by
    simpa only [mul_zero] using hγ_zero.const_mul (n : ℝ)⁻¹
  obtain ⟨hne, _, hcomp⟩ := ODE.aptOmegaLimit_nonempty_and_subset_of_perturbed
    hH_mar hK hη_pos hη_div hη_zero hstep hzK hd_pert hδ_zero hζ_kc
  obtain ⟨hdist_d, hdist_c_η⟩ := ODE.tendsto_infDist_aptOmegaLimit_of_perturbed
    hH_mar hK hη_pos hη_div hη_zero hstep hzK hd_pert hδ_zero hζ_kc
  have hict_η := ODE.aptOmegaLimit_isDiffInclusionICT_of_perturbed
    hH_mar hK hη_pos hη_div hη_zero hstep hzK hd_pert hδ_zero hζ_kc
  have hL_eq : ProbabilityTheory.aptOmegaLimit (ProbabilityTheory.interpolatedPath η z) =
      ProbabilityTheory.aptOmegaLimit (ProbabilityTheory.interpolatedPath γ z) :=
    aptOmegaLimit_interpolatedPath_const_mul γ z hc_inv
  rw [hL_eq] at hne hcomp hdist_d hdist_c_η hict_η
  have hdist_c : Tendsto (fun t ↦ Metric.infDist (ProbabilityTheory.interpolatedPath γ z t)
      (ProbabilityTheory.aptOmegaLimit (ProbabilityTheory.interpolatedPath γ z)))
      atTop (𝓝 0) := by
    have hcomp_t := hdist_c_η.comp (tendsto_id.const_mul_atTop hc_inv)
    refine hcomp_t.congr fun t ↦ ?_
    dsimp only [Function.comp_def, id_eq]
    rw [interpolatedPath_const_mul γ z hc_inv t]
  have hdist_agent : ∀ i : Fin n, Tendsto (fun k ↦ Metric.infDist (x k i)
      (ProbabilityTheory.aptOmegaLimit (ProbabilityTheory.interpolatedPath γ z)))
      atTop (𝓝 0) := fun i ↦ by
    refine squeeze_zero (fun _ ↦ Metric.infDist_nonneg) (fun k ↦ ?_)
      (by simpa only [add_zero] using hdist_d.add (hcons i))
    calc Metric.infDist (x k i)
            (ProbabilityTheory.aptOmegaLimit (ProbabilityTheory.interpolatedPath γ z))
          ≤ Metric.infDist (z k)
              (ProbabilityTheory.aptOmegaLimit (ProbabilityTheory.interpolatedPath γ z)) +
            dist (x k i) (z k) := Metric.infDist_le_infDist_add_dist
        _ = Metric.infDist (z k)
              (ProbabilityTheory.aptOmegaLimit (ProbabilityTheory.interpolatedPath γ z)) +
            ‖z k - x k i‖ := by rw [dist_comm, dist_eq_norm]
  refine ⟨hne, hcomp, hcomp.isBounded, hict_η, hdist_d, hdist_agent, hdist_c, fun {τ} hτ ↦ ?_⟩
  obtain ⟨φ, γ_unscaled, hφ_mono, hsol_unscaled, hmem_unscaled, hunif_unscaled⟩ :=
    ODE.exists_subseq_tendstoUniformlyOn_shift_of_perturbed
      hH_mar hK hη_pos hη_div hη_zero hstep hzK hd_pert hδ_zero hζ_kc
      (hτ.const_mul_atTop hc_inv)
  let γ_lim : ℝ → EuclideanSpace ℝ (Fin m) := fun t ↦ γ_unscaled ((n : ℝ)⁻¹ * t)
  refine ⟨φ, γ_lim, hφ_mono, ?_, fun s hs ↦ ?_, fun T hT ↦ ?_⟩
  · refine (isDiffInclusionSol_const_smul_iff hc_inv).mpr ?_
    have heq : (fun u ↦ γ_lim (u / (n : ℝ)⁻¹)) = γ_unscaled := by
      ext u
      dsimp only [γ_lim]
      rw [div_eq_mul_inv, inv_inv, mul_comm u (n : ℝ), ← mul_assoc,
        inv_mul_cancel₀ hn_pos.ne', one_mul]
    rwa [heq]
  · rw [← hL_eq]
    exact hmem_unscaled _ (mul_nonneg hc_inv.le hs)
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hunif' := Metric.tendstoUniformlyOn_iff.mp
      (hunif_unscaled ((n : ℝ)⁻¹ * T) (mul_nonneg hc_inv.le hT)) ε hε
    filter_upwards [hunif'] with j hj s hs
    have hscaled : (n : ℝ)⁻¹ * s ∈ Set.Icc 0 ((n : ℝ)⁻¹ * T) :=
      ⟨mul_nonneg hc_inv.le hs.1, mul_le_mul_of_nonneg_left hs.2 hc_inv.le⟩
    have hdist := hj ((n : ℝ)⁻¹ * s) hscaled
    dsimp only [γ_lim]
    rwa [← mul_add, interpolatedPath_const_mul γ z hc_inv (τ (φ j) + s)] at hdist

/-- Deterministic mean-iterate differential inclusion tracking for continuous weakly convex agent
objectives `f i` under asymptotic consensus and Kushner–Clark mean noise. -/
theorem meanIterate_inclusion_of_weaklyConvex {n m : ℕ} (hn : 0 < n)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsHermitian) (hW1 : W *ᵥ (fun _ ↦ 1) = fun _ ↦ 1)
    {γ : ℕ → ℝ} (hγ_pos : ∀ k, 0 < γ k) (hγ_div : ¬ Summable γ) (hγ_zero : Tendsto γ atTop (𝓝 0))
    {ρ : Fin n → ℝ} {f : Fin n → EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : ∀ i : Fin n, NonsmoothOptimization.IsWeaklyConvex (ρ i) (f i))
    (hcont : ∀ i : Fin n, Continuous (f i))
    {x g_est δM y : ℕ → PiLp 2 fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)}
    (hx : ∀ k, x (k + 1) = algoStep W (γ k) (x k) (y k))
    (hy : ∀ k, y k = g_est k + δM k)
    (hg_mem : ∀ k i, g_est k i ∈ NonsmoothOptimization.clarkeGradSet (f i) (x k i))
    (hx_bdd : Bornology.IsBounded (Set.range fun k ↦ Matrix.agentMean (x k)))
    (hcons : ∀ i : Fin n, Tendsto (fun k ↦ ‖Matrix.agentMean (x k) - x k i‖) atTop (𝓝 0))
    (hδM_kc : ProbabilityTheory.IsKushnerClarkNoise γ (fun k ↦ Matrix.agentMean (δM k))) :
    TracksInclusionICT (NonsmoothOptimization.clarkeGradSet (globalObjective f)) γ x := by
  let F := globalObjective f
  let H := NonsmoothOptimization.clarkeGradSet F
  let z : ℕ → EuclideanSpace ℝ (Fin m) := fun k ↦ Matrix.agentMean (x k)
  let η : ℕ → ℝ := fun k ↦ (n : ℝ)⁻¹ * γ k
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc_inv : 0 < (n : ℝ)⁻¹ := inv_pos.mpr hn_pos
  have hH_mar : ODE.IsMarchaudMap H := isMarchaudMap_clarkeGradSet_globalObjective hf hcont
  have hH_loc_mar : ∀ i : Fin n, ODE.IsMarchaudMap (NonsmoothOptimization.clarkeGradSet (f i)) :=
    fun i ↦ (hf i).isMarchaudMap_clarkeGradSet (hcont i)
  have hH_sum_eq : ∀ θ, (∑ i : Fin n, NonsmoothOptimization.clarkeGradSet (f i) θ) ⊆ H θ :=
    fun θ ↦ (clarkeGradSet_globalObjective hf hcont θ).symm.subset
  obtain ⟨R, hR⟩ :=
    (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin m))).mp hx_bdd
  let K := Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) R
  have hK : IsCompact K := isCompact_closedBall 0 R
  have hzK : ∀ k, z k ∈ K := fun k ↦ hR (Set.mem_range_self k)
  obtain ⟨δ, hδ_zero, hd_pert⟩ := exists_tendsto_zero_setValuedEnlargement_of_consensus
    (fun i θ ↦ (hH_loc_mar i).nonempty θ) (fun i ↦ (hH_loc_mar i).hasClosedGraph)
    (fun i ↦ (hH_loc_mar i).isLocallyBounded) hH_sum_eq hK hzK hg_mem hcons
  let d : ℕ → EuclideanSpace ℝ (Fin m) := fun k ↦ ∑ i : Fin n, g_est k i
  let ζ : ℕ → EuclideanSpace ℝ (Fin m) := fun k ↦ -∑ i : Fin n, δM k i
  have hstep : ∀ k, z (k + 1) = z k + η k • (-d k + ζ k) :=
    agentMean_algo_succ_eq_sum_clarke hW hW1 hx hy
  have hζ_kc : ProbabilityTheory.IsKushnerClarkNoise η ζ := by
    have heq : ζ = fun k ↦ ((n : ℝ)⁻¹)⁻¹ • (-Matrix.agentMean (δM k)) := by
      ext k
      simp only [ζ, inv_inv, agentMean_fin_apply, smul_neg, smul_smul,
        mul_inv_cancel₀ hn_pos.ne', one_smul]
    rw [heq]
    exact (isKushnerClarkNoise_const_mul_inv_smul_iff hc_inv).mpr
      (ODE.isKushnerClarkNoise_neg hδM_kc)
  exact tracksInclusionICT_of_perturbed hn hH_mar hγ_pos hγ_div hγ_zero hstep hK hzK hd_pert
    hδ_zero hζ_kc hcons

/-- Almost-sure mean-iterate differential inclusion convergence under Assumptions 1, 2, 4, 5 for
general continuous weakly convex local objectives `f i`. -/
theorem ae_meanIterate_inclusion_of_weaklyConvex {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : MeasureTheory.Filtration ℕ mΩ} {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsFiniteMeasure μ] {n m : ℕ} (hn : 0 < n) {κ : Type*} [Fintype κ]
    [DecidableEq κ] {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsHermitian)
    (hW1 : W *ᵥ (fun _ ↦ 1) = fun _ ↦ 1) {R_mat : Matrix (Fin n) κ ℝ}
    (hR_mat : Matrix.IsDisagreementBasis R_mat) {β : ℝ} (hβ : β < 1)
    (hspec : Matrix.disagreementSpectralRadius W R_mat hW ≤ β) {γ : ℕ → ℝ}
    (hγ_pos : ∀ k, 0 < γ k) (hγ_rm : ProbabilityTheory.IsRobbinsMonroStepSize γ)
    {ρ : Fin n → ℝ} {f : Fin n → EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : ∀ i : Fin n, NonsmoothOptimization.IsWeaklyConvex (ρ i) (f i))
    (hcont : ∀ i : Fin n, Continuous (f i))
    {x g_est δM y : ℕ → Ω → PiLp 2 fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)}
    (hx : ∀ k ω, x (k + 1) ω = algoStep W (γ k) (x k ω) (y k ω))
    (hy : ∀ k ω, y k ω = g_est k ω + δM k ω)
    (hg_mem : ∀ k ω i, g_est k ω i ∈ NonsmoothOptimization.clarkeGradSet (f i) (x k ω i))
    (hδM_md : ∀ i : Fin n, MeasureTheory.IsMartingaleDifference (fun k ω ↦ δM k ω i) ℱ μ)
    (hδM_L2 : ∀ i : Fin n, ∀ k : ℕ, MeasureTheory.MemLp (fun ω ↦ δM k ω i) 2 μ)
    {R_noise : ℝ} (hR_noise : 0 ≤ R_noise)
    (hδM_bdd : ∀ i : Fin n, ∀ k : ℕ, ∫ ω, ‖δM k ω i‖ ^ 2 ∂μ ≤ R_noise)
    (hy_bdd : ∀ᵐ ω ∂μ, ∃ B : ℝ, ∀ k i, ‖y k ω i‖ ≤ B)
    (hx_bdd : ∀ᵐ ω ∂μ, ∀ i : Fin n, Bornology.IsBounded (Set.range fun k ↦ x k ω i)) :
    ∀ᵐ ω ∂μ, TracksInclusionICT (NonsmoothOptimization.clarkeGradSet (globalObjective f)) γ
      (fun k ↦ x k ω) := by
  have hcons_ae := ae_tendsto_consensus_of_algo hW hW1 hR_mat hβ hspec hγ_rm hx hy_bdd
  have hmean_bdd := ae_isBounded_range_agentMean_of_forall hx_bdd
  have hkc_ae := ae_isKushnerClarkNoise_agentMean hγ_rm hδM_md hδM_L2 hR_noise hδM_bdd
  filter_upwards [hcons_ae, hmean_bdd, hkc_ae] with ω hω_cons hω_bdd hω_kc
  exact meanIterate_inclusion_of_weaklyConvex hn hW hW1 hγ_pos hγ_rm.not_summable
    hγ_rm.tendsto_zero hf hcont (fun k ↦ hx k ω) (fun k ↦ hy k ω) (fun k i ↦ hg_mem k ω i)
    hω_bdd hω_cons hω_kc

/-- Almost-sure mean-iterate differential inclusion convergence (Theorem 2) for
finite-max $C^{1,1}$ agent objectives `f i θ = max_{j ∈ s i} f_comp i j θ`. -/
theorem ae_meanIterate_inclusion_of_finset_sup' {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : MeasureTheory.Filtration ℕ mΩ} {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsFiniteMeasure μ] {n m : ℕ} (hn : 0 < n) {κ : Type*} [Fintype κ]
    [DecidableEq κ] {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsHermitian)
    (hW1 : W *ᵥ (fun _ ↦ 1) = fun _ ↦ 1) {R_mat : Matrix (Fin n) κ ℝ}
    (hR_mat : Matrix.IsDisagreementBasis R_mat) {β : ℝ} (hβ : β < 1)
    (hspec : Matrix.disagreementSpectralRadius W R_mat hW ≤ β) {γ : ℕ → ℝ}
    (hγ_pos : ∀ k, 0 < γ k) (hγ_rm : ProbabilityTheory.IsRobbinsMonroStepSize γ)
    {ι : Type*} (s : Fin n → Finset ι) (hs : ∀ i, (s i).Nonempty)
    {f_comp : Fin n → ι → EuclideanSpace ℝ (Fin m) → ℝ}
    {g_comp : Fin n → ι → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} {L_lip : ℝ}
    (hgrad : ∀ i, ∀ j ∈ s i, ∀ θ, HasGradientAt (f_comp i j) (g_comp i j θ) θ)
    (hlip : ∀ i, ∀ j ∈ s i, ∀ θ₁ θ₂, ‖g_comp i j θ₁ - g_comp i j θ₂‖ ≤ L_lip * ‖θ₁ - θ₂‖)
    {x g_est δM y : ℕ → Ω → PiLp 2 fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)}
    (hx : ∀ k ω, x (k + 1) ω = algoStep W (γ k) (x k ω) (y k ω))
    (hy : ∀ k ω, y k ω = g_est k ω + δM k ω)
    (hg_mem : ∀ k ω i, g_est k ω i ∈
      NonsmoothOptimization.clarkeGradSet (localMaxObjective (s i) (hs i) (f_comp i)) (x k ω i))
    (hδM_md : ∀ i : Fin n, MeasureTheory.IsMartingaleDifference (fun k ω ↦ δM k ω i) ℱ μ)
    (hδM_L2 : ∀ i : Fin n, ∀ k : ℕ, MeasureTheory.MemLp (fun ω ↦ δM k ω i) 2 μ)
    {R_noise : ℝ} (hR_noise : 0 ≤ R_noise)
    (hδM_bdd : ∀ i : Fin n, ∀ k : ℕ, ∫ ω, ‖δM k ω i‖ ^ 2 ∂μ ≤ R_noise)
    (hy_bdd : ∀ᵐ ω ∂μ, ∃ B : ℝ, ∀ k i, ‖y k ω i‖ ≤ B)
    (hx_bdd : ∀ᵐ ω ∂μ, ∀ i : Fin n, Bornology.IsBounded (Set.range fun k ↦ x k ω i)) :
    ∀ᵐ ω ∂μ, TracksInclusionICT (NonsmoothOptimization.clarkeGradSet
      (globalObjective fun i ↦ localMaxObjective (s i) (hs i) (f_comp i))) γ (fun k ↦ x k ω) :=
  ae_meanIterate_inclusion_of_weaklyConvex hn hW hW1 hR_mat hβ hspec hγ_pos hγ_rm
    (fun i ↦ isWeaklyConvex_localMaxObjective (s i) (hs i) (hgrad i) (hlip i))
    (fun i ↦ continuous_localMaxObjective_of_hasGradientAt (s i) (hs i) (hgrad i))
    hx hy hg_mem hδM_md hδM_L2 hR_noise hδM_bdd hy_bdd hx_bdd

/-- Basis-free almost-sure mean-iterate differential inclusion convergence for nonnegative
symmetric row-sum-one `W` (`1 < n`) with `max |λ₁(W)| |λ_{n-1}(W)| < 1`. -/
theorem ae_meanIterate_inclusion_of_finset_sup'_of_eigenvalues {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : MeasureTheory.Filtration ℕ mΩ} {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsFiniteMeasure μ] {n m : ℕ} (hn : 1 < n) {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsHermitian) (hW_nn : ∀ i j, 0 ≤ W i j) (hW1 : W *ᵥ (fun _ ↦ 1) = fun _ ↦ 1)
    (hβ : max |hW.eigenvalues₀ ⟨1, by rw [Fintype.card_fin]; exact hn⟩|
      |hW.eigenvalues₀ ⟨n - 1, by rw [Fintype.card_fin]; omega⟩| < 1)
    {γ : ℕ → ℝ} (hγ_pos : ∀ k, 0 < γ k) (hγ_rm : ProbabilityTheory.IsRobbinsMonroStepSize γ)
    {ι : Type*} (s : Fin n → Finset ι) (hs : ∀ i, (s i).Nonempty)
    {f_comp : Fin n → ι → EuclideanSpace ℝ (Fin m) → ℝ}
    {g_comp : Fin n → ι → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} {L_lip : ℝ}
    (hgrad : ∀ i, ∀ j ∈ s i, ∀ θ, HasGradientAt (f_comp i j) (g_comp i j θ) θ)
    (hlip : ∀ i, ∀ j ∈ s i, ∀ θ₁ θ₂, ‖g_comp i j θ₁ - g_comp i j θ₂‖ ≤ L_lip * ‖θ₁ - θ₂‖)
    {x g_est δM y : ℕ → Ω → PiLp 2 fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)}
    (hx : ∀ k ω, x (k + 1) ω = algoStep W (γ k) (x k ω) (y k ω))
    (hy : ∀ k ω, y k ω = g_est k ω + δM k ω)
    (hg_mem : ∀ k ω i, g_est k ω i ∈
      NonsmoothOptimization.clarkeGradSet (localMaxObjective (s i) (hs i) (f_comp i)) (x k ω i))
    (hδM_md : ∀ i : Fin n, MeasureTheory.IsMartingaleDifference (fun k ω ↦ δM k ω i) ℱ μ)
    (hδM_L2 : ∀ i : Fin n, ∀ k : ℕ, MeasureTheory.MemLp (fun ω ↦ δM k ω i) 2 μ)
    {R_noise : ℝ} (hR_noise : 0 ≤ R_noise)
    (hδM_bdd : ∀ i : Fin n, ∀ k : ℕ, ∫ ω, ‖δM k ω i‖ ^ 2 ∂μ ≤ R_noise)
    (hy_bdd : ∀ᵐ ω ∂μ, ∃ B : ℝ, ∀ k i, ‖y k ω i‖ ≤ B)
    (hx_bdd : ∀ᵐ ω ∂μ, ∀ i : Fin n, Bornology.IsBounded (Set.range fun k ↦ x k ω i)) :
    ∀ᵐ ω ∂μ, TracksInclusionICT (NonsmoothOptimization.clarkeGradSet
      (globalObjective fun i ↦ localMaxObjective (s i) (hs i) (f_comp i))) γ (fun k ↦ x k ω) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨R_mat, hR_mat⟩ := Matrix.exists_isDisagreementBasis_fin n
  have hspec : Matrix.disagreementSpectralRadius W R_mat hW =
      max |hW.eigenvalues₀ ⟨1, by rw [Fintype.card_fin]; exact hn⟩|
        |hW.eigenvalues₀ ⟨n - 1, by rw [Fintype.card_fin]; omega⟩| :=
    disagreementSpectralRadius_eq_paper_beta hn hW hW_nn hW1 hR_mat
  exact ae_meanIterate_inclusion_of_finset_sup' (by omega) hW hW1 hR_mat hβ hspec.le hγ_pos hγ_rm
    s hs hgrad hlip hx hy hg_mem hδM_md hδM_L2 hR_noise hδM_bdd hy_bdd hx_bdd

end MeanIterateConvergence

end Papers.arxiv_1911_00844

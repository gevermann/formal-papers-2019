/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1909_07079.Convergence

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Applications: Dense Subgraph Discovery and Binary Hashing Formulations

Formalization of the two application problem reformulations and supervised hashing update rules in
Section 4 of Xiong et al. (*Fast Large-Scale Discrete Optimization Based on Principal Coordinate
Descent*, `arXiv:1909.07079v3`):

1. **Dense subgraph discovery** (Eqs. 13–14):
   - Binary `{0, 1}^n` formulation: maximize `xᵀ W x` subject to `xᵀ 1 = k` (Eq. 13).
   - Exact equivalence via `x = (1 / 2) * (y + 1)` with the `{-1, 1}^n` minimization problem
     `min_{y ∈ {-1, 1}^n} (-yᵀ W y - 2 yᵀ W 1 - 1ᵀ W 1)` subject to `yᵀ 1 = 2k - n` (`y ∈ Ω_k`)
     (Eq. 14), including the exact algebraic identity `-4 * xᵀ W x = -yᵀ W y - 2 yᵀ W 1 - 1ᵀ W 1`,
     objective-ordering equivalence, and finite-step DPCD convergence via Corollary 1.
2. **Supervised binary hashing** (Eqs. 15–19):
   - Objective `f(B, W) = (1 / 2) ‖Y - B W‖_F^2 + (δ / 2) ‖W‖_F^2` for
     `B ∈ {-1, 1}^{n × r}` and `W ∈ ℝ^{r × c}` (`δ > 0`) (Eqs. 15–16).
   - Exact matrix gradient `∇_B f(B, W) = (B W - Y) Wᵀ` (Eq. 17).
   - Exact closed-form ridge regression minimizer `W* = (Bᵀ B + δ I_r)^{-1} Bᵀ Y` (Eq. 18)
     when `δ > 0`, proved via positive definiteness (`PosDef`) and nonsingularity of
     `Bᵀ B + δ I_r` together with exact completion-of-the-square.
   - Exact closed-form linear hash regression minimizer `P* = (Xᵀ X)^{-1} Xᵀ B` (Eq. 19)
     whenever `Xᵀ X` is nonsingular (`IsUnit (Xᵀ * X).det`), with uniqueness when invertible.

## Main declarations

- `Papers.arxiv_1909_07079.zeroOneCube`, `Papers.arxiv_1909_07079.zeroOneConstrained`,
  `Papers.arxiv_1909_07079.zeroOneToSpin`, `Papers.arxiv_1909_07079.spinToZeroOne`,
  `Papers.arxiv_1909_07079.spinToZeroOne_mem_zeroOneConstrained_iff`,
  `Papers.arxiv_1909_07079.denseSubgraphObj`, `Papers.arxiv_1909_07079.denseSubgraphSpinObj`,
  `Papers.arxiv_1909_07079.denseSubgraphSpinObj_eq_neg_four_mul`,
  `Papers.arxiv_1909_07079.denseSubgraph_equiv_spin`,
  `Papers.arxiv_1909_07079.denseSubgraph_dpcd_converges`.
- `Papers.arxiv_1909_07079.hashingLoss`, `Papers.arxiv_1909_07079.hashingGradB`,
  `Papers.arxiv_1909_07079.hashingLoss_grad_B_formula`,
  `Papers.arxiv_1909_07079.hashingRidgeMatrix`,
  `Papers.arxiv_1909_07079.hashingRidgeMatrix_posDef`,
  `Papers.arxiv_1909_07079.hashingOptimalW`,
  `Papers.arxiv_1909_07079.hashingOptimalW_minimizes`,
  `Papers.arxiv_1909_07079.linearHashLoss`, `Papers.arxiv_1909_07079.linearHashOptimalP`,
  `Papers.arxiv_1909_07079.linearHashOptimalP_minimizes`.

## Source correspondence

Corresponds to `nips_DPCD.tex` (`arXiv:1909.07079v3`):
- Section 4.1 (Eqs. 13–14): `zeroOneConstrained`, `spinToZeroOne`, `denseSubgraphObj`,
  `denseSubgraphSpinObj`, `denseSubgraph_equiv_spin`, `denseSubgraph_dpcd_converges`.
- Section 4.2 (Eqs. 15–19): `hashingLoss`, `hashingGradB`, `hashingLoss_grad_B_formula`,
  `hashingOptimalW`, `hashingOptimalW_minimizes`, `linearHashLoss`, `linearHashOptimalP`,
  `linearHashOptimalP_minimizes`.

## Formalization Notes

In Section 4.2, Eqs. (15)–(16) write the ridge regularization parameter as `δ` whereas the
immediately following prose and Eq. (18) write `β`; both symbols denote the same positive
regularization scalar (`δ > 0` in Lean). In Eq. (19), taking `(Xᵀ X)^{-1}` requires `Xᵀ X` to be
nonsingular (stated explicitly via `IsUnit (Xᵀ * X).det`).
-/

public section

noncomputable section

open Finset Function Matrix
open scoped Gradient RealInnerProductSpace

namespace Papers.arxiv_1909_07079

/-! ### Dense subgraph discovery (Section 4.1, Eqs. 13–14) -/

section DenseSubgraph

variable {n : ℕ}

/-- The `{0, 1}^n` binary hypercube in `EuclideanSpace ℝ (Fin n)`. -/
@[expose] def zeroOneCube (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, x i = 0 ∨ x i = 1}

@[simp, grind =]
theorem mem_zeroOneCube_iff {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ zeroOneCube n ↔ ∀ i, x i = 0 ∨ x i = 1 := Iff.rfl

/-- Feasible set `{x ∈ {0, 1}^n | ∑ i, x i = k}` for cardinality-`k` dense subgraph discovery. -/
@[expose] def zeroOneConstrained (n k : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ zeroOneCube n | ∑ i : Fin n, x i = (k : ℝ)}

/-- Change of variables `y = 2x - 1` mapping `{0, 1}^n` to `{-1, 1}^n`. -/
@[expose] def zeroOneToSpin (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ 2 * x i - 1)

/-- Inverse change of variables `x = (1 / 2) * (y + 1)` mapping `{-1, 1}^n` to `{0, 1}^n`. -/
@[expose] def spinToZeroOne (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ (1 / 2 : ℝ) * (y i + 1))

@[simp]
theorem zeroOneToSpin_apply (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    zeroOneToSpin x i = 2 * x i - 1 := rfl

@[simp]
theorem spinToZeroOne_apply (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    spinToZeroOne y i = (1 / 2 : ℝ) * (y i + 1) := rfl

@[simp]
theorem spinToZeroOne_zeroOneToSpin (x : EuclideanSpace ℝ (Fin n)) :
    spinToZeroOne (zeroOneToSpin x) = x := by
  ext i
  change (1 / 2 : ℝ) * (2 * x i - 1 + 1) = x i
  ring

@[simp]
theorem zeroOneToSpin_spinToZeroOne (y : EuclideanSpace ℝ (Fin n)) :
    zeroOneToSpin (spinToZeroOne y) = y := by
  ext i
  change 2 * ((1 / 2 : ℝ) * (y i + 1)) - 1 = y i
  ring

/-- `zeroOneToSpin` maps `{0, 1}^n` into `{-1, 1}^n`. -/
theorem zeroOneToSpin_mem_binaryCube {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ zeroOneCube n) :
    zeroOneToSpin x ∈ binaryCube n := by
  intro i
  rw [zeroOneToSpin_apply]
  rcases mem_zeroOneCube_iff.mp hx i with h0 | h1
  · right; rw [h0]; ring
  · left; rw [h1]; ring

/-- `spinToZeroOne` maps `{-1, 1}^n` into `{0, 1}^n`. -/
theorem spinToZeroOne_mem_zeroOneCube {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ binaryCube n) :
    spinToZeroOne y ∈ zeroOneCube n := by
  intro i
  rw [spinToZeroOne_apply]
  rcases mem_binaryCube_iff.mp hy i with h1 | hm1
  · right; rw [h1]; ring
  · left; rw [hm1]; ring

/-- Exact feasibility equivalence: `y ∈ Ω_k` iff `x = (1 / 2)(y + 1)` lies in
`{x ∈ {0, 1}^n | ∑ i, x_i = k}`. -/
theorem spinToZeroOne_mem_zeroOneConstrained_iff {y : EuclideanSpace ℝ (Fin n)} (k : ℕ) :
    (y ∈ binaryCube n ∧ spinToZeroOne y ∈ zeroOneConstrained n k) ↔ y ∈ omegaSet n (some k) := by
  constructor
  · rintro ⟨hybin, _, hsum⟩
    refine ⟨hybin, ?_⟩
    have hsum' : ∑ i : Fin n, (1 / 2 : ℝ) * (y i + 1) = (k : ℝ) := hsum
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum'
    linarith
  · intro hy
    refine ⟨hy.1, spinToZeroOne_mem_zeroOneCube hy.1, ?_⟩
    change ∑ i : Fin n, (1 / 2 : ℝ) * (y i + 1) = (k : ℝ)
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    linarith [hy.2]

/-- Subgraph edge-weight objective `xᵀ W x = ∑ i, ∑ j, W i j * x i * x j` from Eq. (13). -/
@[expose] def denseSubgraphObj (W : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, W i j * x i * x j

/-- Equivalent `{-1, 1}^n` minimization objective `-yᵀ W y - 2 yᵀ W 1 - 1ᵀ W 1` from Eq. (14). -/
@[expose] def denseSubgraphSpinObj (W : Matrix (Fin n) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -(∑ i : Fin n, ∑ j : Fin n, W i j * y i * y j) -
    2 * (∑ i : Fin n, ∑ j : Fin n, W i j * y i) -
    ∑ i : Fin n, ∑ j : Fin n, W i j

/-- When `W` is symmetric (`Wᵀ = W`), `-yᵀ W y - 2 yᵀ W 1 - 1ᵀ W 1 = -4 * xᵀ W x` under
`x = (1 / 2)(y + 1)`. -/
theorem denseSubgraphSpinObj_eq_neg_four_mul {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm)
    (y : EuclideanSpace ℝ (Fin n)) :
    denseSubgraphSpinObj W y = -4 * denseSubgraphObj W (spinToZeroOne y) := by
  simp only [denseSubgraphSpinObj, denseSubgraphObj, spinToZeroOne_apply]
  have h1 : (-4 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, W i j * ((1 / 2 : ℝ) * (y i + 1)) *
      ((1 / 2 : ℝ) * (y j + 1)) =
      -(∑ i : Fin n, ∑ j : Fin n, W i j * (y i * y j + y i + y j + 1)) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hsplit : ∑ i : Fin n, ∑ j : Fin n, W i j * (y i * y j + y i + y j + 1) =
      (∑ i : Fin n, ∑ j : Fin n, W i j * y i * y j) +
      (∑ i : Fin n, ∑ j : Fin n, W i j * y i) +
      (∑ i : Fin n, ∑ j : Fin n, W i j * y j) +
      (∑ i : Fin n, ∑ j : Fin n, W i j) := by
    have hin : ∀ i : Fin n, ∑ j : Fin n, W i j * (y i * y j + y i + y j + 1) =
        ((∑ j : Fin n, W i j * y i * y j) + (∑ j : Fin n, W i j * y i)) +
        ((∑ j : Fin n, W i j * y j) + ∑ j : Fin n, W i j) := by
      intro i
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hin, Finset.sum_add_distrib]
    ring
  have hsym : ∑ i : Fin n, ∑ j : Fin n, W i j * y j =
      ∑ i : Fin n, ∑ j : Fin n, W i j * y i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show W j i = W i j from hW.apply i j]
  rw [h1, hsplit, hsym]
  ring

/-- **Problem equivalence (`Eq. 13` ↔ `Eq. 14`)**: For a symmetric adjacency matrix `W`, `y`
minimizes `denseSubgraphSpinObj W` over `Ω_k` if and only if `x = (1 / 2)(y + 1)` maximizes
`denseSubgraphObj W` over `{x ∈ {0, 1}^n | ∑ i, x_i = k}`. -/
theorem denseSubgraph_equiv_spin {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm) (k : ℕ)
    {y : EuclideanSpace ℝ (Fin n)} :
    IsMinOn (denseSubgraphSpinObj W) (omegaSet n (some k)) y ↔
      IsMaxOn (denseSubgraphObj W) (zeroOneConstrained n k) (spinToZeroOne y) := by
  constructor
  · intro hmin x hx
    let y' := zeroOneToSpin x
    have hy'bin : y' ∈ binaryCube n := zeroOneToSpin_mem_binaryCube hx.1
    have hy'mem : y' ∈ omegaSet n (some k) := by
      refine (spinToZeroOne_mem_zeroOneConstrained_iff k).mp ⟨hy'bin, ?_⟩
      simpa [y'] using hx
    have hle := hmin hy'mem
    rw [Set.mem_ofPred_eq] at hle ⊢
    rw [denseSubgraphSpinObj_eq_neg_four_mul hW y,
      denseSubgraphSpinObj_eq_neg_four_mul hW y'] at hle
    have hx' : spinToZeroOne y' = x := spinToZeroOne_zeroOneToSpin x
    rw [hx'] at hle
    linarith
  · intro hmax y' hy'
    have hy'x : spinToZeroOne y' ∈ zeroOneConstrained n k :=
      ((spinToZeroOne_mem_zeroOneConstrained_iff k).mpr hy').2
    have hle := hmax hy'x
    rw [Set.mem_ofPred_eq] at hle ⊢
    rw [denseSubgraphSpinObj_eq_neg_four_mul hW y,
      denseSubgraphSpinObj_eq_neg_four_mul hW y']
    linarith

/-- Express `denseSubgraphSpinObj W` explicitly as `quadObj (-W) (-2 W 1) (-1ᵀ W 1)`. -/
theorem denseSubgraphSpinObj_eq_quadObj (W : Matrix (Fin n) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    denseSubgraphSpinObj W y =
      quadObj (-W) (WithLp.toLp 2 (fun i ↦ -2 * ∑ j : Fin n, W i j))
        (-(∑ i : Fin n, ∑ j : Fin n, W i j)) y := by
  rw [denseSubgraphSpinObj, quadObj_def, PiLp.inner_apply]
  have h1 : ∑ i : Fin n, ∑ j : Fin n, (-W) i j * y i * y j =
      -(∑ i : Fin n, ∑ j : Fin n, W i j * y i * y j) := by
    simp [Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib]
  have h2 : ∑ i : Fin n, ⟪(WithLp.toLp 2 (fun i ↦ -2 * ∑ j : Fin n, W i j)) i, y i⟫ =
      -2 * ∑ i : Fin n, ∑ j : Fin n, W i j * y i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change y i * (-2 * ∑ j : Fin n, W i j) = -2 * ∑ j : Fin n, W i j * y i
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1, h2]
  ring

/-- Convergence of Algorithm 1 on the dense subgraph discovery spin objective
`denseSubgraphSpinObj W` for any `k ≤ n` (`y₀ ∈ Ω_k`), via Corollary 1 (with `L₀ = 2 * ‖W‖_F`
when `W` is symmetric). -/
theorem denseSubgraph_dpcd_converges {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm)
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) {y₀ : EuclideanSpace ℝ (Fin n)}
    (hy₀ : y₀ ∈ omegaSet n (some k)) :
    let c : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ -2 * ∑ j : Fin n, W i j)
    let L₀ := 2 * frobeniusNorm W
    ∃ T : ℕ, (T : ℝ) ≤ (entrywiseL1Norm (-W) + vecL1Norm c) / ε ∧
      ∀ j, T ≤ j →
        dpcdIter (denseSubgraphSpinObj W) (some k) (L₀ + ε) (L₀ + ε) 1 1 y₀ j =
          dpcdIter (denseSubgraphSpinObj W) (some k) (L₀ + ε) (L₀ + ε) 1 1 y₀ T := by
  intro c L₀
  have hfun : denseSubgraphSpinObj W = quadObj (-W) c (-(∑ i : Fin n, ∑ j : Fin n, W i j)) := by
    ext y
    exact denseSubgraphSpinObj_eq_quadObj W y
  have hL_eq : frobeniusNorm (-W + (-W)ᵀ) = L₀ := by
    have hsym : (-W + (-W)ᵀ) = (-2 : ℝ) • W := by
      ext i j
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.transpose_apply, Matrix.smul_apply,
        smul_eq_mul, hW.apply i j]
      ring
    have hsq : frobeniusNormSq ((-2 : ℝ) • W) = 4 * frobeniusNormSq W := by
      simp only [frobeniusNormSq_def, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    dsimp [L₀]
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    change Real.sqrt (frobeniusNormSq (-W + (-W)ᵀ)) = 2 * Real.sqrt (frobeniusNormSq W)
    rw [hsym, hsq, Real.sqrt_mul (by norm_num), h4]
  rw [hfun, ← hL_eq]
  exact dpcdIter_quadObj_converges_frobenius (some k) (-W) c
    (-(∑ i : Fin n, ∑ j : Fin n, W i j)) hε hy₀

end DenseSubgraph

/-! ### Supervised binary hashing (Section 4.2, Eqs. 15–19) -/

section BinaryHashing

variable {n r c d : ℕ}

/-- Supervised discrete hashing objective (**Eqs. 15–16**):
`f(B, W) = (1 / 2) ‖Y - B W‖_F^2 + (δ / 2) ‖W‖_F^2`. -/
@[expose] def hashingLoss (δ : ℝ) (Y : Matrix (Fin n) (Fin c) ℝ) (B : Matrix (Fin n) (Fin r) ℝ)
    (W : Matrix (Fin r) (Fin c) ℝ) : ℝ :=
  (1 / 2 : ℝ) * frobeniusNormSq (Y - B * W) + (δ / 2 : ℝ) * frobeniusNormSq W

/-- Explicit gradient matrix with respect to `B` (**Eq. 17**): `∇_B f(B, W) = (B W - Y) Wᵀ`. -/
@[expose] def hashingGradB (Y : Matrix (Fin n) (Fin c) ℝ) (B : Matrix (Fin n) (Fin r) ℝ)
    (W : Matrix (Fin r) (Fin c) ℝ) : Matrix (Fin n) (Fin r) ℝ :=
  (B * W - Y) * Wᵀ

/-- Embed an `n × r` real matrix into `EuclideanSpace ℝ (Fin n × Fin r)`. -/
@[expose] def matToEucl (M : Matrix (Fin n) (Fin r) ℝ) : EuclideanSpace ℝ (Fin n × Fin r) :=
  WithLp.toLp 2 (fun p : Fin n × Fin r ↦ M p.1 p.2)

/-- Extract an `n × r` real matrix from `EuclideanSpace ℝ (Fin n × Fin r)`. -/
@[expose] def euclToMat (v : EuclideanSpace ℝ (Fin n × Fin r)) : Matrix (Fin n) (Fin r) ℝ :=
  Matrix.of fun i j ↦ v (i, j)

@[simp]
theorem euclToMat_matToEucl (M : Matrix (Fin n) (Fin r) ℝ) : euclToMat (matToEucl M) = M := by
  ext i j
  rfl

@[simp]
theorem matToEucl_euclToMat (v : EuclideanSpace ℝ (Fin n × Fin r)) :
    matToEucl (euclToMat v) = v := by
  ext ⟨i, j⟩
  rfl

private lemma hasFDerivAt_matCoord (p : Fin n × Fin r)
    (v : EuclideanSpace ℝ (Fin n × Fin r)) :
    HasFDerivAt (fun u : EuclideanSpace ℝ (Fin n × Fin r) ↦ u p)
      (EuclideanSpace.proj (𝕜 := ℝ) p) v :=
  (EuclideanSpace.proj (𝕜 := ℝ) p).hasFDerivAt

/-- **Eq. (17)**: With `W` and `Y` fixed, the Euclidean gradient of `B ↦ hashingLoss δ Y B W`
on `EuclideanSpace ℝ (Fin n × Fin r)` is `(B W - Y) Wᵀ`. -/
theorem hashingLoss_grad_B_formula (δ : ℝ) (Y : Matrix (Fin n) (Fin c) ℝ)
    (W : Matrix (Fin r) (Fin c) ℝ) (B : Matrix (Fin n) (Fin r) ℝ) :
    HasGradientAt (fun v : EuclideanSpace ℝ (Fin n × Fin r) ↦ hashingLoss δ Y (euclToMat v) W)
      (matToEucl (hashingGradB Y B W)) (matToEucl B) := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let B₀ := matToEucl B
  have hres : ∀ (i : Fin n) (l : Fin c),
      HasFDerivAt (fun v : EuclideanSpace ℝ (Fin n × Fin r) ↦
        (Y - euclToMat v * W) i l)
        (-∑ j : Fin r, (W j l) • (EuclideanSpace.proj (𝕜 := ℝ) (i, j))) B₀ := by
    intro i l
    have hprod : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin n × Fin r) ↦
        ∑ j : Fin r, euclToMat v i j * W j l)
        (∑ j : Fin r, (W j l) • (EuclideanSpace.proj (𝕜 := ℝ) (i, j))) B₀ := by
      have hterm : ∀ j : Fin r, HasFDerivAt
          (fun v : EuclideanSpace ℝ (Fin n × Fin r) ↦ euclToMat v i j * W j l)
          ((W j l) • (EuclideanSpace.proj (𝕜 := ℝ) (i, j))) B₀ := by
        intro j
        have hc := (hasFDerivAt_matCoord (i, j) B₀).mul_const (W j l)
        convert hc using 1
        ext u
        simp only [euclToMat, Matrix.of_apply, mul_comm]
      have hsum := HasFDerivAt.sum fun j (_ : j ∈ (Finset.univ : Finset (Fin r))) ↦ hterm j
      convert hsum using 1
      ext u
      simp
    have hneg := hprod.const_sub (Y i l)
    convert hneg using 1
    ext u
    simp [Matrix.sub_apply, Matrix.mul_apply, euclToMat]
  have hsqTerm : ∀ (i : Fin n) (l : Fin c),
      HasFDerivAt (fun v : EuclideanSpace ℝ (Fin n × Fin r) ↦
        (1 / 2 : ℝ) * ((Y - euclToMat v * W) i l) ^ 2)
        (((B * W - Y) i l) • ∑ j : Fin r, (W j l) • (EuclideanSpace.proj (𝕜 := ℝ) (i, j))) B₀ := by
    intro i l
    have hsq := (((hres i l).pow 2).const_mul (1 / 2 : ℝ))
    convert hsq using 1
    ext u
    simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    have hval : (Y - euclToMat B₀ * W) i l = Y i l - (B * W) i l := by
      simp [B₀, Matrix.sub_apply]
    rw [hval]
    have hsub_neg : (B * W - Y) i l = -(Y i l - (B * W) i l) := by
      simp [Matrix.sub_apply]
    rw [hsub_neg]
    simp only [neg_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
    ring
  have hrow : ∀ i : Fin n,
      HasFDerivAt (fun v : EuclideanSpace ℝ (Fin n × Fin r) ↦
        ∑ l : Fin c, (1 / 2 : ℝ) * ((Y - euclToMat v * W) i l) ^ 2)
        (∑ l : Fin c, ((B * W - Y) i l) •
          ∑ j : Fin r, (W j l) • (EuclideanSpace.proj (𝕜 := ℝ) (i, j))) B₀ := by
    intro i
    have hsum := HasFDerivAt.sum fun l (_ : l ∈ (Finset.univ : Finset (Fin c))) ↦ hsqTerm i l
    convert hsum using 1
    ext u
    simp
  have htot := (HasFDerivAt.sum fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) ↦ hrow i).add_const
    ((δ / 2 : ℝ) * frobeniusNormSq W)
  have hfun : (fun v : EuclideanSpace ℝ (Fin n × Fin r) ↦
      (∑ i : Fin n, fun u ↦ ∑ l : Fin c, (1 / 2 : ℝ) * ((Y - euclToMat u * W) i l) ^ 2) v +
        (δ / 2 : ℝ) * frobeniusNormSq W) =
      (fun v : EuclideanSpace ℝ (Fin n × Fin r) ↦ hashingLoss δ Y (euclToMat v) W) := by
    ext v
    simp [hashingLoss, frobeniusNormSq_def, Finset.mul_sum]
  rw [hfun] at htot
  have hdual : (∑ i : Fin n, ∑ l : Fin c, ((B * W - Y) i l) •
        ∑ j : Fin r, (W j l) • (EuclideanSpace.proj (𝕜 := ℝ) (i, j))) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n × Fin r))
        (matToEucl (hashingGradB Y B W)) := by
    ext u
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
      InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]
    have hinner : ∑ p : Fin n × Fin r, ⟪matToEucl (hashingGradB Y B W) p, u p⟫ =
        ∑ i : Fin n, ∑ j : Fin r, (hashingGradB Y B W) i j * u (i, j) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      change u (i, j) * (hashingGradB Y B W) i j = (hashingGradB Y B W) i j * u (i, j)
      exact mul_comm _ _
    rw [hinner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [hashingGradB, Matrix.mul_apply, Matrix.transpose_apply]
    calc ∑ l : Fin c, (B * W - Y) i l * ∑ j : Fin r, W j l * u (i, j)
        = ∑ l : Fin c, ∑ j : Fin r, (B * W - Y) i l * (W j l * u (i, j)) := by
          refine Finset.sum_congr rfl fun l _ ↦ Finset.mul_sum _ _ _
      _ = ∑ j : Fin r, ∑ l : Fin c, (B * W - Y) i l * (W j l * u (i, j)) := Finset.sum_comm
      _ = ∑ j : Fin r, (∑ l : Fin c, (B * W - Y) i l * W j l) * u (i, j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ ↦ by ring
  rwa [hdual] at htot

/-- The regularized Gram matrix `Bᵀ B + δ I_r` from Eq. (18). -/
@[expose] def hashingRidgeMatrix (δ : ℝ) (B : Matrix (Fin n) (Fin r) ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  Bᵀ * B + δ • (1 : Matrix (Fin r) (Fin r) ℝ)

/-- For any `δ > 0`, `Bᵀ B + δ I_r` is positive definite (`PosDef`) and hence invertible. -/
theorem hashingRidgeMatrix_posDef {δ : ℝ} (hδ : 0 < δ) (B : Matrix (Fin n) (Fin r) ℝ) :
    (hashingRidgeMatrix δ B).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]
    ext i j
    simp only [hashingRidgeMatrix, Matrix.transpose_apply, Matrix.add_apply, Matrix.mul_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, eq_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  · have hquad : dotProduct x (hashingRidgeMatrix δ B *ᵥ x) =
        ∑ k : Fin n, (∑ j : Fin r, B k j * x j) ^ 2 + δ * ∑ j : Fin r, x j ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, hashingRidgeMatrix, Matrix.add_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
      have hterm : ∀ i : Fin r, x i * ∑ j : Fin r,
          ((∑ k : Fin n, B k i * B k j) + δ * (if i = j then 1 else 0)) * x j =
          (∑ k : Fin n, (B k i * x i) * ∑ j : Fin r, B k j * x j) + δ * x i ^ 2 := by
        intro i
        have hdiag : ∑ j : Fin r, (δ * (if i = j then 1 else 0)) * x j = δ * x i := by
          have hitem : ∀ j : Fin r, (δ * (if i = j then 1 else 0)) * x j =
              if i = j then δ * x j else 0 := by
            intro j
            split_ifs <;> ring
          simp_rw [hitem]
          simp
        calc x i * ∑ j : Fin r, ((∑ k : Fin n, B k i * B k j) + δ * (if i = j then 1 else 0)) * x j
            = x i * (∑ j : Fin r, (∑ k : Fin n, B k i * B k j) * x j +
                ∑ j : Fin r, (δ * (if i = j then 1 else 0)) * x j) := by
              congr 1
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ = x i * ∑ j : Fin r, (∑ k : Fin n, B k i * B k j) * x j + δ * x i ^ 2 := by
              rw [hdiag]; ring
          _ = (∑ k : Fin n, (B k i * x i) * ∑ j : Fin r, B k j * x j) + δ * x i ^ 2 := by
              congr 1
              rw [Finset.mul_sum]
              calc ∑ j : Fin r, x i * ((∑ k : Fin n, B k i * B k j) * x j)
                  = ∑ j : Fin r, ∑ k : Fin n, B k i * x i * (B k j * x j) := by
                    refine Finset.sum_congr rfl fun j _ ↦ ?_
                    rw [Finset.sum_mul, Finset.mul_sum]
                    refine Finset.sum_congr rfl fun k _ ↦ by ring
                _ = ∑ k : Fin n, ∑ j : Fin r, B k i * x i * (B k j * x j) := Finset.sum_comm
                _ = ∑ k : Fin n, (B k i * x i) * ∑ j : Fin r, B k j * x j := by
                    refine Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
      calc ∑ i : Fin r, x i * ∑ j : Fin r,
            ((∑ k : Fin n, B k i * B k j) + δ * (if i = j then 1 else 0)) * x j
          = ∑ i : Fin r, ((∑ k : Fin n, (B k i * x i) * ∑ j : Fin r, B k j * x j) +
              δ * x i ^ 2) := Finset.sum_congr rfl fun i _ ↦ hterm i
        _ = (∑ i : Fin r, ∑ k : Fin n, (B k i * x i) * ∑ j : Fin r, B k j * x j) +
              δ * ∑ i : Fin r, x i ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
        _ = ∑ k : Fin n, (∑ j : Fin r, B k j * x j) ^ 2 + δ * ∑ j : Fin r, x j ^ 2 := by
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [← Finset.sum_mul, sq]
    have hx_ne : ∃ i : Fin r, x i ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hx
      ext i
      exact hall i
    obtain ⟨i₀, hi₀⟩ := hx_ne
    have hsum1 : 0 ≤ ∑ k : Fin n, (∑ j : Fin r, B k j * x j) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsum2 : 0 < ∑ j : Fin r, x j ^ 2 :=
      Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
    have hstar : star x = x := rfl
    rw [hstar, hquad]
    linarith [mul_pos hδ hsum2]

/-- For `δ > 0`, `hashingRidgeMatrix δ B` has unit determinant (is nonsingular). -/
theorem isUnit_det_hashingRidgeMatrix {δ : ℝ} (hδ : 0 < δ) (B : Matrix (Fin n) (Fin r) ℝ) :
    IsUnit (hashingRidgeMatrix δ B).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (hashingRidgeMatrix_posDef hδ B).isUnit

/-- Closed-form ridge update (**Eq. 18**):
`W* = (Bᵀ B + δ I_r)^{-1} Bᵀ Y`. -/
@[expose] def hashingOptimalW (δ : ℝ) (Y : Matrix (Fin n) (Fin c) ℝ)
    (B : Matrix (Fin n) (Fin r) ℝ) : Matrix (Fin r) (Fin c) ℝ :=
  (hashingRidgeMatrix δ B)⁻¹ * Bᵀ * Y

private theorem frobeniusNormSq_sub_eq {p q : ℕ} (P Q : Matrix (Fin p) (Fin q) ℝ) :
    frobeniusNormSq (P - Q) =
      frobeniusNormSq P - 2 * ∑ i : Fin p, ∑ j : Fin q, P i j * Q i j + frobeniusNormSq Q := by
  simp only [frobeniusNormSq_def, Matrix.sub_apply]
  have hsq : ∀ i j, (P i j - Q i j) ^ 2 = P i j ^ 2 - 2 * (P i j * Q i j) + Q i j ^ 2 := by
    intro i j; ring
  simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]

private theorem frobeniusNormSq_add_eq {p q : ℕ} (P Q : Matrix (Fin p) (Fin q) ℝ) :
    frobeniusNormSq (P + Q) =
      frobeniusNormSq P + 2 * ∑ i : Fin p, ∑ j : Fin q, P i j * Q i j + frobeniusNormSq Q := by
  simp only [frobeniusNormSq_def, Matrix.add_apply]
  have hsq : ∀ i j, (P i j + Q i j) ^ 2 = P i j ^ 2 + 2 * (P i j * Q i j) + Q i j ^ 2 := by
    intro i j; ring
  simp_rw [hsq, Finset.sum_add_distrib, Finset.mul_sum]

/-- Algebraic identity: completing the square for `hashingLoss δ Y B W` around any solution `Wstar`
of `(Bᵀ B + δ I_r) W* = Bᵀ Y`. -/
private theorem frobeniusNormSq_mul_add_ridge {δ : ℝ} {M : Matrix (Fin r) (Fin r) ℝ}
    (B : Matrix (Fin n) (Fin r) ℝ) (Y : Matrix (Fin n) (Fin c) ℝ)
    (W Wstar : Matrix (Fin r) (Fin c) ℝ)
    (hM : M = hashingRidgeMatrix δ B) (hWstar : M * Wstar = Bᵀ * Y) :
    hashingLoss δ Y B W - hashingLoss δ Y B Wstar =
      (1 / 2 : ℝ) * frobeniusNormSq (B * (W - Wstar)) +
        (δ / 2 : ℝ) * frobeniusNormSq (W - Wstar) := by
  let Δ := W - Wstar
  have hW : W = Wstar + Δ := by simp [Δ]
  have hcross1 : ∑ i : Fin n, ∑ l : Fin c, (Y - B * Wstar) i l * (B * Δ) i l =
      ∑ j : Fin r, ∑ l : Fin c, Δ j l * (Bᵀ * (Y - B * Wstar)) j l := by
    calc ∑ i : Fin n, ∑ l : Fin c, (Y - B * Wstar) i l * (B * Δ) i l
        = ∑ l : Fin c, ∑ i : Fin n, (Y - B * Wstar) i l * ∑ j : Fin r, B i j * Δ j l := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Matrix.mul_apply]
      _ = ∑ l : Fin c, ∑ j : Fin r, Δ j l * ∑ i : Fin n, B i j * (Y - B * Wstar) i l := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          calc ∑ i : Fin n, (Y - B * Wstar) i l * ∑ j : Fin r, B i j * Δ j l
              = ∑ i : Fin n, ∑ j : Fin r, (Y - B * Wstar) i l * (B i j * Δ j l) := by
                refine Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
            _ = ∑ j : Fin r, ∑ i : Fin n, (Y - B * Wstar) i l * (B i j * Δ j l) := Finset.sum_comm
            _ = ∑ j : Fin r, Δ j l * ∑ i : Fin n, B i j * (Y - B * Wstar) i l := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ j : Fin r, ∑ l : Fin c, Δ j l * (Bᵀ * (Y - B * Wstar)) j l := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
          simp only [Matrix.mul_apply, Matrix.transpose_apply]
  have hnormal : Bᵀ * (Y - B * Wstar) - δ • Wstar = 0 := by
    have hmul : (Bᵀ * B + δ • (1 : Matrix (Fin r) (Fin r) ℝ)) * Wstar = Bᵀ * Y := by
      simpa [hashingRidgeMatrix, hM] using hWstar
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc] at hmul
    rw [Matrix.mul_sub]
    ext j l
    have hj := congrArg (fun N : Matrix (Fin r) (Fin c) ℝ ↦ N j l) hmul
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.zero_apply] at hj ⊢
    linarith
  have hzero_cross : (∑ i : Fin n, ∑ l : Fin c, (Y - B * Wstar) i l * (B * Δ) i l) -
      δ * ∑ j : Fin r, ∑ l : Fin c, Wstar j l * Δ j l = 0 := by
    have h2 : δ * ∑ j : Fin r, ∑ l : Fin c, Wstar j l * Δ j l =
        ∑ j : Fin r, ∑ l : Fin c, Δ j l * (δ • Wstar) j l := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ by simp [smul_eq_mul]; ring
    rw [hcross1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    have h0 := congrArg (fun N : Matrix (Fin r) (Fin c) ℝ ↦ N j l) hnormal
    simp only [Matrix.sub_apply, Matrix.zero_apply] at h0
    calc Δ j l * (Bᵀ * (Y - B * Wstar)) j l - Δ j l * (δ • Wstar) j l
        = Δ j l * ((Bᵀ * (Y - B * Wstar)) j l - (δ • Wstar) j l) := by ring
      _ = 0 := by rw [h0, mul_zero]
  rw [hashingLoss, hashingLoss]
  have hYBW : Y - B * W = (Y - B * Wstar) - B * Δ := by
    rw [hW, Matrix.mul_add, sub_sub]
  rw [hYBW, frobeniusNormSq_sub_eq (Y - B * Wstar) (B * Δ)]
  have hW_expand : W = Wstar + Δ := hW
  conv_lhs =>
    lhs; rhs; rhs; rw [hW_expand, frobeniusNormSq_add_eq Wstar Δ]
  linarith

/-- **Eq. (18)**: When `δ > 0`, `W* = (Bᵀ B + δ I_r)^{-1} Bᵀ Y` is the unique global minimizer
of `W ↦ hashingLoss δ Y B W` over `ℝ^{r × c}`. -/
theorem hashingOptimalW_minimizes {δ : ℝ} (hδ : 0 < δ) (Y : Matrix (Fin n) (Fin c) ℝ)
    (B : Matrix (Fin n) (Fin r) ℝ) :
    (∀ W : Matrix (Fin r) (Fin c) ℝ,
      hashingLoss δ Y B (hashingOptimalW δ Y B) ≤ hashingLoss δ Y B W) ∧
      (∀ W : Matrix (Fin r) (Fin c) ℝ,
        hashingLoss δ Y B W ≤ hashingLoss δ Y B (hashingOptimalW δ Y B) →
          W = hashingOptimalW δ Y B) := by
  let Wstar := hashingOptimalW δ Y B
  have hunit := isUnit_det_hashingRidgeMatrix hδ B
  have hnormal : hashingRidgeMatrix δ B * Wstar = Bᵀ * Y := by
    calc hashingRidgeMatrix δ B * Wstar
        = (hashingRidgeMatrix δ B * (hashingRidgeMatrix δ B)⁻¹) * (Bᵀ * Y) := by
          simp only [Wstar, hashingOptimalW, Matrix.mul_assoc]
      _ = Bᵀ * Y := by
          rw [Matrix.mul_nonsing_inv _ hunit, Matrix.one_mul]
  have hdiff : ∀ W : Matrix (Fin r) (Fin c) ℝ,
      hashingLoss δ Y B W - hashingLoss δ Y B Wstar =
        (1 / 2 : ℝ) * frobeniusNormSq (B * (W - Wstar)) +
          (δ / 2 : ℝ) * frobeniusNormSq (W - Wstar) :=
    fun W ↦ frobeniusNormSq_mul_add_ridge B Y W Wstar rfl hnormal
  constructor
  · intro W
    have hnonneg : 0 ≤ (1 / 2 : ℝ) * frobeniusNormSq (B * (W - Wstar)) +
        (δ / 2 : ℝ) * frobeniusNormSq (W - Wstar) :=
      add_nonneg (mul_nonneg (by norm_num) (frobeniusNormSq_nonneg _))
        (mul_nonneg (by linarith) (frobeniusNormSq_nonneg _))
    linarith [hdiff W]
  · intro W hle
    have hnonpos : (1 / 2 : ℝ) * frobeniusNormSq (B * (W - Wstar)) +
        (δ / 2 : ℝ) * frobeniusNormSq (W - Wstar) ≤ 0 := by linarith [hdiff W]
    have h1 : 0 ≤ (1 / 2 : ℝ) * frobeniusNormSq (B * (W - Wstar)) :=
      mul_nonneg (by norm_num) (frobeniusNormSq_nonneg _)
    have h2 : 0 ≤ (δ / 2 : ℝ) * frobeniusNormSq (W - Wstar) :=
      mul_nonneg (by linarith) (frobeniusNormSq_nonneg _)
    have hzero : (δ / 2 : ℝ) * frobeniusNormSq (W - Wstar) = 0 := by linarith
    have hfsq : frobeniusNormSq (W - Wstar) = 0 :=
      (mul_eq_zero.mp hzero).resolve_left (by linarith)
    ext i j
    have hij : (W - Wstar) i j ^ 2 = 0 := by
      have hle_sum : (W - Wstar) i j ^ 2 ≤ frobeniusNormSq (W - Wstar) := by
        refine (Finset.single_le_sum (f := fun b : Fin c ↦ (W - Wstar) i b ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans ?_
        exact Finset.single_le_sum (f := fun a : Fin r ↦ ∑ b : Fin c, (W - Wstar) a b ^ 2)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      nlinarith [sq_nonneg ((W - Wstar) i j)]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hij)

/-- Linear regression objective (**Eq. 19**): `‖X P - B‖_F^2`. -/
@[expose] def linearHashLoss (X : Matrix (Fin n) (Fin d) ℝ) (B : Matrix (Fin n) (Fin r) ℝ)
    (P : Matrix (Fin d) (Fin r) ℝ) : ℝ :=
  frobeniusNormSq (X * P - B)

/-- Closed-form linear hash projection (**Eq. 19**): `P* = (Xᵀ X)^{-1} Xᵀ B`. -/
@[expose] def linearHashOptimalP (X : Matrix (Fin n) (Fin d) ℝ) (B : Matrix (Fin n) (Fin r) ℝ) :
    Matrix (Fin d) (Fin r) ℝ :=
  (Xᵀ * X)⁻¹ * Xᵀ * B

/-- **Eq. (19)**: Whenever `Xᵀ X` is nonsingular (`IsUnit (Xᵀ * X).det`),
`P* = (Xᵀ X)^{-1} Xᵀ B` uniquely minimizes `P ↦ ‖X P - B‖_F^2` over `ℝ^{d × r}`. -/
theorem linearHashOptimalP_minimizes (X : Matrix (Fin n) (Fin d) ℝ) (B : Matrix (Fin n) (Fin r) ℝ)
    (hunit : IsUnit (Xᵀ * X).det) :
    (∀ P : Matrix (Fin d) (Fin r) ℝ,
      linearHashLoss X B (linearHashOptimalP X B) ≤ linearHashLoss X B P) ∧
      (∀ P : Matrix (Fin d) (Fin r) ℝ,
        linearHashLoss X B P ≤ linearHashLoss X B (linearHashOptimalP X B) →
          P = linearHashOptimalP X B) := by
  let Pstar := linearHashOptimalP X B
  have hnormal : Xᵀ * (X * Pstar - B) = 0 := by
    have hmul : (Xᵀ * X) * Pstar = Xᵀ * B := by
      calc (Xᵀ * X) * Pstar
          = ((Xᵀ * X) * (Xᵀ * X)⁻¹) * (Xᵀ * B) := by
            simp only [Pstar, linearHashOptimalP, Matrix.mul_assoc]
        _ = Xᵀ * B := by
            rw [Matrix.mul_nonsing_inv _ hunit, Matrix.one_mul]
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, hmul, sub_self]
  have hdiff : ∀ P : Matrix (Fin d) (Fin r) ℝ,
      linearHashLoss X B P - linearHashLoss X B Pstar =
        frobeniusNormSq (X * (P - Pstar)) := by
    intro P
    let Δ := P - Pstar
    have hXP : X * P - B = (X * Pstar - B) + X * Δ := by
      have hP : P = Pstar + Δ := by dsimp [Δ]; abel
      rw [hP, Matrix.mul_add]
      ext i j
      simp [Matrix.add_apply, Matrix.sub_apply]
      ring
    have hnorm := frobeniusNormSq_add_eq (X * Pstar - B) (X * Δ)
    have hcross : ∑ i : Fin n, ∑ j : Fin r, (X * Pstar - B) i j * (X * Δ) i j = 0 := by
      calc ∑ i : Fin n, ∑ j : Fin r, (X * Pstar - B) i j * (X * Δ) i j
          = ∑ i : Fin n, ∑ j : Fin r, (X * Pstar - B) i j * ∑ k : Fin d, X i k * Δ k j := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            congr 1
        _ = ∑ j : Fin r, ∑ i : Fin n, (X * Pstar - B) i j * ∑ k : Fin d, X i k * Δ k j :=
            Finset.sum_comm
        _ = ∑ j : Fin r, ∑ k : Fin d, Δ k j * ∑ i : Fin n, X i k * (X * Pstar - B) i j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            calc ∑ i : Fin n, (X * Pstar - B) i j * ∑ k : Fin d, X i k * Δ k j
                = ∑ i : Fin n, ∑ k : Fin d, (X * Pstar - B) i j * (X i k * Δ k j) := by
                  refine Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
              _ = ∑ k : Fin d, ∑ i : Fin n, (X * Pstar - B) i j * (X i k * Δ k j) :=
                  Finset.sum_comm
              _ = ∑ k : Fin d, Δ k j * ∑ i : Fin n, X i k * (X * Pstar - B) i j := by
                  refine Finset.sum_congr rfl fun k _ ↦ ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = ∑ k : Fin d, ∑ j : Fin r, Δ k j * (Xᵀ * (X * Pstar - B)) k j := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [Matrix.mul_apply, Matrix.transpose_apply]
        _ = 0 := by
            refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
            have hk := congrArg (fun N : Matrix (Fin d) (Fin r) ℝ ↦ N k j) hnormal
            change (Xᵀ * (X * Pstar - B)) k j = (0 : Matrix (Fin d) (Fin r) ℝ) k j at hk
            rw [hk, Matrix.zero_apply, mul_zero]
    rw [linearHashLoss, linearHashLoss, hXP, hnorm, hcross]
    ring
  constructor
  · intro P
    linarith [frobeniusNormSq_nonneg (X * (P - Pstar)), hdiff P]
  · intro P hle
    have hXΔ_sq : frobeniusNormSq (X * (P - Pstar)) = 0 := by
      linarith [frobeniusNormSq_nonneg (X * (P - Pstar)), hdiff P]
    have hXΔ : X * (P - Pstar) = 0 := by
      ext i j
      have hij : (X * (P - Pstar)) i j ^ 2 ≤ frobeniusNormSq (X * (P - Pstar)) := by
        refine (Finset.single_le_sum (f := fun b : Fin r ↦ (X * (P - Pstar)) i b ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans ?_
        exact Finset.single_le_sum
          (f := fun a : Fin n ↦ ∑ b : Fin r, (X * (P - Pstar)) a b ^ 2)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      have h0 : (X * (P - Pstar)) i j ^ 2 = 0 := by
        nlinarith [sq_nonneg ((X * (P - Pstar)) i j)]
      exact sq_eq_zero_iff.mp h0
    have hmul : (Xᵀ * X) * (P - Pstar) = 0 := by
      rw [Matrix.mul_assoc, hXΔ, Matrix.mul_zero]
    have hinv := congrArg (fun M ↦ (Xᵀ * X)⁻¹ * M) hmul
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mul,
      Matrix.mul_zero] at hinv
    exact sub_eq_zero.mp hinv

end BinaryHashing

end Papers.arxiv_1909_07079

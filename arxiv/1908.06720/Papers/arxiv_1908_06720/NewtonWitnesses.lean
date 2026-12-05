module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iordanis Kerenidis, Anupam Prakash, Dániel
   Szilágyi, "Quantum algorithms for Second-Order Cone Programming and Support Vector Machines",
   arXiv:1908.06720, https://arxiv.org/abs/1908.06720, DOI:
   https://doi.org/10.22331/q-2021-04-08-427. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1908_06720.NewtonIteration

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexamples and Non-Vacuity Witnesses for the Per-Iteration QIPM Analysis

Compiling counterexamples documenting parameter-range and inequality discrepancies in Lemmas 4–5
and Theorem 4 of
Kerenidis, Prakash, and Szilágyi (`arXiv:1908.06720`, `main.tex:485-683`), together with an
unconditional non-degenerate joint-hypothesis witness for `theorem4_per_iteration_correctness`.

## Main results

* `counterexample_lemma4_arbitrary_alpha`: refutes Lemma 4 (`main.tex:597`) for arbitrary
  `0 < α ≤ χ` even with zero tomography error.
* `counterexample_lemma5_equality`: refutes the literal equality `=` in Lemma 5 (`main.tex:667`).
* `counterexample_theorem4_alpha_le_chi`: refutes the literal upper bound `α ≤ χ` in Theorem 4
  (`main.tex:495`) under valid tomography noise.
* `witness_theorem4_nonvacuous`: unconditional non-degenerate joint-hypothesis witness
  (`r = 2`, block dimensions `3` and `2`, full-row-rank `A`, off-central-path `(x, y, s)`,
  nonzero tomography errors) for `theorem4_per_iteration_correctness`.
-/

public section

namespace Papers.arxiv_1908_06720

open scoped RealInnerProductSpace

private theorem norm_sq_jordanUnit (m : ℕ) : ‖jordanUnit m‖ ^ 2 = 1 := by
  rw [norm_sq_eq_head_sq_add_tail_sq]; simp

private theorem blockInv_unit {r : ℕ} (k : Fin r → ℕ) :
    blockInv (blockUnit k) = blockUnit k := by
  apply blockSpace_ext; intro i
  rw [block_blockInv, block_blockUnit,
    jordanInv_eq_closed_form (by simp [lorentzForm_eq_head_sq_sub_tail_sq])]
  apply lorentzSpace_ext_head_tail <;> simp [lorentzForm_eq_head_sq_sub_tail_sq]

private abbrev unit1DK : Fin 1 → ℕ := fun _ ↦ 0

private noncomputable def unit1DSOCP : SOCP unit1DK 0 := ⟨0, 0, blockUnit unit1DK⟩

private theorem unit1D_setup :
    let x : BlockSpace unit1DK := blockUnit unit1DK
    let y : EuclideanSpace ℝ (Fin 0) := 0
    let s : BlockSpace unit1DK := blockUnit unit1DK
    let dx : BlockSpace unit1DK := (-1 / 100 : ℝ) • blockUnit unit1DK
    let dy : EuclideanSpace ℝ (Fin 0) := 0
    let ds : BlockSpace unit1DK := 0
    dualityGap x s = 1 ∧
    unit1DSOCP.IsStrictlyFeasible x y s ∧
    centralPathDist x s (dualityGap x s) ≤ qipmEta * dualityGap x s ∧
    unit1DSOCP.IsNewtonSolution x y s (qipmSigma 1) (dualityGap x s) dx dy ds ∧
    scaledDx x dx = (-1 / 100 : ℝ) • blockUnit unit1DK ∧
    scaledS x s 1 = blockUnit unit1DK ∧
    scaledDs x ds 1 = 0 := by
  intro x y s dx dy ds
  have hgap : dualityGap x s = 1 := by
    rw [dualityGap_eq, inner_blockSpace_eq_sum]
    simp [x, s, norm_sq_jordanUnit]
  have hfeas : unit1DSOCP.IsStrictlyFeasible x y s := by
    refine ⟨⟨⟨?_, mem_productLorentzCone_of_mem_interior (blockUnit_mem_interior unit1DK)⟩,
      ⟨?_, mem_productLorentzCone_of_mem_interior (blockUnit_mem_interior unit1DK)⟩⟩,
      blockUnit_mem_interior unit1DK, blockUnit_mem_interior unit1DK⟩
    · ext i; exact Fin.elim0 i
    · simp [unit1DSOCP, s, y]
  have hd : centralPathDist x s (dualityGap x s) ≤ qipmEta * dualityGap x s := by
    rw [hgap, centralPathDist_eq, qipmEta_eq]
    simp [x, s, blockSqrtQuadRep_unit, blockFrobNorm_eq_sqrt_two_mul_norm]
  have hsol : unit1DSOCP.IsNewtonSolution x y s (qipmSigma 1) (dualityGap x s) dx dy ds := by
    refine ⟨?_, ?_, ?_⟩
    · ext i; exact Fin.elim0 i
    · simp [unit1DSOCP, s, y, dy, ds]
    · rw [hgap, blockArw_toEuclideanLin, blockArw_toEuclideanLin, qipmSigma_eq, qipmChi_eq]
      simp only [x, s, dx, ds, blockMul_unit_left, Nat.cast_one, Real.sqrt_one, div_one, mul_one,
        add_zero]
      rw [sub_smul, one_smul, sub_sub_cancel_left, ← neg_smul]
      congr 1; norm_num
  have hdx' : scaledDx x dx = (-1 / 100 : ℝ) • blockUnit unit1DK := by
    rw [scaledDx_eq]; simp [x, dx, blockInv_unit, blockSqrtQuadRep_unit]
  have hs' : scaledS x s 1 = blockUnit unit1DK := by
    rw [scaledS_eq]; simp [x, s, blockSqrtQuadRep_unit]
  have hds' : scaledDs x ds 1 = 0 := by rw [scaledDs_eq]; simp [ds]
  exact ⟨hgap, hfeas, hd, hsol, hdx', hs', hds'⟩

/-- Counterexample to Lemma 4 (`main.tex:597`) for arbitrary `0 < α ≤ χ`: even on the exact
central path (`r = 1`, `x = s = e`, zero tomography error `ξ = 0`), setting `α = 0.001` gives
`d(x'_next, s'_next, 1 - α / √r) = 0.009 √2 > 0.00999 = η (1 - α / √r)`. -/
theorem counterexample_lemma4_arbitrary_alpha :
    ∃ (k : Fin 1 → ℕ) (P : SOCP k 0) (x : BlockSpace k) (y : EuclideanSpace ℝ (Fin 0))
      (s dx : BlockSpace k) (dy : EuclideanSpace ℝ (Fin 0)) (ds : BlockSpace k) (α : ℝ),
      P.IsStrictlyFeasible x y s ∧
      centralPathDist x s (dualityGap x s) ≤ qipmEta * dualityGap x s ∧
      P.IsNewtonSolution x y s (qipmSigma 1) (dualityGap x s) dx dy ds ∧
      0 < α ∧ α ≤ qipmChi ∧
      ¬ (centralPathDist (blockUnit k + scaledDx x dx)
          (scaledS x s (dualityGap x s) + scaledDs x ds (dualityGap x s))
          (1 - α / Real.sqrt (1 : ℝ)) <
        qipmEta * (1 - α / Real.sqrt (1 : ℝ))) := by
  rcases unit1D_setup with ⟨hgap, hfeas, hd, hsol, hdx', hs', hds'⟩
  refine ⟨unit1DK, unit1DSOCP, blockUnit unit1DK, 0, blockUnit unit1DK,
    (-1 / 100 : ℝ) • blockUnit unit1DK, 0, 0, 1 / 1000, hfeas, hd, hsol, by norm_num,
    by rw [qipmChi_eq]; norm_num, ?_⟩
  rw [hgap, hdx', hs', hds', add_zero]
  have hx' : blockUnit unit1DK + (-1 / 100 : ℝ) • blockUnit unit1DK =
      (99 / 100 : ℝ) • blockUnit unit1DK := by
    conv_lhs => arg 1; rw [← one_smul ℝ (blockUnit unit1DK)]
    rw [← add_smul]; norm_num
  rw [hx']
  have hT : Matrix.toEuclideanLin (blockSqrtQuadRep ((99 / 100 : ℝ) • blockUnit unit1DK))
      (blockUnit unit1DK) = (99 / 100 : ℝ) • blockUnit unit1DK := by
    have hmem : (99 / 100 : ℝ) • blockUnit unit1DK ∈ productLorentzConeInterior unit1DK := by
      intro i
      rw [block_smul, block_blockUnit, mem_lorentzConeInterior_iff, head_smul, tail_smul,
        head_jordanUnit, tail_jordanUnit, smul_zero, norm_zero]
      norm_num
    exact (proposition3_quadRep_properties hmem).1.2
  rw [centralPathDist_eq, hT, Real.sqrt_one, div_one, ← sub_smul, blockFrobNorm_smul,
    blockFrobNorm_unit, qipmEta_eq]
  simp only [Nat.cast_one, mul_one]
  have hsq2_ge : (141 / 100 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have habs : |(99 / 100 : ℝ) - (1 - 1 / 1000)| = 9 / 1000 := by norm_num
  rw [habs]
  linarith

/-- Counterexample to the literal equality `=` in Lemma 5 (`main.tex:667`): on the exact central
path (`r = 1`, `x = s = e`, zero error), the updated scaled duality gap is `0.99 ≠ 0.995`. -/
theorem counterexample_lemma5_equality :
    ∃ (k : Fin 1 → ℕ) (P : SOCP k 0) (x : BlockSpace k) (y : EuclideanSpace ℝ (Fin 0))
      (s dx : BlockSpace k) (dy : EuclideanSpace ℝ (Fin 0)) (ds : BlockSpace k),
      P.IsStrictlyFeasible x y s ∧
      centralPathDist x s (dualityGap x s) ≤ qipmEta * dualityGap x s ∧
      P.IsNewtonSolution x y s (qipmSigma 1) (dualityGap x s) dx dy ds ∧
      dualityGap (blockUnit k + scaledDx x dx)
        (scaledS x s (dualityGap x s) + scaledDs x ds (dualityGap x s)) ≠
        1 - (5 / 1000 : ℝ) / Real.sqrt (1 : ℝ) := by
  rcases unit1D_setup with ⟨hgap, hfeas, hd, hsol, hdx', hs', hds'⟩
  refine ⟨unit1DK, unit1DSOCP, blockUnit unit1DK, 0, blockUnit unit1DK,
    (-1 / 100 : ℝ) • blockUnit unit1DK, 0, 0, hfeas, hd, hsol, ?_⟩
  have hx' : blockUnit unit1DK + (-1 / 100 : ℝ) • blockUnit unit1DK =
      (99 / 100 : ℝ) • blockUnit unit1DK := by
    conv_lhs => arg 1; rw [← one_smul ℝ (blockUnit unit1DK)]
    rw [← add_smul]; norm_num
  rw [hgap, hdx', hs', hds', add_zero, hx', dualityGap_eq, real_inner_smul_left,
    inner_blockSpace_eq_sum]
  simp [norm_sq_jordanUnit]
  norm_num

/-- Counterexample to the literal upper bound `α ≤ χ = 0.01` in Theorem 4 (`main.tex:495`):
valid tomography noise within Theorem 4's budgets can slightly reduce the duality gap below
`σ μ = (1 - χ / √r) μ`, yielding `α > 0.01`. -/
theorem counterexample_theorem4_alpha_le_chi :
    ∃ (k : Fin 1 → ℕ) (P : SOCP k 0) (x : BlockSpace k) (y : EuclideanSpace ℝ (Fin 0))
      (s dx : BlockSpace k) (dy : EuclideanSpace ℝ (Fin 0)) (ds dxHat dsHat : BlockSpace k),
      P.IsStrictlyFeasible x y s ∧
      centralPathDist x s (dualityGap x s) ≤ qipmEta * dualityGap x s ∧
      P.IsNewtonSolution x y s (qipmSigma 1) (dualityGap x s) dx dy ds ∧
      blockFrobNorm (dx - dxHat) ≤ qipmXi / matOpNorm (blockSqrtQuadRep (blockInv x)) ∧
      blockFrobNorm (ds - dsHat) ≤ qipmXi / (2 * matOpNorm (blockSqrtQuadRep (blockInv s))) ∧
      dualityGap (x + dxHat) (s + dsHat) <
        (1 - qipmChi / Real.sqrt (1 : ℝ)) * dualityGap x s := by
  rcases unit1D_setup with ⟨hgap, hfeas, hd, hsol, _, _, _⟩
  let x : BlockSpace unit1DK := blockUnit unit1DK
  let s : BlockSpace unit1DK := blockUnit unit1DK
  let dx : BlockSpace unit1DK := (-1 / 100 : ℝ) • blockUnit unit1DK
  let ds : BlockSpace unit1DK := 0
  let dxHat : BlockSpace unit1DK := (-107 / 10000 : ℝ) • blockUnit unit1DK
  let dsHat : BlockSpace unit1DK := (-3 / 10000 : ℝ) • blockUnit unit1DK
  have hTnorm : matOpNorm (blockSqrtQuadRep (blockInv (blockUnit unit1DK))) = 1 := by
    rw [matOpNorm_blockSqrtQuadRep (blockInv_mem_interior (blockUnit_mem_interior unit1DK)),
      blockInv_unit, blockSpecNorm_unit (by norm_num)]
  have hsq2_le : Real.sqrt 2 ≤ 1415 / 1000 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  refine ⟨unit1DK, unit1DSOCP, x, 0, s, dx, 0, ds, dxHat, dsHat, hfeas, hd, hsol, ?_, ?_, ?_⟩
  · change blockFrobNorm (dx - dxHat) ≤
      qipmXi / matOpNorm (blockSqrtQuadRep (blockInv (blockUnit unit1DK)))
    rw [hTnorm, div_one, qipmXi_eq]
    have hdiff : dx - dxHat = (7 / 10000 : ℝ) • blockUnit unit1DK := by
      dsimp only [dx, dxHat]; rw [← sub_smul]; norm_num
    rw [hdiff, blockFrobNorm_smul, blockFrobNorm_unit]
    simp only [Nat.cast_one, mul_one, abs_of_pos (by norm_num : (0 : ℝ) < 7 / 10000)]
    linarith
  · change blockFrobNorm (ds - dsHat) ≤
      qipmXi / (2 * matOpNorm (blockSqrtQuadRep (blockInv (blockUnit unit1DK))))
    rw [hTnorm, mul_one, qipmXi_eq]
    have hdiff : ds - dsHat = (3 / 10000 : ℝ) • blockUnit unit1DK := by
      dsimp only [ds, dsHat]; rw [zero_sub, ← neg_smul]; norm_num
    rw [hdiff, blockFrobNorm_smul, blockFrobNorm_unit]
    simp only [Nat.cast_one, mul_one, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 10000)]
    linarith
  · rw [hgap, mul_one, Real.sqrt_one, div_one]
    have hx' : x + dxHat = (9893 / 10000 : ℝ) • blockUnit unit1DK := by
      dsimp only [x, dxHat]
      conv_lhs => arg 1; rw [← one_smul ℝ (blockUnit unit1DK)]
      rw [← add_smul]; norm_num
    have hs' : s + dsHat = (9997 / 10000 : ℝ) • blockUnit unit1DK := by
      dsimp only [s, dsHat]
      conv_lhs => arg 1; rw [← one_smul ℝ (blockUnit unit1DK)]
      rw [← add_smul]; norm_num
    rw [hx', hs', dualityGap_eq, qipmChi_eq, real_inner_smul_left, real_inner_smul_right,
      inner_blockSpace_eq_sum]
    simp [norm_sq_jordanUnit]
    norm_num

private abbrev witnessK : Fin 2 → ℕ := Fin.cases 2 (fun _ ↦ 1)

/-- Unconditional non-degenerate joint-hypothesis witness for `theorem4_per_iteration_correctness`:
rank `r = 2`, block dimensions `n₁ = 3, n₂ = 2`, `m = 1` full-row-rank constraint matrix `A`,
strictly feasible off-central-path iterate `(x, y, s)` (`d(x, s, μ) > 0`, `y ≠ 0`), and nonzero
tomography errors `Δx̄ ≠ Δx`, `Δs̄ ≠ Δs` satisfying all hypotheses of Theorem 4. -/
theorem witness_theorem4_nonvacuous :
    ∃ (k : Fin 2 → ℕ) (P : SOCP k 1) (x : BlockSpace k) (y : EuclideanSpace ℝ (Fin 1))
      (s dx : BlockSpace k) (dy : EuclideanSpace ℝ (Fin 1)) (ds dxHat dsHat : BlockSpace k),
      k 0 = 2 ∧ k 1 = 1 ∧
      P.IsStrictlyFeasible x y s ∧
      Function.Injective (Matrix.toEuclideanLin P.A.transpose) ∧
      0 < centralPathDist x s (dualityGap x s) ∧
      centralPathDist x s (dualityGap x s) ≤ qipmEta * dualityGap x s ∧
      P.IsNewtonSolution x y s (qipmSigma 2) (dualityGap x s) dx dy ds ∧
      dxHat ≠ dx ∧ dsHat ≠ ds ∧
      blockFrobNorm (dx - dxHat) ≤ qipmXi / matOpNorm (blockSqrtQuadRep (blockInv x)) ∧
      blockFrobNorm (ds - dsHat) ≤ qipmXi / (2 * matOpNorm (blockSqrtQuadRep (blockInv s))) := by
  let A : Matrix (Fin 1) (BlockIdx witnessK) ℝ :=
    Matrix.of fun _ p ↦ (blockUnit witnessK).ofLp p
  let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 2)
  let x : BlockSpace witnessK := blockUnit witnessK
  let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1 / 2)
  let s : BlockSpace witnessK :=
    ofBlocks (Fin.cases (ofHeadTail 1 (WithLp.toLp 2 ![1 / 200, 0])) (fun _ ↦ jordanUnit 1))
  let c : BlockSpace witnessK := Matrix.toEuclideanLin A.transpose y + s
  let P : SOCP witnessK 1 := ⟨A, b, c⟩
  have hbu_sq : ⟪blockUnit witnessK, blockUnit witnessK⟫ = 2 := by
    rw [inner_blockSpace_eq_sum, Fin.sum_univ_two]
    simp only [block_blockUnit, real_inner_self_eq_norm_sq, norm_sq_jordanUnit]
    norm_num
  have hA_inj : Function.Injective (Matrix.toEuclideanLin P.A.transpose) := by
    intro y₁ y₂ h
    ext j
    have hj : j = 0 := Fin.eq_zero j
    subst hj
    have hmul : ∀ y : EuclideanSpace ℝ (Fin 1),
        Matrix.toEuclideanLin P.A.transpose y = y.ofLp 0 • blockUnit witnessK := fun y ↦ by
      ext p
      change (A.transpose.mulVec y.ofLp) p = y.ofLp 0 * (blockUnit witnessK).ofLp p
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.transpose_apply, A,
        Matrix.of_apply]
      ring
    rw [hmul y₁, hmul y₂] at h
    have hinner := congrArg (fun v : BlockSpace witnessK ↦ ⟪blockUnit witnessK, v⟫) h
    simp only [real_inner_smul_right, hbu_sq] at hinner
    linarith
  have hAx : Matrix.toEuclideanLin P.A x = P.b := by
    ext j
    have hj : j = 0 := Fin.eq_zero j
    subst hj
    have hrow : (Matrix.toEuclideanLin P.A x).ofLp 0 =
        ⟪blockUnit witnessK, blockUnit witnessK⟫ := by
      change (A.mulVec (blockUnit witnessK).ofLp) 0 = _
      rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.mulVec, dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp [A]
    rw [hrow, hbu_sq]
  have hs0 : @Eq (LorentzSpace 2) (block s 0) (ofHeadTail 1 (WithLp.toLp 2 ![1 / 200, 0])) :=
    (block_ofBlocks _ 0).trans rfl
  have hs1 : @Eq (LorentzSpace 1) (block s (Fin.succ 0)) (jordanUnit 1) :=
    (block_ofBlocks _ (Fin.succ 0)).trans rfl
  have hts0 : ‖tail (ofHeadTail (k := 2) 1 (WithLp.toLp 2 ![1 / 200, 0]))‖ = 1 / 200 := by
    have hsq : ‖tail (ofHeadTail (k := 2) 1 (WithLp.toLp 2 ![1 / 200, 0]))‖ ^ 2 =
        (1 / 200 : ℝ) ^ 2 := by
      rw [tail_ofHeadTail, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  have hs_int : s ∈ productLorentzConeInterior witnessK := by
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · change @Membership.mem (LorentzSpace 2) _ _ (lorentzConeInterior 2) (block s 0)
      rw [hs0, mem_lorentzConeInterior_iff, hts0, head_ofHeadTail]; norm_num
    · have hj : j = 0 := Fin.eq_zero j
      subst hj
      change @Membership.mem (LorentzSpace 1) _ _ (lorentzConeInterior 1) (block s (Fin.succ 0))
      rw [hs1]
      exact jordanUnit_mem_interior 1
  have hfeas : P.IsStrictlyFeasible x y s :=
    ⟨⟨⟨hAx, mem_productLorentzCone_of_mem_interior (blockUnit_mem_interior witnessK)⟩,
      ⟨rfl, mem_productLorentzCone_of_mem_interior hs_int⟩⟩,
      blockUnit_mem_interior witnessK, hs_int⟩
  have hgap : dualityGap x s = 1 := by
    rw [dualityGap_eq, inner_blockSpace_eq_sum, Fin.sum_univ_succ, Fin.sum_univ_one]
    have h0 : ⟪block x 0, block s 0⟫ = 1 := by
      have hx0 : @Eq (LorentzSpace 2) (block x 0) (jordanUnit 2) := block_blockUnit witnessK 0
      change @inner ℝ (LorentzSpace 2) _ (block x 0) (block s 0) = 1
      rw [hx0, hs0, inner_eq_head_add_tail, head_jordanUnit, tail_jordanUnit, head_ofHeadTail,
        inner_zero_left, add_zero, one_mul]
    have h1 : ⟪block x (Fin.succ 0), block s (Fin.succ 0)⟫ = 1 := by
      have hx1 : @Eq (LorentzSpace 1) (block x (Fin.succ 0)) (jordanUnit 1) :=
        block_blockUnit witnessK (Fin.succ 0)
      change @inner ℝ (LorentzSpace 1) _ (block x (Fin.succ 0)) (block s (Fin.succ 0)) = 1
      rw [hx1, hs1, inner_eq_head_add_tail, head_jordanUnit, tail_jordanUnit, inner_zero_left,
        add_zero, one_mul]
    rw [h0, h1]; norm_num
  have hdist_eq : centralPathDist x s 1 = Real.sqrt 2 / 200 := by
    rw [centralPathDist_eq, blockSqrtQuadRep_unit, toEuclideanLin_one, one_smul,
      blockFrobNorm_eq_sqrt_two_mul_norm]
    have hnorm : ‖s - blockUnit witnessK‖ = 1 / 200 := by
      have hsq : ‖s - blockUnit witnessK‖ ^ 2 = (1 / 200 : ℝ) ^ 2 := by
        rw [norm_sq_blockSpace_eq_sum, Fin.sum_univ_succ, Fin.sum_univ_one]
        have h0 : ‖block (s - blockUnit witnessK) 0‖ ^ 2 = (1 / 200 : ℝ) ^ 2 := by
          rw [block_sub, block_blockUnit]
          change @Norm.norm (LorentzSpace 2) _ (HSub.hSub (α := LorentzSpace 2) (block s 0)
            (jordanUnit 2)) ^ 2 = (1 / 200 : ℝ) ^ 2
          rw [hs0, norm_sq_eq_head_sq_add_tail_sq, head_sub, tail_sub, head_ofHeadTail,
            head_jordanUnit, tail_ofHeadTail, tail_jordanUnit, sub_self, sub_zero,
            EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          norm_num
        have h1 : ‖block (s - blockUnit witnessK) (Fin.succ 0)‖ ^ 2 = 0 := by
          rw [block_sub, block_blockUnit]
          change @Norm.norm (LorentzSpace 1) _ (HSub.hSub (α := LorentzSpace 1)
            (block s (Fin.succ 0)) (jordanUnit 1)) ^ 2 = 0
          rw [hs1, sub_self, norm_zero, zero_pow two_ne_zero]
        rw [h0, h1, add_zero]
      exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
    rw [hnorm]; ring
  have hd_pos : 0 < centralPathDist x s (dualityGap x s) := by
    rw [hgap, hdist_eq]; exact div_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)
  have hsq2_le : Real.sqrt 2 ≤ 1415 / 1000 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hd_le : centralPathDist x s (dualityGap x s) ≤ qipmEta * dualityGap x s := by
    rw [hgap, hdist_eq, mul_one, qipmEta_eq]; linarith
  rcases (newton_system_exists_unique P (blockUnit_mem_interior witnessK)
    (by rw [qipmEta_eq]; norm_num) (by rw [qipmEta_eq]; norm_num) (by rw [hgap]; norm_num) hd_le
    hA_inj (qipmSigma 2) (dualityGap x s)).exists with ⟨⟨dx, dy, ds⟩, hsol⟩
  let errX : BlockSpace witnessK := (1 / 2000 : ℝ) • blockEmbed 0 (jordanUnit (witnessK 0))
  let errS : BlockSpace witnessK := (1 / 5000 : ℝ) • blockEmbed 1 (jordanUnit (witnessK 1))
  let dxHat : BlockSpace witnessK := dx + errX
  let dsHat : BlockSpace witnessK := ds + errS
  have herrX_ne : errX ≠ 0 := by
    intro h0
    have h := congrArg (fun v : BlockSpace witnessK ↦ head (block v 0)) h0
    rw [block_zero, head_zero, show errX = (1 / 2000 : ℝ) • blockEmbed 0 (jordanUnit (witnessK 0))
      from rfl, block_smul, block_blockEmbed_self, head_smul, head_jordanUnit] at h
    norm_num at h
  have herrS_ne : errS ≠ 0 := by
    intro h0
    have h := congrArg (fun v : BlockSpace witnessK ↦ head (block v 1)) h0
    rw [block_zero, head_zero, show errS = (1 / 5000 : ℝ) • blockEmbed 1 (jordanUnit (witnessK 1))
      from rfl, block_smul, block_blockEmbed_self, head_smul, head_jordanUnit] at h
    norm_num at h
  have hTxinv : matOpNorm (blockSqrtQuadRep (blockInv x)) = 1 := by
    rw [matOpNorm_blockSqrtQuadRep (blockInv_mem_interior (blockUnit_mem_interior witnessK)),
      blockSpecNorm_blockInv (by norm_num) (blockUnit_mem_interior witnessK),
      blockMinEig_unit (by norm_num), inv_one]
  have hTsinv : matOpNorm (blockSqrtQuadRep (blockInv s)) ≤ 200 / 199 := by
    rw [matOpNorm_blockSqrtQuadRep (blockInv_mem_interior hs_int),
      blockSpecNorm_blockInv (by norm_num) hs_int]
    have hmin : (199 / 200 : ℝ) ≤ blockMinEig (by norm_num) s := by
      rw [le_blockMinEig_iff]
      intro i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · change (199 / 200 : ℝ) ≤ @jordanEig2 2 (block s 0)
        rw [hs0, jordanEig2_eq_head_sub_norm_tail, hts0, head_ofHeadTail]; norm_num
      · have hj : j = 0 := Fin.eq_zero j
        subst hj
        change (199 / 200 : ℝ) ≤ @jordanEig2 1 (block s (Fin.succ 0))
        rw [hs1, jordanEig2_eq_head_sub_norm_tail, head_jordanUnit, tail_jordanUnit, norm_zero]
        norm_num
    calc (blockMinEig (by norm_num) s)⁻¹ ≤ (199 / 200 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hmin
      _ = 200 / 199 := by norm_num
  have hTsinv_pos : 0 < matOpNorm (blockSqrtQuadRep (blockInv s)) := by
    rw [matOpNorm_blockSqrtQuadRep (blockInv_mem_interior hs_int),
      blockSpecNorm_blockInv (by norm_num) hs_int]
    exact inv_pos.mpr
      ((mem_productLorentzConeInterior_iff_blockMinEig_pos (by norm_num) s).mp hs_int)
  refine ⟨witnessK, P, x, y, s, dx, dy, ds, dxHat, dsHat, rfl, rfl, hfeas, hA_inj, hd_pos, hd_le,
    hsol,
    fun h ↦ herrX_ne (by have h' := sub_eq_zero.mpr h; rwa [add_sub_cancel_left] at h'),
    fun h ↦ herrS_ne (by have h' := sub_eq_zero.mpr h; rwa [add_sub_cancel_left] at h'),
    ?_, ?_⟩
  · rw [hTxinv, div_one]
    have hsub : dx - dxHat = -errX := by dsimp only [dxHat]; abel
    rw [hsub, blockFrobNorm_neg, blockFrobNorm_eq_sqrt_two_mul_norm]
    have hne : ‖errX‖ = 1 / 2000 := by
      dsimp only [errX]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), norm_blockEmbed]
      have h1 : ‖jordanUnit (witnessK 0)‖ = 1 :=
        (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using norm_sq_jordanUnit (witnessK 0))
      rw [h1, mul_one]
    rw [hne, qipmXi_eq]; linarith
  · have hsub : ds - dsHat = -errS := by dsimp only [dsHat]; abel
    rw [hsub, blockFrobNorm_neg, blockFrobNorm_eq_sqrt_two_mul_norm]
    have hne : ‖errS‖ = 1 / 5000 := by
      dsimp only [errS]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), norm_blockEmbed]
      have h1 : ‖jordanUnit (witnessK 1)‖ = 1 :=
        (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using norm_sq_jordanUnit (witnessK 1))
      rw [h1, mul_one]
    rw [hne]
    calc Real.sqrt 2 * (1 / 5000)
        ≤ (1415 / 1000) * (1 / 5000) := by linarith
      _ ≤ qipmXi / (2 * (200 / 199)) := by rw [qipmXi_eq]; norm_num
      _ ≤ qipmXi / (2 * matOpNorm (blockSqrtQuadRep (blockInv s))) :=
          div_le_div_of_nonneg_left (by rw [qipmXi_eq]; norm_num)
            (mul_pos two_pos hTsinv_pos) (mul_le_mul_of_nonneg_left hTsinv (by norm_num))

end Papers.arxiv_1908_06720

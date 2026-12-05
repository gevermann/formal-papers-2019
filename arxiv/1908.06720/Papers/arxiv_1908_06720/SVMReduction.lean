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

public import Papers.arxiv_1908_06720.BlockAlgebra

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Reduction of Soft-Margin and Least-Squares SVMs to SOCP (Section 5.1)

Formalization of the soft-margin (`ℓ₁`-)SVM (`prob:SVM`, `main.tex:741-747`), least-squares
(`ℓ₂`-)SVM (`prob:LS-SVM`, `main.tex:751-756`), Lorentz-cone epigraph identity (`main.tex:762`),
compiling counterexamples documenting the three discrepancies in eq. (8) (`prob:SVM SOCP primal`,
`main.tex:764-788`), and exact repaired SOCP reductions for both `ℓ₁`-SVM (rank `2 m + 3 = O(m)`)
and LS-SVM (constant rank `4 = O(1)`).

## Main definitions

* `SoftMarginSVM`, `SoftMarginSVM.IsFeasible`, `SoftMarginSVM.objective`.
* `LeastSquaresSVM`, `LeastSquaresSVM.IsFeasible`, `LeastSquaresSVM.objective`.
* `svmToSOCP`: exact rank-`(2 m + 3)` SOCP reduction of `SoftMarginSVM`.
* `lssvmToSOCP`: exact constant-rank-`4` SOCP reduction of `LeastSquaresSVM`.

## Main results

* `mem_lorentzCone_epigraph_iff`: `(t + 1; t; w) ∈ ℒ^{n+2} ↔ ‖w‖² ≤ 2 t + 1` (`main.tex:762`).
* `counterexample_svm_nonneg_bias`, `counterexample_svm_equality_infeasible`,
  `counterexample_svm_objective_factor_two`: compiling witnesses for the three discrepancies in
  `main.tex:764-788`.
* `svmToSOCP_equiv`: exact feasible-set and optimal-value equivalence between `SoftMarginSVM` and
  `svmToSOCP`.
* `lssvmToSOCP_equiv`: exact feasible-set and optimal-value equivalence between `LeastSquaresSVM`
  and `lssvmToSOCP`.
-/

public section

namespace Papers.arxiv_1908_06720

open scoped RealInnerProductSpace

/-- Soft-margin (`ℓ₁`-)SVM problem (`prob:SVM`, `main.tex:741-747`) with `m` training examples in
`ℝ^n`, labels `y i ∈ {-1, 1}`, and regularization parameter `C > 0`. -/
@[ext]
structure SoftMarginSVM (n m : ℕ) where
  /-- Training examples `x^{(i)} ∈ ℝ^n`. -/
  X : Fin m → EuclideanSpace ℝ (Fin n)
  /-- Binary labels `y^{(i)} ∈ {-1, 1}`. -/
  y : Fin m → ℝ
  /-- Regularization parameter `C > 0`. -/
  C : ℝ
  /-- Labels lie in `{-1, 1}`. -/
  hy : ∀ i, y i = 1 ∨ y i = -1
  /-- Positivity of `C`. -/
  hC : 0 < C

/-- Feasibility for `SoftMarginSVM`: `y^{(i)} (⟨w, x^{(i)}⟩ + b) ≥ 1 - ξ_i` and `ξ_i ≥ 0`. -/
@[expose] def SoftMarginSVM.IsFeasible {n m : ℕ} (S : SoftMarginSVM n m)
    (w : EuclideanSpace ℝ (Fin n)) (b : ℝ) (ξ : Fin m → ℝ) : Prop :=
  (∀ i, 1 - ξ i ≤ S.y i * (⟪w, S.X i⟫ + b)) ∧ (∀ i, 0 ≤ ξ i)

/-- Objective of `SoftMarginSVM`: `‖w‖² + C ∑ᵢ ξᵢ`. -/
@[expose] noncomputable def SoftMarginSVM.objective {n m : ℕ} (S : SoftMarginSVM n m)
    (w : EuclideanSpace ℝ (Fin n)) (ξ : Fin m → ℝ) : ℝ :=
  ‖w‖ ^ 2 + S.C * ∑ i : Fin m, ξ i

/-- Least-squares (`ℓ₂`-)SVM problem (`prob:LS-SVM`, `main.tex:751-756`). -/
@[ext]
structure LeastSquaresSVM (n m : ℕ) where
  /-- Training examples `x^{(i)} ∈ ℝ^n`. -/
  X : Fin m → EuclideanSpace ℝ (Fin n)
  /-- Binary labels `y^{(i)} ∈ {-1, 1}`. -/
  y : Fin m → ℝ
  /-- Regularization parameter `C > 0`. -/
  C : ℝ
  /-- Labels lie in `{-1, 1}`. -/
  hy : ∀ i, y i = 1 ∨ y i = -1
  /-- Positivity of `C`. -/
  hC : 0 < C

/-- Feasibility for `LeastSquaresSVM`: `y^{(i)} (⟨w, x^{(i)}⟩ + b) = 1 - ξ_i`. -/
@[expose] def LeastSquaresSVM.IsFeasible {n m : ℕ} (S : LeastSquaresSVM n m)
    (w : EuclideanSpace ℝ (Fin n)) (b : ℝ) (ξ : Fin m → ℝ) : Prop :=
  ∀ i, S.y i * (⟪w, S.X i⟫ + b) = 1 - ξ i

/-- Objective of `LeastSquaresSVM`: `‖w‖² + C ∑ᵢ ξᵢ²`. -/
@[expose] noncomputable def LeastSquaresSVM.objective {n m : ℕ} (S : LeastSquaresSVM n m)
    (w : EuclideanSpace ℝ (Fin n)) (ξ : Fin m → ℝ) : ℝ :=
  ‖w‖ ^ 2 + S.C * ∑ i : Fin m, ξ i ^ 2

/-! ### Lorentz-Cone Epigraph Equivalence (`main.tex:762`) -/

/-- Exact second-order cone epigraph equivalence (`main.tex:762`):
`(t + 1; t; w) ∈ ℒ^{n+2} ↔ ‖w‖² ≤ 2 t + 1`. -/
theorem mem_lorentzCone_epigraph_iff {n : ℕ} (t : ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    ofHeadTail (t + 1) (ofHeadTail t w) ∈ lorentzCone (n + 1) ↔ ‖w‖ ^ 2 ≤ 2 * t + 1 := by
  rw [mem_lorentzCone_iff, head_ofHeadTail, tail_ofHeadTail]
  constructor
  · intro h
    have hsq : ‖ofHeadTail t w‖ ^ 2 ≤ (t + 1) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [norm_ofHeadTail_sq] at hsq
    linarith
  · intro h
    have ht1 : 0 ≤ t + 1 := by linarith [sq_nonneg ‖w‖]
    have hsq : ‖ofHeadTail t w‖ ^ 2 ≤ (t + 1) ^ 2 := by
      rw [norm_ofHeadTail_sq]; linarith
    have habs := sq_le_sq.mp hsq
    rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg ht1] at habs

/-! ### Compiling Counterexamples for Discrepancies in Eq. (8) (`main.tex:764-788`) -/

/-- Counterexample 1 (`main.tex:764`): restricting the bias to `b ≥ 0` loses optimality for
`SoftMarginSVM` (negating `(w, b) ↦ (-w, -b)` flips the sign of `y^{(i)}(⟨w, x^{(i)}⟩ + b)`). -/
theorem counterexample_svm_nonneg_bias :
    ∃ (S : SoftMarginSVM 1 2) (w₀ : EuclideanSpace ℝ (Fin 1)) (b₀ : ℝ) (ξ₀ : Fin 2 → ℝ),
      S.IsFeasible w₀ b₀ ξ₀ ∧
      ∀ (w : EuclideanSpace ℝ (Fin 1)) (b : ℝ) (ξ : Fin 2 → ℝ),
        S.IsFeasible w b ξ → 0 ≤ b → S.objective w₀ ξ₀ < S.objective w ξ := by
  let S : SoftMarginSVM 1 2 :=
    { X := ![WithLp.toLp 2 ![1], WithLp.toLp 2 ![2]]
      y := ![-1, 1]
      C := 10
      hy := fun i ↦ by fin_cases i <;> simp
      hC := by norm_num }
  let w₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2]
  refine ⟨S, w₀, -3, 0, ?_, ?_⟩
  · refine ⟨fun i ↦ ?_, fun _ ↦ le_rfl⟩
    fin_cases i <;>
      simp [S, w₀, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        EuclideanSpace.norm_sq_eq] <;> norm_num
  · intro w b ξ hfeas hb
    have h0 : 1 - ξ 0 ≤ -(w.ofLp 0 + b) := by
      have := hfeas.1 0
      simpa [S, EuclideanSpace.inner_eq_star_dotProduct, dotProduct] using this
    have h1 : 1 - ξ 1 ≤ 2 * w.ofLp 0 + b := by
      have := hfeas.1 1
      simpa [S, EuclideanSpace.inner_eq_star_dotProduct, dotProduct] using this
    have hξ0 : 0 ≤ ξ 0 := hfeas.2 0
    have hξ1 : 0 ≤ ξ 1 := hfeas.2 1
    have hsum : 3 / 2 ≤ ξ 0 + ξ 1 := by linarith
    have hobj0 : S.objective w₀ 0 = 4 := by
      unfold SoftMarginSVM.objective
      simp [S, w₀, EuclideanSpace.norm_sq_eq]
      norm_num
    have hobj : 15 ≤ S.objective w ξ := by
      unfold SoftMarginSVM.objective
      rw [Fin.sum_univ_two]
      have hw : 0 ≤ ‖w‖ ^ 2 := sq_nonneg ‖w‖
      change 15 ≤ ‖w‖ ^ 2 + 10 * (ξ 0 + ξ 1)
      linarith
    linarith

/-- Counterexample 2 (`main.tex:773-785`): enforcing equality `y^{(i)}(⟨w, x^{(i)}⟩ + b) + ξ_i = 1`
without nonnegative margin slacks `u_i ≥ 0` strictly increases the optimal value above the true
soft-margin SVM optimum. -/
theorem counterexample_svm_equality_infeasible :
    ∃ (S : SoftMarginSVM 1 3) (w₀ : EuclideanSpace ℝ (Fin 1)) (b₀ : ℝ) (ξ₀ : Fin 3 → ℝ),
      S.IsFeasible w₀ b₀ ξ₀ ∧
      ∀ (w : EuclideanSpace ℝ (Fin 1)) (b : ℝ) (ξ : Fin 3 → ℝ),
        (∀ i, S.y i * (⟪w, S.X i⟫ + b) + ξ i = 1) →
        (∀ i, 0 ≤ ξ i) → S.objective w₀ ξ₀ < S.objective w ξ := by
  let S : SoftMarginSVM 1 3 :=
    { X := ![WithLp.toLp 2 ![-1], WithLp.toLp 2 ![1], WithLp.toLp 2 ![3]]
      y := ![-1, 1, 1]
      C := 10
      hy := fun i ↦ by fin_cases i <;> simp
      hC := by norm_num }
  let w₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  refine ⟨S, w₀, 0, 0, ?_, ?_⟩
  · refine ⟨fun i ↦ ?_, fun _ ↦ le_rfl⟩
    fin_cases i <;>
      simp [S, w₀, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, EuclideanSpace.norm_sq_eq]
  · intro w b ξ heq hξ
    have h0 : -(-(w.ofLp 0) + b) + ξ 0 = 1 := by
      have := heq 0
      simpa [S, EuclideanSpace.inner_eq_star_dotProduct, dotProduct] using this
    have h1 : w.ofLp 0 + b + ξ 1 = 1 := by
      have := heq 1
      simpa [S, EuclideanSpace.inner_eq_star_dotProduct, dotProduct] using this
    have h2 : 3 * w.ofLp 0 + b + ξ 2 = 1 := by
      have := heq 2
      simpa [S, EuclideanSpace.inner_eq_star_dotProduct, dotProduct] using this
    have hξ0 := hξ 0
    have hξ1 := hξ 1
    have hξ2 := hξ 2
    have hsum : 1 ≤ ξ 0 + ξ 1 + ξ 2 := by linarith
    have hobj0 : S.objective w₀ 0 = 1 := by
      unfold SoftMarginSVM.objective
      simp [S, w₀, EuclideanSpace.norm_sq_eq]
    have hobj : 10 ≤ S.objective w ξ := by
      unfold SoftMarginSVM.objective
      rw [Fin.sum_univ_three]
      have hw : 0 ≤ ‖w‖ ^ 2 := sq_nonneg ‖w‖
      change 10 ≤ ‖w‖ ^ 2 + 10 * (ξ 0 + ξ 1 + ξ 2)
      linarith
    linarith

/-- Counterexample 3 (`main.tex:767-770`): the literal objective `t + C ∑ ξᵢ` (coefficient `1` on
`t` instead of `2` plus constant `+1`) evaluates to `(1 / 2) ‖w‖² + C ∑ ξᵢ - 1 / 2` and reverses
the ranking between two feasible SVM solutions. -/
theorem counterexample_svm_objective_factor_two :
    ∃ (S : SoftMarginSVM 1 1) (w₁ w₂ : EuclideanSpace ℝ (Fin 1)) (ξ₁ ξ₂ : Fin 1 → ℝ),
      let t₁ := (‖w₁‖ ^ 2 - 1) / 2
      let t₂ := (‖w₂‖ ^ 2 - 1) / 2
      S.objective w₁ ξ₁ < S.objective w₂ ξ₂ ∧
      t₂ + S.C * ∑ i, ξ₂ i < t₁ + S.C * ∑ i, ξ₁ i := by
  let S : SoftMarginSVM 1 1 :=
    { X := ![WithLp.toLp 2 ![1]]
      y := ![1]
      C := 1
      hy := fun i ↦ by fin_cases i; simp
      hC := by norm_num }
  let w₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![0]
  let w₂ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2]
  let ξ₁ : Fin 1 → ℝ := fun _ ↦ 3
  let ξ₂ : Fin 1 → ℝ := fun _ ↦ 0
  refine ⟨S, w₁, w₂, ξ₁, ξ₂, ?_, ?_⟩
  · unfold SoftMarginSVM.objective
    simp [S, w₁, w₂, ξ₁, ξ₂, EuclideanSpace.norm_sq_eq]
    norm_num
  · simp [S, w₁, w₂, ξ₁, ξ₂, EuclideanSpace.norm_sq_eq]
    norm_num

/-! ### Row-Vector Matrix Helper -/

private theorem toEuclideanLin_rowVec_apply {r m : ℕ} {k : Fin r → ℕ}
    (rows : Fin m → BlockSpace k) (z : BlockSpace k) (i : Fin m) :
    (Matrix.toEuclideanLin (Matrix.of fun row col ↦ (rows row).ofLp col) z).ofLp i =
      ⟪rows i, z⟫ := by
  change (∑ p : BlockIdx k, (rows i).ofLp p * z.ofLp p) = ⟪rows i, z⟫
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [star_trivial]
  ring

/-! ### Repaired Exact SOCP Reduction for Soft-Margin SVM (`rank = 2m + 3`) -/

/-- Block profile `k : Fin (2m + 3) → ℕ` for the exact soft-margin SVM SOCP:
block `0` has dimension `n + 2` (`t = (t₀; t₁; w) ∈ ℒ^{n+2}`), and the remaining `2m + 2` blocks
have dimension `1` (`b₊, b₋, ξ₀..ξ_{m-1}, u₀..u_{m-1} ∈ ℒ¹`). -/
abbrev svmBlockProfile (n m : ℕ) : Fin (2 * m + 3) → ℕ :=
  Fin.cases (n + 1) (fun _ ↦ 0)

private noncomputable def svmRowVecs {n m : ℕ} (S : SoftMarginSVM n m) :
    Fin (m + 1) → BlockSpace (svmBlockProfile n m) :=
  Fin.cases
    (ofBlocks (Fin.cases (ofHeadTail 1 (ofHeadTail (-1) 0)) (fun _ ↦ 0)))
    (fun i ↦ ofBlocks (Fin.cases
      (ofHeadTail 0 (ofHeadTail 0 (S.y i • S.X i)))
      (fun idx ↦ ofHeadTail
        (if idx.val = 0 then S.y i
         else if idx.val = 1 then -S.y i
         else if idx.val = 2 + i.val then 1
         else if idx.val = 2 + m + i.val then -1
         else 0) 0)))

/-- Exact rank-`(2m + 3)` SOCP reduction of a soft-margin SVM (`prob:SVM` → `prob:SOCP primal`),
repairing the three discrepancies in `main.tex:764-788`. -/
noncomputable def svmToSOCP {n m : ℕ} (S : SoftMarginSVM n m) :
    SOCP (svmBlockProfile n m) (m + 1) :=
  { A := Matrix.of fun row col ↦ (svmRowVecs S row).ofLp col
    b := WithLp.toLp 2 (fun _ ↦ 1)
    c := ofBlocks (Fin.cases
      (ofHeadTail 0 (ofHeadTail 2 0))
      (fun idx ↦ ofHeadTail (if 2 ≤ idx.val ∧ idx.val < 2 + m then S.C else 0) 0)) }

/-- Encode a soft-margin SVM feasible triple `(w, b, ξ)` into `BlockSpace (svmBlockProfile n m)`. -/
noncomputable def svmEncode {n m : ℕ} (S : SoftMarginSVM n m)
    (w : EuclideanSpace ℝ (Fin n)) (b : ℝ) (ξ : Fin m → ℝ) :
    BlockSpace (svmBlockProfile n m) :=
  ofBlocks (Fin.cases
    (ofHeadTail ((‖w‖ ^ 2 - 1) / 2 + 1) (ofHeadTail ((‖w‖ ^ 2 - 1) / 2) w))
    (fun idx ↦ ofHeadTail
      (if idx.val = 0 then max b 0
       else if idx.val = 1 then max (-b) 0
       else if hξ : 2 ≤ idx.val ∧ idx.val < 2 + m then ξ ⟨idx.val - 2, by omega⟩
       else if hu : 2 + m ≤ idx.val ∧ idx.val < 2 + 2 * m then
         let i : Fin m := ⟨idx.val - (2 + m), by omega⟩
         S.y i * (⟪w, S.X i⟫ + b) + ξ i - 1
       else 0) 0))

/-- Decode a block vector `z` of `svmToSOCP S` into `(w, b, ξ)`. -/
def svmDecode {n m : ℕ} (z : BlockSpace (svmBlockProfile n m)) :
    EuclideanSpace ℝ (Fin n) × ℝ × (Fin m → ℝ) :=
  let t0 : LorentzSpace (n + 1) := block z 0
  let bPos : ℝ := head (k := 0) (block z (Fin.succ ⟨0, by omega⟩))
  let bNeg : ℝ := head (k := 0) (block z (Fin.succ ⟨1, by omega⟩))
  let ξ : Fin m → ℝ := fun i ↦ head (k := 0) (block z (Fin.succ ⟨2 + i.val, by omega⟩))
  (tail (tail t0), bPos - bNeg, ξ)

private theorem svmToSOCP_eval {n m : ℕ} (S : SoftMarginSVM n m)
    (z : BlockSpace (svmBlockProfile n m)) :
    let t0 : LorentzSpace (n + 1) := block z 0
    let dec := svmDecode z
    ((Matrix.toEuclideanLin (svmToSOCP S).A z).ofLp 0 = head t0 - head (tail t0)) ∧
    (∀ i : Fin m,
      (Matrix.toEuclideanLin (svmToSOCP S).A z).ofLp i.succ =
        S.y i * (⟪dec.1, S.X i⟫ + dec.2.1) + dec.2.2 i -
          head (k := 0) (block z (Fin.succ ⟨2 + m + i.val, by omega⟩))) ∧
    (⟪(svmToSOCP S).c, z⟫ = 2 * head (tail t0) + S.C * ∑ i : Fin m, dec.2.2 i) := by
  intro t0 dec
  refine ⟨?_, fun i ↦ ?_, ?_⟩
  · rw [svmToSOCP, toEuclideanLin_rowVec_apply, inner_blockSpace_eq_sum, Fin.sum_univ_succ]
    have h0 : ⟪block (svmRowVecs S 0) 0, block z 0⟫ = head t0 - head (tail t0) := by
      have hb : @Eq (LorentzSpace (n + 1)) (block (svmRowVecs S 0) 0)
          (ofHeadTail 1 (ofHeadTail (-1) 0)) := (block_ofBlocks _ 0).trans rfl
      change @inner ℝ (LorentzSpace (n + 1)) _ (block (svmRowVecs S 0) 0) t0 = _
      rw [hb, inner_eq_head_add_tail, head_ofHeadTail, tail_ofHeadTail, inner_eq_head_add_tail,
        head_ofHeadTail, tail_ofHeadTail, inner_zero_left]
      ring
    have hrest : ∑ idx : Fin (2 * m + 2),
        ⟪block (svmRowVecs S 0) idx.succ, block z idx.succ⟫ = 0 := by
      refine Finset.sum_eq_zero fun idx _ ↦ ?_
      let zi : LorentzSpace 0 := block z idx.succ
      have hb : @Eq (LorentzSpace 0) (block (svmRowVecs S 0) idx.succ) 0 :=
        (block_ofBlocks _ idx.succ).trans rfl
      change @inner ℝ (LorentzSpace 0) _ (block (svmRowVecs S 0) idx.succ) zi = 0
      rw [hb, inner_zero_left]
    rw [h0, hrest, add_zero]
  · rw [svmToSOCP, toEuclideanLin_rowVec_apply, inner_blockSpace_eq_sum, Fin.sum_univ_succ]
    have h0 : ⟪block (svmRowVecs S i.succ) 0, block z 0⟫ = S.y i * ⟪dec.1, S.X i⟫ := by
      have hb : @Eq (LorentzSpace (n + 1)) (block (svmRowVecs S i.succ) 0)
          (ofHeadTail 0 (ofHeadTail 0 (S.y i • S.X i))) := (block_ofBlocks _ 0).trans rfl
      change @inner ℝ (LorentzSpace (n + 1)) _ (block (svmRowVecs S i.succ) 0) t0 = _
      rw [hb, inner_eq_head_add_tail, head_ofHeadTail, tail_ofHeadTail, zero_mul, zero_add,
        inner_eq_head_add_tail, head_ofHeadTail, tail_ofHeadTail, zero_mul, zero_add,
        real_inner_smul_left, real_inner_comm]
      rfl
    set g : Fin (2 * m + 2) → ℝ := fun idx ↦
      (if idx.val = 0 then S.y i
       else if idx.val = 1 then -S.y i
       else if idx.val = 2 + i.val then 1
       else if idx.val = 2 + m + i.val then -1
       else 0) * head (k := 0) (block z idx.succ)
    have hterm : ∀ idx : Fin (2 * m + 2),
        ⟪block (svmRowVecs S i.succ) idx.succ, block z idx.succ⟫ = g idx := by
      intro idx
      let zi : LorentzSpace 0 := block z idx.succ
      have hb : @Eq (LorentzSpace 0) (block (svmRowVecs S i.succ) idx.succ)
          (ofHeadTail
            (if idx.val = 0 then S.y i
             else if idx.val = 1 then -S.y i
             else if idx.val = 2 + i.val then 1
             else if idx.val = 2 + m + i.val then -1
             else 0) 0) := (block_ofBlocks _ idx.succ).trans rfl
      change @inner ℝ (LorentzSpace 0) _ (block (svmRowVecs S i.succ) idx.succ) zi = g idx
      rw [hb, inner_eq_head_add_tail, head_ofHeadTail, tail_ofHeadTail, inner_zero_left, add_zero]
    rw [h0, Finset.sum_congr rfl fun idx _ ↦ hterm idx]
    have hi_lt : i.val < m := i.isLt
    have hsplit : ∑ idx : Fin (2 * m + 2), g idx =
        g ⟨0, by omega⟩ + g ⟨1, by omega⟩ + g ⟨2 + i.val, by omega⟩ +
          g ⟨2 + m + i.val, by omega⟩ := by
      let S4 : Finset (Fin (2 * m + 2)) :=
        {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2 + i.val, by omega⟩, ⟨2 + m + i.val, by omega⟩}
      have hsub : ∑ idx : Fin (2 * m + 2), g idx = ∑ idx ∈ S4, g idx := by
        symm
        refine Finset.sum_subset (Finset.subset_univ S4) fun idx _ hnot ↦ ?_
        have h0' : idx.val ≠ 0 := fun h ↦ hnot (by simp [S4, Fin.ext_iff, h])
        have h1' : idx.val ≠ 1 := fun h ↦ hnot (by simp [S4, Fin.ext_iff, h])
        have h2' : idx.val ≠ 2 + i.val := fun h ↦ hnot (by simp [S4, Fin.ext_iff, h])
        have h3' : idx.val ≠ 2 + m + i.val := fun h ↦ hnot (by simp [S4, Fin.ext_iff, h])
        simp only [g, h0', h1', h2', h3', ↓reduceIte, zero_mul]
      rw [hsub]
      have hd0 : (⟨0, by omega⟩ : Fin (2 * m + 2)) ∉
          ({⟨1, by omega⟩, ⟨2 + i.val, by omega⟩, ⟨2 + m + i.val, by omega⟩} :
            Finset (Fin (2 * m + 2))) := by simp [Fin.ext_iff]; omega
      have hd1 : (⟨1, by omega⟩ : Fin (2 * m + 2)) ∉
          ({⟨2 + i.val, by omega⟩, ⟨2 + m + i.val, by omega⟩} :
            Finset (Fin (2 * m + 2))) := by simp [Fin.ext_iff]; omega
      have hd2 : (⟨2 + i.val, by omega⟩ : Fin (2 * m + 2)) ∉
          ({⟨2 + m + i.val, by omega⟩} : Finset (Fin (2 * m + 2))) := by
        simp [Fin.ext_iff]; omega
      simp only [S4, Finset.sum_insert hd0, Finset.sum_insert hd1, Finset.sum_insert hd2,
        Finset.sum_singleton]
      ring
    rw [hsplit]
    have hg0 : g ⟨0, by omega⟩ = S.y i * head (k := 0) (block z (Fin.succ ⟨0, by omega⟩)) := by
      simp only [g, ↓reduceIte]
    have hg1 : g ⟨1, by omega⟩ = -S.y i * head (k := 0) (block z (Fin.succ ⟨1, by omega⟩)) := by
      simp only [g, Nat.one_ne_zero, ↓reduceIte]
    have hg2 : g ⟨2 + i.val, by omega⟩ =
        head (k := 0) (block z (Fin.succ ⟨2 + i.val, by omega⟩)) := by
      have hne0 : 2 + i.val ≠ 0 := by omega
      have hne1 : 2 + i.val ≠ 1 := by omega
      simp only [g, hne0, hne1, ↓reduceIte, one_mul]
    have hg3 : g ⟨2 + m + i.val, by omega⟩ =
        -head (k := 0) (block z (Fin.succ ⟨2 + m + i.val, by omega⟩)) := by
      have hne0 : 2 + m + i.val ≠ 0 := by omega
      have hne1 : 2 + m + i.val ≠ 1 := by omega
      have hne2 : 2 + m + i.val ≠ 2 + i.val := by omega
      simp only [g, hne0, hne1, hne2, ↓reduceIte, neg_mul, one_mul]
    rw [hg0, hg1, hg2, hg3]
    dsimp only [dec, svmDecode]
    ring
  · rw [inner_blockSpace_eq_sum, Fin.sum_univ_succ]
    have h0 : ⟪block (svmToSOCP S).c 0, block z 0⟫ = 2 * head (tail t0) := by
      have hc0 : @Eq (LorentzSpace (n + 1)) (block (svmToSOCP S).c 0)
          (ofHeadTail 0 (ofHeadTail 2 0)) := (block_ofBlocks _ 0).trans rfl
      change @inner ℝ (LorentzSpace (n + 1)) _ (block (svmToSOCP S).c 0) t0 = 2 * head (tail t0)
      rw [hc0, inner_eq_head_add_tail, head_ofHeadTail, tail_ofHeadTail, zero_mul, zero_add,
        inner_eq_head_add_tail, head_ofHeadTail, tail_ofHeadTail, inner_zero_left, add_zero]
    rw [h0]
    congr 1
    have hsum : ∑ idx : Fin (2 * m + 2), ⟪block (svmToSOCP S).c idx.succ, block z idx.succ⟫ =
        ∑ idx : Fin (2 * m + 2),
          (if 2 ≤ idx.val ∧ idx.val < 2 + m then
            S.C * head (k := 0) (block z idx.succ) else 0) := by
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      let zi : LorentzSpace 0 := block z idx.succ
      have hci : @Eq (LorentzSpace 0) (block (svmToSOCP S).c idx.succ)
          (ofHeadTail (if 2 ≤ idx.val ∧ idx.val < 2 + m then S.C else 0) 0) :=
        (block_ofBlocks _ idx.succ).trans rfl
      change @inner ℝ (LorentzSpace 0) _ (block (svmToSOCP S).c idx.succ) zi = _
      rw [hci, inner_eq_head_add_tail, head_ofHeadTail, tail_ofHeadTail, inner_zero_left, add_zero]
      split_ifs <;> ring
    rw [hsum, Finset.mul_sum]
    symm
    have hpart : ∑ idx : Fin (2 * m + 2),
        (if 2 ≤ idx.val ∧ idx.val < 2 + m then S.C * head (k := 0) (block z idx.succ) else 0) =
        ∑ idx ∈ Finset.univ.filter (fun idx : Fin (2 * m + 2) ↦ 2 ≤ idx.val ∧ idx.val < 2 + m),
          S.C * head (k := 0) (block z idx.succ) := by
      rw [Finset.sum_filter]
    rw [hpart]
    refine Finset.sum_nbij
      (fun i : Fin m ↦ (⟨2 + i.val, by omega⟩ : Fin (2 * m + 2)))
      ?_ ?_ ?_ ?_
    · intro i _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · intro i₁ _ i₂ _ h
      ext; have := congrArg Fin.val h; dsimp at this; omega
    · intro idx hidx
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hidx
      exact ⟨⟨idx.val - 2, by omega⟩, Finset.mem_univ _, by ext; dsimp; omega⟩
    · intro i _; rfl

/-- Exact equivalence between `SoftMarginSVM` (`prob:SVM`) and the repaired rank-`(2m + 3)` SOCP
`svmToSOCP S`:
1. Every SVM-feasible `(w, b, ξ)` maps to a primal-feasible SOCP solution `z` with
   `⟨c, z⟩ + 1 = S.objective w ξ`.
2. Every primal-feasible SOCP solution `z` decodes to an SVM-feasible `(w, b, ξ)` with
   `S.objective w ξ ≤ ⟨c, z⟩ + 1`.
3. Consequently, the two problems have the exact same optimal objective value (shifted by `+1`). -/
theorem svmToSOCP_equiv {n m : ℕ} (S : SoftMarginSVM n m) :
    (∀ w b ξ, S.IsFeasible w b ξ →
      (svmToSOCP S).IsPrimalFeasible (svmEncode S w b ξ) ∧
      ⟪(svmToSOCP S).c, svmEncode S w b ξ⟫ + 1 = S.objective w ξ) ∧
    (∀ z, (svmToSOCP S).IsPrimalFeasible z →
      let dec := svmDecode z
      S.IsFeasible dec.1 dec.2.1 dec.2.2 ∧
      S.objective dec.1 dec.2.2 ≤ ⟪(svmToSOCP S).c, z⟫ + 1) ∧
    (∀ v : ℝ,
      (∀ z, (svmToSOCP S).IsPrimalFeasible z → v ≤ ⟪(svmToSOCP S).c, z⟫ + 1) ↔
      (∀ w b ξ, S.IsFeasible w b ξ → v ≤ S.objective w ξ)) := by
  have h1 : ∀ w b ξ, S.IsFeasible w b ξ →
      (svmToSOCP S).IsPrimalFeasible (svmEncode S w b ξ) ∧
      ⟪(svmToSOCP S).c, svmEncode S w b ξ⟫ + 1 = S.objective w ξ := by
    intro w b ξ hfeas
    set z := svmEncode S w b ξ
    have hz0 : @Eq (LorentzSpace (n + 1)) (block z 0)
        (ofHeadTail ((‖w‖ ^ 2 - 1) / 2 + 1) (ofHeadTail ((‖w‖ ^ 2 - 1) / 2) w)) :=
      (block_ofBlocks _ 0).trans rfl
    have hzs : ∀ idx : Fin (2 * m + 2), @Eq (LorentzSpace 0) (block z idx.succ)
        (ofHeadTail
          (if idx.val = 0 then max b 0
           else if idx.val = 1 then max (-b) 0
           else if hξ : 2 ≤ idx.val ∧ idx.val < 2 + m then ξ ⟨idx.val - 2, by omega⟩
           else if hu : 2 + m ≤ idx.val ∧ idx.val < 2 + 2 * m then
             let i : Fin m := ⟨idx.val - (2 + m), by omega⟩
             S.y i * (⟪w, S.X i⟫ + b) + ξ i - 1
           else 0) 0) := fun idx ↦ (block_ofBlocks _ idx.succ).trans rfl
    rcases svmToSOCP_eval S z with ⟨hrow0, hrowi, hcost⟩
    have hdec : svmDecode z = (w, b, ξ) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · dsimp only [svmDecode]
        rw [hz0, tail_ofHeadTail, tail_ofHeadTail]
      · dsimp only [svmDecode]
        rw [hzs ⟨0, by omega⟩, hzs ⟨1, by omega⟩, head_ofHeadTail, head_ofHeadTail]
        simp only [↓reduceIte, Nat.one_ne_zero]
        rcases le_total 0 b with hb | hb
        · rw [max_eq_left hb, max_eq_right (by linarith)]; ring
        · rw [max_eq_right hb, max_eq_left (by linarith)]; ring
      · funext i
        dsimp only [svmDecode]
        rw [hzs ⟨2 + i.val, by omega⟩, head_ofHeadTail]
        have hne0 : 2 + i.val ≠ 0 := by omega
        have hne1 : 2 + i.val ≠ 1 := by omega
        have hcond : 2 ≤ 2 + i.val ∧ 2 + i.val < 2 + m := by omega
        simp only [hne0, hne1, ↓reduceIte, dite_eq_left_of_eq_true (eq_true hcond)]
        have hidx : (⟨2 + i.val - 2, by omega⟩ : Fin m) = i := by ext; dsimp; omega
        rw [hidx]
    have hprimal : (svmToSOCP S).IsPrimalFeasible z := by
      refine ⟨?_, ?_⟩
      · ext row
        refine Fin.cases ?_ (fun i ↦ ?_) row
        · rw [hrow0]
          change @head (n + 1) (block z 0) - head (@tail (n + 1) (block z 0)) =
            (svmToSOCP S).b.ofLp 0
          rw [hz0, head_ofHeadTail, tail_ofHeadTail, head_ofHeadTail]
          simp [svmToSOCP]
        · rw [hrowi i, hdec]
          have hne0 : 2 + m + i.val ≠ 0 := by omega
          have hne1 : 2 + m + i.val ≠ 1 := by omega
          have hnotξ : ¬ (2 ≤ 2 + m + i.val ∧ 2 + m + i.val < 2 + m) := by omega
          have hcond_u : 2 + m ≤ 2 + m + i.val ∧ 2 + m + i.val < 2 + 2 * m := by omega
          have hu_eq : @head 0 (block z (Fin.succ ⟨2 + m + i.val, by omega⟩)) =
              S.y i * (⟪w, S.X i⟫ + b) + ξ i - 1 := by
            rw [hzs ⟨2 + m + i.val, by omega⟩, head_ofHeadTail]
            simp only [hne0, hne1, ↓reduceIte, dite_eq_right_of_eq_false (eq_false hnotξ),
              dite_eq_left_of_eq_true (eq_true hcond_u)]
            have hidx : (⟨2 + m + i.val - (2 + m), by omega⟩ : Fin m) = i := by
              ext; dsimp; omega
            rw [hidx]
          rw [hu_eq]
          simp only [svmToSOCP, WithLp.ofLp_toLp]
          ring
      · intro blk
        refine Fin.cases ?_ (fun idx ↦ ?_) blk
        · change @Membership.mem (LorentzSpace (n + 1)) _ _ (lorentzCone (n + 1)) (block z 0)
          rw [hz0, mem_lorentzCone_epigraph_iff]
          linarith
        · change @Membership.mem (LorentzSpace 0) _ _ (lorentzCone 0) (block z idx.succ)
          rw [hzs idx, mem_lorentzCone_iff, head_ofHeadTail, tail_ofHeadTail, norm_zero]
          split_ifs with h0 h1 hξ hu
          · exact le_max_right _ _
          · exact le_max_right _ _
          · exact hfeas.2 _
          · linarith [hfeas.1 ⟨idx.val - (2 + m), by omega⟩]
          · exact le_rfl
    refine ⟨hprimal, ?_⟩
    rw [hcost, hdec]
    unfold SoftMarginSVM.objective
    have ht1 : head (@tail (n + 1) (block z 0)) = (‖w‖ ^ 2 - 1) / 2 := by
      rw [hz0, tail_ofHeadTail, head_ofHeadTail]
    rw [ht1]; ring
  have h2 : ∀ z, (svmToSOCP S).IsPrimalFeasible z →
      let dec := svmDecode z
      S.IsFeasible dec.1 dec.2.1 dec.2.2 ∧
      S.objective dec.1 dec.2.2 ≤ ⟪(svmToSOCP S).c, z⟫ + 1 := by
    intro z hprimal dec
    let t0 : LorentzSpace (n + 1) := block z 0
    rcases svmToSOCP_eval S z with ⟨hrow0, hrowi, hcost⟩
    have hAx0 := congrArg (fun v : EuclideanSpace ℝ (Fin (m + 1)) ↦ v.ofLp 0) hprimal.1
    rw [hrow0] at hAx0
    simp only [svmToSOCP, WithLp.ofLp_toLp] at hAx0
    have hcone0 : t0 ∈ lorentzCone (n + 1) := hprimal.2 0
    have hdecomp : t0 = ofHeadTail (head (tail t0) + 1)
        (ofHeadTail (head (tail t0)) (tail (tail t0))) := by
      apply lorentzSpace_ext_head_tail
      · rw [head_ofHeadTail]; linarith
      · rw [tail_ofHeadTail, ofHeadTail_head_tail]
    rw [hdecomp, mem_lorentzCone_epigraph_iff] at hcone0
    refine ⟨⟨fun i ↦ ?_, fun i ↦ ?_⟩, ?_⟩
    · have hAxi := congrArg (fun v : EuclideanSpace ℝ (Fin (m + 1)) ↦ v.ofLp i.succ) hprimal.1
      rw [hrowi i] at hAxi
      simp only [svmToSOCP, WithLp.ofLp_toLp] at hAxi
      have hu : 0 ≤ head (k := 0) (block z (Fin.succ ⟨2 + m + i.val, by omega⟩)) := by
        have hc : (block z (Fin.succ ⟨2 + m + i.val, by omega⟩) : LorentzSpace 0) ∈
            lorentzCone 0 := hprimal.2 (Fin.succ ⟨2 + m + i.val, by omega⟩)
        exact le_trans (norm_nonneg _) (mem_lorentzCone_iff.mp hc)
      linarith
    · have hc : (block z (Fin.succ ⟨2 + i.val, by omega⟩) : LorentzSpace 0) ∈
          lorentzCone 0 := hprimal.2 (Fin.succ ⟨2 + i.val, by omega⟩)
      exact le_trans (norm_nonneg _) (mem_lorentzCone_iff.mp hc)
    · rw [hcost]
      unfold SoftMarginSVM.objective
      change ‖tail (tail t0)‖ ^ 2 + S.C * ∑ i : Fin m, dec.2.2 i ≤
        2 * head (tail t0) + S.C * ∑ i : Fin m, dec.2.2 i + 1
      linarith
  refine ⟨h1, h2, fun v ↦ ⟨fun h w b ξ hf ↦ ?_, fun h z hz ↦ ?_⟩⟩
  · rcases h1 w b ξ hf with ⟨hp, ho⟩
    rw [← ho]; exact h _ hp
  · rcases h2 z hz with ⟨hf, ho⟩
    exact (h _ _ _ hf).trans ho

/-! ### Constant-Rank (`r = 4`) SOCP Reduction for Least-Squares SVM (`main.tex:794`) -/

/-- Constant-rank (`r = 4`) block profile for `LeastSquaresSVM`:
block `0` holds `(s_w + 1; s_w; w) ∈ ℒ^{n+2}`, block `1` holds `(s_ξ + 1; s_ξ; ξ) ∈ ℒ^{m+2}`,
and blocks `2, 3` hold `b₊, b₋ ∈ ℒ¹` (`b = b₊ - b₋`). -/
abbrev lssvmBlockProfile (n m : ℕ) : Fin 4 → ℕ :=
  Fin.cases (n + 1) (Fin.cases (m + 1) (fun _ ↦ 0))

private noncomputable def lssvmRowVecs {n m : ℕ} (S : LeastSquaresSVM n m) :
    Fin (m + 2) → BlockSpace (lssvmBlockProfile n m) :=
  Fin.cases
    (ofBlocks (Fin.cases (ofHeadTail 1 (ofHeadTail (-1) 0)) (fun _ ↦ 0)))
    (Fin.cases
      (ofBlocks (Fin.cases 0 (Fin.cases (ofHeadTail 1 (ofHeadTail (-1) 0)) (fun _ ↦ 0))))
      (fun i ↦ ofBlocks (Fin.cases
        (ofHeadTail 0 (ofHeadTail 0 (S.y i • S.X i)))
        (Fin.cases
          (ofHeadTail 0 (ofHeadTail 0 (EuclideanSpace.single i (1 : ℝ))))
          (Fin.cases (ofHeadTail (S.y i) 0) (fun _ ↦ ofHeadTail (-S.y i) 0))))))

/-- Exact constant-rank-`4` SOCP reduction of `LeastSquaresSVM` (`prob:LS-SVM`, `main.tex:794`). -/
noncomputable def lssvmToSOCP {n m : ℕ} (S : LeastSquaresSVM n m) :
    SOCP (lssvmBlockProfile n m) (m + 2) :=
  { A := Matrix.of fun row col ↦ (lssvmRowVecs S row).ofLp col
    b := WithLp.toLp 2 (fun _ ↦ 1)
    c := ofBlocks (Fin.cases
      (ofHeadTail 0 (ofHeadTail 2 0))
      (Fin.cases (ofHeadTail 0 (ofHeadTail (2 * S.C) 0)) (fun _ ↦ 0))) }

/-- Encode a least-squares SVM triple `(w, b, ξ)` into `BlockSpace (lssvmBlockProfile n m)`. -/
noncomputable def lssvmEncode {n m : ℕ}
    (w : EuclideanSpace ℝ (Fin n)) (b : ℝ) (ξ : Fin m → ℝ) :
    BlockSpace (lssvmBlockProfile n m) :=
  let ξv : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 ξ
  ofBlocks (Fin.cases
    (ofHeadTail ((‖w‖ ^ 2 - 1) / 2 + 1) (ofHeadTail ((‖w‖ ^ 2 - 1) / 2) w))
    (Fin.cases
      (ofHeadTail ((‖ξv‖ ^ 2 - 1) / 2 + 1) (ofHeadTail ((‖ξv‖ ^ 2 - 1) / 2) ξv))
      (Fin.cases (ofHeadTail (max b 0) 0) (fun _ ↦ ofHeadTail (max (-b) 0) 0))))

/-- Decode a block vector `z` of `lssvmToSOCP S` into `(w, b, ξ)`. -/
def lssvmDecode {n m : ℕ} (z : BlockSpace (lssvmBlockProfile n m)) :
    EuclideanSpace ℝ (Fin n) × ℝ × (Fin m → ℝ) :=
  let tw : LorentzSpace (n + 1) := block z 0
  let tξ : LorentzSpace (m + 1) := block z (Fin.succ 0)
  let bPos : ℝ := head (k := 0) (block z (Fin.succ (Fin.succ 0)))
  let bNeg : ℝ := head (k := 0) (block z (Fin.succ (Fin.succ (Fin.succ 0))))
  (tail (tail tw), bPos - bNeg, fun i ↦ (tail (tail tξ)).ofLp i)

private theorem lssvmToSOCP_eval {n m : ℕ} (S : LeastSquaresSVM n m)
    (z : BlockSpace (lssvmBlockProfile n m)) :
    let tw : LorentzSpace (n + 1) := block z 0
    let tξ : LorentzSpace (m + 1) := block z (Fin.succ 0)
    let dec := lssvmDecode z
    ((Matrix.toEuclideanLin (lssvmToSOCP S).A z).ofLp 0 = head tw - head (tail tw)) ∧
    ((Matrix.toEuclideanLin (lssvmToSOCP S).A z).ofLp (Fin.succ 0) = head tξ - head (tail tξ)) ∧
    (∀ i : Fin m,
      (Matrix.toEuclideanLin (lssvmToSOCP S).A z).ofLp i.succ.succ =
        S.y i * (⟪dec.1, S.X i⟫ + dec.2.1) + dec.2.2 i) ∧
    (⟪(lssvmToSOCP S).c, z⟫ = 2 * head (tail tw) + 2 * S.C * head (tail tξ)) := by
  intro tw tξ dec
  let bPosV : LorentzSpace 0 := block z (Fin.succ (Fin.succ 0))
  let bNegV : LorentzSpace 0 := block z (Fin.succ (Fin.succ (Fin.succ 0)))
  refine ⟨?_, ?_, fun i ↦ ?_, ?_⟩
  · rw [lssvmToSOCP, toEuclideanLin_rowVec_apply, inner_blockSpace_eq_sum, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
    have h0 : ⟪block (lssvmRowVecs S 0) 0, block z 0⟫ = head tw - head (tail tw) := by
      have hb : @Eq (LorentzSpace (n + 1)) (block (lssvmRowVecs S 0) 0)
          (ofHeadTail 1 (ofHeadTail (-1) 0)) := (block_ofBlocks _ 0).trans rfl
      change @inner ℝ (LorentzSpace (n + 1)) _ (block (lssvmRowVecs S 0) 0) tw = _
      rw [hb, inner_eq_head_add_tail, head_ofHeadTail, tail_ofHeadTail, inner_eq_head_add_tail,
        head_ofHeadTail, tail_ofHeadTail, inner_zero_left]
      ring
    have h1 : ⟪block (lssvmRowVecs S 0) (Fin.succ 0), block z (Fin.succ 0)⟫ = 0 := by
      have hb : @Eq (LorentzSpace (m + 1)) (block (lssvmRowVecs S 0) (Fin.succ 0)) 0 :=
        (block_ofBlocks _ (Fin.succ 0)).trans rfl
      change @inner ℝ (LorentzSpace (m + 1)) _ (block (lssvmRowVecs S 0) (Fin.succ 0)) tξ = 0
      rw [hb, inner_zero_left]
    have h2 : ⟪block (lssvmRowVecs S 0) (Fin.succ (Fin.succ 0)),
        block z (Fin.succ (Fin.succ 0))⟫ = 0 := by
      have hb : @Eq (LorentzSpace 0) (block (lssvmRowVecs S 0) (Fin.succ (Fin.succ 0))) 0 :=
        (block_ofBlocks _ (Fin.succ (Fin.succ 0))).trans rfl
      change @inner ℝ (LorentzSpace 0) _
        (block (lssvmRowVecs S 0) (Fin.succ (Fin.succ 0))) bPosV = 0
      rw [hb, inner_zero_left]
    have h3 : ⟪block (lssvmRowVecs S 0) (Fin.succ (Fin.succ (Fin.succ 0))),
        block z (Fin.succ (Fin.succ (Fin.succ 0)))⟫ = 0 := by
      have hb : @Eq (LorentzSpace 0)
          (block (lssvmRowVecs S 0) (Fin.succ (Fin.succ (Fin.succ 0)))) 0 :=
        (block_ofBlocks _ (Fin.succ (Fin.succ (Fin.succ 0)))).trans rfl
      change @inner ℝ (LorentzSpace 0) _
        (block (lssvmRowVecs S 0) (Fin.succ (Fin.succ (Fin.succ 0)))) bNegV = 0
      rw [hb, inner_zero_left]
    rw [h0, h1, h2, h3]; ring
  · rw [lssvmToSOCP, toEuclideanLin_rowVec_apply, inner_blockSpace_eq_sum, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
    have h0 : ⟪block (lssvmRowVecs S (Fin.succ 0)) 0, block z 0⟫ = 0 := by
      have hb : @Eq (LorentzSpace (n + 1)) (block (lssvmRowVecs S (Fin.succ 0)) 0) 0 :=
        (block_ofBlocks _ 0).trans rfl
      change @inner ℝ (LorentzSpace (n + 1)) _ (block (lssvmRowVecs S (Fin.succ 0)) 0) tw = 0
      rw [hb, inner_zero_left]
    have h1 : ⟪block (lssvmRowVecs S (Fin.succ 0)) (Fin.succ 0), block z (Fin.succ 0)⟫ =
        head tξ - head (tail tξ) := by
      have hb : @Eq (LorentzSpace (m + 1)) (block (lssvmRowVecs S (Fin.succ 0)) (Fin.succ 0))
          (ofHeadTail 1 (ofHeadTail (-1) 0)) := (block_ofBlocks _ (Fin.succ 0)).trans rfl
      change @inner ℝ (LorentzSpace (m + 1)) _
        (block (lssvmRowVecs S (Fin.succ 0)) (Fin.succ 0)) tξ = _
      rw [hb, inner_eq_head_add_tail, head_ofHeadTail, tail_ofHeadTail, inner_eq_head_add_tail,
        head_ofHeadTail, tail_ofHeadTail, inner_zero_left]
      ring
    have h2 : ⟪block (lssvmRowVecs S (Fin.succ 0)) (Fin.succ (Fin.succ 0)),
        block z (Fin.succ (Fin.succ 0))⟫ = 0 := by
      have hb : @Eq (LorentzSpace 0)
          (block (lssvmRowVecs S (Fin.succ 0)) (Fin.succ (Fin.succ 0))) 0 :=
        (block_ofBlocks _ (Fin.succ (Fin.succ 0))).trans rfl
      change @inner ℝ (LorentzSpace 0) _
        (block (lssvmRowVecs S (Fin.succ 0)) (Fin.succ (Fin.succ 0))) bPosV = 0
      rw [hb, inner_zero_left]
    have h3 : ⟪block (lssvmRowVecs S (Fin.succ 0)) (Fin.succ (Fin.succ (Fin.succ 0))),
        block z (Fin.succ (Fin.succ (Fin.succ 0)))⟫ = 0 := by
      have hb : @Eq (LorentzSpace 0)
          (block (lssvmRowVecs S (Fin.succ 0)) (Fin.succ (Fin.succ (Fin.succ 0)))) 0 :=
        (block_ofBlocks _ (Fin.succ (Fin.succ (Fin.succ 0)))).trans rfl
      change @inner ℝ (LorentzSpace 0) _
        (block (lssvmRowVecs S (Fin.succ 0)) (Fin.succ (Fin.succ (Fin.succ 0)))) bNegV = 0
      rw [hb, inner_zero_left]
    rw [h0, h1, h2, h3]; ring
  · rw [lssvmToSOCP, toEuclideanLin_rowVec_apply, inner_blockSpace_eq_sum, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
    have h0 : ⟪block (lssvmRowVecs S i.succ.succ) 0, block z 0⟫ = S.y i * ⟪dec.1, S.X i⟫ := by
      have hb : @Eq (LorentzSpace (n + 1)) (block (lssvmRowVecs S i.succ.succ) 0)
          (ofHeadTail 0 (ofHeadTail 0 (S.y i • S.X i))) := (block_ofBlocks _ 0).trans rfl
      change @inner ℝ (LorentzSpace (n + 1)) _ (block (lssvmRowVecs S i.succ.succ) 0) tw = _
      rw [hb, inner_eq_head_add_tail, head_ofHeadTail, tail_ofHeadTail, zero_mul, zero_add,
        inner_eq_head_add_tail, head_ofHeadTail, tail_ofHeadTail, zero_mul, zero_add,
        real_inner_smul_left, real_inner_comm]
      rfl
    have h1 : ⟪block (lssvmRowVecs S i.succ.succ) (Fin.succ 0), block z (Fin.succ 0)⟫ =
        dec.2.2 i := by
      have hb : @Eq (LorentzSpace (m + 1)) (block (lssvmRowVecs S i.succ.succ) (Fin.succ 0))
          (ofHeadTail 0 (ofHeadTail 0 (EuclideanSpace.single i (1 : ℝ)))) :=
        (block_ofBlocks _ (Fin.succ 0)).trans rfl
      change @inner ℝ (LorentzSpace (m + 1)) _
        (block (lssvmRowVecs S i.succ.succ) (Fin.succ 0)) tξ = _
      rw [hb, inner_eq_head_add_tail, head_ofHeadTail, tail_ofHeadTail, zero_mul, zero_add,
        inner_eq_head_add_tail, head_ofHeadTail, tail_ofHeadTail, zero_mul, zero_add,
        EuclideanSpace.inner_single_left]
      simp [dec, lssvmDecode, tξ]
    have h2 : ⟪block (lssvmRowVecs S i.succ.succ) (Fin.succ (Fin.succ 0)),
        block z (Fin.succ (Fin.succ 0))⟫ = S.y i * head bPosV := by
      have hb : @Eq (LorentzSpace 0)
          (block (lssvmRowVecs S i.succ.succ) (Fin.succ (Fin.succ 0))) (ofHeadTail (S.y i) 0) :=
        (block_ofBlocks _ (Fin.succ (Fin.succ 0))).trans rfl
      change @inner ℝ (LorentzSpace 0) _
        (block (lssvmRowVecs S i.succ.succ) (Fin.succ (Fin.succ 0))) bPosV = _
      rw [hb, inner_eq_head_add_tail, head_ofHeadTail, tail_ofHeadTail, inner_zero_left, add_zero]
    have h3 : ⟪block (lssvmRowVecs S i.succ.succ) (Fin.succ (Fin.succ (Fin.succ 0))),
        block z (Fin.succ (Fin.succ (Fin.succ 0)))⟫ = -S.y i * head bNegV := by
      have hb : @Eq (LorentzSpace 0)
          (block (lssvmRowVecs S i.succ.succ) (Fin.succ (Fin.succ (Fin.succ 0))))
          (ofHeadTail (-S.y i) 0) :=
        (block_ofBlocks _ (Fin.succ (Fin.succ (Fin.succ 0)))).trans rfl
      change @inner ℝ (LorentzSpace 0) _
        (block (lssvmRowVecs S i.succ.succ) (Fin.succ (Fin.succ (Fin.succ 0)))) bNegV = _
      rw [hb, inner_eq_head_add_tail, head_ofHeadTail, tail_ofHeadTail, inner_zero_left, add_zero]
    rw [h0, h1, h2, h3]
    dsimp only [dec, lssvmDecode, bPosV, bNegV]
    ring
  · rw [inner_blockSpace_eq_sum, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_one]
    have h0 : ⟪block (lssvmToSOCP S).c 0, block z 0⟫ = 2 * head (tail tw) := by
      have hc : @Eq (LorentzSpace (n + 1)) (block (lssvmToSOCP S).c 0)
          (ofHeadTail 0 (ofHeadTail 2 0)) := (block_ofBlocks _ 0).trans rfl
      change @inner ℝ (LorentzSpace (n + 1)) _ (block (lssvmToSOCP S).c 0) tw = _
      rw [hc, inner_eq_head_add_tail, head_ofHeadTail, tail_ofHeadTail, zero_mul, zero_add,
        inner_eq_head_add_tail, head_ofHeadTail, tail_ofHeadTail, inner_zero_left, add_zero]
    have h1 : ⟪block (lssvmToSOCP S).c (Fin.succ 0), block z (Fin.succ 0)⟫ =
        2 * S.C * head (tail tξ) := by
      have hc : @Eq (LorentzSpace (m + 1)) (block (lssvmToSOCP S).c (Fin.succ 0))
          (ofHeadTail 0 (ofHeadTail (2 * S.C) 0)) := (block_ofBlocks _ (Fin.succ 0)).trans rfl
      change @inner ℝ (LorentzSpace (m + 1)) _ (block (lssvmToSOCP S).c (Fin.succ 0)) tξ = _
      rw [hc, inner_eq_head_add_tail, head_ofHeadTail, tail_ofHeadTail, zero_mul, zero_add,
        inner_eq_head_add_tail, head_ofHeadTail, tail_ofHeadTail, inner_zero_left, add_zero]
    have h2 : ⟪block (lssvmToSOCP S).c (Fin.succ (Fin.succ 0)),
        block z (Fin.succ (Fin.succ 0))⟫ = 0 := by
      have hc : @Eq (LorentzSpace 0) (block (lssvmToSOCP S).c (Fin.succ (Fin.succ 0))) 0 :=
        (block_ofBlocks _ (Fin.succ (Fin.succ 0))).trans rfl
      change @inner ℝ (LorentzSpace 0) _
        (block (lssvmToSOCP S).c (Fin.succ (Fin.succ 0))) bPosV = 0
      rw [hc, inner_zero_left]
    have h3 : ⟪block (lssvmToSOCP S).c (Fin.succ (Fin.succ (Fin.succ 0))),
        block z (Fin.succ (Fin.succ (Fin.succ 0)))⟫ = 0 := by
      have hc : @Eq (LorentzSpace 0)
          (block (lssvmToSOCP S).c (Fin.succ (Fin.succ (Fin.succ 0)))) 0 :=
        (block_ofBlocks _ (Fin.succ (Fin.succ (Fin.succ 0)))).trans rfl
      change @inner ℝ (LorentzSpace 0) _
        (block (lssvmToSOCP S).c (Fin.succ (Fin.succ (Fin.succ 0)))) bNegV = 0
      rw [hc, inner_zero_left]
    rw [h0, h1, h2, h3]; ring

/-- Exact equivalence between `LeastSquaresSVM` (`prob:LS-SVM`) and the constant-rank-`4` SOCP
`lssvmToSOCP S` (`main.tex:794`): optimal values match up to the constant shift `+(1 + C)`. -/
theorem lssvmToSOCP_equiv {n m : ℕ} (S : LeastSquaresSVM n m) :
    (∀ w b ξ, S.IsFeasible w b ξ →
      (lssvmToSOCP S).IsPrimalFeasible (lssvmEncode w b ξ) ∧
      ⟪(lssvmToSOCP S).c, lssvmEncode w b ξ⟫ + (1 + S.C) = S.objective w ξ) ∧
    (∀ z, (lssvmToSOCP S).IsPrimalFeasible z →
      let dec := lssvmDecode z
      S.IsFeasible dec.1 dec.2.1 dec.2.2 ∧
      S.objective dec.1 dec.2.2 ≤ ⟪(lssvmToSOCP S).c, z⟫ + (1 + S.C)) ∧
    (∀ v : ℝ,
      (∀ z, (lssvmToSOCP S).IsPrimalFeasible z → v ≤ ⟪(lssvmToSOCP S).c, z⟫ + (1 + S.C)) ↔
      (∀ w b ξ, S.IsFeasible w b ξ → v ≤ S.objective w ξ)) := by
  have h1 : ∀ w b ξ, S.IsFeasible w b ξ →
      (lssvmToSOCP S).IsPrimalFeasible (lssvmEncode w b ξ) ∧
      ⟪(lssvmToSOCP S).c, lssvmEncode w b ξ⟫ + (1 + S.C) = S.objective w ξ := by
    intro w b ξ hfeas
    set z := lssvmEncode w b ξ
    let ξv : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 ξ
    have hz0 : @Eq (LorentzSpace (n + 1)) (block z 0)
        (ofHeadTail ((‖w‖ ^ 2 - 1) / 2 + 1) (ofHeadTail ((‖w‖ ^ 2 - 1) / 2) w)) :=
      (block_ofBlocks _ 0).trans rfl
    have hz1 : @Eq (LorentzSpace (m + 1)) (block z (Fin.succ 0))
        (ofHeadTail ((‖ξv‖ ^ 2 - 1) / 2 + 1) (ofHeadTail ((‖ξv‖ ^ 2 - 1) / 2) ξv)) :=
      (block_ofBlocks _ (Fin.succ 0)).trans rfl
    have hz2 : @Eq (LorentzSpace 0) (block z (Fin.succ (Fin.succ 0))) (ofHeadTail (max b 0) 0) :=
      (block_ofBlocks _ (Fin.succ (Fin.succ 0))).trans rfl
    have hz3 : @Eq (LorentzSpace 0) (block z (Fin.succ (Fin.succ (Fin.succ 0))))
        (ofHeadTail (max (-b) 0) 0) :=
      (block_ofBlocks _ (Fin.succ (Fin.succ (Fin.succ 0)))).trans rfl
    have hξ_norm : ‖ξv‖ ^ 2 = ∑ i : Fin m, ξ i ^ 2 := by
      simp [ξv, EuclideanSpace.norm_sq_eq]
    rcases lssvmToSOCP_eval S z with ⟨hrow0, hrow1, hrowi, hcost⟩
    have hdec : lssvmDecode z = (w, b, ξ) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · dsimp only [lssvmDecode]; rw [hz0, tail_ofHeadTail, tail_ofHeadTail]
      · dsimp only [lssvmDecode]
        rw [hz2, hz3, head_ofHeadTail, head_ofHeadTail]
        rcases le_total 0 b with hb | hb
        · rw [max_eq_left hb, max_eq_right (by linarith)]; ring
        · rw [max_eq_right hb, max_eq_left (by linarith)]; ring
      · funext i
        dsimp only [lssvmDecode]
        rw [hz1, tail_ofHeadTail, tail_ofHeadTail]
    have hprimal : (lssvmToSOCP S).IsPrimalFeasible z := by
      refine ⟨?_, ?_⟩
      · ext row
        refine Fin.cases ?_ (Fin.cases ?_ (fun i ↦ ?_)) row
        · rw [hrow0]
          change @head (n + 1) (block z 0) - head (@tail (n + 1) (block z 0)) =
            (lssvmToSOCP S).b.ofLp 0
          rw [hz0, head_ofHeadTail, tail_ofHeadTail, head_ofHeadTail]
          simp [lssvmToSOCP]
        · rw [hrow1]
          change @head (m + 1) (block z (Fin.succ 0)) -
            head (@tail (m + 1) (block z (Fin.succ 0))) =
              (lssvmToSOCP S).b.ofLp (Fin.succ 0)
          rw [hz1, head_ofHeadTail, tail_ofHeadTail, head_ofHeadTail]
          simp [lssvmToSOCP]
        · rw [hrowi i, hdec]
          simp only [lssvmToSOCP, WithLp.ofLp_toLp]
          linarith [hfeas i]
      · intro blk
        refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun j ↦ ?_))) blk
        · change @Membership.mem (LorentzSpace (n + 1)) _ _ (lorentzCone (n + 1)) (block z 0)
          rw [hz0, mem_lorentzCone_epigraph_iff]; linarith
        · change @Membership.mem (LorentzSpace (m + 1)) _ _ (lorentzCone (m + 1))
            (block z (Fin.succ 0))
          rw [hz1, mem_lorentzCone_epigraph_iff]; linarith
        · change @Membership.mem (LorentzSpace 0) _ _ (lorentzCone 0)
            (block z (Fin.succ (Fin.succ 0)))
          rw [hz2, mem_lorentzCone_iff, head_ofHeadTail, tail_ofHeadTail, norm_zero]
          exact le_max_right _ _
        · have hj : j = 0 := Fin.eq_zero j
          subst hj
          change @Membership.mem (LorentzSpace 0) _ _ (lorentzCone 0)
            (block z (Fin.succ (Fin.succ (Fin.succ 0))))
          rw [hz3, mem_lorentzCone_iff, head_ofHeadTail, tail_ofHeadTail, norm_zero]
          exact le_max_right _ _
    refine ⟨hprimal, ?_⟩
    rw [hcost]
    unfold LeastSquaresSVM.objective
    have htw : head (@tail (n + 1) (block z 0)) = (‖w‖ ^ 2 - 1) / 2 := by
      rw [hz0, tail_ofHeadTail, head_ofHeadTail]
    have htξ : head (@tail (m + 1) (block z (Fin.succ 0))) = (‖ξv‖ ^ 2 - 1) / 2 := by
      rw [hz1, tail_ofHeadTail, head_ofHeadTail]
    rw [htw, htξ, hξ_norm]; ring
  have h2 : ∀ z, (lssvmToSOCP S).IsPrimalFeasible z →
      let dec := lssvmDecode z
      S.IsFeasible dec.1 dec.2.1 dec.2.2 ∧
      S.objective dec.1 dec.2.2 ≤ ⟪(lssvmToSOCP S).c, z⟫ + (1 + S.C) := by
    intro z hprimal dec
    let tw : LorentzSpace (n + 1) := block z 0
    let tξ : LorentzSpace (m + 1) := block z (Fin.succ 0)
    rcases lssvmToSOCP_eval S z with ⟨hrow0, hrow1, hrowi, hcost⟩
    have hAx0 := congrArg (fun v : EuclideanSpace ℝ (Fin (m + 2)) ↦ v.ofLp 0) hprimal.1
    rw [hrow0] at hAx0
    simp only [lssvmToSOCP, WithLp.ofLp_toLp] at hAx0
    have hAx1 := congrArg (fun v : EuclideanSpace ℝ (Fin (m + 2)) ↦ v.ofLp (Fin.succ 0)) hprimal.1
    rw [hrow1] at hAx1
    simp only [lssvmToSOCP, WithLp.ofLp_toLp] at hAx1
    have hcw : ‖tail (tail tw)‖ ^ 2 ≤ 2 * head (tail tw) + 1 := by
      have hc : tw ∈ lorentzCone (n + 1) := hprimal.2 0
      have hd : tw = ofHeadTail (head (tail tw) + 1)
          (ofHeadTail (head (tail tw)) (tail (tail tw))) := by
        apply lorentzSpace_ext_head_tail
        · rw [head_ofHeadTail]; linarith
        · rw [tail_ofHeadTail, ofHeadTail_head_tail]
      rwa [hd, mem_lorentzCone_epigraph_iff] at hc
    have hcξ : ‖tail (tail tξ)‖ ^ 2 ≤ 2 * head (tail tξ) + 1 := by
      have hc : tξ ∈ lorentzCone (m + 1) := hprimal.2 (Fin.succ 0)
      have hd : tξ = ofHeadTail (head (tail tξ) + 1)
          (ofHeadTail (head (tail tξ)) (tail (tail tξ))) := by
        apply lorentzSpace_ext_head_tail
        · rw [head_ofHeadTail]; linarith
        · rw [tail_ofHeadTail, ofHeadTail_head_tail]
      rwa [hd, mem_lorentzCone_epigraph_iff] at hc
    refine ⟨fun i ↦ ?_, ?_⟩
    · have hAxi := congrArg (fun v : EuclideanSpace ℝ (Fin (m + 2)) ↦ v.ofLp i.succ.succ) hprimal.1
      rw [hrowi i] at hAxi
      simp only [lssvmToSOCP, WithLp.ofLp_toLp] at hAxi
      linarith
    · rw [hcost]
      unfold LeastSquaresSVM.objective
      have hξ_eq : ∑ i : Fin m, dec.2.2 i ^ 2 = ‖tail (tail tξ)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [dec, lssvmDecode, tξ]
      rw [hξ_eq]
      have hCmul := mul_le_mul_of_nonneg_left hcξ (le_of_lt S.hC)
      change ‖tail (tail tw)‖ ^ 2 + S.C * ‖tail (tail tξ)‖ ^ 2 ≤
        2 * head (tail tw) + 2 * S.C * head (tail tξ) + (1 + S.C)
      linarith
  refine ⟨h1, h2, fun v ↦ ⟨fun h w b ξ hf ↦ ?_, fun h z hz ↦ ?_⟩⟩
  · rcases h1 w b ξ hf with ⟨hp, ho⟩
    rw [← ho]; exact h _ hp
  · rcases h2 z hz with ⟨hf, ho⟩
    exact (h _ _ _ hf).trans ho

end Papers.arxiv_1908_06720

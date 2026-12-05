module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Guerrini, R. Lebreton, I. Zappatore,
   "Polynomial Linear System Solving with Errors by Simultaneous Polynomial Reconstruction of
   Interleaved Reed-Solomon Codes", arXiv:1907.04401 (v1), https://arxiv.org/abs/1907.04401,
   DOI: 10.1109/ISIT.2019.8849582. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_1907_04401.MainTheorem

import Mathlib.Data.Rat.Defs
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Concrete Non-Vacuity and Sharpness Witnesses (`arXiv:1907.04401v1`)

Concrete instantiation of the polynomial linear system solving problem with errors for parameters
`n = 2`, `L = 5`, `df = 0`, `dg = 1`, `e = 2`:

* `witnessMatA`, `witnessVecB`, `witnessF`, `witnessG`: polynomial system `A(x) y(x) = b(x)` over
  `ℚ[X]` with `A(x) = [[x + 1, x + 1], [0, x + 1]]`, `b(x) = [3, 2]`, and unique reduced
  rational solution `f(x) = (1, 2)`, `g(x) = x + 1`.
* `witness_lGLZ_lt_lBK`: confirms `L_GLZ(2, 0, 1, 2) = 5 < 6 = L_BK(0, 1, 2, 0)`, exhibiting an
  evaluation budget where GLZ succeeds while Kaltofen–Boyer lacks sufficient evaluation points.
* `witness_finrank_eq_one` & `witness_algorithm_recovers`: explicit error draw on `E = {0, 1}`
  giving `dim ker M_y = 1` and exact recovery `glzAlgorithmRecover = some (witnessF, witnessG)`.
* `witness_degenerate_finrank_gt_one`: explicit error draw where `dim ker M_y > 1`, demonstrating
  that the failure event in Theorem 4 is genuinely inhabited.
* `witness_prob_bound_instantiation`: specialization of `glz_unique_kernel_prob_bound` and
  `glzAlgorithmRecover_prob_success` over `ZMod 5` yielding failure probability at most `2 / 5`
  and success probability at least `3 / 5`.
-/

public section

namespace Papers.arxiv_1907_04401

open Polynomial
open scoped Matrix

section ConcreteWitness

/-- Evaluation points `α_l = l + 1` in `ℚ` for `l : Fin 5`. -/
def witnessAlpha (l : Fin 5) : ℚ := ((l.1 + 1 : ℕ) : ℚ)

theorem witnessAlpha_injective : Function.Injective witnessAlpha := by
  decide

/-- Polynomial coefficient matrix `A(x) = [[x + 1, x + 1], [0, x + 1]]` over `ℚ[X]`. -/
noncomputable def witnessMatA : Matrix (Fin 2) (Fin 2) ℚ[X] :=
  !![X + 1, X + 1; 0, X + 1]

/-- Polynomial right-hand side vector `b(x) = [3, 2]` over `ℚ[X]`. -/
noncomputable def witnessVecB : Fin 2 → ℚ[X] :=
  ![3, 2]

/-- Numerator polynomial tuple `f(x) = (1, 2)` of degree `≤ df = 0`. -/
noncomputable def witnessF : Fin 2 → ℚ[X] :=
  ![1, 2]

/-- Monic denominator polynomial `g(x) = x + 1` of degree `dg = 1`. -/
noncomputable def witnessG : ℚ[X] :=
  X + 1

theorem witnessG_monic : witnessG.Monic :=
  monic_X_add_C 1

theorem witnessG_natDegree : witnessG.natDegree = 1 :=
  natDegree_X_add_C 1

theorem witnessF_natDegree (i : Fin 2) : (witnessF i).natDegree ≤ 0 := by
  fin_cases i <;> simp [witnessF]

theorem witnessG_eval_ne_zero (l : Fin 5) : witnessG.eval (witnessAlpha l) ≠ 0 := by
  have hev : witnessG.eval (witnessAlpha l) = witnessAlpha l + 1 := by
    simp [witnessG]
  rw [hev]
  fin_cases l <;> norm_num [witnessAlpha]

theorem witness_coprime : IsTupleCoprime witnessF witnessG := by
  rw [isTupleCoprime_iff_isCoprime]
  have hne : tupleGcd witnessF ≠ 0 := by
    intro h0
    have h1 := (tupleGcd_eq_zero_iff.mp h0) 0
    simp [witnessF] at h1
  have h0 : tupleGcd witnessF ∣ 1 := by
    simpa [witnessF] using tupleGcd_dvd witnessF 0
  have h1 : (1 : ℚ[X]) ∣ tupleGcd witnessF := one_dvd _
  have hgcd1 : tupleGcd witnessF = 1 :=
    Polynomial.eq_of_monic_of_associated (monic_tupleGcd hne) monic_one
      (associated_of_dvd_dvd h0 h1)
  rw [hgcd1]
  exact isCoprime_one_left

theorem witness_reduced_sol :
    IsReducedRationalSolution witnessMatA witnessVecB witnessF witnessG := by
  rw [isReducedRationalSolution_iff]
  refine ⟨witnessG_monic, witness_coprime, funext fun i ↦ ?_⟩
  fin_cases i
  · simp [witnessMatA, witnessVecB, witnessF, witnessG, Matrix.mulVec, dotProduct]
    ring
  · simp [witnessMatA, witnessVecB, witnessF, witnessG, Matrix.mulVec, dotProduct]

/-- GLZ requires `L_GLZ = 5` evaluation points whereas Kaltofen–Boyer requires `L_BK = 6`. -/
theorem witness_lGLZ_lt_lBK : lGLZ 2 0 1 2 = 5 ∧ lBK 0 1 2 0 = 6 ∧ lGLZ 2 0 1 2 < lBK 0 1 2 0 := by
  rw [lGLZ_def, lBK_def]
  decide

/-- Error location set `E = {0, 1} ⊆ Fin 5` of cardinality `e = 2`. -/
def witnessE : Finset (Fin 5) := {0, 1}

theorem witnessE_card : witnessE.card = 2 := by
  decide

/-- Concrete error values `y_0 = (1, 0)`, `y_1 = (0, 1)` on `E = {0, 1}`. -/
def witnessGoodErr : witnessE → Fin 2 → ℚ :=
  fun l ↦ if l.1 = 0 then ![1, 0] else ![0, 1]

/-- Computable vector table for `glzSpliceY witnessF witnessG witnessAlpha witnessE witnessGoodErr`
over `ℚ`. -/
def witnessY : Fin 5 → Fin 2 → ℚ
  | ⟨0, _⟩ => ![1, 0]
  | ⟨1, _⟩ => ![0, 1]
  | ⟨2, _⟩ => ![1 / 4, 1 / 2]
  | ⟨3, _⟩ => ![1 / 5, 2 / 5]
  | ⟨4, _⟩ => ![1 / 6, 1 / 3]

theorem witness_glzSpliceY_eq :
    glzSpliceY witnessF witnessG witnessAlpha witnessE witnessGoodErr = witnessY := by
  ext l i
  fin_cases l <;> fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · have hl : (0 : Fin 5) ∈ witnessE := by decide
    rw [glzSpliceY_apply_mem _ _ _ _ hl]; simp [witnessGoodErr, witnessY]
  · have hl : (0 : Fin 5) ∈ witnessE := by decide
    rw [glzSpliceY_apply_mem _ _ _ _ hl]; simp [witnessGoodErr, witnessY]
  · have hl : (1 : Fin 5) ∈ witnessE := by decide
    rw [glzSpliceY_apply_mem _ _ _ _ hl]; simp [witnessGoodErr, witnessY]
  · have hl : (1 : Fin 5) ∈ witnessE := by decide
    rw [glzSpliceY_apply_mem _ _ _ _ hl]; simp [witnessGoodErr, witnessY]
  · have hl : (2 : Fin 5) ∉ witnessE := by decide
    rw [glzSpliceY_apply_notMem _ _ _ _ hl]
    simp only [witnessF, witnessG, witnessAlpha, witnessY, Matrix.cons_val_zero,
      Polynomial.eval_one, Polynomial.eval_add, Polynomial.eval_X]
    norm_num
  · have hl : (2 : Fin 5) ∉ witnessE := by decide
    rw [glzSpliceY_apply_notMem _ _ _ _ hl]
    simp only [witnessF, witnessG, witnessAlpha, witnessY, Matrix.cons_val_one,
      Matrix.cons_val_zero, Polynomial.eval_ofNat, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one]
    norm_num
  · have hl : (3 : Fin 5) ∉ witnessE := by decide
    rw [glzSpliceY_apply_notMem _ _ _ _ hl]
    simp only [witnessF, witnessG, witnessAlpha, witnessY, Matrix.cons_val_zero,
      Polynomial.eval_one, Polynomial.eval_add, Polynomial.eval_X]
    norm_num
  · have hl : (3 : Fin 5) ∉ witnessE := by decide
    rw [glzSpliceY_apply_notMem _ _ _ _ hl]
    simp only [witnessF, witnessG, witnessAlpha, witnessY, Matrix.cons_val_one,
      Matrix.cons_val_zero, Polynomial.eval_ofNat, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one]
    norm_num
  · have hl : (4 : Fin 5) ∉ witnessE := by decide
    rw [glzSpliceY_apply_notMem _ _ _ _ hl]
    simp only [witnessF, witnessG, witnessAlpha, witnessY, Matrix.cons_val_zero,
      Polynomial.eval_one, Polynomial.eval_add, Polynomial.eval_X]
    norm_num
  · have hl : (4 : Fin 5) ∉ witnessE := by decide
    rw [glzSpliceY_apply_notMem _ _ _ _ hl]
    simp only [witnessF, witnessG, witnessAlpha, witnessY, Matrix.cons_val_one,
      Matrix.cons_val_zero, Polynomial.eval_ofNat, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one]
    norm_num

/-- Explicit row selection of 9 linearly independent rows of `glzTruncMatrix` for `witnessGoodErr`
(dropping row `(1, 4)` from the `2 × 5 = 10` rows). -/
def witnessRowEmb : Fin 9 ↪ Fin 2 × Fin 5 where
  toFun k :=
    match k with
    | ⟨0, _⟩ => (0, 0)
    | ⟨1, _⟩ => (0, 1)
    | ⟨2, _⟩ => (0, 2)
    | ⟨3, _⟩ => (0, 3)
    | ⟨4, _⟩ => (0, 4)
    | ⟨5, _⟩ => (1, 0)
    | ⟨6, _⟩ => (1, 1)
    | ⟨7, _⟩ => (1, 2)
    | ⟨8, _⟩ => (1, 3)
  inj' := by decide

/-- Explicit enumeration of the 9 columns of `glzTruncMatrix 0 1 2`. -/
def witnessColEmb : Fin 9 ↪ Fin 2 × Fin 3 ⊕ Fin 3 where
  toFun := ![
    Sum.inl (0, 0), Sum.inl (0, 1), Sum.inl (0, 2),
    Sum.inl (1, 0), Sum.inl (1, 1), Sum.inl (1, 2),
    Sum.inr 0, Sum.inr 1, Sum.inr 2]
  inj' := by decide

/-- Computable `9 × 9` submatrix matching `glzTruncMatrix` on `witnessRowEmb` and
`witnessColEmb`. -/
def witnessMat9 : Matrix (Fin 9) (Fin 9) ℚ :=
  Matrix.of fun r c ↦
    match witnessColEmb c with
    | Sum.inl (i', d) =>
        if (witnessRowEmb r).1 = i' then (witnessAlpha (witnessRowEmb r).2) ^ (d : ℕ) else 0
    | Sum.inr d =>
        -(witnessY (witnessRowEmb r).2 (witnessRowEmb r).1 *
          (witnessAlpha (witnessRowEmb r).2) ^ (d : ℕ))

/-- The `9 × 9` matrix `witnessMat9` has trivial right kernel, hence full rank `9`. -/
theorem witnessMat9_rank : witnessMat9.rank = 9 := by
  have hinj : Function.Injective witnessMat9.mulVec := by
    intro v w hvw
    have hx : witnessMat9 *ᵥ (v - w) = 0 := by
      rw [Matrix.mulVec_sub, hvw, sub_self]
    set x := v - w
    have h0 : (witnessMat9 *ᵥ x) 0 = 0 := congrFun hx 0
    have h1 : (witnessMat9 *ᵥ x) 1 = 0 := congrFun hx 1
    have h2 : (witnessMat9 *ᵥ x) 2 = 0 := congrFun hx 2
    have h3 : (witnessMat9 *ᵥ x) 3 = 0 := congrFun hx 3
    have h4 : (witnessMat9 *ᵥ x) 4 = 0 := congrFun hx 4
    have h5 : (witnessMat9 *ᵥ x) 5 = 0 := congrFun hx 5
    have h6 : (witnessMat9 *ᵥ x) 6 = 0 := congrFun hx 6
    have h7 : (witnessMat9 *ᵥ x) 7 = 0 := congrFun hx 7
    have h8 : (witnessMat9 *ᵥ x) 8 = 0 := congrFun hx 8
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      witnessMat9, Matrix.of_apply, witnessRowEmb, witnessColEmb, witnessAlpha, witnessY]
      at h0 h1 h2 h3 h4 h5 h6 h7 h8
    norm_num at h0 h1 h2 h3 h4 h5 h6 h7 h8
    have hx0 : x = 0 := by
      ext j
      fin_cases j <;>
        · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.zero_apply]
          linarith
    exact sub_eq_zero.mp hx0
  have h1 := (Matrix.rank_eq_card_iff_mulVec_injective witnessMat9).mpr hinj
  rwa [Fintype.card_fin] at h1

/-- For `witnessGoodErr`, `dim ker M_y = 1` at `L = 5 = L_GLZ < L_BK`. -/
theorem witness_finrank_eq_one :
    let y := glzSpliceY witnessF witnessG witnessAlpha witnessE witnessGoodErr
    Module.finrank ℚ (LinearMap.ker (glzKeyEqMatrix 0 1 2 witnessAlpha y).mulVecLin) = 1 := by
  dsimp only
  set y := glzSpliceY witnessF witnessG witnessAlpha witnessE witnessGoodErr
  have hmat :
      (glzTruncMatrix 0 1 2 witnessAlpha y).submatrix witnessRowEmb witnessColEmb =
        witnessMat9 := by
    rw [show y = witnessY from witness_glzSpliceY_eq]
    ext r c
    rcases hcol : witnessColEmb c with ⟨i', d⟩ | d
    · simp only [Matrix.submatrix_apply, glzTruncMatrix_apply, witnessMat9, hcol, Matrix.of_apply]
      rw [glzTruncEmb_inl, ← Prod.mk.eta (p := witnessRowEmb r), glzKeyEqMatrix_apply_inl]
    · simp only [Matrix.submatrix_apply, glzTruncMatrix_apply, witnessMat9, hcol, Matrix.of_apply]
      rw [glzTruncEmb_inr, ← Prod.mk.eta (p := witnessRowEmb r), glzKeyEqMatrix_apply_inr]
      rfl
  have hrank_le : (glzTruncMatrix 0 1 2 witnessAlpha y).rank ≤ 9 := by
    have h1 := (glzTruncMatrix 0 1 2 witnessAlpha y).rank_le_card_width
    simpa [Fintype.card_sum, Fintype.card_prod] using h1
  have hrank_ge : 9 ≤ (glzTruncMatrix 0 1 2 witnessAlpha y).rank := by
    calc 9 = witnessMat9.rank := witnessMat9_rank.symm
      _ = ((glzTruncMatrix 0 1 2 witnessAlpha y).submatrix witnessRowEmb witnessColEmb).rank := by
          rw [hmat]
      _ ≤ (glzTruncMatrix 0 1 2 witnessAlpha y).rank :=
          Matrix.rank_submatrix_le _ _ _
  exact (finrank_ker_glzKeyEqMatrix_eq_one_iff_rank_trunc witnessE_card witnessF_natDegree
    witnessG_monic witnessG_natDegree (fun _ _ ↦ witnessG_eval_ne_zero _)
    (fun _ hl i ↦ glzSpliceY_apply_notMem witnessF witnessG witnessAlpha witnessGoodErr hl i)).mpr
    (le_antisymm hrank_le hrank_ge)

/-- Algorithm 1 (`glzAlgorithmRecover`) recovers the exact rational solution `(witnessF, witnessG)`
from `L = 5` evaluations despite `e = 2` corrupted positions. -/
theorem witness_algorithm_recovers :
    glzAlgorithmRecover 0 1 2 witnessAlpha
        (glzSpliceY witnessF witnessG witnessAlpha witnessE witnessGoodErr) =
      some (witnessF, witnessG) :=
  glzAlgorithmRecover_eq_some_of_finrank_eq_one witness_coprime witnessG_monic
    witnessG_natDegree witnessF_natDegree witnessE_card
    (fun _ _ ↦ witnessG_eval_ne_zero _)
    (fun _ hl i ↦ glzSpliceY_apply_notMem witnessF witnessG witnessAlpha witnessGoodErr hl i)
    witness_finrank_eq_one

/-- Degenerate error draw `y_l = f(α_l) / g(α_l)` on `E = {0, 1}`: both `(x-1)(x-2)(f, g)` and
`(x-1)(x-3)(f, g)` lie in `ker M_y`, so `1 < dim ker M_y`, confirming sharpness of the failure
event in Theorem 4. -/
noncomputable def witnessDegenerateErr : witnessE → Fin 2 → ℚ :=
  fun l i ↦ (witnessF i).eval (witnessAlpha l.1) / witnessG.eval (witnessAlpha l.1)

theorem witness_degenerate_finrank_gt_one :
    let y := glzSpliceY witnessF witnessG witnessAlpha witnessE witnessDegenerateErr
    1 < Module.finrank ℚ
      (LinearMap.ker (glzKeyEqMatrix 0 1 2 witnessAlpha y).mulVecLin) := by
  dsimp only
  set y := glzSpliceY witnessF witnessG witnessAlpha witnessE witnessDegenerateErr
  let E₂ : Finset (Fin 5) := {0, 2}
  have hE₂ : E₂.card = 2 := by decide
  have hy_all : ∀ l : Fin 5, ∀ i : Fin 2,
      y l i = (witnessF i).eval (witnessAlpha l) / witnessG.eval (witnessAlpha l) := by
    intro l i
    by_cases hl : l ∈ witnessE
    · simp [y, witnessDegenerateErr]
    · exact glzSpliceY_apply_notMem witnessF witnessG witnessAlpha witnessDegenerateErr hl i
  let v₁ := glzErrorLocatorSolution 0 1 2 witnessAlpha witnessE witnessF witnessG
  let v₂ := glzErrorLocatorSolution 0 1 2 witnessAlpha E₂ witnessF witnessG
  have hv₁_ker : v₁ ∈ LinearMap.ker (glzKeyEqMatrix 0 1 2 witnessAlpha y).mulVecLin :=
    glzErrorLocatorSolution_mem_ker witnessE_card.le witnessF_natDegree witnessG_natDegree.le
      (fun _ _ ↦ witnessG_eval_ne_zero _) (fun _ _ i ↦ hy_all _ i)
  have hv₂_ker : v₂ ∈ LinearMap.ker (glzKeyEqMatrix 0 1 2 witnessAlpha y).mulVecLin :=
    glzErrorLocatorSolution_mem_ker hE₂.le witnessF_natDegree witnessG_natDegree.le
      (fun _ _ ↦ witnessG_eval_ne_zero _) (fun _ _ i ↦ hy_all _ i)
  have hloc1 : errorLocator witnessAlpha witnessE = (X - 1) * (X - 2) := by
    rw [errorLocator_def, witnessE, Finset.prod_pair (by decide : (0 : Fin 5) ≠ 1)]
    have ha0 : Polynomial.C (witnessAlpha 0) = 1 := by
      simp [witnessAlpha]
    have ha1 : Polynomial.C (witnessAlpha 1) = 2 := by
      simp only [witnessAlpha, Fin.val_one, Nat.reduceAdd, Nat.cast_ofNat]
      exact map_ofNat Polynomial.C 2
    rw [ha0, ha1]
  have hloc2 : errorLocator witnessAlpha E₂ = (X - 1) * (X - 3) := by
    rw [errorLocator_def]
    change ∏ l ∈ ({0, 2} : Finset (Fin 5)), (X - Polynomial.C (witnessAlpha l)) = _
    rw [Finset.prod_pair (by decide : (0 : Fin 5) ≠ 2)]
    have ha0 : Polynomial.C (witnessAlpha 0) = 1 := by
      simp [witnessAlpha]
    have ha2 : Polynomial.C (witnessAlpha 2) = 3 := by
      simp only [witnessAlpha, Fin.val_two, Nat.reduceAdd, Nat.cast_ofNat]
      exact map_ofNat Polynomial.C 3
    rw [ha0, ha2]
  have hpoly1 : (X - 1 : ℚ[X]) * (X - 2) = X ^ 2 - 3 * X + 2 := by ring
  have hpoly2 : (X - 1 : ℚ[X]) * (X - 3) = X ^ 2 - 4 * X + 3 := by ring
  have hc0 : (errorLocator witnessAlpha witnessE).coeff 0 = 2 := by
    rw [hloc1, hpoly1]; simp
  have hc1 : (errorLocator witnessAlpha witnessE).coeff 1 = -3 := by
    rw [hloc1, hpoly1]; simp
  have hd0 : (errorLocator witnessAlpha E₂).coeff 0 = 3 := by
    rw [hloc2, hpoly2]; simp
  have hd1 : (errorLocator witnessAlpha E₂).coeff 1 = -4 := by
    rw [hloc2, hpoly2]; simp
  have hli : LinearIndependent ℚ ![
      (⟨v₁, hv₁_ker⟩ : LinearMap.ker (glzKeyEqMatrix 0 1 2 witnessAlpha y).mulVecLin),
      (⟨v₂, hv₂_ker⟩ : LinearMap.ker (glzKeyEqMatrix 0 1 2 witnessAlpha y).mulVecLin)] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hcoeff0 := congrArg (fun x ↦ x.1 (Sum.inl (0, ⟨0, by omega⟩))) hc
    have hcoeff1 := congrArg (fun x ↦ x.1 (Sum.inl (0, ⟨1, by omega⟩))) hc
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply,
      Submodule.coe_zero, Pi.zero_apply, smul_eq_mul] at hcoeff0 hcoeff1
    have hv1_0 : v₁ (Sum.inl (0, ⟨0, by omega⟩)) = 2 := by
      simp [v₁, glzErrorLocatorSolution_apply_inl, witnessF, hc0]
    have hv1_1 : v₁ (Sum.inl (0, ⟨1, by omega⟩)) = -3 := by
      simp [v₁, glzErrorLocatorSolution_apply_inl, witnessF, hc1]
    have hv2_0 : v₂ (Sum.inl (0, ⟨0, by omega⟩)) = 3 := by
      simp [v₂, glzErrorLocatorSolution_apply_inl, witnessF, hd0]
    have hv2_1 : v₂ (Sum.inl (0, ⟨1, by omega⟩)) = -4 := by
      simp [v₂, glzErrorLocatorSolution_apply_inl, witnessF, hd1]
    rw [hv1_0, hv2_0] at hcoeff0
    rw [hv1_1, hv2_1] at hcoeff1
    intro idx
    fin_cases idx <;>
      · simp only [Fin.zero_eta, Fin.mk_one]
        linarith
  have hcard_le := hli.fintype_card_le_finrank
  simp only [Fintype.card_fin] at hcard_le
  omega

/-- Evaluation points `α_l = l` in `ZMod 5` for `l : Fin 4`. -/
def witnessAlpha5 (l : Fin 4) : ZMod 5 := (l.1 : ZMod 5)

theorem witnessAlpha5_injective : Function.Injective witnessAlpha5 := by
  decide

theorem witnessAlpha5_add_one_ne_zero : ∀ l : Fin 4, witnessAlpha5 l + 1 ≠ 0 := by
  decide

/-- Single-error location set `E₅ = {0} ⊆ Fin 4` (`e = 1`). -/
def witnessE5 : Finset (Fin 4) := {0}

theorem witnessE5_card : witnessE5.card = 1 := by
  decide

theorem five_prime : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Concrete probability bound on `(ZMod 5, n = 2, L = 4, df = 0, dg = 1, e = 1)`:
failure probability is at most `2 / 5` and Algorithm 1 succeeds with probability at least
`3 / 5`. -/
theorem witness_prob_bound_instantiation :
    let _ := five_prime
    let f5 : Fin 2 → (ZMod 5)[X] := ![1, 2]
    let g5 : (ZMod 5)[X] := X + 1
    let _mSpace : MeasurableSpace (witnessE5 → Fin 2 → ZMod 5) := ⊤
    let μ : MeasureTheory.Measure (witnessE5 → Fin 2 → ZMod 5) :=
      MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset (witnessE5 → Fin 2 → ZMod 5))
    (μ {yE | 1 < Module.finrank (ZMod 5)
        (LinearMap.ker (glzKeyEqMatrix 0 1 1 witnessAlpha5
          (glzSpliceY f5 g5 witnessAlpha5 witnessE5 yE)).mulVecLin)}).toReal ≤
        2 / 5 ∧
      3 / 5 ≤
        (μ {yE | glzAlgorithmRecover 0 1 1 witnessAlpha5
          (glzSpliceY f5 g5 witnessAlpha5 witnessE5 yE) = some (f5, g5)}).toReal := by
  let _ := five_prime
  let f5 : Fin 2 → (ZMod 5)[X] := ![1, 2]
  let g5 : (ZMod 5)[X] := X + 1
  have hcop5 : IsTupleCoprime f5 g5 := by
    rw [isTupleCoprime_iff_isCoprime]
    have hne : tupleGcd f5 ≠ 0 := by
      intro h0
      have h1 := (tupleGcd_eq_zero_iff.mp h0) 0
      simp [f5] at h1
    have h0 : tupleGcd f5 ∣ 1 := by
      simpa [f5] using tupleGcd_dvd f5 0
    have h1 : (1 : (ZMod 5)[X]) ∣ tupleGcd f5 := one_dvd _
    rw [Polynomial.eq_of_monic_of_associated (monic_tupleGcd hne) monic_one
      (associated_of_dvd_dvd h0 h1)]
    exact isCoprime_one_left
  have hg5_monic : g5.Monic := monic_X_add_C 1
  have hdg5 : g5.natDegree = 1 := natDegree_X_add_C 1
  have hdf5 : ∀ i : Fin 2, (f5 i).natDegree ≤ 0 := by
    intro i
    fin_cases i <;> simp [f5]
  have hg5_ne : ∀ l : Fin 4, g5.eval (witnessAlpha5 l) ≠ 0 := by
    intro l
    have hev : g5.eval (witnessAlpha5 l) = witnessAlpha5 l + 1 := by simp [g5]
    rw [hev]
    exact witnessAlpha5_add_one_ne_zero l
  have hL : lGLZ 2 0 1 1 ≤ 4 := by
    rw [lGLZ_def]
  have h1 := glz_unique_kernel_prob_bound (by omega : 1 ≤ 2) witnessAlpha5_injective
    hcop5 hg5_monic hdg5 hdf5 witnessE5_card hL hg5_ne
  have h2 := glzAlgorithmRecover_prob_success (by omega : 1 ≤ 2) witnessAlpha5_injective
    hcop5 hg5_monic hdg5 hdf5 witnessE5_card hL hg5_ne
  have hq : (Fintype.card (ZMod 5) : ℝ) = 5 := by
    simp only [ZMod.card, Nat.cast_ofNat]
  have hdeg : ((1 + 1 : ℕ) : ℝ) = 2 := by norm_num
  have h35 : (3 / 5 : ℝ) = 1 - 2 / 5 := by norm_num
  refine ⟨?_, ?_⟩
  · have h1' := h1.1
    rwa [hq, hdeg] at h1'
  · dsimp only at h2 ⊢
    rw [hq, hdeg] at h2
    rw [h35]
    exact h2

end ConcreteWitness

end Papers.arxiv_1907_04401

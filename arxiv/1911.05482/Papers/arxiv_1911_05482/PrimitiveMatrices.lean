module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sylvain Billiard, Maxime Derex,
   Ludovic Maisonneuve, and Thomas Rey, "Convergence of knowledge in a cultural evolution
   model with population structure, random social learning and credibility biases",
   arXiv:1911.05482 (v1), https://arxiv.org/abs/1911.05482. Original paper copyright (c) 2019
   the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.NonnegCyclic
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Stochastic

import PaperLib.LinearAlgebra.Matrix.PerronReducible
import PaperLib.LinearAlgebra.Matrix.Substochastic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Primitive

/-!
# Primitive Matrices, Directed Path Communication, and Stochastic Eigenvalue Simplicity

This file formalizes directed path communication with intermediate vertices, primitive versus
irreducible cyclic matrix examples, the Perron–Frobenius spectral gap of primitive row-stochastic
matrices, and both geometric and algebraic simplicity of the eigenvalue `1` for row-stochastic
matrices satisfying pairwise one-way reachability.

## Main declarations

* `Papers.arxiv_1911_05482.hasPosPathChain`,
  `Papers.arxiv_1911_05482.reachesByPosPath`: positive-product directed walks with `k`
  intermediate vertices (`k + 1` edges) and reachability by such walks, proved equivalent to
  `0 < (A ^ (k + 1)) i j` and `Matrix.HasAccess A i j` for nonnegative matrices
  (`Papers.arxiv_1911_05482.hasPosPathChain_iff_pow_pos`,
  `Papers.arxiv_1911_05482.reachesByPosPath_iff_hasAccess`).
* `Papers.arxiv_1911_05482.communicatesWithIntermediates`: communication from `i` to `j` with
  minimal intermediate count `k`, identified with `Matrix.firstPassageTime A i j - 1`
  (`Papers.arxiv_1911_05482.communicatesWithIntermediates_firstPassageTime_sub_one`,
  `Papers.arxiv_1911_05482.communicatesWithIntermediates_iff_eq_firstPassageTime_sub_one`).
* `Papers.arxiv_1911_05482.setReaches`: subset-to-subset directed reachability `I →^A J`.
* `Papers.arxiv_1911_05482.hasAccess_of_isPrimitive`,
  `Papers.arxiv_1911_05482.exists_communicatesWithIntermediates_le_sub_one`,
  `Papers.arxiv_1911_05482.exists_communicatesWithIntermediates_le`: universal reachability and
  uniform intermediate-vertex bounds `≤ k - 1` (hence `≤ k`) when `A ^ k > 0`.
* `Papers.arxiv_1911_05482.tridiagFourMatrix`, `Papers.arxiv_1911_05482.swapTwoMatrix`: the
  `4 × 4` tridiagonal primitive matrix (`tridiagFourMatrix ^ 3 > 0`) and the `2 × 2` swap matrix
  (`swapTwoMatrix ^ k` alternating between `swapTwoMatrix` and `1`, mutually accessible yet not
  primitive).
* `Papers.arxiv_1911_05482.primitive_stochastic_spectrum`: for a primitive row-stochastic
  matrix `A` on `Fin N` (`0 < N`), `1` is a simple eigenvalue (`A *ᵥ 1 = 1` and
  `A.charpoly.rootMultiplicity 1 = 1`) and every other complex eigenvalue satisfies `‖μ‖ < 1`
  (`A.secondEigenvalueAbs < 1`).
* `Papers.arxiv_1911_05482.mulVec_eq_self_iff_exists_const`,
  `Papers.arxiv_1911_05482.finrank_eigenspace_one_eq_one`,
  `Papers.arxiv_1911_05482.charpoly_rootMultiplicity_one_eq_one`,
  `Papers.arxiv_1911_05482.connected_stochastic_eigenvalue_one`: for a row-stochastic matrix
  `A` on `Fin N` (`0 < N`) such that every pair `(i, j)` satisfies
  `Matrix.HasAccess A i j ∨ Matrix.HasAccess A j i`, `1` has both geometric multiplicity `1`
  (every fixed vector is constant) and algebraic multiplicity `1`.

## Source correspondence

Corresponds to Section 3.1 ("Primitive matrices and their applications", including Definitions
13–14, the worked `4 × 4` and `2 × 2` examples, Proposition 1, and Proposition 2) of
`arXiv:1911.05482v1`.

## Formalization notes

* In bullet 2 of Definition 14, the displayed product over `k` intermediates `i_1, …, i_k` writes
  `∏_{l=1}^k a_{i_l i_{l+1}}` (referencing `i_{k+1}`) in place of `∏_{l=1}^{k-1} a_{i_l i_{l+1}}`
  (compare bullet 1), and excludes only `k - 1` intermediates rather than all `m < k`
  intermediates. `Papers.arxiv_1911_05482.communicatesWithIntermediates` uses the exact
  `(k + 1)`-edge product over `k` intermediates and minimality over all `m < k`, matching
  `Matrix.firstPassageTime A i j - 1`; under `A ^ k > 0` (`k ≥ 1`), every pair then communicates
  with at most `k - 1` (and hence at most `k`) intermediates.
* In the `4 × 4` tridiagonal example, the third row (1-indexed) of `A ^ 3` is printed as
  `(3, 6, 5, 7)`, whereas direct multiplication gives `(3, 6, 7, 5)`
  (`Papers.arxiv_1911_05482.tridiagFourMatrix_pow_three`); all entries remain strictly positive,
  so primitivity of `A` is unaffected.
* In the `2 × 2` swap matrix example, the left-hand side of the piecewise power formula is printed
  as `B = …` for `B ^ k = …` (`Papers.arxiv_1911_05482.swapTwoMatrix_pow`).
-/

@[expose] public section

open scoped BigOperators Matrix
open Polynomial

namespace Papers.arxiv_1911_05482

/-! ### 1. Directed path communication and primitive matrices -/

section PathCommunication

/-- There is a positive-product directed walk from `i` to `j` in `A` passing through `k`
intermediate vertices (`k + 1` directed edges), i.e., vertices `v 0 = i, v 1, …, v k,
v (k + 1) = j` with `0 < ∏ l : Fin (k + 1), A (v l.castSucc) (v l.succ)`. -/
def hasPosPathChain {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) (k : ℕ) : Prop :=
  ∃ v : Fin (k + 2) → Fin N,
    v 0 = i ∧ v (Fin.last (k + 1)) = j ∧ 0 < ∏ l : Fin (k + 1), A (v l.castSucc) (v l.succ)

@[grind =]
lemma hasPosPathChain_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) (k : ℕ) :
    hasPosPathChain A i j k ↔
      ∃ v : Fin (k + 2) → Fin N,
        v 0 = i ∧ v (Fin.last (k + 1)) = j ∧
          0 < ∏ l : Fin (k + 1), A (v l.castSucc) (v l.succ) :=
  Iff.rfl

/-- State `i` communicates with (reaches) `j` through `A` via a positive-product directed walk
with `k ≥ 0` intermediate vertices. -/
def reachesByPosPath {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) : Prop :=
  ∃ k : ℕ, hasPosPathChain A i j k

@[simp, grind =]
lemma reachesByPosPath_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    reachesByPosPath A i j ↔ ∃ k : ℕ, hasPosPathChain A i j k :=
  Iff.rfl

private lemma mul_pos_iff_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 < x * y ↔ 0 < x ∧ 0 < y :=
  ⟨fun h ↦ ⟨lt_of_le_of_ne hx fun h0 ↦ by simp [← h0] at h,
    lt_of_le_of_ne hy fun h0 ↦ by simp [← h0] at h⟩, fun ⟨h1, h2⟩ ↦ mul_pos h1 h2⟩

/-- For an entrywise nonnegative matrix `A`, a positive-product walk from `i` to `j` with `k`
intermediate vertices exists if and only if `(A ^ (k + 1)) i j > 0`. -/
theorem hasPosPathChain_iff_pow_pos {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : ∀ a b, 0 ≤ A a b) (i j : Fin N) (k : ℕ) :
    hasPosPathChain A i j k ↔ 0 < (A ^ (k + 1)) i j := by
  induction k generalizing i j with
  | zero =>
    rw [hasPosPathChain_def, pow_one]
    constructor
    · rintro ⟨v, hv0, hv1, hprod⟩
      rw [Fin.prod_univ_one] at hprod
      have h0 : (0 : Fin 1).castSucc = (0 : Fin 2) := rfl
      have h1 : (0 : Fin 1).succ = Fin.last 1 := rfl
      rwa [h0, h1, hv0, hv1] at hprod
    · intro hij
      refine ⟨fun x ↦ if x = 0 then i else j, rfl, by simp, ?_⟩
      rw [Fin.prod_univ_one]
      simpa [Fin.ext_iff] using hij
  | succ k ih =>
    rw [hasPosPathChain_def, pow_succ A (k + 1), Matrix.mul_apply,
      Finset.sum_pos_iff_of_nonneg fun m _ ↦
        mul_nonneg (Matrix.pow_apply_nonneg hA (k + 1) i m) (hA m j)]
    constructor
    · rintro ⟨v, hv0, hvk, hprod⟩
      rw [Fin.prod_univ_castSucc] at hprod
      set w : Fin (k + 2) → Fin N := fun r ↦ v r.castSucc
      set m : Fin N := v (Fin.last (k + 1)).castSucc
      have hprod_eq :
          ∏ l : Fin (k + 1), A (v l.castSucc.castSucc) (v l.castSucc.succ) =
            ∏ l : Fin (k + 1), A (w l.castSucc) (w l.succ) :=
        Finset.prod_congr rfl fun l _ ↦ by
          have heq : l.castSucc.succ = l.succ.castSucc := by ext; rfl
          rw [heq]
      have hlast : A (v (Fin.last (k + 1)).castSucc) (v (Fin.last (k + 1)).succ) = A m j := by
        rw [Fin.succ_last, hvk]
      rw [hprod_eq, hlast] at hprod
      have hw_nn : 0 ≤ ∏ l : Fin (k + 1), A (w l.castSucc) (w l.succ) :=
        Finset.prod_nonneg fun l _ ↦ hA _ _
      obtain ⟨hw_pos, hmj_pos⟩ := (mul_pos_iff_of_nonneg hw_nn (hA m j)).mp hprod
      have him : 0 < (A ^ (k + 1)) i m := (ih i m).mp ⟨w, hv0, rfl, hw_pos⟩
      exact ⟨m, Finset.mem_univ m, mul_pos him hmj_pos⟩
    · rintro ⟨m, -, hm_pos⟩
      obtain ⟨him, hmj⟩ :=
        (mul_pos_iff_of_nonneg (Matrix.pow_apply_nonneg hA (k + 1) i m) (hA m j)).mp hm_pos
      obtain ⟨w, hw0, hwm, hw_pos⟩ := (ih i m).mpr him
      let v : Fin (k + 3) → Fin N := Fin.snoc (α := fun _ ↦ Fin N) w j
      have hv_cast (r : Fin (k + 2)) : v r.castSucc = w r :=
        Fin.snoc_castSucc (α := fun _ ↦ Fin N) j w r
      have hv_last : v (Fin.last (k + 2)) = j := Fin.snoc_last (α := fun _ ↦ Fin N) j w
      refine ⟨v, ?_, hv_last, ?_⟩
      · exact (hv_cast 0).trans hw0
      · rw [Fin.prod_univ_castSucc]
        have hprod_eq :
            ∏ l : Fin (k + 1), A (v l.castSucc.castSucc) (v l.castSucc.succ) =
              ∏ l : Fin (k + 1), A (w l.castSucc) (w l.succ) :=
          Finset.prod_congr rfl fun l _ ↦ by
            have heq : l.castSucc.succ = l.succ.castSucc := by ext; rfl
            rw [heq, hv_cast, hv_cast]
        have hlast : A (v (Fin.last (k + 1)).castSucc) (v (Fin.last (k + 1)).succ) = A m j := by
          rw [hv_cast, hwm, Fin.succ_last, hv_last]
        rw [hprod_eq, hlast]
        exact mul_pos hw_pos hmj

/-- For an entrywise nonnegative matrix `A`, positive-product path reachability `reachesByPosPath`
coincides with `Matrix.HasAccess`. -/
theorem reachesByPosPath_iff_hasAccess {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : ∀ a b, 0 ≤ A a b) (i j : Fin N) :
    reachesByPosPath A i j ↔ Matrix.HasAccess A i j := by
  rw [reachesByPosPath_def, Matrix.hasAccess_def]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k + 1, by omega, (hasPosPathChain_iff_pow_pos hA i j k).mp hk⟩
  · rintro ⟨m, hm1, hm⟩
    refine ⟨m - 1, (hasPosPathChain_iff_pow_pos hA i j (m - 1)).mpr ?_⟩
    rwa [Nat.sub_add_cancel hm1]

/-- Individual `i` communicates with `j` through `A` with `k` intermediates (minimal intermediate
count `k`, corresponding to `k + 1` directed edges) if there is a positive-product walk with `k`
intermediates and no positive-product walk with strictly fewer than `k` intermediates. -/
def communicatesWithIntermediates {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) (k : ℕ) :
    Prop :=
  hasPosPathChain A i j k ∧ ∀ m < k, ¬ hasPosPathChain A i j m

@[grind =]
lemma communicatesWithIntermediates_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N)
    (k : ℕ) :
    communicatesWithIntermediates A i j k ↔
      hasPosPathChain A i j k ∧ ∀ m < k, ¬ hasPosPathChain A i j m :=
  Iff.rfl

/-- The minimal number of intermediates from `i` to `j` is unique whenever it exists. -/
theorem communicatesWithIntermediates_unique {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {i j : Fin N} {k₁ k₂ : ℕ} (h₁ : communicatesWithIntermediates A i j k₁)
    (h₂ : communicatesWithIntermediates A i j k₂) : k₁ = k₂ := by
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact (h₂.2 k₁ hlt h₁.1).elim
  · rfl
  · exact (h₁.2 k₂ hgt h₂.1).elim

/-- For an entrywise nonnegative matrix `A`, whenever `i` accesses `j`, `i` communicates with `j`
with `Matrix.firstPassageTime A i j - 1` intermediates. -/
theorem communicatesWithIntermediates_firstPassageTime_sub_one {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : ∀ a b, 0 ≤ A a b) {i j : Fin N}
    (hacc : Matrix.HasAccess A i j) :
    communicatesWithIntermediates A i j (Matrix.firstPassageTime A i j - 1) := by
  have ht1 : 1 ≤ Matrix.firstPassageTime A i j := Matrix.one_le_firstPassageTime hacc
  refine ⟨(hasPosPathChain_iff_pow_pos hA i j _).mpr ?_, fun m hm hchain ↦ ?_⟩
  · rw [Nat.sub_add_cancel ht1]
    exact Matrix.pow_firstPassageTime_pos hacc
  · have hpos : 0 < (A ^ (m + 1)) i j := (hasPosPathChain_iff_pow_pos hA i j m).mp hchain
    have hle : Matrix.firstPassageTime A i j ≤ m + 1 :=
      Matrix.firstPassageTime_le_of_pow_pos (by omega) hpos
    omega

/-- For an entrywise nonnegative matrix `A` with `Matrix.HasAccess A i j`, `i` communicates with
`j` with `k` intermediates if and only if `k = Matrix.firstPassageTime A i j - 1`. -/
theorem communicatesWithIntermediates_iff_eq_firstPassageTime_sub_one {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : ∀ a b, 0 ≤ A a b) {i j : Fin N}
    (hacc : Matrix.HasAccess A i j) (k : ℕ) :
    communicatesWithIntermediates A i j k ↔ k = Matrix.firstPassageTime A i j - 1 :=
  ⟨fun hk ↦ communicatesWithIntermediates_unique hk
    (communicatesWithIntermediates_firstPassageTime_sub_one hA hacc),
    fun hk ↦ hk ▸ communicatesWithIntermediates_firstPassageTime_sub_one hA hacc⟩

/-- Subset `I` communicates with subset `J` through `A` (`I →^A J`) if some `i ∈ I` has
positive-length access to some `j ∈ J` in `A`. -/
def setReaches {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (I J : Set (Fin N)) : Prop :=
  ∃ i ∈ I, ∃ j ∈ J, Matrix.HasAccess A i j

@[simp, grind =]
lemma setReaches_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (I J : Set (Fin N)) :
    setReaches A I J ↔ ∃ i ∈ I, ∃ j ∈ J, Matrix.HasAccess A i j :=
  Iff.rfl

/-- Every pair of states has positive-length access in a primitive matrix. -/
theorem hasAccess_of_isPrimitive {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsPrimitive) (i j : Fin N) : Matrix.HasAccess A i j :=
  hA.isIrreducible.hasAccess i j

/-- Every pair of states communicates via a positive-product directed walk in a primitive matrix. -/
theorem reachesByPosPath_of_isPrimitive {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsPrimitive) (i j : Fin N) : reachesByPosPath A i j :=
  (reachesByPosPath_iff_hasAccess hA.nonneg i j).mpr (hasAccess_of_isPrimitive hA i j)

/-- If `A` is entrywise nonnegative and `A ^ k` (`k ≥ 1`) has strictly positive entries, then
every pair `(i, j)` communicates with at most `k - 1` intermediates. -/
theorem exists_communicatesWithIntermediates_le_sub_one {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : ∀ a b, 0 ≤ A a b) {k : ℕ} (hk1 : 1 ≤ k) (hk : ∀ i j, 0 < (A ^ k) i j) (i j : Fin N) :
    ∃ m ≤ k - 1, communicatesWithIntermediates A i j m := by
  have hacc : Matrix.HasAccess A i j := ⟨k, hk1, hk i j⟩
  have hle : Matrix.firstPassageTime A i j ≤ k := Matrix.firstPassageTime_le_of_pow_pos hk1 (hk i j)
  exact ⟨Matrix.firstPassageTime A i j - 1, by omega,
    communicatesWithIntermediates_firstPassageTime_sub_one hA hacc⟩

/-- If `A` is entrywise nonnegative and `A ^ k` (`k ≥ 1`) has strictly positive entries, then
every pair `(i, j)` communicates with at most `k` intermediates. -/
theorem exists_communicatesWithIntermediates_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : ∀ a b, 0 ≤ A a b) {k : ℕ} (hk1 : 1 ≤ k) (hk : ∀ i j, 0 < (A ^ k) i j) (i j : Fin N) :
    ∃ m ≤ k, communicatesWithIntermediates A i j m := by
  obtain ⟨m, hm, hcomm⟩ := exists_communicatesWithIntermediates_le_sub_one hA hk1 hk i j
  exact ⟨m, hm.trans (Nat.sub_le k 1), hcomm⟩

end PathCommunication

/-! ### 2. Worked `4 × 4` primitive and `2 × 2` non-primitive examples -/

section Examples

/-- The `4 × 4` tridiagonal example matrix
`[[1, 1, 0, 0], [1, 1, 1, 0], [0, 1, 1, 1], [0, 0, 1, 1]]`. -/
def tridiagFourMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![1, 1, 0, 0], ![1, 1, 1, 0], ![0, 1, 1, 1], ![0, 0, 1, 1]]

lemma tridiagFourMatrix_def :
    tridiagFourMatrix =
      Matrix.of ![![1, 1, 0, 0], ![1, 1, 1, 0], ![0, 1, 1, 1], ![0, 0, 1, 1]] :=
  rfl

/-- Every entry of `tridiagFourMatrix` is nonnegative. -/
theorem tridiagFourMatrix_nonneg (i j : Fin 4) : 0 ≤ tridiagFourMatrix i j := by
  fin_cases i <;> fin_cases j <;> norm_num [tridiagFourMatrix]

/-- Exact cube of `tridiagFourMatrix`:
`[[4, 5, 3, 1], [5, 7, 6, 3], [3, 6, 7, 5], [1, 3, 5, 4]]`. -/
theorem tridiagFourMatrix_pow_three :
    tridiagFourMatrix ^ 3 =
      (Matrix.of ![![4, 5, 3, 1], ![5, 7, 6, 3], ![3, 6, 7, 5], ![1, 3, 5, 4]] :
        Matrix (Fin 4) (Fin 4) ℝ) := by
  have h : tridiagFourMatrix ^ 3 = tridiagFourMatrix * (tridiagFourMatrix * tridiagFourMatrix) :=
    pow_three tridiagFourMatrix
  rw [h]
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> norm_num [tridiagFourMatrix]

/-- Every entry of `tridiagFourMatrix ^ 3` is strictly positive. -/
theorem tridiagFourMatrix_pow_three_pos (i j : Fin 4) : 0 < (tridiagFourMatrix ^ 3) i j := by
  have h := congrFun (congrFun tridiagFourMatrix_pow_three i) j
  rw [h]
  fin_cases i <;> fin_cases j <;> norm_num

/-- The `4 × 4` tridiagonal matrix `tridiagFourMatrix` is primitive. -/
theorem isPrimitive_tridiagFourMatrix : tridiagFourMatrix.IsPrimitive :=
  ⟨tridiagFourMatrix_nonneg, 3, by omega, tridiagFourMatrix_pow_three_pos⟩

/-- Every pair of states in `tridiagFourMatrix` communicates with at most `2` intermediates. -/
theorem tridiagFourMatrix_communicates_le_two (i j : Fin 4) :
    ∃ m ≤ 2, communicatesWithIntermediates tridiagFourMatrix i j m :=
  exists_communicatesWithIntermediates_le_sub_one tridiagFourMatrix_nonneg (by omega)
    tridiagFourMatrix_pow_three_pos i j

/-- Every pair of states in `tridiagFourMatrix` communicates with at most `3` intermediates. -/
theorem tridiagFourMatrix_communicates_le_three (i j : Fin 4) :
    ∃ m ≤ 3, communicatesWithIntermediates tridiagFourMatrix i j m :=
  exists_communicatesWithIntermediates_le tridiagFourMatrix_nonneg (by omega)
    tridiagFourMatrix_pow_three_pos i j

/-- The `2 × 2` swap matrix `[[0, 1], [1, 0]]`, whose two states communicate mutually while no
power is entrywise strictly positive. -/
def swapTwoMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, 1], ![1, 0]]

lemma swapTwoMatrix_def :
    swapTwoMatrix = Matrix.of ![![0, 1], ![1, 0]] :=
  rfl

/-- State `0` accesses state `1` in `swapTwoMatrix`. -/
theorem hasAccess_swapTwoMatrix_zero_one : Matrix.HasAccess swapTwoMatrix 0 1 :=
  Matrix.hasAccess_of_pos (by norm_num [swapTwoMatrix])

/-- State `1` accesses state `0` in `swapTwoMatrix`. -/
theorem hasAccess_swapTwoMatrix_one_zero : Matrix.HasAccess swapTwoMatrix 1 0 :=
  Matrix.hasAccess_of_pos (by norm_num [swapTwoMatrix])

private lemma swapTwoMatrix_mul_self : swapTwoMatrix * swapTwoMatrix = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> norm_num [swapTwoMatrix, Matrix.one_apply]

/-- For all `k : ℕ`, `swapTwoMatrix ^ k` equals `swapTwoMatrix` when `k` is odd and `1` when `k`
is even. -/
theorem swapTwoMatrix_pow (k : ℕ) :
    swapTwoMatrix ^ k = if Odd k then swapTwoMatrix else 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih]
    by_cases hk : Odd k
    · have hk1 : ¬ Odd (k + 1) := Nat.odd_add_one.not.mpr (not_not.mpr hk)
      simp only [hk, hk1, ↓reduceIte, swapTwoMatrix_mul_self]
    · have hk1 : Odd (k + 1) := Nat.odd_add_one.mpr hk
      simp only [hk, hk1, ↓reduceIte, Matrix.one_mul]

/-- The `2 × 2` swap matrix `swapTwoMatrix` is not primitive. -/
theorem not_isPrimitive_swapTwoMatrix : ¬ swapTwoMatrix.IsPrimitive := by
  rintro ⟨-, k, -, hk⟩
  by_cases hodd : Odd k
  · have h00 := hk 0 0
    simp only [swapTwoMatrix_pow, hodd, ↓reduceIte] at h00
    norm_num [swapTwoMatrix] at h00
  · have h01 := hk 0 1
    simp only [swapTwoMatrix_pow, hodd, ↓reduceIte] at h01
    norm_num [Matrix.one_apply] at h01

end Examples

/-! ### 3. Spectrum of primitive row-stochastic matrices -/

section PrimitiveStochastic

/-- For a row-stochastic matrix `A` on `Fin N` (`0 < N`), `1` belongs to the complex spectrum of
`A.map Complex.ofReal`. -/
theorem mem_spectrum_one_of_mem_rowStochastic {N : ℕ} (hN : 0 < N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hsto : A ∈ Matrix.rowStochastic ℝ (Fin N)) :
    (1 : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) := by
  rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
  refine ⟨1, fun h ↦ one_ne_zero (congrFun h ⟨0, hN⟩), ?_⟩
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.one_apply, mul_one, Pi.smul_apply,
    one_smul, ← Complex.ofReal_sum, Matrix.sum_row_of_mem_rowStochastic hsto i, Complex.ofReal_one]

/-- For a primitive row-stochastic matrix `A` on `Fin N` (`0 < N`), `1` has algebraic
multiplicity `1` as a root of `A.charpoly`. -/
theorem rootMultiplicity_one_of_isPrimitive {N : ℕ} (hN : 0 < N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hsto : A ∈ Matrix.rowStochastic ℝ (Fin N))
    (hprim : A.IsPrimitive) : A.charpoly.rootMultiplicity 1 = 1 := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  exact hprim.isIrreducible.rootMultiplicity_charpoly_eq_one (v := 1) (fun _ ↦ zero_lt_one)
    (by simpa using Matrix.one_vecMul_of_mem_rowStochastic hsto)

/-- Every complex eigenvalue `μ ≠ 1` of a primitive row-stochastic matrix has modulus strictly
less than `1`. -/
theorem norm_lt_one_of_mem_spectrum_of_isPrimitive {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hsto : A ∈ Matrix.rowStochastic ℝ (Fin N)) (hprim : A.IsPrimitive) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (A.map Complex.ofReal)) (hne : μ ≠ 1) : ‖μ‖ < 1 :=
  hprim.norm_lt_of_mem_spectrum (v := 1) (r := 1) (fun _ ↦ zero_lt_one)
    (by simpa using Matrix.one_vecMul_of_mem_rowStochastic hsto) hμ (by simpa using hne)

/-- Every primitive row-stochastic matrix `A` satisfies `A.secondEigenvalueAbs < 1`. -/
theorem secondEigenvalueAbs_lt_one_of_mem_rowStochastic_of_isPrimitive {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hsto : A ∈ Matrix.rowStochastic ℝ (Fin N))
    (hprim : A.IsPrimitive) : A.secondEigenvalueAbs < 1 :=
  Matrix.secondEigenvalueAbs_lt_one_of_isPrimitive
    ((ProbabilityTheory.isStochasticMatrix_iff_mem_rowStochastic A).mpr hsto) hprim

/-- Spectral theorem for primitive row-stochastic matrices on `Fin N` (`0 < N`): `1` is a simple
eigenvalue (`A *ᵥ 1 = 1`, `(1 : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal)`, and
`A.charpoly.rootMultiplicity 1 = 1`) and all other complex eigenvalues satisfy `‖μ‖ < 1`
(`A.secondEigenvalueAbs < 1`). -/
theorem primitive_stochastic_spectrum {N : ℕ} (hN : 0 < N) {A : Matrix (Fin N) (Fin N) ℝ}
    (hsto : A ∈ Matrix.rowStochastic ℝ (Fin N)) (hprim : A.IsPrimitive) :
    A *ᵥ 1 = 1 ∧
      (1 : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) ∧
      A.charpoly.rootMultiplicity 1 = 1 ∧
      (∀ μ ∈ spectrum ℂ (A.map Complex.ofReal), μ ≠ 1 → ‖μ‖ < 1) ∧
      A.secondEigenvalueAbs < 1 :=
  ⟨Matrix.one_vecMul_of_mem_rowStochastic hsto,
    mem_spectrum_one_of_mem_rowStochastic hN hsto,
    rootMultiplicity_one_of_isPrimitive hN hsto hprim,
    fun _ hμ hne ↦ norm_lt_one_of_mem_spectrum_of_isPrimitive hsto hprim hμ hne,
    secondEigenvalueAbs_lt_one_of_mem_rowStochastic_of_isPrimitive hsto hprim⟩

end PrimitiveStochastic

/-! ### 4. Pairwise-communicating row-stochastic matrices and simplicity of eigenvalue `1` -/

section ConnectedStochastic

private lemma pow_mulVec_eq_of_mulVec_eq {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} {x : Fin N → ℝ}
    (hx : A *ᵥ x = x) (n : ℕ) : (A ^ n) *ᵥ x = x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, hx]

private lemma eq_min_of_hasAccess {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hsto : A ∈ Matrix.rowStochastic ℝ (Fin N)) {x : Fin N → ℝ} (hx : A *ᵥ x = x)
    {m : ℝ} (hmin : ∀ k, m ≤ x k) {i j : Fin N} (hi : x i = m)
    (hij : Matrix.HasAccess A i j) : x j = m := by
  obtain ⟨n, -, hn_pos⟩ := hij
  have hsto_n : A ^ n ∈ Matrix.rowStochastic ℝ (Fin N) := Submonoid.pow_mem _ hsto n
  have hxn : ((A ^ n) *ᵥ x) i = m := by rw [pow_mulVec_eq_of_mulVec_eq hx n, hi]
  have hsum0 : ∑ k : Fin N, (A ^ n) i k * (x k - m) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      Matrix.sum_row_of_mem_rowStochastic hsto_n i, one_mul]
    simp only [Matrix.mulVec, dotProduct] at hxn
    linarith
  have hterm0 : (A ^ n) i j * (x j - m) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      mul_nonneg (Matrix.nonneg_of_mem_rowStochastic hsto_n) (sub_nonneg.mpr (hmin k))).mp
      hsum0 j (Finset.mem_univ j)
  linarith [(mul_eq_zero.mp hterm0).resolve_left hn_pos.ne']

/-- For a row-stochastic matrix `A` whose states are pairwise comparable under `Matrix.HasAccess`,
the fixed vectors `A *ᵥ x = x` are precisely the constant vectors. -/
theorem mulVec_eq_self_iff_exists_const {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hsto : A ∈ Matrix.rowStochastic ℝ (Fin N))
    (hconn : ∀ i j : Fin N, Matrix.HasAccess A i j ∨ Matrix.HasAccess A j i)
    (x : Fin N → ℝ) : A *ᵥ x = x ↔ ∃ c : ℝ, x = fun _ ↦ c := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos N with rfl | hN
    · exact ⟨0, Subsingleton.elim _ _⟩
    · have huniv : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
      obtain ⟨i₀, -, hmin⟩ := Finset.exists_min_image Finset.univ x huniv
      obtain ⟨i₁, -, hmax⟩ := Finset.exists_max_image Finset.univ x huniv
      have hneg : A *ᵥ (-x) = -x := by rw [Matrix.mulVec_neg, hx]
      have hmin_neg : ∀ k : Fin N, -x i₁ ≤ (-x) k := fun k ↦
        neg_le_neg (hmax k (Finset.mem_univ k))
      have heq : x i₀ = x i₁ := by
        rcases hconn i₀ i₁ with h01 | h10
        · exact (eq_min_of_hasAccess hsto hx (fun k ↦ hmin k (Finset.mem_univ k)) rfl h01).symm
        · have h := eq_min_of_hasAccess hsto hneg hmin_neg rfl h10
          linarith [show (-x) i₀ = -x i₀ from rfl]
      refine ⟨x i₀, funext fun k ↦ le_antisymm ?_ (hmin k (Finset.mem_univ k))⟩
      exact (hmax k (Finset.mem_univ k)).trans_eq heq.symm
  · rintro ⟨c, rfl⟩
    have hc1 : (fun _ : Fin N ↦ c) = c • (1 : Fin N → ℝ) := by ext; simp
    rw [hc1, Matrix.mulVec_smul, Matrix.one_vecMul_of_mem_rowStochastic hsto]

/-- For a row-stochastic matrix `A` on `Fin N` (`0 < N`) whose states are pairwise comparable
under `Matrix.HasAccess`, the `1`-eigenspace of `A` has dimension `1` (geometric multiplicity
`1`). -/
theorem finrank_eigenspace_one_eq_one {N : ℕ} (hN : 0 < N) {A : Matrix (Fin N) (Fin N) ℝ}
    (hsto : A ∈ Matrix.rowStochastic ℝ (Fin N))
    (hconn : ∀ i j : Fin N, Matrix.HasAccess A i j ∨ Matrix.HasAccess A j i) :
    Module.finrank ℝ (Module.End.eigenspace A.mulVecLin 1) = 1 := by
  have hc1 (c : ℝ) : (fun _ : Fin N ↦ c) = c • (1 : Fin N → ℝ) := by ext; simp
  have heq : Module.End.eigenspace A.mulVecLin 1 = Submodule.span ℝ {(1 : Fin N → ℝ)} := by
    ext x
    rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply, one_smul,
      mulVec_eq_self_iff_exists_const hsto hconn, Submodule.mem_span_singleton]
    exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, (hc1 c).symm.trans hc.symm⟩,
      fun ⟨c, hc⟩ ↦ ⟨c, hc.symm.trans (hc1 c).symm⟩⟩
  rw [heq]
  exact finrank_span_singleton (fun h ↦ one_ne_zero (congrFun h ⟨0, hN⟩))

/-- For a row-stochastic matrix `A` on `Fin N` (`0 < N`) whose states are pairwise comparable
under `Matrix.HasAccess`, `1` has algebraic multiplicity `1` as a root of `A.charpoly`. -/
theorem charpoly_rootMultiplicity_one_eq_one {N : ℕ} (hN : 0 < N) {A : Matrix (Fin N) (Fin N) ℝ}
    (hsto : A ∈ Matrix.rowStochastic ℝ (Fin N))
    (hconn : ∀ i j : Fin N, Matrix.HasAccess A i j ∨ Matrix.HasAccess A j i) :
    A.charpoly.rootMultiplicity 1 = 1 := by
  classical
  have hA : ∀ a b : Fin N, 0 ≤ A a b := fun _ _ ↦ Matrix.nonneg_of_mem_rowStochastic hsto
  let reach : Fin N → Finset (Fin N) :=
    fun i ↦ Finset.univ.filter fun j ↦ j = i ∨ Matrix.HasAccess A i j
  have hmem (i j : Fin N) : j ∈ reach i ↔ j = i ∨ Matrix.HasAccess A i j := by simp [reach]
  obtain ⟨i₀, -, hmin⟩ := Finset.exists_min_image Finset.univ (fun i ↦ (reach i).card)
    ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  have hret : ∀ j : Fin N, Matrix.HasAccess A i₀ j → Matrix.HasAccess A j i₀ := fun j hij ↦ by
    have hsub : reach j ⊆ reach i₀ := fun k hk ↦ (hmem i₀ k).mpr <| by
      rcases (hmem j k).mp hk with rfl | hjk
      · exact Or.inr hij
      · exact Or.inr (hij.trans hA hjk)
    have heq : reach j = reach i₀ :=
      Finset.eq_of_subset_of_card_le hsub (hmin j (Finset.mem_univ j))
    have hback : i₀ ∈ reach j := by rw [heq]; exact (hmem i₀ i₀).mpr (Or.inl rfl)
    rcases (hmem j i₀).mp hback with rfl | hji
    · exact hij
    · exact hji
  have hex_pos : ∃ k : Fin N, 0 < A i₀ k := by
    by_contra! hle
    have h0 : ∀ k : Fin N, A i₀ k = 0 := fun k ↦ le_antisymm (hle k) (hA i₀ k)
    have hsum := Matrix.sum_row_of_mem_rowStochastic hsto i₀
    simp [h0] at hsum
  obtain ⟨k₀, hk₀⟩ := hex_pos
  have hi₀_self : Matrix.HasAccess A i₀ i₀ :=
    (Matrix.hasAccess_of_pos hk₀).trans hA (hret k₀ (Matrix.hasAccess_of_pos hk₀))
  set C : Set (Fin N) := Matrix.communicatingClass A i₀
  have hC_iff (j : Fin N) : j ∈ C ↔ Matrix.HasAccess A i₀ j := by
    rw [Matrix.mem_communicatingClass_iff, Matrix.communicates_def]
    exact ⟨And.left, fun h ↦ ⟨h, hret j h⟩⟩
  have hi₀C : i₀ ∈ C := (hC_iff i₀).mpr hi₀_self
  have hC : Matrix.IsCommunicatingClass A C :=
    Matrix.isCommunicatingClass_communicatingClass hA hi₀_self
  have hout : ∀ i ∈ C, ∀ j ∉ C, A i j = 0 := fun i hi j hj ↦ by
    refine le_antisymm (le_of_not_gt fun hpos ↦ ?_) (hA i j)
    exact hj ((hC_iff j).mpr (((hC_iff i).mp hi).trans hA (Matrix.hasAccess_of_pos hpos)))
  have _ : Nonempty C := ⟨⟨i₀, hi₀C⟩⟩
  have hirrC : (Matrix.submatrixClass A C).IsIrreducible :=
    Matrix.isIrreducible_submatrixClass hA hC
  have hC_one : Matrix.submatrixClass A C *ᵥ (1 : C → ℝ) = (1 : ℝ) • (1 : C → ℝ) := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Pi.smul_apply, one_smul]
    have hmap : ∑ j : C, Matrix.submatrixClass A C i j =
        ∑ j ∈ (Finset.univ : Finset C).map ⟨Subtype.val, Subtype.coe_injective⟩, A i.1 j := by
      rw [Finset.sum_map]; rfl
    rw [hmap, Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦
      hout i.1 i.2 j fun hjC ↦ hj (Finset.mem_map.mpr ⟨⟨j, hjC⟩, Finset.mem_univ _, rfl⟩)]
    exact Matrix.sum_row_of_mem_rowStochastic hsto i.1
  have hrmC : (Matrix.submatrixClass A C).charpoly.rootMultiplicity 1 = 1 :=
    hirrC.rootMultiplicity_charpoly_eq_one (fun _ ↦ zero_lt_one) hC_one
  have hsub : A.IsRowSubstochastic := Matrix.IsRowSubstochastic.of_mem_rowStochastic hsto
  have hreach_compl :
      ∀ i ∈ (Cᶜ : Set (Fin N)), ∃ j ∉ (Cᶜ : Set (Fin N)),
        Relation.ReflTransGen A.supportDigraph.Adj i j := fun i hi ↦ by
    have hnot : ¬ Matrix.HasAccess A i₀ i := fun h ↦ hi ((hC_iff i).mpr h)
    have hii₀ : Matrix.HasAccess A i i₀ := (hconn i₀ i).resolve_left hnot
    obtain ⟨m, hm1, hm⟩ := hii₀
    have htg := (Matrix.transGen_supportDigraph_iff_exists_pow_pos hA i i₀).mpr ⟨m, hm1, hm⟩
    exact ⟨i₀, fun h ↦ h hi₀C, htg.to_reflTransGen⟩
  have hρ_lt : Matrix.perronRoot (Matrix.submatrixClass A (Cᶜ : Set (Fin N))) < 1 :=
    Matrix.perronRoot_submatrixClass_lt_one_of_forall_reaches_compl hsub Cᶜ hreach_compl
  have hunit : IsUnit ((1 : Matrix (Cᶜ : Set (Fin N)) (Cᶜ : Set (Fin N)) ℝ) -
      Matrix.submatrixClass A (Cᶜ : Set (Fin N))) :=
    Matrix.isUnit_one_sub_of_perronRoot_lt_one hρ_lt
  have heval_ne : (Matrix.submatrixClass A (Cᶜ : Set (Fin N))).charpoly.eval 1 ≠ 0 := by
    rw [Matrix.eval_charpoly]
    have hsc : Matrix.scalar (Cᶜ : Set (Fin N)) (1 : ℝ) = 1 := by simp
    rw [hsc]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hunit |>.ne_zero
  have hrmCc : (Matrix.submatrixClass A (Cᶜ : Set (Fin N))).charpoly.rootMultiplicity 1 = 0 :=
    Polynomial.rootMultiplicity_eq_zero heval_ne
  let e : C ⊕ (Cᶜ : Set (Fin N)) ≃ Fin N := Equiv.Set.sumCompl C
  have hreindex : Matrix.reindex e.symm e.symm A =
      Matrix.fromBlocks (Matrix.submatrixClass A C) 0
        (Matrix.of fun (i : (Cᶜ : Set (Fin N))) (j : C) ↦ A i.1 j.1)
        (Matrix.submatrixClass A (Cᶜ : Set (Fin N))) := by
    ext (i | i) (j | j)
    · rfl
    · exact hout i.1 i.2 j.1 j.2
    · rfl
    · rfl
  have hchar : A.charpoly =
      (Matrix.submatrixClass A C).charpoly *
        (Matrix.submatrixClass A (Cᶜ : Set (Fin N))).charpoly := by
    rw [← Matrix.charpoly_reindex e.symm A, hreindex, Matrix.charpoly_fromBlocks_zero₁₂]
  rw [hchar, Polynomial.rootMultiplicity_mul
    (mul_ne_zero (Matrix.charpoly_monic _).ne_zero (Matrix.charpoly_monic _).ne_zero),
    hrmC, hrmCc]

/-- Complex characteristic polynomial form: for a row-stochastic matrix `A` on `Fin N` (`0 < N`)
whose states are pairwise comparable under `Matrix.HasAccess`, `1` has algebraic multiplicity `1`
as a root of `(A.map Complex.ofReal).charpoly`. -/
theorem charpoly_map_ofReal_rootMultiplicity_one_eq_one {N : ℕ} (hN : 0 < N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hsto : A ∈ Matrix.rowStochastic ℝ (Fin N))
    (hconn : ∀ i j : Fin N, Matrix.HasAccess A i j ∨ Matrix.HasAccess A j i) :
    (A.map Complex.ofReal).charpoly.rootMultiplicity 1 = 1 := by
  rw [show (A.map Complex.ofReal).charpoly = A.charpoly.map Complex.ofRealHom from
      Matrix.charpoly_map A Complex.ofRealHom,
    ← map_one Complex.ofRealHom,
    ← Polynomial.eq_rootMultiplicity_map Complex.ofReal_injective 1]
  exact charpoly_rootMultiplicity_one_eq_one hN hsto hconn

/-- Combined eigenvalue-`1` simplicity theorem for a pairwise-communicating row-stochastic matrix
`A` on `Fin N` (`0 < N`): `1` belongs to both the real and complex spectra of `A` and has both
geometric multiplicity `1` and algebraic multiplicity `1`. -/
theorem connected_stochastic_eigenvalue_one {N : ℕ} (hN : 0 < N) {A : Matrix (Fin N) (Fin N) ℝ}
    (hsto : A ∈ Matrix.rowStochastic ℝ (Fin N))
    (hconn : ∀ i j : Fin N, Matrix.HasAccess A i j ∨ Matrix.HasAccess A j i) :
    (1 : ℝ) ∈ spectrum ℝ A ∧
      (1 : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) ∧
      Module.finrank ℝ (Module.End.eigenspace A.mulVecLin 1) = 1 ∧
      A.charpoly.rootMultiplicity 1 = 1 ∧
      (A.map Complex.ofReal).charpoly.rootMultiplicity 1 = 1 := by
  have hspecR : (1 : ℝ) ∈ spectrum ℝ A := by
    rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
    exact ⟨1, fun h ↦ one_ne_zero (congrFun h ⟨0, hN⟩),
      by simpa using Matrix.one_vecMul_of_mem_rowStochastic hsto⟩
  exact ⟨hspecR, mem_spectrum_one_of_mem_rowStochastic hN hsto,
    finrank_eigenspace_one_eq_one hN hsto hconn,
    charpoly_rootMultiplicity_one_eq_one hN hsto hconn,
    charpoly_map_ofReal_rootMultiplicity_one_eq_one hN hsto hconn⟩

end ConnectedStochastic

end Papers.arxiv_1911_05482

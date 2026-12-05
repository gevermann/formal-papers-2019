module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alberto Roverato and Robert Castelo, "Path Weights in Concentration Graphs", arXiv:1907.05781v2,
https://arxiv.org/abs/1907.05781 (Biometrika, 107:705-722, 2020, DOI: 10.1093/biomet/asaa010).
Original paper copyright (c) 2019–2020 Alberto Roverato and Robert Castelo, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Walk.Chord
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Submatrices, Partial Covariances, Scaled Matrices, and Graph Path Utilities

This module establishes the foundational matrix and graph infrastructure for path weights in
concentration graphs (Sections 2, 3, and 4 of Roverato and Castelo, `arXiv:1907.05781v2`).

## Main declarations

### Block and submatrix infrastructure
- `sumComplEquiv`, `disjointUnionEquiv`: equivalences decomposing `V` into `A ⊕ Aᶜ` and
  `A ∪ B` into `A ⊕ B` for disjoint finite subsets.
- `principalSubmatrix`, `blockSubmatrix`: principal and rectangular submatrices indexed by finite
  subsets of a vertex set `V`.
- `partialCov`, `partialCovEntry`: the partial covariance matrix
  `S_{AA·B} = S_{AA} - S_{AB} S_{BB}⁻¹ S_{BA}` and its entrywise formula.
- `posDef_partialCov`, `det_principalSubmatrix_union`,
  `partialCov_compl_eq_inv_principalSubmatrix`, `inv_principalSubmatrix_eq_partialCov_compl`,
  `partialCovEntry_compl_self`, `partialCovEntry_self_pos`,
  `det_principalSubmatrix_eq_det_compl_div_det_inv`, `det_partialCov_compl_sub`:
  Schur-complement, block-inversion, and determinant identities for positive-definite matrices.

### Concentration graph adaptation and path utilities
- `IsAdaptedTo`: a matrix `K` is adapted to a simple graph `G` when every nonzero off-diagonal
  entry corresponds to an edge of `G`.
- `vertexFinset`, `edgeFinset`: vertex and edge `Finset`s of a walk.
- `pathInduceEquiv`: equivalence between paths in `G` whose vertices lie in `A` and paths in the
  induced subgraph `G.induce A`.
- `isChordless_iff_unique_in_vertexFinset`: a path `p` between `x` and `y` is chordless if and
  only if it is the unique path between `x` and `y` supported in its vertex set.

### Scaled matrices and inflation factors
- `corrMatrix`: the correlation matrix `Ω = diag(S)^{-1/2} S diag(S)^{-1/2}`.
- `partialCorrEntry`, `partialCorrMatrix`: partial correlations `ρ_{uv·B}` and the zero-diagonal
  partial correlation matrix `R`.
- `inflatedCorrMatrix`: the inflated correlation matrix `Ω^V = (I - R)⁻¹`.
- `inflationFactor`, `inflationFactorCompl`: the generalized inflation factor
  `IF_A^B = det(S_{AA}) det(S_{BB}) / det(S_{A ∪ B, A ∪ B})` and `IF_A = IF_A^{Aᶜ}`.

## Source correspondence

- Section 2: `principalSubmatrix`, `blockSubmatrix`, `partialCov`, `partialCovEntry`,
  `IsAdaptedTo`, `vertexFinset`, `edgeFinset`, `pathInduceEquiv`.
- Section 3 (Eq. (3)): `inflationFactor`, `inflationFactorCompl`, `one_le_inflationFactor`.
- Section 4 (Eq. (9)): `corrMatrix`, `partialCorrEntry`, `partialCorrMatrix`,
  `inflatedCorrMatrix`, `one_sub_partialCorrMatrix_eq`, `inflatedCorrMatrix_eq`.
- Section 5: `isChordless_iff_unique_in_vertexFinset`.
-/

public section

open Matrix
open scoped Matrix

namespace Papers.arxiv_1907_05781

/-! ### Subset Equivalences -/

section SumComplEquiv

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Equivalence partitioning `V` into a finite subset `A` and its complement `Aᶜ`. -/
def sumComplEquiv (A : Finset V) : A ⊕ (Aᶜ : Finset V) ≃ V where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun v := if hv : v ∈ A then Sum.inl ⟨v, hv⟩ else Sum.inr ⟨v, Finset.mem_compl.mpr hv⟩
  left_inv x := by
    cases x with
    | inl a => simp [a.2]
    | inr a =>
      have ha : a.1 ∉ A := Finset.mem_compl.mp a.2
      simp [ha]
  right_inv v := by
    by_cases hv : v ∈ A <;> simp [hv]

@[scoped simp, scoped grind =]
theorem sumComplEquiv_apply_inl (A : Finset V) (a : A) :
    sumComplEquiv A (Sum.inl a) = a.1 := by rfl

@[scoped simp, scoped grind =]
theorem sumComplEquiv_apply_inr (A : Finset V) (a : (Aᶜ : Finset V)) :
    sumComplEquiv A (Sum.inr a) = a.1 := by rfl

@[scoped simp, scoped grind =]
theorem sumComplEquiv_symm_apply_of_mem (A : Finset V) {v : V} (hv : v ∈ A) :
    (sumComplEquiv A).symm v = Sum.inl ⟨v, hv⟩ := by
  simp [sumComplEquiv, hv]

@[scoped simp, scoped grind =]
theorem sumComplEquiv_symm_apply_of_notMem (A : Finset V) {v : V} (hv : v ∉ A) :
    (sumComplEquiv A).symm v = Sum.inr ⟨v, Finset.mem_compl.mpr hv⟩ := by
  simp [sumComplEquiv, hv]

end SumComplEquiv

section DisjointUnionEquiv

variable {V : Type*} [DecidableEq V]

/-- Equivalence partitioning a disjoint union `A ∪ B` of finite subsets into `A ⊕ B`. -/
def disjointUnionEquiv {A B : Finset V} (hAB : Disjoint A B) : A ⊕ B ≃ (A ∪ B : Finset V) where
  toFun := Sum.elim (fun a ↦ ⟨a.1, Finset.mem_union_left B a.2⟩)
    (fun b ↦ ⟨b.1, Finset.mem_union_right A b.2⟩)
  invFun x :=
    if hx : x.1 ∈ A then Sum.inl ⟨x.1, hx⟩
    else Sum.inr ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hx⟩
  left_inv x := by
    cases x with
    | inl a => simp [a.2]
    | inr b =>
      have hb : b.1 ∉ A := Finset.disjoint_right.mp hAB b.2
      simp [hb]
  right_inv x := by
    by_cases hx : x.1 ∈ A <;> simp [hx]

@[scoped simp, scoped grind =]
theorem disjointUnionEquiv_apply_inl {A B : Finset V} (hAB : Disjoint A B) (a : A) :
    (disjointUnionEquiv hAB (Sum.inl a) : V) = a.1 := by rfl

@[scoped simp, scoped grind =]
theorem disjointUnionEquiv_apply_inr {A B : Finset V} (hAB : Disjoint A B) (b : B) :
    (disjointUnionEquiv hAB (Sum.inr b) : V) = b.1 := by rfl

@[scoped simp, scoped grind =]
theorem disjointUnionEquiv_symm_apply_of_mem_left {A B : Finset V} (hAB : Disjoint A B)
    (x : (A ∪ B : Finset V)) (hx : x.1 ∈ A) :
    (disjointUnionEquiv hAB).symm x = Sum.inl ⟨x.1, hx⟩ := by
  simp [disjointUnionEquiv, hx]

@[scoped simp, scoped grind =]
theorem disjointUnionEquiv_symm_apply_of_notMem_left {A B : Finset V} (hAB : Disjoint A B)
    (x : (A ∪ B : Finset V)) (hx : x.1 ∉ A) :
    (disjointUnionEquiv hAB).symm x = Sum.inr ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hx⟩ := by
  simp [disjointUnionEquiv, hx]

end DisjointUnionEquiv

/-! ### Principal and Rectangular Submatrices -/

section SubmatrixBasic

variable {V R : Type*}

/-- The principal submatrix `M_{AA}` of `M` indexed by a finite subset `A ⊆ V`. -/
def principalSubmatrix (M : Matrix V V R) (A : Finset V) : Matrix A A R :=
  M.submatrix Subtype.val Subtype.val

/-- The rectangular block submatrix `M_{AB}` of `M` with rows in `A` and columns in `B`. -/
def blockSubmatrix (M : Matrix V V R) (A B : Finset V) : Matrix A B R :=
  M.submatrix Subtype.val Subtype.val

/-- Definitional expansion of `principalSubmatrix`. -/
theorem principalSubmatrix_def (M : Matrix V V R) (A : Finset V) :
    principalSubmatrix M A = M.submatrix Subtype.val Subtype.val := by rfl

/-- Definitional expansion of `blockSubmatrix`. -/
theorem blockSubmatrix_def (M : Matrix V V R) (A B : Finset V) :
    blockSubmatrix M A B = M.submatrix Subtype.val Subtype.val := by rfl

@[scoped simp, scoped grind =]
theorem principalSubmatrix_apply (M : Matrix V V R) (A : Finset V) (i j : A) :
    principalSubmatrix M A i j = M i.1 j.1 := by rfl

@[scoped simp, scoped grind =]
theorem blockSubmatrix_apply (M : Matrix V V R) (A B : Finset V) (i : A) (j : B) :
    blockSubmatrix M A B i j = M i.1 j.1 := by rfl

@[scoped simp, scoped grind =]
theorem blockSubmatrix_self (M : Matrix V V R) (A : Finset V) :
    blockSubmatrix M A A = principalSubmatrix M A := by rfl

/-- The transpose of a rectangular block submatrix `M_{AB}` is `(Mᵀ)_{BA}`. -/
@[scoped simp, scoped grind =]
theorem blockSubmatrix_transpose (M : Matrix V V R) (A B : Finset V) :
    (blockSubmatrix M A B)ᵀ = blockSubmatrix Mᵀ B A := by rfl

/-- The conjugate transpose of a rectangular block submatrix `M_{AB}` is `(Mᴴ)_{BA}`. -/
@[scoped simp, scoped grind =]
theorem blockSubmatrix_conjTranspose [Star R] (M : Matrix V V R) (A B : Finset V) :
    (blockSubmatrix M A B)ᴴ = blockSubmatrix Mᴴ B A := by rfl

/-- Every principal submatrix of a symmetric matrix is symmetric. -/
theorem isSymm_principalSubmatrix {M : Matrix V V R} (hM : M.IsSymm) (A : Finset V) :
    (principalSubmatrix M A).IsSymm := by
  ext i j
  exact congrFun (congrFun hM i.1) j.1

/-- Every principal submatrix of a Hermitian matrix is Hermitian. -/
theorem isHermitian_principalSubmatrix [Star R] {M : Matrix V V R}
    (hM : M.IsHermitian) (A : Finset V) :
    (principalSubmatrix M A).IsHermitian :=
  hM.submatrix Subtype.val

/-- Every principal submatrix of a positive-definite matrix is positive definite. -/
theorem posDef_principalSubmatrix [Ring R] [PartialOrder R] [StarRing R]
    {M : Matrix V V R} (hM : M.PosDef) (A : Finset V) :
    (principalSubmatrix M A).PosDef :=
  hM.submatrix Subtype.val_injective

end SubmatrixBasic

section SubmatrixDet

variable {V R : Type*} [DecidableEq V] [CommRing R]

/-- The determinant of the empty principal submatrix is `1`. -/
@[scoped simp, scoped grind =]
theorem det_principalSubmatrix_empty (M : Matrix V V R) :
    (principalSubmatrix M ∅).det = 1 :=
  det_isEmpty

/-- The determinant of the full principal submatrix on `Finset.univ` equals `M.det`. -/
@[scoped simp, scoped grind =]
theorem det_principalSubmatrix_univ [Fintype V] (M : Matrix V V R) :
    (principalSubmatrix M Finset.univ).det = M.det := by
  let e : (Finset.univ : Finset V) ≃ V := Equiv.subtypeUnivEquiv Finset.mem_univ
  have h := det_submatrix_equiv_self e M
  exact h

/-- The determinant of a `1 × 1` principal submatrix on `{v}` equals the diagonal entry `M v v`. -/
@[scoped grind =]
theorem det_principalSubmatrix_singleton (M : Matrix V V R) (v : V) :
    (principalSubmatrix M {v}).det = M v v := by
  let _ : Unique ({v} : Finset V) :=
    { default := ⟨v, Finset.mem_singleton_self v⟩
      uniq := fun ⟨x, hx⟩ ↦ Subtype.ext (Finset.mem_singleton.mp hx) }
  rw [det_unique]
  exact principalSubmatrix_apply M {v} default default

/-- The determinant of a `2 × 2` principal submatrix on `{u, v}` with `u ≠ v` equals
`M u u * M v v - M u v * M v u`. -/
theorem det_principalSubmatrix_pair (M : Matrix V V R) {u v : V} (huv : u ≠ v) :
    (principalSubmatrix M {u, v}).det = M u u * M v v - M u v * M v u := by
  let e : Fin 2 ≃ ({u, v} : Finset V) :=
    { toFun := fun i ↦
        if i = 0 then ⟨u, Finset.mem_insert_self u {v}⟩
        else ⟨v, Finset.mem_insert_of_mem (Finset.mem_singleton_self v)⟩
      invFun := fun x ↦ if x.1 = u then 0 else 1
      left_inv := fun i ↦ by
        fin_cases i
        · simp
        · simp [huv.symm]
      right_inv := fun ⟨x, hx⟩ ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · simp
        · have hxv : x = v := Finset.mem_singleton.mp hx'
          subst hxv
          simp [huv.symm] }
  rw [← det_submatrix_equiv_self e (principalSubmatrix M {u, v}), det_fin_two]
  simp [e, principalSubmatrix_apply]

/-- Every principal minor of a real positive-definite matrix is strictly positive. -/
theorem det_principalSubmatrix_pos {M : Matrix V V ℝ} (hM : M.PosDef) (A : Finset V) :
    0 < (principalSubmatrix M A).det :=
  (posDef_principalSubmatrix hM A).det_pos

end SubmatrixDet

/-! ### Partial Covariance Matrix and Schur Complements -/

section PartialCovNoFintype

variable {V : Type*} [DecidableEq V]

/-- The partial covariance matrix `S_{AA·B} = S_{AA} - S_{AB} S_{BB}⁻¹ S_{BA}` of `A` adjusted
for `B`. -/
noncomputable def partialCov (S : Matrix V V ℝ) (A B : Finset V) : Matrix A A ℝ :=
  principalSubmatrix S A -
    blockSubmatrix S A B * (principalSubmatrix S B)⁻¹ * blockSubmatrix S B A

/-- Definitional expansion of `Matrix.partialCov`. -/
theorem partialCov_def (S : Matrix V V ℝ) (A B : Finset V) :
    partialCov S A B =
      principalSubmatrix S A -
        blockSubmatrix S A B * (principalSubmatrix S B)⁻¹ * blockSubmatrix S B A := by rfl

/-- The `(u, v)` entry `σ_{uv·B}` of the partial covariance adjusted for `B`. -/
noncomputable def partialCovEntry (S : Matrix V V ℝ) (B : Finset V) (u v : V) : ℝ :=
  S u v - (fun b : B ↦ S u b.1) ⬝ᵥ ((principalSubmatrix S B)⁻¹ *ᵥ (fun b : B ↦ S b.1 v))

/-- Definitional expansion of `partialCovEntry`. -/
theorem partialCovEntry_def (S : Matrix V V ℝ) (B : Finset V) (u v : V) :
    partialCovEntry S B u v =
      S u v - (fun b : B ↦ S u b.1) ⬝ᵥ ((principalSubmatrix S B)⁻¹ *ᵥ (fun b : B ↦ S b.1 v)) := by
  rfl

@[scoped simp, scoped grind =]
theorem partialCov_apply (S : Matrix V V ℝ) (A B : Finset V) (u v : A) :
    partialCov S A B u v = partialCovEntry S B u.1 v.1 := by
  simp only [partialCov_def, partialCovEntry_def, Matrix.sub_apply, principalSubmatrix_apply,
    Matrix.mul_apply, blockSubmatrix_apply, dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul,
    mul_assoc]
  rw [Finset.sum_comm]

@[scoped simp, scoped grind =]
theorem partialCov_empty (S : Matrix V V ℝ) (A : Finset V) :
    partialCov S A ∅ = principalSubmatrix S A := by
  ext u v
  simp [partialCov_apply, partialCovEntry_def, dotProduct]

@[scoped simp, scoped grind =]
theorem partialCovEntry_empty (S : Matrix V V ℝ) (u v : V) :
    partialCovEntry S ∅ u v = S u v := by
  simp [partialCovEntry_def, dotProduct]

/-- Restricting the partial covariance matrix `S_{AA·B}` to a subset `P ⊆ A` (reindexed to `P`)
recovers `S_{PP·B}`. -/
theorem principalSubmatrix_partialCov_eq (S : Matrix V V ℝ) {P A : Finset V}
    (hPA : P ⊆ A) (B : Finset V) :
    (partialCov S A B).submatrix (fun p : P ↦ (⟨p.1, hPA p.2⟩ : A))
        (fun p : P ↦ (⟨p.1, hPA p.2⟩ : A)) =
      partialCov S P B := by
  ext p q
  simp [partialCov_apply]

/-- Block decomposition of `S_{A ∪ B, A ∪ B}` along `disjointUnionEquiv hAB` for a
Hermitian matrix `S`. -/
private lemma principalSubmatrix_union_fromBlocks {S : Matrix V V ℝ} (hS : S.IsHermitian)
    {A B : Finset V} (hAB : Disjoint A B) :
    (principalSubmatrix S (A ∪ B)).submatrix
        (disjointUnionEquiv hAB) (disjointUnionEquiv hAB) =
      fromBlocks (principalSubmatrix S A) (blockSubmatrix S A B)
        (blockSubmatrix S A B)ᴴ (principalSubmatrix S B) := by
  ext (i | i) (j | j) <;>
    simp [principalSubmatrix_apply, blockSubmatrix_apply,
      show S i.1 j.1 = S j.1 i.1 from by simpa using congrFun (congrFun hS j.1) i.1]

/-- The partial covariance matrix `S_{AA·B}` of a positive-definite matrix `S` is positive definite
whenever `A` and `B` are disjoint. -/
theorem posDef_partialCov {S : Matrix V V ℝ} (hS : S.PosDef) {A B : Finset V}
    (hAB : Disjoint A B) : (partialCov S A B).PosDef := by
  have hB : (principalSubmatrix S B).PosDef := posDef_principalSubmatrix hS B
  have hABpos : (principalSubmatrix S (A ∪ B)).PosDef := posDef_principalSubmatrix hS (A ∪ B)
  have hblk_pos :
      (fromBlocks (principalSubmatrix S A) (blockSubmatrix S A B)
        (blockSubmatrix S A B)ᴴ (principalSubmatrix S B)).PosDef := by
    rw [← principalSubmatrix_union_fromBlocks hS.isHermitian hAB]
    exact hABpos.submatrix (disjointUnionEquiv hAB).injective
  let : Invertible (principalSubmatrix S B) := hB.isUnit.invertible
  have hsym : (blockSubmatrix S A B)ᴴ = blockSubmatrix S B A := by
    ext b a
    simp [conjTranspose_apply, blockSubmatrix_apply,
      show S a.1 b.1 = S b.1 a.1 from by simpa using congrFun (congrFun hS.isHermitian b.1) a.1]
  have hpsd : (partialCov S A B).PosSemidef := by
    rw [partialCov_def, ← hsym]
    exact (PosDef.fromBlocks₂₂ (principalSubmatrix S A) (blockSubmatrix S A B) hB).mp
      hblk_pos.posSemidef
  have hdet_eq : (fromBlocks (principalSubmatrix S A) (blockSubmatrix S A B)
      (blockSubmatrix S A B)ᴴ (principalSubmatrix S B)).det =
      (principalSubmatrix S B).det * (partialCov S A B).det := by
    rw [det_fromBlocks₂₂, invOf_eq_nonsing_inv, hsym, ← partialCov_def]
  have hdet_ne : (partialCov S A B).det ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hdet_eq
    exact hblk_pos.det_pos.ne' hdet_eq
  exact hpsd.posDef_iff_det_ne_zero.mpr hdet_ne

/-- Schur determinant identity `det(S_{A ∪ B, A ∪ B}) = det(S_{AA·B}) * det(S_{BB})` for disjoint
subsets `A` and `B` of a positive-definite matrix `S`. -/
theorem det_principalSubmatrix_union {S : Matrix V V ℝ} (hS : S.PosDef)
    {A B : Finset V} (hAB : Disjoint A B) :
    (principalSubmatrix S (A ∪ B)).det =
      (partialCov S A B).det * (principalSubmatrix S B).det := by
  have hB : (principalSubmatrix S B).PosDef := posDef_principalSubmatrix hS B
  let : Invertible (principalSubmatrix S B) := hB.isUnit.invertible
  have hsym : (blockSubmatrix S A B)ᴴ = blockSubmatrix S B A := by
    ext b a
    simp [conjTranspose_apply, blockSubmatrix_apply,
      show S a.1 b.1 = S b.1 a.1 from by simpa using congrFun (congrFun hS.isHermitian b.1) a.1]
  rw [← det_submatrix_equiv_self (disjointUnionEquiv hAB)
      (principalSubmatrix S (A ∪ B)),
    principalSubmatrix_union_fromBlocks hS.isHermitian hAB, det_fromBlocks₂₂,
    invOf_eq_nonsing_inv, hsym, ← partialCov_def, mul_comm]

/-- Symmetric Schur determinant identity `det(S_{A ∪ B, A ∪ B}) = det(S_{BB·A}) * det(S_{AA})`. -/
theorem det_principalSubmatrix_union_comm {S : Matrix V V ℝ} (hS : S.PosDef)
    {A B : Finset V} (hAB : Disjoint A B) :
    (principalSubmatrix S (A ∪ B)).det =
      (partialCov S B A).det * (principalSubmatrix S A).det := by
  rw [Finset.union_comm]
  exact det_principalSubmatrix_union hS hAB.symm

/-- For a positive-definite matrix `S` and `v ∉ B`, the partial variance `σ_{vv·B}` is strictly
positive. -/
theorem partialCovEntry_self_pos {S : Matrix V V ℝ} (hS : S.PosDef) {B : Finset V}
    {v : V} (hv : v ∉ B) : 0 < partialCovEntry S B v v := by
  have hdisj : Disjoint ({v} : Finset V) B := Finset.disjoint_singleton_left.mpr hv
  have hpos := (posDef_partialCov hS hdisj).diag_pos (i := ⟨v, Finset.mem_singleton_self v⟩)
  simpa [partialCov_apply] using hpos

end PartialCovNoFintype

section PartialCov

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Block decomposition of `S` along `sumComplEquiv A` for a Hermitian matrix `S`. -/
private lemma submatrix_sumComplEquiv_fromBlocks {S : Matrix V V ℝ} (hS : S.IsHermitian)
    (A : Finset V) :
    S.submatrix (sumComplEquiv A) (sumComplEquiv A) =
      fromBlocks (principalSubmatrix S A) (blockSubmatrix S A Aᶜ)
        (blockSubmatrix S A Aᶜ)ᴴ (principalSubmatrix S Aᶜ) := by
  ext (i | i) (j | j) <;>
    simp [principalSubmatrix_apply, blockSubmatrix_apply,
      show S i.1 j.1 = S j.1 i.1 from by simpa using congrFun (congrFun hS j.1) i.1]

/-- Block inversion identity `S_{AA·Aᶜ} = ((S⁻¹)_{AA})⁻¹` for a positive-definite matrix `S`. -/
theorem partialCov_compl_eq_inv_principalSubmatrix {S : Matrix V V ℝ} (hS : S.PosDef)
    (A : Finset V) :
    partialCov S A Aᶜ = (principalSubmatrix S⁻¹ A)⁻¹ := by
  have hAc : (principalSubmatrix S Aᶜ).PosDef := posDef_principalSubmatrix hS Aᶜ
  have hP : (partialCov S A Aᶜ).PosDef := posDef_partialCov hS disjoint_compl_right
  have hsym : (blockSubmatrix S A Aᶜ)ᴴ = blockSubmatrix S Aᶜ A := by
    ext b a
    simp [conjTranspose_apply, blockSubmatrix_apply,
      show S a.1 b.1 = S b.1 a.1 from by simpa using congrFun (congrFun hS.isHermitian b.1) a.1]
  have hblk_eq :
      S.submatrix (sumComplEquiv A) (sumComplEquiv A) =
        fromBlocks (principalSubmatrix S A) (blockSubmatrix S A Aᶜ)
          (blockSubmatrix S Aᶜ A) (principalSubmatrix S Aᶜ) := by
    rw [submatrix_sumComplEquiv_fromBlocks hS.isHermitian A, hsym]
  let : Invertible (principalSubmatrix S Aᶜ) := hAc.isUnit.invertible
  let : Invertible (principalSubmatrix S A -
      blockSubmatrix S A Aᶜ * ⅟(principalSubmatrix S Aᶜ) * blockSubmatrix S Aᶜ A) := by
    rw [invOf_eq_nonsing_inv, ← partialCov_def]
    exact hP.isUnit.invertible
  let : Invertible (fromBlocks (principalSubmatrix S A) (blockSubmatrix S A Aᶜ)
      (blockSubmatrix S Aᶜ A) (principalSubmatrix S Aᶜ)) :=
    fromBlocks₂₂Invertible _ _ _ _
  have hinv_blk :
      (S⁻¹).submatrix (sumComplEquiv A) (sumComplEquiv A) =
        ⅟(fromBlocks (principalSubmatrix S A) (blockSubmatrix S A Aᶜ)
          (blockSubmatrix S Aᶜ A) (principalSubmatrix S Aᶜ)) := by
    rw [← inv_submatrix_equiv, hblk_eq, invOf_eq_nonsing_inv]
  have h11 : principalSubmatrix S⁻¹ A = (partialCov S A Aᶜ)⁻¹ := by
    ext i j
    have hij := congrFun (congrFun hinv_blk (Sum.inl i)) (Sum.inl j)
    rw [invOf_fromBlocks₂₂_eq] at hij
    simpa [principalSubmatrix_apply, invOf_eq_nonsing_inv, partialCov_def] using hij
  rw [h11]
  let : Invertible (partialCov S A Aᶜ) := hP.isUnit.invertible
  exact (Matrix.inv_inv_of_invertible (partialCov S A Aᶜ)).symm

/-- Dual block inversion identity `(S_{AA})⁻¹ = (S⁻¹)_{AA·Aᶜ}` for a positive-definite
matrix `S`. -/
theorem inv_principalSubmatrix_eq_partialCov_compl {S : Matrix V V ℝ} (hS : S.PosDef)
    (A : Finset V) :
    (principalSubmatrix S A)⁻¹ = partialCov S⁻¹ A Aᶜ := by
  have hinv : S⁻¹.PosDef := hS.inv
  let : Invertible S := hS.isUnit.invertible
  have h := partialCov_compl_eq_inv_principalSubmatrix hinv A
  rw [Matrix.inv_inv_of_invertible] at h
  exact h.symm

/-- For a positive-definite matrix `S`, the partial variance of `v` given all other variables equals
the reciprocal diagonal concentration entry: `σ_{vv·{v}ᶜ} = (S⁻¹ v v)⁻¹`. -/
theorem partialCovEntry_compl_self {S : Matrix V V ℝ} (hS : S.PosDef) (v : V) :
    partialCovEntry S ({v}ᶜ : Finset V) v v = (S⁻¹ v v)⁻¹ := by
  have h := partialCov_compl_eq_inv_principalSubmatrix hS ({v} : Finset V)
  have hv : v ∈ ({v} : Finset V) := Finset.mem_singleton_self v
  let _ : Subsingleton ({v} : Finset V) :=
    ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext ((Finset.mem_singleton.mp ha).trans
      (Finset.mem_singleton.mp hb).symm)⟩
  have hij := congrFun (congrFun h ⟨v, hv⟩) ⟨v, hv⟩
  rw [partialCov_apply, inv_subsingleton, diagonal_apply_eq] at hij
  simpa [principalSubmatrix_apply, Ring.inverse_eq_inv'] using hij

/-- Complementary minor identity `det(S_{AA}) = det((S⁻¹)_{AᶜAᶜ}) / det(S⁻¹)` for a
positive-definite matrix `S`. -/
theorem det_principalSubmatrix_eq_det_compl_div_det_inv {S : Matrix V V ℝ}
    (hS : S.PosDef) (A : Finset V) :
    (principalSubmatrix S A).det =
      (principalSubmatrix S⁻¹ Aᶜ).det / S⁻¹.det := by
  have hinv : S⁻¹.PosDef := hS.inv
  have hunion : A ∪ Aᶜ = Finset.univ := Finset.union_compl A
  have hdet_inv : S⁻¹.det =
      (partialCov S⁻¹ A Aᶜ).det * (principalSubmatrix S⁻¹ Aᶜ).det := by
    have h := det_principalSubmatrix_union hinv (A := A) (B := Aᶜ) disjoint_compl_right
    rwa [hunion, det_principalSubmatrix_univ] at h
  have hcov : (partialCov S⁻¹ A Aᶜ).det = ((principalSubmatrix S A).det)⁻¹ := by
    rw [← inv_principalSubmatrix_eq_partialCov_compl hS A, det_nonsing_inv, Ring.inverse_eq_inv']
  have hApos : (principalSubmatrix S A).det ≠ 0 := (det_principalSubmatrix_pos hS A).ne'
  have hinv_ne : S⁻¹.det ≠ 0 := hinv.det_pos.ne'
  rw [hcov] at hdet_inv
  rw [eq_div_iff hinv_ne, hdet_inv]
  field_simp [hApos]

/-- Conditional complementary minor identity: for `P ⊆ A` and positive-definite `S`,
`det(S_{PP·Aᶜ}) = det((S⁻¹)_{A \ P, A \ P}) / det((S⁻¹)_{AA})`. -/
theorem det_partialCov_compl_sub {S : Matrix V V ℝ} (hS : S.PosDef)
    {P A : Finset V} (hPA : P ⊆ A) :
    (partialCov S P Aᶜ).det =
      (principalSubmatrix S⁻¹ (A \ P)).det / (principalSubmatrix S⁻¹ A).det := by
  have hM : (partialCov S A Aᶜ).PosDef := posDef_partialCov hS disjoint_compl_right
  let PA : Finset A := P.subtype (· ∈ A)
  have hdet_rel := det_principalSubmatrix_eq_det_compl_div_det_inv hM PA
  let eP : P ≃ PA :=
    { toFun := fun p ↦ ⟨⟨p.1, hPA p.2⟩, Finset.mem_subtype.mpr p.2⟩
      invFun := fun q ↦ ⟨q.1.1, Finset.mem_subtype.mp q.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hsubP : (principalSubmatrix (partialCov S A Aᶜ) PA).submatrix eP eP =
      partialCov S P Aᶜ := by
    ext p q
    simp [principalSubmatrix_apply, partialCov_apply, eP]
  have hdetP : (principalSubmatrix (partialCov S A Aᶜ) PA).det =
      (partialCov S P Aᶜ).det := by
    rw [← hsubP, det_submatrix_equiv_self]
  have hMinv : (partialCov S A Aᶜ)⁻¹ = principalSubmatrix S⁻¹ A := by
    rw [partialCov_compl_eq_inv_principalSubmatrix hS A]
    let : Invertible (principalSubmatrix S⁻¹ A) :=
      (posDef_principalSubmatrix hS.inv A).isUnit.invertible
    exact Matrix.inv_inv_of_invertible (principalSubmatrix S⁻¹ A)
  let eDiff : (A \ P : Finset V) ≃ (PAᶜ : Finset A) :=
    { toFun := fun x ↦
        ⟨⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩,
          Finset.mem_compl.mpr (by simp [PA, (Finset.mem_sdiff.mp x.2).2])⟩
      invFun := fun y ↦
        ⟨y.1.1, Finset.mem_sdiff.mpr ⟨y.1.2, by
          intro hp
          exact Finset.mem_compl.mp y.2 (Finset.mem_subtype.mpr hp)⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hsubDiff :
      (principalSubmatrix (partialCov S A Aᶜ)⁻¹ PAᶜ).submatrix eDiff eDiff =
        principalSubmatrix S⁻¹ (A \ P) := by
    ext x y
    simp [principalSubmatrix_apply, hMinv, eDiff]
  have hdetDiff : (principalSubmatrix (partialCov S A Aᶜ)⁻¹ PAᶜ).det =
      (principalSubmatrix S⁻¹ (A \ P)).det := by
    rw [← hsubDiff, det_submatrix_equiv_self]
  rw [hdetP, hdetDiff, hMinv] at hdet_rel
  exact hdet_rel

end PartialCov

/-! ### Concentration Graph Adaptation -/

section Adapted

variable {V R : Type*}

/-- A square matrix `K` is adapted to a simple graph `G` when every nonzero off-diagonal entry
corresponds to an edge of `G`. -/
def IsAdaptedTo [Zero R] (K : Matrix V V R) (G : SimpleGraph V) : Prop :=
  ∀ ⦃u v : V⦄, u ≠ v → K u v ≠ 0 → G.Adj u v

/-- Definitional characterization of `IsAdaptedTo`. -/
theorem isAdaptedTo_def [Zero R] (K : Matrix V V R) (G : SimpleGraph V) :
    IsAdaptedTo K G ↔ ∀ ⦃u v : V⦄, u ≠ v → K u v ≠ 0 → G.Adj u v := Iff.rfl

/-- An off-diagonal nonzero entry of a matrix adapted to `G` joins adjacent vertices in `G`. -/
theorem IsAdaptedTo.adj_of_ne_zero [Zero R] {K : Matrix V V R} {G : SimpleGraph V}
    (hK : IsAdaptedTo K G) {u v : V} (huv : u ≠ v) (h : K u v ≠ 0) : G.Adj u v :=
  hK huv h

/-- Non-adjacent distinct vertices have zero off-diagonal entry in any matrix adapted to `G`. -/
theorem IsAdaptedTo.apply_eq_zero_of_not_adj [Zero R] {K : Matrix V V R} {G : SimpleGraph V}
    (hK : IsAdaptedTo K G) {u v : V} (huv : u ≠ v) (h : ¬G.Adj u v) : K u v = 0 := by
  by_contra hne
  exact h (hK huv hne)

/-- If `K` is adapted to `G`, then every principal submatrix `K_{AA}` is adapted to the induced
subgraph `G[A]`. -/
theorem IsAdaptedTo.principalSubmatrix [Zero R] {K : Matrix V V R} {G : SimpleGraph V}
    (hK : IsAdaptedTo K G) (A : Finset V) :
    IsAdaptedTo (principalSubmatrix K A) (G.induce (A : Set V)) := by
  intro u v huv hne
  exact hK (fun h ↦ huv (Subtype.ext h)) hne

/-- Two-sided diagonal scaling preserves adaptation to a graph `G`. -/
theorem IsAdaptedTo.diagonal_mul_mul_diagonal [Fintype V] [DecidableEq V]
    [NonUnitalNonAssocSemiring R] {K : Matrix V V R} {G : SimpleGraph V}
    (hK : IsAdaptedTo K G) (d₁ d₂ : V → R) :
    IsAdaptedTo (diagonal d₁ * K * diagonal d₂) G := by
  intro u v huv hne
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at hne
  have hKuv : K u v ≠ 0 := by
    intro h0
    simp [h0] at hne
  exact hK huv hKuv

end Adapted

/-! ### Graph Path Utilities and Chordless Path Characterization -/

section WalkFinsets

open SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {x y : V}

/-- The finite set of vertices visited by a walk `p`. -/
def vertexFinset (p : G.Walk x y) : Finset V :=
  p.support.toFinset

/-- The finite set of edges traversed by a walk `p`. -/
def edgeFinset (p : G.Walk x y) : Finset (Sym2 V) :=
  p.edges.toFinset

/-- Definitional expansion of `vertexFinset`. -/
theorem vertexFinset_def (p : G.Walk x y) :
    vertexFinset p = p.support.toFinset := by rfl

/-- Definitional expansion of `edgeFinset`. -/
theorem edgeFinset_def (p : G.Walk x y) :
    edgeFinset p = p.edges.toFinset := by rfl

@[scoped simp, scoped grind =]
theorem mem_vertexFinset {p : G.Walk x y} {v : V} :
    v ∈ vertexFinset p ↔ v ∈ p.support :=
  List.mem_toFinset

@[scoped simp, scoped grind =]
theorem mem_edgeFinset {p : G.Walk x y} {e : Sym2 V} :
    e ∈ edgeFinset p ↔ e ∈ p.edges :=
  List.mem_toFinset

/-- The start vertex of a walk belongs to `vertexFinset p`. -/
theorem start_mem_vertexFinset (p : G.Walk x y) : x ∈ vertexFinset p :=
  mem_vertexFinset.mpr p.start_mem_support

/-- The end vertex of a walk belongs to `vertexFinset p`. -/
theorem end_mem_vertexFinset (p : G.Walk x y) : y ∈ vertexFinset p :=
  mem_vertexFinset.mpr p.end_mem_support

/-- The vertex set of a path has cardinality `p.length + 1`. -/
theorem vertexFinset_card_eq_length_add_one {p : G.Walk x y} (hp : p.IsPath) :
    (vertexFinset p).card = p.length + 1 := by
  rw [vertexFinset_def, List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support]

/-- The edge set of a path has cardinality `p.length`. -/
theorem edgeFinset_card_eq_length {p : G.Walk x y} (hp : p.IsPath) :
    (edgeFinset p).card = p.length := by
  rw [edgeFinset_def, List.toFinset_card_of_nodup hp.isTrail.edges_nodup, Walk.length_edges]

/-- Equivalence between paths in `G` whose vertices lie in `A` and paths in the induced subgraph
`G.induce A`. -/
def pathInduceEquiv (G : SimpleGraph V) (A : Finset V) (x y : A) :
    {p : G.Path x.1 y.1 // vertexFinset p.1 ⊆ A} ≃ (G.induce (A : Set V)).Path x y where
  toFun p :=
    let hw : ∀ v ∈ p.1.1.support, v ∈ (A : Set V) :=
      fun v hv ↦ p.2 (mem_vertexFinset.mpr hv)
    let w : (G.induce (A : Set V)).Walk x y := p.1.1.induce (A : Set V) hw
    ⟨w, by
      have hmap : w.map (Embedding.induce (A : Set V)).toHom = p.1.1 :=
        Walk.map_induce p.1.1 hw
      exact (Walk.isPath_map_iff_of_injective Subtype.val_injective).mp (hmap ▸ p.1.2)⟩
  invFun q :=
    ⟨Path.mapEmbedding (Embedding.induce (A : Set V)) q, by
      intro v hv
      rw [mem_vertexFinset] at hv
      have hv' : v ∈ (q.1.map (Embedding.induce (A : Set V)).toHom).support := hv
      rw [Walk.support_map, List.mem_map] at hv'
      obtain ⟨a, _, rfl⟩ := hv'
      exact a.2⟩
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    exact Walk.map_induce p.1.1 _
  right_inv q := by
    apply Subtype.ext
    apply Walk.map_injective_of_injective (f := (Embedding.induce (A : Set V)).toHom)
      Subtype.val_injective
    exact Walk.map_induce _ _

@[scoped simp, scoped grind =]
theorem pathInduceEquiv_symm_apply_val (G : SimpleGraph V) (A : Finset V) (x y : A)
    (q : (G.induce (A : Set V)).Path x y) :
    ((pathInduceEquiv G A x y).symm q).1.1 = q.1.map (Embedding.induce (A : Set V)).toHom := by rfl

@[scoped simp, scoped grind =]
theorem map_pathInduceEquiv (G : SimpleGraph V) (A : Finset V) (x y : A)
    (p : {p : G.Path x.1 y.1 // vertexFinset p.1 ⊆ A}) :
    ((pathInduceEquiv G A x y p).1).map (Embedding.induce (A : Set V)).toHom = p.1.1 :=
  Walk.map_induce p.1.1 _

/-- A path `p` between `x` and `y` in `G` is chordless if and only if `p` is the unique path
between `x` and `y` whose vertices are contained in `vertexFinset p`. -/
theorem isChordless_iff_unique_in_vertexFinset (p : G.Path x y) :
    p.1.IsChordless ↔ ∀ q : G.Path x y, vertexFinset q.1 ⊆ vertexFinset p.1 → q = p := by
  constructor
  · intro hch q hsub
    apply Subtype.ext
    have hverts : ∀ k ≤ p.1.length, k ≤ q.1.length ∧ q.1.getVert k = p.1.getVert k := by
      intro k
      induction k using Nat.strongRecOn with
      | ind k ih =>
        intro hk
        cases k with
        | zero => exact ⟨Nat.zero_le _, by simp⟩
        | succ k =>
          have hk' : k ≤ p.1.length := Nat.le_of_succ_le hk
          obtain ⟨hkq, hgetk⟩ := ih k (Nat.lt_succ_self k) hk'
          have hlt_q : k < q.1.length := by
            by_contra hge
            have hkq_eq : k = q.1.length := le_antisymm hkq (not_lt.mp hge)
            have heq_y : p.1.getVert k = y := by
              rw [← hgetk, hkq_eq, Walk.getVert_length]
            have hkp : k = p.1.length := (p.2.getVert_eq_end_iff hk').mp heq_y
            omega
          have hadj_q : G.Adj (q.1.getVert k) (q.1.getVert (k + 1)) :=
            q.1.adj_getVert_succ hlt_q
          have hu_mem : q.1.getVert k ∈ p.1.support := by
            rw [hgetk]
            exact p.1.getVert_mem_support k
          have hv_mem : q.1.getVert (k + 1) ∈ p.1.support :=
            mem_vertexFinset.mp (hsub (mem_vertexFinset.mpr (q.1.getVert_mem_support _)))
          have hedge : s(p.1.getVert k, q.1.getVert (k + 1)) ∈ p.1.edges := by
            rw [← hgetk]
            exact hch.mem_edges hu_mem hv_mem hadj_q
          have hdrop_path : (p.1.drop k).IsPath := p.2.drop k
          have hmem_k : s(p.1.getVert k, q.1.getVert (k + 1)) ∈ (p.1.drop k).edges := by
            rw [Walk.edges_drop]
            rw [← List.take_append_drop k p.1.edges, List.mem_append] at hedge
            rcases hedge with htake | hdrop
            · exfalso
              rw [← Walk.edges_take] at htake
              have htk_path : (p.1.take k).IsPath := p.2.take k
              have hpen : q.1.getVert (k + 1) = (p.1.take k).penultimate :=
                htk_path.eq_penultimate_of_mem_edges htake
              have hk_pos : 0 < k := by
                by_contra hk0
                have : k = 0 := by omega
                subst this
                simp at htake
              have hpen_eq : (p.1.take k).penultimate = p.1.getVert (k - 1) := by
                simp [Walk.penultimate, Walk.take_length, Walk.take_getVert, hk']
              rw [hpen_eq] at hpen
              have hprev : q.1.getVert (k - 1) = p.1.getVert (k - 1) :=
                (ih (k - 1) (by omega) (by omega)).2
              rw [← hprev] at hpen
              have hinj := q.2.getVert_injOn (show k + 1 ≤ q.1.length by omega)
                (show k - 1 ≤ q.1.length by omega) hpen
              omega
            · exact hdrop
          have hsnd : q.1.getVert (k + 1) = (p.1.drop k).snd :=
            hdrop_path.eq_snd_of_mem_edges hmem_k
          have hsnd_eq : (p.1.drop k).snd = p.1.getVert (k + 1) := by
            simp [Walk.snd, Walk.drop_getVert]
          exact ⟨by omega, hsnd.trans hsnd_eq⟩
    have hlen_le : p.1.length ≤ q.1.length := (hverts p.1.length le_rfl).1
    have hlast : q.1.getVert p.1.length = y := by
      rw [(hverts p.1.length le_rfl).2, Walk.getVert_length]
    have hlen_eq : p.1.length = q.1.length := (q.2.getVert_eq_end_iff hlen_le).mp hlast
    exact Walk.ext_getVert_le_length hlen_eq.symm fun k hk ↦
      (hverts k (hlen_eq.symm ▸ hk)).2
  · intro huniq
    rw [Walk.isChordless_iff_forall_mem_edges]
    intro u v hu hv hadj
    by_contra hnot_edge
    obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp hu
    obtain ⟨j, hj_eq, hj_le⟩ := Walk.mem_support_iff_exists_getVert.mp hv
    have hne_ij : i ≠ j := by
      rintro rfl
      rw [← hi_eq, ← hj_eq] at hadj
      exact G.loopless.irrefl _ hadj
    suffices hlt : ∀ a b, a < b → b ≤ p.1.length → G.Adj (p.1.getVert a) (p.1.getVert b) →
        s(p.1.getVert a, p.1.getVert b) ∉ p.1.edges → False by
      rcases lt_or_gt_of_ne hne_ij with hij | hji
      · exact hlt i j hij hj_le (hi_eq.symm ▸ hj_eq.symm ▸ hadj)
          (hi_eq.symm ▸ hj_eq.symm ▸ hnot_edge)
      · exact hlt j i hji hi_le (hi_eq.symm ▸ hj_eq.symm ▸ hadj.symm)
          (by simpa [Sym2.eq_swap, hi_eq, hj_eq] using hnot_edge)
    intro a b hab hb hadj_ab hnot_ab
    have hgap : a + 1 < b := by
      by_contra hle
      have hba : b = a + 1 := by omega
      subst hba
      exact hnot_ab (p.1.mk_mem_edges_iff_exists.mpr ⟨a, by omega, rfl⟩)
    let w : G.Walk x y :=
      (p.1.take a).append (Walk.cons hadj_ab (p.1.drop b))
    have hw_path : w.IsPath := by
      rw [Walk.isPath_def, Walk.support_append, Walk.support_cons, List.tail_cons]
      have htake_nodup : (p.1.take a).support.Nodup := (p.2.take a).support_nodup
      have hdrop_nodup : (p.1.drop b).support.Nodup := (p.2.drop b).support_nodup
      rw [List.nodup_append]
      refine ⟨htake_nodup, hdrop_nodup, fun z₁ hz₁ z₂ hz₂ hzeq ↦ ?_⟩
      subst hzeq
      obtain ⟨m, hm_eq, hm_le⟩ := Walk.mem_support_iff_exists_getVert.mp hz₁
      obtain ⟨n, hn_eq, hn_le⟩ := Walk.mem_support_iff_exists_getVert.mp hz₂
      rw [Walk.take_length, Nat.min_eq_left (by omega)] at hm_le
      rw [Walk.take_getVert, Nat.min_eq_right hm_le] at hm_eq
      rw [Walk.drop_length] at hn_le
      rw [Walk.drop_getVert] at hn_eq
      have hmn := p.2.getVert_injOn (show m ≤ p.1.length by omega)
        (show b + n ≤ p.1.length by omega) (hm_eq.trans hn_eq.symm)
      omega
    have hw_sub : vertexFinset w ⊆ vertexFinset p.1 := by
      intro z hz
      rw [mem_vertexFinset] at hz ⊢
      rw [Walk.support_append, Walk.support_cons, List.tail_cons, List.mem_append] at hz
      rcases hz with hz₁ | hz₂
      · exact (p.1.isSubwalk_take a).support_subset hz₁
      · exact (p.1.isSubwalk_drop b).support_subset hz₂
    have hw_eq : (⟨w, hw_path⟩ : G.Path x y) = p := huniq ⟨w, hw_path⟩ hw_sub
    have hlen : w.length = p.1.length := congrArg (fun r : G.Path x y ↦ r.1.length) hw_eq
    simp only [w, Walk.length_append, Walk.length_cons, Walk.take_length, Walk.drop_length,
      Nat.min_eq_left (show a ≤ p.1.length by omega)] at hlen
    omega

end WalkFinsets

/-! ### Scaled Matrices, Partial Correlations, and Inflation Factors -/

section PartialCorrEntryNoFintype

variable {V : Type*} [DecidableEq V]

/-- The partial correlation coefficient `ρ_{uv·B} = σ_{uv·B} / √(σ_{uu·B} σ_{vv·B})` between `u`
and `v` adjusted for `B`. -/
noncomputable def partialCorrEntry (S : Matrix V V ℝ) (B : Finset V) (u v : V) : ℝ :=
  partialCovEntry S B u v / Real.sqrt (partialCovEntry S B u u * partialCovEntry S B v v)

/-- Definitional expansion of `partialCorrEntry`. -/
theorem partialCorrEntry_def (S : Matrix V V ℝ) (B : Finset V) (u v : V) :
    partialCorrEntry S B u v =
      partialCovEntry S B u v / Real.sqrt (partialCovEntry S B u u * partialCovEntry S B v v) := by
  rfl

/-- The generalized inflation factor `IF_A^B = det(S_{AA}) * det(S_{BB}) / det(S_{A ∪ B, A ∪ B})`
of `A` on `B`. -/
noncomputable def inflationFactor (S : Matrix V V ℝ) (A B : Finset V) : ℝ :=
  (principalSubmatrix S A).det * (principalSubmatrix S B).det /
    (principalSubmatrix S (A ∪ B)).det

/-- Definitional expansion of `inflationFactor`. -/
theorem inflationFactor_def (S : Matrix V V ℝ) (A B : Finset V) :
    inflationFactor S A B =
      (principalSubmatrix S A).det * (principalSubmatrix S B).det /
        (principalSubmatrix S (A ∪ B)).det := by rfl

@[scoped simp, scoped grind =]
theorem inflationFactor_empty_left (S : Matrix V V ℝ) (B : Finset V)
    (hB : (principalSubmatrix S B).det ≠ 0) :
    inflationFactor S ∅ B = 1 := by
  rw [inflationFactor_def, det_principalSubmatrix_empty, one_mul, Finset.empty_union, div_self hB]

@[scoped simp, scoped grind =]
theorem inflationFactor_empty_right (S : Matrix V V ℝ) (A : Finset V)
    (hA : (principalSubmatrix S A).det ≠ 0) :
    inflationFactor S A ∅ = 1 := by
  rw [inflationFactor_def, det_principalSubmatrix_empty, mul_one, Finset.union_empty, div_self hA]

/-- Symmetry of the generalized inflation factor in its two subset arguments: `IF_A^B = IF_B^A`. -/
theorem inflationFactor_comm (S : Matrix V V ℝ) (A B : Finset V) :
    inflationFactor S A B = inflationFactor S B A := by
  rw [inflationFactor_def, inflationFactor_def, mul_comm, Finset.union_comm]

/-- For a positive-definite matrix `S` and disjoint subsets `A, B ⊆ V`, the inflation factor
satisfies `1 ≤ IF_A^B`. -/
theorem one_le_inflationFactor {S : Matrix V V ℝ} (hS : S.PosDef) {A B : Finset V}
    (hAB : Disjoint A B) : 1 ≤ inflationFactor S A B := by
  have hB : (principalSubmatrix S B).PosDef := posDef_principalSubmatrix hS B
  have hP : (partialCov S A B).PosDef := posDef_partialCov hS hAB
  have hsym : (blockSubmatrix S A B)ᴴ = blockSubmatrix S B A := by
    ext b a
    simp [conjTranspose_apply, blockSubmatrix_apply,
      show S a.1 b.1 = S b.1 a.1 from by simpa using congrFun (congrFun hS.isHermitian b.1) a.1]
  have hpsd_diff :
      (blockSubmatrix S A B * (principalSubmatrix S B)⁻¹ *
        blockSubmatrix S B A).PosSemidef := by
    rw [← hsym]
    exact hB.inv.posSemidef.mul_mul_conjTranspose_same (blockSubmatrix S A B)
  have hdet_le : (partialCov S A B).det ≤ (principalSubmatrix S A).det := by
    simpa only [partialCov_def, sub_add_cancel] using hP.posSemidef.det_le_det_add hpsd_diff
  rw [inflationFactor_def, det_principalSubmatrix_union hS hAB,
    mul_div_mul_right _ _ hB.det_pos.ne']
  exact (one_le_div hP.det_pos).mpr hdet_le

end PartialCorrEntryNoFintype

section StatisticalMatrices

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The correlation matrix `Ω = diag(S)^{-1/2} S diag(S)^{-1/2}` obtained by scaling `S` to
unit diagonal. -/
noncomputable def corrMatrix (S : Matrix V V ℝ) : Matrix V V ℝ :=
  diagonal (fun v ↦ (Real.sqrt (S v v))⁻¹) * S * diagonal (fun v ↦ (Real.sqrt (S v v))⁻¹)

/-- Definitional expansion of `corrMatrix`. -/
theorem corrMatrix_def (S : Matrix V V ℝ) :
    corrMatrix S =
      diagonal (fun v ↦ (Real.sqrt (S v v))⁻¹) * S * diagonal (fun v ↦ (Real.sqrt (S v v))⁻¹) := by
  rfl

@[scoped simp, scoped grind =]
theorem corrMatrix_apply (S : Matrix V V ℝ) (u v : V) :
    corrMatrix S u v = (Real.sqrt (S u u))⁻¹ * S u v * (Real.sqrt (S v v))⁻¹ := by
  simp [corrMatrix_def, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_assoc]

/-- Entry formula `Ω_{uv} = S_{uv} / √(S_{uu} S_{vv})` for a positive-definite matrix `S`. -/
theorem corrMatrix_apply_eq_div_sqrt {S : Matrix V V ℝ} (hS : S.PosDef) (u v : V) :
    corrMatrix S u v = S u v / Real.sqrt (S u u * S v v) := by
  have hu : 0 ≤ S u u := hS.diag_pos.le
  rw [corrMatrix_apply, Real.sqrt_mul hu, div_eq_mul_inv, mul_inv]
  ring

/-- The diagonal entries of the correlation matrix of a positive-definite matrix are all `1`. -/
@[scoped grind =]
theorem corrMatrix_diag {S : Matrix V V ℝ} (hS : S.PosDef) (v : V) :
    corrMatrix S v v = 1 := by
  have hv : 0 < S v v := hS.diag_pos
  rw [corrMatrix_apply]
  calc (Real.sqrt (S v v))⁻¹ * S v v * (Real.sqrt (S v v))⁻¹
      = S v v * ((Real.sqrt (S v v))⁻¹ * (Real.sqrt (S v v))⁻¹) := by ring
    _ = S v v * (Real.sqrt (S v v) ^ 2)⁻¹ := by rw [sq, mul_inv]
    _ = S v v * (S v v)⁻¹ := by rw [Real.sq_sqrt hv.le]
    _ = 1 := mul_inv_cancel₀ hv.ne'

/-- The correlation matrix of a positive-definite matrix is positive definite. -/
theorem posDef_corrMatrix {S : Matrix V V ℝ} (hS : S.PosDef) : (corrMatrix S).PosDef := by
  let D : Matrix V V ℝ := diagonal (fun v ↦ (Real.sqrt (S v v))⁻¹)
  have hD_unit : IsUnit D := by
    rw [isUnit_iff_isUnit_det, det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun v _ ↦ inv_ne_zero (Real.sqrt_pos.mpr hS.diag_pos).ne'
  have hD_star : star D = D := by
    simp [D, star_eq_conjTranspose]
  rw [corrMatrix_def]
  simpa only [hD_star] using (Matrix.IsUnit.posDef_star_left_conjugate_iff (x := S) hD_unit).mpr hS

/-- The zero-diagonal partial correlation matrix `R` with entries `R_{vv} = 0` and
`R_{uv} = -K_{uv} / √(K_{uu} K_{vv})` for `u ≠ v`, where `K = S⁻¹`. -/
noncomputable def partialCorrMatrix (S : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.of fun u v ↦ if u = v then 0 else -S⁻¹ u v / Real.sqrt (S⁻¹ u u * S⁻¹ v v)

/-- Definitional expansion of `partialCorrMatrix`. -/
theorem partialCorrMatrix_def (S : Matrix V V ℝ) :
    partialCorrMatrix S =
      Matrix.of fun u v ↦ if u = v then 0 else -S⁻¹ u v / Real.sqrt (S⁻¹ u u * S⁻¹ v v) := by rfl

@[scoped simp, scoped grind =]
theorem partialCorrMatrix_apply (S : Matrix V V ℝ) (u v : V) :
    partialCorrMatrix S u v =
      if u = v then 0 else -S⁻¹ u v / Real.sqrt (S⁻¹ u u * S⁻¹ v v) := by rfl

/-- The scaled concentration identity `I - R = diag(K)^{-1/2} K diag(K)^{-1/2}` for a
positive-definite matrix `S` with `K = S⁻¹`. -/
theorem one_sub_partialCorrMatrix_eq {S : Matrix V V ℝ} (hS : S.PosDef) :
    1 - partialCorrMatrix S =
      diagonal (fun v ↦ (Real.sqrt (S⁻¹ v v))⁻¹) * S⁻¹ *
        diagonal (fun v ↦ (Real.sqrt (S⁻¹ v v))⁻¹) := by
  have hK : S⁻¹.PosDef := hS.inv
  ext u v
  rw [Matrix.sub_apply, partialCorrMatrix_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases huv : u = v
  · subst huv
    have hu : 0 < S⁻¹ u u := hK.diag_pos
    simp only [Matrix.one_apply_eq, ↓reduceIte, sub_zero]
    calc (1 : ℝ) = S⁻¹ u u * (S⁻¹ u u)⁻¹ := (mul_inv_cancel₀ hu.ne').symm
      _ = S⁻¹ u u * (Real.sqrt (S⁻¹ u u) ^ 2)⁻¹ := by rw [Real.sq_sqrt hu.le]
      _ = (Real.sqrt (S⁻¹ u u))⁻¹ * S⁻¹ u u * (Real.sqrt (S⁻¹ u u))⁻¹ := by
        rw [sq, mul_inv]; ring
  · simp only [Matrix.one_apply_ne huv, huv, ↓reduceIte, zero_sub, neg_div, neg_neg]
    have hu : 0 ≤ S⁻¹ u u := hK.diag_pos.le
    rw [Real.sqrt_mul hu, div_eq_mul_inv, mul_inv]
    ring

/-- The matrix `I - R` is positive definite for every positive-definite `S`. -/
theorem posDef_one_sub_partialCorrMatrix {S : Matrix V V ℝ} (hS : S.PosDef) :
    (1 - partialCorrMatrix S).PosDef := by
  rw [one_sub_partialCorrMatrix_eq hS]
  exact posDef_corrMatrix hS.inv

/-- For distinct vertices `u ≠ v` of a positive-definite covariance matrix `S`, the `(u, v)` entry
of `partialCorrMatrix S` equals the full-rest partial correlation `ρ_{uv·V \ {u, v}}`. -/
theorem partialCorrMatrix_apply_eq_partialCorrEntry {S : Matrix V V ℝ} (hS : S.PosDef)
    {u v : V} (huv : u ≠ v) :
    partialCorrMatrix S u v = partialCorrEntry S ({u, v}ᶜ : Finset V) u v := by
  have hK : S⁻¹.PosDef := hS.inv
  let A : Finset V := {u, v}
  have huA : u ∈ A := Finset.mem_insert_self u {v}
  have hvA : v ∈ A := Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
  let e : Fin 2 ≃ A :=
    { toFun := fun i ↦ if i = 0 then ⟨u, huA⟩ else ⟨v, hvA⟩
      invFun := fun x ↦ if x.1 = u then 0 else 1
      left_inv := fun i ↦ by fin_cases i <;> simp [huv.symm]
      right_inv := fun ⟨x, hx⟩ ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · simp
        · have hxv : x = v := Finset.mem_singleton.mp hx'
          subst hxv
          simp [huv.symm] }
  let M : Matrix (Fin 2) (Fin 2) ℝ := (principalSubmatrix S⁻¹ A).submatrix e e
  have hM_eq : M = (principalSubmatrix S⁻¹ A).submatrix e e := rfl
  have hM_pos : M.PosDef := (posDef_principalSubmatrix hK A).submatrix e.injective
  have hM_det_pos : 0 < M.det := hM_pos.det_pos
  have hM_inv : M⁻¹ = (partialCov S A Aᶜ).submatrix e e := by
    rw [hM_eq, inv_submatrix_equiv, partialCov_compl_eq_inv_principalSubmatrix hS A]
  have hinv_formula : M⁻¹ = M.det⁻¹ • adjugate M := by
    rw [inv_def, Ring.inverse_eq_inv']
  have hM00 : M 0 0 = S⁻¹ u u := by simp [M, e]
  have hM01 : M 0 1 = S⁻¹ u v := by simp [M, e]
  have hM11 : M 1 1 = S⁻¹ v v := by simp [M, e]
  have hcov_uu : partialCovEntry S Aᶜ u u = M.det⁻¹ * S⁻¹ v v := by
    have h00 := congrFun (congrFun (hM_inv.symm.trans hinv_formula) 0) 0
    simp only [submatrix_apply, partialCov_apply, Matrix.smul_apply, smul_eq_mul,
      adjugate_fin_two, Matrix.of_apply, Matrix.cons_val_zero, e, hM11] at h00
    simpa using h00
  have hcov_vv : partialCovEntry S Aᶜ v v = M.det⁻¹ * S⁻¹ u u := by
    have h11 := congrFun (congrFun (hM_inv.symm.trans hinv_formula) 1) 1
    simp only [submatrix_apply, partialCov_apply, Matrix.smul_apply, smul_eq_mul,
      adjugate_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      e, hM00] at h11
    simpa using h11
  have hcov_uv : partialCovEntry S Aᶜ u v = M.det⁻¹ * (-S⁻¹ u v) := by
    have h01 := congrFun (congrFun (hM_inv.symm.trans hinv_formula) 0) 1
    simp only [submatrix_apply, partialCov_apply, Matrix.smul_apply, smul_eq_mul,
      adjugate_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      e, hM01] at h01
    simpa using h01
  have hdet_inv_pos : 0 < M.det⁻¹ := inv_pos.mpr hM_det_pos
  rw [partialCorrMatrix_apply, ite_eq_right_iff.mpr (fun h ↦ (huv h).elim),
    partialCorrEntry_def, hcov_uv, hcov_uu, hcov_vv]
  have hprod : M.det⁻¹ * S⁻¹ v v * (M.det⁻¹ * S⁻¹ u u) =
      (M.det⁻¹) ^ 2 * (S⁻¹ u u * S⁻¹ v v) := by ring
  rw [hprod, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hdet_inv_pos.le,
    mul_div_mul_left _ _ hdet_inv_pos.ne']

/-- The inflated correlation matrix `Ω^V = (I - R)⁻¹`. -/
noncomputable def inflatedCorrMatrix (S : Matrix V V ℝ) : Matrix V V ℝ :=
  (1 - partialCorrMatrix S)⁻¹

/-- Definitional expansion of `inflatedCorrMatrix`. -/
theorem inflatedCorrMatrix_def (S : Matrix V V ℝ) :
    inflatedCorrMatrix S = (1 - partialCorrMatrix S)⁻¹ := by rfl

/-- Explicit diagonal-scaling identity `Ω^V = diag(K)^{1/2} S diag(K)^{1/2}` for a
positive-definite matrix `S` with `K = S⁻¹`. -/
theorem inflatedCorrMatrix_eq {S : Matrix V V ℝ} (hS : S.PosDef) :
    inflatedCorrMatrix S =
      diagonal (fun v ↦ Real.sqrt (S⁻¹ v v)) * S * diagonal (fun v ↦ Real.sqrt (S⁻¹ v v)) := by
  have hK : S⁻¹.PosDef := hS.inv
  rw [inflatedCorrMatrix_def, one_sub_partialCorrMatrix_eq hS]
  apply inv_eq_right_inv
  have hD : diagonal (fun v ↦ (Real.sqrt (S⁻¹ v v))⁻¹) *
      diagonal (fun v ↦ Real.sqrt (S⁻¹ v v)) = 1 := by
    rw [diagonal_mul_diagonal]
    ext u v
    by_cases huv : u = v
    · subst huv
      simp [inv_mul_cancel₀ (Real.sqrt_pos.mpr hK.diag_pos).ne']
    · simp [huv]
  have hKS : S⁻¹ * S = 1 := nonsing_inv_mul S (isUnit_iff_isUnit_det S |>.mp hS.isUnit)
  calc
    diagonal (fun v ↦ (Real.sqrt (S⁻¹ v v))⁻¹) * S⁻¹ *
        diagonal (fun v ↦ (Real.sqrt (S⁻¹ v v))⁻¹) *
      (diagonal (fun v ↦ Real.sqrt (S⁻¹ v v)) * S * diagonal (fun v ↦ Real.sqrt (S⁻¹ v v)))
      = diagonal (fun v ↦ (Real.sqrt (S⁻¹ v v))⁻¹) * S⁻¹ *
          (diagonal (fun v ↦ (Real.sqrt (S⁻¹ v v))⁻¹) * diagonal (fun v ↦ Real.sqrt (S⁻¹ v v))) *
          S * diagonal (fun v ↦ Real.sqrt (S⁻¹ v v)) := by
        simp only [Matrix.mul_assoc]
    _ = diagonal (fun v ↦ (Real.sqrt (S⁻¹ v v))⁻¹) * (S⁻¹ * S) *
          diagonal (fun v ↦ Real.sqrt (S⁻¹ v v)) := by
        rw [hD, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hKS, Matrix.mul_one, hD]

/-- The inflated correlation matrix of a positive-definite matrix is positive definite. -/
theorem posDef_inflatedCorrMatrix {S : Matrix V V ℝ} (hS : S.PosDef) :
    (inflatedCorrMatrix S).PosDef :=
  (posDef_one_sub_partialCorrMatrix hS).inv

/-- The inverse of the inflated correlation matrix is `I - R`. -/
theorem inflatedCorrMatrix_inv {S : Matrix V V ℝ} (hS : S.PosDef) :
    (inflatedCorrMatrix S)⁻¹ = 1 - partialCorrMatrix S := by
  rw [inflatedCorrMatrix_def]
  let : Invertible (1 - partialCorrMatrix S) :=
    (posDef_one_sub_partialCorrMatrix hS).isUnit.invertible
  exact Matrix.inv_inv_of_invertible (1 - partialCorrMatrix S)

/-- The complementary inflation factor `IF_A = IF_A^{Aᶜ}`. -/
noncomputable def inflationFactorCompl (S : Matrix V V ℝ) (A : Finset V) : ℝ :=
  inflationFactor S A Aᶜ

/-- Definitional expansion of `inflationFactorCompl`. -/
theorem inflationFactorCompl_def (S : Matrix V V ℝ) (A : Finset V) :
    inflationFactorCompl S A = inflationFactor S A Aᶜ := by rfl

end StatisticalMatrices

end Papers.arxiv_1907_05781

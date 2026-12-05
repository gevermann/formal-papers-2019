module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malgorzata Stawiska, "A generalized
   eigenvector-eigenvalue identity from the viewpoint of exterior algebra", arXiv:1912.06967,
   https://arxiv.org/abs/1912.06967, DOI: https://doi.org/10.1007/s00006-025-01375-w. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Determinant.CompoundAdjugate
public import PaperLib.LinearAlgebra.Determinant.LaplaceExpansion
public import TauCeti.LinearAlgebra.ExteriorPower.Coordinates

import Mathlib.Algebra.Module.Projective
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Compound Matrices, Plücker Coordinates, Higher Adjugates, and Determinantal Identities

This module formalizes Section 2.2 ("Compound and adjugate matrices", `main.tex:216–320`) of
Malgorzata Stawiska, *"A generalized eigenvector-eigenvalue identity from the viewpoint of
exterior algebra"* (`arXiv:1912.06967v2`, *Advances in Applied Clifford Algebras* (2025) 35:15),
under standard Lean axioms:

1. **Plücker coordinate vectors and exterior power representation**:
   * `colMatrix`: the `n × k` matrix whose columns are `x 0, ..., x (k - 1) ∈ R^n`.
   * `pluckerVec`: the Plücker coordinate vector `c_k(X) ∈ R^(n.choose k)` of all `k × k` minors
     arranged in lexicographic order (`lexCompound_colMatrix_apply`).
   * `lexPiEquiv` and `lexPiEquiv_ιMulti`: the lexicographic coordinate equivalence
     `⋀[R]^k (Fin n → R) ≃ₗ[R] (Fin (n.choose k) → R)` sending `x₁ ∧ ⋯ ∧ xₖ` to `pluckerVec x`.
   * Linear map equivariance (`lexCompound_mulVec_pluckerVec`), right-multiplication determinant
     scaling (`pluckerVec_mul_right`, `pluckerVec_basis_eq_det_smul`), Cauchy–Binet inner product
     (`dotProduct_pluckerVec`), biorthogonal pairing (`dotProduct_pluckerVec_of_biorthogonal`,
     `trace_vecMulVec_pluckerVec_of_biorthogonal`), and the linear independence criterion
     (`pluckerVec_ne_zero_iff_linearIndependent`).
2. **Higher adjugate identities**:
   * `adjugateConjMatrix` and `lexCompoundAdjugate_eq_conj`: the orthogonal signed-reversal
     conjugation expressing `adj_k(A)` in terms of `C_{n-k}(A)ᵀ`.
   * Antimultiplicativity (`lexCompoundAdjugate_mul_distrib`), identity (`lexCompoundAdjugate_one`),
     scalar homogeneity (`lexCompoundAdjugate_smul`), degree `0` and `n` evaluations
     (`lexCompoundAdjugate_zero`, `lexCompoundAdjugate_self`), and agreement with the classical
     adjugate at `k = 1` (`submatrix_lexCompoundAdjugate_one_eq_adjugate`).
3. **Prells–Friswell–Garvey determinantal sum formula (cited at `main.tex:397`)**:
   * `det_add_eq_sum_trace_lexCompoundAdjugate_mul_lexCompound`:
     `det(A + B) = ∑_{k=0}^n tr(adj_k(A) C_k(B))`.
4. **Ranks of compound and higher adjugate matrices (Lemma 2.5, `main.tex:307–313`)**:
   * `rank_compound`, `rank_lexCompound`, and `rank_lexCompoundAdjugate`.
   * `lexCompound_eq_zero_of_rank_lt`, `lexCompoundAdjugate_eq_zero_of_lt`,
     `rank_lexCompoundAdjugate_of_le`, `rank_lexCompoundAdjugate_self_eq_one`,
     `rank_lexCompoundAdjugate_eq_one_iff`, `lemma_ranks`, and `basker_lemma`.
-/

public section

namespace Papers.arxiv_1912_06967

open Matrix

/-! ## 1. Plücker Coordinate Vectors and Exterior Power Coordinates -/

section PluckerCoordinates

variable {R : Type*}

/-- The `n × k` matrix `X = [x₁ ⋯ xₖ]` whose `j`-th column is `x j : Fin n → R`. -/
def colMatrix {n k : ℕ} (x : Fin k → (Fin n → R)) : Matrix (Fin n) (Fin k) R :=
  Matrix.of fun i j ↦ x j i

/-- Definitional formula for `colMatrix`. -/
theorem colMatrix_def {n k : ℕ} (x : Fin k → (Fin n → R)) :
    colMatrix x = Matrix.of fun i j ↦ x j i := by rfl

@[simp]
theorem colMatrix_apply {n k : ℕ} (x : Fin k → (Fin n → R)) (i : Fin n) (j : Fin k) :
    colMatrix x i j = x j i := by rfl

@[simp]
theorem transpose_colMatrix {n k : ℕ} (x : Fin k → (Fin n → R)) :
    (colMatrix x)ᵀ = Matrix.of x := by rfl

/-- Every `X : Matrix (Fin n) (Fin k) R` is the column matrix of its columns `fun j i ↦ X i j`. -/
@[simp]
theorem colMatrix_col {n k : ℕ} (X : Matrix (Fin n) (Fin k) R) :
    colMatrix (fun j i ↦ X i j) = X := by
  ext i j
  rfl

variable [CommRing R]

/-- Left multiplication of `colMatrix x` by `A` acts columnwise by `A *ᵥ x j`. -/
@[simp]
theorem mul_colMatrix {m n k : ℕ} (A : Matrix (Fin m) (Fin n) R)
    (x : Fin k → (Fin n → R)) :
    A * colMatrix x = colMatrix (fun j ↦ A *ᵥ x j) := by
  ext i j
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- The Gram product `(colMatrix y)ᵀ * colMatrix x` has `(i, j)` entry `y i ⬝ᵥ x j`. -/
theorem transpose_colMatrix_mul_colMatrix {n k l : ℕ}
    (y : Fin k → (Fin n → R)) (x : Fin l → (Fin n → R)) :
    (colMatrix y)ᵀ * colMatrix x = Matrix.of fun i j ↦ y i ⬝ᵥ x j := by
  ext i j
  simp [Matrix.mul_apply, dotProduct]

/-- Right multiplication of `colMatrix x` by `G : Matrix (Fin k) (Fin l) R`. -/
theorem colMatrix_mul {n k l : ℕ} (x : Fin k → (Fin n → R)) (G : Matrix (Fin k) (Fin l) R) :
    colMatrix x * G = colMatrix (fun j i ↦ (colMatrix x * G) i j) := by
  ext i j
  rfl

/-- The Plücker coordinate vector `c_k(X) ∈ R^(n.choose k)` of a family of `k` column vectors
`x : Fin k → (Fin n → R)`, whose coordinates are all `k × k` minors of `colMatrix x` arranged
in lexicographic order. -/
noncomputable def pluckerVec {n k : ℕ} (x : Fin k → (Fin n → R)) : Fin (n.choose k) → R :=
  fun r ↦ ((colMatrix x).submatrix (Set.powersetCard.lexOrderEmb n k r) id).det

/-- Definitional formula for `pluckerVec`. -/
theorem pluckerVec_def {n k : ℕ} (x : Fin k → (Fin n → R)) :
    pluckerVec x =
      fun r ↦ ((colMatrix x).submatrix (Set.powersetCard.lexOrderEmb n k r) id).det := by rfl

@[simp]
theorem pluckerVec_apply {n k : ℕ} (x : Fin k → (Fin n → R)) (r : Fin (n.choose k)) :
    pluckerVec x r =
      ((colMatrix x).submatrix (Set.powersetCard.lexOrderEmb n k r) id).det := by rfl

private lemma coe_orderEmbedding_fin_self {k : ℕ} (e : Fin k ↪o Fin k) :
    (e : Fin k → Fin k) = id := by
  have hbij : Function.Bijective e := Finite.injective_iff_bijective.mp e.injective
  let iso : Fin k ≃o Fin k := StrictMono.orderIsoOfSurjective e e.strictMono hbij.2
  exact congrArg (fun φ : Fin k ≃o Fin k ↦ (φ : Fin k → Fin k))
    (Subsingleton.elim iso (OrderIso.refl (Fin k)))

/-- The unique column of the `k`-th lexicographic compound matrix of `colMatrix x` is
`pluckerVec x`. -/
theorem lexCompound_colMatrix_apply {n k : ℕ} (x : Fin k → (Fin n → R))
    (r : Fin (n.choose k)) (c : Fin (k.choose k)) :
    Matrix.lexCompound k (colMatrix x) r c = pluckerVec x r := by
  rw [Matrix.lexCompound_apply, pluckerVec_apply, coe_orderEmbedding_fin_self]

/-- **Equivariance of Plücker coordinates under linear transformations.**
For `A : Matrix (Fin m) (Fin n) R` and `x : Fin k → (Fin n → R)`,
`C_k(A) c_k(x₁, ..., xₖ) = c_k(A x₁, ..., A xₖ)`. -/
theorem lexCompound_mulVec_pluckerVec {m n k : ℕ} (A : Matrix (Fin m) (Fin n) R)
    (x : Fin k → (Fin n → R)) :
    Matrix.lexCompound k A *ᵥ pluckerVec x = pluckerVec (fun j ↦ A *ᵥ x j) := by
  let c₀ : Fin (k.choose k) := ⟨0, by rw [Nat.choose_self]; exact Nat.zero_lt_one⟩
  ext r
  have hmul := congrArg (fun M : Matrix (Fin (m.choose k)) (Fin (k.choose k)) R ↦ M r c₀)
    (Matrix.lexCompound_mul k A (colMatrix x))
  rw [mul_colMatrix, lexCompound_colMatrix_apply, Matrix.mul_apply] at hmul
  rw [hmul, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [lexCompound_colMatrix_apply]

/-- **Right-multiplication scaling of Plücker coordinate vectors.**
Multiplying an `n × k` matrix `X` on the right by a `k × k` matrix `G` scales its Plücker
coordinate vector by `det G`. -/
theorem pluckerVec_mul_right {n k : ℕ} (X : Matrix (Fin n) (Fin k) R)
    (G : Matrix (Fin k) (Fin k) R) :
    pluckerVec (fun j i ↦ (X * G) i j) = G.det • pluckerVec (fun j i ↦ X i j) := by
  let c₀ : Fin (k.choose k) := ⟨0, by rw [Nat.choose_self]; exact Nat.zero_lt_one⟩
  ext r
  have hmul := congrArg (fun M : Matrix (Fin (n.choose k)) (Fin (k.choose k)) R ↦ M r c₀)
    (Matrix.lexCompound_mul k X G)
  have hXG : X * G = colMatrix (fun j i ↦ (X * G) i j) := (colMatrix_col (X * G)).symm
  have hX : Matrix.lexCompound k X r c₀ = pluckerVec (fun j i ↦ X i j) r := by
    conv_lhs => rw [← colMatrix_col X]
    exact lexCompound_colMatrix_apply (fun j i ↦ X i j) r c₀
  rw [hXG, lexCompound_colMatrix_apply, Matrix.lexCompound_self G, Matrix.mul_smul,
    Matrix.mul_one, Matrix.smul_apply, smul_eq_mul, hX] at hmul
  rw [hmul, Pi.smul_apply, smul_eq_mul]

/-- **Scalar homogeneity of Plücker coordinate vectors.** -/
theorem pluckerVec_smul {n k : ℕ} (c : R) (x : Fin k → (Fin n → R)) :
    pluckerVec (c • x) = (c ^ k) • pluckerVec x := by
  ext r
  have hsub : (colMatrix (c • x)).submatrix (Set.powersetCard.lexOrderEmb n k r) id =
      c • (colMatrix x).submatrix (Set.powersetCard.lexOrderEmb n k r) id := rfl
  rw [Pi.smul_apply, pluckerVec_apply, pluckerVec_apply, hsub, Matrix.det_smul,
    Fintype.card_fin, smul_eq_mul]

/-- **Change-of-basis law for Plücker coordinate vectors of a subspace.**
Any two `k`-element bases `b₁, b₂` of a submodule `S ≤ R^n` have proportional Plücker vectors
with proportionality factor `b₁.det b₂`. -/
theorem pluckerVec_basis_eq_det_smul {n k : ℕ} {S : Submodule R (Fin n → R)}
    (b₁ b₂ : Module.Basis (Fin k) R S) :
    pluckerVec (fun j ↦ (b₂ j : Fin n → R)) =
      (b₁.det b₂) • pluckerVec (fun j ↦ (b₁ j : Fin n → R)) := by
  have hcol : colMatrix (fun j ↦ (b₂ j : Fin n → R)) =
      colMatrix (fun i ↦ (b₁ i : Fin n → R)) * b₁.toMatrix b₂ := by
    ext i j
    have hsum := congrArg (fun v : S ↦ (v : Fin n → R) i) (b₁.sum_toMatrix_smul_self b₂ j)
    simp only [colMatrix_apply, Matrix.mul_apply, Submodule.coe_sum, Submodule.coe_smul_of_tower,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hsum ⊢
    rw [← hsum]
    refine Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
  have h := pluckerVec_mul_right (colMatrix (fun i ↦ (b₁ i : Fin n → R))) (b₁.toMatrix b₂)
  rw [← hcol] at h
  change pluckerVec (fun j ↦ (b₂ j : Fin n → R)) =
    (b₁.toMatrix b₂).det • pluckerVec (fun j ↦ (b₁ j : Fin n → R)) at h
  rwa [← Module.Basis.det_apply] at h

/-- **Cauchy–Binet inner product formula for Plücker coordinate vectors.**
For `w, v : Fin k → (Fin n → R)`, `c_k(w) ⬝ᵥ c_k(v) = det [w_i ⬝ᵥ v_j]_{i,j}`. -/
theorem dotProduct_pluckerVec {n k : ℕ} (w v : Fin k → (Fin n → R)) :
    pluckerVec w ⬝ᵥ pluckerVec v = (Matrix.of fun i j : Fin k ↦ w i ⬝ᵥ v j).det := by
  let c₀ : Fin (k.choose k) := ⟨0, by rw [Nat.choose_self]; exact Nat.zero_lt_one⟩
  have hmul := congrArg (fun M : Matrix (Fin (k.choose k)) (Fin (k.choose k)) R ↦ M c₀ c₀)
    (Matrix.lexCompound_mul k (colMatrix w)ᵀ (colMatrix v))
  rw [Matrix.lexCompound_self ((colMatrix w)ᵀ * colMatrix v),
    transpose_colMatrix_mul_colMatrix, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one, Matrix.lexCompound_transpose, Matrix.mul_apply] at hmul
  rw [hmul, dotProduct]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Matrix.transpose_apply, lexCompound_colMatrix_apply, lexCompound_colMatrix_apply]

/-- **Biorthogonal Plücker pairing.**
If `w, v : Fin k → (Fin n → R)` are biorthogonal (`w i ⬝ᵥ v j = δ_{i,j}`), then their Plücker
coordinate vectors satisfy `pluckerVec w ⬝ᵥ pluckerVec v = 1`. -/
theorem dotProduct_pluckerVec_of_biorthogonal {n k : ℕ}
    {w v : Fin k → (Fin n → R)} (h : ∀ i j : Fin k, w i ⬝ᵥ v j = if i = j then 1 else 0) :
    pluckerVec w ⬝ᵥ pluckerVec v = 1 := by
  rw [dotProduct_pluckerVec]
  have hmat : (Matrix.of fun i j : Fin k ↦ w i ⬝ᵥ v j) = 1 := by
    ext i j
    rw [Matrix.of_apply, h i j, Matrix.one_apply]
  rw [hmat, Matrix.det_one]

/-- **Rank-one projector trace for biorthogonal Plücker vectors.**
If `w, v : Fin k → (Fin n → R)` are biorthogonal, then the outer product
`vecMulVec (pluckerVec v) (pluckerVec w)` has trace `1`. -/
theorem trace_vecMulVec_pluckerVec_of_biorthogonal {n k : ℕ}
    {w v : Fin k → (Fin n → R)} (h : ∀ i j : Fin k, w i ⬝ᵥ v j = if i = j then 1 else 0) :
    (Matrix.vecMulVec (pluckerVec v) (pluckerVec w)).trace = 1 := by
  have htr : (Matrix.vecMulVec (pluckerVec v) (pluckerVec w)).trace =
      pluckerVec w ⬝ᵥ pluckerVec v := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, dotProduct]
    refine Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
  rw [htr, dotProduct_pluckerVec_of_biorthogonal h]

variable (R) in
/-- The lexicographic coordinate equivalence `⋀[R]^k (Fin n → R) ≃ₗ[R] (Fin (n.choose k) → R)`
identifying `⋀[R]^k (R^n)` with `R^(n.choose k)` in the lexicographically ordered basis of
standard basis wedges `e_{i₁} ∧ ⋯ ∧ e_{iₖ}` (`i₁ < ⋯ < iₖ`). -/
noncomputable def lexPiEquiv (n k : ℕ) :
    ⋀[R]^k (Fin n → R) ≃ₗ[R] (Fin (n.choose k) → R) :=
  (((Pi.basisFun R (Fin n)).exteriorPower k).reindex
    (Set.powersetCard.lexFinChooseEquiv n k)).equivFun

variable (R) in
/-- Definitional formula for `lexPiEquiv`. -/
theorem lexPiEquiv_def (n k : ℕ) :
    lexPiEquiv R n k =
      (((Pi.basisFun R (Fin n)).exteriorPower k).reindex
        (Set.powersetCard.lexFinChooseEquiv n k)).equivFun := by rfl

@[simp]
theorem lexPiEquiv_apply (n k : ℕ) (z : ⋀[R]^k (Fin n → R)) (r : Fin (n.choose k)) :
    lexPiEquiv R n k z r =
      ((Pi.basisFun R (Fin n)).exteriorPower k).repr z
        ((Set.powersetCard.lexFinChooseEquiv n k).symm r) := by
  rw [lexPiEquiv_def, Module.Basis.equivFun_apply, Module.Basis.repr_reindex_apply]

/-- Compatibility of `lexPiEquiv` with `exteriorPower.piEquiv` and `Matrix.lexCompoundPerm`. -/
theorem lexPiEquiv_apply_eq_piEquiv (n k : ℕ) (z : ⋀[R]^k (Fin n → R))
    (r : Fin (n.choose k)) :
    lexPiEquiv R n k z r = exteriorPower.piEquiv R n k z (Matrix.lexCompoundPerm n k r) := by
  rw [lexPiEquiv_apply, exteriorPower.piEquiv_apply, Matrix.lexCompoundPerm_def,
    Equiv.trans_apply, Equiv.symm_apply_apply]

/-- **Exterior product in lexicographic coordinates equals the Plücker coordinate vector.**
Under `lexPiEquiv R n k`, the decomposable wedge `x₁ ∧ ⋯ ∧ xₖ = exteriorPower.ιMulti R k x`
maps to `pluckerVec x`. -/
@[simp]
theorem lexPiEquiv_ιMulti {n k : ℕ} (x : Fin k → (Fin n → R)) :
    lexPiEquiv R n k (exteriorPower.ιMulti R k x) = pluckerVec x := by
  ext r
  rw [lexPiEquiv_apply, exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti,
    pluckerVec_apply, ← Matrix.det_transpose]
  congr 1
  ext i j
  rw [Matrix.transpose_apply, Matrix.of_apply, Module.Basis.coord_apply, Pi.basisFun_repr,
    Set.powersetCard.ofFinEmbEquiv_symm_lexFinChooseEquiv_symm, Matrix.submatrix_apply,
    colMatrix_apply, id_eq]

/-- **Matrix representation of `exteriorPower.map k A.mulVecLin` in lexicographic coordinates.** -/
theorem lexPiEquiv_map_mulVecLin {m n k : ℕ} (A : Matrix (Fin m) (Fin n) R)
    (z : ⋀[R]^k (Fin n → R)) :
    lexPiEquiv R m k (exteriorPower.map k A.mulVecLin z) =
      Matrix.lexCompound k A *ᵥ lexPiEquiv R n k z := by
  have h : ((lexPiEquiv R m k).toLinearMap ∘ₗ exteriorPower.map k A.mulVecLin) =
      (Matrix.lexCompound k A).mulVecLin ∘ₗ (lexPiEquiv R n k).toLinearMap := by
    refine LinearMap.ext_on (exteriorPower.ιMulti_span R k (Fin n → R)) ?_
    rintro _ ⟨x, rfl⟩
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, exteriorPower.map_apply_ιMulti,
      lexPiEquiv_ιMulti, Matrix.mulVecLin_apply, lexCompound_mulVec_pluckerVec]
    rfl
  exact LinearMap.congr_fun h z

/-- **Linear independence criterion via Plücker coordinates (`main.tex:233`).**
Over a field `K`, `k` vectors `x : Fin k → (Fin n → K)` are linearly independent if and only if
their Plücker coordinate vector `pluckerVec x` is nonzero. -/
theorem pluckerVec_ne_zero_iff_linearIndependent {K : Type*} [Field K] {n k : ℕ}
    (x : Fin k → (Fin n → K)) :
    pluckerVec x ≠ 0 ↔ LinearIndependent K x := by
  rw [← lexPiEquiv_ιMulti, (lexPiEquiv K n k).map_ne_zero_iff, exteriorPower.ιMulti_ne_zero_iff]

end PluckerCoordinates

/-! ## 2. Higher Adjugate Identities -/

section HigherAdjugate

variable (R : Type*) [CommRing R]

/-- The signed-reversal orthogonal matrix `C_p(Δ_n) = laplaceSignDiag n p R * revMatrix`
conjugating `C_{n-p}(A)ᵀ` to the `p`-th compound adjugate `lexCompoundAdjugate p hp A`. -/
noncomputable def adjugateConjMatrix (n p : ℕ) :
    Matrix (Fin (n.choose p)) (Fin (n.choose p)) R :=
  Matrix.laplaceSignDiag n p R * Matrix.revMatrix (n.choose p) R

/-- Definitional formula for `adjugateConjMatrix`. -/
theorem adjugateConjMatrix_def (n p : ℕ) :
    adjugateConjMatrix R n p =
      Matrix.laplaceSignDiag n p R * Matrix.revMatrix (n.choose p) R := by rfl

@[simp]
theorem adjugateConjMatrix_apply (n p : ℕ) (r c : Fin (n.choose p)) :
    adjugateConjMatrix R n p r c =
      ((Set.powersetCard.sign ((Set.powersetCard.lexFinChooseEquiv n p).symm r) : ℤ) : R) *
        if r.rev = c then 1 else 0 := by
  rw [adjugateConjMatrix_def, Matrix.laplaceSignDiag_def, Matrix.diagonal_mul,
    Matrix.revMatrix_apply]

/-- The transpose of `adjugateConjMatrix R n p` is `revMatrix * laplaceSignDiag`. -/
theorem transpose_adjugateConjMatrix (n p : ℕ) :
    (adjugateConjMatrix R n p)ᵀ =
      Matrix.revMatrix (n.choose p) R * Matrix.laplaceSignDiag n p R := by
  rw [adjugateConjMatrix_def, Matrix.transpose_mul, Matrix.transpose_revMatrix,
    Matrix.transpose_laplaceSignDiag]

/-- `adjugateConjMatrix R n p` is orthogonal (`Q * Qᵀ = 1`). -/
@[simp]
theorem adjugateConjMatrix_mul_transpose (n p : ℕ) :
    adjugateConjMatrix R n p * (adjugateConjMatrix R n p)ᵀ = 1 := by
  rw [transpose_adjugateConjMatrix, adjugateConjMatrix_def]
  calc Matrix.laplaceSignDiag n p R * Matrix.revMatrix (n.choose p) R *
        (Matrix.revMatrix (n.choose p) R * Matrix.laplaceSignDiag n p R)
      = Matrix.laplaceSignDiag n p R *
          (Matrix.revMatrix (n.choose p) R * Matrix.revMatrix (n.choose p) R) *
          Matrix.laplaceSignDiag n p R := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [Matrix.revMatrix_mul_self, Matrix.mul_one, Matrix.laplaceSignDiag_mul_self]

/-- `adjugateConjMatrix R n p` is orthogonal (`Qᵀ * Q = 1`). -/
@[simp]
theorem transpose_mul_adjugateConjMatrix (n p : ℕ) :
    (adjugateConjMatrix R n p)ᵀ * adjugateConjMatrix R n p = 1 := by
  rw [transpose_adjugateConjMatrix, adjugateConjMatrix_def]
  calc Matrix.revMatrix (n.choose p) R * Matrix.laplaceSignDiag n p R *
        (Matrix.laplaceSignDiag n p R * Matrix.revMatrix (n.choose p) R)
      = Matrix.revMatrix (n.choose p) R *
          (Matrix.laplaceSignDiag n p R * Matrix.laplaceSignDiag n p R) *
          Matrix.revMatrix (n.choose p) R := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [Matrix.laplaceSignDiag_mul_self, Matrix.mul_one, Matrix.revMatrix_mul_self]

variable {R}

/-- **Conjugation representation of the `p`-th compound adjugate (`main.tex:286`).**
`adj_p(A) = Q C_{n-p}(A)ᵀ Qᵀ` where `Q = adjugateConjMatrix R n p`. -/
theorem lexCompoundAdjugate_eq_conj (p : ℕ) {n : ℕ} (hp : p ≤ n)
    (A : Matrix (Fin n) (Fin n) R) :
    Matrix.lexCompoundAdjugate p hp A =
      adjugateConjMatrix R n p *
        ((Matrix.lexCompound (n - p) A).submatrix
          (finCongr (Nat.choose_symm hp).symm) (finCongr (Nat.choose_symm hp).symm))ᵀ *
        (adjugateConjMatrix R n p)ᵀ := by
  rw [Matrix.lexCompoundAdjugate_eq_revMatrix, transpose_adjugateConjMatrix,
    adjugateConjMatrix_def]
  simp only [Matrix.mul_assoc]

/-- **Antimultiplicativity of higher adjugates (`main.tex:264`).**
For any `p ≤ n` and `A, B : Matrix (Fin n) (Fin n) R`,
`adj_p(A B) = adj_p(B) adj_p(A)`. -/
theorem lexCompoundAdjugate_mul_distrib {p n : ℕ} (hp : p ≤ n)
    (A B : Matrix (Fin n) (Fin n) R) :
    Matrix.lexCompoundAdjugate p hp (A * B) =
      Matrix.lexCompoundAdjugate p hp B * Matrix.lexCompoundAdjugate p hp A := by
  let e : Fin (n.choose p) ≃ Fin (n.choose (n - p)) := finCongr (Nat.choose_symm hp).symm
  rw [lexCompoundAdjugate_eq_conj p hp (A * B), lexCompoundAdjugate_eq_conj p hp B,
    lexCompoundAdjugate_eq_conj p hp A, Matrix.lexCompound_mul,
    ← Matrix.submatrix_mul_equiv _ _ e e e, Matrix.transpose_mul]
  calc adjugateConjMatrix R n p *
        (((Matrix.lexCompound (n - p) B).submatrix e e)ᵀ *
          ((Matrix.lexCompound (n - p) A).submatrix e e)ᵀ) *
        (adjugateConjMatrix R n p)ᵀ
      = adjugateConjMatrix R n p * ((Matrix.lexCompound (n - p) B).submatrix e e)ᵀ *
          ((adjugateConjMatrix R n p)ᵀ * adjugateConjMatrix R n p) *
          ((Matrix.lexCompound (n - p) A).submatrix e e)ᵀ *
          (adjugateConjMatrix R n p)ᵀ := by
        rw [transpose_mul_adjugateConjMatrix, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = _ := by simp only [e, Matrix.mul_assoc]

/-- **Higher adjugate of the identity matrix (`main.tex:251, 286`).** -/
@[scoped simp]
theorem lexCompoundAdjugate_one {p n : ℕ} (hp : p ≤ n) :
    Matrix.lexCompoundAdjugate p hp (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  rw [lexCompoundAdjugate_eq_conj p hp 1, Matrix.lexCompound_one, Matrix.submatrix_one_equiv,
    Matrix.transpose_one, Matrix.mul_one, adjugateConjMatrix_mul_transpose]

/-- **Scalar homogeneity of the `p`-th compound adjugate.** -/
theorem lexCompoundAdjugate_smul {p n : ℕ} (hp : p ≤ n) (c : R)
    (A : Matrix (Fin n) (Fin n) R) :
    Matrix.lexCompoundAdjugate p hp (c • A) =
      (c ^ (n - p)) • Matrix.lexCompoundAdjugate p hp A := by
  let e : Fin (n.choose p) ≃ Fin (n.choose (n - p)) := finCongr (Nat.choose_symm hp).symm
  have hsub : (c ^ (n - p) • Matrix.lexCompound (n - p) A).submatrix e e =
      c ^ (n - p) • (Matrix.lexCompound (n - p) A).submatrix e e := rfl
  rw [lexCompoundAdjugate_eq_conj p hp (c • A), lexCompoundAdjugate_eq_conj p hp A,
    Matrix.lexCompound_smul, hsub, Matrix.transpose_smul,
    Matrix.mul_smul, Matrix.smul_mul]

/-- **Degree-zero compound adjugate evaluation (`p = 0`).**
`adj_0(A) = (det A) I_1`. -/
@[scoped simp]
theorem lexCompoundAdjugate_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    Matrix.lexCompoundAdjugate 0 (Nat.zero_le n) A = A.det • 1 := by
  have h := Matrix.lexCompound_mul_lexCompoundAdjugate (Nat.zero_le n) A
  rwa [Matrix.lexCompound_zero, Matrix.one_mul] at h

/-- **Top-degree compound adjugate evaluation (`p = n`).**
`adj_n(A) = I_1`. -/
@[scoped simp]
theorem lexCompoundAdjugate_self {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    Matrix.lexCompoundAdjugate n le_rfl A = 1 := by
  have hsub : ((Matrix.lexCompound (n - n) A).submatrix
      (finCongr (Nat.choose_symm le_rfl).symm)
      (finCongr (Nat.choose_symm le_rfl).symm)) = 1 := by
    ext i j
    have hij : i = j := by
      have hi : i.val < 1 := Nat.choose_self n ▸ i.2
      have hj : j.val < 1 := Nat.choose_self n ▸ j.2
      exact Fin.ext (by omega)
    subst hij
    have hempty : IsEmpty (Fin (n - n)) := ⟨fun x ↦ by have hx := x.2; omega⟩
    rw [Matrix.submatrix_apply, Matrix.lexCompound_apply, Matrix.one_apply_eq, Matrix.det_isEmpty]
  rw [lexCompoundAdjugate_eq_conj n le_rfl A, hsub, Matrix.transpose_one, Matrix.mul_one,
    adjugateConjMatrix_mul_transpose]

/-- **Agreement of the first compound adjugate `adj_1(A)` with the classical adjugate `adj(A)`
(`main.tex:263`).** -/
theorem submatrix_lexCompoundAdjugate_one_eq_adjugate {n : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) R) :
    (Matrix.lexCompoundAdjugate 1 hn A).submatrix
      (finCongr (Nat.choose_one_right n).symm) (finCongr (Nat.choose_one_right n).symm) =
      A.adjugate := by
  apply Matrix.ext
  intro i j
  let e : Fin n ≃ Fin (n.choose 1) := finCongr (Nat.choose_one_right n).symm
  have hsign (k : Fin n) :
      ((Set.powersetCard.sign ((Set.powersetCard.lexFinChooseEquiv n 1).symm (e k)) : ℤ) : R) =
        (-1 : R) ^ (k : ℕ) := by
    have hset : ((Set.powersetCard.lexFinChooseEquiv n 1).symm (e k)) =
        ⟨{k}, Finset.card_singleton k⟩ := by
      ext x
      rw [Set.powersetCard.lexFinChooseEquiv_symm_one]
      simp [e]
    rw [hset, Set.powersetCard.sign_singleton, Units.val_pow_eq_pow_val, Units.val_neg,
      Units.val_one, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rw [Matrix.adjugate_eq_lexCodimOneCompound hn A]
  have hmid : Matrix.diagonal (fun k : Fin n ↦ (-1 : R) ^ (k : ℕ)) *
      Matrix.revMatrix n R * (Matrix.lexCodimOneCompound hn A)ᵀ * Matrix.revMatrix n R =
      Matrix.diagonal (fun k : Fin n ↦ (-1 : R) ^ (k : ℕ)) *
        (Matrix.lexCodimOneCompound hn A).antitranspose := by
    rw [← Matrix.revMatrix_mul_transpose_mul_revMatrix]
    simp only [Matrix.mul_assoc]
  rw [hmid, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.antitranspose_apply,
    Matrix.lexCodimOneCompound_apply, Matrix.submatrix_apply, Matrix.lexCompoundAdjugate_apply,
    hsign i, hsign j, Matrix.lexComplCompound_apply_eq_lexCompound]
  congr 1
  congr 1
  congr 1 <;> ext <;> simp [Fin.rev]

end HigherAdjugate

/-! ## 3. Prells–Friswell–Garvey Determinantal Sum Formula -/

section DeterminantalSumFormula

variable {R : Type*} [CommRing R]

private def rowSelect {n : ℕ} (A B : Matrix (Fin n) (Fin n) R) (S : Finset (Fin n)) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if i ∈ S then B i j else A i j

private lemma det_add_eq_sum_det_rowSelect {n : ℕ} (A B : Matrix (Fin n) (Fin n) R) :
    (A + B).det = ∑ S : Finset (Fin n), (rowSelect A B S).det := by
  rw [← Matrix.det_transpose (A + B)]
  simp_rw [← Matrix.det_transpose (rowSelect A B _), Matrix.det_apply]
  have hprod (σ : Equiv.Perm (Fin n)) :
      (∏ i : Fin n, (A + B)ᵀ (σ i) i) =
        ∑ S : Finset (Fin n), ∏ i : Fin n, (rowSelect A B S)ᵀ (σ i) i := by
    have h1 : (∏ i ∈ (Finset.univ : Finset (Fin n)), (B i (σ i) + A i (σ i))) =
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
          (∏ i ∈ S, B i (σ i)) * (∏ i ∈ Finset.univ \ S, A i (σ i)) :=
      Finset.prod_add (fun i ↦ B i (σ i)) (fun i ↦ A i (σ i)) Finset.univ
    have h2 : (∏ i : Fin n, (A + B)ᵀ (σ i) i) =
        ∏ i ∈ (Finset.univ : Finset (Fin n)), (B i (σ i) + A i (σ i)) := by
      refine Finset.prod_congr rfl fun i _ ↦ add_comm (A i (σ i)) (B i (σ i))
    rw [h2, h1, Finset.powerset_univ]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ S)
      (fun i ↦ (rowSelect A B S)ᵀ (σ i) i)]
    congr 1
    · rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [Matrix.transpose_apply, rowSelect, Matrix.of_apply,
        ite_eq_left_iff.mpr fun h ↦ False.elim (h hi)]
    · have hfilter : Finset.univ.filter (fun i : Fin n ↦ i ∉ S) = Finset.univ \ S := by
        ext i
        rw [Finset.mem_filter, Finset.mem_sdiff]
      rw [hfilter]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hiS : i ∉ S := (Finset.mem_sdiff.mp hi).2
      rw [Matrix.transpose_apply, rowSelect, Matrix.of_apply,
        ite_eq_right_iff.mpr fun h ↦ False.elim (hiS h)]
  simp_rw [hprod, Finset.smul_sum]
  rw [Finset.sum_comm]

private lemma sum_finset_eq_sum_fin_choose {n : ℕ} (f : Finset (Fin n) → R) :
    (∑ S : Finset (Fin n), f S) =
      ∑ k : Fin (n + 1), ∑ S : Set.powersetCard (Fin n) k.1, f S.val := by
  have hpart : (Finset.univ : Finset (Finset (Fin n))) =
      Finset.biUnion (Finset.univ : Finset (Fin (n + 1)))
        (fun k : Fin (n + 1) ↦ (Finset.univ : Finset (Fin n)).powersetCard k.1) := by
    ext S
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, true_iff]
    have hle : S.card ≤ n := by simpa using Finset.card_le_univ S
    exact ⟨⟨S.card, Nat.lt_succ_of_le hle⟩, rfl⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (n + 1))))
      (fun k : Fin (n + 1) ↦ (Finset.univ : Finset (Fin n)).powersetCard k.1) := by
    intro k₁ _ k₂ _ hk
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro S hS₁ hS₂
    rw [Finset.mem_powersetCard] at hS₁ hS₂
    exact hk (Fin.ext (hS₁.2.symm.trans hS₂.2))
  conv_lhs => rw [hpart]
  rw [Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  refine Finset.sum_bij (fun S hS ↦ (⟨S, (Finset.mem_powersetCard.mp hS).2⟩ :
      Set.powersetCard (Fin n) k.1))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun S _ ↦ ⟨S.val, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.prop⟩, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma orderEmbOfFin_congr_val {n k : ℕ} {U V : Finset (Fin n)} (hUV : U = V)
    (hU : U.card = k) (hV : V.card = k) :
    (U.orderEmbOfFin hU : Fin k → Fin n) = V.orderEmbOfFin hV := by
  subst hUV
  funext b
  exact Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl

private lemma det_rowSelect_eq_mul_entry {n k : ℕ} (hk : k ≤ n)
    (A B : Matrix (Fin n) (Fin n) R) (r : Fin (n.choose k)) :
    (rowSelect A B ((Set.powersetCard.lexFinChooseEquiv n k).symm r).val).det =
      (Matrix.lexCompound k B * Matrix.lexCompoundAdjugate k hk A) r r := by
  let e := Set.powersetCard.lexFinChooseEquiv n k
  let S := e.symm r
  have hS : S.val.card = k := Set.powersetCard.card_eq S
  rw [Matrix.det_eq_sign_mul_rowMinorSum (rowSelect A B S.val) S.val hS,
    Matrix.rowMinorSum_def, Finset.smul_sum, Matrix.mul_apply, ← e.sum_comp]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  have heT : e.symm (e T) = T := e.symm_apply_apply T
  have hSc : S.valᶜ.card = n - k := by
    rw [Finset.card_compl, Fintype.card_fin, Set.powersetCard.card_eq]
  have hTc : T.valᶜ.card = n - k := by
    rw [Finset.card_compl, Fintype.card_fin, Set.powersetCard.card_eq]
  have hsubB : ((rowSelect A B S.val).submatrix
      (S.val.orderEmbOfFin hS) (T.val.orderEmbOfFin T.prop)).det =
      Matrix.lexCompound k B r (e T) := by
    rw [Matrix.lexCompound_apply,
      ← Set.powersetCard.orderEmbOfFin_lexFinChooseEquiv_symm n k r,
      Set.powersetCard.lexOrderEmb_lexFinChooseEquiv]
    congr 1
    ext a b
    have ha : S.val.orderEmbOfFin hS a ∈ S.val := Finset.orderEmbOfFin_mem S.val hS a
    rw [Matrix.submatrix_apply, Matrix.submatrix_apply, rowSelect, Matrix.of_apply,
      ite_eq_left_iff.mpr fun h ↦ False.elim (h ha)]
    rfl
  have hsubA : ((rowSelect A B S.val).submatrix
      (S.valᶜ.orderEmbOfFin hSc) (T.valᶜ.orderEmbOfFin hTc)).det =
      Matrix.lexComplCompound k hk A r (e T) := by
    rw [Matrix.lexComplCompound_apply]
    have h1 : (rowSelect A B S.val).submatrix
        (S.valᶜ.orderEmbOfFin hSc) (T.valᶜ.orderEmbOfFin hTc) =
        A.submatrix (S.valᶜ.orderEmbOfFin hSc) (T.valᶜ.orderEmbOfFin hTc) := by
      ext a b
      have ha : S.valᶜ.orderEmbOfFin hSc a ∉ S.val :=
        Finset.mem_compl.mp (Finset.orderEmbOfFin_mem S.valᶜ hSc a)
      rw [Matrix.submatrix_apply, Matrix.submatrix_apply, rowSelect, Matrix.of_apply,
        ite_eq_right_iff.mpr fun h ↦ False.elim (ha h)]
    rw [h1]
    congr 2
    exact orderEmbOfFin_congr_val
      (congrArg (fun U : Set.powersetCard (Fin n) k ↦ U.valᶜ) heT.symm) hTc _
  rw [hsubB, hsubA, Matrix.lexCompoundAdjugate_apply, heT, Units.smul_def, Units.smul_def,
    zsmul_eq_mul, zsmul_eq_mul]
  ring

/-- **Prells–Friswell–Garvey determinantal sum formula (cited at `main.tex:397`).**
For any square matrices `A, B : Matrix (Fin n) (Fin n) R` over a commutative ring `R`,
`det(A + B) = ∑_{k=0}^n tr(adj_k(A) C_k(B))`. -/
theorem det_add_eq_sum_trace_lexCompoundAdjugate_mul_lexCompound {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) R) :
    (A + B).det =
      ∑ k : Fin (n + 1),
        (Matrix.lexCompoundAdjugate k.1 (Nat.le_of_lt_succ k.2) A *
          Matrix.lexCompound k.1 B).trace := by
  rw [det_add_eq_sum_det_rowSelect, sum_finset_eq_sum_fin_choose]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let e := Set.powersetCard.lexFinChooseEquiv n k.1
  rw [Matrix.trace_mul_comm, Matrix.trace, ← e.symm.sum_comp]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  exact det_rowSelect_eq_mul_entry (Nat.le_of_lt_succ k.2) A B r

end DeterminantalSumFormula

/-! ## 4. Ranks of Compound and Higher Adjugate Matrices (Lemma 2.5) -/

section RankAndBaskerLemma

variable {K : Type*} [Field K]

/-- **Rank of the `p`-th compound matrix over a field.**
For any `A : Matrix (Fin m) (Fin n) K`, `rank(compound p A) = (rank A).choose p`. -/
theorem rank_compound (p : ℕ) {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) :
    (Matrix.compound p A).rank = A.rank.choose p := by
  have hlin : (Matrix.compound p A).mulVecLin = A.mulVecLin.exteriorPowerCoords p := by
    rw [Matrix.compound_def]
    exact Matrix.toLin'_toMatrix' (A.mulVecLin.exteriorPowerCoords p)
  rw [Matrix.rank, hlin]
  have hequiv : LinearMap.range (A.mulVecLin.exteriorPowerCoords p) =
      (LinearMap.range (exteriorPower.map p A.mulVecLin)).map
        (exteriorPower.piEquiv K m p).toLinearMap := by
    ext y
    simp only [LinearMap.mem_range, Submodule.mem_map, LinearEquiv.coe_coe]
    refine ⟨fun ⟨v, hv⟩ ↦ ⟨exteriorPower.map p A.mulVecLin ((exteriorPower.piEquiv K n p).symm v),
      ⟨(exteriorPower.piEquiv K n p).symm v, rfl⟩, ?_⟩,
      fun ⟨z, ⟨x, hx⟩, hy⟩ ↦ ⟨exteriorPower.piEquiv K n p x, ?_⟩⟩
    · rw [← LinearMap.piEquiv_symm_exteriorPowerCoords, LinearEquiv.apply_symm_apply, hv]
    · rw [LinearMap.exteriorPowerCoords_piEquiv, hx, hy]
  rw [hequiv, ← LinearEquiv.finrank_eq
    ((exteriorPower.piEquiv K m p).submoduleMap
      (LinearMap.range (exteriorPower.map p A.mulVecLin)))]
  let f := A.mulVecLin
  have hfac : f = (LinearMap.range f).subtype ∘ₗ f.rangeRestrict := rfl
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f.rangeRestrict LinearMap.id
    (LinearMap.surjective_rangeRestrict f)
  have hsurj : Function.Surjective (exteriorPower.map p f.rangeRestrict) :=
    Function.RightInverse.surjective (g := exteriorPower.map p s) fun z ↦ by
      rw [← LinearMap.comp_apply, ← exteriorPower.map_comp, hs, exteriorPower.map_id,
        LinearMap.id_apply]
  have hrange : LinearMap.range (exteriorPower.map p f) =
      LinearMap.range (exteriorPower.map p (LinearMap.range f).subtype) := by
    calc LinearMap.range (exteriorPower.map p f)
        = LinearMap.range (exteriorPower.map p (LinearMap.range f).subtype ∘ₗ
            exteriorPower.map p f.rangeRestrict) := by
          rw [← exteriorPower.map_comp, ← hfac]
      _ = LinearMap.range (exteriorPower.map p (LinearMap.range f).subtype) :=
          LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hsurj)
  rw [hrange, TauCeti.exteriorPower.finrank_range_map (Submodule.injective_subtype _) p]
  rfl

/-- **Rank of the `p`-th lexicographic compound matrix over a field.**
For any `A : Matrix (Fin m) (Fin n) K`, `rank(C_p(A)) = (rank A).choose p`. -/
@[scoped simp]
theorem rank_lexCompound (p : ℕ) {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) :
    (Matrix.lexCompound p A).rank = A.rank.choose p := by
  rw [Matrix.lexCompound_eq_compound_submatrix, Matrix.rank_submatrix, rank_compound]

private lemma rank_mul_eq_of_isUnit {N : ℕ} (P Q M : Matrix (Fin N) (Fin N) K)
    {P' Q' : Matrix (Fin N) (Fin N) K} (hP : P' * P = 1) (hQ : Q * Q' = 1) :
    (P * M * Q).rank = M.rank := by
  apply le_antisymm
  · exact (Matrix.rank_mul_le_left _ Q).trans (Matrix.rank_mul_le_right P M)
  · have hM : M = P' * (P * M * Q) * Q' := by
      calc M = (P' * P) * M * (Q * Q') := by rw [hP, hQ, Matrix.one_mul, Matrix.mul_one]
        _ = P' * (P * M * Q) * Q' := by simp only [Matrix.mul_assoc]
    conv_lhs => rw [hM]
    exact (Matrix.rank_mul_le_left _ Q').trans (Matrix.rank_mul_le_right P' _)

/-- **Rank of the `p`-th compound adjugate over a field.**
For any `p ≤ n` and `A : Matrix (Fin n) (Fin n) K`,
`rank(adj_p(A)) = (rank A).choose (n - p)`. -/
@[scoped simp]
theorem rank_lexCompoundAdjugate {p n : ℕ} (hp : p ≤ n) (A : Matrix (Fin n) (Fin n) K) :
    (Matrix.lexCompoundAdjugate p hp A).rank = A.rank.choose (n - p) := by
  rw [lexCompoundAdjugate_eq_conj p hp A,
    rank_mul_eq_of_isUnit (adjugateConjMatrix K n p) (adjugateConjMatrix K n p)ᵀ _
      (transpose_mul_adjugateConjMatrix K n p) (transpose_mul_adjugateConjMatrix K n p),
    Matrix.rank_transpose, Matrix.rank_submatrix, rank_lexCompound]

/-- If `rank A < p`, every `p × p` minor of `A` vanishes and `C_p(A) = 0`. -/
theorem lexCompound_eq_zero_of_rank_lt {p m n : ℕ} {A : Matrix (Fin m) (Fin n) K}
    (hA : A.rank < p) :
    Matrix.lexCompound p A = 0 := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  have hle : A.rank ≤ q := Nat.le_of_lt_succ hA
  ext r c
  rw [Matrix.lexCompound_apply, Matrix.zero_apply]
  exact Matrix.rank_le_iff_forall_det_submatrix_eq_zero.mp hle
    (Set.powersetCard.lexOrderEmb m (q + 1) r).toEmbedding
    (Set.powersetCard.lexOrderEmb n (q + 1) c).toEmbedding

/-- **Lemma 2.5(1) (`main.tex:309`).**
If `A : Matrix (Fin n) (Fin n) K` has `rank A = n - k` (`k ≤ n`) and `j < k` (`j ≤ n`),
then `adj_j(A) = 0`. -/
theorem lexCompoundAdjugate_eq_zero_of_lt {n k j : ℕ} (hk : k ≤ n) (hj : j ≤ n)
    {A : Matrix (Fin n) (Fin n) K} (hA : A.rank = n - k) (hjk : j < k) :
    Matrix.lexCompoundAdjugate j hj A = 0 := by
  have hlt : A.rank < n - j := by omega
  have hsub : (0 : Matrix (Fin (n.choose (n - j))) (Fin (n.choose (n - j))) K).submatrix
      (finCongr (Nat.choose_symm hj).symm) (finCongr (Nat.choose_symm hj).symm) = 0 := rfl
  rw [lexCompoundAdjugate_eq_conj j hj A, lexCompound_eq_zero_of_rank_lt hlt,
    hsub, Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul]

/-- **Lemma 2.5(2) (`main.tex:310`).**
If `A : Matrix (Fin n) (Fin n) K` has `rank A = n - k` and `k ≤ j` (`j ≤ n`),
then `rank(adj_j(A)) = (n - k).choose (n - j)`. -/
theorem rank_lexCompoundAdjugate_of_le {n k j : ℕ} (hj : j ≤ n)
    {A : Matrix (Fin n) (Fin n) K} (hA : A.rank = n - k) :
    (Matrix.lexCompoundAdjugate j hj A).rank = (n - k).choose (n - j) := by
  rw [rank_lexCompoundAdjugate hj A, hA]

/-- **Lemma 2.5(3), forward direction (`main.tex:311`).**
If `A : Matrix (Fin n) (Fin n) K` has `rank A = n - k` (`k ≤ n`), then `rank(adj_k(A)) = 1`. -/
theorem rank_lexCompoundAdjugate_self_eq_one {n k : ℕ} (hk : k ≤ n)
    {A : Matrix (Fin n) (Fin n) K} (hA : A.rank = n - k) :
    (Matrix.lexCompoundAdjugate k hk A).rank = 1 := by
  rw [rank_lexCompoundAdjugate_of_le hk hA, Nat.choose_self]

private lemma nat_choose_eq_one_iff_of_pos {a b : ℕ} (hb : 1 ≤ b) :
    a.choose b = 1 ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ Nat.choose_self b⟩
  by_cases hlt : a < b
  · rw [Nat.choose_eq_zero_of_lt hlt] at h
    omega
  · by_cases hgt : b + 1 ≤ a
    · have hmono : (b + 1).choose b ≤ a.choose b := Nat.choose_le_choose b hgt
      rw [Nat.choose_succ_self_right] at hmono
      omega
    · omega

/-- **Lemma 2.5(3) (`main.tex:311`, biconditional rank characterization).**
For `k < n` (in particular `1 ≤ k ≤ n - 1`) and any `A : Matrix (Fin n) (Fin n) K` over a
field `K`, `rank(adj_k(A)) = 1` if and only if `rank A = n - k`. -/
theorem rank_lexCompoundAdjugate_eq_one_iff {n k : ℕ} (hk : k < n)
    (A : Matrix (Fin n) (Fin n) K) :
    (Matrix.lexCompoundAdjugate k hk.le A).rank = 1 ↔ A.rank = n - k := by
  have hnk : 1 ≤ n - k := by omega
  rw [rank_lexCompoundAdjugate hk.le A, nat_choose_eq_one_iff_of_pos hnk]

/-- **Combined statement of Lemma 2.5 (`main.tex:307–313`).**
Let `A ∈ K^{n × n}` and `k < n` (`1 ≤ k ≤ n - 1`). For any `j ≤ n`:
1. If `rank A = n - k` and `j < k`, then `adj_j(A) = 0`.
2. If `rank A = n - k` and `k ≤ j`, then `rank(adj_j(A)) = (n - k).choose (n - j)`.
3. `rank(adj_k(A)) = 1` if and only if `rank A = n - k`. -/
theorem lemma_ranks {n k j : ℕ} (hk : k < n) (hj : j ≤ n)
    (A : Matrix (Fin n) (Fin n) K) :
    (A.rank = n - k → j < k → Matrix.lexCompoundAdjugate j hj A = 0) ∧
      (A.rank = n - k → k ≤ j →
        (Matrix.lexCompoundAdjugate j hj A).rank = (n - k).choose (n - j)) ∧
      ((Matrix.lexCompoundAdjugate k hk.le A).rank = 1 ↔ A.rank = n - k) :=
  ⟨fun hA ↦ lexCompoundAdjugate_eq_zero_of_lt hk.le hj hA,
   fun hA _ ↦ rank_lexCompoundAdjugate_of_le hj hA,
   rank_lexCompoundAdjugate_eq_one_iff hk A⟩

/-- **Forward consequences of Lemma 2.5 (`main.tex:307–311`).**
Let `A ∈ K^{n × n}` satisfy `rank A = n - k` for some `k ≤ n`. Then for any `j ≤ n`:
1. If `j < k`, then `adj_j(A) = 0`.
2. If `k ≤ j`, then `rank(adj_j(A)) = (n - k).choose (n - j)`, and in particular
   `rank(adj_k(A)) = 1`. -/
theorem basker_lemma {n k j : ℕ} (hk : k ≤ n) (hj : j ≤ n)
    {A : Matrix (Fin n) (Fin n) K} (hA : A.rank = n - k) :
    (j < k → Matrix.lexCompoundAdjugate j hj A = 0) ∧
      (k ≤ j → (Matrix.lexCompoundAdjugate j hj A).rank = (n - k).choose (n - j)) ∧
      (Matrix.lexCompoundAdjugate k hk A).rank = 1 :=
  ⟨lexCompoundAdjugate_eq_zero_of_lt hk hj hA,
   fun _ ↦ rank_lexCompoundAdjugate_of_le hj hA,
   rank_lexCompoundAdjugate_self_eq_one hk hA⟩

end RankAndBaskerLemma

end Papers.arxiv_1912_06967

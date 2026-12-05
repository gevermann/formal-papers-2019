module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heike Faßbender, Martin Halwaß, "A note on
   the singular value decomposition of (skew-)involutory and (skew-)coninvolutory matrices",
   arXiv:1905.11106, https://arxiv.org/abs/1905.11106. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_1905_11106.Basic

import PaperLib.Analysis.Matrix.UnitarySVD
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.OrthogonalRows
import TauCeti.LinearAlgebra.Eigenspace.Semisimple

/-!
# Householder–Carpenter Theorem, Spectral Projectors, and 4×4 Involutory Example

Section 2 (lines 211–305) of Heike Faßbender and Martin Halwaß, *"On the singular value
decomposition of (skew-)involutory and (skew-)coninvolutory matrices"* (`arXiv:1905.11106`).

## Main declarations

- `idempotentMinus` and `idempotentPlus`, with `_def` lemmas, algebraic identities, idempotency,
  orthogonality, eigenspace dimension relations, characteristic-polynomial root multiplicities,
  and rank sum equal to the matrix dimension.
- `exists_orthonormal_cols_mul_conjTranspose_eq`,
  `IsInvolutory.exists_factorization_idempotentMinus`, and
  `IsInvolutory.exists_factorization_idempotentPlus`: full-rank factorizations `B = Q * Wᴴ`
  with orthonormal columns `Qᴴ * Q = 1` and `Wᴴ * Q = 1`.
- `householder_carpenter_idempotentMinus`, `householder_carpenter_idempotentPlus`, and
  `IsInvolutory.card_singularValues_eq_one_ge`: repaired Householder–Carpenter spectral and
  singular-value decomposition theorem (explicitly requiring `Qᴴ * Q = 1`, replacing `I_n` by
  `I_r` in `Wᴴ * W - 1`, and repairing the minimal multiplicity of `1` from `2n - r` to
  `n - 2r`).
- `householder_diag_one_neg_one_neg_one`: concrete `diagonal ![1, -1, -1]` illustration.
- `ex4A`, `ex4Utilde`, `ex4Vtilde`, `ex4U`, `ex4V`, `ex4W`, and `example_four_by_four_involutory`:
  concrete `4 × 4` involutory, Hermitian, unitary matrix and its two SVDs.

## Source correspondence

- `svd_invol_matrices_rev1.tex` (`arXiv:1905.11106`), Section 2:
  idempotent projectors and Theorem 1 (lines 211–239), `diag(+1, -1, -1)`
  illustration (lines 240–245), and `4 × 4` Example 2 (lines 266–305).
-/

public section

namespace Papers.arxiv_1905_11106

open Matrix
open scoped ComplexOrder InnerProductSpace MatrixOrder

section Projectors

variable {n : Type*} [DecidableEq n]

/-- The spectral projector `((2 : ℂ)⁻¹) • (1 - A)` onto the `(-1)`-eigenspace of an involutory
matrix `A`. -/
@[expose] noncomputable def idempotentMinus (A : Matrix n n ℂ) : Matrix n n ℂ :=
  ((2 : ℂ)⁻¹) • (1 - A)

/-- Definitional expansion of `idempotentMinus`. -/
theorem idempotentMinus_def (A : Matrix n n ℂ) :
    idempotentMinus A = ((2 : ℂ)⁻¹) • (1 - A) := by rfl

/-- The spectral projector `((2 : ℂ)⁻¹) • (1 + A)` onto the `1`-eigenspace of an involutory
matrix `A`. -/
@[expose] noncomputable def idempotentPlus (A : Matrix n n ℂ) : Matrix n n ℂ :=
  ((2 : ℂ)⁻¹) • (1 + A)

/-- Definitional expansion of `idempotentPlus`. -/
theorem idempotentPlus_def (A : Matrix n n ℂ) :
    idempotentPlus A = ((2 : ℂ)⁻¹) • (1 + A) := by rfl

/-- Negating `A` swaps `idempotentMinus` and `idempotentPlus`. -/
@[simp] theorem idempotentMinus_neg (A : Matrix n n ℂ) :
    idempotentMinus (-A) = idempotentPlus A := by
  rw [idempotentMinus_def, idempotentPlus_def, sub_neg_eq_add]

/-- Negating `A` swaps `idempotentPlus` and `idempotentMinus`. -/
@[simp] theorem idempotentPlus_neg (A : Matrix n n ℂ) :
    idempotentPlus (-A) = idempotentMinus A := by
  rw [idempotentPlus_def, idempotentMinus_def, ← sub_eq_add_neg]

/-- The two spectral projectors sum to the identity matrix. -/
theorem idempotentMinus_add_idempotentPlus (A : Matrix n n ℂ) :
    idempotentMinus A + idempotentPlus A = 1 := by
  rw [idempotentMinus_def, idempotentPlus_def, ← smul_add]
  ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
  ring

/-- The difference `idempotentPlus A - idempotentMinus A` recovers `A`. -/
theorem idempotentPlus_sub_idempotentMinus (A : Matrix n n ℂ) :
    idempotentPlus A - idempotentMinus A = A := by
  rw [idempotentPlus_def, idempotentMinus_def, ← smul_sub]
  ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
  ring

/-- Reconstructing `A` from `idempotentMinus A`: `1 - 2 • idempotentMinus A = A`. -/
theorem one_sub_two_smul_idempotentMinus (A : Matrix n n ℂ) :
    1 - 2 • idempotentMinus A = A := by
  rw [two_smul, idempotentMinus_def]
  ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Complex-scalar variant of `one_sub_two_smul_idempotentMinus`:
`1 - (2 : ℂ) • idempotentMinus A = A`. -/
theorem one_sub_two_complex_smul_idempotentMinus (A : Matrix n n ℂ) :
    1 - (2 : ℂ) • idempotentMinus A = A := by
  rw [idempotentMinus_def]
  ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- Reconstructing `A` from `idempotentPlus A`: `2 • idempotentPlus A - 1 = A`. -/
theorem two_smul_idempotentPlus_sub_one (A : Matrix n n ℂ) :
    2 • idempotentPlus A - 1 = A := by
  rw [two_smul, idempotentPlus_def]
  ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Complex-scalar variant of `two_smul_idempotentPlus_sub_one`:
`(2 : ℂ) • idempotentPlus A - 1 = A`. -/
theorem two_complex_smul_idempotentPlus_sub_one (A : Matrix n n ℂ) :
    (2 : ℂ) • idempotentPlus A - 1 = A := by
  rw [idempotentPlus_def]
  ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

section InvolutoryProjectors

variable [Fintype n]

/-- When `A` is involutory, `idempotentMinus A` is idempotent. -/
theorem IsInvolutory.isIdempotentElem_idempotentMinus {A : Matrix n n ℂ} (hA : IsInvolutory A) :
    IsIdempotentElem (idempotentMinus A) := by
  rw [isIdempotentElem_iff, idempotentMinus_def, smul_mul_smul_comm, sub_mul, mul_sub, mul_sub]
  simp only [Matrix.one_mul, Matrix.mul_one]
  rw [hA.mul_self]
  ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring

/-- When `A` is involutory, `idempotentPlus A` is idempotent. -/
theorem IsInvolutory.isIdempotentElem_idempotentPlus {A : Matrix n n ℂ} (hA : IsInvolutory A) :
    IsIdempotentElem (idempotentPlus A) := by
  simpa only [idempotentMinus_neg] using hA.neg.isIdempotentElem_idempotentMinus

/-- When `A` is involutory, `idempotentMinus A * idempotentPlus A = 0`. -/
theorem IsInvolutory.idempotentMinus_mul_idempotentPlus {A : Matrix n n ℂ} (hA : IsInvolutory A) :
    idempotentMinus A * idempotentPlus A = 0 := by
  rw [idempotentMinus_def, idempotentPlus_def, smul_mul_smul_comm, sub_mul, mul_add, mul_add]
  simp only [Matrix.one_mul, Matrix.mul_one]
  rw [hA.mul_self]
  ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.zero_apply,
    smul_eq_mul]
  ring

/-- When `A` is involutory, `idempotentPlus A * idempotentMinus A = 0`. -/
theorem IsInvolutory.idempotentPlus_mul_idempotentMinus {A : Matrix n n ℂ} (hA : IsInvolutory A) :
    idempotentPlus A * idempotentMinus A = 0 := by
  simpa only [idempotentMinus_neg, idempotentPlus_neg] using
    hA.neg.idempotentMinus_mul_idempotentPlus

private lemma mul_idempotentMinus_of_isInvolutory {A : Matrix n n ℂ} (hA : IsInvolutory A) :
    A * idempotentMinus A = -(idempotentMinus A) := by
  rw [idempotentMinus_def, Matrix.mul_smul, mul_sub, Matrix.mul_one, hA.mul_self,
    ← neg_sub 1 A, smul_neg]

private lemma mul_idempotentPlus_of_isInvolutory {A : Matrix n n ℂ} (hA : IsInvolutory A) :
    A * idempotentPlus A = idempotentPlus A := by
  rw [idempotentPlus_def, Matrix.mul_smul, mul_add, Matrix.mul_one, hA.mul_self, add_comm]

/-- For an involutory matrix `A`, the range of `idempotentMinus A` equals the `(-1)`-eigenspace
of `A.toLin'`. -/
theorem IsInvolutory.range_mulVecLin_idempotentMinus {A : Matrix n n ℂ} (hA : IsInvolutory A) :
    LinearMap.range (idempotentMinus A).mulVecLin = Module.End.eigenspace (toLin' A) (-1) := by
  ext y
  rw [LinearMap.mem_range, Module.End.mem_eigenspace_iff, toLin'_apply]
  refine ⟨?_, fun hy ↦ ⟨y, ?_⟩⟩
  · rintro ⟨x, rfl⟩
    rw [mulVecLin_apply, mulVec_mulVec, mul_idempotentMinus_of_isInvolutory hA, neg_mulVec,
      neg_one_smul]
  · rw [mulVecLin_apply, idempotentMinus_def, smul_mulVec, sub_mulVec, one_mulVec, hy,
      neg_one_smul, sub_neg_eq_add, ← two_smul ℂ y, smul_smul]
    norm_num

/-- For an involutory matrix `A`, the range of `idempotentPlus A` equals the `1`-eigenspace
of `A.toLin'`. -/
theorem IsInvolutory.range_mulVecLin_idempotentPlus {A : Matrix n n ℂ} (hA : IsInvolutory A) :
    LinearMap.range (idempotentPlus A).mulVecLin = Module.End.eigenspace (toLin' A) 1 := by
  have heig : Module.End.eigenspace (toLin' (-A)) (-1) = Module.End.eigenspace (toLin' A) 1 := by
    ext y; simp only [Module.End.mem_eigenspace_iff, toLin'_apply, neg_mulVec, neg_one_smul,
      one_smul, neg_inj]
  simpa only [idempotentMinus_neg, heig] using hA.neg.range_mulVecLin_idempotentMinus

/-- For an involutory matrix `A`, the rank of `idempotentMinus A` equals the dimension of the
`(-1)`-eigenspace of `A.toLin'`. -/
theorem IsInvolutory.rank_idempotentMinus_eq_finrank_eigenspace {A : Matrix n n ℂ}
    (hA : IsInvolutory A) :
    (idempotentMinus A).rank = Module.finrank ℂ (Module.End.eigenspace (toLin' A) (-1)) := by
  rw [Matrix.rank, hA.range_mulVecLin_idempotentMinus]

/-- For an involutory matrix `A`, the rank of `idempotentPlus A` equals the dimension of the
`1`-eigenspace of `A.toLin'`. -/
theorem IsInvolutory.rank_idempotentPlus_eq_finrank_eigenspace {A : Matrix n n ℂ}
    (hA : IsInvolutory A) :
    (idempotentPlus A).rank = Module.finrank ℂ (Module.End.eigenspace (toLin' A) 1) := by
  rw [Matrix.rank, hA.range_mulVecLin_idempotentPlus]

/-- For an involutory matrix `A`, the rank of `idempotentMinus A` equals the multiplicity of
`-1` as a root of `A.charpoly`. -/
theorem IsInvolutory.rank_idempotentMinus_eq_count_roots {A : Matrix n n ℂ}
    (hA : IsInvolutory A) :
    (idempotentMinus A).rank = A.charpoly.roots.count (-1) := by
  have hss : Module.End.IsSemisimple (toLin' A) :=
    Module.End.IsDiagonalizable.isSemisimple
      (Matrix.IsDiagonalizable.isDiagonalizable_toLin' hA.isDiagonalizable)
  rw [hA.rank_idempotentMinus_eq_finrank_eigenspace, Polynomial.count_roots, ← charpoly_toLin' A]
  exact (hss.isFinitelySemisimple.rootMultiplicity_charpoly (-1)).symm

/-- For an involutory matrix `A`, the rank of `idempotentPlus A` equals the multiplicity of
`1` as a root of `A.charpoly`. -/
theorem IsInvolutory.rank_idempotentPlus_eq_count_roots {A : Matrix n n ℂ} (hA : IsInvolutory A) :
    (idempotentPlus A).rank = A.charpoly.roots.count 1 := by
  have hss : Module.End.IsSemisimple (toLin' A) :=
    Module.End.IsDiagonalizable.isSemisimple
      (Matrix.IsDiagonalizable.isDiagonalizable_toLin' hA.isDiagonalizable)
  rw [hA.rank_idempotentPlus_eq_finrank_eigenspace, Polynomial.count_roots, ← charpoly_toLin' A]
  exact (hss.isFinitelySemisimple.rootMultiplicity_charpoly 1).symm

/-- For an involutory matrix `A`, the ranks of `idempotentMinus A` and `idempotentPlus A` sum
to `Fintype.card n`. -/
theorem IsInvolutory.rank_idempotentMinus_add_rank_idempotentPlus_card {A : Matrix n n ℂ}
    (hA : IsInvolutory A) :
    (idempotentMinus A).rank + (idempotentPlus A).rank = Fintype.card n := by
  let r₁ := LinearMap.range (idempotentMinus A).mulVecLin
  let r₂ := LinearMap.range (idempotentPlus A).mulVecLin
  have hsup : r₁ ⊔ r₂ = ⊤ := by
    rw [eq_top_iff]; intro x _
    have hx : x = (idempotentMinus A *ᵥ x) + (idempotentPlus A *ᵥ x) := by
      rw [← add_mulVec, idempotentMinus_add_idempotentPlus, one_mulVec]
    rw [hx]
    exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨x, rfl⟩)
      (Submodule.mem_sup_right ⟨x, rfl⟩)
  have hdisj : Disjoint r₁ r₂ := by
    rw [Submodule.disjoint_def]
    rintro z ⟨x, hx⟩ ⟨y, hy⟩
    have hz : idempotentMinus A *ᵥ z = z := by
      calc idempotentMinus A *ᵥ z
          = idempotentMinus A *ᵥ (idempotentMinus A *ᵥ x) := by rw [← hx, mulVecLin_apply]
        _ = idempotentMinus A *ᵥ x := by
            rw [mulVec_mulVec, hA.isIdempotentElem_idempotentMinus.eq]
        _ = z := hx
    rw [← hy, mulVecLin_apply, mulVec_mulVec, hA.idempotentMinus_mul_idempotentPlus,
      zero_mulVec] at hz
    exact hy.symm.trans hz.symm
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq r₁ r₂
  rw [hsup, hdisj.eq_bot, finrank_top, finrank_bot, add_zero, Module.finrank_pi] at hsum
  exact hsum.symm

/-- For an `n × n` involutory matrix `A`, the ranks of `idempotentMinus A` and `idempotentPlus A`
sum to `n`. -/
theorem IsInvolutory.rank_idempotentMinus_add_rank_idempotentPlus {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℂ} (hA : IsInvolutory A) :
    (idempotentMinus A).rank + (idempotentPlus A).rank = m := by
  simpa using hA.rank_idempotentMinus_add_rank_idempotentPlus_card

/-- For an `n × n` involutory matrix `A`, at least one of `idempotentMinus A` and
`idempotentPlus A` has rank at most `n / 2`. -/
theorem IsInvolutory.rank_idempotentMinus_le_or_rank_idempotentPlus_le {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℂ} (hA : IsInvolutory A) :
    (idempotentMinus A).rank ≤ m / 2 ∨ (idempotentPlus A).rank ≤ m / 2 := by
  have hsum := hA.rank_idempotentMinus_add_rank_idempotentPlus
  omega

end InvolutoryProjectors

end Projectors

section Factorizations

/-- Every `n × n` complex matrix `B` of rank `r` factors as `B = Q * Wᴴ` where
`Q, W : Matrix (Fin n) (Fin r) ℂ` satisfy `Qᴴ * Q = 1` and `W.rank = r`. -/
theorem exists_orthonormal_cols_mul_conjTranspose_eq {n r : ℕ} (B : Matrix (Fin n) (Fin n) ℂ)
    (hr : B.rank = r) :
    ∃ Q W : Matrix (Fin n) (Fin r) ℂ, Qᴴ * Q = 1 ∧ W.rank = r ∧ B = Q * Wᴴ := by
  classical
  let R := LinearMap.range B.toEuclideanLin
  have hfin : Module.finrank ℂ R = r := by
    rw [← Matrix.rank_eq_finrank_range_toEuclideanLin B, hr]
  let bR : OrthonormalBasis (Fin r) ℂ R :=
    (stdOrthonormalBasis ℂ R).reindex (finCongr hfin)
  let Q : Matrix (Fin n) (Fin r) ℂ := Matrix.of fun i j ↦ (bR j : EuclideanSpace ℂ (Fin n)).ofLp i
  have hQ : Qᴴ * Q = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hinner : ⟪(bR i : EuclideanSpace ℂ (Fin n)), (bR j : EuclideanSpace ℂ (Fin n))⟫_ℂ =
        if i = j then (1 : ℂ) else 0 := by
      simpa only [Submodule.coe_inner] using orthonormal_iff_ite.mp bR.orthonormal i j
    rw [← hinner, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [Q, conjTranspose_apply, of_apply, RCLike.inner_apply, RCLike.star_def]
    exact mul_comm _ _
  let W : Matrix (Fin n) (Fin r) ℂ := Bᴴ * Q
  have hB : B = Q * Wᴴ := by
    have hQQhB : Q * (Qᴴ * B) = B := by
      rw [← Matrix.mul_assoc]
      ext i k
      have hcol_mem : WithLp.toLp 2 (B.col k) ∈ R := by
        refine ⟨EuclideanSpace.single k 1, ?_⟩
        ext p
        simp [toLpLin_apply, EuclideanSpace.single, PiLp.ofLp_single]
      let y : R := ⟨WithLp.toLp 2 (B.col k), hcol_mem⟩
      have hy := bR.sum_repr' y
      have hy_val : (y : EuclideanSpace ℂ (Fin n)).ofLp =
          ∑ j : Fin r, ⟪bR j, y⟫_ℂ • (bR j : EuclideanSpace ℂ (Fin n)).ofLp := by
        have := congrArg (WithLp.ofLp ∘ Subtype.val) hy
        simpa [Function.comp_def] using this.symm
      have hinner (j : Fin r) : ⟪bR j, y⟫_ℂ = (Qᴴ * B) j k := by
        rw [Submodule.coe_inner, PiLp.inner_apply, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        simp only [Q, y, of_apply, conjTranspose_apply, RCLike.inner_apply, RCLike.star_def,
          col_apply]
        exact mul_comm _ _
      have hLHS : ((Q * Qᴴ) * B) i k =
          (∑ j : Fin r, (Qᴴ * B) j k • Q.col j) i := by
        rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Pi.smul_apply, col_apply, smul_eq_mul]
        exact mul_comm _ _
      rw [hLHS, Finset.sum_apply]
      have hyi := congrArg (fun f : Fin n → ℂ ↦ f i) hy_val
      simpa only [y, Q, hinner, of_apply, Pi.smul_apply, col_apply, smul_eq_mul,
        Finset.sum_apply, WithLp.ofLp_toLp] using hyi.symm
    calc B = Q * (Qᴴ * B) := hQQhB.symm
      _ = Q * (Bᴴ * Q)ᴴ := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
  have hWrank : W.rank = r := by
    refine le_antisymm (Matrix.rank_le_width W) ?_
    calc r = B.rank := hr.symm
      _ = (Q * Wᴴ).rank := by rw [hB]
      _ ≤ Wᴴ.rank := Matrix.rank_mul_le_right Q Wᴴ
      _ = W.rank := Matrix.rank_conjTranspose W
  exact ⟨Q, W, hQ, hWrank, hB⟩

/-- If an idempotent matrix `B : Matrix (Fin n) (Fin n) ℂ` of rank `r` factors as `B = Q * Wᴴ`
with `Qᴴ * Q = 1`, then automatically `W.rank = r` and `Wᴴ * Q = 1`. -/
theorem IsIdempotentElem.rank_and_conjTranspose_mul_eq_one {n r : ℕ}
    {B : Matrix (Fin n) (Fin n) ℂ} (hBidem : IsIdempotentElem B) (hrank : B.rank = r)
    {Q W : Matrix (Fin n) (Fin r) ℂ} (hQ : Qᴴ * Q = 1) (hB : B = Q * Wᴴ) :
    W.rank = r ∧ Wᴴ * Q = 1 := by
  have hWrank : W.rank = r := by
    refine le_antisymm (Matrix.rank_le_width W) ?_
    calc r = B.rank := hrank.symm
      _ = (Q * Wᴴ).rank := by rw [hB]
      _ ≤ Wᴴ.rank := Matrix.rank_mul_le_right Q Wᴴ
      _ = W.rank := Matrix.rank_conjTranspose W
  have hWh_rank : Wᴴ.rank = Fintype.card (Fin r) := by
    rw [Matrix.rank_conjTranspose, hWrank, Fintype.card_fin]
  have hsurj : Wᴴ.mulVec.Surjective := Matrix.mulVec_surjective_iff_rank_eq_card.mpr hWh_rank
  have hmul : (Wᴴ * Q - 1) * Wᴴ = 0 := by
    have hBsq : Q * (Wᴴ * Q) * Wᴴ = Q * Wᴴ := by
      calc Q * (Wᴴ * Q) * Wᴴ = (Q * Wᴴ) * (Q * Wᴴ) := by simp only [Matrix.mul_assoc]
        _ = Q * Wᴴ := by rw [← hB, hBidem.eq]
    have hQmul := congrArg (Qᴴ * ·) hBsq
    simp only [← Matrix.mul_assoc, hQ, Matrix.one_mul] at hQmul
    rw [Matrix.sub_mul, Matrix.one_mul, hQmul, sub_self]
  have hWQ : Wᴴ * Q = 1 := by
    rw [← sub_eq_zero]
    ext i j
    obtain ⟨x, hx⟩ := hsurj (Pi.single j 1)
    have hzero : (Wᴴ * Q - 1) *ᵥ (Pi.single j 1) = 0 := by
      rw [← hx, mulVec_mulVec, hmul, zero_mulVec]
    simpa [mulVec_single_one] using congrFun hzero i
  exact ⟨hWrank, hWQ⟩

/-- Existence of a full-rank orthonormal-column factorization of `idempotentMinus A` when `A`
is involutory. -/
theorem IsInvolutory.exists_factorization_idempotentMinus {n r : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsInvolutory A) (hrank : (idempotentMinus A).rank = r) :
    ∃ Q W : Matrix (Fin n) (Fin r) ℂ,
      Qᴴ * Q = 1 ∧ W.rank = r ∧ Wᴴ * Q = 1 ∧ idempotentMinus A = Q * Wᴴ := by
  obtain ⟨Q, W, hQ, hWrank, hB⟩ :=
    exists_orthonormal_cols_mul_conjTranspose_eq (idempotentMinus A) hrank
  obtain ⟨_, hWQ⟩ := IsIdempotentElem.rank_and_conjTranspose_mul_eq_one
    hA.isIdempotentElem_idempotentMinus hrank hQ hB
  exact ⟨Q, W, hQ, hWrank, hWQ, hB⟩

/-- Existence of a full-rank orthonormal-column factorization of `idempotentPlus A` when `A`
is involutory. -/
theorem IsInvolutory.exists_factorization_idempotentPlus {n r : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsInvolutory A) (hrank : (idempotentPlus A).rank = r) :
    ∃ Q W : Matrix (Fin n) (Fin r) ℂ,
      Qᴴ * Q = 1 ∧ W.rank = r ∧ Wᴴ * Q = 1 ∧ idempotentPlus A = Q * Wᴴ := by
  simpa only [idempotentMinus_neg] using
    hA.neg.exists_factorization_idempotentMinus (by simpa only [idempotentMinus_neg] using hrank)

end Factorizations

section HouseholderCarpenter

private def hcBlocksEquiv (r k : ℕ) : (Fin 2 × Fin r) ⊕ Fin k ≃ Fin r ⊕ (Fin r ⊕ Fin k) where
  toFun
    | Sum.inl (⟨0, _⟩, j) => Sum.inl j
    | Sum.inl (⟨1, _⟩, j) => Sum.inr (Sum.inl j)
    | Sum.inr t => Sum.inr (Sum.inr t)
  invFun
    | Sum.inl j => Sum.inl (0, j)
    | Sum.inr (Sum.inl j) => Sum.inl (1, j)
    | Sum.inr (Sum.inr t) => Sum.inr t
  left_inv x := by
    rcases x with ⟨i, j⟩ | t
    · fin_cases i <;> rfl
    · rfl
  right_inv x := by
    rcases x with j | j | t <;> rfl

private def hcOutEquiv (r k : ℕ) : Fin r ⊕ Fin k ⊕ Fin r ≃ (Fin 2 × Fin r) ⊕ Fin k where
  toFun
    | Sum.inl j => Sum.inl (0, j)
    | Sum.inr (Sum.inl t) => Sum.inr t
    | Sum.inr (Sum.inr j) => Sum.inl (1, j)
  invFun
    | Sum.inl (⟨0, _⟩, j) => Sum.inl j
    | Sum.inl (⟨1, _⟩, j) => Sum.inr (Sum.inr j)
    | Sum.inr t => Sum.inr (Sum.inl t)
  left_inv x := by
    rcases x with j | t | j <;> rfl
  right_inv x := by
    rcases x with ⟨i, j⟩ | t
    · fin_cases i <;> rfl
    · rfl

private noncomputable def hcBlockC (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then (-1 : ℂ) else
    if i = 0 ∧ j = 1 then -((2 : ℂ) * (t : ℂ)) else
    if i = 1 ∧ j = 1 then (1 : ℂ) else 0

private noncomputable def hcBlockU (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let r₀ := Real.sqrt (1 + t ^ 2)
  let a : ℂ := ((Real.sqrt ((r₀ - t) / (2 * r₀)) : ℝ) : ℂ)
  let b : ℂ := ((Real.sqrt ((r₀ + t) / (2 * r₀)) : ℝ) : ℂ)
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then -b else
    if i = 0 ∧ j = 1 then a else
    if i = 1 ∧ j = 0 then a else b

private noncomputable def hcBlockV (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let r₀ := Real.sqrt (1 + t ^ 2)
  let a : ℂ := ((Real.sqrt ((r₀ - t) / (2 * r₀)) : ℝ) : ℂ)
  let b : ℂ := ((Real.sqrt ((r₀ + t) / (2 * r₀)) : ℝ) : ℂ)
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then a else
    if i = 0 ∧ j = 1 then -b else
    if i = 1 ∧ j = 0 then b else a

private lemma hcBlock_arith {t : ℝ} (ht : 0 ≤ t) :
    let r₀ := Real.sqrt (1 + t ^ 2)
    let σ := r₀ + t
    let a := Real.sqrt ((r₀ - t) / (2 * r₀))
    let b := Real.sqrt ((r₀ + t) / (2 * r₀))
    1 ≤ σ ∧ 0 < r₀ ∧ σ⁻¹ = r₀ - t ∧
      a ^ 2 + b ^ 2 = 1 ∧ a * b = (2 * r₀)⁻¹ ∧
      b * σ * a + a * σ⁻¹ * b = 1 ∧
      b * σ * b - a * σ⁻¹ * a = 2 * t ∧
      a * σ * a - b * σ⁻¹ * b = 0 := by
  intro r₀ σ a b
  have hr0_sq : r₀ ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
  have ht_lt_r0 : t < r₀ := by nlinarith [Real.sqrt_nonneg (1 + t ^ 2)]
  have hr0_ge_one : 1 ≤ r₀ := by nlinarith [sq_nonneg t, Real.sqrt_nonneg (1 + t ^ 2)]
  have hr0_pos : 0 < r₀ := by linarith
  have hσ_ge_one : 1 ≤ σ := by linarith
  have hsub_pos : 0 < r₀ - t := sub_pos.mpr ht_lt_r0
  have hadd_pos : 0 < r₀ + t := by linarith
  have hmul_eq : (r₀ + t) * (r₀ - t) = 1 := by nlinarith
  have hσ_inv : σ⁻¹ = r₀ - t := inv_eq_of_mul_eq_one_right hmul_eq
  have ha_sq : a ^ 2 = (r₀ - t) / (2 * r₀) := Real.sq_sqrt (div_nonneg hsub_pos.le (by linarith))
  have hb_sq : b ^ 2 = (r₀ + t) / (2 * r₀) := Real.sq_sqrt (div_nonneg hadd_pos.le (by linarith))
  have hab_sq : a ^ 2 + b ^ 2 = 1 := by rw [ha_sq, hb_sq]; field_simp; ring
  have hab : a * b = (2 * r₀)⁻¹ := by
    have hprod : (a * b) ^ 2 = ((2 * r₀)⁻¹) ^ 2 := by
      rw [mul_pow, ha_sq, hb_sq]; field_simp; linear_combination hmul_eq
    exact (sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (inv_nonneg.mpr (by linarith))).mp hprod
  have h1 : b * σ * a + a * σ⁻¹ * b = 1 := by
    rw [hσ_inv]
    calc b * (r₀ + t) * a + a * (r₀ - t) * b = (a * b) * (2 * r₀) := by ring
      _ = 1 := by rw [hab, inv_mul_cancel₀ (by linarith)]
  have h2 : b * σ * b - a * σ⁻¹ * a = 2 * t := by
    rw [hσ_inv]
    calc b * (r₀ + t) * b - a * (r₀ - t) * a
        = b ^ 2 * (r₀ + t) - a ^ 2 * (r₀ - t) := by ring
      _ = ((r₀ + t) ^ 2 - (r₀ - t) ^ 2) / (2 * r₀) := by rw [hb_sq, ha_sq]; ring
      _ = 2 * t := by field_simp; ring
  have h3 : a * σ * a - b * σ⁻¹ * b = 0 := by
    rw [hσ_inv]
    calc a * (r₀ + t) * a - b * (r₀ - t) * b
        = a ^ 2 * (r₀ + t) - b ^ 2 * (r₀ - t) := by ring
      _ = 0 := by rw [ha_sq, hb_sq]; ring
  exact ⟨hσ_ge_one, hr0_pos, hσ_inv, hab_sq, hab, h1, h2, h3⟩

private lemma hcBlockU_aux_mem_unitary {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    (Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 0 then -(b : ℂ) else
      if i = 0 ∧ j = 1 then (a : ℂ) else
      if i = 1 ∧ j = 0 then (a : ℂ) else (b : ℂ)) ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply] <;>
    norm_cast
  · linear_combination hab
  · ring
  · ring
  · linear_combination hab

private lemma hcBlockV_aux_mem_unitary {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    (Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 0 then (a : ℂ) else
      if i = 0 ∧ j = 1 then -(b : ℂ) else
      if i = 1 ∧ j = 0 then (b : ℂ) else (a : ℂ)) ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply] <;>
    norm_cast
  · linear_combination hab
  · ring
  · ring
  · linear_combination hab

private lemma hcBlock_svd_aux {a b σ σinv t : ℝ}
    (h1 : b * σ * a + a * σinv * b = 1)
    (h2 : b * σ * b - a * σinv * a = 2 * t)
    (h3 : a * σ * a - b * σinv * b = 0) :
    (Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 0 then -(b : ℂ) else
        if i = 0 ∧ j = 1 then (a : ℂ) else
        if i = 1 ∧ j = 0 then (a : ℂ) else (b : ℂ)) *
      diagonal (fun i : Fin 2 ↦ if i = 0 then (σ : ℂ) else (σinv : ℂ)) *
      (Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 0 then (a : ℂ) else
        if i = 0 ∧ j = 1 then -(b : ℂ) else
        if i = 1 ∧ j = 0 then (b : ℂ) else (a : ℂ))ᴴ = hcBlockC t := by
  ext i j
  fin_cases i <;> fin_cases j
  · have h : (-(b * σ * a) + -(a * σinv * b) : ℝ) = -1 := by linarith
    simpa [hcBlockC, Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply, conjTranspose_apply]
      using congrArg Complex.ofReal h
  · have h : (-(b * σ * b) + a * σinv * a : ℝ) = -(2 * t) := by linarith
    simpa [hcBlockC, Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply, conjTranspose_apply]
      using congrArg Complex.ofReal h
  · have h : (a * σ * a + -(b * σinv * b) : ℝ) = 0 := by linarith
    simpa [hcBlockC, Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply, conjTranspose_apply]
      using congrArg Complex.ofReal h
  · have h : (a * σ * b + b * σinv * a : ℝ) = 1 := by linarith
    simpa [hcBlockC, Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply, conjTranspose_apply]
      using congrArg Complex.ofReal h

private lemma hcBlockU_mem_unitary {t : ℝ} (ht : 0 ≤ t) :
    hcBlockU t ∈ unitaryGroup (Fin 2) ℂ := by
  obtain ⟨_, _, _, hab_sq, _, _, _, _⟩ := hcBlock_arith ht
  exact hcBlockU_aux_mem_unitary hab_sq

private lemma hcBlockV_mem_unitary {t : ℝ} (ht : 0 ≤ t) :
    hcBlockV t ∈ unitaryGroup (Fin 2) ℂ := by
  obtain ⟨_, _, _, hab_sq, _, _, _, _⟩ := hcBlock_arith ht
  exact hcBlockV_aux_mem_unitary hab_sq

private lemma hcBlockU_mul_diag_mul_hcBlockV_conjTranspose {t : ℝ} (ht : 0 ≤ t) :
    let σ := Real.sqrt (1 + t ^ 2) + t
    hcBlockU t * diagonal (fun i : Fin 2 ↦ if i = 0 then (σ : ℂ) else ((σ⁻¹ : ℝ) : ℂ)) *
      (hcBlockV t)ᴴ = hcBlockC t := by
  obtain ⟨_, _, _, _, _, h1, h2, h3⟩ := hcBlock_arith ht
  exact hcBlock_svd_aux h1 h2 h3

private lemma singularValues_eq_of_unitary_svd_perm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    {U V : unitaryGroup (Fin n) ℂ} {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i)
    (hA : A = (U : Matrix (Fin n) (Fin n) ℂ) * diagonal (fun i ↦ (d i : ℂ)) *
      (V : Matrix (Fin n) (Fin n) ℂ)ᴴ) :
    ∃ π : Equiv.Perm (Fin n), ∀ k : Fin n, (toEuclideanLin A).singularValues k = d (π k) := by
  let π : Equiv.Perm (Fin n) := Tuple.sortDesc d
  refine ⟨π, fun k ↦ ?_⟩
  have hU_sv := Matrix.singularValues_toEuclideanLin_unitary_mul
    (diagonal (fun i ↦ (d i : ℂ)) * (V : Matrix (Fin n) (Fin n) ℂ)ᴴ) U
  have hV_sv := Matrix.singularValues_toEuclideanLin_mul_unitary
    (diagonal (fun i ↦ (d i : ℂ))) (star V)
  have hSV : (toEuclideanLin A).singularValues k =
      (toEuclideanLin (diagonal fun i ↦ (d i : ℂ))).singularValues k := by
    rw [hA, Matrix.mul_assoc, hU_sv]
    have hVs : ((star V : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) =
        (V : Matrix (Fin n) (Fin n) ℂ)ᴴ := rfl
    rw [← hVs, hV_sv]
  have hnorm (j : Fin n) : ‖(d j : ℂ)‖ = d j := Complex.norm_of_nonneg (hd j)
  have hπ : Antitone fun i : Fin n ↦ ‖(d (π i) : ℂ)‖ := fun i j hij ↦ by
    dsimp only
    rw [hnorm, hnorm]
    exact Tuple.antitone_sortDesc d hij
  have hdiag := Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin n) ℂ)
    (fun i ↦ (d i : ℂ)) π hπ k
  rw [← Matrix.toEuclideanLin_eq_toLin_orthonormal] at hdiag
  rw [hSV, hdiag, hnorm]

private lemma cfc_sqrt_unitary_diag {r : ℕ} (U : unitaryGroup (Fin r) ℂ) {g : Fin r → ℝ}
    (hg : ∀ j, 0 ≤ g j) :
    CFC.sqrt ((U : Matrix (Fin r) (Fin r) ℂ) * diagonal (fun j ↦ ((g j ^ 2 : ℝ) : ℂ)) *
        (U : Matrix (Fin r) (Fin r) ℂ)ᴴ) =
      (U : Matrix (Fin r) (Fin r) ℂ) * diagonal (fun j ↦ (g j : ℂ)) *
        (U : Matrix (Fin r) (Fin r) ℂ)ᴴ := by
  let B : Matrix (Fin r) (Fin r) ℂ :=
    (U : Matrix (Fin r) (Fin r) ℂ) * diagonal (fun j ↦ (g j : ℂ)) *
      (U : Matrix (Fin r) (Fin r) ℂ)ᴴ
  have hBpsd : B.PosSemidef :=
    (Matrix.posSemidef_unitary_mul_diagonal_mul_conjTranspose_iff U g).mpr hg
  have hBB : B * B = (U : Matrix (Fin r) (Fin r) ℂ) * diagonal (fun j ↦ ((g j ^ 2 : ℝ) : ℂ)) *
      (U : Matrix (Fin r) (Fin r) ℂ)ᴴ := by
    have hUhU : (U : Matrix (Fin r) (Fin r) ℂ)ᴴ * (U : Matrix (Fin r) (Fin r) ℂ) = 1 :=
      mem_unitaryGroup_iff'.mp U.property
    calc B * B = (U : Matrix (Fin r) (Fin r) ℂ) *
          (diagonal (fun j ↦ (g j : ℂ)) *
            ((U : Matrix (Fin r) (Fin r) ℂ)ᴴ * (U : Matrix (Fin r) (Fin r) ℂ)) *
            diagonal (fun j ↦ (g j : ℂ))) * (U : Matrix (Fin r) (Fin r) ℂ)ᴴ := by
          simp only [B, Matrix.mul_assoc]
      _ = _ := by
          rw [hUhU, Matrix.mul_one, diagonal_mul_diagonal]
          congr 2; exact congrArg diagonal (funext fun j ↦ by push_cast; ring)
  exact CFC.sqrt_unique hBB hBpsd.nonneg

private lemma fromBlocks_mem_unitaryGroup {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {A : Matrix α α ℂ} {D : Matrix β β ℂ}
    (hA : A ∈ unitaryGroup α ℂ) (hD : D ∈ unitaryGroup β ℂ) :
    fromBlocks A 0 0 D ∈ unitaryGroup (α ⊕ β) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, fromBlocks_conjTranspose, fromBlocks_multiply]
  simp only [conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    ← star_eq_conjTranspose, mem_unitaryGroup_iff.mp hA, mem_unitaryGroup_iff.mp hD,
    fromBlocks_one]

private lemma univ_val_sum (α β : Type*) [Fintype α] [Fintype β] :
    (Finset.univ.val : Multiset (α ⊕ β)) =
      (Finset.univ.val : Multiset α).map Sum.inl +
        (Finset.univ.val : Multiset β).map Sum.inr := by
  have hdisj : Disjoint ((Finset.univ : Finset α).map ⟨@Sum.inl α β, Sum.inl_injective⟩)
      ((Finset.univ : Finset β).map ⟨@Sum.inr α β, Sum.inr_injective⟩) := by
    rw [Finset.disjoint_left]
    rintro _ h1 h2
    simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
      true_and] at h1 h2
    obtain ⟨a, ha⟩ := h1
    obtain ⟨b, hb⟩ := h2
    exact absurd (ha.trans hb.symm) Sum.inl_ne_inr
  have huniv : (Finset.univ : Finset (α ⊕ β)) =
      ((Finset.univ : Finset α).map ⟨@Sum.inl α β, Sum.inl_injective⟩).disjUnion
        ((Finset.univ : Finset β).map ⟨@Sum.inr α β, Sum.inr_injective⟩) hdisj := by
    ext (a | b) <;> simp
  exact congrArg Finset.val huniv

/-- **Householder–Carpenter Theorem (`idempotentMinus` form, repaired)**:
Let `A` be an `n × n` involutory matrix with `B = idempotentMinus A` of rank `r ≤ n / 2`, and
suppose `B = Q * Wᴴ` where `Q, W : Matrix (Fin n) (Fin r) ℂ` with `Qᴴ * Q = 1` (requiring
orthonormal columns of `Q` repairs the missing condition in the paper). Then:
1. `W.rank = r` and `Wᴴ * Q = 1`;
2. `Wᴴ * W - 1` (of size `r × r`, repairing `I_n` to `I_r`) is positive semidefinite;
3. `H := CFC.sqrt (Wᴴ * W) + CFC.sqrt (Wᴴ * W - 1)` is Hermitian and unitarily diagonalizable with
   eigenvalues `σW : Fin r → ℝ` satisfying `∀ j, 1 ≤ σW j`;
4. The `n` singular values of `A` consist of `σW j` (`r` values), `1` (`n - 2 * r` values,
   repairing `2n - r`), and `(σW j)⁻¹` (`r` values), both up to a bijection and as a `Multiset ℝ`;
5. At least `n - 2 * r` singular values of `A` equal `1`. -/
theorem householder_carpenter_idempotentMinus {n r : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsInvolutory A) (hr : r ≤ n / 2) (hrank : (idempotentMinus A).rank = r)
    {Q W : Matrix (Fin n) (Fin r) ℂ} (hQ : Qᴴ * Q = 1) (hB : idempotentMinus A = Q * Wᴴ) :
    let H : Matrix (Fin r) (Fin r) ℂ := CFC.sqrt (Wᴴ * W) + CFC.sqrt (Wᴴ * W - 1)
    (W.rank = r ∧ Wᴴ * Q = 1) ∧
    (Wᴴ * W - 1 : Matrix (Fin r) (Fin r) ℂ).PosSemidef ∧
    H.IsHermitian ∧
    ∃ (U₁ : unitaryGroup (Fin r) ℂ) (σW : Fin r → ℝ),
      (∀ j, 1 ≤ σW j) ∧
      H = (U₁ : Matrix (Fin r) (Fin r) ℂ) * diagonal (fun j ↦ (σW j : ℂ)) *
        (U₁ : Matrix (Fin r) (Fin r) ℂ)ᴴ ∧
      (∃ e : Fin r ⊕ Fin (n - 2 * r) ⊕ Fin r ≃ Fin n,
        (∀ j, (toEuclideanLin A).singularValues (e (Sum.inl j)) = σW j) ∧
        (∀ k, (toEuclideanLin A).singularValues (e (Sum.inr (Sum.inl k))) = 1) ∧
        (∀ j, (toEuclideanLin A).singularValues (e (Sum.inr (Sum.inr j))) = (σW j)⁻¹)) ∧
      Finset.univ.val.map (fun i : Fin n ↦ (toEuclideanLin A).singularValues i) =
        Finset.univ.val.map σW + Multiset.replicate (n - 2 * r) 1 +
          Finset.univ.val.map (fun j ↦ (σW j)⁻¹) ∧
      n - 2 * r ≤
        (Finset.univ.filter fun i : Fin n ↦ (toEuclideanLin A).singularValues i = 1).card := by
  intro H
  obtain ⟨hWrank, hWQ⟩ := IsIdempotentElem.rank_and_conjTranspose_mul_eq_one
    hA.isIdempotentElem_idempotentMinus hrank hQ hB
  let m := n - r
  let k := n - 2 * r
  have hr_le_n : r ≤ n := by omega
  have hr_add_m : r + m = n := by omega
  have hr_add_k : r + k = m := by omega
  let e₁ : Fin r ⊕ Fin m ≃ Fin n := finSumFinEquiv.trans (finCongr hr_add_m)
  let e₂ : Fin r ⊕ Fin k ≃ Fin m := finSumFinEquiv.trans (finCongr hr_add_k)
  let e₁₂ : Fin r ⊕ (Fin r ⊕ Fin k) ≃ Fin n := (Equiv.sumCongr (Equiv.refl _) e₂).trans e₁
  have hQhQh : Qᴴ * (Qᴴ)ᴴ = 1 := by simpa only [conjTranspose_conjTranspose] using hQ
  obtain ⟨U₀, hU₀, hU₀sub⟩ := Matrix.exists_mul_conjTranspose_eq_one_and_submatrix_eq Qᴴ
    (e := fun j : Fin r ↦ e₁ (Sum.inl j)) (e₁.injective.comp Sum.inl_injective) hQhQh
  let U : unitaryGroup (Fin n) ℂ := ⟨U₀ᴴ, mem_unitaryGroup_iff'.mpr <| by
    simpa only [star_eq_conjTranspose, conjTranspose_conjTranspose] using hU₀⟩
  let Q₂ : Matrix (Fin n) (Fin m) ℂ := fun i l ↦ (U : Matrix (Fin n) (Fin n) ℂ) i (e₁ (Sum.inr l))
  let Ublk : Matrix (Fin n) (Fin r ⊕ Fin m) ℂ := fromCols Q Q₂
  have hUblk_eq : Ublk = (U : Matrix (Fin n) (Fin n) ℂ).submatrix id e₁ := by
    ext i x
    rcases x with j | l
    · have hj : U₀ (e₁ (Sum.inl j)) i = Qᴴ j i := by
        simpa only [submatrix_apply, id_eq] using congr_fun₂ hU₀sub j i
      simp only [Ublk, fromCols_apply_inl, submatrix_apply, id_eq, U, conjTranspose_apply, hj]
      simp
    · rfl
  have hUhU : (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * (U : Matrix (Fin n) (Fin n) ℂ) = 1 :=
    mem_unitaryGroup_iff'.mp U.property
  have hUUh : (U : Matrix (Fin n) (Fin n) ℂ) * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ = 1 :=
    mem_unitaryGroup_iff.mp U.property
  have hUblk_left : Ublkᴴ * Ublk = 1 := by
    ext x y
    rw [hUblk_eq, Matrix.mul_apply]
    simpa only [Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id_eq, Matrix.one_apply,
      e₁.apply_eq_iff_eq] using congr_fun₂ hUhU (e₁ x) (e₁ y)
  have hUblk_right : Ublk * Ublkᴴ = 1 := by
    ext i j
    rw [hUblk_eq, Matrix.mul_apply]
    simp only [submatrix_apply, id_eq, conjTranspose_apply]
    rw [e₁.sum_comp (fun a ↦ (U : Matrix (Fin n) (Fin n) ℂ) i a *
      star ((U : Matrix (Fin n) (Fin n) ℂ) j a))]
    simpa only [Matrix.mul_apply, conjTranspose_apply] using congr_fun₂ hUUh i j
  let X : Matrix (Fin r) (Fin m) ℂ := Wᴴ * Q₂
  have hWUblk : Wᴴ * Ublk = fromCols 1 X := by
    rw [show Ublk = fromCols Q Q₂ from rfl, mul_fromCols, hWQ]
  have hUblkQ : Ublkᴴ * Q = fromRows 1 0 := by
    have hQ₂Q : Q₂ᴴ * Q = 0 := by
      have := hUblk_left
      rw [show Ublk = fromCols Q Q₂ from rfl, conjTranspose_fromCols_eq_fromRows_conjTranspose,
        fromRows_mul_fromCols, ← fromBlocks_one, fromBlocks_inj] at this
      exact this.2.2.1
    rw [show Ublk = fromCols Q Q₂ from rfl, conjTranspose_fromCols_eq_fromRows_conjTranspose,
      fromRows_mul, hQ, hQ₂Q]
  have hWW_sub : Wᴴ * W - 1 = X * Xᴴ := by
    have hWW : Wᴴ * W = 1 + X * Xᴴ := by
      calc Wᴴ * W = (Wᴴ * Ublk) * (Wᴴ * Ublk)ᴴ := by
            simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc Ublk, hUblk_right, Matrix.one_mul]
        _ = fromCols 1 X * fromRows 1 Xᴴ := by
            rw [hWUblk, conjTranspose_fromCols_eq_fromRows_conjTranspose, conjTranspose_one]
        _ = 1 + X * Xᴴ := by rw [fromCols_mul_fromRows, Matrix.mul_one]
    rw [hWW, add_sub_cancel_left]
  have hPSD : (Wᴴ * W - 1 : Matrix (Fin r) (Fin r) ℂ).PosSemidef := by
    rw [hWW_sub]; exact Matrix.posSemidef_self_mul_conjTranspose X
  let X' : Matrix (Fin r) (Fin r ⊕ Fin k) ℂ := X.submatrix id e₂
  have hXXh : X * Xᴴ = X' * X'ᴴ := by
    ext i j
    simp only [X', Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id_eq]
    exact (e₂.sum_comp (fun a ↦ X i a * star (X j a))).symm
  obtain ⟨V₂, U₁, d, hd, hX'h⟩ := Matrix.exists_unitary_tall_svd X'ᴴ
  have hX' : X' = (U₁ : Matrix (Fin r) (Fin r) ℂ) *
      fromCols (diagonal fun j ↦ (d j : ℂ)) 0 *
      (V₂ : Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℂ)ᴴ := by
    have hct := congrArg conjTranspose hX'h
    rw [conjTranspose_conjTranspose, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_conjTranspose, conjTranspose_fromRows_eq_fromCols_conjTranspose,
      conjTranspose_zero] at hct
    rw [hct, Matrix.mul_assoc]
    congr 3
    rw [diagonal_conjTranspose]
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hWW_sub_diag : Wᴴ * W - 1 = (U₁ : Matrix (Fin r) (Fin r) ℂ) *
      diagonal (fun j ↦ ((d j ^ 2 : ℝ) : ℂ)) * (U₁ : Matrix (Fin r) (Fin r) ℂ)ᴴ := by
    have hV₂ : (V₂ : Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℂ)ᴴ *
        (V₂ : Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℂ) = 1 :=
      mem_unitaryGroup_iff'.mp V₂.property
    have hD_sq : diagonal (fun j ↦ (d j : ℂ)) * diagonal (fun j ↦ (d j : ℂ)) =
        diagonal (fun j ↦ ((d j ^ 2 : ℝ) : ℂ)) := by
      rw [diagonal_mul_diagonal]; congr 1; funext j; push_cast; ring
    have hDc : (diagonal fun j ↦ (d j : ℂ))ᴴ = diagonal fun j ↦ (d j : ℂ) := by
      rw [diagonal_conjTranspose]; congr 1; funext j; simp
    rw [hWW_sub, hXXh, hX', conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_fromCols_eq_fromRows_conjTranspose, conjTranspose_zero, hDc]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (V₂ : Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℂ)ᴴ, hV₂, Matrix.one_mul]
    rw [← Matrix.mul_assoc (fromCols (diagonal fun j ↦ (d j : ℂ))
        (0 : Matrix (Fin r) (Fin k) ℂ)),
      fromCols_mul_fromRows, Matrix.mul_zero, add_zero, hD_sq]
  have hWW_diag : Wᴴ * W = (U₁ : Matrix (Fin r) (Fin r) ℂ) *
      diagonal (fun j ↦ ((1 + d j ^ 2 : ℝ) : ℂ)) * (U₁ : Matrix (Fin r) (Fin r) ℂ)ᴴ := by
    have hU₁ : (U₁ : Matrix (Fin r) (Fin r) ℂ) * (U₁ : Matrix (Fin r) (Fin r) ℂ)ᴴ = 1 :=
      mem_unitaryGroup_iff.mp U₁.property
    calc Wᴴ * W = 1 + (Wᴴ * W - 1) := (add_sub_cancel 1 _).symm
      _ = (U₁ : Matrix (Fin r) (Fin r) ℂ) * 1 * (U₁ : Matrix (Fin r) (Fin r) ℂ)ᴴ +
            (U₁ : Matrix (Fin r) (Fin r) ℂ) * diagonal (fun j ↦ ((d j ^ 2 : ℝ) : ℂ)) *
              (U₁ : Matrix (Fin r) (Fin r) ℂ)ᴴ := by rw [Matrix.mul_one, hU₁, hWW_sub_diag]
      _ = _ := by
          rw [← Matrix.add_mul, ← Matrix.mul_add, ← diagonal_one, diagonal_add]
          congr 2; ext j; simp only [Complex.ofReal_add, Complex.ofReal_one]
  let σW : Fin r → ℝ := fun j ↦ Real.sqrt (1 + d j ^ 2) + d j
  have hσW_ge : ∀ j, 1 ≤ σW j := fun j ↦ (hcBlock_arith (hd j)).1
  have hsqrt1 : CFC.sqrt (Wᴴ * W) = (U₁ : Matrix (Fin r) (Fin r) ℂ) *
      diagonal (fun j ↦ (Real.sqrt (1 + d j ^ 2) : ℂ)) * (U₁ : Matrix (Fin r) (Fin r) ℂ)ᴴ := by
    have hsq : diagonal (fun j ↦ ((1 + d j ^ 2 : ℝ) : ℂ)) =
        diagonal (fun j ↦ (((Real.sqrt (1 + d j ^ 2)) ^ 2 : ℝ) : ℂ)) := by
      congr 1; ext j; rw [Real.sq_sqrt (by positivity)]
    rw [hWW_diag, hsq]
    exact cfc_sqrt_unitary_diag U₁ fun j ↦ Real.sqrt_nonneg _
  have hsqrt2 : CFC.sqrt (Wᴴ * W - 1) = (U₁ : Matrix (Fin r) (Fin r) ℂ) *
      diagonal (fun j ↦ (d j : ℂ)) * (U₁ : Matrix (Fin r) (Fin r) ℂ)ᴴ := by
    rw [hWW_sub_diag]; exact cfc_sqrt_unitary_diag U₁ hd
  have hH_eq : H = (U₁ : Matrix (Fin r) (Fin r) ℂ) * diagonal (fun j ↦ (σW j : ℂ)) *
      (U₁ : Matrix (Fin r) (Fin r) ℂ)ᴴ := by
    change CFC.sqrt (Wᴴ * W) + CFC.sqrt (Wᴴ * W - 1) = _
    rw [hsqrt1, hsqrt2, ← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]
    congr 2; exact congrArg diagonal (funext fun j ↦ by simp [σW])
  have hH_herm : H.IsHermitian := by
    rw [hH_eq]
    exact ((Matrix.posSemidef_unitary_mul_diagonal_mul_conjTranspose_iff U₁ σW).mpr
      fun j ↦ by linarith [hσW_ge j]).isHermitian
  -- Build the unitary SVD of `A` matching `σW`, `1`, `σW⁻¹`.
  have hUblkAUblk : Ublkᴴ * A * Ublk = fromBlocks (-1) (-(2 : ℂ) • X) 0 1 := by
    calc Ublkᴴ * A * Ublk
        = Ublkᴴ * (1 - (2 : ℂ) • (Q * Wᴴ)) * Ublk := by
            rw [← hB, one_sub_two_complex_smul_idempotentMinus]
      _ = Ublkᴴ * Ublk - (2 : ℂ) • ((Ublkᴴ * Q) * (Wᴴ * Ublk)) := by
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul]
            simp only [Matrix.mul_assoc]
      _ = fromBlocks 1 0 0 1 - (2 : ℂ) • fromBlocks 1 X 0 0 := by
            simp only [hUblk_left, ← fromBlocks_one, hUblkQ, hWUblk, fromRows_mul_fromCols,
              Matrix.mul_one, Matrix.zero_mul, Matrix.one_mul]
      _ = fromBlocks (-1) (-(2 : ℂ) • X) 0 1 := by
            ext (i | l) (j | k')
            · by_cases hij : i = j
              · simp [hij]; norm_num
              · simp [hij]
            · simp [neg_smul]
            · simp
            · by_cases hlk : l = k' <;> simp [hlk]
  let U₂ : Matrix (Fin n) (Fin r ⊕ (Fin r ⊕ Fin k)) ℂ :=
    (U : Matrix (Fin n) (Fin n) ℂ).submatrix id e₁₂
  have hU₂_eq : U₂ = Ublk.submatrix id (Equiv.sumCongr (Equiv.refl _) e₂) := by
    ext i x; rw [hUblk_eq]; rfl
  have hU₂AU₂ : U₂ᴴ * A * U₂ = fromBlocks (-1) (-(2 : ℂ) • X') 0 1 := by
    have hsub : U₂ᴴ * A * U₂ =
        (Ublkᴴ * A * Ublk).submatrix (Equiv.sumCongr (Equiv.refl _) e₂)
          (Equiv.sumCongr (Equiv.refl _) e₂) := by
      ext x y
      simp only [U₂, hU₂_eq, submatrix_apply, id_eq, Matrix.mul_apply, conjTranspose_apply]
    rw [hsub, hUblkAUblk]
    ext x y
    rcases x with i | i <;> rcases y with j | j <;>
      simp [X', Matrix.one_apply, e₂.apply_eq_iff_eq]
  let UV₁₂ : unitaryGroup (Fin r ⊕ (Fin r ⊕ Fin k)) ℂ :=
    ⟨fromBlocks (U₁ : Matrix (Fin r) (Fin r) ℂ) 0 0
        (V₂ : Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℂ),
      fromBlocks_mem_unitaryGroup U₁.property V₂.property⟩
  have hUV₁₂_conj : (UV₁₂ : Matrix _ _ ℂ)ᴴ * (U₂ᴴ * A * U₂) * (UV₁₂ : Matrix _ _ ℂ) =
      fromBlocks (-1) (-(2 : ℂ) • fromCols (diagonal fun j ↦ (d j : ℂ)) 0) 0 1 := by
    have hU₁hU₁ : (U₁ : Matrix (Fin r) (Fin r) ℂ)ᴴ * (U₁ : Matrix (Fin r) (Fin r) ℂ) = 1 :=
      mem_unitaryGroup_iff'.mp U₁.property
    have hV₂hV₂ : (V₂ : Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℂ)ᴴ *
        (V₂ : Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℂ) = 1 :=
      mem_unitaryGroup_iff'.mp V₂.property
    have hU₁hX'V₂ : (U₁ : Matrix (Fin r) (Fin r) ℂ)ᴴ * X' *
        (V₂ : Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℂ) =
        fromCols (diagonal fun j ↦ (d j : ℂ)) 0 := by
      rw [hX']; simp only [Matrix.mul_assoc]
      rw [hV₂hV₂, Matrix.mul_one, ← Matrix.mul_assoc, hU₁hU₁, Matrix.one_mul]
    rw [hU₂AU₂]
    change (fromBlocks (U₁ : Matrix (Fin r) (Fin r) ℂ) 0 0
        (V₂ : Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℂ))ᴴ *
        fromBlocks (-1) (-(2 : ℂ) • X') 0 1 *
        fromBlocks (U₁ : Matrix (Fin r) (Fin r) ℂ) 0 0
          (V₂ : Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℂ) = _
    rw [fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply]
    simp only [conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, neg_zero,
      smul_zero, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one, hU₁hU₁, hV₂hV₂, Matrix.mul_smul,
      Matrix.smul_mul, hU₁hX'V₂]
  let Mblk : Matrix ((Fin 2 × Fin r) ⊕ Fin k) ((Fin 2 × Fin r) ⊕ Fin k) ℂ :=
    fromBlocks (Matrix.blockDiagonal fun j : Fin r ↦ hcBlockC (d j)) 0 0 1
  have hMblk_sub :
      (fromBlocks (-1) (-(2 : ℂ) • fromCols (diagonal fun j ↦ (d j : ℂ)) 0) 0 1).submatrix
        (hcBlocksEquiv r k) (hcBlocksEquiv r k) = Mblk := by
    ext x y
    rcases x with ⟨i, j⟩ | t <;> rcases y with ⟨i', j'⟩ | t'
    · fin_cases i <;> fin_cases i'
      · by_cases hjj' : j = j' <;>
          simp [hcBlocksEquiv, Mblk, hcBlockC, Matrix.blockDiagonal_apply, hjj']
      · by_cases hjj' : j = j' <;>
          simp [hcBlocksEquiv, Mblk, hcBlockC, Matrix.blockDiagonal_apply, hjj']
      · by_cases hjj' : j = j' <;>
          simp [hcBlocksEquiv, Mblk, hcBlockC, Matrix.blockDiagonal_apply, hjj']
      · by_cases hjj' : j = j' <;>
          simp [hcBlocksEquiv, Mblk, hcBlockC, Matrix.blockDiagonal_apply, hjj']
    · fin_cases i <;> simp [hcBlocksEquiv, Mblk]
    · fin_cases i' <;> simp [hcBlocksEquiv, Mblk]
    · by_cases htt' : t = t' <;> simp [hcBlocksEquiv, Mblk, htt']
  let U_blk : unitaryGroup ((Fin 2 × Fin r) ⊕ Fin k) ℂ :=
    ⟨fromBlocks (Matrix.blockDiagonal fun j : Fin r ↦ hcBlockU (d j)) 0 0 1,
      fromBlocks_mem_unitaryGroup (by
        rw [mem_unitaryGroup_iff, star_eq_conjTranspose, blockDiagonal_conjTranspose,
          ← blockDiagonal_mul, ← blockDiagonal_one, blockDiagonal_inj]
        funext j; exact mem_unitaryGroup_iff.mp (hcBlockU_mem_unitary (hd j)))
        (Submonoid.one_mem _)⟩
  let V_blk : unitaryGroup ((Fin 2 × Fin r) ⊕ Fin k) ℂ :=
    ⟨fromBlocks (Matrix.blockDiagonal fun j : Fin r ↦ hcBlockV (d j)) 0 0 1,
      fromBlocks_mem_unitaryGroup (by
        rw [mem_unitaryGroup_iff, star_eq_conjTranspose, blockDiagonal_conjTranspose,
          ← blockDiagonal_mul, ← blockDiagonal_one, blockDiagonal_inj]
        funext j; exact mem_unitaryGroup_iff.mp (hcBlockV_mem_unitary (hd j)))
        (Submonoid.one_mem _)⟩
  let d_blk : (Fin 2 × Fin r) ⊕ Fin k → ℝ :=
    Sum.elim (fun p : Fin 2 × Fin r ↦ if p.1 = 0 then σW p.2 else (σW p.2)⁻¹) (fun _ ↦ 1)
  have hd_blk_nonneg : ∀ x, 0 ≤ d_blk x := by
    rintro (⟨i, j⟩ | t)
    · fin_cases i
      · simp [d_blk]; linarith [hσW_ge j]
      · simp [d_blk]; linarith [hσW_ge j]
    · simp [d_blk]
  have hMblk_svd : Mblk = (U_blk : Matrix _ _ ℂ) * diagonal (fun x ↦ (d_blk x : ℂ)) *
      (V_blk : Matrix _ _ ℂ)ᴴ := by
    have hD_blk : diagonal (fun x ↦ (d_blk x : ℂ)) =
        fromBlocks (Matrix.blockDiagonal fun j : Fin r ↦
          diagonal fun i : Fin 2 ↦ if i = 0 then (σW j : ℂ) else (((σW j)⁻¹ : ℝ) : ℂ))
          0 0 1 := by
      rw [blockDiagonal_diagonal, ← diagonal_one, fromBlocks_diagonal]
      congr 1
      ext (⟨i, j⟩ | t)
      · fin_cases i <;> simp [d_blk]
      · simp [d_blk]
    rw [hD_blk]
    change fromBlocks (Matrix.blockDiagonal fun j ↦ hcBlockC (d j)) 0 0 1 =
      fromBlocks (Matrix.blockDiagonal fun j ↦ hcBlockU (d j)) 0 0 1 *
        fromBlocks (Matrix.blockDiagonal fun j ↦
          diagonal fun i : Fin 2 ↦ if i = 0 then (σW j : ℂ) else (((σW j)⁻¹ : ℝ) : ℂ)) 0 0 1 *
        (fromBlocks (Matrix.blockDiagonal fun j ↦ hcBlockV (d j)) 0 0 1)ᴴ
    rw [fromBlocks_conjTranspose, conjTranspose_one, blockDiagonal_conjTranspose,
      fromBlocks_multiply, fromBlocks_multiply]
    simp only [conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.mul_one, ← blockDiagonal_mul]
    congr 1; congr 1; funext j
    exact (hcBlockU_mul_diag_mul_hcBlockV_conjTranspose (hd j)).symm
  let e_tot : (Fin 2 × Fin r) ⊕ Fin k ≃ Fin n := (hcBlocksEquiv r k).trans e₁₂
  let U_UV : unitaryGroup (Fin n) ℂ :=
    ⟨Matrix.reindex e₁₂ e₁₂ (UV₁₂ : Matrix _ _ ℂ),
      submatrix_equiv_mem_unitary.mpr UV₁₂.property⟩
  let U_fin : unitaryGroup (Fin n) ℂ :=
    ⟨Matrix.reindex e_tot e_tot (U_blk : Matrix _ _ ℂ),
      submatrix_equiv_mem_unitary.mpr U_blk.property⟩
  let V_fin : unitaryGroup (Fin n) ℂ :=
    ⟨Matrix.reindex e_tot e_tot (V_blk : Matrix _ _ ℂ),
      submatrix_equiv_mem_unitary.mpr V_blk.property⟩
  let d_fin : Fin n → ℝ := d_blk ∘ e_tot.symm
  have hA_svd : A = ((U * U_UV * U_fin : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
      diagonal (fun i ↦ (d_fin i : ℂ)) *
      ((U * U_UV * V_fin : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
    have hre_mul {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) (M N : Matrix α α ℂ) :
        Matrix.reindex e e (M * N) = Matrix.reindex e e M * Matrix.reindex e e N := by
      simp only [Matrix.reindex_apply]
      exact (submatrix_mul_equiv M N e.symm e.symm e.symm).symm
    have h1 : (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * A * (U : Matrix (Fin n) (Fin n) ℂ) =
        Matrix.reindex e₁₂ e₁₂ (U₂ᴴ * A * U₂) := by
      ext i j; simp [U₂, Matrix.mul_apply]
    have h2 : U₂ᴴ * A * U₂ = (UV₁₂ : Matrix _ _ ℂ) *
        Matrix.reindex (hcBlocksEquiv r k) (hcBlocksEquiv r k) Mblk *
        (UV₁₂ : Matrix _ _ ℂ)ᴴ := by
      have hM_re : Matrix.reindex (hcBlocksEquiv r k) (hcBlocksEquiv r k) Mblk =
          (UV₁₂ : Matrix _ _ ℂ)ᴴ * (U₂ᴴ * A * U₂) * (UV₁₂ : Matrix _ _ ℂ) := by
        rw [hUV₁₂_conj, ← hMblk_sub]; ext x y; simp
      rw [hM_re]
      have hUVl : (UV₁₂ : Matrix (Fin r ⊕ Fin r ⊕ Fin k) (Fin r ⊕ Fin r ⊕ Fin k) ℂ) *
          (UV₁₂ : Matrix (Fin r ⊕ Fin r ⊕ Fin k) (Fin r ⊕ Fin r ⊕ Fin k) ℂ)ᴴ = 1 := by
        simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp UV₁₂.property
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (UV₁₂ : Matrix (Fin r ⊕ Fin r ⊕ Fin k) (Fin r ⊕ Fin r ⊕ Fin k) ℂ)ᴴ,
        Matrix.mul_assoc, hUVl, Matrix.mul_one,
        ← Matrix.mul_assoc (UV₁₂ : Matrix (Fin r ⊕ Fin r ⊕ Fin k) (Fin r ⊕ Fin r ⊕ Fin k) ℂ),
        hUVl, Matrix.one_mul]
    have hM_re_tot : Matrix.reindex e₁₂ e₁₂
        (Matrix.reindex (hcBlocksEquiv r k) (hcBlocksEquiv r k) Mblk) =
        Matrix.reindex e_tot e_tot Mblk := by
      ext i j; simp [e_tot]
    have hA_conj : (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * A * (U : Matrix (Fin n) (Fin n) ℂ) =
        (U_UV : Matrix (Fin n) (Fin n) ℂ) * (U_fin : Matrix (Fin n) (Fin n) ℂ) *
          diagonal (fun i ↦ (d_fin i : ℂ)) * (V_fin : Matrix (Fin n) (Fin n) ℂ)ᴴ *
          (U_UV : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
      have hre_ct {α β : Type} (e : α ≃ β) (M : Matrix α α ℂ) :
          (Matrix.reindex e e M)ᴴ = Matrix.reindex e e Mᴴ := by
        simp only [Matrix.reindex_apply, conjTranspose_submatrix]
      have hD_re : Matrix.reindex e_tot e_tot (diagonal fun x ↦ (d_blk x : ℂ)) =
          diagonal fun i ↦ (d_fin i : ℂ) := by
        ext i j; by_cases hij : i = j
        · subst hij; simp [d_fin]
        · simp [hij, e_tot.symm.injective.ne hij]
      rw [h1, h2, hre_mul e₁₂, hre_mul e₁₂, hM_re_tot, hMblk_svd, hre_mul e_tot, hre_mul e_tot,
        hD_re]
      simp only [U_UV, U_fin, V_fin, hre_ct, Matrix.mul_assoc]
    have hA_fin : A = (U : Matrix (Fin n) (Fin n) ℂ) *
        ((U : Matrix (Fin n) (Fin n) ℂ)ᴴ * A * (U : Matrix (Fin n) (Fin n) ℂ)) *
        (U : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
      simp only [Matrix.mul_assoc, hUUh, Matrix.mul_one]
      rw [← Matrix.mul_assoc (U : Matrix (Fin n) (Fin n) ℂ), hUUh, Matrix.one_mul]
    rw [hA_fin, hA_conj]
    simp only [UnitaryGroup.mul_val, conjTranspose_mul, Matrix.mul_assoc]
  obtain ⟨π, hπ⟩ := singularValues_eq_of_unitary_svd_perm
    (fun i ↦ hd_blk_nonneg (e_tot.symm i)) hA_svd
  let e : Fin r ⊕ Fin k ⊕ Fin r ≃ Fin n := ((hcOutEquiv r k).trans e_tot).trans π.symm
  have he_spec : ∀ x, (toEuclideanLin A).singularValues (e x) =
      Sum.elim σW (Sum.elim (fun _ ↦ (1 : ℝ)) (fun j ↦ (σW j)⁻¹)) x := by
    intro x
    simp only [e, Equiv.trans_apply, hπ, Equiv.apply_symm_apply]
    rcases x with j | t | j <;> simp [hcOutEquiv, d_blk]
  have hmult : Finset.univ.val.map (fun i : Fin n ↦ (toEuclideanLin A).singularValues i) =
      Finset.univ.val.map σW + Multiset.replicate k 1 +
        Finset.univ.val.map (fun j ↦ (σW j)⁻¹) := by
    have he_univ : (Finset.univ.val : Multiset (Fin n)) =
        (Finset.univ.val : Multiset (Fin r ⊕ Fin k ⊕ Fin r)).map e := by
      rw [← Finset.map_univ_equiv e]; rfl
    have he_fun : (fun i : Fin n ↦ (toEuclideanLin A).singularValues i) ∘ e =
        Sum.elim σW (Sum.elim (fun _ ↦ (1 : ℝ)) (fun j ↦ (σW j)⁻¹)) := funext he_spec
    rw [he_univ, Multiset.map_map, he_fun, univ_val_sum, Multiset.map_add, Multiset.map_map,
      Multiset.map_map, univ_val_sum, Multiset.map_add, Multiset.map_map, Multiset.map_map]
    simp [← add_assoc, Multiset.map_const']
  have hcard : k ≤
      (Finset.univ.filter fun i : Fin n ↦ (toEuclideanLin A).singularValues i = 1).card := by
    have hinj : Function.Injective (fun t : Fin k ↦ e (Sum.inr (Sum.inl t))) :=
      e.injective.comp (Sum.inr_injective.comp Sum.inl_injective)
    calc k = Fintype.card (Fin k) := (Fintype.card_fin k).symm
      _ = (Finset.univ.image fun t : Fin k ↦ e (Sum.inr (Sum.inl t))).card :=
          (Finset.card_image_of_injective Finset.univ hinj).symm
      _ ≤ (Finset.univ.filter fun i : Fin n ↦ (toEuclideanLin A).singularValues i = 1).card :=
          Finset.card_le_card fun i hi ↦ by
            obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hi
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_spec (Sum.inr (Sum.inl t))⟩
  exact ⟨⟨hWrank, hWQ⟩, hPSD, hH_herm, U₁, σW, hσW_ge, hH_eq,
    ⟨e, fun j ↦ he_spec (Sum.inl j), fun t ↦ he_spec (Sum.inr (Sum.inl t)),
      fun j ↦ he_spec (Sum.inr (Sum.inr j))⟩, hmult, hcard⟩

/-- **Householder–Carpenter Theorem (`idempotentPlus` form, repaired)**:
identical conclusion to `householder_carpenter_idempotentMinus` when `B = idempotentPlus A` has
rank `r ≤ n / 2` and `B = Q * Wᴴ` with `Qᴴ * Q = 1`. -/
theorem householder_carpenter_idempotentPlus {n r : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsInvolutory A) (hr : r ≤ n / 2) (hrank : (idempotentPlus A).rank = r)
    {Q W : Matrix (Fin n) (Fin r) ℂ} (hQ : Qᴴ * Q = 1) (hB : idempotentPlus A = Q * Wᴴ) :
    let H : Matrix (Fin r) (Fin r) ℂ := CFC.sqrt (Wᴴ * W) + CFC.sqrt (Wᴴ * W - 1)
    (W.rank = r ∧ Wᴴ * Q = 1) ∧
    (Wᴴ * W - 1 : Matrix (Fin r) (Fin r) ℂ).PosSemidef ∧
    H.IsHermitian ∧
    ∃ (U₁ : unitaryGroup (Fin r) ℂ) (σW : Fin r → ℝ),
      (∀ j, 1 ≤ σW j) ∧
      H = (U₁ : Matrix (Fin r) (Fin r) ℂ) * diagonal (fun j ↦ (σW j : ℂ)) *
        (U₁ : Matrix (Fin r) (Fin r) ℂ)ᴴ ∧
      (∃ e : Fin r ⊕ Fin (n - 2 * r) ⊕ Fin r ≃ Fin n,
        (∀ j, (toEuclideanLin A).singularValues (e (Sum.inl j)) = σW j) ∧
        (∀ k, (toEuclideanLin A).singularValues (e (Sum.inr (Sum.inl k))) = 1) ∧
        (∀ j, (toEuclideanLin A).singularValues (e (Sum.inr (Sum.inr j))) = (σW j)⁻¹)) ∧
      Finset.univ.val.map (fun i : Fin n ↦ (toEuclideanLin A).singularValues i) =
        Finset.univ.val.map σW + Multiset.replicate (n - 2 * r) 1 +
          Finset.univ.val.map (fun j ↦ (σW j)⁻¹) ∧
      n - 2 * r ≤
        (Finset.univ.filter fun i : Fin n ↦ (toEuclideanLin A).singularValues i = 1).card := by
  have hneg := householder_carpenter_idempotentMinus hA.neg hr
    (by simpa only [idempotentMinus_neg] using hrank) hQ
    (by simpa only [idempotentMinus_neg] using hB)
  simpa only [singularValues_neg] using hneg

/-- **Repaired minimal multiplicity of singular value `1`**: for every `n × n` involutory matrix
`A`, the number of singular values equal to `1` is at least `n - 2 * min r₁ r₂`, where
`r₁ = (idempotentMinus A).rank` and `r₂ = (idempotentPlus A).rank`. -/
theorem IsInvolutory.card_singularValues_eq_one_ge {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsInvolutory A) :
    n - 2 * min (idempotentMinus A).rank (idempotentPlus A).rank ≤
      (Finset.univ.filter fun i : Fin n ↦ (toEuclideanLin A).singularValues i = 1).card := by
  rcases hA.rank_idempotentMinus_le_or_rank_idempotentPlus_le with hr₁ | hr₂
  · have hmin : min (idempotentMinus A).rank (idempotentPlus A).rank = (idempotentMinus A).rank :=
      min_eq_left (by have := hA.rank_idempotentMinus_add_rank_idempotentPlus; omega)
    rw [hmin]
    obtain ⟨Q, W, hQ, _, _, hB⟩ := hA.exists_factorization_idempotentMinus rfl
    obtain ⟨_, _, _, _, _, _, _, _, _, hcard⟩ :=
      householder_carpenter_idempotentMinus hA hr₁ rfl hQ hB
    exact hcard
  · have hmin : min (idempotentMinus A).rank (idempotentPlus A).rank = (idempotentPlus A).rank :=
      min_eq_right (by have := hA.rank_idempotentMinus_add_rank_idempotentPlus; omega)
    rw [hmin]
    obtain ⟨Q, W, hQ, _, _, hB⟩ := hA.exists_factorization_idempotentPlus rfl
    obtain ⟨_, _, _, _, _, _, _, _, _, hcard⟩ :=
      householder_carpenter_idempotentPlus hA hr₂ rfl hQ hB
    exact hcard

end HouseholderCarpenter

section Examples

/-- Illustration `A = diag(1, -1, -1)` from Section 2: `IsInvolutory A`, `r = 1`,
`idempotentPlus A = Q * Wᴴ` with `Q = W = [1, 0, 0]ᵀ`, `Qᴴ * Q = 1`,
`CFC.sqrt (Wᴴ * W) + CFC.sqrt (Wᴴ * W - 1) = 1`, and all three singular values of `A`
equal `1`. -/
theorem householder_diag_one_neg_one_neg_one :
    let A : Matrix (Fin 3) (Fin 3) ℂ := diagonal ![1, -1, -1]
    let Q : Matrix (Fin 3) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 0 then (1 : ℂ) else 0
    IsInvolutory A ∧
    (idempotentPlus A).rank = 1 ∧
    idempotentPlus A = Q * Qᴴ ∧
    Qᴴ * Q = 1 ∧
    CFC.sqrt (Qᴴ * Q) + CFC.sqrt (Qᴴ * Q - 1) = 1 ∧
    ∀ i : Fin 3, (toEuclideanLin A).singularValues i = 1 := by
  dsimp only
  let A : Matrix (Fin 3) (Fin 3) ℂ := diagonal ![1, -1, -1]
  let Q : Matrix (Fin 3) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 0 then (1 : ℂ) else 0
  have hA : IsInvolutory A := by
    rw [isInvolutory_iff, sq, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; ext i; fin_cases i <;> simp
  have hB : idempotentPlus A = Q * Qᴴ := by
    rw [idempotentPlus_def]
    ext i j
    fin_cases i <;> fin_cases j
    all_goals simp [A, Q, Matrix.mul_apply, conjTranspose_apply]
    norm_num
  have hQ : Qᴴ * Q = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp [Q, Matrix.mul_apply, conjTranspose_apply]
  have hrank : (idempotentPlus A).rank = 1 := by
    refine le_antisymm ?_ ?_
    · rw [hB]
      exact (Matrix.rank_mul_le_left Q Qᴴ).trans (Matrix.rank_le_width Q)
    · have h0 : (idempotentPlus A) *ᵥ (Pi.single 0 1) ≠ 0 := by
        intro h
        have h00 := congrFun h 0
        rw [hB, mulVec_single_one] at h00
        simp [Q, Matrix.mul_apply, conjTranspose_apply] at h00
      have hpos : 0 < (idempotentPlus A).rank :=
        Module.finrank_pos_iff_exists_ne_zero.mpr
          ⟨⟨idempotentPlus A *ᵥ Pi.single 0 1, ⟨Pi.single 0 1, rfl⟩⟩, fun h ↦
            h0 (congrArg Subtype.val h)⟩
      omega
  have hH : CFC.sqrt (Qᴴ * Q) + CFC.sqrt (Qᴴ * Q - 1) = 1 := by
    rw [hQ, sub_self, CFC.sqrt_zero, CFC.sqrt_one, add_zero]
  have hU_mem : A ∈ unitaryGroup (Fin 3) ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.mul_apply, Fin.sum_univ_three]
  have hA_svd : A = ((⟨A, hU_mem⟩ : unitaryGroup (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ) *
      diagonal (fun _ : Fin 3 ↦ ((1 : ℝ) : ℂ)) * (1 : unitaryGroup (Fin 3) ℂ)ᴴ := by
    simp
  refine ⟨hA, hrank, hB, hQ, hH, fun i ↦ ?_⟩
  exact singularValues_eq_of_ordered_svd (fun _ ↦ zero_le_one) (fun _ _ _ ↦ le_rfl) hA_svd i

/-- Real helper matrix `A` for the `4 × 4` example (Example 2 in Section 2). -/
def ex4AReal : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1 else
    if i = 1 ∧ j = 2 then 1 else
    if i = 2 ∧ j = 1 then 1 else
    if i = 3 ∧ j = 3 then 1 else 0

/-- Definitional expansion of `ex4AReal`. -/
theorem ex4AReal_def : ex4AReal = Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1 else
    if i = 1 ∧ j = 2 then 1 else
    if i = 2 ∧ j = 1 then 1 else
    if i = 3 ∧ j = 3 then 1 else 0 := by rfl

/-- Real helper matrix `\widetilde{U}` for the `4 × 4` example (Example 2 in Section 2). -/
noncomputable def ex4UtildeReal : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => (Real.sqrt 2)⁻¹
    | 0, 1 => Real.sqrt 3 / (2 * Real.sqrt 2)
    | 0, 2 => (2 * Real.sqrt 2)⁻¹
    | 1, 1 => -(2 : ℝ)⁻¹
    | 1, 2 => Real.sqrt 3 / 2
    | 2, 0 => -(Real.sqrt 2)⁻¹
    | 2, 1 => Real.sqrt 3 / (2 * Real.sqrt 2)
    | 2, 2 => (2 * Real.sqrt 2)⁻¹
    | 3, 3 => 1
    | _, _ => 0

/-- Definitional expansion of `ex4UtildeReal`. -/
theorem ex4UtildeReal_def : ex4UtildeReal = Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => (Real.sqrt 2)⁻¹
    | 0, 1 => Real.sqrt 3 / (2 * Real.sqrt 2)
    | 0, 2 => (2 * Real.sqrt 2)⁻¹
    | 1, 1 => -(2 : ℝ)⁻¹
    | 1, 2 => Real.sqrt 3 / 2
    | 2, 0 => -(Real.sqrt 2)⁻¹
    | 2, 1 => Real.sqrt 3 / (2 * Real.sqrt 2)
    | 2, 2 => (2 * Real.sqrt 2)⁻¹
    | 3, 3 => 1
    | _, _ => 0 := by rfl

/-- Real helper matrix `\widetilde{V}` for the `4 × 4` example (Example 2 in Section 2). -/
noncomputable def ex4VtildeReal : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => (Real.sqrt 2)⁻¹
    | 0, 1 => Real.sqrt 3 / (2 * Real.sqrt 2)
    | 0, 2 => (2 * Real.sqrt 2)⁻¹
    | 1, 0 => -(Real.sqrt 2)⁻¹
    | 1, 1 => Real.sqrt 3 / (2 * Real.sqrt 2)
    | 1, 2 => (2 * Real.sqrt 2)⁻¹
    | 2, 1 => -(2 : ℝ)⁻¹
    | 2, 2 => Real.sqrt 3 / 2
    | 3, 3 => 1
    | _, _ => 0

/-- Definitional expansion of `ex4VtildeReal`. -/
theorem ex4VtildeReal_def : ex4VtildeReal = Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => (Real.sqrt 2)⁻¹
    | 0, 1 => Real.sqrt 3 / (2 * Real.sqrt 2)
    | 0, 2 => (2 * Real.sqrt 2)⁻¹
    | 1, 0 => -(Real.sqrt 2)⁻¹
    | 1, 1 => Real.sqrt 3 / (2 * Real.sqrt 2)
    | 1, 2 => (2 * Real.sqrt 2)⁻¹
    | 2, 1 => -(2 : ℝ)⁻¹
    | 2, 2 => Real.sqrt 3 / 2
    | 3, 3 => 1
    | _, _ => 0 := by rfl

private lemma ex4AReal_sq : ex4AReal * ex4AReal = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ex4AReal, Matrix.mul_apply]

private lemma ex4AReal_symm : ex4ARealᵀ = ex4AReal := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma ex4AReal_mul_Utilde : ex4AReal * ex4UtildeReal = ex4VtildeReal := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ex4AReal, ex4UtildeReal, ex4VtildeReal, Matrix.mul_apply]

private lemma ex4UtildeReal_mul_transpose : ex4UtildeReal * ex4UtildeRealᵀ = 1 := by
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [ex4UtildeReal, Matrix.mul_apply, Fin.sum_univ_four, transpose_apply, of_apply,
      Matrix.one_apply]
  all_goals norm_num
  all_goals field_simp [hs2]
  all_goals nlinarith [hs2_sq, hs3_sq]

private lemma real_map_mul {m : ℕ} (M N : Matrix (Fin m) (Fin m) ℝ) :
    (M * N).map Complex.ofReal = M.map Complex.ofReal * N.map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply]

private lemma real_map_unitary {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (hM : M * Mᵀ = 1) :
    M.map Complex.ofReal ∈ unitaryGroup (Fin m) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  have hct : (M.map Complex.ofReal)ᴴ = Mᵀ.map Complex.ofReal := by
    ext i j; simp [conjTranspose_apply]
  have h1 : (1 : Matrix (Fin m) (Fin m) ℂ) =
      (1 : Matrix (Fin m) (Fin m) ℝ).map Complex.ofReal := by
    ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  rw [hct, ← real_map_mul, hM, h1]

/-- The `4 × 4` involutory, Hermitian, unitary matrix `A` from the Section 2 example. -/
def ex4A : Matrix (Fin 4) (Fin 4) ℂ := ex4AReal.map Complex.ofReal

/-- Definitional expansion of `ex4A`. -/
theorem ex4A_def : ex4A = ex4AReal.map Complex.ofReal := by rfl

/-- The matrix `ex4A` is unitary. -/
private lemma ex4A_mem_unitary : ex4A ∈ unitaryGroup (Fin 4) ℂ :=
  real_map_unitary (by rw [ex4AReal_symm, ex4AReal_sq])

/-- The first left singular vector matrix `\widetilde{U}` of the Section 2 example. -/
noncomputable def ex4Utilde : unitaryGroup (Fin 4) ℂ :=
  ⟨ex4UtildeReal.map Complex.ofReal, real_map_unitary ex4UtildeReal_mul_transpose⟩

/-- Definitional expansion of `ex4Utilde`. -/
theorem ex4Utilde_def :
    (ex4Utilde : Matrix (Fin 4) (Fin 4) ℂ) = ex4UtildeReal.map Complex.ofReal := by rfl

/-- The first right singular vector matrix `\widetilde{V}` of the Section 2 example. -/
noncomputable def ex4Vtilde : unitaryGroup (Fin 4) ℂ :=
  ⟨ex4VtildeReal.map Complex.ofReal, real_map_unitary <| by
    calc ex4VtildeReal * ex4VtildeRealᵀ
        = (ex4AReal * ex4UtildeReal) * (ex4AReal * ex4UtildeReal)ᵀ := by
            rw [ex4AReal_mul_Utilde]
      _ = ex4AReal * (ex4UtildeReal * ex4UtildeRealᵀ) * ex4ARealᵀ := by
            rw [transpose_mul]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [ex4UtildeReal_mul_transpose, Matrix.mul_one, ex4AReal_symm, ex4AReal_sq]⟩

/-- Definitional expansion of `ex4Vtilde`. -/
theorem ex4Vtilde_def :
    (ex4Vtilde : Matrix (Fin 4) (Fin 4) ℂ) = ex4VtildeReal.map Complex.ofReal := by rfl

/-- The modified left singular vector matrix `U = A` of the Section 2 example. -/
def ex4U : unitaryGroup (Fin 4) ℂ := ⟨ex4A, ex4A_mem_unitary⟩

/-- Definitional expansion of `ex4U`. -/
theorem ex4U_def : (ex4U : Matrix (Fin 4) (Fin 4) ℂ) = ex4A := by rfl

/-- The modified right singular vector matrix `V = I_4` of the Section 2 example. -/
def ex4V : unitaryGroup (Fin 4) ℂ := 1

/-- Definitional expansion of `ex4V`. -/
theorem ex4V_def : (ex4V : Matrix (Fin 4) (Fin 4) ℂ) = 1 := by rfl

/-- The intertwining unitary block matrix `W = \widetilde{V}` of the Section 2 example. -/
noncomputable def ex4W : unitaryGroup (Fin 4) ℂ := ex4Vtilde

/-- Definitional expansion of `ex4W`. -/
theorem ex4W_def : ex4W = ex4Vtilde := by rfl

/-- **Section 2 `4 × 4` Involutory Example**:
verifies that `ex4A` is involutory, Hermitian, and unitary, admits both SVDs
`ex4A = ex4Utilde * 1 * ex4Vtildeᴴ` and `ex4A = ex4U * 1 * ex4Vᴴ` related by
`ex4Utilde = ex4U * ex4W` and `ex4Vtilde = ex4V * ex4W` with `ex4W = ex4Vtilde`, satisfies the
four full singular triplets `(e₁, e₂, 1)`, `(e₂, e₁, 1)`, `(e₀, e₀, 1)`, `(e₃, e₃, 1)`, and
fixes `e₃`. -/
theorem example_four_by_four_involutory :
    let e₀ : Fin 4 → ℂ := Pi.single 0 1
    let e₁ : Fin 4 → ℂ := Pi.single 1 1
    let e₂ : Fin 4 → ℂ := Pi.single 2 1
    let e₃ : Fin 4 → ℂ := Pi.single 3 1
    IsInvolutory ex4A ∧
    ex4A.IsHermitian ∧
    ex4A ∈ unitaryGroup (Fin 4) ℂ ∧
    ex4A = (ex4Utilde : Matrix (Fin 4) (Fin 4) ℂ) * 1 *
      (ex4Vtilde : Matrix (Fin 4) (Fin 4) ℂ)ᴴ ∧
    ex4A = (ex4U : Matrix (Fin 4) (Fin 4) ℂ) * 1 * (ex4V : Matrix (Fin 4) (Fin 4) ℂ)ᴴ ∧
    ex4W = ex4Vtilde ∧
    ex4Utilde = ex4U * ex4W ∧
    ex4Vtilde = ex4V * ex4W ∧
    IsFullSingularTriplet ex4A e₁ e₂ 1 ∧
    IsFullSingularTriplet ex4A e₂ e₁ 1 ∧
    IsFullSingularTriplet ex4A e₀ e₀ 1 ∧
    IsFullSingularTriplet ex4A e₃ e₃ 1 ∧
    ex4A *ᵥ e₃ = e₃ := by
  dsimp only
  have hinv : IsInvolutory ex4A := by
    rw [isInvolutory_iff, sq, ex4A_def, ← real_map_mul, ex4AReal_sq]
    ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hherm : ex4A.IsHermitian := by
    rw [IsHermitian, ex4A_def]
    ext i j
    simp only [conjTranspose_apply, map_apply, Complex.star_def, Complex.conj_ofReal]
    rw [← transpose_apply ex4AReal, ex4AReal_symm]
  have hU_mul_W : ex4Utilde = ex4U * ex4W := by
    apply Subtype.ext
    rw [UnitaryGroup.mul_val, ex4W_def, ex4Utilde_def, ex4U_def, ex4A_def, ex4Vtilde_def,
      ← real_map_mul]
    rw [show ex4AReal * ex4VtildeReal = ex4UtildeReal from by
      rw [← ex4AReal_mul_Utilde, ← Matrix.mul_assoc, ex4AReal_sq, Matrix.one_mul]]
  have hV_mul_W : ex4Vtilde = ex4V * ex4W := by rw [ex4V, ex4W_def, one_mul]
  have hsvd1 : ex4A = (ex4Utilde : Matrix (Fin 4) (Fin 4) ℂ) * 1 *
      (ex4Vtilde : Matrix (Fin 4) (Fin 4) ℂ)ᴴ := by
    rw [Matrix.mul_one, hU_mul_W, UnitaryGroup.mul_val, ex4W_def, Matrix.mul_assoc,
      ← star_eq_conjTranspose, mem_unitaryGroup_iff.mp ex4Vtilde.property, Matrix.mul_one,
      ex4U_def]
  have hsvd2 : ex4A = (ex4U : Matrix (Fin 4) (Fin 4) ℂ) * 1 *
      (ex4V : Matrix (Fin 4) (Fin 4) ℂ)ᴴ := by
    rw [Matrix.mul_one, ex4U_def, ex4V_def, conjTranspose_one, Matrix.mul_one]
  have he (i : Fin 4) : ‖WithLp.toLp 2 (Pi.single i 1 : Fin 4 → ℂ)‖ = 1 := by
    have hsq : ‖WithLp.toLp 2 (Pi.single i 1 : Fin 4 → ℂ)‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2]; fin_cases i <;> simp [Fin.sum_univ_four]
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (WithLp.toLp 2
      (Pi.single i 1 : Fin 4 → ℂ))])
  have hmv0 : ex4A *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
    ext i; fin_cases i <;> simp [ex4A, ex4AReal]
  have hmv1 : ex4A *ᵥ Pi.single 1 1 = Pi.single 2 1 := by
    ext i; fin_cases i <;> simp [ex4A, ex4AReal]
  have hmv2 : ex4A *ᵥ Pi.single 2 1 = Pi.single 1 1 := by
    ext i; fin_cases i <;> simp [ex4A, ex4AReal]
  have hmv3 : ex4A *ᵥ Pi.single 3 1 = Pi.single 3 1 := by
    ext i; fin_cases i <;> simp [ex4A, ex4AReal]
  have ht12 : IsFullSingularTriplet ex4A (Pi.single 1 1) (Pi.single 2 1) 1 := by
    simp only [isFullSingularTriplet_iff, isSingularTriplet_iff, hherm.eq, Complex.ofReal_one,
      one_smul]
    exact ⟨⟨he 1, he 2, zero_le_one, hmv2⟩, hmv1⟩
  have ht21 : IsFullSingularTriplet ex4A (Pi.single 2 1) (Pi.single 1 1) 1 := by
    simp only [isFullSingularTriplet_iff, isSingularTriplet_iff, hherm.eq, Complex.ofReal_one,
      one_smul]
    exact ⟨⟨he 2, he 1, zero_le_one, hmv1⟩, hmv2⟩
  have ht00 : IsFullSingularTriplet ex4A (Pi.single 0 1) (Pi.single 0 1) 1 := by
    simp only [isFullSingularTriplet_iff, isSingularTriplet_iff, hherm.eq, Complex.ofReal_one,
      one_smul]
    exact ⟨⟨he 0, he 0, zero_le_one, hmv0⟩, hmv0⟩
  have ht33 : IsFullSingularTriplet ex4A (Pi.single 3 1) (Pi.single 3 1) 1 := by
    simp only [isFullSingularTriplet_iff, isSingularTriplet_iff, hherm.eq, Complex.ofReal_one,
      one_smul]
    exact ⟨⟨he 3, he 3, zero_le_one, hmv3⟩, hmv3⟩
  exact ⟨hinv, hherm, ex4A_mem_unitary, hsvd1, hsvd2, rfl, hU_mul_W, hV_mul_W,
    ht12, ht21, ht00, ht33, hmv3⟩

end Examples

end Papers.arxiv_1905_11106

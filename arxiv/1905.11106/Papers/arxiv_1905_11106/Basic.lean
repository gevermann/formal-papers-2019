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

public import PaperLib.LinearAlgebra.Matrix.Diagonalizable
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Conj
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Analysis.Matrix.SingularValues

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Data.Fin.Rev
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.Diagonal

/-!
# Preliminaries, Singular Value Decomposition Nonuniqueness, and Triplet Pairings

Section 1 (and Sections 2–5 preliminaries) of Heike Faßbender and Martin Halwaß, *"On the
singular value decomposition of (skew-)involutory and (skew-)coninvolutory matrices"*
(`arXiv:1905.11106`).

## Main declarations

- `IsInvolutory`, `IsSkewInvolutory`, `IsConinvolutory`, `IsSkewConinvolutory`, plus `_def`/`_iff`,
  `.isUnit`, `.inv_eq`, closure, and `isSkewInvolutory_iff_I_smul_isInvolutory`.
- `IsConsimilar`, `IsUnitarilyConsimilar`, `IsUnitarilyCongruent`, `IsHCongruent`,
  `IsUnitarilyHCongruent`, and `IsConeigenpair`.
- `IsSingularTriplet`, `IsFullSingularTriplet`, `exists_ordered_svd`, `exists_ordered_real_svd`,
  `exists_ordered_real_svd_complex`, `rank_eq_card_pos_singularValues`,
  `isUnit_iff_forall_singularValues_pos`.
- `svd_nonunique_of_commute_diagonal`, `svd_nonunique_iff_exists_unitary_block`,
  `blockDiagonalUnitary`, `svd_nonunique_blockDiagonal_iff`, `svd_unique_phase_of_simple`.
- `singularValues_inv_eq_rev`, `singularValue_mul_rev_eq_one`, `exists_singularValue_eq_one`,
  `IsSkewConinvolutory.even_card`, `isSingularTriplet_iff` / `isFullSingularTriplet_iff`,
  spectrum bounds, and non-normal `2 × 2` witnesses.

## Source correspondence

- `svd_invol_matrices_rev1.tex` (`arXiv:1905.11106`), Section 1
  (Eq. (1.1), Eq. (1.2), lines 135–263) and Sections 2–5 preliminaries.
-/

@[expose] public section

namespace Papers.arxiv_1905_11106

open Matrix
open scoped ComplexOrder

section Helpers

private lemma isUnit_of_mul_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (h : A * B = 1) : IsUnit A :=
  isUnit_iff_exists.mpr ⟨B, h, mul_eq_one_comm.mp h⟩

private lemma map_conj_map_conj {m n : Type*} (A : Matrix m n ℂ) :
    (A.map (starRingEnd ℂ)).map (starRingEnd ℂ) = A := by ext i j; simp

private lemma map_conj_mul {m k n : Type*} [Fintype k] (A : Matrix m k ℂ) (B : Matrix k n ℂ) :
    (A * B).map (starRingEnd ℂ) = A.map (starRingEnd ℂ) * B.map (starRingEnd ℂ) := by
  ext i j; simp [Matrix.mul_apply]

private lemma map_conj_one {n : Type*} [DecidableEq n] :
    (1 : Matrix n n ℂ).map (starRingEnd ℂ) = 1 := by
  ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

private lemma map_conj_neg {m n : Type*} (A : Matrix m n ℂ) :
    (-A).map (starRingEnd ℂ) = -(A.map (starRingEnd ℂ)) := by ext i j; simp

private lemma conjTranspose_map_conj {m n : Type*} (A : Matrix m n ℂ) :
    Aᴴ.map (starRingEnd ℂ) = Aᵀ := by ext i j; simp [conjTranspose_apply]

private lemma isUnit_map_conj {n : Type*} [Fintype n] [DecidableEq n] {S : Matrix n n ℂ}
    (hS : IsUnit S) : IsUnit (S.map (starRingEnd ℂ)) :=
  hS.map (RingHom.mapMatrix (starRingEnd ℂ))

private lemma map_conj_inv {n : Type*} [Fintype n] [DecidableEq n] {S : Matrix n n ℂ}
    (hS : IsUnit S) : (S⁻¹).map (starRingEnd ℂ) = (S.map (starRingEnd ℂ))⁻¹ :=
  (Matrix.inv_eq_right_inv <| by
    rw [← map_conj_mul, Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hS),
      map_conj_one]).symm

private lemma sq_conj_sim {n : Type*} [Fintype n] [DecidableEq n] {A S C : Matrix n n ℂ}
    (hS : IsUnit S) (hA : A * A = C) (hC : S * C * S⁻¹ = C) : (S * A * S⁻¹) ^ 2 = C := by
  rw [sq]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc S⁻¹,
    Matrix.nonsing_inv_mul S ((Matrix.isUnit_iff_isUnit_det S).mp hS), Matrix.one_mul,
    ← Matrix.mul_assoc A, hA]; simpa only [Matrix.mul_assoc] using hC

private lemma isConj_conj_eq {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ}
    (hAB : IsConj B A) : ∃ S : Matrix n n ℂ, IsUnit S ∧ B = S * A * S⁻¹ := by
  rcases hAB with ⟨S, hS⟩; refine ⟨↑S⁻¹, S⁻¹.isUnit, ?_⟩
  rw [← Matrix.one_mul B, ← Units.inv_mul S, Matrix.mul_assoc _ (S : Matrix n n ℂ), hS.eq,
    ← Matrix.mul_assoc, (Matrix.inv_eq_right_inv (Units.inv_mul S)).symm]

private lemma coe_unitary_inv {n : Type*} [Fintype n] [DecidableEq n] (U : unitaryGroup n ℂ) :
    (U : Matrix n n ℂ)⁻¹ = (U : Matrix n n ℂ)ᴴ :=
  (Matrix.inv_eq_right_inv (mem_unitaryGroup_iff.mp U.property)).trans (star_eq_conjTranspose _)

private lemma unitary_mul_conj {n : Type*} [Fintype n] [DecidableEq n] (U : unitaryGroup n ℂ) :
    (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ = 1 := mem_unitaryGroup_iff.mp U.property

private lemma unitary_conj_mul {n : Type*} [Fintype n] [DecidableEq n] (U : unitaryGroup n ℂ) :
    (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 := mem_unitaryGroup_iff'.mp U.property

private lemma ofReal_map_inj {n : Type*} (M N : Matrix n n ℝ) :
    M.map Complex.ofReal = N.map Complex.ofReal ↔ M = N :=
  ⟨fun h ↦ by ext i j; exact Complex.ofReal_inj.mp (congr_fun₂ h i j), fun h ↦ by rw [h]⟩

private lemma real_map_conj_and_sq {n : Type*} [Fintype n] [DecidableEq n] (B : Matrix n n ℝ) :
    (B.map Complex.ofReal).map (starRingEnd ℂ) = B.map Complex.ofReal ∧
      B.map Complex.ofReal * B.map Complex.ofReal = (B ^ 2).map Complex.ofReal :=
  ⟨by ext i j; simp, by rw [sq]; ext i j; simp [Matrix.mul_apply]⟩

end Helpers

section MatrixClasses

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A square complex matrix `A` is *involutory* if `A ^ 2 = 1`. -/
def IsInvolutory (A : Matrix n n ℂ) : Prop := A ^ 2 = 1
/-- Definitional expansion of `IsInvolutory`. -/
theorem isInvolutory_def (A : Matrix n n ℂ) : IsInvolutory A = (A ^ 2 = 1) := by rfl
/-- Characterization of `IsInvolutory`. -/
@[simp, grind =] theorem isInvolutory_iff {A : Matrix n n ℂ} : IsInvolutory A ↔ A ^ 2 = 1 := by rfl
/-- An involutory matrix satisfies `A * A = 1`. -/
theorem IsInvolutory.mul_self {A : Matrix n n ℂ} (hA : IsInvolutory A) : A * A = 1 := by
  simpa only [isInvolutory_iff, sq] using hA
/-- Every involutory matrix is invertible. -/
theorem IsInvolutory.isUnit {A : Matrix n n ℂ} (hA : IsInvolutory A) : IsUnit A :=
  isUnit_of_mul_eq_one hA.mul_self
/-- An involutory matrix equals its own inverse. -/
theorem IsInvolutory.inv_eq {A : Matrix n n ℂ} (hA : IsInvolutory A) : A⁻¹ = A :=
  Matrix.inv_eq_right_inv hA.mul_self
/-- The identity matrix is involutory. -/
theorem isInvolutory_one : IsInvolutory (1 : Matrix n n ℂ) := by rw [isInvolutory_iff, one_pow]
/-- Negation preserves involutivity. -/
theorem IsInvolutory.neg {A : Matrix n n ℂ} (hA : IsInvolutory A) : IsInvolutory (-A) := by
  rw [isInvolutory_iff, neg_sq]; exact hA
/-- Transposition preserves involutivity. -/
theorem IsInvolutory.transpose {A : Matrix n n ℂ} (hA : IsInvolutory A) : IsInvolutory Aᵀ := by
  rw [isInvolutory_iff, sq, ← transpose_mul, hA.mul_self, transpose_one]
/-- Conjugate transposition preserves involutivity. -/
theorem IsInvolutory.conjTranspose {A : Matrix n n ℂ} (hA : IsInvolutory A) : IsInvolutory Aᴴ := by
  rw [isInvolutory_iff, sq, ← conjTranspose_mul, hA.mul_self, conjTranspose_one]
/-- Entrywise complex conjugation preserves involutivity. -/
theorem IsInvolutory.map_conj {A : Matrix n n ℂ} (hA : IsInvolutory A) :
    IsInvolutory (A.map (starRingEnd ℂ)) := by
  rw [isInvolutory_iff, sq, ← map_conj_mul, hA.mul_self, map_conj_one]
/-- The inverse of an involutory matrix is involutory. -/
theorem IsInvolutory.inv {A : Matrix n n ℂ} (hA : IsInvolutory A) : IsInvolutory A⁻¹ := by
  rwa [hA.inv_eq]
/-- Similarity preserves involutivity. -/
theorem IsInvolutory.conj_sim {A S : Matrix n n ℂ} (hS : IsUnit S) (hA : IsInvolutory A) :
    IsInvolutory (S * A * S⁻¹) := sq_conj_sim hS hA.mul_self (by
  rw [Matrix.mul_one, Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hS)])
/-- Matrix conjugacy preserves involutivity. -/
theorem IsInvolutory.isConj {A B : Matrix n n ℂ} (hAB : IsConj B A) (hA : IsInvolutory A) :
    IsInvolutory B := by obtain ⟨S, hS, rfl⟩ := isConj_conj_eq hAB; exact hA.conj_sim hS

/-- A square complex matrix `A` is *skew-involutory* if `A ^ 2 = -1`. -/
def IsSkewInvolutory (A : Matrix n n ℂ) : Prop := A ^ 2 = -1
/-- Definitional expansion of `IsSkewInvolutory`. -/
theorem isSkewInvolutory_def (A : Matrix n n ℂ) : IsSkewInvolutory A = (A ^ 2 = -1) := by rfl
/-- Characterization of `IsSkewInvolutory`. -/
@[simp, grind =] theorem isSkewInvolutory_iff {A : Matrix n n ℂ} :
    IsSkewInvolutory A ↔ A ^ 2 = -1 := by rfl
/-- A skew-involutory matrix satisfies `A * A = -1`. -/
theorem IsSkewInvolutory.mul_self {A : Matrix n n ℂ} (hA : IsSkewInvolutory A) : A * A = -1 := by
  simpa only [isSkewInvolutory_iff, sq] using hA
/-- Every skew-involutory matrix is invertible. -/
theorem IsSkewInvolutory.isUnit {A : Matrix n n ℂ} (hA : IsSkewInvolutory A) : IsUnit A :=
  isUnit_of_mul_eq_one (by rw [Matrix.mul_neg, hA.mul_self, neg_neg])
/-- The inverse of a skew-involutory matrix is `-A`. -/
theorem IsSkewInvolutory.inv_eq {A : Matrix n n ℂ} (hA : IsSkewInvolutory A) : A⁻¹ = -A :=
  Matrix.inv_eq_right_inv (by rw [Matrix.mul_neg, hA.mul_self, neg_neg])
/-- Multiplying an involutory matrix by `Complex.I` yields a skew-involutory matrix. -/
theorem IsInvolutory.I_smul {C : Matrix n n ℂ} (hC : IsInvolutory C) :
    IsSkewInvolutory (Complex.I • C) := by
  rw [isSkewInvolutory_iff, sq, smul_mul_smul_comm, Complex.I_mul_I, hC.mul_self, neg_one_smul]
/-- Multiplying a skew-involutory matrix by `-Complex.I` yields an involutory matrix. -/
theorem IsSkewInvolutory.neg_I_smul {A : Matrix n n ℂ} (hA : IsSkewInvolutory A) :
    IsInvolutory ((-Complex.I) • A) := by
  rw [isInvolutory_iff, sq, smul_mul_smul_comm, neg_mul_neg, Complex.I_mul_I, hA.mul_self,
    neg_one_smul, neg_neg]
/-- A matrix `A` is skew-involutory iff `(-Complex.I) • A` is involutory. -/
theorem isSkewInvolutory_iff_I_smul_isInvolutory {A : Matrix n n ℂ} :
    IsSkewInvolutory A ↔ IsInvolutory ((-Complex.I) • A) :=
  ⟨IsSkewInvolutory.neg_I_smul, fun h ↦ by
    simpa only [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul] using h.I_smul⟩
/-- A matrix `A` is skew-involutory iff `A = Complex.I • C` for some involutory matrix `C`. -/
theorem isSkewInvolutory_iff_exists_isInvolutory {A : Matrix n n ℂ} :
    IsSkewInvolutory A ↔ ∃ C : Matrix n n ℂ, IsInvolutory C ∧ A = Complex.I • C :=
  ⟨fun h ↦ ⟨(-Complex.I) • A, h.neg_I_smul,
    by rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]⟩,
   fun ⟨_, hC, hA⟩ ↦ hA ▸ hC.I_smul⟩
/-- Negation preserves skew-involutivity. -/
theorem IsSkewInvolutory.neg {A : Matrix n n ℂ} (hA : IsSkewInvolutory A) :
    IsSkewInvolutory (-A) := by rw [isSkewInvolutory_iff, neg_sq]; exact hA
/-- Transposition preserves skew-involutivity. -/
theorem IsSkewInvolutory.transpose {A : Matrix n n ℂ} (hA : IsSkewInvolutory A) :
    IsSkewInvolutory Aᵀ := by
  rw [isSkewInvolutory_iff, sq, ← transpose_mul, hA.mul_self, transpose_neg, transpose_one]
/-- Conjugate transposition preserves skew-involutivity. -/
theorem IsSkewInvolutory.conjTranspose {A : Matrix n n ℂ} (hA : IsSkewInvolutory A) :
    IsSkewInvolutory Aᴴ := by
  rw [isSkewInvolutory_iff, sq, ← conjTranspose_mul, hA.mul_self, conjTranspose_neg,
    conjTranspose_one]
/-- Entrywise complex conjugation preserves skew-involutivity. -/
theorem IsSkewInvolutory.map_conj {A : Matrix n n ℂ} (hA : IsSkewInvolutory A) :
    IsSkewInvolutory (A.map (starRingEnd ℂ)) := by
  rw [isSkewInvolutory_iff, sq, ← map_conj_mul, hA.mul_self, map_conj_neg, map_conj_one]
/-- The inverse of a skew-involutory matrix is skew-involutory. -/
theorem IsSkewInvolutory.inv {A : Matrix n n ℂ} (hA : IsSkewInvolutory A) :
    IsSkewInvolutory A⁻¹ := by rw [hA.inv_eq]; exact hA.neg
/-- Similarity preserves skew-involutivity. -/
theorem IsSkewInvolutory.conj_sim {A S : Matrix n n ℂ} (hS : IsUnit S) (hA : IsSkewInvolutory A) :
    IsSkewInvolutory (S * A * S⁻¹) := sq_conj_sim hS hA.mul_self (by
  rw [Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul,
    Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hS)])
/-- Matrix conjugacy preserves skew-involutivity. -/
theorem IsSkewInvolutory.isConj {A B : Matrix n n ℂ} (hAB : IsConj B A)
    (hA : IsSkewInvolutory A) : IsSkewInvolutory B := by
  obtain ⟨S, hS, rfl⟩ := isConj_conj_eq hAB; exact hA.conj_sim hS

/-- A square complex matrix `A` is *coninvolutory* if `A * A.map (starRingEnd ℂ) = 1`. -/
def IsConinvolutory (A : Matrix n n ℂ) : Prop := A * A.map (starRingEnd ℂ) = 1
/-- Definitional expansion of `IsConinvolutory`. -/
theorem isConinvolutory_def (A : Matrix n n ℂ) :
    IsConinvolutory A = (A * A.map (starRingEnd ℂ) = 1) := by rfl
/-- Characterization of `IsConinvolutory`. -/
@[simp, grind =] theorem isConinvolutory_iff {A : Matrix n n ℂ} :
    IsConinvolutory A ↔ A * A.map (starRingEnd ℂ) = 1 := by rfl
/-- A coninvolutory matrix satisfies `A.map (starRingEnd ℂ) * A = 1`. -/
theorem IsConinvolutory.conj_mul_self {A : Matrix n n ℂ} (hA : IsConinvolutory A) :
    A.map (starRingEnd ℂ) * A = 1 := mul_eq_one_comm.mp hA
/-- Every coninvolutory matrix is invertible. -/
theorem IsConinvolutory.isUnit {A : Matrix n n ℂ} (hA : IsConinvolutory A) : IsUnit A :=
  isUnit_of_mul_eq_one hA
/-- The inverse of a coninvolutory matrix equals its entrywise complex conjugate. -/
theorem IsConinvolutory.inv_eq {A : Matrix n n ℂ} (hA : IsConinvolutory A) :
    A⁻¹ = A.map (starRingEnd ℂ) := Matrix.inv_eq_right_inv hA
/-- A real matrix lifted to `ℂ` is coninvolutory iff its square is `1`. -/
theorem isConinvolutory_of_real (B : Matrix n n ℝ) :
    IsConinvolutory (B.map Complex.ofReal) ↔ B ^ 2 = 1 := by
  obtain ⟨hconj, hmul⟩ := real_map_conj_and_sq B
  have h1 : (1 : Matrix n n ℂ) = (1 : Matrix n n ℝ).map Complex.ofReal := by
    ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
  rw [isConinvolutory_iff, hconj, hmul, h1, ofReal_map_inj]
/-- The identity matrix is coninvolutory. -/
theorem isConinvolutory_one : IsConinvolutory (1 : Matrix n n ℂ) := by
  rw [isConinvolutory_iff, map_conj_one, Matrix.mul_one]
/-- Negation preserves coninvolutivity. -/
theorem IsConinvolutory.neg {A : Matrix n n ℂ} (hA : IsConinvolutory A) : IsConinvolutory (-A) := by
  rw [isConinvolutory_iff, map_conj_neg, neg_mul_neg]; exact hA
/-- Transposition preserves coninvolutivity. -/
theorem IsConinvolutory.transpose {A : Matrix n n ℂ} (hA : IsConinvolutory A) :
    IsConinvolutory Aᵀ := by
  rw [isConinvolutory_iff, show Aᵀ.map (starRingEnd ℂ) = (A.map (starRingEnd ℂ))ᵀ from rfl,
    ← transpose_mul, hA.conj_mul_self, transpose_one]
/-- Conjugate transposition preserves coninvolutivity. -/
theorem IsConinvolutory.conjTranspose {A : Matrix n n ℂ} (hA : IsConinvolutory A) :
    IsConinvolutory Aᴴ := by
  rw [isConinvolutory_iff, conjTranspose_map_conj, show Aᴴ = (A.map (starRingEnd ℂ))ᵀ from rfl,
    ← transpose_mul, isConinvolutory_iff.mp hA, transpose_one]
/-- Entrywise complex conjugation preserves coninvolutivity. -/
theorem IsConinvolutory.map_conj {A : Matrix n n ℂ} (hA : IsConinvolutory A) :
    IsConinvolutory (A.map (starRingEnd ℂ)) := by
  rw [isConinvolutory_iff, map_conj_map_conj]; exact hA.conj_mul_self
/-- The inverse of a coninvolutory matrix is coninvolutory. -/
theorem IsConinvolutory.inv {A : Matrix n n ℂ} (hA : IsConinvolutory A) :
    IsConinvolutory A⁻¹ := by rw [hA.inv_eq]; exact hA.map_conj

/-- A square complex matrix `A` is *skew-coninvolutory* if `A * A.map (starRingEnd ℂ) = -1`. -/
def IsSkewConinvolutory (A : Matrix n n ℂ) : Prop := A * A.map (starRingEnd ℂ) = -1
/-- Definitional expansion of `IsSkewConinvolutory`. -/
theorem isSkewConinvolutory_def (A : Matrix n n ℂ) :
    IsSkewConinvolutory A = (A * A.map (starRingEnd ℂ) = -1) := by rfl
/-- Characterization of `IsSkewConinvolutory`. -/
@[simp, grind =] theorem isSkewConinvolutory_iff {A : Matrix n n ℂ} :
    IsSkewConinvolutory A ↔ A * A.map (starRingEnd ℂ) = -1 := by rfl
/-- A skew-coninvolutory matrix satisfies `A.map (starRingEnd ℂ) * A = -1`. -/
theorem IsSkewConinvolutory.conj_mul_self {A : Matrix n n ℂ} (hA : IsSkewConinvolutory A) :
    A.map (starRingEnd ℂ) * A = -1 := by
  have h2 := mul_eq_one_comm.mp (show A * (-(A.map (starRingEnd ℂ))) = 1 by
    rw [Matrix.mul_neg, isSkewConinvolutory_iff.mp hA, neg_neg])
  rw [Matrix.neg_mul] at h2; exact neg_eq_iff_eq_neg.mp h2
/-- Every skew-coninvolutory matrix is invertible. -/
theorem IsSkewConinvolutory.isUnit {A : Matrix n n ℂ} (hA : IsSkewConinvolutory A) : IsUnit A :=
  isUnit_of_mul_eq_one (by rw [Matrix.mul_neg, isSkewConinvolutory_iff.mp hA, neg_neg])
/-- The inverse of a skew-coninvolutory matrix is `-(A.map (starRingEnd ℂ))`. -/
theorem IsSkewConinvolutory.inv_eq {A : Matrix n n ℂ} (hA : IsSkewConinvolutory A) :
    A⁻¹ = -(A.map (starRingEnd ℂ)) :=
  Matrix.inv_eq_right_inv (by rw [Matrix.mul_neg, isSkewConinvolutory_iff.mp hA, neg_neg])
/-- A real matrix lifted to `ℂ` is skew-coninvolutory iff its square is `-1`. -/
theorem isSkewConinvolutory_of_real (B : Matrix n n ℝ) :
    IsSkewConinvolutory (B.map Complex.ofReal) ↔ B ^ 2 = -1 := by
  obtain ⟨hconj, hmul⟩ := real_map_conj_and_sq B
  have h1 : (-1 : Matrix n n ℂ) = (-1 : Matrix n n ℝ).map Complex.ofReal := by
    ext i j; by_cases h : i = j <;> simp [h]
  rw [isSkewConinvolutory_iff, hconj, hmul, h1, ofReal_map_inj]
/-- Negation preserves skew-coninvolutivity. -/
theorem IsSkewConinvolutory.neg {A : Matrix n n ℂ} (hA : IsSkewConinvolutory A) :
    IsSkewConinvolutory (-A) := by
  rw [isSkewConinvolutory_iff, map_conj_neg, neg_mul_neg]; exact hA
/-- Transposition preserves skew-coninvolutivity. -/
theorem IsSkewConinvolutory.transpose {A : Matrix n n ℂ} (hA : IsSkewConinvolutory A) :
    IsSkewConinvolutory Aᵀ := by
  rw [isSkewConinvolutory_iff, show Aᵀ.map (starRingEnd ℂ) = (A.map (starRingEnd ℂ))ᵀ from rfl,
    ← transpose_mul, hA.conj_mul_self, transpose_neg, transpose_one]
/-- Conjugate transposition preserves skew-coninvolutivity. -/
theorem IsSkewConinvolutory.conjTranspose {A : Matrix n n ℂ} (hA : IsSkewConinvolutory A) :
    IsSkewConinvolutory Aᴴ := by
  rw [isSkewConinvolutory_iff, conjTranspose_map_conj, show Aᴴ = (A.map (starRingEnd ℂ))ᵀ from rfl,
    ← transpose_mul, isSkewConinvolutory_iff.mp hA, transpose_neg, transpose_one]
/-- Entrywise complex conjugation preserves skew-coninvolutivity. -/
theorem IsSkewConinvolutory.map_conj {A : Matrix n n ℂ} (hA : IsSkewConinvolutory A) :
    IsSkewConinvolutory (A.map (starRingEnd ℂ)) := by
  rw [isSkewConinvolutory_iff, map_conj_map_conj]; exact hA.conj_mul_self
/-- The inverse of a skew-coninvolutory matrix is skew-coninvolutory. -/
theorem IsSkewConinvolutory.inv {A : Matrix n n ℂ} (hA : IsSkewConinvolutory A) :
    IsSkewConinvolutory A⁻¹ := by rw [hA.inv_eq]; exact hA.map_conj.neg

end MatrixClasses

section MatrixCongruence

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma consimilar_conj_mul {B S C : Matrix n n ℂ} (hS : IsUnit S)
    (hBC : B * B.map (starRingEnd ℂ) = C) (hC : S * C * S⁻¹ = C) :
    (S * B * (S.map (starRingEnd ℂ))⁻¹) *
      (S * B * (S.map (starRingEnd ℂ))⁻¹).map (starRingEnd ℂ) = C := by
  have hScdet : IsUnit (S.map (starRingEnd ℂ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_map_conj hS)
  have hinv_conj : ((S.map (starRingEnd ℂ))⁻¹).map (starRingEnd ℂ) = S⁻¹ := by
    rw [← map_conj_inv hS, map_conj_map_conj]
  rw [map_conj_mul, map_conj_mul, hinv_conj]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (S.map (starRingEnd ℂ))⁻¹, Matrix.nonsing_inv_mul _ hScdet,
    Matrix.one_mul, ← Matrix.mul_assoc B, hBC]; simpa only [Matrix.mul_assoc] using hC

/-- Two complex matrices `A` and `B` are *consimilar* if `A = S * B * (S.map (starRingEnd ℂ))⁻¹`
for some invertible `S`. -/
def IsConsimilar (A B : Matrix n n ℂ) : Prop :=
  ∃ S : Matrix n n ℂ, IsUnit S ∧ A = S * B * (S.map (starRingEnd ℂ))⁻¹
/-- Definitional expansion of `IsConsimilar`. -/
theorem isConsimilar_def (A B : Matrix n n ℂ) : IsConsimilar A B =
    (∃ S : Matrix n n ℂ, IsUnit S ∧ A = S * B * (S.map (starRingEnd ℂ))⁻¹) := by rfl
/-- Characterization of `IsConsimilar`. -/
@[simp, grind =] theorem isConsimilar_iff {A B : Matrix n n ℂ} : IsConsimilar A B ↔
    ∃ S : Matrix n n ℂ, IsUnit S ∧ A = S * B * (S.map (starRingEnd ℂ))⁻¹ := by rfl
/-- Consimilarity is reflexive. -/
@[refl] theorem IsConsimilar.refl (A : Matrix n n ℂ) : IsConsimilar A A :=
  ⟨1, isUnit_one, by rw [map_conj_one, inv_one, Matrix.one_mul, Matrix.mul_one]⟩
/-- Consimilarity is symmetric. -/
@[symm] theorem IsConsimilar.symm {A B : Matrix n n ℂ} (h : IsConsimilar A B) :
    IsConsimilar B A := by
  rcases h with ⟨S, hS, rfl⟩
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS
  have hScdet : IsUnit (S.map (starRingEnd ℂ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_map_conj hS)
  refine ⟨S⁻¹, (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_nonsing_inv_det S hSdet), ?_⟩
  rw [map_conj_inv hS, Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul _ hScdet)]
  simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hScdet, Matrix.mul_one]
  rw [← Matrix.mul_assoc S⁻¹, Matrix.nonsing_inv_mul S hSdet, Matrix.one_mul]
/-- Consimilarity is transitive. -/
@[trans] theorem IsConsimilar.trans {A B C : Matrix n n ℂ} (hAB : IsConsimilar A B)
    (hBC : IsConsimilar B C) : IsConsimilar A C := by
  rcases hAB with ⟨S₁, hS₁, rfl⟩; rcases hBC with ⟨S₂, hS₂, rfl⟩
  refine ⟨S₁ * S₂, hS₁.mul hS₂, ?_⟩
  rw [map_conj_mul, Matrix.mul_inv_rev]; simp only [Matrix.mul_assoc]
/-- Consimilarity preserves coninvolutivity. -/
theorem IsConsimilar.isConinvolutory {A B : Matrix n n ℂ} (hAB : IsConsimilar A B)
    (hB : IsConinvolutory B) : IsConinvolutory A := by
  rcases hAB with ⟨S, hS, rfl⟩; exact consimilar_conj_mul hS hB (by
    rw [Matrix.mul_one, Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hS)])
/-- Consimilarity preserves skew-coninvolutivity. -/
theorem IsConsimilar.isSkewConinvolutory {A B : Matrix n n ℂ} (hAB : IsConsimilar A B)
    (hB : IsSkewConinvolutory B) : IsSkewConinvolutory A := by
  rcases hAB with ⟨S, hS, rfl⟩; exact consimilar_conj_mul hS hB (by
    rw [Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul,
      Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hS)])

/-- Two complex matrices `A` and `B` are *unitarily congruent* if `A = U * B * Uᵀ` for some
unitary matrix `U`. -/
def IsUnitarilyCongruent (A B : Matrix n n ℂ) : Prop :=
  ∃ U : unitaryGroup n ℂ, A = (U : Matrix n n ℂ) * B * (U : Matrix n n ℂ)ᵀ
/-- Definitional expansion of `IsUnitarilyCongruent`. -/
theorem isUnitarilyCongruent_def (A B : Matrix n n ℂ) : IsUnitarilyCongruent A B =
    (∃ U : unitaryGroup n ℂ, A = (U : Matrix n n ℂ) * B * (U : Matrix n n ℂ)ᵀ) := by rfl
/-- Characterization of `IsUnitarilyCongruent`. -/
@[simp, grind =] theorem isUnitarilyCongruent_iff {A B : Matrix n n ℂ} :
    IsUnitarilyCongruent A B ↔
      ∃ U : unitaryGroup n ℂ, A = (U : Matrix n n ℂ) * B * (U : Matrix n n ℂ)ᵀ := by rfl
/-- Unitary congruence is reflexive. -/
@[refl] theorem IsUnitarilyCongruent.refl (A : Matrix n n ℂ) :
    IsUnitarilyCongruent A A := ⟨1, by simp⟩
/-- Unitary congruence is symmetric. -/
@[symm] theorem IsUnitarilyCongruent.symm {A B : Matrix n n ℂ} (h : IsUnitarilyCongruent A B) :
    IsUnitarilyCongruent B A := by
  rcases h with ⟨U, rfl⟩; refine ⟨U⁻¹, ?_⟩
  have hUt : (U : Matrix n n ℂ)ᵀ * ((U : Matrix n n ℂ)ᴴ)ᵀ = 1 := by
    rw [← transpose_mul, unitary_conj_mul U, transpose_one]
  change B = (U : Matrix n n ℂ)ᴴ * ((U : Matrix n n ℂ) * B * (U : Matrix n n ℂ)ᵀ) *
    ((U : Matrix n n ℂ)ᴴ)ᵀ
  simp only [Matrix.mul_assoc, hUt, Matrix.mul_one]
  rw [← Matrix.mul_assoc, unitary_conj_mul U, Matrix.one_mul]
/-- Unitary congruence is transitive. -/
@[trans] theorem IsUnitarilyCongruent.trans {A B C : Matrix n n ℂ}
    (hAB : IsUnitarilyCongruent A B) (hBC : IsUnitarilyCongruent B C) :
    IsUnitarilyCongruent A C := by
  rcases hAB with ⟨U₁, rfl⟩; rcases hBC with ⟨U₂, rfl⟩
  exact ⟨U₁ * U₂, by simp only [UnitaryGroup.mul_val, transpose_mul, Matrix.mul_assoc]⟩

/-- Two complex matrices `A` and `B` are *unitarily consimilar* if
`A = U * B * (U.map (starRingEnd ℂ))ᴴ` for some unitary matrix `U`. -/
def IsUnitarilyConsimilar (A B : Matrix n n ℂ) : Prop :=
  ∃ U : unitaryGroup n ℂ, A = (U : Matrix n n ℂ) * B * ((U : Matrix n n ℂ).map (starRingEnd ℂ))ᴴ
/-- Definitional expansion of `IsUnitarilyConsimilar`. -/
theorem isUnitarilyConsimilar_def (A B : Matrix n n ℂ) : IsUnitarilyConsimilar A B =
    (∃ U : unitaryGroup n ℂ,
      A = (U : Matrix n n ℂ) * B * ((U : Matrix n n ℂ).map (starRingEnd ℂ))ᴴ) := by rfl
/-- Characterization of `IsUnitarilyConsimilar`. -/
@[simp, grind =] theorem isUnitarilyConsimilar_iff {A B : Matrix n n ℂ} :
    IsUnitarilyConsimilar A B ↔ ∃ U : unitaryGroup n ℂ,
      A = (U : Matrix n n ℂ) * B * ((U : Matrix n n ℂ).map (starRingEnd ℂ))ᴴ := by rfl
/-- Unitary consimilarity coincides with unitary congruence. -/
theorem isUnitarilyConsimilar_iff_isUnitarilyCongruent {A B : Matrix n n ℂ} :
    IsUnitarilyConsimilar A B ↔ IsUnitarilyCongruent A B := by
  have h (U : Matrix n n ℂ) : (U.map (starRingEnd ℂ))ᴴ = Uᵀ := by
    ext i j; simp [conjTranspose_apply]
  simp only [isUnitarilyConsimilar_iff, isUnitarilyCongruent_iff, h]
/-- Unitary consimilarity implies consimilarity. -/
theorem IsUnitarilyConsimilar.isConsimilar {A B : Matrix n n ℂ} (h : IsUnitarilyConsimilar A B) :
    IsConsimilar A B := by
  rcases h with ⟨U, rfl⟩; refine ⟨U, Unitary.isUnit_coe, ?_⟩
  change _ = (U : Matrix n n ℂ) * B * ((UnitaryGroup.map_star U : unitaryGroup n ℂ) :
    Matrix n n ℂ)⁻¹
  rw [coe_unitary_inv (UnitaryGroup.map_star U)]; rfl
/-- Unitary consimilarity is reflexive. -/
@[refl] theorem IsUnitarilyConsimilar.refl (A : Matrix n n ℂ) : IsUnitarilyConsimilar A A :=
  isUnitarilyConsimilar_iff_isUnitarilyCongruent.mpr (IsUnitarilyCongruent.refl A)
/-- Unitary consimilarity is symmetric. -/
@[symm] theorem IsUnitarilyConsimilar.symm {A B : Matrix n n ℂ} (h : IsUnitarilyConsimilar A B) :
    IsUnitarilyConsimilar B A := by
  rw [isUnitarilyConsimilar_iff_isUnitarilyCongruent] at h ⊢; exact h.symm
/-- Unitary consimilarity is transitive. -/
@[trans] theorem IsUnitarilyConsimilar.trans {A B C : Matrix n n ℂ}
    (hAB : IsUnitarilyConsimilar A B) (hBC : IsUnitarilyConsimilar B C) :
    IsUnitarilyConsimilar A C := by
  rw [isUnitarilyConsimilar_iff_isUnitarilyCongruent] at hAB hBC ⊢; exact hAB.trans hBC

/-- Two complex matrices `A` and `B` are *$H$-congruent* if `A = S * B * Sᴴ` for some invertible
matrix `S`. -/
def IsHCongruent (A B : Matrix n n ℂ) : Prop := ∃ S : Matrix n n ℂ, IsUnit S ∧ A = S * B * Sᴴ
/-- Definitional expansion of `IsHCongruent`. -/
theorem isHCongruent_def (A B : Matrix n n ℂ) :
    IsHCongruent A B = (∃ S : Matrix n n ℂ, IsUnit S ∧ A = S * B * Sᴴ) := by rfl
/-- Characterization of `IsHCongruent`. -/
@[simp, grind =] theorem isHCongruent_iff {A B : Matrix n n ℂ} :
    IsHCongruent A B ↔ ∃ S : Matrix n n ℂ, IsUnit S ∧ A = S * B * Sᴴ := by rfl
/-- `$H$-congruence` is reflexive. -/
@[refl] theorem IsHCongruent.refl (A : Matrix n n ℂ) : IsHCongruent A A := ⟨1, isUnit_one, by simp⟩
/-- `$H$-congruence` is symmetric. -/
@[symm] theorem IsHCongruent.symm {A B : Matrix n n ℂ} (h : IsHCongruent A B) :
    IsHCongruent B A := by
  rcases h with ⟨S, hS, rfl⟩
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS
  have hShdet : IsUnit Sᴴ.det := by simpa [det_conjTranspose] using hSdet.star
  refine ⟨S⁻¹, (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_nonsing_inv_det S hSdet), ?_⟩
  rw [Matrix.conjTranspose_nonsing_inv S]
  simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv Sᴴ hShdet, Matrix.mul_one]
  rw [← Matrix.mul_assoc S⁻¹, Matrix.nonsing_inv_mul S hSdet, Matrix.one_mul]
/-- `$H$-congruence` is transitive. -/
@[trans] theorem IsHCongruent.trans {A B C : Matrix n n ℂ} (hAB : IsHCongruent A B)
    (hBC : IsHCongruent B C) : IsHCongruent A C := by
  rcases hAB with ⟨S₁, hS₁, rfl⟩; rcases hBC with ⟨S₂, hS₂, rfl⟩
  exact ⟨S₁ * S₂, hS₁.mul hS₂, by rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]⟩

/-- Two complex matrices `A` and `B` are *unitarily $H$-congruent* if `A = U * B * Uᴴ` for some
unitary matrix `U`. -/
def IsUnitarilyHCongruent (A B : Matrix n n ℂ) : Prop :=
  ∃ U : unitaryGroup n ℂ, A = (U : Matrix n n ℂ) * B * (U : Matrix n n ℂ)ᴴ
/-- Definitional expansion of `IsUnitarilyHCongruent`. -/
theorem isUnitarilyHCongruent_def (A B : Matrix n n ℂ) : IsUnitarilyHCongruent A B =
    (∃ U : unitaryGroup n ℂ, A = (U : Matrix n n ℂ) * B * (U : Matrix n n ℂ)ᴴ) := by rfl
/-- Characterization of `IsUnitarilyHCongruent`. -/
@[simp, grind =] theorem isUnitarilyHCongruent_iff {A B : Matrix n n ℂ} :
    IsUnitarilyHCongruent A B ↔
      ∃ U : unitaryGroup n ℂ, A = (U : Matrix n n ℂ) * B * (U : Matrix n n ℂ)ᴴ := by rfl
/-- Unitary $H$-congruence implies $H$-congruence. -/
theorem IsUnitarilyHCongruent.isHCongruent {A B : Matrix n n ℂ}
    (h : IsUnitarilyHCongruent A B) : IsHCongruent A B := by
  rcases h with ⟨U, rfl⟩; exact ⟨U, Unitary.isUnit_coe, rfl⟩
/-- Unitary $H$-congruence coincides with unitary similarity `A = U * B * U⁻¹`. -/
theorem isUnitarilyHCongruent_iff_unitary_similar {A B : Matrix n n ℂ} :
    IsUnitarilyHCongruent A B ↔
      ∃ U : unitaryGroup n ℂ, A = (U : Matrix n n ℂ) * B * (U : Matrix n n ℂ)⁻¹ :=
  exists_congr fun U ↦ by rw [coe_unitary_inv U]
/-- Unitary $H$-congruence implies matrix similarity (`IsConj`). -/
theorem IsUnitarilyHCongruent.isConj {A B : Matrix n n ℂ} (h : IsUnitarilyHCongruent A B) :
    IsConj A B := by
  rcases isUnitarilyHCongruent_iff_unitary_similar.mp h with ⟨U, hU⟩
  refine IsConj.symm ⟨Unitary.toUnits U, ?_⟩; rw [SemiconjBy]
  have hmul := congrArg (· * (U : Matrix n n ℂ)) hU
  change (U : Matrix n n ℂ) * B = A * (U : Matrix n n ℂ)
  simpa only [Matrix.mul_assoc, coe_unitary_inv U, unitary_conj_mul U,
    Matrix.mul_one] using hmul.symm
/-- Unitary $H$-congruence is reflexive. -/
@[refl] theorem IsUnitarilyHCongruent.refl (A : Matrix n n ℂ) :
    IsUnitarilyHCongruent A A := ⟨1, by simp⟩
/-- Unitary $H$-congruence is symmetric. -/
@[symm] theorem IsUnitarilyHCongruent.symm {A B : Matrix n n ℂ} (h : IsUnitarilyHCongruent A B) :
    IsUnitarilyHCongruent B A := by
  rcases h with ⟨U, rfl⟩; refine ⟨U⁻¹, ?_⟩
  change B = (U : Matrix n n ℂ)ᴴ * ((U : Matrix n n ℂ) * B * (U : Matrix n n ℂ)ᴴ) *
    (U : Matrix n n ℂ)ᴴᴴ
  rw [conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc, unitary_conj_mul U, Matrix.mul_one]
  rw [← Matrix.mul_assoc, unitary_conj_mul U, Matrix.one_mul]
/-- Unitary $H$-congruence is transitive. -/
@[trans] theorem IsUnitarilyHCongruent.trans {A B C : Matrix n n ℂ}
    (hAB : IsUnitarilyHCongruent A B) (hBC : IsUnitarilyHCongruent B C) :
    IsUnitarilyHCongruent A C := by
  rcases hAB with ⟨U₁, rfl⟩; rcases hBC with ⟨U₂, rfl⟩
  exact ⟨U₁ * U₂, by simp only [UnitaryGroup.mul_val, conjTranspose_mul, Matrix.mul_assoc]⟩

end MatrixCongruence

section ConeigenAndTriplets

variable {n : Type*} [Fintype n]

/-- A pair `(μ, x)` is a *coneigenpair* of `A` if `x ≠ 0` and `A *ᵥ (star x) = μ • x`. -/
def IsConeigenpair (A : Matrix n n ℂ) (μ : ℂ) (x : n → ℂ) : Prop := x ≠ 0 ∧ A *ᵥ (star x) = μ • x
/-- Definitional expansion of `IsConeigenpair`. -/
theorem isConeigenpair_def (A : Matrix n n ℂ) (μ : ℂ) (x : n → ℂ) :
    IsConeigenpair A μ x = (x ≠ 0 ∧ A *ᵥ (star x) = μ • x) := by rfl
/-- Characterization of `IsConeigenpair`. -/
@[simp, grind =] theorem isConeigenpair_iff {A : Matrix n n ℂ} {μ : ℂ} {x : n → ℂ} :
    IsConeigenpair A μ x ↔ x ≠ 0 ∧ A *ᵥ (star x) = μ • x := by rfl
/-- The coneigenvector of a coneigenpair is nonzero. -/
theorem IsConeigenpair.ne_zero {A : Matrix n n ℂ} {μ : ℂ} {x : n → ℂ}
    (h : IsConeigenpair A μ x) : x ≠ 0 := h.1
/-- The defining equation `A *ᵥ (star x) = μ • x` of a coneigenpair. -/
theorem IsConeigenpair.mulVec_star {A : Matrix n n ℂ} {μ : ℂ} {x : n → ℂ}
    (h : IsConeigenpair A μ x) : A *ᵥ (star x) = μ • x := h.2
/-- Consimilarity preserves coneigenvalues by transforming coneigenvectors by `S`. -/
theorem IsConeigenpair.consimilar [DecidableEq n] {A B S : Matrix n n ℂ} {μ : ℂ} {y : n → ℂ}
    (hS : IsUnit S) (hAB : A = S * B * (S.map (starRingEnd ℂ))⁻¹)
    (hy : IsConeigenpair B μ y) : IsConeigenpair A μ (S *ᵥ y) := by
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS
  have hScdet : IsUnit (S.map (starRingEnd ℂ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_map_conj hS)
  refine ⟨fun h0 ↦ hy.ne_zero ?_, ?_⟩
  · simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul S hSdet] using congrArg (S⁻¹ *ᵥ ·) h0
  · have hstar : star (S *ᵥ y) = (S.map (starRingEnd ℂ)) *ᵥ (star y) := by
      ext i; simp [mulVec, dotProduct]
    rw [hAB, hstar]; simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [Matrix.nonsing_inv_mul _ hScdet, Matrix.mul_one, ← Matrix.mulVec_mulVec,
      hy.mulVec_star, Matrix.mulVec_smul]
/-- Every coneigenvalue of a coninvolutory matrix has modulus `1`. -/
theorem IsConeigenpair.norm_eq_one_of_isConinvolutory [DecidableEq n] {A : Matrix n n ℂ}
    {μ : ℂ} {x : n → ℂ} (hA : IsConinvolutory A) (hx : IsConeigenpair A μ x) : ‖μ‖ = 1 := by
  have hstar : star (A *ᵥ star x) = (A.map (starRingEnd ℂ)) *ᵥ x := by
    ext i; simp [mulVec, dotProduct, star_sum]
  have h1 : (A.map (starRingEnd ℂ)) *ᵥ x = (star μ) • (star x) := by
    simpa [hstar] using congrArg star hx.mulVec_star
  have h2 : x = (μ * star μ) • x := by
    calc x = (A * A.map (starRingEnd ℂ)) *ᵥ x := by
          rw [isConinvolutory_iff.mp hA, Matrix.one_mulVec]
      _ = (μ * star μ) • x := by
          rw [← Matrix.mulVec_mulVec, h1, Matrix.mulVec_smul, hx.mulVec_star, smul_smul, mul_comm]
  have h4 : μ * star μ = 1 := sub_eq_zero.mp
    ((smul_eq_zero.mp (by rw [sub_smul, one_smul, ← h2, sub_self])).resolve_right hx.ne_zero)
  exact (sq_eq_one_iff.mp <| by
    simpa [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow] using
      congrArg Complex.re h4).resolve_right (by linarith [norm_nonneg μ])

/-- A triplet `(u, v, σ)` is a *singular triplet* of `A` if `u` and `v` have unit Euclidean norm,
`0 ≤ σ`, and `A *ᵥ v = (σ : ℂ) • u`. -/
def IsSingularTriplet (A : Matrix n n ℂ) (u v : n → ℂ) (σ : ℝ) : Prop :=
  ‖WithLp.toLp 2 u‖ = 1 ∧ ‖WithLp.toLp 2 v‖ = 1 ∧ 0 ≤ σ ∧ A *ᵥ v = (σ : ℂ) • u
/-- Definitional expansion of `IsSingularTriplet`. -/
theorem isSingularTriplet_def (A : Matrix n n ℂ) (u v : n → ℂ) (σ : ℝ) :
    IsSingularTriplet A u v σ =
      (‖WithLp.toLp 2 u‖ = 1 ∧ ‖WithLp.toLp 2 v‖ = 1 ∧ 0 ≤ σ ∧ A *ᵥ v = (σ : ℂ) • u) := by rfl
/-- Characterization of `IsSingularTriplet`. -/
@[simp, grind =] theorem isSingularTriplet_iff {A : Matrix n n ℂ} {u v : n → ℂ} {σ : ℝ} :
    IsSingularTriplet A u v σ ↔
      ‖WithLp.toLp 2 u‖ = 1 ∧ ‖WithLp.toLp 2 v‖ = 1 ∧ 0 ≤ σ ∧ A *ᵥ v = (σ : ℂ) • u := by rfl
/-- Simultaneous negation of `u` and `v` preserves `IsSingularTriplet`. -/
theorem IsSingularTriplet.neg {A : Matrix n n ℂ} {u v : n → ℂ} {σ : ℝ}
    (h : IsSingularTriplet A u v σ) : IsSingularTriplet A (-u) (-v) σ := by
  rcases h with ⟨hu, hv, hσ, hAv⟩
  exact ⟨by simpa using hu, by simpa using hv, hσ, by rw [Matrix.mulVec_neg, hAv, smul_neg]⟩
/-- Simultaneous negation preserves `IsSingularTriplet`. -/
theorem isSingularTriplet_neg_iff {A : Matrix n n ℂ} {u v : n → ℂ} {σ : ℝ} :
    IsSingularTriplet A (-u) (-v) σ ↔ IsSingularTriplet A u v σ :=
  ⟨fun h ↦ by simpa using h.neg, IsSingularTriplet.neg⟩
/-- Any singular value in a singular triplet of an invertible matrix is strictly positive. -/
theorem IsSingularTriplet.pos_of_isUnit [DecidableEq n] {A : Matrix n n ℂ} (hA : IsUnit A)
    {u v : n → ℂ} {σ : ℝ} (h : IsSingularTriplet A u v σ) : 0 < σ := by
  rcases h with ⟨_, hv, hσ, hAv⟩; refine lt_of_le_of_ne hσ ?_; rintro rfl
  have hAinv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA)
  have hv0 : v = 0 := by rw [← Matrix.one_mulVec v, ← hAinv]; simp [← Matrix.mulVec_mulVec, hAv]
  rw [hv0] at hv; simp at hv

/-- A *full singular triplet* `(u, v, σ)` of `A` is a singular triplet additionally satisfying the
adjoint equation `Aᴴ *ᵥ u = (σ : ℂ) • v`. -/
def IsFullSingularTriplet (A : Matrix n n ℂ) (u v : n → ℂ) (σ : ℝ) : Prop :=
  IsSingularTriplet A u v σ ∧ Aᴴ *ᵥ u = (σ : ℂ) • v
/-- Definitional expansion of `IsFullSingularTriplet`. -/
theorem isFullSingularTriplet_def (A : Matrix n n ℂ) (u v : n → ℂ) (σ : ℝ) :
    IsFullSingularTriplet A u v σ =
      (IsSingularTriplet A u v σ ∧ Aᴴ *ᵥ u = (σ : ℂ) • v) := by rfl
/-- Characterization of `IsFullSingularTriplet`. -/
@[simp, grind =] theorem isFullSingularTriplet_iff {A : Matrix n n ℂ} {u v : n → ℂ} {σ : ℝ} :
    IsFullSingularTriplet A u v σ ↔
      IsSingularTriplet A u v σ ∧ Aᴴ *ᵥ u = (σ : ℂ) • v := by rfl
/-- Extracting `IsSingularTriplet` from `IsFullSingularTriplet`. -/
theorem IsFullSingularTriplet.isSingularTriplet {A : Matrix n n ℂ} {u v : n → ℂ} {σ : ℝ}
    (h : IsFullSingularTriplet A u v σ) : IsSingularTriplet A u v σ := h.1
/-- Simultaneous negation preserves `IsFullSingularTriplet`. -/
theorem IsFullSingularTriplet.neg {A : Matrix n n ℂ} {u v : n → ℂ} {σ : ℝ}
    (h : IsFullSingularTriplet A u v σ) : IsFullSingularTriplet A (-u) (-v) σ :=
  ⟨h.1.neg, by rw [Matrix.mulVec_neg, h.2, smul_neg]⟩
/-- Simultaneous negation preserves `IsFullSingularTriplet`. -/
theorem isFullSingularTriplet_neg_iff {A : Matrix n n ℂ} {u v : n → ℂ} {σ : ℝ} :
    IsFullSingularTriplet A (-u) (-v) σ ↔ IsFullSingularTriplet A u v σ :=
  ⟨fun h ↦ by simpa using h.neg, IsFullSingularTriplet.neg⟩

private lemma norm_toLp_col_of_unitary [DecidableEq n] (U : unitaryGroup n ℂ) (i : n) :
    ‖WithLp.toLp 2 ((U : Matrix n n ℂ).col i)‖ = 1 := by
  have h1 : (star (U : Matrix n n ℂ) * (U : Matrix n n ℂ)) i i = 1 := by
    rw [star_eq_conjTranspose, unitary_conj_mul U, Matrix.one_apply_eq]
  have hsq : ‖WithLp.toLp 2 ((U : Matrix n n ℂ).col i)‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]; have hre := congrArg Complex.re h1; rw [Matrix.mul_apply] at hre
    simpa [star_apply, RCLike.star_def, Complex.conj_mul', Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_pow, Complex.re_sum] using hre
  exact (sq_eq_one_iff.mp hsq).resolve_right
    (by linarith [norm_nonneg (WithLp.toLp 2 ((U : Matrix n n ℂ).col i))])

private lemma svd_mulVec_col [DecidableEq n] {M : Matrix n n ℂ} {U V : unitaryGroup n ℂ}
    {σ : n → ℝ} (hM : M = (U : Matrix n n ℂ) * diagonal (fun i ↦ (σ i : ℂ)) *
      (V : Matrix n n ℂ)ᴴ) (i : n) :
    M *ᵥ (V : Matrix n n ℂ).col i = (σ i : ℂ) • (U : Matrix n n ℂ).col i := by
  have hsmul : Pi.single i (σ i : ℂ) = (σ i : ℂ) • Pi.single i 1 := by
    ext j; by_cases hj : i = j <;> simp [hj]
  rw [hM, ← mulVec_single_one, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec (M := (V : Matrix n n ℂ)ᴴ) (N := (V : Matrix n n ℂ)),
    unitary_conj_mul V, one_mulVec, ← Matrix.mulVec_mulVec, diagonal_mulVec_single, mul_one,
    hsmul, Matrix.mulVec_smul, mulVec_single_one]

/-- Corresponding columns `(U.col i, V.col i, σ i)` of any unitary SVD
`A = U * diagonal σ * Vᴴ` with `0 ≤ σ i` form a full singular triplet of `A`. -/
theorem IsFullSingularTriplet.of_svd [DecidableEq n] {A : Matrix n n ℂ} {U V : unitaryGroup n ℂ}
    {σ : n → ℝ} (hσ : ∀ i, 0 ≤ σ i)
    (hA : A = (U : Matrix n n ℂ) * diagonal (fun i ↦ (σ i : ℂ)) * (V : Matrix n n ℂ)ᴴ)
    (i : n) :
    IsFullSingularTriplet A ((U : Matrix n n ℂ).col i) ((V : Matrix n n ℂ).col i) (σ i) := by
  have hD : (diagonal fun j : n ↦ (σ j : ℂ))ᴴ = diagonal fun j ↦ (σ j : ℂ) := by
    rw [diagonal_conjTranspose]; congr 1; funext j; simp
  have hAh : Aᴴ = (V : Matrix n n ℂ) * diagonal (fun j ↦ (σ j : ℂ)) * (U : Matrix n n ℂ)ᴴ := by
    rw [hA, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hD, Matrix.mul_assoc]
  exact ⟨⟨norm_toLp_col_of_unitary U i, norm_toLp_col_of_unitary V i, hσ i,
    svd_mulVec_col hA i⟩, svd_mulVec_col hAh i⟩

/-- Corresponding columns `(U.col i, V.col i, σ i)` of any unitary SVD
`A = U * diagonal σ * Vᴴ` with `0 ≤ σ i` form a singular triplet of `A`. -/
theorem IsSingularTriplet.of_svd [DecidableEq n] {A : Matrix n n ℂ} {U V : unitaryGroup n ℂ}
    {σ : n → ℝ} (hσ : ∀ i, 0 ≤ σ i)
    (hA : A = (U : Matrix n n ℂ) * diagonal (fun i ↦ (σ i : ℂ)) * (V : Matrix n n ℂ)ᴴ)
    (i : n) :
    IsSingularTriplet A ((U : Matrix n n ℂ).col i) ((V : Matrix n n ℂ).col i) (σ i) :=
  (IsFullSingularTriplet.of_svd hσ hA i).isSingularTriplet

end ConeigenAndTriplets

section OrderedSVD

variable {n : ℕ}

/-- Every complex `n × n` matrix admits an SVD `A = U * diagonal singularValues * Vᴴ`. -/
theorem exists_svd_singularValues (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ U V : unitaryGroup (Fin n) ℂ, A = (U : Matrix (Fin n) (Fin n) ℂ) *
      diagonal (fun i : Fin n ↦ ((toEuclideanLin A).singularValues i : ℂ)) *
      (V : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
  obtain ⟨U, V₀, hA⟩ := exists_unitary_mul_diagonal_mul_unitary A; refine ⟨U, star V₀, ?_⟩
  have hV : ((star V₀ : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)ᴴ = V₀ := by
    change ((V₀ : Matrix (Fin n) (Fin n) ℂ)ᴴ)ᴴ = V₀; exact conjTranspose_conjTranspose _
  rwa [hV]

/-- **Ordered singular value decomposition**: every `n × n` complex matrix `A` factors as
`U * diagonal σ * Vᴴ` with `U, V` unitary, `0 ≤ σ i`, and `Antitone σ`. -/
theorem exists_ordered_svd (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ (U V : unitaryGroup (Fin n) ℂ) (σ : Fin n → ℝ), (∀ i, 0 ≤ σ i) ∧ Antitone σ ∧
      A = (U : Matrix (Fin n) (Fin n) ℂ) * diagonal (fun i ↦ (σ i : ℂ)) *
        (V : Matrix (Fin n) (Fin n) ℂ)ᴴ :=
  let ⟨U, V, hA⟩ := exists_svd_singularValues A
  ⟨U, V, fun i ↦ (toEuclideanLin A).singularValues i,
    fun i ↦ (toEuclideanLin A).singularValues_nonneg i,
    fun _ _ hij ↦ (toEuclideanLin A).singularValues_antitone hij, hA⟩

/-- The diagonal entries of any ordered unitary SVD of `A` coincide with
`(toEuclideanLin A).singularValues`. -/
theorem singularValues_eq_of_ordered_svd {A : Matrix (Fin n) (Fin n) ℂ}
    {U V : unitaryGroup (Fin n) ℂ} {σ : Fin n → ℝ} (hσ : ∀ i, 0 ≤ σ i) (hanti : Antitone σ)
    (hA : A = (U : Matrix (Fin n) (Fin n) ℂ) * diagonal (fun i ↦ (σ i : ℂ)) *
      (V : Matrix (Fin n) (Fin n) ℂ)ᴴ) (i : Fin n) :
    (toEuclideanLin A).singularValues i = σ i :=
  singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary A σ hσ hanti U (star V) hA i

/-- **Ordered real orthogonal SVD**: every real square matrix `B : Matrix (Fin n) (Fin n) ℝ`
factors as `U * diagonal σ * Vᵀ` with `U, V : orthogonalGroup (Fin n) ℝ`, `0 ≤ σ i`, and
`Antitone σ`. -/
theorem exists_ordered_real_svd (B : Matrix (Fin n) (Fin n) ℝ) :
    ∃ (U V : orthogonalGroup (Fin n) ℝ) (σ : Fin n → ℝ), (∀ i, 0 ≤ σ i) ∧ Antitone σ ∧
      B = (U : Matrix (Fin n) (Fin n) ℝ) * diagonal σ * (V : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
  obtain ⟨U₀, V₀, hB⟩ := exists_unitary_mul_diagonal_mul_unitary (𝕜 := ℝ) B
  refine ⟨⟨U₀, (mem_orthogonalGroup_iff _ _).mpr <| by
    simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp U₀.property⟩,
    ⟨(V₀ : Matrix (Fin n) (Fin n) ℝ)ᵀ, (mem_orthogonalGroup_iff _ _).mpr <| by
      rw [transpose_transpose]; simpa [star_eq_conjTranspose] using
        mem_unitaryGroup_iff'.mp V₀.property⟩,
    fun i ↦ (toEuclideanLin B).singularValues i, fun i ↦ (toEuclideanLin B).singularValues_nonneg i,
    fun _ _ hij ↦ (toEuclideanLin B).singularValues_antitone hij, by
    simpa only [transpose_transpose, RCLike.ofReal_real_eq_id, id_eq] using hB⟩

/-- Complex-lifted form of `exists_ordered_real_svd` for `B.map Complex.ofReal`. -/
theorem exists_ordered_real_svd_complex (B : Matrix (Fin n) (Fin n) ℝ) :
    ∃ (U V : orthogonalGroup (Fin n) ℝ) (σ : Fin n → ℝ), (∀ i, 0 ≤ σ i) ∧ Antitone σ ∧
      B.map Complex.ofReal = (U : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal *
        diagonal (fun i ↦ (σ i : ℂ)) * ((V : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal)ᴴ := by
  obtain ⟨U, V, σ, hσ, hanti, hB⟩ := exists_ordered_real_svd B; refine ⟨U, V, σ, hσ, hanti, ?_⟩
  have hmap (M N : Matrix (Fin n) (Fin n) ℝ) :
      (M * N).map Complex.ofReal = M.map Complex.ofReal * N.map Complex.ofReal := by
    ext i j; simp [Matrix.mul_apply]
  have hD : (diagonal σ).map Complex.ofReal = diagonal (fun i ↦ (σ i : ℂ)) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hVh : ((V : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal)ᴴ =
      (V : Matrix (Fin n) (Fin n) ℝ)ᵀ.map Complex.ofReal := by ext i j; simp [conjTranspose_apply]
  rw [hB, hmap ((U : Matrix (Fin n) (Fin n) ℝ) * diagonal σ) _, hmap _ _, hD, hVh]

/-- The rank of `A : Matrix (Fin n) (Fin n) ℂ` equals the number of its positive singular
values. -/
theorem rank_eq_card_pos_singularValues (A : Matrix (Fin n) (Fin n) ℂ) : Matrix.rank A =
    (Finset.univ.filter fun i : Fin n ↦ 0 < (toEuclideanLin A).singularValues i).card := by
  let T := toEuclideanLin A
  have hfin : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = n := finrank_euclideanSpace_fin
  have hcard := T.card_support_singularValues; rw [← rank_eq_finrank_range_toEuclideanLin] at hcard
  have hbij : (Finset.univ.filter fun i : Fin n ↦ 0 < T.singularValues i).card =
      T.singularValues.support.card := by
    refine Finset.card_bij (fun i _ ↦ (i : ℕ))
      (fun i hi ↦ Finsupp.mem_support_iff.mpr (Finset.mem_filter.mp hi).2.ne')
      (fun _ _ _ _ hij ↦ Fin.ext hij) fun k hk ↦ ?_
    have hlt : k < n := by
      by_contra hge
      have hle : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) ≤ k := by
        rw [hfin]; exact not_lt.mp hge
      exact (Finsupp.mem_support_iff.mp hk) (T.singularValues_of_finrank_le hle)
    exact ⟨⟨k, hlt⟩, by simp [T.singularValues_pos_iff_ne_zero k,
      Finsupp.mem_support_iff.mp hk], rfl⟩
  exact hcard.symm.trans hbij.symm

/-- A square complex matrix is invertible iff all `n` of its singular values are strictly
positive. -/
theorem isUnit_iff_forall_singularValues_pos (A : Matrix (Fin n) (Fin n) ℂ) :
    IsUnit A ↔ ∀ i : Fin n, 0 < (toEuclideanLin A).singularValues i := by
  have hinj_lin : Function.Injective (toEuclideanLin A) ↔ Function.Injective A.mulVec :=
    ⟨fun h x y hxy ↦ congrArg WithLp.ofLp (h (congrArg (WithLp.toLp 2) hxy)),
      fun h x y hxy ↦ congrArg (WithLp.toLp 2) (h (congrArg WithLp.ofLp hxy))⟩
  rw [← Matrix.mulVec_injective_iff_isUnit, ← hinj_lin,
    LinearMap.injective_iff_forall_lt_finrank_singularValues_pos, finrank_euclideanSpace_fin]
  exact ⟨fun h i ↦ h i.1 i.2, fun h k hk ↦ h ⟨k, hk⟩⟩

end OrderedSVD

section SVDNonuniqueness

variable {n : ℕ}

/-- **Forward direction of SVD nonuniqueness**: multiplying `U` and `V` on the right by any unitary
matrix `W` that vanishes between distinct singular values yields another SVD with the same
diagonal `diagonal σ`. -/
theorem svd_nonunique_of_commute_diagonal {A : Matrix (Fin n) (Fin n) ℂ}
    {U V W : unitaryGroup (Fin n) ℂ} {σ : Fin n → ℝ}
    (hA : A = (U : Matrix (Fin n) (Fin n) ℂ) * diagonal (fun i ↦ (σ i : ℂ)) *
      (V : Matrix (Fin n) (Fin n) ℂ)ᴴ)
    (hW : ∀ i j, σ i ≠ σ j → (W : Matrix (Fin n) (Fin n) ℂ) i j = 0) :
    A = ((U * W : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
      diagonal (fun i ↦ (σ i : ℂ)) *
      ((V * W : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
  let D : Matrix (Fin n) (Fin n) ℂ := diagonal fun i ↦ (σ i : ℂ)
  have hWD : (W : Matrix (Fin n) (Fin n) ℂ) * D = D * (W : Matrix (Fin n) (Fin n) ℂ) := by
    ext i j; simp only [D, mul_diagonal, diagonal_mul]
    by_cases hij : σ i = σ j
    · rw [hij, mul_comm]
    · rw [hW i j hij, zero_mul, mul_zero]
  rw [hA, ← Matrix.mul_one ((U : Matrix (Fin n) (Fin n) ℂ) * D), ← unitary_mul_conj W]
  simp only [UnitaryGroup.mul_val, conjTranspose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (W : Matrix (Fin n) (Fin n) ℂ) D, hWD, Matrix.mul_assoc D]

private lemma svd_gram_commute_of_eq_svd {A : Matrix (Fin n) (Fin n) ℂ}
    {U V U' V' : unitaryGroup (Fin n) ℂ} {σ : Fin n → ℝ}
    (hA : A = (U : Matrix (Fin n) (Fin n) ℂ) * diagonal (fun i ↦ (σ i : ℂ)) *
      (V : Matrix (Fin n) (Fin n) ℂ)ᴴ)
    (hA' : A = (U' : Matrix (Fin n) (Fin n) ℂ) * diagonal (fun i ↦ (σ i : ℂ)) *
      (V' : Matrix (Fin n) (Fin n) ℂ)ᴴ) :
    let W₁ := U⁻¹ * U'; let W₂ := V⁻¹ * V'
    diagonal (fun i ↦ (σ i : ℂ)) * (W₂ : Matrix (Fin n) (Fin n) ℂ) =
      (W₁ : Matrix (Fin n) (Fin n) ℂ) * diagonal (fun i ↦ (σ i : ℂ)) ∧
    Commute (diagonal fun i ↦ ((σ i ^ 2 : ℝ) : ℂ)) (W₁ : Matrix (Fin n) (Fin n) ℂ) ∧
    Commute (diagonal fun i ↦ ((σ i ^ 2 : ℝ) : ℂ)) (W₂ : Matrix (Fin n) (Fin n) ℂ) := by
  intro W₁ W₂; let D : Matrix (Fin n) (Fin n) ℂ := diagonal fun i ↦ (σ i : ℂ)
  have hDh : Dᴴ = D := by rw [diagonal_conjTranspose]; congr 1; funext i; simp
  have hDD : D * D = diagonal fun i ↦ ((σ i ^ 2 : ℝ) : ℂ) := by
    rw [diagonal_mul_diagonal]; congr 1; funext i; push_cast; ring
  have hDW : D * (W₂ : Matrix (Fin n) (Fin n) ℂ) = (W₁ : Matrix (Fin n) (Fin n) ℂ) * D := by
    have h1 := congrArg (fun M ↦ (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * M *
      (V' : Matrix (Fin n) (Fin n) ℂ)) (hA.symm.trans hA')
    change (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * ((U : Matrix (Fin n) (Fin n) ℂ) * D *
        (V : Matrix (Fin n) (Fin n) ℂ)ᴴ) * (V' : Matrix (Fin n) (Fin n) ℂ) =
      (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * ((U' : Matrix (Fin n) (Fin n) ℂ) * D *
        (V' : Matrix (Fin n) (Fin n) ℂ)ᴴ) * (V' : Matrix (Fin n) (Fin n) ℂ) at h1
    change D * ((V : Matrix (Fin n) (Fin n) ℂ)ᴴ * (V' : Matrix (Fin n) (Fin n) ℂ)) =
      ((U : Matrix (Fin n) (Fin n) ℂ)ᴴ * (U' : Matrix (Fin n) (Fin n) ℂ)) * D
    simp only [Matrix.mul_assoc] at h1 ⊢
    rw [← Matrix.mul_assoc (U : Matrix (Fin n) (Fin n) ℂ)ᴴ, unitary_conj_mul U,
      Matrix.one_mul] at h1
    rw [h1, unitary_conj_mul V', Matrix.mul_one]
  have hDWh : (W₂ : Matrix (Fin n) (Fin n) ℂ)ᴴ * D = D * (W₁ : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
    simpa only [conjTranspose_mul, hDh] using congrArg conjTranspose hDW
  have hcomm (X Y : Matrix (Fin n) (Fin n) ℂ) (hXl : Xᴴ * X = 1) (hYr : Y * Yᴴ = 1)
      (hXY : D * Y = X * D) (hXYh : Yᴴ * D = D * Xᴴ) : Commute (D * D) X := by
    have hconj : X * (D * D) * Xᴴ = D * D := by
      calc X * (D * D) * Xᴴ = (X * D) * (D * Xᴴ) := by simp only [Matrix.mul_assoc]
        _ = D * (Y * Yᴴ) * D := by rw [← hXY, ← hXYh]; simp only [Matrix.mul_assoc]
        _ = D * D := by rw [hYr, Matrix.mul_one]
    have hmul := congrArg (· * X) hconj; rw [Matrix.mul_assoc, hXl, Matrix.mul_one] at hmul
    exact hmul.symm
  have hcomm2h := hcomm (W₂ : Matrix (Fin n) (Fin n) ℂ)ᴴ (W₁ : Matrix (Fin n) (Fin n) ℂ)ᴴ
    (by simpa using unitary_mul_conj W₂) (by simpa using unitary_conj_mul W₁)
    hDWh.symm (by simpa using hDW.symm)
  have hcomm2 : Commute (D * D) (W₂ : Matrix (Fin n) (Fin n) ℂ) := by
    have h := congrArg conjTranspose hcomm2h
    simp only [conjTranspose_mul, hDh, conjTranspose_conjTranspose] at h; exact h.symm
  rw [← hDD]; exact ⟨hDW, hcomm _ _ (unitary_conj_mul W₁) (unitary_mul_conj W₂) hDW hDWh, hcomm2⟩

/-- **Complete SVD nonuniqueness characterization** (coordinate-block form): for strictly positive
singular values `σ`, two unitary SVDs `U * D * Vᴴ` and `U' * D * V'ᴴ` represent the same matrix
iff `U' = U * W` and `V' = V * W` for a unitary matrix `W` vanishing off equal-singular-value
blocks. -/
theorem svd_nonunique_iff_exists_unitary_block {A : Matrix (Fin n) (Fin n) ℂ}
    {U V U' V' : unitaryGroup (Fin n) ℂ} {σ : Fin n → ℝ} (hσ : ∀ i, 0 < σ i)
    (hA : A = (U : Matrix (Fin n) (Fin n) ℂ) * diagonal (fun i ↦ (σ i : ℂ)) *
      (V : Matrix (Fin n) (Fin n) ℂ)ᴴ) :
    A = (U' : Matrix (Fin n) (Fin n) ℂ) * diagonal (fun i ↦ (σ i : ℂ)) *
        (V' : Matrix (Fin n) (Fin n) ℂ)ᴴ ↔
      ∃ W : unitaryGroup (Fin n) ℂ,
        (∀ i j, σ i ≠ σ j → (W : Matrix (Fin n) (Fin n) ℂ) i j = 0) ∧
        U' = U * W ∧ V' = V * W := by
  refine ⟨fun hA' ↦ ?_, fun ⟨W, hW, hU', hV'⟩ ↦ hU' ▸ hV' ▸ svd_nonunique_of_commute_diagonal hA hW⟩
  obtain ⟨hDW, hcomm1, _⟩ := svd_gram_commute_of_eq_svd hA hA'
  let W₁ := U⁻¹ * U'; let W₂ := V⁻¹ * V'
  have hW₁_zero : ∀ i j, σ i ≠ σ j → (W₁ : Matrix (Fin n) (Fin n) ℂ) i j = 0 := fun i j hij ↦
    TauCeti.apply_eq_zero_of_commute_diagonal hcomm1 fun hsq ↦
      hij ((sq_eq_sq₀ (hσ i).le (hσ j).le).mp (by exact_mod_cast hsq))
  have hW₁D : (W₁ : Matrix (Fin n) (Fin n) ℂ) * diagonal (fun i ↦ (σ i : ℂ)) =
      diagonal (fun i ↦ (σ i : ℂ)) * (W₁ : Matrix (Fin n) (Fin n) ℂ) := by
    ext i j; simp only [mul_diagonal, diagonal_mul]
    by_cases hij : σ i = σ j
    · rw [hij, mul_comm]
    · rw [hW₁_zero i j hij, zero_mul, mul_zero]
  have hW₁₂ : W₂ = W₁ := by
    ext i j; have he := congr_fun₂ (hDW.trans hW₁D) i j; simp only [diagonal_mul] at he
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (hσ i).ne') he
  exact ⟨W₁, hW₁_zero, by simp [W₁], by simp [← hW₁₂, W₂]⟩

/-- Matrix-coercion variant of `svd_nonunique_iff_exists_unitary_block` under `IsUnit A` and
`0 ≤ σ i`. -/
theorem svd_nonunique_iff_exists_unitary_block_of_isUnit {A : Matrix (Fin n) (Fin n) ℂ}
    (hAunit : IsUnit A) {U V U' V' : unitaryGroup (Fin n) ℂ} {σ : Fin n → ℝ} (hσ : ∀ i, 0 ≤ σ i)
    (hA : A = (U : Matrix (Fin n) (Fin n) ℂ) * diagonal (fun i ↦ (σ i : ℂ)) *
      (V : Matrix (Fin n) (Fin n) ℂ)ᴴ) :
    A = (U' : Matrix (Fin n) (Fin n) ℂ) * diagonal (fun i ↦ (σ i : ℂ)) *
        (V' : Matrix (Fin n) (Fin n) ℂ)ᴴ ↔
      ∃ W : unitaryGroup (Fin n) ℂ,
        (∀ i j, σ i ≠ σ j → (W : Matrix (Fin n) (Fin n) ℂ) i j = 0) ∧
        (U' : Matrix (Fin n) (Fin n) ℂ) = U * W ∧ (V' : Matrix (Fin n) (Fin n) ℂ) = V * W := by
  have hσ_pos : ∀ i, 0 < σ i := fun i ↦ lt_of_le_of_ne (hσ i) fun h0 ↦
    (IsSingularTriplet.of_svd hσ hA i).pos_of_isUnit hAunit |>.ne' h0.symm
  rw [svd_nonunique_iff_exists_unitary_block hσ_pos hA]
  exact exists_congr fun W ↦ and_congr_right fun _ ↦ by
    simp only [Subtype.ext_iff, UnitaryGroup.mul_val]

/-- Block-diagonal unitary matrix built from a family `W : ∀ j, unitaryGroup (Fin (θ j)) ℂ` along
an index equivalence `e : (j : Fin k) × Fin (θ j) ≃ Fin n`. -/
def blockDiagonalUnitary {k : ℕ} {θ : Fin k → ℕ} (e : (j : Fin k) × Fin (θ j) ≃ Fin n)
    (W : ∀ j : Fin k, unitaryGroup (Fin (θ j)) ℂ) : unitaryGroup (Fin n) ℂ :=
  ⟨Matrix.reindex e e (Matrix.blockDiagonal' fun j ↦ (W j : Matrix (Fin (θ j)) (Fin (θ j)) ℂ)), by
    rw [reindex_apply, submatrix_equiv_mem_unitary, mem_unitaryGroup_iff, star_eq_conjTranspose,
      blockDiagonal'_conjTranspose, ← blockDiagonal'_mul,
      show (fun j ↦ (W j : Matrix (Fin (θ j)) (Fin (θ j)) ℂ) *
        (W j : Matrix (Fin (θ j)) (Fin (θ j)) ℂ)ᴴ) = 1 from
        funext fun j ↦ unitary_mul_conj (W j), blockDiagonal'_one]⟩

/-- Definitional expansion of `blockDiagonalUnitary`. -/
theorem blockDiagonalUnitary_def {k : ℕ} {θ : Fin k → ℕ}
    (e : (j : Fin k) × Fin (θ j) ≃ Fin n) (W : ∀ j : Fin k, unitaryGroup (Fin (θ j)) ℂ) :
    (blockDiagonalUnitary e W : Matrix (Fin n) (Fin n) ℂ) = Matrix.reindex e e
      (Matrix.blockDiagonal' fun j ↦ (W j : Matrix (Fin (θ j)) (Fin (θ j)) ℂ)) := by rfl
/-- Underlying matrix of `blockDiagonalUnitary`. -/
@[simp, grind =] theorem coe_blockDiagonalUnitary {k : ℕ} {θ : Fin k → ℕ}
    (e : (j : Fin k) × Fin (θ j) ≃ Fin n) (W : ∀ j : Fin k, unitaryGroup (Fin (θ j)) ℂ) :
    (blockDiagonalUnitary e W : Matrix (Fin n) (Fin n) ℂ) = Matrix.reindex e e
      (Matrix.blockDiagonal' fun j ↦ (W j : Matrix (Fin (θ j)) (Fin (θ j)) ℂ)) := by rfl
/-- `blockDiagonalUnitary` sends the all-identity family to `1`. -/
@[simp] theorem blockDiagonalUnitary_one {k : ℕ} {θ : Fin k → ℕ}
    (e : (j : Fin k) × Fin (θ j) ≃ Fin n) :
    blockDiagonalUnitary e (1 : ∀ j : Fin k, unitaryGroup (Fin (θ j)) ℂ) = 1 :=
  Subtype.ext <| by
    change Matrix.reindex e e (Matrix.blockDiagonal'
      (1 : ∀ j : Fin k, Matrix (Fin (θ j)) (Fin (θ j)) ℂ)) = 1
    rw [Matrix.blockDiagonal'_one, reindex_apply, submatrix_one_equiv]
/-- `blockDiagonalUnitary` preserves multiplication. -/
theorem blockDiagonalUnitary_mul {k : ℕ} {θ : Fin k → ℕ}
    (e : (j : Fin k) × Fin (θ j) ≃ Fin n) (W₁ W₂ : ∀ j : Fin k, unitaryGroup (Fin (θ j)) ℂ) :
    blockDiagonalUnitary e (W₁ * W₂) = blockDiagonalUnitary e W₁ * blockDiagonalUnitary e W₂ :=
  Subtype.ext <| by simp only [coe_blockDiagonalUnitary, UnitaryGroup.mul_val, Pi.mul_apply,
    reindex_apply, submatrix_mul_equiv, ← blockDiagonal'_mul]

/-- **Explicit block-sum form of SVD nonuniqueness**: for strictly decreasing positive singular
values `s : Fin k → ℝ` with multiplicities `θ : Fin k → ℕ` summing to `n`, another SVD with the
same block-diagonal matrix arises iff `U' = U * blockDiagonalUnitary e W` and
`V' = V * blockDiagonalUnitary e W` for unitary matrices `W j` of size `θ j`. -/
theorem svd_nonunique_blockDiagonal_iff {k : ℕ} {s : Fin k → ℝ} (hs : StrictAnti s)
    (hs_pos : ∀ j, 0 < s j) {θ : Fin k → ℕ} (hsum : ∑ j, θ j = n)
    {A : Matrix (Fin n) (Fin n) ℂ} {U V U' V' : unitaryGroup (Fin n) ℂ}
    (hA : A = (U : Matrix (Fin n) (Fin n) ℂ) *
      Matrix.reindex (finSigmaFinEquiv.trans (finCongr hsum))
        (finSigmaFinEquiv.trans (finCongr hsum))
        (Matrix.blockDiagonal' fun j : Fin k ↦
          (s j : ℂ) • (1 : Matrix (Fin (θ j)) (Fin (θ j)) ℂ)) *
      (V : Matrix (Fin n) (Fin n) ℂ)ᴴ) :
    let e := finSigmaFinEquiv.trans (finCongr hsum)
    let D := Matrix.reindex e e
      (Matrix.blockDiagonal' fun j : Fin k ↦ (s j : ℂ) • (1 : Matrix (Fin (θ j)) (Fin (θ j)) ℂ))
    A = (U' : Matrix (Fin n) (Fin n) ℂ) * D * (V' : Matrix (Fin n) (Fin n) ℂ)ᴴ ↔
      ∃ W : ∀ j : Fin k, unitaryGroup (Fin (θ j)) ℂ,
        U' = U * blockDiagonalUnitary e W ∧ V' = V * blockDiagonalUnitary e W := by
  intro e D; let σ : Fin n → ℝ := fun i ↦ s (e.symm i).1
  have hD_eq : D = diagonal fun i ↦ (σ i : ℂ) := by
    have hbd : (Matrix.blockDiagonal' fun j : Fin k ↦
        (s j : ℂ) • (1 : Matrix (Fin (θ j)) (Fin (θ j)) ℂ)) =
        diagonal fun p : (j : Fin k) × Fin (θ j) ↦ (s p.1 : ℂ) := by
      simp_rw [smul_one_eq_diagonal, blockDiagonal'_diagonal]
    change Matrix.reindex e e _ = _; rw [hbd]; ext i j
    by_cases hij : i = j
    · subst hij; simp [σ]
    · simp [hij, e.symm.injective.ne hij]
  have hA' : A = (U : Matrix (Fin n) (Fin n) ℂ) * diagonal (fun i ↦ (σ i : ℂ)) *
      (V : Matrix (Fin n) (Fin n) ℂ)ᴴ := hD_eq ▸ hA
  rw [hD_eq, svd_nonunique_iff_exists_unitary_block (fun i ↦ hs_pos (e.symm i).1) hA']
  constructor
  · rintro ⟨W₀, hW₀, rfl, rfl⟩
    let M : Matrix ((j : Fin k) × Fin (θ j)) ((j : Fin k) × Fin (θ j)) ℂ :=
      Matrix.reindex e.symm e.symm (W₀ : Matrix (Fin n) (Fin n) ℂ)
    have hM_diag : M = Matrix.blockDiagonal' (Matrix.blockDiag' M) := by
      ext ⟨j₁, r₁⟩ ⟨j₂, r₂⟩; by_cases hj : j₁ = j₂
      · subst hj; simp [Matrix.blockDiag'_apply]
      · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hj]
        exact hW₀ _ _ (by simpa [σ] using hs.injective.ne hj)
    have hblock_unit : ∀ j : Fin k, Matrix.blockDiag' M j ∈ unitaryGroup (Fin (θ j)) ℂ := by
      have hMMh : M * Mᴴ = 1 := mem_unitaryGroup_iff.mp <| by
        change Matrix.reindex e.symm e.symm (W₀ : Matrix (Fin n) (Fin n) ℂ) ∈ _
        rw [reindex_apply, submatrix_equiv_mem_unitary]; exact W₀.property
      rw [hM_diag, blockDiagonal'_conjTranspose, ← blockDiagonal'_mul, ← blockDiagonal'_one,
        blockDiagonal'_inj] at hMMh
      exact fun j ↦ mem_unitaryGroup_iff.mpr (congr_fun hMMh j)
    let W : ∀ j : Fin k, unitaryGroup (Fin (θ j)) ℂ :=
      fun j ↦ ⟨Matrix.blockDiag' M j, hblock_unit j⟩
    have hW_eq : blockDiagonalUnitary e W = W₀ := Subtype.ext <| by
      change Matrix.reindex e e (Matrix.blockDiagonal' (Matrix.blockDiag' M)) = _
      rw [← hM_diag]; ext i j; simp [M]
    exact ⟨W, by rw [hW_eq], by rw [hW_eq]⟩
  · rintro ⟨W, rfl, rfl⟩; refine ⟨blockDiagonalUnitary e W, fun i₁ i₂ hσne ↦ ?_, rfl, rfl⟩
    simp only [coe_blockDiagonalUnitary, reindex_apply, submatrix_apply]
    exact Matrix.blockDiagonal'_apply_ne _ _ _ fun h ↦ hσne (congrArg s h)

/-- **Simple-singular-value phase uniqueness**: if `σ i > 0` has multiplicity `1` (among
nonnegative singular values `σ`), then in any two SVDs `(U, V)` and `(U', V')` with the same `σ`,
the `i`-th singular vectors differ by a common unit-modulus scalar `Complex.exp (α * Complex.I)`. -/
theorem svd_unique_phase_of_simple {A : Matrix (Fin n) (Fin n) ℂ}
    {U V U' V' : unitaryGroup (Fin n) ℂ} {σ : Fin n → ℝ} (hσ : ∀ k, 0 ≤ σ k) {i : Fin n}
    (hσi : 0 < σ i) (hmult : ∀ j, σ j = σ i → j = i)
    (hA : A = (U : Matrix (Fin n) (Fin n) ℂ) * diagonal (fun k ↦ (σ k : ℂ)) *
      (V : Matrix (Fin n) (Fin n) ℂ)ᴴ)
    (hA' : A = (U' : Matrix (Fin n) (Fin n) ℂ) * diagonal (fun k ↦ (σ k : ℂ)) *
      (V' : Matrix (Fin n) (Fin n) ℂ)ᴴ) :
    ∃ α : ℝ,
      (U' : Matrix (Fin n) (Fin n) ℂ).col i =
        Complex.exp (α * Complex.I) • (U : Matrix (Fin n) (Fin n) ℂ).col i ∧
      (V' : Matrix (Fin n) (Fin n) ℂ).col i =
        Complex.exp (α * Complex.I) • (V : Matrix (Fin n) (Fin n) ℂ).col i := by
  obtain ⟨hDW, hcomm1, hcomm2⟩ := svd_gram_commute_of_eq_svd hA hA'
  let W₁ := U⁻¹ * U'; let W₂ := V⁻¹ * V'
  have hW_zero (W : unitaryGroup (Fin n) ℂ)
      (hc : Commute (diagonal fun k ↦ ((σ k ^ 2 : ℝ) : ℂ)) (W : Matrix (Fin n) (Fin n) ℂ)) :
      ∀ j, j ≠ i → (W : Matrix (Fin n) (Fin n) ℂ) j i = 0 := fun j hji ↦
    TauCeti.apply_eq_zero_of_commute_diagonal hc fun hsq ↦
      hji (hmult j ((sq_eq_sq₀ (hσ j) hσi.le).mp (by exact_mod_cast hsq)))
  have hW₁_zero := hW_zero W₁ hcomm1; have hW₂_zero := hW_zero W₂ hcomm2
  have hW₁_diag : (W₁ : Matrix (Fin n) (Fin n) ℂ) i i = (W₂ : Matrix (Fin n) (Fin n) ℂ) i i := by
    have hii := congr_fun₂ hDW i i; rw [diagonal_mul, mul_diagonal] at hii
    change (σ i : ℂ) * (W₂ : Matrix (Fin n) (Fin n) ℂ) i i =
      (W₁ : Matrix (Fin n) (Fin n) ℂ) i i * (σ i : ℂ) at hii
    rw [mul_comm ((W₁ : Matrix (Fin n) (Fin n) ℂ) i i)] at hii
    exact (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hσi.ne') hii).symm
  have hnorm1 : ‖(W₁ : Matrix (Fin n) (Fin n) ℂ) i i‖ = 1 := by
    have hW₁l : ((W₁ : Matrix (Fin n) (Fin n) ℂ)ᴴ * (W₁ : Matrix (Fin n) (Fin n) ℂ)) i i = 1 := by
      rw [unitary_conj_mul W₁, Matrix.one_apply_eq]
    rw [Matrix.mul_apply, Finset.sum_eq_single i
      (fun j _ hji ↦ by simp [hW₁_zero j hji]) (by simp)] at hW₁l
    have hnormSq : ‖(W₁ : Matrix (Fin n) (Fin n) ℂ) i i‖ ^ 2 = 1 := by
      simpa [conjTranspose_apply, RCLike.star_def, Complex.normSq_eq_norm_sq, Complex.conj_mul',
        ← Complex.ofReal_pow] using congrArg Complex.re hW₁l
    exact (sq_eq_one_iff.mp hnormSq).resolve_right
      (by linarith [norm_nonneg ((W₁ : Matrix (Fin n) (Fin n) ℂ) i i)])
  obtain ⟨α, hα⟩ := (Complex.norm_eq_one_iff _).mp hnorm1
  have hcol (X X' W : unitaryGroup (Fin n) ℂ) (hW : X⁻¹ * X' = W)
      (hz : ∀ j, j ≠ i → (W : Matrix (Fin n) (Fin n) ℂ) j i = 0)
      (hii : (W : Matrix (Fin n) (Fin n) ℂ) i i = Complex.exp (α * Complex.I)) :
      (X' : Matrix (Fin n) (Fin n) ℂ).col i =
        Complex.exp (α * Complex.I) • (X : Matrix (Fin n) (Fin n) ℂ).col i := by
    have hXX' : (X' : Matrix (Fin n) (Fin n) ℂ) = (X : Matrix (Fin n) (Fin n) ℂ) * W :=
      congrArg Subtype.val (eq_mul_of_inv_mul_eq hW)
    ext r; rw [hXX', col_apply, Matrix.mul_apply, Finset.sum_eq_single i
      (fun j _ hji ↦ by rw [hz j hji, mul_zero]) (by simp), hii]; simp [col_apply, mul_comm]
  exact ⟨α, hcol U U' W₁ rfl hW₁_zero hα.symm,
    hcol V V' W₂ rfl hW₂_zero (hW₁_diag.symm.trans hα.symm)⟩

end SVDNonuniqueness

section SingularValueSymmetries

variable {n : ℕ}

/-- Negating a matrix preserves its singular values. -/
theorem singularValues_neg (A : Matrix (Fin n) (Fin n) ℂ) :
    (toEuclideanLin (-A)).singularValues = (toEuclideanLin A).singularValues := by
  have hneg : toEuclideanLin (-A) = (-1 : ℂ) • toEuclideanLin A := by ext x; simp [toLpLin_apply]
  rw [hneg, LinearMap.singularValues_smul, norm_neg, norm_one, one_smul]

/-- Entrywise complex conjugation preserves singular values. -/
theorem singularValues_map_conj (A : Matrix (Fin n) (Fin n) ℂ) :
    (toEuclideanLin (A.map (starRingEnd ℂ))).singularValues =
      (toEuclideanLin A).singularValues := by
  obtain ⟨U, V, σ, hσ, hanti, hA⟩ := exists_ordered_svd A
  have hA' : A.map (starRingEnd ℂ) = (UnitaryGroup.map_star U : Matrix (Fin n) (Fin n) ℂ) *
      diagonal (fun i ↦ (σ i : ℂ)) * (UnitaryGroup.map_star V : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
    have hD : (diagonal fun i ↦ (σ i : ℂ)).map (starRingEnd ℂ) = diagonal fun i ↦ (σ i : ℂ) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    have hVh : ((UnitaryGroup.map_star V : Matrix (Fin n) (Fin n) ℂ))ᴴ =
        (V : Matrix (Fin n) (Fin n) ℂ)ᴴ.map (starRingEnd ℂ) := by
      ext i j; simp [conjTranspose_apply]
    rw [hA, map_conj_mul, map_conj_mul, hD, ← hVh]; rfl
  ext k; by_cases hk : k < n
  · rw [singularValues_eq_of_ordered_svd hσ hanti hA' ⟨k, hk⟩,
      ← singularValues_eq_of_ordered_svd hσ hanti hA ⟨k, hk⟩]
  · have hfin : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = n := finrank_euclideanSpace_fin
    have hle : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) ≤ k := by rw [hfin]; exact not_lt.mp hk
    rw [(toEuclideanLin (A.map (starRingEnd ℂ))).singularValues_of_finrank_le hle,
      (toEuclideanLin A).singularValues_of_finrank_le hle]

/-- Transposing a matrix preserves its singular values. -/
theorem singularValues_transpose (A : Matrix (Fin n) (Fin n) ℂ) :
    (toEuclideanLin Aᵀ).singularValues = (toEuclideanLin A).singularValues := by
  have hT : Aᵀ = Aᴴ.map (starRingEnd ℂ) := by ext i j; simp [conjTranspose_apply]
  rw [hT, singularValues_map_conj, toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.singularValues_adjoint]

/-- **Reciprocal singular values of the inverse**: for any invertible `n × n` matrix `A`,
`(toEuclideanLin A⁻¹).singularValues i = ((toEuclideanLin A).singularValues (Fin.rev i))⁻¹`. -/
theorem singularValues_inv_eq_rev {A : Matrix (Fin n) (Fin n) ℂ} (hAunit : IsUnit A) (i : Fin n) :
    (toEuclideanLin A⁻¹).singularValues i =
      ((toEuclideanLin A).singularValues (Fin.rev i))⁻¹ := by
  obtain ⟨U, V, σ, hσ, hanti, hA⟩ := exists_ordered_svd A
  have hσ_eq : ∀ k : Fin n, (toEuclideanLin A).singularValues k = σ k :=
    singularValues_eq_of_ordered_svd hσ hanti hA
  have hσ_pos : ∀ k : Fin n, 0 < σ k := fun k ↦
    hσ_eq k ▸ (isUnit_iff_forall_singularValues_pos A).mp hAunit k
  let D : Matrix (Fin n) (Fin n) ℂ := diagonal fun k ↦ (σ k : ℂ)
  let Dinv : Matrix (Fin n) (Fin n) ℂ := diagonal fun k ↦ ((σ k)⁻¹ : ℂ)
  have hDD : D * Dinv = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext k
    exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hσ_pos k).ne')
  have hAinv_eq : A⁻¹ = (V : Matrix (Fin n) (Fin n) ℂ) * Dinv *
      (U : Matrix (Fin n) (Fin n) ℂ)ᴴ := Matrix.inv_eq_right_inv <| by
    rw [hA]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (V : Matrix (Fin n) (Fin n) ℂ)ᴴ, unitary_conj_mul V,
      Matrix.one_mul, ← Matrix.mul_assoc D, hDD, Matrix.one_mul, unitary_mul_conj U]
  let Pm : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun r s ↦ if Fin.rev r = s then 1 else 0
  have hPh : Pmᴴ = Pm := by
    ext r s; simp only [Pm, conjTranspose_apply, of_apply, apply_ite star, star_one, star_zero]
    by_cases h : s.rev = r
    · simp [h, (by rw [← h, Fin.rev_rev] : r.rev = s)]
    · have h' : r.rev ≠ s := fun h0 ↦ h (by rw [← h0, Fin.rev_rev]); simp [h, h']
  have hPmL (M : Matrix (Fin n) (Fin n) ℂ) (r s : Fin n) : (Pm * M) r s = M r.rev s := by
    rw [Matrix.mul_apply, Finset.sum_eq_single r.rev
      (fun t _ ht ↦ by simp [Pm, ht.symm]) (by simp)]; simp [Pm]
  have hPmR (M : Matrix (Fin n) (Fin n) ℂ) (r s : Fin n) : (M * Pm) r s = M r s.rev := by
    rw [Matrix.mul_apply, Finset.sum_eq_single s.rev
      (fun t _ ht ↦ by simp [Pm, show t.rev ≠ s from fun h ↦ ht (by rw [← h, Fin.rev_rev])])
      (by simp)]; simp [Pm]
  have hPm_mul : Pm * Pm = 1 := by
    ext r s; rw [hPmL]; by_cases h : r = s
    · subst h; simp [Pm]
    · simp [Pm, h]
  let P : unitaryGroup (Fin n) ℂ :=
    ⟨Pm, by rw [mem_unitaryGroup_iff, star_eq_conjTranspose, hPh, hPm_mul]⟩
  have hP_rev : (P : Matrix (Fin n) (Fin n) ℂ) * Dinv * (P : Matrix (Fin n) (Fin n) ℂ)ᴴ =
      diagonal fun k ↦ (((σ (Fin.rev k))⁻¹ : ℝ) : ℂ) := by
    change Pm * Dinv * Pmᴴ = _; rw [hPh]; ext r s; rw [hPmR, hPmL]
    by_cases h : r = s
    · subst h; simp [Dinv]
    · simp [Dinv, h, Fin.rev_injective.ne h]
  have hAinv_ord : A⁻¹ = ((V * P : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
      diagonal (fun k ↦ (((σ (Fin.rev k))⁻¹ : ℝ) : ℂ)) *
      ((U * P : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
    rw [← hP_rev]; simp only [UnitaryGroup.mul_val, conjTranspose_mul]
    have hP_eq : (P : Matrix (Fin n) (Fin n) ℂ) = Pm := rfl
    rw [hP_eq, hPh, show (V : Matrix (Fin n) (Fin n) ℂ) * Pm * (Pm * Dinv * Pm) *
        (Pm * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ) =
      (V : Matrix (Fin n) (Fin n) ℂ) * ((Pm * Pm) * Dinv * (Pm * Pm)) *
        (U : Matrix (Fin n) (Fin n) ℂ)ᴴ by simp only [Matrix.mul_assoc],
      hPm_mul, Matrix.one_mul, Matrix.mul_one, hAinv_eq]
  have hd_anti : Antitone fun k : Fin n ↦ (σ (Fin.rev k))⁻¹ := fun j k hjk ↦
    inv_anti₀ (hσ_pos (Fin.rev j)) (hanti (Fin.rev_le_rev.mpr hjk))
  rw [singularValues_eq_of_ordered_svd (fun k ↦ inv_nonneg.mpr (hσ (Fin.rev k))) hd_anti
    hAinv_ord i, hσ_eq (Fin.rev i)]

end SingularValueSymmetries

section FourClassSingularValues

variable {n : ℕ}

private lemma rev_sv_of_inv_sv {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsUnit A)
    (hinv : (toEuclideanLin A⁻¹).singularValues = (toEuclideanLin A).singularValues) (i : Fin n) :
    (toEuclideanLin A).singularValues (Fin.rev i) = ((toEuclideanLin A).singularValues i)⁻¹ := by
  have h := singularValues_inv_eq_rev hA (Fin.rev i); rwa [hinv, Fin.rev_rev] at h

private lemma exists_singularValue_eq_one_of_mul_rev_eq_one (hn : Odd n) {σ : Fin n → ℝ}
    (hσ : ∀ i, 0 ≤ σ i) (hmul : ∀ i, σ i * σ (Fin.rev i) = 1) : ∃ i : Fin n, σ i = 1 := by
  obtain ⟨m, rfl⟩ := hn; let k : Fin (2 * m + 1) := ⟨m, by omega⟩
  have hrev : Fin.rev k = k := by ext; simp [k]; omega
  have hsq : σ k ^ 2 = 1 := by simpa [sq, hrev] using hmul k
  exact ⟨k, (sq_eq_one_iff.mp hsq).resolve_right (by linarith [hσ k])⟩

/-- Every singular value of an involutory matrix is strictly positive. -/
theorem IsInvolutory.singularValue_pos {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsInvolutory A)
    (i : Fin n) : 0 < (toEuclideanLin A).singularValues i :=
  (isUnit_iff_forall_singularValues_pos A).mp hA.isUnit i
/-- For an involutory matrix `A`, `σ_{n - 1 - i}(A) = σ_i(A)⁻¹`. -/
theorem IsInvolutory.singularValue_rev_eq_inv {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsInvolutory A)
    (i : Fin n) :
    (toEuclideanLin A).singularValues (Fin.rev i) = ((toEuclideanLin A).singularValues i)⁻¹ :=
  rev_sv_of_inv_sv hA.isUnit (by rw [hA.inv_eq]) i
/-- For an involutory matrix `A`, `σ_i(A) * σ_{n - 1 - i}(A) = 1`. -/
theorem IsInvolutory.singularValue_mul_rev_eq_one {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsInvolutory A) (i : Fin n) :
    (toEuclideanLin A).singularValues i * (toEuclideanLin A).singularValues (Fin.rev i) = 1 := by
  rw [hA.singularValue_rev_eq_inv i]; exact mul_inv_cancel₀ (hA.singularValue_pos i).ne'
/-- Every involutory matrix of odd order has at least one singular value equal to `1`. -/
theorem IsInvolutory.exists_singularValue_eq_one (hn : Odd n) {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsInvolutory A) : ∃ i : Fin n, (toEuclideanLin A).singularValues i = 1 :=
  exists_singularValue_eq_one_of_mul_rev_eq_one hn
    (fun i ↦ (toEuclideanLin A).singularValues_nonneg i) hA.singularValue_mul_rev_eq_one

/-- Every singular value of a skew-involutory matrix is strictly positive. -/
theorem IsSkewInvolutory.singularValue_pos {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsSkewInvolutory A) (i : Fin n) : 0 < (toEuclideanLin A).singularValues i :=
  (isUnit_iff_forall_singularValues_pos A).mp hA.isUnit i
/-- For a skew-involutory matrix `A`, `σ_{n - 1 - i}(A) = σ_i(A)⁻¹`. -/
theorem IsSkewInvolutory.singularValue_rev_eq_inv {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsSkewInvolutory A) (i : Fin n) :
    (toEuclideanLin A).singularValues (Fin.rev i) = ((toEuclideanLin A).singularValues i)⁻¹ :=
  rev_sv_of_inv_sv hA.isUnit (by rw [hA.inv_eq, singularValues_neg]) i
/-- For a skew-involutory matrix `A`, `σ_i(A) * σ_{n - 1 - i}(A) = 1`. -/
theorem IsSkewInvolutory.singularValue_mul_rev_eq_one {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsSkewInvolutory A) (i : Fin n) :
    (toEuclideanLin A).singularValues i * (toEuclideanLin A).singularValues (Fin.rev i) = 1 := by
  rw [hA.singularValue_rev_eq_inv i]; exact mul_inv_cancel₀ (hA.singularValue_pos i).ne'
/-- Every skew-involutory matrix of odd order has at least one singular value equal to `1`. -/
theorem IsSkewInvolutory.exists_singularValue_eq_one (hn : Odd n) {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsSkewInvolutory A) : ∃ i : Fin n, (toEuclideanLin A).singularValues i = 1 :=
  exists_singularValue_eq_one_of_mul_rev_eq_one hn
    (fun i ↦ (toEuclideanLin A).singularValues_nonneg i) hA.singularValue_mul_rev_eq_one

/-- Every singular value of a coninvolutory matrix is strictly positive. -/
theorem IsConinvolutory.singularValue_pos {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsConinvolutory A) (i : Fin n) : 0 < (toEuclideanLin A).singularValues i :=
  (isUnit_iff_forall_singularValues_pos A).mp hA.isUnit i
/-- For a coninvolutory matrix `A`, `σ_{n - 1 - i}(A) = σ_i(A)⁻¹`. -/
theorem IsConinvolutory.singularValue_rev_eq_inv {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsConinvolutory A) (i : Fin n) :
    (toEuclideanLin A).singularValues (Fin.rev i) = ((toEuclideanLin A).singularValues i)⁻¹ :=
  rev_sv_of_inv_sv hA.isUnit (by rw [hA.inv_eq, singularValues_map_conj]) i
/-- For a coninvolutory matrix `A`, `σ_i(A) * σ_{n - 1 - i}(A) = 1`. -/
theorem IsConinvolutory.singularValue_mul_rev_eq_one {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsConinvolutory A) (i : Fin n) :
    (toEuclideanLin A).singularValues i * (toEuclideanLin A).singularValues (Fin.rev i) = 1 := by
  rw [hA.singularValue_rev_eq_inv i]; exact mul_inv_cancel₀ (hA.singularValue_pos i).ne'
/-- Every coninvolutory matrix of odd order has at least one singular value equal to `1`. -/
theorem IsConinvolutory.exists_singularValue_eq_one (hn : Odd n) {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsConinvolutory A) : ∃ i : Fin n, (toEuclideanLin A).singularValues i = 1 :=
  exists_singularValue_eq_one_of_mul_rev_eq_one hn
    (fun i ↦ (toEuclideanLin A).singularValues_nonneg i) hA.singularValue_mul_rev_eq_one

/-- Every singular value of a skew-coninvolutory matrix is strictly positive. -/
theorem IsSkewConinvolutory.singularValue_pos {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsSkewConinvolutory A) (i : Fin n) : 0 < (toEuclideanLin A).singularValues i :=
  (isUnit_iff_forall_singularValues_pos A).mp hA.isUnit i
/-- For a skew-coninvolutory matrix `A`, `σ_{n - 1 - i}(A) = σ_i(A)⁻¹`. -/
theorem IsSkewConinvolutory.singularValue_rev_eq_inv {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsSkewConinvolutory A) (i : Fin n) :
    (toEuclideanLin A).singularValues (Fin.rev i) = ((toEuclideanLin A).singularValues i)⁻¹ :=
  rev_sv_of_inv_sv hA.isUnit (by rw [hA.inv_eq, singularValues_neg, singularValues_map_conj]) i
/-- For a skew-coninvolutory matrix `A`, `σ_i(A) * σ_{n - 1 - i}(A) = 1`. -/
theorem IsSkewConinvolutory.singularValue_mul_rev_eq_one {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsSkewConinvolutory A) (i : Fin n) :
    (toEuclideanLin A).singularValues i * (toEuclideanLin A).singularValues (Fin.rev i) = 1 := by
  rw [hA.singularValue_rev_eq_inv i]; exact mul_inv_cancel₀ (hA.singularValue_pos i).ne'
/-- Skew-coninvolutory matrices exist only in even dimensions. -/
theorem IsSkewConinvolutory.even_card {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : IsSkewConinvolutory A) : Even (Fintype.card m) := by
  have hdet := congrArg Matrix.det (isSkewConinvolutory_iff.mp hA)
  rw [Matrix.det_mul, ← RingHom.mapMatrix_apply (starRingEnd ℂ), ← RingHom.map_det,
    det_neg, det_one, mul_one] at hdet
  have hre := congrArg Complex.re hdet
  by_contra hnot; rw [(Nat.not_even_iff_odd.mp hnot).neg_one_pow] at hre
  have hre' : A.det.re * A.det.re + A.det.im * A.det.im = -1 := by
    simpa [mul_comm, Complex.conj_mul'] using hre
  nlinarith [sq_nonneg A.det.re, sq_nonneg A.det.im]
/-- Skew-coninvolutory `n × n` matrices exist only for even `n`. -/
theorem IsSkewConinvolutory.even {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsSkewConinvolutory A) : Even n := by simpa using hA.even_card

end FourClassSingularValues

section TripletPairings

variable {n : Type*} [Fintype n]

private lemma norm_toLp_star (x : n → ℂ) : ‖WithLp.toLp 2 (star x)‖ = ‖WithLp.toLp 2 x‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]; simp

private lemma map_conj_mulVec_star (A : Matrix n n ℂ) (x : n → ℂ) :
    (A.map (starRingEnd ℂ)) *ᵥ (star x) = star (A *ᵥ x) := by
  ext i; simp [mulVec, dotProduct, star_sum]

private lemma mulVec_pair_eq [DecidableEq n] {A B : Matrix n n ℂ} {x y : n → ℂ} {σ : ℝ}
    (hσ : 0 < σ) (hAB : A * B = 1) (hBy : B *ᵥ y = (σ : ℂ) • x) :
    A *ᵥ x = ((σ⁻¹ : ℝ) : ℂ) • y := by
  have h1 : (σ : ℂ) • (A *ᵥ x) = y := by
    calc (σ : ℂ) • (A *ᵥ x) = A *ᵥ ((σ : ℂ) • x) := (Matrix.mulVec_smul A _ x).symm
      _ = y := by rw [← hBy, Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec]
  rw [← one_smul ℂ (A *ᵥ x), ← inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hσ.ne'),
    mul_smul, h1, Complex.ofReal_inv]

section Pairings

variable [DecidableEq n]

/-- For an involutory matrix `A`, `(u, v, σ)` is a singular triplet iff `(v, u, σ⁻¹)` is. -/
theorem IsInvolutory.isSingularTriplet_iff {A : Matrix n n ℂ} (hA : IsInvolutory A)
    {u v : n → ℂ} {σ : ℝ} : IsSingularTriplet A u v σ ↔ IsSingularTriplet A v u σ⁻¹ := by
  have hfwd : ∀ {x y : n → ℂ} {τ : ℝ},
      IsSingularTriplet A x y τ → IsSingularTriplet A y x τ⁻¹ := fun h ↦
    ⟨h.2.1, h.1, inv_nonneg.mpr h.2.2.1,
      mulVec_pair_eq (h.pos_of_isUnit hA.isUnit) hA.mul_self h.2.2.2⟩
  exact ⟨hfwd, fun h ↦ by simpa only [inv_inv] using hfwd h⟩

/-- For an involutory matrix `A`, `(u, v, σ)` is a full singular triplet iff `(v, u, σ⁻¹)` is. -/
theorem IsInvolutory.isFullSingularTriplet_iff {A : Matrix n n ℂ} (hA : IsInvolutory A)
    {u v : n → ℂ} {σ : ℝ} :
    IsFullSingularTriplet A u v σ ↔ IsFullSingularTriplet A v u σ⁻¹ := by
  have hfwd : ∀ {x y : n → ℂ} {τ : ℝ},
      IsFullSingularTriplet A x y τ → IsFullSingularTriplet A y x τ⁻¹ := fun ⟨ht, hAhx⟩ ↦
    ⟨hA.isSingularTriplet_iff.mp ht,
      mulVec_pair_eq (ht.pos_of_isUnit hA.isUnit) hA.conjTranspose.mul_self hAhx⟩
  exact ⟨hfwd, fun h ↦ by simpa only [inv_inv] using hfwd h⟩

/-- For a skew-involutory matrix `A`, `(u, v, σ)` is a singular triplet iff `(-v, u, σ⁻¹)` is. -/
theorem IsSkewInvolutory.isSingularTriplet_iff {A : Matrix n n ℂ} (hA : IsSkewInvolutory A)
    {u v : n → ℂ} {σ : ℝ} : IsSingularTriplet A u v σ ↔ IsSingularTriplet A (-v) u σ⁻¹ := by
  have hfwd : ∀ {x y : n → ℂ} {τ : ℝ},
      IsSingularTriplet A x y τ → IsSingularTriplet A (-y) x τ⁻¹ := fun h ↦
    ⟨by simpa using h.2.1, h.1, inv_nonneg.mpr h.2.2.1,
      mulVec_pair_eq (h.pos_of_isUnit hA.isUnit) (by rw [Matrix.mul_neg, hA.mul_self, neg_neg])
        (by rw [Matrix.neg_mulVec, Matrix.mulVec_neg, neg_neg, h.2.2.2])⟩
  exact ⟨hfwd, fun h ↦ by simpa only [inv_inv, isSingularTriplet_neg_iff] using hfwd h⟩

/-- For a skew-involutory matrix `A`, `(u, v, σ)` is a full singular triplet iff
`(-v, u, σ⁻¹)` is. -/
theorem IsSkewInvolutory.isFullSingularTriplet_iff {A : Matrix n n ℂ} (hA : IsSkewInvolutory A)
    {u v : n → ℂ} {σ : ℝ} :
    IsFullSingularTriplet A u v σ ↔ IsFullSingularTriplet A (-v) u σ⁻¹ := by
  have hfwd : ∀ (x y : n → ℂ) (τ : ℝ),
      IsFullSingularTriplet A x y τ → IsFullSingularTriplet A (-y) x τ⁻¹ := fun x y τ ⟨ht, hAhx⟩ ↦
    ⟨hA.isSingularTriplet_iff.mp ht, by
      have hAhv : Aᴴ *ᵥ y = ((τ⁻¹ : ℝ) : ℂ) • (-x) := mulVec_pair_eq (ht.pos_of_isUnit hA.isUnit)
        (by rw [Matrix.mul_neg, hA.conjTranspose.mul_self, neg_neg])
        (by rw [Matrix.neg_mulVec, Matrix.mulVec_neg, neg_neg, hAhx])
      rw [Matrix.mulVec_neg, hAhv, smul_neg, neg_neg]⟩
  exact ⟨hfwd _ _ _, fun h ↦ by
    simpa only [inv_inv, isFullSingularTriplet_neg_iff] using hfwd _ _ _ h⟩

/-- For a coninvolutory matrix `A`, `(u, v, σ)` is a singular triplet iff
`(star v, star u, σ⁻¹)` is. -/
theorem IsConinvolutory.isSingularTriplet_iff {A : Matrix n n ℂ} (hA : IsConinvolutory A)
    {u v : n → ℂ} {σ : ℝ} :
    IsSingularTriplet A u v σ ↔ IsSingularTriplet A (star v) (star u) σ⁻¹ := by
  have hfwd : ∀ {x y : n → ℂ} {τ : ℝ},
      IsSingularTriplet A x y τ → IsSingularTriplet A (star y) (star x) τ⁻¹ :=
    fun ⟨hx, hy, hτ, hAy⟩ ↦ ⟨by rwa [norm_toLp_star], by rwa [norm_toLp_star], inv_nonneg.mpr hτ,
      mulVec_pair_eq (IsSingularTriplet.pos_of_isUnit hA.isUnit ⟨hx, hy, hτ, hAy⟩)
        (isConinvolutory_iff.mp hA) (by rw [map_conj_mulVec_star, hAy]; ext i; simp)⟩
  exact ⟨hfwd, fun h ↦ by simpa only [inv_inv, star_star] using hfwd h⟩

/-- For a coninvolutory matrix `A`, `(u, v, σ)` is a full singular triplet iff
`(star v, star u, σ⁻¹)` is. -/
theorem IsConinvolutory.isFullSingularTriplet_iff {A : Matrix n n ℂ} (hA : IsConinvolutory A)
    {u v : n → ℂ} {σ : ℝ} :
    IsFullSingularTriplet A u v σ ↔ IsFullSingularTriplet A (star v) (star u) σ⁻¹ := by
  have hfwd : ∀ {x y : n → ℂ} {τ : ℝ},
      IsFullSingularTriplet A x y τ → IsFullSingularTriplet A (star y) (star x) τ⁻¹ :=
    fun ⟨ht, hAhx⟩ ↦ ⟨hA.isSingularTriplet_iff.mp ht,
      mulVec_pair_eq (ht.pos_of_isUnit hA.isUnit) (isConinvolutory_iff.mp hA.conjTranspose) (by
        rw [map_conj_mulVec_star, hAhx]; ext i; simp)⟩
  exact ⟨hfwd, fun h ↦ by simpa only [inv_inv, star_star] using hfwd h⟩

/-- For a skew-coninvolutory matrix `A`, `(u, v, σ)` is a singular triplet iff
`(-star v, star u, σ⁻¹)` is. -/
theorem IsSkewConinvolutory.isSingularTriplet_iff {A : Matrix n n ℂ}
    (hA : IsSkewConinvolutory A) {u v : n → ℂ} {σ : ℝ} :
    IsSingularTriplet A u v σ ↔ IsSingularTriplet A (-star v) (star u) σ⁻¹ := by
  have hfwd : ∀ {x y : n → ℂ} {τ : ℝ},
      IsSingularTriplet A x y τ → IsSingularTriplet A (-star y) (star x) τ⁻¹ :=
    fun ⟨hx, hy, hτ, hAy⟩ ↦ ⟨by rw [WithLp.toLp_neg, norm_neg, norm_toLp_star, hy],
      by rwa [norm_toLp_star], inv_nonneg.mpr hτ, mulVec_pair_eq
        (IsSingularTriplet.pos_of_isUnit hA.isUnit ⟨hx, hy, hτ, hAy⟩)
        (by rw [Matrix.mul_neg, isSkewConinvolutory_iff.mp hA, neg_neg]) (by
          rw [Matrix.neg_mulVec, Matrix.mulVec_neg, neg_neg, map_conj_mulVec_star, hAy]
          ext i; simp)⟩
  exact ⟨hfwd, fun h ↦ isSingularTriplet_neg_iff.mp <| by
    simpa only [inv_inv, star_neg, neg_neg, star_star] using hfwd h⟩

/-- For a skew-coninvolutory matrix `A`, `(u, v, σ)` is a full singular triplet iff
`(-star v, star u, σ⁻¹)` is. -/
theorem IsSkewConinvolutory.isFullSingularTriplet_iff {A : Matrix n n ℂ}
    (hA : IsSkewConinvolutory A) {u v : n → ℂ} {σ : ℝ} :
    IsFullSingularTriplet A u v σ ↔ IsFullSingularTriplet A (-star v) (star u) σ⁻¹ := by
  have hfwd : ∀ (x y : n → ℂ) (τ : ℝ),
      IsFullSingularTriplet A x y τ → IsFullSingularTriplet A (-star y) (star x) τ⁻¹ :=
    fun x y τ ⟨ht, hAhx⟩ ↦ ⟨hA.isSingularTriplet_iff.mp ht, by
      have hAhv : Aᴴ *ᵥ star y = ((τ⁻¹ : ℝ) : ℂ) • (-star x) :=
        mulVec_pair_eq (ht.pos_of_isUnit hA.isUnit)
          (by rw [Matrix.mul_neg, isSkewConinvolutory_iff.mp hA.conjTranspose, neg_neg]) (by
            rw [Matrix.neg_mulVec, Matrix.mulVec_neg, neg_neg, map_conj_mulVec_star, hAhx]
            ext i; simp)
      rw [Matrix.mulVec_neg, hAhv, smul_neg, neg_neg]⟩
  exact ⟨hfwd _ _ _, fun h ↦ isFullSingularTriplet_neg_iff.mp <| by
    simpa only [inv_inv, star_neg, neg_neg, star_star] using hfwd _ _ _ h⟩

end Pairings

end TripletPairings

section SpectrumBounds

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Every eigenvalue of an involutory matrix is `1` or `-1`. -/
theorem IsInvolutory.eigenvalue_eq_one_or_neg_one {A : Matrix n n ℂ} (hA : IsInvolutory A)
    {μ : ℂ} {x : n → ℂ} (hx : x ≠ 0) (hAx : A *ᵥ x = μ • x) : μ = 1 ∨ μ = -1 := by
  have hsq : x = (μ ^ 2) • x := by
    calc x = (A * A) *ᵥ x := by rw [hA.mul_self, Matrix.one_mulVec]
      _ = (μ ^ 2) • x := by rw [← Matrix.mulVec_mulVec, hAx, Matrix.mulVec_smul, hAx, smul_smul, sq]
  exact sq_eq_one_iff.mp (sub_eq_zero.mp ((smul_eq_zero.mp
    (by rw [sub_smul, one_smul, ← hsq, sub_self])).resolve_right hx))
/-- The spectrum of an involutory matrix is contained in `{1, -1}`. -/
theorem IsInvolutory.spectrum_subset {A : Matrix n n ℂ} (hA : IsInvolutory A) :
    spectrum ℂ A ⊆ ({1, -1} : Set ℂ) := fun _ hμ ↦ by
  obtain ⟨x, hx, hAx⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  exact hA.eigenvalue_eq_one_or_neg_one hx hAx
/-- Every involutory complex matrix is diagonalizable. -/
theorem IsInvolutory.isDiagonalizable {A : Matrix n n ℂ} (hA : IsInvolutory A) :
    Matrix.IsDiagonalizable A :=
  Matrix.isDiagonalizable_of_sq_eq_one two_ne_zero (isInvolutory_iff.mp hA)

/-- Every eigenvalue of a skew-involutory matrix is `Complex.I` or `-Complex.I`. -/
theorem IsSkewInvolutory.eigenvalue_eq_I_or_neg_I {A : Matrix n n ℂ} (hA : IsSkewInvolutory A)
    {μ : ℂ} {x : n → ℂ} (hx : x ≠ 0) (hAx : A *ᵥ x = μ • x) :
    μ = Complex.I ∨ μ = -Complex.I := by
  have hsq : -x = (μ ^ 2) • x := by
    calc -x = (A * A) *ᵥ x := by rw [hA.mul_self, Matrix.neg_mulVec, Matrix.one_mulVec]
      _ = (μ ^ 2) • x := by rw [← Matrix.mulVec_mulVec, hAx, Matrix.mulVec_smul, hAx, smul_smul, sq]
  have hμ : μ ^ 2 - Complex.I ^ 2 = 0 := by
    rw [Complex.I_sq, sub_neg_eq_add]
    exact (smul_eq_zero.mp (by rw [add_smul, one_smul, ← hsq, neg_add_cancel])).resolve_right hx
  rcases mul_eq_zero.mp (by linear_combination hμ : (μ - Complex.I) * (μ + Complex.I) = 0) with
    h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h)
/-- The spectrum of a skew-involutory matrix is contained in `{Complex.I, -Complex.I}`. -/
theorem IsSkewInvolutory.spectrum_subset {A : Matrix n n ℂ} (hA : IsSkewInvolutory A) :
    spectrum ℂ A ⊆ ({Complex.I, -Complex.I} : Set ℂ) := fun _ hμ ↦ by
  obtain ⟨x, hx, hAx⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  exact hA.eigenvalue_eq_I_or_neg_I hx hAx
/-- Every skew-involutory complex matrix is diagonalizable. -/
theorem IsSkewInvolutory.isDiagonalizable {A : Matrix n n ℂ} (hA : IsSkewInvolutory A) :
    Matrix.IsDiagonalizable A := by
  obtain ⟨C, hC, hAC⟩ := isSkewInvolutory_iff_exists_isInvolutory.mp hA
  exact hAC ▸ hC.isDiagonalizable.smul Complex.I

end SpectrumBounds

section Witnesses

/-- Non-normal `2 × 2` involutory witness: `[[1, 1], [0, -1]]`. -/
theorem exists_nonnormal_isInvolutory :
    ∃ A : Matrix (Fin 2) (Fin 2) ℂ, IsInvolutory A ∧ Aᴴ * A ≠ A * Aᴴ :=
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1 else if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 1 then -1 else 0
  ⟨A, by rw [isInvolutory_iff, sq]; ext i j; fin_cases i <;> fin_cases j <;> simp [A,
      Matrix.mul_apply], fun h ↦ by
    have h0 := congr_fun₂ h 0 0; simp [A, Matrix.mul_apply, conjTranspose_apply] at h0⟩

/-- Non-normal `2 × 2` skew-involutory witness: `[[I, I], [0, -I]]`. -/
theorem exists_nonnormal_isSkewInvolutory :
    ∃ A : Matrix (Fin 2) (Fin 2) ℂ, IsSkewInvolutory A ∧ Aᴴ * A ≠ A * Aᴴ :=
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then Complex.I else
    if i = 0 ∧ j = 1 then Complex.I else if i = 1 ∧ j = 1 then -Complex.I else 0
  ⟨A, by rw [isSkewInvolutory_iff, sq]; ext i j; fin_cases i <;> fin_cases j <;> simp [A,
      Matrix.mul_apply], fun h ↦ by
    have h0 := congr_fun₂ h 0 0; simp [A, Matrix.mul_apply, conjTranspose_apply] at h0⟩

/-- Non-normal complex (non-real) `2 × 2` coninvolutory witness: `[[0, 2*I], [I/2, 0]]`. -/
theorem exists_nonnormal_isConinvolutory :
    ∃ A : Matrix (Fin 2) (Fin 2) ℂ, IsConinvolutory A ∧ Aᴴ * A ≠ A * Aᴴ :=
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 2 * Complex.I else
    if i = 1 ∧ j = 0 then (2 : ℂ)⁻¹ * Complex.I else 0
  ⟨A, by rw [isConinvolutory_iff]; ext i j; fin_cases i <;> fin_cases j <;> simp [A,
      Matrix.mul_apply, Complex.conj_ofNat] <;> ring_nf <;> norm_num [Complex.I_sq], fun h ↦ by
    have h0 := congrArg Complex.re (congr_fun₂ h 0 0)
    simp [A, Matrix.mul_apply, conjTranspose_apply, Complex.conj_ofNat] at h0; norm_num at h0⟩

/-- Non-normal complex `2 × 2` skew-coninvolutory witness: `[[0, 2*I], [-I/2, 0]]`. -/
theorem exists_nonnormal_isSkewConinvolutory :
    ∃ A : Matrix (Fin 2) (Fin 2) ℂ, IsSkewConinvolutory A ∧ Aᴴ * A ≠ A * Aᴴ :=
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 2 * Complex.I else
    if i = 1 ∧ j = 0 then -((2 : ℂ)⁻¹ * Complex.I) else 0
  ⟨A, by rw [isSkewConinvolutory_iff]; ext i j; fin_cases i <;> fin_cases j <;> simp [A,
      Matrix.mul_apply, Complex.conj_ofNat] <;> ring_nf <;> norm_num [Complex.I_sq], fun h ↦ by
    have h0 := congrArg Complex.re (congr_fun₂ h 0 0)
    simp [A, Matrix.mul_apply, conjTranspose_apply, Complex.conj_ofNat] at h0; norm_num at h0⟩

end Witnesses

end Papers.arxiv_1905_11106

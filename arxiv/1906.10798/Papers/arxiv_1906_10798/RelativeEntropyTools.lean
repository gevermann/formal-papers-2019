module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Szilárd Szalay, "k-stretchability of
   entanglement, and the duality of k-separability and k-producibility", Quantum 3, 204 (2019)
   (accepted 2019-11-05; DOI: https://doi.org/10.22331/q-2019-12-02-204; arXiv:1906.10798,
   https://arxiv.org/abs/1906.10798). Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import Papers.arxiv_1906_10798.QuantumChannels
public import TauCeti.Analysis.Matrix.Entropy

import PaperLib.Analysis.Matrix.LiebConcavity
import PaperLib.Analysis.Matrix.SkewHermitianSpectral
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Topology.Instances.Matrix

/-!
# Faithfulness, Isometric Invariance, and Regularization of Relative Entropy

This module establishes core properties of Umegaki relative entropy for complex density matrices
and positive semidefinite operators used across the data processing and correlation measure proofs
of Szilárd Szalay, *"k-stretchability of entanglement, and the duality of k-separability and
k-producibility"* (*Quantum* 3, 204 (2019); `arXiv:1906.10798`, Section 2.1 and Appendix B).

## Main declarations

- `relativeEntropy_eq_zero_iff`: `Matrix.relativeEntropy ρ σ = 0 ↔ ρ = σ` on density matrices.
- `relativeEntropy_conj_of_conjTranspose_mul_self`: invariance of relative entropy under isometric
  conjugation `ρ ↦ W * ρ * Wᴴ` (`Wᴴ * W = 1`).
- `relativeEntropy_submatrix_equiv`: invariance of relative entropy under row/column bijection
  reindexing.
- `relativeEntropy_isometry_block`: invariance of relative entropy when lifting positive definite
  matrices along an isometry plus scalar orthogonal complement `W * A * Wᴴ + c • (1 - W * Wᴴ)`.
- `relativeEntropy_add_smul_one_le`, `tendsto_relativeEntropy_add_smul_one_right`,
  `tendsto_relativeEntropy_add_smul_one_left`, `tendsto_relativeEntropy_posDef_pairs`:
  regularization and continuity lemmas for approaching positive semidefinite inputs from the
  positive definite interior.

## Source correspondence

- `dualPP.tex` (*Quantum* 3, 204 (2019), accepted 2019-11-05; `arXiv:1906.10798`):
  - Section 2.1: `relativeEntropy_eq_zero_iff`.

-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1906_10798

open Filter Matrix NormedSpace Topology
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

section RelativeEntropyBasic

/-- Umegaki relative entropy between density matrices vanishes if and only if they are equal. -/
theorem relativeEntropy_eq_zero_iff {m : Type*} [Fintype m] [DecidableEq m]
    {ρ σ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    Matrix.relativeEntropy ρ σ = 0 ↔ ρ = σ :=
  Matrix.IsDensityMatrix.relativeEntropy_eq_zero_iff hρ hσ

private lemma ker_conj_le_iff_of_conjTranspose_mul_self {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] {W : Matrix n m ℂ} (hW : Wᴴ * W = 1) (ρ σ : Matrix m m ℂ) :
    LinearMap.ker (W * σ * Wᴴ).mulVecLin ≤ LinearMap.ker (W * ρ * Wᴴ).mulVecLin ↔
      LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin := by
  have hmem (X : Matrix m m ℂ) (v : n → ℂ) :
      v ∈ LinearMap.ker (W * X * Wᴴ).mulVecLin ↔ Wᴴ *ᵥ v ∈ LinearMap.ker X.mulVecLin := by
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec]
    constructor
    · intro hv
      have h1 := congrArg (Wᴴ *ᵥ ·) hv
      rw [Matrix.mulVec_mulVec, hW, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
      exact h1
    · intro hv
      rw [hv, Matrix.mulVec_zero]
  have hsurj : Function.Surjective (mulVec Wᴴ) := fun w =>
    ⟨W *ᵥ w, by rw [Matrix.mulVec_mulVec, hW, Matrix.one_mulVec]⟩
  constructor
  · intro hle w hw
    obtain ⟨v, rfl⟩ := hsurj w
    exact (hmem ρ v).mp (hle ((hmem σ v).mpr hw))
  · intro hle v hv
    exact (hmem ρ v).mpr (hle ((hmem σ v).mp hv))

/-- Conjugation by an isometry `W` (`Wᴴ * W = 1`) preserves Umegaki relative entropy for all
pairs of matrices. -/
theorem relativeEntropy_conj_of_conjTranspose_mul_self {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {W : Matrix n m ℂ} (hW : Wᴴ * W = 1) (ρ σ : Matrix m m ℂ) :
    Matrix.relativeEntropy (W * ρ * Wᴴ) (W * σ * Wᴴ) = Matrix.relativeEntropy ρ σ := by
  by_cases hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin
  · have hkerW :
        LinearMap.ker (W * σ * Wᴴ).mulVecLin ≤ LinearMap.ker (W * ρ * Wᴴ).mulVecLin :=
      (ker_conj_le_iff_of_conjTranspose_mul_self hW ρ σ).mpr hker
    rw [Matrix.relativeEntropy_of_ker_le hkerW, Matrix.relativeEntropy_of_ker_le hker,
      Matrix.cfc_conj_of_conjTranspose_mul_self hW Real.log_zero ρ,
      Matrix.cfc_conj_of_conjTranspose_mul_self hW Real.log_zero σ]
    have hprod :
        (W * ρ * Wᴴ) * (W * cfc Real.log ρ * Wᴴ - W * cfc Real.log σ * Wᴴ) =
          W * (ρ * (cfc Real.log ρ - cfc Real.log σ)) * Wᴴ := by
      rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul]
      simp only [Matrix.mul_assoc]
      congr 2
      · rw [← Matrix.mul_assoc Wᴴ W, hW, Matrix.one_mul]
      · rw [← Matrix.mul_assoc Wᴴ W, hW, Matrix.one_mul]
    rw [hprod, Matrix.trace_conj_of_conjTranspose_mul_self hW]
  · have hkerW :
        ¬ LinearMap.ker (W * σ * Wᴴ).mulVecLin ≤ LinearMap.ker (W * ρ * Wᴴ).mulVecLin :=
      mt (ker_conj_le_iff_of_conjTranspose_mul_self hW ρ σ).mp hker
    rw [Matrix.relativeEntropy_of_not_ker_le hkerW, Matrix.relativeEntropy_of_not_ker_le hker]

/-- Reindexing both rows and columns of two matrices by a bijection `e : n ≃ m` preserves
Umegaki relative entropy. -/
theorem relativeEntropy_submatrix_equiv {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (e : n ≃ m) (ρ σ : Matrix m m ℂ) :
    Matrix.relativeEntropy (ρ.submatrix e e) (σ.submatrix e e) = Matrix.relativeEntropy ρ σ := by
  let W : Matrix n m ℂ := Matrix.of fun a i => if e a = i then 1 else 0
  have hW : Wᴴ * W = 1 := by
    ext i j
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, Matrix.one_apply, W]
    rw [Finset.sum_eq_single (e.symm i)]
    · simp
    · intro a _ ha
      have hne : e a ≠ i := fun h => ha (e.injective (h.trans (e.apply_symm_apply i).symm))
      simp [hne]
    · simp
  have hconj (X : Matrix m m ℂ) : W * X * Wᴴ = X.submatrix e e := by
    ext a b
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, submatrix_apply, W]
    rw [Finset.sum_eq_single (e b)]
    · simp only [↓reduceIte, star_one, mul_one]
      rw [Finset.sum_eq_single (e a)]
      · simp
      · intro i _ hi; simp [hi.symm]
      · simp
    · intro j _ hj; simp [hj.symm]
    · simp
  rw [← hconj ρ, ← hconj σ, relativeEntropy_conj_of_conjTranspose_mul_self hW]

/-- Functional calculus `cfc Real.log` on a block-isometry lift
`W * A * Wᴴ + c • (1 - W * Wᴴ)`. -/
lemma cfc_log_isometry_block {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {W : Matrix n m ℂ} (hW : Wᴴ * W = 1)
    {A : Matrix m m ℂ} (hA : A.PosDef) {c : ℝ} :
    cfc Real.log (W * A * Wᴴ + c • (1 - W * Wᴴ)) =
      W * cfc Real.log A * Wᴴ + Real.log c • (1 - W * Wᴴ) := by
  set Q : Matrix n n ℂ := 1 - W * Wᴴ
  set B : Matrix n n ℂ := W * A * Wᴴ + c • Q
  have hQ_herm : Q.IsHermitian := by
    simp only [Q, IsHermitian, conjTranspose_sub, conjTranspose_one, conjTranspose_mul,
      conjTranspose_conjTranspose]
  have hB : B.IsHermitian := by
    refine IsHermitian.add ?_ ?_
    · rw [Matrix.isHermitian_conj_iff_of_conjTranspose_mul_self hW]
      exact hA.isHermitian
    · rw [Matrix.IsHermitian, conjTranspose_smul, star_trivial, hQ_herm.eq]
  have hWQ : Wᴴ * Q = 0 := by
    dsimp only [Q]
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hW, Matrix.one_mul, sub_self]
  have hQW : Q * W = 0 := by
    dsimp only [Q]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hW, Matrix.mul_one, sub_self]
  have hQQ : Q * Q = Q := by
    calc Q * Q = (1 - W * Wᴴ) * Q := rfl
      _ = Q - W * (Wᴴ * Q) := by rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
      _ = Q := by rw [hWQ, Matrix.mul_zero, sub_zero]
  have hBW : B * W = W * A := by
    dsimp only [B]
    rw [Matrix.add_mul, Matrix.smul_mul, hQW, smul_zero, add_zero, Matrix.mul_assoc (W * A) Wᴴ W,
      Matrix.mul_assoc W A (Wᴴ * W), hW, Matrix.mul_one]
  have hcfcW : cfc Real.log B * W = W * cfc Real.log A :=
    hB.cfc_mul_eq_mul_cfc hA.isHermitian hBW Real.log
  have hc1_herm : (c • (1 : Matrix n n ℂ)).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_smul, star_trivial, conjTranspose_one]
  have hBQ : B * Q = Q * (c • (1 : Matrix n n ℂ)) := by
    dsimp only [B]
    rw [Matrix.add_mul, Matrix.mul_assoc (W * A) Wᴴ Q, hWQ, Matrix.mul_zero, zero_add,
      smul_mul_assoc, hQQ, mul_smul_comm, Matrix.mul_one]
  have hcfc_c : cfc Real.log (c • (1 : Matrix n n ℂ)) = Real.log c • (1 : Matrix n n ℂ) := by
    have hsmul : c • (1 : Matrix n n ℂ) = algebraMap ℝ (Matrix n n ℂ) c :=
      (Algebra.algebraMap_eq_smul_one c).symm
    rw [hsmul, cfc_algebraMap]
    change algebraMap ℝ (Matrix n n ℂ) (Real.log c) = Real.log c • (1 : Matrix n n ℂ)
    exact Algebra.algebraMap_eq_smul_one (Real.log c)
  have hcfcQ : cfc Real.log B * Q = Real.log c • Q := by
    have h := hB.cfc_mul_eq_mul_cfc hc1_herm hBQ Real.log
    rwa [hcfc_c, mul_smul_comm, Matrix.mul_one] at h
  have hsum_proj : W * Wᴴ + Q = 1 := by
    dsimp only [Q]
    exact add_sub_cancel _ _
  calc cfc Real.log B
      = cfc Real.log B * (W * Wᴴ + Q) := by rw [hsum_proj, Matrix.mul_one]
    _ = (cfc Real.log B * W) * Wᴴ + cfc Real.log B * Q := by
        rw [Matrix.mul_add, Matrix.mul_assoc]
    _ = W * cfc Real.log A * Wᴴ + Real.log c • Q := by rw [hcfcW, hcfcQ]

/-- Compression identity for multiplying a conjugated matrix against the logarithm of a
block-isometry lift. -/
lemma mul_cfc_log_isometry_block {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {W : Matrix n m ℂ} (hW : Wᴴ * W = 1)
    {A : Matrix m m ℂ} (hA : A.PosDef) (c : ℝ) (B : Matrix m m ℂ) :
    (W * B * Wᴴ) * cfc Real.log (W * A * Wᴴ + c • (1 - W * Wᴴ)) =
      W * (B * cfc Real.log A) * Wᴴ := by
  set Q : Matrix n n ℂ := 1 - W * Wᴴ
  have hWQ : Wᴴ * Q = 0 := by
    dsimp only [Q]
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hW, Matrix.one_mul, sub_self]
  rw [cfc_log_isometry_block hW hA, Matrix.mul_add, mul_smul_comm]
  have h1 : (W * B * Wᴴ) * (W * cfc Real.log A * Wᴴ) = W * (B * cfc Real.log A) * Wᴴ := by
    calc (W * B * Wᴴ) * (W * cfc Real.log A * Wᴴ)
        = W * B * (Wᴴ * W) * cfc Real.log A * Wᴴ := by simp only [Matrix.mul_assoc]
      _ = W * (B * cfc Real.log A) * Wᴴ := by
          rw [hW, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have h2 : (W * B * Wᴴ) * (1 - W * Wᴴ) = 0 := by
    change (W * B * Wᴴ) * Q = 0
    rw [Matrix.mul_assoc (W * B) Wᴴ Q, hWQ, Matrix.mul_zero]
  rw [h2, smul_zero, add_zero, h1]

/-- Lifting a positive definite matrix along an isometry `W` plus a strictly positive multiple of
the complementary projection `1 - W * Wᴴ` yields a positive definite matrix. -/
lemma posDef_isometry_block {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {W : Matrix n m ℂ} (hW : Wᴴ * W = 1)
    {A : Matrix m m ℂ} (hA : A.PosDef) {c : ℝ} (hc : 0 < c) :
    (W * A * Wᴴ + c • (1 - W * Wᴴ)).PosDef := by
  set Q : Matrix n n ℂ := 1 - W * Wᴴ
  have h1 : (W * A * Wᴴ).PosSemidef := hA.posSemidef.mul_mul_conjTranspose_same W
  have hWQ : Wᴴ * Q = 0 := by
    dsimp only [Q]
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hW, Matrix.one_mul, sub_self]
  have hQQ : Q * Q = Q := by
    calc Q * Q = (1 - W * Wᴴ) * Q := rfl
      _ = Q - W * (Wᴴ * Q) := by rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
      _ = Q := by rw [hWQ, Matrix.mul_zero, sub_zero]
  have hQh : Qᴴ = Q := by
    simp only [Q, conjTranspose_sub, conjTranspose_one, conjTranspose_mul,
      conjTranspose_conjTranspose]
  have h2 : Q.PosSemidef := by
    rw [show Q = Qᴴ * Q by rw [hQh, hQQ]]
    exact Matrix.posSemidef_conjTranspose_mul_self Q
  refine (h1.add (h2.smul hc.le)).posDef_iff_mulVec_injective.mpr fun a b hab => sub_eq_zero.mp ?_
  set v : n → ℂ := a - b
  have hv' : (W * A * Wᴴ + c • Q) *ᵥ v = 0 := by
    dsimp only [v]
    rw [mulVec_sub, hab, sub_self]
  have h0 : RCLike.re (star v ⬝ᵥ (W * A * Wᴴ + c • Q) *ᵥ v) = 0 := by
    rw [hv', dotProduct_zero, map_zero]
  rw [add_mulVec, dotProduct_add, map_add, smul_mulVec, dotProduct_smul, RCLike.smul_re] at h0
  have hre1 : 0 ≤ RCLike.re (star v ⬝ᵥ (W * A * Wᴴ) *ᵥ v) :=
    (RCLike.nonneg_iff.mp (h1.dotProduct_mulVec_nonneg v)).1
  have hre2 : 0 ≤ RCLike.re (star v ⬝ᵥ Q *ᵥ v) :=
    (RCLike.nonneg_iff.mp (h2.dotProduct_mulVec_nonneg v)).1
  have hz1 : RCLike.re (star v ⬝ᵥ (W * A * Wᴴ) *ᵥ v) = 0 := by
    linarith [mul_nonneg hc.le hre2]
  have hz2 : c * RCLike.re (star v ⬝ᵥ Q *ᵥ v) = 0 := by linarith
  have hWv : Wᴴ *ᵥ v = 0 := by
    have hA_eq : star (Wᴴ *ᵥ v) ⬝ᵥ A *ᵥ (Wᴴ *ᵥ v) = star v ⬝ᵥ (W * A * Wᴴ) *ᵥ v := by
      calc star (Wᴴ *ᵥ v) ⬝ᵥ A *ᵥ (Wᴴ *ᵥ v)
          = (star v ᵥ* Wᴴᴴ) ⬝ᵥ A *ᵥ (Wᴴ *ᵥ v) := by rw [Matrix.star_mulVec]
        _ = (star v ᵥ* W) ⬝ᵥ (A * Wᴴ) *ᵥ v := by
            rw [Matrix.conjTranspose_conjTranspose, Matrix.mulVec_mulVec]
        _ = star v ⬝ᵥ W *ᵥ ((A * Wᴴ) *ᵥ v) := by
            rw [← Matrix.dotProduct_mulVec (star v) W]
        _ = star v ⬝ᵥ (W * A * Wᴴ) *ᵥ v := by rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    by_contra hne
    have hpos := hA.dotProduct_mulVec_pos hne
    have hpos_re : 0 < RCLike.re (star (Wᴴ *ᵥ v) ⬝ᵥ A *ᵥ (Wᴴ *ᵥ v)) :=
      (RCLike.pos_iff.mp hpos).1
    rw [hA_eq, hz1] at hpos_re
    exact lt_irrefl _ hpos_re
  have hQv : Q *ᵥ v = 0 := by
    have hQ_norm : RCLike.re (star v ⬝ᵥ Q *ᵥ v) = 0 := (mul_eq_zero.mp hz2).resolve_left hc.ne'
    have hnorm : star (Q *ᵥ v) ⬝ᵥ (Q *ᵥ v) = star v ⬝ᵥ Q *ᵥ v := by
      calc star (Q *ᵥ v) ⬝ᵥ (Q *ᵥ v)
          = (star v ᵥ* Qᴴ) ⬝ᵥ (Q *ᵥ v) := by rw [Matrix.star_mulVec]
        _ = (star v ᵥ* Q) ⬝ᵥ (Q *ᵥ v) := by rw [hQh]
        _ = star v ⬝ᵥ Q *ᵥ (Q *ᵥ v) := by rw [← Matrix.dotProduct_mulVec (star v) Q]
        _ = star v ⬝ᵥ Q *ᵥ v := by rw [Matrix.mulVec_mulVec, hQQ]
    rw [← hnorm] at hQ_norm
    have hre0 : ∑ i : n, RCLike.re (star ((Q *ᵥ v) i) * (Q *ᵥ v) i) = 0 := by
      simpa [dotProduct, map_sum] using hQ_norm
    have hterm_nn (i : n) : 0 ≤ RCLike.re (star ((Q *ᵥ v) i) * (Q *ᵥ v) i) := by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, RCLike.re_to_complex,
        Complex.ofReal_re]
      exact sq_nonneg _
    ext i
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hterm_nn j).mp hre0 i
      (Finset.mem_univ i)
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, RCLike.re_to_complex,
      Complex.ofReal_re, sq_eq_zero_iff, norm_eq_zero] at hi0
    exact hi0
  have hv1 : v = (W * Wᴴ) *ᵥ v + Q *ᵥ v := by
    rw [← add_mulVec, add_sub_cancel, Matrix.one_mulVec]
  rw [hv1, ← Matrix.mulVec_mulVec, hWv, hQv, Matrix.mulVec_zero, add_zero]

/-- Lifting a pair of positive definite matrices along an isometry `W` (`Wᴴ * W = 1`) with an
equal scalar `c > 0` on the orthogonal complement `1 - W * Wᴴ` preserves Umegaki relative
entropy. -/
theorem relativeEntropy_isometry_block {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {W : Matrix n m ℂ} (hW : Wᴴ * W = 1)
    {A B : Matrix m m ℂ} (hA : A.PosDef) (hB : B.PosDef) {c : ℝ} (hc : 0 < c) :
    Matrix.relativeEntropy (W * A * Wᴴ + c • (1 - W * Wᴴ)) (W * B * Wᴴ + c • (1 - W * Wᴴ)) =
      Matrix.relativeEntropy A B := by
  set Q : Matrix n n ℂ := 1 - W * Wᴴ
  have hpdB := posDef_isometry_block hW hB hc
  rw [Matrix.relativeEntropy_of_posDef hpdB, Matrix.relativeEntropy_of_posDef hB,
    cfc_log_isometry_block hW hA, cfc_log_isometry_block hW hB, add_sub_add_right_eq_sub]
  have hsub : W * cfc Real.log A * Wᴴ - W * cfc Real.log B * Wᴴ =
      W * (cfc Real.log A - cfc Real.log B) * Wᴴ := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [hsub]
  have hQW : Q * W = 0 := by
    dsimp only [Q]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hW, Matrix.mul_one, sub_self]
  have hprod :
      (W * A * Wᴴ + c • Q) * (W * (cfc Real.log A - cfc Real.log B) * Wᴴ) =
        W * (A * (cfc Real.log A - cfc Real.log B)) * Wᴴ := by
    rw [Matrix.add_mul, smul_mul_assoc]
    have h1 :
        (W * A * Wᴴ) * (W * (cfc Real.log A - cfc Real.log B) * Wᴴ) =
          W * (A * (cfc Real.log A - cfc Real.log B)) * Wᴴ := by
      calc (W * A * Wᴴ) * (W * (cfc Real.log A - cfc Real.log B) * Wᴴ)
          = W * A * (Wᴴ * W) * (cfc Real.log A - cfc Real.log B) * Wᴴ := by
              simp only [Matrix.mul_assoc]
        _ = W * (A * (cfc Real.log A - cfc Real.log B)) * Wᴴ := by
            rw [hW, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have h2 : Q * (W * (cfc Real.log A - cfc Real.log B) * Wᴴ) = 0 := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hQW, Matrix.zero_mul, Matrix.zero_mul]
    rw [h1, h2, smul_zero, add_zero]
  rw [hprod, Matrix.trace_conj_of_conjTranspose_mul_self hW]

private lemma support_reconstruct_of_ker_le {m : Type*} [Fintype m] [DecidableEq m]
    {ρ σ : Matrix m m ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    Matrix.supportIsometry hσ * (Matrix.supportIsometry hσ)ᴴ * ρ = ρ ∧
      Matrix.supportIsometry hσ * ((Matrix.supportIsometry hσ)ᴴ * ρ * Matrix.supportIsometry hσ) *
        (Matrix.supportIsometry hσ)ᴴ = ρ := by
  let W := Matrix.supportIsometry hσ
  have hW : Wᴴ * W = 1 := Matrix.conjTranspose_mul_supportIsometry hσ
  have hWQ : Wᴴ * (1 - W * Wᴴ) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hW, Matrix.one_mul, sub_self]
  have hsub : ∀ v : m → ℂ, ρ *ᵥ (((1 : Matrix m m ℂ) - W * Wᴴ) *ᵥ v) = 0 := fun v => by
    refine hker ?_
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    have hσW : σ * (1 - W * Wᴴ) = 0 := by
      conv_lhs => lhs; rw [← Matrix.supportIsometry_conj_supportState hσ]
      change (W * Matrix.supportState hσ * Wᴴ) * (1 - W * Wᴴ) = 0
      rw [Matrix.mul_assoc (W * Matrix.supportState hσ) Wᴴ _, hWQ, Matrix.mul_zero]
    rw [Matrix.mulVec_mulVec, hσW, Matrix.zero_mulVec]
  have h0 : ρ * ((1 : Matrix m m ℂ) - W * Wᴴ) = 0 := by
    ext i j
    have hij := congrFun (hsub (Pi.single j 1)) i
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Pi.single_apply] using hij
  have h2 : ρ * (W * Wᴴ) = ρ := by
    have := congrArg (ρ - ·) h0
    simpa [Matrix.mul_sub, Matrix.mul_one, sub_sub_cancel] using this
  have h1 : (W * Wᴴ) * ρ = ρ := by
    have := congrArg conjTranspose h2
    simpa [conjTranspose_mul, hρ.isHermitian.eq] using this
  refine ⟨h1, ?_⟩
  calc W * (Wᴴ * ρ * W) * Wᴴ
      = (W * Wᴴ) * (ρ * (W * Wᴴ)) := by simp only [Matrix.mul_assoc]
    _ = ρ := by rw [h2, h1]

/-- Adding a positive multiple of the identity to the second argument does not increase relative
entropy for positive semidefinite matrices. -/
theorem relativeEntropy_add_smul_one_le {m : Type*} [Fintype m] [DecidableEq m]
    {ρ σ : Matrix m m ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) {ε : ℝ} (hε : 0 < ε) :
    Matrix.relativeEntropy ρ (σ + ε • 1) ≤ Matrix.relativeEntropy ρ σ := by
  by_cases hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin
  swap
  · rw [Matrix.relativeEntropy_of_not_ker_le hker]
    exact le_top
  have hpd : (σ + ε • (1 : Matrix m m ℂ)).PosDef := by
    simpa only [add_comm] using (Matrix.PosDef.one.smul hε).add_posSemidef hσ
  rw [hρ.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub hker,
    Matrix.relativeEntropy_of_posDef hpd,
    hρ.isHermitian.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log,
    mul_sub, Matrix.trace_sub, map_sub, neg_neg, sub_eq_add_neg, add_comm,
    EReal.coe_le_coe_iff, sub_eq_add_neg]
  have hle_neg : -RCLike.re (ρ * cfc Real.log (σ + ε • 1)).trace ≤
      -RCLike.re (ρ * cfc Real.log σ).trace := by
    refine neg_le_neg ?_
    let W := Matrix.supportIsometry hσ
    have hW : Wᴴ * W = 1 := Matrix.conjTranspose_mul_supportIsometry hσ
    let σ₀ := Matrix.supportState hσ
    have hσ₀ : σ₀.PosDef := Matrix.posDef_supportState hσ
    have hσ_base : W * σ₀ * Wᴴ = σ := Matrix.supportIsometry_conj_supportState hσ
    have hσ_eq : W * (σ₀ + ε • 1) * Wᴴ + ε • (1 - W * Wᴴ) = σ + ε • 1 := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        hσ_base, add_assoc, ← smul_add, add_sub_cancel]
    have hρ_eq : W * (Wᴴ * ρ * W) * Wᴴ = ρ := (support_reconstruct_of_ker_le hρ hσ hker).2
    have htr1 :
        (ρ * cfc Real.log (σ + ε • 1)).trace =
          ((Wᴴ * ρ * W) * cfc Real.log (σ₀ + ε • 1)).trace := by
      conv_lhs => rw [← hρ_eq, ← hσ_eq]
      rw [mul_cfc_log_isometry_block hW (hσ₀.add_posSemidef (Matrix.PosDef.one.smul hε).posSemidef)
        ε (Wᴴ * ρ * W), Matrix.trace_conj_of_conjTranspose_mul_self hW]
    have htr2 :
        (ρ * cfc Real.log σ).trace = ((Wᴴ * ρ * W) * cfc Real.log σ₀).trace := by
      have hlogσ : cfc Real.log σ = W * cfc Real.log σ₀ * Wᴴ := by
        conv_lhs => rw [← hσ_base]
        exact Matrix.cfc_conj_of_conjTranspose_mul_self hW Real.log_zero σ₀
      conv_lhs => rw [← hρ_eq, hlogσ]
      have hprod :
          (W * (Wᴴ * ρ * W) * Wᴴ) * (W * cfc Real.log σ₀ * Wᴴ) =
            W * ((Wᴴ * ρ * W) * cfc Real.log σ₀) * Wᴴ := by
        calc (W * (Wᴴ * ρ * W) * Wᴴ) * (W * cfc Real.log σ₀ * Wᴴ)
            = W * (Wᴴ * ρ * W) * (Wᴴ * W) * cfc Real.log σ₀ * Wᴴ := by
                simp only [Matrix.mul_assoc]
          _ = W * ((Wᴴ * ρ * W) * cfc Real.log σ₀) * Wᴴ := by
              rw [hW, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      rw [hprod, Matrix.trace_conj_of_conjTranspose_mul_self hW]
    rw [htr1, htr2]
    have hle : σ₀ ≤ σ₀ + ε • 1 :=
      Matrix.le_iff.mpr (by
        simpa [add_sub_cancel_left] using (Matrix.PosDef.one.smul hε).posSemidef)
    have hlog : cfc Real.log σ₀ ≤ cfc Real.log (σ₀ + ε • 1) :=
      Matrix.cfc_log_le_cfc_log_of_le hσ₀ hle
    have hdiff : (cfc Real.log (σ₀ + ε • 1) - cfc Real.log σ₀).PosSemidef :=
      Matrix.le_iff.mp hlog
    have hnonneg := (hρ.conjTranspose_mul_mul_same W).re_trace_mul_nonneg hdiff
    rw [mul_sub, Matrix.trace_sub, map_sub] at hnonneg
    linarith
  linarith

/-- Continuity of `δ ↦ D(ρ ‖ σ + δ • 1)` as `δ → 0⁺` under the support condition. -/
theorem tendsto_relativeEntropy_add_smul_one_right {m : Type*} [Fintype m] [DecidableEq m]
    {ρ σ : Matrix m m ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    Tendsto (fun δ : ℝ => Matrix.relativeEntropy ρ (σ + δ • 1)) (𝓝[>] 0)
      (𝓝 (Matrix.relativeEntropy ρ σ)) := by
  let W := Matrix.supportIsometry hσ
  have hW : Wᴴ * W = 1 := Matrix.conjTranspose_mul_supportIsometry hσ
  let σ₀ := Matrix.supportState hσ
  have hσ₀ : σ₀.PosDef := Matrix.posDef_supportState hσ
  have hρ_eq : W * (Wᴴ * ρ * W) * Wᴴ = ρ := (support_reconstruct_of_ker_le hρ hσ hker).2
  have hσ_base : W * σ₀ * Wᴴ = σ := Matrix.supportIsometry_conj_supportState hσ
  have htr_base :
      (ρ * cfc Real.log σ).trace = ((Wᴴ * ρ * W) * cfc Real.log σ₀).trace := by
    have hlogσ : cfc Real.log σ = W * cfc Real.log σ₀ * Wᴴ := by
      conv_lhs => rw [← hσ_base]
      exact Matrix.cfc_conj_of_conjTranspose_mul_self hW Real.log_zero σ₀
    conv_lhs => rw [← hρ_eq, hlogσ]
    have hprod :
        (W * (Wᴴ * ρ * W) * Wᴴ) * (W * cfc Real.log σ₀ * Wᴴ) =
          W * ((Wᴴ * ρ * W) * cfc Real.log σ₀) * Wᴴ := by
      calc (W * (Wᴴ * ρ * W) * Wᴴ) * (W * cfc Real.log σ₀ * Wᴴ)
          = W * (Wᴴ * ρ * W) * (Wᴴ * W) * cfc Real.log σ₀ * Wᴴ := by
              simp only [Matrix.mul_assoc]
        _ = W * ((Wᴴ * ρ * W) * cfc Real.log σ₀) * Wᴴ := by
            rw [hW, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hprod, Matrix.trace_conj_of_conjTranspose_mul_self hW]
  have hev :
      (fun δ : ℝ => Matrix.relativeEntropy ρ (σ + δ • 1)) =ᶠ[𝓝[>] 0]
        fun δ : ℝ =>
          ((-ρ.vonNeumannEntropy -
            RCLike.re ((Wᴴ * ρ * W) * cfc Real.log (σ₀ + δ • 1)).trace : ℝ) : EReal) := by
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    have hpd : (σ + δ • (1 : Matrix m m ℂ)).PosDef := by
      simpa only [add_comm] using (Matrix.PosDef.one.smul hδ).add_posSemidef hσ
    have hpd₀ : (σ₀ + δ • 1).PosDef := by
      simpa only [add_comm] using (Matrix.PosDef.one.smul hδ).add_posSemidef hσ₀.posSemidef
    have hσ_eq : W * (σ₀ + δ • (1 : Matrix (Matrix.SupportIdx hσ) (Matrix.SupportIdx hσ) ℂ)) * Wᴴ +
        δ • (1 - W * Wᴴ) = σ + δ • 1 := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        hσ_base, add_assoc, ← smul_add, add_sub_cancel]
    have hkerδ :
        LinearMap.ker (σ + δ • (1 : Matrix m m ℂ)).mulVecLin ≤ LinearMap.ker ρ.mulVecLin := by
      rw [LinearMap.ker_eq_bot.mpr hpd.mulVec_injective]
      exact bot_le
    rw [hρ.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub hkerδ]
    congr 2
    conv_lhs => rw [← hρ_eq, ← hσ_eq]
    rw [mul_cfc_log_isometry_block hW hpd₀ δ (Wᴴ * ρ * W),
      Matrix.trace_conj_of_conjTranspose_mul_self hW]
  refine Tendsto.congr' hev.symm ?_
  rw [hρ.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub hker, htr_base]
  have hcurve :
      Tendsto
        (fun δ : ℝ => σ₀ + δ • (1 : Matrix (Matrix.SupportIdx hσ) (Matrix.SupportIdx hσ) ℂ))
        (𝓝[>] 0) (𝓝 σ₀) := by
    have hc0 : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have hsmul :
        Tendsto
          (fun δ : ℝ => δ • (1 : Matrix (Matrix.SupportIdx hσ) (Matrix.SupportIdx hσ) ℂ))
          (𝓝[>] 0) (𝓝 0) := by
      simpa using hc0.smul
        (tendsto_const_nhds (x := (1 : Matrix (Matrix.SupportIdx hσ) (Matrix.SupportIdx hσ) ℂ)))
    simpa using (tendsto_const_nhds (x := σ₀)).add hsmul
  have hwithin :
      Tendsto
        (fun δ : ℝ => σ₀ + δ • (1 : Matrix (Matrix.SupportIdx hσ) (Matrix.SupportIdx hσ) ℂ))
        (𝓝[>] 0) (𝓝[{P | P.PosDef}] σ₀) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hcurve
      (eventually_nhdsWithin_of_forall fun δ (hδ : 0 < δ) =>
        show (σ₀ + δ • (1 : Matrix (Matrix.SupportIdx hσ) (Matrix.SupportIdx hσ) ℂ)).PosDef from
          by simpa only [add_comm] using (Matrix.PosDef.one.smul hδ).add_posSemidef hσ₀.posSemidef)
  have hlog_tendsto :
      Tendsto
        (fun δ : ℝ =>
          cfc Real.log (σ₀ + δ • (1 : Matrix (Matrix.SupportIdx hσ) (Matrix.SupportIdx hσ) ℂ)))
        (𝓝[>] 0) (𝓝 (cfc Real.log σ₀)) :=
    ((Matrix.contDiffOn_cfc_log (k := ⊤)).continuousOn σ₀ hσ₀).tendsto.comp hwithin
  have htr_cont :
      Continuous fun X : Matrix (Matrix.SupportIdx hσ) (Matrix.SupportIdx hσ) ℂ => X.trace :=
    continuous_finsetSum _ fun i _ => continuous_id.matrix_elem i i
  have hre_cont :
      Continuous fun X : Matrix (Matrix.SupportIdx hσ) (Matrix.SupportIdx hσ) ℂ =>
        ((-ρ.vonNeumannEntropy - RCLike.re ((Wᴴ * ρ * W) * X).trace : ℝ) : EReal) :=
    continuous_coe_real_ereal.comp
      (continuous_const.sub (RCLike.continuous_re.comp
        (htr_cont.comp (continuous_const.mul continuous_id))))
  exact hre_cont.continuousAt.tendsto.comp hlog_tendsto

/-- Continuity of `η ↦ D(ρ + η • 1 ‖ σ)` as `η → 0⁺` for positive definite `σ`. -/
theorem tendsto_relativeEntropy_add_smul_one_left {m : Type*} [Fintype m] [DecidableEq m]
    {ρ σ : Matrix m m ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosDef) :
    Tendsto (fun η : ℝ => Matrix.relativeEntropy (ρ + η • 1) σ) (𝓝[>] 0)
      (𝓝 (Matrix.relativeEntropy ρ σ)) := by
  have hev :
      (fun η : ℝ => Matrix.relativeEntropy (ρ + η • 1) σ) =ᶠ[𝓝[>] 0]
        fun η : ℝ =>
          ((-(ρ + η • 1).vonNeumannEntropy -
            RCLike.re ((ρ + η • 1) * cfc Real.log σ).trace : ℝ) : EReal) := by
    filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
    have hpd : (ρ + η • (1 : Matrix m m ℂ)).PosDef := by
      simpa only [add_comm] using (Matrix.PosDef.one.smul hη).add_posSemidef hρ
    exact hpd.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub (by
      rw [LinearMap.ker_eq_bot.mpr hσ.mulVec_injective]; exact bot_le)
  refine Tendsto.congr' hev.symm ?_
  rw [hρ.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub (by
    rw [LinearMap.ker_eq_bot.mpr hσ.mulVec_injective]; exact bot_le)]
  have hcurve : Tendsto (fun η : ℝ => ρ + η • (1 : Matrix m m ℂ)) (𝓝[>] 0) (𝓝 ρ) := by
    have hc0 : Tendsto (fun η : ℝ => η) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have hsmul : Tendsto (fun η : ℝ => η • (1 : Matrix m m ℂ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using hc0.smul (tendsto_const_nhds (x := (1 : Matrix m m ℂ)))
    simpa using (tendsto_const_nhds (x := ρ)).add hsmul
  have hwithin :
      Tendsto (fun η : ℝ => ρ + η • (1 : Matrix m m ℂ)) (𝓝[>] 0)
        (𝓝[{A | A.IsHermitian}] ρ) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hcurve
      (Eventually.of_forall fun η => by
        refine hρ.isHermitian.add ?_
        rw [Matrix.IsHermitian, conjTranspose_smul, star_trivial, conjTranspose_one])
  have hS_tendsto :
      Tendsto (fun η : ℝ => (ρ + η • (1 : Matrix m m ℂ)).vonNeumannEntropy) (𝓝[>] 0)
        (𝓝 ρ.vonNeumannEntropy) :=
    (continuousOn_vonNeumannEntropy ρ hρ.isHermitian).tendsto.comp hwithin
  have htr_cont : Continuous fun M : Matrix m m ℂ => M.trace :=
    continuous_finsetSum _ fun i _ => continuous_id.matrix_elem i i
  have hmul_tendsto :
      Tendsto (fun η : ℝ => (ρ + η • (1 : Matrix m m ℂ)) * cfc Real.log σ) (𝓝[>] 0)
        (𝓝 (ρ * cfc Real.log σ)) :=
    hcurve.mul tendsto_const_nhds
  have htr_tendsto :
      Tendsto (fun η : ℝ => RCLike.re ((ρ + η • (1 : Matrix m m ℂ)) * cfc Real.log σ).trace)
        (𝓝[>] 0) (𝓝 (RCLike.re (ρ * cfc Real.log σ).trace)) :=
    (RCLike.continuous_re.comp htr_cont).continuousAt.tendsto.comp hmul_tendsto
  exact continuous_coe_real_ereal.continuousAt.tendsto.comp (hS_tendsto.neg.sub htr_tendsto)

/-- Continuity of `η ↦ D(A + c η • 1 ‖ B + c η • 1)` as `c η → 0` for positive definite
`A, B`. -/
theorem tendsto_relativeEntropy_posDef_pairs {m : Type*} [Fintype m] [DecidableEq m]
    {A B : Matrix m m ℂ} (hA : A.PosDef) (hB : B.PosDef)
    {c : ℝ → ℝ} (hc : Tendsto c (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun η : ℝ => Matrix.relativeEntropy (A + c η • 1) (B + c η • 1)) (𝓝[>] 0)
      (𝓝 (Matrix.relativeEntropy A B)) := by
  have hA_lim : Tendsto (fun η : ℝ => A + c η • (1 : Matrix m m ℂ)) (𝓝[>] 0) (𝓝 A) := by
    have hsmul : Tendsto (fun η : ℝ => c η • (1 : Matrix m m ℂ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using hc.smul (tendsto_const_nhds (x := (1 : Matrix m m ℂ)))
    simpa using (tendsto_const_nhds (x := A)).add hsmul
  have hB_lim : Tendsto (fun η : ℝ => B + c η • (1 : Matrix m m ℂ)) (𝓝[>] 0) (𝓝 B) := by
    have hsmul : Tendsto (fun η : ℝ => c η • (1 : Matrix m m ℂ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using hc.smul (tendsto_const_nhds (x := (1 : Matrix m m ℂ)))
    simpa using (tendsto_const_nhds (x := B)).add hsmul
  have hev_pd : ∀ᶠ η : ℝ in 𝓝[>] 0, (A + c η • (1 : Matrix m m ℂ)).PosDef ∧
      (B + c η • (1 : Matrix m m ℂ)).PosDef := by
    have hOpen : IsOpen
        {M : Matrix m m ℂ | ∀ x : m → ℂ, x ≠ 0 → 0 < RCLike.re (star x ⬝ᵥ M *ᵥ x)} :=
      TauCeti.isOpen_setOfPred_re_dotProduct_pos
    have hA_mem : ∀ᶠ η : ℝ in 𝓝[>] 0,
        ∀ x : m → ℂ, x ≠ 0 →
          0 < RCLike.re (star x ⬝ᵥ (A + c η • (1 : Matrix m m ℂ)) *ᵥ x) :=
      hA_lim.eventually
        (hOpen.mem_nhds fun x hx => (RCLike.pos_iff.mp (hA.dotProduct_mulVec_pos hx)).1)
    have hB_mem : ∀ᶠ η : ℝ in 𝓝[>] 0,
        ∀ x : m → ℂ, x ≠ 0 →
          0 < RCLike.re (star x ⬝ᵥ (B + c η • (1 : Matrix m m ℂ)) *ᵥ x) :=
      hB_lim.eventually
        (hOpen.mem_nhds fun x hx => (RCLike.pos_iff.mp (hB.dotProduct_mulVec_pos hx)).1)
    filter_upwards [hA_mem, hB_mem] with η h1 h2
    have h1_herm : (A + c η • (1 : Matrix m m ℂ)).IsHermitian :=
      hA.isHermitian.add
        (by rw [Matrix.IsHermitian, conjTranspose_smul, star_trivial, conjTranspose_one])
    have h2_herm : (B + c η • (1 : Matrix m m ℂ)).IsHermitian :=
      hB.isHermitian.add
        (by rw [Matrix.IsHermitian, conjTranspose_smul, star_trivial, conjTranspose_one])
    exact ⟨Matrix.PosDef.of_dotProduct_mulVec_pos h1_herm fun x hx =>
        RCLike.pos_iff.mpr ⟨h1 x hx, h1_herm.im_star_dotProduct_mulVec_self x⟩,
      Matrix.PosDef.of_dotProduct_mulVec_pos h2_herm fun x hx =>
        RCLike.pos_iff.mpr ⟨h2 x hx, h2_herm.im_star_dotProduct_mulVec_self x⟩⟩
  have hev_eq :
      (fun η : ℝ => Matrix.relativeEntropy (A + c η • 1) (B + c η • 1)) =ᶠ[𝓝[>] 0]
        fun η : ℝ =>
          ((RCLike.re ((A + c η • 1) * (cfc Real.log (A + c η • 1) -
            cfc Real.log (B + c η • 1))).trace : ℝ) : EReal) := by
    filter_upwards [hev_pd] with η ⟨_, hBη⟩
    exact Matrix.relativeEntropy_of_posDef hBη
  refine Tendsto.congr' hev_eq.symm ?_
  rw [Matrix.relativeEntropy_of_posDef hB]
  have hwithinA :
      Tendsto (fun η : ℝ => A + c η • (1 : Matrix m m ℂ)) (𝓝[>] 0) (𝓝[{P | P.PosDef}] A) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hA_lim (hev_pd.mono fun _ h => h.1)
  have hwithinB :
      Tendsto (fun η : ℝ => B + c η • (1 : Matrix m m ℂ)) (𝓝[>] 0) (𝓝[{P | P.PosDef}] B) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hB_lim (hev_pd.mono fun _ h => h.2)
  have hlogA :
      Tendsto (fun η : ℝ => cfc Real.log (A + c η • (1 : Matrix m m ℂ))) (𝓝[>] 0)
        (𝓝 (cfc Real.log A)) :=
    ((Matrix.contDiffOn_cfc_log (k := ⊤)).continuousOn A hA).tendsto.comp hwithinA
  have hlogB :
      Tendsto (fun η : ℝ => cfc Real.log (B + c η • (1 : Matrix m m ℂ))) (𝓝[>] 0)
        (𝓝 (cfc Real.log B)) :=
    ((Matrix.contDiffOn_cfc_log (k := ⊤)).continuousOn B hB).tendsto.comp hwithinB
  have hprod :
      Tendsto (fun η : ℝ =>
          (A + c η • (1 : Matrix m m ℂ)) *
            (cfc Real.log (A + c η • (1 : Matrix m m ℂ)) -
              cfc Real.log (B + c η • (1 : Matrix m m ℂ)))) (𝓝[>] 0)
        (𝓝 (A * (cfc Real.log A - cfc Real.log B))) :=
    hA_lim.mul (hlogA.sub hlogB)
  have htr_cont : Continuous fun M : Matrix m m ℂ => M.trace :=
    continuous_finsetSum _ fun i _ => continuous_id.matrix_elem i i
  have htr : Continuous fun M : Matrix m m ℂ => ((RCLike.re M.trace : ℝ) : EReal) :=
    continuous_coe_real_ereal.comp (RCLike.continuous_re.comp htr_cont)
  exact htr.continuousAt.tendsto.comp hprod

end RelativeEntropyBasic

end Papers.arxiv_1906_10798

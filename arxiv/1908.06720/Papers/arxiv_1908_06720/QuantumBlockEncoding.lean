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

public import Papers.arxiv_1908_06720.JordanAlgebra
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Data.Matrix.Block
public import CslibFrontier.Foundations.Quantum.Measurement
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup

import TauCeti.Analysis.Matrix.FunctionalCalculus
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Block Encodings and QRAM Data Structures (Section 2.4, Definition & Theorem 1)

Formalization of unitary block encodings (`main.tex:341-346`), symmetrization of rectangular
matrices, operator-norm necessity and constructive unitary dilation via the continuous functional
calculus (`TauCeti.Analysis.Matrix.FunctionalCalculus`), the QRAM binary sum-tree data structure
(`kerenidis2016quantum`), and Theorem 1 (`qbe`, `main.tex:348-354`):

1. State-preparation unitaries `|i⟩|0⟩ ↦ |i⟩|v_i⟩` via explicit Householder reflections on
   `Matrix.unitaryGroup` paired with `QRAMTree` storage (`O(log n)` update depth).
2. Constructive `(min (‖A‖_F, s₁(A)), 2 log n)` unitary block encoding of symmetric matrices `A`
   (equivalently a `(ζ(A), 2 log n)` block encoding of `A / ‖A‖₂` where
   `ζ(A) = ‖A‖₂⁻¹ min(‖A‖_F, s₁(A))`), together with the Schur-test bound `‖A‖₂ ≤ s₁(A)`,
   Frobenius bound `‖A‖₂ ≤ ‖A‖_F`, dimension bound `ζ(A) ≤ √n` (`main.tex:115, 414`), and QRAM
   single-pass build / `O(log n)` entry-update invariants.

## Main definitions

* `IsBlockEncoding`, `symmetrize`, `IsRectBlockEncoding`: Section 2.4 Definition
  (`main.tex:341-346`).
* `QRAMTree`, `QRAMTree.ofVec`, `QRAMTree.update`, `QRAMMatrixTree`: QRAM binary sum trees.
* `frobNormMat`, `s1Norm`, `blockEncodingScale`, `zetaParam`: matrix parameters in Theorem 1.

## Main results

* `IsBlockEncoding.opNorm_le`: any `(ζ, ℓ)` block encoding of `A` forces `‖A‖₂ ≤ ζ`.
* `exists_blockEncoding_of_opNorm_le`: constructive unitary dilation for symmetric `A` with
  `‖A‖₂ ≤ ζ` and `2 n ≤ 2 ^ ℓ`.
* `matOpNorm_le_frobNormMat`, `matOpNorm_le_s1Norm`, `zetaParam_le_sqrt`.
* `theorem1_qram_state_prep`, `theorem1_qram_block_encoding`: Theorem 1 (`qbe`, `main.tex:348-354`).
* `witness_theorem1_nonvacuous`: unconditional non-degenerate witness for Theorem 1.
-/

public section

namespace Papers.arxiv_1908_06720

open scoped RealInnerProductSpace Matrix
open Cslib.Quantum

/-! ### Complex Embedding and Real-to-Complex Unitary Helpers -/

/-- Embed a real Euclidean vector into `EuclideanSpace ℂ (Fin n)` with identical norm. -/
@[expose] def realToComplexVec {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ (v.ofLp i : ℂ))

theorem realToComplexVec_ofLp {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (realToComplexVec v).ofLp i = (v.ofLp i : ℂ) := rfl

theorem realToComplexVec_sub {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    realToComplexVec (u - v) = realToComplexVec u - realToComplexVec v := by
  ext i; simp [realToComplexVec]

theorem norm_realToComplexVec {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ‖realToComplexVec v‖ = ‖v‖ := by
  have hsq : ‖realToComplexVec v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [realToComplexVec]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- A real orthogonal matrix (`W * Wᵀ = 1`) maps to a complex unitary matrix under `Complex.ofReal`.
-/
theorem map_ofReal_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℝ} (hW : W * Wᵀ = 1) :
    W.map Complex.ofReal ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  have hstar : star (W.map Complex.ofReal) = Wᵀ.map Complex.ofReal := by
    ext a b; simp
  rw [hstar, Matrix.mul_apply, Matrix.one_apply]
  have hij := congrArg (fun M : Matrix ι ι ℝ ↦ M i j) hW
  rw [Matrix.mul_apply, Matrix.one_apply] at hij
  have hsum : ∑ k : ι, (W.map Complex.ofReal) i k * (Wᵀ.map Complex.ofReal) k j =
      ((∑ k : ι, W i k * Wᵀ k j : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hsum, hij]
  split_ifs <;> simp

/-- Conjugating a real orthogonal matrix by an equivalence preserves orthogonality. -/
private theorem reindex_mul_transpose_eq_one {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) {W : Matrix ι ι ℝ} (hW : W * Wᵀ = 1) :
    Matrix.reindex e e W * (Matrix.reindex e e W)ᵀ = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.one_apply]
  have hsum : ∑ k : κ, W (e.symm i) (e.symm k) * W (e.symm j) (e.symm k) =
      (W * Wᵀ) (e.symm i) (e.symm j) := by
    rw [Matrix.mul_apply]
    refine Equiv.sum_comp e.symm (fun a ↦ W (e.symm i) a * Wᵀ a (e.symm j))
  rw [hsum, hW, Matrix.one_apply]
  simp [e.symm.injective.eq_iff]

/-! ### Block Encoding Definition (`main.tex:341-346`) -/

/-- Definition (`main.tex:341-346`): an `ℓ`-qubit unitary matrix `U ∈ ℂ^{2^ℓ × 2^ℓ}` is a `(ζ, ℓ)`
block encoding of a symmetric matrix `A ∈ ℝ^{n × n}` if `ζ > 0`, `n ≤ 2 ^ ℓ`, and the top-left
`n × n` principal block of `U` equals `A / ζ`. -/
@[expose] def IsBlockEncoding {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (ζ : ℝ) (ℓ : ℕ)
    (U : Matrix.unitaryGroup (Fin (2 ^ ℓ)) ℂ) : Prop :=
  A.IsSymm ∧ 0 < ζ ∧ ∃ h : n ≤ 2 ^ ℓ, ∀ (i j : Fin n),
    (U : Matrix (Fin (2 ^ ℓ)) (Fin (2 ^ ℓ)) ℂ) (Fin.castLE h i) (Fin.castLE h j) =
      ((A i j / ζ : ℝ) : ℂ)

/-- Symmetrized `(n + m) × (n + m)` block matrix `sym(B) = [[0, B], [Bᵀ, 0]]` (`main.tex:345`). -/
@[expose] def symmetrize {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin (n + m)) (Fin (n + m)) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 0 B Bᵀ 0)

theorem symmetrize_isSymm {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ) :
    (symmetrize B).IsSymm := by
  unfold Matrix.IsSymm symmetrize
  have htr : (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 0 B Bᵀ 0))ᵀ =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 0 B Bᵀ 0)ᵀ := by
    ext i j; rfl
  simp only [htr, Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_transpose]

/-- Block encoding of an arbitrary rectangular matrix `B ∈ ℝ^{n × m}`: a block encoding of its
symmetrization `sym(B)` (`main.tex:345`). -/
@[expose] def IsRectBlockEncoding {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ) (ζ : ℝ) (ℓ : ℕ)
    (U : Matrix.unitaryGroup (Fin (2 ^ ℓ)) ℂ) : Prop :=
  IsBlockEncoding (symmetrize B) ζ ℓ U

/-- Necessity of `‖A‖₂ ≤ ζ` for any `(ζ, ℓ)` block encoding of `A`. -/
theorem IsBlockEncoding.opNorm_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {ζ : ℝ} {ℓ : ℕ}
    {U : Matrix.unitaryGroup (Fin (2 ^ ℓ)) ℂ} (hU : IsBlockEncoding A ζ ℓ U) :
    matOpNorm A ≤ ζ := by
  rcases hU with ⟨_, hζ, hn, hblk⟩
  apply matOpNorm_le_of_forall (le_of_lt hζ)
  intro x
  let xPad : EuclideanSpace ℂ (Fin (2 ^ ℓ)) :=
    WithLp.toLp 2 fun k ↦ if hk : k.val < n then (x.ofLp ⟨k.val, hk⟩ : ℂ) else 0
  have hxPad_norm : ‖xPad‖ = ‖x‖ := by
    have hsq : ‖xPad‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have hfilt : ∑ k : Fin (2 ^ ℓ), ‖xPad.ofLp k‖ ^ 2 =
          ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ ℓ) ↦ k.val < n), ‖xPad.ofLp k‖ ^ 2 := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ ?_
        have hnot : ¬ k.val < n := by simpa [Finset.mem_filter] using hk
        simp [xPad, hnot]
      rw [hfilt]
      symm
      refine Finset.sum_nbij (Fin.castLE hn) ?_ ?_ ?_ ?_
      · intro i _; simp [Finset.mem_filter, Fin.castLE]
      · intro a _ b _ h; exact Fin.castLE_injective hn h
      · intro k hk
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact ⟨⟨k.val, hk⟩, Finset.mem_univ _, by ext; rfl⟩
      · intro i _
        simp [xPad]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hUx_norm : ‖Matrix.toEuclideanCLM (n := Fin (2 ^ ℓ)) (𝕜 := ℂ) U.1 xPad‖ = ‖x‖ := by
    rw [(Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM U.1).mp U.2 xPad, hxPad_norm]
  have htop : ∀ i : Fin n,
      (Matrix.toEuclideanCLM (n := Fin (2 ^ ℓ)) (𝕜 := ℂ) U.1 xPad).ofLp (Fin.castLE hn i) =
        (((Matrix.toEuclideanLin A x).ofLp i / ζ : ℝ) : ℂ) := by
    intro i
    change (U.1.mulVec xPad.ofLp) (Fin.castLE hn i) = _
    rw [Matrix.mulVec, dotProduct]
    have hfilt : ∑ k : Fin (2 ^ ℓ), U.1 (Fin.castLE hn i) k * xPad.ofLp k =
        ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ ℓ) ↦ k.val < n),
          U.1 (Fin.castLE hn i) k * xPad.ofLp k := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ ?_
      have hnot : ¬ k.val < n := by simpa [Finset.mem_filter] using hk
      simp [xPad, hnot]
    rw [hfilt]
    have hbij : ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ ℓ) ↦ k.val < n),
          U.1 (Fin.castLE hn i) k * xPad.ofLp k =
        ∑ j : Fin n, (((A i j / ζ : ℝ) : ℂ) * (x.ofLp j : ℂ)) := by
      symm
      refine Finset.sum_nbij (Fin.castLE hn) ?_ ?_ ?_ ?_
      · intro j _; simp [Finset.mem_filter, Fin.castLE]
      · intro a _ b _ h; exact Fin.castLE_injective hn h
      · intro k hk
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact ⟨⟨k.val, hk⟩, Finset.mem_univ _, by ext; rfl⟩
      · intro j _
        rw [hblk i j]
        simp [xPad]
    rw [hbij]
    change _ = (((A.mulVec x.ofLp) i / ζ : ℝ) : ℂ)
    rw [Matrix.mulVec, dotProduct, Finset.sum_div]
    push_cast
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hle_sq : (‖Matrix.toEuclideanLin A x‖ / ζ) ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [← hUx_norm, EuclideanSpace.norm_sq_eq, div_pow, EuclideanSpace.norm_sq_eq,
      Finset.sum_div]
    calc ∑ i : Fin n, ‖(Matrix.toEuclideanLin A x).ofLp i‖ ^ 2 / ζ ^ 2
        = ∑ i : Fin n,
            ‖(Matrix.toEuclideanCLM (n := Fin (2 ^ ℓ)) (𝕜 := ℂ) U.1 xPad).ofLp
              (Fin.castLE hn i)‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [htop i, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_div, abs_of_pos hζ, div_pow]
      _ = ∑ k ∈ Finset.univ.image (Fin.castLE hn),
            ‖(Matrix.toEuclideanCLM (n := Fin (2 ^ ℓ)) (𝕜 := ℂ) U.1 xPad).ofLp k‖ ^ 2 := by
          rw [Finset.sum_image fun a _ b _ h ↦ Fin.castLE_injective hn h]
      _ ≤ ∑ k : Fin (2 ^ ℓ),
            ‖(Matrix.toEuclideanCLM (n := Fin (2 ^ ℓ)) (𝕜 := ℂ) U.1 xPad).ofLp k‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
  have hle : ‖Matrix.toEuclideanLin A x‖ / ζ ≤ ‖x‖ := by
    have habs := sq_le_sq.mp hle_sq
    rwa [abs_of_nonneg (div_nonneg (norm_nonneg _) (le_of_lt hζ)),
      abs_of_nonneg (norm_nonneg _)] at habs
  change ‖Matrix.toEuclideanLin A x‖ ≤ ζ * ‖x‖
  rwa [div_le_iff₀ hζ, mul_comm] at hle

/-- Constructive unitary dilation: every symmetric matrix `A ∈ ℝ^{n × n}` with `‖A‖₂ ≤ ζ`
(`ζ > 0`) admits an explicit `(ζ, ℓ)` unitary block encoding whenever `2 n ≤ 2 ^ ℓ`, obtained
by padding the `2 n × 2 n` real orthogonal matrix `[[M, √(I - M²)], [√(I - M²), -M]]`
(`M = ζ⁻¹ A`) with the identity on the remaining `2 ^ ℓ - 2 n` basis states. -/
theorem exists_blockEncoding_of_opNorm_le {n ℓ : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {ζ : ℝ}
    (hSymm : A.IsSymm) (hζ : 0 < ζ) (hNorm : matOpNorm A ≤ ζ) (hDim : 2 * n ≤ 2 ^ ℓ) :
    ∃ U : Matrix.unitaryGroup (Fin (2 ^ ℓ)) ℂ, IsBlockEncoding A ζ ℓ U := by
  let M : Matrix (Fin n) (Fin n) ℝ := ζ⁻¹ • A
  have hM_symm : M.IsSymm := by
    unfold Matrix.IsSymm M; rw [Matrix.transpose_smul, hSymm]
  have hM_herm : M.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hM_symm
  have hM_norm : matOpNorm M ≤ 1 := by
    apply matOpNorm_le_of_forall zero_le_one
    intro x
    change ‖Matrix.toEuclideanLin (ζ⁻¹ • A) x‖ ≤ 1 * ‖x‖
    rw [one_mul, map_smul, LinearMap.smul_apply, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hζ)]
    have hAx : ‖Matrix.toEuclideanLin A x‖ ≤ matOpNorm A * ‖x‖ := norm_toEuclideanLin_le A x
    calc ζ⁻¹ * ‖Matrix.toEuclideanLin A x‖
        ≤ ζ⁻¹ * (matOpNorm A * ‖x‖) := mul_le_mul_of_nonneg_left hAx (inv_nonneg.mpr (le_of_lt hζ))
      _ ≤ ζ⁻¹ * (ζ * ‖x‖) := by gcongr
      _ = ‖x‖ := by field_simp
  have hM_eig : ∀ i : Fin n,
      Matrix.toEuclideanLin M (hM_herm.eigenvectorBasis i) =
        hM_herm.eigenvalues i • hM_herm.eigenvectorBasis i := fun i ↦ by
    ext j
    rw [toEuclideanLin_ofLp]
    exact congrArg (fun f : Fin n → ℝ ↦ f j) (hM_herm.mulVec_eigenvectorBasis i)
  have heig_le : ∀ i : Fin n, |hM_herm.eigenvalues i| ≤ 1 := by
    intro i
    let v : EuclideanSpace ℝ (Fin n) := hM_herm.eigenvectorBasis i
    have hv_norm : ‖v‖ = 1 := hM_herm.eigenvectorBasis.orthonormal.1 i
    have hv_eig : Matrix.toEuclideanLin M v = hM_herm.eigenvalues i • v := hM_eig i
    have hle : ‖Matrix.toEuclideanLin M v‖ ≤ 1 * ‖v‖ := by
      calc ‖Matrix.toEuclideanLin M v‖
          ≤ matOpNorm M * ‖v‖ := norm_toEuclideanLin_le M v
        _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hM_norm (norm_nonneg v)
    rw [hv_eig, norm_smul, Real.norm_eq_abs, hv_norm, mul_one, one_mul] at hle
    exact hle
  let C : Matrix (Fin n) (Fin n) ℝ := cfc (fun t : ℝ ↦ Real.sqrt (1 - t ^ 2)) M
  have hC_symm : C.IsSymm := by
    unfold Matrix.IsSymm C
    rw [← Matrix.cfc_transpose, hM_symm]
  have hMC_comm : M * C = C * M := by
    dsimp only [C]
    rw [hM_herm.mul_cfc, hM_herm.cfc_mul]
    congr 1; funext t; ring
  have hM2_C2 : M * M + C * C = 1 := by
    apply Matrix.toEuclideanLin.injective
    apply hM_herm.eigenvectorBasis.toBasis.ext
    intro i
    let v : EuclideanSpace ℝ (Fin n) := hM_herm.eigenvectorBasis i
    let lam : ℝ := hM_herm.eigenvalues i
    have hlam : lam ^ 2 ≤ 1 := by
      have habs := heig_le i
      nlinarith [abs_le.mp habs]
    have hvM : Matrix.toEuclideanLin M v = lam • v := hM_eig i
    have hvC : Matrix.toEuclideanLin C v = Real.sqrt (1 - lam ^ 2) • v :=
      hM_herm.toEuclideanLin_cfc_apply_of_apply_eq_smul
        (fun t : ℝ ↦ Real.sqrt (1 - t ^ 2)) hvM
    change Matrix.toEuclideanLin (M * M + C * C) v = Matrix.toEuclideanLin 1 v
    rw [map_add, LinearMap.add_apply, toEuclideanLin_mul, toEuclideanLin_mul,
      hvM, hvC, LinearMap.map_smul, LinearMap.map_smul, hvM, hvC, smul_smul, smul_smul,
      ← add_smul, Real.mul_self_sqrt (by linarith), toEuclideanLin_one]
    have h1 : lam * lam + (1 - lam ^ 2) = 1 := by ring
    rw [h1, one_smul]
  let W2 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.fromBlocks M C C (-M)
  have hW2_orth : W2 * W2ᵀ = 1 := by
    dsimp only [W2]
    rw [Matrix.fromBlocks_transpose, hM_symm, hC_symm, Matrix.transpose_neg, hM_symm,
      Matrix.fromBlocks_multiply]
    have h12 : M * C + C * (-M) = 0 := by rw [Matrix.mul_neg, hMC_comm, add_neg_cancel]
    have h21 : C * M + (-M) * C = 0 := by rw [Matrix.neg_mul, hMC_comm, add_neg_cancel]
    have h22 : C * C + (-M) * (-M) = 1 := by
      rw [neg_mul_neg, add_comm, hM2_C2]
    rw [hM2_C2, h12, h21, h22, Matrix.fromBlocks_one]
  let rem : ℕ := 2 ^ ℓ - 2 * n
  let Wpad : Matrix ((Fin n ⊕ Fin n) ⊕ Fin rem) ((Fin n ⊕ Fin n) ⊕ Fin rem) ℝ :=
    Matrix.fromBlocks W2 0 0 1
  have hWpad_orth : Wpad * Wpadᵀ = 1 := by
    dsimp only [Wpad]
    simp only [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_one,
      Matrix.fromBlocks_multiply, hW2_orth, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.one_mul, Matrix.fromBlocks_one]
  let eDim : (Fin n ⊕ Fin n) ⊕ Fin rem ≃ Fin (2 ^ ℓ) :=
    ((finSumFinEquiv.trans (Equiv.refl _)).sumCongr (Equiv.refl _)).trans
      (finSumFinEquiv.trans (finCongr (by omega : n + n + rem = 2 ^ ℓ)))
  let W : Matrix (Fin (2 ^ ℓ)) (Fin (2 ^ ℓ)) ℝ := Matrix.reindex eDim eDim Wpad
  have hW_orth : W * Wᵀ = 1 := reindex_mul_transpose_eq_one eDim hWpad_orth
  let U : Matrix.unitaryGroup (Fin (2 ^ ℓ)) ℂ :=
    ⟨W.map Complex.ofReal, map_ofReal_mem_unitaryGroup hW_orth⟩
  refine ⟨U, hSymm, hζ, by omega, fun i j ↦ ?_⟩
  have hcast : ∀ k : Fin n, Fin.castLE (by omega : n ≤ 2 ^ ℓ) k = eDim (Sum.inl (Sum.inl k)) := by
    intro k; ext; simp [eDim, finSumFinEquiv]
  rw [hcast i, hcast j]
  change (W (eDim (Sum.inl (Sum.inl i))) (eDim (Sum.inl (Sum.inl j))) : ℂ) =
    ((A i j / ζ : ℝ) : ℂ)
  simp only [W, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Wpad, W2, Matrix.fromBlocks_apply₁₁, M, Matrix.smul_apply, smul_eq_mul]
  congr 1; ring

/-! ### QRAM Binary Sum-Tree Data Structure (`kerenidis2016quantum`, Theorem 1) -/

/-- Binary sum-tree of depth `k` storing `2 ^ k` real amplitudes in its leaves and partial squared
norms at every internal node (`kerenidis2016quantum`, Theorem 1). -/
inductive QRAMTree : ℕ → Type where
  | leaf (val : ℝ) : QRAMTree 0
  | node {k : ℕ} (weight : ℝ) (left right : QRAMTree k) : QRAMTree (k + 1)

/-- Stored squared-norm weight at the root of a `QRAMTree`. -/
@[expose] def QRAMTree.weight : {k : ℕ} → QRAMTree k → ℝ
  | 0, .leaf v => v ^ 2
  | _ + 1, .node w _ _ => w

/-- Validity invariant of a `QRAMTree`: every internal node stores the exact sum of its children's
weights. -/
@[expose] def QRAMTree.IsValid : {k : ℕ} → QRAMTree k → Prop
  | 0, .leaf _ => True
  | _ + 1, .node w l r => w = l.weight + r.weight ∧ l.IsValid ∧ r.IsValid

/-- Read leaf `idx : Fin (2 ^ k)` from a `QRAMTree k`. -/
@[expose] def QRAMTree.leafVal : {k : ℕ} → QRAMTree k → Fin (2 ^ k) → ℝ
  | 0, .leaf v, _ => v
  | k + 1, .node _ l r, idx =>
    if h : idx.val < 2 ^ k then
      l.leafVal ⟨idx.val, h⟩
    else
      r.leafVal ⟨idx.val - 2 ^ k, by
        have hlt : idx.val < 2 * 2 ^ k := by simpa [pow_succ'] using idx.isLt
        omega⟩

/-- Number of nodes in a `QRAMTree k` (exact storage size `2 * 2 ^ k - 1`). -/
@[expose] def QRAMTree.nodeCount : {k : ℕ} → QRAMTree k → ℕ
  | 0, .leaf _ => 1
  | _ + 1, .node _ l r => 1 + l.nodeCount + r.nodeCount

theorem QRAMTree.nodeCount_eq {k : ℕ} (t : QRAMTree k) : t.nodeCount = 2 * 2 ^ k - 1 := by
  induction t with
  | leaf _ => rfl
  | @node m _ l r ihl ihr =>
    simp only [nodeCount, ihl, ihr, pow_succ']
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    omega

/-- Single-pass construction of a `QRAMTree k` from a vector `v : Fin (2 ^ k) → ℝ`. -/
@[expose] def QRAMTree.ofVec : {k : ℕ} → (Fin (2 ^ k) → ℝ) → QRAMTree k
  | 0, v => .leaf (v 0)
  | k + 1, v =>
    let l := QRAMTree.ofVec (fun i : Fin (2 ^ k) ↦ v ⟨i.val, by
      have := i.isLt; rw [pow_succ']; omega⟩)
    let r := QRAMTree.ofVec (fun i : Fin (2 ^ k) ↦ v ⟨i.val + 2 ^ k, by
      have := i.isLt; rw [pow_succ']; omega⟩)
    .node (l.weight + r.weight) l r

theorem QRAMTree.ofVec_isValid : ∀ {k : ℕ} (v : Fin (2 ^ k) → ℝ), (QRAMTree.ofVec v).IsValid
  | 0, _ => trivial
  | _ + 1, _ => ⟨rfl, QRAMTree.ofVec_isValid _, QRAMTree.ofVec_isValid _⟩

theorem QRAMTree.ofVec_leafVal : ∀ {k : ℕ} (v : Fin (2 ^ k) → ℝ) (i : Fin (2 ^ k)),
    (QRAMTree.ofVec v).leafVal i = v i
  | 0, v, i => by
    have hi : i = 0 := Fin.eq_zero i
    subst hi; rfl
  | k + 1, v, i => by
    simp only [ofVec, leafVal]
    split_ifs with h
    · rw [QRAMTree.ofVec_leafVal]
    · rw [QRAMTree.ofVec_leafVal]
      congr 1; ext; dsimp; omega

theorem QRAMTree.weight_eq_sum_sq {k : ℕ} {t : QRAMTree k} (ht : t.IsValid) :
    t.weight = ∑ i : Fin (2 ^ k), t.leafVal i ^ 2 := by
  induction t with
  | leaf v => simp [weight, leafVal]
  | @node m w l r ihl ihr =>
    rcases ht with ⟨hw, hl, hr⟩
    have hsplit : ∑ i : Fin (2 ^ (m + 1)), (QRAMTree.node w l r).leafVal i ^ 2 =
        (∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ (m + 1)) ↦ i.val < 2 ^ m),
          (QRAMTree.node w l r).leafVal i ^ 2) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ (m + 1)) ↦ ¬ i.val < 2 ^ m),
          (QRAMTree.node w l r).leafVal i ^ 2) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).symm
    rw [hsplit, weight, hw, ihl hl, ihr hr]
    congr 1
    · refine Finset.sum_nbij (fun i : Fin (2 ^ m) ↦ ⟨i.val, by
        have := i.isLt; rw [pow_succ']; omega⟩) ?_ ?_ ?_ ?_
      · intro i _; simp [Finset.mem_filter]
      · intro a _ b _ h; ext; exact congrArg (Fin.val : Fin (2 ^ (m + 1)) → ℕ) h
      · intro i hi
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact ⟨⟨i.val, hi⟩, Finset.mem_univ _, by ext; rfl⟩
      · intro i _; simp [leafVal]
    · refine Finset.sum_nbij (fun i : Fin (2 ^ m) ↦ ⟨i.val + 2 ^ m, by
        have := i.isLt; rw [pow_succ']; omega⟩) ?_ ?_ ?_ ?_
      · intro i _; simp [Finset.mem_filter]
      · intro a _ b _ h
        ext; have := congrArg Fin.val h; dsimp at this; omega
      · intro i hi
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have hlt : i.val < 2 * 2 ^ m := by simpa [pow_succ'] using i.isLt
        exact ⟨⟨i.val - 2 ^ m, by omega⟩, Finset.mem_univ _, by ext; dsimp; omega⟩
      · intro i _
        have hnot : ¬ (i.val + 2 ^ m < 2 ^ m) := by omega
        simp only [leafVal, dite_eq_right_of_eq_false (eq_false hnot)]
        congr 2; ext; dsimp; omega

/-- Update leaf `idx` of a `QRAMTree k` to `val`, recomputing only the `k + 1` root-to-leaf path
weights (`O(log n)` node operations). -/
@[expose] def QRAMTree.update : {k : ℕ} → QRAMTree k → Fin (2 ^ k) → ℝ → QRAMTree k
  | 0, .leaf _, _, val => .leaf val
  | k + 1, .node _ l r, idx, val =>
    if h : idx.val < 2 ^ k then
      let l' := l.update ⟨idx.val, h⟩ val
      .node (l'.weight + r.weight) l' r
    else
      let r' := r.update ⟨idx.val - 2 ^ k, by
        have hlt : idx.val < 2 * 2 ^ k := by simpa [pow_succ'] using idx.isLt
        omega⟩ val
      .node (l.weight + r'.weight) l r'

/-- Exact number of tree nodes visited during a single-leaf update of a depth-`k` QRAM tree. -/
@[expose] def QRAMTree.updateOps : {k : ℕ} → QRAMTree k → Fin (2 ^ k) → ℕ
  | 0, .leaf _, _ => 1
  | k + 1, .node _ l r, idx =>
    if h : idx.val < 2 ^ k then
      1 + l.updateOps ⟨idx.val, h⟩
    else
      1 + r.updateOps ⟨idx.val - 2 ^ k, by
        have hlt : idx.val < 2 * 2 ^ k := by simpa [pow_succ'] using idx.isLt
        omega⟩

theorem QRAMTree.updateOps_eq {k : ℕ} (t : QRAMTree k) (idx : Fin (2 ^ k)) :
    t.updateOps idx = k + 1 := by
  induction t with
  | leaf _ => rfl
  | @node m _ l r ihl ihr =>
    simp only [updateOps]
    split_ifs with h
    · rw [ihl]; ring
    · rw [ihr]; ring

theorem QRAMTree.update_isValid {k : ℕ} {t : QRAMTree k} (ht : t.IsValid)
    (idx : Fin (2 ^ k)) (val : ℝ) : (t.update idx val).IsValid := by
  induction t with
  | leaf _ => trivial
  | @node m _ l r ihl ihr =>
    rcases ht with ⟨_, hl, hr⟩
    simp only [update]
    split_ifs with h
    · exact ⟨rfl, ihl hl _, hr⟩
    · exact ⟨rfl, hl, ihr hr _⟩

theorem QRAMTree.update_leafVal {k : ℕ} (t : QRAMTree k) (idx j : Fin (2 ^ k)) (val : ℝ) :
    (t.update idx val).leafVal j = if j = idx then val else t.leafVal j := by
  induction t with
  | leaf v =>
    have hj : j = idx := by
      ext; have := j.isLt; have := idx.isLt; simp at *
    simp [update, leafVal, hj]
  | @node m _ l r ihl ihr =>
    by_cases hidx : idx.val < 2 ^ m
    · by_cases hj : j.val < 2 ^ m
      · simp only [update, hidx, ↓reduceDIte, leafVal, hj, ihl]
        have heq : (⟨j.val, hj⟩ : Fin (2 ^ m)) = ⟨idx.val, hidx⟩ ↔ j = idx := by
          simp [Fin.ext_iff]
        simp [heq]
      · have hne : j ≠ idx := fun h ↦ hj (h ▸ hidx)
        simp [update, hidx, leafVal, hj, hne]
    · by_cases hj : j.val < 2 ^ m
      · have hne : j ≠ idx := fun h ↦ hidx (h ▸ hj)
        simp [update, hidx, leafVal, hj, hne]
      · simp only [update, hidx, ↓reduceDIte, leafVal, hj, ihr]
        have hjlt : j.val < 2 * 2 ^ m := by simpa [pow_succ'] using j.isLt
        have hilt : idx.val < 2 * 2 ^ m := by simpa [pow_succ'] using idx.isLt
        have heq :
            (⟨j.val - 2 ^ m, by omega⟩ : Fin (2 ^ m)) =
              ⟨idx.val - 2 ^ m, by omega⟩ ↔ j = idx := by
          simp only [Fin.ext_iff]
          omega
        simp [heq]

/-- Two-level QRAM tree storing a `2 ^ k × 2 ^ k` real matrix `A`: one `QRAMTree k` per row `i`,
plus a `QRAMTree k` whose leaves store the row Euclidean norms `‖A_i‖`. -/
structure QRAMMatrixTree (k : ℕ) where
  /-- One binary sum-tree per row `i : Fin (2 ^ k)`. -/
  rows : Fin (2 ^ k) → QRAMTree k
  /-- Top-level tree storing the row norms `√((rows i).weight)`. -/
  rowNorms : QRAMTree k

/-- Validity of a `QRAMMatrixTree k` storing matrix `A`. -/
@[expose] def QRAMMatrixTree.Stores {k : ℕ} (T : QRAMMatrixTree k)
    (A : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℝ) : Prop :=
  (∀ i, (T.rows i).IsValid) ∧
  T.rowNorms.IsValid ∧
  (∀ i j, (T.rows i).leafVal j = A i j) ∧
  (∀ i, T.rowNorms.leafVal i = Real.sqrt (T.rows i).weight)

/-- Construct a `QRAMMatrixTree k` in a single pass over the `2 ^ k × 2 ^ k` matrix `A`. -/
@[expose] noncomputable def QRAMMatrixTree.ofMatrix {k : ℕ}
    (A : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℝ) : QRAMMatrixTree k :=
  let rows := fun i ↦ QRAMTree.ofVec (A i)
  { rows := rows
    rowNorms := QRAMTree.ofVec (fun i ↦ Real.sqrt (rows i).weight) }

theorem QRAMMatrixTree.ofMatrix_stores {k : ℕ} (A : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℝ) :
    (QRAMMatrixTree.ofMatrix A).Stores A :=
  ⟨fun _ ↦ QRAMTree.ofVec_isValid _, QRAMTree.ofVec_isValid _,
    fun _ _ ↦ QRAMTree.ofVec_leafVal _ _, fun _ ↦ QRAMTree.ofVec_leafVal _ _⟩

theorem QRAMMatrixTree.rootWeight_eq_frob_sq {k : ℕ} {T : QRAMMatrixTree k}
    {A : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℝ} (hT : T.Stores A) :
    T.rowNorms.weight = ∑ i : Fin (2 ^ k), ∑ j : Fin (2 ^ k), A i j ^ 2 := by
  rcases hT with ⟨hrows, hnorm, hleaf, hnormleaf⟩
  rw [QRAMTree.weight_eq_sum_sq hnorm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hnormleaf i]
  have hw : (T.rows i).weight = ∑ j : Fin (2 ^ k), A i j ^ 2 := by
    rw [QRAMTree.weight_eq_sum_sq (hrows i)]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [hleaf i j]
  rw [hw, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]

/-- Update entry `(i, j)` of a `QRAMMatrixTree k` to `val` using `2 (k + 1)` tree-node updates. -/
@[expose] noncomputable def QRAMMatrixTree.update {k : ℕ} (T : QRAMMatrixTree k)
    (i j : Fin (2 ^ k)) (val : ℝ) : QRAMMatrixTree k :=
  let row' := (T.rows i).update j val
  { rows := Function.update T.rows i row'
    rowNorms := T.rowNorms.update i (Real.sqrt row'.weight) }

/-- Total node operations for updating a single matrix entry in `QRAMMatrixTree k`. -/
@[expose] def QRAMMatrixTree.updateOps {k : ℕ} (T : QRAMMatrixTree k)
    (i j : Fin (2 ^ k)) : ℕ :=
  (T.rows i).updateOps j + T.rowNorms.updateOps i

theorem QRAMMatrixTree.updateOps_eq {k : ℕ} (T : QRAMMatrixTree k) (i j : Fin (2 ^ k)) :
    T.updateOps i j = 2 * (k + 1) := by
  unfold updateOps
  rw [QRAMTree.updateOps_eq, QRAMTree.updateOps_eq]
  ring

theorem QRAMMatrixTree.update_stores {k : ℕ} {T : QRAMMatrixTree k}
    {A : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℝ} (hT : T.Stores A)
    (i j : Fin (2 ^ k)) (val : ℝ) :
    (T.update i j val).Stores (Matrix.of fun r c ↦ if r = i ∧ c = j then val else A r c) := by
  rcases hT with ⟨hrows, hnorm, hleaf, hnormleaf⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r
    dsimp only [update]
    by_cases hr : r = i
    · subst hr; simp [Function.update, QRAMTree.update_isValid (hrows r)]
    · simp [Function.update, hr, hrows r]
  · exact QRAMTree.update_isValid hnorm _ _
  · intro r c
    dsimp only [update]
    by_cases hr : r = i
    · subst hr
      simp only [Function.update_self, QRAMTree.update_leafVal, Matrix.of_apply, true_and]
      split_ifs with hc
      · rfl
      · exact hleaf r c
    · simp [Function.update, hr, hleaf r c]
  · intro r
    dsimp only [update]
    rw [QRAMTree.update_leafVal]
    by_cases hr : r = i
    · subst hr; simp [Function.update_self]
    · simp [Function.update, hr, hnormleaf r]

/-! ### Householder State Preparation Unitary (Theorem 1, Part 1) -/

/-- Explicit real Householder reflection mapping `e₀ ↦ u` for any unit vector
`u ∈ EuclideanSpace ℝ (Fin N)` (`N > 0`): `I` if `u = e₀`, else `I - 2 w wᵀ` where
`w = (e₀ - u) / ‖e₀ - u‖`. -/
noncomputable def householderPrep {N : ℕ} (hN : 0 < N) (u : EuclideanSpace ℝ (Fin N)) :
    Matrix (Fin N) (Fin N) ℝ :=
  let e0 : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single ⟨0, hN⟩ (1 : ℝ)
  if u = e0 then 1
  else
    let d := e0 - u
    let w := (‖d‖⁻¹ : ℝ) • d
    1 - Matrix.of fun i j ↦ 2 * w.ofLp i * w.ofLp j

private theorem householderPrep_isSymm {N : ℕ} (hN : 0 < N) (u : EuclideanSpace ℝ (Fin N)) :
    (householderPrep hN u).IsSymm := by
  unfold householderPrep Matrix.IsSymm
  dsimp only
  split_ifs
  · exact Matrix.transpose_one
  · ext i j
    simp [Matrix.transpose_apply, Matrix.one_apply, eq_comm]
    ring

private theorem householderPrep_mul_self {N : ℕ} (hN : 0 < N) (u : EuclideanSpace ℝ (Fin N)) :
    householderPrep hN u * householderPrep hN u = 1 := by
  unfold householderPrep
  dsimp only
  split_ifs with h
  · exact Matrix.one_mul 1
  · let e0 : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single ⟨0, hN⟩ (1 : ℝ)
    let d : EuclideanSpace ℝ (Fin N) := e0 - u
    have hd_ne : d ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    have hd_norm : ‖d‖ ≠ 0 := norm_ne_zero_iff.mpr hd_ne
    let w : EuclideanSpace ℝ (Fin N) := ‖d‖⁻¹ • d
    have hw_sq : ∑ k : Fin N, w.ofLp k ^ 2 = 1 := by
      have hw_norm : ‖w‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hd_ne)),
          inv_mul_cancel₀ hd_norm]
      have hsq := EuclideanSpace.norm_sq_eq w
      rw [hw_norm, one_pow] at hsq
      simpa only [Real.norm_eq_abs, sq_abs] using hsq.symm
    let R : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ 2 * w.ofLp i * w.ofLp j
    have hR2 : R * R = (2 : ℝ) • R := by
      ext i j
      simp only [Matrix.mul_apply, R, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      calc ∑ k : Fin N, (2 * w.ofLp i * w.ofLp k) * (2 * w.ofLp k * w.ofLp j)
          = (4 * w.ofLp i * w.ofLp j) * ∑ k : Fin N, w.ofLp k ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ = 2 * (2 * w.ofLp i * w.ofLp j) := by rw [hw_sq]; ring
    change (1 - R) * (1 - R) = 1
    rw [sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.mul_one, hR2]
    ext i j
    simp [R]; ring

private theorem householderPrep_apply_e0 {N : ℕ} (hN : 0 < N) {u : EuclideanSpace ℝ (Fin N)}
    (hu : ‖u‖ = 1) :
    Matrix.toEuclideanLin (householderPrep hN u) (EuclideanSpace.single ⟨0, hN⟩ (1 : ℝ)) = u := by
  let e0 : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single ⟨0, hN⟩ (1 : ℝ)
  unfold householderPrep
  dsimp only
  split_ifs with h
  · rw [toEuclideanLin_one, h]
  · let d : EuclideanSpace ℝ (Fin N) := e0 - u
    have hd_ne : d ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    have hd_norm_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
    have he0_norm : ‖e0‖ = 1 := by simp [e0]
    have hd_sq : ‖d‖ ^ 2 = 2 * (1 - u.ofLp ⟨0, hN⟩) := by
      have hsub := norm_sub_sq_real e0 u
      have hinner : ⟪e0, u⟫ = u.ofLp ⟨0, hN⟩ := by
        simp [e0, EuclideanSpace.inner_single_left]
      rw [he0_norm, hu, hinner] at hsub
      dsimp only [d]; linarith
    ext i
    change ((1 - Matrix.of fun a b ↦
      2 * (‖d‖⁻¹ • d).ofLp a * (‖d‖⁻¹ • d).ofLp b).mulVec e0.ofLp) i = u.ofLp i
    rw [Matrix.mulVec, dotProduct]
    have hsum : ∑ j : Fin N,
        (1 - Matrix.of fun a b ↦
          2 * (‖d‖⁻¹ • d).ofLp a * (‖d‖⁻¹ • d).ofLp b) i j * e0.ofLp j =
        (1 - Matrix.of fun a b ↦
          2 * (‖d‖⁻¹ • d).ofLp a * (‖d‖⁻¹ • d).ofLp b) i ⟨0, hN⟩ := by
      rw [Finset.sum_eq_single ⟨0, hN⟩]
      · simp [e0]
      · intro j _ hj; simp [e0, hj]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hsum]
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply, WithLp.ofLp_smul,
      Pi.smul_apply, smul_eq_mul, d, WithLp.ofLp_sub, Pi.sub_apply]
    have he0_0 : e0.ofLp ⟨0, hN⟩ = 1 := by simp [e0]
    have he0_i : e0.ofLp i = if i = ⟨0, hN⟩ then 1 else 0 := by simp [e0]
    rw [he0_0, he0_i]
    have hdenom : ‖e0 - u‖ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hd_norm_pos)
    have hratio : 2 * (‖e0 - u‖⁻¹ * (1 - u.ofLp ⟨0, hN⟩)) * ‖e0 - u‖⁻¹ = 1 := by
      have hmul : 2 * (‖e0 - u‖⁻¹ * (1 - u.ofLp ⟨0, hN⟩)) * ‖e0 - u‖⁻¹ =
          (2 * (1 - u.ofLp ⟨0, hN⟩)) / ‖e0 - u‖ ^ 2 := by ring
      rw [hmul, ← hd_sq, div_self hdenom]
    split_ifs with hi
    · subst hi
      calc 1 - 2 * (‖e0 - u‖⁻¹ * (1 - u.ofLp ⟨0, hN⟩)) * (‖e0 - u‖⁻¹ * (1 - u.ofLp ⟨0, hN⟩))
          = 1 - (2 * (‖e0 - u‖⁻¹ * (1 - u.ofLp ⟨0, hN⟩)) * ‖e0 - u‖⁻¹) *
              (1 - u.ofLp ⟨0, hN⟩) := by ring
        _ = 1 - 1 * (1 - u.ofLp ⟨0, hN⟩) := by rw [hratio]
        _ = u.ofLp ⟨0, hN⟩ := by ring
    · calc 0 - 2 * (‖e0 - u‖⁻¹ * (0 - u.ofLp i)) * (‖e0 - u‖⁻¹ * (1 - u.ofLp ⟨0, hN⟩))
          = (2 * (‖e0 - u‖⁻¹ * (1 - u.ofLp ⟨0, hN⟩)) * ‖e0 - u‖⁻¹) * u.ofLp i := by ring
        _ = 1 * u.ofLp i := by rw [hratio]
        _ = u.ofLp i := one_mul _

/-- Controlled state-preparation unitary `|i⟩|0⟩ ↦ |i⟩|v_i⟩` on `Fin m × Fin (2 ^ k)` built as a
block-diagonal collection of Householder reflections (Theorem 1, Part 1). -/
noncomputable def statePrepUnitary {m k : ℕ}
    (v : Fin m → EuclideanSpace ℝ (Fin (2 ^ k))) :
    Matrix.unitaryGroup (Fin m × Fin (2 ^ k)) ℂ :=
  let hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  let W : Matrix (Fin m × Fin (2 ^ k)) (Fin m × Fin (2 ^ k)) ℝ :=
    Matrix.of fun p q ↦ if p.1 = q.1 then householderPrep hpos (v p.1) p.2 q.2 else 0
  have hW_orth : W * Wᵀ = 1 := by
    ext p q
    simp only [Matrix.mul_apply, Matrix.transpose_apply, W, Matrix.of_apply, Matrix.one_apply]
    by_cases hpq : p.1 = q.1
    · rw [← hpq]
      have hsum : ∑ r : Fin m × Fin (2 ^ k),
            (if p.1 = r.1 then householderPrep hpos (v p.1) p.2 r.2 else 0) *
            (if p.1 = r.1 then householderPrep hpos (v p.1) q.2 r.2 else 0) =
          ∑ b : Fin (2 ^ k),
            householderPrep hpos (v p.1) p.2 b * householderPrep hpos (v p.1) q.2 b := by
        rw [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single p.1]
        · simp
        · intro r _ hr; simp [Ne.symm hr]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hsum]
      have hhh := congrArg (fun M : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℝ ↦ M p.2 q.2)
        (householderPrep_mul_self hpos (v p.1))
      have hsym := householderPrep_isSymm hpos (v p.1)
      have hmul : ∑ b : Fin (2 ^ k),
            householderPrep hpos (v p.1) p.2 b * householderPrep hpos (v p.1) q.2 b =
          (householderPrep hpos (v p.1) * householderPrep hpos (v p.1)) p.2 q.2 := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        have htr : householderPrep hpos (v p.1) q.2 b = householderPrep hpos (v p.1) b q.2 :=
          congrArg (fun M : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℝ ↦ M q.2 b) hsym.symm
        rw [htr]
      rw [hmul, hhh, Matrix.one_apply]
      have hpeq : p = q ↔ p.2 = q.2 := by
        constructor
        · intro h; exact congrArg Prod.snd h
        · intro h; exact Prod.ext hpq h
      simp [hpeq]
    · have hne : p ≠ q := fun h ↦ hpq (congrArg Prod.fst h)
      simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      by_cases h1 : p.1 = r.1
      · have h2 : q.1 ≠ r.1 := fun h ↦ hpq (h1.trans h.symm)
        simp [h2]
      · simp [h1]
  ⟨W.map Complex.ofReal, map_ofReal_mem_unitaryGroup hW_orth⟩

/-- **Theorem 1, Part 1** (`qbe`, `main.tex:348-351`): given `m` unit vectors `v_i ∈ ℝ^{2^k}`,
there exist valid QRAM sum trees storing each `v_i` (with root weight `1`, single-pass size
`2 · 2^k - 1`, and `k + 1 = O(log n)` update depth) and an explicit unitary
`U ∈ Matrix.unitaryGroup (Fin m × Fin (2 ^ k)) ℂ` implementing `|i⟩|0⟩ ↦ |i⟩|v_i⟩`. -/
theorem theorem1_qram_state_prep {m k : ℕ}
    (v : Fin m → EuclideanSpace ℝ (Fin (2 ^ k))) (hv : ∀ i, ‖v i‖ = 1) :
    ∃ (trees : Fin m → QRAMTree k) (U : Matrix.unitaryGroup (Fin m × Fin (2 ^ k)) ℂ),
      (∀ i, (trees i).IsValid ∧ (trees i).weight = 1 ∧
        (∀ j, (trees i).leafVal j = (v i).ofLp j) ∧
        (trees i).nodeCount = 2 * 2 ^ k - 1 ∧
        (∀ j, (trees i).updateOps j = k + 1)) ∧
      (∀ i : Fin m,
        Matrix.toEuclideanCLM (n := Fin m × Fin (2 ^ k)) (𝕜 := ℂ) U.1
          (ket (i, (⟨0, Nat.two_pow_pos k⟩ : Fin (2 ^ k)))) =
        ∑ j : Fin (2 ^ k), ((v i).ofLp j : ℂ) • ket (i, j)) := by
  let hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  refine ⟨fun i ↦ QRAMTree.ofVec (v i).ofLp, statePrepUnitary v, ?_, ?_⟩
  · intro i
    have hval := QRAMTree.ofVec_isValid (v i).ofLp
    have hw : (QRAMTree.ofVec (v i).ofLp).weight = 1 := by
      rw [QRAMTree.weight_eq_sum_sq hval]
      have hsq : ∑ j : Fin (2 ^ k), (QRAMTree.ofVec (v i).ofLp).leafVal j ^ 2 = ‖v i‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun j _ ↦ by
          rw [QRAMTree.ofVec_leafVal, Real.norm_eq_abs, sq_abs]
      rw [hsq, hv i, one_pow]
    exact ⟨hval, hw, QRAMTree.ofVec_leafVal _, QRAMTree.nodeCount_eq _, QRAMTree.updateOps_eq _⟩
  · intro i
    ext ⟨r, c⟩
    change ((statePrepUnitary v).1.mulVec (ket (i, (⟨0, hpos⟩ : Fin (2 ^ k)))).ofLp) (r, c) =
      (∑ j : Fin (2 ^ k), ((v i).ofLp j : ℂ) • ket (i, j)).ofLp (r, c)
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (i, (⟨0, hpos⟩ : Fin (2 ^ k)))]
    · simp only [ket_apply, ↓reduceIte, mul_one]
      have hrhs : (∑ j : Fin (2 ^ k), ((v i).ofLp j : ℂ) • ket (i, j)).ofLp (r, c) =
          if r = i then ((v i).ofLp c : ℂ) else 0 := by
        rw [WithLp.ofLp_sum, Finset.sum_apply]
        by_cases hri : r = i
        · subst hri
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Finset.sum_eq_single c]
          · simp [ket_apply]
          · intro j _ hj; simp [ket_apply, Ne.symm hj]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hri)]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          simp [ket_apply, hri]
      rw [hrhs]
      change ((if r = i then householderPrep hpos (v r) c ⟨0, hpos⟩ else 0 : ℝ) : ℂ) = _
      by_cases hri : r = i
      · subst hri
        simp only [↓reduceIte]
        congr 1
        have happ := congrArg (fun z : EuclideanSpace ℝ (Fin (2 ^ k)) ↦ z.ofLp c)
          (householderPrep_apply_e0 hpos (hv r))
        rw [← happ]
        change _ = ((householderPrep hpos (v r)).mulVec
          (EuclideanSpace.single ⟨0, hpos⟩ (1 : ℝ)).ofLp) c
        rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ⟨0, hpos⟩]
        · simp
        · intro j _ hj
          have h0 : (EuclideanSpace.single (⟨0, hpos⟩ : Fin (2 ^ k)) (1 : ℝ)).ofLp j = 0 := by
            simp only [Fin.mk_zero', PiLp.single_apply, ite_eq_right_iff, one_ne_zero, imp_false]
            exact hj
          rw [h0, mul_zero]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · simp [hri]
    · intro p _ hp; rw [ket_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hp), mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-! ### Matrix Norms `‖A‖_F`, `s₁(A)`, `ζ(A)` and Theorem 1, Part 2 (`qbe`) -/

/-- Matrix Frobenius norm `‖A‖_F = √(∑_{i,j} A_{ij}²)`. -/
@[expose] noncomputable def frobNormMat {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin n, ∑ j : Fin m, A i j ^ 2)

/-- Maximum row `ℓ₁` norm `s₁(A) = max_i ∑_j |A_{ij}|` (`main.tex:352`). -/
@[expose] noncomputable def s1Norm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  if h : 0 < n then
    Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun i : Fin n ↦ ∑ j : Fin n, |A i j|)
  else 0

/-- Unnormalized block-encoding scale `min(‖A‖_F, s₁(A))`. -/
@[expose] noncomputable def blockEncodingScale {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  min (frobNormMat A) (s1Norm A)

/-- Normalized block-encoding parameter `ζ(A) = ‖A‖₂⁻¹ min(‖A‖_F, s₁(A))` (`main.tex:352`). -/
@[expose] noncomputable def zetaParam {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (matOpNorm A)⁻¹ * blockEncodingScale A

theorem frobNormMat_nonneg {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) : 0 ≤ frobNormMat A :=
  Real.sqrt_nonneg _

theorem s1Norm_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ s1Norm A := by
  unfold s1Norm
  split_ifs with h
  · exact le_trans (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (Finset.le_sup' (fun i : Fin n ↦ ∑ j : Fin n, |A i j|) (Finset.mem_univ ⟨0, h⟩))
  · exact le_rfl

theorem row_l1_le_s1Norm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    ∑ j : Fin n, |A i j| ≤ s1Norm A := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  unfold s1Norm
  rw [dite_eq_left_of_eq_true (eq_true hn)]
  exact Finset.le_sup' (fun r : Fin n ↦ ∑ j : Fin n, |A r j|) (Finset.mem_univ i)

/-- Operator norm is bounded by Frobenius norm: `‖A‖₂ ≤ ‖A‖_F`. -/
theorem matOpNorm_le_frobNormMat {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    matOpNorm A ≤ frobNormMat A := by
  apply matOpNorm_le_of_forall (frobNormMat_nonneg A)
  intro x
  have hsum_nn : 0 ≤ ∑ i : Fin n, ∑ j : Fin m, A i j ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsq : ‖Matrix.toEuclideanLin A x‖ ^ 2 ≤ frobNormMat A ^ 2 * ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, frobNormMat, Real.sq_sqrt hsum_nn,
      EuclideanSpace.norm_sq_eq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    change |∑ j : Fin m, A i j * x.ofLp j| ^ 2 ≤
      (∑ j : Fin m, A i j ^ 2) * ∑ j : Fin m, |x.ofLp j| ^ 2
    rw [sq_abs]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
      (fun j ↦ A i j) (fun j ↦ x.ofLp j)
    simpa only [sq_abs] using hcs
  have hsq' : ‖Matrix.toEuclideanLin A x‖ ^ 2 ≤ (frobNormMat A * ‖x‖) ^ 2 := by
    rw [mul_pow]; exact hsq
  have habs := sq_le_sq.mp hsq'
  rwa [abs_of_nonneg (norm_nonneg _),
    abs_of_nonneg (mul_nonneg (frobNormMat_nonneg A) (norm_nonneg x))] at habs

/-- Schur test for symmetric matrices: `‖A‖₂ ≤ s₁(A)` (`main.tex:352`). -/
theorem matOpNorm_le_s1Norm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hSymm : A.IsSymm) :
    matOpNorm A ≤ s1Norm A := by
  apply matOpNorm_le_of_forall (s1Norm_nonneg A)
  intro x
  have hsq : ‖Matrix.toEuclideanLin A x‖ ^ 2 ≤ s1Norm A ^ 2 * ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hrow : ∀ i : Fin n,
        ‖(Matrix.toEuclideanLin A x).ofLp i‖ ^ 2 ≤
          s1Norm A * ∑ j : Fin n, |A i j| * x.ofLp j ^ 2 := by
      intro i
      change |∑ j : Fin n, A i j * x.ofLp j| ^ 2 ≤ _
      have htri : |∑ j : Fin n, A i j * x.ofLp j| ≤ ∑ j : Fin n, |A i j| * |x.ofLp j| := by
        calc |∑ j : Fin n, A i j * x.ofLp j|
            ≤ ∑ j : Fin n, |A i j * x.ofLp j| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j : Fin n, |A i j| * |x.ofLp j| :=
              Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
      have hsq1 : |∑ j : Fin n, A i j * x.ofLp j| ^ 2 ≤
          (∑ j : Fin n, |A i j| * |x.ofLp j|) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) htri 2
      have hcs : (∑ j : Fin n, |A i j| * |x.ofLp j|) ^ 2 ≤
          (∑ j : Fin n, |A i j|) * (∑ j : Fin n, |A i j| * x.ofLp j ^ 2) := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
          (fun j ↦ Real.sqrt |A i j|) (fun j ↦ Real.sqrt |A i j| * |x.ofLp j|)
        have hL : ∑ j : Fin n, Real.sqrt |A i j| * (Real.sqrt |A i j| * |x.ofLp j|) =
            ∑ j : Fin n, |A i j| * |x.ofLp j| := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
        have hR1 : ∑ j : Fin n, Real.sqrt |A i j| ^ 2 = ∑ j : Fin n, |A i j| :=
          Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (abs_nonneg _)
        have hR2 : ∑ j : Fin n, (Real.sqrt |A i j| * |x.ofLp j|) ^ 2 =
            ∑ j : Fin n, |A i j| * x.ofLp j ^ 2 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs]
        rwa [hL, hR1, hR2] at h
      calc |∑ j : Fin n, A i j * x.ofLp j| ^ 2
          ≤ (∑ j : Fin n, |A i j|) * (∑ j : Fin n, |A i j| * x.ofLp j ^ 2) := hsq1.trans hcs
        _ ≤ s1Norm A * ∑ j : Fin n, |A i j| * x.ofLp j ^ 2 :=
            mul_le_mul_of_nonneg_right (row_l1_le_s1Norm A i)
              (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _))
    calc ∑ i : Fin n, ‖(Matrix.toEuclideanLin A x).ofLp i‖ ^ 2
        ≤ ∑ i : Fin n, (s1Norm A * ∑ j : Fin n, |A i j| * x.ofLp j ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hrow i
      _ = s1Norm A * ∑ i : Fin n, ∑ j : Fin n, |A i j| * x.ofLp j ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ = s1Norm A * ∑ j : Fin n, (∑ i : Fin n, |A j i|) * x.ofLp j ^ 2 := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hsym_ij : A i j = A j i :=
            (congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j) hSymm).symm
          rw [hsym_ij]
      _ ≤ s1Norm A * ∑ j : Fin n, s1Norm A * x.ofLp j ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (s1Norm_nonneg A)
          exact mul_le_mul_of_nonneg_right (row_l1_le_s1Norm A j) (sq_nonneg _)
      _ = s1Norm A ^ 2 * ∑ j : Fin n, ‖x.ofLp j‖ ^ 2 := by
          rw [← Finset.mul_sum, ← mul_assoc, sq]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  have hsq' : ‖Matrix.toEuclideanLin A x‖ ^ 2 ≤ (s1Norm A * ‖x‖) ^ 2 := by
    rw [mul_pow]; exact hsq
  have habs := sq_le_sq.mp hsq'
  rwa [abs_of_nonneg (norm_nonneg _),
    abs_of_nonneg (mul_nonneg (s1Norm_nonneg A) (norm_nonneg x))] at habs

/-- `‖A‖₂ ≤ min(‖A‖_F, s₁(A))` for every symmetric matrix `A`. -/
theorem matOpNorm_le_blockEncodingScale {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hSymm : A.IsSymm) :
    matOpNorm A ≤ blockEncodingScale A :=
  le_min (matOpNorm_le_frobNormMat A) (matOpNorm_le_s1Norm hSymm)

/-- Frobenius-to-operator bound: `‖A‖_F ≤ √n ‖A‖₂`. -/
theorem frobNormMat_le_sqrt_mul_matOpNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    frobNormMat A ≤ Real.sqrt (n : ℝ) * matOpNorm A := by
  have hsum_nn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, A i j ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsq : frobNormMat A ^ 2 ≤ (Real.sqrt (n : ℝ) * matOpNorm A) ^ 2 := by
    rw [frobNormMat, Real.sq_sqrt hsum_nn, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n),
      Finset.sum_comm]
    have hcol : ∀ j : Fin n, ∑ i : Fin n, A i j ^ 2 ≤ matOpNorm A ^ 2 := by
      intro j
      let ej : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j (1 : ℝ)
      have hej_norm : ‖ej‖ = 1 := by simp [ej]
      have hAej : ‖Matrix.toEuclideanLin A ej‖ ≤ matOpNorm A := by
        simpa [hej_norm] using norm_toEuclideanLin_le A ej
      have hcol_eq : ∑ i : Fin n, A i j ^ 2 = ‖Matrix.toEuclideanLin A ej‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hcoord : (Matrix.toEuclideanLin A ej).ofLp i = A i j := by
          change (A.mulVec ej.ofLp) i = A i j
          rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
          · simp [ej]
          · intro r _ hr; simp [ej, hr]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [hcoord, Real.norm_eq_abs, sq_abs]
      rw [hcol_eq]
      exact pow_le_pow_left₀ (norm_nonneg _) hAej 2
    calc ∑ j : Fin n, ∑ i : Fin n, A i j ^ 2
        ≤ ∑ _j : Fin n, matOpNorm A ^ 2 := Finset.sum_le_sum fun j _ ↦ hcol j
      _ = (n : ℝ) * matOpNorm A ^ 2 := by simp
  have habs := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (frobNormMat_nonneg A),
    abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (matOpNorm_nonneg A))] at habs

/-- Dimension bound `ζ(A) ≤ √n` (`main.tex:115, 414`). -/
theorem zetaParam_le_sqrt {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    zetaParam A ≤ Real.sqrt (n : ℝ) := by
  unfold zetaParam blockEncodingScale
  rcases eq_or_lt_of_le (matOpNorm_nonneg A) with h0 | hpos
  · have hA0 : matOpNorm A = 0 := h0.symm
    rw [hA0, inv_zero, zero_mul]
    exact Real.sqrt_nonneg _
  · calc (matOpNorm A)⁻¹ * min (frobNormMat A) (s1Norm A)
        ≤ (matOpNorm A)⁻¹ * frobNormMat A :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (inv_nonneg.mpr (le_of_lt hpos))
      _ ≤ (matOpNorm A)⁻¹ * (Real.sqrt (n : ℝ) * matOpNorm A) :=
          mul_le_mul_of_nonneg_left (frobNormMat_le_sqrt_mul_matOpNorm A)
            (inv_nonneg.mpr (le_of_lt hpos))
      _ = Real.sqrt (n : ℝ) := by field_simp [ne_of_gt hpos]

/-- **Theorem 1, Part 2** (`qbe`, `main.tex:348-353`): for any nonzero symmetric matrix
`A ∈ ℝ^{2^k × 2^k}` with `k ≥ 1`, there exist:
1. A valid `QRAMMatrixTree k` storing `A`, constructed in a single pass with root weight `‖A‖_F²`
   and updated in `2 (k + 1) = O(log n)` tree operations per entry.
2. An explicit `2k`-qubit unitary `U ∈ Matrix.unitaryGroup (Fin (2 ^ (2 * k))) ℂ` that is
   simultaneously a `(min(‖A‖_F, s₁(A)), 2 k)` block encoding of `A` and a `(ζ(A), 2 k)` block
   encoding of the spectrally normalized matrix `‖A‖₂⁻¹ A`, with `1 ≤ ζ(A) ≤ √(2^k)`. -/
theorem theorem1_qram_block_encoding {k : ℕ} (hk : 1 ≤ k)
    {A : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℝ} (hSymm : A.IsSymm) (hA : A ≠ 0) :
    ∃ (T : QRAMMatrixTree k) (U : Matrix.unitaryGroup (Fin (2 ^ (2 * k))) ℂ),
      T.Stores A ∧
      T.rowNorms.weight = frobNormMat A ^ 2 ∧
      (∀ i j val, (T.update i j val).Stores
        (Matrix.of fun r c ↦ if r = i ∧ c = j then val else A r c) ∧
        T.updateOps i j = 2 * (k + 1)) ∧
      IsBlockEncoding A (blockEncodingScale A) (2 * k) U ∧
      IsBlockEncoding ((matOpNorm A)⁻¹ • A) (zetaParam A) (2 * k) U ∧
      1 ≤ zetaParam A ∧ zetaParam A ≤ Real.sqrt ((2 ^ k : ℕ) : ℝ) := by
  have hOp_pos : 0 < matOpNorm A := by
    refine lt_of_le_of_ne (matOpNorm_nonneg A) (Ne.symm fun h0 ↦ hA ?_)
    apply Matrix.toEuclideanLin.injective
    ext x i
    have hx : ‖Matrix.toEuclideanLin A x‖ ≤ 0 := by
      simpa [h0] using norm_toEuclideanLin_le A x
    have hx0 : Matrix.toEuclideanLin A x = 0 := norm_le_zero_iff.mp hx
    rw [map_zero]
    exact congrArg (fun v : EuclideanSpace ℝ (Fin (2 ^ k)) ↦ v.ofLp i) hx0
  have hScale_ge : matOpNorm A ≤ blockEncodingScale A := matOpNorm_le_blockEncodingScale hSymm
  have hScale_pos : 0 < blockEncodingScale A := lt_of_lt_of_le hOp_pos hScale_ge
  have hDim : 2 * 2 ^ k ≤ 2 ^ (2 * k) := by
    calc 2 * 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ']
      _ ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rcases exists_blockEncoding_of_opNorm_le hSymm hScale_pos hScale_ge hDim with ⟨U, hU⟩
  refine ⟨QRAMMatrixTree.ofMatrix A, U, QRAMMatrixTree.ofMatrix_stores A, ?_, ?_, hU, ?_, ?_,
    zetaParam_le_sqrt A⟩
  · have hsum_nn : 0 ≤ ∑ i : Fin (2 ^ k), ∑ j : Fin (2 ^ k), A i j ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [QRAMMatrixTree.rootWeight_eq_frob_sq (QRAMMatrixTree.ofMatrix_stores A), frobNormMat,
      Real.sq_sqrt hsum_nn]
  · intro i j val
    exact ⟨QRAMMatrixTree.update_stores (QRAMMatrixTree.ofMatrix_stores A) i j val,
      QRAMMatrixTree.updateOps_eq _ i j⟩
  · rcases hU with ⟨_, _, hle, hblk⟩
    refine ⟨?_, mul_pos (inv_pos.mpr hOp_pos) hScale_pos, hle, fun i j ↦ ?_⟩
    · unfold Matrix.IsSymm; rw [Matrix.transpose_smul, hSymm]
    · rw [hblk i j]
      congr 1
      simp only [Matrix.smul_apply, smul_eq_mul, zetaParam]
      field_simp
  · unfold zetaParam
    have h1 : (matOpNorm A)⁻¹ * matOpNorm A = 1 := inv_mul_cancel₀ (ne_of_gt hOp_pos)
    calc (1 : ℝ) = (matOpNorm A)⁻¹ * matOpNorm A := h1.symm
      _ ≤ (matOpNorm A)⁻¹ * blockEncodingScale A :=
          mul_le_mul_of_nonneg_left hScale_ge (inv_nonneg.mpr (le_of_lt hOp_pos))

/-- Unconditional non-degenerate witness for Theorem 1 (`qbe`): symmetric `2 × 2` matrix
`A = [[1, 2], [2, 1]]` (`k = 1`, `‖A‖₂ = 3`, `s₁(A) = 3`, `‖A‖_F = √10`, `ζ(A) = 1 < √2`),
showing both Part 1 and Part 2 are non-vacuously inhabited on genuine non-diagonal data. -/
theorem witness_theorem1_nonvacuous :
    ∃ (A : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℝ)
      (T : QRAMMatrixTree 1) (U : Matrix.unitaryGroup (Fin (2 ^ 2)) ℂ),
      A.IsSymm ∧ A ≠ 0 ∧
      T.Stores A ∧
      IsBlockEncoding A (blockEncodingScale A) 2 U ∧
      IsBlockEncoding ((matOpNorm A)⁻¹ • A) (zetaParam A) 2 U := by
  let A : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℝ := !![1, 2; 2, 1]
  have hSymm : A.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hA : A ≠ 0 := by
    intro h0
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h0
    simp [A] at this
  rcases theorem1_qram_block_encoding (k := 1) le_rfl hSymm hA with
    ⟨T, U, hSt, _, _, hU1, hU2, _, _⟩
  exact ⟨A, T, U, hSymm, hA, hSt, hU1, hU2⟩

end Papers.arxiv_1908_06720

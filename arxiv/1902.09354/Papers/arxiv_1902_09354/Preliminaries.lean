/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Matrix.Centrosymmetry.Basic
public import PaperLib.LinearAlgebra.Matrix.Centrosymmetry.Spectral
public import PaperLib.LinearAlgebra.Matrix.NonnegativeSpectrum.RadoPerturbation
public import PaperLib.LinearAlgebra.Matrix.NonnegativeSpectrum.PerfectMatrix
public import PaperLib.LinearAlgebra.Matrix.NonnegativeSpectrum.ConstRowSum
public import PaperLib.LinearAlgebra.Matrix.NonnegativeSpectrum.Suleimanova

/-!
# Centrosymmetric Preliminaries, Spectral Perturbations, and Diagonal Realization

Paper-specific Section 1 foundations for *Centrosymmetric nonnegative realization of spectra*
(Ana I. Julio, Oscar Rojo, Ricardo L. Soto, `arXiv:1902.09354v1`), bridging directly to
`PaperLib.LinearAlgebra.Matrix.Centrosymmetry.*` and
`PaperLib.LinearAlgebra.Matrix.NonnegativeSpectrum.*`.

## Main declarations

* `Papers.arxiv_1902_09354.IsRealCentrosymSpectrum`,
  `Papers.arxiv_1902_09354.IsCentrosymNonnegSpectrum`,
  `Papers.arxiv_1902_09354.IsCentrosymPosSpectrum`: canonical spectral realizability predicates
  for real centrosymmetric, nonnegative centrosymmetric, and entrywise positive centrosymmetric
  matrices.
* `Papers.arxiv_1902_09354.centrosym_inv`, `Papers.arxiv_1902_09354.centrosym_transpose`,
  `Papers.arxiv_1902_09354.centrosym_linear_comb`, `Papers.arxiv_1902_09354.centrosym_mul`:
  algebraic closure of centrosymmetric matrices.
* `Papers.arxiv_1902_09354.centrosym_eigenvector_exchange`,
  `Papers.arxiv_1902_09354.centrosym_exists_symmetric_perronEigenvector`: action of the
  counteridentity on eigenvectors and existence of a symmetric nonnegative Perron eigenvector.
* `Papers.arxiv_1902_09354.centrosym_block_even`,
  `Papers.arxiv_1902_09354.centrosym_block_odd`: canonical even and odd block forms for
  centrosymmetric matrices.
* `Papers.arxiv_1902_09354.centrosym_orth_similar_even`,
  `Papers.arxiv_1902_09354.centrosym_orth_similar_odd_left`,
  `Papers.arxiv_1902_09354.centrosym_orth_similar_odd_right`,
  `Papers.arxiv_1902_09354.centrosym_perronRoot_even`,
  `Papers.arxiv_1902_09354.centrosym_perronRoot_odd`: Cantoni–Butler orthogonal similarity
  reductions and Perron-root identifications.
* `Papers.arxiv_1902_09354.brauer_spectrum_shift`,
  `Papers.arxiv_1902_09354.rado_spectrum_perturbation`,
  `Papers.arxiv_1902_09354.sjc_diag_realization_iff`: Brauer's rank-one shift, Rado's rank-`r`
  perturbation, and the Soto–Julio–Collao (SJC) prescribed-diagonal realization theorem (with
  entrywise diagonal nonnegativity made explicit).

## Source correspondence

Corresponds to Section 1 of `main.tex` (`arXiv:1902.09354v1`):
* Definition 1.1 (`main.tex:128`): `Matrix.IsCentrosym`.
*  (`main.tex:144`): `Papers.arxiv_1902_09354.centrosym_inv`,
  `Papers.arxiv_1902_09354.centrosym_transpose`,
  `Papers.arxiv_1902_09354.centrosym_linear_comb`, `Papers.arxiv_1902_09354.centrosym_mul`.
*  (`main.tex:157`): `Papers.arxiv_1902_09354.centrosym_eigenvector_exchange`,
  `Papers.arxiv_1902_09354.centrosym_exists_symmetric_perronEigenvector`.
*  (`main.tex:165`): `Papers.arxiv_1902_09354.centrosym_block_even`,
  `Papers.arxiv_1902_09354.centrosym_block_odd`.
*  (`main.tex:192`): `Papers.arxiv_1902_09354.centrosym_orth_similar_even`,
  `Papers.arxiv_1902_09354.centrosym_orth_similar_odd_left`,
  `Papers.arxiv_1902_09354.centrosym_orth_similar_odd_right`,
  `Papers.arxiv_1902_09354.centrosym_perronRoot_even`,
  `Papers.arxiv_1902_09354.centrosym_perronRoot_odd`.
*  (`main.tex:241`): `Papers.arxiv_1902_09354.brauer_spectrum_shift`.
*  (`main.tex:258`): `Papers.arxiv_1902_09354.rado_spectrum_perturbation`.
*  (`main.tex:281`): `Papers.arxiv_1902_09354.sjc_diag_realization_iff`.

## Formalization Notes

*  (`main.tex:281`, `arXiv:1902.09354v1`): the "if and only if" characterization of
  nonnegative matrices with prescribed diagonal `ω` omits the nonnegativity condition
  `∀ i, 0 ≤ ω i` on the diagonal entries (made explicit in
  `Papers.arxiv_1902_09354.sjc_diag_realization_iff`, with counterexample in
  `README.md#formalization-notes`).
-/

@[expose] public section

open Matrix Polynomial

/-! ### 1. Spectral realizability predicates for centrosymmetric matrices -/

section RealizabilityDefs

/-- A complex root multiset `Λ` is realizable by an `n × n` real centrosymmetric matrix. -/
def Papers.arxiv_1902_09354.IsRealCentrosymSpectrum {n : ℕ} (Λ : Multiset ℂ) : Prop :=
  ∃ C : Matrix (Fin n) (Fin n) ℝ, C.IsCentrosym ∧ (C.map Complex.ofReal).charpoly.roots = Λ

/-- Definitional unfolding of `Papers.arxiv_1902_09354.IsRealCentrosymSpectrum`. -/
theorem Papers.arxiv_1902_09354.isRealCentrosymSpectrum_def {n : ℕ} (Λ : Multiset ℂ) :
    Papers.arxiv_1902_09354.IsRealCentrosymSpectrum (n := n) Λ ↔
      ∃ C : Matrix (Fin n) (Fin n) ℝ,
        C.IsCentrosym ∧ (C.map Complex.ofReal).charpoly.roots = Λ :=
  Iff.rfl

/-- Characterization of `Papers.arxiv_1902_09354.IsRealCentrosymSpectrum`. -/
@[simp, grind =]
theorem Papers.arxiv_1902_09354.isRealCentrosymSpectrum_iff {n : ℕ} (Λ : Multiset ℂ) :
    Papers.arxiv_1902_09354.IsRealCentrosymSpectrum (n := n) Λ ↔
      ∃ C : Matrix (Fin n) (Fin n) ℝ,
        C.IsCentrosym ∧ (C.map Complex.ofReal).charpoly.roots = Λ :=
  Iff.rfl

/-- A complex root multiset `Λ` is realizable by an `n × n` entrywise nonnegative real
centrosymmetric matrix. -/
def Papers.arxiv_1902_09354.IsCentrosymNonnegSpectrum {n : ℕ} (Λ : Multiset ℂ) : Prop :=
  ∃ C : Matrix (Fin n) (Fin n) ℝ,
    C.IsCentrosym ∧ (∀ i j, 0 ≤ C i j) ∧ (C.map Complex.ofReal).charpoly.roots = Λ

/-- Definitional unfolding of `Papers.arxiv_1902_09354.IsCentrosymNonnegSpectrum`. -/
theorem Papers.arxiv_1902_09354.isCentrosymNonnegSpectrum_def {n : ℕ} (Λ : Multiset ℂ) :
    Papers.arxiv_1902_09354.IsCentrosymNonnegSpectrum (n := n) Λ ↔
      ∃ C : Matrix (Fin n) (Fin n) ℝ,
        C.IsCentrosym ∧ (∀ i j, 0 ≤ C i j) ∧ (C.map Complex.ofReal).charpoly.roots = Λ :=
  Iff.rfl

/-- Characterization of `Papers.arxiv_1902_09354.IsCentrosymNonnegSpectrum`. -/
@[simp, grind =]
theorem Papers.arxiv_1902_09354.isCentrosymNonnegSpectrum_iff {n : ℕ} (Λ : Multiset ℂ) :
    Papers.arxiv_1902_09354.IsCentrosymNonnegSpectrum (n := n) Λ ↔
      ∃ C : Matrix (Fin n) (Fin n) ℝ,
        C.IsCentrosym ∧ (∀ i j, 0 ≤ C i j) ∧ (C.map Complex.ofReal).charpoly.roots = Λ :=
  Iff.rfl

/-- A complex root multiset `Λ` is realizable by an `n × n` entrywise strictly positive real
centrosymmetric matrix. -/
def Papers.arxiv_1902_09354.IsCentrosymPosSpectrum {n : ℕ} (Λ : Multiset ℂ) : Prop :=
  ∃ C : Matrix (Fin n) (Fin n) ℝ,
    C.IsCentrosym ∧ (∀ i j, 0 < C i j) ∧ (C.map Complex.ofReal).charpoly.roots = Λ

/-- Definitional unfolding of `Papers.arxiv_1902_09354.IsCentrosymPosSpectrum`. -/
theorem Papers.arxiv_1902_09354.isCentrosymPosSpectrum_def {n : ℕ} (Λ : Multiset ℂ) :
    Papers.arxiv_1902_09354.IsCentrosymPosSpectrum (n := n) Λ ↔
      ∃ C : Matrix (Fin n) (Fin n) ℝ,
        C.IsCentrosym ∧ (∀ i j, 0 < C i j) ∧ (C.map Complex.ofReal).charpoly.roots = Λ :=
  Iff.rfl

/-- Characterization of `Papers.arxiv_1902_09354.IsCentrosymPosSpectrum`. -/
@[simp, grind =]
theorem Papers.arxiv_1902_09354.isCentrosymPosSpectrum_iff {n : ℕ} (Λ : Multiset ℂ) :
    Papers.arxiv_1902_09354.IsCentrosymPosSpectrum (n := n) Λ ↔
      ∃ C : Matrix (Fin n) (Fin n) ℝ,
        C.IsCentrosym ∧ (∀ i j, 0 < C i j) ∧ (C.map Complex.ofReal).charpoly.roots = Λ :=
  Iff.rfl

/-- Every centrosymmetric nonnegative spectrum is a nonnegative spectrum. -/
theorem Papers.arxiv_1902_09354.IsCentrosymNonnegSpectrum.isNonnegSpectrum {n : ℕ}
    {Λ : Multiset ℂ} (h : Papers.arxiv_1902_09354.IsCentrosymNonnegSpectrum (n := n) Λ) :
    IsNonnegSpectrum (n := n) Λ :=
  let ⟨C, _, hnn, hsp⟩ := h
  ⟨C, hnn, hsp⟩

/-- Every centrosymmetric nonnegative spectrum is a real centrosymmetric spectrum. -/
theorem Papers.arxiv_1902_09354.IsCentrosymNonnegSpectrum.isRealCentrosymSpectrum {n : ℕ}
    {Λ : Multiset ℂ} (h : Papers.arxiv_1902_09354.IsCentrosymNonnegSpectrum (n := n) Λ) :
    Papers.arxiv_1902_09354.IsRealCentrosymSpectrum (n := n) Λ :=
  let ⟨C, hcs, _, hsp⟩ := h
  ⟨C, hcs, hsp⟩

/-- Every centrosymmetric strictly positive spectrum is a centrosymmetric nonnegative spectrum. -/
theorem Papers.arxiv_1902_09354.IsCentrosymPosSpectrum.isCentrosymNonnegSpectrum {n : ℕ}
    {Λ : Multiset ℂ} (h : Papers.arxiv_1902_09354.IsCentrosymPosSpectrum (n := n) Λ) :
    Papers.arxiv_1902_09354.IsCentrosymNonnegSpectrum (n := n) Λ :=
  let ⟨C, hcs, hpos, hsp⟩ := h
  ⟨C, hcs, fun i j ↦ (hpos i j).le, hsp⟩

/-- Any centrosymmetric nonnegative realization has cardinality `n`. -/
theorem Papers.arxiv_1902_09354.IsCentrosymNonnegSpectrum.card_eq {n : ℕ} {Λ : Multiset ℂ}
    (h : Papers.arxiv_1902_09354.IsCentrosymNonnegSpectrum (n := n) Λ) : Λ.card = n :=
  h.isNonnegSpectrum.card_eq

end RealizabilityDefs

/-! ### 2. Algebraic closure and eigenvectors of centrosymmetric matrices -/

section CentrosymmetricAlgebra

/-- The inverse of an invertible real centrosymmetric matrix is centrosymmetric. -/
theorem Papers.arxiv_1902_09354.centrosym_inv {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : C.IsCentrosym) (hdet : IsUnit C.det) : C⁻¹.IsCentrosym :=
  hC.inv hdet

/-- The transpose of a real centrosymmetric matrix is centrosymmetric. -/
theorem Papers.arxiv_1902_09354.centrosym_transpose {m n : ℕ} {C : Matrix (Fin m) (Fin n) ℝ}
    (hC : C.IsCentrosym) : Cᵀ.IsCentrosym :=
  hC.transpose

/-- Real linear combinations `α₁ • C₁ + α₂ • C₂` and `α₁ • C₁ - α₂ • C₂` of centrosymmetric
matrices are centrosymmetric. -/
theorem Papers.arxiv_1902_09354.centrosym_linear_comb {m n : ℕ}
    {C₁ C₂ : Matrix (Fin m) (Fin n) ℝ} (h₁ : C₁.IsCentrosym) (h₂ : C₂.IsCentrosym)
    (α₁ α₂ : ℝ) :
    (α₁ • C₁ + α₂ • C₂).IsCentrosym ∧ (α₁ • C₁ - α₂ • C₂).IsCentrosym :=
  ⟨(h₁.smul α₁).add (h₂.smul α₂), (h₁.smul α₁).sub (h₂.smul α₂)⟩

/-- The product of two square real centrosymmetric matrices is centrosymmetric. -/
theorem Papers.arxiv_1902_09354.centrosym_mul {n : ℕ} {C₁ C₂ : Matrix (Fin n) (Fin n) ℝ}
    (h₁ : C₁.IsCentrosym) (h₂ : C₂.IsCentrosym) : (C₁ * C₂).IsCentrosym :=
  h₁.mul h₂

/-- If `v` is an eigenvector of a real centrosymmetric matrix `C` for eigenvalue `μ`, then
`exchangeMatrix n ℝ *ᵥ v` is also an eigenvector of `C` for `μ`. -/
theorem Papers.arxiv_1902_09354.centrosym_eigenvector_exchange {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.IsCentrosym) {v : Fin n → ℝ} {μ : ℝ}
    (hv : C *ᵥ v = μ • v) :
    C *ᵥ (exchangeMatrix n ℝ *ᵥ v) = μ • (exchangeMatrix n ℝ *ᵥ v) :=
  hC.mulVec_exchangeMatrix_mulVec hv

/-- Every `n × n` (`0 < n`) entrywise nonnegative centrosymmetric real matrix admits a nonzero
nonnegative symmetric eigenvector (`exchangeMatrix n ℝ *ᵥ x = x`) for its Perron eigenvalue
`perronRoot C`. -/
theorem Papers.arxiv_1902_09354.centrosym_exists_symmetric_perronEigenvector {n : ℕ}
    (hn : 0 < n) {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.IsCentrosym)
    (hnn : ∀ i j, 0 ≤ C i j) :
    ∃ x : Fin n → ℝ,
      (∀ i, 0 ≤ x i) ∧ x ≠ 0 ∧ exchangeMatrix n ℝ *ᵥ x = x ∧ C *ᵥ x = perronRoot C • x :=
  hC.exists_nonneg_mulVec_perronRoot hn hnn

end CentrosymmetricAlgebra

/-! ### 3. Block decompositions and Cantoni–Butler orthogonal reductions -/

section CantoniButler

/-- Even-dimensional centrosymmetric block decomposition: every `(2 * m) × (2 * m)` real
centrosymmetric matrix equals `centrosymEvenBlock A B` for explicit `m × m` blocks `A, B` (which are
entrywise nonnegative whenever `C` is). -/
theorem Papers.arxiv_1902_09354.centrosym_block_even {m : ℕ}
    {C : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ} (hC : C.IsCentrosym) :
    ∃ A B : Matrix (Fin m) (Fin m) ℝ,
      C = centrosymEvenBlock A B ∧
        ((∀ i j, 0 ≤ C i j) → (∀ i j, 0 ≤ A i j) ∧ ∀ i j, 0 ≤ B i j) := by
  have hCeq := eq_centrosymEvenBlock_of_isCentrosym hC
  refine ⟨_, _, hCeq, fun hnn ↦ (centrosymEvenBlock_nonneg_iff _ _).mp ?_⟩
  rw [← hCeq]; exact hnn

/-- Odd-dimensional centrosymmetric block decomposition: every `(2 * m + 1) × (2 * m + 1)` real
centrosymmetric matrix equals `centrosymOddBlock A B x y c` for explicit `m × m` blocks `A, B`,
vectors `x, y : Fin m → ℝ`, and `c : ℝ` (all entrywise nonnegative whenever `C` is). -/
theorem Papers.arxiv_1902_09354.centrosym_block_odd {m : ℕ}
    {C : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ} (hC : C.IsCentrosym) :
    ∃ (A B : Matrix (Fin m) (Fin m) ℝ) (x y : Fin m → ℝ) (c : ℝ),
      C = centrosymOddBlock A B x y c ∧
        ((∀ i j, 0 ≤ C i j) →
          (∀ i j, 0 ≤ A i j) ∧ (∀ i j, 0 ≤ B i j) ∧
            (∀ i, 0 ≤ x i) ∧ (∀ i, 0 ≤ y i) ∧ 0 ≤ c) := by
  have hCeq := eq_centrosymOddBlock_of_isCentrosym hC
  refine ⟨_, _, _, _, _, hCeq, fun hnn ↦ (centrosymOddBlock_nonneg_iff _ _ _ _ _).mp ?_⟩
  rw [← hCeq]; exact hnn

/-- Cantoni–Butler even orthogonal similarity: `centrosymEvenBlock A B` is orthogonally similar
over `ℝ` to `fromBlocks (A + exchangeMatrix m ℝ * B) 0 0 (A - exchangeMatrix m ℝ * B)`. -/
theorem Papers.arxiv_1902_09354.centrosym_orth_similar_even {m : ℕ}
    (A B : Matrix (Fin m) (Fin m) ℝ) :
    ∃ Q : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ,
      Q ∈ orthogonalGroup (Fin (2 * m)) ℝ ∧
        Qᵀ * centrosymEvenBlock A B * Q =
          reindex (centrosymEvenEquiv m) (centrosymEvenEquiv m)
            (fromBlocks (A + exchangeMatrix m ℝ * B) 0 0 (A - exchangeMatrix m ℝ * B)) :=
  ⟨centrosymEvenOrth m, centrosymEvenOrth_mem_orthogonalGroup m,
    centrosymEvenOrth_transpose_mul_centrosymEvenBlock_mul A B⟩

/-- When `centrosymEvenBlock A B` is nonnegative, its Perron eigenvalue equals
`perronRoot (A + exchangeMatrix m ℝ * B)`, and when `0 < m` it lies in
`spectrum ℝ (A + exchangeMatrix m ℝ * B)`. -/
theorem Papers.arxiv_1902_09354.centrosym_perronRoot_even {m : ℕ}
    {A B : Matrix (Fin m) (Fin m) ℝ}
    (hnn : ∀ i j, 0 ≤ centrosymEvenBlock A B i j) :
    perronRoot (centrosymEvenBlock A B) = perronRoot (A + exchangeMatrix m ℝ * B) ∧
      (0 < m →
        perronRoot (centrosymEvenBlock A B) ∈ spectrum ℝ (A + exchangeMatrix m ℝ * B)) :=
  ⟨perronRoot_centrosymEvenBlock hnn, fun hm ↦ perronRoot_mem_spectrum_centrosymEvenBlock hm hnn⟩

/-- First Cantoni–Butler odd orthogonal similarity: `centrosymOddBlock A B x y c` is orthogonally
similar over `ℝ` to
`fromBlocks (centrosymOddBorderLeft A B x y c) 0 0 (A - exchangeMatrix m ℝ * B)`. -/
theorem Papers.arxiv_1902_09354.centrosym_orth_similar_odd_left {m : ℕ}
    (A B : Matrix (Fin m) (Fin m) ℝ) (x y : Fin m → ℝ) (c : ℝ) :
    ∃ Q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ,
      Q ∈ orthogonalGroup (Fin (2 * m + 1)) ℝ ∧
        Qᵀ * centrosymOddBlock A B x y c * Q =
          reindex (centrosymOddDiagEquiv m) (centrosymOddDiagEquiv m)
            (fromBlocks (centrosymOddBorderLeft A B x y c) 0 0
              (A - exchangeMatrix m ℝ * B)) :=
  ⟨centrosymOddOrthLeft m, centrosymOddOrthLeft_mem_orthogonalGroup m,
    centrosymOddOrthLeft_transpose_mul_centrosymOddBlock_mul A B x y c⟩

/-- Second Cantoni–Butler odd orthogonal similarity: `centrosymOddBlock A B x y c` is orthogonally
similar over `ℝ` to
`fromBlocks (centrosymOddBorderRight A B x y c) 0 0 (A - exchangeMatrix m ℝ * B)`. -/
theorem Papers.arxiv_1902_09354.centrosym_orth_similar_odd_right {m : ℕ}
    (A B : Matrix (Fin m) (Fin m) ℝ) (x y : Fin m → ℝ) (c : ℝ) :
    ∃ Q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ,
      Q ∈ orthogonalGroup (Fin (2 * m + 1)) ℝ ∧
        Qᵀ * centrosymOddBlock A B x y c * Q =
          reindex (centrosymOddDiagEquiv m) (centrosymOddDiagEquiv m)
            (fromBlocks (centrosymOddBorderRight A B x y c) 0 0
              (A - exchangeMatrix m ℝ * B)) :=
  ⟨centrosymOddOrthRight m, centrosymOddOrthRight_mem_orthogonalGroup m,
    centrosymOddOrthRight_transpose_mul_centrosymOddBlock_mul A B x y c⟩

/-- When `centrosymOddBlock A B x y c` is nonnegative, its Perron eigenvalue equals the Perron
eigenvalue of both `(m + 1) × (m + 1)` bordered matrices and belongs to both real spectra. -/
theorem Papers.arxiv_1902_09354.centrosym_perronRoot_odd {m : ℕ}
    {A B : Matrix (Fin m) (Fin m) ℝ} {x y : Fin m → ℝ} {c : ℝ}
    (hnn : ∀ i j, 0 ≤ centrosymOddBlock A B x y c i j) :
    perronRoot (centrosymOddBlock A B x y c) =
        perronRoot (centrosymOddBorderLeft A B x y c) ∧
      perronRoot (centrosymOddBlock A B x y c) =
        perronRoot (centrosymOddBorderRight A B x y c) ∧
      perronRoot (centrosymOddBlock A B x y c) ∈
        spectrum ℝ (centrosymOddBorderLeft A B x y c) ∧
      perronRoot (centrosymOddBlock A B x y c) ∈
        spectrum ℝ (centrosymOddBorderRight A B x y c) :=
  ⟨perronRoot_centrosymOddBlock_left hnn, perronRoot_centrosymOddBlock_right hnn,
    perronRoot_mem_spectrum_centrosymOddBorderLeft hnn,
    perronRoot_mem_spectrum_centrosymOddBorderRight hnn⟩

end CantoniButler

/-! ### 4. Brauer's theorem, Rado's theorem, and the SJC diagonal lemma -/

section PerturbationAndSJC

/-- Brauer's rank-one perturbation theorem over `ℂ`: if `A : Matrix (Fin n) (Fin n) ℂ` has
eigenvector `v ≠ 0` with `A *ᵥ v = μ • v` and `A.charpoly.roots = μ ::ₘ S`, then for any
`q : Fin n → ℂ`, `(A + vecMulVec v q).charpoly.roots = (μ + v ⬝ᵥ q) ::ₘ S`. -/
theorem Papers.arxiv_1902_09354.brauer_spectrum_shift {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (v q : Fin n → ℂ) (μ : ℂ) {S : Multiset ℂ} (hv0 : v ≠ 0) (hv : A *ᵥ v = μ • v)
    (hroots : A.charpoly.roots = μ ::ₘ S) :
    (A + vecMulVec v q).charpoly.roots = (μ + v ⬝ᵥ q) ::ₘ S :=
  brauer_charpoly_roots_eq_cons A v μ q hv0 hv hroots

/-- Rado's rank-`r` perturbation theorem over `ℂ`: if `M : Matrix (Fin n) (Fin n) ℂ`,
`X : Matrix (Fin n) (Fin r) ℂ` has `X.rank = r`, `M * X = X * Ω`, and
`M.charpoly.roots = Ω.charpoly.roots + S`, then for any `C : Matrix (Fin r) (Fin n) ℂ`,
`(M + X * C).charpoly.roots = (Ω + C * X).charpoly.roots + S`. -/
theorem Papers.arxiv_1902_09354.rado_spectrum_perturbation {n r : ℕ}
    (M : Matrix (Fin n) (Fin n) ℂ) (X : Matrix (Fin n) (Fin r) ℂ)
    (Ω : Matrix (Fin r) (Fin r) ℂ) (C : Matrix (Fin r) (Fin n) ℂ) {S : Multiset ℂ}
    (hrank : X.rank = r) (hMX : M * X = X * Ω)
    (hroots : M.charpoly.roots = Ω.charpoly.roots + S) :
    (M + X * C).charpoly.roots = (Ω + C * X).charpoly.roots + S := by
  obtain ⟨Q, hM, hMXC⟩ := rado_charpoly_exists_of_rank_eq M X Ω C hrank hMX
  have hQ : Q.roots = S := by
    have hM' : M.charpoly.roots = Ω.charpoly.roots + Q.roots := by
      rw [hM, Polynomial.roots_mul (by rw [← hM]; exact (charpoly_monic M).ne_zero)]
    rw [hroots] at hM'
    exact (add_left_cancel hM').symm
  rw [hMXC, Polynomial.roots_mul (by rw [← hMXC]; exact (charpoly_monic _).ne_zero), hQ]

/-- Soto–Julio–Collao (SJC) prescribed-diagonal realization theorem (with explicit diagonal
nonnegativity `∀ i, 0 ≤ ω i`): if `Λ' = ((-S.sum.re : ℂ) ::ₘ S)` is realizable by a nonnegative
`n × n` matrix with Perron eigenvalue `-S.sum.re` (`∀ z ∈ S, ‖z‖ ≤ -S.sum.re`), then for any
`lam₁ : ℝ` and `ω : Fin n → ℝ`, `((lam₁ : ℂ) ::ₘ S)` is the spectrum of a nonnegative matrix with
diagonal `ω` if and only if `∀ i, 0 ≤ ω i` and `∑ i, ω i = lam₁ + S.sum.re`. -/
theorem Papers.arxiv_1902_09354.sjc_diag_realization_iff {n : ℕ} {S : Multiset ℂ}
    (hSnn : IsNonnegSpectrum (n := n) ((-S.sum.re : ℂ) ::ₘ S))
    (hSdom : ∀ z ∈ S, ‖z‖ ≤ -S.sum.re)
    (lam₁ : ℝ) (ω : Fin n → ℝ) :
    (∃ A : Matrix (Fin n) (Fin n) ℝ,
      (∀ i j, 0 ≤ A i j) ∧ (∀ i, A i i = ω i) ∧
        (A.map Complex.ofReal).charpoly.roots = (lam₁ : ℂ) ::ₘ S) ↔
      (∀ i, 0 ≤ ω i) ∧ ∑ i, ω i = lam₁ + S.sum.re :=
  isRealizableWithDiag_iff hSnn hSdom

end PerturbationAndSJC

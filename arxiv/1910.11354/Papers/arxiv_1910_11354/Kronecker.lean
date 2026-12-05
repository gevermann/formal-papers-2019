module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Coladangelo, Debbie Leung, "Additive
   entanglemement measures cannot be more than asymptotically continuous", arXiv:1910.11354
   (v1), https://arxiv.org/abs/1910.11354v1. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import PaperLib.LinearAlgebra.TraceNorm.DaySo
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Kronecker Product, Permutation Unitaries, and Schatten 1-Norm Calculus

This module develops the finite-dimensional Kronecker product, permutation unitary, and trace
(`Schatten 1`-) norm infrastructure supporting the formalization of Andrea Coladangelo and Debbie
Leung, *Additive entanglemement measures cannot be more than asymptotically continuous*
(`arXiv:1910.11354v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1910_11354.finKronecker`: Kronecker product reindexed into `Fin (d₁ * d₂)` along
  `finProdFinEquiv`.
* `Papers.arxiv_1910_11354.isDensityMatrix_kronecker`,
  `Papers.arxiv_1910_11354.isDensityMatrix_finKronecker`,
  `Papers.arxiv_1910_11354.isDensityMatrix_piKronecker`,
  `Papers.arxiv_1910_11354.isDensityMatrix_uniform_sum`: closure of density matrices under
  Kronecker products and uniform convex averages.
* `Papers.arxiv_1910_11354.permMatrix`: permutation unitary matrix associated to an equivalence
  `e : β ≃ α`, together with conjugation and unitary-group lemmas.
* `Papers.arxiv_1910_11354.traceNorm_kronecker`,
  `Papers.arxiv_1910_11354.traceNorm_sub_le_two_of_isDensityMatrix`: multiplicativity of
  `Matrix.traceNorm` under `⊗ₖ` and the `‖ρ - σ‖₁ ≤ 2` bound for density matrices.
* `Papers.arxiv_1910_11354.finPiEquiv`, `Papers.arxiv_1910_11354.natFoldPow`,
  `Papers.arxiv_1910_11354.finPowEquiv`, `Papers.arxiv_1910_11354.finCyclicPerm`: canonical
  register-flattening equivalences and the cyclic shift permutation on `Fin n`.

## Source correspondence

* `main.tex:115-121`: Schatten `1`-norm (`Matrix.traceNorm`) and density matrices.
* `main.tex:226-269`: trace-norm multiplicativity (`traceNorm_kronecker`) and uniform mixtures of
  tensor-product density matrices (`isDensityMatrix_uniform_sum`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_1910_11354

open Matrix
open scoped ComplexOrder Kronecker MatrixOrder

/-! ### 1. Reindexed Kronecker product and density-matrix closure -/

/-- Reindexed Kronecker product of square matrices on `Fin d₁` and `Fin d₂`, landing in
`Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ` along `finProdFinEquiv`. -/
def finKronecker {d₁ d₂ : ℕ} (A : Matrix (Fin d₁) (Fin d₁) ℂ)
    (B : Matrix (Fin d₂) (Fin d₂) ℂ) :
    Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ :=
  (A ⊗ₖ B).submatrix finProdFinEquiv.symm finProdFinEquiv.symm

theorem finKronecker_def {d₁ d₂ : ℕ} (A : Matrix (Fin d₁) (Fin d₁) ℂ)
    (B : Matrix (Fin d₂) (Fin d₂) ℂ) :
    finKronecker A B = (A ⊗ₖ B).submatrix finProdFinEquiv.symm finProdFinEquiv.symm := by
  rfl

@[simp]
theorem finKronecker_apply {d₁ d₂ : ℕ} (A : Matrix (Fin d₁) (Fin d₁) ℂ)
    (B : Matrix (Fin d₂) (Fin d₂) ℂ) (i j : Fin (d₁ * d₂)) :
    finKronecker A B i j =
      A (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 *
        B (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 := by
  rfl

theorem finKronecker_sub {d₁ d₂ : ℕ} (A : Matrix (Fin d₁) (Fin d₁) ℂ)
    (B₁ B₂ : Matrix (Fin d₂) (Fin d₂) ℂ) :
    finKronecker A B₁ - finKronecker A B₂ = finKronecker A (B₁ - B₂) := by
  ext i j
  simp [mul_sub]

theorem finKronecker_add {d₁ d₂ : ℕ} (A : Matrix (Fin d₁) (Fin d₁) ℂ)
    (B₁ B₂ : Matrix (Fin d₂) (Fin d₂) ℂ) :
    finKronecker A (B₁ + B₂) = finKronecker A B₁ + finKronecker A B₂ := by
  ext i j
  simp [mul_add]

theorem finKronecker_smul_right {d₁ d₂ : ℕ} (c : ℂ) (A : Matrix (Fin d₁) (Fin d₁) ℂ)
    (B : Matrix (Fin d₂) (Fin d₂) ℂ) :
    finKronecker A (c • B) = c • finKronecker A B := by
  ext i j
  simp only [finKronecker_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem finKronecker_sum_right {ι : Type*} (s : Finset ι) {d₁ d₂ : ℕ}
    (A : Matrix (Fin d₁) (Fin d₁) ℂ) (B : ι → Matrix (Fin d₂) (Fin d₂) ℂ) :
    finKronecker A (∑ k ∈ s, B k) = ∑ k ∈ s, finKronecker A (B k) := by
  ext i j
  simp [Matrix.sum_apply, Finset.mul_sum]

/-- The Kronecker product of two density matrices is a density matrix. -/
theorem isDensityMatrix_kronecker {m n : Type*} [Fintype m] [Fintype n]
    {ρ : Matrix m m ℂ} {σ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    (ρ ⊗ₖ σ).IsDensityMatrix := by
  rw [isDensityMatrix_iff]
  exact ⟨hρ.posSemidef.kronecker hσ.posSemidef,
    by rw [trace_kronecker, hρ.trace, hσ.trace, mul_one]⟩

/-- `finKronecker` preserves density-matrix membership. -/
theorem isDensityMatrix_finKronecker {d₁ d₂ : ℕ}
    {ρ : Matrix (Fin d₁) (Fin d₁) ℂ} {σ : Matrix (Fin d₂) (Fin d₂) ℂ}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    (finKronecker ρ σ).IsDensityMatrix := by
  rw [finKronecker_def, isDensityMatrix_submatrix_equiv]
  exact isDensityMatrix_kronecker hρ hσ

/-- The multi-factor Kronecker product `Matrix.piKronecker` of a finite family of density matrices
is a density matrix. -/
theorem isDensityMatrix_piKronecker {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] {M : ∀ i, Matrix (α i) (α i) ℂ}
    (hM : ∀ i, (M i).IsDensityMatrix) :
    (piKronecker M).IsDensityMatrix := by
  rw [isDensityMatrix_iff]
  refine ⟨PosSemidef.piKronecker fun i ↦ (hM i).posSemidef, ?_⟩
  rw [trace_piKronecker]
  exact Finset.prod_eq_one fun i _ ↦ (hM i).trace

/-- The uniform mixture `(card ι)⁻¹ • ∑ i, ρ i` over a nonempty finite index type `ι` of density
matrices is a density matrix. -/
theorem isDensityMatrix_uniform_sum {ι m : Type*} [Fintype ι] [Nonempty ι] [Fintype m]
    {ρ : ι → Matrix m m ℂ} (hρ : ∀ i, (ρ i).IsDensityMatrix) :
    (((Fintype.card ι : ℝ)⁻¹ : ℝ) • ∑ i : ι, ρ i).IsDensityMatrix := by
  have hcard : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hpsd : (∑ i : ι, ρ i).PosSemidef := posSemidef_sum _ fun i _ ↦ (hρ i).posSemidef
  rw [isDensityMatrix_iff]
  refine ⟨hpsd.smul (inv_nonneg.mpr (Nat.cast_nonneg _)), ?_⟩
  rw [trace_smul, trace_sum, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
  simp only [fun i ↦ (hρ i).trace, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ hcard

/-! ### 2. Permutation unitaries and multi-register Kronecker products -/

/-- Permutation matrix `(1 : Matrix α α ℂ).submatrix e id` associated to an equivalence
`e : β ≃ α`, mapping basis vector `|x⟩` to `|e⁻¹(x)⟩` (so `U * M * Uᴴ = M.submatrix e e`). -/
def permMatrix {α β : Type*} [DecidableEq α] (e : β ≃ α) : Matrix β α ℂ :=
  (1 : Matrix α α ℂ).submatrix e id

theorem permMatrix_def {α β : Type*} [DecidableEq α] (e : β ≃ α) :
    permMatrix e = (1 : Matrix α α ℂ).submatrix e id := by
  rfl

@[simp]
theorem permMatrix_apply {α β : Type*} [DecidableEq α] (e : β ≃ α) (i : β) (j : α) :
    permMatrix e i j = if e i = j then 1 else 0 := by
  simp [permMatrix_def, Matrix.one_apply]

@[simp]
theorem permMatrix_conjTranspose {α β : Type*} [DecidableEq α] [DecidableEq β] (e : β ≃ α) :
    (permMatrix e)ᴴ = permMatrix e.symm := by
  ext i j
  simp only [conjTranspose_apply, permMatrix_apply]
  by_cases h1 : e j = i
  · have h2 : e.symm i = j := by rw [← h1, Equiv.symm_apply_apply]
    simp [h1, h2]
  · have h2 : e.symm i ≠ j := fun h ↦ h1 (by rw [← h, Equiv.apply_symm_apply])
    simp [h1, h2]

@[simp]
theorem permMatrix_mul_permMatrix {α β γ : Type*} [Fintype β] [DecidableEq α] [DecidableEq β]
    (e₁ : γ ≃ β) (e₂ : β ≃ α) :
    permMatrix e₁ * permMatrix e₂ = permMatrix (e₁.trans e₂) := by
  ext i k
  simp only [Matrix.mul_apply, permMatrix_apply, Equiv.trans_apply]
  rw [Fintype.sum_eq_single (e₁ i)]
  · by_cases h : e₂ (e₁ i) = k <;> simp [h]
  · intro b hb
    simp [hb.symm]

@[simp]
theorem permMatrix_refl (α : Type*) [DecidableEq α] :
    permMatrix (Equiv.refl α) = (1 : Matrix α α ℂ) := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

@[simp]
theorem permMatrix_conjTranspose_mul_self {α β : Type*} [Fintype β] [DecidableEq α] (e : β ≃ α) :
    (permMatrix e)ᴴ * permMatrix e = 1 := by
  classical
  rw [permMatrix_conjTranspose, permMatrix_mul_permMatrix, Equiv.symm_trans_self, permMatrix_refl]

theorem permMatrix_mul_conjTranspose_self {α β : Type*} [Fintype α] [DecidableEq α]
    [DecidableEq β] (e : β ≃ α) :
    permMatrix e * (permMatrix e)ᴴ = 1 := by
  rw [permMatrix_conjTranspose, permMatrix_mul_permMatrix, Equiv.self_trans_symm, permMatrix_refl]

/-- For a self-equivalence `e : α ≃ α`, `permMatrix e` lies in `Matrix.unitaryGroup α ℂ`. -/
theorem permMatrix_mem_unitary {α : Type*} [Fintype α] [DecidableEq α] (e : α ≃ α) :
    permMatrix e ∈ unitaryGroup α ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, permMatrix_mul_conjTranspose_self]

/-- Conjugating a matrix `M` by `permMatrix e` coincides with `M.submatrix e e`. -/
theorem permMatrix_conj {α β : Type*} [Fintype α] [DecidableEq α]
    (e : β ≃ α) (M : Matrix α α ℂ) :
    permMatrix e * M * (permMatrix e)ᴴ = M.submatrix e e := by
  classical
  ext i j
  simp only [Matrix.mul_apply, permMatrix_conjTranspose, permMatrix_apply, submatrix_apply]
  rw [Fintype.sum_eq_single (e j)]
  · simp only [Equiv.symm_apply_apply, ↓reduceIte, mul_one]
    rw [Fintype.sum_eq_single (e i)]
    · simp
    · intro k hk; simp [hk.symm]
  · intro k hk
    have hkj : e.symm k ≠ j := fun h ↦ hk (by rw [← h, Equiv.apply_symm_apply])
    simp [hkj]

/-- The Kronecker product of two unitary matrices is unitary. -/
theorem kronecker_mem_unitaryGroup {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {U : Matrix m m ℂ} {V : Matrix n n ℂ}
    (hU : U ∈ unitaryGroup m ℂ) (hV : V ∈ unitaryGroup n ℂ) :
    U ⊗ₖ V ∈ unitaryGroup (m × n) ℂ := by
  rw [mem_unitaryGroup_iff] at hU hV ⊢
  rw [star_eq_conjTranspose, conjTranspose_kronecker, ← mul_kronecker_mul,
    ← star_eq_conjTranspose, ← star_eq_conjTranspose, hU, hV, one_kronecker_one]

/-- The multi-factor Kronecker product `piKronecker` of a family of unitary matrices is unitary. -/
theorem piKronecker_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    {U : ∀ i, Matrix (α i) (α i) ℂ} (hU : ∀ i, U i ∈ unitaryGroup (α i) ℂ) :
    piKronecker U ∈ unitaryGroup (∀ i, α i) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, piKronecker_conjTranspose, piKronecker_mul]
  have h1 : (fun i ↦ U i * (U i)ᴴ) = fun i ↦ (1 : Matrix (α i) (α i) ℂ) := by
    ext i : 1
    simpa [mem_unitaryGroup_iff, star_eq_conjTranspose] using hU i
  rw [h1, piKronecker_one]

/-- Reindexing `A ⊗ₖ piKronecker v` along `(Fin.consEquiv α).symm` produces
`piKronecker (Fin.cons A v)`. -/
theorem submatrix_consEquiv_symm_kronecker_piKronecker {n : ℕ} (α : Fin (n + 1) → Type*)
    (A : Matrix (α 0) (α 0) ℂ) (v : ∀ i : Fin n, Matrix (α i.succ) (α i.succ) ℂ) :
    (A ⊗ₖ piKronecker v).submatrix (Fin.consEquiv α).symm (Fin.consEquiv α).symm =
      piKronecker (Fin.cons A v) := by
  ext x y
  simp [piKronecker_apply, Fin.prod_univ_succ, Fin.tail]

/-! ### 3. Schatten `1`-norm (`Matrix.traceNorm`) under Kronecker products -/

private lemma im_trace_eq_zero_of_isHermitian {m : Type*} [Fintype m] {H : Matrix m m ℂ}
    (hH : H.IsHermitian) : H.trace.im = 0 := by
  have hconj : star H.trace = H.trace := by
    rw [← trace_conjTranspose, hH.eq]
  exact Complex.conj_eq_iff_im.mp hconj

/-- **Multiplicativity of the Schatten `1`-norm (`Matrix.traceNorm`) under Kronecker products** for
square complex matrices: `‖A ⊗ B‖₁ = ‖A‖₁ · ‖B‖₁`. -/
theorem traceNorm_kronecker {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    (A ⊗ₖ B).traceNorm = A.traceNorm * B.traceNorm := by
  classical
  obtain ⟨PA, hPA_mem, hPA_psd⟩ := exists_unitary_mul_posSemidef A
  obtain ⟨PB, hPB_mem, hPB_psd⟩ := exists_unitary_mul_posSemidef B
  let UA : unitaryGroup m ℂ := ⟨PA, hPA_mem⟩
  let UB : unitaryGroup n ℂ := ⟨PB, hPB_mem⟩
  let UAB : unitaryGroup (m × n) ℂ := ⟨PA ⊗ₖ PB, kronecker_mem_unitaryGroup hPA_mem hPB_mem⟩
  have hmul : (UAB : Matrix (m × n) (m × n) ℂ) * (A ⊗ₖ B) = (PA * A) ⊗ₖ (PB * B) := by
    simp [UAB, mul_kronecker_mul]
  have hA_eq : A.traceNorm = (PA * A).traceNorm :=
    (traceNorm_unitary_mul UA A).symm
  have hB_eq : B.traceNorm = (PB * B).traceNorm :=
    (traceNorm_unitary_mul UB B).symm
  have hAB_eq : (A ⊗ₖ B).traceNorm = ((PA * A) ⊗ₖ (PB * B)).traceNorm := by
    rw [← hmul, traceNorm_unitary_mul]
  rw [hAB_eq, hA_eq, hB_eq, (hPA_psd.kronecker hPB_psd).traceNorm_eq_re_trace,
    hPA_psd.traceNorm_eq_re_trace, hPB_psd.traceNorm_eq_re_trace, trace_kronecker]
  simp [im_trace_eq_zero_of_isHermitian hPA_psd.isHermitian,
    im_trace_eq_zero_of_isHermitian hPB_psd.isHermitian]

/-- Tensoring on the left with a density matrix `σ` preserves the Schatten `1`-norm of any square
matrix `X`: `‖σ ⊗ X‖₁ = ‖X‖₁`. -/
@[simp]
theorem traceNorm_kronecker_of_isDensityMatrix_left {m n : Type*} [Fintype m] [Fintype n]
    {σ : Matrix m m ℂ} (hσ : σ.IsDensityMatrix) (X : Matrix n n ℂ) :
    (σ ⊗ₖ X).traceNorm = X.traceNorm := by
  rw [traceNorm_kronecker, hσ.posSemidef.traceNorm_eq_re_trace, hσ.re_trace, one_mul]

/-- Tensoring on the right with a density matrix `σ` preserves the Schatten `1`-norm of any square
matrix `X`: `‖X ⊗ σ‖₁ = ‖X‖₁`. -/
@[simp]
theorem traceNorm_kronecker_of_isDensityMatrix_right {m n : Type*} [Fintype m] [Fintype n]
    (X : Matrix m m ℂ) {σ : Matrix n n ℂ} (hσ : σ.IsDensityMatrix) :
    (X ⊗ₖ σ).traceNorm = X.traceNorm := by
  rw [traceNorm_kronecker, hσ.posSemidef.traceNorm_eq_re_trace, hσ.re_trace, mul_one]

/-- `finKronecker` with a density matrix on the left preserves `traceNorm`. -/
@[simp]
theorem traceNorm_finKronecker_of_isDensityMatrix_left {d₁ d₂ : ℕ}
    {σ : Matrix (Fin d₁) (Fin d₁) ℂ} (hσ : σ.IsDensityMatrix)
    (X : Matrix (Fin d₂) (Fin d₂) ℂ) :
    (finKronecker σ X).traceNorm = X.traceNorm := by
  rw [finKronecker_def, traceNorm_submatrix_equiv, traceNorm_kronecker_of_isDensityMatrix_left hσ]

/-- Every density matrix has Schatten `1`-norm equal to `1`. -/
@[simp]
theorem traceNorm_eq_one_of_isDensityMatrix {m : Type*} [Fintype m] {ρ : Matrix m m ℂ}
    (hρ : ρ.IsDensityMatrix) : ρ.traceNorm = 1 := by
  rw [hρ.posSemidef.traceNorm_eq_re_trace, hρ.re_trace]

/-- The Schatten `1`-norm difference between any two density matrices is at most `2`. -/
theorem traceNorm_sub_le_two_of_isDensityMatrix {m : Type*} [Fintype m]
    {ρ σ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    (ρ - σ).traceNorm ≤ 2 := by
  calc
    (ρ - σ).traceNorm = (ρ + -σ).traceNorm := by rw [sub_eq_add_neg]
    _ ≤ ρ.traceNorm + (-σ).traceNorm := traceNorm_add_le ρ (-σ)
    _ = ρ.traceNorm + σ.traceNorm := by rw [traceNorm_neg]
    _ = 1 + 1 := by
      rw [traceNorm_eq_one_of_isDensityMatrix hρ, traceNorm_eq_one_of_isDensityMatrix hσ]
    _ = 2 := by norm_num

/-! ### 4. Register-flattening equivalences and cyclic permutation -/

/-- Canonical equivalence `(∀ i : Fin n, Fin (dims i)) ≃ Fin (∏ i : Fin n, dims i)` flattening an
`n`-register computational basis into `Fin (∏ i, dims i)` by left-to-right tensor folding,
compatible with `finProdFinEquiv`. -/
def finPiEquiv : ∀ {n : ℕ} (dims : Fin n → ℕ),
    (∀ i : Fin n, Fin (dims i)) ≃ Fin (∏ i : Fin n, dims i)
  | 0, dims =>
    { toFun := fun _ ↦ ⟨0, by simp⟩
      invFun := fun _ i ↦ i.elim0
      left_inv := fun x ↦ funext fun i ↦ i.elim0
      right_inv := fun ⟨k, hk⟩ ↦ by
        have h1 : (∏ i : Fin 0, dims i) = 1 := Finset.prod_empty
        ext
        omega }
  | n + 1, dims =>
    ((Fin.consEquiv (fun i : Fin (n + 1) ↦ Fin (dims i))).symm.trans
      (Equiv.prodCongr (Equiv.refl (Fin (dims 0)))
        (finPiEquiv (fun i : Fin n ↦ dims i.succ)))).trans
      (finProdFinEquiv.trans (finCongr (Fin.prod_univ_succ dims).symm))

@[simp]
theorem finPiEquiv_zero (dims : Fin 0 → ℕ) (x : ∀ i : Fin 0, Fin (dims i)) :
    (finPiEquiv dims x).val = 0 := by
  rfl

theorem finPiEquiv_succ {n : ℕ} (dims : Fin (n + 1) → ℕ) (x : ∀ i : Fin (n + 1), Fin (dims i)) :
    finPiEquiv dims x =
      finCongr (Fin.prod_univ_succ dims).symm
        (finProdFinEquiv (x 0, finPiEquiv (fun i : Fin n ↦ dims i.succ) (fun i ↦ x i.succ))) := by
  rfl

theorem finPiEquiv_succ_symm {n : ℕ} (dims : Fin (n + 1) → ℕ)
    (k : Fin (∏ i : Fin (n + 1), dims i)) :
    (finPiEquiv dims).symm k =
      Fin.cons (finProdFinEquiv.symm (finCongr (Fin.prod_univ_succ dims) k)).1
        ((finPiEquiv (fun i : Fin n ↦ dims i.succ)).symm
          (finProdFinEquiv.symm (finCongr (Fin.prod_univ_succ dims) k)).2) := by
  rfl

/-- Right-folded power `d * (d * ⋯ * 1)` matching recursive `Fin (d * ⋯)` tensoring. -/
@[expose]
def natFoldPow (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => d * natFoldPow d n

@[simp]
theorem natFoldPow_zero (d : ℕ) : natFoldPow d 0 = 1 :=
  rfl

@[simp]
theorem natFoldPow_succ (d n : ℕ) : natFoldPow d (n + 1) = d * natFoldPow d n :=
  rfl

theorem natFoldPow_eq_pow (d n : ℕ) : natFoldPow d n = d ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [natFoldPow, ih, pow_succ']

theorem prod_const_eq_natFoldPow (d : ℕ) : ∀ n : ℕ, (∏ _ : Fin n, d) = natFoldPow d n
  | 0 => rfl
  | n + 1 => by rw [Fin.prod_univ_succ, prod_const_eq_natFoldPow d n, natFoldPow]

/-- Canonical equivalence `(Fin n → Fin d) ≃ Fin (natFoldPow d n)` identifying the `n`-fold tensor
power register `(ℂ^d)^{\otimes n}` with `ℂ^{d^n}` via `finPiEquiv`. -/
def finPowEquiv (d n : ℕ) : (Fin n → Fin d) ≃ Fin (natFoldPow d n) :=
  (finPiEquiv (fun _ : Fin n ↦ d)).trans (finCongr (prod_const_eq_natFoldPow d n))

theorem finPowEquiv_def (d n : ℕ) :
    finPowEquiv d n =
      (finPiEquiv (fun _ : Fin n ↦ d)).trans (finCongr (prod_const_eq_natFoldPow d n)) := by
  rfl

theorem finPowEquiv_succ (d n : ℕ) (x : Fin (n + 1) → Fin d) :
    finPowEquiv d (n + 1) x = finProdFinEquiv (x 0, finPowEquiv d n (fun i ↦ x i.succ)) := by
  ext
  simp only [finPowEquiv_def, Equiv.trans_apply, finCongr_apply, Fin.val_cast, finPiEquiv_succ]
  change (finPiEquiv (fun _ : Fin n ↦ d) fun i ↦ x i.succ).val +
      (∏ _ : Fin n, d) * (x 0).val =
    (finPiEquiv (fun _ : Fin n ↦ d) fun i ↦ x i.succ).val + natFoldPow d n * (x 0).val
  congr 2
  exact prod_const_eq_natFoldPow d n

theorem finPowEquiv_succ_symm (d n : ℕ) (k : Fin (natFoldPow d (n + 1))) :
    (finPowEquiv d (n + 1)).symm k =
      Fin.cons (finProdFinEquiv.symm k).1 ((finPowEquiv d n).symm (finProdFinEquiv.symm k).2) := by
  apply (finPowEquiv d (n + 1)).injective
  rw [(finPowEquiv d (n + 1)).apply_symm_apply, finPowEquiv_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Equiv.apply_symm_apply, Prod.mk.eta]
  exact (finProdFinEquiv.apply_symm_apply k).symm

/-- Cyclic shift permutation `i ↦ i + 1 (mod n)` on `Fin n` (`Equiv.refl` when `n = 0`). -/
def finCyclicPerm : ∀ n : ℕ, Equiv.Perm (Fin n)
  | 0 => Equiv.refl (Fin 0)
  | n + 1 => finRotate (n + 1)

@[simp]
theorem finCyclicPerm_zero : finCyclicPerm 0 = Equiv.refl (Fin 0) := by
  rfl

@[simp]
theorem finCyclicPerm_succ (n : ℕ) : finCyclicPerm (n + 1) = finRotate (n + 1) := by
  rfl

end Papers.arxiv_1910_11354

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

public import Papers.arxiv_1905_11106.ConinvolutoryForms

import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.Diagonal

/-!
# Coninvolutory Matrices: Canonical SVD, Consimilarity, and Coneigendecomposition

Section 4 of Heike Faßbender and Martin Halwaß, *"On the singular value
decomposition of (skew-)involutory and (skew-)coninvolutory matrices"* (`arXiv:1905.11106`),
proved in full under standard Lean axioms. Canonical block forms (`coninvolT`, `coninvolTSigma`,
`coninvolZ`, `coninvolP`), triplet collapse at `σ = 1`, antiunitary conjugation on
`ker (A * Aᴴ - 1)`, and `IsCondiagonalizable` are publicly re-exported from
`Papers.arxiv_1905_11106.ConinvolutoryForms`.

## Main declarations

- **Theorem 7**: `IsConinvolutoryCanonicalTriplets`,
  `coninvolCanonicalSVD_triplets`, `exists_coninvolutory_canonical_svd_with_pairs`,
  `exists_coninvolutory_canonical_svd`.
- **Corollary 8 & coneigenvalues `+1`**:
  `IsConinvolutory.exists_unitarilyConsimilar_coninvolTSigma_and_isConsimilar_one`,
  `IsConinvolutory.isConsimilar_one`, `isConinvolutory_iff_isConsimilar_one`,
  `IsConinvolutory.isCondiagonalizable`, `IsConinvolutory.exists_unit_smul_isConeigenpair_one`,
  `IsConinvolutory.exists_basis_isConeigenpair_one`.
- **Non-vacuity witness**: `witnessConinvol4`, `exists_nonnormal_coninvolutory_witness_fin4`.
-/

public section

namespace Papers.arxiv_1905_11106

open Matrix
open scoped ComplexOrder InnerProductSpace

section PrivateHelpers

private lemma unitary_mul_conj {n : Type*} [Fintype n] [DecidableEq n] (U : unitaryGroup n ℂ) :
    (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ = 1 := mem_unitaryGroup_iff.mp U.property

private lemma unitary_conj_mul {n : Type*} [Fintype n] [DecidableEq n] (U : unitaryGroup n ℂ) :
    (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 := mem_unitaryGroup_iff'.mp U.property

private lemma map_conj_map_conj {m n : Type*} (A : Matrix m n ℂ) :
    (A.map (starRingEnd ℂ)).map (starRingEnd ℂ) = A := by ext i j; simp

private lemma map_conj_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) :
    U.map (starRingEnd ℂ) ∈ unitaryGroup n ℂ := by
  have h1 : U.map (starRingEnd ℂ) * (U.map (starRingEnd ℂ))ᴴ = (U * Uᴴ)ᵀ := by
    ext i j; simp [Matrix.mul_apply, conjTranspose_apply, mul_comm]
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, h1, ← star_eq_conjTranspose,
    mem_unitaryGroup_iff.mp hU, transpose_one]

private lemma inner_toLp_star_star {m : ℕ} (x y : Fin m → ℂ) :
    ⟪WithLp.toLp 2 (star x), WithLp.toLp 2 (star y)⟫_ℂ = ⟪WithLp.toLp 2 y, WithLp.toLp 2 x⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, Pi.star_apply, ← RCLike.star_def, star_star]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma mem_unitaryGroup_of_orthonormal_cols {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ)
    (hU : Orthonormal ℂ fun j : Fin n ↦ WithLp.toLp 2 (U.col j)) :
    U ∈ unitaryGroup (Fin n) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
  ext i j
  have hij : ⟪WithLp.toLp 2 (U.col i), WithLp.toLp 2 (U.col j)⟫_ℂ =
      if i = j then (1 : ℂ) else 0 := orthonormal_iff_ite.mp hU i j
  rw [PiLp.inner_apply] at hij
  simpa [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, RCLike.inner_apply,
    RCLike.star_def, eq_comm, mul_comm] using hij

private lemma unitary_cols_orthonormal {n : ℕ} (U : unitaryGroup (Fin n) ℂ) :
    Orthonormal ℂ fun j : Fin n ↦ WithLp.toLp 2 ((U : Matrix (Fin n) (Fin n) ℂ).col j) := by
  rw [orthonormal_iff_ite]; intro i j
  have h1 : ((U : Matrix (Fin n) (Fin n) ℂ)ᴴ * (U : Matrix (Fin n) (Fin n) ℂ)) i j =
      if i = j then 1 else 0 := by rw [unitary_conj_mul U, Matrix.one_apply]
  rw [Matrix.mul_apply] at h1
  simpa [PiLp.inner_apply, RCLike.inner_apply, RCLike.star_def, conjTranspose_apply,
    col_apply, mul_comm] using h1

private def unitaryOfOrthonormal {n : ℕ} (v : Fin n → EuclideanSpace ℂ (Fin n))
    (hv : Orthonormal ℂ v) : unitaryGroup (Fin n) ℂ :=
  ⟨Matrix.of fun i j ↦ (v j).ofLp i, mem_unitaryGroup_of_orthonormal_cols _ hv⟩

private lemma unitaryOfOrthonormal_col {n : ℕ} (v : Fin n → EuclideanSpace ℂ (Fin n))
    (hv : Orthonormal ℂ v) (j : Fin n) :
    (unitaryOfOrthonormal v hv : Matrix (Fin n) (Fin n) ℂ).col j = (v j).ofLp := rfl

private lemma eq_mul_diagonal_mul_conjTranspose_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (U V : unitaryGroup (Fin n) ℂ) (d : Fin n → ℂ) :
    A = (U : Matrix (Fin n) (Fin n) ℂ) * diagonal d * (V : Matrix (Fin n) (Fin n) ℂ)ᴴ ↔
      ∀ j : Fin n, A *ᵥ (V : Matrix (Fin n) (Fin n) ℂ).col j =
        d j • (U : Matrix (Fin n) (Fin n) ℂ).col j := by
  have hVmul :
      A = (U : Matrix (Fin n) (Fin n) ℂ) * diagonal d * (V : Matrix (Fin n) (Fin n) ℂ)ᴴ ↔
        A * (V : Matrix (Fin n) (Fin n) ℂ) = (U : Matrix (Fin n) (Fin n) ℂ) * diagonal d := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [h, Matrix.mul_assoc, Matrix.mul_assoc, unitary_conj_mul V, Matrix.mul_one]
    · calc A = A * ((V : Matrix (Fin n) (Fin n) ℂ) * (V : Matrix (Fin n) (Fin n) ℂ)ᴴ) := by
            rw [unitary_mul_conj V, Matrix.mul_one]
        _ = (U : Matrix (Fin n) (Fin n) ℂ) * diagonal d * (V : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
            rw [← Matrix.mul_assoc, h]
  rw [hVmul]
  constructor
  · intro h j; ext i
    have hij := congr_fun₂ h i j; rw [Matrix.mul_apply, mul_diagonal] at hij
    simpa [mulVec, dotProduct, col_apply, mul_comm] using hij
  · intro h; ext i j
    have hij := congr_fun (h j) i; rw [Matrix.mul_apply, mul_diagonal]
    simpa [mulVec, dotProduct, col_apply, mul_comm] using hij

private lemma inner_hermitian_eigenvector_eq_zero {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) {μ₁ μ₂ : ℂ} (hne : μ₁ ≠ μ₂) {x y : EuclideanSpace ℂ (Fin n)}
    (hx : H *ᵥ x.ofLp = μ₁ • x.ofLp) (hy : H *ᵥ y.ofLp = μ₂ • y.ofLp) :
    ⟪x, y⟫_ℂ = 0 := by
  by_cases hx0 : x = 0
  · simp [hx0]
  · have hL : ⟪toEuclideanLin H x, y⟫_ℂ = star μ₁ * ⟪x, y⟫_ℂ := by
      have hx' : toEuclideanLin H x = μ₁ • x := congrArg (WithLp.toLp 2) hx
      rw [hx', inner_smul_left, starRingEnd_apply]
    have hR : ⟪toEuclideanLin H x, y⟫_ℂ = μ₂ * ⟪x, y⟫_ℂ := by
      rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint, hH.eq]
      have hy' : toEuclideanLin H y = μ₂ • y := congrArg (WithLp.toLp 2) hy
      rw [hy', inner_smul_right]
    have hμ₁_real : star μ₁ = μ₁ := by
      have hself : ⟪toEuclideanLin H x, x⟫_ℂ = ⟪x, toEuclideanLin H x⟫_ℂ := by
        rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint, hH.eq]
      have hx' : toEuclideanLin H x = μ₁ • x := congrArg (WithLp.toLp 2) hx
      rw [hx', inner_smul_left, inner_smul_right, starRingEnd_apply] at hself
      exact mul_right_cancel₀ (inner_self_ne_zero.mpr hx0) hself
    rw [hμ₁_real] at hL
    have hdiff : (μ₁ - μ₂) * ⟪x, y⟫_ℂ = 0 := by rw [sub_mul, ← hL, ← hR, sub_self]
    exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne)

private lemma mul_conjTranspose_mulVec_of_triplet {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    {u v : Fin m → ℂ} {σ : ℝ} (h : IsFullSingularTriplet A u v σ) :
    (A * Aᴴ) *ᵥ u = ((σ ^ 2 : ℝ) : ℂ) • u := by
  rw [← Matrix.mulVec_mulVec, h.2, Matrix.mulVec_smul, h.1.2.2.2, smul_smul,
    ← Complex.ofReal_mul, ← sq]

private lemma filter_antitone_mem_iff {n : ℕ} {S : Finset (Fin n)}
    (hdown : ∀ i j : Fin n, i ≤ j → j ∈ S → i ∈ S) (i : Fin n) :
    i ∈ S ↔ (i : ℕ) < S.card := by
  constructor
  · intro hi; by_contra hge; rw [not_lt] at hge
    have hcard := Finset.card_le_card (fun j hj ↦ hdown j i (Finset.mem_Iic.mp hj) hi)
    have hic : (Finset.Iic i).card = (i : ℕ) + 1 := by have h := Fin.card_Iic i; omega
    omega
  · intro hlt; by_contra hni
    have hcard := Finset.card_le_card (s := S) (t := Finset.Iio i)
      (fun j hj ↦ Finset.mem_Iio.mpr <| by by_contra hge; exact hni (hdown i j (not_lt.mp hge) hj))
    rw [Fin.card_Iio] at hcard; omega

private lemma exp_phase_mul_conj_phase (α : ℝ) :
    Complex.exp ((α : ℂ) * Complex.I) * Complex.exp (-(α : ℂ) * Complex.I) = 1 := by
  rw [← Complex.exp_add]; simp

private lemma star_exp_phase (α : ℝ) :
    star (Complex.exp ((α : ℂ) * Complex.I)) = Complex.exp (-(α : ℂ) * Complex.I) := by
  rw [RCLike.star_def, ← Complex.exp_conj]; simp [Complex.conj_I]

private lemma involSwapPerm_b1 {ν μ δ η : ℕ} (j : Fin ν) :
    involSwapPerm ν μ δ η (Sum.inl j) = Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) := rfl
private lemma involSwapPerm_b2 {ν μ δ η : ℕ} (j : Fin μ) : involSwapPerm ν μ δ η
    (Sum.inr (Sum.inl j)) = Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))) := rfl
private lemma involSwapPerm_b3 {ν μ δ η : ℕ} (i : Fin δ) :
    involSwapPerm ν μ δ η (Sum.inr (Sum.inr (Sum.inl i))) = Sum.inr (Sum.inr (Sum.inl i)) := rfl
private lemma involSwapPerm_b4 {ν μ δ η : ℕ} (j : Fin ν) :
    involSwapPerm ν μ δ η (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))) = Sum.inl j := rfl
private lemma involSwapPerm_b5 {ν μ δ η : ℕ} (j : Fin μ) : involSwapPerm ν μ δ η
    (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))) = Sum.inr (Sum.inl j) := rfl
private lemma involSwapPerm_b6 {ν μ δ η : ℕ} (i : Fin η) : involSwapPerm ν μ δ η
    (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))) =
      Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))) := rfl

private lemma involSigmaVec_b1 {ν μ δ η : ℕ} (s : Fin ν → ℝ) (j : Fin ν) :
    involSigmaVec (μ := μ) (δ := δ) (η := η) s (Sum.inl j) = s j := rfl
private lemma involSigmaVec_b2 {ν μ δ η : ℕ} (s : Fin ν → ℝ) (j : Fin μ) :
    involSigmaVec (μ := μ) (δ := δ) (η := η) s (Sum.inr (Sum.inl j)) = 1 := rfl
private lemma involSigmaVec_b3 {ν μ δ η : ℕ} (s : Fin ν → ℝ) (i : Fin δ) :
    involSigmaVec (μ := μ) (δ := δ) (η := η) s (Sum.inr (Sum.inr (Sum.inl i))) = 1 := rfl
private lemma involSigmaVec_b4 {ν μ δ η : ℕ} (s : Fin ν → ℝ) (j : Fin ν) :
    involSigmaVec (μ := μ) (δ := δ) (η := η) s
      (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))) = (s j)⁻¹ := rfl
private lemma involSigmaVec_b5 {ν μ δ η : ℕ} (s : Fin ν → ℝ) (j : Fin μ) :
    involSigmaVec (μ := μ) (δ := δ) (η := η) s
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))) = 1 := rfl
private lemma involSigmaVec_b6 {ν μ δ η : ℕ} (s : Fin ν → ℝ) (i : Fin η) :
    involSigmaVec (μ := μ) (δ := δ) (η := η) s
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))) = 1 := rfl

private lemma involSwapPerm_involutive (ν μ δ η : ℕ) (x : _) :
    involSwapPerm ν μ δ η (involSwapPerm ν μ δ η x) = x := by
  rcases x with i | (i | (i | (i | (i | i)))) <;>
    simp only [involSwapPerm_b1, involSwapPerm_b2, involSwapPerm_b3,
      involSwapPerm_b4, involSwapPerm_b5, involSwapPerm_b6]

end PrivateHelpers

/-! ### 1. Theorem 7: Canonical SVD of Coninvolutory Matrices -/

section CanonicalSVD

/-- Blockwise full singular-triplet and column-conjugation conditions across all six blocks of
the canonical coninvolutory SVD (Theorem 7). -/
def IsConinvolutoryCanonicalTriplets {n ν μ δ η : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    (A : Matrix (Fin n) (Fin n) ℂ) (U V : unitaryGroup (Fin n) ℂ)
    (s : Fin ν → ℝ) (α₁ : Fin δ → ℝ) (α₂ : Fin η → ℝ) : Prop :=
  let e := involBlockEquiv ν μ δ η h
  let Umat : Matrix (Fin n) (Fin n) ℂ := U
  let Vmat : Matrix (Fin n) (Fin n) ℂ := V
  (∀ j : Fin ν,
    IsFullSingularTriplet A (Umat.col (e (Sum.inl j))) (Vmat.col (e (Sum.inl j))) (s j) ∧
    IsFullSingularTriplet A (star (Vmat.col (e (Sum.inl j))))
      (star (Umat.col (e (Sum.inl j)))) ((s j)⁻¹) ∧
    Umat.col (e (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))) =
      star (Vmat.col (e (Sum.inl j))) ∧
    Vmat.col (e (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))) =
      star (Umat.col (e (Sum.inl j)))) ∧
  (∀ j : Fin μ,
    IsFullSingularTriplet A (Umat.col (e (Sum.inr (Sum.inl j))))
      (Vmat.col (e (Sum.inr (Sum.inl j)))) 1 ∧
    IsFullSingularTriplet A (star (Vmat.col (e (Sum.inr (Sum.inl j)))))
      (star (Umat.col (e (Sum.inr (Sum.inl j))))) 1 ∧
    Umat.col (e (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))))) =
      star (Vmat.col (e (Sum.inr (Sum.inl j)))) ∧
    Vmat.col (e (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))))) =
      star (Umat.col (e (Sum.inr (Sum.inl j))))) ∧
  (∀ i : Fin δ,
    Vmat.col (e (Sum.inr (Sum.inr (Sum.inl i)))) =
      Complex.exp ((α₁ i : ℂ) * Complex.I) •
        star (Umat.col (e (Sum.inr (Sum.inr (Sum.inl i))))) ∧
    IsFullSingularTriplet A (Umat.col (e (Sum.inr (Sum.inr (Sum.inl i)))))
      (Complex.exp ((α₁ i : ℂ) * Complex.I) •
        star (Umat.col (e (Sum.inr (Sum.inr (Sum.inl i)))))) 1) ∧
  (∀ i : Fin η,
    Vmat.col (e (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))))) =
      Complex.exp ((α₂ i : ℂ) * Complex.I) •
        star (Umat.col (e (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))))) ∧
    IsFullSingularTriplet A
      (Umat.col (e (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))))))
      (Complex.exp ((α₂ i : ℂ) * Complex.I) •
        star (Umat.col (e (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))))))) 1)

/-- Definitional expansion of `IsConinvolutoryCanonicalTriplets`. -/
theorem isConinvolutoryCanonicalTriplets_def {n ν μ δ η : ℕ}
    (h : ν + μ + δ + (ν + μ + η) = n) (A : Matrix (Fin n) (Fin n) ℂ)
    (U V : unitaryGroup (Fin n) ℂ) (s : Fin ν → ℝ) (α₁ : Fin δ → ℝ) (α₂ : Fin η → ℝ) :
    IsConinvolutoryCanonicalTriplets h A U V s α₁ α₂ =
      (let e := involBlockEquiv ν μ δ η h
       let Umat : Matrix (Fin n) (Fin n) ℂ := U
       let Vmat : Matrix (Fin n) (Fin n) ℂ := V
       (∀ j : Fin ν,
         IsFullSingularTriplet A (Umat.col (e (Sum.inl j))) (Vmat.col (e (Sum.inl j))) (s j) ∧
         IsFullSingularTriplet A (star (Vmat.col (e (Sum.inl j))))
           (star (Umat.col (e (Sum.inl j)))) ((s j)⁻¹) ∧
         Umat.col (e (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))) =
           star (Vmat.col (e (Sum.inl j))) ∧
         Vmat.col (e (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))) =
           star (Umat.col (e (Sum.inl j)))) ∧
       (∀ j : Fin μ,
         IsFullSingularTriplet A (Umat.col (e (Sum.inr (Sum.inl j))))
           (Vmat.col (e (Sum.inr (Sum.inl j)))) 1 ∧
         IsFullSingularTriplet A (star (Vmat.col (e (Sum.inr (Sum.inl j)))))
           (star (Umat.col (e (Sum.inr (Sum.inl j))))) 1 ∧
         Umat.col (e (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))))) =
           star (Vmat.col (e (Sum.inr (Sum.inl j)))) ∧
         Vmat.col (e (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))))) =
           star (Umat.col (e (Sum.inr (Sum.inl j))))) ∧
       (∀ i : Fin δ,
         Vmat.col (e (Sum.inr (Sum.inr (Sum.inl i)))) =
           Complex.exp ((α₁ i : ℂ) * Complex.I) •
             star (Umat.col (e (Sum.inr (Sum.inr (Sum.inl i))))) ∧
         IsFullSingularTriplet A (Umat.col (e (Sum.inr (Sum.inr (Sum.inl i)))))
           (Complex.exp ((α₁ i : ℂ) * Complex.I) •
             star (Umat.col (e (Sum.inr (Sum.inr (Sum.inl i)))))) 1) ∧
       (∀ i : Fin η,
         Vmat.col (e (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))))) =
           Complex.exp ((α₂ i : ℂ) * Complex.I) •
             star (Umat.col (e (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))))) ∧
         IsFullSingularTriplet A
           (Umat.col (e (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))))))
           (Complex.exp ((α₂ i : ℂ) * Complex.I) •
             star (Umat.col (e (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))))))) 1)) := by
  rfl

/-- Characterization of `IsConinvolutoryCanonicalTriplets`. -/
@[simp, grind =] theorem isConinvolutoryCanonicalTriplets_iff {n ν μ δ η : ℕ}
    (h : ν + μ + δ + (ν + μ + η) = n) (A : Matrix (Fin n) (Fin n) ℂ)
    (U V : unitaryGroup (Fin n) ℂ) (s : Fin ν → ℝ) (α₁ : Fin δ → ℝ) (α₂ : Fin η → ℝ) :
    IsConinvolutoryCanonicalTriplets h A U V s α₁ α₂ ↔
      (let e := involBlockEquiv ν μ δ η h
       let Umat : Matrix (Fin n) (Fin n) ℂ := U
       let Vmat : Matrix (Fin n) (Fin n) ℂ := V
       (∀ j : Fin ν,
         IsFullSingularTriplet A (Umat.col (e (Sum.inl j))) (Vmat.col (e (Sum.inl j))) (s j) ∧
         IsFullSingularTriplet A (star (Vmat.col (e (Sum.inl j))))
           (star (Umat.col (e (Sum.inl j)))) ((s j)⁻¹) ∧
         Umat.col (e (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))) =
           star (Vmat.col (e (Sum.inl j))) ∧
         Vmat.col (e (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))) =
           star (Umat.col (e (Sum.inl j)))) ∧
       (∀ j : Fin μ,
         IsFullSingularTriplet A (Umat.col (e (Sum.inr (Sum.inl j))))
           (Vmat.col (e (Sum.inr (Sum.inl j)))) 1 ∧
         IsFullSingularTriplet A (star (Vmat.col (e (Sum.inr (Sum.inl j)))))
           (star (Umat.col (e (Sum.inr (Sum.inl j))))) 1 ∧
         Umat.col (e (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))))) =
           star (Vmat.col (e (Sum.inr (Sum.inl j)))) ∧
         Vmat.col (e (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))))) =
           star (Umat.col (e (Sum.inr (Sum.inl j))))) ∧
       (∀ i : Fin δ,
         Vmat.col (e (Sum.inr (Sum.inr (Sum.inl i)))) =
           Complex.exp ((α₁ i : ℂ) * Complex.I) •
             star (Umat.col (e (Sum.inr (Sum.inr (Sum.inl i))))) ∧
         IsFullSingularTriplet A (Umat.col (e (Sum.inr (Sum.inr (Sum.inl i)))))
           (Complex.exp ((α₁ i : ℂ) * Complex.I) •
             star (Umat.col (e (Sum.inr (Sum.inr (Sum.inl i)))))) 1) ∧
       (∀ i : Fin η,
         Vmat.col (e (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))))) =
           Complex.exp ((α₂ i : ℂ) * Complex.I) •
             star (Umat.col (e (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))))) ∧
         IsFullSingularTriplet A
           (Umat.col (e (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))))))
           (Complex.exp ((α₂ i : ℂ) * Complex.I) •
             star (Umat.col (e (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))))))) 1)) := by
  rfl

/-- From any canonical coninvolutory SVD `U = \overline{V} * coninvolT ...` and
`A = U * coninvolSigma ... * Vᴴ`, extracts `IsConinvolutoryCanonicalTriplets`. -/
theorem coninvolCanonicalSVD_triplets {n ν μ δ η : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    {A : Matrix (Fin n) (Fin n) ℂ} {U V : unitaryGroup (Fin n) ℂ}
    {s : Fin ν → ℝ} (hs : ∀ j, 0 ≤ s j) (α₁ : Fin δ → ℝ) (α₂ : Fin η → ℝ)
    (hUV : (U : Matrix (Fin n) (Fin n) ℂ) =
      (V : Matrix (Fin n) (Fin n) ℂ).map (starRingEnd ℂ) * coninvolT ν μ δ η h α₁ α₂)
    (hA : A = (U : Matrix (Fin n) (Fin n) ℂ) * coninvolSigma ν μ δ η h s *
      (V : Matrix (Fin n) (Fin n) ℂ)ᴴ) :
    IsConinvolutoryCanonicalTriplets h A U V s α₁ α₂ := by
  let e := involBlockEquiv ν μ δ η h
  let Umat : Matrix (Fin n) (Fin n) ℂ := U
  let Vmat : Matrix (Fin n) (Fin n) ℂ := V
  have hsig_nn : ∀ i : Fin n, 0 ≤ involSigmaVec s (e.symm i) := by
    intro i; rcases e.symm i with j | (j | (j | (j | (j | j))))
    · rw [involSigmaVec_b1]; exact hs j
    · rw [involSigmaVec_b2]; exact zero_le_one
    · rw [involSigmaVec_b3]; exact zero_le_one
    · rw [involSigmaVec_b4]; exact inv_nonneg.mpr (hs j)
    · rw [involSigmaVec_b5]; exact zero_le_one
    · rw [involSigmaVec_b6]; exact zero_le_one
  have hcol_U : ∀ x, Umat.col (e x) =
      coninvolPhaseVec (ν := ν) (μ := μ) α₁ α₂ x •
        star (Vmat.col (e (involSwapPerm ν μ δ η x))) := by
    intro x; ext r
    have h1 := congr_fun₂ hUV r (e x)
    change Umat r (e x) = (Vmat.map (starRingEnd ℂ) * coninvolT ν μ δ η h α₁ α₂) r (e x) at h1
    rw [Matrix.mul_apply, ← e.sum_comp, Finset.sum_eq_single (involSwapPerm ν μ δ η x)] at h1
    · have hsw : involSwapPerm ν μ δ η (involSwapPerm ν μ δ η x) = x :=
        involSwapPerm_involutive ν μ δ η x
      have hsg : coninvolPhaseVec (ν := ν) (μ := μ) α₁ α₂ (involSwapPerm ν μ δ η x) =
          coninvolPhaseVec α₁ α₂ x := coninvolPhaseVec_swap α₁ α₂ x
      rw [coninvolT_def, reindex_apply, submatrix_apply, e.symm_apply_apply, e.symm_apply_apply,
        coninvolTBlock_apply] at h1
      simp only [hsw, ↓reduceIte, hsg, map_apply] at h1
      simpa [col_apply, mul_comm] using h1
    · intro z _ hz
      have hne : involSwapPerm ν μ δ η z ≠ x := fun hzx ↦ hz (by
        have := congrArg (involSwapPerm ν μ δ η) hzx; rwa [involSwapPerm_involutive] at this)
      rw [coninvolT_def, reindex_apply, submatrix_apply, e.symm_apply_apply, e.symm_apply_apply,
        coninvolTBlock_apply]
      simp [hne]
    · intro hnu; exact absurd (Finset.mem_univ _) hnu
  have hU_b4 (j : Fin ν) :
      Umat.col (e (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))) = star (Vmat.col (e (Sum.inl j))) := by
    have h1 := hcol_U (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))
    rw [involSwapPerm_b4, coninvolPhaseVec_b4, one_smul] at h1; exact h1
  have hV_b4 (j : Fin ν) :
      Vmat.col (e (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))) = star (Umat.col (e (Sum.inl j))) := by
    have h1 := congrArg star (hcol_U (Sum.inl j))
    rw [involSwapPerm_b1, coninvolPhaseVec_b1, one_smul, star_star] at h1; exact h1.symm
  have hU_b5 (j : Fin μ) :
      Umat.col (e (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))))) =
        star (Vmat.col (e (Sum.inr (Sum.inl j)))) := by
    have h1 := hcol_U (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))))
    rw [involSwapPerm_b5, coninvolPhaseVec_b5, one_smul] at h1; exact h1
  have hV_b5 (j : Fin μ) :
      Vmat.col (e (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))))) =
        star (Umat.col (e (Sum.inr (Sum.inl j)))) := by
    have h1 := congrArg star (hcol_U (Sum.inr (Sum.inl j)))
    rw [involSwapPerm_b2, coninvolPhaseVec_b2, one_smul, star_star] at h1; exact h1.symm
  have hV_b3 (i : Fin δ) :
      Vmat.col (e (Sum.inr (Sum.inr (Sum.inl i)))) =
        Complex.exp ((α₁ i : ℂ) * Complex.I) •
          star (Umat.col (e (Sum.inr (Sum.inr (Sum.inl i))))) := by
    have h1 := congrArg star (hcol_U (Sum.inr (Sum.inr (Sum.inl i))))
    rw [involSwapPerm_b3, coninvolPhaseVec_b3, star_smul, star_exp_phase, star_star] at h1
    rw [h1, smul_smul, exp_phase_mul_conj_phase, one_smul]
  have hV_b6 (i : Fin η) :
      Vmat.col (e (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))))) =
        Complex.exp ((α₂ i : ℂ) * Complex.I) •
          star (Umat.col (e (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))))) := by
    have h1 := congrArg star (hcol_U (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))))
    rw [involSwapPerm_b6, coninvolPhaseVec_b6, star_smul, star_exp_phase, star_star] at h1
    rw [h1, smul_smul, exp_phase_mul_conj_phase, one_smul]
  rw [isConinvolutoryCanonicalTriplets_iff]
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · have ht1 := IsFullSingularTriplet.of_svd hsig_nn hA (e (Sum.inl j))
    have ht2 := IsFullSingularTriplet.of_svd hsig_nn hA
      (e (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))))
    rw [e.symm_apply_apply, involSigmaVec_b1] at ht1
    rw [e.symm_apply_apply, involSigmaVec_b4, hU_b4 j, hV_b4 j] at ht2
    exact ⟨ht1, ht2, hU_b4 j, hV_b4 j⟩
  · have ht1 := IsFullSingularTriplet.of_svd hsig_nn hA (e (Sum.inr (Sum.inl j)))
    have ht2 := IsFullSingularTriplet.of_svd hsig_nn hA
      (e (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))))
    rw [e.symm_apply_apply, involSigmaVec_b2] at ht1
    rw [e.symm_apply_apply, involSigmaVec_b5, hU_b5 j, hV_b5 j] at ht2
    exact ⟨ht1, ht2, hU_b5 j, hV_b5 j⟩
  · have ht := IsFullSingularTriplet.of_svd hsig_nn hA (e (Sum.inr (Sum.inr (Sum.inl i))))
    rw [e.symm_apply_apply, involSigmaVec_b3, hV_b3 i] at ht
    exact ⟨hV_b3 i, ht⟩
  · have ht := IsFullSingularTriplet.of_svd hsig_nn hA
      (e (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))))
    rw [e.symm_apply_apply, involSigmaVec_b6, hV_b6 i] at ht
    exact ⟨hV_b6 i, ht⟩

private lemma exists_coninvolutory_v1_block_frame {n μ δ η : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsConinvolutory A)
    (hsum : 2 * μ + δ + η = Module.finrank ℂ ↥(coninvolV1 A)) :
    ∃ (uMid : Fin μ ⊕ Fin δ ⊕ Fin μ ⊕ Fin η → EuclideanSpace ℂ (Fin n))
      (vMid : Fin μ ⊕ Fin δ ⊕ Fin μ ⊕ Fin η → EuclideanSpace ℂ (Fin n)),
      (∀ p, uMid p ∈ coninvolV1 A) ∧
      Orthonormal ℂ uMid ∧
      (∀ p, vMid p = WithLp.toLp 2 (star (uMid (match p with
        | Sum.inl j => Sum.inr (Sum.inr (Sum.inl j))
        | Sum.inr (Sum.inl i) => Sum.inr (Sum.inl i)
        | Sum.inr (Sum.inr (Sum.inl j)) => Sum.inl j
        | Sum.inr (Sum.inr (Sum.inr i)) => Sum.inr (Sum.inr (Sum.inr i)))).ofLp)) ∧
      (∀ p, A *ᵥ (vMid p).ofLp = (uMid p).ofLp) := by
  let k₁ := Module.finrank ℂ ↥(coninvolV1 A)
  obtain ⟨bV1, hbV1_fix⟩ := hA.exists_orthonormalBasis_coninvolV1_fixed
  let b : Fin k₁ → EuclideanSpace ℂ (Fin n) := fun r ↦ (bV1 r : EuclideanSpace ℂ (Fin n))
  have hb_mem (r : Fin k₁) : b r ∈ coninvolV1 A := (bV1 r).2
  have hb_ortho : Orthonormal ℂ b := by
    rw [orthonormal_iff_ite]; intro i j
    simpa [b, Submodule.coe_inner] using orthonormal_iff_ite.mp bV1.orthonormal i j
  have hb_inner {a b' : Fin k₁} (hne : a ≠ b') : ⟪b a, b b'⟫_ℂ = 0 := by
    rw [orthonormal_iff_ite.mp hb_ortho, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hne)]
  have hb_self (a : Fin k₁) : ⟪b a, b a⟫_ℂ = 1 := by
    simpa using orthonormal_iff_ite.mp hb_ortho a a
  have hb_mul (r : Fin k₁) : A *ᵥ star (b r).ofLp = (b r).ofLp := by
    have h1 := hA.mulVec_star_of_mem_coninvolV1 (hb_mem r); rwa [hbV1_fix r] at h1
  let r2Inv : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  have hr2_csq : (starRingEnd ℂ) r2Inv * r2Inv = (2 : ℂ)⁻¹ := by
    have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    simp only [r2Inv, Complex.conj_ofReal, ← Complex.ofReal_mul, h2]; push_cast; rfl
  let idx (p : Fin μ ⊕ Fin δ ⊕ Fin μ ⊕ Fin η) : Fin k₁ × Fin k₁ := match p with
    | Sum.inl j => (⟨2 * j, by omega⟩, ⟨2 * j + 1, by omega⟩)
    | Sum.inr (Sum.inl i) => (⟨2 * μ + i, by omega⟩, ⟨2 * μ + i, by omega⟩)
    | Sum.inr (Sum.inr (Sum.inl j)) => (⟨2 * j, by omega⟩, ⟨2 * j + 1, by omega⟩)
    | Sum.inr (Sum.inr (Sum.inr i)) => (⟨2 * μ + δ + i, by omega⟩, ⟨2 * μ + δ + i, by omega⟩)
  let c₁ : Fin μ ⊕ Fin δ ⊕ Fin μ ⊕ Fin η → ℂ
    | Sum.inl _ => r2Inv
    | Sum.inr (Sum.inl _) => 1
    | Sum.inr (Sum.inr (Sum.inl _)) => r2Inv
    | Sum.inr (Sum.inr (Sum.inr _)) => 1
  let c₂ : Fin μ ⊕ Fin δ ⊕ Fin μ ⊕ Fin η → ℂ
    | Sum.inl _ => r2Inv * Complex.I
    | Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inr (Sum.inl _)) => -(r2Inv * Complex.I)
    | Sum.inr (Sum.inr (Sum.inr _)) => 0
  let uMid : Fin μ ⊕ Fin δ ⊕ Fin μ ⊕ Fin η → EuclideanSpace ℂ (Fin n) := fun p ↦
    c₁ p • b (idx p).1 + c₂ p • b (idx p).2
  have huMid_mem (p) : uMid p ∈ coninvolV1 A :=
    (coninvolV1 A).add_mem ((coninvolV1 A).smul_mem _ (hb_mem _))
      ((coninvolV1 A).smul_mem _ (hb_mem _))
  have hdisj_idx : ∀ p q, p ≠ q →
      (idx p).1 ≠ (idx q).1 ∧ (idx p).1 ≠ (idx q).2 ∧
      (idx p).2 ≠ (idx q).1 ∧ (idx p).2 ≠ (idx q).2 ∨
      ∃ j : Fin μ, (p = Sum.inl j ∧ q = Sum.inr (Sum.inr (Sum.inl j))) ∨
        (p = Sum.inr (Sum.inr (Sum.inl j)) ∧ q = Sum.inl j) := by
    intro p q hpq
    rcases p with j | (i | (j | i)) <;> rcases q with j' | (i' | (j' | i'))
    · left; have hj : (j : ℕ) ≠ j' := fun h0 ↦ hpq (congrArg Sum.inl (Fin.ext h0))
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h0 <;> have := congrArg Fin.val h0 <;>
        dsimp [idx] at this <;> omega
    · left; refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h0 <;> have := congrArg Fin.val h0 <;>
        dsimp [idx] at this <;> omega
    · by_cases hj : j = j'
      · subst hj; exact Or.inr ⟨j, Or.inl ⟨rfl, rfl⟩⟩
      · left; have hjn : (j : ℕ) ≠ j' := fun h0 ↦ hj (Fin.ext h0)
        refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h0 <;> have := congrArg Fin.val h0 <;>
          dsimp [idx] at this <;> omega
    · left; refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h0 <;> have := congrArg Fin.val h0 <;>
        dsimp [idx] at this <;> omega
    · left; refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h0 <;> have := congrArg Fin.val h0 <;>
        dsimp [idx] at this <;> omega
    · left; have hi : (i : ℕ) ≠ i' := fun h0 ↦ hpq (congrArg (Sum.inr ∘ Sum.inl) (Fin.ext h0))
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h0 <;> have := congrArg Fin.val h0 <;>
        dsimp [idx] at this <;> omega
    · left; refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h0 <;> have := congrArg Fin.val h0 <;>
        dsimp [idx] at this <;> omega
    · left; refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h0 <;> have := congrArg Fin.val h0 <;>
        dsimp [idx] at this <;> omega
    · by_cases hj : j = j'
      · subst hj; exact Or.inr ⟨j, Or.inr ⟨rfl, rfl⟩⟩
      · left; have hjn : (j : ℕ) ≠ j' := fun h0 ↦ hj (Fin.ext h0)
        refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h0 <;> have := congrArg Fin.val h0 <;>
          dsimp [idx] at this <;> omega
    · left; refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h0 <;> have := congrArg Fin.val h0 <;>
        dsimp [idx] at this <;> omega
    · left; have hj : (j : ℕ) ≠ j' := fun h0 ↦
        hpq (congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inl) (Fin.ext h0))
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h0 <;> have := congrArg Fin.val h0 <;>
        dsimp [idx] at this <;> omega
    · left; refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h0 <;> have := congrArg Fin.val h0 <;>
        dsimp [idx] at this <;> omega
    · left; refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h0 <;> have := congrArg Fin.val h0 <;>
        dsimp [idx] at this <;> omega
    · left; refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h0 <;> have := congrArg Fin.val h0 <;>
        dsimp [idx] at this <;> omega
    · left; refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h0 <;> have := congrArg Fin.val h0 <;>
        dsimp [idx] at this <;> omega
    · left; have hi : (i : ℕ) ≠ i' := fun h0 ↦
        hpq (congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inr) (Fin.ext h0))
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h0 <;> have := congrArg Fin.val h0 <;>
        dsimp [idx] at this <;> omega
  have hlin (a₁ a₂ b₁ b₂ : ℂ) (x₁ x₂ y₁ y₂ : Fin k₁) :
      ⟪a₁ • b x₁ + a₂ • b x₂, b₁ • b y₁ + b₂ • b y₂⟫_ℂ =
        (starRingEnd ℂ) a₁ * b₁ * ⟪b x₁, b y₁⟫_ℂ + (starRingEnd ℂ) a₁ * b₂ * ⟪b x₁, b y₂⟫_ℂ +
        (starRingEnd ℂ) a₂ * b₁ * ⟪b x₂, b y₁⟫_ℂ + (starRingEnd ℂ) a₂ * b₂ * ⟪b x₂, b y₂⟫_ℂ := by
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right]; ring
  have hne_pair (j : Fin μ) : (⟨2 * (j : ℕ), by omega⟩ : Fin k₁) ≠ ⟨2 * j + 1, by omega⟩ := by
    intro h0; have := congrArg Fin.val h0; dsimp at this; omega
  have huMid_ortho : Orthonormal ℂ uMid := by
    rw [orthonormal_iff_ite]; intro p q
    by_cases hpq : p = q
    · subst hpq; simp only [↓reduceIte, uMid, hlin]
      rcases p with j | (i | (j | i))
      · simp only [idx, c₁, c₂, hb_self, hb_inner (hne_pair j), hb_inner (hne_pair j).symm,
          map_mul, Complex.conj_I, mul_zero, add_zero]
        calc (starRingEnd ℂ) r2Inv * r2Inv * 1 +
              (starRingEnd ℂ) r2Inv * -Complex.I * (r2Inv * Complex.I) * 1
            = (starRingEnd ℂ) r2Inv * r2Inv * (1 - Complex.I * Complex.I) := by ring
          _ = 1 := by rw [hr2_csq, Complex.I_mul_I]; norm_num
      · simp only [idx, c₁, c₂, hb_self, map_one, map_zero, zero_mul, mul_zero, add_zero, one_mul]
      · simp only [idx, c₁, c₂, hb_self, hb_inner (hne_pair j), hb_inner (hne_pair j).symm,
          map_neg, map_mul, Complex.conj_I, mul_zero, add_zero]
        calc (starRingEnd ℂ) r2Inv * r2Inv * 1 +
              -((starRingEnd ℂ) r2Inv * -Complex.I) * -(r2Inv * Complex.I) * 1
            = (starRingEnd ℂ) r2Inv * r2Inv * (1 - Complex.I * Complex.I) := by ring
          _ = 1 := by rw [hr2_csq, Complex.I_mul_I]; norm_num
      · simp only [idx, c₁, c₂, hb_self, map_one, map_zero, zero_mul, mul_zero, add_zero, one_mul]
    · rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hpq)]; simp only [uMid, hlin]
      rcases hdisj_idx p q hpq with ⟨h11, h12, h21, h22⟩ | ⟨j, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · simp only [hb_inner h11, hb_inner h12, hb_inner h21, hb_inner h22, mul_zero, add_zero]
      · simp only [idx, c₁, c₂, hb_self, hb_inner (hne_pair j), hb_inner (hne_pair j).symm,
          map_mul, Complex.conj_I, mul_zero, add_zero]
        calc (starRingEnd ℂ) r2Inv * r2Inv * 1 +
              (starRingEnd ℂ) r2Inv * -Complex.I * -(r2Inv * Complex.I) * 1
            = (starRingEnd ℂ) r2Inv * r2Inv * (1 + Complex.I * Complex.I) := by ring
          _ = 0 := by rw [Complex.I_mul_I]; ring
      · simp only [idx, c₁, c₂, hb_self, hb_inner (hne_pair j), hb_inner (hne_pair j).symm,
          map_neg, map_mul, Complex.conj_I, mul_zero, add_zero]
        calc (starRingEnd ℂ) r2Inv * r2Inv * 1 +
              -((starRingEnd ℂ) r2Inv * -Complex.I) * (r2Inv * Complex.I) * 1
            = (starRingEnd ℂ) r2Inv * r2Inv * (1 + Complex.I * Complex.I) := by ring
          _ = 0 := by rw [Complex.I_mul_I]; ring
  let sw : Fin μ ⊕ Fin δ ⊕ Fin μ ⊕ Fin η → Fin μ ⊕ Fin δ ⊕ Fin μ ⊕ Fin η
    | Sum.inl j => Sum.inr (Sum.inr (Sum.inl j))
    | Sum.inr (Sum.inl i) => Sum.inr (Sum.inl i)
    | Sum.inr (Sum.inr (Sum.inl j)) => Sum.inl j
    | Sum.inr (Sum.inr (Sum.inr i)) => Sum.inr (Sum.inr (Sum.inr i))
  let vMid : Fin μ ⊕ Fin δ ⊕ Fin μ ⊕ Fin η → EuclideanSpace ℂ (Fin n) := fun p ↦
    WithLp.toLp 2 (star (uMid (sw p)).ofLp)
  refine ⟨uMid, vMid, huMid_mem, huMid_ortho, fun _ ↦ rfl, fun p ↦ ?_⟩
  rcases p with j | (i | (j | i))
  · simp [vMid, sw, uMid, idx, c₁, c₂, r2Inv, star_add, star_smul, Complex.conj_I,
      Matrix.mulVec_add, Matrix.mulVec_smul, hb_mul]
  · simp [vMid, sw, uMid, idx, c₁, c₂, hb_mul]
  · simp [vMid, sw, uMid, idx, c₁, c₂, r2Inv, star_add, star_smul, Complex.conj_I,
      Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_neg, hb_mul]
  · simp [vMid, sw, uMid, idx, c₁, c₂, hb_mul]

/-- **Theorem 7 (Parameterized paired-`1` form)**:
for any coninvolutory matrix `A : Matrix (Fin n) (Fin n) ℂ` and any `μ` with
`2 * μ ≤ Module.finrank ℂ ↥(LinearMap.ker (toEuclideanLin (A * Aᴴ - 1)))`, there exists a
canonical SVD `A = U * coninvolSigma ν μ δ η h s * Vᴴ` with `U = \overline{V} * coninvolT ...`,
`A = \overline{V} * coninvolTSigma ... * Vᴴ`, `A = \overline{Z} * coninvolT ... * Z⁻¹`,
`δ = η` if `Even n` and `δ = η + 1` if `Odd n`, phases `α₁, α₂` in `[0, 2 * π]`, and
`IsConinvolutoryCanonicalTriplets`. -/
theorem exists_coninvolutory_canonical_svd_with_pairs {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsConinvolutory A) (μ : ℕ)
    (hμ : 2 * μ ≤ Module.finrank ℂ ↥(LinearMap.ker (toEuclideanLin (A * Aᴴ - 1)))) :
    let ν := (Finset.univ.filter fun i : Fin n ↦ 1 < (toEuclideanLin A).singularValues i).card
    ∃ (δ η : ℕ) (h : ν + μ + δ + (ν + μ + η) = n)
      (s : Fin ν → ℝ) (α₁ : Fin δ → ℝ) (α₂ : Fin η → ℝ) (U V : unitaryGroup (Fin n) ℂ),
      ((Even n → δ = η) ∧ (Odd n → δ = η + 1) ∧ δ = η + n % 2) ∧
      Antitone s ∧ (∀ j, 1 < s j) ∧
      (∀ i, α₁ i ∈ Set.Icc 0 (2 * Real.pi)) ∧ (∀ i, α₂ i ∈ Set.Icc 0 (2 * Real.pi)) ∧
      (U : Matrix (Fin n) (Fin n) ℂ) =
        (V : Matrix (Fin n) (Fin n) ℂ).map (starRingEnd ℂ) * coninvolT ν μ δ η h α₁ α₂ ∧
      A = (U : Matrix (Fin n) (Fin n) ℂ) * coninvolSigma ν μ δ η h s *
        (V : Matrix (Fin n) (Fin n) ℂ)ᴴ ∧
      A = (V : Matrix (Fin n) (Fin n) ℂ).map (starRingEnd ℂ) *
        coninvolTSigma ν μ δ η h s α₁ α₂ * (V : Matrix (Fin n) (Fin n) ℂ)ᴴ ∧
      A = (coninvolZ ν μ δ η h V s).map (starRingEnd ℂ) * coninvolT ν μ δ η h α₁ α₂ *
        (coninvolZ ν μ δ η h V s)⁻¹ ∧
      IsConinvolutoryCanonicalTriplets h A U V s α₁ α₂ := by
  classical
  intro ν
  obtain ⟨U₀, V₀, σ, hσ_nonneg, hσ_anti, hA₀⟩ := exists_ordered_svd A
  have hσ_eq : ∀ i : Fin n, (toEuclideanLin A).singularValues i = σ i :=
    singularValues_eq_of_ordered_svd hσ_nonneg hσ_anti hA₀
  have hσ_pos : ∀ i : Fin n, 0 < σ i := fun i ↦ hσ_eq i ▸ hA.singularValue_pos i
  have hσ_rev : ∀ i : Fin n, σ (Fin.rev i) = (σ i)⁻¹ := fun i ↦ by
    rw [← hσ_eq, ← hσ_eq]; exact hA.singularValue_rev_eq_inv i
  let Sgt : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ 1 < σ i
  have hSgt_card : Sgt.card = ν := by simp only [Sgt, ν, hσ_eq]
  have hSgt_mem : ∀ i : Fin n, 1 < σ i ↔ (i : ℕ) < ν := by
    intro i
    have hdown : ∀ a b : Fin n, a ≤ b → b ∈ Sgt → a ∈ Sgt := fun a b hab hb ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ a,
        lt_of_lt_of_le (Finset.mem_filter.mp hb).2 (hσ_anti hab)⟩
    simpa [Sgt, hSgt_card] using filter_antitone_mem_iff hdown i
  have hlt_card : (Finset.univ.filter fun i : Fin n ↦ σ i < 1).card = ν := by
    rw [← hSgt_card]
    refine Finset.card_bij (fun i _ ↦ Fin.rev i)
      (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [hσ_rev]; exact (one_lt_inv₀ (hσ_pos i)).mpr (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ _ _ h ↦ Fin.rev_injective h)
      (fun j hj ↦ ⟨Fin.rev j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [hσ_rev]; exact inv_lt_one_of_one_lt₀ (Finset.mem_filter.mp hj).2⟩, Fin.rev_rev j⟩)
  have hdisj_gt_lt : Disjoint Sgt (Finset.univ.filter fun i : Fin n ↦ σ i < 1) := by
    rw [Finset.disjoint_filter]; intro i _ h1 h2; linarith
  have h2ν : 2 * ν ≤ n := by
    have hle := Finset.card_le_univ (Sgt ∪ Finset.univ.filter fun i : Fin n ↦ σ i < 1)
    rw [Finset.card_union_of_disjoint hdisj_gt_lt, hSgt_card, hlt_card, Fintype.card_fin] at hle
    omega
  let u₀ : Fin n → EuclideanSpace ℂ (Fin n) := fun i ↦
    WithLp.toLp 2 ((U₀ : Matrix (Fin n) (Fin n) ℂ).col i)
  let v₀ : Fin n → EuclideanSpace ℂ (Fin n) := fun i ↦
    WithLp.toLp 2 ((V₀ : Matrix (Fin n) (Fin n) ℂ).col i)
  have hu₀_ortho : Orthonormal ℂ u₀ := unitary_cols_orthonormal U₀
  have hv₀_ortho : Orthonormal ℂ v₀ := unitary_cols_orthonormal V₀
  have hu₀_span : Submodule.span ℂ (Set.range u₀) = ⊤ :=
    Submodule.eq_top_of_finrank_eq <| by
      rw [finrank_span_eq_card hu₀_ortho.linearIndependent, Fintype.card_fin,
        finrank_euclideanSpace_fin]
  let b₀ : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)) :=
    OrthonormalBasis.mk hu₀_ortho (le_of_eq hu₀_span.symm)
  have hb₀_apply : ∀ i, b₀ i = u₀ i := fun i ↦ congrFun (OrthonormalBasis.coe_mk hu₀_ortho _) i
  have htrip₀ : ∀ i : Fin n, IsFullSingularTriplet A (u₀ i).ofLp (v₀ i).ofLp (σ i) :=
    fun i ↦ IsFullSingularTriplet.of_svd hσ_nonneg hA₀ i
  have hAAh_u₀ : ∀ i : Fin n, (A * Aᴴ) *ᵥ (u₀ i).ofLp = ((σ i ^ 2 : ℝ) : ℂ) • (u₀ i).ofLp :=
    fun i ↦ mul_conjTranspose_mulVec_of_triplet (htrip₀ i)
  let S₁ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ σ i = 1
  have hS₁_card : S₁.card = n - 2 * ν := by
    have hcompl : S₁ = (Sgt ∪ Finset.univ.filter fun i : Fin n ↦ σ i < 1)ᶜ := by
      ext i; simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
        Finset.mem_union, Sgt, not_or, not_lt]
      exact ⟨fun hi ↦ ⟨hi.le, hi.ge⟩, fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2⟩
    rw [hcompl, Finset.card_compl, Fintype.card_fin, Finset.card_union_of_disjoint hdisj_gt_lt,
      hSgt_card, hlt_card]; omega
  have hV1_span : coninvolV1 A = Submodule.span ℂ (u₀ '' (S₁ : Set (Fin n))) := by
    apply le_antisymm
    · intro x hx
      have hrepr : x = ∑ i : Fin n, (b₀.repr x).ofLp i • u₀ i := by
        conv_lhs => rw [← b₀.sum_repr' x]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [b₀.repr_apply_apply, hb₀_apply]
      have hsum0 : ∑ i : Fin n, ((b₀.repr x).ofLp i * (((σ i ^ 2 - 1 : ℝ) : ℂ))) • u₀ i = 0 := by
        calc ∑ i : Fin n, ((b₀.repr x).ofLp i * (((σ i ^ 2 - 1 : ℝ) : ℂ))) • u₀ i
            = ∑ i : Fin n, (b₀.repr x).ofLp i • toEuclideanLin (A * Aᴴ - 1) (u₀ i) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [mul_smul]; congr 1; apply WithLp.ofLp_injective 2
              change (((σ i ^ 2 - 1 : ℝ) : ℂ) • (u₀ i).ofLp) = (A * Aᴴ - 1) *ᵥ (u₀ i).ofLp
              rw [Matrix.sub_mulVec, Matrix.one_mulVec, hAAh_u₀ i, Complex.ofReal_sub,
                Complex.ofReal_one, sub_smul, one_smul]
          _ = toEuclideanLin (A * Aᴴ - 1) x := by
              conv_rhs => rw [hrepr]
              rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ (map_smul _ _ _).symm
          _ = 0 := LinearMap.mem_ker.mp (by rwa [coninvolV1_def] at hx)
      have hcoeff : ∀ i : Fin n, i ∉ S₁ → (b₀.repr x).ofLp i = 0 := by
        intro i hi
        have hcomb := (Fintype.linearIndependent_iff.mp hu₀_ortho.linearIndependent) _ hsum0 i
        have hsq_ne : ((σ i ^ 2 - 1 : ℝ) : ℂ) ≠ 0 := by
          rw [Complex.ofReal_ne_zero, sub_ne_zero]; intro hsq
          exact (by simpa [S₁] using hi : σ i ≠ 1)
            ((sq_eq_one_iff.mp hsq).resolve_right (by linarith [hσ_pos i]))
        exact (mul_eq_zero.mp hcomb).resolve_right hsq_ne
      have hx_sub : x = ∑ i ∈ S₁, (b₀.repr x).ofLp i • u₀ i := by
        conv_lhs => rw [hrepr]
        symm
        refine Finset.sum_subset (Finset.subset_univ S₁) fun i _ hi ↦ ?_
        rw [hcoeff i hi, zero_smul]
      rw [hx_sub]
      exact Submodule.sum_mem _ fun i hi ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    · rw [Submodule.span_le]; rintro _ ⟨i, hi, rfl⟩
      rw [SetLike.mem_coe, mem_coninvolV1_iff, hAAh_u₀ i,
        (Finset.mem_filter.mp hi).2, one_pow, Complex.ofReal_one, one_smul]
  have hV1_finrank : Module.finrank ℂ ↥(coninvolV1 A) = n - 2 * ν := by
    rw [hV1_span]
    have hli : LinearIndependent ℂ (fun i : S₁ ↦ u₀ i.1) :=
      hu₀_ortho.linearIndependent.comp Subtype.val Subtype.val_injective
    have hrange : Set.range (fun i : S₁ ↦ u₀ i.1) = u₀ '' (S₁ : Set (Fin n)) := by ext y; simp
    rw [← hrange, finrank_span_eq_card hli, Fintype.card_coe, hS₁_card]
  let k₁ := Module.finrank ℂ ↥(coninvolV1 A)
  have hk₁_eq : k₁ = n - 2 * ν := hV1_finrank
  have h2μ_le : 2 * μ ≤ k₁ := by
    dsimp only [k₁]
    rwa [coninvolV1_def]
  let rem := k₁ - 2 * μ
  let η : ℕ := rem / 2
  let δ : ℕ := η + rem % 2
  have hδη_sum : δ + η = rem := by dsimp [δ, η]; omega
  have hdim_sum : ν + μ + δ + (ν + μ + η) = n := by omega
  have hpar_eq : δ = η + n % 2 := by
    have hmod : n % 2 = rem % 2 := by omega
    rw [hmod]
  have hpar : (Even n → δ = η) ∧ (Odd n → δ = η + 1) ∧ δ = η + n % 2 :=
    ⟨fun hn ↦ by rw [hpar_eq, Nat.even_iff.mp hn, add_zero],
      fun hn ↦ by rw [hpar_eq, Nat.odd_iff.mp hn], hpar_eq⟩
  obtain ⟨uMid, vMid, huMid_mem, huMid_ortho, hvMid_eq, hvMid_mul⟩ :=
    exists_coninvolutory_v1_block_frame hA (show 2 * μ + δ + η = k₁ by omega)
  let s : Fin ν → ℝ := fun j ↦ σ ⟨j, by omega⟩
  have hs_anti : Antitone s := fun i j hij ↦ hσ_anti (Fin.mk_le_mk.mpr hij)
  have hs_gt : ∀ j : Fin ν, 1 < s j := fun j ↦ (hSgt_mem ⟨j, by omega⟩).mpr j.isLt
  let uGt : Fin ν → EuclideanSpace ℂ (Fin n) := fun j ↦ u₀ ⟨j, by omega⟩
  let vGt : Fin ν → EuclideanSpace ℂ (Fin n) := fun j ↦ v₀ ⟨j, by omega⟩
  have htrip_gt (j : Fin ν) : IsFullSingularTriplet A (uGt j).ofLp (vGt j).ofLp (s j) :=
    htrip₀ ⟨j, by omega⟩
  have htrip_gt_pair (j : Fin ν) :
      IsFullSingularTriplet A (star (vGt j).ofLp) (star (uGt j).ofLp) ((s j)⁻¹) :=
    hA.isFullSingularTriplet_iff.mp (htrip_gt j)
  have huGt_ortho : Orthonormal ℂ uGt := by
    rw [orthonormal_iff_ite]; intro i j
    simpa [uGt, Fin.ext_iff] using orthonormal_iff_ite.mp hu₀_ortho ⟨i, by omega⟩ ⟨j, by omega⟩
  have hvGt_star_ortho : Orthonormal ℂ (fun j : Fin ν ↦ WithLp.toLp 2 (star (vGt j).ofLp)) := by
    rw [orthonormal_iff_ite]; intro i j; rw [inner_toLp_star_star]
    simpa [vGt, Fin.ext_iff, eq_comm] using
      orthonormal_iff_ite.mp hv₀_ortho ⟨j, by omega⟩ ⟨i, by omega⟩
  have hH_herm : (A * Aᴴ).IsHermitian := isHermitian_mul_conjTranspose_self A
  have huGt_eig (j : Fin ν) : (A * Aᴴ) *ᵥ (uGt j).ofLp = ((s j ^ 2 : ℝ) : ℂ) • (uGt j).ofLp :=
    mul_conjTranspose_mulVec_of_triplet (htrip_gt j)
  have hvGt_star_eig (j : Fin ν) :
      (A * Aᴴ) *ᵥ star (vGt j).ofLp = (((s j)⁻¹ ^ 2 : ℝ) : ℂ) • star (vGt j).ofLp :=
    mul_conjTranspose_mulVec_of_triplet (htrip_gt_pair j)
  have huGt_vGt_star_ortho (i j : Fin ν) :
      ⟪uGt i, WithLp.toLp 2 (star (vGt j).ofLp)⟫_ℂ = 0 := by
    refine inner_hermitian_eigenvector_eq_zero hH_herm ?_ (huGt_eig i) (hvGt_star_eig j)
    intro heig
    have heig' : s i ^ 2 = (s j)⁻¹ ^ 2 := by exact_mod_cast heig
    have hsi := hs_gt i; have hsj := hs_gt j
    have hinv : (s j)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hsj
    have hnn : 0 ≤ (s j)⁻¹ := inv_nonneg.mpr (by linarith)
    nlinarith
  have huGt_V1_ortho (j : Fin ν) {x : EuclideanSpace ℂ (Fin n)} (hx : x ∈ coninvolV1 A) :
      ⟪uGt j, x⟫_ℂ = 0 := by
    have hx1 : (A * Aᴴ) *ᵥ x.ofLp = (1 : ℂ) • x.ofLp := by
      simpa using (mem_coninvolV1_iff A x).mp hx
    refine inner_hermitian_eigenvector_eq_zero hH_herm ?_ (huGt_eig j) hx1
    intro heig
    have heig' : s j ^ 2 = 1 := by exact_mod_cast heig
    have hsj := hs_gt j; nlinarith
  have hvGt_star_V1_ortho (j : Fin ν) {x : EuclideanSpace ℂ (Fin n)} (hx : x ∈ coninvolV1 A) :
      ⟪WithLp.toLp 2 (star (vGt j).ofLp), x⟫_ℂ = 0 := by
    have hx1 : (A * Aᴴ) *ᵥ x.ofLp = (1 : ℂ) • x.ofLp := by
      simpa using (mem_coninvolV1_iff A x).mp hx
    refine inner_hermitian_eigenvector_eq_zero hH_herm ?_ (hvGt_star_eig j) hx1
    intro heig
    have heig' : (s j)⁻¹ ^ 2 = 1 := by exact_mod_cast heig
    have hsj := hs_gt j
    have hinv : (s j)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hsj
    have hnn : 0 ≤ (s j)⁻¹ := inv_nonneg.mpr (by linarith)
    nlinarith
  let α₁ : Fin δ → ℝ := fun _ ↦ 0
  let α₂ : Fin η → ℝ := fun _ ↦ 0
  let toMid : Fin ν ⊕ Fin μ ⊕ Fin δ ⊕ Fin ν ⊕ Fin μ ⊕ Fin η →
      Option (Fin μ ⊕ Fin δ ⊕ Fin μ ⊕ Fin η)
    | Sum.inl _ => none
    | Sum.inr (Sum.inl j) => some (Sum.inl j)
    | Sum.inr (Sum.inr (Sum.inl i)) => some (Sum.inr (Sum.inl i))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => none
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))) => some (Sum.inr (Sum.inr (Sum.inl j)))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))) => some (Sum.inr (Sum.inr (Sum.inr i)))
  let uBlk : Fin ν ⊕ Fin μ ⊕ Fin δ ⊕ Fin ν ⊕ Fin μ ⊕ Fin η → EuclideanSpace ℂ (Fin n)
    | Sum.inl j => uGt j
    | Sum.inr (Sum.inl j) => uMid (Sum.inl j)
    | Sum.inr (Sum.inr (Sum.inl i)) => uMid (Sum.inr (Sum.inl i))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) => WithLp.toLp 2 (star (vGt j).ofLp)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))) => uMid (Sum.inr (Sum.inr (Sum.inl j)))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))) => uMid (Sum.inr (Sum.inr (Sum.inr i)))
  let vBlk : Fin ν ⊕ Fin μ ⊕ Fin δ ⊕ Fin ν ⊕ Fin μ ⊕ Fin η → EuclideanSpace ℂ (Fin n)
    | Sum.inl j => vGt j
    | Sum.inr (Sum.inl j) => vMid (Sum.inl j)
    | Sum.inr (Sum.inr (Sum.inl i)) => vMid (Sum.inr (Sum.inl i))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) => WithLp.toLp 2 (star (uGt j).ofLp)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))) => vMid (Sum.inr (Sum.inr (Sum.inl j)))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))) => vMid (Sum.inr (Sum.inr (Sum.inr i)))
  have huBlk_mid {x} {p} (hxp : toMid x = some p) : uBlk x = uMid p := by
    rcases x with _ | (_ | (_ | (_ | (_ | _)))) <;> cases hxp <;> rfl
  have huBlk_ortho : Orthonormal ℂ uBlk := by
    rw [orthonormal_iff_ite]; intro x y
    rcases hx : toMid x with _ | p <;> rcases hy : toMid y with _ | q
    · rcases x with i | (_ | (_ | (i | (_ | _)))) <;> cases hx <;>
        rcases y with j | (_ | (_ | (j | (_ | _)))) <;> cases hy
      · simpa [uBlk] using orthonormal_iff_ite.mp huGt_ortho i j
      · simp [uBlk, huGt_vGt_star_ortho]
      · have h0 : ⟪WithLp.toLp 2 (star (vGt i).ofLp), uGt j⟫_ℂ = 0 := by
          rw [← inner_conj_symm, huGt_vGt_star_ortho, map_zero]
        simp [uBlk, h0]
      · simpa [uBlk] using orthonormal_iff_ite.mp hvGt_star_ortho i j
    · rw [huBlk_mid hy]
      have hne : x ≠ y := fun h0 ↦ by subst h0; rw [hx] at hy; cases hy
      rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hne)]
      rcases x with i | (_ | (_ | (i | (_ | _)))) <;> cases hx
      · exact huGt_V1_ortho i (huMid_mem q)
      · exact hvGt_star_V1_ortho i (huMid_mem q)
    · rw [huBlk_mid hx]
      have hne : x ≠ y := fun h0 ↦ by subst h0; rw [hx] at hy; cases hy
      rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hne), ← inner_conj_symm]
      rcases y with j | (_ | (_ | (j | (_ | _)))) <;> cases hy
      · rw [huGt_V1_ortho j (huMid_mem p), map_zero]
      · rw [hvGt_star_V1_ortho j (huMid_mem p), map_zero]
    · rw [huBlk_mid hx, huBlk_mid hy, orthonormal_iff_ite.mp huMid_ortho p q]
      have hiff : p = q ↔ x = y := by
        rcases x with _ | (_ | (_ | (_ | (_ | _)))) <;> cases hx <;>
          rcases y with _ | (_ | (_ | (_ | (_ | _)))) <;> cases hy <;> simp
      by_cases hpq : p = q
      · subst hpq; simp [hiff.mp rfl]
      · simp [hpq, mt hiff.mpr hpq]
  have hvBlk_eq (x : Fin ν ⊕ Fin μ ⊕ Fin δ ⊕ Fin ν ⊕ Fin μ ⊕ Fin η) :
      vBlk x = coninvolPhaseVec α₁ α₂ x •
        WithLp.toLp 2 (star (uBlk (involSwapPerm ν μ δ η x)).ofLp) := by
    rcases x with a | (a | (a | (a | (a | a))))
    · rw [involSwapPerm_b1, coninvolPhaseVec_b1]; simp [vBlk, uBlk]
    · rw [involSwapPerm_b2, coninvolPhaseVec_b2]; simp [vBlk, uBlk, hvMid_eq]
    · rw [involSwapPerm_b3, coninvolPhaseVec_b3]; simp [vBlk, uBlk, hvMid_eq, α₁]
    · rw [involSwapPerm_b4, coninvolPhaseVec_b4]; simp [vBlk, uBlk]
    · rw [involSwapPerm_b5, coninvolPhaseVec_b5]; simp [vBlk, uBlk, hvMid_eq]
    · rw [involSwapPerm_b6, coninvolPhaseVec_b6]; simp [vBlk, uBlk, hvMid_eq, α₂]
  have hvBlk_ortho : Orthonormal ℂ vBlk := by
    rw [orthonormal_iff_ite]; intro x y
    rw [hvBlk_eq x, hvBlk_eq y, inner_smul_left, inner_smul_right, inner_toLp_star_star,
      orthonormal_iff_ite.mp huBlk_ortho]
    by_cases h : x = y
    · subst h; simp only [↓reduceIte, mul_one]; rw [mul_comm]
      exact coninvolPhaseVec_mul_star α₁ α₂ x
    · have hsw : involSwapPerm ν μ δ η y ≠ involSwapPerm ν μ δ η x :=
        (involSwapPerm ν μ δ η).injective.ne (Ne.symm h)
      simp [h, hsw]
  let e := involBlockEquiv ν μ δ η hdim_sum
  let U := unitaryOfOrthonormal (uBlk ∘ e.symm) (huBlk_ortho.comp e.symm e.symm.injective)
  let V := unitaryOfOrthonormal (vBlk ∘ e.symm) (hvBlk_ortho.comp e.symm e.symm.injective)
  have hU_col (x) : (U : Matrix (Fin n) (Fin n) ℂ).col (e x) = (uBlk x).ofLp := by
    rw [unitaryOfOrthonormal_col]; simp [e.symm_apply_apply]
  have hV_col (x) : (V : Matrix (Fin n) (Fin n) ℂ).col (e x) = (vBlk x).ofLp := by
    rw [unitaryOfOrthonormal_col]; simp [e.symm_apply_apply]
  have hUV_eq : (U : Matrix (Fin n) (Fin n) ℂ) =
      (V : Matrix (Fin n) (Fin n) ℂ).map (starRingEnd ℂ) * coninvolT ν μ δ η hdim_sum α₁ α₂ := by
    ext r c; obtain ⟨x, rfl⟩ := e.surjective c
    rw [Matrix.mul_apply, ← e.sum_comp, Finset.sum_eq_single (involSwapPerm ν μ δ η x)]
    · have hsw : involSwapPerm ν μ δ η (involSwapPerm ν μ δ η x) = x :=
        involSwapPerm_involutive ν μ δ η x
      have hsg : coninvolPhaseVec (ν := ν) (μ := μ) α₁ α₂ (involSwapPerm ν μ δ η x) =
          coninvolPhaseVec α₁ α₂ x := coninvolPhaseVec_swap α₁ α₂ x
      have hVc := congr_fun (hV_col (involSwapPerm ν μ δ η x)) r
      have hUc := congr_fun (hU_col x) r
      simp only [col_apply] at hVc hUc
      rw [hUc, map_apply, hVc, coninvolT_def, reindex_apply, submatrix_apply,
        e.symm_apply_apply, e.symm_apply_apply, coninvolTBlock_apply]
      simp only [hsw, ↓reduceIte, hsg]
      have hvx := congr_fun (congrArg WithLp.ofLp (hvBlk_eq (involSwapPerm ν μ δ η x))) r
      rw [hsw, hsg] at hvx; rw [hvx]
      simp only [PiLp.smul_apply, Pi.star_apply, smul_eq_mul, star_mul', star_star,
        ← Complex.star_def]
      calc (uBlk x).ofLp r
          = (coninvolPhaseVec (ν := ν) (μ := μ) α₁ α₂ x *
              star (coninvolPhaseVec (ν := ν) (μ := μ) α₁ α₂ x)) * (uBlk x).ofLp r := by
            rw [coninvolPhaseVec_mul_star, one_mul]
        _ = star (coninvolPhaseVec (ν := ν) (μ := μ) α₁ α₂ x) * (uBlk x).ofLp r *
              coninvolPhaseVec (ν := ν) (μ := μ) α₁ α₂ x := by ring
    · intro z _ hz
      have hne : involSwapPerm ν μ δ η z ≠ x := fun hzx ↦ hz (by
        have := congrArg (involSwapPerm ν μ δ η) hzx; rwa [involSwapPerm_involutive] at this)
      rw [coninvolT_def, reindex_apply, submatrix_apply, e.symm_apply_apply, e.symm_apply_apply,
        coninvolTBlock_apply]
      simp [hne]
    · intro hnu; exact absurd (Finset.mem_univ _) hnu
  have hA_svd : A = (U : Matrix (Fin n) (Fin n) ℂ) * coninvolSigma ν μ δ η hdim_sum s *
      (V : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
    rw [coninvolSigma_def, involSigma_def, eq_mul_diagonal_mul_conjTranspose_iff]
    intro c; obtain ⟨x, rfl⟩ := e.surjective c
    rw [e.symm_apply_apply, hU_col x, hV_col x]
    rcases x with j | (j | (i | (j | (j | i))))
    · rw [involSigmaVec_b1]; exact (htrip_gt j).1.2.2.2
    · rw [involSigmaVec_b2, Complex.ofReal_one, one_smul]; exact hvMid_mul (Sum.inl j)
    · rw [involSigmaVec_b3, Complex.ofReal_one, one_smul]; exact hvMid_mul (Sum.inr (Sum.inl i))
    · rw [involSigmaVec_b4]; exact (htrip_gt_pair j).1.2.2.2
    · rw [involSigmaVec_b5, Complex.ofReal_one, one_smul]
      exact hvMid_mul (Sum.inr (Sum.inr (Sum.inl j)))
    · rw [involSigmaVec_b6, Complex.ofReal_one, one_smul]
      exact hvMid_mul (Sum.inr (Sum.inr (Sum.inr i)))
  have hA_TS : A = (V : Matrix (Fin n) (Fin n) ℂ).map (starRingEnd ℂ) *
      coninvolTSigma ν μ δ η hdim_sum s α₁ α₂ * (V : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
    rw [coninvolTSigma_def, ← Matrix.mul_assoc _ (coninvolT ν μ δ η hdim_sum α₁ α₂),
      ← hUV_eq, hA_svd]
  have hs_pos : ∀ j : Fin ν, 0 < s j := fun j ↦ lt_trans zero_lt_one (hs_gt j)
  have hA_Z : A = (coninvolZ ν μ δ η hdim_sum V s).map (starRingEnd ℂ) *
      coninvolT ν μ δ η hdim_sum α₁ α₂ * (coninvolZ ν μ δ η hdim_sum V s)⁻¹ := by
    rw [coninvolZ_map_conj_mul_coninvolT_mul_inv ν μ δ η hdim_sum V hs_pos α₁ α₂, ← hA_TS]
  exact ⟨δ, η, hdim_sum, s, α₁, α₂, U, V, hpar, hs_anti, hs_gt,
    fun _ ↦ ⟨le_rfl, mul_nonneg (by norm_num) Real.pi_pos.le⟩,
    fun _ ↦ ⟨le_rfl, mul_nonneg (by norm_num) Real.pi_pos.le⟩,
    hUV_eq, hA_svd, hA_TS, hA_Z,
    coninvolCanonicalSVD_triplets hdim_sum (fun j ↦ (hs_pos j).le) α₁ α₂ hUV_eq hA_svd⟩

/-- **Theorem 7 (Canonical SVD of a coninvolutory matrix)**:
every coninvolutory matrix `A : Matrix (Fin n) (Fin n) ℂ` admits a canonical SVD
`A = U * coninvolSigma ν μ δ η h s * Vᴴ` with `U = \overline{V} * coninvolT ...`,
`A = \overline{V} * coninvolTSigma ... * Vᴴ`, `A = \overline{Z} * coninvolT ... * Z⁻¹`,
`δ = η` if `Even n` and `δ = η + 1` if `Odd n`, phases `α₁, α₂` in `[0, 2 * π]`, and
`IsConinvolutoryCanonicalTriplets`. -/
theorem exists_coninvolutory_canonical_svd {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsConinvolutory A) :
    let ν := (Finset.univ.filter fun i : Fin n ↦ 1 < (toEuclideanLin A).singularValues i).card
    ∃ (μ δ η : ℕ) (h : ν + μ + δ + (ν + μ + η) = n)
      (s : Fin ν → ℝ) (α₁ : Fin δ → ℝ) (α₂ : Fin η → ℝ) (U V : unitaryGroup (Fin n) ℂ),
      ((Even n → δ = η) ∧ (Odd n → δ = η + 1) ∧ δ = η + n % 2) ∧
      Antitone s ∧ (∀ j, 1 < s j) ∧
      (∀ i, α₁ i ∈ Set.Icc 0 (2 * Real.pi)) ∧ (∀ i, α₂ i ∈ Set.Icc 0 (2 * Real.pi)) ∧
      (U : Matrix (Fin n) (Fin n) ℂ) =
        (V : Matrix (Fin n) (Fin n) ℂ).map (starRingEnd ℂ) * coninvolT ν μ δ η h α₁ α₂ ∧
      A = (U : Matrix (Fin n) (Fin n) ℂ) * coninvolSigma ν μ δ η h s *
        (V : Matrix (Fin n) (Fin n) ℂ)ᴴ ∧
      A = (V : Matrix (Fin n) (Fin n) ℂ).map (starRingEnd ℂ) *
        coninvolTSigma ν μ δ η h s α₁ α₂ * (V : Matrix (Fin n) (Fin n) ℂ)ᴴ ∧
      A = (coninvolZ ν μ δ η h V s).map (starRingEnd ℂ) * coninvolT ν μ δ η h α₁ α₂ *
        (coninvolZ ν μ δ η h V s)⁻¹ ∧
      IsConinvolutoryCanonicalTriplets h A U V s α₁ α₂ := by
  intro ν
  obtain ⟨δ, η, h, s, α₁, α₂, U, V, hpar, hs_anti, hs_gt, hα₁, hα₂, hUV, hA_svd, hA_TS, hA_Z,
    htrips⟩ := exists_coninvolutory_canonical_svd_with_pairs hA 0 (Nat.zero_le _)
  exact ⟨0, δ, η, h, s, α₁, α₂, U, V, hpar, hs_anti, hs_gt, hα₁, hα₂, hUV, hA_svd, hA_TS, hA_Z,
    htrips⟩

end CanonicalSVD

/-! ### 2. Corollary 8, Condiagonalizability, and Coneigenvalues `+1` -/

section CorollaryAndConeigenvalues

private lemma isConsimilar_of_map_conj_mul_inv {n : Type*} [Fintype n] [DecidableEq n]
    {A B Z : Matrix n n ℂ} (hZ : IsUnit Z)
    (hA : A = Z.map (starRingEnd ℂ) * B * Z⁻¹) :
    IsConsimilar A B := by
  refine ⟨Z.map (starRingEnd ℂ), hZ.map (RingHom.mapMatrix (starRingEnd ℂ)), ?_⟩
  rw [map_conj_map_conj]; exact hA

/-- **Corollary 8 (Canonical Form, Coneigendecomposition)**:
every coninvolutory matrix `A : Matrix (Fin n) (Fin n) ℂ` is unitarily consimilar to a canonical
coninvolutory matrix `coninvolTSigma ν μ δ η h s α₁ α₂` and consimilar to the identity `1`. -/
theorem IsConinvolutory.exists_unitarilyConsimilar_coninvolTSigma_and_isConsimilar_one
    {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsConinvolutory A) :
    let ν := (Finset.univ.filter fun i : Fin n ↦ 1 < (toEuclideanLin A).singularValues i).card
    ∃ (μ δ η : ℕ) (h : ν + μ + δ + (ν + μ + η) = n)
      (s : Fin ν → ℝ) (α₁ : Fin δ → ℝ) (α₂ : Fin η → ℝ) (V : unitaryGroup (Fin n) ℂ),
      ((Even n → δ = η) ∧ (Odd n → δ = η + 1) ∧ δ = η + n % 2) ∧
      Antitone s ∧ (∀ j, 1 < s j) ∧
      IsConinvolutory (coninvolTSigma ν μ δ η h s α₁ α₂) ∧
      A = (V : Matrix (Fin n) (Fin n) ℂ).map (starRingEnd ℂ) *
        coninvolTSigma ν μ δ η h s α₁ α₂ * (V : Matrix (Fin n) (Fin n) ℂ)ᴴ ∧
      IsUnitarilyConsimilar A (coninvolTSigma ν μ δ η h s α₁ α₂) ∧
      IsConsimilar A 1 := by
  intro ν
  obtain ⟨μ, δ, η, h, s, α₁, α₂, _, V, hpar, hs_anti, hs_gt, _, _, _, _, hA_TS, hA_Z, _⟩ :=
    exists_coninvolutory_canonical_svd hA
  have hs_pos : ∀ j : Fin ν, 0 < s j := fun j ↦ lt_trans zero_lt_one (hs_gt j)
  have hTS_con : IsConinvolutory (coninvolTSigma ν μ δ η h s α₁ α₂) :=
    coninvolTSigma_isConinvolutory ν μ δ η h (fun j ↦ (hs_pos j).ne') α₁ α₂
  let Vc : unitaryGroup (Fin n) ℂ :=
    ⟨(V : Matrix (Fin n) (Fin n) ℂ).map (starRingEnd ℂ), map_conj_mem_unitaryGroup V.property⟩
  have hVch : ((Vc : Matrix (Fin n) (Fin n) ℂ).map (starRingEnd ℂ))ᴴ =
      (V : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
    change (((V : Matrix (Fin n) (Fin n) ℂ).map (starRingEnd ℂ)).map (starRingEnd ℂ))ᴴ = _
    rw [map_conj_map_conj]
  have hucon : IsUnitarilyConsimilar A (coninvolTSigma ν μ δ η h s α₁ α₂) :=
    ⟨Vc, by rw [hVch]; exact hA_TS⟩
  have hcon_T : IsConsimilar A (coninvolT ν μ δ η h α₁ α₂) :=
    isConsimilar_of_map_conj_mul_inv (isUnit_involZ ν μ δ η h V hs_pos) hA_Z
  have hcon_1 : IsConsimilar A 1 :=
    hcon_T.trans (coninvolT_isUnitarilyConsimilar_one ν μ δ η h α₁ α₂).isConsimilar
  exact ⟨μ, δ, η, h, s, α₁, α₂, V, hpar, hs_anti, hs_gt, hTS_con, hA_TS, hucon, hcon_1⟩

/-- Every square coninvolutory complex matrix is consimilar to the identity matrix `1`. -/
theorem IsConinvolutory.isConsimilar_one {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : IsConinvolutory A) :
    IsConsimilar A 1 := by
  let e : m ≃ Fin (Fintype.card m) := Fintype.equivFin m
  let Afin : Matrix (Fin (Fintype.card m)) (Fin (Fintype.card m)) ℂ := Matrix.reindex e e A
  have hAfin : IsConinvolutory Afin := by
    dsimp only [Afin]
    rw [isConinvolutory_iff, reindex_apply]
    have hmap : (A.submatrix e.symm e.symm).map (starRingEnd ℂ) =
        (A.map (starRingEnd ℂ)).submatrix e.symm e.symm := by ext i j; simp
    rw [hmap, submatrix_mul_equiv, isConinvolutory_iff.mp hA, submatrix_one_equiv]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hconFin⟩ :=
    hAfin.exists_unitarilyConsimilar_coninvolTSigma_and_isConsimilar_one
  rcases hconFin with ⟨Sfin, hSfin, hAfin_eq⟩
  let S : Matrix m m ℂ := Matrix.reindex e.symm e.symm Sfin
  have hS : IsUnit S := by
    dsimp only [S]
    rw [Matrix.isUnit_iff_isUnit_det, reindex_apply, Matrix.det_submatrix_equiv_self]
    exact (Matrix.isUnit_iff_isUnit_det Sfin).mp hSfin
  refine ⟨S, hS, ?_⟩
  have hS_conj_inv : (S.map (starRingEnd ℂ))⁻¹ =
      Matrix.reindex e.symm e.symm ((Sfin.map (starRingEnd ℂ))⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    have hSfin_conj_det : IsUnit (Sfin.map (starRingEnd ℂ)).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (hSfin.map (RingHom.mapMatrix (starRingEnd ℂ)))
    have hmap : (S.map (starRingEnd ℂ)) =
        Matrix.reindex e.symm e.symm (Sfin.map (starRingEnd ℂ)) := by ext i j; simp [S]
    rw [hmap, reindex_apply, reindex_apply, submatrix_mul_equiv,
      Matrix.mul_nonsing_inv _ hSfin_conj_det, submatrix_one_equiv]
  have hA_eq : A = Matrix.reindex e.symm e.symm Afin := by ext i j; simp [Afin]
  rw [hA_eq, hAfin_eq, hS_conj_inv]; dsimp only [S]
  simp only [Matrix.mul_one, reindex_apply, submatrix_mul_equiv]

/-- A square complex matrix is coninvolutory if and only if it is consimilar to the identity `1`
(converse to `IsConsimilar.isConinvolutory`). -/
theorem isConinvolutory_iff_isConsimilar_one {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} :
    IsConinvolutory A ↔ IsConsimilar A 1 :=
  ⟨IsConinvolutory.isConsimilar_one, fun h ↦ h.isConinvolutory isConinvolutory_one⟩

/-- Every coninvolutory matrix is condiagonalizable. -/
theorem IsConinvolutory.isCondiagonalizable {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : IsConinvolutory A) :
    IsCondiagonalizable A :=
  isCondiagonalizable_iff_exists_isConsimilar_diagonal.mpr
    ⟨fun _ ↦ 1, by simpa [Matrix.diagonal_one] using hA.isConsimilar_one⟩

/-- Every coneigenpair `(μ, x)` of a coninvolutory matrix `A` rescales by a unit-modulus scalar
`c : ℂ` (`‖c‖ = 1`) to a coneigenpair `(1, c • x)` with coneigenvalue `+1`. -/
theorem IsConinvolutory.exists_unit_smul_isConeigenpair_one {m : Type*} [Fintype m]
    [DecidableEq m] {A : Matrix m m ℂ} (hA : IsConinvolutory A) {μ : ℂ} {x : m → ℂ}
    (hx : IsConeigenpair A μ x) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ IsConeigenpair A 1 (c • x) := by
  have hμ_norm : ‖μ‖ = 1 := hx.norm_eq_one_of_isConinvolutory hA
  obtain ⟨θ, hθ⟩ := (Complex.norm_eq_one_iff μ).mp hμ_norm
  let c : ℂ := Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I)
  have hc_norm : ‖c‖ = 1 := Complex.norm_exp_ofReal_mul_I (θ / 2)
  have hc_ne : c ≠ 0 := by intro h0; simp [h0] at hc_norm
  refine ⟨c, hc_norm, smul_ne_zero hc_ne hx.ne_zero, ?_⟩
  rw [star_smul, Matrix.mulVec_smul, hx.mulVec_star, smul_smul, one_smul]
  congr 1; dsimp [c]
  rw [← RCLike.star_def, star_exp_phase, ← hθ, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- Every coninvolutory matrix `A` admits a basis of coneigenvectors all having coneigenvalue
`+1`. -/
theorem IsConinvolutory.exists_basis_isConeigenpair_one {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : IsConinvolutory A) :
    ∃ b : Module.Basis m ℂ (m → ℂ), ∀ i : m, IsConeigenpair A 1 (b i) := by
  obtain ⟨S, hS, hAS⟩ := hA.isConsimilar_one
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS
  let e : (m → ℂ) ≃ₗ[ℂ] (m → ℂ) :=
    { toFun := fun v ↦ S *ᵥ v
      invFun := fun v ↦ S⁻¹ *ᵥ v
      left_inv := fun v ↦ by
        dsimp only; rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul S hSdet, Matrix.one_mulVec]
      right_inv := fun v ↦ by
        dsimp only; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv S hSdet, Matrix.one_mulVec]
      map_add' := Matrix.mulVec_add S
      map_smul' := Matrix.mulVec_smul S }
  let b : Module.Basis m ℂ (m → ℂ) := (Pi.basisFun ℂ m).map e
  refine ⟨b, fun i ↦ ?_⟩
  have hbi : b i = S *ᵥ Pi.single i 1 := by simp [b, e, Pi.basisFun_apply]
  rw [hbi]
  have h1 : IsConeigenpair (1 : Matrix m m ℂ) 1 (Pi.single i (1 : ℂ)) := by
    refine ⟨fun h0 ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h0 i), ?_⟩
    have hst : star (Pi.single i (1 : ℂ) : m → ℂ) = Pi.single i 1 := by
      ext j; by_cases hj : i = j <;> simp [hj]
    rw [hst, Matrix.one_mulVec, one_smul]
  exact h1.consimilar hS hAS

end CorollaryAndConeigenvalues

/-! ### 3. Non-Vacuity `4 × 4` Non-Normal Coninvolutory Witness -/

section Witness4x4

/-- Explicit `4 × 4` non-normal, non-real coninvolutory matrix `coninvolTSigma` with `ν = 1`,
`μ = 0`, `δ = 1`, `η = 1`, `s = ![2]`, `α₁ = ![Real.pi / 3]`, and `α₂ = ![Real.pi / 2]`. -/
noncomputable def witnessConinvol4 : Matrix (Fin 4) (Fin 4) ℂ :=
  coninvolTSigma 1 0 1 1 rfl (![(2 : ℝ)] : Fin 1 → ℝ) (![(Real.pi / 3 : ℝ)] : Fin 1 → ℝ)
    (![(Real.pi / 2 : ℝ)] : Fin 1 → ℝ)

/-- Definitional expansion of `witnessConinvol4`. -/
theorem witnessConinvol4_def :
    witnessConinvol4 =
      coninvolTSigma 1 0 1 1 rfl (![(2 : ℝ)] : Fin 1 → ℝ) (![(Real.pi / 3 : ℝ)] : Fin 1 → ℝ)
        (![(Real.pi / 2 : ℝ)] : Fin 1 → ℝ) := by rfl

private lemma witnessConinvol4_apply (r c : Fin 4) :
    witnessConinvol4 r c =
      match r, c with
      | 0, 2 => ((2 : ℝ)⁻¹ : ℂ)
      | 1, 1 => Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I)
      | 2, 0 => 2
      | 3, 3 => Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I)
      | _, _ => 0 := by
  let e := involBlockEquiv 1 0 1 1 rfl
  have he0 : e (Sum.inl 0) = 0 := Fin.ext (involBlockEquiv_b1_val 1 0 1 1 rfl 0)
  have he1 : e (Sum.inr (Sum.inr (Sum.inl 0))) = 1 :=
    Fin.ext (involBlockEquiv_b3_val 1 0 1 1 rfl 0)
  have he2 : e (Sum.inr (Sum.inr (Sum.inr (Sum.inl 0)))) = 2 :=
    Fin.ext (involBlockEquiv_b4_val 1 0 1 1 rfl 0)
  have he3 : e (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr 0))))) = 3 :=
    Fin.ext (involBlockEquiv_b6_val 1 0 1 1 rfl 0)
  have hes0 : e.symm 0 = Sum.inl 0 := e.symm_apply_eq.mpr he0.symm
  have hes1 : e.symm 1 = Sum.inr (Sum.inr (Sum.inl 0)) := e.symm_apply_eq.mpr he1.symm
  have hes2 : e.symm 2 = Sum.inr (Sum.inr (Sum.inr (Sum.inl 0))) := e.symm_apply_eq.mpr he2.symm
  have hes3 : e.symm 3 = Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr 0)))) :=
    e.symm_apply_eq.mpr he3.symm
  rw [witnessConinvol4_def, coninvolTSigma_def, coninvolT_def, coninvolSigma_def, involSigma_def,
    reindex_apply, Matrix.mul_diagonal, submatrix_apply, coninvolTBlock_apply]
  rw [show involBlockEquiv 1 0 1 1 rfl = e from rfl]
  fin_cases r <;> fin_cases c <;>
    simp [hes0, hes1, hes2, hes3, involSwapPerm_b1, involSwapPerm_b3,
      involSwapPerm_b4, involSwapPerm_b6, involSigmaVec_b1, involSigmaVec_b3,
      involSigmaVec_b4, involSigmaVec_b6, coninvolPhaseVec_b1, coninvolPhaseVec_b3,
      coninvolPhaseVec_b4, coninvolPhaseVec_b6]

/-- Non-vacuity witness: `witnessConinvol4` is a `4 × 4` non-normal, genuinely complex
coninvolutory matrix realizing `ν = 1`, `μ = 0`, `δ = 1`, `η = 1`, and simultaneously satisfying
Theorem 7 and Corollary 8. -/
theorem exists_nonnormal_coninvolutory_witness_fin4 :
    IsConinvolutory witnessConinvol4 ∧
    witnessConinvol4.map (starRingEnd ℂ) ≠ witnessConinvol4 ∧
    witnessConinvol4ᴴ * witnessConinvol4 ≠ witnessConinvol4 * witnessConinvol4ᴴ ∧
    IsConsimilar witnessConinvol4 1 ∧
    IsCondiagonalizable witnessConinvol4 := by
  let s : Fin 1 → ℝ := ![(2 : ℝ)]
  let α₁ : Fin 1 → ℝ := ![(Real.pi / 3 : ℝ)]
  let α₂ : Fin 1 → ℝ := ![(Real.pi / 2 : ℝ)]
  have hs_ne : ∀ j : Fin 1, s j ≠ 0 := fun j ↦ by fin_cases j; norm_num [s]
  have hcon : IsConinvolutory witnessConinvol4 :=
    coninvolTSigma_isConinvolutory 1 0 1 1 rfl hs_ne α₁ α₂
  have hnonreal : witnessConinvol4.map (starRingEnd ℂ) ≠ witnessConinvol4 := by
    intro h
    have h11_conj := congr_fun₂ h 1 1
    simp only [map_apply, witnessConinvol4_apply] at h11_conj
    rw [← RCLike.star_def, star_exp_phase] at h11_conj
    have hneg : -((Real.pi / 3 : ℝ) : ℂ) * Complex.I =
        (((-(Real.pi / 3)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hneg] at h11_conj
    have him := congrArg Complex.im h11_conj
    simp only [Complex.exp_ofReal_mul_I_im, Real.sin_neg] at him
    have hpos : 0 < Real.sin (Real.pi / 3) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    linarith
  have hnonnormal :
      witnessConinvol4ᴴ * witnessConinvol4 ≠ witnessConinvol4 * witnessConinvol4ᴴ := by
    intro h
    have hL : (witnessConinvol4ᴴ * witnessConinvol4) 0 0 = 4 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single 2]
      · simp [conjTranspose_apply, witnessConinvol4_apply]; norm_num
      · intro j _ hj; fin_cases j <;> simp [conjTranspose_apply, witnessConinvol4_apply] at hj ⊢
      · simp
    have hR : (witnessConinvol4 * witnessConinvol4ᴴ) 0 0 = ((4 : ℝ)⁻¹ : ℂ) := by
      rw [Matrix.mul_apply, Finset.sum_eq_single 2]
      · simp [conjTranspose_apply, witnessConinvol4_apply]; norm_num
      · intro j _ hj; fin_cases j <;> simp [conjTranspose_apply, witnessConinvol4_apply] at hj ⊢
      · simp
    have h00 := congr_fun₂ h 0 0; rw [hL, hR] at h00; norm_num at h00
  exact ⟨hcon, hnonreal, hnonnormal, hcon.isConsimilar_one, hcon.isCondiagonalizable⟩

end Witness4x4

end Papers.arxiv_1905_11106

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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_1905_11106.ConinvolutoryExp
public import Papers.arxiv_1905_11106.Involutory

import PaperLib.Analysis.OperatorTheory.ComplexSymmetric.Conjugation
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.Diagonal

/-!
# Coninvolutory Matrices: Canonical Block Forms, Antiunitary Conjugation, and Triplet Collapse

Block forms (Eq. (4.1), Eq. (4.2), `P * T * Pᵀ = 1`,
`Z = V * Z₀`), triplet collapse at `σ = 1`, antiunitary conjugation `J u = star (Aᴴ *ᵥ u)` on
`ker (A * Aᴴ - 1)`, and `IsCondiagonalizable` for Section 4 of Heike
Faßbender and Martin Halwaß, *"On the singular value decomposition of (skew-)involutory and
(skew-)coninvolutory matrices"* (`arXiv:1905.11106`), proved under standard Lean axioms.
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

private lemma coe_unitary_inv {n : Type*} [Fintype n] [DecidableEq n] (U : unitaryGroup n ℂ) :
    (U : Matrix n n ℂ)⁻¹ = (U : Matrix n n ℂ)ᴴ :=
  (Matrix.inv_eq_right_inv (unitary_mul_conj U)).trans (star_eq_conjTranspose _)

private lemma map_conj_mul {m k n : Type*} [Fintype k] (A : Matrix m k ℂ) (B : Matrix k n ℂ) :
    (A * B).map (starRingEnd ℂ) = A.map (starRingEnd ℂ) * B.map (starRingEnd ℂ) := by
  ext i j; simp [Matrix.mul_apply]

private lemma conjTranspose_eq_map_conj_transpose {m n : Type*} (A : Matrix m n ℂ) :
    Aᴴ = (A.map (starRingEnd ℂ))ᵀ := by ext i j; simp [conjTranspose_apply]

private lemma norm_toLp_star {n : Type*} [Fintype n] (x : n → ℂ) :
    ‖WithLp.toLp 2 (star x)‖ = ‖WithLp.toLp 2 x‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]; simp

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

private lemma involZVec_b1 {ν μ δ η : ℕ} (s : Fin ν → ℝ) (j : Fin ν) :
    involZVec (μ := μ) (δ := δ) (η := η) s (Sum.inl j) = (Real.sqrt (s j))⁻¹ := rfl
private lemma involZVec_b2 {ν μ δ η : ℕ} (s : Fin ν → ℝ) (j : Fin μ) :
    involZVec (μ := μ) (δ := δ) (η := η) s (Sum.inr (Sum.inl j)) = 1 := rfl
private lemma involZVec_b3 {ν μ δ η : ℕ} (s : Fin ν → ℝ) (i : Fin δ) :
    involZVec (μ := μ) (δ := δ) (η := η) s (Sum.inr (Sum.inr (Sum.inl i))) = 1 := rfl
private lemma involZVec_b4 {ν μ δ η : ℕ} (s : Fin ν → ℝ) (j : Fin ν) :
    involZVec (μ := μ) (δ := δ) (η := η) s
      (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))) = Real.sqrt (s j) := rfl
private lemma involZVec_b5 {ν μ δ η : ℕ} (s : Fin ν → ℝ) (j : Fin μ) :
    involZVec (μ := μ) (δ := δ) (η := η) s
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))) = 1 := rfl
private lemma involZVec_b6 {ν μ δ η : ℕ} (s : Fin ν → ℝ) (i : Fin η) :
    involZVec (μ := μ) (δ := δ) (η := η) s
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))) = 1 := rfl

private lemma involSixToFourEquiv_b1 (ν μ δ η : ℕ) (j : Fin ν) :
    involSixToFourEquiv ν μ δ η (Sum.inl j) = Sum.inl (finSumFinEquiv (Sum.inl j)) := rfl
private lemma involSixToFourEquiv_b2 (ν μ δ η : ℕ) (j : Fin μ) : involSixToFourEquiv ν μ δ η
    (Sum.inr (Sum.inl j)) = Sum.inl (finSumFinEquiv (Sum.inr j)) := rfl
private lemma involSixToFourEquiv_b3 (ν μ δ η : ℕ) (i : Fin δ) :
    involSixToFourEquiv ν μ δ η (Sum.inr (Sum.inr (Sum.inl i))) = Sum.inr (Sum.inl i) := rfl
private lemma involSixToFourEquiv_b4 (ν μ δ η : ℕ) (j : Fin ν) : involSixToFourEquiv ν μ δ η
    (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))) =
      Sum.inr (Sum.inr (Sum.inl (finSumFinEquiv (Sum.inl j)))) := rfl
private lemma involSixToFourEquiv_b5 (ν μ δ η : ℕ) (j : Fin μ) : involSixToFourEquiv ν μ δ η
    (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))) =
      Sum.inr (Sum.inr (Sum.inl (finSumFinEquiv (Sum.inr j)))) := rfl
private lemma involSixToFourEquiv_b6 (ν μ δ η : ℕ) (i : Fin η) : involSixToFourEquiv ν μ δ η
    (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))) = Sum.inr (Sum.inr (Sum.inr i)) := rfl

private lemma involSwapPerm_involutive (ν μ δ η : ℕ) (x : _) :
    involSwapPerm ν μ δ η (involSwapPerm ν μ δ η x) = x := by
  rcases x with i | (i | (i | (i | (i | i)))) <;>
    simp only [involSwapPerm_b1, involSwapPerm_b2, involSwapPerm_b3,
      involSwapPerm_b4, involSwapPerm_b5, involSwapPerm_b6]

end PrivateHelpers

/-! ### 1. Triplet Collapse and Coneigenpair Equivalence at `σ = 1` -/

section TripletCollapse

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- In the collapsed singular triplet case `σ = 1` with `v = Complex.exp (α * Complex.I) • star u`
for a coninvolutory matrix `A`, `u` satisfies `A *ᵥ star u = Complex.exp (-α * Complex.I) • u`. -/
theorem IsConinvolutory.mulVec_star_of_isSingularTriplet_one {A : Matrix n n ℂ}
    (hA : IsConinvolutory A) {u v : n → ℂ} {α : ℝ}
    (hv : v = Complex.exp ((α : ℂ) * Complex.I) • star u) (ht : IsSingularTriplet A u v 1) :
    A *ᵥ star u = Complex.exp (-(α : ℂ) * Complex.I) • u := by
  have hpair := (hA.isSingularTriplet_iff.mp ht).2.2.2
  have hstar_v : star v = Complex.exp (-(α : ℂ) * Complex.I) • u := by
    rw [hv, star_smul, star_exp_phase, star_star]
  simpa [hstar_v] using hpair

/-- A collapsed singular triplet `(u, Complex.exp (α * Complex.I) • star u, 1)` of a coninvolutory
matrix yields a coneigenpair `(Complex.exp (-α * Complex.I), u)`. -/
theorem IsConinvolutory.isConeigenpair_of_isSingularTriplet_collapse {A : Matrix n n ℂ}
    (hA : IsConinvolutory A) {u v : n → ℂ} {α : ℝ}
    (hv : v = Complex.exp ((α : ℂ) * Complex.I) • star u) (ht : IsSingularTriplet A u v 1) :
    IsConeigenpair A (Complex.exp (-(α : ℂ) * Complex.I)) u := by
  refine ⟨fun h0 ↦ ?_, hA.mulVec_star_of_isSingularTriplet_one hv ht⟩
  have hn := ht.1; rw [h0] at hn; simp at hn

omit [DecidableEq n] in
/-- Any unit coneigenvector `u` with coneigenvalue `Complex.exp (-α * Complex.I)` produces a
collapsed singular triplet `(u, Complex.exp (α * Complex.I) • star u, 1)`. -/
theorem isSingularTriplet_of_isConeigenpair_exp {A : Matrix n n ℂ}
    {u : n → ℂ} {α : ℝ} (hu : ‖WithLp.toLp 2 u‖ = 1)
    (hcone : IsConeigenpair A (Complex.exp (-(α : ℂ) * Complex.I)) u) :
    IsSingularTriplet A u (Complex.exp ((α : ℂ) * Complex.I) • star u) 1 := by
  have hv_norm : ‖WithLp.toLp 2 (Complex.exp ((α : ℂ) * Complex.I) • star u)‖ = 1 := by
    change ‖Complex.exp ((α : ℂ) * Complex.I) • WithLp.toLp 2 (star u)‖ = 1
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_toLp_star, hu]
  refine ⟨hu, hv_norm, zero_le_one, ?_⟩
  rw [Matrix.mulVec_smul, hcone.mulVec_star, smul_smul, exp_phase_mul_conj_phase, one_smul,
    Complex.ofReal_one, one_smul]

/-- For a coninvolutory matrix `A`, a unit coneigenvector `u` in `ker (A * Aᴴ - 1)` with
coneigenvalue `Complex.exp (-α * Complex.I)` yields a collapsed full singular triplet
`(u, Complex.exp (α * Complex.I) • star u, 1)`. -/
theorem IsConinvolutory.isFullSingularTriplet_of_isConeigenpair_exp {A : Matrix n n ℂ}
    (hA : IsConinvolutory A) {u : n → ℂ} {α : ℝ} (hu : ‖WithLp.toLp 2 u‖ = 1)
    (hgram : (A * Aᴴ) *ᵥ u = u) (hcone : IsConeigenpair A (Complex.exp (-(α : ℂ) * Complex.I)) u) :
    IsFullSingularTriplet A u (Complex.exp ((α : ℂ) * Complex.I) • star u) 1 := by
  have htrip := isSingularTriplet_of_isConeigenpair_exp hu hcone
  have hAv : A *ᵥ (Complex.exp ((α : ℂ) * Complex.I) • star u) = u := by simpa using htrip.2.2.2
  have hAinv : A⁻¹ * A = 1 :=
    Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit)
  refine ⟨htrip, ?_⟩
  rw [Complex.ofReal_one, one_smul]
  calc Aᴴ *ᵥ u = (A⁻¹ * A) *ᵥ (Aᴴ *ᵥ u) := by rw [hAinv, Matrix.one_mulVec]
    _ = A⁻¹ *ᵥ ((A * Aᴴ) *ᵥ u) := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = A⁻¹ *ᵥ (A *ᵥ (Complex.exp ((α : ℂ) * Complex.I) • star u)) := by rw [hgram, hAv]
    _ = Complex.exp ((α : ℂ) * Complex.I) • star u := by
        rw [Matrix.mulVec_mulVec, hAinv, Matrix.one_mulVec]

/-- On singular value `1`, `(u, v, 1)` is a singular triplet of a coninvolutory matrix `A` iff
`(star v, star u, 1)` is. -/
theorem IsConinvolutory.isSingularTriplet_one_pair_iff {A : Matrix n n ℂ} (hA : IsConinvolutory A)
    {u v : n → ℂ} : IsSingularTriplet A u v 1 ↔ IsSingularTriplet A (star v) (star u) 1 := by
  simpa using hA.isSingularTriplet_iff (u := u) (v := v) (σ := 1)

end TripletCollapse

/-! ### 2. Canonical Block Matrices (Eq. (4.1), Eq. (4.2)) -/

section CanonicalBlockForms

/-- Complex canonical singular-value diagonal matrix `Σ = diag(S, I_μ, I_δ, S⁻¹, I_μ, I_η)`. -/
noncomputable abbrev coninvolSigma (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    (s : Fin ν → ℝ) : Matrix (Fin n) (Fin n) ℂ := involSigma ν μ δ η h s

/-- Definitional expansion of `coninvolSigma`. -/
theorem coninvolSigma_def (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    (s : Fin ν → ℝ) : coninvolSigma ν μ δ η h s = involSigma ν μ δ η h s := by rfl

/-- Diagonal unitary phase block `D_δ = diag(exp(i α₁_0), ..., exp(i α₁_{δ-1}))`. -/
noncomputable def coninvolD {δ : ℕ} (α₁ : Fin δ → ℝ) : Matrix (Fin δ) (Fin δ) ℂ :=
  diagonal fun i ↦ Complex.exp ((α₁ i : ℂ) * Complex.I)

/-- Definitional expansion of `coninvolD`. -/
theorem coninvolD_def {δ : ℕ} (α₁ : Fin δ → ℝ) :
    coninvolD α₁ = diagonal fun i ↦ Complex.exp ((α₁ i : ℂ) * Complex.I) := by rfl

/-- Entry evaluation of `coninvolD`. -/
@[simp, grind =] theorem coninvolD_apply {δ : ℕ} (α₁ : Fin δ → ℝ) (i j : Fin δ) :
    coninvolD α₁ i j = if i = j then Complex.exp ((α₁ i : ℂ) * Complex.I) else 0 := by
  by_cases hij : i = j <;> simp [coninvolD, hij]

/-- Diagonal unitary phase block `E_η = diag(exp(i α₂_0), ..., exp(i α₂_{η-1}))`. -/
noncomputable def coninvolE {η : ℕ} (α₂ : Fin η → ℝ) : Matrix (Fin η) (Fin η) ℂ :=
  diagonal fun i ↦ Complex.exp ((α₂ i : ℂ) * Complex.I)

/-- Definitional expansion of `coninvolE`. -/
theorem coninvolE_def {η : ℕ} (α₂ : Fin η → ℝ) :
    coninvolE α₂ = diagonal fun i ↦ Complex.exp ((α₂ i : ℂ) * Complex.I) := by rfl

/-- Entry evaluation of `coninvolE`. -/
@[simp, grind =] theorem coninvolE_apply {η : ℕ} (α₂ : Fin η → ℝ) (i j : Fin η) :
    coninvolE α₂ i j = if i = j then Complex.exp ((α₂ i : ℂ) * Complex.I) else 0 := by
  by_cases hij : i = j <;> simp [coninvolE, hij]

/-- Phase vector on the six-block index type (`1` on `ν, μ` blocks, `exp(i α₁)` on `δ`,
`exp(i α₂)` on `η`). -/
noncomputable def coninvolPhaseVec {ν μ δ η : ℕ} (α₁ : Fin δ → ℝ) (α₂ : Fin η → ℝ) :
    Fin ν ⊕ Fin μ ⊕ Fin δ ⊕ Fin ν ⊕ Fin μ ⊕ Fin η → ℂ
  | Sum.inl _ => 1
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr (Sum.inl i)) => Complex.exp ((α₁ i : ℂ) * Complex.I)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => 1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))) => 1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))) => Complex.exp ((α₂ i : ℂ) * Complex.I)

/-- Evaluation of `coninvolPhaseVec` on block 1 (`Fin ν`). -/
@[simp] theorem coninvolPhaseVec_b1 {ν μ δ η : ℕ} (α₁ : Fin δ → ℝ) (α₂ : Fin η → ℝ) (j : Fin ν) :
    coninvolPhaseVec (ν := ν) (μ := μ) α₁ α₂ (Sum.inl j) = 1 := by rfl

/-- Evaluation of `coninvolPhaseVec` on block 2 (`Fin μ`). -/
@[simp] theorem coninvolPhaseVec_b2 {ν μ δ η : ℕ} (α₁ : Fin δ → ℝ) (α₂ : Fin η → ℝ) (j : Fin μ) :
    coninvolPhaseVec (ν := ν) (μ := μ) α₁ α₂ (Sum.inr (Sum.inl j)) = 1 := by rfl

/-- Evaluation of `coninvolPhaseVec` on block 3 (`Fin δ`). -/
@[simp] theorem coninvolPhaseVec_b3 {ν μ δ η : ℕ} (α₁ : Fin δ → ℝ) (α₂ : Fin η → ℝ) (i : Fin δ) :
    coninvolPhaseVec (ν := ν) (μ := μ) α₁ α₂ (Sum.inr (Sum.inr (Sum.inl i))) =
      Complex.exp ((α₁ i : ℂ) * Complex.I) := by rfl

/-- Evaluation of `coninvolPhaseVec` on block 4 (`Fin ν`). -/
@[simp] theorem coninvolPhaseVec_b4 {ν μ δ η : ℕ} (α₁ : Fin δ → ℝ) (α₂ : Fin η → ℝ) (j : Fin ν) :
    coninvolPhaseVec (ν := ν) (μ := μ) α₁ α₂
      (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))) = 1 := by rfl

/-- Evaluation of `coninvolPhaseVec` on block 5 (`Fin μ`). -/
@[simp] theorem coninvolPhaseVec_b5 {ν μ δ η : ℕ} (α₁ : Fin δ → ℝ) (α₂ : Fin η → ℝ) (j : Fin μ) :
    coninvolPhaseVec (ν := ν) (μ := μ) α₁ α₂
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))) = 1 := by rfl

/-- Evaluation of `coninvolPhaseVec` on block 6 (`Fin η`). -/
@[simp] theorem coninvolPhaseVec_b6 {ν μ δ η : ℕ} (α₁ : Fin δ → ℝ) (α₂ : Fin η → ℝ) (i : Fin η) :
    coninvolPhaseVec (ν := ν) (μ := μ) α₁ α₂
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))) =
      Complex.exp ((α₂ i : ℂ) * Complex.I) := by rfl

/-- `coninvolPhaseVec` is invariant under the block-swap involution `involSwapPerm`. -/
theorem coninvolPhaseVec_swap {ν μ δ η : ℕ} (α₁ : Fin δ → ℝ) (α₂ : Fin η → ℝ) (x : _) :
    coninvolPhaseVec α₁ α₂ (involSwapPerm ν μ δ η x) = coninvolPhaseVec α₁ α₂ x := by
  rcases x with i | (i | (i | (i | (i | i))))
  · rw [involSwapPerm_b1]; rfl
  · rw [involSwapPerm_b2]; rfl
  · rw [involSwapPerm_b3]
  · rw [involSwapPerm_b4]; rfl
  · rw [involSwapPerm_b5]; rfl
  · rw [involSwapPerm_b6]

/-- Every entry of `coninvolPhaseVec` has unit modulus (`z * star z = 1`). -/
theorem coninvolPhaseVec_mul_star {ν μ δ η : ℕ} (α₁ : Fin δ → ℝ) (α₂ : Fin η → ℝ) (x : _) :
    coninvolPhaseVec (ν := ν) (μ := μ) α₁ α₂ x *
      star (coninvolPhaseVec (ν := ν) (μ := μ) α₁ α₂ x) = 1 := by
  rcases x with i | (i | (i | (i | (i | i)))) <;> simp only [coninvolPhaseVec, star_one, mul_one]
  · rw [star_exp_phase, exp_phase_mul_conj_phase]
  · rw [star_exp_phase, exp_phase_mul_conj_phase]

/-- Six-block matrix `T` prior to reindexing to `Fin n`. -/
noncomputable def coninvolTBlock (ν μ δ η : ℕ) (α₁ : Fin δ → ℝ) (α₂ : Fin η → ℝ) :
    Matrix (Fin ν ⊕ Fin μ ⊕ Fin δ ⊕ Fin ν ⊕ Fin μ ⊕ Fin η)
      (Fin ν ⊕ Fin μ ⊕ Fin δ ⊕ Fin ν ⊕ Fin μ ⊕ Fin η) ℂ :=
  Matrix.of fun i j ↦ if involSwapPerm ν μ δ η i = j then coninvolPhaseVec α₁ α₂ i else 0

/-- Entry evaluation of `coninvolTBlock`. -/
@[simp, grind =] theorem coninvolTBlock_apply (ν μ δ η : ℕ) (α₁ : Fin δ → ℝ) (α₂ : Fin η → ℝ)
    (i j : Fin ν ⊕ Fin μ ⊕ Fin δ ⊕ Fin ν ⊕ Fin μ ⊕ Fin η) :
    coninvolTBlock ν μ δ η α₁ α₂ i j =
      if involSwapPerm ν μ δ η i = j then coninvolPhaseVec α₁ α₂ i else 0 := by rfl

/-- Canonical unitary symmetric matrix `T` from the coninvolutory SVD `U = \overline{V} * T`
(Eq. (4.1)). -/
noncomputable def coninvolT (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    (α₁ : Fin δ → ℝ) (α₂ : Fin η → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.reindex (involBlockEquiv ν μ δ η h) (involBlockEquiv ν μ δ η h)
    (coninvolTBlock ν μ δ η α₁ α₂)

/-- Definitional expansion of `coninvolT`. -/
theorem coninvolT_def (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    (α₁ : Fin δ → ℝ) (α₂ : Fin η → ℝ) :
    coninvolT ν μ δ η h α₁ α₂ =
      Matrix.reindex (involBlockEquiv ν μ δ η h) (involBlockEquiv ν μ δ η h)
        (coninvolTBlock ν μ δ η α₁ α₂) := by rfl

/-- `coninvolT` is complex symmetric (`Tᵀ = T`). -/
@[simp, grind =] theorem coninvolT_transpose (ν μ δ η : ℕ) {n : ℕ}
    (h : ν + μ + δ + (ν + μ + η) = n) (α₁ : Fin δ → ℝ) (α₂ : Fin η → ℝ) :
    (coninvolT ν μ δ η h α₁ α₂)ᵀ = coninvolT ν μ δ η h α₁ α₂ := by
  rw [coninvolT, reindex_apply, transpose_submatrix]; congr 1; ext i j
  simp only [transpose_apply, coninvolTBlock, of_apply]
  have hiff : involSwapPerm ν μ δ η j = i ↔ involSwapPerm ν μ δ η i = j := by
    constructor <;> intro h0 <;> subst h0 <;> exact involSwapPerm_involutive ν μ δ η _
  by_cases h0 : involSwapPerm ν μ δ η j = i
  · subst h0; simp only [↓reduceIte, involSwapPerm_involutive, coninvolPhaseVec_swap]
  · simp only [h0, mt hiff.mpr h0, ↓reduceIte]

/-- Entrywise conjugation of `coninvolT` equals `coninvolTᴴ`. -/
theorem coninvolT_map_conj (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    (α₁ : Fin δ → ℝ) (α₂ : Fin η → ℝ) :
    (coninvolT ν μ δ η h α₁ α₂).map (starRingEnd ℂ) = (coninvolT ν μ δ η h α₁ α₂)ᴴ := by
  rw [conjTranspose_eq_map_conj_transpose, ← transpose_map, coninvolT_transpose]

/-- `coninvolT` is unitary (`coninvolT ∈ unitaryGroup (Fin n) ℂ`). -/
theorem coninvolT_mem_unitaryGroup (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    (α₁ : Fin δ → ℝ) (α₂ : Fin η → ℝ) :
    coninvolT ν μ δ η h α₁ α₂ ∈ unitaryGroup (Fin n) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, ← coninvolT_map_conj, coninvolT, reindex_apply]
  have hmap : ((coninvolTBlock ν μ δ η α₁ α₂).submatrix
      (involBlockEquiv ν μ δ η h).symm (involBlockEquiv ν μ δ η h).symm).map (starRingEnd ℂ) =
      ((coninvolTBlock ν μ δ η α₁ α₂).map (starRingEnd ℂ)).submatrix
        (involBlockEquiv ν μ δ η h).symm (involBlockEquiv ν μ δ η h).symm := by ext i j; simp
  rw [hmap, submatrix_mul_equiv, ← submatrix_one_equiv (involBlockEquiv ν μ δ η h).symm]
  congr 1; ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (involSwapPerm ν μ δ η i)
    (fun k _ hk ↦ by simp [coninvolTBlock, hk.symm]) (by simp)]
  simp only [coninvolTBlock, of_apply, map_apply, ↓reduceIte, involSwapPerm_involutive,
    Matrix.one_apply, coninvolPhaseVec_swap]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]; exact coninvolPhaseVec_mul_star α₁ α₂ i
  · simp only [hij, ↓reduceIte, map_zero, mul_zero]

/-- `coninvolT` is coninvolutory (`coninvolT * coninvolT.map star = 1`). -/
theorem coninvolT_isConinvolutory (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    (α₁ : Fin δ → ℝ) (α₂ : Fin η → ℝ) :
    IsConinvolutory (coninvolT ν μ δ η h α₁ α₂) := by
  rw [isConinvolutory_iff, coninvolT_map_conj, ← star_eq_conjTranspose]
  exact mem_unitaryGroup_iff.mp (coninvolT_mem_unitaryGroup ν μ δ η h α₁ α₂)

/-- Canonical matrix product `T * Σ` (Eq. (4.2)). -/
noncomputable def coninvolTSigma (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    (s : Fin ν → ℝ) (α₁ : Fin δ → ℝ) (α₂ : Fin η → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  coninvolT ν μ δ η h α₁ α₂ * coninvolSigma ν μ δ η h s

/-- Definitional expansion of `coninvolTSigma`. -/
theorem coninvolTSigma_def (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    (s : Fin ν → ℝ) (α₁ : Fin δ → ℝ) (α₂ : Fin η → ℝ) :
    coninvolTSigma ν μ δ η h s α₁ α₂ =
      coninvolT ν μ δ η h α₁ α₂ * coninvolSigma ν μ δ η h s := by rfl

/-- `coninvolTSigma` is coninvolutory whenever every entry of `s` is nonzero. -/
theorem coninvolTSigma_isConinvolutory (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    {s : Fin ν → ℝ} (hs : ∀ j, s j ≠ 0) (α₁ : Fin δ → ℝ) (α₂ : Fin η → ℝ) :
    IsConinvolutory (coninvolTSigma ν μ δ η h s α₁ α₂) := by
  let e := involBlockEquiv ν μ δ η h
  have hSig_conj : (coninvolSigma ν μ δ η h s).map (starRingEnd ℂ) =
      coninvolSigma ν μ δ η h s := by
    ext i j; rw [coninvolSigma, involSigma_def]; by_cases hij : i = j <;> simp [hij]
  have hswap_sig : ∀ x, involSigmaVec (μ := μ) (δ := δ) (η := η) s (involSwapPerm ν μ δ η x) *
      involSigmaVec s x = 1 := by
    intro x; rcases x with j | (j | (j | (j | (j | j))))
    · rw [involSwapPerm_b1, involSigmaVec_b4, involSigmaVec_b1]; exact inv_mul_cancel₀ (hs j)
    · rw [involSwapPerm_b2, involSigmaVec_b5, involSigmaVec_b2, mul_one]
    · rw [involSwapPerm_b3, involSigmaVec_b3, mul_one]
    · rw [involSwapPerm_b4, involSigmaVec_b1, involSigmaVec_b4]; exact mul_inv_cancel₀ (hs j)
    · rw [involSwapPerm_b5, involSigmaVec_b2, involSigmaVec_b5, mul_one]
    · rw [involSwapPerm_b6, involSigmaVec_b6, mul_one]
  have hcomm : coninvolSigma ν μ δ η h s * (coninvolT ν μ δ η h α₁ α₂).map (starRingEnd ℂ) *
      coninvolSigma ν μ δ η h s = (coninvolT ν μ δ η h α₁ α₂).map (starRingEnd ℂ) := by
    ext i j
    rw [coninvolSigma, involSigma_def, coninvolT, reindex_apply,
      show involBlockEquiv ν μ δ η h = e from rfl]
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, map_apply, submatrix_apply,
      coninvolTBlock, of_apply]
    by_cases hsw : involSwapPerm ν μ δ η (e.symm i) = e.symm j
    · simp only [hsw, ↓reduceIte]
      have h1 : (involSigmaVec s (e.symm i) : ℂ) *
          (starRingEnd ℂ) (coninvolPhaseVec α₁ α₂ (e.symm i)) *
          (involSigmaVec s (e.symm j) : ℂ) =
          (starRingEnd ℂ) (coninvolPhaseVec α₁ α₂ (e.symm i)) *
            (((involSigmaVec s (e.symm i) * involSigmaVec s (e.symm j) : ℝ) : ℂ)) := by
        push_cast; ring
      rw [h1, ← hsw, mul_comm (involSigmaVec s (e.symm i)), hswap_sig, Complex.ofReal_one, mul_one]
    · simp only [hsw, ↓reduceIte, map_zero, mul_zero, zero_mul]
  rw [isConinvolutory_iff, coninvolTSigma, map_conj_mul, hSig_conj]
  calc coninvolT ν μ δ η h α₁ α₂ * coninvolSigma ν μ δ η h s *
        ((coninvolT ν μ δ η h α₁ α₂).map (starRingEnd ℂ) * coninvolSigma ν μ δ η h s)
      = coninvolT ν μ δ η h α₁ α₂ * (coninvolSigma ν μ δ η h s *
          (coninvolT ν μ δ η h α₁ α₂).map (starRingEnd ℂ) *
          coninvolSigma ν μ δ η h s) := by simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [hcomm]; exact isConinvolutory_iff.mp (coninvolT_isConinvolutory ν μ δ η h α₁ α₂)

/-- Diagonal similarity factor `Z₀ = diag(S^{-1/2}, I_μ, I_δ, S^{1/2}, I_μ, I_η)`. -/
noncomputable abbrev coninvolZFactor (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    (s : Fin ν → ℝ) : Matrix (Fin n) (Fin n) ℂ := involZDiag ν μ δ η h s

/-- Full consimilarity factor `Z = V * Z₀` satisfying `A = \overline{Z} * T * Z⁻¹`. -/
noncomputable abbrev coninvolZ (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    (V : unitaryGroup (Fin n) ℂ) (s : Fin ν → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  involZ ν μ δ η h V s

/-- Diagonal consimilarity relation `\overline{Z₀} * T * Z₀⁻¹ = T * Σ`. -/
theorem coninvolZFactor_map_conj_mul_coninvolT_mul_inv (ν μ δ η : ℕ) {n : ℕ}
    (h : ν + μ + δ + (ν + μ + η) = n) {s : Fin ν → ℝ} (hs : ∀ j, 0 < s j)
    (α₁ : Fin δ → ℝ) (α₂ : Fin η → ℝ) :
    (coninvolZFactor ν μ δ η h s).map (starRingEnd ℂ) * coninvolT ν μ δ η h α₁ α₂ *
        (coninvolZFactor ν μ δ η h s)⁻¹ =
      coninvolTSigma ν μ δ η h s α₁ α₂ := by
  let e := involBlockEquiv ν μ δ η h
  have hZ_real : (coninvolZFactor ν μ δ η h s).map (starRingEnd ℂ) =
      coninvolZFactor ν μ δ η h s := by
    ext i j; rw [coninvolZFactor, involZDiag_def]; by_cases hij : i = j <;> simp [hij]
  have hne : ∀ i : Fin n, (involZVec s (e.symm i) : ℂ) ≠ 0 := fun i ↦ by
    rw [Complex.ofReal_ne_zero]; rcases e.symm i with j | (j | (j | (j | (j | j))))
    · rw [involZVec_b1]; exact inv_ne_zero (Real.sqrt_pos.mpr (hs j)).ne'
    · rw [involZVec_b2]; exact one_ne_zero
    · rw [involZVec_b3]; exact one_ne_zero
    · rw [involZVec_b4]; exact (Real.sqrt_pos.mpr (hs j)).ne'
    · rw [involZVec_b5]; exact one_ne_zero
    · rw [involZVec_b6]; exact one_ne_zero
  have hinv : (coninvolZFactor ν μ δ η h s)⁻¹ =
      diagonal fun i ↦ ((involZVec s (e.symm i) : ℂ))⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [coninvolZFactor, involZDiag_def, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i; exact mul_inv_cancel₀ (hne i)
  rw [hZ_real, hinv, coninvolZFactor, involZDiag_def, coninvolTSigma, coninvolT, coninvolSigma,
    involSigma_def, reindex_apply, show involBlockEquiv ν μ δ η h = e from rfl]
  ext i j
  simp only [submatrix_apply, coninvolTBlock, of_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hsw : involSwapPerm ν μ δ η (e.symm i) = e.symm j
  · simp only [hsw, ↓reduceIte]
    have hZ : involZVec (μ := μ) (δ := δ) (η := η) s (e.symm i) *
        (involZVec s (e.symm j))⁻¹ = involSigmaVec s (e.symm j) := by
      rw [← hsw]; rcases e.symm i with a | (a | (a | (a | (a | a))))
      · rw [involSwapPerm_b1, involZVec_b1, involZVec_b4, involSigmaVec_b4, ← mul_inv,
          Real.mul_self_sqrt (hs a).le]
      · rw [involSwapPerm_b2, involZVec_b2, involZVec_b5, involSigmaVec_b5, inv_one, mul_one]
      · rw [involSwapPerm_b3, involZVec_b3, involSigmaVec_b3, inv_one, mul_one]
      · rw [involSwapPerm_b4, involZVec_b4, involZVec_b1, involSigmaVec_b1, inv_inv,
          Real.mul_self_sqrt (hs a).le]
      · rw [involSwapPerm_b5, involZVec_b5, involZVec_b2, involSigmaVec_b2, inv_one, mul_one]
      · rw [involSwapPerm_b6, involZVec_b6, involSigmaVec_b6, inv_one, mul_one]
    have hZ_c : (involZVec s (e.symm i) : ℂ) * ((involZVec s (e.symm j) : ℂ))⁻¹ =
        (involSigmaVec s (e.symm j) : ℂ) := by exact_mod_cast hZ
    calc (involZVec s (e.symm i) : ℂ) * coninvolPhaseVec α₁ α₂ (e.symm i) *
          ((involZVec s (e.symm j) : ℂ))⁻¹
        = coninvolPhaseVec α₁ α₂ (e.symm i) *
            ((involZVec s (e.symm i) : ℂ) * ((involZVec s (e.symm j) : ℂ))⁻¹) := by ring
      _ = coninvolPhaseVec α₁ α₂ (e.symm i) * (involSigmaVec s (e.symm j) : ℂ) := by rw [hZ_c]
  · simp only [hsw, ↓reduceIte, mul_zero, zero_mul]

/-- Full consimilarity relation `\overline{Z} * T * Z⁻¹ = \overline{V} * (T * Σ) * Vᴴ` for
`Z = V * Z₀`. -/
theorem coninvolZ_map_conj_mul_coninvolT_mul_inv (ν μ δ η : ℕ) {n : ℕ}
    (h : ν + μ + δ + (ν + μ + η) = n) (V : unitaryGroup (Fin n) ℂ) {s : Fin ν → ℝ}
    (hs : ∀ j, 0 < s j) (α₁ : Fin δ → ℝ) (α₂ : Fin η → ℝ) :
    (coninvolZ ν μ δ η h V s).map (starRingEnd ℂ) * coninvolT ν μ δ η h α₁ α₂ *
        (coninvolZ ν μ δ η h V s)⁻¹ =
      (V : Matrix (Fin n) (Fin n) ℂ).map (starRingEnd ℂ) *
        coninvolTSigma ν μ δ η h s α₁ α₂ * (V : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
  have hinv : (coninvolZ ν μ δ η h V s)⁻¹ =
      (coninvolZFactor ν μ δ η h s)⁻¹ * (V : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
    rw [coninvolZ, involZ_def, Matrix.mul_inv_rev, coe_unitary_inv]
  rw [hinv, coninvolZ, involZ_def,
    map_conj_mul (V : Matrix (Fin n) (Fin n) ℂ) (coninvolZFactor ν μ δ η h s)]
  calc (V : Matrix (Fin n) (Fin n) ℂ).map (starRingEnd ℂ) *
        (coninvolZFactor ν μ δ η h s).map (starRingEnd ℂ) *
        coninvolT ν μ δ η h α₁ α₂ *
        ((coninvolZFactor ν μ δ η h s)⁻¹ * (V : Matrix (Fin n) (Fin n) ℂ)ᴴ)
      = (V : Matrix (Fin n) (Fin n) ℂ).map (starRingEnd ℂ) *
          ((coninvolZFactor ν μ δ η h s).map (starRingEnd ℂ) * coninvolT ν μ δ η h α₁ α₂ *
            (coninvolZFactor ν μ δ η h s)⁻¹) * (V : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = (V : Matrix (Fin n) (Fin n) ℂ).map (starRingEnd ℂ) *
          coninvolTSigma ν μ δ η h s α₁ α₂ * (V : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
        rw [coninvolZFactor_map_conj_mul_coninvolT_mul_inv ν μ δ η h hs α₁ α₂]

private noncomputable def coninvolTFourBlock (k δ η : ℕ) (α₁ : Fin δ → ℝ) (α₂ : Fin η → ℝ) :
    Matrix (Fin k ⊕ Fin δ ⊕ Fin k ⊕ Fin η) (Fin k ⊕ Fin δ ⊕ Fin k ⊕ Fin η) ℂ :=
  Matrix.of fun r c ↦ match r, c with
    | Sum.inl i, Sum.inr (Sum.inr (Sum.inl j)) => if i = j then 1 else 0
    | Sum.inr (Sum.inl i), Sum.inr (Sum.inl j) =>
        if i = j then Complex.exp ((α₁ i : ℂ) * Complex.I) else 0
    | Sum.inr (Sum.inr (Sum.inl i)), Sum.inl j => if i = j then 1 else 0
    | Sum.inr (Sum.inr (Sum.inr i)), Sum.inr (Sum.inr (Sum.inr j)) =>
        if i = j then Complex.exp ((α₂ i : ℂ) * Complex.I) else 0
    | _, _ => 0

private lemma coninvolTBlock_eq_four (ν μ δ η : ℕ) (α₁ : Fin δ → ℝ) (α₂ : Fin η → ℝ)
    (x y : Fin ν ⊕ Fin μ ⊕ Fin δ ⊕ Fin ν ⊕ Fin μ ⊕ Fin η) :
    coninvolTBlock ν μ δ η α₁ α₂ x y =
      coninvolTFourBlock (ν + μ) δ η α₁ α₂
        (involSixToFourEquiv ν μ δ η x) (involSixToFourEquiv ν μ δ η y) := by
  rcases x with r1 | (r2 | (r3 | (r4 | (r5 | r6)))) <;>
    rcases y with c1 | (c2 | (c3 | (c4 | (c5 | c6)))) <;>
    simp only [coninvolTBlock, coninvolPhaseVec, coninvolTFourBlock, of_apply,
      involSwapPerm_b1, involSwapPerm_b2, involSwapPerm_b3,
      involSwapPerm_b4, involSwapPerm_b5, involSwapPerm_b6,
      involSixToFourEquiv_b1, involSixToFourEquiv_b2, involSixToFourEquiv_b3,
      involSixToFourEquiv_b4, involSixToFourEquiv_b5, involSixToFourEquiv_b6,
      Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte,
      finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.ext_iff,
      Fin.val_castAdd, Fin.val_natAdd, Nat.add_left_cancel_iff]
  all_goals split_ifs with hEq <;> [omega; rfl]

private lemma coninvolT_eq_reindex_four (ν μ δ η : ℕ) {n : ℕ}
    (h : ν + μ + δ + (ν + μ + η) = n) (α₁ : Fin δ → ℝ) (α₂ : Fin η → ℝ) :
    let e4 := involFourBlockEquiv (ν + μ) δ η h
    coninvolT ν μ δ η h α₁ α₂ = Matrix.reindex e4 e4 (coninvolTFourBlock (ν + μ) δ η α₁ α₂) := by
  intro e4; rw [coninvolT, ← involFourBlockEquiv_comp_sixToFour ν μ δ η h]
  let g := involSixToFourEquiv ν μ δ η
  change Matrix.reindex (g.trans e4) (g.trans e4) _ = Matrix.reindex e4 e4 _
  ext a b; simp only [reindex_apply, submatrix_apply, Equiv.symm_trans_apply]
  rw [coninvolTBlock_eq_four, g.apply_symm_apply, g.apply_symm_apply]

/-- Four-block unitary matrix `P` prior to reindexing to `Fin n`. -/
noncomputable def coninvolPBlock (k δ η : ℕ) (α₁ : Fin δ → ℝ) (α₂ : Fin η → ℝ) :
    Matrix (Fin k ⊕ Fin δ ⊕ Fin k ⊕ Fin η) (Fin k ⊕ Fin δ ⊕ Fin k ⊕ Fin η) ℂ :=
  Matrix.of fun r c ↦ match r, c with
    | Sum.inl i, Sum.inl j => if i = j then ((Real.sqrt 2)⁻¹ : ℝ) else 0
    | Sum.inl i, Sum.inr (Sum.inr (Sum.inl j)) => if i = j then ((Real.sqrt 2)⁻¹ : ℝ) else 0
    | Sum.inr (Sum.inl i), Sum.inr (Sum.inl j) =>
        if i = j then Complex.exp (-((α₁ i / 2 : ℝ) : ℂ) * Complex.I) else 0
    | Sum.inr (Sum.inr (Sum.inl i)), Sum.inl j =>
        if i = j then -Complex.I * ((Real.sqrt 2)⁻¹ : ℝ) else 0
    | Sum.inr (Sum.inr (Sum.inl i)), Sum.inr (Sum.inr (Sum.inl j)) =>
        if i = j then Complex.I * ((Real.sqrt 2)⁻¹ : ℝ) else 0
    | Sum.inr (Sum.inr (Sum.inr i)), Sum.inr (Sum.inr (Sum.inr j)) =>
        if i = j then Complex.exp (-((α₂ i / 2 : ℝ) : ℂ) * Complex.I) else 0
    | _, _ => 0

private lemma star_ite_zero (p : Prop) [Decidable p] (z : ℂ) :
    star (if p then z else 0) = if p then star z else 0 := by split_ifs <;> simp

private lemma inv_sqrt2_mul_self :
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; push_cast; rfl

private lemma exp_neg_half_mul_conj (θ : ℝ) :
    Complex.exp (-(↑(θ / 2) * Complex.I)) *
      (starRingEnd ℂ) (Complex.exp (-(↑(θ / 2) * Complex.I))) = 1 := by
  rw [← Complex.exp_conj, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
  have h0 : -(↑(θ / 2) * Complex.I) + -(↑(θ / 2) * -Complex.I) = 0 := by ring
  rw [h0, Complex.exp_zero]

private lemma coninvolPBlock_mul_conjTranspose (k δ η : ℕ) (α₁ : Fin δ → ℝ) (α₂ : Fin η → ℝ) :
    coninvolPBlock k δ η α₁ α₂ * (coninvolPBlock k δ η α₁ α₂)ᴴ = 1 := by
  have hsq1 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 + (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = 1 := by
    rw [sq, inv_sqrt2_mul_self]; norm_num
  have hsq2 : -(Complex.I * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ 2 +
      -(Complex.I * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ 2 = 1 := by
    rw [mul_pow, Complex.I_sq]; linear_combination hsq1
  ext r c
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  rcases r with i | (i | (i | i)) <;> rcases c with j | (j | (j | j)) <;>
    simp only [coninvolPBlock, conjTranspose_apply, of_apply, Matrix.one_apply,
      ite_mul, mul_ite, zero_mul, mul_zero, neg_mul,
      star_zero, star_neg, star_mul', star_ite_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, add_zero, zero_add,
      Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq]
  all_goals
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, Complex.star_def, Complex.conj_I, Complex.conj_ofReal,
        exp_neg_half_mul_conj, neg_mul, mul_neg, neg_neg, ← sq, neg_add_cancel, add_neg_cancel,
        hsq1, hsq2]
    · simp only [hij, ↓reduceIte, add_zero]

private lemma coninvolPBlock_mul_T_mul_transpose (k δ η : ℕ) (α₁ : Fin δ → ℝ) (α₂ : Fin η → ℝ) :
    coninvolPBlock k δ η α₁ α₂ * coninvolTFourBlock k δ η α₁ α₂ *
      (coninvolPBlock k δ η α₁ α₂)ᵀ = 1 := by
  have hsq1 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 + (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = 1 := by
    rw [sq, inv_sqrt2_mul_self]; norm_num
  have hsq2 : -(Complex.I * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ 2 +
      -(Complex.I * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ 2 = 1 := by
    rw [mul_pow, Complex.I_sq]; linear_combination hsq1
  have hphase {m : ℕ} (α : Fin m → ℝ) (i : Fin m) :
      Complex.exp (-(((α i / 2 : ℝ) : ℂ) * Complex.I)) * Complex.exp ((α i : ℂ) * Complex.I) *
        Complex.exp (-(((α i / 2 : ℝ) : ℂ) * Complex.I)) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    have h0 : -(((α i / 2 : ℝ) : ℂ) * Complex.I) + (α i : ℂ) * Complex.I +
        -(((α i / 2 : ℝ) : ℂ) * Complex.I) = 0 := by push_cast; ring
    rw [h0, Complex.exp_zero]
  ext r c
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Matrix.mul_apply, Fintype.sum_sum_type]
  rcases r with i | (i | (i | i)) <;> rcases c with j | (j | (j | j)) <;>
    simp only [coninvolPBlock, coninvolTFourBlock, transpose_apply, of_apply, Matrix.one_apply,
      ite_mul, mul_ite, zero_mul, mul_zero, neg_mul, mul_neg, neg_zero,
      mul_one, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.sum_const_zero, add_zero, zero_add, Sum.inl.injEq, Sum.inr.injEq,
      reduceCtorEq]
  all_goals
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, hphase, ← sq, neg_add_cancel, add_neg_cancel, hsq1, hsq2]
    · simp only [hij, ↓reduceIte, neg_zero, add_zero]

/-- Unitary matrix `P` satisfying `P * coninvolT * Pᵀ = 1`. -/
noncomputable def coninvolP (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    (α₁ : Fin δ → ℝ) (α₂ : Fin η → ℝ) : unitaryGroup (Fin n) ℂ :=
  let e4 := involFourBlockEquiv (ν + μ) δ η h
  ⟨Matrix.reindex e4 e4 (coninvolPBlock (ν + μ) δ η α₁ α₂),
    (mem_unitaryGroup_iff).mpr <| by
      rw [star_eq_conjTranspose, reindex_apply, conjTranspose_submatrix, submatrix_mul_equiv,
        coninvolPBlock_mul_conjTranspose, submatrix_one_equiv]⟩

/-- Definitional expansion of `coninvolP`. -/
theorem coninvolP_def (ν μ δ η : ℕ) {n : ℕ} (h : ν + μ + δ + (ν + μ + η) = n)
    (α₁ : Fin δ → ℝ) (α₂ : Fin η → ℝ) :
    (coninvolP ν μ δ η h α₁ α₂ : Matrix (Fin n) (Fin n) ℂ) =
      Matrix.reindex (involFourBlockEquiv (ν + μ) δ η h) (involFourBlockEquiv (ν + μ) δ η h)
        (coninvolPBlock (ν + μ) δ η α₁ α₂) := by rfl

/-- `P * T * Pᵀ = 1` for the canonical unitary matrix `P = coninvolP` and `T = coninvolT`. -/
theorem coninvolP_mul_coninvolT_mul_transpose (ν μ δ η : ℕ) {n : ℕ}
    (h : ν + μ + δ + (ν + μ + η) = n) (α₁ : Fin δ → ℝ) (α₂ : Fin η → ℝ) :
    (coninvolP ν μ δ η h α₁ α₂ : Matrix (Fin n) (Fin n) ℂ) * coninvolT ν μ δ η h α₁ α₂ *
      (coninvolP ν μ δ η h α₁ α₂ : Matrix (Fin n) (Fin n) ℂ)ᵀ = 1 := by
  let e4 := involFourBlockEquiv (ν + μ) δ η h
  rw [coninvolP_def, coninvolT_eq_reindex_four ν μ δ η h α₁ α₂]
  change Matrix.reindex e4 e4 (coninvolPBlock (ν + μ) δ η α₁ α₂) *
      Matrix.reindex e4 e4 (coninvolTFourBlock (ν + μ) δ η α₁ α₂) *
      (Matrix.reindex e4 e4 (coninvolPBlock (ν + μ) δ η α₁ α₂))ᵀ = 1
  rw [reindex_apply, reindex_apply, transpose_submatrix, submatrix_mul_equiv,
    submatrix_mul_equiv, coninvolPBlock_mul_T_mul_transpose, submatrix_one_equiv]

/-- `coninvolT` is unitarily congruent to the identity matrix `1`. -/
theorem coninvolT_isUnitarilyCongruent_one (ν μ δ η : ℕ) {n : ℕ}
    (h : ν + μ + δ + (ν + μ + η) = n) (α₁ : Fin δ → ℝ) (α₂ : Fin η → ℝ) :
    IsUnitarilyCongruent (coninvolT ν μ δ η h α₁ α₂) 1 := by
  let P := coninvolP ν μ δ η h α₁ α₂
  refine ⟨P⁻¹, ?_⟩
  have hPt : ((P⁻¹ : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)ᵀ =
      (P : Matrix (Fin n) (Fin n) ℂ).map (starRingEnd ℂ) := by
    change ((P : Matrix (Fin n) (Fin n) ℂ)ᴴ)ᵀ = _; ext i j; simp [conjTranspose_apply]
  have hPconj : (P : Matrix (Fin n) (Fin n) ℂ)ᵀ *
      (P : Matrix (Fin n) (Fin n) ℂ).map (starRingEnd ℂ) = 1 := by
    rw [← hPt, ← transpose_mul, show ((P⁻¹ : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
      (P : Matrix (Fin n) (Fin n) ℂ) = 1 from unitary_conj_mul P, transpose_one]
  change coninvolT ν μ δ η h α₁ α₂ = (P : Matrix (Fin n) (Fin n) ℂ)ᴴ * 1 *
    ((P⁻¹ : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)ᵀ
  rw [Matrix.mul_one, hPt]
  calc coninvolT ν μ δ η h α₁ α₂
      = 1 * coninvolT ν μ δ η h α₁ α₂ * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
    _ = ((P : Matrix (Fin n) (Fin n) ℂ)ᴴ * (P : Matrix (Fin n) (Fin n) ℂ)) *
          coninvolT ν μ δ η h α₁ α₂ *
          ((P : Matrix (Fin n) (Fin n) ℂ)ᵀ *
            (P : Matrix (Fin n) (Fin n) ℂ).map (starRingEnd ℂ)) := by
        rw [unitary_conj_mul P, hPconj]
    _ = (P : Matrix (Fin n) (Fin n) ℂ)ᴴ * ((P : Matrix (Fin n) (Fin n) ℂ) *
          coninvolT ν μ δ η h α₁ α₂ * (P : Matrix (Fin n) (Fin n) ℂ)ᵀ) *
          (P : Matrix (Fin n) (Fin n) ℂ).map (starRingEnd ℂ) := by simp only [Matrix.mul_assoc]
    _ = (P : Matrix (Fin n) (Fin n) ℂ)ᴴ * (P : Matrix (Fin n) (Fin n) ℂ).map (starRingEnd ℂ) := by
        rw [coninvolP_mul_coninvolT_mul_transpose, Matrix.mul_one]

/-- `coninvolT` is unitarily consimilar to the identity matrix `1`. -/
theorem coninvolT_isUnitarilyConsimilar_one (ν μ δ η : ℕ) {n : ℕ}
    (h : ν + μ + δ + (ν + μ + η) = n) (α₁ : Fin δ → ℝ) (α₂ : Fin η → ℝ) :
    IsUnitarilyConsimilar (coninvolT ν μ δ η h α₁ α₂) 1 :=
  isUnitarilyConsimilar_iff_isUnitarilyCongruent.mpr
    (coninvolT_isUnitarilyCongruent_one ν μ δ η h α₁ α₂)

end CanonicalBlockForms

/-! ### 3. Antiunitary Conjugation on `ker (A * Aᴴ - 1)` and Condiagonalizability -/

section AntiunitaryConjugation

/-- Singular-value-`1` subspace `ker (toEuclideanLin (A * Aᴴ - 1))` in
`EuclideanSpace ℂ (Fin m)`. -/
noncomputable def coninvolV1 {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    Submodule ℂ (EuclideanSpace ℂ (Fin m)) := LinearMap.ker (toEuclideanLin (A * Aᴴ - 1))

/-- Definitional expansion of `coninvolV1`. -/
theorem coninvolV1_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    coninvolV1 A = LinearMap.ker (toEuclideanLin (A * Aᴴ - 1)) := by rfl

/-- Membership characterization for `coninvolV1 A`. -/
@[simp, grind =] theorem mem_coninvolV1_iff {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (x : EuclideanSpace ℂ (Fin m)) : x ∈ coninvolV1 A ↔ (A * Aᴴ) *ᵥ x.ofLp = x.ofLp := by
  rw [coninvolV1, LinearMap.mem_ker, toLpLin_apply, sub_mulVec, one_mulVec]
  exact ⟨fun hx ↦ sub_eq_zero.mp (congrArg WithLp.ofLp hx),
    fun hx ↦ congrArg (WithLp.toLp 2) (sub_eq_zero.mpr hx)⟩

/-- Conjugate-linear operator `J u = star (Aᴴ *ᵥ u)` on `EuclideanSpace ℂ (Fin m)`. -/
noncomputable def coninvolJ {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    EuclideanSpace ℂ (Fin m) →ₗ⋆[ℂ] EuclideanSpace ℂ (Fin m) where
  toFun u := WithLp.toLp 2 (star (Aᴴ *ᵥ u.ofLp))
  map_add' u v := WithLp.ofLp_injective 2 (by simp [Matrix.mulVec_add, star_add])
  map_smul' c u := WithLp.ofLp_injective 2 (by simp [Matrix.mulVec_smul, star_smul])

/-- Definitional expansion of `coninvolJ`. -/
theorem coninvolJ_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (u : EuclideanSpace ℂ (Fin m)) :
    coninvolJ A u = WithLp.toLp 2 (star (Aᴴ *ᵥ u.ofLp)) := by rfl

/-- Evaluation of `coninvolJ`. -/
@[simp, grind =] theorem coninvolJ_apply {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (u : EuclideanSpace ℂ (Fin m)) :
    coninvolJ A u = WithLp.toLp 2 (star (Aᴴ *ᵥ u.ofLp)) := by rfl

/-- For a coninvolutory matrix `A`, `coninvolJ A` is involutive (`J (J u) = u`). -/
theorem IsConinvolutory.coninvolJ_coninvolJ {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    (hA : IsConinvolutory A) (u : EuclideanSpace ℂ (Fin m)) :
    coninvolJ A (coninvolJ A u) = u := by
  apply WithLp.ofLp_injective 2
  rw [coninvolJ_apply, coninvolJ_apply, WithLp.ofLp_toLp]
  have hstar : Aᴴ *ᵥ star (Aᴴ *ᵥ u.ofLp) = star ((Aᴴ.map (starRingEnd ℂ)) *ᵥ (Aᴴ *ᵥ u.ofLp)) := by
    ext i; simp only [mulVec, dotProduct, Pi.star_apply, star_sum, star_mul', map_apply,
      ← Complex.star_def, star_star]
  rw [hstar, Matrix.mulVec_mulVec, hA.conjTranspose.conj_mul_self, Matrix.one_mulVec, star_star]

/-- For `u ∈ coninvolV1 A`, `A *ᵥ star u = (coninvolJ A u).ofLp`. -/
theorem IsConinvolutory.mulVec_star_of_mem_coninvolV1 {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    (hA : IsConinvolutory A) {u : EuclideanSpace ℂ (Fin m)} (hu : u ∈ coninvolV1 A) :
    A *ᵥ star u.ofLp = (coninvolJ A u).ofLp := by
  have h1 : (A.map (starRingEnd ℂ)) *ᵥ u.ofLp = Aᴴ *ᵥ u.ofLp := by
    calc (A.map (starRingEnd ℂ)) *ᵥ u.ofLp
        = (A.map (starRingEnd ℂ)) *ᵥ ((A * Aᴴ) *ᵥ u.ofLp) := by rw [(mem_coninvolV1_iff A u).mp hu]
      _ = ((A.map (starRingEnd ℂ) * A) * Aᴴ) *ᵥ u.ofLp := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = Aᴴ *ᵥ u.ofLp := by rw [hA.conj_mul_self, Matrix.one_mul]
  have hconj : A *ᵥ star u.ofLp = star ((A.map (starRingEnd ℂ)) *ᵥ u.ofLp) := by
    ext i; simp [mulVec, dotProduct, star_sum]
  rw [hconj, h1, coninvolJ_apply, WithLp.ofLp_toLp]

/-- `coninvolJ A` preserves `coninvolV1 A`. -/
theorem IsConinvolutory.coninvolJ_mem_coninvolV1 {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    (hA : IsConinvolutory A) {u : EuclideanSpace ℂ (Fin m)} (hu : u ∈ coninvolV1 A) :
    coninvolJ A u ∈ coninvolV1 A := by
  rw [mem_coninvolV1_iff, ← Matrix.mulVec_mulVec]
  have hAh : Aᴴ *ᵥ (coninvolJ A u).ofLp = star u.ofLp := by
    simpa [coninvolJ_apply] using congrArg (fun x ↦ star x.ofLp) (hA.coninvolJ_coninvolJ u)
  rw [hAh, hA.mulVec_star_of_mem_coninvolV1 hu]

/-- `coninvolJ A` is isometric on `coninvolV1 A`. -/
theorem IsConinvolutory.norm_coninvolJ_of_mem_coninvolV1 {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    {u : EuclideanSpace ℂ (Fin m)} (hu : u ∈ coninvolV1 A) :
    ‖coninvolJ A u‖ = ‖u‖ := by
  rw [coninvolJ_apply, norm_toLp_star]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ)]
  have h1 : WithLp.toLp 2 (Aᴴ *ᵥ u.ofLp) = toEuclideanLin Aᴴ u := rfl
  have hcomp : toEuclideanLin A (toEuclideanLin Aᴴ u) = toEuclideanLin (A * Aᴴ) u := by
    simp [toEuclideanLin, toLpLin_mul_same]
  have hu1 : toEuclideanLin (A * Aᴴ) u = u :=
    WithLp.ofLp_injective 2 ((mem_coninvolV1_iff A u).mp hu)
  rw [h1, toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
    ← toEuclideanLin_conjTranspose_eq_adjoint, hcomp, hu1]

/-- For a coninvolutory matrix `A`, `coninvolV1 A` admits an orthonormal basis fixed pointwise by
`coninvolJ A` (`Aᴴ *ᵥ b_i = star b_i`). -/
theorem IsConinvolutory.exists_orthonormalBasis_coninvolV1_fixed {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℂ} (hA : IsConinvolutory A) :
    ∃ b : OrthonormalBasis (Fin (Module.finrank ℂ ↥(coninvolV1 A))) ℂ ↥(coninvolV1 A),
      ∀ i : Fin (Module.finrank ℂ ↥(coninvolV1 A)),
        coninvolJ A (b i : EuclideanSpace ℂ (Fin m)) = (b i : EuclideanSpace ℂ (Fin m)) := by
  let C : @LinearIsometryEquiv ℂ ℂ _ _ (starRingEnd ℂ) (starRingEnd ℂ) _ _
      ↥(coninvolV1 A) ↥(coninvolV1 A)
      NormedAddCommGroup.toSeminormedAddCommGroup NormedAddCommGroup.toSeminormedAddCommGroup
      InnerProductSpace.toNormedSpace.toModule InnerProductSpace.toNormedSpace.toModule :=
    { toFun := fun x ↦ ⟨coninvolJ A x.1, hA.coninvolJ_mem_coninvolV1 x.2⟩
      invFun := fun x ↦ ⟨coninvolJ A x.1, hA.coninvolJ_mem_coninvolV1 x.2⟩
      map_add' := fun x y ↦ Subtype.ext ((coninvolJ A).map_add x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext ((coninvolJ A).map_smulₛₗ c x.1)
      left_inv := fun x ↦ Subtype.ext (hA.coninvolJ_coninvolJ x.1)
      right_inv := fun x ↦ Subtype.ext (hA.coninvolJ_coninvolJ x.1)
      norm_map' := fun x ↦ IsConinvolutory.norm_coninvolJ_of_mem_coninvolV1 x.2 }
  obtain ⟨w, bH, hbH_fix, _⟩ :=
    PaperLib.InnerProductSpace.exists_hilbertBasis_fixed_of_isConjugation (C := C) C.left_inv
  have hfin : Finite w := bH.orthonormal.linearIndependent.finite
  let _ : Fintype w := Fintype.ofFinite w
  have hcard_eq : Fintype.card w = Module.finrank ℂ ↥(coninvolV1 A) :=
    (Module.finrank_eq_card_basis bH.toOrthonormalBasis.toBasis).symm
  let e : Fin (Module.finrank ℂ ↥(coninvolV1 A)) ≃ w := (Fintype.equivFinOfCardEq hcard_eq).symm
  refine ⟨bH.toOrthonormalBasis.reindex e.symm, fun i ↦ ?_⟩
  rw [OrthonormalBasis.reindex_apply, Equiv.symm_symm, HilbertBasis.coe_toOrthonormalBasis]
  exact congrArg Subtype.val (hbH_fix (e i))

/-- A square complex matrix `A` is *condiagonalizable* if there exists an invertible matrix
`S` such that `S⁻¹ * A * S.map (starRingEnd ℂ)` is diagonal. -/
def IsCondiagonalizable {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) : Prop :=
  ∃ (S : Matrix n n ℂ) (d : n → ℂ), IsUnit S ∧ S⁻¹ * A * S.map (starRingEnd ℂ) = diagonal d

/-- Definitional expansion of `IsCondiagonalizable`. -/
theorem isCondiagonalizable_def {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    IsCondiagonalizable A =
      (∃ (S : Matrix n n ℂ) (d : n → ℂ),
        IsUnit S ∧ S⁻¹ * A * S.map (starRingEnd ℂ) = diagonal d) := by rfl

/-- Characterization of `IsCondiagonalizable`. -/
@[simp, grind =] theorem isCondiagonalizable_iff {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} :
    IsCondiagonalizable A ↔
      ∃ (S : Matrix n n ℂ) (d : n → ℂ),
        IsUnit S ∧ S⁻¹ * A * S.map (starRingEnd ℂ) = diagonal d := by rfl

/-- A square complex matrix `A` is condiagonalizable iff it is consimilar to a diagonal matrix. -/
theorem isCondiagonalizable_iff_exists_isConsimilar_diagonal {n : Type*} [Fintype n]
    [DecidableEq n] {A : Matrix n n ℂ} :
    IsCondiagonalizable A ↔ ∃ d : n → ℂ, IsConsimilar A (diagonal d) := by
  constructor
  · rintro ⟨S, d, hS, hdiag⟩
    have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS
    have hScdet : IsUnit (S.map (starRingEnd ℂ)).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (hS.map (RingHom.mapMatrix (starRingEnd ℂ)))
    refine ⟨d, S, hS, ?_⟩
    calc A = (S * S⁻¹) * A * ((S.map (starRingEnd ℂ)) * (S.map (starRingEnd ℂ))⁻¹) := by
          rw [Matrix.mul_nonsing_inv S hSdet, Matrix.mul_nonsing_inv _ hScdet,
            Matrix.one_mul, Matrix.mul_one]
      _ = S * (S⁻¹ * A * S.map (starRingEnd ℂ)) * (S.map (starRingEnd ℂ))⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = S * diagonal d * (S.map (starRingEnd ℂ))⁻¹ := by rw [hdiag]
  · rintro ⟨d, S, hS, hcon⟩
    have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS
    have hScdet : IsUnit (S.map (starRingEnd ℂ)).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (hS.map (RingHom.mapMatrix (starRingEnd ℂ)))
    refine ⟨S, d, hS, ?_⟩
    calc S⁻¹ * A * S.map (starRingEnd ℂ)
        = S⁻¹ * (S * diagonal d * (S.map (starRingEnd ℂ))⁻¹) * S.map (starRingEnd ℂ) := by
          rw [hcon]
      _ = (S⁻¹ * S) * diagonal d * ((S.map (starRingEnd ℂ))⁻¹ * S.map (starRingEnd ℂ)) := by
          simp only [Matrix.mul_assoc]
      _ = diagonal d := by
          rw [Matrix.nonsing_inv_mul S hSdet, Matrix.nonsing_inv_mul _ hScdet,
            Matrix.one_mul, Matrix.mul_one]

end AntiunitaryConjugation

end Papers.arxiv_1905_11106

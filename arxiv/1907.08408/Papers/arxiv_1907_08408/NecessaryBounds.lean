module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samik Pakhira, Snehasish Bose, Sk Monowar
   Hossein, "Solutions of a class of nonlinear matrix equations", arXiv:1907.08408,
   https://arxiv.org/abs/1907.08408. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Sectorial
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Papers.arxiv_1907_08408.Defs

import PaperLib.Analysis.Matrix.BhatiaDavis
import PaperLib.Analysis.Matrix.HermitianInverse
import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.Analysis.Matrix.Loewner.PowerLipschitz
import PaperLib.Analysis.Matrix.WeightedGeometricMean
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Rpow
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Equivalence, Spectral Necessary Bounds, Intervals, and Factorization (`arXiv:1907.08408`)

Formalizes the structural results on `X ^ s + Aᴴ * X ^ (-t) * A + Bᴴ * X ^ (-p) * B = Q`
(`IsEq1Solution`) from Pakhira–Bose–Hossein, *Solutions of a class of nonlinear matrix equations*
(`arXiv:1907.08408`):

- Equation `(1)`/`(2)` equivalence via `Y = X ^ s` (`isEq1Solution_rpow_iff_isEqu2Solution`,
  `isEqu2Solution_rpow_inv_iff_isEq1Solution`, `exists_isEq1Solution_iff_exists_isEqu2Solution`).
- Necessary spectral-radius bounds for `k = λ₁(Q) ≤ 1` (`theorem1`) and `k > 1` (`theorem2`).
- Preliminary interval `[cI, Q ^ (1 / s)]` (`isEq1Solution_mem_Icc_lowerC_rpow`), sharpened
  interval `[mI, N]` (`thm1`), and inclusion `[mI, N] ⊆ [cI, Q ^ (1 / s)]`
  (`thm1_Icc_subset_of_posDef`, `thm1_Icc_subset_of_exists_sol`).
- Column-orthonormal factorization characterization (`colOrthonormal_iff_orthonormal`, `thm4`).

## Source correspondence

Corresponds to `MH.tex` (`arXiv:1907.08408`), Section 2
(`MH.tex:128-203`, `262-344`, `430-442`): equivalence (`MH.tex:139-142`), `\ref{theorem:1}`
(`145-185`), `\ref{theorem:2}` (`187-203`), `\ref{thm 1}` & Remark (`262-344`), and
`\ref{thm 4}` (`430-442`).

## Formalization Notes

None in this module. All statements are proved under standard Lean axioms.
-/

public section

noncomputable section

open Set
open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_1907_08408

section PrivateHelpers

private lemma exists_norm_eq_matSpectralRadius {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] (M : Matrix n n ℂ) :
    ∃ μ ∈ spectrum ℂ M, ‖μ‖ = M.matSpectralRadius := by
  obtain ⟨μ₀, hμ₀_mem, hμ₀_max⟩ :=
    (spectrum.isCompact M).exists_isMaxOn (spectrum.nonempty M) continuous_norm.continuousOn
  refine ⟨μ₀, hμ₀_mem, le_antisymm (Matrix.norm_le_matSpectralRadius_of_mem_spectrum hμ₀_mem) ?_⟩
  rw [Matrix.matSpectralRadius_def, spectralRadius_eq_of_unital]
  have hsup : ⨆ k ∈ spectrum ℂ M, (‖k‖₊ : ENNReal) ≤ (‖μ₀‖₊ : ENNReal) :=
    iSup_le fun k ↦ iSup_le fun hk ↦ ENNReal.coe_le_coe.mpr (NNReal.coe_le_coe.mp (hμ₀_max hk))
  simpa only [ENNReal.coe_toReal, coe_nnNorm] using ENNReal.toReal_mono ENNReal.coe_ne_top hsup

private lemma matSpectralRadius_real_smul {n : Type*} [Fintype n] [Nonempty n] (c : ℝ)
    (M : Matrix n n ℂ) : (c • M).matSpectralRadius = |c| * M.matSpectralRadius := by
  let : DecidableEq n := Classical.decEq n
  rcases eq_or_ne c 0 with rfl | hc
  · simp [Matrix.matSpectralRadius_zero]
  · let u : ℂˣ := Units.mk0 (c : ℂ) (Complex.ofReal_ne_zero.mpr hc)
    have hcu : u • M = c • M := by ext i j; simp [u, Complex.real_smul]
    apply le_antisymm
    · obtain ⟨ν, hν, hν_norm⟩ := exists_norm_eq_matSpectralRadius (c • M)
      rw [← hcu] at hν
      have hν' : u⁻¹ • ν ∈ spectrum ℂ M := by
        rwa [← spectrum.smul_mem_smul_iff (r := u), smul_inv_smul]
      have hle := Matrix.norm_le_matSpectralRadius_of_mem_spectrum hν'
      have hnorm : ‖u⁻¹ • ν‖ = |c|⁻¹ * ‖ν‖ := by
        simp [u, Units.smul_def, smul_eq_mul, Complex.norm_real, Real.norm_eq_abs]
      rwa [hnorm, hν_norm, inv_mul_le_iff₀ (abs_pos.mpr hc)] at hle
    · obtain ⟨μ, hμ, hμ_norm⟩ := exists_norm_eq_matSpectralRadius M
      have hμ' : u • μ ∈ spectrum ℂ (c • M) := by
        rw [← hcu]; exact spectrum.smul_mem_smul_iff.mpr hμ
      have hle := Matrix.norm_le_matSpectralRadius_of_mem_spectrum hμ'
      have hnorm : ‖u • μ‖ = |c| * ‖μ‖ := by
        simp [u, Units.smul_def, smul_eq_mul, Complex.norm_real, Real.norm_eq_abs]
      rwa [hnorm, hμ_norm] at hle

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma posDef_inv_rpow {A : Matrix n n ℂ} (hA : A.PosDef) (r : ℝ) :
    (A ^ r)⁻¹ = A ^ (-r) := by
  rw [Matrix.nonsing_inv_eq_ringInverse, CFC.inverse_rpow A r hA.isStrictlyPositive]

private lemma inv_rpow_neg {X : Matrix n n ℂ} (hX : X.PosDef) (r : ℝ) : (X ^ (-r))⁻¹ = X ^ r :=
  Matrix.inv_eq_right_inv (CFC.rpow_neg_mul_rpow r hX.isStrictlyPositive)

private lemma isUnit_real_smul {c : ℝ} (hc : c ≠ 0) {M : Matrix n n ℂ} (hM : IsUnit M) :
    IsUnit (c • M) := by
  obtain ⟨u, rfl⟩ := hM
  refine ⟨⟨c • (u : Matrix n n ℂ), c⁻¹ • ((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ), ?_, ?_⟩, rfl⟩
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul, Units.mul_inv]
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul, Units.inv_mul]

private lemma isUnit_of_isUnit_mul_left {X Z : Matrix n n ℂ} (h : IsUnit (X * Z)) : IsUnit X := by
  rw [Matrix.isUnit_iff_isUnit_det (X * Z), Matrix.det_mul] at h
  rw [Matrix.isUnit_iff_isUnit_det X]
  exact isUnit_of_mul_isUnit_left h

private lemma inv_conjTranspose_inv_mul_inv {M P : Matrix n n ℂ} (hM : IsUnit M) (hP : P.PosDef) :
    ((M⁻¹)ᴴ * P * M⁻¹)⁻¹ = M * P⁻¹ * Mᴴ := by
  apply Matrix.inv_eq_right_inv
  have hMM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det M).mp hM)
  have hMM_l : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det M).mp hM)
  have hMM' : (M⁻¹)ᴴ * Mᴴ = 1 := by rw [← Matrix.conjTranspose_mul, hMM, Matrix.conjTranspose_one]
  have hPP : P * P⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit)
  calc ((M⁻¹)ᴴ * P * M⁻¹) * (M * P⁻¹ * Mᴴ)
      = (M⁻¹)ᴴ * P * (M⁻¹ * M) * P⁻¹ * Mᴴ := by simp only [Matrix.mul_assoc]
    _ = (M⁻¹)ᴴ * (P * P⁻¹) * Mᴴ := by rw [hMM_l, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hPP, Matrix.mul_one, hMM']

private lemma lower_rpow_le_of_conj_le {M P X : Matrix n n ℂ} {r : ℝ} (hr : 1 ≤ r)
    (hM : IsUnit M) (hP : P.PosDef) (hX : X.PosDef) (h_le : Mᴴ * X ^ (-r) * M ≤ P) :
    (M * P⁻¹ * Mᴴ) ^ (1 / r) ≤ X := by
  have hr0 : 0 < r := by linarith
  have hconj := conjugate_le_conjugate (M⁻¹)ᴴ h_le
  have hMM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det M).mp hM)
  have hMM' : (M⁻¹)ᴴ * Mᴴ = 1 := by rw [← Matrix.conjTranspose_mul, hMM, Matrix.conjTranspose_one]
  have hlhs : (M⁻¹)ᴴ * (Mᴴ * X ^ (-r) * M) * (M⁻¹)ᴴᴴ = X ^ (-r) := by
    rw [Matrix.conjTranspose_conjTranspose]
    calc _ = ((M⁻¹)ᴴ * Mᴴ) * X ^ (-r) * (M * M⁻¹) := by simp only [Matrix.mul_assoc]
      _ = X ^ (-r) := by rw [hMM', hMM, Matrix.one_mul, Matrix.mul_one]
  rw [hlhs, Matrix.conjTranspose_conjTranspose] at hconj
  have hinv_le := (hX.rpow_posDef (-r)).inv_le_inv hconj
  rw [inv_rpow_neg hX r, inv_conjTranspose_inv_mul_inv hM hP] at hinv_le
  have hpow := (posDef_mul_posDef_mul_conjTranspose hP.inv
    hM).posSemidef.rpow_le_rpow_of_mem_Icc_zero_one
      ⟨by positivity, div_le_one_of_le₀ hr hr0.le⟩ hinv_le
  rwa [CFC.rpow_rpow X r (1 / r) hX.isStrictlyPositive, mul_one_div_cancel hr0.ne',
    CFC.rpow_one X hX.posSemidef.nonneg] at hpow

private lemma posDef_of_rpow_isUnit [Nonempty n] {Y : Matrix n n ℂ} {r : ℝ} (hr : r ≠ 0)
    (hYr : IsUnit (Y ^ r)) : Y.PosDef := by
  have hY_nonneg : (0 : Matrix n n ℂ) ≤ Y := by
    by_contra hnot
    exact hYr.ne_zero (by rw [CFC.rpow_def]; exact cfc_apply_of_not_predicate Y hnot)
  exact (Matrix.nonneg_iff_posSemidef.mp hY_nonneg).posDef_iff_isUnit.mpr
    ((CFC.isUnit_rpow_iff Y r hr hY_nonneg).mp hYr)

private lemma minEigenvalue_le_minEigenvalue_of_le [Nonempty n] {M₁ M₂ : Matrix n n ℂ}
    (hM₁ : M₁.IsHermitian) (hM₂ : M₂.IsHermitian) (h : M₁ ≤ M₂) :
    hM₁.minEigenvalue ≤ hM₂.minEigenvalue := by
  have hmem : hM₂.minEigenvalue ∈ spectrum ℝ M₂ := by
    rw [hM₂.spectrum_real_eq_range_eigenvalues]
    exact hM₂.isLeast_range_eigenvalues_minEigenvalue.1
  exact (hM₂.smul_one_le_iff_le_spectrum hM₁.minEigenvalue).mp
    (hM₁.minEigenvalue_smul_one_le.trans h) _ hmem

private lemma posDef_rpow_spectral {Y : Matrix n n ℂ} (hY : Y.PosDef) (r : ℝ) :
    Y ^ r = (hY.isHermitian.eigenvectorUnitary : Matrix n n ℂ) *
      Matrix.diagonal (fun i ↦ ((hY.isHermitian.eigenvalues i ^ r : ℝ) : ℂ)) *
      (hY.isHermitian.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
  have hspec : Y = (hY.isHermitian.eigenvectorUnitary : Matrix n n ℂ) *
      Matrix.diagonal (fun i ↦ RCLike.ofReal (K := ℂ) (hY.isHermitian.eigenvalues i)) *
      (hY.isHermitian.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
    simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using hY.isHermitian.spectral_theorem
  have hd : (Matrix.diagonal
      (fun i ↦ RCLike.ofReal (K := ℂ) (hY.isHermitian.eigenvalues i))).PosSemidef :=
    Matrix.PosSemidef.diagonal fun i ↦
      RCLike.nonneg_iff.mpr ⟨by simp [(hY.eigenvalues_pos i).le], by simp⟩
  conv_lhs => rw [hspec]
  rw [hd.rpow_unitary_conj hY.isHermitian.eigenvectorUnitary.2,
    Matrix.rpow_diagonal_ofReal (fun i ↦ (hY.eigenvalues_pos i).le)]
  rfl

private lemma re_star_dotProduct_unitary_diag {U : Matrix n n ℂ} (f : n → ℝ) (v : n → ℂ) :
    RCLike.re (star v ⬝ᵥ (U * Matrix.diagonal (fun i ↦ (f i : ℂ)) * Uᴴ) *ᵥ v) =
      ∑ i, f i * ‖(Uᴴ *ᵥ v) i‖ ^ 2 := by
  set w : n → ℂ := Uᴴ *ᵥ v
  have hvec : (U * Matrix.diagonal (fun i ↦ (f i : ℂ)) * Uᴴ) *ᵥ v =
      U *ᵥ (Matrix.diagonal (fun i ↦ (f i : ℂ)) *ᵥ w) := by
    simp only [w, Matrix.mul_assoc, Matrix.mulVec_mulVec]
  have hstar : star v ᵥ* U = star w := by
    rw [← Matrix.conjTranspose_conjTranspose U, ← Matrix.star_mulVec]
  rw [hvec, Matrix.dotProduct_mulVec, hstar]
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show star (w i) * ((f i : ℂ) * w i) = (f i : ℂ) * (w i * star (w i)) by ring,
    Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul,
    RCLike.re_eq_complex_re, Complex.ofReal_re]

private lemma conjTranspose_rpow_neg_mul_self {Y A : Matrix n n ℂ} (hY : Y.PosDef) (α : ℝ) :
    (Y ^ (-α) * A)ᴴ * (Y ^ (-α) * A) = Aᴴ * Y ^ (-(2 * α)) * A := by
  rw [Matrix.conjTranspose_mul, (hY.rpow_posDef _).isHermitian.eq]
  calc Aᴴ * Y ^ (-α) * (Y ^ (-α) * A)
      = Aᴴ * (Y ^ (-α) * Y ^ (-α)) * A := by simp only [Matrix.mul_assoc]
    _ = Aᴴ * Y ^ (-(2 * α)) * A := by
        rw [← CFC.rpow_add hY.isUnit, show -α + -α = -(2 * α) by ring]

end PrivateHelpers

/-! ### Solution Equivalence between Equations `(1)` and `(2)` -/

section Equivalence

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A positive definite matrix `X` solves equation `(1)` if and only if `X ^ s` solves equation
`(2)` (when `s > 0`). -/
theorem isEq1Solution_rpow_iff_isEqu2Solution {s t p : ℝ} (hs : 0 < s)
    (A B Q : Matrix n n ℂ) {X : Matrix n n ℂ} (hX : X.PosDef) :
    IsEq1Solution s t p A B Q X ↔ IsEqu2Solution s t p A B Q (X ^ s) := by
  rw [isEq1Solution_iff, isEqu2Solution_iff]
  have hpow : ∀ r : ℝ, (X ^ s) ^ (-(r / s)) = X ^ (-r) := fun r ↦ by
    rw [CFC.rpow_rpow X s (-(r / s)) hX.isStrictlyPositive,
      show s * (-(r / s)) = -r by field_simp [hs.ne']]
  simp only [hX, hX.rpow_posDef s, true_and, hpow t, hpow p]

/-- A positive definite matrix `Y` solves equation `(2)` if and only if `Y ^ (1 / s)` solves
equation `(1)` (when `s > 0`). -/
theorem isEqu2Solution_rpow_inv_iff_isEq1Solution {s t p : ℝ} (hs : 0 < s)
    (A B Q : Matrix n n ℂ) {Y : Matrix n n ℂ} (hY : Y.PosDef) :
    IsEqu2Solution s t p A B Q Y ↔ IsEq1Solution s t p A B Q (Y ^ (1 / s)) := by
  rw [isEqu2Solution_iff, isEq1Solution_iff]
  have hpow_s : (Y ^ (1 / s)) ^ s = Y := by
    rw [CFC.rpow_rpow Y (1 / s) s hY.isStrictlyPositive, one_div_mul_cancel hs.ne',
      CFC.rpow_one Y hY.posSemidef.nonneg]
  have hpow : ∀ r : ℝ, (Y ^ (1 / s)) ^ (-r) = Y ^ (-(r / s)) := fun r ↦ by
    rw [CFC.rpow_rpow Y (1 / s) (-r) hY.isStrictlyPositive,
      show (1 / s) * (-r) = -(r / s) by ring]
  simp only [hY, hY.rpow_posDef (1 / s), true_and, hpow_s, hpow t, hpow p]

/-- Equation `(1)` has a Hermitian positive definite solution if and only if equation `(2)` has a
Hermitian positive definite solution (`s > 0`). -/
theorem exists_isEq1Solution_iff_exists_isEqu2Solution {s t p : ℝ} (hs : 0 < s)
    (A B Q : Matrix n n ℂ) :
    (∃ X, IsEq1Solution s t p A B Q X) ↔ ∃ Y, IsEqu2Solution s t p A B Q Y := by
  constructor
  · rintro ⟨X, hX⟩
    exact ⟨X ^ s, (isEq1Solution_rpow_iff_isEqu2Solution hs A B Q
      ((isEq1Solution_iff s t p A B Q X).mp hX).1).mp hX⟩
  · rintro ⟨Y, hY⟩
    exact ⟨Y ^ (1 / s), (isEqu2Solution_rpow_inv_iff_isEq1Solution hs A B Q
      ((isEqu2Solution_iff s t p A B Q Y).mp hY).1).mp hY⟩

end Equivalence

/-! ### Necessary Spectral Conditions -/

section NecessarySpectralBounds

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma theorem1_single [Nonempty n] {s t p : ℝ} (hs : 0 < s) (ht : 0 < t) (hp : 0 < p)
    {A B Q Y : Matrix n n ℂ} (hA : IsUnit A) (hB : IsUnit B) (hQ : Q.PosDef)
    (hk : hQ.isHermitian.maxEigenvalue ≤ 1) (hY : IsEqu2Solution s t p A B Q Y) :
    let q := minExpRatio s t p
    A.matSpectralRadius ^ 2 < q ^ q / (q + 1) ^ (q + 1) := by
  intro q
  obtain ⟨hY_pos, hY_eq⟩ := (isEqu2Solution_iff s t p A B Q Y).mp hY
  have hq_pos : 0 < q := by
    dsimp only [q]; rw [minExpRatio_def]; exact lt_min (div_pos ht hs) (div_pos hp hs)
  have hq_le : q ≤ t / s := by dsimp only [q]; rw [minExpRatio_def]; exact min_le_left _ _
  have hTA_pos : (Aᴴ * Y ^ (-(t / s)) * A).PosDef :=
    posDef_conjTranspose_mul_posDef_mul (hY_pos.rpow_posDef _) hA
  have hTB_pos : (Bᴴ * Y ^ (-(p / s)) * B).PosDef :=
    posDef_conjTranspose_mul_posDef_mul (hY_pos.rpow_posDef _) hB
  have h1Q_psd : (1 - Q).PosSemidef := by
    refine Matrix.le_iff.mp (hQ.isHermitian.le_maxEigenvalue_smul_one.trans ?_)
    rw [Matrix.le_iff,
      show (1 : Matrix n n ℂ) - hQ.isHermitian.maxEigenvalue • (1 : Matrix n n ℂ) =
        (1 - hQ.isHermitian.maxEigenvalue) • (1 : Matrix n n ℂ) by rw [sub_smul, one_smul]]
    exact (Matrix.PosSemidef.one).smul (sub_nonneg.mpr hk)
  have h1Y_pos : (1 - Y).PosDef := by
    have heq : (1 : Matrix n n ℂ) - Y =
        (1 - Q) + (Aᴴ * Y ^ (-(t / s)) * A + Bᴴ * Y ^ (-(p / s)) * B) := by rw [← hY_eq]; abel
    exact heq ▸ (hTA_pos.add hTB_pos).posSemidef_add h1Q_psd
  set U : Matrix n n ℂ := (hY_pos.isHermitian.eigenvectorUnitary : Matrix n n ℂ)
  have hU : U ∈ Matrix.unitaryGroup n ℂ := hY_pos.isHermitian.eigenvectorUnitary.2
  have hUU : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  have hUU' : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hspec : Y = U * Matrix.diagonal (fun i ↦ (hY_pos.isHermitian.eigenvalues i : ℂ)) * Uᴴ := by
    simpa only [U, CFC.rpow_one Y hY_pos.posSemidef.nonneg, Real.rpow_one] using
      posDef_rpow_spectral hY_pos 1
  have hYrpow := posDef_rpow_spectral hY_pos (-(t / s))
  have hEig_lt_one : ∀ i : n, hY_pos.isHermitian.eigenvalues i < 1 := by
    have hdiag_eq : Uᴴ * ((1 : Matrix n n ℂ) - Y) * U =
        Matrix.diagonal (fun i ↦ ((1 - hY_pos.isHermitian.eigenvalues i : ℝ) : ℂ)) := by
      calc Uᴴ * ((1 : Matrix n n ℂ) - Y) * U
          = Uᴴ * U - (Uᴴ * U) *
              Matrix.diagonal (fun i ↦ (hY_pos.isHermitian.eigenvalues i : ℂ)) *
              (Uᴴ * U) := by
              conv_lhs => rw [hspec]
              simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
        _ = _ := by
              rw [hUU', Matrix.one_mul, Matrix.mul_one, ← Matrix.diagonal_one,
                Matrix.diagonal_sub]
              congr 1; ext i; simp [Complex.ofReal_sub]
    have hdiag_pos := posDef_conjTranspose_mul_posDef_mul h1Y_pos ⟨⟨U, Uᴴ, hUU, hUU'⟩, rfl⟩
    rw [hdiag_eq, Matrix.posDef_diagonal_iff] at hdiag_pos
    intro i; have hi := (RCLike.pos_iff.mp (hdiag_pos i)).1
    rw [RCLike.re_eq_complex_re, Complex.ofReal_re] at hi; linarith
  have hspec_bound : ∀ μ ∈ spectrum ℂ A, ‖μ‖ ^ 2 < q ^ q / (q + 1) ^ (q + 1) := by
    intro μ hμ
    obtain ⟨v, hv_ne, hv_eig⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
    set w : n → ℂ := Uᴴ *ᵥ v
    have hAv : star v ⬝ᵥ (Aᴴ * Y ^ (-(t / s)) * A) *ᵥ v =
        ((‖μ‖ ^ 2 : ℝ) : ℂ) * (star v ⬝ᵥ Y ^ (-(t / s)) *ᵥ v) := by
      calc star v ⬝ᵥ (Aᴴ * Y ^ (-(t / s)) * A) *ᵥ v
          = star v ⬝ᵥ Aᴴ *ᵥ (Y ^ (-(t / s)) *ᵥ (A *ᵥ v)) := by
              simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
        _ = (star μ • star v) ⬝ᵥ (μ • (Y ^ (-(t / s)) *ᵥ v)) := by
              rw [Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, hv_eig, star_smul,
                Matrix.mulVec_smul]
        _ = ((‖μ‖ ^ 2 : ℝ) : ℂ) * (star v ⬝ᵥ Y ^ (-(t / s)) *ᵥ v) := by
              rw [smul_dotProduct, dotProduct_smul, smul_smul, mul_comm (star μ) μ,
                Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, smul_eq_mul]
    have hdot_eq : star v ⬝ᵥ Y *ᵥ v + star v ⬝ᵥ (Aᴴ * Y ^ (-(t / s)) * A) *ᵥ v +
        star v ⬝ᵥ (Bᴴ * Y ^ (-(p / s)) * B) *ᵥ v = star v ⬝ᵥ Q *ᵥ v := by
      simpa only [Matrix.add_mulVec, dotProduct_add] using
        congrArg (star v ⬝ᵥ ·) (congrArg (· *ᵥ v) hY_eq)
    have hTB_v : 0 < RCLike.re (star v ⬝ᵥ (Bᴴ * Y ^ (-(p / s)) * B) *ᵥ v) :=
      hTB_pos.re_dotProduct_pos hv_ne
    have hQ_v : RCLike.re (star v ⬝ᵥ Q *ᵥ v) ≤ RCLike.re (star v ⬝ᵥ (1 : Matrix n n ℂ) *ᵥ v) := by
      have hdiff := h1Q_psd.re_dotProduct_nonneg v
      rwa [Matrix.sub_mulVec, dotProduct_sub, map_sub, sub_nonneg] at hdiff
    have h1_sum : RCLike.re (star v ⬝ᵥ (1 : Matrix n n ℂ) *ᵥ v) = ∑ i, ‖w i‖ ^ 2 := by
      have h1_eq : (1 : Matrix n n ℂ) = U * Matrix.diagonal (fun _ ↦ ((1 : ℝ) : ℂ)) * Uᴴ := by
        simp [Matrix.diagonal_one, hUU]
      conv_lhs => rw [h1_eq]
      simpa using re_star_dotProduct_unitary_diag (fun _ : n ↦ (1 : ℝ)) v
    have hY_sum : RCLike.re (star v ⬝ᵥ Y *ᵥ v) =
        ∑ i, hY_pos.isHermitian.eigenvalues i * ‖w i‖ ^ 2 := by
      conv_lhs => rw [hspec]
      exact re_star_dotProduct_unitary_diag hY_pos.isHermitian.eigenvalues v
    have hYrpow_sum : RCLike.re (star v ⬝ᵥ Y ^ (-(t / s)) *ᵥ v) =
        ∑ i, hY_pos.isHermitian.eigenvalues i ^ (-(t / s)) * ‖w i‖ ^ 2 := by
      conv_lhs => rw [hYrpow]
      exact re_star_dotProduct_unitary_diag
        (fun i ↦ hY_pos.isHermitian.eigenvalues i ^ (-(t / s))) v
    have hAv_re : RCLike.re (star v ⬝ᵥ (Aᴴ * Y ^ (-(t / s)) * A) *ᵥ v) =
        ‖μ‖ ^ 2 * RCLike.re (star v ⬝ᵥ Y ^ (-(t / s)) *ᵥ v) := by
      rw [hAv, RCLike.re_eq_complex_re, Complex.re_ofReal_mul]
    have hsum_lt : ∑ i, (hY_pos.isHermitian.eigenvalues i +
        ‖μ‖ ^ 2 * hY_pos.isHermitian.eigenvalues i ^ (-(t / s))) * ‖w i‖ ^ 2 <
        ∑ i, ‖w i‖ ^ 2 := by
      have hlt_re : RCLike.re (star v ⬝ᵥ Y *ᵥ v) +
          RCLike.re (star v ⬝ᵥ (Aᴴ * Y ^ (-(t / s)) * A) *ᵥ v) <
          RCLike.re (star v ⬝ᵥ (1 : Matrix n n ℂ) *ᵥ v) := by
        have := congrArg RCLike.re hdot_eq; simp only [map_add] at this; linarith
      rw [hY_sum, hAv_re, hYrpow_sum, h1_sum, Finset.mul_sum, ← Finset.sum_add_distrib] at hlt_re
      exact lt_of_eq_of_lt (Finset.sum_congr rfl fun i _ ↦ by ring) hlt_re
    set C : ℝ := (q + 1) * (‖μ‖ ^ 2) ^ (1 / (q + 1)) / q ^ (q / (q + 1))
    have hC_le : ∀ i : n, C ≤ hY_pos.isHermitian.eigenvalues i +
        ‖μ‖ ^ 2 * hY_pos.isHermitian.eigenvalues i ^ (-(t / s)) := by
      intro i
      set eig := hY_pos.isHermitian.eigenvalues i
      have heig_pos : 0 < eig := hY_pos.eigenvalues_pos i
      have hq1_pos : 0 < q + 1 := by linarith
      have hrpow_le : eig ^ (-q) ≤ eig ^ (-(t / s)) :=
        Real.rpow_le_rpow_of_exponent_ge heig_pos (hEig_lt_one i).le (neg_le_neg hq_le)
      have hw12 : q / (q + 1) + 1 / (q + 1) = 1 := by field_simp [hq1_pos.ne']
      have hamgm := Real.geom_mean_le_arith_mean2_weighted (by positivity) (by positivity)
        (by positivity : 0 ≤ (q + 1) / q * eig)
        (by positivity : 0 ≤ (q + 1) * ‖μ‖ ^ 2 * eig ^ (-q)) hw12
      have h_arith : q / (q + 1) * ((q + 1) / q * eig) +
          1 / (q + 1) * ((q + 1) * ‖μ‖ ^ 2 * eig ^ (-q)) = eig + ‖μ‖ ^ 2 * eig ^ (-q) := by
        field_simp [hq_pos.ne', hq1_pos.ne']
      have h_geom : ((q + 1) / q * eig) ^ (q / (q + 1)) *
          ((q + 1) * ‖μ‖ ^ 2 * eig ^ (-q)) ^ (1 / (q + 1)) = C := by
        rw [Real.mul_rpow (by positivity) heig_pos.le,
          Real.mul_rpow (by positivity) (Real.rpow_nonneg heig_pos.le _),
          Real.mul_rpow hq1_pos.le (sq_nonneg ‖μ‖), Real.div_rpow hq1_pos.le hq_pos.le]
        calc _ = ((q + 1) ^ (q / (q + 1)) * (q + 1) ^ (1 / (q + 1))) *
                (‖μ‖ ^ 2) ^ (1 / (q + 1)) / q ^ (q / (q + 1)) *
                (eig ^ (q / (q + 1)) * (eig ^ (-q)) ^ (1 / (q + 1))) := by ring
          _ = C := by
              rw [← Real.rpow_add hq1_pos, hw12, Real.rpow_one, ← Real.rpow_mul heig_pos.le,
                ← Real.rpow_add heig_pos, show q / (q + 1) + -q * (1 / (q + 1)) = 0 by ring,
                Real.rpow_zero, mul_one]
      have hmono := add_le_add (le_refl eig) (mul_le_mul_of_nonneg_left hrpow_le (sq_nonneg ‖μ‖))
      linarith [hamgm, h_arith, h_geom, hmono]
    have hw_sum_pos : 0 < ∑ i, ‖w i‖ ^ 2 := by
      rw [← h1_sum]; exact (Matrix.PosDef.one (n := n) (R := ℂ)).re_dotProduct_pos hv_ne
    have hC_lt_one : C < 1 := by
      have hC_sum : C * ∑ i, ‖w i‖ ^ 2 < ∑ i, ‖w i‖ ^ 2 := by
        rw [Finset.mul_sum]
        exact lt_of_le_of_lt
          (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hC_le i) (sq_nonneg ‖w i‖))
          hsum_lt
      nlinarith
    have hbase_lt : (‖μ‖ ^ 2) ^ (1 / (q + 1)) < q ^ (q / (q + 1)) / (q + 1) := by
      rw [lt_div_iff₀ (by linarith : 0 < q + 1)]
      have := (div_lt_one (Real.rpow_pos_of_pos hq_pos (q / (q + 1)))).mp hC_lt_one; linarith
    have hpow_lt := Real.rpow_lt_rpow (Real.rpow_nonneg (sq_nonneg ‖μ‖) _) hbase_lt
      (by linarith : 0 < q + 1)
    rw [← Real.rpow_mul (sq_nonneg ‖μ‖), one_div_mul_cancel (by linarith), Real.rpow_one,
      Real.div_rpow (Real.rpow_nonneg hq_pos.le _) (by linarith),
      ← Real.rpow_mul hq_pos.le, div_mul_cancel₀ q (by linarith)] at hpow_lt
    exact hpow_lt
  obtain ⟨μ₀, hμ₀_mem, hμ₀_norm⟩ := exists_norm_eq_matSpectralRadius A
  rw [← hμ₀_norm]
  exact hspec_bound μ₀ hμ₀_mem

/-- Necessary spectral-radius bound when `λ₁(Q) ≤ 1`: if `IsEq1Solution s t p A B Q X` has a
solution (with `1 ≤ s, t, p`, invertible `A, B`, and `Q.PosDef`), then
`ρ²(A) < q ^ q / (q + 1) ^ (q + 1)` and `ρ²(B) < q ^ q / (q + 1) ^ (q + 1)`, where
`q = minExpRatio s t p`. -/
theorem theorem1 [Nonempty n] {s t p : ℝ} (hs : 1 ≤ s) (ht : 1 ≤ t) (hp : 1 ≤ p)
    {A B Q : Matrix n n ℂ} (hA : IsUnit A) (hB : IsUnit B) (hQ : Q.PosDef)
    (hk : hQ.isHermitian.maxEigenvalue ≤ 1) (hsol : ∃ X, IsEq1Solution s t p A B Q X) :
    let q := minExpRatio s t p
    A.matSpectralRadius ^ 2 < q ^ q / (q + 1) ^ (q + 1) ∧
      B.matSpectralRadius ^ 2 < q ^ q / (q + 1) ^ (q + 1) := by
  have hs0 : 0 < s := by linarith
  obtain ⟨Y, hY⟩ := (exists_isEq1Solution_iff_exists_isEqu2Solution hs0 A B Q).mp hsol
  have hY_symm : IsEqu2Solution s p t B A Q Y := by
    rw [isEqu2Solution_iff] at hY ⊢; exact ⟨hY.1, by rw [← hY.2]; abel⟩
  have hA_bound := theorem1_single hs0 (by linarith) (by linarith) hA hB hQ hk hY
  have hB_bound := theorem1_single hs0 (by linarith) (by linarith) hB hA hQ hk hY_symm
  rw [show minExpRatio s p t = minExpRatio s t p by
    rw [minExpRatio_def, minExpRatio_def, min_comm]] at hB_bound
  exact ⟨hA_bound, hB_bound⟩

/-- Necessary spectral-radius bound when `k = λ₁(Q) > 1`: if `IsEq1Solution s t p A B Q X` has a
solution (with `1 ≤ s, t, p`, invertible `A, B`, and `Q.PosDef`), then
`ρ²(A) < q ^ q * k ^ (1 + q̃) / (q + 1) ^ (q + 1)` and
`ρ²(B) < q ^ q * k ^ (1 + q̃) / (q + 1) ^ (q + 1)`, where `q = minExpRatio s t p` and
`q̃ = maxExpRatio s t p`. -/
theorem theorem2 [Nonempty n] {s t p : ℝ} (hs : 1 ≤ s) (ht : 1 ≤ t) (hp : 1 ≤ p)
    {A B Q : Matrix n n ℂ} (hA : IsUnit A) (hB : IsUnit B) (hQ : Q.PosDef)
    (hk : 1 < hQ.isHermitian.maxEigenvalue) (hsol : ∃ X, IsEq1Solution s t p A B Q X) :
    let k := hQ.isHermitian.maxEigenvalue
    let q := minExpRatio s t p
    let qt := maxExpRatio s t p
    A.matSpectralRadius ^ 2 < q ^ q * k ^ (1 + qt) / (q + 1) ^ (q + 1) ∧
      B.matSpectralRadius ^ 2 < q ^ q * k ^ (1 + qt) / (q + 1) ^ (q + 1) := by
  intro k q qt
  have hk_pos : 0 < k := by linarith
  have hs_ne : s ≠ 0 := by linarith
  set At : Matrix n n ℂ := k ^ (-((t / s + 1) / 2)) • A
  set Bt : Matrix n n ℂ := k ^ (-((p / s + 1) / 2)) • B
  set Qt : Matrix n n ℂ := k⁻¹ • Q
  have hAt : IsUnit At := isUnit_real_smul (Real.rpow_pos_of_pos hk_pos _).ne' hA
  have hBt : IsUnit Bt := isUnit_real_smul (Real.rpow_pos_of_pos hk_pos _).ne' hB
  have hQt : Qt.PosDef := hQ.smul (inv_pos.mpr hk_pos)
  have hkt_le : hQt.isHermitian.maxEigenvalue ≤ 1 := by
    have hQt_le : Qt ≤ (1 : Matrix n n ℂ) := by
      have h1 : k⁻¹ • Q ≤ k⁻¹ • (k • (1 : Matrix n n ℂ)) := by
        rw [Matrix.le_iff, ← smul_sub]
        exact (Matrix.le_iff.mp hQ.isHermitian.le_maxEigenvalue_smul_one).smul
          (inv_nonneg.mpr hk_pos.le)
      rwa [smul_smul, inv_mul_cancel₀ hk_pos.ne', one_smul] at h1
    have hmem : hQt.isHermitian.maxEigenvalue ∈ spectrum ℝ Qt := by
      rw [hQt.isHermitian.spectrum_real_eq_range_eigenvalues]
      exact hQt.isHermitian.isGreatest_range_eigenvalues_maxEigenvalue.1
    exact (hQt.isHermitian.le_smul_one_iff_spectrum_le 1).mp (by rwa [one_smul]) _ hmem
  obtain ⟨X, hX⟩ := hsol
  obtain ⟨hX_pos, hX_eq⟩ := (isEq1Solution_iff s t p A B Q X).mp hX
  have hsol_t : ∃ Xt, IsEq1Solution s t p At Bt Qt Xt := by
    refine ⟨k ^ (-(1 / s)) • X, (isEq1Solution_iff s t p At Bt Qt _).mpr
      ⟨hX_pos.smul (Real.rpow_pos_of_pos hk_pos _), ?_⟩⟩
    have hXs : (k ^ (-(1 / s)) • X) ^ s = k⁻¹ • X ^ s := by
      rw [hX_pos.smul_rpow (Real.rpow_pos_of_pos hk_pos _) s, ← Real.rpow_mul hk_pos.le,
        show -(1 / s) * s = -1 by field_simp [hs_ne], Real.rpow_neg_one]
    have hscale : ∀ (M : Matrix n n ℂ) (r : ℝ),
        (k ^ (-((r / s + 1) / 2)) • M)ᴴ * (k ^ (-(1 / s)) • X) ^ (-r) *
          (k ^ (-((r / s + 1) / 2)) • M) = k⁻¹ • (Mᴴ * X ^ (-r) * M) := by
      intro M r
      have hXr : (k ^ (-(1 / s)) • X) ^ (-r) = k ^ (r / s) • X ^ (-r) := by
        rw [hX_pos.smul_rpow (Real.rpow_pos_of_pos hk_pos _) (-r),
          ← Real.rpow_mul hk_pos.le, show -(1 / s) * (-r) = r / s by ring]
      have hcoeff :
          k ^ (-((r / s + 1) / 2)) * (k ^ (r / s) * k ^ (-((r / s + 1) / 2))) = k⁻¹ := by
        rw [← Real.rpow_add hk_pos, ← Real.rpow_add hk_pos,
          show -((r / s + 1) / 2) + (r / s + -((r / s + 1) / 2)) = -1 by ring, Real.rpow_neg_one]
      rw [Matrix.conjTranspose_smul, star_trivial, hXr]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hcoeff]
    rw [hXs, hscale A t, hscale B p, ← smul_add, ← smul_add, hX_eq]
  obtain ⟨hAt_lt, hBt_lt⟩ := theorem1 hs ht hp hAt hBt hQt hkt_le hsol_t
  have hq_pos : 0 < q := by
    dsimp only [q]; rw [minExpRatio_def]
    exact lt_min (div_pos (by linarith) (by linarith)) (div_pos (by linarith) (by linarith))
  have hrescale : ∀ (M : Matrix n n ℂ) (r : ℝ), r ≤ qt →
      (k ^ (-((r + 1) / 2)) • M).matSpectralRadius ^ 2 < q ^ q / (q + 1) ^ (q + 1) →
      M.matSpectralRadius ^ 2 < q ^ q * k ^ (1 + qt) / (q + 1) ^ (q + 1) := by
    intro M r hr hM_lt
    rw [matSpectralRadius_real_smul, abs_of_pos (Real.rpow_pos_of_pos hk_pos _), mul_pow] at hM_lt
    have hc_sq : (k ^ (-((r + 1) / 2))) ^ 2 = (k ^ (1 + r))⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le,
        show -((r + 1) / 2) * (2 : ℕ) = -(1 + r) by norm_num; ring, Real.rpow_neg hk_pos.le]
    rw [hc_sq, inv_mul_lt_iff₀ (Real.rpow_pos_of_pos hk_pos _), mul_comm] at hM_lt
    refine hM_lt.trans_le ?_
    rw [← mul_div_right_comm]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hk.le (by linarith))
        (by positivity)) (by positivity)
  dsimp only [qt] at hrescale ⊢; rw [maxExpRatio_def] at hrescale ⊢
  exact ⟨hrescale A (t / s) (le_max_left _ _) hAt_lt,
    hrescale B (p / s) (le_max_right _ _) hBt_lt⟩

end NecessarySpectralBounds

/-! ### Preliminary and Sharpened Spectral Intervals (`[cI, Q^(1/s)]` and `[mI, N]`) -/

section SpectralIntervals

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Preliminary spectral enclosure: for `1 ≤ s, t, p`, invertible `A, B`, and `Q.PosDef`, every
solution `X` of `IsEq1Solution s t p A B Q` satisfies `(Q - c ^ s • 1).PosDef`,
`X ∈ [c • 1, Q ^ (1 / s)]`, `X ^ s < Q`, and `(Q - X ^ s).PosDef` for `c = lowerC ...`. -/
theorem isEq1Solution_mem_Icc_lowerC_rpow [Nonempty n] {s t p : ℝ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hp : 1 ≤ p) {A B Q X : Matrix n n ℂ} (hA : IsUnit A) (hB : IsUnit B) (hQ : Q.PosDef)
    (hX : IsEq1Solution s t p A B Q X) :
    (Q - (lowerC t p A B Q hQ.isHermitian) ^ s • (1 : Matrix n n ℂ)).PosDef ∧
      X ∈ Set.Icc (lowerC t p A B Q hQ.isHermitian • (1 : Matrix n n ℂ)) (Q ^ (1 / s)) ∧
      X ^ s < Q ∧ (Q - X ^ s).PosDef := by
  obtain ⟨hX_pos, hX_eq⟩ := (isEq1Solution_iff s t p A B Q X).mp hX
  have hs0 : 0 < s := by linarith
  have hTA_pos : (Aᴴ * X ^ (-t) * A).PosDef :=
    posDef_conjTranspose_mul_posDef_mul (hX_pos.rpow_posDef _) hA
  have hTB_pos : (Bᴴ * X ^ (-p) * B).PosDef :=
    posDef_conjTranspose_mul_posDef_mul (hX_pos.rpow_posDef _) hB
  have hQXs_pos : (Q - X ^ s).PosDef := by
    have heq : Q - X ^ s = Aᴴ * X ^ (-t) * A + Bᴴ * X ^ (-p) * B := by rw [← hX_eq]; abel
    exact heq ▸ hTA_pos.add hTB_pos
  have hXs_lt_Q : X ^ s < Q := lt_of_le_of_ne (Matrix.le_iff.mpr hQXs_pos.posSemidef) fun heq ↦
    hQXs_pos.isUnit.ne_zero (by rw [heq, sub_self])
  have hXQ : X ≤ Q ^ (1 / s) := by
    have hmono := (hX_pos.rpow_posDef s).posSemidef.rpow_le_rpow_of_mem_Icc_zero_one
      ⟨by positivity, div_le_one_of_le₀ hs hs0.le⟩ hXs_lt_Q.le
    rwa [CFC.rpow_rpow X s (1 / s) hX_pos.isStrictlyPositive,
      mul_one_div_cancel hs0.ne', CFC.rpow_one X hX_pos.posSemidef.nonneg] at hmono
  have h_lower_single : ∀ {M : Matrix n n ℂ} {r : ℝ}, 1 ≤ r → IsUnit M →
      Mᴴ * X ^ (-r) * M ≤ Q →
      (isHermitian_mul_inv_mul_conjTranspose M hQ.isHermitian).minEigenvalue ^ (1 / r) •
        (1 : Matrix n n ℂ) ≤ X := by
    intro M r hr hM h_le
    have hr0 : 0 < r := by linarith
    have hMQM_pos := posDef_mul_posDef_mul_conjTranspose hQ.inv hM
    exact (smul_one_rpow_le_rpow hMQM_pos.minEigenvalue_pos (div_pos one_pos hr0).le
      (isHermitian_mul_inv_mul_conjTranspose M hQ.isHermitian).minEigenvalue_smul_one_le).trans
      (lower_rpow_le_of_conj_le hr hM hQ hX_pos h_le)
  have hA_le : Aᴴ * X ^ (-t) * A ≤ Q := by
    have heq : Q - Aᴴ * X ^ (-t) * A = X ^ s + Bᴴ * X ^ (-p) * B := by rw [← hX_eq]; abel
    exact Matrix.le_iff.mpr (heq ▸ ((hX_pos.rpow_posDef s).add hTB_pos).posSemidef)
  have hB_le : Bᴴ * X ^ (-p) * B ≤ Q := by
    have heq : Q - Bᴴ * X ^ (-p) * B = X ^ s + Aᴴ * X ^ (-t) * A := by rw [← hX_eq]; abel
    exact Matrix.le_iff.mpr (heq ▸ ((hX_pos.rpow_posDef s).add hTA_pos).posSemidef)
  have hcX : lowerC t p A B Q hQ.isHermitian • (1 : Matrix n n ℂ) ≤ X := by
    rw [lowerC_def]
    rcases le_total
        ((isHermitian_mul_inv_mul_conjTranspose A hQ.isHermitian).minEigenvalue ^ (1 / t))
        ((isHermitian_mul_inv_mul_conjTranspose B hQ.isHermitian).minEigenvalue ^ (1 / p))
      with h | h
    · rw [max_eq_right h]; exact h_lower_single hp hB hB_le
    · rw [max_eq_left h]; exact h_lower_single ht hA hA_le
  have hc_pos : 0 < lowerC t p A B Q hQ.isHermitian := by
    have hA_pos := (posDef_mul_posDef_mul_conjTranspose hQ.inv hA).minEigenvalue_pos
    rw [lowerC_def]; exact lt_of_lt_of_le (Real.rpow_pos_of_pos hA_pos _) (le_max_left _ _)
  have hQc_pos : (Q - lowerC t p A B Q hQ.isHermitian ^ s • (1 : Matrix n n ℂ)).PosDef := by
    have heq : Q - lowerC t p A B Q hQ.isHermitian ^ s • (1 : Matrix n n ℂ) =
        (Q - X ^ s) + (X ^ s - lowerC t p A B Q hQ.isHermitian ^ s • (1 : Matrix n n ℂ)) := by
      abel
    exact heq ▸
      hQXs_pos.add_posSemidef (Matrix.le_iff.mp (smul_one_rpow_le_rpow hc_pos hs0.le hcX))
  exact ⟨hQc_pos, ⟨hcX, hXQ⟩, hXs_lt_Q, hQXs_pos⟩

/-- Preliminary spectral enclosure for the normalized equation: every solution `Y` of
`IsEqu2Solution s t p A B Q` satisfies `Y ∈ [(lowerC ... ) ^ s • 1, Q]`. -/
theorem isEqu2Solution_mem_Icc_lowerC_pow [Nonempty n] {s t p : ℝ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hp : 1 ≤ p) {A B Q Y : Matrix n n ℂ} (hA : IsUnit A) (hB : IsUnit B) (hQ : Q.PosDef)
    (hY : IsEqu2Solution s t p A B Q Y) :
    Y ∈ Set.Icc ((lowerC t p A B Q hQ.isHermitian) ^ s • (1 : Matrix n n ℂ)) Q := by
  have hs0 : 0 < s := by linarith
  have hY_pos := ((isEqu2Solution_iff s t p A B Q Y).mp hY).1
  have hX := (isEqu2Solution_rpow_inv_iff_isEq1Solution hs0 A B Q hY_pos).mp hY
  have hc_pos : 0 < lowerC t p A B Q hQ.isHermitian := by
    have hA_pos := (posDef_mul_posDef_mul_conjTranspose hQ.inv hA).minEigenvalue_pos
    rw [lowerC_def]; exact lt_of_lt_of_le (Real.rpow_pos_of_pos hA_pos _) (le_max_left _ _)
  obtain ⟨_, ⟨hcX, _⟩, hXs_lt_Q, _⟩ :=
    isEq1Solution_mem_Icc_lowerC_rpow hs ht hp hA hB hQ hX
  have hYs : (Y ^ (1 / s)) ^ s = Y := by
    rw [CFC.rpow_rpow Y (1 / s) s hY_pos.isStrictlyPositive, one_div_mul_cancel hs0.ne',
      CFC.rpow_one Y hY_pos.posSemidef.nonneg]
  have hlow := smul_one_rpow_le_rpow hc_pos hs0.le hcX
  rw [hYs] at hlow
  exact ⟨hlow, hYs ▸ hXs_lt_Q.le⟩

/-- Sharpened spectral enclosure: for `1 ≤ s, t, p`, invertible `A, B`, and `Q.PosDef`, any
solution `X` of `IsEq1Solution s t p A B Q` satisfies `(thm1UpperNInner ...).PosDef` and
`X ∈ [thm1LowerM ... • 1, thm1UpperN ...]`. -/
theorem thm1 [Nonempty n] {s t p : ℝ} (hs : 1 ≤ s) (ht : 1 ≤ t) (hp : 1 ≤ p)
    {A B Q X : Matrix n n ℂ} (hA : IsUnit A) (hB : IsUnit B) (hQ : Q.PosDef)
    (hX : IsEq1Solution s t p A B Q X) :
    (thm1UpperNInner s t p A B Q hQ.isHermitian).PosDef ∧
      X ∈ Set.Icc (thm1LowerM s t p A B Q hQ.isHermitian • (1 : Matrix n n ℂ))
        (thm1UpperN s t p A B Q hQ.isHermitian) := by
  obtain ⟨hQc_pos, ⟨hcX, hXQ⟩, _, hQXs_pos⟩ :=
    isEq1Solution_mem_Icc_lowerC_rpow hs ht hp hA hB hQ hX
  obtain ⟨hX_pos, hX_eq⟩ := (isEq1Solution_iff s t p A B Q X).mp hX
  have hs0 : 0 < s := by linarith
  have hQmin_pos : 0 < hQ.isHermitian.inv.minEigenvalue := hQ.inv.minEigenvalue_pos
  have hQmax_pos : 0 < hQ.isHermitian.inv.maxEigenvalue :=
    lt_of_lt_of_le hQmin_pos hQ.isHermitian.inv.minEigenvalue_le_maxEigenvalue
  set ρ : ℝ := hQ.isHermitian.inv.minEigenvalue / hQ.isHermitian.inv.maxEigenvalue
  have hinv_le : Q ^ (-(1 / s)) ≤ X⁻¹ := by
    have h := hX_pos.inv_le_inv hXQ; rwa [posDef_inv_rpow hQ (1 / s)] at h
  have hQm :
      hQ.isHermitian.inv.minEigenvalue ^ (1 / s) • (1 : Matrix n n ℂ) ≤ Q ^ (-(1 / s)) := by
    rw [hQ.rpow_neg (1 / s)]
    exact smul_one_rpow_le_rpow hQmin_pos (by positivity)
      hQ.isHermitian.inv.minEigenvalue_smul_one_le
  have hQM :
      Q ^ (-(1 / s)) ≤ hQ.isHermitian.inv.maxEigenvalue ^ (1 / s) • (1 : Matrix n n ℂ) := by
    rw [hQ.rpow_neg (1 / s)]
    exact rpow_le_smul_one_rpow hQmax_pos.le (by positivity) hQ.inv.posSemidef
      hQ.isHermitian.inv.le_maxEigenvalue_smul_one
  have h_upper_conj : ∀ (M : Matrix n n ℂ) {r : ℝ}, 1 ≤ r →
      ρ ^ ((r - 1) / s) • (Mᴴ * Q ^ (-(r / s)) * M) ≤ Mᴴ * X ^ (-r) * M := by
    intro M r hr
    have hf := (Matrix.PosDef.rpow_le_cond_mul_rpow (Real.rpow_pos_of_pos hQmin_pos _)
      hX_pos.inv.minEigenvalue_pos hr hQm hQM hX_pos.isHermitian.inv.minEigenvalue_smul_one_le
      hX_pos.isHermitian.inv.le_maxEigenvalue_smul_one hinv_le).1
    have hcoeff : (hQ.isHermitian.inv.maxEigenvalue ^ (1 / s) /
        hQ.isHermitian.inv.minEigenvalue ^ (1 / s)) ^ (r - 1) = (ρ ^ ((r - 1) / s))⁻¹ := by
      rw [← Real.div_rpow hQmax_pos.le hQmin_pos.le, ← Real.rpow_mul (by positivity),
        show (1 / s) * (r - 1) = (r - 1) / s by ring,
        ← inv_div hQ.isHermitian.inv.minEigenvalue hQ.isHermitian.inv.maxEigenvalue,
        Real.inv_rpow (by positivity)]
    rw [CFC.rpow_rpow Q (-(1 / s)) r hQ.isStrictlyPositive, show -(1 / s) * r = -(r / s) by ring,
      ← hX_pos.rpow_neg r, hcoeff] at hf
    have hα_pos : 0 < ρ ^ ((r - 1) / s) := Real.rpow_pos_of_pos (div_pos hQmin_pos hQmax_pos) _
    have hscaled : ρ ^ ((r - 1) / s) • Q ^ (-(r / s)) ≤
        ρ ^ ((r - 1) / s) • ((ρ ^ ((r - 1) / s))⁻¹ • X ^ (-r)) := by
      rw [Matrix.le_iff, ← smul_sub]; exact (Matrix.le_iff.mp hf).smul hα_pos.le
    rw [smul_smul, mul_inv_cancel₀ hα_pos.ne', one_smul] at hscaled
    simpa only [Matrix.conjTranspose_conjTranspose, Matrix.mul_smul, Matrix.smul_mul] using
      conjugate_le_conjugate Mᴴ hscaled
  have hXs_le_Ninner : X ^ s ≤ thm1UpperNInner s t p A B Q hQ.isHermitian := by
    rw [thm1UpperNInner_def]
    have hsum_le : ρ ^ ((t - 1) / s) • (Aᴴ * Q ^ (-(t / s)) * A) +
        ρ ^ ((p - 1) / s) • (Bᴴ * Q ^ (-(p / s)) * B) ≤ Q - X ^ s := by
      have hrhs : Aᴴ * X ^ (-t) * A + Bᴴ * X ^ (-p) * B = Q - X ^ s := by rw [← hX_eq]; abel
      exact hrhs ▸ add_le_add (h_upper_conj A ht) (h_upper_conj B hp)
    rw [Matrix.le_iff] at hsum_le ⊢
    have heq : Q - ρ ^ ((t - 1) / s) • (Aᴴ * Q ^ (-(t / s)) * A) -
        ρ ^ ((p - 1) / s) • (Bᴴ * Q ^ (-(p / s)) * B) - X ^ s =
        (Q - X ^ s) - (ρ ^ ((t - 1) / s) • (Aᴴ * Q ^ (-(t / s)) * A) +
        ρ ^ ((p - 1) / s) • (Bᴴ * Q ^ (-(p / s)) * B)) := by abel
    rwa [heq]
  have hNinner_pos : (thm1UpperNInner s t p A B Q hQ.isHermitian).PosDef := by
    have heq : thm1UpperNInner s t p A B Q hQ.isHermitian =
        X ^ s + (thm1UpperNInner s t p A B Q hQ.isHermitian - X ^ s) := by abel
    exact heq ▸ (hX_pos.rpow_posDef s).add_posSemidef (Matrix.le_iff.mp hXs_le_Ninner)
  have hXN : X ≤ thm1UpperN s t p A B Q hQ.isHermitian := by
    rw [thm1UpperN_def]
    have hmono := (hX_pos.rpow_posDef s).posSemidef.rpow_le_rpow_of_mem_Icc_zero_one
      ⟨by positivity, div_le_one_of_le₀ hs hs0.le⟩ hXs_le_Ninner
    rwa [CFC.rpow_rpow X s (1 / s) hX_pos.isStrictlyPositive,
      mul_one_div_cancel hs0.ne', CFC.rpow_one X hX_pos.posSemidef.nonneg] at hmono
  have hc_pos : 0 < lowerC t p A B Q hQ.isHermitian := by
    have hA_pos := (posDef_mul_posDef_mul_conjTranspose hQ.inv hA).minEigenvalue_pos
    rw [lowerC_def]; exact lt_of_lt_of_le (Real.rpow_pos_of_pos hA_pos _) (le_max_left _ _)
  have hQXs_le_Qc : Q - X ^ s ≤ Q - lowerC t p A B Q hQ.isHermitian ^ s • (1 : Matrix n n ℂ) :=
    sub_le_sub_left (smul_one_rpow_le_rpow hc_pos hs0.le hcX) Q
  let hQc_herm := isHermitian_sub_smul_one hQ.isHermitian (lowerC t p A B Q hQ.isHermitian ^ s)
  have h_lower_branch : ∀ {M : Matrix n n ℂ} {r : ℝ}, 1 ≤ r → IsUnit M →
      Mᴴ * X ^ (-r) * M ≤ Q - X ^ s →
      (isHermitian_mul_inv_mul_conjTranspose M hQc_herm).minEigenvalue ^ (1 / r) •
        (1 : Matrix n n ℂ) ≤ X := by
    intro M r hr hM hM_le
    have hr0 : 0 < r := by linarith
    have hM'_pos := posDef_mul_posDef_mul_conjTranspose hQc_pos.inv hM
    have hpow_le := hM'_pos.posSemidef.rpow_le_rpow_of_mem_Icc_zero_one
      ⟨by positivity, div_le_one_of_le₀ hr hr0.le⟩
      (conjugate_le_conjugate M (hQXs_pos.inv_le_inv hQXs_le_Qc))
    have hmin_le := smul_one_rpow_le_rpow hM'_pos.minEigenvalue_pos (div_pos one_pos hr0).le
      (isHermitian_mul_inv_mul_conjTranspose M hQc_herm).minEigenvalue_smul_one_le
    exact hmin_le.trans (hpow_le.trans (lower_rpow_le_of_conj_le hr hM hQXs_pos hX_pos hM_le))
  have hA_le_QXs : Aᴴ * X ^ (-t) * A ≤ Q - X ^ s := Matrix.le_iff.mpr (by
    rw [show (Q - X ^ s) - Aᴴ * X ^ (-t) * A = Bᴴ * X ^ (-p) * B by rw [← hX_eq]; abel]
    exact (posDef_conjTranspose_mul_posDef_mul (hX_pos.rpow_posDef _) hB).posSemidef)
  have hB_le_QXs : Bᴴ * X ^ (-p) * B ≤ Q - X ^ s := Matrix.le_iff.mpr (by
    rw [show (Q - X ^ s) - Bᴴ * X ^ (-p) * B = Aᴴ * X ^ (-t) * A by rw [← hX_eq]; abel]
    exact (posDef_conjTranspose_mul_posDef_mul (hX_pos.rpow_posDef _) hA).posSemidef)
  have hmX : thm1LowerM s t p A B Q hQ.isHermitian • (1 : Matrix n n ℂ) ≤ X := by
    rw [thm1LowerM_def]
    rcases le_total
        ((isHermitian_mul_inv_mul_conjTranspose A hQc_herm).minEigenvalue ^ (1 / t))
        ((isHermitian_mul_inv_mul_conjTranspose B hQc_herm).minEigenvalue ^ (1 / p)) with h | h
    · rw [max_eq_right h]; exact h_lower_branch hp hB hB_le_QXs
    · rw [max_eq_left h]; exact h_lower_branch ht hA hA_le_QXs
  exact ⟨hNinner_pos, hmX, hXN⟩

/-- Under `1 ≤ s, t, p`, invertible `A, B`, `Q.PosDef`, `(Q - c ^ s • 1).PosDef`, and
`(thm1UpperNInner ...).PosSemidef`, the sharpened interval `[m • 1, N]` is contained in
`[c • 1, Q ^ (1 / s)]`. -/
theorem thm1_Icc_subset_of_posDef [Nonempty n] {s t p : ℝ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hp : 1 ≤ p) {A B Q : Matrix n n ℂ} (hA : IsUnit A) (hB : IsUnit B) (hQ : Q.PosDef)
    (hQc : (Q - lowerC t p A B Q hQ.isHermitian ^ s • (1 : Matrix n n ℂ)).PosDef)
    (hN : (thm1UpperNInner s t p A B Q hQ.isHermitian).PosSemidef) :
    Set.Icc (thm1LowerM s t p A B Q hQ.isHermitian • (1 : Matrix n n ℂ))
        (thm1UpperN s t p A B Q hQ.isHermitian) ⊆
      Set.Icc (lowerC t p A B Q hQ.isHermitian • (1 : Matrix n n ℂ)) (Q ^ (1 / s)) := by
  refine Set.Icc_subset_Icc ?_ ?_
  · have hc_nn : 0 ≤ lowerC t p A B Q hQ.isHermitian := by
      have hA_pos := (posDef_mul_posDef_mul_conjTranspose hQ.inv hA).minEigenvalue_pos
      rw [lowerC_def]; exact le_trans (Real.rpow_nonneg hA_pos.le _) (le_max_left _ _)
    have hQc_le_Q : Q - lowerC t p A B Q hQ.isHermitian ^ s • (1 : Matrix n n ℂ) ≤ Q := by
      rw [Matrix.le_iff, show Q - (Q - lowerC t p A B Q hQ.isHermitian ^ s • (1 : Matrix n n ℂ)) =
        lowerC t p A B Q hQ.isHermitian ^ s • (1 : Matrix n n ℂ) by abel]
      exact (Matrix.PosSemidef.one).smul (Real.rpow_nonneg hc_nn s)
    have hQinv_le := hQc.inv_le_inv hQc_le_Q
    let hQc_herm := isHermitian_sub_smul_one hQ.isHermitian (lowerC t p A B Q hQ.isHermitian ^ s)
    have hmin_branch : ∀ {M : Matrix n n ℂ} {r : ℝ}, 1 ≤ r → IsUnit M →
        (isHermitian_mul_inv_mul_conjTranspose M hQ.isHermitian).minEigenvalue ^ (1 / r) ≤
          (isHermitian_mul_inv_mul_conjTranspose M hQc_herm).minEigenvalue ^ (1 / r) := by
      intro M r hr hM
      have hM_pos := posDef_mul_posDef_mul_conjTranspose hQ.inv hM
      have hmin_le := minEigenvalue_le_minEigenvalue_of_le
        (isHermitian_mul_inv_mul_conjTranspose M hQ.isHermitian)
        (isHermitian_mul_inv_mul_conjTranspose M hQc_herm) (conjugate_le_conjugate M hQinv_le)
      exact Real.rpow_le_rpow hM_pos.minEigenvalue_pos.le hmin_le
        (div_pos one_pos (by linarith)).le
    have hc_le_m : lowerC t p A B Q hQ.isHermitian ≤ thm1LowerM s t p A B Q hQ.isHermitian := by
      rw [lowerC_def, thm1LowerM_def]; exact max_le_max (hmin_branch ht hA) (hmin_branch hp hB)
    rw [Matrix.le_iff, ← sub_smul]
    exact (Matrix.PosSemidef.one).smul (sub_nonneg.mpr hc_le_m)
  · rw [thm1UpperN_def]
    have hQmin_pos : 0 < hQ.isHermitian.inv.minEigenvalue := hQ.inv.minEigenvalue_pos
    have hQmax_pos : 0 < hQ.isHermitian.inv.maxEigenvalue :=
      lt_of_lt_of_le hQmin_pos hQ.isHermitian.inv.minEigenvalue_le_maxEigenvalue
    set ρ : ℝ := hQ.isHermitian.inv.minEigenvalue / hQ.isHermitian.inv.maxEigenvalue
    have hN_le_Q : thm1UpperNInner s t p A B Q hQ.isHermitian ≤ Q := by
      rw [thm1UpperNInner_def, Matrix.le_iff,
        show Q - (Q - ρ ^ ((t - 1) / s) • (Aᴴ * Q ^ (-(t / s)) * A) -
          ρ ^ ((p - 1) / s) • (Bᴴ * Q ^ (-(p / s)) * B)) =
          ρ ^ ((t - 1) / s) • (Aᴴ * Q ^ (-(t / s)) * A) +
          ρ ^ ((p - 1) / s) • (Bᴴ * Q ^ (-(p / s)) * B) by abel]
      exact ((hQ.rpow_posDef _).posSemidef.conjTranspose_mul_mul_same A |>.smul
          (Real.rpow_nonneg (div_pos hQmin_pos hQmax_pos).le _)).add
        ((hQ.rpow_posDef _).posSemidef.conjTranspose_mul_mul_same B |>.smul
          (Real.rpow_nonneg (div_pos hQmin_pos hQmax_pos).le _))
    exact hN.rpow_le_rpow_of_mem_Icc_zero_one
      ⟨by positivity, div_le_one_of_le₀ hs (by linarith)⟩ hN_le_Q

/-- Whenever `1 ≤ s, t, p`, invertible `A, B`, and `Q.PosDef` admit a solution of
`IsEq1Solution s t p A B Q`, then
`[thm1LowerM ... • 1, thm1UpperN ...] ⊆ [lowerC ... • 1, Q ^ (1 / s)]`. -/
theorem thm1_Icc_subset_of_exists_sol [Nonempty n] {s t p : ℝ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hp : 1 ≤ p) {A B Q : Matrix n n ℂ} (hA : IsUnit A) (hB : IsUnit B) (hQ : Q.PosDef)
    (hsol : ∃ X, IsEq1Solution s t p A B Q X) :
    Set.Icc (thm1LowerM s t p A B Q hQ.isHermitian • (1 : Matrix n n ℂ))
        (thm1UpperN s t p A B Q hQ.isHermitian) ⊆
      Set.Icc (lowerC t p A B Q hQ.isHermitian • (1 : Matrix n n ℂ)) (Q ^ (1 / s)) := by
  obtain ⟨X, hX⟩ := hsol
  exact thm1_Icc_subset_of_posDef hs ht hp hA hB hQ
    (isEq1Solution_mem_Icc_lowerC_rpow hs ht hp hA hB hQ hX).1
    (thm1 hs ht hp hA hB hQ hX).1.posSemidef

end SpectralIntervals

/-! ### Column-Orthonormal Factorization -/

section Factorization

/-- A complex matrix `M : Matrix m n ℂ` satisfies `Mᴴ * M = 1` if and only if its columns form an
orthonormal family in `EuclideanSpace ℂ m`. -/
theorem colOrthonormal_iff_orthonormal {m n : Type*} [Fintype m] [DecidableEq n]
    (M : Matrix m n ℂ) :
    Mᴴ * M = 1 ↔
      Orthonormal ℂ (fun j : n ↦ (EuclideanSpace.equiv m ℂ).symm (fun i ↦ M i j)) := by
  have hinner (i j : n) :
      ⟪(EuclideanSpace.equiv m ℂ).symm (fun r ↦ M r i),
        (EuclideanSpace.equiv m ℂ).symm (fun r ↦ M r j)⟫_ℂ = (Mᴴ * M) i j := by
    rw [PiLp.coe_symm_continuousLinearEquiv, EuclideanSpace.inner_toLp_toLp]
    simp only [dotProduct, Pi.star_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
  rw [orthonormal_iff_ite]
  simp_rw [hinner, ← Matrix.one_apply]
  exact Matrix.ext_iff.symm

/-- Column-orthonormal factorization characterization: for `1 ≤ s`, `1 ≤ t`, invertible `A`, and
`Q.PosDef`, `IsEq1Solution s t p A B Q` has a solution if and only if
`A = (U * Λ * Uᴴ) ^ (t / (2 * s)) * N₁` and `B = (U * Λ * Uᴴ) ^ (p / (2 * s)) * N₂` for some
unitary `U`, diagonal `Λ`, and matrices `N₁, N₂` such that the stacked matrix
`[Λ ^ (1 / 2) * Uᴴ * Q ^ (-(1 / 2)); N₁ * Q ^ (-(1 / 2)); N₂ * Q ^ (-(1 / 2))]` satisfies
`Mᴴ * M = 1`. -/
theorem thm4 {n : Type*} [Fintype n] [DecidableEq n] {s t p : ℝ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    {A B Q : Matrix n n ℂ} (hA : IsUnit A) (hQ : Q.PosDef) :
    (∃ X, IsEq1Solution s t p A B Q X) ↔
      ∃ (U Λ N₁ N₂ : Matrix n n ℂ),
        U ∈ Matrix.unitaryGroup n ℂ ∧ Λ.IsDiag ∧
          A = (U * Λ * Uᴴ) ^ (t / (2 * s)) * N₁ ∧
          B = (U * Λ * Uᴴ) ^ (p / (2 * s)) * N₂ ∧
          let M := Matrix.fromRows (Λ ^ (1 / 2 : ℝ) * Uᴴ * Q ^ (-(1 / 2 : ℝ)))
            (Matrix.fromRows (N₁ * Q ^ (-(1 / 2 : ℝ))) (N₂ * Q ^ (-(1 / 2 : ℝ))))
          Mᴴ * M = 1 := by
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < t := by linarith
  have hQhalf_herm : (Q ^ (-(1 / 2 : ℝ))).IsHermitian := (hQ.rpow_posDef _).isHermitian
  have h_stack_mul : ∀ {U Λ N₁ N₂ : Matrix n n ℂ}, Λ.PosDef →
      let M := Matrix.fromRows (Λ ^ (1 / 2 : ℝ) * Uᴴ * Q ^ (-(1 / 2 : ℝ)))
        (Matrix.fromRows (N₁ * Q ^ (-(1 / 2 : ℝ))) (N₂ * Q ^ (-(1 / 2 : ℝ))))
      Mᴴ * M = Q ^ (-(1 / 2 : ℝ)) *
        ((U * Λ * Uᴴ) + N₁ᴴ * N₁ + N₂ᴴ * N₂) * Q ^ (-(1 / 2 : ℝ)) := by
    intro U Λ N₁ N₂ hΛ_pos M
    have hΛ_sq : Λ ^ (1 / 2 : ℝ) * Λ ^ (1 / 2 : ℝ) = Λ := by
      rw [← CFC.rpow_add hΛ_pos.isUnit, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
        CFC.rpow_one Λ hΛ_pos.posSemidef.nonneg]
    have hM0 : (Λ ^ (1 / 2 : ℝ) * Uᴴ * Q ^ (-(1 / 2 : ℝ)))ᴴ *
        (Λ ^ (1 / 2 : ℝ) * Uᴴ * Q ^ (-(1 / 2 : ℝ))) =
        Q ^ (-(1 / 2 : ℝ)) * (U * Λ * Uᴴ) * Q ^ (-(1 / 2 : ℝ)) := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hQhalf_herm.eq,
        (hΛ_pos.rpow_posDef _).isHermitian.eq, Matrix.conjTranspose_conjTranspose]
      calc _ = Q ^ (-(1 / 2 : ℝ)) * (U * (Λ ^ (1 / 2 : ℝ) * Λ ^ (1 / 2 : ℝ)) * Uᴴ) *
              Q ^ (-(1 / 2 : ℝ)) := by simp only [Matrix.mul_assoc]
        _ = Q ^ (-(1 / 2 : ℝ)) * (U * Λ * Uᴴ) * Q ^ (-(1 / 2 : ℝ)) := by rw [hΛ_sq]
    have hMi : ∀ N : Matrix n n ℂ, (N * Q ^ (-(1 / 2 : ℝ)))ᴴ * (N * Q ^ (-(1 / 2 : ℝ))) =
        Q ^ (-(1 / 2 : ℝ)) * (Nᴴ * N) * Q ^ (-(1 / 2 : ℝ)) := fun N ↦ by
      rw [Matrix.conjTranspose_mul, hQhalf_herm.eq]; simp only [Matrix.mul_assoc]
    dsimp only [M]
    rw [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.fromCols_mul_fromRows,
      Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.fromCols_mul_fromRows,
      hM0, hMi N₁, hMi N₂]
    simp only [← Matrix.mul_add, ← Matrix.add_mul, add_assoc]
  have hgram : ∀ {Y M : Matrix n n ℂ} {r : ℝ}, Y.PosDef →
      (Y ^ (-(r / (2 * s))) * M)ᴴ * (Y ^ (-(r / (2 * s))) * M) = Mᴴ * Y ^ (-(r / s)) * M :=
    fun {Y M r} hY ↦ by
      have h := conjTranspose_rpow_neg_mul_self hY (r / (2 * s)) (A := M)
      rwa [show 2 * (r / (2 * s)) = r / s by ring] at h
  constructor
  · intro hsol
    obtain ⟨Y, hY⟩ := (exists_isEq1Solution_iff_exists_isEqu2Solution hs0 A B Q).mp hsol
    obtain ⟨hY_pos, hY_eq⟩ := (isEqu2Solution_iff s t p A B Q Y).mp hY
    set U : Matrix n n ℂ := (hY_pos.isHermitian.eigenvectorUnitary : Matrix n n ℂ)
    set Λ : Matrix n n ℂ := Matrix.diagonal (fun i ↦ (hY_pos.isHermitian.eigenvalues i : ℂ))
    have hspec : U * Λ * Uᴴ = Y := by
      simpa only [U, Λ, CFC.rpow_one Y hY_pos.posSemidef.nonneg, Real.rpow_one] using
        (posDef_rpow_spectral hY_pos 1).symm
    have hΛ_pos : Λ.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by
      rw [Complex.pos_iff, Complex.ofReal_re, Complex.ofReal_im]
      exact ⟨hY_pos.eigenvalues_pos i, rfl⟩
    have hfac : ∀ (M : Matrix n n ℂ) (r : ℝ),
        M = (U * Λ * Uᴴ) ^ (r / (2 * s)) * (Y ^ (-(r / (2 * s))) * M) := fun M r ↦ by
      rw [hspec, ← Matrix.mul_assoc, CFC.rpow_mul_rpow_neg _ hY_pos.isStrictlyPositive,
        Matrix.one_mul]
    refine ⟨U, Λ, Y ^ (-(t / (2 * s))) * A, Y ^ (-(p / (2 * s))) * B,
      hY_pos.isHermitian.eigenvectorUnitary.2, Matrix.isDiag_diagonal _, hfac A t, hfac B p, ?_⟩
    dsimp only
    rw [h_stack_mul hΛ_pos, hspec, hgram (r := t) hY_pos, hgram (r := p) hY_pos, hY_eq]
    calc Q ^ (-(1 / 2 : ℝ)) * Q * Q ^ (-(1 / 2 : ℝ))
        = Q ^ (-(1 / 2 : ℝ)) * Q ^ (1 : ℝ) * Q ^ (-(1 / 2 : ℝ)) := by
            rw [CFC.rpow_one Q hQ.posSemidef.nonneg]
      _ = 1 := by
            rw [← CFC.rpow_add hQ.isUnit, ← CFC.rpow_add hQ.isUnit,
              show -(1 / 2 : ℝ) + 1 + -(1 / 2 : ℝ) = 0 by norm_num,
              CFC.rpow_zero Q hQ.posSemidef.nonneg]
  · rintro ⟨U, Λ, N₁, N₂, hU, _, hA_fac, hB_fac, hM⟩
    rcases isEmpty_or_nonempty n with hE | hNE
    · refine ⟨0, (isEq1Solution_iff s t p A B Q 0).mpr ⟨?_, Subsingleton.elim _ _⟩⟩
      exact ⟨Matrix.isHermitian_zero, fun x hx ↦ (hx (Subsingleton.elim x 0)).elim⟩
    · set Y : Matrix n n ℂ := U * Λ * Uᴴ
      have hY_pos : Y.PosDef := posDef_of_rpow_isUnit (div_pos ht0 (by positivity)).ne'
        (isUnit_of_isUnit_mul_left (hA_fac ▸ hA))
      have hUU : U * Uᴴ = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
      have hUU' : Uᴴ * U = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
      have hΛ_pos : Λ.PosDef := by
        have heq : Uᴴ * Y * U = Λ := calc Uᴴ * (U * Λ * Uᴴ) * U
            = (Uᴴ * U) * Λ * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
          _ = Λ := by rw [hUU', Matrix.one_mul, Matrix.mul_one]
        exact heq ▸ posDef_conjTranspose_mul_posDef_mul hY_pos ⟨⟨U, Uᴴ, hUU, hUU'⟩, rfl⟩
      have hN_eq : ∀ {M N : Matrix n n ℂ} {r : ℝ},
          M = Y ^ (r / (2 * s)) * N → N = Y ^ (-(r / (2 * s))) * M := fun {M N r} h ↦ by
        calc N = (Y ^ (-(r / (2 * s))) * Y ^ (r / (2 * s))) * N := by
                rw [CFC.rpow_neg_mul_rpow _ hY_pos.isStrictlyPositive, Matrix.one_mul]
          _ = Y ^ (-(r / (2 * s))) * M := by rw [Matrix.mul_assoc, ← h]
      have hM' : Q ^ (-(1 / 2 : ℝ)) *
          (Y + Aᴴ * Y ^ (-(t / s)) * A + Bᴴ * Y ^ (-(p / s)) * B) * Q ^ (-(1 / 2 : ℝ)) = 1 := by
        rw [← hgram (r := t) hY_pos, ← hgram (r := p) hY_pos, ← hN_eq hA_fac, ← hN_eq hB_fac,
          ← h_stack_mul hΛ_pos]
        exact hM
      have hY_eq : Y + Aᴴ * Y ^ (-(t / s)) * A + Bᴴ * Y ^ (-(p / s)) * B = Q := by
        have hmul := congrArg (fun Z ↦ Q ^ (1 / 2 : ℝ) * Z * Q ^ (1 / 2 : ℝ)) hM'
        simp only [Matrix.mul_assoc] at hmul
        rw [CFC.rpow_neg_mul_rpow (1 / 2 : ℝ) hQ.isStrictlyPositive, Matrix.mul_one] at hmul
        simp only [← Matrix.mul_assoc] at hmul
        rw [CFC.rpow_mul_rpow_neg (1 / 2 : ℝ) hQ.isStrictlyPositive, Matrix.one_mul,
          Matrix.mul_one, ← CFC.rpow_add hQ.isUnit, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
          CFC.rpow_one Q hQ.posSemidef.nonneg] at hmul
        exact hmul
      exact (exists_isEq1Solution_iff_exists_isEqu2Solution hs0 A B Q).mpr
        ⟨Y, (isEqu2Solution_iff s t p A B Q Y).mpr ⟨hY_pos, hY_eq⟩⟩

end Factorization

end Papers.arxiv_1907_08408

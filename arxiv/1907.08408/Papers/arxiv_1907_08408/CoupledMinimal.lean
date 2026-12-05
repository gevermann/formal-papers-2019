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

public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_1907_08408.Defs

import PaperLib.Analysis.Matrix.BhatiaDavis
import PaperLib.Analysis.Matrix.Loewner.Kantorovich
import PaperLib.Analysis.Matrix.Loewner.PowerConvexity
import PaperLib.Analysis.Matrix.Loewner.PowerLipschitz
import PaperLib.Analysis.Matrix.WeightedGeometricMean
import PaperLib.LinearAlgebra.Matrix.DiagDominant
import PaperLib.Topology.FixedPoint.CoupledFixedPoint.Basic
import PaperLib.Topology.FixedPoint.CoupledFixedPoint.Existence
import PaperLib.Topology.FixedPoint.CoupledFixedPoint.Uniqueness
import TauCeti.Analysis.Convex.SchauderFixedPoint
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Rpow
import TauCeti.Topology.Instances.Matrix

/-!
# Coupled Fixed-Point Scheme, Minimal Solution, and Example for arXiv:1907.08408

Formalization of the equivalence between equations `(1)` and `(17)`, the spectral enclosure
`[m₁ I, N₁]`, the coupled fixed-point existence/uniqueness/Schauder-enclosure/convergence theorem,
the minimal Hermitian positive definite solution remarks, and the three-dimensional numerical
example in Pakhira–Bose–Hossein, *Solutions of a class of nonlinear matrix equations*
(`arXiv:1907.08408`), verified under standard Lean axioms.

## Main declarations

- Equivalence and bounds: `isEq1Solution_rpow_iff_isEq17Solution`,
  `isEq17Solution_rpow_inv_iff_isEq1Solution`, `exists_isEq1Solution_iff_exists_isEq17Solution`,
  `thm7A_smul_one_le_of_isEq17Solution`, `isEq17Solution_mem_Icc_m1_N1`.
- Coupled fixed-point & minimal solution: `thm7`, `thm7_minimal_eq17`, `thm7_minimal_eq1`.
- Three-dimensional example: `ex2Q`, `ex2A`, `ex2B`, `ex2_isUnit_A`, `ex2_isUnit_B`,
  `ex2_posDef_Q`, `ex2_satisfies_thm7_hypotheses`, `ex2_existsUnique_minimal_solution`.

## Source correspondence

Corresponds to `MH.tex` (`arXiv:1907.08408`), lines 542–731.
All statements are proved under standard Lean axioms with no errata in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_1907_08408

open Set PaperLib
open scoped ComplexOrder Matrix MatrixOrder Matrix.Norms.L2Operator

section SharedPrivateHelpers

private lemma smul_one_le_smul_one_of_le {n : Type*} [DecidableEq n] {a b : ℝ} (hab : a ≤ b) :
    a • (1 : Matrix n n ℂ) ≤ b • (1 : Matrix n n ℂ) := by
  rw [Matrix.le_iff, ← sub_smul]
  exact (Matrix.PosDef.one (n := n) (R := ℂ)).posSemidef.smul (sub_nonneg.mpr hab)

private lemma convex_Icc_matrix {n : Type*} (a b : Matrix n n ℂ) : Convex ℝ (Set.Icc a b) := by
  intro X hX Y hY u v hu hv huv
  have hl : u • X + v • Y - a = u • (X - a) + v • (Y - a) := by
    conv_lhs => rw [← one_smul ℝ a, ← huv, add_smul]
    simp only [smul_sub]; abel
  have hr : b - (u • X + v • Y) = u • (b - X) + v • (b - Y) := by
    conv_lhs => rw [← one_smul ℝ b, ← huv, add_smul]
    simp only [smul_sub]; abel
  exact ⟨Matrix.le_iff.mpr (hl ▸
      ((Matrix.le_iff.mp hX.1).smul hu).add ((Matrix.le_iff.mp hY.1).smul hv)),
    Matrix.le_iff.mpr (hr ▸
      ((Matrix.le_iff.mp hX.2).smul hu).add ((Matrix.le_iff.mp hY.2).smul hv))⟩

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma mul_inv_one {M : Matrix n n ℂ} (hM : IsUnit M) : M * M⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det M).mp hM)

private lemma inv_mul_one {M : Matrix n n ℂ} (hM : IsUnit M) : M⁻¹ * M = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det M).mp hM)

private lemma posDef_inv_rpow {A : Matrix n n ℂ} (hA : A.PosDef) (r : ℝ) :
    (A ^ r)⁻¹ = A ^ (-r) := by
  rw [Matrix.nonsing_inv_eq_ringInverse, CFC.inverse_rpow A r hA.isStrictlyPositive]

private lemma inv_conjTranspose_inv_mul_inv {M P : Matrix n n ℂ} (hM : IsUnit M)
    (hP : P.PosDef) : ((M⁻¹)ᴴ * P * M⁻¹)⁻¹ = M * P⁻¹ * Mᴴ := by
  apply Matrix.inv_eq_right_inv
  have hMM' : (M⁻¹)ᴴ * Mᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, mul_inv_one hM, Matrix.conjTranspose_one]
  calc ((M⁻¹)ᴴ * P * M⁻¹) * (M * P⁻¹ * Mᴴ)
      = (M⁻¹)ᴴ * P * (M⁻¹ * M) * P⁻¹ * Mᴴ := by simp only [Matrix.mul_assoc]
    _ = (M⁻¹)ᴴ * (P * P⁻¹) * Mᴴ := by
        rw [inv_mul_one hM, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [mul_inv_one hP.isUnit, Matrix.mul_one, hMM']

private lemma lower_le_of_conj_inv_le {M P X : Matrix n n ℂ} (hM : IsUnit M)
    (hP : P.PosDef) (hX : X.PosDef) (h_le : Mᴴ * X⁻¹ * M ≤ P) : M * P⁻¹ * Mᴴ ≤ X := by
  have hconj := conjugate_le_conjugate (M⁻¹)ᴴ h_le
  have hMM' : (M⁻¹)ᴴ * Mᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, mul_inv_one hM, Matrix.conjTranspose_one]
  have hlhs : (M⁻¹)ᴴ * (Mᴴ * X⁻¹ * M) * (M⁻¹)ᴴᴴ = X⁻¹ := by
    rw [Matrix.conjTranspose_conjTranspose]
    calc (M⁻¹)ᴴ * (Mᴴ * X⁻¹ * M) * M⁻¹
        = ((M⁻¹)ᴴ * Mᴴ) * X⁻¹ * (M * M⁻¹) := by simp only [Matrix.mul_assoc]
      _ = X⁻¹ := by rw [hMM', mul_inv_one hM, Matrix.one_mul, Matrix.mul_one]
  rw [hlhs, Matrix.conjTranspose_conjTranspose] at hconj
  have hinv_le := hX.inv.inv_le_inv hconj
  have hXinv : (X⁻¹)⁻¹ = X := Matrix.inv_eq_right_inv (inv_mul_one hX.isUnit)
  rwa [hXinv, inv_conjTranspose_inv_mul_inv hM hP] at hinv_le

omit [DecidableEq n] in
private lemma conjugate_conjTranspose_le (C : Matrix n n ℂ) {X Y : Matrix n n ℂ}
    (hXY : X ≤ Y) : Cᴴ * X * C ≤ Cᴴ * Y * C := by
  classical
  simpa only [Matrix.conjTranspose_conjTranspose] using conjugate_le_conjugate Cᴴ hXY

private lemma nonneg_conjTranspose_mul_posDef_rpow_mul (C : Matrix n n ℂ) {Y : Matrix n n ℂ}
    (hY : Y.PosDef) (r : ℝ) : 0 ≤ Cᴴ * Y ^ r * C := by
  simpa only [Matrix.mul_zero, Matrix.zero_mul] using
    conjugate_conjTranspose_le C (hY.rpow_posDef r).posSemidef.nonneg

private lemma posDef_conjTranspose_mul_self {M : Matrix n n ℂ} (hM : IsUnit M) :
    (Mᴴ * M).PosDef :=
  Matrix.mul_one Mᴴ ▸ posDef_conjTranspose_mul_posDef_mul (Matrix.PosDef.one (n := n) (R := ℂ)) hM

private lemma l2_opNorm_mul_conjTranspose_le (A M : Matrix n n ℂ) :
    ‖A * M * Aᴴ‖ ≤ ‖A‖ ^ 2 * ‖M‖ := by
  let _ : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal (n := n) (𝕜 := ℂ)
  calc ‖A * M * Aᴴ‖ ≤ ‖A * M‖ * ‖Aᴴ‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖A‖ * ‖M‖) * ‖Aᴴ‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ = ‖A‖ ^ 2 * ‖M‖ := by rw [Matrix.l2_opNorm_conjTranspose, sq]; ring

private lemma isUnit_pos_norm [Nonempty n] {M : Matrix n n ℂ} (hM : IsUnit M) : 0 < ‖M‖ := by
  have h1 : ‖(1 : Matrix n n ℂ)‖ = 1 :=
    le_antisymm Matrix.l2_opNorm_one_le (by let _ : n := Classical.arbitrary n; simp)
  refine norm_pos_iff.mpr fun h0 ↦ ?_
  rcases hM with ⟨u, rfl⟩
  exact one_ne_zero (h1.symm.trans (by rw [← u.mul_inv, h0, Matrix.zero_mul, norm_zero]))

private lemma le_minEigenvalue_of_smul_one_le [Nonempty n] {M : Matrix n n ℂ}
    (hM : M.IsHermitian) {c : ℝ} (hc : c • (1 : Matrix n n ℂ) ≤ M) : c ≤ hM.minEigenvalue :=
  (hM.smul_one_le_iff_le_spectrum c).mp hc hM.minEigenvalue
    (hM.spectrum_real_eq_range_eigenvalues ▸ hM.isLeast_range_eigenvalues_minEigenvalue.1)

private lemma sq_l2_opNorm_le_sum_sq_norm [Nonempty n] (M : Matrix n n ℂ) :
    ‖M‖ ^ 2 ≤ ∑ i : n, ∑ j : n, ‖M j i‖ ^ 2 := by
  have hM : (Mᴴ * M).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self M
  have hnorm : ‖M‖ ^ 2 = hM.isHermitian.maxEigenvalue := by
    rw [← hM.l2_opNorm_eq_maxEigenvalue, Matrix.l2_opNorm_conjTranspose_mul_self, sq]
  have hle : hM.isHermitian.maxEigenvalue ≤
      ∑ k : Fin (Fintype.card n), hM.isHermitian.eigenvalues₀ k := by
    rw [hM.isHermitian.maxEigenvalue_def]
    exact Finset.single_le_sum (fun k _ ↦ hM.eigenvalues₀_nonneg k) (Finset.mem_univ _)
  rw [hM.isHermitian.sum_eigenvalues₀_eq_re_trace] at hle
  have htr : RCLike.re (Mᴴ * M).trace = ∑ i : n, ∑ j : n, ‖M j i‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, map_sum, Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_comm, RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  exact hnorm.symm ▸ hle.trans_eq htr

end SharedPrivateHelpers

section EquivalenceAndBounds

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A positive definite matrix `X` satisfies `IsEq1Solution` if and only if `X ^ t` satisfies
`IsEq17Solution` (when `t > 0`). -/
theorem isEq1Solution_rpow_iff_isEq17Solution {s t p : ℝ} (ht : 0 < t)
    (A B Q : Matrix n n ℂ) {X : Matrix n n ℂ} (hX : X.PosDef) :
    IsEq1Solution s t p A B Q X ↔ IsEq17Solution s t p A B Q (X ^ t) := by
  rw [isEq1Solution_iff, isEq17Solution_iff]
  have hpow_s : (X ^ t) ^ (s / t) = X ^ s := by
    rw [CFC.rpow_rpow X t (s / t) hX.isStrictlyPositive,
      show t * (s / t) = s by field_simp [ht.ne']]
  have hpow_p : (X ^ t) ^ (-(p / t)) = X ^ (-p) := by
    rw [CFC.rpow_rpow X t (-(p / t)) hX.isStrictlyPositive,
      show t * (-(p / t)) = -p by field_simp [ht.ne']]
  simp only [hX, hX.rpow_posDef t, true_and, hpow_s, posDef_inv_rpow hX t, hpow_p]

/-- A positive definite matrix `Y` satisfies `IsEq17Solution` if and only if `Y ^ (1 / t)`
satisfies `IsEq1Solution` (when `t > 0`). -/
theorem isEq17Solution_rpow_inv_iff_isEq1Solution {s t p : ℝ} (ht : 0 < t)
    (A B Q : Matrix n n ℂ) {Y : Matrix n n ℂ} (hY : Y.PosDef) :
    IsEq17Solution s t p A B Q Y ↔ IsEq1Solution s t p A B Q (Y ^ (1 / t)) := by
  rw [isEq17Solution_iff, isEq1Solution_iff]
  have hpow_s : (Y ^ (1 / t)) ^ s = Y ^ (s / t) := by
    rw [CFC.rpow_rpow Y (1 / t) s hY.isStrictlyPositive, show (1 / t) * s = s / t by ring]
  have hpow_t : (Y ^ (1 / t)) ^ (-t) = Y⁻¹ := by
    rw [CFC.rpow_rpow Y (1 / t) (-t) hY.isStrictlyPositive,
      show (1 / t) * (-t) = (-1 : ℝ) by field_simp [ht.ne'], ← posDef_inv_rpow hY 1,
      CFC.rpow_one Y hY.posSemidef.nonneg]
  have hpow_p : (Y ^ (1 / t)) ^ (-p) = Y ^ (-(p / t)) := by
    rw [CFC.rpow_rpow Y (1 / t) (-p) hY.isStrictlyPositive,
      show (1 / t) * (-p) = -(p / t) by ring]
  simp only [hY, hY.rpow_posDef (1 / t), true_and, hpow_s, hpow_t, hpow_p]

/-- `IsEq1Solution` admits a solution if and only if `IsEq17Solution` admits a solution
(`t > 0`). -/
theorem exists_isEq1Solution_iff_exists_isEq17Solution {s t p : ℝ} (ht : 0 < t)
    (A B Q : Matrix n n ℂ) :
    (∃ X, IsEq1Solution s t p A B Q X) ↔ ∃ Y, IsEq17Solution s t p A B Q Y :=
  ⟨fun ⟨X, hX⟩ ↦ ⟨X ^ t, (isEq1Solution_rpow_iff_isEq17Solution ht A B Q
      ((isEq1Solution_iff s t p A B Q X).mp hX).1).mp hX⟩,
    fun ⟨Y, hY⟩ ↦ ⟨Y ^ (1 / t), (isEq17Solution_rpow_inv_iff_isEq1Solution ht A B Q
      ((isEq17Solution_iff s t p A B Q Y).mp hY).1).mp hY⟩⟩

/-- Every solution `Y` of `IsEq17Solution` satisfies `thm7A A Q hQ.isHermitian • 1 ≤ Y`. -/
theorem thm7A_smul_one_le_of_isEq17Solution [Nonempty n] {s t p : ℝ}
    {A B Q Y : Matrix n n ℂ} (hA : IsUnit A) (hQ : Q.PosDef)
    (hY : IsEq17Solution s t p A B Q Y) :
    thm7A A Q hQ.isHermitian • (1 : Matrix n n ℂ) ≤ Y := by
  obtain ⟨hY_pos, hY_eq⟩ := (isEq17Solution_iff s t p A B Q Y).mp hY
  have hA_le : Aᴴ * Y⁻¹ * A ≤ Q := by
    have heq : Q - Aᴴ * Y⁻¹ * A = Y ^ (s / t) + Bᴴ * Y ^ (-(p / t)) * B := by rw [← hY_eq]; abel
    exact Matrix.le_iff.mpr (heq ▸ ((hY_pos.rpow_posDef (s / t)).add_posSemidef
      ((hY_pos.rpow_posDef _).posSemidef.conjTranspose_mul_mul_same B)).posSemidef)
  rw [thm7A_def]
  exact (isHermitian_mul_inv_mul_conjTranspose A hQ.isHermitian).minEigenvalue_smul_one_le.trans
    (lower_le_of_conj_inv_le hA hQ hY_pos hA_le)

/-- Any solution `Y` of `IsEq17Solution` belongs to `[eq17LowerM1 ... • 1, eq17UpperN1 ...]`
when `1 ≤ s, t, p` and `s, p ≤ t`. -/
theorem isEq17Solution_mem_Icc_m1_N1 [Nonempty n] {s t p : ℝ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hp : 1 ≤ p) (hts : s ≤ t) (htp : p ≤ t) {A B Q Y : Matrix n n ℂ}
    (hA : IsUnit A) (hB : IsUnit B) (hQ : Q.PosDef)
    (hY : IsEq17Solution s t p A B Q Y) :
    Y ∈ Set.Icc (eq17LowerM1 t p A B Q hQ.isHermitian • (1 : Matrix n n ℂ))
      (eq17UpperN1 s t Q hQ.isHermitian) := by
  obtain ⟨hY_pos, hY_eq⟩ := (isEq17Solution_iff s t p A B Q Y).mp hY
  obtain ⟨hs0, ht0, hp0⟩ : 0 < s ∧ 0 < t ∧ 0 < p := ⟨by linarith, by linarith, by linarith⟩
  have hrpow_cancel : ∀ {r : ℝ}, 0 < r → (Y ^ (r / t)) ^ (t / r) = Y := fun {r} hr ↦ by
    rw [CFC.rpow_rpow Y (r / t) (t / r) hY_pos.isStrictlyPositive,
      show (r / t) * (t / r) = 1 by field_simp [hr.ne', ht0.ne'],
      CFC.rpow_one Y hY_pos.posSemidef.nonneg]
  have hYst_pos : (Y ^ (s / t)).PosDef := hY_pos.rpow_posDef (s / t)
  have hYst_le_Q : Y ^ (s / t) ≤ Q := by
    have heq : Q - Y ^ (s / t) = Aᴴ * Y⁻¹ * A + Bᴴ * Y ^ (-(p / t)) * B := by rw [← hY_eq]; abel
    exact Matrix.le_iff.mpr (heq ▸ ((posDef_conjTranspose_mul_posDef_mul hY_pos.inv hA).add
      (posDef_conjTranspose_mul_posDef_mul (hY_pos.rpow_posDef _) hB)).posSemidef)
  have hY_le_N1 : Y ≤ eq17UpperN1 s t Q hQ.isHermitian := by
    rw [eq17UpperN1_def, ← hrpow_cancel hs0]
    exact (Matrix.PosDef.rpow_le_cond_mul_rpow hYst_pos.minEigenvalue_pos hQ.minEigenvalue_pos
      ((one_le_div hs0).mpr hts) hYst_pos.isHermitian.minEigenvalue_smul_one_le
      hYst_pos.isHermitian.le_maxEigenvalue_smul_one hQ.isHermitian.minEigenvalue_smul_one_le
      hQ.isHermitian.le_maxEigenvalue_smul_one hYst_le_Q).2
  set MB := B * Q⁻¹ * Bᴴ
  set hMB := isHermitian_mul_inv_mul_conjTranspose B hQ.isHermitian
  have hMB_pos : MB.PosDef := posDef_mul_posDef_mul_conjTranspose hQ.inv hB
  have hmB_le_Y : ((hMB.minEigenvalue / hMB.maxEigenvalue) ^ (t / p - 1) *
      hMB.minEigenvalue ^ (t / p)) • (1 : Matrix n n ℂ) ≤ Y := by
    have hB_le_Q : Bᴴ * (Y ^ (p / t))⁻¹ * B ≤ Q := by
      rw [posDef_inv_rpow hY_pos (p / t)]
      have heq : Q - Bᴴ * Y ^ (-(p / t)) * B = Y ^ (s / t) + Aᴴ * Y⁻¹ * A := by rw [← hY_eq]; abel
      exact Matrix.le_iff.mpr (heq ▸
        (hYst_pos.add (posDef_conjTranspose_mul_posDef_mul hY_pos.inv hA)).posSemidef)
    have hYpt_pos : (Y ^ (p / t)).PosDef := hY_pos.rpow_posDef (p / t)
    have hfur := (Matrix.PosDef.rpow_le_cond_mul_rpow hMB_pos.minEigenvalue_pos
      hYpt_pos.minEigenvalue_pos ((one_le_div hp0).mpr htp)
      hMB.minEigenvalue_smul_one_le hMB.le_maxEigenvalue_smul_one
      hYpt_pos.isHermitian.minEigenvalue_smul_one_le
      hYpt_pos.isHermitian.le_maxEigenvalue_smul_one
      (lower_le_of_conj_inv_le hB hQ hYpt_pos hB_le_Q)).1
    rw [hrpow_cancel hp0] at hfur
    have hm_pos : 0 < hMB.minEigenvalue := hMB_pos.minEigenvalue_pos
    have hM_pos : 0 < hMB.maxEigenvalue :=
      lt_of_lt_of_le hm_pos hMB.minEigenvalue_le_maxEigenvalue
    set α : ℝ := (hMB.minEigenvalue / hMB.maxEigenvalue) ^ (t / p - 1)
    have hlow := smul_one_rpow_le_rpow hm_pos (div_nonneg ht0.le hp0.le)
      hMB.minEigenvalue_smul_one_le
    have hscaled : α • (hMB.minEigenvalue ^ (t / p) • (1 : Matrix n n ℂ)) ≤
        α • ((hMB.maxEigenvalue / hMB.minEigenvalue) ^ (t / p - 1) • Y) := by
      rw [Matrix.le_iff, ← smul_sub]
      exact (Matrix.le_iff.mp (hlow.trans hfur)).smul
        (Real.rpow_nonneg (div_nonneg hm_pos.le hM_pos.le) _)
    have hcancel : α * (hMB.maxEigenvalue / hMB.minEigenvalue) ^ (t / p - 1) = 1 := by
      dsimp only [α]
      rw [← Real.mul_rpow (div_nonneg hm_pos.le hM_pos.le) (div_nonneg hM_pos.le hm_pos.le),
        div_mul_div_cancel₀ hM_pos.ne', div_self hm_pos.ne', Real.one_rpow]
    rwa [smul_smul, smul_smul, hcancel, one_smul] at hscaled
  refine ⟨?_, hY_le_N1⟩
  rw [eq17LowerM1_def]
  rcases le_total (isHermitian_mul_inv_mul_conjTranspose A hQ.isHermitian).minEigenvalue
      ((hMB.minEigenvalue / hMB.maxEigenvalue) ^ (t / p - 1) * hMB.minEigenvalue ^ (t / p)) with
      h | h
  · rw [max_eq_right h]; exact hmB_le_Y
  · rw [max_eq_left h]
    simpa only [thm7A_def] using thm7A_smul_one_le_of_isEq17Solution hA hQ hY

end EquivalenceAndBounds

section Theorem7Helpers

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

private lemma thm7_delta_bounds {s t p b : ℝ} (hs0 : 0 ≤ s) (ht0 : 0 < t)
    {A B Q : Matrix n n ℂ} (hA : IsUnit A) (hQ : Q.PosDef) (hb_pos : 0 < b)
    (hiii : s * ‖A‖ ^ 2 < (1 / 2 : ℝ) * t * (thm7Theta b A) ^ 2 *
      (thm7A A Q hQ.isHermitian) ^ (1 - s / t))
    (hiv : p * ‖B‖ ^ 2 < s * (thm7A A Q hQ.isHermitian) ^ ((p + s) / t)) :
    let a := thm7A A Q hQ.isHermitian
    let θ := thm7Theta b A
    0 < a ∧ 0 < θ ∧ 0 ≤ thm7Delta s t p a θ A B ∧ thm7Delta s t p a θ A B < 1 := by
  let a := thm7A A Q hQ.isHermitian
  let θ := thm7Theta b A
  have ha_pos : 0 < a := by
    dsimp only [a]; rw [thm7A_def]
    exact (posDef_mul_posDef_mul_conjTranspose hQ.inv hA).minEigenvalue_pos
  have hθ_pos : 0 < θ := by
    dsimp only [θ]; rw [thm7Theta_def]
    exact mul_pos (inv_pos.mpr hb_pos) (posDef_conjTranspose_mul_self hA).minEigenvalue_pos
  have hθ2 : θ ^ (-2 : ℝ) = (θ ^ 2)⁻¹ := by
    rw [Real.rpow_neg hθ_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hden : 0 < t * θ ^ 2 := mul_pos ht0 (sq_pos_of_pos hθ_pos)
  have hterm1 : (s / t) * ‖A‖ ^ 2 * θ ^ (-2 : ℝ) * a ^ (s / t - 1) < 1 / 2 := by
    have ha1 : a ^ (s / t - 1) = (a ^ (1 - s / t))⁻¹ := by
      rw [show s / t - 1 = -(1 - s / t) by ring, Real.rpow_neg ha_pos.le]
    rw [show (s / t) * ‖A‖ ^ 2 * θ ^ (-2 : ℝ) * a ^ (s / t - 1) =
        (s * ‖A‖ ^ 2) / (t * θ ^ 2 * a ^ (1 - s / t)) by rw [hθ2, ha1]; ring,
      div_lt_iff₀ (mul_pos hden (Real.rpow_pos_of_pos ha_pos _))]
    linarith [hiii]
  have hterm2 : (p / t) * ‖A‖ ^ 2 * ‖B‖ ^ 2 * θ ^ (-2 : ℝ) * a ^ (-(p / t) - 1) < 1 / 2 := by
    have ha2 : a ^ (-(p / t) - 1) = (a ^ (p / t + 1))⁻¹ := by
      rw [show -(p / t) - 1 = -(p / t + 1) by ring, Real.rpow_neg ha_pos.le]
    have h1 := mul_lt_mul_of_pos_right hiv (sq_pos_of_pos (isUnit_pos_norm hA))
    have h2 := mul_lt_mul_of_pos_right hiii (Real.rpow_pos_of_pos ha_pos ((p + s) / t))
    have h3 : a ^ (1 - s / t) * a ^ ((p + s) / t) = a ^ (p / t + 1) := by
      rw [← Real.rpow_add ha_pos, show (1 - s / t) + (p + s) / t = p / t + 1 by ring]
    have hprod : p * ‖A‖ ^ 2 * ‖B‖ ^ 2 < (1 / 2 : ℝ) * t * θ ^ 2 * a ^ (p / t + 1) :=
      lt_trans (by linarith) (h2.trans_eq (by rw [← h3]; ring))
    rw [show (p / t) * ‖A‖ ^ 2 * ‖B‖ ^ 2 * θ ^ (-2 : ℝ) * a ^ (-(p / t) - 1) =
        (p * ‖A‖ ^ 2 * ‖B‖ ^ 2) / (t * θ ^ 2 * a ^ (p / t + 1)) by rw [hθ2, ha2]; ring,
      div_lt_iff₀ (mul_pos hden (Real.rpow_pos_of_pos ha_pos _))]
    linarith
  dsimp only; rw [thm7Delta_def]
  exact ⟨ha_pos, hθ_pos, mul_nonneg (by norm_num) (le_max_of_le_left (by positivity)),
    by linarith [max_lt hterm1 hterm2]⟩

private lemma thm7_denom_bounds {s t p b : ℝ} (hs0 : 0 ≤ s) (ht0 : 0 < t) (hp0 : 0 ≤ p)
    {A B Q : Matrix n n ℂ} (hA : IsUnit A) (hQ : Q.PosDef) (hb_pos : 0 < b)
    (hii : b⁻¹ • (Aᴴ * A) + b ^ (s / t) • (1 : Matrix n n ℂ) +
      (thm7A A Q hQ.isHermitian) ^ (-(p / t)) • (Bᴴ * B) ≤ Q) :
    let a := thm7A A Q hQ.isHermitian
    let θ := thm7Theta b A
    ∀ X ∈ Set.Icc (a • (1 : Matrix n n ℂ)) (b • (1 : Matrix n n ℂ)),
      ∀ Y ∈ Set.Icc (a • (1 : Matrix n n ℂ)) (b • (1 : Matrix n n ℂ)),
        let D := Q - X ^ (s / t) - Bᴴ * Y ^ (-(p / t)) * B
        b⁻¹ • (Aᴴ * A) ≤ D ∧ θ • (1 : Matrix n n ℂ) ≤ D ∧ D.PosDef ∧ D ≤ Q ∧
          thm7Step s t p A B Q X Y ∈
            Set.Icc (a • (1 : Matrix n n ℂ)) (b • (1 : Matrix n n ℂ)) := by
  intro a θ X hX Y hY D
  have ha_pos : 0 < a := by
    dsimp only [a]; rw [thm7A_def]
    exact (posDef_mul_posDef_mul_conjTranspose hQ.inv hA).minEigenvalue_pos
  have hθ_pos : 0 < θ := by
    dsimp only [θ]; rw [thm7Theta_def]
    exact mul_pos (inv_pos.mpr hb_pos) (posDef_conjTranspose_mul_self hA).minEigenvalue_pos
  have hX_pos : X.PosDef := Matrix.posDef_of_smul_one_le ha_pos hX.1
  have hY_pos : Y.PosDef := Matrix.posDef_of_smul_one_le ha_pos hY.1
  have hXst_le := rpow_le_smul_one_rpow hb_pos.le (div_nonneg hs0 ht0.le) hX_pos.posSemidef hX.2
  have hYpt_le : Bᴴ * Y ^ (-(p / t)) * B ≤ a ^ (-(p / t)) • (Bᴴ * B) := by
    simpa only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one] using conjugate_conjTranspose_le
      B (rpow_neg_le_smul_one_rpow_neg ha_pos (div_nonneg hp0 ht0.le) hY.1)
  have hAA_le_D : b⁻¹ • (Aᴴ * A) ≤ D := by
    have h1 : b⁻¹ • (Aᴴ * A) ≤
        Q - b ^ (s / t) • (1 : Matrix n n ℂ) - a ^ (-(p / t)) • (Bᴴ * B) := by
      rw [Matrix.le_iff] at hii ⊢
      rwa [show (Q - b ^ (s / t) • (1 : Matrix n n ℂ) - a ^ (-(p / t)) • (Bᴴ * B)) -
        b⁻¹ • (Aᴴ * A) = Q - (b⁻¹ • (Aᴴ * A) + b ^ (s / t) • (1 : Matrix n n ℂ) +
        a ^ (-(p / t)) • (Bᴴ * B)) by abel]
    exact h1.trans (sub_le_sub (sub_le_sub_left hXst_le Q) hYpt_le)
  have hθ_le_D : θ • (1 : Matrix n n ℂ) ≤ D := by
    have hθ_AA : θ • (1 : Matrix n n ℂ) ≤ b⁻¹ • (Aᴴ * A) := by
      dsimp only [θ]; rw [thm7Theta_def, ← smul_smul, Matrix.le_iff, ← smul_sub]
      exact (Matrix.le_iff.mp
        (isHermitian_conjTranspose_mul_self A).minEigenvalue_smul_one_le).smul
          (inv_nonneg.mpr hb_pos.le)
    exact hθ_AA.trans hAA_le_D
  have hD_pos : D.PosDef := Matrix.posDef_of_smul_one_le hθ_pos hθ_le_D
  have hD_le_Q : D ≤ Q :=
    (sub_le_self _ (nonneg_conjTranspose_mul_posDef_rpow_mul B hY_pos (-(p / t)))).trans
      (sub_le_self _ (hX_pos.rpow_posDef (s / t)).posSemidef.nonneg)
  refine ⟨hAA_le_D, hθ_le_D, hD_pos, hD_le_Q, ?_⟩
  rw [Set.mem_Icc, thm7Step_def]
  refine ⟨?_, ?_⟩
  · dsimp only [a]; rw [thm7A_def]
    exact (isHermitian_mul_inv_mul_conjTranspose A hQ.isHermitian).minEigenvalue_smul_one_le.trans
      (conjugate_le_conjugate A (hD_pos.inv_le_inv hD_le_Q))
  · have hbAA_pos : (b⁻¹ • (Aᴴ * A)).PosDef :=
      (posDef_conjTranspose_mul_self hA).smul (inv_pos.mpr hb_pos)
    have hAs : IsUnit Aᴴ := by rw [← Matrix.star_eq_conjTranspose]; exact hA.star
    have hAA_inv : (b⁻¹ • (Aᴴ * A))⁻¹ = b • (A⁻¹ * (Aᴴ)⁻¹) := by
      apply Matrix.inv_eq_right_inv
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hb_pos.ne', one_smul]
      calc (Aᴴ * A) * (A⁻¹ * (Aᴴ)⁻¹) = Aᴴ * (A * A⁻¹) * (Aᴴ)⁻¹ := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [mul_inv_one hA, Matrix.mul_one, mul_inv_one hAs]
    have hrhs : A * (b • (A⁻¹ * (Aᴴ)⁻¹)) * Aᴴ = b • (1 : Matrix n n ℂ) := by
      rw [Matrix.mul_smul, Matrix.smul_mul]; congr 1
      calc A * (A⁻¹ * (Aᴴ)⁻¹) * Aᴴ = (A * A⁻¹) * ((Aᴴ)⁻¹ * Aᴴ) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [mul_inv_one hA, inv_mul_one hAs, Matrix.one_mul]
    exact hrhs ▸ (hAA_inv ▸ conjugate_le_conjugate A (hbAA_pos.inv_le_inv hAA_le_D))

omit [Nonempty n] in
private lemma thm7Step_eq_self_iff {s t p : ℝ} {A B Q Y : Matrix n n ℂ}
    (hA : IsUnit A) (hY : Y.PosDef)
    (hD : IsUnit (Q - Y ^ (s / t) - Bᴴ * Y ^ (-(p / t)) * B)) :
    thm7Step s t p A B Q Y Y = Y ↔ IsEq17Solution s t p A B Q Y := by
  set D := Q - Y ^ (s / t) - Bᴴ * Y ^ (-(p / t)) * B
  have hAs : IsUnit Aᴴ := by rw [← Matrix.star_eq_conjTranspose]; exact hA.star
  have hDinv_eq : (A⁻¹ * Y * (Aᴴ)⁻¹)⁻¹ = Aᴴ * Y⁻¹ * A := by
    apply Matrix.inv_eq_right_inv
    calc (A⁻¹ * Y * (Aᴴ)⁻¹) * (Aᴴ * Y⁻¹ * A)
        = A⁻¹ * Y * ((Aᴴ)⁻¹ * Aᴴ) * Y⁻¹ * A := by simp only [Matrix.mul_assoc]
      _ = A⁻¹ * (Y * Y⁻¹) * A := by
          rw [inv_mul_one hAs, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [mul_inv_one hY.isUnit, Matrix.mul_one, inv_mul_one hA]
  rw [thm7Step_def, isEq17Solution_iff]
  constructor
  · intro hfp
    have hDinv : D⁻¹ = A⁻¹ * Y * (Aᴴ)⁻¹ := by
      calc D⁻¹ = (A⁻¹ * A) * D⁻¹ * (Aᴴ * (Aᴴ)⁻¹) := by
            rw [inv_mul_one hA, mul_inv_one hAs, Matrix.one_mul, Matrix.mul_one]
        _ = A⁻¹ * (A * D⁻¹ * Aᴴ) * (Aᴴ)⁻¹ := by simp only [Matrix.mul_assoc]
        _ = A⁻¹ * Y * (Aᴴ)⁻¹ := by rw [hfp]
    have hDeq : D = Aᴴ * Y⁻¹ * A := by
      rw [← Matrix.inv_eq_right_inv (inv_mul_one hD), hDinv, hDinv_eq]
    exact ⟨hY, by rw [← hDeq]; dsimp only [D]; abel⟩
  · rintro ⟨_, hsol⟩
    have hDinv : D⁻¹ = A⁻¹ * Y * (Aᴴ)⁻¹ := by
      apply Matrix.inv_eq_right_inv
      rw [show D = Aᴴ * Y⁻¹ * A by dsimp only [D]; rw [← hsol]; abel]
      calc (Aᴴ * Y⁻¹ * A) * (A⁻¹ * Y * (Aᴴ)⁻¹)
          = Aᴴ * Y⁻¹ * (A * A⁻¹) * Y * (Aᴴ)⁻¹ := by simp only [Matrix.mul_assoc]
        _ = Aᴴ * (Y⁻¹ * Y) * (Aᴴ)⁻¹ := by
            rw [mul_inv_one hA, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [inv_mul_one hY.isUnit, Matrix.mul_one, mul_inv_one hAs]
    rw [hDinv]
    calc A * (A⁻¹ * Y * (Aᴴ)⁻¹) * Aᴴ
        = (A * A⁻¹) * Y * ((Aᴴ)⁻¹ * Aᴴ) := by simp only [Matrix.mul_assoc]
      _ = Y := by rw [mul_inv_one hA, inv_mul_one hAs, Matrix.one_mul, Matrix.mul_one]

end Theorem7Helpers

section Theorem7Main

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

/-- Coupled fixed-point existence, uniqueness, Schauder sub-interval enclosure, Picard
convergence, and exact `max` geometric error estimate for `IsEq17Solution` and
`IsEq1Solution`. -/
theorem thm7 {s t p : ℝ} (hs : 1 ≤ s) (ht : 1 ≤ t) (hp : 1 ≤ p) (hst : s ≤ t) (hpt : p ≤ t)
    {A B Q : Matrix n n ℂ} (hA : IsUnit A) (hQ : Q.PosDef) {b : ℝ} (hb_pos : 0 < b)
    (hi : thm7A A Q hQ.isHermitian < b)
    (hii : b⁻¹ • (Aᴴ * A) + b ^ (s / t) • (1 : Matrix n n ℂ) +
      (thm7A A Q hQ.isHermitian) ^ (-(p / t)) • (Bᴴ * B) ≤ Q)
    (hiii : s * ‖A‖ ^ 2 < (1 / 2 : ℝ) * t * (thm7Theta b A) ^ 2 *
      (thm7A A Q hQ.isHermitian) ^ (1 - s / t))
    (hiv : p * ‖B‖ ^ 2 < s * (thm7A A Q hQ.isHermitian) ^ ((p + s) / t)) :
    let a := thm7A A Q hQ.isHermitian
    let θ := thm7Theta b A
    let δ := thm7Delta s t p a θ A B
    0 ≤ δ ∧ δ < 1 ∧
      ∃ Xbar : Matrix n n ℂ,
        Xbar ∈ Set.Icc (a • (1 : Matrix n n ℂ)) (b • (1 : Matrix n n ℂ)) ∧
        IsEq17Solution s t p A B Q Xbar ∧
        (∀ Y' : Matrix n n ℂ,
          Y' ∈ Set.Icc (a • (1 : Matrix n n ℂ)) (b • (1 : Matrix n n ℂ)) →
          IsEq17Solution s t p A B Q Y' → Y' = Xbar) ∧
        Xbar ^ (1 / t) ∈
          Set.Icc (a ^ (1 / t) • (1 : Matrix n n ℂ)) (b ^ (1 / t) • (1 : Matrix n n ℂ)) ∧
        IsEq1Solution s t p A B Q (Xbar ^ (1 / t)) ∧
        (∀ Z' : Matrix n n ℂ,
          Z' ∈ Set.Icc (a ^ (1 / t) • (1 : Matrix n n ℂ)) (b ^ (1 / t) • (1 : Matrix n n ℂ)) →
          IsEq1Solution s t p A B Q Z' → Z' = Xbar ^ (1 / t)) ∧
        Xbar ∈ Set.Icc (thm7Step s t p A B Q (a • (1 : Matrix n n ℂ)) (b • (1 : Matrix n n ℂ)))
          (thm7Step s t p A B Q (b • (1 : Matrix n n ℂ)) (a • (1 : Matrix n n ℂ))) ∧
        Filter.Tendsto (thm7IterX s t p a b A B Q) Filter.atTop (nhds Xbar) ∧
        Filter.Tendsto (thm7IterY s t p a b A B Q) Filter.atTop (nhds Xbar) ∧
        (∀ k : ℕ,
          max ‖thm7IterX s t p a b A B Q k - Xbar‖ ‖thm7IterY s t p a b A B Q k - Xbar‖ ≤
            δ ^ k / (1 - δ) *
              max ‖thm7IterX s t p a b A B Q 1 - thm7IterX s t p a b A B Q 0‖
                ‖thm7IterY s t p a b A B Q 1 - thm7IterY s t p a b A B Q 0‖) := by
  intro a θ δ
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hst_pos : 0 < s / t := div_pos hs0 ht0
  have hpt_pos : 0 < p / t := div_pos hp0 ht0
  have hst_le : s / t ≤ 1 := div_le_one_of_le₀ hst ht0.le
  have hpt_le : p / t ≤ 1 := div_le_one_of_le₀ hpt ht0.le
  obtain ⟨ha_pos, hθ_pos, hδ0, hδ1⟩ := thm7_delta_bounds hs0.le ht0 hA hQ hb_pos hiii hiv
  let S : Set (Matrix n n ℂ) := Set.Icc (a • (1 : Matrix n n ℂ)) (b • (1 : Matrix n n ℂ))
  have hS_posDef : ∀ X ∈ S, X.PosDef := fun X hX ↦ Matrix.posDef_of_smul_one_le ha_pos hX.1
  have hS_psd : ∀ X ∈ S, X.PosSemidef := fun X hX ↦ (hS_posDef X hX).posSemidef
  have hD := thm7_denom_bounds hs0.le ht0 hp0.le hA hQ hb_pos hii
  let F : S × S → S := fun z ↦
    ⟨thm7Step s t p A B Q z.1.1 z.2.1, (hD z.1.1 z.1.2 z.2.1 z.2.2).2.2.2.2⟩
  have hF_mono : CoupledMixedMonotone.IsMixedMonotone F := by
    rw [CoupledMixedMonotone.isMixedMonotone_iff]
    refine ⟨fun y x₁ x₂ hx ↦ ?_, fun x y₁ y₂ hy ↦ ?_⟩
    · change thm7Step s t p A B Q x₁.1 y.1 ≤ thm7Step s t p A B Q x₂.1 y.1
      have hpow := (hS_psd x₁.1 x₁.2).rpow_le_rpow_of_mem_Icc_zero_one ⟨hst_pos.le, hst_le⟩ hx
      rw [thm7Step_def, thm7Step_def]
      exact conjugate_le_conjugate A
        ((hD x₂.1 x₂.2 y.1 y.2).2.2.1.inv_le_inv (sub_le_sub_right (sub_le_sub_left hpow Q) _))
    · change thm7Step s t p A B Q x.1 y₂.1 ≤ thm7Step s t p A B Q x.1 y₁.1
      have hpow := (hS_posDef y₁.1 y₁.2).rpow_le_rpow_of_mem_Icc_neg_one_zero
        ⟨neg_le_neg_iff.mpr hpt_le, neg_nonpos.mpr hpt_pos.le⟩ hy
      rw [thm7Step_def, thm7Step_def]
      exact conjugate_le_conjugate A ((hD x.1 x.2 y₁.1 y₁.2).2.2.1.inv_le_inv
        (sub_le_sub_left (conjugate_conjTranspose_le B hpow) _))
  have hF_cont_on : ContinuousOn
      (fun z : Matrix n n ℂ × Matrix n n ℂ ↦ thm7Step s t p A B Q z.1 z.2) (S ×ˢ S) := by
    have h1 : ContinuousOn (fun z : Matrix n n ℂ × Matrix n n ℂ ↦ z.1 ^ (s / t)) (S ×ˢ S) :=
      (continuousOn_rpow_nonneg hS_psd hst_pos.le).comp
        (continuous_fst.continuousOn (s := S ×ˢ S)) fun _ hz ↦ hz.1
    have h2 : ContinuousOn
        (fun z : Matrix n n ℂ × Matrix n n ℂ ↦ Bᴴ * z.2 ^ (-(p / t)) * B) (S ×ˢ S) :=
      (continuousOn_const.mul ((continuousOn_rpow_neg_posDef hS_posDef hpt_pos.le).comp
        (continuous_snd.continuousOn (s := S ×ˢ S)) fun _ hz ↦ hz.2)).mul continuousOn_const
    have hinv_on : ContinuousOn (fun M : Matrix n n ℂ ↦ M⁻¹) {M | IsUnit M} := fun M hM ↦
      (ContinuousAt.matrix_inv continuousAt_id
        ((Matrix.isUnit_iff_isUnit_det M).mp hM).ne_zero).continuousWithinAt
    have hDinv_cont : ContinuousOn (fun z : Matrix n n ℂ × Matrix n n ℂ ↦
        (Q - z.1 ^ (s / t) - Bᴴ * z.2 ^ (-(p / t)) * B)⁻¹) (S ×ˢ S) :=
      hinv_on.comp ((continuousOn_const.sub h1).sub h2) fun z hz ↦
        (hD z.1 hz.1 z.2 hz.2).2.2.1.isUnit
    exact ((continuousOn_const.mul hDinv_cont).mul continuousOn_const).congr
      fun z _ ↦ thm7Step_def s t p A B Q z.1 z.2
  have hF_cont : Continuous F := by
    refine Continuous.subtype_mk ?_ _
    rw [← continuousOn_univ]
    exact hF_cont_on.comp (continuous_subtype_val.prodMap continuous_subtype_val).continuousOn
      fun z _ ↦ ⟨z.1.2, z.2.2⟩
  have hF_bh : CoupledMixedMonotone.IsBhaskarContraction δ F := by
    rw [CoupledMixedMonotone.isBhaskarContraction_iff]
    intro x y u v _ _
    simp only [Subtype.dist_eq, dist_eq_norm]
    let D₁ := Q - x.1 ^ (s / t) - Bᴴ * y.1 ^ (-(p / t)) * B
    let D₂ := Q - u.1 ^ (s / t) - Bᴴ * v.1 ^ (-(p / t)) * B
    have hD₁ := hD x.1 x.2 y.1 y.2
    have hD₂ := hD u.1 u.2 v.1 v.2
    have hDinv_le : ∀ {D : Matrix n n ℂ} (hD_pos : D.PosDef),
        θ • (1 : Matrix n n ℂ) ≤ D → ‖D⁻¹‖ ≤ θ⁻¹ := fun hD_pos hθD ↦ by
      rw [hD_pos.l2_opNorm_inv_eq_inv_minEigenvalue]
      exact inv_anti₀ hθ_pos (le_minEigenvalue_of_smul_one_le hD_pos.isHermitian hθD)
    have hdiff_F : (F (x, y)).1 - (F (u, v)).1 = A * (D₁⁻¹ - D₂⁻¹) * Aᴴ := by
      change thm7Step s t p A B Q x.1 y.1 - thm7Step s t p A B Q u.1 v.1 = _
      rw [thm7Step_def, thm7Step_def, Matrix.mul_sub, Matrix.sub_mul]
    have hdiff_D : D₂ - D₁ = (x.1 ^ (s / t) - u.1 ^ (s / t)) +
        Bᴴ * (y.1 ^ (-(p / t)) - v.1 ^ (-(p / t))) * B := by
      dsimp only [D₁, D₂]; rw [Matrix.mul_sub, Matrix.sub_mul]; abel
    have hD_norm : ‖D₂ - D₁‖ ≤ (s / t) * a ^ (s / t - 1) * ‖x.1 - u.1‖ +
        ‖B‖ ^ 2 * ((p / t) * a ^ (-(p / t) - 1) * ‖y.1 - v.1‖) := by
      have hst_lip := Matrix.PosDef.rpow_sub_rpow_norm_le hst_pos hst_le ha_pos x.2.1 u.2.1
      have hpt_lip :=
        Matrix.PosDef.rpow_neg_sub_rpow_neg_norm_le hpt_pos hpt_le ha_pos y.2.1 v.2.1
      rw [show -(p / t + 1) = -(p / t) - 1 by ring] at hpt_lip
      calc ‖D₂ - D₁‖
          ≤ ‖x.1 ^ (s / t) - u.1 ^ (s / t)‖ +
              ‖Bᴴ * (y.1 ^ (-(p / t)) - v.1 ^ (-(p / t))) * B‖ := hdiff_D ▸ norm_add_le _ _
        _ ≤ (s / t) * a ^ (s / t - 1) * ‖x.1 - u.1‖ +
              ‖B‖ ^ 2 * ‖y.1 ^ (-(p / t)) - v.1 ^ (-(p / t))‖ :=
            add_le_add hst_lip (l2_opNorm_conjTranspose_mul_mul_le B _)
        _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hpt_lip (sq_nonneg _))
    have hinv_diff : ‖D₁⁻¹ - D₂⁻¹‖ ≤ θ ^ (-2 : ℝ) * ‖D₂ - D₁‖ := by
      have hθ2 : θ⁻¹ * θ⁻¹ = θ ^ (-2 : ℝ) := by
        rw [Real.rpow_neg hθ_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          sq, mul_inv]
      calc ‖D₁⁻¹ - D₂⁻¹‖ ≤ ‖D₁⁻¹‖ * ‖D₂ - D₁‖ * ‖D₂⁻¹‖ :=
            Matrix.l2_opNorm_inv_sub_inv_le hD₂.2.2.1.isUnit hD₁.2.2.1.isUnit
        _ ≤ θ⁻¹ * ‖D₂ - D₁‖ * θ⁻¹ := mul_le_mul
            (mul_le_mul_of_nonneg_right (hDinv_le hD₁.2.2.1 hD₁.2.1) (norm_nonneg _))
            (hDinv_le hD₂.2.2.1 hD₂.2.1) (norm_nonneg _)
            (mul_nonneg (inv_nonneg.mpr hθ_pos.le) (norm_nonneg _))
        _ = θ ^ (-2 : ℝ) * ‖D₂ - D₁‖ := by rw [← hθ2]; ring
    have hδ_half : δ / 2 = max ((s / t) * ‖A‖ ^ 2 * θ ^ (-2 : ℝ) * a ^ (s / t - 1))
        ((p / t) * ‖A‖ ^ 2 * ‖B‖ ^ 2 * θ ^ (-2 : ℝ) * a ^ (-(p / t) - 1)) := by
      dsimp only [δ]; rw [thm7Delta_def]; ring
    calc ‖(F (x, y)).1 - (F (u, v)).1‖
        ≤ ‖A‖ ^ 2 * ‖D₁⁻¹ - D₂⁻¹‖ := hdiff_F ▸ l2_opNorm_mul_conjTranspose_le A _
      _ ≤ (‖A‖ ^ 2 * θ ^ (-2 : ℝ)) * ‖D₂ - D₁‖ := by
          linarith [mul_le_mul_of_nonneg_left hinv_diff (sq_nonneg ‖A‖)]
      _ ≤ (‖A‖ ^ 2 * θ ^ (-2 : ℝ)) * ((s / t) * a ^ (s / t - 1) * ‖x.1 - u.1‖ +
            ‖B‖ ^ 2 * ((p / t) * a ^ (-(p / t) - 1) * ‖y.1 - v.1‖)) :=
          mul_le_mul_of_nonneg_left hD_norm
            (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hθ_pos.le _))
      _ = ((s / t) * ‖A‖ ^ 2 * θ ^ (-2 : ℝ) * a ^ (s / t - 1)) * ‖x.1 - u.1‖ +
            ((p / t) * ‖A‖ ^ 2 * ‖B‖ ^ 2 * θ ^ (-2 : ℝ) * a ^ (-(p / t) - 1)) * ‖y.1 - v.1‖ := by
          ring
      _ ≤ (δ / 2) * ‖x.1 - u.1‖ + (δ / 2) * ‖y.1 - v.1‖ := add_le_add
          (mul_le_mul_of_nonneg_right (hδ_half ▸ le_max_left _ _) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (hδ_half ▸ le_max_right _ _) (norm_nonneg _))
      _ = δ / 2 * (‖x.1 - u.1‖ + ‖y.1 - v.1‖) := by ring
  have hab_mat : a • (1 : Matrix n n ℂ) ≤ b • (1 : Matrix n n ℂ) :=
    smul_one_le_smul_one_of_le hi.le
  have ha_mem : a • (1 : Matrix n n ℂ) ∈ S := ⟨le_rfl, hab_mat⟩
  have hb_mem : b • (1 : Matrix n n ℂ) ∈ S := ⟨hab_mat, le_rfl⟩
  let z₀ : S × S := (⟨a • (1 : Matrix n n ℂ), ha_mem⟩, ⟨b • (1 : Matrix n n ℂ), hb_mem⟩)
  have hz₀_le : CoupledMixedMonotone.IsCoupledLe z₀ (CoupledMixedMonotone.coupledMap F z₀) := by
    rw [CoupledMixedMonotone.isCoupledLe_iff, CoupledMixedMonotone.coupledMap_fst,
      CoupledMixedMonotone.coupledMap_snd]
    exact ⟨(F z₀).2.1, (F z₀.swap).2.2⟩
  have hbound : CoupledMixedMonotone.HasPairOrderBound S := by
    rw [CoupledMixedMonotone.hasPairOrderBound_iff]
    exact fun x y ↦ ⟨⟨b • (1 : Matrix n n ℂ), hb_mem⟩, Or.inl ⟨x.2.2, y.2.2⟩⟩
  have : CompleteSpace (Matrix n n ℂ) := FiniteDimensional.completeSpace ℂ (Matrix n n ℂ)
  have : CompleteSpace S := (isClosed_Icc : IsClosed S).completeSpace_coe
  obtain ⟨xbar, hxbar_fp, _, hxbar_lim⟩ :=
    CoupledMixedMonotone.existsUnique_diagonal_fixedPoint_of_continuous_pairBound hbound hF_cont
      hF_mono hδ0 hδ1 hF_bh.isSymmetricCoupledContraction
      (CoupledMixedMonotone.isCoupledSeeded_iff.mpr (Or.inl hz₀_le)).isCoordComparableSeeded
  let Xbar := xbar.1
  have hXbar_sol : IsEq17Solution s t p A B Q Xbar :=
    (thm7Step_eq_self_iff hA (hS_posDef Xbar xbar.2)
      (hD Xbar xbar.2 Xbar xbar.2).2.2.1.isUnit).mp (congrArg Subtype.val hxbar_fp)
  have hXbar_uniq : ∀ Y' ∈ S, IsEq17Solution s t p A B Q Y' → Y' = Xbar := by
    intro Y' hY'_mem hY'_sol
    have hY'_fp : F (⟨Y', hY'_mem⟩, ⟨Y', hY'_mem⟩) = ⟨Y', hY'_mem⟩ :=
      Subtype.ext ((thm7Step_eq_self_iff hA (hS_posDef Y' hY'_mem)
        (hD Y' hY'_mem Y' hY'_mem).2.2.1.isUnit).mpr hY'_sol)
    exact congrArg (fun p : S × S ↦ p.1.1)
      (CoupledMixedMonotone.coupledFixedPoint_eq_of_pairBound hbound hF_mono hδ0 hδ1
        hF_bh.isSymmetricCoupledContraction ⟨hY'_fp, hY'_fp⟩ ⟨hxbar_fp, hxbar_fp⟩)
  have hXbar_pos : Xbar.PosDef := hS_posDef Xbar xbar.2
  have hXbar_rpow_mem : Xbar ^ (1 / t) ∈
      Set.Icc (a ^ (1 / t) • (1 : Matrix n n ℂ)) (b ^ (1 / t) • (1 : Matrix n n ℂ)) :=
    ⟨smul_one_rpow_le_rpow ha_pos (by positivity) xbar.2.1,
      rpow_le_smul_one_rpow hb_pos.le (by positivity) hXbar_pos.posSemidef xbar.2.2⟩
  have hXbar_rpow_sol : IsEq1Solution s t p A B Q (Xbar ^ (1 / t)) :=
    (isEq17Solution_rpow_inv_iff_isEq1Solution ht0 A B Q hXbar_pos).mp hXbar_sol
  have hXbar_rpow_uniq : ∀ Z' : Matrix n n ℂ,
      Z' ∈ Set.Icc (a ^ (1 / t) • (1 : Matrix n n ℂ)) (b ^ (1 / t) • (1 : Matrix n n ℂ)) →
      IsEq1Solution s t p A B Q Z' → Z' = Xbar ^ (1 / t) := by
    intro Z' hZ'_mem hZ'_sol
    have hZ'_pos : Z'.PosDef :=
      Matrix.posDef_of_smul_one_le (Real.rpow_pos_of_pos ha_pos _) hZ'_mem.1
    have hZt_mem : Z' ^ t ∈ S := by
      refine ⟨?_, ?_⟩
      · have h1 := smul_one_rpow_le_rpow (Real.rpow_pos_of_pos ha_pos _) ht0.le hZ'_mem.1
        rwa [← Real.rpow_mul ha_pos.le, one_div_mul_cancel ht0.ne', Real.rpow_one] at h1
      · have h1 := rpow_le_smul_one_rpow (Real.rpow_nonneg hb_pos.le _) ht0.le
          hZ'_pos.posSemidef hZ'_mem.2
        rwa [← Real.rpow_mul hb_pos.le, one_div_mul_cancel ht0.ne', Real.rpow_one] at h1
    rw [← hXbar_uniq (Z' ^ t) hZt_mem
        ((isEq1Solution_rpow_iff_isEq17Solution ht0 A B Q hZ'_pos).mp hZ'_sol),
      CFC.rpow_rpow Z' t (1 / t) hZ'_pos.isStrictlyPositive, mul_one_div_cancel ht0.ne',
      CFC.rpow_one Z' hZ'_pos.posSemidef.nonneg]
  have hXbar_subIcc : Xbar ∈
      Set.Icc (thm7Step s t p A B Q (a • (1 : Matrix n n ℂ)) (b • (1 : Matrix n n ℂ)))
        (thm7Step s t p A B Q (b • (1 : Matrix n n ℂ)) (a • (1 : Matrix n n ℂ))) := by
    let L := thm7Step s t p A B Q (a • (1 : Matrix n n ℂ)) (b • (1 : Matrix n n ℂ))
    let U := thm7Step s t p A B Q (b • (1 : Matrix n n ℂ)) (a • (1 : Matrix n n ℂ))
    have hLU : L ≤ U := hF_mono.apply_le_apply (x := ⟨b • 1, hb_mem⟩) (y := ⟨a • 1, ha_mem⟩)
      (u := ⟨a • 1, ha_mem⟩) (v := ⟨b • 1, hb_mem⟩) hab_mat hab_mat
    let C : Set (Matrix n n ℂ) := Set.Icc L U
    have hCS : C ⊆ S := Set.Icc_subset_Icc (F z₀).2.1 (F z₀.swap).2.2
    have hG_maps : ∀ X ∈ C, thm7Step s t p A B Q X X ∈ C := fun X hX ↦
      ⟨hF_mono.apply_le_apply (u := ⟨a • 1, ha_mem⟩) (v := ⟨b • 1, hb_mem⟩)
        (x := ⟨X, hCS hX⟩) (y := ⟨X, hCS hX⟩) (hCS hX).1 (hCS hX).2,
       hF_mono.apply_le_apply (u := ⟨X, hCS hX⟩) (v := ⟨X, hCS hX⟩)
        (x := ⟨b • 1, hb_mem⟩) (y := ⟨a • 1, ha_mem⟩) (hCS hX).2 (hCS hX).1⟩
    let _ : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal (n := n) (𝕜 := ℂ)
    let G : C(C, C) := ⟨fun X ↦ ⟨thm7Step s t p A B Q X.1 X.1, hG_maps X.1 X.2⟩,
      Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.mp (hF_cont_on.comp
        (continuous_id.prodMk continuous_id).continuousOn fun X hX ↦ ⟨hCS hX, hCS hX⟩)) _⟩
    obtain ⟨Ybar, hYbar_fp⟩ := TauCeti.schauderFixedPoint_compactConvex (E := Matrix n n ℂ)
      isCompact_Icc (convex_Icc_matrix L U) ⟨L, le_rfl, hLU⟩ G
    have hYbar_S : Ybar.1 ∈ S := hCS Ybar.2
    exact (hXbar_uniq Ybar.1 hYbar_S ((thm7Step_eq_self_iff hA (hS_posDef Ybar.1 hYbar_S)
      (hD Ybar.1 hYbar_S Ybar.1 hYbar_S).2.2.1.isUnit).mp
        (congrArg Subtype.val hYbar_fp))) ▸ Ybar.2
  have hiter_eq (k : ℕ) :
      (CoupledMixedMonotone.coupledIter F z₀ k).1.1 = thm7IterX s t p a b A B Q k ∧
      (CoupledMixedMonotone.coupledIter F z₀ k).2.1 = thm7IterY s t p a b A B Q k := by
    induction k with
    | zero =>
      rw [CoupledMixedMonotone.coupledIter_zero, thm7IterX_zero, thm7IterY_zero]
      exact ⟨rfl, rfl⟩
    | succ k ih =>
      rw [CoupledMixedMonotone.coupledIter_succ, CoupledMixedMonotone.coupledMap_apply,
        thm7IterX_succ, thm7IterY_succ, ← ih.1, ← ih.2]
      exact ⟨rfl, rfl⟩
  have hconvX : Filter.Tendsto (thm7IterX s t p a b A B Q) Filter.atTop (nhds Xbar) :=
    ((continuous_subtype_val.comp continuous_fst).continuousAt.tendsto.comp hxbar_lim).congr
      fun k ↦ (hiter_eq k).1
  have hconvY : Filter.Tendsto (thm7IterY s t p a b A B Q) Filter.atTop (nhds Xbar) :=
    ((continuous_subtype_val.comp continuous_snd).continuousAt.tendsto.comp hxbar_lim).congr
      fun k ↦ (hiter_eq k).2
  let xseq : ℕ → S := fun k ↦ (CoupledMixedMonotone.coupledIter F z₀ k).1
  let yseq : ℕ → S := fun k ↦ (CoupledMixedMonotone.coupledIter F z₀ k).2
  have hmono_anti := hF_mono.coupledIter_mono_anti_of_le hz₀_le
  have hx_succ (m : ℕ) : xseq (m + 1) = F (xseq m, yseq m) := by
    dsimp only [xseq, yseq]; rw [CoupledMixedMonotone.coupledIter_succ]; rfl
  have hy_succ (m : ℕ) : yseq (m + 1) = F (yseq m, xseq m) := by
    dsimp only [xseq, yseq]; rw [CoupledMixedMonotone.coupledIter_succ]; rfl
  have hmax_half (r₁ r₂ : ℝ) : δ / 2 * (r₁ + r₂) ≤ δ * max r₁ r₂ := by
    have h := add_le_add (le_max_left r₁ r₂) (le_max_right r₁ r₂); nlinarith
  have hstep_max : ∀ k : ℕ,
      max (dist (xseq (k + 1)) (xseq k)) (dist (yseq (k + 1)) (yseq k)) ≤
        δ ^ k * max (dist (xseq 1) (xseq 0)) (dist (yseq 1) (yseq 0)) := by
    intro k
    induction k with
    | zero => simp only [pow_zero, one_mul, le_rfl]
    | succ k ih =>
      have hx_le := hmono_anti.1 (Nat.le_succ k)
      have hy_le := hmono_anti.2 (Nat.le_succ k)
      have hdx : dist (xseq (k + 2)) (xseq (k + 1)) =
          dist (F (xseq (k + 1), yseq (k + 1))) (F (xseq k, yseq k)) := by
        rw [hx_succ (k + 1)]; exact congrArg (dist (F (xseq (k + 1), yseq (k + 1)))) (hx_succ k)
      have hdy : dist (yseq (k + 2)) (yseq (k + 1)) =
          dist (F (yseq k, xseq k)) (F (yseq (k + 1), xseq (k + 1))) := by
        rw [hy_succ (k + 1), dist_comm]
        exact congrArg (fun z ↦ dist z (F (yseq (k + 1), xseq (k + 1)))) (hy_succ k)
      have hstepX := hdx ▸ (hF_bh hx_le hy_le).trans (hmax_half _ _)
      have hstepY : dist (yseq (k + 2)) (yseq (k + 1)) ≤
          δ * max (dist (xseq (k + 1)) (xseq k)) (dist (yseq (k + 1)) (yseq k)) := by
        rw [hdy]; refine (hF_bh hy_le hx_le).trans ?_
        rw [dist_comm (yseq k), dist_comm (xseq k), add_comm]; exact hmax_half _ _
      calc max (dist (xseq (k + 2)) (xseq (k + 1))) (dist (yseq (k + 2)) (yseq (k + 1)))
          ≤ δ * max (dist (xseq (k + 1)) (xseq k)) (dist (yseq (k + 1)) (yseq k)) :=
            max_le hstepX hstepY
        _ ≤ δ * (δ ^ k * max (dist (xseq 1) (xseq 0)) (dist (yseq 1) (yseq 0))) :=
            mul_le_mul_of_nonneg_left ih hδ0
        _ = δ ^ (k + 1) * max (dist (xseq 1) (xseq 0)) (dist (yseq 1) (yseq 0)) := by
            rw [pow_succ']; ring
  have hx_err := (CoupledMixedMonotone.cauchySeq_and_dist_le_of_step_geometric hδ0 hδ1
    (le_max_of_le_left dist_nonneg) (fun k ↦ (le_max_left _ _).trans (hstep_max k))).2
    (continuous_fst.continuousAt.tendsto.comp hxbar_lim)
  have hy_err := (CoupledMixedMonotone.cauchySeq_and_dist_le_of_step_geometric hδ0 hδ1
    (le_max_of_le_left dist_nonneg) (fun k ↦ (le_max_right _ _).trans (hstep_max k))).2
    (continuous_snd.continuousAt.tendsto.comp hxbar_lim)
  have herr (k : ℕ) :
      max ‖thm7IterX s t p a b A B Q k - Xbar‖ ‖thm7IterY s t p a b A B Q k - Xbar‖ ≤
        δ ^ k / (1 - δ) *
          max ‖thm7IterX s t p a b A B Q 1 - thm7IterX s t p a b A B Q 0‖
            ‖thm7IterY s t p a b A B Q 1 - thm7IterY s t p a b A B Q 0‖ := by
    have h1 := hx_err k; have h2 := hy_err k
    simp only [Subtype.dist_eq, dist_eq_norm, xseq, yseq, (hiter_eq _).1, (hiter_eq _).2] at h1 h2
    exact max_le h1 h2
  exact ⟨hδ0, hδ1, Xbar, xbar.2, hXbar_sol, hXbar_uniq, hXbar_rpow_mem, hXbar_rpow_sol,
    hXbar_rpow_uniq, hXbar_subIcc, hconvX, hconvY, herr⟩

end Theorem7Main

section MinimalRemarks

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

/-- Minimal Hermitian positive definite solution property for `IsEq17Solution` under the coupled
fixed-point hypotheses. -/
theorem thm7_minimal_eq17 {s t p : ℝ} (hs : 1 ≤ s) (ht : 1 ≤ t) (hp : 1 ≤ p) (hst : s ≤ t)
    (hpt : p ≤ t) {A B Q : Matrix n n ℂ} (hA : IsUnit A) (hQ : Q.PosDef) {b : ℝ} (hb_pos : 0 < b)
    (hi : thm7A A Q hQ.isHermitian < b)
    (hii : b⁻¹ • (Aᴴ * A) + b ^ (s / t) • (1 : Matrix n n ℂ) +
      (thm7A A Q hQ.isHermitian) ^ (-(p / t)) • (Bᴴ * B) ≤ Q)
    (hiii : s * ‖A‖ ^ 2 < (1 / 2 : ℝ) * t * (thm7Theta b A) ^ 2 *
      (thm7A A Q hQ.isHermitian) ^ (1 - s / t))
    (hiv : p * ‖B‖ ^ 2 < s * (thm7A A Q hQ.isHermitian) ^ ((p + s) / t))
    {Xbar : Matrix n n ℂ}
    (hXbar_mem : Xbar ∈ Set.Icc (thm7A A Q hQ.isHermitian • (1 : Matrix n n ℂ))
      (b • (1 : Matrix n n ℂ)))
    (hXbar_sol : IsEq17Solution s t p A B Q Xbar) :
    ∀ Z : Matrix n n ℂ, IsEq17Solution s t p A B Q Z → Z ≤ Xbar → Z = Xbar := by
  obtain ⟨_, _, X0, _, _, hX0_uniq, _⟩ := thm7 hs ht hp hst hpt hA hQ hb_pos hi hii hiii hiv
  obtain rfl : Xbar = X0 := hX0_uniq Xbar hXbar_mem hXbar_sol
  intro Z hZ_sol hZ_le
  exact hX0_uniq Z ⟨thm7A_smul_one_le_of_isEq17Solution hA hQ hZ_sol,
    hZ_le.trans hXbar_mem.2⟩ hZ_sol

/-- Minimal Hermitian positive definite solution property for `IsEq1Solution` under the coupled
fixed-point hypotheses. -/
theorem thm7_minimal_eq1 {s t p : ℝ} (hs : 1 ≤ s) (ht : 1 ≤ t) (hp : 1 ≤ p) (hst : s ≤ t)
    (hpt : p ≤ t) {A B Q : Matrix n n ℂ} (hA : IsUnit A) (hQ : Q.PosDef) {b : ℝ} (hb_pos : 0 < b)
    (hi : thm7A A Q hQ.isHermitian < b)
    (hii : b⁻¹ • (Aᴴ * A) + b ^ (s / t) • (1 : Matrix n n ℂ) +
      (thm7A A Q hQ.isHermitian) ^ (-(p / t)) • (Bᴴ * B) ≤ Q)
    (hiii : s * ‖A‖ ^ 2 < (1 / 2 : ℝ) * t * (thm7Theta b A) ^ 2 *
      (thm7A A Q hQ.isHermitian) ^ (1 - s / t))
    (hiv : p * ‖B‖ ^ 2 < s * (thm7A A Q hQ.isHermitian) ^ ((p + s) / t))
    {Xbar : Matrix n n ℂ}
    (hXbar_mem : Xbar ∈ Set.Icc (thm7A A Q hQ.isHermitian • (1 : Matrix n n ℂ))
      (b • (1 : Matrix n n ℂ)))
    (hXbar_sol : IsEq17Solution s t p A B Q Xbar) :
    ∀ Z : Matrix n n ℂ, IsEq1Solution s t p A B Q Z →
      Z ≤ Xbar ^ (1 / t) → Z = Xbar ^ (1 / t) := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hXbar_le_bt : Xbar ^ (1 / t) ≤ b ^ (1 / t) • (1 : Matrix n n ℂ) :=
    rpow_le_smul_one_rpow hb_pos.le (by positivity)
      ((isEq17Solution_iff s t p A B Q Xbar).mp hXbar_sol).1.posSemidef hXbar_mem.2
  intro Z hZ_sol hZ_le
  have hZ_pos : Z.PosDef := ((isEq1Solution_iff s t p A B Q Z).mp hZ_sol).1
  have hZt_sol := (isEq1Solution_rpow_iff_isEq17Solution ht0 A B Q hZ_pos).mp hZ_sol
  have hZt_le : Z ^ t ≤ b • (1 : Matrix n n ℂ) := by
    have h1 := rpow_le_smul_one_rpow (Real.rpow_nonneg hb_pos.le _) ht0.le hZ_pos.posSemidef
      (hZ_le.trans hXbar_le_bt)
    rwa [← Real.rpow_mul hb_pos.le, one_div_mul_cancel ht0.ne', Real.rpow_one] at h1
  obtain ⟨_, _, X0, _, _, hX0_uniq, _⟩ := thm7 hs ht hp hst hpt hA hQ hb_pos hi hii hiii hiv
  obtain rfl : Xbar = X0 := hX0_uniq Xbar hXbar_mem hXbar_sol
  have hZt_eq : Z ^ t = Xbar :=
    hX0_uniq (Z ^ t) ⟨thm7A_smul_one_le_of_isEq17Solution hA hQ hZt_sol, hZt_le⟩ hZt_sol
  rw [← hZt_eq, CFC.rpow_rpow Z t (1 / t) hZ_pos.isStrictlyPositive, mul_one_div_cancel ht0.ne',
    CFC.rpow_one Z hZ_pos.posSemidef.nonneg]

end MinimalRemarks

section Example2

/-- Positive definite matrix `Q` in the three-dimensional numerical example. -/
def ex2Q : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j ↦
  if i.1 = 0 then (if j.1 = 0 then 15 / 2 else if j.1 = 1 then 0 else 1)
  else if i.1 = 1 then (if j.1 = 0 then 0 else if j.1 = 1 then 15 / 2 else 1)
  else (if j.1 = 0 then 1 else if j.1 = 1 then 1 else 17 / 2)

/-- Definitional expansion of `ex2Q`. -/
theorem ex2Q_def : ex2Q = Matrix.of fun i j ↦
    if i.1 = 0 then (if j.1 = 0 then 15 / 2 else if j.1 = 1 then 0 else 1)
    else if i.1 = 1 then (if j.1 = 0 then 0 else if j.1 = 1 then 15 / 2 else 1)
    else (if j.1 = 0 then 1 else if j.1 = 1 then 1 else 17 / 2) := by rfl

/-- Entrywise evaluation of `ex2Q`. -/
@[simp] theorem ex2Q_apply (i j : Fin 3) : ex2Q i j =
    if i.1 = 0 then (if j.1 = 0 then 15 / 2 else if j.1 = 1 then 0 else 1)
    else if i.1 = 1 then (if j.1 = 0 then 0 else if j.1 = 1 then 15 / 2 else 1)
    else (if j.1 = 0 then 1 else if j.1 = 1 then 1 else 17 / 2) := by rfl

/-- First coefficient matrix `A` in the three-dimensional numerical example. -/
def ex2A : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j ↦
  if i.1 = 0 then (if j.1 = 0 then 211 / 100 else if j.1 = 1 then 1 / 100 else 1 / 100)
  else if i.1 = 1 then
    (if j.1 = 0 then -(5 / 100) else if j.1 = 1 then 198 / 100 else -(18 / 100))
  else (if j.1 = 0 then 10 / 100 else if j.1 = 1 then 19 / 100 else 238 / 100)

/-- Definitional expansion of `ex2A`. -/
theorem ex2A_def : ex2A = Matrix.of fun i j ↦
    if i.1 = 0 then (if j.1 = 0 then 211 / 100 else if j.1 = 1 then 1 / 100 else 1 / 100)
    else if i.1 = 1 then
      (if j.1 = 0 then -(5 / 100) else if j.1 = 1 then 198 / 100 else -(18 / 100))
    else (if j.1 = 0 then 10 / 100 else if j.1 = 1 then 19 / 100 else 238 / 100) := by rfl

/-- Entrywise evaluation of `ex2A`. -/
@[simp] theorem ex2A_apply (i j : Fin 3) : ex2A i j =
    if i.1 = 0 then (if j.1 = 0 then 211 / 100 else if j.1 = 1 then 1 / 100 else 1 / 100)
    else if i.1 = 1 then
      (if j.1 = 0 then -(5 / 100) else if j.1 = 1 then 198 / 100 else -(18 / 100))
    else (if j.1 = 0 then 10 / 100 else if j.1 = 1 then 19 / 100 else 238 / 100) := by rfl

/-- Second coefficient matrix `B` in the three-dimensional numerical example. -/
def ex2B : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j ↦
  if i.1 = 0 then (if j.1 = 0 then -(9 / 100) else if j.1 = 1 then 1 / 100 else 1 / 100)
  else if i.1 = 1 then
    (if j.1 = 0 then -(1 / 100) else if j.1 = 1 then -(15 / 100) else -(9 / 100))
  else (if j.1 = 0 then 4 / 100 else if j.1 = 1 then 10 / 100 else -(94 / 100))

/-- Definitional expansion of `ex2B`. -/
theorem ex2B_def : ex2B = Matrix.of fun i j ↦
    if i.1 = 0 then (if j.1 = 0 then -(9 / 100) else if j.1 = 1 then 1 / 100 else 1 / 100)
    else if i.1 = 1 then
      (if j.1 = 0 then -(1 / 100) else if j.1 = 1 then -(15 / 100) else -(9 / 100))
    else (if j.1 = 0 then 4 / 100 else if j.1 = 1 then 10 / 100 else -(94 / 100)) := by rfl

/-- Entrywise evaluation of `ex2B`. -/
@[simp] theorem ex2B_apply (i j : Fin 3) : ex2B i j =
    if i.1 = 0 then (if j.1 = 0 then -(9 / 100) else if j.1 = 1 then 1 / 100 else 1 / 100)
    else if i.1 = 1 then
      (if j.1 = 0 then -(1 / 100) else if j.1 = 1 then -(15 / 100) else -(9 / 100))
    else (if j.1 = 0 then 4 / 100 else if j.1 = 1 then 10 / 100 else -(94 / 100)) := by rfl

/-- Invertibility of `ex2A`. -/
theorem ex2_isUnit_A : IsUnit ex2A :=
  (Matrix.isUnit_iff_isUnit_det ex2A).mpr (isUnit_iff_ne_zero.mpr (by
    rw [Matrix.det_fin_three]; simp only [ex2A_apply]; norm_num))

/-- Invertibility of `ex2B`. -/
theorem ex2_isUnit_B : IsUnit ex2B :=
  (Matrix.isUnit_iff_isUnit_det ex2B).mpr (isUnit_iff_ne_zero.mpr (by
    rw [Matrix.det_fin_three]; simp only [ex2B_apply]; norm_num))

/-- Positive definiteness of `ex2Q`. -/
theorem ex2_posDef_Q : ex2Q.PosDef := by
  have hQ_herm : ex2Q.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
  have hdiag : ∀ i : Fin 3, 0 ≤ RCLike.re (ex2Q i i) := fun i ↦ by
    fin_cases i <;> simp <;> norm_num
  have hdom : ex2Q.IsStrictlyRowDiagDominant := by
    rw [Matrix.isStrictlyRowDiagDominant_iff]; intro i
    rw [Matrix.offDiagRowSum_def, Finset.sum_erase_eq_sub (Finset.mem_univ i), Fin.sum_univ_three]
    fin_cases i <;> simp <;> norm_num
  exact hQ_herm.posDef_of_isStrictlyRowDiagDominant hdiag hdom

private def ex2QInv : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j ↦
  if i.1 = 0 then (if j.1 = 0 then 502 / 3705 else if j.1 = 1 then 8 / 3705 else -(4 / 247))
  else if i.1 = 1 then
    (if j.1 = 0 then 8 / 3705 else if j.1 = 1 then 502 / 3705 else -(4 / 247))
  else (if j.1 = 0 then -(4 / 247) else if j.1 = 1 then -(4 / 247) else 30 / 247)

private lemma ex2Q_mul_ex2QInv : ex2Q * ex2QInv = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, ex2QInv] <;> norm_num

private def ex2AQinvAtExact : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
  if i.1 = 0 then
    (if j.1 = 0 then 744281 / 1235000 else if j.1 = 1 then 151 / 49400 else -(60703 / 1235000))
  else if i.1 = 1 then
    (if j.1 = 0 then 151 / 49400 else if j.1 = 1 then 10119899 / 18525000 else -(57792 / 771875))
  else (if j.1 = 0 then -(60703 / 1235000) else if j.1 = 1 then -(57792 / 771875)
    else 4149337 / 6175000)

private def ex2AtAExact : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
  if i.1 = 0 then
    (if j.1 = 0 then 22323 / 5000 else if j.1 = 1 then -(589 / 10000) else 2681 / 10000)
  else if i.1 = 1 then
    (if j.1 = 0 then -(589 / 10000) else if j.1 = 1 then 19783 / 5000 else 959 / 10000)
  else (if j.1 = 0 then 2681 / 10000 else if j.1 = 1 then 959 / 10000 else 56969 / 10000)

private def ex2U : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j ↦
  if i.1 = 0 then (if j.1 = 0 then 1 else if j.1 = 1 then 1063 / 40463 else 15578 / 40463)
  else if i.1 = 1 then (if j.1 = 0 then 0 else if j.1 = 1 then 1 else 398211591 / 1012082285)
  else (if j.1 = 0 then 0 else if j.1 = 1 then 0 else 1)

private def ex2DVec : Fin 3 → ℝ
  | 0 => 40463 / 20000 | 1 => 202416457 / 80926000 | 2 => 25542441041 / 20241645700000

private lemma ex2_real_mat_gershgorin {M : Matrix (Fin 3) (Fin 3) ℂ}
    (hM : M.IsHermitian) (R : Matrix (Fin 3) (Fin 3) ℝ) (hMR : ∀ i j, M i j = (R i j : ℂ))
    {lo hi : ℝ} (hlo : ∀ i : Fin 3, lo ≤ R i i - ((∑ j : Fin 3, |R i j|) - |R i i|))
    (hhi : ∀ i : Fin 3, R i i + ((∑ j : Fin 3, |R i j|) - |R i i|) ≤ hi) :
    lo ≤ hM.minEigenvalue ∧ hM.maxEigenvalue ≤ hi := by
  have hre (i : Fin 3) : RCLike.re (M i i) = R i i := by
    rw [hMR i i, RCLike.re_eq_complex_re, Complex.ofReal_re]
  have hoff (i : Fin 3) : M.offDiagRowSum i = (∑ j : Fin 3, |R i j|) - |R i i| := by
    rw [Matrix.offDiagRowSum_def, Finset.sum_erase_eq_sub (Finset.mem_univ i)]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [hMR i j, Complex.norm_real, Real.norm_eq_abs]
    · rw [hMR i i, Complex.norm_real, Real.norm_eq_abs]
  refine ⟨?_, ?_⟩
  · refine le_trans (Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_)
      hM.inf'_diag_sub_offDiagRowSum_le_minEigenvalue
    rw [hre i, hoff i]; exact hlo i
  · refine hM.maxEigenvalue_le_sup'_diag_add_offDiagRowSum.trans
      (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_)
    rw [hre i, hoff i]; exact hhi i

/-- Verification of all spectral bounds, matrix inequalities, and coupled fixed-point hypotheses
for the three-dimensional numerical example. -/
theorem ex2_satisfies_thm7_hypotheses :
    let a := thm7A ex2A ex2Q ex2_posDef_Q.isHermitian
    let θ := thm7Theta 1 ex2A
    (468 / 1000 : ℝ) ≤ a ∧ a ≤ 796 / 1000 ∧ (38 / 10 : ℝ) ≤ θ ∧
    ‖ex2A‖ ^ 2 ≤ 607 / 100 ∧ ‖ex2B‖ ^ 2 ≤ 101 / 100 ∧ a < 1 ∧
    (1 : ℝ)⁻¹ • (ex2Aᴴ * ex2A) + (1 : ℝ) ^ ((3 : ℝ) / 4) • (1 : Matrix (Fin 3) (Fin 3) ℂ) +
        a ^ (-((1 : ℝ) / 4)) • (ex2Bᴴ * ex2B) ≤ ex2Q ∧
    (3 : ℝ) * ‖ex2A‖ ^ 2 < (1 / 2 : ℝ) * 4 * θ ^ 2 * a ^ (1 - (3 : ℝ) / 4) ∧
    (1 : ℝ) * ‖ex2B‖ ^ 2 < 3 * a ^ (((1 : ℝ) + 3) / 4) := by
  intro a θ
  have hQinv : ex2Q⁻¹ = ex2QInv := Matrix.inv_eq_right_inv ex2Q_mul_ex2QInv
  have hAQinvAt_eq : ∀ i j : Fin 3, (ex2A * ex2Q⁻¹ * ex2Aᴴ) i j = (ex2AQinvAtExact i j : ℂ) := by
    rw [hQinv]; intro i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three, ex2QInv,
        ex2AQinvAtExact, map_ofNat] <;> norm_num
  have hAtA_eq : ∀ i j : Fin 3, (ex2Aᴴ * ex2A) i j = (ex2AtAExact i j : ℂ) := by
    intro i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three, ex2AtAExact,
        map_ofNat] <;> norm_num
  have ha_gersh := ex2_real_mat_gershgorin (lo := 468 / 1000) (hi := 796 / 1000)
    (isHermitian_mul_inv_mul_conjTranspose ex2A ex2_posDef_Q.isHermitian)
    ex2AQinvAtExact hAQinvAt_eq
    (fun i ↦ by fin_cases i <;> simp [Fin.sum_univ_three, ex2AQinvAtExact] <;> norm_num)
    (fun i ↦ by fin_cases i <;> simp [Fin.sum_univ_three, ex2AQinvAtExact] <;> norm_num)
  have ha_bounds : (468 / 1000 : ℝ) ≤ a ∧ a ≤ 796 / 1000 := by
    dsimp only [a]; rw [thm7A_def]
    exact ⟨ha_gersh.1, (isHermitian_mul_inv_mul_conjTranspose ex2A
      ex2_posDef_Q.isHermitian).minEigenvalue_le_maxEigenvalue.trans ha_gersh.2⟩
  have hAtA_gersh := ex2_real_mat_gershgorin (lo := 38 / 10) (hi := 607 / 100)
    (isHermitian_conjTranspose_mul_self ex2A) ex2AtAExact hAtA_eq
    (fun i ↦ by fin_cases i <;> simp [Fin.sum_univ_three, ex2AtAExact] <;> norm_num)
    (fun i ↦ by fin_cases i <;> simp [Fin.sum_univ_three, ex2AtAExact] <;> norm_num)
  have hθ_ge : (38 / 10 : ℝ) ≤ θ := by
    dsimp only [θ]; rw [thm7Theta_def, inv_one, one_mul]; exact hAtA_gersh.1
  have hnormA_sq : ‖ex2A‖ ^ 2 ≤ 607 / 100 := by
    have hM := Matrix.posSemidef_conjTranspose_mul_self ex2A
    rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self, hM.l2_opNorm_eq_maxEigenvalue]
    exact hAtA_gersh.2
  have hnormB_sq : ‖ex2B‖ ^ 2 ≤ 101 / 100 :=
    (sq_l2_opNorm_le_sum_sq_norm ex2B).trans
      (by simp only [Fin.sum_univ_three, ex2B_apply]; norm_num)
  have ha_quarter : (4 / 5 : ℝ) ≤ a ^ ((1 : ℝ) / 4) := by
    have h1 := Real.rpow_le_rpow (by positivity)
      (le_trans (by norm_num : (4 / 5 : ℝ) ^ (4 : ℝ) ≤ 468 / 1000) ha_bounds.1)
      (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rwa [← Real.rpow_mul (by norm_num), show (4 : ℝ) * (1 / 4) = 1 by norm_num,
      Real.rpow_one] at h1
  have ha_neg_quarter : a ^ (-((1 : ℝ) / 4)) ≤ 5 / 4 := by
    rw [Real.rpow_neg (by linarith [ha_bounds.1])]
    exact (inv_anti₀ (by norm_num : (0 : ℝ) < 4 / 5) ha_quarter).trans_eq (by norm_num)
  have hM_psd : (ex2Q - (ex2Aᴴ * ex2A + 1 + (5 / 4 : ℝ) • (ex2Bᴴ * ex2B))).PosSemidef := by
    have hD_psd : (Matrix.diagonal (fun i : Fin 3 ↦ (ex2DVec i : ℂ))).PosSemidef :=
      Matrix.posSemidef_diagonal_iff.mpr fun i ↦
        RCLike.nonneg_iff.mpr ⟨by fin_cases i <;> simp [ex2DVec] <;> norm_num, by simp⟩
    have hLDL : ex2Q - (ex2Aᴴ * ex2A + 1 + (5 / 4 : ℝ) • (ex2Bᴴ * ex2B)) =
        ex2Uᴴ * Matrix.diagonal (fun i : Fin 3 ↦ (ex2DVec i : ℂ)) * ex2U := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Matrix.smul_apply, Matrix.diagonal_apply, Complex.real_smul, Fin.sum_univ_three,
          ex2U, ex2DVec, map_ofNat] <;> norm_num
    rw [hLDL]; exact hD_psd.conjTranspose_mul_mul_same ex2U
  have hii :
      (1 : ℝ)⁻¹ • (ex2Aᴴ * ex2A) + (1 : ℝ) ^ ((3 : ℝ) / 4) • (1 : Matrix (Fin 3) (Fin 3) ℂ) +
        a ^ (-((1 : ℝ) / 4)) • (ex2Bᴴ * ex2B) ≤ ex2Q := by
    rw [inv_one, one_smul, Real.one_rpow, one_smul]
    have hB_smul : a ^ (-((1 : ℝ) / 4)) • (ex2Bᴴ * ex2B) ≤ (5 / 4 : ℝ) • (ex2Bᴴ * ex2B) := by
      rw [Matrix.le_iff, ← sub_smul]
      exact (Matrix.posSemidef_conjTranspose_mul_self ex2B).smul (sub_nonneg.mpr ha_neg_quarter)
    exact (add_le_add le_rfl hB_smul).trans (Matrix.le_iff.mpr hM_psd)
  have hiii : (3 : ℝ) * ‖ex2A‖ ^ 2 < (1 / 2 : ℝ) * 4 * θ ^ 2 * a ^ (1 - (3 : ℝ) / 4) := by
    rw [show (1 - (3 : ℝ) / 4) = 1 / 4 by norm_num]
    nlinarith [sq_le_sq' (by linarith) hθ_ge, ha_quarter]
  have hiv : (1 : ℝ) * ‖ex2B‖ ^ 2 < 3 * a ^ (((1 : ℝ) + 3) / 4) := by
    rw [show ((1 : ℝ) + 3) / 4 = 1 by norm_num, Real.rpow_one]; linarith [ha_bounds.1, hnormB_sq]
  exact ⟨ha_bounds.1, ha_bounds.2, hθ_ge, hnormA_sq, hnormB_sq,
    ha_bounds.2.trans_lt (by norm_num), hii, hiii, hiv⟩

/-- Existence, uniqueness, minimality, Schauder sub-interval enclosure, coupled Picard
convergence, and exact `max` geometric error estimate for the three-dimensional numerical
example. -/
theorem ex2_existsUnique_minimal_solution :
    let a := thm7A ex2A ex2Q ex2_posDef_Q.isHermitian
    let θ := thm7Theta 1 ex2A
    let δ := thm7Delta 3 4 1 a θ ex2A ex2B
    0 ≤ δ ∧ δ < 1 ∧
      ∃ Xbar : Matrix (Fin 3) (Fin 3) ℂ,
        Xbar ∈ Set.Icc (a • (1 : Matrix (Fin 3) (Fin 3) ℂ))
          ((1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ∧
        IsEq17Solution 3 4 1 ex2A ex2B ex2Q Xbar ∧
        (∀ Y' : Matrix (Fin 3) (Fin 3) ℂ,
          Y' ∈ Set.Icc (a • (1 : Matrix (Fin 3) (Fin 3) ℂ))
            ((1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) →
          IsEq17Solution 3 4 1 ex2A ex2B ex2Q Y' → Y' = Xbar) ∧
        (∀ Z : Matrix (Fin 3) (Fin 3) ℂ,
          IsEq17Solution 3 4 1 ex2A ex2B ex2Q Z → Z ≤ Xbar → Z = Xbar) ∧
        Xbar ^ ((1 : ℝ) / 4) ∈
          Set.Icc (a ^ ((1 : ℝ) / 4) • (1 : Matrix (Fin 3) (Fin 3) ℂ))
            ((1 : ℝ) ^ ((1 : ℝ) / 4) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ∧
        IsEq1Solution 3 4 1 ex2A ex2B ex2Q (Xbar ^ ((1 : ℝ) / 4)) ∧
        (∀ Z' : Matrix (Fin 3) (Fin 3) ℂ,
          Z' ∈ Set.Icc (a ^ ((1 : ℝ) / 4) • (1 : Matrix (Fin 3) (Fin 3) ℂ))
            ((1 : ℝ) ^ ((1 : ℝ) / 4) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) →
          IsEq1Solution 3 4 1 ex2A ex2B ex2Q Z' → Z' = Xbar ^ ((1 : ℝ) / 4)) ∧
        (∀ Z : Matrix (Fin 3) (Fin 3) ℂ,
          IsEq1Solution 3 4 1 ex2A ex2B ex2Q Z → Z ≤ Xbar ^ ((1 : ℝ) / 4) →
          Z = Xbar ^ ((1 : ℝ) / 4)) ∧
        Xbar ∈ Set.Icc (thm7Step 3 4 1 ex2A ex2B ex2Q (a • (1 : Matrix (Fin 3) (Fin 3) ℂ))
            ((1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)))
          (thm7Step 3 4 1 ex2A ex2B ex2Q ((1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℂ))
            (a • (1 : Matrix (Fin 3) (Fin 3) ℂ))) ∧
        Filter.Tendsto (thm7IterX 3 4 1 a 1 ex2A ex2B ex2Q) Filter.atTop (nhds Xbar) ∧
        Filter.Tendsto (thm7IterY 3 4 1 a 1 ex2A ex2B ex2Q) Filter.atTop (nhds Xbar) ∧
        (∀ k : ℕ,
          max ‖thm7IterX 3 4 1 a 1 ex2A ex2B ex2Q k - Xbar‖
              ‖thm7IterY 3 4 1 a 1 ex2A ex2B ex2Q k - Xbar‖ ≤
            δ ^ k / (1 - δ) *
              max ‖thm7IterX 3 4 1 a 1 ex2A ex2B ex2Q 1 -
                  thm7IterX 3 4 1 a 1 ex2A ex2B ex2Q 0‖
                ‖thm7IterY 3 4 1 a 1 ex2A ex2B ex2Q 1 -
                  thm7IterY 3 4 1 a 1 ex2A ex2B ex2Q 0‖) := by
  obtain ⟨_, _, _, _, _, hi, hii, hiii, hiv⟩ := ex2_satisfies_thm7_hypotheses
  obtain ⟨hδ0, hδ1, Xbar, hXbar_mem, hXbar_sol, hXbar_uniq, hXbar_rpow_mem, hXbar_rpow_sol,
    hXbar_rpow_uniq, hXbar_sub, hconvX, hconvY, herr⟩ :=
    thm7 (s := 3) (t := 4) (p := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ex2_isUnit_A ex2_posDef_Q (by norm_num) hi hii hiii hiv
  exact ⟨hδ0, hδ1, Xbar, hXbar_mem, hXbar_sol, hXbar_uniq,
    thm7_minimal_eq17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ex2_isUnit_A ex2_posDef_Q (by norm_num) hi hii hiii hiv hXbar_mem hXbar_sol,
    hXbar_rpow_mem, hXbar_rpow_sol, hXbar_rpow_uniq,
    thm7_minimal_eq1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ex2_isUnit_A ex2_posDef_Q (by norm_num) hi hii hiii hiv hXbar_mem hXbar_sol,
    hXbar_sub, hconvX, hconvY, herr⟩

end Example2

end Papers.arxiv_1907_08408

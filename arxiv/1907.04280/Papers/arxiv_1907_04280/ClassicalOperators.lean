module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Mañas, "Revisiting Biorthogonal
   Polynomials. An $LU$ factorization discussion", arXiv:1907.04280,
   https://arxiv.org/abs/1907.04280. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1907_04280.Defs
public import Papers.arxiv_1907_04280.PearsonWeights

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Classical Pearson Integration by Parts, Moment Matrix Symmetry, and Differential Operators

Formalization of the operator-theoretic identities in Section 5 (Propositions 24–25 and 27–28) of
Manuel Mañas's lecture notes *"Revisiting Biorthogonal Polynomials. An $LU$ factorization
discussion"* (`arXiv:1907.04280`, `paper.tex:1234-1295`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1907_04280.pearson_ibp`, `Papers.arxiv_1907_04280.pearson_ibp_univ`,
  `Papers.arxiv_1907_04280.PearsonWeightData.bilinearForm_p₂_deriv`
* `Papers.arxiv_1907_04280.derivInfMatrix_infMul_apply`,
  `Papers.arxiv_1907_04280.derivInfMatrix_sq_infMul_apply`,
  `Papers.arxiv_1907_04280.derivInfMatrix_isInfLowerTriangular`,
  `Papers.arxiv_1907_04280.polyShiftOp`,
  `Papers.arxiv_1907_04280.classical_moment_matrix_symmetry`
* `Papers.arxiv_1907_04280.classicalDiffOp`,
  `Papers.arxiv_1907_04280.classicalDiffOp_selfAdjoint`,
  `Papers.arxiv_1907_04280.classicalDiffOpInfMatrix`,
  `Papers.arxiv_1907_04280.classicalDiffOp_eval_X_pow`,
  `Papers.arxiv_1907_04280.classicalDiffOp_gram_symmetry`

## Source correspondence

* `paper.tex` (`arXiv:1907.04280`), Section 5 (Propositions 24–25 and 27–28,
  `paper.tex:1234-1295`).

## Formalization notes

None.
-/

public section

noncomputable section

open Finset Filter MeasureTheory Polynomial
open scoped Matrix

namespace Papers.arxiv_1907_04280

/-! ### 1. Integration by Parts for Pearson Weights (`paper.tex:1234-1240`) -/

section IntegrationByParts

private lemma exists_seq_tendsto_lo (w : PearsonWeightData) (m : ℝ)
    (hm : m ∈ pearsonDomain w.lo w.hi) :
    ∃ a : ℕ → ℝ, (∀ n, a n ∈ pearsonDomain w.lo w.hi) ∧ (∀ n, a n ≤ m) ∧
      Tendsto a atTop (comap Real.toEReal (nhdsWithin w.lo (Set.Ioi w.lo))) := by
  cases hlo : w.lo using EReal.rec with
  | top => exact absurd (hlo ▸ w.hlo_lt_hi) not_top_lt
  | coe r =>
    rw [hlo, mem_pearsonDomain_iff] at hm; have hrm : r < m := EReal.coe_lt_coe_iff.mp hm.1
    refine ⟨fun n ↦ r + (m - r) / ((n : ℝ) + 1), fun n ↦ ?_, fun n ↦ ?_, ?_⟩
    · have hpos : 0 < (m - r) / ((n : ℝ) + 1) := div_pos (sub_pos.mpr hrm) (by positivity)
      have hle : (m - r) / ((n : ℝ) + 1) ≤ m - r :=
        div_le_self (sub_nonneg.mpr hrm.le) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      exact mem_pearsonDomain_iff.mpr ⟨EReal.coe_lt_coe_iff.mpr (by linarith),
        lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr (by linarith)) hm.2⟩
    · have hle : (m - r) / ((n : ℝ) + 1) ≤ m - r :=
        div_le_self (sub_nonneg.mpr hrm.le) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      linarith
    · rw [comap_coe_nhdsWithin_Ioi_coe, nhdsWithin, tendsto_inf]
      refine ⟨?_, tendsto_principal.mpr (Eventually.of_forall fun n ↦ ?_)⟩
      · simpa using (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_add r
      · rw [Set.mem_Ioi]; have hpos : 0 < (m - r) / ((n : ℝ) + 1) :=
          div_pos (sub_pos.mpr hrm) (by positivity); linarith
  | bot =>
    rw [hlo, mem_pearsonDomain_iff] at hm
    refine ⟨fun n ↦ m - (n : ℝ), fun n ↦ ?_, fun n ↦ ?_, ?_⟩
    · exact mem_pearsonDomain_iff.mpr ⟨EReal.bot_lt_coe _,
        lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])) hm.2⟩
    · linarith [Nat.cast_nonneg (α := ℝ) n]
    · rw [comap_coe_nhdsWithin_Ioi_bot]
      exact (tendsto_const_nhds.add_atBot
        (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)).congr fun n ↦
          (sub_eq_add_neg m (n : ℝ)).symm

private lemma exists_seq_tendsto_hi (w : PearsonWeightData) (m : ℝ)
    (hm : m ∈ pearsonDomain w.lo w.hi) :
    ∃ b : ℕ → ℝ, (∀ n, b n ∈ pearsonDomain w.lo w.hi) ∧ (∀ n, m ≤ b n) ∧
      Tendsto b atTop (comap Real.toEReal (nhdsWithin w.hi (Set.Iio w.hi))) := by
  cases hhi : w.hi using EReal.rec with
  | bot => exact absurd (hhi ▸ w.hlo_lt_hi) not_lt_bot
  | coe r =>
    rw [hhi, mem_pearsonDomain_iff] at hm; have hmr : m < r := EReal.coe_lt_coe_iff.mp hm.2
    refine ⟨fun n ↦ r - (r - m) / ((n : ℝ) + 1), fun n ↦ ?_, fun n ↦ ?_, ?_⟩
    · have hpos : 0 < (r - m) / ((n : ℝ) + 1) := div_pos (sub_pos.mpr hmr) (by positivity)
      have hle : (r - m) / ((n : ℝ) + 1) ≤ r - m :=
        div_le_self (sub_nonneg.mpr hmr.le) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      exact mem_pearsonDomain_iff.mpr
        ⟨lt_of_lt_of_le hm.1 (EReal.coe_le_coe_iff.mpr (by linarith)),
        EReal.coe_lt_coe_iff.mpr (by linarith)⟩
    · have hle : (r - m) / ((n : ℝ) + 1) ≤ r - m :=
        div_le_self (sub_nonneg.mpr hmr.le) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      linarith
    · rw [comap_coe_nhdsWithin_Iio_coe, nhdsWithin, tendsto_inf]
      refine ⟨?_, tendsto_principal.mpr (Eventually.of_forall fun n ↦ ?_)⟩
      · simpa using (tendsto_const_nhds (x := r)).sub (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      · rw [Set.mem_Iio]; have hpos : 0 < (r - m) / ((n : ℝ) + 1) :=
          div_pos (sub_pos.mpr hmr) (by positivity); linarith
  | top =>
    rw [hhi, mem_pearsonDomain_iff] at hm
    refine ⟨fun n ↦ m + (n : ℝ), fun n ↦ ?_, fun n ↦ ?_, ?_⟩
    · exact mem_pearsonDomain_iff.mpr ⟨lt_of_lt_of_le hm.1
          (EReal.coe_le_coe_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])),
        EReal.coe_lt_top _⟩
    · linarith [Nat.cast_nonneg (α := ℝ) n]
    · rw [comap_coe_nhdsWithin_Iio_top]
      exact tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop

/-- Integration by parts for a classical Pearson weight (`paper.tex:1238`):
`⟨p₂ f', h⟩_{u_γ} = -⟨f, (p₂' + p₁) h⟩_{u_γ} - ⟨f, p₂ h'⟩_{u_γ}` over `pearsonDomain`. -/
theorem pearson_ibp (w : PearsonWeightData) (f h : ℝ[X]) :
    ∫ x in pearsonDomain w.lo w.hi,
        w.p₂.eval x * f.derivative.eval x * h.eval x * w.u x =
      -∫ x in pearsonDomain w.lo w.hi,
        f.eval x * ((w.p₂.derivative + w.p₁).eval x * h.eval x +
          w.p₂.eval x * h.derivative.eval x) * w.u x := by
  obtain ⟨m, hm⟩ := pearsonDomain_nonempty w.hlo_lt_hi
  obtain ⟨a, ha_dom, ha_le, ha_lim⟩ := exists_seq_tendsto_lo w m hm
  obtain ⟨b, hb_dom, hb_ge, hb_lim⟩ := exists_seq_tendsto_hi w m hm
  let F : ℝ → ℝ := fun x ↦ w.p₂.eval x * (f * h).eval x * w.u x
  let G₁ : ℝ → ℝ := fun x ↦ w.p₂.eval x * f.derivative.eval x * h.eval x * w.u x
  let G₂ : ℝ → ℝ := fun x ↦
    f.eval x * ((w.p₂.derivative + w.p₁).eval x * h.eval x +
      w.p₂.eval x * h.derivative.eval x) * w.u x
  have hF_deriv : ∀ x ∈ pearsonDomain w.lo w.hi, HasDerivAt F (G₁ x + G₂ x) x := by
    intro x hx
    refine (((w.p₂.hasDerivAt x).mul ((f * h).hasDerivAt x)).mul
      (w.hu_diff x hx).hasDerivAt).congr_deriv ?_
    have hp := w.pearson_eq hx
    dsimp only [F, G₁, G₂]; simp only [eval_mul, derivative_mul, eval_add, Pi.mul_apply]
    linear_combination (f.eval x * h.eval x) * hp
  have hG₁_int : Integrable G₁ volume := by
    simpa [G₁, mul_assoc] using w.hintegrable (w.p₂ * f.derivative) h
  have hG₂_int : Integrable G₂ volume := by
    simpa [G₂, mul_assoc] using
      w.hintegrable f ((w.p₂.derivative + w.p₁) * h + w.p₂ * h.derivative)
  have hG_int : Integrable (fun x ↦ G₁ x + G₂ x) volume := hG₁_int.add hG₂_int
  have hftc : ∀ n : ℕ, ∫ x in a n..b n, (G₁ x + G₂ x) = F (b n) - F (a n) := by
    intro n
    have hab : a n ≤ b n := (ha_le n).trans (hb_ge n)
    have hsub : Set.Icc (a n) (b n) ⊆ pearsonDomain w.lo w.hi :=
      (convex_pearsonDomain w.lo w.hi).ordConnected.out (ha_dom n) (hb_dom n)
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
      (fun x hx ↦ (hF_deriv x (hsub hx)).continuousAt.continuousWithinAt)
      (fun x hx ↦ hF_deriv x (hsub ⟨le_of_lt hx.1, le_of_lt hx.2⟩)) hG_int.intervalIntegrable
  have hlim_rhs : Tendsto (fun n ↦ F (b n) - F (a n)) atTop (nhds 0) := by
    rw [show (0 : ℝ) = 0 - 0 by ring]
    exact ((w.tendsto_p₂_mul_poly_mul_u_hi (f * h)).comp hb_lim).sub
      ((w.tendsto_p₂_mul_poly_mul_u_lo (f * h)).comp ha_lim)
  have hlim_lhs : Tendsto (fun n ↦ ∫ x in a n..b n, (G₁ x + G₂ x)) atTop
      (nhds (∫ x in pearsonDomain w.lo w.hi, (G₁ x + G₂ x))) := by
    rw [← integral_indicator (measurableSet_pearsonDomain w.lo w.hi)]
    have heq_n : (fun n ↦ ∫ x in a n..b n, (G₁ x + G₂ x)) =
        (fun n ↦ ∫ x : ℝ, (Set.Ioc (a n) (b n)).indicator (fun t ↦ G₁ t + G₂ t) x) := by
      ext n; rw [intervalIntegral.integral_of_le ((ha_le n).trans (hb_ge n)),
        integral_indicator measurableSet_Ioc]
    rw [heq_n]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun x ↦ ‖G₁ x + G₂ x‖)
      (fun n ↦ (hG_int.indicator measurableSet_Ioc).aestronglyMeasurable) hG_int.norm
      (fun n ↦ Eventually.of_forall fun x ↦ by
        by_cases hx : x ∈ Set.Ioc (a n) (b n) <;> simp [hx])
      (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ pearsonDomain w.lo w.hi
    · simp only [Set.indicator_of_mem hx]
      have hx' := mem_pearsonDomain_iff.mp hx
      have hev_a : ∀ᶠ n in atTop, a n < x :=
        Filter.tendsto_def.mp ha_lim {y : ℝ | y < x}
          ⟨{z : EReal | z < (x : EReal)}, nhdsWithin_le_nhds (Iio_mem_nhds hx'.1),
            fun _ h ↦ EReal.coe_lt_coe_iff.mp h⟩
      have hev_b : ∀ᶠ n in atTop, x < b n :=
        Filter.tendsto_def.mp hb_lim {y : ℝ | x < y}
          ⟨{z : EReal | (x : EReal) < z}, nhdsWithin_le_nhds (Ioi_mem_nhds hx'.2),
            fun _ h ↦ EReal.coe_lt_coe_iff.mp h⟩
      refine tendsto_nhds_of_eventually_eq ?_
      filter_upwards [hev_a, hev_b] with n hna hnb
      simp [Set.mem_Ioc.mpr ⟨hna, le_of_lt hnb⟩]
    · simp only [Set.indicator_of_notMem hx]
      refine tendsto_nhds_of_eventually_eq (Eventually.of_forall fun n ↦ ?_)
      have hsub : Set.Icc (a n) (b n) ⊆ pearsonDomain w.lo w.hi :=
        (convex_pearsonDomain w.lo w.hi).ordConnected.out (ha_dom n) (hb_dom n)
      have hnot_ioc : x ∉ Set.Ioc (a n) (b n) :=
        fun hmem ↦ hx (hsub ⟨le_of_lt hmem.1, hmem.2⟩)
      simp [hnot_ioc]
  have hsum_zero : ∫ x in pearsonDomain w.lo w.hi, (G₁ x + G₂ x) = 0 :=
    tendsto_nhds_unique hlim_lhs (hlim_rhs.congr fun n ↦ (hftc n).symm)
  rw [integral_add hG₁_int.integrableOn hG₂_int.integrableOn] at hsum_zero
  linarith

/-- Full-line form of integration by parts for a classical Pearson weight (`paper.tex:1238`). -/
theorem pearson_ibp_univ (w : PearsonWeightData) (f h : ℝ[X]) :
    ∫ x : ℝ, w.p₂.eval x * f.derivative.eval x * h.eval x * w.u x =
      -∫ x : ℝ, f.eval x * ((w.p₂.derivative + w.p₁).eval x * h.eval x +
        w.p₂.eval x * h.derivative.eval x) * w.u x := by
  have h1 : (∫ x : ℝ, w.p₂.eval x * f.derivative.eval x * h.eval x * w.u x) =
      w.bilinearForm (w.p₂ * f.derivative) h := by
    simp [PearsonWeightData.bilinearForm_apply, mul_assoc]
  have h2 : (∫ x : ℝ, f.eval x * ((w.p₂.derivative + w.p₁).eval x * h.eval x +
        w.p₂.eval x * h.derivative.eval x) * w.u x) =
      w.bilinearForm f ((w.p₂.derivative + w.p₁) * h + w.p₂ * h.derivative) := by
    simp [PearsonWeightData.bilinearForm_apply, mul_assoc]
  rw [h1, h2, w.bilinearForm_eq_setIntegral, w.bilinearForm_eq_setIntegral]
  simpa [mul_assoc] using pearson_ibp w f h

/-- Bilinear-form integration by parts for a classical Pearson weight (`paper.tex:1238`):
`⟨p₂ f', h⟩_{u_γ} = -⟨f, (p₂' + p₁) h + p₂ h'⟩_{u_γ}`. -/
theorem PearsonWeightData.bilinearForm_p₂_deriv (w : PearsonWeightData) (f h : ℝ[X]) :
    w.bilinearForm (w.p₂ * f.derivative) h =
      -w.bilinearForm f ((w.p₂.derivative + w.p₁) * h + w.p₂ * h.derivative) := by
  simp only [PearsonWeightData.bilinearForm_apply, eval_mul, eval_add, mul_assoc]
  simpa only [eval_add, mul_assoc] using pearson_ibp_univ w f h

end IntegrationByParts

/-! ### 2. Shift/Derivation Operators and Moment Matrix Symmetry (`paper.tex:1243-1266`) -/

section MomentMatrixSymmetry

/-- Entrywise formula for left-multiplying a semi-infinite matrix by `derivInfMatrix`. -/
theorem derivInfMatrix_infMul_apply {R : Type*} [NonAssocSemiring R]
    (B : ℕ → ℕ → R) (i j : ℕ) :
    Matrix.infMul (derivInfMatrix : ℕ → ℕ → R) B i j =
      if 1 ≤ i then (i : R) * B (i - 1) j else 0 := by
  cases i with
  | zero =>
    simp only [Nat.not_le_of_lt Nat.zero_lt_one, ↓reduceIte]
    rw [Matrix.infMul_eq_sum_range_of_row_bound (M := 1)
      (fun k _ ↦ derivInfMatrix_apply_ne (by omega))]
    simp [derivInfMatrix_apply_ne]
  | succ i' =>
    rw [Matrix.infMul_eq_sum_range_of_row_bound (M := i' + 1)
      (fun k hk ↦ derivInfMatrix_apply_ne (by omega)),
      sum_eq_single_of_mem i' (mem_range.mpr (by omega))
        (fun k _ hkj ↦ by simp [derivInfMatrix_apply_ne (show i' + 1 ≠ k + 1 by omega)]),
      derivInfMatrix_apply_succ]
    simp

/-- `derivInfMatrix` is lower triangular in the semi-infinite sense. -/
theorem derivInfMatrix_isInfLowerTriangular {K : Type*} [NatCast K] [Zero K] :
    Matrix.IsInfLowerTriangular (derivInfMatrix : ℕ → ℕ → K) :=
  fun _ _ hij ↦ derivInfMatrix_apply_ne (by omega)

/-- Entrywise formula for left-multiplying a semi-infinite matrix by `D^2`. -/
theorem derivInfMatrix_sq_infMul_apply {R : Type*} [NonAssocSemiring R]
    (B : ℕ → ℕ → R) (i j : ℕ) :
    Matrix.infMul (Matrix.infMul (derivInfMatrix : ℕ → ℕ → R) derivInfMatrix) B i j =
      if 2 ≤ i then (i : R) * ((i - 1 : ℕ) : R) * B (i - 2) j else 0 := by
  have hD2 : ∀ k : ℕ, Matrix.infMul (derivInfMatrix : ℕ → ℕ → R) derivInfMatrix i k =
      if i = k + 2 then (i : R) * ((i - 1 : ℕ) : R) else 0 := fun k ↦ by
    rw [derivInfMatrix_infMul_apply]
    by_cases hi1 : 1 ≤ i
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi1 h]
      by_cases hik : i = k + 2
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hik h,
          show i - 1 = k + 1 by omega, derivInfMatrix_apply_succ]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hik,
          derivInfMatrix_apply_ne (by omega), mul_zero]
    · have hik : i ≠ k + 2 := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi1,
        ite_eq_right_iff.mpr fun h ↦ absurd h hik]
  rw [Matrix.infMul_eq_sum_range_of_row_bound (M := i + 1)
    (fun k hk ↦ by rw [hD2, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)])]
  by_cases hi2 : 2 ≤ i
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi2 h,
      sum_eq_single_of_mem (i - 2) (mem_range.mpr (by omega))
        (fun k _ hne ↦ by
          rw [hD2, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), zero_mul]),
      hD2, ite_eq_left_iff.mpr fun h ↦ absurd (by omega : i = i - 2 + 2) h]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi2, sum_eq_zero]
    intro k _
    rw [hD2, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), zero_mul]

/-- Semi-infinite shift polynomial operator `P(Λ) = ∑_{r=0}^{\deg P} c_r Λ^r` acting on
monomial vectors via `P(Λ) χ(x) = P(x) χ(x)` (`paper.tex:1257`). -/
def polyShiftOp (P : ℝ[X]) (i j : ℕ) : ℝ :=
  ∑ r ∈ range (P.natDegree + 1), P.coeff r * (Matrix.infShiftPow r : ℕ → ℕ → ℝ) i j

theorem polyShiftOp_def (P : ℝ[X]) :
    polyShiftOp P = fun i j ↦
      ∑ r ∈ range (P.natDegree + 1), P.coeff r * (Matrix.infShiftPow r : ℕ → ℕ → ℝ) i j := by
  rfl

@[simp] theorem polyShiftOp_apply (P : ℝ[X]) (i j : ℕ) :
    polyShiftOp P i j = if i ≤ j then P.coeff (j - i) else 0 := by
  rw [polyShiftOp_def]
  dsimp only
  by_cases hij : i ≤ j
  · have hite : (if i ≤ j then P.coeff (j - i) else 0) = P.coeff (j - i) :=
      ite_eq_left_iff.mpr fun h ↦ absurd hij h
    rw [hite]
    by_cases hdeg : j - i ≤ P.natDegree
    · rw [sum_eq_single_of_mem (j - i) (mem_range.mpr (by omega))
        (fun r _ hr ↦ by simp [Matrix.infShiftPow_apply, show i + r ≠ j by omega]),
        Matrix.infShiftPow_apply,
        ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : i + (j - i) = j) h),
        mul_one]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), sum_eq_zero]
      intro r hr
      rw [mem_range] at hr
      simp [Matrix.infShiftPow_apply, show i + r ≠ j by omega]
  · have hite : (if i ≤ j then P.coeff (j - i) else 0) = 0 :=
      ite_eq_right_iff.mpr fun h ↦ absurd h hij
    rw [hite]
    refine sum_eq_zero fun r _ ↦ ?_
    simp [Matrix.infShiftPow_apply, show i + r ≠ j by omega]

theorem polyShiftOp_isInfRowBounded (P : ℝ[X]) : Matrix.IsInfRowBounded (polyShiftOp P) := by
  intro i
  refine ⟨i + P.natDegree + 1, fun j hj ↦ ?_⟩
  rw [polyShiftOp_apply]
  split_ifs with hij
  · exact coeff_eq_zero_of_natDegree_lt (by omega)
  · rfl

theorem polyShiftOp_isInfColBounded (P : ℝ[X]) : Matrix.IsInfColBounded (polyShiftOp P) := by
  intro j
  refine ⟨j + 1, fun i hi ↦ ?_⟩
  rw [polyShiftOp_apply]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)

theorem sum_polyShiftOp_mul_pow (P : ℝ[X]) (j : ℕ) (x : ℝ) :
    ∑ m ∈ range (j + P.natDegree + 1), polyShiftOp P j m * x ^ m = P.eval x * x ^ j := by
  rw [show j + P.natDegree + 1 = j + (P.natDegree + 1) by omega,
    sum_range_add (fun m ↦ polyShiftOp P j m * x ^ m) j (P.natDegree + 1),
    sum_eq_zero (fun m hm ↦ ?_), zero_add]
  · conv_rhs => rw [P.as_sum_range]
    rw [← coe_evalRingHom, map_sum, sum_mul]
    refine sum_congr rfl fun r _ ↦ ?_
    have hite : (if j ≤ j + r then P.coeff (j + r - j) else 0) = P.coeff r := by
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.le_add_right j r) h), Nat.add_sub_cancel_left]
    simp only [polyShiftOp_apply, hite, coe_evalRingHom, eval_monomial]
    rw [pow_add]; ring
  · rw [mem_range] at hm
    have hite : (if j ≤ m then P.coeff (m - j) else 0) = 0 :=
      ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
    simp [polyShiftOp_apply, hite]

theorem sum_deriv_polyShiftOp_mul_pow (P : ℝ[X]) (j : ℕ) (x : ℝ) :
    ∑ m ∈ range (j + P.natDegree + 1),
        Matrix.infMul derivInfMatrix (polyShiftOp P) j m * x ^ m =
      P.eval x * (X ^ j : ℝ[X]).derivative.eval x := by
  simp_rw [derivInfMatrix_infMul_apply]
  cases j with
  | zero => simp
  | succ j' =>
    simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, mul_assoc]
    rw [← mul_sum, show j' + 1 + P.natDegree = (j' + P.natDegree) + 1 by omega,
      sum_range_succ, polyShiftOp_apply, ite_eq_left_iff.mpr (by omega),
      coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, add_zero,
      sum_polyShiftOp_mul_pow P j' x, derivative_X_pow]
    simp only [eval_mul, eval_C, eval_pow, eval_X, Nat.add_one_sub_one]; ring

theorem sum_derivSq_polyShiftOp_mul_pow (P : ℝ[X]) (j : ℕ) (x : ℝ) :
    ∑ m ∈ range (j + P.natDegree + 1),
        Matrix.infMul (Matrix.infMul derivInfMatrix derivInfMatrix) (polyShiftOp P) j m * x ^ m =
      P.eval x * (X ^ j : ℝ[X]).derivative.derivative.eval x := by
  simp_rw [derivInfMatrix_sq_infMul_apply]
  rcases j with _ | _ | j'
  · simp
  · simp
  · have hsub : j' + 1 + 1 - 2 = j' := by omega
    simp only [Nat.le_add_left, ↓reduceIte, hsub, mul_assoc]
    rw [← mul_sum, ← mul_sum, show j' + 1 + 1 + P.natDegree = (j' + P.natDegree) + 2 by omega,
      sum_range_succ, sum_range_succ,
      polyShiftOp_apply, ite_eq_left_iff.mpr (by omega),
      coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, add_zero,
      polyShiftOp_apply, ite_eq_left_iff.mpr (by omega),
      coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, add_zero,
      sum_polyShiftOp_mul_pow P j' x, derivative_X_pow, derivative_mul, derivative_C, zero_mul,
      zero_add, derivative_X_pow]
    simp only [eval_mul, eval_C, eval_pow, eval_X, Nat.add_one_sub_one, Nat.cast_add,
      Nat.cast_one]
    ring

theorem derivInfMul_polyShiftOp_apply (P : ℝ[X]) (i j : ℕ) :
    Matrix.infMul derivInfMatrix (polyShiftOp P) i j =
      if 1 ≤ i ∧ i - 1 ≤ j then (i : ℝ) * P.coeff (j - (i - 1)) else 0 := by
  rw [derivInfMatrix_infMul_apply, polyShiftOp_apply]
  split_ifs with h1 h2 h3 <;> simp_all

theorem p₂_natDegree_le (w : PearsonWeightData) : w.p₂.natDegree ≤ 2 := by
  rw [w.p₂_def]
  exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
    (max_le ((natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le 2).trans (by omega)))
      ((natDegree_C_mul_le _ _).trans (natDegree_X_le.trans (by omega)))))
    (by simp))

theorem p₂_deriv_add_p₁_natDegree_le (w : PearsonWeightData) :
    (w.p₂.derivative + w.p₁).natDegree ≤ 1 := by
  rw [w.p₂_derivative_add_p₁]
  exact (natDegree_add_le _ _).trans
    (max_le ((natDegree_C_mul_le _ _).trans (natDegree_X_le.trans (by omega))) (by simp))

/-- Entrywise moment matrix symmetry for a classical Pearson weight (`paper.tex:1264`):
`(D G_{γ+1})_{i, j} = -(G_γ (p₂'(Λ) + p_{1,γ}(Λ) + D p₂(Λ))ᵀ)_{i, j}`. -/
theorem classical_moment_matrix_symmetry_apply (w : PearsonWeightData)
    (hA' : w.A + 2 * w.a ≠ 0) (i j : ℕ) :
    Matrix.infMul derivInfMatrix (gramMatrix (w.shift hA').bilinearForm) i j =
      -Matrix.infMul (gramMatrix w.bilinearForm)
        (fun a b ↦
          polyShiftOp (w.p₂.derivative + w.p₁) b a +
            Matrix.infMul derivInfMatrix (polyShiftOp w.p₂) b a) i j := by
  let K : ℕ → ℕ → ℝ := fun b a ↦
    polyShiftOp (w.p₂.derivative + w.p₁) b a +
      Matrix.infMul derivInfMatrix (polyShiftOp w.p₂) b a
  let M := max (j + (w.p₂.derivative + w.p₁).natDegree + 1) (j + w.p₂.natDegree + 1)
  have hd1 := p₂_deriv_add_p₁_natDegree_le w
  have hd2 := p₂_natDegree_le w
  have hK_zero : ∀ m, M ≤ m → K j m = 0 := by
    intro m hm; dsimp only [K]
    rw [polyShiftOp_apply, derivInfMul_polyShiftOp_apply]
    split_ifs with h1 h2 h3
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : (w.p₂.derivative + w.p₁).natDegree < m - j),
        coeff_eq_zero_of_natDegree_lt (by omega : w.p₂.natDegree < m - (j - 1))]
      ring
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : (w.p₂.derivative + w.p₁).natDegree < m - j),
        add_zero]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : w.p₂.natDegree < m - (j - 1))]
      ring
    · ring
  have hrhs_sum : Matrix.infMul (gramMatrix w.bilinearForm) (fun a b ↦ K b a) i j =
      ∑ m ∈ range M, gramMatrix w.bilinearForm i m * K j m :=
    Matrix.infMul_eq_sum_range_of_col_bound (M := M) (fun m hm ↦ hK_zero m hm)
  have hrhs_int : ∑ m ∈ range M, gramMatrix w.bilinearForm i m * K j m =
      ∫ x : ℝ, (X ^ i : ℝ[X]).eval x *
        ((w.p₂.derivative + w.p₁).eval x * (X ^ j : ℝ[X]).eval x +
          w.p₂.eval x * (X ^ j : ℝ[X]).derivative.eval x) * w.u x := by
    have hpoly : ∀ x : ℝ, ∑ m ∈ range M, K j m * x ^ m =
        (w.p₂.derivative + w.p₁).eval x * (X ^ j : ℝ[X]).eval x +
          w.p₂.eval x * (X ^ j : ℝ[X]).derivative.eval x := by
      intro x; simp only [K, add_mul, sum_add_distrib]
      have hs1 : ∑ m ∈ range M, polyShiftOp (w.p₂.derivative + w.p₁) j m * x ^ m =
          (w.p₂.derivative + w.p₁).eval x * x ^ j := by
        rw [← sum_subset (range_mono (le_max_left _ _)) (fun m _ hm ↦ by
          rw [mem_range] at hm; rw [polyShiftOp_apply]
          split_ifs with hjm
          · rw [coeff_eq_zero_of_natDegree_lt
              (by omega : (w.p₂.derivative + w.p₁).natDegree < m - j), zero_mul]
          · ring)]
        exact sum_polyShiftOp_mul_pow _ j x
      have hs2 : ∑ m ∈ range M, Matrix.infMul derivInfMatrix (polyShiftOp w.p₂) j m * x ^ m =
          w.p₂.eval x * (X ^ j : ℝ[X]).derivative.eval x := by
        rw [← sum_subset (range_mono (le_max_right _ _)) (fun m _ hm ↦ by
          rw [mem_range] at hm; rw [derivInfMul_polyShiftOp_apply]
          split_ifs with hjm
          · rw [coeff_eq_zero_of_natDegree_lt (by omega : w.p₂.natDegree < m - (j - 1))]
            ring
          · ring)]
        exact sum_deriv_polyShiftOp_mul_pow w.p₂ j x
      rw [hs1, hs2, eval_pow, eval_X]
    have hint_sum : ∑ m ∈ range M, gramMatrix w.bilinearForm i m * K j m =
        ∑ m ∈ range M, ∫ x : ℝ, (X ^ i : ℝ[X]).eval x * (K j m * x ^ m) * w.u x := by
      refine sum_congr rfl fun m _ ↦ ?_
      rw [gramMatrix_apply, PearsonWeightData.bilinearForm_apply, mul_comm, ← integral_const_mul]
      congr 1 with x; simp only [eval_pow, eval_X]; ring
    rw [hint_sum, ← integral_finset_sum_of_mem]
    · congr 1 with x; rw [← sum_mul, ← mul_sum, hpoly x]
    · intro m _
      refine ((w.hintegrable (X ^ i) (X ^ m)).const_mul (K j m)).congr
        (Eventually.of_forall fun x ↦ ?_)
      simp only [eval_pow, eval_X]; ring
  have hlhs : Matrix.infMul derivInfMatrix (gramMatrix (w.shift hA').bilinearForm) i j =
      ∫ x : ℝ, w.p₂.eval x * (X ^ i : ℝ[X]).derivative.eval x * (X ^ j : ℝ[X]).eval x * w.u x := by
    rw [derivInfMatrix_infMul_apply]
    cases i with
    | zero => simp
    | succ i' =>
      simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, gramMatrix_apply,
        PearsonWeightData.bilinearForm_apply, derivative_X_pow, ← integral_const_mul]
      congr 1 with x
      rw [PearsonWeightData.shift_u]
      simp only [eval_mul, eval_C, eval_pow, eval_X]; ring
  rw [hlhs, hrhs_sum, hrhs_int]
  exact pearson_ibp_univ w (X ^ i) (X ^ j)

/-- Matrix form of the classical moment matrix symmetry (`paper.tex:1264`):
`D G_{γ+1} = -G_γ (p₂'(Λ) + p_{1,γ}(Λ) + D p₂(Λ))ᵀ`. -/
theorem classical_moment_matrix_symmetry (w : PearsonWeightData) (hA' : w.A + 2 * w.a ≠ 0) :
    Matrix.infMul derivInfMatrix (gramMatrix (w.shift hA').bilinearForm) =
      fun i j ↦ -Matrix.infMul (gramMatrix w.bilinearForm)
        (fun a b ↦
          polyShiftOp (w.p₂.derivative + w.p₁) b a +
            Matrix.infMul derivInfMatrix (polyShiftOp w.p₂) b a) i j := by
  ext i j
  exact classical_moment_matrix_symmetry_apply w hA' i j

end MomentMatrixSymmetry

/-! ### 3. Self-Adjoint Differential Operator & Gram Symmetry (`paper.tex:1280-1295`) -/

section ClassicalDiffOp

/-- Second-order Pearson differential operator `f ↦ p₂ f'' + (p₂' + p_{1,γ}) f'` on `ℝ[X]`
(`paper.tex:1283`). -/
def classicalDiffOp (w : PearsonWeightData) : ℝ[X] →ₗ[ℝ] ℝ[X] where
  toFun f := w.p₂ * f.derivative.derivative + (w.p₂.derivative + w.p₁) * f.derivative
  map_add' f g := by simp only [derivative_add]; ring
  map_smul' c f := by
    rw [derivative_smul, derivative_smul]
    simp only [smul_eq_C_mul, RingHom.id_apply]; ring

@[simp] theorem classicalDiffOp_apply (w : PearsonWeightData) (f : ℝ[X]) :
    classicalDiffOp w f =
      w.p₂ * f.derivative.derivative + (w.p₂.derivative + w.p₁) * f.derivative := by
  rfl

theorem classicalDiffOp_natDegree_le (w : PearsonWeightData) (f : ℝ[X]) :
    (classicalDiffOp w f).natDegree ≤ f.natDegree := by
  rw [classicalDiffOp_apply]
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · by_cases hf2 : f.derivative.derivative = 0
    · simp [hf2]
    · have h1 := natDegree_mul_le (p := w.p₂) (q := f.derivative.derivative)
      have h2 := p₂_natDegree_le w
      have h3 : f.derivative.natDegree ≠ 0 :=
        fun h0 ↦ hf2 (by rw [eq_C_of_natDegree_eq_zero h0, derivative_C])
      have h4 : f.natDegree ≠ 0 :=
        fun h0 ↦ h3 (by rw [eq_C_of_natDegree_eq_zero h0, derivative_C, natDegree_zero])
      have hd2 := natDegree_derivative_lt h3
      have hd1 := natDegree_derivative_lt h4
      omega
  · by_cases hf1 : f.derivative = 0
    · simp [hf1]
    · have h1 := natDegree_mul_le (p := w.p₂.derivative + w.p₁) (q := f.derivative)
      have h2 := p₂_deriv_add_p₁_natDegree_le w
      have h3 : f.natDegree ≠ 0 :=
        fun h0 ↦ hf1 (by rw [eq_C_of_natDegree_eq_zero h0, derivative_C])
      have hd1 := natDegree_derivative_lt h3
      omega

/-- Integration-by-parts identity `⟨L_γ f, h⟩_{u_γ} = -⟨p₂ f', h'⟩_{u_γ}` (`paper.tex:1283`). -/
theorem classicalDiffOp_bilinearForm_eq_neg (w : PearsonWeightData) (f h : ℝ[X]) :
    w.bilinearForm (classicalDiffOp w f) h =
      -w.bilinearForm (w.p₂ * f.derivative) h.derivative := by
  rw [classicalDiffOp_apply, map_add, LinearMap.add_apply,
    w.bilinearForm_p₂_deriv f.derivative h]
  have hcross : w.bilinearForm ((w.p₂.derivative + w.p₁) * f.derivative) h =
      w.bilinearForm f.derivative ((w.p₂.derivative + w.p₁) * h) := by
    simp only [PearsonWeightData.bilinearForm_apply]; congr 1 with x
    simp only [eval_mul]; ring
  have hsym : w.bilinearForm f.derivative (w.p₂ * h.derivative) =
      w.bilinearForm (w.p₂ * f.derivative) h.derivative := by
    simp only [PearsonWeightData.bilinearForm_apply]; congr 1 with x
    simp only [eval_mul]; ring
  rw [map_add, hcross, hsym]; ring

/-- Self-adjointness of `classicalDiffOp w` with respect to `w.bilinearForm`
(`paper.tex:1283-1285`). -/
theorem classicalDiffOp_selfAdjoint (w : PearsonWeightData) (f h : ℝ[X]) :
    w.bilinearForm (classicalDiffOp w f) h = w.bilinearForm f (classicalDiffOp w h) := by
  rw [classicalDiffOp_bilinearForm_eq_neg, w.bilinearForm_symm f (classicalDiffOp w h),
    classicalDiffOp_bilinearForm_eq_neg]
  simp only [PearsonWeightData.bilinearForm_apply]
  congr 2 with x; simp only [eval_mul]; ring

/-- Semi-infinite matrix `D^2 p₂(Λ) + D (p₂'(Λ) + p_{1,γ}(Λ))` representing `classicalDiffOp w`
in the monomial basis (`paper.tex:1293`). -/
def classicalDiffOpInfMatrix (w : PearsonWeightData) (i j : ℕ) : ℝ :=
  Matrix.infMul (Matrix.infMul derivInfMatrix derivInfMatrix) (polyShiftOp w.p₂) i j +
    Matrix.infMul derivInfMatrix (polyShiftOp (w.p₂.derivative + w.p₁)) i j

theorem classicalDiffOpInfMatrix_def (w : PearsonWeightData) :
    classicalDiffOpInfMatrix w = fun i j ↦
      Matrix.infMul (Matrix.infMul derivInfMatrix derivInfMatrix) (polyShiftOp w.p₂) i j +
        Matrix.infMul derivInfMatrix (polyShiftOp (w.p₂.derivative + w.p₁)) i j := by
  rfl

theorem classicalDiffOpInfMatrix_isInfLowerTriangular (w : PearsonWeightData) :
    Matrix.IsInfLowerTriangular (classicalDiffOpInfMatrix w) := by
  intro i j hij
  have hd2 := p₂_natDegree_le w
  have hd1 := p₂_deriv_add_p₁_natDegree_le w
  rw [classicalDiffOpInfMatrix_def]
  dsimp only
  rw [derivInfMatrix_sq_infMul_apply, derivInfMul_polyShiftOp_apply, polyShiftOp_apply]
  have ht1 : (if 2 ≤ i then
      (i : ℝ) * ((i - 1 : ℕ) : ℝ) * (if i - 2 ≤ j then w.p₂.coeff (j - (i - 2)) else 0)
      else 0) = 0 := by
    split_ifs with h1 h2
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : w.p₂.natDegree < j - (i - 2)), mul_zero]
    · exact mul_zero _
    · rfl
  have ht2 : (if 1 ≤ i ∧ i - 1 ≤ j then
      (i : ℝ) * (w.p₂.derivative + w.p₁).coeff (j - (i - 1)) else 0) = 0 := by
    split_ifs with h1
    · rw [coeff_eq_zero_of_natDegree_lt
        (by omega : (w.p₂.derivative + w.p₁).natDegree < j - (i - 1)), mul_zero]
    · rfl
  rw [ht1, ht2, add_zero]

theorem classicalDiffOpInfMatrix_isInfRowBounded (w : PearsonWeightData) :
    Matrix.IsInfRowBounded (classicalDiffOpInfMatrix w) :=
  fun i ↦ ⟨i + 1, fun j hj ↦ classicalDiffOpInfMatrix_isInfLowerTriangular w i j (by omega)⟩

/-- Diagonal entries `(N_γ)_{n, n} = n (A_γ + (n - 1) a)` of `classicalDiffOpInfMatrix w`
(`paper.tex:1304-1313`). -/
theorem classicalDiffOpInfMatrix_diag (w : PearsonWeightData) (n : ℕ) :
    classicalDiffOpInfMatrix w n n = (n : ℝ) * (w.A + ((n : ℝ) - 1) * w.a) := by
  rw [classicalDiffOpInfMatrix_def]
  dsimp only
  rw [derivInfMatrix_sq_infMul_apply, derivInfMul_polyShiftOp_apply, polyShiftOp_apply]
  have hp2 : w.p₂.coeff 2 = w.a := by
    rw [w.p₂_def]; simp
  have hp1 : (w.p₂.derivative + w.p₁).coeff 1 = w.A := by
    rw [w.p₂_derivative_add_p₁]; simp
  rcases n with _ | _ | n'
  · simp
  · rw [show (1 : ℕ) - 1 = 0 by omega]
    simp only [show ¬(2 ≤ 1) by omega, ↓reduceIte, zero_add,
      show 1 ≤ 1 ∧ 0 ≤ 1 by omega, true_and, show (1 : ℕ) - 0 = 1 by omega, hp1, Nat.cast_one,
      one_mul, sub_self, zero_mul, add_zero]
  · have h1 : n' + 1 + 1 - 2 = n' := by omega
    have h2 : n' + 1 + 1 - n' = 2 := by omega
    have h3 : n' + 1 + 1 - 1 = n' + 1 := by omega
    have h4 : n' + 1 + 1 - (n' + 1) = 1 := by omega
    simp only [show 2 ≤ n' + 1 + 1 by omega, ↓reduceIte, h1,
      show n' ≤ n' + 1 + 1 by omega, h2, hp2,
      show 1 ≤ n' + 1 + 1 ∧ n' + 1 ≤ n' + 1 + 1 by omega, true_and, h3, h4, hp1,
      Nat.cast_add, Nat.cast_one]
    ring

/-- Action of `classicalDiffOp w` on the monomial basis `X ^ i` via `classicalDiffOpInfMatrix w`
(`paper.tex:1293`). -/
theorem classicalDiffOp_eval_X_pow (w : PearsonWeightData) (i : ℕ) :
    classicalDiffOp w (X ^ i) =
      ∑ m ∈ range (i + 1), C (classicalDiffOpInfMatrix w i m) * X ^ m := by
  refine Polynomial.funext fun x ↦ ?_
  rw [classicalDiffOp_apply, eval_add, eval_mul, eval_mul, ← coe_evalRingHom, map_sum]
  simp only [coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X, classicalDiffOpInfMatrix_def,
    add_mul, sum_add_distrib]
  have hd2 := p₂_natDegree_le w
  have hd1 := p₂_deriv_add_p₁_natDegree_le w
  have hs1 : ∑ m ∈ range (i + 1),
      Matrix.infMul (Matrix.infMul derivInfMatrix derivInfMatrix) (polyShiftOp w.p₂) i m *
        x ^ m =
      w.p₂.eval x * (X ^ i : ℝ[X]).derivative.derivative.eval x := by
    rw [sum_subset (range_mono (by omega : i + 1 ≤ i + w.p₂.natDegree + 1)) (fun m hm hnot ↦ by
      rw [mem_range] at hm hnot
      rw [derivInfMatrix_sq_infMul_apply, polyShiftOp_apply]
      split_ifs with h1 h2
      · rw [coeff_eq_zero_of_natDegree_lt (by omega : w.p₂.natDegree < m - (i - 2)), mul_zero,
          zero_mul]
      · ring
      · ring)]
    exact sum_derivSq_polyShiftOp_mul_pow w.p₂ i x
  have hs2 : ∑ m ∈ range (i + 1),
      Matrix.infMul derivInfMatrix (polyShiftOp (w.p₂.derivative + w.p₁)) i m * x ^ m =
      (w.p₂.derivative + w.p₁).eval x * (X ^ i : ℝ[X]).derivative.eval x := by
    rw [sum_subset
      (range_mono (by omega : i + 1 ≤ i + (w.p₂.derivative + w.p₁).natDegree + 1))
      (fun m hm hnot ↦ by
        rw [mem_range] at hm hnot
        rw [derivInfMul_polyShiftOp_apply]
        split_ifs with h1
        · rw [coeff_eq_zero_of_natDegree_lt
            (by omega : (w.p₂.derivative + w.p₁).natDegree < m - (i - 1)), mul_zero, zero_mul]
        · ring)]
    exact sum_deriv_polyShiftOp_mul_pow (w.p₂.derivative + w.p₁) i x
  rw [hs1, hs2]

/-- Semi-infinite matrix symmetry of `classicalDiffOp w` and the Gram matrix (`paper.tex:1293`):
`[D²(a Λ² + b Λ + c) + D(A_γ Λ + B_γ)] G_γ = G_γ [D²(a Λ² + b Λ + c) + D(A_γ Λ + B_γ)]ᵀ`. -/
theorem classicalDiffOp_gram_symmetry (w : PearsonWeightData) :
    Matrix.infMul (classicalDiffOpInfMatrix w) (gramMatrix w.bilinearForm) =
      Matrix.infMul (gramMatrix w.bilinearForm)
        (fun i j ↦ classicalDiffOpInfMatrix w j i) := by
  ext i j
  rw [Matrix.infMul_eq_sum_range_of_row_bound (M := i + 1)
    (fun k hk ↦ classicalDiffOpInfMatrix_isInfLowerTriangular w i k (by omega)),
    Matrix.infMul_eq_sum_range_of_col_bound (M := j + 1)
    (fun k hk ↦ classicalDiffOpInfMatrix_isInfLowerTriangular w j k (by omega))]
  have hlhs : ∑ k ∈ range (i + 1),
      classicalDiffOpInfMatrix w i k * gramMatrix w.bilinearForm k j =
      w.bilinearForm (classicalDiffOp w (X ^ i)) (X ^ j) := by
    rw [classicalDiffOp_eval_X_pow, map_sum, LinearMap.sum_apply]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [← smul_eq_C_mul, map_smul, LinearMap.smul_apply, smul_eq_mul, gramMatrix_apply]
  have hrhs : ∑ k ∈ range (j + 1),
      gramMatrix w.bilinearForm i k * classicalDiffOpInfMatrix w j k =
      w.bilinearForm (X ^ i) (classicalDiffOp w (X ^ j)) := by
    rw [classicalDiffOp_eval_X_pow, map_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [← smul_eq_C_mul, map_smul, smul_eq_mul, gramMatrix_apply, mul_comm]
  rw [hlhs, hrhs]
  exact classicalDiffOp_selfAdjoint w (X ^ i) (X ^ j)

end ClassicalDiffOp

end Papers.arxiv_1907_04280

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. B. Scott, Eric Mjolsness, "Novel
   diffusion-derived distance measures for graphs", arXiv:1909.04203 (v1),
   https://arxiv.org/abs/1909.04203. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.BundledFun
public import Papers.arxiv_1909_04203.Defs
public import Papers.arxiv_1909_04203.ProlongationConstraints
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Diffusion-Derived Distance Measures for Graphs: Metric Properties

Metric properties, infimum attainment, boundedness, Hammond diffusion distance comparison,
self-vanishing, symmetry, and fixed-`α = 1` triangle inequalities for C. B. Scott and E. Mjolsness,
*Novel diffusion-derived distance measures for graphs* (`arXiv:1909.04203v1`, `GDWEC.tex`), built
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* Boundedness, attainment, Hammond comparison & self-vanishing (`GDWEC.tex:246`, `378-406`,
  `484`, `936-939`): `frobenius_norm_sq_lapExpKernel_le`, `frobenius_norm_sq_mul_lapExpKernel_le`,
  `expDiffDistSq_le_expDiffDistAtAlpha`, `expDiffDistSq_le_sSup_expDiffObj`,
  `expDiffDistAtAlpha_one_le_hammondDiffDistSq`, `bddAbove_expDiffDistAtTime_range`,
  `bddAbove_regExpDiffDistAtTime_range`, `exists_isMinOn_linearDiffObj_isOrthoProlongation`,
  `exists_isMinOn_expDiffObj_isOrthoProlongation`, `linearDiffDistAtAlpha_one_self`,
  `linearDiffDist_self`, `expDiffDistAtTimeAlpha_one_self`, `expDiffDistAtAlpha_one_self`,
  `expDiffDist_self`.
* Fixed-`α = 1` triangle inequalities & pseudometrics (`GDWEC.tex:466-505`, `540-609`):
  `linearDiffDistAtAlpha_one_triangle`, `expDiffDistAtTimeAlpha_one_triangle`,
  `expDiffDistAtAlpha_one_triangle`, `isPseudometric_linearDiffDistAtAlpha_one_isOrthoProlongation`,
  `isPseudometric_linearDiffDistAtAlpha_one_isSparseProlongation`,
  `isPremetric_linearDiffDist_isOrthoProlongation`, `isPremetric_expDiffDist_isOrthoProlongation`,
  `isPseudometric_expDiffDistAtAlpha_one_isOrthoProlongation`,
  `isPseudometric_expDiffDistAtAlpha_one_isSparseProlongation`,
  `linearDiffAtAlphaOnePseudoMetric`, `expDiffAtAlphaOnePseudoMetric`.
-/

public section

open scoped Matrix.Norms.Frobenius

namespace Papers.arxiv_1909_04203

/-! ### 1. Boundedness, Non-Negativity, Attainment, and Self-Vanishing (`GDWEC.tex:378-406`) -/

section BoundednessAndNonneg

private theorem frobenius_norm_sq_unitary_conj {V : Type*} [Fintype V] [DecidableEq V]
    {U : Matrix V V ℝ} (hU : star U * U = 1) (D : Matrix V V ℝ) : ‖U * D * star U‖ ^ 2 =
      ‖D‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_trace_transpose_mul, frobenius_norm_sq_eq_trace_transpose_mul]
  have hUt : U.transpose = star U := by ext i j; simp [Matrix.star_apply]
  have hst : (star U).transpose = U := by ext i j; simp [Matrix.star_apply]
  calc ((U * D * star U).transpose * (U * D * star U)).trace
      = (U * (D.transpose * (star U * U) * D) * star U).trace := by
          simp only [Matrix.transpose_mul, hUt, hst, Matrix.mul_assoc]
    _ = (U * (D.transpose * D) * star U).trace := by rw [hU, Matrix.mul_one]
    _ = (star U * U * (D.transpose * D)).trace := by rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    _ = (D.transpose * D).trace := by rw [hU, Matrix.one_mul]

/-- For `t ≥ 0`, every eigenvalue of `lapExpKernel G t` lies in `(0, 1]`, so its Frobenius
norm squared is at most `Fintype.card V` (`GDWEC.tex:378-406`). -/
theorem frobenius_norm_sq_lapExpKernel_le
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℝ} (ht : 0 ≤ t) :
    ‖lapExpKernel G t‖ ^ 2 ≤ (Fintype.card V : ℝ) := by
  have hL_herm := SimpleGraph.isHermitian_lapMatrix (G := G) (R := ℝ)
  have hL_psd := SimpleGraph.posSemidef_lapMatrix (G := G) (R := ℝ)
  let U : Matrix V V ℝ := (hL_herm.eigenvectorUnitary : Matrix V V ℝ)
  let lam : V → ℝ := hL_herm.eigenvalues
  have hU_mul_star : U * star U = 1 := Unitary.coe_mul_star_self hL_herm.eigenvectorUnitary
  have hU_star_mul : star U * U = 1 := Unitary.coe_star_mul_self hL_herm.eigenvectorUnitary
  have hL_diag : G.lapMatrix ℝ = U * Matrix.diagonal lam * star U := by
    simpa [U, lam, Unitary.conjStarAlgAut_star_apply] using hL_herm.spectral_theorem
  have hsmul : t • paperLaplacian G = U * Matrix.diagonal (fun i ↦ -(t * lam i)) * U⁻¹ := by
    rw [Matrix.inv_eq_right_inv hU_mul_star, paperLaplacian_def, hL_diag]
    have hdiag : -(t • Matrix.diagonal lam) = Matrix.diagonal (fun i ↦ -(t * lam i)) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [smul_neg, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.neg_mul, ← Matrix.mul_neg, hdiag]
  have hexp : lapExpKernel G t =
      U * Matrix.diagonal (fun i ↦ Real.exp (-(t * lam i))) * star U := by
    rw [lapExpKernel_def, hsmul,
      Matrix.exp_conj U _ ⟨⟨U, star U, hU_mul_star, hU_star_mul⟩, rfl⟩,
      Matrix.exp_diagonal, Matrix.inv_eq_right_inv hU_mul_star]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Real.exp_eq_exp_ℝ]
      exact NormedSpace.map_exp (Pi.evalRingHom (fun _ : V ↦ ℝ) i) (continuous_apply i) _
    · simp [Matrix.diagonal_apply_ne _ hij]
  rw [hexp, frobenius_norm_sq_unitary_conj hU_star_mul, ← real_inner_self_eq_norm_sq,
    Matrix.frobenius_real_inner_eq_sum_mul]
  calc ∑ i : V, ∑ j : V,
        Matrix.diagonal (fun k ↦ Real.exp (-(t * lam k))) i j *
          Matrix.diagonal (fun k ↦ Real.exp (-(t * lam k))) i j
      = ∑ i : V, (Real.exp (-(t * lam i))) ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.sum_eq_single i]
          · simp [sq]
          · intro j _ hj; simp [Matrix.diagonal_apply_ne _ hj.symm]
          · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    _ ≤ ∑ _i : V, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
        have heig : 0 ≤ lam i := Matrix.PosSemidef.eigenvalues_nonneg hL_psd i
        have hexp_le : Real.exp (-(t * lam i)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        have hexp_nn : 0 ≤ Real.exp (-(t * lam i)) := Real.exp_nonneg _
        nlinarith
    _ = (Fintype.card V : ℝ) := by simp

/-- Squared Frobenius norm bound for `P * lapExpKernel G₁ t` and `lapExpKernel G₂ t * P`
when `t ≥ 0` and `P` is column-orthonormal (`GDWEC.tex:378-406`). -/
theorem frobenius_norm_sq_mul_lapExpKernel_le
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {P : Matrix V₂ V₁ ℝ} (hP : IsOrthoProlongation P) {t : ℝ} (ht : 0 ≤ t) :
    ‖P * lapExpKernel G₁ t‖ ^ 2 ≤ (Fintype.card V₁ : ℝ) ∧
      ‖lapExpKernel G₂ t * P‖ ^ 2 ≤ (Fintype.card V₂ : ℝ) :=
  ⟨(frobenius_norm_sq_mul_left_of_isOrthoProlongation hP (lapExpKernel G₁ t)).symm ▸
      frobenius_norm_sq_lapExpKernel_le G₁ ht,
    (frobenius_norm_sq_mul_right_of_isOrthoProlongation hP (lapExpKernel G₂ t)).trans
      (frobenius_norm_sq_lapExpKernel_le G₂ ht)⟩

/-- At `t = 0`, the exponential diffusion objective vanishes for every prolongation matrix `P`
and time-dilation factor `α` (`GDWEC.tex:388-392`). -/
@[simp] theorem expDiffObj_zero_time
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (α : ℝ) (P : Matrix V₂ V₁ ℝ) : expDiffObj G₁ G₂ 0 α P = 0 := by
  rw [expDiffObj_def, zero_div, mul_zero, lapExpKernel_zero, lapExpKernel_zero,
    Matrix.mul_one, Matrix.one_mul, sub_self, norm_zero, sq, mul_zero]

/-- `expDiffDistAtTimeAlpha` is non-negative. -/
theorem expDiffDistAtTimeAlpha_nonneg {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (C : Matrix V₂ V₁ ℝ → Prop)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (t α : ℝ) : 0 ≤ expDiffDistAtTimeAlpha C G₁ G₂ t α :=
  (expDiffDistAtTimeAlpha_def C G₁ G₂ t α).symm ▸
    Real.sInf_nonneg fun _ ⟨P, _, hr⟩ ↦ hr ▸ expDiffObj_nonneg G₁ G₂ t α P

/-- `expDiffDistAtTime` is non-negative. -/
theorem expDiffDistAtTime_nonneg {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (C : Matrix V₂ V₁ ℝ → Prop)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (t : ℝ) : 0 ≤ expDiffDistAtTime C G₁ G₂ t :=
  (expDiffDistAtTime_def C G₁ G₂ t).symm ▸
    Real.sInf_nonneg fun _ ⟨α, _, hr⟩ ↦ hr ▸ expDiffDistAtTimeAlpha_nonneg C G₁ G₂ t α

/-- `expDiffDistAtAlpha` is non-negative. -/
theorem expDiffDistAtAlpha_nonneg {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (C : Matrix V₂ V₁ ℝ → Prop)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (α : ℝ) : 0 ≤ expDiffDistAtAlpha C G₁ G₂ α :=
  (expDiffDistAtAlpha_def C G₁ G₂ α).symm ▸
    Real.sSup_nonneg fun _ ⟨t, _, hr⟩ ↦ hr ▸ expDiffDistAtTimeAlpha_nonneg C G₁ G₂ t α

/-- `expDiffDistSq` is non-negative (`GDWEC.tex:343`). -/
theorem expDiffDistSq_nonneg {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (C : Matrix V₂ V₁ ℝ → Prop)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    0 ≤ expDiffDistSq C G₁ G₂ :=
  (expDiffDistSq_def C G₁ G₂).symm ▸
    Real.sSup_nonneg fun _ ⟨t, _, hr⟩ ↦ hr ▸ expDiffDistAtTime_nonneg C G₁ G₂ t

/-- `expDiffDist` is non-negative. -/
theorem expDiffDist_nonneg {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (C : Matrix V₂ V₁ ℝ → Prop)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    0 ≤ expDiffDist C G₁ G₂ := (expDiffDist_def C G₁ G₂).symm ▸ Real.sqrt_nonneg _

/-- `linearDiffDistAtAlpha` is non-negative. -/
theorem linearDiffDistAtAlpha_nonneg {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (C : Matrix V₂ V₁ ℝ → Prop)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (α : ℝ) : 0 ≤ linearDiffDistAtAlpha C G₁ G₂ α :=
  (linearDiffDistAtAlpha_def C G₁ G₂ α).symm ▸
    Real.sInf_nonneg fun _ ⟨P, _, hr⟩ ↦ hr ▸ linearDiffObj_nonneg G₁ G₂ α P

/-- `linearDiffDistSq` is non-negative. -/
theorem linearDiffDistSq_nonneg {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (C : Matrix V₂ V₁ ℝ → Prop)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    0 ≤ linearDiffDistSq C G₁ G₂ :=
  (linearDiffDistSq_def C G₁ G₂).symm ▸
    Real.sInf_nonneg fun _ ⟨α, _, hr⟩ ↦ hr ▸ linearDiffDistAtAlpha_nonneg C G₁ G₂ α

/-- `linearDiffDist` is non-negative. -/
theorem linearDiffDist_nonneg {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (C : Matrix V₂ V₁ ℝ → Prop)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    0 ≤ linearDiffDist C G₁ G₂ := (linearDiffDist_def C G₁ G₂).symm ▸ Real.sqrt_nonneg _

/-- `tsgddObj` is non-negative. -/
theorem tsgddObj_nonneg {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (r : ℝ) (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (P : Matrix V₂ V₁ ℝ) :
    0 ≤ tsgddObj r G₁ G₂ P :=
  (tsgddObj_def r G₁ G₂ P).symm ▸
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (linearDiffObj_nonneg G₁ G₂ _ P)

/-- `tsgddSq` is non-negative. -/
theorem tsgddSq_nonneg {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (C : Matrix V₂ V₁ ℝ → Prop) (r : ℝ)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    0 ≤ tsgddSq C r G₁ G₂ :=
  (tsgddSq_def C r G₁ G₂).symm ▸
    Real.sInf_nonneg fun _ ⟨P, _, hv⟩ ↦ hv ▸ tsgddObj_nonneg r G₁ G₂ P

/-- `tsgdd` is non-negative. -/
theorem tsgdd_nonneg {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (C : Matrix V₂ V₁ ℝ → Prop) (r : ℝ)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    0 ≤ tsgdd C r G₁ G₂ := (tsgdd_def C r G₁ G₂).symm ▸ Real.sqrt_nonneg _

/-- `regExpDiffObj` is non-negative. -/
theorem regExpDiffObj_nonneg {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (t α : ℝ) (P : Matrix V₂ V₁ ℝ) :
    0 ≤ regExpDiffObj G₁ G₂ t α P := by rw [regExpDiffObj_def]; positivity

/-- `regExpDiffDistAtTime` is non-negative. -/
theorem regExpDiffDistAtTime_nonneg {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (C : Matrix V₂ V₁ ℝ → Prop)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (t : ℝ) : 0 ≤ regExpDiffDistAtTime C G₁ G₂ t :=
  (regExpDiffDistAtTime_def C G₁ G₂ t).symm ▸
    Real.sInf_nonneg fun _ ⟨P, α, _, _, hr⟩ ↦ hr ▸ regExpDiffObj_nonneg G₁ G₂ t α P

/-- `regExpDiffDist` is non-negative (`GDWEC.tex:1461`). -/
theorem regExpDiffDist_nonneg {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (C : Matrix V₂ V₁ ℝ → Prop)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    0 ≤ regExpDiffDist C G₁ G₂ :=
  (regExpDiffDist_def C G₁ G₂).symm ▸
    Real.sSup_nonneg fun _ ⟨t, _, hr⟩ ↦ hr ▸ regExpDiffDistAtTime_nonneg C G₁ G₂ t

private theorem norm_expDiff_sub_le_sqrt_card_add
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {P : Matrix V₂ V₁ ℝ} (hP : IsOrthoProlongation P) {t α : ℝ} (ht : 0 ≤ t) (hα : 0 < α) :
    ‖P * lapExpKernel G₁ (t / α) - lapExpKernel G₂ (α * t) * P‖ ≤
      Real.sqrt (Fintype.card V₁) + Real.sqrt (Fintype.card V₂) :=
  (norm_sub_le _ _).trans (add_le_add
    ((Real.le_sqrt (norm_nonneg _) (Nat.cast_nonneg _)).mpr
      (frobenius_norm_sq_mul_lapExpKernel_le G₁ G₂ hP (div_nonneg ht hα.le)).1)
    ((Real.le_sqrt (norm_nonneg _) (Nat.cast_nonneg _)).mpr
      (frobenius_norm_sq_mul_lapExpKernel_le G₁ G₂ hP (mul_nonneg hα.le ht)).2))

private theorem bddAbove_expDiffObj_range
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {α : ℝ} (hα : 0 < α) (P : Matrix V₂ V₁ ℝ) :
    BddAbove {r : ℝ | ∃ t : ℝ, 0 < t ∧ r = expDiffObj G₁ G₂ t α P} := by
  refine ⟨(‖P‖ * Real.sqrt (Fintype.card V₁) + Real.sqrt (Fintype.card V₂) * ‖P‖) ^ 2, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have h₁ : ‖lapExpKernel G₁ (t / α)‖ ≤ Real.sqrt (Fintype.card V₁) :=
    (Real.le_sqrt (norm_nonneg _) (Nat.cast_nonneg _)).mpr
      (frobenius_norm_sq_lapExpKernel_le G₁ (div_nonneg ht.le hα.le))
  have h₂ : ‖lapExpKernel G₂ (α * t)‖ ≤ Real.sqrt (Fintype.card V₂) :=
    (Real.le_sqrt (norm_nonneg _) (Nat.cast_nonneg _)).mpr
      (frobenius_norm_sq_lapExpKernel_le G₂ (mul_nonneg hα.le ht.le))
  rw [expDiffObj_def]
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ((add_le_add
    (Matrix.frobenius_norm_mul _ _) (Matrix.frobenius_norm_mul _ _)).trans (add_le_add
    (mul_le_mul_of_nonneg_left h₁ (norm_nonneg P))
    (mul_le_mul_of_nonneg_right h₂ (norm_nonneg P))))) 2

/-- Uniform upper bound `(√|V₁| + √|V₂|)^2` on `expDiffDistAtTimeAlpha C G₁ G₂ t α` for
`0 ≤ t` and `0 < α` whenever `C` implies column-orthonormality (`GDWEC.tex:380-406`). -/
theorem expDiffDistAtTimeAlpha_le_sq_add_sqrt_card
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    {C : Matrix V₂ V₁ ℝ → Prop} (hOrtho : ∀ {P : Matrix V₂ V₁ ℝ}, C P → IsOrthoProlongation P)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {t α : ℝ} (ht : 0 ≤ t) (hα : 0 < α) :
    expDiffDistAtTimeAlpha C G₁ G₂ t α ≤
      (Real.sqrt (Fintype.card V₁) + Real.sqrt (Fintype.card V₂)) ^ 2 := by
  rw [expDiffDistAtTimeAlpha_def]
  let S := {r : ℝ | ∃ P : Matrix V₂ V₁ ℝ, C P ∧ r = expDiffObj G₁ G₂ t α P}
  change sInf S ≤ (Real.sqrt (Fintype.card V₁) + Real.sqrt (Fintype.card V₂)) ^ 2
  rcases S.eq_empty_or_nonempty with hemp | ⟨_, P, hCP, rfl⟩
  · rw [hemp, Real.sInf_empty]; positivity
  · have hbdd : BddBelow S := ⟨0, fun _ ⟨Q, _, hr⟩ ↦ hr ▸ expDiffObj_nonneg G₁ G₂ t α Q⟩
    refine le_trans (csInf_le hbdd ⟨P, hCP, rfl⟩) ?_
    rw [expDiffObj_def]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (norm_expDiff_sub_le_sqrt_card_add G₁ G₂ (hOrtho hCP) ht hα) 2

/-- Uniform upper bound `(√|V₁| + √|V₂|)^2` on `expDiffDistAtTime C G₁ G₂ t` for `0 ≤ t`
whenever `C` implies column-orthonormality (`GDWEC.tex:380-406`). -/
theorem expDiffDistAtTime_le_sq_add_sqrt_card
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    {C : Matrix V₂ V₁ ℝ → Prop} (hOrtho : ∀ {P : Matrix V₂ V₁ ℝ}, C P → IsOrthoProlongation P)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {t : ℝ} (ht : 0 ≤ t) :
    expDiffDistAtTime C G₁ G₂ t ≤
      (Real.sqrt (Fintype.card V₁) + Real.sqrt (Fintype.card V₂)) ^ 2 := by
  rw [expDiffDistAtTime_def]
  have hbdd : BddBelow {r : ℝ | ∃ α : ℝ, 0 < α ∧ r = expDiffDistAtTimeAlpha C G₁ G₂ t α} :=
    ⟨0, fun _ ⟨α, _, hr⟩ ↦ hr ▸ expDiffDistAtTimeAlpha_nonneg C G₁ G₂ t α⟩
  exact le_trans (csInf_le hbdd ⟨1, zero_lt_one, rfl⟩)
    (expDiffDistAtTimeAlpha_le_sq_add_sqrt_card hOrtho G₁ G₂ ht zero_lt_one)

/-- At fixed `α > 0`, `{r | ∃ t > 0, r = expDiffDistAtTimeAlpha C G₁ G₂ t α}` is bounded above
whenever `C` implies column-orthonormality. -/
theorem bddAbove_expDiffDistAtTimeAlpha_range
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    {C : Matrix V₂ V₁ ℝ → Prop} (hOrtho : ∀ {P : Matrix V₂ V₁ ℝ}, C P → IsOrthoProlongation P)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {α : ℝ} (hα : 0 < α) :
    BddAbove {r : ℝ | ∃ t : ℝ, 0 < t ∧ r = expDiffDistAtTimeAlpha C G₁ G₂ t α} :=
  ⟨(Real.sqrt (Fintype.card V₁) + Real.sqrt (Fintype.card V₂)) ^ 2,
    fun _ ⟨_, ht, hr⟩ ↦ hr ▸ expDiffDistAtTimeAlpha_le_sq_add_sqrt_card hOrtho G₁ G₂ ht.le hα⟩

/-- The set `{r | ∃ t > 0, r = expDiffDistAtTime C G₁ G₂ t}` is bounded above whenever `C`
implies column-orthonormality (`GDWEC.tex:378-406`). -/
theorem bddAbove_expDiffDistAtTime_range
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    {C : Matrix V₂ V₁ ℝ → Prop} (hOrtho : ∀ {P : Matrix V₂ V₁ ℝ}, C P → IsOrthoProlongation P)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    BddAbove {r : ℝ | ∃ t : ℝ, 0 < t ∧ r = expDiffDistAtTime C G₁ G₂ t} :=
  ⟨(Real.sqrt (Fintype.card V₁) + Real.sqrt (Fintype.card V₂)) ^ 2,
    fun _ ⟨_, ht, hr⟩ ↦ hr ▸ expDiffDistAtTime_le_sq_add_sqrt_card hOrtho G₁ G₂ ht.le⟩

/-- Uniform upper bound `√|V₁| + √|V₂|` on `regExpDiffDistAtTime C G₁ G₂ t` for `0 ≤ t`
whenever `C` implies column-orthonormality (`GDWEC.tex:1461-1480`). -/
theorem regExpDiffDistAtTime_le_add_sqrt_card
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    {C : Matrix V₂ V₁ ℝ → Prop} (hOrtho : ∀ {P : Matrix V₂ V₁ ℝ}, C P → IsOrthoProlongation P)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {t : ℝ} (ht : 0 ≤ t) :
    regExpDiffDistAtTime C G₁ G₂ t ≤
      Real.sqrt (Fintype.card V₁) + Real.sqrt (Fintype.card V₂) := by
  rw [regExpDiffDistAtTime_def]
  let S := {r : ℝ | ∃ (P : Matrix V₂ V₁ ℝ) (α : ℝ), C P ∧ 0 < α ∧ r = regExpDiffObj G₁ G₂ t α P}
  change sInf S ≤ Real.sqrt (Fintype.card V₁) + Real.sqrt (Fintype.card V₂)
  rcases S.eq_empty_or_nonempty with hemp | ⟨_, P, _, hCP, _, _⟩
  · rw [hemp, Real.sInf_empty]; positivity
  · have hbdd : BddBelow S := ⟨0, fun _ ⟨Q, α, _, _, hr⟩ ↦ hr ▸ regExpDiffObj_nonneg G₁ G₂ t α Q⟩
    refine le_trans (csInf_le hbdd ⟨P, 1, hCP, zero_lt_one, rfl⟩) ?_
    simp only [regExpDiffObj_def, div_one, mul_one, sub_self, norm_zero, add_zero]
    have hle := norm_expDiff_sub_le_sqrt_card_add G₁ G₂ (hOrtho hCP) ht zero_lt_one
    rwa [div_one, one_mul] at hle

/-- The set `{r | ∃ t ≥ 0, r = regExpDiffDistAtTime C G₁ G₂ t}` is bounded above whenever `C`
implies column-orthonormality (`GDWEC.tex:1461`). -/
theorem bddAbove_regExpDiffDistAtTime_range
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    {C : Matrix V₂ V₁ ℝ → Prop} (hOrtho : ∀ {P : Matrix V₂ V₁ ℝ}, C P → IsOrthoProlongation P)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    BddAbove {r : ℝ | ∃ t : ℝ, 0 ≤ t ∧ r = regExpDiffDistAtTime C G₁ G₂ t} :=
  ⟨Real.sqrt (Fintype.card V₁) + Real.sqrt (Fintype.card V₂),
    fun _ ⟨_, ht, hr⟩ ↦ hr ▸ regExpDiffDistAtTime_le_add_sqrt_card hOrtho G₁ G₂ ht⟩

/-- For any fixed `α > 0`, `expDiffDistSq C G₁ G₂ ≤ expDiffDistAtAlpha C G₁ G₂ α`
(`GDWEC.tex:380-386`). -/
theorem expDiffDistSq_le_expDiffDistAtAlpha
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (C : Matrix V₂ V₁ ℝ → Prop)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {α : ℝ} (hα : 0 < α) :
    expDiffDistSq C G₁ G₂ ≤ expDiffDistAtAlpha C G₁ G₂ α := by
  have hbdd_α : BddAbove {r : ℝ | ∃ t : ℝ, 0 < t ∧ r = expDiffDistAtTimeAlpha C G₁ G₂ t α} := by
    by_cases hC : ∃ P₀ : Matrix V₂ V₁ ℝ, C P₀
    · obtain ⟨P₀, hP₀⟩ := hC
      obtain ⟨u, hu⟩ := bddAbove_expDiffObj_range G₁ G₂ hα P₀
      refine ⟨u, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      rw [expDiffDistAtTimeAlpha_def]
      have hmem : expDiffObj G₁ G₂ t α P₀ ∈
          {r : ℝ | ∃ P : Matrix V₂ V₁ ℝ, C P ∧ r = expDiffObj G₁ G₂ t α P} := ⟨P₀, hP₀, rfl⟩
      exact le_trans
        (csInf_le ⟨0, fun _ ⟨Q, _, hr'⟩ ↦ hr' ▸ expDiffObj_nonneg G₁ G₂ t α Q⟩ hmem)
        (hu ⟨t, ht, rfl⟩)
    · refine ⟨0, ?_⟩
      rintro _ ⟨t, _, rfl⟩
      rw [expDiffDistAtTimeAlpha_def, show {r : ℝ | ∃ P : Matrix V₂ V₁ ℝ, C P ∧
        r = expDiffObj G₁ G₂ t α P} = ∅ from Set.eq_empty_iff_forall_notMem.mpr
        fun _ ⟨P, hP, _⟩ ↦ hC ⟨P, hP⟩, Real.sInf_empty]
  rw [expDiffDistSq_def, expDiffDistAtAlpha_def]
  refine csSup_le ⟨expDiffDistAtTime C G₁ G₂ 1, 1, zero_lt_one, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  have hle_t : expDiffDistAtTime C G₁ G₂ t ≤ expDiffDistAtTimeAlpha C G₁ G₂ t α := by
    rw [expDiffDistAtTime_def]
    have hmem : expDiffDistAtTimeAlpha C G₁ G₂ t α ∈
        {r : ℝ | ∃ α' : ℝ, 0 < α' ∧ r = expDiffDistAtTimeAlpha C G₁ G₂ t α'} := ⟨α, hα, rfl⟩
    exact csInf_le ⟨0, fun _ ⟨α', _, hr⟩ ↦ hr ▸ expDiffDistAtTimeAlpha_nonneg C G₁ G₂ t α'⟩ hmem
  exact hle_t.trans (le_csSup hbdd_α ⟨t, ht, rfl⟩)

/-- Upper bound on `D^2(G₁, G₂)` by fixing any admissible prolongation matrix `P` (`C P`) and any
positive time-dilation parameter `α > 0` (`eqn:D_limit_1`, `GDWEC.tex:380-385`). -/
theorem expDiffDistSq_le_sSup_expDiffObj
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (C : Matrix V₂ V₁ ℝ → Prop)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {α : ℝ} (hα : 0 < α) {P : Matrix V₂ V₁ ℝ} (hP : C P) :
    expDiffDistSq C G₁ G₂ ≤ sSup {r : ℝ | ∃ t : ℝ, 0 < t ∧ r = expDiffObj G₁ G₂ t α P} := by
  have hbdd_P := bddAbove_expDiffObj_range G₁ G₂ hα P
  refine (expDiffDistSq_le_expDiffDistAtAlpha C G₁ G₂ hα).trans ?_
  rw [expDiffDistAtAlpha_def]
  refine csSup_le ⟨expDiffDistAtTimeAlpha C G₁ G₂ 1 α, 1, zero_lt_one, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  rw [expDiffDistAtTimeAlpha_def]
  have hmem : expDiffObj G₁ G₂ t α P ∈
      {r : ℝ | ∃ Q : Matrix V₂ V₁ ℝ, C Q ∧ r = expDiffObj G₁ G₂ t α Q} := ⟨P, hP, rfl⟩
  exact le_trans
    (csInf_le ⟨0, fun _ ⟨Q, _, hr⟩ ↦ hr ▸ expDiffObj_nonneg G₁ G₂ t α Q⟩ hmem)
    (le_csSup hbdd_P ⟨t, ht, rfl⟩)

/-- For equal-sized graphs over `V` and any constraint `C` admitting the identity matrix `1`, the
fixed-`α = 1` squared diffusion distance is bounded above by the Hammond et al. (2013) squared
diffusion distance (`GDWEC.tex:246`, `484`). -/
theorem expDiffDistAtAlpha_one_le_hammondDiffDistSq
    {V : Type*} [Fintype V] [DecidableEq V] {C : Matrix V V ℝ → Prop} (hOne : C 1)
    (G₁ G₂ : SimpleGraph V) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    expDiffDistAtAlpha C G₁ G₂ 1 ≤ hammondDiffDistSq G₁ G₂ := by
  have hobj_one : ∀ t : ℝ,
      expDiffObj G₁ G₂ t 1 (1 : Matrix V V ℝ) = ‖lapExpKernel G₁ t - lapExpKernel G₂ t‖ ^ 2 :=
    fun t ↦ by rw [expDiffObj_def, div_one, one_mul, one_mul, Matrix.mul_one]
  have hbdd :
      BddAbove {r : ℝ | ∃ t : ℝ, 0 < t ∧ r = ‖lapExpKernel G₁ t - lapExpKernel G₂ t‖ ^ 2} := by
    refine ⟨(2 * Real.sqrt (Fintype.card V)) ^ 2, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have h₁ : ‖lapExpKernel G₁ t‖ ≤ Real.sqrt (Fintype.card V) :=
      (Real.le_sqrt (norm_nonneg _) (Nat.cast_nonneg _)).mpr
        (frobenius_norm_sq_lapExpKernel_le G₁ ht.le)
    have h₂ : ‖lapExpKernel G₂ t‖ ≤ Real.sqrt (Fintype.card V) :=
      (Real.le_sqrt (norm_nonneg _) (Nat.cast_nonneg _)).mpr
        (frobenius_norm_sq_lapExpKernel_le G₂ ht.le)
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sub_le _ _).trans (by linarith)) 2
  rw [expDiffDistAtAlpha_def, hammondDiffDistSq_def]
  refine csSup_le ⟨expDiffDistAtTimeAlpha C G₁ G₂ 1 1, 1, zero_lt_one, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  rw [expDiffDistAtTimeAlpha_def]
  have hmem : expDiffObj G₁ G₂ t 1 (1 : Matrix V V ℝ) ∈
      {r : ℝ | ∃ P : Matrix V V ℝ, C P ∧ r = expDiffObj G₁ G₂ t 1 P} := ⟨1, hOne, rfl⟩
  have hle : sInf {r : ℝ | ∃ P : Matrix V V ℝ, C P ∧ r = expDiffObj G₁ G₂ t 1 P} ≤
      ‖lapExpKernel G₁ t - lapExpKernel G₂ t‖ ^ 2 :=
    hobj_one t ▸ csInf_le ⟨0, fun _ ⟨P, _, hr⟩ ↦ hr ▸ expDiffObj_nonneg G₁ G₂ t 1 P⟩ hmem
  exact hle.trans (le_csSup hbdd ⟨t, ht, rfl⟩)

/-- When `|V₁| ≤ |V₂|`, the continuous linear diffusion objective `linearDiffObj G₁ G₂ α` attains
its minimum over the compact nonempty set `{P : Matrix V₂ V₁ ℝ | IsOrthoProlongation P}`
(`GDWEC.tex:936-939`). -/
theorem exists_isMinOn_linearDiffObj_isOrthoProlongation
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (α : ℝ) (hcard : Fintype.card V₁ ≤ Fintype.card V₂) :
    ∃ P : Matrix V₂ V₁ ℝ, IsOrthoProlongation P ∧
      IsMinOn (linearDiffObj G₁ G₂ α) {Q : Matrix V₂ V₁ ℝ | IsOrthoProlongation Q} P := by
  obtain ⟨P₀, hP₀⟩ := exists_isOrthoProlongation_of_card_le hcard
  have hcont : Continuous (linearDiffObj G₁ G₂ α) := by
    rw [show linearDiffObj G₁ G₂ α = fun P : Matrix V₂ V₁ ℝ ↦
        ‖(1 / α) • (P * paperLaplacian G₁) - α • (paperLaplacian G₂ * P)‖ ^ 2 from
      funext fun P ↦ linearDiffObj_def G₁ G₂ α P]
    fun_prop
  exact (isCompact_isOrthoProlongation V₁ V₂).exists_isMinOn ⟨P₀, hP₀⟩ hcont.continuousOn

/-- When `|V₁| ≤ |V₂|`, the continuous exponential diffusion objective `expDiffObj G₁ G₂ t α`
attains its minimum over the compact nonempty set `{P : Matrix V₂ V₁ ℝ | IsOrthoProlongation P}`
(`GDWEC.tex:936-939`). -/
theorem exists_isMinOn_expDiffObj_isOrthoProlongation
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (t α : ℝ) (hcard : Fintype.card V₁ ≤ Fintype.card V₂) :
    ∃ P : Matrix V₂ V₁ ℝ, IsOrthoProlongation P ∧
      IsMinOn (expDiffObj G₁ G₂ t α) {Q : Matrix V₂ V₁ ℝ | IsOrthoProlongation Q} P := by
  obtain ⟨P₀, hP₀⟩ := exists_isOrthoProlongation_of_card_le hcard
  have hcont : Continuous (expDiffObj G₁ G₂ t α) := by
    rw [show expDiffObj G₁ G₂ t α = fun P : Matrix V₂ V₁ ℝ ↦
        ‖P * lapExpKernel G₁ (t / α) - lapExpKernel G₂ (α * t) * P‖ ^ 2 from
      funext fun P ↦ expDiffObj_def G₁ G₂ t α P]
    fun_prop
  exact (isCompact_isOrthoProlongation V₁ V₂).exists_isMinOn ⟨P₀, hP₀⟩ hcont.continuousOn

/-- Self-vanishing `\tilde{D}^2(G, G | α = 1) = 0` whenever the identity matrix satisfies
`C 1`. -/
theorem linearDiffDistAtAlpha_one_self
    {V : Type*} [Fintype V] [DecidableEq V] {C : Matrix V V ℝ → Prop} (hOne : C 1)
    (G : SimpleGraph V) [DecidableRel G.Adj] : linearDiffDistAtAlpha C G G 1 = 0 := by
  refine le_antisymm ?_ (linearDiffDistAtAlpha_nonneg C G G 1)
  rw [linearDiffDistAtAlpha_def]
  have hmem : linearDiffObj G G 1 (1 : Matrix V V ℝ) ∈
      {r : ℝ | ∃ P : Matrix V V ℝ, C P ∧ r = linearDiffObj G G 1 P} := ⟨1, hOne, rfl⟩
  have h0 : linearDiffObj G G 1 (1 : Matrix V V ℝ) = 0 := by
    rw [linearDiffObj_def, div_one, one_smul, one_smul, Matrix.one_mul, Matrix.mul_one,
      sub_self, norm_zero, sq, mul_zero]
  exact h0 ▸ csInf_le ⟨0, fun _ ⟨P, _, hr⟩ ↦ hr ▸ linearDiffObj_nonneg G G 1 P⟩ hmem

/-- Self-vanishing `\tilde{D}(G, G) = 0` whenever the identity matrix satisfies `C 1`. -/
theorem linearDiffDist_self
    {V : Type*} [Fintype V] [DecidableEq V] {C : Matrix V V ℝ → Prop} (hOne : C 1)
    (G : SimpleGraph V) [DecidableRel G.Adj] : linearDiffDist C G G = 0 := by
  have hsq : linearDiffDistSq C G G = 0 := by
    refine le_antisymm ?_ (linearDiffDistSq_nonneg C G G)
    rw [linearDiffDistSq_def]
    have hmem : linearDiffDistAtAlpha C G G 1 ∈
        {r : ℝ | ∃ α : ℝ, 0 < α ∧ r = linearDiffDistAtAlpha C G G α} := ⟨1, zero_lt_one, rfl⟩
    exact le_trans
      (csInf_le ⟨0, fun _ ⟨α, _, hr⟩ ↦ hr ▸ linearDiffDistAtAlpha_nonneg C G G α⟩ hmem)
      (linearDiffDistAtAlpha_one_self hOne G).le
  rw [linearDiffDist_def, hsq, Real.sqrt_zero]

/-- Self-vanishing `D^2(G, G | t, α = 1) = 0` whenever the identity matrix satisfies `C 1`. -/
theorem expDiffDistAtTimeAlpha_one_self
    {V : Type*} [Fintype V] [DecidableEq V] {C : Matrix V V ℝ → Prop} (hOne : C 1)
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℝ) : expDiffDistAtTimeAlpha C G G t 1 = 0 := by
  refine le_antisymm ?_ (expDiffDistAtTimeAlpha_nonneg C G G t 1)
  rw [expDiffDistAtTimeAlpha_def]
  have hmem : expDiffObj G G t 1 (1 : Matrix V V ℝ) ∈
      {r : ℝ | ∃ P : Matrix V V ℝ, C P ∧ r = expDiffObj G G t 1 P} := ⟨1, hOne, rfl⟩
  have h0 : expDiffObj G G t 1 (1 : Matrix V V ℝ) = 0 := by
    rw [expDiffObj_def, div_one, one_mul, one_mul, Matrix.mul_one, sub_self, norm_zero, sq,
      mul_zero]
  exact h0 ▸ csInf_le ⟨0, fun _ ⟨P, _, hr⟩ ↦ hr ▸ expDiffObj_nonneg G G t 1 P⟩ hmem

/-- Self-vanishing `D^2(G, G | α = 1) = 0` whenever the identity matrix satisfies `C 1`. -/
theorem expDiffDistAtAlpha_one_self
    {V : Type*} [Fintype V] [DecidableEq V] {C : Matrix V V ℝ → Prop} (hOne : C 1)
    (G : SimpleGraph V) [DecidableRel G.Adj] : expDiffDistAtAlpha C G G 1 = 0 := by
  refine le_antisymm ?_ (expDiffDistAtAlpha_nonneg C G G 1)
  rw [expDiffDistAtAlpha_def]
  refine csSup_le ⟨expDiffDistAtTimeAlpha C G G 1 1, 1, zero_lt_one, rfl⟩ ?_
  rintro _ ⟨t, _, rfl⟩
  exact (expDiffDistAtTimeAlpha_one_self hOne G t).le

/-- Self-vanishing `D(G, G) = 0` whenever the identity matrix satisfies `C 1`. -/
theorem expDiffDist_self
    {V : Type*} [Fintype V] [DecidableEq V] {C : Matrix V V ℝ → Prop} (hOne : C 1)
    (G : SimpleGraph V) [DecidableRel G.Adj] : expDiffDist C G G = 0 := by
  have ht0 : ∀ t : ℝ, expDiffDistAtTime C G G t = 0 := fun t ↦ by
    refine le_antisymm ?_ (expDiffDistAtTime_nonneg C G G t)
    rw [expDiffDistAtTime_def]
    have hmem : expDiffDistAtTimeAlpha C G G t 1 ∈
        {r : ℝ | ∃ α : ℝ, 0 < α ∧ r = expDiffDistAtTimeAlpha C G G t α} := ⟨1, zero_lt_one, rfl⟩
    exact le_trans
      (csInf_le ⟨0, fun _ ⟨α, _, hr⟩ ↦ hr ▸ expDiffDistAtTimeAlpha_nonneg C G G t α⟩ hmem)
      (expDiffDistAtTimeAlpha_one_self hOne G t).le
  have hsq : expDiffDistSq C G G = 0 := by
    refine le_antisymm ?_ (expDiffDistSq_nonneg C G G)
    rw [expDiffDistSq_def]
    refine csSup_le ⟨expDiffDistAtTime C G G 1, 1, zero_lt_one, rfl⟩ ?_
    rintro _ ⟨t, _, rfl⟩
    exact (ht0 t).le
  rw [expDiffDist_def, hsq, Real.sqrt_zero]

end BoundednessAndNonneg

/-! ### 2. Fixed-`α = 1` Linear Diffusion Triangle Inequality & Symmetry (`GDWEC.tex:540-582`) -/

section ConstantAlphaLinear

/-- Frobenius triangle bound for the prolongation commutator `(P₃₂ * P₂₁) * A₁ - A₃ * (P₃₂ * P₂₁)`
when `P₂₁` and `P₃₂` are column-orthonormal (`GDWEC.tex:563-576`). -/
theorem norm_prolongation_commutator_mul_le
    {V₁ V₂ V₃ : Type*} [Fintype V₁] [Fintype V₂] [Fintype V₃] [DecidableEq V₁] [DecidableEq V₂]
    (A₁ : Matrix V₁ V₁ ℝ) (A₂ : Matrix V₂ V₂ ℝ) (A₃ : Matrix V₃ V₃ ℝ)
    {P₂₁ : Matrix V₂ V₁ ℝ} {P₃₂ : Matrix V₃ V₂ ℝ}
    (hP₂₁ : IsOrthoProlongation P₂₁) (hP₃₂ : IsOrthoProlongation P₃₂) :
    ‖(P₃₂ * P₂₁) * A₁ - A₃ * (P₃₂ * P₂₁)‖ ≤ ‖P₂₁ * A₁ - A₂ * P₂₁‖ + ‖P₃₂ * A₂ - A₃ * P₃₂‖ := by
  have hsplit : (P₃₂ * P₂₁) * A₁ - A₃ * (P₃₂ * P₂₁) =
      P₃₂ * (P₂₁ * A₁ - A₂ * P₂₁) + (P₃₂ * A₂ - A₃ * P₃₂) * P₂₁ := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
  rw [hsplit]
  exact le_trans (norm_add_le _ _)
    (add_le_add (frobenius_norm_mul_left_le_of_isOrthoProlongation hP₃₂ _)
      (frobenius_norm_mul_right_le_of_isOrthoProlongation hP₂₁ _))

/-- Infimal-square triangle inequality: if `f₁₃ z ≤ f₁₂ x + f₂₃ y` for all admissible pairs
`(x, y)` and some admissible `z`, then `√(sInf {f₁₃ z ^ 2}) ≤ √(sInf {f₁₂ x ^ 2}) +
√(sInf {f₂₃ y ^ 2})`. -/
theorem sqrt_sInf_sq_triangle
    {α₁₂ α₂₃ α₁₃ : Type*}
    {p₁₂ : α₁₂ → Prop} {p₂₃ : α₂₃ → Prop} {p₁₃ : α₁₃ → Prop}
    {f₁₂ : α₁₂ → ℝ} {f₂₃ : α₂₃ → ℝ} {f₁₃ : α₁₃ → ℝ}
    (hf₁₃ : ∀ z, 0 ≤ f₁₃ z) (hne₁₂ : ∃ x, p₁₂ x) (hne₂₃ : ∃ y, p₂₃ y)
    (hstep : ∀ x y, p₁₂ x → p₂₃ y → ∃ z, p₁₃ z ∧ f₁₃ z ≤ f₁₂ x + f₂₃ y) :
    Real.sqrt (sInf {r : ℝ | ∃ z, p₁₃ z ∧ r = f₁₃ z ^ 2}) ≤
      Real.sqrt (sInf {r : ℝ | ∃ x, p₁₂ x ∧ r = f₁₂ x ^ 2}) +
        Real.sqrt (sInf {r : ℝ | ∃ y, p₂₃ y ∧ r = f₂₃ y ^ 2}) := by
  let S₁₂ := {r : ℝ | ∃ x, p₁₂ x ∧ r = f₁₂ x ^ 2}
  let S₂₃ := {r : ℝ | ∃ y, p₂₃ y ∧ r = f₂₃ y ^ 2}
  let S₁₃ := {r : ℝ | ∃ z, p₁₃ z ∧ r = f₁₃ z ^ 2}
  have hbdd₁₃ : BddBelow S₁₃ := ⟨0, fun _ ⟨z, _, hr⟩ ↦ hr ▸ sq_nonneg (f₁₃ z)⟩
  have hS₁₂_ne : S₁₂.Nonempty := let ⟨x, hx⟩ := hne₁₂; ⟨f₁₂ x ^ 2, x, hx, rfl⟩
  have hS₂₃_ne : S₂₃.Nonempty := let ⟨y, hy⟩ := hne₂₃; ⟨f₂₃ y ^ 2, y, hy, rfl⟩
  have hpair : ∀ x y, p₁₂ x → p₂₃ y → Real.sqrt (sInf S₁₃) ≤ f₁₂ x + f₂₃ y := fun x y hx hy ↦ by
    obtain ⟨z, hz, hle⟩ := hstep x y hx hy
    exact (Real.sqrt_le_sqrt (csInf_le hbdd₁₃ ⟨z, hz, rfl⟩)).trans
      ((Real.sqrt_sq (hf₁₃ z)).le.trans hle)
  have hhalf : ∀ y, p₂₃ y → Real.sqrt (sInf S₁₃) - f₂₃ y ≤ Real.sqrt (sInf S₁₂) := fun y hy ↦ by
    by_cases hpos : Real.sqrt (sInf S₁₃) - f₂₃ y ≤ 0
    · exact le_trans hpos (Real.sqrt_nonneg _)
    · push Not at hpos
      have hlb : (Real.sqrt (sInf S₁₃) - f₂₃ y) ^ 2 ≤ sInf S₁₂ :=
        le_csInf hS₁₂_ne fun _ ⟨x, hx, hr⟩ ↦
          hr ▸ pow_le_pow_left₀ hpos.le (by linarith [hpair x y hx hy]) 2
      exact (Real.sqrt_sq hpos.le).symm.le.trans (Real.sqrt_le_sqrt hlb)
  have hfull : Real.sqrt (sInf S₁₃) - Real.sqrt (sInf S₁₂) ≤ Real.sqrt (sInf S₂₃) := by
    by_cases hpos : Real.sqrt (sInf S₁₃) - Real.sqrt (sInf S₁₂) ≤ 0
    · exact le_trans hpos (Real.sqrt_nonneg _)
    · push Not at hpos
      have hlb : (Real.sqrt (sInf S₁₃) - Real.sqrt (sInf S₁₂)) ^ 2 ≤ sInf S₂₃ :=
        le_csInf hS₂₃_ne fun _ ⟨y, hy, hr⟩ ↦
          hr ▸ pow_le_pow_left₀ hpos.le (by linarith [hhalf y hy]) 2
      exact (Real.sqrt_sq hpos.le).symm.le.trans (Real.sqrt_le_sqrt hlb)
  linarith

/-- Triangle inequality for the linear diffusion distance `\tilde{D}(·, · | α = 1)` under any
transitive constraint family `C` implying column-orthonormality (`GDWEC.tex:540-582`). -/
theorem linearDiffDistAtAlpha_one_triangle.{u}
    {V₁ V₂ V₃ : Type u} [Fintype V₁] [Fintype V₂] [Fintype V₃]
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq V₃]
    {C : ∀ {W₁ W₂ : Type u} [Fintype W₁] [Fintype W₂] [DecidableEq W₁] [DecidableEq W₂],
      Matrix W₂ W₁ ℝ → Prop}
    (hTrans : IsTransitiveConstraint C)
    (hOrtho : ∀ {W₁ W₂ : Type u} [Fintype W₁] [Fintype W₂] [DecidableEq W₁] [DecidableEq W₂]
      {P : Matrix W₂ W₁ ℝ}, C P → IsOrthoProlongation P)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (G₃ : SimpleGraph V₃)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel G₃.Adj]
    (h₁₂ : ∃ P₂₁ : Matrix V₂ V₁ ℝ, C P₂₁) (h₂₃ : ∃ P₃₂ : Matrix V₃ V₂ ℝ, C P₃₂) :
    Real.sqrt (linearDiffDistAtAlpha C G₁ G₃ 1) ≤
      Real.sqrt (linearDiffDistAtAlpha C G₁ G₂ 1) +
        Real.sqrt (linearDiffDistAtAlpha C G₂ G₃ 1) := by
  have hobj_one : ∀ {W₁ W₂ : Type u} [Fintype W₁] [Fintype W₂] [DecidableEq W₁] [DecidableEq W₂]
      (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂) [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
      (P : Matrix W₂ W₁ ℝ),
      linearDiffObj H₁ H₂ 1 P = ‖P * paperLaplacian H₁ - paperLaplacian H₂ * P‖ ^ 2 := by
    intro W₁ W₂ _ _ _ _ H₁ H₂ _ _ P
    rw [linearDiffObj_def, div_one, one_smul, one_smul]
  rw [linearDiffDistAtAlpha_def, linearDiffDistAtAlpha_def, linearDiffDistAtAlpha_def]
  simp_rw [hobj_one]
  refine sqrt_sInf_sq_triangle (fun _ ↦ norm_nonneg _) h₁₂ h₂₃ fun P₂₁ P₃₂ hP₂₁ hP₃₂ ↦ ?_
  exact ⟨P₃₂ * P₂₁, isTransitiveConstraint_iff.mp hTrans hP₃₂ hP₂₁,
    norm_prolongation_commutator_mul_le (paperLaplacian G₁) (paperLaplacian G₂)
      (paperLaplacian G₃) (hOrtho hP₂₁) (hOrtho hP₃₂)⟩

/-- Specialization of the `α = 1` linear diffusion triangle inequality to `IsOrthoProlongation`
(`s = 0` in `GDWEC.tex:478`, `540-582`) on ordered-size graphs `|V₁| ≤ |V₂| ≤ |V₃|`. -/
theorem linearDiffDistAtAlpha_one_triangle_isOrthoProlongation.{u}
    {V₁ V₂ V₃ : Type u} [Fintype V₁] [Fintype V₂] [Fintype V₃]
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq V₃]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (G₃ : SimpleGraph V₃)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel G₃.Adj]
    (h₁₂ : Fintype.card V₁ ≤ Fintype.card V₂) (h₂₃ : Fintype.card V₂ ≤ Fintype.card V₃) :
    Real.sqrt (linearDiffDistAtAlpha IsOrthoProlongation G₁ G₃ 1) ≤
      Real.sqrt (linearDiffDistAtAlpha IsOrthoProlongation G₁ G₂ 1) +
        Real.sqrt (linearDiffDistAtAlpha IsOrthoProlongation G₂ G₃ 1) :=
  linearDiffDistAtAlpha_one_triangle isTransitiveConstraint_isOrthoProlongation
    (fun h ↦ h) G₁ G₂ G₃
    (exists_isOrthoProlongation_of_card_le h₁₂) (exists_isOrthoProlongation_of_card_le h₂₃)

/-- Specialization of the `α = 1` linear diffusion triangle inequality to transitive sparse
prolongations `IsSparseProlongation s` (`GDWEC.tex:490`, `667`). -/
theorem linearDiffDistAtAlpha_one_triangle_isSparseProlongation.{u}
    (s : ℝ) {V₁ V₂ V₃ : Type u} [Fintype V₁] [Fintype V₂] [Fintype V₃]
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq V₃]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (G₃ : SimpleGraph V₃)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel G₃.Adj]
    (h₁₂ : ∃ P₂₁ : Matrix V₂ V₁ ℝ, IsSparseProlongation s P₂₁)
    (h₂₃ : ∃ P₃₂ : Matrix V₃ V₂ ℝ, IsSparseProlongation s P₃₂) :
    Real.sqrt (linearDiffDistAtAlpha (IsSparseProlongation s) G₁ G₃ 1) ≤
      Real.sqrt (linearDiffDistAtAlpha (IsSparseProlongation s) G₁ G₂ 1) +
        Real.sqrt (linearDiffDistAtAlpha (IsSparseProlongation s) G₂ G₃ 1) :=
  linearDiffDistAtAlpha_one_triangle (isTransitiveConstraint_isSparseProlongation s)
    (fun h ↦ ((isSparseProlongation_iff s).mp h).1) G₁ G₂ G₃ h₁₂ h₂₃

/-- Transposition and `α ↦ 1 / α` invariance of `linearDiffObj`. -/
theorem linearDiffObj_inv_transpose
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (α : ℝ) (P : Matrix V₂ V₁ ℝ) :
    linearDiffObj G₂ G₁ (1 / α) P.transpose = linearDiffObj G₁ G₂ α P := by
  rw [linearDiffObj_def, linearDiffObj_def, one_div_one_div]
  have hmat :
      α • (P.transpose * paperLaplacian G₂) - (1 / α) • (paperLaplacian G₁ * P.transpose) =
        -(((1 / α) • (P * paperLaplacian G₁) - α • (paperLaplacian G₂ * P)).transpose) := by
    rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_smul,
      Matrix.transpose_mul, Matrix.transpose_mul, (isSymm_paperLaplacian G₁).eq,
      (isSymm_paperLaplacian G₂).eq, neg_sub]
  rw [hmat, norm_neg, frobenius_norm_transpose]

/-- Transposition and `α ↦ 1 / α` invariance of `expDiffObj`. -/
theorem expDiffObj_inv_transpose
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (t α : ℝ) (P : Matrix V₂ V₁ ℝ) :
    expDiffObj G₂ G₁ t (1 / α) P.transpose = expDiffObj G₁ G₂ t α P := by
  have hdiv : t / (1 / α) = α * t := by rw [div_div_eq_mul_div, mul_comm, div_one]
  have hmul : 1 / α * t = t / α := by ring
  rw [expDiffObj_def, expDiffObj_def, hdiv, hmul]
  have hmat :
      P.transpose * lapExpKernel G₂ (α * t) - lapExpKernel G₁ (t / α) * P.transpose =
        -((P * lapExpKernel G₁ (t / α) - lapExpKernel G₂ (α * t) * P).transpose) := by
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
      (isSymm_lapExpKernel G₁ (t / α)).eq, (isSymm_lapExpKernel G₂ (α * t)).eq, neg_sub]
  rw [hmat, norm_neg, frobenius_norm_transpose]

/-- Symmetry of `linearDiffDistAtAlpha · · 1` whenever the prolongation constraints are paired by
matrix transposition. -/
theorem linearDiffDistAtAlpha_one_symm
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    {C₁₂ : Matrix V₂ V₁ ℝ → Prop} {C₂₁ : Matrix V₁ V₂ ℝ → Prop}
    (hSymm : ∀ P : Matrix V₂ V₁ ℝ, C₁₂ P ↔ C₂₁ P.transpose)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    linearDiffDistAtAlpha C₁₂ G₁ G₂ 1 = linearDiffDistAtAlpha C₂₁ G₂ G₁ 1 := by
  rw [linearDiffDistAtAlpha_def, linearDiffDistAtAlpha_def]
  congr 1; ext r
  constructor
  · rintro ⟨P, hP, rfl⟩
    have h := linearDiffObj_inv_transpose G₁ G₂ 1 P
    rw [div_one] at h
    exact ⟨P.transpose, (hSymm P).mp hP, h.symm⟩
  · rintro ⟨Q, hQ, rfl⟩
    have h := linearDiffObj_inv_transpose G₂ G₁ 1 Q
    rw [div_one] at h
    exact ⟨Q.transpose, (hSymm Q.transpose).mpr (by rwa [Matrix.transpose_transpose]), h.symm⟩

/-- Symmetry of `linearDiffDistAtAlpha IsOrthoProlongation · · 1` on equal-cardinality graphs. -/
theorem linearDiffDistAtAlpha_one_symm_isOrthoProlongation
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (hcard : Fintype.card V₁ = Fintype.card V₂)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    linearDiffDistAtAlpha IsOrthoProlongation G₁ G₂ 1 =
      linearDiffDistAtAlpha IsOrthoProlongation G₂ G₁ 1 :=
  linearDiffDistAtAlpha_one_symm (isOrthoProlongation_transpose_iff_of_card_eq hcard) G₁ G₂

/-- Symmetry of `linearDiffDistAtAlpha (IsSparseProlongation s) · · 1` on equal-cardinality
graphs. -/
theorem linearDiffDistAtAlpha_one_symm_isSparseProlongation
    (s : ℝ) {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (hcard : Fintype.card V₁ = Fintype.card V₂)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    linearDiffDistAtAlpha (IsSparseProlongation s) G₁ G₂ 1 =
      linearDiffDistAtAlpha (IsSparseProlongation s) G₂ G₁ 1 :=
  linearDiffDistAtAlpha_one_symm (isSparseProlongation_transpose_iff_of_card_eq s hcard) G₁ G₂

private theorem isPseudometric_linearDiffDistAtAlpha_one_of.{u}
    {C : ∀ {W₁ W₂ : Type u} [Fintype W₁] [Fintype W₂] [DecidableEq W₁] [DecidableEq W₂],
      Matrix W₂ W₁ ℝ → Prop}
    (hTrans : IsTransitiveConstraint C)
    (hOrtho : ∀ {W₁ W₂ : Type u} [Fintype W₁] [Fintype W₂] [DecidableEq W₁] [DecidableEq W₂]
      {P : Matrix W₂ W₁ ℝ}, C P → IsOrthoProlongation P)
    (V : Type u) [Fintype V] [DecidableEq V]
    (hSymm : ∀ P : Matrix V V ℝ, C P ↔ C P.transpose)
    (hNe : ∃ P : Matrix V V ℝ, C P) :
    IsPseudometric fun G₁ G₂ : SimpleGraph V ↦
      @Real.sqrt (@linearDiffDistAtAlpha V V _ _ _ _ C G₁ G₂
        (Classical.decRel G₁.Adj) (Classical.decRel G₂.Adj) 1) := by
  rw [isPseudometric_iff, isPremetric_iff]
  refine ⟨⟨fun _ _ ↦ Real.sqrt_nonneg _, fun G₁ G₂ ↦ ?_⟩, fun G₁ G₂ G₃ ↦ ?_⟩
  · congr 1
    exact @linearDiffDistAtAlpha_one_symm V V _ _ _ _ C C hSymm G₁ G₂
      (Classical.decRel G₁.Adj) (Classical.decRel G₂.Adj)
  · exact @linearDiffDistAtAlpha_one_triangle.{u} V V V _ _ _ _ _ _ C hTrans hOrtho G₁ G₂ G₃
      (Classical.decRel G₁.Adj) (Classical.decRel G₂.Adj) (Classical.decRel G₃.Adj) hNe hNe

/-- On graphs over a common finite vertex set `V`, `\tilde{D}(·, · | α = 1)` under
`IsOrthoProlongation` forms a pseudometric (`GDWEC.tex:478`, `540-582`). -/
theorem isPseudometric_linearDiffDistAtAlpha_one_isOrthoProlongation
    (V : Type*) [Fintype V] [DecidableEq V] :
    IsPseudometric fun G₁ G₂ : SimpleGraph V ↦
      @Real.sqrt (@linearDiffDistAtAlpha V V _ _ _ _ IsOrthoProlongation G₁ G₂
        (Classical.decRel G₁.Adj) (Classical.decRel G₂.Adj) 1) :=
  isPseudometric_linearDiffDistAtAlpha_one_of isTransitiveConstraint_isOrthoProlongation
    (fun h ↦ h) V (isOrthoProlongation_transpose_iff_of_card_eq rfl) ⟨1, isOrthoProlongation_one V⟩

/-- On graphs over a subsingleton finite vertex set `V` (`|V| ≤ 1`), `\tilde{D}(·, · | α = 1)`
under `IsSparseProlongation s` forms a pseudometric (`GDWEC.tex:490`). -/
theorem isPseudometric_linearDiffDistAtAlpha_one_isSparseProlongation
    (s : ℝ) (V : Type*) [Fintype V] [DecidableEq V] [Subsingleton V] :
    IsPseudometric fun G₁ G₂ : SimpleGraph V ↦
      @Real.sqrt (@linearDiffDistAtAlpha V V _ _ _ _ (IsSparseProlongation s) G₁ G₂
        (Classical.decRel G₁.Adj) (Classical.decRel G₂.Adj) 1) :=
  isPseudometric_linearDiffDistAtAlpha_one_of (isTransitiveConstraint_isSparseProlongation s)
    (fun h ↦ ((isSparseProlongation_iff s).mp h).1) V
    (isSparseProlongation_transpose_iff_of_card_eq s rfl) ⟨1, isSparseProlongation_one s V⟩

/-- Mathlib `PseudoMetric` structure on `SimpleGraph V` induced by `\tilde{D}(·, · | α = 1)`
under `IsOrthoProlongation` (`GDWEC.tex:478`, `540-582`). -/
@[expose] noncomputable def linearDiffAtAlphaOnePseudoMetric
    (V : Type*) [Fintype V] [DecidableEq V] : PseudoMetric (SimpleGraph V) ℝ where
  toFun G₁ G₂ := @Real.sqrt (@linearDiffDistAtAlpha V V _ _ _ _ IsOrthoProlongation G₁ G₂
    (Classical.decRel G₁.Adj) (Classical.decRel G₂.Adj) 1)
  refl' G := by
    rw [@linearDiffDistAtAlpha_one_self V _ _ IsOrthoProlongation
      (isOrthoProlongation_one V) G (Classical.decRel G.Adj), Real.sqrt_zero]
  symm' G₁ G₂ := by
    congr 1
    exact @linearDiffDistAtAlpha_one_symm_isOrthoProlongation V V _ _ _ _ rfl G₁ G₂
      (Classical.decRel G₁.Adj) (Classical.decRel G₂.Adj)
  triangle' G₁ G₂ G₃ :=
    @linearDiffDistAtAlpha_one_triangle_isOrthoProlongation V V V _ _ _ _ _ _ G₁ G₂ G₃
      (Classical.decRel G₁.Adj) (Classical.decRel G₂.Adj) (Classical.decRel G₃.Adj)
      le_rfl le_rfl

/-- Evaluation of `linearDiffAtAlphaOnePseudoMetric`. -/
@[simp] theorem linearDiffAtAlphaOnePseudoMetric_apply
    (V : Type*) [Fintype V] [DecidableEq V] (G₁ G₂ : SimpleGraph V) :
    linearDiffAtAlphaOnePseudoMetric V G₁ G₂ =
      @Real.sqrt (@linearDiffDistAtAlpha V V _ _ _ _ IsOrthoProlongation G₁ G₂
        (Classical.decRel G₁.Adj) (Classical.decRel G₂.Adj) 1) := rfl

/-- On graphs over a common finite vertex set `V`, the full optimized linear diffusion distance
`\tilde{D}` under `IsOrthoProlongation` is a premetric (`GDWEC.tex:482`). -/
theorem isPremetric_linearDiffDist_isOrthoProlongation (V : Type*) [Fintype V] [DecidableEq V] :
    IsPremetric fun G₁ G₂ : SimpleGraph V ↦
      @linearDiffDist V V _ _ _ _ IsOrthoProlongation G₁ G₂
        (Classical.decRel G₁.Adj) (Classical.decRel G₂.Adj) := by
  rw [isPremetric_iff]
  refine ⟨fun G₁ G₂ ↦ @linearDiffDist_nonneg V V _ _ _ _ IsOrthoProlongation G₁ G₂
    (Classical.decRel G₁.Adj) (Classical.decRel G₂.Adj), fun G₁ G₂ ↦ ?_⟩
  let _ := Classical.decRel G₁.Adj
  let _ := Classical.decRel G₂.Adj
  rw [linearDiffDist_def, linearDiffDist_def]
  congr 1
  rw [linearDiffDistSq_def, linearDiffDistSq_def]
  have hat : ∀ α : ℝ, linearDiffDistAtAlpha IsOrthoProlongation G₁ G₂ α =
      linearDiffDistAtAlpha IsOrthoProlongation G₂ G₁ (1 / α) := fun α ↦ by
    rw [linearDiffDistAtAlpha_def, linearDiffDistAtAlpha_def]
    congr 1; ext r
    constructor
    · rintro ⟨P, hP, rfl⟩
      exact ⟨P.transpose, (isOrthoProlongation_transpose_iff_of_card_eq rfl P).mp hP,
        (linearDiffObj_inv_transpose G₁ G₂ α P).symm⟩
    · rintro ⟨Q, hQ, rfl⟩
      refine ⟨Q.transpose, (isOrthoProlongation_transpose_iff_of_card_eq rfl Q).mp hQ, ?_⟩
      have h := linearDiffObj_inv_transpose G₁ G₂ α Q.transpose
      rwa [Matrix.transpose_transpose] at h
  congr 1; ext r
  constructor
  · rintro ⟨α, hα, rfl⟩; exact ⟨1 / α, one_div_pos.mpr hα, hat α⟩
  · rintro ⟨β, hβ, rfl⟩; exact ⟨1 / β, one_div_pos.mpr hβ, by rw [hat (1 / β), one_div_one_div]⟩

/-- On graphs over a common finite vertex set `V`, the full optimized exponential diffusion
distance `D` under `IsOrthoProlongation` is a premetric (`GDWEC.tex:488`). -/
theorem isPremetric_expDiffDist_isOrthoProlongation (V : Type*) [Fintype V] [DecidableEq V] :
    IsPremetric fun G₁ G₂ : SimpleGraph V ↦
      @expDiffDist V V _ _ _ _ IsOrthoProlongation G₁ G₂
        (Classical.decRel G₁.Adj) (Classical.decRel G₂.Adj) := by
  rw [isPremetric_iff]
  refine ⟨fun G₁ G₂ ↦ @expDiffDist_nonneg V V _ _ _ _ IsOrthoProlongation G₁ G₂
    (Classical.decRel G₁.Adj) (Classical.decRel G₂.Adj), fun G₁ G₂ ↦ ?_⟩
  let _ := Classical.decRel G₁.Adj
  let _ := Classical.decRel G₂.Adj
  rw [expDiffDist_def, expDiffDist_def]
  congr 1
  rw [expDiffDistSq_def, expDiffDistSq_def]
  have hat_ta : ∀ t α : ℝ, expDiffDistAtTimeAlpha IsOrthoProlongation G₁ G₂ t α =
      expDiffDistAtTimeAlpha IsOrthoProlongation G₂ G₁ t (1 / α) := fun t α ↦ by
    rw [expDiffDistAtTimeAlpha_def, expDiffDistAtTimeAlpha_def]
    congr 1; ext r
    constructor
    · rintro ⟨P, hP, rfl⟩
      exact ⟨P.transpose, (isOrthoProlongation_transpose_iff_of_card_eq rfl P).mp hP,
        (expDiffObj_inv_transpose G₁ G₂ t α P).symm⟩
    · rintro ⟨Q, hQ, rfl⟩
      refine ⟨Q.transpose, (isOrthoProlongation_transpose_iff_of_card_eq rfl Q).mp hQ, ?_⟩
      have h := expDiffObj_inv_transpose G₁ G₂ t α Q.transpose
      rwa [Matrix.transpose_transpose] at h
  have hat_t : ∀ t : ℝ, expDiffDistAtTime IsOrthoProlongation G₁ G₂ t =
      expDiffDistAtTime IsOrthoProlongation G₂ G₁ t := fun t ↦ by
    rw [expDiffDistAtTime_def, expDiffDistAtTime_def]
    congr 1; ext r
    constructor
    · rintro ⟨α, hα, rfl⟩; exact ⟨1 / α, one_div_pos.mpr hα, hat_ta t α⟩
    · rintro ⟨β, hβ, rfl⟩
      exact ⟨1 / β, one_div_pos.mpr hβ, by rw [hat_ta t (1 / β), one_div_one_div]⟩
  simp_rw [hat_t]

end ConstantAlphaLinear

/-! ### 3. Fixed-`α = 1` Exponential Diffusion Triangle Inequality (`GDWEC.tex:584-609`) -/

section ConstantAlphaExponential

/-- Fixed-time triangle inequality `D(G₁, G₃ | t, α = 1) ≤ D(G₁, G₂ | t, α = 1) +
D(G₂, G₃ | t, α = 1)` under any transitive constraint implying column-orthonormality
(`GDWEC.tex:589-593`). -/
theorem expDiffDistAtTimeAlpha_one_triangle.{u}
    {V₁ V₂ V₃ : Type u} [Fintype V₁] [Fintype V₂] [Fintype V₃]
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq V₃]
    {C : ∀ {W₁ W₂ : Type u} [Fintype W₁] [Fintype W₂] [DecidableEq W₁] [DecidableEq W₂],
      Matrix W₂ W₁ ℝ → Prop}
    (hTrans : IsTransitiveConstraint C)
    (hOrtho : ∀ {W₁ W₂ : Type u} [Fintype W₁] [Fintype W₂] [DecidableEq W₁] [DecidableEq W₂]
      {P : Matrix W₂ W₁ ℝ}, C P → IsOrthoProlongation P)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (G₃ : SimpleGraph V₃)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel G₃.Adj]
    (t : ℝ) (h₁₂ : ∃ P₂₁ : Matrix V₂ V₁ ℝ, C P₂₁) (h₂₃ : ∃ P₃₂ : Matrix V₃ V₂ ℝ, C P₃₂) :
    Real.sqrt (expDiffDistAtTimeAlpha C G₁ G₃ t 1) ≤
      Real.sqrt (expDiffDistAtTimeAlpha C G₁ G₂ t 1) +
        Real.sqrt (expDiffDistAtTimeAlpha C G₂ G₃ t 1) := by
  have hobj_one : ∀ {W₁ W₂ : Type u} [Fintype W₁] [Fintype W₂] [DecidableEq W₁] [DecidableEq W₂]
      (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂) [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
      (P : Matrix W₂ W₁ ℝ),
      expDiffObj H₁ H₂ t 1 P = ‖P * lapExpKernel H₁ t - lapExpKernel H₂ t * P‖ ^ 2 := by
    intro W₁ W₂ _ _ _ _ H₁ H₂ _ _ P
    rw [expDiffObj_def, div_one, one_mul]
  rw [expDiffDistAtTimeAlpha_def, expDiffDistAtTimeAlpha_def, expDiffDistAtTimeAlpha_def]
  simp_rw [hobj_one]
  refine sqrt_sInf_sq_triangle (fun _ ↦ norm_nonneg _) h₁₂ h₂₃ fun P₂₁ P₃₂ hP₂₁ hP₃₂ ↦ ?_
  exact ⟨P₃₂ * P₂₁, isTransitiveConstraint_iff.mp hTrans hP₃₂ hP₂₁,
    norm_prolongation_commutator_mul_le (lapExpKernel G₁ t) (lapExpKernel G₂ t)
      (lapExpKernel G₃ t) (hOrtho hP₂₁) (hOrtho hP₃₂)⟩

/-- Supremum-over-time triangle inequality `D(G₁, G₃ | α = 1) ≤ D(G₁, G₂ | α = 1) +
D(G₂, G₃ | α = 1)` under any transitive constraint implying column-orthonormality
(`GDWEC.tex:584-609`). -/
theorem expDiffDistAtAlpha_one_triangle.{u}
    {V₁ V₂ V₃ : Type u} [Fintype V₁] [Fintype V₂] [Fintype V₃]
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq V₃]
    {C : ∀ {W₁ W₂ : Type u} [Fintype W₁] [Fintype W₂] [DecidableEq W₁] [DecidableEq W₂],
      Matrix W₂ W₁ ℝ → Prop}
    (hTrans : IsTransitiveConstraint C)
    (hOrtho : ∀ {W₁ W₂ : Type u} [Fintype W₁] [Fintype W₂] [DecidableEq W₁] [DecidableEq W₂]
      {P : Matrix W₂ W₁ ℝ}, C P → IsOrthoProlongation P)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (G₃ : SimpleGraph V₃)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel G₃.Adj]
    (h₁₂ : ∃ P₂₁ : Matrix V₂ V₁ ℝ, C P₂₁) (h₂₃ : ∃ P₃₂ : Matrix V₃ V₂ ℝ, C P₃₂) :
    Real.sqrt (expDiffDistAtAlpha C G₁ G₃ 1) ≤
      Real.sqrt (expDiffDistAtAlpha C G₁ G₂ 1) +
        Real.sqrt (expDiffDistAtAlpha C G₂ G₃ 1) := by
  let R := Real.sqrt (expDiffDistAtAlpha C G₁ G₂ 1) + Real.sqrt (expDiffDistAtAlpha C G₂ G₃ 1)
  rw [Real.sqrt_le_iff]
  refine ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  rw [expDiffDistAtAlpha_def]
  refine csSup_le ⟨expDiffDistAtTimeAlpha C G₁ G₃ 1 1, 1, zero_lt_one, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  have htri_t := expDiffDistAtTimeAlpha_one_triangle hTrans hOrtho G₁ G₂ G₃ t h₁₂ h₂₃
  have hle₁₂ : expDiffDistAtTimeAlpha C G₁ G₂ t 1 ≤ expDiffDistAtAlpha C G₁ G₂ 1 := by
    rw [expDiffDistAtAlpha_def]
    exact le_csSup (bddAbove_expDiffDistAtTimeAlpha_range hOrtho G₁ G₂ zero_lt_one) ⟨t, ht, rfl⟩
  have hle₂₃ : expDiffDistAtTimeAlpha C G₂ G₃ t 1 ≤ expDiffDistAtAlpha C G₂ G₃ 1 := by
    rw [expDiffDistAtAlpha_def]
    exact le_csSup (bddAbove_expDiffDistAtTimeAlpha_range hOrtho G₂ G₃ zero_lt_one) ⟨t, ht, rfl⟩
  have hsqrt_le : Real.sqrt (expDiffDistAtTimeAlpha C G₁ G₃ t 1) ≤ R :=
    le_trans htri_t (add_le_add (Real.sqrt_le_sqrt hle₁₂) (Real.sqrt_le_sqrt hle₂₃))
  calc expDiffDistAtTimeAlpha C G₁ G₃ t 1
      = (Real.sqrt (expDiffDistAtTimeAlpha C G₁ G₃ t 1)) ^ 2 :=
        (Real.sq_sqrt (expDiffDistAtTimeAlpha_nonneg C G₁ G₃ t 1)).symm
    _ ≤ R ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2

/-- Specialization of Corollary 1 (`GDWEC.tex:584-609`) to `IsOrthoProlongation` on ordered-size
graphs `|V₁| ≤ |V₂| ≤ |V₃|`. -/
theorem expDiffDistAtAlpha_one_triangle_isOrthoProlongation.{u}
    {V₁ V₂ V₃ : Type u} [Fintype V₁] [Fintype V₂] [Fintype V₃]
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq V₃]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (G₃ : SimpleGraph V₃)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel G₃.Adj]
    (h₁₂ : Fintype.card V₁ ≤ Fintype.card V₂) (h₂₃ : Fintype.card V₂ ≤ Fintype.card V₃) :
    Real.sqrt (expDiffDistAtAlpha IsOrthoProlongation G₁ G₃ 1) ≤
      Real.sqrt (expDiffDistAtAlpha IsOrthoProlongation G₁ G₂ 1) +
        Real.sqrt (expDiffDistAtAlpha IsOrthoProlongation G₂ G₃ 1) :=
  expDiffDistAtAlpha_one_triangle isTransitiveConstraint_isOrthoProlongation
    (fun h ↦ h) G₁ G₂ G₃
    (exists_isOrthoProlongation_of_card_le h₁₂) (exists_isOrthoProlongation_of_card_le h₂₃)

/-- Specialization of Corollary 1 (`GDWEC.tex:584-609`, `667`) to `IsSparseProlongation s`. -/
theorem expDiffDistAtAlpha_one_triangle_isSparseProlongation.{u}
    (s : ℝ) {V₁ V₂ V₃ : Type u} [Fintype V₁] [Fintype V₂] [Fintype V₃]
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq V₃]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (G₃ : SimpleGraph V₃)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel G₃.Adj]
    (h₁₂ : ∃ P₂₁ : Matrix V₂ V₁ ℝ, IsSparseProlongation s P₂₁)
    (h₂₃ : ∃ P₃₂ : Matrix V₃ V₂ ℝ, IsSparseProlongation s P₃₂) :
    Real.sqrt (expDiffDistAtAlpha (IsSparseProlongation s) G₁ G₃ 1) ≤
      Real.sqrt (expDiffDistAtAlpha (IsSparseProlongation s) G₁ G₂ 1) +
        Real.sqrt (expDiffDistAtAlpha (IsSparseProlongation s) G₂ G₃ 1) :=
  expDiffDistAtAlpha_one_triangle (isTransitiveConstraint_isSparseProlongation s)
    (fun h ↦ ((isSparseProlongation_iff s).mp h).1) G₁ G₂ G₃ h₁₂ h₂₃

private theorem expDiffDistAtAlpha_one_symm
    {V : Type*} [Fintype V] [DecidableEq V] {C : Matrix V V ℝ → Prop}
    (hSymm : ∀ P : Matrix V V ℝ, C P ↔ C P.transpose)
    (G₁ G₂ : SimpleGraph V) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    expDiffDistAtAlpha C G₁ G₂ 1 = expDiffDistAtAlpha C G₂ G₁ 1 := by
  rw [expDiffDistAtAlpha_def, expDiffDistAtAlpha_def]
  have hat : ∀ t : ℝ, expDiffDistAtTimeAlpha C G₁ G₂ t 1 =
      expDiffDistAtTimeAlpha C G₂ G₁ t 1 := fun t ↦ by
    rw [expDiffDistAtTimeAlpha_def, expDiffDistAtTimeAlpha_def]
    congr 1; ext r
    constructor
    · rintro ⟨P, hP, rfl⟩
      have h := expDiffObj_inv_transpose G₁ G₂ t 1 P
      rw [div_one] at h
      exact ⟨P.transpose, (hSymm P).mp hP, h.symm⟩
    · rintro ⟨Q, hQ, rfl⟩
      have h := expDiffObj_inv_transpose G₂ G₁ t 1 Q
      rw [div_one] at h
      exact ⟨Q.transpose, (hSymm Q.transpose).mpr (by rwa [Matrix.transpose_transpose]), h.symm⟩
  simp_rw [hat]

private theorem isPseudometric_expDiffDistAtAlpha_one_of.{u}
    {C : ∀ {W₁ W₂ : Type u} [Fintype W₁] [Fintype W₂] [DecidableEq W₁] [DecidableEq W₂],
      Matrix W₂ W₁ ℝ → Prop}
    (hTrans : IsTransitiveConstraint C)
    (hOrtho : ∀ {W₁ W₂ : Type u} [Fintype W₁] [Fintype W₂] [DecidableEq W₁] [DecidableEq W₂]
      {P : Matrix W₂ W₁ ℝ}, C P → IsOrthoProlongation P)
    (V : Type u) [Fintype V] [DecidableEq V]
    (hSymm : ∀ P : Matrix V V ℝ, C P ↔ C P.transpose)
    (hNe : ∃ P : Matrix V V ℝ, C P) :
    IsPseudometric fun G₁ G₂ : SimpleGraph V ↦
      @Real.sqrt (@expDiffDistAtAlpha V V _ _ _ _ C G₁ G₂
        (Classical.decRel G₁.Adj) (Classical.decRel G₂.Adj) 1) := by
  rw [isPseudometric_iff, isPremetric_iff]
  refine ⟨⟨fun _ _ ↦ Real.sqrt_nonneg _, fun G₁ G₂ ↦ ?_⟩, fun G₁ G₂ G₃ ↦ ?_⟩
  · let _ := Classical.decRel G₁.Adj
    let _ := Classical.decRel G₂.Adj
    congr 1
    exact expDiffDistAtAlpha_one_symm hSymm G₁ G₂
  · exact @expDiffDistAtAlpha_one_triangle.{u} V V V _ _ _ _ _ _ C hTrans hOrtho G₁ G₂ G₃
      (Classical.decRel G₁.Adj) (Classical.decRel G₂.Adj) (Classical.decRel G₃.Adj) hNe hNe

/-- On graphs over a common finite vertex set `V`, `D(·, · | α = 1)` under `IsOrthoProlongation`
forms a pseudometric (`GDWEC.tex:484`, `584-609`). -/
theorem isPseudometric_expDiffDistAtAlpha_one_isOrthoProlongation
    (V : Type*) [Fintype V] [DecidableEq V] :
    IsPseudometric fun G₁ G₂ : SimpleGraph V ↦
      @Real.sqrt (@expDiffDistAtAlpha V V _ _ _ _ IsOrthoProlongation G₁ G₂
        (Classical.decRel G₁.Adj) (Classical.decRel G₂.Adj) 1) :=
  isPseudometric_expDiffDistAtAlpha_one_of isTransitiveConstraint_isOrthoProlongation
    (fun h ↦ h) V (isOrthoProlongation_transpose_iff_of_card_eq rfl) ⟨1, isOrthoProlongation_one V⟩

/-- On graphs over a subsingleton finite vertex set `V` (`|V| ≤ 1`), `D(·, · | α = 1)` under
`IsSparseProlongation s` forms a pseudometric (`GDWEC.tex:490`). -/
theorem isPseudometric_expDiffDistAtAlpha_one_isSparseProlongation
    (s : ℝ) (V : Type*) [Fintype V] [DecidableEq V] [Subsingleton V] :
    IsPseudometric fun G₁ G₂ : SimpleGraph V ↦
      @Real.sqrt (@expDiffDistAtAlpha V V _ _ _ _ (IsSparseProlongation s) G₁ G₂
        (Classical.decRel G₁.Adj) (Classical.decRel G₂.Adj) 1) :=
  isPseudometric_expDiffDistAtAlpha_one_of (isTransitiveConstraint_isSparseProlongation s)
    (fun h ↦ ((isSparseProlongation_iff s).mp h).1) V
    (isSparseProlongation_transpose_iff_of_card_eq s rfl) ⟨1, isSparseProlongation_one s V⟩

/-- Mathlib `PseudoMetric` structure on `SimpleGraph V` induced by `D(·, · | α = 1)` under
`IsOrthoProlongation` (`GDWEC.tex:484`, `584-609`). -/
@[expose] noncomputable def expDiffAtAlphaOnePseudoMetric
    (V : Type*) [Fintype V] [DecidableEq V] : PseudoMetric (SimpleGraph V) ℝ where
  toFun G₁ G₂ := @Real.sqrt (@expDiffDistAtAlpha V V _ _ _ _ IsOrthoProlongation G₁ G₂
    (Classical.decRel G₁.Adj) (Classical.decRel G₂.Adj) 1)
  refl' G := by
    rw [@expDiffDistAtAlpha_one_self V _ _ IsOrthoProlongation
      (isOrthoProlongation_one V) G (Classical.decRel G.Adj), Real.sqrt_zero]
  symm' G₁ G₂ := by
    let _ := Classical.decRel G₁.Adj
    let _ := Classical.decRel G₂.Adj
    congr 1
    exact expDiffDistAtAlpha_one_symm (isOrthoProlongation_transpose_iff_of_card_eq rfl) G₁ G₂
  triangle' G₁ G₂ G₃ :=
    @expDiffDistAtAlpha_one_triangle_isOrthoProlongation V V V _ _ _ _ _ _ G₁ G₂ G₃
      (Classical.decRel G₁.Adj) (Classical.decRel G₂.Adj) (Classical.decRel G₃.Adj)
      le_rfl le_rfl

/-- Evaluation of `expDiffAtAlphaOnePseudoMetric`. -/
@[simp] theorem expDiffAtAlphaOnePseudoMetric_apply
    (V : Type*) [Fintype V] [DecidableEq V] (G₁ G₂ : SimpleGraph V) :
    expDiffAtAlphaOnePseudoMetric V G₁ G₂ =
      @Real.sqrt (@expDiffDistAtAlpha V V _ _ _ _ IsOrthoProlongation G₁ G₂
        (Classical.decRel G₁.Adj) (Classical.decRel G₂.Adj) 1) := rfl

end ConstantAlphaExponential

end Papers.arxiv_1909_04203

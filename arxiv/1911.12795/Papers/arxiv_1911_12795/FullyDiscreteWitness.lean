module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Danumjaya, K. Balaje, "Discontinuous
   Galerkin Finite Element Methods for 1D Rosenau Equation", arXiv:1911.12795v1,
   https://arxiv.org/abs/1911.12795v1. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_1911_12795.BenchmarkAndWitness
public import Papers.arxiv_1911_12795.FullyDiscreteError

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Joint Non-Vacuity Witness for Semidiscrete and Fully Discrete Rosenau Error Estimates

This module extends the concrete `(0, 1)` non-degenerate benchmark witness of
`BenchmarkAndWitness` (`N = 2`, `h = 1 / 2`, `k = 3`, `s = 4`, `clampedWitness(x) = x^2 (1 - x)^2`)
to verify that the hypotheses and conclusions of the repaired Theorem 4.1
(`backwardEuler_apriori_bound`), Theorem 3.2 (`semidiscrete_error_of_three_le` and
`semidiscrete_error_of_five_le`), and Theorem 4.2 (`fullyDiscrete_error_of_three_le` and
`fullyDiscrete_error_of_five_le`) hold jointly on a strictly non-degenerate domain object with
nonzero solution and strictly positive `L²` and DG-energy discretization errors:

1. **Strict approximation-error positivity**: `clampedWitness_sub_brokenPoly_energySq_pos` and
   `clampedWitness_sub_brokenPoly_pos` prove `0 < ‖brokenHsOfGlobal ... clampedWitness - v‖` and
   `0 < ‖brokenHsOfGlobal ... clampedWitness - v‖_ℰ` for every cubic DG test function
   `v ∈ BrokenHsPolySpace witnessSubdiv_strict 4 3`.
2. **Joint semidiscrete and backward Euler non-vacuity**:
   `fullyDiscrete_joint_witness_of_three_le`, `fullyDiscrete_joint_witness_beta_three`, and
   `fullyDiscrete_joint_witness_beta_five` exhibit `σ₀, σ₁ > 0`, `M ≥ 1`, `Δt = 1 / M > 0`,
   `U _ = wheelerProj ... clampedWitness ≠ 0`, `e_n ≠ 0` (`0 < ‖e_n‖`, `0 < ‖e_n‖_ℰ`),
   satisfying all standing hypotheses and bounds simultaneously for `β = 3` and `β = 5`.

## Main declarations

* `clampedWitness_sub_brokenPoly_energySq_pos`, `clampedWitness_sub_brokenPoly_pos`
* `fullyDiscrete_joint_witness_of_three_le`
* `fullyDiscrete_joint_witness_beta_three`, `fullyDiscrete_joint_witness_beta_five`

## Source correspondence

* `main.tex` (`arXiv:1911.12795v1`, Sections 3–4, lines 348–919):
  jointly inhabits Theorem 3.2, repaired Theorem 4.1, and Theorem 4.2 on `(0, 1)` with `k = 3`
  for `β = 3` and `β = 5`.
-/

public section

noncomputable section

namespace Papers.arxiv_1911_12795

open Filter MeasureTheory NumericalAnalysis.DiscontinuousGalerkin Polynomial Set
open scoped ContDiff ENNReal NNReal Polynomial Topology

private lemma clampedWitness_deriv2_ae_eq_cell0 :
    (wkpIntervalDeriv (witnessSubdiv (0 : Fin 2).castSucc) (witnessSubdiv (0 : Fin 2).succ)
        ⌊(4 : ℝ)⌋₊ 2
        (brokenCell witnessSubdiv_strict 0
          (brokenHsOfGlobal witnessSubdiv_strict 4 clampedWitness)).1 : ℝ → ℝ) =ᵐ[
        volume.restrict (Ioo (witnessSubdiv (0 : Fin 2).castSucc)
          (witnessSubdiv (0 : Fin 2).succ))]
      fun t ↦ (Polynomial.derivative^[2] witnessPoly).eval t := by
  have hca : (0 : ℝ) ≤ witnessSubdiv (0 : Fin 2).castSucc :=
    (witnessSubdiv_strict.isIntervalSubdivision.mem_Icc (0 : Fin 2).castSucc).1
  have hdb : witnessSubdiv (0 : Fin 2).succ ≤ 1 :=
    (witnessSubdiv_strict.isIntervalSubdivision.mem_Icc (0 : Fin 2).succ).2
  have hcd := witnessSubdiv_strict.apply_castSucc_lt_succ 0
  have h01 : (0 : ℝ) < 1 := by norm_num
  have hae := wkpIntervalDeriv_ae_eq_intervalHsTrace hcd (by norm_num : (0 : ℝ) ≤ 4)
    (j := 2) (by norm_num)
    (brokenCell witnessSubdiv_strict 0 (brokenHsOfGlobal witnessSubdiv_strict 4 clampedWitness))
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with t ht htI
  rw [ht, brokenCell_brokenHsOfGlobal,
    intervalHsTrace_intervalHsRestrict hca hcd hdb (by norm_num) (by norm_num) clampedWitness,
    clampedWitness_def, intervalHsTrace_intervalHsOfPolynomial h01 (by norm_num) (by norm_num)]
  rw [congrArg Subtype.val (projIcc_of_mem hcd.le (Ioo_subset_Icc_self htI))]

private lemma polyTuple_deriv2_ae_eq_cell0 (P : Fin 2 → Polynomial.degreeLE ℝ 3) :
    (wkpIntervalDeriv (witnessSubdiv (0 : Fin 2).castSucc) (witnessSubdiv (0 : Fin 2).succ)
        ⌊(4 : ℝ)⌋₊ 2
        (brokenCell witnessSubdiv_strict 0
          (brokenPolyOfTuple witnessSubdiv_strict 4 3 P).1).1 : ℝ → ℝ) =ᵐ[
        volume.restrict (Ioo (witnessSubdiv (0 : Fin 2).castSucc)
          (witnessSubdiv (0 : Fin 2).succ))]
      fun t ↦ (Polynomial.derivative^[2] (P 0).1).eval t := by
  have hcd := witnessSubdiv_strict.apply_castSucc_lt_succ 0
  have hae := wkpIntervalDeriv_ae_eq_intervalHsTrace hcd (by norm_num : (0 : ℝ) ≤ 4)
    (j := 2) (by norm_num)
    (brokenCell witnessSubdiv_strict 0 (brokenPolyOfTuple witnessSubdiv_strict 4 3 P).1)
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with t ht htI
  rw [ht, brokenCell_brokenPolyOfTuple,
    intervalHsTrace_intervalHsOfPolynomial hcd (by norm_num) (by norm_num)]
  rw [congrArg Subtype.val (projIcc_of_mem hcd.le (Ioo_subset_Icc_self htI))]

private lemma poly_deriv_iter_sub (n : ℕ) (p q : ℝ[X]) :
    Polynomial.derivative^[n] (p - q) =
      Polynomial.derivative^[n] p - Polynomial.derivative^[n] q := by
  induction n generalizing p q with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply, Polynomial.derivative_sub]
    exact ih _ _

private lemma iterate_four_deriv_witnessPoly_ne_zero :
    Polynomial.derivative^[4] witnessPoly ≠ 0 := by
  intro hz
  have h24 : (Polynomial.derivative^[4] witnessPoly).eval 0 = 24 := by
    have hexp : witnessPoly = Polynomial.X ^ 4 - 2 * Polynomial.X ^ 3 + Polynomial.X ^ 2 := by
      rw [witnessPoly_def]; ring
    rw [hexp]
    simp [Function.iterate_succ, Function.comp_apply]
    norm_num
  rw [hz] at h24
  norm_num at h24

/-- Strict positivity of the DG-energy approximation error
`‖brokenHsOfGlobal witnessSubdiv_strict 4 clampedWitness - v.1‖_ℰ²` for every cubic DG
function `v ∈ BrokenHsPolySpace witnessSubdiv_strict 4 3`. -/
theorem clampedWitness_sub_brokenPoly_energySq_pos {β σ₀ σ₁ : ℝ}
    (hσ₀ : 0 ≤ σ₀) (hσ₁ : 0 ≤ σ₁) (v : BrokenHsPolySpace witnessSubdiv_strict 4 3) :
    0 < rosenauEnergyNormSq witnessSubdiv_strict β σ₀ σ₁
      (brokenHsOfGlobal witnessSubdiv_strict 4 clampedWitness - v.1) := by
  set e := brokenHsOfGlobal witnessSubdiv_strict 4 clampedWitness - v.1
  refine lt_of_le_of_ne (rosenauEnergyNormSq_nonneg witnessSubdiv_strict β hσ₀ hσ₁ e) fun hz ↦ ?_
  have hz0 : rosenauEnergyNormSq witnessSubdiv_strict β σ₀ σ₁ e = 0 := hz.symm
  rw [rosenauEnergyNormSq_def] at hz0
  have hh_pos := meshSize_pos witnessSubdiv_strict
  have hj_nn : 0 ≤ ∑ n : Fin 3,
      (σ₀ / (meshSize witnessSubdiv_strict) ^ β * (nodeJump witnessSubdiv_strict 0 n e) ^ 2 +
        σ₁ / meshSize witnessSubdiv_strict * (nodeJump witnessSubdiv_strict 1 n e) ^ 2) :=
    Finset.sum_nonneg fun _ _ ↦ by
      have hpow : 0 ≤ (meshSize witnessSubdiv_strict) ^ β := Real.rpow_nonneg hh_pos.le β
      positivity
  have hvol_nn : ∀ i : Fin 2, 0 ≤ ∫ t in Ioo (witnessSubdiv i.castSucc) (witnessSubdiv i.succ),
      (wkpIntervalDeriv (witnessSubdiv i.castSucc) (witnessSubdiv i.succ) ⌊(4 : ℝ)⌋₊ 2
        (brokenCell witnessSubdiv_strict i e).1 t) ^ 2 :=
    fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hcell0_zero : ∫ t in Ioo (witnessSubdiv (0 : Fin 2).castSucc)
      (witnessSubdiv (0 : Fin 2).succ),
      (wkpIntervalDeriv (witnessSubdiv (0 : Fin 2).castSucc) (witnessSubdiv (0 : Fin 2).succ)
        ⌊(4 : ℝ)⌋₊ 2 (brokenCell witnessSubdiv_strict 0 e).1 t) ^ 2 = 0 := by
    have hsum_le : ∑ i : Fin 2, ∫ t in Ioo (witnessSubdiv i.castSucc) (witnessSubdiv i.succ),
        (wkpIntervalDeriv (witnessSubdiv i.castSucc) (witnessSubdiv i.succ) ⌊(4 : ℝ)⌋₊ 2
          (brokenCell witnessSubdiv_strict i e).1 t) ^ 2 ≤ 0 := by
      linarith
    have h0_le := Finset.single_le_sum (fun i _ ↦ hvol_nn i) (Finset.mem_univ (0 : Fin 2))
    linarith [hvol_nn 0]
  set f0 := wkpIntervalDeriv (witnessSubdiv (0 : Fin 2).castSucc) (witnessSubdiv (0 : Fin 2).succ)
    ⌊(4 : ℝ)⌋₊ 2 (brokenCell witnessSubdiv_strict 0 e).1
  have hf0_ae0 : (f0 : ℝ → ℝ) =ᵐ[
      volume.restrict (Ioo (witnessSubdiv (0 : Fin 2).castSucc) (witnessSubdiv (0 : Fin 2).succ))]
      0 := by
    have hint_sq : IntegrableOn (fun t ↦ (f0 t) ^ 2)
        (Ioo (witnessSubdiv (0 : Fin 2).castSucc) (witnessSubdiv (0 : Fin 2).succ)) volume :=
      ((Lp.memLp f0).integrable_mul (Lp.memLp f0)).congr
        (ae_of_all _ fun y ↦ by simp [sq])
    have hsq_ae := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
      hint_sq).mp hcell0_zero
    filter_upwards [hsq_ae] with t ht
    exact sq_eq_zero_iff.mp ht
  obtain ⟨P, hPv⟩ := brokenPolyOfTuple_surjective witnessSubdiv_strict 4 3 v
  have hf0_sub : f0 =
      wkpIntervalDeriv (witnessSubdiv (0 : Fin 2).castSucc) (witnessSubdiv (0 : Fin 2).succ)
        ⌊(4 : ℝ)⌋₊ 2 (brokenCell witnessSubdiv_strict 0
          (brokenHsOfGlobal witnessSubdiv_strict 4 clampedWitness)).1 -
      wkpIntervalDeriv (witnessSubdiv (0 : Fin 2).castSucc) (witnessSubdiv (0 : Fin 2).succ)
        ⌊(4 : ℝ)⌋₊ 2 (brokenCell witnessSubdiv_strict 0
          (brokenPolyOfTuple witnessSubdiv_strict 4 3 P).1).1 := by
    dsimp [f0, e]
    rw [← hPv, map_sub, Submodule.coe_sub, map_sub]
  have hdiff_ae : (fun t ↦ (Polynomial.derivative^[2] (witnessPoly - (P 0).1)).eval t) =ᵐ[
      volume.restrict (Ioo (witnessSubdiv (0 : Fin 2).castSucc) (witnessSubdiv (0 : Fin 2).succ))]
      0 := by
    filter_upwards [hf0_ae0, clampedWitness_deriv2_ae_eq_cell0, polyTuple_deriv2_ae_eq_cell0 P,
      Lp.coeFn_sub
        (wkpIntervalDeriv (witnessSubdiv (0 : Fin 2).castSucc) (witnessSubdiv (0 : Fin 2).succ)
          ⌊(4 : ℝ)⌋₊ 2 (brokenCell witnessSubdiv_strict 0
            (brokenHsOfGlobal witnessSubdiv_strict 4 clampedWitness)).1)
        (wkpIntervalDeriv (witnessSubdiv (0 : Fin 2).castSucc) (witnessSubdiv (0 : Fin 2).succ)
          ⌊(4 : ℝ)⌋₊ 2 (brokenCell witnessSubdiv_strict 0
            (brokenPolyOfTuple witnessSubdiv_strict 4 3 P).1).1)]
      with t h0 h1 h2 hsub
    have hf0t : f0 t = 0 := h0
    rw [hf0_sub, hsub, Pi.sub_apply, h1, h2] at hf0t
    rw [poly_deriv_iter_sub, Polynomial.eval_sub, hf0t]; rfl
  set Q : ℝ[X] := Polynomial.derivative^[2] (witnessPoly - (P 0).1)
  have hQ_on : EqOn (fun t ↦ Q.eval t) 0
      (Ioo (witnessSubdiv (0 : Fin 2).castSucc) (witnessSubdiv (0 : Fin 2).succ)) :=
    Measure.eqOn_open_of_ae_eq hdiff_ae isOpen_Ioo Q.continuous.continuousOn continuousOn_const
  have hQ_zero : Q = 0 := by
    by_contra hQne
    exact (Ioo_infinite (witnessSubdiv_strict.apply_castSucc_lt_succ 0))
      (Q.roots.toFinset.finite_toSet.subset fun t ht ↦
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQne).mpr (hQ_on ht)))
  have h4_zero : Polynomial.derivative^[4] (witnessPoly - (P 0).1) = 0 := by
    have hcomp : Polynomial.derivative^[4] (witnessPoly - (P 0).1) =
        Polynomial.derivative^[2] Q := rfl
    rw [hcomp, hQ_zero, Function.iterate_fixed Polynomial.derivative_zero]
  have hP0_4 : Polynomial.derivative^[4] (P 0).1 = 0 := by
    refine Polynomial.iterate_derivative_eq_zero ?_
    exact Nat.lt_succ_of_le
      (Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp (P 0).2))
  rw [poly_deriv_iter_sub, hP0_4, sub_zero] at h4_zero
  exact iterate_four_deriv_witnessPoly_ne_zero h4_zero

/-- Strict positivity of both the `L²(0, 1)` norm and the DG-energy norm of the approximation
error `brokenHsOfGlobal witnessSubdiv_strict 4 clampedWitness - v.1` for every cubic DG test
function `v ∈ BrokenHsPolySpace witnessSubdiv_strict 4 3`. -/
theorem clampedWitness_sub_brokenPoly_pos {β σ₀ σ₁ : ℝ} (hσ₀ : 0 ≤ σ₀) (hσ₁ : 0 ≤ σ₁)
    (v : BrokenHsPolySpace witnessSubdiv_strict 4 3) :
    let e := brokenHsOfGlobal witnessSubdiv_strict 4 clampedWitness - v.1
    0 < ‖e.1‖ ∧ 0 < rosenauEnergyNorm witnessSubdiv_strict β σ₀ σ₁ e := by
  intro e
  have hpos := clampedWitness_sub_brokenPoly_energySq_pos (β := β) hσ₀ hσ₁ v
  refine ⟨norm_pos_iff.mpr fun he1 ↦ ?_, ?_⟩
  · have he0 : e = 0 := Subtype.ext he1
    dsimp [e] at he0
    rw [he0, rosenauEnergyNormSq_zero] at hpos
    exact lt_irrefl _ hpos
  · rw [rosenauEnergyNorm_def]
    exact Real.sqrt_pos.mpr hpos

/-- **Joint semidiscrete and backward Euler non-vacuity witness for every `β ≥ 3`**: simultaneously
constructs `(σ₀, σ₁)`, step size `Δt = 1 / M` (`M ≥ 1`), constant-in-time exact solution
`u _ = clampedWitness ≠ 0`, and discrete trajectory `U _ = wheelerProj ... clampedWitness ≠ 0`
satisfying every hypothesis and conclusion of `backwardEuler_apriori_bound` (repaired Theorem 4.1),
`fullyDiscrete_error_of_three_le` (Theorem 4.2), and `semidiscrete_error_of_three_le` (Theorem 3.2),
with strictly positive `L²` and DG-energy errors `0 < ‖e_n‖` and `0 < ‖e_n‖_ℰ`. -/
theorem fullyDiscrete_joint_witness_of_three_le {β : ℝ} (hβ : 3 ≤ β) :
    ∃ (σ₀ σ₁ : ℝ) (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁)
      (hcoerc : ∀ v : BrokenHsPolySpace witnessSubdiv_strict 4 3,
        (1 / 2 : ℝ) * rosenauEnergyNormSq witnessSubdiv_strict β σ₀ σ₁ v.1 ≤
          rosenauBilinear witnessSubdiv_strict β σ₀ σ₁ v.1 v.1)
      (K_step_ap C_ap K_step_fd C_fd C_sd : ℝ) (M : ℕ) (Δt : ℝ),
      0 < K_step_ap ∧ 0 < C_ap ∧ 0 < K_step_fd ∧ 0 < C_fd ∧ 0 < C_sd ∧
      1 ≤ M ∧ 0 < Δt ∧ (M : ℝ) * Δt = 1 ∧
      K_step_ap * Δt ≤ 1 / 2 ∧ K_step_fd * Δt ≤ 1 / 2 ∧
      let u : ℝ → IntervalHs 0 1 4 := fun _ ↦ clampedWitness
      let u_t : ℝ → IntervalHs 0 1 4 := fun _ ↦ 0
      let u_tt : ℝ → IntervalHs 0 1 4 := fun _ ↦ 0
      let U : ℕ → BrokenHsPolySpace witnessSubdiv_strict 4 3 :=
        fun _ ↦ wheelerProj witnessSubdiv_strict β hσ₀ hσ₁ (by norm_num : (7 / 2 : ℝ) < 4) 3
          hcoerc clampedWitness
      let t : ℕ → ℝ := fun n ↦ (n : ℝ) * Δt
      let I_T := ∫ τ in (0 : ℝ)..1, (intervalHsNormSq (u τ) + intervalHsNormSq (u_t τ))
      let I_tt := ∫ τ in (0 : ℝ)..1, intervalHsNormSq (u_tt τ)
      t 0 = 0 ∧ t M = 1 ∧ (∀ n < M, t (n + 1) = t n + Δt) ∧
      clampedWitness ≠ 0 ∧ 0 < I_T ∧
      (∀ n ≤ M, U n ≠ 0 ∧ 0 < rosenauEnergyNorm witnessSubdiv_strict β σ₀ σ₁ (U n).1) ∧
      IsQuasiUniform witnessSubdiv_strict 1 ∧
      (∀ τ : ℝ, IsClamped (witnessSubdiv_strict.lt_of_pos (NeZero.pos 2)) (u τ)) ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, IsRosenauWeakSolAt witnessSubdiv_strict β σ₀ σ₁
        (brokenHsOfGlobal witnessSubdiv_strict 4 (u_t τ))
        (brokenFluxDeriv witnessSubdiv_strict (contDiff_const (c := (0 : ℝ)))
          (brokenHsOfGlobal witnessSubdiv_strict 4 (u τ)))) ∧
      IsBackwardEulerSol witnessSubdiv_strict β σ₀ σ₁ 0 Δt M U ∧
      IsSemidiscreteSol witnessSubdiv_strict β σ₀ σ₁ 0 1 (fun _ ↦ U 0) 0 ∧
      U 0 = wheelerProj witnessSubdiv_strict β hσ₀ hσ₁ (by norm_num : (7 / 2 : ℝ) < 4) 3
        hcoerc (u 0) ∧
      (∀ n ≤ M,
        let e_n := brokenHsOfGlobal witnessSubdiv_strict 4 (u (t n)) - (U n).1
        0 < ‖e_n.1‖ ∧
        0 < rosenauEnergyNorm witnessSubdiv_strict β σ₀ σ₁ e_n ∧
        ‖(U n).1.1‖ + rosenauEnergyNorm witnessSubdiv_strict β σ₀ σ₁ (U n).1 ≤
          C_ap * rosenauEnergyNorm witnessSubdiv_strict β σ₀ σ₁ (U 0).1 ∧
        rosenauEnergyNorm witnessSubdiv_strict β σ₀ σ₁ e_n ≤
          C_fd * ((meshSize witnessSubdiv_strict) ^ ((4 : ℝ) - 2) * Real.sqrt I_T +
            Δt * Real.sqrt I_tt) ∧
        ‖e_n.1‖ ≤
          C_fd * ((meshSize witnessSubdiv_strict) ^ ((4 : ℝ) + min 0 (β - 5) / 2) * Real.sqrt I_T +
            Δt * Real.sqrt I_tt)) ∧
      (∀ τ ∈ Icc (0 : ℝ) 1,
        let e_τ := brokenHsOfGlobal witnessSubdiv_strict 4 (u τ) - (U 0).1
        rosenauEnergyNorm witnessSubdiv_strict β σ₀ σ₁ e_τ ≤
          C_sd * (meshSize witnessSubdiv_strict) ^ ((4 : ℝ) - 2) * Real.sqrt I_T ∧
        ‖e_τ.1‖ ≤
          C_sd * (meshSize witnessSubdiv_strict) ^ ((4 : ℝ) + min 0 (β - 5) / 2) * Real.sqrt I_T) :=
  by
  obtain ⟨σ₀_c, hσ₀_c, σ₁_c, hσ₁_c, hcoerc_gen⟩ :=
    exists_rosenauBilinear_coercive 3 (a := 0) (b := 1) one_pos hβ
  obtain ⟨σ₀_ap, hσ₀_ap, σ₁_ap, hσ₁_ap, hap_gen⟩ :=
    backwardEuler_apriori_bound 3 (a := 0) (b := 1) zero_lt_one one_pos hβ
  set σ₀ := max σ₀_c σ₀_ap
  set σ₁ := max σ₁_c σ₁_ap
  have hσ₀ : 0 < σ₀ := lt_of_lt_of_le hσ₀_c (le_max_left _ _)
  have hσ₁ : 0 < σ₁ := lt_of_lt_of_le hσ₁_c (le_max_left _ _)
  have hcoerc : ∀ v : BrokenHsPolySpace witnessSubdiv_strict 4 3,
      (1 / 2 : ℝ) * rosenauEnergyNormSq witnessSubdiv_strict β σ₀ σ₁ v.1 ≤
        rosenauBilinear witnessSubdiv_strict β σ₀ σ₁ v.1 v.1 :=
    fun v ↦ hcoerc_gen (le_max_left _ _) (le_max_left _ _) witnessSubdiv_strict
      witnessSubdiv_quasiUniform (by norm_num) v
  obtain ⟨K_step_ap, hKap_pos, C_ap, hCap_pos, hap_all⟩ :=
    hap_gen (σ₀ := σ₀) (σ₁ := σ₁) (le_max_right _ _) (le_max_right _ _) le_rfl zero_le_one
  obtain ⟨K_step_fd, hKfd_pos, C_fd, hCfd_pos, hfd_all⟩ :=
    fullyDiscrete_error_of_three_le 3 le_rfl (a := 0) (b := 1) (γ := 1) (β := β)
      zero_lt_one one_pos hβ hσ₀ hσ₁ (by norm_num : (7 / 2 : ℝ) < 4) le_rfl zero_lt_one
  obtain ⟨C_sd, hCsd_pos, hsd_all⟩ :=
    semidiscrete_error_of_three_le 3 le_rfl (a := 0) (b := 1) (γ := 1) (β := β)
      zero_lt_one one_pos hβ hσ₀ hσ₁ (by norm_num : (7 / 2 : ℝ) < 4) le_rfl zero_lt_one
  set K_max := max K_step_ap K_step_fd
  set M : ℕ := Nat.ceil (2 * K_max) + 1
  set Δt : ℝ := (1 : ℝ) / (M : ℝ)
  have hM1 : 1 ≤ M := Nat.le_add_left 1 _
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hΔt_pos : 0 < Δt := by dsimp [Δt]; positivity
  have hMΔt : (M : ℝ) * Δt = 1 := by dsimp [Δt]; field_simp [hM_pos.ne']
  have hceil : 2 * K_max ≤ (M : ℝ) := by
    have h1 : 2 * K_max ≤ (Nat.ceil (2 * K_max) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (2 * K_max) : ℝ) ≤ (M : ℝ) := by dsimp [M]; push_cast; linarith
    exact h1.trans h2
  have hKmax_step : K_max * Δt ≤ 1 / 2 := by
    have h1 : 2 * (K_max * Δt) ≤ (M : ℝ) * Δt :=
      (mul_le_mul_of_nonneg_right hceil hΔt_pos.le).trans_eq' (by ring)
    rw [hMΔt] at h1
    linarith
  have hKap_step : K_step_ap * Δt ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hΔt_pos.le).trans hKmax_step
  have hKfd_step : K_step_fd * Δt ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hΔt_pos.le).trans hKmax_step
  set u : ℝ → IntervalHs 0 1 4 := fun _ ↦ clampedWitness
  set u_t : ℝ → IntervalHs 0 1 4 := fun _ ↦ 0
  set u_tt : ℝ → IntervalHs 0 1 4 := fun _ ↦ 0
  set U : ℕ → BrokenHsPolySpace witnessSubdiv_strict 4 3 :=
    fun _ ↦ wheelerProj witnessSubdiv_strict β hσ₀ hσ₁ (by norm_num : (7 / 2 : ℝ) < 4) 3
      hcoerc clampedWitness
  set t : ℕ → ℝ := fun n ↦ (n : ℝ) * Δt
  have ht0 : t 0 = 0 := by dsimp [t]; simp
  have htM : t M = 1 := by dsimp [t]; exact hMΔt
  have ht_step : ∀ n < M, t (n + 1) = t n + Δt := fun n _ ↦ by
    dsimp [t]; push_cast; ring
  have hu_cl : ∀ τ : ℝ, IsClamped (witnessSubdiv_strict.lt_of_pos (NeZero.pos 2)) (u τ) :=
    fun _ ↦ clampedWitness_isClamped
  have hut_cl : ∀ τ ∈ Icc (0 : ℝ) 1,
      IsClamped (witnessSubdiv_strict.lt_of_pos (NeZero.pos 2)) (u_t τ) :=
    fun _ _ ↦ IsClamped.zero _ 4
  have hudiff : ∀ τ ∈ Icc (0 : ℝ) 1,
      Tendsto (fun r ↦ intervalHsNormSq ((r - τ)⁻¹ • (u r - u τ) - u_t τ)) (𝓝[≠] τ) (𝓝 0) :=
    fun τ _ ↦ by
      rw [show (fun r ↦ intervalHsNormSq ((r - τ)⁻¹ • (u r - u τ) - u_t τ)) = fun _ ↦ 0 from
        funext fun r ↦ by
          dsimp [u, u_t]
          rw [sub_self, smul_zero, sub_zero, intervalHsNormSq_def]
          simp]
      exact tendsto_const_nhds
  have hutdiff : ∀ τ ∈ Icc (0 : ℝ) 1,
      Tendsto (fun r ↦ intervalHsNormSq ((r - τ)⁻¹ • (u_t r - u_t τ) - u_tt τ)) (𝓝[≠] τ) (𝓝 0) :=
    fun _ _ ↦ by simp [u_t, u_tt, intervalHsNormSq_def]
  have hu_int : IntervalIntegrable (fun τ ↦ intervalHsNormSq (u τ)) volume 0 1 := by
    dsimp [u]; exact intervalIntegrable_const
  have hut_int : IntervalIntegrable (fun τ ↦ intervalHsNormSq (u_t τ)) volume 0 1 := by
    dsimp [u_t]; exact intervalIntegrable_const
  have hutt_int : IntervalIntegrable (fun τ ↦ intervalHsNormSq (u_tt τ)) volume 0 1 := by
    dsimp [u_tt]; exact intervalIntegrable_const
  have hflux0 : brokenFluxDeriv witnessSubdiv_strict (f := fun _ : ℝ ↦ (0 : ℝ))
      (contDiff_const (c := (0 : ℝ)))
      (brokenHsOfGlobal witnessSubdiv_strict 4 clampedWitness) = 0 := by
    apply Lp.ext
    have hc : ∀ i : Fin 2,
        ((brokenFluxDeriv witnessSubdiv_strict (f := fun _ : ℝ ↦ (0 : ℝ))
          (contDiff_const (c := (0 : ℝ)))
          (brokenHsOfGlobal witnessSubdiv_strict 4 clampedWitness) :
          Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) : ℝ → ℝ) =ᵐ[
          volume.restrict (Ioo (witnessSubdiv i.castSucc) (witnessSubdiv i.succ))]
          fun _ ↦ (0 : ℝ) :=
      fun i ↦ by
        filter_upwards [brokenFluxDeriv_ae_eq_cell witnessSubdiv_strict
          (contDiff_const (c := (0 : ℝ)))
          (brokenHsOfGlobal witnessSubdiv_strict 4 clampedWitness) i] with y hy
        rw [hy, deriv_const', zero_mul]
    have hu : ((brokenFluxDeriv witnessSubdiv_strict (f := fun _ : ℝ ↦ (0 : ℝ))
          (contDiff_const (c := (0 : ℝ)))
          (brokenHsOfGlobal witnessSubdiv_strict 4 clampedWitness) :
          Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) : ℝ → ℝ) =ᵐ[
          volume.restrict (⋃ i : Fin 2, Ioo (witnessSubdiv i.castSucc) (witnessSubdiv i.succ))]
          fun _ ↦ (0 : ℝ) :=
      (ae_restrict_iUnion_iff _ _).mpr hc
    rw [Measure.restrict_congr_set (iUnion_cells_ae_eq_Ioo witnessSubdiv_strict)] at hu
    exact hu.trans (Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))).symm
  have hweak : ∀ τ ∈ Icc (0 : ℝ) 1, IsRosenauWeakSolAt witnessSubdiv_strict β σ₀ σ₁
      (brokenHsOfGlobal witnessSubdiv_strict 4 (u_t τ))
      (brokenFluxDeriv witnessSubdiv_strict (contDiff_const (c := (0 : ℝ)))
        (brokenHsOfGlobal witnessSubdiv_strict 4 (u τ))) := fun τ _ ↦ by
    dsimp [u, u_t]
    rw [map_zero, hflux0]
    exact isRosenauWeakSolAt_zero witnessSubdiv_strict β σ₀ σ₁
  have hbe : IsBackwardEulerSol witnessSubdiv_strict β σ₀ σ₁ 0 Δt M U :=
    isBackwardEulerSol_const_zero_flux witnessSubdiv_strict β σ₀ σ₁ Δt M _
  have hsemi : IsSemidiscreteSol witnessSubdiv_strict β σ₀ σ₁ 0 1 (fun _ ↦ U 0) 0 :=
    isSemidiscreteSol_const_zero_flux witnessSubdiv_strict β σ₀ σ₁ 1 (U 0)
  have hU_ne : U 0 ≠ 0 := wheelerProj_clampedWitness_ne_zero hσ₀ hσ₁ hcoerc
  have hU_en_pos : 0 < rosenauEnergyNorm witnessSubdiv_strict β σ₀ σ₁ (U 0).1 := by
    rw [rosenauEnergyNorm_def]
    refine Real.sqrt_pos.mpr (lt_of_le_of_ne
      (rosenauEnergyNormSq_nonneg witnessSubdiv_strict β hσ₀.le hσ₁.le (U 0).1) fun heq ↦ ?_)
    exact hU_ne (eq_zero_of_rosenauEnergyNormSq_eq_zero witnessSubdiv_strict β hσ₀ hσ₁
      (by norm_num) (U 0) heq.symm)
  have hI_T_pos :
      0 < ∫ τ in (0 : ℝ)..1, (intervalHsNormSq (u τ) + intervalHsNormSq (u_t τ)) := by
    have hut0 : intervalHsNormSq (0 : IntervalHs 0 1 4) = 0 := by
      rw [intervalHsNormSq_def]; simp
    have heq : (fun τ : ℝ ↦ intervalHsNormSq (u τ) + intervalHsNormSq (u_t τ)) =
        fun _ ↦ intervalHsNormSq clampedWitness := by
      ext τ; dsimp [u, u_t]; rw [hut0, add_zero]
    rw [heq, intervalIntegral.integral_const, sub_zero, one_smul]
    exact clampedWitness_normSq_pos
  have hμ : min (((3 : ℕ) : ℝ) + 1) (4 : ℝ) = 4 := by norm_num
  have hap_res := hap_all witnessSubdiv_strict witnessSubdiv_quasiUniform (by norm_num)
    (fun _ ↦ by simp) hΔt_pos hKap_step hMΔt.le hbe
  have hfd_res := hfd_all witnessSubdiv_strict witnessSubdiv_quasiUniform hcoerc
    (fun _ ↦ hasDerivAt_const _ (0 : ℝ)) (contDiff_const (c := (0 : ℝ))) (fun _ ↦ by simp)
    hu_cl hudiff hutdiff hu_int hut_int hutt_int hweak hΔt_pos hKfd_step hMΔt.le ht0 ht_step
    hbe rfl
  have hsd_res := hsd_all witnessSubdiv_strict witnessSubdiv_quasiUniform hcoerc
    (fun _ ↦ hasDerivAt_const _ (0 : ℝ)) (contDiff_const (c := (0 : ℝ))) (fun _ ↦ by simp)
    hu_cl hut_cl hudiff hu_int hut_int hweak hsemi rfl
  refine ⟨σ₀, σ₁, hσ₀, hσ₁, hcoerc, K_step_ap, C_ap, K_step_fd, C_fd, C_sd, M, Δt,
    hKap_pos, hCap_pos, hKfd_pos, hCfd_pos, hCsd_pos, hM1, hΔt_pos, hMΔt, hKap_step, hKfd_step,
    ht0, htM, ht_step, clampedWitness_ne_zero, hI_T_pos,
    fun n _ ↦ ⟨hU_ne, hU_en_pos⟩, witnessSubdiv_quasiUniform, hu_cl, hweak, hbe, hsemi, rfl,
    fun n hn ↦ ?_, fun τ hτ ↦ ?_⟩
  · have herr_pos := clampedWitness_sub_brokenPoly_pos (β := β) hσ₀.le hσ₁.le (U n)
    have hfd_n := hfd_res n hn
    rw [hμ] at hfd_n
    exact ⟨herr_pos.1, herr_pos.2, hap_res n hn, hfd_n.1, hfd_n.2⟩
  · have hsd_t := hsd_res τ hτ
    rw [hμ] at hsd_t
    exact hsd_t

/-- Joint semidiscrete and backward Euler non-vacuity witness instantiated at `β = 3`
(`h = 1 / 2`). -/
theorem fullyDiscrete_joint_witness_beta_three :
    ∃ (σ₀ σ₁ : ℝ) (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁)
      (hcoerc : ∀ v : BrokenHsPolySpace witnessSubdiv_strict 4 3,
        (1 / 2 : ℝ) * rosenauEnergyNormSq witnessSubdiv_strict 3 σ₀ σ₁ v.1 ≤
          rosenauBilinear witnessSubdiv_strict 3 σ₀ σ₁ v.1 v.1)
      (K_step_ap C_ap K_step_fd C_fd C_sd : ℝ) (M : ℕ) (Δt : ℝ),
      0 < K_step_ap ∧ 0 < C_ap ∧ 0 < K_step_fd ∧ 0 < C_fd ∧ 0 < C_sd ∧
      1 ≤ M ∧ 0 < Δt ∧ (M : ℝ) * Δt = 1 ∧
      K_step_ap * Δt ≤ 1 / 2 ∧ K_step_fd * Δt ≤ 1 / 2 ∧
      let U_0 := wheelerProj witnessSubdiv_strict 3 hσ₀ hσ₁ (by norm_num : (7 / 2 : ℝ) < 4) 3
        hcoerc clampedWitness
      let e_0 := brokenHsOfGlobal witnessSubdiv_strict 4 clampedWitness - U_0.1
      clampedWitness ≠ 0 ∧ U_0 ≠ 0 ∧ 0 < ‖e_0.1‖ ∧
      0 < rosenauEnergyNorm witnessSubdiv_strict 3 σ₀ σ₁ e_0 ∧
      IsBackwardEulerSol witnessSubdiv_strict 3 σ₀ σ₁ 0 Δt M (fun _ ↦ U_0) ∧
      IsSemidiscreteSol witnessSubdiv_strict 3 σ₀ σ₁ 0 1 (fun _ ↦ U_0) 0 ∧
      ‖U_0.1.1‖ + rosenauEnergyNorm witnessSubdiv_strict 3 σ₀ σ₁ U_0.1 ≤
        C_ap * rosenauEnergyNorm witnessSubdiv_strict 3 σ₀ σ₁ U_0.1 ∧
      rosenauEnergyNorm witnessSubdiv_strict 3 σ₀ σ₁ e_0 ≤
        C_fd * (1 / 2 : ℝ) ^ (2 : ℝ) * Real.sqrt (intervalHsNormSq clampedWitness) ∧
      ‖e_0.1‖ ≤
        C_fd * (1 / 2 : ℝ) ^ (3 : ℝ) * Real.sqrt (intervalHsNormSq clampedWitness) ∧
      rosenauEnergyNorm witnessSubdiv_strict 3 σ₀ σ₁ e_0 ≤
        C_sd * (1 / 2 : ℝ) ^ (2 : ℝ) * Real.sqrt (intervalHsNormSq clampedWitness) ∧
      ‖e_0.1‖ ≤
        C_sd * (1 / 2 : ℝ) ^ (3 : ℝ) * Real.sqrt (intervalHsNormSq clampedWitness) := by
  obtain ⟨σ₀, σ₁, hσ₀, hσ₁, hcoerc, K_step_ap, C_ap, K_step_fd, C_fd, C_sd, M, Δt,
    hKap_pos, hCap_pos, hKfd_pos, hCfd_pos, hCsd_pos, hM1, hΔt_pos, hMΔt, hKap_step, hKfd_step,
    _, _, _, hcl_ne, _, hU_pos, _, _, _, hbe, hsemi, _, hfd_all, hsd_all⟩ :=
    fullyDiscrete_joint_witness_of_three_le (β := 3) le_rfl
  have hIT_eq : (∫ τ in (0 : ℝ)..1,
      (intervalHsNormSq clampedWitness + intervalHsNormSq (0 : IntervalHs 0 1 4))) =
      intervalHsNormSq clampedWitness := by
    have hz : intervalHsNormSq (0 : IntervalHs 0 1 4) = 0 := by rw [intervalHsNormSq_def]; simp
    simp [hz]
  have hItt_eq : (∫ τ in (0 : ℝ)..1, intervalHsNormSq (0 : IntervalHs 0 1 4)) = 0 := by
    have hz : intervalHsNormSq (0 : IntervalHs 0 1 4) = 0 := by rw [intervalHsNormSq_def]; simp
    simp [hz]
  obtain ⟨he_l2, he_en, hap0, hfd_en, hfd_l2⟩ := hfd_all 0 (Nat.zero_le M)
  obtain ⟨hsd_en, hsd_l2⟩ := hsd_all 0 ⟨le_rfl, zero_le_one⟩
  rw [witnessSubdiv_meshSize, hIT_eq, hItt_eq, Real.sqrt_zero, mul_zero, add_zero] at hfd_en hfd_l2
  rw [witnessSubdiv_meshSize, hIT_eq] at hsd_en hsd_l2
  have hpow2 : (4 : ℝ) - 2 = (2 : ℝ) := by norm_num
  have hpow3 : (4 : ℝ) + min (0 : ℝ) ((3 : ℝ) - 5) / 2 = (3 : ℝ) := by norm_num
  rw [hpow2] at hfd_en hsd_en
  rw [hpow3] at hfd_l2 hsd_l2
  refine ⟨σ₀, σ₁, hσ₀, hσ₁, hcoerc, K_step_ap, C_ap, K_step_fd, C_fd, C_sd, M, Δt,
    hKap_pos, hCap_pos, hKfd_pos, hCfd_pos, hCsd_pos, hM1, hΔt_pos, hMΔt, hKap_step, hKfd_step,
    hcl_ne, (hU_pos 0 (Nat.zero_le M)).1, he_l2, he_en, hbe, hsemi, hap0,
    by simpa only [mul_assoc] using hfd_en, by simpa only [mul_assoc] using hfd_l2,
    hsd_en, hsd_l2⟩

/-- Joint semidiscrete and backward Euler non-vacuity witness instantiated at `β = 5` (`h = 1 / 2`,
achieving optimal `O(h^4)` `L²` order). -/
theorem fullyDiscrete_joint_witness_beta_five :
    ∃ (σ₀ σ₁ : ℝ) (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁)
      (hcoerc : ∀ v : BrokenHsPolySpace witnessSubdiv_strict 4 3,
        (1 / 2 : ℝ) * rosenauEnergyNormSq witnessSubdiv_strict 5 σ₀ σ₁ v.1 ≤
          rosenauBilinear witnessSubdiv_strict 5 σ₀ σ₁ v.1 v.1)
      (K_step_ap C_ap K_step_fd C_fd C_sd : ℝ) (M : ℕ) (Δt : ℝ),
      0 < K_step_ap ∧ 0 < C_ap ∧ 0 < K_step_fd ∧ 0 < C_fd ∧ 0 < C_sd ∧
      1 ≤ M ∧ 0 < Δt ∧ (M : ℝ) * Δt = 1 ∧
      K_step_ap * Δt ≤ 1 / 2 ∧ K_step_fd * Δt ≤ 1 / 2 ∧
      let U_0 := wheelerProj witnessSubdiv_strict 5 hσ₀ hσ₁ (by norm_num : (7 / 2 : ℝ) < 4) 3
        hcoerc clampedWitness
      let e_0 := brokenHsOfGlobal witnessSubdiv_strict 4 clampedWitness - U_0.1
      clampedWitness ≠ 0 ∧ U_0 ≠ 0 ∧ 0 < ‖e_0.1‖ ∧
      0 < rosenauEnergyNorm witnessSubdiv_strict 5 σ₀ σ₁ e_0 ∧
      IsBackwardEulerSol witnessSubdiv_strict 5 σ₀ σ₁ 0 Δt M (fun _ ↦ U_0) ∧
      IsSemidiscreteSol witnessSubdiv_strict 5 σ₀ σ₁ 0 1 (fun _ ↦ U_0) 0 ∧
      ‖U_0.1.1‖ + rosenauEnergyNorm witnessSubdiv_strict 5 σ₀ σ₁ U_0.1 ≤
        C_ap * rosenauEnergyNorm witnessSubdiv_strict 5 σ₀ σ₁ U_0.1 ∧
      rosenauEnergyNorm witnessSubdiv_strict 5 σ₀ σ₁ e_0 ≤
        C_fd * (1 / 2 : ℝ) ^ (2 : ℝ) * Real.sqrt (intervalHsNormSq clampedWitness) ∧
      ‖e_0.1‖ ≤
        C_fd * (1 / 2 : ℝ) ^ (4 : ℝ) * Real.sqrt (intervalHsNormSq clampedWitness) ∧
      rosenauEnergyNorm witnessSubdiv_strict 5 σ₀ σ₁ e_0 ≤
        C_sd * (1 / 2 : ℝ) ^ (2 : ℝ) * Real.sqrt (intervalHsNormSq clampedWitness) ∧
      ‖e_0.1‖ ≤
        C_sd * (1 / 2 : ℝ) ^ (4 : ℝ) * Real.sqrt (intervalHsNormSq clampedWitness) := by
  obtain ⟨σ₀, σ₁, hσ₀, hσ₁, hcoerc, K_step_ap, C_ap, K_step_fd, C_fd, C_sd, M, Δt,
    hKap_pos, hCap_pos, hKfd_pos, hCfd_pos, hCsd_pos, hM1, hΔt_pos, hMΔt, hKap_step, hKfd_step,
    _, _, _, hcl_ne, _, hU_pos, _, _, _, hbe, hsemi, _, hfd_all, hsd_all⟩ :=
    fullyDiscrete_joint_witness_of_three_le (β := 5) (by norm_num)
  have hIT_eq : (∫ τ in (0 : ℝ)..1,
      (intervalHsNormSq clampedWitness + intervalHsNormSq (0 : IntervalHs 0 1 4))) =
      intervalHsNormSq clampedWitness := by
    have hz : intervalHsNormSq (0 : IntervalHs 0 1 4) = 0 := by rw [intervalHsNormSq_def]; simp
    simp [hz]
  have hItt_eq : (∫ τ in (0 : ℝ)..1, intervalHsNormSq (0 : IntervalHs 0 1 4)) = 0 := by
    have hz : intervalHsNormSq (0 : IntervalHs 0 1 4) = 0 := by rw [intervalHsNormSq_def]; simp
    simp [hz]
  obtain ⟨he_l2, he_en, hap0, hfd_en, hfd_l2⟩ := hfd_all 0 (Nat.zero_le M)
  obtain ⟨hsd_en, hsd_l2⟩ := hsd_all 0 ⟨le_rfl, zero_le_one⟩
  rw [witnessSubdiv_meshSize, hIT_eq, hItt_eq, Real.sqrt_zero, mul_zero, add_zero] at hfd_en hfd_l2
  rw [witnessSubdiv_meshSize, hIT_eq] at hsd_en hsd_l2
  have hpow2 : (4 : ℝ) - 2 = (2 : ℝ) := by norm_num
  have hpow4 : (4 : ℝ) + min (0 : ℝ) ((5 : ℝ) - 5) / 2 = (4 : ℝ) := by norm_num
  rw [hpow2] at hfd_en hsd_en
  rw [hpow4] at hfd_l2 hsd_l2
  refine ⟨σ₀, σ₁, hσ₀, hσ₁, hcoerc, K_step_ap, C_ap, K_step_fd, C_fd, C_sd, M, Δt,
    hKap_pos, hCap_pos, hKfd_pos, hCfd_pos, hCsd_pos, hM1, hΔt_pos, hMΔt, hKap_step, hKfd_step,
    hcl_ne, (hU_pos 0 (Nat.zero_le M)).1, he_l2, he_en, hbe, hsemi, hap0,
    by simpa only [mul_assoc] using hfd_en, by simpa only [mul_assoc] using hfd_l2,
    hsd_en, hsd_l2⟩

end Papers.arxiv_1911_12795

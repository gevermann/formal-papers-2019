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

public import Papers.arxiv_1911_12795.Consistency
public import Papers.arxiv_1911_12795.SemidiscreteStability
public import Papers.arxiv_1911_12795.WheelerProjection

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Broken Nonlinear Difference IBP Identity and Trace-`H¹` Bounds

Companion to `Papers.arxiv_1911_12795.SemidiscreteError`, establishing the broken nonlinear
flux-difference integration-by-parts identity (Eq. (3.22) of Danumjaya and Balaje,
`arXiv:1911.12795v1`, Section 3.2, line 656) together with reusable cellwise trace-to-`H¹` and
clamped-trace compatibility lemmas shared by both the semidiscrete and fully discrete error
analyses.

## Main declarations

* `brokenNonlinDiffPair`, `brokenNonlinDiffPair_def`, `brokenNonlinDiffPair_eq_ibp`
* `abs_trace_node_sq_le_cell_H1`, `node_trace_sq_sum_le_broken_H1`
* `brokenTrace_clamped_left_right_eq`, `mvt_lip_le`, `finset_cs_abs_pair`

## Source correspondence

* `main.tex` (`arXiv:1911.12795v1`):
  - Eq. (3.22) (line 656): `brokenNonlinDiffPair_eq_ibp`.
  - Section 3.2 & Section 4.2 trace bounds: `abs_trace_node_sq_le_cell_H1`,
    `node_trace_sq_sum_le_broken_H1`.

-/

public section

noncomputable section

namespace Papers.arxiv_1911_12795

open Filter MeasureTheory NumericalAnalysis.DiscontinuousGalerkin Set
open scoped ContDiff ENNReal NNReal Topology

/-! ### 1. Broken Nonlinear Difference Integration by Parts (Eq. (3.22)) -/

/-- Broken nonlinear flux-derivative difference pairing
`(f'(w) w_x - f'(v) v_x, χ) = brokenNonlinDerivPair hx f' w χ - brokenNonlinDerivPair hx f' v χ`. -/
def brokenNonlinDiffPair {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (f' : ℝ → ℝ) {s : ℝ}
    (w v χ : BrokenHs hx s) : ℝ :=
  brokenNonlinDerivPair hx f' w χ - brokenNonlinDerivPair hx f' v χ

/-- Definitional formula for `brokenNonlinDiffPair`. -/
theorem brokenNonlinDiffPair_def {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (f' : ℝ → ℝ) {s : ℝ}
    (w v χ : BrokenHs hx s) :
    brokenNonlinDiffPair hx f' w v χ =
      brokenNonlinDerivPair hx f' w χ - brokenNonlinDerivPair hx f' v χ := by
  rw [brokenNonlinDiffPair]

private lemma nodeAvg_nodeJump_of_cont_comp {N : ℕ} [NeZero N] {a b : ℝ}
    {x : Fin (N + 1) → ℝ} (hx : Order.IsStrictIntervalSubdivision x a b) (f : ℝ → ℝ) {s : ℝ}
    (w v χ : BrokenHs hx s) :
    (∑ i : Fin N,
      ((f (brokenCellTrace hx 0 i w
            ⟨x i.succ, right_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩) -
          f (brokenCellTrace hx 0 i v
            ⟨x i.succ, right_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩)) *
          brokenCellTrace hx 0 i χ
            ⟨x i.succ, right_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩ -
       (f (brokenCellTrace hx 0 i w
            ⟨x i.castSucc, left_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩) -
          f (brokenCellTrace hx 0 i v
            ⟨x i.castSucc, left_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩)) *
          brokenCellTrace hx 0 i χ
            ⟨x i.castSucc, left_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩)) =
    ∑ n : Fin (N + 1),
      if hn0 : n.1 = 0 then
        (f (brokenTraceRight hx 0 0 (NeZero.pos N) w) -
          f (brokenTraceRight hx 0 0 (NeZero.pos N) v)) * nodeJump hx 0 0 χ
      else if hnN : n.1 < N then
        ((1 / 2 : ℝ) *
          ((f (brokenTraceLeft hx 0 n (Nat.pos_of_ne_zero hn0) w) -
            f (brokenTraceLeft hx 0 n (Nat.pos_of_ne_zero hn0) v)) +
           (f (brokenTraceRight hx 0 n hnN w) -
            f (brokenTraceRight hx 0 n hnN v)))) * nodeJump hx 0 n χ +
        ((f (brokenTraceLeft hx 0 n (Nat.pos_of_ne_zero hn0) w) -
          f (brokenTraceLeft hx 0 n (Nat.pos_of_ne_zero hn0) v)) -
         (f (brokenTraceRight hx 0 n hnN w) -
          f (brokenTraceRight hx 0 n hnN v))) * nodeAvg hx 0 n χ
      else
        (f (brokenTraceLeft hx 0 (Fin.last N) (NeZero.pos N) w) -
          f (brokenTraceLeft hx 0 (Fin.last N) (NeZero.pos N) v)) *
            nodeJump hx 0 (Fin.last N) χ := by
  let pL : Fin N → ℝ := fun i ↦
    f (brokenCellTrace hx 0 i w ⟨x i.castSucc, left_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩) -
    f (brokenCellTrace hx 0 i v ⟨x i.castSucc, left_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩)
  let pR : Fin N → ℝ := fun i ↦
    f (brokenCellTrace hx 0 i w ⟨x i.succ, right_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩) -
    f (brokenCellTrace hx 0 i v ⟨x i.succ, right_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩)
  let qL : Fin N → ℝ := fun i ↦
    brokenCellTrace hx 0 i χ ⟨x i.castSucc, left_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩
  let qR : Fin N → ℝ := fun i ↦
    brokenCellTrace hx 0 i χ ⟨x i.succ, right_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩
  change (∑ i : Fin N, (pR i * qR i - pL i * qL i)) = _
  rw [sum_cell_boundary_eq_jump_avg pL pR qL qR]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases hn0 : n.1 = 0
  · have hneq : n = 0 := Fin.ext hn0
    subst hneq
    have hr : ∀ z : BrokenHs hx s, brokenTraceRight hx 0 0 (NeZero.pos N) z =
        brokenCellTrace hx 0 ⟨0, NeZero.pos N⟩ z ⟨x (⟨0, NeZero.pos N⟩ : Fin N).castSucc,
          left_mem_Icc.mpr (hx.apply_castSucc_lt_succ ⟨0, NeZero.pos N⟩).le⟩ := fun z ↦
      brokenTraceRight_apply hx 0 (0 : Fin (N + 1)) (by exact NeZero.pos N) z
    simp only [Fin.val_zero, ↓reduceDIte, nodeJump_zero_node]
    rw [hr w, hr v, hr χ]
  · by_cases hnN : n.1 < N
    · simp only [hn0, hnN, ↓reduceDIte, nodeJump_def, nodeAvg_def, LinearMap.sub_apply,
        LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul, brokenTraceLeft_apply,
        brokenTraceRight_apply, pL, pR, qL, qR]
      ring
    · have hneq : n = Fin.last N := Fin.ext (by rw [Fin.val_last]; have := n.2; omega)
      subst hneq
      have hl : ∀ z : BrokenHs hx s, brokenTraceLeft hx 0 (Fin.last N) (NeZero.pos N) z =
          brokenCellTrace hx 0 ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ z
            ⟨x (⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ : Fin N).succ,
              right_mem_Icc.mpr (hx.apply_castSucc_lt_succ _).le⟩ := fun z ↦ by
        have h := brokenTraceLeft_apply hx 0 (Fin.last N) (by exact NeZero.pos N) z
        have hi : (⟨(Fin.last N).1 - 1, by have := NeZero.pos N; omega⟩ : Fin N) =
            ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ := Fin.ext (by simp)
        exact (show brokenTraceLeft hx 0 (Fin.last N) (NeZero.pos N) z = _ from h).trans
          (by cases hi; rfl)
      simp only [Fin.val_last, NeZero.ne N, lt_self_iff_false, ↓reduceDIte, nodeJump_last_node]
      rw [hl w, hl v, hl χ]

/-- **Broken nonlinear IBP (Eq. (3.22), `main.tex:656`)**: for `2 ≤ s`, differentiable `f` with
continuous `f'`, `w, v, χ ∈ BrokenHs hx s`,
`(f'(w)w_x - f'(v)v_x, χ)` equals the interface jump-average pairing of `f(w) - f(v)` and `χ`
minus `∑_i ∫_{I_i} (f(w) - f(v)) χ_x`. -/
theorem brokenNonlinDiffPair_eq_ibp {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {s : ℝ} (hs : 2 ≤ s)
    {f f' : ℝ → ℝ} (hf : ∀ y, HasDerivAt f (f' y) y) (hf'_cont : Continuous f')
    (w v χ : BrokenHs hx s) :
    brokenNonlinDiffPair hx f' w v χ =
      (∑ n : Fin (N + 1),
        if hn0 : n.1 = 0 then
          (f (brokenTraceRight hx 0 0 (NeZero.pos N) w) -
            f (brokenTraceRight hx 0 0 (NeZero.pos N) v)) * nodeJump hx 0 0 χ
        else if hnN : n.1 < N then
          ((1 / 2 : ℝ) *
            ((f (brokenTraceLeft hx 0 n (Nat.pos_of_ne_zero hn0) w) -
              f (brokenTraceLeft hx 0 n (Nat.pos_of_ne_zero hn0) v)) +
             (f (brokenTraceRight hx 0 n hnN w) -
              f (brokenTraceRight hx 0 n hnN v)))) * nodeJump hx 0 n χ +
          ((f (brokenTraceLeft hx 0 n (Nat.pos_of_ne_zero hn0) w) -
            f (brokenTraceLeft hx 0 n (Nat.pos_of_ne_zero hn0) v)) -
           (f (brokenTraceRight hx 0 n hnN w) -
            f (brokenTraceRight hx 0 n hnN v))) * nodeAvg hx 0 n χ
        else
          (f (brokenTraceLeft hx 0 (Fin.last N) (NeZero.pos N) w) -
            f (brokenTraceLeft hx 0 (Fin.last N) (NeZero.pos N) v)) *
              nodeJump hx 0 (Fin.last N) χ) -
      ∑ i : Fin N, ∫ y in Ioo (x i.castSucc) (x i.succ),
        (f (w.1 y) - f (v.1 y)) *
          wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 1 (brokenCell hx i χ).1 y := by
  have hf_cont : Continuous f := Differentiable.continuous fun y ↦ (hf y).differentiableAt
  rw [brokenNonlinDiffPair_def,
    brokenNonlinDerivPair_eq_sum_ibp hx hs hf hf'_cont w χ,
    brokenNonlinDerivPair_eq_sum_ibp hx hs hf hf'_cont v χ]
  have hbdry_sub :
      (∑ i : Fin N,
        (f (brokenCellTrace hx 0 i w
            ⟨x i.succ, right_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩) *
          brokenCellTrace hx 0 i χ
            ⟨x i.succ, right_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩ -
         f (brokenCellTrace hx 0 i w
            ⟨x i.castSucc, left_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩) *
          brokenCellTrace hx 0 i χ
            ⟨x i.castSucc, left_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩)) -
      (∑ i : Fin N,
        (f (brokenCellTrace hx 0 i v
            ⟨x i.succ, right_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩) *
          brokenCellTrace hx 0 i χ
            ⟨x i.succ, right_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩ -
         f (brokenCellTrace hx 0 i v
            ⟨x i.castSucc, left_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩) *
          brokenCellTrace hx 0 i χ
            ⟨x i.castSucc, left_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩)) =
      ∑ i : Fin N,
        ((f (brokenCellTrace hx 0 i w
              ⟨x i.succ, right_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩) -
            f (brokenCellTrace hx 0 i v
              ⟨x i.succ, right_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩)) *
            brokenCellTrace hx 0 i χ
              ⟨x i.succ, right_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩ -
         (f (brokenCellTrace hx 0 i w
              ⟨x i.castSucc, left_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩) -
            f (brokenCellTrace hx 0 i v
              ⟨x i.castSucc, left_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩)) *
            brokenCellTrace hx 0 i χ
              ⟨x i.castSucc, left_mem_Icc.mpr (hx.apply_castSucc_lt_succ i).le⟩) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hint_sub :
      (∑ i : Fin N, ∫ y in Ioo (x i.castSucc) (x i.succ),
        f (w.1 y) * wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 1 (brokenCell hx i χ).1 y) -
      (∑ i : Fin N, ∫ y in Ioo (x i.castSucc) (x i.succ),
        f (v.1 y) * wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 1 (brokenCell hx i χ).1 y) =
      ∑ i : Fin N, ∫ y in Ioo (x i.castSucc) (x i.succ),
        (f (w.1 y) - f (v.1 y)) *
          wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 1 (brokenCell hx i χ).1 y := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hlt := hx.apply_castSucc_lt_succ i
    have hmem : ∀ z : BrokenHs hx s, IntegrableOn (fun y ↦
        f (z.1 y) * wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 1 (brokenCell hx i χ).1 y)
        (Ioo (x i.castSucc) (x i.succ)) volume := fun z ↦ by
      let φ : ℝ → ℝ := fun y ↦ f (brokenCellTrace hx 0 i z (projIcc _ _ hlt.le y))
      have hφ_cont : Continuous φ :=
        hf_cont.comp ((brokenCellTrace hx 0 i z).continuous.comp continuous_projIcc)
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ_cont.continuousOn
      set dχ := wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 1 (brokenCell hx i χ).1
      have hae_z : (z.1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (x i.castSucc) (x i.succ))]
          fun y ↦ brokenCellTrace hx 0 i z (projIcc _ _ hlt.le y) := by
        have htr := wkpIntervalDeriv_ae_eq_intervalHsTrace hlt (by linarith) (j := 0)
          (by norm_num; linarith) (brokenCell hx i z)
        rw [wkpIntervalDeriv_zero, TauCeti.Wkp.valueL_apply] at htr
        filter_upwards [(brokenCell_value_ae_eq hx i z).symm.trans htr] with y hy
        rw [hy, brokenCellTrace_def, LinearMap.comp_apply]
      have hint_d : IntegrableOn dχ (Ioo (x i.castSucc) (x i.succ)) volume := by
        have : IsFiniteMeasure (volume.restrict (Ioo (x i.castSucc) (x i.succ))) :=
          ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
        exact (Lp.memLp dχ).integrable one_le_two
      refine (hint_d.bdd_mul hφ_cont.aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Ioo).mono fun y hy ↦
          hM y (Ioo_subset_Icc_self hy))).congr ?_
      filter_upwards [hae_z] with y hy
      dsimp only [φ] at hy ⊢; rw [← hy]
    rw [← integral_sub (hmem w) (hmem v)]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by ring)
  rw [← nodeAvg_nodeJump_of_cont_comp hx f w v χ, ← hbdry_sub, ← hint_sub]
  ring

/-! ### 2. Cellwise Trace-`H¹` Bounds, Lipschitz MVT, and Clamped Trace Properties -/

/-- Single-cell trace-to-`H¹` inequality on `(c, d)` (`2 ≤ s`):
`(intervalHsTrace hcd 0 w p)^2 ≤ 2(d - c)⁻¹ ∫_c^d w^2 + 2(d - c) ∫_c^d (w')^2`. -/
theorem abs_trace_node_sq_le_cell_H1 {c d : ℝ} (hcd : c < d) {s : ℝ} (hs : 2 ≤ s)
    (w : IntervalHs c d s) (p : Icc c d) :
    (intervalHsTrace hcd 0 w p) ^ 2 ≤
      2 * (d - c)⁻¹ * (∫ y in Ioo c d, (wkpIntervalDeriv c d ⌊s⌋₊ 0 w.1 y) ^ 2) +
        2 * (d - c) * ∫ y in Ioo c d, (wkpIntervalDeriv c d ⌊s⌋₊ 1 w.1 y) ^ 2 := by
  have hdc : 0 < d - c := sub_pos.mpr hcd
  have hs0 : 0 ≤ s := by linarith
  have hfl1 : 1 ≤ ⌊s⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hftc : ∀ q : Icc c d, intervalHsTrace hcd 0 w p - intervalHsTrace hcd 0 w q =
      ∫ y in q.1..p.1, wkpIntervalDeriv c d ⌊s⌋₊ 1 w.1 y := fun q ↦ by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hfl1)
    rw [intervalHsTrace_of_lt hcd hfl1 w]
    have hstep : ∀ (k : ℕ) (hk : k = m + 1)
        (z : TauCeti.Wkp (volume : Measure ℝ) ⟨Ioo c d, isOpen_Ioo⟩ 2 k),
        (wkpIntervalTrace hcd k 0 z) p - (wkpIntervalTrace hcd k 0 z) q =
          ∫ y in q.1..p.1, wkpIntervalDeriv c d k 1 z y := by
      rintro _ rfl z
      rw [wkpIntervalTrace_succ_zero, ContinuousLinearMap.comp_apply,
        TauCeti.Wkp.firstOrderL_apply, wkpIntervalDeriv_succ_succ, ContinuousLinearMap.comp_apply,
        wkpIntervalDeriv_zero, TauCeti.Wkp.valueL_apply, wkpIntervalDerivStep_def]
      exact (TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub hcd _ q p).symm
    exact hstep ⌊s⌋₊ hm w.1
  have hae_val : (wkpIntervalDeriv c d ⌊s⌋₊ 0 w.1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo c d)]
      fun y ↦ intervalHsTrace hcd 0 w (projIcc c d hcd.le y) :=
    wkpIntervalDeriv_ae_eq_intervalHsTrace hcd hs0 (j := 0) (by norm_num; linarith) w
  set g1 := wkpIntervalDeriv c d ⌊s⌋₊ 1 w.1
  have hfin : IsFiniteMeasure (volume.restrict (Ioo c d)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hg1_int : IntegrableOn (fun y ↦ |g1 y|) (Ioo c d) volume :=
    ((Lp.memLp g1).integrable one_le_two).norm
  have hg1_l2_cs : (∫ y in Ioo c d, |g1 y|) ^ 2 ≤ (d - c) * ∫ y in Ioo c d, (g1 y) ^ 2 := by
    have hb := Lp.integral_norm_le_mul_norm g1
    have hvol : ((volume.restrict (Ioo c d)) Set.univ ^ (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal =
        Real.sqrt (d - c) := by
      rw [Measure.restrict_apply_univ, Real.volume_Ioo, ENNReal.toReal_ofNat,
        ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hdc.le,
        show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
    have hng : ‖g1‖ = Real.sqrt (∫ y in Ioo c d, (g1 y) ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg g1), ← Lp.integral_norm_sq_eq_norm_sq g1]
      congr 1; exact integral_congr_ae (ae_of_all _ fun y ↦ by simp [Real.norm_eq_abs])
    rw [hvol, hng] at hb
    have hnn : 0 ≤ ∫ y in Ioo c d, |g1 y| := integral_nonneg fun _ ↦ abs_nonneg _
    have hsq := pow_le_pow_left₀ hnn (by simpa only [Real.norm_eq_abs] using hb) 2
    rw [mul_pow, Real.sq_sqrt hdc.le, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at hsq
    exact hsq
  have hpt_bd : ∀ y ∈ Ioo c d,
      (intervalHsTrace hcd 0 w p) ^ 2 ≤
        2 * (intervalHsTrace hcd 0 w (projIcc c d hcd.le y)) ^ 2 +
          2 * (∫ z in Ioo c d, |g1 z|) ^ 2 := fun y _hy ↦ by
    set q := projIcc c d hcd.le y
    have hdiff : |intervalHsTrace hcd 0 w p - intervalHsTrace hcd 0 w q| ≤
        ∫ z in Ioo c d, |g1 z| := by
      rw [hftc q]
      have hsub : uIoc q.1 p.1 ⊆ Icc c d := by
        rcases le_total q.1 p.1 with hqp | hpq
        · rw [uIoc_of_le hqp]; exact fun z hz ↦ ⟨q.2.1.trans hz.1.le, hz.2.trans p.2.2⟩
        · rw [uIoc_of_ge hpq]; exact fun z hz ↦ ⟨p.2.1.trans hz.1.le, hz.2.trans q.2.2⟩
      have hae_sub : uIoc q.1 p.1 ≤ᵐ[volume] Ioo c d :=
        (ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty])).trans
          Ioo_ae_eq_Icc.superset
      rcases le_total q.1 p.1 with hqp | hpq
      · refine (intervalIntegral.abs_integral_le_integral_abs hqp).trans ?_
        rw [intervalIntegral.integral_of_le hqp, ← uIoc_of_le hqp]
        exact setIntegral_mono_set hg1_int (ae_of_all _ fun _ ↦ abs_nonneg _) hae_sub
      · rw [← abs_neg, ← intervalIntegral.integral_symm]
        refine (intervalIntegral.abs_integral_le_integral_abs hpq).trans ?_
        rw [intervalIntegral.integral_of_le hpq, ← uIoc_of_ge hpq]
        exact setIntegral_mono_set hg1_int (ae_of_all _ fun _ ↦ abs_nonneg _) hae_sub
    have htri : |intervalHsTrace hcd 0 w p| ≤
        |intervalHsTrace hcd 0 w q| + ∫ z in Ioo c d, |g1 z| := by
      have := abs_add_le (intervalHsTrace hcd 0 w p - intervalHsTrace hcd 0 w q)
        (intervalHsTrace hcd 0 w q)
      simp only [sub_add_cancel] at this; linarith
    have hsq := pow_le_pow_left₀ (abs_nonneg _) htri 2
    rw [sq_abs] at hsq
    nlinarith [sq_nonneg (|intervalHsTrace hcd 0 w q| - ∫ z in Ioo c d, |g1 z|),
      sq_abs (intervalHsTrace hcd 0 w q)]
  have hint_lhs : ∫ _y in Ioo c d, (intervalHsTrace hcd 0 w p) ^ 2 =
      (d - c) * (intervalHsTrace hcd 0 w p) ^ 2 := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal hdc.le]
  have hint_rhs : ∫ y in Ioo c d,
      (2 * (intervalHsTrace hcd 0 w (projIcc c d hcd.le y)) ^ 2 +
        2 * (∫ z in Ioo c d, |g1 z|) ^ 2) =
      2 * (∫ y in Ioo c d, (wkpIntervalDeriv c d ⌊s⌋₊ 0 w.1 y) ^ 2) +
        2 * (d - c) * (∫ z in Ioo c d, |g1 z|) ^ 2 := by
    have hw_cont : Continuous
        (fun y ↦ 2 * (intervalHsTrace hcd 0 w (projIcc c d hcd.le y)) ^ 2) :=
      continuous_const.mul (((intervalHsTrace hcd 0 w).continuous.comp continuous_projIcc).pow 2)
    rw [integral_add (hw_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self) (integrable_const _),
      integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal hdc.le]
    have heq_sq : ∫ y in Ioo c d, (intervalHsTrace hcd 0 w (projIcc c d hcd.le y)) ^ 2 =
        ∫ y in Ioo c d, (wkpIntervalDeriv c d ⌊s⌋₊ 0 w.1 y) ^ 2 :=
      integral_congr_ae (hae_val.symm.mono fun y hy ↦ congrArg (· ^ 2) hy)
    rw [heq_sq]; ring
  have hmono : (d - c) * (intervalHsTrace hcd 0 w p) ^ 2 ≤
      2 * (∫ y in Ioo c d, (wkpIntervalDeriv c d ⌊s⌋₊ 0 w.1 y) ^ 2) +
        2 * (d - c) * (∫ z in Ioo c d, |g1 z|) ^ 2 := by
    rw [← hint_lhs, ← hint_rhs]
    refine setIntegral_mono_on
      (integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
      (((continuous_const.mul (((intervalHsTrace hcd 0 w).continuous.comp continuous_projIcc).pow
        2)).add continuous_const).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      measurableSet_Ioo hpt_bd
  have hdiv := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hdc.le)
  have hid1 : (d - c)⁻¹ * ((d - c) * (intervalHsTrace hcd 0 w p) ^ 2) =
      (intervalHsTrace hcd 0 w p) ^ 2 := by field_simp [hdc.ne']
  have hid2 : (d - c)⁻¹ * (2 * (∫ y in Ioo c d, (wkpIntervalDeriv c d ⌊s⌋₊ 0 w.1 y) ^ 2) +
      2 * (d - c) * (∫ z in Ioo c d, |g1 z|) ^ 2) =
      2 * (d - c)⁻¹ * (∫ y in Ioo c d, (wkpIntervalDeriv c d ⌊s⌋₊ 0 w.1 y) ^ 2) +
        2 * (∫ z in Ioo c d, |g1 z|) ^ 2 := by
    calc (d - c)⁻¹ * (2 * (∫ y in Ioo c d, (wkpIntervalDeriv c d ⌊s⌋₊ 0 w.1 y) ^ 2) +
          2 * (d - c) * (∫ z in Ioo c d, |g1 z|) ^ 2)
        = 2 * (d - c)⁻¹ * (∫ y in Ioo c d, (wkpIntervalDeriv c d ⌊s⌋₊ 0 w.1 y) ^ 2) +
            2 * ((d - c)⁻¹ * (d - c)) * (∫ z in Ioo c d, |g1 z|) ^ 2 := by ring
      _ = _ := by rw [inv_mul_cancel₀ hdc.ne', mul_one]
  rw [hid1, hid2] at hdiv
  have h2cs := mul_le_mul_of_nonneg_left hg1_l2_cs (by norm_num : (0 : ℝ) ≤ 2)
  exact hdiv.trans (by linarith)

/-- Nodal trace-squared sum bound by global `L²` and broken `H¹` norms on a `γ`-quasi-uniform
mesh (`7 / 2 < s`). -/
theorem node_trace_sq_sum_le_broken_H1 {N : ℕ} [NeZero N] {a b γ : ℝ}
    {x : Fin (N + 1) → ℝ} (hx : Order.IsStrictIntervalSubdivision x a b)
    (hγ : IsQuasiUniform hx γ) {s : ℝ} (hs : 7 / 2 < s) (v : BrokenHs hx s) :
    (∑ n : Fin (N + 1),
      (if hn0 : n.1 = 0 then (brokenTraceRight hx 0 0 (NeZero.pos N) v) ^ 2
       else if hnN : n.1 < N then
         (1 / 2 : ℝ) * ((brokenTraceLeft hx 0 n (Nat.pos_of_ne_zero hn0) v) ^ 2 +
           (brokenTraceRight hx 0 n hnN v) ^ 2)
       else (brokenTraceLeft hx 0 (Fin.last N) (NeZero.pos N) v) ^ 2)) ≤
      4 * γ * (meshSize hx)⁻¹ * ‖v.1‖ ^ 2 +
      4 * meshSize hx * ∑ i : Fin N, ∫ y in Ioo (x i.castSucc) (x i.succ),
        (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 1 (brokenCell hx i v).1 y) ^ 2 := by
  have hh := meshSize_pos hx
  have hγ_pos := hγ.pos
  have hcell : ∀ (i : Fin N) (p : Icc (x i.castSucc) (x i.succ)),
      (brokenCellTrace hx 0 i v p) ^ 2 ≤
        2 * γ * (meshSize hx)⁻¹ * (∫ y in Ioo (x i.castSucc) (x i.succ), (v.1 y) ^ 2) +
        2 * meshSize hx * ∫ y in Ioo (x i.castSucc) (x i.succ),
          (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 1 (brokenCell hx i v).1 y) ^ 2 := by
    intro i p
    have hlt := hx.apply_castSucc_lt_succ i
    have hb := abs_trace_node_sq_le_cell_H1 hlt (by linarith) (brokenCell hx i v) p
    rw [brokenCellTrace_def, LinearMap.comp_apply]
    have hinv : (x i.succ - x i.castSucc)⁻¹ ≤ γ * (meshSize hx)⁻¹ := by
      have hcw := cellWidth_pos hx i
      rw [← cellWidth_def hx i, inv_le_iff_one_le_mul₀ hcw]
      calc (1 : ℝ) = meshSize hx * (meshSize hx)⁻¹ := (mul_inv_cancel₀ hh.ne').symm
        _ ≤ (γ * cellWidth hx i) * (meshSize hx)⁻¹ :=
            mul_le_mul_of_nonneg_right (((isQuasiUniform_iff hx γ).mp hγ).2 i)
              (inv_nonneg.mpr hh.le)
        _ = γ * (meshSize hx)⁻¹ * cellWidth hx i := by ring
    have hlen : x i.succ - x i.castSucc ≤ meshSize hx := by
      rw [← cellWidth_def hx i]; exact cellWidth_le_meshSize hx i
    have hl2 : ∫ y in Ioo (x i.castSucc) (x i.succ),
        (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 0 (brokenCell hx i v).1 y) ^ 2 =
        ∫ y in Ioo (x i.castSucc) (x i.succ), (v.1 y) ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [brokenCell_value_ae_eq hx i v] with y hy
      rw [wkpIntervalDeriv_zero, TauCeti.Wkp.valueL_apply, hy]
    have hb' : (intervalHsTrace hlt 0 (brokenCell hx i v) p) ^ 2 ≤
        2 * (x i.succ - x i.castSucc)⁻¹ * (∫ y in Ioo (x i.castSucc) (x i.succ), (v.1 y) ^ 2) +
          2 * (x i.succ - x i.castSucc) * ∫ y in Ioo (x i.castSucc) (x i.succ),
            (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 1 (brokenCell hx i v).1 y) ^ 2 := by
      calc (intervalHsTrace hlt 0 (brokenCell hx i v) p) ^ 2
          ≤ _ := hb
        _ = _ := by rw [hl2]
    have hnn1 : 0 ≤ ∫ y in Ioo (x i.castSucc) (x i.succ), (v.1 y) ^ 2 :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hnn2 : 0 ≤ ∫ y in Ioo (x i.castSucc) (x i.succ),
        (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 1 (brokenCell hx i v).1 y) ^ 2 :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have h1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hinv (by norm_num : (0 : ℝ) ≤ 2)) hnn1
    have h2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlen (by norm_num : (0 : ℝ) ≤ 2)) hnn2
    refine hb'.trans ((add_le_add h1 h2).trans_eq ?_)
    ring
  let J : Fin N → ℝ := fun i ↦
    2 * γ * (meshSize hx)⁻¹ * (∫ y in Ioo (x i.castSucc) (x i.succ), (v.1 y) ^ 2) +
      2 * meshSize hx * ∫ y in Ioo (x i.castSucc) (x i.succ),
        (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 1 (brokenCell hx i v).1 y) ^ 2
  have hsum_node : (∑ n : Fin (N + 1),
      (if hn0 : n.1 = 0 then (brokenTraceRight hx 0 0 (NeZero.pos N) v) ^ 2
       else if hnN : n.1 < N then
         (1 / 2 : ℝ) * ((brokenTraceLeft hx 0 n (Nat.pos_of_ne_zero hn0) v) ^ 2 +
           (brokenTraceRight hx 0 n hnN v) ^ 2)
       else (brokenTraceLeft hx 0 (Fin.last N) (NeZero.pos N) v) ^ 2)) ≤
      ∑ n : Fin (N + 1),
        ((if hn0 : n.1 = 0 then 0 else J ⟨n.1 - 1, by have := n.2; omega⟩) +
         (if hnN : n.1 < N then J ⟨n.1, hnN⟩ else 0)) := by
    refine Finset.sum_le_sum fun n _ ↦ ?_
    have hJnn : ∀ i : Fin N, 0 ≤ J i := fun i ↦ by
      have : 0 ≤ ∫ y in Ioo (x i.castSucc) (x i.succ), (v.1 y) ^ 2 :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have : 0 ≤ ∫ y in Ioo (x i.castSucc) (x i.succ),
          (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 1 (brokenCell hx i v).1 y) ^ 2 :=
        integral_nonneg fun _ ↦ sq_nonneg _
      dsimp [J]; positivity
    by_cases hn0 : n.1 = 0
    · have hneq : n = 0 := Fin.ext hn0
      subst hneq
      simp only [Fin.val_zero, ↓reduceDIte, zero_add, NeZero.pos N]
      rw [brokenTraceRight_apply hx 0 (0 : Fin (N + 1)) (by exact NeZero.pos N) v]
      exact hcell ⟨0, NeZero.pos N⟩ _
    · by_cases hnN : n.1 < N
      · simp only [hn0, hnN, ↓reduceDIte, brokenTraceLeft_apply, brokenTraceRight_apply]
        have hL := hcell ⟨n.1 - 1, by omega⟩
          ⟨x (⟨n.1 - 1, by omega⟩ : Fin N).succ,
            right_mem_Icc.mpr (hx.apply_castSucc_lt_succ ⟨n.1 - 1, by omega⟩).le⟩
        have hR := hcell ⟨n.1, hnN⟩
          ⟨x (⟨n.1, hnN⟩ : Fin N).castSucc,
            left_mem_Icc.mpr (hx.apply_castSucc_lt_succ ⟨n.1, hnN⟩).le⟩
        have h1 : (brokenCellTrace hx 0 ⟨n.1 - 1, by omega⟩ v
            ⟨x (⟨n.1 - 1, by omega⟩ : Fin N).succ,
              right_mem_Icc.mpr (hx.apply_castSucc_lt_succ ⟨n.1 - 1, by omega⟩).le⟩) ^ 2 ≤
            J ⟨n.1 - 1, by omega⟩ := hL
        have h2 : (brokenCellTrace hx 0 ⟨n.1, hnN⟩ v
            ⟨x (⟨n.1, hnN⟩ : Fin N).castSucc,
              left_mem_Icc.mpr (hx.apply_castSucc_lt_succ ⟨n.1, hnN⟩).le⟩) ^ 2 ≤
            J ⟨n.1, hnN⟩ := hR
        nlinarith [hJnn ⟨n.1 - 1, by omega⟩, hJnn ⟨n.1, hnN⟩]
      · have hneq : n = Fin.last N := Fin.ext (by rw [Fin.val_last]; have := n.2; omega)
        subst hneq
        simp only [Fin.val_last, NeZero.ne N, lt_self_iff_false, ↓reduceDIte, add_zero]
        rw [brokenTraceLeft_apply]
        exact hcell ⟨(Fin.last N).1 - 1, by have := NeZero.pos N; omega⟩ _
  have hsum_LR : ∑ n : Fin (N + 1),
      ((if hn0 : n.1 = 0 then 0 else J ⟨n.1 - 1, by have := n.2; omega⟩) +
       (if hnN : n.1 < N then J ⟨n.1, hnN⟩ else 0)) = 2 * ∑ i : Fin N, J i := by
    rw [Finset.sum_add_distrib]
    have hL : (∑ n : Fin (N + 1),
        if hn0 : n.1 = 0 then 0 else J ⟨n.1 - 1, by have := n.2; omega⟩) = ∑ i : Fin N, J i := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, ↓reduceDIte, zero_add, Fin.val_succ, Nat.succ_ne_zero,
        Nat.add_sub_cancel, Fin.eta]
    have hR : (∑ n : Fin (N + 1), if hnN : n.1 < N then J ⟨n.1, hnN⟩ else 0) =
        ∑ i : Fin N, J i := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.eta, Fin.val_last,
        lt_self_iff_false, add_zero]
    rw [hL, hR]; ring
  have hl2_sum : ∑ i : Fin N, ∫ y in Ioo (x i.castSucc) (x i.succ), (v.1 y) ^ 2 = ‖v.1‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq v.1]
    have hint : IntegrableOn (fun y ↦ ‖v.1 y‖ ^ 2) (Ioo a b) volume :=
      (Lp.memLp v.1).integrable_sq.congr (ae_of_all _ fun y ↦ by simp [Real.norm_eq_abs])
    rw [← setIntegral_congr_set (iUnion_cells_ae_eq_Ioo hx),
      ← sum_setIntegral_Ioo_eq_biUnion hx hint]
    refine Finset.sum_congr rfl fun _ _ ↦ integral_congr_ae (ae_of_all _ fun _ ↦ by
      simp [Real.norm_eq_abs])
  have hJ_sum : 2 * ∑ i : Fin N, J i =
      4 * γ * (meshSize hx)⁻¹ * ‖v.1‖ ^ 2 +
      4 * meshSize hx * ∑ i : Fin N, ∫ y in Ioo (x i.castSucc) (x i.succ),
        (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 1 (brokenCell hx i v).1 y) ^ 2 := by
    have hsumJ : ∑ i : Fin N, J i =
        (∑ i : Fin N, 2 * γ * (meshSize hx)⁻¹ *
          ∫ y in Ioo (x i.castSucc) (x i.succ), (v.1 y) ^ 2) +
        (∑ i : Fin N, 2 * meshSize hx * ∫ y in Ioo (x i.castSucc) (x i.succ),
          (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 1 (brokenCell hx i v).1 y) ^ 2) := by
      dsimp only [J]
      rw [Finset.sum_add_distrib]
    rw [hsumJ, ← Finset.mul_sum, ← Finset.mul_sum, hl2_sum]
    ring
  exact hsum_node.trans_eq (hsum_LR.trans hJ_sum)

/-- Lipschitz mean-value inequality for everywhere differentiable `f` with `|f'| ≤ M_f`. -/
theorem mvt_lip_le {f f' : ℝ → ℝ} (hf : ∀ y, HasDerivAt f (f' y) y)
    {M_f : ℝ} (hMf : ∀ y, |f' y| ≤ M_f) (x y : ℝ) :
    |f x - f y| ≤ M_f * |x - y| := by
  have hbd := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.univ)
    (fun z _ ↦ (hf z).hasDerivWithinAt) (fun z _ ↦ by simpa [Real.norm_eq_abs] using hMf z)
    convex_univ (Set.mem_univ y) (Set.mem_univ x)
  simpa [Real.norm_eq_abs] using hbd

/-- Finite-sum Cauchy--Schwarz inequality with absolute value. -/
theorem finset_cs_abs_pair {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    |∑ i ∈ s, a i * b i| ≤
      Real.sqrt (∑ i ∈ s, (a i) ^ 2) * Real.sqrt (∑ i ∈ s, (b i) ^ 2) := by
  have h1 : |∑ i ∈ s, a i * b i| ≤ ∑ i ∈ s, |a i| * |b i| :=
    (Finset.abs_sum_le_sum_abs _ _).trans_eq
      (Finset.sum_congr rfl fun i _ ↦ abs_mul (a i) (b i))
  have h2 : (∑ i ∈ s, |a i| * |b i|) ^ 2 ≤
      (∑ i ∈ s, (a i) ^ 2) * ∑ i ∈ s, (b i) ^ 2 := by
    simpa [sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq s (fun i ↦ |a i|) (fun i ↦ |b i|)
  have hnn : 0 ≤ ∑ i ∈ s, |a i| * |b i| := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hr : (Real.sqrt (∑ i ∈ s, (a i) ^ 2) * Real.sqrt (∑ i ∈ s, (b i) ^ 2)) ^ 2 =
      (∑ i ∈ s, (a i) ^ 2) * ∑ i ∈ s, (b i) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact h1.trans (le_of_sq_le_sq (h2.trans_eq hr.symm) (by positivity))

/-- Boundary and interior trace properties of `brokenHsOfGlobal hx s u` for a clamped
`u : IntervalHs a b s` (`7 / 2 < s`). -/
theorem brokenTrace_clamped_left_right_eq {N : ℕ} [NeZero N] {a b : ℝ}
    {x : Fin (N + 1) → ℝ} (hx : Order.IsStrictIntervalSubdivision x a b) {s : ℝ} (hs : 7 / 2 < s)
    (u : IntervalHs a b s) (hcl : IsClamped (hx.lt_of_pos (NeZero.pos N)) u)
    (n : Fin (N + 1)) :
    (n.1 = 0 → brokenTraceRight hx 0 0 (NeZero.pos N) (brokenHsOfGlobal hx s u) = 0) ∧
    (∀ (hn0 : n.1 ≠ 0) (hnN : n.1 < N),
      brokenTraceLeft hx 0 n (Nat.pos_of_ne_zero hn0) (brokenHsOfGlobal hx s u) =
        brokenTraceRight hx 0 n hnN (brokenHsOfGlobal hx s u)) ∧
    (¬n.1 = 0 → ¬n.1 < N →
      brokenTraceLeft hx 0 (Fin.last N) (NeZero.pos N) (brokenHsOfGlobal hx s u) = 0) := by
  have hab := hx.lt_of_pos (NeZero.pos N)
  have hs0 : 0 ≤ s := by linarith
  have h0_lt : ((0 : ℕ) : ℝ) + 1 / 2 < s := by norm_num; linarith
  have hpt : ∀ (i : Fin N) (p : Icc (x i.castSucc) (x i.succ)),
      brokenCellTrace hx 0 i (brokenHsOfGlobal hx s u) p =
        intervalHsTrace hab 0 u ⟨p.1, (hx.isIntervalSubdivision.mem_Icc i.castSucc).1.trans p.2.1,
          p.2.2.trans (hx.isIntervalSubdivision.mem_Icc i.succ).2⟩ := fun i p ↦ by
    rw [brokenCellTrace_def, LinearMap.comp_apply, brokenCell_brokenHsOfGlobal,
      intervalHsTrace_intervalHsRestrict (hx.isIntervalSubdivision.mem_Icc i.castSucc).1
        (hx.apply_castSucc_lt_succ i) (hx.isIntervalSubdivision.mem_Icc i.succ).2 hs0 h0_lt u p]
  refine ⟨fun _ ↦ ?_, fun hn0 hnN ↦ ?_, fun _ _ ↦ ?_⟩
  · refine (brokenTraceRight_apply hx 0 (0 : Fin (N + 1)) ?_ _).trans ?_
    rw [hpt]
    have h0 : x (⟨(0 : Fin (N + 1)).1,
        by simp only [Fin.val_zero]; exact NeZero.pos N⟩ : Fin N).castSucc = a := by
      simpa using hx.isIntervalSubdivision.apply_zero
    exact (congrArg (intervalHsTrace hab 0 u) (Subtype.ext h0)).trans hcl.val_left
  · rw [brokenTraceLeft_apply, brokenTraceRight_apply, hpt, hpt]
    congr 1; apply Subtype.ext
    have hL : (⟨n.1 - 1, by have := n.2; omega⟩ : Fin N).succ = n := Fin.ext (by simp; omega)
    have hR : (⟨n.1, hnN⟩ : Fin N).castSucc = n := Fin.ext rfl
    exact congrArg x (hL.trans hR.symm)
  · have hl := brokenTraceLeft_apply hx 0 (Fin.last N) (by exact NeZero.pos N)
      (brokenHsOfGlobal hx s u)
    have hpt_last := hpt ⟨(Fin.last N).1 - 1, by have := NeZero.pos N; omega⟩
      ⟨x (⟨(Fin.last N).1 - 1, by have := NeZero.pos N; omega⟩ : Fin N).succ,
        right_mem_Icc.mpr (hx.apply_castSucc_lt_succ _).le⟩
    have hN : x (⟨(Fin.last N).1 - 1, by have := NeZero.pos N; omega⟩ : Fin N).succ = b := by
      have heq_idx : (⟨(Fin.last N).1 - 1, by have := NeZero.pos N; omega⟩ : Fin N).succ =
          Fin.last N := Fin.ext (by simp; have := NeZero.pos N; omega)
      rw [heq_idx]; exact hx.isIntervalSubdivision.apply_last
    have heq : (⟨x (⟨(Fin.last N).1 - 1, by have := NeZero.pos N; omega⟩ : Fin N).succ,
        (hx.isIntervalSubdivision.mem_Icc _).1.trans
          (right_mem_Icc.mpr (hx.apply_castSucc_lt_succ _).le).1,
        (right_mem_Icc.mpr (hx.apply_castSucc_lt_succ _).le).2.trans
          (hx.isIntervalSubdivision.mem_Icc _).2⟩ : Icc a b) =
        ⟨b, right_mem_Icc.mpr hab.le⟩ := Subtype.ext hN
    exact hl.trans (hpt_last.trans (by rw [heq]; exact hcl.val_right))

end Papers.arxiv_1911_12795

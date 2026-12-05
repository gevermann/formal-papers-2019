module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis Wei, Karthikeyan Natesan Ramamurthy,
   Flavio du Pin Calmon, "Optimized Score Transformation for Consistent Fair Classification",
   Journal of Machine Learning Research 22 (2021) 1-78 / arXiv:1906.00066 (v3),
   https://arxiv.org/abs/1906.00066. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1906_00066.UniformConvergence

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Variance
import Mathlib.Topology.Order.IntermediateValue

/-!
# Asymptotic Dual Consistency (Theorem 6 Counterpart) and Non-Vacuity Witness

This module formalizes an asymptotic counterpart of Theorem 6 (`thm:dualConsistency`,
`20-1143.tex:648-657`; see `Theorem6DualConsistency.lean` for the finite-sample theorem) —
optimality in measure of empirical dual solutions $\hat{\lambda}$ for both mean score parity
(MSP) and generalized equalized odds (GEO) — together with a concrete non-degenerate `Fin 2 × Fin 2`
witness demonstrating joint satisfiability of all hypotheses on a fairness-constrained problem.
Convergence in measure is stated over `P_r.prod (Measure.infinitePi fun _ ↦ P)`, modeling a
pre-trained or sample-split base score estimator `rHat` on `(Ω_r, P_r)` independent of the ADMM
empirical sample `ℕ → Ω` (`20-1143.tex:346`).

- **Constrained ball consistency**: directly on any compact $\ell_1$ ball `l1ClosedBall R`.
- **Unconstrained dual consistency via convex boundary localization**: although plug-in
  estimates break the $\log 2 / \varepsilon$ bound for the empirical sublevel set $\hat{\Lambda}_0$
  (`ErrataCounterexamples.lean`), convexity of `empiricalDualObj` together with uniform
  convergence on `l1ClosedBall (Real.log 2 / ε + 1)` forces every unconstrained empirical global
  minimizer $\hat{\lambda}$ into `l1ClosedBall (Real.log 2 / ε + 1)` with probability tending to
  $1$, yielding $J(\hat{\lambda}) \overset{p}{\to} J(\lambda^*)$ under
  `P_r.prod (Measure.infinitePi fun _ ↦ P)`.
- **Intended-domain witness**: a concrete distribution on `Fin 2 × Fin 2` with non-constant
  original score (`1/4` vs `3/4`) violating both MSP and GEO fairness at `ε = 1/10`, strictly
  feasible constant score `1/2`, clamped empirical frequency estimators, and noisy score estimates
  satisfying all hypotheses of both MSP and GEO consistency theorems simultaneously.

## Main declarations

- `Papers.arxiv_1906_00066.abs_val_isMinOn_sub_le_two_mul_sSup`,
  `Papers.arxiv_1906_00066.isMinOn_unconstrained_mem_l1ClosedBall`: deterministic convex
  boundary localization on compact $\ell_1$ balls.
- `Papers.arxiv_1906_00066.isMinOn_mspDualObj_mem_l1ClosedBall`,
  `Papers.arxiv_1906_00066.isMinOn_geoDualObj_mem_l1ClosedBall`,
  `Papers.arxiv_1906_00066.mspDualObj_sphere_ge`,
  `Papers.arxiv_1906_00066.geoDualObj_sphere_ge`: population minimizer and sphere bounds.
- `Papers.arxiv_1906_00066.thm_mspDual_consistency_ball`,
  `Papers.arxiv_1906_00066.thm_geoDual_consistency_ball`: ball-constrained consistency.
- `Papers.arxiv_1906_00066.thm_mspDual_consistency`,
  `Papers.arxiv_1906_00066.thm_geoDual_consistency`: unconstrained asymptotic Theorem 6
  for MSP and GEO.
- `Papers.arxiv_1906_00066.witnessMeasure`,
  `Papers.arxiv_1906_00066.witnessMeasure_origScore`,
  `Papers.arxiv_1906_00066.witnessMeasure_joint_msp_and_geo_consistency`: concrete non-vacuity
  witness on `Fin 2 × Fin 2`.

## Source correspondence

Corresponds to the asymptotic counterpart of `arXiv:1906.00066v3` (`20-1143.tex` Section 5.2
Theorem 6 `thm:dualConsistency`; see `Theorem6DualConsistency.lean` for finite-sample bounds).

## Formalization notes

Uses convex boundary localization on `l1ClosedBall (Real.log 2 / ε + 1)` to bypass Lemma 9's
false empirical sublevel claim (`ErrataCounterexamples.lean`, `README.md` ## Formalization Notes).
-/

public section

namespace Papers.arxiv_1906_00066

open Filter MeasureTheory Real Set
open scoped Topology ENNReal ProbabilityTheory

section ConvexBoundaryLocalization

/-- Objective-value optimality bound on a compact $\ell_1$ ball `l1ClosedBall R`: whenever
`lamStar` and `lamHat` minimize `J` and `JHat` on `l1ClosedBall R`, the population suboptimality
satisfies `|J lamHat - J lamStar| ≤ 2 * sSup ((fun lam ↦ |JHat lam - J lam|) '' B_R)`. -/
theorem abs_val_isMinOn_sub_le_two_mul_sSup {ι : Type*} [Fintype ι] {J JHat : (ι → ℝ) → ℝ}
    {R : ℝ} (hbdd : BddAbove ((fun lam ↦ |JHat lam - J lam|) '' l1ClosedBall R))
    {lamStar lamHat : ι → ℝ} (hStar_mem : lamStar ∈ l1ClosedBall R)
    (hStar_min : IsMinOn J (l1ClosedBall R) lamStar) (hHat_mem : lamHat ∈ l1ClosedBall R)
    (hHat_min : IsMinOn JHat (l1ClosedBall R) lamHat) :
    |J lamHat - J lamStar| ≤ 2 * sSup ((fun lam ↦ |JHat lam - J lam|) '' l1ClosedBall R) := by
  have hJ_le : J lamStar ≤ J lamHat := hStar_min hHat_mem
  have hJH_le : JHat lamHat ≤ JHat lamStar := hHat_min hStar_mem
  have h1 : |JHat lamHat - J lamHat| ≤
      sSup ((fun lam ↦ |JHat lam - J lam|) '' l1ClosedBall R) :=
    le_csSup hbdd ⟨lamHat, hHat_mem, rfl⟩
  have h2 : |JHat lamStar - J lamStar| ≤
      sSup ((fun lam ↦ |JHat lam - J lam|) '' l1ClosedBall R) :=
    le_csSup hbdd ⟨lamStar, hStar_mem, rfl⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hJ_le)]
  linarith [neg_le_abs (JHat lamHat - J lamHat), le_abs_self (JHat lamStar - J lamStar)]

/-- Convex boundary localization: if convex `JHat : (ι → ℝ) → ℝ` has an unconstrained global
minimizer `lamHat`, `lamStar ∈ l1ClosedBall R₀` for `R₀ < R₁`, `J lam ≥ J lamStar + ε` on the
$\ell_1$ sphere of radius `R₁`, and `sup_{λ ∈ B_{R₁}} |JHat λ - J λ| < ε / 2`, then every
unconstrained global minimizer `lamHat` lies in `l1ClosedBall R₁`. -/
theorem isMinOn_unconstrained_mem_l1ClosedBall {ι : Type*} [Fintype ι] {J JHat : (ι → ℝ) → ℝ}
    {R₀ R₁ ε : ℝ} (hJHat_conv : ConvexOn ℝ Set.univ JHat)
    (hbdd : BddAbove ((fun lam ↦ |JHat lam - J lam|) '' l1ClosedBall R₁))
    {lamStar lamHat : ι → ℝ} (hStar_mem : lamStar ∈ l1ClosedBall R₀) (hR : R₀ < R₁)
    (hboundary : ∀ lam : ι → ℝ, ∑ i : ι, |lam i| = R₁ → J lamStar + ε ≤ J lam)
    (hsSup : sSup ((fun lam ↦ |JHat lam - J lam|) '' l1ClosedBall R₁) < ε / 2)
    (hHat_min : IsMinOn JHat Set.univ lamHat) :
    lamHat ∈ l1ClosedBall R₁ := by
  by_contra hnot
  have hgt : R₁ < ∑ i : ι, |lamHat i| := lt_of_not_ge ((mem_l1ClosedBall_iff R₁ lamHat).not.mp hnot)
  have hlt₀ : ∑ i : ι, |lamStar i| < R₁ :=
    ((mem_l1ClosedBall_iff R₀ lamStar).mp hStar_mem).trans_lt hR
  let φ : ℝ → ℝ := fun t ↦ ∑ i : ι, |((1 - t) • lamStar + t • lamHat) i|
  have hφ_cont : Continuous φ := continuous_finsetSum _ fun i _ ↦ continuous_abs.comp
    (((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const))
  have hφ0 : φ 0 = ∑ i : ι, |lamStar i| := by simp [φ]
  have hφ1 : φ 1 = ∑ i : ι, |lamHat i| := by simp [φ]
  obtain ⟨t, ht, ht_eq⟩ := intermediate_value_Icc zero_le_one hφ_cont.continuousOn
    (show R₁ ∈ Icc (φ 0) (φ 1) from ⟨hφ0.symm ▸ hlt₀.le, hφ1.symm ▸ hgt.le⟩)
  set lamTilde : ι → ℝ := (1 - t) • lamStar + t • lamHat
  have hTilde_eq : ∑ i : ι, |lamTilde i| = R₁ := ht_eq
  have hTilde_mem : lamTilde ∈ l1ClosedBall R₁ :=
    (mem_l1ClosedBall_iff R₁ lamTilde).mpr hTilde_eq.le
  have hStar_mem1 : lamStar ∈ l1ClosedBall R₁ := (mem_l1ClosedBall_iff R₁ lamStar).mpr hlt₀.le
  have herr_tilde : |JHat lamTilde - J lamTilde| < ε / 2 :=
    (le_csSup hbdd ⟨lamTilde, hTilde_mem, rfl⟩).trans_lt hsSup
  have herr_star : |JHat lamStar - J lamStar| < ε / 2 :=
    (le_csSup hbdd ⟨lamStar, hStar_mem1, rfl⟩).trans_lt hsSup
  have hJ_tilde := hboundary lamTilde hTilde_eq
  have hJH_strict : JHat lamStar < JHat lamTilde := by
    linarith [(abs_lt.mp herr_tilde).1, (abs_lt.mp herr_star).2]
  have hconv : JHat lamTilde ≤ (1 - t) * JHat lamStar + t * JHat lamHat := by
    simpa only [smul_eq_mul] using hJHat_conv.2 trivial trivial (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hmin : JHat lamHat ≤ JHat lamStar := hHat_min trivial
  have hJH_le : JHat lamTilde ≤ JHat lamStar := by
    linarith [mul_le_mul_of_nonneg_left hmin ht.1]
  linarith

private lemma tendstoInMeasure_of_ball_isMinOn {Ω_m ι : Type*} [MeasurableSpace Ω_m] [Fintype ι]
    (μ : Measure Ω_m) (J : (ι → ℝ) → ℝ) (JHat : ℕ → Ω_m → (ι → ℝ) → ℝ) {R : ℝ}
    (hbdd : ∀ n p, BddAbove ((fun lam ↦ |JHat n p lam - J lam|) '' l1ClosedBall R))
    (lamStar : ι → ℝ) (hStar_mem : lamStar ∈ l1ClosedBall R)
    (hStar_min : IsMinOn J (l1ClosedBall R) lamStar)
    (lamHat : ℕ → Ω_m → ι → ℝ) (hHat_mem : ∀ n p, lamHat n p ∈ l1ClosedBall R)
    (hHat_min : ∀ n p, IsMinOn (JHat n p) (l1ClosedBall R) (lamHat n p))
    (hS : TendstoInMeasure μ (fun n p ↦
      sSup ((fun lam ↦ |JHat n p lam - J lam|) '' l1ClosedBall R)) atTop (fun _ ↦ 0)) :
    TendstoInMeasure μ (fun n p ↦ J (lamHat n p)) atTop (fun _ ↦ J lamStar) := by
  rw [tendstoInMeasure_iff_norm] at hS ⊢
  intro η hη
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hS (η / 2) (half_pos hη)) (fun _ ↦ zero_le) fun n ↦ measure_mono fun p hp ↦ ?_
  simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs] at hp ⊢
  have hbd := abs_val_isMinOn_sub_le_two_mul_sSup (hbdd n p) hStar_mem hStar_min
    (hHat_mem n p) (hHat_min n p)
  have hs_nn : 0 ≤ sSup ((fun lam ↦ |JHat n p lam - J lam|) '' l1ClosedBall R) :=
    Real.sSup_nonneg fun _ ⟨_, _, hEq⟩ ↦ hEq ▸ abs_nonneg _
  rw [abs_of_nonneg hs_nn]
  linarith

private lemma tendstoInMeasure_of_unconstrained_isMinOn {Ω_m ι : Type*} [MeasurableSpace Ω_m]
    [Fintype ι] (μ : Measure Ω_m) (J : (ι → ℝ) → ℝ) (JHat : ℕ → Ω_m → (ι → ℝ) → ℝ)
    {R₀ R₁ ε : ℝ} (hε : 0 < ε) (hJHat_conv : ∀ n p, ConvexOn ℝ Set.univ (JHat n p))
    (hbdd : ∀ n p, BddAbove ((fun lam ↦ |JHat n p lam - J lam|) '' l1ClosedBall R₁))
    (lamStar : ι → ℝ) (hStar_mem : lamStar ∈ l1ClosedBall R₀) (hR : R₀ < R₁)
    (hboundary : ∀ lam : ι → ℝ, ∑ i : ι, |lam i| = R₁ → J lamStar + ε ≤ J lam)
    (hStar_min : IsMinOn J Set.univ lamStar)
    (lamHat : ℕ → Ω_m → ι → ℝ) (hHat_min : ∀ n p, IsMinOn (JHat n p) Set.univ (lamHat n p))
    (hS : TendstoInMeasure μ (fun n p ↦
      sSup ((fun lam ↦ |JHat n p lam - J lam|) '' l1ClosedBall R₁)) atTop (fun _ ↦ 0)) :
    TendstoInMeasure μ (fun n p ↦ J (lamHat n p)) atTop (fun _ ↦ J lamStar) := by
  rw [tendstoInMeasure_iff_norm] at hS ⊢
  intro η hη
  set η' : ℝ := min (η / 2) (ε / 2)
  have hη' : 0 < η' := lt_min (half_pos hη) (half_pos hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hS η' hη') (fun _ ↦ zero_le) fun n ↦ measure_mono fun p hp ↦ ?_
  simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs] at hp ⊢
  set S : ℝ := sSup ((fun lam ↦ |JHat n p lam - J lam|) '' l1ClosedBall R₁)
  have hS_nn : 0 ≤ S := Real.sSup_nonneg fun _ ⟨_, _, hEq⟩ ↦ hEq ▸ abs_nonneg _
  rw [abs_of_nonneg hS_nn]
  by_contra! hlt
  have hlt_eps : S < ε / 2 := hlt.trans_le (min_le_right _ _)
  have hHat_mem := isMinOn_unconstrained_mem_l1ClosedBall (hJHat_conv n p) (hbdd n p)
    hStar_mem hR hboundary hlt_eps (hHat_min n p)
  have hStar_mem1 : lamStar ∈ l1ClosedBall R₁ :=
    (mem_l1ClosedBall_iff R₁ lamStar).mpr
      (((mem_l1ClosedBall_iff R₀ lamStar).mp hStar_mem).trans_lt hR).le
  have hbd := abs_val_isMinOn_sub_le_two_mul_sSup (hbdd n p) hStar_mem1
    (fun lam _ ↦ hStar_min trivial) hHat_mem (fun lam _ ↦ hHat_min n p trivial)
  have hlt_eta : S < η / 2 := hlt.trans_le (min_le_left _ _)
  linarith

end ConvexBoundaryLocalization

section DualConsistency

/-- Every global minimizer of `mspDualObj` lies in `l1ClosedBall (Real.log 2 / ε)`. -/
theorem isMinOn_mspDualObj_mem_l1ClosedBall {Ω 𝒳 𝒜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [Fintype 𝒜] (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → 𝒳}
    (hX : Measurable X) {A : Ω → 𝒜} [MeasurableSpace 𝒜] (hA : Measurable A)
    [MeasurableSingletonClass 𝒜] (hA_pos : ∀ a, 0 < P.real {ω | A ω = a}) {r : 𝒳 → ℝ}
    (hr_meas : Measurable r) (hr_mem : ∀ x, r x ∈ Icc 0 1) {ε : ℝ} (hε : 0 < ε)
    {lamStar : 𝒜 → ℝ} (hmin : IsMinOn (mspDualObj P X A r ε) Set.univ lamStar) :
    lamStar ∈ l1ClosedBall (Real.log 2 / ε) :=
  (mem_l1ClosedBall_iff _ _).mpr <|
    msp_l1_norm_le_of_mem_Lambda0 P hX hA hA_pos hr_meas hr_mem hε
      ((mem_Lambda0_iff _ _).mpr (hmin trivial))

/-- Every global minimizer of `geoDualObj` lies in `l1ClosedBall (Real.log 2 / ε)`. -/
theorem isMinOn_geoDualObj_mem_l1ClosedBall {Ω 𝒳 𝒜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [Fintype 𝒜] (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → 𝒳}
    (hX : Measurable X) {Y : Ω → Fin 2} (hY : Measurable Y) {A : Ω → 𝒜} [MeasurableSpace 𝒜]
    (hA : Measurable A) [MeasurableSingletonClass 𝒜]
    (hAY_pos : ∀ a y, 0 < P.real {ω | A ω = a ∧ Y ω = y}) {r : 𝒳 → ℝ} (hr_meas : Measurable r)
    (hr_mem : ∀ x, r x ∈ Icc 0 1) {ε : ℝ} (hε : 0 < ε) {lamStar : 𝒜 × Fin 2 → ℝ}
    (hmin : IsMinOn (geoDualObj P X Y A r ε) Set.univ lamStar) :
    lamStar ∈ l1ClosedBall (Real.log 2 / ε) :=
  (mem_l1ClosedBall_iff _ _).mpr <|
    geo_l1_norm_le_of_mem_Lambda0 P hX hY hA hAY_pos hr_meas hr_mem hε
      ((mem_Lambda0_iff _ _).mpr (hmin trivial))

/-- Sphere separation bound for `mspDualObj` at radius `Real.log 2 / ε + 1`. -/
theorem mspDualObj_sphere_ge {Ω 𝒳 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] [Fintype 𝒜]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → 𝒳} (hX : Measurable X) {A : Ω → 𝒜}
    [MeasurableSpace 𝒜] (hA : Measurable A) [MeasurableSingletonClass 𝒜]
    (hA_pos : ∀ a, 0 < P.real {ω | A ω = a}) {r : 𝒳 → ℝ} (hr_meas : Measurable r)
    (hr_mem : ∀ x, r x ∈ Icc 0 1) {ε : ℝ} (hε : 0 < ε) {lamStar : 𝒜 → ℝ}
    (hmin : IsMinOn (mspDualObj P X A r ε) Set.univ lamStar) {lam : 𝒜 → ℝ}
    (hsphere : ∑ a : 𝒜, |lam a| = Real.log 2 / ε + 1) :
    mspDualObj P X A r ε lamStar + ε ≤ mspDualObj P X A r ε lam := by
  have hstar_le : mspDualObj P X A r ε lamStar ≤ 0 :=
    (hmin trivial).trans (mspDualObj_zero_le_zero P X A hr_mem ε)
  have hlb := neg_log_two_le_integral_dualSurrogate_msp P hX hA hA_pos hr_meas hr_mem lam
  have hlam := mspDualObj_def P X A r ε lam
  rw [hsphere] at hlam
  rw [hlam]
  have hcancel : -Real.log 2 + ε * (Real.log 2 / ε + 1) = ε := by
    field_simp [hε.ne']; ring
  linarith

/-- Sphere separation bound for `geoDualObj` at radius `Real.log 2 / ε + 1`. -/
theorem geoDualObj_sphere_ge {Ω 𝒳 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] [Fintype 𝒜]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → Fin 2}
    (hY : Measurable Y) {A : Ω → 𝒜} [MeasurableSpace 𝒜] (hA : Measurable A)
    [MeasurableSingletonClass 𝒜] (hAY_pos : ∀ a y, 0 < P.real {ω | A ω = a ∧ Y ω = y})
    {r : 𝒳 → ℝ} (hr_meas : Measurable r) (hr_mem : ∀ x, r x ∈ Icc 0 1) {ε : ℝ} (hε : 0 < ε)
    {lamStar : 𝒜 × Fin 2 → ℝ} (hmin : IsMinOn (geoDualObj P X Y A r ε) Set.univ lamStar)
    {lam : 𝒜 × Fin 2 → ℝ} (hsphere : ∑ ay : 𝒜 × Fin 2, |lam ay| = Real.log 2 / ε + 1) :
    geoDualObj P X Y A r ε lamStar + ε ≤ geoDualObj P X Y A r ε lam := by
  have hstar_le : geoDualObj P X Y A r ε lamStar ≤ 0 :=
    (hmin trivial).trans (geoDualObj_zero_le_zero P X Y A hr_mem ε)
  have hlb := neg_log_two_le_integral_dualSurrogate_geo P hX hY hA hAY_pos hr_meas hr_mem lam
  have hlam := geoDualObj_def P X Y A r ε lam
  rw [hsphere] at hlam
  rw [hlam]
  have hcancel : -Real.log 2 + ε * (Real.log 2 / ε + 1) = ε := by
    field_simp [hε.ne']; ring
  linarith

private lemma prob_delta_le_one {Ω 𝒜 : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (A : Ω → 𝒜) {δ : ℝ} (hA_ge : ∀ a : 𝒜, δ ≤ P.real {ω | A ω = a}) :
    δ ≤ 1 := by
  have hne : (Set.univ : Set Ω).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have hu : P Set.univ = 0 := by rw [h, measure_empty]
    simp at hu
  obtain ⟨ω₀, _⟩ := hne
  exact (hA_ge (A ω₀)).trans ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)

/-- Ball-constrained asymptotic dual consistency for MSP over `l1ClosedBall R` under
`P_r.prod (Measure.infinitePi fun _ ↦ P)` for a pre-trained or sample-split base score estimator
`rHat` on `(Ω_r, P_r)` independent of the ADMM empirical sample `ℕ → Ω`. -/
theorem thm_mspDual_consistency_ball
    {Ω Ω_r 𝒳 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω_r] [MeasurableSpace 𝒳]
    [Fintype 𝒜] [DecidableEq 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsProbabilityMeasure P] (P_r : Measure Ω_r) [IsProbabilityMeasure P_r]
    {X : Ω → 𝒳} (hX : Measurable X) {A : Ω → 𝒜} (hA : Measurable A)
    {attr : 𝒳 → 𝒜} (hattr : Measurable attr) (hA_eq : (fun ω ↦ attr (X ω)) =ᵐ[P] A)
    {r : 𝒳 → ℝ} (hr_meas : Measurable r) (hr_mem : ∀ x, r x ∈ Icc 0 1)
    {rHat : ℕ → Ω_r → 𝒳 → ℝ} (hrHat_meas : ∀ n, Measurable (Function.uncurry (rHat n)))
    (hrHat_mem : ∀ n ω_r x, rHat n ω_r x ∈ Icc 0 1)
    (ε : ℝ) {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ)
    {pHatA : ℕ → Ω_r × (ℕ → Ω) → 𝒜 → ℝ} (hpHatA_mem : ∀ n p a, pHatA n p a ∈ Icc δ 1)
    (hA_ge : ∀ a : 𝒜, δ ≤ P.real {ω | A ω = a})
    (hpHatA_tendsto : ∀ a : 𝒜, TendstoInMeasure (P_r.prod (Measure.infinitePi fun _ : ℕ ↦ P))
      (fun n p ↦ pHatA n p a) atTop (fun _ ↦ P.real {ω | A ω = a}))
    (hrHat_tv : TendstoInMeasure P_r (fun n ω_r ↦
      MeasureTheory.tvDist (P.map (fun ω ↦ (A ω, rHat n ω_r (X ω))))
        (P.map (fun ω ↦ (A ω, r (X ω))))) atTop (fun _ ↦ 0))
    {lamHat : ℕ → Ω_r × (ℕ → Ω) → 𝒜 → ℝ}
    (hlamHat_mem : ∀ n p, lamHat n p ∈ l1ClosedBall R)
    (hlamHat : ∀ n p, IsMinOn (empiricalDualObj (fun i : Fin n ↦ rHat n p.1 (X (p.2 i)))
      (fun i a ↦ mspEmpiricalFeatureKnownA (pHatA n p) (A (p.2 i)) a) ε)
      (l1ClosedBall R) (lamHat n p))
    {lamStar : 𝒜 → ℝ} (hlamStar_mem : lamStar ∈ l1ClosedBall R)
    (hlamStar : IsMinOn (mspDualObj P X A r ε) (l1ClosedBall R) lamStar) :
    TendstoInMeasure (P_r.prod (Measure.infinitePi fun _ : ℕ ↦ P))
      (fun n p ↦ mspDualObj P X A r ε (lamHat n p)) atTop
      (fun _ ↦ mspDualObj P X A r ε lamStar) := by
  have hδ1 : δ ≤ 1 := prob_delta_le_one P A hA_ge
  have hS := tendstoInMeasure_sSup_mspEmpiricalDualObj_sub_mspDualObj P P_r hX hA hattr hA_eq
    hr_meas hr_mem hrHat_meas hrHat_mem ε hR hδ hδ1 hpHatA_mem hA_ge hpHatA_tendsto hrHat_tv
  have hbdd : ∀ n (p : Ω_r × (ℕ → Ω)), BddAbove ((fun lam : 𝒜 → ℝ ↦
      |empiricalDualObj (fun i : Fin n ↦ rHat n p.1 (X (p.2 i)))
          (fun i a ↦ mspEmpiricalFeatureKnownA (pHatA n p) (A (p.2 i)) a) ε lam -
        mspDualObj P X A r ε lam|) '' l1ClosedBall R) := fun n p ↦ by
    have hcont : Continuous (fun lam : 𝒜 → ℝ ↦
        |empiricalDualObj (fun i : Fin n ↦ rHat n p.1 (X (p.2 i)))
            (fun i a ↦ mspEmpiricalFeatureKnownA (pHatA n p) (A (p.2 i)) a) ε lam -
          mspDualObj P X A r ε lam|) :=
      ((continuous_empiricalDualObj (fun i : Fin n ↦ rHat n p.1 (X (p.2 i)))
          (fun i ↦ hrHat_mem n p.1 (X (p.2 i))) _ ε).sub
        (continuous_mspDualObj P hX A (fun a ↦ hδ.trans_le (hA_ge a)) hr_meas hr_mem ε)).abs
    exact ((l1ClosedBall_isCompact R).image hcont).bddAbove
  exact tendstoInMeasure_of_ball_isMinOn _ _ _ hbdd lamStar hlamStar_mem hlamStar
    lamHat hlamHat_mem hlamHat hS

/-- Ball-constrained asymptotic dual consistency for GEO over `l1ClosedBall R` under
`P_r.prod (Measure.infinitePi fun _ ↦ P)` for a pre-trained or sample-split base score estimator
`rHat` on `(Ω_r, P_r)` independent of the ADMM empirical sample `ℕ → Ω`. -/
theorem thm_geoDual_consistency_ball
    {Ω Ω_r 𝒳 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω_r] [MeasurableSpace 𝒳]
    [Fintype 𝒜] [DecidableEq 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsProbabilityMeasure P] (P_r : Measure Ω_r) [IsProbabilityMeasure P_r]
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → Fin 2} (hY : Measurable Y)
    {A : Ω → 𝒜} (hA : Measurable A)
    {attr : 𝒳 → 𝒜} (hattr : Measurable attr) (hA_eq : (fun ω ↦ attr (X ω)) =ᵐ[P] A)
    {rHat : ℕ → Ω_r → 𝒳 → ℝ} (hrHat_meas : ∀ n, Measurable (Function.uncurry (rHat n)))
    (hrHat_mem : ∀ n ω_r x, rHat n ω_r x ∈ Icc 0 1)
    (ε : ℝ) {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ)
    {pHatAY : ℕ → Ω_r × (ℕ → Ω) → 𝒜 → Fin 2 → ℝ}
    (hpHatAY_mem : ∀ n p a y, pHatAY n p a y ∈ Icc δ 1)
    (hAY_ge : ∀ (a : 𝒜) (y : Fin 2), δ ≤ P.real {ω | A ω = a ∧ Y ω = y})
    (hpHatAY_tendsto : ∀ (a : 𝒜) (y : Fin 2),
      TendstoInMeasure (P_r.prod (Measure.infinitePi fun _ : ℕ ↦ P))
        (fun n p ↦ pHatAY n p a y) atTop (fun _ ↦ P.real {ω | A ω = a ∧ Y ω = y}))
    (hrHat_tv : TendstoInMeasure P_r (fun n ω_r ↦
      MeasureTheory.tvDist (P.map (fun ω ↦ (A ω, rHat n ω_r (X ω))))
        (P.map (fun ω ↦ (A ω, origScore P X Y (X ω))))) atTop (fun _ ↦ 0))
    {lamHat : ℕ → Ω_r × (ℕ → Ω) → 𝒜 × Fin 2 → ℝ}
    (hlamHat_mem : ∀ n p, lamHat n p ∈ l1ClosedBall R)
    (hlamHat : ∀ n p, IsMinOn (empiricalDualObj (fun i : Fin n ↦ rHat n p.1 (X (p.2 i)))
      (fun i ay ↦ geoEmpiricalFeatureKnownA (fun y ↦ ∑ a : 𝒜, pHatAY n p a y)
        (fun a y ↦ pHatAY n p a y / ∑ a' : 𝒜, pHatAY n p a' y)
        (A (p.2 i)) (rHat n p.1 (X (p.2 i))) ay) ε) (l1ClosedBall R) (lamHat n p))
    {lamStar : 𝒜 × Fin 2 → ℝ} (hlamStar_mem : lamStar ∈ l1ClosedBall R)
    (hlamStar : IsMinOn (geoDualObj P X Y A (origScore P X Y) ε) (l1ClosedBall R) lamStar) :
    TendstoInMeasure (P_r.prod (Measure.infinitePi fun _ : ℕ ↦ P))
      (fun n p ↦ geoDualObj P X Y A (origScore P X Y) ε (lamHat n p)) atTop
      (fun _ ↦ geoDualObj P X Y A (origScore P X Y) ε lamStar) := by
  have hS := tendstoInMeasure_sSup_geoEmpiricalDualObj_sub_geoDualObj P P_r hX hY hA hattr hA_eq
    hrHat_meas hrHat_mem ε hR hδ hpHatAY_mem hAY_ge hpHatAY_tendsto hrHat_tv
  have hbdd : ∀ n (p : Ω_r × (ℕ → Ω)), BddAbove ((fun lam : 𝒜 × Fin 2 → ℝ ↦
      |empiricalDualObj (fun i : Fin n ↦ rHat n p.1 (X (p.2 i)))
          (fun i ay ↦ geoEmpiricalFeatureKnownA (fun y ↦ ∑ a : 𝒜, pHatAY n p a y)
            (fun a y ↦ pHatAY n p a y / ∑ a' : 𝒜, pHatAY n p a' y)
            (A (p.2 i)) (rHat n p.1 (X (p.2 i))) ay) ε lam -
        geoDualObj P X Y A (origScore P X Y) ε lam|) '' l1ClosedBall R) := fun n p ↦ by
    have hcont : Continuous (fun lam : 𝒜 × Fin 2 → ℝ ↦
        |empiricalDualObj (fun i : Fin n ↦ rHat n p.1 (X (p.2 i)))
            (fun i ay ↦ geoEmpiricalFeatureKnownA (fun y ↦ ∑ a : 𝒜, pHatAY n p a y)
              (fun a y ↦ pHatAY n p a y / ∑ a' : 𝒜, pHatAY n p a' y)
              (A (p.2 i)) (rHat n p.1 (X (p.2 i))) ay) ε lam -
          geoDualObj P X Y A (origScore P X Y) ε lam|) :=
      ((continuous_empiricalDualObj (fun i : Fin n ↦ rHat n p.1 (X (p.2 i)))
          (fun i ↦ hrHat_mem n p.1 (X (p.2 i))) _ ε).sub
        (continuous_geoDualObj P hX Y A (fun a y ↦ hδ.trans_le (hAY_ge a y))
          (origScore_measurable P X Y) (origScore_mem_Icc P X Y) ε)).abs
    exact ((l1ClosedBall_isCompact R).image hcont).bddAbove
  exact tendstoInMeasure_of_ball_isMinOn _ _ _ hbdd lamStar hlamStar_mem hlamStar
    lamHat hlamHat_mem hlamHat hS

/-- Asymptotic Theorem 6 (`thm:dualConsistency`) for the MSP dual: under test-time-$A$
(`ass:Atrue`), `0 < ε` (`ass:epsilon`), bounded positive-probability estimates (`ass:pAY`), joint
total variation score consistency (repairing `ass:rhatTV`), and a pre-trained or sample-split
base score estimator `rHat` on an independent auxiliary space `(Ω_r, P_r)`, any family of global
minimizers `lamHat n p` of `empiricalDualObj` satisfies
`mspDualObj P X A r ε (lamHat n p) → mspDualObj P X A r ε lamStar` in
`P_r.prod (Measure.infinitePi fun _ ↦ P)`-measure. -/
theorem thm_mspDual_consistency
    {Ω Ω_r 𝒳 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω_r] [MeasurableSpace 𝒳]
    [Fintype 𝒜] [DecidableEq 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsProbabilityMeasure P] (P_r : Measure Ω_r) [IsProbabilityMeasure P_r]
    {X : Ω → 𝒳} (hX : Measurable X) {A : Ω → 𝒜} (hA : Measurable A)
    {attr : 𝒳 → 𝒜} (hattr : Measurable attr) (hA_eq : (fun ω ↦ attr (X ω)) =ᵐ[P] A)
    {r : 𝒳 → ℝ} (hr_meas : Measurable r) (hr_mem : ∀ x, r x ∈ Icc 0 1)
    {rHat : ℕ → Ω_r → 𝒳 → ℝ} (hrHat_meas : ∀ n, Measurable (Function.uncurry (rHat n)))
    (hrHat_mem : ∀ n ω_r x, rHat n ω_r x ∈ Icc 0 1)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    {pHatA : ℕ → Ω_r × (ℕ → Ω) → 𝒜 → ℝ} (hpHatA_mem : ∀ n p a, pHatA n p a ∈ Icc δ 1)
    (hA_ge : ∀ a : 𝒜, δ ≤ P.real {ω | A ω = a})
    (hpHatA_tendsto : ∀ a : 𝒜, TendstoInMeasure (P_r.prod (Measure.infinitePi fun _ : ℕ ↦ P))
      (fun n p ↦ pHatA n p a) atTop (fun _ ↦ P.real {ω | A ω = a}))
    (hrHat_tv : TendstoInMeasure P_r (fun n ω_r ↦
      MeasureTheory.tvDist (P.map (fun ω ↦ (A ω, rHat n ω_r (X ω))))
        (P.map (fun ω ↦ (A ω, r (X ω))))) atTop (fun _ ↦ 0))
    {lamHat : ℕ → Ω_r × (ℕ → Ω) → 𝒜 → ℝ}
    (hlamHat : ∀ n p, IsMinOn (empiricalDualObj (fun i : Fin n ↦ rHat n p.1 (X (p.2 i)))
      (fun i a ↦ mspEmpiricalFeatureKnownA (pHatA n p) (A (p.2 i)) a) ε) Set.univ (lamHat n p))
    {lamStar : 𝒜 → ℝ} (hlamStar : IsMinOn (mspDualObj P X A r ε) Set.univ lamStar) :
    TendstoInMeasure (P_r.prod (Measure.infinitePi fun _ : ℕ ↦ P))
      (fun n p ↦ mspDualObj P X A r ε (lamHat n p)) atTop
      (fun _ ↦ mspDualObj P X A r ε lamStar) := by
  have hδ1 : δ ≤ 1 := prob_delta_le_one P A hA_ge
  have hA_pos : ∀ a : 𝒜, 0 < P.real {ω | A ω = a} := fun a ↦ hδ.trans_le (hA_ge a)
  set R₀ : ℝ := Real.log 2 / ε
  set R₁ : ℝ := Real.log 2 / ε + 1
  have hR₀_nn : 0 ≤ R₀ := div_nonneg (Real.log_nonneg one_le_two) hε.le
  have hR₁_nn : 0 ≤ R₁ := by linarith
  have hR : R₀ < R₁ := lt_add_one R₀
  have hStar_mem : lamStar ∈ l1ClosedBall R₀ :=
    isMinOn_mspDualObj_mem_l1ClosedBall P hX hA hA_pos hr_meas hr_mem hε hlamStar
  have hS := tendstoInMeasure_sSup_mspEmpiricalDualObj_sub_mspDualObj P P_r hX hA hattr hA_eq
    hr_meas hr_mem hrHat_meas hrHat_mem ε hR₁_nn hδ hδ1 hpHatA_mem hA_ge hpHatA_tendsto hrHat_tv
  have hconv : ∀ n (p : Ω_r × (ℕ → Ω)), ConvexOn ℝ Set.univ
      (empiricalDualObj (fun i : Fin n ↦ rHat n p.1 (X (p.2 i)))
        (fun i a ↦ mspEmpiricalFeatureKnownA (pHatA n p) (A (p.2 i)) a) ε) :=
    fun n p ↦ convexOn_empiricalDualObj _ (fun i ↦ hrHat_mem n p.1 (X (p.2 i))) _ hε.le
  have hbdd : ∀ n (p : Ω_r × (ℕ → Ω)), BddAbove ((fun lam : 𝒜 → ℝ ↦
      |empiricalDualObj (fun i : Fin n ↦ rHat n p.1 (X (p.2 i)))
          (fun i a ↦ mspEmpiricalFeatureKnownA (pHatA n p) (A (p.2 i)) a) ε lam -
        mspDualObj P X A r ε lam|) '' l1ClosedBall R₁) := fun n p ↦ by
    have hcont : Continuous (fun lam : 𝒜 → ℝ ↦
        |empiricalDualObj (fun i : Fin n ↦ rHat n p.1 (X (p.2 i)))
            (fun i a ↦ mspEmpiricalFeatureKnownA (pHatA n p) (A (p.2 i)) a) ε lam -
          mspDualObj P X A r ε lam|) :=
      ((continuous_empiricalDualObj (fun i : Fin n ↦ rHat n p.1 (X (p.2 i)))
          (fun i ↦ hrHat_mem n p.1 (X (p.2 i))) _ ε).sub
        (continuous_mspDualObj P hX A hA_pos hr_meas hr_mem ε)).abs
    exact ((l1ClosedBall_isCompact R₁).image hcont).bddAbove
  have hboundary : ∀ lam : 𝒜 → ℝ, ∑ a : 𝒜, |lam a| = R₁ →
      mspDualObj P X A r ε lamStar + ε ≤ mspDualObj P X A r ε lam :=
    fun lam hsphere ↦ mspDualObj_sphere_ge P hX hA hA_pos hr_meas hr_mem hε hlamStar hsphere
  exact tendstoInMeasure_of_unconstrained_isMinOn _ _ _ hε hconv hbdd lamStar hStar_mem hR
    hboundary hlamStar lamHat hlamHat hS

/-- Asymptotic Theorem 6 (`thm:dualConsistency`) for the GEO dual: under test-time-$A$
(`ass:Atrue`), `0 < ε` (`ass:epsilon`), bounded positive-probability estimates (`ass:pAY`), joint
total variation score consistency (repairing `ass:rhatTV`), and a pre-trained or sample-split
base score estimator `rHat` on an independent auxiliary space `(Ω_r, P_r)`, any family of global
minimizers `lamHat n p` of `empiricalDualObj` satisfies
`geoDualObj P X Y A (origScore P X Y) ε (lamHat n p) → geoDualObj ... lamStar` in
`P_r.prod (Measure.infinitePi fun _ ↦ P)`-measure. -/
theorem thm_geoDual_consistency
    {Ω Ω_r 𝒳 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω_r] [MeasurableSpace 𝒳]
    [Fintype 𝒜] [DecidableEq 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsProbabilityMeasure P] (P_r : Measure Ω_r) [IsProbabilityMeasure P_r]
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → Fin 2} (hY : Measurable Y)
    {A : Ω → 𝒜} (hA : Measurable A)
    {attr : 𝒳 → 𝒜} (hattr : Measurable attr) (hA_eq : (fun ω ↦ attr (X ω)) =ᵐ[P] A)
    {rHat : ℕ → Ω_r → 𝒳 → ℝ} (hrHat_meas : ∀ n, Measurable (Function.uncurry (rHat n)))
    (hrHat_mem : ∀ n ω_r x, rHat n ω_r x ∈ Icc 0 1)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    {pHatAY : ℕ → Ω_r × (ℕ → Ω) → 𝒜 → Fin 2 → ℝ}
    (hpHatAY_mem : ∀ n p a y, pHatAY n p a y ∈ Icc δ 1)
    (hAY_ge : ∀ (a : 𝒜) (y : Fin 2), δ ≤ P.real {ω | A ω = a ∧ Y ω = y})
    (hpHatAY_tendsto : ∀ (a : 𝒜) (y : Fin 2),
      TendstoInMeasure (P_r.prod (Measure.infinitePi fun _ : ℕ ↦ P))
        (fun n p ↦ pHatAY n p a y) atTop (fun _ ↦ P.real {ω | A ω = a ∧ Y ω = y}))
    (hrHat_tv : TendstoInMeasure P_r (fun n ω_r ↦
      MeasureTheory.tvDist (P.map (fun ω ↦ (A ω, rHat n ω_r (X ω))))
        (P.map (fun ω ↦ (A ω, origScore P X Y (X ω))))) atTop (fun _ ↦ 0))
    {lamHat : ℕ → Ω_r × (ℕ → Ω) → 𝒜 × Fin 2 → ℝ}
    (hlamHat : ∀ n p, IsMinOn (empiricalDualObj (fun i : Fin n ↦ rHat n p.1 (X (p.2 i)))
      (fun i ay ↦ geoEmpiricalFeatureKnownA (fun y ↦ ∑ a : 𝒜, pHatAY n p a y)
        (fun a y ↦ pHatAY n p a y / ∑ a' : 𝒜, pHatAY n p a' y)
        (A (p.2 i)) (rHat n p.1 (X (p.2 i))) ay) ε) Set.univ (lamHat n p))
    {lamStar : 𝒜 × Fin 2 → ℝ}
    (hlamStar : IsMinOn (geoDualObj P X Y A (origScore P X Y) ε) Set.univ lamStar) :
    TendstoInMeasure (P_r.prod (Measure.infinitePi fun _ : ℕ ↦ P))
      (fun n p ↦ geoDualObj P X Y A (origScore P X Y) ε (lamHat n p)) atTop
      (fun _ ↦ geoDualObj P X Y A (origScore P X Y) ε lamStar) := by
  have hAY_pos : ∀ (a : 𝒜) (y : Fin 2), 0 < P.real {ω | A ω = a ∧ Y ω = y} :=
    fun a y ↦ hδ.trans_le (hAY_ge a y)
  set R₀ : ℝ := Real.log 2 / ε
  set R₁ : ℝ := Real.log 2 / ε + 1
  have hR₀_nn : 0 ≤ R₀ := div_nonneg (Real.log_nonneg one_le_two) hε.le
  have hR₁_nn : 0 ≤ R₁ := by linarith
  have hR : R₀ < R₁ := lt_add_one R₀
  have hStar_mem : lamStar ∈ l1ClosedBall R₀ :=
    isMinOn_geoDualObj_mem_l1ClosedBall P hX hY hA hAY_pos
      (origScore_measurable P X Y) (origScore_mem_Icc P X Y) hε hlamStar
  have hS := tendstoInMeasure_sSup_geoEmpiricalDualObj_sub_geoDualObj P P_r hX hY hA hattr hA_eq
    hrHat_meas hrHat_mem ε hR₁_nn hδ hpHatAY_mem hAY_ge hpHatAY_tendsto hrHat_tv
  have hconv : ∀ n (p : Ω_r × (ℕ → Ω)), ConvexOn ℝ Set.univ
      (empiricalDualObj (fun i : Fin n ↦ rHat n p.1 (X (p.2 i)))
        (fun i ay ↦ geoEmpiricalFeatureKnownA (fun y ↦ ∑ a : 𝒜, pHatAY n p a y)
          (fun a y ↦ pHatAY n p a y / ∑ a' : 𝒜, pHatAY n p a' y)
          (A (p.2 i)) (rHat n p.1 (X (p.2 i))) ay) ε) :=
    fun n p ↦ convexOn_empiricalDualObj _ (fun i ↦ hrHat_mem n p.1 (X (p.2 i))) _ hε.le
  have hbdd : ∀ n (p : Ω_r × (ℕ → Ω)), BddAbove ((fun lam : 𝒜 × Fin 2 → ℝ ↦
      |empiricalDualObj (fun i : Fin n ↦ rHat n p.1 (X (p.2 i)))
          (fun i ay ↦ geoEmpiricalFeatureKnownA (fun y ↦ ∑ a : 𝒜, pHatAY n p a y)
            (fun a y ↦ pHatAY n p a y / ∑ a' : 𝒜, pHatAY n p a' y)
            (A (p.2 i)) (rHat n p.1 (X (p.2 i))) ay) ε lam -
        geoDualObj P X Y A (origScore P X Y) ε lam|) '' l1ClosedBall R₁) := fun n p ↦ by
    have hcont : Continuous (fun lam : 𝒜 × Fin 2 → ℝ ↦
        |empiricalDualObj (fun i : Fin n ↦ rHat n p.1 (X (p.2 i)))
            (fun i ay ↦ geoEmpiricalFeatureKnownA (fun y ↦ ∑ a : 𝒜, pHatAY n p a y)
              (fun a y ↦ pHatAY n p a y / ∑ a' : 𝒜, pHatAY n p a' y)
              (A (p.2 i)) (rHat n p.1 (X (p.2 i))) ay) ε lam -
          geoDualObj P X Y A (origScore P X Y) ε lam|) :=
      ((continuous_empiricalDualObj (fun i : Fin n ↦ rHat n p.1 (X (p.2 i)))
          (fun i ↦ hrHat_mem n p.1 (X (p.2 i))) _ ε).sub
        (continuous_geoDualObj P hX Y A hAY_pos (origScore_measurable P X Y)
          (origScore_mem_Icc P X Y) ε)).abs
    exact ((l1ClosedBall_isCompact R₁).image hcont).bddAbove
  have hboundary : ∀ lam : 𝒜 × Fin 2 → ℝ, ∑ ay : 𝒜 × Fin 2, |lam ay| = R₁ →
      geoDualObj P X Y A (origScore P X Y) ε lamStar + ε ≤
        geoDualObj P X Y A (origScore P X Y) ε lam :=
    fun lam hsphere ↦ geoDualObj_sphere_ge P hX hY hA hAY_pos
      (origScore_measurable P X Y) (origScore_mem_Icc P X Y) hε hlamStar hsphere
  exact tendstoInMeasure_of_unconstrained_isMinOn _ _ _ hε hconv hbdd lamStar hStar_mem hR
    hboundary hlamStar lamHat hlamHat hS

end DualConsistency

section IntendedDomainWitness

/-- Concrete probability measure on `Fin 2 × Fin 2` with weights `(3/8, 1/8, 1/8, 3/8)` on
`((0,0), (0,1), (1,0), (1,1))`, giving marginal probabilities `1/2` and conditional positive-label
scores `1/4` (at `0`) and `3/4` (at `1`). -/
noncomputable def witnessMeasure : Measure (Fin 2 × Fin 2) :=
  (ENNReal.ofReal (3 / 8) • Measure.dirac (0, 0) +
    ENNReal.ofReal (1 / 8) • Measure.dirac (0, 1)) +
  (ENNReal.ofReal (1 / 8) • Measure.dirac (1, 0) +
    ENNReal.ofReal (3 / 8) • Measure.dirac (1, 1))

/-- Definitional expansion of `witnessMeasure`. -/
lemma witnessMeasure_def :
    witnessMeasure =
      (ENNReal.ofReal (3 / 8) • Measure.dirac (0, 0) +
        ENNReal.ofReal (1 / 8) • Measure.dirac (0, 1)) +
      (ENNReal.ofReal (1 / 8) • Measure.dirac (1, 0) +
        ENNReal.ofReal (3 / 8) • Measure.dirac (1, 1)) := by
  unfold witnessMeasure; rfl

/-- `witnessMeasure` is a probability measure on `Fin 2 × Fin 2`. -/
theorem isProbabilityMeasure_witnessMeasure : IsProbabilityMeasure witnessMeasure := by
  refine ⟨?_⟩
  rw [witnessMeasure_def]
  simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

local instance instIsProbabilityMeasureWitnessMeasure :
    IsProbabilityMeasure witnessMeasure :=
  isProbabilityMeasure_witnessMeasure

private lemma witnessMeasure_real_singleton (x y : Fin 2) :
    witnessMeasure.real {(x, y)} = if x = y then 3 / 8 else 1 / 8 := by
  rw [Measure.real, witnessMeasure_def]
  fin_cases x <;> fin_cases y <;>
    simp [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3 / 8)]

private lemma integral_witnessMeasure (f : Fin 2 × Fin 2 → ℝ) :
    ∫ ω, f ω ∂witnessMeasure =
      (3 / 8 : ℝ) * f (0, 0) + (1 / 8 : ℝ) * f (0, 1) +
        (1 / 8 : ℝ) * f (1, 0) + (3 / 8 : ℝ) * f (1, 1) := by
  rw [integral_fintype .of_finite, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two]
  simp only [smul_eq_mul, witnessMeasure_real_singleton]
  norm_num
  ring

private lemma setIntegral_witnessMeasure (E : Set (Fin 2 × Fin 2)) (f : Fin 2 × Fin 2 → ℝ) :
    ∫ ω in E, f ω ∂witnessMeasure =
      ∫ ω, E.indicator f ω ∂witnessMeasure := by
  classical
  exact (integral_indicator MeasurableSet.of_discrete).symm

/-- Exact evaluation of `origScore witnessMeasure Prod.fst Prod.snd`: `1/4` at `0` and `3/4` at
`1`, confirming a non-constant classification score. -/
theorem witnessMeasure_origScore (x : Fin 2) :
    origScore witnessMeasure Prod.fst Prod.snd x = if x = 0 then 1 / 4 else 3 / 4 := by
  have hE : MeasurableSet {ω : Fin 2 × Fin 2 | ω.2 = 1} :=
    (measurable_snd : Measurable (Prod.snd : Fin 2 × Fin 2 → Fin 2)) (measurableSet_singleton 1)
  have h := integral_mul_condProbEventFun_eq_setIntegral witnessMeasure
    (measurable_fst : Measurable (Prod.fst : Fin 2 × Fin 2 → Fin 2)) hE
    (g := fun z : Fin 2 ↦ if z = x then (1 : ℝ) else 0)
    (measurable_of_countable _) ⟨1, fun z ↦ by split_ifs <;> norm_num⟩
  simp only [← origScore_def] at h
  rw [setIntegral_witnessMeasure, integral_witnessMeasure, integral_witnessMeasure] at h
  fin_cases x <;> simp at h ⊢ <;> linarith

/-- The original score violates MSP fairness at `ε = 1 / 10`. -/
theorem witnessMeasure_origScore_not_mspFeasible :
    ¬ MSPFairnessFeasible witnessMeasure Prod.fst Prod.fst (1 / 10)
      (origScore witnessMeasure Prod.fst Prod.snd) := by
  intro hfeas
  rw [mspFairnessFeasible_iff] at hfeas
  have h0 := (hfeas 0).1
  have hA0 : witnessMeasure.real {ω : Fin 2 × Fin 2 | ω.1 = 0} = 1 / 2 := by
    have hs : {ω : Fin 2 × Fin 2 | ω.1 = 0} = {(0, 0)} ∪ {(0, 1)} := by
      ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp
    rw [hs, measureReal_union (by simp) MeasurableSet.of_discrete,
      witnessMeasure_real_singleton, witnessMeasure_real_singleton]
    norm_num
  have hcm0 : condMean witnessMeasure {ω : Fin 2 × Fin 2 | ω.1 = 0}
      (fun ω ↦ origScore witnessMeasure Prod.fst Prod.snd ω.1) = 1 / 4 := by
    rw [condMean_def, setIntegral_witnessMeasure, integral_witnessMeasure, hA0]
    simp [witnessMeasure_origScore]
    norm_num
  have huniv : condMean witnessMeasure Set.univ
      (fun ω ↦ origScore witnessMeasure Prod.fst Prod.snd ω.1) = 1 / 2 := by
    rw [condMean_univ, integral_witnessMeasure]
    simp [witnessMeasure_origScore]
    norm_num
  rw [hcm0, huniv] at h0
  norm_num at h0

/-- The original score violates GEO fairness at `ε = 1 / 10`. -/
theorem witnessMeasure_origScore_not_geoFeasible :
    ¬ GEOFairnessFeasible witnessMeasure Prod.fst Prod.snd Prod.fst (1 / 10)
      (origScore witnessMeasure Prod.fst Prod.snd) := by
  intro hfeas
  rw [geoFairnessFeasible_iff] at hfeas
  have h00 := (hfeas 0 0).1
  have hY0 : witnessMeasure.real {ω : Fin 2 × Fin 2 | ω.2 = 0} = 1 / 2 := by
    have hs : {ω : Fin 2 × Fin 2 | ω.2 = 0} = {(0, 0)} ∪ {(1, 0)} := by
      ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp
    rw [hs, measureReal_union (by simp) MeasurableSet.of_discrete,
      witnessMeasure_real_singleton, witnessMeasure_real_singleton]
    norm_num
  have hAY00 : witnessMeasure.real {ω : Fin 2 × Fin 2 | ω.1 = 0 ∧ ω.2 = 0} = 3 / 8 := by
    have hs : {ω : Fin 2 × Fin 2 | ω.1 = 0 ∧ ω.2 = 0} = {(0, 0)} := by
      ext ⟨a, b⟩; simp
    rw [hs, witnessMeasure_real_singleton]
    norm_num
  have hcm00 : condMean witnessMeasure {ω : Fin 2 × Fin 2 | ω.1 = 0 ∧ ω.2 = 0}
      (fun ω ↦ origScore witnessMeasure Prod.fst Prod.snd ω.1) = 1 / 4 := by
    rw [condMean_def, setIntegral_witnessMeasure, integral_witnessMeasure, hAY00]
    simp [witnessMeasure_origScore]
  have hcmY0 : condMean witnessMeasure {ω : Fin 2 × Fin 2 | ω.2 = 0}
      (fun ω ↦ origScore witnessMeasure Prod.fst Prod.snd ω.1) = 3 / 8 := by
    rw [condMean_def, setIntegral_witnessMeasure, integral_witnessMeasure, hY0]
    simp [witnessMeasure_origScore]
    norm_num
  rw [hcm00, hcmY0] at h00
  norm_num at h00

/-- Constant score `1 / 2` is strictly MSP-feasible on `witnessMeasure`. -/
theorem witnessMeasure_const_half_mspFeasible :
    MSPFairnessFeasible witnessMeasure Prod.fst Prod.fst (1 / 10) (fun _ ↦ 1 / 2) := by
  rw [mspFairnessFeasible_iff]
  intro a
  have hA : witnessMeasure.real {ω : Fin 2 × Fin 2 | ω.1 = a} = 1 / 2 := by
    fin_cases a <;> dsimp
    · have hs : {ω : Fin 2 × Fin 2 | ω.1 = 0} = {(0, 0)} ∪ {(0, 1)} := by
        ext ⟨x, y⟩; fin_cases x <;> fin_cases y <;> simp
      rw [hs, measureReal_union (by simp) MeasurableSet.of_discrete,
        witnessMeasure_real_singleton, witnessMeasure_real_singleton]
      norm_num
    · have hs : {ω : Fin 2 × Fin 2 | ω.1 = 1} = {(1, 0)} ∪ {(1, 1)} := by
        ext ⟨x, y⟩; fin_cases x <;> fin_cases y <;> simp
      rw [hs, measureReal_union (by simp) MeasurableSet.of_discrete,
        witnessMeasure_real_singleton, witnessMeasure_real_singleton]
      norm_num
  have hcm : condMean witnessMeasure {ω : Fin 2 × Fin 2 | ω.1 = a} (fun _ ↦ 1 / 2) = 1 / 2 := by
    rw [condMean_def, setIntegral_const, smul_eq_mul,
      mul_div_cancel_left₀ _ (by rw [hA]; norm_num)]
  have huniv : condMean witnessMeasure Set.univ (fun _ ↦ 1 / 2) = 1 / 2 := by
    rw [condMean_univ, integral_const, probReal_univ, one_smul]
  rw [hcm, huniv, sub_self]
  constructor <;> norm_num

/-- Constant score `1 / 2` is strictly GEO-feasible on `witnessMeasure`. -/
theorem witnessMeasure_const_half_geoFeasible :
    GEOFairnessFeasible witnessMeasure Prod.fst Prod.snd Prod.fst (1 / 10) (fun _ ↦ 1 / 2) := by
  rw [geoFairnessFeasible_iff]
  intro a y
  have hAY_pos : witnessMeasure.real {ω : Fin 2 × Fin 2 | ω.1 = a ∧ ω.2 = y} ≠ 0 := by
    have hs : {ω : Fin 2 × Fin 2 | ω.1 = a ∧ ω.2 = y} = {(a, y)} := by
      ext ⟨x, z⟩; simp
    rw [hs, witnessMeasure_real_singleton]
    split_ifs <;> norm_num
  have hY_pos : witnessMeasure.real {ω : Fin 2 × Fin 2 | ω.2 = y} ≠ 0 := by
    have hsub : {ω : Fin 2 × Fin 2 | ω.1 = a ∧ ω.2 = y} ⊆ {ω : Fin 2 × Fin 2 | ω.2 = y} :=
      fun _ h ↦ h.2
    have hlt : 0 < witnessMeasure.real {ω : Fin 2 × Fin 2 | ω.1 = a ∧ ω.2 = y} :=
      lt_of_le_of_ne measureReal_nonneg hAY_pos.symm
    exact (hlt.trans_le (measureReal_mono hsub)).ne'
  have hcm1 : condMean witnessMeasure {ω : Fin 2 × Fin 2 | ω.1 = a ∧ ω.2 = y}
      (fun _ ↦ 1 / 2) = 1 / 2 := by
    rw [condMean_def, setIntegral_const, smul_eq_mul, mul_div_cancel_left₀ _ hAY_pos]
  have hcm2 : condMean witnessMeasure {ω : Fin 2 × Fin 2 | ω.2 = y} (fun _ ↦ 1 / 2) = 1 / 2 := by
    rw [condMean_def, setIntegral_const, smul_eq_mul, mul_div_cancel_left₀ _ hY_pos]
  rw [hcm1, hcm2, sub_self]
  constructor <;> norm_num

private lemma abs_max_min_sub_le {δ x p : ℝ} (hp : p ∈ Icc δ 1) :
    |max δ (min 1 x) - p| ≤ |x - p| := by
  rcases le_total x 1 with hx1 | hx1
  · rw [min_eq_right hx1]
    rcases le_total δ x with hdx | hdx
    · rw [max_eq_right hdx]
    · rw [max_eq_left hdx, abs_of_nonpos (sub_nonpos.mpr hp.1),
        abs_of_nonpos (sub_nonpos.mpr (hdx.trans hp.1))]
      linarith
  · rw [min_eq_left hx1, max_eq_right (hp.1.trans hp.2), abs_of_nonneg (sub_nonneg.mpr hp.2),
      abs_of_nonneg (sub_nonneg.mpr (hp.2.trans hx1))]
    linarith

lemma tendstoInMeasure_clampedEmpiricalEventFreq
    {Ω Ω_r : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω_r]
    (P : Measure Ω) [IsProbabilityMeasure P] (P_r : Measure Ω_r) [IsProbabilityMeasure P_r]
    {E : Set Ω} (hE : MeasurableSet E) {δ : ℝ} (hδ : δ ≤ P.real E) :
    TendstoInMeasure (P_r.prod (Measure.infinitePi fun _ : ℕ ↦ P))
      (fun n p ↦ max δ (min 1 (ProbabilityTheory.empiricalExpectation (fun i : Fin n ↦ p.2 i)
        (E.indicator fun _ ↦ (1 : ℝ))))) atTop (fun _ ↦ P.real E) := by
  let ν : Measure (ℕ → Ω) := Measure.infinitePi fun _ : ℕ ↦ P
  let f : Ω → ℝ := E.indicator fun _ ↦ (1 : ℝ)
  have hf_meas : Measurable f := measurable_const.indicator hE
  have hf_bdd : ∀ ω, |f ω| ≤ 1 := fun ω ↦ by
    by_cases hω : ω ∈ E <;> simp [f, hω]
  have hf_memLp : MemLp f 2 P := MemLp.of_bound hf_meas.aestronglyMeasurable 1
    (ae_of_all P fun ω ↦ by rw [Real.norm_eq_abs]; exact hf_bdd ω)
  have hf_int : Integrable f P := hf_memLp.integrable one_le_two
  have hf_mean : ∫ ω, f ω ∂P = P.real E := by
    simp [f, integral_indicator hE]
  have hp_mem : P.real E ∈ Icc δ 1 :=
    ⟨hδ, (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩
  rw [tendstoInMeasure_iff_norm]
  intro η hη
  have hRHS_lim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) * η ^ 2))) atTop (𝓝 0) := by
    have hreal : Tendsto (fun n : ℕ ↦ (1 / η ^ 2) * (n : ℝ)⁻¹) atTop (𝓝 ((1 / η ^ 2) * 0)) :=
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    simp only [mul_zero] at hreal
    have hreal' : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) * η ^ 2)) atTop (𝓝 0) :=
      hreal.congr fun n ↦ by ring
    simpa [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal'
  have hev_le : ∀ᶠ n in atTop,
      (P_r.prod ν) {p : Ω_r × (ℕ → Ω) | η ≤ ‖max δ (min 1 (ProbabilityTheory.empiricalExpectation
        (fun i : Fin n ↦ p.2 i) f)) - P.real E‖} ≤ ENNReal.ofReal (1 / ((n : ℝ) * η ^ 2)) := by
    refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    have hcoord_meas : ∀ i : Fin n, Measurable (fun ω : ℕ → Ω ↦ ω (i : ℕ)) :=
      fun i ↦ measurable_pi_apply (i : ℕ)
    have hcoord_map : ∀ i : Fin n, ν.map (fun ω : ℕ → Ω ↦ ω (i : ℕ)) = P :=
      fun i ↦ Measure.infinitePi_map_eval (fun _ ↦ P) (i : ℕ)
    have hcoord_indep : Pairwise fun i j : Fin n ↦
        (fun ω : ℕ → Ω ↦ ω (i : ℕ)) ⟂ᵢ[ν] (fun ω : ℕ → Ω ↦ ω (j : ℕ)) := fun i j hij ↦
      (ProbabilityTheory.iIndepFun_infinitePi fun _ ↦ measurable_id).indepFun
        (Fin.val_injective.ne hij)
    have hemp_memLp := ProbabilityTheory.memLp_empiricalExpectation hcoord_meas hcoord_map hf_memLp
    have hemp_int := ProbabilityTheory.integral_empiricalExpectation hcoord_meas hcoord_map hf_int
    have hemp_var := ProbabilityTheory.variance_empiricalExpectation hcoord_meas hcoord_map
      hcoord_indep hf_memLp
    have hf_var : Var[f; P] ≤ 1 := by
      have h := ProbabilityTheory.variance_le_sq_of_bounded (μ := P) (a := (-1 : ℝ)) (b := 1)
        (ae_of_all P fun ω ↦ abs_le.mp (hf_bdd ω)) hf_meas.aemeasurable
      simpa [sub_neg_eq_add] using h
    have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hemp_memLp hη
    have hnu_le : ν {ω : ℕ → Ω |
        η ≤ |ProbabilityTheory.empiricalExpectation (fun i : Fin n ↦ ω i) f - P.real E|} ≤
        ENNReal.ofReal (1 / ((n : ℝ) * η ^ 2)) := by
      have heq_set : {ω : ℕ → Ω |
          η ≤ |ProbabilityTheory.empiricalExpectation (fun i : Fin n ↦ ω i) f - P.real E|} =
          {ω : ℕ → Ω | η ≤ |ProbabilityTheory.empiricalExpectation (fun i : Fin n ↦ ω (i : ℕ)) f -
            ν[fun ω' ↦
              ProbabilityTheory.empiricalExpectation (fun i : Fin n ↦ ω' (i : ℕ)) f]|} := by
        ext ω; simp [hemp_int, hf_mean]
      rw [heq_set]
      refine hcheb.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [hemp_var, Fintype.card_fin, div_div]
      exact div_le_div_of_nonneg_right hf_var (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
    have hsub : {p : Ω_r × (ℕ → Ω) | η ≤ ‖max δ (min 1 (ProbabilityTheory.empiricalExpectation
        (fun i : Fin n ↦ p.2 i) f)) - P.real E‖} ⊆ Set.univ ×ˢ {ω : ℕ → Ω |
        η ≤ |ProbabilityTheory.empiricalExpectation (fun i : Fin n ↦ ω i) f - P.real E|} := by
      intro p hp
      simp only [Real.norm_eq_abs, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, true_and]
        at hp ⊢
      exact hp.trans (abs_max_min_sub_le hp_mem)
    calc (P_r.prod ν) {p | η ≤ ‖max δ (min 1 (ProbabilityTheory.empiricalExpectation
            (fun i : Fin n ↦ p.2 i) f)) - P.real E‖}
        ≤ (P_r.prod ν) (Set.univ ×ˢ {ω : ℕ → Ω |
            η ≤ |ProbabilityTheory.empiricalExpectation (fun i : Fin n ↦ ω i) f - P.real E|}) :=
          measure_mono hsub
      _ = P_r Set.univ * ν {ω : ℕ → Ω |
            η ≤ |ProbabilityTheory.empiricalExpectation (fun i : Fin n ↦ ω i) f - P.real E|} :=
          Measure.prod_prod _ _
      _ ≤ ENNReal.ofReal (1 / ((n : ℝ) * η ^ 2)) := by simpa using hnu_le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hRHS_lim
    (Eventually.of_forall fun _ ↦ zero_le) hev_le

lemma isProbabilityMeasure_volume_restrict_Icc01 :
    IsProbabilityMeasure ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
  norm_num

/-- Joint intended-domain non-vacuity witness for both MSP and GEO consistency theorems on
`witnessMeasure` (`Fin 2 × Fin 2`), with `ε = 1 / 10`, `δ = 1 / 8`, clamped empirical frequency
estimators `pHatA` / `pHatAY`, and noisy score estimators `rHat` over `[0, 1]` Lebesgue noise. -/
theorem witnessMeasure_joint_msp_and_geo_consistency :
    let P_r : Measure ℝ := (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)
    let r : Fin 2 → ℝ := origScore witnessMeasure Prod.fst Prod.snd
    let rHat : ℕ → ℝ → Fin 2 → ℝ := fun n ω_r x ↦
      if ω_r < 1 / (n + 2 : ℝ) then 1 / 2 else r x
    let pHatA : ℕ → ℝ × (ℕ → Fin 2 × Fin 2) → Fin 2 → ℝ := fun n p a ↦
      max (1 / 8) (min 1 (ProbabilityTheory.empiricalExpectation (fun i : Fin n ↦ p.2 i)
        ({ω : Fin 2 × Fin 2 | ω.1 = a}.indicator fun _ ↦ (1 : ℝ))))
    let pHatAY : ℕ → ℝ × (ℕ → Fin 2 × Fin 2) → Fin 2 → Fin 2 → ℝ := fun n p a y ↦
      max (1 / 8) (min 1 (ProbabilityTheory.empiricalExpectation (fun i : Fin n ↦ p.2 i)
        ({ω : Fin 2 × Fin 2 | ω.1 = a ∧ ω.2 = y}.indicator fun _ ↦ (1 : ℝ))))
    IsProbabilityMeasure P_r ∧
      (r 0 ≠ r 1) ∧
      (¬ MSPFairnessFeasible witnessMeasure Prod.fst Prod.fst (1 / 10) r) ∧
      (¬ GEOFairnessFeasible witnessMeasure Prod.fst Prod.snd Prod.fst (1 / 10) r) ∧
      MSPFairnessFeasible witnessMeasure Prod.fst Prod.fst (1 / 10) (fun _ ↦ 1 / 2) ∧
      GEOFairnessFeasible witnessMeasure Prod.fst Prod.snd Prod.fst (1 / 10) (fun _ ↦ 1 / 2) ∧
      (∃ (lamStarMSP : Fin 2 → ℝ) (lamHatMSP : ℕ → ℝ × (ℕ → Fin 2 × Fin 2) → Fin 2 → ℝ),
        IsMinOn (mspDualObj witnessMeasure Prod.fst Prod.fst r (1 / 10)) Set.univ lamStarMSP ∧
        (∀ n p, IsMinOn (empiricalDualObj (fun i : Fin n ↦ rHat n p.1 (p.2 i).1)
          (fun i a ↦ mspEmpiricalFeatureKnownA (pHatA n p) (p.2 i).1 a) (1 / 10))
          Set.univ (lamHatMSP n p)) ∧
        TendstoInMeasure (P_r.prod (Measure.infinitePi fun _ : ℕ ↦ witnessMeasure))
          (fun n p ↦ mspDualObj witnessMeasure Prod.fst Prod.fst r (1 / 10) (lamHatMSP n p))
          atTop (fun _ ↦ mspDualObj witnessMeasure Prod.fst Prod.fst r (1 / 10) lamStarMSP)) ∧
      (∃ (lamStarGEO : Fin 2 × Fin 2 → ℝ)
          (lamHatGEO : ℕ → ℝ × (ℕ → Fin 2 × Fin 2) → Fin 2 × Fin 2 → ℝ),
        IsMinOn (geoDualObj witnessMeasure Prod.fst Prod.snd Prod.fst r (1 / 10))
          Set.univ lamStarGEO ∧
        (∀ n p, IsMinOn (empiricalDualObj (fun i : Fin n ↦ rHat n p.1 (p.2 i).1)
          (fun i ay ↦ geoEmpiricalFeatureKnownA (fun y ↦ ∑ a : Fin 2, pHatAY n p a y)
            (fun a y ↦ pHatAY n p a y / ∑ a' : Fin 2, pHatAY n p a' y)
            (p.2 i).1 (rHat n p.1 (p.2 i).1) ay) (1 / 10)) Set.univ (lamHatGEO n p)) ∧
        TendstoInMeasure (P_r.prod (Measure.infinitePi fun _ : ℕ ↦ witnessMeasure))
          (fun n p ↦ geoDualObj witnessMeasure Prod.fst Prod.snd Prod.fst r (1 / 10)
            (lamHatGEO n p))
          atTop (fun _ ↦ geoDualObj witnessMeasure Prod.fst Prod.snd Prod.fst r (1 / 10)
            lamStarGEO)) := by
  let P_r : Measure ℝ := (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)
  have hPr_prob : IsProbabilityMeasure P_r := isProbabilityMeasure_volume_restrict_Icc01
  let attr : Fin 2 → Fin 2 := id
  let r : Fin 2 → ℝ := origScore witnessMeasure Prod.fst Prod.snd
  let rHat : ℕ → ℝ → Fin 2 → ℝ := fun n ω_r x ↦
    if ω_r < 1 / (n + 2 : ℝ) then 1 / 2 else r x
  let pHatA : ℕ → ℝ × (ℕ → Fin 2 × Fin 2) → Fin 2 → ℝ := fun n p a ↦
    max (1 / 8) (min 1 (ProbabilityTheory.empiricalExpectation (fun i : Fin n ↦ p.2 i)
      ({ω : Fin 2 × Fin 2 | ω.1 = a}.indicator fun _ ↦ (1 : ℝ))))
  let pHatAY : ℕ → ℝ × (ℕ → Fin 2 × Fin 2) → Fin 2 → Fin 2 → ℝ := fun n p a y ↦
    max (1 / 8) (min 1 (ProbabilityTheory.empiricalExpectation (fun i : Fin n ↦ p.2 i)
      ({ω : Fin 2 × Fin 2 | ω.1 = a ∧ ω.2 = y}.indicator fun _ ↦ (1 : ℝ))))
  have hr_ne : r 0 ≠ r 1 := by
    simp only [r, witnessMeasure_origScore]
    norm_num
  have hr_meas : Measurable r := origScore_measurable witnessMeasure Prod.fst Prod.snd
  have hr_mem : ∀ x, r x ∈ Icc 0 1 := origScore_mem_Icc witnessMeasure Prod.fst Prod.snd
  have hrHat_meas : ∀ n, Measurable (Function.uncurry (rHat n)) := fun n ↦
    Measurable.ite (measurableSet_lt measurable_fst measurable_const) measurable_const
      (hr_meas.comp measurable_snd)
  have hrHat_mem : ∀ n ω_r x, rHat n ω_r x ∈ Icc 0 1 := fun n ω_r x ↦ by
    dsimp [rHat]
    split_ifs
    · constructor <;> norm_num
    · exact hr_mem x
  have hA_ge : ∀ a : Fin 2, (1 / 8 : ℝ) ≤ witnessMeasure.real {ω : Fin 2 × Fin 2 | ω.1 = a} := by
    intro a
    fin_cases a <;> dsimp
    · have hs : {ω : Fin 2 × Fin 2 | ω.1 = 0} = {(0, 0)} ∪ {(0, 1)} := by
        ext ⟨x, y⟩; fin_cases x <;> fin_cases y <;> simp
      rw [hs, measureReal_union (by simp) MeasurableSet.of_discrete,
        witnessMeasure_real_singleton, witnessMeasure_real_singleton]
      norm_num
    · have hs : {ω : Fin 2 × Fin 2 | ω.1 = 1} = {(1, 0)} ∪ {(1, 1)} := by
        ext ⟨x, y⟩; fin_cases x <;> fin_cases y <;> simp
      rw [hs, measureReal_union (by simp) MeasurableSet.of_discrete,
        witnessMeasure_real_singleton, witnessMeasure_real_singleton]
      norm_num
  have hAY_ge : ∀ a y : Fin 2,
      (1 / 8 : ℝ) ≤ witnessMeasure.real {ω : Fin 2 × Fin 2 | ω.1 = a ∧ ω.2 = y} := by
    intro a y
    have hs : {ω : Fin 2 × Fin 2 | ω.1 = a ∧ ω.2 = y} = {(a, y)} := by ext ⟨x, z⟩; simp
    rw [hs, witnessMeasure_real_singleton]
    split_ifs <;> norm_num
  have hpHatA_mem : ∀ n p a, pHatA n p a ∈ Icc (1 / 8 : ℝ) 1 := fun n p a ↦
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hpHatAY_mem : ∀ n p a y, pHatAY n p a y ∈ Icc (1 / 8 : ℝ) 1 := fun n p a y ↦
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hpHatA_tendsto : ∀ a : Fin 2,
      TendstoInMeasure (P_r.prod (Measure.infinitePi fun _ : ℕ ↦ witnessMeasure))
        (fun n p ↦ pHatA n p a) atTop
        (fun _ ↦ witnessMeasure.real {ω : Fin 2 × Fin 2 | ω.1 = a}) := fun a ↦
    tendstoInMeasure_clampedEmpiricalEventFreq witnessMeasure P_r MeasurableSet.of_discrete
      (hA_ge a)
  have hpHatAY_tendsto : ∀ a y : Fin 2,
      TendstoInMeasure (P_r.prod (Measure.infinitePi fun _ : ℕ ↦ witnessMeasure))
        (fun n p ↦ pHatAY n p a y) atTop
        (fun _ ↦ witnessMeasure.real {ω : Fin 2 × Fin 2 | ω.1 = a ∧ ω.2 = y}) := fun a y ↦
    tendstoInMeasure_clampedEmpiricalEventFreq witnessMeasure P_r MeasurableSet.of_discrete
      (hAY_ge a y)
  have hrHat_tv : TendstoInMeasure P_r (fun n ω_r ↦
      MeasureTheory.tvDist (witnessMeasure.map (fun ω ↦ (ω.1, rHat n ω_r ω.1)))
        (witnessMeasure.map (fun ω ↦ (ω.1, r ω.1)))) atTop (fun _ ↦ 0) := by
    rw [tendstoInMeasure_iff_norm]
    intro η hη
    have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / (n + 2 : ℝ))) atTop (𝓝 0) := by
      have hreal : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [Function.comp_def, ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
      fun n ↦ ?_
    have hsub : {ω_r : ℝ | η ≤ ‖MeasureTheory.tvDist
          (witnessMeasure.map (fun ω ↦ (ω.1, rHat n ω_r ω.1)))
          (witnessMeasure.map (fun ω ↦ (ω.1, r ω.1))) - 0‖} ⊆
        Iio (1 / (n + 2 : ℝ)) := by
      intro ω_r hω
      simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs, Set.mem_Iio] at hω ⊢
      by_contra! hge
      have hfn : rHat n ω_r = r :=
        funext fun x ↦ by simp only [rHat, not_lt.mpr hge, ↓reduceIte]
      rw [hfn, MeasureTheory.tvDist_self, abs_zero] at hω
      linarith
    have hsub2 : Iio (1 / (n + 2 : ℝ)) ∩ Icc (0 : ℝ) 1 ⊆ Ico (0 : ℝ) (1 / (n + 2 : ℝ)) :=
      fun x hx ↦ ⟨hx.2.1, hx.1⟩
    calc P_r {ω_r | η ≤ ‖MeasureTheory.tvDist
            (witnessMeasure.map (fun ω ↦ (ω.1, rHat n ω_r ω.1)))
            (witnessMeasure.map (fun ω ↦ (ω.1, r ω.1))) - 0‖}
        ≤ P_r (Iio (1 / (n + 2 : ℝ))) := measure_mono hsub
      _ = volume (Iio (1 / (n + 2 : ℝ)) ∩ Icc (0 : ℝ) 1) :=
          Measure.restrict_apply measurableSet_Iio
      _ ≤ volume (Ico (0 : ℝ) (1 / (n + 2 : ℝ))) := measure_mono hsub2
      _ = ENNReal.ofReal (1 / (n + 2 : ℝ)) := by rw [Real.volume_Ico, sub_zero]
  obtain ⟨lamStarMSP, _, hlamStarMSP⟩ := exists_isMinOn_mspDualObj witnessMeasure
    measurable_fst measurable_fst (fun a ↦ lt_of_lt_of_le (by norm_num) (hA_ge a))
    hr_meas hr_mem (by norm_num : (0 : ℝ) < 1 / 10)
  let lamHatMSP : ℕ → ℝ × (ℕ → Fin 2 × Fin 2) → Fin 2 → ℝ := fun n p ↦
    (exists_isMinOn_empiricalDualObj (fun i : Fin n ↦ rHat n p.1 (p.2 i).1)
      (fun i ↦ hrHat_mem n p.1 (p.2 i).1)
      (fun i a ↦ mspEmpiricalFeatureKnownA (pHatA n p) (p.2 i).1 a)
      (by norm_num : (0 : ℝ) < 1 / 10)).choose
  have hlamHatMSP : ∀ n p, IsMinOn (empiricalDualObj (fun i : Fin n ↦ rHat n p.1 (p.2 i).1)
      (fun i a ↦ mspEmpiricalFeatureKnownA (pHatA n p) (p.2 i).1 a) (1 / 10))
      Set.univ (lamHatMSP n p) := fun n p ↦
    (exists_isMinOn_empiricalDualObj (fun i : Fin n ↦ rHat n p.1 (p.2 i).1)
      (fun i ↦ hrHat_mem n p.1 (p.2 i).1)
      (fun i a ↦ mspEmpiricalFeatureKnownA (pHatA n p) (p.2 i).1 a)
      (by norm_num : (0 : ℝ) < 1 / 10)).choose_spec
  obtain ⟨lamStarGEO, _, hlamStarGEO⟩ := exists_isMinOn_geoDualObj witnessMeasure
    measurable_fst measurable_snd measurable_fst
    (fun a y ↦ lt_of_lt_of_le (by norm_num) (hAY_ge a y))
    hr_meas hr_mem (by norm_num : (0 : ℝ) < 1 / 10)
  let lamHatGEO : ℕ → ℝ × (ℕ → Fin 2 × Fin 2) → Fin 2 × Fin 2 → ℝ := fun n p ↦
    (exists_isMinOn_empiricalDualObj (fun i : Fin n ↦ rHat n p.1 (p.2 i).1)
      (fun i ↦ hrHat_mem n p.1 (p.2 i).1)
      (fun i ay ↦ geoEmpiricalFeatureKnownA (fun y ↦ ∑ a : Fin 2, pHatAY n p a y)
        (fun a y ↦ pHatAY n p a y / ∑ a' : Fin 2, pHatAY n p a' y)
        (p.2 i).1 (rHat n p.1 (p.2 i).1) ay)
      (by norm_num : (0 : ℝ) < 1 / 10)).choose
  have hlamHatGEO : ∀ n p, IsMinOn (empiricalDualObj (fun i : Fin n ↦ rHat n p.1 (p.2 i).1)
      (fun i ay ↦ geoEmpiricalFeatureKnownA (fun y ↦ ∑ a : Fin 2, pHatAY n p a y)
        (fun a y ↦ pHatAY n p a y / ∑ a' : Fin 2, pHatAY n p a' y)
        (p.2 i).1 (rHat n p.1 (p.2 i).1) ay) (1 / 10)) Set.univ (lamHatGEO n p) := fun n p ↦
    (exists_isMinOn_empiricalDualObj (fun i : Fin n ↦ rHat n p.1 (p.2 i).1)
      (fun i ↦ hrHat_mem n p.1 (p.2 i).1)
      (fun i ay ↦ geoEmpiricalFeatureKnownA (fun y ↦ ∑ a : Fin 2, pHatAY n p a y)
        (fun a y ↦ pHatAY n p a y / ∑ a' : Fin 2, pHatAY n p a' y)
        (p.2 i).1 (rHat n p.1 (p.2 i).1) ay)
      (by norm_num : (0 : ℝ) < 1 / 10)).choose_spec
  refine ⟨hPr_prob, hr_ne, witnessMeasure_origScore_not_mspFeasible,
    witnessMeasure_origScore_not_geoFeasible, witnessMeasure_const_half_mspFeasible,
    witnessMeasure_const_half_geoFeasible, ?_, ?_⟩
  · refine ⟨lamStarMSP, lamHatMSP, hlamStarMSP, hlamHatMSP, ?_⟩
    exact thm_mspDual_consistency witnessMeasure P_r measurable_fst measurable_fst
      (attr := attr) measurable_id EventuallyEq.rfl hr_meas hr_mem hrHat_meas hrHat_mem
      (by norm_num) (by norm_num) hpHatA_mem hA_ge hpHatA_tendsto hrHat_tv hlamHatMSP hlamStarMSP
  · refine ⟨lamStarGEO, lamHatGEO, hlamStarGEO, hlamHatGEO, ?_⟩
    exact thm_geoDual_consistency witnessMeasure P_r measurable_fst measurable_snd measurable_fst
      (attr := attr) measurable_id EventuallyEq.rfl hrHat_meas hrHat_mem
      (by norm_num) (by norm_num) hpHatAY_mem hAY_ge hpHatAY_tendsto hrHat_tv
      hlamHatGEO hlamStarGEO

end IntendedDomainWitness

end Papers.arxiv_1906_00066

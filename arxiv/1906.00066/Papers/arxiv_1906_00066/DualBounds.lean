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

public import Papers.arxiv_1906_00066.MSPDual
public import Papers.arxiv_1906_00066.GEODual
public import Papers.arxiv_1906_00066.ADMM

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Dual Sublevel-Set Bounds, Coercivity, Minimizer Existence, and Feature Bounds

This module formalizes the boundedness, coercivity, and existence results for the asymptotic
consistency analysis of FairScoreTransformer (`arXiv:1906.00066v3`): the sublevel set $\Lambda_0$,
compact $\ell_1$ balls, the expectation lower bound `(eqn:E[g]LB)`, Lemma 9 (`lem:Lambda0`), global
dual minimizer existence for both population MSP/GEO duals and the finite-sample empirical dual,
Lemma 21 (`lem:fUB`) together with unnormalized $1/\delta$ bounds for truncated estimates, and
Lemma 20 (`lem:gUB`).

## Main declarations

- `Papers.arxiv_1906_00066.Lambda0`, `Papers.arxiv_1906_00066.l1ClosedBall`,
  `Papers.arxiv_1906_00066.l1ClosedBall_isCompact`: sublevel set and compact $\ell_1$ balls.
- `Papers.arxiv_1906_00066.neg_binEntropy_integral_le_integral_dualSurrogate_msp`,
  `Papers.arxiv_1906_00066.neg_binEntropy_integral_le_integral_dualSurrogate_geo`,
  `Papers.arxiv_1906_00066.msp_l1_norm_le_of_mem_Lambda0`,
  `Papers.arxiv_1906_00066.geo_l1_norm_le_of_mem_Lambda0`: `(eqn:E[g]LB)` and Lemma 9
  (`lem:Lambda0`).
- `Papers.arxiv_1906_00066.exists_isMinOn_mspDualObj`,
  `Papers.arxiv_1906_00066.exists_isMinOn_geoDualObj`,
  `Papers.arxiv_1906_00066.empiricalDualObj_ge_linear`,
  `Papers.arxiv_1906_00066.exists_isMinOn_empiricalDualObj`: coercivity and minimizer existence.
- `Papers.arxiv_1906_00066.abs_mspEmpiricalFeatureKnownA_le`,
  `Papers.arxiv_1906_00066.abs_mspEmpiricalFeatureKnownA_le_inv`,
  `Papers.arxiv_1906_00066.abs_geoEmpiricalFeatureKnownA_le`,
  `Papers.arxiv_1906_00066.abs_geoEmpiricalFeatureKnownA_le_inv`: Lemma 21 (`lem:fUB`) and
  $1/\delta$ feature bounds.
- `Papers.arxiv_1906_00066.abs_dualSurrogate_sum_le`,
  `Papers.arxiv_1906_00066.abs_dualSurrogate_mspKnownA_le`,
  `Papers.arxiv_1906_00066.abs_dualSurrogate_geoKnownA_le`,
  `Papers.arxiv_1906_00066.abs_dualSurrogate_mspKnownA_ball_le`,
  `Papers.arxiv_1906_00066.abs_dualSurrogate_geoKnownA_ball_le`: Lemma 20 (`lem:gUB`).

## Source correspondence

Corresponds to `arXiv:1906.00066v3` (`20-1143.tex` Section 4.1–4.2 Eq. `(eqn:Lambda0)` and Lemma
`lem:Lambda0`, and Appendix Section `sec:consistency:Lambda0` Eq. `(eqn:E[g]LB)` and
Lemmas `lem:gUB`, `lem:fUB`).

## Formalization notes

None in this module; see `Papers/arxiv-1906.00066/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1906_00066

open Filter MeasureTheory Real Set
open scoped Topology

section SublevelAndBalls

/-- Sublevel set $\Lambda_0 = \{\lambda : J(\lambda) \le J(0)\}$ (`20-1143.tex` `(eqn:Lambda0)`). -/
def Lambda0 {ι : Type*} (J : (ι → ℝ) → ℝ) : Set (ι → ℝ) :=
  {lam | J lam ≤ J 0}

/-- Definitional expansion of `Lambda0`. -/
lemma Lambda0_def {ι : Type*} (J : (ι → ℝ) → ℝ) : Lambda0 J = {lam | J lam ≤ J 0} := by
  unfold Lambda0; rfl

/-- Membership characterization for `Lambda0`. -/
@[simp] theorem mem_Lambda0_iff {ι : Type*} (J : (ι → ℝ) → ℝ) (lam : ι → ℝ) :
    lam ∈ Lambda0 J ↔ J lam ≤ J 0 := by
  unfold Lambda0; rfl

/-- Closed $\ell_1$ ball $\{\lambda \in \mathbb{R}^\iota : \sum_i |\lambda_i| \le R\}$. -/
def l1ClosedBall {ι : Type*} [Fintype ι] (R : ℝ) : Set (ι → ℝ) :=
  {lam | ∑ i : ι, |lam i| ≤ R}

/-- Definitional expansion of `l1ClosedBall`. -/
lemma l1ClosedBall_def {ι : Type*} [Fintype ι] (R : ℝ) :
    l1ClosedBall (ι := ι) R = {lam | ∑ i : ι, |lam i| ≤ R} := by
  unfold l1ClosedBall; rfl

/-- Membership characterization for `l1ClosedBall`. -/
@[simp] theorem mem_l1ClosedBall_iff {ι : Type*} [Fintype ι] (R : ℝ) (lam : ι → ℝ) :
    lam ∈ l1ClosedBall R ↔ ∑ i : ι, |lam i| ≤ R := by
  unfold l1ClosedBall; rfl

/-- The $\ell_1$ closed ball of any radius `R` is compact in the product topology on `ι → ℝ`. -/
theorem l1ClosedBall_isCompact {ι : Type*} [Fintype ι] (R : ℝ) :
    IsCompact (l1ClosedBall (ι := ι) R) := by
  refine (isCompact_univ_pi fun _ : ι ↦ isCompact_Icc (a := -R) (b := R)).of_isClosed_subset
    (isClosed_Iic.preimage (continuous_finsetSum _ fun i _ ↦
      continuous_abs.comp (continuous_apply i))) fun lam hlam i _ ↦ abs_le.mp ?_
  exact (Finset.single_le_sum (fun j _ ↦ abs_nonneg (lam j)) (Finset.mem_univ i)).trans
    ((mem_l1ClosedBall_iff R lam).mp hlam)

/-- For `0 ≤ R`, `0` belongs to `l1ClosedBall R`. -/
theorem zero_mem_l1ClosedBall {ι : Type*} [Fintype ι] {R : ℝ} (hR : 0 ≤ R) :
    (0 : ι → ℝ) ∈ l1ClosedBall R := by
  simpa [mem_l1ClosedBall_iff] using hR

end SublevelAndBalls

section DualLowerBounds

private lemma integrable_dualSurrogate_of_bdd {Ω 𝒳 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → 𝒳} (hX : Measurable X)
    {r : 𝒳 → ℝ} (hr_meas : Measurable r) (hr_mem : ∀ x, r x ∈ Icc 0 1) {μ : 𝒳 → ℝ}
    (hμ_meas : Measurable μ) (hμ_bdd : ∃ C, ∀ x, |μ x| ≤ C) :
    Integrable (fun ω ↦ dualSurrogate (μ (X ω)) (r (X ω))) P := by
  obtain ⟨C, hC⟩ := hμ_bdd
  have hsub_meas : Measurable (fun ω ↦ dualSurrogate (μ (X ω)) (r (X ω))) :=
    (continuousOn_iff_continuous_domRestrict.mp continuousOn_dualSurrogate).measurable.comp
      (((hμ_meas.comp hX).prodMk (hr_meas.comp hX)).subtype_mk
        (h := fun ω ↦ ⟨trivial, hr_mem (X ω)⟩))
  refine Integrable.of_bound hsub_meas.aestronglyMeasurable (Real.log 2 + C)
    (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  exact (abs_dualSurrogate_le _ (hr_mem _)).trans (add_le_add le_rfl (hC (X ω)))

private lemma neg_binEntropy_integral_le_integral_dualSurrogate_of_integral_zero
    {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] (P : Measure Ω)
    [IsProbabilityMeasure P] {X : Ω → 𝒳} (hX : Measurable X) {r : 𝒳 → ℝ}
    (hr_meas : Measurable r) (hr_mem : ∀ x, r x ∈ Icc 0 1) {μ : 𝒳 → ℝ}
    (hμ_meas : Measurable μ) (hμ_bdd : ∃ C, ∀ x, |μ x| ≤ C)
    (hμ_int : ∫ ω, μ (X ω) ∂P = 0) :
    -Real.binEntropy (∫ ω, r (X ω) ∂P) ≤ ∫ ω, dualSurrogate (μ (X ω)) (r (X ω)) ∂P := by
  obtain ⟨C, hC⟩ := hμ_bdd
  have hr_int : Integrable (fun ω ↦ r (X ω)) P :=
    Integrable.of_bound (hr_meas.comp hX).aestronglyMeasurable 1 (ae_of_all P fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hr_mem (X ω)).1]; exact (hr_mem (X ω)).2)
  have hμ_intble : Integrable (fun ω ↦ μ (X ω)) P :=
    Integrable.of_bound (hμ_meas.comp hX).aestronglyMeasurable C
      (ae_of_all P fun ω ↦ by rw [Real.norm_eq_abs]; exact hC (X ω))
  have hds_intble := integrable_dualSurrogate_of_bdd P hX hr_meas hr_mem hμ_meas ⟨C, hC⟩
  set mY : ℝ := ∫ ω, r (X ω) ∂P
  have hmY_nn : 0 ≤ mY := integral_nonneg fun ω ↦ (hr_mem (X ω)).1
  have hmY_le : mY ≤ 1 :=
    (integral_mono hr_int (integrable_const (1 : ℝ)) fun ω ↦ (hr_mem (X ω)).2).trans_eq (by simp)
  rcases eq_or_lt_of_le hmY_nn with hmY0 | hmY0
  · have hae0 : (fun ω ↦ r (X ω)) =ᵐ[P] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun ω ↦ (hr_mem (X ω)).1) hr_int).mp hmY0.symm
    have hpt_ae : (fun _ : Ω ↦ (0 : ℝ)) ≤ᵐ[P] fun ω ↦ dualSurrogate (μ (X ω)) (r (X ω)) := by
      filter_upwards [hae0] with ω hω
      have hle := neg_binaryCrossEntropyEReal_sub_le_dualSurrogate (μ := μ (X ω))
        (hr_mem (X ω)) (show (0 : ℝ) ∈ Icc 0 1 by norm_num)
      rw [show r (X ω) = 0 from hω] at hle ⊢; simpa using hle
    rw [← hmY0, Real.binEntropy_zero, neg_zero]
    exact (integral_mono_ae (integrable_zero _ _ _) hds_intble hpt_ae).trans_eq' (by simp)
  · rcases eq_or_lt_of_le hmY_le with hmY1 | hmY1
    · have h1r_int : Integrable (fun ω ↦ 1 - r (X ω)) P := (integrable_const (1 : ℝ)).sub hr_int
      have h1r_zero : ∫ ω, (1 - r (X ω)) ∂P = 0 := by
        rw [integral_sub (integrable_const (1 : ℝ)) hr_int]; simp [mY, hmY1]
      have hae1 : (fun ω ↦ 1 - r (X ω)) =ᵐ[P] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun ω ↦ sub_nonneg.mpr (hr_mem (X ω)).2) h1r_int).mp
          h1r_zero
      have hpt_ae : (fun ω ↦ -μ (X ω)) ≤ᵐ[P] fun ω ↦ dualSurrogate (μ (X ω)) (r (X ω)) := by
        filter_upwards [hae1] with ω hω
        have hle := neg_binaryCrossEntropyEReal_sub_le_dualSurrogate (μ := μ (X ω))
          (hr_mem (X ω)) (show (1 : ℝ) ∈ Icc 0 1 by norm_num)
        rw [show r (X ω) = 1 from (sub_eq_zero.mp hω).symm] at hle ⊢
        simpa [← EReal.coe_neg] using hle
      have hint_neg : ∫ ω, -μ (X ω) ∂P = 0 := by rw [integral_neg, hμ_int, neg_zero]
      rw [hmY1, Real.binEntropy_one, neg_zero, ← hint_neg]
      exact integral_mono_ae hμ_intble.neg hds_intble hpt_ae
    · have heq : (fun ω ↦ -binaryCrossEntropy (r (X ω)) mY) =
          fun ω ↦ r (X ω) * Real.log mY + (1 - r (X ω)) * Real.log (1 - mY) := by
        ext ω; rw [binaryCrossEntropy_def]; ring
      have ht1 : Integrable (fun ω ↦ r (X ω) * Real.log mY) P := hr_int.mul_const _
      have ht2 : Integrable (fun ω ↦ (1 - r (X ω)) * Real.log (1 - mY)) P :=
        ((integrable_const (1 : ℝ)).sub hr_int).mul_const _
      have hce_int : Integrable (fun ω ↦ -binaryCrossEntropy (r (X ω)) mY) P := heq ▸ ht1.add ht2
      have hsub_int := hce_int.sub (hμ_intble.mul_const mY)
      have hint_lhs : ∫ ω, (-binaryCrossEntropy (r (X ω)) mY - μ (X ω) * mY) ∂P =
          -Real.binEntropy mY := by
        rw [integral_sub hce_int (hμ_intble.mul_const mY), integral_mul_const, hμ_int, zero_mul,
          sub_zero, heq, integral_add ht1 ht2, integral_mul_const, integral_mul_const,
          integral_sub (integrable_const (1 : ℝ)) hr_int]
        simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
        rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
        change mY * Real.log mY + (1 - mY) * Real.log (1 - mY) = _; ring
      rw [← hint_lhs]
      exact integral_mono hsub_int hds_intble fun ω ↦
        neg_binaryCrossEntropy_sub_le_dualSurrogate (hr_mem (X ω)) ⟨hmY0, hmY1⟩

/-- Expectation lower bound `(eqn:E[g]LB)` (`20-1143.tex:1747`) for the MSP dual:
$\mathbb{E}[g(\mu(X); r(X))] \ge -H_b(\mathbb{E}[r(X)])$. -/
theorem neg_binEntropy_integral_le_integral_dualSurrogate_msp
    {Ω 𝒳 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] [Fintype 𝒜]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → 𝒳} (hX : Measurable X)
    {A : Ω → 𝒜} [MeasurableSpace 𝒜] (hA : Measurable A) [MeasurableSingletonClass 𝒜]
    (hA_pos : ∀ a, 0 < P.real {ω | A ω = a}) {r : 𝒳 → ℝ} (hr_meas : Measurable r)
    (hr_mem : ∀ x, r x ∈ Icc 0 1) (lam : 𝒜 → ℝ) :
    -Real.binEntropy (∫ ω, r (X ω) ∂P) ≤
      ∫ ω, dualSurrogate (mspMu P X A lam (X ω)) (r (X ω)) ∂P :=
  neg_binEntropy_integral_le_integral_dualSurrogate_of_integral_zero P hX hr_meas hr_mem
    (mspMu_measurable P X A lam)
    ⟨∑ a : 𝒜, |lam a| * (1 / P.real {ω | A ω = a} + 1), abs_mspMu_le P X A hA_pos lam⟩
    (integral_mspMu_eq_zero P hX hA hA_pos lam)

/-- Uniform $-\log 2$ lower bound (`eqn:E[g]LB`) for the MSP dual expectation. -/
theorem neg_log_two_le_integral_dualSurrogate_msp
    {Ω 𝒳 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] [Fintype 𝒜]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → 𝒳} (hX : Measurable X)
    {A : Ω → 𝒜} [MeasurableSpace 𝒜] (hA : Measurable A) [MeasurableSingletonClass 𝒜]
    (hA_pos : ∀ a, 0 < P.real {ω | A ω = a}) {r : 𝒳 → ℝ} (hr_meas : Measurable r)
    (hr_mem : ∀ x, r x ∈ Icc 0 1) (lam : 𝒜 → ℝ) :
    -Real.log 2 ≤ ∫ ω, dualSurrogate (mspMu P X A lam (X ω)) (r (X ω)) ∂P :=
  (neg_le_neg Real.binEntropy_le_log_two).trans
    (neg_binEntropy_integral_le_integral_dualSurrogate_msp P hX hA hA_pos hr_meas hr_mem lam)

/-- Expectation lower bound `(eqn:E[g]LB)` (`20-1143.tex:1747`) for the GEO dual:
$\mathbb{E}[g(\mu(X); r(X))] \ge -H_b(\mathbb{E}[r(X)])$. -/
theorem neg_binEntropy_integral_le_integral_dualSurrogate_geo
    {Ω 𝒳 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] [Fintype 𝒜]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → 𝒳} (hX : Measurable X)
    {Y : Ω → Fin 2} (hY : Measurable Y) {A : Ω → 𝒜} [MeasurableSpace 𝒜] (hA : Measurable A)
    [MeasurableSingletonClass 𝒜] (hAY_pos : ∀ a y, 0 < P.real {ω | A ω = a ∧ Y ω = y})
    {r : 𝒳 → ℝ} (hr_meas : Measurable r) (hr_mem : ∀ x, r x ∈ Icc 0 1)
    (lam : 𝒜 × Fin 2 → ℝ) :
    -Real.binEntropy (∫ ω, r (X ω) ∂P) ≤
      ∫ ω, dualSurrogate (geoMu P X Y A lam (X ω)) (r (X ω)) ∂P :=
  neg_binEntropy_integral_le_integral_dualSurrogate_of_integral_zero P hX hr_meas hr_mem
    (geoMu_measurable P X Y A lam)
    ⟨∑ y : Fin 2, (1 / P.real {ω | Y ω = y}) *
      ∑ a : 𝒜, |lam (a, y)| * (1 / condProbAGivenY P Y A a y + 1),
      abs_geoMu_le P X Y A hAY_pos lam⟩
    (integral_geoMu_eq_zero P hX hY hA hAY_pos lam)

/-- Uniform $-\log 2$ lower bound (`eqn:E[g]LB`) for the GEO dual expectation. -/
theorem neg_log_two_le_integral_dualSurrogate_geo
    {Ω 𝒳 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] [Fintype 𝒜]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → 𝒳} (hX : Measurable X)
    {Y : Ω → Fin 2} (hY : Measurable Y) {A : Ω → 𝒜} [MeasurableSpace 𝒜] (hA : Measurable A)
    [MeasurableSingletonClass 𝒜] (hAY_pos : ∀ a y, 0 < P.real {ω | A ω = a ∧ Y ω = y})
    {r : 𝒳 → ℝ} (hr_meas : Measurable r) (hr_mem : ∀ x, r x ∈ Icc 0 1)
    (lam : 𝒜 × Fin 2 → ℝ) :
    -Real.log 2 ≤ ∫ ω, dualSurrogate (geoMu P X Y A lam (X ω)) (r (X ω)) ∂P :=
  (neg_le_neg Real.binEntropy_le_log_two).trans
    (neg_binEntropy_integral_le_integral_dualSurrogate_geo P hX hY hA hAY_pos hr_meas hr_mem lam)

end DualLowerBounds

section Lambda0BoundsAndMin

/-- Nonpositivity of `mspDualObj` at `lam = 0` when `r x ∈ [0, 1]`. -/
theorem mspDualObj_zero_le_zero {Ω 𝒳 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [Fintype 𝒜] (P : Measure Ω) (X : Ω → 𝒳) (A : Ω → 𝒜) {r : 𝒳 → ℝ}
    (hr_mem : ∀ x, r x ∈ Icc 0 1) (ε : ℝ) :
    mspDualObj P X A r ε 0 ≤ 0 := by
  have hμ0 : ∀ x, mspMu P X A 0 x = 0 := fun x ↦ by simp [mspMu_def]
  rw [mspDualObj_def]
  simp only [hμ0, dualSurrogate_zero_left, Pi.zero_apply, abs_zero, Finset.sum_const_zero,
    mul_zero, add_zero]
  exact integral_nonpos fun ω ↦ neg_nonpos.mpr (Real.binEntropy_nonneg (hr_mem _).1 (hr_mem _).2)

/-- Nonpositivity of `geoDualObj` at `lam = 0` when `r x ∈ [0, 1]`. -/
theorem geoDualObj_zero_le_zero {Ω 𝒳 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [Fintype 𝒜] (P : Measure Ω) (X : Ω → 𝒳) (Y : Ω → Fin 2) (A : Ω → 𝒜)
    {r : 𝒳 → ℝ} (hr_mem : ∀ x, r x ∈ Icc 0 1) (ε : ℝ) :
    geoDualObj P X Y A r ε 0 ≤ 0 := by
  have hμ0 : ∀ x, geoMu P X Y A 0 x = 0 := fun x ↦ by simp [geoMu_def]
  rw [geoDualObj_def]
  simp only [hμ0, dualSurrogate_zero_left, Pi.zero_apply, abs_zero, Finset.sum_const_zero,
    mul_zero, add_zero]
  exact integral_nonpos fun ω ↦ neg_nonpos.mpr (Real.binEntropy_nonneg (hr_mem _).1 (hr_mem _).2)

/-- Lemma 9 (`lem:Lambda0`, `20-1143.tex:739-746`) for MSP: every `lam` in the MSP dual sublevel
set `Lambda0` satisfies `∑ a, |lam a| ≤ Real.log 2 / ε`. -/
theorem msp_l1_norm_le_of_mem_Lambda0 {Ω 𝒳 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [Fintype 𝒜] (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → 𝒳} (hX : Measurable X)
    {A : Ω → 𝒜} [MeasurableSpace 𝒜] (hA : Measurable A) [MeasurableSingletonClass 𝒜]
    (hA_pos : ∀ a, 0 < P.real {ω | A ω = a}) {r : 𝒳 → ℝ} (hr_meas : Measurable r)
    (hr_mem : ∀ x, r x ∈ Icc 0 1) {ε : ℝ} (hε : 0 < ε) {lam : 𝒜 → ℝ}
    (hlam : lam ∈ Lambda0 (mspDualObj P X A r ε)) :
    ∑ a : 𝒜, |lam a| ≤ Real.log 2 / ε := by
  have hle0 : mspDualObj P X A r ε lam ≤ 0 :=
    ((mem_Lambda0_iff _ _).mp hlam).trans (mspDualObj_zero_le_zero P X A hr_mem ε)
  have hlb := neg_log_two_le_integral_dualSurrogate_msp P hX hA hA_pos hr_meas hr_mem lam
  rw [mspDualObj_def] at hle0
  exact (le_div_iff₀' hε).mpr (by linarith)

/-- Lemma 9 (`lem:Lambda0`, `20-1143.tex:739-746`) for GEO: every `lam` in the GEO dual sublevel
set `Lambda0` satisfies `∑ ay, |lam ay| ≤ Real.log 2 / ε`. -/
theorem geo_l1_norm_le_of_mem_Lambda0 {Ω 𝒳 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [Fintype 𝒜] (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → 𝒳} (hX : Measurable X)
    {Y : Ω → Fin 2} (hY : Measurable Y) {A : Ω → 𝒜} [MeasurableSpace 𝒜] (hA : Measurable A)
    [MeasurableSingletonClass 𝒜] (hAY_pos : ∀ a y, 0 < P.real {ω | A ω = a ∧ Y ω = y})
    {r : 𝒳 → ℝ} (hr_meas : Measurable r) (hr_mem : ∀ x, r x ∈ Icc 0 1) {ε : ℝ} (hε : 0 < ε)
    {lam : 𝒜 × Fin 2 → ℝ} (hlam : lam ∈ Lambda0 (geoDualObj P X Y A r ε)) :
    ∑ ay : 𝒜 × Fin 2, |lam ay| ≤ Real.log 2 / ε := by
  have hle0 : geoDualObj P X Y A r ε lam ≤ 0 :=
    ((mem_Lambda0_iff _ _).mp hlam).trans (geoDualObj_zero_le_zero P X Y A hr_mem ε)
  have hlb := neg_log_two_le_integral_dualSurrogate_geo P hX hY hA hAY_pos hr_meas hr_mem lam
  rw [geoDualObj_def] at hle0
  exact (le_div_iff₀' hε).mpr (by linarith)

private lemma exists_isMinOn_of_outside_ball {ι : Type*} [Fintype ι] {J : (ι → ℝ) → ℝ}
    (hJ : Continuous J) {R : ℝ} (hR : 0 ≤ R)
    (hout : ∀ lam, lam ∉ l1ClosedBall R → J 0 ≤ J lam) :
    ∃ lamStar ∈ l1ClosedBall R, IsMinOn J Set.univ lamStar := by
  obtain ⟨lamStar, hmem, hmin⟩ := (l1ClosedBall_isCompact R).exists_isMinOn
    ⟨0, zero_mem_l1ClosedBall hR⟩ hJ.continuousOn
  refine ⟨lamStar, hmem, fun lam _ ↦ ?_⟩
  by_cases hball : lam ∈ l1ClosedBall R
  · exact hmin hball
  · exact (hmin (zero_mem_l1ClosedBall hR)).trans (hout lam hball)

/-- Existence of a global minimizer `lamStar ∈ l1ClosedBall (Real.log 2 / ε)` for `mspDualObj`. -/
theorem exists_isMinOn_mspDualObj {Ω 𝒳 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [Fintype 𝒜] (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → 𝒳} (hX : Measurable X)
    {A : Ω → 𝒜} [MeasurableSpace 𝒜] (hA : Measurable A) [MeasurableSingletonClass 𝒜]
    (hA_pos : ∀ a, 0 < P.real {ω | A ω = a}) {r : 𝒳 → ℝ} (hr_meas : Measurable r)
    (hr_mem : ∀ x, r x ∈ Icc 0 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ lamStar ∈ l1ClosedBall (Real.log 2 / ε), IsMinOn (mspDualObj P X A r ε) Set.univ lamStar :=
  exists_isMinOn_of_outside_ball (continuous_mspDualObj P hX A hA_pos hr_meas hr_mem ε)
    (div_nonneg (Real.log_nonneg one_le_two) hε.le) fun lam hball ↦ by
      by_contra! hlt
      exact hball ((mem_l1ClosedBall_iff _ lam).mpr (msp_l1_norm_le_of_mem_Lambda0 P hX hA hA_pos
        hr_meas hr_mem hε ((mem_Lambda0_iff _ _).mpr hlt.le)))

/-- Existence of a global minimizer `lamStar ∈ l1ClosedBall (Real.log 2 / ε)` for `geoDualObj`. -/
theorem exists_isMinOn_geoDualObj {Ω 𝒳 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [Fintype 𝒜] (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → 𝒳} (hX : Measurable X)
    {Y : Ω → Fin 2} (hY : Measurable Y) {A : Ω → 𝒜} [MeasurableSpace 𝒜] (hA : Measurable A)
    [MeasurableSingletonClass 𝒜] (hAY_pos : ∀ a y, 0 < P.real {ω | A ω = a ∧ Y ω = y})
    {r : 𝒳 → ℝ} (hr_meas : Measurable r) (hr_mem : ∀ x, r x ∈ Icc 0 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ lamStar ∈ l1ClosedBall (Real.log 2 / ε),
      IsMinOn (geoDualObj P X Y A r ε) Set.univ lamStar :=
  exists_isMinOn_of_outside_ball (continuous_geoDualObj P hX Y A hAY_pos hr_meas hr_mem ε)
    (div_nonneg (Real.log_nonneg one_le_two) hε.le) fun lam hball ↦ by
      by_contra! hlt
      exact hball ((mem_l1ClosedBall_iff _ lam).mpr (geo_l1_norm_le_of_mem_Lambda0 P hX hY hA
        hAY_pos hr_meas hr_mem hε ((mem_Lambda0_iff _ _).mpr hlt.le)))

/-- Linear coercivity lower bound on `empiricalDualObj` for `0 < ε` and `0 < n`. -/
theorem empiricalDualObj_ge_linear {n : ℕ} {ι : Type*} [Fintype ι]
    (rVec : Fin n → ℝ) (hr : ∀ i, rVec i ∈ Icc 0 1) (fMat : Fin n → ι → ℝ)
    {M : ℝ} (hM_nn : 0 ≤ M) (hM : ∀ i j, |fMat i j| ≤ M) {ε : ℝ} (hε : 0 < ε)
    (hn : 0 < n) (lam : ι → ℝ) :
    let δ : ℝ := min (1 / 2) (ε / (2 * (M + 1)))
    min (Real.log δ) (Real.log (1 - δ)) + (ε / 2) * ∑ j : ι, |lam j| ≤
      empiricalDualObj rVec fMat ε lam := by
  intro δ
  have hM1_pos : 0 < M + 1 := by linarith
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε (by linarith))
  have hδ_Ioo : δ ∈ Ioo 0 1 := ⟨hδ_pos, (min_le_left _ _).trans_lt (by norm_num)⟩
  have hMδ_le : M * δ ≤ ε / 2 := by
    have h1 : M * δ ≤ (M + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ_pos.le
    have h2 : (M + 1) * δ ≤ (M + 1) * (ε / (2 * (M + 1))) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hM1_pos.le
    rw [show (M + 1) * (ε / (2 * (M + 1))) = ε / 2 by field_simp [hM1_pos.ne']] at h2
    exact h1.trans h2
  set m : ℝ := min (Real.log δ) (Real.log (1 - δ))
  have hpt : ∀ i : Fin n, m - (ε / 2) * ∑ j : ι, |lam j| ≤
      dualSurrogate (∑ j : ι, lam j * fMat i j) (rVec i) := fun i ↦ by
    have hds := neg_binaryCrossEntropy_sub_le_dualSurrogate
      (μ := ∑ j : ι, lam j * fMat i j) (hr i) hδ_Ioo
    have hce_lb : m ≤ -binaryCrossEntropy (rVec i) δ := by
      rw [binaryCrossEntropy_def]
      have h1 := mul_le_mul_of_nonneg_left (min_le_left (Real.log δ) (Real.log (1 - δ))) (hr i).1
      have h2 := mul_le_mul_of_nonneg_left (min_le_right (Real.log δ) (Real.log (1 - δ)))
        (sub_nonneg.mpr (hr i).2)
      linarith
    have hμ_abs : |∑ j : ι, lam j * fMat i j| ≤ M * ∑ j : ι, |lam j| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul, mul_comm M]; exact mul_le_mul_of_nonneg_left (hM i j) (abs_nonneg _)
    have hμδ : (∑ j : ι, lam j * fMat i j) * δ ≤ (ε / 2) * ∑ j : ι, |lam j| :=
      calc (∑ j : ι, lam j * fMat i j) * δ
          ≤ (M * ∑ j : ι, |lam j|) * δ :=
            mul_le_mul_of_nonneg_right ((le_abs_self _).trans hμ_abs) hδ_pos.le
        _ = (M * δ) * ∑ j : ι, |lam j| := by ring
        _ ≤ (ε / 2) * ∑ j : ι, |lam j| :=
            mul_le_mul_of_nonneg_right hMδ_le (Finset.sum_nonneg fun j _ ↦ abs_nonneg _)
    linarith
  have hsum : (n : ℝ) * (m - (ε / 2) * ∑ j : ι, |lam j|) ≤
      ∑ i : Fin n, dualSurrogate (∑ j : ι, lam j * fMat i j) (rVec i) := by
    have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpt i
    rwa [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at h
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have havg := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)
  rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul] at havg
  rw [empiricalDualObj_eq_sum]; linarith

/-- Existence of a global minimizer `lamHat : ι → ℝ` for `empiricalDualObj` whenever `0 < ε` and
`rVec i ∈ [0, 1]`. -/
theorem exists_isMinOn_empiricalDualObj {n : ℕ} {ι : Type*} [Fintype ι]
    (rVec : Fin n → ℝ) (hr : ∀ i, rVec i ∈ Icc 0 1) (fMat : Fin n → ι → ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ lamHat : ι → ℝ, IsMinOn (empiricalDualObj rVec fMat ε) Set.univ lamHat := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, fun lam _ ↦ ?_⟩
    simp only [empiricalDualObj_eq_sum, Nat.cast_zero, inv_zero, zero_mul, Pi.zero_apply, abs_zero,
      Finset.sum_const_zero, mul_zero, add_zero, zero_add]
    exact mul_nonneg hε.le (Finset.sum_nonneg fun j _ ↦ abs_nonneg _)
  · set M : ℝ := ∑ i : Fin n, ∑ j : ι, |fMat i j|
    have hM_nn : 0 ≤ M := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _
    have hM : ∀ i j, |fMat i j| ≤ M := fun i j ↦
      (Finset.single_le_sum (fun k _ ↦ abs_nonneg (fMat i k)) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun k _ ↦ abs_nonneg (fMat i' k))
          (Finset.mem_univ i))
    set δ : ℝ := min (1 / 2) (ε / (2 * (M + 1)))
    set m : ℝ := min (Real.log δ) (Real.log (1 - δ))
    set C₀ : ℝ := empiricalDualObj rVec fMat ε 0
    set R : ℝ := max 0 ((C₀ - m) / (ε / 2))
    obtain ⟨lamHat, _, hmin⟩ := exists_isMinOn_of_outside_ball
      (continuous_empiricalDualObj rVec hr fMat ε) (le_max_left _ _) fun lam hball ↦ by
        have hgt_R : R < ∑ j : ι, |lam j| :=
          lt_of_not_ge ((mem_l1ClosedBall_iff R lam).not.mp hball)
        have hgt_mul : C₀ - m < (ε / 2) * ∑ j : ι, |lam j| :=
          (div_lt_iff₀' (half_pos hε)).mp ((le_max_right _ _).trans_lt hgt_R)
        have hlb := empiricalDualObj_ge_linear rVec hr fMat hM_nn hM hε hn lam
        linarith
    exact ⟨lamHat, hmin⟩

end Lambda0BoundsAndMin

section FeatureAndSurrogateBounds

private lemma mspEmpiricalFeatureKnownA_eq {𝒜 : Type*} [Finite 𝒜] [DecidableEq 𝒜]
    (pA : 𝒜 → ℝ) (hpA : ∀ a, pA a ≠ 0) (aTrue a : 𝒜) :
    mspEmpiricalFeatureKnownA pA aTrue a = (if aTrue = a then (1 : ℝ) else 0) / pA a - 1 := by
  let _ := Fintype.ofFinite 𝒜
  have h := sum_mul_mspEmpiricalFeatureKnownA pA hpA (fun b ↦ if b = a then (1 : ℝ) else 0) aTrue
  have hlhs : ∑ b : 𝒜, (if b = a then (1 : ℝ) else 0) * mspEmpiricalFeatureKnownA pA aTrue b =
      mspEmpiricalFeatureKnownA pA aTrue a := by simp
  have hrhs : (if aTrue = a then (1 : ℝ) else 0) / pA aTrue -
      ∑ b : 𝒜, (if b = a then (1 : ℝ) else 0) =
      (if aTrue = a then (1 : ℝ) else 0) / pA a - 1 := by
    by_cases heq : aTrue = a <;> simp [heq]
  rw [hlhs, hrhs] at h; exact h

private lemma geoEmpiricalFeatureKnownA_eq {𝒜 : Type*} [Finite 𝒜] [DecidableEq 𝒜]
    (pY : Fin 2 → ℝ) (pAGivenY : 𝒜 → Fin 2 → ℝ) (hpY : ∀ y, pY y ≠ 0)
    (hpAGivenY : ∀ a y, pAGivenY a y ≠ 0) (aTrue : 𝒜) (rVal : ℝ) (ay : 𝒜 × Fin 2) :
    geoEmpiricalFeatureKnownA pY pAGivenY aTrue rVal ay =
      ((if ay.2 = 1 then rVal else 1 - rVal) / pY ay.2) *
        ((if aTrue = ay.1 then (1 : ℝ) else 0) / pAGivenY ay.1 ay.2 - 1) := by
  let _ := Fintype.ofFinite 𝒜
  rcases ay with ⟨a, y⟩
  have h := sum_mul_geoEmpiricalFeatureKnownA pY pAGivenY hpY hpAGivenY
    (fun p : 𝒜 × Fin 2 ↦ if p = (a, y) then (1 : ℝ) else 0) aTrue rVal
  have hlhs : ∑ p : 𝒜 × Fin 2, (if p = (a, y) then (1 : ℝ) else 0) *
      geoEmpiricalFeatureKnownA pY pAGivenY aTrue rVal p =
      geoEmpiricalFeatureKnownA pY pAGivenY aTrue rVal (a, y) := by simp
  have hrhs : ∑ y' : Fin 2, ((if y' = 1 then rVal else 1 - rVal) / pY y') *
      ((if (aTrue, y') = (a, y) then (1 : ℝ) else 0) / pAGivenY aTrue y' -
        ∑ a' : 𝒜, if (a', y') = (a, y) then (1 : ℝ) else 0) =
      ((if y = 1 then rVal else 1 - rVal) / pY y) *
        ((if aTrue = a then (1 : ℝ) else 0) / pAGivenY a y - 1) := by
    rw [Fin.sum_univ_two]
    fin_cases y <;> by_cases ha : aTrue = a <;> simp [ha, Prod.ext_iff]
  rw [hlhs, hrhs] at h; exact h

/-- Lemma 21 (`lem:fUB`, `20-1143.tex:1799-1834`) for known-$A$ MSP features:
under `0 < δ`, `δ ≤ pA a ≤ 1`, and `∑ a, pA a ≤ 1`, every entry satisfies
`|mspEmpiricalFeatureKnownA pA aTrue a| ≤ 1 / δ - 1`. -/
theorem abs_mspEmpiricalFeatureKnownA_le {𝒜 : Type*} [Fintype 𝒜] [DecidableEq 𝒜]
    {δ : ℝ} (hδ : 0 < δ) {pA : 𝒜 → ℝ} (hpA_ge : ∀ a, δ ≤ pA a)
    (hpA_le : ∀ a, pA a ≤ 1) (hpA_sum : ∑ a : 𝒜, pA a ≤ 1) (aTrue a : 𝒜) :
    |mspEmpiricalFeatureKnownA pA aTrue a| ≤ 1 / δ - 1 := by
  rw [mspEmpiricalFeatureKnownA_eq pA (fun b ↦ (hδ.trans_le (hpA_ge b)).ne')]
  have hp_pos : 0 < pA a := hδ.trans_le (hpA_ge a)
  have hinv_ge : 1 ≤ 1 / pA a := one_le_one_div hp_pos (hpA_le a)
  have hinv_le : 1 / pA a ≤ 1 / δ := one_div_le_one_div_of_le hδ (hpA_ge a)
  rcases subsingleton_or_nontrivial 𝒜 with hsub | ⟨a₁, a₂, hne⟩
  · simp only [Subsingleton.elim aTrue a, ↓reduceIte]
    rw [abs_of_nonneg (sub_nonneg.mpr hinv_ge)]; linarith
  · have h2δ : 2 * δ ≤ 1 := by
      have hle := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ ({a₁, a₂} : Finset 𝒜)) fun x _ _ ↦ (hδ.trans_le (hpA_ge x)).le
      rw [Finset.sum_pair hne] at hle
      linarith [hpA_ge a₁, hpA_ge a₂]
    have h1_le : 1 ≤ 1 / δ - 1 := by
      have h2_le : 2 ≤ 1 / δ := (le_div_iff₀ hδ).mpr (by linarith)
      linarith
    by_cases ha : aTrue = a
    · simp only [ha, ↓reduceIte]; rw [abs_of_nonneg (sub_nonneg.mpr hinv_ge)]; linarith
    · simp only [ha, ↓reduceIte, zero_div, zero_sub, abs_neg, abs_one]; exact h1_le

/-- Unnormalized $1 / \delta$ bound on known-$A$ MSP features when `pA a ∈ [δ, 1]` without
assuming `∑ a, pA a ≤ 1`. -/
theorem abs_mspEmpiricalFeatureKnownA_le_inv {𝒜 : Type*} [Finite 𝒜] [DecidableEq 𝒜]
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {pA : 𝒜 → ℝ} (hpA : ∀ a, pA a ∈ Icc δ 1)
    (aTrue a : 𝒜) :
    |mspEmpiricalFeatureKnownA pA aTrue a| ≤ 1 / δ := by
  rw [mspEmpiricalFeatureKnownA_eq pA (fun b ↦ (hδ.trans_le (hpA b).1).ne')]
  have hp_pos : 0 < pA a := hδ.trans_le (hpA a).1
  by_cases ha : aTrue = a
  · simp only [ha, ↓reduceIte]
    have hinv_ge : 1 ≤ 1 / pA a := one_le_one_div hp_pos (hpA a).2
    have hinv_le : 1 / pA a ≤ 1 / δ := one_div_le_one_div_of_le hδ (hpA a).1
    rw [abs_of_nonneg (sub_nonneg.mpr hinv_ge)]; linarith
  · simp only [ha, ↓reduceIte, zero_div, zero_sub, abs_neg, abs_one]
    exact one_le_one_div hδ hδ1

private lemma abs_geoEmpiricalFeatureKnownA_le_cases {𝒜 : Type*} [Fintype 𝒜] [DecidableEq 𝒜]
    {δ : ℝ} (hδ : 0 < δ) {pAY : 𝒜 → Fin 2 → ℝ} (hpAY_ge : ∀ a y, δ ≤ pAY a y)
    (aTrue : 𝒜) {rVal : ℝ} (hrVal : rVal ∈ Icc 0 1) (a : 𝒜) (y : Fin 2) :
    (aTrue = a → |geoEmpiricalFeatureKnownA (fun y' ↦ ∑ a' : 𝒜, pAY a' y')
      (fun a' y' ↦ pAY a' y' / ∑ a'' : 𝒜, pAY a'' y') aTrue rVal (a, y)| ≤
        1 / pAY a y - 1 / ∑ a' : 𝒜, pAY a' y) ∧
    (aTrue ≠ a → |geoEmpiricalFeatureKnownA (fun y' ↦ ∑ a' : 𝒜, pAY a' y')
      (fun a' y' ↦ pAY a' y' / ∑ a'' : 𝒜, pAY a'' y') aTrue rVal (a, y)| ≤
        1 / ∑ a' : 𝒜, pAY a' y) := by
  have hpY_pos_all : ∀ y' : Fin 2, 0 < ∑ a' : 𝒜, pAY a' y' := fun y' ↦
    (hδ.trans_le (hpAY_ge a y')).trans_le
      (Finset.single_le_sum (fun a' _ ↦ (hδ.trans_le (hpAY_ge a' y')).le) (Finset.mem_univ a))
  have hpAGY_ne : ∀ a' y', pAY a' y' / ∑ a'' : 𝒜, pAY a'' y' ≠ 0 := fun a' y' ↦
    div_ne_zero (hδ.trans_le (hpAY_ge a' y')).ne' (hpY_pos_all y').ne'
  rw [geoEmpiricalFeatureKnownA_eq _ _ (fun y' ↦ (hpY_pos_all y').ne') hpAGY_ne]
  set pY : Fin 2 → ℝ := fun y' ↦ ∑ a' : 𝒜, pAY a' y'
  set w : ℝ := if y = 1 then rVal else 1 - rVal
  have hw_nn : 0 ≤ w := by dsimp [w]; split_ifs <;> linarith [hrVal.1, hrVal.2]
  have hw_le : w ≤ 1 := by dsimp [w]; split_ifs <;> linarith [hrVal.1, hrVal.2]
  have hpAY_pos : 0 < pAY a y := hδ.trans_le (hpAY_ge a y)
  have hpAY_le_pY : pAY a y ≤ pY y :=
    Finset.single_le_sum (fun a' _ ↦ (hδ.trans_le (hpAY_ge a' y)).le) (Finset.mem_univ a)
  have hpY_pos : 0 < pY y := hpAY_pos.trans_le hpAY_le_pY
  refine ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩
  · simp only [ha, ↓reduceIte]
    have hsimp : (w / pY y) * (1 / (pAY a y / pY y) - 1) = w * (1 / pAY a y - 1 / pY y) := by
      field_simp [hpY_pos.ne', hpAY_pos.ne']
    have hdiff_nn : 0 ≤ 1 / pAY a y - 1 / pY y :=
      sub_nonneg.mpr (one_div_le_one_div_of_le hpAY_pos hpAY_le_pY)
    rw [hsimp, abs_of_nonneg (mul_nonneg hw_nn hdiff_nn)]
    exact (mul_le_mul_of_nonneg_right hw_le hdiff_nn).trans_eq (one_mul _)
  · simp only [ha, ↓reduceIte]
    have hsimp : (w / pY y) * (0 / (pAY a y / pY y) - 1) = -(w / pY y) := by ring
    rw [hsimp, abs_neg, abs_of_nonneg (div_nonneg hw_nn hpY_pos.le)]
    exact div_le_div_of_nonneg_right hw_le hpY_pos.le

/-- Lemma 21 (`lem:fUB`, `20-1143.tex:1799-1834`) for known-$A$ GEO features:
under `0 < δ`, `δ ≤ pAY a y`, `∑ a, ∑ y, pAY a y ≤ 1`, and `rVal ∈ [0, 1]`, every entry
satisfies `|geoEmpiricalFeatureKnownA pY pAGivenY aTrue rVal ay| ≤ 1 / δ - 1`. -/
theorem abs_geoEmpiricalFeatureKnownA_le {𝒜 : Type*} [Fintype 𝒜] [DecidableEq 𝒜]
    {δ : ℝ} (hδ : 0 < δ) {pAY : 𝒜 → Fin 2 → ℝ} (hpAY_ge : ∀ a y, δ ≤ pAY a y)
    (hpAY_sum : ∑ a : 𝒜, ∑ y : Fin 2, pAY a y ≤ 1) (aTrue : 𝒜) {rVal : ℝ}
    (hrVal : rVal ∈ Icc 0 1) (ay : 𝒜 × Fin 2) :
    |geoEmpiricalFeatureKnownA (fun y ↦ ∑ a : 𝒜, pAY a y)
      (fun a y ↦ pAY a y / ∑ a' : 𝒜, pAY a' y) aTrue rVal ay| ≤ 1 / δ - 1 := by
  rcases ay with ⟨a, y⟩
  have hpAY_pos : 0 < pAY a y := hδ.trans_le (hpAY_ge a y)
  have hpY_pos : 0 < ∑ a' : 𝒜, pAY a' y := hpAY_pos.trans_le
    (Finset.single_le_sum (fun a' _ ↦ (hδ.trans_le (hpAY_ge a' y)).le) (Finset.mem_univ a))
  have hpY_le1 : ∑ a' : 𝒜, pAY a' y ≤ 1 := by
    have h1 : ∑ a' : 𝒜, pAY a' y ≤ ∑ y' : Fin 2, ∑ a' : 𝒜, pAY a' y' :=
      Finset.single_le_sum (fun y' _ ↦ Finset.sum_nonneg fun a' _ ↦
        (hδ.trans_le (hpAY_ge a' y')).le) (Finset.mem_univ y)
    rw [Finset.sum_comm] at h1
    exact h1.trans hpAY_sum
  have hbase := abs_geoEmpiricalFeatureKnownA_le_cases hδ hpAY_ge aTrue hrVal a y
  rcases subsingleton_or_nontrivial 𝒜 with hsub | ⟨a₁, a₂, hne⟩
  · have hle := hbase.1 (Subsingleton.elim aTrue a)
    have hpY_eq : ∑ a' : 𝒜, pAY a' y = pAY a y := Finset.sum_eq_single a
      (fun b _ hba ↦ absurd (Subsingleton.elim b a) hba) (fun h ↦ absurd (Finset.mem_univ a) h)
    have h1_le : 1 ≤ 1 / δ := one_le_one_div hδ ((hpAY_ge a y).trans (hpY_eq ▸ hpY_le1))
    rw [hpY_eq] at hle; linarith
  · have h2δ_pY : 2 * δ ≤ ∑ a' : 𝒜, pAY a' y := by
      have hle := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ ({a₁, a₂} : Finset 𝒜)) fun a' _ _ ↦ (hδ.trans_le (hpAY_ge a' y)).le
      rw [Finset.sum_pair hne] at hle
      linarith [hpAY_ge a₁ y, hpAY_ge a₂ y]
    by_cases ha : aTrue = a
    · have h1 := hbase.1 ha
      have h2 : 1 / pAY a y ≤ 1 / δ := one_div_le_one_div_of_le hδ (hpAY_ge a y)
      have h3 : 1 ≤ 1 / ∑ a' : 𝒜, pAY a' y := one_le_one_div hpY_pos hpY_le1
      linarith
    · have h1 := hbase.2 ha
      have h2δ_le1 : 2 * δ ≤ 1 := h2δ_pY.trans hpY_le1
      have hdiff : 1 / (2 * δ) ≤ 1 / δ - 1 := by
        have h : (1 / δ - 1) - 1 / (2 * δ) = (1 - 2 * δ) / (2 * δ) := by
          field_simp [hδ.ne']; ring
        have hnn : 0 ≤ (1 - 2 * δ) / (2 * δ) := div_nonneg (by linarith) (by positivity)
        linarith
      exact h1.trans ((one_div_le_one_div_of_le (by positivity) h2δ_pY).trans hdiff)

/-- Unnormalized $1 / \delta$ bound on known-$A$ GEO features when `pAY a y ∈ [δ, 1]` without
assuming `∑ a, ∑ y, pAY a y ≤ 1`. -/
theorem abs_geoEmpiricalFeatureKnownA_le_inv {𝒜 : Type*} [Fintype 𝒜] [DecidableEq 𝒜]
    {δ : ℝ} (hδ : 0 < δ) {pAY : 𝒜 → Fin 2 → ℝ} (hpAY : ∀ a y, pAY a y ∈ Icc δ 1)
    (aTrue : 𝒜) {rVal : ℝ} (hrVal : rVal ∈ Icc 0 1) (ay : 𝒜 × Fin 2) :
    |geoEmpiricalFeatureKnownA (fun y ↦ ∑ a : 𝒜, pAY a y)
      (fun a y ↦ pAY a y / ∑ a' : 𝒜, pAY a' y) aTrue rVal ay| ≤ 1 / δ := by
  rcases ay with ⟨a, y⟩
  have hbase := abs_geoEmpiricalFeatureKnownA_le_cases hδ (fun a' y' ↦ (hpAY a' y').1)
    aTrue hrVal a y
  have hpAY_le_pY : pAY a y ≤ ∑ a' : 𝒜, pAY a' y :=
    Finset.single_le_sum (fun a' _ ↦ (hδ.trans_le (hpAY a' y).1).le) (Finset.mem_univ a)
  have hpY_pos : 0 < ∑ a' : 𝒜, pAY a' y := (hδ.trans_le (hpAY a y).1).trans_le hpAY_le_pY
  by_cases ha : aTrue = a
  · have h1 := hbase.1 ha
    have h2 : 1 / pAY a y ≤ 1 / δ := one_div_le_one_div_of_le hδ (hpAY a y).1
    have h3 : 0 ≤ 1 / ∑ a' : 𝒜, pAY a' y := div_nonneg zero_le_one hpY_pos.le
    linarith
  · exact (hbase.2 ha).trans (one_div_le_one_div_of_le hδ ((hpAY a y).1.trans hpAY_le_pY))

/-- General Lemma 20 (`lem:gUB`, `20-1143.tex:1778-1797`) linear-combination bound:
`|dualSurrogate (∑ j, lam j * fVec j) rVal| ≤ Real.log 2 + R * M`. -/
theorem abs_dualSurrogate_sum_le {ι : Type*} [Fintype ι] {lam fVec : ι → ℝ}
    {rVal M R : ℝ} (hrVal : rVal ∈ Icc 0 1) (hM_nn : 0 ≤ M)
    (hM : ∀ j, |fVec j| ≤ M) (hR : ∑ j : ι, |lam j| ≤ R) :
    |dualSurrogate (∑ j : ι, lam j * fVec j) rVal| ≤ Real.log 2 + R * M := by
  have h1 := abs_dualSurrogate_le (∑ j : ι, lam j * fVec j) hrVal
  have h2 : |∑ j : ι, lam j * fVec j| ≤ R * M := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp_rw [abs_mul]
    exact (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hM j) (abs_nonneg _)).trans
      ((Finset.sum_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right hR hM_nn))
  linarith

private lemma sum_measureReal_inter_eq {Ω 𝒜 : Type*} [MeasurableSpace Ω] [Fintype 𝒜]
    (P : Measure Ω) [IsFiniteMeasure P] {A : Ω → 𝒜} [MeasurableSpace 𝒜] (hA : Measurable A)
    [MeasurableSingletonClass 𝒜] {E : Set Ω} (hE : MeasurableSet E) :
    ∑ a : 𝒜, P.real ({ω | A ω = a} ∩ E) = P.real E := by
  have hs_meas : ∀ a : 𝒜, MeasurableSet ({ω | A ω = a} ∩ E) :=
    fun a ↦ (hA (measurableSet_singleton a)).inter hE
  have hs_disj : Pairwise fun a₁ a₂ : 𝒜 ↦ Disjoint ({ω | A ω = a₁} ∩ E) ({ω | A ω = a₂} ∩ E) :=
    fun a₁ a₂ hne ↦ Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne (h₁.1.symm.trans h₂.1)
  have hs_univ : (⋃ a : 𝒜, {ω | A ω = a} ∩ E) = E := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨A ω, rfl, h⟩⟩
  have hu : P E = ∑ a : 𝒜, P ({ω | A ω = a} ∩ E) := by
    conv_lhs => rw [← hs_univ]
    rw [measure_iUnion hs_disj hs_meas, tsum_fintype]
  have hreal := congrArg ENNReal.toReal hu
  rw [ENNReal.toReal_sum fun a _ ↦ measure_ne_top P _] at hreal
  simpa [measureReal_def] using hreal.symm

/-- Lemma 20 (`lem:gUB`, `20-1143.tex:1778-1797`) for known-$A$ MSP features:
for `lam ∈ Lambda0 (mspDualObj P X A r ε)`,
`|dualSurrogate (∑ a, lam a * f_a(aTrue)) rVal| ≤ (1 + (1 / δ - 1) / ε) * Real.log 2`. -/
theorem abs_dualSurrogate_mspKnownA_le {Ω 𝒳 𝒜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [Fintype 𝒜] [DecidableEq 𝒜] (P : Measure Ω)
    [IsProbabilityMeasure P] {X : Ω → 𝒳} (hX : Measurable X) {A : Ω → 𝒜}
    [MeasurableSpace 𝒜] (hA : Measurable A) [MeasurableSingletonClass 𝒜]
    {r : 𝒳 → ℝ} (hr_meas : Measurable r) (hr_mem : ∀ x, r x ∈ Icc 0 1)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hA_ge : ∀ a, δ ≤ P.real {ω | A ω = a}) {lam : 𝒜 → ℝ}
    (hlam : lam ∈ Lambda0 (mspDualObj P X A r ε)) (aTrue : 𝒜) {rVal : ℝ}
    (hrVal : rVal ∈ Icc 0 1) :
    |dualSurrogate (∑ a : 𝒜,
      lam a * mspEmpiricalFeatureKnownA (fun a' ↦ P.real {ω | A ω = a'}) aTrue a)
      rVal| ≤ (1 + (1 / δ - 1) / ε) * Real.log 2 := by
  have hpA_le : ∀ a, P.real {ω | A ω = a} ≤ 1 := fun a ↦
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hpA_sum : ∑ a : 𝒜, P.real {ω | A ω = a} ≤ 1 := by
    have h := sum_measureReal_inter_eq P hA MeasurableSet.univ
    simp only [Set.inter_univ, probReal_univ] at h
    exact h.le
  have hM_nn : 0 ≤ 1 / δ - 1 :=
    sub_nonneg.mpr (one_le_one_div hδ ((hA_ge aTrue).trans (hpA_le aTrue)))
  have hM : ∀ a : 𝒜,
      |mspEmpiricalFeatureKnownA (fun a' ↦ P.real {ω | A ω = a'}) aTrue a| ≤ 1 / δ - 1 :=
    fun a ↦ abs_mspEmpiricalFeatureKnownA_le hδ hA_ge hpA_le hpA_sum aTrue a
  have hR := msp_l1_norm_le_of_mem_Lambda0 P hX hA
    (fun a ↦ hδ.trans_le (hA_ge a)) hr_meas hr_mem hε hlam
  exact (abs_dualSurrogate_sum_le hrVal hM_nn hM hR).trans_eq (by ring)

/-- Lemma 20 (`lem:gUB`, `20-1143.tex:1778-1797`) for known-$A$ GEO features:
for `lam ∈ Lambda0 (geoDualObj P X Y A r ε)`,
`|dualSurrogate (∑ ay, lam ay * f_ay(aTrue, rVal)) rVal| ≤ (1 + (1 / δ - 1) / ε) * Real.log 2`. -/
theorem abs_dualSurrogate_geoKnownA_le {Ω 𝒳 𝒜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [Fintype 𝒜] [DecidableEq 𝒜] (P : Measure Ω)
    [IsProbabilityMeasure P] {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → Fin 2}
    (hY : Measurable Y) {A : Ω → 𝒜} [MeasurableSpace 𝒜] (hA : Measurable A)
    [MeasurableSingletonClass 𝒜] {r : 𝒳 → ℝ} (hr_meas : Measurable r)
    (hr_mem : ∀ x, r x ∈ Icc 0 1) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hAY_ge : ∀ a y, δ ≤ P.real {ω | A ω = a ∧ Y ω = y}) {lam : 𝒜 × Fin 2 → ℝ}
    (hlam : lam ∈ Lambda0 (geoDualObj P X Y A r ε)) (aTrue : 𝒜) {rVal : ℝ}
    (hrVal : rVal ∈ Icc 0 1) :
    |dualSurrogate (∑ ay : 𝒜 × Fin 2,
      lam ay * geoEmpiricalFeatureKnownA (fun y ↦ P.real {ω | Y ω = y})
        (condProbAGivenY P Y A) aTrue rVal ay) rVal| ≤
      (1 + (1 / δ - 1) / ε) * Real.log 2 := by
  let pAY : 𝒜 → Fin 2 → ℝ := fun a y ↦ P.real {ω | A ω = a ∧ Y ω = y}
  have hpY_eq : ∀ y : Fin 2, (∑ a : 𝒜, pAY a y) = P.real {ω | Y ω = y} := fun y ↦ by
    have h := sum_measureReal_inter_eq P hA (hY (measurableSet_singleton y))
    change ∑ a : 𝒜, P.real ({ω | A ω = a} ∩ {ω | Y ω = y}) = P.real {ω | Y ω = y} at h
    simpa [pAY, Set.ofPred_and] using h
  have hpAY_sum : ∑ a : 𝒜, ∑ y : Fin 2, pAY a y ≤ 1 := by
    rw [Finset.sum_comm]; simp_rw [hpY_eq]
    have h := sum_measureReal_inter_eq P hY MeasurableSet.univ
    simp only [Set.inter_univ, probReal_univ] at h
    exact h.le
  have hpAY_le1 : pAY aTrue 0 ≤ 1 :=
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hM_nn : 0 ≤ 1 / δ - 1 :=
    sub_nonneg.mpr (one_le_one_div hδ ((hAY_ge aTrue 0).trans hpAY_le1))
  have hM : ∀ ay : 𝒜 × Fin 2,
      |geoEmpiricalFeatureKnownA (fun y ↦ P.real {ω | Y ω = y})
        (condProbAGivenY P Y A) aTrue rVal ay| ≤ 1 / δ - 1 := fun ay ↦ by
    have hfeat : geoEmpiricalFeatureKnownA (fun y ↦ P.real {ω | Y ω = y})
        (condProbAGivenY P Y A) aTrue rVal ay =
        geoEmpiricalFeatureKnownA (fun y ↦ ∑ a : 𝒜, pAY a y)
          (fun a y ↦ pAY a y / ∑ a' : 𝒜, pAY a' y) aTrue rVal ay := by
      congr 1
      · funext y; exact (hpY_eq y).symm
      · funext a y; rw [hpY_eq y, condProbAGivenY_def]
    rw [hfeat]
    exact abs_geoEmpiricalFeatureKnownA_le hδ hAY_ge hpAY_sum aTrue hrVal ay
  have hR := geo_l1_norm_le_of_mem_Lambda0 P hX hY hA
    (fun a y ↦ hδ.trans_le (hAY_ge a y)) hr_meas hr_mem hε hlam
  exact (abs_dualSurrogate_sum_le hrVal hM_nn hM hR).trans_eq (by ring)

/-- Uniform `Real.log 2 + R / δ` bound for `lam ∈ l1ClosedBall R` and truncated known-$A$ MSP
probabilities `pHatA a ∈ [δ, 1]`. -/
theorem abs_dualSurrogate_mspKnownA_ball_le {𝒜 : Type*} [Fintype 𝒜] [DecidableEq 𝒜]
    {lam : 𝒜 → ℝ} {R δ : ℝ} (hlam : lam ∈ l1ClosedBall R) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {pHatA : 𝒜 → ℝ} (hpHatA : ∀ a, pHatA a ∈ Icc δ 1) (aTrue : 𝒜) {rVal : ℝ}
    (hrVal : rVal ∈ Icc 0 1) :
    |dualSurrogate (∑ a : 𝒜, lam a * mspEmpiricalFeatureKnownA pHatA aTrue a) rVal| ≤
      Real.log 2 + R / δ :=
  (abs_dualSurrogate_sum_le hrVal (div_nonneg zero_le_one hδ.le)
    (fun a ↦ abs_mspEmpiricalFeatureKnownA_le_inv hδ hδ1 hpHatA aTrue a)
    ((mem_l1ClosedBall_iff R lam).mp hlam)).trans_eq (by ring)

/-- Uniform `Real.log 2 + R / δ` bound for `lam ∈ l1ClosedBall R` and truncated known-$A$ GEO
probabilities `pHatAY a y ∈ [δ, 1]`. -/
theorem abs_dualSurrogate_geoKnownA_ball_le {𝒜 : Type*} [Fintype 𝒜] [DecidableEq 𝒜]
    {lam : 𝒜 × Fin 2 → ℝ} {R δ : ℝ} (hlam : lam ∈ l1ClosedBall R) (hδ : 0 < δ)
    {pHatAY : 𝒜 → Fin 2 → ℝ} (hpHatAY : ∀ a y, pHatAY a y ∈ Icc δ 1) (aTrue : 𝒜)
    {rVal : ℝ} (hrVal : rVal ∈ Icc 0 1) :
    |dualSurrogate (∑ ay : 𝒜 × Fin 2,
      lam ay * geoEmpiricalFeatureKnownA (fun y ↦ ∑ a : 𝒜, pHatAY a y)
        (fun a y ↦ pHatAY a y / ∑ a' : 𝒜, pHatAY a' y) aTrue rVal ay) rVal| ≤
      Real.log 2 + R / δ :=
  (abs_dualSurrogate_sum_le hrVal (div_nonneg zero_le_one hδ.le)
    (fun ay ↦ abs_geoEmpiricalFeatureKnownA_le_inv hδ hpHatAY aTrue hrVal ay)
    ((mem_l1ClosedBall_iff R lam).mp hlam)).trans_eq (by ring)

end FeatureAndSurrogateBounds

end Papers.arxiv_1906_00066

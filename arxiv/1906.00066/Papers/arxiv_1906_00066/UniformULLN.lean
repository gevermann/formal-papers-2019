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

public import Papers.arxiv_1906_00066.CompactULLN

/-!
# Empirical Uniform Law of Large Numbers (`lem:dualConsistency1`)

This module establishes the asymptotic empirical uniform law of large numbers (Lemma 10,
`lem:dualConsistency1`) in `20-1143.tex` Section 5.2 for both MSP and GEO known-$A$ dual objectives
$\ell_1$ balls and probability-simplex intervals `l1ClosedBall R × [δ, 1]^k`, together with
transfer to truncated plug-in estimators `pHatA` and `pHatAY`. The score estimator `rHat` is
parameterized over an auxiliary space `(Ω_r, P_r)` independent of the empirical sample `ℕ → Ω`,
yielding convergence in measure under `P_r.prod (Measure.infinitePi fun _ ↦ P)`.

## Main declarations

- `Papers.arxiv_1906_00066.sum_mul_geoEmpiricalFeatureKnownA_eq_inv`,
  `Papers.arxiv_1906_00066.measurable_dualSurrogate_mspKnownA`,
  `Papers.arxiv_1906_00066.measurable_dualSurrogate_geoKnownA`,
  `Papers.arxiv_1906_00066.abs_empiricalExpectation_dualSurrogate_mspKnownA_le`,
  `Papers.arxiv_1906_00066.abs_empiricalExpectation_dualSurrogate_geoKnownA_le`,
  `Papers.arxiv_1906_00066.abs_sum_mul_mspEmpiricalFeatureKnownA_sub_le`,
  `Papers.arxiv_1906_00066.abs_sum_mul_geoEmpiricalFeatureKnownA_sub_le`: feature regularity,
  measurability, and Lipschitz continuity in the plug-in probability estimates.
- `Papers.arxiv_1906_00066.tendstoInMeasure_sSup_mspKnownA_empirical_sub_integral`,
  `Papers.arxiv_1906_00066.tendstoInMeasure_sSup_mspKnownA_empirical_sub_integral_of_est`,
  `Papers.arxiv_1906_00066.tendstoInMeasure_sSup_geoKnownA_empirical_sub_integral`,
  `Papers.arxiv_1906_00066.tendstoInMeasure_sSup_geoKnownA_empirical_sub_integral_of_est`:
  Lemma `lem:dualConsistency1` for MSP and GEO under `(Ω_r, P_r)` sample splitting.

## Source correspondence

Corresponds to the asymptotic counterpart of `arXiv:1906.00066v3` (`20-1143.tex` Section 5.2
Lemma 10 `lem:dualConsistency1` and Appendix; see `FiniteSampleDual.lean` for finite-sample).

## Formalization notes

Models `rHat` on an independent `(Ω_r, P_r)` space (`20-1143.tex:571`).
-/

public section

namespace Papers.arxiv_1906_00066

open Filter MeasureTheory Real Set
open scoped Topology ENNReal

section FeatureRegularity

/-- Algebraic simplification of `∑ ay, lam ay * geoEmpiricalFeatureKnownA ...` when
`0 < δ ≤ p ay`. -/
lemma sum_mul_geoEmpiricalFeatureKnownA_eq_inv {𝒜 : Type*} [Fintype 𝒜] [DecidableEq 𝒜]
    {δ : ℝ} (hδ : 0 < δ) {p : 𝒜 × Fin 2 → ℝ} (hp : ∀ ay, δ ≤ p ay)
    (lam : 𝒜 × Fin 2 → ℝ) (aTrue : 𝒜) (rVal : ℝ) :
    ∑ ay : 𝒜 × Fin 2, lam ay * geoEmpiricalFeatureKnownA (fun y ↦ ∑ a : 𝒜, p (a, y))
        (fun a y ↦ p (a, y) / ∑ a' : 𝒜, p (a', y)) aTrue rVal ay =
      ∑ y : Fin 2, (if y = 1 then rVal else 1 - rVal) *
        (lam (aTrue, y) / p (aTrue, y) - (∑ a : 𝒜, lam (a, y)) / ∑ a' : 𝒜, p (a', y)) := by
  have hp_pos_all : ∀ a y, 0 < p (a, y) := fun a y ↦ hδ.trans_le (hp (a, y))
  have hpY_pos_all : ∀ y : Fin 2, 0 < ∑ a' : 𝒜, p (a', y) := fun y ↦ (hp_pos_all aTrue y).trans_le
    (Finset.single_le_sum (fun a' _ ↦ (hp_pos_all a' y).le) (Finset.mem_univ aTrue))
  rw [sum_mul_geoEmpiricalFeatureKnownA _ _ (fun y ↦ (hpY_pos_all y).ne')
    (fun a y ↦ div_ne_zero (hp_pos_all a y).ne' (hpY_pos_all y).ne')]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hp_pos : 0 < p (aTrue, y) := hp_pos_all aTrue y
  have hpY_pos : 0 < ∑ a' : 𝒜, p (a', y) := hpY_pos_all y
  field_simp [hp_pos.ne', hpY_pos.ne']

/-- Measurability of the dual surrogate composed with known-$A$ MSP features. -/
lemma measurable_dualSurrogate_mspKnownA {Ω 𝒳 𝒜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [Fintype 𝒜] [DecidableEq 𝒜] [MeasurableSpace 𝒜]
    [MeasurableSingletonClass 𝒜] {X : Ω → 𝒳} (hX : Measurable X)
    {A : Ω → 𝒜} (hA : Measurable A) (lam : 𝒜 → ℝ) (pA : 𝒜 → ℝ)
    {rEst : 𝒳 → ℝ} (hrEst_meas : Measurable rEst) (hrEst_mem : ∀ x, rEst x ∈ Icc 0 1) :
    Measurable (fun ω ↦ dualSurrogate
      (∑ a : 𝒜, lam a * mspEmpiricalFeatureKnownA pA (A ω) a) (rEst (X ω))) := by
  have heq : (fun ω : Ω ↦ dualSurrogate
      (∑ a : 𝒜, lam a * mspEmpiricalFeatureKnownA pA (A ω) a) (rEst (X ω))) =
      fun ω : Ω ↦ ∑ a₀ : 𝒜, (if A ω = a₀ then (1 : ℝ) else 0) *
        dualSurrogate (∑ a : 𝒜, lam a * mspEmpiricalFeatureKnownA pA a₀ a)
          (clamp01 (rEst (X ω))) := by
    ext ω
    simp [clamp01_eq_self (hrEst_mem (X ω))]
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun a₀ _ ↦ Measurable.mul ?_ ?_
  · exact Measurable.ite (hA (measurableSet_singleton a₀)) measurable_const measurable_const
  · have hcont : Continuous (fun rVal : ℝ ↦
        dualSurrogate (∑ a : 𝒜, lam a * mspEmpiricalFeatureKnownA pA a₀ a) (clamp01 rVal)) :=
      continuousOn_dualSurrogate.comp_continuous (continuous_const.prodMk continuous_clamp01)
        fun rVal ↦ ⟨trivial, clamp01_mem_Icc rVal⟩
    exact hcont.measurable.comp (hrEst_meas.comp hX)

/-- Measurability of the dual surrogate composed with known-$A$ GEO features. -/
lemma measurable_dualSurrogate_geoKnownA {Ω 𝒳 𝒜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [Fintype 𝒜] [DecidableEq 𝒜] [MeasurableSpace 𝒜]
    [MeasurableSingletonClass 𝒜] {X : Ω → 𝒳} (hX : Measurable X)
    {A : Ω → 𝒜} (hA : Measurable A) (lam : 𝒜 × Fin 2 → ℝ) {δ : ℝ} (hδ : 0 < δ)
    {pAY : 𝒜 × Fin 2 → ℝ} (hpAY : ∀ ay, δ ≤ pAY ay) {rEst : 𝒳 → ℝ}
    (hrEst_meas : Measurable rEst) (hrEst_mem : ∀ x, rEst x ∈ Icc 0 1) :
    Measurable (fun ω ↦ dualSurrogate (∑ ay : 𝒜 × Fin 2, lam ay * geoEmpiricalFeatureKnownA
      (fun y ↦ ∑ a : 𝒜, pAY (a, y)) (fun a y ↦ pAY (a, y) / ∑ a' : 𝒜, pAY (a', y))
      (A ω) (rEst (X ω)) ay) (rEst (X ω))) := by
  have heq : (fun ω : Ω ↦ dualSurrogate (∑ ay : 𝒜 × Fin 2, lam ay * geoEmpiricalFeatureKnownA
        (fun y ↦ ∑ a : 𝒜, pAY (a, y)) (fun a y ↦ pAY (a, y) / ∑ a' : 𝒜, pAY (a', y))
        (A ω) (rEst (X ω)) ay) (rEst (X ω))) =
      fun ω : Ω ↦ ∑ a₀ : 𝒜, (if A ω = a₀ then (1 : ℝ) else 0) * dualSurrogate
        (∑ y : Fin 2, (if y = 1 then clamp01 (rEst (X ω)) else 1 - clamp01 (rEst (X ω))) *
          (lam (a₀, y) / pAY (a₀, y) - (∑ a' : 𝒜, lam (a', y)) / ∑ a'' : 𝒜, pAY (a'', y)))
        (clamp01 (rEst (X ω))) := by
    ext ω
    rw [clamp01_eq_self (hrEst_mem (X ω)), sum_mul_geoEmpiricalFeatureKnownA_eq_inv hδ hpAY]
    symm
    rw [Finset.sum_eq_single (A ω)]
    · simp
    · intro a₀ _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ (A ω)) h
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun a₀ _ ↦ Measurable.mul ?_ ?_
  · exact Measurable.ite (hA (measurableSet_singleton a₀)) measurable_const measurable_const
  · have hcont_arg : Continuous (fun rVal : ℝ ↦ ∑ y : Fin 2,
        (if y = 1 then clamp01 rVal else 1 - clamp01 rVal) *
          (lam (a₀, y) / pAY (a₀, y) - (∑ a' : 𝒜, lam (a', y)) / ∑ a'' : 𝒜, pAY (a'', y))) := by
      refine continuous_finsetSum Finset.univ fun y _ ↦ Continuous.mul ?_ continuous_const
      split_ifs
      · exact continuous_clamp01
      · exact continuous_const.sub continuous_clamp01
    have hcont : Continuous (fun rVal : ℝ ↦ dualSurrogate
        (∑ y : Fin 2, (if y = 1 then clamp01 rVal else 1 - clamp01 rVal) *
          (lam (a₀, y) / pAY (a₀, y) - (∑ a' : 𝒜, lam (a', y)) / ∑ a'' : 𝒜, pAY (a'', y)))
        (clamp01 rVal)) :=
      continuousOn_dualSurrogate.comp_continuous (hcont_arg.prodMk continuous_clamp01)
        fun rVal ↦ ⟨trivial, clamp01_mem_Icc rVal⟩
    exact hcont.measurable.comp (hrEst_meas.comp hX)

/-- Uniform `2 * (log 2 + R / δ)` bound on the known-$A$ MSP empirical-minus-population
expectation gap over `l1ClosedBall R`. -/
lemma abs_empiricalExpectation_dualSurrogate_mspKnownA_le
    {Ω 𝒳 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] [Fintype 𝒜] [DecidableEq 𝒜]
    [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) {A : Ω → 𝒜} (hA : Measurable A)
    {rEst : 𝒳 → ℝ} (hrEst_meas : Measurable rEst) (hrEst_mem : ∀ x, rEst x ∈ Icc 0 1)
    {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {lam pA : 𝒜 → ℝ} (hlam : lam ∈ l1ClosedBall R) (hpA : ∀ a, pA a ∈ Icc δ 1)
    (n : ℕ) (sample : ℕ → Ω) :
    |ProbabilityTheory.empiricalExpectation (fun i : Fin n ↦ sample i)
        (fun ω' ↦ dualSurrogate (∑ a : 𝒜, lam a * mspEmpiricalFeatureKnownA pA (A ω') a)
          (rEst (X ω'))) -
      ∫ ω', dualSurrogate (∑ a : 𝒜, lam a * mspEmpiricalFeatureKnownA pA (A ω') a)
        (rEst (X ω')) ∂P| ≤ 2 * (Real.log 2 + R / δ) :=
  abs_empiricalExpectation_sub_integral_le_two_mul P
    (measurable_dualSurrogate_mspKnownA hX hA lam pA hrEst_meas hrEst_mem)
    (add_nonneg (Real.log_nonneg one_le_two) (div_nonneg hR hδ.le))
    (fun ω' ↦ abs_dualSurrogate_mspKnownA_ball_le hlam hδ hδ1 hpA (A ω') (hrEst_mem (X ω')))
    n sample

/-- Uniform `2 * (log 2 + R / δ)` bound on the known-$A$ GEO empirical-minus-population
expectation gap over `l1ClosedBall R`. -/
lemma abs_empiricalExpectation_dualSurrogate_geoKnownA_le
    {Ω 𝒳 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] [Fintype 𝒜] [DecidableEq 𝒜]
    [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) {A : Ω → 𝒜} (hA : Measurable A)
    {rEst : 𝒳 → ℝ} (hrEst_meas : Measurable rEst) (hrEst_mem : ∀ x, rEst x ∈ Icc 0 1)
    {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ)
    {lam : 𝒜 × Fin 2 → ℝ} (hlam : lam ∈ l1ClosedBall R)
    {pAY : 𝒜 × Fin 2 → ℝ} (hpAY : ∀ ay, pAY ay ∈ Icc δ 1) (n : ℕ) (sample : ℕ → Ω) :
    |ProbabilityTheory.empiricalExpectation (fun i : Fin n ↦ sample i)
        (fun ω' ↦ dualSurrogate (∑ ay : 𝒜 × Fin 2, lam ay * geoEmpiricalFeatureKnownA
          (fun y ↦ ∑ a : 𝒜, pAY (a, y)) (fun a y ↦ pAY (a, y) / ∑ a' : 𝒜, pAY (a', y))
          (A ω') (rEst (X ω')) ay) (rEst (X ω'))) -
      ∫ ω', dualSurrogate (∑ ay : 𝒜 × Fin 2, lam ay * geoEmpiricalFeatureKnownA
          (fun y ↦ ∑ a : 𝒜, pAY (a, y)) (fun a y ↦ pAY (a, y) / ∑ a' : 𝒜, pAY (a', y))
          (A ω') (rEst (X ω')) ay) (rEst (X ω')) ∂P| ≤ 2 * (Real.log 2 + R / δ) :=
  abs_empiricalExpectation_sub_integral_le_two_mul P
    (measurable_dualSurrogate_geoKnownA hX hA lam hδ (fun ay ↦ (hpAY ay).1) hrEst_meas hrEst_mem)
    (add_nonneg (Real.log_nonneg one_le_two) (div_nonneg hR hδ.le))
    (fun ω' ↦ abs_dualSurrogate_geoKnownA_ball_le hlam hδ (fun a y ↦ hpAY (a, y))
      (A ω') (hrEst_mem (X ω')))
    n sample

/-- Lipschitz dependence of `∑ a, lam a * mspEmpiricalFeatureKnownA p aTrue a` on `p`. -/
lemma abs_sum_mul_mspEmpiricalFeatureKnownA_sub_le {𝒜 : Type*} [Fintype 𝒜]
    [DecidableEq 𝒜] {δ : ℝ} (hδ : 0 < δ) {R : ℝ} {lam : 𝒜 → ℝ} (hlam : lam ∈ l1ClosedBall R)
    {p₁ p₂ : 𝒜 → ℝ} (hp₁ : ∀ a, δ ≤ p₁ a) (hp₂ : ∀ a, δ ≤ p₂ a) (aTrue : 𝒜) :
    |(∑ a : 𝒜, lam a * mspEmpiricalFeatureKnownA p₁ aTrue a) -
        (∑ a : 𝒜, lam a * mspEmpiricalFeatureKnownA p₂ aTrue a)| ≤
      (R / δ ^ 2) * |p₁ aTrue - p₂ aTrue| := by
  rw [sum_mul_mspEmpiricalFeatureKnownA p₁ (fun a ↦ (hδ.trans_le (hp₁ a)).ne'),
    sum_mul_mspEmpiricalFeatureKnownA p₂ (fun a ↦ (hδ.trans_le (hp₂ a)).ne')]
  have hcancel : (lam aTrue / p₁ aTrue - ∑ a : 𝒜, lam a) -
      (lam aTrue / p₂ aTrue - ∑ a : 𝒜, lam a) = lam aTrue * (1 / p₁ aTrue - 1 / p₂ aTrue) := by
    ring
  rw [hcancel, abs_mul]
  have hp1_pos : 0 < p₁ aTrue := hδ.trans_le (hp₁ aTrue)
  have hp2_pos : 0 < p₂ aTrue := hδ.trans_le (hp₂ aTrue)
  have hinv_diff : |1 / p₁ aTrue - 1 / p₂ aTrue| ≤ |p₁ aTrue - p₂ aTrue| / δ ^ 2 := by
    have hfrac : 1 / p₁ aTrue - 1 / p₂ aTrue = (p₂ aTrue - p₁ aTrue) / (p₁ aTrue * p₂ aTrue) := by
      field_simp [hp1_pos.ne', hp2_pos.ne']
    rw [hfrac, abs_div, abs_sub_comm (p₂ aTrue) (p₁ aTrue),
      abs_of_pos (mul_pos hp1_pos hp2_pos)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hδ)
      ((sq δ).trans_le (mul_le_mul (hp₁ aTrue) (hp₂ aTrue) hδ.le hp1_pos.le))
  have hlam_le : |lam aTrue| ≤ R :=
    (Finset.single_le_sum (fun a _ ↦ abs_nonneg (lam a)) (Finset.mem_univ aTrue)).trans
      ((mem_l1ClosedBall_iff R lam).mp hlam)
  calc |lam aTrue| * |1 / p₁ aTrue - 1 / p₂ aTrue|
      ≤ R * (|p₁ aTrue - p₂ aTrue| / δ ^ 2) :=
        mul_le_mul hlam_le hinv_diff (abs_nonneg _) ((abs_nonneg _).trans hlam_le)
    _ = (R / δ ^ 2) * |p₁ aTrue - p₂ aTrue| := by ring

/-- Lipschitz dependence of `∑ ay, lam ay * geoEmpiricalFeatureKnownA ...` on `p`. -/
lemma abs_sum_mul_geoEmpiricalFeatureKnownA_sub_le {𝒜 : Type*} [Fintype 𝒜]
    [DecidableEq 𝒜] {δ : ℝ} (hδ : 0 < δ) {R : ℝ} {lam : 𝒜 × Fin 2 → ℝ}
    (hlam : lam ∈ l1ClosedBall R) {p₁ p₂ : 𝒜 × Fin 2 → ℝ} (hp₁ : ∀ ay, δ ≤ p₁ ay)
    (hp₂ : ∀ ay, δ ≤ p₂ ay) (aTrue : 𝒜) {rVal : ℝ} (hrVal : rVal ∈ Icc 0 1) :
    |(∑ ay : 𝒜 × Fin 2, lam ay * geoEmpiricalFeatureKnownA (fun y ↦ ∑ a : 𝒜, p₁ (a, y))
          (fun a y ↦ p₁ (a, y) / ∑ a' : 𝒜, p₁ (a', y)) aTrue rVal ay) -
        (∑ ay : 𝒜 × Fin 2, lam ay * geoEmpiricalFeatureKnownA (fun y ↦ ∑ a : 𝒜, p₂ (a, y))
          (fun a y ↦ p₂ (a, y) / ∑ a' : 𝒜, p₂ (a', y)) aTrue rVal ay)| ≤
      (R / δ ^ 2) * (∑ y : Fin 2, |p₁ (aTrue, y) - p₂ (aTrue, y)| +
        ∑ ay : 𝒜 × Fin 2, |p₁ ay - p₂ ay|) := by
  rw [sum_mul_geoEmpiricalFeatureKnownA_eq_inv hδ hp₁,
    sum_mul_geoEmpiricalFeatureKnownA_eq_inv hδ hp₂, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ y : Fin 2,
      |(if y = 1 then rVal else 1 - rVal) *
          (lam (aTrue, y) / p₁ (aTrue, y) - (∑ a : 𝒜, lam (a, y)) / ∑ a' : 𝒜, p₁ (a', y)) -
        (if y = 1 then rVal else 1 - rVal) *
          (lam (aTrue, y) / p₂ (aTrue, y) - (∑ a : 𝒜, lam (a, y)) / ∑ a' : 𝒜, p₂ (a', y))| ≤
      |lam (aTrue, y)| * (|p₁ (aTrue, y) - p₂ (aTrue, y)| / δ ^ 2) +
        (∑ a : 𝒜, |lam (a, y)|) * ((∑ a : 𝒜, |p₁ (a, y) - p₂ (a, y)|) / δ ^ 2) := by
    intro y
    set w : ℝ := if y = 1 then rVal else 1 - rVal
    have hw_nn : 0 ≤ w := by dsimp [w]; split_ifs <;> linarith [hrVal.1, hrVal.2]
    have hw_le : w ≤ 1 := by dsimp [w]; split_ifs <;> linarith [hrVal.1, hrVal.2]
    have hrew : w * (lam (aTrue, y) / p₁ (aTrue, y) -
          (∑ a : 𝒜, lam (a, y)) / ∑ a' : 𝒜, p₁ (a', y)) -
        w * (lam (aTrue, y) / p₂ (aTrue, y) -
          (∑ a : 𝒜, lam (a, y)) / ∑ a' : 𝒜, p₂ (a', y)) =
        w * (lam (aTrue, y) * (1 / p₁ (aTrue, y) - 1 / p₂ (aTrue, y)) -
          (∑ a : 𝒜, lam (a, y)) * (1 / (∑ a' : 𝒜, p₁ (a', y)) -
            1 / (∑ a' : 𝒜, p₂ (a', y)))) := by ring
    rw [hrew, abs_mul, abs_of_nonneg hw_nn]
    have hp1_pos : 0 < p₁ (aTrue, y) := hδ.trans_le (hp₁ (aTrue, y))
    have hp2_pos : 0 < p₂ (aTrue, y) := hδ.trans_le (hp₂ (aTrue, y))
    have hpY1_ge : δ ≤ ∑ a' : 𝒜, p₁ (a', y) :=
      (hp₁ (aTrue, y)).trans (Finset.single_le_sum (fun a' _ ↦ (hδ.trans_le (hp₁ (a', y))).le)
        (Finset.mem_univ aTrue))
    have hpY2_ge : δ ≤ ∑ a' : 𝒜, p₂ (a', y) :=
      (hp₂ (aTrue, y)).trans (Finset.single_le_sum (fun a' _ ↦ (hδ.trans_le (hp₂ (a', y))).le)
        (Finset.mem_univ aTrue))
    have hinv_a : |1 / p₁ (aTrue, y) - 1 / p₂ (aTrue, y)| ≤
        |p₁ (aTrue, y) - p₂ (aTrue, y)| / δ ^ 2 := by
      have hfrac : 1 / p₁ (aTrue, y) - 1 / p₂ (aTrue, y) =
          (p₂ (aTrue, y) - p₁ (aTrue, y)) / (p₁ (aTrue, y) * p₂ (aTrue, y)) := by
        field_simp [hp1_pos.ne', hp2_pos.ne']
      rw [hfrac, abs_div, abs_sub_comm (p₂ (aTrue, y)) (p₁ (aTrue, y)),
        abs_of_pos (mul_pos hp1_pos hp2_pos)]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hδ)
        ((sq δ).trans_le (mul_le_mul (hp₁ (aTrue, y)) (hp₂ (aTrue, y)) hδ.le hp1_pos.le))
    have hinv_y : |1 / (∑ a' : 𝒜, p₁ (a', y)) - 1 / (∑ a' : 𝒜, p₂ (a', y))| ≤
        (∑ a : 𝒜, |p₁ (a, y) - p₂ (a, y)|) / δ ^ 2 := by
      have hpY1_pos : 0 < ∑ a' : 𝒜, p₁ (a', y) := hδ.trans_le hpY1_ge
      have hpY2_pos : 0 < ∑ a' : 𝒜, p₂ (a', y) := hδ.trans_le hpY2_ge
      have hfrac : 1 / (∑ a' : 𝒜, p₁ (a', y)) - 1 / (∑ a' : 𝒜, p₂ (a', y)) =
          ((∑ a' : 𝒜, p₂ (a', y)) - ∑ a' : 𝒜, p₁ (a', y)) /
            ((∑ a' : 𝒜, p₁ (a', y)) * ∑ a' : 𝒜, p₂ (a', y)) := by
        field_simp [hpY1_pos.ne', hpY2_pos.ne']
      rw [hfrac, abs_div, abs_sub_comm (∑ a', p₂ (a', y)) (∑ a', p₁ (a', y)),
        abs_of_pos (mul_pos hpY1_pos hpY2_pos), ← Finset.sum_sub_distrib]
      calc |∑ a' : 𝒜, (p₁ (a', y) - p₂ (a', y))| /
            ((∑ a' : 𝒜, p₁ (a', y)) * ∑ a' : 𝒜, p₂ (a', y))
          ≤ (∑ a' : 𝒜, |p₁ (a', y) - p₂ (a', y)|) /
              ((∑ a' : 𝒜, p₁ (a', y)) * ∑ a' : 𝒜, p₂ (a', y)) :=
            div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _)
              (mul_nonneg hpY1_pos.le hpY2_pos.le)
        _ ≤ (∑ a' : 𝒜, |p₁ (a', y) - p₂ (a', y)|) / δ ^ 2 :=
            div_le_div_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
              (sq_pos_of_pos hδ)
              ((sq δ).trans_le (mul_le_mul hpY1_ge hpY2_ge hδ.le hpY1_pos.le))
    have hsub_le : |lam (aTrue, y) * (1 / p₁ (aTrue, y) - 1 / p₂ (aTrue, y)) -
          (∑ a : 𝒜, lam (a, y)) * (1 / (∑ a' : 𝒜, p₁ (a', y)) -
            1 / (∑ a' : 𝒜, p₂ (a', y)))| ≤
        |lam (aTrue, y)| * (|p₁ (aTrue, y) - p₂ (aTrue, y)| / δ ^ 2) +
          (∑ a : 𝒜, |lam (a, y)|) * ((∑ a : 𝒜, |p₁ (a, y) - p₂ (a, y)|) / δ ^ 2) := by
      calc |lam (aTrue, y) * (1 / p₁ (aTrue, y) - 1 / p₂ (aTrue, y)) -
              (∑ a : 𝒜, lam (a, y)) * (1 / (∑ a' : 𝒜, p₁ (a', y)) -
                1 / (∑ a' : 𝒜, p₂ (a', y)))|
          ≤ |lam (aTrue, y) * (1 / p₁ (aTrue, y) - 1 / p₂ (aTrue, y))| +
              |(∑ a : 𝒜, lam (a, y)) * (1 / (∑ a' : 𝒜, p₁ (a', y)) -
                1 / (∑ a' : 𝒜, p₂ (a', y)))| := abs_sub _ _
        _ = |lam (aTrue, y)| * |1 / p₁ (aTrue, y) - 1 / p₂ (aTrue, y)| +
              |∑ a : 𝒜, lam (a, y)| *
                |1 / (∑ a' : 𝒜, p₁ (a', y)) - 1 / (∑ a' : 𝒜, p₂ (a', y))| := by
            rw [abs_mul, abs_mul]
        _ ≤ |lam (aTrue, y)| * (|p₁ (aTrue, y) - p₂ (aTrue, y)| / δ ^ 2) +
              (∑ a : 𝒜, |lam (a, y)|) * ((∑ a : 𝒜, |p₁ (a, y) - p₂ (a, y)|) / δ ^ 2) :=
            add_le_add (mul_le_mul_of_nonneg_left hinv_a (abs_nonneg _))
              (mul_le_mul (Finset.abs_sum_le_sum_abs _ _) hinv_y (abs_nonneg _)
                (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
    exact (mul_le_mul_of_nonneg_left hsub_le hw_nn).trans
      ((mul_le_mul_of_nonneg_right hw_le (by positivity)).trans_eq (one_mul _))
  have hR_le : ∑ ay : 𝒜 × Fin 2, |lam ay| ≤ R := (mem_l1ClosedBall_iff R lam).mp hlam
  have hsum_ay_pair : ∑ ay : 𝒜 × Fin 2, |lam ay| = ∑ y : Fin 2, ∑ a : 𝒜, |lam (a, y)| := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hsum_diff_pair : ∑ ay : 𝒜 × Fin 2, |p₁ ay - p₂ ay| =
      ∑ y : Fin 2, ∑ a : 𝒜, |p₁ (a, y) - p₂ (a, y)| := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hpart1 : ∑ y : Fin 2, |lam (aTrue, y)| * (|p₁ (aTrue, y) - p₂ (aTrue, y)| / δ ^ 2) ≤
      (R / δ ^ 2) * ∑ y : Fin 2, |p₁ (aTrue, y) - p₂ (aTrue, y)| := by
    have h1 : ∑ y : Fin 2, |lam (aTrue, y)| ≤ R := by
      refine (Finset.sum_le_sum fun y _ ↦ ?_).trans (hsum_ay_pair ▸ hR_le)
      exact Finset.single_le_sum (fun a _ ↦ abs_nonneg (lam (a, y))) (Finset.mem_univ aTrue)
    have h2 : ∑ y : Fin 2, |lam (aTrue, y)| * (|p₁ (aTrue, y) - p₂ (aTrue, y)| / δ ^ 2) ≤
        ∑ y : Fin 2, |lam (aTrue, y)| *
          ((∑ y' : Fin 2, |p₁ (aTrue, y') - p₂ (aTrue, y')|) / δ ^ 2) :=
      Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (Finset.single_le_sum (f := fun y' : Fin 2 ↦ |p₁ (aTrue, y') - p₂ (aTrue, y')|)
          (fun y' _ ↦ abs_nonneg _) (Finset.mem_univ y)) (sq_nonneg δ))
        (abs_nonneg _)
    rw [← Finset.sum_mul] at h2
    calc ∑ y : Fin 2, |lam (aTrue, y)| * (|p₁ (aTrue, y) - p₂ (aTrue, y)| / δ ^ 2)
        ≤ (∑ y : Fin 2, |lam (aTrue, y)|) *
            ((∑ y' : Fin 2, |p₁ (aTrue, y') - p₂ (aTrue, y')|) / δ ^ 2) := h2
      _ ≤ R * ((∑ y' : Fin 2, |p₁ (aTrue, y') - p₂ (aTrue, y')|) / δ ^ 2) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (R / δ ^ 2) * ∑ y' : Fin 2, |p₁ (aTrue, y') - p₂ (aTrue, y')| := by ring
  have hpart2 : ∑ y : Fin 2, (∑ a : 𝒜, |lam (a, y)|) *
        ((∑ a : 𝒜, |p₁ (a, y) - p₂ (a, y)|) / δ ^ 2) ≤
      (R / δ ^ 2) * ∑ ay : 𝒜 × Fin 2, |p₁ ay - p₂ ay| := by
    have h2 : ∑ y : Fin 2, (∑ a : 𝒜, |lam (a, y)|) *
          ((∑ a : 𝒜, |p₁ (a, y) - p₂ (a, y)|) / δ ^ 2) ≤
        ∑ y : Fin 2, (∑ a : 𝒜, |lam (a, y)|) * ((∑ ay : 𝒜 × Fin 2, |p₁ ay - p₂ ay|) / δ ^ 2) := by
      refine Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_
        (sq_nonneg δ)) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      rw [hsum_diff_pair]
      exact Finset.single_le_sum (f := fun y' : Fin 2 ↦ ∑ a : 𝒜, |p₁ (a, y') - p₂ (a, y')|)
        (fun y' _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ y)
    rw [← Finset.sum_mul, ← hsum_ay_pair] at h2
    calc ∑ y : Fin 2, (∑ a : 𝒜, |lam (a, y)|) * ((∑ a : 𝒜, |p₁ (a, y) - p₂ (a, y)|) / δ ^ 2)
        ≤ (∑ ay : 𝒜 × Fin 2, |lam ay|) * ((∑ ay : 𝒜 × Fin 2, |p₁ ay - p₂ ay|) / δ ^ 2) := h2
      _ ≤ R * ((∑ ay : 𝒜 × Fin 2, |p₁ ay - p₂ ay|) / δ ^ 2) :=
          mul_le_mul_of_nonneg_right hR_le (by positivity)
      _ = (R / δ ^ 2) * ∑ ay : 𝒜 × Fin 2, |p₁ ay - p₂ ay| := by ring
  calc ∑ y : Fin 2, |(if y = 1 then rVal else 1 - rVal) *
          (lam (aTrue, y) / p₁ (aTrue, y) - (∑ a : 𝒜, lam (a, y)) / ∑ a' : 𝒜, p₁ (a', y)) -
        (if y = 1 then rVal else 1 - rVal) *
          (lam (aTrue, y) / p₂ (aTrue, y) - (∑ a : 𝒜, lam (a, y)) / ∑ a' : 𝒜, p₂ (a', y))|
      ≤ ∑ y : Fin 2, (|lam (aTrue, y)| * (|p₁ (aTrue, y) - p₂ (aTrue, y)| / δ ^ 2) +
          (∑ a : 𝒜, |lam (a, y)|) * ((∑ a : 𝒜, |p₁ (a, y) - p₂ (a, y)|) / δ ^ 2)) :=
        Finset.sum_le_sum fun y _ ↦ hterm y
    _ = (∑ y : Fin 2, |lam (aTrue, y)| * (|p₁ (aTrue, y) - p₂ (aTrue, y)| / δ ^ 2)) +
          ∑ y : Fin 2, (∑ a : 𝒜, |lam (a, y)|) * ((∑ a : 𝒜, |p₁ (a, y) - p₂ (a, y)|) / δ ^ 2) :=
        Finset.sum_add_distrib
    _ ≤ (R / δ ^ 2) * ∑ y : Fin 2, |p₁ (aTrue, y) - p₂ (aTrue, y)| +
          (R / δ ^ 2) * ∑ ay : 𝒜 × Fin 2, |p₁ ay - p₂ ay| := add_le_add hpart1 hpart2
    _ = (R / δ ^ 2) * (∑ y : Fin 2, |p₁ (aTrue, y) - p₂ (aTrue, y)| +
          ∑ ay : 𝒜 × Fin 2, |p₁ ay - p₂ ay|) := by ring

end FeatureRegularity

section Lemma2EmpiricalULLN

/-- Uniform law of large numbers (`lem:dualConsistency1`) for known-$A$ MSP features over
`(lam, pHatA) ∈ l1ClosedBall R × [δ, 1]^𝒜`, stated on `P_r.prod (Measure.infinitePi fun _ ↦ P)`
for an independent / sample-split base score estimator `rHat` on `(Ω_r, P_r)`. -/
theorem tendstoInMeasure_sSup_mspKnownA_empirical_sub_integral
    {Ω Ω_r 𝒳 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω_r] [MeasurableSpace 𝒳]
    [Fintype 𝒜] [DecidableEq 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsProbabilityMeasure P] (P_r : Measure Ω_r) [IsProbabilityMeasure P_r]
    {X : Ω → 𝒳} (hX : Measurable X) {A : Ω → 𝒜} (hA : Measurable A)
    {rHat : ℕ → Ω_r → 𝒳 → ℝ} (hrHat_meas : ∀ n, Measurable (Function.uncurry (rHat n)))
    (hrHat_mem : ∀ n ω_r x, rHat n ω_r x ∈ Icc 0 1)
    {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    TendstoInMeasure (P_r.prod (Measure.infinitePi fun _ : ℕ ↦ P))
      (fun n p ↦ sSup ((fun θ : (𝒜 → ℝ) × (𝒜 → ℝ) ↦
        |ProbabilityTheory.empiricalExpectation (fun i : Fin n ↦ p.2 i)
            (fun ω' ↦ dualSurrogate
              (∑ a : 𝒜, θ.1 a * mspEmpiricalFeatureKnownA θ.2 (A ω') a)
              (rHat n p.1 (X ω'))) -
          ∫ ω', dualSurrogate
              (∑ a : 𝒜, θ.1 a * mspEmpiricalFeatureKnownA θ.2 (A ω') a)
              (rHat n p.1 (X ω')) ∂P|) ''
        (l1ClosedBall R ×ˢ Set.univ.pi fun _ : 𝒜 ↦ Icc δ 1)))
      atTop (fun _ ↦ 0) := by
  let K : Set ((𝒜 → ℝ) × (𝒜 → ℝ)) := l1ClosedBall R ×ˢ Set.univ.pi fun _ : 𝒜 ↦ Icc δ 1
  have hK : IsCompact K := (l1ClosedBall_isCompact R).prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  let φ : (𝒜 → ℝ) × (𝒜 → ℝ) → 𝒜 → ℝ → ℝ := fun θ aTrue rVal ↦
    dualSurrogate (∑ a : 𝒜, θ.1 a * mspEmpiricalFeatureKnownA θ.2 aTrue a) rVal
  let B : ℝ := Real.log 2 + R / δ
  let L : ℝ := (Fintype.card 𝒜 : ℝ) / δ + R / δ ^ 2
  have hB_nn : 0 ≤ B := add_nonneg (Real.log_nonneg one_le_two) (div_nonneg hR hδ.le)
  have hB : ∀ θ ∈ K, ∀ a, ∀ r ∈ Icc 0 1, |φ θ a r| ≤ B := fun θ hθ a r hr ↦
    abs_dualSurrogate_mspKnownA_ball_le hθ.1 hδ hδ1 (fun a' ↦ hθ.2 a' (Set.mem_univ a')) a hr
  have hL_nn : 0 ≤ L := by positivity
  have hLip : ∀ θ₁ ∈ K, ∀ θ₂ ∈ K, ∀ a, ∀ r ∈ Icc 0 1, |φ θ₁ a r - φ θ₂ a r| ≤ L * dist θ₁ θ₂ := by
    intro θ₁ hθ₁ θ₂ hθ₂ aTrue r hr
    refine (abs_dualSurrogate_sub_le _ _ hr).trans ?_
    have hsplit : (∑ a : 𝒜, θ₁.1 a * mspEmpiricalFeatureKnownA θ₁.2 aTrue a) -
        (∑ a : 𝒜, θ₂.1 a * mspEmpiricalFeatureKnownA θ₂.2 aTrue a) =
        (∑ a : 𝒜, (θ₁.1 a - θ₂.1 a) * mspEmpiricalFeatureKnownA θ₁.2 aTrue a) +
          ((∑ a : 𝒜, θ₂.1 a * mspEmpiricalFeatureKnownA θ₁.2 aTrue a) -
            (∑ a : 𝒜, θ₂.1 a * mspEmpiricalFeatureKnownA θ₂.2 aTrue a)) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]; ring
    rw [hsplit]
    have hdist1 : ∀ a : 𝒜, |θ₁.1 a - θ₂.1 a| ≤ dist θ₁ θ₂ := fun a ↦
      calc |θ₁.1 a - θ₂.1 a| = dist (θ₁.1 a) (θ₂.1 a) := (Real.dist_eq _ _).symm
        _ ≤ dist θ₁.1 θ₂.1 := dist_le_pi_dist θ₁.1 θ₂.1 a
        _ ≤ dist θ₁ θ₂ := (le_max_left (dist θ₁.1 θ₂.1) (dist θ₁.2 θ₂.2)).trans_eq
            Prod.dist_eq.symm
    have hdist2 : ∀ a : 𝒜, |θ₁.2 a - θ₂.2 a| ≤ dist θ₁ θ₂ := fun a ↦
      calc |θ₁.2 a - θ₂.2 a| = dist (θ₁.2 a) (θ₂.2 a) := (Real.dist_eq _ _).symm
        _ ≤ dist θ₁.2 θ₂.2 := dist_le_pi_dist θ₁.2 θ₂.2 a
        _ ≤ dist θ₁ θ₂ := (le_max_right (dist θ₁.1 θ₂.1) (dist θ₁.2 θ₂.2)).trans_eq
            Prod.dist_eq.symm
    have h1 : |∑ a : 𝒜, (θ₁.1 a - θ₂.1 a) * mspEmpiricalFeatureKnownA θ₁.2 aTrue a| ≤
        ((Fintype.card 𝒜 : ℝ) / δ) * dist θ₁ θ₂ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ a : 𝒜, |(θ₁.1 a - θ₂.1 a) * mspEmpiricalFeatureKnownA θ₁.2 aTrue a|
          = ∑ a : 𝒜, |θ₁.1 a - θ₂.1 a| * |mspEmpiricalFeatureKnownA θ₁.2 aTrue a| := by
            simp_rw [abs_mul]
        _ ≤ ∑ _a : 𝒜, dist θ₁ θ₂ * (1 / δ) := Finset.sum_le_sum fun a _ ↦
            mul_le_mul (hdist1 a)
              (abs_mspEmpiricalFeatureKnownA_le_inv hδ hδ1 (fun a' ↦ hθ₁.2 a' (Set.mem_univ a'))
                aTrue a) (abs_nonneg _) dist_nonneg
        _ = ((Fintype.card 𝒜 : ℝ) / δ) * dist θ₁ θ₂ := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    have h2 : |(∑ a : 𝒜, θ₂.1 a * mspEmpiricalFeatureKnownA θ₁.2 aTrue a) -
        (∑ a : 𝒜, θ₂.1 a * mspEmpiricalFeatureKnownA θ₂.2 aTrue a)| ≤
        (R / δ ^ 2) * dist θ₁ θ₂ :=
      (abs_sum_mul_mspEmpiricalFeatureKnownA_sub_le hδ hθ₂.1
        (fun a' ↦ (hθ₁.2 a' (Set.mem_univ a')).1) (fun a' ↦ (hθ₂.2 a' (Set.mem_univ a')).1)
        aTrue).trans (mul_le_mul_of_nonneg_left (hdist2 aTrue) (by positivity))
    exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by dsimp [L]; ring))
  have hcont_r : ∀ θ ∈ K, ∀ a, ContinuousOn (φ θ a) (Icc 0 1) := fun θ _ a ↦
    continuousOn_dualSurrogate.comp (continuous_const.prodMk continuous_id).continuousOn
      fun r hr ↦ ⟨trivial, hr⟩
  exact compact_grid_ulln_tendstoInMeasure hK φ hB_nn hB hL_nn hLip hcont_r P P_r hX hA
    hrHat_meas hrHat_mem

/-- Empirical uniform convergence (`lem:dualConsistency1`) for known-$A$ MSP evaluated at any
truncated group probability estimator `pHatA n p ∈ [δ, 1]^𝒜` under
`P_r.prod (Measure.infinitePi fun _ ↦ P)` for an independent / sample-split `rHat` on
`(Ω_r, P_r)`. -/
theorem tendstoInMeasure_sSup_mspKnownA_empirical_sub_integral_of_est
    {Ω Ω_r 𝒳 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω_r] [MeasurableSpace 𝒳]
    [Fintype 𝒜] [DecidableEq 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsProbabilityMeasure P] (P_r : Measure Ω_r) [IsProbabilityMeasure P_r]
    {X : Ω → 𝒳} (hX : Measurable X) {A : Ω → 𝒜} (hA : Measurable A)
    {rHat : ℕ → Ω_r → 𝒳 → ℝ} (hrHat_meas : ∀ n, Measurable (Function.uncurry (rHat n)))
    (hrHat_mem : ∀ n ω_r x, rHat n ω_r x ∈ Icc 0 1)
    {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {pHatA : ℕ → Ω_r × (ℕ → Ω) → 𝒜 → ℝ} (hpHatA_mem : ∀ n p a, pHatA n p a ∈ Icc δ 1) :
    TendstoInMeasure (P_r.prod (Measure.infinitePi fun _ : ℕ ↦ P))
      (fun n p ↦ sSup ((fun lam : 𝒜 → ℝ ↦
        |ProbabilityTheory.empiricalExpectation (fun i : Fin n ↦ p.2 i)
            (fun ω' ↦ dualSurrogate
              (∑ a : 𝒜, lam a * mspEmpiricalFeatureKnownA (pHatA n p) (A ω') a)
              (rHat n p.1 (X ω'))) -
          ∫ ω', dualSurrogate
              (∑ a : 𝒜, lam a * mspEmpiricalFeatureKnownA (pHatA n p) (A ω') a)
              (rHat n p.1 (X ω')) ∂P|) '' l1ClosedBall R))
      atTop (fun _ ↦ 0) := by
  have hmain := tendstoInMeasure_sSup_mspKnownA_empirical_sub_integral P P_r hX hA hrHat_meas
    hrHat_mem hR hδ hδ1
  refine tendstoInMeasure_zero_of_nonneg_le _ (fun n p ↦ ?_) (fun n p ↦ ?_) hmain
  · refine Real.sSup_nonneg ?_
    rintro _ ⟨lam, _, rfl⟩
    exact abs_nonneg _
  · refine csSup_le ⟨_, ⟨0, zero_mem_l1ClosedBall hR, rfl⟩⟩ ?_
    rintro _ ⟨lam, hlam, rfl⟩
    have hmem : (lam, pHatA n p) ∈ l1ClosedBall R ×ˢ Set.univ.pi fun _ : 𝒜 ↦ Icc δ 1 :=
      ⟨hlam, fun a _ ↦ hpHatA_mem n p a⟩
    refine le_csSup ⟨2 * (Real.log 2 + R / δ), ?_⟩ ⟨(lam, pHatA n p), hmem, rfl⟩
    rintro _ ⟨⟨lam', pHat'⟩, ⟨hlam', hpHat'⟩, rfl⟩
    exact abs_empiricalExpectation_dualSurrogate_mspKnownA_le P hX hA
      ((hrHat_meas n).comp (measurable_const.prodMk measurable_id)) (hrHat_mem n p.1)
      hR hδ hδ1 hlam' (fun a ↦ hpHat' a (Set.mem_univ a)) n p.2

/-- Uniform law of large numbers (`lem:dualConsistency1`) for known-$A$ GEO features over
`(lam, pHatAY) ∈ l1ClosedBall R × [δ, 1]^(𝒜 × Fin 2)`, stated on
`P_r.prod (Measure.infinitePi fun _ ↦ P)` for an independent / sample-split base score estimator
`rHat` on `(Ω_r, P_r)`. -/
theorem tendstoInMeasure_sSup_geoKnownA_empirical_sub_integral
    {Ω Ω_r 𝒳 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω_r] [MeasurableSpace 𝒳]
    [Fintype 𝒜] [DecidableEq 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsProbabilityMeasure P] (P_r : Measure Ω_r) [IsProbabilityMeasure P_r]
    {X : Ω → 𝒳} (hX : Measurable X) {A : Ω → 𝒜} (hA : Measurable A)
    {rHat : ℕ → Ω_r → 𝒳 → ℝ} (hrHat_meas : ∀ n, Measurable (Function.uncurry (rHat n)))
    (hrHat_mem : ∀ n ω_r x, rHat n ω_r x ∈ Icc 0 1)
    {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ) :
    TendstoInMeasure (P_r.prod (Measure.infinitePi fun _ : ℕ ↦ P))
      (fun n p ↦ sSup ((fun θ : (𝒜 × Fin 2 → ℝ) × (𝒜 × Fin 2 → ℝ) ↦
        |ProbabilityTheory.empiricalExpectation (fun i : Fin n ↦ p.2 i)
            (fun ω' ↦ dualSurrogate
              (∑ ay : 𝒜 × Fin 2, θ.1 ay * geoEmpiricalFeatureKnownA
                (fun y ↦ ∑ a : 𝒜, θ.2 (a, y))
                (fun a y ↦ θ.2 (a, y) / ∑ a' : 𝒜, θ.2 (a', y))
                (A ω') (rHat n p.1 (X ω')) ay)
              (rHat n p.1 (X ω'))) -
          ∫ ω', dualSurrogate
              (∑ ay : 𝒜 × Fin 2, θ.1 ay * geoEmpiricalFeatureKnownA
                (fun y ↦ ∑ a : 𝒜, θ.2 (a, y))
                (fun a y ↦ θ.2 (a, y) / ∑ a' : 𝒜, θ.2 (a', y))
                (A ω') (rHat n p.1 (X ω')) ay)
              (rHat n p.1 (X ω')) ∂P|) ''
        (l1ClosedBall R ×ˢ Set.univ.pi fun _ : 𝒜 × Fin 2 ↦ Icc δ 1)))
      atTop (fun _ ↦ 0) := by
  let K : Set ((𝒜 × Fin 2 → ℝ) × (𝒜 × Fin 2 → ℝ)) :=
    l1ClosedBall R ×ˢ Set.univ.pi fun _ : 𝒜 × Fin 2 ↦ Icc δ 1
  have hK : IsCompact K := (l1ClosedBall_isCompact R).prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  let φ : (𝒜 × Fin 2 → ℝ) × (𝒜 × Fin 2 → ℝ) → 𝒜 → ℝ → ℝ := fun θ aTrue rVal ↦
    dualSurrogate (∑ ay : 𝒜 × Fin 2, θ.1 ay * geoEmpiricalFeatureKnownA
      (fun y ↦ ∑ a : 𝒜, θ.2 (a, y))
      (fun a y ↦ θ.2 (a, y) / ∑ a' : 𝒜, θ.2 (a', y)) aTrue rVal ay) rVal
  let B : ℝ := Real.log 2 + R / δ
  let L : ℝ := (2 * (Fintype.card 𝒜 : ℝ)) / δ + (R / δ ^ 2) * (2 + 2 * (Fintype.card 𝒜 : ℝ))
  have hB_nn : 0 ≤ B := add_nonneg (Real.log_nonneg one_le_two) (div_nonneg hR hδ.le)
  have hB : ∀ θ ∈ K, ∀ a, ∀ r ∈ Icc 0 1, |φ θ a r| ≤ B := fun θ hθ a r hr ↦
    abs_dualSurrogate_geoKnownA_ball_le hθ.1 hδ (fun a' y ↦ hθ.2 (a', y) (Set.mem_univ _)) a hr
  have hL_nn : 0 ≤ L := by positivity
  have hLip : ∀ θ₁ ∈ K, ∀ θ₂ ∈ K, ∀ a, ∀ r ∈ Icc 0 1, |φ θ₁ a r - φ θ₂ a r| ≤ L * dist θ₁ θ₂ := by
    intro θ₁ hθ₁ θ₂ hθ₂ aTrue r hr
    refine (abs_dualSurrogate_sub_le _ _ hr).trans ?_
    let f₁ := geoEmpiricalFeatureKnownA (fun y ↦ ∑ a : 𝒜, θ₁.2 (a, y))
      (fun a y ↦ θ₁.2 (a, y) / ∑ a' : 𝒜, θ₁.2 (a', y)) aTrue r
    let f₂ := geoEmpiricalFeatureKnownA (fun y ↦ ∑ a : 𝒜, θ₂.2 (a, y))
      (fun a y ↦ θ₂.2 (a, y) / ∑ a' : 𝒜, θ₂.2 (a', y)) aTrue r
    have hsplit : (∑ ay : 𝒜 × Fin 2, θ₁.1 ay * f₁ ay) - (∑ ay : 𝒜 × Fin 2, θ₂.1 ay * f₂ ay) =
        (∑ ay : 𝒜 × Fin 2, (θ₁.1 ay - θ₂.1 ay) * f₁ ay) +
          ((∑ ay : 𝒜 × Fin 2, θ₂.1 ay * f₁ ay) - (∑ ay : 𝒜 × Fin 2, θ₂.1 ay * f₂ ay)) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]; ring
    rw [hsplit]
    have hdist1 : ∀ ay : 𝒜 × Fin 2, |θ₁.1 ay - θ₂.1 ay| ≤ dist θ₁ θ₂ := fun ay ↦
      calc |θ₁.1 ay - θ₂.1 ay| = dist (θ₁.1 ay) (θ₂.1 ay) := (Real.dist_eq _ _).symm
        _ ≤ dist θ₁.1 θ₂.1 := dist_le_pi_dist θ₁.1 θ₂.1 ay
        _ ≤ dist θ₁ θ₂ := (le_max_left (dist θ₁.1 θ₂.1) (dist θ₁.2 θ₂.2)).trans_eq
            Prod.dist_eq.symm
    have hdist2 : ∀ ay : 𝒜 × Fin 2, |θ₁.2 ay - θ₂.2 ay| ≤ dist θ₁ θ₂ := fun ay ↦
      calc |θ₁.2 ay - θ₂.2 ay| = dist (θ₁.2 ay) (θ₂.2 ay) := (Real.dist_eq _ _).symm
        _ ≤ dist θ₁.2 θ₂.2 := dist_le_pi_dist θ₁.2 θ₂.2 ay
        _ ≤ dist θ₁ θ₂ := (le_max_right (dist θ₁.1 θ₂.1) (dist θ₁.2 θ₂.2)).trans_eq
            Prod.dist_eq.symm
    have h1 : |∑ ay : 𝒜 × Fin 2, (θ₁.1 ay - θ₂.1 ay) * f₁ ay| ≤
        ((2 * (Fintype.card 𝒜 : ℝ)) / δ) * dist θ₁ θ₂ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ ay : 𝒜 × Fin 2, |(θ₁.1 ay - θ₂.1 ay) * f₁ ay|
          = ∑ ay : 𝒜 × Fin 2, |θ₁.1 ay - θ₂.1 ay| * |f₁ ay| := by simp_rw [abs_mul]
        _ ≤ ∑ _ay : 𝒜 × Fin 2, dist θ₁ θ₂ * (1 / δ) := Finset.sum_le_sum fun ay _ ↦
            mul_le_mul (hdist1 ay) (abs_geoEmpiricalFeatureKnownA_le_inv hδ
              (fun a' y ↦ hθ₁.2 (a', y) (Set.mem_univ _)) aTrue hr ay) (abs_nonneg _) dist_nonneg
        _ = (Fintype.card (𝒜 × Fin 2) : ℝ) * (dist θ₁ θ₂ * (1 / δ)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = ((2 * (Fintype.card 𝒜 : ℝ)) / δ) * dist θ₁ θ₂ := by
            rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]; ring
    have h2 : |(∑ ay : 𝒜 × Fin 2, θ₂.1 ay * f₁ ay) - (∑ ay : 𝒜 × Fin 2, θ₂.1 ay * f₂ ay)| ≤
        ((R / δ ^ 2) * (2 + 2 * (Fintype.card 𝒜 : ℝ))) * dist θ₁ θ₂ := by
      have hb := abs_sum_mul_geoEmpiricalFeatureKnownA_sub_le hδ hθ₂.1
        (fun ay ↦ (hθ₁.2 ay (Set.mem_univ ay)).1)
        (fun ay ↦ (hθ₂.2 ay (Set.mem_univ ay)).1) aTrue hr
      have hsum_y : ∑ y : Fin 2, |θ₁.2 (aTrue, y) - θ₂.2 (aTrue, y)| ≤ 2 * dist θ₁ θ₂ := by
        calc ∑ y : Fin 2, |θ₁.2 (aTrue, y) - θ₂.2 (aTrue, y)|
            ≤ ∑ _y : Fin 2, dist θ₁ θ₂ := Finset.sum_le_sum fun y _ ↦ hdist2 (aTrue, y)
          _ = 2 * dist θ₁ θ₂ := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
      have hsum_ay : ∑ ay : 𝒜 × Fin 2, |θ₁.2 ay - θ₂.2 ay| ≤
          (2 * (Fintype.card 𝒜 : ℝ)) * dist θ₁ θ₂ := by
        calc ∑ ay : 𝒜 × Fin 2, |θ₁.2 ay - θ₂.2 ay|
            ≤ ∑ _ay : 𝒜 × Fin 2, dist θ₁ θ₂ := Finset.sum_le_sum fun ay _ ↦ hdist2 ay
          _ = (Fintype.card (𝒜 × Fin 2) : ℝ) * dist θ₁ θ₂ := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ = (2 * (Fintype.card 𝒜 : ℝ)) * dist θ₁ θ₂ := by
              rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]; ring
      calc |(∑ ay : 𝒜 × Fin 2, θ₂.1 ay * f₁ ay) - (∑ ay : 𝒜 × Fin 2, θ₂.1 ay * f₂ ay)|
          ≤ (R / δ ^ 2) * (∑ y : Fin 2, |θ₁.2 (aTrue, y) - θ₂.2 (aTrue, y)| +
              ∑ ay : 𝒜 × Fin 2, |θ₁.2 ay - θ₂.2 ay|) := hb
        _ ≤ (R / δ ^ 2) * (2 * dist θ₁ θ₂ + (2 * (Fintype.card 𝒜 : ℝ)) * dist θ₁ θ₂) :=
            mul_le_mul_of_nonneg_left (add_le_add hsum_y hsum_ay) (by positivity)
        _ = ((R / δ ^ 2) * (2 + 2 * (Fintype.card 𝒜 : ℝ))) * dist θ₁ θ₂ := by ring
    exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by dsimp [L]; ring))
  have hcont_r : ∀ θ ∈ K, ∀ a, ContinuousOn (φ θ a) (Icc 0 1) := by
    intro θ hθ aTrue
    have heq_lin : EqOn (fun rVal : ℝ ↦ ∑ ay : 𝒜 × Fin 2, θ.1 ay * geoEmpiricalFeatureKnownA
          (fun y ↦ ∑ a : 𝒜, θ.2 (a, y))
          (fun a y ↦ θ.2 (a, y) / ∑ a' : 𝒜, θ.2 (a', y)) aTrue rVal ay)
        (fun rVal : ℝ ↦ ∑ y : Fin 2, (if y = 1 then rVal else 1 - rVal) *
          (θ.1 (aTrue, y) / θ.2 (aTrue, y) - (∑ a : 𝒜, θ.1 (a, y)) / ∑ a' : 𝒜, θ.2 (a', y)))
        (Icc 0 1) := fun rVal _ ↦
      sum_mul_geoEmpiricalFeatureKnownA_eq_inv hδ (fun ay ↦ (hθ.2 ay (Set.mem_univ ay)).1)
        θ.1 aTrue rVal
    have hcont_lin : Continuous (fun rVal : ℝ ↦ ∑ y : Fin 2, (if y = 1 then rVal else 1 - rVal) *
        (θ.1 (aTrue, y) / θ.2 (aTrue, y) - (∑ a : 𝒜, θ.1 (a, y)) / ∑ a' : 𝒜, θ.2 (a', y))) := by
      refine continuous_finsetSum Finset.univ fun y _ ↦ Continuous.mul ?_ continuous_const
      split_ifs
      · exact continuous_id
      · exact continuous_const.sub continuous_id
    have hcont_arg : ContinuousOn (fun rVal : ℝ ↦ ∑ ay : 𝒜 × Fin 2, θ.1 ay *
        geoEmpiricalFeatureKnownA (fun y ↦ ∑ a : 𝒜, θ.2 (a, y))
          (fun a y ↦ θ.2 (a, y) / ∑ a' : 𝒜, θ.2 (a', y)) aTrue rVal ay) (Icc 0 1) :=
      hcont_lin.continuousOn.congr heq_lin
    exact continuousOn_dualSurrogate.comp (hcont_arg.prodMk continuousOn_id)
      fun r hr ↦ ⟨trivial, hr⟩
  exact compact_grid_ulln_tendstoInMeasure hK φ hB_nn hB hL_nn hLip hcont_r P P_r hX hA
    hrHat_meas hrHat_mem

/-- Empirical uniform convergence (`lem:dualConsistency1`) for known-$A$ GEO evaluated at any
truncated joint probability estimator `pHatAY n p ∈ [δ, 1]^(𝒜 × Fin 2)` under
`P_r.prod (Measure.infinitePi fun _ ↦ P)` for an independent / sample-split `rHat` on
`(Ω_r, P_r)`. -/
theorem tendstoInMeasure_sSup_geoKnownA_empirical_sub_integral_of_est
    {Ω Ω_r 𝒳 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω_r] [MeasurableSpace 𝒳]
    [Fintype 𝒜] [DecidableEq 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsProbabilityMeasure P] (P_r : Measure Ω_r) [IsProbabilityMeasure P_r]
    {X : Ω → 𝒳} (hX : Measurable X) {A : Ω → 𝒜} (hA : Measurable A)
    {rHat : ℕ → Ω_r → 𝒳 → ℝ} (hrHat_meas : ∀ n, Measurable (Function.uncurry (rHat n)))
    (hrHat_mem : ∀ n ω_r x, rHat n ω_r x ∈ Icc 0 1)
    {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ)
    {pHatAY : ℕ → Ω_r × (ℕ → Ω) → 𝒜 → Fin 2 → ℝ}
    (hpHatAY_mem : ∀ n p a y, pHatAY n p a y ∈ Icc δ 1) :
    TendstoInMeasure (P_r.prod (Measure.infinitePi fun _ : ℕ ↦ P))
      (fun n p ↦ sSup ((fun lam : 𝒜 × Fin 2 → ℝ ↦
        |ProbabilityTheory.empiricalExpectation (fun i : Fin n ↦ p.2 i)
            (fun ω' ↦ dualSurrogate
              (∑ ay : 𝒜 × Fin 2, lam ay * geoEmpiricalFeatureKnownA
                (fun y ↦ ∑ a : 𝒜, pHatAY n p a y)
                (fun a y ↦ pHatAY n p a y / ∑ a' : 𝒜, pHatAY n p a' y)
                (A ω') (rHat n p.1 (X ω')) ay)
              (rHat n p.1 (X ω'))) -
          ∫ ω', dualSurrogate
              (∑ ay : 𝒜 × Fin 2, lam ay * geoEmpiricalFeatureKnownA
                (fun y ↦ ∑ a : 𝒜, pHatAY n p a y)
                (fun a y ↦ pHatAY n p a y / ∑ a' : 𝒜, pHatAY n p a' y)
                (A ω') (rHat n p.1 (X ω')) ay)
              (rHat n p.1 (X ω')) ∂P|) '' l1ClosedBall R))
      atTop (fun _ ↦ 0) := by
  have hmain := tendstoInMeasure_sSup_geoKnownA_empirical_sub_integral P P_r hX hA hrHat_meas
    hrHat_mem hR hδ
  refine tendstoInMeasure_zero_of_nonneg_le _ (fun n p ↦ ?_) (fun n p ↦ ?_) hmain
  · refine Real.sSup_nonneg ?_
    rintro _ ⟨lam, _, rfl⟩
    exact abs_nonneg _
  · refine csSup_le ⟨_, ⟨0, zero_mem_l1ClosedBall hR, rfl⟩⟩ ?_
    rintro _ ⟨lam, hlam, rfl⟩
    let pFlat : 𝒜 × Fin 2 → ℝ := fun ay ↦ pHatAY n p ay.1 ay.2
    have hmem : (lam, pFlat) ∈ l1ClosedBall R ×ˢ Set.univ.pi fun _ : 𝒜 × Fin 2 ↦ Icc δ 1 :=
      ⟨hlam, fun ay _ ↦ hpHatAY_mem n p ay.1 ay.2⟩
    refine le_csSup ⟨2 * (Real.log 2 + R / δ), ?_⟩ ⟨(lam, pFlat), hmem, rfl⟩
    rintro _ ⟨⟨lam', pHat'⟩, ⟨hlam', hpHat'⟩, rfl⟩
    exact abs_empiricalExpectation_dualSurrogate_geoKnownA_le P hX hA
      ((hrHat_meas n).comp (measurable_const.prodMk measurable_id)) (hrHat_mem n p.1)
      hR hδ hlam' (fun ay ↦ hpHat' ay (Set.mem_univ ay)) n p.2

end Lemma2EmpiricalULLN

end Papers.arxiv_1906_00066

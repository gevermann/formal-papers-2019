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

public import Papers.arxiv_1906_00066.UniformULLN
public import PaperLib.Probability.MonteCarlo.Ergodicity

/-!
# Probability-Estimation and Score-Estimation Error Bounds (`lem:dualConsistency2`–`3`)

This module formalizes asymptotic probability-estimation (`lem:dualConsistency2`, Lemma 12) and
score-estimation (`lem:dualConsistency3`, Lemma 11) error bounds from `20-1143.tex` Section 5.2
over compact $\ell_1$ balls `l1ClosedBall R` for both MSP and GEO dual objectives.

- **Estimated-probability error (`lem:dualConsistency2`)**: proved via the envelope Lipschitz
  bound (`abs_dualSurrogate_sub_le`), $1/\delta^2$-Lipschitzness of reciprocals, and known-$A$
  feature algebra, with convergence in measure over `P_r.prod (Measure.infinitePi fun _ ↦ P)` for
  an independent pre-trained or sample-split `rHat` on `(Ω_r, P_r)`.
- **Repaired score-estimation error (`lem:dualConsistency3`)**: proved using the joint total
  variation distance `MeasureTheory.tvDist` between `(A, rHat n (X))` and `(A, r (X))` via
  `ProbabilityTheory.abs_integral_sub_integral_le_mul_tvDist` (repairing `ass:rhatTV`, which in the
  source uses only marginal total variation of `rHat(X)`), lifted to
  `P_r.prod (Measure.infinitePi fun _ ↦ P)`.

## Main declarations

- `Papers.arxiv_1906_00066.abs_integral_mspKnownA_sub_le`,
  `Papers.arxiv_1906_00066.tendstoInMeasure_sSup_mspKnownA_integral_est_sub_true`,
  `Papers.arxiv_1906_00066.abs_integral_geoKnownA_sub_le`,
  `Papers.arxiv_1906_00066.abs_integral_geoKnownA_sub_true_le`,
  `Papers.arxiv_1906_00066.tendstoInMeasure_sSup_geoKnownA_integral_est_sub_true`:
  Lemma `lem:dualConsistency2` for MSP and GEO.
- `Papers.arxiv_1906_00066.abs_integral_mspKnownA_rHat_sub_r_le`,
  `Papers.arxiv_1906_00066.tendstoInMeasure_sSup_mspKnownA_rHat_sub_r`,
  `Papers.arxiv_1906_00066.abs_integral_geoKnownA_rHat_sub_r_le`,
  `Papers.arxiv_1906_00066.abs_integral_geoKnownA_true_rHat_sub_r_le`,
  `Papers.arxiv_1906_00066.tendstoInMeasure_sSup_geoKnownA_rHat_sub_r`:
  repaired Lemma `lem:dualConsistency3` under joint total variation convergence.

## Source correspondence

Corresponds to the asymptotic counterpart of `arXiv:1906.00066v3` (`20-1143.tex` Section 5.2
Lemmas 11–12 and Appendix; see `DualConsistencyFiniteSample.lean` for finite-sample bounds).

## Formalization notes

Uses joint `(A, r)` total variation (`20-1143.tex` Assumption 4 conditions on `A = a`) and an
independent `(Ω_r, P_r)` space for `rHat`; see `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1906_00066

open Filter MeasureTheory Real Set
open scoped Topology ENNReal

section EstimatedProbabilityError

/-- Pointwise expectation difference bound (`lem:dualConsistency2`) for known-$A$ MSP features. -/
theorem abs_integral_mspKnownA_sub_le {Ω 𝒳 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [Fintype 𝒜] [DecidableEq 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → 𝒳} (hX : Measurable X)
    {A : Ω → 𝒜} (hA : Measurable A) {rEst : 𝒳 → ℝ} (hrEst_meas : Measurable rEst)
    (hrEst_mem : ∀ x, rEst x ∈ Icc 0 1) {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {lam : 𝒜 → ℝ} (hlam : lam ∈ l1ClosedBall R) {p₁ p₂ : 𝒜 → ℝ}
    (hp₁ : ∀ a, p₁ a ∈ Icc δ 1) (hp₂ : ∀ a, p₂ a ∈ Icc δ 1) :
    |(∫ ω, dualSurrogate (∑ a : 𝒜, lam a * mspEmpiricalFeatureKnownA p₁ (A ω) a)
          (rEst (X ω)) ∂P) -
        (∫ ω, dualSurrogate (∑ a : 𝒜, lam a * mspEmpiricalFeatureKnownA p₂ (A ω) a)
          (rEst (X ω)) ∂P)| ≤
      (R / δ ^ 2) * ∑ a : 𝒜, |p₁ a - p₂ a| := by
  have hm1 := measurable_dualSurrogate_mspKnownA hX hA lam p₁ hrEst_meas hrEst_mem
  have hm2 := measurable_dualSurrogate_mspKnownA hX hA lam p₂ hrEst_meas hrEst_mem
  have hint1 : Integrable (fun ω ↦ dualSurrogate
      (∑ a : 𝒜, lam a * mspEmpiricalFeatureKnownA p₁ (A ω) a) (rEst (X ω))) P :=
    Integrable.of_bound hm1.aestronglyMeasurable (Real.log 2 + R / δ)
      (ae_of_all P fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact abs_dualSurrogate_mspKnownA_ball_le hlam hδ hδ1 hp₁ (A ω) (hrEst_mem (X ω)))
  have hint2 : Integrable (fun ω ↦ dualSurrogate
      (∑ a : 𝒜, lam a * mspEmpiricalFeatureKnownA p₂ (A ω) a) (rEst (X ω))) P :=
    Integrable.of_bound hm2.aestronglyMeasurable (Real.log 2 + R / δ)
      (ae_of_all P fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact abs_dualSurrogate_mspKnownA_ball_le hlam hδ hδ1 hp₂ (A ω) (hrEst_mem (X ω)))
  rw [← integral_sub hint1 hint2]
  have hpt : ∀ ω, |dualSurrogate (∑ a : 𝒜, lam a * mspEmpiricalFeatureKnownA p₁ (A ω) a)
        (rEst (X ω)) -
      dualSurrogate (∑ a : 𝒜, lam a * mspEmpiricalFeatureKnownA p₂ (A ω) a) (rEst (X ω))| ≤
      (R / δ ^ 2) * ∑ a : 𝒜, |p₁ a - p₂ a| := fun ω ↦ by
    refine (abs_dualSurrogate_sub_le _ _ (hrEst_mem (X ω))).trans ?_
    refine (abs_sum_mul_mspEmpiricalFeatureKnownA_sub_le hδ hlam (fun a ↦ (hp₁ a).1)
      (fun a ↦ (hp₂ a).1) (A ω)).trans ?_
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun a _ ↦ abs_nonneg (p₁ a - p₂ a)) (Finset.mem_univ (A ω)))
      (div_nonneg hR (sq_nonneg δ))
  calc |∫ ω, _ ∂P| ≤ ∫ ω, |_| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ _ω : Ω, (R / δ ^ 2) * ∑ a : 𝒜, |p₁ a - p₂ a| ∂P :=
        integral_mono (hint1.sub hint2).abs (integrable_const _) hpt
    _ = (R / δ ^ 2) * ∑ a : 𝒜, |p₁ a - p₂ a| := by simp

/-- Uniform convergence of the estimated-$p_A$ error (`lem:dualConsistency2`) for known-$A$ MSP
over `l1ClosedBall R` under `P_r.prod (Measure.infinitePi fun _ ↦ P)` with pre-trained or
sample-split `rHat` on `(Ω_r, P_r)`. -/
theorem tendstoInMeasure_sSup_mspKnownA_integral_est_sub_true
    {Ω Ω_r 𝒳 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω_r] [MeasurableSpace 𝒳]
    [Fintype 𝒜] [DecidableEq 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsProbabilityMeasure P] (P_r : Measure Ω_r)
    {X : Ω → 𝒳} (hX : Measurable X) {A : Ω → 𝒜} (hA : Measurable A)
    {rHat : ℕ → Ω_r → 𝒳 → ℝ} (hrHat_meas : ∀ n ω_r, Measurable (rHat n ω_r))
    (hrHat_mem : ∀ n ω_r x, rHat n ω_r x ∈ Icc 0 1)
    {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {pHatA : ℕ → Ω_r × (ℕ → Ω) → 𝒜 → ℝ} (hpHatA_mem : ∀ n p a, pHatA n p a ∈ Icc δ 1)
    (hA_ge : ∀ a : 𝒜, δ ≤ P.real {ω | A ω = a})
    (hpHatA_tendsto : ∀ a : 𝒜, TendstoInMeasure (P_r.prod (Measure.infinitePi fun _ : ℕ ↦ P))
      (fun n p ↦ pHatA n p a) atTop (fun _ ↦ P.real {ω | A ω = a})) :
    TendstoInMeasure (P_r.prod (Measure.infinitePi fun _ : ℕ ↦ P))
      (fun n p ↦ sSup ((fun lam : 𝒜 → ℝ ↦
        |(∫ ω', dualSurrogate
              (∑ a : 𝒜, lam a * mspEmpiricalFeatureKnownA (pHatA n p) (A ω') a)
              (rHat n p.1 (X ω')) ∂P) -
          (∫ ω', dualSurrogate
              (∑ a : 𝒜, lam a * mspEmpiricalFeatureKnownA
                (fun a' ↦ P.real {ω | A ω = a'}) (A ω') a)
              (rHat n p.1 (X ω')) ∂P)|) '' l1ClosedBall R))
      atTop (fun _ ↦ 0) := by
  have hpTrue : ∀ a : 𝒜, P.real {ω | A ω = a} ∈ Icc δ 1 := fun a ↦
    ⟨hA_ge a, (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩
  have hbound : ∀ (n : ℕ) (p : Ω_r × (ℕ → Ω)), 0 ≤ sSup ((fun lam : 𝒜 → ℝ ↦
      |(∫ ω', dualSurrogate (∑ a : 𝒜, lam a * mspEmpiricalFeatureKnownA (pHatA n p) (A ω') a)
          (rHat n p.1 (X ω')) ∂P) -
        (∫ ω', dualSurrogate (∑ a : 𝒜, lam a * mspEmpiricalFeatureKnownA
          (fun a' ↦ P.real {ω | A ω = a'}) (A ω') a)
          (rHat n p.1 (X ω')) ∂P)|) '' l1ClosedBall R) := fun n p ↦ by
    refine Real.sSup_nonneg ?_; rintro _ ⟨lam, _, rfl⟩; exact abs_nonneg _
  have hle : ∀ (n : ℕ) (p : Ω_r × (ℕ → Ω)), sSup ((fun lam : 𝒜 → ℝ ↦
      |(∫ ω', dualSurrogate (∑ a : 𝒜, lam a * mspEmpiricalFeatureKnownA (pHatA n p) (A ω') a)
          (rHat n p.1 (X ω')) ∂P) -
        (∫ ω', dualSurrogate (∑ a : 𝒜, lam a * mspEmpiricalFeatureKnownA
          (fun a' ↦ P.real {ω | A ω = a'}) (A ω') a)
          (rHat n p.1 (X ω')) ∂P)|) '' l1ClosedBall R) ≤
      (R / δ ^ 2) * ∑ a : 𝒜, |pHatA n p a - P.real {ω | A ω = a}| := fun n p ↦ by
    refine csSup_le ⟨_, ⟨0, zero_mem_l1ClosedBall hR, rfl⟩⟩ ?_
    rintro _ ⟨lam, hlam, rfl⟩
    exact abs_integral_mspKnownA_sub_le P hX hA (hrHat_meas n p.1) (hrHat_mem n p.1) hR hδ hδ1
      hlam (hpHatA_mem n p) hpTrue
  have hsum_t : TendstoInMeasure (P_r.prod (Measure.infinitePi fun _ : ℕ ↦ P))
      (fun n p ↦ ∑ a : 𝒜, |pHatA n p a - P.real {ω | A ω = a}|) atTop (fun _ ↦ 0) :=
    tendstoInMeasure_zero_sum_abs_sub _ (fun a n p ↦ pHatA n p a)
      (fun a ↦ P.real {ω | A ω = a}) hpHatA_tendsto
  exact tendstoInMeasure_zero_of_nonneg_le _ hbound hle
    (tendstoInMeasure_zero_const_mul _ (div_nonneg hR (sq_nonneg δ)) hsum_t)

/-- Pointwise expectation difference bound (`lem:dualConsistency2`) for known-$A$ GEO features. -/
theorem abs_integral_geoKnownA_sub_le {Ω 𝒳 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [Fintype 𝒜] [DecidableEq 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → 𝒳} (hX : Measurable X)
    {A : Ω → 𝒜} (hA : Measurable A) {rEst : 𝒳 → ℝ} (hrEst_meas : Measurable rEst)
    (hrEst_mem : ∀ x, rEst x ∈ Icc 0 1) {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ)
    {lam : 𝒜 × Fin 2 → ℝ} (hlam : lam ∈ l1ClosedBall R) (p₁ p₂ : 𝒜 → Fin 2 → ℝ)
    (hp₁ : ∀ a y, p₁ a y ∈ Icc δ 1) (hp₂ : ∀ a y, p₂ a y ∈ Icc δ 1) :
    |(∫ ω, dualSurrogate (∑ ay : 𝒜 × Fin 2, lam ay * geoEmpiricalFeatureKnownA
            (fun y ↦ ∑ a : 𝒜, p₁ a y) (fun a y ↦ p₁ a y / ∑ a' : 𝒜, p₁ a' y)
            (A ω) (rEst (X ω)) ay) (rEst (X ω)) ∂P) -
        (∫ ω, dualSurrogate (∑ ay : 𝒜 × Fin 2, lam ay * geoEmpiricalFeatureKnownA
            (fun y ↦ ∑ a : 𝒜, p₂ a y) (fun a y ↦ p₂ a y / ∑ a' : 𝒜, p₂ a' y)
            (A ω) (rEst (X ω)) ay) (rEst (X ω)) ∂P)| ≤
      (2 * R / δ ^ 2) * ∑ ay : 𝒜 × Fin 2, |p₁ ay.1 ay.2 - p₂ ay.1 ay.2| := by
  let q₁ : 𝒜 × Fin 2 → ℝ := fun ay ↦ p₁ ay.1 ay.2
  let q₂ : 𝒜 × Fin 2 → ℝ := fun ay ↦ p₂ ay.1 ay.2
  have hq₁ : ∀ ay, q₁ ay ∈ Icc δ 1 := fun ⟨a, y⟩ ↦ hp₁ a y
  have hq₂ : ∀ ay, q₂ ay ∈ Icc δ 1 := fun ⟨a, y⟩ ↦ hp₂ a y
  have hm1 := measurable_dualSurrogate_geoKnownA hX hA lam hδ (fun ay ↦ (hq₁ ay).1) hrEst_meas
    hrEst_mem
  have hm2 := measurable_dualSurrogate_geoKnownA hX hA lam hδ (fun ay ↦ (hq₂ ay).1) hrEst_meas
    hrEst_mem
  have hint1 : Integrable (fun ω ↦ dualSurrogate (∑ ay : 𝒜 × Fin 2, lam ay *
      geoEmpiricalFeatureKnownA (fun y ↦ ∑ a : 𝒜, q₁ (a, y))
        (fun a y ↦ q₁ (a, y) / ∑ a' : 𝒜, q₁ (a', y)) (A ω) (rEst (X ω)) ay)
      (rEst (X ω))) P :=
    Integrable.of_bound hm1.aestronglyMeasurable (Real.log 2 + R / δ)
      (ae_of_all P fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact abs_dualSurrogate_geoKnownA_ball_le hlam hδ hp₁ (A ω) (hrEst_mem (X ω)))
  have hint2 : Integrable (fun ω ↦ dualSurrogate (∑ ay : 𝒜 × Fin 2, lam ay *
      geoEmpiricalFeatureKnownA (fun y ↦ ∑ a : 𝒜, q₂ (a, y))
        (fun a y ↦ q₂ (a, y) / ∑ a' : 𝒜, q₂ (a', y)) (A ω) (rEst (X ω)) ay)
      (rEst (X ω))) P :=
    Integrable.of_bound hm2.aestronglyMeasurable (Real.log 2 + R / δ)
      (ae_of_all P fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact abs_dualSurrogate_geoKnownA_ball_le hlam hδ hp₂ (A ω) (hrEst_mem (X ω)))
  rw [← integral_sub hint1 hint2]
  have hpt : ∀ ω, |dualSurrogate (∑ ay : 𝒜 × Fin 2, lam ay * geoEmpiricalFeatureKnownA
          (fun y ↦ ∑ a : 𝒜, q₁ (a, y)) (fun a y ↦ q₁ (a, y) / ∑ a' : 𝒜, q₁ (a', y))
          (A ω) (rEst (X ω)) ay) (rEst (X ω)) -
        dualSurrogate (∑ ay : 𝒜 × Fin 2, lam ay * geoEmpiricalFeatureKnownA
          (fun y ↦ ∑ a : 𝒜, q₂ (a, y)) (fun a y ↦ q₂ (a, y) / ∑ a' : 𝒜, q₂ (a', y))
          (A ω) (rEst (X ω)) ay) (rEst (X ω))| ≤
      (2 * R / δ ^ 2) * ∑ ay : 𝒜 × Fin 2, |q₁ ay - q₂ ay| := fun ω ↦ by
    refine (abs_dualSurrogate_sub_le _ _ (hrEst_mem (X ω))).trans ?_
    refine (abs_sum_mul_geoEmpiricalFeatureKnownA_sub_le hδ hlam (fun ay ↦ (hq₁ ay).1)
      (fun ay ↦ (hq₂ ay).1) (A ω) (hrEst_mem (X ω))).trans ?_
    have hsum_y_le : ∑ y : Fin 2, |q₁ (A ω, y) - q₂ (A ω, y)| ≤
        ∑ ay : 𝒜 × Fin 2, |q₁ ay - q₂ ay| := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      exact Finset.sum_le_sum fun y _ ↦
        Finset.single_le_sum (f := fun a : 𝒜 ↦ |q₁ (a, y) - q₂ (a, y)|)
          (fun a _ ↦ abs_nonneg _) (Finset.mem_univ (A ω))
    calc (R / δ ^ 2) * (∑ y : Fin 2, |q₁ (A ω, y) - q₂ (A ω, y)| +
            ∑ ay : 𝒜 × Fin 2, |q₁ ay - q₂ ay|)
        ≤ (R / δ ^ 2) * ((∑ ay : 𝒜 × Fin 2, |q₁ ay - q₂ ay|) +
            ∑ ay : 𝒜 × Fin 2, |q₁ ay - q₂ ay|) :=
          mul_le_mul_of_nonneg_left (add_le_add hsum_y_le le_rfl) (div_nonneg hR (sq_nonneg δ))
      _ = (2 * R / δ ^ 2) * ∑ ay : 𝒜 × Fin 2, |q₁ ay - q₂ ay| := by ring
  calc |∫ ω, _ ∂P| ≤ ∫ ω, |_| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ _ω : Ω, (2 * R / δ ^ 2) * ∑ ay : 𝒜 × Fin 2, |q₁ ay - q₂ ay| ∂P :=
        integral_mono (hint1.sub hint2).abs (integrable_const _) hpt
    _ = (2 * R / δ ^ 2) * ∑ ay : 𝒜 × Fin 2, |p₁ ay.1 ay.2 - p₂ ay.1 ay.2| := by simp [q₁, q₂]

private lemma sum_measureReal_A_and_Y_eq {Ω 𝒜 : Type*} [MeasurableSpace Ω] [Fintype 𝒜]
    (P : Measure Ω) [IsFiniteMeasure P] {A : Ω → 𝒜} [MeasurableSpace 𝒜] (hA : Measurable A)
    [MeasurableSingletonClass 𝒜] {Y : Ω → Fin 2} (hY : Measurable Y) (y : Fin 2) :
    ∑ a : 𝒜, P.real {ω | A ω = a ∧ Y ω = y} = P.real {ω | Y ω = y} := by
  have hs_meas : ∀ a : 𝒜, MeasurableSet {ω | A ω = a ∧ Y ω = y} :=
    fun a ↦ (hA (measurableSet_singleton a)).inter (hY (measurableSet_singleton y))
  have hs_disj : Pairwise fun a₁ a₂ : 𝒜 ↦
      Disjoint {ω | A ω = a₁ ∧ Y ω = y} {ω | A ω = a₂ ∧ Y ω = y} :=
    fun a₁ a₂ hne ↦ Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne (h₁.1.symm.trans h₂.1)
  have hs_univ : (⋃ a : 𝒜, {ω | A ω = a ∧ Y ω = y}) = {ω | Y ω = y} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, _, hy⟩ ↦ hy, fun hy ↦ ⟨A ω, rfl, hy⟩⟩
  have hu : P {ω | Y ω = y} = ∑ a : 𝒜, P {ω | A ω = a ∧ Y ω = y} := by
    conv_lhs => rw [← hs_univ]
    rw [measure_iUnion hs_disj hs_meas, tsum_fintype]
  have hreal := congrArg ENNReal.toReal hu
  rw [ENNReal.toReal_sum fun a _ ↦ measure_ne_top P _] at hreal
  simpa [measureReal_def] using hreal.symm

/-- Congruence rewriting `P.real {ω | Y ω = y}` as `∑ a, P.real {ω | A ω = a ∧ Y ω = y}`. -/
lemma prob_Y_eq_sum_AY {Ω 𝒜 : Type*} [MeasurableSpace Ω] [Fintype 𝒜] [MeasurableSpace 𝒜]
    [MeasurableSingletonClass 𝒜] (P : Measure Ω) [IsFiniteMeasure P] {A : Ω → 𝒜}
    (hA : Measurable A) {Y : Ω → Fin 2} (hY : Measurable Y) :
    (fun y : Fin 2 ↦ P.real {ω | Y ω = y}) =
      fun y : Fin 2 ↦ ∑ a : 𝒜, P.real {ω | A ω = a ∧ Y ω = y} :=
  funext fun y ↦ (sum_measureReal_A_and_Y_eq P hA hY y).symm

/-- Congruence rewriting `condProbAGivenY P Y A` via `P.real {ω | A ω = a ∧ Y ω = y}`. -/
lemma condProbAGivenY_eq_div {Ω 𝒜 : Type*} [MeasurableSpace Ω] [Fintype 𝒜] [MeasurableSpace 𝒜]
    [MeasurableSingletonClass 𝒜] (P : Measure Ω) [IsFiniteMeasure P] {A : Ω → 𝒜}
    (hA : Measurable A) {Y : Ω → Fin 2} (hY : Measurable Y) :
    condProbAGivenY P Y A = fun a y ↦
      P.real {ω | A ω = a ∧ Y ω = y} / ∑ a' : 𝒜, P.real {ω | A ω = a' ∧ Y ω = y} :=
  funext₂ fun a y ↦ by rw [condProbAGivenY_def, sum_measureReal_A_and_Y_eq P hA hY y]

/-- Population-denominator specialization of `abs_integral_geoKnownA_sub_le`. -/
lemma abs_integral_geoKnownA_sub_true_le {Ω 𝒳 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [Fintype 𝒜] [DecidableEq 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → 𝒳} (hX : Measurable X)
    {Y : Ω → Fin 2} (hY : Measurable Y) {A : Ω → 𝒜} (hA : Measurable A)
    {rEst : 𝒳 → ℝ} (hrEst_meas : Measurable rEst) (hrEst_mem : ∀ x, rEst x ∈ Icc 0 1)
    {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ) {lam : 𝒜 × Fin 2 → ℝ} (hlam : lam ∈ l1ClosedBall R)
    (p₁ : 𝒜 → Fin 2 → ℝ) (hp₁ : ∀ a y, p₁ a y ∈ Icc δ 1)
    (hAY_ge : ∀ (a : 𝒜) (y : Fin 2), δ ≤ P.real {ω | A ω = a ∧ Y ω = y}) :
    |(∫ ω, dualSurrogate (∑ ay : 𝒜 × Fin 2, lam ay * geoEmpiricalFeatureKnownA
            (fun y ↦ ∑ a : 𝒜, p₁ a y) (fun a y ↦ p₁ a y / ∑ a' : 𝒜, p₁ a' y)
            (A ω) (rEst (X ω)) ay) (rEst (X ω)) ∂P) -
        (∫ ω, dualSurrogate (∑ ay : 𝒜 × Fin 2, lam ay * geoEmpiricalFeatureKnownA
            (fun y ↦ P.real {ω | Y ω = y}) (condProbAGivenY P Y A)
            (A ω) (rEst (X ω)) ay) (rEst (X ω)) ∂P)| ≤
      (2 * R / δ ^ 2) * ∑ ay : 𝒜 × Fin 2,
        |p₁ ay.1 ay.2 - P.real {ω | A ω = ay.1 ∧ Y ω = ay.2}| := by
  have hpTrue : ∀ a y, P.real {ω | A ω = a ∧ Y ω = y} ∈ Icc δ 1 := fun a y ↦
    ⟨hAY_ge a y, (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩
  have h := abs_integral_geoKnownA_sub_le P hX hA hrEst_meas hrEst_mem hR hδ hlam p₁
    (fun a y ↦ P.real {ω | A ω = a ∧ Y ω = y}) hp₁ hpTrue
  rw [← prob_Y_eq_sum_AY P hA hY, ← condProbAGivenY_eq_div P hA hY] at h
  exact h

private lemma sSup_abs_integral_geoKnownA_sub_true_le {Ω 𝒳 𝒜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [Fintype 𝒜] [DecidableEq 𝒜] [MeasurableSpace 𝒜]
    [MeasurableSingletonClass 𝒜] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → Fin 2} (hY : Measurable Y)
    {A : Ω → 𝒜} (hA : Measurable A)
    {rEst : 𝒳 → ℝ} (hrEst_meas : Measurable rEst) (hrEst_mem : ∀ x, rEst x ∈ Icc 0 1)
    {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ)
    (p₁ : 𝒜 → Fin 2 → ℝ) (hp₁ : ∀ a y, p₁ a y ∈ Icc δ 1)
    (hAY_ge : ∀ (a : 𝒜) (y : Fin 2), δ ≤ P.real {ω | A ω = a ∧ Y ω = y}) :
    sSup ((fun lam : 𝒜 × Fin 2 → ℝ ↦
      |(∫ ω', dualSurrogate (∑ ay : 𝒜 × Fin 2, lam ay * geoEmpiricalFeatureKnownA
            (fun y ↦ ∑ a : 𝒜, p₁ a y) (fun a y ↦ p₁ a y / ∑ a' : 𝒜, p₁ a' y)
            (A ω') (rEst (X ω')) ay) (rEst (X ω')) ∂P) -
        (∫ ω', dualSurrogate (∑ ay : 𝒜 × Fin 2, lam ay * geoEmpiricalFeatureKnownA
            (fun y ↦ P.real {ω | Y ω = y}) (condProbAGivenY P Y A)
            (A ω') (rEst (X ω')) ay) (rEst (X ω')) ∂P)|) '' l1ClosedBall R) ≤
      (2 * R / δ ^ 2) * ∑ ay : 𝒜 × Fin 2,
        |p₁ ay.1 ay.2 - P.real {ω | A ω = ay.1 ∧ Y ω = ay.2}| := by
  refine csSup_le ⟨_, ⟨0, zero_mem_l1ClosedBall hR, rfl⟩⟩ ?_
  rintro _ ⟨lam, hlam, rfl⟩
  exact abs_integral_geoKnownA_sub_true_le P hX hY hA hrEst_meas hrEst_mem hR hδ hlam p₁ hp₁
    hAY_ge

/-- Uniform convergence of the estimated-$p_{A,Y}$ error (`lem:dualConsistency2`) for known-$A$ GEO
over `l1ClosedBall R` under `P_r.prod (Measure.infinitePi fun _ ↦ P)` with pre-trained or
sample-split `rHat` on `(Ω_r, P_r)`. -/
theorem tendstoInMeasure_sSup_geoKnownA_integral_est_sub_true
    {Ω Ω_r 𝒳 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω_r] [MeasurableSpace 𝒳]
    [Fintype 𝒜] [DecidableEq 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsProbabilityMeasure P] (P_r : Measure Ω_r)
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → Fin 2} (hY : Measurable Y)
    {A : Ω → 𝒜} (hA : Measurable A)
    {rHat : ℕ → Ω_r → 𝒳 → ℝ} (hrHat_meas : ∀ n ω_r, Measurable (rHat n ω_r))
    (hrHat_mem : ∀ n ω_r x, rHat n ω_r x ∈ Icc 0 1)
    {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ)
    {pHatAY : ℕ → Ω_r × (ℕ → Ω) → 𝒜 → Fin 2 → ℝ}
    (hpHatAY_mem : ∀ n p a y, pHatAY n p a y ∈ Icc δ 1)
    (hAY_ge : ∀ (a : 𝒜) (y : Fin 2), δ ≤ P.real {ω | A ω = a ∧ Y ω = y})
    (hpHatAY_tendsto : ∀ (a : 𝒜) (y : Fin 2),
      TendstoInMeasure (P_r.prod (Measure.infinitePi fun _ : ℕ ↦ P))
        (fun n p ↦ pHatAY n p a y) atTop (fun _ ↦ P.real {ω | A ω = a ∧ Y ω = y})) :
    TendstoInMeasure (P_r.prod (Measure.infinitePi fun _ : ℕ ↦ P))
      (fun n p ↦ sSup ((fun lam : 𝒜 × Fin 2 → ℝ ↦
        |(∫ ω', dualSurrogate (∑ ay : 𝒜 × Fin 2, lam ay * geoEmpiricalFeatureKnownA
              (fun y ↦ ∑ a : 𝒜, pHatAY n p a y)
              (fun a y ↦ pHatAY n p a y / ∑ a' : 𝒜, pHatAY n p a' y)
              (A ω') (rHat n p.1 (X ω')) ay) (rHat n p.1 (X ω')) ∂P) -
          (∫ ω', dualSurrogate (∑ ay : 𝒜 × Fin 2, lam ay * geoEmpiricalFeatureKnownA
              (fun y ↦ P.real {ω | Y ω = y}) (condProbAGivenY P Y A)
              (A ω') (rHat n p.1 (X ω')) ay) (rHat n p.1 (X ω')) ∂P)|) '' l1ClosedBall R))
      atTop (fun _ ↦ 0) := by
  have hsum0 : TendstoInMeasure (P_r.prod (Measure.infinitePi fun _ : ℕ ↦ P))
      (fun n p ↦ ∑ a : 𝒜, |pHatAY n p a 0 - P.real {ω | A ω = a ∧ Y ω = 0}|)
      atTop (fun _ ↦ 0) :=
    tendstoInMeasure_zero_sum_abs_sub _ (fun a n p ↦ pHatAY n p a 0)
      (fun a ↦ P.real {ω | A ω = a ∧ Y ω = 0}) (fun a ↦ hpHatAY_tendsto a 0)
  have hsum1 : TendstoInMeasure (P_r.prod (Measure.infinitePi fun _ : ℕ ↦ P))
      (fun n p ↦ ∑ a : 𝒜, |pHatAY n p a 1 - P.real {ω | A ω = a ∧ Y ω = 1}|)
      atTop (fun _ ↦ 0) :=
    tendstoInMeasure_zero_sum_abs_sub _ (fun a n p ↦ pHatAY n p a 1)
      (fun a ↦ P.real {ω | A ω = a ∧ Y ω = 1}) (fun a ↦ hpHatAY_tendsto a 1)
  have hsum_eq : (fun n p ↦ (∑ a : 𝒜, |pHatAY n p a 0 - P.real {ω | A ω = a ∧ Y ω = 0}|) +
        ∑ a : 𝒜, |pHatAY n p a 1 - P.real {ω | A ω = a ∧ Y ω = 1}|) =
      fun n p ↦ ∑ ay : 𝒜 × Fin 2,
        |pHatAY n p ay.1 ay.2 - P.real {ω | A ω = ay.1 ∧ Y ω = ay.2}| := by
    ext n p
    rw [Fintype.sum_prod_type, Finset.sum_comm, Fin.sum_univ_two]
  have hsum_t : TendstoInMeasure (P_r.prod (Measure.infinitePi fun _ : ℕ ↦ P))
      (fun n p ↦ ∑ ay : 𝒜 × Fin 2,
        |pHatAY n p ay.1 ay.2 - P.real {ω | A ω = ay.1 ∧ Y ω = ay.2}|) atTop (fun _ ↦ 0) :=
    hsum_eq ▸ tendstoInMeasure_zero_add _ hsum0 hsum1
  refine tendstoInMeasure_zero_of_nonneg_le _ (fun n p ↦ ?_) (fun n p ↦ ?_)
    (tendstoInMeasure_zero_const_mul _
      (div_nonneg (mul_nonneg zero_le_two hR) (sq_nonneg δ)) hsum_t)
  · exact Real.sSup_nonneg fun _ ⟨_, _, hEq⟩ ↦ hEq ▸ abs_nonneg _
  · exact sSup_abs_integral_geoKnownA_sub_true_le P hX hY hA (hrHat_meas n p.1)
      (hrHat_mem n p.1) hR hδ (pHatAY n p) (hpHatAY_mem n p) hAY_ge

end EstimatedProbabilityError

section ScoreEstimationError

/-- Repaired Lemma `lem:dualConsistency3` pointwise bound for MSP using joint total variation
distance between `(A, rEst(X))` and `(A, r(X))`. -/
theorem abs_integral_mspKnownA_rHat_sub_r_le {Ω 𝒳 𝒜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [Fintype 𝒜] [DecidableEq 𝒜] [MeasurableSpace 𝒜]
    [MeasurableSingletonClass 𝒜] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) {A : Ω → 𝒜} (hA : Measurable A)
    {rEst r : 𝒳 → ℝ} (hrEst_meas : Measurable rEst) (hrEst_mem : ∀ x, rEst x ∈ Icc 0 1)
    (hr_meas : Measurable r) (hr_mem : ∀ x, r x ∈ Icc 0 1)
    {R δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {lam : 𝒜 → ℝ} (hlam : lam ∈ l1ClosedBall R)
    {pA : 𝒜 → ℝ} (hpA : ∀ a, pA a ∈ Icc δ 1) :
    |(∫ ω, dualSurrogate (∑ a : 𝒜, lam a * mspEmpiricalFeatureKnownA pA (A ω) a)
          (rEst (X ω)) ∂P) -
        (∫ ω, dualSurrogate (∑ a : 𝒜, lam a * mspEmpiricalFeatureKnownA pA (A ω) a)
          (r (X ω)) ∂P)| ≤
      (Real.log 2 + R / δ) *
        MeasureTheory.tvDist (P.map (fun ω ↦ (A ω, rEst (X ω))))
          (P.map (fun ω ↦ (A ω, r (X ω)))) := by
  let F : 𝒜 × ℝ → ℝ := fun z ↦
    dualSurrogate (∑ a : 𝒜, lam a * mspEmpiricalFeatureKnownA pA z.1 a) (clamp01 z.2)
  have hF_meas : Measurable F := by
    have heq : F = fun z : 𝒜 × ℝ ↦ ∑ a₀ : 𝒜, (if z.1 = a₀ then (1 : ℝ) else 0) *
        dualSurrogate (∑ a : 𝒜, lam a * mspEmpiricalFeatureKnownA pA a₀ a) (clamp01 z.2) := by
      ext ⟨a₁, r₁⟩; simp [F]
    rw [heq]
    refine Finset.measurable_sum Finset.univ fun a₀ _ ↦ Measurable.mul ?_ ?_
    · exact Measurable.ite (measurable_fst (measurableSet_singleton a₀))
        measurable_const measurable_const
    · have hcont : Continuous (fun rVal : ℝ ↦
          dualSurrogate (∑ a : 𝒜, lam a * mspEmpiricalFeatureKnownA pA a₀ a) (clamp01 rVal)) :=
        continuousOn_dualSurrogate.comp_continuous (continuous_const.prodMk continuous_clamp01)
          fun rVal ↦ ⟨trivial, clamp01_mem_Icc rVal⟩
      exact hcont.measurable.comp measurable_snd
  have hF_bdd : ∀ z : 𝒜 × ℝ, |F z| ≤ Real.log 2 + R / δ := fun ⟨a, rVal⟩ ↦
    abs_dualSurrogate_mspKnownA_ball_le hlam hδ hδ1 hpA a (clamp01_mem_Icc rVal)
  have hm_est : Measurable (fun ω ↦ (A ω, rEst (X ω))) := hA.prodMk (hrEst_meas.comp hX)
  have hm_true : Measurable (fun ω ↦ (A ω, r (X ω))) := hA.prodMk (hr_meas.comp hX)
  have hint_est : ∫ ω, dualSurrogate (∑ a : 𝒜, lam a * mspEmpiricalFeatureKnownA pA (A ω) a)
      (rEst (X ω)) ∂P = ∫ z, F z ∂(P.map (fun ω ↦ (A ω, rEst (X ω)))) := by
    rw [integral_map hm_est.aemeasurable hF_meas.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
    dsimp [F]
    rw [clamp01_eq_self (hrEst_mem (X ω))]
  have hint_true : ∫ ω, dualSurrogate (∑ a : 𝒜, lam a * mspEmpiricalFeatureKnownA pA (A ω) a)
      (r (X ω)) ∂P = ∫ z, F z ∂(P.map (fun ω ↦ (A ω, r (X ω)))) := by
    rw [integral_map hm_true.aemeasurable hF_meas.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
    dsimp [F]
    rw [clamp01_eq_self (hr_mem (X ω))]
  have : IsFiniteMeasure (P.map (fun ω ↦ (A ω, rEst (X ω)))) := Measure.isFiniteMeasure_map _ _
  have : IsFiniteMeasure (P.map (fun ω ↦ (A ω, r (X ω)))) := Measure.isFiniteMeasure_map _ _
  rw [hint_est, hint_true]
  exact ProbabilityTheory.abs_integral_sub_integral_le_mul_tvDist hF_meas hF_bdd

/-- Repaired Lemma `lem:dualConsistency3` for MSP under joint total variation convergence of
`(A, rHat n (X))` to `(A, r (X))`, lifted to `P_r.prod (Measure.infinitePi fun _ ↦ P)` for a
pre-trained or sample-split `rHat` on `(Ω_r, P_r)`. -/
theorem tendstoInMeasure_sSup_mspKnownA_rHat_sub_r
    {Ω Ω_r 𝒳 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω_r] [MeasurableSpace 𝒳]
    [Fintype 𝒜] [DecidableEq 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsProbabilityMeasure P] (P_r : Measure Ω_r)
    {X : Ω → 𝒳} (hX : Measurable X) {A : Ω → 𝒜} (hA : Measurable A)
    {rHat : ℕ → Ω_r → 𝒳 → ℝ} (hrHat_meas : ∀ n ω_r, Measurable (rHat n ω_r))
    (hrHat_mem : ∀ n ω_r x, rHat n ω_r x ∈ Icc 0 1)
    {r : 𝒳 → ℝ} (hr_meas : Measurable r) (hr_mem : ∀ x, r x ∈ Icc 0 1)
    {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hA_ge : ∀ a : 𝒜, δ ≤ P.real {ω | A ω = a})
    (hrHat_tv : TendstoInMeasure P_r (fun n ω_r ↦
      MeasureTheory.tvDist (P.map (fun ω ↦ (A ω, rHat n ω_r (X ω))))
        (P.map (fun ω ↦ (A ω, r (X ω))))) atTop (fun _ ↦ 0)) :
    TendstoInMeasure (P_r.prod (Measure.infinitePi fun _ : ℕ ↦ P))
      (fun n p ↦ sSup ((fun lam : 𝒜 → ℝ ↦
        |(∫ ω', dualSurrogate
              (∑ a : 𝒜, lam a * mspEmpiricalFeatureKnownA
                (fun a' ↦ P.real {ω | A ω = a'}) (A ω') a)
              (rHat n p.1 (X ω')) ∂P) -
          (∫ ω', dualSurrogate
              (∑ a : 𝒜, lam a * mspEmpiricalFeatureKnownA
                (fun a' ↦ P.real {ω | A ω = a'}) (A ω') a)
              (r (X ω')) ∂P)|) '' l1ClosedBall R))
      atTop (fun _ ↦ 0) := by
  have hpTrue : ∀ a : 𝒜, P.real {ω | A ω = a} ∈ Icc δ 1 := fun a ↦
    ⟨hA_ge a, (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩
  have hbound : ∀ (n : ℕ) (p : Ω_r × (ℕ → Ω)), 0 ≤ sSup ((fun lam : 𝒜 → ℝ ↦
      |(∫ ω', dualSurrogate (∑ a : 𝒜, lam a * mspEmpiricalFeatureKnownA
          (fun a' ↦ P.real {ω | A ω = a'}) (A ω') a) (rHat n p.1 (X ω')) ∂P) -
        (∫ ω', dualSurrogate (∑ a : 𝒜, lam a * mspEmpiricalFeatureKnownA
          (fun a' ↦ P.real {ω | A ω = a'}) (A ω') a) (r (X ω')) ∂P)|) '' l1ClosedBall R) :=
    fun n p ↦ by refine Real.sSup_nonneg ?_; rintro _ ⟨lam, _, rfl⟩; exact abs_nonneg _
  have hle : ∀ (n : ℕ) (p : Ω_r × (ℕ → Ω)), sSup ((fun lam : 𝒜 → ℝ ↦
      |(∫ ω', dualSurrogate (∑ a : 𝒜, lam a * mspEmpiricalFeatureKnownA
          (fun a' ↦ P.real {ω | A ω = a'}) (A ω') a) (rHat n p.1 (X ω')) ∂P) -
        (∫ ω', dualSurrogate (∑ a : 𝒜, lam a * mspEmpiricalFeatureKnownA
          (fun a' ↦ P.real {ω | A ω = a'}) (A ω') a) (r (X ω')) ∂P)|) '' l1ClosedBall R) ≤
      (Real.log 2 + R / δ) *
        MeasureTheory.tvDist (P.map (fun ω ↦ (A ω, rHat n p.1 (X ω))))
          (P.map (fun ω ↦ (A ω, r (X ω)))) := fun n p ↦ by
    refine csSup_le ⟨_, ⟨0, zero_mem_l1ClosedBall hR, rfl⟩⟩ ?_
    rintro _ ⟨lam, hlam, rfl⟩
    exact abs_integral_mspKnownA_rHat_sub_r_le P hX hA (hrHat_meas n p.1) (hrHat_mem n p.1)
      hr_meas hr_mem hδ hδ1 hlam hpTrue
  have htv_prod := tendstoInMeasure_zero_fst P_r (Measure.infinitePi fun _ : ℕ ↦ P) hrHat_tv
  exact tendstoInMeasure_zero_of_nonneg_le _ hbound hle
    (tendstoInMeasure_zero_const_mul _
      (add_nonneg (Real.log_nonneg one_le_two) (div_nonneg hR hδ.le)) htv_prod)

/-- Repaired Lemma `lem:dualConsistency3` pointwise bound for GEO using joint total variation
distance between `(A, rEst(X))` and `(A, r(X))`. -/
theorem abs_integral_geoKnownA_rHat_sub_r_le {Ω 𝒳 𝒜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [Fintype 𝒜] [DecidableEq 𝒜] [MeasurableSpace 𝒜]
    [MeasurableSingletonClass 𝒜] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) {A : Ω → 𝒜} (hA : Measurable A)
    {rEst r : 𝒳 → ℝ} (hrEst_meas : Measurable rEst) (hrEst_mem : ∀ x, rEst x ∈ Icc 0 1)
    (hr_meas : Measurable r) (hr_mem : ∀ x, r x ∈ Icc 0 1)
    {R δ : ℝ} (hδ : 0 < δ) {lam : 𝒜 × Fin 2 → ℝ} (hlam : lam ∈ l1ClosedBall R)
    (pAY : 𝒜 → Fin 2 → ℝ) (hpAY : ∀ a y, pAY a y ∈ Icc δ 1) :
    |(∫ ω, dualSurrogate (∑ ay : 𝒜 × Fin 2, lam ay * geoEmpiricalFeatureKnownA
            (fun y ↦ ∑ a : 𝒜, pAY a y) (fun a y ↦ pAY a y / ∑ a' : 𝒜, pAY a' y)
            (A ω) (rEst (X ω)) ay) (rEst (X ω)) ∂P) -
        (∫ ω, dualSurrogate (∑ ay : 𝒜 × Fin 2, lam ay * geoEmpiricalFeatureKnownA
            (fun y ↦ ∑ a : 𝒜, pAY a y) (fun a y ↦ pAY a y / ∑ a' : 𝒜, pAY a' y)
            (A ω) (r (X ω)) ay) (r (X ω)) ∂P)| ≤
      (Real.log 2 + R / δ) *
        MeasureTheory.tvDist (P.map (fun ω ↦ (A ω, rEst (X ω))))
          (P.map (fun ω ↦ (A ω, r (X ω)))) := by
  let qAY : 𝒜 × Fin 2 → ℝ := fun ay ↦ pAY ay.1 ay.2
  have hqAY : ∀ ay, qAY ay ∈ Icc δ 1 := fun ⟨a, y⟩ ↦ hpAY a y
  let F : 𝒜 × ℝ → ℝ := fun z ↦ dualSurrogate (∑ ay : 𝒜 × Fin 2, lam ay *
    geoEmpiricalFeatureKnownA (fun y ↦ ∑ a : 𝒜, qAY (a, y))
      (fun a y ↦ qAY (a, y) / ∑ a' : 𝒜, qAY (a', y)) z.1 (clamp01 z.2) ay) (clamp01 z.2)
  have hF_meas : Measurable F := by
    have heq : (fun z : 𝒜 × ℝ ↦ ∑ a₀ : 𝒜, (if z.1 = a₀ then (1 : ℝ) else 0) * dualSurrogate
        (∑ y : Fin 2, (if y = 1 then clamp01 z.2 else 1 - clamp01 z.2) *
          (lam (a₀, y) / qAY (a₀, y) - (∑ a' : 𝒜, lam (a', y)) / ∑ a'' : 𝒜, qAY (a'', y)))
        (clamp01 z.2)) = F := by
      ext ⟨a₁, r₁⟩
      dsimp only [F]
      rw [sum_mul_geoEmpiricalFeatureKnownA_eq_inv hδ (fun ay ↦ (hqAY ay).1),
        Finset.sum_eq_single a₁]
      · simp
      · intro a₀ _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ a₁) h
    rw [← heq]
    refine Finset.measurable_sum Finset.univ fun a₀ _ ↦ Measurable.mul ?_ ?_
    · exact Measurable.ite (measurable_fst (measurableSet_singleton a₀))
        measurable_const measurable_const
    · have hcont_arg : Continuous (fun rVal : ℝ ↦ ∑ y : Fin 2,
          (if y = 1 then clamp01 rVal else 1 - clamp01 rVal) *
            (lam (a₀, y) / qAY (a₀, y) -
              (∑ a' : 𝒜, lam (a', y)) / ∑ a'' : 𝒜, qAY (a'', y))) := by
        refine continuous_finsetSum Finset.univ fun y _ ↦ Continuous.mul ?_ continuous_const
        split_ifs
        · exact continuous_clamp01
        · exact continuous_const.sub continuous_clamp01
      have hcont : Continuous (fun rVal : ℝ ↦ dualSurrogate
          (∑ y : Fin 2, (if y = 1 then clamp01 rVal else 1 - clamp01 rVal) *
            (lam (a₀, y) / qAY (a₀, y) -
              (∑ a' : 𝒜, lam (a', y)) / ∑ a'' : 𝒜, qAY (a'', y)))
          (clamp01 rVal)) :=
        continuousOn_dualSurrogate.comp_continuous (hcont_arg.prodMk continuous_clamp01)
          fun rVal ↦ ⟨trivial, clamp01_mem_Icc rVal⟩
      exact hcont.measurable.comp measurable_snd
  have hF_bdd : ∀ z : 𝒜 × ℝ, |F z| ≤ Real.log 2 + R / δ := fun ⟨a, rVal⟩ ↦
    abs_dualSurrogate_geoKnownA_ball_le hlam hδ hpAY a (clamp01_mem_Icc rVal)
  have hm_est : Measurable (fun ω ↦ (A ω, rEst (X ω))) := hA.prodMk (hrEst_meas.comp hX)
  have hm_true : Measurable (fun ω ↦ (A ω, r (X ω))) := hA.prodMk (hr_meas.comp hX)
  have hint_est : ∫ ω, dualSurrogate (∑ ay : 𝒜 × Fin 2, lam ay * geoEmpiricalFeatureKnownA
        (fun y ↦ ∑ a : 𝒜, qAY (a, y)) (fun a y ↦ qAY (a, y) / ∑ a' : 𝒜, qAY (a', y))
        (A ω) (rEst (X ω)) ay) (rEst (X ω)) ∂P =
      ∫ z, F z ∂(P.map (fun ω ↦ (A ω, rEst (X ω)))) := by
    rw [integral_map hm_est.aemeasurable hF_meas.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
    dsimp [F]; rw [clamp01_eq_self (hrEst_mem (X ω))]
  have hint_true : ∫ ω, dualSurrogate (∑ ay : 𝒜 × Fin 2, lam ay * geoEmpiricalFeatureKnownA
        (fun y ↦ ∑ a : 𝒜, qAY (a, y)) (fun a y ↦ qAY (a, y) / ∑ a' : 𝒜, qAY (a', y))
        (A ω) (r (X ω)) ay) (r (X ω)) ∂P =
      ∫ z, F z ∂(P.map (fun ω ↦ (A ω, r (X ω)))) := by
    rw [integral_map hm_true.aemeasurable hF_meas.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
    dsimp [F]; rw [clamp01_eq_self (hr_mem (X ω))]
  have : IsFiniteMeasure (P.map (fun ω ↦ (A ω, rEst (X ω)))) := Measure.isFiniteMeasure_map _ _
  have : IsFiniteMeasure (P.map (fun ω ↦ (A ω, r (X ω)))) := Measure.isFiniteMeasure_map _ _
  rw [hint_est, hint_true]
  exact ProbabilityTheory.abs_integral_sub_integral_le_mul_tvDist hF_meas hF_bdd

/-- Population-denominator specialization of `abs_integral_geoKnownA_rHat_sub_r_le`. -/
lemma abs_integral_geoKnownA_true_rHat_sub_r_le {Ω 𝒳 𝒜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [Fintype 𝒜] [DecidableEq 𝒜] [MeasurableSpace 𝒜]
    [MeasurableSingletonClass 𝒜] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → Fin 2} (hY : Measurable Y)
    {A : Ω → 𝒜} (hA : Measurable A)
    {rEst r : 𝒳 → ℝ} (hrEst_meas : Measurable rEst) (hrEst_mem : ∀ x, rEst x ∈ Icc 0 1)
    (hr_meas : Measurable r) (hr_mem : ∀ x, r x ∈ Icc 0 1)
    {R δ : ℝ} (hδ : 0 < δ) {lam : 𝒜 × Fin 2 → ℝ} (hlam : lam ∈ l1ClosedBall R)
    (hAY_ge : ∀ (a : 𝒜) (y : Fin 2), δ ≤ P.real {ω | A ω = a ∧ Y ω = y}) :
    |(∫ ω, dualSurrogate (∑ ay : 𝒜 × Fin 2, lam ay * geoEmpiricalFeatureKnownA
            (fun y ↦ P.real {ω | Y ω = y}) (condProbAGivenY P Y A)
            (A ω) (rEst (X ω)) ay) (rEst (X ω)) ∂P) -
        (∫ ω, dualSurrogate (∑ ay : 𝒜 × Fin 2, lam ay * geoEmpiricalFeatureKnownA
            (fun y ↦ P.real {ω | Y ω = y}) (condProbAGivenY P Y A)
            (A ω) (r (X ω)) ay) (r (X ω)) ∂P)| ≤
      (Real.log 2 + R / δ) *
        MeasureTheory.tvDist (P.map (fun ω ↦ (A ω, rEst (X ω))))
          (P.map (fun ω ↦ (A ω, r (X ω)))) := by
  have hpTrue : ∀ a y, P.real {ω | A ω = a ∧ Y ω = y} ∈ Icc δ 1 := fun a y ↦
    ⟨hAY_ge a y, (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩
  have h := abs_integral_geoKnownA_rHat_sub_r_le P hX hA hrEst_meas hrEst_mem hr_meas hr_mem
    hδ hlam (fun a y ↦ P.real {ω | A ω = a ∧ Y ω = y}) hpTrue
  rw [← prob_Y_eq_sum_AY P hA hY, ← condProbAGivenY_eq_div P hA hY] at h
  exact h

/-- Repaired Lemma `lem:dualConsistency3` for GEO under joint total variation convergence of
`(A, rHat n (X))` to `(A, r (X))`, lifted to `P_r.prod (Measure.infinitePi fun _ ↦ P)` for a
pre-trained or sample-split `rHat` on `(Ω_r, P_r)`. -/
theorem tendstoInMeasure_sSup_geoKnownA_rHat_sub_r
    {Ω Ω_r 𝒳 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω_r] [MeasurableSpace 𝒳]
    [Fintype 𝒜] [DecidableEq 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsProbabilityMeasure P] (P_r : Measure Ω_r)
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → Fin 2} (hY : Measurable Y)
    {A : Ω → 𝒜} (hA : Measurable A)
    {rHat : ℕ → Ω_r → 𝒳 → ℝ} (hrHat_meas : ∀ n ω_r, Measurable (rHat n ω_r))
    (hrHat_mem : ∀ n ω_r x, rHat n ω_r x ∈ Icc 0 1)
    {r : 𝒳 → ℝ} (hr_meas : Measurable r) (hr_mem : ∀ x, r x ∈ Icc 0 1)
    {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ)
    (hAY_ge : ∀ (a : 𝒜) (y : Fin 2), δ ≤ P.real {ω | A ω = a ∧ Y ω = y})
    (hrHat_tv : TendstoInMeasure P_r (fun n ω_r ↦
      MeasureTheory.tvDist (P.map (fun ω ↦ (A ω, rHat n ω_r (X ω))))
        (P.map (fun ω ↦ (A ω, r (X ω))))) atTop (fun _ ↦ 0)) :
    TendstoInMeasure (P_r.prod (Measure.infinitePi fun _ : ℕ ↦ P))
      (fun n p ↦ sSup ((fun lam : 𝒜 × Fin 2 → ℝ ↦
        |(∫ ω', dualSurrogate (∑ ay : 𝒜 × Fin 2, lam ay * geoEmpiricalFeatureKnownA
              (fun y ↦ P.real {ω | Y ω = y}) (condProbAGivenY P Y A)
              (A ω') (rHat n p.1 (X ω')) ay) (rHat n p.1 (X ω')) ∂P) -
          (∫ ω', dualSurrogate (∑ ay : 𝒜 × Fin 2, lam ay * geoEmpiricalFeatureKnownA
              (fun y ↦ P.real {ω | Y ω = y}) (condProbAGivenY P Y A)
              (A ω') (r (X ω')) ay) (r (X ω')) ∂P)|) '' l1ClosedBall R))
      atTop (fun _ ↦ 0) := by
  have hbound : ∀ (n : ℕ) (p : Ω_r × (ℕ → Ω)), 0 ≤ sSup ((fun lam : 𝒜 × Fin 2 → ℝ ↦
      |(∫ ω', dualSurrogate (∑ ay : 𝒜 × Fin 2, lam ay * geoEmpiricalFeatureKnownA
            (fun y ↦ P.real {ω | Y ω = y}) (condProbAGivenY P Y A)
            (A ω') (rHat n p.1 (X ω')) ay) (rHat n p.1 (X ω')) ∂P) -
        (∫ ω', dualSurrogate (∑ ay : 𝒜 × Fin 2, lam ay * geoEmpiricalFeatureKnownA
            (fun y ↦ P.real {ω | Y ω = y}) (condProbAGivenY P Y A)
            (A ω') (r (X ω')) ay) (r (X ω')) ∂P)|) '' l1ClosedBall R) :=
    fun n p ↦ by refine Real.sSup_nonneg ?_; rintro _ ⟨lam, _, rfl⟩; exact abs_nonneg _
  have hle : ∀ (n : ℕ) (p : Ω_r × (ℕ → Ω)), sSup ((fun lam : 𝒜 × Fin 2 → ℝ ↦
      |(∫ ω', dualSurrogate (∑ ay : 𝒜 × Fin 2, lam ay * geoEmpiricalFeatureKnownA
            (fun y ↦ P.real {ω | Y ω = y}) (condProbAGivenY P Y A)
            (A ω') (rHat n p.1 (X ω')) ay) (rHat n p.1 (X ω')) ∂P) -
        (∫ ω', dualSurrogate (∑ ay : 𝒜 × Fin 2, lam ay * geoEmpiricalFeatureKnownA
            (fun y ↦ P.real {ω | Y ω = y}) (condProbAGivenY P Y A)
            (A ω') (r (X ω')) ay) (r (X ω')) ∂P)|) '' l1ClosedBall R) ≤
      (Real.log 2 + R / δ) *
        MeasureTheory.tvDist (P.map (fun ω ↦ (A ω, rHat n p.1 (X ω))))
          (P.map (fun ω ↦ (A ω, r (X ω)))) := fun n p ↦ by
    refine csSup_le ⟨_, ⟨0, zero_mem_l1ClosedBall hR, rfl⟩⟩ ?_
    rintro _ ⟨lam, hlam, rfl⟩
    exact abs_integral_geoKnownA_true_rHat_sub_r_le P hX hY hA (hrHat_meas n p.1)
      (hrHat_mem n p.1) hr_meas hr_mem hδ hlam hAY_ge
  have htv_prod := tendstoInMeasure_zero_fst P_r (Measure.infinitePi fun _ : ℕ ↦ P) hrHat_tv
  exact tendstoInMeasure_zero_of_nonneg_le _ hbound hle
    (tendstoInMeasure_zero_const_mul _
      (add_nonneg (Real.log_nonneg one_le_two) (div_nonneg hR hδ.le)) htv_prod)

end ScoreEstimationError

end Papers.arxiv_1906_00066

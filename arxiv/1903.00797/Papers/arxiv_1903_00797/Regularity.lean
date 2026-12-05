module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoqian Gong, Matthias Kawski, "Weak
   Measure-Valued Solutions of a Nonlinear Hyperbolic Conservation Law", arXiv:1903.00797
   (2019-12-26 revision; journal version SIAM J. Math. Anal., 2021,
   DOI: https://doi.org/10.1137/19m1309109), https://arxiv.org/abs/1903.00797. Original preprint
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_1903_00797.FlatNorms
public import Papers.arxiv_1903_00797.Lagrangian

/-!
# Regularity and Continuity for Lagrangian Solutions (`arXiv:1903.00797`, Section 4.4)

Develops the regularity and stability estimates under the hat-weighted seminorm `φ` for global
Lagrangian solutions (`arXiv:1903.00797`, Section 4.4):
1. Finite Dirac measure helpers on `[0, 1)` and `(0, T]`.
2. Global continuity in time under `phiSeminorm` (Theorem 4.10:
   `phiSeminorm_lagrangianSolution_sub_le` and `phiSeminorm_lagrangianSolution_continuous`).
3. Short-time continuity in initial data with fixed influx under `phiSeminorm` (Theorem 4.15:
   `phiSeminorm_lagrangianSolution_sub_initial_le`,
   `exists_pos_phiSeminorm_lagrangianSolution_lt`).

## Main declarations

All declarations live in `namespace Papers.arxiv_1903_00797`:
- **Dirac finite measures**: `finiteDiracIco`, `finiteDiracIoc`, `scaledFiniteDiracIco`.
- **Time continuity under `φ` (Theorem 4.10)**: `phiSeminorm_lagrangianSolution_sub_le`,
  `phiSeminorm_lagrangianSolution_continuous`.
- **Short-time continuity in initial data under `φ` (Theorem 4.15)**:
  `phiSeminorm_lagrangianSolution_sub_initial_le`, `exists_pos_phiSeminorm_lagrangianSolution_lt`.

## Source correspondence

`JGMK-Dec24.tex` (Section 4.4, lines 2080–2503):
- Theorem 4.10 (lines 2080–2159): `phiSeminorm_lagrangianSolution_sub_le`,
  `phiSeminorm_lagrangianSolution_continuous`.
- Theorem 4.15 (lines 2310–2502):
  `phiSeminorm_lagrangianSolution_sub_initial_le`, `exists_pos_phiSeminorm_lagrangianSolution_lt`.

## Implementation notes

Theorems 4.10 and 4.15 are proved for arbitrary finite Borel measures `ρ₀` and `μ`, generalizing
the zero singular continuous part hypothesis of `JGMK-Dec24.tex`; see `README.md`
(`## Formalization Notes`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1903_00797

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### 1. Finite Dirac measure helpers -/

section DiracHelpers

/-- Unit Dirac point mass on `[0, 1)` packaged as a `FiniteMeasure`. -/
def finiteDiracIco (x : Ico (0 : ℝ) 1) : FiniteMeasure (Ico (0 : ℝ) 1) :=
  ⟨Measure.dirac x, inferInstance⟩

theorem finiteDiracIco_def (x : Ico (0 : ℝ) 1) :
    finiteDiracIco x = ⟨Measure.dirac x, inferInstance⟩ := rfl

theorem finiteDiracIco_toMeasure (x : Ico (0 : ℝ) 1) :
    (finiteDiracIco x : Measure (Ico (0 : ℝ) 1)) = Measure.dirac x := rfl

@[simp, grind =] theorem stateMass_finiteDiracIco (x : Ico (0 : ℝ) 1) :
    stateMass (finiteDiracIco x) = 1 := by
  rw [stateMass_def, finiteDiracIco_toMeasure, measureReal_def,
    Measure.dirac_apply' x MeasurableSet.univ]; simp

@[simp, grind =] theorem toSignedMeasure_finiteDiracIco (x : Ico (0 : ℝ) 1) :
    (finiteDiracIco x : Measure (Ico (0 : ℝ) 1)).toSignedMeasure = signedDiracIco x := by
  ext E hE
  rw [Measure.toSignedMeasure_apply_measurable hE, signedDiracIco_apply hE,
    finiteDiracIco_toMeasure, measureReal_def, Measure.dirac_apply' x hE]
  by_cases hx : x ∈ E <;> simp [hx]

/-- Unit Dirac point mass on `(0, T]` packaged as a `FiniteMeasure`. -/
def finiteDiracIoc {T : ℝ} (t : Ioc (0 : ℝ) T) : FiniteMeasure (Ioc (0 : ℝ) T) :=
  ⟨Measure.dirac t, inferInstance⟩

theorem finiteDiracIoc_def {T : ℝ} (t : Ioc (0 : ℝ) T) :
    finiteDiracIoc t = ⟨Measure.dirac t, inferInstance⟩ := rfl

theorem finiteDiracIoc_toMeasure {T : ℝ} (t : Ioc (0 : ℝ) T) :
    (finiteDiracIoc t : Measure (Ioc (0 : ℝ) T)) = Measure.dirac t := rfl

@[simp, grind =] theorem influxMass_finiteDiracIoc {T : ℝ} (t : Ioc (0 : ℝ) T) :
    influxMass (finiteDiracIoc t) = 1 := by
  rw [influxMass_def, finiteDiracIoc_toMeasure, measureReal_def,
    Measure.dirac_apply' t MeasurableSet.univ]; simp

/-- Scaled Dirac point mass `c • δ_x` on `[0, 1)` packaged as a `FiniteMeasure`. -/
def scaledFiniteDiracIco (c : ℝ≥0) (x : Ico (0 : ℝ) 1) : FiniteMeasure (Ico (0 : ℝ) 1) :=
  ⟨(c : ℝ≥0∞) • Measure.dirac x, ⟨by simp⟩⟩

theorem scaledFiniteDiracIco_def (c : ℝ≥0) (x : Ico (0 : ℝ) 1) :
    scaledFiniteDiracIco c x = ⟨(c : ℝ≥0∞) • Measure.dirac x, ⟨by simp⟩⟩ := rfl

theorem scaledFiniteDiracIco_toMeasure (c : ℝ≥0) (x : Ico (0 : ℝ) 1) :
    (scaledFiniteDiracIco c x : Measure (Ico (0 : ℝ) 1)) = (c : ℝ≥0∞) • Measure.dirac x := rfl

@[simp, grind =] theorem scaledFiniteDiracIco_one (x : Ico (0 : ℝ) 1) :
    scaledFiniteDiracIco 1 x = finiteDiracIco x := by
  ext E _; simp [scaledFiniteDiracIco_toMeasure, finiteDiracIco_toMeasure]

@[simp, grind =] theorem scaledFiniteDiracIco_zero (x : Ico (0 : ℝ) 1) :
    scaledFiniteDiracIco 0 x = 0 := by
  ext E _; simp [scaledFiniteDiracIco_toMeasure]

@[simp, grind =] theorem stateMass_scaledFiniteDiracIco (c : ℝ≥0) (x : Ico (0 : ℝ) 1) :
    stateMass (scaledFiniteDiracIco c x) = c := by
  rw [stateMass_def, scaledFiniteDiracIco_toMeasure, measureReal_def, smul_apply,
    Measure.dirac_apply' x MeasurableSet.univ, indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_one, ENNReal.coe_toReal]

@[simp, grind =] theorem toSignedMeasure_scaledFiniteDiracIco (c : ℝ≥0) (x : Ico (0 : ℝ) 1) :
    (scaledFiniteDiracIco c x : Measure (Ico (0 : ℝ) 1)).toSignedMeasure =
      (c : ℝ) • signedDiracIco x := by
  ext E hE
  rw [smul_apply, Measure.toSignedMeasure_apply_measurable hE,
    signedDiracIco_apply hE, scaledFiniteDiracIco_toMeasure, measureReal_def, smul_apply,
    Measure.dirac_apply' x hE, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, smul_eq_mul]
  by_cases hx : x ∈ E <;> simp [hx]

end DiracHelpers

/-! ### 2. Continuity in time and almost continuity in initial data under `phiSeminorm` -/

section PhiContinuity

private lemma toSignedMeasure_finiteZero {X : Type*} [MeasurableSpace X] :
    ((0 : FiniteMeasure X) : Measure X).toSignedMeasure = 0 := by
  ext E _; simp

private lemma integrable_mul_hatWeight {f : Ico (0 : ℝ) 1 → ℝ} (hf : f ∈ flatTestSet)
    (ν : Measure (Ico (0 : ℝ) 1)) [IsFiniteMeasure ν] :
    Integrable (fun x ↦ f x * hatWeight x) ν := by
  have hcont : Continuous (fun x : Ico (0 : ℝ) 1 ↦ f x * hatWeight x) :=
    (continuous_of_mem_flatTestSet hf).mul (continuous_hatWeight.comp continuous_subtype_val)
  refine Integrable.of_bound hcont.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul (abs_le_one_of_mem_flatTestSet hf x)
    (by rw [abs_of_nonneg (hatWeight_nonneg x)]; exact hatWeight_le_one x)
    (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

private lemma integral_lagrangianSolution_mul_hatWeight {L T : ℝ} {α : ℝ → ℝ}
    (hα : IsVelocityLaw α L) (hT : 0 ≤ T) (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1))
    (μ : FiniteMeasure (Ioc (0 : ℝ) T)) (t : Icc (0 : ℝ) T) {f : Ico (0 : ℝ) 1 → ℝ}
    (hf : f ∈ flatTestSet) :
    ∫ x : Ico (0 : ℝ) 1, f x * hatWeight x ∂(lagrangianSolution hα hT ρ₀ μ t : Measure _) =
      (∫ x₀ : Ico (0 : ℝ) 1,
        (if hy : (x₀ : ℝ) + lagrangianCharCurve hα hT ρ₀ μ t ∈ Ico (0 : ℝ) 1 then
          f ⟨(x₀ : ℝ) + lagrangianCharCurve hα hT ρ₀ μ t, hy⟩ *
            hatWeight ((x₀ : ℝ) + lagrangianCharCurve hα hT ρ₀ μ t)
        else 0) ∂(ρ₀ : Measure _)) +
      ∫ s : Ioc (0 : ℝ) T in {s : Ioc (0 : ℝ) T | (s : ℝ) ≤ (t : ℝ)},
        (if hy : lagrangianCharCurve hα hT ρ₀ μ t -
            IccExtend hT (lagrangianCharCurve hα hT ρ₀ μ) (s : ℝ) ∈ Ico (0 : ℝ) 1 then
          f ⟨lagrangianCharCurve hα hT ρ₀ μ t -
              IccExtend hT (lagrangianCharCurve hα hT ρ₀ μ) (s : ℝ), hy⟩ *
            hatWeight (lagrangianCharCurve hα hT ρ₀ μ t -
              IccExtend hT (lagrangianCharCurve hα hT ρ₀ μ) (s : ℝ))
        else 0) ∂(μ : Measure _) := by
  let ξ := lagrangianCharCurve hα hT ρ₀ μ
  have h0e : IccExtend hT (lagrangianCharCurve hα hT ρ₀ μ) 0 = 0 := by
    rw [IccExtend_of_mem hT _ (left_mem_Icc.mpr hT), lagrangianCharCurve_zero]
  have hte : IccExtend hT (lagrangianCharCurve hα hT ρ₀ μ) (t : ℝ) =
      lagrangianCharCurve hα hT ρ₀ μ t :=
    IccExtend_of_mem hT _ t.2
  have hx_meas : AEMeasurable
      (fun x₀ : Ico (0 : ℝ) 1 ↦ lagrangianSemiflow hα hT ρ₀ μ (t : ℝ) 0 (x₀ : ℝ))
      (ρ₀ : Measure _) := by
    have hfun : (fun x₀ : Ico (0 : ℝ) 1 ↦ lagrangianSemiflow hα hT ρ₀ μ (t : ℝ) 0 (x₀ : ℝ)) =
        fun x₀ : Ico (0 : ℝ) 1 ↦ (x₀ : ℝ) + ξ t := by
      ext x₀; rw [lagrangianSemiflow_def, h0e, hte, sub_zero]
    rw [hfun]
    exact (continuous_subtype_val.add continuous_const).measurable.aemeasurable
  have hs_meas : AEMeasurable
      (fun s : Ioc (0 : ℝ) T ↦ lagrangianSemiflow hα hT ρ₀ μ (t : ℝ) (s : ℝ) 0)
      ((μ : Measure _).restrict {s : Ioc (0 : ℝ) T | (s : ℝ) ≤ (t : ℝ)}) := by
    have hfun : (fun s : Ioc (0 : ℝ) T ↦ lagrangianSemiflow hα hT ρ₀ μ (t : ℝ) (s : ℝ) 0) =
        fun s : Ioc (0 : ℝ) T ↦ ξ t - IccExtend hT ξ (s : ℝ) := by
      ext s; rw [lagrangianSemiflow_def, zero_add, hte]
    rw [hfun]
    exact (continuous_const.sub ((ξ.IccExtend hT).continuous.comp
      continuous_subtype_val)).measurable.aemeasurable
  have hg_meas : Measurable fun x : Ico (0 : ℝ) 1 ↦ f x * hatWeight x :=
    (measurable_of_mem_flatTestSet hf).mul
      (continuous_hatWeight.comp continuous_subtype_val).measurable
  have hg_bd (x : Ico (0 : ℝ) 1) : |f x * hatWeight x| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul (abs_le_one_of_mem_flatTestSet hf x)
      (by rw [abs_of_nonneg (hatWeight_nonneg x)]; exact hatWeight_le_one x)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  rw [lagrangianSolution_eq_pushforwardState,
    pushforwardState_integral hx_meas hs_meas hg_meas hg_bd]
  simp_rw [lagrangianSemiflow_def, h0e, hte, sub_zero, zero_add]

private lemma integrable_dite_mul_hatWeight {f : Ico (0 : ℝ) 1 → ℝ} (hf : f ∈ flatTestSet)
    {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [IsFiniteMeasure ν] {u : Y → ℝ}
    (hu : Measurable u) :
    Integrable (fun y ↦ if h : u y ∈ Ico (0 : ℝ) 1 then f ⟨u y, h⟩ * hatWeight (u y) else 0)
      ν := by
  have hm : Measurable
      (fun y : ℝ ↦ if h : y ∈ Ico (0 : ℝ) 1 then f ⟨y, h⟩ * hatWeight y else 0) :=
    (lipschitzWith_two_dite_mul_hatWeight hf).continuous.measurable
  refine Integrable.of_bound (hm.comp hu).aestronglyMeasurable 1 (ae_of_all _ fun y ↦ ?_)
  have hmem := dite_mul_hatWeight_mem_Icc hf (u y)
  rw [Real.norm_eq_abs, abs_of_nonneg hmem.1]
  exact hmem.2

private lemma abs_dite_mul_hatWeight_sub_le {f : Ico (0 : ℝ) 1 → ℝ} (hf : f ∈ flatTestSet)
    (y₁ y₂ : ℝ) :
    |(if h : y₁ ∈ Ico (0 : ℝ) 1 then f ⟨y₁, h⟩ * hatWeight y₁ else 0) -
      (if h : y₂ ∈ Ico (0 : ℝ) 1 then f ⟨y₂, h⟩ * hatWeight y₂ else 0)| ≤ 2 * |y₁ - y₂| := by
  simpa [Real.dist_eq, NNReal.coe_ofNat] using
    (lipschitzWith_two_dite_mul_hatWeight hf).dist_le_mul y₁ y₂

private lemma lagrangianCharCurve_sub_nonneg_le {L T : ℝ} {α : ℝ → ℝ} (hα : IsVelocityLaw α L)
    (hT : 0 ≤ T) (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)) (μ : FiniteMeasure (Ioc (0 : ℝ) T))
    {s t : Icc (0 : ℝ) T} (hst : (s : ℝ) ≤ t) :
    0 ≤ lagrangianCharCurve hα hT ρ₀ μ t - lagrangianCharCurve hα hT ρ₀ μ s ∧
      lagrangianCharCurve hα hT ρ₀ μ t - lagrangianCharCurve hα hT ρ₀ μ s ≤ (t : ℝ) - s := by
  have hb := lagrangianCharCurve_sub_bounds hα hT ρ₀ μ hst
  exact ⟨le_trans (mul_nonneg (hα.vmin_pos ρ₀ μ).le (sub_nonneg.mpr hst)) hb.1, hb.2⟩

/-- Global quantitative Lipschitz continuity in time of `lagrangianSolution` under `phiSeminorm`:
`phiSeminorm (Φ t₁ - Φ t₂) ≤ 2 * (stateMass ρ₀ + influxMass μ) * |(t₁ : ℝ) - t₂|`
for all `t₁, t₂ ∈ [0, T]`. -/
theorem phiSeminorm_lagrangianSolution_sub_le {L T : ℝ} {α : ℝ → ℝ} (hα : IsVelocityLaw α L)
    (hT : 0 ≤ T) (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)) (μ : FiniteMeasure (Ioc (0 : ℝ) T))
    (t₁ t₂ : Icc (0 : ℝ) T) :
    phiSeminorm
        ((lagrangianSolution hα hT ρ₀ μ t₁ : Measure (Ico (0 : ℝ) 1)).toSignedMeasure -
          (lagrangianSolution hα hT ρ₀ μ t₂ : Measure (Ico (0 : ℝ) 1)).toSignedMeasure) ≤
      2 * (stateMass ρ₀ + influxMass μ) * |(t₁ : ℝ) - t₂| := by
  let Φ := lagrangianSolution hα hT ρ₀ μ
  let ξ := lagrangianCharCurve hα hT ρ₀ μ
  wlog hle : (t₂ : ℝ) ≤ t₁ generalizing t₁ t₂
  · rw [abs_sub_comm, show ((Φ t₁ : Measure (Ico (0 : ℝ) 1)).toSignedMeasure -
        (Φ t₂ : Measure (Ico (0 : ℝ) 1)).toSignedMeasure) =
      -((Φ t₂ : Measure (Ico (0 : ℝ) 1)).toSignedMeasure -
        (Φ t₁ : Measure (Ico (0 : ℝ) 1)).toSignedMeasure) from (neg_sub _ _).symm,
      map_neg_eq_map]
    exact this t₂ t₁ (le_of_not_ge hle)
  rw [phiSeminorm_le_iff]; intro f hf
  let F : ℝ → ℝ := fun y ↦ if h : y ∈ Ico (0 : ℝ) 1 then f ⟨y, h⟩ * hatWeight y else 0
  have hF_lip (y₁ y₂ : ℝ) : |F y₁ - F y₂| ≤ 2 * |y₁ - y₂| :=
    abs_dite_mul_hatWeight_sub_le hf y₁ y₂
  have hF_zero : F 0 = 0 := dite_mul_hatWeight_zero f
  have hξ_sub := lagrangianCharCurve_sub_nonneg_le hα hT ρ₀ μ hle
  have hξ_abs : |ξ t₁ - ξ t₂| ≤ (t₁ : ℝ) - t₂ := by
    rw [abs_of_nonneg hξ_sub.1]; exact hξ_sub.2
  rw [VectorMeasure.integral_mul_toSignedMeasure_sub
    (integrable_mul_hatWeight hf _) (integrable_mul_hatWeight hf _),
    integral_lagrangianSolution_mul_hatWeight hα hT ρ₀ μ t₁ hf,
    integral_lagrangianSolution_mul_hatWeight hα hT ρ₀ μ t₂ hf]
  let S₁ : Set (Ioc (0 : ℝ) T) := {s | (s : ℝ) ≤ (t₁ : ℝ)}
  let S₂ : Set (Ioc (0 : ℝ) T) := {s | (s : ℝ) ≤ (t₂ : ℝ)}
  let S₁₂ : Set (Ioc (0 : ℝ) T) := {s | (t₂ : ℝ) < (s : ℝ) ∧ (s : ℝ) ≤ (t₁ : ℝ)}
  have hS₁₂_meas : MeasurableSet S₁₂ :=
    (measurableSet_Ioi.preimage measurable_subtype_coe).inter
      (measurableSet_Iic.preimage measurable_subtype_coe)
  have hS₁_eq : S₁ = S₂ ∪ S₁₂ := by
    ext s; simp only [S₁, S₂, S₁₂, mem_union, mem_ofPred_eq]
    exact ⟨fun hs ↦ (le_or_gt (s : ℝ) t₂).imp id fun hgt ↦ ⟨hgt, hs⟩,
      Or.rec (fun h ↦ h.trans hle) (fun h ↦ h.2)⟩
  have hdisj : Disjoint S₂ S₁₂ :=
    Set.disjoint_left.mpr fun _ h₂ h₁₂ ↦ not_lt_of_ge h₂ h₁₂.1
  have hint_ρ (t : Icc (0 : ℝ) T) :
      Integrable (fun x₀ : Ico (0 : ℝ) 1 ↦ F ((x₀ : ℝ) + ξ t)) (ρ₀ : Measure _) :=
    integrable_dite_mul_hatWeight hf _ (measurable_subtype_coe.add measurable_const)
  have hint_μ (t : Icc (0 : ℝ) T) (S : Set (Ioc (0 : ℝ) T)) :
      Integrable (fun s : Ioc (0 : ℝ) T ↦ F (ξ t - IccExtend hT ξ (s : ℝ)))
        ((μ : Measure _).restrict S) :=
    integrable_dite_mul_hatWeight hf _
      (measurable_const.sub ((ξ.IccExtend hT).continuous.measurable.comp measurable_subtype_coe))
  have hρ_bound :
      |(∫ x₀ : Ico (0 : ℝ) 1, F ((x₀ : ℝ) + ξ t₁) ∂(ρ₀ : Measure _)) -
        ∫ x₀ : Ico (0 : ℝ) 1, F ((x₀ : ℝ) + ξ t₂) ∂(ρ₀ : Measure _)| ≤
      2 * ((t₁ : ℝ) - t₂) * stateMass ρ₀ := by
    rw [← integral_sub (hint_ρ t₁) (hint_ρ t₂)]
    refine (abs_integral_le_integral_abs).trans ?_
    calc ∫ x₀ : Ico (0 : ℝ) 1, |F ((x₀ : ℝ) + ξ t₁) - F ((x₀ : ℝ) + ξ t₂)| ∂(ρ₀ : Measure _)
        ≤ ∫ _ : Ico (0 : ℝ) 1, (2 * ((t₁ : ℝ) - t₂)) ∂(ρ₀ : Measure _) := by
          refine integral_mono ((hint_ρ t₁).sub (hint_ρ t₂)).abs (integrable_const _) fun x₀ ↦ ?_
          have h1 := hF_lip ((x₀ : ℝ) + ξ t₁) ((x₀ : ℝ) + ξ t₂)
          rw [add_sub_add_left_eq_sub] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left hξ_abs zero_le_two)
      _ = 2 * ((t₁ : ℝ) - t₂) * stateMass ρ₀ := by
          rw [integral_const, smul_eq_mul, stateMass_def, mul_comm]
  have hμ_split :
      (∫ s in S₁, F (ξ t₁ - IccExtend hT ξ (s : ℝ)) ∂(μ : Measure _)) -
        (∫ s in S₂, F (ξ t₂ - IccExtend hT ξ (s : ℝ)) ∂(μ : Measure _)) =
      (∫ s in S₂, (F (ξ t₁ - IccExtend hT ξ (s : ℝ)) -
          F (ξ t₂ - IccExtend hT ξ (s : ℝ))) ∂(μ : Measure _)) +
        ∫ s in S₁₂, F (ξ t₁ - IccExtend hT ξ (s : ℝ)) ∂(μ : Measure _) := by
    have hu : (∫ s in S₁, F (ξ t₁ - IccExtend hT ξ (s : ℝ)) ∂(μ : Measure _)) =
        (∫ s in S₂, F (ξ t₁ - IccExtend hT ξ (s : ℝ)) ∂(μ : Measure _)) +
          ∫ s in S₁₂, F (ξ t₁ - IccExtend hT ξ (s : ℝ)) ∂(μ : Measure _) := by
      rw [hS₁_eq, setIntegral_union hdisj hS₁₂_meas (hint_μ t₁ S₂) (hint_μ t₁ S₁₂)]
    have hs : (∫ s in S₂, F (ξ t₁ - IccExtend hT ξ (s : ℝ)) ∂(μ : Measure _)) -
        (∫ s in S₂, F (ξ t₂ - IccExtend hT ξ (s : ℝ)) ∂(μ : Measure _)) =
        ∫ s in S₂, (F (ξ t₁ - IccExtend hT ξ (s : ℝ)) -
          F (ξ t₂ - IccExtend hT ξ (s : ℝ))) ∂(μ : Measure _) :=
      (integral_sub (hint_μ t₁ S₂) (hint_μ t₂ S₂)).symm
    linarith
  have hμ_b1 :
      |∫ s in S₂, (F (ξ t₁ - IccExtend hT ξ (s : ℝ)) -
          F (ξ t₂ - IccExtend hT ξ (s : ℝ))) ∂(μ : Measure _)| ≤
      2 * ((t₁ : ℝ) - t₂) * (μ : Measure _).real S₂ := by
    refine (abs_integral_le_integral_abs).trans ?_
    calc ∫ s in S₂, |F (ξ t₁ - IccExtend hT ξ (s : ℝ)) -
            F (ξ t₂ - IccExtend hT ξ (s : ℝ))| ∂(μ : Measure _)
        ≤ ∫ _ in S₂, (2 * ((t₁ : ℝ) - t₂)) ∂(μ : Measure _) := by
          refine integral_mono ((hint_μ t₁ S₂).sub (hint_μ t₂ S₂)).abs (integrable_const _)
            fun s ↦ ?_
          have h1 := hF_lip (ξ t₁ - IccExtend hT ξ (s : ℝ)) (ξ t₂ - IccExtend hT ξ (s : ℝ))
          rw [sub_sub_sub_cancel_right] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left hξ_abs zero_le_two)
      _ = 2 * ((t₁ : ℝ) - t₂) * (μ : Measure _).real S₂ := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hμ_b2 :
      |∫ s in S₁₂, F (ξ t₁ - IccExtend hT ξ (s : ℝ)) ∂(μ : Measure _)| ≤
      2 * ((t₁ : ℝ) - t₂) * (μ : Measure _).real S₁₂ := by
    refine (abs_integral_le_integral_abs).trans ?_
    calc ∫ s in S₁₂, |F (ξ t₁ - IccExtend hT ξ (s : ℝ))| ∂(μ : Measure _)
        ≤ ∫ _ in S₁₂, (2 * ((t₁ : ℝ) - t₂)) ∂(μ : Measure _) := by
          refine setIntegral_mono_on (hint_μ t₁ S₁₂).abs (integrable_const _) hS₁₂_meas
            fun s hs ↦ ?_
          have hsIcc : (s : ℝ) ∈ Icc (0 : ℝ) T := Ioc_subset_Icc_self s.2
          have hs_sub := lagrangianCharCurve_sub_nonneg_le hα hT ρ₀ μ
            (s := ⟨s.1, hsIcc⟩) (t := t₁) hs.2
          have heq : IccExtend hT ξ (s : ℝ) = ξ ⟨s.1, hsIcc⟩ := IccExtend_of_mem hT ξ hsIcc
          have h1 := hF_lip (ξ t₁ - IccExtend hT ξ (s : ℝ)) 0
          rw [hF_zero, sub_zero, sub_zero] at h1
          have h2 : |ξ t₁ - IccExtend hT ξ (s : ℝ)| = ξ t₁ - ξ ⟨s.1, hsIcc⟩ := by
            rw [heq, abs_of_nonneg hs_sub.1]
          have hts : (t₁ : ℝ) - (s : ℝ) ≤ (t₁ : ℝ) - (t₂ : ℝ) := by linarith [hs.1]
          have hdiff : ξ t₁ - ξ ⟨s.1, hsIcc⟩ ≤ (t₁ : ℝ) - (t₂ : ℝ) := hs_sub.2.trans hts
          exact h1.trans (by rw [h2]; exact mul_le_mul_of_nonneg_left hdiff zero_le_two)
      _ = 2 * ((t₁ : ℝ) - t₂) * (μ : Measure _).real S₁₂ := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hμ_mass : (μ : Measure _).real S₂ + (μ : Measure _).real S₁₂ ≤ influxMass μ := by
    rw [← measureReal_union hdisj hS₁₂_meas, ← hS₁_eq, influxMass_def]
    exact measureReal_mono (subset_univ _)
  have hμ_bound :
      |(∫ s in S₁, F (ξ t₁ - IccExtend hT ξ (s : ℝ)) ∂(μ : Measure _)) -
        (∫ s in S₂, F (ξ t₂ - IccExtend hT ξ (s : ℝ)) ∂(μ : Measure _))| ≤
      2 * ((t₁ : ℝ) - t₂) * influxMass μ := by
    rw [hμ_split]
    have hadd := abs_add_le
      (∫ s in S₂, (F (ξ t₁ - IccExtend hT ξ (s : ℝ)) -
        F (ξ t₂ - IccExtend hT ξ (s : ℝ))) ∂(μ : Measure _))
      (∫ s in S₁₂, F (ξ t₁ - IccExtend hT ξ (s : ℝ)) ∂(μ : Measure _))
    calc |∫ s in S₂, (F (ξ t₁ - IccExtend hT ξ (s : ℝ)) -
            F (ξ t₂ - IccExtend hT ξ (s : ℝ))) ∂(μ : Measure _) +
            ∫ s in S₁₂, F (ξ t₁ - IccExtend hT ξ (s : ℝ)) ∂(μ : Measure _)|
        ≤ 2 * ((t₁ : ℝ) - t₂) * (μ : Measure _).real S₂ +
            2 * ((t₁ : ℝ) - t₂) * (μ : Measure _).real S₁₂ := hadd.trans (add_le_add hμ_b1 hμ_b2)
      _ = 2 * ((t₁ : ℝ) - t₂) * ((μ : Measure _).real S₂ + (μ : Measure _).real S₁₂) := by ring
      _ ≤ 2 * ((t₁ : ℝ) - t₂) * influxMass μ :=
          mul_le_mul_of_nonneg_left hμ_mass (mul_nonneg zero_le_two (sub_nonneg.mpr hle))
  rw [abs_of_nonneg (sub_nonneg.mpr hle)]
  have hsplit_all :
      (∫ x₀ : Ico (0 : ℝ) 1, F ((x₀ : ℝ) + ξ t₁) ∂(ρ₀ : Measure _) +
          ∫ s in S₁, F (ξ t₁ - IccExtend hT ξ (s : ℝ)) ∂(μ : Measure _)) -
        (∫ x₀ : Ico (0 : ℝ) 1, F ((x₀ : ℝ) + ξ t₂) ∂(ρ₀ : Measure _) +
          ∫ s in S₂, F (ξ t₂ - IccExtend hT ξ (s : ℝ)) ∂(μ : Measure _)) =
      (∫ x₀ : Ico (0 : ℝ) 1, F ((x₀ : ℝ) + ξ t₁) ∂(ρ₀ : Measure _) -
          ∫ x₀ : Ico (0 : ℝ) 1, F ((x₀ : ℝ) + ξ t₂) ∂(ρ₀ : Measure _)) +
        (∫ s in S₁, F (ξ t₁ - IccExtend hT ξ (s : ℝ)) ∂(μ : Measure _) -
          ∫ s in S₂, F (ξ t₂ - IccExtend hT ξ (s : ℝ)) ∂(μ : Measure _)) := by ring
  rw [hsplit_all]
  calc |((∫ x₀ : Ico (0 : ℝ) 1, F ((x₀ : ℝ) + ξ t₁) ∂(ρ₀ : Measure _) -
          ∫ x₀ : Ico (0 : ℝ) 1, F ((x₀ : ℝ) + ξ t₂) ∂(ρ₀ : Measure _)) +
        (∫ s in S₁, F (ξ t₁ - IccExtend hT ξ (s : ℝ)) ∂(μ : Measure _) -
          ∫ s in S₂, F (ξ t₂ - IccExtend hT ξ (s : ℝ)) ∂(μ : Measure _)))|
      ≤ |∫ x₀ : Ico (0 : ℝ) 1, F ((x₀ : ℝ) + ξ t₁) ∂(ρ₀ : Measure _) -
          ∫ x₀ : Ico (0 : ℝ) 1, F ((x₀ : ℝ) + ξ t₂) ∂(ρ₀ : Measure _)| +
        |∫ s in S₁, F (ξ t₁ - IccExtend hT ξ (s : ℝ)) ∂(μ : Measure _) -
          ∫ s in S₂, F (ξ t₂ - IccExtend hT ξ (s : ℝ)) ∂(μ : Measure _)| := abs_add_le _ _
    _ ≤ 2 * ((t₁ : ℝ) - t₂) * stateMass ρ₀ + 2 * ((t₁ : ℝ) - t₂) * influxMass μ :=
        add_le_add hρ_bound hμ_bound
    _ = 2 * (stateMass ρ₀ + influxMass μ) * ((t₁ : ℝ) - t₂) := by ring

/-- Continuity in time `t ↦ Φ t` of the global Lagrangian solution under `phiSeminorm`. -/
theorem phiSeminorm_lagrangianSolution_continuous {L T : ℝ} {α : ℝ → ℝ} (hα : IsVelocityLaw α L)
    (hT : 0 ≤ T) (ρ₀ : FiniteMeasure (Ico (0 : ℝ) 1)) (μ : FiniteMeasure (Ioc (0 : ℝ) T)) :
    ∀ t₀ : Icc (0 : ℝ) T, ∀ ε > 0, ∃ δ > 0, ∀ t : Icc (0 : ℝ) T, |(t : ℝ) - t₀| < δ →
      phiSeminorm
        ((lagrangianSolution hα hT ρ₀ μ t : Measure (Ico (0 : ℝ) 1)).toSignedMeasure -
          (lagrangianSolution hα hT ρ₀ μ t₀ : Measure (Ico (0 : ℝ) 1)).toSignedMeasure) < ε := by
  intro t₀ ε hε
  let K : ℝ := 2 * (stateMass ρ₀ + influxMass μ) + 1
  have hK : 0 < K := by linarith [stateMass_nonneg ρ₀, influxMass_nonneg μ]
  refine ⟨ε / K, div_pos hε hK, fun t ht ↦ ?_⟩
  refine (phiSeminorm_lagrangianSolution_sub_le hα hT ρ₀ μ t t₀).trans_lt ?_
  calc 2 * (stateMass ρ₀ + influxMass μ) * |(t : ℝ) - t₀|
      ≤ K * |(t : ℝ) - t₀| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ < K * (ε / K) := mul_lt_mul_of_pos_left ht hK
    _ = ε := mul_div_cancel₀ ε hK.ne'

/-- Quantitative small-time initial-data stability bound under `phiSeminorm`:
`phiSeminorm (Φ₁ t - Φ₀ t) ≤ phiSeminorm (ρ₁ - ρ₀) + 2 * (stateMass ρ₁ + stateMass ρ₀ +
influxMass μ) * t` for all `t ∈ [0, T]`. -/
theorem phiSeminorm_lagrangianSolution_sub_initial_le {L T : ℝ} {α : ℝ → ℝ}
    (hα : IsVelocityLaw α L) (hT : 0 ≤ T) (μ : FiniteMeasure (Ioc (0 : ℝ) T))
    (ρ₀ ρ₁ : FiniteMeasure (Ico (0 : ℝ) 1)) (t : Icc (0 : ℝ) T) :
    phiSeminorm
        ((lagrangianSolution hα hT ρ₁ μ t : Measure (Ico (0 : ℝ) 1)).toSignedMeasure -
          (lagrangianSolution hα hT ρ₀ μ t : Measure (Ico (0 : ℝ) 1)).toSignedMeasure) ≤
      phiSeminorm
          ((ρ₁ : Measure (Ico (0 : ℝ) 1)).toSignedMeasure -
            (ρ₀ : Measure (Ico (0 : ℝ) 1)).toSignedMeasure) +
        2 * (stateMass ρ₁ + stateMass ρ₀ + influxMass μ) * (t : ℝ) := by
  let ξ₀ := lagrangianCharCurve hα hT ρ₀ μ
  let ξ₁ := lagrangianCharCurve hα hT ρ₁ μ
  rw [phiSeminorm_le_iff]; intro f hf
  let F : ℝ → ℝ := fun y ↦ if h : y ∈ Ico (0 : ℝ) 1 then f ⟨y, h⟩ * hatWeight y else 0
  have hF_lip (y₁ y₂ : ℝ) : |F y₁ - F y₂| ≤ 2 * |y₁ - y₂| :=
    abs_dite_mul_hatWeight_sub_le hf y₁ y₂
  have hF_coe (x₀ : Ico (0 : ℝ) 1) : F (x₀ : ℝ) = f x₀ * hatWeight x₀ := by
    simp only [F, x₀.2, ↓reduceDIte]
  have hξ₀_bd := lagrangianCharCurve_sub_nonneg_le hα hT ρ₀ μ
    (s := ⟨0, left_mem_Icc.mpr hT⟩) (t := t) t.2.1
  have hξ₁_bd := lagrangianCharCurve_sub_nonneg_le hα hT ρ₁ μ
    (s := ⟨0, left_mem_Icc.mpr hT⟩) (t := t) t.2.1
  rw [lagrangianCharCurve_zero] at hξ₀_bd hξ₁_bd
  rw [sub_zero, sub_zero] at hξ₀_bd hξ₁_bd
  rw [VectorMeasure.integral_mul_toSignedMeasure_sub
    (integrable_mul_hatWeight hf _) (integrable_mul_hatWeight hf _),
    integral_lagrangianSolution_mul_hatWeight hα hT ρ₁ μ t hf,
    integral_lagrangianSolution_mul_hatWeight hα hT ρ₀ μ t hf]
  have hinit_int (ρ : FiniteMeasure (Ico (0 : ℝ) 1)) :
      Integrable (fun x₀ : Ico (0 : ℝ) 1 ↦ F (x₀ : ℝ)) (ρ : Measure _) := by
    simpa only [hF_coe] using integrable_mul_hatWeight hf (ρ : Measure _)
  have hshift_int (ρ : FiniteMeasure (Ico (0 : ℝ) 1)) (ξ : C(Icc (0 : ℝ) T, ℝ)) :
      Integrable (fun x₀ : Ico (0 : ℝ) 1 ↦ F ((x₀ : ℝ) + ξ t)) (ρ : Measure _) :=
    integrable_dite_mul_hatWeight hf _ (measurable_subtype_coe.add measurable_const)
  have hphi_term :
      |(∫ x₀ : Ico (0 : ℝ) 1, F (x₀ : ℝ) ∂(ρ₁ : Measure _)) -
        ∫ x₀ : Ico (0 : ℝ) 1, F (x₀ : ℝ) ∂(ρ₀ : Measure _)| ≤
      phiSeminorm ((ρ₁ : Measure (Ico (0 : ℝ) 1)).toSignedMeasure -
        (ρ₀ : Measure (Ico (0 : ℝ) 1)).toSignedMeasure) := by
    simp_rw [hF_coe]
    rw [← VectorMeasure.integral_mul_toSignedMeasure_sub
      (integrable_mul_hatWeight hf _) (integrable_mul_hatWeight hf _)]
    exact le_phiSeminorm_of_mem_flatTestSet _ hf
  have hshift_bound (ρ : FiniteMeasure (Ico (0 : ℝ) 1))
      (hξ_nn : 0 ≤ lagrangianCharCurve hα hT ρ μ t)
      (hξ_le : lagrangianCharCurve hα hT ρ μ t ≤ (t : ℝ)) :
      |∫ x₀ : Ico (0 : ℝ) 1, F ((x₀ : ℝ) + lagrangianCharCurve hα hT ρ μ t) ∂(ρ : Measure _) -
        ∫ x₀ : Ico (0 : ℝ) 1, F (x₀ : ℝ) ∂(ρ : Measure _)| ≤
      2 * stateMass ρ * (t : ℝ) := by
    rw [← integral_sub (hshift_int ρ _) (hinit_int ρ)]
    refine (abs_integral_le_integral_abs).trans ?_
    calc ∫ x₀ : Ico (0 : ℝ) 1, |F ((x₀ : ℝ) + lagrangianCharCurve hα hT ρ μ t) - F (x₀ : ℝ)|
            ∂(ρ : Measure _)
        ≤ ∫ _ : Ico (0 : ℝ) 1, (2 * (t : ℝ)) ∂(ρ : Measure _) := by
          refine integral_mono ((hshift_int ρ _).sub (hinit_int ρ)).abs (integrable_const _)
            fun x₀ ↦ ?_
          have h1 := hF_lip ((x₀ : ℝ) + lagrangianCharCurve hα hT ρ μ t) (x₀ : ℝ)
          rw [add_sub_cancel_left, abs_of_nonneg hξ_nn] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left hξ_le zero_le_two)
      _ = 2 * stateMass ρ * (t : ℝ) := by
          rw [integral_const, smul_eq_mul, stateMass_def]; ring
  let S : Set (Ioc (0 : ℝ) T) := {s | (s : ℝ) ≤ (t : ℝ)}
  have hS_meas : MeasurableSet S := measurableSet_Iic.preimage measurable_subtype_coe
  have hμ_int (ξ : C(Icc (0 : ℝ) T, ℝ)) :
      Integrable (fun s : Ioc (0 : ℝ) T ↦ F (ξ t - IccExtend hT ξ (s : ℝ)))
        ((μ : Measure _).restrict S) :=
    integrable_dite_mul_hatWeight hf _
      (measurable_const.sub ((ξ.IccExtend hT).continuous.measurable.comp measurable_subtype_coe))
  have hμ_bound :
      |(∫ s in S, F (ξ₁ t - IccExtend hT ξ₁ (s : ℝ)) ∂(μ : Measure _)) -
        ∫ s in S, F (ξ₀ t - IccExtend hT ξ₀ (s : ℝ)) ∂(μ : Measure _)| ≤
      2 * influxMass μ * (t : ℝ) := by
    rw [← integral_sub (hμ_int ξ₁) (hμ_int ξ₀)]
    refine (abs_integral_le_integral_abs).trans ?_
    calc ∫ s in S, |F (ξ₁ t - IccExtend hT ξ₁ (s : ℝ)) -
            F (ξ₀ t - IccExtend hT ξ₀ (s : ℝ))| ∂(μ : Measure _)
        ≤ ∫ _ in S, (2 * (t : ℝ)) ∂(μ : Measure _) := by
          refine setIntegral_mono_on ((hμ_int ξ₁).sub (hμ_int ξ₀)).abs (integrable_const _)
            hS_meas fun s hs ↦ ?_
          have hsIcc : (s : ℝ) ∈ Icc (0 : ℝ) T := Ioc_subset_Icc_self s.2
          have hb₀ := lagrangianCharCurve_sub_nonneg_le hα hT ρ₀ μ (s := ⟨s.1, hsIcc⟩) (t := t) hs
          have hb₁ := lagrangianCharCurve_sub_nonneg_le hα hT ρ₁ μ (s := ⟨s.1, hsIcc⟩) (t := t) hs
          have he₀ : IccExtend hT ξ₀ (s : ℝ) = ξ₀ ⟨s.1, hsIcc⟩ := IccExtend_of_mem hT ξ₀ hsIcc
          have he₁ : IccExtend hT ξ₁ (s : ℝ) = ξ₁ ⟨s.1, hsIcc⟩ := IccExtend_of_mem hT ξ₁ hsIcc
          have hA : 0 ≤ ξ₁ t - IccExtend hT ξ₁ (s : ℝ) ∧
              ξ₁ t - IccExtend hT ξ₁ (s : ℝ) ≤ (t : ℝ) := by
            rw [he₁]; exact ⟨hb₁.1, by linarith [hb₁.2, s.2.1]⟩
          have hB : 0 ≤ ξ₀ t - IccExtend hT ξ₀ (s : ℝ) ∧
              ξ₀ t - IccExtend hT ξ₀ (s : ℝ) ≤ (t : ℝ) := by
            rw [he₀]; exact ⟨hb₀.1, by linarith [hb₀.2, s.2.1]⟩
          have hdiff : |(ξ₁ t - IccExtend hT ξ₁ (s : ℝ)) -
              (ξ₀ t - IccExtend hT ξ₀ (s : ℝ))| ≤ (t : ℝ) :=
            abs_le.mpr ⟨by linarith [hA.1, hB.2], by linarith [hA.2, hB.1]⟩
          exact (hF_lip _ _).trans (mul_le_mul_of_nonneg_left hdiff zero_le_two)
      _ = 2 * (μ : Measure _).real S * (t : ℝ) := by
          rw [setIntegral_const, smul_eq_mul]; ring
      _ ≤ 2 * influxMass μ * (t : ℝ) := by
          rw [influxMass_def]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (measureReal_mono (subset_univ _)) zero_le_two) t.2.1
  have hdecomp :
      (∫ x₀ : Ico (0 : ℝ) 1, F ((x₀ : ℝ) + ξ₁ t) ∂(ρ₁ : Measure _) +
          ∫ s in S, F (ξ₁ t - IccExtend hT ξ₁ (s : ℝ)) ∂(μ : Measure _)) -
        (∫ x₀ : Ico (0 : ℝ) 1, F ((x₀ : ℝ) + ξ₀ t) ∂(ρ₀ : Measure _) +
          ∫ s in S, F (ξ₀ t - IccExtend hT ξ₀ (s : ℝ)) ∂(μ : Measure _)) =
      (∫ x₀ : Ico (0 : ℝ) 1, F (x₀ : ℝ) ∂(ρ₁ : Measure _) -
          ∫ x₀ : Ico (0 : ℝ) 1, F (x₀ : ℝ) ∂(ρ₀ : Measure _)) +
        (∫ x₀ : Ico (0 : ℝ) 1, F ((x₀ : ℝ) + ξ₁ t) ∂(ρ₁ : Measure _) -
          ∫ x₀ : Ico (0 : ℝ) 1, F (x₀ : ℝ) ∂(ρ₁ : Measure _)) -
        (∫ x₀ : Ico (0 : ℝ) 1, F ((x₀ : ℝ) + ξ₀ t) ∂(ρ₀ : Measure _) -
          ∫ x₀ : Ico (0 : ℝ) 1, F (x₀ : ℝ) ∂(ρ₀ : Measure _)) +
        (∫ s in S, F (ξ₁ t - IccExtend hT ξ₁ (s : ℝ)) ∂(μ : Measure _) -
          ∫ s in S, F (ξ₀ t - IccExtend hT ξ₀ (s : ℝ)) ∂(μ : Measure _)) := by ring
  rw [hdecomp]
  have h1 := hshift_bound ρ₁ hξ₁_bd.1 hξ₁_bd.2
  have h2 := hshift_bound ρ₀ hξ₀_bd.1 hξ₀_bd.2
  set A := ∫ x₀ : Ico (0 : ℝ) 1, F (x₀ : ℝ) ∂(ρ₁ : Measure _) -
    ∫ x₀ : Ico (0 : ℝ) 1, F (x₀ : ℝ) ∂(ρ₀ : Measure _)
  set B := ∫ x₀ : Ico (0 : ℝ) 1, F ((x₀ : ℝ) + ξ₁ t) ∂(ρ₁ : Measure _) -
    ∫ x₀ : Ico (0 : ℝ) 1, F (x₀ : ℝ) ∂(ρ₁ : Measure _)
  set C := ∫ x₀ : Ico (0 : ℝ) 1, F ((x₀ : ℝ) + ξ₀ t) ∂(ρ₀ : Measure _) -
    ∫ x₀ : Ico (0 : ℝ) 1, F (x₀ : ℝ) ∂(ρ₀ : Measure _)
  set D := ∫ s in S, F (ξ₁ t - IccExtend hT ξ₁ (s : ℝ)) ∂(μ : Measure _) -
    ∫ s in S, F (ξ₀ t - IccExtend hT ξ₀ (s : ℝ)) ∂(μ : Measure _)
  have htri1 := abs_add_le (A + B - C) D
  have htri2 := abs_sub (A + B) C
  have htri3 := abs_add_le A B
  calc |A + B - C + D|
      ≤ phiSeminorm ((ρ₁ : Measure _).toSignedMeasure - (ρ₀ : Measure _).toSignedMeasure) +
          2 * stateMass ρ₁ * (t : ℝ) + 2 * stateMass ρ₀ * (t : ℝ) +
          2 * influxMass μ * (t : ℝ) := by linarith
    _ = phiSeminorm ((ρ₁ : Measure _).toSignedMeasure - (ρ₀ : Measure _).toSignedMeasure) +
          2 * (stateMass ρ₁ + stateMass ρ₀ + influxMass μ) * (t : ℝ) := by ring

/-- Almost continuity in initial data under `phiSeminorm`: for any `ρ₀, ρ₁`, `μ`, and `ε > 0`,
there exist `δ > 0` and `τ > 0` such that `φ(ρ₁ - ρ₀) < δ` and `t < τ` imply
`φ(Φ₁ t - Φ₀ t) < ε`. -/
theorem exists_pos_phiSeminorm_lagrangianSolution_lt {L T : ℝ} {α : ℝ → ℝ}
    (hα : IsVelocityLaw α L) (hT : 0 ≤ T) (μ : FiniteMeasure (Ioc (0 : ℝ) T))
    (ρ₀ ρ₁ : FiniteMeasure (Ico (0 : ℝ) 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ τ > 0, ∀ t : Icc (0 : ℝ) T,
      phiSeminorm ((ρ₁ : Measure (Ico (0 : ℝ) 1)).toSignedMeasure -
        (ρ₀ : Measure (Ico (0 : ℝ) 1)).toSignedMeasure) < δ →
      (t : ℝ) < τ →
      phiSeminorm
        ((lagrangianSolution hα hT ρ₁ μ t : Measure (Ico (0 : ℝ) 1)).toSignedMeasure -
          (lagrangianSolution hα hT ρ₀ μ t : Measure (Ico (0 : ℝ) 1)).toSignedMeasure) < ε := by
  let K : ℝ := 2 * (stateMass ρ₁ + stateMass ρ₀ + influxMass μ) + 1
  have hK : 0 < K := by linarith [stateMass_nonneg ρ₁, stateMass_nonneg ρ₀, influxMass_nonneg μ]
  refine ⟨ε / 2, half_pos hε, (ε / 2) / K, div_pos (half_pos hε) hK, fun t hρ ht ↦ ?_⟩
  refine (phiSeminorm_lagrangianSolution_sub_initial_le hα hT μ ρ₀ ρ₁ t).trans_lt ?_
  have ht_bd : 2 * (stateMass ρ₁ + stateMass ρ₀ + influxMass μ) * (t : ℝ) < ε / 2 := by
    calc 2 * (stateMass ρ₁ + stateMass ρ₀ + influxMass μ) * (t : ℝ)
        ≤ K * (t : ℝ) := mul_le_mul_of_nonneg_right (by linarith) t.2.1
      _ < K * ((ε / 2) / K) := mul_lt_mul_of_pos_left ht hK
      _ = ε / 2 := mul_div_cancel₀ _ hK.ne'
  linarith

end PhiContinuity

end Papers.arxiv_1903_00797

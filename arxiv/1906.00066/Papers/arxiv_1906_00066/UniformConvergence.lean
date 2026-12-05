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

public import Papers.arxiv_1906_00066.DualErrorBounds

/-!
# Uniform Convergence of the Empirical Dual Objective (`eqn:JunifConv`)

This module combines `lem:dualConsistency1` (`UniformULLN`), `lem:dualConsistency2`, and repaired
`lem:dualConsistency3` (`DualErrorBounds`) via the triangle inequality to establish uniform
convergence in measure `(eqn:JunifConv)` of the empirical MSP and GEO dual objectives to
`mspDualObj` and `geoDualObj` over any compact $\ell_1$ ball `l1ClosedBall R`. Convergence in
measure is stated under `P_r.prod (Measure.infinitePi fun _ ↦ P)` for a pre-trained or
sample-split base score estimator `rHat` on an independent auxiliary space `(Ω_r, P_r)`.

## Main declarations

- `Papers.arxiv_1906_00066.tendstoInMeasure_sSup_mspEmpiricalDualObj_sub_mspDualObj`:
  full uniform convergence `(eqn:JunifConv)` of the empirical MSP dual objective on
  `l1ClosedBall R`.
- `Papers.arxiv_1906_00066.tendstoInMeasure_sSup_geoEmpiricalDualObj_sub_geoDualObj`:
  full uniform convergence `(eqn:JunifConv)` of the empirical GEO dual objective on
  `l1ClosedBall R`.

## Source correspondence

Corresponds to the asymptotic counterpart of `arXiv:1906.00066v3` (`20-1143.tex` Section 5.2 Eq.
`(eqn:JunifConv)`).

## Formalization notes

Uses joint `(A, r)` TV convergence and an independent `(Ω_r, P_r)` space (`20-1143.tex:571, 580`);
see `Theorem6DualConsistency.lean` for the finite-sample counterpart and `README.md`.
-/

public section

namespace Papers.arxiv_1906_00066

open Filter MeasureTheory Real Set
open scoped Topology ENNReal

section CombinedUniformConvergence

private lemma mspDualObj_eq_integral_knownA {Ω 𝒳 𝒜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [Fintype 𝒜] [DecidableEq 𝒜] [MeasurableSpace 𝒜]
    [MeasurableSingletonClass 𝒜] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) {A : Ω → 𝒜} (hA : Measurable A)
    (hA_pos : ∀ a, 0 < P.real {ω | A ω = a}) {attr : 𝒳 → 𝒜} (hattr : Measurable attr)
    (hA_eq : (fun ω ↦ attr (X ω)) =ᵐ[P] A) (r : 𝒳 → ℝ) (ε : ℝ) (lam : 𝒜 → ℝ) :
    mspDualObj P X A r ε lam =
      (∫ ω', dualSurrogate
          (∑ a : 𝒜, lam a * mspEmpiricalFeatureKnownA (fun a' ↦ P.real {ω | A ω = a'}) (A ω') a)
          (r (X ω')) ∂P) + ε * ∑ a : 𝒜, |lam a| := by
  rw [mspDualObj_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [mspMu_eq_mspMuKnownA_ae P hX hA hA_pos hattr hA_eq lam, hA_eq] with ω' hμ hae
  rw [hμ, mspMuKnownA_def, sum_mul_mspEmpiricalFeatureKnownA _ (fun a ↦ (hA_pos a).ne'), hae]

private lemma geoDualObj_eq_integral_knownA {Ω 𝒳 𝒜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [Fintype 𝒜] [DecidableEq 𝒜] [MeasurableSpace 𝒜]
    [MeasurableSingletonClass 𝒜] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → Fin 2} (hY : Measurable Y)
    {A : Ω → 𝒜} (hA : Measurable A) (hAY_pos : ∀ a y, 0 < P.real {ω | A ω = a ∧ Y ω = y})
    {attr : 𝒳 → 𝒜} (hattr : Measurable attr)
    (hA_eq : (fun ω ↦ attr (X ω)) =ᵐ[P] A) (ε : ℝ) (lam : 𝒜 × Fin 2 → ℝ) :
    geoDualObj P X Y A (origScore P X Y) ε lam =
      (∫ ω', dualSurrogate (∑ ay : 𝒜 × Fin 2, lam ay * geoEmpiricalFeatureKnownA
          (fun y ↦ P.real {ω | Y ω = y}) (condProbAGivenY P Y A)
          (A ω') (origScore P X Y (X ω')) ay) (origScore P X Y (X ω')) ∂P) +
        ε * ∑ ay : 𝒜 × Fin 2, |lam ay| := by
  have hY_pos : ∀ y : Fin 2, 0 < P.real {ω | Y ω = y} := fun y ↦ by
    have hne : (Set.univ : Set Ω).Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      have hu : P Set.univ = 0 := by rw [h, measure_empty]
      simp at hu
    obtain ⟨ω₀, _⟩ := hne
    exact lt_of_lt_of_le (hAY_pos (A ω₀) y) (measureReal_mono fun _ h ↦ h.2)
  have hAGY_pos : ∀ a y, 0 < condProbAGivenY P Y A a y := fun a y ↦ by
    rw [condProbAGivenY_def]
    exact div_pos (hAY_pos a y) (hY_pos y)
  rw [geoDualObj_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [geoMu_eq_geoMuKnownA_ae P hX hY hA hAY_pos hattr hA_eq lam, hA_eq]
    with ω' hμ hae
  rw [hμ, geoMuKnownA_def,
    sum_mul_geoEmpiricalFeatureKnownA _ _ (fun y ↦ (hY_pos y).ne') (fun a y ↦ (hAGY_pos a y).ne'),
    hae]
  have hcond : ∀ y : Fin 2,
      condProbY (origScore P X Y) y (X ω') =
        if y = 1 then origScore P X Y (X ω') else 1 - origScore P X Y (X ω') := fun y ↦ by
    fin_cases y
    · exact condProbY_zero _ _
    · exact condProbY_one _ _
  simp_rw [hcond]

/-- Full uniform convergence (`eqn:JunifConv`) of the empirical MSP dual objective to `mspDualObj`
over any compact $\ell_1$ ball `l1ClosedBall R` under `P_r.prod (Measure.infinitePi fun _ ↦ P)`,
assuming test-time-$A$ (`ass:Atrue`), bounded positive-probability estimates (`ass:pAY`), joint
total variation score consistency, and an independent / sample-split base score estimator `rHat`
on `(Ω_r, P_r)`. -/
theorem tendstoInMeasure_sSup_mspEmpiricalDualObj_sub_mspDualObj
    {Ω Ω_r 𝒳 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω_r] [MeasurableSpace 𝒳]
    [Fintype 𝒜] [DecidableEq 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsProbabilityMeasure P] (P_r : Measure Ω_r) [IsProbabilityMeasure P_r]
    {X : Ω → 𝒳} (hX : Measurable X) {A : Ω → 𝒜} (hA : Measurable A)
    {attr : 𝒳 → 𝒜} (hattr : Measurable attr) (hA_eq : (fun ω ↦ attr (X ω)) =ᵐ[P] A)
    {r : 𝒳 → ℝ} (hr_meas : Measurable r) (hr_mem : ∀ x, r x ∈ Icc 0 1)
    {rHat : ℕ → Ω_r → 𝒳 → ℝ} (hrHat_meas : ∀ n, Measurable (Function.uncurry (rHat n)))
    (hrHat_mem : ∀ n ω_r x, rHat n ω_r x ∈ Icc 0 1)
    (ε : ℝ) {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {pHatA : ℕ → Ω_r × (ℕ → Ω) → 𝒜 → ℝ} (hpHatA_mem : ∀ n p a, pHatA n p a ∈ Icc δ 1)
    (hA_ge : ∀ a : 𝒜, δ ≤ P.real {ω | A ω = a})
    (hpHatA_tendsto : ∀ a : 𝒜, TendstoInMeasure (P_r.prod (Measure.infinitePi fun _ : ℕ ↦ P))
      (fun n p ↦ pHatA n p a) atTop (fun _ ↦ P.real {ω | A ω = a}))
    (hrHat_tv : TendstoInMeasure P_r (fun n ω_r ↦
      MeasureTheory.tvDist (P.map (fun ω ↦ (A ω, rHat n ω_r (X ω))))
        (P.map (fun ω ↦ (A ω, r (X ω))))) atTop (fun _ ↦ 0)) :
    TendstoInMeasure (P_r.prod (Measure.infinitePi fun _ : ℕ ↦ P))
      (fun n p ↦ sSup ((fun lam : 𝒜 → ℝ ↦
        |empiricalDualObj (fun i : Fin n ↦ rHat n p.1 (X (p.2 i)))
            (fun i a ↦ mspEmpiricalFeatureKnownA (pHatA n p) (A (p.2 i)) a) ε lam -
          mspDualObj P X A r ε lam|) '' l1ClosedBall R))
      atTop (fun _ ↦ 0) := by
  have hrHat_p : ∀ n ω_r, Measurable (rHat n ω_r) :=
    fun n ω_r ↦ (hrHat_meas n).comp (measurable_const.prodMk measurable_id)
  have hpTrue : ∀ a : 𝒜, P.real {ω | A ω = a} ∈ Icc δ 1 := fun a ↦
    ⟨hA_ge a, (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩
  let T₁ : ℕ → Ω_r × (ℕ → Ω) → ℝ := fun n p ↦ sSup ((fun lam : 𝒜 → ℝ ↦
    |ProbabilityTheory.empiricalExpectation (fun i : Fin n ↦ p.2 i)
        (fun ω' ↦ dualSurrogate
          (∑ a : 𝒜, lam a * mspEmpiricalFeatureKnownA (pHatA n p) (A ω') a)
          (rHat n p.1 (X ω'))) -
      ∫ ω', dualSurrogate
          (∑ a : 𝒜, lam a * mspEmpiricalFeatureKnownA (pHatA n p) (A ω') a)
          (rHat n p.1 (X ω')) ∂P|) '' l1ClosedBall R)
  let T₂ : ℕ → Ω_r × (ℕ → Ω) → ℝ := fun n p ↦ sSup ((fun lam : 𝒜 → ℝ ↦
    |(∫ ω', dualSurrogate
          (∑ a : 𝒜, lam a * mspEmpiricalFeatureKnownA (pHatA n p) (A ω') a)
          (rHat n p.1 (X ω')) ∂P) -
      (∫ ω', dualSurrogate
          (∑ a : 𝒜, lam a * mspEmpiricalFeatureKnownA
            (fun a' ↦ P.real {ω | A ω = a'}) (A ω') a)
          (rHat n p.1 (X ω')) ∂P)|) '' l1ClosedBall R)
  let T₃ : ℕ → Ω_r × (ℕ → Ω) → ℝ := fun n p ↦ sSup ((fun lam : 𝒜 → ℝ ↦
    |(∫ ω', dualSurrogate
          (∑ a : 𝒜, lam a * mspEmpiricalFeatureKnownA
            (fun a' ↦ P.real {ω | A ω = a'}) (A ω') a)
          (rHat n p.1 (X ω')) ∂P) -
      (∫ ω', dualSurrogate
          (∑ a : 𝒜, lam a * mspEmpiricalFeatureKnownA
            (fun a' ↦ P.real {ω | A ω = a'}) (A ω') a)
          (r (X ω')) ∂P)|) '' l1ClosedBall R)
  have hT₁ := tendstoInMeasure_sSup_mspKnownA_empirical_sub_integral_of_est P P_r hX hA hrHat_meas
    hrHat_mem hR hδ hδ1 hpHatA_mem
  have hT₂ := tendstoInMeasure_sSup_mspKnownA_integral_est_sub_true P P_r hX hA hrHat_p hrHat_mem
    hR hδ hδ1 hpHatA_mem hA_ge hpHatA_tendsto
  have hT₃ := tendstoInMeasure_sSup_mspKnownA_rHat_sub_r P P_r hX hA hrHat_p hrHat_mem
    hr_meas hr_mem hR hδ hδ1 hA_ge hrHat_tv
  have hbound : ∀ (n : ℕ) (p : Ω_r × (ℕ → Ω)), 0 ≤ sSup ((fun lam : 𝒜 → ℝ ↦
      |empiricalDualObj (fun i : Fin n ↦ rHat n p.1 (X (p.2 i)))
          (fun i a ↦ mspEmpiricalFeatureKnownA (pHatA n p) (A (p.2 i)) a) ε lam -
        mspDualObj P X A r ε lam|) '' l1ClosedBall R) :=
    fun n p ↦ by refine Real.sSup_nonneg ?_; rintro _ ⟨lam, _, rfl⟩; exact abs_nonneg _
  have hle : ∀ (n : ℕ) (p : Ω_r × (ℕ → Ω)), sSup ((fun lam : 𝒜 → ℝ ↦
      |empiricalDualObj (fun i : Fin n ↦ rHat n p.1 (X (p.2 i)))
          (fun i a ↦ mspEmpiricalFeatureKnownA (pHatA n p) (A (p.2 i)) a) ε lam -
        mspDualObj P X A r ε lam|) '' l1ClosedBall R) ≤ T₁ n p + T₂ n p + T₃ n p := by
    intro n p
    refine csSup_le ⟨_, ⟨0, zero_mem_l1ClosedBall hR, rfl⟩⟩ ?_
    rintro _ ⟨lam, hlam, rfl⟩
    set a := ProbabilityTheory.empiricalExpectation (fun i : Fin n ↦ p.2 i)
      (fun ω' ↦ dualSurrogate
        (∑ j : 𝒜, lam j * mspEmpiricalFeatureKnownA (pHatA n p) (A ω') j)
        (rHat n p.1 (X ω')))
    set b := ∫ ω', dualSurrogate
      (∑ j : 𝒜, lam j * mspEmpiricalFeatureKnownA (pHatA n p) (A ω') j)
      (rHat n p.1 (X ω')) ∂P
    set c := ∫ ω', dualSurrogate
      (∑ j : 𝒜, lam j * mspEmpiricalFeatureKnownA
        (fun a' ↦ P.real {ω | A ω = a'}) (A ω') j)
      (rHat n p.1 (X ω')) ∂P
    set d := ∫ ω', dualSurrogate
      (∑ j : 𝒜, lam j * mspEmpiricalFeatureKnownA
        (fun a' ↦ P.real {ω | A ω = a'}) (A ω') j)
      (r (X ω')) ∂P
    set e := ε * ∑ j : 𝒜, |lam j|
    have hemp_eq : empiricalDualObj (fun i : Fin n ↦ rHat n p.1 (X (p.2 i)))
        (fun i j ↦ mspEmpiricalFeatureKnownA (pHatA n p) (A (p.2 i)) j) ε lam = a + e := by
      rw [empiricalDualObj_def]; rfl
    have hpop_eq : mspDualObj P X A r ε lam = d + e :=
      mspDualObj_eq_integral_knownA P hX hA (fun a ↦ hδ.trans_le (hA_ge a)) hattr hA_eq r ε lam
    have h1_le : |a - b| ≤ T₁ n p := by
      refine le_csSup ⟨2 * (Real.log 2 + R / δ), ?_⟩ ⟨lam, hlam, rfl⟩
      rintro _ ⟨lam', hlam', rfl⟩
      exact abs_empiricalExpectation_dualSurrogate_mspKnownA_le P hX hA (hrHat_p n p.1)
        (hrHat_mem n p.1) hR hδ hδ1 hlam' (hpHatA_mem n p) n p.2
    have h2_le : |b - c| ≤ T₂ n p := by
      refine le_csSup ⟨(R / δ ^ 2) * ∑ j : 𝒜, |pHatA n p j - P.real {ω | A ω = j}|, ?_⟩
        ⟨lam, hlam, rfl⟩
      rintro _ ⟨lam', hlam', rfl⟩
      exact abs_integral_mspKnownA_sub_le P hX hA (hrHat_p n p.1) (hrHat_mem n p.1) hR hδ hδ1
        hlam' (hpHatA_mem n p) hpTrue
    have h3_le : |c - d| ≤ T₃ n p := by
      refine le_csSup ⟨(Real.log 2 + R / δ) * MeasureTheory.tvDist
          (P.map (fun ω ↦ (A ω, rHat n p.1 (X ω)))) (P.map (fun ω ↦ (A ω, r (X ω)))), ?_⟩
        ⟨lam, hlam, rfl⟩
      rintro _ ⟨lam', hlam', rfl⟩
      exact abs_integral_mspKnownA_rHat_sub_r_le P hX hA (hrHat_p n p.1) (hrHat_mem n p.1)
        hr_meas hr_mem hδ hδ1 hlam' hpTrue
    have hsplit : (a + e) - (d + e) = (a - b) + (b - c) + (c - d) := by ring
    have htri : |empiricalDualObj (fun i : Fin n ↦ rHat n p.1 (X (p.2 i)))
          (fun i j ↦ mspEmpiricalFeatureKnownA (pHatA n p) (A (p.2 i)) j) ε lam -
        mspDualObj P X A r ε lam| ≤ |a - b| + |b - c| + |c - d| := by
      rw [hemp_eq, hpop_eq, hsplit]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    linarith
  exact tendstoInMeasure_zero_of_nonneg_le _ hbound hle
    (tendstoInMeasure_zero_add _ (tendstoInMeasure_zero_add _ hT₁ hT₂) hT₃)

/-- Full uniform convergence (`eqn:JunifConv`) of the empirical GEO dual objective to `geoDualObj`
over any compact $\ell_1$ ball `l1ClosedBall R` under `P_r.prod (Measure.infinitePi fun _ ↦ P)`,
assuming test-time-$A$ (`ass:Atrue`), bounded positive-probability estimates (`ass:pAY`), joint
total variation score consistency, and an independent / sample-split base score estimator `rHat`
on `(Ω_r, P_r)`. -/
theorem tendstoInMeasure_sSup_geoEmpiricalDualObj_sub_geoDualObj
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
        (P.map (fun ω ↦ (A ω, origScore P X Y (X ω))))) atTop (fun _ ↦ 0)) :
    TendstoInMeasure (P_r.prod (Measure.infinitePi fun _ : ℕ ↦ P))
      (fun n p ↦ sSup ((fun lam : 𝒜 × Fin 2 → ℝ ↦
        |empiricalDualObj (fun i : Fin n ↦ rHat n p.1 (X (p.2 i)))
            (fun i ay ↦ geoEmpiricalFeatureKnownA
              (fun y ↦ ∑ a : 𝒜, pHatAY n p a y)
              (fun a y ↦ pHatAY n p a y / ∑ a' : 𝒜, pHatAY n p a' y)
              (A (p.2 i)) (rHat n p.1 (X (p.2 i))) ay) ε lam -
          geoDualObj P X Y A (origScore P X Y) ε lam|) '' l1ClosedBall R))
      atTop (fun _ ↦ 0) := by
  have hrHat_p : ∀ n ω_r, Measurable (rHat n ω_r) :=
    fun n ω_r ↦ (hrHat_meas n).comp (measurable_const.prodMk measurable_id)
  let T₁ : ℕ → Ω_r × (ℕ → Ω) → ℝ := fun n p ↦ sSup ((fun lam : 𝒜 × Fin 2 → ℝ ↦
    |ProbabilityTheory.empiricalExpectation (fun i : Fin n ↦ p.2 i)
        (fun ω' ↦ dualSurrogate (∑ ay : 𝒜 × Fin 2, lam ay * geoEmpiricalFeatureKnownA
          (fun y ↦ ∑ a : 𝒜, pHatAY n p a y)
          (fun a y ↦ pHatAY n p a y / ∑ a' : 𝒜, pHatAY n p a' y)
          (A ω') (rHat n p.1 (X ω')) ay) (rHat n p.1 (X ω'))) -
      ∫ ω', dualSurrogate (∑ ay : 𝒜 × Fin 2, lam ay * geoEmpiricalFeatureKnownA
          (fun y ↦ ∑ a : 𝒜, pHatAY n p a y)
          (fun a y ↦ pHatAY n p a y / ∑ a' : 𝒜, pHatAY n p a' y)
          (A ω') (rHat n p.1 (X ω')) ay) (rHat n p.1 (X ω')) ∂P|) '' l1ClosedBall R)
  let T₂ : ℕ → Ω_r × (ℕ → Ω) → ℝ := fun n p ↦ sSup ((fun lam : 𝒜 × Fin 2 → ℝ ↦
    |(∫ ω', dualSurrogate (∑ ay : 𝒜 × Fin 2, lam ay * geoEmpiricalFeatureKnownA
          (fun y ↦ ∑ a : 𝒜, pHatAY n p a y)
          (fun a y ↦ pHatAY n p a y / ∑ a' : 𝒜, pHatAY n p a' y)
          (A ω') (rHat n p.1 (X ω')) ay) (rHat n p.1 (X ω')) ∂P) -
      (∫ ω', dualSurrogate (∑ ay : 𝒜 × Fin 2, lam ay * geoEmpiricalFeatureKnownA
          (fun y ↦ P.real {ω | Y ω = y}) (condProbAGivenY P Y A)
          (A ω') (rHat n p.1 (X ω')) ay) (rHat n p.1 (X ω')) ∂P)|) '' l1ClosedBall R)
  let T₃ : ℕ → Ω_r × (ℕ → Ω) → ℝ := fun n p ↦ sSup ((fun lam : 𝒜 × Fin 2 → ℝ ↦
    |(∫ ω', dualSurrogate (∑ ay : 𝒜 × Fin 2, lam ay * geoEmpiricalFeatureKnownA
          (fun y ↦ P.real {ω | Y ω = y}) (condProbAGivenY P Y A)
          (A ω') (rHat n p.1 (X ω')) ay) (rHat n p.1 (X ω')) ∂P) -
      (∫ ω', dualSurrogate (∑ ay : 𝒜 × Fin 2, lam ay * geoEmpiricalFeatureKnownA
          (fun y ↦ P.real {ω | Y ω = y}) (condProbAGivenY P Y A)
          (A ω') (origScore P X Y (X ω')) ay) (origScore P X Y (X ω')) ∂P)|) '' l1ClosedBall R)
  have hT₁ := tendstoInMeasure_sSup_geoKnownA_empirical_sub_integral_of_est P P_r hX hA hrHat_meas
    hrHat_mem hR hδ hpHatAY_mem
  have hT₂ := tendstoInMeasure_sSup_geoKnownA_integral_est_sub_true P P_r hX hY hA hrHat_p
    hrHat_mem hR hδ hpHatAY_mem hAY_ge hpHatAY_tendsto
  have hT₃ := tendstoInMeasure_sSup_geoKnownA_rHat_sub_r P P_r hX hY hA hrHat_p hrHat_mem
    (origScore_measurable P X Y) (origScore_mem_Icc P X Y) hR hδ hAY_ge hrHat_tv
  have hbound : ∀ (n : ℕ) (p : Ω_r × (ℕ → Ω)), 0 ≤ sSup ((fun lam : 𝒜 × Fin 2 → ℝ ↦
      |empiricalDualObj (fun i : Fin n ↦ rHat n p.1 (X (p.2 i)))
          (fun i ay ↦ geoEmpiricalFeatureKnownA
            (fun y ↦ ∑ a : 𝒜, pHatAY n p a y)
            (fun a y ↦ pHatAY n p a y / ∑ a' : 𝒜, pHatAY n p a' y)
            (A (p.2 i)) (rHat n p.1 (X (p.2 i))) ay) ε lam -
        geoDualObj P X Y A (origScore P X Y) ε lam|) '' l1ClosedBall R) :=
    fun n p ↦ by refine Real.sSup_nonneg ?_; rintro _ ⟨lam, _, rfl⟩; exact abs_nonneg _
  have hle : ∀ (n : ℕ) (p : Ω_r × (ℕ → Ω)), sSup ((fun lam : 𝒜 × Fin 2 → ℝ ↦
      |empiricalDualObj (fun i : Fin n ↦ rHat n p.1 (X (p.2 i)))
          (fun i ay ↦ geoEmpiricalFeatureKnownA
            (fun y ↦ ∑ a : 𝒜, pHatAY n p a y)
            (fun a y ↦ pHatAY n p a y / ∑ a' : 𝒜, pHatAY n p a' y)
            (A (p.2 i)) (rHat n p.1 (X (p.2 i))) ay) ε lam -
        geoDualObj P X Y A (origScore P X Y) ε lam|) '' l1ClosedBall R) ≤
      T₁ n p + T₂ n p + T₃ n p := by
    intro n p
    refine csSup_le ⟨_, ⟨0, zero_mem_l1ClosedBall hR, rfl⟩⟩ ?_
    rintro _ ⟨lam, hlam, rfl⟩
    set a := ProbabilityTheory.empiricalExpectation (fun i : Fin n ↦ p.2 i)
      (fun ω' ↦ dualSurrogate (∑ ay : 𝒜 × Fin 2, lam ay * geoEmpiricalFeatureKnownA
        (fun y ↦ ∑ a : 𝒜, pHatAY n p a y)
        (fun a y ↦ pHatAY n p a y / ∑ a' : 𝒜, pHatAY n p a' y)
        (A ω') (rHat n p.1 (X ω')) ay) (rHat n p.1 (X ω')))
    set b := ∫ ω', dualSurrogate (∑ ay : 𝒜 × Fin 2, lam ay * geoEmpiricalFeatureKnownA
      (fun y ↦ ∑ a : 𝒜, pHatAY n p a y)
      (fun a y ↦ pHatAY n p a y / ∑ a' : 𝒜, pHatAY n p a' y)
      (A ω') (rHat n p.1 (X ω')) ay) (rHat n p.1 (X ω')) ∂P
    set c := ∫ ω', dualSurrogate (∑ ay : 𝒜 × Fin 2, lam ay * geoEmpiricalFeatureKnownA
      (fun y ↦ P.real {ω | Y ω = y}) (condProbAGivenY P Y A)
      (A ω') (rHat n p.1 (X ω')) ay) (rHat n p.1 (X ω')) ∂P
    set d := ∫ ω', dualSurrogate (∑ ay : 𝒜 × Fin 2, lam ay * geoEmpiricalFeatureKnownA
      (fun y ↦ P.real {ω | Y ω = y}) (condProbAGivenY P Y A)
      (A ω') (origScore P X Y (X ω')) ay) (origScore P X Y (X ω')) ∂P
    set e := ε * ∑ ay : 𝒜 × Fin 2, |lam ay|
    have hemp_eq : empiricalDualObj (fun i : Fin n ↦ rHat n p.1 (X (p.2 i)))
        (fun i ay ↦ geoEmpiricalFeatureKnownA (fun y ↦ ∑ a : 𝒜, pHatAY n p a y)
          (fun a y ↦ pHatAY n p a y / ∑ a' : 𝒜, pHatAY n p a' y)
          (A (p.2 i)) (rHat n p.1 (X (p.2 i))) ay) ε lam = a + e := by
      rw [empiricalDualObj_def]; rfl
    have hpop_eq : geoDualObj P X Y A (origScore P X Y) ε lam = d + e :=
      geoDualObj_eq_integral_knownA P hX hY hA (fun a y ↦ hδ.trans_le (hAY_ge a y)) hattr
        hA_eq ε lam
    have h1_le : |a - b| ≤ T₁ n p := by
      refine le_csSup ⟨2 * (Real.log 2 + R / δ), ?_⟩ ⟨lam, hlam, rfl⟩
      rintro _ ⟨lam', hlam', rfl⟩
      exact abs_empiricalExpectation_dualSurrogate_geoKnownA_le P hX hA (hrHat_p n p.1)
        (hrHat_mem n p.1) hR hδ hlam' (fun ay ↦ hpHatAY_mem n p ay.1 ay.2) n p.2
    have h2_le : |b - c| ≤ T₂ n p := by
      refine le_csSup ⟨(2 * R / δ ^ 2) * ∑ ay : 𝒜 × Fin 2,
          |pHatAY n p ay.1 ay.2 - P.real {ω | A ω = ay.1 ∧ Y ω = ay.2}|, ?_⟩ ⟨lam, hlam, rfl⟩
      rintro _ ⟨lam', hlam', rfl⟩
      exact abs_integral_geoKnownA_sub_true_le P hX hY hA (hrHat_p n p.1) (hrHat_mem n p.1)
        hR hδ hlam' (pHatAY n p) (hpHatAY_mem n p) hAY_ge
    have h3_le : |c - d| ≤ T₃ n p := by
      refine le_csSup ⟨(Real.log 2 + R / δ) * MeasureTheory.tvDist
          (P.map (fun ω ↦ (A ω, rHat n p.1 (X ω))))
          (P.map (fun ω ↦ (A ω, origScore P X Y (X ω)))), ?_⟩ ⟨lam, hlam, rfl⟩
      rintro _ ⟨lam', hlam', rfl⟩
      exact abs_integral_geoKnownA_true_rHat_sub_r_le P hX hY hA (hrHat_p n p.1)
        (hrHat_mem n p.1) (origScore_measurable P X Y) (origScore_mem_Icc P X Y) hδ hlam' hAY_ge
    have hsplit : (a + e) - (d + e) = (a - b) + (b - c) + (c - d) := by ring
    have htri : |empiricalDualObj (fun i : Fin n ↦ rHat n p.1 (X (p.2 i)))
          (fun i ay ↦ geoEmpiricalFeatureKnownA (fun y ↦ ∑ a : 𝒜, pHatAY n p a y)
            (fun a y ↦ pHatAY n p a y / ∑ a' : 𝒜, pHatAY n p a' y)
            (A (p.2 i)) (rHat n p.1 (X (p.2 i))) ay) ε lam -
        geoDualObj P X Y A (origScore P X Y) ε lam| ≤ |a - b| + |b - c| + |c - d| := by
      rw [hemp_eq, hpop_eq, hsplit]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    linarith
  exact tendstoInMeasure_zero_of_nonneg_le _ hbound hle
    (tendstoInMeasure_zero_add _ (tendstoInMeasure_zero_add _ hT₁ hT₂) hT₃)

end CombinedUniformConvergence

end Papers.arxiv_1906_00066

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

public import Papers.arxiv_1906_00066.DualConsistencyFiniteSample

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Finite-Sample Dual Optimality (Theorem 6, `thm:dualConsistency`)

This module combines Lemmas 10–12 (`FiniteSampleDual.lean` and `DualConsistencyFiniteSample.lean`)
to establish Theorem 6 (`thm:dualConsistency`, `20-1143.tex:648-667`) of `arXiv:1906.00066v3` /
JMLR 22 (2021) for both mean score parity (MSP) and generalized equalized odds (GEO):

- **Exact $\Lambda_0$-constrained Theorem 6**: with probability at least $1 - \delta_1 - \delta_2 -
  \delta_3$ over independent $m$-sample and $n$-sample draws, the population dual optimality gap
  $J(\hat{\lambda}) - J(\lambda^*)$ satisfies the exact paper bound for both MSP and GEO.
- **Unified $\Delta$ bound**: covers both MSP and GEO with the paper's common upper bound
  $\Delta = \frac{2(L+2) \log 2}{\varepsilon}
  \frac{\sqrt{2 \log(2(L+2)/\delta_3)}}{\sqrt{\eta m} - \sqrt{2 \log(2(L+2)/\delta_3)}}$.
- **Unconstrained convex boundary localization repair**: because empirical plug-in probabilities
  break the empirical sublevel-set claim of Lemma 9 (`ErrataCounterexamples.lean`), working on
  `l1ClosedBall (Real.log 2 / ε + ρ)` forces every unconstrained empirical global minimizer into
  that ball whenever the uniform error bound is strictly below $\varepsilon \rho / 2$, yielding an
  unconditional finite-sample guarantee for unconstrained $\hat{\lambda} \in \arg\min \hat{J}$.

## Main declarations

- `Papers.arxiv_1906_00066.measureReal_sSup_mspEmpiricalDualObj_sub_mspDualObj_le_ge`,
  `Papers.arxiv_1906_00066.measureReal_sSup_geoEmpiricalDualObj_sub_geoDualObj_le_ge`:
  finite-sample uniform convergence `(eqn:JunifConv)` on arbitrary `l1ClosedBall R`.
- `Papers.arxiv_1906_00066.thm_dualConsistency_msp_ball`,
  `Papers.arxiv_1906_00066.thm_dualConsistency_geo_ball`: Theorem 6 (`thm:dualConsistency`) on
  $\Lambda_0$.
- `Papers.arxiv_1906_00066.thm_dualConsistency_msp_unified`,
  `Papers.arxiv_1906_00066.thm_dualConsistency_geo_unified`: unified $\Delta$ form of Theorem 6.
- `Papers.arxiv_1906_00066.thm_dualConsistency_msp_unconstrained`,
  `Papers.arxiv_1906_00066.thm_dualConsistency_geo_unconstrained`: unconstrained finite-sample
  Theorem 6 via convex boundary localization.

## Source correspondence

Corresponds to `arXiv:1906.00066v3` / JMLR 22 (2021) (`20-1143.tex` Section 5.1 Theorem 6,
`thm:dualConsistency`, and Section 5.4.1 Eq. `(eqn:JoptGap)`–`(eqn:JunifConv)`).
-/

public section

namespace Papers.arxiv_1906_00066

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal ProbabilityTheory Topology

/-! ### Sphere Separation, Monotonicity, and Product-Space Helpers -/
section Theorem6Helpers

/-- Sphere separation bound for `mspDualObj` at radius `Real.log 2 / ε + ρ`. -/
theorem mspDualObj_sphere_ge_radius {Ω 𝒳 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [Fintype 𝒜] (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → 𝒳} (hX : Measurable X)
    {A : Ω → 𝒜} [MeasurableSpace 𝒜] (hA : Measurable A) [MeasurableSingletonClass 𝒜]
    (hA_pos : ∀ a, 0 < P.real {ω | A ω = a}) {r : 𝒳 → ℝ} (hr_meas : Measurable r)
    (hr_mem : ∀ x, r x ∈ Icc 0 1) {ε ρ : ℝ} (hε : 0 < ε) {lamStar : 𝒜 → ℝ}
    (hmin : IsMinOn (mspDualObj P X A r ε) Set.univ lamStar) {lam : 𝒜 → ℝ}
    (hsphere : ∑ a : 𝒜, |lam a| = Real.log 2 / ε + ρ) :
    mspDualObj P X A r ε lamStar + ε * ρ ≤ mspDualObj P X A r ε lam := by
  have hstar_le : mspDualObj P X A r ε lamStar ≤ 0 :=
    (hmin trivial).trans (mspDualObj_zero_le_zero P X A hr_mem ε)
  have hlb := neg_log_two_le_integral_dualSurrogate_msp P hX hA hA_pos hr_meas hr_mem lam
  have hlam := mspDualObj_def P X A r ε lam
  rw [hsphere] at hlam
  rw [hlam]
  have hcancel : -Real.log 2 + ε * (Real.log 2 / ε + ρ) = ε * ρ := by
    field_simp [hε.ne']; ring
  linarith

/-- Sphere separation bound for `geoDualObj` at radius `Real.log 2 / ε + ρ`. -/
theorem geoDualObj_sphere_ge_radius {Ω 𝒳 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [Fintype 𝒜] (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → 𝒳} (hX : Measurable X)
    {Y : Ω → Fin 2} (hY : Measurable Y) {A : Ω → 𝒜} [MeasurableSpace 𝒜] (hA : Measurable A)
    [MeasurableSingletonClass 𝒜] (hAY_pos : ∀ a y, 0 < P.real {ω | A ω = a ∧ Y ω = y})
    {r : 𝒳 → ℝ} (hr_meas : Measurable r) (hr_mem : ∀ x, r x ∈ Icc 0 1) {ε ρ : ℝ} (hε : 0 < ε)
    {lamStar : 𝒜 × Fin 2 → ℝ} (hmin : IsMinOn (geoDualObj P X Y A r ε) Set.univ lamStar)
    {lam : 𝒜 × Fin 2 → ℝ} (hsphere : ∑ ay : 𝒜 × Fin 2, |lam ay| = Real.log 2 / ε + ρ) :
    geoDualObj P X Y A r ε lamStar + ε * ρ ≤ geoDualObj P X Y A r ε lam := by
  have hstar_le : geoDualObj P X Y A r ε lamStar ≤ 0 :=
    (hmin trivial).trans (geoDualObj_zero_le_zero P X Y A hr_mem ε)
  have hlb := neg_log_two_le_integral_dualSurrogate_geo P hX hY hA hAY_pos hr_meas hr_mem lam
  have hlam := geoDualObj_def P X Y A r ε lam
  rw [hsphere] at hlam
  rw [hlam]
  have hcancel : -Real.log 2 + ε * (Real.log 2 / ε + ρ) = ε * ρ := by
    field_simp [hε.ne']; ring
  linarith

private lemma chernoff_frac_mono {u₁ u₂ s₁ s₂ : ℝ} (hu₁ : 0 ≤ u₁) (hu : u₁ ≤ u₂)
    (hs : s₂ ≤ s₁) (hlt : u₂ < s₂) :
    u₁ / (s₁ - u₁) ≤ u₂ / (s₂ - u₂) := by
  have hden₂ : 0 < s₂ - u₂ := sub_pos.mpr hlt
  have hden₁ : 0 < s₁ - u₁ := by linarith
  rw [div_le_div_iff₀ hden₁ hden₂]
  nlinarith

private lemma measureReal_pi_forall_ae_eq_one {Ω 𝒜 : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} {f g : Ω → 𝒜}
    (hfg : f =ᵐ[P] g) (hmeas : MeasurableSet {ω | f ω = g ω}) :
    (Measure.pi fun _ : Fin n ↦ P).real {x : Fin n → Ω | ∀ i : Fin n, f (x i) = g (x i)} = 1 := by
  let Pn : Measure (Fin n → Ω) := Measure.pi fun _ : Fin n ↦ P
  have hae : ∀ᵐ x ∂Pn, ∀ i : Fin n, f (x i) = g (x i) := ae_all_iff.mpr fun i ↦
    ae_of_ae_map (measurable_pi_apply i).aemeasurable
      ((measurePreserving_eval (fun _ : Fin n ↦ P) i).map_eq.symm ▸ hfg)
  have hset_meas : MeasurableSet {x : Fin n → Ω | ∀ i : Fin n, f (x i) = g (x i)} := by
    have heq : {x : Fin n → Ω | ∀ i : Fin n, f (x i) = g (x i)} =
        ⋂ i : Fin n, (fun x : Fin n → Ω ↦ x i) ⁻¹' {ω | f ω = g ω} := by
      ext x; simp
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ measurable_pi_apply i hmeas
  rw [measureReal_def, (mem_ae_iff_prob_eq_one hset_meas).mp hae, ENNReal.toReal_one]

private lemma measureReal_prod_fst_preimage {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] (μ : Measure Ω₁) (ν : Measure Ω₂) [IsProbabilityMeasure ν]
    (E : Set Ω₁) :
    (μ.prod ν).real (E ×ˢ (Set.univ : Set Ω₂)) = μ.real E := by
  rw [measureReal_def, Measure.prod_prod, measure_univ, mul_one, ← measureReal_def]

private lemma measureReal_prod_snd_preimage {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] (μ : Measure Ω₁) [IsProbabilityMeasure μ] (ν : Measure Ω₂)
    [IsProbabilityMeasure ν] (E : Set Ω₂) :
    (μ.prod ν).real ((Set.univ : Set Ω₁) ×ˢ E) = ν.real E := by
  rw [measureReal_def, Measure.prod_prod, measure_univ, one_mul, ← measureReal_def]

private lemma mspDualObj_eq_integral_knownA_local {Ω 𝒳 𝒜 : Type*} [MeasurableSpace Ω]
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

private lemma geoDualObj_eq_integral_knownA_local {Ω 𝒳 𝒜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [Fintype 𝒜] [DecidableEq 𝒜] [MeasurableSpace 𝒜]
    [MeasurableSingletonClass 𝒜] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → Fin 2} (hY : Measurable Y)
    {A : Ω → 𝒜} (hA : Measurable A) (hAY_pos : ∀ a y, 0 < P.real {ω | A ω = a ∧ Y ω = y})
    {attr : 𝒳 → 𝒜} (hattr : Measurable attr) (hA_eq : (fun ω ↦ attr (X ω)) =ᵐ[P] A)
    (ε : ℝ) (lam : 𝒜 × Fin 2 → ℝ) :
    geoDualObj P X Y A (origScore P X Y) ε lam =
      (∫ ω', dualSurrogate (∑ ay : 𝒜 × Fin 2, lam ay * geoEmpiricalFeatureKnownA
          (fun y ↦ P.real {ω | Y ω = y}) (condProbAGivenY P Y A)
          (A ω') (origScore P X Y (X ω')) ay) (origScore P X Y (X ω')) ∂P) +
        ε * ∑ ay : 𝒜 × Fin 2, |lam ay| := by
  have hY_pos : ∀ y : Fin 2, 0 < P.real {ω | Y ω = y} := fun y ↦ by
    obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
    exact (hAY_pos (A ω₀) y).trans_le (measureReal_mono fun _ h ↦ h.2)
  have hAGY_pos : ∀ a y, 0 < condProbAGivenY P Y A a y := fun a y ↦ by
    rw [condProbAGivenY_def]; exact div_pos (hAY_pos a y) (hY_pos y)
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

end Theorem6Helpers

/-! ### Finite-Sample Uniform Convergence on Arbitrary $\ell_1$ Balls -/
section UniformConvergenceFiniteSample

/-- Finite-sample uniform convergence `(eqn:JunifConv)` for MSP on an arbitrary `l1ClosedBall R`. -/
theorem measureReal_sSup_mspEmpiricalDualObj_sub_mspDualObj_le_ge
    {Ω 𝒳 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [Fintype 𝒜] [Nonempty 𝒜] [DecidableEq 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → 𝒳} (hX : Measurable X)
    {A : Ω → 𝒜} (hA : Measurable A) {attr : 𝒳 → 𝒜} (hattr : Measurable attr)
    (hA_eq : (fun ω ↦ attr (X ω)) =ᵐ[P] A)
    {r : 𝒳 → ℝ} (hr_meas : Measurable r) (hr_mem : ∀ x, r x ∈ Icc 0 1)
    {m n : ℕ} (hn : 0 < n) {rHat : (Fin m → Ω) → 𝒳 → ℝ}
    (hrHat_meas : Measurable (Function.uncurry rHat))
    (hrHat_mem : ∀ ω_m x, rHat ω_m x ∈ Icc 0 1)
    {ε R η δ₁ δ₂ δ₃ E_TV : ℝ} (hR : 0 ≤ R) (hη : 0 < η)
    (hA_ge : ∀ a : 𝒜, η ≤ P.real {ω | A ω = a})
    (hδ₁ : 0 < δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₃ : 0 < δ₃) (hδ₃1 : δ₃ ≤ 1)
    (hm : (2 / η) * Real.log (2 * (Fintype.card 𝒜 : ℝ) / δ₃) < (m : ℝ))
    (hTV : 1 - δ₂ ≤ (Measure.pi fun _ : Fin m ↦ P).real
      {ω_m | condTVScoreDist P X A (rHat ω_m) r ≤ E_TV}) :
    1 - δ₁ - δ₂ - δ₃ ≤
      ((Measure.pi fun _ : Fin m ↦ P).prod (Measure.pi fun _ : Fin n ↦ P)).real
        {p : (Fin m → Ω) × (Fin n → Ω) |
          sSup ((fun lam : 𝒜 → ℝ ↦
            |empiricalDualObj (fun i : Fin n ↦ rHat p.1 (X (p.2 i)))
                (fun i a ↦ mspEmpiricalFeatureKnownA (truncEmpiricalProbA A η p.1) (A (p.2 i)) a)
                ε lam -
              mspDualObj P X A r ε lam|) '' l1ClosedBall R) ≤
            (Real.log 2 + R * (1 / η - 1)) *
              (4 * √(2 * Real.log (2 * (Fintype.card 𝒜 : ℝ)) / (n : ℝ)) +
                √(2 * Real.log (2 / δ₁) / (n : ℝ)) + E_TV) +
              R * ∑ a : 𝒜, √(2 * Real.log (2 * (Fintype.card 𝒜 : ℝ) / δ₃)) /
                (√((m : ℝ) * P.real {ω | A ω = a}) -
                  √(2 * Real.log (2 * (Fintype.card 𝒜 : ℝ) / δ₃)))} := by
  let Pm : Measure (Fin m → Ω) := Measure.pi fun _ : Fin m ↦ P
  let Pn : Measure (Fin n → Ω) := Measure.pi fun _ : Fin n ↦ P
  let pHatA : (Fin m → Ω) → 𝒜 → ℝ := truncEmpiricalProbA A η
  have hA_pos : ∀ a, 0 < P.real {ω | A ω = a} := fun a ↦ hη.trans_le (hA_ge a)
  have hη_card : (Fintype.card 𝒜 : ℝ) * η ≤ 1 := by
    have hs_meas : ∀ a : 𝒜, MeasurableSet {ω | A ω = a} := fun a ↦ hA (measurableSet_singleton a)
    have hs_disj : Pairwise fun a₁ a₂ : 𝒜 ↦ Disjoint {ω | A ω = a₁} {ω | A ω = a₂} :=
      fun a₁ a₂ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.symm.trans h2)
    have hun : (⋃ a : 𝒜, {ω | A ω = a}) = Set.univ := by ext ω; simp
    calc (Fintype.card 𝒜 : ℝ) * η = ∑ _a : 𝒜, η := by simp
      _ ≤ ∑ a : 𝒜, P.real {ω | A ω = a} := Finset.sum_le_sum fun a _ ↦ hA_ge a
      _ = P.real (⋃ a : 𝒜, {ω | A ω = a}) := (measureReal_iUnion_fintype hs_disj hs_meas).symm
      _ = 1 := by rw [hun, probReal_univ]
  have hη1 : η ≤ 1 := by
    have h1 : (1 : ℝ) ≤ (Fintype.card 𝒜 : ℝ) := by exact_mod_cast Fintype.card_pos (α := 𝒜)
    nlinarith
  have hF : 0 ≤ 1 / η - 1 := sub_nonneg.mpr (one_le_one_div hη hη1)
  have hrHat_p : ∀ ω_m, Measurable (rHat ω_m) := fun ω_m ↦
    hrHat_meas.comp (measurable_const.prodMk measurable_id)
  have hmsp_feat_eq : ∀ (ω_m : Fin m → Ω) (a₀ a : 𝒜),
      mspEmpiricalFeatureKnownA (pHatA ω_m) a₀ a =
        (if a₀ = a then (1 : ℝ) else 0) / pHatA ω_m a - 1 := fun ω_m a₀ a ↦ by
    have hp_pos : ∀ a', 0 < pHatA ω_m a' := fun a' ↦
      hη.trans_le (truncEmpiricalProbA_mem A hη1 ω_m a').1
    have h1 := sum_mul_mspEmpiricalFeatureKnownA (pHatA ω_m) (fun b ↦ (hp_pos b).ne')
      (fun b ↦ if b = a then (1 : ℝ) else 0) a₀
    have hlhs : ∑ b : 𝒜, (if b = a then (1 : ℝ) else 0) *
        mspEmpiricalFeatureKnownA (pHatA ω_m) a₀ b =
        mspEmpiricalFeatureKnownA (pHatA ω_m) a₀ a := by simp
    have hrhs : (if a₀ = a then (1 : ℝ) else 0) / pHatA ω_m a₀ -
        ∑ b : 𝒜, (if b = a then (1 : ℝ) else 0) =
        (if a₀ = a then (1 : ℝ) else 0) / pHatA ω_m a - 1 := by
      by_cases heq : a₀ = a <;> simp [heq]
    rw [hlhs, hrhs] at h1; exact h1
  -- Event 1: Lemma 10 via Fubini on `Pm.prod Pn` (using `attr (X ω)`).
  let B₁ : ℝ := (Real.log 2 + R * (1 / η - 1)) *
    (4 * √(2 * Real.log (2 * (Fintype.card 𝒜 : ℝ)) / (n : ℝ)) +
      √(2 * Real.log (2 / δ₁) / (n : ℝ)))
  let F₁ : ((Fin m → Ω) × (Fin n → Ω)) → (𝒜 → ℝ) → ℝ := fun p lam ↦
    |empiricalExpectation p.2 (fun ω ↦ dualSurrogate
        (∑ a : 𝒜, lam a * mspEmpiricalFeatureKnownA (pHatA p.1) (attr (X ω)) a)
        (rHat p.1 (X ω))) -
      ∫ ω, dualSurrogate
        (∑ a : 𝒜, lam a * mspEmpiricalFeatureKnownA (pHatA p.1) (attr (X ω)) a)
        (rHat p.1 (X ω)) ∂P|
  let E₁ : Set ((Fin m → Ω) × (Fin n → Ω)) :=
    {p | sSup ((F₁ p) '' l1ClosedBall R) ≤ B₁}
  have hF₁_meas : ∀ lam ∈ l1ClosedBall R, Measurable (fun p ↦ F₁ p lam) := fun lam _ ↦ by
    have hfeat_joint : ∀ a : 𝒜, Measurable (fun q : (Fin m → Ω) × Ω ↦
        mspEmpiricalFeatureKnownA (pHatA q.1) (attr (X q.2)) a) := fun a ↦ by
      have heq : (fun q : (Fin m → Ω) × Ω ↦
            mspEmpiricalFeatureKnownA (pHatA q.1) (attr (X q.2)) a) =
          fun q ↦ (if attr (X q.2) = a then (1 : ℝ) else 0) / pHatA q.1 a - 1 := by
        ext q; exact hmsp_feat_eq q.1 (attr (X q.2)) a
      rw [heq]
      exact ((Measurable.ite ((hattr.comp (hX.comp measurable_snd)) (measurableSet_singleton a))
          measurable_const measurable_const).div
        ((measurable_truncEmpiricalProbA hA η a).comp measurable_fst)).sub measurable_const
    have hphi_joint : Measurable (fun q : (Fin m → Ω) × Ω ↦
        dualSurrogate (∑ a : 𝒜, lam a * mspEmpiricalFeatureKnownA (pHatA q.1) (attr (X q.2)) a)
          (rHat q.1 (X q.2))) := by
      have heq : (fun q : (Fin m → Ω) × Ω ↦
            dualSurrogate (∑ a : 𝒜, lam a * mspEmpiricalFeatureKnownA (pHatA q.1) (attr (X q.2)) a)
              (rHat q.1 (X q.2))) =
          fun q ↦ dualSurrogate
            (∑ a : 𝒜, lam a * mspEmpiricalFeatureKnownA (pHatA q.1) (attr (X q.2)) a)
            (clamp01 (rHat q.1 (X q.2))) := by
        ext q; rw [clamp01_eq_self (hrHat_mem q.1 (X q.2))]
      rw [heq]
      have hcont : Continuous (fun z : ℝ × ℝ ↦ dualSurrogate z.1 (clamp01 z.2)) :=
        continuousOn_dualSurrogate.comp_continuous
          (continuous_fst.prodMk (continuous_clamp01.comp continuous_snd))
          fun z ↦ ⟨trivial, clamp01_mem_Icc z.2⟩
      exact hcont.measurable.comp ((Finset.measurable_sum Finset.univ fun a _ ↦
        measurable_const.mul (hfeat_joint a)).prodMk
        (hrHat_meas.comp (measurable_fst.prodMk (hX.comp measurable_snd))))
    have hemp_meas : Measurable (fun p : (Fin m → Ω) × (Fin n → Ω) ↦
        empiricalExpectation p.2 (fun ω ↦ dualSurrogate
          (∑ a : 𝒜, lam a * mspEmpiricalFeatureKnownA (pHatA p.1) (attr (X ω)) a)
          (rHat p.1 (X ω)))) := by
      refine measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
      exact hphi_joint.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
    have hpop_meas : Measurable (fun p : (Fin m → Ω) × (Fin n → Ω) ↦
        ∫ ω, dualSurrogate
          (∑ a : 𝒜, lam a * mspEmpiricalFeatureKnownA (pHatA p.1) (attr (X ω)) a)
          (rHat p.1 (X ω)) ∂P) :=
      (hphi_joint.stronglyMeasurable.integral_prod_right' (ν := P)).measurable.comp measurable_fst
    exact continuous_abs.measurable.comp (hemp_meas.sub hpop_meas)
  have hF₁_cont : ∀ p, ContinuousOn (F₁ p) (l1ClosedBall R) := fun p ↦ by
    have hlip : ∀ (lam₁ lam₂ : 𝒜 → ℝ),
        |F₁ p lam₁ - F₁ p lam₂| ≤ 2 * (1 / η - 1) * ∑ a : 𝒜, |lam₁ a - lam₂ a| := fun lam₁ lam₂ ↦ by
      have hf_bd : ∀ x a, |mspEmpiricalFeatureKnownA (pHatA p.1) (attr x) a| ≤ 1 / η - 1 :=
        fun x a ↦ abs_mspEmpiricalFeatureKnownA_le_of_eta hη hη_card
          (truncEmpiricalProbA_mem A hη1 p.1) (attr x) a
      have hpt : ∀ ω, |dualSurrogate
            (∑ a : 𝒜, lam₁ a * mspEmpiricalFeatureKnownA (pHatA p.1) (attr (X ω)) a)
            (rHat p.1 (X ω)) -
          dualSurrogate
            (∑ a : 𝒜, lam₂ a * mspEmpiricalFeatureKnownA (pHatA p.1) (attr (X ω)) a)
            (rHat p.1 (X ω))| ≤ (1 / η - 1) * ∑ a : 𝒜, |lam₁ a - lam₂ a| := fun ω ↦ by
        refine (abs_dualSurrogate_sub_le _ _ (hrHat_mem p.1 (X ω))).trans ?_
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
        rw [← sub_mul, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hf_bd (X ω) a) (abs_nonneg _)
      have hemp_diff : |empiricalExpectation p.2 (fun ω ↦ dualSurrogate
            (∑ a : 𝒜, lam₁ a * mspEmpiricalFeatureKnownA (pHatA p.1) (attr (X ω)) a)
            (rHat p.1 (X ω))) -
          empiricalExpectation p.2 (fun ω ↦ dualSurrogate
            (∑ a : 𝒜, lam₂ a * mspEmpiricalFeatureKnownA (pHatA p.1) (attr (X ω)) a)
            (rHat p.1 (X ω)))| ≤ (1 / η - 1) * ∑ a : 𝒜, |lam₁ a - lam₂ a| := by
        simp only [empiricalExpectation_def, ← mul_sub, ← Finset.sum_sub_distrib, Fintype.card_fin]
        rw [abs_mul, abs_of_nonneg (by positivity)]
        have hsum := (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpt (p.2 i))
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
        calc (n : ℝ)⁻¹ * |∑ i : Fin n, _|
            ≤ (n : ℝ)⁻¹ * ((n : ℝ) * ((1 / η - 1) * ∑ a : 𝒜, |lam₁ a - lam₂ a|)) :=
              mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg n))
          _ = (1 / η - 1) * ∑ a : 𝒜, |lam₁ a - lam₂ a| :=
              inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hn.ne') _
      have hint_of : ∀ lam : 𝒜 → ℝ, Integrable (fun ω ↦ dualSurrogate
          (∑ a : 𝒜, lam a * mspEmpiricalFeatureKnownA (pHatA p.1) (attr (X ω)) a)
          (rHat p.1 (X ω))) P := fun lam ↦
        Integrable.of_bound
          (measurable_dualSurrogate_mspKnownA hX (hattr.comp hX) lam (pHatA p.1)
            (hrHat_p p.1) (hrHat_mem p.1)).aestronglyMeasurable
          (Real.log 2 + (∑ a : 𝒜, |lam a|) * (1 / η - 1)) (ae_of_all P fun ω ↦ by
            rw [Real.norm_eq_abs]
            exact abs_dualSurrogate_sum_le (hrHat_mem p.1 (X ω)) hF (hf_bd (X ω)) le_rfl)
      have hpop_diff : |(∫ ω, dualSurrogate
            (∑ a : 𝒜, lam₁ a * mspEmpiricalFeatureKnownA (pHatA p.1) (attr (X ω)) a)
            (rHat p.1 (X ω)) ∂P) -
          (∫ ω, dualSurrogate
            (∑ a : 𝒜, lam₂ a * mspEmpiricalFeatureKnownA (pHatA p.1) (attr (X ω)) a)
            (rHat p.1 (X ω)) ∂P)| ≤ (1 / η - 1) * ∑ a : 𝒜, |lam₁ a - lam₂ a| := by
        rw [← integral_sub (hint_of lam₁) (hint_of lam₂)]
        calc |∫ ω, _ ∂P| ≤ ∫ ω, |_| ∂P := abs_integral_le_integral_abs
          _ ≤ ∫ _ω : Ω, (1 / η - 1) * ∑ a : 𝒜, |lam₁ a - lam₂ a| ∂P :=
              integral_mono ((hint_of lam₁).sub (hint_of lam₂)).abs (integrable_const _) hpt
          _ = (1 / η - 1) * ∑ a : 𝒜, |lam₁ a - lam₂ a| := by simp
      have htri : |F₁ p lam₁ - F₁ p lam₂| ≤
          |(empiricalExpectation p.2 (fun ω ↦ dualSurrogate
              (∑ a : 𝒜, lam₁ a * mspEmpiricalFeatureKnownA (pHatA p.1) (attr (X ω)) a)
              (rHat p.1 (X ω))) -
            empiricalExpectation p.2 (fun ω ↦ dualSurrogate
              (∑ a : 𝒜, lam₂ a * mspEmpiricalFeatureKnownA (pHatA p.1) (attr (X ω)) a)
              (rHat p.1 (X ω)))) -
           ((∫ ω, dualSurrogate
              (∑ a : 𝒜, lam₁ a * mspEmpiricalFeatureKnownA (pHatA p.1) (attr (X ω)) a)
              (rHat p.1 (X ω)) ∂P) -
            (∫ ω, dualSurrogate
              (∑ a : 𝒜, lam₂ a * mspEmpiricalFeatureKnownA (pHatA p.1) (attr (X ω)) a)
              (rHat p.1 (X ω)) ∂P))| := by
        have h := abs_abs_sub_abs_le_abs_sub
          (empiricalExpectation p.2 (fun ω ↦ dualSurrogate
              (∑ a : 𝒜, lam₁ a * mspEmpiricalFeatureKnownA (pHatA p.1) (attr (X ω)) a)
              (rHat p.1 (X ω))) -
            ∫ ω, dualSurrogate
              (∑ a : 𝒜, lam₁ a * mspEmpiricalFeatureKnownA (pHatA p.1) (attr (X ω)) a)
              (rHat p.1 (X ω)) ∂P)
          (empiricalExpectation p.2 (fun ω ↦ dualSurrogate
              (∑ a : 𝒜, lam₂ a * mspEmpiricalFeatureKnownA (pHatA p.1) (attr (X ω)) a)
              (rHat p.1 (X ω))) -
            ∫ ω, dualSurrogate
              (∑ a : 𝒜, lam₂ a * mspEmpiricalFeatureKnownA (pHatA p.1) (attr (X ω)) a)
              (rHat p.1 (X ω)) ∂P)
        simpa only [F₁, sub_sub_sub_comm] using h
      linarith [htri.trans (abs_sub _ _)]
    refine (continuous_iff_continuousAt.mpr fun lam ↦
      Metric.continuousAt_iff.mpr fun γ hγ ↦ ?_).continuousOn
    set C : ℝ := 2 * (1 / η - 1) * (Fintype.card 𝒜 : ℝ) + 1
    have hC_pos : 0 < C := by positivity
    refine ⟨γ / C, div_pos hγ hC_pos, fun lam' hdist ↦ ?_⟩
    rw [Real.dist_eq]
    have hsum : ∑ a : 𝒜, |lam' a - lam a| ≤ (Fintype.card 𝒜 : ℝ) * dist lam' lam := by
      calc ∑ a : 𝒜, |lam' a - lam a|
          ≤ ∑ _a : 𝒜, dist lam' lam := Finset.sum_le_sum fun a _ ↦ by
            simpa [Real.dist_eq] using dist_le_pi_dist lam' lam a
        _ = (Fintype.card 𝒜 : ℝ) * dist lam' lam := by simp
    have h1 := (hlip lam' lam).trans (mul_le_mul_of_nonneg_left hsum (by positivity))
    have h2 : 2 * (1 / η - 1) * ((Fintype.card 𝒜 : ℝ) * dist lam' lam) ≤ C * dist lam' lam := by
      have : C * dist lam' lam =
          2 * (1 / η - 1) * ((Fintype.card 𝒜 : ℝ) * dist lam' lam) + dist lam' lam := by
        dsimp [C]; ring
      linarith [dist_nonneg (x := lam') (y := lam)]
    have h3 : C * dist lam' lam < C * (γ / C) := mul_lt_mul_of_pos_left hdist hC_pos
    rw [mul_div_cancel₀ γ hC_pos.ne'] at h3
    linarith
  have hE₁_meas : MeasurableSet E₁ :=
    measurableSet_le (measurable_sSup_l1ClosedBall hR hF₁_meas hF₁_cont) measurable_const
  have hE₁_prob : 1 - δ₁ ≤ (Pm.prod Pn).real E₁ := by
    refine measureReal_prod_ge_of_sections Pm Pn hE₁_meas (by linarith) fun ω_m ↦ ?_
    have hsec := lem_dualConsistency1_general P hX hn hR hF hδ₁ hδ₁1
      (fEst := fun x a ↦ mspEmpiricalFeatureKnownA (pHatA ω_m) (attr x) a)
      (fun a ↦ (measurable_of_countable
        (fun a₀ : 𝒜 ↦ mspEmpiricalFeatureKnownA (pHatA ω_m) a₀ a)).comp hattr)
      (fun x a ↦ abs_mspEmpiricalFeatureKnownA_le_of_eta hη hη_card
        (truncEmpiricalProbA_mem A hη1 ω_m) (attr x) a)
      (hrHat_p ω_m) (hrHat_mem ω_m)
    simpa only [E₁, F₁, B₁, Set.preimage_ofPred_eq] using hsec
  -- Event 2 (Lemma 11) and Event 3 (Chernoff bounds for Lemma 12) on `Pm`, lifted to `Pm.prod Pn`.
  let E₂_m : Set (Fin m → Ω) := {ω_m |
    sSup ((fun lam : 𝒜 → ℝ ↦
      |(∫ ω, dualSurrogate (∑ a : 𝒜, lam a * mspEmpiricalFeatureKnownA (pHatA ω_m) (A ω) a)
            (rHat ω_m (X ω)) ∂P) -
          (∫ ω, dualSurrogate (∑ a : 𝒜, lam a * mspEmpiricalFeatureKnownA (pHatA ω_m) (A ω) a)
            (r (X ω)) ∂P)|) '' l1ClosedBall R) ≤
      (Real.log 2 + R * (1 / η - 1)) * E_TV}
  have hE₂_m : 1 - δ₂ ≤ Pm.real E₂_m :=
    lem_dualConsistency3_msp_ball P Pm hX hA hA_pos hr_meas hr_mem hrHat_p hrHat_mem
      hR hη hη_card (fun ω_m a ↦ truncEmpiricalProbA_mem A hη1 ω_m a) hTV
  have hE₂_prob : 1 - δ₂ ≤ (Pm.prod Pn).real (E₂_m ×ˢ (Set.univ : Set (Fin n → Ω))) := by
    rw [measureReal_prod_fst_preimage]; exact hE₂_m
  let E₃_m : Set (Fin m → Ω) := {ω_m : Fin m → Ω | ∀ a : 𝒜,
    |P.real {ω | A ω = a} / truncEmpiricalProbA A η ω_m a - 1| ≤
      √(2 * Real.log (2 * (Fintype.card 𝒜 : ℝ) / δ₃)) /
        (√((m : ℝ) * P.real {ω | A ω = a}) -
          √(2 * Real.log (2 * (Fintype.card 𝒜 : ℝ) / δ₃)))}
  obtain ⟨hE₃_m_meas, hE₃_m⟩ := lem_chernoffRel_msp_all P hA hη hA_ge hδ₃ hδ₃1 hm
  have hE₃_prob : 1 - δ₃ ≤ (Pm.prod Pn).real (E₃_m ×ˢ (Set.univ : Set (Fin n → Ω))) := by
    rw [measureReal_prod_fst_preimage]; exact hE₃_m
  -- Event 4: `attr (X (p.2 i)) = A (p.2 i)` for all `i : Fin n` (probability 1).
  let E₄_n : Set (Fin n → Ω) := {x_n | ∀ i : Fin n, attr (X (x_n i)) = A (x_n i)}
  have hdiag : MeasurableSet {ω | attr (X ω) = A ω} :=
    measurableSet_eq_fun (hattr.comp hX) hA
  have hE₄_n_meas : MeasurableSet E₄_n := by
    have heq : E₄_n = ⋂ i : Fin n, (fun x : Fin n → Ω ↦ x i) ⁻¹' {ω | attr (X ω) = A ω} := by
      ext x; simp [E₄_n]
    rw [heq]; exact MeasurableSet.iInter fun i ↦ measurable_pi_apply i hdiag
  have hE₄_prob : 1 - 0 ≤ (Pm.prod Pn).real ((Set.univ : Set (Fin m → Ω)) ×ˢ E₄_n) := by
    rw [sub_zero, measureReal_prod_snd_preimage]
    exact (measureReal_pi_forall_ae_eq_one P hA_eq hdiag).ge
  have h13 : 1 - (δ₁ + δ₃) ≤
      (Pm.prod Pn).real (E₁ ∩ (E₃_m ×ˢ (Set.univ : Set (Fin n → Ω)))) := by
    rw [sub_add_eq_sub_sub]
    exact measureReal_inter_ge_of_ge (Pm.prod Pn) hE₁_meas hE₁_prob hE₃_prob
  have h13_meas := hE₁_meas.inter (hE₃_m_meas.prod MeasurableSet.univ)
  have h134 : 1 - (δ₁ + δ₃) ≤ (Pm.prod Pn).real
      ((E₁ ∩ (E₃_m ×ˢ (Set.univ : Set (Fin n → Ω)))) ∩ ((Set.univ : Set (Fin m → Ω)) ×ˢ E₄_n)) := by
    linarith [measureReal_inter_ge_of_ge (Pm.prod Pn) h13_meas h13 hE₄_prob]
  have h134_meas := h13_meas.inter (MeasurableSet.univ.prod hE₄_n_meas)
  have h1342 := measureReal_inter_ge_of_ge (Pm.prod Pn) h134_meas h134 hE₂_prob
  have hprob : 1 - δ₁ - δ₂ - δ₃ ≤ (Pm.prod Pn).real
      (((E₁ ∩ (E₃_m ×ˢ (Set.univ : Set (Fin n → Ω)))) ∩
        ((Set.univ : Set (Fin m → Ω)) ×ˢ E₄_n)) ∩ (E₂_m ×ˢ (Set.univ : Set (Fin n → Ω)))) := by
    linarith
  refine hprob.trans (measureReal_mono fun ⟨ω_m, x_n⟩ ⟨⟨⟨h1, h3, _⟩, _, h4⟩, h2, _⟩ ↦ ?_)
  simp only [E₁, E₂_m, E₃_m, E₄_n, F₁, B₁, Set.mem_ofPred_eq] at h1 h2 h3 h4 ⊢
  refine csSup_le (⟨_, ⟨0, zero_mem_l1ClosedBall hR, rfl⟩⟩) ?_
  rintro _ ⟨lam, hlam, rfl⟩
  -- Rewrite `empiricalDualObj` and `mspDualObj` so `ε * ∑ |lam|` cancels.
  have hemp_eq : empiricalDualObj (fun i : Fin n ↦ rHat ω_m (X (x_n i)))
        (fun i a ↦ mspEmpiricalFeatureKnownA (pHatA ω_m) (A (x_n i)) a) ε lam =
      empiricalExpectation x_n (fun ω ↦ dualSurrogate
          (∑ a : 𝒜, lam a * mspEmpiricalFeatureKnownA (pHatA ω_m) (attr (X ω)) a)
          (rHat ω_m (X ω))) + ε * ∑ a : 𝒜, |lam a| := by
    rw [empiricalDualObj_def, empiricalExpectation_def]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [h4 i]
  have hpop_eq := mspDualObj_eq_integral_knownA_local P hX hA hA_pos hattr hA_eq r ε lam
  have hae_int : ∫ ω, dualSurrogate
        (∑ a : 𝒜, lam a * mspEmpiricalFeatureKnownA (pHatA ω_m) (attr (X ω)) a)
        (rHat ω_m (X ω)) ∂P =
      ∫ ω, dualSurrogate
        (∑ a : 𝒜, lam a * mspEmpiricalFeatureKnownA (pHatA ω_m) (A ω) a)
        (rHat ω_m (X ω)) ∂P :=
    integral_congr_ae (hA_eq.mono fun ω hω ↦ by dsimp only at hω ⊢; rw [hω])
  have hbdd1 : BddAbove ((F₁ (ω_m, x_n)) '' l1ClosedBall R) :=
    ((l1ClosedBall_isCompact R).image_of_continuousOn (hF₁_cont (ω_m, x_n))).bddAbove
  have hbdd2 : BddAbove ((fun lam' : 𝒜 → ℝ ↦
      |(∫ ω, dualSurrogate (∑ a : 𝒜, lam' a * mspEmpiricalFeatureKnownA (pHatA ω_m) (A ω) a)
            (rHat ω_m (X ω)) ∂P) -
          (∫ ω, dualSurrogate (∑ a : 𝒜, lam' a * mspEmpiricalFeatureKnownA (pHatA ω_m) (A ω) a)
            (r (X ω)) ∂P)|) '' l1ClosedBall R) :=
    ⟨(Real.log 2 + R * (1 / η - 1)) * condTVScoreDist P X A (rHat ω_m) r, by
      rintro _ ⟨lam', hlam', rfl⟩
      exact abs_integral_mspKnownA_rHat_sub_r_le_condTV P hX hA hA_pos (hrHat_p ω_m)
        (hrHat_mem ω_m) hr_meas hr_mem hF hlam'
        (fun aTrue a ↦ abs_mspEmpiricalFeatureKnownA_le_of_eta hη hη_card
          (truncEmpiricalProbA_mem A hη1 ω_m) aTrue a)⟩
  have ht1 : F₁ (ω_m, x_n) lam ≤ B₁ := (le_csSup hbdd1 ⟨lam, hlam, rfl⟩).trans h1
  have ht2 := (le_csSup hbdd2 ⟨lam, hlam, rfl⟩).trans h2
  have ht3 := (abs_integral_mspKnownA_pHat_sub_p_le_rel P hX hA hA_pos hr_meas hr_mem hlam
    (fun a ↦ hη.trans_le (truncEmpiricalProbA_mem A hη1 ω_m a).1)).trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ h3 a) hR)
  dsimp only [pHatA] at hemp_eq hae_int ht2 ht3
  dsimp only; rw [hemp_eq, hpop_eq, add_sub_add_right_eq_sub]
  dsimp only [F₁, pHatA] at ht1; rw [hae_int] at ht1
  refine (abs_sub_le _ (∫ ω, dualSurrogate (∑ a : 𝒜, lam a *
      mspEmpiricalFeatureKnownA (truncEmpiricalProbA A η ω_m) (A ω) a)
      (rHat ω_m (X ω)) ∂P) _).trans ?_
  refine (add_le_add ht1 (abs_sub_le _ (∫ ω, dualSurrogate (∑ a : 𝒜, lam a *
      mspEmpiricalFeatureKnownA (truncEmpiricalProbA A η ω_m) (A ω) a)
      (r (X ω)) ∂P) _)).trans ?_
  dsimp only [B₁]; linarith

/-- Finite-sample uniform convergence `(eqn:JunifConv)` for GEO on an arbitrary `l1ClosedBall R`. -/
theorem measureReal_sSup_geoEmpiricalDualObj_sub_geoDualObj_le_ge
    {Ω 𝒳 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [Fintype 𝒜] [Nonempty 𝒜] [DecidableEq 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → 𝒳} (hX : Measurable X)
    {Y : Ω → Fin 2} (hY : Measurable Y) {A : Ω → 𝒜} (hA : Measurable A)
    {attr : 𝒳 → 𝒜} (hattr : Measurable attr) (hA_eq : (fun ω ↦ attr (X ω)) =ᵐ[P] A)
    {m n : ℕ} (hn : 0 < n) {rHat : (Fin m → Ω) → 𝒳 → ℝ}
    (hrHat_meas : Measurable (Function.uncurry rHat))
    (hrHat_mem : ∀ ω_m x, rHat ω_m x ∈ Icc 0 1)
    {ε R η δ₁ δ₂ δ₃ E_TV : ℝ} (hR : 0 ≤ R) (hη : 0 < η)
    (hAY_ge : ∀ a y, η ≤ P.real {ω | A ω = a ∧ Y ω = y})
    (hδ₁ : 0 < δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₃ : 0 < δ₃) (hδ₃1 : δ₃ ≤ 1)
    (hm : (2 / η) * Real.log (2 * ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) / δ₃) < (m : ℝ))
    (hTV : 1 - δ₂ ≤ (Measure.pi fun _ : Fin m ↦ P).real
      {ω_m | condTVScoreDist P X A (rHat ω_m) (origScore P X Y) ≤ E_TV}) :
    1 - δ₁ - δ₂ - δ₃ ≤
      ((Measure.pi fun _ : Fin m ↦ P).prod (Measure.pi fun _ : Fin n ↦ P)).real
        {p : (Fin m → Ω) × (Fin n → Ω) |
          sSup ((fun lam : 𝒜 × Fin 2 → ℝ ↦
            |empiricalDualObj (fun i : Fin n ↦ rHat p.1 (X (p.2 i)))
                (fun i ay ↦ geoEmpiricalFeatureKnownA (truncEmpiricalProbY (𝒜 := 𝒜) Y η p.1)
                  (fun a y ↦ truncEmpiricalProbAY A Y η p.1 a y /
                    truncEmpiricalProbY (𝒜 := 𝒜) Y η p.1 y)
                  (A (p.2 i)) (rHat p.1 (X (p.2 i))) ay)
                ε lam -
              geoDualObj P X Y A (origScore P X Y) ε lam|) '' l1ClosedBall R) ≤
            (Real.log 2 + R * (1 / η - 1)) *
              (4 * √(2 * Real.log (2 * (Fintype.card (𝒜 × Fin 2) : ℝ)) / (n : ℝ)) +
                √(2 * Real.log (2 / δ₁) / (n : ℝ)) + E_TV) +
              R * ((∑ y : Fin 2, ∑ a : 𝒜,
                  √(2 * Real.log (2 * ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) / δ₃)) /
                    (√((m : ℝ) * P.real {ω | A ω = a ∧ Y ω = y}) -
                      √(2 * Real.log (2 * ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) / δ₃)))) +
                ∑ y : Fin 2,
                  √(2 * Real.log (2 * ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) / δ₃)) /
                    (√((m : ℝ) * P.real {ω | Y ω = y}) -
                      √(2 * Real.log (2 * ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) / δ₃))))} := by
  let Pm : Measure (Fin m → Ω) := Measure.pi fun _ : Fin m ↦ P
  let Pn : Measure (Fin n → Ω) := Measure.pi fun _ : Fin n ↦ P
  let pHatAY : (Fin m → Ω) → 𝒜 → Fin 2 → ℝ := truncEmpiricalProbAY A Y η
  let pHatY : (Fin m → Ω) → Fin 2 → ℝ := truncEmpiricalProbY (𝒜 := 𝒜) Y η
  have hAY_pos : ∀ a y, 0 < P.real {ω | A ω = a ∧ Y ω = y} := fun a y ↦ hη.trans_le (hAY_ge a y)
  have hA_pos : ∀ a, 0 < P.real {ω | A ω = a} := fun a ↦
    (hAY_pos a 0).trans_le (measureReal_mono fun _ h ↦ h.1)
  have hη_card : (Fintype.card 𝒜 : ℝ) * η ≤ 1 := by
    have hs_meas : ∀ a : 𝒜, MeasurableSet {ω | A ω = a ∧ Y ω = (0 : Fin 2)} := fun a ↦
      (hA (measurableSet_singleton a)).inter (hY (measurableSet_singleton 0))
    have hs_disj : Pairwise fun a₁ a₂ : 𝒜 ↦
        Disjoint {ω | A ω = a₁ ∧ Y ω = (0 : Fin 2)} {ω | A ω = a₂ ∧ Y ω = (0 : Fin 2)} :=
      fun a₁ a₂ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.1.symm.trans h2.1)
    calc (Fintype.card 𝒜 : ℝ) * η = ∑ _a : 𝒜, η := by simp
      _ ≤ ∑ a : 𝒜, P.real {ω | A ω = a ∧ Y ω = (0 : Fin 2)} :=
          Finset.sum_le_sum fun a _ ↦ hAY_ge a 0
      _ = P.real (⋃ a : 𝒜, {ω | A ω = a ∧ Y ω = (0 : Fin 2)}) :=
          (measureReal_iUnion_fintype hs_disj hs_meas).symm
      _ ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hη1 : η ≤ 1 := by
    have h1 : (1 : ℝ) ≤ (Fintype.card 𝒜 : ℝ) := by exact_mod_cast Fintype.card_pos (α := 𝒜)
    nlinarith
  have hF : 0 ≤ 1 / η - 1 := sub_nonneg.mpr (one_le_one_div hη hη1)
  have hrHat_p : ∀ ω_m, Measurable (rHat ω_m) := fun ω_m ↦
    hrHat_meas.comp (measurable_const.prodMk measurable_id)
  have hpHatAY_ge : ∀ ω_m a y, η ≤ pHatAY ω_m a y := fun ω_m a y ↦
    truncEmpiricalProbAY_ge A Y η ω_m a y
  have hpHatY_ge : ∀ ω_m y, (Fintype.card 𝒜 : ℝ) * η ≤ pHatY ω_m y := fun ω_m y ↦
    truncEmpiricalProbY_ge Y η ω_m y
  have hpHatY_le : ∀ ω_m y, pHatY ω_m y ≤ 1 := fun ω_m y ↦
    truncEmpiricalProbY_le Y hη_card ω_m y
  have hpHatAY_le : ∀ ω_m a y, pHatAY ω_m a y ≤ pHatY ω_m y := fun ω_m a y ↦
    truncEmpiricalProbAY_le_Y A Y hη.le ω_m a y
  have hpHatAY_pos : ∀ ω_m a y, 0 < pHatAY ω_m a y := fun ω_m a y ↦ hη.trans_le (hpHatAY_ge ω_m a y)
  have hpHatY_pos : ∀ ω_m y, 0 < pHatY ω_m y := fun ω_m y ↦
    lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr Fintype.card_pos) hη) (hpHatY_ge ω_m y)
  -- Express GEO feature explicitly for measurability.
  have hgeo_feat_eq : ∀ (ω_m : Fin m → Ω) (a₀ a : 𝒜) (y : Fin 2) (rVal : ℝ),
      geoEmpiricalFeatureKnownA (pHatY ω_m) (fun a' y' ↦ pHatAY ω_m a' y' / pHatY ω_m y')
        a₀ rVal (a, y) =
      (if y = 1 then rVal else 1 - rVal) *
        ((if a₀ = a then (1 : ℝ) else 0) / pHatAY ω_m a y - 1 / pHatY ω_m y) :=
    fun ω_m a₀ a y rVal ↦ by
      have h1 := sum_mul_geoEmpiricalFeatureKnownA (pHatY ω_m)
        (fun a' y' ↦ pHatAY ω_m a' y' / pHatY ω_m y')
        (fun y' ↦ (hpHatY_pos ω_m y').ne')
        (fun a' y' ↦ div_ne_zero (hpHatAY_pos ω_m a' y').ne' (hpHatY_pos ω_m y').ne')
        (fun p : 𝒜 × Fin 2 ↦ if p = (a, y) then (1 : ℝ) else 0) a₀ rVal
      have hlhs : ∑ p : 𝒜 × Fin 2, (if p = (a, y) then (1 : ℝ) else 0) *
          geoEmpiricalFeatureKnownA (pHatY ω_m) (fun a' y' ↦ pHatAY ω_m a' y' / pHatY ω_m y')
            a₀ rVal p =
          geoEmpiricalFeatureKnownA (pHatY ω_m) (fun a' y' ↦ pHatAY ω_m a' y' / pHatY ω_m y')
            a₀ rVal (a, y) := by simp
      rw [hlhs, Fin.sum_univ_two] at h1
      fin_cases y <;> by_cases ha : a₀ = a <;>
        simp only [ha, ↓reduceIte, Prod.ext_iff, Fin.zero_eta, Fin.mk_one, Fin.isValue,
          zero_ne_one, one_ne_zero, and_false, and_true, Finset.sum_ite_eq', Finset.mem_univ,
          Finset.sum_const_zero, zero_div] at h1 ⊢
      all_goals
        have := (hpHatAY_pos ω_m a 0).ne'; have := (hpHatY_pos ω_m 0).ne'
        have := (hpHatAY_pos ω_m a 1).ne'; have := (hpHatY_pos ω_m 1).ne'
        rw [h1]; field_simp; ring
  let B₁ : ℝ := (Real.log 2 + R * (1 / η - 1)) *
    (4 * √(2 * Real.log (2 * (Fintype.card (𝒜 × Fin 2) : ℝ)) / (n : ℝ)) +
      √(2 * Real.log (2 / δ₁) / (n : ℝ)))
  let F₁ : ((Fin m → Ω) × (Fin n → Ω)) → (𝒜 × Fin 2 → ℝ) → ℝ := fun p lam ↦
    |empiricalExpectation p.2 (fun ω ↦ dualSurrogate
        (∑ ay : 𝒜 × Fin 2, lam ay *
          geoEmpiricalFeatureKnownA (pHatY p.1) (fun a y ↦ pHatAY p.1 a y / pHatY p.1 y)
            (attr (X ω)) (rHat p.1 (X ω)) ay)
        (rHat p.1 (X ω))) -
      ∫ ω, dualSurrogate
        (∑ ay : 𝒜 × Fin 2, lam ay *
          geoEmpiricalFeatureKnownA (pHatY p.1) (fun a y ↦ pHatAY p.1 a y / pHatY p.1 y)
            (attr (X ω)) (rHat p.1 (X ω)) ay)
        (rHat p.1 (X ω)) ∂P|
  let E₁ : Set ((Fin m → Ω) × (Fin n → Ω)) := {p | sSup ((F₁ p) '' l1ClosedBall R) ≤ B₁}
  have hF₁_meas : ∀ lam ∈ l1ClosedBall R, Measurable (fun p ↦ F₁ p lam) := fun lam _ ↦ by
    have hfeat_joint : ∀ ay : 𝒜 × Fin 2, Measurable (fun q : (Fin m → Ω) × Ω ↦
        geoEmpiricalFeatureKnownA (pHatY q.1) (fun a y ↦ pHatAY q.1 a y / pHatY q.1 y)
          (attr (X q.2)) (rHat q.1 (X q.2)) ay) := fun ⟨a, y⟩ ↦ by
      have heq : (fun q : (Fin m → Ω) × Ω ↦
            geoEmpiricalFeatureKnownA (pHatY q.1) (fun a' y' ↦ pHatAY q.1 a' y' / pHatY q.1 y')
              (attr (X q.2)) (rHat q.1 (X q.2)) (a, y)) =
          fun q ↦ (if y = 1 then rHat q.1 (X q.2) else 1 - rHat q.1 (X q.2)) *
            ((if attr (X q.2) = a then (1 : ℝ) else 0) / pHatAY q.1 a y - 1 / pHatY q.1 y) := by
        ext q; exact hgeo_feat_eq q.1 (attr (X q.2)) a y (rHat q.1 (X q.2))
      rw [heq]
      have hr_joint : Measurable (fun q : (Fin m → Ω) × Ω ↦ rHat q.1 (X q.2)) :=
        hrHat_meas.comp (measurable_fst.prodMk (hX.comp measurable_snd))
      refine Measurable.mul ?_ ?_
      · split_ifs
        · exact hr_joint
        · exact measurable_const.sub hr_joint
      · exact ((Measurable.ite ((hattr.comp (hX.comp measurable_snd)) (measurableSet_singleton a))
            measurable_const measurable_const).div
          ((measurable_truncEmpiricalProbAY hA hY η a y).comp measurable_fst)).sub
          (measurable_const.div
            ((measurable_truncEmpiricalProbY (𝒜 := 𝒜) hY η y).comp measurable_fst))
    have hphi_joint : Measurable (fun q : (Fin m → Ω) × Ω ↦
        dualSurrogate (∑ ay : 𝒜 × Fin 2, lam ay *
          geoEmpiricalFeatureKnownA (pHatY q.1) (fun a y ↦ pHatAY q.1 a y / pHatY q.1 y)
            (attr (X q.2)) (rHat q.1 (X q.2)) ay) (rHat q.1 (X q.2))) := by
      have heq : (fun q : (Fin m → Ω) × Ω ↦
            dualSurrogate (∑ ay : 𝒜 × Fin 2, lam ay *
              geoEmpiricalFeatureKnownA (pHatY q.1) (fun a y ↦ pHatAY q.1 a y / pHatY q.1 y)
                (attr (X q.2)) (rHat q.1 (X q.2)) ay) (rHat q.1 (X q.2))) =
          fun q ↦ dualSurrogate (∑ ay : 𝒜 × Fin 2, lam ay *
              geoEmpiricalFeatureKnownA (pHatY q.1) (fun a y ↦ pHatAY q.1 a y / pHatY q.1 y)
                (attr (X q.2)) (rHat q.1 (X q.2)) ay) (clamp01 (rHat q.1 (X q.2))) := by
        ext q; rw [clamp01_eq_self (hrHat_mem q.1 (X q.2))]
      rw [heq]
      have hcont : Continuous (fun z : ℝ × ℝ ↦ dualSurrogate z.1 (clamp01 z.2)) :=
        continuousOn_dualSurrogate.comp_continuous
          (continuous_fst.prodMk (continuous_clamp01.comp continuous_snd))
          fun z ↦ ⟨trivial, clamp01_mem_Icc z.2⟩
      exact hcont.measurable.comp ((Finset.measurable_sum Finset.univ fun ay _ ↦
        measurable_const.mul (hfeat_joint ay)).prodMk
        (hrHat_meas.comp (measurable_fst.prodMk (hX.comp measurable_snd))))
    have hemp_meas : Measurable (fun p : (Fin m → Ω) × (Fin n → Ω) ↦
        empiricalExpectation p.2 (fun ω ↦ dualSurrogate
          (∑ ay : 𝒜 × Fin 2, lam ay *
            geoEmpiricalFeatureKnownA (pHatY p.1) (fun a y ↦ pHatAY p.1 a y / pHatY p.1 y)
              (attr (X ω)) (rHat p.1 (X ω)) ay) (rHat p.1 (X ω)))) := by
      refine measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
      exact hphi_joint.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
    have hpop_meas : Measurable (fun p : (Fin m → Ω) × (Fin n → Ω) ↦
        ∫ ω, dualSurrogate
          (∑ ay : 𝒜 × Fin 2, lam ay *
            geoEmpiricalFeatureKnownA (pHatY p.1) (fun a y ↦ pHatAY p.1 a y / pHatY p.1 y)
              (attr (X ω)) (rHat p.1 (X ω)) ay) (rHat p.1 (X ω)) ∂P) :=
      (hphi_joint.stronglyMeasurable.integral_prod_right' (ν := P)).measurable.comp measurable_fst
    exact continuous_abs.measurable.comp (hemp_meas.sub hpop_meas)
  have hfeat_meas_x : ∀ (ω_m : Fin m → Ω) (ay : 𝒜 × Fin 2), Measurable (fun x : 𝒳 ↦
      geoEmpiricalFeatureKnownA (pHatY ω_m) (fun a y ↦ pHatAY ω_m a y / pHatY ω_m y)
        (attr x) (rHat ω_m x) ay) := fun ω_m ⟨a, y⟩ ↦ by
    have heq : (fun x : 𝒳 ↦
          geoEmpiricalFeatureKnownA (pHatY ω_m) (fun a' y' ↦ pHatAY ω_m a' y' / pHatY ω_m y')
            (attr x) (rHat ω_m x) (a, y)) =
        fun x ↦ (if y = 1 then rHat ω_m x else 1 - rHat ω_m x) *
          ((if attr x = a then (1 : ℝ) else 0) / pHatAY ω_m a y - 1 / pHatY ω_m y) := by
      ext x; exact hgeo_feat_eq ω_m (attr x) a y (rHat ω_m x)
    rw [heq]
    refine Measurable.mul ?_ ?_
    · split_ifs
      · exact hrHat_p ω_m
      · exact measurable_const.sub (hrHat_p ω_m)
    · exact ((Measurable.ite (hattr (measurableSet_singleton a)) measurable_const
        measurable_const).div_const _).sub measurable_const
  have hF₁_cont : ∀ p, ContinuousOn (F₁ p) (l1ClosedBall R) := fun p ↦ by
    have hlip : ∀ (lam₁ lam₂ : 𝒜 × Fin 2 → ℝ),
        |F₁ p lam₁ - F₁ p lam₂| ≤ 2 * (1 / η - 1) * ∑ ay : 𝒜 × Fin 2, |lam₁ ay - lam₂ ay| :=
      fun lam₁ lam₂ ↦ by
        have hf_bd : ∀ x ay, |geoEmpiricalFeatureKnownA (pHatY p.1)
            (fun a y ↦ pHatAY p.1 a y / pHatY p.1 y) (attr x) (rHat p.1 x) ay| ≤ 1 / η - 1 :=
          fun x ay ↦ abs_geoEmpiricalFeatureKnownA_pair_le_of_eta hη (hpHatAY_ge p.1)
            (hpHatAY_le p.1) (hpHatY_ge p.1) (hpHatY_le p.1) (attr x) (hrHat_mem p.1 x) ay
        have hpt : ∀ ω, |dualSurrogate (∑ ay : 𝒜 × Fin 2, lam₁ ay *
              geoEmpiricalFeatureKnownA (pHatY p.1) (fun a y ↦ pHatAY p.1 a y / pHatY p.1 y)
                (attr (X ω)) (rHat p.1 (X ω)) ay) (rHat p.1 (X ω)) -
            dualSurrogate (∑ ay : 𝒜 × Fin 2, lam₂ ay *
              geoEmpiricalFeatureKnownA (pHatY p.1) (fun a y ↦ pHatAY p.1 a y / pHatY p.1 y)
                (attr (X ω)) (rHat p.1 (X ω)) ay) (rHat p.1 (X ω))| ≤
            (1 / η - 1) * ∑ ay : 𝒜 × Fin 2, |lam₁ ay - lam₂ ay| := fun ω ↦ by
          refine (abs_dualSurrogate_sub_le _ _ (hrHat_mem p.1 (X ω))).trans ?_
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ay _ ↦ ?_)
          rw [← sub_mul, abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hf_bd (X ω) ay) (abs_nonneg _)
        have hemp_diff : |empiricalExpectation p.2 (fun ω ↦ dualSurrogate
              (∑ ay : 𝒜 × Fin 2, lam₁ ay *
                geoEmpiricalFeatureKnownA (pHatY p.1) (fun a y ↦ pHatAY p.1 a y / pHatY p.1 y)
                  (attr (X ω)) (rHat p.1 (X ω)) ay) (rHat p.1 (X ω))) -
            empiricalExpectation p.2 (fun ω ↦ dualSurrogate
              (∑ ay : 𝒜 × Fin 2, lam₂ ay *
                geoEmpiricalFeatureKnownA (pHatY p.1) (fun a y ↦ pHatAY p.1 a y / pHatY p.1 y)
                  (attr (X ω)) (rHat p.1 (X ω)) ay) (rHat p.1 (X ω)))| ≤
            (1 / η - 1) * ∑ ay : 𝒜 × Fin 2, |lam₁ ay - lam₂ ay| := by
          simp only [empiricalExpectation_def, ← mul_sub, ← Finset.sum_sub_distrib,
            Fintype.card_fin]
          rw [abs_mul, abs_of_nonneg (by positivity)]
          have hsum := (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpt (p.2 i))
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
          calc (n : ℝ)⁻¹ * |∑ i : Fin n, _|
              ≤ (n : ℝ)⁻¹ * ((n : ℝ) * ((1 / η - 1) * ∑ ay : 𝒜 × Fin 2, |lam₁ ay - lam₂ ay|)) :=
                mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg n))
            _ = (1 / η - 1) * ∑ ay : 𝒜 × Fin 2, |lam₁ ay - lam₂ ay| :=
                inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hn.ne') _
        have hint_of : ∀ lam : 𝒜 × Fin 2 → ℝ, Integrable (fun ω ↦ dualSurrogate
            (∑ ay : 𝒜 × Fin 2, lam ay *
              geoEmpiricalFeatureKnownA (pHatY p.1) (fun a y ↦ pHatAY p.1 a y / pHatY p.1 y)
                (attr (X ω)) (rHat p.1 (X ω)) ay) (rHat p.1 (X ω))) P := fun lam ↦ by
          have hm : Measurable (fun ω ↦ dualSurrogate (∑ ay : 𝒜 × Fin 2, lam ay *
              geoEmpiricalFeatureKnownA (pHatY p.1) (fun a y ↦ pHatAY p.1 a y / pHatY p.1 y)
                (attr (X ω)) (rHat p.1 (X ω)) ay) (rHat p.1 (X ω))) := by
            have heq : (fun ω ↦ dualSurrogate (∑ ay : 𝒜 × Fin 2, lam ay *
                geoEmpiricalFeatureKnownA (pHatY p.1) (fun a y ↦ pHatAY p.1 a y / pHatY p.1 y)
                  (attr (X ω)) (rHat p.1 (X ω)) ay) (rHat p.1 (X ω))) =
              fun ω ↦ dualSurrogate (∑ ay : 𝒜 × Fin 2, lam ay *
                geoEmpiricalFeatureKnownA (pHatY p.1) (fun a y ↦ pHatAY p.1 a y / pHatY p.1 y)
                  (attr (X ω)) (rHat p.1 (X ω)) ay) (clamp01 (rHat p.1 (X ω))) := by
              ext ω; rw [clamp01_eq_self (hrHat_mem p.1 (X ω))]
            rw [heq]
            have hcont : Continuous (fun z : ℝ × ℝ ↦ dualSurrogate z.1 (clamp01 z.2)) :=
              continuousOn_dualSurrogate.comp_continuous
                (continuous_fst.prodMk (continuous_clamp01.comp continuous_snd))
                fun z ↦ ⟨trivial, clamp01_mem_Icc z.2⟩
            exact hcont.measurable.comp ((Finset.measurable_sum Finset.univ fun ay _ ↦
              measurable_const.mul ((hfeat_meas_x p.1 ay).comp hX)).prodMk ((hrHat_p p.1).comp hX))
          exact Integrable.of_bound hm.aestronglyMeasurable
            (Real.log 2 + (∑ ay : 𝒜 × Fin 2, |lam ay|) * (1 / η - 1)) (ae_of_all P fun ω ↦ by
              rw [Real.norm_eq_abs]
              exact abs_dualSurrogate_sum_le (hrHat_mem p.1 (X ω)) hF (hf_bd (X ω)) le_rfl)
        have hpop_diff : |(∫ ω, dualSurrogate (∑ ay : 𝒜 × Fin 2, lam₁ ay *
              geoEmpiricalFeatureKnownA (pHatY p.1) (fun a y ↦ pHatAY p.1 a y / pHatY p.1 y)
                (attr (X ω)) (rHat p.1 (X ω)) ay) (rHat p.1 (X ω)) ∂P) -
            (∫ ω, dualSurrogate (∑ ay : 𝒜 × Fin 2, lam₂ ay *
              geoEmpiricalFeatureKnownA (pHatY p.1) (fun a y ↦ pHatAY p.1 a y / pHatY p.1 y)
                (attr (X ω)) (rHat p.1 (X ω)) ay) (rHat p.1 (X ω)) ∂P)| ≤
            (1 / η - 1) * ∑ ay : 𝒜 × Fin 2, |lam₁ ay - lam₂ ay| := by
          rw [← integral_sub (hint_of lam₁) (hint_of lam₂)]
          calc |∫ ω, _ ∂P| ≤ ∫ ω, |_| ∂P := abs_integral_le_integral_abs
            _ ≤ ∫ _ω : Ω, (1 / η - 1) * ∑ ay : 𝒜 × Fin 2, |lam₁ ay - lam₂ ay| ∂P :=
                integral_mono ((hint_of lam₁).sub (hint_of lam₂)).abs (integrable_const _) hpt
            _ = (1 / η - 1) * ∑ ay : 𝒜 × Fin 2, |lam₁ ay - lam₂ ay| := by simp
        have htri : |F₁ p lam₁ - F₁ p lam₂| ≤
            |(empiricalExpectation p.2 (fun ω ↦ dualSurrogate
                (∑ ay : 𝒜 × Fin 2, lam₁ ay *
                  geoEmpiricalFeatureKnownA (pHatY p.1) (fun a y ↦ pHatAY p.1 a y / pHatY p.1 y)
                    (attr (X ω)) (rHat p.1 (X ω)) ay) (rHat p.1 (X ω))) -
              empiricalExpectation p.2 (fun ω ↦ dualSurrogate
                (∑ ay : 𝒜 × Fin 2, lam₂ ay *
                  geoEmpiricalFeatureKnownA (pHatY p.1) (fun a y ↦ pHatAY p.1 a y / pHatY p.1 y)
                    (attr (X ω)) (rHat p.1 (X ω)) ay) (rHat p.1 (X ω)))) -
             ((∫ ω, dualSurrogate (∑ ay : 𝒜 × Fin 2, lam₁ ay *
                geoEmpiricalFeatureKnownA (pHatY p.1) (fun a y ↦ pHatAY p.1 a y / pHatY p.1 y)
                  (attr (X ω)) (rHat p.1 (X ω)) ay) (rHat p.1 (X ω)) ∂P) -
              (∫ ω, dualSurrogate (∑ ay : 𝒜 × Fin 2, lam₂ ay *
                geoEmpiricalFeatureKnownA (pHatY p.1) (fun a y ↦ pHatAY p.1 a y / pHatY p.1 y)
                  (attr (X ω)) (rHat p.1 (X ω)) ay) (rHat p.1 (X ω)) ∂P))| := by
          have h := abs_abs_sub_abs_le_abs_sub
            (empiricalExpectation p.2 (fun ω ↦ dualSurrogate
                (∑ ay : 𝒜 × Fin 2, lam₁ ay *
                  geoEmpiricalFeatureKnownA (pHatY p.1) (fun a y ↦ pHatAY p.1 a y / pHatY p.1 y)
                    (attr (X ω)) (rHat p.1 (X ω)) ay) (rHat p.1 (X ω))) -
              ∫ ω, dualSurrogate (∑ ay : 𝒜 × Fin 2, lam₁ ay *
                geoEmpiricalFeatureKnownA (pHatY p.1) (fun a y ↦ pHatAY p.1 a y / pHatY p.1 y)
                  (attr (X ω)) (rHat p.1 (X ω)) ay) (rHat p.1 (X ω)) ∂P)
            (empiricalExpectation p.2 (fun ω ↦ dualSurrogate
                (∑ ay : 𝒜 × Fin 2, lam₂ ay *
                  geoEmpiricalFeatureKnownA (pHatY p.1) (fun a y ↦ pHatAY p.1 a y / pHatY p.1 y)
                    (attr (X ω)) (rHat p.1 (X ω)) ay) (rHat p.1 (X ω))) -
              ∫ ω, dualSurrogate (∑ ay : 𝒜 × Fin 2, lam₂ ay *
                geoEmpiricalFeatureKnownA (pHatY p.1) (fun a y ↦ pHatAY p.1 a y / pHatY p.1 y)
                  (attr (X ω)) (rHat p.1 (X ω)) ay) (rHat p.1 (X ω)) ∂P)
          simpa only [F₁, sub_sub_sub_comm] using h
        linarith [htri.trans (abs_sub _ _)]
    refine (continuous_iff_continuousAt.mpr fun lam ↦
      Metric.continuousAt_iff.mpr fun γ hγ ↦ ?_).continuousOn
    set C : ℝ := 2 * (1 / η - 1) * (Fintype.card (𝒜 × Fin 2) : ℝ) + 1
    have hC_pos : 0 < C := by positivity
    refine ⟨γ / C, div_pos hγ hC_pos, fun lam' hdist ↦ ?_⟩
    rw [Real.dist_eq]
    have hsum : ∑ ay : 𝒜 × Fin 2, |lam' ay - lam ay| ≤
        (Fintype.card (𝒜 × Fin 2) : ℝ) * dist lam' lam := by
      calc ∑ ay : 𝒜 × Fin 2, |lam' ay - lam ay|
          ≤ ∑ _ay : 𝒜 × Fin 2, dist lam' lam := Finset.sum_le_sum fun ay _ ↦ by
            simpa [Real.dist_eq] using dist_le_pi_dist lam' lam ay
        _ = (Fintype.card (𝒜 × Fin 2) : ℝ) * dist lam' lam := by simp
    have h1 := (hlip lam' lam).trans (mul_le_mul_of_nonneg_left hsum (by positivity))
    have h2 : 2 * (1 / η - 1) * ((Fintype.card (𝒜 × Fin 2) : ℝ) * dist lam' lam) ≤
        C * dist lam' lam := by
      have : C * dist lam' lam =
          2 * (1 / η - 1) * ((Fintype.card (𝒜 × Fin 2) : ℝ) * dist lam' lam) + dist lam' lam := by
        dsimp [C]; ring
      linarith [dist_nonneg (x := lam') (y := lam)]
    have h3 : C * dist lam' lam < C * (γ / C) := mul_lt_mul_of_pos_left hdist hC_pos
    rw [mul_div_cancel₀ γ hC_pos.ne'] at h3
    linarith
  have hE₁_meas : MeasurableSet E₁ :=
    measurableSet_le (measurable_sSup_l1ClosedBall hR hF₁_meas hF₁_cont) measurable_const
  have hE₁_prob : 1 - δ₁ ≤ (Pm.prod Pn).real E₁ := by
    refine measureReal_prod_ge_of_sections Pm Pn hE₁_meas (by linarith) fun ω_m ↦ ?_
    have hsec := lem_dualConsistency1_general P hX hn hR hF hδ₁ hδ₁1
      (fEst := fun x ay ↦ geoEmpiricalFeatureKnownA (pHatY ω_m)
        (fun a y ↦ pHatAY ω_m a y / pHatY ω_m y) (attr x) (rHat ω_m x) ay)
      (hfeat_meas_x ω_m)
      (fun x ay ↦ abs_geoEmpiricalFeatureKnownA_pair_le_of_eta hη (hpHatAY_ge ω_m)
        (hpHatAY_le ω_m) (hpHatY_ge ω_m) (hpHatY_le ω_m) (attr x) (hrHat_mem ω_m x) ay)
      (hrHat_p ω_m) (hrHat_mem ω_m)
    simpa only [E₁, F₁, B₁, Set.preimage_ofPred_eq] using hsec
  let E₂_m : Set (Fin m → Ω) := {ω_m |
    sSup ((fun lam : 𝒜 × Fin 2 → ℝ ↦
      |(∫ ω, dualSurrogate (∑ ay : 𝒜 × Fin 2, lam ay *
            geoEmpiricalFeatureKnownA (pHatY ω_m) (fun a y ↦ pHatAY ω_m a y / pHatY ω_m y)
              (A ω) (rHat ω_m (X ω)) ay) (rHat ω_m (X ω)) ∂P) -
          (∫ ω, dualSurrogate (∑ ay : 𝒜 × Fin 2, lam ay *
            geoEmpiricalFeatureKnownA (pHatY ω_m) (fun a y ↦ pHatAY ω_m a y / pHatY ω_m y)
              (A ω) (origScore P X Y (X ω)) ay) (origScore P X Y (X ω)) ∂P)|) '' l1ClosedBall R) ≤
      (Real.log 2 + R * (1 / η - 1)) * E_TV}
  have hE₂_m : 1 - δ₂ ≤ Pm.real E₂_m :=
    lem_dualConsistency3_geo_ball P Pm hX hA hA_pos (origScore_measurable P X Y)
      (origScore_mem_Icc P X Y) hrHat_p hrHat_mem hR hη hpHatAY_ge hpHatAY_le hpHatY_ge hpHatY_le
      hTV
  have hE₂_prob : 1 - δ₂ ≤ (Pm.prod Pn).real (E₂_m ×ˢ (Set.univ : Set (Fin n → Ω))) := by
    rw [measureReal_prod_fst_preimage]; exact hE₂_m
  let E₃_m : Set (Fin m → Ω) := {ω_m : Fin m → Ω |
    (∀ a : 𝒜, ∀ y : Fin 2,
      |P.real {ω | A ω = a ∧ Y ω = y} / truncEmpiricalProbAY A Y η ω_m a y - 1| ≤
      √(2 * Real.log (2 * ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) / δ₃)) /
        (√((m : ℝ) * P.real {ω | A ω = a ∧ Y ω = y}) -
          √(2 * Real.log (2 * ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) / δ₃)))) ∧
    (∀ y : Fin 2, |P.real {ω | Y ω = y} / truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m y - 1| ≤
      √(2 * Real.log (2 * ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) / δ₃)) /
        (√((m : ℝ) * P.real {ω | Y ω = y}) -
          √(2 * Real.log (2 * ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) / δ₃))))}
  obtain ⟨hE₃_m_meas, hE₃_m⟩ := lem_chernoffRel_geo_all P hY hA hη hAY_ge hδ₃ hδ₃1 hm
  have hE₃_prob : 1 - δ₃ ≤ (Pm.prod Pn).real (E₃_m ×ˢ (Set.univ : Set (Fin n → Ω))) := by
    rw [measureReal_prod_fst_preimage]; exact hE₃_m
  let E₄_n : Set (Fin n → Ω) := {x_n | ∀ i : Fin n, attr (X (x_n i)) = A (x_n i)}
  have hdiag : MeasurableSet {ω | attr (X ω) = A ω} :=
    measurableSet_eq_fun (hattr.comp hX) hA
  have hE₄_n_meas : MeasurableSet E₄_n := by
    have heq : E₄_n = ⋂ i : Fin n, (fun x : Fin n → Ω ↦ x i) ⁻¹' {ω | attr (X ω) = A ω} := by
      ext x; simp [E₄_n]
    rw [heq]; exact MeasurableSet.iInter fun i ↦ measurable_pi_apply i hdiag
  have hE₄_prob : 1 - 0 ≤ (Pm.prod Pn).real ((Set.univ : Set (Fin m → Ω)) ×ˢ E₄_n) := by
    rw [sub_zero, measureReal_prod_snd_preimage]
    exact (measureReal_pi_forall_ae_eq_one P hA_eq hdiag).ge
  have h13 : 1 - (δ₁ + δ₃) ≤
      (Pm.prod Pn).real (E₁ ∩ (E₃_m ×ˢ (Set.univ : Set (Fin n → Ω)))) := by
    rw [sub_add_eq_sub_sub]
    exact measureReal_inter_ge_of_ge (Pm.prod Pn) hE₁_meas hE₁_prob hE₃_prob
  have h13_meas := hE₁_meas.inter (hE₃_m_meas.prod MeasurableSet.univ)
  have h134 : 1 - (δ₁ + δ₃) ≤ (Pm.prod Pn).real
      ((E₁ ∩ (E₃_m ×ˢ (Set.univ : Set (Fin n → Ω)))) ∩ ((Set.univ : Set (Fin m → Ω)) ×ˢ E₄_n)) := by
    linarith [measureReal_inter_ge_of_ge (Pm.prod Pn) h13_meas h13 hE₄_prob]
  have h134_meas := h13_meas.inter (MeasurableSet.univ.prod hE₄_n_meas)
  have h1342 := measureReal_inter_ge_of_ge (Pm.prod Pn) h134_meas h134 hE₂_prob
  have hprob : 1 - δ₁ - δ₂ - δ₃ ≤ (Pm.prod Pn).real
      (((E₁ ∩ (E₃_m ×ˢ (Set.univ : Set (Fin n → Ω)))) ∩
        ((Set.univ : Set (Fin m → Ω)) ×ˢ E₄_n)) ∩ (E₂_m ×ˢ (Set.univ : Set (Fin n → Ω)))) := by
    linarith
  refine hprob.trans (measureReal_mono fun ⟨ω_m, x_n⟩ ⟨⟨⟨h1, h3, _⟩, _, h4⟩, h2, _⟩ ↦ ?_)
  simp only [E₁, E₂_m, E₃_m, E₄_n, F₁, B₁, Set.mem_ofPred_eq] at h1 h2 h3 h4 ⊢
  refine csSup_le (⟨_, ⟨0, zero_mem_l1ClosedBall hR, rfl⟩⟩) ?_
  rintro _ ⟨lam, hlam, rfl⟩
  have hemp_eq : empiricalDualObj (fun i : Fin n ↦ rHat ω_m (X (x_n i)))
        (fun i ay ↦ geoEmpiricalFeatureKnownA (pHatY ω_m)
          (fun a y ↦ pHatAY ω_m a y / pHatY ω_m y) (A (x_n i)) (rHat ω_m (X (x_n i))) ay)
        ε lam =
      empiricalExpectation x_n (fun ω ↦ dualSurrogate
          (∑ ay : 𝒜 × Fin 2, lam ay * geoEmpiricalFeatureKnownA (pHatY ω_m)
            (fun a y ↦ pHatAY ω_m a y / pHatY ω_m y) (attr (X ω)) (rHat ω_m (X ω)) ay)
          (rHat ω_m (X ω))) + ε * ∑ ay : 𝒜 × Fin 2, |lam ay| := by
    rw [empiricalDualObj_def, empiricalExpectation_def]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [h4 i]
  have hpop_eq := geoDualObj_eq_integral_knownA_local P hX hY hA hAY_pos hattr hA_eq ε lam
  have hae_int : ∫ ω, dualSurrogate (∑ ay : 𝒜 × Fin 2, lam ay *
        geoEmpiricalFeatureKnownA (pHatY ω_m) (fun a y ↦ pHatAY ω_m a y / pHatY ω_m y)
          (attr (X ω)) (rHat ω_m (X ω)) ay) (rHat ω_m (X ω)) ∂P =
      ∫ ω, dualSurrogate (∑ ay : 𝒜 × Fin 2, lam ay *
        geoEmpiricalFeatureKnownA (pHatY ω_m) (fun a y ↦ pHatAY ω_m a y / pHatY ω_m y)
          (A ω) (rHat ω_m (X ω)) ay) (rHat ω_m (X ω)) ∂P :=
    integral_congr_ae (hA_eq.mono fun ω hω ↦ by dsimp only at hω ⊢; rw [hω])
  have hbdd1 : BddAbove ((F₁ (ω_m, x_n)) '' l1ClosedBall R) :=
    ((l1ClosedBall_isCompact R).image_of_continuousOn (hF₁_cont (ω_m, x_n))).bddAbove
  have hbdd2 : BddAbove ((fun lam' : 𝒜 × Fin 2 → ℝ ↦
      |(∫ ω, dualSurrogate (∑ ay : 𝒜 × Fin 2, lam' ay *
            geoEmpiricalFeatureKnownA (pHatY ω_m) (fun a y ↦ pHatAY ω_m a y / pHatY ω_m y)
              (A ω) (rHat ω_m (X ω)) ay) (rHat ω_m (X ω)) ∂P) -
          (∫ ω, dualSurrogate (∑ ay : 𝒜 × Fin 2, lam' ay *
            geoEmpiricalFeatureKnownA (pHatY ω_m) (fun a y ↦ pHatAY ω_m a y / pHatY ω_m y)
              (A ω) (origScore P X Y (X ω)) ay) (origScore P X Y (X ω)) ∂P)|)
      '' l1ClosedBall R) :=
    ⟨(Real.log 2 + R * (1 / η - 1)) * condTVScoreDist P X A (rHat ω_m) (origScore P X Y), by
      rintro _ ⟨lam', hlam', rfl⟩
      exact abs_integral_geoKnownA_rHat_sub_r_le_condTV P hX hA hA_pos (hrHat_p ω_m)
        (hrHat_mem ω_m) (origScore_measurable P X Y) (origScore_mem_Icc P X Y) hη hlam'
        (hpHatAY_ge ω_m) (hpHatAY_le ω_m) (hpHatY_ge ω_m) (hpHatY_le ω_m)⟩
  have ht1 : F₁ (ω_m, x_n) lam ≤ B₁ := (le_csSup hbdd1 ⟨lam, hlam, rfl⟩).trans h1
  have ht2 := (le_csSup hbdd2 ⟨lam, hlam, rfl⟩).trans h2
  have ht3 := (abs_integral_geoKnownA_pHat_sub_p_le_rel P hX hY hA hattr hA_eq hAY_pos hlam
    (hpHatY_pos ω_m) (hpHatAY_pos ω_m)).trans <| mul_le_mul_of_nonneg_left
      (add_le_add (Finset.sum_le_sum fun y _ ↦ Finset.sum_le_sum fun a _ ↦ h3.1 a y)
        (Finset.sum_le_sum fun y _ ↦ h3.2 y)) hR
  dsimp only [pHatY, pHatAY] at hemp_eq hae_int ht2 ht3
  dsimp only; rw [hemp_eq, hpop_eq, add_sub_add_right_eq_sub]
  dsimp only [F₁, pHatY, pHatAY] at ht1; rw [hae_int] at ht1
  refine (abs_sub_le _ (∫ ω, dualSurrogate (∑ ay : 𝒜 × Fin 2, lam ay *
      geoEmpiricalFeatureKnownA (truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m)
        (fun a y ↦ truncEmpiricalProbAY A Y η ω_m a y /
          truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m y)
        (A ω) (rHat ω_m (X ω)) ay) (rHat ω_m (X ω)) ∂P) _).trans ?_
  refine (add_le_add ht1 (abs_sub_le _ (∫ ω, dualSurrogate (∑ ay : 𝒜 × Fin 2, lam ay *
      geoEmpiricalFeatureKnownA (truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m)
        (fun a y ↦ truncEmpiricalProbAY A Y η ω_m a y /
          truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m y)
        (A ω) (origScore P X Y (X ω)) ay) (origScore P X Y (X ω)) ∂P) _)).trans ?_
  dsimp only [B₁]; linarith

end UniformConvergenceFiniteSample

/-! ### Theorem 6 (`thm:dualConsistency`): Ball, Unified, and Unconstrained Forms -/
section Theorem6_DualConsistency

/-- **Theorem 6 (`thm:dualConsistency`, MSP on $\Lambda_0$)**: with probability at least
$1 - \delta_1 - \delta_2 - \delta_3$, every minimizer $\hat{\lambda}$ of the empirical MSP dual
objective over $\Lambda_0 = \{\lambda : \|\lambda\|_1 \le \log 2 / \varepsilon\}$ achieves the
exact finite-sample optimality gap bound of `20-1143.tex` Section 5.1. -/
theorem thm_dualConsistency_msp_ball
    {Ω 𝒳 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [Fintype 𝒜] [Nonempty 𝒜] [DecidableEq 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → 𝒳} (hX : Measurable X)
    {A : Ω → 𝒜} (hA : Measurable A) {attr : 𝒳 → 𝒜} (hattr : Measurable attr)
    (hA_eq : (fun ω ↦ attr (X ω)) =ᵐ[P] A)
    {r : 𝒳 → ℝ} (hr_meas : Measurable r) (hr_mem : ∀ x, r x ∈ Icc 0 1)
    {m n : ℕ} (hn : 0 < n) {rHat : (Fin m → Ω) → 𝒳 → ℝ}
    (hrHat_meas : Measurable (Function.uncurry rHat))
    (hrHat_mem : ∀ ω_m x, rHat ω_m x ∈ Icc 0 1)
    {ε η δ₁ δ₂ δ₃ E_TV : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hA_ge : ∀ a, η ≤ P.real {ω | A ω = a})
    (hδ₁ : 0 < δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₃ : 0 < δ₃) (hδ₃1 : δ₃ ≤ 1)
    (hm : (2 / η) * Real.log (2 * (Fintype.card 𝒜 : ℝ) / δ₃) < (m : ℝ))
    (hTV : 1 - δ₂ ≤ (Measure.pi fun _ : Fin m ↦ P).real
      {ω_m | condTVScoreDist P X A (rHat ω_m) r ≤ E_TV})
    {lamStar : 𝒜 → ℝ} (hStar_min : IsMinOn (mspDualObj P X A r ε) Set.univ lamStar)
    {lamHat : (Fin m → Ω) → (Fin n → Ω) → 𝒜 → ℝ}
    (hHat_mem : ∀ ω_m x_n, lamHat ω_m x_n ∈ l1ClosedBall (Real.log 2 / ε))
    (hHat_min : ∀ ω_m x_n, IsMinOn
      (empiricalDualObj (fun i : Fin n ↦ rHat ω_m (X (x_n i)))
        (fun i a ↦ mspEmpiricalFeatureKnownA (truncEmpiricalProbA A η ω_m) (A (x_n i)) a) ε)
      (l1ClosedBall (Real.log 2 / ε)) (lamHat ω_m x_n)) :
    1 - δ₁ - δ₂ - δ₃ ≤
      ((Measure.pi fun _ : Fin m ↦ P).prod (Measure.pi fun _ : Fin n ↦ P)).real
        {p : (Fin m → Ω) × (Fin n → Ω) |
          |mspDualObj P X A r ε (lamHat p.1 p.2) - mspDualObj P X A r ε lamStar| ≤
            2 * ((Real.log 2 + (Real.log 2 / ε) * (1 / η - 1)) *
                (4 * √(2 * Real.log (2 * (Fintype.card 𝒜 : ℝ)) / (n : ℝ)) +
                  √(2 * Real.log (2 / δ₁) / (n : ℝ)) + E_TV) +
              (Real.log 2 / ε) * ∑ a : 𝒜,
                √(2 * Real.log (2 * (Fintype.card 𝒜 : ℝ) / δ₃)) /
                  (√((m : ℝ) * P.real {ω | A ω = a}) -
                    √(2 * Real.log (2 * (Fintype.card 𝒜 : ℝ) / δ₃))))} := by
  have hR : 0 ≤ Real.log 2 / ε := div_nonneg (Real.log_pos one_lt_two).le hε.le
  have hA_pos : ∀ a, 0 < P.real {ω | A ω = a} := fun a ↦ hη.trans_le (hA_ge a)
  have hStar_mem : lamStar ∈ l1ClosedBall (Real.log 2 / ε) :=
    isMinOn_mspDualObj_mem_l1ClosedBall P hX hA hA_pos hr_meas hr_mem hε hStar_min
  refine (measureReal_sSup_mspEmpiricalDualObj_sub_mspDualObj_le_ge (ε := ε) P hX hA hattr hA_eq
    hr_meas hr_mem hn hrHat_meas hrHat_mem hR hη hA_ge hδ₁ hδ₁1 hδ₃ hδ₃1 hm hTV).trans
    (measureReal_mono fun p hp ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hp ⊢
  have hbdd : BddAbove ((fun lam ↦
      |empiricalDualObj (fun i : Fin n ↦ rHat p.1 (X (p.2 i)))
          (fun i a ↦ mspEmpiricalFeatureKnownA (truncEmpiricalProbA A η p.1) (A (p.2 i)) a) ε lam -
        mspDualObj P X A r ε lam|) '' l1ClosedBall (Real.log 2 / ε)) :=
    ((l1ClosedBall_isCompact (Real.log 2 / ε)).image
      (((continuous_empiricalDualObj (fun i : Fin n ↦ rHat p.1 (X (p.2 i)))
          (fun i ↦ hrHat_mem p.1 (X (p.2 i))) _ ε).sub
        (continuous_mspDualObj P hX A hA_pos hr_meas hr_mem ε)).abs)).bddAbove
  have hgap := abs_val_isMinOn_sub_le_two_mul_sSup hbdd hStar_mem
    (fun lam _ ↦ hStar_min trivial) (hHat_mem p.1 p.2) (hHat_min p.1 p.2)
  linarith

/-- **Theorem 6 (`thm:dualConsistency`, GEO on $\Lambda_0$)**: with probability at least
$1 - \delta_1 - \delta_2 - \delta_3$, every minimizer $\hat{\lambda}$ of the empirical GEO dual
objective over $\Lambda_0 = \{\lambda : \|\lambda\|_1 \le \log 2 / \varepsilon\}$ achieves the
exact finite-sample optimality gap bound of `20-1143.tex` Section 5.1. -/
theorem thm_dualConsistency_geo_ball
    {Ω 𝒳 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [Fintype 𝒜] [Nonempty 𝒜] [DecidableEq 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → 𝒳} (hX : Measurable X)
    {Y : Ω → Fin 2} (hY : Measurable Y) {A : Ω → 𝒜} (hA : Measurable A)
    {attr : 𝒳 → 𝒜} (hattr : Measurable attr) (hA_eq : (fun ω ↦ attr (X ω)) =ᵐ[P] A)
    {m n : ℕ} (hn : 0 < n) {rHat : (Fin m → Ω) → 𝒳 → ℝ}
    (hrHat_meas : Measurable (Function.uncurry rHat))
    (hrHat_mem : ∀ ω_m x, rHat ω_m x ∈ Icc 0 1)
    {ε η δ₁ δ₂ δ₃ E_TV : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hAY_ge : ∀ a y, η ≤ P.real {ω | A ω = a ∧ Y ω = y})
    (hδ₁ : 0 < δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₃ : 0 < δ₃) (hδ₃1 : δ₃ ≤ 1)
    (hm : (2 / η) * Real.log (2 * ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) / δ₃) < (m : ℝ))
    (hTV : 1 - δ₂ ≤ (Measure.pi fun _ : Fin m ↦ P).real
      {ω_m | condTVScoreDist P X A (rHat ω_m) (origScore P X Y) ≤ E_TV})
    {lamStar : 𝒜 × Fin 2 → ℝ}
    (hStar_min : IsMinOn (geoDualObj P X Y A (origScore P X Y) ε) Set.univ lamStar)
    {lamHat : (Fin m → Ω) → (Fin n → Ω) → 𝒜 × Fin 2 → ℝ}
    (hHat_mem : ∀ ω_m x_n, lamHat ω_m x_n ∈ l1ClosedBall (Real.log 2 / ε))
    (hHat_min : ∀ ω_m x_n, IsMinOn
      (empiricalDualObj (fun i : Fin n ↦ rHat ω_m (X (x_n i)))
        (fun i ay ↦ geoEmpiricalFeatureKnownA (truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m)
          (fun a y ↦ truncEmpiricalProbAY A Y η ω_m a y /
            truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m y)
          (A (x_n i)) (rHat ω_m (X (x_n i))) ay) ε)
      (l1ClosedBall (Real.log 2 / ε)) (lamHat ω_m x_n)) :
    1 - δ₁ - δ₂ - δ₃ ≤
      ((Measure.pi fun _ : Fin m ↦ P).prod (Measure.pi fun _ : Fin n ↦ P)).real
        {p : (Fin m → Ω) × (Fin n → Ω) |
          |geoDualObj P X Y A (origScore P X Y) ε (lamHat p.1 p.2) -
            geoDualObj P X Y A (origScore P X Y) ε lamStar| ≤
            2 * ((Real.log 2 + (Real.log 2 / ε) * (1 / η - 1)) *
                (4 * √(2 * Real.log (2 * (Fintype.card (𝒜 × Fin 2) : ℝ)) / (n : ℝ)) +
                  √(2 * Real.log (2 / δ₁) / (n : ℝ)) + E_TV) +
              (Real.log 2 / ε) * ((∑ y : Fin 2, ∑ a : 𝒜,
                  √(2 * Real.log (2 * ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) / δ₃)) /
                    (√((m : ℝ) * P.real {ω | A ω = a ∧ Y ω = y}) -
                      √(2 * Real.log (2 * ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) / δ₃)))) +
                ∑ y : Fin 2,
                  √(2 * Real.log (2 * ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) / δ₃)) /
                    (√((m : ℝ) * P.real {ω | Y ω = y}) -
                      √(2 * Real.log (2 * ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) / δ₃)))))} := by
  have hR : 0 ≤ Real.log 2 / ε := div_nonneg (Real.log_pos one_lt_two).le hε.le
  have hAY_pos : ∀ a y, 0 < P.real {ω | A ω = a ∧ Y ω = y} := fun a y ↦ hη.trans_le (hAY_ge a y)
  have hStar_mem : lamStar ∈ l1ClosedBall (Real.log 2 / ε) :=
    isMinOn_geoDualObj_mem_l1ClosedBall P hX hY hA hAY_pos
      (origScore_measurable P X Y) (origScore_mem_Icc P X Y) hε hStar_min
  refine (measureReal_sSup_geoEmpiricalDualObj_sub_geoDualObj_le_ge (ε := ε) P hX hY hA hattr hA_eq
    hn hrHat_meas hrHat_mem hR hη hAY_ge hδ₁ hδ₁1 hδ₃ hδ₃1 hm hTV).trans
    (measureReal_mono fun p hp ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hp ⊢
  have hbdd : BddAbove ((fun lam ↦
      |empiricalDualObj (fun i : Fin n ↦ rHat p.1 (X (p.2 i)))
          (fun i ay ↦ geoEmpiricalFeatureKnownA (truncEmpiricalProbY (𝒜 := 𝒜) Y η p.1)
            (fun a y ↦ truncEmpiricalProbAY A Y η p.1 a y /
              truncEmpiricalProbY (𝒜 := 𝒜) Y η p.1 y)
            (A (p.2 i)) (rHat p.1 (X (p.2 i))) ay) ε lam -
        geoDualObj P X Y A (origScore P X Y) ε lam|) '' l1ClosedBall (Real.log 2 / ε)) :=
    ((l1ClosedBall_isCompact (Real.log 2 / ε)).image
      (((continuous_empiricalDualObj (fun i : Fin n ↦ rHat p.1 (X (p.2 i)))
          (fun i ↦ hrHat_mem p.1 (X (p.2 i))) _ ε).sub
        (continuous_geoDualObj P hX Y A hAY_pos
          (origScore_measurable P X Y) (origScore_mem_Icc P X Y) ε)).abs)).bddAbove
  have hgap := abs_val_isMinOn_sub_le_two_mul_sSup hbdd hStar_mem
    (fun lam _ ↦ hStar_min trivial) (hHat_mem p.1 p.2) (hHat_min p.1 p.2)
  linarith

/-- **Theorem 6 (`thm:dualConsistency`, unified $\Delta$ form for MSP)**: simplifies the
probability-estimation term to the common upper bound $\Delta$ of `20-1143.tex:656-662`. -/
theorem thm_dualConsistency_msp_unified
    {Ω 𝒳 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [Fintype 𝒜] [Nonempty 𝒜] [DecidableEq 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → 𝒳} (hX : Measurable X)
    {A : Ω → 𝒜} (hA : Measurable A) {attr : 𝒳 → 𝒜} (hattr : Measurable attr)
    (hA_eq : (fun ω ↦ attr (X ω)) =ᵐ[P] A)
    {r : 𝒳 → ℝ} (hr_meas : Measurable r) (hr_mem : ∀ x, r x ∈ Icc 0 1)
    {m n : ℕ} (hn : 0 < n) {rHat : (Fin m → Ω) → 𝒳 → ℝ}
    (hrHat_meas : Measurable (Function.uncurry rHat))
    (hrHat_mem : ∀ ω_m x, rHat ω_m x ∈ Icc 0 1)
    {ε η δ₁ δ₂ δ₃ E_TV : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hA_ge : ∀ a, η ≤ P.real {ω | A ω = a})
    (hδ₁ : 0 < δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₃ : 0 < δ₃) (hδ₃1 : δ₃ ≤ 1)
    (hm : (2 / η) * Real.log (2 * ((Fintype.card 𝒜 : ℝ) + 2) / δ₃) < (m : ℝ))
    (hTV : 1 - δ₂ ≤ (Measure.pi fun _ : Fin m ↦ P).real
      {ω_m | condTVScoreDist P X A (rHat ω_m) r ≤ E_TV})
    {lamStar : 𝒜 → ℝ} (hStar_min : IsMinOn (mspDualObj P X A r ε) Set.univ lamStar)
    {lamHat : (Fin m → Ω) → (Fin n → Ω) → 𝒜 → ℝ}
    (hHat_mem : ∀ ω_m x_n, lamHat ω_m x_n ∈ l1ClosedBall (Real.log 2 / ε))
    (hHat_min : ∀ ω_m x_n, IsMinOn
      (empiricalDualObj (fun i : Fin n ↦ rHat ω_m (X (x_n i)))
        (fun i a ↦ mspEmpiricalFeatureKnownA (truncEmpiricalProbA A η ω_m) (A (x_n i)) a) ε)
      (l1ClosedBall (Real.log 2 / ε)) (lamHat ω_m x_n)) :
    1 - δ₁ - δ₂ - δ₃ ≤
      ((Measure.pi fun _ : Fin m ↦ P).prod (Measure.pi fun _ : Fin n ↦ P)).real
        {p : (Fin m → Ω) × (Fin n → Ω) |
          |mspDualObj P X A r ε (lamHat p.1 p.2) - mspDualObj P X A r ε lamStar| ≤
            2 * (Real.log 2 + (Real.log 2 / ε) * (1 / η - 1)) *
              (4 * √(2 * Real.log (2 * (Fintype.card 𝒜 : ℝ)) / (n : ℝ)) +
                √(2 * Real.log (2 / δ₁) / (n : ℝ)) + E_TV) +
            (2 * ((Fintype.card 𝒜 : ℝ) + 2) * Real.log 2 / ε) *
              √(2 * Real.log (2 * ((Fintype.card 𝒜 : ℝ) + 2) / δ₃)) /
                (√(η * (m : ℝ)) -
                  √(2 * Real.log (2 * ((Fintype.card 𝒜 : ℝ) + 2) / δ₃)))} := by
  have hL_pos : (0 : ℝ) < (Fintype.card 𝒜 : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hlog_le : Real.log (2 * (Fintype.card 𝒜 : ℝ) / δ₃) ≤
      Real.log (2 * ((Fintype.card 𝒜 : ℝ) + 2) / δ₃) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) hδ₃.le)
  have hm1 : (2 / η) * Real.log (2 * (Fintype.card 𝒜 : ℝ) / δ₃) < (m : ℝ) :=
    (mul_le_mul_of_nonneg_left hlog_le (by positivity)).trans_lt hm
  have hR_nn : 0 ≤ Real.log 2 / ε := div_nonneg (Real.log_pos one_lt_two).le hε.le
  set u₁ : ℝ := √(2 * Real.log (2 * (Fintype.card 𝒜 : ℝ) / δ₃))
  set u₂ : ℝ := √(2 * Real.log (2 * ((Fintype.card 𝒜 : ℝ) + 2) / δ₃))
  have hu₁_le : u₁ ≤ u₂ := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlog_le zero_le_two)
  have hlog2_pos : 0 < Real.log (2 * ((Fintype.card 𝒜 : ℝ) + 2) / δ₃) := by
    apply Real.log_pos
    have h1 : (1 : ℝ) ≤ (Fintype.card 𝒜 : ℝ) := by exact_mod_cast Fintype.card_pos (α := 𝒜)
    rw [lt_div_iff₀ hδ₃]; linarith
  have hu₂_lt : u₂ < √(η * (m : ℝ)) := by
    have hsq : 2 * Real.log (2 * ((Fintype.card 𝒜 : ℝ) + 2) / δ₃) < η * (m : ℝ) := by
      have hmul := mul_lt_mul_of_pos_left hm hη
      have : η * ((2 / η) * Real.log (2 * ((Fintype.card 𝒜 : ℝ) + 2) / δ₃)) =
          2 * Real.log (2 * ((Fintype.card 𝒜 : ℝ) + 2) / δ₃) := by field_simp [hη.ne']
      linarith
    exact Real.sqrt_lt_sqrt (by positivity) hsq
  have hsum_le : ∑ a : 𝒜, u₁ / (√((m : ℝ) * P.real {ω | A ω = a}) - u₁) ≤
      ((Fintype.card 𝒜 : ℝ) + 2) * (u₂ / (√(η * (m : ℝ)) - u₂)) := by
    have hterm : ∀ a : 𝒜,
        u₁ / (√((m : ℝ) * P.real {ω | A ω = a}) - u₁) ≤ u₂ / (√(η * (m : ℝ)) - u₂) := fun a ↦
      chernoff_frac_mono (Real.sqrt_nonneg _) hu₁_le
        (Real.sqrt_le_sqrt (by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hA_ge a) (Nat.cast_nonneg m))) hu₂_lt
    have hfrac_nn : 0 ≤ u₂ / (√(η * (m : ℝ)) - u₂) :=
      div_nonneg (Real.sqrt_nonneg _) (sub_pos.mpr hu₂_lt).le
    calc ∑ a : 𝒜, u₁ / (√((m : ℝ) * P.real {ω | A ω = a}) - u₁)
        ≤ ∑ _a : 𝒜, u₂ / (√(η * (m : ℝ)) - u₂) := Finset.sum_le_sum fun a _ ↦ hterm a
      _ = (Fintype.card 𝒜 : ℝ) * (u₂ / (√(η * (m : ℝ)) - u₂)) := by simp
      _ ≤ ((Fintype.card 𝒜 : ℝ) + 2) * (u₂ / (√(η * (m : ℝ)) - u₂)) :=
          mul_le_mul_of_nonneg_right (by linarith) hfrac_nn
  refine (thm_dualConsistency_msp_ball P hX hA hattr hA_eq hr_meas hr_mem hn hrHat_meas hrHat_mem
    hε hη hA_ge hδ₁ hδ₁1 hδ₃ hδ₃1 hm1 hTV hStar_min hHat_mem hHat_min).trans
    (measureReal_mono fun p hp ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hp ⊢
  have hmul := mul_le_mul_of_nonneg_left hsum_le (mul_nonneg zero_le_two hR_nn)
  have halg : 2 * (Real.log 2 / ε) *
      (((Fintype.card 𝒜 : ℝ) + 2) * (u₂ / (√(η * (m : ℝ)) - u₂))) =
      (2 * ((Fintype.card 𝒜 : ℝ) + 2) * Real.log 2 / ε) * u₂ / (√(η * (m : ℝ)) - u₂) := by
    ring
  linarith

/-- **Theorem 6 (`thm:dualConsistency`, unified $\Delta$ form for GEO)**: simplifies the
$L + 2$ probability-estimation terms to the common upper bound $\Delta$ of `20-1143.tex:656-662`. -/
theorem thm_dualConsistency_geo_unified
    {Ω 𝒳 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [Fintype 𝒜] [Nonempty 𝒜] [DecidableEq 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → 𝒳} (hX : Measurable X)
    {Y : Ω → Fin 2} (hY : Measurable Y) {A : Ω → 𝒜} (hA : Measurable A)
    {attr : 𝒳 → 𝒜} (hattr : Measurable attr) (hA_eq : (fun ω ↦ attr (X ω)) =ᵐ[P] A)
    {m n : ℕ} (hn : 0 < n) {rHat : (Fin m → Ω) → 𝒳 → ℝ}
    (hrHat_meas : Measurable (Function.uncurry rHat))
    (hrHat_mem : ∀ ω_m x, rHat ω_m x ∈ Icc 0 1)
    {ε η δ₁ δ₂ δ₃ E_TV : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hAY_ge : ∀ a y, η ≤ P.real {ω | A ω = a ∧ Y ω = y})
    (hδ₁ : 0 < δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₃ : 0 < δ₃) (hδ₃1 : δ₃ ≤ 1)
    (hm : (2 / η) * Real.log (2 * ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) / δ₃) < (m : ℝ))
    (hTV : 1 - δ₂ ≤ (Measure.pi fun _ : Fin m ↦ P).real
      {ω_m | condTVScoreDist P X A (rHat ω_m) (origScore P X Y) ≤ E_TV})
    {lamStar : 𝒜 × Fin 2 → ℝ}
    (hStar_min : IsMinOn (geoDualObj P X Y A (origScore P X Y) ε) Set.univ lamStar)
    {lamHat : (Fin m → Ω) → (Fin n → Ω) → 𝒜 × Fin 2 → ℝ}
    (hHat_mem : ∀ ω_m x_n, lamHat ω_m x_n ∈ l1ClosedBall (Real.log 2 / ε))
    (hHat_min : ∀ ω_m x_n, IsMinOn
      (empiricalDualObj (fun i : Fin n ↦ rHat ω_m (X (x_n i)))
        (fun i ay ↦ geoEmpiricalFeatureKnownA (truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m)
          (fun a y ↦ truncEmpiricalProbAY A Y η ω_m a y /
            truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m y)
          (A (x_n i)) (rHat ω_m (X (x_n i))) ay) ε)
      (l1ClosedBall (Real.log 2 / ε)) (lamHat ω_m x_n)) :
    1 - δ₁ - δ₂ - δ₃ ≤
      ((Measure.pi fun _ : Fin m ↦ P).prod (Measure.pi fun _ : Fin n ↦ P)).real
        {p : (Fin m → Ω) × (Fin n → Ω) |
          |geoDualObj P X Y A (origScore P X Y) ε (lamHat p.1 p.2) -
            geoDualObj P X Y A (origScore P X Y) ε lamStar| ≤
            2 * (Real.log 2 + (Real.log 2 / ε) * (1 / η - 1)) *
              (4 * √(2 * Real.log (2 * (Fintype.card (𝒜 × Fin 2) : ℝ)) / (n : ℝ)) +
                √(2 * Real.log (2 / δ₁) / (n : ℝ)) + E_TV) +
            (2 * ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) * Real.log 2 / ε) *
              √(2 * Real.log (2 * ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) / δ₃)) /
                (√(η * (m : ℝ)) -
                  √(2 * Real.log (2 * ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) / δ₃)))} := by
  have hR_nn : 0 ≤ Real.log 2 / ε := div_nonneg (Real.log_pos one_lt_two).le hε.le
  set u₂ : ℝ := √(2 * Real.log (2 * ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) / δ₃))
  have hlog2_pos : 0 < Real.log (2 * ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) / δ₃) := by
    apply Real.log_pos
    have h1 : (1 : ℝ) ≤ (Fintype.card (𝒜 × Fin 2) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := 𝒜 × Fin 2)
    rw [lt_div_iff₀ hδ₃]; linarith
  have hu₂_lt : u₂ < √(η * (m : ℝ)) := by
    have hsq : 2 * Real.log (2 * ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) / δ₃) < η * (m : ℝ) := by
      have hmul := mul_lt_mul_of_pos_left hm hη
      have : η * ((2 / η) * Real.log (2 * ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) / δ₃)) =
          2 * Real.log (2 * ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) / δ₃) := by field_simp [hη.ne']
      linarith
    exact Real.sqrt_lt_sqrt (by positivity) hsq
  have hY_ge : ∀ y : Fin 2, η ≤ P.real {ω | Y ω = y} := fun y ↦ by
    obtain ⟨a₀⟩ := ‹Nonempty 𝒜›
    exact (hAY_ge a₀ y).trans (measureReal_mono fun _ h ↦ h.2)
  have hsum1 : ∑ y : Fin 2, ∑ a : 𝒜, u₂ / (√((m : ℝ) * P.real {ω | A ω = a ∧ Y ω = y}) - u₂) ≤
      (Fintype.card (𝒜 × Fin 2) : ℝ) * (u₂ / (√(η * (m : ℝ)) - u₂)) := by
    have hterm : ∀ y : Fin 2, ∀ a : 𝒜,
        u₂ / (√((m : ℝ) * P.real {ω | A ω = a ∧ Y ω = y}) - u₂) ≤
          u₂ / (√(η * (m : ℝ)) - u₂) := fun y a ↦
      chernoff_frac_mono (Real.sqrt_nonneg _) le_rfl
        (Real.sqrt_le_sqrt (by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hAY_ge a y) (Nat.cast_nonneg m))) hu₂_lt
    calc ∑ y : Fin 2, ∑ a : 𝒜, u₂ / (√((m : ℝ) * P.real {ω | A ω = a ∧ Y ω = y}) - u₂)
        ≤ ∑ _y : Fin 2, ∑ _a : 𝒜, u₂ / (√(η * (m : ℝ)) - u₂) :=
          Finset.sum_le_sum fun y _ ↦ Finset.sum_le_sum fun a _ ↦ hterm y a
      _ = (Fintype.card (𝒜 × Fin 2) : ℝ) * (u₂ / (√(η * (m : ℝ)) - u₂)) := by
          simp [Fintype.card_prod]; ring
  have hsum2 : ∑ y : Fin 2, u₂ / (√((m : ℝ) * P.real {ω | Y ω = y}) - u₂) ≤
      2 * (u₂ / (√(η * (m : ℝ)) - u₂)) := by
    have hterm : ∀ y : Fin 2,
        u₂ / (√((m : ℝ) * P.real {ω | Y ω = y}) - u₂) ≤ u₂ / (√(η * (m : ℝ)) - u₂) := fun y ↦
      chernoff_frac_mono (Real.sqrt_nonneg _) le_rfl
        (Real.sqrt_le_sqrt (by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hY_ge y) (Nat.cast_nonneg m))) hu₂_lt
    calc ∑ y : Fin 2, u₂ / (√((m : ℝ) * P.real {ω | Y ω = y}) - u₂)
        ≤ ∑ _y : Fin 2, u₂ / (√(η * (m : ℝ)) - u₂) := Finset.sum_le_sum fun y _ ↦ hterm y
      _ = 2 * (u₂ / (√(η * (m : ℝ)) - u₂)) := by simp
  refine (thm_dualConsistency_geo_ball P hX hY hA hattr hA_eq hn hrHat_meas hrHat_mem hε hη
    hAY_ge hδ₁ hδ₁1 hδ₃ hδ₃1 hm hTV hStar_min hHat_mem hHat_min).trans
    (measureReal_mono fun p hp ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hp ⊢
  have hsum_tot : (∑ y : Fin 2, ∑ a : 𝒜,
        u₂ / (√((m : ℝ) * P.real {ω | A ω = a ∧ Y ω = y}) - u₂)) +
      (∑ y : Fin 2, u₂ / (√((m : ℝ) * P.real {ω | Y ω = y}) - u₂)) ≤
      ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) * (u₂ / (√(η * (m : ℝ)) - u₂)) := by linarith
  have hmul := mul_le_mul_of_nonneg_left hsum_tot (mul_nonneg zero_le_two hR_nn)
  have halg : 2 * (Real.log 2 / ε) *
      (((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) * (u₂ / (√(η * (m : ℝ)) - u₂))) =
      (2 * ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) * Real.log 2 / ε) * u₂ /
        (√(η * (m : ℝ)) - u₂) := by ring
  linarith

/-- **Unconstrained Finite-Sample Theorem 6 (MSP, convex boundary localization repair)**:
for any radial margin $\rho > 0$ and radius $R_1 = \log 2 / \varepsilon + \rho$, whenever the
uniform convergence bound $U(R_1)$ is strictly below $\varepsilon \rho / 2$, every unconstrained
global minimizer $\hat{\lambda}$ of the empirical MSP dual objective lies in `l1ClosedBall R₁` and
satisfies $|J(\hat{\lambda}) - J(\lambda^*)| \le 2 U(R_1)$ with probability at least
$1 - \delta_1 - \delta_2 - \delta_3$, without assuming the false empirical Lemma 9 inclusion. -/
theorem thm_dualConsistency_msp_unconstrained
    {Ω 𝒳 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [Fintype 𝒜] [Nonempty 𝒜] [DecidableEq 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → 𝒳} (hX : Measurable X)
    {A : Ω → 𝒜} (hA : Measurable A) {attr : 𝒳 → 𝒜} (hattr : Measurable attr)
    (hA_eq : (fun ω ↦ attr (X ω)) =ᵐ[P] A)
    {r : 𝒳 → ℝ} (hr_meas : Measurable r) (hr_mem : ∀ x, r x ∈ Icc 0 1)
    {m n : ℕ} (hn : 0 < n) {rHat : (Fin m → Ω) → 𝒳 → ℝ}
    (hrHat_meas : Measurable (Function.uncurry rHat))
    (hrHat_mem : ∀ ω_m x, rHat ω_m x ∈ Icc 0 1)
    {ε ρ η δ₁ δ₂ δ₃ E_TV : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) (hη : 0 < η)
    (hA_ge : ∀ a, η ≤ P.real {ω | A ω = a})
    (hδ₁ : 0 < δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₃ : 0 < δ₃) (hδ₃1 : δ₃ ≤ 1)
    (hm : (2 / η) * Real.log (2 * (Fintype.card 𝒜 : ℝ) / δ₃) < (m : ℝ))
    (hTV : 1 - δ₂ ≤ (Measure.pi fun _ : Fin m ↦ P).real
      {ω_m | condTVScoreDist P X A (rHat ω_m) r ≤ E_TV})
    (hU_lt : (Real.log 2 + (Real.log 2 / ε + ρ) * (1 / η - 1)) *
        (4 * √(2 * Real.log (2 * (Fintype.card 𝒜 : ℝ)) / (n : ℝ)) +
          √(2 * Real.log (2 / δ₁) / (n : ℝ)) + E_TV) +
      (Real.log 2 / ε + ρ) * ∑ a : 𝒜,
        √(2 * Real.log (2 * (Fintype.card 𝒜 : ℝ) / δ₃)) /
          (√((m : ℝ) * P.real {ω | A ω = a}) -
            √(2 * Real.log (2 * (Fintype.card 𝒜 : ℝ) / δ₃))) < ε * ρ / 2)
    {lamStar : 𝒜 → ℝ} (hStar_min : IsMinOn (mspDualObj P X A r ε) Set.univ lamStar)
    {lamHat : (Fin m → Ω) → (Fin n → Ω) → 𝒜 → ℝ}
    (hHat_min : ∀ ω_m x_n, IsMinOn
      (empiricalDualObj (fun i : Fin n ↦ rHat ω_m (X (x_n i)))
        (fun i a ↦ mspEmpiricalFeatureKnownA (truncEmpiricalProbA A η ω_m) (A (x_n i)) a) ε)
      Set.univ (lamHat ω_m x_n)) :
    1 - δ₁ - δ₂ - δ₃ ≤
      ((Measure.pi fun _ : Fin m ↦ P).prod (Measure.pi fun _ : Fin n ↦ P)).real
        {p : (Fin m → Ω) × (Fin n → Ω) |
          lamHat p.1 p.2 ∈ l1ClosedBall (Real.log 2 / ε + ρ) ∧
          |mspDualObj P X A r ε (lamHat p.1 p.2) - mspDualObj P X A r ε lamStar| ≤
            2 * ((Real.log 2 + (Real.log 2 / ε + ρ) * (1 / η - 1)) *
                (4 * √(2 * Real.log (2 * (Fintype.card 𝒜 : ℝ)) / (n : ℝ)) +
                  √(2 * Real.log (2 / δ₁) / (n : ℝ)) + E_TV) +
              (Real.log 2 / ε + ρ) * ∑ a : 𝒜,
                √(2 * Real.log (2 * (Fintype.card 𝒜 : ℝ) / δ₃)) /
                  (√((m : ℝ) * P.real {ω | A ω = a}) -
                    √(2 * Real.log (2 * (Fintype.card 𝒜 : ℝ) / δ₃))))} := by
  set R₀ : ℝ := Real.log 2 / ε
  set R₁ : ℝ := Real.log 2 / ε + ρ
  have hR₁ : 0 ≤ R₁ := add_nonneg (div_nonneg (Real.log_pos one_lt_two).le hε.le) hρ.le
  have hA_pos : ∀ a, 0 < P.real {ω | A ω = a} := fun a ↦ hη.trans_le (hA_ge a)
  have hStar_mem0 : lamStar ∈ l1ClosedBall R₀ :=
    isMinOn_mspDualObj_mem_l1ClosedBall P hX hA hA_pos hr_meas hr_mem hε hStar_min
  have hStar_mem1 : lamStar ∈ l1ClosedBall R₁ :=
    (mem_l1ClosedBall_iff R₁ lamStar).mpr
      (((mem_l1ClosedBall_iff R₀ lamStar).mp hStar_mem0).trans (by linarith))
  refine (measureReal_sSup_mspEmpiricalDualObj_sub_mspDualObj_le_ge (ε := ε) P hX hA hattr hA_eq
    hr_meas hr_mem hn hrHat_meas hrHat_mem hR₁ hη hA_ge hδ₁ hδ₁1 hδ₃ hδ₃1 hm hTV).trans
    (measureReal_mono fun p hp ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hp ⊢
  have hbdd : BddAbove ((fun lam ↦
      |empiricalDualObj (fun i : Fin n ↦ rHat p.1 (X (p.2 i)))
          (fun i a ↦ mspEmpiricalFeatureKnownA (truncEmpiricalProbA A η p.1) (A (p.2 i)) a) ε lam -
        mspDualObj P X A r ε lam|) '' l1ClosedBall R₁) :=
    ((l1ClosedBall_isCompact R₁).image
      (((continuous_empiricalDualObj (fun i : Fin n ↦ rHat p.1 (X (p.2 i)))
          (fun i ↦ hrHat_mem p.1 (X (p.2 i))) _ ε).sub
        (continuous_mspDualObj P hX A hA_pos hr_meas hr_mem ε)).abs)).bddAbove
  have hHat_mem1 : lamHat p.1 p.2 ∈ l1ClosedBall R₁ :=
    isMinOn_unconstrained_mem_l1ClosedBall
      (convexOn_empiricalDualObj _ (fun i ↦ hrHat_mem p.1 (X (p.2 i))) _ hε.le) hbdd hStar_mem0
      (show R₀ < R₁ by linarith)
      (fun lam hsphere ↦ mspDualObj_sphere_ge_radius P hX hA hA_pos hr_meas hr_mem hε hStar_min
        hsphere)
      (hp.trans_lt hU_lt) (hHat_min p.1 p.2)
  have hgap := abs_val_isMinOn_sub_le_two_mul_sSup hbdd hStar_mem1
    (fun lam _ ↦ hStar_min trivial) hHat_mem1 (fun lam _ ↦ hHat_min p.1 p.2 trivial)
  exact ⟨hHat_mem1, by linarith⟩

/-- **Unconstrained Finite-Sample Theorem 6 (GEO, convex boundary localization repair)**:
for any radial margin $\rho > 0$ and radius $R_1 = \log 2 / \varepsilon + \rho$, whenever the
uniform convergence bound $U(R_1)$ is strictly below $\varepsilon \rho / 2$, every unconstrained
global minimizer $\hat{\lambda}$ of the empirical GEO dual objective lies in `l1ClosedBall R₁` and
satisfies $|J(\hat{\lambda}) - J(\lambda^*)| \le 2 U(R_1)$ with probability at least
$1 - \delta_1 - \delta_2 - \delta_3$, without assuming the false empirical Lemma 9 inclusion. -/
theorem thm_dualConsistency_geo_unconstrained
    {Ω 𝒳 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [Fintype 𝒜] [Nonempty 𝒜] [DecidableEq 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → 𝒳} (hX : Measurable X)
    {Y : Ω → Fin 2} (hY : Measurable Y) {A : Ω → 𝒜} (hA : Measurable A)
    {attr : 𝒳 → 𝒜} (hattr : Measurable attr) (hA_eq : (fun ω ↦ attr (X ω)) =ᵐ[P] A)
    {m n : ℕ} (hn : 0 < n) {rHat : (Fin m → Ω) → 𝒳 → ℝ}
    (hrHat_meas : Measurable (Function.uncurry rHat))
    (hrHat_mem : ∀ ω_m x, rHat ω_m x ∈ Icc 0 1)
    {ε ρ η δ₁ δ₂ δ₃ E_TV : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) (hη : 0 < η)
    (hAY_ge : ∀ a y, η ≤ P.real {ω | A ω = a ∧ Y ω = y})
    (hδ₁ : 0 < δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₃ : 0 < δ₃) (hδ₃1 : δ₃ ≤ 1)
    (hm : (2 / η) * Real.log (2 * ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) / δ₃) < (m : ℝ))
    (hTV : 1 - δ₂ ≤ (Measure.pi fun _ : Fin m ↦ P).real
      {ω_m | condTVScoreDist P X A (rHat ω_m) (origScore P X Y) ≤ E_TV})
    (hU_lt : (Real.log 2 + (Real.log 2 / ε + ρ) * (1 / η - 1)) *
        (4 * √(2 * Real.log (2 * (Fintype.card (𝒜 × Fin 2) : ℝ)) / (n : ℝ)) +
          √(2 * Real.log (2 / δ₁) / (n : ℝ)) + E_TV) +
      (Real.log 2 / ε + ρ) * ((∑ y : Fin 2, ∑ a : 𝒜,
          √(2 * Real.log (2 * ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) / δ₃)) /
            (√((m : ℝ) * P.real {ω | A ω = a ∧ Y ω = y}) -
              √(2 * Real.log (2 * ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) / δ₃)))) +
        ∑ y : Fin 2,
          √(2 * Real.log (2 * ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) / δ₃)) /
            (√((m : ℝ) * P.real {ω | Y ω = y}) -
              √(2 * Real.log (2 * ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) / δ₃)))) < ε * ρ / 2)
    {lamStar : 𝒜 × Fin 2 → ℝ}
    (hStar_min : IsMinOn (geoDualObj P X Y A (origScore P X Y) ε) Set.univ lamStar)
    {lamHat : (Fin m → Ω) → (Fin n → Ω) → 𝒜 × Fin 2 → ℝ}
    (hHat_min : ∀ ω_m x_n, IsMinOn
      (empiricalDualObj (fun i : Fin n ↦ rHat ω_m (X (x_n i)))
        (fun i ay ↦ geoEmpiricalFeatureKnownA (truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m)
          (fun a y ↦ truncEmpiricalProbAY A Y η ω_m a y /
            truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m y)
          (A (x_n i)) (rHat ω_m (X (x_n i))) ay) ε)
      Set.univ (lamHat ω_m x_n)) :
    1 - δ₁ - δ₂ - δ₃ ≤
      ((Measure.pi fun _ : Fin m ↦ P).prod (Measure.pi fun _ : Fin n ↦ P)).real
        {p : (Fin m → Ω) × (Fin n → Ω) |
          lamHat p.1 p.2 ∈ l1ClosedBall (Real.log 2 / ε + ρ) ∧
          |geoDualObj P X Y A (origScore P X Y) ε (lamHat p.1 p.2) -
            geoDualObj P X Y A (origScore P X Y) ε lamStar| ≤
            2 * ((Real.log 2 + (Real.log 2 / ε + ρ) * (1 / η - 1)) *
                (4 * √(2 * Real.log (2 * (Fintype.card (𝒜 × Fin 2) : ℝ)) / (n : ℝ)) +
                  √(2 * Real.log (2 / δ₁) / (n : ℝ)) + E_TV) +
              (Real.log 2 / ε + ρ) * ((∑ y : Fin 2, ∑ a : 𝒜,
                  √(2 * Real.log (2 * ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) / δ₃)) /
                    (√((m : ℝ) * P.real {ω | A ω = a ∧ Y ω = y}) -
                      √(2 * Real.log (2 * ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) / δ₃)))) +
                ∑ y : Fin 2,
                  √(2 * Real.log (2 * ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) / δ₃)) /
                    (√((m : ℝ) * P.real {ω | Y ω = y}) -
                      √(2 * Real.log (2 * ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) / δ₃)))))} := by
  set R₀ : ℝ := Real.log 2 / ε
  set R₁ : ℝ := Real.log 2 / ε + ρ
  have hR₁ : 0 ≤ R₁ := add_nonneg (div_nonneg (Real.log_pos one_lt_two).le hε.le) hρ.le
  have hAY_pos : ∀ a y, 0 < P.real {ω | A ω = a ∧ Y ω = y} := fun a y ↦ hη.trans_le (hAY_ge a y)
  have hStar_mem0 : lamStar ∈ l1ClosedBall R₀ :=
    isMinOn_geoDualObj_mem_l1ClosedBall P hX hY hA hAY_pos
      (origScore_measurable P X Y) (origScore_mem_Icc P X Y) hε hStar_min
  have hStar_mem1 : lamStar ∈ l1ClosedBall R₁ :=
    (mem_l1ClosedBall_iff R₁ lamStar).mpr
      (((mem_l1ClosedBall_iff R₀ lamStar).mp hStar_mem0).trans (by linarith))
  refine (measureReal_sSup_geoEmpiricalDualObj_sub_geoDualObj_le_ge (ε := ε) P hX hY hA hattr hA_eq
    hn hrHat_meas hrHat_mem hR₁ hη hAY_ge hδ₁ hδ₁1 hδ₃ hδ₃1 hm hTV).trans
    (measureReal_mono fun p hp ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hp ⊢
  have hbdd : BddAbove ((fun lam ↦
      |empiricalDualObj (fun i : Fin n ↦ rHat p.1 (X (p.2 i)))
          (fun i ay ↦ geoEmpiricalFeatureKnownA (truncEmpiricalProbY (𝒜 := 𝒜) Y η p.1)
            (fun a y ↦ truncEmpiricalProbAY A Y η p.1 a y /
              truncEmpiricalProbY (𝒜 := 𝒜) Y η p.1 y)
            (A (p.2 i)) (rHat p.1 (X (p.2 i))) ay) ε lam -
        geoDualObj P X Y A (origScore P X Y) ε lam|) '' l1ClosedBall R₁) :=
    ((l1ClosedBall_isCompact R₁).image
      (((continuous_empiricalDualObj (fun i : Fin n ↦ rHat p.1 (X (p.2 i)))
          (fun i ↦ hrHat_mem p.1 (X (p.2 i))) _ ε).sub
        (continuous_geoDualObj P hX Y A hAY_pos
          (origScore_measurable P X Y) (origScore_mem_Icc P X Y) ε)).abs)).bddAbove
  have hHat_mem1 : lamHat p.1 p.2 ∈ l1ClosedBall R₁ :=
    isMinOn_unconstrained_mem_l1ClosedBall
      (convexOn_empiricalDualObj _ (fun i ↦ hrHat_mem p.1 (X (p.2 i))) _ hε.le) hbdd hStar_mem0
      (show R₀ < R₁ by linarith)
      (fun lam hsphere ↦ geoDualObj_sphere_ge_radius P hX hY hA hAY_pos
        (origScore_measurable P X Y) (origScore_mem_Icc P X Y) hε hStar_min hsphere)
      (hp.trans_lt hU_lt) (hHat_min p.1 p.2)
  have hgap := abs_val_isMinOn_sub_le_two_mul_sSup hbdd hStar_mem1
    (fun lam _ ↦ hStar_min trivial) hHat_mem1 (fun lam _ ↦ hHat_min p.1 p.2 trivial)
  exact ⟨hHat_mem1, by linarith⟩
end Theorem6_DualConsistency
end Papers.arxiv_1906_00066

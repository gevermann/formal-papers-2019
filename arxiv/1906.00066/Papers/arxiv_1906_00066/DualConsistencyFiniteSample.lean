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

public import Papers.arxiv_1906_00066.Consistency
public import Papers.arxiv_1906_00066.FiniteSampleDual

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ConditionalProbability
import Mathlib.Topology.Order.IntermediateValue

/-!
# Finite-Sample Score and Probability Error Bounds (Lemmas 11–12)

This module formalizes Lemmas 11 and 12 of `arXiv:1906.00066v3` / JMLR 22 (2021) Section 5
(`20-1143.tex`), which combine with Lemma 10 (`FiniteSampleDual.lean`) in
`Theorem6DualConsistency.lean` to prove Theorem 6 (`thm:dualConsistency`):

- **Lemma 11 (`lem:dualConsistency3`, `20-1143.tex:766-773`)**: exact finite-sample score-error
  bound `Ḡ * E_TV(m, δ)` under conditional total variation (Assumption 4, `ass:rhatTV`), with zero
  factor-of-2 loss by centering the oscillation of `dualSurrogate` on `[0, 1]`.
- **Lemma 12 (`lem:dualConsistency2`, `20-1143.tex:774-787`)**: exact finite-sample relative
  Chernoff probability-estimation error bounds for MSP (`L` terms) and GEO (`L + 2` terms).

## Main declarations

- `Papers.arxiv_1906_00066.measureReal_iInter_ge_one_sub_sum`,
  `Papers.arxiv_1906_00066.measureReal_prod_ge_of_sections`,
  `Papers.arxiv_1906_00066.measurable_sSup_l1ClosedBall`: finite union bound, Fubini product
  lifting, and measurability of compact-ball suprema.
- `Papers.arxiv_1906_00066.condTVScoreDist`,
  `Papers.arxiv_1906_00066.abs_integral_mspKnownA_rHat_sub_r_le_condTV`,
  `Papers.arxiv_1906_00066.abs_integral_geoKnownA_rHat_sub_r_le_condTV`,
  `Papers.arxiv_1906_00066.lem_dualConsistency3_msp_ball`,
  `Papers.arxiv_1906_00066.lem_dualConsistency3_msp`,
  `Papers.arxiv_1906_00066.lem_dualConsistency3_geo_ball`,
  `Papers.arxiv_1906_00066.lem_dualConsistency3_geo`: Lemma 11 (`lem:dualConsistency3`).
- `Papers.arxiv_1906_00066.truncEmpiricalProbA`, `Papers.arxiv_1906_00066.truncEmpiricalProbAY`,
  `Papers.arxiv_1906_00066.truncEmpiricalProbY`,
  `Papers.arxiv_1906_00066.integral_indicator_A_mul_origScore_eq`,
  `Papers.arxiv_1906_00066.lem_dualConsistency2_msp_ball`,
  `Papers.arxiv_1906_00066.lem_dualConsistency2_msp`,
  `Papers.arxiv_1906_00066.lem_dualConsistency2_geo_ball`,
  `Papers.arxiv_1906_00066.lem_dualConsistency2_geo`: Lemma 12 (`lem:dualConsistency2`).

## Source correspondence

Corresponds to `arXiv:1906.00066v3` / JMLR 22 (2021) (`20-1143.tex` Section 5.4 Lemmas
`lem:dualConsistency2`–`lem:dualConsistency3` and Appendix `sec:consistency:dualProofs`).
-/

public section

namespace Papers.arxiv_1906_00066

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal ProbabilityTheory Topology

/-! ### Product-Space Lifting Helpers -/
section UnionAndProductHelpers

/-- Fubini lower bound on a product probability measure from uniform conditional lower bounds. -/
theorem measureReal_prod_ge_of_sections {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ : Measure Ω₁) [IsProbabilityMeasure μ] (ν : Measure Ω₂) [IsProbabilityMeasure ν]
    {S : Set (Ω₁ × Ω₂)} (hS : MeasurableSet S) {c : ℝ} (hc : 0 ≤ c)
    (hsec : ∀ ω₁, c ≤ ν.real (Prod.mk ω₁ ⁻¹' S)) :
    c ≤ (μ.prod ν).real S := by
  have h1 : ENNReal.ofReal c ≤ (μ.prod ν) S := by
    rw [Measure.prod_apply hS]
    calc ENNReal.ofReal c
        = ∫⁻ _ω₁ : Ω₁, ENNReal.ofReal c ∂μ := by simp
      _ ≤ ∫⁻ ω₁ : Ω₁, ν (Prod.mk ω₁ ⁻¹' S) ∂μ := by
          refine lintegral_mono fun ω₁ ↦ ?_
          have h := hsec ω₁
          rw [measureReal_def] at h
          exact (ENNReal.ofReal_le_ofReal h).trans_eq (ENNReal.ofReal_toReal (measure_ne_top ν _))
  rw [measureReal_def]
  exact (ENNReal.toReal_ofReal hc).symm.trans_le
    (ENNReal.toReal_mono (measure_ne_top (μ.prod ν) S) h1)

/-- Measurability of `sSup` of a family of functions continuous on a compact `l1ClosedBall R`. -/
theorem measurable_sSup_l1ClosedBall {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {R : ℝ} (hR : 0 ≤ R) {F : Ω → (ι → ℝ) → ℝ}
    (hF_meas : ∀ lam ∈ l1ClosedBall R, Measurable (fun ω ↦ F ω lam))
    (hF_cont : ∀ ω, ContinuousOn (F ω) (l1ClosedBall R)) :
    Measurable (fun ω ↦ sSup ((F ω) '' l1ClosedBall R)) := by
  have hne : (l1ClosedBall (ι := ι) R).Nonempty := ⟨0, zero_mem_l1ClosedBall hR⟩
  obtain ⟨D, hD_cnt, hD_sub, hD_dense⟩ :=
    TopologicalSpace.exists_countable_dense_subset (l1ClosedBall (ι := ι) R)
  have hD_ne : D.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have hcl : closure D = ∅ := by rw [h, closure_empty]
    have h0 := hD_dense (zero_mem_l1ClosedBall hR)
    rw [hcl] at h0; exact h0
  have : Nonempty D := hD_ne.to_subtype
  have : Countable D := hD_cnt.to_subtype
  have heq : (fun ω ↦ sSup ((F ω) '' l1ClosedBall R)) = fun ω ↦ ⨆ d : D, F ω d.1 := by
    ext ω
    have hbdd_ball : BddAbove ((F ω) '' l1ClosedBall R) :=
      ((l1ClosedBall_isCompact R).image_of_continuousOn (hF_cont ω)).bddAbove
    have hbdd_D : BddAbove (Set.range fun d : D ↦ F ω d.1) := by
      obtain ⟨M, hM⟩ := hbdd_ball
      exact ⟨M, by rintro _ ⟨d, rfl⟩; exact hM ⟨d.1, hD_sub d.2, rfl⟩⟩
    apply le_antisymm
    · refine csSup_le (hne.image _) ?_
      rintro _ ⟨lam, hlam, rfl⟩
      by_contra hgt
      push Not at hgt
      set s : ℝ := ⨆ d : D, F ω d.1
      have hnhds : {x : ι → ℝ | s < F ω x} ∈ 𝓝[l1ClosedBall R] lam :=
        (hF_cont ω lam hlam).preimage_mem_nhdsWithin (Ioi_mem_nhds hgt)
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hnhds
      obtain ⟨U, hU_nhds, hU_sub⟩ := hnhds
      have hmem_cl : lam ∈ closure D := hD_dense hlam
      obtain ⟨y, hyU, hyD⟩ := mem_closure_iff_nhds.mp hmem_cl U hU_nhds
      have hlt : s < F ω y := hU_sub ⟨hyU, hD_sub hyD⟩
      exact not_lt.mpr (le_ciSup hbdd_D ⟨y, hyD⟩) hlt
    · refine ciSup_le fun d ↦ le_csSup hbdd_ball ⟨d.1, hD_sub d.2, rfl⟩
  rw [heq]
  exact Measurable.iSup fun d ↦ hF_meas d.1 (hD_sub d.2)

end UnionAndProductHelpers

/-! ### Lemma 11 (`lem:dualConsistency3`): Exact Conditional Total Variation Score Bound -/
section Lemma11_DualConsistency3

/-- Expected conditional total variation distance (`20-1143.tex:573,580`):
$\sum_{a \in \mathcal{A}} p_A(a)\, D_{\mathrm{TV}}(\hat{r}(X) \mid A = a,\, r(X) \mid A = a)$,
using the $[0,1]$-scaled TV distance
$D_{\mathrm{TV}}(\mu, \nu) = \frac{1}{2}\,\mathrm{tvDist}(\mu, \nu)$. -/
noncomputable def condTVScoreDist {Ω 𝒳 𝒜 : Type*} [MeasurableSpace Ω] [Fintype 𝒜]
    (P : Measure Ω) (X : Ω → 𝒳) (A : Ω → 𝒜) (rEst r : 𝒳 → ℝ) : ℝ :=
  ∑ a : 𝒜, P.real {ω | A ω = a} *
    ((1 / 2 : ℝ) * MeasureTheory.tvDist
      ((P[|{ω | A ω = a}]).map (fun ω ↦ rEst (X ω)))
      ((P[|{ω | A ω = a}]).map (fun ω ↦ r (X ω))))

/-- Definitional expansion of `condTVScoreDist`. -/
lemma condTVScoreDist_def {Ω 𝒳 𝒜 : Type*} [MeasurableSpace Ω] [Fintype 𝒜]
    (P : Measure Ω) (X : Ω → 𝒳) (A : Ω → 𝒜) (rEst r : 𝒳 → ℝ) :
    condTVScoreDist P X A rEst r =
      ∑ a : 𝒜, P.real {ω | A ω = a} *
        ((1 / 2 : ℝ) * MeasureTheory.tvDist
          ((P[|{ω | A ω = a}]).map (fun ω ↦ rEst (X ω)))
          ((P[|{ω | A ω = a}]).map (fun ω ↦ r (X ω)))) := by
  unfold condTVScoreDist; rfl

private lemma abs_integral_sub_integral_le_osc_mul_half_tvDist {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {h : α → ℝ} (hm : Measurable h) {L U : ℝ} (hLU : ∀ z, h z ∈ Icc L U) :
    |∫ z, h z ∂μ - ∫ z, h z ∂ν| ≤ (U - L) * ((1 / 2 : ℝ) * MeasureTheory.tvDist μ ν) := by
  let c : ℝ := (U + L) / 2
  have hbdd : ∀ z, |h z - c| ≤ (U - L) / 2 := fun z ↦ by
    dsimp only [c]; exact abs_le.mpr ⟨by linarith [(hLU z).1], by linarith [(hLU z).2]⟩
  have h1 : Integrable h μ :=
    Integrable.of_bound hm.aestronglyMeasurable (max |L| |U|) (ae_of_all μ fun z ↦ by
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith [(hLU z).1, neg_le_abs L, le_max_left |L| |U|],
        by linarith [(hLU z).2, le_abs_self U, le_max_right |L| |U|]⟩)
  have h2 : Integrable h ν :=
    Integrable.of_bound hm.aestronglyMeasurable (max |L| |U|) (ae_of_all ν fun z ↦ by
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith [(hLU z).1, neg_le_abs L, le_max_left |L| |U|],
        by linarith [(hLU z).2, le_abs_self U, le_max_right |L| |U|]⟩)
  have hshift : ∫ z, h z ∂μ - ∫ z, h z ∂ν =
      ∫ z, (h z - c) ∂μ - ∫ z, (h z - c) ∂ν := by
    rw [integral_sub h1 (integrable_const c), integral_sub h2 (integrable_const c)]
    simp only [integral_const, probReal_univ, one_smul]; ring
  rw [hshift]
  exact (ProbabilityTheory.abs_integral_sub_integral_le_mul_tvDist (hm.sub measurable_const)
    hbdd).trans_eq (by ring)

private lemma integral_eq_sum_cond_integral {Ω 𝒜 : Type*} [MeasurableSpace Ω] [Fintype 𝒜]
    [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜] (P : Measure Ω) [IsProbabilityMeasure P]
    {A : Ω → 𝒜} (hA : Measurable A) (hA_pos : ∀ a, 0 < P.real {ω | A ω = a})
    {g : Ω → ℝ} (hg : Integrable g P) :
    ∫ ω, g ω ∂P = ∑ a : 𝒜, P.real {ω | A ω = a} * ∫ ω, g ω ∂(P[|{ω | A ω = a}]) := by
  have hs_meas : ∀ a : 𝒜, MeasurableSet {ω | A ω = a} := fun a ↦ hA (measurableSet_singleton a)
  have hint_ind : ∀ a : 𝒜, Integrable ({ω | A ω = a}.indicator g) P := fun a ↦
    hg.indicator (hs_meas a)
  have hsum_eq : (fun ω ↦ ∑ a : 𝒜, {ω' | A ω' = a}.indicator g ω) = g := by
    ext ω
    rw [Finset.sum_eq_single (A ω)]
    · simp [Set.indicator]
    · intro a _ hne; simp [Set.indicator, hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hpart : ∫ ω, g ω ∂P = ∑ a : 𝒜, ∫ ω in {ω | A ω = a}, g ω ∂P := by
    conv_lhs => rw [← hsum_eq]
    rw [integral_finsetSum Finset.univ fun a _ ↦ hint_ind a]
    exact Finset.sum_congr rfl fun a _ ↦ integral_indicator (hs_meas a)
  rw [hpart]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv,
    show (P {ω | A ω = a}).toReal = P.real {ω | A ω = a} from rfl, smul_eq_mul,
    mul_inv_cancel_left₀ (hA_pos a).ne']

/-- Exact deterministic Lemma 11 (`lem:dualConsistency3`) bound for MSP with zero factor-of-2
loss. -/
theorem abs_integral_mspKnownA_rHat_sub_r_le_condTV {Ω 𝒳 𝒜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [Fintype 𝒜] [DecidableEq 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → 𝒳} (hX : Measurable X)
    {A : Ω → 𝒜} (hA : Measurable A) (hA_pos : ∀ a, 0 < P.real {ω | A ω = a})
    {rEst r : 𝒳 → ℝ} (hrEst_meas : Measurable rEst) (hrEst_mem : ∀ x, rEst x ∈ Icc 0 1)
    (hr_meas : Measurable r) (hr_mem : ∀ x, r x ∈ Icc 0 1)
    {R F_max : ℝ} (hF : 0 ≤ F_max) {lam : 𝒜 → ℝ} (hlam : lam ∈ l1ClosedBall R)
    {pHatA : 𝒜 → ℝ} (hpHatA : ∀ aTrue a, |mspEmpiricalFeatureKnownA pHatA aTrue a| ≤ F_max) :
    |(∫ ω, dualSurrogate (∑ b : 𝒜, lam b * mspEmpiricalFeatureKnownA pHatA (A ω) b)
          (rEst (X ω)) ∂P) -
        (∫ ω, dualSurrogate (∑ b : 𝒜, lam b * mspEmpiricalFeatureKnownA pHatA (A ω) b)
          (r (X ω)) ∂P)| ≤
      (Real.log 2 + R * F_max) * condTVScoreDist P X A rEst r := by
  have hint_est : Integrable (fun ω ↦ dualSurrogate
      (∑ b : 𝒜, lam b * mspEmpiricalFeatureKnownA pHatA (A ω) b) (rEst (X ω))) P :=
    Integrable.of_bound
      (measurable_dualSurrogate_mspKnownA hX hA lam pHatA hrEst_meas hrEst_mem).aestronglyMeasurable
      (Real.log 2 + R * F_max) (ae_of_all P fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact abs_dualSurrogate_sum_le (hrEst_mem (X ω)) hF (hpHatA (A ω))
          ((mem_l1ClosedBall_iff R lam).mp hlam))
  have hint_r : Integrable (fun ω ↦ dualSurrogate
      (∑ b : 𝒜, lam b * mspEmpiricalFeatureKnownA pHatA (A ω) b) (r (X ω))) P :=
    Integrable.of_bound
      (measurable_dualSurrogate_mspKnownA hX hA lam pHatA hr_meas hr_mem).aestronglyMeasurable
      (Real.log 2 + R * F_max) (ae_of_all P fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact abs_dualSurrogate_sum_le (hr_mem (X ω)) hF (hpHatA (A ω))
          ((mem_l1ClosedBall_iff R lam).mp hlam))
  rw [integral_eq_sum_cond_integral P hA hA_pos hint_est,
    integral_eq_sum_cond_integral P hA hA_pos hint_r, ← Finset.sum_sub_distrib, condTVScoreDist_def,
    Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
  rw [← mul_sub, abs_mul, abs_of_pos (hA_pos a), mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (hA_pos a).le
  set μ_a : ℝ := ∑ b : 𝒜, lam b * mspEmpiricalFeatureKnownA pHatA a b
  have hμ_abs : |μ_a| ≤ R * F_max := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp_rw [abs_mul]
    exact (Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (hpHatA a b) (abs_nonneg _)).trans
      ((Finset.sum_mul _ _ _).symm.trans_le
        (mul_le_mul_of_nonneg_right ((mem_l1ClosedBall_iff R lam).mp hlam) hF))
  have hPa_ne : P {ω | A ω = a} ≠ 0 := by
    intro h0; have := hA_pos a; simp [Measure.real, h0] at this
  have : IsProbabilityMeasure (P[|{ω | A ω = a}]) :=
    ProbabilityTheory.cond_isProbabilityMeasure hPa_ne
  let h_a : ℝ → ℝ := fun rVal ↦ dualSurrogate μ_a (clamp01 rVal)
  have hh_cont : Continuous h_a :=
    continuousOn_dualSurrogate.comp_continuous (continuous_const.prodMk continuous_clamp01)
      fun rVal ↦ ⟨trivial, clamp01_mem_Icc rVal⟩
  have hAa_meas : MeasurableSet {ω | A ω = a} := hA (measurableSet_singleton a)
  have h_ae : ∀ᵐ ω ∂(P[|{ω | A ω = a}]), A ω = a := by
    rw [ae_iff, ProbabilityTheory.cond_apply hAa_meas]
    have : {ω | A ω = a} ∩ {ω | ¬ A ω = a} = ∅ := by ext ω; simp
    rw [this, measure_empty, mul_zero]
  have heq_est : ∫ ω, dualSurrogate (∑ b : 𝒜, lam b * mspEmpiricalFeatureKnownA pHatA (A ω) b)
        (rEst (X ω)) ∂(P[|{ω | A ω = a}]) =
      ∫ z, h_a z ∂((P[|{ω | A ω = a}]).map (fun ω ↦ rEst (X ω))) := by
    symm
    rw [show (fun ω ↦ rEst (X ω)) = rEst ∘ X from rfl,
      integral_map (hrEst_meas.comp hX).aemeasurable hh_cont.measurable.aestronglyMeasurable]
    refine integral_congr_ae (h_ae.mono fun ω hω ↦ ?_)
    simp only [h_a, μ_a, Function.comp_apply, hω, clamp01_eq_self (hrEst_mem (X ω))]
  have heq_r : ∫ ω, dualSurrogate (∑ b : 𝒜, lam b * mspEmpiricalFeatureKnownA pHatA (A ω) b)
        (r (X ω)) ∂(P[|{ω | A ω = a}]) =
      ∫ z, h_a z ∂((P[|{ω | A ω = a}]).map (fun ω ↦ r (X ω))) := by
    symm
    rw [show (fun ω ↦ r (X ω)) = r ∘ X from rfl,
      integral_map (hr_meas.comp hX).aemeasurable hh_cont.measurable.aestronglyMeasurable]
    refine integral_congr_ae (h_ae.mono fun ω hω ↦ ?_)
    simp only [h_a, μ_a, Function.comp_apply, hω, clamp01_eq_self (hr_mem (X ω))]
  have : IsProbabilityMeasure ((P[|{ω | A ω = a}]).map (fun ω ↦ rEst (X ω))) :=
    ⟨by rw [show (fun ω ↦ rEst (X ω)) = rEst ∘ X from rfl,
      Measure.map_apply (hrEst_meas.comp hX) MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have : IsProbabilityMeasure ((P[|{ω | A ω = a}]).map (fun ω ↦ r (X ω))) :=
    ⟨by rw [show (fun ω ↦ r (X ω)) = r ∘ X from rfl,
      Measure.map_apply (hr_meas.comp hX) MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  rw [heq_est, heq_r]
  have hosc := abs_integral_sub_integral_le_osc_mul_half_tvDist
    (μ := (P[|{ω | A ω = a}]).map (fun ω ↦ rEst (X ω)))
    (ν := (P[|{ω | A ω = a}]).map (fun ω ↦ r (X ω)))
    hh_cont.measurable
    (L := -Real.log 2 - μ_a / 2) (U := max 0 (-μ_a)) fun rVal ↦
      ⟨dualSurrogate_ge_neg_log_two_sub_half μ_a (clamp01_mem_Icc rVal),
       dualSurrogate_le_max_zero_neg μ_a (clamp01_mem_Icc rVal)⟩
  have hUL : max 0 (-μ_a) - (-Real.log 2 - μ_a / 2) ≤ Real.log 2 + R * F_max := by
    rcases le_total μ_a 0 with hμ | hμ
    · rw [max_eq_right (neg_nonneg.mpr hμ)]
      have : -μ_a = |μ_a| := (abs_of_nonpos hμ).symm
      linarith
    · rw [max_eq_left (neg_nonpos.mpr hμ)]
      have : μ_a = |μ_a| := (abs_of_nonneg hμ).symm
      linarith
  exact hosc.trans (mul_le_mul_of_nonneg_right hUL
    (mul_nonneg (by norm_num) MeasureTheory.tvDist_nonneg))

/-- Exact deterministic Lemma 11 (`lem:dualConsistency3`) bound for GEO with zero factor-of-2
loss. -/
theorem abs_integral_geoKnownA_rHat_sub_r_le_condTV {Ω 𝒳 𝒜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [Fintype 𝒜] [DecidableEq 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → 𝒳} (hX : Measurable X)
    {A : Ω → 𝒜} (hA : Measurable A) (hA_pos : ∀ a, 0 < P.real {ω | A ω = a})
    {rEst r : 𝒳 → ℝ} (hrEst_meas : Measurable rEst) (hrEst_mem : ∀ x, rEst x ∈ Icc 0 1)
    (hr_meas : Measurable r) (hr_mem : ∀ x, r x ∈ Icc 0 1)
    {R η : ℝ} (hη : 0 < η) {lam : 𝒜 × Fin 2 → ℝ} (hlam : lam ∈ l1ClosedBall R)
    {pHatY : Fin 2 → ℝ} {pHatAY : 𝒜 → Fin 2 → ℝ}
    (hpAY_ge : ∀ a y, η ≤ pHatAY a y) (hpAY_le : ∀ a y, pHatAY a y ≤ pHatY y)
    (hpY_ge : ∀ y, (Fintype.card 𝒜 : ℝ) * η ≤ pHatY y) (hpY_le : ∀ y, pHatY y ≤ 1) :
    |(∫ ω, dualSurrogate (∑ ay : 𝒜 × Fin 2, lam ay *
            geoEmpiricalFeatureKnownA pHatY (fun a y ↦ pHatAY a y / pHatY y)
              (A ω) (rEst (X ω)) ay) (rEst (X ω)) ∂P) -
        (∫ ω, dualSurrogate (∑ ay : 𝒜 × Fin 2, lam ay *
            geoEmpiricalFeatureKnownA pHatY (fun a y ↦ pHatAY a y / pHatY y)
              (A ω) (r (X ω)) ay) (r (X ω)) ∂P)| ≤
      (Real.log 2 + R * (1 / η - 1)) * condTVScoreDist P X A rEst r := by
  have hη1 : η ≤ 1 := by
    obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
    exact (hpAY_ge (A ω₀) 0).trans ((hpAY_le _ 0).trans (hpY_le 0))
  have hF : 0 ≤ 1 / η - 1 := sub_nonneg.mpr (one_le_one_div hη hη1)
  have hpAY_pos : ∀ a y, 0 < pHatAY a y := fun a y ↦ hη.trans_le (hpAY_ge a y)
  have hpY_pos : ∀ y, 0 < pHatY y := fun y ↦ by
    obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
    exact (hpAY_pos (A ω₀) y).trans_le (hpAY_le _ y)
  let c : 𝒜 → Fin 2 → ℝ := fun a y ↦
    ∑ b : 𝒜, lam (b, y) * ((if a = b then (1 : ℝ) else 0) / pHatAY b y - 1 / pHatY y)
  have hmu_eq : ∀ (a : 𝒜) (rVal : ℝ),
      ∑ ay : 𝒜 × Fin 2, lam ay *
        geoEmpiricalFeatureKnownA pHatY (fun a' y' ↦ pHatAY a' y' / pHatY y') a rVal ay =
      (1 - rVal) * c a 0 + rVal * c a 1 := fun a rVal ↦ by
    rw [sum_mul_geoEmpiricalFeatureKnownA pHatY (fun a' y' ↦ pHatAY a' y' / pHatY y')
      (fun y' ↦ (hpY_pos y').ne') (fun a' y' ↦ div_ne_zero (hpAY_pos a' y').ne' (hpY_pos y').ne'),
      Fin.sum_univ_two]
    have hterm : ∀ y : Fin 2,
        (1 / pHatY y) * (lam (a, y) / (pHatAY a y / pHatY y) - ∑ b : 𝒜, lam (b, y)) =
          c a y := fun y ↦ by
      dsimp only [c]
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      have h1 : ∑ b : 𝒜, lam (b, y) * ((if a = b then (1 : ℝ) else 0) / pHatAY b y) =
          lam (a, y) / pHatAY a y := by
        rw [Finset.sum_eq_single a]
        · simp [div_eq_mul_inv]
        · intro b _ hne; simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ a) h
      rw [h1]
      have := (hpAY_pos a y).ne'; have := (hpY_pos y).ne'
      field_simp
    have h0 := hterm 0; have h1 := hterm 1
    simp only [Fin.isValue, zero_ne_one, ↓reduceIte]
    rw [show (1 - rVal) / pHatY 0 * (lam (a, 0) / (pHatAY a 0 / pHatY 0) - ∑ b : 𝒜, lam (b, 0)) =
        (1 - rVal) * ((1 / pHatY 0) *
          (lam (a, 0) / (pHatAY a 0 / pHatY 0) - ∑ b : 𝒜, lam (b, 0))) by ring,
      show rVal / pHatY 1 * (lam (a, 1) / (pHatAY a 1 / pHatY 1) - ∑ b : 𝒜, lam (b, 1)) =
        rVal * ((1 / pHatY 1) *
          (lam (a, 1) / (pHatAY a 1 / pHatY 1) - ∑ b : 𝒜, lam (b, 1))) by ring,
      h0, h1]
  have hm_fun : ∀ (rFun : 𝒳 → ℝ), Measurable rFun → (∀ x, rFun x ∈ Icc 0 1) →
      Integrable (fun ω ↦ dualSurrogate (∑ ay : 𝒜 × Fin 2, lam ay *
        geoEmpiricalFeatureKnownA pHatY (fun a y ↦ pHatAY a y / pHatY y)
          (A ω) (rFun (X ω)) ay) (rFun (X ω))) P := fun rFun hrFun_m hrFun_mem ↦ by
    have heq : (fun ω ↦ dualSurrogate (∑ ay : 𝒜 × Fin 2, lam ay *
          geoEmpiricalFeatureKnownA pHatY (fun a y ↦ pHatAY a y / pHatY y)
            (A ω) (rFun (X ω)) ay) (rFun (X ω))) =
        fun ω ↦ ∑ a₀ : 𝒜, (if A ω = a₀ then (1 : ℝ) else 0) *
          dualSurrogate ((1 - clamp01 (rFun (X ω))) * c a₀ 0 + clamp01 (rFun (X ω)) * c a₀ 1)
            (clamp01 (rFun (X ω))) := by
      ext ω; rw [hmu_eq, Finset.sum_eq_single (A ω)]
      · simp [clamp01_eq_self (hrFun_mem (X ω))]
      · intro a₀ _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hmeas : Measurable (fun ω ↦ dualSurrogate (∑ ay : 𝒜 × Fin 2, lam ay *
        geoEmpiricalFeatureKnownA pHatY (fun a y ↦ pHatAY a y / pHatY y)
          (A ω) (rFun (X ω)) ay) (rFun (X ω))) := by
      rw [heq]
      refine Finset.measurable_sum Finset.univ fun a₀ _ ↦ Measurable.mul ?_ ?_
      · exact Measurable.ite (hA (measurableSet_singleton a₀)) measurable_const measurable_const
      · have hcont : Continuous (fun rVal : ℝ ↦
            dualSurrogate ((1 - clamp01 rVal) * c a₀ 0 + clamp01 rVal * c a₀ 1) (clamp01 rVal)) :=
          continuousOn_dualSurrogate.comp_continuous
            ((((continuous_const.sub continuous_clamp01).mul continuous_const).add
              (continuous_clamp01.mul continuous_const)).prodMk continuous_clamp01)
            fun rVal ↦ ⟨trivial, clamp01_mem_Icc rVal⟩
        exact hcont.measurable.comp (hrFun_m.comp hX)
    exact Integrable.of_bound hmeas.aestronglyMeasurable (Real.log 2 + R * (1 / η - 1))
      (ae_of_all P fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact abs_dualSurrogate_sum_le (hrFun_mem (X ω)) hF
          (fun ay ↦ abs_geoEmpiricalFeatureKnownA_pair_le_of_eta hη hpAY_ge hpAY_le hpY_ge hpY_le
            (A ω) (hrFun_mem (X ω)) ay)
          ((mem_l1ClosedBall_iff R lam).mp hlam))
  rw [integral_eq_sum_cond_integral P hA hA_pos (hm_fun rEst hrEst_meas hrEst_mem),
    integral_eq_sum_cond_integral P hA hA_pos (hm_fun r hr_meas hr_mem),
    ← Finset.sum_sub_distrib, condTVScoreDist_def, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
  rw [← mul_sub, abs_mul, abs_of_pos (hA_pos a), mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (hA_pos a).le
  have hPa_ne : P {ω | A ω = a} ≠ 0 := by
    intro h0; have := hA_pos a; simp [Measure.real, h0] at this
  have : IsProbabilityMeasure (P[|{ω | A ω = a}]) :=
    ProbabilityTheory.cond_isProbabilityMeasure hPa_ne
  let h_a : ℝ → ℝ := fun rVal ↦
    dualSurrogate ((1 - clamp01 rVal) * c a 0 + clamp01 rVal * c a 1) (clamp01 rVal)
  have hh_cont : Continuous h_a :=
    continuousOn_dualSurrogate.comp_continuous
      ((((continuous_const.sub continuous_clamp01).mul continuous_const).add
        (continuous_clamp01.mul continuous_const)).prodMk continuous_clamp01)
      fun rVal ↦ ⟨trivial, clamp01_mem_Icc rVal⟩
  have hAa_meas : MeasurableSet {ω | A ω = a} := hA (measurableSet_singleton a)
  have h_ae : ∀ᵐ ω ∂(P[|{ω | A ω = a}]), A ω = a := by
    rw [ae_iff, ProbabilityTheory.cond_apply hAa_meas]
    have : {ω | A ω = a} ∩ {ω | ¬ A ω = a} = ∅ := by ext ω; simp
    rw [this, measure_empty, mul_zero]
  have heq_est : ∫ ω, dualSurrogate (∑ ay : 𝒜 × Fin 2, lam ay *
          geoEmpiricalFeatureKnownA pHatY (fun a' y' ↦ pHatAY a' y' / pHatY y')
            (A ω) (rEst (X ω)) ay) (rEst (X ω)) ∂(P[|{ω | A ω = a}]) =
      ∫ z, h_a z ∂((P[|{ω | A ω = a}]).map (fun ω ↦ rEst (X ω))) := by
    symm
    rw [show (fun ω ↦ rEst (X ω)) = rEst ∘ X from rfl,
      integral_map (hrEst_meas.comp hX).aemeasurable hh_cont.measurable.aestronglyMeasurable]
    refine integral_congr_ae (h_ae.mono fun ω hω ↦ ?_)
    simp only [h_a, Function.comp_apply, hω, hmu_eq, clamp01_eq_self (hrEst_mem (X ω))]
  have heq_r : ∫ ω, dualSurrogate (∑ ay : 𝒜 × Fin 2, lam ay *
          geoEmpiricalFeatureKnownA pHatY (fun a' y' ↦ pHatAY a' y' / pHatY y')
            (A ω) (r (X ω)) ay) (r (X ω)) ∂(P[|{ω | A ω = a}]) =
      ∫ z, h_a z ∂((P[|{ω | A ω = a}]).map (fun ω ↦ r (X ω))) := by
    symm
    rw [show (fun ω ↦ r (X ω)) = r ∘ X from rfl,
      integral_map (hr_meas.comp hX).aemeasurable hh_cont.measurable.aestronglyMeasurable]
    refine integral_congr_ae (h_ae.mono fun ω hω ↦ ?_)
    simp only [h_a, Function.comp_apply, hω, hmu_eq, clamp01_eq_self (hr_mem (X ω))]
  have : IsProbabilityMeasure ((P[|{ω | A ω = a}]).map (fun ω ↦ rEst (X ω))) :=
    ⟨by rw [show (fun ω ↦ rEst (X ω)) = rEst ∘ X from rfl,
      Measure.map_apply (hrEst_meas.comp hX) MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have : IsProbabilityMeasure ((P[|{ω | A ω = a}]).map (fun ω ↦ r (X ω))) :=
    ⟨by rw [show (fun ω ↦ r (X ω)) = r ∘ X from rfl,
      Measure.map_apply (hr_meas.comp hX) MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  rw [heq_est, heq_r]
  have hc_sum : |c a 0| + |c a 1| ≤ R * (1 / η - 1) := by
    have hcoeff : ∀ b y, |(if a = b then (1 : ℝ) else 0) / pHatAY b y - 1 / pHatY y| ≤ 1 / η - 1 :=
      fun b y ↦ by
        have h1 := abs_geoEmpiricalFeatureKnownA_pair_le_of_eta hη hpAY_ge hpAY_le hpY_ge hpY_le
          a (show (if y = 1 then (1 : ℝ) else 0) ∈ Icc 0 1 by split_ifs <;> norm_num) (b, y)
        have h2 : geoEmpiricalFeatureKnownA pHatY (fun a' y' ↦ pHatAY a' y' / pHatY y') a
              (if y = 1 then (1 : ℝ) else 0) (b, y) =
            (if a = b then (1 : ℝ) else 0) / pHatAY b y - 1 / pHatY y := by
          have hsum := sum_mul_geoEmpiricalFeatureKnownA pHatY
            (fun a' y' ↦ pHatAY a' y' / pHatY y') (fun y' ↦ (hpY_pos y').ne')
            (fun a' y' ↦ div_ne_zero (hpAY_pos a' y').ne' (hpY_pos y').ne')
            (fun p : 𝒜 × Fin 2 ↦ if p = (b, y) then (1 : ℝ) else 0) a
            (if y = 1 then (1 : ℝ) else 0)
          have hlhs : ∑ p : 𝒜 × Fin 2, (if p = (b, y) then (1 : ℝ) else 0) *
              geoEmpiricalFeatureKnownA pHatY (fun a' y' ↦ pHatAY a' y' / pHatY y') a
                (if y = 1 then (1 : ℝ) else 0) p =
              geoEmpiricalFeatureKnownA pHatY (fun a' y' ↦ pHatAY a' y' / pHatY y') a
                (if y = 1 then (1 : ℝ) else 0) (b, y) := by simp
          rw [hlhs] at hsum
          rw [hsum, Finset.sum_eq_single y]
          · have hnum : (if y = 1 then (if y = 1 then (1 : ℝ) else 0)
                else 1 - if y = 1 then (1 : ℝ) else 0) = 1 := by split_ifs <;> norm_num
            have hcard : ∑ c : 𝒜, (if (c, y) = (b, y) then (1 : ℝ) else 0) = 1 := by
              rw [Finset.sum_eq_single b]
              · simp
              · intro c _ hne; simp [hne]
              · intro h; exact absurd (Finset.mem_univ b) h
            have heq_if : (if (a, y) = (b, y) then (1 : ℝ) else 0) =
                (if a = b then (1 : ℝ) else 0) := by simp
            rw [hnum, hcard, heq_if]
            have := (hpY_pos y).ne'; have := (hpAY_pos b y).ne'
            by_cases hab : a = b
            · subst hab; simp only [↓reduceIte]; field_simp
            · simp only [hab, ↓reduceIte, zero_div]; field_simp; ring
          · intro y' _ hne
            have hzero1 : (if (a, y') = (b, y) then (1 : ℝ) else 0) = 0 := by simp [hne]
            have hzero2 : ∑ c : 𝒜, (if (c, y') = (b, y) then (1 : ℝ) else 0) = 0 := by
              refine Finset.sum_eq_zero fun c _ ↦ ?_; simp [hne]
            rw [hzero1, hzero2, zero_div, sub_zero, mul_zero]
          · intro h; exact absurd (Finset.mem_univ y) h
        rwa [← h2]
    have hc_le : ∀ y : Fin 2, |c a y| ≤ (∑ b : 𝒜, |lam (b, y)|) * (1 / η - 1) := fun y ↦ by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      simp_rw [abs_mul]
      exact (Finset.sum_le_sum fun b _ ↦
        mul_le_mul_of_nonneg_left (hcoeff b y) (abs_nonneg _)).trans_eq
        (Finset.sum_mul _ _ _).symm
    have hsum_lam : (∑ b : 𝒜, |lam (b, 0)|) + (∑ b : 𝒜, |lam (b, 1)|) ≤ R := by
      have heq : (∑ b : 𝒜, |lam (b, 0)|) + (∑ b : 𝒜, |lam (b, 1)|) =
          ∑ ay : 𝒜 × Fin 2, |lam ay| := by
        rw [Fintype.sum_prod_type, Finset.sum_comm, Fin.sum_univ_two]
      rw [heq]; exact (mem_l1ClosedBall_iff R lam).mp hlam
    linarith [hc_le 0, hc_le 1, mul_le_mul_of_nonneg_right hsum_lam hF]
  let L : ℝ := -Real.log 2 - max 0 (max (c a 0) (c a 1)) / 2
  let U : ℝ := max 0 (max (-c a 0) (-c a 1))
  have hosc := abs_integral_sub_integral_le_osc_mul_half_tvDist
    (μ := (P[|{ω | A ω = a}]).map (fun ω ↦ rEst (X ω)))
    (ν := (P[|{ω | A ω = a}]).map (fun ω ↦ r (X ω)))
    hh_cont.measurable
    (L := L) (U := U) fun rVal ↦ by
      set t : ℝ := clamp01 rVal
      have ht : t ∈ Icc 0 1 := clamp01_mem_Icc rVal
      set μ : ℝ := (1 - t) * c a 0 + t * c a 1
      have hμ_le : μ ≤ max 0 (max (c a 0) (c a 1)) := by
        have h1 : c a 0 ≤ max 0 (max (c a 0) (c a 1)) := (le_max_left _ _).trans (le_max_right _ _)
        have h2 : c a 1 ≤ max 0 (max (c a 0) (c a 1)) := (le_max_right _ _).trans (le_max_right _ _)
        nlinarith [ht.1, ht.2]
      have hnegμ_le : -μ ≤ max 0 (max (-c a 0) (-c a 1)) := by
        have h1 : -c a 0 ≤ max 0 (max (-c a 0) (-c a 1)) :=
          (le_max_left _ _).trans (le_max_right _ _)
        have h2 : -c a 1 ≤ max 0 (max (-c a 0) (-c a 1)) :=
          (le_max_right _ _).trans (le_max_right _ _)
        nlinarith [ht.1, ht.2]
      refine ⟨?_, (dualSurrogate_le_max_zero_neg μ ht).trans (max_le (le_max_left _ _) hnegμ_le)⟩
      dsimp only [L]; linarith [dualSurrogate_ge_neg_log_two_sub_half μ ht]
  have hUL : U - L ≤ Real.log 2 + R * (1 / η - 1) := by
    have h4 : max 0 (max (-c a 0) (-c a 1)) + max 0 (max (c a 0) (c a 1)) / 2 ≤
        |c a 0| + |c a 1| := by
      rcases le_total (c a 0) 0 with h0 | h0 <;> rcases le_total (c a 1) 0 with h1 | h1
      · have hm1 : max (c a 0) (c a 1) ≤ 0 := max_le h0 h1
        have ha0 : |c a 0| = -c a 0 := abs_of_nonpos h0
        have ha1 : |c a 1| = -c a 1 := abs_of_nonpos h1
        rw [max_eq_left hm1, max_eq_right (le_trans (neg_nonneg.mpr h0) (le_max_left _ _))]
        rcases le_total (-c a 0) (-c a 1) with h | h
        · rw [max_eq_right h]; linarith
        · rw [max_eq_left h]; linarith
      · have ha0 : |c a 0| = -c a 0 := abs_of_nonpos h0
        have ha1 : |c a 1| = c a 1 := abs_of_nonneg h1
        rw [max_eq_right (h0.trans h1), max_eq_right h1,
          max_eq_left (by linarith : -c a 1 ≤ -c a 0), max_eq_right (by linarith : 0 ≤ -c a 0)]
        linarith
      · have ha0 : |c a 0| = c a 0 := abs_of_nonneg h0
        have ha1 : |c a 1| = -c a 1 := abs_of_nonpos h1
        rw [max_eq_left (h1.trans h0), max_eq_right h0,
          max_eq_right (by linarith : -c a 0 ≤ -c a 1), max_eq_right (by linarith : 0 ≤ -c a 1)]
        linarith
      · have ha0 : |c a 0| = c a 0 := abs_of_nonneg h0
        have ha1 : |c a 1| = c a 1 := abs_of_nonneg h1
        rw [max_eq_left (max_le (neg_nonpos.mpr h0) (neg_nonpos.mpr h1)),
          max_eq_right (h0.trans (le_max_left _ _))]
        rcases le_total (c a 0) (c a 1) with h | h
        · rw [max_eq_right h]; linarith
        · rw [max_eq_left h]; linarith
    dsimp only [U, L]; linarith
  exact hosc.trans (mul_le_mul_of_nonneg_right hUL
    (mul_nonneg (by norm_num) MeasureTheory.tvDist_nonneg))

/-- Lemma 11 (`lem:dualConsistency3`) for MSP over an arbitrary `l1ClosedBall R`. -/
theorem lem_dualConsistency3_msp_ball {Ω Ω_m 𝒳 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω_m]
    [MeasurableSpace 𝒳] [Fintype 𝒜] [DecidableEq 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsProbabilityMeasure P] (P_m : Measure Ω_m) [IsProbabilityMeasure P_m]
    {X : Ω → 𝒳} (hX : Measurable X) {A : Ω → 𝒜} (hA : Measurable A)
    (hA_pos : ∀ a, 0 < P.real {ω | A ω = a})
    {r : 𝒳 → ℝ} (hr_meas : Measurable r) (hr_mem : ∀ x, r x ∈ Icc 0 1)
    {rHat : Ω_m → 𝒳 → ℝ} (hrHat_meas : ∀ ω_m, Measurable (rHat ω_m))
    (hrHat_mem : ∀ ω_m x, rHat ω_m x ∈ Icc 0 1)
    {pHatA : Ω_m → 𝒜 → ℝ} {R η δ E_TV : ℝ} (hR : 0 ≤ R) (hη : 0 < η)
    (hη_card : (Fintype.card 𝒜 : ℝ) * η ≤ 1) (hpHatA : ∀ ω_m a, pHatA ω_m a ∈ Icc η 1)
    (hTV : 1 - δ ≤ P_m.real {ω_m | condTVScoreDist P X A (rHat ω_m) r ≤ E_TV}) :
    1 - δ ≤ P_m.real {ω_m |
      sSup ((fun lam : 𝒜 → ℝ ↦
        |(∫ ω, dualSurrogate (∑ a : 𝒜, lam a * mspEmpiricalFeatureKnownA (pHatA ω_m) (A ω) a)
              (rHat ω_m (X ω)) ∂P) -
            (∫ ω, dualSurrogate (∑ a : 𝒜, lam a * mspEmpiricalFeatureKnownA (pHatA ω_m) (A ω) a)
              (r (X ω)) ∂P)|) '' l1ClosedBall R) ≤
        (Real.log 2 + R * (1 / η - 1)) * E_TV} := by
  have hη1 : η ≤ 1 := by
    obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
    obtain ⟨ω_m₀⟩ := nonempty_of_isProbabilityMeasure P_m
    exact (hpHatA ω_m₀ (A ω₀)).1.trans (hpHatA ω_m₀ _).2
  have hF : 0 ≤ 1 / η - 1 := sub_nonneg.mpr (one_le_one_div hη hη1)
  have hG_nn : 0 ≤ Real.log 2 + R * (1 / η - 1) :=
    add_nonneg (Real.log_nonneg one_le_two) (mul_nonneg hR hF)
  refine hTV.trans (measureReal_mono fun ω_m hω_m ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω_m ⊢
  refine csSup_le (⟨_, ⟨0, zero_mem_l1ClosedBall hR, rfl⟩⟩) ?_
  rintro _ ⟨lam, hlam, rfl⟩
  exact (abs_integral_mspKnownA_rHat_sub_r_le_condTV P hX hA hA_pos (hrHat_meas ω_m)
    (hrHat_mem ω_m) hr_meas hr_mem hF hlam
    (fun aTrue a ↦ abs_mspEmpiricalFeatureKnownA_le_of_eta hη hη_card (hpHatA ω_m) aTrue a)).trans
    (mul_le_mul_of_nonneg_left hω_m hG_nn)

/-- Lemma 11 (`lem:dualConsistency3`, `20-1143.tex:766-773`) for MSP over `Λ₀`. -/
theorem lem_dualConsistency3_msp {Ω Ω_m 𝒳 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω_m]
    [MeasurableSpace 𝒳] [Fintype 𝒜] [DecidableEq 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsProbabilityMeasure P] (P_m : Measure Ω_m) [IsProbabilityMeasure P_m]
    {X : Ω → 𝒳} (hX : Measurable X) {A : Ω → 𝒜} (hA : Measurable A)
    (hA_pos : ∀ a, 0 < P.real {ω | A ω = a})
    {r : 𝒳 → ℝ} (hr_meas : Measurable r) (hr_mem : ∀ x, r x ∈ Icc 0 1)
    {rHat : Ω_m → 𝒳 → ℝ} (hrHat_meas : ∀ ω_m, Measurable (rHat ω_m))
    (hrHat_mem : ∀ ω_m x, rHat ω_m x ∈ Icc 0 1)
    {pHatA : Ω_m → 𝒜 → ℝ} {ε η δ E_TV : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hη_card : (Fintype.card 𝒜 : ℝ) * η ≤ 1) (hpHatA : ∀ ω_m a, pHatA ω_m a ∈ Icc η 1)
    (hTV : 1 - δ ≤ P_m.real {ω_m | condTVScoreDist P X A (rHat ω_m) r ≤ E_TV}) :
    1 - δ ≤ P_m.real {ω_m |
      sSup ((fun lam : 𝒜 → ℝ ↦
        |(∫ ω, dualSurrogate (∑ a : 𝒜, lam a * mspEmpiricalFeatureKnownA (pHatA ω_m) (A ω) a)
              (rHat ω_m (X ω)) ∂P) -
            (∫ ω, dualSurrogate (∑ a : 𝒜, lam a * mspEmpiricalFeatureKnownA (pHatA ω_m) (A ω) a)
              (r (X ω)) ∂P)|) '' l1ClosedBall (Real.log 2 / ε)) ≤
        (1 + (1 / η - 1) / ε) * Real.log 2 * E_TV} := by
  have h := lem_dualConsistency3_msp_ball P P_m hX hA hA_pos hr_meas hr_mem hrHat_meas hrHat_mem
    (div_nonneg (Real.log_nonneg one_le_two) hε.le) hη hη_card hpHatA hTV
  have hG : Real.log 2 + Real.log 2 / ε * (1 / η - 1) = (1 + (1 / η - 1) / ε) * Real.log 2 := by
    ring
  simpa only [hG] using h

/-- Lemma 11 (`lem:dualConsistency3`) for GEO over an arbitrary `l1ClosedBall R`. -/
theorem lem_dualConsistency3_geo_ball {Ω Ω_m 𝒳 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω_m]
    [MeasurableSpace 𝒳] [Fintype 𝒜] [DecidableEq 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsProbabilityMeasure P] (P_m : Measure Ω_m) [IsProbabilityMeasure P_m]
    {X : Ω → 𝒳} (hX : Measurable X) {A : Ω → 𝒜} (hA : Measurable A)
    (hA_pos : ∀ a, 0 < P.real {ω | A ω = a})
    {r : 𝒳 → ℝ} (hr_meas : Measurable r) (hr_mem : ∀ x, r x ∈ Icc 0 1)
    {rHat : Ω_m → 𝒳 → ℝ} (hrHat_meas : ∀ ω_m, Measurable (rHat ω_m))
    (hrHat_mem : ∀ ω_m x, rHat ω_m x ∈ Icc 0 1)
    {pHatY : Ω_m → Fin 2 → ℝ} {pHatAY : Ω_m → 𝒜 → Fin 2 → ℝ}
    {R η δ E_TV : ℝ} (hR : 0 ≤ R) (hη : 0 < η)
    (hpAY_ge : ∀ ω_m a y, η ≤ pHatAY ω_m a y) (hpAY_le : ∀ ω_m a y, pHatAY ω_m a y ≤ pHatY ω_m y)
    (hpY_ge : ∀ ω_m y, (Fintype.card 𝒜 : ℝ) * η ≤ pHatY ω_m y) (hpY_le : ∀ ω_m y, pHatY ω_m y ≤ 1)
    (hTV : 1 - δ ≤ P_m.real {ω_m | condTVScoreDist P X A (rHat ω_m) r ≤ E_TV}) :
    1 - δ ≤ P_m.real {ω_m |
      sSup ((fun lam : 𝒜 × Fin 2 → ℝ ↦
        |(∫ ω, dualSurrogate (∑ ay : 𝒜 × Fin 2, lam ay *
              geoEmpiricalFeatureKnownA (pHatY ω_m) (fun a y ↦ pHatAY ω_m a y / pHatY ω_m y)
                (A ω) (rHat ω_m (X ω)) ay) (rHat ω_m (X ω)) ∂P) -
            (∫ ω, dualSurrogate (∑ ay : 𝒜 × Fin 2, lam ay *
              geoEmpiricalFeatureKnownA (pHatY ω_m) (fun a y ↦ pHatAY ω_m a y / pHatY ω_m y)
                (A ω) (r (X ω)) ay) (r (X ω)) ∂P)|) '' l1ClosedBall R) ≤
        (Real.log 2 + R * (1 / η - 1)) * E_TV} := by
  have hη1 : η ≤ 1 := by
    obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
    obtain ⟨ω_m₀⟩ := nonempty_of_isProbabilityMeasure P_m
    exact (hpAY_ge ω_m₀ (A ω₀) 0).trans ((hpAY_le ω_m₀ _ 0).trans (hpY_le ω_m₀ 0))
  have hF : 0 ≤ 1 / η - 1 := sub_nonneg.mpr (one_le_one_div hη hη1)
  have hG_nn : 0 ≤ Real.log 2 + R * (1 / η - 1) :=
    add_nonneg (Real.log_nonneg one_le_two) (mul_nonneg hR hF)
  refine hTV.trans (measureReal_mono fun ω_m hω_m ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω_m ⊢
  refine csSup_le (⟨_, ⟨0, zero_mem_l1ClosedBall hR, rfl⟩⟩) ?_
  rintro _ ⟨lam, hlam, rfl⟩
  exact (abs_integral_geoKnownA_rHat_sub_r_le_condTV P hX hA hA_pos (hrHat_meas ω_m)
    (hrHat_mem ω_m) hr_meas hr_mem hη hlam (hpAY_ge ω_m) (hpAY_le ω_m) (hpY_ge ω_m)
    (hpY_le ω_m)).trans (mul_le_mul_of_nonneg_left hω_m hG_nn)

/-- Lemma 11 (`lem:dualConsistency3`, `20-1143.tex:766-773`) for GEO over `Λ₀`. -/
theorem lem_dualConsistency3_geo {Ω Ω_m 𝒳 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω_m]
    [MeasurableSpace 𝒳] [Fintype 𝒜] [DecidableEq 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsProbabilityMeasure P] (P_m : Measure Ω_m) [IsProbabilityMeasure P_m]
    {X : Ω → 𝒳} (hX : Measurable X) {A : Ω → 𝒜} (hA : Measurable A)
    (hA_pos : ∀ a, 0 < P.real {ω | A ω = a})
    {r : 𝒳 → ℝ} (hr_meas : Measurable r) (hr_mem : ∀ x, r x ∈ Icc 0 1)
    {rHat : Ω_m → 𝒳 → ℝ} (hrHat_meas : ∀ ω_m, Measurable (rHat ω_m))
    (hrHat_mem : ∀ ω_m x, rHat ω_m x ∈ Icc 0 1)
    {pHatY : Ω_m → Fin 2 → ℝ} {pHatAY : Ω_m → 𝒜 → Fin 2 → ℝ}
    {ε η δ E_TV : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hpAY_ge : ∀ ω_m a y, η ≤ pHatAY ω_m a y) (hpAY_le : ∀ ω_m a y, pHatAY ω_m a y ≤ pHatY ω_m y)
    (hpY_ge : ∀ ω_m y, (Fintype.card 𝒜 : ℝ) * η ≤ pHatY ω_m y) (hpY_le : ∀ ω_m y, pHatY ω_m y ≤ 1)
    (hTV : 1 - δ ≤ P_m.real {ω_m | condTVScoreDist P X A (rHat ω_m) r ≤ E_TV}) :
    1 - δ ≤ P_m.real {ω_m |
      sSup ((fun lam : 𝒜 × Fin 2 → ℝ ↦
        |(∫ ω, dualSurrogate (∑ ay : 𝒜 × Fin 2, lam ay *
              geoEmpiricalFeatureKnownA (pHatY ω_m) (fun a y ↦ pHatAY ω_m a y / pHatY ω_m y)
                (A ω) (rHat ω_m (X ω)) ay) (rHat ω_m (X ω)) ∂P) -
            (∫ ω, dualSurrogate (∑ ay : 𝒜 × Fin 2, lam ay *
              geoEmpiricalFeatureKnownA (pHatY ω_m) (fun a y ↦ pHatAY ω_m a y / pHatY ω_m y)
                (A ω) (r (X ω)) ay) (r (X ω)) ∂P)|) '' l1ClosedBall (Real.log 2 / ε)) ≤
        (1 + (1 / η - 1) / ε) * Real.log 2 * E_TV} := by
  have h := lem_dualConsistency3_geo_ball P P_m hX hA hA_pos hr_meas hr_mem hrHat_meas hrHat_mem
    (div_nonneg (Real.log_nonneg one_le_two) hε.le) hη hpAY_ge hpAY_le hpY_ge hpY_le hTV
  have hG : Real.log 2 + Real.log 2 / ε * (1 / η - 1) = (1 + (1 / η - 1) / ε) * Real.log 2 := by
    ring
  simpa only [hG] using h

end Lemma11_DualConsistency3

/-! ### Lemma 12 (`lem:dualConsistency2`): Relative-Chernoff Probability Estimation Error -/
section Lemma12_DualConsistency2

/-- Truncated empirical marginal probability $\hat{p}_A(a) = \max(\tilde{p}_A(a), \eta)$. -/
noncomputable def truncEmpiricalProbA {Ω 𝒜 : Type*} {m : ℕ} (A : Ω → 𝒜) (η : ℝ)
    (ω_m : Fin m → Ω) (a : 𝒜) : ℝ :=
  max (empiricalProb {ω | A ω = a} ω_m) η

/-- Truncated empirical joint probability
$\hat{p}_{A,Y}(a,y) = \max(\tilde{p}_{A,Y}(a,y), \eta)$. -/
noncomputable def truncEmpiricalProbAY {Ω 𝒜 : Type*} {m : ℕ} (A : Ω → 𝒜) (Y : Ω → Fin 2) (η : ℝ)
    (ω_m : Fin m → Ω) (a : 𝒜) (y : Fin 2) : ℝ :=
  max (empiricalProb {ω | A ω = a ∧ Y ω = y} ω_m) η

/-- Truncated empirical label probability
$\hat{p}_Y(y) = \max(\tilde{p}_Y(y), |\mathcal{A}| \eta)$. -/
noncomputable def truncEmpiricalProbY {Ω 𝒜 : Type*} [Fintype 𝒜] {m : ℕ} (Y : Ω → Fin 2) (η : ℝ)
    (ω_m : Fin m → Ω) (y : Fin 2) : ℝ :=
  max (empiricalProb {ω | Y ω = y} ω_m) ((Fintype.card 𝒜 : ℝ) * η)

private lemma empiricalProb_mem_Icc_any {Ω : Type*} {m : ℕ} (E : Set Ω) (ω_m : Fin m → Ω) :
    empiricalProb E ω_m ∈ Icc 0 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [empiricalProb_def]
  · exact empiricalProb_mem_Icc hm E ω_m

lemma truncEmpiricalProbA_mem {Ω 𝒜 : Type*} {m : ℕ} (A : Ω → 𝒜) {η : ℝ} (hη1 : η ≤ 1)
    (ω_m : Fin m → Ω) (a : 𝒜) :
    truncEmpiricalProbA A η ω_m a ∈ Icc η 1 :=
  ⟨le_max_right _ _, max_le (empiricalProb_mem_Icc_any _ ω_m).2 hη1⟩

lemma truncEmpiricalProbAY_ge {Ω 𝒜 : Type*} {m : ℕ} (A : Ω → 𝒜) (Y : Ω → Fin 2) (η : ℝ)
    (ω_m : Fin m → Ω) (a : 𝒜) (y : Fin 2) :
    η ≤ truncEmpiricalProbAY A Y η ω_m a y :=
  le_max_right _ _

lemma truncEmpiricalProbY_ge {Ω 𝒜 : Type*} [Fintype 𝒜] {m : ℕ} (Y : Ω → Fin 2) (η : ℝ)
    (ω_m : Fin m → Ω) (y : Fin 2) :
    (Fintype.card 𝒜 : ℝ) * η ≤ truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m y :=
  le_max_right _ _

lemma truncEmpiricalProbY_le {Ω 𝒜 : Type*} [Fintype 𝒜] {m : ℕ} (Y : Ω → Fin 2) {η : ℝ}
    (hη_card : (Fintype.card 𝒜 : ℝ) * η ≤ 1) (ω_m : Fin m → Ω) (y : Fin 2) :
    truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m y ≤ 1 :=
  max_le (empiricalProb_mem_Icc_any _ ω_m).2 hη_card

lemma truncEmpiricalProbAY_le_Y {Ω 𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜] {m : ℕ} (A : Ω → 𝒜)
    (Y : Ω → Fin 2) {η : ℝ} (hη : 0 ≤ η) (ω_m : Fin m → Ω) (a : 𝒜) (y : Fin 2) :
    truncEmpiricalProbAY A Y η ω_m a y ≤ truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m y := by
  classical
  have h1 : empiricalProb {ω | A ω = a ∧ Y ω = y} ω_m ≤ empiricalProb {ω | Y ω = y} ω_m := by
    rw [empiricalProb_def, empiricalProb_def]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg m))
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hAω : A (ω_m i) = a <;> by_cases hY : Y (ω_m i) = y <;>
      simp [Set.indicator, hAω, hY]
  have h2 : η ≤ (Fintype.card 𝒜 : ℝ) * η := by
    have : (1 : ℝ) ≤ (Fintype.card 𝒜 : ℝ) := by exact_mod_cast Fintype.card_pos (α := 𝒜)
    nlinarith
  exact max_le_max h1 h2

lemma measurable_truncEmpiricalProbA {Ω 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒜]
    [MeasurableSingletonClass 𝒜] {m : ℕ} {A : Ω → 𝒜} (hA : Measurable A) (η : ℝ) (a : 𝒜) :
    Measurable (fun ω_m : Fin m → Ω ↦ truncEmpiricalProbA A η ω_m a) := by
  have hm : Measurable (fun ω_m : Fin m → Ω ↦ empiricalProb {ω | A ω = a} ω_m) := by
    simp_rw [empiricalProb_def]
    refine measurable_const.mul (Finset.measurable_sum (Finset.univ : Finset (Fin m)) fun i _ ↦ ?_)
    exact (measurable_const.indicator (hA (measurableSet_singleton a))).comp (measurable_pi_apply i)
  exact hm.max measurable_const

lemma measurable_truncEmpiricalProbAY {Ω 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒜]
    [MeasurableSingletonClass 𝒜] {m : ℕ} {A : Ω → 𝒜} (hA : Measurable A) {Y : Ω → Fin 2}
    (hY : Measurable Y) (η : ℝ) (a : 𝒜) (y : Fin 2) :
    Measurable (fun ω_m : Fin m → Ω ↦ truncEmpiricalProbAY A Y η ω_m a y) := by
  have hm : Measurable (fun ω_m : Fin m → Ω ↦ empiricalProb {ω | A ω = a ∧ Y ω = y} ω_m) := by
    simp_rw [empiricalProb_def]
    refine measurable_const.mul (Finset.measurable_sum (Finset.univ : Finset (Fin m)) fun i _ ↦ ?_)
    have hE : MeasurableSet {ω | A ω = a ∧ Y ω = y} :=
      (hA (measurableSet_singleton a)).inter (hY (measurableSet_singleton y))
    exact (measurable_const.indicator hE).comp (measurable_pi_apply i)
  exact hm.max measurable_const

lemma measurable_truncEmpiricalProbY {Ω 𝒜 : Type*} [MeasurableSpace Ω] [Fintype 𝒜] {m : ℕ}
    {Y : Ω → Fin 2} (hY : Measurable Y) (η : ℝ) (y : Fin 2) :
    Measurable (fun ω_m : Fin m → Ω ↦ truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m y) := by
  have hm : Measurable (fun ω_m : Fin m → Ω ↦ empiricalProb {ω | Y ω = y} ω_m) := by
    simp_rw [empiricalProb_def]
    refine measurable_const.mul (Finset.measurable_sum (Finset.univ : Finset (Fin m)) fun i _ ↦ ?_)
    exact (measurable_const.indicator (hY (measurableSet_singleton y))).comp (measurable_pi_apply i)
  exact hm.max measurable_const

/-- Deterministic relative-error bound for Lemma 12 (`lem:dualConsistency2`) in the MSP case. -/
theorem abs_integral_mspKnownA_pHat_sub_p_le_rel {Ω 𝒳 𝒜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [Fintype 𝒜] [DecidableEq 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → 𝒳} (hX : Measurable X)
    {A : Ω → 𝒜} (hA : Measurable A) (hA_pos : ∀ a, 0 < P.real {ω | A ω = a})
    {r : 𝒳 → ℝ} (hr_meas : Measurable r) (hr_mem : ∀ x, r x ∈ Icc 0 1)
    {R : ℝ} {lam : 𝒜 → ℝ} (hlam : lam ∈ l1ClosedBall R)
    {pHatA : 𝒜 → ℝ} (hpHatA_pos : ∀ a, 0 < pHatA a) :
    |(∫ ω, dualSurrogate (∑ a : 𝒜, lam a * mspEmpiricalFeatureKnownA pHatA (A ω) a) (r (X ω)) ∂P) -
        (∫ ω, dualSurrogate (∑ a : 𝒜, lam a *
            mspEmpiricalFeatureKnownA (fun a' ↦ P.real {ω | A ω = a'}) (A ω) a) (r (X ω)) ∂P)| ≤
      R * ∑ a : 𝒜, |P.real {ω | A ω = a} / pHatA a - 1| := by
  let pA : 𝒜 → ℝ := fun a ↦ P.real {ω | A ω = a}
  have hint_of : ∀ (q : 𝒜 → ℝ), Integrable (fun ω ↦ dualSurrogate
      (∑ a : 𝒜, lam a * mspEmpiricalFeatureKnownA q (A ω) a) (r (X ω))) P := fun q ↦ by
    set B : ℝ := ∑ a₀ : 𝒜, ∑ a : 𝒜, |lam a * mspEmpiricalFeatureKnownA q a₀ a|
    have hB : ∀ ω,
        |dualSurrogate (∑ a : 𝒜, lam a * mspEmpiricalFeatureKnownA q (A ω) a) (r (X ω))| ≤
        Real.log 2 + B := fun ω ↦
      (abs_dualSurrogate_le _ (hr_mem (X ω))).trans <| add_le_add le_rfl <|
        (Finset.abs_sum_le_sum_abs _ _).trans <|
          Finset.single_le_sum
            (f := fun a₀ : 𝒜 ↦ ∑ a : 𝒜, |lam a * mspEmpiricalFeatureKnownA q a₀ a|)
            (fun a₀ _ ↦ Finset.sum_nonneg fun a _ ↦ abs_nonneg _) (Finset.mem_univ (A ω))
    exact Integrable.of_bound
      (measurable_dualSurrogate_mspKnownA hX hA lam q hr_meas hr_mem).aestronglyMeasurable
      (Real.log 2 + B) (ae_of_all P fun ω ↦ by rw [Real.norm_eq_abs]; exact hB ω)
  rw [← integral_sub (hint_of pHatA) (hint_of pA)]
  have hpt : ∀ ω,
      |dualSurrogate (∑ a : 𝒜, lam a * mspEmpiricalFeatureKnownA pHatA (A ω) a) (r (X ω)) -
        dualSurrogate (∑ a : 𝒜, lam a * mspEmpiricalFeatureKnownA pA (A ω) a) (r (X ω))| ≤
      R * |1 / pHatA (A ω) - 1 / pA (A ω)| := fun ω ↦ by
    refine (abs_dualSurrogate_sub_le _ _ (hr_mem (X ω))).trans ?_
    rw [sum_mul_mspEmpiricalFeatureKnownA pHatA (fun a ↦ (hpHatA_pos a).ne'),
      sum_mul_mspEmpiricalFeatureKnownA pA (fun a ↦ (hA_pos a).ne')]
    have hsimp : (lam (A ω) / pHatA (A ω) - ∑ b : 𝒜, lam b) -
        (lam (A ω) / pA (A ω) - ∑ b : 𝒜, lam b) =
        lam (A ω) * (1 / pHatA (A ω) - 1 / pA (A ω)) := by ring
    rw [hsimp, abs_mul]
    have hlam_le : |lam (A ω)| ≤ R :=
      (Finset.single_le_sum (fun b _ ↦ abs_nonneg (lam b)) (Finset.mem_univ (A ω))).trans
        ((mem_l1ClosedBall_iff R lam).mp hlam)
    exact mul_le_mul_of_nonneg_right hlam_le (abs_nonneg _)
  have hs_meas : ∀ a : 𝒜, MeasurableSet {ω' | A ω' = a} := fun a ↦
    hA (measurableSet_singleton a)
  have hint_rhs : Integrable (fun ω ↦ R * |1 / pHatA (A ω) - 1 / pA (A ω)|) P := by
    have heq : (fun ω ↦ R * |1 / pHatA (A ω) - 1 / pA (A ω)|) =
        fun ω ↦ ∑ a : 𝒜, {ω' | A ω' = a}.indicator (fun _ ↦ R * |1 / pHatA a - 1 / pA a|) ω := by
      ext ω
      rw [Finset.sum_eq_single (A ω)]
      · simp [Set.indicator]
      · intro a _ hne; simp [Set.indicator, hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [heq]
    exact integrable_finsetSum Finset.univ fun a _ ↦ (integrable_const _).indicator (hs_meas a)
  have hint_val : ∫ ω, R * |1 / pHatA (A ω) - 1 / pA (A ω)| ∂P =
      R * ∑ a : 𝒜, |pA a / pHatA a - 1| := by
    rw [integral_const_mul, Finset.mul_sum]
    have heq : (fun ω ↦ |1 / pHatA (A ω) - 1 / pA (A ω)|) =
        fun ω ↦ ∑ a : 𝒜, {ω' | A ω' = a}.indicator (fun _ ↦ |1 / pHatA a - 1 / pA a|) ω := by
      ext ω
      rw [Finset.sum_eq_single (A ω)]
      · simp [Set.indicator]
      · intro a _ hne; simp [Set.indicator, hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [heq, integral_finsetSum Finset.univ fun a _ ↦ (integrable_const _).indicator (hs_meas a),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_indicator_const _ (hs_meas a), smul_eq_mul,
      show P.real {ω' | A ω' = a} = pA a from rfl]
    congr 1
    calc pA a * |1 / pHatA a - 1 / pA a|
        = |pA a| * |1 / pHatA a - 1 / pA a| := by rw [abs_of_pos (hA_pos a)]
      _ = |pA a * (1 / pHatA a - 1 / pA a)| := (abs_mul _ _).symm
      _ = |pA a / pHatA a - 1| := by
          congr 1
          have hpA_ne : pA a ≠ 0 := (hA_pos a).ne'
          have hpH_ne : pHatA a ≠ 0 := (hpHatA_pos a).ne'
          field_simp [hpA_ne, hpH_ne]
  calc |∫ ω, _ ∂P| ≤ ∫ ω, |_| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ ω, R * |1 / pHatA (A ω) - 1 / pA (A ω)| ∂P :=
        integral_mono ((hint_of pHatA).sub (hint_of pA)).abs hint_rhs hpt
    _ = R * ∑ a : 𝒜, |pA a / pHatA a - 1| := hint_val

/-- Bayes' rule identity for `origScore P X Y` restricted to `{A = a}` when `A = attr(X)` a.e. -/
theorem integral_indicator_A_mul_origScore_eq {Ω 𝒳 𝒜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [DecidableEq 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → 𝒳} (hX : Measurable X)
    {Y : Ω → Fin 2} (hY : Measurable Y) {A : Ω → 𝒜} (hA : Measurable A)
    {attr : 𝒳 → 𝒜} (hattr : Measurable attr) (hA_eq : (fun ω ↦ attr (X ω)) =ᵐ[P] A)
    (a : 𝒜) (y : Fin 2) :
    ∫ ω, (if A ω = a then (1 : ℝ) else 0) *
        (if y = 1 then origScore P X Y (X ω) else 1 - origScore P X Y (X ω)) ∂P =
      P.real {ω | A ω = a ∧ Y ω = y} := by
  have hAa_meas : MeasurableSet {ω | A ω = a} := hA (measurableSet_singleton a)
  have hE1 : MeasurableSet {ω | Y ω = (1 : Fin 2)} := hY (measurableSet_singleton 1)
  have hcase1 : ∫ ω, (if A ω = a then (1 : ℝ) else 0) * origScore P X Y (X ω) ∂P =
      P.real {ω | A ω = a ∧ Y ω = (1 : Fin 2)} := by
    have h1 := integral_mul_condProbEventFun_eq_setIntegral P hX hE1
      (g := fun x ↦ if attr x = a then (1 : ℝ) else 0)
      (Measurable.ite (hattr (measurableSet_singleton a)) measurable_const measurable_const)
      ⟨1, fun x ↦ by by_cases hx : attr x = a <;> simp [hx]⟩
    simp only [← origScore_def] at h1
    have h1_ae : ∫ ω, (if A ω = a then (1 : ℝ) else 0) * origScore P X Y (X ω) ∂P =
        ∫ ω, (if attr (X ω) = a then (1 : ℝ) else 0) * origScore P X Y (X ω) ∂P :=
      integral_congr_ae (hA_eq.mono fun ω hω ↦ by
        have hω' : attr (X ω) = A ω := hω
        dsimp only; rw [hω'])
    rw [h1_ae, h1]
    have hae : (fun ω ↦ if attr (X ω) = a then (1 : ℝ) else 0) =ᵐ[
        P.restrict {ω | Y ω = (1 : Fin 2)}]
        fun ω ↦ if A ω = a then (1 : ℝ) else 0 :=
      ae_restrict_of_ae (hA_eq.mono fun ω hω ↦ by
        have hω' : attr (X ω) = A ω := hω
        dsimp only; rw [hω'])
    rw [integral_congr_ae hae, ← integral_indicator hE1]
    have hind : {ω | Y ω = (1 : Fin 2)}.indicator (fun ω ↦ if A ω = a then (1 : ℝ) else 0) =
        {ω | A ω = a ∧ Y ω = (1 : Fin 2)}.indicator (1 : Ω → ℝ) := by
      ext ω; by_cases hAω : A ω = a <;> by_cases hYω : Y ω = 1 <;> simp [Set.indicator, hAω, hYω]
    rw [hind, show {ω | A ω = a ∧ Y ω = (1 : Fin 2)} =
        ({ω | A ω = a} ∩ {ω | Y ω = (1 : Fin 2)}) from rfl,
      integral_indicator_one (hAa_meas.inter hE1)]
  fin_cases y
  · simp only [Fin.zero_eta, Fin.isValue, zero_ne_one, ↓reduceIte]
    have hint_A : Integrable (fun ω ↦ if A ω = a then (1 : ℝ) else 0) P :=
      ((integrable_const (1 : ℝ)).indicator hAa_meas).congr
        (ae_of_all P fun ω ↦ by by_cases h : A ω = a <;> simp [Set.indicator, h])
    have hint_Ar : Integrable (fun ω ↦ (if A ω = a then (1 : ℝ) else 0) *
        origScore P X Y (X ω)) P :=
      Integrable.of_bound
        ((Measurable.ite hAa_meas measurable_const measurable_const).mul
          ((origScore_measurable P X Y).comp hX)).aestronglyMeasurable 1
        (ae_of_all P fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          have hr := origScore_mem_Icc P X Y (X ω)
          by_cases h : A ω = a
          · simp only [h, ↓reduceIte, abs_one, one_mul, abs_of_nonneg hr.1]; exact hr.2
          · simp [h])
    have heq : (fun ω ↦ (if A ω = a then (1 : ℝ) else 0) * (1 - origScore P X Y (X ω))) =
        fun ω ↦ (if A ω = a then (1 : ℝ) else 0) -
          (if A ω = a then (1 : ℝ) else 0) * origScore P X Y (X ω) := by
      ext ω; ring
    have hintA_val : ∫ ω, (if A ω = a then (1 : ℝ) else 0) ∂P = P.real {ω | A ω = a} := by
      have : (fun ω ↦ if A ω = a then (1 : ℝ) else 0) =
          {ω | A ω = a}.indicator (1 : Ω → ℝ) := by
        ext ω; by_cases h : A ω = a <;> simp [Set.indicator, h]
      rw [this, integral_indicator_one hAa_meas]
    rw [heq, integral_sub hint_A hint_Ar, hintA_val, hcase1]
    have hdisj : Disjoint {ω | A ω = a ∧ Y ω = (0 : Fin 2)} {ω | A ω = a ∧ Y ω = (1 : Fin 2)} :=
      Set.disjoint_left.mpr fun ω h0 h1 ↦ by have := h0.2.symm.trans h1.2; simp at this
    have hunion : {ω | A ω = a} =
        {ω | A ω = a ∧ Y ω = (0 : Fin 2)} ∪ {ω | A ω = a ∧ Y ω = (1 : Fin 2)} := by
      ext ω; simp only [Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · intro hAω
        rcases Y ω with ⟨val, hlt⟩
        interval_cases val
        · exact Or.inl ⟨hAω, Fin.ext rfl⟩
        · exact Or.inr ⟨hAω, Fin.ext rfl⟩
      · rintro (h | h) <;> exact h.1
    rw [hunion, measureReal_union hdisj (hAa_meas.inter hE1)]
    ring
  · simpa using hcase1

/-- Deterministic relative-error bound for Lemma 12 (`lem:dualConsistency2`) in the GEO case. -/
theorem abs_integral_geoKnownA_pHat_sub_p_le_rel {Ω 𝒳 𝒜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [Fintype 𝒜] [DecidableEq 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → 𝒳} (hX : Measurable X)
    {Y : Ω → Fin 2} (hY : Measurable Y) {A : Ω → 𝒜} (hA : Measurable A)
    {attr : 𝒳 → 𝒜} (hattr : Measurable attr) (hA_eq : (fun ω ↦ attr (X ω)) =ᵐ[P] A)
    (hAY_pos : ∀ a y, 0 < P.real {ω | A ω = a ∧ Y ω = y})
    {R : ℝ} {lam : 𝒜 × Fin 2 → ℝ} (hlam : lam ∈ l1ClosedBall R)
    {pHatY : Fin 2 → ℝ} {pHatAY : 𝒜 → Fin 2 → ℝ}
    (hpHatY_pos : ∀ y, 0 < pHatY y) (hpHatAY_pos : ∀ a y, 0 < pHatAY a y) :
    |(∫ ω, dualSurrogate (∑ ay : 𝒜 × Fin 2, lam ay *
            geoEmpiricalFeatureKnownA pHatY (fun a y ↦ pHatAY a y / pHatY y)
              (A ω) (origScore P X Y (X ω)) ay) (origScore P X Y (X ω)) ∂P) -
        (∫ ω, dualSurrogate (∑ ay : 𝒜 × Fin 2, lam ay *
            geoEmpiricalFeatureKnownA (fun y ↦ P.real {ω | Y ω = y}) (condProbAGivenY P Y A)
              (A ω) (origScore P X Y (X ω)) ay) (origScore P X Y (X ω)) ∂P)| ≤
      R * ((∑ y : Fin 2, ∑ a : 𝒜, |P.real {ω | A ω = a ∧ Y ω = y} / pHatAY a y - 1|) +
        ∑ y : Fin 2, |P.real {ω | Y ω = y} / pHatY y - 1|) := by
  let pY : Fin 2 → ℝ := fun y ↦ P.real {ω | Y ω = y}
  let pAY : 𝒜 → Fin 2 → ℝ := fun a y ↦ P.real {ω | A ω = a ∧ Y ω = y}
  have hY_pos : ∀ y : Fin 2, 0 < pY y := fun y ↦ by
    obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
    exact (hAY_pos (A ω₀) y).trans_le (measureReal_mono fun _ h ↦ h.2)
  have hcond_eq : ∀ a y, condProbAGivenY P Y A a y = pAY a y / pY y := fun a y ↦ by
    rw [condProbAGivenY_def]
  have hr_meas : Measurable (origScore P X Y) := origScore_measurable P X Y
  have hr_mem : ∀ x, origScore P X Y x ∈ Icc 0 1 := origScore_mem_Icc P X Y
  have hint_of : ∀ (qY : Fin 2 → ℝ) (qAY : 𝒜 → Fin 2 → ℝ),
      (∀ y, 0 < qY y) → (∀ a y, 0 < qAY a y) →
      Integrable (fun ω ↦ dualSurrogate (∑ ay : 𝒜 × Fin 2, lam ay *
        geoEmpiricalFeatureKnownA qY (fun a y ↦ qAY a y / qY y)
          (A ω) (origScore P X Y (X ω)) ay) (origScore P X Y (X ω))) P := fun qY qAY hqY hqAY ↦ by
    let c : 𝒜 → Fin 2 → ℝ := fun a y ↦
      lam (a, y) / qAY a y - (∑ b : 𝒜, lam (b, y)) / qY y
    have hmu : ∀ ω, ∑ ay : 𝒜 × Fin 2, lam ay *
          geoEmpiricalFeatureKnownA qY (fun a y ↦ qAY a y / qY y)
            (A ω) (origScore P X Y (X ω)) ay =
        (1 - origScore P X Y (X ω)) * c (A ω) 0 + origScore P X Y (X ω) * c (A ω) 1 := fun ω ↦ by
      rw [sum_mul_geoEmpiricalFeatureKnownA qY (fun a y ↦ qAY a y / qY y)
        (fun y ↦ (hqY y).ne') (fun a y ↦ div_ne_zero (hqAY a y).ne' (hqY y).ne'), Fin.sum_univ_two]
      simp only [Fin.isValue, zero_ne_one, ↓reduceIte, c]
      have := (hqY 0).ne'; have := (hqY 1).ne'
      have := (hqAY (A ω) 0).ne'; have := (hqAY (A ω) 1).ne'
      field_simp
    have heq : (fun ω ↦ dualSurrogate (∑ ay : 𝒜 × Fin 2, lam ay *
          geoEmpiricalFeatureKnownA qY (fun a y ↦ qAY a y / qY y)
            (A ω) (origScore P X Y (X ω)) ay) (origScore P X Y (X ω))) =
        fun ω ↦ ∑ a₀ : 𝒜, (if A ω = a₀ then (1 : ℝ) else 0) *
          dualSurrogate ((1 - clamp01 (origScore P X Y (X ω))) * c a₀ 0 +
            clamp01 (origScore P X Y (X ω)) * c a₀ 1) (clamp01 (origScore P X Y (X ω))) := by
      ext ω; rw [hmu, Finset.sum_eq_single (A ω)]
      · simp [clamp01_eq_self (hr_mem (X ω))]
      · intro a₀ _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hmeas : Measurable (fun ω ↦ dualSurrogate (∑ ay : 𝒜 × Fin 2, lam ay *
        geoEmpiricalFeatureKnownA qY (fun a y ↦ qAY a y / qY y)
          (A ω) (origScore P X Y (X ω)) ay) (origScore P X Y (X ω))) := by
      rw [heq]
      refine Finset.measurable_sum Finset.univ fun a₀ _ ↦ Measurable.mul ?_ ?_
      · exact Measurable.ite (hA (measurableSet_singleton a₀)) measurable_const measurable_const
      · have hcont : Continuous (fun rVal : ℝ ↦
            dualSurrogate ((1 - clamp01 rVal) * c a₀ 0 + clamp01 rVal * c a₀ 1) (clamp01 rVal)) :=
          continuousOn_dualSurrogate.comp_continuous
            ((((continuous_const.sub continuous_clamp01).mul continuous_const).add
              (continuous_clamp01.mul continuous_const)).prodMk continuous_clamp01)
            fun rVal ↦ ⟨trivial, clamp01_mem_Icc rVal⟩
        exact hcont.measurable.comp (hr_meas.comp hX)
    set M : ℝ := ∑ a₀ : 𝒜, (|c a₀ 0| + |c a₀ 1|)
    refine Integrable.of_bound hmeas.aestronglyMeasurable (Real.log 2 + M) (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_eq_abs, hmu]
    refine (abs_dualSurrogate_le _ (hr_mem (X ω))).trans (add_le_add le_rfl ?_)
    have hr01 := hr_mem (X ω)
    have h1 : |(1 - origScore P X Y (X ω)) * c (A ω) 0 + origScore P X Y (X ω) * c (A ω) 1| ≤
        |c (A ω) 0| + |c (A ω) 1| := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hr01.2)]
        exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [hr01.1])
      · rw [abs_mul, abs_of_nonneg hr01.1]
        exact mul_le_of_le_one_left (abs_nonneg _) hr01.2
    exact h1.trans (Finset.single_le_sum
      (f := fun a₀ : 𝒜 ↦ |c a₀ 0| + |c a₀ 1|)
      (fun a₀ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _))
      (Finset.mem_univ (A ω)))
  have hint1 := hint_of pHatY pHatAY hpHatY_pos hpHatAY_pos
  have hint2 := hint_of pY pAY hY_pos hAY_pos
  have hcond_fun : condProbAGivenY P Y A = fun a y ↦ pAY a y / pY y := by
    funext a y; rw [condProbAGivenY_def]
  rw [hcond_fun, ← integral_sub hint1 hint2]
  let w : Fin 2 → ℝ → ℝ := fun y rVal ↦ if y = 1 then rVal else 1 - rVal
  have hw_nn : ∀ y x, 0 ≤ w y (origScore P X Y x) := fun y x ↦ by
    dsimp only [w]; split_ifs <;> linarith [(hr_mem x).1, (hr_mem x).2]
  have hlam_sum_le : ∀ y : Fin 2, ∑ b : 𝒜, |lam (b, y)| ≤ R := fun y ↦ by
    have h1 : ∑ b : 𝒜, |lam (b, y)| ≤ ∑ ay : 𝒜 × Fin 2, |lam ay| := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      exact Finset.single_le_sum (fun y' _ ↦ Finset.sum_nonneg fun b _ ↦ abs_nonneg (lam (b, y')))
        (Finset.mem_univ y)
    exact h1.trans ((mem_l1ClosedBall_iff R lam).mp hlam)
  have hpt : ∀ ω, |dualSurrogate (∑ ay : 𝒜 × Fin 2, lam ay *
          geoEmpiricalFeatureKnownA pHatY (fun a y ↦ pHatAY a y / pHatY y)
            (A ω) (origScore P X Y (X ω)) ay) (origScore P X Y (X ω)) -
        dualSurrogate (∑ ay : 𝒜 × Fin 2, lam ay *
          geoEmpiricalFeatureKnownA pY (fun a y ↦ pAY a y / pY y)
            (A ω) (origScore P X Y (X ω)) ay) (origScore P X Y (X ω))| ≤
      R * ∑ y : Fin 2, w y (origScore P X Y (X ω)) *
        (|1 / pHatAY (A ω) y - 1 / pAY (A ω) y| + |1 / pHatY y - 1 / pY y|) := fun ω ↦ by
    refine (abs_dualSurrogate_sub_le _ _ (hr_mem (X ω))).trans ?_
    rw [sum_mul_geoEmpiricalFeatureKnownA pHatY (fun a y ↦ pHatAY a y / pHatY y)
        (fun y ↦ (hpHatY_pos y).ne')
        (fun a y ↦ div_ne_zero (hpHatAY_pos a y).ne' (hpHatY_pos y).ne'),
      sum_mul_geoEmpiricalFeatureKnownA pY (fun a y ↦ pAY a y / pY y)
        (fun y ↦ (hY_pos y).ne') (fun a y ↦ div_ne_zero (hAY_pos a y).ne' (hY_pos y).ne'),
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ ↦ ?_)
    have hdiff : w y (origScore P X Y (X ω)) / pHatY y *
          (lam (A ω, y) / (pHatAY (A ω) y / pHatY y) - ∑ b : 𝒜, lam (b, y)) -
        w y (origScore P X Y (X ω)) / pY y *
          (lam (A ω, y) / (pAY (A ω) y / pY y) - ∑ b : 𝒜, lam (b, y)) =
        w y (origScore P X Y (X ω)) *
          (lam (A ω, y) * (1 / pHatAY (A ω) y - 1 / pAY (A ω) y) -
            (∑ b : 𝒜, lam (b, y)) * (1 / pHatY y - 1 / pY y)) := by
      have := (hpHatY_pos y).ne'; have := (hpHatAY_pos (A ω) y).ne'
      have := (hY_pos y).ne'; have := (hAY_pos (A ω) y).ne'
      field_simp; ring
    have hterm_eq : (if y = 1 then origScore P X Y (X ω) else 1 - origScore P X Y (X ω)) =
        w y (origScore P X Y (X ω)) := rfl
    rw [hterm_eq, hdiff, abs_mul, abs_of_nonneg (hw_nn y (X ω)), mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (hw_nn y (X ω))
    have hlam_a : |lam (A ω, y)| ≤ R :=
      (Finset.single_le_sum (fun b _ ↦ abs_nonneg (lam (b, y))) (Finset.mem_univ (A ω))).trans
        (hlam_sum_le y)
    have hlam_s : |∑ b : 𝒜, lam (b, y)| ≤ R :=
      (Finset.abs_sum_le_sum_abs _ _).trans (hlam_sum_le y)
    have htri := abs_sub (lam (A ω, y) * (1 / pHatAY (A ω) y - 1 / pAY (A ω) y))
      ((∑ b : 𝒜, lam (b, y)) * (1 / pHatY y - 1 / pY y))
    rw [abs_mul, abs_mul] at htri
    exact htri.trans (by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right hlam_a (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hlam_s (abs_nonneg _)))
  have hw_int : ∀ (a : 𝒜) (y : Fin 2),
      Integrable (fun ω ↦ (if A ω = a then (1 : ℝ) else 0) * w y (origScore P X Y (X ω))) P :=
    fun a y ↦ Integrable.of_bound
      ((Measurable.ite (hA (measurableSet_singleton a)) measurable_const measurable_const).mul
        (by
          dsimp only [w]
          split_ifs
          · exact hr_meas.comp hX
          · exact measurable_const.sub (hr_meas.comp hX))).aestronglyMeasurable
      1 (ae_of_all P fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn y (X ω))]
        have hw1 : w y (origScore P X Y (X ω)) ≤ 1 := by
          dsimp only [w]; split_ifs <;> linarith [(hr_mem (X ω)).1, (hr_mem (X ω)).2]
        by_cases h : A ω = a <;> simp [h, hw1])
  have hrhs_eq : (fun ω ↦ R * ∑ y : Fin 2, w y (origScore P X Y (X ω)) *
        (|1 / pHatAY (A ω) y - 1 / pAY (A ω) y| + |1 / pHatY y - 1 / pY y|)) =
      fun ω ↦ R * (∑ y : Fin 2, ∑ a : 𝒜,
        ((if A ω = a then (1 : ℝ) else 0) * w y (origScore P X Y (X ω))) *
          (|1 / pHatAY a y - 1 / pAY a y| + |1 / pHatY y - 1 / pY y|)) := by
    ext ω; congr 1
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.sum_eq_single (A ω)]
    · simp
    · intro a _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hint_rhs : Integrable (fun ω ↦ R * ∑ y : Fin 2, w y (origScore P X Y (X ω)) *
      (|1 / pHatAY (A ω) y - 1 / pAY (A ω) y| + |1 / pHatY y - 1 / pY y|)) P := by
    rw [hrhs_eq]
    exact (integrable_finsetSum Finset.univ fun y _ ↦
      integrable_finsetSum Finset.univ fun a _ ↦ (hw_int a y).mul_const _).const_mul R
  have hint_val : ∫ ω, R * ∑ y : Fin 2, w y (origScore P X Y (X ω)) *
        (|1 / pHatAY (A ω) y - 1 / pAY (A ω) y| + |1 / pHatY y - 1 / pY y|) ∂P =
      R * ((∑ y : Fin 2, ∑ a : 𝒜, |pAY a y / pHatAY a y - 1|) +
        ∑ y : Fin 2, |pY y / pHatY y - 1|) := by
    rw [hrhs_eq, integral_const_mul, integral_finsetSum _ fun y _ ↦
      integrable_finsetSum _ fun a _ ↦ (hw_int a y).mul_const _]
    congr 1
    have hinner : ∀ y : Fin 2,
        ∫ ω, ∑ a : 𝒜, ((if A ω = a then (1 : ℝ) else 0) * w y (origScore P X Y (X ω))) *
            (|1 / pHatAY a y - 1 / pAY a y| + |1 / pHatY y - 1 / pY y|) ∂P =
        (∑ a : 𝒜, |pAY a y / pHatAY a y - 1|) + |pY y / pHatY y - 1| := fun y ↦ by
      rw [integral_finsetSum _ fun a _ ↦ (hw_int a y).mul_const _]
      dsimp only [w]
      simp_rw [integral_mul_const, integral_indicator_A_mul_origScore_eq P hX hY hA hattr hA_eq _ y,
        mul_add, Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun a _ ↦ ?_
        calc P.real {ω | A ω = a ∧ Y ω = y} * |1 / pHatAY a y - 1 / pAY a y|
            = |pAY a y| * |1 / pHatAY a y - 1 / pAY a y| := by
              rw [show P.real {ω | A ω = a ∧ Y ω = y} = pAY a y from rfl,
                abs_of_pos (hAY_pos a y)]
          _ = |pAY a y * (1 / pHatAY a y - 1 / pAY a y)| := (abs_mul _ _).symm
          _ = |pAY a y / pHatAY a y - 1| := by
              congr 1
              have h1 : pAY a y ≠ 0 := (hAY_pos a y).ne'
              have h2 : pHatAY a y ≠ 0 := (hpHatAY_pos a y).ne'
              field_simp [h1, h2]
      · rw [← Finset.sum_mul]
        have hsum_AY : ∑ a : 𝒜, P.real {ω | A ω = a ∧ Y ω = y} = pY y := by
          have hs_meas : ∀ a : 𝒜, MeasurableSet {ω | A ω = a ∧ Y ω = y} := fun a ↦
            (hA (measurableSet_singleton a)).inter (hY (measurableSet_singleton y))
          have hs_disj : Pairwise fun a₁ a₂ : 𝒜 ↦
              Disjoint {ω | A ω = a₁ ∧ Y ω = y} {ω | A ω = a₂ ∧ Y ω = y} :=
            fun a₁ a₂ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.1.symm.trans h2.1)
          have hun : (⋃ a : 𝒜, {ω | A ω = a ∧ Y ω = y}) = {ω | Y ω = y} := by
            ext ω
            exact ⟨fun h ↦ by rcases Set.mem_iUnion.mp h with ⟨_, ha⟩; exact ha.2,
              fun h ↦ Set.mem_iUnion.mpr ⟨A ω, ⟨rfl, h⟩⟩⟩
          rw [show pY y = P.real {ω | Y ω = y} from rfl, ← hun,
            measureReal_iUnion_fintype hs_disj hs_meas]
        rw [hsum_AY]
        calc pY y * |1 / pHatY y - 1 / pY y|
            = |pY y| * |1 / pHatY y - 1 / pY y| := by rw [abs_of_pos (hY_pos y)]
          _ = |pY y * (1 / pHatY y - 1 / pY y)| := (abs_mul _ _).symm
          _ = |pY y / pHatY y - 1| := by
              congr 1
              have h1 : pY y ≠ 0 := (hY_pos y).ne'
              have h2 : pHatY y ≠ 0 := (hpHatY_pos y).ne'
              field_simp [h1, h2]
    simp_rw [hinner, Finset.sum_add_distrib]
  calc |∫ ω, _ ∂P| ≤ ∫ ω, |_| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ ω, R * ∑ y : Fin 2, w y (origScore P X Y (X ω)) *
          (|1 / pHatAY (A ω) y - 1 / pAY (A ω) y| + |1 / pHatY y - 1 / pY y|) ∂P :=
        integral_mono (hint1.sub hint2).abs hint_rhs hpt
    _ = R * ((∑ y : Fin 2, ∑ a : 𝒜, |pAY a y / pHatAY a y - 1|) +
          ∑ y : Fin 2, |pY y / pHatY y - 1|) := hint_val

/-- Simultaneous relative Chernoff bound for all $L = |\mathcal{A}|$ group probabilities
`truncEmpiricalProbA`, returning a measurable event of probability at least $1 - \delta$. -/
theorem lem_chernoffRel_msp_all {Ω 𝒜 : Type*} [MeasurableSpace Ω] [Fintype 𝒜] [Nonempty 𝒜]
    [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsProbabilityMeasure P] {A : Ω → 𝒜} (hA : Measurable A)
    {m : ℕ} {η δ : ℝ} (hη : 0 < η) (hA_ge : ∀ a : 𝒜, η ≤ P.real {ω | A ω = a})
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hm : (2 / η) * Real.log (2 * (Fintype.card 𝒜 : ℝ) / δ) < (m : ℝ)) :
    MeasurableSet {ω_m : Fin m → Ω | ∀ a : 𝒜,
      |P.real {ω | A ω = a} / truncEmpiricalProbA A η ω_m a - 1| ≤
        √(2 * Real.log (2 * (Fintype.card 𝒜 : ℝ) / δ)) /
          (√((m : ℝ) * P.real {ω | A ω = a}) -
            √(2 * Real.log (2 * (Fintype.card 𝒜 : ℝ) / δ)))} ∧
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ P).real {ω_m : Fin m → Ω | ∀ a : 𝒜,
      |P.real {ω | A ω = a} / truncEmpiricalProbA A η ω_m a - 1| ≤
        √(2 * Real.log (2 * (Fintype.card 𝒜 : ℝ) / δ)) /
          (√((m : ℝ) * P.real {ω | A ω = a}) -
            √(2 * Real.log (2 * (Fintype.card 𝒜 : ℝ) / δ)))} := by
  let Pm : Measure (Fin m → Ω) := Measure.pi fun _ : Fin m ↦ P
  set L : ℝ := (Fintype.card 𝒜 : ℝ)
  have hL_pos : 0 < L := Nat.cast_pos.mpr Fintype.card_pos
  have hL_ge1 : (1 : ℝ) ≤ L := by dsimp [L]; exact_mod_cast Fintype.card_pos (α := 𝒜)
  set δ' : ℝ := δ / L
  have hδ'_pos : 0 < δ' := div_pos hδ hL_pos
  have hδ'_le1 : δ' ≤ 1 := (div_le_one hL_pos).mpr (hδ1.trans hL_ge1)
  have h2div : 2 / δ' = 2 * L / δ := by dsimp [δ']; field_simp [hδ.ne', hL_pos.ne']
  have hm_a : ∀ a : 𝒜, 2 * Real.log (2 / δ') < (m : ℝ) * P.real {ω | A ω = a} := fun a ↦ by
    rw [h2div]
    have h1 : 2 * Real.log (2 * L / δ) < (m : ℝ) * η := by
      have := mul_lt_mul_of_pos_right hm hη
      have hsimp : (2 / η) * Real.log (2 * L / δ) * η = 2 * Real.log (2 * L / δ) := by
        field_simp [hη.ne']
      linarith
    exact h1.trans_le (mul_le_mul_of_nonneg_left (hA_ge a) (Nat.cast_nonneg m))
  let E : 𝒜 → Set (Fin m → Ω) := fun a ↦
    {ω_m | |P.real {ω | A ω = a} / truncEmpiricalProbA A η ω_m a - 1| ≤
      √(2 * Real.log (2 * L / δ)) /
        (√((m : ℝ) * P.real {ω | A ω = a}) - √(2 * Real.log (2 * L / δ)))}
  have hE_meas : ∀ a : 𝒜, MeasurableSet (E a) := fun a ↦
    measurableSet_le (continuous_abs.measurable.comp
      ((measurable_const.div (measurable_truncEmpiricalProbA hA η a)).sub measurable_const))
      measurable_const
  have hE : ∀ a : 𝒜, 1 - δ' ≤ Pm.real (E a) := fun a ↦ by
    have hAa : MeasurableSet {ω | A ω = a} := hA (measurableSet_singleton a)
    have h := lem_chernoffRel_trunc P hAa hδ'_pos hδ'_le1 hη (hA_ge a) (hm_a a)
    simpa only [E, truncEmpiricalProbA, h2div] using h
  have hinter := measureReal_iInter_ge_one_sub_sum Pm E (fun _ ↦ δ') hE_meas hE
  have hsum_δ : ∑ _a : 𝒜, δ' = δ := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, δ']
    exact mul_div_cancel₀ δ hL_pos.ne'
  have hset_eq : {ω_m : Fin m → Ω | ∀ a : 𝒜,
      |P.real {ω | A ω = a} / truncEmpiricalProbA A η ω_m a - 1| ≤
        √(2 * Real.log (2 * L / δ)) /
          (√((m : ℝ) * P.real {ω | A ω = a}) - √(2 * Real.log (2 * L / δ)))} =
      ⋂ a : 𝒜, E a := by ext ω_m; simp [E]
  rw [hset_eq]
  exact ⟨MeasurableSet.iInter hE_meas, by simpa only [hsum_δ] using hinter⟩

/-- Lemma 12 (`lem:dualConsistency2`) for MSP over an arbitrary `l1ClosedBall R`. -/
theorem lem_dualConsistency2_msp_ball {Ω 𝒳 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [Fintype 𝒜] [Nonempty 𝒜] [DecidableEq 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → 𝒳} (hX : Measurable X)
    {A : Ω → 𝒜} (hA : Measurable A) {r : 𝒳 → ℝ} (hr_meas : Measurable r)
    (hr_mem : ∀ x, r x ∈ Icc 0 1) {m : ℕ} {R η δ : ℝ} (hR : 0 ≤ R) (hη : 0 < η)
    (hA_ge : ∀ a : 𝒜, η ≤ P.real {ω | A ω = a}) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hm : (2 / η) * Real.log (2 * (Fintype.card 𝒜 : ℝ) / δ) < (m : ℝ)) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ P).real {ω_m : Fin m → Ω |
      sSup ((fun lam : 𝒜 → ℝ ↦
        |(∫ ω, dualSurrogate (∑ a : 𝒜, lam a *
              mspEmpiricalFeatureKnownA (truncEmpiricalProbA A η ω_m) (A ω) a) (r (X ω)) ∂P) -
            (∫ ω, dualSurrogate (∑ a : 𝒜, lam a *
              mspEmpiricalFeatureKnownA (fun a' ↦ P.real {ω | A ω = a'}) (A ω) a) (r (X ω)) ∂P)|)
        '' l1ClosedBall R) ≤
        R * ∑ a : 𝒜, √(2 * Real.log (2 * (Fintype.card 𝒜 : ℝ) / δ)) /
          (√((m : ℝ) * P.real {ω | A ω = a}) -
            √(2 * Real.log (2 * (Fintype.card 𝒜 : ℝ) / δ)))} := by
  have hA_pos : ∀ a, 0 < P.real {ω | A ω = a} := fun a ↦ hη.trans_le (hA_ge a)
  refine (lem_chernoffRel_msp_all P hA hη hA_ge hδ hδ1 hm).2.trans (measureReal_mono fun ω_m h ↦ ?_)
  simp only [Set.mem_ofPred_eq] at h ⊢
  refine csSup_le (⟨_, ⟨0, zero_mem_l1ClosedBall hR, rfl⟩⟩) ?_
  rintro _ ⟨lam, hlam, rfl⟩
  have hdet := abs_integral_mspKnownA_pHat_sub_p_le_rel P hX hA hA_pos hr_meas hr_mem hlam
    (pHatA := truncEmpiricalProbA A η ω_m) (fun a ↦ hη.trans_le (le_max_right _ _))
  exact hdet.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ h a) hR)

/-- Lemma 12 (`lem:dualConsistency2`, `20-1143.tex:774-779`) for MSP over `Λ₀`. -/
theorem lem_dualConsistency2_msp {Ω 𝒳 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [Fintype 𝒜] [Nonempty 𝒜] [DecidableEq 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → 𝒳} (hX : Measurable X)
    {A : Ω → 𝒜} (hA : Measurable A) {r : 𝒳 → ℝ} (hr_meas : Measurable r)
    (hr_mem : ∀ x, r x ∈ Icc 0 1) {m : ℕ} {ε η δ : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hA_ge : ∀ a : 𝒜, η ≤ P.real {ω | A ω = a}) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hm : (2 / η) * Real.log (2 * (Fintype.card 𝒜 : ℝ) / δ) < (m : ℝ)) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ P).real {ω_m : Fin m → Ω |
      sSup ((fun lam : 𝒜 → ℝ ↦
        |(∫ ω, dualSurrogate (∑ a : 𝒜, lam a *
              mspEmpiricalFeatureKnownA (truncEmpiricalProbA A η ω_m) (A ω) a) (r (X ω)) ∂P) -
            (∫ ω, dualSurrogate (∑ a : 𝒜, lam a *
              mspEmpiricalFeatureKnownA (fun a' ↦ P.real {ω | A ω = a'}) (A ω) a) (r (X ω)) ∂P)|)
        '' l1ClosedBall (Real.log 2 / ε)) ≤
        (Real.log 2 / ε) * ∑ a : 𝒜, √(2 * Real.log (2 * (Fintype.card 𝒜 : ℝ) / δ)) /
          (√((m : ℝ) * P.real {ω | A ω = a}) -
            √(2 * Real.log (2 * (Fintype.card 𝒜 : ℝ) / δ)))} :=
  lem_dualConsistency2_msp_ball P hX hA hr_meas hr_mem
    (div_nonneg (Real.log_nonneg one_le_two) hε.le) hη hA_ge hδ hδ1 hm

/-- Simultaneous relative Chernoff bound for all $L + 2$ GEO probabilities (`truncEmpiricalProbAY`
and `truncEmpiricalProbY`), returning a measurable event of probability at least $1 - \delta$. -/
theorem lem_chernoffRel_geo_all {Ω 𝒜 : Type*} [MeasurableSpace Ω] [Fintype 𝒜] [Nonempty 𝒜]
    [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsProbabilityMeasure P] {Y : Ω → Fin 2} (hY : Measurable Y)
    {A : Ω → 𝒜} (hA : Measurable A) {m : ℕ} {η δ : ℝ} (hη : 0 < η)
    (hAY_ge : ∀ a y, η ≤ P.real {ω | A ω = a ∧ Y ω = y}) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hm : (2 / η) * Real.log (2 * ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) / δ) < (m : ℝ)) :
    MeasurableSet {ω_m : Fin m → Ω |
      (∀ a : 𝒜, ∀ y : Fin 2,
        |P.real {ω | A ω = a ∧ Y ω = y} / truncEmpiricalProbAY A Y η ω_m a y - 1| ≤
        √(2 * Real.log (2 * ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) / δ)) /
          (√((m : ℝ) * P.real {ω | A ω = a ∧ Y ω = y}) -
            √(2 * Real.log (2 * ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) / δ)))) ∧
      (∀ y : Fin 2, |P.real {ω | Y ω = y} / truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m y - 1| ≤
        √(2 * Real.log (2 * ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) / δ)) /
          (√((m : ℝ) * P.real {ω | Y ω = y}) -
            √(2 * Real.log (2 * ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) / δ))))} ∧
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ P).real {ω_m : Fin m → Ω |
      (∀ a : 𝒜, ∀ y : Fin 2,
        |P.real {ω | A ω = a ∧ Y ω = y} / truncEmpiricalProbAY A Y η ω_m a y - 1| ≤
        √(2 * Real.log (2 * ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) / δ)) /
          (√((m : ℝ) * P.real {ω | A ω = a ∧ Y ω = y}) -
            √(2 * Real.log (2 * ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) / δ)))) ∧
      (∀ y : Fin 2, |P.real {ω | Y ω = y} / truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m y - 1| ≤
        √(2 * Real.log (2 * ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) / δ)) /
          (√((m : ℝ) * P.real {ω | Y ω = y}) -
            √(2 * Real.log (2 * ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) / δ))))} := by
  let Pm : Measure (Fin m → Ω) := Measure.pi fun _ : Fin m ↦ P
  set L2 : ℝ := (Fintype.card (𝒜 × Fin 2) : ℝ) + 2
  have hL2_pos : 0 < L2 := by positivity
  have hL2_ge1 : 1 ≤ L2 := by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (𝒜 × Fin 2))]
  set δ' : ℝ := δ / L2
  have hδ'_pos : 0 < δ' := div_pos hδ hL2_pos
  have hδ'_le1 : δ' ≤ 1 := (div_le_one hL2_pos).mpr (hδ1.trans hL2_ge1)
  have h2div : 2 / δ' = 2 * L2 / δ := by dsimp [δ']; field_simp [hδ.ne', hL2_pos.ne']
  have hY_ge_card : ∀ y : Fin 2, (Fintype.card 𝒜 : ℝ) * η ≤ P.real {ω | Y ω = y} := fun y ↦ by
    have hs_meas : ∀ a : 𝒜, MeasurableSet {ω | A ω = a ∧ Y ω = y} := fun a ↦
      (hA (measurableSet_singleton a)).inter (hY (measurableSet_singleton y))
    have hs_disj : Pairwise fun a₁ a₂ : 𝒜 ↦
        Disjoint {ω | A ω = a₁ ∧ Y ω = y} {ω | A ω = a₂ ∧ Y ω = y} :=
      fun a₁ a₂ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.1.symm.trans h2.1)
    have hun : (⋃ a : 𝒜, {ω | A ω = a ∧ Y ω = y}) = {ω | Y ω = y} := by ext ω; simp
    rw [← hun, measureReal_iUnion_fintype hs_disj hs_meas]
    calc (Fintype.card 𝒜 : ℝ) * η = ∑ _a : 𝒜, η := by simp
      _ ≤ ∑ a : 𝒜, P.real {ω | A ω = a ∧ Y ω = y} := Finset.sum_le_sum fun a _ ↦ hAY_ge a y
  have hY_ge_eta : ∀ y : Fin 2, η ≤ P.real {ω | Y ω = y} := fun y ↦ by
    have h1 : (1 : ℝ) ≤ (Fintype.card 𝒜 : ℝ) := by exact_mod_cast Fintype.card_pos (α := 𝒜)
    exact (le_mul_of_one_le_left hη.le h1).trans (hY_ge_card y)
  have hm_eta : 2 * Real.log (2 * L2 / δ) < (m : ℝ) * η := by
    have := mul_lt_mul_of_pos_right hm hη
    have hsimp : (2 / η) * Real.log (2 * L2 / δ) * η = 2 * Real.log (2 * L2 / δ) := by
      field_simp [hη.ne']
    linarith
  let E_AY : 𝒜 × Fin 2 → Set (Fin m → Ω) := fun p ↦
    {ω_m | |P.real {ω | A ω = p.1 ∧ Y ω = p.2} / truncEmpiricalProbAY A Y η ω_m p.1 p.2 - 1| ≤
      √(2 * Real.log (2 * L2 / δ)) /
        (√((m : ℝ) * P.real {ω | A ω = p.1 ∧ Y ω = p.2}) - √(2 * Real.log (2 * L2 / δ)))}
  let E_Y : Fin 2 → Set (Fin m → Ω) := fun y ↦
    {ω_m | |P.real {ω | Y ω = y} / truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m y - 1| ≤
      √(2 * Real.log (2 * L2 / δ)) /
        (√((m : ℝ) * P.real {ω | Y ω = y}) - √(2 * Real.log (2 * L2 / δ)))}
  have hE_AY_meas : ∀ p : 𝒜 × Fin 2, MeasurableSet (E_AY p) := fun p ↦
    measurableSet_le (continuous_abs.measurable.comp
      ((measurable_const.div (measurable_truncEmpiricalProbAY hA hY η p.1 p.2)).sub
        measurable_const)) measurable_const
  have hE_Y_meas : ∀ y : Fin 2, MeasurableSet (E_Y y) := fun y ↦
    measurableSet_le (continuous_abs.measurable.comp
      ((measurable_const.div (measurable_truncEmpiricalProbY (𝒜 := 𝒜) hY η y)).sub
        measurable_const)) measurable_const
  have hE_AY : ∀ p : 𝒜 × Fin 2, 1 - δ' ≤ Pm.real (E_AY p) := fun p ↦ by
    have hAYp : MeasurableSet {ω | A ω = p.1 ∧ Y ω = p.2} :=
      (hA (measurableSet_singleton p.1)).inter (hY (measurableSet_singleton p.2))
    have h := lem_chernoffRel_trunc P hAYp hδ'_pos hδ'_le1 hη (hAY_ge p.1 p.2)
      (by rw [h2div]
          exact hm_eta.trans_le (mul_le_mul_of_nonneg_left (hAY_ge p.1 p.2) (Nat.cast_nonneg m)))
    simpa only [E_AY, truncEmpiricalProbAY, h2div] using h
  have hE_Y : ∀ y : Fin 2, 1 - δ' ≤ Pm.real (E_Y y) := fun y ↦ by
    have hcard_η : 0 < (Fintype.card 𝒜 : ℝ) * η :=
      mul_pos (Nat.cast_pos.mpr Fintype.card_pos) hη
    have hYy : MeasurableSet {ω | Y ω = y} := hY (measurableSet_singleton y)
    have h := lem_chernoffRel_trunc P hYy hδ'_pos hδ'_le1 hcard_η (hY_ge_card y)
      (by rw [h2div]
          exact hm_eta.trans_le (mul_le_mul_of_nonneg_left (hY_ge_eta y) (Nat.cast_nonneg m)))
    simpa only [E_Y, truncEmpiricalProbY, h2div] using h
  have h1 := measureReal_iInter_ge_one_sub_sum Pm E_AY (fun _ ↦ δ') hE_AY_meas hE_AY
  have h2 := measureReal_iInter_ge_one_sub_sum Pm E_Y (fun _ ↦ δ') hE_Y_meas hE_Y
  have hcomb := measureReal_inter_ge_of_ge Pm (MeasurableSet.iInter hE_AY_meas) h1 h2
  have hsum_δ : (∑ _p : 𝒜 × Fin 2, δ') + ∑ _y : Fin 2, δ' = δ := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin, Nat.cast_ofNat,
      δ', L2]
    field_simp [hL2_pos.ne']
  have hset_eq : {ω_m : Fin m → Ω |
      (∀ a : 𝒜, ∀ y : Fin 2,
        |P.real {ω | A ω = a ∧ Y ω = y} / truncEmpiricalProbAY A Y η ω_m a y - 1| ≤
        √(2 * Real.log (2 * L2 / δ)) /
          (√((m : ℝ) * P.real {ω | A ω = a ∧ Y ω = y}) - √(2 * Real.log (2 * L2 / δ)))) ∧
      (∀ y : Fin 2, |P.real {ω | Y ω = y} / truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m y - 1| ≤
        √(2 * Real.log (2 * L2 / δ)) /
          (√((m : ℝ) * P.real {ω | Y ω = y}) - √(2 * Real.log (2 * L2 / δ))))} =
      (⋂ p : 𝒜 × Fin 2, E_AY p) ∩ ⋂ y : Fin 2, E_Y y := by
    ext ω_m; simp [E_AY, E_Y, Prod.forall]
  rw [hset_eq]
  exact ⟨(MeasurableSet.iInter hE_AY_meas).inter (MeasurableSet.iInter hE_Y_meas), by linarith⟩

/-- Lemma 12 (`lem:dualConsistency2`) for GEO over an arbitrary `l1ClosedBall R`. -/
theorem lem_dualConsistency2_geo_ball {Ω 𝒳 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [Fintype 𝒜] [Nonempty 𝒜] [DecidableEq 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → 𝒳} (hX : Measurable X)
    {Y : Ω → Fin 2} (hY : Measurable Y) {A : Ω → 𝒜} (hA : Measurable A)
    {attr : 𝒳 → 𝒜} (hattr : Measurable attr) (hA_eq : (fun ω ↦ attr (X ω)) =ᵐ[P] A)
    {m : ℕ} {R η δ : ℝ} (hR : 0 ≤ R) (hη : 0 < η)
    (hAY_ge : ∀ a y, η ≤ P.real {ω | A ω = a ∧ Y ω = y}) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hm : (2 / η) * Real.log (2 * ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) / δ) < (m : ℝ)) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ P).real {ω_m : Fin m → Ω |
      sSup ((fun lam : 𝒜 × Fin 2 → ℝ ↦
        |(∫ ω, dualSurrogate (∑ ay : 𝒜 × Fin 2, lam ay *
              geoEmpiricalFeatureKnownA (truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m)
                (fun a y ↦ truncEmpiricalProbAY A Y η ω_m a y /
                  truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m y)
                (A ω) (origScore P X Y (X ω)) ay) (origScore P X Y (X ω)) ∂P) -
            (∫ ω, dualSurrogate (∑ ay : 𝒜 × Fin 2, lam ay *
              geoEmpiricalFeatureKnownA (fun y ↦ P.real {ω | Y ω = y}) (condProbAGivenY P Y A)
                (A ω) (origScore P X Y (X ω)) ay) (origScore P X Y (X ω)) ∂P)|)
        '' l1ClosedBall R) ≤
        R * ((∑ y : Fin 2, ∑ a : 𝒜,
            √(2 * Real.log (2 * ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) / δ)) /
              (√((m : ℝ) * P.real {ω | A ω = a ∧ Y ω = y}) -
                √(2 * Real.log (2 * ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) / δ)))) +
          ∑ y : Fin 2,
            √(2 * Real.log (2 * ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) / δ)) /
              (√((m : ℝ) * P.real {ω | Y ω = y}) -
                √(2 * Real.log (2 * ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) / δ))))} := by
  have hAY_pos : ∀ a y, 0 < P.real {ω | A ω = a ∧ Y ω = y} := fun a y ↦ hη.trans_le (hAY_ge a y)
  refine (lem_chernoffRel_geo_all P hY hA hη hAY_ge hδ hδ1 hm).2.trans
    (measureReal_mono fun ω_m ⟨hAY_ω, hY_ω⟩ ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hAY_ω hY_ω ⊢
  refine csSup_le (⟨_, ⟨0, zero_mem_l1ClosedBall hR, rfl⟩⟩) ?_
  rintro _ ⟨lam, hlam, rfl⟩
  have hdet := abs_integral_geoKnownA_pHat_sub_p_le_rel P hX hY hA hattr hA_eq hAY_pos hlam
    (fun y ↦ lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr (Fintype.card_pos (α := 𝒜))) hη)
      (truncEmpiricalProbY_ge Y η ω_m y))
    (fun a y ↦ hη.trans_le (truncEmpiricalProbAY_ge A Y η ω_m a y))
  exact hdet.trans <| mul_le_mul_of_nonneg_left
    (add_le_add (Finset.sum_le_sum fun y _ ↦ Finset.sum_le_sum fun a _ ↦ hAY_ω a y)
      (Finset.sum_le_sum fun y _ ↦ hY_ω y)) hR

/-- Lemma 12 (`lem:dualConsistency2`, `20-1143.tex:780-786`) for GEO over `Λ₀`. -/
theorem lem_dualConsistency2_geo {Ω 𝒳 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [Fintype 𝒜] [Nonempty 𝒜] [DecidableEq 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → 𝒳} (hX : Measurable X)
    {Y : Ω → Fin 2} (hY : Measurable Y) {A : Ω → 𝒜} (hA : Measurable A)
    {attr : 𝒳 → 𝒜} (hattr : Measurable attr) (hA_eq : (fun ω ↦ attr (X ω)) =ᵐ[P] A)
    {m : ℕ} {ε η δ : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hAY_ge : ∀ a y, η ≤ P.real {ω | A ω = a ∧ Y ω = y}) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hm : (2 / η) * Real.log (2 * ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) / δ) < (m : ℝ)) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ P).real {ω_m : Fin m → Ω |
      sSup ((fun lam : 𝒜 × Fin 2 → ℝ ↦
        |(∫ ω, dualSurrogate (∑ ay : 𝒜 × Fin 2, lam ay *
              geoEmpiricalFeatureKnownA (truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m)
                (fun a y ↦ truncEmpiricalProbAY A Y η ω_m a y /
                  truncEmpiricalProbY (𝒜 := 𝒜) Y η ω_m y)
                (A ω) (origScore P X Y (X ω)) ay) (origScore P X Y (X ω)) ∂P) -
            (∫ ω, dualSurrogate (∑ ay : 𝒜 × Fin 2, lam ay *
              geoEmpiricalFeatureKnownA (fun y ↦ P.real {ω | Y ω = y}) (condProbAGivenY P Y A)
                (A ω) (origScore P X Y (X ω)) ay) (origScore P X Y (X ω)) ∂P)|)
        '' l1ClosedBall (Real.log 2 / ε)) ≤
        (Real.log 2 / ε) * ((∑ y : Fin 2, ∑ a : 𝒜,
            √(2 * Real.log (2 * ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) / δ)) /
              (√((m : ℝ) * P.real {ω | A ω = a ∧ Y ω = y}) -
                √(2 * Real.log (2 * ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) / δ)))) +
          ∑ y : Fin 2,
            √(2 * Real.log (2 * ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) / δ)) /
              (√((m : ℝ) * P.real {ω | Y ω = y}) -
                √(2 * Real.log (2 * ((Fintype.card (𝒜 × Fin 2) : ℝ) + 2) / δ))))} :=
  lem_dualConsistency2_geo_ball P hX hY hA hattr hA_eq
    (div_nonneg (Real.log_nonneg one_le_two) hε.le) hη hAY_ge hδ hδ1 hm

end Lemma12_DualConsistency2

end Papers.arxiv_1906_00066

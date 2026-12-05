module

public import Papers.arxiv_1906_03309.Defs
public import Papers.arxiv_1906_03309.AppendixA
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Compactness
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.WeakConvergence

import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Kramkov, Yan Xu, "An optimal
   transport problem with backward martingale constraints motivated by insider trading",
   arXiv:1906.03309, https://arxiv.org/abs/1906.03309, DOI: https://doi.org/10.1214/21-aap1678.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

/-!
# Primal Martingale Transport Core: `rem:1` and `lem:1`–`lem:6` (`arXiv:1906.03309`)

Formalizes §2 first half (`Kyle-one-period.tex` lines 177–242, 455–746): quadratic-growth `W_2`
convergence & martingale test (`tendsto_integral_of_tendsto_wassersteinSpace`,
`isMartingaleMeasure_iff_integral_continuous_bdd`), `rem:1` (`remark_1_integral_cost_eq`,
`isOptimalPlan_iff_max_fst_prod`), `lem:1`–`lem:2` (`Gamma_nonempty`, `convex_Gamma`,
`exists_mem_GammaW2_eq_smul_add_smul`, `isClosed_GammaW2`, `isCompact_GammaW2`, `lemma_1`,
`lemma_2_exists_optimalPlan`), `lem:3`–`lem:4` (`lemma_3`, `lemma_4`), and `lem:5`–`lem:6`
(`lemma_5`, `lemma_6`).
-/

public section

noncomputable section

open BoundedContinuousFunction Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_1906_03309

/-! ### Shared Internal Helpers -/

private abbrev R2 := ℝ × ℝ

private abbrev R4 := R2 × R2

private abbrev fstComap : MeasurableSpace R4 :=
  MeasurableSpace.comap Prod.fst Prod.instMeasurableSpace

private theorem fstComap_le : fstComap ≤ Prod.instMeasurableSpace := measurable_fst.comap_le

private theorem fstComap_measurable_fst : Measurable[fstComap] (Prod.fst : R4 → R2) :=
  (@measurable_iff_comap_le _ _ fstComap Prod.instMeasurableSpace Prod.fst).2 le_rfl

private theorem memLp_proj1 {γ : Measure R4} {f : R4 → R2} (hf : MemLp f 2 γ) :
    MemLp (fun z ↦ (f z).1) 2 γ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp_memLp' hf

private theorem memLp_proj2 {γ : Measure R4} {f : R4 → R2} (hf : MemLp f 2 γ) :
    MemLp (fun z ↦ (f z).2) 2 γ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp_memLp' hf

private theorem integrable_mul' {γ : Measure R4} {f g : R4 → ℝ}
    (hf : MemLp f 2 γ) (hg : MemLp g 2 γ) : Integrable (fun z ↦ f z * g z) γ :=
  hf.integrable_mul hg

private theorem integrable_fst_of_mom {γ : Measure R4} [IsFiniteMeasure γ]
    (hγ : TauCeti.HasFiniteMoment 2 γ) : Integrable (Prod.fst : R4 → R2) γ :=
  ((ContinuousLinearMap.fst ℝ R2 R2).comp_memLp' hγ.memLp_id).integrable one_le_two

private theorem integrable_snd_of_mom {γ : Measure R4} [IsFiniteMeasure γ]
    (hγ : TauCeti.HasFiniteMoment 2 γ) : Integrable (Prod.snd : R4 → R2) γ :=
  ((ContinuousLinearMap.snd ℝ R2 R2).comp_memLp' hγ.memLp_id).integrable one_le_two

private theorem hasFiniteMoment_of_memLp_id {Z : Type*} [NormedAddCommGroup Z]
    [MeasurableSpace Z] [BorelSpace Z] {μ : Measure Z}
    (h : MemLp (id : Z → Z) 2 μ) : TauCeti.HasFiniteMoment 2 μ :=
  TauCeti.hasFiniteMoment_def.2 ⟨0, h.congr_eNorm measurable_edist_right.aestronglyMeasurable
    (.of_forall fun _ ↦ by simp [eDist_eq_eNorm_sub])⟩

private theorem hasFiniteMoment_prod_of_memLp {γ : Measure R4}
    (h1 : MemLp (Prod.fst : R4 → R2) 2 γ) (h2 : MemLp (Prod.snd : R4 → R2) 2 γ) :
    TauCeti.HasFiniteMoment 2 γ :=
  hasFiniteMoment_of_memLp_id <| (h1.norm.add h2.norm).mono' continuous_id.aestronglyMeasurable
    (ae_of_all γ fun z ↦ by
      dsimp only [Pi.add_apply, id]; rw [Prod.norm_def]
      exact max_le (le_add_of_nonneg_right (norm_nonneg _))
        (le_add_of_nonneg_left (norm_nonneg _)))

private theorem abs_coords_le_norm (z : R4) :
    |z.1.1| ≤ ‖z‖ ∧ |z.1.2| ≤ ‖z‖ ∧ |z.2.1| ≤ ‖z‖ ∧ |z.2.2| ≤ ‖z‖ :=
  have h1 : ‖z.1‖ ≤ ‖z‖ := Prod.norm_def z ▸ le_max_left _ _
  have h2 : ‖z.2‖ ≤ ‖z‖ := Prod.norm_def z ▸ le_max_right _ _
  ⟨(Prod.norm_def z.1 ▸ le_max_left _ _).trans h1,
    (Prod.norm_def z.1 ▸ le_max_right _ _).trans h1,
    (Prod.norm_def z.2 ▸ le_max_left _ _).trans h2,
    (Prod.norm_def z.2 ▸ le_max_right _ _).trans h2⟩

private theorem cost_quadratic_growth :
    ∃ K : ℝ, ∀ z : R4, |cost z.1 z.2| ≤ K * (1 + ‖z‖ ^ 2) := ⟨4, fun z ↦ by
  have h1 := abs_cost_le_euclidNormSq z.1 z.2
  have h2 := euclidNormSq_le_two_mul_norm_sq z.1; have h3 := euclidNormSq_le_two_mul_norm_sq z.2
  have h4 : ‖z.1‖ ^ 2 ≤ ‖z‖ ^ 2 := by gcongr; exact Prod.norm_def z ▸ le_max_left _ _
  have h5 : ‖z.2‖ ^ 2 ≤ ‖z‖ ^ 2 := by gcongr; exact Prod.norm_def z ▸ le_max_right _ _
  nlinarith [sq_nonneg ‖z‖]⟩

private theorem integrable_fst_smul_sub {ρ : Measure R4} [IsFiniteMeasure ρ]
    (hρ : TauCeti.HasFiniteMoment 2 ρ) {f : R2 → ℝ} (hf : Continuous f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) : Integrable (fun z : R4 ↦ f z.1 • (z.2 - z.1)) ρ :=
  (((integrable_snd_of_mom hρ).sub (integrable_fst_of_mom hρ)).norm.const_mul C).mono'
    ((hf.comp continuous_fst).smul (continuous_snd.sub continuous_fst)).aestronglyMeasurable
    (ae_of_all ρ fun z ↦ by
      rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (hC z.1) (norm_nonneg _))

private theorem integral_mul_condExp_fst_eq {γ : Measure R4} [IsProbabilityMeasure γ]
    {g h : R4 → ℝ} (hg_m : StronglyMeasurable[fstComap] g) (hg : MemLp g 2 γ)
    (hh : MemLp h 2 γ) : ∫ z, g z * γ[h | fstComap] z ∂γ = ∫ z, g z * h z ∂γ := by
  have hpull := condExp_mul_of_stronglyMeasurable_left hg_m
    (hg.integrable_mul hh) (hh.integrable one_le_two)
  exact (integral_congr_ae (hpull.mono fun _ hz ↦ hz.symm)).trans (integral_condExp fstComap_le)

/-! ### 1. Quadratic-Growth Convergence in `W_2` and Martingale Characterization -/

section WassersteinConvergence

/-- Any `AEStronglyMeasurable` real function of quadratic growth is integrable against any finite
measure with finite second moment. -/
theorem integrable_of_quadratic_growth {Z : Type*} [NormedAddCommGroup Z] [MeasurableSpace Z]
    [BorelSpace Z] [SecondCountableTopology Z] {μ : Measure Z} [IsFiniteMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 2 μ) {f : Z → ℝ} (hf : AEStronglyMeasurable f μ)
    (hbdd : ∃ K : ℝ, ∀ z, |f z| ≤ K * (1 + ‖z‖ ^ 2)) : Integrable f μ := by
  obtain ⟨K, hK⟩ := hbdd
  have hsq : Integrable (fun z : Z ↦ ‖z‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm continuous_id.aestronglyMeasurable).1 hμ.memLp_id
  refine (((integrable_const (1 : ℝ)).add hsq).const_mul K).mono' hf (ae_of_all μ fun z ↦ ?_)
  simpa [Real.norm_eq_abs, abs_of_nonneg ((abs_nonneg (f z)).trans (hK z))] using hK z

/-- Convergence in `TauCeti.WassersteinSpace 2 Z` implies convergence of integrals of continuous
functions with quadratic growth `|f z| ≤ K * (1 + ‖z‖ ^ 2)`. -/
theorem tendsto_integral_of_tendsto_wassersteinSpace
    {Z : Type*} [NormedAddCommGroup Z] [MeasurableSpace Z] [BorelSpace Z]
    [SecondCountableTopology Z] [StandardBorelSpace Z]
    {ι : Type*} {L : Filter ι} {μs : ι → TauCeti.WassersteinSpace 2 Z}
    {μ : TauCeti.WassersteinSpace 2 Z} (h : Tendsto μs L (𝓝 μ))
    {f : Z → ℝ} (hf : Continuous f) (hbdd : ∃ K : ℝ, ∀ z, |f z| ≤ K * (1 + ‖z‖ ^ 2)) :
    Tendsto (fun i ↦ ∫ z, f z ∂((μs i : ProbabilityMeasure Z) : Measure Z)) L
      (𝓝 (∫ z, f z ∂((μ : ProbabilityMeasure Z) : Measure Z))) := by
  obtain ⟨K, hK⟩ := hbdd
  let toM : TauCeti.WassersteinSpace 2 Z → Measure Z := fun ν ↦ (ν : ProbabilityMeasure Z)
  let M : ℝ≥0 := ⟨max K 1, zero_le_one.trans (le_max_right K 1)⟩
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast lt_of_lt_of_le zero_lt_one (le_max_right K 1)
  have hM_bd : ∀ z : Z, |f z| ≤ (M : ℝ) * (1 + ‖z‖ ^ 2) := fun z ↦
    (hK z).trans (mul_le_mul_of_nonneg_right (le_max_left K 1) (by positivity))
  let g₀ : Z → ℝ≥0 := fun z ↦ 1 + nndist (0 : Z) z ^ 2
  have hg₀_cont : Continuous g₀ :=
    continuous_const.add ((continuous_const.nndist continuous_id).pow 2)
  have hg₀_coe (z : Z) : (g₀ z : ℝ≥0∞) = 1 + edist (0 : Z) z ^ (2 : ℝ≥0∞).toReal := by
    simp [g₀, ENNReal.toReal_ofNat, edist_nndist]
  have hweak : Tendsto (fun i ↦ (μs i : ProbabilityMeasure Z).toFiniteMeasure) L
      (𝓝 (μ : ProbabilityMeasure Z).toFiniteMeasure) :=
    (ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds L).1
      ((TauCeti.WassersteinSpace.continuous_toProbabilityMeasure.tendsto μ).comp h)
  have hmom_eq (ν : TauCeti.WassersteinSpace 2 Z) : ∫⁻ z, (g₀ z : ℝ≥0∞) ∂(toM ν) =
      1 + ∫⁻ z, edist (0 : Z) z ^ (2 : ℝ≥0∞).toReal ∂(toM ν) := by
    simp_rw [hg₀_coe]; rw [lintegral_add_left measurable_const, lintegral_const, measure_univ,
      mul_one]
  have hmom_lim : Tendsto (fun i ↦ ∫⁻ z, (g₀ z : ℝ≥0∞) ∂(toM (μs i))) L
      (𝓝 (∫⁻ z, (g₀ z : ℝ≥0∞) ∂(toM μ))) := by
    simp_rw [hmom_eq]; exact tendsto_const_nhds.add
      (((TauCeti.WassersteinSpace.continuous_lintegral_edist_rpow (0 : Z)).tendsto μ).comp h)
  have hmom_ne_top : ∫⁻ z, (g₀ z : ℝ≥0∞) ∂(toM μ) ≠ ∞ := by
    rw [hmom_eq]; exact ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,
      (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top
        two_ne_zero ENNReal.ofNat_ne_top (0 : Z) _).1 μ.hasFiniteMoment⟩
  have hint_dom (ν : TauCeti.WassersteinSpace 2 Z) {hfun : Z → ℝ≥0} (hc : Continuous hfun)
      (hle : ∀ z, hfun z ≤ (2 * M) * g₀ z) : Integrable (fun z ↦ (hfun z : ℝ)) (toM ν) :=
    integrable_of_quadratic_growth ν.hasFiniteMoment
      (NNReal.continuous_coe.comp hc).aestronglyMeasurable ⟨2 * (M : ℝ), fun z ↦ by
        rw [abs_of_nonneg (NNReal.coe_nonneg _)]
        simpa [g₀] using NNReal.coe_le_coe.2 (hle z)⟩
  have htendsto_of_dom {hfun : Z → ℝ≥0} (hh_cont : Continuous hfun)
      (hh_le : ∀ z, hfun z ≤ (2 * M) * g₀ z) :
      Tendsto (fun i ↦ ∫ z, (hfun z : ℝ) ∂(toM (μs i))) L (𝓝 (∫ z, (hfun z : ℝ) ∂(toM μ))) := by
    have htail : ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ≥0, ∀ᶠ i in L,
        ∫⁻ z in {z | R ≤ hfun z}, (hfun z : ℝ≥0∞) ∂(toM (μs i)) ≤ ε := fun ε hε ↦ by
      obtain ⟨R₀, hR₀⟩ := TauCeti.exists_setLIntegral_le_of_tendsto_lintegral hg₀_cont hweak
        hmom_ne_top hmom_lim (ENNReal.div_pos hε.ne' ENNReal.coe_ne_top :
          0 < ε / ((2 * M : ℝ≥0) : ℝ≥0∞))
      refine ⟨(2 * M) * R₀, hR₀.mono fun i hi ↦ ?_⟩
      have hsub : {z | (2 * M) * R₀ ≤ hfun z} ⊆ {z | R₀ ≤ g₀ z} := fun z hz ↦
        le_of_mul_le_mul_left (hz.trans (hh_le z)) (mul_pos two_pos (by exact_mod_cast hM_pos))
      refine ((lintegral_mono_set hsub).trans (setLIntegral_mono'
        (measurableSet_le measurable_const hg₀_cont.measurable)
        fun z _ ↦ (ENNReal.coe_le_coe.2 (hh_le z)).trans_eq (ENNReal.coe_mul _ _))).trans ?_
      rw [lintegral_const_mul _ hg₀_cont.measurable.coe_nnreal_ennreal]
      exact (mul_le_mul_of_nonneg_left hi bot_le).trans ENNReal.mul_div_le
    have hlint := TauCeti.tendsto_lintegral_of_forall_exists_setLIntegral_le hh_cont hweak htail
    have hlim_ne_top : ∫⁻ z, (hfun z : ℝ≥0∞) ∂(toM μ) ≠ ∞ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := 2 * M)) hmom_ne_top) <| by
        rw [← lintegral_const_mul _ hg₀_cont.measurable.coe_nnreal_ennreal]
        exact lintegral_mono fun z ↦ by simpa using ENNReal.coe_le_coe.2 (hh_le z)
    have hint_eq (ν : TauCeti.WassersteinSpace 2 Z) :
        (∫⁻ z, (hfun z : ℝ≥0∞) ∂(toM ν)).toReal = ∫ z, (hfun z : ℝ) ∂(toM ν) := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ NNReal.coe_nonneg _)
        (hint_dom ν hh_cont hh_le).aestronglyMeasurable]
      congr 1; exact lintegral_congr fun z ↦ by simp
    rw [← hint_eq μ]
    exact ((ENNReal.continuousAt_toReal hlim_ne_top).tendsto.comp hlint).congr
      fun i ↦ hint_eq (μs i)
  let h₁ : Z → ℝ≥0 := fun z ↦
    ⟨(M : ℝ) * (1 + ‖z‖ ^ 2) + f z, by linarith [(abs_le.1 (hM_bd z)).1]⟩
  let h₂ : Z → ℝ≥0 := fun z ↦ M * g₀ z
  have hh₁_cont : Continuous h₁ := Continuous.subtype_mk
    ((continuous_const.mul (continuous_const.add (continuous_norm.pow 2))).add hf) _
  have hh₁_le : ∀ z, h₁ z ≤ (2 * M) * g₀ z := fun z ↦ by
    change (M : ℝ) * (1 + ‖z‖ ^ 2) + f z ≤ (2 * (M : ℝ)) * (1 + (nndist (0 : Z) z : ℝ) ^ 2)
    rw [coe_nndist, dist_zero_left]; linarith [(abs_le.1 (hM_bd z)).2]
  have hh₂_le : ∀ z, h₂ z ≤ (2 * M) * g₀ z := fun z ↦ by
    change (M : ℝ) * (g₀ z : ℝ) ≤ (2 * (M : ℝ)) * (g₀ z : ℝ)
    nlinarith [NNReal.coe_nonneg (g₀ z), NNReal.coe_nonneg M]
  have hsplit (ν : TauCeti.WassersteinSpace 2 Z) :
      ∫ z, f z ∂(toM ν) = ∫ z, (h₁ z : ℝ) ∂(toM ν) - ∫ z, (h₂ z : ℝ) ∂(toM ν) := by
    have hfun : f = fun z ↦ (h₁ z : ℝ) - (h₂ z : ℝ) := funext fun z ↦ by
      change f z = ((M : ℝ) * (1 + ‖z‖ ^ 2) + f z) - (M : ℝ) * (1 + (nndist (0 : Z) z : ℝ) ^ 2)
      simp
    have hi1 : Integrable (fun z ↦ (h₁ z : ℝ)) (toM ν) := hint_dom ν hh₁_cont hh₁_le
    have hi2 : Integrable (fun z ↦ (h₂ z : ℝ)) (toM ν) :=
      hint_dom ν (continuous_const.mul hg₀_cont) hh₂_le
    rw [hfun, integral_sub hi1 hi2]
  simp_rw [show ∀ i, ∫ z, f z ∂((μs i : ProbabilityMeasure Z) : Measure Z) =
      ∫ z, (h₁ z : ℝ) ∂(toM (μs i)) - ∫ z, (h₂ z : ℝ) ∂(toM (μs i)) from fun i ↦ hsplit (μs i)]
  rw [hsplit μ]
  exact (htendsto_of_dom hh₁_cont hh₁_le).sub
    (htendsto_of_dom (continuous_const.mul hg₀_cont) hh₂_le)

private theorem sum_disjoint_indicator_le_one {f : ℕ → Set R2}
    (hdisj : Pairwise fun i j ↦ Disjoint (f i) (f j)) (n : ℕ) (x : R2) :
    0 ≤ ∑ i ∈ Finset.range n, (f i).indicator (fun _ ↦ (1 : ℝ)) x ∧
      ∑ i ∈ Finset.range n, (f i).indicator (fun _ ↦ (1 : ℝ)) x ≤ 1 := by
  refine ⟨Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _, ?_⟩
  by_cases hex : ∃ i ∈ Finset.range n, x ∈ f i
  · obtain ⟨i₀, hi₀, hx₀⟩ := hex
    rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ Set.indicator_of_notMem
      (fun hxj ↦ Set.disjoint_left.1 (hdisj hj.symm) hx₀ hxj) _) (fun h ↦ absurd hi₀ h)]
    simp [hx₀]
  · push Not at hex; simp [Finset.sum_eq_zero (fun i hi ↦ Set.indicator_of_notMem (hex i hi) _)]

private theorem integral_indicator_smul_sub_eq_zero_of_continuous_bdd
    {γ : Measure R4} [IsProbabilityMeasure γ] (hmom : TauCeti.HasFiniteMoment 2 γ)
    (hint : ∀ f : R2 → ℝ, Continuous f → (∃ C : ℝ, ∀ x, |f x| ≤ C) →
      ∫ z, f z.1 • (z.2 - z.1) ∂γ = 0)
    (B : Set R2) (hB : MeasurableSet B) :
    ∫ z, (B.indicator (fun _ ↦ (1 : ℝ)) z.1) • (z.2 - z.1) ∂γ = 0 := by
  have hsub_int : Integrable (fun z : R4 ↦ z.2 - z.1) γ :=
    (integrable_snd_of_mom hmom).sub (integrable_fst_of_mom hmom)
  have hint_ind : ∀ s : Set R2, MeasurableSet s →
      Integrable (fun z : R4 ↦ s.indicator (fun _ ↦ (1 : ℝ)) z.1 • (z.2 - z.1)) γ := fun s hs ↦
    hsub_int.norm.mono' ((((measurable_const (a := (1 : ℝ))).indicator hs).comp
      measurable_fst).smul (measurable_snd.sub measurable_fst)).aestronglyMeasurable
      (ae_of_all γ fun z ↦ by
        rw [norm_smul, Real.norm_eq_abs]; by_cases hz : z.1 ∈ s <;> simp [hz])
  have hclosed : ∀ F : Set R2, IsClosed F →
      ∫ z, (F.indicator (fun _ ↦ (1 : ℝ)) z.1) • (z.2 - z.1) ∂γ = 0 := fun F hF ↦ by
    rcases F.eq_empty_or_nonempty with rfl | hFne
    · simp
    let fn : ℕ → R2 → ℝ := fun n x ↦ max 0 (1 - (n + 1 : ℝ) * Metric.infDist x F)
    have hfn_cont : ∀ n, Continuous (fn n) := fun n ↦ continuous_const.max
      (continuous_const.sub (continuous_const.mul (Metric.continuous_infDist_pt F)))
    have hfn_bdd : ∀ n x, |fn n x| ≤ 1 := fun n x ↦ by
      rw [abs_of_nonneg (le_max_left _ _)]
      exact max_le zero_le_one (sub_le_self _ (mul_nonneg (by positivity) Metric.infDist_nonneg))
    have hfn_lim : ∀ x, Tendsto (fun n ↦ fn n x) atTop
        (𝓝 (F.indicator (fun _ ↦ (1 : ℝ)) x)) := fun x ↦ by
      by_cases hx : x ∈ F
      · simp [fn, hx, Metric.infDist_zero_of_mem hx]
      · have hpos : 0 < Metric.infDist x F := (hF.notMem_iff_infDist_pos hFne).1 hx
        rw [Set.indicator_of_notMem hx]
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / Metric.infDist x F)
        exact tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ max_eq_left
          (sub_nonpos.2 ((div_lt_iff₀ hpos).1
            (hN.trans_le (by exact_mod_cast Nat.le_succ_of_le hn))).le)
    have hdom := tendsto_integral_of_dominated_convergence (fun z ↦ ‖z.2 - z.1‖)
      (fun n ↦ show AEStronglyMeasurable (fun z : R4 ↦ fn n z.1 • (z.2 - z.1)) γ from
        (((hfn_cont n).comp continuous_fst).smul
          (continuous_snd.sub continuous_fst)).aestronglyMeasurable)
      hsub_int.norm (fun n ↦ ae_of_all γ fun z ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (hfn_bdd n _))
      (ae_of_all γ fun z ↦ ((continuous_id.smul continuous_const).tendsto _).comp (hfn_lim z.1))
    simp_rw [fun n ↦ hint (fn n) (hfn_cont n) ⟨1, hfn_bdd n⟩] at hdom
    exact tendsto_nhds_unique hdom tendsto_const_nhds
  refine MeasurableSpace.induction_on_inter
    (BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed)
    (fun _ hs _ ht _ ↦ IsClosed.inter hs ht) (by simp) hclosed ?_ ?_ B hB
  · intro s hsm hs
    have h1 := hint (fun _ ↦ 1) continuous_const ⟨1, fun _ ↦ by norm_num⟩
    have hsplit : (fun z : R4 ↦ (sᶜ.indicator (fun _ ↦ (1 : ℝ)) z.1) • (z.2 - z.1)) =
        fun z ↦ (1 : ℝ) • (z.2 - z.1) - (s.indicator (fun _ ↦ (1 : ℝ)) z.1) • (z.2 - z.1) :=
      funext fun z ↦ by rw [← sub_smul]; congr 1; by_cases hz : z.1 ∈ s <;> simp [hz]
    rw [hsplit, integral_sub (by simpa using hsub_int) (hint_ind s hsm), h1, hs, sub_zero]
  · intro f hdisj hfm hf
    let S : ℕ → R4 → R2 := fun n z ↦
      (∑ i ∈ Finset.range n, (f i).indicator (fun _ ↦ (1 : ℝ)) z.1) • (z.2 - z.1)
    have hS_meas (n : ℕ) : Measurable (S n) := (Finset.measurable_sum (Finset.range n) fun i _ ↦
      ((measurable_const (a := (1 : ℝ))).indicator (hfm i)).comp measurable_fst).smul
      (measurable_snd.sub measurable_fst)
    have hS_bd (n : ℕ) (z : R4) : ‖S n z‖ ≤ ‖z.2 - z.1‖ := by
      have hb := sum_disjoint_indicator_le_one hdisj n z.1
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hb.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hb.2
    have hS_int (n : ℕ) : ∫ z, S n z ∂γ = 0 := by
      have hsum_fn : S n = fun z ↦ ∑ i ∈ Finset.range n,
          ((f i).indicator (fun _ ↦ (1 : ℝ)) z.1) • (z.2 - z.1) :=
        funext fun z ↦ by simp [S, Finset.sum_smul]
      rw [hsum_fn, integral_finsetSum _ fun i _ ↦ hint_ind (f i) (hfm i)]
      exact Finset.sum_eq_zero fun i _ ↦ hf i
    have hS_tendsto := tendsto_integral_of_dominated_convergence (fun z ↦ ‖z.2 - z.1‖)
      (fun n ↦ (hS_meas n).aestronglyMeasurable) hsub_int.norm (fun n ↦ ae_of_all γ (hS_bd n))
      (ae_of_all γ fun z ↦ show Tendsto (fun n ↦ S n z) atTop
        (𝓝 (((⋃ i, f i).indicator (fun _ ↦ (1 : ℝ)) z.1) • (z.2 - z.1))) from by
        by_cases hz : z.1 ∈ ⋃ i, f i
        · obtain ⟨i₀, hi₀⟩ := mem_iUnion.1 hz; rw [Set.indicator_of_mem hz]
          refine tendsto_atTop_of_eventually_const (i₀ := i₀ + 1) fun n hn ↦ ?_
          simp only [S]
          rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ Set.indicator_of_notMem
            (fun hzj ↦ Set.disjoint_left.1 (hdisj hj.symm) hi₀ hzj) _)
            (fun h ↦ absurd (Finset.mem_range.2 (by omega)) h), Set.indicator_of_mem hi₀]
        · rw [Set.indicator_of_notMem hz, zero_smul]
          exact tendsto_const_nhds.congr fun n ↦ by simp [S, Finset.sum_eq_zero fun i _ ↦
            Set.indicator_of_notMem (fun hzi ↦ hz (mem_iUnion.2 ⟨i, hzi⟩)) _])
    simp_rw [hS_int] at hS_tendsto; exact tendsto_nhds_unique hS_tendsto tendsto_const_nhds

/-- A probability measure `γ` on `ℝ² × ℝ²` with finite second moments is a backward martingale
measure iff `∫ f(x) • (y - x) dγ = 0` for every bounded continuous function `f : ℝ² → ℝ`. -/
theorem isMartingaleMeasure_iff_integral_continuous_bdd (γ : Measure ((ℝ × ℝ) × (ℝ × ℝ))) :
    IsMartingaleMeasure γ ↔
      IsProbabilityMeasure γ ∧ TauCeti.HasFiniteMoment 2 γ ∧
        ∀ f : ℝ × ℝ → ℝ, Continuous f → (∃ C : ℝ, ∀ x, |f x| ≤ C) →
          ∫ z, f z.1 • (z.2 - z.1) ∂γ = 0 := by
  rw [isMartingaleMeasure_def]
  refine ⟨fun ⟨hprob, hmom, hcond⟩ ↦ ⟨hprob, hmom, fun f hf hbdd ↦
    ((isMartingaleMeasure_def γ).2 ⟨hprob, hmom, hcond⟩).integral_comp_fst_smul_sub_eq_zero
      hf.measurable hbdd⟩, ?_⟩
  rintro ⟨hprob, hmom, hint⟩; refine ⟨hprob, hmom, ?_⟩
  have hfst_int := integrable_fst_of_mom hmom; have hsnd_int := integrable_snd_of_mom hmom
  refine (ae_eq_condExp_of_forall_setIntegral_eq fstComap_le hsnd_int
    (fun _ _ _ ↦ hfst_int.integrableOn) (fun s hs _ ↦ ?_)
    fstComap_measurable_fst.stronglyMeasurable.aestronglyMeasurable).symm
  obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hs
  have hind_eq : (Prod.fst ⁻¹' B).indicator (fun z : R4 ↦ z.2 - z.1) =
      fun z ↦ (B.indicator (fun _ ↦ (1 : ℝ)) z.1) • (z.2 - z.1) := funext fun z ↦ by
    by_cases hz : z.1 ∈ B <;> simp [hz]
  have hzero : ∫ z in Prod.fst ⁻¹' B, (z.2 - z.1) ∂γ = 0 := by
    rw [← integral_indicator (fstComap_le _ hs), hind_eq]
    exact integral_indicator_smul_sub_eq_zero_of_continuous_bdd hmom hint B hB
  have hsub := integral_sub hsnd_int.integrableOn hfst_int.integrableOn
    (μ := γ.restrict (Prod.fst ⁻¹' B))
  rw [hzero] at hsub; exact (sub_eq_zero.1 hsub.symm).symm

end WassersteinConvergence

/-! ### 2. Remark 1: Equivalent Maximization Formulation (`rem:1`) -/

section Remark1

private theorem IsMartingaleMeasure.integral_fst_coord_mul_snd_coord
    {γ : Measure R4} (hγ : IsMartingaleMeasure γ) :
    ∫ z, z.1.1 * z.2.2 ∂γ = ∫ z, z.1.1 * z.1.2 ∂γ ∧
      ∫ z, z.1.2 * z.2.1 ∂γ = ∫ z, z.1.1 * z.1.2 ∂γ := by
  have _ : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  have hce1 : γ[fun z : R4 ↦ z.2.1 | fstComap] =ᵐ[γ] fun z ↦ z.1.1 := by
    filter_upwards [(ContinuousLinearMap.fst ℝ ℝ ℝ).comp_condExp_comm hγ.integrable_snd
      (m := fstComap), hγ.condExp_snd_ae_eq] with z hz1 hz2
    exact Eq.trans hz1.symm (congrArg Prod.fst hz2)
  have hce2 : γ[fun z : R4 ↦ z.2.2 | fstComap] =ᵐ[γ] fun z ↦ z.1.2 := by
    filter_upwards [(ContinuousLinearMap.snd ℝ ℝ ℝ).comp_condExp_comm hγ.integrable_snd
      (m := fstComap), hγ.condExp_snd_ae_eq] with z hz1 hz2
    exact Eq.trans hz1.symm (congrArg Prod.snd hz2)
  refine ⟨((integral_mul_condExp_fst_eq
      (measurable_fst.comp fstComap_measurable_fst).stronglyMeasurable
      (memLp_proj1 hγ.memLp_fst) (memLp_proj2 hγ.memLp_snd)).symm).trans
      (integral_congr_ae (hce2.mono fun _ hz ↦ by dsimp only [Function.comp_apply]; rw [hz])),
    ((integral_mul_condExp_fst_eq
      (measurable_snd.comp fstComap_measurable_fst).stronglyMeasurable
      (memLp_proj2 hγ.memLp_fst) (memLp_proj1 hγ.memLp_snd)).symm).trans
      (integral_congr_ae (hce1.mono fun _ hz ↦ by
        dsimp only [Function.comp_apply]; rw [hz, mul_comm]))⟩

/-- **Remark 1 (`\label{rem:1}`)**: for every martingale plan `γ ∈ Γ(ν)`,
`∫ c(x, y) dγ = ∫ y₁ y₂ dν - ∫ x₁ x₂ dγ`. -/
theorem remark_1_integral_cost_eq {ν : Measure (ℝ × ℝ)} {γ : Measure ((ℝ × ℝ) × (ℝ × ℝ))}
    (hγ : γ ∈ Gamma ν) :
    ∫ z, cost z.1 z.2 ∂γ = ∫ y, y.1 * y.2 ∂ν - ∫ z, z.1.1 * z.1.2 ∂γ := by
  obtain ⟨hγm, hγsnd⟩ := mem_Gamma_iff.1 hγ
  have _ : IsProbabilityMeasure γ := hγm.isProbabilityMeasure
  have hcost_eq : (fun z : R4 ↦ cost z.1 z.2) =
      fun z ↦ (z.2.1 * z.2.2 - z.1.1 * z.2.2) - (z.1.2 * z.2.1 - z.1.1 * z.1.2) :=
    funext fun z ↦ by rw [cost_apply]; ring
  have hB := integrable_mul' (memLp_proj1 hγm.memLp_fst) (memLp_proj2 hγm.memLp_snd)
  have hC := integrable_mul' (memLp_proj2 hγm.memLp_fst) (memLp_proj1 hγm.memLp_snd)
  have hsnd_int : ∫ z, z.2.1 * z.2.2 ∂γ = ∫ y, y.1 * y.2 ∂ν := by
    rw [← hγsnd]; exact (integral_map measurable_snd.aemeasurable
      (continuous_fst.mul continuous_snd).aestronglyMeasurable).symm
  obtain ⟨h12, h21⟩ := hγm.integral_fst_coord_mul_snd_coord
  have hsub1 : Integrable (fun z ↦ z.2.1 * z.2.2 - z.1.1 * z.2.2) γ :=
    hγm.integrable_snd_prod.sub hB
  have hsub2 : Integrable (fun z ↦ z.1.2 * z.2.1 - z.1.1 * z.1.2) γ :=
    hC.sub hγm.integrable_fst_prod
  rw [hcost_eq, integral_sub hsub1 hsub2, integral_sub hγm.integrable_snd_prod hB,
    integral_sub hC hγm.integrable_fst_prod, hsnd_int, h12, h21]; ring

/-- **Remark 1 (`\label{rem:1}`, optimality equivalence)**: minimizing `∫ c(x, y) dγ` over
`γ ∈ Γ(ν)` is equivalent to maximizing `∫ x₁ x₂ dγ` over `γ ∈ Γ(ν)`. -/
theorem isOptimalPlan_iff_max_fst_prod {ν : Measure (ℝ × ℝ)} {γ : Measure ((ℝ × ℝ) × (ℝ × ℝ))}
    (hγ : γ ∈ Gamma ν) :
    IsOptimalPlan ν γ ↔ ∀ ζ ∈ Gamma ν, ∫ z, z.1.1 * z.1.2 ∂ζ ≤ ∫ z, z.1.1 * z.1.2 ∂γ := by
  rw [isOptimalPlan_def]; refine ⟨fun h ζ hζ ↦ ?_, fun h ↦ ⟨hγ, fun ζ hζ ↦ ?_⟩⟩
  · have hle := h.2 ζ hζ; rw [remark_1_integral_cost_eq hγ, remark_1_integral_cost_eq hζ] at hle
    linarith
  · rw [remark_1_integral_cost_eq hγ, remark_1_integral_cost_eq hζ]; linarith [h ζ hζ]

end Remark1

/-! ### 3. Lemma 1 & Lemma 2: Convexity, Compactness, and Existence (`lem:1`, `lem:2`) -/

section Lemma1And2

/-- The trivial martingale plan `δ_{∫ y dν} × ν` belongs to `Γ(ν)`, so `Γ(ν)` is nonempty whenever
`ν ∈ 𝒫₂(ℝ²)`. -/
theorem Gamma_nonempty (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    (hν : TauCeti.HasFiniteMoment 2 ν) :
    (Measure.dirac (∫ y, y ∂ν)).prod ν ∈ Gamma ν := by
  let m : ℝ × ℝ := ∫ y, y ∂ν
  let γ : Measure ((ℝ × ℝ) × (ℝ × ℝ)) := (Measure.dirac m).prod ν
  have hmom : TauCeti.HasFiniteMoment 2 γ := hasFiniteMoment_prod_of_memLp
    ((TauCeti.hasFiniteMoment_dirac 2 m).memLp_id.comp_measurePreserving
      ⟨measurable_fst, Measure.fst_prod⟩)
    (hν.memLp_id.comp_measurePreserving ⟨measurable_snd, Measure.snd_prod⟩)
  refine mem_Gamma_iff.2 ⟨(isMartingaleMeasure_iff_integral_continuous_bdd γ).2
    ⟨inferInstance, hmom, fun f hf ⟨C, hC⟩ ↦ ?_⟩, Measure.snd_prod⟩
  rw [integral_prod _ (integrable_fst_smul_sub hmom hf hC), integral_dirac _ m]; dsimp only
  have hint_id : Integrable (fun y : ℝ × ℝ ↦ y) ν := hν.memLp_id.integrable one_le_two
  rw [integral_smul, integral_sub hint_id (integrable_const m), integral_const]; simp [m]

/-- Convexity of `Γ(ν)` on `Measure ((ℝ × ℝ) × (ℝ × ℝ))`. -/
theorem convex_Gamma {ν : Measure (ℝ × ℝ)} {γ₀ γ₁ : Measure ((ℝ × ℝ) × (ℝ × ℝ))}
    (hγ₀ : γ₀ ∈ Gamma ν) (hγ₁ : γ₁ ∈ Gamma ν) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ENNReal.ofReal (1 - t) • γ₀ + ENNReal.ofReal t • γ₁ ∈ Gamma ν := by
  obtain ⟨h0m, h0snd⟩ := mem_Gamma_iff.1 hγ₀; obtain ⟨h1m, h1snd⟩ := mem_Gamma_iff.1 hγ₁
  have _ := h0m.isProbabilityMeasure; have _ := h1m.isProbabilityMeasure
  have _ := Measure.smul_finite γ₀ (c := ENNReal.ofReal (1 - t)) ENNReal.ofReal_ne_top
  have _ := Measure.smul_finite γ₁ (c := ENNReal.ofReal t) ENNReal.ofReal_ne_top
  have hab : ENNReal.ofReal (1 - t) + ENNReal.ofReal t = 1 := by
    rw [← ENNReal.ofReal_add (sub_nonneg.2 ht.2) ht.1]; simp
  refine mem_Gamma_iff.2 ⟨(isMartingaleMeasure_iff_integral_continuous_bdd _).2
    ⟨TauCeti.MeasureTheory.isProbabilityMeasure_smul_add_smul hab γ₀ γ₁,
      (h0m.hasFiniteMoment.smul_measure ENNReal.ofReal_ne_top).add_measure
        (h1m.hasFiniteMoment.smul_measure ENNReal.ofReal_ne_top), fun f hf ⟨C, hC⟩ ↦ ?_⟩, ?_⟩
  · rw [integral_add_measure
        ((integrable_fst_smul_sub h0m.hasFiniteMoment hf hC).smul_measure ENNReal.ofReal_ne_top)
        ((integrable_fst_smul_sub h1m.hasFiniteMoment hf hC).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure,
      h0m.integral_comp_fst_smul_sub_eq_zero hf.measurable ⟨C, hC⟩,
      h1m.integral_comp_fst_smul_sub_eq_zero hf.measurable ⟨C, hC⟩]; simp
  · have hsnd : (ENNReal.ofReal (1 - t) • γ₀ + ENNReal.ofReal t • γ₁).snd =
        ENNReal.ofReal (1 - t) • γ₀.snd + ENNReal.ofReal t • γ₁.snd := by
      ext s hs; simp [Measure.snd, Measure.map_apply measurable_snd hs]
    rw [hsnd, h0snd, h1snd, ← add_smul, hab, one_smul]

/-- Convexity of `GammaW2 ν` in `TauCeti.WassersteinSpace 2 ((ℝ × ℝ) × (ℝ × ℝ))`: any convex
combination of two plans in `GammaW2 ν` remains in `GammaW2 ν`. -/
theorem exists_mem_GammaW2_eq_smul_add_smul {ν : TauCeti.WassersteinSpace 2 (ℝ × ℝ)}
    {γ₀ γ₁ : TauCeti.WassersteinSpace 2 ((ℝ × ℝ) × (ℝ × ℝ))}
    (hγ₀ : γ₀ ∈ GammaW2 ν) (hγ₁ : γ₁ ∈ GammaW2 ν) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ γ ∈ GammaW2 ν,
      ((γ : ProbabilityMeasure ((ℝ × ℝ) × (ℝ × ℝ))) : Measure ((ℝ × ℝ) × (ℝ × ℝ))) =
        ENNReal.ofReal (1 - t) •
          ((γ₀ : ProbabilityMeasure ((ℝ × ℝ) × (ℝ × ℝ))) : Measure ((ℝ × ℝ) × (ℝ × ℝ))) +
          ENNReal.ofReal t •
            ((γ₁ : ProbabilityMeasure ((ℝ × ℝ) × (ℝ × ℝ))) : Measure ((ℝ × ℝ) × (ℝ × ℝ))) := by
  have hab : ENNReal.ofReal (1 - t) + ENNReal.ofReal t = 1 := by
    rw [← ENNReal.ofReal_add (sub_nonneg.2 ht.2) ht.1]; simp
  obtain ⟨γ, hγ_eq⟩ := TauCeti.WassersteinSpace.exists_coe_eq_smul_add_smul hab γ₀ γ₁
  exact ⟨γ, mem_GammaW2_iff.2
    (hγ_eq ▸ convex_Gamma (mem_GammaW2_iff.1 hγ₀) (mem_GammaW2_iff.1 hγ₁) ht), hγ_eq⟩

private theorem fst_smul_sub_growth_bound {f : R2 → ℝ} {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    ∃ K : ℝ, ∀ z : R4,
      |(f z.1 • (z.2 - z.1)).1| ≤ K * (1 + ‖z‖ ^ 2) ∧
      |(f z.1 • (z.2 - z.1)).2| ≤ K * (1 + ‖z‖ ^ 2) := by
  refine ⟨2 * max C 0 + 1, fun z ↦ ?_⟩; have hcd := abs_coords_le_norm z
  have hcoord : ∀ a b : ℝ, |a| ≤ ‖z‖ → |b| ≤ ‖z‖ →
      |f z.1 * (a - b)| ≤ (2 * max C 0 + 1) * (1 + ‖z‖ ^ 2) := fun a b ha hb ↦ by
    have hab : |a - b| ≤ 1 + ‖z‖ ^ 2 := by nlinarith [abs_sub a b, sq_nonneg (‖z‖ - 1)]
    rw [abs_mul]; exact (mul_le_mul ((hC z.1).trans (le_max_left C 0)) hab (abs_nonneg _)
      (le_max_right C 0)).trans (by nlinarith [le_max_right C 0, sq_nonneg ‖z‖])
  exact ⟨by simpa using hcoord z.2.1 z.1.1 hcd.2.2.1 hcd.1,
    by simpa using hcoord z.2.2 z.1.2 hcd.2.2.2 hcd.2.1⟩

/-- `GammaW2 ν` is closed in `TauCeti.WassersteinSpace 2 ((ℝ × ℝ) × (ℝ × ℝ))`. -/
theorem isClosed_GammaW2 (ν : TauCeti.WassersteinSpace 2 (ℝ × ℝ)) : IsClosed (GammaW2 ν) := by
  rw [← isSeqClosed_iff_isClosed]
  let toM : TauCeti.WassersteinSpace 2 R4 → Measure R4 := fun μ ↦ (μ : ProbabilityMeasure R4)
  intro γs γ hmem hlim; rw [mem_GammaW2_iff, mem_Gamma_iff]
  have hmart : IsMartingaleMeasure (toM γ) := by
    refine (isMartingaleMeasure_iff_integral_continuous_bdd _).2
      ⟨inferInstance, γ.hasFiniteMoment, fun f hf ⟨C, hC⟩ ↦ ?_⟩
    obtain ⟨K, hK⟩ := fst_smul_sub_growth_bound hC
    have hcont : Continuous (fun z : R4 ↦ f z.1 • (z.2 - z.1)) :=
      (hf.comp continuous_fst).smul (continuous_snd.sub continuous_fst)
    have hzero : ∀ n, ∫ z, (f z.1 • (z.2 - z.1)).1 ∂(toM (γs n)) = 0 ∧
        ∫ z, (f z.1 • (z.2 - z.1)).2 ∂(toM (γs n)) = 0 := fun n ↦ by
      have h0 := (mem_Gamma_iff.1 (mem_GammaW2_iff.1
        (hmem n))).1.integral_comp_fst_smul_sub_eq_zero hf.measurable ⟨C, hC⟩
      have hint_n := integrable_fst_smul_sub (γs n).hasFiniteMoment hf hC
      exact ⟨by simpa [h0] using (ContinuousLinearMap.fst ℝ ℝ ℝ).integral_comp_comm hint_n,
        by simpa [h0] using (ContinuousLinearMap.snd ℝ ℝ ℝ).integral_comp_comm hint_n⟩
    have hint_γ := integrable_fst_smul_sub γ.hasFiniteMoment hf hC
    ext
    · exact (by simpa using ((ContinuousLinearMap.fst ℝ ℝ ℝ).integral_comp_comm hint_γ).symm :
        (∫ z, f z.1 • (z.2 - z.1) ∂(toM γ)).1 = _).trans <| tendsto_nhds_unique
          ((tendsto_integral_of_tendsto_wassersteinSpace hlim hcont.fst
            ⟨K, fun z ↦ (hK z).1⟩).congr fun n ↦ (hzero n).1) tendsto_const_nhds
    · exact (by simpa using ((ContinuousLinearMap.snd ℝ ℝ ℝ).integral_comp_comm hint_γ).symm :
        (∫ z, f z.1 • (z.2 - z.1) ∂(toM γ)).2 = _).trans <| tendsto_nhds_unique
          ((tendsto_integral_of_tendsto_wassersteinSpace hlim hcont.snd
            ⟨K, fun z ↦ (hK z).2⟩).congr fun n ↦ (hzero n).2) tendsto_const_nhds
  refine ⟨hmart, ?_⟩
  have hweak := (TauCeti.WassersteinSpace.continuous_toProbabilityMeasure.tendsto γ).comp hlim
  have _ : IsProbabilityMeasure (toM γ).snd :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
  let Psnd : ProbabilityMeasure R2 := ⟨(toM γ).snd, inferInstance⟩
  have hP_eq : (ν : ProbabilityMeasure R2) = Psnd := tendsto_nhds_unique tendsto_const_nhds
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun g ↦ by
      let G : BoundedContinuousFunction R4 ℝ := g.compContinuous ⟨Prod.snd, continuous_snd⟩
      have h_eq (μ : Measure R4) : ∫ z, G z ∂μ = ∫ y, g y ∂μ.snd :=
        (integral_map measurable_snd.aemeasurable g.continuous.aestronglyMeasurable).symm
      have htG := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hweak) G
      rw [h_eq (toM γ)] at htG
      exact htG.congr fun n ↦ by
        dsimp only [Function.comp_apply]
        rw [h_eq, (mem_Gamma_iff.1 (mem_GammaW2_iff.1 (hmem n))).2])
  exact congrArg ProbabilityMeasure.toMeasure hP_eq.symm

private theorem setIntegral_fst_norm_sq_le_snd {ν : Measure R2}
    {γ : Measure R4} (hγ : γ ∈ Gamma ν) {s : Set R2} (hs : MeasurableSet s) :
    ∫ z in Prod.fst ⁻¹' s, ‖z.1‖ ^ 2 ∂γ ≤ ∫ z in Prod.fst ⁻¹' s, ‖z.2‖ ^ 2 ∂γ := by
  obtain ⟨hγm, _⟩ := mem_Gamma_iff.1 hγ; have _ := hγm.isProbabilityMeasure
  have hsq_snd : Integrable (fun z : R4 ↦ ‖z.2‖ ^ 2) γ :=
    (memLp_two_iff_integrable_sq_norm continuous_snd.aestronglyMeasurable).1 hγm.memLp_snd
  have hsq_fst : Integrable (fun z : R4 ↦ ‖z.1‖ ^ 2) γ :=
    (memLp_two_iff_integrable_sq_norm continuous_fst.aestronglyMeasurable).1 hγm.memLp_fst
  have hjensen : (fun z ↦ ‖γ[Prod.snd | fstComap] z‖ ^ (2 : ℝ)) ≤ᵐ[γ]
      γ[fun z ↦ ‖z.2‖ ^ (2 : ℝ) | fstComap] :=
    Integrable.norm_condExp_rpow_le (by norm_num) (by simpa using hsq_snd)
  have hle_ae : ∀ᵐ z ∂γ, ‖z.1‖ ^ 2 ≤ γ[fun w ↦ ‖w.2‖ ^ 2 | fstComap] z := by
    filter_upwards [hγm.condExp_snd_ae_eq, hjensen] with z hz_eq hz_j
    rw [show ‖z.1‖ ^ 2 = ‖γ[Prod.snd | fstComap] z‖ ^ (2 : ℝ) by
      simpa using congrArg (fun x : R2 ↦ ‖x‖ ^ (2 : ℝ)) hz_eq.symm]
    simpa using hz_j
  exact (setIntegral_mono_ae_restrict hsq_fst.integrableOn integrable_condExp.integrableOn
    (ae_restrict_of_ae hle_ae)).trans_eq (setIntegral_condExp fstComap_le hsq_snd
      (MeasurableSpace.measurableSet_comap.2 ⟨s, hs, rfl⟩))

/-- **Lemma 1 (`\label{lem:1}`)**: `GammaW2 ν` is compact in
`TauCeti.WassersteinSpace 2 ((ℝ × ℝ) × (ℝ × ℝ))`. -/
theorem isCompact_GammaW2 (ν : TauCeti.WassersteinSpace 2 (ℝ × ℝ)) : IsCompact (GammaW2 ν) := by
  have htail : ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ≥0, ∀ γ ∈ GammaW2 ν,
      ∫⁻ z in {z : R4 | R ≤ nndist (0 : R4) z}, edist (0 : R4) z ^ (2 : ℝ≥0∞).toReal
        ∂((γ : ProbabilityMeasure R4) : Measure R4) ≤ ε := fun ε hε ↦ by
    obtain ⟨δ, _, hδ_pos, hδ_le⟩ :=
      ENNReal.lt_iff_exists_real_btwn.1 (lt_min hε (zero_lt_one : (0 : ℝ≥0∞) < 1))
    let νm : Measure R2 := (ν : ProbabilityMeasure R2)
    have hν_sq : Integrable (fun y : R2 ↦ ‖y‖ ^ 2) νm :=
      (memLp_two_iff_integrable_sq_norm continuous_id.aestronglyMeasurable).1
        ν.hasFiniteMoment.memLp_id
    let I_nu : ℝ := ∫ y, ‖y‖ ^ 2 ∂νm
    have hm_norm : ∀ c : ℝ, MeasurableSet {y : R2 | c ≤ ‖y‖} := fun c ↦
      (isClosed_le continuous_const continuous_norm).measurableSet
    have htend_tail : Tendsto (fun R : ℝ ↦ ∫ y in {y : R2 | R ≤ ‖y‖}, ‖y‖ ^ 2 ∂νm)
        atTop (𝓝 0) := by
      simp_rw [← integral_indicator (hm_norm _)]
      simpa using tendsto_integral_filter_of_dominated_convergence
        (F := fun R y ↦ {y : R2 | R ≤ ‖y‖}.indicator (fun y ↦ ‖y‖ ^ 2) y) (fun y ↦ ‖y‖ ^ 2)
        (Eventually.of_forall fun R ↦
          (continuous_id.norm.pow 2).aestronglyMeasurable.indicator (hm_norm R))
        (Eventually.of_forall fun R ↦ ae_of_all νm fun y ↦ by
          rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)]
          exact Set.indicator_le_self' (fun _ _ ↦ sq_nonneg _) _)
        hν_sq (ae_of_all νm fun y ↦ tendsto_atTop_of_eventually_const (i₀ := ‖y‖ + 1)
          fun R hR ↦ Set.indicator_of_notMem (fun (h : R ≤ ‖y‖) ↦ by linarith) _)
    have htend_sum : Tendsto
        (fun K : ℝ ↦ 2 * (I_nu / K + ∫ y in {y : R2 | Real.sqrt K ≤ ‖y‖}, ‖y‖ ^ 2 ∂νm) +
          ∫ y in {y : R2 | K ≤ ‖y‖}, ‖y‖ ^ 2 ∂νm) atTop (𝓝 0) := by
      simpa [show (2 : ℝ) * (0 + 0) + 0 = 0 by ring] using ((tendsto_const_nhds.mul
        ((tendsto_const_nhds.div_atTop tendsto_id).add
          (htend_tail.comp Real.tendsto_sqrt_atTop))).add htend_tail)
    obtain ⟨M, hM⟩ :=
      eventually_atTop.1 (htend_sum.eventually (gt_mem_nhds (ENNReal.ofReal_pos.1 hδ_pos)))
    obtain ⟨N : ℕ, hN⟩ := exists_nat_gt (max M 1); let R : ℝ≥0 := N
    have hRpos : (0 : ℝ) < R := zero_lt_one.trans_le ((le_max_right M 1).trans hN.le)
    have hRbound := (hM R ((le_max_left M 1).trans hN.le)).le
    refine ⟨R, fun γ hγ ↦ ?_⟩; let γm : Measure R4 := (γ : ProbabilityMeasure R4)
    have hγ_mem : γm ∈ Gamma νm := mem_GammaW2_iff.1 hγ
    obtain ⟨hγm, hγsnd⟩ := mem_Gamma_iff.1 hγ_mem; have _ := hγm.isProbabilityMeasure
    let s₁ : Set R2 := {x : R2 | (R : ℝ) ≤ ‖x‖}; let E : Set R4 := {z : R4 | (R : ℝ) ≤ ‖z‖}
    let E₁ : Set R4 := Prod.fst ⁻¹' s₁; let E₂ : Set R4 := Prod.snd ⁻¹' s₁
    let E_sqrt : Set R4 := Prod.snd ⁻¹' {y : R2 | Real.sqrt R ≤ ‖y‖}
    have hE_m : MeasurableSet E := (isClosed_le continuous_const continuous_norm).measurableSet
    have hE₁_m : MeasurableSet E₁ := measurable_fst (hm_norm R)
    have hE₂_m : MeasurableSet E₂ := measurable_snd (hm_norm R)
    have hE_sqrt_m : MeasurableSet E_sqrt := measurable_snd (hm_norm (Real.sqrt R))
    have hsq_fst : Integrable (fun z : R4 ↦ ‖z.1‖ ^ 2) γm :=
      (memLp_two_iff_integrable_sq_norm continuous_fst.aestronglyMeasurable).1 hγm.memLp_fst
    have hsq_snd : Integrable (fun z : R4 ↦ ‖z.2‖ ^ 2) γm :=
      (memLp_two_iff_integrable_sq_norm continuous_snd.aestronglyMeasurable).1 hγm.memLp_snd
    have hsq_id : Integrable (fun z : R4 ↦ ‖z‖ ^ 2) γm :=
      (memLp_two_iff_integrable_sq_norm continuous_id.aestronglyMeasurable).1 hγm.memLp_id
    have hmap_ind : ∀ A : Set R2, MeasurableSet A →
        ∫ z in Prod.snd ⁻¹' A, ‖z.2‖ ^ 2 ∂γm = ∫ y in A, ‖y‖ ^ 2 ∂νm := fun A hA ↦ by
      rw [← integral_indicator (measurable_snd hA), ← integral_indicator hA, ← hγsnd]
      exact (integral_map measurable_snd.aemeasurable
        ((continuous_id.norm.pow 2).aestronglyMeasurable.indicator hA)).symm
    have hstep1 : ∫ z in E, ‖z‖ ^ 2 ∂γm ≤
        2 * ∫ z in E₁, ‖z.2‖ ^ 2 ∂γm + ∫ z in E₂, ‖z.2‖ ^ 2 ∂γm := by
      have h12 : Integrable (fun w : R4 ↦ ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2) γm := hsq_fst.add hsq_snd
      have h_int := integral_mono (hsq_id.indicator hE_m)
        ((h12.indicator hE₁_m).add (hsq_snd.indicator hE₂_m)) fun z ↦ by
        dsimp only [Pi.add_apply]; by_cases hzE : z ∈ E
        · by_cases hz1 : z ∈ E₁
          · rw [Set.indicator_of_mem hzE, Set.indicator_of_mem hz1]
            have hmax : ‖z‖ ^ 2 ≤ ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := by
              rw [Prod.norm_def z]
              rcases max_choice ‖z.1‖ ‖z.2‖ with h | h <;> rw [h] <;>
                linarith [sq_nonneg ‖z.1‖, sq_nonneg ‖z.2‖]
            linarith [Set.indicator_nonneg (fun (w : R4) _ ↦ sq_nonneg ‖w.2‖) z (s := E₂)]
          · have hz2 : (R : ℝ) ≤ ‖z.2‖ := not_lt.1 fun h ↦
              (show (R : ℝ) ≤ max ‖z.1‖ ‖z.2‖ from Prod.norm_def z ▸ hzE).not_gt
                (max_lt (not_le.1 hz1) h)
            rw [Set.indicator_of_mem hzE, Set.indicator_of_notMem hz1, Set.indicator_of_mem hz2,
              show ‖z‖ = ‖z.2‖ by rw [Prod.norm_def, max_eq_right ((not_le.1 hz1).le.trans hz2)],
              zero_add]
        · rw [Set.indicator_of_notMem hzE]; exact add_nonneg
            (Set.indicator_nonneg (fun _ _ ↦ by positivity) _)
            (Set.indicator_nonneg (fun _ _ ↦ by positivity) _)
      dsimp only [Pi.add_apply] at h_int
      rw [integral_indicator hE_m, integral_add (h12.indicator hE₁_m) (hsq_snd.indicator hE₂_m),
        integral_indicator hE₁_m, integral_indicator hE₂_m] at h_int
      have hadd := integral_add hsq_fst.integrableOn hsq_snd.integrableOn (μ := γm.restrict E₁)
      linarith [h_int, hadd, setIntegral_fst_norm_sq_le_snd hγ_mem (hm_norm R)]
    have hmarkov : (R : ℝ) * γm.real E₁ ≤ I_nu / R := by
      have h_int_m := integral_mono (((integrable_const (1 : ℝ)).indicator hE₁_m).const_mul
          ((R : ℝ) ^ 2)) hsq_fst fun z ↦ by
        by_cases hz1 : z ∈ E₁
        · have hRz : (R : ℝ) ≤ ‖z.1‖ := hz1
          simp only [Set.indicator_of_mem hz1, mul_one]; nlinarith [sq_nonneg (‖z.1‖ - R)]
        · simp [hz1]
      rw [integral_const_mul, integral_indicator hE₁_m, setIntegral_const, smul_eq_mul, mul_one]
        at h_int_m
      have h_univ : ∫ z, ‖z.1‖ ^ 2 ∂γm ≤ ∫ z, ‖z.2‖ ^ 2 ∂γm := by
        simpa using setIntegral_fst_norm_sq_le_snd hγ_mem MeasurableSet.univ
      have hsnd_eq : ∫ z, ‖z.2‖ ^ 2 ∂γm = I_nu := by
        simpa using hmap_ind Set.univ MeasurableSet.univ
      rw [le_div_iff₀ hRpos]; nlinarith [h_int_m.trans (h_univ.trans_eq hsnd_eq)]
    have hstep2 : ∫ z in E₁, ‖z.2‖ ^ 2 ∂γm ≤
        I_nu / R + ∫ y in {y : R2 | Real.sqrt R ≤ ‖y‖}, ‖y‖ ^ 2 ∂νm := by
      have h_int := integral_mono (hsq_snd.indicator hE₁_m)
        (((integrable_const (R : ℝ)).indicator hE₁_m).add (hsq_snd.indicator hE_sqrt_m))
        fun z ↦ by
          dsimp only [Pi.add_apply]; by_cases hz1 : z ∈ E₁
          · rw [Set.indicator_of_mem hz1, Set.indicator_of_mem hz1]
            by_cases hz2 : ‖z.2‖ ^ 2 < R
            · linarith [Set.indicator_nonneg (fun (w : R4) _ ↦ sq_nonneg ‖w.2‖) z (s := E_sqrt)]
            · rw [Set.indicator_of_mem ((Real.sqrt_le_sqrt (not_lt.1 hz2)).trans_eq
                (Real.sqrt_sq (norm_nonneg z.2)))]; linarith
          · rw [Set.indicator_of_notMem hz1, Set.indicator_of_notMem hz1, zero_add]
            exact Set.indicator_nonneg (fun _ _ ↦ by positivity) _
      dsimp only [Pi.add_apply] at h_int
      rw [integral_indicator hE₁_m, integral_add ((integrable_const (R : ℝ)).indicator hE₁_m)
        (hsq_snd.indicator hE_sqrt_m), integral_indicator hE₁_m, setIntegral_const, smul_eq_mul,
        mul_comm, integral_indicator hE_sqrt_m, hmap_ind _ (hm_norm (Real.sqrt R))] at h_int
      linarith [h_int, hmarkov]
    have hset_eq : {z : R4 | R ≤ nndist (0 : R4) z} = E := by
      ext z; simp only [Set.mem_ofPred_eq, E]
      rw [← NNReal.coe_le_coe, coe_nndist, dist_comm, dist_zero_right]
    have hlint_eq : ∫⁻ z in E, edist (0 : R4) z ^ (2 : ℝ≥0∞).toReal ∂γm =
        ENNReal.ofReal (∫ z in E, ‖z‖ ^ 2 ∂γm) := by
      simp_rw [show ∀ z : R4, edist (0 : R4) z ^ (2 : ℝ≥0∞).toReal = ENNReal.ofReal (‖z‖ ^ 2) from
        fun z ↦ by rw [ENNReal.toReal_ofNat, edist_dist, dist_zero_left,
          ENNReal.ofReal_pow (norm_nonneg z)]; simp]
      exact (ofReal_integral_eq_lintegral_ofReal hsq_id.integrableOn
        (ae_of_all _ fun _ ↦ sq_nonneg _)).symm
    rw [hset_eq, hlint_eq]
    exact (ENNReal.ofReal_le_ofReal
      (by linarith [hstep1, hstep2, hmap_ind s₁ (hm_norm R), hRbound])).trans
        (hδ_le.le.trans (min_le_left _ _))
  open TauCeti.WassersteinSpace in
  exact (isCompact_iff_isClosed_isTightMeasureSet_and_exists_setLIntegral_edist_rpow_le
    (p := (2 : ℝ≥0∞)) (by norm_num) (0 : R4)).2 ⟨isClosed_GammaW2 ν,
      isTightMeasureSet_of_exists_setLIntegral_edist_rpow_le (0 : R4) htail, htail⟩

/-- **Lemma 1 (`\label{lem:1}`)**: `GammaW2 ν` is compact in
`TauCeti.WassersteinSpace 2 ((ℝ × ℝ) × (ℝ × ℝ))`. -/
theorem lemma_1 (ν : TauCeti.WassersteinSpace 2 (ℝ × ℝ)) : IsCompact (GammaW2 ν) :=
  isCompact_GammaW2 ν

/-- **Lemma 2 (`\label{lem:2}`)**: an optimal backward martingale transport plan for problem (5)
exists for every `ν ∈ 𝒫₂(ℝ²)`. -/
theorem lemma_2_exists_optimalPlan (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    (hν : TauCeti.HasFiniteMoment 2 ν) : ∃ γ, IsOptimalPlan ν γ := by
  let νW2 := TauCeti.WassersteinSpace.mk ⟨ν, inferInstance⟩ hν
  have hν_eq : ((νW2 : ProbabilityMeasure R2) : Measure R2) = ν :=
    congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _)
  let γ₀m : Measure R4 := (Measure.dirac (∫ y, y ∂ν)).prod ν
  have hγ₀_mem : γ₀m ∈ Gamma ν := Gamma_nonempty ν hν
  obtain ⟨hγ₀_mart, _⟩ := mem_Gamma_iff.1 hγ₀_mem; have _ := hγ₀_mart.isProbabilityMeasure
  let γ₀ := TauCeti.WassersteinSpace.mk ⟨γ₀m, inferInstance⟩ hγ₀_mart.hasFiniteMoment
  have hγ₀_eq : ((γ₀ : ProbabilityMeasure R4) : Measure R4) = γ₀m :=
    congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _)
  let F : TauCeti.WassersteinSpace 2 R4 → ℝ :=
    fun γ ↦ ∫ z, cost z.1 z.2 ∂((γ : ProbabilityMeasure R4) : Measure R4)
  have hF_cont : Continuous F := continuous_iff_seqContinuous.2 fun _ _ hlim ↦
    tendsto_integral_of_tendsto_wassersteinSpace hlim continuous_cost cost_quadratic_growth
  obtain ⟨γ_opt, hγ_opt_mem, hγ_opt_min⟩ := (isCompact_GammaW2 νW2).exists_isMinOn
    ⟨γ₀, by rw [mem_GammaW2_iff, hγ₀_eq, hν_eq]; exact hγ₀_mem⟩ hF_cont.continuousOn
  refine ⟨(γ_opt : ProbabilityMeasure R4), (isOptimalPlan_def ν _).2
    ⟨by have hm := mem_GammaW2_iff.1 hγ_opt_mem; rwa [hν_eq] at hm, fun ζ hζ ↦ ?_⟩⟩
  obtain ⟨hζm, _⟩ := mem_Gamma_iff.1 hζ; have _ := hζm.isProbabilityMeasure
  let ζW2 := TauCeti.WassersteinSpace.mk ⟨ζ, inferInstance⟩ hζm.hasFiniteMoment
  have hζ_eq : ((ζW2 : ProbabilityMeasure R4) : Measure R4) = ζ :=
    congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _)
  have hmin : F γ_opt ≤ F ζW2 := hγ_opt_min (by rw [mem_GammaW2_iff, hζ_eq, hν_eq]; exact hζ)
  dsimp only [F] at hmin; rwa [hζ_eq] at hmin

end Lemma1And2

/-! ### 4. Lemma 3 & Lemma 4: First-Order Optimality Condition (`lem:3`, `lem:4`) -/

section Lemma3And4

private theorem exists_nonatom_fst (γ : Measure R4) [IsProbabilityMeasure γ] :
    ∃ q : R2, γ.fst {q} = 0 := by
  have _ : IsProbabilityMeasure γ.fst :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  obtain ⟨q, hq⟩ := Set.nonempty_compl (s := {x : R2 | 0 < γ.fst {x}}).2 fun h ↦
    not_countable_univ (h ▸ Measure.countable_meas_pos_of_disjoint_iUnion
      (fun _ ↦ measurableSet_singleton _) (fun _ _ hxy ↦ Set.disjoint_singleton.2 hxy))
  exact ⟨q, le_antisymm (not_lt.1 hq) bot_le⟩

private theorem integrable_bdd_mul_prod {γ : Measure R4} {W : R4 → ℝ} {K : ℝ}
    (hW_meas : AEStronglyMeasurable W γ) (hW_bdd : ∀ᵐ z ∂γ, 0 ≤ W z ∧ W z ≤ K)
    {f g : R4 → ℝ} (hf : MemLp f 2 γ) (hg : MemLp g 2 γ) :
    Integrable (fun z ↦ W z * (f z * g z)) γ := by
  refine ((hf.integrable_mul hg).abs.const_mul K).mono'
    (hW_meas.mul (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)) ?_
  filter_upwards [hW_bdd] with z ⟨h0, hK⟩
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
  exact mul_le_mul_of_nonneg_right hK (abs_nonneg _)

private theorem integral_clm_fst_mul_condExp {γ : Measure R4} [IsProbabilityMeasure γ]
    {V : R4 → ℝ} (hVz : MemLp (fun z ↦ V z • z.2) 2 γ) (p₁ p₂ : R2 →L[ℝ] ℝ)
    (hp₁ : MemLp (fun z ↦ p₁ z.1) 2 γ) :
    ∫ z, p₁ z.1 * p₂ (γ[fun w ↦ V w • w.2 | fstComap] z) ∂γ =
      ∫ z, V z * (p₁ z.1 * p₂ z.2) ∂γ := by
  have hce : (fun z ↦ p₂ (γ[fun w ↦ V w • w.2 | fstComap] z)) =ᵐ[γ]
      γ[fun z ↦ p₂ (V z • z.2) | fstComap] :=
    p₂.comp_condExp_comm (hVz.integrable one_le_two) (m := fstComap)
  refine (integral_congr_ae (hce.mono fun z hz ↦ congrArg (p₁ z.1 * ·) hz)).trans ?_
  refine (integral_mul_condExp_fst_eq (p₁.continuous.measurable.comp
    fstComap_measurable_fst).stronglyMeasurable hp₁ (p₂.comp_memLp' hVz)).trans ?_
  exact integral_congr_ae (ae_of_all γ fun z ↦ by
    dsimp only [Function.comp_apply]; rw [p₂.map_smul, smul_eq_mul]; ring)

private theorem setIntegral_withDensity_one_sub_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {γ : Measure R4} [IsProbabilityMeasure γ]
    {V : R4 → ℝ} {ε : ℝ} (hV_m : Measurable V) (hV_int : Integrable V γ)
    (hbd : ∀ z, 1 / 2 ≤ 1 - ε * V z ∧ 1 - ε * V z ≤ 1)
    {f : R4 → E} (hf_m : StronglyMeasurable[fstComap] f) (hf_int : Integrable f γ)
    {S : Set R4} (hS : MeasurableSet[fstComap] S) :
    ∫ z in S, f z ∂(γ.withDensity (fun z ↦ ENNReal.ofReal (1 - ε * V z))) =
      ∫ z in S, (1 - ε * γ[V | fstComap] z) • f z ∂γ := by
  have hdm : Measurable (fun z ↦ ENNReal.ofReal (1 - ε * V z)) :=
    (measurable_const.sub (hV_m.const_mul ε)).ennreal_ofReal
  have hpi : Integrable (fun z ↦ (1 - ε * V z) • f z) γ := by
    refine hf_int.norm.mono' ((measurable_const.sub (hV_m.const_mul ε)).aestronglyMeasurable.smul
      (hf_m.mono fstComap_le).aestronglyMeasurable) (ae_of_all γ fun z ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [(hbd z).1])]
    exact mul_le_of_le_one_left (norm_nonneg _) (hbd z).2
  have hce : γ[fun u ↦ 1 - ε * V u | fstComap] =ᵐ[γ] fun u ↦ 1 - ε * γ[V | fstComap] u := by
    filter_upwards [condExp_sub (integrable_const (1 : ℝ)) (hV_int.const_mul ε) fstComap,
      condExp_smul (μ := γ) ε V fstComap] with z h1 h2
    change γ[(fun _ ↦ (1 : ℝ)) - fun u ↦ ε * V u | fstComap] z = _
    rw [h1, Pi.sub_apply, condExp_const fstComap_le (1 : ℝ),
      show γ[fun u ↦ ε * V u | fstComap] z = ε * γ[V | fstComap] z from h2]
  have hpull := condExp_smul_of_aestronglyMeasurable_right
    ((integrable_const (1 : ℝ)).sub (hV_int.const_mul ε)) hpi hf_m.aestronglyMeasurable
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul hdm
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) f (fstComap_le _ hS),
    setIntegral_congr_ae (fstComap_le _ hS) (ae_of_all γ fun z _ ↦ by
      rw [ENNReal.toReal_ofReal (by linarith [(hbd z).1])]),
    ← setIntegral_condExp fstComap_le hpi hS]
  refine setIntegral_congr_ae (fstComap_le _ hS) ?_
  filter_upwards [hpull, hce] with z hz1 hz2 _
  change γ[((fun _ ↦ (1 : ℝ)) - fun w ↦ ε * V w) • f | fstComap] z = _
  rw [hz1]; change γ[fun u ↦ 1 - ε * V u | fstComap] z • f z = _; rw [hz2]

private theorem lemma_3_boundedDensity {ν : Measure R2} {γ : Measure R4}
    (hopt : IsOptimalPlan ν γ) {V : R4 → ℝ} {K : ℝ} (hV_meas : Measurable V)
    (hV_bdd : ∀ z, 0 ≤ V z ∧ V z ≤ K) {η : Measure R4} [IsProbabilityMeasure η]
    (hη_dens : η = γ.withDensity (fun z ↦ ENNReal.ofReal (V z))) :
    ∫ z, cost z.1 z.2 ∂η ≤ ∫ z, z.2.1 * z.2.2 ∂η - (∫ z, z.2.1 ∂η) * (∫ z, z.2.2 ∂η) := by
  obtain ⟨hγ_mem, _⟩ := (isOptimalPlan_def ν γ).1 hopt
  obtain ⟨hγm, hγsnd⟩ := mem_Gamma_iff.1 hγ_mem; have _ := hγm.isProbabilityMeasure
  have _ : IsProbabilityMeasure ν :=
    hγsnd ▸ (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
  let K' : ℝ := max K 1
  have hV_bdd' : ∀ z, 0 ≤ V z ∧ V z ≤ K' := fun z ↦
    ⟨(hV_bdd z).1, (hV_bdd z).2.trans (le_max_left K 1)⟩
  have hη_mom : TauCeti.HasFiniteMoment 2 η :=
    hη_dens ▸ hasFiniteMoment_withDensity_ofReal_le hγm.hasFiniteMoment (fun z ↦ (hV_bdd' z).2)
  have hη_snd_int := integrable_snd_of_mom hη_mom
  have hη_cost_int := integrable_of_quadratic_growth hη_mom
    continuous_cost.aestronglyMeasurable cost_quadratic_growth
  have hη_snd_mem := (ContinuousLinearMap.snd ℝ R2 R2).comp_memLp' hη_mom.memLp_id
  have hη_snd_prod_int : Integrable (fun z : R4 ↦ z.2.1 * z.2.2) η :=
    integrable_mul' (memLp_proj1 hη_snd_mem) (memLp_proj2 hη_snd_mem)
  obtain ⟨q, hq_atom⟩ := exists_nonatom_fst γ
  have hae_neq : ∀ᵐ z ∂γ, z.1 ≠ q := by
    rw [ae_iff, show {z : R4 | ¬ z.1 ≠ q} = Prod.fst ⁻¹' {q} by ext; simp,
      ← Measure.map_apply measurable_fst (measurableSet_singleton q)]; exact hq_atom
  have hf1 := memLp_proj1 hγm.memLp_fst; have hf2 := memLp_proj2 hγm.memLp_fst
  have hs1 := memLp_proj1 hγm.memLp_snd; have hs2 := memLp_proj2 hγm.memLp_snd
  have hV_int : Integrable V γ := (integrable_const K').mono' hV_meas.aestronglyMeasurable
    (ae_of_all γ fun z ↦ by rw [Real.norm_of_nonneg (hV_bdd' z).1]; exact (hV_bdd' z).2)
  have hVz_memLp : MemLp (fun z : R4 ↦ V z • z.2) 2 γ :=
    (hγm.memLp_snd.norm.const_mul K').mono' (hV_meas.smul measurable_snd).aestronglyMeasurable
      (ae_of_all γ fun z ↦ by
        rw [norm_smul, Real.norm_of_nonneg (hV_bdd' z).1]
        exact mul_le_mul_of_nonneg_right (hV_bdd' z).2 (norm_nonneg _))
  have hVz_int := hVz_memLp.integrable one_le_two
  let U : R4 → ℝ := γ[V | fstComap]
  let R : R4 → R2 := γ[fun z ↦ V z • z.2 | fstComap]
  let m : R2 := ∫ z, z.2 ∂η
  have hR_memLp : MemLp R 2 γ := hVz_memLp.condExp one_le_two
  have hR_int := hR_memLp.integrable one_le_two
  have hU_nonneg : ∀ᵐ z ∂γ, 0 ≤ U z := condExp_nonneg (ae_of_all γ fun z ↦ (hV_bdd' z).1)
  have hU_le : ∀ᵐ z ∂γ, U z ≤ K' := (condExp_mono (m := fstComap) hV_int (integrable_const K')
    (ae_of_all γ fun z ↦ (hV_bdd' z).2)).mono fun z hz ↦
      hz.trans_eq (congrFun (condExp_const fstComap_le K' (μ := γ)) z)
  have hR1 := memLp_proj1 hR_memLp; have hR2 := memLp_proj2 hR_memLp
  let C_rem : R4 → ℝ := fun z ↦ 2 * (|(R z).1 * (R z).2| +
    K' * (K' * |z.1.1 * z.1.2| + |z.1.1 * (R z).2| + |z.1.2 * (R z).1|))
  have hC_rem_int : Integrable C_rem γ := ((integrable_mul' hR1 hR2).abs.add
    ((((integrable_mul' hf1 hf2).abs.const_mul K').add (integrable_mul' hf1 hR2).abs).add
      (integrable_mul' hf2 hR1).abs |>.const_mul K')).const_mul 2
  let M_rem : ℝ := ∫ z, C_rem z ∂γ
  have hM_rem_nonneg : 0 ≤ M_rem := integral_nonneg fun z ↦ by dsimp [C_rem]; positivity
  let gL : R4 → ℝ := fun z ↦ z.1.1 * z.1.2 * U z - z.1.1 * (R z).2 - z.1.2 * (R z).1
  let L : ℝ := m.1 * m.2 + ∫ z, gL z ∂γ
  have h_eps_ineq : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / (2 * K') → L ≤ ε * M_rem := fun ε hε_pos hε_le ↦ by
    have hεK : ε * K' ≤ 1 / 2 := by linarith [(le_div_iff₀ (by positivity : 0 < 2 * K')).1 hε_le]
    have hdens_bounds : ∀ z, 1 / 2 ≤ 1 - ε * V z ∧ 1 - ε * V z ≤ 1 := fun z ↦
      ⟨by nlinarith [(hV_bdd' z).2], by linarith [mul_nonneg hε_pos.le (hV_bdd' z).1]⟩
    have hU_bounds : ∀ᵐ z ∂γ, 1 / 2 ≤ 1 - ε * U z ∧ 1 - ε * U z ≤ 1 :=
      (hU_nonneg.and hU_le).mono fun z ⟨h0, hK⟩ ↦
        ⟨by nlinarith, by linarith [mul_nonneg hε_pos.le h0]⟩
    have hdens_m : Measurable (fun z ↦ ENNReal.ofReal (1 - ε * V z)) :=
      (measurable_const.sub (hV_meas.const_mul ε)).ennreal_ofReal
    let γ₀ := γ.withDensity (fun z ↦ ENNReal.ofReal (1 - ε * V z))
    let ζ := (Measure.dirac q).prod η.snd; let γtilde := γ₀ + ENNReal.ofReal ε • ζ
    have _ : IsProbabilityMeasure η.snd :=
      (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
    have hγ₀_le : γ₀ ≤ γ := (withDensity_mono
      (ae_of_all γ fun z ↦ ENNReal.ofReal_le_one.2 (hdens_bounds z).2)).trans_eq (by simp)
    have _ := isFiniteMeasure_of_le γ hγ₀_le
    have _ := Measure.smul_finite ζ (c := ENNReal.ofReal ε) ENNReal.ofReal_ne_top
    have hγtilde_snd : γtilde.snd = ν := by
      ext B hB
      have h2 : ζ (Prod.snd ⁻¹' B) = η (Prod.snd ⁻¹' B) := by
        rw [← Measure.map_apply measurable_snd hB, ← Measure.snd, Measure.snd_prod, Measure.snd,
          Measure.map_apply measurable_snd hB]
      have h3 : ENNReal.ofReal ε * η (Prod.snd ⁻¹' B) =
          ∫⁻ z in Prod.snd ⁻¹' B, ENNReal.ofReal (ε * V z) ∂γ := by
        rw [hη_dens, withDensity_apply _ (measurable_snd hB),
          ← lintegral_const_mul _ hV_meas.ennreal_ofReal]
        exact setLIntegral_congr_fun (measurable_snd hB)
          fun z _ ↦ (ENNReal.ofReal_mul hε_pos.le).symm
      rw [Measure.snd, Measure.map_apply measurable_snd hB, add_apply, smul_apply,
        withDensity_apply _ (measurable_snd hB), smul_eq_mul, h2, h3,
        ← lintegral_add_left hdens_m,
        show (fun z ↦ ENNReal.ofReal (1 - ε * V z) + ENNReal.ofReal (ε * V z)) = fun _ ↦ 1 from
          funext fun z ↦ by rw [← ENNReal.ofReal_add (by linarith [(hdens_bounds z).1])
            (mul_nonneg hε_pos.le (hV_bdd' z).1)]; simp,
        setLIntegral_one, ← Measure.map_apply measurable_snd hB, ← Measure.snd, hγsnd]
    have _ : IsProbabilityMeasure γtilde := ⟨by
      simpa [Measure.snd, Measure.map_apply measurable_snd MeasurableSet.univ, measure_univ] using
        congrArg (· Set.univ) hγtilde_snd⟩
    have hηsnd_mom : TauCeti.HasFiniteMoment 2 η.snd := hasFiniteMoment_of_memLp_id <|
      (memLp_map_measure_iff measurable_id.aestronglyMeasurable
        measurable_snd.aemeasurable).2 hη_snd_mem
    have hζ_mom : TauCeti.HasFiniteMoment 2 ζ := hasFiniteMoment_prod_of_memLp
      ((TauCeti.hasFiniteMoment_dirac 2 q).memLp_id.comp_measurePreserving
        ⟨measurable_fst, Measure.fst_prod⟩)
      (hηsnd_mom.memLp_id.comp_measurePreserving ⟨measurable_snd, Measure.snd_prod⟩)
    have hγtilde_mom : TauCeti.HasFiniteMoment 2 γtilde :=
      let ⟨x₀, hx₀⟩ := TauCeti.hasFiniteMoment_def.1 hγm.hasFiniteMoment
      (TauCeti.hasFiniteMoment_def.2 ⟨x₀, hx₀.mono_measure hγ₀_le⟩).add_measure
        (hζ_mom.smul_measure ENNReal.ofReal_ne_top)
    have hγtilde_snd_int := integrable_snd_of_mom hγtilde_mom
    let Xexpr : R4 → R2 := fun z ↦ if z.1 = q then m else (1 - ε * U z)⁻¹ • (z.1 - ε • R z)
    have hX_m₁ : StronglyMeasurable[fstComap] Xexpr := StronglyMeasurable.ite
      (MeasurableSpace.measurableSet_comap.2 ⟨{q}, measurableSet_singleton q, rfl⟩)
      stronglyMeasurable_const ((measurable_const.sub (measurable_const.mul
        (stronglyMeasurable_condExp (m := fstComap) (f := V) (μ := γ)).measurable)).inv
        |>.stronglyMeasurable.smul (fstComap_measurable_fst.stronglyMeasurable.sub
          ((stronglyMeasurable_condExp (m := fstComap) (f := fun z ↦ V z • z.2)
            (μ := γ)).const_smul ε)))
    have hX_meas : Measurable Xexpr := (hX_m₁.mono fstComap_le).measurable
    have hX_memLp_γ : MemLp Xexpr 2 γ := by
      refine ((hγm.memLp_fst.norm.add (hR_memLp.norm.const_mul ε)).const_mul 2).mono'
        (hX_m₁.mono fstComap_le).aestronglyMeasurable ?_
      filter_upwards [hae_neq, hU_bounds] with z hzq hUb
      simp only [Xexpr, hzq, ↓reduceIte, norm_smul, Real.norm_eq_abs]
      have hinv : |(1 - ε * U z)⁻¹| ≤ 2 := by
        rw [abs_inv, abs_of_pos (show 0 < 1 - ε * U z by linarith [hUb.1])]
        exact inv_le_of_inv_le₀ (by norm_num) (by linarith [hUb.1])
      have hdiff : ‖z.1 - ε • R z‖ ≤ ‖z.1‖ + ε * ‖R z‖ :=
        (norm_sub_le _ _).trans_eq (by rw [norm_smul, Real.norm_of_nonneg hε_pos.le])
      dsimp only [Pi.add_apply]; exact mul_le_mul hinv hdiff (norm_nonneg _) (by norm_num)
    have hζ_fst_eq : ∀ᵐ z ∂ζ, z.1 = q := by
      rw [ae_iff, show {z : R4 | ¬ z.1 = q} = Prod.fst ⁻¹' {q}ᶜ by ext; simp, ← Measure.map_apply
        measurable_fst (measurableSet_singleton q).compl, ← Measure.fst, Measure.fst_prod]; simp
    have hX_memLp_ζ : MemLp Xexpr 2 ζ :=
      (memLp_const m).ae_eq (hζ_fst_eq.mono fun z hz ↦ by simp [Xexpr, hz])
    have hX_memLp_γtilde : MemLp Xexpr 2 γtilde :=
      (hX_memLp_γ.mono_measure hγ₀_le).add_measure (hX_memLp_ζ.smul_measure ENNReal.ofReal_ne_top)
    have hX_int_γtilde := hX_memLp_γtilde.integrable one_le_two
    have hX_int_γ := hX_memLp_γ.integrable one_le_two
    have hX_condExp : Xexpr =ᵐ[γtilde] γtilde[Prod.snd | fstComap] := by
      refine ae_eq_condExp_of_forall_setIntegral_eq fstComap_le hγtilde_snd_int
        (fun _ _ _ ↦ hX_int_γtilde.integrableOn) (fun s hs _ ↦ ?_) hX_m₁.aestronglyMeasurable
      obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hs
      let S : Set R4 := Prod.fst ⁻¹' B; have hS_m : MeasurableSet S := measurable_fst hB
      have hsplit (g : R4 → R2) (hgγ : Integrable g γ) (hgζ : Integrable g ζ) :
          ∫ z in S, g z ∂γtilde = ∫ z in S, g z ∂γ₀ + ε • ∫ z in S, g z ∂ζ := by
        rw [show ∫ z in S, g z ∂γtilde = ∫ z, g z ∂γtilde.restrict S from rfl,
          Measure.restrict_add, Measure.restrict_smul,
          integral_add_measure (hgγ.mono_measure hγ₀_le).integrableOn
            (hgζ.integrableOn.smul_measure ENNReal.ofReal_ne_top),
          integral_smul_measure, ENNReal.toReal_ofReal hε_pos.le]
      have hζ_eq : ∫ z in S, Xexpr z ∂ζ = ∫ z in S, z.2 ∂ζ := by
        rw [setIntegral_congr_ae hS_m (hζ_fst_eq.mono fun z hz _ ↦ show Xexpr z = m from by
          simp [Xexpr, hz]), setIntegral_const]
        by_cases hqB : q ∈ B
        · have hS_ae : ∀ᵐ z ∂ζ, z ∈ S := hζ_fst_eq.mono fun z hz ↦ by simpa [S] using hz ▸ hqB
          have hζS : ζ S = 1 := by
            have hadd := measure_add_measure_compl hS_m (μ := ζ)
            rwa [show ζ Sᶜ = 0 from ae_iff.1 hS_ae, add_zero, measure_univ] at hadd
          have h_snd_S : ∫ z in S, z.2 ∂ζ = m := by
            rw [← integral_indicator hS_m,
              integral_congr_ae (hS_ae.mono fun z hz ↦ Set.indicator_of_mem hz _),
              ← integral_map measurable_snd.aemeasurable continuous_id.aestronglyMeasurable
                (f := fun y : R2 ↦ y), ← Measure.snd, Measure.snd_prod, Measure.snd]
            exact integral_map measurable_snd.aemeasurable continuous_id.aestronglyMeasurable
          simp [Measure.real, hζS, h_snd_S]
        · have hS_null : ζ S = 0 := measure_mono_null (fun z hzS ↦ show z.1 ≠ q from fun hq ↦
            hqB (by simpa [S, hq] using hzS)) (ae_iff.1 hζ_fst_eq)
          simp [Measure.real, hS_null, setIntegral_measure_zero _ hS_null]
      have hγ₀_eq : ∫ z in S, Xexpr z ∂γ₀ = ∫ z in S, z.2 ∂γ₀ := by
        have hlhs : ∫ z in S, Xexpr z ∂γ₀ = ∫ z in S, (z.1 - ε • R z) ∂γ := by
          rw [setIntegral_withDensity_one_sub_smul hV_meas hV_int hdens_bounds hX_m₁ hX_int_γ hs]
          refine setIntegral_congr_ae hS_m ?_
          filter_upwards [hae_neq, hU_bounds] with z hzq hUb _
          simp only [Xexpr, hzq, ↓reduceIte, smul_smul]
          rw [show 1 - ε * γ[V | fstComap] z = 1 - ε * U z from rfl,
            mul_inv_cancel₀ (by linarith [hUb.1]), one_smul]
        have hrhs : ∫ z in S, z.2 ∂γ₀ = ∫ z in S, (z.1 - ε • R z) ∂γ := by
          have hVz_ε : Integrable (fun z ↦ ε • (V z • z.2)) γ := hVz_int.smul ε
          have hR_ε : Integrable (fun z ↦ ε • R z) γ := hR_int.smul ε
          have hsub_fn : (fun z : R4 ↦ (1 - ε * V z) • z.2) =
              fun z ↦ z.2 - ε • (V z • z.2) := funext fun z ↦ by rw [sub_smul, one_smul, mul_smul]
          rw [setIntegral_withDensity_eq_setIntegral_toReal_smul hdens_m
              (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) Prod.snd hS_m,
            setIntegral_congr_ae hS_m (ae_of_all γ fun z _ ↦ by
              rw [ENNReal.toReal_ofReal (by linarith [(hdens_bounds z).1])]),
            hsub_fn, integral_sub hγm.integrable_snd.integrableOn hVz_ε.integrableOn]
          have h1 : ∫ z in S, z.2 ∂γ = ∫ z in S, z.1 ∂γ := by
            rw [← setIntegral_condExp fstComap_le hγm.integrable_snd hs]
            exact setIntegral_congr_ae hS_m (hγm.condExp_snd_ae_eq.mono fun z hz _ ↦ hz)
          have h2 : ∫ z in S, ε • (V z • z.2) ∂γ = ∫ z in S, ε • R z ∂γ := by
            rw [integral_smul, integral_smul, ← setIntegral_condExp fstComap_le hVz_int hs]
          rw [h1, h2, ← integral_sub hγm.integrable_fst.integrableOn hR_ε.integrableOn]
        rw [hlhs, hrhs]
      rw [hsplit Xexpr hX_int_γ (hX_memLp_ζ.integrable one_le_two),
        hsplit Prod.snd hγm.integrable_snd (integrable_snd_of_mom hζ_mom), hγ₀_eq, hζ_eq]
    let T : R4 → R4 := fun z ↦ (Xexpr z, z.2)
    have hT_meas : Measurable T := hX_meas.prodMk measurable_snd; let γhat := γtilde.map T
    have _ : IsProbabilityMeasure γhat :=
      (Measure.isProbabilityMeasure_map_iff hT_meas.aemeasurable).2 inferInstance
    have hγhat_mom : TauCeti.HasFiniteMoment 2 γhat := by
      have hT_memLp : MemLp T 2 γtilde := by
        refine (hX_memLp_γtilde.norm.add hγtilde_mom.memLp_id.norm).mono'
          hT_meas.aestronglyMeasurable (ae_of_all γtilde fun z ↦ ?_)
        dsimp only [Pi.add_apply]; rw [Prod.norm_def]
        exact max_le (le_add_of_nonneg_right (norm_nonneg _))
          ((Prod.norm_def z ▸ le_max_right _ _).trans (le_add_of_nonneg_left (norm_nonneg _)))
      exact hasFiniteMoment_of_memLp_id ((memLp_map_measure_iff
        measurable_id.aestronglyMeasurable hT_meas.aemeasurable).2 hT_memLp)
    have hγhat_mem : γhat ∈ Gamma ν := by
      refine mem_Gamma_iff.2 ⟨(isMartingaleMeasure_iff_integral_continuous_bdd γhat).2
        ⟨inferInstance, hγhat_mom, fun f hf ⟨C, hC⟩ ↦ ?_⟩, ?_⟩
      · have hdiff_int := hγtilde_snd_int.sub hX_int_γtilde
        have hint_comp : Integrable (fun z ↦ f (Xexpr z) • (z.2 - Xexpr z)) γtilde := by
          refine (hdiff_int.norm.const_mul C).mono' ((hf.measurable.comp hX_meas).smul
            (measurable_snd.sub hX_meas)).aestronglyMeasurable (ae_of_all γtilde fun z ↦ ?_)
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
        have hmap_f :
            ∫ z, f z.1 • (z.2 - z.1) ∂γhat = ∫ z, f (Xexpr z) • (z.2 - Xexpr z) ∂γtilde :=
          integral_map hT_meas.aemeasurable ((hf.comp continuous_fst).smul
            (continuous_snd.sub continuous_fst)).aestronglyMeasurable
        have hfT_m₁ : StronglyMeasurable[fstComap] (fun z ↦ f (Xexpr z)) :=
          (hf.measurable.comp hX_m₁.measurable).stronglyMeasurable
        have hce_diff : γtilde[fun z ↦ z.2 - Xexpr z | fstComap] =ᵐ[γtilde] 0 := by
          filter_upwards [condExp_sub hγtilde_snd_int hX_int_γtilde fstComap, hX_condExp]
            with z hz hzX
          change γtilde[Prod.snd - Xexpr | fstComap] z = 0
          rw [hz, Pi.sub_apply, condExp_of_stronglyMeasurable fstComap_le hX_m₁ hX_int_γtilde,
            ← hzX, sub_self]
        rw [hmap_f, ← integral_condExp fstComap_le]; refine integral_eq_zero_of_ae ?_
        filter_upwards [condExp_smul_of_aestronglyMeasurable_left hfT_m₁.aestronglyMeasurable
          hint_comp hdiff_int, hce_diff] with z hz1 hz2
        change γtilde[(fun w ↦ f (Xexpr w)) • (fun w ↦ w.2 - Xexpr w) | fstComap] z = 0
        rw [hz1]; change f (Xexpr z) • γtilde[fun w ↦ w.2 - Xexpr w | fstComap] z = 0
        rw [show γtilde[fun w ↦ w.2 - Xexpr w | fstComap] z = 0 from hz2, smul_zero]
      · rw [Measure.snd, Measure.map_map measurable_snd hT_meas]; exact hγtilde_snd
    have hopt_ineq := (isOptimalPlan_iff_max_fst_prod hγ_mem).1 hopt γhat hγhat_mem
    have hlhs_map : ∫ w, w.1.1 * w.1.2 ∂γhat = ∫ z, (Xexpr z).1 * (Xexpr z).2 ∂γtilde :=
      integral_map hT_meas.aemeasurable ((continuous_fst.comp continuous_fst).mul
        (continuous_snd.comp continuous_fst)).aestronglyMeasurable
    have hXX_int_γ := integrable_mul' (memLp_proj1 hX_memLp_γ) (memLp_proj2 hX_memLp_γ)
    have hXX_int_ζ := integrable_mul' (memLp_proj1 hX_memLp_ζ) (memLp_proj2 hX_memLp_ζ)
    have hlhs_split : ∫ z, (Xexpr z).1 * (Xexpr z).2 ∂γtilde =
        ∫ z, (Xexpr z).1 * (Xexpr z).2 ∂γ₀ + ε * (m.1 * m.2) := by
      have h_eq_m : (fun z ↦ (Xexpr z).1 * (Xexpr z).2) =ᵐ[ζ] fun _ ↦ m.1 * m.2 :=
        hζ_fst_eq.mono fun z hz ↦ by simp [Xexpr, hz]
      rw [integral_add_measure (hXX_int_γ.mono_measure hγ₀_le)
          (hXX_int_ζ.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure,
        ENNReal.toReal_ofReal hε_pos.le, smul_eq_mul, integral_congr_ae h_eq_m,
        integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
    let Q : R4 → ℝ := fun z ↦ ((z.1.1 - ε * (R z).1) * (z.1.2 - ε * (R z).2)) / (1 - ε * U z)
    have hγ₀_pull : ∫ z, (Xexpr z).1 * (Xexpr z).2 ∂γ₀ = ∫ z, Q z ∂γ := by
      have hXX_m₁ : StronglyMeasurable[fstComap] (fun z ↦ (Xexpr z).1 * (Xexpr z).2) :=
        (continuous_fst.comp_stronglyMeasurable hX_m₁).mul
          (continuous_snd.comp_stronglyMeasurable hX_m₁)
      rw [← setIntegral_univ, setIntegral_withDensity_one_sub_smul hV_meas hV_int hdens_bounds
        hXX_m₁ hXX_int_γ MeasurableSet.univ, setIntegral_univ]
      refine integral_congr_ae ?_; filter_upwards [hae_neq, hU_bounds] with z hzq hUb
      simp only [Xexpr, hzq, ↓reduceIte, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
        Prod.snd_sub, smul_eq_mul, Q]
      rw [show 1 - ε * γ[V | fstComap] z = 1 - ε * U z from rfl]
      field_simp [show 1 - ε * U z ≠ 0 by linarith [hUb.1]]
    let D : R4 → ℝ := fun z ↦ Q z - z.1.1 * z.1.2 - ε * gL z
    have hL_int : Integrable gL γ := (((integrable_bdd_mul_prod
      (stronglyMeasurable_condExp.mono fstComap_le).aestronglyMeasurable
      (hU_nonneg.and hU_le) hf1 hf2).congr (ae_of_all γ fun z ↦ mul_comm _ _)).sub
        (integrable_mul' hf1 hR2)).sub (integrable_mul' hf2 hR1)
    have hQ_int : Integrable Q γ := by
      have hn1 := hf1.sub (hR1.const_mul ε); have hn2 := hf2.sub (hR2.const_mul ε)
      have hden_m : AEStronglyMeasurable (fun z ↦ (1 - ε * U z)⁻¹) γ :=
        (measurable_const.sub (measurable_const.mul
          (stronglyMeasurable_condExp.mono fstComap_le).measurable)).inv.aestronglyMeasurable
      refine ((hn1.integrable_mul hn2).abs.const_mul 2).mono'
        (((hn1.aestronglyMeasurable.mul hn2.aestronglyMeasurable).mul hden_m).congr
          (ae_of_all γ fun z ↦ (div_eq_mul_inv _ _).symm)) ?_
      filter_upwards [hU_bounds] with z hUb
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (show 0 < 1 - ε * U z by linarith [hUb.1]),
        div_eq_mul_inv, mul_comm 2]
      exact mul_le_mul_of_nonneg_left
        (inv_le_of_inv_le₀ (by norm_num) (by linarith [hUb.1])) (abs_nonneg _)
    have hD_int : Integrable D γ := (hQ_int.sub hγm.integrable_fst_prod).sub (hL_int.const_mul ε)
    have hD_bound : ∀ᵐ z ∂γ, |D z| ≤ ε ^ 2 * C_rem z := by
      filter_upwards [hU_bounds, hU_nonneg, hU_le] with z hUb h0 hK
      have hden : 0 < 1 - ε * U z := by linarith [hUb.1]
      have hD_eq : D z = ε ^ 2 * ((R z).1 * (R z).2 + U z * gL z) / (1 - ε * U z) := by
        dsimp [D, Q, gL]; field_simp [hden.ne']; ring
      rw [hD_eq, abs_div, abs_mul, abs_sq, abs_of_pos hden, div_eq_mul_inv]
      have hinv : (1 - ε * U z)⁻¹ ≤ 2 := inv_le_of_inv_le₀ (by norm_num) (by linarith [hUb.1])
      have h1 : |z.1.1 * z.1.2 * U z| ≤ K' * |z.1.1 * z.1.2| := by
        rw [abs_mul, abs_of_nonneg h0, mul_comm]
        exact mul_le_mul_of_nonneg_right hK (abs_nonneg _)
      have hmul :
          |U z * gL z| ≤ K' * (K' * |z.1.1 * z.1.2| + |z.1.1 * (R z).2| + |z.1.2 * (R z).1|) := by
        rw [abs_mul, abs_of_nonneg h0]
        refine mul_le_mul hK ?_ (abs_nonneg _) (by positivity)
        dsimp [gL]
        linarith [abs_sub (z.1.1 * z.1.2 * U z - z.1.1 * (R z).2) (z.1.2 * (R z).1),
          abs_sub (z.1.1 * z.1.2 * U z) (z.1.1 * (R z).2)]
      have hnum : |(R z).1 * (R z).2 + U z * gL z| ≤ C_rem z / 2 := by
        have := abs_add_le ((R z).1 * (R z).2) (U z * gL z); dsimp [C_rem]; linarith
      calc ε ^ 2 * |(R z).1 * (R z).2 + U z * gL z| * (1 - ε * U z)⁻¹
          ≤ ε ^ 2 * (C_rem z / 2) * 2 := by gcongr
        _ = ε ^ 2 * C_rem z := by ring
    have hD_int_ge : -(ε ^ 2 * M_rem) ≤ ∫ z, D z ∂γ := by
      simpa [M_rem, integral_neg, integral_const_mul] using integral_mono_ae
        (hC_rem_int.const_mul (ε ^ 2)).neg hD_int (hD_bound.mono fun z hz ↦ (abs_le.1 hz).1)
    have h_diff_eq : ∫ z, (Xexpr z).1 * (Xexpr z).2 ∂γtilde - ∫ z, z.1.1 * z.1.2 ∂γ =
        ε * L + ∫ z, D z ∂γ := by
      rw [hlhs_split, hγ₀_pull]; have hsub1 := integral_sub hQ_int hγm.integrable_fst_prod
      have hsub2 := integral_sub (hQ_int.sub hγm.integrable_fst_prod) (hL_int.const_mul ε)
      dsimp [D, L] at hsub2 ⊢; rw [integral_const_mul] at hsub2; linarith [hsub1, hsub2]
    exact (mul_le_mul_iff_right₀ hε_pos).1 (by
      nlinarith [hD_int_ge, h_diff_eq, show ∫ z, (Xexpr z).1 * (Xexpr z).2 ∂γtilde ≤
        ∫ z, z.1.1 * z.1.2 ∂γ from hlhs_map ▸ hopt_ineq])
  have hL_nonpos : L ≤ 0 := by
    by_contra hL_pos; push Not at hL_pos
    let ε := min (1 / (2 * K')) (L / (2 * (M_rem + 1)))
    have h1 := h_eps_ineq ε
      (lt_min (by positivity) (div_pos hL_pos (by positivity))) (min_le_left _ _)
    have h2 : ε * M_rem ≤ (L / (2 * (M_rem + 1))) * M_rem :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hM_rem_nonneg
    have h3 : (L / (2 * (M_rem + 1))) * M_rem < L := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  have h12_V := integrable_bdd_mul_prod hV_meas.aestronglyMeasurable (ae_of_all γ hV_bdd') hf1 hf2
  have hU_int_eq : ∫ z, z.1.1 * z.1.2 * U z ∂γ = ∫ z, V z * (z.1.1 * z.1.2) ∂γ := by
    have hpull := condExp_mul_of_stronglyMeasurable_left
      ((measurable_fst.mul measurable_snd).comp fstComap_measurable_fst).stronglyMeasurable
      (h12_V.congr (ae_of_all γ fun z ↦ mul_comm _ _)) hV_int
    rw [show (fun z ↦ z.1.1 * z.1.2 * U z) =
        ((Prod.fst * Prod.snd) ∘ Prod.fst) * γ[V | fstComap] from rfl,
      integral_congr_ae (hpull.mono fun _ hz ↦ hz.symm), integral_condExp fstComap_le]
    exact integral_congr_ae (ae_of_all γ fun _ ↦ mul_comm _ _)
  have hR2_int_eq : ∫ z, z.1.1 * (R z).2 ∂γ = ∫ z, V z * (z.1.1 * z.2.2) ∂γ :=
    integral_clm_fst_mul_condExp hVz_memLp (.fst ℝ ℝ ℝ) (.snd ℝ ℝ ℝ) hf1
  have hR1_int_eq : ∫ z, z.1.2 * (R z).1 ∂γ = ∫ z, V z * (z.1.2 * z.2.1) ∂γ :=
    integral_clm_fst_mul_condExp hVz_memLp (.snd ℝ ℝ ℝ) (.fst ℝ ℝ ℝ) hf2
  have hU_i : Integrable (fun z ↦ z.1.1 * z.1.2 * U z) γ :=
    (integrable_bdd_mul_prod (stronglyMeasurable_condExp.mono fstComap_le).aestronglyMeasurable
      (hU_nonneg.and hU_le) hf1 hf2).congr (ae_of_all γ fun z ↦ mul_comm _ _)
  have h1_V2 := integrable_bdd_mul_prod hV_meas.aestronglyMeasurable (ae_of_all γ hV_bdd') hf1 hs2
  have h2_V1 := integrable_bdd_mul_prod hV_meas.aestronglyMeasurable (ae_of_all γ hV_bdd') hf2 hs1
  have hsub_V : (fun z : R4 ↦ V z * (cost z.1 z.2 - z.2.1 * z.2.2)) =
      fun z ↦ V z * (z.1.1 * z.1.2) - V z * (z.1.1 * z.2.2) - V z * (z.1.2 * z.2.1) :=
    funext fun z ↦ by rw [cost_apply]; ring
  have hU_sub : Integrable (fun z ↦ z.1.1 * z.1.2 * U z - z.1.1 * (R z).2) γ :=
    hU_i.sub (integrable_mul' hf1 hR2)
  have h12_sub : Integrable (fun z ↦ V z * (z.1.1 * z.1.2) - V z * (z.1.1 * z.2.2)) γ :=
    h12_V.sub h1_V2
  have hsub_int : ∫ z, gL z ∂γ = ∫ z, V z * (cost z.1 z.2 - z.2.1 * z.2.2) ∂γ := by
    dsimp [gL]; rw [integral_sub hU_sub (integrable_mul' hf2 hR1),
      integral_sub hU_i (integrable_mul' hf1 hR2), hU_int_eq, hR2_int_eq, hR1_int_eq,
      hsub_V, integral_sub h12_sub h2_V1, integral_sub h12_V h1_V2]
  have hη_eq : ∫ z, cost z.1 z.2 ∂η - ∫ z, z.2.1 * z.2.2 ∂η =
      ∫ z, V z * (cost z.1 z.2 - z.2.1 * z.2.2) ∂γ := by
    rw [← integral_sub hη_cost_int hη_snd_prod_int, hη_dens,
      integral_withDensity_eq_integral_toReal_smul hV_meas.ennreal_ofReal
        (ae_of_all γ fun _ ↦ ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (ae_of_all γ fun z ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal (hV_bdd' z).1, smul_eq_mul])
  have hm1 : (∫ z, z.2 ∂η).1 = ∫ z, z.2.1 ∂η :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).integral_comp_comm hη_snd_int).symm
  have hm2 : (∫ z, z.2 ∂η).2 = ∫ z, z.2.2 ∂η :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).integral_comp_comm hη_snd_int).symm
  have hL_eq : L = (∫ z, z.2.1 ∂η) * (∫ z, z.2.2 ∂η) +
      (∫ z, cost z.1 z.2 ∂η - ∫ z, z.2.1 * z.2.2 ∂η) := by
    dsimp [L, m]; rw [hm1, hm2, hsub_int, ← hη_eq]
  linarith [hL_nonpos, hL_eq]

/-- **Lemma 3 (`\label{lem:3}`)**: first-order optimality condition for an optimal plan `γ`
for problem (5): for every `η ∈ 𝒫₂(ℝ² × ℝ²)` with `supp η ⊆ supp γ`,
`∫ c(x, y) dη ≤ ∫ y₁ y₂ dη - (∫ y₁ dη)(∫ y₂ dη)`. -/
theorem lemma_3 {ν : Measure (ℝ × ℝ)} {γ η : Measure ((ℝ × ℝ) × (ℝ × ℝ))}
    (hopt : IsOptimalPlan ν γ) [IsProbabilityMeasure η]
    (hη : TauCeti.HasFiniteMoment 2 η) (hsupp : η.support ⊆ γ.support) :
    ∫ z, cost z.1 z.2 ∂η ≤ ∫ z, z.2.1 * z.2.2 ∂η - (∫ z, z.2.1 ∂η) * (∫ z, z.2.2 ∂η) := by
  obtain ⟨hγ_mem, _⟩ := (isOptimalPlan_def ν γ).1 hopt
  obtain ⟨hγm, _⟩ := mem_Gamma_iff.1 hγ_mem; have _ := hγm.isProbabilityMeasure
  have hp2 : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by norm_num
  have hfact : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩
  let γW : TauCeti.WassersteinSpace (ENNReal.ofReal 2) R4 :=
    TauCeti.WassersteinSpace.mk ⟨γ, inferInstance⟩ (hp2.symm ▸ hγm.hasFiniteMoment)
  let ηW : TauCeti.WassersteinSpace (ENNReal.ofReal 2) R4 :=
    TauCeti.WassersteinSpace.mk ⟨η, inferInstance⟩ (hp2.symm ▸ hη)
  have hγW_eq : ((γW : ProbabilityMeasure R4) : Measure R4) = γ :=
    congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _)
  have hηW_eq : ((ηW : ProbabilityMeasure R4) : Measure R4) = η :=
    congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _)
  obtain ⟨ηs, hηs_mem, hηs_lim⟩ := mem_closure_iff_seq_limit.1 (SSpace_subset_closure_QInfty
    (2 : ℝ) γW (by rw [mem_SSpace_iff, hηW_eq, hγW_eq]; exact hsupp))
  let toW2 : TauCeti.WassersteinSpace (ENNReal.ofReal 2) R4 → TauCeti.WassersteinSpace 2 R4 :=
    fun μ ↦ TauCeti.WassersteinSpace.mk (μ : ProbabilityMeasure R4) (hp2 ▸ μ.hasFiniteMoment)
  let toM (μ : TauCeti.WassersteinSpace 2 R4) : Measure R4 := (μ : ProbabilityMeasure R4)
  have htoW2_eq (μ : TauCeti.WassersteinSpace (ENNReal.ofReal 2) R4) :
      toM (toW2 μ) = ((μ : ProbabilityMeasure R4) : Measure R4) :=
    congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _)
  have h_lim2 : Tendsto (fun n ↦ toW2 (ηs n)) atTop (𝓝 (toW2 ηW)) := by
    rw [tendsto_iff_edist_tendsto_0] at hηs_lim ⊢
    exact hηs_lim.congr fun n ↦ by
      simp only [TauCeti.WassersteinSpace.edist_def, toW2, TauCeti.WassersteinSpace.coe_mk, hp2]
  have h_seq (n : ℕ) : ∫ z, cost z.1 z.2 ∂toM (toW2 (ηs n)) ≤
      ∫ z, z.2.1 * z.2.2 ∂toM (toW2 (ηs n)) -
        (∫ z, z.2.1 ∂toM (toW2 (ηs n))) * (∫ z, z.2.2 ∂toM (toW2 (ηs n))) := by
    rw [htoW2_eq]; obtain ⟨V, C, hVm, hVb, hdens⟩ := (mem_QInfty_iff).1 (hηs_mem n)
    rw [hγW_eq] at hdens; exact lemma_3_boundedDensity hopt hVm hVb hdens
  have ht_cost :=
    tendsto_integral_of_tendsto_wassersteinSpace h_lim2 continuous_cost cost_quadratic_growth
  have ht_y12 := tendsto_integral_of_tendsto_wassersteinSpace h_lim2
    (continuous_fst.comp continuous_snd |>.mul (continuous_snd.comp continuous_snd))
    ⟨1, fun z ↦ by
      have hcd := abs_coords_le_norm z; dsimp only [Pi.mul_apply, Function.comp_apply]
      rw [abs_mul, one_mul]
      nlinarith [mul_le_mul hcd.2.2.1 hcd.2.2.2 (abs_nonneg _) (norm_nonneg _), sq_nonneg ‖z‖]⟩
  have ht_y1 := tendsto_integral_of_tendsto_wassersteinSpace h_lim2
    (continuous_fst.comp continuous_snd) ⟨1, fun z ↦ show |z.2.1| ≤ 1 * (1 + ‖z‖ ^ 2) by
      nlinarith [(abs_coords_le_norm z).2.2.1, sq_nonneg (‖z‖ - 1)]⟩
  have ht_y2 := tendsto_integral_of_tendsto_wassersteinSpace h_lim2
    (continuous_snd.comp continuous_snd) ⟨1, fun z ↦ show |z.2.2| ≤ 1 * (1 + ‖z‖ ^ 2) by
      nlinarith [(abs_coords_le_norm z).2.2.2, sq_nonneg (‖z‖ - 1)]⟩
  simpa [toM, htoW2_eq, hηW_eq] using
    le_of_tendsto_of_tendsto' ht_cost (ht_y12.sub (ht_y1.mul ht_y2)) h_seq

/-- **Lemma 4 (`\label{lem:4}`)**: for any optimal plan `γ` and points `z₀, z₁ ∈ supp γ`,
`(1 - t) c(x₀, y₀) + t c(x₁, y₁) ≤ t (1 - t) c(y₀, y₁)` for all `t ∈ [0, 1]`. -/
theorem lemma_4 {ν : Measure (ℝ × ℝ)} {γ : Measure ((ℝ × ℝ) × (ℝ × ℝ))}
    (hopt : IsOptimalPlan ν γ) {z₀ z₁ : (ℝ × ℝ) × (ℝ × ℝ)}
    (hz₀ : z₀ ∈ γ.support) (hz₁ : z₁ ∈ γ.support) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) * cost z₀.1 z₀.2 + t * cost z₁.1 z₁.2 ≤ t * (1 - t) * cost z₀.2 z₁.2 := by
  let a := ENNReal.ofReal (1 - t); let b := ENNReal.ofReal t
  have hab : a + b = 1 := by rw [← ENNReal.ofReal_add (sub_nonneg.2 ht.2) ht.1]; simp
  let η : Measure R4 := a • Measure.dirac z₀ + b • Measure.dirac z₁
  have _ := Measure.smul_finite (Measure.dirac z₀) (c := a) ENNReal.ofReal_ne_top
  have _ := Measure.smul_finite (Measure.dirac z₁) (c := b) ENNReal.ofReal_ne_top
  have _ := TauCeti.MeasureTheory.isProbabilityMeasure_smul_add_smul hab
    (Measure.dirac z₀) (Measure.dirac z₁)
  have hη_mom : TauCeti.HasFiniteMoment 2 η :=
    ((TauCeti.hasFiniteMoment_dirac 2 z₀).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((TauCeti.hasFiniteMoment_dirac 2 z₁).smul_measure ENNReal.ofReal_ne_top)
  have hη_supp : η.support ⊆ γ.support := Measure.support_subset_of_isClosed
    Measure.isClosed_support (by rw [mem_ae_iff]; simp [η, hz₀, hz₁])
  have hineq := lemma_3 hopt hη_mom hη_supp
  have hint_mix (f : R4 → ℝ) : ∫ z, f z ∂η = (1 - t) * f z₀ + t * f z₁ := by
    rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
        ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, integral_dirac f z₀, integral_dirac f z₁,
      ENNReal.toReal_ofReal (sub_nonneg.2 ht.2), ENNReal.toReal_ofReal ht.1, smul_eq_mul,
      smul_eq_mul]
  rw [hint_mix (fun z ↦ cost z.1 z.2), hint_mix (fun z ↦ z.2.1 * z.2.2),
    hint_mix (fun z ↦ z.2.1), hint_mix (fun z ↦ z.2.2)] at hineq
  have hrhs : (1 - t) * (z₀.2.1 * z₀.2.2) + t * (z₁.2.1 * z₁.2.2) -
      ((1 - t) * z₀.2.1 + t * z₁.2.1) * ((1 - t) * z₀.2.2 + t * z₁.2.2) =
      t * (1 - t) * cost z₀.2 z₁.2 := by rw [cost_apply]; ring
  linarith [hineq, hrhs]

end Lemma3And4

/-! ### 5. Lemma 5 & Lemma 6: Hyperbolic Non-Crossing and Maximal Monotone Envelope -/

section Lemma5And6

/-- **Lemma 5 (`\label{lem:5}`)**: for `y₀₁ < y₁₁`, the convexity-type four-point inequality
holds for all `t ∈ [0, 1]` iff the hyperbolas `h₀(s) = y₀₂ + a₀ / (s - y₀₁)` and
`h₁(s) = y₁₂ + a₁ / (s - y₁₁)` do not cross (`h₀(s) < h₁(s)`) on `(y₀₁, y₁₁)` for all
`a₀ < c(x₀, y₀)` and `a₁ < c(x₁, y₁)`. -/
theorem lemma_5 (x₀ x₁ y₀ y₁ : ℝ × ℝ) (hy : y₀.1 < y₁.1) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 - t) * cost x₀ y₀ + t * cost x₁ y₁ ≤ t * (1 - t) * cost y₀ y₁) ↔
      ∀ a₀ < cost x₀ y₀, ∀ a₁ < cost x₁ y₁, ∀ s ∈ Set.Ioo y₀.1 y₁.1,
        y₀.2 + a₀ / (s - y₀.1) < y₁.2 + a₁ / (s - y₁.1) := by
  have hid : ∀ a₀ a₁ s : ℝ, s ∈ Set.Ioo y₀.1 y₁.1 →
      let t := (s - y₀.1) / (y₁.1 - y₀.1)
      ((y₁.2 + a₁ / (s - y₁.1)) - (y₀.2 + a₀ / (s - y₀.1))) * (s - y₀.1) * (y₁.1 - s) =
        (y₁.1 - y₀.1) * (t * (1 - t) * cost y₀ y₁ - (1 - t) * a₀ - t * a₁) := fun a₀ a₁ s hs ↦ by
    rw [cost_apply]
    field_simp [sub_ne_zero.2 hs.1.ne', sub_ne_zero.2 hs.2.ne, sub_ne_zero.2 hy.ne']; ring
  have hdy : 0 < y₁.1 - y₀.1 := sub_pos.2 hy
  constructor
  · intro h a₀ ha₀ a₁ ha₁ s hs
    set t := (s - y₀.1) / (y₁.1 - y₀.1)
    have hs0 : 0 < s - y₀.1 := sub_pos.2 hs.1; have hs1 : 0 < y₁.1 - s := sub_pos.2 hs.2
    have ht0 : 0 < t := div_pos hs0 hdy
    have ht1 : t < 1 := (div_lt_one hdy).2 (by linarith [hs.2])
    have hineq := h t ⟨ht0.le, ht1.le⟩
    have hstrict :=
      add_lt_add (mul_lt_mul_of_pos_left ha₀ (sub_pos.2 ht1)) (mul_lt_mul_of_pos_left ha₁ ht0)
    have hpos : 0 < ((y₁.2 + a₁ / (s - y₁.1)) - (y₀.2 + a₀ / (s - y₀.1))) *
        (s - y₀.1) * (y₁.1 - s) := by rw [hid a₀ a₁ s hs]; exact mul_pos hdy (by linarith)
    nlinarith [mul_pos hs0 hs1]
  · intro h
    let S : Set ℝ :=
      {t : ℝ | (1 - t) * cost x₀ y₀ + t * cost x₁ y₁ ≤ t * (1 - t) * cost y₀ y₁}
    have hIoo : Set.Ioo (0 : ℝ) 1 ⊆ S := fun t ht ↦ by
      let s := y₀.1 + t * (y₁.1 - y₀.1)
      have hs : s ∈ Set.Ioo y₀.1 y₁.1 :=
        ⟨by dsimp [s]; nlinarith [ht.1], by dsimp [s]; nlinarith [ht.2]⟩
      have ht_eq : (s - y₀.1) / (y₁.1 - y₀.1) = t := by
        rw [show s - y₀.1 = t * (y₁.1 - y₀.1) by dsimp [s]; ring, mul_div_cancel_right₀ _ hdy.ne']
      refine le_of_forall_pos_le_add (fun (ε : ℝ) hε ↦ ?_)
      have hlt := h (cost x₀ y₀ - ε) (by linarith) (cost x₁ y₁ - ε) (by linarith) s hs
      have hpos : 0 < ((y₁.2 + (cost x₁ y₁ - ε) / (s - y₁.1)) -
          (y₀.2 + (cost x₀ y₀ - ε) / (s - y₀.1))) * (s - y₀.1) * (y₁.1 - s) :=
        mul_pos (mul_pos (sub_pos.2 hlt) (sub_pos.2 hs.1)) (sub_pos.2 hs.2)
      rw [hid _ _ s hs, ht_eq] at hpos; linarith [pos_of_mul_pos_right hpos hdy.le]
    exact fun t ht ↦ closure_minimal hIoo (isClosed_le (by fun_prop) (by fun_prop))
      ((closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)).symm ▸ ht)

private def antiDiagGraph (w : ℝ → ℝ) : Set R2 := {x : R2 | x.1 - x.2 = w (x.1 + x.2)}

private theorem isMaximalMonotoneSet_antiDiagGraph {w : ℝ → ℝ} (hw : LipschitzWith 1 w) :
    IsMaximalMonotoneSet (antiDiagGraph w) := by
  rw [isMaximalMonotoneSet_iff_operator]
  refine MonotoneOperator.IsSetMonotone.isMaximalMonotone_of_surjective_id_add ?_ ?_
  · rintro x₁ y₁ x₂ y₂ hx hy
    change x₁ - x₂ = w (x₁ + x₂) at hx; change y₁ - y₂ = w (y₁ + y₂) at hy
    have hsq := sq_le_sq.2 (by simpa [Real.dist_eq] using hw.dist_le_mul (x₁ + x₂) (y₁ + y₂) :
      |w (x₁ + x₂) - w (y₁ + y₂)| ≤ |(x₁ + x₂) - (y₁ + y₂)|)
    rw [← hx, ← hy] at hsq; change 0 ≤ RCLike.re (inner ℝ (x₁ - y₁) (x₂ - y₂))
    simp only [RCLike.re_to_real, RCLike.inner_apply, conj_trivial]; nlinarith
  · intro s; refine ⟨(s + w s) / 2, ?_⟩
    change (s + w s) / 2 - (s - (s + w s) / 2) = w ((s + w s) / 2 + (s - (s + w s) / 2)); ring_nf

private theorem hyperbola_noncrossing_of_phiG {G : Set R2} (hG : IsMaximalMonotoneSet G)
    {x₀ x₁ y₀ y₁ : R2} (hG0 : (cost x₀ y₀ : EReal) ≤ phiG G y₀)
    (hG1 : (cost x₁ y₁ : EReal) ≤ phiG G y₁) (hc0 : cost x₀ y₀ ≤ 0) (hc1 : cost x₁ y₁ ≤ 0)
    {a₀ a₁ s : ℝ} (ha₀ : a₀ < cost x₀ y₀) (ha₁ : a₁ < cost x₁ y₁) (hs : s ∈ Set.Ioo y₀.1 y₁.1) :
    y₀.2 + a₀ / (s - y₀.1) < y₁.2 + a₁ / (s - y₁.1) := by
  by_contra hcross; push Not at hcross
  let z : R2 := (s, y₀.2 + a₀ / (s - y₀.1))
  have hcz0 : cost z y₀ = a₀ := by
    rw [cost_apply]; dsimp [z]; field_simp [sub_ne_zero.2 hs.1.ne']; ring
  have hcz1 : cost z y₁ ≤ a₁ := by
    rw [cost_apply]; dsimp [z]; have hs1 : s - y₁.1 < 0 := sub_neg.2 hs.2
    have heq1 : (s - y₁.1) * (y₁.2 + a₁ / (s - y₁.1) - y₁.2) = a₁ := by field_simp [hs1.ne]; ring
    nlinarith [hcross, hs1, heq1]
  have hz_lt : z.2 < y₀.2 := by
    linarith [div_neg_of_neg_of_pos (ha₀.trans_le hc0) (sub_pos.2 hs.1)]
  have hz_gt : y₁.2 < z.2 := by
    linarith [hcross, div_pos_of_neg_of_neg (ha₁.trans_le hc1) (sub_neg.2 hs.2)]
  have hz_mono : ∀ r ∈ G, 0 ≤ cost z r := fun r hr ↦ by
    have hnot_se : ¬ (z.1 ≤ r.1 ∧ r.2 ≤ z.2) := fun ⟨h1, h2⟩ ↦ by
      have hle : cost r y₀ ≤ cost z y₀ := by
        rw [cost_apply, cost_apply]; nlinarith [h1, h2, sub_pos.2 hs.1, sub_pos.2 hz_lt]
      have hGr := hG0.trans (phiG_le_cost hr); rw [EReal.coe_le_coe_iff] at hGr; linarith
    have hnot_nw : ¬ (r.1 ≤ z.1 ∧ z.2 ≤ r.2) := fun ⟨h1, h2⟩ ↦ by
      have hle : cost r y₁ ≤ cost z y₁ := by
        rw [cost_apply, cost_apply]; nlinarith [h1, h2, sub_pos.2 hs.2, sub_pos.2 hz_gt]
      have hGr := hG1.trans (phiG_le_cost hr); rw [EReal.coe_le_coe_iff] at hGr; linarith
    rw [cost_apply]
    rcases le_total z.1 r.1 with hrx | hrx <;> rcases le_total z.2 r.2 with hry | hry
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 hrx) (sub_nonpos.2 hry)
    · exact absurd ⟨hrx, hry⟩ hnot_se
    · exact absurd ⟨hrx, hry⟩ hnot_nw
    · exact mul_nonneg (sub_nonneg.2 hrx) (sub_nonneg.2 hry)
  have hGz := hG0.trans (phiG_le_cost (((isMaximalMonotoneSet_iff_pointwise G).1 hG).2 z hz_mono))
  rw [EReal.coe_le_coe_iff] at hGz; linarith

/-- **Lemma 6 (`\label{lem:6}`)**: a set `A ⊆ ℝ² × ℝ²` satisfies the four-point hyperbolic
non-crossing inequality iff there exists a maximal monotone set `G` such that `c(x, y) ≤ φ_G(y)`
for every `(x, y) ∈ A`. -/
theorem lemma_6 (A : Set ((ℝ × ℝ) × (ℝ × ℝ))) :
    (∀ z₀ ∈ A, ∀ z₁ ∈ A, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 - t) * cost z₀.1 z₀.2 + t * cost z₁.1 z₁.2 ≤ t * (1 - t) * cost z₀.2 z₁.2) ↔
      ∃ G : Set (ℝ × ℝ), IsMaximalMonotoneSet G ∧
        ∀ z ∈ A, (cost z.1 z.2 : EReal) ≤ phiG G z.2 := by
  constructor
  · intro hA
    rcases A.eq_empty_or_nonempty with rfl | ⟨z_init, hz_init⟩
    · exact ⟨antiDiagGraph (fun _ ↦ 0),
        isMaximalMonotoneSet_antiDiagGraph (LipschitzWith.of_dist_le_mul fun _ _ ↦ by simp),
        fun _ hz ↦ hz.elim⟩
    have hcost_nonpos : ∀ z ∈ A, cost z.1 z.2 ≤ 0 := fun z hz ↦ by
      simpa using hA z hz z hz 0 ⟨le_rfl, zero_le_one⟩
    let B₀ : Set R2 := ⋃ z ∈ A, {p : R2 | cost p z.2 < cost z.1 z.2 ∧ z.2.1 < p.1}
    let B₁ : Set R2 := ⋃ z ∈ A, {p : R2 | cost p z.2 < cost z.1 z.2 ∧ p.1 < z.2.1}
    have hB_disj : Disjoint B₀ B₁ := Set.disjoint_left.2 fun p hp0 hp1 ↦ by
      rcases mem_iUnion₂.1 hp0 with ⟨z₀, hz₀, hc0, hy0⟩
      rcases mem_iUnion₂.1 hp1 with ⟨z₁, hz₁, hc1, hy1⟩
      have h5 := (lemma_5 z₀.1 z₁.1 z₀.2 z₁.2 (hy0.trans hy1)).1 (hA z₀ hz₀ z₁ hz₁)
        (cost p z₀.2) hc0 (cost p z₁.2) hc1 p.1 ⟨hy0, hy1⟩
      have h0 : z₀.2.2 + cost p z₀.2 / (p.1 - z₀.2.1) = p.2 := by
        rw [cost_apply]; field_simp [sub_ne_zero.2 hy0.ne']; ring
      have h1 : z₁.2.2 + cost p z₁.2 / (p.1 - z₁.2.1) = p.2 := by
        rw [cost_apply]; field_simp [sub_ne_zero.2 hy1.ne]; ring
      linarith
    let rot : ℝ → ℝ → R2 := fun s w ↦ ((s + w) / 2, (s - w) / 2)
    let S₀ : ℝ → Set ℝ := fun s ↦ {w : ℝ | rot s w ∈ B₀}
    have hS_cone : ∀ s s' w w' : ℝ, w ∈ S₀ s → |s' - s| ≤ w' - w → w' ∈ S₀ s' :=
      fun s s' w w' hw hdist ↦ by
        rcases mem_iUnion₂.1 hw with ⟨z, hz, hcp, hzp⟩; have hle := abs_le.1 hdist
        have h1 : (rot s w).1 ≤ (rot s' w').1 := by dsimp [rot]; linarith
        have h2 : (rot s' w').2 ≤ (rot s w).2 := by dsimp [rot]; linarith
        have hp2 : (rot s w).2 < z.2.2 := by
          rw [cost_apply] at hcp; nlinarith [sub_pos.2 hzp, hcost_nonpos z hz]
        have hcp' : cost (rot s' w') z.2 ≤ cost (rot s w) z.2 := by
          rw [cost_apply, cost_apply]; nlinarith [h1, h2, sub_pos.2 hzp, sub_pos.2 hp2]
        exact mem_iUnion₂.2 ⟨z, hz, hcp'.trans_lt hcp, hzp.trans_le h1⟩
    let y := z_init.2; let c₀ := cost z_init.1 y - 1
    have hc : c₀ ≤ 0 := by dsimp [c₀, y]; linarith [hcost_nonpos z_init hz_init]
    have hS_ne : ∀ s : ℝ, (S₀ s).Nonempty := fun s ↦ by
      let a := 2 * y.1 - s + 2; let b := s - 2 * y.2 - 2 * c₀; let w := max a b
      have h1 : 1 ≤ (rot s w).1 - y.1 := by dsimp [rot]; linarith [le_max_left a b]
      have h2 : (rot s w).2 - y.2 ≤ c₀ := by dsimp [rot]; linarith [le_max_right a b]
      have hlt : cost (rot s w) y < cost z_init.1 y :=
        lt_of_le_of_lt (by rw [cost_apply]; nlinarith : cost (rot s w) y ≤ c₀)
          (by dsimp [c₀]; linarith)
      exact ⟨w, mem_iUnion₂.2 ⟨z_init, hz_init, hlt, by linarith⟩⟩
    have hS_bddBelow : ∀ s : ℝ, BddBelow (S₀ s) := fun s ↦ by
      let a := 2 * y.1 - s - 2; let b := s - 2 * y.2 + 2 * c₀; let w₁ := min a b
      have h1 : (rot s w₁).1 - y.1 ≤ -1 := by dsimp [rot]; linarith [min_le_left a b]
      have h2 : -c₀ ≤ (rot s w₁).2 - y.2 := by dsimp [rot]; linarith [min_le_right a b]
      have hlt : cost (rot s w₁) y < cost z_init.1 y :=
        lt_of_le_of_lt (by rw [cost_apply]; nlinarith : cost (rot s w₁) y ≤ c₀)
          (by dsimp [c₀]; linarith)
      have hw₁_B1 : rot s w₁ ∈ B₁ := mem_iUnion₂.2 ⟨z_init, hz_init, hlt, by linarith⟩
      refine ⟨w₁, fun w hw ↦ ?_⟩; by_contra hlt'; push Not at hlt'
      exact Set.disjoint_left.1 hB_disj (hS_cone s s w w₁ hw (by simpa using hlt'.le)) hw₁_B1
    let w₀ : ℝ → ℝ := fun s ↦ sInf (S₀ s)
    have hw₀_lip : LipschitzWith 1 w₀ := LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, abs_le]
      have hle (a b : ℝ) : w₀ b - w₀ a ≤ |b - a| := by
        have h_inf : w₀ b - |b - a| ≤ w₀ a := le_csInf (hS_ne a) fun w hw ↦ by
          linarith [csInf_le (hS_bddBelow b) (hS_cone a b w (w + |b - a|) hw (by simp))]
        linarith
      exact ⟨by have h1 := hle s₁ s₂; rw [abs_sub_comm] at h1; linarith, hle s₂ s₁⟩
    refine ⟨antiDiagGraph w₀, isMaximalMonotoneSet_antiDiagGraph hw₀_lip, fun z hz ↦ ?_⟩
    refine le_phiG_iff.2 fun p hp ↦ ?_; rw [EReal.coe_le_coe_iff]
    let s : ℝ := p.1 + p.2
    have hp_rot : p = rot s (w₀ s) := by
      have hw : p.1 - p.2 = w₀ s := hp; ext <;> dsimp [rot, s] <;> linarith
    have hcont : Continuous (rot s) := ((continuous_const.add continuous_id).div_const 2).prodMk
      ((continuous_const.sub continuous_id).div_const 2)
    have hopen_cost (z' : R4) : IsOpen {w : ℝ | cost (rot s w) z'.2 < cost z'.1 z'.2} :=
      isOpen_lt (continuous_cost.comp (hcont.prodMk continuous_const)) continuous_const
    have hnot_B0 : p ∉ B₀ := fun hp0 ↦ by
      rcases mem_iUnion₂.1 hp0 with ⟨z', hz', hcp, hzp⟩
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 ((hopen_cost z').inter
        (isOpen_lt (continuous_const (y := z'.2.1)) (continuous_fst.comp hcont))) (w₀ s)
        ⟨by simpa [← hp_rot] using hcp, by simpa [← hp_rot] using hzp⟩
      have hmem := hball (show w₀ s - δ / 2 ∈ Metric.ball (w₀ s) δ by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]; linarith)
      linarith [csInf_le (hS_bddBelow s) (mem_iUnion₂.2 ⟨z', hz', hmem.1, hmem.2⟩)]
    have hnot_B1 : p ∉ B₁ := fun hp1 ↦ by
      rcases mem_iUnion₂.1 hp1 with ⟨z', hz', hcp, hzp⟩
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 ((hopen_cost z').inter
        (isOpen_lt (continuous_fst.comp hcont) (continuous_const (y := z'.2.1)))) (w₀ s)
        ⟨by simpa [← hp_rot] using hcp, by simpa [← hp_rot] using hzp⟩
      obtain ⟨w, hwS, hw_lt⟩ :=
        (csInf_lt_iff (hS_bddBelow s) (hS_ne s)).1 (lt_add_of_pos_right (w₀ s) hδ)
      have hmem := hball (show w ∈ Metric.ball (w₀ s) δ by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg
          (sub_nonneg.2 (csInf_le (hS_bddBelow s) hwS))]; linarith)
      exact Set.disjoint_left.1 hB_disj hwS (mem_iUnion₂.2 ⟨z', hz', hmem.1, hmem.2⟩)
    rcases lt_trichotomy z.2.1 p.1 with hlt | heq | hgt
    · by_contra hbad; push Not at hbad; exact hnot_B0 (mem_iUnion₂.2 ⟨z, hz, hbad, hlt⟩)
    · have hc := hcost_nonpos z hz; rw [cost_apply] at hc
      rw [cost_apply, cost_apply, heq, sub_self, zero_mul]; rwa [← heq]
    · by_contra hbad; push Not at hbad; exact hnot_B1 (mem_iUnion₂.2 ⟨z, hz, hbad, hgt⟩)
  · rintro ⟨G, hG, hle⟩ z₀ hz₀ z₁ hz₁ t ht
    have hcost_nonpos : ∀ z ∈ A, cost z.1 z.2 ≤ 0 := fun z hz ↦ by
      have hphi := EReal.coe_le_coe_iff.1
        ((hle z hz).trans (phiG_le_cost (hG.minty_mem (z.2.1 + z.2.2))))
      refine hphi.trans ?_
      rw [cost_apply, show mintyRight G (z.2.1 + z.2.2) - z.2.2 =
        -(mintyLeft G (z.2.1 + z.2.2) - z.2.1) by
          linarith [mintyLeft_add_mintyRight G (z.2.1 + z.2.2)]]
      nlinarith [sq_nonneg (mintyLeft G (z.2.1 + z.2.2) - z.2.1)]
    have hlt_dir (u v : R4) (hu : u ∈ A) (hv : v ∈ A) (huy : u.2.1 < v.2.1)
        (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
        (1 - s) * cost u.1 u.2 + s * cost v.1 v.2 ≤ s * (1 - s) * cost u.2 v.2 :=
      (lemma_5 u.1 v.1 u.2 v.2 huy).2 (fun a₀ ha₀ a₁ ha₁ r hr ↦ hyperbola_noncrossing_of_phiG hG
        (hle u hu) (hle v hv) (hcost_nonpos u hu) (hcost_nonpos v hv) ha₀ ha₁ hr) s hs
    rcases lt_trichotomy z₀.2.1 z₁.2.1 with hy | hy | hy
    · exact hlt_dir z₀ z₁ hz₀ hz₁ hy t ht
    · rw [cost_apply, cost_apply, cost_apply, hy, sub_self, zero_mul, mul_zero]
      have hc0 := hcost_nonpos z₀ hz₀; have hc1 := hcost_nonpos z₁ hz₁
      rw [cost_apply, hy] at hc0; rw [cost_apply] at hc1; nlinarith [ht.1, sub_nonneg.2 ht.2]
    · have hineq := hlt_dir z₁ z₀ hz₁ hz₀ hy (1 - t) ⟨sub_nonneg.2 ht.2, by linarith [ht.1]⟩
      rw [cost_comm z₁.2 z₀.2] at hineq; linarith

end Lemma5And6

end Papers.arxiv_1906_03309

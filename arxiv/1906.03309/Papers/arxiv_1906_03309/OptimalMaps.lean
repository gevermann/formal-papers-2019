module

public import Papers.arxiv_1906_03309.DualProblem
public import Papers.arxiv_1906_03309.DualSpaceSlices
public import TauCeti.Probability.Cdf
public import TauCeti.Probability.Quantile

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.FactorsThrough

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
# Optimal Maps for Atomless Target Marginal (`arXiv:1906.03309`, §4 Part 1)

Formalizes §4 first half (`Kyle-one-period.tex` lines 1001–1209, `\label{lem:10}`,
`\label{lem:11}`, `\label{th:3}`):
- Bridge between admissible maps `Xcal P Y` and martingale plans `Gamma (P.map Y)`
  (`law_prod_mem_Gamma_of_mem_Xcal`, `plan_le_map`).
- `lemma_10` (`\label{lem:10}`): restricting an optimal plan to `ℝ² × G` preserves the
  martingale property.
- `lemma_11` (`\label{lem:11}`): ε-close law-preserving perturbation `Z` making a dual-optimal
  response `X` measurable in `Z` when `P.map Y` is atomless.
- `theorem_3`, `theorem_3_sInf` (`\label{th:3}`): equality of minimum primal plan cost and
  infimum admissible map cost for atomless square-integrable `Y`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_1906_03309

/-! ### 0. Shared Private Helpers -/

private abbrev R2 := ℝ × ℝ
private abbrev R4 := R2 × R2

private abbrev comapM {Ω α : Type*} [MeasurableSpace α] (f : Ω → α) : MeasurableSpace Ω :=
  MeasurableSpace.comap f inferInstance

private abbrev fstComap : MeasurableSpace R4 :=
  MeasurableSpace.comap Prod.fst inferInstance

private theorem memLp_two_prod {Ω E F : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {f : Ω → E} {g : Ω → F}
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    MemLp (fun ω ↦ (f ω, g ω)) 2 P :=
  (hf.norm.add hg.norm).mono' (hf.aestronglyMeasurable.prodMk hg.aestronglyMeasurable)
    (ae_of_all P fun ω ↦ by
      dsimp only [Pi.add_apply]; rw [Prod.norm_def]
      exact max_le (le_add_of_nonneg_right (norm_nonneg _))
        (le_add_of_nonneg_left (norm_nonneg _)))

private theorem hasFiniteMoment_of_memLp_id {Z : Type*} [NormedAddCommGroup Z]
    [MeasurableSpace Z] [BorelSpace Z] {μ : Measure Z}
    (h : MemLp (id : Z → Z) 2 μ) : TauCeti.HasFiniteMoment 2 μ :=
  TauCeti.hasFiniteMoment_def.2 ⟨0, h.congr_eNorm measurable_edist_right.aestronglyMeasurable
    (.of_forall fun _ ↦ by simp [eDist_eq_eNorm_sub])⟩

/-! ### 1. Bridge Between `Xcal` and `Gamma` -/

section Bridge

/-- The joint law of `(X, Y)` for an admissible map `X ∈ Xcal P Y` is a backward martingale
plan in `Gamma (P.map Y)` with the same expected transport cost. -/
theorem law_prod_mem_Gamma_of_mem_Xcal {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y X : Ω → ℝ × ℝ} (hY : MemLp Y 2 P) (hX : X ∈ Xcal P Y) :
    P.map (fun ω ↦ (X ω, Y ω)) ∈ Gamma (P.map Y) ∧
      ∫ ω, cost (X ω) (Y ω) ∂P = ∫ z, cost z.1 z.2 ∂(P.map (fun ω ↦ (X ω, Y ω))) := by
  obtain ⟨hX_meas, hX_lp, _, hCE⟩ := (mem_Xcal_iff).1 hX
  have hY_ae : AEMeasurable Y P := hY.aestronglyMeasurable.aemeasurable
  let Y' : Ω → R2 := hY_ae.mk Y
  have hY'_meas : Measurable Y' := hY_ae.measurable_mk
  have hY_eq : Y =ᵐ[P] Y' := hY_ae.ae_eq_mk
  let φ : Ω → R4 := fun ω ↦ (X ω, Y ω)
  let φ' : Ω → R4 := fun ω ↦ (X ω, Y' ω)
  have hφ'_meas : Measurable φ' := hX_meas.prodMk hY'_meas
  have hφ_ae : AEMeasurable φ P := hX_meas.aemeasurable.prodMk hY_ae
  have hφ_eq : φ =ᵐ[P] φ' := hY_eq.mono fun _ hω ↦ Prod.ext rfl hω
  let γ : Measure R4 := P.map φ
  have hγ_eq : γ = P.map φ' := Measure.map_congr hφ_eq
  have _ : IsProbabilityMeasure γ := (Measure.isProbabilityMeasure_map_iff hφ_ae).2 inferInstance
  have hφ_lp : MemLp φ 2 P := memLp_two_prod hX_lp hY
  have hγ_id_lp : MemLp (id : R4 → R4) 2 γ :=
    (memLp_map_measure_iff measurable_id.aestronglyMeasurable hφ_ae).2 hφ_lp
  have hγ_mom : TauCeti.HasFiniteMoment 2 γ := hasFiniteMoment_of_memLp_id hγ_id_lp
  have hγ_snd : γ.snd = P.map Y := by
    rw [hγ_eq, Measure.snd_map_prodMk hX_meas hY'_meas]
    exact (Measure.map_congr hY_eq).symm
  have hm₁ : fstComap ≤ Prod.instMeasurableSpace := measurable_fst.comap_le
  have hmX : comapM X ≤ mΩ := hX_meas.comap_le
  have hγ_fst_int : Integrable (Prod.fst : R4 → R2) γ :=
    ((ContinuousLinearMap.fst ℝ R2 R2).comp_memLp' hγ_id_lp).integrable one_le_two
  have hγ_snd_int : Integrable (Prod.snd : R4 → R2) γ :=
    ((ContinuousLinearMap.snd ℝ R2 R2).comp_memLp' hγ_id_lp).integrable one_le_two
  have hm₁_fst : StronglyMeasurable[fstComap] (Prod.fst : R4 → R2) :=
    (@measurable_iff_comap_le _ _ fstComap Prod.instMeasurableSpace Prod.fst).2 le_rfl
      |>.stronglyMeasurable
  have hce_γ : γ[Prod.snd | fstComap] =ᵐ[γ] Prod.fst := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq hm₁ hγ_snd_int
      (fun _ _ _ ↦ hγ_fst_int.integrableOn) (fun s hs _ ↦ ?_)
      hm₁_fst.aestronglyMeasurable).symm
    obtain ⟨t, ht, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hs
    have htX : MeasurableSet[comapM X] (X ⁻¹' t) := ⟨t, ht, rfl⟩
    have h1 : ∫ z in Prod.fst ⁻¹' t, z.1 ∂γ = ∫ ω in X ⁻¹' t, X ω ∂P := by
      rw [hγ_eq, ← integral_indicator (hm₁ _ hs),
        integral_map hφ'_meas.aemeasurable
          (measurable_fst.indicator (hm₁ _ hs)).aestronglyMeasurable]
      have hcmp : (fun ω ↦ (Prod.fst ⁻¹' t).indicator Prod.fst (φ' ω)) =
          (X ⁻¹' t).indicator X := by
        funext ω; by_cases h : X ω ∈ t <;>
          simp [Set.indicator_of_mem, Set.indicator_of_notMem, h, φ']
      rw [hcmp, integral_indicator (hmX _ htX)]
    have h2 : ∫ z in Prod.fst ⁻¹' t, z.2 ∂γ = ∫ ω in X ⁻¹' t, Y ω ∂P := by
      rw [hγ_eq, ← integral_indicator (hm₁ _ hs),
        integral_map hφ'_meas.aemeasurable
          (measurable_snd.indicator (hm₁ _ hs)).aestronglyMeasurable]
      have hcmp : (fun ω ↦ (Prod.fst ⁻¹' t).indicator Prod.snd (φ' ω)) =
          (X ⁻¹' t).indicator Y' := by
        funext ω; by_cases h : X ω ∈ t <;>
          simp [Set.indicator_of_mem, Set.indicator_of_notMem, h, φ']
      rw [hcmp, integral_indicator (hmX _ htX)]
      exact setIntegral_congr_ae (hmX _ htX) (hY_eq.symm.mono fun _ h _ ↦ h)
    rw [h1, h2, ← setIntegral_condExp hmX (hY.integrable one_le_two) htX]
    exact setIntegral_congr_ae (hmX _ htX) (hCE.symm.mono fun _ h _ ↦ h)
  exact ⟨(mem_Gamma_iff).2 ⟨(isMartingaleMeasure_def γ).2 ⟨inferInstance, hγ_mom, hce_γ⟩, hγ_snd⟩,
    (integral_map hφ_ae continuous_cost.aestronglyMeasurable).symm⟩

/-- Any optimal martingale plan `γ` for `P.map Y` has cost at most the cost of every admissible
map `X ∈ Xcal P Y`. -/
theorem plan_le_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y X : Ω → ℝ × ℝ} {γ : Measure ((ℝ × ℝ) × (ℝ × ℝ))} (hY : MemLp Y 2 P)
    (hγ : IsOptimalPlan (P.map Y) γ) (hX : X ∈ Xcal P Y) :
    ∫ z, cost z.1 z.2 ∂γ ≤ ∫ ω, cost (X ω) (Y ω) ∂P := by
  obtain ⟨hmem, heq⟩ := law_prod_mem_Gamma_of_mem_Xcal hY hX
  rw [heq]
  exact ((isOptimalPlan_def _ _).1 hγ).2 _ hmem

end Bridge

/-! ### 2. Restriction of an Optimal Plan to `ℝ² × G` (`lem:10`) -/

section Lemma10

private def swapSet' (G : Set R2) : Set R2 := Prod.swap '' G

private def swapPair : R4 → R4 := fun z ↦ (z.1.swap, z.2.swap)

private theorem mem_swapSet'_iff {G : Set R2} {x : R2} : x ∈ swapSet' G ↔ x.swap ∈ G :=
  ⟨fun ⟨_, hy, h⟩ ↦ h ▸ hy, fun hx ↦ ⟨x.swap, hx, Prod.swap_swap x⟩⟩

private theorem isMaximalMonotoneSet_swapSet' {G : Set R2} (hG : IsMaximalMonotoneSet G) :
    IsMaximalMonotoneSet (swapSet' G) := by
  rw [isMaximalMonotoneSet_iff_pointwise]
  have hGm := (isMonotoneSet_def G).1 ((isMaximalMonotoneSet_def G).1 hG).1
  refine ⟨(isMonotoneSet_def _).2 fun r hr s hs ↦ ?_, fun z hz ↦ mem_swapSet'_iff.2 ?_⟩
  · simpa [cost_apply, mul_comm] using
      hGm r.swap (mem_swapSet'_iff.1 hr) s.swap (mem_swapSet'_iff.1 hs)
  · refine ((isMaximalMonotoneSet_iff_pointwise G).1 hG).2 z.swap fun r hr ↦ ?_
    simpa [cost_apply, mul_comm] using hz r.swap (mem_swapSet'_iff.2 (by simpa using hr))

private theorem phiG_swapSet' (G : Set R2) (y : R2) :
    phiG (swapSet' G) y.swap = phiG G y := by
  refine le_antisymm (le_phiG_iff.2 fun x hx ↦ ?_) (le_phiG_iff.2 fun x hx ↦ ?_)
  · exact (phiG_le_cost (x := x.swap) (mem_swapSet'_iff.2 (by simpa using hx))).trans_eq
      (congrArg (Coe.coe : ℝ → EReal) (by simp [cost_apply, mul_comm]))
  · exact (phiG_le_cost (x := x.swap) (mem_swapSet'_iff.1 hx)).trans_eq
      (congrArg (Coe.coe : ℝ → EReal) (by simp [cost_apply, mul_comm]))

private theorem continuous_swapPair : Continuous swapPair :=
  (continuous_swap.comp continuous_fst).prodMk (continuous_swap.comp continuous_snd)

private theorem swapPair_involutive : Function.Involutive swapPair := fun z ↦ by
  simp [swapPair, Prod.swap_swap]

private theorem isMartingaleMeasure_map_swapPair {γ : Measure R4}
    (hγ : IsMartingaleMeasure γ) : IsMartingaleMeasure (γ.map swapPair) := by
  have _ := hγ.isProbabilityMeasure
  have hm : Measurable swapPair := continuous_swapPair.measurable
  have _ : IsProbabilityMeasure (γ.map swapPair) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have hmem : MemLp (id : R4 → R4) 2 (γ.map swapPair) :=
    (memLp_map_measure_iff measurable_id.aestronglyMeasurable hm.aemeasurable).2
      (hγ.memLp_id.norm.mono' continuous_swapPair.aestronglyMeasurable (ae_of_all γ fun z ↦ by
        simp only [Function.comp_apply, id_eq, swapPair, Prod.norm_def, Prod.fst_swap,
          Prod.snd_swap, max_comm, le_rfl]))
  refine (isMartingaleMeasure_iff_integral_continuous_bdd (γ.map swapPair)).2
    ⟨inferInstance, hasFiniteMoment_of_memLp_id hmem, fun f hf ⟨C, hC⟩ ↦ ?_⟩
  rw [integral_map (μ := γ) hm.aemeasurable (f := fun z : R4 ↦ f z.1 • (z.2 - z.1))
    (((hf.comp continuous_fst).smul (continuous_snd.sub continuous_fst)).aestronglyMeasurable)]
  let L : R2 →L[ℝ] R2 :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hint_sub : Integrable (fun z : R4 ↦ z.2 - z.1) γ := hγ.integrable_snd.sub hγ.integrable_fst
  have hint_g : Integrable (fun z : R4 ↦ f z.1.swap • (z.2 - z.1)) γ :=
    (hint_sub.norm.const_mul C).mono'
      (((hf.comp continuous_swap).measurable.comp measurable_fst).aestronglyMeasurable.smul
        hint_sub.aestronglyMeasurable)
      (ae_of_all γ fun z ↦ by
        rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))
  have heq : (fun z : R4 ↦ f (swapPair z).1 • ((swapPair z).2 - (swapPair z).1)) =
      fun z ↦ L (f z.1.swap • (z.2 - z.1)) := funext fun z ↦ by ext <;> simp [L, swapPair]
  rw [heq, L.integral_comp_comm hint_g,
    show (∫ x : R4, f (Prod.swap x.1) • (x.2 - x.1) ∂γ) = 0 from
      hγ.integral_comp_fst_smul_sub_eq_zero (hf.measurable.comp continuous_swap.measurable)
        ⟨C, fun x ↦ hC x.swap⟩, map_zero]

private theorem mem_support_map_swapPair_iff {γ : Measure R4} {z : R4} :
    z ∈ (γ.map swapPair).support ↔ swapPair z ∈ γ.support := by
  have hm : Measurable swapPair := continuous_swapPair.measurable
  simp only [Measure.mem_support_iff_forall]
  refine ⟨fun hz U hU ↦ ?_, fun hz U hU ↦ ?_⟩
  · obtain ⟨V, hVU, hVo, hzV⟩ := mem_nhds_iff.1 hU
    have hpos := hz (swapPair ⁻¹' V) ((hVo.preimage continuous_swapPair).mem_nhds
      (by simpa [swapPair_involutive z] using hzV))
    rw [Measure.map_apply hm (hVo.preimage continuous_swapPair).measurableSet,
      show swapPair ⁻¹' (swapPair ⁻¹' V) = V from by ext w; simp [swapPair_involutive w]]
      at hpos
    exact hpos.trans_le (measure_mono hVU)
  · obtain ⟨V, hVU, hVo, hzV⟩ := mem_nhds_iff.1 hU
    have hpos := hz (swapPair ⁻¹' V) ((hVo.preimage continuous_swapPair).mem_nhds hzV)
    rw [← Measure.map_apply hm hVo.measurableSet] at hpos; exact hpos.trans_le (measure_mono hVU)

private theorem gamma_map_swapPair {ν : Measure R2} {γ : Measure R4} (hγ : γ ∈ Gamma ν) :
    γ.map swapPair ∈ Gamma (ν.map Prod.swap) :=
  (mem_Gamma_iff).2 ⟨isMartingaleMeasure_map_swapPair (mem_Gamma_iff.1 hγ).1, by
    rw [Measure.snd, Measure.map_map measurable_snd continuous_swapPair.measurable,
      ← (mem_Gamma_iff.1 hγ).2, Measure.snd,
      Measure.map_map continuous_swap.measurable measurable_snd]; rfl⟩

private theorem ordConnected_EHoriz_fst' {G : Set R2} (hG : IsMaximalMonotoneSet G) (t : ℝ) :
    ({x₁ : ℝ | (x₁, t) ∈ G}).OrdConnected := ⟨fun a ha b hb c hc ↦
  ((isMaximalMonotoneSet_iff_pointwise G).1 hG).2 (c, t) fun r hr ↦ by
    rw [cost_apply]
    have hmono := (isMonotoneSet_def G).1 ((isMaximalMonotoneSet_def G).1 hG).1
    rcases lt_trichotomy r.2 t with hrt | rfl | htr
    · have har := hmono _ ha _ hr; rw [cost_apply] at har; dsimp only at har
      nlinarith [show r.1 ≤ a by nlinarith, hc.1]
    · simp
    · have hbr := hmono _ hb _ hr; rw [cost_apply] at hbr; dsimp only at hbr
      nlinarith [show b ≤ r.1 by nlinarith, hc.2]⟩

private theorem integrable_fst_mul_sub {γ : Measure R4} (hγ : IsMartingaleMeasure γ)
    {f : R2 → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    Integrable (fun z : R4 ↦ f z.1 * (z.2.1 - z.1.1)) γ := by
  have _ := hγ.isProbabilityMeasure
  have hsub : Integrable (fun z : R4 ↦ z.2.1 - z.1.1) γ :=
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp_memLp' hγ.memLp_snd).integrable one_le_two).sub
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp_memLp' hγ.memLp_fst).integrable one_le_two)
  refine (hsub.norm.const_mul C).mono'
    (((hf.comp measurable_fst).aestronglyMeasurable).mul hsub.aestronglyMeasurable)
    (ae_of_all γ fun z ↦ by
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right (hC z.1) (abs_nonneg _))

private theorem integral_fst_coord_smul_sub_eq_zero {γ : Measure R4} (hγ : IsMartingaleMeasure γ)
    {f : R2 → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    ∫ z, f z.1 * (z.2.1 - z.1.1) ∂γ = 0 := by
  have _ := hγ.isProbabilityMeasure
  have hsub : Integrable (fun z : R4 ↦ z.2 - z.1) γ := hγ.integrable_snd.sub hγ.integrable_fst
  have hint : Integrable (fun z : R4 ↦ f z.1 • (z.2 - z.1)) γ :=
    (hsub.norm.const_mul C).mono'
      ((hf.comp measurable_fst).aestronglyMeasurable.smul hsub.aestronglyMeasurable)
      (ae_of_all γ fun z ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hC z.1) (norm_nonneg _))
  have hfst := (ContinuousLinearMap.fst ℝ ℝ ℝ).integral_comp_comm hint
  rw [hγ.integral_comp_fst_smul_sub_eq_zero hf ⟨C, hC⟩, map_zero] at hfst
  simpa [smul_eq_mul, Prod.fst_sub] using hfst

private theorem EHoriz_split {G : Set R2} (hG : IsMaximalMonotoneSet G) {t : ℝ}
    (ht : t ∈ THoriz G) :
    let H := EHoriz G t
    let H_int := intrinsicInterior ℝ H
    let H_left := {x ∈ H | ∀ u ∈ H, x.1 ≤ u.1}
    let H_right := {x ∈ H | ∀ u ∈ H, u.1 ≤ x.1}
    H_int.Nonempty ∧ MeasurableSet H_int ∧ MeasurableSet H_left ∧ MeasurableSet H_right ∧
      Disjoint H_int H_left ∧ Disjoint H_int H_right ∧ Disjoint H_left H_right ∧
      H = H_int ∪ H_left ∪ H_right := by
  dsimp only
  let H := EHoriz G t
  let I : Set ℝ := {x₁ | (x₁, t) ∈ G}
  have hI_ord : I.OrdConnected := ordConnected_EHoriz_fst' hG t
  have memI {x : R2} (hx : x ∈ H) : x.1 ∈ I := by
    change (x.1, t) ∈ G; rw [← (mem_EHoriz_iff.1 hx).2]; exact (mem_EHoriz_iff.1 hx).1
  have hI_int_ne : (interior I).Nonempty := by
    obtain ⟨a, ha, b, hb, hab⟩ := mem_THoriz_iff.1 ht
    have hne : a.1 ≠ b.1 := fun h ↦
      hab (Prod.ext h ((mem_EHoriz_iff.1 ha).2.trans (mem_EHoriz_iff.1 hb).2.symm))
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨(a.1 + b.1) / 2, mem_interior.2 ⟨Ioo a.1 b.1,
        Ioo_subset_Icc_self.trans (hI_ord.out (memI ha) (memI hb)), isOpen_Ioo,
        by linarith, by linarith⟩⟩
    · exact ⟨(b.1 + a.1) / 2, mem_interior.2 ⟨Ioo b.1 a.1,
        Ioo_subset_Icc_self.trans (hI_ord.out (memI hb) (memI ha)), isOpen_Ioo,
        by linarith, by linarith⟩⟩
  have h_int_eq := intrinsicInterior_EHoriz hG ht
  have hside_m (P : ℝ → ℝ → Prop) (hP : ∀ x y, P x y → P y x → x = y) :
      MeasurableSet {x ∈ H | ∀ u ∈ H, P x.1 u.1} :=
    have hsub : {x ∈ H | ∀ u ∈ H, P x.1 u.1}.Subsingleton := fun a ha b hb ↦
      Prod.ext (hP _ _ (ha.2 b hb.1) (hb.2 a ha.1))
        ((mem_EHoriz_iff.1 ha.1).2.trans (mem_EHoriz_iff.1 hb.1).2.symm)
    hsub.eq_empty_or_singleton.elim (fun h ↦ h ▸ .empty)
      fun ⟨x, hx⟩ ↦ hx ▸ measurableSet_singleton x
  have h_disj_side (s : ℝ) (hs : s ≠ 0) (P : ℝ → ℝ → Prop)
      (hP : ∀ x u, P x u → s * x ≤ s * u) :
      Disjoint (intrinsicInterior ℝ H) {x ∈ H | ∀ u ∈ H, P x.1 u.1} :=
    Set.disjoint_left.2 fun x hx hxS ↦ by
      rw [h_int_eq] at hx
      obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hx.1)
      have hsign : ∀ d : ℝ, |d| < ε → (x.1 + d, t) ∈ H := fun d hd ↦
        mem_EHoriz_iff.2 ⟨hb (Metric.mem_ball.2 (by simpa [Real.dist_eq] using hd)), rfl⟩
      rcases lt_or_gt_of_ne hs with hsn | hsp
      · linarith [hP _ _ (hxS.2 _ (hsign (ε / 2) (by rw [abs_of_pos (half_pos hε)]; linarith))),
          mul_lt_mul_of_neg_left (show x.1 < x.1 + ε / 2 by linarith) hsn]
      · linarith [hP _ _ (hxS.2 _ (hsign (-ε / 2) (by rw [abs_of_neg (by linarith)]; linarith))),
          mul_lt_mul_of_pos_left (show x.1 - ε / 2 < x.1 by linarith) hsp]
  refine ⟨let ⟨m, hm⟩ := hI_int_ne; ⟨(m, t), h_int_eq ▸ ⟨hm, rfl⟩⟩,
    h_int_eq ▸ isOpen_interior.measurableSet.prod (measurableSet_singleton t),
    hside_m (· ≤ ·) (fun _ _ ↦ le_antisymm),
    hside_m (· ≥ ·) (fun _ _ h1 h2 ↦ le_antisymm h2 h1),
    h_disj_side 1 one_ne_zero (· ≤ ·) (fun _ _ h ↦ by simpa using h),
    h_disj_side (-1) (neg_ne_zero.2 one_ne_zero) (· ≥ ·) (fun _ _ h ↦ by linarith),
    Set.disjoint_left.2 fun _ hxL hxR ↦ by
      obtain ⟨a, ha, b, hb, hab⟩ := mem_THoriz_iff.1 ht
      exact hab (Prod.ext (by linarith [hxL.2 a ha, hxR.2 a ha, hxL.2 b hb, hxR.2 b hb])
        ((mem_EHoriz_iff.1 ha).2.trans (mem_EHoriz_iff.1 hb).2.symm)),
    Subset.antisymm (fun x hx ↦ ?_)
      (union_subset (union_subset intrinsicInterior_subset fun _ h ↦ h.1) fun _ h ↦ h.1)⟩
  by_cases hxi : x ∈ intrinsicInterior ℝ H
  · exact Or.inl (Or.inl hxi)
  · by_contra hnot; simp only [mem_union, mem_ofPred_eq, not_or] at hnot
    obtain ⟨u, hu, hux⟩ : ∃ u ∈ H, u.1 < x.1 := by
      by_contra hn; push Not at hn; exact hnot.1.2 ⟨hx, hn⟩
    obtain ⟨v, hv, hxv⟩ : ∃ v ∈ H, x.1 < v.1 := by
      by_contra hn; push Not at hn; exact hnot.2 ⟨hx, hn⟩
    exact hxi (h_int_eq ▸ ⟨mem_interior.2 ⟨Ioo u.1 v.1,
      Ioo_subset_Icc_self.trans (hI_ord.out (memI hu) (memI hv)), isOpen_Ioo, hux, hxv⟩,
      (mem_EHoriz_iff.1 hx).2⟩)

private theorem support_fst_mem_G {ν : Measure R2} {γ : Measure R4}
    (hγ : γ ∈ Gamma ν) {G : Set R2} (hG : IsMaximalMonotoneSet G)
    (hsupp : ∀ z ∈ γ.support, (cost z.1 z.2 : EReal) = phiG G z.2) :
    γ.fst.support ⊆ G :=
  (theorem_1_moreover hγ hG fun z hz ↦ (hsupp z hz).le).1

private theorem fst_mem_support_of_mem_support' {γ : Measure R4} {z : R4}
    (hz : z ∈ γ.support) : z.1 ∈ γ.fst.support := by
  rw [Measure.mem_support_iff_forall] at hz ⊢; intro U hU
  obtain ⟨V, hVU, hVo, hzV⟩ := mem_nhds_iff.1 hU
  have hpos := hz (Prod.fst ⁻¹' V) ((hVo.preimage continuous_fst).mem_nhds hzV)
  rw [← Measure.map_apply measurable_fst hVo.measurableSet] at hpos
  exact hpos.trans_le (measure_mono hVU)

private theorem integral_EHoriz_fst_eq_zero {ν : Measure R2} {γ : Measure R4}
    (hγ : γ ∈ Gamma ν) {G : Set R2} (hG : IsMaximalMonotoneSet G)
    (hsupp : ∀ z ∈ γ.support, (cost z.1 z.2 : EReal) = phiG G z.2)
    {f : R2 → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C)
    {t : ℝ} (ht : t ∈ THoriz G) :
    ∫ z in Prod.snd ⁻¹' EHoriz G t, f z.1 * (z.2.1 - z.1.1) ∂γ = 0 := by
  have hγm := (mem_Gamma_iff.1 hγ).1
  have _ := hγm.isProbabilityMeasure
  have hfst_G := support_fst_mem_G hγ hG hsupp
  let H := EHoriz G t
  let H_int := intrinsicInterior ℝ H
  let H_left := {x ∈ H | ∀ u ∈ H, x.1 ≤ u.1}
  let H_right := {x ∈ H | ∀ u ∈ H, u.1 ≤ x.1}
  obtain ⟨h_int_ne, h_int_m, hL_m, hR_m, h_disj_IL, h_disj_IR, h_disj_LR, hH_eq⟩ :=
    EHoriz_split hG ht
  have hH_m : MeasurableSet H := (isClosed_EHoriz hG t).measurableSet
  let g : R4 → ℝ := fun z ↦ f z.1 * (z.2.1 - z.1.1)
  have hint_g : Integrable g γ := integrable_fst_mul_sub hγm hf hC
  let S_tot : Set R4 := Prod.snd ⁻¹' H
  let S_int : Set R4 := Prod.fst ⁻¹' H_int ∩ S_tot
  let S_left : Set R4 := Prod.fst ⁻¹' H_left ∩ S_tot
  let S_right : Set R4 := Prod.fst ⁻¹' H_right ∩ S_tot
  have hStot_m : MeasurableSet S_tot := hH_m.preimage measurable_snd
  have hSint_m : MeasurableSet S_int := (h_int_m.preimage measurable_fst).inter hStot_m
  have hSleft_m : MeasurableSet S_left := (hL_m.preimage measurable_fst).inter hStot_m
  have hSright_m : MeasurableSet S_right := (hR_m.preimage measurable_fst).inter hStot_m
  have hae_supp : ∀ᵐ z ∂γ, z ∈ γ.support := ae_iff.2 Measure.measure_compl_support
  have hcost_zero : ∀ z ∈ γ.support, z.2 ∈ H → z.1 ∈ G ∧ cost z.1 z.2 = 0 := fun z hz hzH ↦ by
    have hz1G := hfst_G (fst_mem_support_of_mem_support' hz)
    have hphi := hsupp z hz
    rw [(phiG_eq_zero_iff hG).2 (mem_EHoriz_iff.1 hzH).1, ← EReal.coe_zero,
      EReal.coe_eq_coe_iff] at hphi
    exact ⟨hz1G, hphi⟩
  have hsplit_ae : S_tot.indicator g =ᵐ[γ]
      fun z ↦ S_int.indicator g z + S_left.indicator g z + S_right.indicator g z := by
    filter_upwards [hae_supp] with z hz
    by_cases hz2 : z.2 ∈ H
    · obtain ⟨hz1G, hcz⟩ := hcost_zero z hz hz2
      by_cases hz1H : z.1 ∈ H
      · change z.1 ∈ EHoriz G t at hz1H; rw [hH_eq] at hz1H
        rcases hz1H with (h1 | h1) | h1
        · rw [Set.indicator_of_mem (show z ∈ S_tot from hz2),
            Set.indicator_of_mem (⟨h1, hz2⟩ : z ∈ S_int),
            Set.indicator_of_notMem fun (h : z ∈ S_left) ↦ Set.disjoint_left.1 h_disj_IL h1 h.1,
            Set.indicator_of_notMem fun (h : z ∈ S_right) ↦ Set.disjoint_left.1 h_disj_IR h1 h.1]
          ring
        · rw [Set.indicator_of_mem (show z ∈ S_tot from hz2),
            Set.indicator_of_notMem fun (h : z ∈ S_int) ↦ Set.disjoint_left.1 h_disj_IL h.1 h1,
            Set.indicator_of_mem (⟨h1, hz2⟩ : z ∈ S_left),
            Set.indicator_of_notMem fun (h : z ∈ S_right) ↦ Set.disjoint_left.1 h_disj_LR h1 h.1]
          ring
        · rw [Set.indicator_of_mem (show z ∈ S_tot from hz2),
            Set.indicator_of_notMem fun (h : z ∈ S_int) ↦ Set.disjoint_left.1 h_disj_IR h.1 h1,
            Set.indicator_of_notMem fun (h : z ∈ S_left) ↦ Set.disjoint_left.1 h_disj_LR h.1 h1,
            Set.indicator_of_mem (⟨h1, hz2⟩ : z ∈ S_right)]
          ring
      · have hne2 : z.1.2 - z.2.2 ≠ 0 := fun h ↦
          hz1H (mem_EHoriz_iff.2 ⟨hz1G, (sub_eq_zero.1 h).trans (mem_EHoriz_iff.1 hz2).2⟩)
        rw [cost_apply] at hcz
        have hg0 : g z = 0 := by
          simp [g, show z.2.1 - z.1.1 = 0 by linarith [(mul_eq_zero.1 hcz).resolve_right hne2]]
        rw [Set.indicator_of_mem (show z ∈ S_tot from hz2),
          Set.indicator_of_notMem fun (h : z ∈ S_int) ↦ hz1H (intrinsicInterior_subset h.1),
          Set.indicator_of_notMem fun (h : z ∈ S_left) ↦ hz1H h.1.1,
          Set.indicator_of_notMem fun (h : z ∈ S_right) ↦ hz1H h.1.1, hg0]; ring
    · rw [Set.indicator_of_notMem (show z ∉ S_tot from hz2),
        Set.indicator_of_notMem fun (h : z ∈ S_int) ↦ hz2 h.2,
        Set.indicator_of_notMem fun (h : z ∈ S_left) ↦ hz2 h.2,
        Set.indicator_of_notMem fun (h : z ∈ S_right) ↦ hz2 h.2]; ring
  have hint_I : ∫ z, S_int.indicator g z ∂γ = 0 := by
    let fI : R2 → ℝ := H_int.indicator f
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
    have hCI : ∀ x, |fI x| ≤ C := fun x ↦ by
      by_cases hx : x ∈ H_int <;> [simp [fI, hx, hC x]; simp [fI, hx, hC0]]
    have haeI : S_int.indicator g =ᵐ[γ] fun z ↦ fI z.1 * (z.2.1 - z.1.1) := by
      filter_upwards [hae_supp] with z hz
      by_cases hz1 : z.1 ∈ H_int
      · have hz1G := hfst_G (fst_mem_support_of_mem_support' hz)
        by_cases hz2 : z.2 ∈ H
        · simp [S_int, S_tot, hz1, hz2, fI, g]
        · have hz2G : z.2 ∈ G := by_contra fun hnG ↦ by
            have hA : z.1 ∈ ArgG G z.2 := mem_ArgG_iff.2 ⟨hz1G, (hsupp z hz).symm⟩
            exact (mem_relBoundary_iff.1 (lemma_19_horiz hG ht ⟨mem_domArg_iff.2 ⟨z.1, hA⟩, hnG⟩
              ⟨intrinsicInterior_subset hz1, hA⟩).1).2 hz1
          have hphi := hsupp z hz
          rw [(phiG_eq_zero_iff hG).2 hz2G, ← EReal.coe_zero, EReal.coe_eq_coe_iff,
            cost_apply] at hphi
          have hne2 : z.1.2 - z.2.2 ≠ 0 := fun h ↦ hz2 (mem_EHoriz_iff.2 ⟨hz2G,
            (sub_eq_zero.1 h).symm.trans (mem_EHoriz_iff.1 (intrinsicInterior_subset hz1)).2⟩)
          simp [S_int, S_tot, hz2, g,
            show z.2.1 - z.1.1 = 0 by linarith [(mul_eq_zero.1 hphi).resolve_right hne2]]
      · simp [Set.indicator_of_notMem (fun h ↦ hz1 h.1 : z ∉ S_int), fI,
          Set.indicator_of_notMem hz1]
    rw [integral_congr_ae haeI]
    exact integral_fst_coord_smul_sub_eq_zero hγm (hf.indicator h_int_m) hCI
  have hint_side (E : Set R4) (B : Set R2) (hBm : MeasurableSet B) (hsub : E ⊆ Prod.fst ⁻¹' B)
      (s : ℝ) (hs : ∀ z ∈ γ.support, z.1 ∈ B → 0 ≤ s * (z.2.1 - z.1.1)) (hs0 : s ≠ 0) :
      ∫ z, E.indicator g z ∂γ = 0 := by
    let chi : R2 → ℝ := B.indicator fun _ ↦ s
    have hchi_m : Measurable chi := measurable_const.indicator hBm
    have hchi_bd : ∀ x, |chi x| ≤ |s| := fun x ↦ by by_cases hx : x ∈ B <;> simp [chi, hx]
    have hzero := (integral_eq_zero_iff_of_nonneg_ae
      (hae_supp.mono fun z hz ↦ by by_cases hx : z.1 ∈ B <;> simp [chi, hx, hs z hz])
      (integrable_fst_mul_sub hγm hchi_m hchi_bd)).1
      (integral_fst_coord_smul_sub_eq_zero hγm hchi_m hchi_bd)
    have haeE : E.indicator g =ᵐ[γ] 0 := hzero.mono fun z hz ↦ by
      by_cases hzE : z ∈ E
      · have hxs : chi z.1 = s := Set.indicator_of_mem (show z.1 ∈ B from hsub hzE) fun _ ↦ s
        dsimp only at hz; rw [hxs, Pi.zero_apply, mul_eq_zero, or_iff_right hs0] at hz
        simp [Set.indicator_of_mem hzE, g, hz]
      · simp [Set.indicator_of_notMem hzE]
    rw [integral_congr_ae haeE]; simp
  obtain ⟨w, hw_int⟩ := h_int_ne; have hwH : w ∈ H := intrinsicInterior_subset hw_int
  have hside_nH : ∀ z ∈ γ.support, z.1 ∈ H → z.2 ∉ H →
      (z.2 ∈ G → z.2.1 = z.1.1) ∧ (z.2 ∉ G → 0 ≤ (w.1 - z.1.1) * (z.2.1 - z.1.1)) :=
    fun z hz hz1 hz2 ↦ ⟨fun hz2G ↦ by
      have hphi := hsupp z hz
      rw [(phiG_eq_zero_iff hG).2 hz2G, ← EReal.coe_zero, EReal.coe_eq_coe_iff,
        cost_apply] at hphi
      have hne2 : z.1.2 - z.2.2 ≠ 0 := fun h ↦
        hz2 (mem_EHoriz_iff.2 ⟨hz2G, (sub_eq_zero.1 h).symm.trans (mem_EHoriz_iff.1 hz1).2⟩)
      linarith [(mul_eq_zero.1 hphi).resolve_right hne2], fun hz2G ↦ by
      have hA : z.1 ∈ ArgG G z.2 := mem_ArgG_iff.2 ⟨(mem_EHoriz_iff.1 hz1).1, (hsupp z hz).symm⟩
      have hpos := (lemma_19_horiz hG ht ⟨mem_domArg_iff.2 ⟨z.1, hA⟩, hz2G⟩
        ⟨hz1, hA⟩).2 w hw_int
      simpa [euclidInner_apply, (mem_EHoriz_iff.1 hwH).2,
        (mem_EHoriz_iff.1 hz1).2] using hpos.le⟩
  have hint_L := hint_side S_left H_left hL_m inter_subset_left 1 (fun z hz hz1 ↦ by
    rw [one_mul]; by_cases hz2 : z.2 ∈ H
    · exact sub_nonneg.2 (hz1.2 z.2 hz2)
    · by_cases hz2G : z.2 ∈ G
      · linarith [(hside_nH z hz hz1.1 hz2).1 hz2G]
      · have hw1_lt : z.1.1 < w.1 := lt_of_le_of_ne (hz1.2 w hwH) fun heq ↦
          Set.disjoint_left.1 h_disj_IL hw_int (by rwa [show w = z.1 from Prod.ext heq.symm
            ((mem_EHoriz_iff.1 hwH).2.trans (mem_EHoriz_iff.1 hz1.1).2.symm)])
        exact (mul_nonneg_iff_of_pos_left (sub_pos.2 hw1_lt)).1
          ((hside_nH z hz hz1.1 hz2).2 hz2G)) one_ne_zero
  have hint_R := hint_side S_right H_right hR_m inter_subset_left (-1) (fun z hz hz1 ↦ by
    by_cases hz2 : z.2 ∈ H
    · linarith [hz1.2 z.2 hz2]
    · by_cases hz2G : z.2 ∈ G
      · linarith [(hside_nH z hz hz1.1 hz2).1 hz2G]
      · have hw1_gt : w.1 < z.1.1 := lt_of_le_of_ne (hz1.2 w hwH) fun heq ↦
          Set.disjoint_left.1 h_disj_IR hw_int (by rwa [show w = z.1 from Prod.ext heq
            ((mem_EHoriz_iff.1 hwH).2.trans (mem_EHoriz_iff.1 hz1.1).2.symm)])
        nlinarith [sub_neg.2 hw1_gt, (hside_nH z hz hz1.1 hz2).2 hz2G])
    (neg_ne_zero.2 one_ne_zero)
  have hadd1 := integral_add ((hint_g.indicator hSint_m).add (hint_g.indicator hSleft_m))
    (hint_g.indicator hSright_m)
  have hadd2 := integral_add (hint_g.indicator hSint_m) (hint_g.indicator hSleft_m)
  simp only [Pi.add_apply] at hadd1 hadd2
  rw [← integral_indicator hStot_m, integral_congr_ae hsplit_ae, hadd1, hadd2, hint_I, hint_L,
    hint_R]; norm_num

private theorem integral_G_fst_eq_zero {ν : Measure R2} {γ : Measure R4}
    (hγ : γ ∈ Gamma ν) {G : Set R2} (hG : IsMaximalMonotoneSet G)
    (hsupp : ∀ z ∈ γ.support, (cost z.1 z.2 : EReal) = phiG G z.2)
    {f : R2 → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    ∫ z in Set.univ ×ˢ G, f z.1 * (z.2.1 - z.1.1) ∂γ = 0 := by
  have hγm := (mem_Gamma_iff.1 hγ).1
  have _ := hγm.isProbabilityMeasure
  have hfst_G := support_fst_mem_G hγ hG hsupp
  let E2 : Set R2 := ⋃ t ∈ THoriz G, EHoriz G t
  have hT_cnt : (THoriz G).Countable := countable_THoriz ((isMaximalMonotoneSet_def G).1 hG).1
  have _ : Countable (THoriz G) := hT_cnt.to_subtype
  have hE2_sub : E2 ⊆ G := iUnion₂_subset fun _ _ _ h ↦ (mem_EHoriz_iff.1 h).1
  have hE2_m : MeasurableSet E2 :=
    MeasurableSet.biUnion hT_cnt fun t _ ↦ (isClosed_EHoriz hG t).measurableSet
  have hG_m : MeasurableSet G := hG.isClosed.measurableSet
  let g : R4 → ℝ := fun z ↦ f z.1 * (z.2.1 - z.1.1)
  have hint_g : Integrable g γ := integrable_fst_mul_sub hγm hf hC
  have h_pre_eq : (Prod.snd : R4 → R2) ⁻¹' E2 =
      ⋃ t : THoriz G, (Prod.snd : R4 → R2) ⁻¹' EHoriz G t.1 := by
    ext z; simp [E2]
  have hint_E2 : ∫ z in Prod.snd ⁻¹' E2, g z ∂γ = 0 := by
    rw [h_pre_eq, integral_iUnion (fun t ↦ (isClosed_EHoriz hG t.1).measurableSet.preimage
        measurable_snd)
      (fun t₁ t₂ hne ↦ Set.disjoint_left.2 fun z h1 h2 ↦ hne (Subtype.ext
        ((mem_EHoriz_iff.1 h1).2.symm.trans (mem_EHoriz_iff.1 h2).2)))
      hint_g.integrableOn]
    have hterm : ∀ t : THoriz G, ∫ z in Prod.snd ⁻¹' EHoriz G t.1, g z ∂γ = 0 :=
      fun t ↦ integral_EHoriz_fst_eq_zero hγ hG hsupp hf hC t.2
    simp [hterm]
  have hint_rest : ∫ z in Prod.snd ⁻¹' (G \ E2), g z ∂γ = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_of_ae (ae_iff.2 Measure.measure_compl_support),
      ae_restrict_mem ((hG_m.diff hE2_m).preimage measurable_snd)] with z hz ⟨hz2G, hz2E⟩
    have hz1G := hfst_G (fst_mem_support_of_mem_support' hz)
    have hphi := hsupp z hz
    rw [(phiG_eq_zero_iff hG).2 hz2G, ← EReal.coe_zero, EReal.coe_eq_coe_iff,
      cost_apply] at hphi
    have h1eq : z.2.1 - z.1.1 = 0 := by
      by_cases h2eq : z.1.2 = z.2.2
      · have heq : z.1 = z.2 := by_contra fun hne ↦ hz2E (mem_iUnion₂.2 ⟨z.2.2, mem_THoriz_iff.2
          ⟨z.1, mem_EHoriz_iff.2 ⟨hz1G, h2eq⟩, z.2, mem_EHoriz_iff.2 ⟨hz2G, rfl⟩, hne⟩,
          mem_EHoriz_iff.2 ⟨hz2G, rfl⟩⟩)
        rw [heq, sub_self]
      · linarith [(mul_eq_zero.1 hphi).resolve_right (sub_ne_zero.2 h2eq)]
    simp [g, h1eq]
  have hsplit : (Set.univ ×ˢ G : Set R4) = Prod.snd ⁻¹' E2 ∪ Prod.snd ⁻¹' (G \ E2) := by
    ext z; simp only [Set.mem_prod, Set.mem_univ, true_and, Set.mem_union, Set.mem_preimage,
      Set.mem_sdiff]
    exact ⟨fun h ↦ (em (z.2 ∈ E2)).elim Or.inl fun hn ↦ Or.inr ⟨h, hn⟩,
      fun h ↦ h.elim (fun h' ↦ hE2_sub h') And.left⟩
  have hdisj : Disjoint (Prod.snd ⁻¹' E2 : Set R4) (Prod.snd ⁻¹' (G \ E2)) :=
    Set.disjoint_left.2 fun _ h1 h2 ↦ h2.2 h1
  rw [hsplit, setIntegral_union hdisj ((hG_m.diff hE2_m).preimage measurable_snd)
    hint_g.integrableOn hint_g.integrableOn, hint_E2, hint_rest, zero_add]

/-- **Lemma 10 (`\label{lem:10}`)**: if `γ ∈ Γ(ν)` is optimal, `G ∈ 𝔐` is a dual maximizer, and
`ν(G) > 0`, then the normalized restriction `η := (ν G)⁻¹ • γ.restrict (Set.univ ×ˢ G)` is a
probability measure with finite second moments satisfying the backward martingale property. -/
theorem lemma_10 {ν : Measure (ℝ × ℝ)} [IsProbabilityMeasure ν]
    (hν : TauCeti.HasFiniteMoment 2 ν) {γ : Measure ((ℝ × ℝ) × (ℝ × ℝ))}
    {G : Set (ℝ × ℝ)} (hγ : IsOptimalPlan ν γ) (hG : IsDualMaximizer ν G)
    (hpos : 0 < ν G) :
    let η : Measure ((ℝ × ℝ) × (ℝ × ℝ)) := (ν G)⁻¹ • γ.restrict (Set.univ ×ˢ G)
    IsProbabilityMeasure η ∧ TauCeti.HasFiniteMoment 2 η ∧ η ∈ Gamma (η.snd) ∧
      ∀ f : ℝ × ℝ → ℝ, Measurable f → (∃ C : ℝ, ∀ x, |f x| ≤ C) →
        ∫ z, f z.1 • (z.2 - z.1) ∂η = 0 := by
  dsimp only
  set η : Measure R4 := (ν G)⁻¹ • γ.restrict (Set.univ ×ˢ G)
  have hγ_mem : γ ∈ Gamma ν := ((isOptimalPlan_def ν γ).1 hγ).1
  have hγm := (mem_Gamma_iff.1 hγ_mem).1; have _ := hγm.isProbabilityMeasure
  have hGm : IsMaximalMonotoneSet G := ((isDualMaximizer_def ν G).1 hG).1
  have hsupp := (theorem_2_char hν hγ_mem hGm).1 ⟨hγ, hG⟩
  have hG_m : MeasurableSet G := hGm.isClosed.measurableSet
  have hSG_m : MeasurableSet (Set.univ ×ˢ G : Set R4) := MeasurableSet.univ.prod hG_m
  have hγG : γ (Set.univ ×ˢ G) = ν G := by
    rw [show (Set.univ ×ˢ G : Set R4) = Prod.snd ⁻¹' G from by ext; simp,
      ← Measure.map_apply measurable_snd hG_m, ← Measure.snd, (mem_Gamma_iff.1 hγ_mem).2]
  have hη_prob : IsProbabilityMeasure η := ⟨by
    simp only [η, smul_apply, smul_eq_mul, Measure.restrict_apply_univ, hγG]
    exact ENNReal.inv_mul_cancel hpos.ne' (measure_ne_top ν G)⟩
  have hη_mom : TauCeti.HasFiniteMoment 2 η := hasFiniteMoment_of_memLp_id
    ((hγm.memLp_id.mono_measure Measure.restrict_le_self).smul_measure
      (ENNReal.inv_ne_top.2 hpos.ne'))
  have h_zero : ∀ f : R2 → ℝ, Measurable f → (∃ C : ℝ, ∀ x, |f x| ≤ C) →
      ∫ z, f z.1 • (z.2 - z.1) ∂η = 0 := by
    intro f hf ⟨C, hC⟩
    have hint1 := integral_G_fst_eq_zero hγ_mem hGm hsupp hf hC
    have hint2 : ∫ z in Set.univ ×ˢ G, f z.1 * (z.2.2 - z.1.2) ∂γ = 0 := by
      have hG' := isMaximalMonotoneSet_swapSet' hGm
      have hsupp' : ∀ w ∈ (γ.map swapPair).support,
          (cost w.1 w.2 : EReal) = phiG (swapSet' G) w.2 := fun w hw ↦ by
        have hws := hsupp (swapPair w) (mem_support_map_swapPair_iff.1 hw)
        dsimp only [swapPair] at hws
        have hphi := phiG_swapSet' G w.2.swap; rw [Prod.swap_swap] at hphi
        rw [hphi, ← hws]; congr 1
        simp only [cost_apply, Prod.fst_swap, Prod.snd_swap]; ring
      have hg' := integral_G_fst_eq_zero (gamma_map_swapPair hγ_mem) hG' hsupp'
        (hf.comp continuous_swap.measurable) fun x ↦ hC x.swap
      have hSG'_m : MeasurableSet (Set.univ ×ˢ swapSet' G : Set R4) :=
        MeasurableSet.univ.prod hG'.isClosed.measurableSet
      have heq_ind : (fun z : R4 ↦ (Set.univ ×ˢ swapSet' G).indicator
            (fun w : R4 ↦ (f ∘ Prod.swap) w.1 * (w.2.1 - w.1.1)) (swapPair z)) =
          (Set.univ ×ˢ G).indicator (fun z : R4 ↦ f z.1 * (z.2.2 - z.1.2)) := funext fun z ↦ by
        by_cases hz : z.2 ∈ G <;> simp [swapPair, mem_swapSet'_iff, hz]
      rw [← integral_indicator hSG'_m] at hg'
      rw [integral_map continuous_swapPair.measurable.aemeasurable
        (f := (Set.univ ×ˢ swapSet' G).indicator
          (fun w : R4 ↦ (f ∘ Prod.swap) w.1 * (w.2.1 - w.1.1)))
        ((((hf.comp continuous_swap.measurable).comp measurable_fst).mul
          ((measurable_fst.comp measurable_snd).sub
            (measurable_fst.comp measurable_fst))).indicator hSG'_m).aestronglyMeasurable] at hg'
      rwa [heq_ind, integral_indicator hSG_m] at hg'
    have hint_sub : Integrable (fun z : R4 ↦ z.2 - z.1) η :=
      ((ContinuousLinearMap.snd ℝ R2 R2).comp_memLp' hη_mom.memLp_id).integrable one_le_two |>.sub
        (((ContinuousLinearMap.fst ℝ R2 R2).comp_memLp' hη_mom.memLp_id).integrable one_le_two)
    have hint_f : Integrable (fun z : R4 ↦ f z.1 • (z.2 - z.1)) η :=
      (hint_sub.norm.const_mul C).mono'
        ((hf.comp measurable_fst).aestronglyMeasurable.smul hint_sub.aestronglyMeasurable)
        (ae_of_all η fun z ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hC z.1) (norm_nonneg _))
    ext
    · rw [← ContinuousLinearMap.coe_fst' (R := ℝ),
        ← (ContinuousLinearMap.fst ℝ ℝ ℝ).integral_comp_comm hint_f, integral_smul_measure]
      simp [hint1]
    · rw [← ContinuousLinearMap.coe_snd' (R := ℝ),
        ← (ContinuousLinearMap.snd ℝ ℝ ℝ).integral_comp_comm hint_f, integral_smul_measure]
      simp [hint2]
  exact ⟨hη_prob, hη_mom, (mem_Gamma_iff).2 ⟨(isMartingaleMeasure_iff_integral_continuous_bdd η).2
    ⟨hη_prob, hη_mom, fun f hf ↦ h_zero f hf.measurable⟩, rfl⟩, h_zero⟩

end Lemma10

/-! ### 3. Perturbation to Measurable Dependence (`lem:11`) -/

section Lemma11

private theorem clamp_lipschitz {a b s t : ℝ} (hab : a ≤ b) (hst : s ≤ t) :
    0 ≤ max a (min b t) - max a (min b s) ∧ max a (min b t) - max a (min b s) ≤ t - s := by
  have h1 : max a (min b s) ≤ max a (min b t) := max_le_max_left a (min_le_min_left b hst)
  refine ⟨sub_nonneg.2 h1, ?_⟩
  rcases le_total t b with htb | hbt
  · rw [min_eq_right htb, min_eq_right (hst.trans htb)]
    rcases le_total a s with has | hsa
    · rw [max_eq_right has, max_eq_right (has.trans hst)]
    · rw [max_eq_left hsa]
      rcases le_total a t with hat | hta <;> [rw [max_eq_right hat]; rw [max_eq_left hta]] <;>
        linarith
  · rw [min_eq_left hbt, max_eq_right hab]
    rcases le_total b s with hbs | hsb
    · rw [min_eq_left hbs, max_eq_right hab]; linarith
    · rw [min_eq_right hsb]
      rcases le_total a s with has | hsa <;> [rw [max_eq_right has]; rw [max_eq_left hsa]] <;>
        linarith

private theorem DMulti_countable_cover {G : Set R2} (hG : IsMaximalMonotoneSet G)
    (hne : (DMulti G).Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ (D : ℕ → Set R2) (H : ℕ → ℝ → ℝ),
      (∀ m, MeasurableSet (D m)) ∧
      (∀ m, D m ⊆ DMulti G) ∧
      DMulti G = ⋃ m, D m ∧
      (∀ m, (D m).InjOn Prod.fst) ∧
      (∀ m, Continuous (H m)) ∧
      (∀ m, ∀ y ∈ D m, y.2 = H m y.1) ∧
      (∀ m, ∀ y ∈ D m, ∀ z ∈ D m, ‖y - z‖ ≤ ε) := by
  classical
  obtain ⟨u, v, huv, hD_eq⟩ := lemma_28 hG hne
  choose K h hK hlip hgraph using fun n ↦ lemma_27_graph_Icc hG (huv n).2.2
  let a : ℕ → ℝ := fun n ↦ min (u n).1 (v n).1
  let b : ℕ → ℝ := fun n ↦ max (u n).1 (v n).1
  have hab : ∀ n, a n ≤ b n := fun _ ↦ min_le_max
  let clamp : ℕ → ℝ → ℝ := fun n t ↦ max (a n) (min (b n) t)
  have hcl_mem : ∀ n t, clamp n t ∈ Icc (a n) (b n) := fun n t ↦
    ⟨le_max_left _ _, max_le (hab n) (min_le_left _ _)⟩
  have hcl_eq : ∀ {n t}, t ∈ Icc (a n) (b n) → clamp n t = t := fun ht ↦ by
    simp only [clamp, min_eq_right ht.2, max_eq_right ht.1]
  let H0 : ℕ → ℝ → ℝ := fun n t ↦ h n (clamp n t)
  have hH0_cont : ∀ n, Continuous (H0 n) := fun n ↦ by
    rw [Metric.continuous_iff]
    intro s δ hδ
    refine ⟨δ / K n, div_pos hδ (hK n), fun t hts ↦ ?_⟩
    rw [Real.dist_eq] at hts ⊢
    wlog hst : s ≤ t generalizing s t
    · rw [abs_sub_comm] at hts ⊢
      exact this t s hts (le_of_not_ge hst)
    obtain ⟨h0, hle⟩ := clamp_lipschitz (hab n) hst
    have hcl_le : clamp n s ≤ clamp n t := max_le_max_left (a n) (min_le_min_left (b n) hst)
    have hc_lip := hlip n (clamp n s) (clamp n t) (hcl_mem n s).1 hcl_le (hcl_mem n t).2
    have hH_le : h n (clamp n t) ≤ h n (clamp n s) := by
      linarith [hc_lip.1, div_nonneg (sub_nonneg.2 hcl_le) (hK n).le]
    rw [abs_of_nonpos (sub_nonpos.2 hH_le), neg_sub]
    rw [abs_of_nonneg (sub_nonneg.2 hst)] at hts
    calc h n (clamp n s) - h n (clamp n t)
        ≤ K n * (clamp n t - clamp n s) := hc_lip.2
      _ ≤ K n * (t - s) := mul_le_mul_of_nonneg_left hle (hK n).le
      _ < K n * (δ / K n) := mul_lt_mul_of_pos_left hts (hK n)
      _ = δ := mul_div_cancel₀ δ (hK n).ne'
  let M : ℕ → ℝ := fun n ↦ max 1 (K n)
  let N : ℕ → ℕ := fun n ↦ Nat.ceil ((b n - a n) * M n / ε) + 1
  have hN_pos : ∀ n, 0 < N n := fun _ ↦ Nat.succ_pos _
  have hM_ge1 : ∀ n, 1 ≤ M n := fun _ ↦ le_max_left _ _
  have hM_geK : ∀ n, K n ≤ M n := fun _ ↦ le_max_right _ _
  have hN_bd : ∀ n, (b n - a n) * M n ≤ (N n : ℝ) * ε := fun n ↦ by
    have h1 : (b n - a n) * M n / ε ≤ (N n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    exact (div_le_iff₀ hε).1 h1
  let left : ∀ n, Fin (N n) → ℝ := fun n k ↦ a n + (k : ℝ) * (b n - a n) / (N n : ℝ)
  let right : ∀ n, Fin (N n) → ℝ := fun n k ↦ a n + ((k : ℝ) + 1) * (b n - a n) / (N n : ℝ)
  let piece : ∀ n, Fin (N n) → Set R2 := fun n k ↦
    DInterval G (u n) (v n) ∩ (Icc (left n k) (right n k) ×ˢ Set.univ)
  have hcov : ∀ n, DInterval G (u n) (v n) = ⋃ k : Fin (N n), piece n k := fun n ↦ by
    refine Subset.antisymm (fun y hy ↦ ?_) (iUnion_subset fun _ ↦ inter_subset_left)
    have hy' : y ∈ (fun t ↦ (t, h n t)) '' Icc (a n) (b n) := (hgraph n) ▸ hy
    obtain ⟨t, ht, hteq⟩ := hy'
    have hty : t = y.1 := congrArg Prod.fst hteq
    subst hty
    rcases eq_or_lt_of_le (hab n) with hab_eq | hab_lt
    · refine mem_iUnion.2 ⟨⟨0, hN_pos n⟩, hy, ⟨?_, ?_⟩, trivial⟩ <;>
        simp [left, right, ← hab_eq, ht.1, hab_eq ▸ ht.2]
    · have hba : 0 < b n - a n := sub_pos.2 hab_lt
      have hN' : (0 : ℝ) < N n := by exact_mod_cast hN_pos n
      let q : ℝ := (y.1 - a n) * (N n : ℝ) / (b n - a n)
      have hq_nn : 0 ≤ q := by dsimp [q]; positivity [sub_nonneg.2 ht.1]
      have hq_le : q ≤ N n := by dsimp [q]; rw [div_le_iff₀ hba]; nlinarith [ht.2]
      have hq_eq : q * ((b n - a n) / (N n : ℝ)) = y.1 - a n := by
        dsimp [q]; field_simp [hba.ne', hN'.ne']
      let m : ℕ := min (N n - 1) ⌊q⌋₊
      have hm_lt : m < N n := lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt (hN_pos n) Nat.one_pos)
      refine mem_iUnion.2 ⟨⟨m, hm_lt⟩, hy, ⟨?_, ?_⟩, trivial⟩
      · have hm_le : (m : ℝ) ≤ q := (le_total (N n - 1) ⌊q⌋₊).elim
          (fun h ↦ by dsimp [m]; rw [min_eq_left h]; exact (Nat.le_floor_iff hq_nn).1 h)
          fun h ↦ by dsimp [m]; rw [min_eq_right h]; exact Nat.floor_le hq_nn
        have := mul_le_mul_of_nonneg_right hm_le (div_pos hba hN').le
        rw [hq_eq] at this; dsimp only [left, Fin.val_mk]; linarith [show
          (m : ℝ) * (b n - a n) / (N n : ℝ) = (m : ℝ) * ((b n - a n) / (N n : ℝ)) from by ring]
      · have hq_lt : q ≤ (m : ℝ) + 1 := (le_total (N n - 1) ⌊q⌋₊).elim
          (fun h ↦ by
            dsimp [m]; rw [min_eq_left h, Nat.cast_sub (hN_pos n), Nat.cast_one]; linarith)
          fun h ↦ by dsimp [m]; rw [min_eq_right h]; exact (Nat.lt_floor_add_one q).le
        have := mul_le_mul_of_nonneg_right hq_lt (div_pos hba hN').le
        rw [hq_eq] at this; dsimp only [right, Fin.val_mk]; linarith [show
          ((m : ℝ) + 1) * (b n - a n) / (N n : ℝ) =
            ((m : ℝ) + 1) * ((b n - a n) / (N n : ℝ)) from by ring]
  have _ : Nonempty (Σ n : ℕ, Fin (N n)) := ⟨⟨0, ⟨0, hN_pos 0⟩⟩⟩
  obtain ⟨φ, hφ_surj⟩ := exists_surjective_nat (Σ n : ℕ, Fin (N n))
  refine ⟨fun m ↦ piece (φ m).1 (φ m).2, fun m ↦ H0 (φ m).1,
    fun m ↦ (measurableSet_DInterval hG _ _).inter (measurableSet_Icc.prod MeasurableSet.univ),
    fun m ↦ inter_subset_left.trans
      (hD_eq.symm ▸ subset_iUnion (fun n ↦ DInterval G (u n) (v n)) _),
    ?_, fun m ↦ (DInterval_fst_injOn hG (huv _).2.2).mono inter_subset_left,
    fun m ↦ hH0_cont (φ m).1, fun m y hy ↦ ?_, fun m y hy z hz ↦ ?_⟩
  · rw [hD_eq]; refine Subset.antisymm (iUnion_subset fun n ↦ hcov n ▸ iUnion_subset fun k ↦ ?_)
      (iUnion_subset fun m ↦ inter_subset_left.trans
        (subset_iUnion (fun n ↦ DInterval G (u n) (v n)) (φ m).1))
    obtain ⟨m, hm⟩ := hφ_surj ⟨n, k⟩
    rw [show piece n k = piece (φ m).1 (φ m).2 by rw [hm]]
    exact subset_iUnion (fun m ↦ piece (φ m).1 (φ m).2) m
  · obtain ⟨t, ht, hteq⟩ := (hgraph (φ m).1) ▸ hy.1
    have hty : t = y.1 := congrArg Prod.fst hteq
    subst hty; exact (congrArg Prod.snd hteq).symm.trans (by simp [H0, hcl_eq ht])
  · wlog hle : y.1 ≤ z.1 generalizing y z
    · rw [norm_sub_rev]; exact this z hz y hy (le_of_not_ge hle)
    obtain ⟨ty, hty, hy_eq⟩ := (hgraph (φ m).1) ▸ hy.1
    obtain ⟨tz, htz, hz_eq⟩ := (hgraph (φ m).1) ▸ hz.1
    have hy1 : ty = y.1 := congrArg Prod.fst hy_eq
    have hz1 : tz = z.1 := congrArg Prod.fst hz_eq
    subst hy1 hz1
    have hN' : (0 : ℝ) < N (φ m).1 := by exact_mod_cast hN_pos (φ m).1
    have hdx : |y.1 - z.1| ≤ (b (φ m).1 - a (φ m).1) / (N (φ m).1 : ℝ) := by
      have hdiff : right (φ m).1 (φ m).2 - left (φ m).1 (φ m).2 =
          (b (φ m).1 - a (φ m).1) / (N (φ m).1 : ℝ) := by dsimp only [left, right]; ring
      rw [abs_le]; constructor <;> linarith [hy.2.1.1, hy.2.1.2, hz.2.1.1, hz.2.1.2]
    have hdy : |y.2 - z.2| ≤ K (φ m).1 * |y.1 - z.1| := by
      rw [(congrArg Prod.snd hy_eq).symm, (congrArg Prod.snd hz_eq).symm]
      have hc := hlip (φ m).1 y.1 z.1 hty.1 hle htz.2
      rw [abs_sub_comm y.1 z.1,
        abs_of_nonneg (by linarith [hc.1, div_nonneg (sub_nonneg.2 hle) (hK (φ m).1).le]),
        abs_of_nonneg (sub_nonneg.2 hle)]
      exact hc.2
    have hstep : M (φ m).1 * ((b (φ m).1 - a (φ m).1) / (N (φ m).1 : ℝ)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ hN']; linarith [hN_bd (φ m).1]
    rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le (hdx.trans ((le_mul_of_one_le_left (div_nonneg (sub_nonneg.2 (hab _)) hN'.le)
        (hM_ge1 _)).trans hstep))
      (hdy.trans ((mul_le_mul (hM_geK _) hdx (abs_nonneg _)
        (by linarith [hM_ge1 (φ m).1])).trans hstep))

private theorem lemma_11_piece {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → R2} (hXm : Measurable X) (hYm : Measurable Y)
    [NullSingletonClass (P.map Y)] {F : Set R2} (hFm : MeasurableSet F)
    {H : ℝ → ℝ} (hHc : Continuous H) (hH : ∀ y ∈ F, y.2 = H y.1)
    {g₁ g₂ : R2 → R2} (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    (hX_or : ∀ᵐ ω ∂(P.restrict (Y ⁻¹' F)), X ω = g₁ (Y ω) ∨ X ω = g₂ (Y ω)) :
    ∃ (Z : Ω → R2) (f : R2 → R2), Measurable Z ∧ Measurable f ∧ (∀ ω ∈ Y ⁻¹' F, Z ω ∈ F) ∧
      (P.restrict (Y ⁻¹' F)).map Z = (P.restrict (Y ⁻¹' F)).map Y ∧
      X =ᵐ[P.restrict (Y ⁻¹' F)] f ∘ Z := by
  classical
  let A : Set Ω := Y ⁻¹' F
  have hAm : MeasurableSet A := hFm.preimage hYm
  by_cases hPA : P A = 0
  · refine ⟨Y, g₁, hYm, hg₁, fun _ hω ↦ hω, rfl, ?_⟩
    exact ae_iff.2 (measure_mono_null (subset_univ _) (by simp [A, hPA]))
  have hPA_top : P A ≠ ∞ := measure_ne_top P A
  let Pm : Measure Ω := (P A)⁻¹ • P.restrict A
  have _ : IsProbabilityMeasure Pm := ⟨by
    simp only [Pm, smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel hPA hPA_top⟩
  have hinv_ne0 : (P A)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 hPA_top
  suffices hPm : ∃ (Z : Ω → R2) (f : R2 → R2), Measurable Z ∧ Measurable f ∧
      (∀ ω ∈ A, Z ω ∈ F) ∧ Pm.map Z = Pm.map Y ∧ X =ᵐ[Pm] f ∘ Z by
    obtain ⟨Z, f, hZm, hfm, hZF, hmap_Pm, hX_Pm⟩ := hPm
    refine ⟨Z, f, hZm, hfm, hZF, Measure.ext fun s hs ↦ ?_, ae_iff.2 ?_⟩
    · have hm := congrArg (fun m : Measure R2 ↦ P A * m s) hmap_Pm
      rw [Measure.map_apply hZm hs, Measure.map_apply hYm hs] at hm
      simp only [Pm, smul_apply, smul_eq_mul, ← mul_assoc,
        ENNReal.mul_inv_cancel hPA hPA_top, one_mul] at hm
      rwa [Measure.map_apply hZm hs, Measure.map_apply hYm hs]
    · have h0 := ae_iff.1 hX_Pm
      simp only [Pm, smul_apply, smul_eq_mul, mul_eq_zero] at h0
      exact h0.resolve_left hinv_ne0
  have hPm_Ac : Pm Aᶜ = 0 := by
    simp [Pm, smul_apply, smul_eq_mul, Measure.restrict_apply hAm.compl]
  have hPm_A : ∀ᵐ ω ∂Pm, ω ∈ A := ae_iff.2 hPm_Ac
  have hfst_m : Measurable (Prod.fst ∘ Y) := measurable_fst.comp hYm
  let μ : Measure ℝ := Pm.map (Prod.fst ∘ Y)
  have _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hfst_m.aemeasurable).2 inferInstance
  have _ : NullSingletonClass μ := ⟨fun t ↦ by
    rw [Measure.map_apply hfst_m (measurableSet_singleton t),
      ← measure_inter_add_sdiff ((Prod.fst ∘ Y) ⁻¹' {t}) hAm]
    have h1 : Pm (((Prod.fst ∘ Y) ⁻¹' {t}) \ A) = 0 := measure_mono_null (fun _ h ↦ h.2) hPm_Ac
    have hP0 : P (Y ⁻¹' {(t, H t)}) = 0 := by
      rw [← Measure.map_apply hYm (measurableSet_singleton _)]; exact measure_singleton _
    have hsub : ((Prod.fst ∘ Y) ⁻¹' {t}) ∩ A ⊆ Y ⁻¹' {(t, H t)} := fun ω ⟨ht, hω⟩ ↦
      Prod.ext ht ((hH _ hω).trans (congrArg H ht))
    have h2 : Pm (((Prod.fst ∘ Y) ⁻¹' {t}) ∩ A) = 0 := measure_mono_null hsub (by
      simp only [Pm, smul_apply, smul_eq_mul, Measure.restrict_apply' hAm]
      exact le_antisymm ((mul_le_mul_of_nonneg_left (measure_mono inter_subset_left) bot_le).trans
        (by simp [hP0])) bot_le)
    rw [h1, h2, zero_add]⟩
  let E₁ : Set Ω := {ω | X ω = g₁ (Y ω)}; let E₂ : Set Ω := E₁ᶜ
  have hE₁m : MeasurableSet E₁ := measurableSet_eq_fun hXm (hg₁.comp hYm)
  have hE₂m : MeasurableSet E₂ := hE₁m.compl
  have hX_Pm_or : ∀ᵐ ω ∂Pm, X ω = g₁ (Y ω) ∨ X ω = g₂ (Y ω) := by
    rw [ae_iff]; simp only [Pm, smul_apply, smul_eq_mul, A]; rw [ae_iff.1 hX_or, mul_zero]
  by_cases hE₁0 : Pm E₁ = 0
  · refine ⟨Y, g₂, hYm, hg₂, fun _ hω ↦ hω, rfl,
      (hX_Pm_or.and (ae_iff.2 (by simpa [not_not] using hE₁0))).mono
        fun _ ⟨hor, hn⟩ ↦ hor.resolve_left hn⟩
  by_cases hE₂0 : Pm E₂ = 0
  · exact ⟨Y, g₁, hYm, hg₁, fun _ hω ↦ hω, rfl, ae_iff.2 (show Pm {ω | ¬ω ∈ E₁} = 0 from hE₂0)⟩
  let U : Ω → ℝ := fun ω ↦ cdf μ (Y ω).1
  have hUm : Measurable U := (monotone_cdf μ).measurable.comp hfst_m
  have hU_map : Pm.map U = volume.restrict (Icc (0 : ℝ) 1) := by
    rw [show U = cdf μ ∘ (Prod.fst ∘ Y) from rfl,
      ← Measure.map_map (monotone_cdf μ).measurable hfst_m]
    exact Measure.cdf_map_eq_volume_restrict μ
  have _ : NullSingletonClass (Pm.map U) := ⟨fun t ↦ by
    rw [hU_map, Measure.restrict_apply (measurableSet_singleton t)]
    exact measure_mono_null inter_subset_left Real.volume_singleton⟩
  let P₁ : Measure Ω := (Pm E₁)⁻¹ • Pm.restrict E₁
  let P₂ : Measure Ω := (Pm E₂)⁻¹ • Pm.restrict E₂
  have mkP {E : Set Ω} (hE : Pm E ≠ 0) : IsProbabilityMeasure ((Pm E)⁻¹ • Pm.restrict E) := ⟨by
    simp only [smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel hE (measure_ne_top Pm E)⟩
  have _ : IsProbabilityMeasure P₁ := mkP hE₁0; have _ : IsProbabilityMeasure P₂ := mkP hE₂0
  let ν₁ : Measure ℝ := P₁.map U; let ν₂ : Measure ℝ := P₂.map U
  have _ : IsProbabilityMeasure ν₁ :=
    (Measure.isProbabilityMeasure_map_iff hUm.aemeasurable).2 inferInstance
  have _ : IsProbabilityMeasure ν₂ :=
    (Measure.isProbabilityMeasure_map_iff hUm.aemeasurable).2 inferInstance
  have mkNull {E : Set Ω} (hE : Pm E ≠ 0) :
      NullSingletonClass (((Pm E)⁻¹ • Pm.restrict E).map U) := ⟨fun t ↦ by
    rw [Measure.map_apply hUm (measurableSet_singleton t), smul_apply, smul_eq_mul,
      Measure.restrict_apply (hUm (measurableSet_singleton t))]
    refine le_antisymm ((mul_le_mul_of_nonneg_left (measure_mono inter_subset_left) bot_le).trans
      ?_) bot_le
    rw [← Measure.map_apply hUm (measurableSet_singleton t), measure_singleton, mul_zero]⟩
  have _ : NullSingletonClass ν₁ := mkNull hE₁0; have _ : NullSingletonClass ν₂ := mkNull hE₂0
  let p₁ : ℝ := (Pm E₁).toReal; let p₂ : ℝ := (Pm E₂).toReal
  have hp₁_pos : 0 < p₁ := ENNReal.toReal_pos hE₁0 (measure_ne_top Pm E₁)
  have hp₂_pos : 0 < p₂ := ENNReal.toReal_pos hE₂0 (measure_ne_top Pm E₂)
  have hp_sum : p₁ + p₂ = 1 := by
    rw [← ENNReal.toReal_add (measure_ne_top Pm E₁) (measure_ne_top Pm E₂),
      ← measure_union disjoint_compl_right hE₂m, Set.union_compl_self, measure_univ,
      ENNReal.toReal_one]
  have hof₁ : ENNReal.ofReal p₁ = Pm E₁ := ENNReal.ofReal_toReal (measure_ne_top Pm E₁)
  have hof₂ : ENNReal.ofReal p₂ = Pm E₂ := ENNReal.ofReal_toReal (measure_ne_top Pm E₂)
  let V : Ω → ℝ := fun ω ↦ if ω ∈ E₁ then p₁ * cdf ν₁ (U ω) else p₁ + p₂ * cdf ν₂ (U ω)
  have hVm : Measurable V :=
    (measurable_const.mul ((monotone_cdf ν₁).measurable.comp hUm)).ite hE₁m
      (measurable_const.add (measurable_const.mul ((monotone_cdf ν₂).measurable.comp hUm)))
  have hV_map : Pm.map V = volume.restrict (Icc (0 : ℝ) 1) := by
    refine Measure.ext_of_Iic _ _ fun t ↦ ?_
    rw [Measure.map_apply hVm measurableSet_Iic, Measure.restrict_apply measurableSet_Iic,
      ← measure_inter_add_sdiff (V ⁻¹' Iic t) hE₁m]
    have hpc {E : Set Ω} (hEm : MeasurableSet E) (hE0 : Pm E ≠ 0) (S : Set ℝ)
        (hmS : MeasurableSet S) (heq : V ⁻¹' Iic t ∩ E = U ⁻¹' S ∩ E) :
        Pm (V ⁻¹' Iic t ∩ E) = Pm E * (((Pm E)⁻¹ • Pm.restrict E).map U) S := by
      rw [heq, Measure.map_apply hUm hmS, ← Measure.restrict_apply' hEm]
      have hsm : ((Pm E)⁻¹ • Pm.restrict E) (U ⁻¹' S) =
          (Pm E)⁻¹ * Pm.restrict E (U ⁻¹' S) := by simp [smul_apply]
      rw [hsm, ← mul_assoc, ENNReal.mul_inv_cancel hE0 (measure_ne_top Pm E), one_mul]
    have h1 := hpc hE₁m hE₁0 {u | p₁ * cdf ν₁ u ≤ t}
      (measurableSet_le (measurable_const.mul (monotone_cdf ν₁).measurable) measurable_const)
      (by ext ω; by_cases h : ω ∈ E₁ <;> simp [V, h])
    have h2 : Pm ((V ⁻¹' Iic t) \ E₁) = Pm E₂ * ν₂ {u | p₁ + p₂ * cdf ν₂ u ≤ t} :=
      hpc hE₂m hE₂0 {u | p₁ + p₂ * cdf ν₂ u ≤ t}
        (measurableSet_le (measurable_const.add (measurable_const.mul
          (monotone_cdf ν₂).measurable)) measurable_const)
        (by ext ω; by_cases h : ω ∈ E₁ <;> simp [V, E₂, h])
    rw [h1, h2]
    have emp₂ (ht : t < p₁) : {u | p₁ + p₂ * cdf ν₂ u ≤ t} = ∅ :=
      eq_empty_iff_forall_notMem.2 fun u hu ↦
        by change p₁ + p₂ * cdf ν₂ u ≤ t at hu; linarith [mul_nonneg hp₂_pos.le (cdf_nonneg ν₂ u)]
    have univ₁ (ht : p₁ ≤ t) : {u | p₁ * cdf ν₁ u ≤ t} = univ :=
      eq_univ_of_forall fun u ↦ (mul_le_of_le_one_right hp₁_pos.le (cdf_le_one ν₁ u)).trans ht
    have hI_le (h0 : 0 ≤ t) (h1 : t ≤ 1) : Iic t ∩ Icc (0 : ℝ) 1 = Icc 0 t :=
      Subset.antisymm (fun _ ⟨hx, ha, _⟩ ↦ ⟨ha, hx⟩) fun _ ⟨ha, hx⟩ ↦ ⟨hx, ha, hx.trans h1⟩
    rcases lt_or_ge t 0 with ht0 | ht0
    · have hS1 : {u | p₁ * cdf ν₁ u ≤ t} = ∅ := eq_empty_iff_forall_notMem.2 fun u hu ↦ by
        change p₁ * cdf ν₁ u ≤ t at hu; linarith [mul_nonneg hp₁_pos.le (cdf_nonneg ν₁ u)]
      have hI : Iic t ∩ Icc (0 : ℝ) 1 = ∅ :=
        eq_empty_iff_forall_notMem.2 fun x hx ↦ by linarith [mem_Iic.1 hx.1, (mem_Icc.1 hx.2).1]
      simp [hS1, emp₂ (ht0.trans hp₁_pos), hI]
    · rcases lt_or_ge t p₁ with htp₁ | htp₁
      · have hS1 : {u | p₁ * cdf ν₁ u ≤ t} = {u | cdf ν₁ u ≤ t / p₁} := by
          ext u; simp only [mem_ofPred_eq]; rw [le_div_iff₀' hp₁_pos]
        rw [hS1, emp₂ htp₁, measure_empty, mul_zero, add_zero, hI_le ht0 (by linarith),
          Real.volume_Icc, sub_zero, Measure.cdf_sublevel_measure ν₁ (t / p₁)
            ((div_lt_one hp₁_pos).2 htp₁), ← hof₁, ← ENNReal.ofReal_mul hp₁_pos.le,
          mul_div_cancel₀ t hp₁_pos.ne']
      · rcases lt_or_ge t 1 with ht1 | ht1
        · have hS2 : {u | p₁ + p₂ * cdf ν₂ u ≤ t} = {u | cdf ν₂ u ≤ (t - p₁) / p₂} := by
            ext u; simp only [mem_ofPred_eq]
            exact ((le_div_iff₀' hp₂_pos).trans le_sub_iff_add_le').symm
          rw [univ₁ htp₁, hS2, measure_univ, mul_one, Measure.cdf_sublevel_measure ν₂
              ((t - p₁) / p₂) ((div_lt_one hp₂_pos).2 (by linarith)), ← hof₂,
            ← ENNReal.ofReal_mul hp₂_pos.le, mul_div_cancel₀ _ hp₂_pos.ne', ← hof₁,
            ← ENNReal.ofReal_add hp₁_pos.le (sub_nonneg.2 htp₁), add_sub_cancel,
            hI_le ht0 ht1.le, Real.volume_Icc, sub_zero]
        · have hS2 : {u | p₁ + p₂ * cdf ν₂ u ≤ t} = univ := eq_univ_of_forall fun u ↦ by
            change p₁ + p₂ * cdf ν₂ u ≤ t
            linarith [mul_le_of_le_one_right hp₂_pos.le (cdf_le_one ν₂ u)]
          have hI : Iic t ∩ Icc (0 : ℝ) 1 = Icc 0 1 :=
            Subset.antisymm (fun _ h ↦ h.2) fun _ h ↦ ⟨h.2.trans ht1, h⟩
          rw [univ₁ (by linarith), hS2, measure_univ, measure_univ, mul_one, mul_one,
            ← measure_union disjoint_compl_right hE₂m, Set.union_compl_self, measure_univ, hI,
            Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
  let Z_raw : Ω → R2 := fun ω ↦ (μ.quantile (V ω), H (μ.quantile (V ω)))
  have hZraw_m : Measurable Z_raw := ((Measure.measurable_quantile μ).comp hVm).prodMk
    (hHc.measurable.comp ((Measure.measurable_quantile μ).comp hVm))
  let Z : Ω → R2 := fun ω ↦ if Z_raw ω ∈ F then Z_raw ω else Y ω
  have hZm : Measurable Z := hZraw_m.ite (hZraw_m hFm) hYm
  have hZ_F : ∀ ω ∈ A, Z ω ∈ F := fun ω hω ↦ by dsimp only [Z]; split_ifs <;> assumption
  have hZraw_map : Pm.map Z_raw = Pm.map Y := by
    have hg_m : Measurable (fun t : ℝ ↦ (t, H t)) := measurable_id.prodMk hHc.measurable
    have hq_map : Pm.map (fun ω ↦ μ.quantile (V ω)) = μ := by
      rw [show (fun ω ↦ μ.quantile (V ω)) = μ.quantile ∘ V from rfl,
        ← Measure.map_map (Measure.measurable_quantile μ) hVm, hV_map,
        ← restrict_Ioo_eq_restrict_Icc, Measure.map_quantile_volume_Ioo]
    have h1 : Pm.map Z_raw = μ.map (fun t ↦ (t, H t)) := by
      rw [← hq_map]
      exact (Measure.map_map hg_m (f := fun ω ↦ μ.quantile (V ω))
        ((Measure.measurable_quantile μ).comp hVm)).symm
    have h2 : Pm.map Y = μ.map (fun t ↦ (t, H t)) := by
      rw [show μ = Pm.map (Prod.fst ∘ Y) from rfl, Measure.map_map hg_m hfst_m]
      exact Measure.map_congr (hPm_A.mono fun ω hω ↦ Prod.ext rfl (hH _ hω))
    exact h1.trans h2.symm
  have hZraw_F : ∀ᵐ ω ∂Pm, Z_raw ω ∈ F := ae_iff.2 (by
    rw [show {ω | Z_raw ω ∉ F} = Z_raw ⁻¹' Fᶜ from rfl, ← Measure.map_apply hZraw_m hFm.compl,
      hZraw_map, Measure.map_apply hYm hFm.compl]; exact hPm_Ac)
  have hZ_eq : Z =ᵐ[Pm] Z_raw := hZraw_F.mono fun ω hω ↦ by dsimp only [Z]; split_ifs; rfl
  have hZ_map : Pm.map Z = Pm.map Y := (Measure.map_congr hZ_eq).trans hZraw_map
  let u_inv : ℝ → ℝ := fun v ↦
    if v ≤ p₁ then ν₁.quantile (v / p₁) else ν₂.quantile ((v - p₁) / p₂)
  have hu_inv_m : Measurable u_inv :=
    ((Measure.measurable_quantile ν₁).comp (measurable_id.div_const p₁)).ite measurableSet_Iic
      ((Measure.measurable_quantile ν₂).comp ((measurable_id.sub_const p₁).div_const p₂))
  let reconY : R2 → R2 := fun z ↦ let t := μ.quantile (u_inv (cdf μ z.1)); (t, H t)
  have hrecon_m : Measurable reconY :=
    have hq := (Measure.measurable_quantile μ).comp
      (hu_inv_m.comp ((monotone_cdf μ).measurable.comp measurable_fst))
    hq.prodMk (hHc.measurable.comp hq)
  let f : R2 → R2 := fun z ↦ if cdf μ z.1 ≤ p₁ then g₁ (reconY z) else g₂ (reconY z)
  have hfm : Measurable f := (hg₁.comp hrecon_m).ite
    (((monotone_cdf μ).measurable.comp measurable_fst) measurableSet_Iic) (hg₂.comp hrecon_m)
  have h_cdf_q : ∀ᵐ ω ∂Pm, cdf μ (μ.quantile (V ω)) = V ω :=
    ae_of_ae_map hVm.aemeasurable (hV_map ▸ Measure.cdf_quantile_ae μ)
  have h_q_cdf : ∀ᵐ ω ∂Pm, μ.quantile (U ω) = (Y ω).1 :=
    ae_of_ae_map hfst_m.aemeasurable (Measure.quantile_cdf_ae μ)
  have ae_of_sub {E : Set Ω} (hEm : MeasurableSet E) {p : Ω → Prop}
      (hP : ∀ᵐ ω ∂((Pm E)⁻¹ • Pm.restrict E), p ω) : ∀ᵐ ω ∂Pm, ω ∈ E → p ω := by
    rw [ae_iff, show {ω | ¬(ω ∈ E → p ω)} = {ω | ¬p ω} ∩ E from by ext; simp [not_imp, and_comm]]
    rw [ae_iff] at hP
    simp only [smul_apply, smul_eq_mul, Measure.restrict_apply' hEm, mul_eq_zero] at hP
    exact hP.resolve_left (ENNReal.inv_ne_zero.2 (measure_ne_top Pm E))
  have h_q1 : ∀ᵐ ω ∂Pm, ω ∈ E₁ → ν₁.quantile (cdf ν₁ (U ω)) = U ω :=
    ae_of_sub hE₁m (ae_of_ae_map hUm.aemeasurable (Measure.quantile_cdf_ae ν₁))
  have h_q2 : ∀ᵐ ω ∂Pm, ω ∈ E₂ → ν₂.quantile (cdf ν₂ (U ω)) = U ω :=
    ae_of_sub hE₂m (ae_of_ae_map hUm.aemeasurable (Measure.quantile_cdf_ae ν₂))
  have h_gt_p1 : ∀ᵐ ω ∂Pm, ω ∈ E₂ → 0 < cdf ν₂ (U ω) := by
    have hgt : ∀ᵐ u ∂ν₂, 0 < cdf ν₂ u := ae_iff.2 (by
      rw [show {a | ¬0 < cdf ν₂ a} = {x | cdf ν₂ x ≤ 0} from by ext; simp [not_lt]]
      exact (Measure.cdf_sublevel_measure ν₂ 0 zero_lt_one).trans ENNReal.ofReal_zero)
    exact ae_of_sub hE₂m (ae_of_ae_map hUm.aemeasurable hgt)
  refine ⟨Z, f, hZm, hfm, hZ_F, hZ_map, ?_⟩
  filter_upwards [hPm_A, hZ_eq, h_cdf_q, h_q_cdf, h_q1, h_q2, h_gt_p1, hX_Pm_or] with
    ω hA hZ hcq hqc hq1 hq2 hpos hor
  have hcZ : cdf μ (Z ω).1 = V ω := hZ ▸ hcq
  have hV_le : V ω ≤ p₁ ↔ ω ∈ E₁ := by
    by_cases hE : ω ∈ E₁ <;> [simp [V, hE, mul_le_of_le_one_right hp₁_pos.le (cdf_le_one ν₁ _)];
      simp [V, hE, (lt_add_of_pos_right _ (mul_pos hp₂_pos (hpos hE))).not_ge]]
  have hrecon_eq : reconY (Z ω) = Y ω := by
    have hu : u_inv (V ω) = U ω := by
      dsimp only [u_inv]; split_ifs with hle
      · have hE := hV_le.1 hle
        simpa [V, hE, mul_div_cancel_left₀ _ hp₁_pos.ne'] using hq1 hE
      · have hE := mt hV_le.2 hle
        simpa [V, hE, add_sub_cancel_left, mul_div_cancel_left₀ _ hp₂_pos.ne'] using hq2 hE
    simp only [reconY, hcZ, hu, hqc]; exact Prod.ext rfl (hH _ hA).symm
  dsimp only [Function.comp_apply, f]; rw [hcZ, hrecon_eq]
  split_ifs with hle
  · exact hV_le.1 hle
  · exact hor.resolve_left (mt hV_le.2 hle)

private theorem meas_pw {α : Type*} [MeasurableSpace α] (A : ℕ → Set α)
    [∀ x, Decidable (∃ m, x ∈ A m)] (ψ : ℕ → α → R2) (φ : α → R2)
    (hA : ∀ m, MeasurableSet (A m)) (hAd : Pairwise fun i j ↦ Disjoint (A i) (A j))
    (hψ : ∀ m, Measurable (ψ m)) (hφ : Measurable φ) :
    Measurable (fun x ↦ if h : ∃ m, x ∈ A m then ψ h.choose x else φ x) := by
  intro s hs
  have heq : (fun x ↦ if h : ∃ m, x ∈ A m then ψ h.choose x else φ x) ⁻¹' s =
      (⋃ m, A m ∩ ψ m ⁻¹' s) ∪ ((⋃ m, A m)ᶜ ∩ φ ⁻¹' s) := by
    ext x; simp only [mem_preimage, mem_union, mem_iUnion, mem_inter_iff, mem_compl_iff]
    split_ifs with h
    · exact ⟨fun hx ↦ Or.inl ⟨h.choose, h.choose_spec, hx⟩, fun hx ↦ hx.elim
        (fun ⟨m, hm, hψs⟩ ↦ (by_contra fun hne ↦ Set.disjoint_left.1 (hAd hne) hm h.choose_spec :
          m = h.choose) ▸ hψs)
        fun hn ↦ absurd h hn.1⟩
    · exact ⟨fun hx ↦ Or.inr ⟨h, hx⟩,
        fun hx ↦ hx.elim (fun ⟨m, hm, _⟩ ↦ absurd ⟨m, hm⟩ h) And.right⟩
  rw [heq]; exact (MeasurableSet.iUnion fun m ↦ (hA m).inter (hs.preimage (hψ m))).union
    ((MeasurableSet.iUnion hA).compl.inter (hs.preimage hφ))

private theorem pw_on {α : Type*} {S : ℕ → Set α} [∀ x, Decidable (∃ k, x ∈ S k)]
    (hd : Pairwise fun i j ↦ Disjoint (S i) (S j))
    (ψ : ℕ → α → R2) (φ : α → R2) {m : ℕ} {x : α} (hx : x ∈ S m) :
    (if h : ∃ k, x ∈ S k then ψ h.choose x else φ x) = ψ m x := by
  have hex : ∃ k, x ∈ S k := ⟨m, hx⟩
  simp only [dite_eq_left hex, show hex.choose = m from
    by_contra fun h ↦ Set.disjoint_left.1 (hd h) hex.choose_spec hx]

/-- **Lemma 11 (`\label{lem:11}`)**: for atomless `P.map Y` and a dual-optimal map `X` taking
values in `G` with `X = Y` on `Y ∈ G`, there is an `ε`-close law-preserving perturbation `Z`
of `Y` making `X` measurably dependent on `Z` almost surely. -/
theorem lemma_11 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) {X Y : Ω → ℝ × ℝ}
    (hXm : Measurable X) (hYm : Measurable Y) (hX_G : ∀ᵐ ω ∂P, X ω ∈ G)
    (hXY_on_G : ∀ᵐ ω ∂P, Y ω ∈ G → X ω = Y ω)
    (hcost : ∀ᵐ ω ∂P, (cost (X ω) (Y ω) : EReal) = phiG G (Y ω))
    [NullSingletonClass (P.map Y)] {ε : ℝ} (hε : 0 < ε) :
    ∃ Z : Ω → ℝ × ℝ, Measurable Z ∧ P.map Z = P.map Y ∧ (∀ ω, ‖Z ω - Y ω‖ ≤ ε) ∧
      ∃ f : ℝ × ℝ → ℝ × ℝ, Measurable f ∧ X =ᵐ[P] f ∘ Z := by
  classical
  have hG_m : MeasurableSet G := hG.isClosed.measurableSet
  have harg_ae : ∀ᵐ ω ∂P, X ω ∈ ArgG G (Y ω) :=
    (hX_G.and hcost).mono fun _ ⟨h1, h2⟩ ↦ mem_ArgG_iff.2 ⟨h1, h2.symm⟩
  have hAE_exc : ∀ᵐ ω ∂P, Y ω ∉ udomArg G \ domGradPhi G := by
    rw [ae_iff, show {ω | ¬Y ω ∉ udomArg G \ domGradPhi G} =
        Y ⁻¹' (udomArg G \ domGradPhi G) from by ext; simp,
      ← Measure.map_apply hYm (theorem_9 hG).2.1.1.measurableSet]
    exact (theorem_9 hG).2.1.1.countable.measure_zero (P.map Y)
  have hdom_cov : ∀ y ∈ domArg G,
      y ∈ G ∨ y ∈ domGradPhi G \ G ∨ y ∈ DMulti G ∨ y ∈ udomArg G \ domGradPhi G := fun y hy ↦ by
    by_cases hyG : y ∈ G; · exact Or.inl hyG
    by_cases hyD : y ∈ domGradPhi G; · exact Or.inr (Or.inl ⟨hyD, hyG⟩)
    by_cases hnt : (ArgG G y).Nontrivial
    · exact Or.inr (Or.inr (Or.inl (mem_DMulti_iff.2 ⟨⟨hy, hyG⟩, hnt⟩)))
    · obtain ⟨x, hx⟩ := mem_domArg_iff.1 hy
      rw [Set.not_nontrivial_iff] at hnt
      exact Or.inr (Or.inr (Or.inr ⟨mem_udomArg_iff.2 ⟨x, hx, fun _ hz ↦ hnt hz hx⟩, hyD⟩))
  by_cases hne : (DMulti G).Nonempty
  swap
  · refine ⟨Y, hYm, rfl, fun _ ↦ by simpa using hε.le,
      fun y ↦ if y ∈ G then y else DcPhi G y,
      measurable_id.ite hG_m (measurable_DcPhi G), ?_⟩
    filter_upwards [harg_ae, hXY_on_G, hAE_exc] with ω harg hG_eq hex
    have hD_emp : Y ω ∉ DMulti G := fun h ↦ hne ⟨_, h⟩
    rcases hdom_cov (Y ω) (mem_domArg_iff.2 ⟨_, harg⟩) with h1 | h2 | h3 | h4
    · simp [h1, hG_eq h1]
    · simp only [Function.comp_apply, h2.2, ↓reduceIte]
      have hsing := lemma_24 hG h2; rw [hsing, mem_singleton_iff] at harg; exact harg
    · exact absurd h3 hD_emp
    · exact absurd h4 hex
  obtain ⟨D, H, hD_m, hD_sub, hD_eq, _, hH_c, hH_eq, hD_diam⟩ :=
    DMulti_countable_cover hG hne hε
  let F : ℕ → Set R2 := fun m ↦ D m \ ⋃ k < m, D k
  have hF_m : ∀ m, MeasurableSet (F m) := fun m ↦
    (hD_m m).diff (MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ ↦ hD_m k)
  have hF_DMulti : ∀ m, F m ⊆ DMulti G := fun m ↦ sdiff_subset.trans (hD_sub m)
  have hF_disj : Pairwise fun i j ↦ Disjoint (F i) (F j) := fun i j hij ↦
    Set.disjoint_left.2 fun _ hi hj ↦ (lt_or_gt_of_ne hij).elim
      (fun h ↦ hj.2 (mem_iUnion₂.2 ⟨i, h, hi.1⟩)) fun h ↦ hi.2 (mem_iUnion₂.2 ⟨j, h, hj.1⟩)
  have hF_union : (⋃ m, F m) = DMulti G := hD_eq ▸ Subset.antisymm
    (iUnion_subset fun m ↦ sdiff_subset.trans (subset_iUnion D m)) fun y hy ↦
      have hex : ∃ k, y ∈ D k := mem_iUnion.1 hy
      mem_iUnion.2 ⟨Nat.find hex, Nat.find_spec hex, fun hlt ↦
        let ⟨k, hk, hDk⟩ := mem_iUnion₂.1 hlt; Nat.find_min hex hk hDk⟩
  obtain ⟨hArg3_cnt, g₁, g₂, hg₁, hg₂, _, hg_eq⟩ := lemma_29 hG
  have hAE_arg3 : ∀ᵐ ω ∂P, Y ω ∉ Arg3Set G := by
    rw [ae_iff, show {ω | ¬Y ω ∉ Arg3Set G} = Y ⁻¹' Arg3Set G from by
        ext; simp only [mem_ofPred_eq, not_not, mem_preimage],
      ← Measure.map_apply hYm hArg3_cnt.measurableSet]
    exact hArg3_cnt.measure_zero (P.map Y)
  have hX_or : ∀ m, ∀ᵐ ω ∂(P.restrict (Y ⁻¹' F m)), X ω = g₁ (Y ω) ∨ X ω = g₂ (Y ω) := fun m ↦
    (ae_restrict_iff' ((hF_m m).preimage hYm)).2 <|
      (harg_ae.and hAE_arg3).mono fun ω ⟨harg, hn3⟩ hω ↦ by
        rwa [(hg_eq (Y ω) ⟨hF_DMulti m hω, hn3⟩).1, mem_insert_iff, mem_singleton_iff] at harg
  choose Zm fm hZm_m hfm_m hZm_F hZm_map hZm_X using fun m ↦ lemma_11_piece hXm hYm (hF_m m)
    (hH_c m) (fun y hy ↦ hH_eq m y hy.1) hg₁ hg₂ (hX_or m)
  let A : ℕ → Set Ω := fun m ↦ Y ⁻¹' F m
  have hA_m : ∀ m, MeasurableSet (A m) := fun m ↦ (hF_m m).preimage hYm
  have hA_disj : Pairwise fun i j ↦ Disjoint (A i) (A j) := fun _ _ hij ↦ (hF_disj hij).preimage Y
  let Z : Ω → R2 := fun ω ↦ if h : ∃ m, ω ∈ A m then Zm h.choose ω else Y ω
  let f_multi : R2 → R2 := fun y ↦ if h : ∃ m, y ∈ F m then fm h.choose y else y
  let f : R2 → R2 := fun y ↦
    if y ∈ G then y else if y ∈ domGradPhi G then DcPhi G y else f_multi y
  have hZ_m : Measurable Z := meas_pw A Zm Y hA_m hA_disj hZm_m hYm
  have hf_m : Measurable f := measurable_id.ite hG_m ((measurable_DcPhi G).ite
    (measurableSet_domGradPhi G) (meas_pw F fm id hF_m hF_disj hfm_m measurable_id))
  have hZ_on {m ω} (hm : ω ∈ A m) : Z ω = Zm m ω := pw_on hA_disj Zm Y hm
  have hf_on {m y} (hy : y ∈ F m) : f_multi y = fm m y := pw_on hF_disj fm id hy
  have hn_dom {y} (hy : y ∈ domGradPhi G \ G) : y ∉ DMulti G := fun hD ↦ by
    obtain ⟨a, ha, b, hb, hab⟩ := (mem_DMulti_iff.1 hD).2
    rw [lemma_24 hG hy, mem_singleton_iff] at ha hb; exact hab (ha.trans hb.symm)
  refine ⟨Z, hZ_m, Measure.ext fun s hs ↦ ?_, fun ω ↦ ?_, f, hf_m, ?_⟩
  · let U : Set Ω := ⋃ m, A m
    rw [Measure.map_apply hZ_m hs, Measure.map_apply hYm hs,
      ← measure_inter_add_sdiff (Z ⁻¹' s) (.iUnion hA_m),
      ← measure_inter_add_sdiff (Y ⁻¹' s) (.iUnion hA_m)]
    have hdiff : (Z ⁻¹' s) \ U = (Y ⁻¹' s) \ U := by
      ext ω; simp only [Set.mem_sdiff, mem_preimage, U, mem_iUnion, not_exists]
      exact and_congr_left fun hω ↦ by dsimp only [Z]; simp [not_exists.2 hω]
    have hZ_un : Z ⁻¹' s ∩ U = ⋃ m, Zm m ⁻¹' s ∩ A m := by
      ext ω; simp only [mem_inter_iff, mem_preimage, U, mem_iUnion]
      exact ⟨fun ⟨hz, m, hm⟩ ↦ ⟨m, hZ_on hm ▸ hz, hm⟩,
        fun ⟨m, hz, hm⟩ ↦ ⟨(hZ_on hm).symm ▸ hz, m, hm⟩⟩
    have hpiece : ∀ m, P (Zm m ⁻¹' s ∩ A m) = P (Y ⁻¹' s ∩ A m) := fun m ↦ by
      have hm := congrArg (fun m' : Measure R2 ↦ m' s) (hZm_map m)
      rwa [Measure.map_apply (hZm_m m) hs, Measure.map_apply hYm hs,
        Measure.restrict_apply' (hA_m m), Measure.restrict_apply' (hA_m m)] at hm
    rw [hdiff, hZ_un, Set.inter_iUnion,
      measure_iUnion (fun _ _ hij ↦ (hA_disj hij).mono inter_subset_right inter_subset_right)
        fun m ↦ (hs.preimage (hZm_m m)).inter (hA_m m),
      measure_iUnion (fun _ _ hij ↦ (hA_disj hij).mono inter_subset_right inter_subset_right)
        fun m ↦ (hs.preimage hYm).inter (hA_m m)]
    simp_rw [hpiece]; rfl
  · dsimp only [Z]; split_ifs with h
    · exact hD_diam h.choose _ (hZm_F h.choose ω h.choose_spec).1 _ h.choose_spec.1
    · simpa using hε.le
  · have h_all : ∀ᵐ ω ∂P, ∀ m, ω ∈ A m → X ω = fm m (Zm m ω) :=
      ae_all_iff.2 fun m ↦ (ae_restrict_iff' (hA_m m)).1 (hZm_X m)
    filter_upwards [harg_ae, hXY_on_G, hAE_exc, h_all] with ω harg hG_eq hex hall
    rcases hdom_cov (Y ω) (mem_domArg_iff.2 ⟨_, harg⟩) with h1 | h2 | h3 | h4
    · have hnA : ¬∃ m, ω ∈ A m := fun ⟨m, hm⟩ ↦ (mem_DMulti_iff.1 (hF_DMulti m hm)).1.2 h1
      simp only [Function.comp_apply, Z, hnA, ↓reduceDIte, f, h1, ↓reduceIte, hG_eq h1]
    · have hnA : ¬∃ m, ω ∈ A m := fun ⟨m, hm⟩ ↦ hn_dom h2 (hF_DMulti m hm)
      simp only [Function.comp_apply, Z, hnA, ↓reduceDIte, f, h2.2, ↓reduceIte, h2.1]
      have hsing := lemma_24 hG h2; rw [hsing, mem_singleton_iff] at harg; exact harg
    · obtain ⟨m, hm⟩ := mem_iUnion.1 (hF_union.symm ▸ h3)
      have hZ_eq : Z ω = Zm m ω := hZ_on hm
      have hZF : Z ω ∈ F m := hZ_eq ▸ hZm_F m ω hm
      have hZD : Z ω ∈ DMulti G := hF_DMulti m hZF
      have hZ_nG : Z ω ∉ G := (mem_DMulti_iff.1 hZD).1.2
      have hZ_nD : Z ω ∉ domGradPhi G := fun hgd ↦ hn_dom ⟨hgd, hZ_nG⟩ hZD
      simp only [Function.comp_apply, f, hZ_nG, ↓reduceIte, hZ_nD, hf_on hZF]
      exact (hall m hm).trans (congrArg (fm m) hZ_eq.symm)
    · exact absurd h4 hex

end Lemma11

/-! ### 4. Attainment Infimum Equality for Atomless Marginal (`th:3`) -/

section Theorem3

/-- The constant mean map `ω ↦ ∫ ω, Y ω ∂P` is always admissible in `Xcal P Y`. -/
theorem const_mem_Xcal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ × ℝ} (hY : MemLp Y 2 P) : (fun _ : Ω ↦ ∫ ω, Y ω ∂P) ∈ Xcal P Y := by
  let c : R2 := ∫ ω, Y ω ∂P
  refine (mem_Xcal_iff).2 ⟨measurable_const, memLp_const c,
    ⟨fun _ ↦ c, measurable_const, ae_of_all P fun _ ↦ rfl⟩,
    (ae_eq_condExp_of_forall_setIntegral_eq measurable_const.comap_le (hY.integrable one_le_two)
      (fun _ _ _ ↦ integrableOn_const) (fun s hs _ ↦ ?_)
      stronglyMeasurable_const.aestronglyMeasurable).symm⟩
  obtain ⟨t, _, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hs
  change ∫ _ in (fun _ : Ω ↦ c) ⁻¹' t, c ∂P = ∫ ω in (fun _ : Ω ↦ c) ⁻¹' t, Y ω ∂P
  by_cases hc : c ∈ t
  · simp [show (fun _ : Ω ↦ c) ⁻¹' t = univ from eq_univ_of_forall fun _ ↦ hc, c]
  · simp [show (fun _ : Ω ↦ c) ⁻¹' t = ∅ from eq_empty_iff_forall_notMem.2 fun _ ↦ hc]

private theorem condExp_opt_proj {ν : Measure R2} [IsProbabilityMeasure ν]
    (hν : TauCeti.HasFiniteMoment 2 ν) {γ : Measure R4} {G : Set R2} [DecidablePred (· ∈ G)]
    (hγ : IsOptimalPlan ν γ) (hG : IsDualMaximizer ν G) :
    let X' : R4 → R2 := fun z ↦ if z.2 ∈ G then z.2 else z.1
    Measurable X' ∧ (∀ᵐ z ∂γ, X' z ∈ G) ∧ (∀ z, z.2 ∈ G → X' z = z.2) ∧
      (∀ᵐ z ∂γ, (cost (X' z) z.2 : EReal) = phiG G z.2) ∧
      (∫ z, cost (X' z) z.2 ∂γ = ∫ z, cost z.1 z.2 ∂γ) ∧
      MemLp X' 2 γ ∧ γ[Prod.snd | comapM X'] =ᵐ[γ] X' := by
  dsimp only
  have hγ_mem : γ ∈ Gamma ν := ((isOptimalPlan_def ν γ).1 hγ).1
  have hγm := (mem_Gamma_iff.1 hγ_mem).1; have _ := hγm.isProbabilityMeasure
  have hGm : IsMaximalMonotoneSet G := ((isDualMaximizer_def ν G).1 hG).1
  have hG_m : MeasurableSet G := hGm.isClosed.measurableSet
  have hsupp := (theorem_2_char hν hγ_mem hGm).1 ⟨hγ, hG⟩
  have hmarg : ∀ᵐ z ∂γ, z.1 ∈ G := ae_of_ae_map measurable_fst.aemeasurable
    ((ae_iff.2 Measure.measure_compl_support).mono fun _ hz ↦ theorem_2_marginal_subset hγ hG hz)
  let X' : R4 → R2 := fun z ↦ if z.2 ∈ G then z.2 else z.1
  have hX'm : Measurable X' := measurable_snd.ite (hG_m.preimage measurable_snd) measurable_fst
  have hae_supp : ∀ᵐ z ∂γ, z ∈ γ.support := ae_iff.2 Measure.measure_compl_support
  have hX'_lp : MemLp X' 2 γ := (hγm.memLp_snd.norm.add hγm.memLp_fst.norm).mono'
    hX'm.aestronglyMeasurable (ae_of_all γ fun z ↦ by
      dsimp only [X', Pi.add_apply]; split_ifs <;> linarith [norm_nonneg z.1, norm_nonneg z.2])
  have hX'_sm : StronglyMeasurable[comapM X'] X' :=
    ((measurable_iff_comap_le (f := X')).2 le_rfl).stronglyMeasurable
  refine ⟨hX'm, hmarg.mono fun z hz ↦ by split_ifs with h <;> assumption,
    fun z hz ↦ by simp [hz], hae_supp.mono fun z hz ↦ ?_,
    integral_congr_ae (hae_supp.mono fun z hz ↦ ?_), hX'_lp, ?_⟩
  · split_ifs with h
    · rw [cost_self, (phiG_eq_zero_iff hGm).2 h, EReal.coe_zero]
    · exact hsupp z hz
  · dsimp only; split_ifs with h
    · have hc := hsupp z hz
      rw [(phiG_eq_zero_iff hGm).2 h, ← EReal.coe_zero, EReal.coe_eq_coe_iff] at hc
      rw [cost_self, hc]
    · rfl
  · refine (ae_eq_condExp_of_forall_setIntegral_eq hX'm.comap_le hγm.integrable_snd
      (fun _ _ _ ↦ (hX'_lp.integrable one_le_two).integrableOn) (fun s hs _ ↦ ?_)
      hX'_sm.aestronglyMeasurable).symm
    obtain ⟨t, ht, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hs
    rw [eq_comm, ← sub_eq_zero, ← integral_sub hγm.integrable_snd.integrableOn
      (hX'_lp.integrable one_le_two).integrableOn]
    let f : R2 → ℝ := t.indicator fun _ ↦ 1
    have hfm : Measurable f := measurable_const.indicator ht
    have hfb : ∀ x, |f x| ≤ 1 := fun x ↦ by by_cases hx : x ∈ t <;> simp [f, hx]
    have hind : (X' ⁻¹' t).indicator (fun z : R4 ↦ z.2 - X' z) =
        (fun z : R4 ↦ f z.1 • (z.2 - z.1)) -
          (Set.univ ×ˢ G).indicator (fun z : R4 ↦ f z.1 • (z.2 - z.1)) := funext fun z ↦ by
      dsimp only [Pi.sub_apply, X', f]; by_cases hzG : z.2 ∈ G
      · simp [hzG]
      · rw [Set.indicator_of_notMem (fun (h : z ∈ Set.univ ×ˢ G) ↦ hzG h.2), sub_zero]
        by_cases hzt : z.1 ∈ t <;> simp [hzG, hzt]
    have hint1 : Integrable (fun z : R4 ↦ f z.1 • (z.2 - z.1)) γ :=
      (hγm.integrable_snd.sub hγm.integrable_fst).norm.mono'
        ((hfm.comp measurable_fst).aestronglyMeasurable.smul
          (hγm.integrable_snd.sub hγm.integrable_fst).aestronglyMeasurable)
        (ae_of_all γ fun z ↦ by
          rw [norm_smul, Real.norm_eq_abs]; exact mul_le_of_le_one_left (norm_nonneg _) (hfb z.1))
    have hSG_m : MeasurableSet (Set.univ ×ˢ G : Set R4) := MeasurableSet.univ.prod hG_m
    have hintG : ∫ z in Set.univ ×ˢ G, f z.1 • (z.2 - z.1) ∂γ = 0 := by
      by_cases hpos : 0 < ν G
      · have h10 := (lemma_10 hν hγ hG hpos).2.2.2 f hfm ⟨1, hfb⟩
        rw [integral_smul_measure] at h10
        exact (smul_eq_zero.1 h10).resolve_left (ENNReal.toReal_pos
          (ENNReal.inv_ne_zero.2 (measure_ne_top ν G)) (ENNReal.inv_ne_top.2 hpos.ne')).ne'
      · have h0 : γ (Set.univ ×ˢ G) = 0 := by
          rw [show (Set.univ ×ˢ G : Set R4) = Prod.snd ⁻¹' G from by ext; simp,
            ← Measure.map_apply measurable_snd hG_m, ← Measure.snd, (mem_Gamma_iff.1 hγ_mem).2]
          exact le_antisymm (not_lt.1 hpos) bot_le
        rw [Measure.restrict_eq_zero.2 h0, integral_zero_measure]
    rw [← integral_indicator (ht.preimage hX'm), hind, Pi.sub_def,
      integral_sub hint1 (hint1.indicator hSG_m),
      hγm.integral_comp_fst_smul_sub_eq_zero hfm ⟨1, hfb⟩,
      integral_indicator hSG_m, hintG, sub_zero]

private theorem condExp_norm_le {γ : Measure R4} (hγm : IsMartingaleMeasure γ)
    {X' Z' : R4 → R2} (hX'm : Measurable X') (hce : γ[Prod.snd | comapM X'] =ᵐ[γ] X')
    (hZ'_lp : MemLp Z' 2 γ) {δ : ℝ} (hδ : ∀ z, ‖Z' z - z.2‖ ≤ δ) :
    ∀ᵐ z ∂γ, ‖γ[Z' | comapM X'] z - X' z‖ ≤ δ := by
  have _ := hγm.isProbabilityMeasure
  have hZ'int : Integrable Z' γ := hZ'_lp.integrable one_le_two
  have hcomp (T : R2 →L[ℝ] ℝ) (hT : ∀ v : R2, |T v| ≤ ‖v‖) :
      ∀ᵐ z ∂γ, |T (γ[Z' | comapM X'] z) - T (X' z)| ≤ δ := by
    have hZi : Integrable (T ∘ Z') γ := T.integrable_comp hZ'int
    have hSi : Integrable (T ∘ Prod.snd) γ := T.integrable_comp hγm.integrable_snd
    have hbd := ae_of_all γ fun z ↦ abs_le.1 (by
      simpa only [T.map_sub] using (hT (Z' z - z.2)).trans (hδ z))
    filter_upwards [T.comp_condExp_comm hZ'int (m := comapM X'),
        T.comp_condExp_comm hγm.integrable_snd (m := comapM X'), hce,
        condExp_mono hZi (hSi.add (integrable_const δ)) (hbd.mono fun z h ↦ by
          dsimp only [Function.comp_apply, Pi.add_apply]; linarith [h.2]) (m := comapM X'),
        condExp_mono (hSi.sub (integrable_const δ)) hZi (hbd.mono fun z h ↦ by
          dsimp only [Function.comp_apply, Pi.sub_apply]; linarith [h.1]) (m := comapM X'),
        condExp_add hSi (integrable_const δ) (comapM X'),
        condExp_sub hSi (integrable_const δ) (comapM X')] with
      z hz1 hz2 hcez hu hl ha hs
    have hc : γ[fun _ : R4 ↦ δ | comapM X'] z = δ :=
      congrArg (fun φ : R4 → ℝ ↦ φ z) (condExp_const hX'm.comap_le δ)
    simp only [Function.comp_apply, Pi.add_apply, Pi.sub_apply] at hz1 hz2 hu hl ha hs
    rw [hcez] at hz2; rw [hs, ← hz2, hc] at hl; rw [ha, ← hz2, hc] at hu; rw [← hz1] at hl hu
    exact abs_le.2 ⟨by linarith, by linarith⟩
  filter_upwards [hcomp (ContinuousLinearMap.fst ℝ ℝ ℝ)
      (fun _ ↦ by rw [Prod.norm_def]; exact le_max_left _ _),
      hcomp (ContinuousLinearMap.snd ℝ ℝ ℝ)
      (fun _ ↦ by rw [Prod.norm_def]; exact le_max_right _ _)] with z h1 h2
  rw [Prod.norm_def]; exact max_le h1 h2

private theorem integrable_cost_of_memLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {A B : α → R2} (hA : MemLp A 2 μ) (hB : MemLp B 2 μ) :
    Integrable (fun ω ↦ cost (A ω) (B ω)) μ := by
  refine ((hA.norm.integrable_sq.add hB.norm.integrable_sq).const_mul 2).mono'
    (measurable_cost.comp_aemeasurable
      (hA.aestronglyMeasurable.aemeasurable.prodMk
        hB.aestronglyMeasurable.aemeasurable)).aestronglyMeasurable
    (ae_of_all μ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, Pi.add_apply]
  exact (abs_cost_le_euclidNormSq (A ω) (B ω)).trans
    (by linarith [euclidNormSq_le_two_mul_norm_sq (A ω), euclidNormSq_le_two_mul_norm_sq (B ω)])

/-- **Theorem 3 (`\label{th:3}`)**: if `Y` is square-integrable with atomless law `P.map Y`
and `γ` is an optimal martingale plan for `P.map Y`, then for every `ε > 0` there is an
admissible map `X ∈ Xcal P Y` whose transport cost is within `ε` of `γ`. -/
theorem theorem_3 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ × ℝ} (hYm : Measurable Y) (hY : MemLp Y 2 P)
    [NullSingletonClass (P.map Y)] {γ : Measure ((ℝ × ℝ) × (ℝ × ℝ))}
    (hγ : IsOptimalPlan (P.map Y) γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ X ∈ Xcal P Y, ∫ ω, cost (X ω) (Y ω) ∂P ≤ ∫ z, cost z.1 z.2 ∂γ + ε := by
  classical
  let ν : Measure R2 := P.map Y
  have _ : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hYm.aemeasurable).2 inferInstance
  have hν : TauCeti.HasFiniteMoment 2 ν := hasFiniteMoment_of_memLp_id
    ((memLp_map_measure_iff measurable_id.aestronglyMeasurable hYm.aemeasurable).2 hY)
  have hγ_mem : γ ∈ Gamma ν := ((isOptimalPlan_def ν γ).1 hγ).1
  have hγm := (mem_Gamma_iff.1 hγ_mem).1
  have _ := hγm.isProbabilityMeasure
  have hγ_snd : γ.snd = ν := (mem_Gamma_iff.1 hγ_mem).2
  obtain ⟨_, _, G, hG_dual, _, _⟩ := (theorem_2_duality ν hν).1
  have hGm : IsMaximalMonotoneSet G := ((isDualMaximizer_def ν G).1 hG_dual).1
  obtain ⟨hX'm, hX'_G, hX'_onG, hX'_cost, hX'_int_eq, hX'_lp, hce_X'⟩ :=
    condExp_opt_proj hν hγ hG_dual
  let X' : R4 → R2 := fun z ↦ if z.2 ∈ G then z.2 else z.1
  let w : R4 → ℝ := fun z ↦ 2 + |(X' z).1 - z.2.1| + |(X' z).2 - z.2.2|
  have hsub_lp : MemLp (fun z : R4 ↦ X' z - z.2) 2 γ := hX'_lp.sub hγm.memLp_snd
  have hw_int : Integrable w γ :=
    ((integrable_const 2).add ((ContinuousLinearMap.fst ℝ ℝ ℝ).integrable_comp
      (hsub_lp.integrable one_le_two)).abs).add
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).integrable_comp (hsub_lp.integrable one_le_two)).abs
  have hw_nn : 0 ≤ ∫ z, w z ∂γ := integral_nonneg fun z ↦ by
    change 0 ≤ 2 + |(X' z).1 - z.2.1| + |(X' z).2 - z.2.2|
    linarith [abs_nonneg ((X' z).1 - z.2.1), abs_nonneg ((X' z).2 - z.2.2)]
  let M : ℝ := ∫ z, w z ∂γ + 1
  let δ : ℝ := min 1 (ε / (2 * M))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε (by linarith))
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have _ : NullSingletonClass (γ.map (Prod.snd : R4 → R2)) := by
    rw [show γ.map (Prod.snd : R4 → R2) = γ.snd from rfl, hγ_snd]; infer_instance
  obtain ⟨Z', hZ'm, hZ'map, hZ'bd, g, hgm, hX'_eq⟩ :=
    lemma_11 hGm hX'm measurable_snd hX'_G (ae_of_all γ hX'_onG) hX'_cost hδ_pos
  have hZ'_lp : MemLp Z' 2 γ := (memLp_map_measure_iff measurable_id.aestronglyMeasurable
    hZ'm.aemeasurable).1 (hZ'map.symm ▸ (memLp_map_measure_iff measurable_id.aestronglyMeasurable
      measurable_snd.aemeasurable).2 hγm.memLp_snd)
  let V' : R4 → R2 := γ[Z' | comapM X']
  have hV'_lp : MemLp V' 2 γ := hZ'_lp.condExp one_le_two
  obtain ⟨φ, hφ_sm, hV'_eq⟩ :=
    (stronglyMeasurable_condExp : StronglyMeasurable[comapM X'] V').exists_eq_measurable_comp
  have hφm : Measurable φ := hφ_sm.measurable
  let f : R2 → R2 := φ ∘ g
  have hfm : Measurable f := hφm.comp hgm
  have hV'_fZ' : V' =ᵐ[γ] f ∘ Z' := hX'_eq.mono fun z hz ↦ by
    dsimp only [V', f, Function.comp_apply]; rw [hV'_eq]; exact congrArg φ hz
  have hint_V'Z' : ∫ z, cost (V' z) (Z' z) ∂γ ≤ ∫ z, cost z.1 z.2 ∂γ + ε := by
    have hcost_diff : ∀ᵐ z ∂γ, cost (V' z) (Z' z) - cost (X' z) z.2 ≤ 2 * δ * w z := by
      filter_upwards [condExp_norm_le hγm hX'm hce_X' hZ'_lp hZ'bd] with z hz
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hz
      have hz2 := hZ'bd z; rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hz2
      set p₁ := (V' z).1 - (Z' z).1; set p₂ := (V' z).2 - (Z' z).2
      set q₁ := (X' z).1 - z.2.1; set q₂ := (X' z).2 - z.2.2
      have h1' : |p₁ - q₁| ≤ 2 * δ := by
        rw [show p₁ - q₁ = (V' z - X' z).1 - (Z' z - z.2).1 from by simp [p₁, q₁]; ring]
        exact (abs_sub _ _).trans (add_le_add ((le_max_left _ _).trans hz)
          ((le_max_left _ _).trans hz2) |>.trans_eq (by ring))
      have h2' : |p₂ - q₂| ≤ 2 * δ := by
        rw [show p₂ - q₂ = (V' z - X' z).2 - (Z' z - z.2).2 from by simp [p₂, q₂]; ring]
        exact (abs_sub _ _).trans (add_le_add ((le_max_right _ _).trans hz)
          ((le_max_right _ _).trans hz2) |>.trans_eq (by ring))
      have htri := (abs_add_le ((p₁ - q₁) * (p₂ - q₂) + (p₁ - q₁) * q₂) (q₁ * (p₂ - q₂))).trans
        (add_le_add (abs_add_le ((p₁ - q₁) * (p₂ - q₂)) ((p₁ - q₁) * q₂)) le_rfl)
      simp only [abs_mul] at htri
      have hw_eq : 2 * δ * w z = 2 * δ * 2 + 2 * δ * |q₂| + |q₁| * (2 * δ) := by
        simp only [w, q₁, q₂]; ring
      rw [cost_apply, cost_apply]
      calc p₁ * p₂ - q₁ * q₂
          = (p₁ - q₁) * (p₂ - q₂) + (p₁ - q₁) * q₂ + q₁ * (p₂ - q₂) := by ring
        _ ≤ |(p₁ - q₁) * (p₂ - q₂) + (p₁ - q₁) * q₂ + q₁ * (p₂ - q₂)| := le_abs_self _
        _ ≤ 2 * δ * w z := by
            nlinarith [htri, hw_eq, h1', h2', hδ_pos, hδ_le1, abs_nonneg (p₁ - q₁),
              abs_nonneg (p₂ - q₂), abs_nonneg q₁, abs_nonneg q₂]
    have hV'Z' := integrable_cost_of_memLp hV'_lp hZ'_lp
    have hX'Z := integrable_cost_of_memLp hX'_lp hγm.memLp_snd
    have h1 := integral_mono_ae (hV'Z'.sub hX'Z) (hw_int.const_mul (2 * δ)) hcost_diff
    rw [Pi.sub_def, integral_sub hV'Z' hX'Z, hX'_int_eq, integral_const_mul] at h1
    have h2 : 2 * δ * ∫ z, w z ∂γ ≤ ε := calc
      2 * δ * ∫ z, w z ∂γ ≤ 2 * (ε / (2 * M)) * M := by
        gcongr
        · exact min_le_right _ _
        · linarith
      _ = ε := by field_simp [show M ≠ 0 by linarith]
    linarith
  let X : Ω → R2 := f ∘ Y
  have hXm : Measurable X := hfm.comp hYm
  have hmap_eq : P.map Y = γ.map Z' := (hZ'map.trans hγ_snd).symm
  have hf_lp : MemLp f 2 ν := (hZ'map.trans hγ_snd) ▸
    (memLp_map_measure_iff hfm.aestronglyMeasurable hZ'm.aemeasurable).2 (hV'_lp.ae_eq hV'_fZ')
  have hX_lp : MemLp X 2 P :=
    (memLp_map_measure_iff hfm.aestronglyMeasurable hYm.aemeasurable).1 hf_lp
  have hce_X : P[Y | comapM X] =ᵐ[P] X := by
    have hX_sm : StronglyMeasurable[comapM X] X :=
      ((measurable_iff_comap_le (f := X)).2 le_rfl).stronglyMeasurable
    refine (ae_eq_condExp_of_forall_setIntegral_eq hXm.comap_le (hY.integrable one_le_two)
      (fun _ _ _ ↦ (hX_lp.integrable one_le_two).integrableOn) (fun s hs _ ↦ ?_)
      hX_sm.aestronglyMeasurable).symm
    obtain ⟨t, ht, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hs
    let B : Set R2 := f ⁻¹' t
    have hBm : MeasurableSet B := ht.preimage hfm
    have htV' : MeasurableSet[comapM X'] (V' ⁻¹' t) :=
      ⟨φ ⁻¹' t, ht.preimage hφm, by ext z; dsimp only [V']; rw [hV'_eq]; rfl⟩
    have htrans {φ' : R2 → R2} (hφ'm : Measurable φ') {ψ' : R4 → R2} (hae : ψ' =ᵐ[γ] φ' ∘ Z') :
        ∫ ω in X ⁻¹' t, φ' (Y ω) ∂P = ∫ z in V' ⁻¹' t, ψ' z ∂γ := by
      rw [show X ⁻¹' t = Y ⁻¹' B from rfl, ← integral_indicator (hBm.preimage hYm),
        show (Y ⁻¹' B).indicator (fun ω ↦ φ' (Y ω)) = fun ω ↦ B.indicator φ' (Y ω) from rfl,
        ← integral_map hYm.aemeasurable (hφ'm.indicator hBm).aestronglyMeasurable,
        hmap_eq, integral_map hZ'm.aemeasurable (hφ'm.indicator hBm).aestronglyMeasurable,
        ← integral_indicator (hX'm.comap_le _ htV')]
      refine integral_congr_ae ((hV'_fZ'.and hae).mono fun z ⟨hfv, hψ⟩ ↦ ?_)
      dsimp only [Function.comp_apply, B]
      by_cases hzt : f (Z' z) ∈ t <;> simp [hfv, hψ, hzt]
    exact (htrans hfm hV'_fZ').trans ((setIntegral_condExp hX'm.comap_le
      (hZ'_lp.integrable one_le_two) htV').trans
      (htrans measurable_id (.of_forall fun _ ↦ rfl)).symm)
  refine ⟨X, (mem_Xcal_iff).2 ⟨hXm, hX_lp, ⟨f, hfm, ae_of_all P fun _ ↦ rfl⟩, hce_X⟩, ?_⟩
  have hcf : Measurable (fun y : R2 ↦ cost (f y) y) :=
    measurable_cost.comp (hfm.prodMk measurable_id)
  change ∫ ω, (fun y ↦ cost (f y) y) (Y ω) ∂P ≤ ∫ z, cost z.1 z.2 ∂γ + ε
  rw [← integral_map hYm.aemeasurable hcf.aestronglyMeasurable, hmap_eq,
    integral_map hZ'm.aemeasurable hcf.aestronglyMeasurable]
  exact (integral_congr_ae (hV'_fZ'.mono fun z hz ↦ by simp [hz])).trans_le hint_V'Z'

/-- **Theorem 3 (infimum identity, `\label{th:3}`)**: the infimum transport cost over
admissible maps `X ∈ Xcal P Y` equals the minimum martingale plan cost for `γ`. -/
theorem theorem_3_sInf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ × ℝ} (hYm : Measurable Y) (hY : MemLp Y 2 P)
    [NullSingletonClass (P.map Y)] {γ : Measure ((ℝ × ℝ) × (ℝ × ℝ))}
    (hγ : IsOptimalPlan (P.map Y) γ) :
    sInf ((fun X ↦ ∫ ω, cost (X ω) (Y ω) ∂P) '' Xcal P Y) = ∫ z, cost z.1 z.2 ∂γ := by
  let S : Set ℝ := (fun X ↦ ∫ ω, cost (X ω) (Y ω) ∂P) '' Xcal P Y
  have hne : S.Nonempty := ⟨_, _, const_mem_Xcal hY, rfl⟩
  have hlb : ∀ r ∈ S, ∫ z, cost z.1 z.2 ∂γ ≤ r := by
    rintro _ ⟨X, hX, rfl⟩; exact plan_le_map hY hγ hX
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (le_csInf hne hlb)
  obtain ⟨X, hX, hle⟩ := theorem_3 hYm hY hγ hε
  exact (csInf_le ⟨∫ z, cost z.1 z.2 ∂γ, hlb⟩ ⟨X, hX, rfl⟩).trans hle

end Theorem3

end Papers.arxiv_1906_03309

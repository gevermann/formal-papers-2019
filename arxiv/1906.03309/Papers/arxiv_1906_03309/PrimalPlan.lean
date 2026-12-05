module

public import Papers.arxiv_1906_03309.PrimalPlanCore
public import Papers.arxiv_1906_03309.DualSpace
public import PaperLib.MeasureTheory.OptimalTransport.ConvexMonotonePlan
public import PaperLib.MeasureTheory.OptimalTransport.OneDimUniqueness

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Instances.EReal.Lemmas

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
# Primal Optimal Plans, Dual Characterization, and Corollaries (`arXiv:1906.03309`, §2)

Formalizes the second half of §2 (`Kyle-one-period.tex` lines 272–454, 747–824):
- `lemma_7_integral`, `lemma_7_ae`, `lemma_7` (`\label{lem:7}`): conditional expectation and
  integral duality bounds `∫ φ_G dν - ∫ c(x,y) dγ ≤ ∫ φ_G dμ ≤ 0`.
- `lemma_8` (`\label{lem:8}`): duality attainment implies optimality, `supp μ ⊆ G`, and
  `c(x,y) = φ_G(y)` on `supp γ`.
- `theorem_1_exists`, `theorem_1_equiv`, `theorem_1_moreover` (`\label{th:1}`): existence,
  three-way `List.TFAE` optimality equivalence, and maximal monotone support structure.
- `corollary_1` (`\label{cor:1}`): quantile coupling / `W_2` optimality of the `x`-marginal `μ`.
- `remark_2` (`\label{rem:2}`): optimal pricing map `f(x₁) = inf {x₂ | (x₁, x₂) ∈ G}` when
  `μ₁` is atomless (`NullSingletonClass`).
- `corollary_2` (`\label{cor:2}`): unconstrained `c`-optimality of `γ` in `Π(μ, ν)`.
- `remark_3_triv_solutions`, `remark_3_literal_false`, `remark_3_iff` (`\label{rem:3}`):
  Dirac-mean trivial solutions, horizontal-line counterexample to omitting slope `0`, and
  sharp `iff` characterization (non-positive or infinite slope).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_1906_03309

/-! ### Shared Private Helpers -/

private abbrev R2 := ℝ × ℝ

private abbrev R4 := R2 × R2

private abbrev fstComap : MeasurableSpace R4 :=
  MeasurableSpace.comap Prod.fst inferInstance

private theorem fstComap_le : fstComap ≤ Prod.instMeasurableSpace :=
  measurable_fst.comap_le

private theorem fstComap_measurable_fst : Measurable[fstComap] (Prod.fst : R4 → R2) :=
  (@measurable_iff_comap_le _ _ fstComap Prod.instMeasurableSpace Prod.fst).2 le_rfl

private theorem hasFiniteMoment_of_memLp_id {Z : Type*} [NormedAddCommGroup Z]
    [MeasurableSpace Z] [BorelSpace Z] {μ : Measure Z} (h : MemLp (id : Z → Z) 2 μ) :
    TauCeti.HasFiniteMoment 2 μ :=
  TauCeti.hasFiniteMoment_def.2 ⟨0, h.congr_eNorm measurable_edist_right.aestronglyMeasurable
    (.of_forall fun _ ↦ by simp [eDist_eq_eNorm_sub])⟩

private theorem hasFiniteMoment_fst_of_gamma {ν : Measure R2} {γ : Measure R4}
    (hγ : γ ∈ Gamma ν) : TauCeti.HasFiniteMoment 2 γ.fst :=
  hasFiniteMoment_of_memLp_id ((memLp_map_measure_iff measurable_id.aestronglyMeasurable
    measurable_fst.aemeasurable).2 (mem_Gamma_iff.1 hγ).1.memLp_fst)

private theorem hasFiniteMoment_snd_of_gamma {ν : Measure R2} {γ : Measure R4}
    (hγ : γ ∈ Gamma ν) : TauCeti.HasFiniteMoment 2 ν :=
  hasFiniteMoment_of_memLp_id <| by
    rw [← (mem_Gamma_iff.1 hγ).2]
    exact (memLp_map_measure_iff measurable_id.aestronglyMeasurable
      measurable_snd.aemeasurable).2 (mem_Gamma_iff.1 hγ).1.memLp_snd

private theorem isProb_fst_of_gamma {ν : Measure R2} {γ : Measure R4} (hγ : γ ∈ Gamma ν) :
    IsProbabilityMeasure γ.fst :=
  have _ := (mem_Gamma_iff.1 hγ).1.isProbabilityMeasure
  (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance

private theorem isProb_snd_of_gamma {ν : Measure R2} {γ : Measure R4} (hγ : γ ∈ Gamma ν) :
    IsProbabilityMeasure ν :=
  have _ := (mem_Gamma_iff.1 hγ).1.isProbabilityMeasure
  (mem_Gamma_iff.1 hγ).2 ▸
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance

private theorem ae_mem_support {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [HereditarilyLindelofSpace α] (μ : Measure α) : ∀ᵐ x ∂μ, x ∈ μ.support :=
  ae_iff.2 Measure.measure_compl_support

private theorem fst_mem_support_of_mem_support {γ : Measure R4} {z : R4}
    (hz : z ∈ γ.support) : z.1 ∈ γ.fst.support := by
  rw [Measure.mem_support_iff_forall] at hz ⊢
  intro U hU
  obtain ⟨V, hVU, hVo, hzV⟩ := mem_nhds_iff.1 hU
  have hpos := hz (Prod.fst ⁻¹' V) ((hVo.preimage continuous_fst).mem_nhds hzV)
  rw [← Measure.map_apply measurable_fst hVo.measurableSet] at hpos
  exact hpos.trans_le (measure_mono hVU)

private theorem support_subset_of_ae {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    {μ : Measure α} {F : Set α} (hF : IsClosed F) (hae : ∀ᵐ x ∂μ, x ∈ F) :
    μ.support ⊆ F :=
  Measure.support_subset_of_isClosed hF (ae_iff.1 hae)

private theorem mem_support_dirac (x : R2) : x ∈ (Measure.dirac x).support := by
  rw [Measure.mem_support_iff_forall]; intro U hU
  obtain ⟨V, hVU, hVo, hxV⟩ := mem_nhds_iff.1 hU
  have hpos : (0 : ℝ≥0∞) < Measure.dirac x V := by
    simp [Measure.dirac_apply' x hVo.measurableSet, hxV]
  exact hpos.trans_le (measure_mono hVU)

private theorem support_dirac_subset (x : R2) : (Measure.dirac x).support ⊆ {x} := by
  refine support_subset_of_ae isClosed_singleton ?_
  rw [ae_iff]; change (Measure.dirac x) {x}ᶜ = 0
  rw [Measure.dirac_apply' x isClosed_singleton.measurableSet.compl]; simp

private theorem mem_prod_support_of_mem {μ ν : Measure R2} {x y : R2}
    (hx : x ∈ μ.support) (hy : y ∈ ν.support) [SFinite ν] :
    (x, y) ∈ (μ.prod ν).support := by
  rw [Measure.mem_support_iff_forall] at hx hy ⊢; intro W hW
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 hW
  obtain ⟨U', hU'U, hU'o, hxU'⟩ := mem_nhds_iff.1 hU
  obtain ⟨V', hV'V, hV'o, hyV'⟩ := mem_nhds_iff.1 hV
  have hpos := ENNReal.mul_pos (hx U' (hU'o.mem_nhds hxU')).ne' (hy V' (hV'o.mem_nhds hyV')).ne'
  rw [← Measure.prod_prod] at hpos
  exact hpos.trans_le (measure_mono ((Set.prod_mono hU'U hV'V).trans hUV))

private theorem coe_neg_toReal_ereal_toENNReal {a : EReal} (hanb : a ≠ ⊥) (hant : a ≠ ⊤) :
    ENNReal.ofReal (-a.toReal) = (-a).toENNReal := by
  rw [← EReal.coe_toReal hant hanb, EReal.toReal_coe, ← EReal.coe_neg,
    EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]

private theorem negERealIntegral_ne_bot_props {μ : Measure R2}
    {G : Set R2} (hG : IsMaximalMonotoneSet G) (hphi : negERealIntegral μ (phiG G) ≠ ⊥) :
    (∀ᵐ y ∂μ, phiG G y ≠ ⊥) ∧ Integrable (fun y ↦ (phiG G y).toReal) μ ∧
      ((∫ y, (phiG G y).toReal ∂μ : ℝ) : EReal) = negERealIntegral μ (phiG G) := by
  rw [negERealIntegral_def, ne_eq, EReal.neg_eq_bot_iff, EReal.coe_ennreal_eq_top_iff] at hphi
  have hae_nbot : ∀ᵐ y ∂μ, phiG G y ≠ ⊥ :=
    (ae_lt_top (measurable_phiG G).neg.ereal_toENNReal hphi).mono fun y hy hbot ↦ by
      simp [hbot] at hy
  have hnorm_le : ∀ y, ‖(phiG G y).toReal‖ₑ ≤ (-phiG G y).toENNReal := fun y ↦ by
    rcases eq_or_ne (phiG G y) ⊥ with hbot | hnbot
    · simp [hbot]
    · rw [Real.eNorm_eq_ofReal_abs, abs_of_nonpos (EReal.toReal_nonpos (phiG_nonpos hG y)),
        coe_neg_toReal_ereal_toENNReal hnbot (phiG_ne_top hG.nonempty y)]
  have hint : Integrable (fun y ↦ (phiG G y).toReal) μ :=
    ⟨(measurable_phiG G).ereal_toReal.aestronglyMeasurable,
      (lintegral_mono hnorm_le).trans_lt (lt_top_iff_ne_top.2 hphi)⟩
  have hlin_eq : ∫⁻ y, ENNReal.ofReal (-(phiG G y).toReal) ∂μ =
      ∫⁻ y, (-phiG G y).toENNReal ∂μ :=
    lintegral_congr_ae (hae_nbot.mono fun y hnbot ↦
      coe_neg_toReal_ereal_toENNReal hnbot (phiG_ne_top hG.nonempty y))
  have hint_eq : ∫ y, (phiG G y).toReal ∂μ = -(∫⁻ y, (-phiG G y).toENNReal ∂μ).toReal := by
    rw [← neg_eq_iff_eq_neg, ← integral_neg, integral_eq_lintegral_of_nonneg_ae
      (ae_of_all μ fun y ↦ neg_nonneg.2 (EReal.toReal_nonpos (phiG_nonpos hG y)))
      hint.neg.aestronglyMeasurable, hlin_eq]
  refine ⟨hae_nbot, hint, ?_⟩
  rw [hint_eq, EReal.coe_neg, EReal.coe_ennreal_toReal hphi, negERealIntegral_def]

private theorem integral_nonneg_eq_toReal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : Integrable f μ) (hnn : ∀ x, 0 ≤ f x) :
    ∫ x, f x ∂μ = (∫⁻ x, ENNReal.ofReal (f x) ∂μ).toReal := by
  rw [← ofReal_integral_eq_lintegral_ofReal hf (ae_of_all μ hnn),
    ENNReal.toReal_ofReal (integral_nonneg hnn)]

private theorem measurePreserving_integral_comp {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {f : α → β}
    (hmp : MeasurePreserving f μ ν) {g : β → ℝ} (hg : AEStronglyMeasurable g ν) :
    ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  have h := (integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hg)).symm
  rwa [hmp.map_eq] at h

/-! ### 1. Lemma 7: Conditional Expectation and Integral Duality Bounds (`lem:7`) -/

section Lemma7

private def ratPt (G : Set R2) (q : ℕ → ℚ) (k : ℕ) : R2 :=
  (mintyLeft G (q k : ℝ), mintyRight G (q k : ℝ))

private def phiApprox (G : Set R2) (q : ℕ → ℚ) : ℕ → R2 → ℝ
  | 0, y => cost (ratPt G q 0) y
  | N + 1, y => min (phiApprox G q N y) (cost (ratPt G q (N + 1)) y)

private theorem phiApprox_antitone (G : Set R2) (q : ℕ → ℚ) {M N : ℕ} (hMN : M ≤ N) (y : R2) :
    phiApprox G q N y ≤ phiApprox G q M y := by
  induction N with
  | zero => rw [Nat.le_zero.1 hMN]
  | succ n ih =>
    rcases Nat.le_succ_iff.1 hMN with h | rfl
    · exact (min_le_left _ _).trans (ih h)
    · exact le_rfl

private theorem phiApprox_le_cost (G : Set R2) (q : ℕ → ℚ) {k N : ℕ} (hk : k ≤ N) (y : R2) :
    phiApprox G q N y ≤ cost (ratPt G q k) y := by
  induction N with
  | zero => rw [Nat.le_zero.1 hk]; exact le_rfl
  | succ n ih =>
    rcases Nat.le_succ_iff.1 hk with h | rfl
    · exact (min_le_left _ _).trans (ih h)
    · exact min_le_right _ _

private theorem phiApprox_eq_cost_mem (G : Set R2) (q : ℕ → ℚ) (N : ℕ) (y : R2) :
    ∃ k ≤ N, phiApprox G q N y = cost (ratPt G q k) y := by
  induction N with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ n ih =>
    rcases min_choice (phiApprox G q n y) (cost (ratPt G q (n + 1)) y) with h | h
    · obtain ⟨k, hk, heq⟩ := ih; exact ⟨k, Nat.le_succ_of_le hk, h.trans heq⟩
    · exact ⟨n + 1, le_rfl, h⟩

private theorem continuous_phiApprox (G : Set R2) (q : ℕ → ℚ) (N : ℕ) :
    Continuous (phiApprox G q N) := by
  induction N with
  | zero => exact continuous_cost.comp (Continuous.prodMk_right _)
  | succ n ih => exact ih.min (continuous_cost.comp (Continuous.prodMk_right _))

private theorem integrable_phiApprox {μ : Measure R2} [IsFiniteMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (G : Set R2) (q : ℕ → ℚ) (N : ℕ) :
    Integrable (phiApprox G q N) μ := by
  let C : ℝ := ∑ k ∈ Finset.range (N + 1), euclidNormSq (ratPt G q k)
  refine ((integrable_const C).add ((hasFiniteMoment_two_iff_integrable_euclidNormSq μ).1
    hμ)).mono' (continuous_phiApprox G q N).aestronglyMeasurable (ae_of_all μ fun y ↦ ?_)
  obtain ⟨k, hk, heq⟩ := phiApprox_eq_cost_mem G q N y
  have hk_le : euclidNormSq (ratPt G q k) ≤ C := Finset.single_le_sum
    (fun j _ ↦ euclidNormSq_nonneg (ratPt G q j)) (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
  rw [Real.norm_eq_abs, heq, Pi.add_apply]
  exact (abs_cost_le_euclidNormSq _ y).trans (add_le_add hk_le le_rfl)

private theorem integrable_phiApprox_pos_neg {μ : Measure R2} [IsFiniteMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (G : Set R2) (q : ℕ → ℚ) (N : ℕ) :
    Integrable (fun y ↦ max (phiApprox G q N y) 0) μ ∧
      Integrable (fun y ↦ max (-phiApprox G q N y) 0) μ := by
  have hi := integrable_phiApprox hμ G q N
  exact ⟨hi.norm.mono' ((continuous_phiApprox G q N).max continuous_const).aestronglyMeasurable
      (ae_of_all μ fun y ↦ by
        rw [Real.norm_of_nonneg (le_max_right _ _)]; exact max_le (le_abs_self _) (abs_nonneg _)),
    hi.norm.mono' ((continuous_phiApprox G q N).neg.max continuous_const).aestronglyMeasurable
      (ae_of_all μ fun y ↦ by
        rw [Real.norm_of_nonneg (le_max_right _ _)]
        exact max_le (neg_le_abs _) (abs_nonneg _))⟩

private theorem phiG_le_phiApprox {G : Set R2} (hG : IsMaximalMonotoneSet G)
    (q : ℕ → ℚ) (N : ℕ) (y : R2) : phiG G y ≤ (phiApprox G q N y : EReal) := by
  obtain ⟨k, _, heq⟩ := phiApprox_eq_cost_mem G q N y
  rw [heq]; exact phiG_le_cost (hG.minty_mem _)

private theorem iInf_phiApprox_eq_phiG {G : Set R2} (hG : IsMaximalMonotoneSet G)
    {q : ℕ → ℚ} (hq : Function.Surjective q) (y : R2) :
    (⨅ N : ℕ, (phiApprox G q N y : EReal)) = phiG G y := by
  refine le_antisymm ?_ (le_iInf fun N ↦ phiG_le_phiApprox hG q N y)
  rw [phiG_eq_iInf_rat hG y]; refine le_iInf fun r ↦ ?_
  obtain ⟨k, rfl⟩ := hq r
  exact (iInf_le (fun N : ℕ ↦ (phiApprox G q N y : EReal)) k).trans
    (EReal.coe_le_coe_iff.2 (phiApprox_le_cost G q le_rfl y))

private theorem condExp_mul_proj_sub_eq_zero {ν : Measure R2} {γ : Measure R4}
    (hγ : γ ∈ Gamma ν) (p : R2 →L[ℝ] ℝ) {g : R4 → ℝ}
    (hg_m : StronglyMeasurable[fstComap] g) (hg_lp : MemLp g 2 γ) :
    γ[fun z : R4 ↦ g z * (p z.2 - p z.1) | fstComap] =ᵐ[γ] 0 := by
  have hγm := (mem_Gamma_iff.1 hγ).1
  have _ := hγm.isProbabilityMeasure
  have hp1 : MemLp (fun z : R4 ↦ p z.1) 2 γ := p.comp_memLp' hγm.memLp_fst
  have hp2 : MemLp (fun z : R4 ↦ p z.2) 2 γ := p.comp_memLp' hγm.memLp_snd
  have hp_sub : MemLp (fun z : R4 ↦ p z.2 - p z.1) 2 γ := hp2.sub hp1
  have hce_diff : γ[fun z : R4 ↦ p z.2 - p z.1 | fstComap] =ᵐ[γ] 0 := by
    have h1 := condExp_sub (hp2.integrable one_le_two) (hp1.integrable one_le_two) fstComap
    have h2 : (fun z ↦ p (γ[Prod.snd | fstComap] z)) =ᵐ[γ]
        fun z ↦ γ[fun w ↦ p w.2 | fstComap] z :=
      p.comp_condExp_comm hγm.integrable_snd (m := fstComap)
    have h3 : γ[fun z : R4 ↦ p z.1 | fstComap] = fun z ↦ p z.1 :=
      condExp_of_stronglyMeasurable fstComap_le
        ((p.continuous.measurable.comp fstComap_measurable_fst).stronglyMeasurable)
        (hp1.integrable one_le_two)
    filter_upwards [h1, h2, hγm.condExp_snd_ae_eq] with z hz1 hz2 hzs
    change γ[(fun w ↦ p w.2) - (fun w ↦ p w.1) | fstComap] z = 0
    rw [hz1, Pi.sub_apply, ← hz2, hzs, h3, sub_self]
  filter_upwards [condExp_mul_of_stronglyMeasurable_left hg_m
    (hg_lp.integrable_mul hp_sub) (hp_sub.integrable one_le_two), hce_diff] with z hz1 hz2
  change γ[g * (fun w ↦ p w.2 - p w.1) | fstComap] z = 0
  rw [hz1, Pi.mul_apply]; change g z * γ[fun w ↦ p w.2 - p w.1 | fstComap] z = 0
  rw [show γ[fun w ↦ p w.2 - p w.1 | fstComap] z = 0 from hz2, mul_zero]

private theorem condExp_cost_snd_sub_cost {ν : Measure R2} {γ : Measure R4}
    (hγ : γ ∈ Gamma ν) (r : R2) :
    γ[fun z : R4 ↦ cost z.2 r - cost z.1 z.2 | fstComap] =ᵐ[γ] fun z ↦ cost z.1 r := by
  have hγm := (mem_Gamma_iff.1 hγ).1
  have _ := hγm.isProbabilityMeasure
  have hsplit : (fun z : R4 ↦ cost z.2 r - cost z.1 z.2) =
      ((fun z ↦ cost z.1 r) + fun z ↦ (z.1.1 - r.1) * (z.2.2 - z.1.2)) +
        fun z ↦ (z.1.2 - r.2) * (z.2.1 - z.1.1) := by
    ext z; simp only [Pi.add_apply, cost_apply]; ring
  have hf1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp_memLp' hγm.memLp_fst
  have hf2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp_memLp' hγm.memLp_fst
  have hs1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp_memLp' hγm.memLp_snd
  have hs2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp_memLp' hγm.memLp_snd
  have hg1_m : StronglyMeasurable[fstComap] (fun z : R4 ↦ z.1.1 - r.1) :=
    ((measurable_fst.sub measurable_const).comp fstComap_measurable_fst).stronglyMeasurable
  have hg2_m : StronglyMeasurable[fstComap] (fun z : R4 ↦ z.1.2 - r.2) :=
    ((measurable_snd.sub measurable_const).comp fstComap_measurable_fst).stronglyMeasurable
  have hg1_lp : MemLp (fun z : R4 ↦ z.1.1 - r.1) 2 γ := hf1.sub (memLp_const r.1)
  have hg2_lp : MemLp (fun z : R4 ↦ z.1.2 - r.2) 2 γ := hf2.sub (memLp_const r.2)
  have ht0_int : Integrable (fun z : R4 ↦ cost z.1 r) γ :=
    (hγm.integrable_euclidNormSq_fst.add (integrable_const (euclidNormSq r))).mono'
      (continuous_cost.comp (continuous_fst.prodMk continuous_const)).aestronglyMeasurable
      (ae_of_all γ fun z ↦ by
        rw [Real.norm_eq_abs, Pi.add_apply]; exact abs_cost_le_euclidNormSq z.1 r)
  have ht1_int : Integrable (fun z : R4 ↦ (z.1.1 - r.1) * (z.2.2 - z.1.2)) γ :=
    hg1_lp.integrable_mul (hs2.sub hf2)
  have ht2_int : Integrable (fun z : R4 ↦ (z.1.2 - r.2) * (z.2.1 - z.1.1)) γ :=
    hg2_lp.integrable_mul (hs1.sub hf1)
  have hce0 : γ[fun z : R4 ↦ cost z.1 r | fstComap] =ᵐ[γ] fun z ↦ cost z.1 r :=
    EventuallyEq.of_eq (condExp_of_stronglyMeasurable fstComap_le
      ((continuous_cost.comp (Continuous.prodMk_left r)).measurable.comp
        fstComap_measurable_fst).stronglyMeasurable ht0_int)
  have hce1 : γ[fun z : R4 ↦ (z.1.1 - r.1) * (z.2.2 - z.1.2) | fstComap] =ᵐ[γ] 0 :=
    condExp_mul_proj_sub_eq_zero hγ (.snd ℝ ℝ ℝ) hg1_m hg1_lp
  have hce2 : γ[fun z : R4 ↦ (z.1.2 - r.2) * (z.2.1 - z.1.1) | fstComap] =ᵐ[γ] 0 :=
    condExp_mul_proj_sub_eq_zero hγ (.fst ℝ ℝ ℝ) hg2_m hg2_lp
  filter_upwards [condExp_add (ht0_int.add ht1_int) ht2_int fstComap,
    condExp_add ht0_int ht1_int fstComap, hce0, hce1, hce2] with z ha2 ha1 h0 h1 h2
  simp only [Pi.zero_apply] at h1 h2
  rw [hsplit, ha2, Pi.add_apply, ha1, Pi.add_apply, h0, h1, h2, add_zero, add_zero]

private theorem condExp_phiApprox_sub_cost_le {ν : Measure R2} {γ : Measure R4}
    (hγ : γ ∈ Gamma ν) (G : Set R2) (q : ℕ → ℚ) (N : ℕ) :
    γ[fun z : R4 ↦ phiApprox G q N z.2 - cost z.1 z.2 | fstComap] ≤ᵐ[γ]
      fun z ↦ phiApprox G q N z.1 := by
  have hγm := (mem_Gamma_iff.1 hγ).1
  have _ := hγm.isProbabilityMeasure
  have _ := isProb_snd_of_gamma hγ
  have hmp_snd : MeasurePreserving Prod.snd γ ν := ⟨measurable_snd, (mem_Gamma_iff.1 hγ).2⟩
  have hlhs_int : Integrable (fun z : R4 ↦ phiApprox G q N z.2 - cost z.1 z.2) γ :=
    (hmp_snd.integrable_comp_of_integrable
      (integrable_phiApprox (hasFiniteMoment_snd_of_gamma hγ) G q N)).sub hγm.integrable_cost
  have hk_ae : ∀ k ∈ Finset.range (N + 1),
      γ[fun z : R4 ↦ phiApprox G q N z.2 - cost z.1 z.2 | fstComap] ≤ᵐ[γ]
        fun z ↦ cost (ratPt G q k) z.1 := fun k hk ↦ by
    have hk_le : k ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hrhs_int : Integrable (fun z : R4 ↦ cost z.2 (ratPt G q k) - cost z.1 z.2) γ :=
      ((hγm.integrable_euclidNormSq_snd.add (integrable_const (euclidNormSq (ratPt G q k)))).mono'
        (continuous_cost.comp (continuous_snd.prodMk continuous_const)).aestronglyMeasurable
        (ae_of_all γ fun z ↦ by
          rw [Real.norm_eq_abs, Pi.add_apply]; exact abs_cost_le_euclidNormSq z.2 _)).sub
        hγm.integrable_cost
    have hle : (fun z : R4 ↦ phiApprox G q N z.2 - cost z.1 z.2) ≤ᵐ[γ]
        fun z ↦ cost z.2 (ratPt G q k) - cost z.1 z.2 := ae_of_all γ fun z ↦ by
      dsimp only; rw [cost_comm z.2 (ratPt G q k)]
      exact sub_le_sub_right (phiApprox_le_cost G q hk_le z.2) _
    refine (condExp_mono hlhs_int hrhs_int hle).trans_eq ?_
    exact (condExp_cost_snd_sub_cost hγ (ratPt G q k)).mono fun z hz ↦ by
      dsimp only at hz ⊢; rw [hz, cost_comm]
  filter_upwards [(ae_ball_iff (Finset.countable_toSet (Finset.range (N + 1)))).2 hk_ae]
    with z hz
  obtain ⟨k, hk, heq⟩ := phiApprox_eq_cost_mem G q N z.1
  rw [heq]; exact hz k (Finset.mem_range.2 (Nat.lt_succ_of_le hk))

private theorem phiApprox_neg_iSup_eq {G : Set R2} (hG : IsMaximalMonotoneSet G)
    {q : ℕ → ℚ} (hq : Function.Surjective q) (y : R2) :
    (⨆ N : ℕ, ENNReal.ofReal (max (-phiApprox G q N y) 0)) = (-phiG G y).toENNReal := by
  refine le_antisymm (iSup_le fun N ↦ ?_) ?_
  · rcases le_or_gt 0 (phiApprox G q N y) with h0 | hlt
    · rw [max_eq_right (neg_nonpos.2 h0), ENNReal.ofReal_zero]; exact bot_le
    · rw [max_eq_left (neg_nonneg.2 hlt.le)]
      calc ENNReal.ofReal (-phiApprox G q N y)
          = ((-phiApprox G q N y : ℝ) : EReal).toENNReal := by
            rw [EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]
        _ ≤ (-phiG G y).toENNReal :=
            EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.2 (phiG_le_phiApprox hG q N y))
  · refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_
    have ha_top : a ≠ ⊤ := ne_top_of_lt ha
    have hlt_e : (a.toReal : EReal) < -phiG G y := by
      rcases eq_or_ne (phiG G y) ⊥ with hbot | hnbot
      · rw [hbot, EReal.neg_bot]; exact EReal.coe_lt_top _
      · rw [← coe_neg_toReal_ereal_toENNReal hnbot (phiG_ne_top hG.nonempty y)] at ha
        rw [← EReal.coe_toReal (phiG_ne_top hG.nonempty y) hnbot, ← EReal.coe_neg,
          EReal.coe_lt_coe_iff]
        exact (ENNReal.lt_ofReal_iff_toReal_lt ha_top).1 ha
    have hlt_phi : phiG G y < ((-a.toReal : ℝ) : EReal) := by
      rw [EReal.coe_neg, ← EReal.neg_lt_neg_iff, neg_neg]; exact hlt_e
    rw [← iInf_phiApprox_eq_phiG hG hq y, iInf_lt_iff] at hlt_phi
    obtain ⟨N, hN⟩ := hlt_phi
    have hlt_r : a.toReal < -phiApprox G q N y := by linarith [EReal.coe_lt_coe_iff.1 hN]
    refine le_iSup_of_le N ?_
    rw [← ENNReal.ofReal_toReal ha_top]
    exact ENNReal.ofReal_le_ofReal (hlt_r.le.trans (le_max_left _ _))

private theorem phiApprox_pos_tendsto_zero {G : Set R2} (hG : IsMaximalMonotoneSet G)
    {q : ℕ → ℚ} (hq : Function.Surjective q) (y : R2) :
    Tendsto (fun N ↦ max (phiApprox G q N y) 0) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  have hlt : phiG G y < (ε : EReal) :=
    (phiG_nonpos hG y).trans_lt (EReal.coe_lt_coe_iff.2 hε)
  rw [← iInf_phiApprox_eq_phiG hG hq y, iInf_lt_iff] at hlt
  obtain ⟨N₀, hN₀⟩ := hlt
  refine ⟨N₀, fun N hN ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_max_right _ _)]
  exact max_lt ((phiApprox_antitone G q hN y).trans_lt (EReal.coe_lt_coe_iff.1 hN₀)) hε

/-- **Lemma 7 (localized `fstComap` set-integral form, `\label{lem:7}`)**: for every martingale
plan `γ ∈ Γ(ν)`, every maximal monotone set `G`, and every `Prod.fst`-measurable set `S`,
`∫_S φ_G(y) dγ - ∫_S c(x,y) dγ ≤ ∫_S φ_G(x) dγ ≤ 0` unconditionally in `[-∞, 0]`. -/
theorem lemma_7_setIntegral {ν : Measure (ℝ × ℝ)} {γ : Measure ((ℝ × ℝ) × (ℝ × ℝ))}
    (hγ : γ ∈ Gamma ν) {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {S : Set ((ℝ × ℝ) × (ℝ × ℝ))}
    (hS : MeasurableSet[MeasurableSpace.comap Prod.fst inferInstance] S) :
    negERealIntegral (γ.restrict S) (fun z ↦ phiG G z.2) -
          ((∫ z in S, cost z.1 z.2 ∂γ : ℝ) : EReal) ≤
        negERealIntegral (γ.restrict S) (fun z ↦ phiG G z.1) ∧
      negERealIntegral (γ.restrict S) (fun z ↦ phiG G z.1) ≤ 0 := by
  refine ⟨?_, negERealIntegral_le_zero (γ.restrict S) _⟩
  rcases eq_or_ne (negERealIntegral (γ.restrict S) (fun z ↦ phiG G z.2)) ⊥ with hbot | hnbot
  · rw [hbot, EReal.bot_sub]; exact bot_le
  have hγm := (mem_Gamma_iff.1 hγ).1
  have _ := hγm.isProbabilityMeasure; have _ := isProb_fst_of_gamma hγ
  have _ := isProb_snd_of_gamma hγ
  have hfst_mom := hasFiniteMoment_fst_of_gamma hγ
  have hν_mom := hasFiniteMoment_snd_of_gamma hγ
  obtain ⟨q, hq⟩ := exists_surjective_nat ℚ
  let φ := phiApprox G q
  let φp : ℕ → R2 → ℝ := fun N y ↦ max (φ N y) 0
  let φn : ℕ → R2 → ℝ := fun N y ↦ max (-φ N y) 0
  have hI₂_top : ∫⁻ z in S, (-phiG G z.2).toENNReal ∂γ ≠ ⊤ := by
    rwa [negERealIntegral_def, ne_eq, EReal.neg_eq_bot_iff, EReal.coe_ennreal_eq_top_iff] at hnbot
  let I₂ : ℝ := (∫⁻ z in S, (-phiG G z.2).toENNReal ∂γ).toReal
  have hmp_snd : MeasurePreserving Prod.snd γ ν := ⟨measurable_snd, (mem_Gamma_iff.1 hγ).2⟩
  have hmp_fst : MeasurePreserving Prod.fst γ γ.fst := ⟨measurable_fst, rfl⟩
  have hmono_enn : ∀ (p : R4 → R2), Monotone (fun N z ↦ ENNReal.ofReal (φn N (p z))) :=
    fun p _ _ hMN z ↦ ENNReal.ofReal_le_ofReal
      (max_le_max (neg_le_neg (phiApprox_antitone G q hMN (p z))) le_rfl)
  have h_proj : ∀ {p : R4 → R2} {μ : Measure R2} [IsProbabilityMeasure μ],
      MeasurePreserving p γ μ → TauCeti.HasFiniteMoment 2 μ →
        (∀ N, IntegrableOn (fun z ↦ φp N (p z)) S γ ∧
          IntegrableOn (fun z ↦ φn N (p z)) S γ) ∧
        Tendsto (fun N ↦ ∫ z in S, φp N (p z) ∂γ) atTop (𝓝 0) ∧
        (⨆ N, ∫⁻ z in S, ENNReal.ofReal (φn N (p z)) ∂γ) =
          ∫⁻ z in S, (-phiG G (p z)).toENNReal ∂γ ∧
        (∀ N, ∫ z in S, φn N (p z) ∂γ =
          (∫⁻ z in S, ENNReal.ofReal (φn N (p z)) ∂γ).toReal) := by
    intro p μ _ hmp hμ
    have hIp : ∀ N, IntegrableOn (fun z ↦ φp N (p z)) S γ := fun N ↦
      (hmp.integrable_comp_of_integrable (integrable_phiApprox_pos_neg hμ G q N).1).integrableOn
    have hIn : ∀ N, IntegrableOn (fun z ↦ φn N (p z)) S γ := fun N ↦
      (hmp.integrable_comp_of_integrable (integrable_phiApprox_pos_neg hμ G q N).2).integrableOn
    have htp : Tendsto (fun N ↦ ∫ z in S, φp N (p z) ∂γ) atTop (𝓝 0) := by
      simpa using tendsto_integral_of_dominated_convergence (fun z : R4 ↦ φp 0 (p z))
        (fun N ↦ (((continuous_phiApprox G q N).max continuous_const).measurable.comp
          hmp.measurable).aestronglyMeasurable)
        (hIp 0)
        (fun N ↦ ae_of_all (γ.restrict S) fun z ↦ by
          dsimp only [Function.comp_apply]
          rw [Real.norm_of_nonneg (le_max_right _ _)]
          exact max_le_max (phiApprox_antitone G q (Nat.zero_le N) (p z)) le_rfl)
        (ae_of_all (γ.restrict S) fun z ↦ phiApprox_pos_tendsto_zero hG hq (p z))
    have hm_enn : ∀ N, Measurable (fun z ↦ ENNReal.ofReal (φn N (p z))) := fun N ↦
      (((continuous_phiApprox G q N).neg.max continuous_const).measurable.comp
        hmp.measurable).ennreal_ofReal
    have hsup : (⨆ N, ∫⁻ z in S, ENNReal.ofReal (φn N (p z)) ∂γ) =
        ∫⁻ z in S, (-phiG G (p z)).toENNReal ∂γ := by
      rw [← lintegral_iSup hm_enn (hmono_enn p)]
      exact lintegral_congr fun z ↦ phiApprox_neg_iSup_eq hG hq (p z)
    have hneg : ∀ N, ∫ z in S, φn N (p z) ∂γ =
        (∫⁻ z in S, ENNReal.ofReal (φn N (p z)) ∂γ).toReal := fun N ↦
      integral_nonneg_eq_toReal (hIn N) fun _ ↦ le_max_right _ _
    exact ⟨fun N ↦ ⟨hIp N, hIn N⟩, htp, hsup, hneg⟩
  obtain ⟨hI_snd, ht_pos_snd, hsup_lint_snd, hneg_eq_snd⟩ := h_proj hmp_snd hν_mom
  obtain ⟨hI_fst, ht_pos_fst, hsup_lint_fst, hneg_eq_fst⟩ := h_proj hmp_fst hfst_mom
  have hstep : ∀ N : ℕ,
      ∫ z in S, φp N z.2 ∂γ - ∫ z in S, φn N z.2 ∂γ - ∫ z in S, cost z.1 z.2 ∂γ ≤
        ∫ z in S, φp N z.1 ∂γ - ∫ z in S, φn N z.1 ∂γ := fun N ↦ by
    have hsplit : ∀ y : R2, φ N y = φp N y - φn N y := fun y ↦ by
      dsimp only [φp, φn]; rcases le_total (φ N y) 0 with h | h
      · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h)]; ring
      · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h)]; ring
    have hl_int : Integrable (fun z : R4 ↦ φ N z.2 - cost z.1 z.2) γ :=
      (hmp_snd.integrable_comp_of_integrable (integrable_phiApprox hν_mom G q N)).sub
        hγm.integrable_cost
    have hr_int : Integrable (fun z : R4 ↦ φ N z.1) γ :=
      hmp_fst.integrable_comp_of_integrable (integrable_phiApprox hfst_mom G q N)
    have hint_le : ∫ z in S, (φ N z.2 - cost z.1 z.2) ∂γ ≤ ∫ z in S, φ N z.1 ∂γ := by
      rw [← setIntegral_condExp fstComap_le hl_int hS]
      exact setIntegral_mono_ae_restrict integrable_condExp.integrableOn hr_int.integrableOn
        (ae_restrict_of_ae (condExp_phiApprox_sub_cost_le hγ G q N))
    have hφ2_int : Integrable (fun z : R4 ↦ φ N z.2) γ :=
      hmp_snd.integrable_comp_of_integrable (integrable_phiApprox hν_mom G q N)
    rw [integral_sub hφ2_int.integrableOn hγm.integrable_cost.integrableOn] at hint_le
    have h2_eq : ∫ z in S, φ N z.2 ∂γ = ∫ z in S, φp N z.2 ∂γ - ∫ z in S, φn N z.2 ∂γ := by
      simp_rw [hsplit]; exact integral_sub (hI_snd N).1 (hI_snd N).2
    have h1_eq : ∫ z in S, φ N z.1 ∂γ = ∫ z in S, φp N z.1 ∂γ - ∫ z in S, φn N z.1 ∂γ := by
      simp_rw [hsplit]; exact integral_sub (hI_fst N).1 (hI_fst N).2
    linarith
  have hI₁_top : ∫⁻ z in S, (-phiG G z.1).toENNReal ∂γ ≠ ⊤ := by
    let M : ℝ := ∫ z in S, φp 0 z.1 ∂γ + I₂ + ∫ z in S, cost z.1 z.2 ∂γ
    have hbd : ∀ N : ℕ, ∫⁻ z in S, ENNReal.ofReal (φn N z.1) ∂γ ≤ ENNReal.ofReal M := fun N ↦ by
      have h1 := hstep N
      have hps : 0 ≤ ∫ z in S, φp N z.2 ∂γ := integral_nonneg fun _ ↦ le_max_right _ _
      have hpf : ∫ z in S, φp N z.1 ∂γ ≤ ∫ z in S, φp 0 z.1 ∂γ := integral_mono
        (hI_fst N).1 (hI_fst 0).1
        fun z ↦ max_le_max (phiApprox_antitone G q (Nat.zero_le N) z.1) le_rfl
      have hln : ∫ z in S, φn N z.2 ∂γ ≤ I₂ := by
        rw [hneg_eq_snd]
        exact ENNReal.toReal_mono hI₂_top
          (hsup_lint_snd ▸ le_iSup (fun K ↦ ∫⁻ z in S, ENNReal.ofReal (φn K z.2) ∂γ) N)
      rw [← ofReal_integral_eq_lintegral_ofReal (hI_fst N).2
        (ae_of_all (γ.restrict S) fun _ ↦ le_max_right _ _)]
      exact ENNReal.ofReal_le_ofReal (by dsimp only [M]; linarith)
    rw [← hsup_lint_fst]; exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iSup_le hbd)
  have ht_neg_snd : Tendsto (fun N ↦ ∫ z in S, φn N z.2 ∂γ) atTop (𝓝 I₂) := by
    simp_rw [hneg_eq_snd]
    exact (ENNReal.continuousAt_toReal hI₂_top).tendsto.comp
      (hsup_lint_snd ▸
        tendsto_atTop_iSup fun _ _ hMN ↦ lintegral_mono fun z ↦ hmono_enn Prod.snd hMN z)
  have ht_neg_fst : Tendsto (fun N ↦ ∫ z in S, φn N z.1 ∂γ) atTop
      (𝓝 (∫⁻ z in S, (-phiG G z.1).toENNReal ∂γ).toReal) := by
    simp_rw [hneg_eq_fst]
    exact (ENNReal.continuousAt_toReal hI₁_top).tendsto.comp
      (hsup_lint_fst ▸
        tendsto_atTop_iSup fun _ _ hMN ↦ lintegral_mono fun z ↦ hmono_enn Prod.fst hMN z)
  have hlim_real : -I₂ - ∫ z in S, cost z.1 z.2 ∂γ ≤
      -(∫⁻ z in S, (-phiG G z.1).toENNReal ∂γ).toReal := by
    simpa using le_of_tendsto_of_tendsto'
      ((ht_pos_snd.sub ht_neg_snd).sub tendsto_const_nhds) (ht_pos_fst.sub ht_neg_fst) hstep
  rw [negERealIntegral_def, negERealIntegral_def, ← EReal.coe_ennreal_toReal hI₂_top,
    ← EReal.coe_ennreal_toReal hI₁_top, ← EReal.coe_neg, ← EReal.coe_neg, ← EReal.coe_sub,
    EReal.coe_le_coe_iff]
  exact hlim_real

/-- **Lemma 7 (integral form, `\label{lem:7}`)**: for every martingale plan `γ ∈ Γ(ν)` and
every maximal monotone set `G`, `∫ φ_G dν - ∫ c(x,y) dγ ≤ ∫ φ_G dμ ≤ 0` unconditionally in
`[-∞, 0]`, where `μ = γ.fst`. -/
theorem lemma_7_integral {ν : Measure (ℝ × ℝ)} {γ : Measure ((ℝ × ℝ) × (ℝ × ℝ))}
    (hγ : γ ∈ Gamma ν) {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) :
    negERealIntegral ν (phiG G) - ((∫ z, cost z.1 z.2 ∂γ : ℝ) : EReal) ≤
        negERealIntegral γ.fst (phiG G) ∧
      negERealIntegral γ.fst (phiG G) ≤ 0 := by
  have h := lemma_7_setIntegral hγ hG MeasurableSet.univ
  have h2 : negERealIntegral (γ.restrict Set.univ) (fun z : R4 ↦ phiG G z.2) =
      negERealIntegral ν (phiG G) := by
    rw [Measure.restrict_univ, negERealIntegral_def, negERealIntegral_def]
    congr 2
    exact (⟨measurable_snd, (mem_Gamma_iff.1 hγ).2⟩ :
      MeasurePreserving Prod.snd γ ν).lintegral_comp (measurable_phiG G).neg.ereal_toENNReal
  have h1 : negERealIntegral (γ.restrict Set.univ) (fun z : R4 ↦ phiG G z.1) =
      negERealIntegral γ.fst (phiG G) := by
    rw [Measure.restrict_univ, negERealIntegral_def, negERealIntegral_def]
    congr 2
    exact (⟨measurable_fst, rfl⟩ : MeasurePreserving Prod.fst γ γ.fst).lintegral_comp
      (measurable_phiG G).neg.ereal_toENNReal
  simpa only [h1, h2, setIntegral_univ] using h

/-- **Lemma 7 (unconditional integral corollary, `\label{lem:7}`)**:
`∫ φ_G dν ≤ ∫ c(x,y) dγ` for every `γ ∈ Γ(ν)` and `G ∈ 𝔐`. -/
theorem lemma_7 {ν : Measure (ℝ × ℝ)} {γ : Measure ((ℝ × ℝ) × (ℝ × ℝ))}
    (hγ : γ ∈ Gamma ν) {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) :
    negERealIntegral ν (phiG G) ≤ ((∫ z, cost z.1 z.2 ∂γ : ℝ) : EReal) := by
  have h := (lemma_7_integral hγ hG).1.trans (lemma_7_integral hγ hG).2
  rcases eq_or_ne (negERealIntegral ν (phiG G)) ⊥ with hbot | hnbot
  · rw [hbot]; exact bot_le
  · rw [← EReal.coe_toReal (negERealIntegral_ne_top ν (phiG G)) hnbot] at h ⊢
    rw [← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_le_coe_iff] at h
    rw [EReal.coe_le_coe_iff]; linarith

/-- **Lemma 7 (unconditional a.e. conditional expectation inequality, `\label{lem:7}`)**:
for every `γ ∈ Γ(ν)` and `G ∈ 𝔐`, representing the extended-real conditional expectation
`γ(φ_G(y) - c(x,y) | x)` via monotone truncation `max (φ_G(y)) (-n)`, we have
`⨅ n, γ[max (φ_G(y)) (-n) - c(x,y) | x] ≤ φ_G(x) ≤ 0` `γ`-a.e. -/
theorem lemma_7_ae {ν : Measure (ℝ × ℝ)} {γ : Measure ((ℝ × ℝ) × (ℝ × ℝ))}
    (hγ : γ ∈ Gamma ν) {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) :
    ∀ᵐ z ∂γ,
      (⨅ n : ℕ,
        (γ[fun w ↦ (max (phiG G w.2) (-(n : ℝ) : EReal)).toReal - cost w.1 w.2 |
          MeasurableSpace.comap Prod.fst inferInstance] z : EReal)) ≤
        phiG G z.1 ∧ phiG G z.1 ≤ 0 := by
  have hγm := (mem_Gamma_iff.1 hγ).1
  have _ := hγm.isProbabilityMeasure
  let tPhi : ℕ → R2 → ℝ := fun n y ↦ (max (phiG G y) (-(n : ℝ) : EReal)).toReal
  let Fn : ℕ → R4 → ℝ := fun n w ↦ tPhi n w.2 - cost w.1 w.2
  let An : ℕ → R4 → ℝ := fun n ↦ γ[Fn n | fstComap]
  let L : R4 → EReal := fun z ↦ ⨅ n : ℕ, (An n z : EReal)
  have htPhi_mem : ∀ (n : ℕ) (y : R2),
      (-(n : ℝ) : EReal) ≤ max (phiG G y) (-(n : ℝ) : EReal) ∧
        max (phiG G y) (-(n : ℝ) : EReal) ≤ 0 := fun n y ↦
    ⟨le_max_right _ _,
      max_le (phiG_nonpos hG y) (EReal.coe_nonpos.2 (neg_nonpos.2 (Nat.cast_nonneg n)))⟩
  have htPhi_coe : ∀ (n : ℕ) (y : R2),
      (tPhi n y : EReal) = max (phiG G y) (-(n : ℝ) : EReal) := fun n y ↦
    EReal.coe_toReal ((htPhi_mem n y).2.trans_lt (EReal.coe_lt_top 0)).ne
      ((EReal.bot_lt_coe _).trans_le (htPhi_mem n y).1).ne'
  have htPhi_bounds : ∀ (n : ℕ) (y : R2), -(n : ℝ) ≤ tPhi n y ∧ tPhi n y ≤ 0 := fun n y ↦ by
    have h := htPhi_mem n y; rw [← htPhi_coe n y] at h
    exact ⟨EReal.coe_le_coe_iff.1 h.1, EReal.coe_le_coe_iff.1 h.2⟩
  have htPhi_meas : ∀ n : ℕ, Measurable (tPhi n) := fun n ↦
    ((measurable_phiG G).max measurable_const).ereal_toReal
  have hFn_int : ∀ n : ℕ, Integrable (Fn n) γ := fun n ↦
    (Integrable.of_mem_Icc (-(n : ℝ)) 0
      ((htPhi_meas n).comp measurable_snd).aemeasurable
      (ae_of_all γ fun w ↦ htPhi_bounds n w.2)).sub hγm.integrable_cost
  have hL_meas : Measurable[fstComap] L :=
    Measurable.iInf fun n ↦
      measurable_coe_real_ereal.comp (stronglyMeasurable_condExp (m := fstComap)).measurable
  have h_enn_iSup : ∀ y : R2,
      (⨆ n : ℕ, ENNReal.ofReal (-tPhi n y)) = (-phiG G y).toENNReal := fun y ↦ by
    refine le_antisymm (iSup_le fun n ↦ ?_) ?_
    · have h1 : ENNReal.ofReal (-tPhi n y) = ((-(tPhi n y) : ℝ) : EReal).toENNReal := by
        rw [EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]
      rw [h1, EReal.coe_neg, htPhi_coe]
      exact EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.2 (le_max_left _ _))
    · rcases eq_or_ne (phiG G y) ⊥ with hbot | hnbot
      · rw [hbot, EReal.neg_bot, EReal.toENNReal_top]
        refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_
        obtain ⟨n, hn⟩ := exists_nat_gt a.toReal
        refine le_iSup_of_le n ?_
        have ht : tPhi n y = -(n : ℝ) := by
          simp only [tPhi, hbot, max_bot_left]; rw [← EReal.coe_neg, EReal.toReal_coe]
        rw [ht, neg_neg, ← ENNReal.ofReal_toReal (ne_top_of_lt ha)]
        exact ENNReal.ofReal_le_ofReal hn.le
      · obtain ⟨n, hn⟩ := exists_nat_gt (-(phiG G y).toReal)
        refine le_iSup_of_le n ?_
        have hcoe : ((phiG G y).toReal : EReal) = phiG G y :=
          EReal.coe_toReal (phiG_ne_top hG.nonempty y) hnbot
        have hmax : max (phiG G y) (-(n : ℝ) : EReal) = phiG G y := by
          refine max_eq_left ?_
          rw [← hcoe, ← EReal.coe_neg, EReal.coe_le_coe_iff]; linarith
        have ht : tPhi n y = (phiG G y).toReal := by simp only [tPhi, hmax]
        rw [ht, coe_neg_toReal_ereal_toENNReal hnbot (phiG_ne_top hG.nonempty y)]
  have hL_props : ∀ (S : Set R4) (k : ℕ), MeasurableSet[fstComap] S →
      (∀ z ∈ S, (-(k : ℝ) : EReal) ≤ L z) →
      (∀ z ∈ S, ((L z).toReal : EReal) = L z) ∧
        (∀ (n : ℕ) {z : R4}, z ∈ S → (L z).toReal ≤ An n z) ∧
        IntegrableOn (fun z ↦ (L z).toReal) S γ := by
    intro S k hS hkS
    have hcoe : ∀ z ∈ S, ((L z).toReal : EReal) = L z := fun z hz ↦
      EReal.coe_toReal
        ((iInf_le (fun n : ℕ ↦ (An n z : EReal)) 0).trans_lt (EReal.coe_lt_top _)).ne
        ((EReal.bot_lt_coe (-(k : ℝ))).trans_le (hkS z hz)).ne'
    have hle : ∀ (n : ℕ) {z : R4}, z ∈ S → (L z).toReal ≤ An n z := fun n z hz ↦ by
      rw [← EReal.coe_le_coe_iff, hcoe z hz]; exact iInf_le (fun m : ℕ ↦ (An m z : EReal)) n
    have hint : IntegrableOn (fun z ↦ (L z).toReal) S γ := by
      have hdom : Integrable ((fun _ : R4 ↦ (k : ℝ)) + fun z ↦ |An 0 z|) γ :=
        (integrable_const (k : ℝ)).add integrable_condExp.abs
      refine hdom.integrableOn.mono'
        ((hL_meas.mono fstComap_le le_rfl).ereal_toReal).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (fstComap_le _ hS)] with z hz
      rw [Real.norm_eq_abs, Pi.add_apply]
      have hlow : -(k : ℝ) ≤ (L z).toReal := by
        rw [← EReal.coe_le_coe_iff, hcoe z hz]; exact hkS z hz
      exact abs_le.2 ⟨by linarith [abs_nonneg (An 0 z)],
        (hle 0 hz).trans ((le_abs_self _).trans (le_add_of_nonneg_left (by positivity)))⟩
    exact ⟨hcoe, hle, hint⟩
  have hS_bound : ∀ (S : Set R4) (k : ℕ), MeasurableSet[fstComap] S →
      (∀ z ∈ S, (-(k : ℝ) : EReal) ≤ L z) →
      ((∫ z in S, (L z).toReal ∂γ : ℝ) : EReal) ≤
        negERealIntegral (γ.restrict S) (fun z ↦ phiG G z.1) := by
    intro S k hS hkS
    have hS_m : MeasurableSet S := fstComap_le _ hS
    obtain ⟨_, hL_le, hL_int⟩ := hL_props S k hS hkS
    let M : ℝ := -(∫ z in S, (L z).toReal ∂γ + ∫ z in S, cost z.1 z.2 ∂γ)
    have hstep_n : ∀ n : ℕ, ∫ z in S, -tPhi n z.2 ∂γ ≤ M := fun n ↦ by
      have h1 : ∫ z in S, (L z).toReal ∂γ ≤ ∫ z in S, An n z ∂γ :=
        setIntegral_mono_ae_restrict hL_int integrable_condExp.integrableOn
          ((ae_restrict_iff' hS_m).2 (ae_of_all γ fun z hz ↦ hL_le n hz))
      rw [setIntegral_condExp fstComap_le (hFn_int n) hS] at h1
      have ht_int : Integrable (fun z : R4 ↦ tPhi n z.2) γ :=
        Integrable.of_mem_Icc (-(n : ℝ)) 0
          ((htPhi_meas n).comp measurable_snd).aemeasurable
          (ae_of_all γ fun w ↦ htPhi_bounds n w.2)
      have hsub : ∫ z in S, Fn n z ∂γ =
          ∫ z in S, tPhi n z.2 ∂γ - ∫ z in S, cost z.1 z.2 ∂γ :=
        integral_sub ht_int.integrableOn hγm.integrable_cost.integrableOn
      rw [integral_neg]; linarith
    have hm_e : ∀ n : ℕ, Measurable (fun z : R4 ↦ ENNReal.ofReal (-tPhi n z.2)) := fun n ↦
      ((htPhi_meas n).comp measurable_snd).neg.ennreal_ofReal
    have hmono_e : Monotone (fun n (z : R4) ↦ ENNReal.ofReal (-tPhi n z.2)) := by
      intro m n hmn z
      refine ENNReal.ofReal_le_ofReal (neg_le_neg ?_)
      rw [← EReal.coe_le_coe_iff, htPhi_coe, htPhi_coe]
      exact max_le_max_left _ (EReal.coe_le_coe_iff.2 (neg_le_neg (Nat.cast_le.2 hmn)))
    have hI₂_le : ∫⁻ z in S, (-phiG G z.2).toENNReal ∂γ ≤ ENNReal.ofReal M := by
      have hcongr : ∫⁻ z in S, (-phiG G z.2).toENNReal ∂γ =
          ∫⁻ z in S, ⨆ n : ℕ, ENNReal.ofReal (-tPhi n z.2) ∂γ :=
        lintegral_congr fun z ↦ (h_enn_iSup z.2).symm
      rw [hcongr, lintegral_iSup hm_e hmono_e]
      refine iSup_le fun n ↦ ?_
      have htn_int : IntegrableOn (fun z : R4 ↦ -tPhi n z.2) S γ :=
        (Integrable.of_mem_Icc (-(n : ℝ)) 0
          ((htPhi_meas n).comp measurable_snd).aemeasurable
          (ae_of_all γ fun w ↦ htPhi_bounds n w.2)).neg.integrableOn
      rw [← ofReal_integral_eq_lintegral_ofReal htn_int
        (ae_of_all (γ.restrict S) fun z ↦ neg_nonneg.2 (htPhi_bounds n z.2).2)]
      exact ENNReal.ofReal_le_ofReal (hstep_n n)
    have hI₂_top : ∫⁻ z in S, (-phiG G z.2).toENNReal ∂γ ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hI₂_le
    have hM_nn : 0 ≤ M := by
      have h0 : 0 ≤ ∫ z in S, -tPhi 0 z.2 ∂γ :=
        setIntegral_nonneg hS_m fun z _ ↦ neg_nonneg.2 (htPhi_bounds 0 z.2).2
      exact h0.trans (hstep_n 0)
    have hM_ge : (∫⁻ z in S, (-phiG G z.2).toENNReal ∂γ).toReal ≤ M :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hI₂_le).trans_eq (ENNReal.toReal_ofReal hM_nn)
    have hL_le_2 : ((∫ z in S, (L z).toReal ∂γ : ℝ) : EReal) ≤
        negERealIntegral (γ.restrict S) (fun z ↦ phiG G z.2) -
          ((∫ z in S, cost z.1 z.2 ∂γ : ℝ) : EReal) := by
      rw [negERealIntegral_def, ← EReal.coe_ennreal_toReal hI₂_top, ← EReal.coe_neg,
        ← EReal.coe_sub, EReal.coe_le_coe_iff]
      dsimp only [M] at hM_ge; linarith
    exact hL_le_2.trans (lemma_7_setIntegral hγ hG hS).1
  let S_fin : ℕ → Set R4 := fun k ↦ {z | phiG G z.1 < L z ∧ (-(k : ℝ) : EReal) ≤ phiG G z.1}
  let S_bot : ℕ → Set R4 := fun k ↦ {z | phiG G z.1 = ⊥ ∧ (-(k : ℝ) : EReal) ≤ L z}
  have hφ_m : Measurable[fstComap] (fun z : R4 ↦ phiG G z.1) :=
    (measurable_phiG G).comp fstComap_measurable_fst
  have hS_fin_m : ∀ k, MeasurableSet[fstComap] (S_fin k) := fun k ↦
    (measurableSet_lt hφ_m hL_meas).inter (measurableSet_le measurable_const hφ_m)
  have hS_bot_m : ∀ k, MeasurableSet[fstComap] (S_bot k) := fun k ↦
    (hφ_m (measurableSet_singleton ⊥)).inter (measurableSet_le measurable_const hL_meas)
  have hS_fin_null : ∀ k : ℕ, γ (S_fin k) = 0 := fun k ↦ by
    let S := S_fin k
    have hS := hS_fin_m k; have hS_m := fstComap_le _ hS
    have hbd := hS_bound S k hS fun z hz ↦ hz.2.trans hz.1.le
    obtain ⟨hL_coe, _, hL_int⟩ := hL_props S k hS fun z hz ↦ hz.2.trans hz.1.le
    have hφ_coe : ∀ z ∈ S, ((phiG G z.1).toReal : EReal) = phiG G z.1 := fun z hz ↦
      EReal.coe_toReal (phiG_ne_top hG.nonempty z.1)
        ((EReal.bot_lt_coe (-(k : ℝ))).trans_le hz.2).ne'
    have hφ_int : IntegrableOn (fun z : R4 ↦ (phiG G z.1).toReal) S γ := by
      refine Integrable.of_mem_Icc (-(k : ℝ)) 0
        (((measurable_phiG G).comp measurable_fst).ereal_toReal).aemeasurable ?_
      filter_upwards [ae_restrict_mem hS_m] with z hz
      have h1 : (-(k : ℝ) : EReal) ≤ ((phiG G z.1).toReal : EReal) := (hφ_coe z hz).symm ▸ hz.2
      have h2 : ((phiG G z.1).toReal : EReal) ≤ 0 := (hφ_coe z hz).symm ▸ phiG_nonpos hG z.1
      exact ⟨EReal.coe_le_coe_iff.1 h1, EReal.coe_le_coe_iff.1 h2⟩
    have hφ_neg_int : IntegrableOn (fun z : R4 ↦ -(phiG G z.1).toReal) S γ := hφ_int.neg
    have hlin : ∫⁻ z in S, (-phiG G z.1).toENNReal ∂γ =
        ENNReal.ofReal (∫ z in S, -(phiG G z.1).toReal ∂γ) := by
      rw [setLIntegral_congr_fun hS_m fun z hz ↦ (coe_neg_toReal_ereal_toENNReal
        ((EReal.bot_lt_coe (-(k : ℝ))).trans_le hz.2).ne' (phiG_ne_top hG.nonempty z.1)).symm,
        ofReal_integral_eq_lintegral_ofReal hφ_neg_int
          (ae_of_all _ fun z ↦ neg_nonneg.2 (EReal.toReal_nonpos (phiG_nonpos hG z.1)))]
    have hI₁_eq : negERealIntegral (γ.restrict S) (fun z ↦ phiG G z.1) =
        ((∫ z in S, (phiG G z.1).toReal ∂γ : ℝ) : EReal) := by
      have hnn : 0 ≤ ∫ z in S, -(phiG G z.1).toReal ∂γ :=
        setIntegral_nonneg hS_m fun z _ ↦ neg_nonneg.2 (EReal.toReal_nonpos (phiG_nonpos hG z.1))
      rw [negERealIntegral_def, hlin, EReal.coe_ennreal_ofReal, max_eq_left hnn, ← EReal.coe_neg,
        integral_neg, neg_neg]
    rw [hI₁_eq, EReal.coe_le_coe_iff] at hbd
    have hdiff_le : ∫ z in S, ((L z).toReal - (phiG G z.1).toReal) ∂γ ≤ 0 := by
      rw [integral_sub hL_int hφ_int]; linarith
    have hdiff_pos : ∀ z ∈ S, 0 < (L z).toReal - (phiG G z.1).toReal := fun z hz ↦ by
      have hL_lt : ((phiG G z.1).toReal : EReal) < ((L z).toReal : EReal) := by
        rw [hφ_coe z hz, hL_coe z hz]; exact hz.1
      linarith [EReal.coe_lt_coe_iff.1 hL_lt]
    have hae0 : (fun z ↦ (L z).toReal - (phiG G z.1).toReal) =ᵐ[γ.restrict S] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        ((ae_restrict_iff' hS_m).2 (ae_of_all γ fun z hz ↦ (hdiff_pos z hz).le))
        (hL_int.sub hφ_int)).1
        (le_antisymm hdiff_le (setIntegral_nonneg hS_m fun z hz ↦ (hdiff_pos z hz).le))
    have hcontra : ∀ᵐ z ∂(γ.restrict S), False := by
      filter_upwards [ae_restrict_mem hS_m, hae0] with z hz hz0
      dsimp only [Pi.zero_apply] at hz0; linarith [hdiff_pos z hz]
    simpa [Measure.restrict_apply_univ] using ae_iff.1 hcontra
  have hS_bot_null : ∀ k : ℕ, γ (S_bot k) = 0 := fun k ↦ by
    by_contra hne
    have hbd := hS_bound (S_bot k) k (hS_bot_m k) fun z hz ↦ hz.2
    have htop : ∫⁻ z in S_bot k, (-phiG G z.1).toENNReal ∂γ = ⊤ := by
      calc ∫⁻ z in S_bot k, (-phiG G z.1).toENNReal ∂γ
          = ∫⁻ _ in S_bot k, (⊤ : ℝ≥0∞) ∂γ :=
            setLIntegral_congr_fun (fstComap_le _ (hS_bot_m k))
              fun z hz ↦ by simp only [hz.1, EReal.neg_bot, EReal.toENNReal_top]
        _ = ⊤ := by rw [setLIntegral_const, ENNReal.top_mul hne]
    rw [negERealIntegral_def, htop, EReal.coe_ennreal_top, EReal.neg_top] at hbd
    exact (EReal.bot_lt_coe _).not_ge hbd
  have hbad_sub : {z : R4 | phiG G z.1 < L z} ⊆ (⋃ k, S_fin k) ∪ (⋃ k, S_bot k) := by
    intro z hz
    rcases eq_or_ne (phiG G z.1) ⊥ with hbot | hnbot
    · right
      have hL_nbot : L z ≠ ⊥ := fun hLb ↦ by
        have hlt : phiG G z.1 < L z := hz; rw [hbot, hLb] at hlt; exact (lt_self_iff_false ⊥).1 hlt
      have hL_ntop : L z ≠ ⊤ :=
        ((iInf_le (fun n : ℕ ↦ (An n z : EReal)) 0).trans_lt (EReal.coe_lt_top _)).ne
      obtain ⟨k, hk⟩ := exists_nat_gt (-(L z).toReal)
      refine mem_iUnion.2 ⟨k, hbot, ?_⟩
      rw [← EReal.coe_toReal hL_ntop hL_nbot, ← EReal.coe_neg, EReal.coe_le_coe_iff]; linarith
    · left
      obtain ⟨k, hk⟩ := exists_nat_gt (-(phiG G z.1).toReal)
      refine mem_iUnion.2 ⟨k, hz, ?_⟩
      rw [← EReal.coe_toReal (phiG_ne_top hG.nonempty z.1) hnbot, ← EReal.coe_neg,
        EReal.coe_le_coe_iff]
      linarith
  have hbad_null : γ {z : R4 | phiG G z.1 < L z} = 0 :=
    measure_mono_null hbad_sub
      (measure_union_null (measure_iUnion_null hS_fin_null) (measure_iUnion_null hS_bot_null))
  exact (ae_iff.2 (by simpa only [not_le] using hbad_null)).mono fun z hz ↦ ⟨hz, phiG_nonpos hG z.1⟩

end Lemma7

/-! ### 2. Lemma 8: Duality Attainment and Support Structure (`lem:8`) -/

section Lemma8

/-- **Lemma 8 (`\label{lem:8}`)**: if `∫ c(x,y) dγ ≤ ∫ φ_G(y) dν`, then equality holds,
`γ` is optimal, `supp μ ⊆ G`, and `c(x,y) = φ_G(y)` (with `x ∈ Arg_G(y)`) for every
`(x,y) ∈ supp γ`. -/
theorem lemma_8 {ν : Measure (ℝ × ℝ)} {γ : Measure ((ℝ × ℝ) × (ℝ × ℝ))}
    (hγ : γ ∈ Gamma ν) {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    (hle : ((∫ z, cost z.1 z.2 ∂γ : ℝ) : EReal) ≤ negERealIntegral ν (phiG G)) :
    ((∫ z, cost z.1 z.2 ∂γ : ℝ) : EReal) = negERealIntegral ν (phiG G) ∧
      IsOptimalPlan ν γ ∧
      γ.fst.support ⊆ G ∧
      ∀ z ∈ γ.support, (cost z.1 z.2 : EReal) = phiG G z.2 ∧ z.1 ∈ ArgG G z.2 := by
  have heq_int : ((∫ z, cost z.1 z.2 ∂γ : ℝ) : EReal) = negERealIntegral ν (phiG G) :=
    le_antisymm hle (lemma_7 hγ hG)
  have hopt : IsOptimalPlan ν γ := (isOptimalPlan_def ν γ).2 ⟨hγ, fun ζ hζ ↦ by
    have h7 := lemma_7 hζ hG
    rwa [← heq_int, EReal.coe_le_coe_iff] at h7⟩
  have hγm := (mem_Gamma_iff.1 hγ).1
  have _ := hγm.isProbabilityMeasure; have _ := isProb_fst_of_gamma hγ
  have _ := isProb_snd_of_gamma hγ
  have hphi_nbot : negERealIntegral ν (phiG G) ≠ ⊥ := by
    rw [← heq_int]; exact EReal.coe_ne_bot _
  have hfst_zero : negERealIntegral γ.fst (phiG G) = 0 := by
    have h7 := lemma_7_integral hγ hG
    have hsub0 : negERealIntegral ν (phiG G) - ((∫ z, cost z.1 z.2 ∂γ : ℝ) : EReal) = 0 := by
      rw [← heq_int, ← EReal.coe_sub, sub_self, EReal.coe_zero]
    rw [hsub0] at h7
    exact le_antisymm h7.2 h7.1
  have hae_fst_G : ∀ᵐ x ∂γ.fst, x ∈ G := by
    rw [negERealIntegral_def, ← neg_zero, neg_inj, EReal.coe_ennreal_eq_zero] at hfst_zero
    have hae0 := (lintegral_eq_zero_iff (measurable_phiG G).neg.ereal_toENNReal).1 hfst_zero
    filter_upwards [hae0] with x hx
    change (-phiG G x).toENNReal = 0 at hx
    rw [← phiG_eq_zero_iff hG]
    by_contra hnz
    have hlt : (0 : EReal) < -phiG G x :=
      EReal.neg_pos.2 (lt_of_le_of_ne (phiG_nonpos hG x) hnz)
    rcases eq_or_ne (phiG G x) ⊥ with hbot | hnbot
    · simp [hbot] at hx
    · rw [← coe_neg_toReal_ereal_toENNReal hnbot (phiG_ne_top hG.nonempty x)] at hx
      have hpos_r : 0 < -(phiG G x).toReal := by
        rw [← EReal.coe_lt_coe_iff, EReal.coe_zero, EReal.coe_neg,
          EReal.coe_toReal (phiG_ne_top hG.nonempty x) hnbot]
        exact hlt
      exact (ENNReal.ofReal_pos.2 hpos_r).ne' hx
  have hsupp_fst : γ.fst.support ⊆ G := support_subset_of_ae hG.isClosed hae_fst_G
  have hae_eq : ∀ᵐ z ∂γ, (cost z.1 z.2 : EReal) = phiG G z.2 := by
    obtain ⟨hae_ν, hint_ν, heq_ν⟩ := negERealIntegral_ne_bot_props hG hphi_nbot
    have hmp_snd : MeasurePreserving Prod.snd γ ν := ⟨measurable_snd, (mem_Gamma_iff.1 hγ).2⟩
    have hae_2 : ∀ᵐ z ∂γ, phiG G z.2 ≠ ⊥ := hmp_snd.quasiMeasurePreserving.ae hae_ν
    have hle_ae : (fun z : R4 ↦ (phiG G z.2).toReal) ≤ᵐ[γ] fun z ↦ cost z.1 z.2 := by
      filter_upwards [hae_2, ae_mem_support γ] with z hnb hzsupp
      have hc := phiG_le_cost (y := z.2) (hsupp_fst (fst_mem_support_of_mem_support hzsupp))
      rwa [← EReal.coe_toReal (phiG_ne_top hG.nonempty z.2) hnb, EReal.coe_le_coe_iff] at hc
    have hint_γ2 : Integrable (fun z : R4 ↦ (phiG G z.2).toReal) γ :=
      hmp_snd.integrable_comp_of_integrable hint_ν
    have hint_eq_r : ∫ z, (phiG G z.2).toReal ∂γ = ∫ z, cost z.1 z.2 ∂γ := by
      rw [measurePreserving_integral_comp hmp_snd hint_ν.aestronglyMeasurable]
      rw [← heq_int, EReal.coe_eq_coe_iff] at heq_ν; exact heq_ν
    have hae_diff : ∀ᵐ z ∂γ, cost z.1 z.2 - (phiG G z.2).toReal = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (hle_ae.mono fun _ h ↦ sub_nonneg.2 h)
        (hγm.integrable_cost.sub hint_γ2)).1
        (by rw [integral_sub hγm.integrable_cost hint_γ2, hint_eq_r, sub_self])
    filter_upwards [hae_2, hae_diff] with z hnb hd
    rw [sub_eq_zero.1 hd, EReal.coe_toReal (phiG_ne_top hG.nonempty z.2) hnb]
  refine ⟨heq_int, hopt, hsupp_fst, fun z hz ↦ ?_⟩
  have hz1G : z.1 ∈ G := hsupp_fst (fst_mem_support_of_mem_support hz)
  have hge : phiG G z.2 ≤ (cost z.1 z.2 : EReal) := phiG_le_cost hz1G
  have hle_z : (cost z.1 z.2 : EReal) ≤ phiG G z.2 := by
    by_contra hlt; rw [not_le] at hlt
    obtain ⟨a, ha1, ha2⟩ := exists_between hlt
    let S : Set R4 := {w | (cost w.1 w.2 : EReal) = phiG G w.2}
    have hS_null : γ Sᶜ = 0 := ae_iff.1 hae_eq
    have hnhds_phi : ∀ᶠ w in 𝓝 z, phiG G w.2 < a :=
      continuous_snd.continuousAt.tendsto.eventually (upperSemicontinuous_phiG G z.2 a ha1)
    have hnhds_cost : ∀ᶠ w in 𝓝 z, a < (cost w.1 w.2 : EReal) :=
      (continuous_coe_real_ereal.comp continuous_cost).continuousAt.tendsto.eventually
        (isOpen_Ioi.mem_nhds ha2)
    obtain ⟨U, hU_sub, hU_open, hzU⟩ := mem_nhds_iff.1 (hnhds_phi.and hnhds_cost)
    have hpos : 0 < γ U := (Measure.mem_support_iff_forall z).1 hz U (hU_open.mem_nhds hzU)
    have hex : ∃ w ∈ U, w ∈ S := by
      by_contra hno; push Not at hno
      exact hpos.ne' (measure_mono_null (fun w hw ↦ hno w hw) hS_null)
    obtain ⟨w, hwU, hwS⟩ := hex
    have hwa : phiG G w.2 < a ∧ a < (cost w.1 w.2 : EReal) := hU_sub hwU
    change (cost w.1 w.2 : EReal) = phiG G w.2 at hwS
    rw [← hwS] at hwa; exact lt_irrefl _ (hwa.2.trans hwa.1)
  have heq_z : (cost z.1 z.2 : EReal) = phiG G z.2 := le_antisymm hle_z hge
  exact ⟨heq_z, mem_ArgG_iff.2 ⟨hz1G, heq_z.symm⟩⟩

end Lemma8

/-! ### 3. Theorem 1: Existence, Equivalence, and Support Structure (`th:1`) -/

section Theorem1

private theorem lemma_8_of_ae_cost_le_phiG {ν : Measure R2} {γ : Measure R4}
    (hγ : γ ∈ Gamma ν) {G : Set R2} (hG : IsMaximalMonotoneSet G)
    (hle : ∀ᵐ z ∂γ, (cost z.1 z.2 : EReal) ≤ phiG G z.2) :
    ((∫ z, cost z.1 z.2 ∂γ : ℝ) : EReal) = negERealIntegral ν (phiG G) ∧
      IsOptimalPlan ν γ ∧
      γ.fst.support ⊆ G ∧
      ∀ z ∈ γ.support, (cost z.1 z.2 : EReal) = phiG G z.2 ∧ z.1 ∈ ArgG G z.2 := by
  have hγm := (mem_Gamma_iff.1 hγ).1
  have _ := hγm.isProbabilityMeasure; have _ := isProb_snd_of_gamma hγ
  have hmp_snd : MeasurePreserving Prod.snd γ ν := ⟨measurable_snd, (mem_Gamma_iff.1 hγ).2⟩
  have hIfin : ∫⁻ y, (-phiG G y).toENNReal ∂ν ≠ ⊤ := by
    have hmeas : Measurable (fun y : R2 ↦ (-phiG G y).toENNReal) :=
      (measurable_phiG G).neg.ereal_toENNReal
    rw [← hmp_snd.lintegral_comp hmeas]
    have hle_enn : (fun z : R4 ↦ (-phiG G z.2).toENNReal) ≤ᵐ[γ]
        fun z ↦ ENNReal.ofReal |cost z.1 z.2| := hle.mono fun z hz ↦ by
      have hneg : -phiG G z.2 ≤ ((-cost z.1 z.2 : ℝ) : EReal) := by
        rw [EReal.coe_neg]; exact EReal.neg_le_neg_iff.2 hz
      refine (EReal.toENNReal_le_toENNReal hneg).trans ?_
      rcases le_or_gt 0 (-cost z.1 z.2) with h0 | h0
      · rw [EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]
        exact ENNReal.ofReal_le_ofReal (neg_le_abs _)
      · rw [EReal.toENNReal_of_nonpos (EReal.coe_nonpos.2 h0.le)]; exact bot_le
    exact ne_top_of_le_ne_top (lt_top_iff_ne_top.1 hγm.integrable_cost.hasFiniteIntegral)
      ((lintegral_mono_ae hle_enn).trans
        (lintegral_mono fun z ↦ by rw [Real.eNorm_eq_ofReal_abs]))
  have hphi_nbot : negERealIntegral ν (phiG G) ≠ ⊥ := by
    rw [negERealIntegral_def, ne_eq, EReal.neg_eq_bot_iff, EReal.coe_ennreal_eq_top_iff]
    exact hIfin
  obtain ⟨hae_ν, hint_ν, heq_ν⟩ := negERealIntegral_ne_bot_props hG hphi_nbot
  have hae_2 : ∀ᵐ z ∂γ, phiG G z.2 ≠ ⊥ := hmp_snd.quasiMeasurePreserving.ae hae_ν
  have hint_le : ∫ z, cost z.1 z.2 ∂γ ≤ ∫ y, (phiG G y).toReal ∂ν := by
    rw [← measurePreserving_integral_comp hmp_snd hint_ν.aestronglyMeasurable]
    refine integral_mono_ae hγm.integrable_cost
      (hmp_snd.integrable_comp_of_integrable hint_ν) ?_
    filter_upwards [hle, hae_2] with z hz hnb
    rwa [← EReal.coe_toReal (phiG_ne_top hG.nonempty z.2) hnb, EReal.coe_le_coe_iff] at hz
  exact lemma_8 hγ hG ((EReal.coe_le_coe_iff.2 hint_le).trans_eq heq_ν)

/-- **Theorem 1 (existence, `\label{th:1}`)**: an optimal backward martingale transport plan
exists for every `ν ∈ 𝒫₂(ℝ²)`. -/
theorem theorem_1_exists (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    (hν : TauCeti.HasFiniteMoment 2 ν) : ∃ γ, IsOptimalPlan ν γ :=
  lemma_2_exists_optimalPlan ν hν

/-- **Theorem 1 (three-way equivalence, `\label{th:1}`)**: for `γ ∈ Γ(ν)`, optimality, the
four-point hyperbolic non-crossing inequality on `supp γ`, and dominance by `φ_G` for some
maximal monotone `G ∈ 𝔐` are equivalent. -/
theorem theorem_1_equiv {ν : Measure (ℝ × ℝ)} {γ : Measure ((ℝ × ℝ) × (ℝ × ℝ))}
    (hγ : γ ∈ Gamma ν) :
    [IsOptimalPlan ν γ,
      ∀ z₀ ∈ γ.support, ∀ z₁ ∈ γ.support, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (1 - t) * cost z₀.1 z₀.2 + t * cost z₁.1 z₁.2 ≤ t * (1 - t) * cost z₀.2 z₁.2,
      ∃ G : Set (ℝ × ℝ), IsMaximalMonotoneSet G ∧
        ∀ z ∈ γ.support, (cost z.1 z.2 : EReal) ≤ phiG G z.2].TFAE := by
  tfae_have 1 → 2 := fun hopt z₀ hz₀ z₁ hz₁ t ht ↦ lemma_4 hopt hz₀ hz₁ ht
  tfae_have 2 ↔ 3 := lemma_6 γ.support
  tfae_have 3 → 1 := fun ⟨G, hG, hle⟩ ↦
    (lemma_8_of_ae_cost_le_phiG hγ hG ((ae_mem_support γ).mono hle)).2.1
  tfae_finish

/-- **Theorem 1 (moreover, `\label{th:1}`)**: if `G ∈ 𝔐` satisfies `c(x, y) ≤ φ_G(y)` on
`supp γ`, then `supp (γ.fst) ⊆ G` and `c(x, y) = φ_G(y)` (so `x ∈ Arg_G(y)`) for every
`(x, y) ∈ supp γ`. -/
theorem theorem_1_moreover {ν : Measure (ℝ × ℝ)} {γ : Measure ((ℝ × ℝ) × (ℝ × ℝ))}
    (hγ : γ ∈ Gamma ν) {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    (hle : ∀ z ∈ γ.support, (cost z.1 z.2 : EReal) ≤ phiG G z.2) :
    γ.fst.support ⊆ G ∧
      ∀ z ∈ γ.support, (cost z.1 z.2 : EReal) = phiG G z.2 ∧ z.1 ∈ ArgG G z.2 :=
  (lemma_8_of_ae_cost_le_phiG hγ hG ((ae_mem_support γ).mono hle)).2.2

end Theorem1

/-! ### 4. Corollary 1, Remark 2, Corollary 2 (`cor:1`, `rem:2`, `cor:2`) -/

section CorollariesAndRemark2

private theorem monotone_pair_le {G : Set R2} (hG : IsMonotoneSet G)
    {a b : R2} (ha : a ∈ G) (hb : b ∈ G) : a ≤ b ∨ b ≤ a := by
  have hc := (isMonotoneSet_def G).1 hG a ha b hb
  rw [cost_apply] at hc
  rcases le_or_gt a.1 b.1 with h1 | h1 <;> rcases le_or_gt a.2 b.2 with h2 | h2
  · exact Or.inl ⟨h1, h2⟩
  · rcases eq_or_lt_of_le h1 with heq | hlt
    · exact Or.inr ⟨heq.ge, h2.le⟩
    · exfalso; nlinarith
  · rcases eq_or_lt_of_le h2 with heq | hlt
    · exact Or.inr ⟨h1.le, heq.ge⟩
    · exfalso; nlinarith
  · exact Or.inr ⟨h1.le, h2.le⟩

private theorem integral_sub_sq_eq {ρ : Measure R2}
    (h1 : MemLp (fun x : R2 ↦ x.1) 2 ρ) (h2 : MemLp (fun x : R2 ↦ x.2) 2 ρ) :
    ∫ x, (x.1 - x.2) ^ 2 ∂ρ = ∫ x, x.1 ^ 2 ∂ρ + ∫ x, x.2 ^ 2 ∂ρ - 2 * ∫ x, x.1 * x.2 ∂ρ := by
  have h1_sq : Integrable (fun x : R2 ↦ x.1 ^ 2) ρ := h1.integrable_sq
  have h2_sq : Integrable (fun x : R2 ↦ x.2 ^ 2) ρ := h2.integrable_sq
  have h12_sum : Integrable (fun x : R2 ↦ x.1 ^ 2 + x.2 ^ 2) ρ := h1_sq.add h2_sq
  have h12 : Integrable (fun x : R2 ↦ 2 * (x.1 * x.2)) ρ := (h1.integrable_mul h2).const_mul 2
  have h_id : (fun x : R2 ↦ (x.1 - x.2) ^ 2) =
      fun x ↦ (x.1 ^ 2 + x.2 ^ 2) - 2 * (x.1 * x.2) := by ext x; ring
  rw [h_id, integral_sub h12_sum h12, integral_add h1_sq h2_sq, integral_const_mul]

private theorem integrable_fst_sub_snd_sq {ρ : Measure R2}
    (h1 : MemLp (fun x : R2 ↦ x.1) 2 ρ) (h2 : MemLp (fun x : R2 ↦ x.2) 2 ρ) :
    Integrable (fun x : R2 ↦ (x.1 - x.2) ^ 2) ρ := by
  have hi : Integrable (fun x : R2 ↦ ‖x.1 - x.2‖ ^ 2) ρ :=
    (memLp_two_iff_integrable_sq_norm (h1.sub h2).aestronglyMeasurable).1 (h1.sub h2)
  exact Integrable.congr hi (.of_forall fun x ↦ by dsimp only; rw [Real.norm_eq_abs, sq_abs])

/-- **Corollary 1 (`\label{cor:1}`)**: if `γ` is an optimal martingale plan for `ν`, then its
`x`-marginal `μ = γ.fst` is the co-monotone quantile coupling of its coordinate marginals
`μ₁, μ₂`, maximizes `∫ x₁ x₂ dπ` over `Π(μ₁, μ₂)`, and attains the Wasserstein `2`-distance
`W_2(μ₁, μ₂) = (∫ |x₁ - x₂|^2 dμ)^{1/2}`. -/
theorem corollary_1 {ν : Measure (ℝ × ℝ)} {γ : Measure ((ℝ × ℝ) × (ℝ × ℝ))}
    (hopt : IsOptimalPlan ν γ) :
    let μ := γ.fst
    let μ₁ := μ.map Prod.fst
    let μ₂ := μ.map Prod.snd
    μ = μ₁.quantileCoupling μ₂ ∧
      TauCeti.IsOptimalCoupling (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ 2) μ μ₁ μ₂ ∧
      (∀ π : Measure (ℝ × ℝ), TauCeti.IsCoupling π μ₁ μ₂ →
        ∫ x, x.1 * x.2 ∂π ≤ ∫ x, x.1 * x.2 ∂μ) ∧
      TauCeti.wassersteinEDist 2 μ₁ μ₂ = eLpNorm (fun x : ℝ × ℝ ↦ edist x.1 x.2) 2 μ ∧
      TauCeti.wassersteinEDist 2 μ₁ μ₂ =
        ENNReal.ofReal (Real.sqrt (∫ x, (x.1 - x.2) ^ 2 ∂μ)) := by
  dsimp only
  obtain ⟨hγ, _⟩ := (isOptimalPlan_def ν γ).1 hopt
  have _ := (mem_Gamma_iff.1 hγ).1.isProbabilityMeasure
  have _ := isProb_fst_of_gamma hγ
  have _ : IsProbabilityMeasure (γ.fst.map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  have _ : IsProbabilityMeasure (γ.fst.map Prod.snd) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
  obtain ⟨G, hG, hle⟩ := ((theorem_1_equiv hγ).out 1 3).1 hopt
  obtain ⟨hsupp, _⟩ := theorem_1_moreover hγ hG hle
  have hchain : IsChain (· ≤ ·) G :=
    fun a ha b hb _ ↦ monotone_pair_le ((isMaximalMonotoneSet_def G).1 hG).1 ha hb
  have hGc : γ.fst Gᶜ = 0 := le_antisymm ((measure_mono (Set.compl_subset_compl.2 hsupp)).trans_eq
    Measure.measure_compl_support) bot_le
  have hμ_coup : TauCeti.IsCoupling γ.fst (γ.fst.map Prod.fst) (γ.fst.map Prod.snd) := ⟨rfl, rfl⟩
  have hq : γ.fst = (γ.fst.map Prod.fst).quantileCoupling (γ.fst.map Prod.snd) :=
    Measure.eq_quantileCoupling_of_isChain hμ_coup hchain hGc
  have hopt_sq_conv := Measure.isOptimalCoupling_quantileCoupling_of_convex
    (γ.fst.map Prod.fst) (γ.fst.map Prod.snd) (h := fun t : ℝ ↦ t ^ 2)
    (convexOn_pow 2) (by norm_num) fun _ _ ↦ sq_nonneg _
  have hcost_eq : (fun z : ℝ × ℝ ↦ ENNReal.ofReal (|z.1 - z.2| ^ 2)) =
      fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ 2 := by
    ext z; rw [ENNReal.ofReal_pow (abs_nonneg _), ← Real.dist_eq, edist_dist]
  rw [← hq, hcost_eq] at hopt_sq_conv
  have hμ_mom := hasFiniteMoment_fst_of_gamma hγ
  have h1_mom : TauCeti.HasFiniteMoment 2 (γ.fst.map Prod.fst) :=
    hasFiniteMoment_of_memLp_id ((memLp_map_measure_iff measurable_id.aestronglyMeasurable
      measurable_fst.aemeasurable).2
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp_memLp' hμ_mom.memLp_id))
  have h2_mom : TauCeti.HasFiniteMoment 2 (γ.fst.map Prod.snd) :=
    hasFiniteMoment_of_memLp_id ((memLp_map_measure_iff measurable_id.aestronglyMeasurable
      measurable_snd.aemeasurable).2
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp_memLp' hμ_mom.memLp_id))
  have hl_eq : ∀ (ρ : Measure R2), Integrable (fun x : R2 ↦ (x.1 - x.2) ^ 2) ρ →
      ∫⁻ x, edist x.1 x.2 ^ 2 ∂ρ = ENNReal.ofReal (∫ x, (x.1 - x.2) ^ 2 ∂ρ) := fun ρ hρ ↦ by
    have hρ' : Integrable (fun z : R2 ↦ ‖z.1 - z.2‖ ^ 2) ρ := by
      simpa only [Real.norm_eq_abs, sq_abs] using hρ
    simpa only [Real.norm_eq_abs, sq_abs] using TauCeti.lintegral_edist_sq_eq_ofReal_integral hρ'
  have hμ1 : MemLp (fun x : R2 ↦ x.1) 2 γ.fst :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp_memLp' hμ_mom.memLp_id
  have hμ2 : MemLp (fun x : R2 ↦ x.2) 2 γ.fst :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp_memLp' hμ_mom.memLp_id
  have hmax : ∀ π : Measure R2, TauCeti.IsCoupling π (γ.fst.map Prod.fst)
      (γ.fst.map Prod.snd) → ∫ x, x.1 * x.2 ∂π ≤ ∫ x, x.1 * x.2 ∂γ.fst := fun π hπ ↦ by
    have _ := hπ.isProbabilityMeasure
    have hπ1 : MemLp (fun x : R2 ↦ x.1) 2 π :=
      h1_mom.memLp_id.comp_measurePreserving hπ.measurePreserving_fst
    have hπ2 : MemLp (fun x : R2 ↦ x.2) 2 π :=
      h2_mom.memLp_id.comp_measurePreserving hπ.measurePreserving_snd
    have hle_lint := hopt_sq_conv.lintegral_le hπ
    rw [hl_eq γ.fst (integrable_fst_sub_snd_sq hμ1 hμ2),
      hl_eq π (integrable_fst_sub_snd_sq hπ1 hπ2),
      ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _),
      integral_sub_sq_eq hπ1 hπ2, integral_sub_sq_eq hμ1 hμ2,
      hπ.integral_comp_fst (f := fun t : ℝ ↦ t ^ 2) (by fun_prop),
      hμ_coup.integral_comp_fst (f := fun t : ℝ ↦ t ^ 2) (by fun_prop),
      hπ.integral_comp_snd (f := fun t : ℝ ↦ t ^ 2) (by fun_prop),
      hμ_coup.integral_comp_snd (f := fun t : ℝ ↦ t ^ 2) (by fun_prop)] at hle_lint
    linarith
  have hw2_norm : TauCeti.wassersteinEDist 2 (γ.fst.map Prod.fst) (γ.fst.map Prod.snd) =
      eLpNorm (fun x : ℝ × ℝ ↦ edist x.1 x.2) 2 γ.fst := by
    have hopt_rpow : TauCeti.IsOptimalCoupling (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ (2 : ℝ≥0∞).toReal)
        γ.fst (γ.fst.map Prod.fst) (γ.fst.map Prod.snd) := by
      simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two] using hopt_sq_conv
    exact ((TauCeti.isOptimalCoupling_edist_rpow_iff measurable_edist two_ne_zero
      ENNReal.ofNat_ne_top).1 hopt_rpow).2.symm
  have hw2_sqrt : TauCeti.wassersteinEDist 2 (γ.fst.map Prod.fst) (γ.fst.map Prod.snd) =
      ENNReal.ofReal (Real.sqrt (∫ x, (x.1 - x.2) ^ 2 ∂γ.fst)) := by
    have hμ_sq := integrable_fst_sub_snd_sq hμ1 hμ2
    have hpow2 : eLpNorm (fun x : R2 ↦ edist x.1 x.2) 2 γ.fst ^ (2 : ℝ) =
        ENNReal.ofReal (∫ x, (x.1 - x.2) ^ 2 ∂γ.fst) := by
      have hp : eLpNorm (fun x : R2 ↦ edist x.1 x.2) 2 γ.fst ^ (2 : ℝ) =
          ∫⁻ x, edist x.1 x.2 ^ 2 ∂γ.fst := by
        simpa only [NNReal.coe_ofNat, eNorm_eq_self, ENNReal.rpow_two, ENNReal.coe_ofNat] using
          eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) two_ne_zero
            measurable_edist.aestronglyMeasurable (μ := γ.fst)
      exact hp.trans (hl_eq γ.fst hμ_sq)
    have hinv : eLpNorm (fun x : R2 ↦ edist x.1 x.2) 2 γ.fst =
        (eLpNorm (fun x : R2 ↦ edist x.1 x.2) 2 γ.fst ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
      rw [← ENNReal.rpow_mul, mul_one_div_cancel (by norm_num), ENNReal.rpow_one]
    rw [hw2_norm, hinv, hpow2, ENNReal.ofReal_rpow_of_nonneg
      (integral_nonneg fun _ ↦ sq_nonneg _) (by norm_num), ← Real.sqrt_eq_rpow]
  exact ⟨hq, hopt_sq_conv, hmax, hw2_norm, hw2_sqrt⟩

/-- **Remark 2 (`\label{rem:2}`)**: when `supp μ ⊆ G` for a maximal monotone set `G` and the
first marginal `μ₁` of `μ` is atomless (`NullSingletonClass`),
`f(x₁) = inf {x₂ | (x₁, x₂) ∈ G}` is monotone on `P₁`, finite `μ₁`-a.e., and pushes `μ₁` forward
to `μ` via `t ↦ (t, (f t).toReal)`. -/
theorem remark_2 {ν : Measure (ℝ × ℝ)} {γ : Measure ((ℝ × ℝ) × (ℝ × ℝ))}
    (hγ : γ ∈ Gamma ν) {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    (hsupp : γ.fst.support ⊆ G) [NullSingletonClass (γ.fst.map Prod.fst)] :
    let μ := γ.fst
    let μ₁ := μ.map Prod.fst
    let f : ℝ → EReal := fun x₁ ↦ ⨅ (x₂ : ℝ) (_ : (x₁, x₂) ∈ G), (x₂ : EReal)
    MonotoneOn f (proj1 G) ∧
      (∀ᵐ t ∂μ₁, f t ≠ ⊥ ∧ f t ≠ ⊤) ∧
      μ = μ₁.map (fun t ↦ (t, (f t).toReal)) ∧
      ∀ s : Set (ℝ × ℝ), MeasurableSet s → μ s = μ₁ {t | (t, (f t).toReal) ∈ s} := by
  dsimp only
  have _ := (mem_Gamma_iff.1 hγ).1.isProbabilityMeasure
  have hG_mono : IsMonotoneSet G := ((isMaximalMonotoneSet_def G).1 hG).1
  let μ := γ.fst; let μ₁ := μ.map Prod.fst
  let f : ℝ → EReal := fun x₁ ↦ ⨅ (x₂ : ℝ) (_ : (x₁, x₂) ∈ G), (x₂ : EReal)
  have hf_mono : MonotoneOn f (proj1 G) := fun s hs t _ hst ↦ by
    rcases eq_or_lt_of_le hst with rfl | hlt
    · exact le_rfl
    obtain ⟨a, ha⟩ := mem_proj1_iff.1 hs
    refine le_trans (iInf₂_le a ha) (le_iInf₂ fun b hb ↦ EReal.coe_le_coe_iff.2 ?_)
    have hc := (isMonotoneSet_def G).1 hG_mono (s, a) ha (t, b) hb
    rw [cost_apply] at hc; nlinarith
  have hf_meas : Measurable f := by
    refine measurable_of_Iic fun c ↦ ?_
    have hord : ({t : ℝ | f t ≤ c}).OrdConnected := by
      rcases eq_or_lt_of_le (le_top : c ≤ ⊤) with rfl | hc_top
      · simp [ordConnected_univ]
      refine ⟨fun u hu v hv w hw ↦ ?_⟩
      have hP : ∀ z, f z ≤ c → z ∈ proj1 G := fun z hz ↦ by
        by_contra hzn
        have htop : f z = ⊤ := iInf_eq_top.2 fun x₂ ↦ iInf_eq_top.2 fun hx₂ ↦
          False.elim (hzn (mem_proj1_iff.2 ⟨x₂, hx₂⟩))
        have hle : f z ≤ c := hz
        rw [htop] at hle; exact hc_top.not_ge hle
      exact (hf_mono ((ordConnected_proj1 hG).out (hP u hu) (hP v hv) hw) (hP v hv) hw.2).trans hv
    exact hord.measurableSet
  have hae_G : ∀ᵐ x ∂μ, x ∈ G := (ae_mem_support μ).mono fun _ hx ↦ hsupp hx
  have hae_proj1 : ∀ᵐ t ∂μ₁, t ∈ proj1 G := by
    change μ₁ (proj1 G)ᶜ = 0
    rw [Measure.map_apply measurable_fst (ordConnected_proj1 hG).measurableSet.compl]
    exact measure_mono_null (show Prod.fst ⁻¹' (proj1 G)ᶜ ⊆ {x | ¬ x ∈ G} from
      fun _ hx hmem ↦ hx (fst_mem_proj1 hmem)) (ae_iff.1 hae_G)
  have hae_nTVert : ∀ᵐ t ∂μ₁, t ∉ TVert G := by
    rw [ae_iff, show {a : ℝ | ¬ a ∉ TVert G} = TVert G by ext; simp]
    exact (countable_TVert hG_mono).measure_zero μ₁
  have hsingleton : ∀ t ∈ proj1 G, t ∉ TVert G → ∃ x₂ : ℝ, (t, x₂) ∈ G ∧ f t = (x₂ : EReal) :=
    fun t ht hnTV ↦ by
      obtain ⟨x₂, hx₂⟩ := mem_proj1_iff.1 ht
      have hsub : (EVert G t).Subsingleton :=
        Set.not_nontrivial_iff.1 (by simpa [mem_TVert_iff] using hnTV)
      refine ⟨x₂, hx₂, le_antisymm (iInf₂_le x₂ hx₂) (le_iInf₂ fun y₂ hy₂ ↦ ?_)⟩
      have heq := Prod.ext_iff.1 (hsub (mem_EVert_iff.2 ⟨hy₂, rfl⟩) (mem_EVert_iff.2 ⟨hx₂, rfl⟩))
      have hyx : y₂ = x₂ := heq.2; rw [hyx]
  have hae_fin : ∀ᵐ t ∂μ₁, f t ≠ ⊥ ∧ f t ≠ ⊤ := by
    filter_upwards [hae_proj1, hae_nTVert] with t ht hnTV
    obtain ⟨x₂, _, heq⟩ := hsingleton t ht hnTV
    rw [heq]; exact ⟨EReal.coe_ne_bot x₂, EReal.coe_ne_top x₂⟩
  have hae_μ_nTVert : ∀ᵐ x ∂μ, x.1 ∉ TVert G := by
    have hnull : μ (Prod.fst ⁻¹' TVert G) = 0 := by
      rw [← Measure.map_apply measurable_fst (countable_TVert hG_mono).measurableSet]
      exact (countable_TVert hG_mono).measure_zero μ₁
    rwa [ae_iff, show {x : R2 | ¬ x.1 ∉ TVert G} = Prod.fst ⁻¹' TVert G by ext; simp]
  have hae_eq_map : (fun x : R2 ↦ (x.1, (f x.1).toReal)) =ᵐ[μ] id := by
    filter_upwards [hae_G, hae_μ_nTVert] with x hxG hnTV
    obtain ⟨x₂, hx₂, heq⟩ := hsingleton x.1 (fst_mem_proj1 hxG) hnTV
    have hsub : (EVert G x.1).Subsingleton :=
      Set.not_nontrivial_iff.1 (by simpa [mem_TVert_iff] using hnTV)
    have h2 := hsub (mem_EVert_iff.2 ⟨hx₂, rfl⟩) (mem_EVert_iff.2 ⟨hxG, rfl⟩)
    ext
    · rfl
    · rw [heq, EReal.toReal_coe]; exact congrArg Prod.snd h2
  have hm : Measurable (fun t : ℝ ↦ (t, (f t).toReal)) :=
    measurable_id.prodMk hf_meas.ereal_toReal
  have hmap_eq : μ = μ₁.map (fun t ↦ (t, (f t).toReal)) := by
    rw [Measure.map_map hm measurable_fst]
    change μ = μ.map (fun x : R2 ↦ (x.1, (f x.1).toReal))
    rw [Measure.map_congr hae_eq_map, Measure.map_id]
  refine ⟨hf_mono, hae_fin, hmap_eq, fun s hs ↦ ?_⟩
  change μ s = μ₁ {t | (t, (f t).toReal) ∈ s}
  rw [hmap_eq, Measure.map_apply hm hs]; rfl

/-- **Corollary 2 (`\label{cor:2}`)**: an optimal backward martingale plan `γ` is also an
optimal transport plan for `c` in the classical problem `Π(γ.fst, ν)`. -/
theorem corollary_2 {ν : Measure (ℝ × ℝ)} {γ : Measure ((ℝ × ℝ) × (ℝ × ℝ))}
    (hopt : IsOptimalPlan ν γ) {π : Measure ((ℝ × ℝ) × (ℝ × ℝ))}
    (hπ : TauCeti.IsCoupling π γ.fst ν) :
    ∫ z, cost z.1 z.2 ∂γ ≤ ∫ z, cost z.1 z.2 ∂π := by
  obtain ⟨hγ, _⟩ := (isOptimalPlan_def ν γ).1 hopt
  have hγm := (mem_Gamma_iff.1 hγ).1
  have _ := hγm.isProbabilityMeasure; have _ := isProb_fst_of_gamma hγ
  have _ := isProb_snd_of_gamma hγ; have _ := hπ.isProbabilityMeasure
  have hπ_fst : MemLp (Prod.fst : R4 → R2) 2 π :=
    (hasFiniteMoment_fst_of_gamma hγ).memLp_id.comp_measurePreserving hπ.measurePreserving_fst
  have hπ_snd : MemLp (Prod.snd : R4 → R2) 2 π :=
    (hasFiniteMoment_snd_of_gamma hγ).memLp_id.comp_measurePreserving hπ.measurePreserving_snd
  have hπ_mom : TauCeti.HasFiniteMoment 2 π := hasFiniteMoment_of_memLp_id <|
    (hπ_fst.norm.add hπ_snd.norm).mono' continuous_id.aestronglyMeasurable
      (ae_of_all π fun z ↦ by
        dsimp only [Pi.add_apply, id]; rw [Prod.norm_def]
        exact max_le (le_add_of_nonneg_right (norm_nonneg _))
          (le_add_of_nonneg_left (norm_nonneg _)))
  have hπ_cost_int : Integrable (fun z : R4 ↦ cost z.1 z.2) π :=
    integrable_of_quadratic_growth hπ_mom continuous_cost.aestronglyMeasurable ⟨4, fun z ↦ by
      have h1 := abs_cost_le_euclidNormSq z.1 z.2
      have h2 := euclidNormSq_le_two_mul_norm_sq z.1
      have h3 := euclidNormSq_le_two_mul_norm_sq z.2
      have h4 : ‖z.1‖ ^ 2 ≤ ‖z‖ ^ 2 := by gcongr; exact Prod.norm_def z ▸ le_max_left _ _
      have h5 : ‖z.2‖ ^ 2 ≤ ‖z‖ ^ 2 := by gcongr; exact Prod.norm_def z ▸ le_max_right _ _
      nlinarith [sq_nonneg ‖z‖]⟩
  obtain ⟨G, hG, hle⟩ := ((theorem_1_equiv hγ).out 1 3).1 hopt
  have h8 := lemma_8_of_ae_cost_le_phiG hγ hG ((ae_mem_support γ).mono hle)
  have hphi_nbot : negERealIntegral ν (phiG G) ≠ ⊥ := by
    rw [← h8.1]; exact EReal.coe_ne_bot _
  obtain ⟨hae_ν, hint_ν, heq_ν⟩ := negERealIntegral_ne_bot_props hG hphi_nbot
  have hγ_eq_ν : ∫ z, cost z.1 z.2 ∂γ = ∫ y, (phiG G y).toReal ∂ν := by
    rw [← EReal.coe_eq_coe_iff, h8.1, heq_ν]
  have hae_π_1 : ∀ᵐ z ∂π, z.1 ∈ G :=
    hπ.measurePreserving_fst.quasiMeasurePreserving.ae
      ((ae_mem_support γ.fst).mono fun _ h ↦ h8.2.2.1 h)
  have hae_π_2 : ∀ᵐ z ∂π, phiG G z.2 ≠ ⊥ :=
    hπ.measurePreserving_snd.quasiMeasurePreserving.ae hae_ν
  have hle_π : (fun z : R4 ↦ (phiG G z.2).toReal) ≤ᵐ[π] fun z ↦ cost z.1 z.2 := by
    filter_upwards [hae_π_1, hae_π_2] with z hz1 hz2
    have hc := cConj_phiG_add_phiG_le_cost hG z.1 z.2
    rw [(cConj_phiG_eq_zero_iff hG).2 hz1, zero_add,
      ← EReal.coe_toReal (phiG_ne_top hG.nonempty z.2) hz2, EReal.coe_le_coe_iff] at hc
    exact hc
  rw [hγ_eq_ν, ← hπ.integral_comp_snd (measurable_phiG G).ereal_toReal.aestronglyMeasurable]
  exact integral_mono_ae (hπ.integrable_comp_snd hint_ν) hπ_cost_int hle_π

end CorollariesAndRemark2

/-! ### 5. Remark 3: Dirac-Mean Trivial Solutions, Disproof, and Sharp `iff` (`rem:3`) -/

section Remark3

/-- **Remark 3 (trivial couplings, `\label{rem:3}`)**: for `m = ∫ y dν`, the product plan
`γ = δ_m × ν` belongs to `Γ(ν)`, while `Π(μ₁, μ₂)` and `Π(μ, ν)` are singletons. -/
theorem remark_3_triv_solutions (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    (hν : TauCeti.HasFiniteMoment 2 ν) :
    let m : ℝ × ℝ := ∫ y, y ∂ν
    let γ : Measure ((ℝ × ℝ) × (ℝ × ℝ)) := (Measure.dirac m).prod ν
    γ ∈ Gamma ν ∧
      (∀ π : Measure (ℝ × ℝ),
        TauCeti.IsCoupling π (γ.fst.map Prod.fst) (γ.fst.map Prod.snd) → π = γ.fst) ∧
      (∀ π : Measure ((ℝ × ℝ) × (ℝ × ℝ)),
        TauCeti.IsCoupling π γ.fst ν → π = γ) := by
  dsimp only
  refine ⟨Gamma_nonempty ν hν, ?_, ?_⟩
  · intro π hπ
    rw [Measure.fst_prod] at hπ ⊢
    rw [Measure.map_dirac' measurable_fst, Measure.map_dirac' measurable_snd] at hπ
    exact hπ.eq_dirac
  · intro π hπ
    rw [Measure.fst_prod] at hπ
    rw [hπ.eq_map_prodMk, Measure.dirac_prod]

/-- **Remark 3 (sharp characterization, `\label{rem:3}`)**: `δ_{∫ y dν} × ν` is optimal iff
`supp ν` is contained in a line through the mean with non-positive or infinite slope:
`∃ a b ≥ 0, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ y ∈ supp ν, a (y₁ - m₁) + b (y₂ - m₂) = 0`. -/
theorem remark_3_iff (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    (hν : TauCeti.HasFiniteMoment 2 ν) :
    let m : ℝ × ℝ := ∫ y, y ∂ν
    IsOptimalPlan ν ((Measure.dirac m).prod ν) ↔
      ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ (a ≠ 0 ∨ b ≠ 0) ∧
        ∀ y ∈ ν.support, a * (y.1 - m.1) + b * (y.2 - m.2) = 0 := by
  dsimp only
  set m : ℝ × ℝ := ∫ y, y ∂ν
  set γ : Measure R4 := (Measure.dirac m).prod ν
  have hγ : γ ∈ Gamma ν := Gamma_nonempty ν hν
  constructor
  · intro hopt
    obtain ⟨G, hG, hle⟩ := ((theorem_1_equiv hγ).out 1 3).1 hopt
    obtain ⟨hsupp_fst, heq_supp⟩ := theorem_1_moreover hγ hG hle
    have hm_G : m ∈ G := hsupp_fst (by rw [Measure.fst_prod]; exact mem_support_dirac m)
    have hmin : ∀ y ∈ ν.support, ∀ x ∈ G, cost m y ≤ cost x y := fun y hy x hx ↦ by
      have hmy : (m, y) ∈ γ.support := mem_prod_support_of_mem (mem_support_dirac m) hy
      have hle_x := phiG_le_cost (y := y) hx
      rw [← (heq_supp (m, y) hmy).1, EReal.coe_le_coe_iff] at hle_x; exact hle_x
    set s₀ : ℝ := m.1 + m.2
    let ε : ℕ → ℝ := fun n ↦ 1 / (n + 1 : ℝ)
    let u₁ : ℕ → ℝ := fun n ↦ mintyLeft G (s₀ + ε n) - m.1
    let u₂ : ℕ → ℝ := fun n ↦ mintyRight G (s₀ + ε n) - m.2
    let a : ℕ → ℝ := fun n ↦ u₂ n / ε n
    let b : ℕ → ℝ := fun n ↦ u₁ n / ε n
    have hε_pos : ∀ n, 0 < ε n := fun n ↦ by dsimp [ε]; positivity
    have hm_minty := hG.mem_iff_minty.1 hm_G
    have hm1 : mintyLeft G s₀ = m.1 := (congrArg Prod.fst hm_minty).symm
    have hm2 : mintyRight G s₀ = m.2 := (congrArg Prod.snd hm_minty).symm
    have hu_nn : ∀ n, 0 ≤ u₁ n ∧ 0 ≤ u₂ n := fun n ↦ by
      have hm := hG.minty_mono (s₁ := s₀) (s₂ := s₀ + ε n) (by linarith [hε_pos n])
      exact ⟨by dsimp [u₁]; linarith, by dsimp [u₂]; linarith⟩
    have hu_sum : ∀ n, u₁ n + u₂ n = ε n := fun n ↦ by
      dsimp [u₁, u₂]; linarith [mintyLeft_add_mintyRight G (s₀ + ε n)]
    have hab_sum : ∀ n, a n + b n = 1 := fun n ↦ by
      dsimp [a, b]; rw [← add_div, add_comm (u₂ n), hu_sum n, div_self (hε_pos n).ne']
    have hb_mem : ∀ n, b n ∈ Set.Icc (0 : ℝ) 1 := fun n ↦
      ⟨div_nonneg (hu_nn n).1 (hε_pos n).le,
        (div_le_one (hε_pos n)).2 (by linarith [(hu_nn n).2, hu_sum n])⟩
    obtain ⟨b₀, hb₀_mem, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq hb_mem
    let a₀ : ℝ := 1 - b₀
    have hφ_a : Tendsto (fun n ↦ a (φ n)) atTop (𝓝 a₀) := by
      rw [show (fun n ↦ a (φ n)) = fun n ↦ 1 - b (φ n) from
        funext fun n ↦ by linarith [hab_sum (φ n)]]
      exact tendsto_const_nhds.sub hφ_lim
    have hε_lim : Tendsto (fun n ↦ ε (φ n)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_mono.tendsto_atTop
    have hineq_n : ∀ n, ∀ y ∈ ν.support, a n * (y.1 - m.1) + b n * (y.2 - m.2) ≤ ε n :=
      fun n y hy ↦ by
        let x := (mintyLeft G (s₀ + ε n), mintyRight G (s₀ + ε n))
        have hmx := hmin y hy x (hG.minty_mem _)
        simp only [cost_apply, show x.1 = m.1 + u₁ n by dsimp [x, u₁]; ring,
          show x.2 = m.2 + u₂ n by dsimp [x, u₂]; ring] at hmx
        have hmul : u₁ n * (y.2 - m.2) + u₂ n * (y.1 - m.1) ≤ u₁ n * u₂ n := by linarith
        have hprod : u₁ n * u₂ n ≤ ε n * ε n := mul_le_mul
          (by linarith [(hu_nn n).2, hu_sum n]) (by linarith [(hu_nn n).1, hu_sum n])
          (hu_nn n).2 (hε_pos n).le
        have hdiv : (u₁ n * (y.2 - m.2) + u₂ n * (y.1 - m.1)) / ε n ≤ ε n :=
          (div_le_iff₀ (hε_pos n)).2 (hmul.trans hprod)
        dsimp [a, b]; linarith [show (u₁ n * (y.2 - m.2) + u₂ n * (y.1 - m.1)) / ε n =
          (u₂ n / ε n) * (y.1 - m.1) + (u₁ n / ε n) * (y.2 - m.2) by ring]
    have hle_zero : ∀ y ∈ ν.support, a₀ * (y.1 - m.1) + b₀ * (y.2 - m.2) ≤ 0 := fun y hy ↦
      le_of_tendsto_of_tendsto' ((hφ_a.mul_const _).add (hφ_lim.mul_const _)) hε_lim
        fun n ↦ hineq_n (φ n) y hy
    let g : R2 → ℝ := fun y ↦ a₀ * (y.1 - m.1) + b₀ * (y.2 - m.2)
    have hint_y : Integrable (fun y : R2 ↦ y) ν := hν.memLp_id.integrable one_le_two
    have hint_y1 : Integrable (fun y : R2 ↦ y.1) ν :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp_memLp' hν.memLp_id).integrable one_le_two
    have hint_y2 : Integrable (fun y : R2 ↦ y.2) ν :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp_memLp' hν.memLp_id).integrable one_le_two
    have hm1_eq : ∫ y, y.1 ∂ν = m.1 := by
      simpa using (ContinuousLinearMap.fst ℝ ℝ ℝ).integral_comp_comm hint_y
    have hm2_eq : ∫ y, y.2 ∂ν = m.2 := by
      simpa using (ContinuousLinearMap.snd ℝ ℝ ℝ).integral_comp_comm hint_y
    have hint_g : Integrable g ν :=
      ((hint_y1.sub (integrable_const m.1)).const_mul a₀).add
        ((hint_y2.sub (integrable_const m.2)).const_mul b₀)
    have hg_zero : ∫ y, g y ∂ν = 0 := by
      have hA : Integrable (fun y : R2 ↦ a₀ * (y.1 - m.1)) ν :=
        (hint_y1.sub (integrable_const m.1)).const_mul a₀
      have hB : Integrable (fun y : R2 ↦ b₀ * (y.2 - m.2)) ν :=
        (hint_y2.sub (integrable_const m.2)).const_mul b₀
      have hg_eq : (fun y : R2 ↦ g y) = fun y ↦ a₀ * (y.1 - m.1) + b₀ * (y.2 - m.2) := rfl
      rw [hg_eq, integral_add hA hB, integral_const_mul, integral_const_mul,
        integral_sub hint_y1 (integrable_const m.1), integral_sub hint_y2 (integrable_const m.2),
        integral_const, integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
        smul_eq_mul, smul_eq_mul, one_mul, one_mul, hm1_eq, hm2_eq]
      ring
    have hae_g_zero : ∀ᵐ y ∂ν, g y = 0 :=
      ((integral_eq_zero_iff_of_nonneg_ae
        ((ae_mem_support ν).mono fun y hy ↦ neg_nonneg.2 (hle_zero y hy)) hint_g.neg).1
        (by rw [integral_neg, hg_zero, neg_zero])).mono fun _ hy ↦ neg_eq_zero.1 hy
    have hsupp_zero :=
      support_subset_of_ae (isClosed_eq (by fun_prop) continuous_const) hae_g_zero
    refine ⟨a₀, b₀, sub_nonneg.2 hb₀_mem.2, hb₀_mem.1, ?_, fun y hy ↦ hsupp_zero hy⟩
    by_contra hboth; push Not at hboth; dsimp [a₀] at hboth; linarith
  · rintro ⟨a, b, ha, hb, hab, hline⟩
    refine ((theorem_1_equiv hγ).out 2 1).1 fun z₀ hz₀ z₁ hz₁ t _ ↦ ?_
    have hz_supp : ∀ z ∈ γ.support, z.1 = m ∧ z.2 ∈ ν.support := fun z hz ↦ by
      have hz1s : z.1 ∈ (Measure.dirac m).support := by
        simpa only [γ, Measure.fst_prod] using fst_mem_support_of_mem_support hz
      have hz1 : z.1 = m := mem_singleton_iff.1 (support_dirac_subset m hz1s)
      have hz2 : z.2 ∈ ν.support := by
        rw [Measure.mem_support_iff_forall] at hz ⊢; intro U hU
        obtain ⟨V, hVU, hVo, hzV⟩ := mem_nhds_iff.1 hU
        have hpos := hz (Prod.snd ⁻¹' V) ((hVo.preimage continuous_snd).mem_nhds hzV)
        rw [← Measure.map_apply measurable_snd hVo.measurableSet, ← Measure.snd,
          Measure.snd_prod] at hpos
        exact hpos.trans_le (measure_mono hVU)
      exact ⟨hz1, hz2⟩
    obtain ⟨h01, h02⟩ := hz_supp z₀ hz₀; obtain ⟨h11, h12⟩ := hz_supp z₁ hz₁
    have hl0 := hline z₀.2 h02; have hl1 := hline z₁.2 h12
    rw [h01, h11]
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · have ha_pos : a ≠ 0 := hab.resolve_right (not_not.2 rfl)
      have hv0 : z₀.2.1 = m.1 := sub_eq_zero.1 ((mul_eq_zero.1 (by linarith)).resolve_left ha_pos)
      have hv1 : z₁.2.1 = m.1 := sub_eq_zero.1 ((mul_eq_zero.1 (by linarith)).resolve_left ha_pos)
      simp [cost_apply, hv0, hv1]
    · have hmul : b * (t * (1 - t) * cost z₀.2 z₁.2 -
          ((1 - t) * cost m z₀.2 + t * cost m z₁.2)) =
          a * ((1 - t) * (z₀.2.1 - m.1) + t * (z₁.2.1 - m.1)) ^ 2 := by
        have hb0 : b * (z₀.2.2 - m.2) = -a * (z₀.2.1 - m.1) := by linarith
        have hb1 : b * (z₁.2.2 - m.2) = -a * (z₁.2.1 - m.1) := by linarith
        have hbd : b * (z₀.2.2 - z₁.2.2) = -a * (z₀.2.1 - z₁.2.1) := by linarith
        simp only [cost_apply]
        calc b * (t * (1 - t) * ((z₀.2.1 - z₁.2.1) * (z₀.2.2 - z₁.2.2)) -
              ((1 - t) * ((m.1 - z₀.2.1) * (m.2 - z₀.2.2)) +
                t * ((m.1 - z₁.2.1) * (m.2 - z₁.2.2))))
            = t * (1 - t) * ((z₀.2.1 - z₁.2.1) * (b * (z₀.2.2 - z₁.2.2))) -
                (1 - t) * ((z₀.2.1 - m.1) * (b * (z₀.2.2 - m.2))) -
                t * ((z₁.2.1 - m.1) * (b * (z₁.2.2 - m.2))) := by ring
          _ = a * ((1 - t) * (z₀.2.1 - m.1) ^ 2 + t * (z₁.2.1 - m.1) ^ 2 -
                t * (1 - t) * (z₀.2.1 - z₁.2.1) ^ 2) := by rw [hbd, hb0, hb1]; ring
          _ = a * ((1 - t) * (z₀.2.1 - m.1) + t * (z₁.2.1 - m.1)) ^ 2 := by ring
      have hnn : 0 ≤ b * (t * (1 - t) * cost z₀.2 z₁.2 -
          ((1 - t) * cost m z₀.2 + t * cost m z₁.2)) := by
        rw [hmul]; exact mul_nonneg ha (sq_nonneg _)
      nlinarith

/-- **Remark 3 (counterexample to literal statement, `\label{rem:3}`)**: for
`ν = (1/2) δ_{(0,0)} + (1/2) δ_{(1,0)}`, the trivial plan `δ_{(1/2, 0)} × ν` is optimal, yet
`supp ν = {(0,0), (1,0)}` lies on a horizontal line (slope `0`) and on no line with strictly
negative or infinite slope. -/
theorem remark_3_literal_false :
    let ν : Measure (ℝ × ℝ) :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac ((0 : ℝ), (0 : ℝ)) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac ((1 : ℝ), (0 : ℝ))
    IsProbabilityMeasure ν ∧
      TauCeti.HasFiniteMoment 2 ν ∧
      IsOptimalPlan ν ((Measure.dirac (∫ y, y ∂ν)).prod ν) ∧
      ¬ ((∃ c : ℝ, ∀ y ∈ ν.support, y.1 = c) ∨
          (∃ k d : ℝ, k < 0 ∧ ∀ y ∈ ν.support, y.2 = k * y.1 + d)) ∧
      ¬ (∃ a b c : ℝ, a ≠ 0 ∧ (b = 0 ∨ 0 < a * b) ∧
          ∀ y ∈ ν.support, a * y.1 + b * y.2 = c) := by
  dsimp only
  set p₀ : ℝ × ℝ := (0, 0); set p₁ : ℝ × ℝ := (1, 0)
  set ν : Measure (ℝ × ℝ) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac p₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac p₁
  have hprob : IsProbabilityMeasure ν := ⟨by
    simp only [ν, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one, one_div]
    exact ENNReal.inv_two_add_inv_two⟩
  have _ : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac p₀) :=
    Measure.smul_finite _ (by norm_num)
  have _ : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac p₁) :=
    Measure.smul_finite _ (by norm_num)
  have hν_mom : TauCeti.HasFiniteMoment 2 ν :=
    ((TauCeti.hasFiniteMoment_dirac 2 p₀).smul_measure (by norm_num)).add_measure
      ((TauCeti.hasFiniteMoment_dirac 2 p₁).smul_measure (by norm_num))
  have hm : ∫ y, y ∂ν = ((1 / 2 : ℝ), (0 : ℝ)) := by
    have h0 : Integrable (fun y : R2 ↦ y) (Measure.dirac p₀) := integrable_dirac (by simp)
    have h1 : Integrable (fun y : R2 ↦ y) (Measure.dirac p₁) := integrable_dirac (by simp)
    rw [integral_add_measure (h0.smul_measure (by norm_num)) (h1.smul_measure (by norm_num)),
      integral_smul_measure, integral_smul_measure, integral_dirac _ p₀, integral_dirac _ p₁]
    norm_num [p₀, p₁]
  have hp₀_supp : p₀ ∈ ν.support := by
    rw [Measure.mem_support_iff_forall]; intro U hU
    obtain ⟨V, hVU, hVo, hpV⟩ := mem_nhds_iff.1 hU
    have hle : (1 / 2 : ℝ≥0∞) ≤ ν U := by
      calc (1 / 2 : ℝ≥0∞) = (1 / 2 : ℝ≥0∞) * (Measure.dirac p₀ V) := by
            simp [Measure.dirac_apply' p₀ hVo.measurableSet, hpV]
        _ ≤ ν V := le_add_of_le_left le_rfl
        _ ≤ ν U := measure_mono hVU
    exact lt_of_lt_of_le (by norm_num) hle
  have hp₁_supp : p₁ ∈ ν.support := by
    rw [Measure.mem_support_iff_forall]; intro U hU
    obtain ⟨V, hVU, hVo, hpV⟩ := mem_nhds_iff.1 hU
    have hle : (1 / 2 : ℝ≥0∞) ≤ ν U := by
      calc (1 / 2 : ℝ≥0∞) = (1 / 2 : ℝ≥0∞) * (Measure.dirac p₁ V) := by
            simp [Measure.dirac_apply' p₁ hVo.measurableSet, hpV]
        _ ≤ ν V := le_add_of_le_right le_rfl
        _ ≤ ν U := measure_mono hVU
    exact lt_of_lt_of_le (by norm_num) hle
  have hsupp_sub : ν.support ⊆ {p₀, p₁} := by
    have hfin : ({p₀, p₁} : Set R2).Finite := ({p₀, p₁} : Set R2).toFinite
    refine support_subset_of_ae hfin.isClosed ?_
    rw [ae_iff]
    change ν {p₀, p₁}ᶜ = 0
    rw [add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' p₀ hfin.isClosed.measurableSet.compl,
      Measure.dirac_apply' p₁ hfin.isClosed.measurableSet.compl]
    simp
  have hopt : IsOptimalPlan ν ((Measure.dirac (∫ y, y ∂ν)).prod ν) := by
    refine (remark_3_iff ν hν_mom).2
      ⟨0, 1, le_rfl, zero_le_one, Or.inr one_ne_zero, fun y hy ↦ ?_⟩
    have hy2 : y.2 = 0 := by rcases hsupp_sub hy with rfl | rfl <;> rfl
    rw [hm, hy2]; ring
  refine ⟨hprob, hν_mom, hopt, ?_, ?_⟩
  · rintro (⟨c, hc⟩ | ⟨k, d, _, hkd⟩)
    · have h0 := hc p₀ hp₀_supp; have h1 := hc p₁ hp₁_supp; dsimp [p₀, p₁] at h0 h1; linarith
    · have h0 := hkd p₀ hp₀_supp; have h1 := hkd p₁ hp₁_supp; dsimp [p₀, p₁] at h0 h1; linarith
  · rintro ⟨a, b, c, ha, _, hline⟩
    have h0 := hline p₀ hp₀_supp; have h1 := hline p₁ hp₁_supp; dsimp [p₀, p₁] at h0 h1
    exact ha (by linarith)

end Remark3

end Papers.arxiv_1906_03309

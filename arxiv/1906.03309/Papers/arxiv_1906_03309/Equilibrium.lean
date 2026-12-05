module

public import Papers.arxiv_1906_03309.EquilibriumCore
public import Papers.arxiv_1906_03309.RegularOptimalMaps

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
# Existence and Uniqueness of Equilibrium (`arXiv:1906.03309`, §6)

Formalizes the main equilibrium existence and uniqueness theorem (`\label{th:7}`,
`Kyle-one-period.tex` lines 1785–1800, 1835–1857) of Kramkov–Xu (`arXiv:1906.03309`):
- Existence of a Roch–Vila equilibrium `(Q, f)` with a monotone pricing rule `f` whenever
  `Y = (U, V) ∈ L²(P)` has a $\mathcal{D}$-regular joint law.
- Uniqueness of the insider strategy `Q`, total order `R = Q + U`, equilibrium price
  `S = (f ∘ R).toReal`, optimal map `X = (R, S)`, and optimal martingale plan `P.map (X, Y)`
  when, in addition, the marginal laws of `U` and `V` are atomless.

## Main declarations

- `theorem_7_exists`: equilibrium existence with a monotone pricing rule under
  $\mathcal{D}$-regularity.
- `theorem_7_unique`: equilibrium uniqueness and optimal-map/plan identification under atomless
  marginals.
- `theorem_7`: combined existence and uniqueness wrapper for `\label{th:7}`.

## Source correspondence

Anchored to `Kyle-one-period.tex` (`arXiv:1906.03309`):
- Lines 1790–1800, 1835–1857 (`\label{th:7}`): `theorem_7_exists`, `theorem_7_unique`, `theorem_7`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_1906_03309

/-! ### 0. Internal Helpers -/

section Helpers

private abbrev R2 := ℝ × ℝ

private abbrev R4 := R2 × R2

private abbrev comapM {Ω α : Type*} [MeasurableSpace α] (f : Ω → α) : MeasurableSpace Ω :=
  MeasurableSpace.comap f inferInstance

private theorem memLp_two_prod {Ω E F : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {f : Ω → E} {g : Ω → F}
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    MemLp (fun ω ↦ (f ω, g ω)) 2 P :=
  (hf.norm.add hg.norm).mono' (hf.aestronglyMeasurable.prodMk hg.aestronglyMeasurable)
    (ae_of_all P fun ω ↦ by
      dsimp only [Pi.add_apply]
      rw [Prod.norm_def]
      exact max_le (le_add_of_nonneg_right (norm_nonneg _))
        (le_add_of_nonneg_left (norm_nonneg _)))

private theorem hasFiniteMoment_two_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → R2} (hYm : Measurable Y) (hY : MemLp Y 2 P) :
    TauCeti.HasFiniteMoment 2 (P.map Y) :=
  TauCeti.hasFiniteMoment_def.2 ⟨0, ((memLp_map_measure_iff measurable_id.aestronglyMeasurable
    hYm.aemeasurable).2 hY).congr_eNorm measurable_edist_right.aestronglyMeasurable
    (.of_forall fun _ ↦ by simp [eDist_eq_eNorm_sub])⟩

private theorem ae_mem_support_of_map {Ω α : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    [SecondCountableTopology α] {φ : Ω → α} (hφ : Measurable φ) :
    ∀ᵐ ω ∂P, φ ω ∈ (P.map φ).support := by
  rw [ae_iff, show {ω | ¬ φ ω ∈ (P.map φ).support} = φ ⁻¹' (P.map φ).supportᶜ from rfl,
    ← Measure.map_apply hφ Measure.isClosed_support.measurableSet.compl]
  exact Measure.measure_compl_support

private theorem ae_DcPhi_eq_self_on_G {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → R2} (hYm : Measurable Y) (hY : MemLp Y 2 P)
    (hreg : IsDRegular (P.map Y))
    [NullSingletonClass (P.map (fun ω ↦ (Y ω).1))]
    [NullSingletonClass (P.map (fun ω ↦ (Y ω).2))]
    {G : Set R2} (hG : IsDualMaximizer (P.map Y) G) :
    ∀ᵐ ω ∂P, Y ω ∈ G → (DcPhi G ∘ Y) ω = Y ω := by
  let ν : Measure R2 := P.map Y
  have _ : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hYm.aemeasurable).2 inferInstance
  have hν : TauCeti.HasFiniteMoment 2 ν := hasFiniteMoment_two_map hYm hY
  have hGm : IsMaximalMonotoneSet G := ((isDualMaximizer_def ν G).1 hG).1
  obtain ⟨hESeg0, _, _, hγ₀_opt, _⟩ := theorem_5 hYm hY hreg hG
  let X₀ : Ω → R2 := DcPhi G ∘ Y
  let γ₀ : Measure R4 := P.map (fun ω ↦ (X₀ ω, Y ω))
  have hX₀m : Measurable X₀ := (measurable_DcPhi G).comp hYm
  have hYnE : ∀ᵐ ω ∂P, Y ω ∉ ESeg G := by
    rw [ae_iff, show {ω | ¬ Y ω ∉ ESeg G} = Y ⁻¹' ESeg G from by
      ext ω; simp only [Set.mem_ofPred_eq, not_not, Set.mem_preimage],
      ← Measure.map_apply hYm (measurableSet_ESeg hGm)]
    exact hESeg0
  have hγ₀_mem : γ₀ ∈ Gamma ν := ((isOptimalPlan_def ν γ₀).1 hγ₀_opt).1
  have hchar := (theorem_2_char hν hγ₀_mem hGm).1 ⟨hγ₀_opt, hG⟩
  have hmarg := theorem_2_marginal_subset hγ₀_opt hG
  have hX₀G : ∀ᵐ ω ∂P, X₀ ω ∈ G :=
    (ae_mem_support_of_map P hX₀m).mono fun ω hω ↦
      hmarg (by rw [Measure.fst_map_prodMk hX₀m hYm]; exact hω)
  have hγ₀_supp := ae_mem_support_of_map P (hX₀m.prodMk hYm)
  filter_upwards [hYnE, hX₀G, hγ₀_supp] with ω hωnE hωG hωsupp hYG
  have hωU : Y ω ∈ udomArg G := by
    by_contra hnu
    exact hωnE ((ESeg_eq_G_sdiff_udomArg hGm).symm ▸ ⟨hYG, hnu⟩)
  obtain ⟨_, _, huniq⟩ := mem_udomArg_iff.1 hωU
  have hX₀A : X₀ ω ∈ ArgG G (Y ω) :=
    mem_ArgG_iff.2 ⟨hωG, (hchar (X₀ ω, Y ω) hωsupp).symm⟩
  have hYA : Y ω ∈ ArgG G (Y ω) := mem_ArgG_iff.2 ⟨hYG, by
    rw [(phiG_eq_zero_iff hGm).2 hYG, cost_self, EReal.coe_zero]⟩
  exact (huniq _ hX₀A).trans (huniq _ hYA).symm

private theorem equilibrium_ae_eq_DcPhi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U V : Ω → ℝ} (hUm : Measurable U) (hVm : Measurable V)
    (hU : MemLp U 2 P) (hV : MemLp V 2 P)
    (hreg : IsDRegular (P.map (fun ω ↦ (U ω, V ω))))
    [NullSingletonClass (P.map U)] [NullSingletonClass (P.map V)]
    {G : Set R2} (hG : IsDualMaximizer (P.map (fun ω ↦ (U ω, V ω))) G)
    {Q : Ω → ℝ} {f : ℝ → EReal} (heq : IsEquilibrium P U V Q f) :
    (fun ω ↦ Q ω + U ω) =ᵐ[P] (fun ω ↦ ((DcPhi G ∘ fun ω ↦ (U ω, V ω)) ω).1) ∧
      (fun ω ↦ (f (Q ω + U ω)).toReal) =ᵐ[P]
        (fun ω ↦ ((DcPhi G ∘ fun ω ↦ (U ω, V ω)) ω).2) := by
  let Y : Ω → R2 := fun ω ↦ (U ω, V ω)
  let ν : Measure R2 := P.map Y
  let X₀ : Ω → R2 := DcPhi G ∘ Y
  let R : Ω → ℝ := fun ω ↦ Q ω + U ω
  let S : Ω → ℝ := fun ω ↦ (f (R ω)).toReal
  let Rt : Ω → ℝ := P[U | MeasurableSpace.comap R Real.measurableSpace]
  have hYm : Measurable Y := hUm.prodMk hVm
  have hY : MemLp Y 2 P := memLp_two_prod hU hV
  have hGm : IsMaximalMonotoneSet G := ((isDualMaximizer_def ν G).1 hG).1
  obtain ⟨_, _, hX₀_uniq, _⟩ := theorem_5 hYm hY hreg hG
  have hXY_on_G := ae_DcPhi_eq_self_on_G hYm hY hreg hG
  obtain ⟨_, hX_RtS_opt, _, h14_eq⟩ := lemma_14 hU hV heq
  have hRtS_ae : (fun ω ↦ (Rt ω, S ω)) =ᵐ[P] X₀ := hX₀_uniq _ hX_RtS_opt
  have hRt_ae : Rt =ᵐ[P] fun ω ↦ (X₀ ω).1 := hRtS_ae.mono fun _ hω ↦ congrArg Prod.fst hω
  have hS_ae : S =ᵐ[P] fun ω ↦ (X₀ ω).2 := hRtS_ae.mono fun _ hω ↦ congrArg Prod.snd hω
  have hprof := isEquilibrium_profit_eq_neg_cost heq
  have hprof_phi := (theorem_6 hU hV).2.1 Q f G heq hG
  obtain ⟨A, hA_cnt, hA_prop⟩ := lemma_15 f
  have hUnA : ∀ᵐ ω ∂P, U ω ∉ A := by
    rw [ae_iff, show {ω | ¬ U ω ∉ A} = U ⁻¹' A from by ext; simp,
      ← Measure.map_apply hUm hA_cnt.measurableSet]
    exact hA_cnt.measure_zero (P.map U)
  have hVnA : ∀ᵐ ω ∂P, V ω ∉ A := by
    rw [ae_iff, show {ω | ¬ V ω ∉ A} = V ⁻¹' A from by ext; simp,
      ← Measure.map_apply hVm hA_cnt.measurableSet]
    exact hA_cnt.measure_zero (P.map V)
  have hR_ae : R =ᵐ[P] fun ω ↦ (X₀ ω).1 := by
    filter_upwards [hXY_on_G, hRt_ae, hS_ae, h14_eq, hprof, hprof_phi, hUnA, hVnA] with
      ω hG_eq hRtω hSω ⟨_, hprod⟩ ⟨hfR, hprof_c, hdual_c⟩ hprof_φ hUA hVA
    have hc_eq : (cost (R ω, S ω) (U ω, V ω) : EReal) = phiG G (U ω, V ω) := by
      have hneg : -((cost (R ω, S ω) (U ω, V ω) : ℝ) : EReal) = -phiG G (U ω, V ω) := by
        rw [← EReal.coe_neg]
        exact hprof_c.symm.trans hprof_φ
      exact neg_inj.1 hneg
    rcases lt_or_eq_of_le (phiG_nonpos hGm (U ω, V ω)) with hlt | heq0
    · rw [← hc_eq, ← EReal.coe_zero, EReal.coe_lt_coe_iff, cost_apply] at hlt
      have hSV_ne : S ω - V ω ≠ 0 := fun h0 ↦ by
        rw [h0, mul_zero] at hlt
        exact lt_irrefl 0 hlt
      have hprod_r : (R ω - U ω) * (S ω - V ω) = (Rt ω - U ω) * (S ω - V ω) :=
        EReal.coe_eq_coe_iff.1 hprod
      have hRU : R ω - U ω = Rt ω - U ω := mul_right_cancel₀ hSV_ne hprod_r
      have hRRt : R ω = Rt ω := by linarith
      exact hRRt.trans hRtω
    · have hYG : Y ω ∈ G := (phiG_eq_zero_iff hGm).1 heq0
      have hX₀Y : X₀ ω = Y ω := hG_eq hYG
      have hS_V : S ω = V ω := hSω.trans (congrArg Prod.snd hX₀Y)
      have hfR_V : f (R ω) = (V ω : EReal) :=
        hfR.trans (congrArg (Coe.coe : ℝ → EReal) hS_V)
      have hdual0 : pricingDual f (U ω, V ω) = 0 := hdual_c.trans (hc_eq.trans heq0)
      have hpre := hA_prop (U ω) (V ω) hUA hVA hdual0
      have hR_mem : R ω ∈ ({U ω} : Set ℝ) := by
        rw [← hpre]
        exact hfR_V
      have hRU : R ω = U ω := hR_mem
      exact hRU.trans (congrArg Prod.fst hX₀Y).symm
  exact ⟨hR_ae, hS_ae⟩

private theorem optimalMap_and_plan_of_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y X₀ X : Ω → R2} (hY : MemLp Y 2 P)
    (hX_meas : Measurable X) (hX_ae : X =ᵐ[P] X₀) (hX₀_opt : IsOptimalMap P Y X₀)
    (hX₀_uniq : ∀ X' : Ω → R2, IsOptimalMap P Y X' → X' =ᵐ[P] X₀)
    (hγ₀_opt : IsOptimalPlan (P.map Y) (P.map (fun ω ↦ (X₀ ω, Y ω))))
    (hγ₀_uniq : ∀ γ' : Measure R4, IsOptimalPlan (P.map Y) γ' →
      γ' = P.map (fun ω ↦ (X₀ ω, Y ω))) :
    IsOptimalMap P Y X ∧
      (∀ X' : Ω → R2, IsOptimalMap P Y X' → X' =ᵐ[P] X) ∧
      IsOptimalPlan (P.map Y) (P.map (fun ω ↦ (X ω, Y ω))) ∧
      (∀ γ' : Measure R4, IsOptimalPlan (P.map Y) γ' → γ' = P.map (fun ω ↦ (X ω, Y ω))) := by
  have hX₀_mem : X₀ ∈ Xcal P Y := ((isOptimalMap_def P Y X₀).1 hX₀_opt).1
  obtain ⟨hX₀_meas, hX₀_lp, ⟨f₀, hf₀_meas, hX₀_f₀⟩, hce₀⟩ := (mem_Xcal_iff).1 hX₀_mem
  have hX_lp : MemLp X 2 P := hX₀_lp.ae_eq hX_ae.symm
  have hX_f₀ : X =ᵐ[P] f₀ ∘ Y := hX_ae.trans hX₀_f₀
  have hX_sm : StronglyMeasurable[comapM X] X :=
    ((measurable_iff_comap_le (f := X)).2 le_rfl).stronglyMeasurable
  have hce : P[Y | comapM X] =ᵐ[P] X := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq hX_meas.comap_le (hY.integrable one_le_two)
      (fun _ _ _ ↦ (hX_lp.integrable one_le_two).integrableOn) (fun s hs _ ↦ ?_)
      hX_sm.aestronglyMeasurable).symm
    obtain ⟨t, ht, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hs
    have hset : X ⁻¹' t =ᵐ[P] X₀ ⁻¹' t :=
      Filter.eventuallyEqSet_iff.2 (hX_ae.mono fun ω hω ↦ by simp [hω])
    have ht₀ : MeasurableSet[comapM X₀] (X₀ ⁻¹' t) := ⟨t, ht, rfl⟩
    calc ∫ ω in X ⁻¹' t, X ω ∂P
        = ∫ ω in X ⁻¹' t, X₀ ω ∂P :=
          setIntegral_congr_ae (ht.preimage hX_meas) (hX_ae.mono fun _ h _ ↦ h)
      _ = ∫ ω in X₀ ⁻¹' t, X₀ ω ∂P := setIntegral_congr_set hset
      _ = ∫ ω in X₀ ⁻¹' t, P[Y | comapM X₀] ω ∂P :=
          setIntegral_congr_ae (ht.preimage hX₀_meas) (hce₀.symm.mono fun _ h _ ↦ h)
      _ = ∫ ω in X₀ ⁻¹' t, Y ω ∂P :=
          setIntegral_condExp hX₀_meas.comap_le (hY.integrable one_le_two) ht₀
      _ = ∫ ω in X ⁻¹' t, Y ω ∂P := setIntegral_congr_set hset.symm
  have hX_mem : X ∈ Xcal P Y := (mem_Xcal_iff).2 ⟨hX_meas, hX_lp, ⟨f₀, hf₀_meas, hX_f₀⟩, hce⟩
  have hcost_eq : ∫ ω, cost (X ω) (Y ω) ∂P = ∫ ω, cost (X₀ ω) (Y ω) ∂P :=
    integral_congr_ae (hX_ae.mono fun ω hω ↦ by simp [hω])
  have hX_opt : IsOptimalMap P Y X := (isOptimalMap_def P Y X).2
    ⟨hX_mem, fun X' hX' ↦ hcost_eq.symm ▸ ((isOptimalMap_def P Y X₀).1 hX₀_opt).2 X' hX'⟩
  have hγ_eq : P.map (fun ω ↦ (X ω, Y ω)) = P.map (fun ω ↦ (X₀ ω, Y ω)) :=
    Measure.map_congr (hX_ae.mono fun ω hω ↦ Prod.ext hω rfl)
  refine ⟨hX_opt, fun X' hX' ↦ (hX₀_uniq X' hX').trans hX_ae.symm, hγ_eq.symm ▸ hγ₀_opt,
    fun γ' hγ' ↦ (hγ₀_uniq γ' hγ').trans hγ_eq.symm⟩

end Helpers

/-! ### 1. Equilibrium Existence and Uniqueness (`\label{th:7}`) -/

section Theorem7

/-- Existence of a Roch–Vila equilibrium `(Q, f)` with a monotone pricing rule `f` when
`Y = (U, V) ∈ L²(P)` has $\mathcal{D}$-regular joint law. -/
theorem theorem_7_exists {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U V : Ω → ℝ} (hUm : Measurable U) (hVm : Measurable V)
    (hU : MemLp U 2 P) (hV : MemLp V 2 P)
    (hreg : IsDRegular (P.map (fun ω ↦ (U ω, V ω)))) :
    ∃ Q f, IsEquilibrium P U V Q f ∧ Monotone f := by
  let Y : Ω → R2 := fun ω ↦ (U ω, V ω)
  let ν : Measure R2 := P.map Y
  have hYm : Measurable Y := hUm.prodMk hVm
  have hY : MemLp Y 2 P := memLp_two_prod hU hV
  have _ : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hYm.aemeasurable).2 inferInstance
  have hν : TauCeti.HasFiniteMoment 2 ν := hasFiniteMoment_two_map hYm hY
  obtain ⟨_, _, G, hG, _⟩ := (theorem_2_duality ν hν).1
  obtain ⟨_, hX_opt, hγ_opt, _⟩ := theorem_4 hYm hY hreg hG
  obtain ⟨Q, f, _, heq, hf_mono, _⟩ := (theorem_6 hU hV).2.2 ⟨_, hX_opt, hγ_opt⟩
  exact ⟨Q, f, heq, hf_mono⟩

/-- Existence and `P`-a.e. uniqueness of equilibrium `(Q, f)` (on `Q`, total order `R = Q + U`,
and price `S = (f ∘ R).toReal`), together with optimal-map and optimal-plan identification, when
`Y = (U, V) ∈ L²(P)` is $\mathcal{D}$-regular and both marginals `P.map U`, `P.map V` are
atomless. -/
theorem theorem_7_unique {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U V : Ω → ℝ} (hUm : Measurable U) (hVm : Measurable V)
    (hU : MemLp U 2 P) (hV : MemLp V 2 P)
    (hreg : IsDRegular (P.map (fun ω ↦ (U ω, V ω))))
    [NullSingletonClass (P.map U)] [NullSingletonClass (P.map V)] :
    (∃ Q f, IsEquilibrium P U V Q f ∧ Monotone f) ∧
      (∀ Q₁ f₁ Q₂ f₂, IsEquilibrium P U V Q₁ f₁ → IsEquilibrium P U V Q₂ f₂ →
        Q₁ =ᵐ[P] Q₂ ∧
          (fun ω ↦ Q₁ ω + U ω) =ᵐ[P] (fun ω ↦ Q₂ ω + U ω) ∧
          (fun ω ↦ (f₁ (Q₁ ω + U ω)).toReal) =ᵐ[P]
            (fun ω ↦ (f₂ (Q₂ ω + U ω)).toReal)) ∧
      (∀ Q f, IsEquilibrium P U V Q f →
        let X : Ω → ℝ × ℝ := fun ω ↦ (Q ω + U ω, (f (Q ω + U ω)).toReal)
        let γ := P.map (fun ω ↦ (X ω, (U ω, V ω)))
        IsOptimalMap P (fun ω ↦ (U ω, V ω)) X ∧
          (∀ X' : Ω → ℝ × ℝ, IsOptimalMap P (fun ω ↦ (U ω, V ω)) X' → X' =ᵐ[P] X) ∧
          IsOptimalPlan (P.map (fun ω ↦ (U ω, V ω))) γ ∧
          (∀ γ' : Measure ((ℝ × ℝ) × (ℝ × ℝ)),
            IsOptimalPlan (P.map (fun ω ↦ (U ω, V ω))) γ' → γ' = γ)) := by
  let Y : Ω → R2 := fun ω ↦ (U ω, V ω)
  let ν : Measure R2 := P.map Y
  have hYm : Measurable Y := hUm.prodMk hVm
  have hY : MemLp Y 2 P := memLp_two_prod hU hV
  have _ : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hYm.aemeasurable).2 inferInstance
  have hν : TauCeti.HasFiniteMoment 2 ν := hasFiniteMoment_two_map hYm hY
  obtain ⟨_, _, G, hG, _⟩ := (theorem_2_duality ν hν).1
  obtain ⟨_, hX₀_opt, hX₀_uniq, hγ₀_opt, hγ₀_uniq, _⟩ := theorem_5 hYm hY hreg hG
  refine ⟨theorem_7_exists hUm hVm hU hV hreg, fun Q₁ f₁ Q₂ f₂ heq₁ heq₂ ↦ ?_,
    fun Q f heq ↦ ?_⟩
  · obtain ⟨hR₁, hS₁⟩ := equilibrium_ae_eq_DcPhi hUm hVm hU hV hreg hG heq₁
    obtain ⟨hR₂, hS₂⟩ := equilibrium_ae_eq_DcPhi hUm hVm hU hV hreg hG heq₂
    have hR : (fun ω ↦ Q₁ ω + U ω) =ᵐ[P] (fun ω ↦ Q₂ ω + U ω) := hR₁.trans hR₂.symm
    have hQ : Q₁ =ᵐ[P] Q₂ := hR.mono fun ω hω ↦ by dsimp only at hω; linarith
    exact ⟨hQ, hR, hS₁.trans hS₂.symm⟩
  · dsimp only
    obtain ⟨hR, hS⟩ := equilibrium_ae_eq_DcPhi hUm hVm hU hV hreg hG heq
    obtain ⟨_, hf_meas, hR_meas, _, _⟩ := (isEquilibrium_def P U V Q f).1 heq
    have hX_meas : Measurable (fun ω ↦ (Q ω + U ω, (f (Q ω + U ω)).toReal)) :=
      hR_meas.prodMk (hf_meas.ereal_toReal.comp hR_meas)
    have hX_ae : (fun ω ↦ (Q ω + U ω, (f (Q ω + U ω)).toReal)) =ᵐ[P] DcPhi G ∘ Y :=
      (hR.and hS).mono fun _ ⟨h1, h2⟩ ↦ Prod.ext h1 h2
    exact optimalMap_and_plan_of_ae_eq hY hX_meas hX_ae hX₀_opt hX₀_uniq hγ₀_opt hγ₀_uniq

/-- Combined existence and uniqueness of equilibrium (`\label{th:7}`): when `Y = (U, V) ∈ L²(P)`
has $\mathcal{D}$-regular law, an equilibrium `(Q, f)` with monotone `f` exists; when additionally
`P.map U` and `P.map V` are atomless, `Q`, `R = Q + U`, and `S = (f ∘ R).toReal` are `P`-a.e.
unique and realize the unique optimal map and optimal plan. -/
theorem theorem_7 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U V : Ω → ℝ} (hUm : Measurable U) (hVm : Measurable V)
    (hU : MemLp U 2 P) (hV : MemLp V 2 P)
    (hreg : IsDRegular (P.map (fun ω ↦ (U ω, V ω)))) :
    (∃ Q f, IsEquilibrium P U V Q f ∧ Monotone f) ∧
      (NullSingletonClass (P.map U) → NullSingletonClass (P.map V) →
        (∀ Q₁ f₁ Q₂ f₂, IsEquilibrium P U V Q₁ f₁ → IsEquilibrium P U V Q₂ f₂ →
          Q₁ =ᵐ[P] Q₂ ∧
            (fun ω ↦ Q₁ ω + U ω) =ᵐ[P] (fun ω ↦ Q₂ ω + U ω) ∧
            (fun ω ↦ (f₁ (Q₁ ω + U ω)).toReal) =ᵐ[P]
              (fun ω ↦ (f₂ (Q₂ ω + U ω)).toReal)) ∧
        (∀ Q f, IsEquilibrium P U V Q f →
          let X : Ω → ℝ × ℝ := fun ω ↦ (Q ω + U ω, (f (Q ω + U ω)).toReal)
          let γ := P.map (fun ω ↦ (X ω, (U ω, V ω)))
          IsOptimalMap P (fun ω ↦ (U ω, V ω)) X ∧
            (∀ X' : Ω → ℝ × ℝ, IsOptimalMap P (fun ω ↦ (U ω, V ω)) X' → X' =ᵐ[P] X) ∧
            IsOptimalPlan (P.map (fun ω ↦ (U ω, V ω))) γ ∧
            (∀ γ' : Measure ((ℝ × ℝ) × (ℝ × ℝ)),
              IsOptimalPlan (P.map (fun ω ↦ (U ω, V ω))) γ' → γ' = γ))) :=
  ⟨theorem_7_exists hUm hVm hU hV hreg, fun _ _ ↦
    ⟨(theorem_7_unique hUm hVm hU hV hreg).2.1, (theorem_7_unique hUm hVm hU hV hreg).2.2⟩⟩

end Theorem7

end Papers.arxiv_1906_03309

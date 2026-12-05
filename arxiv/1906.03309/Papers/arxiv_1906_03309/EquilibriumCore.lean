module

public import Papers.arxiv_1906_03309.DualProblem

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.Monotone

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
# Insider-Trading Equilibrium and Backward Martingale Optimal Maps (`arXiv:1906.03309`, §6)

Formalizes §6 (`Kyle-one-period.tex` lines 1573–1784, 1804–1833) up to Theorem 6 and Lemma 15:
- `pricingDual` (`\label{def:2}`): dual payoff function `φ(y) = inf_r (y₁ - r)(y₂ - f(r))`.
- `isEquilibrium_profit_eq_neg_cost` (`\label{def:2}`): equilibrium profit equals `-c(X, Y)` and
  `-pricingDual f (U, V)` almost surely.
- `remark_4_insider_profit_ge_kyle` (`\label{rem:4}`): Roch–Vila equilibrium strategies
  dominate `V`-measurable Kyle competitors almost surely.
- `lemma_12` (`\label{lem:12}`): constructing a monotone Borel pricing rule `f` and equilibrium
  from an optimal map `X = (R, S)` with `S` being `R`-measurable and inducing an optimal plan.
- `lemma_13` (`\label{lem:13}`): dominating `pricingDual f` by `φ_G` for some `G ∈ 𝔐`.
- `lemma_14` (`\label{lem:14}`): `(R̃, S)` with `R̃ = E[U | R]` is an optimal map inducing an
  optimal plan, with profit identity `Q(f(Q + U) - V) = (R - U)(S - V) = (R̃ - U)(S - V)`.
- `theorem_6` (`\label{th:6}`): equivalence between equilibrium existence and optimal maps
  inducing optimal plans, unique profit `-φ_G(U, V)`, and monotone pricing realization.
- `lemma_15` (`\label{lem:15}`): `f⁻¹(v) = {u}` outside a countable set when `pricingDual f = 0`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_1906_03309

/-! ### 0. Shared Internal Helpers -/

section Helpers

private abbrev R2 := ℝ × ℝ

private abbrev R4 := R2 × R2

private abbrev comapM {Ω α : Type*} [MeasurableSpace α] (f : Ω → α) : MeasurableSpace Ω :=
  MeasurableSpace.comap f inferInstance

private abbrev fstComap : MeasurableSpace R4 :=
  MeasurableSpace.comap Prod.fst inferInstance

private theorem aemeasurable_pair {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U V : Ω → ℝ} (hU : MemLp U 2 P) (hV : MemLp V 2 P) :
    AEMeasurable (fun ω ↦ (U ω, V ω)) P :=
  hU.aestronglyMeasurable.aemeasurable.prodMk hV.aestronglyMeasurable.aemeasurable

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

private theorem integrable_pair_of_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U V : Ω → ℝ} (hU : MemLp U 2 P) (hV : MemLp V 2 P) :
    Integrable (fun ω ↦ (U ω, V ω)) P :=
  (memLp_two_prod hU hV).integrable one_le_two

private theorem integral_map_cost_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U V : Ω → ℝ} (hU : MemLp U 2 P) (hV : MemLp V 2 P) {X : Ω → R2}
    (hX : Measurable X) :
    ∫ z, cost z.1 z.2 ∂(P.map (fun ω ↦ (X ω, (U ω, V ω)))) =
      ∫ ω, cost (X ω) (U ω, V ω) ∂P := by
  have hXY : AEMeasurable (fun ω ↦ (X ω, (U ω, V ω))) P :=
    hX.aemeasurable.prodMk (aemeasurable_pair hU hV)
  exact integral_map hXY continuous_cost.aestronglyMeasurable

private theorem ae_mem_support_of_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    [SecondCountableTopology α] {φ : Ω → α} (hφ : AEMeasurable φ P) :
    ∀ᵐ ω ∂P, φ ω ∈ (P.map φ).support := by
  rw [ae_iff, show {ω | ¬ φ ω ∈ (P.map φ).support} = φ ⁻¹' (P.map φ).supportᶜ from rfl,
    ← Measure.map_apply_of_aemeasurable hφ Measure.isClosed_support.measurableSet.compl]
  exact Measure.measure_compl_support

private theorem mem_Gamma_of_mem_Xcal {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U V : Ω → ℝ} (hU : MemLp U 2 P) (hV : MemLp V 2 P)
    {X : Ω → R2} (hX : X ∈ Xcal P (fun ω ↦ (U ω, V ω))) :
    P.map (fun ω ↦ (X ω, (U ω, V ω))) ∈ Gamma (P.map (fun ω ↦ (U ω, V ω))) := by
  obtain ⟨hX_meas, hX_lp, _, hCE⟩ := (mem_Xcal_iff).1 hX
  let Y : Ω → R2 := fun ω ↦ (U ω, V ω)
  have hY_ae : AEMeasurable Y P := aemeasurable_pair hU hV
  let Y' : Ω → R2 := hY_ae.mk Y
  have hY'_meas : Measurable Y' := hY_ae.measurable_mk
  have hY_eq : Y =ᵐ[P] Y' := hY_ae.ae_eq_mk
  let φ : Ω → R4 := fun ω ↦ (X ω, Y ω)
  let φ' : Ω → R4 := fun ω ↦ (X ω, Y' ω)
  have hφ'_meas : Measurable φ' := hX_meas.prodMk hY'_meas
  have hφ_ae : AEMeasurable φ P := hX_meas.aemeasurable.prodMk hY_ae
  have hφ_eq : φ =ᵐ[P] φ' := hY_eq.mono fun ω hω ↦ Prod.ext rfl hω
  let γ : Measure R4 := P.map φ
  have hγ_eq : γ = P.map φ' := Measure.map_congr hφ_eq
  have _ : IsProbabilityMeasure γ := (Measure.isProbabilityMeasure_map_iff hφ_ae).2 inferInstance
  have hY_lp : MemLp Y 2 P := memLp_two_prod hU hV
  have hφ_lp : MemLp φ 2 P := memLp_two_prod hX_lp hY_lp
  have hγ_id_lp : MemLp (id : R4 → R4) 2 γ :=
    (memLp_map_measure_iff measurable_id.aestronglyMeasurable hφ_ae).2 hφ_lp
  have hγ_mom : TauCeti.HasFiniteMoment 2 γ :=
    TauCeti.hasFiniteMoment_def.2 ⟨0, hγ_id_lp.congr_eNorm
      measurable_edist_right.aestronglyMeasurable
      (.of_forall fun _ ↦ by simp [eDist_eq_eNorm_sub])⟩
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
      (fun s _ _ ↦ hγ_fst_int.integrableOn) (fun s hs _ ↦ ?_)
      hm₁_fst.aestronglyMeasurable).symm
    obtain ⟨t, ht, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hs
    have htX : MeasurableSet[comapM X] (X ⁻¹' t) := ⟨t, ht, rfl⟩
    have h1 : ∫ z in Prod.fst ⁻¹' t, z.1 ∂γ = ∫ ω in X ⁻¹' t, X ω ∂P := by
      rw [hγ_eq, ← integral_indicator (hm₁ _ hs),
        integral_map hφ'_meas.aemeasurable
          (measurable_fst.indicator (hm₁ _ hs)).aestronglyMeasurable]
      have hcmp : (fun ω ↦ (Prod.fst ⁻¹' t).indicator Prod.fst (φ' ω)) =
          (X ⁻¹' t).indicator X := by
        funext ω
        by_cases h : X ω ∈ t
        · simp [Set.indicator_of_mem, h, φ']
        · simp [Set.indicator_of_notMem, h, φ']
      rw [hcmp]
      exact integral_indicator (hmX _ htX)
    have h2 : ∫ z in Prod.fst ⁻¹' t, z.2 ∂γ = ∫ ω in X ⁻¹' t, Y ω ∂P := by
      rw [hγ_eq, ← integral_indicator (hm₁ _ hs),
        integral_map hφ'_meas.aemeasurable
          (measurable_snd.indicator (hm₁ _ hs)).aestronglyMeasurable]
      have hcmp : (fun ω ↦ (Prod.fst ⁻¹' t).indicator Prod.snd (φ' ω)) =
          (X ⁻¹' t).indicator Y' := by
        funext ω
        by_cases h : X ω ∈ t
        · simp [Set.indicator_of_mem, h, φ']
        · simp [Set.indicator_of_notMem, h, φ']
      rw [hcmp, integral_indicator (hmX _ htX)]
      exact setIntegral_congr_ae (hmX _ htX) (hY_eq.symm.mono fun _ h _ ↦ h)
    rw [h1, h2, ← setIntegral_condExp hmX (integrable_pair_of_memLp hU hV) htX]
    exact setIntegral_congr_ae (hmX _ htX) (hCE.symm.mono fun _ h _ ↦ h)
  exact (mem_Gamma_iff).2
    ⟨(isMartingaleMeasure_def γ).2 ⟨inferInstance, hγ_mom, hce_γ⟩, hγ_snd⟩

private theorem isOptimalMap_of_isOptimalPlan {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U V : Ω → ℝ} (hU : MemLp U 2 P) (hV : MemLp V 2 P)
    {X : Ω → R2} (hX : X ∈ Xcal P (fun ω ↦ (U ω, V ω)))
    (hplan : IsOptimalPlan (P.map (fun ω ↦ (U ω, V ω)))
      (P.map (fun ω ↦ (X ω, (U ω, V ω))))) :
    IsOptimalMap P (fun ω ↦ (U ω, V ω)) X := by
  refine (isOptimalMap_def P _ X).2 ⟨hX, fun X' hX' ↦ ?_⟩
  have hX_meas : Measurable X := ((mem_Xcal_iff).1 hX).1
  have hX'_meas : Measurable X' := ((mem_Xcal_iff).1 hX').1
  rw [← integral_map_cost_eq hU hV hX_meas, ← integral_map_cost_eq hU hV hX'_meas]
  exact ((isOptimalPlan_def _ _).1 hplan).2 _ (mem_Gamma_of_mem_Xcal hU hV hX')

end Helpers

/-! ### 1. Equilibrium Profit Identity and Kyle Comparison (`def:2`, `rem:4`) -/

section Def2AndRem4

/-- Dual payoff $\phi(y) = \inf_{r \in \mathbb{R}} (y_1 - r)(y_2 - f(r))$ associated with an
extended-real pricing rule $f : \mathbb{R} \to \overline{\mathbb{R}}$. -/
def pricingDual (f : ℝ → EReal) (y : ℝ × ℝ) : EReal :=
  ⨅ r : ℝ, ((y.1 - r : ℝ) : EReal) * ((y.2 : EReal) - f r)

/-- Definitional unfolding of `pricingDual`. -/
theorem pricingDual_def (f : ℝ → EReal) (y : ℝ × ℝ) :
    pricingDual f y = ⨅ r : ℝ, ((y.1 - r : ℝ) : EReal) * ((y.2 : EReal) - f r) := (rfl)

/-- Pointwise upper bound `pricingDual f y ≤ (y₁ - r)(y₂ - f r)`. -/
theorem pricingDual_le (f : ℝ → EReal) (y : ℝ × ℝ) (r : ℝ) :
    pricingDual f y ≤ ((y.1 - r : ℝ) : EReal) * ((y.2 : EReal) - f r) := by
  rw [pricingDual_def]
  exact iInf_le _ r

/-- `pricingDual f` is everywhere nonpositive (`≤ 0`) since taking `r = y₁` gives `0 * _ = 0`. -/
theorem pricingDual_nonpos (f : ℝ → EReal) (y : ℝ × ℝ) : pricingDual f y ≤ 0 := by
  refine (pricingDual_le f y y.1).trans_eq ?_
  rw [sub_self, EReal.coe_zero, EReal.zero_mul]

/-- **Definition 2 profit identity (`\label{def:2}`)**: in any equilibrium `(Q, f)`, writing
`R = Q + U` and `S = (f ∘ R).toReal`, we have `f(R) = S` (`S` finite), insider profit equals
`-c((R, S), (U, V))`, and `pricingDual f (U, V) = c((R, S), (U, V))` almost surely. -/
theorem isEquilibrium_profit_eq_neg_cost {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U V Q : Ω → ℝ} {f : ℝ → EReal} (heq : IsEquilibrium P U V Q f) :
    let R : Ω → ℝ := fun ω ↦ Q ω + U ω
    let S : Ω → ℝ := fun ω ↦ (f (R ω)).toReal
    ∀ᵐ ω ∂P,
      f (R ω) = (S ω : EReal) ∧
        (Q ω : EReal) * ((V ω : EReal) - f (Q ω + U ω)) =
          ((-cost (R ω, S ω) (U ω, V ω) : ℝ) : EReal) ∧
        pricingDual f (U ω, V ω) = (cost (R ω, S ω) (U ω, V ω) : EReal) := by
  dsimp only
  obtain ⟨_, _, _, hfR, hopt⟩ := (isEquilibrium_def P U V Q f).1 heq
  filter_upwards [hfR, hopt] with ω hω_eff hω_opt
  have hS_eq : f (Q ω + U ω) = ((f (Q ω + U ω)).toReal : EReal) := by
    rw [hω_eff, EReal.toReal_coe]
  have hprof_eq : (Q ω : EReal) * ((V ω : EReal) - f (Q ω + U ω)) =
      ((-cost (Q ω + U ω, (f (Q ω + U ω)).toReal) (U ω, V ω) : ℝ) : EReal) := by
    conv_lhs => rw [hS_eq]
    norm_cast
    rw [cost_apply]
    ring
  refine ⟨hS_eq, hprof_eq, ?_⟩
  have hle_dual : (cost (Q ω + U ω, (f (Q ω + U ω)).toReal) (U ω, V ω) : EReal) ≤
      pricingDual f (U ω, V ω) := by
    rw [pricingDual_def]
    refine le_iInf fun r ↦ ?_
    have hq := hω_opt (r - U ω)
    rw [sub_add_cancel, hprof_eq] at hq
    have hneg := EReal.neg_le_neg_iff.2 hq
    rw [← EReal.coe_neg, neg_neg, ← EReal.neg_mul, ← EReal.coe_neg, neg_sub] at hneg
    exact hneg
  have hge_dual : pricingDual f (U ω, V ω) ≤
      (cost (Q ω + U ω, (f (Q ω + U ω)).toReal) (U ω, V ω) : EReal) := by
    refine (pricingDual_le f (U ω, V ω) (Q ω + U ω)).trans_eq ?_
    conv_lhs => rw [hS_eq]
    norm_cast
    rw [cost_apply]
    ring
  exact le_antisymm hge_dual hle_dual

/-- **Remark 4 (`\label{rem:4}`)**: any Roch–Vila equilibrium `(Q, f)` weakly dominates every
`V`-measurable Kyle trading strategy `Q'` pointwise almost surely. -/
theorem remark_4_insider_profit_ge_kyle {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U V Q Q' : Ω → ℝ} {f : ℝ → EReal} (heq : IsEquilibrium P U V Q f)
    (hQ' : ∃ g : ℝ → ℝ, Measurable g ∧ Q' =ᵐ[P] g ∘ V) :
    ∀ᵐ ω ∂P,
      (Q' ω : EReal) * ((V ω : EReal) - f (Q' ω + U ω)) ≤
        (Q ω : EReal) * ((V ω : EReal) - f (Q ω + U ω)) := by
  obtain ⟨g, _, hQ'ae⟩ := hQ'
  obtain ⟨_, _, _, _, hopt⟩ := (isEquilibrium_def P U V Q f).1 heq
  filter_upwards [hopt, hQ'ae] with ω hω hq
  rw [hq]
  exact hω (g (V ω))

end Def2AndRem4

/-! ### 2. Lemmas 12 and 13 (`lem:12`, `lem:13`) -/

section Lemma12And13

private theorem mem_univ_of_ordConnected_unbdd {s : Set ℝ} (hne : s.Nonempty)
    (hord : s.OrdConnected) (hnb : ¬ BddBelow s) (hna : ¬ BddAbove s) (x : ℝ) : x ∈ s := by
  have _ := hne
  obtain ⟨a, ha, hax⟩ : ∃ a ∈ s, a < x := by
    by_contra h; push Not at h; exact hnb ⟨x, fun a ha ↦ h a ha⟩
  obtain ⟨b, hb, hxb⟩ : ∃ b ∈ s, x < b := by
    by_contra h; push Not at h; exact hna ⟨x, fun b hb ↦ h b hb⟩
  exact hord.out ha hb ⟨hax.le, hxb.le⟩

private theorem condExp_eq_comp_of_isOptimalMap {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U V : Ω → ℝ} (hU : MemLp U 2 P)
    (hV : MemLp V 2 P) {X : Ω → R2} (hX : X ∈ Xcal P (fun ω ↦ (U ω, V ω)))
    {h : ℝ → ℝ} (hh_meas : Measurable h)
    (hSR : (fun ω ↦ (X ω).2) =ᵐ[P] fun ω ↦ h (X ω).1) :
    P[V | comapM (fun ω ↦ (X ω).1)] =ᵐ[P] fun ω ↦ h (X ω).1 := by
  obtain ⟨hX_meas, hX_lp, _, hCE⟩ := (mem_Xcal_iff).1 hX
  let R : Ω → ℝ := fun ω ↦ (X ω).1
  let S : Ω → ℝ := fun ω ↦ (X ω).2
  have hmX : comapM X ≤ mΩ := hX_meas.comap_le
  have hmR : comapM R ≤ mΩ := (measurable_fst.comp hX_meas).comap_le
  have hmRX : comapM R ≤ comapM X :=
    MeasurableSpace.comap_le_comap_of_eq_comp Prod.fst measurable_fst rfl
  have hY_int : Integrable (fun ω ↦ (U ω, V ω)) P := integrable_pair_of_memLp hU hV
  have hV_mX : P[V | comapM X] =ᵐ[P] S := by
    have hc := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp_condExp_comm hY_int (m := comapM X)
    filter_upwards [hc, hCE] with ω h1 h2
    have h1' : (P[fun ω ↦ (U ω, V ω) | comapM X] ω).2 = P[V | comapM X] ω := h1
    have h2' : (P[fun ω ↦ (U ω, V ω) | comapM X] ω).2 = S ω := congrArg Prod.snd h2
    exact h1'.symm.trans h2'
  have hV_mR : P[V | comapM R] =ᵐ[P] P[S | comapM R] := by
    calc P[V | comapM R] =ᵐ[P] P[P[V | comapM X] | comapM R] :=
          (condExp_condExp_of_le hmRX hmX).symm
      _ =ᵐ[P] P[S | comapM R] := condExp_congr_ae hV_mX
  have hS_int : Integrable S P :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp_memLp' hX_lp).integrable one_le_two
  have hR_mR : Measurable[comapM R] R := comap_measurable R
  have hhR_sm : StronglyMeasurable[comapM R] (fun ω ↦ h (R ω)) :=
    (hh_meas.comp hR_mR).stronglyMeasurable
  have hhR_int : Integrable (fun ω ↦ h (R ω)) P := hS_int.congr hSR
  calc P[V | comapM R] =ᵐ[P] P[S | comapM R] := hV_mR
    _ =ᵐ[P] P[fun ω ↦ h (R ω) | comapM R] := condExp_congr_ae hSR
    _ = fun ω ↦ h (R ω) := condExp_of_stronglyMeasurable hmR hhR_sm hhR_int

/-- **Lemma 12 (`\label{lem:12}`)**: if `X = (R, S)` is an optimal map for `(21)` whose law with
`Y = (U, V)` is an optimal plan for `(5)` and `S` is `R`-measurable, then there exists a monotone
measurable pricing rule `f : ℝ → EReal` with `S = (f ∘ R).toReal` a.e. such that `(R - U, f)` is
an equilibrium. -/
theorem lemma_12 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U V : Ω → ℝ} (hU : MemLp U 2 P) (hV : MemLp V 2 P) {X : Ω → ℝ × ℝ}
    (hX_opt : IsOptimalMap P (fun ω ↦ (U ω, V ω)) X)
    (hSR : ∃ h : ℝ → ℝ, Measurable h ∧ (fun ω ↦ (X ω).2) =ᵐ[P] fun ω ↦ h (X ω).1)
    (hplan : IsOptimalPlan (P.map (fun ω ↦ (U ω, V ω)))
      (P.map (fun ω ↦ (X ω, (U ω, V ω))))) :
    ∃ f : ℝ → EReal, Monotone f ∧ Measurable f ∧
      (fun ω ↦ (X ω).2) =ᵐ[P] (fun ω ↦ (f (X ω).1).toReal) ∧
      IsEquilibrium P U V (fun ω ↦ (X ω).1 - U ω) f := by
  obtain ⟨h, hh_meas, hS_ae⟩ := hSR
  have hX_mem : X ∈ Xcal P (fun ω ↦ (U ω, V ω)) := ((isOptimalMap_def P _ X).1 hX_opt).1
  obtain ⟨hX_meas, _, ⟨fX, hfX_meas, hX_ae_Y⟩, _⟩ := (mem_Xcal_iff).1 hX_mem
  let Y : Ω → R2 := fun ω ↦ (U ω, V ω)
  let R : Ω → ℝ := fun ω ↦ (X ω).1
  let S : Ω → ℝ := fun ω ↦ (X ω).2
  let ν : Measure R2 := P.map Y
  let γ : Measure R4 := P.map (fun ω ↦ (X ω, Y ω))
  have hγ : γ ∈ Gamma ν := ((isOptimalPlan_def ν γ).1 hplan).1
  obtain ⟨G, hG, hsupp_le⟩ := ((theorem_1_equiv hγ).out 1 3).1 hplan
  obtain ⟨_, hsupp_eq⟩ := theorem_1_moreover hγ hG hsupp_le
  have hG_mono : IsMonotoneSet G := ((isMaximalMonotoneSet_def G).1 hG).1
  classical
  let f : ℝ → EReal := fun r ↦
    if r ∈ proj1 G then
      if (r, h r) ∈ G then (h r : EReal)
      else if BddBelow {x₂ : ℝ | (r, x₂) ∈ G} then
        ((sInf {x₂ : ℝ | (r, x₂) ∈ G} : ℝ) : EReal)
      else if BddAbove {x₂ : ℝ | (r, x₂) ∈ G} then
        ((sSup {x₂ : ℝ | (r, x₂) ∈ G} : ℝ) : EReal)
      else (0 : EReal)
    else if ∀ p ∈ proj1 G, r < p then ⊥
    else ⊤
  have hf_proj1 : ∀ r ∈ proj1 G, (r, (f r).toReal) ∈ G ∧ f r = ((f r).toReal : EReal) := by
    intro r hr
    let E : Set ℝ := {x₂ : ℝ | (r, x₂) ∈ G}
    have hE_ne : E.Nonempty := mem_proj1_iff.1 hr
    have hE_closed : IsClosed E := hG.isClosed.preimage (Continuous.prodMk_right r)
    have hE_ord : E.OrdConnected := by
      refine ⟨fun a ha b hb c hc ↦ ?_⟩
      refine ((isMaximalMonotoneSet_iff_pointwise G).1 hG).2 (r, c) fun z hz ↦ ?_
      rw [cost_apply]
      rcases lt_trichotomy z.1 r with hzr | rfl | hrz
      · have har := (isMonotoneSet_def G).1 hG_mono _ ha _ hz
        rw [cost_apply] at har
        have hza : z.2 ≤ a := by nlinarith
        nlinarith [hc.1]
      · simp
      · have hbr := (isMonotoneSet_def G).1 hG_mono _ hb _ hz
        rw [cost_apply] at hbr
        have hbz : b ≤ z.2 := by nlinarith
        nlinarith [hc.2]
    dsimp only [f]
    rw [ite_eq_left_iff.2 fun hna ↦ (hna hr).elim]
    split_ifs with h1 h2 h3
    · exact ⟨h1, by simp⟩
    · exact ⟨hE_closed.csInf_mem hE_ne h2, by simp⟩
    · exact ⟨hE_closed.csSup_mem hE_ne h3, by simp⟩
    · exact ⟨mem_univ_of_ordConnected_unbdd hE_ne hE_ord h2 h3 0, by simp⟩
  have hnot_proj1 : ∀ r ∉ proj1 G, (∀ p ∈ proj1 G, r < p) ∨ (∀ p ∈ proj1 G, p < r) := by
    intro r hr
    by_contra hboth; push Not at hboth
    obtain ⟨⟨p₁, hp₁, hle1⟩, ⟨p₂, hp₂, hle2⟩⟩ := hboth
    exact hr ((ordConnected_proj1 hG).out hp₁ hp₂ ⟨hle1, hle2⟩)
  have hf_left : ∀ {r}, (∀ p ∈ proj1 G, r < p) → f r = ⊥ := fun {r} hr ↦ by
    have hnot : r ∉ proj1 G := fun hm ↦ lt_irrefl r (hr r hm)
    dsimp only [f]
    rw [ite_eq_right_iff.2 fun hm ↦ (hnot hm).elim, ite_eq_left_iff.2 fun hl ↦ (hl hr).elim]
  have hf_right : ∀ {r}, (∀ p ∈ proj1 G, p < r) → f r = ⊤ := fun {r} hr ↦ by
    have hnot : r ∉ proj1 G := fun hm ↦ lt_irrefl r (hr r hm)
    have hnotl : ¬ (∀ p ∈ proj1 G, r < p) := fun hl ↦ by
      obtain ⟨p, hp⟩ := proj1_nonempty hG
      exact lt_irrefl p ((hr p hp).trans (hl p hp))
    dsimp only [f]
    rw [ite_eq_right_iff.2 fun hm ↦ (hnot hm).elim, ite_eq_right_iff.2 fun hl ↦ (hnotl hl).elim]
  have hf_mono : Monotone f := fun r₁ r₂ hr₁₂ ↦ by
    by_cases h1 : r₁ ∈ proj1 G
    · by_cases h2 : r₂ ∈ proj1 G
      · rcases eq_or_lt_of_le hr₁₂ with rfl | hlt
        · exact le_rfl
        · obtain ⟨hm1, he1⟩ := hf_proj1 r₁ h1
          obtain ⟨hm2, he2⟩ := hf_proj1 r₂ h2
          rw [he1, he2, EReal.coe_le_coe_iff]
          have hc := (isMonotoneSet_def G).1 hG_mono _ hm1 _ hm2
          rw [cost_apply] at hc
          nlinarith
      · have hright : ∀ p ∈ proj1 G, p < r₂ := (hnot_proj1 r₂ h2).resolve_left fun hl ↦
          not_le_of_gt (hl r₁ h1) hr₁₂
        rw [hf_right hright]
        exact le_top
    · rcases hnot_proj1 r₁ h1 with hleft | hright
      · rw [hf_left hleft]; exact bot_le
      · have hright2 : ∀ p ∈ proj1 G, p < r₂ := fun p hp ↦ (hright p hp).trans_le hr₁₂
        rw [hf_right hright, hf_right hright2]
  have hf_meas : Measurable f :=
    measurable_of_countable_not_continuousAt hf_mono.countable_not_continuousAt
  have hae_supp : ∀ᵐ ω ∂P, (X ω, Y ω) ∈ γ.support :=
    ae_mem_support_of_map (hX_meas.aemeasurable.prodMk (aemeasurable_pair hU hV))
  have hae_fR : ∀ᵐ ω ∂P, f (R ω) = (S ω : EReal) ∧ (R ω, S ω) ∈ G ∧
      (cost (R ω, S ω) (U ω, V ω) : EReal) = phiG G (U ω, V ω) := by
    filter_upwards [hae_supp, hS_ae] with ω hω hSh
    obtain ⟨heq_c, hArg⟩ := hsupp_eq (X ω, Y ω) hω
    have hXG : (R ω, S ω) ∈ G := (mem_ArgG_iff.1 hArg).1
    have hr_proj : R ω ∈ proj1 G := fst_mem_proj1 hXG
    have hRh : (R ω, h (R ω)) ∈ G := by
      have hSh' : S ω = h (R ω) := hSh
      rwa [← hSh']
    have hfR : f (R ω) = (S ω : EReal) := by
      dsimp only [f]
      rw [ite_eq_left_iff.2 fun hna ↦ (hna hr_proj).elim,
        ite_eq_left_iff.2 fun hna ↦ (hna hRh).elim]
      exact congrArg (Coe.coe : ℝ → EReal) hSh.symm
    exact ⟨hfR, hXG, heq_c⟩
  have hS_eq_fR : S =ᵐ[P] fun ω ↦ (f (R ω)).toReal :=
    hae_fR.mono fun ω ⟨hfR, _⟩ ↦ by simp only [hfR, EReal.toReal_coe]
  refine ⟨f, hf_mono, hf_meas, hS_eq_fR, ?_⟩
  have hQ_meas : ∃ g : ℝ × ℝ → ℝ, Measurable g ∧
      (fun ω ↦ R ω - U ω) =ᵐ[P] fun ω ↦ g (U ω, V ω) :=
    ⟨fun y ↦ (fX y).1 - y.1, (measurable_fst.comp hfX_meas).sub measurable_fst,
      hX_ae_Y.mono fun ω hω ↦ by
        dsimp only [R]
        rw [show (X ω).1 = (fX (U ω, V ω)).1 from congrArg Prod.fst hω]⟩
  have hRU_meas : Measurable (fun ω ↦ (R ω - U ω) + U ω) := by
    have hfun : (fun ω ↦ (R ω - U ω) + U ω) = Prod.fst ∘ X := funext fun ω ↦ sub_add_cancel _ _
    rw [hfun]
    exact measurable_fst.comp hX_meas
  have hce : P[V | MeasurableSpace.comap R inferInstance] =ᵐ[P] fun ω ↦ h (R ω) :=
    condExp_eq_comp_of_isOptimalMap hU hV hX_mem hh_meas hS_ae
  have heff : ∀ᵐ ω ∂P, f ((R ω - U ω) + U ω) =
      (P[V | MeasurableSpace.comap (fun ω ↦ (R ω - U ω) + U ω) inferInstance] ω : EReal) := by
    have hR_eq : (fun ω ↦ (R ω - U ω) + U ω) = R := funext fun ω ↦ sub_add_cancel (R ω) (U ω)
    rw [hR_eq]
    filter_upwards [hae_fR, hS_ae, hce] with ω ⟨hfR, _⟩ hSh hceω
    rw [sub_add_cancel, hfR, show S ω = h (R ω) from hSh, ← hceω]
  have hprof : ∀ᵐ ω ∂P, ∀ q : ℝ, (q : EReal) * ((V ω : EReal) - f (q + U ω)) ≤
      ((R ω - U ω : ℝ) : EReal) * ((V ω : EReal) - f ((R ω - U ω) + U ω)) := by
    filter_upwards [hae_fR] with ω ⟨hfR, _, hcost_eq⟩ q
    rw [sub_add_cancel, hfR]
    have hRHS : ((R ω - U ω : ℝ) : EReal) * ((V ω : EReal) - (S ω : EReal)) =
        -phiG G (U ω, V ω) := by
      have hcast : ((R ω - U ω : ℝ) : EReal) * ((V ω : EReal) - (S ω : EReal)) =
          ((-cost (R ω, S ω) (U ω, V ω) : ℝ) : EReal) := by
        norm_cast
        rw [cost_apply]
        ring
      rw [hcast, EReal.coe_neg, hcost_eq]
    rw [hRHS]
    have hdom : (U ω, V ω) ∈ domPhi G := by
      rw [mem_domPhi_iff, ← hcost_eq]; exact EReal.bot_lt_coe _
    have hU_cl : U ω ∈ closure (proj1 G) := (domPhi_subset_closure_proj_prod hG hdom).1
    let r : ℝ := q + U ω
    by_cases hr : r ∈ proj1 G
    · obtain ⟨hmG, hfr_eq⟩ := hf_proj1 r hr
      have hle_phi := phiG_le_cost (y := (U ω, V ω)) hmG
      have hLHS : (q : EReal) * ((V ω : EReal) - f r) =
          ((-cost (r, (f r).toReal) (U ω, V ω) : ℝ) : EReal) := by
        conv_lhs => rw [hfr_eq]
        norm_cast
        rw [cost_apply]
        dsimp only [r]; ring
      rw [hLHS, EReal.coe_neg]
      exact EReal.neg_le_neg_iff.2 hle_phi
    · have hRHS_nn : (0 : EReal) ≤ -phiG G (U ω, V ω) :=
        EReal.neg_nonneg.2 (phiG_nonpos hG _)
      rcases eq_or_ne q 0 with rfl | hq0
      · rw [EReal.coe_zero, EReal.zero_mul]; exact hRHS_nn
      · rcases hnot_proj1 r hr with hleft | hright
        · have hrU : r ≤ U ω :=
            closure_minimal (fun p hp ↦ (hleft p hp).le) isClosed_Ici hU_cl
          have hq_neg : q < 0 := lt_of_le_of_ne (by dsimp only [r] at hrU; linarith) hq0
          rw [hf_left hleft, EReal.sub_bot (EReal.coe_ne_bot _),
            EReal.coe_mul_top_of_neg hq_neg]
          exact bot_le
        · have hUr : U ω ≤ r :=
            closure_minimal (fun p hp ↦ (hright p hp).le) isClosed_Iic hU_cl
          have hq_pos : 0 < q := lt_of_le_of_ne (by dsimp only [r] at hUr; linarith) hq0.symm
          rw [hf_right hright, EReal.sub_top,
            EReal.mul_bot_of_pos (EReal.coe_pos.2 hq_pos)]
          exact bot_le
  exact (isEquilibrium_def P U V (fun ω ↦ R ω - U ω) f).2
    ⟨hQ_meas, hf_meas, hRU_meas, heff, hprof⟩

/-- **Lemma 13 (`\label{lem:13}`)**: for any pricing rule `f : ℝ → EReal`, there exists a maximal
monotone set `G ∈ 𝔐` such that `pricingDual f y ≤ φ_G(y)` for all `y ∈ ℝ²`. -/
theorem lemma_13 (f : ℝ → EReal) :
    ∃ G : Set (ℝ × ℝ), IsMaximalMonotoneSet G ∧ ∀ y : ℝ × ℝ, pricingDual f y ≤ phiG G y := by
  refine (lemma_9 (pricingDual_nonpos f)).2 fun y₀ y₁ t ht ↦ ?_
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · rw [sub_zero, EReal.coe_one, one_mul, EReal.coe_zero, zero_mul, add_zero, zero_mul,
      zero_mul, EReal.coe_zero]
    exact pricingDual_nonpos f y₀
  · rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · rw [sub_self, EReal.coe_zero, zero_mul, EReal.coe_one, one_mul, zero_add, mul_zero,
        zero_mul, EReal.coe_zero]
      exact pricingDual_nonpos f y₁
    · have ht1' : 0 < 1 - t := sub_pos.2 ht1
      rcases eq_or_ne y₀.1 y₁.1 with hy01 | hne
      · have hc0 : cost y₀ y₁ = 0 := by simp [cost_apply, hy01]
        rw [hc0, mul_zero, EReal.coe_zero]
        exact add_nonpos
          (mul_nonpos_of_nonneg_of_nonpos (EReal.coe_nonneg.2 ht1'.le) (pricingDual_nonpos f y₀))
          (mul_nonpos_of_nonneg_of_nonpos (EReal.coe_nonneg.2 ht0.le) (pricingDual_nonpos f y₁))
      · let r : ℝ := y₀.1 + t * (y₁.1 - y₀.1)
        have h0_le : pricingDual f y₀ ≤
            min (((y₀.1 - r : ℝ) : EReal) * ((y₀.2 : EReal) - f r)) 0 :=
          le_min (pricingDual_le f y₀ r) (pricingDual_nonpos f y₀)
        have h1_le : pricingDual f y₁ ≤
            min (((y₁.1 - r : ℝ) : EReal) * ((y₁.2 : EReal) - f r)) 0 :=
          le_min (pricingDual_le f y₁ r) (pricingDual_nonpos f y₁)
        have h_comb : ((1 - t : ℝ) : EReal) * pricingDual f y₀ + (t : EReal) * pricingDual f y₁ ≤
            ((1 - t : ℝ) : EReal) * min (((y₀.1 - r : ℝ) : EReal) * ((y₀.2 : EReal) - f r)) 0 +
              (t : EReal) * min (((y₁.1 - r : ℝ) : EReal) * ((y₁.2 : EReal) - f r)) 0 :=
          add_le_add
            (mul_le_mul_of_nonneg_left h0_le (EReal.coe_nonneg.2 ht1'.le))
            (mul_le_mul_of_nonneg_left h1_le (EReal.coe_nonneg.2 ht0.le))
        have hsign : (y₀.1 - r) * (y₁.1 - r) < 0 := by
          have hfac : (y₀.1 - r) * (y₁.1 - r) = -(t * (1 - t) * (y₁.1 - y₀.1) ^ 2) := by
            dsimp only [r]; ring
          rw [hfac, neg_lt_zero]
          exact mul_pos (mul_pos ht0 ht1') (sq_pos_of_ne_zero (sub_ne_zero.2 (Ne.symm hne)))
        refine h_comb.trans ?_
        induction f r using EReal.rec with
        | bot =>
          rw [EReal.sub_bot (EReal.coe_ne_bot _), EReal.sub_bot (EReal.coe_ne_bot _)]
          rcases mul_neg_iff.1 hsign with ⟨_, hneg1⟩ | ⟨hneg0, _⟩
          · have h2 : ((y₁.1 - r : ℝ) : EReal) * ⊤ = ⊥ := EReal.coe_mul_top_of_neg hneg1
            rw [h2, min_eq_left bot_le, EReal.mul_bot_of_pos (EReal.coe_pos.2 ht0), EReal.add_bot]
            exact bot_le
          · have h1 : ((y₀.1 - r : ℝ) : EReal) * ⊤ = ⊥ := EReal.coe_mul_top_of_neg hneg0
            rw [h1, min_eq_left bot_le,
              EReal.mul_bot_of_pos (EReal.coe_pos.2 ht1'), EReal.bot_add]
            exact bot_le
        | coe a =>
          have hm0 : min (((y₀.1 - r : ℝ) : EReal) * ((y₀.2 : EReal) - (a : EReal))) 0 ≤
              ((y₀.1 - r : ℝ) : EReal) * ((y₀.2 : EReal) - (a : EReal)) := min_le_left _ _
          have hm1 : min (((y₁.1 - r : ℝ) : EReal) * ((y₁.2 : EReal) - (a : EReal))) 0 ≤
              ((y₁.1 - r : ℝ) : EReal) * ((y₁.2 : EReal) - (a : EReal)) := min_le_left _ _
          refine (add_le_add
            (mul_le_mul_of_nonneg_left hm0 (EReal.coe_nonneg.2 ht1'.le))
            (mul_le_mul_of_nonneg_left hm1 (EReal.coe_nonneg.2 ht0.le))).trans_eq ?_
          norm_cast
          rw [cost_apply]
          dsimp only [r]; ring
        | top =>
          rw [EReal.sub_top, EReal.sub_top]
          rcases mul_neg_iff.1 hsign with ⟨hpos0, _⟩ | ⟨_, hpos1⟩
          · have h1 : ((y₀.1 - r : ℝ) : EReal) * ⊥ = ⊥ :=
              EReal.mul_bot_of_pos (EReal.coe_pos.2 hpos0)
            rw [h1, min_eq_left bot_le,
              EReal.mul_bot_of_pos (EReal.coe_pos.2 ht1'), EReal.bot_add]
            exact bot_le
          · have h2 : ((y₁.1 - r : ℝ) : EReal) * ⊥ = ⊥ :=
              EReal.mul_bot_of_pos (EReal.coe_pos.2 hpos1)
            rw [h2, min_eq_left bot_le, EReal.mul_bot_of_pos (EReal.coe_pos.2 ht0), EReal.add_bot]
            exact bot_le

end Lemma12And13

/-! ### 3. Lemma 14 and Theorem 6 (`lem:14`, `th:6`) -/

section Lemma14AndTheorem6

/-- **Lemma 14 (`\label{lem:14}`)**: given an equilibrium `(Q, f)` with `R = Q + U`,
`S = (f ∘ R).toReal`, and `R̃ = E[U | R]`, the pair `X = (R̃, S)` is an optimal map for `(21)`,
its joint law with `Y = (U, V)` is an optimal plan for `(5)`, and
`Q(f(Q + U) - V) = (R - U)(S - V) = (R̃ - U)(S - V)` almost surely. -/
theorem lemma_14 {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U V Q : Ω → ℝ} (hU : MemLp U 2 P) (hV : MemLp V 2 P) {f : ℝ → EReal}
    (heq : IsEquilibrium P U V Q f) :
    let R : Ω → ℝ := fun ω ↦ Q ω + U ω
    let S : Ω → ℝ := fun ω ↦ (f (R ω)).toReal
    let Rt : Ω → ℝ := P[U | MeasurableSpace.comap R Real.measurableSpace]
    let X : Ω → ℝ × ℝ := fun ω ↦ (Rt ω, S ω)
    X ∈ Xcal P (fun ω ↦ (U ω, V ω)) ∧
      IsOptimalMap P (fun ω ↦ (U ω, V ω)) X ∧
      IsOptimalPlan (P.map (fun ω ↦ (U ω, V ω)))
        (P.map (fun ω ↦ (X ω, (U ω, V ω)))) ∧
      ∀ᵐ ω ∂P,
        (Q ω : EReal) * (f (Q ω + U ω) - (V ω : EReal)) =
          (((R ω - U ω) * (S ω - V ω) : ℝ) : EReal) ∧
        (((R ω - U ω) * (S ω - V ω) : ℝ) : EReal) =
          (((Rt ω - U ω) * (S ω - V ω) : ℝ) : EReal) := by
  dsimp only
  let Y : Ω → R2 := fun ω ↦ (U ω, V ω)
  let R : Ω → ℝ := fun ω ↦ Q ω + U ω
  let S : Ω → ℝ := fun ω ↦ (f (R ω)).toReal
  let Rt : Ω → ℝ := P[U | comapM R]
  let X : Ω → R2 := fun ω ↦ (Rt ω, S ω)
  obtain ⟨⟨g, hg_meas, hQ_ae⟩, hf_meas, hR_meas, hfR_ae, _⟩ :=
    (isEquilibrium_def P U V Q f).1 heq
  have hprof := isEquilibrium_profit_eq_neg_cost heq
  have hmR : comapM R ≤ mΩ := hR_meas.comap_le
  have hS_ce : S =ᵐ[P] P[V | comapM R] :=
    hfR_ae.mono fun ω hω ↦ by dsimp only [S]; rw [hω, EReal.toReal_coe]
  have hRt_sm : StronglyMeasurable[comapM R] Rt := stronglyMeasurable_condExp
  have hRt_meas : Measurable Rt := (hRt_sm.mono hmR).measurable
  have hS_meas : Measurable S := hf_meas.ereal_toReal.comp hR_meas
  have hX_meas : Measurable X := hRt_meas.prodMk hS_meas
  have hRt_lp : MemLp Rt 2 P := hU.condExp one_le_two
  have hS_lp : MemLp S 2 P := (hV.condExp one_le_two).ae_eq hS_ce.symm
  have hX_lp : MemLp X 2 P := memLp_two_prod hRt_lp hS_lp
  obtain ⟨u_fun, hu_sm, hu_eq⟩ := hRt_sm.exists_eq_measurable_comp
  let fX : R2 → R2 := fun y ↦ (u_fun (g y + y.1), (f (g y + y.1)).toReal)
  have hfX_meas : Measurable fX :=
    (hu_sm.measurable.comp (hg_meas.add measurable_fst)).prodMk
      (hf_meas.ereal_toReal.comp (hg_meas.add measurable_fst))
  have hX_ae_Y : X =ᵐ[P] fX ∘ Y := hQ_ae.mono fun ω hω ↦ by
    dsimp only [X, S, fX, Y, Function.comp_apply]
    have hRω : R ω = g (U ω, V ω) + U ω := by dsimp only [R]; rw [hω]
    rw [hu_eq, Function.comp_apply, hRω]
  have hX_ce : P[Y | comapM X] =ᵐ[P] X := by
    have hmX : comapM X ≤ mΩ := hX_meas.comap_le
    have hX_mR : Measurable[comapM R] X :=
      hRt_sm.measurable.prodMk (hf_meas.ereal_toReal.comp (comap_measurable R))
    have hmXR : comapM X ≤ comapM R := measurable_iff_comap_le.1 hX_mR
    have hY_int : Integrable Y P := integrable_pair_of_memLp hU hV
    have hU_mX : P[U | comapM X] =ᵐ[P] Rt := by
      calc P[U | comapM X] =ᵐ[P] P[P[U | comapM R] | comapM X] :=
            (condExp_condExp_of_le hmXR hmR).symm
        _ = Rt := condExp_of_stronglyMeasurable hmX
            (measurable_fst.comp (comap_measurable X)).stronglyMeasurable
            (hRt_lp.integrable one_le_two)
    have hV_mX : P[V | comapM X] =ᵐ[P] S := by
      calc P[V | comapM X] =ᵐ[P] P[P[V | comapM R] | comapM X] :=
            (condExp_condExp_of_le hmXR hmR).symm
        _ =ᵐ[P] P[S | comapM X] := condExp_congr_ae hS_ce.symm
        _ = S := condExp_of_stronglyMeasurable hmX
            (measurable_snd.comp (comap_measurable X)).stronglyMeasurable
            (hS_lp.integrable one_le_two)
    have hc1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp_condExp_comm hY_int (m := comapM X)
    have hc2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp_condExp_comm hY_int (m := comapM X)
    filter_upwards [hc1, hc2, hU_mX, hV_mX] with ω h1 h2 huω hvω
    have h1' : (P[Y | comapM X] ω).1 = P[U | comapM X] ω := h1
    have h2' : (P[Y | comapM X] ω).2 = P[V | comapM X] ω := h2
    exact Prod.ext (h1'.trans huω) (h2'.trans hvω)
  have hX_mem : X ∈ Xcal P Y :=
    (mem_Xcal_iff).2 ⟨hX_meas, hX_lp, ⟨fX, hfX_meas, hX_ae_Y⟩, hX_ce⟩
  let E : ℕ → Set Ω := fun n ↦ {ω | |R ω| ≤ (n : ℝ)}
  have hE_mR : ∀ n, MeasurableSet[comapM R] (E n) := fun n ↦ by
    have hpre : E n = R ⁻¹' Set.Icc (-(n : ℝ)) (n : ℝ) := by
      ext ω; simp only [E, mem_ofPred_eq, mem_preimage, mem_Icc, abs_le]
    rw [hpre]
    exact (comap_measurable R) measurableSet_Icc
  have hE_m : ∀ n, MeasurableSet (E n) := fun n ↦ hmR _ (hE_mR n)
  have hSV_lp : MemLp (fun ω ↦ S ω - V ω) 2 P := hS_lp.sub hV
  have hSV_int : Integrable (fun ω ↦ S ω - V ω) P := hSV_lp.integrable one_le_two
  have h_ce_SV : P[fun ω ↦ S ω - V ω | comapM R] =ᵐ[P] 0 := by
    have h1 := condExp_sub (hS_lp.integrable one_le_two) (hV.integrable one_le_two) (comapM R)
    have h2 : P[S | comapM R] = S := condExp_of_stronglyMeasurable hmR
      (hf_meas.ereal_toReal.comp (comap_measurable R)).stronglyMeasurable
      (hS_lp.integrable one_le_two)
    filter_upwards [h1, hS_ce] with ω hsub hsce
    change P[S - V | comapM R] ω = 0
    rw [hsub, Pi.sub_apply, h2, ← hsce, sub_self]
  have hInt_R : ∀ n : ℕ, IntegrableOn (fun ω ↦ R ω * (S ω - V ω)) (E n) P ∧
      ∫ ω in E n, R ω * (S ω - V ω) ∂P = 0 := fun n ↦ by
    let Rn : Ω → ℝ := (E n).indicator R
    have hRn_sm : StronglyMeasurable[comapM R] Rn :=
      ((comap_measurable R).indicator (hE_mR n)).stronglyMeasurable
    have hRn_int : Integrable (fun ω ↦ Rn ω * (S ω - V ω)) P := by
      refine (hSV_int.norm.const_mul (n : ℝ)).mono'
        ((hRn_sm.mono hmR).aestronglyMeasurable.mul hSV_int.aestronglyMeasurable)
        (ae_of_all P fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      have hbd : |Rn ω| ≤ (n : ℝ) := by
        dsimp only [Rn]
        rw [Set.indicator_apply]
        split_ifs with hω
        · exact hω
        · simp
      exact mul_le_mul_of_nonneg_right hbd (abs_nonneg _)
    have hind_eq : (E n).indicator (fun ω ↦ R ω * (S ω - V ω)) =
        fun ω ↦ Rn ω * (S ω - V ω) := by
      ext ω; simp only [Rn, Set.indicator_apply]; split_ifs <;> ring
    have hon : IntegrableOn (fun ω ↦ R ω * (S ω - V ω)) (E n) P :=
      (integrable_indicator_iff (hE_m n)).1 (hind_eq ▸ hRn_int)
    have hpull := condExp_mul_of_stronglyMeasurable_left hRn_sm hRn_int hSV_int
    have hint0 : ∫ ω in E n, R ω * (S ω - V ω) ∂P = 0 := by
      rw [← integral_indicator (hE_m n), hind_eq, ← integral_condExp hmR]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hpull, h_ce_SV] with ω h1 h2
      change P[Rn * (fun ω ↦ S ω - V ω) | comapM R] ω = 0
      rw [h1, Pi.mul_apply, h2, Pi.zero_apply, mul_zero]
    exact ⟨hon, hint0⟩
  have hRtSV_int : Integrable (fun ω ↦ Rt ω * (S ω - V ω)) P := hRt_lp.integrable_mul hSV_lp
  have hInt_Rt : ∀ n : ℕ, ∫ ω in E n, Rt ω * (S ω - V ω) ∂P = 0 := fun n ↦ by
    have hpull := condExp_mul_of_stronglyMeasurable_left hRt_sm hRtSV_int hSV_int
    rw [← setIntegral_condExp hmR hRtSV_int (hE_mR n)]
    refine integral_eq_zero_of_ae (ae_restrict_of_ae ?_)
    filter_upwards [hpull, h_ce_SV] with ω h1 h2
    change P[Rt * (fun ω ↦ S ω - V ω) | comapM R] ω = 0
    rw [h1, Pi.mul_apply, h2, Pi.zero_apply, mul_zero]
  have hUSV_int : Integrable (fun ω ↦ U ω * (S ω - V ω)) P := hU.integrable_mul hSV_lp
  let cRS : Ω → ℝ := fun ω ↦ (R ω - U ω) * (S ω - V ω)
  have hcRS_split : cRS = fun ω ↦ R ω * (S ω - V ω) - U ω * (S ω - V ω) := by
    ext ω; dsimp only [cRS]; ring
  have hcRS_aem : AEStronglyMeasurable cRS P :=
    (hR_meas.aestronglyMeasurable.sub hU.aestronglyMeasurable).mul
      (hS_meas.aestronglyMeasurable.sub hV.aestronglyMeasurable)
  have hcRS_nonpos : ∀ᵐ ω ∂P, cRS ω ≤ 0 := by
    filter_upwards [hprof] with ω ⟨_, _, hdual⟩
    have hp := pricingDual_nonpos f (U ω, V ω)
    rw [hdual, EReal.coe_nonpos] at hp
    simpa only [cRS, cost_apply] using hp
  let posPart : Ω → ℝ := fun ω ↦ max (-cRS ω) 0
  have hpos_nn : ∀ ω, 0 ≤ posPart ω := fun ω ↦ le_max_right _ _
  have hpos_ae : ∀ᵐ ω ∂P, posPart ω = -cRS ω :=
    hcRS_nonpos.mono fun ω hω ↦ max_eq_left (neg_nonneg.2 hω)
  have hpos_aem : AEStronglyMeasurable posPart P :=
    (continuous_neg.max continuous_const).comp_aestronglyMeasurable hcRS_aem
  have hcX_eq : (fun ω ↦ cost (X ω) (Y ω)) = fun ω ↦ Rt ω * (S ω - V ω) - U ω * (S ω - V ω) := by
    ext ω; simp only [cost_apply, X, Y]; ring
  have hcX_int : Integrable (fun ω ↦ cost (X ω) (Y ω)) P :=
    hcX_eq ▸ (hRtSV_int.sub hUSV_int)
  have hInt_En_eq : ∀ n : ℕ, ∫ ω in E n, cRS ω ∂P = ∫ ω in E n, cost (X ω) (Y ω) ∂P := fun n ↦ by
    have h1 : ∫ ω in E n, cRS ω ∂P = -∫ ω in E n, U ω * (S ω - V ω) ∂P := by
      rw [hcRS_split, integral_sub (hInt_R n).1 hUSV_int.integrableOn, (hInt_R n).2, zero_sub]
    have h2 : ∫ ω in E n, cost (X ω) (Y ω) ∂P = -∫ ω in E n, U ω * (S ω - V ω) ∂P := by
      rw [hcX_eq, integral_sub hRtSV_int.integrableOn hUSV_int.integrableOn, hInt_Rt n, zero_sub]
    exact h1.trans h2.symm
  have hlint_En : ∀ n : ℕ,
      ∫⁻ ω, ENNReal.ofReal ((E n).indicator posPart ω) ∂P =
        ENNReal.ofReal (-∫ ω in E n, cost (X ω) (Y ω) ∂P) := fun n ↦ by
    have hcRS_on : IntegrableOn cRS (E n) P := by
      rw [hcRS_split]; exact (hInt_R n).1.sub hUSV_int.integrableOn
    have hind_int : Integrable ((E n).indicator (fun ω ↦ -cRS ω)) P :=
      (integrable_indicator_iff (hE_m n)).2 hcRS_on.neg
    have hind_ae : (E n).indicator posPart =ᵐ[P] (E n).indicator (fun ω ↦ -cRS ω) :=
      hpos_ae.mono fun ω hω ↦ by simp only [Set.indicator_apply]; split_ifs <;> simp [hω]
    have hind_nn : ∀ᵐ ω ∂P, 0 ≤ (E n).indicator (fun ω ↦ -cRS ω) ω :=
      hind_ae.symm.mono fun ω hω ↦ by
        rw [hω]; exact Set.indicator_nonneg (fun _ _ ↦ hpos_nn _) _
    calc ∫⁻ ω, ENNReal.ofReal ((E n).indicator posPart ω) ∂P
        = ∫⁻ ω, ENNReal.ofReal ((E n).indicator (fun ω ↦ -cRS ω) ω) ∂P :=
          lintegral_congr_ae (hind_ae.mono fun ω hω ↦ by dsimp only; rw [hω])
      _ = ENNReal.ofReal (∫ ω, (E n).indicator (fun ω ↦ -cRS ω) ω ∂P) :=
          (ofReal_integral_eq_lintegral_ofReal hind_int hind_nn).symm
      _ = ENNReal.ofReal (-∫ ω in E n, cost (X ω) (Y ω) ∂P) := by
          rw [integral_indicator (hE_m n), integral_neg, hInt_En_eq n]
  have hE_lim : ∀ ω, ∀ᶠ n in atTop, ω ∈ E n := fun ω ↦ by
    obtain ⟨N, hN⟩ := exists_nat_ge |R ω|
    refine Filter.eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩
    exact hN.trans (Nat.cast_le.2 hn)
  have ht_pos_lint : Tendsto (fun n ↦ ∫⁻ ω, ENNReal.ofReal ((E n).indicator posPart ω) ∂P) atTop
      (𝓝 (∫⁻ ω, ENNReal.ofReal (posPart ω) ∂P)) := by
    refine lintegral_tendsto_of_tendsto_of_monotone ?_ ?_ ?_
    · exact fun n ↦ (hpos_aem.indicator (hE_m n)).aemeasurable.ennreal_ofReal
    · refine ae_of_all P fun ω m n hmn ↦ ENNReal.ofReal_le_ofReal ?_
      by_cases hm : ω ∈ E m
      · have hm' : |R ω| ≤ (m : ℝ) := hm
        have hn : ω ∈ E n := show |R ω| ≤ (n : ℝ) from hm'.trans (Nat.cast_le.2 hmn)
        rw [Set.indicator_of_mem hm, Set.indicator_of_mem hn]
      · rw [Set.indicator_of_notMem hm]
        exact Set.indicator_nonneg (fun _ _ ↦ hpos_nn _) _
    · refine ae_of_all P fun ω ↦ tendsto_const_nhds.congr' ?_
      filter_upwards [hE_lim ω] with n hn
      rw [Set.indicator_of_mem hn]
  have ht_cost : Tendsto (fun n ↦ ∫ ω in E n, cost (X ω) (Y ω) ∂P) atTop
      (𝓝 (∫ ω, cost (X ω) (Y ω) ∂P)) := by
    simp_rw [← integral_indicator (hE_m _)]
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ ‖cost (X ω) (Y ω)‖)
      (fun n ↦ hcX_int.aestronglyMeasurable.indicator (hE_m n)) hcX_int.norm
      (fun n ↦ ae_of_all P fun ω ↦ ?_) (ae_of_all P fun ω ↦ tendsto_const_nhds.congr' ?_)
    · rw [Set.indicator_apply]; split_ifs
      · exact le_rfl
      · simp only [norm_zero]; exact norm_nonneg _
    · filter_upwards [hE_lim ω] with n hn
      rw [Set.indicator_of_mem hn]
  have ht_rhs : Tendsto (fun n ↦ ENNReal.ofReal (-∫ ω in E n, cost (X ω) (Y ω) ∂P)) atTop
      (𝓝 (ENNReal.ofReal (-∫ ω, cost (X ω) (Y ω) ∂P))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht_cost.neg
  have hlint_pos : ∫⁻ ω, ENNReal.ofReal (posPart ω) ∂P =
      ENNReal.ofReal (-∫ ω, cost (X ω) (Y ω) ∂P) :=
    tendsto_nhds_unique (ht_pos_lint.congr fun n ↦ hlint_En n) ht_rhs
  have hcost_nonpos : ∫ ω, cost (X ω) (Y ω) ∂P ≤ 0 := by
    refine le_of_tendsto ht_cost (Eventually.of_forall fun n ↦ ?_)
    rw [← hInt_En_eq n]
    exact integral_nonpos_of_ae (ae_restrict_of_ae hcRS_nonpos)
  let ν : Measure R2 := P.map Y
  let γ : Measure R4 := P.map (fun ω ↦ (X ω, Y ω))
  have hγ : γ ∈ Gamma ν := mem_Gamma_of_mem_Xcal hU hV hX_mem
  obtain ⟨G, hG, hle_G⟩ := lemma_13 f
  have hle_enn : ∀ᵐ ω ∂P, (-phiG G (Y ω)).toENNReal ≤ ENNReal.ofReal (posPart ω) := by
    filter_upwards [hprof, hpos_ae] with ω ⟨_, _, hdual⟩ hpos
    have h1 : (cRS ω : EReal) ≤ phiG G (Y ω) := by
      have hcost_eq : cost (R ω, S ω) (U ω, V ω) = cRS ω := by simp [cost_apply, cRS]
      rw [← hcost_eq, ← hdual]
      exact hle_G (U ω, V ω)
    have h2 : -phiG G (Y ω) ≤ (posPart ω : EReal) := by
      rw [hpos, EReal.coe_neg]
      exact EReal.neg_le_neg_iff.2 h1
    have h3 := EReal.toENNReal_le_toENNReal h2
    rwa [EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe] at h3
  have hlint_phi_le : ∫⁻ y, (-phiG G y).toENNReal ∂ν ≤ ∫⁻ ω, ENNReal.ofReal (posPart ω) ∂P := by
    dsimp only [ν]
    rw [lintegral_map' (f := fun y : R2 ↦ (-phiG G y).toENNReal)
      (measurable_phiG G).neg.ereal_toENNReal.aemeasurable
      (aemeasurable_pair hU hV : AEMeasurable Y P)]
    exact lintegral_mono_ae hle_enn
  have hint_gamma_eq : ∫ z, cost z.1 z.2 ∂γ = ∫ ω, cost (X ω) (Y ω) ∂P :=
    integral_map_cost_eq hU hV hX_meas
  have hgamma_le_phi : ((∫ z, cost z.1 z.2 ∂γ : ℝ) : EReal) ≤ negERealIntegral ν (phiG G) := by
    rw [hint_gamma_eq, negERealIntegral_def]
    have hneg_nn : 0 ≤ -∫ ω, cost (X ω) (Y ω) ∂P := neg_nonneg.2 hcost_nonpos
    have hlhs_eq : ((∫ ω, cost (X ω) (Y ω) ∂P : ℝ) : EReal) =
        -((ENNReal.ofReal (-∫ ω, cost (X ω) (Y ω) ∂P) : ℝ≥0∞) : EReal) := by
      rw [EReal.coe_ennreal_ofReal, max_eq_left hneg_nn, ← EReal.coe_neg, neg_neg]
    rw [hlhs_eq, ← hlint_pos, EReal.neg_le_neg_iff, EReal.coe_ennreal_le_coe_ennreal_iff]
    exact hlint_phi_le
  obtain ⟨hduality_eq, hplan, _, hsupp_eq⟩ := lemma_8 hγ hG hgamma_le_phi
  have hopt_map : IsOptimalMap P Y X := isOptimalMap_of_isOptimalPlan hU hV hX_mem hplan
  have hlint_eq : ∫⁻ ω, (-phiG G (Y ω)).toENNReal ∂P =
      ∫⁻ ω, ENNReal.ofReal (posPart ω) ∂P := by
    have h1 := hduality_eq
    rw [hint_gamma_eq, negERealIntegral_def] at h1
    have hneg_nn : 0 ≤ -∫ ω, cost (X ω) (Y ω) ∂P := neg_nonneg.2 hcost_nonpos
    have hlhs_eq : ((∫ ω, cost (X ω) (Y ω) ∂P : ℝ) : EReal) =
        -((ENNReal.ofReal (-∫ ω, cost (X ω) (Y ω) ∂P) : ℝ≥0∞) : EReal) := by
      rw [EReal.coe_ennreal_ofReal, max_eq_left hneg_nn, ← EReal.coe_neg, neg_neg]
    dsimp only [ν] at h1
    rw [hlhs_eq, ← hlint_pos, neg_inj, EReal.coe_ennreal_eq_coe_ennreal_iff,
      lintegral_map' (f := fun y : R2 ↦ (-phiG G y).toENNReal)
        (measurable_phiG G).neg.ereal_toENNReal.aemeasurable
        (aemeasurable_pair hU hV : AEMeasurable Y P)] at h1
    exact h1.symm
  have hae_enn_eq : (fun ω ↦ (-phiG G (Y ω)).toENNReal) =ᵐ[P]
      fun ω ↦ ENNReal.ofReal (posPart ω) :=
    ae_eq_of_ae_le_of_lintegral_le hle_enn
      (ne_top_of_le_ne_top (hlint_pos ▸ ENNReal.ofReal_ne_top) hlint_eq.le)
      (hpos_aem.aemeasurable.ennreal_ofReal) hlint_eq.ge
  have hae_phi_cRS : ∀ᵐ ω ∂P, phiG G (Y ω) = (cRS ω : EReal) := by
    filter_upwards [hae_enn_eq, hprof, hpos_ae, hcRS_nonpos] with ω henn ⟨_, _, hdual⟩ hpos hc_np
    have hcost_eq : cost (R ω, S ω) (U ω, V ω) = cRS ω := by simp [cost_apply, cRS]
    have hle_phi : (cRS ω : EReal) ≤ phiG G (Y ω) := by
      rw [← hcost_eq, ← hdual]; exact hle_G (U ω, V ω)
    have hnbot : phiG G (Y ω) ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hle_phi
    have hntop : phiG G (Y ω) ≠ ⊤ := phiG_ne_top hG.nonempty (Y ω)
    have henn' : ENNReal.ofReal (-(phiG G (Y ω)).toReal) = ENNReal.ofReal (-cRS ω) := by
      have heq1 : (-phiG G (Y ω)).toENNReal = ENNReal.ofReal (-(phiG G (Y ω)).toReal) := by
        conv_lhs => rw [← EReal.coe_toReal hntop hnbot, ← EReal.coe_neg]
        rw [EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]
      rw [← heq1, ← hpos]; exact henn
    have hnp_phi : 0 ≤ -(phiG G (Y ω)).toReal :=
      neg_nonneg.2 (EReal.toReal_nonpos (phiG_nonpos hG (Y ω)))
    have hnp_c : 0 ≤ -cRS ω := neg_nonneg.2 hc_np
    have hreal : -(phiG G (Y ω)).toReal = -cRS ω := by
      have := congrArg ENNReal.toReal henn'
      rwa [ENNReal.toReal_ofReal hnp_phi, ENNReal.toReal_ofReal hnp_c] at this
    rw [← EReal.coe_toReal hntop hnbot, EReal.coe_eq_coe_iff]
    linarith
  have hae_supp : ∀ᵐ ω ∂P, (X ω, Y ω) ∈ γ.support :=
    ae_mem_support_of_map (hX_meas.aemeasurable.prodMk (aemeasurable_pair hU hV))
  refine ⟨hX_mem, hopt_map, hplan, ?_⟩
  filter_upwards [hfR_ae, hae_phi_cRS, hae_supp] with ω hω_eff hω_phi hω_supp
  have hSω : f (Q ω + U ω) = (S ω : EReal) := by dsimp only [R, S]; rw [hω_eff, EReal.toReal_coe]
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [hSω]
    norm_cast
    dsimp only [R, S]
    ring
  · have hX_phi := (hsupp_eq (X ω, Y ω) hω_supp).1
    have hc_eq : (cRS ω : EReal) = (cost (X ω) (Y ω) : EReal) := by
      rw [← hω_phi, hX_phi]
    rw [EReal.coe_eq_coe_iff] at hc_eq
    have hc_eq' : ((R ω - U ω) * (S ω - V ω)) = ((Rt ω - U ω) * (S ω - V ω)) := by
      simpa only [cRS, cost_apply, X, Y] using hc_eq
    exact congrArg (fun z : ℝ ↦ (z : EReal)) hc_eq'

/-- **Theorem 6 (`\label{th:6}`)**: an equilibrium `(Q, f)` exists iff there is an optimal map
`X` for `(21)` whose joint law with `Y = (U, V)` is an optimal plan for `(5)`. In any
equilibrium, insider profit equals `-φ_G(U, V)` almost surely for every dual maximizer `G`, and
when equilibrium exists it is realized by a monotone pricing rule `f` and an optimal map
`X = (R, S)`. -/
theorem theorem_6 {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U V : Ω → ℝ} (hU : MemLp U 2 P) (hV : MemLp V 2 P) :
    let Y : Ω → ℝ × ℝ := fun ω ↦ (U ω, V ω)
    ((∃ Q f, IsEquilibrium P U V Q f) ↔
      ∃ X, IsOptimalMap P Y X ∧
        IsOptimalPlan (P.map Y) (P.map (fun ω ↦ (X ω, Y ω)))) ∧
    (∀ Q f G, IsEquilibrium P U V Q f → IsDualMaximizer (P.map Y) G →
      ∀ᵐ ω ∂P,
        (Q ω : EReal) * ((V ω : EReal) - f (Q ω + U ω)) = -phiG G (U ω, V ω)) ∧
    ((∃ X, IsOptimalMap P Y X ∧
        IsOptimalPlan (P.map Y) (P.map (fun ω ↦ (X ω, Y ω)))) →
      ∃ Q f X, IsEquilibrium P U V Q f ∧ Monotone f ∧ IsOptimalMap P Y X ∧
        IsOptimalPlan (P.map Y) (P.map (fun ω ↦ (X ω, Y ω))) ∧
        ∀ᵐ ω ∂P, Q ω + U ω = (X ω).1 ∧ (f (Q ω + U ω)).toReal = (X ω).2) := by
  dsimp only
  let Y : Ω → R2 := fun ω ↦ (U ω, V ω)
  let ν : Measure R2 := P.map Y
  have hY_ae : AEMeasurable Y P := aemeasurable_pair hU hV
  have _ : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hY_ae).2 inferInstance
  have hν : TauCeti.HasFiniteMoment 2 ν := by
    have hY_lp : MemLp Y 2 P := memLp_two_prod hU hV
    have hν_lp : MemLp (id : R2 → R2) 2 ν :=
      (memLp_map_measure_iff measurable_id.aestronglyMeasurable hY_ae).2 hY_lp
    exact TauCeti.hasFiniteMoment_def.2 ⟨0, hν_lp.congr_eNorm
      measurable_edist_right.aestronglyMeasurable
      (.of_forall fun _ ↦ by simp [eDist_eq_eNorm_sub])⟩
  have hPart3 :
      (∃ X, IsOptimalMap P Y X ∧ IsOptimalPlan ν (P.map (fun ω ↦ (X ω, Y ω)))) →
        ∃ Q f X, IsEquilibrium P U V Q f ∧ Monotone f ∧ IsOptimalMap P Y X ∧
          IsOptimalPlan ν (P.map (fun ω ↦ (X ω, Y ω))) ∧
          ∀ᵐ ω ∂P, Q ω + U ω = (X ω).1 ∧ (f (Q ω + U ω)).toReal = (X ω).2 := by
    rintro ⟨X, hX_opt, hplan⟩
    have hX_mem : X ∈ Xcal P Y := ((isOptimalMap_def P Y X).1 hX_opt).1
    obtain ⟨hX_meas, hX_lp, ⟨fX, hfX_meas, hX_ae_Y⟩, hX_ce⟩ := (mem_Xcal_iff).1 hX_mem
    let R : Ω → ℝ := fun ω ↦ (X ω).1
    let S : Ω → ℝ := fun ω ↦ (X ω).2
    let St : Ω → ℝ := P[V | comapM R]
    let Xt : Ω → R2 := fun ω ↦ (R ω, St ω)
    have hR_meas : Measurable R := measurable_fst.comp hX_meas
    have hmX : comapM X ≤ mΩ := hX_meas.comap_le
    have hmR : comapM R ≤ mΩ := hR_meas.comap_le
    have hmRX : comapM R ≤ comapM X :=
      MeasurableSpace.comap_le_comap_of_eq_comp Prod.fst measurable_fst rfl
    have hSt_sm : StronglyMeasurable[comapM R] St := stronglyMeasurable_condExp
    have hSt_meas : Measurable St := (hSt_sm.mono hmR).measurable
    have hXt_meas : Measurable Xt := hR_meas.prodMk hSt_meas
    have hR_lp : MemLp R 2 P := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp_memLp' hX_lp
    have hS_lp : MemLp S 2 P := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp_memLp' hX_lp
    have hSt_lp : MemLp St 2 P := hV.condExp one_le_two
    have hXt_lp : MemLp Xt 2 P := memLp_two_prod hR_lp hSt_lp
    obtain ⟨s_fun, hs_sm, hs_eq⟩ := hSt_sm.exists_eq_measurable_comp
    let fXt : R2 → R2 := fun y ↦ ((fX y).1, s_fun (fX y).1)
    have hfXt_meas : Measurable fXt :=
      (measurable_fst.comp hfX_meas).prodMk (hs_sm.measurable.comp (measurable_fst.comp hfX_meas))
    have hXt_ae_Y : Xt =ᵐ[P] fXt ∘ Y := hX_ae_Y.mono fun ω hω ↦ by
      dsimp only [Xt, fXt, Function.comp_apply]
      have hRω : R ω = (fX (Y ω)).1 := congrArg Prod.fst hω
      change (R ω, St ω) = ((fX (Y ω)).1, s_fun (fX (Y ω)).1)
      rw [hs_eq, Function.comp_apply, hRω]
    have hm_eq : comapM Xt = comapM R := by
      refine le_antisymm ?_
        (MeasurableSpace.comap_le_comap_of_eq_comp Prod.fst measurable_fst rfl)
      exact measurable_iff_comap_le.1 ((comap_measurable R).prodMk hSt_sm.measurable)
    have hY_int : Integrable Y P := integrable_pair_of_memLp hU hV
    have hU_mX : P[U | comapM X] =ᵐ[P] R := by
      have hc := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp_condExp_comm hY_int (m := comapM X)
      filter_upwards [hc, hX_ce] with ω h1 h2
      have h1' : (P[Y | comapM X] ω).1 = P[U | comapM X] ω := h1
      exact h1'.symm.trans (congrArg Prod.fst h2)
    have hXt_ce : P[Y | comapM Xt] =ᵐ[P] Xt := by
      have hmXt : comapM Xt ≤ mΩ := hXt_meas.comap_le
      have hU_mXt : P[U | comapM Xt] =ᵐ[P] R := by
        have hmXtX : comapM Xt ≤ comapM X := hm_eq.le.trans hmRX
        calc P[U | comapM Xt] =ᵐ[P] P[P[U | comapM X] | comapM Xt] :=
              (condExp_condExp_of_le hmXtX hmX).symm
          _ =ᵐ[P] P[R | comapM Xt] := condExp_congr_ae hU_mX
          _ = R := condExp_of_stronglyMeasurable hmXt
              (measurable_fst.comp (comap_measurable Xt)).stronglyMeasurable
              (hR_lp.integrable one_le_two)
      have hV_mXt : P[V | comapM Xt] = St := by
        change P[V | comapM Xt] = P[V | comapM R]
        rw [hm_eq]
      have hc1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp_condExp_comm hY_int (m := comapM Xt)
      have hc2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp_condExp_comm hY_int (m := comapM Xt)
      filter_upwards [hc1, hc2, hU_mXt] with ω h1 h2 huω
      have h1' : (P[Y | comapM Xt] ω).1 = P[U | comapM Xt] ω := h1
      have h2' : (P[Y | comapM Xt] ω).2 = P[V | comapM Xt] ω := h2
      exact Prod.ext (h1'.trans huω) (h2'.trans (congrFun hV_mXt ω))
    have hXt_mem : Xt ∈ Xcal P Y :=
      (mem_Xcal_iff).2 ⟨hXt_meas, hXt_lp, ⟨fXt, hfXt_meas, hXt_ae_Y⟩, hXt_ce⟩
    have hcost_diff_int : ∫ ω, (cost (X ω) (Y ω) - cost (Xt ω) (Y ω)) ∂P = 0 := by
      have hsplit : (fun ω ↦ cost (X ω) (Y ω) - cost (Xt ω) (Y ω)) =
          fun ω ↦ (S ω - St ω) * (R ω - U ω) := by
        ext ω; simp only [cost_apply, Xt, Y, R, S]; ring
      rw [hsplit]
      have hSS_sm : StronglyMeasurable[comapM X] (fun ω ↦ S ω - St ω) := by
        have hS_mX : Measurable[comapM X] S := measurable_snd.comp (comap_measurable X)
        have hSt_mX : Measurable[comapM X] St := hSt_sm.measurable.mono hmRX le_rfl
        exact (hS_mX.sub hSt_mX).stronglyMeasurable
      have hRU_lp : MemLp (fun ω ↦ R ω - U ω) 2 P := hR_lp.sub hU
      have hSS_lp : MemLp (fun ω ↦ S ω - St ω) 2 P := hS_lp.sub hSt_lp
      have hprod_int : Integrable (fun ω ↦ (S ω - St ω) * (R ω - U ω)) P :=
        hSS_lp.integrable_mul hRU_lp
      have hpull := condExp_mul_of_stronglyMeasurable_left hSS_sm hprod_int
        (hRU_lp.integrable one_le_two)
      have hce_RU : P[fun ω ↦ R ω - U ω | comapM X] =ᵐ[P] 0 := by
        have h1 := condExp_sub (hR_lp.integrable one_le_two) (hU.integrable one_le_two) (comapM X)
        have h2 : P[R | comapM X] = R := condExp_of_stronglyMeasurable hmX
          (measurable_fst.comp (comap_measurable X)).stronglyMeasurable
          (hR_lp.integrable one_le_two)
        filter_upwards [h1, hU_mX] with ω hsub hu
        change P[R - U | comapM X] ω = 0
        rw [hsub, Pi.sub_apply, h2, hu, sub_self]
      rw [← integral_condExp hmX]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hpull, hce_RU] with ω h1 h2
      change P[(fun ω ↦ S ω - St ω) * (fun ω ↦ R ω - U ω) | comapM X] ω = 0
      rw [h1, Pi.mul_apply, h2, Pi.zero_apply, mul_zero]
    have hcost_X : (fun ω ↦ cost (X ω) (Y ω)) = fun ω ↦ (R ω - U ω) * (S ω - V ω) := by
      ext ω; simp only [cost_apply, R, S, Y]
    have hcost_Xt : (fun ω ↦ cost (Xt ω) (Y ω)) = fun ω ↦ (R ω - U ω) * (St ω - V ω) := by
      ext ω; simp only [cost_apply, Xt, Y]
    have hcX_int : Integrable (fun ω ↦ cost (X ω) (Y ω)) P :=
      hcost_X ▸ (hR_lp.sub hU).integrable_mul (hS_lp.sub hV)
    have hcXt_int : Integrable (fun ω ↦ cost (Xt ω) (Y ω)) P :=
      hcost_Xt ▸ (hR_lp.sub hU).integrable_mul (hSt_lp.sub hV)
    have hcost_eq : ∫ ω, cost (Xt ω) (Y ω) ∂P = ∫ ω, cost (X ω) (Y ω) ∂P := by
      have hsub := integral_sub hcX_int hcXt_int
      change ∫ ω, (cost (X ω) (Y ω) - cost (Xt ω) (Y ω)) ∂P =
        ∫ ω, cost (X ω) (Y ω) ∂P - ∫ ω, cost (Xt ω) (Y ω) ∂P at hsub
      linarith
    have hXt_opt : IsOptimalMap P Y Xt := by
      refine (isOptimalMap_def P Y Xt).2 ⟨hXt_mem, fun X' hX' ↦ ?_⟩
      rw [hcost_eq]
      exact ((isOptimalMap_def P Y X).1 hX_opt).2 X' hX'
    have hXt_plan : IsOptimalPlan ν (P.map (fun ω ↦ (Xt ω, Y ω))) := by
      refine (isOptimalPlan_def ν _).2 ⟨mem_Gamma_of_mem_Xcal hU hV hXt_mem, fun ζ hζ ↦ ?_⟩
      rw [integral_map_cost_eq hU hV hXt_meas, hcost_eq, ← integral_map_cost_eq hU hV hX_meas]
      exact ((isOptimalPlan_def ν _).1 hplan).2 ζ hζ
    have hSR_xt : ∃ h : ℝ → ℝ, Measurable h ∧ (fun ω ↦ (Xt ω).2) =ᵐ[P] fun ω ↦ h (Xt ω).1 :=
      ⟨s_fun, hs_sm.measurable, ae_of_all P fun ω ↦ by
        change St ω = s_fun (R ω); rw [hs_eq, Function.comp_apply]⟩
    obtain ⟨f, hf_mono, _, hS_fR, heq⟩ := lemma_12 hU hV hXt_opt hSR_xt hXt_plan
    refine ⟨fun ω ↦ (Xt ω).1 - U ω, f, Xt, heq, hf_mono, hXt_opt, hXt_plan, ?_⟩
    filter_upwards [hS_fR] with ω hω
    exact ⟨sub_add_cancel _ _, by rw [sub_add_cancel]; exact hω.symm⟩
  refine ⟨?_, ?_, hPart3⟩
  · constructor
    · rintro ⟨Q, f, heq⟩
      exact ⟨_, (lemma_14 hU hV heq).2.1, (lemma_14 hU hV heq).2.2.1⟩
    · intro hex
      obtain ⟨Q, f, _, heq, _⟩ := hPart3 hex
      exact ⟨Q, f, heq⟩
  · intro Q f G heq hdual
    have hprof := isEquilibrium_profit_eq_neg_cost heq
    obtain ⟨hX_mem, _, hplan, h30⟩ := lemma_14 hU hV heq
    let Rt : Ω → ℝ := P[U | comapM (fun ω ↦ Q ω + U ω)]
    let S : Ω → ℝ := fun ω ↦ (f (Q ω + U ω)).toReal
    let X : Ω → R2 := fun ω ↦ (Rt ω, S ω)
    let γ : Measure R4 := P.map (fun ω ↦ (X ω, Y ω))
    have hγ : γ ∈ Gamma ν := mem_Gamma_of_mem_Xcal hU hV hX_mem
    have hG : IsMaximalMonotoneSet G := ((isDualMaximizer_def ν G).1 hdual).1
    have hchar := (theorem_2_char hν hγ hG).1 ⟨hplan, hdual⟩
    have hX_meas : Measurable X := ((mem_Xcal_iff).1 hX_mem).1
    have hae_supp : ∀ᵐ ω ∂P, (X ω, Y ω) ∈ γ.support :=
      ae_mem_support_of_map (hX_meas.aemeasurable.prodMk hY_ae)
    filter_upwards [hprof, h30, hae_supp] with ω ⟨_, hprof_eq, _⟩ ⟨_, h2⟩ hsupp
    have hcost_phi := hchar (X ω, Y ω) hsupp
    have h2' : (cost (Q ω + U ω, S ω) (U ω, V ω) : EReal) = (cost (X ω) (Y ω) : EReal) := by
      simpa only [cost_apply, S, Rt, X, Y] using h2
    rw [hprof_eq, EReal.coe_neg, h2', hcost_phi]

end Lemma14AndTheorem6

/-! ### 4. Lemma 15 (`lem:15`) -/

section Lemma15

/-- **Lemma 15 (`\label{lem:15}`)**: for any pricing rule `f : ℝ → EReal`, there exists a
countable set `A ⊂ ℝ` such that whenever `u, v ∉ A` and `pricingDual f (u, v) = 0`, we have
`f⁻¹(v) = {u}`. -/
theorem lemma_15 (f : ℝ → EReal) :
    ∃ A : Set ℝ, A.Countable ∧
      ∀ u v : ℝ, u ∉ A → v ∉ A → pricingDual f (u, v) = 0 →
        {r : ℝ | f r = (v : EReal)} = {u} := by
  let g : ℝ → EReal := fun u ↦ ⨆ (r : ℝ) (_ : r < u), f r
  let h : ℝ → EReal := fun u ↦ ⨅ (r : ℝ) (_ : u < r), f r
  have hg_mono : Monotone g := fun u₁ u₂ hu ↦
    iSup₂_le fun r hr ↦ le_iSup₂_of_le r (hr.trans_le hu) le_rfl
  have hh_mono : Monotone h := fun u₁ u₂ hu ↦
    le_iInf₂ fun r hr ↦ iInf₂_le r (hu.trans_lt hr)
  let A₁ : Set ℝ := {u | ¬ ContinuousAt g u}
  let A₂ : Set ℝ := {u | ¬ ContinuousAt h u}
  let A₃ : Set ℝ := {v | ({u | g u = (v : EReal)}).Nontrivial}
  let A₄ : Set ℝ := {v | ({u | h u = (v : EReal)}).Nontrivial}
  have hA₁ : A₁.Countable := hg_mono.countable_not_continuousAt
  have hA₂ : A₂.Countable := hh_mono.countable_not_continuousAt
  have hA₃ : A₃.Countable := by
    refine ((hg_mono.countable_setOfPred_two_preimages).preimage EReal.coe_injective).mono ?_
    rintro v ⟨u₁, hu₁, u₂, hu₂, hne⟩
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact ⟨u₁, u₂, hlt, hu₁, hu₂⟩
    · exact ⟨u₂, u₁, hlt, hu₂, hu₁⟩
  have hA₄ : A₄.Countable := by
    refine ((hh_mono.countable_setOfPred_two_preimages).preimage EReal.coe_injective).mono ?_
    rintro v ⟨u₁, hu₁, u₂, hu₂, hne⟩
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact ⟨u₁, u₂, hlt, hu₁, hu₂⟩
    · exact ⟨u₂, u₁, hlt, hu₂, hu₁⟩
  refine ⟨(A₁ ∪ A₂) ∪ (A₃ ∪ A₄), (hA₁.union hA₂).union (hA₃.union hA₄), ?_⟩
  intro u v hu hv h0
  have hg_cont : ContinuousAt g u := by
    by_contra hc; exact hu (Or.inl (Or.inl hc))
  have hh_cont : ContinuousAt h u := by
    by_contra hc; exact hu (Or.inl (Or.inr hc))
  have hv_g : ¬ ({x | g x = (v : EReal)}).Nontrivial := fun ht ↦ hv (Or.inr (Or.inl ht))
  have hv_h : ¬ ({x | h x = (v : EReal)}).Nontrivial := fun ht ↦ hv (Or.inr (Or.inr ht))
  have hg_le_v : g u ≤ (v : EReal) := by
    refine iSup₂_le fun r hr ↦ ?_
    have hp := pricingDual_le f (u, v) r
    rw [h0] at hp
    dsimp only at hp
    have hpos : 0 < u - r := sub_pos.2 hr
    revert hp
    induction f r using EReal.rec with
    | bot => intro _; exact bot_le
    | coe a =>
      intro hp
      rw [← EReal.coe_sub, ← EReal.coe_mul, EReal.coe_nonneg] at hp
      rw [EReal.coe_le_coe_iff]; nlinarith
    | top =>
      intro hp
      rw [EReal.sub_top, EReal.mul_bot_of_pos (EReal.coe_pos.2 hpos)] at hp
      exact absurd hp (by simp)
  have hv_le_h : (v : EReal) ≤ h u := by
    refine le_iInf₂ fun r hr ↦ ?_
    have hp := pricingDual_le f (u, v) r
    rw [h0] at hp
    dsimp only at hp
    have hneg : u - r < 0 := sub_neg.2 hr
    revert hp
    induction f r using EReal.rec with
    | bot =>
      intro hp
      rw [EReal.sub_bot (EReal.coe_ne_bot _), EReal.coe_mul_top_of_neg hneg] at hp
      exact absurd hp (by simp)
    | coe a =>
      intro hp
      rw [← EReal.coe_sub, ← EReal.coe_mul, EReal.coe_nonneg] at hp
      rw [EReal.coe_le_coe_iff]; nlinarith
    | top => intro _; exact le_top
  have hh_le_g : h u ≤ g u := by
    refine le_of_tendsto (hh_cont.continuousWithinAt (s := Set.Iio u)).tendsto
      (eventually_nhdsWithin_of_forall fun w hw ↦ ?_)
    have hwm : w < (w + u) / 2 := by linarith [Set.mem_Iio.1 hw]
    have hmu : (w + u) / 2 < u := by linarith [Set.mem_Iio.1 hw]
    exact (iInf₂_le ((w + u) / 2) hwm).trans (le_iSup₂_of_le ((w + u) / 2) hmu le_rfl)
  have hgu : g u = (v : EReal) := le_antisymm hg_le_v (hh_le_g.trans' hv_le_h)
  have hhu : h u = (v : EReal) := le_antisymm (hh_le_g.trans hg_le_v) hv_le_h
  have hfu_le : f u ≤ g u :=
    ge_of_tendsto (hg_cont.continuousWithinAt (s := Set.Ioi u)).tendsto
      (eventually_nhdsWithin_of_forall fun w hw ↦ le_iSup₂_of_le u (Set.mem_Ioi.1 hw) le_rfl)
  have hle_fu : h u ≤ f u :=
    le_of_tendsto (hh_cont.continuousWithinAt (s := Set.Iio u)).tendsto
      (eventually_nhdsWithin_of_forall fun w hw ↦ iInf₂_le u (Set.mem_Iio.1 hw))
  have hfu : f u = (v : EReal) := le_antisymm (hfu_le.trans_eq hgu) (hhu.symm.trans_le hle_fu)
  ext r; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun hr ↦ ?_, fun hr ↦ hr ▸ hfu⟩
  rcases lt_trichotomy r u with hru | rfl | hur
  · have hrw : r < (r + u) / 2 := by linarith
    have hwu : (r + u) / 2 < u := by linarith
    have hgw_ge : (v : EReal) ≤ g ((r + u) / 2) := hr ▸ le_iSup₂_of_le r hrw le_rfl
    have hgw_le : g ((r + u) / 2) ≤ (v : EReal) := hgu ▸ hg_mono hwu.le
    exact absurd ⟨(r + u) / 2, le_antisymm hgw_le hgw_ge, u, hgu, hwu.ne⟩ hv_g
  · rfl
  · have huw : u < (u + r) / 2 := by linarith
    have hwr : (u + r) / 2 < r := by linarith
    have hhw_le : h ((u + r) / 2) ≤ (v : EReal) := hr ▸ iInf₂_le r hwr
    have hhw_ge : (v : EReal) ≤ h ((u + r) / 2) := hhu ▸ hh_mono huw.le
    exact absurd ⟨u, hhu, (u + r) / 2, le_antisymm hhw_le hhw_ge, huw.ne⟩ hv_h

end Lemma15

end Papers.arxiv_1906_03309

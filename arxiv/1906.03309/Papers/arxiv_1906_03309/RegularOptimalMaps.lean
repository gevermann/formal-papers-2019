module

public import Papers.arxiv_1906_03309.OptimalMaps

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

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
# Optimal Maps for $\mathcal{D}$-Regular Marginals (`arXiv:1906.03309`, §4 Part 2)

Formalizes the second half of §4 (`Kyle-one-period.tex` lines 1211–1380, `\label{def:1}`,
`\label{th:4}`, `\label{th:5}`) of Kramkov–Xu (`arXiv:1906.03309`):
- Atomless and support characterization of `IsDRegular` (`noAtoms_of_isDRegular`,
  `inter_DClass_subsingleton`, `isDRegular_iff_noAtoms_of_support_subset`).
- Measurable dual optimal map `dualOptMapFun G y = if y ∈ ESeg G then y else DcPhi G y` and
  optimal-map-to-optimal-plan bridge (`law_optimalMap_isOptimalPlan`).
- `theorem_4` (`\label{th:4}`, `\eqref{eq:27}`, `\eqref{eq:28}`): existence of an optimal map
  inducing a `IsDRegular` law and an optimal plan, together with uniqueness outside `ESeg G`.
- `theorem_5` (`\label{th:5}`): global uniqueness of `DcPhi G ∘ Y` and its induced plan, plus
  atomlessness of both marginals of `P.map X`, when `P.map Y` has atomless coordinate marginals.

## Main declarations

- `noAtoms_of_isDRegular`, `inter_DClass_subsingleton`, `isDRegular_iff_noAtoms_of_support_subset`
- `dualOptMapFun`, `dualOptMapFun_def`, `dualOptMapFun_apply`, `measurable_dualOptMapFun`
- `law_optimalMap_isOptimalPlan`
- `theorem_4`, `theorem_5`

## Source correspondence

Anchored to `Kyle-one-period.tex` (`arXiv:1906.03309`):
- Lines 1211–1225 (`\label{def:1}`): `noAtoms_of_isDRegular`, `inter_DClass_subsingleton`,
  `isDRegular_iff_noAtoms_of_support_subset`.
- Lines 1230–1327 (`\label{th:4}`, `\eqref{eq:27}`, `\eqref{eq:28}`): `dualOptMapFun`,
  `law_optimalMap_isOptimalPlan`, `theorem_4`.
- Lines 1336–1380 (`\label{th:5}`): `theorem_5`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_1906_03309

private abbrev R2 := ℝ × ℝ
private abbrev R4 := R2 × R2

/-! ### 1. $\mathcal{D}$-Regularity Helpers (`\label{def:1}`) -/

section DRegularHelpers

/-- Every $\mathcal{D}$-regular measure on $\mathbb{R}^2$ is atomless. -/
theorem noAtoms_of_isDRegular {μ : Measure (ℝ × ℝ)} (hμ : IsDRegular μ) :
    NullSingletonClass μ :=
  ⟨hμ.measure_singleton_eq_zero⟩

/-- A maximal monotone set meets every bi-Lipschitz strictly decreasing graph in at most one
point. -/
theorem inter_DClass_subsingleton {G D : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    (hD : D ∈ DClass) : (G ∩ D).Subsingleton := by
  obtain ⟨t₀, t₁, K, h, _, hK, hlip, rfl⟩ :=
    (isBiLipschitzDecGraph_def D).1 ((mem_DClass_iff).1 hD)
  rintro x ⟨hxG, s, hs, rfl⟩ y ⟨hyG, t, ht, rfl⟩
  wlog hst : s ≤ t generalizing s t
  · exact (this t ht hyG s hs hxG (le_of_not_ge hst)).symm
  rcases eq_or_lt_of_le hst with rfl | hlt
  · rfl
  · exfalso
    have hmono := (isMonotoneSet_def G).1 ((isMaximalMonotoneSet_def G).1 hG).1
      (s, h s) hxG (t, h t) hyG
    rw [cost_apply] at hmono
    have hdec := (hlip s t hs.1 hlt.le ht.2).1
    have hdiff_neg : s - t < 0 := sub_neg.2 hlt
    have hval_pos : 0 < h s - h t := lt_of_lt_of_le (div_pos (sub_pos.2 hlt) hK) hdec
    nlinarith

/-- If a Borel measure `μ` on `ℝ × ℝ` is supported in a maximal monotone set `G`, then `μ` is
$\mathcal{D}$-regular iff `μ` is atomless. -/
theorem isDRegular_iff_noAtoms_of_support_subset {μ : Measure (ℝ × ℝ)}
    {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) (hsupp : μ.support ⊆ G) :
    IsDRegular μ ↔ NullSingletonClass μ := by
  refine ⟨noAtoms_of_isDRegular, fun _ ↦ (isDRegular_def μ).2 fun D hD ↦ ?_⟩
  have hsub := inter_DClass_subsingleton hG hD
  have hGD : μ (G ∩ D) = 0 := hsub.eq_empty_or_singleton.elim
    (fun h ↦ h ▸ measure_empty) fun ⟨x, hx⟩ ↦ hx ▸ measure_singleton x
  have hGc : μ Gᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.2 hsupp) Measure.measure_compl_support
  have hcov : D ⊆ (G ∩ D) ∪ Gᶜ := fun y hy ↦
    (em (y ∈ G)).elim (fun hyG ↦ Or.inl ⟨hyG, hy⟩) fun hyG ↦ Or.inr hyG
  exact measure_mono_null hcov (measure_union_null hGD hGc)

end DRegularHelpers

/-! ### 2. Dual Optimal Map and Plan Bridge -/

section DualOptMap

/-- Dual optimal transport map $y \mapsto y \mathbf{1}_{y \in E^G} +
D^c\phi_G(y) \mathbf{1}_{y \notin E^G}$. -/
def dualOptMapFun (G : Set (ℝ × ℝ)) (y : ℝ × ℝ) : ℝ × ℝ := by
  classical exact if y ∈ ESeg G then y else DcPhi G y

/-- Definitional unfolding of `dualOptMapFun`. -/
theorem dualOptMapFun_def (G : Set (ℝ × ℝ)) (y : ℝ × ℝ) :
    dualOptMapFun G y = by classical exact if y ∈ ESeg G then y else DcPhi G y := (rfl)

@[simp] theorem dualOptMapFun_apply (G : Set (ℝ × ℝ)) (y : ℝ × ℝ) :
    dualOptMapFun G y = by classical exact if y ∈ ESeg G then y else DcPhi G y := (rfl)

theorem measurable_dualOptMapFun {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) :
    Measurable (dualOptMapFun G) := by
  classical
  change Measurable (fun y ↦ if y ∈ ESeg G then y else DcPhi G y)
  exact measurable_id.ite (measurableSet_ESeg hG) (measurable_DcPhi G)

/-- When `P.map Y` is atomless and `Y ∈ L²(P)`, the joint law of `(X, Y)` for any optimal map
`X` for `(P, Y)` is an optimal backward martingale plan for `P.map Y`. -/
theorem law_optimalMap_isOptimalPlan {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ × ℝ} (hYm : Measurable Y) (hY : MemLp Y 2 P)
    [NullSingletonClass (P.map Y)] {X : Ω → ℝ × ℝ} (hX : IsOptimalMap P Y X) :
    IsOptimalPlan (P.map Y) (P.map (fun ω ↦ (X ω, Y ω))) := by
  let ν : Measure R2 := P.map Y
  have _ : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hYm.aemeasurable).2 inferInstance
  have hν : TauCeti.HasFiniteMoment 2 ν :=
    TauCeti.hasFiniteMoment_def.2 ⟨0, ((memLp_map_measure_iff measurable_id.aestronglyMeasurable
      hYm.aemeasurable).2 hY).congr_eNorm measurable_edist_right.aestronglyMeasurable
      (.of_forall fun _ ↦ by simp [eDist_eq_eNorm_sub])⟩
  obtain ⟨γ₀, hγ₀⟩ := theorem_1_exists ν hν
  have hinf := theorem_3_sInf hYm hY hγ₀
  let S : Set ℝ := (fun X' ↦ ∫ ω, cost (X' ω) (Y ω) ∂P) '' Xcal P Y
  have hX_mem : X ∈ Xcal P Y := ((isOptimalMap_def P Y X).1 hX).1
  have hX_min : ∀ r ∈ S, ∫ ω, cost (X ω) (Y ω) ∂P ≤ r := by
    rintro _ ⟨X', hX', rfl⟩; exact ((isOptimalMap_def P Y X).1 hX).2 X' hX'
  have hX_eq_inf : ∫ ω, cost (X ω) (Y ω) ∂P = sInf S :=
    le_antisymm (le_csInf ⟨_, X, hX_mem, rfl⟩ hX_min)
      (csInf_le ⟨∫ ω, cost (X ω) (Y ω) ∂P, hX_min⟩ ⟨X, hX_mem, rfl⟩)
  obtain ⟨hγ_mem, hcost_eq⟩ := law_prod_mem_Gamma_of_mem_Xcal hY hX_mem
  refine (isOptimalPlan_def ν _).2 ⟨hγ_mem, fun ζ hζ ↦ ?_⟩
  rw [← hcost_eq, hX_eq_inf, hinf]
  exact ((isOptimalPlan_def ν γ₀).1 hγ₀).2 ζ hζ

end DualOptMap

/-! ### 3. Optimal Map and Plan Outside `ESeg G` (`\label{th:4}`) -/

section Theorem4

private theorem fst_mem_support_of_mem_support' {γ : Measure R4} {z : R4}
    (hz : z ∈ γ.support) : z.1 ∈ γ.fst.support := by
  rw [Measure.mem_support_iff_forall] at hz ⊢
  intro U hU
  obtain ⟨V, hVU, hVo, hzV⟩ := mem_nhds_iff.1 hU
  have hpos := hz (Prod.fst ⁻¹' V) ((hVo.preimage continuous_fst).mem_nhds hzV)
  rw [← Measure.map_apply measurable_fst hVo.measurableSet] at hpos
  exact hpos.trans_le (measure_mono hVU)

private theorem hasFiniteMoment_two_of_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → R2} (hYm : Measurable Y) (hY : MemLp Y 2 P) :
    TauCeti.HasFiniteMoment 2 (P.map Y) :=
  TauCeti.hasFiniteMoment_def.2 ⟨0, ((memLp_map_measure_iff measurable_id.aestronglyMeasurable
    hYm.aemeasurable).2 hY).congr_eNorm measurable_edist_right.aestronglyMeasurable
    (.of_forall fun _ ↦ by simp [eDist_eq_eNorm_sub])⟩

private theorem dualOptMapFun_ae_props {ν : Measure R2} [IsProbabilityMeasure ν]
    (hν : TauCeti.HasFiniteMoment 2 ν) (hreg : IsDRegular ν) {G : Set R2}
    (hG : IsDualMaximizer ν G) :
    (∀ᵐ y ∂ν, y ∉ ESeg G → y ∈ domGradPhi G ∩ udomArg G) ∧
      (∀ᵐ y ∂ν, dualOptMapFun G y ∈ G) ∧
      (∀ᵐ y ∂ν, (cost (dualOptMapFun G y) y : EReal) = phiG G y) ∧
      (∀ᵐ y ∂ν, y ∈ G → dualOptMapFun G y = y) := by
  classical
  have hGm : IsMaximalMonotoneSet G := ((isDualMaximizer_def ν G).1 hG).1
  obtain ⟨γ₀, hγ₀⟩ := theorem_1_exists ν hν
  have hγ₀_mem : γ₀ ∈ Gamma ν := ((isOptimalPlan_def ν γ₀).1 hγ₀).1
  have hsupp := (theorem_2_char hν hγ₀_mem hGm).1 ⟨hγ₀, hG⟩
  have hsupp_fst := theorem_2_marginal_subset hγ₀ hG
  have hν_domArg : ∀ᵐ y ∂ν, y ∈ domArg G := by
    rw [ae_iff, ← (mem_Gamma_iff.1 hγ₀_mem).2, Measure.snd,
      show {a | ¬a ∈ domArg G} = (domArg G)ᶜ from rfl,
      Measure.map_apply measurable_snd (measurableSet_domArg hGm).compl]
    exact measure_mono_null (show Prod.snd ⁻¹' (domArg G)ᶜ ⊆ (γ₀.support)ᶜ from
      fun z hz hzs ↦ hz (mem_domArg_iff.2 ⟨z.1, mem_ArgG_iff.2
        ⟨hsupp_fst (fst_mem_support_of_mem_support' hzs), (hsupp z hzs).symm⟩⟩))
      Measure.measure_compl_support
  obtain ⟨S, hS_cnt, hS_sub, hS_eq⟩ := theorem_10 hGm
  have hS_null : ν (⋃₀ S) = 0 := by
    rw [Set.sUnion_eq_biUnion, measure_biUnion_null_iff hS_cnt]
    exact fun D hD ↦ (isDRegular_def ν).1 hreg D (hS_sub hD)
  have hν_nS : ∀ᵐ y ∂ν, y ∉ ⋃₀ S := ae_iff.2 <| by
    rwa [show {a | ¬a ∉ ⋃₀ S} = ⋃₀ S from by ext; simp]
  have hgood : ∀ᵐ y ∂ν, y ∉ ESeg G → y ∈ domGradPhi G ∩ udomArg G := by
    filter_upwards [hν_domArg, hν_nS] with y hy_dom hy_nS hy_nE
    by_contra hnot
    have hmem : y ∈ domArg G \ (domGradPhi G ∩ udomArg G) := ⟨hy_dom, hnot⟩
    rw [hS_eq] at hmem
    exact hmem.elim hy_nS hy_nE
  refine ⟨hgood, hgood.mono fun y hy ↦ ?_, hgood.mono fun y hy ↦ ?_, hgood.mono fun y hy hyG ↦ ?_⟩
  · by_cases hyE : y ∈ ESeg G
    · simp only [dualOptMapFun_apply, hyE, ↓reduceIte]
      exact (ESeg_eq_G_sdiff_udomArg hGm ▸ hyE).1
    · simp only [dualOptMapFun_apply, hyE, ↓reduceIte]
      exact DcPhi_mem_G hGm (hy hyE)
  · by_cases hyE : y ∈ ESeg G
    · simp only [dualOptMapFun_apply, hyE, ↓reduceIte, cost_self, EReal.coe_zero]
      exact ((phiG_eq_zero_iff hGm).2 (ESeg_eq_G_sdiff_udomArg hGm ▸ hyE).1).symm
    · simp only [dualOptMapFun_apply, hyE, ↓reduceIte]
      exact ((theorem_9 hGm).2.2 y (hy hyE)).2.1.symm
  · by_cases hyE : y ∈ ESeg G
    · simp only [dualOptMapFun_apply, hyE, ↓reduceIte]
    · simp only [dualOptMapFun_apply, hyE, ↓reduceIte]
      have hyA : y ∈ ArgG G y :=
        mem_ArgG_iff.2 ⟨hyG, by simp [(phiG_eq_zero_iff hGm).2 hyG]⟩
      exact (eq_DcPhi_of_mem_ArgG hGm (hy hyE) hyA).symm

private theorem optPlan_restrict_compl_ESeg_eq {ν : Measure R2} [IsProbabilityMeasure ν]
    (hν : TauCeti.HasFiniteMoment 2 ν) (hreg : IsDRegular ν) {G : Set R2}
    (hG : IsDualMaximizer ν G) {γ' : Measure R4} (hγ' : IsOptimalPlan ν γ') :
    (∀ᵐ z ∂γ', z.2 ∉ ESeg G → z.1 = dualOptMapFun G z.2) ∧
      γ'.restrict (Set.univ ×ˢ (ESeg G)ᶜ) =
        (ν.restrict (ESeg G)ᶜ).map (fun y ↦ (dualOptMapFun G y, y)) := by
  classical
  have hGm : IsMaximalMonotoneSet G := ((isDualMaximizer_def ν G).1 hG).1
  have hE_m : MeasurableSet (ESeg G) := measurableSet_ESeg hGm
  let F : R2 → R4 := fun y ↦ (dualOptMapFun G y, y)
  have hF_m : Measurable F := (measurable_dualOptMapFun hGm).prodMk measurable_id
  have hγ'_mem : γ' ∈ Gamma ν := ((isOptimalPlan_def ν γ').1 hγ').1
  have hsupp' := (theorem_2_char hν hγ'_mem hGm).1 ⟨hγ', hG⟩
  have hsupp'_fst := theorem_2_marginal_subset hγ' hG
  have hmp_snd : MeasurePreserving Prod.snd γ' ν := ⟨measurable_snd, (mem_Gamma_iff.1 hγ'_mem).2⟩
  have hgood := hmp_snd.quasiMeasurePreserving.ae (dualOptMapFun_ae_props hν hreg hG).1
  have hae_eq : ∀ᵐ z ∂γ', z.2 ∉ ESeg G → z.1 = dualOptMapFun G z.2 := by
    filter_upwards [ae_iff.2 Measure.measure_compl_support, hgood] with z hzs hzgood hznE
    have hz1A : z.1 ∈ ArgG G z.2 :=
      mem_ArgG_iff.2 ⟨hsupp'_fst (fst_mem_support_of_mem_support' hzs), (hsupp' z hzs).symm⟩
    simp only [dualOptMapFun_apply, hznE, ↓reduceIte]
    exact eq_DcPhi_of_mem_ArgG hGm (hzgood hznE) hz1A
  refine ⟨hae_eq, Measure.ext fun B hB ↦ ?_⟩
  rw [Measure.restrict_apply hB, Measure.map_apply hF_m hB,
    Measure.restrict_apply (hB.preimage hF_m), ← hmp_snd.measure_preimage
      ((hB.preimage hF_m).inter hE_m.compl).nullMeasurableSet]
  refine measure_congr ?_
  rw [Filter.eventuallyEqSet_iff]
  filter_upwards [hae_eq] with z hz
  by_cases hzE : z.2 ∈ ESeg G
  · simp [hzE]
  · have hFz : F z.2 = z := Prod.ext (hz hzE).symm rfl
    simp [hzE, hFz]

private theorem line_mem_DClass_neg_slope {r : R2} {m : ℝ} (hm : m < 0) (n : ℕ) :
    ((fun t : ℝ ↦ (t, r.2 + m * (t - r.1))) '' Set.Icc (-(n : ℝ)) (n : ℝ)) ∈ DClass := by
  let k : ℝ := -m
  have hk_pos : 0 < k := neg_pos.2 hm
  let K : ℝ := max k k⁻¹
  have hK_pos : 0 < K := lt_max_of_lt_left hk_pos
  have hk_le : k ≤ K := le_max_left k k⁻¹
  have hK_inv : K⁻¹ ≤ k := inv_le_of_inv_le₀ hk_pos (le_max_right k k⁻¹)
  refine (mem_DClass_iff).2 ((isBiLipschitzDecGraph_def _).2
    ⟨-(n : ℝ), (n : ℝ), K, fun t ↦ r.2 + m * (t - r.1), by linarith, hK_pos, fun s t _ hst _ ↦ ?_,
      rfl⟩)
  have hdiff : (r.2 + m * (s - r.1)) - (r.2 + m * (t - r.1)) = k * (t - s) := by
    dsimp only [k]; ring
  rw [hdiff, div_eq_inv_mul]
  exact ⟨mul_le_mul_of_nonneg_right hK_inv (sub_nonneg.2 hst),
    mul_le_mul_of_nonneg_right hk_le (sub_nonneg.2 hst)⟩

private theorem isDRegular_map_of_theorem4_props {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → R2} (hXm : Measurable X) (hYm : Measurable Y)
    (hY : MemLp Y 2 P) (hreg : IsDRegular (P.map Y)) {G : Set R2} (hGm : IsMaximalMonotoneSet G)
    (hsupp_X : (P.map X).support ⊆ G)
    (hce : P[Y | MeasurableSpace.comap X inferInstance] =ᵐ[P] X)
    (hXY_on_G : ∀ᵐ ω ∂P, Y ω ∈ G → X ω = Y ω)
    (hcost : ∀ᵐ ω ∂P, (cost (X ω) (Y ω) : EReal) = phiG G (Y ω)) :
    IsDRegular (P.map X) := by
  let μ : Measure R2 := P.map X
  let ν : Measure R2 := P.map Y
  have _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hXm.aemeasurable).2 inferInstance
  have _ : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hYm.aemeasurable).2 inferInstance
  have _ : NullSingletonClass ν := noAtoms_of_isDRegular hreg
  refine (isDRegular_iff_noAtoms_of_support_subset hGm hsupp_X).2 ⟨fun r ↦ ?_⟩
  by_contra hne
  have hpos : 0 < μ {r} := pos_iff_ne_zero.2 hne
  have hrG : r ∈ G := by
    by_contra hrnG
    exact hpos.ne' (measure_mono_null (Set.singleton_subset_iff.2 fun hr_supp ↦
      hrnG (hsupp_X hr_supp)) Measure.measure_compl_support)
  let E : Set Ω := X ⁻¹' {r}
  have hEm : MeasurableSet E := (measurableSet_singleton r).preimage hXm
  have hE_comap : MeasurableSet[MeasurableSpace.comap X inferInstance] E :=
    ⟨{r}, measurableSet_singleton r, rfl⟩
  have hPE : P E = μ {r} := (Measure.map_apply hXm (measurableSet_singleton r)).symm
  have hPE_pos : 0 < P E := hPE ▸ hpos
  have hPE_top : P E ≠ ∞ := measure_ne_top P E
  let η : Measure R2 := (P E)⁻¹ • (P.restrict E).map Y
  have _ : IsProbabilityMeasure η := ⟨by
    simp only [η, smul_apply, smul_eq_mul, Measure.map_apply hYm MeasurableSet.univ,
      Set.preimage_univ, Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel hPE_pos.ne' hPE_top⟩
  have hη_lp : MemLp (fun y : R2 ↦ y) 2 η :=
    ((memLp_map_measure_iff continuous_id.aestronglyMeasurable hYm.aemeasurable).2
      (hY.mono_measure Measure.restrict_le_self)).smul_measure (ENNReal.inv_ne_top.2 hPE_pos.ne')
  have hη_int : Integrable (fun y : R2 ↦ y) η := hη_lp.integrable one_le_two
  have hη_mean : ∫ y, y ∂η = r := by
    rw [integral_smul_measure, ENNReal.toReal_inv,
      integral_map (f := fun y : R2 ↦ y) hYm.aemeasurable continuous_id.aestronglyMeasurable,
      ← setIntegral_condExp hXm.comap_le (hY.integrable one_le_two) hE_comap,
      setIntegral_congr_ae hEm (hce.mono fun _ h _ ↦ h),
      setIntegral_congr_ae hEm (ae_of_all P fun _ h ↦ show X _ = r from h),
      setIntegral_const, smul_smul, Measure.real,
      inv_mul_cancel₀ (ENNReal.toReal_pos hPE_pos.ne' hPE_top).ne', one_smul]
  have hη_fst_int : Integrable (fun y : R2 ↦ y.1) η :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).integrable_comp hη_int
  have hη_fst : ∫ y, y.1 ∂η = r.1 := by
    have h := (ContinuousLinearMap.fst ℝ ℝ ℝ).integral_comp_comm hη_int
    simpa [hη_mean] using h
  have hη_G : η G = 0 := by
    rw [smul_apply, smul_eq_mul, Measure.map_apply hYm hGm.isClosed.measurableSet,
      Measure.restrict_apply' hEm]
    have hP0 : P (Y ⁻¹' G ∩ E) = 0 := by
      have hsub : (Y ⁻¹' G ∩ E) \ Y ⁻¹' {r} ⊆ {ω | ¬ (Y ω ∈ G → X ω = Y ω)} :=
        fun ω ⟨⟨h1, h2⟩, h3⟩ heq ↦ h3 (show Y ω = r from (heq h1).symm.trans h2)
      have hsub0 : P ((Y ⁻¹' G ∩ E) \ Y ⁻¹' {r}) = 0 :=
        measure_mono_null hsub (ae_iff.1 hXY_on_G)
      have hYr : P (Y ⁻¹' {r}) = 0 := by
        rw [← Measure.map_apply hYm (measurableSet_singleton r)]; exact measure_singleton r
      exact measure_mono_null (fun ω h ↦ (em (ω ∈ Y ⁻¹' {r})).elim Or.inr fun hn ↦ Or.inl ⟨h, hn⟩)
        (measure_union_null hsub0 hYr)
    simp [hP0]
  let Dr : Set R2 := {y : R2 | phiG G y = (cost r y : EReal)}
  have hDr_m : MeasurableSet Dr := measurableSet_eq_fun (measurable_phiG G)
    (continuous_coe_real_ereal.comp (continuous_cost.comp (Continuous.prodMk_right r))).measurable
  have hη_Dr_compl : η Drᶜ = 0 := by
    rw [smul_apply, smul_eq_mul, Measure.map_apply hYm hDr_m.compl,
      Measure.restrict_apply' hEm]
    have hsub : (Y ⁻¹' Drᶜ ∩ E) ⊆ {ω | ¬ (cost (X ω) (Y ω) : EReal) = phiG G (Y ω)} :=
      fun ω ⟨h1, h2⟩ hcostω ↦ h1 (show phiG G (Y ω) = (cost r (Y ω) : EReal) from
        (show X ω = r from h2) ▸ hcostω.symm)
    have hP0 : P (Y ⁻¹' Drᶜ ∩ E) = 0 := measure_mono_null hsub (ae_iff.1 hcost)
    change (P E)⁻¹ * P (Y ⁻¹' Drᶜ ∩ E) = 0
    rw [hP0, mul_zero]
  have hae_Dr : ∀ᵐ y ∂η, y ∈ Dr \ G := by
    rw [ae_iff]
    exact measure_mono_null (fun y hy ↦ by
      change ¬ (y ∈ Dr ∧ y ∉ G) at hy
      exact (em (y ∈ Dr)).elim (fun hD ↦ Or.inr (not_not.1 fun hn ↦ hy ⟨hD, hn⟩)) Or.inl)
      (measure_union_null hη_Dr_compl hη_G)
  have hside_lt : ∀ y ∈ Dr \ G, y ∈ domArg G \ G ∧ r ∈ ArgG G y ∧
      (IsAbove G y → y.1 < r.1 ∧ r.2 < y.2) ∧
      (IsBelow G y → r.1 < y.1 ∧ y.2 < r.2) := fun y ⟨hDy, hyG⟩ ↦ by
    have hrA : r ∈ ArgG G y := mem_ArgG_iff.2 ⟨hrG, hDy⟩
    have hcost_neg : cost r y < 0 := by
      have hlt := (phiG_lt_zero_iff hGm).2 hyG
      rwa [hDy, ← EReal.coe_zero, EReal.coe_lt_coe_iff] at hlt
    exact ⟨⟨mem_domArg_iff.2 ⟨r, hrA⟩, hyG⟩, hrA,
      fun ha ↦ ha.lt_of_cost_neg hGm hrG hcost_neg,
      fun hb ↦ hb.lt_of_cost_neg hGm hrG hcost_neg⟩
  have hex_above : ∃ y₀ ∈ Dr \ G, IsAbove G y₀ := by
    by_contra hno; push Not at hno
    have hae_pos : ∀ᵐ y ∂η, 0 < y.1 - r.1 := hae_Dr.mono fun y hy ↦ by
      have hb := (isAbove_or_isBelow_of_not_mem hGm hy.2).resolve_left (hno y hy)
      linarith [((hside_lt y hy).2.2.2 hb).1]
    have hint_sub : Integrable (fun y : R2 ↦ y.1 - r.1) η :=
      hη_fst_int.sub (integrable_const r.1)
    have hint0 : ∫ y, (y.1 - r.1) ∂η = 0 := by
      rw [integral_sub hη_fst_int (integrable_const r.1), integral_const]
      simp [hη_fst]
    have hae_zero : ∀ᵐ y ∂η, y.1 - r.1 = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (hae_pos.mono fun _ h ↦ h.le) hint_sub).1 hint0
    have hfalse : ∀ᵐ _ ∂η, False := (hae_pos.and hae_zero).mono fun _ ⟨h1, h2⟩ ↦ by linarith
    have h0 : η Set.univ = 0 := by simpa using ae_iff.1 hfalse
    simp at h0
  have hex_below : ∃ y₁ ∈ Dr \ G, IsBelow G y₁ := by
    by_contra hno; push Not at hno
    have hae_pos : ∀ᵐ y ∂η, 0 < r.1 - y.1 := hae_Dr.mono fun y hy ↦ by
      have ha := (isAbove_or_isBelow_of_not_mem hGm hy.2).resolve_right (hno y hy)
      linarith [((hside_lt y hy).2.2.1 ha).1]
    have hint_sub : Integrable (fun y : R2 ↦ r.1 - y.1) η :=
      (integrable_const r.1).sub hη_fst_int
    have hint0 : ∫ y, (r.1 - y.1) ∂η = 0 := by
      rw [integral_sub (integrable_const r.1) hη_fst_int, integral_const]
      simp [hη_fst]
    have hae_zero : ∀ᵐ y ∂η, r.1 - y.1 = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (hae_pos.mono fun _ h ↦ h.le) hint_sub).1 hint0
    have hfalse : ∀ᵐ _ ∂η, False := (hae_pos.and hae_zero).mono fun _ ⟨h1, h2⟩ ↦ by linarith
    have h0 : η Set.univ = 0 := by simpa using ae_iff.1 hfalse
    simp at h0
  obtain ⟨y₀, hy0_Dr, ha0⟩ := hex_above
  obtain ⟨y₁, hy1_Dr, hb1⟩ := hex_below
  obtain ⟨hy0_dom, hr0, h0_lt, _⟩ := hside_lt y₀ hy0_Dr
  obtain ⟨hy1_dom, hr1, _, h1_lt⟩ := hside_lt y₁ hy1_Dr
  obtain ⟨h01, h02⟩ := h0_lt ha0
  obtain ⟨h11, h12⟩ := h1_lt hb1
  let m : ℝ := (y₀.2 - r.2) / (y₀.1 - r.1)
  have hm_neg : m < 0 := div_neg_of_pos_of_neg (sub_pos.2 h02) (sub_neg.2 h01)
  let L : Set R2 := {y : R2 | y.2 = r.2 + m * (y.1 - r.1)}
  have hseg_eq : ∀ {a b : R2}, r ∈ segment ℝ a b →
      (a.2 - r.2) * (b.1 - r.1) = (b.2 - r.2) * (a.1 - r.1) := by
    rintro a b ⟨s, t, _, _, hst, hr_eq⟩
    have h1 := congrArg Prod.fst hr_eq; have h2 := congrArg Prod.snd hr_eq
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
    have ha1 : a.1 - r.1 = t * (a.1 - b.1) := by linear_combination h1 - a.1 * hst
    have ha2 : a.2 - r.2 = t * (a.2 - b.2) := by linear_combination h2 - a.2 * hst
    have hb1 : b.1 - r.1 = -s * (a.1 - b.1) := by linear_combination h1 - b.1 * hst
    have hb2 : b.2 - r.2 = -s * (a.2 - b.2) := by linear_combination h2 - b.2 * hst
    rw [ha1, ha2, hb1, hb2]; ring
  have h01_cross := hseg_eq (lemma_20 hGm hy0_dom hy1_dom ha0 hb1 ⟨hr0, hr1⟩)
  have hDr_sub_L : Dr \ G ⊆ L := fun y hy ↦ by
    obtain ⟨hy_dom, hr_y, _, _⟩ := hside_lt y hy
    change y.2 = r.2 + m * (y.1 - r.1)
    have hcross : (y.2 - r.2) * (y₀.1 - r.1) = (y₀.2 - r.2) * (y.1 - r.1) := by
      rcases isAbove_or_isBelow_of_not_mem hGm hy.2 with ha | hb
      · have hc := hseg_eq (lemma_20 hGm hy_dom hy1_dom ha hb1 ⟨hr_y, hr1⟩)
        apply mul_right_cancel₀ (sub_pos.2 h11).ne'
        linear_combination (y₀.1 - r.1) * hc - (y.1 - r.1) * h01_cross
      · exact (hseg_eq (lemma_20 hGm hy0_dom hy_dom ha0 hb ⟨hr0, hr_y⟩)).symm
    have hm_eq : y.2 - r.2 = m * (y.1 - r.1) := by
      dsimp only [m]
      rw [div_mul_eq_mul_div, eq_comm, div_eq_iff (sub_neg.2 h01).ne]
      exact hcross.symm
    linarith
  have hL_cov : L ⊆ ⋃ n : ℕ, (fun t : ℝ ↦ (t, r.2 + m * (t - r.1))) '' Set.Icc (-(n : ℝ)) n :=
    fun y hy ↦ Set.mem_iUnion.2 ⟨Nat.ceil |y.1|, y.1, abs_le.1 (Nat.le_ceil |y.1|),
      Prod.ext rfl hy.symm⟩
  have hν_L : ν L = 0 := measure_mono_null hL_cov
    (measure_iUnion_null fun n ↦ (isDRegular_def ν).1 hreg _ (line_mem_DClass_neg_slope hm_neg n))
  have hL_m : MeasurableSet L := (isClosed_eq continuous_snd (by fun_prop)).measurableSet
  have hE_nL : P (E ∩ (Y ⁻¹' L)ᶜ) = 0 := by
    have hη_Lc : η Lᶜ = 0 := ae_iff.1 (hae_Dr.mono fun y hy ↦ hDr_sub_L hy)
    rw [smul_apply, smul_eq_mul, Measure.map_apply hYm hL_m.compl, Measure.restrict_apply' hEm,
      mul_eq_zero] at hη_Lc
    simpa [Set.inter_comm] using hη_Lc.resolve_left (ENNReal.inv_ne_zero.2 hPE_top)
  have hE_L : P (E ∩ Y ⁻¹' L) = 0 :=
    measure_mono_null Set.inter_subset_right
      (by rwa [← Measure.map_apply hYm hL_m])
  have hE0 : P E = 0 := measure_mono_null
    (fun ω hω ↦ (em (ω ∈ Y ⁻¹' L)).elim (fun h ↦ Or.inl ⟨hω, h⟩) fun h ↦ Or.inr ⟨hω, h⟩)
    (measure_union_null hE_L hE_nL)
  exact hPE_pos.ne' hE0

/-- **Theorem 4 (`\label{th:4}`, `\eqref{eq:27}`, `\eqref{eq:28}`)**: when `Y ∈ L²(P)` has
$\mathcal{D}$-regular law `P.map Y` and `G` is a dual maximizer, `X := dualOptMapFun G ∘ Y` is an
optimal map in `Xcal P Y` inducing an optimal plan `γ` and a $\mathcal{D}$-regular marginal
`P.map X`; moreover, every optimal map agrees with `X` off `{Y ∈ ESeg G}` and every optimal plan
agrees with `γ` on `ℝ² × (ESeg G)ᶜ`. -/
theorem theorem_4 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ × ℝ} (hYm : Measurable Y) (hY : MemLp Y 2 P)
    (hreg : IsDRegular (P.map Y)) {G : Set (ℝ × ℝ)} (hG : IsDualMaximizer (P.map Y) G) :
    let X := dualOptMapFun G ∘ Y
    let γ := P.map (fun ω ↦ (X ω, Y ω))
    X ∈ Xcal P Y ∧
      IsOptimalMap P Y X ∧
      IsOptimalPlan (P.map Y) γ ∧
      IsDRegular (P.map X) ∧
      (∀ X' : Ω → ℝ × ℝ, IsOptimalMap P Y X' → ∀ᵐ ω ∂P, Y ω ∉ ESeg G → X ω = X' ω) ∧
      (∀ γ' : Measure ((ℝ × ℝ) × (ℝ × ℝ)), IsOptimalPlan (P.map Y) γ' →
        γ.restrict (Set.univ ×ˢ (ESeg G)ᶜ) = γ'.restrict (Set.univ ×ˢ (ESeg G)ᶜ)) := by
  classical
  dsimp only
  let X : Ω → R2 := dualOptMapFun G ∘ Y
  let γ : Measure R4 := P.map (fun ω ↦ (X ω, Y ω))
  let ν : Measure R2 := P.map Y
  have _ : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hYm.aemeasurable).2 inferInstance
  have hν : TauCeti.HasFiniteMoment 2 ν := hasFiniteMoment_two_of_memLp hYm hY
  have _ : NullSingletonClass ν := noAtoms_of_isDRegular hreg
  have hGm : IsMaximalMonotoneSet G := ((isDualMaximizer_def ν G).1 hG).1
  have hXm : Measurable X := (measurable_dualOptMapFun hGm).comp hYm
  let F : R2 → R4 := fun y ↦ (dualOptMapFun G y, y)
  have hFm : Measurable F := (measurable_dualOptMapFun hGm).prodMk measurable_id
  let φ : Ω → R4 := fun ω ↦ (X ω, Y ω)
  have hφm : Measurable φ := hXm.prodMk hYm
  obtain ⟨γ₀, hγ₀⟩ := theorem_1_exists ν hν
  have hγ₀_mem : γ₀ ∈ Gamma ν := ((isOptimalPlan_def ν γ₀).1 hγ₀).1
  have hγ₀m := (mem_Gamma_iff.1 hγ₀_mem).1
  obtain ⟨_, hγ₀_res⟩ := optPlan_restrict_compl_ESeg_eq hν hreg hG hγ₀
  let E : Set R2 := ESeg G
  have hEm : MeasurableSet E := measurableSet_ESeg hGm
  let AE : Set Ω := Y ⁻¹' E
  have hAEm : MeasurableSet AE := hEm.preimage hYm
  have hX_AE : MemLp X 2 (P.restrict AE) :=
    (hY.mono_measure Measure.restrict_le_self).ae_eq
      ((ae_restrict_mem hAEm).mono fun ω hω ↦ by
        simp only [X, Function.comp_apply, dualOptMapFun_apply, show Y ω ∈ ESeg G from hω,
          ↓reduceIte])
  have hX_AEc : MemLp X 2 (P.restrict AEᶜ) := by
    have hmap_Y : (P.restrict AEᶜ).map Y = ν.restrict Eᶜ := by
      simpa [AE, ν] using (Measure.restrict_map hYm hEm.compl).symm
    change eLpNorm X 2 (P.restrict AEᶜ) < ∞
    calc eLpNorm X 2 (P.restrict AEᶜ)
        = eLpNorm (dualOptMapFun G) 2 ((P.restrict AEᶜ).map Y) :=
          (eLpNorm_map_measure (measurable_dualOptMapFun hGm).aestronglyMeasurable
            hYm.aemeasurable).symm
      _ = eLpNorm (Prod.fst : R4 → R2) 2 ((ν.restrict Eᶜ).map F) := by
          rw [hmap_Y, eLpNorm_map_measure continuous_fst.aestronglyMeasurable hFm.aemeasurable]
          rfl
      _ = eLpNorm (Prod.fst : R4 → R2) 2 (γ₀.restrict (Set.univ ×ˢ Eᶜ)) := by rw [← hγ₀_res]
      _ ≤ eLpNorm (Prod.fst : R4 → R2) 2 γ₀ :=
          eLpNorm_mono_measure _ Measure.restrict_le_self
      _ < ∞ := hγ₀m.memLp_fst.eLpNorm_lt_top
  have hX_lp : MemLp X 2 P := by
    have h1 : MemLp (AE.indicator X) 2 P := by
      change eLpNorm (AE.indicator X) 2 P < ∞
      rw [eLpNorm_indicator_eq_eLpNorm_restrict hAEm.nullMeasurableSet]
      exact hX_AE.eLpNorm_lt_top
    have h2 : MemLp (AEᶜ.indicator X) 2 P := by
      change eLpNorm (AEᶜ.indicator X) 2 P < ∞
      rw [eLpNorm_indicator_eq_eLpNorm_restrict hAEm.compl.nullMeasurableSet]
      exact hX_AEc.eLpNorm_lt_top
    exact (h1.add h2).ae_eq (.of_forall fun ω ↦ by by_cases h : ω ∈ AE <;> simp [h])
  obtain ⟨_, _, hae_cost, hae_onG⟩ := dualOptMapFun_ae_props hν hreg hG
  have hXY_on_G : ∀ᵐ ω ∂P, Y ω ∈ G → X ω = Y ω :=
    ae_of_ae_map hYm.aemeasurable (hae_onG.mono fun _ h ↦ h)
  have hcost_ae : ∀ᵐ ω ∂P, (cost (X ω) (Y ω) : EReal) = phiG G (Y ω) :=
    ae_of_ae_map hYm.aemeasurable (hae_cost.mono fun _ h ↦ h)
  have hG_m : MeasurableSet G := hGm.isClosed.measurableSet
  have hSG_m : MeasurableSet (Set.univ ×ˢ G : Set R4) := MeasurableSet.univ.prod hG_m
  have hX_sm : StronglyMeasurable[MeasurableSpace.comap X inferInstance] X :=
    ((measurable_iff_comap_le (f := X)).2 le_rfl).stronglyMeasurable
  have hce : P[Y | MeasurableSpace.comap X inferInstance] =ᵐ[P] X := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq hXm.comap_le (hY.integrable one_le_two)
      (fun _ _ _ ↦ (hX_lp.integrable one_le_two).integrableOn) (fun s hs _ ↦ ?_)
      hX_sm.aestronglyMeasurable).symm
    obtain ⟨t, ht, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hs
    rw [eq_comm, ← sub_eq_zero, ← integral_sub (hY.integrable one_le_two).integrableOn
      (hX_lp.integrable one_le_two).integrableOn, ← integral_indicator (ht.preimage hXm)]
    let f : R2 → ℝ := t.indicator fun _ ↦ 1
    have hfm : Measurable f := measurable_const.indicator ht
    have hfb : ∀ x, |f x| ≤ 1 := fun x ↦ by by_cases hx : x ∈ t <;> simp [f, hx]
    have hind : (X ⁻¹' t).indicator (fun ω ↦ Y ω - X ω) = fun ω ↦ f (X ω) • (Y ω - X ω) :=
      funext fun ω ↦ by by_cases hω : X ω ∈ t <;> simp [f, hω]
    have hsub_int : Integrable (fun ω ↦ Y ω - X ω) P := (hY.sub hX_lp).integrable one_le_two
    have hg_int : Integrable (fun ω ↦ f (X ω) • (Y ω - X ω)) P :=
      hsub_int.norm.mono' ((hfm.comp hXm).aestronglyMeasurable.smul hsub_int.aestronglyMeasurable)
        (ae_of_all P fun ω ↦ by
          rw [norm_smul, Real.norm_eq_abs]; exact mul_le_of_le_one_left (norm_nonneg _) (hfb _))
    let AG : Set Ω := Y ⁻¹' G
    have hAGm : MeasurableSet AG := hG_m.preimage hYm
    have h_on_AG : ∫ ω in AG, f (X ω) • (Y ω - X ω) ∂P = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_restrict_mem hAGm, ae_restrict_of_ae hXY_on_G] with ω hωG heq
      simp [heq hωG]
    have hmap_AGc : (P.restrict AGᶜ).map φ = γ₀.restrict (Set.univ ×ˢ Gᶜ) := by
      have hGc_sub : Gᶜ ⊆ Eᶜ := Set.compl_subset_compl.2 fun x hx ↦ by
        change x ∈ ESeg G at hx; rw [ESeg_eq_G_sdiff_udomArg hGm] at hx; exact hx.1
      have hF_pre : F ⁻¹' (Set.univ ×ˢ Gᶜ) = Gᶜ := by ext y; simp [F]
      have h1 : (P.restrict AGᶜ).map φ = ((P.restrict (Y ⁻¹' Gᶜ)).map Y).map F := by
        rw [show φ = F ∘ Y from rfl, ← Measure.map_map hFm hYm]; rfl
      have h2 : ((ν.restrict Eᶜ).restrict Gᶜ).map F =
          ((ν.restrict Eᶜ).map F).restrict (Set.univ ×ˢ Gᶜ) := by
        conv_lhs => rw [← hF_pre]
        exact (Measure.restrict_map hFm (MeasurableSet.univ.prod hG_m.compl)).symm
      rw [h1, ← Measure.restrict_map hYm hG_m.compl,
        show ν.restrict Gᶜ = (ν.restrict Eᶜ).restrict Gᶜ from by
          rw [Measure.restrict_restrict hG_m.compl, Set.inter_eq_left.2 hGc_sub],
        h2, ← hγ₀_res, Measure.restrict_restrict (MeasurableSet.univ.prod hG_m.compl)]
      congr 1; ext z; simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, true_and,
        Set.mem_compl_iff]
      refine ⟨fun ⟨hz, _⟩ ↦ hz, fun hz ↦ ⟨hz, fun hzE ↦ hz ?_⟩⟩
      change z.2 ∈ ESeg G at hzE; rw [ESeg_eq_G_sdiff_udomArg hGm] at hzE; exact hzE.1
    have hsub_γ₀ : Integrable (fun z : R4 ↦ z.2 - z.1) γ₀ :=
      hγ₀m.integrable_snd.sub hγ₀m.integrable_fst
    have hg_γ₀ : Integrable (fun z : R4 ↦ f z.1 • (z.2 - z.1)) γ₀ :=
      hsub_γ₀.norm.mono' ((hfm.comp measurable_fst).aestronglyMeasurable.smul
        hsub_γ₀.aestronglyMeasurable) (ae_of_all γ₀ fun z ↦ by
          rw [norm_smul, Real.norm_eq_abs]; exact mul_le_of_le_one_left (norm_nonneg _) (hfb _))
    have h_on_SG : ∫ z in Set.univ ×ˢ G, f z.1 • (z.2 - z.1) ∂γ₀ = 0 := by
      by_cases hpos : 0 < ν G
      · have h10 := (lemma_10 hν hγ₀ hG hpos).2.2.2 f hfm ⟨1, hfb⟩
        rw [integral_smul_measure] at h10
        exact (smul_eq_zero.1 h10).resolve_left (ENNReal.toReal_pos
          (ENNReal.inv_ne_zero.2 (measure_ne_top ν G)) (ENNReal.inv_ne_top.2 hpos.ne')).ne'
      · have h0 : γ₀ (Set.univ ×ˢ G) = 0 := by
          rw [show (Set.univ ×ˢ G : Set R4) = Prod.snd ⁻¹' G from by ext; simp,
            ← Measure.map_apply measurable_snd hG_m, ← Measure.snd, (mem_Gamma_iff.1 hγ₀_mem).2]
          exact le_antisymm (not_lt.1 hpos) bot_le
        rw [Measure.restrict_eq_zero.2 h0, integral_zero_measure]
    have h_on_AGc : ∫ ω in AGᶜ, f (X ω) • (Y ω - X ω) ∂P = 0 := by
      have h_int_map := integral_map (μ := P.restrict AGᶜ) hφm.aemeasurable
        (f := fun z : R4 ↦ f z.1 • (z.2 - z.1))
        ((hfm.comp measurable_fst).aestronglyMeasurable.smul
          (continuous_snd.sub continuous_fst).aestronglyMeasurable)
      change ∫ z, f z.1 • (z.2 - z.1) ∂((P.restrict AGᶜ).map φ) =
        ∫ ω in AGᶜ, f (X ω) • (Y ω - X ω) ∂P at h_int_map
      have hcompl : (Set.univ ×ˢ G : Set R4)ᶜ = Set.univ ×ˢ Gᶜ := by ext; simp
      have hadd := integral_add_compl hSG_m hg_γ₀
      rw [h_on_SG, zero_add, hγ₀m.integral_comp_fst_smul_sub_eq_zero hfm ⟨1, hfb⟩] at hadd
      rw [← h_int_map, hmap_AGc, ← hcompl]
      exact hadd
    rw [hind, ← integral_add_compl hAGm hg_int, h_on_AG, h_on_AGc, add_zero]
  have hX_mem : X ∈ Xcal P Y := (mem_Xcal_iff).2
    ⟨hXm, hX_lp, ⟨dualOptMapFun G, measurable_dualOptMapFun hGm, ae_of_all P fun _ ↦ rfl⟩, hce⟩
  obtain ⟨hγ_mem, hcost_int_eq⟩ := law_prod_mem_Gamma_of_mem_Xcal hY hX_mem
  have hsupp₀ := (theorem_2_char hν hγ₀_mem hGm).1 ⟨hγ₀, hG⟩
  have hae_cost₀ : (fun z : R4 ↦ cost z.1 z.2) =ᵐ[γ₀] fun z ↦ (phiG G z.2).toReal :=
    (ae_iff.2 Measure.measure_compl_support).mono fun z hz ↦ by
      simpa only [EReal.toReal_coe] using congrArg EReal.toReal (hsupp₀ z hz)
  have hae_cost_P : (fun ω : Ω ↦ cost (X ω) (Y ω)) =ᵐ[P] fun ω ↦ (phiG G (Y ω)).toReal :=
    hcost_ae.mono fun ω hω ↦ by
      simpa only [EReal.toReal_coe] using congrArg EReal.toReal hω
  have hcost_eq_γ₀ : ∫ z, cost z.1 z.2 ∂γ = ∫ z, cost z.1 z.2 ∂γ₀ := by
    have h1 := integral_map (μ := P) hYm.aemeasurable
      (measurable_phiG G).ereal_toReal.aestronglyMeasurable
    have h0 := integral_map (μ := γ₀) measurable_snd.aemeasurable
      (measurable_phiG G).ereal_toReal.aestronglyMeasurable
    change ∫ y, (phiG G y).toReal ∂ν = ∫ ω, (phiG G (Y ω)).toReal ∂P at h1
    change ∫ y, (phiG G y).toReal ∂γ₀.snd = ∫ z, (phiG G z.2).toReal ∂γ₀ at h0
    rw [← hcost_int_eq, integral_congr_ae hae_cost_P, ← h1, ← (mem_Gamma_iff.1 hγ₀_mem).2, h0,
      ← integral_congr_ae hae_cost₀]
  have hγ_opt : IsOptimalPlan ν γ := (isOptimalPlan_def ν γ).2 ⟨hγ_mem, fun ζ hζ ↦
    hcost_eq_γ₀.symm ▸ ((isOptimalPlan_def ν γ₀).1 hγ₀).2 ζ hζ⟩
  have hX_opt : IsOptimalMap P Y X := (isOptimalMap_def P Y X).2 ⟨hX_mem, fun X' hX' ↦ by
    rw [hcost_int_eq, hcost_eq_γ₀]; exact plan_le_map hY hγ₀ hX'⟩
  have hsupp_X : (P.map X).support ⊆ G := by
    rw [← Measure.fst_map_prodMk hXm hYm]
    exact theorem_2_marginal_subset hγ_opt hG
  have hX_reg : IsDRegular (P.map X) :=
    isDRegular_map_of_theorem4_props hXm hYm hY hreg hGm hsupp_X hce hXY_on_G hcost_ae
  refine ⟨hX_mem, hX_opt, hγ_opt, hX_reg, fun X' hX' ↦ ?_, fun γ' hγ' ↦ ?_⟩
  · have hX'_m : Measurable X' := ((mem_Xcal_iff.1 ((isOptimalMap_def P Y X').1 hX').1)).1
    have hγ'_opt := law_optimalMap_isOptimalPlan hYm hY hX'
    have hae' := (optPlan_restrict_compl_ESeg_eq hν hreg hG hγ'_opt).1
    exact (ae_of_ae_map (hX'_m.prodMk hYm).aemeasurable hae').mono fun ω hω hnE ↦ by
      simp only [Function.comp_apply]; exact (hω hnE).symm
  · rw [(optPlan_restrict_compl_ESeg_eq hν hreg hG hγ_opt).2,
      (optPlan_restrict_compl_ESeg_eq hν hreg hG hγ').2]

end Theorem4

/-! ### 4. Global Uniqueness and Atomless Marginals (`\label{th:5}`) -/

section Theorem5

private theorem ordConnected_EHoriz_fst'' {G : Set R2} (hG : IsMaximalMonotoneSet G) (t : ℝ) :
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

private def swapSet'' (G : Set R2) : Set R2 := Prod.swap '' G

private theorem mem_swapSet''_iff {G : Set R2} {x : R2} : x ∈ swapSet'' G ↔ x.swap ∈ G :=
  ⟨fun ⟨_, hy, h⟩ ↦ h ▸ hy, fun hx ↦ ⟨x.swap, hx, Prod.swap_swap x⟩⟩

private theorem isMaximalMonotoneSet_swapSet'' {G : Set R2} (hG : IsMaximalMonotoneSet G) :
    IsMaximalMonotoneSet (swapSet'' G) := by
  rw [isMaximalMonotoneSet_iff_pointwise]
  have hGm := (isMonotoneSet_def G).1 ((isMaximalMonotoneSet_def G).1 hG).1
  refine ⟨(isMonotoneSet_def _).2 fun r hr s hs ↦ ?_, fun z hz ↦ mem_swapSet''_iff.2 ?_⟩
  · simpa [cost_apply, mul_comm] using
      hGm r.swap (mem_swapSet''_iff.1 hr) s.swap (mem_swapSet''_iff.1 hs)
  · refine ((isMaximalMonotoneSet_iff_pointwise G).1 hG).2 z.swap fun r hr ↦ ?_
    simpa [cost_apply, mul_comm] using hz r.swap (mem_swapSet''_iff.2 (by simpa using hr))

private theorem phiG_swapSet'' (G : Set R2) (y : R2) :
    phiG (swapSet'' G) y.swap = phiG G y := by
  refine le_antisymm (le_phiG_iff.2 fun x hx ↦ ?_) (le_phiG_iff.2 fun x hx ↦ ?_)
  · exact (phiG_le_cost (x := x.swap) (mem_swapSet''_iff.2 (by simpa using hx))).trans_eq
      (congrArg (Coe.coe : ℝ → EReal) (by simp [cost_apply, mul_comm]))
  · exact (phiG_le_cost (x := x.swap) (mem_swapSet''_iff.1 hx)).trans_eq
      (congrArg (Coe.coe : ℝ → EReal) (by simp [cost_apply, mul_comm]))

private theorem nullSingletonClass_snd_of_argG {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → R2} (hXm : Measurable X) (hYm : Measurable Y)
    [NullSingletonClass (P.map X)] [NullSingletonClass (P.map (fun ω ↦ (Y ω).2))]
    {G : Set R2} (hGm : IsMaximalMonotoneSet G)
    (hXG : ∀ᵐ ω ∂P, X ω ∈ G)
    (hcost : ∀ᵐ ω ∂P, (cost (X ω) (Y ω) : EReal) = phiG G (Y ω)) :
    NullSingletonClass (P.map (fun ω ↦ (X ω).2)) := ⟨fun t ↦ by
  have hX2m : Measurable (fun ω ↦ (X ω).2) := measurable_snd.comp hXm
  have hY2m : Measurable (fun ω ↦ (Y ω).2) := measurable_snd.comp hYm
  rw [Measure.map_apply hX2m (measurableSet_singleton t)]
  have hnotG : P (X ⁻¹' Gᶜ) = 0 := ae_iff.1 hXG
  have hsub_null {S : Set R2} (hS : S.Subsingleton) : P (X ⁻¹' S) = 0 :=
    hS.eq_empty_or_singleton.elim (fun h ↦ by simp [h]) fun ⟨z, hz⟩ ↦ by
      rw [hz, ← Measure.map_apply hXm (measurableSet_singleton z)]; exact measure_singleton z
  have hE_null : P (X ⁻¹' EHoriz G t) = 0 := by
    by_cases ht : t ∈ THoriz G
    · let H : Set R2 := EHoriz G t
      let H_int : Set R2 := intrinsicInterior ℝ H
      let H_left : Set R2 := {x ∈ H | ∀ u ∈ H, x.1 ≤ u.1}
      let H_right : Set R2 := {x ∈ H | ∀ u ∈ H, u.1 ≤ x.1}
      have hL_sub : H_left.Subsingleton := fun a ha b hb ↦ Prod.ext
        (le_antisymm (ha.2 b hb.1) (hb.2 a ha.1))
        ((mem_EHoriz_iff.1 ha.1).2.trans (mem_EHoriz_iff.1 hb.1).2.symm)
      have hR_sub : H_right.Subsingleton := fun a ha b hb ↦ Prod.ext
        (le_antisymm (hb.2 a ha.1) (ha.2 b hb.1))
        ((mem_EHoriz_iff.1 ha.1).2.trans (mem_EHoriz_iff.1 hb.1).2.symm)
      have h_sdiff : H \ H_int ⊆ H_left ∪ H_right := fun x ⟨hxH, hxn⟩ ↦ by
        by_contra hnot; simp only [Set.mem_union, not_or] at hnot
        obtain ⟨u, hu, hux⟩ : ∃ u ∈ H, u.1 < x.1 := by
          by_contra hn; push Not at hn; exact hnot.1 ⟨hxH, hn⟩
        obtain ⟨v, hv, hxv⟩ : ∃ v ∈ H, x.1 < v.1 := by
          by_contra hn; push Not at hn; exact hnot.2 ⟨hxH, hn⟩
        have hI := ordConnected_EHoriz_fst'' hGm t
        have memI {z : R2} (hz : z ∈ H) : z.1 ∈ ({x₁ : ℝ | (x₁, t) ∈ G}) := by
          change (z.1, t) ∈ G; rw [← (mem_EHoriz_iff.1 hz).2]; exact (mem_EHoriz_iff.1 hz).1
        have hx_int : x.1 ∈ interior {x₁ : ℝ | (x₁, t) ∈ G} := mem_interior.2
          ⟨Set.Ioo u.1 v.1, Set.Ioo_subset_Icc_self.trans (hI.out (memI hu) (memI hv)),
            isOpen_Ioo, hux, hxv⟩
        exact hxn (by
          change x ∈ intrinsicInterior ℝ (EHoriz G t)
          rw [intrinsicInterior_EHoriz hGm ht]
          exact ⟨hx_int, (mem_EHoriz_iff.1 hxH).2⟩)
      have h_int_sub : X ⁻¹' H_int ⊆
          (fun ω ↦ (Y ω).2) ⁻¹' {t} ∪ {ω | ¬ (cost (X ω) (Y ω) : EReal) = phiG G (Y ω)} := by
        intro ω hx
        by_cases hco : (cost (X ω) (Y ω) : EReal) = phiG G (Y ω)
        · left; change (Y ω).2 = t; by_contra hyt
          let x := X ω; let y := Y ω
          have hxH : x ∈ H := intrinsicInterior_subset hx
          have hxA : x ∈ ArgG G y := mem_ArgG_iff.2 ⟨(mem_EHoriz_iff.1 hxH).1, hco.symm⟩
          have hyG : y ∈ G := by
            by_contra hnG
            exact (mem_relBoundary_iff.1 (lemma_19_horiz hGm ht
              ⟨mem_domArg_iff.2 ⟨x, hxA⟩, hnG⟩ ⟨hxH, hxA⟩).1).2 hx
          have hc0 : cost x y = 0 := by
            rw [← EReal.coe_eq_coe_iff, EReal.coe_zero, hco]; exact (phiG_eq_zero_iff hGm).2 hyG
          rw [cost_apply, (mem_EHoriz_iff.1 hxH).2, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hc0
          have hxy1 : x.1 = y.1 := hc0.resolve_right (Ne.symm hyt)
          have hx_int' : x ∈ interior {x₁ : ℝ | (x₁, t) ∈ G} ×ˢ ({t} : Set ℝ) :=
            (intrinsicInterior_EHoriz hGm ht) ▸ hx
          obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hx_int'.1)
          have hLG : (x.1 - ε / 2, t) ∈ G := hball (Metric.mem_ball.2
            (by rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith))
          have hRG : (x.1 + ε / 2, t) ∈ G := hball (Metric.mem_ball.2
            (by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith))
          have hmono := (isMonotoneSet_def G).1 ((isMaximalMonotoneSet_def G).1 hGm).1
          have hc1 := hmono _ hLG _ hyG; have hc2 := hmono _ hRG _ hyG
          rw [cost_apply, ← hxy1] at hc1 hc2; dsimp only at hc1 hc2
          exact hyt (le_antisymm (by nlinarith) (by nlinarith))
        · exact Or.inr hco
      have h_int0 : P (X ⁻¹' H_int) = 0 := measure_mono_null h_int_sub (measure_union_null
        (by rw [← Measure.map_apply hY2m (measurableSet_singleton t)]; exact measure_singleton t)
        (ae_iff.1 hcost))
      have h_sdiff0 : P (X ⁻¹' (H \ H_int)) = 0 := measure_mono_null
        (Set.preimage_mono h_sdiff) (measure_union_null (hsub_null hL_sub) (hsub_null hR_sub))
      exact measure_mono_null (fun ω hω ↦ (em (X ω ∈ H_int)).elim Or.inr fun hn ↦ Or.inl ⟨hω, hn⟩)
        (measure_union_null h_sdiff0 h_int0)
    · exact hsub_null (Set.not_nontrivial_iff.1 (mt mem_THoriz_iff.2 ht))
  exact measure_mono_null (fun ω hω ↦ (em (X ω ∈ G)).elim
    (fun hg ↦ Or.inl (mem_EHoriz_iff.2 ⟨hg, hω⟩)) Or.inr) (measure_union_null hE_null hnotG)⟩

/-- **Theorem 5 (`\label{th:5}`)**: when `Y ∈ L²(P)` has $\mathcal{D}$-regular law `P.map Y`
with atomless one-dimensional marginals and `G` is a dual maximizer, `(P.map Y) (ESeg G) = 0`,
`X := DcPhi G ∘ Y` is the `P`-a.e. unique optimal map in `Xcal P Y`,
`γ := P.map (fun ω ↦ (X ω, Y ω))` is the unique optimal plan for `P.map Y`, `P.map X` is
$\mathcal{D}$-regular, and both coordinate marginals of `P.map X` are atomless. -/
theorem theorem_5 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ × ℝ} (hYm : Measurable Y) (hY : MemLp Y 2 P)
    (hreg : IsDRegular (P.map Y))
    [NullSingletonClass (P.map (fun ω ↦ (Y ω).1))]
    [NullSingletonClass (P.map (fun ω ↦ (Y ω).2))]
    {G : Set (ℝ × ℝ)} (hG : IsDualMaximizer (P.map Y) G) :
    let X := DcPhi G ∘ Y
    let γ := P.map (fun ω ↦ (X ω, Y ω))
    (P.map Y) (ESeg G) = 0 ∧
      IsOptimalMap P Y X ∧
      (∀ X' : Ω → ℝ × ℝ, IsOptimalMap P Y X' → X' =ᵐ[P] X) ∧
      IsOptimalPlan (P.map Y) γ ∧
      (∀ γ' : Measure ((ℝ × ℝ) × (ℝ × ℝ)), IsOptimalPlan (P.map Y) γ' → γ' = γ) ∧
      IsDRegular (P.map X) ∧
      NullSingletonClass (P.map (fun ω ↦ (X ω).1)) ∧
      NullSingletonClass (P.map (fun ω ↦ (X ω).2)) := by
  classical
  dsimp only
  let ν : Measure R2 := P.map Y
  have _ : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hYm.aemeasurable).2 inferInstance
  have hν : TauCeti.HasFiniteMoment 2 ν := hasFiniteMoment_two_of_memLp hYm hY
  have _ : NullSingletonClass ν := noAtoms_of_isDRegular hreg
  have hGm : IsMaximalMonotoneSet G := ((isDualMaximizer_def ν G).1 hG).1
  have hmonoG := ((isMaximalMonotoneSet_def G).1 hGm).1
  have hν_ESeg : ν (ESeg G) = 0 := by
    rw [ESeg_def G]
    have hY1m : Measurable (fun ω ↦ (Y ω).1) := measurable_fst.comp hYm
    have hY2m : Measurable (fun ω ↦ (Y ω).2) := measurable_snd.comp hYm
    have hV0 : ν (⋃ t ∈ TVert G, EVert G t) = 0 := by
      refine (measure_biUnion_null_iff (countable_TVert hmonoG)).2 fun t _ ↦ ?_
      rw [Measure.map_apply hYm (isClosed_EVert hGm t).measurableSet]
      have h10 : P ((fun ω ↦ (Y ω).1) ⁻¹' {t}) = 0 := by
        rw [← Measure.map_apply hY1m (measurableSet_singleton t)]
        exact measure_singleton t
      exact measure_mono_null (fun ω hω ↦ (mem_EVert_iff.1 hω).2) h10
    have hH0 : ν (⋃ t ∈ THoriz G, EHoriz G t) = 0 := by
      refine (measure_biUnion_null_iff (countable_THoriz hmonoG)).2 fun t _ ↦ ?_
      rw [Measure.map_apply hYm (isClosed_EHoriz hGm t).measurableSet]
      have h20 : P ((fun ω ↦ (Y ω).2) ⁻¹' {t}) = 0 := by
        rw [← Measure.map_apply hY2m (measurableSet_singleton t)]
        exact measure_singleton t
      exact measure_mono_null (fun ω hω ↦ (mem_EHoriz_iff.1 hω).2) h20
    exact measure_union_null hV0 hH0
  have hYnE : ∀ᵐ ω ∂P, Y ω ∉ ESeg G := by
    rw [ae_iff, show {a | ¬Y a ∉ ESeg G} = Y ⁻¹' ESeg G from by
      ext a; simp only [Set.mem_ofPred_eq, not_not, Set.mem_preimage]]
    rwa [← Measure.map_apply hYm (measurableSet_ESeg hGm)]
  let X₀ : Ω → R2 := dualOptMapFun G ∘ Y
  let X : Ω → R2 := DcPhi G ∘ Y
  let γ₀ : Measure R4 := P.map (fun ω ↦ (X₀ ω, Y ω))
  let γ : Measure R4 := P.map (fun ω ↦ (X ω, Y ω))
  have hXm : Measurable X := (measurable_DcPhi G).comp hYm
  have hX₀m : Measurable X₀ := (measurable_dualOptMapFun hGm).comp hYm
  have hXX₀ : X =ᵐ[P] X₀ := hYnE.mono fun ω hω ↦ by
    simp only [X, X₀, Function.comp_apply, dualOptMapFun_apply, hω, ↓reduceIte]
  obtain ⟨hX₀_mem, hX₀_opt, hγ₀_opt, hX₀_reg, hX₀_uniq, hγ₀_uniq⟩ :=
    theorem_4 hYm hY hreg hG
  obtain ⟨_, hX₀_lp, _, hce₀⟩ := (mem_Xcal_iff).1 hX₀_mem
  have hX_lp : MemLp X 2 P := hX₀_lp.ae_eq hXX₀.symm
  have hX_sm : StronglyMeasurable[MeasurableSpace.comap X inferInstance] X :=
    ((measurable_iff_comap_le (f := X)).2 le_rfl).stronglyMeasurable
  have hce : P[Y | MeasurableSpace.comap X inferInstance] =ᵐ[P] X := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq hXm.comap_le (hY.integrable one_le_two)
      (fun _ _ _ ↦ (hX_lp.integrable one_le_two).integrableOn) (fun s hs _ ↦ ?_)
      hX_sm.aestronglyMeasurable).symm
    obtain ⟨t, ht, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hs
    have hset : X ⁻¹' t =ᵐ[P] X₀ ⁻¹' t :=
      Filter.eventuallyEqSet_iff.2 (hXX₀.mono fun ω hω ↦ by simp [hω])
    have ht₀ : MeasurableSet[MeasurableSpace.comap X₀ inferInstance] (X₀ ⁻¹' t) := ⟨t, ht, rfl⟩
    calc ∫ ω in X ⁻¹' t, X ω ∂P
        = ∫ ω in X ⁻¹' t, X₀ ω ∂P :=
          setIntegral_congr_ae (ht.preimage hXm) (hXX₀.mono fun _ h _ ↦ h)
      _ = ∫ ω in X₀ ⁻¹' t, X₀ ω ∂P := setIntegral_congr_set hset
      _ = ∫ ω in X₀ ⁻¹' t, P[Y | MeasurableSpace.comap X₀ inferInstance] ω ∂P :=
          setIntegral_congr_ae (ht.preimage hX₀m) (hce₀.symm.mono fun _ h _ ↦ h)
      _ = ∫ ω in X₀ ⁻¹' t, Y ω ∂P :=
          setIntegral_condExp hX₀m.comap_le (hY.integrable one_le_two) ht₀
      _ = ∫ ω in X ⁻¹' t, Y ω ∂P := setIntegral_congr_set hset.symm
  have hX_mem : X ∈ Xcal P Y := (mem_Xcal_iff).2
    ⟨hXm, hX_lp, ⟨DcPhi G, measurable_DcPhi G, ae_of_all P fun _ ↦ rfl⟩, hce⟩
  have hcost_eq_int : ∫ ω, cost (X ω) (Y ω) ∂P = ∫ ω, cost (X₀ ω) (Y ω) ∂P :=
    integral_congr_ae (hXX₀.mono fun ω hω ↦ by simp [hω])
  have hX_opt : IsOptimalMap P Y X := (isOptimalMap_def P Y X).2
    ⟨hX_mem, fun X' hX' ↦ hcost_eq_int.symm ▸ ((isOptimalMap_def P Y X₀).1 hX₀_opt).2 X' hX'⟩
  have hX_map_eq : P.map X = P.map X₀ := Measure.map_congr hXX₀
  have hγ_eq : γ = γ₀ := Measure.map_congr (hXX₀.mono fun ω hω ↦ Prod.ext hω rfl)
  have hγ_opt : IsOptimalPlan ν γ := hγ_eq.symm ▸ hγ₀_opt
  have hX_reg : IsDRegular (P.map X) := hX_map_eq.symm ▸ hX₀_reg
  have _ : NullSingletonClass (P.map X) := noAtoms_of_isDRegular hX_reg
  have hsupp_X : (P.map X).support ⊆ G := by
    rw [← Measure.fst_map_prodMk hXm hYm]
    exact theorem_2_marginal_subset hγ_opt hG
  have hXG : ∀ᵐ ω ∂P, X ω ∈ G := ae_of_ae_map hXm.aemeasurable
    ((ae_iff.2 Measure.measure_compl_support).mono fun _ h ↦ hsupp_X h)
  obtain ⟨_, _, hae_cost, _⟩ := dualOptMapFun_ae_props hν hreg hG
  have hcost_X : ∀ᵐ ω ∂P, (cost (X ω) (Y ω) : EReal) = phiG G (Y ω) := by
    filter_upwards [hXX₀, ae_of_ae_map hYm.aemeasurable hae_cost] with ω hω hc
    simpa [X₀, hω] using hc
  have hnull2 : NullSingletonClass (P.map (fun ω ↦ (X ω).2)) :=
    nullSingletonClass_snd_of_argG hXm hYm hGm hXG hcost_X
  have hnull1 : NullSingletonClass (P.map (fun ω ↦ (X ω).1)) := by
    let Xs : Ω → R2 := fun ω ↦ (X ω).swap
    let Ys : Ω → R2 := fun ω ↦ (Y ω).swap
    have hXsm : Measurable Xs := continuous_swap.measurable.comp hXm
    have hYsm : Measurable Ys := continuous_swap.measurable.comp hYm
    have _ : NullSingletonClass (P.map Xs) := ⟨fun z ↦ by
      rw [Measure.map_apply hXsm (measurableSet_singleton z),
        show Xs ⁻¹' {z} = X ⁻¹' {z.swap} from by
          ext ω; simp [Xs, Prod.ext_iff, and_comm],
        ← Measure.map_apply hXm (measurableSet_singleton z.swap)]
      exact measure_singleton z.swap⟩
    have _ : NullSingletonClass (P.map (fun ω ↦ (Ys ω).2)) := by
      dsimp only [Ys, Prod.snd_swap]; infer_instance
    have hnull_s := nullSingletonClass_snd_of_argG (P := P) (X := Xs) (Y := Ys) hXsm hYsm
      (isMaximalMonotoneSet_swapSet'' hGm)
      (hXG.mono fun ω hω ↦ mem_swapSet''_iff.2 (by simpa [Xs] using hω))
      (hcost_X.mono fun ω hω ↦ by
        simp only [Xs, Ys, phiG_swapSet'', cost_apply, Prod.fst_swap, Prod.snd_swap]
        simpa [cost_apply, mul_comm] using hω)
    simpa [Xs, Ys] using hnull_s
  refine ⟨hν_ESeg, hX_opt, fun X' hX' ↦ ?_, hγ_opt, fun γ' hγ' ↦ ?_, hX_reg, hnull1, hnull2⟩
  · filter_upwards [hYnE, hX₀_uniq X' hX', hXX₀] with ω hnE heq h0
    exact (heq hnE).symm.trans h0.symm
  · have hγ'_mem : γ' ∈ Gamma ν := ((isOptimalPlan_def ν γ').1 hγ').1
    have hcompl_eq : {a : R4 | a ∉ Set.univ ×ˢ (ESeg G)ᶜ} = Prod.snd ⁻¹' ESeg G := by
      ext a; simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, true_and,
        Set.mem_compl_iff, not_not, Set.mem_preimage]
    have hγ_res : γ.restrict (Set.univ ×ˢ (ESeg G)ᶜ) = γ :=
      Measure.restrict_eq_self_of_ae_mem (ae_iff.2 <| by
        rw [hcompl_eq, ← Measure.map_apply measurable_snd (measurableSet_ESeg hGm),
          ← Measure.snd, (mem_Gamma_iff.1 ((isOptimalPlan_def ν γ).1 hγ_opt).1).2]
        exact hν_ESeg)
    have hγ'_res : γ'.restrict (Set.univ ×ˢ (ESeg G)ᶜ) = γ' :=
      Measure.restrict_eq_self_of_ae_mem (ae_iff.2 <| by
        rw [hcompl_eq, ← Measure.map_apply measurable_snd (measurableSet_ESeg hGm),
          ← Measure.snd, (mem_Gamma_iff.1 hγ'_mem).2]
        exact hν_ESeg)
    change γ' = γ
    rw [← hγ'_res, ← hγ_res, hγ_eq, hγ₀_uniq γ' hγ']

end Theorem5

end Papers.arxiv_1906_03309

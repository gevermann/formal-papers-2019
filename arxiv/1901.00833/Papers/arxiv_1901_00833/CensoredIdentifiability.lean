module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcos Matabuena, "Energy distance and
   kernel mean embedding for two sample survival test", arXiv:1901.00833 (v1),
   https://arxiv.org/abs/1901.00833v1. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_1901_00833.BenchmarkModels
public import Papers.arxiv_1901_00833.CensoredConsistency
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure

/-!
# Identifiability Regimes, Omnibus Power Consistency & Bounded-Censoring Counterexamples

Nonnegativity, conditional-law zero-characterization, identifiability regimes, and omnibus power
consistency of scaled right-censored energy and MMD test statistics (`document.tex`, Section
5.3.2, Theorem 3, lines 1380–1472), paired with bounded-censoring counterexamples (lines 1380–1382
& 1424) and explicit probability-space witnesses, proved in Lean under standard Lean axioms for
Marcos Matabuena, *"Energy distance and kernel mean embedding for two sample survival test"*,
`arXiv:1901.00833v1`.

## Main declarations

- `normalizedCensoredEnergy_nonneg`, `normalizedCensoredEnergy_eq_zero_iff`,
  `normalizedCensoredMmd_nonneg`, `normalizedCensoredMmd_eq_zero_iff`,
  `isCharacteristicKernel_comp_euclideanFinOneEquiv_symm`: nonnegativity and conditional-law
  equality characterization `censoredCondMeasure P₀ Q₀ = censoredCondMeasure P₁ Q₁`.
- `censoredCondMeasure_eq_self_of_compl_null`, `censoredCondMeasure_eq_iff_of_compl_null`,
  `censoredCondMeasure_eq_self_of_endpoint_eq_top`,
  `censoredCondMeasure_eq_iff_of_endpoint_eq_top`, `censoredCondMeasure_eq_iff_of_posObsSet_eq`:
  full-law identifiability under support containment or unbounded endpoints versus conditional-law
  identifiability on a common finite observation set.
- `tendsto_measureReal_scaled_gt_eq_one`,
  `tendsto_measureReal_scaledCensoredEnergyStat_gt_eq_one`,
  `tendsto_measureReal_scaledCensoredEnergyStat_const_gt_eq_one`,
  `tendsto_measureReal_scaledCensoredMmdStat_gt_eq_one`,
  `tendsto_measureReal_scaledCensoredMmdStat_const_gt_eq_one`,
  `tendsto_measureReal_scaledCensoredEnergyStat_gt_eq_one_of_compl_null`,
  `tendsto_measureReal_scaledCensoredMmdStat_gt_eq_one_of_compl_null`,
  `tendsto_measureReal_scaledCensoredEnergyStat_gt_eq_one_of_endpoint_eq_top`,
  `tendsto_measureReal_scaledCensoredMmdStat_gt_eq_one_of_endpoint_eq_top`: asymptotic power $1$
  along `atTop ×ˢ atTop` for bounded and constant critical thresholds.
- `exists_boundedEndpoint_same_censoredObs_law_ne`,
  `exists_boundedEndpoint_cdf_ne_on_Icc_and_normalizedCensored_eq_zero`: bounded-censoring
  counterexamples under `uniformMeasure 0 1`.
- `intendedDomain_unbounded_expMeasure_consistency_witness`,
  `intendedDomain_cureBenchmark_consistency_witness`: joint intended-domain inhabitation witnesses.

## Source correspondence

From `document.tex` (`arXiv:1901.00833v1`, Section 5.3.2,
lines 1380–1472):
- Theorem 3 nonnegativity, equality characterization, and omnibus power consistency under support
  containment or unbounded censoring (`normalizedCensoredEnergy_eq_zero_iff`,
  `normalizedCensoredMmd_eq_zero_iff`,
  `tendsto_measureReal_scaledCensoredEnergyStat_gt_eq_one`,
  `tendsto_measureReal_scaledCensoredMmdStat_gt_eq_one`,
  `tendsto_measureReal_scaledCensoredEnergyStat_gt_eq_one_of_compl_null`,
  `tendsto_measureReal_scaledCensoredMmdStat_gt_eq_one_of_compl_null`,
  `tendsto_measureReal_scaledCensoredEnergyStat_gt_eq_one_of_endpoint_eq_top`,
  `tendsto_measureReal_scaledCensoredMmdStat_gt_eq_one_of_endpoint_eq_top`).

## Formalization notes

- Section 5.3.2, Theorem 3, lines 1380–1382 & line 1424: when $\tau_0 = \tau_1 = \tau < \infty$
  without support containment (`P_j (posObsSet P_j Q_j)ᶜ > 0`), distinct continuous positive-support
  laws $P_0 \ne P_1$ agreeing on $(0, \tau]$ induce identical joint distributions of $(X, \delta)$
  under `Uniform(0, τ)` censoring so no test based on $(X, \delta)$ can separate them
  (`exists_boundedEndpoint_same_censoredObs_law_ne`), and distinct laws with proportional
  restrictions on $(0, \tau]$ but unequal subdistribution masses $P_0((0, \tau]) \ne P_1((0, \tau])$
  satisfy $P_0(1/2) \ne P_1(1/2)$ on $[0, \tau]$ while their normalized conditional laws
  $P_0'' = P_1''$ and limiting discrepancies coincide
  (`exists_boundedEndpoint_cdf_ne_on_Icc_and_normalizedCensored_eq_zero`).
-/
public section
open Filter Function MeasureTheory ProbabilityTheory Set
open TauCeti.Probability (uniformMeasure uniformMeasure_apply isProbabilityMeasure_uniformMeasure
  ae_mem_Ioc_uniformMeasure integrable_pow_expMeasure)
open scoped ENNReal Topology
namespace Papers.arxiv_1901_00833
/-! ### 1. Nonnegativity, Conditional-Law Zero-Characterization & Identifiability Regimes -/
section IdentifiabilityRegimes
private lemma integrable_rpow_abs_censoredCondMeasure {P Q : Measure ℝ} {α : ℝ} (hpos : 0 <
    P.real (posObsSet P Q)) (hg : Integrable (fun x : ℝ ↦ |x| ^ α) (censoredLimitMeasure P Q)) :
    Integrable (fun x : ℝ ↦ |x| ^ α) (censoredCondMeasure P Q) := by
  have hne : P (posObsSet P Q) ≠ 0 := fun h0 ↦ by simp [measureReal_def, h0] at hpos
  rw [censoredCondMeasure_def, ProbabilityTheory.cond, ← censoredLimitMeasure_def]
  exact hg.smul_measure (ENNReal.inv_ne_top.mpr hne)
/-- Nonnegativity of `normalizedCensoredEnergy α P₀ Q₀ P₁ Q₁` for $\alpha \in (0, 2)$. -/
theorem normalizedCensoredEnergy_nonneg {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {P₀ Q₀ P₁ Q₁ :
    Measure ℝ} [IsFiniteMeasure P₀] [IsFiniteMeasure P₁] (hpos₀ : 0 < P₀.real (posObsSet P₀ Q₀))
    (hpos₁ : 0 < P₁.real (posObsSet P₁ Q₁)) (hg₀ : Integrable (fun x : ℝ ↦ |x| ^ α)
    (censoredLimitMeasure P₀ Q₀)) (hg₁ : Integrable (fun y : ℝ ↦ |y| ^ α) (censoredLimitMeasure
    P₁ Q₁)) : 0 ≤ normalizedCensoredEnergy α P₀ Q₀ P₁ Q₁ := by
  have := isProbabilityMeasure_censoredCondMeasure hpos₀
  have := isProbabilityMeasure_censoredCondMeasure hpos₁; rw [normalizedCensoredEnergy_def]
  exact realAlphaEnergyDist_nonneg hα0 hα2 (integrable_rpow_abs_censoredCondMeasure hpos₀ hg₀)
    (integrable_rpow_abs_censoredCondMeasure hpos₁ hg₁)
/-- Conditional-law zero-characterization of `normalizedCensoredEnergy` ($\alpha \in (0, 2)$). -/
theorem normalizedCensoredEnergy_eq_zero_iff {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {P₀ Q₀ P₁ Q₁ :
    Measure ℝ} [IsFiniteMeasure P₀] [IsFiniteMeasure P₁] (hpos₀ : 0 < P₀.real (posObsSet P₀ Q₀))
    (hpos₁ : 0 < P₁.real (posObsSet P₁ Q₁)) (hg₀ : Integrable (fun x : ℝ ↦ |x| ^ α)
    (censoredLimitMeasure P₀ Q₀)) (hg₁ : Integrable (fun y : ℝ ↦ |y| ^ α) (censoredLimitMeasure
    P₁ Q₁)) : normalizedCensoredEnergy α P₀ Q₀ P₁ Q₁ = 0 ↔ censoredCondMeasure P₀ Q₀ =
    censoredCondMeasure P₁ Q₁ := by
  have := isProbabilityMeasure_censoredCondMeasure hpos₀
  have := isProbabilityMeasure_censoredCondMeasure hpos₁; rw [normalizedCensoredEnergy_def]
  exact realAlphaEnergyDist_eq_zero_iff hα0 hα2 (integrable_rpow_abs_censoredCondMeasure hpos₀
    hg₀) (integrable_rpow_abs_censoredCondMeasure hpos₁ hg₁)
/-- Nonnegativity of `normalizedCensoredMmd` for any bounded continuous PSD kernel `K`. -/
theorem normalizedCensoredMmd_nonneg {K : ℝ → ℝ → ℝ} (hK_psd : Matrix.PosSemidef K) (hK_cont :
    Continuous (Function.uncurry K)) {C : ℝ} (hK_bdd : ∀ x, K x x ≤ C) {P₀ Q₀ P₁ Q₁ : Measure ℝ}
    [IsFiniteMeasure P₀] [IsFiniteMeasure P₁] (hpos₀ : 0 < P₀.real (posObsSet P₀ Q₀)) (hpos₁ : 0
    < P₁.real (posObsSet P₁ Q₁)) : 0 ≤ normalizedCensoredMmd K P₀ Q₀ P₁ Q₁ := by
  have := isProbabilityMeasure_censoredCondMeasure hpos₀
  have := isProbabilityMeasure_censoredCondMeasure hpos₁; rw [normalizedCensoredMmd_def]
  exact mmdSq_nonneg_of_posSemidef_of_bounded hK_psd hK_cont hK_bdd _ _
/-- Conditional-law zero-characterization of `normalizedCensoredMmd` for characteristic `K`. -/
theorem normalizedCensoredMmd_eq_zero_iff {K : ℝ → ℝ → ℝ} (hK_char : IsCharacteristicKernel K)
    {P₀ Q₀ P₁ Q₁ : Measure ℝ} [IsFiniteMeasure P₀] [IsFiniteMeasure P₁] (hpos₀ : 0 < P₀.real
    (posObsSet P₀ Q₀)) (hpos₁ : 0 < P₁.real (posObsSet P₁ Q₁)) : normalizedCensoredMmd K P₀ Q₀ P₁
    Q₁ = 0 ↔ censoredCondMeasure P₀ Q₀ = censoredCondMeasure P₁ Q₁ := by
  rw [normalizedCensoredMmd_def]; exact (isCharacteristicKernel_iff.mp hK_char).2 _ _
    (isProbabilityMeasure_censoredCondMeasure hpos₀)
    (isProbabilityMeasure_censoredCondMeasure hpos₁)
/-- Pulling back a characteristic kernel on `EuclideanSpace ℝ (Fin 1)` yields one on `ℝ`. -/
theorem isCharacteristicKernel_comp_euclideanFinOneEquiv_symm {K₁ : EuclideanSpace ℝ (Fin 1) →
    EuclideanSpace ℝ (Fin 1) → ℝ} (hK₁ : IsCharacteristicKernel K₁) : IsCharacteristicKernel (fun
    x y : ℝ ↦ K₁ (euclideanFinOneEquiv.symm x) (euclideanFinOneEquiv.symm y)) := by
  let e := euclideanFinOneEquiv.symm; have hm := e.isometry.isClosedEmbedding.measurableEmbedding
  obtain ⟨hpsd₁, hchar₁⟩ := isCharacteristicKernel_iff.mp hK₁
  rw [isCharacteristicKernel_iff]; refine ⟨?_, fun μ ν hμ hν ↦ ?_⟩
  · rw [TauCeti.posSemidef_iff_finite_sum.{0, 0, 0}] at hpsd₁ ⊢
    exact ⟨fun x y ↦ hpsd₁.1 (e x) (e y), fun v c ↦ hpsd₁.2 (e ∘ v) c⟩
  · have hμ' := (Measure.isProbabilityMeasure_map_iff hm.measurable.aemeasurable).mpr hμ
    have hν' := (Measure.isProbabilityMeasure_map_iff hm.measurable.aemeasurable).mpr hν
    have hint_eq : ∀ α β : Measure ℝ, (∫ x, ∫ y, K₁ (e x) (e y) ∂β ∂α) =
        ∫ x, ∫ y, K₁ x y ∂(β.map e) ∂(α.map e) := fun α β ↦ by
      rw [hm.integral_map]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [hm.integral_map])
    rw [mmdSq_def, hint_eq μ μ, hint_eq ν ν, hint_eq μ ν, ← mmdSq_def, hchar₁ (μ.map e) (ν.map e)
      hμ' hν']; refine ⟨fun hmap ↦ ?_, fun h ↦ h ▸ rfl⟩
    have hinv : ∀ τ : Measure ℝ, (τ.map e).map euclideanFinOneEquiv = τ := fun τ ↦ by
      rw [Measure.map_map euclideanFinOneEquiv.continuous.measurable hm.measurable]; simp [e]
    rw [← hinv μ, ← hinv ν, hmap]
/-- Support containment (`P (posObsSet P Q)ᶜ = 0`) implies `censoredCondMeasure P Q = P`. -/
theorem censoredCondMeasure_eq_self_of_compl_null {P Q : Measure ℝ} [IsProbabilityMeasure P]
    (hnull : P (posObsSet P Q)ᶜ = 0) : P.real (posObsSet P Q) = 1 ∧ censoredCondMeasure P Q = P
    := by
  have hc := prob_compl_eq_one_sub (measurableSet_posObsSet P Q) (μ := P); rw [hnull] at hc
  have hP1 : P (posObsSet P Q) = 1 := le_antisymm prob_le_one (tsub_eq_zero_iff_le.mp hc.symm)
  refine ⟨by simp [measureReal_def, hP1], ?_⟩
  rw [censoredCondMeasure_def, ProbabilityTheory.cond, hP1, inv_one, one_smul,
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hnull)]
/-- Under support containment in both groups, `censoredCondMeasure` equality is `P₀ = P₁`. -/
theorem censoredCondMeasure_eq_iff_of_compl_null {P₀ Q₀ P₁ Q₁ : Measure ℝ} [IsProbabilityMeasure
    P₀] [IsProbabilityMeasure P₁] (hnull₀ : P₀ (posObsSet P₀ Q₀)ᶜ = 0) (hnull₁ : P₁ (posObsSet P₁
    Q₁)ᶜ = 0) : censoredCondMeasure P₀ Q₀ = censoredCondMeasure P₁ Q₁ ↔ P₀ = P₁ := by
  rw [(censoredCondMeasure_eq_self_of_compl_null hnull₀).2,
    (censoredCondMeasure_eq_self_of_compl_null hnull₁).2]
/-- When `censoredEndpoint P Q = ⊤` for atomless laws, `censoredCondMeasure P Q = P`. -/
theorem censoredCondMeasure_eq_self_of_endpoint_eq_top {P Q : Measure ℝ} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [NullSingletonClass P] [NullSingletonClass Q] (hτ : censoredEndpoint
    P Q = ⊤) : posObsSet P Q = Set.univ ∧ P.real (posObsSet P Q) = 1 ∧ censoredCondMeasure P Q =
    P := by
  have huniv : posObsSet P Q = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦
    (mem_posObsSet_iff_lt_censoredEndpoint P Q x).mpr (hτ ▸ EReal.coe_lt_top x)
  have hnull : P (posObsSet P Q)ᶜ = 0 := by simp [huniv]
  exact ⟨huniv, (censoredCondMeasure_eq_self_of_compl_null hnull).1,
    (censoredCondMeasure_eq_self_of_compl_null hnull).2⟩
/-- When both right endpoints equal `⊤`, `censoredCondMeasure` equality is `P₀ = P₁`. -/
theorem censoredCondMeasure_eq_iff_of_endpoint_eq_top {P₀ Q₀ P₁ Q₁ : Measure ℝ}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure Q₀] [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure Q₁] [NullSingletonClass P₀] [NullSingletonClass Q₀] [NullSingletonClass
    P₁] [NullSingletonClass Q₁] (hτ₀ : censoredEndpoint P₀ Q₀ = ⊤) (hτ₁ : censoredEndpoint P₁ Q₁
    = ⊤) : censoredCondMeasure P₀ Q₀ = censoredCondMeasure P₁ Q₁ ↔ P₀ = P₁ := by
  rw [(censoredCondMeasure_eq_self_of_endpoint_eq_top hτ₀).2.2,
    (censoredCondMeasure_eq_self_of_endpoint_eq_top hτ₁).2.2]
/-- On a common region `S`, `censoredCondMeasure` equality is `cond P₀ S = cond P₁ S`. -/
theorem censoredCondMeasure_eq_iff_of_posObsSet_eq {P₀ Q₀ P₁ Q₁ : Measure ℝ} {S : Set ℝ} (hS₀ :
    posObsSet P₀ Q₀ = S) (hS₁ : posObsSet P₁ Q₁ = S) : censoredCondMeasure P₀ Q₀ =
    censoredCondMeasure P₁ Q₁ ↔ ProbabilityTheory.cond P₀ S = ProbabilityTheory.cond P₁ S := by
  rw [censoredCondMeasure_def, censoredCondMeasure_def, hS₀, hS₁]
end IdentifiabilityRegimes
/-! ### 2. Omnibus Asymptotic Power Consistency of Scaled Censored Test Statistics -/
section OmnibusPowerConsistency
/-- General omnibus power-consistency lemma for `μ`-a.e. measurable `U p → Δ > 0` in probability
against any upper-bounded sequence `c : ℕ × ℕ → ℝ`. -/
theorem tendsto_measureReal_scaled_gt_eq_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {U : ℕ × ℕ → Ω → ℝ} {Δ : ℝ} (hU_aem : ∀ p, AEMeasurable (U p) μ) (hU
    : TendstoInMeasure μ U (atTop ×ˢ atTop) (fun _ ↦ Δ)) (hΔ : 0 < Δ) {c : ℕ × ℕ → ℝ} (hc : ∃ M :
    ℝ, ∀ p, c p ≤ M) : Tendsto (fun p : ℕ × ℕ ↦ μ.real {ω | c p < (((p.1 : ℝ) * (p.2 : ℝ)) /
    ((p.1 : ℝ) + (p.2 : ℝ))) * U p ω}) (atTop ×ˢ atTop) (𝓝 1) := by
  obtain ⟨M, hM⟩ := hc; let Mpos : ℝ := max M 0; let L : ℝ := 2 * Mpos / Δ + 1
  have hL_pos : 0 < L := by dsimp [L, Mpos]; positivity
  let N₀ : ℕ := Nat.ceil (2 * L) + 1
  have hN₀_ge : 2 * L ≤ (N₀ : ℝ) := by
    have h1 : 2 * L ≤ (Nat.ceil (2 * L) : ℝ) := Nat.le_ceil _; dsimp [N₀]; push_cast; linarith
  let G : ℕ × ℕ → Set Ω := fun p ↦ U p ⁻¹' Metric.ball Δ (Δ / 2)
  have hG_null : ∀ p, NullMeasurableSet (G p) μ := fun p ↦
    (hU_aem p).nullMeasurableSet_preimage Metric.isOpen_ball.measurableSet
  have hGc_tend : Tendsto (fun p ↦ μ (G p)ᶜ) (atTop ×ˢ atTop) (𝓝 0) :=
    ((tendstoInMeasure_iff_dist.mp hU) (Δ / 2) (half_pos hΔ)).congr fun p ↦
      congrArg μ (by ext ω; simp [G, Metric.mem_ball, not_lt])
  have hlow_tend : Tendsto (fun p ↦ 1 - μ.real (G p)ᶜ) (atTop ×ˢ atTop) (𝓝 1) := by
    have h0 : Tendsto (fun p ↦ μ.real (G p)ᶜ) (atTop ×ˢ atTop) (𝓝 0) := by
      simpa only [Function.comp_def, measureReal_def, ENNReal.toReal_zero] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hGc_tend
    simpa using tendsto_const_nhds.sub h0
  have hev_sub : ∀ᶠ p : ℕ × ℕ in atTop ×ˢ atTop, 1 - μ.real (G p)ᶜ ≤
      μ.real {ω | c p < (((p.1 : ℝ) * (p.2 : ℝ)) / ((p.1 : ℝ) + (p.2 : ℝ))) * U p ω} := by
    filter_upwards [prod_mem_prod (Ici_mem_atTop N₀) (Ici_mem_atTop N₀)] with p hp
    have hp1 : 2 * L ≤ (p.1 : ℝ) := hN₀_ge.trans (by exact_mod_cast hp.1)
    have hp2 : 2 * L ≤ (p.2 : ℝ) := hN₀_ge.trans (by exact_mod_cast hp.2)
    have hscale : L ≤ ((p.1 : ℝ) * (p.2 : ℝ)) / ((p.1 : ℝ) + (p.2 : ℝ)) := by
      rw [le_div_iff₀ (by linarith)]; nlinarith
    have hsub : G p ⊆ {ω | c p < (((p.1 : ℝ) * (p.2 : ℝ)) / ((p.1 : ℝ) + (p.2 : ℝ))) * U p ω} :=
      fun ω hω ↦ by
        have habs : |U p ω - Δ| < Δ / 2 := by simpa [G, Metric.mem_ball, Real.dist_eq] using hω
        have hprod_gt : L * (Δ / 2) <
            (((p.1 : ℝ) * (p.2 : ℝ)) / ((p.1 : ℝ) + (p.2 : ℝ))) * U p ω :=
          (mul_le_mul_of_nonneg_right hscale (by positivity)).trans_lt
            (mul_lt_mul_of_pos_left (by linarith [(abs_lt.mp habs).1]) (hL_pos.trans_le hscale))
        have hLΔ : Mpos < L * (Δ / 2) := by dsimp [L]; field_simp [hΔ.ne']; linarith
        exact (hM p).trans_lt ((le_max_left M 0).trans_lt (hLΔ.trans hprod_gt))
    have hc_eq : μ (G p) = 1 - μ (G p)ᶜ := by
      simpa only [compl_compl] using prob_compl_eq_one_sub₀ (hG_null p).compl
    have hGp_eq : μ.real (G p) = 1 - μ.real (G p)ᶜ := by
      rw [measureReal_def, hc_eq, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,
        ENNReal.toReal_one, ← measureReal_def]
    exact hGp_eq ▸ measureReal_mono hsub
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tend tendsto_const_nhds hev_sub
    (Eventually.of_forall fun _ ↦ measureReal_le_one)
private abbrev ObsTuple (m₀ m₁ : ℕ) : Type :=
  ((Fin m₀ → ℝ) × (Fin m₀ → Bool)) × ((Fin m₁ → ℝ) × (Fin m₁ → Bool))
private lemma measurable_kmDoubleRatio {m₀ m₁ : ℕ} (s : Fin m₀ → Finset (Fin m₁)) (f : ℝ → ℝ → ℝ)
    (hf : Measurable (Function.uncurry f)) : Measurable fun q : ObsTuple m₀ m₁ ↦ (∑ i : Fin m₀, ∑
    j ∈ s i, kmWeight q.1.1 q.1.2 i * kmWeight q.2.1 q.2.2 j * f (q.1.1 i) (q.2.1 j)) / (∑ i :
    Fin m₀, ∑ j ∈ s i, kmWeight q.1.1 q.1.2 i * kmWeight q.2.1 q.2.2 j) := by
  have hmW₀ := fun i : Fin m₀ ↦ (measurable_kmWeight_pair i).comp (measurable_fst : Measurable
    fun q : ObsTuple m₀ m₁ ↦ q.1)
  have hmW₁ := fun j : Fin m₁ ↦ (measurable_kmWeight_pair j).comp (measurable_snd : Measurable
    fun q : ObsTuple m₀ m₁ ↦ q.2)
  have hmX₀ : ∀ i : Fin m₀, Measurable fun q : ObsTuple m₀ m₁ ↦ q.1.1 i := fun i ↦
    (measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)
  have hmX₁ : ∀ j : Fin m₁, Measurable fun q : ObsTuple m₀ m₁ ↦ q.2.1 j := fun j ↦
    (measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)
  exact (Finset.measurable_sum Finset.univ fun i _ ↦ Finset.measurable_sum (s i) fun j _ ↦ ((hmW₀
    i).mul (hmW₁ j)).mul (hf.comp ((hmX₀ i).prodMk (hmX₁ j)))).div (Finset.measurable_sum
    Finset.univ fun i _ ↦ Finset.measurable_sum (s i) fun j _ ↦ (hmW₀ i).mul (hmW₁ j))
private lemma measurable_censoredMmdUStat_tuple {n₀ n₁ : ℕ} {K : ℝ → ℝ → ℝ} (hK : Measurable
    (Function.uncurry K)) : Measurable fun q : ObsTuple n₀ n₁ ↦ censoredMmdUStat K q.1.1 q.1.2
    q.2.1 q.2.2 := by
  simp_rw [censoredMmdUStat_def]
  exact (((measurable_kmDoubleRatio (fun i ↦ Finset.univ.erase i) K hK).comp
    (measurable_fst.prodMk measurable_fst)).add ((measurable_kmDoubleRatio (fun i ↦
    Finset.univ.erase i) K hK).comp (measurable_snd.prodMk measurable_snd))).sub
    (measurable_const.mul (measurable_kmDoubleRatio (fun _ ↦ Finset.univ) K hK))
private lemma measurable_censoredEnergyUStat_tuple {n₀ n₁ : ℕ} (α : ℝ) : Measurable fun q :
    ObsTuple n₀ n₁ ↦ censoredEnergyUStat α q.1.1 q.1.2 q.2.1 q.2.2 := by
  have heq : (fun q : ObsTuple n₀ n₁ ↦ censoredEnergyUStat α q.1.1 q.1.2 q.2.1 q.2.2) =
      fun q ↦ -censoredMmdUStat (fun x y : ℝ ↦ |x - y| ^ α) q.1.1 q.1.2 q.2.1 q.2.2 := by
    ext q; rw [censoredEnergyUStat_def, censoredMmdUStat_def]; ring
  rw [heq]; exact (measurable_censoredMmdUStat_tuple
    ((continuous_abs.measurable.comp (measurable_fst.sub measurable_snd)).pow_const α)).neg
private lemma aemeasurable_obsPair {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (n : ℕ) {T C :
    ℕ → Ω → ℝ} (hT : ∀ i, AEMeasurable (T i) μ) (hC : ∀ i, AEMeasurable (C i) μ) : AEMeasurable
    (fun ω ↦ (fun i : Fin n ↦ censoredTime (T i) (C i) ω, fun i : Fin n ↦ eventIndicator (T i) (C
    i) ω)) μ := by
  have hm_dec : Measurable (fun p : ℝ × ℝ ↦ decide (p.1 ≤ p.2)) := by
    simpa only [eventIndicator_def] using measurable_eventIndicator
      (measurable_fst : Measurable (Prod.fst : ℝ × ℝ → ℝ)) measurable_snd
  simp_rw [censoredTime_def, eventIndicator_def]
  exact (AEMeasurable.of_eval fun i : Fin n ↦ (hT i).min (hC i)).prodMk (AEMeasurable.of_eval fun
    i : Fin n ↦ hm_dec.comp_aemeasurable ((hT i).prodMk (hC i)))
private lemma aemeasurable_obsTuple_comp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n₀ n₁ :
    ℕ} {T₀ C₀ T₁ C₁ : ℕ → Ω → ℝ} (hT₀ : ∀ i, AEMeasurable (T₀ i) μ) (hC₀ : ∀ i, AEMeasurable (C₀
    i) μ) (hT₁ : ∀ j, AEMeasurable (T₁ j) μ) (hC₁ : ∀ j, AEMeasurable (C₁ j) μ) {F : ObsTuple n₀
    n₁ → ℝ} (hF : Measurable F) : AEMeasurable (fun ω ↦ F (((fun i : Fin n₀ ↦ censoredTime (T₀ i)
    (C₀ i) ω), (fun i : Fin n₀ ↦ eventIndicator (T₀ i) (C₀ i) ω)), ((fun j : Fin n₁ ↦
    censoredTime (T₁ j) (C₁ j) ω), (fun j : Fin n₁ ↦ eventIndicator (T₁ j) (C₁ j) ω)))) μ :=
  hF.comp_aemeasurable
    ((aemeasurable_obsPair n₀ hT₀ hC₀).prodMk (aemeasurable_obsPair n₁ hT₁ hC₁))
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {T₀ C₀ T₁ C₁ : ℕ → Ω → ℝ} {P₀ Q₀ P₁ Q₁ : Measure ℝ}
  [NullSingletonClass P₀] [NullSingletonClass Q₀] [NullSingletonClass P₁] [NullSingletonClass Q₁]
private lemma hasLaw_prob {X : Ω → ℝ} {R : Measure ℝ} (h : HasLaw X R μ) : IsProbabilityMeasure R
    := h.isProbabilityMeasure_iff.mp inferInstance
/-- **Omnibus Power Consistency of `scaledCensoredEnergyStat`** for $\alpha \in (0, 2)$ whenever
`censoredCondMeasure P₀ Q₀ ≠ censoredCondMeasure P₁ Q₁`. -/
theorem tendsto_measureReal_scaledCensoredEnergyStat_gt_eq_one (hIndep₀ : iIndepFun (fun i ω ↦
    (T₀ i ω, C₀ i ω)) μ) (hTC₀ : ∀ i, IndepFun (T₀ i) (C₀ i) μ) (hT₀ : ∀ i, HasLaw (T₀ i) P₀ μ)
    (hC₀ : ∀ i, HasLaw (C₀ i) Q₀ μ) (hIndep₁ : iIndepFun (fun j ω ↦ (T₁ j ω, C₁ j ω)) μ) (hTC₁ :
    ∀ j, IndepFun (T₁ j) (C₁ j) μ) (hT₁ : ∀ j, HasLaw (T₁ j) P₁ μ) (hC₁ : ∀ j, HasLaw (C₁ j) Q₁
    μ) (hpos₀ : 0 < P₀.real (posObsSet P₀ Q₀)) (hpos₁ : 0 < P₁.real (posObsSet P₁ Q₁)) {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) (hg₀ : Integrable (fun x : ℝ ↦ |x| ^ α) (censoredLimitMeasure P₀
    Q₀)) (hg₁ : Integrable (fun y : ℝ ↦ |y| ^ α) (censoredLimitMeasure P₁ Q₁)) (halt :
    censoredCondMeasure P₀ Q₀ ≠ censoredCondMeasure P₁ Q₁) {c : ℕ × ℕ → ℝ} (hc : ∃ M : ℝ, ∀ p, c
    p ≤ M) : Tendsto (fun p : ℕ × ℕ ↦ μ.real {ω | c p < scaledCensoredEnergyStat α (fun i : Fin
    p.1 ↦ censoredTime (T₀ i) (C₀ i) ω) (fun i ↦ eventIndicator (T₀ i) (C₀ i) ω) (fun j : Fin p.2
    ↦ censoredTime (T₁ j) (C₁ j) ω) (fun j ↦ eventIndicator (T₁ j) (C₁ j) ω)}) (atTop ×ˢ atTop)
    (𝓝 1) := by
  have := hasLaw_prob (hT₀ 0); have := hasLaw_prob (hT₁ 0)
  have hΔ_nn := normalizedCensoredEnergy_nonneg hα0 hα2 hpos₀ hpos₁ hg₀ hg₁
  have hΔ_ne := mt (normalizedCensoredEnergy_eq_zero_iff hα0 hα2 hpos₀ hpos₁ hg₀ hg₁).mp halt
  simp_rw [scaledCensoredEnergyStat_def]; exact tendsto_measureReal_scaled_gt_eq_one (fun _ ↦
    aemeasurable_obsTuple_comp (fun i ↦ (hT₀ i).aemeasurable) (fun i ↦ (hC₀ i).aemeasurable) (fun
    j ↦ (hT₁ j).aemeasurable) (fun j ↦ (hC₁ j).aemeasurable)
    (measurable_censoredEnergyUStat_tuple α)) (tendstoInMeasure_censoredEnergyUStat hIndep₀ hTC₀
    hT₀ hC₀ hIndep₁ hTC₁ hT₁ hC₁ hpos₀ hpos₁ hα0 hg₀ hg₁) (lt_of_le_of_ne hΔ_nn (Ne.symm hΔ_ne))
    hc
/-- Fixed-threshold corollary of `tendsto_measureReal_scaledCensoredEnergyStat_gt_eq_one`. -/
theorem tendsto_measureReal_scaledCensoredEnergyStat_const_gt_eq_one (hIndep₀ : iIndepFun (fun i
    ω ↦ (T₀ i ω, C₀ i ω)) μ) (hTC₀ : ∀ i, IndepFun (T₀ i) (C₀ i) μ) (hT₀ : ∀ i, HasLaw (T₀ i) P₀
    μ) (hC₀ : ∀ i, HasLaw (C₀ i) Q₀ μ) (hIndep₁ : iIndepFun (fun j ω ↦ (T₁ j ω, C₁ j ω)) μ) (hTC₁
    : ∀ j, IndepFun (T₁ j) (C₁ j) μ) (hT₁ : ∀ j, HasLaw (T₁ j) P₁ μ) (hC₁ : ∀ j, HasLaw (C₁ j) Q₁
    μ) (hpos₀ : 0 < P₀.real (posObsSet P₀ Q₀)) (hpos₁ : 0 < P₁.real (posObsSet P₁ Q₁)) {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) (hg₀ : Integrable (fun x : ℝ ↦ |x| ^ α) (censoredLimitMeasure P₀
    Q₀)) (hg₁ : Integrable (fun y : ℝ ↦ |y| ^ α) (censoredLimitMeasure P₁ Q₁)) (halt :
    censoredCondMeasure P₀ Q₀ ≠ censoredCondMeasure P₁ Q₁) (c : ℝ) : Tendsto (fun p : ℕ × ℕ ↦
    μ.real {ω | c < scaledCensoredEnergyStat α (fun i : Fin p.1 ↦ censoredTime (T₀ i) (C₀ i) ω)
    (fun i ↦ eventIndicator (T₀ i) (C₀ i) ω) (fun j : Fin p.2 ↦ censoredTime (T₁ j) (C₁ j) ω)
    (fun j ↦ eventIndicator (T₁ j) (C₁ j) ω)}) (atTop ×ˢ atTop) (𝓝 1) :=
  tendsto_measureReal_scaledCensoredEnergyStat_gt_eq_one hIndep₀ hTC₀ hT₀ hC₀ hIndep₁ hTC₁ hT₁ hC₁
    hpos₀ hpos₁ hα0 hα2 hg₀ hg₁ halt ⟨c, fun _ ↦ le_rfl⟩
/-- **Omnibus Power Consistency of `scaledCensoredMmdStat`** for any bounded continuous
characteristic kernel `K` whenever `censoredCondMeasure P₀ Q₀ ≠ censoredCondMeasure P₁ Q₁`. -/
theorem tendsto_measureReal_scaledCensoredMmdStat_gt_eq_one (hIndep₀ : iIndepFun (fun i ω ↦ (T₀ i
    ω, C₀ i ω)) μ) (hTC₀ : ∀ i, IndepFun (T₀ i) (C₀ i) μ) (hT₀ : ∀ i, HasLaw (T₀ i) P₀ μ) (hC₀ :
    ∀ i, HasLaw (C₀ i) Q₀ μ) (hIndep₁ : iIndepFun (fun j ω ↦ (T₁ j ω, C₁ j ω)) μ) (hTC₁ : ∀ j,
    IndepFun (T₁ j) (C₁ j) μ) (hT₁ : ∀ j, HasLaw (T₁ j) P₁ μ) (hC₁ : ∀ j, HasLaw (C₁ j) Q₁ μ)
    (hpos₀ : 0 < P₀.real (posObsSet P₀ Q₀)) (hpos₁ : 0 < P₁.real (posObsSet P₁ Q₁)) {K : ℝ → ℝ →
    ℝ} (hK_char : IsCharacteristicKernel K) (hK_cont : Continuous (Function.uncurry K)) {B : ℝ}
    (hK_bdd : ∀ x y, |K x y| ≤ B) (halt : censoredCondMeasure P₀ Q₀ ≠ censoredCondMeasure P₁ Q₁)
    {c : ℕ × ℕ → ℝ} (hc : ∃ M : ℝ, ∀ p, c p ≤ M) : Tendsto (fun p : ℕ × ℕ ↦ μ.real {ω | c p <
    scaledCensoredMmdStat K (fun i : Fin p.1 ↦ censoredTime (T₀ i) (C₀ i) ω) (fun i ↦
    eventIndicator (T₀ i) (C₀ i) ω) (fun j : Fin p.2 ↦ censoredTime (T₁ j) (C₁ j) ω) (fun j ↦
    eventIndicator (T₁ j) (C₁ j) ω)}) (atTop ×ˢ atTop) (𝓝 1) := by
  have := hasLaw_prob (hT₀ 0); have := hasLaw_prob (hT₁ 0)
  have hΔ_nn := normalizedCensoredMmd_nonneg (isCharacteristicKernel_iff.mp hK_char).1 hK_cont
    (fun x ↦ (le_abs_self (K x x)).trans (hK_bdd x x)) hpos₀ hpos₁
  have hΔ_ne := mt (normalizedCensoredMmd_eq_zero_iff hK_char hpos₀ hpos₁).mp halt
  simp_rw [scaledCensoredMmdStat_def]; exact tendsto_measureReal_scaled_gt_eq_one (fun _ ↦
    aemeasurable_obsTuple_comp (fun i ↦ (hT₀ i).aemeasurable) (fun i ↦ (hC₀ i).aemeasurable) (fun
    j ↦ (hT₁ j).aemeasurable) (fun j ↦ (hC₁ j).aemeasurable) (measurable_censoredMmdUStat_tuple
    hK_cont.measurable)) (tendstoInMeasure_censoredMmdUStat_of_bounded hIndep₀ hTC₀ hT₀ hC₀
    hIndep₁ hTC₁ hT₁ hC₁ hpos₀ hpos₁ hK_cont hK_bdd) (lt_of_le_of_ne hΔ_nn (Ne.symm hΔ_ne)) hc
/-- Fixed-threshold corollary of `tendsto_measureReal_scaledCensoredMmdStat_gt_eq_one`. -/
theorem tendsto_measureReal_scaledCensoredMmdStat_const_gt_eq_one (hIndep₀ : iIndepFun (fun i ω ↦
    (T₀ i ω, C₀ i ω)) μ) (hTC₀ : ∀ i, IndepFun (T₀ i) (C₀ i) μ) (hT₀ : ∀ i, HasLaw (T₀ i) P₀ μ)
    (hC₀ : ∀ i, HasLaw (C₀ i) Q₀ μ) (hIndep₁ : iIndepFun (fun j ω ↦ (T₁ j ω, C₁ j ω)) μ) (hTC₁ :
    ∀ j, IndepFun (T₁ j) (C₁ j) μ) (hT₁ : ∀ j, HasLaw (T₁ j) P₁ μ) (hC₁ : ∀ j, HasLaw (C₁ j) Q₁
    μ) (hpos₀ : 0 < P₀.real (posObsSet P₀ Q₀)) (hpos₁ : 0 < P₁.real (posObsSet P₁ Q₁)) {K : ℝ → ℝ
    → ℝ} (hK_char : IsCharacteristicKernel K) (hK_cont : Continuous (Function.uncurry K)) {B : ℝ}
    (hK_bdd : ∀ x y, |K x y| ≤ B) (halt : censoredCondMeasure P₀ Q₀ ≠ censoredCondMeasure P₁ Q₁)
    (c : ℝ) : Tendsto (fun p : ℕ × ℕ ↦ μ.real {ω | c < scaledCensoredMmdStat K (fun i : Fin p.1 ↦
    censoredTime (T₀ i) (C₀ i) ω) (fun i ↦ eventIndicator (T₀ i) (C₀ i) ω) (fun j : Fin p.2 ↦
    censoredTime (T₁ j) (C₁ j) ω) (fun j ↦ eventIndicator (T₁ j) (C₁ j) ω)}) (atTop ×ˢ atTop) (𝓝
    1) :=
  tendsto_measureReal_scaledCensoredMmdStat_gt_eq_one hIndep₀ hTC₀ hT₀ hC₀ hIndep₁ hTC₁ hT₁ hC₁
    hpos₀ hpos₁ hK_char hK_cont hK_bdd halt ⟨c, fun _ ↦ le_rfl⟩
/-- Full-alternative power consistency of `scaledCensoredEnergyStat` under support containment. -/
theorem tendsto_measureReal_scaledCensoredEnergyStat_gt_eq_one_of_compl_null (hIndep₀ : iIndepFun
    (fun i ω ↦ (T₀ i ω, C₀ i ω)) μ) (hTC₀ : ∀ i, IndepFun (T₀ i) (C₀ i) μ) (hT₀ : ∀ i, HasLaw (T₀
    i) P₀ μ) (hC₀ : ∀ i, HasLaw (C₀ i) Q₀ μ) (hIndep₁ : iIndepFun (fun j ω ↦ (T₁ j ω, C₁ j ω)) μ)
    (hTC₁ : ∀ j, IndepFun (T₁ j) (C₁ j) μ) (hT₁ : ∀ j, HasLaw (T₁ j) P₁ μ) (hC₁ : ∀ j, HasLaw (C₁
    j) Q₁ μ) (hnull₀ : P₀ (posObsSet P₀ Q₀)ᶜ = 0) (hnull₁ : P₁ (posObsSet P₁ Q₁)ᶜ = 0) {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) (hP₀ : Integrable (fun x : ℝ ↦ |x| ^ α) P₀) (hP₁ : Integrable
    (fun y : ℝ ↦ |y| ^ α) P₁) (hne : P₀ ≠ P₁) {c : ℕ × ℕ → ℝ} (hc : ∃ M : ℝ, ∀ p, c p ≤ M) :
    Tendsto (fun p : ℕ × ℕ ↦ μ.real {ω | c p < scaledCensoredEnergyStat α (fun i : Fin p.1 ↦
    censoredTime (T₀ i) (C₀ i) ω) (fun i ↦ eventIndicator (T₀ i) (C₀ i) ω) (fun j : Fin p.2 ↦
    censoredTime (T₁ j) (C₁ j) ω) (fun j ↦ eventIndicator (T₁ j) (C₁ j) ω)}) (atTop ×ˢ atTop) (𝓝
    1) := by
  have := hasLaw_prob (hT₀ 0); have := hasLaw_prob (hT₁ 0)
  exact tendsto_measureReal_scaledCensoredEnergyStat_gt_eq_one hIndep₀ hTC₀ hT₀ hC₀ hIndep₁ hTC₁
    hT₁ hC₁ ((censoredCondMeasure_eq_self_of_compl_null hnull₀).1.symm ▸ one_pos)
    ((censoredCondMeasure_eq_self_of_compl_null hnull₁).1.symm ▸ one_pos) hα0 hα2
    (integrable_rpow_abs_censoredLimitMeasure_of_integrable hP₀)
    (integrable_rpow_abs_censoredLimitMeasure_of_integrable hP₁) (mt
    (censoredCondMeasure_eq_iff_of_compl_null hnull₀ hnull₁).mp hne) hc
/-- Full-alternative power consistency of `scaledCensoredMmdStat` under support containment. -/
theorem tendsto_measureReal_scaledCensoredMmdStat_gt_eq_one_of_compl_null (hIndep₀ : iIndepFun
    (fun i ω ↦ (T₀ i ω, C₀ i ω)) μ) (hTC₀ : ∀ i, IndepFun (T₀ i) (C₀ i) μ) (hT₀ : ∀ i, HasLaw (T₀
    i) P₀ μ) (hC₀ : ∀ i, HasLaw (C₀ i) Q₀ μ) (hIndep₁ : iIndepFun (fun j ω ↦ (T₁ j ω, C₁ j ω)) μ)
    (hTC₁ : ∀ j, IndepFun (T₁ j) (C₁ j) μ) (hT₁ : ∀ j, HasLaw (T₁ j) P₁ μ) (hC₁ : ∀ j, HasLaw (C₁
    j) Q₁ μ) (hnull₀ : P₀ (posObsSet P₀ Q₀)ᶜ = 0) (hnull₁ : P₁ (posObsSet P₁ Q₁)ᶜ = 0) {K : ℝ → ℝ
    → ℝ} (hK_char : IsCharacteristicKernel K) (hK_cont : Continuous (Function.uncurry K)) {B : ℝ}
    (hK_bdd : ∀ x y, |K x y| ≤ B) (hne : P₀ ≠ P₁) {c : ℕ × ℕ → ℝ} (hc : ∃ M : ℝ, ∀ p, c p ≤ M) :
    Tendsto (fun p : ℕ × ℕ ↦ μ.real {ω | c p < scaledCensoredMmdStat K (fun i : Fin p.1 ↦
    censoredTime (T₀ i) (C₀ i) ω) (fun i ↦ eventIndicator (T₀ i) (C₀ i) ω) (fun j : Fin p.2 ↦
    censoredTime (T₁ j) (C₁ j) ω) (fun j ↦ eventIndicator (T₁ j) (C₁ j) ω)}) (atTop ×ˢ atTop) (𝓝
    1) := by
  have := hasLaw_prob (hT₀ 0); have := hasLaw_prob (hT₁ 0)
  exact tendsto_measureReal_scaledCensoredMmdStat_gt_eq_one hIndep₀ hTC₀ hT₀ hC₀ hIndep₁ hTC₁ hT₁
    hC₁ ((censoredCondMeasure_eq_self_of_compl_null hnull₀).1.symm ▸ one_pos)
    ((censoredCondMeasure_eq_self_of_compl_null hnull₁).1.symm ▸ one_pos) hK_char hK_cont hK_bdd
    (mt (censoredCondMeasure_eq_iff_of_compl_null hnull₀ hnull₁).mp hne) hc
/-- Full-alternative power consistency of `scaledCensoredEnergyStat` for unbounded endpoints. -/
theorem tendsto_measureReal_scaledCensoredEnergyStat_gt_eq_one_of_endpoint_eq_top (hIndep₀ :
    iIndepFun (fun i ω ↦ (T₀ i ω, C₀ i ω)) μ) (hTC₀ : ∀ i, IndepFun (T₀ i) (C₀ i) μ) (hT₀ : ∀ i,
    HasLaw (T₀ i) P₀ μ) (hC₀ : ∀ i, HasLaw (C₀ i) Q₀ μ) (hIndep₁ : iIndepFun (fun j ω ↦ (T₁ j ω,
    C₁ j ω)) μ) (hTC₁ : ∀ j, IndepFun (T₁ j) (C₁ j) μ) (hT₁ : ∀ j, HasLaw (T₁ j) P₁ μ) (hC₁ : ∀
    j, HasLaw (C₁ j) Q₁ μ) (hτ₀ : censoredEndpoint P₀ Q₀ = ⊤) (hτ₁ : censoredEndpoint P₁ Q₁ = ⊤)
    {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hP₀ : Integrable (fun x : ℝ ↦ |x| ^ α) P₀) (hP₁ :
    Integrable (fun y : ℝ ↦ |y| ^ α) P₁) (hne : P₀ ≠ P₁) {c : ℕ × ℕ → ℝ} (hc : ∃ M : ℝ, ∀ p, c p
    ≤ M) : Tendsto (fun p : ℕ × ℕ ↦ μ.real {ω | c p < scaledCensoredEnergyStat α (fun i : Fin p.1
    ↦ censoredTime (T₀ i) (C₀ i) ω) (fun i ↦ eventIndicator (T₀ i) (C₀ i) ω) (fun j : Fin p.2 ↦
    censoredTime (T₁ j) (C₁ j) ω) (fun j ↦ eventIndicator (T₁ j) (C₁ j) ω)}) (atTop ×ˢ atTop) (𝓝
    1) := by
  have := hasLaw_prob (hT₀ 0); have := hasLaw_prob (hC₀ 0)
  have := hasLaw_prob (hT₁ 0); have := hasLaw_prob (hC₁ 0)
  exact tendsto_measureReal_scaledCensoredEnergyStat_gt_eq_one_of_compl_null hIndep₀ hTC₀ hT₀ hC₀
    hIndep₁ hTC₁ hT₁ hC₁ (by simp [(censoredCondMeasure_eq_self_of_endpoint_eq_top hτ₀).1])
    (by simp [(censoredCondMeasure_eq_self_of_endpoint_eq_top hτ₁).1]) hα0 hα2 hP₀ hP₁ hne hc
/-- Full-alternative power consistency of `scaledCensoredMmdStat` for unbounded endpoints. -/
theorem tendsto_measureReal_scaledCensoredMmdStat_gt_eq_one_of_endpoint_eq_top (hIndep₀ :
    iIndepFun (fun i ω ↦ (T₀ i ω, C₀ i ω)) μ) (hTC₀ : ∀ i, IndepFun (T₀ i) (C₀ i) μ) (hT₀ : ∀ i,
    HasLaw (T₀ i) P₀ μ) (hC₀ : ∀ i, HasLaw (C₀ i) Q₀ μ) (hIndep₁ : iIndepFun (fun j ω ↦ (T₁ j ω,
    C₁ j ω)) μ) (hTC₁ : ∀ j, IndepFun (T₁ j) (C₁ j) μ) (hT₁ : ∀ j, HasLaw (T₁ j) P₁ μ) (hC₁ : ∀
    j, HasLaw (C₁ j) Q₁ μ) (hτ₀ : censoredEndpoint P₀ Q₀ = ⊤) (hτ₁ : censoredEndpoint P₁ Q₁ = ⊤)
    {K : ℝ → ℝ → ℝ} (hK_char : IsCharacteristicKernel K) (hK_cont : Continuous (Function.uncurry
    K)) {B : ℝ} (hK_bdd : ∀ x y, |K x y| ≤ B) (hne : P₀ ≠ P₁) {c : ℕ × ℕ → ℝ} (hc : ∃ M : ℝ, ∀ p,
    c p ≤ M) : Tendsto (fun p : ℕ × ℕ ↦ μ.real {ω | c p < scaledCensoredMmdStat K (fun i : Fin
    p.1 ↦ censoredTime (T₀ i) (C₀ i) ω) (fun i ↦ eventIndicator (T₀ i) (C₀ i) ω) (fun j : Fin p.2
    ↦ censoredTime (T₁ j) (C₁ j) ω) (fun j ↦ eventIndicator (T₁ j) (C₁ j) ω)}) (atTop ×ˢ atTop)
    (𝓝 1) := by
  have := hasLaw_prob (hT₀ 0); have := hasLaw_prob (hC₀ 0)
  have := hasLaw_prob (hT₁ 0); have := hasLaw_prob (hC₁ 0)
  exact tendsto_measureReal_scaledCensoredMmdStat_gt_eq_one_of_compl_null hIndep₀ hTC₀ hT₀ hC₀
    hIndep₁ hTC₁ hT₁ hC₁ (by simp [(censoredCondMeasure_eq_self_of_endpoint_eq_top hτ₀).1])
    (by simp [(censoredCondMeasure_eq_self_of_endpoint_eq_top hτ₁).1])
    hK_char hK_cont hK_bdd hne hc
end OmnibusPowerConsistency
/-! ### 3. Standing-Assumption-Compliant Bounded-Censoring Counterexamples -/
section BoundedCensoringCounterexamples
private lemma uniformMeasure_eq_zero_of_disjoint {a b : ℝ} {S : Set ℝ}
    (h : ∀ x, x ∈ S → x ∈ Set.Ioc a b → False) : uniformMeasure a b S = 0 := by
  rw [uniformMeasure_apply, Set.eq_empty_iff_forall_notMem.mpr
    (fun x (hx : x ∈ S ∩ Set.Ioc a b) ↦ h x hx.1 hx.2), measure_empty, mul_zero]
private lemma posObsSet_and_censoredEndpoint_uniformMeasure (P : Measure ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hP : ∀ x < τ, 0 < survivalFun P x) :
    posObsSet P (uniformMeasure 0 τ) = Set.Iio τ ∧
      censoredEndpoint P (uniformMeasure 0 τ) = (τ : EReal) := by
  have hp : posObsSet P (uniformMeasure 0 τ) = Set.Iio τ :=
    (posObsSet_def P _).trans (posJointSurvival_uniformMeasure_eq_Iio hτ hP)
  refine ⟨hp, le_antisymm ?_ ?_⟩ <;> rw [censoredEndpoint_def]
  · exact sInf_le ⟨τ, notMem_posObsSet_iff.mp (by rw [hp]; simp), rfl⟩
  · refine le_sInf ?_; rintro _ ⟨z, hz, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (le_of_not_gt fun hlt ↦
      (notMem_posObsSet_iff.mpr hz) (by rw [hp]; exact hlt))
private noncomputable def mixUnif01 (w a b : ℝ) : Measure ℝ :=
  ENNReal.ofReal w • uniformMeasure 0 1 + ENNReal.ofReal (1 - w) • uniformMeasure a b
private lemma mixUnif01_props (w a b : ℝ) (hw0 : 0 < w) (hw1 : w < 1) (ha : 1 ≤ a) (hab : a < b)
    : IsProbabilityMeasure (mixUnif01 w a b) ∧ NullSingletonClass (mixUnif01 w a b) ∧
    mixUnif01 w a b (Set.Iic 0) = 0 ∧
    (∀ α : ℝ, 0 ≤ α → Integrable (fun x : ℝ ↦ |x| ^ α) (mixUnif01 w a b)) ∧
    censoredEndpoint (mixUnif01 w a b) (uniformMeasure 0 1) = (1 : EReal) ∧
    censoredCondMeasure (mixUnif01 w a b) (uniformMeasure 0 1) = uniformMeasure 0 1 := by
  have := isProbabilityMeasure_uniformMeasure zero_lt_one
  have := isProbabilityMeasure_uniformMeasure hab
  have := nullSingletonClass_uniformMeasure 0 1; have := nullSingletonClass_uniformMeasure a b
  have hprob : IsProbabilityMeasure (mixUnif01 w a b) := ⟨by
    simp only [mixUnif01, FunLike.coe_add, Pi.add_apply, smul_apply, smul_eq_mul, measure_univ,
      mul_one, ← ENNReal.ofReal_add hw0.le (sub_nonneg.mpr hw1.le)]; norm_num⟩
  have hatom : NullSingletonClass (mixUnif01 w a b) := ⟨fun x ↦ by
    simp only [mixUnif01, FunLike.coe_add, Pi.add_apply, smul_apply, smul_eq_mul,
      measure_singleton, mul_zero, add_zero]⟩
  have hIic0_ab := uniformMeasure_eq_zero_of_disjoint (a := a) (b := b) (S := Set.Iic 0)
    fun _ hx0 hxa ↦ by linarith [Set.mem_Iic.mp hx0, hxa.1]
  have hIic0 : mixUnif01 w a b (Set.Iic 0) = 0 := by
    simp only [mixUnif01, FunLike.coe_add, Pi.add_apply, smul_apply, smul_eq_mul,
      uniformMeasure_zero_Iic_zero 1, hIic0_ab, mul_zero, add_zero]
  have hae_bdd : ∀ᵐ x ∂(mixUnif01 w a b), x ∈ Set.Ioc (0 : ℝ) b := by
    rw [ae_iff]; have hc01 : uniformMeasure 0 1 {x | x ∉ Set.Ioc 0 b} = 0 :=
      measure_mono_null (Set.compl_subset_compl.mpr (Set.Ioc_subset_Ioc_right (ha.trans hab.le)))
        (ae_iff.mp (ae_mem_Ioc_uniformMeasure (a := 0) (b := 1)))
    have hcab : uniformMeasure a b {x | x ∉ Set.Ioc 0 b} = 0 :=
      measure_mono_null (Set.compl_subset_compl.mpr (Set.Ioc_subset_Ioc_left
        (zero_le_one.trans ha))) (ae_iff.mp (ae_mem_Ioc_uniformMeasure (a := a) (b := b)))
    simp only [mixUnif01, FunLike.coe_add, Pi.add_apply, smul_apply, smul_eq_mul, hc01, hcab,
      mul_zero, add_zero]
  have hint : ∀ α : ℝ, 0 ≤ α → Integrable (fun x : ℝ ↦ |x| ^ α) (mixUnif01 w a b) := fun α hα ↦ by
    refine Integrable.of_bound ((Real.continuous_rpow_const hα).comp
      continuous_abs).aestronglyMeasurable (b ^ α) ?_
    filter_upwards [hae_bdd] with x hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg x) α), abs_of_pos hx.1]
    exact Real.rpow_le_rpow hx.1.le hx.2 hα
  have hsurv_pos : ∀ x < 1, 0 < survivalFun (mixUnif01 w a b) x := fun x hx1 ↦ by
    rw [survivalFun_eq_measureReal_Ioi]
    have hs := (survivalFun_uniformMeasure_pos_iff zero_lt_one (x := x)).mpr hx1
    rw [survivalFun_eq_measureReal_Ioi] at hs
    have hU_pos : 0 < uniformMeasure 0 1 (Set.Ioi x) :=
      pos_iff_ne_zero.mpr fun h0 ↦ hs.ne' (by rw [measureReal_def, h0, ENNReal.toReal_zero])
    have hM_pos : 0 < mixUnif01 w a b (Set.Ioi x) :=
      (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hw0).ne' hU_pos.ne').trans_le (by
        simp only [mixUnif01, FunLike.coe_add, Pi.add_apply, smul_apply, smul_eq_mul]
        exact le_self_add)
    exact ENNReal.toReal_pos hM_pos.ne' (measure_ne_top _ _)
  obtain ⟨hpos_eq, hend⟩ := posObsSet_and_censoredEndpoint_uniformMeasure (mixUnif01 w a b)
    zero_lt_one hsurv_pos
  have hres_ab : (uniformMeasure a b).restrict (Set.Iio 1) = 0 :=
    Measure.restrict_eq_zero.mpr (uniformMeasure_eq_zero_of_disjoint
      fun _ hx1 hxa ↦ by linarith [Set.mem_Iio.mp hx1, hxa.1])
  have hres_01 : (uniformMeasure 0 1).restrict (Set.Iio 1) = uniformMeasure 0 1 := by
    rw [uniformMeasure_zero_one_eq_restrict_Ioo, Measure.restrict_restrict measurableSet_Iio,
      Set.inter_eq_right.mpr fun x (hx : x ∈ Set.Ioo (0 : ℝ) 1) ↦ hx.2]
  have hres_M : (mixUnif01 w a b).restrict (Set.Iio 1) =
      ENNReal.ofReal w • uniformMeasure 0 1 := by
    simp only [mixUnif01, Measure.restrict_add, Measure.restrict_smul, hres_01, hres_ab,
      smul_zero, add_zero]
  have hMIio1 : mixUnif01 w a b (Set.Iio 1) = ENNReal.ofReal w := by
    simpa [Measure.restrict_apply_univ] using congrArg (fun ν : Measure ℝ ↦ ν Set.univ) hres_M
  have hcond : censoredCondMeasure (mixUnif01 w a b) (uniformMeasure 0 1) =
      uniformMeasure 0 1 := by
    rw [censoredCondMeasure_def, hpos_eq, ProbabilityTheory.cond, hMIio1, hres_M, smul_smul,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hw0).ne' ENNReal.ofReal_ne_top, one_smul]
  exact ⟨hprob, hatom, hIic0, hint, by simpa using hend, hcond⟩
private lemma map_censoredObs_uniform_above_one {a b : ℝ} (ha : 1 ≤ a) (hab : a < b) :
    ((uniformMeasure a b).prod (uniformMeasure 0 1)).map (censoredObs Prod.fst Prod.snd) =
      (uniformMeasure 0 1).map (fun c : ℝ ↦ (c, false)) := by
  have := isProbabilityMeasure_uniformMeasure zero_lt_one
  have := isProbabilityMeasure_uniformMeasure hab
  have hae_ab : uniformMeasure a b (Set.Ioc a b)ᶜ = 0 :=
    ae_iff.mp (ae_mem_Ioc_uniformMeasure (a := a) (b := b))
  have hae_01 : uniformMeasure 0 1 (Set.Ioc 0 1)ᶜ = 0 :=
    ae_iff.mp (ae_mem_Ioc_uniformMeasure (a := 0) (b := 1))
  have hae_prod : ∀ᵐ q : ℝ × ℝ ∂((uniformMeasure a b).prod (uniformMeasure 0 1)),
      q.1 ∈ Set.Ioc a b ∧ q.2 ∈ Set.Ioc (0 : ℝ) 1 := by
    rw [ae_iff]; refine measure_mono_null
      (t := ((Set.Ioc a b)ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ (Set.Ioc 0 1)ᶜ))
      (fun q hq ↦ by rcases not_and_or.mp hq with h1 | h2 <;>
        [exact Or.inl ⟨h1, trivial⟩; exact Or.inr ⟨trivial, h2⟩]) (measure_union_null ?_ ?_)
    · rw [Measure.prod_prod, hae_ab, zero_mul]
    · rw [Measure.prod_prod, hae_01, mul_zero]
  have hcongr : censoredObs (Prod.fst : ℝ × ℝ → ℝ) Prod.snd =ᵐ[(uniformMeasure a b).prod
      (uniformMeasure 0 1)] ((fun c : ℝ ↦ (c, false)) ∘ Prod.snd) := by
    filter_upwards [hae_prod] with q ⟨hq1, hq2⟩; have hgt := hq2.2.trans_lt (ha.trans_lt hq1.1)
    simp [censoredObs_apply, min_eq_right hgt.le, not_le.mpr hgt]
  have hm_pair : Measurable (fun c : ℝ ↦ (c, false)) := measurable_id.prodMk measurable_const
  rw [Measure.map_congr hcongr, ← Measure.map_map hm_pair measurable_snd,
    measurePreserving_snd.map_eq]
private lemma map_censoredObs_mixUnif01 {w a b : ℝ} (ha : 1 ≤ a) (hab : a < b) :
    ((mixUnif01 w a b).prod (uniformMeasure 0 1)).map (censoredObs Prod.fst Prod.snd) =
      ENNReal.ofReal w • ((uniformMeasure 0 1).prod (uniformMeasure 0 1)).map
        (censoredObs Prod.fst Prod.snd) + ENNReal.ofReal (1 - w) •
        (uniformMeasure 0 1).map (fun c : ℝ ↦ (c, false)) := by
  have := isProbabilityMeasure_uniformMeasure zero_lt_one
  have := isProbabilityMeasure_uniformMeasure hab
  have hm := measurable_censoredObs (measurable_fst : Measurable (Prod.fst : ℝ × ℝ → ℝ))
    measurable_snd
  have : IsFiniteMeasure (ENNReal.ofReal (1 - w) • uniformMeasure a b) := ⟨by simp⟩
  rw [mixUnif01, Measure.add_prod, Measure.prod_smul_left, Measure.prod_smul_left,
    Measure.map_add _ _ hm, Measure.map_smul _ hm.aemeasurable,
    Measure.map_smul _ hm.aemeasurable, map_censoredObs_uniform_above_one ha hab]
/-- **Bounded-Censoring Non-Identifiability Counterexample**: under $Q = \mathrm{Uniform}(0, 1)$,
distinct atomless positive-support laws $P_0 \ne P_1$ with common endpoint $1$ can induce the
exact same censored observation law, vanishing normalized discrepancies, and identical null and
alternative two-sample test distributions at all sample sizes. -/
theorem exists_boundedEndpoint_same_censoredObs_law_ne :
    let Q := uniformMeasure 0 1
    ∃ P₀ P₁ : Measure ℝ, IsProbabilityMeasure P₀ ∧ IsProbabilityMeasure P₁ ∧
    NullSingletonClass P₀ ∧ NullSingletonClass P₁ ∧ P₀ (Set.Iic 0) = 0 ∧ P₁ (Set.Iic 0) = 0 ∧
    (∀ α : ℝ, 0 ≤ α → Integrable (fun x : ℝ ↦ |x| ^ α) P₀ ∧ Integrable (fun y : ℝ ↦ |y| ^ α) P₁) ∧
    censoredEndpoint P₀ Q = (1 : EReal) ∧ censoredEndpoint P₁ Q = (1 : EReal) ∧ P₀ ≠ P₁ ∧
    (P₀.prod Q).map (censoredObs Prod.fst Prod.snd) =
      (P₁.prod Q).map (censoredObs Prod.fst Prod.snd) ∧
    (∀ α : ℝ, normalizedCensoredEnergy α P₀ Q P₁ Q = 0) ∧
    (∀ K : ℝ → ℝ → ℝ, normalizedCensoredMmd K P₀ Q P₁ Q = 0) ∧
    ∀ (n₀ n₁ : ℕ) (φ : (Fin n₀ → ℝ × Bool) → (Fin n₁ → ℝ × Bool) → ℝ),
      ((Measure.pi fun _ : Fin n₀ ↦ (P₀.prod Q).map (censoredObs Prod.fst Prod.snd)).prod
        (Measure.pi fun _ : Fin n₁ ↦ (P₁.prod Q).map (censoredObs Prod.fst Prod.snd))).map
          (Function.uncurry φ) =
      ((Measure.pi fun _ : Fin n₀ ↦ (P₀.prod Q).map (censoredObs Prod.fst Prod.snd)).prod
        (Measure.pi fun _ : Fin n₁ ↦ (P₀.prod Q).map (censoredObs Prod.fst Prod.snd))).map
          (Function.uncurry φ) := by
  intro Q; let P₀ := mixUnif01 (1 / 2) 1 2; let P₁ := mixUnif01 (1 / 2) 2 3
  obtain ⟨hP₀_p, hP₀_a, hP₀_0, hP₀_i, hP₀_e, hP₀_c⟩ :=
    mixUnif01_props (1 / 2) 1 2 (by norm_num) (by norm_num) le_rfl (by norm_num)
  obtain ⟨hP₁_p, hP₁_a, hP₁_0, hP₁_i, hP₁_e, hP₁_c⟩ :=
    mixUnif01_props (1 / 2) 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hne : P₀ ≠ P₁ := fun heq ↦ by
    have hval := congrArg (fun ν : Measure ℝ ↦ ν (Set.Ioc 1 2)) heq
    have h01 := uniformMeasure_eq_zero_of_disjoint (a := 0) (b := 1) (S := Set.Ioc 1 2)
      fun _ hx1 hx2 ↦ hx1.1.not_ge hx2.2
    have h12 : uniformMeasure 1 2 (Set.Ioc 1 2) = 1 := by
      rw [uniformMeasure_apply, Set.inter_self, Real.volume_Ioc]; norm_num
    have h23 := uniformMeasure_eq_zero_of_disjoint (a := 2) (b := 3) (S := Set.Ioc 1 2)
      fun _ hx1 hx2 ↦ hx2.1.not_ge hx1.2
    simp only [P₀, P₁, mixUnif01, FunLike.coe_add, Pi.add_apply, smul_apply, smul_eq_mul, h01,
      h12, h23, mul_zero, mul_one, zero_add] at hval
    exact (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 - 1 / 2)).ne' hval
  have hobs_eq : (P₀.prod Q).map (censoredObs Prod.fst Prod.snd) =
      (P₁.prod Q).map (censoredObs Prod.fst Prod.snd) := by
    dsimp only [P₀, P₁, Q]; rw [map_censoredObs_mixUnif01 le_rfl (by norm_num),
      map_censoredObs_mixUnif01 (by norm_num) (by norm_num)]
  exact ⟨P₀, P₁, hP₀_p, hP₁_p, hP₀_a, hP₁_a, hP₀_0, hP₁_0, fun α hα ↦ ⟨hP₀_i α hα, hP₁_i α hα⟩,
    hP₀_e, hP₁_e, hne, hobs_eq,
    fun α ↦ by rw [normalizedCensoredEnergy_def, hP₀_c, hP₁_c, realAlphaEnergyDist_self],
    fun K ↦ by rw [normalizedCensoredMmd_def, hP₀_c, hP₁_c, mmdSq_self],
    fun n₀ n₁ φ ↦ by rw [hobs_eq]⟩
/-- **Bounded-Censoring CDF-vs-Conditional-Law Counterexample**: under $\mathrm{Uniform}(0, 1)$,
atomless positive-support laws $P_0, P_2$ with common endpoint $1$ can satisfy $P_0(1/2) = 1/4
\ne 1/8 = P_2(1/2)$ while sharing conditional law $\mathrm{Uniform}(0, 1)$ on $(-\infty, 1)$ and
zero normalized discrepancies. -/
theorem exists_boundedEndpoint_cdf_ne_on_Icc_and_normalizedCensored_eq_zero :
    let Q := uniformMeasure 0 1
    ∃ P₀ P₂ : Measure ℝ, IsProbabilityMeasure P₀ ∧ IsProbabilityMeasure P₂ ∧
    NullSingletonClass P₀ ∧ NullSingletonClass P₂ ∧ P₀ (Set.Iic 0) = 0 ∧ P₂ (Set.Iic 0) = 0 ∧
    censoredEndpoint P₀ Q = (1 : EReal) ∧ censoredEndpoint P₂ Q = (1 : EReal) ∧
    (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧ cdf P₀ (1 / 2) = 1 / 4 ∧ cdf P₂ (1 / 2) = 1 / 8 ∧
    cdf P₀ (1 / 2) ≠ cdf P₂ (1 / 2) ∧ censoredCondMeasure P₀ Q = Q ∧
    censoredCondMeasure P₂ Q = Q ∧ (∀ α : ℝ, normalizedCensoredEnergy α P₀ Q P₂ Q = 0) ∧
    ∀ K : ℝ → ℝ → ℝ, normalizedCensoredMmd K P₀ Q P₂ Q = 0 := by
  intro Q; let P₀ := mixUnif01 (1 / 2) 1 2; let P₂ := mixUnif01 (1 / 4) 1 2
  obtain ⟨hP₀_p, hP₀_a, hP₀_0, _, hP₀_e, hP₀_c⟩ :=
    mixUnif01_props (1 / 2) 1 2 (by norm_num) (by norm_num) le_rfl (by norm_num)
  obtain ⟨hP₂_p, hP₂_a, hP₂_0, _, hP₂_e, hP₂_c⟩ :=
    mixUnif01_props (1 / 4) 1 2 (by norm_num) (by norm_num) le_rfl (by norm_num)
  have hU12_half := uniformMeasure_eq_zero_of_disjoint (a := 1) (b := 2) (S := Set.Iic (1 / 2))
    fun _ hx1 hx2 ↦ by linarith [Set.mem_Iic.mp hx1, hx2.1]
  have hQ_half : uniformMeasure 0 1 (Set.Iic (1 / 2)) = ENNReal.ofReal (1 / 2) := by
    rw [uniformMeasure_apply]
    have heq : Set.Iic (1 / 2 : ℝ) ∩ Set.Ioc 0 1 = Set.Ioc 0 (1 / 2) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
      exact ⟨fun ⟨h1, h0, _⟩ ↦ ⟨h0, h1⟩, fun ⟨h0, h1⟩ ↦ ⟨h1, h0, by linarith⟩⟩
    rw [heq, Real.volume_Ioc]; norm_num
  have hcdf : ∀ {w : ℝ}, 0 ≤ w → [IsProbabilityMeasure (mixUnif01 w 1 2)] →
      cdf (mixUnif01 w 1 2) (1 / 2) = w / 2 := fun {w} hw _ ↦ by
    rw [cdf_eq_real, measureReal_def]; simp only [mixUnif01, FunLike.coe_add, Pi.add_apply,
      smul_apply, smul_eq_mul, hQ_half, hU12_half, mul_zero, add_zero, ← ENNReal.ofReal_mul hw,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ w * (1 / 2))]; ring
  have hc0 : cdf P₀ (1 / 2) = 1 / 4 := by
    have := hP₀_p; rw [hcdf (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num
  have hc2 : cdf P₂ (1 / 2) = 1 / 8 := by
    have := hP₂_p; rw [hcdf (by norm_num : (0 : ℝ) ≤ 1 / 4)]; norm_num
  exact ⟨P₀, P₂, hP₀_p, hP₂_p, hP₀_a, hP₂_a, hP₀_0, hP₂_0, hP₀_e, hP₂_e,
    ⟨by norm_num, by norm_num⟩, hc0, hc2, by rw [hc0, hc2]; norm_num, hP₀_c, hP₂_c,
    fun α ↦ by rw [normalizedCensoredEnergy_def, hP₀_c, hP₂_c, realAlphaEnergyDist_self],
    fun K ↦ by rw [normalizedCensoredMmd_def, hP₀_c, hP₂_c, mmdSq_self]⟩
end BoundedCensoringCounterexamples
/-! ### 4. Joint Intended-Domain Inhabitation & Clinical Benchmark Consistency Witnesses -/
section IntendedDomainWitnesses
private lemma iIndep_and_hasLaw_infinitePi {ι α : Type*} [MeasurableSpace α] (fam : ι → Measure α)
    [∀ s, IsProbabilityMeasure (fam s)] {P Q : Measure ℝ} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {emb : ℕ → ι} (hemb : Injective emb) {g : α → ℝ × ℝ}
    (hg : ∀ k, MeasurePreserving g (fam (emb k)) (P.prod Q)) :
    iIndepFun (fun k (ω : ι → α) ↦ g (ω (emb k))) (Measure.infinitePi fam) ∧
    (∀ k, IndepFun (fun ω : ι → α ↦ (g (ω (emb k))).1) (fun ω ↦ (g (ω (emb k))).2)
      (Measure.infinitePi fam)) ∧
    (∀ k, HasLaw (fun ω : ι → α ↦ (g (ω (emb k))).1) P (Measure.infinitePi fam)) ∧
    ∀ k, HasLaw (fun ω : ι → α ↦ (g (ω (emb k))).2) Q (Measure.infinitePi fam) := by
  have hmp : ∀ k, MeasurePreserving (fun ω : ι → α ↦ g (ω (emb k)))
      (Measure.infinitePi fam) (P.prod Q) := fun k ↦
    (hg k).comp ⟨measurable_pi_apply _, Measure.infinitePi_map_eval (μ := fam) (emb k)⟩
  have hl1 := fun k ↦ (measurePreserving_fst.comp (hmp k)).hasLaw
  have hl2 := fun k ↦ (measurePreserving_snd.comp (hmp k)).hasLaw
  have hind : iIndepFun (fun k (ω : ι → α) ↦ ω (emb k)) (Measure.infinitePi fam) := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun k ↦ measurable_pi_apply (emb k))]
    simp_rw [Measure.infinitePi_map_eval (μ := fam)]
    exact Measure.map_infinitePi_infinitePi_of_inj (P := fam) hemb
  exact ⟨hind.comp (fun _ ↦ g) (fun k ↦ (hg k).measurable), fun k ↦
    (indepFun_iff_hasLaw_prodMk_prod (hl1 k) (hl2 k)).mpr (hmp k).hasLaw, hl1, hl2⟩
/-- **Joint Intended-Domain Unbounded-Censoring Consistency & Null Calibration Witness** for $P_0
= \mathrm{Exp}(1)$, $P_1 = \mathrm{Exp}(2)$, and $Q = \mathrm{Exp}(1/2)$. -/
theorem intendedDomain_unbounded_expMeasure_consistency_witness :
    let P₀ : Measure ℝ := expMeasure 1
    let P₁ : Measure ℝ := expMeasure 2
    let Q : Measure ℝ := expMeasure (1 / 2)
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
    (T₀ C₀ T₁ C₁ : ℕ → Ω → ℝ), iIndepFun (fun i ω ↦ (T₀ i ω, C₀ i ω)) μ ∧
    (∀ i, IndepFun (T₀ i) (C₀ i) μ) ∧ (∀ i, HasLaw (T₀ i) P₀ μ) ∧ (∀ i, HasLaw (C₀ i) Q μ) ∧
    iIndepFun (fun j ω ↦ (T₁ j ω, C₁ j ω)) μ ∧ (∀ j, IndepFun (T₁ j) (C₁ j) μ) ∧
    (∀ j, HasLaw (T₁ j) P₁ μ) ∧ (∀ j, HasLaw (C₁ j) Q μ) ∧ censoredEndpoint P₀ Q = ⊤ ∧
    censoredEndpoint P₁ Q = ⊤ ∧ P₀ ≠ P₁ ∧ TendstoInMeasure μ (fun p : ℕ × ℕ ↦ fun ω ↦
      censoredEnergyUStat 1 (fun i : Fin p.1 ↦ censoredTime (T₀ i) (C₀ i) ω)
        (fun i ↦ eventIndicator (T₀ i) (C₀ i) ω) (fun j : Fin p.2 ↦ censoredTime (T₁ j) (C₁ j) ω)
        (fun j ↦ eventIndicator (T₁ j) (C₁ j) ω)) (atTop ×ˢ atTop)
      (fun _ ↦ normalizedCensoredEnergy 1 P₀ Q P₁ Q) ∧
    TendstoInMeasure μ (fun p : ℕ × ℕ ↦ fun ω ↦ censoredMmdUStat (laplacianKernel 1)
      (fun i : Fin p.1 ↦ censoredTime (T₀ i) (C₀ i) ω) (fun i ↦ eventIndicator (T₀ i) (C₀ i) ω)
      (fun j : Fin p.2 ↦ censoredTime (T₁ j) (C₁ j) ω) (fun j ↦ eventIndicator (T₁ j) (C₁ j) ω))
      (atTop ×ˢ atTop) (fun _ ↦ normalizedCensoredMmd (laplacianKernel 1) P₀ Q P₁ Q) ∧
    (∀ (c : ℕ × ℕ → ℝ), (∃ M : ℝ, ∀ p, c p ≤ M) →
      Tendsto (fun p : ℕ × ℕ ↦ μ.real {ω | c p < scaledCensoredEnergyStat 1
        (fun i : Fin p.1 ↦ censoredTime (T₀ i) (C₀ i) ω) (fun i ↦ eventIndicator (T₀ i) (C₀ i) ω)
        (fun j : Fin p.2 ↦ censoredTime (T₁ j) (C₁ j) ω)
        (fun j ↦ eventIndicator (T₁ j) (C₁ j) ω)}) (atTop ×ˢ atTop) (𝓝 1) ∧
      Tendsto (fun p : ℕ × ℕ ↦ μ.real {ω | c p < scaledCensoredMmdStat (laplacianKernel 1)
        (fun i : Fin p.1 ↦ censoredTime (T₀ i) (C₀ i) ω) (fun i ↦ eventIndicator (T₀ i) (C₀ i) ω)
        (fun j : Fin p.2 ↦ censoredTime (T₁ j) (C₁ j) ω)
        (fun j ↦ eventIndicator (T₁ j) (C₁ j) ω)}) (atTop ×ˢ atTop) (𝓝 1)) ∧
    ∀ (n₀ n₁ : ℕ) {level : ℝ}, 0 ≤ level →
      μ.real {ω | twoSamplePermPValue (scaledCensoredEnergyStat 1)
        (fun i : Fin n₀ ↦ censoredTime (T₀ i) (C₀ i) ω) (fun i ↦ eventIndicator (T₀ i) (C₀ i) ω)
        (fun j : Fin n₁ ↦ censoredTime (T₀ (n₀ + j)) (C₀ (n₀ + j)) ω)
        (fun j ↦ eventIndicator (T₀ (n₀ + j)) (C₀ (n₀ + j)) ω) ≤ level} ≤ level ∧
      μ.real {ω | twoSamplePermPValue (scaledCensoredMmdStat (laplacianKernel 1))
        (fun i : Fin n₀ ↦ censoredTime (T₀ i) (C₀ i) ω) (fun i ↦ eventIndicator (T₀ i) (C₀ i) ω)
        (fun j : Fin n₁ ↦ censoredTime (T₀ (n₀ + j)) (C₀ (n₀ + j)) ω)
        (fun j ↦ eventIndicator (T₀ (n₀ + j)) (C₀ (n₀ + j)) ω) ≤ level} ≤ level := by
  intro P₀ P₁ Q; have := isProbabilityMeasure_expMeasure one_pos
  have := isProbabilityMeasure_expMeasure two_pos
  have : IsProbabilityMeasure Q := isProbabilityMeasure_expMeasure (by norm_num)
  let Ω := ℕ ⊕ ℕ → ℝ × ℝ
  let fam : ℕ ⊕ ℕ → Measure (ℝ × ℝ) := fun s ↦ Sum.elim (fun _ ↦ P₀.prod Q) (fun _ ↦ P₁.prod Q) s
  have : ∀ s, IsProbabilityMeasure (fam s) := fun s ↦ by
    cases s <;> dsimp [fam] <;> infer_instance
  let μ : Measure Ω := Measure.infinitePi fam; let T₀ : ℕ → Ω → ℝ := fun i ω ↦ (ω (Sum.inl i)).1
  let C₀ : ℕ → Ω → ℝ := fun i ω ↦ (ω (Sum.inl i)).2
  let T₁ : ℕ → Ω → ℝ := fun j ω ↦ (ω (Sum.inr j)).1
  let C₁ : ℕ → Ω → ℝ := fun j ω ↦ (ω (Sum.inr j)).2
  obtain ⟨hi₀, hTC₀, hT₀, hC₀⟩ := iIndep_and_hasLaw_infinitePi fam Sum.inl_injective (g := id)
    fun _ ↦ MeasurePreserving.id (P₀.prod Q)
  obtain ⟨hi₁, hTC₁, hT₁, hC₁⟩ := iIndep_and_hasLaw_infinitePi fam Sum.inr_injective (g := id)
    fun _ ↦ MeasurePreserving.id (P₁.prod Q)
  have hend : ∀ P : Measure ℝ, (∀ x, 0 < survivalFun P x) → censoredEndpoint P Q = ⊤ :=
    fun P hP ↦ by
      have hempty : {x : ℝ | survivalFun P x * survivalFun Q x = 0} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
          (mul_pos (hP x) (survivalFun_expMeasure_pos (by norm_num) x)).ne' hx
      rw [censoredEndpoint_def, hempty, Set.image_empty, sInf_empty]
  have hτ₀ := hend P₀ (survivalFun_expMeasure_pos one_pos)
  have hτ₁ := hend P₁ (survivalFun_expMeasure_pos two_pos)
  have hne : P₀ ≠ P₁ := expMeasure_one_ne_of_ne (by norm_num : (2 : ℝ) ≠ 1)
  have hint_exp : ∀ {r : ℝ}, 0 < r → Integrable (fun x : ℝ ↦ |x| ^ (1 : ℝ)) (expMeasure r) :=
    fun {r} hr ↦ (integrable_pow_expMeasure hr 1).norm.congr (ae_of_all _ fun _ ↦ by simp)
  have hpos₀ := (censoredCondMeasure_eq_self_of_endpoint_eq_top hτ₀).2.1.symm ▸ one_pos
  have hpos₁ := (censoredCondMeasure_eq_self_of_endpoint_eq_top hτ₁).2.1.symm ▸ one_pos
  have hlap_bdd : ∀ x y, |laplacianKernel 1 x y| ≤ 1 := fun x y ↦ (abs_of_nonneg
    (laplacianKernel_nonneg 1 x y)).trans_le (laplacianKernel_le_one zero_le_one x y)
  refine ⟨Ω, inferInstance, μ, inferInstance, T₀, C₀, T₁, C₁, hi₀, hTC₀, hT₀, hC₀, hi₁, hTC₁,
    hT₁, hC₁, hτ₀, hτ₁, hne, tendstoInMeasure_censoredEnergyUStat_of_integrable hi₀ hTC₀ hT₀ hC₀
    hi₁ hTC₁ hT₁ hC₁ hpos₀ hpos₁ one_pos (hint_exp one_pos) (hint_exp two_pos),
    tendstoInMeasure_censoredMmdUStat_of_bounded hi₀ hTC₀ hT₀ hC₀ hi₁ hTC₁ hT₁ hC₁ hpos₀ hpos₁
    (continuous_laplacianKernel 1) hlap_bdd, fun c hc ↦
    ⟨tendsto_measureReal_scaledCensoredEnergyStat_gt_eq_one_of_endpoint_eq_top hi₀ hTC₀ hT₀ hC₀
    hi₁ hTC₁ hT₁ hC₁ hτ₀ hτ₁ one_pos one_lt_two (hint_exp one_pos) (hint_exp two_pos) hne hc,
    tendsto_measureReal_scaledCensoredMmdStat_gt_eq_one_of_endpoint_eq_top hi₀ hTC₀ hT₀ hC₀ hi₁
    hTC₁ hT₁ hC₁ hτ₀ hτ₁ (isCharacteristicKernel_laplacianKernel one_pos)
    (continuous_laplacianKernel 1) hlap_bdd hne hc⟩, fun n₀ n₁ {level} hlevel ↦ ?_⟩
  have hind_null : iIndepFun (Fin.append (fun (i : Fin n₀) (ω : Ω) ↦ (T₀ i ω, C₀ i ω))
      (fun (j : Fin n₁) (ω : Ω) ↦ (T₀ (n₀ + j) ω, C₀ (n₀ + j) ω))) μ := by
    have hfeq : Fin.append (fun (i : Fin n₀) (ω : Ω) ↦ (T₀ i ω, C₀ i ω))
        (fun (j : Fin n₁) (ω : Ω) ↦ (T₀ (n₀ + j) ω, C₀ (n₀ + j) ω)) =
        fun k ω ↦ ω (Sum.inl k.1) := by
      funext k ω; rcases lt_or_ge k.1 n₀ with hk | hk
      · rw [show k = Fin.castAdd n₁ ⟨k.1, hk⟩ from rfl, Fin.append_left]; rfl
      · rw [show k = Fin.natAdd n₀ ⟨k.1 - n₀, by omega⟩ by ext; simp; omega, Fin.append_right]
        rfl
    dsimp only [μ]
    rw [hfeq, iIndepFun_iff_map_fun_eq_infinitePi_map (fun k ↦ measurable_pi_apply _)]
    simp_rw [Measure.infinitePi_map_eval (μ := fam)]
    exact Measure.map_infinitePi_infinitePi_of_inj (P := fam) fun a b h ↦ Fin.ext (Sum.inl.inj h)
  have hmT₀ : ∀ k, Measurable (T₀ k) := fun _ ↦ measurable_fst.comp (measurable_pi_apply _)
  have hmC₀ : ∀ k, Measurable (C₀ k) := fun _ ↦ measurable_snd.comp (measurable_pi_apply _)
  have hlaw_pair₀ : ∀ k : ℕ, HasLaw (fun ω : Ω ↦ ω (Sum.inl k)) (P₀.prod Q) μ := fun k ↦
    ⟨(measurable_pi_apply _).aemeasurable, Measure.infinitePi_map_eval (μ := fam) (Sum.inl k)⟩
  exact ⟨measureReal_twoSamplePermPValue_scaledCensoredEnergyStat_le (fun i ↦ hmT₀ i) (fun i ↦
    hmC₀ i) (fun j ↦ hmT₀ (n₀ + j)) (fun j ↦ hmC₀ (n₀ + j)) hind_null (fun i ↦ hlaw_pair₀ i) (fun
    j ↦ hlaw_pair₀ (n₀ + j)) 1 hlevel, measureReal_twoSamplePermPValue_scaledCensoredMmdStat_le
    (fun i ↦ hmT₀ i) (fun i ↦ hmC₀ i) (fun j ↦ hmT₀ (n₀ + j)) (fun j ↦ hmC₀ (n₀ + j)) hind_null
    (fun i ↦ hlaw_pair₀ i) (fun j ↦ hlaw_pair₀ (n₀ + j)) (continuous_laplacianKernel
    1).measurable hlevel⟩
private noncomputable def smoothCureMap (q : ℝ × ℝ) : ℝ := if q.1 < 50 then q.1 else q.1 + q.2
private noncomputable def smoothCureLaw1 : Measure ℝ :=
  (cureLaw1.prod (uniformMeasure 0 1)).map smoothCureMap
private lemma measurable_smoothCureMap : Measurable smoothCureMap :=
  Measurable.ite (measurableSet_lt measurable_fst measurable_const)
    measurable_fst (measurable_fst.add measurable_snd)
private lemma smoothCureLaw1_props :
    let Q := uniformMeasure 0 10
    IsProbabilityMeasure smoothCureLaw1 ∧ NullSingletonClass smoothCureLaw1 ∧
    smoothCureLaw1 (Set.Iic 0) = 0 ∧ posObsSet cureLaw0 Q = Set.Iio 10 ∧
    posObsSet cureLaw1 Q = Set.Iio 10 ∧ posObsSet smoothCureLaw1 Q = Set.Iio 10 ∧
    censoredEndpoint cureLaw0 Q = ((10 : ℝ) : EReal) ∧
    censoredEndpoint cureLaw1 Q = ((10 : ℝ) : EReal) ∧
    censoredEndpoint smoothCureLaw1 Q = ((10 : ℝ) : EReal) ∧
    smoothCureLaw1 (Set.Iio 10) = cureLaw1 (Set.Iio 10) ∧
    censoredCondMeasure smoothCureLaw1 Q = censoredCondMeasure cureLaw1 Q := by
  intro Q; let U01 := uniformMeasure 0 1
  have := isProbabilityMeasure_uniformMeasure zero_lt_one
  have := nullSingletonClass_uniformMeasure 0 1
  have := isProbabilityMeasure_uniformMeasure (by norm_num : (0 : ℝ) < 10)
  have hprob : IsProbabilityMeasure smoothCureLaw1 := (Measure.isProbabilityMeasure_map_iff
    measurable_smoothCureMap.aemeasurable).mpr inferInstance
  let μ_unc := volume.withDensity fun t ↦
    ENNReal.ofReal (survivalDensity cureHazard1 cureCumHazard1 t)
  have hatom : NullSingletonClass smoothCureLaw1 := ⟨fun x ↦ by
    rw [smoothCureLaw1, Measure.map_apply measurable_smoothCureMap (MeasurableSet.singleton x),
      cureLaw1_def, Measure.add_prod, Measure.prod_smul_left]
    simp only [FunLike.coe_add, Pi.add_apply, smul_apply, smul_eq_mul]
    have hunc_Ici50 : μ_unc (Set.Ici 50) = 0 := by
      rw [withDensity_apply _ measurableSet_Ici]
      refine (setLIntegral_congr_fun measurableSet_Ici fun t ht ↦ ?_).trans lintegral_zero
      rw [survivalDensity_def, cureHazard1_def]; split_ifs with h1 h2 <;>
        [exact False.elim (by linarith [Set.mem_Ici.mp ht, h2.2]); simp; simp]
    have h1 : (μ_unc.prod U01) (smoothCureMap ⁻¹' {x}) = 0 := by
      refine measure_mono_null (t := (Set.Ici (50 : ℝ) ×ˢ Set.univ) ∪ ({x} ×ˢ Set.univ))
        (fun q hq ↦ ?_) (measure_union_null ?_ ?_)
      · simp only [Set.mem_preimage, Set.mem_singleton_iff, smoothCureMap] at hq
        split_ifs at hq with hlt <;>
          [exact Or.inr ⟨hq, trivial⟩; exact Or.inl ⟨not_lt.mp hlt, trivial⟩]
      · rw [Measure.prod_prod, hunc_Ici50, zero_mul]
      · rw [Measure.prod_prod, measure_singleton x, zero_mul]
    have h2 : ((Measure.dirac 100).prod U01) (smoothCureMap ⁻¹' {x}) = 0 := by
      refine measure_mono_null (t := ({(100 : ℝ)}ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ {x - 100}))
        (fun q hq ↦ ?_) (measure_union_null ?_ ?_)
      · simp only [Set.mem_preimage, Set.mem_singleton_iff, smoothCureMap] at hq
        by_cases h100 : q.1 = 100
        · rw [h100, ite_eq_right_iff.mpr (fun h ↦ absurd h (by norm_num))] at hq
          exact Or.inr ⟨trivial, Set.mem_singleton_iff.mpr (by linarith)⟩
        · exact Or.inl ⟨h100, trivial⟩
      · rw [Measure.prod_prod, Measure.dirac_apply' _ (MeasurableSet.singleton 100).compl,
          Set.indicator_of_notMem (by simp), zero_mul]
      · rw [Measure.prod_prod, measure_singleton (x - 100), mul_zero]
    rw [h1, h2, mul_zero, add_zero]⟩
  have hU01_c : U01 (Set.Ioc 0 1)ᶜ = 0 := ae_iff.mp (ae_mem_Ioc_uniformMeasure (a := 0) (b := 1))
  have h_agree_lt50 : ∀ {A : Set ℝ}, MeasurableSet A → A ⊆ Set.Iio 50 →
      smoothCureLaw1 A = cureLaw1 A := fun {A} hA hAsub ↦ by
    rw [smoothCureLaw1, Measure.map_apply measurable_smoothCureMap hA]
    have hae_U01 : ∀ᵐ q : ℝ × ℝ ∂(cureLaw1.prod U01), q.2 ∈ Set.Ioc (0 : ℝ) 1 := by
      rw [ae_iff, show {q : ℝ × ℝ | q.2 ∉ Set.Ioc (0 : ℝ) 1} = Set.univ ×ˢ (Set.Ioc 0 1)ᶜ by
        ext; simp, Measure.prod_prod, hU01_c, mul_zero]
    have hcongr : (smoothCureMap ⁻¹' A : Set (ℝ × ℝ)) =ᵐ[cureLaw1.prod U01] (A ×ˢ Set.univ) := by
      filter_upwards [hae_U01] with q hq2
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true, smoothCureMap]
      split_ifs with hlt <;> [rfl; exact iff_of_false (fun hm ↦ (Set.mem_Iio.mp
        (hAsub hm)).not_ge (by linarith [not_lt.mp hlt, hq2.1])) (fun hm ↦ hlt (hAsub hm))]
    rw [measure_congr hcongr, Measure.prod_prod, measure_univ, mul_one]
  have hS0 : smoothCureLaw1 (Set.Iic 0) = 0 :=
    (h_agree_lt50 measurableSet_Iic fun y hy ↦ (Set.mem_Iic.mp hy).trans_lt (by norm_num)).trans
      cureLaw1_Iic_zero
  have hsurv_eq : ∀ x < 50, survivalFun smoothCureLaw1 x = survivalFun cureLaw1 x :=
    fun x hx50 ↦ by
      rw [survivalFun_def, survivalFun_def, cdf_eq_real, cdf_eq_real, measureReal_def,
        measureReal_def, h_agree_lt50 measurableSet_Iic fun y hy ↦
          (Set.mem_Iic.mp hy).trans_lt hx50]
  obtain ⟨hpos0, hend0⟩ := posObsSet_and_censoredEndpoint_uniformMeasure cureLaw0
    (by norm_num : (0 : ℝ) < 10) fun x _ ↦ survivalFun_cureLaw0_pos x
  obtain ⟨hpos1, hend1⟩ := posObsSet_and_censoredEndpoint_uniformMeasure cureLaw1
    (by norm_num : (0 : ℝ) < 10) fun x hx ↦ survivalFun_cureLaw1_pos_of_lt_hundred (by linarith)
  obtain ⟨hposS, hendS⟩ := posObsSet_and_censoredEndpoint_uniformMeasure smoothCureLaw1
    (by norm_num : (0 : ℝ) < 10) fun x hx ↦ by
      rw [hsurv_eq x (by linarith)]; exact survivalFun_cureLaw1_pos_of_lt_hundred (by linarith)
  have hIio10 : smoothCureLaw1 (Set.Iio 10) = cureLaw1 (Set.Iio 10) :=
    h_agree_lt50 measurableSet_Iio fun x hx ↦ (Set.mem_Iio.mp hx).trans (by norm_num)
  have hres_eq : smoothCureLaw1.restrict (Set.Iio 10) = cureLaw1.restrict (Set.Iio 10) := by
    ext A hA; rw [Measure.restrict_apply hA, Measure.restrict_apply hA]
    exact h_agree_lt50 (hA.inter measurableSet_Iio)
      (Set.inter_subset_right.trans fun x hx ↦ (Set.mem_Iio.mp hx).trans (by norm_num))
  have hcond_eq : censoredCondMeasure smoothCureLaw1 Q = censoredCondMeasure cureLaw1 Q := by
    rw [censoredCondMeasure_def, censoredCondMeasure_def, hposS, hpos1, ProbabilityTheory.cond,
      ProbabilityTheory.cond, hIio10, hres_eq]
  exact ⟨hprob, hatom, hS0, hpos0, hpos1, hposS, hend0, hend1, hendS, hIio10, hcond_eq⟩
/-- **Clinical Non-Proportional-Hazards Cure Benchmark Consistency Witness**: explicit
probability space `(Ω, μ)` for `cureLaw0` vs `cureLaw1` under $\mathrm{Uniform}(0, 10)$
censoring, where proportional hazards fails for every $\theta \in \mathbb{R}$, yet both scaled
censored statistics achieve asymptotic power $1$. -/
theorem intendedDomain_cureBenchmark_consistency_witness :
    let Q := uniformMeasure 0 10
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
    (T₀ C₀ T₁ C₁ : ℕ → Ω → ℝ), iIndepFun (fun i ω ↦ (T₀ i ω, C₀ i ω)) μ ∧
    (∀ i, IndepFun (T₀ i) (C₀ i) μ) ∧ (∀ i, HasLaw (T₀ i) cureLaw0 μ) ∧ (∀ i, HasLaw (C₀ i) Q μ) ∧
    iIndepFun (fun j ω ↦ (T₁ j ω, C₁ j ω)) μ ∧ (∀ j, IndepFun (T₁ j) (C₁ j) μ) ∧
    (∀ j, HasLaw (T₁ j) cureLaw1 μ) ∧ (∀ j, HasLaw (C₁ j) Q μ) ∧ cureLaw0 ≠ cureLaw1 ∧
    (∀ θ : ℝ, ¬ HasProportionalHazards cureLaw1 cureLaw0 θ) ∧
    censoredEndpoint cureLaw0 Q = (10 : EReal) ∧ censoredEndpoint cureLaw1 Q = (10 : EReal) ∧
    ∀ (c : ℕ × ℕ → ℝ), (∃ M : ℝ, ∀ p, c p ≤ M) →
      Tendsto (fun p : ℕ × ℕ ↦ μ.real {ω | c p < scaledCensoredEnergyStat 1
        (fun i : Fin p.1 ↦ censoredTime (T₀ i) (C₀ i) ω) (fun i ↦ eventIndicator (T₀ i) (C₀ i) ω)
        (fun j : Fin p.2 ↦ censoredTime (T₁ j) (C₁ j) ω)
        (fun j ↦ eventIndicator (T₁ j) (C₁ j) ω)}) (atTop ×ˢ atTop) (𝓝 1) ∧
      Tendsto (fun p : ℕ × ℕ ↦ μ.real {ω | c p < scaledCensoredMmdStat (laplacianKernel 1)
        (fun i : Fin p.1 ↦ censoredTime (T₀ i) (C₀ i) ω) (fun i ↦ eventIndicator (T₀ i) (C₀ i) ω)
        (fun j : Fin p.2 ↦ censoredTime (T₁ j) (C₁ j) ω)
        (fun j ↦ eventIndicator (T₁ j) (C₁ j) ω)}) (atTop ×ˢ atTop) (𝓝 1) := by
  intro Q; let U01 := uniformMeasure 0 1; have := nullSingletonClass_uniformMeasure 0 10
  have := isProbabilityMeasure_uniformMeasure (by norm_num : (0 : ℝ) < 10)
  have := isProbabilityMeasure_uniformMeasure zero_lt_one
  obtain ⟨hS_prob, hS_atom, hS0, hpos0, hpos1, hposS, hend0, hend1, hendS, hIio10, hcond_eq⟩ :=
    smoothCureLaw1_props
  let Cell := (ℝ × ℝ) × ((ℝ × ℝ) × ℝ); let Ω := ℕ → Cell
  let ν : Measure Cell := (cureLaw0.prod Q).prod ((cureLaw1.prod U01).prod Q)
  let μ : Measure Ω := Measure.infinitePi fun _ : ℕ ↦ ν
  let T₀ : ℕ → Ω → ℝ := fun i ω ↦ (ω i).1.1; let C₀ : ℕ → Ω → ℝ := fun i ω ↦ (ω i).1.2
  let T₁ : ℕ → Ω → ℝ := fun j ω ↦ (ω j).2.1.1; let U₁ : ℕ → Ω → ℝ := fun j ω ↦ (ω j).2.1.2
  let C₁ : ℕ → Ω → ℝ := fun j ω ↦ (ω j).2.2
  let T₁s : ℕ → Ω → ℝ := fun j ω ↦ smoothCureMap (T₁ j ω, U₁ j ω)
  obtain ⟨hi₀, hTC₀, hT₀, hC₀⟩ := iIndep_and_hasLaw_infinitePi (fun _ : ℕ ↦ ν) injective_id (g :=
    Prod.fst) fun _ ↦ measurePreserving_fst
  obtain ⟨hi₁, hTC₁, hT₁, hC₁⟩ := iIndep_and_hasLaw_infinitePi (fun _ : ℕ ↦ ν) injective_id (g :=
    fun z : Cell ↦ (z.2.1.1, z.2.2)) fun _ ↦ (measurePreserving_fst.prod (MeasurePreserving.id
    Q)).comp measurePreserving_snd
  obtain ⟨hi₁s, hTC₁s, hT₁s, hC₁s⟩ := iIndep_and_hasLaw_infinitePi (fun _ : ℕ ↦ ν) injective_id
    (g := fun z : Cell ↦ (smoothCureMap z.2.1, z.2.2)) fun _ ↦ ((⟨measurable_smoothCureMap, rfl⟩
    : MeasurePreserving smoothCureMap (cureLaw1.prod U01) smoothCureLaw1).prod
    (MeasurePreserving.id Q)).comp measurePreserving_snd
  have hae_obs_eq : ∀ᵐ ω ∂μ, ∀ j : ℕ,
      censoredTime (T₁s j) (C₁ j) ω = censoredTime (T₁ j) (C₁ j) ω ∧
      eventIndicator (T₁s j) (C₁ j) ω = eventIndicator (T₁ j) (C₁ j) ω := by
    rw [ae_all_iff]; intro j; have hmp_ev : MeasurePreserving (fun ω : Ω ↦ ω j) μ ν :=
      ⟨measurable_pi_apply j, Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ ν) j⟩
    have hmpU : MeasurePreserving (U₁ j) μ U01 := measurePreserving_snd.comp
      (measurePreserving_fst.comp (measurePreserving_snd.comp hmp_ev))
    have hmpC : MeasurePreserving (C₁ j) μ Q := measurePreserving_snd.comp
      (measurePreserving_snd.comp hmp_ev)
    have haeU : ∀ᵐ ω ∂μ, U₁ j ω ∈ Set.Ioc (0 : ℝ) 1 := by
      have h0 : U01 (Set.Ioc 0 1)ᶜ = 0 := ae_iff.mp (ae_mem_Ioc_uniformMeasure (a := 0) (b := 1))
      rw [← hmpU.map_eq, Measure.map_apply hmpU.measurable measurableSet_Ioc.compl] at h0
      exact ae_iff.mpr h0
    have haeC : ∀ᵐ ω ∂μ, C₁ j ω ∈ Set.Ioc (0 : ℝ) 10 := by
      have h0 : Q (Set.Ioc 0 10)ᶜ = 0 := ae_iff.mp (ae_mem_Ioc_uniformMeasure (a := 0) (b := 10))
      rw [← hmpC.map_eq, Measure.map_apply hmpC.measurable measurableSet_Ioc.compl] at h0
      exact ae_iff.mpr h0
    filter_upwards [haeU, haeC] with ω hUω hCω
    rw [censoredTime_def, censoredTime_def, eventIndicator_def, eventIndicator_def]
    dsimp only [T₁s, smoothCureMap]; split_ifs with hlt
    · exact ⟨rfl, rfl⟩
    · have hgt1 : C₁ j ω < T₁ j ω := hCω.2.trans_lt (by linarith [not_lt.mp hlt])
      have hgt2 : C₁ j ω < T₁ j ω + U₁ j ω := hCω.2.trans_lt (by linarith [not_lt.mp hlt, hUω.1])
      simp [min_eq_right hgt1.le, min_eq_right hgt2.le, not_le.mpr hgt1, not_le.mpr hgt2]
  have hpos0_real : 0 < cureLaw0.real (posObsSet cureLaw0 Q) := by
    rw [hpos0]; exact ENNReal.toReal_pos cureLaw0_Iio_ten_pos.ne' (measure_ne_top _ _)
  have hposS_real : 0 < smoothCureLaw1.real (posObsSet smoothCureLaw1 Q) := by
    rw [hposS, measureReal_def, hIio10]
    exact ENNReal.toReal_pos cureLaw1_Iio_ten_pos.ne' (measure_ne_top _ _)
  have halt_cond : censoredCondMeasure cureLaw0 Q ≠ censoredCondMeasure smoothCureLaw1 Q := by
    rw [hcond_eq, censoredCondMeasure_def, hpos0, censoredCondMeasure_def, hpos1]
    exact cond_cureLaw0_Iio_ten_ne_cond_cureLaw1
  have hg0_1 := integrable_rpow_abs_censoredLimitMeasure_of_endpoint_coe cureLaw0_Iic_zero hend0
    zero_le_one
  have hgS_1 := integrable_rpow_abs_censoredLimitMeasure_of_endpoint_coe hS0 hendS zero_le_one
  refine ⟨Ω, inferInstance, μ, inferInstance, T₀, C₀, T₁, C₁, hi₀, hTC₀, hT₀, hC₀,
    hi₁, hTC₁, hT₁, hC₁, cureLaw0_ne_cureLaw1, not_hasProportionalHazards_cureLaw,
    hend0.trans (by norm_cast), hend1.trans (by norm_cast), fun c hc ↦ ?_⟩
  have hpowE := tendsto_measureReal_scaledCensoredEnergyStat_gt_eq_one hi₀ hTC₀ hT₀ hC₀ hi₁s
    hTC₁s hT₁s hC₁s hpos0_real hposS_real one_pos one_lt_two hg0_1 hgS_1 halt_cond hc
  have hpowK := tendsto_measureReal_scaledCensoredMmdStat_gt_eq_one hi₀ hTC₀ hT₀ hC₀
    hi₁s hTC₁s hT₁s hC₁s hpos0_real hposS_real (isCharacteristicKernel_laplacianKernel one_pos)
    (continuous_laplacianKernel 1) (fun x y ↦ (abs_of_nonneg (laplacianKernel_nonneg 1 x
      y)).trans_le (laplacianKernel_le_one zero_le_one x y)) halt_cond hc
  refine ⟨hpowE.congr fun p ↦ ?_, hpowK.congr fun p ↦ ?_⟩ <;>
  · dsimp only [μ]; rw [measureReal_def, measureReal_def]; congr 1
    refine measure_congr (hae_obs_eq.mono fun ω hω ↦ ?_)
    have hX := funext fun j : Fin p.2 ↦ (hω j).1; have hδ := funext fun j : Fin p.2 ↦ (hω j).2
    change (c p < _) ↔ (c p < _); dsimp only [T₀, C₀, T₁, U₁, C₁, T₁s, id] at hX hδ ⊢; rw [hX, hδ]
end IntendedDomainWitnesses
end Papers.arxiv_1901_00833

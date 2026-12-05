module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jeffrey W. Miller, "Asymptotic normality, concentration, and coverage of generalized posteriors",
arXiv:1907.09611 (v2), https://arxiv.org/abs/1907.09611v2. Original paper copyright (c) 2019-2021
Jeffrey W. Miller, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Probability.IdentDistrib
public import Papers.arxiv_1907_09611.CoxRiskTail

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Probability.StrongLaw

/-!
# Pointwise almost sure convergence of the empirical Cox risk-set average

This module proves the pointwise strong law of large numbers for the empirical Cox proportional
hazards risk-set average (`lemma:cox-pointwise`) in Jeffrey W. Miller, *Asymptotic normality,
concentration, and coverage of generalized posteriors* (`arXiv:1907.09611`, v2), under standard
Lean axioms.

## Main declarations
* `integrable_coxPopulationLogRisk_mul`: integrability of the weighted population Cox log-risk
  $\omega \mapsto h_{Y(\omega)}(\theta) Z(\omega)$ under bounded covariates, binary event
  indicators, and a continuous survival c.d.f.
* `tendsto_sSup_abs_coxEmpiricalLogRisk_sub_Icc_ae`: almost sure uniform convergence of the
  empirical Cox log-risk $y \mapsto H_y^n(\theta)$ to $y \mapsto h_y(\theta)$ on compact
  intervals $[0, c]$ with $F(c) < 1$.
* `coxEmpiricalAvgRisk_ae_tendsto`: main pointwise convergence theorem (`lemma:cox-pointwise`)
  establishing $\mathbb{E}|h_Y(\theta) Z| < \infty$ and
  $n^{-1} \sum_{i < n} H_{Y_i}^n(\theta) Z_i \to \mathbb{E}(h_Y(\theta) Z)$ almost surely.

## Source correspondence
* `lemma:cox-pointwise`, `equation:cox-first`, `equation:cox-second`, `equation:cox-third`,
  `equation:cox-limsup` (`arXiv:1907.09611v2`) — `integrable_coxPopulationLogRisk_mul`,
  `tendsto_sSup_abs_coxEmpiricalLogRisk_sub_Icc_ae`, `coxEmpiricalAvgRisk_ae_tendsto`.

## Formalization Notes
None.
-/

public section
noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal Function InnerProductSpace NNReal ProbabilityTheory RealInnerProductSpace
open scoped Topology

namespace Papers.arxiv_1907_09611

section CoxPointwise

/-- Under bounded covariates $\|X(\omega)\| \le m$, binary event indicators
$Z(\omega) \in \{0, 1\}$, and a continuous c.d.f. $F$ for $Y$, the weighted population Cox
log-risk $\omega \mapsto h_{Y(\omega)}(\theta) Z(\omega)$ is $P$-integrable. -/
theorem integrable_coxPopulationLogRisk_mul {D : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin D)} {Y Z : Ω → ℝ}
    (hX_meas : AEMeasurable X P) (hY_meas : AEMeasurable Y P) (hZ_meas : AEMeasurable Z P)
    (hF : Continuous (ProbabilityTheory.cdf (P.map Y)))
    {m : ℝ} (hX_bdd : ∀ ω, ‖X ω‖ ≤ m) (hZ_bin : ∀ ω, Z ω = 0 ∨ Z ω = 1)
    (θ : EuclideanSpace ℝ (Fin D)) :
    Integrable (fun ω ↦ coxPopulationLogRisk P X Y (Y ω) θ * Z ω) P := by
  have hmeas_h : Measurable (fun y ↦ coxPopulationLogRisk P X Y y θ) :=
    measurable_coxPopulationLogRisk hX_meas hY_meas hX_bdd θ
  have hsm : AEStronglyMeasurable (fun ω ↦ coxPopulationLogRisk P X Y (Y ω) θ * Z ω) P :=
    ((hmeas_h.comp_aemeasurable hY_meas).mul hZ_meas).aestronglyMeasurable
  have hint_bound : Integrable
      (fun ω ↦ m * ‖θ‖ + (-Real.log (1 - ProbabilityTheory.cdf (P.map Y) (Y ω)))) P :=
    (integrable_const (m * ‖θ‖)).add (integrable_neg_log_one_sub_cdf hY_meas hF)
  refine hint_bound.mono' hsm ?_
  filter_upwards [ae_one_sub_cdf_pos hY_meas hF] with ω hpos
  obtain ⟨hlo, hhi⟩ := coxPopulationLogRisk_bounds hX_meas hY_meas hF hX_bdd θ hpos
  have hle1 : 1 - ProbabilityTheory.cdf (P.map Y) (Y ω) ≤ 1 := by
    linarith [ProbabilityTheory.cdf_nonneg (P.map Y) (Y ω)]
  have hlog_nonpos : Real.log (1 - ProbabilityTheory.cdf (P.map Y) (Y ω)) ≤ 0 :=
    Real.log_nonpos hpos.le hle1
  have habs_h : |coxPopulationLogRisk P X Y (Y ω) θ| ≤
      m * ‖θ‖ + (-Real.log (1 - ProbabilityTheory.cdf (P.map Y) (Y ω))) :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have habs_Z : |Z ω| ≤ 1 := by
    rcases hZ_bin ω with hZ | hZ <;> simp [hZ]
  rw [Real.norm_eq_abs, abs_mul]
  exact ((mul_le_mul_of_nonneg_left habs_Z (abs_nonneg _)).trans_eq (mul_one _)).trans habs_h

private lemma bddAbove_abs_coxEmpiricalLogRisk_sub_Icc {D : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin D)) (Y : ℕ → Ω → ℝ)
    {X₀ : Ω → EuclideanSpace ℝ (Fin D)} {Y₀ : Ω → ℝ}
    (hX₀ : AEMeasurable X₀ P) (hY₀ : AEMeasurable Y₀ P)
    (hF : Continuous (ProbabilityTheory.cdf (P.map Y₀)))
    {m : ℝ} (hX₀_bdd : ∀ ω, ‖X₀ ω‖ ≤ m)
    (θ : EuclideanSpace ℝ (Fin D)) {c : ℝ}
    (hc1 : ProbabilityTheory.cdf (P.map Y₀) c < 1) (n : ℕ) (ω : Ω) :
    BddAbove ((fun y ↦
      |coxEmpiricalLogRisk X Y n y θ ω - coxPopulationLogRisk P X₀ Y₀ y θ|) ''
        Set.Icc 0 c) := by
  let φ : Finset ℕ → ℝ :=
    fun s ↦ |Real.log ((n : ℝ)⁻¹ * ∑ j ∈ s, Real.exp ⟪θ, X j ω⟫_ℝ)|
  obtain ⟨B_emp, hB_emp⟩ := ((Finset.range n).powerset.image φ).bddAbove
  have hcont : ContinuousOn (fun y ↦ coxPopulationLogRisk P X₀ Y₀ y θ) (Set.Icc 0 c) :=
    continuousOn_coxPopulationLogRisk_Icc hX₀ hY₀ hF hX₀_bdd θ hc1
  obtain ⟨B_pop, hB_pop⟩ :=
    (isCompact_Icc.image_of_continuousOn (continuous_abs.comp_continuousOn hcont)).bddAbove
  refine ⟨B_emp + B_pop, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have hEmp : |coxEmpiricalLogRisk X Y n y θ ω| ≤ B_emp := by
    refine hB_emp (Finset.mem_image.mpr ⟨(Finset.range n).filter (fun j ↦ y ≤ Y j ω),
      Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩)
    simp only [φ, coxEmpiricalLogRisk_apply, Finset.sum_filter]
  have hPop : |coxPopulationLogRisk P X₀ Y₀ y θ| ≤ B_pop := hB_pop ⟨y, hy, rfl⟩
  exact (abs_sub _ _).trans (add_le_add hEmp hPop)

/-- Almost sure uniform convergence of the empirical Cox log-risk $y \mapsto H_y^n(\theta)$ to
$y \mapsto h_y(\theta)$ on $[0, c]$ whenever $0 \le c$ and $F(c) < 1$ (`equation:cox-first`).
-/
theorem tendsto_sSup_abs_coxEmpiricalLogRisk_sub_Icc_ae {D : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin D)} {Y : ℕ → Ω → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hY_meas : ∀ i, Measurable (Y i))
    (hindep : Pairwise ((· ⟂ᵢ[P] ·) on fun i ω ↦ (X i ω, Y i ω)))
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    {m : ℝ} (hX_bdd : ∀ i ω, ‖X i ω‖ ≤ m)
    (hF : Continuous (ProbabilityTheory.cdf (P.map (Y 0))))
    (θ : EuclideanSpace ℝ (Fin D)) {c : ℝ} (hc0 : 0 ≤ c)
    (hc1 : ProbabilityTheory.cdf (P.map (Y 0)) c < 1) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ sSup ((fun y ↦
        |coxEmpiricalLogRisk X Y n y θ ω - coxPopulationLogRisk P (X 0) (Y 0) y θ|) ''
          Set.Icc 0 c)) atTop (𝓝 0) := by
  let S : Set ℝ := (Set.Icc 0 c ∩ Set.range ((↑) : ℚ → ℝ)) ∪ {0, c}
  have hS_count : S.Countable :=
    ((Set.countable_range ((↑) : ℚ → ℝ)).mono Set.inter_subset_right).union
      (Set.toFinite {0, c}).countable
  have hS_sub : S ⊆ Set.Icc 0 c := by
    intro y hy
    rcases hy with ⟨hy, _⟩ | rfl | rfl
    · exact hy
    · exact ⟨le_rfl, hc0⟩
    · exact ⟨hc0, le_rfl⟩
  have h0S : (0 : ℝ) ∈ S := Or.inr (Or.inl rfl)
  have hcS : c ∈ S := Or.inr (Or.inr rfl)
  have hS_dense : Set.Icc 0 c ⊆ closure S := by
    intro x hx
    rcases eq_or_lt_of_le hc0 with rfl | _
    · have hx0 : x = 0 := le_antisymm hx.2 hx.1
      exact hx0 ▸ subset_closure h0S
    · rw [Metric.mem_closure_iff]
      intro ε hε
      rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
      · exact ⟨0, h0S, by simp [hε]⟩
      · have hmax_lt : max 0 (x - ε) < x := max_lt hx_pos (sub_lt_self x hε)
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hmax_lt
        refine ⟨(q : ℝ), Or.inl ⟨⟨?_, ?_⟩, q, rfl⟩, ?_⟩
        · exact ((le_max_left 0 (x - ε)).trans_lt hq1).le
        · exact hq2.le.trans hx.2
        · rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hq2)]
          linarith [le_max_right 0 (x - ε)]
  let φ : ℝ → EuclideanSpace ℝ (Fin D) × ℝ → ℝ :=
    fun y p ↦ if y ≤ p.2 then Real.exp ⟪θ, p.1⟫_ℝ else 0
  have hφ_meas : ∀ y, Measurable (φ y) := fun y ↦ by
    have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin D) × ℝ ↦ Real.exp ⟪θ, p.1⟫_ℝ) :=
      Real.continuous_exp.comp (continuous_const.inner continuous_fst)
    exact Measurable.ite (measurableSet_Ici.preimage measurable_snd)
      hcont.measurable measurable_const
  let f : ℝ → ℕ → Ω → ℝ := fun y i ω ↦ φ y (X i ω, Y i ω)
  have hS_ae : ∀ᵐ ω ∂P, ∀ y ∈ S,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f y i ω) atTop
        (𝓝 (∫ ω', f y 0 ω' ∂P)) := by
    refine (ae_ball_iff hS_count).mpr fun y _ ↦ ?_
    have hint : Integrable (f y 0) P :=
      integrable_ite_le_exp_inner (hX_meas 0).aemeasurable (hY_meas 0).aemeasurable
        (hX_bdd 0) θ y
    have hpw : Pairwise ((· ⟂ᵢ[P] ·) on f y) :=
      fun i j hij ↦ (hindep hij).comp (hφ_meas y) (hφ_meas y)
    have hid : ∀ i, IdentDistrib (f y i) (f y 0) P P :=
      fun i ↦ (hident i).comp (hφ_meas y)
    simpa only [smul_eq_mul] using ProbabilityTheory.strong_law_ae (f y) hint hpw hid
  filter_upwards [hS_ae] with ω hω
  have hI_pos : ∀ y ∈ Set.Icc 0 c, 0 < ∫ ω', f y 0 ω' ∂P := fun y hy ↦ by
    have hFy : ProbabilityTheory.cdf (P.map (Y 0)) y < 1 :=
      (ProbabilityTheory.monotone_cdf (P.map (Y 0)) hy.2).trans_lt hc1
    exact (mul_pos (Real.exp_pos _) (sub_pos.mpr hFy)).trans_le
      (exp_neg_mul_one_sub_cdf_le_integral_ite_exp (hX_meas 0).aemeasurable
        (hY_meas 0).aemeasurable hF (hX_bdd 0) θ y)
  have hlim_S : ∀ y ∈ S,
      Tendsto (fun n ↦ coxEmpiricalLogRisk X Y n y θ ω) atTop
        (𝓝 (coxPopulationLogRisk P (X 0) (Y 0) y θ)) := fun y hy ↦ by
    have hpos := hI_pos y (hS_sub hy)
    have hlog := (Real.continuousAt_log hpos.ne').tendsto.comp (hω y hy)
    simpa only [Function.comp_def, coxEmpiricalLogRisk_apply, coxPopulationLogRisk_apply,
      φ, f] using hlog
  have h_ev_anti : ∀ᶠ n in atTop,
      AntitoneOn (fun y ↦ coxEmpiricalLogRisk X Y n y θ ω) (Set.Icc 0 c) := by
    have hc_lim := hω c hcS
    have hc_pos := hI_pos c ⟨hc0, le_rfl⟩
    filter_upwards [hc_lim.eventually (Ioi_mem_nhds hc_pos)] with n hn_pos
    intro y₁ _ y₂ hy₂ hy₁₂
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
    have h_le_c : ∀ i, f c i ω ≤ f y₂ i ω := fun i ↦ by
      dsimp only [f, φ]
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact absurd (hy₂.2.trans h1) h2
      · exact (Real.exp_pos _).le
      · exact le_rfl
    have h_mono_sum : ∀ y₁ y₂ : ℝ, y₁ ≤ y₂ →
        (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f y₂ i ω ≤
          (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f y₁ i ω := fun a b hab ↦
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ by
        dsimp only [f, φ]
        split_ifs with h1 h2 h2
        · exact le_rfl
        · exact absurd (hab.trans h1) h2
        · exact (Real.exp_pos _).le
        · exact le_rfl) hn_nonneg
    have hpos_y₂ : 0 < (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f y₂ i ω :=
      hn_pos.trans_le (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun i _ ↦ h_le_c i) hn_nonneg)
    simpa only [coxEmpiricalLogRisk_apply] using Real.log_le_log hpos_y₂ (h_mono_sum y₁ y₂ hy₁₂)
  have hcont_pop : ContinuousOn (fun y ↦ coxPopulationLogRisk P (X 0) (Y 0) y θ) (Set.Icc 0 c) :=
    continuousOn_coxPopulationLogRisk_Icc (hX_meas 0).aemeasurable (hY_meas 0).aemeasurable
      hF (hX_bdd 0) θ hc1
  exact (tendsto_sSup_abs_sub_Icc_of_eventually_antitoneOn_dense hc0 hcont_pop h_ev_anti
    hS_sub hS_dense h0S hcS hlim_S).2

private lemma cdf_zero_eq_zero_of_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ}
    (hY : AEMeasurable Y P) (hY_nonneg : ∀ ω, 0 ≤ Y ω)
    (hF : Continuous (ProbabilityTheory.cdf (P.map Y))) :
    ProbabilityTheory.cdf (P.map Y) 0 = 0 := by
  have : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance
  rw [ProbabilityTheory.cdf_eq_real, Measure.real]
  have hzero : (P.map Y) (Set.Iic 0) = 0 := by
    have hsub : (P.map Y) (Set.Iic 0) ≤ (P.map Y) {0} := by
      rw [Measure.map_apply_of_aemeasurable hY measurableSet_Iic,
        Measure.map_apply_of_aemeasurable hY (measurableSet_singleton 0)]
      exact measure_mono fun ω hω ↦ le_antisymm hω (hY_nonneg ω)
    exact le_antisymm (hsub.trans_eq (measure_singleton_eq_zero_of_continuous_cdf hF 0)) bot_le
  simp [hzero]

private lemma exists_seq_cdf_lt_one_tendsto_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ}
    (hY : AEMeasurable Y P) (hY_nonneg : ∀ ω, 0 ≤ Y ω)
    (hF : Continuous (ProbabilityTheory.cdf (P.map Y))) :
    ∃ c : ℕ → ℝ, (∀ k, 0 ≤ c k) ∧
      (∀ k, ProbabilityTheory.cdf (P.map Y) (c k) < 1) ∧
      Tendsto (fun k ↦ ProbabilityTheory.cdf (P.map Y) (c k)) atTop (𝓝 1) ∧
      (∀ᵐ ω ∂P, Tendsto (fun k ↦ if Y ω ≤ c k then (1 : ℝ) else 0) atTop (𝓝 1)) := by
  let F := ProbabilityTheory.cdf (P.map Y)
  have hF0 : F 0 = 0 := cdf_zero_eq_zero_of_nonneg hY hY_nonneg hF
  by_cases hall : ∀ y : ℝ, F y < 1
  · refine ⟨fun k ↦ (k + 1 : ℝ), fun k ↦ by positivity, fun k ↦ hall _, ?_, ?_⟩
    · have hadd : Tendsto (fun k : ℕ ↦ (k + 1 : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact (ProbabilityTheory.tendsto_cdf_atTop (P.map Y)).comp hadd
    · refine ae_of_all _ fun ω ↦ ?_
      obtain ⟨N, hN⟩ := exists_nat_ge (Y ω)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with k hk
      have hle : Y ω ≤ (k + 1 : ℝ) := by
        have hk' : (N : ℝ) ≤ k := Nat.cast_le.mpr hk
        linarith
      simp [hle]
  · push Not at hall
    obtain ⟨y₀, hy₀⟩ := hall
    let S : Set ℝ := {y : ℝ | F y < 1}
    have hS_ne : S.Nonempty := ⟨0, by simp [S, hF0]⟩
    have hS_bdd : BddAbove S := ⟨y₀, fun y hy ↦ by
      by_contra hlt
      have hle : y₀ ≤ y := le_of_not_ge hlt
      have := ProbabilityTheory.monotone_cdf (P.map Y) hle
      linarith [show F y < 1 from hy]⟩
    let cStar : ℝ := sSup S
    have hcStar_pos : 0 < cStar := by
      have hev := hF.continuousAt.eventually (Iio_mem_nhds (by linarith [hF0] : F 0 < 1))
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
      have hmem : δ / 2 ∈ S := hδ (by
        rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ_pos)]
        linarith)
      exact (half_pos hδ_pos).trans_le (le_csSup hS_bdd hmem)
    have hFcStar : F cStar = 1 := by
      refine le_antisymm (ProbabilityTheory.cdf_le_one (P.map Y) cStar) ?_
      by_contra hlt
      have hev := hF.continuousAt.eventually (Iio_mem_nhds (not_le.mp hlt))
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
      have hmem : cStar + δ / 2 ∈ S := hδ (by
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ_pos)]
        linarith)
      linarith [le_csSup hS_bdd hmem, half_pos hδ_pos]
    let c : ℕ → ℝ := fun k ↦ cStar * (1 - ((k + 2 : ℕ) : ℝ)⁻¹)
    have hc_tendsto : Tendsto c atTop (𝓝 cStar) := by
      have hinv : Tendsto (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
      simpa only [sub_zero, mul_one] using
        (tendsto_const_nhds (x := cStar)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv)
    refine ⟨c, fun k ↦ ?_, fun k ↦ ?_, ?_, ?_⟩
    · refine mul_nonneg hcStar_pos.le (sub_nonneg.mpr (inv_le_one_of_one_le₀ ?_))
      exact_mod_cast (by omega : 1 ≤ k + 2)
    · have hk_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ)⁻¹ := inv_pos.mpr (by positivity)
      have hck_lt : c k < cStar := by
        dsimp only [c]
        nlinarith
      obtain ⟨y, hyS, hcky⟩ := exists_lt_of_lt_csSup hS_ne hck_lt
      exact (ProbabilityTheory.monotone_cdf (P.map Y) hcky.le).trans_lt hyS
    · rw [← hFcStar]
      exact hF.continuousAt.tendsto.comp hc_tendsto
    · have hae_lt : ∀ᵐ ω ∂P, Y ω < cStar := by
        have : IsProbabilityMeasure (P.map Y) :=
          (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance
        have hreal0 : (P.map Y).real (Set.Ici cStar) = 0 := by
          rw [measure_Ici_eq_one_sub_cdf hF cStar]
          exact sub_eq_zero.mpr hFcStar.symm
        have hmeas0 : (P.map Y) (Set.Ici cStar) = 0 :=
          (ENNReal.toReal_eq_zero_iff _).mp hreal0 |>.resolve_right
            (measure_ne_top (P.map Y) _)
        rw [Measure.map_apply_of_aemeasurable hY measurableSet_Ici] at hmeas0
        rw [ae_iff]
        simp only [not_lt]
        exact hmeas0
      filter_upwards [hae_lt] with ω hω
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hc_tendsto.eventually (Ioi_mem_nhds hω)] with k hk
      simp [hk.le]

/-- Main pointwise almost sure convergence theorem for Cox proportional hazards
(`lemma:cox-pointwise`): for i.i.d. observations $(X_i, Y_i, Z_i)$ with bounded covariates
$X_i \in \mathcal{X}$, nonnegative times $Y_i \ge 0$ having continuous c.d.f. $F$, and binary
censoring indicators $Z_i \in \{0, 1\}$, $\mathbb{E}|h_Y(\theta) Z| < \infty$ and
$n^{-1} \sum_{i < n} H_{Y_i}^n(\theta) Z_i \to \mathbb{E}(h_Y(\theta) Z)$ almost surely. -/
theorem coxEmpiricalAvgRisk_ae_tendsto {D : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin D)} {Y Z : ℕ → Ω → ℝ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin D))}
    (hX_meas : ∀ i, Measurable (X i)) (hY_meas : ∀ i, Measurable (Y i))
    (hZ_meas : ∀ i, Measurable (Z i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω, Z i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω, Z i ω))
      (fun ω ↦ (X 0 ω, Y 0 ω, Z 0 ω)) P P)
    (hX_bdd : Bornology.IsBounded 𝒳) (hX_mem : ∀ i ω, X i ω ∈ 𝒳)
    (hY_nonneg : ∀ i ω, 0 ≤ Y i ω) (hZ_bin : ∀ i ω, Z i ω = 0 ∨ Z i ω = 1)
    (hF : Continuous (ProbabilityTheory.cdf (P.map (Y 0))))
    (θ : EuclideanSpace ℝ (Fin D)) :
    Integrable (fun ω ↦ coxPopulationLogRisk P (X 0) (Y 0) (Y 0 ω) θ * Z 0 ω) P ∧
      ∀ᵐ ω ∂P,
        Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          coxEmpiricalLogRisk X Y n (Y i ω) θ ω * Z i ω) atTop
            (𝓝 (∫ ω', coxPopulationLogRisk P (X 0) (Y 0) (Y 0 ω') θ * Z 0 ω' ∂P)) := by
  obtain ⟨C, hC⟩ := hX_bdd.subset_closedBall 0
  let m : ℝ := max C 0
  have hX_norm : ∀ i ω, ‖X i ω‖ ≤ m := fun i ω ↦
    (by simpa [dist_zero_right] using mem_closedBall.mp (hC (hX_mem i ω)) :
      ‖X i ω‖ ≤ C).trans (le_max_left C 0)
  have hint_main : Integrable (fun ω ↦ coxPopulationLogRisk P (X 0) (Y 0) (Y 0 ω) θ * Z 0 ω) P :=
    integrable_coxPopulationLogRisk_mul (hX_meas 0).aemeasurable (hY_meas 0).aemeasurable
      (hZ_meas 0).aemeasurable hF (hX_norm 0) (hZ_bin 0) θ
  refine ⟨hint_main, ?_⟩
  obtain ⟨c, hc0, hc_lt, hc_tendsto, hc_ae_one⟩ :=
    exists_seq_cdf_lt_one_tendsto_one (hY_meas 0).aemeasurable (hY_nonneg 0) hF
  have h_proj_XY : Measurable (fun p : EuclideanSpace ℝ (Fin D) × ℝ × ℝ ↦ (p.1, p.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have h_proj_Y : Measurable (fun p : EuclideanSpace ℝ (Fin D) × ℝ × ℝ ↦ p.2.1) :=
    measurable_fst.comp measurable_snd
  have h_distinct : ∀ᵐ ω ∂P, ∀ i j : ℕ, i ≠ j → Y i ω ≠ Y j ω :=
    ae_pairwise_ne_of_indep_continuous_cdf
      (fun i j hij ↦ (hindep.indepFun hij).comp h_proj_Y h_proj_Y)
      (fun i ↦ (hident i).comp h_proj_Y) hF
  have h_sSup_all : ∀ᵐ ω ∂P, ∀ k : ℕ,
      Tendsto (fun n ↦ sSup ((fun y ↦
        |coxEmpiricalLogRisk X Y n y θ ω - coxPopulationLogRisk P (X 0) (Y 0) y θ|) ''
          Set.Icc 0 (c k))) atTop (𝓝 0) :=
    ae_all_iff.mpr fun k ↦ tendsto_sSup_abs_coxEmpiricalLogRisk_sub_Icc_ae hX_meas hY_meas
      (fun i j hij ↦ (hindep.indepFun hij).comp h_proj_XY h_proj_XY)
      (fun i ↦ (hident i).comp h_proj_XY) hX_norm hF θ (hc0 k) (hc_lt k)
  let I_pop : ℕ → ℝ := fun k ↦
    ∫ ω', (if Y 0 ω' ≤ c k then
      coxPopulationLogRisk P (X 0) (Y 0) (Y 0 ω') θ * Z 0 ω' else 0) ∂P
  have hmeas_h : Measurable (fun y ↦ coxPopulationLogRisk P (X 0) (Y 0) y θ) :=
    measurable_coxPopulationLogRisk (hX_meas 0).aemeasurable (hY_meas 0).aemeasurable
      (hX_norm 0) θ
  have h_pop_slln_all : ∀ᵐ ω ∂P, ∀ k : ℕ,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        (if Y i ω ≤ c k then coxPopulationLogRisk P (X 0) (Y 0) (Y i ω) θ * Z i ω else 0))
        atTop (𝓝 (I_pop k)) := by
    refine ae_all_iff.mpr fun k ↦ ?_
    let u : EuclideanSpace ℝ (Fin D) × ℝ × ℝ → ℝ := fun p ↦
      if p.2.1 ≤ c k then coxPopulationLogRisk P (X 0) (Y 0) p.2.1 θ * p.2.2 else 0
    have hu_meas : Measurable u :=
      Measurable.ite (measurableSet_Iic.preimage h_proj_Y)
        ((hmeas_h.comp h_proj_Y).mul (measurable_snd.comp measurable_snd)) measurable_const
    let g_k : ℕ → Ω → ℝ := fun i ω ↦ u (X i ω, Y i ω, Z i ω)
    have hsm0 : AEStronglyMeasurable (g_k 0) P :=
      (hu_meas.comp ((hX_meas 0).prodMk ((hY_meas 0).prodMk (hZ_meas 0)))).aestronglyMeasurable
    have hint_k : Integrable (g_k 0) P := by
      refine hint_main.norm.mono' hsm0 (ae_of_all _ fun ω ↦ ?_)
      dsimp only [g_k, u]
      split_ifs
      · exact le_rfl
      · simpa only [norm_zero] using norm_nonneg _
    have hpw_k : Pairwise ((· ⟂ᵢ[P] ·) on g_k) :=
      fun i j hij ↦ (hindep.indepFun hij).comp hu_meas hu_meas
    have hid_k : ∀ i, IdentDistrib (g_k i) (g_k 0) P P :=
      fun i ↦ (hident i).comp hu_meas
    simpa only [smul_eq_mul, g_k, u, I_pop] using
      ProbabilityTheory.strong_law_ae g_k hint_k hpw_k hid_k
  have h_tail_slln_all : ∀ᵐ ω ∂P, ∀ k : ℕ,
      Tendsto (fun n ↦ (((Finset.range n).filter (fun i ↦ c k < Y i ω)).card : ℝ) / n)
        atTop (𝓝 (1 - ProbabilityTheory.cdf (P.map (Y 0)) (c k))) := by
    refine ae_all_iff.mpr fun k ↦ ?_
    let v : EuclideanSpace ℝ (Fin D) × ℝ × ℝ → ℝ := fun p ↦ if c k < p.2.1 then 1 else 0
    have hv_meas : Measurable v :=
      Measurable.ite (measurableSet_Ioi.preimage h_proj_Y) measurable_const measurable_const
    let ind_k : ℕ → Ω → ℝ := fun i ω ↦ v (X i ω, Y i ω, Z i ω)
    have hsm0 : AEStronglyMeasurable (ind_k 0) P :=
      (hv_meas.comp ((hX_meas 0).prodMk ((hY_meas 0).prodMk (hZ_meas 0)))).aestronglyMeasurable
    have hint_k : Integrable (ind_k 0) P :=
      (integrable_const (1 : ℝ)).mono' hsm0 (ae_of_all _ fun ω ↦ by
        dsimp only [ind_k, v]; split_ifs <;> norm_num)
    have hpw_k : Pairwise ((· ⟂ᵢ[P] ·) on ind_k) :=
      fun i j hij ↦ (hindep.indepFun hij).comp hv_meas hv_meas
    have hid_k : ∀ i, IdentDistrib (ind_k i) (ind_k 0) P P :=
      fun i ↦ (hident i).comp hv_meas
    have hslln := ProbabilityTheory.strong_law_ae ind_k hint_k hpw_k hid_k
    have hint_eq : ∫ ω', ind_k 0 ω' ∂P = 1 - ProbabilityTheory.cdf (P.map (Y 0)) (c k) := by
      have h1 : ind_k 0 = fun ω' ↦ (Set.Ioi (c k)).indicator (fun _ ↦ (1 : ℝ)) (Y 0 ω') := by
        ext ω'; simp [ind_k, v, Set.indicator_apply, Set.mem_Ioi]
      rw [h1, ← integral_map (hY_meas 0).aemeasurable
        (aestronglyMeasurable_const.indicator measurableSet_Ioi),
        integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_one,
        measure_Ioi_eq_one_sub_cdf (Y 0) (c k)]
    rw [hint_eq] at hslln
    filter_upwards [hslln] with ω hω
    refine hω.congr fun n ↦ ?_
    rw [smul_eq_mul, div_eq_inv_mul]
    congr 1
    simp only [ind_k, v, Finset.sum_boole]
  let L : ℝ := ∫ ω', coxPopulationLogRisk P (X 0) (Y 0) (Y 0 ω') θ * Z 0 ω' ∂P
  have hI_tendsto : Tendsto I_pop atTop (𝓝 L) := by
    refine tendsto_integral_of_dominated_convergence
      (fun ω' ↦ ‖coxPopulationLogRisk P (X 0) (Y 0) (Y 0 ω') θ * Z 0 ω'‖) ?_ hint_main.norm
      ?_ ?_
    · intro k
      have hm_k : Measurable (fun ω' ↦ if Y 0 ω' ≤ c k then
          coxPopulationLogRisk P (X 0) (Y 0) (Y 0 ω') θ * Z 0 ω' else 0) :=
        Measurable.ite (measurableSet_Iic.preimage (hY_meas 0))
          ((hmeas_h.comp (hY_meas 0)).mul (hZ_meas 0)) measurable_const
      exact hm_k.aestronglyMeasurable
    · intro k
      refine ae_of_all _ fun ω' ↦ ?_
      split_ifs
      · exact le_rfl
      · simpa only [norm_zero] using norm_nonneg _
    · filter_upwards [hc_ae_one] with ω' hω'
      have hmul : Tendsto (fun k ↦ (coxPopulationLogRisk P (X 0) (Y 0) (Y 0 ω') θ * Z 0 ω') *
          (if Y 0 ω' ≤ c k then (1 : ℝ) else 0)) atTop
          (𝓝 ((coxPopulationLogRisk P (X 0) (Y 0) (Y 0 ω') θ * Z 0 ω') * 1)) :=
        tendsto_const_nhds.mul hω'
      rw [mul_one] at hmul
      refine hmul.congr fun k ↦ ?_
      split_ifs <;> ring
  let φ_tail : ℝ → ℝ := fun x ↦ m * ‖θ‖ * x - x * Real.log x + x
  have hφ_tail_cont : Continuous φ_tail :=
    ((continuous_const.mul continuous_id).sub Real.continuous_mul_log).add continuous_id
  have hφ_tail_zero : φ_tail 0 = 0 := by simp [φ_tail]
  have hp_tendsto : Tendsto (fun k ↦ φ_tail (1 - ProbabilityTheory.cdf (P.map (Y 0)) (c k)))
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun k ↦ 1 - ProbabilityTheory.cdf (P.map (Y 0)) (c k)) atTop (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hc_tendsto
    rw [← hφ_tail_zero]
    exact hφ_tail_cont.continuousAt.tendsto.comp h0
  filter_upwards [h_distinct, h_sSup_all, h_pop_slln_all, h_tail_slln_all] with
    ω h_dist h_sup h_pop h_tail
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hk_ev1 : ∀ᶠ k in atTop, |I_pop k - L| < ε / 4 :=
    (hI_tendsto.eventually (Metric.ball_mem_nhds L (show (0 : ℝ) < ε / 4 by linarith))).mono
      fun k hk ↦ by simpa only [Metric.mem_ball, Real.dist_eq] using hk
  have hk_ev2 : ∀ᶠ k in atTop,
      φ_tail (1 - ProbabilityTheory.cdf (P.map (Y 0)) (c k)) < ε / 4 :=
    hp_tendsto.eventually (Iio_mem_nhds (by linarith))
  obtain ⟨k, hk_I, hk_p⟩ := (hk_ev1.and hk_ev2).exists
  have hn_sup : ∀ᶠ n in atTop,
      sSup ((fun y ↦
        |coxEmpiricalLogRisk X Y n y θ ω - coxPopulationLogRisk P (X 0) (Y 0) y θ|) ''
          Set.Icc 0 (c k)) < ε / 4 :=
    (h_sup k).eventually (Iio_mem_nhds (by linarith))
  have hn_pop : ∀ᶠ n : ℕ in atTop,
      |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          (if Y i ω ≤ c k then coxPopulationLogRisk P (X 0) (Y 0) (Y i ω) θ * Z i ω else 0) -
        I_pop k| < ε / 4 :=
    ((h_pop k).eventually (Metric.ball_mem_nhds (I_pop k)
      (show (0 : ℝ) < ε / 4 by linarith))).mono fun n hn ↦ by
      simpa only [Metric.mem_ball, Real.dist_eq] using hn
  have hn_tail : ∀ᶠ n in atTop,
      φ_tail ((((Finset.range n).filter (fun i ↦ c k < Y i ω)).card : ℝ) / n) < ε / 4 :=
    (hφ_tail_cont.continuousAt.tendsto.comp (h_tail k)).eventually (Iio_mem_nhds hk_p)
  obtain ⟨N, hN⟩ := (eventually_atTop.mp
    ((eventually_ge_atTop 1).and (hn_sup.and (hn_pop.and hn_tail))))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hn1, hsup_lt, hpop_lt, htail_lt⟩ := hN n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  let A_le : ℝ := (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
    (if Y i ω ≤ c k then coxEmpiricalLogRisk X Y n (Y i ω) θ ω * Z i ω else 0)
  let A_gt : ℝ := (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
    (if c k < Y i ω then coxEmpiricalLogRisk X Y n (Y i ω) θ ω * Z i ω else 0)
  let B_le : ℝ := (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
    (if Y i ω ≤ c k then coxPopulationLogRisk P (X 0) (Y 0) (Y i ω) θ * Z i ω else 0)
  have hsplit : (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
      coxEmpiricalLogRisk X Y n (Y i ω) θ ω * Z i ω = A_le + A_gt := by
    dsimp only [A_le, A_gt]
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hy : Y i ω ≤ c k
    · simp [hy, not_lt.mpr hy]
    · simp [hy, lt_of_not_ge hy]
  have hbdd := bddAbove_abs_coxEmpiricalLogRisk_sub_Icc X Y (hX_meas 0).aemeasurable
    (hY_meas 0).aemeasurable hF (hX_norm 0) θ (hc_lt k) n ω
  have hA_le_B : |A_le - B_le| ≤ sSup ((fun y ↦
      |coxEmpiricalLogRisk X Y n y θ ω - coxPopulationLogRisk P (X 0) (Y 0) y θ|) ''
        Set.Icc 0 (c k)) := by
    have hdiff : A_le - B_le = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        (if Y i ω ≤ c k then
          (coxEmpiricalLogRisk X Y n (Y i ω) θ ω -
            coxPopulationLogRisk P (X 0) (Y 0) (Y i ω) θ) * Z i ω
        else 0) := by
      dsimp only [A_le, B_le]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> ring
    rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
    have hterm : ∀ i ∈ Finset.range n,
        |if Y i ω ≤ c k then
          (coxEmpiricalLogRisk X Y n (Y i ω) θ ω -
            coxPopulationLogRisk P (X 0) (Y 0) (Y i ω) θ) * Z i ω
        else 0| ≤
          sSup ((fun y ↦
            |coxEmpiricalLogRisk X Y n y θ ω - coxPopulationLogRisk P (X 0) (Y 0) y θ|) ''
              Set.Icc 0 (c k)) := fun i _ ↦ by
      split_ifs with hYc
      · rw [abs_mul]
        have hZ_abs : |Z i ω| ≤ 1 := by rcases hZ_bin i ω with hZ | hZ <;> simp [hZ]
        have hmem : |coxEmpiricalLogRisk X Y n (Y i ω) θ ω -
            coxPopulationLogRisk P (X 0) (Y 0) (Y i ω) θ| ∈
            (fun y ↦ |coxEmpiricalLogRisk X Y n y θ ω -
              coxPopulationLogRisk P (X 0) (Y 0) y θ|) '' Set.Icc 0 (c k) :=
          ⟨Y i ω, ⟨hY_nonneg i ω, hYc⟩, rfl⟩
        exact ((mul_le_mul_of_nonneg_left hZ_abs (abs_nonneg _)).trans_eq (mul_one _)).trans
          (le_csSup hbdd hmem)
      · rw [abs_zero]
        exact (abs_nonneg _).trans (le_csSup hbdd ⟨0, ⟨le_rfl, hc0 k⟩, rfl⟩)
    calc (n : ℝ)⁻¹ * |∑ i ∈ Finset.range n, _|
        ≤ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, |_| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hn_pos.le)
      _ ≤ (n : ℝ)⁻¹ * ∑ _i ∈ Finset.range n,
            sSup ((fun y ↦ |coxEmpiricalLogRisk X Y n y θ ω -
              coxPopulationLogRisk P (X 0) (Y 0) y θ|) '' Set.Icc 0 (c k)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (inv_nonneg.mpr hn_pos.le)
      _ = sSup ((fun y ↦ |coxEmpiricalLogRisk X Y n y θ ω -
            coxPopulationLogRisk P (X 0) (Y 0) y θ|) '' Set.Icc 0 (c k)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, inv_mul_cancel_left₀ hn_pos.ne']
  have hA_gt_le : |A_gt| ≤
      φ_tail ((((Finset.range n).filter (fun i ↦ c k < Y i ω)).card : ℝ) / n) :=
    abs_coxEmpiricalLogRisk_tail_sum_le X Y Z hn1 θ ω
      (fun i _ ↦ hX_norm i ω) (fun i _ ↦ hZ_bin i ω)
      (fun i _ j _ hij ↦ h_dist i j hij) (c k)
  rw [Real.dist_eq, hsplit]
  calc |A_le + A_gt - L|
      = |(A_le - B_le) + (B_le - I_pop k) + (I_pop k - L) + A_gt| := by ring_nf
    _ ≤ |A_le - B_le| + |B_le - I_pop k| + |I_pop k - L| + |A_gt| := by
        calc |(A_le - B_le) + (B_le - I_pop k) + (I_pop k - L) + A_gt|
            ≤ |(A_le - B_le) + (B_le - I_pop k) + (I_pop k - L)| + |A_gt| := abs_add_le _ _
          _ ≤ |(A_le - B_le) + (B_le - I_pop k)| + |I_pop k - L| + |A_gt| := by
              linarith [abs_add_le ((A_le - B_le) + (B_le - I_pop k)) (I_pop k - L)]
          _ ≤ |A_le - B_le| + |B_le - I_pop k| + |I_pop k - L| + |A_gt| := by
              linarith [abs_add_le (A_le - B_le) (B_le - I_pop k)]
    _ < ε / 4 + ε / 4 + ε / 4 + ε / 4 := by
        linarith [hA_le_B, hsup_lt, hpop_lt, hk_I, hA_gt_le, htail_lt]
    _ = ε := by ring

end CoxPointwise

end Papers.arxiv_1907_09611

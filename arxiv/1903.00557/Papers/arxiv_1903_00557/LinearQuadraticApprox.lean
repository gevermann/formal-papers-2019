module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Rosario Maggistro and Marta Zoppello,
"Optimal motion of a scallop: some case studies", arXiv:1903.00557 (v1),
https://arxiv.org/abs/1903.00557. Original paper copyright (c) 2019 Rosario Maggistro and
Marta Zoppello, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_1903_00557.LinearQuadratic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuous `L²` Control Approximation and `B = 0` Minimum-Energy Case

Continuation of Section IV and Subsection IV.A of Maggistro and Zoppello (`arXiv:1903.00557v1`):
uniform trajectory and LQ cost convergence under `L²` continuous piecewise-linear control
approximation (`Proposition 3`), explicit continuous approximation of the two-phase bang-bang
control, and the `B = 0` minimum-energy specialization (Jensen lower bound, free-horizon
counterexample and zero infimum, plus fixed-horizon and penalized optimality repairs).

## Main declarations

- `Papers.«arxiv-1903.00557».tendsto_eLpNorm_one_of_tendsto_eLpNorm_two`,
  `Papers.«arxiv-1903.00557».tendsto_integral_abs_sub_of_tendsto_eLpNorm_two`,
  `Papers.«arxiv-1903.00557».tendstoUniformlyOn_trajectory_and_cost_of_memLp_approx`,
  `Papers.«arxiv-1903.00557».saturatedTwoPhaseLQControl`,
  `Papers.«arxiv-1903.00557».saturatedTwoPhaseLQState`,
  `Papers.«arxiv-1903.00557».approxSaturatedLQStep`,
  `Papers.«arxiv-1903.00557».approxSaturatedLQSwitchTime`,
  `Papers.«arxiv-1903.00557».approxSaturatedLQFinalTime`,
  `Papers.«arxiv-1903.00557».approxSaturatedLQControl`,
  `Papers.«arxiv-1903.00557».approxSaturatedLQState`,
  `Papers.«arxiv-1903.00557».approxSaturatedLQ_converges`.
- `Papers.«arxiv-1903.00557».div_le_integral_sq_of_isLQSubproblemAdmissible`,
  `Papers.«arxiv-1903.00557».freeHorizon_minEnergy_counterexample`,
  `Papers.«arxiv-1903.00557».sInf_freeHorizon_minEnergy_eq_zero`,
  `Papers.«arxiv-1903.00557».minTimeLQControl`,
  `Papers.«arxiv-1903.00557».minEnergy_fixedMinTime_optimal`,
  `Papers.«arxiv-1903.00557».penalizedMinEnergy_freeHorizon_optimal`.

## Source correspondence

`IEEEletters2.tex`, Section IV (lines 739–782): Proposition 3 and
continuous `L²` approximation of bang-bang controls (lines 739–763); Subsection IV.A minimum-energy
case `B = 0` (lines 764–782). See `README.md` (`## Formalization Notes`) for details on the
free-horizon `B = 0` counterexample and fixed-horizon / penalized optimality repairs.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace Papers.arxiv_1903_00557

/-! ### 1. Uniform trajectory and cost convergence under `L²` continuous approximation -/

section Approximation

/-- Continuous embedding `L²([0, tf]) → L¹([0, tf])` for sequences. -/
theorem tendsto_eLpNorm_one_of_tendsto_eLpNorm_two {tf : ℝ} {u_k : ℕ → ℝ → ℝ} {u : ℝ → ℝ}
    (hu_conv : Tendsto (fun k ↦ eLpNorm (u_k k - u) 2 (volume.restrict (Icc 0 tf))) atTop (𝓝 0)) :
    Tendsto (fun k ↦ eLpNorm (u_k k - u) 1 (volume.restrict (Icc 0 tf))) atTop (𝓝 0) := by
  set μ := volume.restrict (Icc 0 tf)
  have hC_ne : μ univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ univ)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [zero_mul] using ENNReal.Tendsto.mul_const hu_conv (Or.inr hC_ne))
    (fun _ ↦ bot_le)
    fun _ ↦ eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos one_le_two zero_lt_one

/-- `L¹` integral convergence `∫ s in 0..tf, |u_k k s - u s| → 0` from `L²([0, tf])` convergence. -/
theorem tendsto_integral_abs_sub_of_tendsto_eLpNorm_two {tf : ℝ} {u_k : ℕ → ℝ → ℝ} {u : ℝ → ℝ}
    (htf : 0 ≤ tf) (hu_k : ∀ k, MemLp (u_k k) 2 (volume.restrict (Icc 0 tf)))
    (hu : MemLp u 2 (volume.restrict (Icc 0 tf)))
    (hu_conv : Tendsto (fun k ↦ eLpNorm (u_k k - u) 2 (volume.restrict (Icc 0 tf))) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ s in (0 : ℝ)..tf, |u_k k s - u s|) atTop (𝓝 0) := by
  set μ := volume.restrict (Icc 0 tf)
  have hreal : Tendsto (fun k ↦ (eLpNorm (u_k k - u) 1 μ).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
        (tendsto_eLpNorm_one_of_tendsto_eLpNorm_two hu_conv)
  refine hreal.congr fun k ↦ ?_
  have hint : Integrable (u_k k - u) μ := ((hu_k k).sub hu).integrable one_le_two
  rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
    ← integral_norm_eq_lintegral_eNorm hint.aestronglyMeasurable,
    intervalIntegral.integral_of_le htf, Measure.restrict_congr_set Ioc_ae_eq_Icc]; rfl

private lemma abs_trajectory_le_of_ae_box {ε θ₀ T : ℝ} {θ u : ℝ → ℝ}
    (hε : 0 ≤ ε) (hu_bnd : ∀ᵐ s ∂volume.restrict (Icc 0 T), u s ∈ Icc (-ε) ε)
    (hθ : ∀ t ∈ Icc 0 T, θ t = θ₀ + ∫ s in (0 : ℝ)..t, u s) {t : ℝ} (ht : t ∈ Icc 0 T) :
    |θ t| ≤ |θ₀| + ε * T := by
  rw [hθ t ht]
  have hae : ∀ᵐ x, x ∈ uIoc 0 t → ‖u x‖ ≤ ε := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hu_bnd] with x hx hm
    rw [uIoc_of_le ht.1] at hm; rw [Real.norm_eq_abs, abs_le]; exact hx ⟨hm.1.le, hm.2.trans ht.2⟩
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const_ae hae
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hint
  linarith [abs_add_le θ₀ (∫ s in (0 : ℝ)..t, u s), mul_le_mul_of_nonneg_left ht.2 hε]

/-- **Uniform convergence of trajectory and LQ cost under `L²` control approximation.** -/
theorem tendstoUniformlyOn_trajectory_and_cost_of_memLp_approx
    {A B ε θ₀ tf : ℝ} {t_fk : ℕ → ℝ} {θ_k u_k : ℕ → ℝ → ℝ} {θ u : ℝ → ℝ}
    (htf : 0 ≤ tf) (hε : 0 ≤ ε) (ht_fk : ∀ k, 0 ≤ t_fk k)
    (hu : MemLp u 2 (volume.restrict (Icc 0 tf)))
    (hu_bnd : ∀ᵐ s ∂volume.restrict (Icc 0 tf), u s ∈ Icc (-ε) ε)
    (hθ : ∀ t ∈ Icc 0 tf, θ t = θ₀ + ∫ s in (0 : ℝ)..t, u s)
    (hu_k : ∀ k, MemLp (u_k k) 2 (volume.restrict (Icc 0 (max tf (t_fk k)))))
    (hu_k_bnd : ∀ k, ∀ᵐ s ∂volume.restrict (Icc 0 (max tf (t_fk k))), u_k k s ∈ Icc (-ε) ε)
    (hθ_k : ∀ k, ∀ t ∈ Icc 0 (max tf (t_fk k)), θ_k k t = θ₀ + ∫ s in (0 : ℝ)..t, u_k k s)
    (hu_conv : Tendsto (fun k ↦ eLpNorm (u_k k - u) 2 (volume.restrict (Icc 0 tf))) atTop (𝓝 0))
    (htf_conv : Tendsto t_fk atTop (𝓝 tf)) :
    TendstoUniformlyOn θ_k θ atTop (Icc 0 tf) ∧
      TendstoUniformlyOn (fun k t ↦ lqSubproblemCost A B (θ_k k) (u_k k) t)
        (fun t ↦ lqSubproblemCost A B θ u t) atTop (Icc 0 tf) ∧
      Tendsto (fun k ↦ lqSubproblemCost A B (θ_k k) (u_k k) (t_fk k))
        atTop (𝓝 (lqSubproblemCost A B θ u tf)) := by
  have hsub_max : ∀ k, Icc 0 tf ⊆ Icc 0 (max tf (t_fk k)) :=
    fun _ ↦ Icc_subset_Icc_right (le_max_left _ _)
  have hu_k_tf : ∀ k, MemLp (u_k k) 2 (volume.restrict (Icc 0 tf)) := fun k ↦
    (hu_k k).mono_measure (Measure.restrict_mono (hsub_max k) le_rfl)
  have hu_k_bnd_tf : ∀ k, ∀ᵐ s ∂volume.restrict (Icc 0 tf), u_k k s ∈ Icc (-ε) ε :=
    fun k ↦ ae_restrict_of_ae_restrict_of_subset (hsub_max k) (hu_k_bnd k)
  let δ : ℕ → ℝ := fun k ↦ ∫ s in (0 : ℝ)..tf, |u_k k s - u s|
  have hδ_tend : Tendsto δ atTop (𝓝 0) :=
    tendsto_integral_abs_sub_of_tendsto_eLpNorm_two htf hu_k_tf hu hu_conv
  have hθ_diff_le : ∀ k, ∀ t ∈ Icc 0 tf, |θ_k k t - θ t| ≤ δ k := fun k t ht ↦ by
    have hres : volume.restrict (Icc 0 t) ≤ volume.restrict (Icc 0 tf) :=
      Measure.restrict_mono (Icc_subset_Icc_right ht.2) le_rfl
    have hi_k := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (((hu_k_tf k).integrable one_le_two).mono_measure hres)
    have hi_u := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      ((hu.integrable one_le_two).mono_measure hres)
    have hi_abs := (intervalIntegrable_iff_integrableOn_Icc_of_le htf).mpr
      (((hu_k_tf k).sub hu).integrable one_le_two).norm
    rw [hθ_k k t (hsub_max k ht), hθ t ht, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub hi_k hi_u]
    exact (intervalIntegral.norm_integral_le_integral_norm ht.1).trans
      (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (Eventually.of_forall fun _ ↦ norm_nonneg _) hi_abs)
  have hθ_unif : TendstoUniformlyOn θ_k θ atTop (Icc 0 tf) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro η hη
    filter_upwards [(tendsto_order.mp hδ_tend).2 η hη] with k hk t ht
    rw [Real.dist_eq, abs_sub_comm]; exact (hθ_diff_le k t ht).trans_lt hk
  let C_θ := 2 * (|θ₀| + ε * tf)
  have hJ_diff_le : ∀ k, ∀ t ∈ Icc 0 tf,
      |lqSubproblemCost A B (θ_k k) (u_k k) t - lqSubproblemCost A B θ u t| ≤
        (|A| * (2 * ε) + |B| * C_θ * tf) * δ k := fun k t ht ↦ by
    have hsub_t : Icc 0 t ⊆ Icc 0 tf := Icc_subset_Icc_right ht.2
    have hres : volume.restrict (Icc 0 t) ≤ volume.restrict (Icc 0 tf) :=
      Measure.restrict_mono hsub_t le_rfl
    have hadm_u : IsLQSubproblemAdmissible ε θ₀ (θ t) t θ u := ⟨ht.1, hu.mono_measure hres,
      ae_restrict_of_ae_restrict_of_subset hsub_t hu_bnd, fun r hr ↦ hθ r (hsub_t hr), rfl⟩
    have hadm_uk : IsLQSubproblemAdmissible ε θ₀ (θ_k k t) t (θ_k k) (u_k k) :=
      ⟨ht.1, (hu_k_tf k).mono_measure hres,
        ae_restrict_of_ae_restrict_of_subset hsub_t (hu_k_bnd_tf k),
        fun r hr ↦ hθ_k k r (hsub_max k (hsub_t hr)), rfl⟩
    rw [lqSubproblemCost_apply, lqSubproblemCost_apply,
      ← intervalIntegral.integral_sub (hadm_uk.intervalIntegrable_lqRunningCost A B)
        (hadm_u.intervalIntegrable_lqRunningCost A B)]
    have hi_abs_t : IntervalIntegrable (fun s ↦ |u_k k s - u s|) volume 0 t := by
      simpa only [Real.norm_eq_abs, Pi.sub_apply] using
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          ((((hu_k_tf k).sub hu).integrable one_le_two).norm.mono_measure hres)
    have hpt : ∀ᵐ s, s ∈ Ioc 0 t →
        ‖lqRunningCost A B (θ_k k s) (u_k k s) - lqRunningCost A B (θ s) (u s)‖ ≤
          |A| * (2 * ε) * |u_k k s - u s| + |B| * C_θ * δ k := by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (hu_k_bnd_tf k),
        (ae_restrict_iff' measurableSet_Icc).mp hu_bnd] with s hsk hs hst
      have hsf : s ∈ Icc 0 tf := ⟨hst.1.le, hst.2.trans ht.2⟩
      have hu_sum : |u_k k s + u s| ≤ 2 * ε :=
        abs_le.mpr ⟨by linarith [(hsk hsf).1, (hs hsf).1], by linarith [(hsk hsf).2, (hs hsf).2]⟩
      have hθ_sum : |θ_k k s + θ s| ≤ C_θ := by
        have h1 := abs_trajectory_le_of_ae_box hε (hu_k_bnd_tf k)
          (fun r hr ↦ hθ_k k r (hsub_max k hr)) hsf
        linarith [abs_add_le (θ_k k s) (θ s), abs_trajectory_le_of_ae_box hε hu_bnd hθ hsf]
      rw [Real.norm_eq_abs, lqRunningCost_apply, lqRunningCost_apply,
        show A * u_k k s ^ 2 + B * θ_k k s ^ 2 - (A * u s ^ 2 + B * θ s ^ 2) =
          A * ((u_k k s + u s) * (u_k k s - u s)) + B * ((θ_k k s + θ s) * (θ_k k s - θ s)) by
          ring]
      calc |A * ((u_k k s + u s) * (u_k k s - u s)) + B * ((θ_k k s + θ s) * (θ_k k s - θ s))|
          ≤ |A| * |u_k k s + u s| * |u_k k s - u s| +
              |B| * |θ_k k s + θ s| * |θ_k k s - θ s| := by
            refine (abs_add_le _ _).trans (le_of_eq ?_); simp only [abs_mul]; ring
        _ ≤ |A| * (2 * ε) * |u_k k s - u s| + |B| * C_θ * δ k := by gcongr; exact hθ_diff_le k s hsf
    have hint_bound := intervalIntegral.norm_integral_le_of_norm_le ht.1 hpt
      ((hi_abs_t.const_mul (|A| * (2 * ε))).add intervalIntegrable_const)
    rw [Real.norm_eq_abs, intervalIntegral.integral_add (hi_abs_t.const_mul _)
      intervalIntegrable_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_bound
    have hδ_nn : 0 ≤ δ k := intervalIntegral.integral_nonneg htf fun _ _ ↦ abs_nonneg _
    have hle_tf : ∫ s in (0 : ℝ)..t, |u_k k s - u s| ≤ δ k :=
      intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (Eventually.of_forall fun _ ↦ abs_nonneg _) ((intervalIntegrable_iff_integrableOn_Icc_of_le
          htf).mpr (((hu_k_tf k).sub hu).integrable one_le_two).norm)
    linarith [mul_le_mul_of_nonneg_left hle_tf (show 0 ≤ |A| * (2 * ε) by positivity),
      mul_le_mul_of_nonneg_right ht.2 (show 0 ≤ |B| * C_θ * δ k by positivity)]
  have hJ_unif : TendstoUniformlyOn (fun k t ↦ lqSubproblemCost A B (θ_k k) (u_k k) t)
      (fun t ↦ lqSubproblemCost A B θ u t) atTop (Icc 0 tf) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro η hη
    have hc_tend : Tendsto (fun k ↦ (|A| * (2 * ε) + |B| * C_θ * tf) * δ k) atTop (𝓝 0) := by
      simpa only [mul_zero] using hδ_tend.const_mul (|A| * (2 * ε) + |B| * C_θ * tf)
    filter_upwards [(tendsto_order.mp hc_tend).2 η hη] with k hk t ht
    rw [Real.dist_eq, abs_sub_comm]; exact (hJ_diff_le k t ht).trans_lt hk
  refine ⟨hθ_unif, hJ_unif, ?_⟩
  let M_tail := |A| * ε ^ 2 + |B| * (|θ₀| + ε * (tf + 1)) ^ 2
  have htail : Tendsto (fun k ↦ ∫ s in tf..(t_fk k), lqRunningCost A B (θ_k k s) (u_k k s))
      atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa only [mul_zero, Real.dist_eq] using
        (tendsto_iff_dist_tendsto_zero.mp htf_conv).const_mul M_tail)
    filter_upwards [(tendsto_iff_dist_tendsto_zero.mp htf_conv).eventually
      (gt_mem_nhds zero_lt_one)] with k hk
    rw [Real.dist_eq] at hk
    have hmax_le : max tf (t_fk k) ≤ tf + 1 := max_le (by linarith) (by linarith [(abs_lt.mp hk).2])
    rw [sub_zero]; refine intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (hu_k_bnd k)] with s hs hmem
    have hsm : s ∈ Icc 0 (max tf (t_fk k)) := by
      rcases mem_uIcc.mp (uIoc_subset_uIcc hmem) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨htf.trans h1, h2.trans (le_max_right _ _)⟩
      · exact ⟨(ht_fk k).trans h1, h2.trans (le_max_left _ _)⟩
    have hus_sq : u_k k s ^ 2 ≤ ε ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg hε, abs_le]; exact hs hsm)
    have hθs_sq : θ_k k s ^ 2 ≤ (|θ₀| + ε * (tf + 1)) ^ 2 := by
      rw [← sq_abs (θ_k k s)]; exact pow_le_pow_left₀ (abs_nonneg _)
        ((abs_trajectory_le_of_ae_box hε (hu_k_bnd k) (hθ_k k) hsm).trans (by nlinarith)) 2
    rw [Real.norm_eq_abs, lqRunningCost_apply]
    calc |A * u_k k s ^ 2 + B * θ_k k s ^ 2|
        ≤ |A| * u_k k s ^ 2 + |B| * θ_k k s ^ 2 := by
          refine (abs_add_le _ _).trans (le_of_eq ?_); simp only [abs_mul, abs_pow, sq_abs]
      _ ≤ M_tail := by dsimp only [M_tail]; gcongr
  have hsplit : ∀ k, lqSubproblemCost A B (θ_k k) (u_k k) (t_fk k) =
      lqSubproblemCost A B (θ_k k) (u_k k) tf +
        ∫ s in tf..(t_fk k), lqRunningCost A B (θ_k k s) (u_k k s) := fun k ↦ by
    have hadm_max : IsLQSubproblemAdmissible ε θ₀ (θ_k k (max tf (t_fk k)))
        (max tf (t_fk k)) (θ_k k) (u_k k) :=
      ⟨le_max_of_le_left htf, hu_k k, hu_k_bnd k, hθ_k k, rfl⟩
    have hint_all := hadm_max.intervalIntegrable_lqRunningCost A B
    have hi1 : IntervalIntegrable (fun s ↦ lqRunningCost A B (θ_k k s) (u_k k s)) volume 0 tf :=
      hint_all.mono_set (by rw [uIcc_of_le htf, uIcc_of_le hadm_max.1]; exact hsub_max k)
    have hi2 : IntervalIntegrable (fun s ↦ lqRunningCost A B (θ_k k s) (u_k k s))
        volume tf (t_fk k) := hint_all.mono_set (by
      rw [uIcc_of_le hadm_max.1]; intro s hs; rcases mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨htf.trans h1, h2.trans (le_max_right _ _)⟩
      · exact ⟨(ht_fk k).trans h1, h2.trans (le_max_left _ _)⟩)
    simp only [lqSubproblemCost_apply]
    exact (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
  have hsum := (hJ_unif.tendsto_at ⟨htf, le_rfl⟩).add htail
  rw [add_zero] at hsum; exact hsum.congr fun k ↦ (hsplit k).symm

/-! ### 2. Continuous piecewise-linear sequence approximating two-phase bang-bang control -/

/-- Discontinuous two-phase saturated LQ control: `+ε` on `(-∞, (θ₁ - θ₀) / ε]` and `-ε` after. -/
noncomputable def saturatedTwoPhaseLQControl (ε θ₀ θ₁ t : ℝ) : ℝ :=
  if t ≤ (θ₁ - θ₀) / ε then ε else -ε
lemma saturatedTwoPhaseLQControl_def (ε θ₀ θ₁ : ℝ) :
    saturatedTwoPhaseLQControl ε θ₀ θ₁ = fun t ↦ if t ≤ (θ₁ - θ₀) / ε then ε else -ε := rfl
@[simp, grind =] lemma saturatedTwoPhaseLQControl_apply (ε θ₀ θ₁ t : ℝ) :
    saturatedTwoPhaseLQControl ε θ₀ θ₁ t = if t ≤ (θ₁ - θ₀) / ε then ε else -ε := rfl

/-- Continuous two-phase saturated LQ trajectory. -/
noncomputable def saturatedTwoPhaseLQState (ε θ₀ θ₁ t : ℝ) : ℝ :=
  if t ≤ (θ₁ - θ₀) / ε then θ₀ + ε * t else θ₁ - ε * (t - (θ₁ - θ₀) / ε)
lemma saturatedTwoPhaseLQState_def (ε θ₀ θ₁ : ℝ) : saturatedTwoPhaseLQState ε θ₀ θ₁ = fun t ↦
    if t ≤ (θ₁ - θ₀) / ε then θ₀ + ε * t else θ₁ - ε * (t - (θ₁ - θ₀) / ε) := rfl
@[simp, grind =] lemma saturatedTwoPhaseLQState_apply (ε θ₀ θ₁ t : ℝ) :
    saturatedTwoPhaseLQState ε θ₀ θ₁ t =
      if t ≤ (θ₁ - θ₀) / ε then θ₀ + ε * t else θ₁ - ε * (t - (θ₁ - θ₀) / ε) := rfl

private noncomputable def linRamp (a b y₀ y₁ t : ℝ) : ℝ := y₀ + (y₁ - y₀) / (b - a) * (t - a)

private lemma linRamp_endpoints {a b : ℝ} (hab : a < b) (y₀ y₁ : ℝ) :
    linRamp a b y₀ y₁ a = y₀ ∧ linRamp a b y₀ y₁ b = y₁ := by
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  unfold linRamp; exact ⟨by ring, by field_simp [hne]; ring⟩

private lemma linRamp_mem_Icc {a b ε y₀ y₁ t : ℝ} (hab : a < b)
    (hy₀ : y₀ ∈ Icc (-ε) ε) (hy₁ : y₁ ∈ Icc (-ε) ε) (ht : t ∈ Icc a b) :
    linRamp a b y₀ y₁ t ∈ Icc (-ε) ε := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hq0 : 0 ≤ (t - a) / (b - a) := div_nonneg (sub_nonneg.mpr ht.1) hba.le
  have hq1 : (t - a) / (b - a) ≤ 1 := (div_le_one hba).mpr (sub_le_sub_right ht.2 a)
  unfold linRamp
  rw [show y₀ + (y₁ - y₀) / (b - a) * (t - a) = y₀ + (y₁ - y₀) * ((t - a) / (b - a)) by ring]
  exact ⟨by nlinarith [hy₀.1, hy₁.1], by nlinarith [hy₀.2, hy₁.2]⟩

private lemma integral_linRamp {a b : ℝ} (hab : a < b) (y₀ y₁ : ℝ) :
    (∫ s in a..b, linRamp a b y₀ y₁ s) = (y₀ + y₁) / 2 * (b - a) := by
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'; set m := (y₁ - y₀) / (b - a)
  have hd : ∀ s : ℝ, HasDerivAt (fun r ↦ y₀ * (r - a) + m * (r - a) ^ 2 / 2)
      (linRamp a b y₀ y₁ s) s := fun s ↦ by
    have h1 := ((hasDerivAt_id' s).sub_const a).const_mul y₀
    have h2 := ((((hasDerivAt_id' s).sub_const a).pow 2).const_mul m).div_const 2
    exact ((h1.add h2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by unfold linRamp; dsimp only [m]; norm_num; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
    ((continuous_const.add (continuous_const.mul
      (continuous_id.sub continuous_const))).intervalIntegrable a b)]
  dsimp only [m]; field_simp [hne]; ring

/-- Ramp width `(θ₁ - θ₀) / (4 * ε * (k + 1))` for continuous piecewise-linear approximation. -/
noncomputable def approxSaturatedLQStep (ε θ₀ θ₁ : ℝ) (k : ℕ) : ℝ :=
  (θ₁ - θ₀) / (4 * ε * ((k : ℝ) + 1))
lemma approxSaturatedLQStep_def (ε θ₀ θ₁ : ℝ) :
    approxSaturatedLQStep ε θ₀ θ₁ = fun k : ℕ ↦ (θ₁ - θ₀) / (4 * ε * ((k : ℝ) + 1)) := rfl
@[simp, grind =] lemma approxSaturatedLQStep_apply (ε θ₀ θ₁ : ℝ) (k : ℕ) :
    approxSaturatedLQStep ε θ₀ θ₁ k = (θ₁ - θ₀) / (4 * ε * ((k : ℝ) + 1)) := rfl

/-- Adjusted switching time `(θ₁ - θ₀) / ε + (ε - u₀) / (2 * ε) * δ_k`. -/
noncomputable def approxSaturatedLQSwitchTime (ε u₀ θ₀ θ₁ : ℝ) (k : ℕ) : ℝ :=
  (θ₁ - θ₀) / ε + (ε - u₀) / (2 * ε) * approxSaturatedLQStep ε θ₀ θ₁ k
lemma approxSaturatedLQSwitchTime_def (ε u₀ θ₀ θ₁ : ℝ) :
    approxSaturatedLQSwitchTime ε u₀ θ₀ θ₁ =
      fun k : ℕ ↦ (θ₁ - θ₀) / ε + (ε - u₀) / (2 * ε) * approxSaturatedLQStep ε θ₀ θ₁ k := rfl
@[simp, grind =] lemma approxSaturatedLQSwitchTime_apply (ε u₀ θ₀ θ₁ : ℝ) (k : ℕ) :
    approxSaturatedLQSwitchTime ε u₀ θ₀ θ₁ k =
      (θ₁ - θ₀) / ε + (ε - u₀) / (2 * ε) * approxSaturatedLQStep ε θ₀ θ₁ k := rfl

/-- Adjusted final horizon `2 * (θ₁ - θ₀) / ε + 2 * δ_k`. -/
noncomputable def approxSaturatedLQFinalTime (ε θ₀ θ₁ : ℝ) (k : ℕ) : ℝ :=
  2 * (θ₁ - θ₀) / ε + 2 * approxSaturatedLQStep ε θ₀ θ₁ k
lemma approxSaturatedLQFinalTime_def (ε θ₀ θ₁ : ℝ) :
    approxSaturatedLQFinalTime ε θ₀ θ₁ =
      fun k : ℕ ↦ 2 * (θ₁ - θ₀) / ε + 2 * approxSaturatedLQStep ε θ₀ θ₁ k := rfl
@[simp, grind =] lemma approxSaturatedLQFinalTime_apply (ε θ₀ θ₁ : ℝ) (k : ℕ) :
    approxSaturatedLQFinalTime ε θ₀ θ₁ k =
      2 * (θ₁ - θ₀) / ε + 2 * approxSaturatedLQStep ε θ₀ θ₁ k := rfl

/-- Continuous piecewise-linear control `u_k` satisfying `u_k 0 = u_k (t_fk) = u₀`. -/
noncomputable def approxSaturatedLQControl (ε u₀ θ₀ θ₁ : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  let δ := approxSaturatedLQStep ε θ₀ θ₁ k; let sw := approxSaturatedLQSwitchTime ε u₀ θ₀ θ₁ k
  let tfk := approxSaturatedLQFinalTime ε θ₀ θ₁ k
  if t ≤ 0 then u₀ else if t ≤ δ then u₀ + (ε - u₀) / δ * t
  else if t ≤ sw then ε else if t ≤ sw + δ then ε + (-2 * ε) / δ * (t - sw)
  else if t ≤ tfk - δ then -ε else if t ≤ tfk then -ε + (u₀ + ε) / δ * (t - (tfk - δ)) else u₀
lemma approxSaturatedLQControl_def (ε u₀ θ₀ θ₁ : ℝ) (k : ℕ) :
    approxSaturatedLQControl ε u₀ θ₀ θ₁ k = fun t ↦
      let δ := approxSaturatedLQStep ε θ₀ θ₁ k; let sw := approxSaturatedLQSwitchTime ε u₀ θ₀ θ₁ k
      let tfk := approxSaturatedLQFinalTime ε θ₀ θ₁ k
      if t ≤ 0 then u₀ else if t ≤ δ then u₀ + (ε - u₀) / δ * t
      else if t ≤ sw then ε else if t ≤ sw + δ then ε + (-2 * ε) / δ * (t - sw)
      else if t ≤ tfk - δ then -ε else if t ≤ tfk then -ε + (u₀ + ε) / δ * (t - (tfk - δ))
      else u₀ := rfl
@[simp, grind =] lemma approxSaturatedLQControl_apply (ε u₀ θ₀ θ₁ : ℝ) (k : ℕ) (t : ℝ) :
    approxSaturatedLQControl ε u₀ θ₀ θ₁ k t =
      let δ := approxSaturatedLQStep ε θ₀ θ₁ k; let sw := approxSaturatedLQSwitchTime ε u₀ θ₀ θ₁ k
      let tfk := approxSaturatedLQFinalTime ε θ₀ θ₁ k
      if t ≤ 0 then u₀ else if t ≤ δ then u₀ + (ε - u₀) / δ * t
      else if t ≤ sw then ε else if t ≤ sw + δ then ε + (-2 * ε) / δ * (t - sw)
      else if t ≤ tfk - δ then -ε else if t ≤ tfk then -ε + (u₀ + ε) / δ * (t - (tfk - δ))
      else u₀ := rfl

/-- Trajectory `θ_k(t) = θ₀ + ∫ s in 0..t, approxSaturatedLQControl ε u₀ θ₀ θ₁ k s`. -/
noncomputable def approxSaturatedLQState (ε u₀ θ₀ θ₁ : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  θ₀ + ∫ s in (0 : ℝ)..t, approxSaturatedLQControl ε u₀ θ₀ θ₁ k s
lemma approxSaturatedLQState_def (ε u₀ θ₀ θ₁ : ℝ) (k : ℕ) :
    approxSaturatedLQState ε u₀ θ₀ θ₁ k =
      fun t ↦ θ₀ + ∫ s in (0 : ℝ)..t, approxSaturatedLQControl ε u₀ θ₀ θ₁ k s := rfl
@[simp, grind =] lemma approxSaturatedLQState_apply (ε u₀ θ₀ θ₁ : ℝ) (k : ℕ) (t : ℝ) :
    approxSaturatedLQState ε u₀ θ₀ θ₁ k t =
      θ₀ + ∫ s in (0 : ℝ)..t, approxSaturatedLQControl ε u₀ θ₀ θ₁ k s := rfl

private lemma approxSaturatedLQControl_eq_ramp (ε u₀ θ₀ θ₁ : ℝ) (k : ℕ) (t : ℝ) :
    approxSaturatedLQControl ε u₀ θ₀ θ₁ k t =
      if t ≤ 0 then u₀
      else if t ≤ approxSaturatedLQStep ε θ₀ θ₁ k then
        linRamp 0 (approxSaturatedLQStep ε θ₀ θ₁ k) u₀ ε t
      else if t ≤ approxSaturatedLQSwitchTime ε u₀ θ₀ θ₁ k then ε
      else if t ≤ approxSaturatedLQSwitchTime ε u₀ θ₀ θ₁ k +
          approxSaturatedLQStep ε θ₀ θ₁ k then
        linRamp (approxSaturatedLQSwitchTime ε u₀ θ₀ θ₁ k)
          (approxSaturatedLQSwitchTime ε u₀ θ₀ θ₁ k + approxSaturatedLQStep ε θ₀ θ₁ k) ε (-ε) t
      else if t ≤ approxSaturatedLQFinalTime ε θ₀ θ₁ k -
          approxSaturatedLQStep ε θ₀ θ₁ k then -ε
      else if t ≤ approxSaturatedLQFinalTime ε θ₀ θ₁ k then
        linRamp (approxSaturatedLQFinalTime ε θ₀ θ₁ k - approxSaturatedLQStep ε θ₀ θ₁ k)
          (approxSaturatedLQFinalTime ε θ₀ θ₁ k) (-ε) u₀ t
      else u₀ := by
  rw [approxSaturatedLQControl_apply]; unfold linRamp
  simp only [sub_zero, add_sub_cancel_left, sub_neg_eq_add]
  rw [show (-ε - ε) = (-2 * ε) by ring, show approxSaturatedLQFinalTime ε θ₀ θ₁ k -
    (approxSaturatedLQFinalTime ε θ₀ θ₁ k - approxSaturatedLQStep ε θ₀ θ₁ k) =
    approxSaturatedLQStep ε θ₀ θ₁ k by ring]

private lemma approx_knots_ordered {ε u₀ θ₀ θ₁ : ℝ} (hε : 0 < ε) (hu₀ : u₀ ∈ Icc (-ε) ε)
    (hθ : θ₀ < θ₁) (k : ℕ) :
    0 < approxSaturatedLQStep ε θ₀ θ₁ k ∧ approxSaturatedLQStep ε θ₀ θ₁ k < (θ₁ - θ₀) / ε ∧
      (θ₁ - θ₀) / ε ≤ approxSaturatedLQSwitchTime ε u₀ θ₀ θ₁ k ∧
      approxSaturatedLQSwitchTime ε u₀ θ₀ θ₁ k + approxSaturatedLQStep ε θ₀ θ₁ k <
        2 * (θ₁ - θ₀) / ε ∧
      2 * (θ₁ - θ₀) / ε < approxSaturatedLQFinalTime ε θ₀ θ₁ k -
        approxSaturatedLQStep ε θ₀ θ₁ k ∧
      approxSaturatedLQFinalTime ε θ₀ θ₁ k - approxSaturatedLQStep ε θ₀ θ₁ k <
        approxSaturatedLQFinalTime ε θ₀ θ₁ k := by
  have hd_pos : 0 < approxSaturatedLQStep ε θ₀ θ₁ k := by
    rw [approxSaturatedLQStep_apply]; exact div_pos (sub_pos.mpr hθ) (by positivity)
  have hd_le : approxSaturatedLQStep ε θ₀ θ₁ k ≤ ((θ₁ - θ₀) / ε) / 4 := by
    rw [approxSaturatedLQStep_apply]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.succ_pos k
    calc (θ₁ - θ₀) / (4 * ε * ((k : ℝ) + 1)) ≤ (θ₁ - θ₀) / (4 * ε * 1) :=
          div_le_div_of_nonneg_left (sub_pos.mpr hθ).le (by positivity) (by nlinarith)
      _ = ((θ₁ - θ₀) / ε) / 4 := by ring
  have hc0 : 0 ≤ (ε - u₀) / (2 * ε) := div_nonneg (by linarith [hu₀.2]) (by linarith)
  have hc1 : (ε - u₀) / (2 * ε) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith [hu₀.1])
  rw [approxSaturatedLQSwitchTime_apply, approxSaturatedLQFinalTime_apply]
  have h1 : (θ₁ - θ₀) / ε + (ε - u₀) / (2 * ε) * approxSaturatedLQStep ε θ₀ θ₁ k +
      approxSaturatedLQStep ε θ₀ θ₁ k ≤
      (θ₁ - θ₀) / ε + 2 * approxSaturatedLQStep ε θ₀ θ₁ k := by nlinarith
  have h2 : (θ₁ - θ₀) / ε + 2 * approxSaturatedLQStep ε θ₀ θ₁ k < 2 * (θ₁ - θ₀) / ε := by
    rw [show 2 * (θ₁ - θ₀) / ε = (θ₁ - θ₀) / ε + (θ₁ - θ₀) / ε by ring]; linarith
  exact ⟨hd_pos, by linarith, by nlinarith, h1.trans_lt h2, by linarith, by linarith⟩

private lemma approxSaturatedLQ_regularity {ε u₀ θ₀ θ₁ : ℝ} (hε : 0 < ε) (hu₀ : u₀ ∈ Icc (-ε) ε)
    (hθ : θ₀ < θ₁) (k : ℕ) :
    Continuous (approxSaturatedLQControl ε u₀ θ₀ θ₁ k) ∧
      Continuous (approxSaturatedLQState ε u₀ θ₀ θ₁ k) ∧
      (∀ t, approxSaturatedLQControl ε u₀ θ₀ θ₁ k t ∈ Icc (-ε) ε) ∧
      approxSaturatedLQControl ε u₀ θ₀ θ₁ k 0 = u₀ ∧
      approxSaturatedLQControl ε u₀ θ₀ θ₁ k (approxSaturatedLQFinalTime ε θ₀ θ₁ k) = u₀ ∧
      approxSaturatedLQState ε u₀ θ₀ θ₁ k 0 = θ₀ ∧
      approxSaturatedLQState ε u₀ θ₀ θ₁ k (approxSaturatedLQFinalTime ε θ₀ θ₁ k) = θ₀ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := approx_knots_ordered hε hu₀ hθ k
  set δ := approxSaturatedLQStep ε θ₀ θ₁ k; set t₁k := approxSaturatedLQSwitchTime ε u₀ θ₀ θ₁ k
  set tfk := approxSaturatedLQFinalTime ε θ₀ θ₁ k
  have hlt_a : δ < t₁k := h2.trans_le h3; have hlt_b : t₁k < t₁k + δ := by linarith
  have hlt_c : t₁k + δ < tfk - δ := h4.trans h5
  have hc_ramp (a b y₀ y₁ : ℝ) : Continuous (linRamp a b y₀ y₁) :=
    continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
  have hu_cont : Continuous (approxSaturatedLQControl ε u₀ θ₀ θ₁ k) := by
    rw [show approxSaturatedLQControl ε u₀ θ₀ θ₁ k = _ from
      funext (approxSaturatedLQControl_eq_ramp ε u₀ θ₀ θ₁ k)]
    refine Continuous.if_le continuous_const (Continuous.if_le (hc_ramp _ _ _ _)
      (Continuous.if_le continuous_const (Continuous.if_le (hc_ramp _ _ _ _)
        (Continuous.if_le continuous_const (Continuous.if_le (hc_ramp _ _ _ _) continuous_const
          continuous_id continuous_const fun s hs ↦ by
            rw [hs]; exact (linRamp_endpoints h6 (-ε) u₀).2)
          continuous_id continuous_const fun s hs ↦ by
            rw [hs]; split_ifs <;> first | exact (linRamp_endpoints h6 (-ε) u₀).1.symm | linarith)
        continuous_id continuous_const fun s hs ↦ by
          rw [hs]; split_ifs <;> first | exact (linRamp_endpoints hlt_b ε (-ε)).2 | linarith)
      continuous_id continuous_const fun s hs ↦ by
        rw [hs]; split_ifs <;> first | exact (linRamp_endpoints hlt_b ε (-ε)).1.symm | linarith)
      continuous_id continuous_const fun s hs ↦ by
        rw [hs]; split_ifs <;> first | exact (linRamp_endpoints h1 u₀ ε).2 | linarith)
      continuous_id continuous_const fun s hs ↦ by
        rw [hs]; split_ifs <;> first | exact (linRamp_endpoints h1 u₀ ε).1.symm | linarith
  have hθ_cont : Continuous (approxSaturatedLQState ε u₀ θ₀ θ₁ k) := by
    rw [approxSaturatedLQState_def]; exact continuous_const.add
      (intervalIntegral.continuous_primitive (fun a b ↦ hu_cont.intervalIntegrable a b) 0)
  have hε_mem : ε ∈ Icc (-ε) ε := ⟨by linarith, le_rfl⟩
  have hnε_mem : -ε ∈ Icc (-ε) ε := ⟨le_rfl, by linarith⟩
  have hu_box : ∀ t, approxSaturatedLQControl ε u₀ θ₀ θ₁ k t ∈ Icc (-ε) ε := fun t ↦ by
    rw [approxSaturatedLQControl_eq_ramp]; split_ifs with s0 s1 s2 s3 s4 s5
    · exact hu₀
    · exact linRamp_mem_Icc h1 hu₀ hε_mem ⟨le_of_not_ge s0, s1⟩
    · exact hε_mem
    · exact linRamp_mem_Icc hlt_b hε_mem hnε_mem ⟨le_of_not_ge s2, s3⟩
    · exact hnε_mem
    · exact linRamp_mem_Icc h6 hnε_mem hu₀ ⟨le_of_not_ge s4, s5⟩
    · exact hu₀
  have huk_0 : approxSaturatedLQControl ε u₀ θ₀ θ₁ k 0 = u₀ := by
    rw [approxSaturatedLQControl_eq_ramp]; split_ifs <;> first | rfl | linarith
  have huk_tf : approxSaturatedLQControl ε u₀ θ₀ θ₁ k tfk = u₀ := by
    rw [approxSaturatedLQControl_eq_ramp]
    split_ifs <;> first | exact (linRamp_endpoints h6 (-ε) u₀).2 | linarith
  have hi : ∀ a b, IntervalIntegrable (approxSaturatedLQControl ε u₀ θ₀ θ₁ k) volume a b :=
    fun a b ↦ hu_cont.intervalIntegrable a b
  have hpiece {a b : ℝ} (hab : a ≤ b) (g : ℝ → ℝ)
      (hg : ∀ s ∈ Ioc a b, approxSaturatedLQControl ε u₀ θ₀ θ₁ k s = g s) :
      (∫ s in a..b, approxSaturatedLQControl ε u₀ θ₀ θ₁ k s) = ∫ s in a..b, g s :=
    intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ hg s (uIoc_of_le hab ▸ hs))
  have hc1 := hpiece h1.le (linRamp 0 δ u₀ ε) fun s hs ↦ by
    rw [approxSaturatedLQControl_eq_ramp]; split_ifs <;> first | rfl | linarith [hs.1, hs.2]
  have hc2 := hpiece hlt_a.le (fun _ ↦ ε) fun s hs ↦ by
    rw [approxSaturatedLQControl_eq_ramp]; split_ifs <;> first | rfl | linarith [hs.1, hs.2]
  have hc3 := hpiece hlt_b.le (linRamp t₁k (t₁k + δ) ε (-ε)) fun s hs ↦ by
    rw [approxSaturatedLQControl_eq_ramp]; split_ifs <;> first | rfl | linarith [hs.1, hs.2]
  have hc4 := hpiece hlt_c.le (fun _ ↦ -ε) fun s hs ↦ by
    rw [approxSaturatedLQControl_eq_ramp]; split_ifs <;> first | rfl | linarith [hs.1, hs.2]
  have hc5 := hpiece h6.le (linRamp (tfk - δ) tfk (-ε) u₀) fun s hs ↦ by
    rw [approxSaturatedLQControl_eq_ramp]; split_ifs <;> first | rfl | linarith [hs.1, hs.2]
  have hθk_tf : approxSaturatedLQState ε u₀ θ₀ θ₁ k tfk = θ₀ := by
    rw [approxSaturatedLQState_apply,
      ← intervalIntegral.integral_add_adjacent_intervals (hi 0 δ) (hi δ tfk),
      ← intervalIntegral.integral_add_adjacent_intervals (hi δ t₁k) (hi t₁k tfk),
      ← intervalIntegral.integral_add_adjacent_intervals (hi t₁k (t₁k + δ)) (hi (t₁k + δ) tfk),
      ← intervalIntegral.integral_add_adjacent_intervals (hi (t₁k + δ) (tfk - δ))
        (hi (tfk - δ) tfk), hc1, hc2, hc3, hc4, hc5, integral_linRamp h1,
      integral_linRamp hlt_b, integral_linRamp h6, intervalIntegral.integral_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, smul_eq_mul]
    dsimp only [t₁k, tfk, δ]
    rw [approxSaturatedLQFinalTime_apply, approxSaturatedLQSwitchTime_apply,
      approxSaturatedLQStep_apply]; field_simp [hε.ne']; ring
  exact ⟨hu_cont, hθ_cont, hu_box, huk_0, huk_tf, by simp [approxSaturatedLQState_apply], hθk_tf⟩

/-- **Explicit continuous piecewise-linear approximation theorem.** -/
theorem approxSaturatedLQ_converges {ε u₀ θ₀ θ₁ : ℝ}
    (hε : 0 < ε) (hu₀ : u₀ ∈ Icc (-ε) ε) (hθ : θ₀ < θ₁) (A B : ℝ) :
    let tf := 2 * (θ₁ - θ₀) / ε
    let u := saturatedTwoPhaseLQControl ε θ₀ θ₁
    let θ := saturatedTwoPhaseLQState ε θ₀ θ₁
    let u_k := approxSaturatedLQControl ε u₀ θ₀ θ₁
    let θ_k := approxSaturatedLQState ε u₀ θ₀ θ₁
    let tf_k := approxSaturatedLQFinalTime ε θ₀ θ₁
    (∀ k, Continuous (u_k k) ∧ Continuous (θ_k k) ∧ (∀ t, u_k k t ∈ Icc (-ε) ε) ∧
      u_k k 0 = u₀ ∧ u_k k (tf_k k) = u₀ ∧ θ_k k 0 = θ₀ ∧ θ_k k (tf_k k) = θ₀) ∧
    Tendsto tf_k atTop (𝓝 tf) ∧
    Tendsto (fun k ↦ eLpNorm (u_k k - u) 2 (volume.restrict (Icc 0 tf))) atTop (𝓝 0) ∧
    TendstoUniformlyOn θ_k θ atTop (Icc 0 tf) ∧
    TendstoUniformlyOn (fun k t ↦ lqSubproblemCost A B (θ_k k) (u_k k) t)
      (fun t ↦ lqSubproblemCost A B θ u t) atTop (Icc 0 tf) ∧
    Tendsto (fun k ↦ lqSubproblemCost A B (θ_k k) (u_k k) (tf_k k))
      atTop (𝓝 (lqSubproblemCost A B θ u tf)) := by
  intro tf u θ u_k θ_k tf_k
  set t₁ := (θ₁ - θ₀) / ε; have ht₁_pos : 0 < t₁ := div_pos (sub_pos.mpr hθ) hε
  have htf_pos : 0 < tf := by dsimp only [tf]; exact div_pos (by linarith [sub_pos.mpr hθ]) hε
  have hreg := approxSaturatedLQ_regularity hε hu₀ hθ; let δ := approxSaturatedLQStep ε θ₀ θ₁
  have hδ_tend : Tendsto δ atTop (𝓝 0) := by
    rw [show δ = fun k : ℕ ↦ ((θ₁ - θ₀) / (4 * ε)) / ((k : ℝ) + 1) from funext fun k ↦ by
      dsimp only [δ]; rw [approxSaturatedLQStep_apply,
        show 4 * ε * ((k : ℝ) + 1) = (4 * ε) * ((k : ℝ) + 1) from rfl, div_mul_eq_div_div]]
    exact tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have htf_tend : Tendsto tf_k atTop (𝓝 tf) := by
    rw [show tf_k = fun k ↦ tf + 2 * δ k from funext fun _ ↦ rfl]
    simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (hδ_tend.const_mul 2)
  have hu_meas : Measurable u := Measurable.ite measurableSet_Iic measurable_const measurable_const
  have hu_box_all : ∀ t, u t ∈ Icc (-ε) ε := fun t ↦ by
    dsimp only [u]; rw [saturatedTwoPhaseLQControl_apply]
    split_ifs <;> exact ⟨by linarith, by linarith⟩
  have hu_bnd : ∀ᵐ s ∂volume.restrict (Icc 0 tf), u s ∈ Icc (-ε) ε :=
    Eventually.of_forall hu_box_all
  have hu_memLp : MemLp u 2 (volume.restrict (Icc 0 tf)) :=
    memLp_of_bounded hu_bnd hu_meas.aestronglyMeasurable 2
  have hθ_eq : ∀ t ∈ Icc 0 tf, θ t = θ₀ + ∫ s in (0 : ℝ)..t, u s := fun t ht ↦ by
    dsimp only [θ]; rw [saturatedTwoPhaseLQState_apply]; split_ifs with hle
    · have hc : EqOn u (fun _ ↦ ε) (uIcc 0 t) := by
        rw [uIcc_of_le ht.1]; intro s hs
        dsimp only [u]; rw [saturatedTwoPhaseLQControl_apply]
        simp only [hs.2.trans hle, ↓reduceIte]
      rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_const,
        sub_zero, smul_eq_mul]; ring
    · push Not at hle
      have hc1 : EqOn u (fun _ ↦ ε) (uIcc 0 t₁) := by
        rw [uIcc_of_le ht₁_pos.le]; intro s hs
        dsimp only [u]; rw [saturatedTwoPhaseLQControl_apply]; simp only [t₁, hs.2, ↓reduceIte]
      have hc2 : ∀ᵐ s, s ∈ uIoc t₁ t → u s = -ε := Eventually.of_forall fun s hs ↦ by
        rw [uIoc_of_le hle.le] at hs; have hn : ¬ s ≤ t₁ := not_le.mpr hs.1
        dsimp only [u]; rw [saturatedTwoPhaseLQControl_apply]; simp only [t₁, hn, ↓reduceIte]
      have hi1 : IntervalIntegrable u volume 0 t₁ :=
        (intervalIntegrable_const (c := ε)).congr fun s hs ↦ (hc1 (uIoc_subset_uIcc hs)).symm
      have hi2 : IntervalIntegrable u volume t₁ t := (intervalIntegrable_const (c := -ε)).congr_ae
        ((ae_restrict_iff' measurableSet_uIoc).mpr (hc2.mono fun _ h hm ↦ (h hm).symm))
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
        intervalIntegral.integral_congr hc1, intervalIntegral.integral_congr_ae hc2,
        intervalIntegral.integral_const, intervalIntegral.integral_const,
        sub_zero, smul_eq_mul, smul_eq_mul]; dsimp only [t₁]; field_simp [hε.ne']; ring
  set μ := volume.restrict (Icc 0 tf)
  have hu_l2 : Tendsto (fun k ↦ eLpNorm (u_k k - u) 2 μ) atTop (𝓝 0) := by
    let S : ℕ → Set ℝ := fun k ↦
      Icc 0 (δ k) ∪ Icc t₁ (approxSaturatedLQSwitchTime ε u₀ θ₀ θ₁ k + δ k)
    have hdom : ∀ k, eLpNorm (u_k k - u) 2 μ ≤
        ‖(2 * ε : ℝ)‖ₑ * ENNReal.ofReal (3 * δ k) ^ (1 / (2 : ℝ≥0∞).toReal) := by
      intro k; obtain ⟨h1, _, h3, _, h5, _⟩ := approx_knots_ordered hε hu₀ hθ k
      have hmeas_S : MeasurableSet (S k) := measurableSet_Icc.union measurableSet_Icc
      have hmono : eLpNorm (u_k k - u) 2 μ ≤ eLpNorm ((S k).indicator fun _ ↦ 2 * ε) 2 μ := by
        refine eLpNorm_mono_ae
          (((hreg k).1.aestronglyMeasurable.sub hu_meas.aestronglyMeasurable).restrict) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        change ‖u_k k s - u s‖ ≤ ‖(S k).indicator (fun _ ↦ 2 * ε) s‖
        rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ by positivity) s),
          Real.norm_eq_abs]
        by_cases hmem : s ∈ S k
        · rw [indicator_of_mem hmem, abs_le]
          exact ⟨by linarith [((hreg k).2.2.1 s).1, (hu_box_all s).2],
            by linarith [((hreg k).2.2.1 s).2, (hu_box_all s).1]⟩
        · rw [indicator_of_notMem hmem]
          simp only [S, mem_union, mem_Icc, not_or, not_and_or, not_le] at hmem
          have hs1 : δ k < s := hmem.1.resolve_left (not_lt.mpr hs.1)
          rcases le_or_gt s t₁ with hle_t1 | hgt_t1
          · have heq : u_k k s = ε := by
              dsimp only [u_k]; rw [approxSaturatedLQControl_eq_ramp]
              split_ifs <;> first | rfl | linarith [h1, hs1, hle_t1.trans h3]
            have hu_eq : u s = ε := by
              dsimp only [u]; rw [saturatedTwoPhaseLQControl_apply]
              simp only [t₁, hle_t1, ↓reduceIte]
            rw [heq, hu_eq, sub_self, abs_zero]
          · have hs2 : approxSaturatedLQSwitchTime ε u₀ θ₀ θ₁ k + δ k < s :=
              hmem.2.resolve_left (not_lt.mpr hgt_t1.le)
            have heq : u_k k s = -ε := by
              dsimp only [u_k]; rw [approxSaturatedLQControl_eq_ramp]
              split_ifs <;> first | rfl | linarith [h1, hs1, hs2, hs.2.trans h5.le]
            have hu_eq : u s = -ε := by
              dsimp only [u]; rw [saturatedTwoPhaseLQControl_apply]
              simp only [t₁, not_le.mpr hgt_t1, ↓reduceIte]
            rw [heq, hu_eq, sub_self, abs_zero]
      have hmeas_le : μ (S k) ≤ ENNReal.ofReal (3 * δ k) := by
        have hc1 : (ε - u₀) / (2 * ε) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith [hu₀.1])
        have hlen2 : approxSaturatedLQSwitchTime ε u₀ θ₀ θ₁ k + δ k - t₁ ≤ 2 * δ k := by
          rw [approxSaturatedLQSwitchTime_apply]; dsimp only [δ, t₁]; nlinarith
        calc μ (S k) ≤ volume (S k) := Measure.restrict_le_self (S k)
          _ ≤ volume (Icc 0 (δ k)) +
                volume (Icc t₁ (approxSaturatedLQSwitchTime ε u₀ θ₀ θ₁ k + δ k)) :=
                measure_union_le _ _
          _ = ENNReal.ofReal (δ k - 0) +
                ENNReal.ofReal (approxSaturatedLQSwitchTime ε u₀ θ₀ θ₁ k + δ k - t₁) := by
                rw [Real.volume_Icc, Real.volume_Icc]
          _ ≤ ENNReal.ofReal (δ k) + ENNReal.ofReal (2 * δ k) := by
                rw [sub_zero]; exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal hlen2)
          _ = ENNReal.ofReal (3 * δ k) := by
                rw [← ENNReal.ofReal_add h1.le (by linarith)]; congr 1; ring
      exact (hmono.trans (eLpNorm_indicator_const_le (2 * ε) 2 hmeas_S.nullMeasurableSet)).trans
        (mul_le_mul_right (ENNReal.rpow_le_rpow hmeas_le (by positivity)) _)
    have hofR : Tendsto (fun k ↦ ENNReal.ofReal (3 * δ k)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero, ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hδ_tend.const_mul 3)
    have hpos_exp : (0 : ℝ) < 1 / (2 : ℝ≥0∞).toReal := by norm_num
    have hrpow : Tendsto (fun k ↦ ENNReal.ofReal (3 * δ k) ^ (1 / (2 : ℝ≥0∞).toReal))
        atTop (𝓝 0) := by
      have hc : Continuous fun a : ℝ≥0∞ ↦ a ^ (1 / (2 : ℝ≥0∞).toReal) :=
        ENNReal.continuous_rpow_const
      simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos hpos_exp] using
        (hc.tendsto 0).comp hofR
    have hup_tend : Tendsto (fun k ↦ ‖(2 * ε : ℝ)‖ₑ *
        ENNReal.ofReal (3 * δ k) ^ (1 / (2 : ℝ≥0∞).toReal)) atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul hrpow (Or.inr eNorm_lt_top.ne)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hup_tend (fun _ ↦ bot_le) hdom
  have htf_k_nn : ∀ k, 0 ≤ tf_k k := fun k ↦ by
    have hk := approx_knots_ordered hε hu₀ hθ k
    exact (htf_pos.trans (hk.2.2.2.2.1.trans hk.2.2.2.2.2)).le
  have hu_k_memLp : ∀ k, MemLp (u_k k) 2 (volume.restrict (Icc 0 (max tf (tf_k k)))) :=
    fun k ↦ memLp_of_bounded (Eventually.of_forall (hreg k).2.2.1)
      (hreg k).1.aestronglyMeasurable 2
  obtain ⟨hθ_unif, hJ_unif, hJ_term⟩ := tendstoUniformlyOn_trajectory_and_cost_of_memLp_approx
    (A := A) (B := B) htf_pos.le hε.le htf_k_nn hu_memLp hu_bnd hθ_eq hu_k_memLp
    (fun k ↦ Eventually.of_forall (hreg k).2.2.1) (fun _ _ _ ↦ rfl) hu_l2 htf_tend
  exact ⟨hreg, htf_tend, hu_l2, hθ_unif, hJ_unif, hJ_term⟩

end Approximation

/-! ### 3. Minimum-energy specialization `B = 0` -/

section MinEnergyCase

/-- **Jensen / Cauchy–Schwarz energy lower bound and equality characterization.** -/
theorem div_le_integral_sq_of_isLQSubproblemAdmissible {ε θ₀ θ₁ t₁ : ℝ} {θ u : ℝ → ℝ}
    (ht₁ : 0 < t₁) (hadm : IsLQSubproblemAdmissible ε θ₀ θ₁ t₁ θ u) :
    (θ₁ - θ₀) ^ 2 / t₁ ≤ (∫ s in (0 : ℝ)..t₁, u s ^ 2) ∧
      ((∫ s in (0 : ℝ)..t₁, u s ^ 2) = (θ₁ - θ₀) ^ 2 / t₁ ↔
        ∀ᵐ s ∂volume.restrict (Icc 0 t₁), u s = (θ₁ - θ₀) / t₁) := by
  set c := (θ₁ - θ₀) / t₁
  have hu_int := (intervalIntegrable_iff_integrableOn_Icc_of_le ht₁.le).mpr hadm.integrableOn
  have hsq_int := (intervalIntegrable_iff_integrableOn_Icc_of_le ht₁.le).mpr hadm.2.1.integrable_sq
  have hdiff_sq_int : IntervalIntegrable (fun s ↦ (u s - c) ^ 2) volume 0 t₁ :=
    ((hsq_int.sub (hu_int.const_mul (2 * c))).add (intervalIntegrable_const (c := c ^ 2))).congr
      fun _ _ ↦ by ring
  have hid : (∫ s in (0 : ℝ)..t₁, (u s - c) ^ 2) =
      (∫ s in (0 : ℝ)..t₁, u s ^ 2) - (θ₁ - θ₀) ^ 2 / t₁ := by
    rw [show (fun s ↦ (u s - c) ^ 2) = fun s ↦ u s ^ 2 - 2 * c * u s + c ^ 2 by
        funext _; ring,
      intervalIntegral.integral_add (hsq_int.sub (hu_int.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub hsq_int (hu_int.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
      hadm.integral_control_eq, sub_zero, smul_eq_mul]; dsimp only [c]; field_simp [ht₁.ne']; ring
  have hnonneg : 0 ≤ ∫ s in (0 : ℝ)..t₁, (u s - c) ^ 2 :=
    intervalIntegral.integral_nonneg ht₁.le fun _ _ ↦ sq_nonneg _
  refine ⟨by linarith, ⟨fun heq ↦ ?_, fun hae ↦ ?_⟩⟩
  · have hzero : (∫ s in Icc 0 t₁, (u s - c) ^ 2) = 0 := by
      rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le ht₁.le, hid,
        heq, sub_self]
    have hint_Icc := (intervalIntegrable_iff_integrableOn_Icc_of_le ht₁.le).mp hdiff_sq_int
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_Icc).mp hzero]
      with s hs using sub_eq_zero.mp (sq_eq_zero_iff.mp hs)
  · have hcongr : ∀ᵐ s, s ∈ uIoc 0 t₁ → u s ^ 2 = c ^ 2 := by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hae] with s hs hm
      rw [uIoc_of_le ht₁.le] at hm; rw [hs ⟨hm.1.le, hm.2⟩]
    rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul]; dsimp only [c]; field_simp [ht₁.ne']

/-- **Concrete counterexample to free-horizon minimum-energy equivalence (`B = 0`).** -/
theorem freeHorizon_minEnergy_counterexample :
    let θ_bang : ℝ → ℝ := fun s ↦ 1 / 6 + (1 / 4) * s
    let u_bang : ℝ → ℝ := fun _ ↦ 1 / 4
    let θ_half : ℝ → ℝ := fun s ↦ 1 / 6 + (1 / 8) * s
    let u_half : ℝ → ℝ := fun _ ↦ 1 / 8
    IsLQSubproblemAdmissible (1 / 4) (1 / 6) (1 / 2) (4 / 3) θ_bang u_bang ∧
      IsLQSubproblemAdmissible (1 / 4) (1 / 6) (1 / 2) (8 / 3) θ_half u_half ∧
      (∫ s in (0 : ℝ)..(8 / 3), u_half s ^ 2) < ∫ s in (0 : ℝ)..(4 / 3), u_bang s ^ 2 := by
  refine ⟨isLQSubproblemAdmissible_linear (1/4) (1/6) (1/2) (4/3) (1/4)
      (by norm_num) ⟨by norm_num, by norm_num⟩ (by norm_num),
    isLQSubproblemAdmissible_linear (1/4) (1/6) (1/2) (8/3) (1/8)
      (by norm_num) ⟨by norm_num, by norm_num⟩ (by norm_num), ?_⟩
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; norm_num

/-- **General free-horizon minimum-energy infimum (`B = 0`).** -/
theorem sInf_freeHorizon_minEnergy_eq_zero {ε : ℝ} (hε : 0 < ε) (θ₀ θ₁ : ℝ) :
    let S := {E : ℝ | ∃ T θ u, IsLQSubproblemAdmissible ε θ₀ θ₁ T θ u ∧
      E = ∫ s in (0 : ℝ)..T, u s ^ 2}
    S.Nonempty ∧ BddBelow S ∧ sInf S = 0 ∧
      (θ₀ ≠ θ₁ → ∀ T θ u, IsLQSubproblemAdmissible ε θ₀ θ₁ T θ u →
        0 < ∫ s in (0 : ℝ)..T, u s ^ 2) := by
  intro S
  have hmk : ∀ T : ℝ, 0 < T → |θ₁ - θ₀| / ε ≤ T →
      IsLQSubproblemAdmissible ε θ₀ θ₁ T (fun s ↦ θ₀ + (θ₁ - θ₀) / T * s)
        (fun _ ↦ (θ₁ - θ₀) / T) := fun T hT hT_ge ↦ by
    have hbox : |(θ₁ - θ₀) / T| ≤ ε := by
      rw [abs_div, abs_of_pos hT, div_le_iff₀ hT]
      have hm := mul_le_mul_of_nonneg_left hT_ge hε.le
      rw [mul_div_cancel₀ _ hε.ne'] at hm; linarith
    exact isLQSubproblemAdmissible_linear ε θ₀ θ₁ T ((θ₁ - θ₀) / T) hT.le
      (abs_le.mp hbox) (by field_simp [hT.ne']; ring)
  have hne : S.Nonempty := by
    let T₀ := |θ₁ - θ₀| / ε + 1
    exact ⟨_, T₀, _, _, hmk T₀ (by dsimp only [T₀]; positivity) (by dsimp only [T₀]; linarith), rfl⟩
  have hlow : ∀ E ∈ S, 0 ≤ E := fun _ ⟨_, _, _, hadm, hE⟩ ↦
    hE ▸ intervalIntegral.integral_nonneg hadm.1 fun _ _ ↦ sq_nonneg _
  have hbdd : BddBelow S := ⟨0, hlow⟩
  have hinf_le : sInf S ≤ 0 := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_; rw [zero_add]
    let T := max (|θ₁ - θ₀| / ε) ((θ₁ - θ₀) ^ 2 / δ) + 1
    have hT_pos : 0 < T := by
      have : 0 ≤ max (|θ₁ - θ₀| / ε) ((θ₁ - θ₀) ^ 2 / δ) := le_max_of_le_left (by positivity)
      dsimp only [T]; linarith
    have hT_ge1 : |θ₁ - θ₀| / ε ≤ T :=
      (le_max_left (|θ₁ - θ₀| / ε) ((θ₁ - θ₀) ^ 2 / δ)).trans (by dsimp only [T]; linarith)
    have hT_ge2 : (θ₁ - θ₀) ^ 2 / δ ≤ T :=
      (le_max_right (|θ₁ - θ₀| / ε) ((θ₁ - θ₀) ^ 2 / δ)).trans (by dsimp only [T]; linarith)
    have hval : (∫ _ in (0 : ℝ)..T, ((θ₁ - θ₀) / T) ^ 2) = (θ₁ - θ₀) ^ 2 / T := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; field_simp [hT_pos.ne']
    have hle_δ : (θ₁ - θ₀) ^ 2 / T ≤ δ := by
      rw [div_le_iff₀ hT_pos]; have hm := mul_le_mul_of_nonneg_right hT_ge2 hδ.le
      rwa [div_mul_cancel₀ _ hδ.ne', mul_comm] at hm
    exact (csInf_le hbdd ⟨T, _, _, hmk T hT_pos hT_ge1, rfl⟩).trans (hval ▸ hle_δ)
  refine ⟨hne, hbdd, le_antisymm hinf_le (le_csInf hne hlow), fun hne_θ T θ u hadm ↦ ?_⟩
  have hT_pos : 0 < T := hadm.1.lt_of_ne' fun hT0 ↦ by
    subst hT0; exact hne_θ (hadm.initial.symm.trans hadm.2.2.2.2)
  exact (div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne_θ.symm)) hT_pos).trans_le
    (div_le_integral_sq_of_isLQSubproblemAdmissible hT_pos hadm).1

/-- Minimum-time bang control `if θ₀ < θ₁ then ε else -ε`. -/
noncomputable def minTimeLQControl (ε θ₀ θ₁ : ℝ) : ℝ → ℝ := fun _ ↦ if θ₀ < θ₁ then ε else -ε
lemma minTimeLQControl_def (ε θ₀ θ₁ : ℝ) :
    minTimeLQControl ε θ₀ θ₁ = fun _ ↦ if θ₀ < θ₁ then ε else -ε := rfl
@[simp, grind =] lemma minTimeLQControl_apply (ε θ₀ θ₁ s : ℝ) :
    minTimeLQControl ε θ₀ θ₁ s = if θ₀ < θ₁ then ε else -ε := rfl

/-- **Repaired minimum-energy equivalence at the minimum-time horizon `t₁ = |θ₁ - θ₀| / ε`.** -/
theorem minEnergy_fixedMinTime_optimal {ε θ₀ θ₁ : ℝ} (hε : 0 < ε) (hne : θ₀ ≠ θ₁) :
    let t₁ := |θ₁ - θ₀| / ε
    IsLQSubproblemAdmissible ε θ₀ θ₁ t₁
        (fun s ↦ θ₀ + minTimeLQControl ε θ₀ θ₁ 0 * s) (minTimeLQControl ε θ₀ θ₁) ∧
      (∫ s in (0 : ℝ)..t₁, minTimeLQControl ε θ₀ θ₁ s ^ 2) = ε * |θ₁ - θ₀| ∧
      ∀ {θ u : ℝ → ℝ}, IsLQSubproblemAdmissible ε θ₀ θ₁ t₁ θ u →
        (ε * |θ₁ - θ₀| ≤ ∫ s in (0 : ℝ)..t₁, u s ^ 2) ∧
          ((∫ s in (0 : ℝ)..t₁, u s ^ 2) = ε * |θ₁ - θ₀| ↔
            ∀ᵐ s ∂volume.restrict (Icc 0 t₁), u s = minTimeLQControl ε θ₀ θ₁ s) := by
  intro t₁; have habs_pos : 0 < |θ₁ - θ₀| := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
  have ht₁_pos : 0 < t₁ := div_pos habs_pos hε
  have hdiv_eq : (θ₁ - θ₀) / t₁ = if θ₀ < θ₁ then ε else -ε := by
    dsimp only [t₁]; rcases hne.lt_or_gt with hlt | hgt
    · simp only [hlt, ↓reduceIte, abs_of_pos (sub_pos.mpr hlt)]
      field_simp [hε.ne', (sub_pos.mpr hlt).ne']
    · have hnot : ¬ θ₀ < θ₁ := not_lt.mpr hgt.le
      simp only [hnot, ↓reduceIte, abs_of_neg (sub_neg.mpr hgt)]
      field_simp [hε.ne', (sub_neg.mpr hgt).ne']
  have hval_eq : (θ₁ - θ₀) ^ 2 / t₁ = ε * |θ₁ - θ₀| := by
    dsimp only [t₁]; rw [← sq_abs (θ₁ - θ₀)]; field_simp [hε.ne', habs_pos.ne']
  have hadm_star : IsLQSubproblemAdmissible ε θ₀ θ₁ t₁
      (fun s ↦ θ₀ + minTimeLQControl ε θ₀ θ₁ 0 * s) (minTimeLQControl ε θ₀ θ₁) := by
    simpa only [minTimeLQControl_def] using
      isLQSubproblemAdmissible_linear ε θ₀ θ₁ t₁ (if θ₀ < θ₁ then ε else -ε) ht₁_pos.le
        (by split_ifs <;> exact ⟨by linarith, by linarith⟩)
        (by rw [← hdiv_eq, div_mul_cancel₀ _ ht₁_pos.ne']; ring)
  have hcost_star : (∫ s in (0 : ℝ)..t₁, minTimeLQControl ε θ₀ θ₁ s ^ 2) = ε * |θ₁ - θ₀| := by
    simp_rw [show ∀ s, minTimeLQControl ε θ₀ θ₁ s ^ 2 = ε ^ 2 from fun s ↦ by
      rw [minTimeLQControl_apply]; split_ifs <;> ring]
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    dsimp only [t₁]; field_simp [hε.ne']
  refine ⟨hadm_star, hcost_star, fun hadm ↦ ?_⟩
  obtain ⟨hle, hiff⟩ := div_le_integral_sq_of_isLQSubproblemAdmissible ht₁_pos hadm
  rw [hval_eq] at hle hiff; refine ⟨hle, hiff.trans ?_⟩; simp_rw [minTimeLQControl_apply, hdiv_eq]

/-- **Free-horizon penalized energy-plus-time optimality.** -/
theorem penalizedMinEnergy_freeHorizon_optimal {A ε θ₀ θ₁ : ℝ}
    (hA : 0 < A) (hε : 0 < ε) (hne : θ₀ ≠ θ₁) :
    let t_star := |θ₁ - θ₀| / ε
    (∫ s in (0 : ℝ)..t_star, (A * minTimeLQControl ε θ₀ θ₁ s ^ 2 + A * ε ^ 2)) =
        2 * A * ε * |θ₁ - θ₀| ∧
      ∀ {T : ℝ} {θ u : ℝ → ℝ}, IsLQSubproblemAdmissible ε θ₀ θ₁ T θ u →
        (2 * A * ε * |θ₁ - θ₀| ≤ ∫ s in (0 : ℝ)..T, (A * u s ^ 2 + A * ε ^ 2)) ∧
          ((∫ s in (0 : ℝ)..T, (A * u s ^ 2 + A * ε ^ 2)) = 2 * A * ε * |θ₁ - θ₀| ↔
            T = t_star ∧ ∀ᵐ s ∂volume.restrict (Icc 0 T), u s = minTimeLQControl ε θ₀ θ₁ s) := by
  intro t_star; set c := if θ₀ < θ₁ then ε else -ε
  have hc_sq : c ^ 2 = ε ^ 2 := by dsimp only [c]; split_ifs <;> ring
  have hc_mul_diff : c * (θ₁ - θ₀) = ε * |θ₁ - θ₀| := by
    dsimp only [c]; rcases hne.lt_or_gt with hlt | hgt
    · simp only [hlt, ↓reduceIte, abs_of_pos (sub_pos.mpr hlt)]
    · have hnot : ¬ θ₀ < θ₁ := not_lt.mpr hgt.le
      simp only [hnot, ↓reduceIte, abs_of_neg (sub_neg.mpr hgt)]; ring
  have hstar_val : (∫ s in (0 : ℝ)..t_star, (A * minTimeLQControl ε θ₀ θ₁ s ^ 2 + A * ε ^ 2)) =
      2 * A * ε * |θ₁ - θ₀| := by
    rw [show (fun s ↦ A * minTimeLQControl ε θ₀ θ₁ s ^ 2 + A * ε ^ 2) = fun _ ↦ 2 * A * ε ^ 2 by
        funext s; rw [minTimeLQControl_apply]; change A * c ^ 2 + A * ε ^ 2 = _; rw [hc_sq]; ring,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    dsimp only [t_star]; field_simp [hε.ne']
  refine ⟨hstar_val, fun {T θ u} hadm ↦ ?_⟩
  have hu_int := (intervalIntegrable_iff_integrableOn_Icc_of_le hadm.1).mpr hadm.integrableOn
  have hsq_int := (intervalIntegrable_iff_integrableOn_Icc_of_le hadm.1).mpr hadm.2.1.integrable_sq
  have hdiff_int : IntervalIntegrable (fun s ↦ (u s - c) ^ 2) volume 0 T :=
    ((hsq_int.sub (hu_int.const_mul (2 * c))).add (intervalIntegrable_const (c := c ^ 2))).congr
      fun _ _ ↦ by ring
  have hid : (∫ s in (0 : ℝ)..T, (A * u s ^ 2 + A * ε ^ 2)) =
      A * (∫ s in (0 : ℝ)..T, (u s - c) ^ 2) + 2 * A * ε * |θ₁ - θ₀| := by
    rw [show (fun s ↦ A * u s ^ 2 + A * ε ^ 2) = fun s ↦ A * (u s - c) ^ 2 + 2 * A * c * u s by
        funext s; rw [← hc_sq]; ring,
      intervalIntegral.integral_add (hdiff_int.const_mul A) (hu_int.const_mul (2 * A * c)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hadm.integral_control_eq, show 2 * A * c * (θ₁ - θ₀) = 2 * A * (c * (θ₁ - θ₀)) by ring,
      hc_mul_diff]; ring
  have hnonneg : 0 ≤ ∫ s in (0 : ℝ)..T, (u s - c) ^ 2 :=
    intervalIntegral.integral_nonneg hadm.1 fun _ _ ↦ sq_nonneg _
  refine ⟨by nlinarith, ⟨fun heq ↦ ?_, fun ⟨_, hae⟩ ↦ ?_⟩⟩
  · have hzero_Icc : (∫ s in Icc 0 T, (u s - c) ^ 2) = 0 := by
      rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hadm.1]
      nlinarith
    have hint_Icc := (intervalIntegrable_iff_integrableOn_Icc_of_le hadm.1).mp hdiff_int
    have hae_u : ∀ᵐ s ∂volume.restrict (Icc 0 T), u s = c := by
      filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_Icc).mp hzero_Icc]
        with s hs using sub_eq_zero.mp (sq_eq_zero_iff.mp hs)
    have hcongr_u : ∀ᵐ s, s ∈ uIoc 0 T → u s = c := by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hae_u] with s hs hm
      rw [uIoc_of_le hadm.1] at hm; exact hs ⟨hm.1.le, hm.2⟩
    have hint_c : θ₁ - θ₀ = T * c := by
      rw [← hadm.integral_control_eq, intervalIntegral.integral_congr_ae hcongr_u,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have hT_eq : T = t_star := by
      have hm : (θ₁ - θ₀) * c = T * c * c := congrArg (· * c) hint_c
      have h1 : (θ₁ - θ₀) * c = ε * |θ₁ - θ₀| := by linarith [hc_mul_diff]
      have h2 : T * c * c = T * ε ^ 2 := by rw [mul_assoc, ← sq, hc_sq]
      rw [h1, h2] at hm; dsimp only [t_star]; rw [eq_div_iff hε.ne']; nlinarith [hε]
    exact ⟨hT_eq, by filter_upwards [hae_u] with s hs; simpa only [minTimeLQControl_apply] using hs⟩
  · rw [hid]
    have hcongr0 : ∀ᵐ s, s ∈ uIoc 0 T → (u s - c) ^ 2 = 0 := by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hae] with s hs hm
      rw [uIoc_of_le hadm.1] at hm
      have hsc : u s = c := by simpa only [minTimeLQControl_apply] using hs ⟨hm.1.le, hm.2⟩
      rw [hsc, sub_self, zero_pow two_ne_zero]
    rw [intervalIntegral.integral_congr_ae hcongr0, intervalIntegral.integral_zero, mul_zero,
      zero_add]

end MinEnergyCase

end Papers.arxiv_1903_00557

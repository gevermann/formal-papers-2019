module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angelia Nedich, Ion Necoara, "Random
   minibatch subgradient algorithms for convex problems with functional constraints",
   arXiv:1903.02117 (v2), https://arxiv.org/abs/1903.02117, DOI:
   https://doi.org/10.1007/s00245-019-09609-7. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1903_02117.Problem
public import Papers.arxiv_1903_02117.ParallelDet

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator

/-!
# Parallel Minibatch Subgradient Algorithm: Conditional Expectation and Convergence Rates

Stochastic convergence analysis of the parallel random minibatch subgradient method on
`EuclideanSpace ℝ (Fin n)`, formalized under standard Lean axioms.

## Main declarations

- **Conditional regularity & integrability**: `integrable_norm_sub_sq_of_mem_Y`,
  `integrable_infDist_sq_of_mem_Y`, `integrable_infDist_of_mem_Y`,
  `integrable_f_metricProj_sub_optVal_of_mem_Y`, `integrable_abs_f_sub_optVal_of_mem_Y`,
  `sq_integral_le_integral_sq`, `condExp_posPart_sq_iterate_ge`.
- **Lemma 1 & Theorem 1**: `lema_c`, `condExp_infDist_sq_le_one_sub_qN_mul`, `thm_exp_basic`.
- **Weighted averages & telescoping engine**: `sumSqSucc`, `sumSqSucc_def`, `sumSqSucc_pos`,
  `sumSqSucc_ge_cube`, `sumSqSucc_div_succ_ge`, `parWeight`, `parWeight_def`, `parWeight_nonneg`,
  `sum_parWeight_eq_one`, `weightedAvgX`, `weightedAvgX_def`, `weightedAvgX_mem_Y`,
  `weightedAvgX_meas`, `weightedAvgW`, `weightedAvgW_def`, `weightedAvgW_mem_feasibleSet`,
  `weightedAvgW_meas`, `weighted_avg_recurrence_of_step_ineq`, `weighted_avg_recurrence_from_two`.
- **Parallel weighted recurrence & Theorem 2**: `parallel_weighted_recurrence`,
  `theorem_mainparalg_explicit`, `theorem_mainparalg`.

## Source correspondence

Read against `random-projection_rate_final.tex` (`arXiv:1903.02117v2`, lines 253–276 and
492–660): Lemma 1 (`lema_c`), Theorem 1 (`thm_exp_basic`), Eq. (24) (`sumSqSucc`, `parWeight`,
`weightedAvgX`, `weightedAvgW`), Eq. (26) (`weighted_avg_recurrence_of_step_ineq`,
`weighted_avg_recurrence_from_two`, `parallel_weighted_recurrence`), and Theorem 2
(`theorem_mainparalg_explicit`, `theorem_mainparalg`).

## Formalization notes

In `random-projection_rate_final.tex` (`arXiv:1903.02117v2`, lines 567–579): with
`γ_k = 2 / (k + 1)` and `α_k = 4 / (μ * (k + 1))`, lines 570–572 state `γ_k ≤ 2 / 3` and
`1 - γ_k ≥ 1 / 3` for all `k ≥ 1`, which fails at `k = 1` (`γ_1 = 1`, `1 - γ_1 = 0`). For
`k ≥ 2`, `γ_k ≤ 2 / 3` holds and Theorem 1 applies; combining a direct `k = 1` bound
`(38 / 3) * (Mf ^ 2 / μ ^ 2)` with `k ≥ 2` telescoping proves Theorem 2 for all `t ≥ 1`.
`lema_c` assumes `0 < N` and `(Y \ feasibleSet Y g).Nonempty`, and is decoupled from `f`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped InnerProductSpace MeasureTheory Topology

namespace Papers.arxiv_1903_02117

/-! ### 1. Conditional regularity bridge, integrability, and Cauchy–Schwarz -/

section PrivateHelpers
variable {n : ℕ} {𝒜 : Type*} {Y : Set (EuclideanSpace ℝ (Fin n))}
  {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : 𝒜 → EuclideanSpace ℝ (Fin n) → ℝ} {μ Mf Mg : ℝ}

private lemma infDist_le_radius_of_mem_Y (hAssump : IsProblemAssumption Y f g μ Mf Mg)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Y) :
    Metric.infDist y (feasibleSet Y g) ≤ 2 * Mf / μ := by
  obtain ⟨xStar, hxStar⟩ := hAssump.nonempty_optSet
  calc Metric.infDist y (feasibleSet Y g) ≤ dist y xStar :=
        Metric.infDist_le_dist_of_mem (mem_optSet_iff.mp hxStar).1
    _ = ‖y - xStar‖ := dist_eq_norm y xStar
    _ ≤ 2 * Mf / μ := norm_sub_opt_le_of_mem hAssump hy hxStar

private lemma posPart_g_le_bound_of_mem_Y (hAssump : IsProblemAssumption Y f g μ Mf Mg) (ω : 𝒜)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Y) : posPart (g ω y) ≤ Mg * (2 * Mf / μ) :=
  (posPart_g_le_mg_mul_infDist hAssump.isClosed_Y hAssump.convex_Y hAssump.nonempty_feasibleSet
    hAssump.convexOn_g (hAssump.hasBoundedSubgradOn_g ω) hy).trans
    (mul_le_mul_of_nonneg_left (infDist_le_radius_of_mem_Y hAssump hy) hAssump.mg_pos.le)

end PrivateHelpers

section IntegrabilityHelpers
variable {n : ℕ} {𝒜 Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω}
  {Y : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {g : 𝒜 → EuclideanSpace ℝ (Fin n) → ℝ} {μ Mf Mg : ℝ} [IsFiniteMeasure P]

/-- For an `AEStronglyMeasurable` map `v` taking values in `Y`, `s ↦ ‖v s - z‖ ^ 2` is
integrable for any finite measure `P` and reference vector `z`. -/
theorem integrable_norm_sub_sq_of_mem_Y (hAssump : IsProblemAssumption Y f g μ Mf Mg)
    {v : Ω → EuclideanSpace ℝ (Fin n)} (hvY : ∀ s, v s ∈ Y)
    (hv_meas : AEStronglyMeasurable v P) (z : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun s ↦ ‖v s - z‖ ^ 2) P := by
  obtain ⟨xStar, hxStar⟩ := hAssump.nonempty_optSet
  refine Integrable.of_bound ((((continuous_id.sub continuous_const).norm).pow
    2).comp_aestronglyMeasurable hv_meas) ((2 * Mf / μ + ‖xStar - z‖) ^ 2)
    (Eventually.of_forall fun s ↦ ?_)
  have hnorm : ‖v s - z‖ ≤ 2 * Mf / μ + ‖xStar - z‖ := (norm_sub_le_norm_sub_add_norm_sub
    (v s) xStar z).trans (add_le_add (norm_sub_opt_le_of_mem hAssump (hvY s) hxStar) le_rfl)
  rw [Real.norm_eq_abs, abs_sq]; exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2

/-- For an `AEStronglyMeasurable` map `v` taking values in `Y`,
`s ↦ Metric.infDist (v s) (feasibleSet Y g) ^ 2` is integrable for any finite measure `P`. -/
theorem integrable_infDist_sq_of_mem_Y (hAssump : IsProblemAssumption Y f g μ Mf Mg)
    {v : Ω → EuclideanSpace ℝ (Fin n)} (hvY : ∀ s, v s ∈ Y) (hv_meas : AEStronglyMeasurable v P) :
    Integrable (fun s ↦ Metric.infDist (v s) (feasibleSet Y g) ^ 2) P :=
  Integrable.of_bound (((Metric.lipschitz_infDist_pt (feasibleSet Y g)).continuous.pow
    2).comp_aestronglyMeasurable hv_meas) ((2 * Mf / μ) ^ 2) (Eventually.of_forall fun s ↦ by
    rw [Real.norm_eq_abs, abs_sq]
    exact pow_le_pow_left₀ Metric.infDist_nonneg (infDist_le_radius_of_mem_Y hAssump (hvY s)) 2)

/-- For an `AEStronglyMeasurable` map `v` taking values in `Y`,
`s ↦ Metric.infDist (v s) (feasibleSet Y g)` is integrable for any finite measure `P`. -/
theorem integrable_infDist_of_mem_Y (hAssump : IsProblemAssumption Y f g μ Mf Mg)
    {v : Ω → EuclideanSpace ℝ (Fin n)} (hvY : ∀ s, v s ∈ Y) (hv_meas : AEStronglyMeasurable v P) :
    Integrable (fun s ↦ Metric.infDist (v s) (feasibleSet Y g)) P :=
  Integrable.of_bound
    ((Metric.lipschitz_infDist_pt (feasibleSet Y g)).continuous.comp_aestronglyMeasurable hv_meas)
    (2 * Mf / μ) (Eventually.of_forall fun s ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg Metric.infDist_nonneg]
      exact infDist_le_radius_of_mem_Y hAssump (hvY s))

private lemma integrable_f_sub_optVal_of_mem_Y (hAssump : IsProblemAssumption Y f g μ Mf Mg)
    {w : Ω → EuclideanSpace ℝ (Fin n)} (hwY : ∀ s, w s ∈ Y) (hw_meas : AEStronglyMeasurable w P) :
    Integrable (fun s ↦ f (w s) - optVal Y f g) P := by
  obtain ⟨xStar, hxStar⟩ := hAssump.nonempty_optSet
  refine Integrable.of_bound (((convexOn_univ_continuous hAssump.convexOn_f).sub
    continuous_const).comp_aestronglyMeasurable hw_meas) (Mf * (2 * Mf / μ))
    (Eventually.of_forall fun s ↦ ?_)
  rw [Real.norm_eq_abs, (mem_optSet_iff.mp hxStar).2.symm]
  exact (abs_sub_le_of_hasBoundedSubgradOn hAssump.convexOn_f hAssump.hasBoundedSubgradOn_f
    (hwY s) (feasibleSet_subset_Y Y g (mem_optSet_iff.mp hxStar).1)).trans
    (mul_le_mul_of_nonneg_left (norm_sub_opt_le_of_mem hAssump (hwY s) hxStar) hAssump.mf_pos.le)

/-- For an `AEStronglyMeasurable` map `x`, `s ↦ f (Π_X[x s]) - optVal Y f g` is integrable. -/
theorem integrable_f_metricProj_sub_optVal_of_mem_Y (hAssump : IsProblemAssumption Y f g μ Mf Mg)
    {x : Ω → EuclideanSpace ℝ (Fin n)} (hx_meas : AEStronglyMeasurable x P) :
    Integrable (fun s ↦ f (Optimization.metricProj (feasibleSet Y g) (x s)) - optVal Y f g) P :=
  integrable_f_sub_optVal_of_mem_Y hAssump
    (fun s ↦ feasibleSet_subset_Y Y g (metricProj_feasibleSet_mem hAssump.isClosed_Y
      hAssump.convex_Y hAssump.nonempty_feasibleSet hAssump.convexOn_g (x s)))
    ((Optimization.continuous_metricProj (feasibleSet Y g)).comp_aestronglyMeasurable hx_meas)

/-- For an `AEStronglyMeasurable` map `x` taking values in `Y`, `s ↦ |f (x s) - optVal Y f g|`
is integrable for any finite measure `P`. -/
theorem integrable_abs_f_sub_optVal_of_mem_Y (hAssump : IsProblemAssumption Y f g μ Mf Mg)
    {x : Ω → EuclideanSpace ℝ (Fin n)} (hxY : ∀ s, x s ∈ Y) (hx_meas : AEStronglyMeasurable x P) :
    Integrable (fun s ↦ |f (x s) - optVal Y f g|) P :=
  (integrable_f_sub_optVal_of_mem_Y hAssump hxY hx_meas).abs

private lemma integrable_sub_norm_and_sq_of_mem_Y (hAssump : IsProblemAssumption Y f g μ Mf Mg)
    {w z : Ω → EuclideanSpace ℝ (Fin n)} (hwY : ∀ s, w s ∈ Y) (hzY : ∀ s, z s ∈ Y)
    (hw_meas : AEStronglyMeasurable w P) (hz_meas : AEStronglyMeasurable z P) :
    Integrable (fun s ↦ ‖w s - z s‖) P ∧ Integrable (fun s ↦ ‖w s - z s‖ ^ 2) P := by
  obtain ⟨xStar, hxStar⟩ := hAssump.nonempty_optSet
  have hsub := hw_meas.sub hz_meas; have hbd : ∀ s, ‖w s - z s‖ ≤ 4 * Mf / μ := fun s ↦ by
    have h1 := norm_sub_le (w s - xStar) (z s - xStar)
    rw [show (w s - xStar) - (z s - xStar) = w s - z s by abel_nf] at h1
    exact h1.trans ((add_le_add (norm_sub_opt_le_of_mem hAssump (hwY s) hxStar)
      (norm_sub_opt_le_of_mem hAssump (hzY s) hxStar)).trans_eq (by ring))
  exact ⟨Integrable.of_bound (continuous_norm.comp_aestronglyMeasurable hsub) (4 * Mf / μ)
      (Eventually.of_forall fun s ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hbd s),
    Integrable.of_bound ((continuous_norm.pow 2).comp_aestronglyMeasurable hsub) ((4 * Mf / μ) ^ 2)
      (Eventually.of_forall fun s ↦ by
        rw [Real.norm_eq_abs, abs_sq]; exact pow_le_pow_left₀ (norm_nonneg _) (hbd s) 2)⟩

end IntegrabilityHelpers

/-- Jensen/Cauchy–Schwarz inequality for probability measures:
`(∫ s, h s ∂P) ^ 2 ≤ ∫ s, h s ^ 2 ∂P`. -/
theorem sq_integral_le_integral_sq {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P] {h : Ω → ℝ}
    (hh1 : Integrable h P) (hh2 : Integrable (fun s ↦ h s ^ 2) P) :
    (∫ s, h s ∂P) ^ 2 ≤ ∫ s, h s ^ 2 ∂P := by
  set m : ℝ := ∫ t, h t ∂P
  have hint_sq : Integrable (fun s ↦ h s ^ 2 - (2 * m) * h s) P := hh2.sub (hh1.const_mul (2 * m))
  have hnn : 0 ≤ ∫ s, ((h s ^ 2 - (2 * m) * h s) + m ^ 2) ∂P := integral_nonneg fun s ↦ by
    rw [show (h s ^ 2 - (2 * m) * h s) + m ^ 2 = (h s - m) ^ 2 by ring]; exact sq_nonneg _
  rw [integral_add hint_sq (integrable_const (m ^ 2)), integral_sub hh2 (hh1.const_mul (2 * m)),
    integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul] at hnn; linarith

private noncomputable def approxPick {Ω E : Type*} [PseudoMetricSpace E]
    (y₀ : E) (ε : ℝ) : List E → (Ω → E) → Ω → E
  | [], _ => fun _ ↦ y₀
  | y :: ys, v => fun s ↦ if dist (v s) y < ε then y else approxPick y₀ ε ys v s

private lemma approxPick_mem_of_mem {Ω E : Type*} [PseudoMetricSpace E]
    {S : Finset E} {y₀ : E} (hy₀ : y₀ ∈ S) (ε : ℝ) :
    ∀ (L : List E), (∀ y ∈ L, y ∈ S) → ∀ (v : Ω → E) (s : Ω), approxPick y₀ ε L v s ∈ S
  | [], _, _, _ => hy₀
  | y :: ys, hL, v, s => by
    dsimp [approxPick]; split_ifs
    · exact hL y List.mem_cons_self
    · exact approxPick_mem_of_mem hy₀ ε ys (fun z hz ↦ hL z (List.mem_cons_of_mem y hz)) v s

private lemma approxPick_dist_lt {Ω E : Type*} [PseudoMetricSpace E] (y₀ : E) (ε : ℝ) :
    ∀ (L : List E) (v : Ω → E) (s : Ω),
      (∃ y ∈ L, dist (v s) y < ε) → dist (v s) (approxPick y₀ ε L v s) < ε
  | [], _, _, ⟨_, hy, _⟩ => by simp at hy
  | y :: ys, v, s, ⟨z, hz, hlt⟩ => by
    dsimp [approxPick]; split_ifs with hcur
    · exact hcur
    · rcases List.mem_cons.mp hz with rfl | hmem
      · exact absurd hlt hcur
      · exact approxPick_dist_lt y₀ ε ys v s ⟨z, hmem, hlt⟩

private lemma measurableSet_approxPick_eq {Ω E : Type*} {m : MeasurableSpace Ω}
    [PseudoMetricSpace E] (y₀ : E) (ε : ℝ) {v : Ω → E} (hv : StronglyMeasurable[m] v) (z : E) :
    ∀ L : List E, MeasurableSet[m] {s : Ω | approxPick y₀ ε L v s = z}
  | [] => by by_cases h : y₀ = z <;> simp [approxPick, h]
  | y :: ys => by
    have hdm : MeasurableSet[m] {s : Ω | dist (v s) y < ε} := measurableSet_lt
      ((continuous_id.dist continuous_const).comp_stronglyMeasurable hv).measurable measurable_const
    rw [show {s : Ω | approxPick y₀ ε (y :: ys) v s = z} = ({s : Ω | dist (v s) y < ε} ∩
        {s : Ω | y = z}) ∪ ({s : Ω | dist (v s) y < ε}ᶜ ∩
        {s : Ω | approxPick y₀ ε ys v s = z}) by
      ext s; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
      by_cases hlt : dist (v s) y < ε <;> simp [approxPick, hlt]]
    exact (hdm.inter (by by_cases h : y = z <;> simp [h])).union
      (hdm.compl.inter (measurableSet_approxPick_eq y₀ ε hv z ys))

private lemma aestronglyMeasurable_finset_sum {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure[m₀] Ω} {ι : Type*} (S : Finset ι) (F : ι → Ω → ℝ)
    (hF : ∀ i ∈ S, AEStronglyMeasurable (F i) P) :
    AEStronglyMeasurable (fun s ↦ ∑ i ∈ S, F i s) P := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [aestronglyMeasurable_const]
  | @insert a s ha ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a s, F i x) = F a + fun x ↦ ∑ i ∈ s, F i x from
      funext fun x ↦ Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

private lemma condExp_finsetSum_apply {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    {P : Measure[m₀] Ω} {ι : Type*} (S : Finset ι) (F : ι → Ω → ℝ)
    (hF : ∀ i ∈ S, Integrable (F i) P) :
    P[fun s ↦ ∑ i ∈ S, F i s | m] =ᵐ[P] fun s ↦ ∑ i ∈ S, P[F i | m] s := by
  have h := condExp_finsetSum hF m
  rw [show (∑ i ∈ S, F i) = fun s ↦ ∑ i ∈ S, F i s from funext fun _ ↦ Finset.sum_apply _ _ _]
    at h
  filter_upwards [h] with s hs; simpa only [Finset.sum_apply] using hs

private lemma ae_ball_finset {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω}
    {ι : Type*} (S : Finset ι) {p : ι → Ω → Prop} (hp : ∀ i ∈ S, ∀ᵐ s ∂P, p i s) :
    ∀ᵐ s ∂P, ∀ i ∈ S, p i s := by
  classical
  induction S using Finset.induction_on with
  | empty => exact Eventually.of_forall fun _ _ hi ↦ by simp at hi
  | @insert a s ha ih =>
    filter_upwards [hp a (Finset.mem_insert_self a s),
      ih fun i hi ↦ hp i (Finset.mem_insert_of_mem hi)] with x hx1 hx2 i hi
    rcases Finset.mem_insert.mp hi with rfl | his <;> [exact hx1; exact hx2 i his]

section PrivateLipschitz
variable {n : ℕ} {𝒜 : Type*} {Y : Set (EuclideanSpace ℝ (Fin n))}
  {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : 𝒜 → EuclideanSpace ℝ (Fin n) → ℝ} {μ Mf Mg : ℝ}

private lemma compact_ball_cover_Y (hAssump : IsProblemAssumption Y f g μ Mf Mg) (ε : ℝ)
    (hε : 0 < ε) : ∃ S : Finset (EuclideanSpace ℝ (Fin n)), S.Nonempty ∧
      (↑S : Set (EuclideanSpace ℝ (Fin n))) ⊆ Y ∧ Y ⊆ ⋃ y ∈ S, Metric.ball y ε := by
  obtain ⟨_, hSY, hSfin, hScov⟩ := (isCompact_Y_of_isProblemAssumption
    hAssump).elim_finite_subcover_image (fun y _ ↦ Metric.isOpen_ball)
    fun y hy ↦ Set.mem_biUnion hy (Metric.mem_ball_self hε)
  let S := hSfin.toFinset; have hS_cov : Y ⊆ ⋃ y ∈ S, Metric.ball y ε := fun y hy ↦ by
    obtain ⟨z, hz, hzb⟩ := by simpa only [Set.mem_iUnion, exists_prop] using hScov hy
    exact Set.mem_iUnion₂.mpr ⟨z, hSfin.mem_toFinset.mpr hz, hzb⟩
  obtain ⟨yex, hyex⟩ := hAssump.nonempty_Y; obtain ⟨y₀, hy₀, _⟩ := Set.mem_iUnion₂.mp (hS_cov hyex)
  exact ⟨S, ⟨y₀, hy₀⟩, fun y hy ↦ hSY (hSfin.mem_toFinset.mp hy), hS_cov⟩

private lemma lip_posPart_sq_on_Y (hAssump : IsProblemAssumption Y f g μ Mf Mg) (ω : 𝒜)
    {y₁ y₂ : EuclideanSpace ℝ (Fin n)} (hy₁ : y₁ ∈ Y) (hy₂ : y₂ ∈ Y) :
    |posPart (g ω y₁) ^ 2 - posPart (g ω y₂) ^ 2| ≤ (2 * Mg ^ 2 * (2 * Mf / μ)) * dist y₁ y₂ := by
  have hpdiff := (abs_posPart_sub_le _ _).trans (abs_sub_le_of_hasBoundedSubgradOn
    (hAssump.convexOn_g ω) (hAssump.hasBoundedSubgradOn_g ω) hy₁ hy₂)
  have hsum : |posPart (g ω y₁) + posPart (g ω y₂)| ≤ 2 * (Mg * (2 * Mf / μ)) := by
    rw [abs_of_nonneg (add_nonneg (posPart_nonneg _) (posPart_nonneg _))]
    linarith [posPart_g_le_bound_of_mem_Y hAssump ω hy₁, posPart_g_le_bound_of_mem_Y hAssump ω hy₂]
  have hmf := hAssump.mf_pos; have hmu := hAssump.mu_pos; have hmg := hAssump.mg_pos
  rw [show |posPart (g ω y₁) ^ 2 - posPart (g ω y₂) ^ 2| = |posPart (g ω y₁) + posPart (g ω y₂)| *
    |posPart (g ω y₁) - posPart (g ω y₂)| by rw [← abs_mul]; ring_nf, dist_eq_norm]
  exact (mul_le_mul hsum hpdiff (abs_nonneg _) (by positivity)).trans_eq (by ring)

private lemma lip_infDist_sq_on_Y (hAssump : IsProblemAssumption Y f g μ Mf Mg)
    {y₁ y₂ : EuclideanSpace ℝ (Fin n)} (hy₁ : y₁ ∈ Y) (hy₂ : y₂ ∈ Y) :
    |Metric.infDist y₁ (feasibleSet Y g) ^ 2 - Metric.infDist y₂ (feasibleSet Y g) ^ 2| ≤
      (2 * (2 * Mf / μ)) * dist y₁ y₂ := by
  have hsum : |Metric.infDist y₁ (feasibleSet Y g) + Metric.infDist y₂ (feasibleSet Y g)| ≤
      2 * (2 * Mf / μ) := by
    rw [abs_of_nonneg (add_nonneg Metric.infDist_nonneg Metric.infDist_nonneg)]
    linarith [infDist_le_radius_of_mem_Y hAssump hy₁, infDist_le_radius_of_mem_Y hAssump hy₂]
  have hdiff : |Metric.infDist y₁ (feasibleSet Y g) - Metric.infDist y₂ (feasibleSet Y g)| ≤
      dist y₁ y₂ := abs_sub_le_iff.mpr
    ⟨by linarith [Metric.infDist_le_infDist_add_dist (x := y₁) (y := y₂) (s := feasibleSet Y g)],
     by linarith [Metric.infDist_le_infDist_add_dist (x := y₂) (y := y₁) (s := feasibleSet Y g),
       dist_comm y₂ y₁]⟩
  have hmf := hAssump.mf_pos; have hmu := hAssump.mu_pos
  rw [show |Metric.infDist y₁ (feasibleSet Y g) ^ 2 - Metric.infDist y₂ (feasibleSet Y g) ^ 2| =
    |Metric.infDist y₁ (feasibleSet Y g) + Metric.infDist y₂ (feasibleSet Y g)| *
      |Metric.infDist y₁ (feasibleSet Y g) - Metric.infDist y₂ (feasibleSet Y g)| by
      rw [← abs_mul]; ring_nf]
  exact mul_le_mul hsum hdiff (abs_nonneg _) (by positivity)

private lemma condExp_posPart_sq_approx_step {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    {P : Measure[m₀] Ω} {c : ℝ} (hm : m ≤ m₀) [IsProbabilityMeasure P]
    (hAssump : IsProblemAssumption Y f g μ Mf Mg) (ω_fun : Ω → 𝒜)
    {v₀ : Ω → EuclideanSpace ℝ (Fin n)} (hv₀_meas : StronglyMeasurable[m] v₀)
    (hv₀_Y : ∀ s, v₀ s ∈ Y) (hg_meas : ∀ y ∈ Y, AEStronglyMeasurable (fun s ↦ g (ω_fun s) y) P)
    (hreg : ∀ y ∈ Y, (fun _ ↦ Metric.infDist y (feasibleSet Y g) ^ 2) ≤ᵐ[P]
        fun s ↦ c * P[fun t ↦ (posPart (g (ω_fun t) y)) ^ 2 | m] s) (ε : ℝ) (hε : 0 < ε) :
    ∃ vk : Ω → EuclideanSpace ℝ (Fin n), (∀ s, vk s ∈ Y) ∧ (∀ s, dist (v₀ s) (vk s) < ε) ∧
      Integrable (fun s ↦ (posPart (g (ω_fun s) (vk s))) ^ 2) P ∧
      (fun s ↦ Metric.infDist (vk s) (feasibleSet Y g) ^ 2) ≤ᵐ[P]
        fun s ↦ c * P[fun t ↦ (posPart (g (ω_fun t) (vk t))) ^ 2 | m] s := by
  set R : ℝ := 2 * Mf / μ; obtain ⟨S, ⟨y₀, hy₀⟩, hSY, hScov⟩ := compact_ball_cover_Y hAssump ε hε
  let vk := approxPick y₀ ε S.toList v₀; have hvk_mem : ∀ s, vk s ∈ S := fun s ↦
    approxPick_mem_of_mem hy₀ ε S.toList (fun _ hy ↦ Finset.mem_toList.mp hy) v₀ s
  have hvk_dist : ∀ s, dist (v₀ s) (vk s) < ε := fun s ↦ by
    obtain ⟨y, hyS, hy_dist⟩ := Set.mem_iUnion₂.mp (hScov (hv₀_Y s))
    exact approxPick_dist_lt y₀ ε S.toList v₀ s ⟨y, Finset.mem_toList.mpr hyS, hy_dist⟩
  let hfun : EuclideanSpace ℝ (Fin n) → Ω → ℝ := fun y s ↦ (posPart (g (ω_fun s) y)) ^ 2
  have hhfun_int : ∀ y ∈ Y, Integrable (hfun y) P := fun y hy ↦ Integrable.of_bound
    (((continuous_id.max continuous_const).pow 2).comp_aestronglyMeasurable (hg_meas y hy))
    ((Mg * R) ^ 2) (Eventually.of_forall fun s ↦ by
      dsimp [hfun]; rw [abs_sq]
      exact pow_le_pow_left₀ (posPart_nonneg _) (posPart_g_le_bound_of_mem_Y hAssump _ hy) 2)
  have hvk_sum : ∀ s, hfun (vk s) s = ∑ y ∈ S, ({t : Ω | vk t = y}).indicator (hfun y) s :=
    fun s ↦ ((Finset.sum_eq_single (vk s) (fun _ _ h ↦ Set.indicator_of_notMem (by simp [h.symm]) _)
      (fun h ↦ absurd (hvk_mem s) h)).trans
      (Set.indicator_of_mem (rfl : s ∈ {t : Ω | vk t = vk s}) _)).symm
  have hvk_int : Integrable (fun s ↦ hfun (vk s) s) P := Integrable.of_bound (by
    simp_rw [hvk_sum]; exact aestronglyMeasurable_finset_sum S _ fun y hy ↦
      (hhfun_int y (hSY hy)).aestronglyMeasurable.indicator
        (hm _ (measurableSet_approxPick_eq y₀ ε hv₀_meas y S.toList))) ((Mg * R) ^ 2)
    (Eventually.of_forall fun s ↦ by
      dsimp [hfun]; rw [abs_sq]; exact pow_le_pow_left₀ (posPart_nonneg _)
        (posPart_g_le_bound_of_mem_Y hAssump _ (hSY (hvk_mem s))) 2)
  have hce_sum : P[fun t ↦ hfun (vk t) t | m] =ᵐ[P]
      fun s ↦ ∑ y ∈ S, ({t : Ω | vk t = y}).indicator (P[hfun y | m]) s := by
    have h1 := condExp_congr_ae (m := m) (μ := P) (Eventually.of_forall hvk_sum)
    have h2 := condExp_finsetSum_apply (m := m) S (fun y ↦ ({u : Ω | vk u = y}).indicator (hfun y))
      fun y hy ↦ (hhfun_int y (hSY hy)).indicator
        (hm _ (measurableSet_approxPick_eq y₀ ε hv₀_meas y S.toList))
    have h3 : ∀ y ∈ S, P[({u : Ω | vk u = y}).indicator (hfun y) | m] =ᵐ[P]
        ({u : Ω | vk u = y}).indicator (P[hfun y | m]) := fun y hy ↦ condExp_indicator
      (hhfun_int y (hSY hy)) (measurableSet_approxPick_eq y₀ ε hv₀_meas y S.toList)
    filter_upwards [h1, h2, ae_ball_finset S h3] with s hs1 hs2 hs3
    rw [hs1, hs2]; exact Finset.sum_congr rfl fun y hy ↦ hs3 y hy
  refine ⟨vk, fun s ↦ hSY (hvk_mem s), hvk_dist, hvk_int, ?_⟩
  filter_upwards [hce_sum, ae_ball_finset S fun y hy ↦ hreg y (hSY hy)] with s hs_ce hs_reg
  have hsum_s : P[fun t ↦ hfun (vk t) t | m] s = P[hfun (vk s) | m] s := by
    rw [hs_ce, Finset.sum_eq_single (vk s)
      (fun _ _ h ↦ Set.indicator_of_notMem (by simp [h.symm]) _)
      (fun h ↦ absurd (hvk_mem s) h), Set.indicator_of_mem (rfl : s ∈ {t : Ω | vk t = vk s})]
  rw [hsum_s]; exact hs_reg (vk s) (hvk_mem s)

end PrivateLipschitz

/-- Conditional regularity transfer from fixed points `y ∈ Y` to any `m`-measurable iterate
`v : Ω → EuclideanSpace ℝ (Fin n)` taking values in `Y`. Proves both integrability of
`s ↦ (posPart (g (ω_fun s) (v s))) ^ 2` and the `P`-a.e. conditional expectation inequality. -/
theorem condExp_posPart_sq_iterate_ge {n : ℕ} {𝒜 Ω : Type*} {m m₀ : MeasurableSpace Ω}
    {P : Measure[m₀] Ω} {Y : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : 𝒜 → EuclideanSpace ℝ (Fin n) → ℝ}
    {μ Mf Mg c : ℝ} (hm : m ≤ m₀) [IsProbabilityMeasure P]
    (hAssump : IsProblemAssumption Y f g μ Mf Mg) (ω_fun : Ω → 𝒜) (hc : 0 < c)
    {v : Ω → EuclideanSpace ℝ (Fin n)} (hvY : ∀ s, v s ∈ Y) (hv_meas : AEStronglyMeasurable[m] v P)
    (hg_meas : ∀ y ∈ Y, AEStronglyMeasurable (fun s ↦ g (ω_fun s) y) P)
    (hreg : ∀ y ∈ Y, (fun _ ↦ Metric.infDist y (feasibleSet Y g) ^ 2) ≤ᵐ[P]
        fun s ↦ c * P[fun t ↦ (posPart (g (ω_fun t) y)) ^ 2 | m] s) :
    Integrable (fun s ↦ (posPart (g (ω_fun s) (v s))) ^ 2) P ∧
      (fun s ↦ Metric.infDist (v s) (feasibleSet Y g) ^ 2) ≤ᵐ[P]
        fun s ↦ c * P[fun t ↦ (posPart (g (ω_fun t) (v t))) ^ 2 | m] s := by
  set R : ℝ := 2 * Mf / μ
  have hR_pos : 0 < R := div_pos (mul_pos zero_lt_two hAssump.mf_pos) hAssump.mu_pos
  set v₀ : Ω → EuclideanSpace ℝ (Fin n) := fun s ↦ Optimization.metricProj Y (hv_meas.mk v s)
  have hv₀_meas : StronglyMeasurable[m] v₀ :=
    (Optimization.continuous_metricProj Y).comp_stronglyMeasurable hv_meas.stronglyMeasurable_mk
  have hv₀_Y : ∀ s, v₀ s ∈ Y := fun s ↦
    Optimization.metricProj_mem hAssump.nonempty_Y hAssump.isClosed_Y hAssump.convex_Y _
  have hv₀_ae : v =ᵐ[P] v₀ := by
    filter_upwards [hv_meas.ae_eq_mk] with s hs
    dsimp [v₀]; rw [← hs, Optimization.metricProj_eq_self (hvY s)]
  choose vk hvk_Y hvk_dist hvk_int hvk_reg using fun k : ℕ ↦ condExp_posPart_sq_approx_step
    hm hAssump ω_fun hv₀_meas hv₀_Y hg_meas hreg (1 / ((k : ℝ) + 1)) (by positivity)
  let hfun : EuclideanSpace ℝ (Fin n) → Ω → ℝ := fun y s ↦ (posPart (g (ω_fun s) y)) ^ 2
  have hC_nn : 0 ≤ 2 * Mg ^ 2 * R := mul_nonneg (mul_nonneg two_pos.le (sq_nonneg Mg)) hR_pos.le
  have hv₀_int : Integrable (fun s ↦ hfun (v₀ s) s) P := by
    refine Integrable.of_bound (aestronglyMeasurable_of_tendsto_ae atTop
        (fun k ↦ (hvk_int k).aestronglyMeasurable) (Eventually.of_forall fun s ↦ ?_))
      ((Mg * R) ^ 2) (Eventually.of_forall fun s ↦ by
        dsimp [hfun]; rw [abs_sq]; exact pow_le_pow_left₀ (posPart_nonneg _)
          (posPart_g_le_bound_of_mem_Y hAssump (ω_fun s) (hv₀_Y s)) 2)
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt (div_pos hε (by linarith : 0 < 2 * Mg ^ 2 * R + 1))
    refine ⟨K, fun k hk ↦ ?_⟩; rw [Real.dist_eq]
    have hlip := lip_posPart_sq_on_Y hAssump (ω_fun s) (hvk_Y k s) (hv₀_Y s); rw [dist_comm] at hlip
    have hbd := hlip.trans ((mul_le_mul_of_nonneg_left (hvk_dist k s).le hC_nn).trans
      (mul_le_mul_of_nonneg_left (by gcongr : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1)) hC_nn))
    have h2 := mul_lt_mul_of_pos_left hK
      (mul_pos (mul_pos two_pos (sq_pos_of_pos hAssump.mg_pos)) hR_pos)
    have h3 : (2 * Mg ^ 2 * R) * (ε / (2 * Mg ^ 2 * R + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith [hε]
    exact hbd.trans_lt (h2.trans_le h3)
  have hv_ae_eq : (fun s ↦ hfun (v₀ s) s) =ᵐ[P] fun s ↦ hfun (v s) s := by
    filter_upwards [hv₀_ae] with s hs; simp only [hfun, hs]
  have hv₀_reg_k : ∀ k : ℕ, ∀ᵐ s ∂P, Metric.infDist (v₀ s) (feasibleSet Y g) ^ 2 ≤
      c * P[fun t ↦ hfun (v₀ t) t | m] s + (2 * R + c * (2 * Mg ^ 2 * R)) * (1 / ((k : ℝ) + 1)) :=
    fun k ↦ by
      have hpt : ∀ t, hfun (vk k t) t ≤ hfun (v₀ t) t + (2 * Mg ^ 2 * R) * (1 / ((k : ℝ) + 1)) :=
        fun t ↦ by
          have hlip := lip_posPart_sq_on_Y hAssump (ω_fun t) (hvk_Y k t) (hv₀_Y t)
          rw [dist_comm] at hlip
          linarith [(le_abs_self _).trans hlip, mul_le_mul_of_nonneg_left (hvk_dist k t).le hC_nn]
      have hce_mono : P[fun t ↦ hfun (vk k t) t | m] ≤ᵐ[P] fun s ↦
          P[fun t ↦ hfun (v₀ t) t | m] s + (2 * Mg ^ 2 * R) * (1 / ((k : ℝ) + 1)) := by
        filter_upwards [condExp_mono (m := m) (hvk_int k)
            (hv₀_int.add (integrable_const ((2 * Mg ^ 2 * R) * (1 / ((k : ℝ) + 1)))))
            (Eventually.of_forall hpt),
          condExp_add hv₀_int (integrable_const ((2 * Mg ^ 2 * R) * (1 / ((k : ℝ) + 1)))) m] with
            s hs1 hs2
        rw [hs2, Pi.add_apply, condExp_const hm _] at hs1; exact hs1
      filter_upwards [hvk_reg k, hce_mono] with s hs1 hs2
      have hdist_le : Metric.infDist (v₀ s) (feasibleSet Y g) ^ 2 ≤
          Metric.infDist (vk k s) (feasibleSet Y g) ^ 2 + (2 * R) * (1 / ((k : ℝ) + 1)) := by
        linarith [(le_abs_self _).trans (lip_infDist_sq_on_Y hAssump (hv₀_Y s) (hvk_Y k s)),
          mul_le_mul_of_nonneg_left (hvk_dist k s).le (by linarith : 0 ≤ 2 * R)]
      nlinarith
  have hv₀_reg : (fun s ↦ Metric.infDist (v₀ s) (feasibleSet Y g) ^ 2) ≤ᵐ[P]
      fun s ↦ c * P[fun t ↦ hfun (v₀ t) t | m] s := by
    filter_upwards [ae_all_iff.mpr hv₀_reg_k] with s hs
    have htend := (tendsto_const_nhds (x := c * P[fun t ↦ hfun (v₀ t) t | m] s)).add
      ((tendsto_const_nhds (x := 2 * R + c * (2 * Mg ^ 2 * R))).mul
        tendsto_one_div_add_atTop_nhds_zero_nat)
    rw [mul_zero, add_zero] at htend; exact ge_of_tendsto htend (Eventually.of_forall hs)
  refine ⟨hv₀_int.congr hv_ae_eq, ?_⟩
  filter_upwards [hv₀_ae, hv₀_reg, condExp_congr_ae (m := m) hv_ae_eq] with s hs1 hs2 hs3
  rw [← hs1, hs3] at hs2; exact hs2

/-! ### 2. Lemma 1: lower bound on `c * Mg ^ 2` -/

/-- Lemma 1: under Assumption 1(a),(c) on `(Y, g)` and Assumption 2 (`HasCondRegularity`), if
`0 < N` and there exists an infeasible point `y ∈ Y \ feasibleSet Y g`, then `1 ≤ c * Mg ^ 2`. -/
theorem lema_c {n N : ℕ} {𝒜 Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω}
    {ℱ : Filtration ℕ m₀} {Y : Set (EuclideanSpace ℝ (Fin n))}
    {g : 𝒜 → EuclideanSpace ℝ (Fin n) → ℝ} {Mg c : ℝ} {ω : ℕ → Fin N → Ω → 𝒜}
    (hY_cl : IsClosed Y) (hY_cvx : Convex ℝ Y) (hne_feas : (feasibleSet Y g).Nonempty)
    (hg_cvx : ∀ ω', ConvexOn ℝ Set.univ (g ω'))
    (hg_bd : ∀ ω', Optimization.HasBoundedSubgradOn Y (g ω') Mg)
    (hReg : HasCondRegularity P ℱ Y g N ω c) [IsProbabilityMeasure P] (hN : 0 < N)
    (hne : (Y \ feasibleSet Y g).Nonempty) :
    1 ≤ c * Mg ^ 2 := by
  obtain ⟨y, hyY, hyX⟩ := hne; let i₀ : Fin N := ⟨0, hN⟩
  have hdist_pos : 0 < Metric.infDist y (feasibleSet Y g) := by
    rw [infDist_feasibleSet_eq_norm hY_cl hY_cvx hne_feas hg_cvx]
    refine norm_pos_iff.mpr fun hzero ↦ hyX ?_; rw [sub_eq_zero.mp hzero]
    exact metricProj_feasibleSet_mem hY_cl hY_cvx hne_feas hg_cvx y
  have hreg_y := hReg.infDist_sq_ae_le hyY (k := 1) le_rfl i₀; simp only [Nat.sub_self] at hreg_y
  have hce_le := condExp_le_nonneg_const (μ := P) (m := ℱ 0)
    (by positivity : 0 ≤ Mg ^ 2 * Metric.infDist y (feasibleSet Y g) ^ 2)
    (Eventually.of_forall fun t ↦ (pow_le_pow_left₀ (posPart_nonneg _)
      (posPart_g_le_mg_mul_infDist hY_cl hY_cvx hne_feas hg_cvx (hg_bd (ω 1 i₀ t)) hyY) 2).trans_eq
        (by ring))
  obtain ⟨s, hs1, hs2⟩ := (hreg_y.and hce_le).exists
  have hmul := hs1.trans (mul_le_mul_of_nonneg_left hs2 hReg.c_pos.le)
  exact le_of_mul_le_mul_right (by linarith) (sq_pos_of_pos hdist_pos)

/-! ### 3. Theorem 1: conditional expectation recurrence for the parallel algorithm -/

section TheoremOne

variable {n N : ℕ} {𝒜 Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω} {ℱ : Filtration ℕ m₀}
  {Y : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {g : 𝒜 → EuclideanSpace ℝ (Fin n) → ℝ} {μ Mf Mg c β : ℝ} {α : ℕ → ℝ}
  {sf : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {x v : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {ω : ℕ → Fin N → Ω → 𝒜}
  {z d : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin n)}

private lemma qN_bounds (hc : 0 < c) (hMg : 0 < Mg) {L : ℝ} (hL : L ∈ Set.Ioc (0 : ℝ) 1)
    (hcMgL : 1 < c * Mg ^ 2 * L) (hβ : β ∈ Set.Ioo (0 : ℝ) (2 / L)) :
    0 < β * (2 - β * L) / (c * Mg ^ 2) ∧ β * (2 - β * L) / (c * Mg ^ 2) < 1 := by
  have hβL : β * L < 2 := (lt_div_iff₀ hL.1).mp hβ.2
  have hnum_le : β * (2 - β * L) ≤ 1 / L := by
    have hsq : 0 ≤ L * (β - 1 / L) ^ 2 := mul_nonneg hL.1.le (sq_nonneg _)
    linarith [show 1 / L - L * (β - 1 / L) ^ 2 = β * (2 - β * L) by field_simp [hL.1.ne']; ring]
  exact ⟨div_pos (mul_pos hβ.1 (sub_pos.mpr hβL)) (mul_pos hc (sq_pos_of_pos hMg)),
    (div_lt_one (mul_pos hc (sq_pos_of_pos hMg))).mpr
      (hnum_le.trans_lt ((div_lt_iff₀ hL.1).mpr hcMgL))⟩

private lemma integrable_avg_posPart_sq
    {m : MeasurableSpace Ω} {ωk : Fin N → Ω → 𝒜} {vk : Ω → EuclideanSpace ℝ (Fin n)}
    (hbridge : ∀ i : Fin N, Integrable (fun s ↦ (posPart (g (ωk i s) (vk s))) ^ 2) P ∧
        (fun s ↦ Metric.infDist (vk s) (feasibleSet Y g) ^ 2) ≤ᵐ[P]
          fun s ↦ c * P[fun t ↦ (posPart (g (ωk i t) (vk t))) ^ 2 | m] s) :
    Integrable (fun s ↦ (1 / (N : ℝ)) * ∑ i : Fin N, (posPart (g (ωk i s) (vk s))) ^ 2) P := by
  rw [show (fun s ↦ (1 / (N : ℝ)) * ∑ i : Fin N, (posPart (g (ωk i s) (vk s))) ^ 2) =
    (1 / (N : ℝ)) • ∑ i : Fin N, fun s ↦ (posPart (g (ωk i s) (vk s))) ^ 2 by
      ext s; simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]]
  exact (integrable_finsetSum' Finset.univ fun i _ ↦ (hbridge i).1).smul _

/-- Conditional expectation distance contraction along a parallel trajectory `IsParallelTraj`
at step `k ≥ 1`: `P[dist^2(x_k, X) | ℱ (k - 1)] ≤ᵐ[P] (1 - q_N) * dist^2(v_k, X)`. -/
theorem condExp_infDist_sq_le_one_sub_qN_mul [IsProbabilityMeasure P]
    (hAssump : IsProblemAssumption Y f g μ Mf Mg) (hReg : HasCondRegularity P ℱ Y g N ω c)
    (hN : 0 < N) (hTraj : IsParallelTraj P ℱ Y f g α β sf x v ω z d)
    {k : ℕ} (hk : 1 ≤ k) {L : ℝ} (hL : L ∈ Set.Ioc (0 : ℝ) 1)
    (hL_ge : ∀ s, stepOverlapCoeff g (v k s) (fun i ↦ ω k i s) (fun i ↦ d k i s) ≤ L)
    (hβ : β ∈ Set.Ioo (0 : ℝ) (2 / L)) :
    let qN := β * (2 - β * L) / (c * Mg ^ 2)
    (fun s ↦ Metric.infDist (v k s) (feasibleSet Y g) ^ 2) ≤ᵐ[P]
        (fun s ↦ c * P[fun t ↦ (1 / (N : ℝ)) *
          ∑ i : Fin N, (posPart (g (ω k i t) (v k t))) ^ 2 | ℱ (k - 1)] s) ∧
      P[fun s ↦ Metric.infDist (x k s) (feasibleSet Y g) ^ 2 | ℱ (k - 1)] ≤ᵐ[P]
        fun s ↦ (1 - qN) * Metric.infDist (v k s) (feasibleSet Y g) ^ 2 := by
  have hm : ℱ (k - 1) ≤ m₀ := ℱ.le (k - 1)
  have hbridge : ∀ i : Fin N, Integrable (fun s ↦ (posPart (g (ω k i s) (v k s))) ^ 2) P ∧
        (fun s ↦ Metric.infDist (v k s) (feasibleSet Y g) ^ 2) ≤ᵐ[P]
          fun s ↦ c * P[fun t ↦ (posPart (g (ω k i t) (v k t))) ^ 2 | ℱ (k - 1)] s :=
    fun i ↦ condExp_posPart_sq_iterate_ge hm hAssump (ω k i) hReg.c_pos
      (hTraj.v_mem_Y hAssump.isClosed_Y hAssump.convex_Y hk) (hTraj.v_meas hk)
      (fun y hy ↦ hTraj.g_meas hk i hy) (fun y hy ↦ hReg.infDist_sq_ae_le hy hk i)
  let Gavg : Ω → ℝ := fun s ↦ (1 / (N : ℝ)) * ∑ i : Fin N, (posPart (g (ω k i s) (v k s))) ^ 2
  have hint_Gavg : Integrable Gavg P := integrable_avg_posPart_sq hbridge
  have hce_Gavg : P[Gavg | ℱ (k - 1)] =ᵐ[P] fun s ↦ (1 / (N : ℝ)) *
      ∑ i : Fin N, P[fun t ↦ (posPart (g (ω k i t) (v k t))) ^ 2 | ℱ (k - 1)] s := by
    filter_upwards [condExp_smul (1 / (N : ℝ))
        (fun s ↦ ∑ i : Fin N, (posPart (g (ω k i s) (v k s))) ^ 2) (ℱ (k - 1)),
      condExp_finsetSum_apply (m := ℱ (k - 1)) Finset.univ
        (fun i s ↦ (posPart (g (ω k i s) (v k s))) ^ 2) fun i _ ↦ (hbridge i).1] with s hs1 hs2
    simp only [Pi.smul_apply, smul_eq_mul] at hs1; exact hs1.trans (congrArg _ hs2)
  have hreg_Gavg : (fun s ↦ Metric.infDist (v k s) (feasibleSet Y g) ^ 2) ≤ᵐ[P]
      fun s ↦ c * P[Gavg | ℱ (k - 1)] s := by
    have hreg_all : ∀ᵐ s ∂P, ∀ i : Fin N, Metric.infDist (v k s) (feasibleSet Y g) ^ 2 ≤
        c * P[fun t ↦ (posPart (g (ω k i t) (v k t))) ^ 2 | ℱ (k - 1)] s := by
      simpa only [Finset.mem_univ, forall_const] using
        ae_ball_finset (P := P) Finset.univ fun i _ ↦ (hbridge i).2
    filter_upwards [hce_Gavg, hreg_all] with s hs_ce hs_reg
    have hsum_le : (N : ℝ) * Metric.infDist (v k s) (feasibleSet Y g) ^ 2 ≤
        c * ∑ i : Fin N, P[fun t ↦ (posPart (g (ω k i t) (v k t))) ^ 2 | ℱ (k - 1)] s := by
      rw [show (N : ℝ) * Metric.infDist (v k s) (feasibleSet Y g) ^ 2 =
        ∑ _i : Fin N, Metric.infDist (v k s) (feasibleSet Y g) ^ 2 by
          simp [Finset.sum_const, nsmul_eq_mul], Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ hs_reg i
    have hdiv := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 1 / (N : ℝ))
    rw [← mul_assoc, one_div_mul_cancel (Nat.cast_ne_zero.mpr hN.ne'), one_mul] at hdiv
    rw [hs_ce]; nlinarith
  have hint_vk := integrable_infDist_sq_of_mem_Y hAssump
    (hTraj.v_mem_Y hAssump.isClosed_Y hAssump.convex_Y hk) ((hTraj.v_meas hk).mono hm)
  have hint_xk := integrable_infDist_sq_of_mem_Y hAssump
    (hTraj.x_mem_Y hAssump.isClosed_Y hAssump.convex_Y k) ((hTraj.x_meas k).mono (ℱ.le k))
  have hce_vk_self : P[fun s ↦ Metric.infDist (v k s) (feasibleSet Y g) ^ 2 | ℱ (k - 1)] =ᵐ[P]
      fun s ↦ Metric.infDist (v k s) (feasibleSet Y g) ^ 2 := condExp_of_aestronglyMeasurable' hm
    (((Metric.lipschitz_infDist_pt (feasibleSet Y g)).continuous.pow 2).comp_aestronglyMeasurable
      (hTraj.v_meas hk)) hint_vk
  have hce_mono := condExp_mono (m := ℱ (k - 1)) hint_xk
    (hint_vk.sub (hint_Gavg.smul (β * (2 - β * L) / Mg ^ 2))) (Eventually.of_forall fun s ↦ by
      have hx := lem_xiter1 hN hAssump.isClosed_Y hAssump.convex_Y hAssump.nonempty_feasibleSet
        hAssump.convexOn_g hAssump.hasBoundedSubgradOn_g (hTraj.feasStep hk s)
        (hTraj.v_mem_Y hAssump.isClosed_Y hAssump.convex_Y hk s) hL (hL_ge s) hβ
      dsimp [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Gavg]
      linarith [show (β * (2 - β * L) / ((N : ℝ) * Mg ^ 2)) *
          ∑ i : Fin N, (posPart (g (ω k i s) (v k s))) ^ 2 = (β * (2 - β * L) / Mg ^ 2) *
        ((1 / (N : ℝ)) * ∑ i : Fin N, (posPart (g (ω k i s) (v k s))) ^ 2) by ring])
  refine ⟨hreg_Gavg, ?_⟩
  filter_upwards [hce_mono, condExp_sub hint_vk (hint_Gavg.smul (β * (2 - β * L) / Mg ^ 2))
    (ℱ (k - 1)), condExp_smul (β * (2 - β * L) / Mg ^ 2) Gavg (ℱ (k - 1)), hce_vk_self,
    hreg_Gavg] with s hs1 hs2 hs3 hs4 hs5
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hs2 hs3; rw [hs2, hs3, hs4] at hs1
  have hβL : β * L < 2 := (lt_div_iff₀ hL.1).mp hβ.2
  have hmul := mul_le_mul_of_nonneg_left ((div_le_iff₀ hReg.c_pos).mpr (by linarith [hs5] :
    Metric.infDist (v k s) (feasibleSet Y g) ^ 2 ≤ P[Gavg | ℱ (k - 1)] s * c))
    (div_nonneg (mul_nonneg hβ.1.le (sub_nonneg.mpr hβL.le)) (sq_nonneg Mg))
  rw [show (β * (2 - β * L) / Mg ^ 2) * (Metric.infDist (v k s) (feasibleSet Y g) ^ 2 / c) =
    (β * (2 - β * L) / (c * Mg ^ 2)) * Metric.infDist (v k s) (feasibleSet Y g) ^ 2 by ring] at hmul
  linarith

private lemma condExp_thm_exp_rewrite {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P] (hm : m ≤ m₀)
    {L1 L2 R1 R3 Gavg : Ω → ℝ} (a c1 c2 c3 c4 : ℝ)
    (hL1 : Integrable L1 P) (hL2 : Integrable L2 P) (hR1 : Integrable R1 P)
    (hR3 : Integrable R3 P) (hG : Integrable Gavg P)
    (hdet : ∀ s, L1 s + a * L2 s ≤ c1 * R1 s - c2 * Gavg s + c3 * R3 s + c4) :
    P[L1 | m] + a • P[L2 | m] ≤ᵐ[P]
      fun s ↦ c1 * P[R1 | m] s - c2 * P[Gavg | m] s + c3 * P[R3 | m] s + c4 := by
  have ht1 := hR1.smul c1; have ht2 := hG.smul c2; have ht3 := hR3.smul c3
  have ht12 := ht1.sub ht2; have ht123 := ht12.add ht3
  have hmono := condExp_mono (m := m) (f := L1 + a • L2)
    (g := (c1 • R1 - c2 • Gavg + c3 • R3) + fun _ ↦ c4)
    (hL1.add (hL2.smul a)) (ht123.add (integrable_const c4)) (Eventually.of_forall fun s ↦ by
      simpa only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using hdet s)
  filter_upwards [hmono, condExp_add hL1 (hL2.smul a) m, condExp_smul a L2 m,
    condExp_add ht123 (integrable_const c4) m, condExp_add ht12 ht3 m, condExp_sub ht1 ht2 m,
    condExp_smul c1 R1 m, condExp_smul c2 Gavg m, condExp_smul c3 R3 m] with
      s h0 hl1' hl2' hr1' hr2' hr3' hs1' hs2' hs3'
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at *
  rw [hl1', hl2', hr1', hr2', hr3', hs1', hs2', hs3', condExp_const hm c4] at h0; exact h0

/-- One-step conditional expectation recurrence (Theorem 1) along a parallel minibatch trajectory
`IsParallelTraj` at iteration `k ≥ 1`. -/
theorem thm_exp_basic [IsProbabilityMeasure P] (hAssump : IsProblemAssumption Y f g μ Mf Mg)
    (hReg : HasCondRegularity P ℱ Y g N ω c) (hN : 0 < N)
    (hTraj : IsParallelTraj P ℱ Y f g α β sf x v ω z d)
    {k : ℕ} (hk : 1 ≤ k) {L : ℝ} (hL : L ∈ Set.Ioc (0 : ℝ) 1)
    (hL_ge : ∀ s, stepOverlapCoeff g (v k s) (fun i ↦ ω k i s) (fun i ↦ d k i s) ≤ L)
    (hcMgL : 1 < c * Mg ^ 2 * L) (hβ : β ∈ Set.Ioo (0 : ℝ) (2 / L))
    (hα_nn : 0 ≤ α k) (hα_small : 0 < 1 - α k * μ / 2)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ optSet Y f g) :
    let qN := β * (2 - β * L) / (c * Mg ^ 2); (0 < qN ∧ qN < 1) ∧
      (P[fun s ↦ ‖v (k + 1) s - xStar‖ ^ 2 | ℱ (k - 1)] +
          α k • P[fun s ↦ f (Optimization.metricProj (feasibleSet Y g) (x k s)) -
            optVal Y f g | ℱ (k - 1)]) ≤ᵐ[P]
        fun s ↦ (1 - α k * μ / 2) * ‖v k s - xStar‖ ^ 2 -
          (1 / 2) * (1 - α k * μ / 2) * (qN / (1 - qN)) *
            P[fun t ↦ Metric.infDist (x k t) (feasibleSet Y g) ^ 2 | ℱ (k - 1)] s +
          α k ^ 2 * (1 + 4 * (1 - qN) / (qN * (2 - α k * μ))) * Mf ^ 2 := by
  have hm : ℱ (k - 1) ≤ m₀ := ℱ.le (k - 1); set qN := β * (2 - β * L) / (c * Mg ^ 2)
  obtain ⟨hq_pos, hq_lt⟩ := qN_bounds hReg.c_pos hAssump.mg_pos hL hcMgL hβ
  have h1q_pos : 0 < 1 - qN := sub_pos.mpr hq_lt
  set η := (1 / 2) * (1 - α k * μ / 2) * (qN / (1 - qN))
  have hη_pos : 0 < η := mul_pos (mul_pos (by norm_num) hα_small) (div_pos hq_pos h1q_pos)
  obtain ⟨hreg_Gavg, hdist_xk_le⟩ :=
    condExp_infDist_sq_le_one_sub_qN_mul hAssump hReg hN hTraj hk hL hL_ge hβ
  let Gavg : Ω → ℝ := fun s ↦ (1 / (N : ℝ)) * ∑ i : Fin N, (posPart (g (ω k i s) (v k s))) ^ 2
  have hint_Gavg := integrable_avg_posPart_sq (P := P) (m := ℱ (k - 1)) fun i ↦
    condExp_posPart_sq_iterate_ge hm hAssump (ω k i) hReg.c_pos
      (hTraj.v_mem_Y hAssump.isClosed_Y hAssump.convex_Y hk) (hTraj.v_meas hk)
      (fun y hy ↦ hTraj.g_meas hk i hy) (fun y hy ↦ hReg.infDist_sq_ae_le hy hk i)
  have hint_vk := integrable_norm_sub_sq_of_mem_Y hAssump
    (hTraj.v_mem_Y hAssump.isClosed_Y hAssump.convex_Y hk) ((hTraj.v_meas hk).mono hm) xStar
  have hce_vk_self : P[fun s ↦ ‖v k s - xStar‖ ^ 2 | ℱ (k - 1)] =ᵐ[P]
      fun s ↦ ‖v k s - xStar‖ ^ 2 := condExp_of_aestronglyMeasurable' hm
    ((((continuous_id.sub continuous_const).norm).pow 2).comp_aestronglyMeasurable
      (hTraj.v_meas hk)) hint_vk
  have hce := condExp_thm_exp_rewrite hm (α k) (1 - α k * μ / 2)
    ((1 - α k * μ / 2) * (β * (2 - β * L) / Mg ^ 2)) η
    (α k ^ 2 * (1 + 1 / η) * Mf ^ 2)
    (integrable_norm_sub_sq_of_mem_Y hAssump (hTraj.v_mem_Y hAssump.isClosed_Y hAssump.convex_Y
      (Nat.le_add_left 1 k)) ((hTraj.v_meas (Nat.le_add_left 1 k)).mono (ℱ.le k)) xStar)
    (integrable_f_metricProj_sub_optVal_of_mem_Y hAssump ((hTraj.x_meas k).mono (ℱ.le k))) hint_vk
    (integrable_infDist_sq_of_mem_Y hAssump
      (hTraj.x_mem_Y hAssump.isClosed_Y hAssump.convex_Y k) ((hTraj.x_meas k).mono (ℱ.le k)))
    hint_Gavg fun s ↦ by
      have h := hTraj.lem_mainiter hAssump hN hk s hxStar hα_nn hα_small hL (hL_ge s) hβ hη_pos
      rw [show ‖Optimization.metricProj (feasibleSet Y g) (x k s) - x k s‖ ^ 2 =
        Metric.infDist (x k s) (feasibleSet Y g) ^ 2 by rw [norm_sub_rev,
          infDist_sq_feasibleSet_eq_norm_sq hAssump.isClosed_Y hAssump.convex_Y
            hAssump.nonempty_feasibleSet hAssump.convexOn_g]] at h
      linarith [show (1 - α k * μ / 2) * (β * (2 - β * L) / ((N : ℝ) * Mg ^ 2)) *
          ∑ i : Fin N, (posPart (g (ω k i s) (v k s))) ^ 2 = (1 - α k * μ / 2) *
        (β * (2 - β * L) / Mg ^ 2) * Gavg s by dsimp [Gavg]; ring]
  refine ⟨⟨hq_pos, hq_lt⟩, ?_⟩
  filter_upwards [hce, hce_vk_self, hreg_Gavg, hdist_xk_le] with s h0 hvk_s hG_s hdx_s
  rw [hvk_s] at h0
  have hG_low : P[fun t ↦ Metric.infDist (x k t) (feasibleSet Y g) ^ 2 | ℱ (k - 1)] s /
      (c * (1 - qN)) ≤ P[Gavg | ℱ (k - 1)] s := by
    have h1 := (div_le_iff₀' h1q_pos).mpr hdx_s; have h2 := (div_le_iff₀' hReg.c_pos).mpr hG_s
    rw [mul_comm c (1 - qN), ← div_div]
    exact (div_le_div_of_nonneg_right h1 hReg.c_pos.le).trans h2
  have hβL : β * L < 2 := (lt_div_iff₀ hL.1).mp hβ.2
  have hG_mul := mul_le_mul_of_nonneg_left hG_low (mul_nonneg hα_small.le
    (div_nonneg (mul_nonneg hβ.1.le (sub_nonneg.mpr hβL.le)) (sq_nonneg Mg)))
  rw [show (1 - α k * μ / 2) * (β * (2 - β * L) / Mg ^ 2) *
      (P[fun t ↦ Metric.infDist (x k t) (feasibleSet Y g) ^ 2 | ℱ (k - 1)] s / (c * (1 - qN))) =
    (1 - α k * μ / 2) * (qN / (1 - qN)) *
      P[fun t ↦ Metric.infDist (x k t) (feasibleSet Y g) ^ 2 | ℱ (k - 1)] s by
    dsimp [qN]; field_simp [hReg.c_pos.ne', hAssump.mg_pos.ne', h1q_pos.ne']] at hG_mul
  rw [show 1 / η = 4 * (1 - qN) / (qN * (2 - α k * μ)) by
    dsimp [η]; field_simp [hα_small.ne', hq_pos.ne', h1q_pos.ne']; ring] at h0
  linarith [show -((1 - α k * μ / 2) * (qN / (1 - qN)) *
      P[fun t ↦ Metric.infDist (x k t) (feasibleSet Y g) ^ 2 | ℱ (k - 1)] s) +
    η * P[fun t ↦ Metric.infDist (x k t) (feasibleSet Y g) ^ 2 | ℱ (k - 1)] s =
    -((1 / 2) * (1 - α k * μ / 2) * (qN / (1 - qN)) *
      P[fun t ↦ Metric.infDist (x k t) (feasibleSet Y g) ^ 2 | ℱ (k - 1)] s) by dsimp [η]; ring]

end TheoremOne

/-! ### 4. Weighted averages and generic telescoping engine -/

/-- Weight normalizer `S_t = ∑ k ∈ Icc 1 t, (k + 1) ^ 2`. -/
def sumSqSucc (t : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 t, ((k : ℝ) + 1) ^ 2

/-- Definitional unfolding of `sumSqSucc`. -/
theorem sumSqSucc_def (t : ℕ) : sumSqSucc t = ∑ k ∈ Finset.Icc 1 t, ((k : ℝ) + 1) ^ 2 := rfl

/-- Positivity of `sumSqSucc t` for `1 ≤ t`. -/
theorem sumSqSucc_pos {t : ℕ} (ht : 1 ≤ t) : 0 < sumSqSucc t := by
  have h1 := Finset.single_le_sum (f := fun k : ℕ ↦ ((k : ℝ) + 1) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_Icc.mpr ⟨le_rfl, ht⟩)
  rw [← sumSqSucc_def] at h1; norm_num at h1; linarith

private lemma sumSqSucc_ge_cube_plus_sq (t : ℕ) :
    ((t : ℝ) ^ 3 + (t : ℝ) ^ 2) / 3 ≤ sumSqSucc t := by
  induction t with
  | zero => simp [sumSqSucc_def]
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [sumSqSucc_def, hIcc, Finset.sum_insert (by simp), ← sumSqSucc_def]
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m; push_cast
    linarith [show ((m : ℝ) + 2) ^ 2 - (((m : ℝ) + 1) ^ 3 + ((m : ℝ) + 1) ^ 2 -
      ((m : ℝ) ^ 3 + (m : ℝ) ^ 2)) / 3 = (7 * (m : ℝ) + 10) / 3 by ring]

/-- Cubic lower bound `t ^ 3 / 3 ≤ sumSqSucc t`. -/
theorem sumSqSucc_ge_cube (t : ℕ) : (t : ℝ) ^ 3 / 3 ≤ sumSqSucc t := by
  linarith [sumSqSucc_ge_cube_plus_sq t, (by positivity : 0 ≤ (t : ℝ) ^ 2 / 3)]

/-- Ratio lower bound `t ^ 2 / 3 ≤ sumSqSucc t / (t + 1)` for all `t : ℕ`. -/
theorem sumSqSucc_div_succ_ge (t : ℕ) :
    (t : ℝ) ^ 2 / 3 ≤ sumSqSucc t / ((t : ℝ) + 1) := by
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < (t : ℝ) + 1)]; linarith [sumSqSucc_ge_cube_plus_sq t]

/-- Normalized convex-combination weight `a_k = (k + 1) ^ 2 / S_t`. -/
noncomputable def parWeight (t k : ℕ) : ℝ := ((k : ℝ) + 1) ^ 2 / sumSqSucc t

/-- Definitional unfolding of `parWeight`. -/
theorem parWeight_def (t k : ℕ) : parWeight t k = ((k : ℝ) + 1) ^ 2 / sumSqSucc t := rfl

/-- Nonnegativity of `parWeight t k`. -/
theorem parWeight_nonneg (t k : ℕ) : 0 ≤ parWeight t k :=
  div_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Weights `parWeight t k` over `k ∈ Finset.Icc 1 t` sum to `1` for `1 ≤ t`. -/
theorem sum_parWeight_eq_one {t : ℕ} (ht : 1 ≤ t) : ∑ k ∈ Finset.Icc 1 t, parWeight t k = 1 := by
  simp_rw [parWeight_def]; rw [← Finset.sum_div, ← sumSqSucc_def, div_self (sumSqSucc_pos ht).ne']

/-- Weighted iterate average `xHat_t = ∑ k ∈ Icc 1 t, a_k • x_k`. -/
noncomputable def weightedAvgX {Ω E : Type*} [AddCommMonoid E] [Module ℝ E]
    (t : ℕ) (x : ℕ → Ω → E) (s : Ω) : E := ∑ k ∈ Finset.Icc 1 t, parWeight t k • x k s

/-- Definitional unfolding of `weightedAvgX`. -/
theorem weightedAvgX_def {Ω E : Type*} [AddCommMonoid E] [Module ℝ E] (t : ℕ) (x : ℕ → Ω → E)
    (s : Ω) : weightedAvgX t x s = ∑ k ∈ Finset.Icc 1 t, parWeight t k • x k s := rfl

/-- When `Y` is convex and `x k s ∈ Y` for `1 ≤ k ≤ t`, `weightedAvgX t x s ∈ Y`. -/
theorem weightedAvgX_mem_Y {Ω E : Type*} [AddCommGroup E] [Module ℝ E]
    {Y : Set E} (hY_cvx : Convex ℝ Y) {t : ℕ} (ht : 1 ≤ t) {x : ℕ → Ω → E}
    (hxY : ∀ k ∈ Finset.Icc 1 t, ∀ s, x k s ∈ Y) (s : Ω) : weightedAvgX t x s ∈ Y :=
  hY_cvx.sum_mem (fun k _ ↦ parWeight_nonneg t k) (sum_parWeight_eq_one ht) fun k hk ↦ hxY k hk s

private lemma aesm_weighted_sum {Ω E : Type*} {m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (t : ℕ) (S : Finset ℕ) (y : ℕ → Ω → E)
    (hy : ∀ k ∈ S, AEStronglyMeasurable (y k) P) :
    AEStronglyMeasurable (fun s ↦ ∑ k ∈ S, parWeight t k • y k s) P := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [aestronglyMeasurable_const]
  | @insert a S' ha ih =>
    rw [show (fun s ↦ ∑ k ∈ insert a S', parWeight t k • y k s) =
      (fun s ↦ parWeight t a • y a s) + fun s ↦ ∑ k ∈ S', parWeight t k • y k s from
      funext fun s ↦ Finset.sum_insert ha]
    exact ((hy a (Finset.mem_insert_self a S')).const_smul (parWeight t a)).add
      (ih fun k hk ↦ hy k (Finset.mem_insert_of_mem hk))

/-- Measurability of `weightedAvgX t x` when each `x k` (`1 ≤ k ≤ t`) is measurable. -/
theorem weightedAvgX_meas {Ω E : Type*} {m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {t : ℕ} {x : ℕ → Ω → E}
    (hx_meas : ∀ k ∈ Finset.Icc 1 t, AEStronglyMeasurable (x k) P) :
    AEStronglyMeasurable (weightedAvgX t x) P := aesm_weighted_sum t (Finset.Icc 1 t) x hx_meas

/-- Weighted projected iterate average `wHat_t = ∑ k ∈ Icc 1 t, a_k • Π_X[x_k]`. -/
noncomputable def weightedAvgW {n : ℕ} {𝒜 Ω : Type*}
    (t : ℕ) (Y : Set (EuclideanSpace ℝ (Fin n))) (g : 𝒜 → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (s : Ω) : EuclideanSpace ℝ (Fin n) :=
  ∑ k ∈ Finset.Icc 1 t, parWeight t k • Optimization.metricProj (feasibleSet Y g) (x k s)

/-- Definitional unfolding of `weightedAvgW`. -/
theorem weightedAvgW_def {n : ℕ} {𝒜 Ω : Type*} (t : ℕ) (Y : Set (EuclideanSpace ℝ (Fin n)))
    (g : 𝒜 → EuclideanSpace ℝ (Fin n) → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (s : Ω) :
    weightedAvgW t Y g x s =
      ∑ k ∈ Finset.Icc 1 t, parWeight t k • Optimization.metricProj (feasibleSet Y g) (x k s) :=
  rfl

/-- For `1 ≤ t`, `weightedAvgW t Y g x s` belongs to `feasibleSet Y g`. -/
theorem weightedAvgW_mem_feasibleSet {n : ℕ} {𝒜 Ω : Type*}
    {Y : Set (EuclideanSpace ℝ (Fin n))} {g : 𝒜 → EuclideanSpace ℝ (Fin n) → ℝ}
    (hY_cl : IsClosed Y) (hY_cvx : Convex ℝ Y) (hne : (feasibleSet Y g).Nonempty)
    (hg_cvx : ∀ ω, ConvexOn ℝ Set.univ (g ω)) {t : ℕ} (ht : 1 ≤ t)
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (s : Ω) : weightedAvgW t Y g x s ∈ feasibleSet Y g :=
  (convex_feasibleSet hY_cvx hg_cvx).sum_mem (fun k _ ↦ parWeight_nonneg t k)
    (sum_parWeight_eq_one ht) fun k _ ↦ metricProj_feasibleSet_mem hY_cl hY_cvx hne hg_cvx (x k s)

/-- Measurability of `weightedAvgW t Y g x` when each `x k` (`1 ≤ k ≤ t`) is measurable. -/
theorem weightedAvgW_meas {n : ℕ} {𝒜 Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω}
    (Y : Set (EuclideanSpace ℝ (Fin n))) (g : 𝒜 → EuclideanSpace ℝ (Fin n) → ℝ)
    {t : ℕ} {x : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hx_meas : ∀ k ∈ Finset.Icc 1 t, AEStronglyMeasurable (x k) P) :
    AEStronglyMeasurable (weightedAvgW t Y g x) P := aesm_weighted_sum t (Finset.Icc 1 t)
  (fun k s ↦ Optimization.metricProj (feasibleSet Y g) (x k s)) fun k hk ↦
    (Optimization.continuous_metricProj (feasibleSet Y g)).comp_aestronglyMeasurable (hx_meas k hk)

section RecurrenceEngine

variable {n : ℕ} {𝒜 Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω}
  {Y : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {g : 𝒜 → EuclideanSpace ℝ (Fin n) → ℝ} {μ Mf Mg b : ℝ}
  {x v : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {xStar : EuclideanSpace ℝ (Fin n)}

private lemma telescope_step_div (hμ : 0 < μ) (hb : 0 < b) {k : ℕ} {a₁ a₀ f₁ d₁ : ℝ}
    (ha₀ : 0 ≤ a₀) (hstep : a₁ + (2 / μ) * (2 / ((k : ℝ) + 1)) * f₁ ≤
      (1 - 2 / ((k : ℝ) + 1)) * a₀ - (1 / 6) * b * d₁ +
        (4 / μ ^ 2) * (2 / ((k : ℝ) + 1)) ^ 2 * (1 + 6 / b) * Mf ^ 2) :
    ((k : ℝ) + 1) ^ 2 / 4 * a₁ + (1 / μ) * (((k : ℝ) + 1) * f₁) +
        (b / 24) * (((k : ℝ) + 1) ^ 2 * d₁) ≤
      (k : ℝ) ^ 2 / 4 * a₀ + 4 / μ ^ 2 * (1 + 6 / b) * Mf ^ 2 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hdiv := div_le_div_of_nonneg_right hstep (by positivity : 0 ≤ (2 / ((k : ℝ) + 1)) ^ 2)
  have hmono := mul_le_mul_of_nonneg_right (show (1 - 2 / ((k : ℝ) + 1)) /
      (2 / ((k : ℝ) + 1)) ^ 2 ≤ (k : ℝ) ^ 2 / 4 by
    rw [show (1 - 2 / ((k : ℝ) + 1)) / (2 / ((k : ℝ) + 1)) ^ 2 = ((k : ℝ) ^ 2 - 1) / 4 by
      field_simp [hk_pos.ne']; ring]; linarith) ha₀
  rw [show (a₁ + (2 / μ) * (2 / ((k : ℝ) + 1)) * f₁) / (2 / ((k : ℝ) + 1)) ^ 2 =
      ((k : ℝ) + 1) ^ 2 / 4 * a₁ + (1 / μ) * (((k : ℝ) + 1) * f₁) by
      field_simp [hk_pos.ne', hμ.ne']; ring,
    show ((1 - 2 / ((k : ℝ) + 1)) * a₀ - (1 / 6) * b * d₁ +
        (4 / μ ^ 2) * (2 / ((k : ℝ) + 1)) ^ 2 * (1 + 6 / b) * Mf ^ 2) /
        (2 / ((k : ℝ) + 1)) ^ 2 = ((1 - 2 / ((k : ℝ) + 1)) / (2 / ((k : ℝ) + 1)) ^ 2) * a₀ -
      (b / 24) * (((k : ℝ) + 1) ^ 2 * d₁) + 4 / μ ^ 2 * (1 + 6 / b) * Mf ^ 2 by
      field_simp [hk_pos.ne', hμ.ne', hb.ne']; ring] at hdiv; linarith

private lemma telescope_from_ge (hAssump : IsProblemAssumption Y f g μ Mf Mg) (hb : 0 < b) (k₀ : ℕ)
    (hstep : ∀ k : ℕ, k₀ ≤ k → ∫ s, ‖v (k + 1) s - xStar‖ ^ 2 ∂P + (2 / μ) * (2 / ((k : ℝ) + 1)) *
          ∫ s, (f (Optimization.metricProj (feasibleSet Y g) (x k s)) - optVal Y f g) ∂P ≤
        (1 - 2 / ((k : ℝ) + 1)) * ∫ s, ‖v k s - xStar‖ ^ 2 ∂P -
          (1 / 6) * b * ∫ s, Metric.infDist (x k s) (feasibleSet Y g) ^ 2 ∂P +
          (4 / μ ^ 2) * (2 / ((k : ℝ) + 1)) ^ 2 * (1 + 6 / b) * Mf ^ 2) :
    ∀ t : ℕ, k₀ ≤ t → ((t : ℝ) + 1) ^ 2 / 4 * ∫ s, ‖v (t + 1) s - xStar‖ ^ 2 ∂P +
          (1 / μ) * ∑ k ∈ Finset.Icc k₀ t, ((k : ℝ) + 1) *
            ∫ s, (f (Optimization.metricProj (feasibleSet Y g) (x k s)) - optVal Y f g) ∂P +
          (b / 24) * ∑ k ∈ Finset.Icc k₀ t, ((k : ℝ) + 1) ^ 2 *
            ∫ s, Metric.infDist (x k s) (feasibleSet Y g) ^ 2 ∂P ≤
        ((k₀ : ℝ)) ^ 2 / 4 * ∫ s, ‖v k₀ s - xStar‖ ^ 2 ∂P +
          ((t : ℝ) - (k₀ : ℝ) + 1) * (4 / μ ^ 2 * (1 + 6 / b) * Mf ^ 2) := by
  intro t ht; induction t, ht using Nat.le_induction with
  | base => simpa only [Finset.Icc_self, Finset.sum_singleton, sub_self, zero_add, one_mul] using
      telescope_step_div hAssump.mu_pos hb (integral_nonneg fun _ ↦ sq_nonneg _) (hstep k₀ le_rfl)
  | succ m hm ih =>
    have hd := telescope_step_div hAssump.mu_pos hb
      (integral_nonneg fun _ ↦ sq_nonneg _) (hstep (m + 1) (Nat.le_succ_of_le hm))
    have hIcc : Finset.Icc k₀ (m + 1) = insert (m + 1) (Finset.Icc k₀ m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), Finset.sum_insert (by simp), mul_add, mul_add,
      show ((m + 1 : ℕ) : ℝ) - (k₀ : ℝ) + 1 = ((m : ℝ) - (k₀ : ℝ) + 1) + 1 by push_cast; ring]
    push_cast at hd ⊢; linarith

private lemma convexOn_norm_sq : ConvexOn ℝ Set.univ (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2) :=
  ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ by
    have hnorm : ‖a • u + b • v‖ ≤ a * ‖u‖ + b * ‖v‖ := (norm_add_le _ _).trans (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
    have hsq : (a * ‖u‖ + b * ‖v‖) ^ 2 ≤ (a + b) * (a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2) := by
      nlinarith [mul_nonneg ha hb, sq_nonneg (‖u‖ - ‖v‖)]
    rw [hab, one_mul] at hsq
    simpa only [smul_eq_mul] using (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans hsq⟩

private lemma integral_finset_const_mul_le {S : Finset ℕ} {H : ℕ → Ω → ℝ} {C : ℕ → ℝ}
    {lhs : Ω → ℝ} (hlhs : Integrable lhs P) (hH : ∀ k ∈ S, Integrable (H k) P)
    (hpt : ∀ s, lhs s ≤ ∑ k ∈ S, C k * H k s) : ∫ s, lhs s ∂P ≤ ∑ k ∈ S, C k * ∫ s, H k s ∂P := by
  have hint_sum : Integrable (fun s ↦ ∑ k ∈ S, C k * H k s) P := by
    have h := integrable_finsetSum' S fun k hk ↦ (hH k hk).const_mul (C k)
    rwa [show (∑ k ∈ S, fun s ↦ C k * H k s) = fun s ↦ ∑ k ∈ S, C k * H k s from
      funext fun _ ↦ Finset.sum_apply _ _ _] at h
  have hsum : ∫ s, ∑ k ∈ S, C k * H k s ∂P = ∑ k ∈ S, ∫ s, C k * H k s ∂P := by
    simpa only [Finset.sum_apply] using integral_finsetSum S fun k hk ↦ (hH k hk).const_mul (C k)
  exact ((integral_mono hlhs hint_sum hpt).trans_eq hsum).trans_eq
    (Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _)

private lemma lhs_jensen_from_sums [IsProbabilityMeasure P]
    (hAssump : IsProblemAssumption Y f g μ Mf Mg) (hb : 0 < b)
    (hxY : ∀ k, 1 ≤ k → ∀ s, x k s ∈ Y) (hx_meas : ∀ k, 1 ≤ k → AEStronglyMeasurable (x k) P)
    {t : ℕ} (ht : 1 ≤ t) :
    sumSqSucc t / (((t : ℝ) + 1) * μ) * ∫ s, (f (weightedAvgW t Y g x s) - optVal Y f g) ∂P +
        b * sumSqSucc t / 24 * ∫ s, ‖weightedAvgW t Y g x s - weightedAvgX t x s‖ ^ 2 ∂P ≤
      (1 / μ) * ∑ k ∈ Finset.Icc 1 t, ((k : ℝ) + 1) *
          ∫ s, (f (Optimization.metricProj (feasibleSet Y g) (x k s)) - optVal Y f g) ∂P +
        (b / 24) * ∑ k ∈ Finset.Icc 1 t, ((k : ℝ) + 1) ^ 2 *
          ∫ s, Metric.infDist (x k s) (feasibleSet Y g) ^ 2 ∂P := by
  have hS_pos := sumSqSucc_pos ht; have hmu := hAssump.mu_pos
  let W := weightedAvgW t Y g x; let X := weightedAvgX t x
  let Pj : ℕ → Ω → EuclideanSpace ℝ (Fin n) :=
    fun k s ↦ Optimization.metricProj (feasibleSet Y g) (x k s)
  have hw_Y : ∀ s, W s ∈ Y := fun s ↦ feasibleSet_subset_Y Y g (weightedAvgW_mem_feasibleSet
    hAssump.isClosed_Y hAssump.convex_Y hAssump.nonempty_feasibleSet hAssump.convexOn_g ht x s)
  have hx_avg_Y : ∀ s, X s ∈ Y := fun s ↦
    weightedAvgX_mem_Y hAssump.convex_Y ht (fun k hk s' ↦ hxY k (Finset.mem_Icc.mp hk).1 s') s
  have hw_meas :=
    weightedAvgW_meas (P := P) (t := t) Y g fun k hk ↦ hx_meas k (Finset.mem_Icc.mp hk).1
  have hx_avg_meas :=
    weightedAvgX_meas (P := P) (t := t) fun k hk ↦ hx_meas k (Finset.mem_Icc.mp hk).1
  have hf_sum_le : (1 / (((t : ℝ) + 1) * μ)) * ∑ k ∈ Finset.Icc 1 t, ((k : ℝ) + 1) ^ 2 *
        ∫ s, (f (Pj k s) - optVal Y f g) ∂P ≤
      (1 / μ) * ∑ k ∈ Finset.Icc 1 t, ((k : ℝ) + 1) * ∫ s, (f (Pj k s) - optVal Y f g) ∂P := by
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
    have hnn : 0 ≤ ∫ s, (f (Pj k s) - optVal Y f g) ∂P := integral_nonneg fun s ↦
      sub_nonneg.mpr (optVal_le_of_mem_feasibleSet hAssump (metricProj_feasibleSet_mem
        hAssump.isClosed_Y hAssump.convex_Y hAssump.nonempty_feasibleSet hAssump.convexOn_g _))
    have ht1 : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    have hcoeff : (1 / (((t : ℝ) + 1) * μ)) * ((k : ℝ) + 1) ^ 2 ≤ (1 / μ) * ((k : ℝ) + 1) := by
      rw [show (1 / (((t : ℝ) + 1) * μ)) * ((k : ℝ) + 1) ^ 2 =
        (((k : ℝ) + 1) / ((t : ℝ) + 1)) * ((1 / μ) * ((k : ℝ) + 1)) by
          field_simp [ht1.ne', hmu.ne']]
      exact (mul_le_mul_of_nonneg_right ((div_le_one ht1).mpr
        (by exact_mod_cast Nat.succ_le_succ (Finset.mem_Icc.mp hk).2)) (by positivity)).trans_eq
        (one_mul _)
    nlinarith [mul_le_mul_of_nonneg_right hcoeff hnn]
  have hjensen_f : sumSqSucc t * ∫ s, (f (W s) - optVal Y f g) ∂P ≤
      ∑ k ∈ Finset.Icc 1 t, ((k : ℝ) + 1) ^ 2 * ∫ s, (f (Pj k s) - optVal Y f g) ∂P := by
    rw [← integral_const_mul]
    refine integral_finset_const_mul_le ((integrable_f_sub_optVal_of_mem_Y hAssump hw_Y
      hw_meas).const_mul _) (fun k hk ↦ integrable_f_metricProj_sub_optVal_of_mem_Y hAssump
        (hx_meas k (Finset.mem_Icc.mp hk).1)) fun s ↦ ?_
    have hj := hAssump.convexOn_f.map_sum_le (fun k _ ↦ parWeight_nonneg t k)
      (sum_parWeight_eq_one ht) (p := fun k ↦ Pj k s) fun _ _ ↦ Set.mem_univ _
    simp only [smul_eq_mul] at hj
    have hsub : ∑ k ∈ Finset.Icc 1 t, parWeight t k * (f (Pj k s) - optVal Y f g) =
        (∑ k ∈ Finset.Icc 1 t, parWeight t k * f (Pj k s)) - optVal Y f g := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_parWeight_eq_one ht, one_mul]
    have hmul := mul_le_mul_of_nonneg_left (show f (W s) - optVal Y f g ≤
        ∑ k ∈ Finset.Icc 1 t, parWeight t k * (f (Pj k s) - optVal Y f g) by
      dsimp [W, Pj]; rw [weightedAvgW_def, hsub]; exact sub_le_sub_right hj _) hS_pos.le
    rw [Finset.mul_sum] at hmul
    exact hmul.trans_eq (Finset.sum_congr rfl fun k _ ↦ by
      rw [parWeight_def]; field_simp [hS_pos.ne'])
  have hjensen_norm : sumSqSucc t * ∫ s, ‖W s - X s‖ ^ 2 ∂P ≤ ∑ k ∈ Finset.Icc 1 t,
      ((k : ℝ) + 1) ^ 2 * ∫ s, Metric.infDist (x k s) (feasibleSet Y g) ^ 2 ∂P := by
    rw [← integral_const_mul]; refine integral_finset_const_mul_le
      ((integrable_sub_norm_and_sq_of_mem_Y hAssump hw_Y hx_avg_Y hw_meas hx_avg_meas).2.const_mul
        _) (fun k hk ↦ integrable_infDist_sq_of_mem_Y hAssump (hxY k (Finset.mem_Icc.mp hk).1)
        (hx_meas k (Finset.mem_Icc.mp hk).1)) fun s ↦ ?_
    have hdiff : W s - X s = ∑ k ∈ Finset.Icc 1 t, parWeight t k • (Pj k s - x k s) := by
      dsimp [W, X, Pj]; rw [weightedAvgW_def, weightedAvgX_def, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ (smul_sub _ _ _).symm
    have hj := (convexOn_norm_sq (n := n)).map_sum_le (fun k _ ↦ parWeight_nonneg t k)
      (sum_parWeight_eq_one ht) (p := fun k ↦ Pj k s - x k s) fun _ _ ↦ Set.mem_univ _
    simp only [smul_eq_mul, ← hdiff] at hj; have hj' : ‖W s - X s‖ ^ 2 ≤ ∑ k ∈ Finset.Icc 1 t,
        parWeight t k * Metric.infDist (x k s) (feasibleSet Y g) ^ 2 := hj.trans_eq
      (Finset.sum_congr rfl fun k _ ↦ by dsimp [Pj]; rw [norm_sub_rev,
        infDist_sq_feasibleSet_eq_norm_sq hAssump.isClosed_Y hAssump.convex_Y
          hAssump.nonempty_feasibleSet hAssump.convexOn_g])
    have hmul := mul_le_mul_of_nonneg_left hj' hS_pos.le; rw [Finset.mul_sum] at hmul
    exact hmul.trans_eq (Finset.sum_congr rfl fun k _ ↦ by
      rw [parWeight_def]; field_simp [hS_pos.ne'])
  have h1 : sumSqSucc t / (((t : ℝ) + 1) * μ) * ∫ s, (f (W s) - optVal Y f g) ∂P ≤
      (1 / μ) * ∑ k ∈ Finset.Icc 1 t, ((k : ℝ) + 1) * ∫ s, (f (Pj k s) - optVal Y f g) ∂P :=
    ((mul_le_mul_of_nonneg_left hjensen_f (by positivity : 0 ≤ 1 / (((t : ℝ) + 1) * μ))).trans
      hf_sum_le).trans_eq' (by ring)
  have h2 : b * sumSqSucc t / 24 * ∫ s, ‖W s - X s‖ ^ 2 ∂P ≤
      (b / 24) * ∑ k ∈ Finset.Icc 1 t, ((k : ℝ) + 1) ^ 2 *
        ∫ s, Metric.infDist (x k s) (feasibleSet Y g) ^ 2 ∂P :=
    (mul_le_mul_of_nonneg_left hjensen_norm (by positivity : 0 ≤ b / 24)).trans_eq' (by ring)
  exact add_le_add h1 h2

private lemma rates_of_weighted_avg_recurrence [IsProbabilityMeasure P]
    (hAssump : IsProblemAssumption Y f g μ Mf Mg) (hb : 0 < b) {A : ℝ} (hA : 0 < A)
    (hxY : ∀ k, 1 ≤ k → ∀ s, x k s ∈ Y) (hx_meas : ∀ k, 1 ≤ k → AEStronglyMeasurable (x k) P)
    (hrec : ∀ t : ℕ, 1 ≤ t →
      sumSqSucc t / (((t : ℝ) + 1) * μ) * ∫ s, (f (weightedAvgW t Y g x s) - optVal Y f g) ∂P +
          b * sumSqSucc t / 24 * ∫ s, ‖weightedAvgW t Y g x s - weightedAvgX t x s‖ ^ 2 ∂P ≤
        A * (t : ℝ) * (Mf ^ 2 / μ ^ 2) * (1 + 6 / b)) :
    (∀ t : ℕ, 1 ≤ t → (∫ s, |f (weightedAvgX t x s) - optVal Y f g| ∂P) ≤
        (3 * A * Mf ^ 2 / μ) * (1 + 6 / b) / (t : ℝ) +
          (Real.sqrt (72 * A) * (Mf ^ 2 / μ)) * Real.sqrt (1 + 6 / b) / (Real.sqrt b * (t : ℝ)) ∧
      (∫ s, Metric.infDist (weightedAvgX t x s) (feasibleSet Y g) ∂P) ≤
        (Real.sqrt (72 * A) * (Mf / μ)) * Real.sqrt (1 + 6 / b) / (Real.sqrt b * (t : ℝ))) ∧
    (1 ≤ b → ∀ t : ℕ, 1 ≤ t → (∫ s, |f (weightedAvgX t x s) - optVal Y f g| ∂P) ≤
        (21 * A * Mf ^ 2 / μ) / (t : ℝ) +
          (Real.sqrt (504 * A) * (Mf ^ 2 / μ)) / (Real.sqrt b * (t : ℝ)) ∧
      (∫ s, Metric.infDist (weightedAvgX t x s) (feasibleSet Y g) ∂P) ≤
        (Real.sqrt (504 * A) * (Mf / μ)) / (Real.sqrt b * (t : ℝ))) ∧
    (∃ C₁ > 0, ∃ C₂ > 0, ∀ t : ℕ, 1 ≤ t → (∫ s, |f (weightedAvgX t x s) - optVal Y f g| ∂P) ≤
        C₁ / (t : ℝ) + C₂ / (Real.sqrt b * (t : ℝ)) ∧
      (∫ s, Metric.infDist (weightedAvgX t x s) (feasibleSet Y g) ∂P) ≤
        C₂ / (Real.sqrt b * (t : ℝ))) := by
  have hmu := hAssump.mu_pos; have hmf := hAssump.mf_pos
  have hrates : ∀ t : ℕ, 1 ≤ t → (∫ s, |f (weightedAvgX t x s) - optVal Y f g| ∂P) ≤
        (3 * A * Mf ^ 2 / μ) * (1 + 6 / b) / (t : ℝ) +
          (Real.sqrt (72 * A) * (Mf ^ 2 / μ)) * Real.sqrt (1 + 6 / b) / (Real.sqrt b * (t : ℝ)) ∧
      (∫ s, Metric.infDist (weightedAvgX t x s) (feasibleSet Y g) ∂P) ≤
        (Real.sqrt (72 * A) * (Mf / μ)) * Real.sqrt (1 + 6 / b) / (Real.sqrt b * (t : ℝ)) := by
    intro t ht; have ht_pos : (0 : ℝ) < t := by positivity
    let W := weightedAvgW t Y g x; let X := weightedAvgX t x
    have hrec_t := hrec t ht; have hS_pos := sumSqSucc_pos ht
    have hw_mem : ∀ s, W s ∈ feasibleSet Y g := fun s ↦ weightedAvgW_mem_feasibleSet
      hAssump.isClosed_Y hAssump.convex_Y hAssump.nonempty_feasibleSet hAssump.convexOn_g ht x s
    have hw_Y : ∀ s, W s ∈ Y := fun s ↦ feasibleSet_subset_Y Y g (hw_mem s)
    have hx_avg_Y : ∀ s, X s ∈ Y := fun s ↦
      weightedAvgX_mem_Y hAssump.convex_Y ht (fun k hk s' ↦ hxY k (Finset.mem_Icc.mp hk).1 s') s
    have hw_meas :=
      weightedAvgW_meas (P := P) (t := t) Y g fun k hk ↦ hx_meas k (Finset.mem_Icc.mp hk).1
    have hx_avg_meas :=
      weightedAvgX_meas (P := P) (t := t) fun k hk ↦ hx_meas k (Finset.mem_Icc.mp hk).1
    have hfw_nn : ∀ s, 0 ≤ f (W s) - optVal Y f g := fun s ↦
      sub_nonneg.mpr (optVal_le_of_mem_feasibleSet hAssump (hw_mem s))
    have hint_fw_nn : 0 ≤ ∫ s, (f (W s) - optVal Y f g) ∂P := integral_nonneg hfw_nn
    have hint_wx_nn : 0 ≤ ∫ s, ‖W s - X s‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have hnn1 := mul_nonneg (div_nonneg hS_pos.le (by positivity : 0 ≤ ((t : ℝ) + 1) * μ))
      hint_fw_nn
    have hnn2 := mul_nonneg (by positivity : 0 ≤ b * sumSqSucc t / 24) hint_wx_nn
    have hfw_bd : ∫ s, (f (W s) - optVal Y f g) ∂P ≤ (3 * A * Mf ^ 2 / μ) * (1 + 6 / b) / t := by
      have hcoef : (t : ℝ) ^ 2 / (3 * μ) ≤ sumSqSucc t / (((t : ℝ) + 1) * μ) := by
        rw [show (t : ℝ) ^ 2 / (3 * μ) = ((t : ℝ) ^ 2 / 3) / μ by ring,
          show sumSqSucc t / (((t : ℝ) + 1) * μ) = (sumSqSucc t / ((t : ℝ) + 1)) / μ by
            field_simp [hmu.ne', (by positivity : (t : ℝ) + 1 ≠ 0)]]
        exact div_le_div_of_nonneg_right (sumSqSucc_div_succ_ge t) hmu.le
      have hle := (mul_le_mul_of_nonneg_right hcoef hint_fw_nn).trans (by linarith :
        sumSqSucc t / (((t : ℝ) + 1) * μ) * ∫ s, (f (W s) - optVal Y f g) ∂P ≤
          A * (t : ℝ) * (Mf ^ 2 / μ ^ 2) * (1 + 6 / b))
      rw [← le_div_iff₀' (by positivity : 0 < (t : ℝ) ^ 2 / (3 * μ))] at hle
      refine hle.trans_eq ?_; field_simp [ht_pos.ne', hmu.ne', hb.ne']
    have hwx_sq_bd : ∫ s, ‖W s - X s‖ ^ 2 ∂P ≤
        (72 * A * (Mf / μ) ^ 2 * (1 + 6 / b)) / (b * (t : ℝ) ^ 2) := by
      have hcoef : b * (t : ℝ) ^ 3 / 72 ≤ b * sumSqSucc t / 24 := by
        have := sumSqSucc_ge_cube t; nlinarith [hb]
      have hle := (mul_le_mul_of_nonneg_right hcoef hint_wx_nn).trans (by linarith :
        b * sumSqSucc t / 24 * ∫ s, ‖W s - X s‖ ^ 2 ∂P ≤
          A * (t : ℝ) * (Mf ^ 2 / μ ^ 2) * (1 + 6 / b))
      rw [← le_div_iff₀' (by positivity : 0 < b * (t : ℝ) ^ 3 / 72)] at hle
      refine hle.trans_eq ?_; field_simp [ht_pos.ne', hmu.ne', hb.ne']
    obtain ⟨hint_wx_norm, hint_wx_sq⟩ :=
      integrable_sub_norm_and_sq_of_mem_Y hAssump hw_Y hx_avg_Y hw_meas hx_avg_meas
    have hwx_bd : ∫ s, ‖W s - X s‖ ∂P ≤
        (Real.sqrt (72 * A) * (Mf / μ)) * Real.sqrt (1 + 6 / b) / (Real.sqrt b * (t : ℝ)) := by
      refine (Real.le_sqrt_of_sq_le
        ((sq_integral_le_integral_sq hint_wx_norm hint_wx_sq).trans hwx_sq_bd)).trans_eq ?_
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul
        (by positivity), Real.sqrt_sq (div_nonneg hmf.le hmu.le), Real.sqrt_mul hb.le,
        Real.sqrt_sq ht_pos.le]
    have hdist_bd : ∫ s, Metric.infDist (X s) (feasibleSet Y g) ∂P ≤
        (Real.sqrt (72 * A) * (Mf / μ)) * Real.sqrt (1 + 6 / b) / (Real.sqrt b * (t : ℝ)) :=
      (integral_mono (integrable_infDist_of_mem_Y hAssump hx_avg_Y hx_avg_meas) hint_wx_norm
        fun s ↦ by
          rw [norm_sub_rev, ← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem (hw_mem s)).trans
        hwx_bd
    have hint_fw := integrable_f_sub_optVal_of_mem_Y hAssump hw_Y hw_meas
    have hmono := integral_mono (integrable_abs_f_sub_optVal_of_mem_Y hAssump hx_avg_Y hx_avg_meas)
      ((hint_wx_norm.const_mul Mf).add hint_fw) fun s ↦ by
        have h1 : |f (X s) - f (W s)| ≤ Mf * ‖W s - X s‖ := by
          rw [norm_sub_rev]; exact abs_sub_le_of_hasBoundedSubgradOn hAssump.convexOn_f
            hAssump.hasBoundedSubgradOn_f (hx_avg_Y s) (hw_Y s)
        have h2 := abs_sub_le (f (X s)) (f (W s)) (optVal Y f g)
        rw [abs_of_nonneg (hfw_nn s)] at h2; dsimp only [Pi.add_apply]; linarith
    change ∫ s, |f (X s) - optVal Y f g| ∂P ≤
      ∫ s, (Mf * ‖W s - X s‖ + (f (W s) - optVal Y f g)) ∂P at hmono
    rw [integral_add (hint_wx_norm.const_mul Mf) hint_fw, integral_const_mul] at hmono
    have hm1 := mul_le_mul_of_nonneg_left hwx_bd hmf.le
    exact ⟨by linarith [hm1, show Mf * ((Real.sqrt (72 * A) * (Mf / μ)) * Real.sqrt (1 + 6 / b) /
        (Real.sqrt b * (t : ℝ))) = (Real.sqrt (72 * A) * (Mf ^ 2 / μ)) *
        Real.sqrt (1 + 6 / b) / (Real.sqrt b * (t : ℝ)) by ring], hdist_bd⟩
  have hunif : 1 ≤ b → ∀ t : ℕ, 1 ≤ t →
      (∫ s, |f (weightedAvgX t x s) - optVal Y f g| ∂P) ≤ (21 * A * Mf ^ 2 / μ) / (t : ℝ) +
          (Real.sqrt (504 * A) * (Mf ^ 2 / μ)) / (Real.sqrt b * (t : ℝ)) ∧
      (∫ s, Metric.infDist (weightedAvgX t x s) (feasibleSet Y g) ∂P) ≤
        (Real.sqrt (504 * A) * (Mf / μ)) / (Real.sqrt b * (t : ℝ)) := by
    intro hb1 t ht; obtain ⟨hsub, hdist⟩ := hrates t ht; have ht_pos : (0 : ℝ) < t := by positivity
    have h16b : 1 + 6 / b ≤ 7 := by linarith [div_le_self (by norm_num : (0 : ℝ) ≤ 6) hb1]
    have h504 : Real.sqrt (72 * A) * Real.sqrt 7 = Real.sqrt (504 * A) := by
      rw [← Real.sqrt_mul (by positivity)]; ring_nf
    have hscale : ∀ K : ℝ, 0 ≤ K → (Real.sqrt (72 * A) * K) * Real.sqrt (1 + 6 / b) /
        (Real.sqrt b * (t : ℝ)) ≤ (Real.sqrt (504 * A) * K) / (Real.sqrt b * (t : ℝ)) :=
      fun K hK ↦ div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h16b)
        (by positivity)).trans_eq (by rw [← h504]; ring))
          (mul_nonneg (Real.sqrt_nonneg b) ht_pos.le)
    have hpart1 : (3 * A * Mf ^ 2 / μ) * (1 + 6 / b) / (t : ℝ) ≤ (21 * A * Mf ^ 2 / μ) / (t : ℝ) :=
      div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left h16b (by positivity)).trans_eq
        (by ring)) ht_pos.le
    exact ⟨hsub.trans (add_le_add hpart1 (hscale (Mf ^ 2 / μ) (by positivity))),
      hdist.trans (hscale (Mf / μ) (by positivity))⟩
  have hex : ∃ C₁ > 0, ∃ C₂ > 0, ∀ t : ℕ, 1 ≤ t →
      (∫ s, |f (weightedAvgX t x s) - optVal Y f g| ∂P) ≤ C₁ / t + C₂ / (Real.sqrt b * t) ∧
      (∫ s, Metric.infDist (weightedAvgX t x s) (feasibleSet Y g) ∂P) ≤ C₂ / (Real.sqrt b * t) := by
    have hsb_pos := Real.sqrt_pos.mpr hb
    let C₁ := 3 * A * Mf ^ 2 / μ; let D₁ := 18 * A * Mf ^ 2 / (μ * Real.sqrt b)
    let D₂ := (Real.sqrt (72 * A) * (Mf ^ 2 / μ)) * Real.sqrt (1 + 6 / b)
    let C₂ := max (D₁ + D₂) ((Real.sqrt (72 * A) * (Mf / μ)) * Real.sqrt (1 + 6 / b))
    refine ⟨C₁, by positivity, C₂, lt_of_lt_of_le (by positivity) (le_max_right _ _), fun t ht ↦ ?_⟩
    obtain ⟨hsub, hdist⟩ := hrates t ht; have ht_pos : (0 : ℝ) < t := by positivity
    have hsplit : (3 * A * Mf ^ 2 / μ) * (1 + 6 / b) / (t : ℝ) =
        C₁ / t + D₁ / (Real.sqrt b * t) := by
      dsimp [C₁, D₁]; field_simp [ht_pos.ne', hmu.ne', hsb_pos.ne', hb.ne']
      rw [Real.sq_sqrt hb.le]; ring
    have hsum_le := div_le_div_of_nonneg_right (le_max_left (D₁ + D₂)
      ((Real.sqrt (72 * A) * (Mf / μ)) * Real.sqrt (1 + 6 / b))) (mul_pos hsb_pos ht_pos).le
    rw [hsplit] at hsub; exact ⟨by linarith [show D₁ / (Real.sqrt b * t) + D₂ / (Real.sqrt b * t) =
        (D₁ + D₂) / (Real.sqrt b * t) by ring],
      hdist.trans (div_le_div_of_nonneg_right (le_max_right _ _) (mul_pos hsb_pos ht_pos).le)⟩
  exact ⟨hrates, hunif, hex⟩

/-- Generic telescoping weighted-average recurrence and explicit finite-time / `O(1/t + 1/(√b * t))`
convergence rates from any `k ≥ 1` step inequality matching the diminishing stepsize scaling. -/
theorem weighted_avg_recurrence_of_step_ineq [IsProbabilityMeasure P]
    (hAssump : IsProblemAssumption Y f g μ Mf Mg) (hxStar : xStar ∈ optSet Y f g)
    (hxY : ∀ k, 1 ≤ k → ∀ s, x k s ∈ Y) (hvY : ∀ k, 1 ≤ k → ∀ s, v k s ∈ Y)
    (hx_meas : ∀ k, 1 ≤ k → AEStronglyMeasurable (x k) P)
    (hv_meas : ∀ k, 1 ≤ k → AEStronglyMeasurable (v k) P) (hb : 0 < b)
    (hstep : ∀ k : ℕ, 1 ≤ k → ∫ s, ‖v (k + 1) s - xStar‖ ^ 2 ∂P + (2 / μ) * (2 / ((k : ℝ) + 1)) *
          ∫ s, (f (Optimization.metricProj (feasibleSet Y g) (x k s)) - optVal Y f g) ∂P ≤
        (1 - 2 / ((k : ℝ) + 1)) * ∫ s, ‖v k s - xStar‖ ^ 2 ∂P -
          (1 / 6) * b * ∫ s, Metric.infDist (x k s) (feasibleSet Y g) ^ 2 ∂P +
          (4 / μ ^ 2) * (2 / ((k : ℝ) + 1)) ^ 2 * (1 + 6 / b) * Mf ^ 2) :
    (∀ t : ℕ, 1 ≤ t → ((t : ℝ) + 1) ^ 2 / 4 * ∫ s, ‖v (t + 1) s - xStar‖ ^ 2 ∂P +
          sumSqSucc t / (((t : ℝ) + 1) * μ) * ∫ s, (f (weightedAvgW t Y g x s) - optVal Y f g) ∂P +
          b * sumSqSucc t / 24 * ∫ s, ‖weightedAvgW t Y g x s - weightedAvgX t x s‖ ^ 2 ∂P ≤
        (1 / 4) * ∫ s, ‖v 1 s - xStar‖ ^ 2 ∂P + 4 * (t : ℝ) / μ ^ 2 * (1 + 6 / b) * Mf ^ 2) ∧
    (∀ t : ℕ, 1 ≤ t → (∫ s, |f (weightedAvgX t x s) - optVal Y f g| ∂P) ≤
        (15 * Mf ^ 2 / μ) * (1 + 6 / b) / (t : ℝ) +
          (Real.sqrt 360 * (Mf ^ 2 / μ)) * Real.sqrt (1 + 6 / b) / (Real.sqrt b * (t : ℝ)) ∧
      (∫ s, Metric.infDist (weightedAvgX t x s) (feasibleSet Y g) ∂P) ≤
        (Real.sqrt 360 * (Mf / μ)) * Real.sqrt (1 + 6 / b) / (Real.sqrt b * (t : ℝ))) ∧
    (1 ≤ b → ∀ t : ℕ, 1 ≤ t → (∫ s, |f (weightedAvgX t x s) - optVal Y f g| ∂P) ≤
        (105 * Mf ^ 2 / μ) / (t : ℝ) +
          (Real.sqrt 2520 * (Mf ^ 2 / μ)) / (Real.sqrt b * (t : ℝ)) ∧
      (∫ s, Metric.infDist (weightedAvgX t x s) (feasibleSet Y g) ∂P) ≤
        (Real.sqrt 2520 * (Mf / μ)) / (Real.sqrt b * (t : ℝ))) ∧
    (∃ C₁ > 0, ∃ C₂ > 0, ∀ t : ℕ, 1 ≤ t → (∫ s, |f (weightedAvgX t x s) - optVal Y f g| ∂P) ≤
        C₁ / (t : ℝ) + C₂ / (Real.sqrt b * (t : ℝ)) ∧
      (∫ s, Metric.infDist (weightedAvgX t x s) (feasibleSet Y g) ∂P) ≤
        C₂ / (Real.sqrt b * (t : ℝ))) := by
  have htele_rec : ∀ t : ℕ, 1 ≤ t → ((t : ℝ) + 1) ^ 2 / 4 * ∫ s, ‖v (t + 1) s - xStar‖ ^ 2 ∂P +
          sumSqSucc t / (((t : ℝ) + 1) * μ) * ∫ s, (f (weightedAvgW t Y g x s) - optVal Y f g) ∂P +
          b * sumSqSucc t / 24 * ∫ s, ‖weightedAvgW t Y g x s - weightedAvgX t x s‖ ^ 2 ∂P ≤
        (1 / 4) * ∫ s, ‖v 1 s - xStar‖ ^ 2 ∂P + 4 * (t : ℝ) / μ ^ 2 * (1 + 6 / b) * Mf ^ 2 :=
    fun t ht ↦ by
      have htele := telescope_from_ge hAssump hb 1 hstep t ht
      have hj := lhs_jensen_from_sums hAssump hb hxY hx_meas ht
      simp only [Nat.cast_one, one_pow, sub_add_cancel] at htele
      linarith [show (t : ℝ) * (4 / μ ^ 2 * (1 + 6 / b) * Mf ^ 2) =
        4 * (t : ℝ) / μ ^ 2 * (1 + 6 / b) * Mf ^ 2 by ring]
  have hrec_A : ∀ t : ℕ, 1 ≤ t →
      sumSqSucc t / (((t : ℝ) + 1) * μ) * ∫ s, (f (weightedAvgW t Y g x s) - optVal Y f g) ∂P +
        b * sumSqSucc t / 24 * ∫ s, ‖weightedAvgW t Y g x s - weightedAvgX t x s‖ ^ 2 ∂P ≤
      5 * (t : ℝ) * (Mf ^ 2 / μ ^ 2) * (1 + 6 / b) := fun t ht ↦ by
    have hr := htele_rec t ht
    have hv_nn : 0 ≤ ((t : ℝ) + 1) ^ 2 / 4 * ∫ s, ‖v (t + 1) s - xStar‖ ^ 2 ∂P :=
      mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
    have hv1_bd : ∫ s, ‖v 1 s - xStar‖ ^ 2 ∂P ≤ (2 * Mf / μ) ^ 2 := by
      simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using integral_mono
        (integrable_norm_sub_sq_of_mem_Y hAssump (hvY 1 le_rfl) (hv_meas 1 le_rfl) xStar)
        (integrable_const ((2 * Mf / μ) ^ 2)) fun s ↦ pow_le_pow_left₀ (norm_nonneg _)
          (norm_sub_opt_le_of_mem hAssump (hvY 1 le_rfl s) hxStar) 2
    have hmu := hAssump.mu_pos; have hmf := hAssump.mf_pos
    have h0 : (1 / 4) * ∫ s, ‖v 1 s - xStar‖ ^ 2 ∂P ≤ Mf ^ 2 / μ ^ 2 :=
      (mul_le_mul_of_nonneg_left hv1_bd (by norm_num)).trans_eq (by ring)
    have hinit : (1 / 4) * ∫ s, ‖v 1 s - xStar‖ ^ 2 ∂P ≤ (Mf ^ 2 / μ ^ 2) * (t : ℝ) * (1 + 6 / b) :=
      (h0.trans (le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le
        (by exact_mod_cast ht) (by linarith [div_pos (by norm_num : (0 : ℝ) < 6) hb])))).trans_eq
        (mul_assoc _ _ _).symm
    linarith [show 4 * (t : ℝ) / μ ^ 2 * (1 + 6 / b) * Mf ^ 2 =
      4 * (t : ℝ) * (Mf ^ 2 / μ ^ 2) * (1 + 6 / b) by ring]
  obtain ⟨hrates, hunif, hex⟩ :=
    rates_of_weighted_avg_recurrence hAssump hb (by norm_num : (0 : ℝ) < 5) hxY hx_meas hrec_A
  refine ⟨htele_rec, ?_, ?_, hex⟩
  · simpa only [show (3 : ℝ) * 5 = 15 by norm_num, show (72 : ℝ) * 5 = 360 by norm_num] using hrates
  · simpa only [show (21 : ℝ) * 5 = 105 by norm_num,
      show (504 : ℝ) * 5 = 2520 by norm_num] using hunif

/-- Telescoping weighted-average recurrence and convergence rates when the step inequality holds
for `k ≥ 2` together with a direct bound on the `k = 1` terms. -/
theorem weighted_avg_recurrence_from_two [IsProbabilityMeasure P]
    (hAssump : IsProblemAssumption Y f g μ Mf Mg) (hxY : ∀ k, 1 ≤ k → ∀ s, x k s ∈ Y)
    (hx_meas : ∀ k, 1 ≤ k → AEStronglyMeasurable (x k) P) (hb : 0 < b)
    (hk1 : ∫ s, ‖v 2 s - xStar‖ ^ 2 ∂P +
        (2 / μ) * ∫ s, (f (Optimization.metricProj (feasibleSet Y g) (x 1 s)) - optVal Y f g) ∂P +
        (b / 6) * ∫ s, Metric.infDist (x 1 s) (feasibleSet Y g) ^ 2 ∂P ≤
      (38 / 3) * (Mf ^ 2 / μ ^ 2))
    (hstep : ∀ k : ℕ, 2 ≤ k → ∫ s, ‖v (k + 1) s - xStar‖ ^ 2 ∂P + (2 / μ) * (2 / ((k : ℝ) + 1)) *
          ∫ s, (f (Optimization.metricProj (feasibleSet Y g) (x k s)) - optVal Y f g) ∂P ≤
        (1 - 2 / ((k : ℝ) + 1)) * ∫ s, ‖v k s - xStar‖ ^ 2 ∂P -
          (1 / 6) * b * ∫ s, Metric.infDist (x k s) (feasibleSet Y g) ^ 2 ∂P +
          (4 / μ ^ 2) * (2 / ((k : ℝ) + 1)) ^ 2 * (1 + 6 / b) * Mf ^ 2) :
    (∀ t : ℕ, 1 ≤ t → ((t : ℝ) + 1) ^ 2 / 4 * ∫ s, ‖v (t + 1) s - xStar‖ ^ 2 ∂P +
          sumSqSucc t / (((t : ℝ) + 1) * μ) * ∫ s, (f (weightedAvgW t Y g x s) - optVal Y f g) ∂P +
          b * sumSqSucc t / 24 * ∫ s, ‖weightedAvgW t Y g x s - weightedAvgX t x s‖ ^ 2 ∂P ≤
        (38 / 3) * (Mf ^ 2 / μ ^ 2) + 4 * ((t : ℝ) - 1) / μ ^ 2 * (1 + 6 / b) * Mf ^ 2) ∧
    (∀ t : ℕ, 1 ≤ t → (∫ s, |f (weightedAvgX t x s) - optVal Y f g| ∂P) ≤
        (39 * Mf ^ 2 / μ) * (1 + 6 / b) / (t : ℝ) +
          (Real.sqrt 936 * (Mf ^ 2 / μ)) * Real.sqrt (1 + 6 / b) / (Real.sqrt b * (t : ℝ)) ∧
      (∫ s, Metric.infDist (weightedAvgX t x s) (feasibleSet Y g) ∂P) ≤
        (Real.sqrt 936 * (Mf / μ)) * Real.sqrt (1 + 6 / b) / (Real.sqrt b * (t : ℝ))) ∧
    (1 ≤ b → ∀ t : ℕ, 1 ≤ t → (∫ s, |f (weightedAvgX t x s) - optVal Y f g| ∂P) ≤
        (273 * Mf ^ 2 / μ) / (t : ℝ) +
          (Real.sqrt 6552 * (Mf ^ 2 / μ)) / (Real.sqrt b * (t : ℝ)) ∧
      (∫ s, Metric.infDist (weightedAvgX t x s) (feasibleSet Y g) ∂P) ≤
        (Real.sqrt 6552 * (Mf / μ)) / (Real.sqrt b * (t : ℝ))) ∧
    (∃ C₁ > 0, ∃ C₂ > 0, ∀ t : ℕ, 1 ≤ t → (∫ s, |f (weightedAvgX t x s) - optVal Y f g| ∂P) ≤
        C₁ / (t : ℝ) + C₂ / (Real.sqrt b * (t : ℝ)) ∧
      (∫ s, Metric.infDist (weightedAvgX t x s) (feasibleSet Y g) ∂P) ≤
        C₂ / (Real.sqrt b * (t : ℝ))) := by
  have htele_rec : ∀ t : ℕ, 1 ≤ t → ((t : ℝ) + 1) ^ 2 / 4 * ∫ s, ‖v (t + 1) s - xStar‖ ^ 2 ∂P +
          sumSqSucc t / (((t : ℝ) + 1) * μ) * ∫ s, (f (weightedAvgW t Y g x s) - optVal Y f g) ∂P +
          b * sumSqSucc t / 24 * ∫ s, ‖weightedAvgW t Y g x s - weightedAvgX t x s‖ ^ 2 ∂P ≤
        (38 / 3) * (Mf ^ 2 / μ ^ 2) + 4 * ((t : ℝ) - 1) / μ ^ 2 * (1 + 6 / b) * Mf ^ 2 :=
    fun t ht ↦ by
      have hj := lhs_jensen_from_sums hAssump hb hxY hx_meas ht
      rcases eq_or_lt_of_le ht with rfl | ht2
      · simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one] at hj ⊢
        linarith [show (1 + 1 : ℝ) ^ 2 / 4 * ∫ s, ‖v (1 + 1) s - xStar‖ ^ 2 ∂P =
            ∫ s, ‖v 2 s - xStar‖ ^ 2 ∂P by norm_num,
          show (38 / 3) * (Mf ^ 2 / μ ^ 2) + 4 * (1 - 1 : ℝ) / μ ^ 2 * (1 + 6 / b) * Mf ^ 2 =
            (38 / 3) * (Mf ^ 2 / μ ^ 2) by norm_num,
          show (1 / μ) * ((1 + 1) * ∫ s, (f (Optimization.metricProj (feasibleSet Y g)
              (x 1 s)) - optVal Y f g) ∂P) + (b / 24) * ((1 + 1) ^ 2 *
            ∫ s, Metric.infDist (x 1 s) (feasibleSet Y g) ^ 2 ∂P) = (2 / μ) * ∫ s, (f
              (Optimization.metricProj (feasibleSet Y g) (x 1 s)) - optVal Y f g) ∂P +
            (b / 6) * ∫ s, Metric.infDist (x 1 s) (feasibleSet Y g) ^ 2 ∂P by ring]
      · have htele := telescope_from_ge hAssump hb 2 hstep t ht2
        rw [show ((2 : ℕ) : ℝ) ^ 2 / 4 * ∫ s, ‖v 2 s - xStar‖ ^ 2 ∂P =
          ∫ s, ‖v 2 s - xStar‖ ^ 2 ∂P by norm_num] at htele
        have hsplit : ∀ F : ℕ → ℝ, ∑ k ∈ Finset.Icc 1 t, F k = F 1 + ∑ k ∈ Finset.Icc 2 t, F k :=
          fun F ↦ by rw [show Finset.Icc 1 t = insert 1 (Finset.Icc 2 t) by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
            Finset.sum_insert (by simp)]
        rw [hsplit, hsplit] at hj; simp only [Nat.cast_one] at hj
        set Lf := sumSqSucc t / (((t : ℝ) + 1) * μ) *
          ∫ s, (f (weightedAvgW t Y g x s) - optVal Y f g) ∂P
        set Ld := b * sumSqSucc t / 24 * ∫ s, ‖weightedAvgW t Y g x s - weightedAvgX t x s‖ ^ 2 ∂P
        set f1 := ∫ s, (f (Optimization.metricProj (feasibleSet Y g) (x 1 s)) - optVal Y f g) ∂P
        set d1 := ∫ s, Metric.infDist (x 1 s) (feasibleSet Y g) ^ 2 ∂P
        set fS := ∑ k ∈ Finset.Icc 2 t, ((k : ℝ) + 1) *
          ∫ s, (f (Optimization.metricProj (feasibleSet Y g) (x k s)) - optVal Y f g) ∂P
        set dS := ∑ k ∈ Finset.Icc 2 t, ((k : ℝ) + 1) ^ 2 *
          ∫ s, Metric.infDist (x k s) (feasibleSet Y g) ^ 2 ∂P
        change Lf + Ld ≤ (1 / μ) * ((1 + 1) * f1 + fS) + (b / 24) * ((1 + 1) ^ 2 * d1 + dS) at hj
        change ∫ s, ‖v 2 s - xStar‖ ^ 2 ∂P + (2 / μ) * f1 + (b / 6) * d1 ≤
            (38 / 3) * (Mf ^ 2 / μ ^ 2) at hk1
        change ((t : ℝ) + 1) ^ 2 / 4 * ∫ s, ‖v (t + 1) s - xStar‖ ^ 2 ∂P +
            (1 / μ) * fS + (b / 24) * dS ≤ ∫ s, ‖v 2 s - xStar‖ ^ 2 ∂P +
              ((t : ℝ) - ((2 : ℕ) : ℝ) + 1) * (4 / μ ^ 2 * (1 + 6 / b) * Mf ^ 2) at htele
        change ((t : ℝ) + 1) ^ 2 / 4 * ∫ s, ‖v (t + 1) s - xStar‖ ^ 2 ∂P + Lf + Ld ≤
            (38 / 3) * (Mf ^ 2 / μ ^ 2) + 4 * ((t : ℝ) - 1) / μ ^ 2 * (1 + 6 / b) * Mf ^ 2
        linarith [show (1 / μ) * ((1 + 1) * f1 + fS) + (b / 24) * ((1 + 1) ^ 2 * d1 + dS) =
            ((2 / μ) * f1 + (b / 6) * d1) + ((1 / μ) * fS + (b / 24) * dS) by ring,
          show ((t : ℝ) - ((2 : ℕ) : ℝ) + 1) * (4 / μ ^ 2 * (1 + 6 / b) * Mf ^ 2) =
            4 * ((t : ℝ) - 1) / μ ^ 2 * (1 + 6 / b) * Mf ^ 2 by push_cast; ring]
  have hrec_A : ∀ t : ℕ, 1 ≤ t →
      sumSqSucc t / (((t : ℝ) + 1) * μ) * ∫ s, (f (weightedAvgW t Y g x s) - optVal Y f g) ∂P +
        b * sumSqSucc t / 24 * ∫ s, ‖weightedAvgW t Y g x s - weightedAvgX t x s‖ ^ 2 ∂P ≤
      13 * (t : ℝ) * (Mf ^ 2 / μ ^ 2) * (1 + 6 / b) := fun t ht ↦ by
    have hr := htele_rec t ht; have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have hv_nn : 0 ≤ ((t : ℝ) + 1) ^ 2 / 4 * ∫ s, ‖v (t + 1) s - xStar‖ ^ 2 ∂P :=
      mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
    have hmu := hAssump.mu_pos; have hmf := hAssump.mf_pos
    have h1 : (38 / 3) * (Mf ^ 2 / μ ^ 2) ≤ (13 * (t : ℝ) - 4 * ((t : ℝ) - 1)) * (Mf ^ 2 / μ ^ 2) *
        (1 + 6 / b) := (mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans
      (le_mul_of_one_le_right (mul_nonneg (by linarith) (by positivity))
        (by linarith [div_pos (by norm_num : (0 : ℝ) < 6) hb]))
    linarith [show 4 * ((t : ℝ) - 1) / μ ^ 2 * (1 + 6 / b) * Mf ^ 2 =
      4 * ((t : ℝ) - 1) * (Mf ^ 2 / μ ^ 2) * (1 + 6 / b) by ring]
  obtain ⟨hrates, hunif, hex⟩ :=
    rates_of_weighted_avg_recurrence hAssump hb (by norm_num : (0 : ℝ) < 13) hxY hx_meas hrec_A
  refine ⟨htele_rec, ?_, ?_, hex⟩
  · simpa only [show (3 : ℝ) * 13 = 39 by norm_num,
      show (72 : ℝ) * 13 = 936 by norm_num] using hrates
  · simpa only [show (21 : ℝ) * 13 = 273 by norm_num,
      show (504 : ℝ) * 13 = 6552 by norm_num] using hunif
end RecurrenceEngine

/-! ### 5. Parallel weighted recurrence and Theorem 2 -/

section TheoremTwo

variable {n N : ℕ} {𝒜 Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω} {ℱ : Filtration ℕ m₀}
  {Y : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {g : 𝒜 → EuclideanSpace ℝ (Fin n) → ℝ} {μ Mf Mg c β L : ℝ} {α : ℕ → ℝ}
  {sf : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {x v : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {ω : ℕ → Fin N → Ω → 𝒜}
  {z d : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin n)}

private lemma bNp_eq_div {qN : ℝ} (hq_lt : qN < 1) : (1 - qN)⁻¹ - 1 = qN / (1 - qN) := by
  have h1q : 0 < 1 - qN := sub_pos.mpr hq_lt; field_simp [h1q.ne']; ring

private lemma bNp_pos {qN : ℝ} (hq_pos : 0 < qN) (hq_lt : qN < 1) : 0 < (1 - qN)⁻¹ - 1 := by
  rw [bNp_eq_div hq_lt]; exact div_pos hq_pos (sub_pos.mpr hq_lt)

private lemma parallel_k1_bound [IsProbabilityMeasure P]
    (hAssump : IsProblemAssumption Y f g μ Mf Mg) (hReg : HasCondRegularity P ℱ Y g N ω c)
    (hN : 0 < N) (hTraj : IsParallelTraj P ℱ Y f g α β sf x v ω z d) (hα1 : α 1 = 2 / μ)
    (hL : L ∈ Set.Ioc (0 : ℝ) 1)
    (hL_ge : ∀ s, stepOverlapCoeff g (v 1 s) (fun i ↦ ω 1 i s) (fun i ↦ d 1 i s) ≤ L)
    (hcMgL : 1 < c * Mg ^ 2 * L) (hβ : β ∈ Set.Ioo (0 : ℝ) (2 / L))
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ optSet Y f g) :
    let qN := β * (2 - β * L) / (c * Mg ^ 2); let bNp := (1 - qN)⁻¹ - 1
    ∫ s, ‖v 2 s - xStar‖ ^ 2 ∂P + (2 / μ) *
        ∫ s, (f (Optimization.metricProj (feasibleSet Y g) (x 1 s)) - optVal Y f g) ∂P +
        (bNp / 6) * ∫ s, Metric.infDist (x 1 s) (feasibleSet Y g) ^ 2 ∂P ≤
      (38 / 3) * (Mf ^ 2 / μ ^ 2) := by
  set qN := β * (2 - β * L) / (c * Mg ^ 2); set bNp := (1 - qN)⁻¹ - 1
  obtain ⟨hq_pos, hq_lt⟩ := qN_bounds hReg.c_pos hAssump.mg_pos hL hcMgL hβ
  have h1q_pos : 0 < 1 - qN := sub_pos.mpr hq_lt
  have hint_v2 := integrable_norm_sub_sq_of_mem_Y hAssump (hTraj.v_mem_Y hAssump.isClosed_Y
    hAssump.convex_Y (k := 2) (Nat.le_succ 1)) ((hTraj.v_meas (k := 2) (Nat.le_succ 1)).mono
      (ℱ.le 1)) xStar
  have hint_fx1 :=
    integrable_f_metricProj_sub_optVal_of_mem_Y hAssump ((hTraj.x_meas 1).mono (ℱ.le 1))
  have hint_dv1 := integrable_infDist_sq_of_mem_Y hAssump (hTraj.v_mem_Y hAssump.isClosed_Y
    hAssump.convex_Y (k := 1) le_rfl) ((hTraj.v_meas (k := 1) le_rfl).mono (ℱ.le 0))
  have hpart1 : ∫ s, ‖v 2 s - xStar‖ ^ 2 ∂P + (2 / μ) *
      ∫ s, (f (Optimization.metricProj (feasibleSet Y g) (x 1 s)) - optVal Y f g) ∂P ≤
      12 * (Mf ^ 2 / μ ^ 2) := by
    have hpt : ∀ s, ‖v 2 s - xStar‖ ^ 2 + (2 / μ) * (f (Optimization.metricProj (feasibleSet Y g)
        (x 1 s)) - optVal Y f g) ≤ 12 * (Mf ^ 2 / μ ^ 2) := fun s ↦ by
      have hx1Y := hTraj.x_mem_Y hAssump.isClosed_Y hAssump.convex_Y 1 s
      have hv := hAssump.lem_viter hx1Y (hTraj.sf_mem hx1Y)
        (by rw [hα1]; exact div_nonneg zero_le_two hAssump.mu_pos.le)
        (hTraj.v_eq (k := 2) (Nat.le_succ 1) s) hxStar (ρ := 1 / 2) (by norm_num)
      rw [hα1, show 2 * (2 / μ) * (1 - 1 / 2) = 2 / μ by ring, show 1 - (2 / μ) * (1 / 2) * μ = 0
        by field_simp [hAssump.mu_pos.ne']; ring, zero_mul, zero_add] at hv
      have hdist_le : ‖Optimization.metricProj (feasibleSet Y g) (x 1 s) - x 1 s‖ ≤ 2 * Mf / μ := by
        rw [norm_sub_rev, ← infDist_feasibleSet_eq_norm hAssump.isClosed_Y hAssump.convex_Y
          hAssump.nonempty_feasibleSet hAssump.convexOn_g]
        exact infDist_le_radius_of_mem_Y hAssump hx1Y
      have hmu := hAssump.mu_pos; have hmf := hAssump.mf_pos
      have hmul := (mul_le_mul_of_nonneg_left hdist_le
          (by positivity : 0 ≤ 2 * (2 / μ) * Mf)).trans_eq
        (by ring : 2 * (2 / μ) * Mf * (2 * Mf / μ) = 8 * (Mf ^ 2 / μ ^ 2))
      linarith [show (2 / μ) ^ 2 * Mf ^ 2 = 4 * (Mf ^ 2 / μ ^ 2) by ring]
    have hmono := integral_mono (hint_v2.add (hint_fx1.const_mul (2 / μ)))
      (integrable_const (12 * (Mf ^ 2 / μ ^ 2))) hpt
    change ∫ s, (‖v 2 s - xStar‖ ^ 2 + 2 / μ * (f (Optimization.metricProj (feasibleSet Y g)
      (x 1 s)) - optVal Y f g)) ∂P ≤ ∫ _, (12 * (Mf ^ 2 / μ ^ 2)) ∂P at hmono
    rw [integral_add hint_v2 (hint_fx1.const_mul (2 / μ)), integral_const_mul, integral_const,
      probReal_univ, smul_eq_mul, one_mul] at hmono; exact hmono
  have hpart2 : (bNp / 6) * ∫ s, Metric.infDist (x 1 s) (feasibleSet Y g) ^ 2 ∂P ≤
      (2 / 3) * (Mf ^ 2 / μ ^ 2) := by
    have hmono := integral_mono_ae (integrable_condExp (m := ℱ 0) (μ := P)
      (f := fun s ↦ Metric.infDist (x 1 s) (feasibleSet Y g) ^ 2)) (hint_dv1.const_mul (1 - qN))
      (condExp_infDist_sq_le_one_sub_qN_mul hAssump hReg hN hTraj le_rfl hL hL_ge hβ).2
    rw [integral_condExp (ℱ.le 0), integral_const_mul] at hmono
    have hdv1_bd : ∫ s, Metric.infDist (v 1 s) (feasibleSet Y g) ^ 2 ∂P ≤ 4 * (Mf ^ 2 / μ ^ 2) := by
      simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using integral_mono hint_dv1
        (integrable_const (4 * (Mf ^ 2 / μ ^ 2))) fun s ↦ (pow_le_pow_left₀ Metric.infDist_nonneg
          (infDist_le_radius_of_mem_Y hAssump (hTraj.v_mem_Y hAssump.isClosed_Y hAssump.convex_Y
            le_rfl s)) 2).trans_eq (by rw [div_pow, mul_pow]; ring)
    have hmul := (mul_le_mul_of_nonneg_left (hmono.trans (mul_le_mul_of_nonneg_left hdv1_bd
      h1q_pos.le)) (div_nonneg (bNp_pos hq_pos hq_lt).le (by norm_num : (0 : ℝ) ≤ 6))).trans_eq
      (by dsimp only [bNp]; rw [bNp_eq_div hq_lt]; field_simp [h1q_pos.ne']; ring :
        (bNp / 6) * ((1 - qN) * (4 * (Mf ^ 2 / μ ^ 2))) = (2 * qN / 3) * (Mf ^ 2 / μ ^ 2))
    exact hmul.trans (mul_le_mul_of_nonneg_right (by linarith) (div_nonneg (sq_nonneg Mf)
      (sq_nonneg μ)))
  linarith

private lemma parallel_k2_step [IsProbabilityMeasure P]
    (hAssump : IsProblemAssumption Y f g μ Mf Mg) (hReg : HasCondRegularity P ℱ Y g N ω c)
    (hN : 0 < N) (hTraj : IsParallelTraj P ℱ Y f g α β sf x v ω z d)
    (hα : ∀ k : ℕ, α k = 4 / (μ * ((k : ℝ) + 1))) (hL : L ∈ Set.Ioc (0 : ℝ) 1)
    (hL_ge : ∀ k : ℕ, 1 ≤ k → ∀ s,
      stepOverlapCoeff g (v k s) (fun i ↦ ω k i s) (fun i ↦ d k i s) ≤ L)
    (hcMgL : 1 < c * Mg ^ 2 * L) (hβ : β ∈ Set.Ioo (0 : ℝ) (2 / L))
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ optSet Y f g) :
    let qN := β * (2 - β * L) / (c * Mg ^ 2); let bNp := (1 - qN)⁻¹ - 1; ∀ k : ℕ, 2 ≤ k →
      ∫ s, ‖v (k + 1) s - xStar‖ ^ 2 ∂P + (2 / μ) * (2 / ((k : ℝ) + 1)) *
          ∫ s, (f (Optimization.metricProj (feasibleSet Y g) (x k s)) - optVal Y f g) ∂P ≤
        (1 - 2 / ((k : ℝ) + 1)) * ∫ s, ‖v k s - xStar‖ ^ 2 ∂P -
          (1 / 6) * bNp * ∫ s, Metric.infDist (x k s) (feasibleSet Y g) ^ 2 ∂P +
          (4 / μ ^ 2) * (2 / ((k : ℝ) + 1)) ^ 2 * (1 + 6 / bNp) * Mf ^ 2 := by
  intro qN bNp k hk; have hk1 : 1 ≤ k := by omega
  have hmu := hAssump.mu_pos; have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  have hα_nn : 0 ≤ α k := by rw [hα k]; positivity
  have hα_mul : α k * μ / 2 = 2 / ((k : ℝ) + 1) := by rw [hα k]; field_simp [hmu.ne', hk1_ne]; ring
  have hα_fact : α k = (2 / μ) * (2 / ((k : ℝ) + 1)) := by
    rw [hα k]; field_simp [hmu.ne', hk1_ne]; ring
  have hγ_le : 2 / ((k : ℝ) + 1) ≤ 2 / 3 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hα_small : 0 < 1 - α k * μ / 2 := by linarith
  obtain ⟨⟨hq_pos, hq_lt⟩, hce⟩ := thm_exp_basic hAssump hReg hN hTraj hk1 hL (hL_ge k hk1)
    hcMgL hβ hα_nn hα_small hxStar
  have hint_vk := integrable_norm_sub_sq_of_mem_Y hAssump (hTraj.v_mem_Y hAssump.isClosed_Y
    hAssump.convex_Y hk1) ((hTraj.v_meas hk1).mono (ℱ.le (k - 1))) xStar
  let C1 := P[fun t ↦ ‖v (k + 1) t - xStar‖ ^ 2 | ℱ (k - 1)]
  let C2 := P[fun t ↦
    f (Optimization.metricProj (feasibleSet Y g) (x k t)) - optVal Y f g | ℱ (k - 1)]
  let C3 := P[fun t ↦ Metric.infDist (x k t) (feasibleSet Y g) ^ 2 | ℱ (k - 1)]
  have hce' : (fun s ↦ C1 s + α k * C2 s) ≤ᵐ[P] fun s ↦ (1 - α k * μ / 2) * ‖v k s - xStar‖ ^ 2 -
      (1 / 2) * (1 - α k * μ / 2) * (qN / (1 - qN)) * C3 s +
      α k ^ 2 * (1 + 4 * (1 - qN) / (qN * (2 - α k * μ))) * Mf ^ 2 := by
    filter_upwards [hce] with s hs; simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hs
  have hint_r1 := hint_vk.const_mul (1 - α k * μ / 2)
  have hint_r2 := (integrable_condExp (f := fun t ↦ Metric.infDist (x k t) (feasibleSet Y g) ^ 2)
    (m := ℱ (k - 1)) (μ := P)).const_mul ((1 / 2) * (1 - α k * μ / 2) * (qN / (1 - qN)))
  have hint_r12 : Integrable (fun s ↦ (1 - α k * μ / 2) * ‖v k s - xStar‖ ^ 2 -
      (1 / 2) * (1 - α k * μ / 2) * (qN / (1 - qN)) * C3 s) P := hint_r1.sub hint_r2
  have hmono := integral_mono_ae ((integrable_condExp : Integrable C1 P).add
    ((integrable_condExp : Integrable C2 P).const_mul (α k)))
    (hint_r12.add (integrable_const _)) hce'
  change (∫ s, (C1 s + α k * C2 s) ∂P) ≤ ∫ s, (((1 - α k * μ / 2) * ‖v k s - xStar‖ ^ 2 -
      (1 / 2) * (1 - α k * μ / 2) * (qN / (1 - qN)) * C3 s) +
      α k ^ 2 * (1 + 4 * (1 - qN) / (qN * (2 - α k * μ))) * Mf ^ 2) ∂P at hmono
  rw [integral_add integrable_condExp (integrable_condExp.const_mul (α k)), integral_const_mul,
    integral_add hint_r12 (integrable_const _), integral_sub hint_r1 hint_r2, integral_const_mul,
    integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul,
    integral_condExp (ℱ.le (k - 1)), integral_condExp (ℱ.le (k - 1)),
    integral_condExp (ℱ.le (k - 1))] at hmono
  have hbNp_eq : bNp = qN / (1 - qN) := bNp_eq_div hq_lt; have hbNp_pos := bNp_pos hq_pos hq_lt
  have hdist_coeff : (1 / 6) * bNp ≤ (1 / 2) * (1 - α k * μ / 2) * (qN / (1 - qN)) := by
    rw [← hbNp_eq]; nlinarith
  have hnoise_coeff : 4 * (1 - qN) / (qN * (2 - α k * μ)) ≤ 6 / bNp := by
    have h1q : 0 < 1 - qN := sub_pos.mpr hq_lt
    rw [show 4 * (1 - qN) / (qN * (2 - α k * μ)) = (4 / (2 - α k * μ)) / (qN / (1 - qN)) by
      field_simp [h1q.ne', hq_pos.ne', (show 2 - α k * μ ≠ 0 by linarith)], ← hbNp_eq]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ (by linarith)).mpr (by linarith)) hbNp_pos.le
  have hterm2 : α k ^ 2 * (1 + 4 * (1 - qN) / (qN * (2 - α k * μ))) * Mf ^ 2 ≤
      (4 / μ ^ 2) * (2 / ((k : ℝ) + 1)) ^ 2 * (1 + 6 / bNp) * Mf ^ 2 := by
    rw [show α k ^ 2 = (4 / μ ^ 2) * (2 / ((k : ℝ) + 1)) ^ 2 by
      rw [hα k]; field_simp [hmu.ne', hk1_ne]; ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add (le_refl 1) hnoise_coeff) (by positivity)) (sq_nonneg Mf)
  rw [hα_mul] at hmono hdist_coeff; rw [hα_fact] at hmono hterm2
  have hdist_mul := mul_le_mul_of_nonneg_right hdist_coeff
    (integral_nonneg (μ := P) fun s ↦ sq_nonneg (Metric.infDist (x k s) (feasibleSet Y g)))
  dsimp only [qN, bNp] at *; linarith [hmono, hdist_mul, hterm2]

/-- Sharp `k = 1`-adjusted weighted recurrence for the parallel minibatch subgradient method
with stepsize `α k = 4 / (μ * (k + 1))`. -/
theorem parallel_weighted_recurrence [IsProbabilityMeasure P]
    (hAssump : IsProblemAssumption Y f g μ Mf Mg) (hReg : HasCondRegularity P ℱ Y g N ω c)
    (hN : 0 < N) (hTraj : IsParallelTraj P ℱ Y f g α β sf x v ω z d)
    (hα : ∀ k : ℕ, α k = 4 / (μ * ((k : ℝ) + 1))) (hL : L ∈ Set.Ioc (0 : ℝ) 1)
    (hL_ge : ∀ k : ℕ, 1 ≤ k → ∀ s,
      stepOverlapCoeff g (v k s) (fun i ↦ ω k i s) (fun i ↦ d k i s) ≤ L)
    (hcMgL : 1 < c * Mg ^ 2 * L) (hβ : β ∈ Set.Ioo (0 : ℝ) (2 / L))
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ optSet Y f g) :
    let qN := β * (2 - β * L) / (c * Mg ^ 2); let bNp := (1 - qN)⁻¹ - 1; ∀ t : ℕ, 1 ≤ t →
      ((t : ℝ) + 1) ^ 2 / 4 * ∫ s, ‖v (t + 1) s - xStar‖ ^ 2 ∂P +
          sumSqSucc t / (((t : ℝ) + 1) * μ) * ∫ s, (f (weightedAvgW t Y g x s) - optVal Y f g) ∂P +
          bNp * sumSqSucc t / 24 * ∫ s, ‖weightedAvgW t Y g x s - weightedAvgX t x s‖ ^ 2 ∂P ≤
        (38 / 3) * (Mf ^ 2 / μ ^ 2) + 4 * ((t : ℝ) - 1) / μ ^ 2 * (1 + 6 / bNp) * Mf ^ 2 :=
  let ⟨hq_pos, hq_lt⟩ := qN_bounds hReg.c_pos hAssump.mg_pos hL hcMgL hβ
  (weighted_avg_recurrence_from_two hAssump
    (fun k _ s ↦ hTraj.x_mem_Y hAssump.isClosed_Y hAssump.convex_Y k s)
    (fun k _ ↦ (hTraj.x_meas k).mono (ℱ.le k)) (bNp_pos hq_pos hq_lt)
    (parallel_k1_bound hAssump hReg hN hTraj (by rw [hα 1]; push_cast; ring) hL
      (hL_ge 1 le_rfl) hcMgL hβ hxStar)
    (parallel_k2_step hAssump hReg hN hTraj hα hL hL_ge hcMgL hβ hxStar)).1

/-- Explicit finite-time suboptimality and feasibility convergence rates for `weightedAvgX t x`,
displaying exact `bNp` scaling and `bNp`-uniform constants when `1 ≤ bNp`. -/
theorem theorem_mainparalg_explicit [IsProbabilityMeasure P]
    (hAssump : IsProblemAssumption Y f g μ Mf Mg) (hReg : HasCondRegularity P ℱ Y g N ω c)
    (hN : 0 < N) (hTraj : IsParallelTraj P ℱ Y f g α β sf x v ω z d)
    (hα : ∀ k : ℕ, α k = 4 / (μ * ((k : ℝ) + 1))) (hL : L ∈ Set.Ioc (0 : ℝ) 1)
    (hL_ge : ∀ k : ℕ, 1 ≤ k → ∀ s,
      stepOverlapCoeff g (v k s) (fun i ↦ ω k i s) (fun i ↦ d k i s) ≤ L)
    (hcMgL : 1 < c * Mg ^ 2 * L) (hβ : β ∈ Set.Ioo (0 : ℝ) (2 / L)) :
    let qN := β * (2 - β * L) / (c * Mg ^ 2); let bNp := (1 - qN)⁻¹ - 1
    (∀ t : ℕ, 1 ≤ t → (∫ s, |f (weightedAvgX t x s) - optVal Y f g| ∂P) ≤
        (39 * Mf ^ 2 / μ) * (1 + 6 / bNp) / (t : ℝ) +
          (Real.sqrt 936 * (Mf ^ 2 / μ)) * Real.sqrt (1 + 6 / bNp) / (Real.sqrt bNp * (t : ℝ)) ∧
      (∫ s, Metric.infDist (weightedAvgX t x s) (feasibleSet Y g) ∂P) ≤
        (Real.sqrt 936 * (Mf / μ)) * Real.sqrt (1 + 6 / bNp) / (Real.sqrt bNp * (t : ℝ))) ∧
    (1 ≤ bNp → ∀ t : ℕ, 1 ≤ t → (∫ s, |f (weightedAvgX t x s) - optVal Y f g| ∂P) ≤
        (273 * Mf ^ 2 / μ) / (t : ℝ) +
          (Real.sqrt 6552 * (Mf ^ 2 / μ)) / (Real.sqrt bNp * (t : ℝ)) ∧
      (∫ s, Metric.infDist (weightedAvgX t x s) (feasibleSet Y g) ∂P) ≤
        (Real.sqrt 6552 * (Mf / μ)) / (Real.sqrt bNp * (t : ℝ))) := by
  obtain ⟨xStar, hxStar⟩ := hAssump.nonempty_optSet
  obtain ⟨hq_pos, hq_lt⟩ := qN_bounds hReg.c_pos hAssump.mg_pos hL hcMgL hβ
  have h := weighted_avg_recurrence_from_two hAssump
    (fun k _ s ↦ hTraj.x_mem_Y hAssump.isClosed_Y hAssump.convex_Y k s)
    (fun k _ ↦ (hTraj.x_meas k).mono (ℱ.le k)) (bNp_pos hq_pos hq_lt)
    (parallel_k1_bound hAssump hReg hN hTraj (by rw [hα 1]; push_cast; ring) hL
      (hL_ge 1 le_rfl) hcMgL hβ hxStar)
    (parallel_k2_step hAssump hReg hN hTraj hα hL hL_ge hcMgL hβ hxStar)
  exact ⟨h.2.1, h.2.2.1⟩

/-- Theorem 2: sublinear `O(1 / t + 1 / (√b_N^p * t))` expected suboptimality and
`O(1 / (√b_N^p * t))` expected feasibility violation rates for the weighted average iterates
`weightedAvgX t x` of the parallel random minibatch subgradient algorithm. -/
theorem theorem_mainparalg [IsProbabilityMeasure P]
    (hAssump : IsProblemAssumption Y f g μ Mf Mg) (hReg : HasCondRegularity P ℱ Y g N ω c)
    (hN : 0 < N) (hTraj : IsParallelTraj P ℱ Y f g α β sf x v ω z d)
    (hα : ∀ k : ℕ, α k = 4 / (μ * ((k : ℝ) + 1))) (hL : L ∈ Set.Ioc (0 : ℝ) 1)
    (hL_ge : ∀ k : ℕ, 1 ≤ k → ∀ s,
      stepOverlapCoeff g (v k s) (fun i ↦ ω k i s) (fun i ↦ d k i s) ≤ L)
    (hcMgL : 1 < c * Mg ^ 2 * L) (hβ : β ∈ Set.Ioo (0 : ℝ) (2 / L)) :
    let qN := β * (2 - β * L) / (c * Mg ^ 2); let bNp := (1 - qN)⁻¹ - 1
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ t : ℕ, 1 ≤ t → (∫ s, |f (weightedAvgX t x s) - optVal Y f g| ∂P) ≤
        C₁ / (t : ℝ) + C₂ / (Real.sqrt bNp * (t : ℝ)) ∧
      (∫ s, Metric.infDist (weightedAvgX t x s) (feasibleSet Y g) ∂P) ≤
        C₂ / (Real.sqrt bNp * (t : ℝ)) := by
  obtain ⟨xStar, hxStar⟩ := hAssump.nonempty_optSet
  obtain ⟨hq_pos, hq_lt⟩ := qN_bounds hReg.c_pos hAssump.mg_pos hL hcMgL hβ
  exact (weighted_avg_recurrence_from_two hAssump
    (fun k _ s ↦ hTraj.x_mem_Y hAssump.isClosed_Y hAssump.convex_Y k s)
    (fun k _ ↦ (hTraj.x_meas k).mono (ℱ.le k)) (bNp_pos hq_pos hq_lt)
    (parallel_k1_bound hAssump hReg hN hTraj (by rw [hα 1]; push_cast; ring) hL
      (hL_ge 1 le_rfl) hcMgL hβ hxStar)
    (parallel_k2_step hAssump hReg hN hTraj hα hL hL_ge hcMgL hβ hxStar)).2.2.2
end TheoremTwo
end Papers.arxiv_1903_02117

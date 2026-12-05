module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis Wei, Karthikeyan Natesan Ramamurthy,
   Flavio du Pin Calmon, "Optimized Score Transformation for Consistent Fair Classification",
   Journal of Machine Learning Research 22 (2021) 1-78 / arXiv:1906.00066 (v3),
   https://arxiv.org/abs/1906.00066. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1906_00066.PrimalOptimalityLemmas

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Asymptotic Primal Optimality (Theorem 5 / `thm:primalOpt`, Lemmas 18 & 25)

This module formalizes Assumption 9 (`ass:strongConvex`), Lemma 25 (`lem:primalConsistency7`),
Lemma 18 (`lem:primalConsistency6`), **Theorem 5 (`thm:primalOpt`, `20-1143.tex:638-644`)**, and
the joint MSP+GEO non-vacuity witness on `witnessMeasure` (`Fin 2 × Fin 2`) under
`P_r.prod (Measure.infinitePi fun _ ↦ P)` for a pre-trained or sample-split score estimator `rHat`.

## Main declarations

- `Papers.arxiv_1906_00066.DualStrongConvexityFor`: Assumption 9 (`ass:strongConvex`).
- `Papers.arxiv_1906_00066.dualSurrogate_second_order_integral_eq`,
  `Papers.arxiv_1906_00066.integral_sq_dot_sub_le_of_strongConvex`,
  `Papers.arxiv_1906_00066.lem_primalConsistency7_msp`,
  `Papers.arxiv_1906_00066.lem_primalConsistency7_geo`: Lemma 25 (`lem:primalConsistency7`).
- `Papers.arxiv_1906_00066.lem_primalConsistency6_msp`,
  `Papers.arxiv_1906_00066.lem_primalConsistency6_geo`: Lemma 18 (`lem:primalConsistency6`).
- `Papers.arxiv_1906_00066.thm_primalOpt_msp`,
  `Papers.arxiv_1906_00066.thm_primalOpt_geo`,
  `Papers.arxiv_1906_00066.witnessMeasure_joint_msp_and_geo_primalOpt`: Theorem 5 and witness.
-/

public section

namespace Papers.arxiv_1906_00066

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal ProbabilityTheory Topology

/-! ### Assumption 9 (`ass:strongConvex`) and Lemma 25 (`lem:primalConsistency7`) -/
section Assumption9_and_Lemma25

private lemma measurable_sSurrogate : Measurable (Function.uncurry sSurrogate) := by
  have heq : Function.uncurry sSurrogate = fun p : ℝ × ℝ ↦
      if p.2 = 0 then (if p.1 < -1 then 1 / p.1 ^ 2 else 0)
      else if p.2 = 1 then (if 1 < p.1 then 1 / p.1 ^ 2 else 0)
      else if p.1 = 0 then p.2 * (1 - p.2)
      else (1 - (1 + (1 - 2 * p.2) * p.1) / √((1 + p.1) ^ 2 - 4 * p.2 * p.1)) /
        (2 * p.1 ^ 2) := by
    ext ⟨_, _⟩; exact sSurrogate_def _ _
  rw [heq]
  have hs0 : MeasurableSet {p : ℝ × ℝ | p.2 = 0} :=
    (measurableSet_singleton 0).preimage measurable_snd
  have hs1 : MeasurableSet {p : ℝ × ℝ | p.2 = 1} :=
    (measurableSet_singleton 1).preimage measurable_snd
  have hf0 : MeasurableSet {p : ℝ × ℝ | p.1 = 0} :=
    (measurableSet_singleton 0).preimage measurable_fst
  refine Measurable.ite hs0 ?_ ?_
  · refine Measurable.ite (measurableSet_lt measurable_fst measurable_const) ?_ measurable_const
    fun_prop
  · refine Measurable.ite hs1 ?_ ?_
    · refine Measurable.ite (measurableSet_lt measurable_const measurable_fst) ?_ measurable_const
      fun_prop
    · refine Measurable.ite hf0 (by fun_prop) ?_
      fun_prop

private lemma intervalIntegrable_Taylor_sSurrogate (a b : ℝ) {r : ℝ} (hr : r ∈ Icc 0 1) :
    IntervalIntegrable
      (fun u : ℝ ↦ (1 - u) * (b - a) ^ 2 * sSurrogate (a + u * (b - a)) r) volume 0 1 := by
  have hmeas : Measurable (fun u : ℝ ↦
      (1 - u) * (b - a) ^ 2 * sSurrogate (a + u * (b - a)) r) := by
    have hs : Measurable (fun t : ℝ ↦ sSurrogate t r) :=
      measurable_sSurrogate.comp (measurable_id.prodMk measurable_const)
    exact ((measurable_const.sub measurable_id).mul measurable_const).mul
      (hs.comp (measurable_const.add (measurable_id.mul measurable_const)))
  refine (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ (b - a) ^ 2) volume 0 1)
    |>.mono_fun' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
  rw [uIoc_of_le zero_le_one] at hu
  have hu_nn : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
  have hu_le : 1 - u ≤ 1 := by linarith [hu.1]
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hu_nn, abs_of_nonneg (sq_nonneg _),
    abs_of_nonneg (sSurrogate_nonneg _ hr)]
  exact (mul_le_of_le_one_right (mul_nonneg hu_nn (sq_nonneg _))
    (sSurrogate_le_one _ hr)).trans (mul_le_of_le_one_left (sq_nonneg _) hu_le)

private lemma intervalIntegral_eq_sub_of_hasDerivAt_except_one
    {φ φ' : ℝ → ℝ} (hcont : Continuous φ) {c : ℝ}
    (hderiv : ∀ u : ℝ, u ≠ c → HasDerivAt φ (φ' u) u)
    (hint : IntervalIntegrable φ' volume 0 1) :
    ∫ u in (0 : ℝ)..1, φ' u = φ 1 - φ 0 := by
  by_cases hc : c ∈ Ioo (0 : ℝ) 1
  · have hc_mem : c ∈ uIcc (0 : ℝ) 1 := Set.Icc_subset_uIcc ⟨hc.1.le, hc.2.le⟩
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (f := φ) (f' := φ')
      hc.1 (fun u hu ↦ hderiv u hu.2.ne)
      (hint.mono_set (Set.uIcc_subset_uIcc left_mem_uIcc hc_mem))
      (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (f := φ) (f' := φ')
      hc.2 (fun u hu ↦ hderiv u hu.1.ne')
      (hint.mono_set (Set.uIcc_subset_uIcc hc_mem right_mem_uIcc))
      (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hint.mono_set (Set.uIcc_subset_uIcc left_mem_uIcc hc_mem))
      (hint.mono_set (Set.uIcc_subset_uIcc hc_mem right_mem_uIcc))
    linarith
  · exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (f := φ) (f' := φ')
      zero_lt_one (fun u hu ↦ hderiv u fun heq ↦ hc (heq ▸ hu)) hint
      (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)

/-- Exact integral-FTC second-order Taylor remainder for `dualSurrogate`:
`g(b; r) - g(a; r) - (-r*(a; r))(b - a) = ∫_0^1 (1 - u)(b - a)^2 s(a + u(b - a); r) du`. -/
theorem dualSurrogate_second_order_integral_eq (a b : ℝ) {r : ℝ} (hr : r ∈ Icc 0 1) :
    dualSurrogate b r - dualSurrogate a r - (-rStar a r) * (b - a) =
      ∫ u in (0 : ℝ)..1, (1 - u) * (b - a) ^ 2 * sSurrogate (a + u * (b - a)) r := by
  by_cases hba : b = a
  · subst hba; simp
  have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr hba
  let φ : ℝ → ℝ := fun u ↦
    dualSurrogate (a + u * (b - a)) r + (1 - u) * (b - a) * (-rStar (a + u * (b - a)) r)
  let φ' : ℝ → ℝ := fun u ↦ (1 - u) * (b - a) ^ 2 * sSurrogate (a + u * (b - a)) r
  have hφ_cont : Continuous φ := by
    have hlin : Continuous (fun u : ℝ ↦ a + u * (b - a)) :=
      continuous_const.add (continuous_id.mul continuous_const)
    have h1 : Continuous (fun u : ℝ ↦ dualSurrogate (a + u * (b - a)) r) :=
      continuousOn_dualSurrogate.comp_continuous (hlin.prodMk continuous_const)
        fun _ ↦ ⟨trivial, hr⟩
    have h2 : Continuous (fun u : ℝ ↦ (1 - u) * (b - a) * (-rStar (a + u * (b - a)) r)) :=
      ((continuous_const.sub continuous_id).mul continuous_const).mul
        ((continuous_rStar_left hr).comp hlin).neg
    exact h1.add h2
  have hφ_deriv_of : ∀ u : ℝ,
      HasDerivAt (fun t ↦ -rStar t r) (sSurrogate (a + u * (b - a)) r) (a + u * (b - a)) →
      HasDerivAt φ (φ' u) u := fun u hdr ↦ by
    have hlin : HasDerivAt (fun u' : ℝ ↦ a + u' * (b - a)) (b - a) u :=
      (((hasDerivAt_id' u).mul_const (b - a)).const_add a).congr_deriv (by ring)
    have hd1 : HasDerivAt (fun u' : ℝ ↦ dualSurrogate (a + u' * (b - a)) r)
        (-rStar (a + u * (b - a)) r * (b - a)) u :=
      HasDerivAt.comp (h₂ := fun t : ℝ ↦ dualSurrogate t r) u
        (hasDerivAt_dualSurrogate (a + u * (b - a)) hr) hlin
    have hd_pref : HasDerivAt (fun u' : ℝ ↦ (1 - u') * (b - a)) (-(b - a)) u := by
      have h1u : HasDerivAt (fun u' : ℝ ↦ 1 - u') (-1) u :=
        ((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u)).congr_deriv (by ring)
      exact (h1u.mul_const (b - a)).congr_deriv (by ring)
    have hd_nr : HasDerivAt (fun u' : ℝ ↦ -rStar (a + u' * (b - a)) r)
        (sSurrogate (a + u * (b - a)) r * (b - a)) u :=
      HasDerivAt.comp (h₂ := fun t : ℝ ↦ -rStar t r) u hdr hlin
    have hd2 := hd_pref.mul hd_nr
    exact (hd1.add hd2).congr_deriv (by dsimp [φ']; ring)
  have hint := intervalIntegrable_Taylor_sSurrogate a b hr
  have hFTC : ∫ u in (0 : ℝ)..1, φ' u = φ 1 - φ 0 := by
    rcases eq_or_lt_of_le hr.1 with rfl | hr0
    · refine intervalIntegral_eq_sub_of_hasDerivAt_except_one hφ_cont (c := (-1 - a) / (b - a))
        (fun u hu ↦ hφ_deriv_of u (hasDerivAt_neg_rStar_zero fun heq ↦ hu ?_)) hint
      field_simp [hba_ne]; linarith
    · rcases eq_or_lt_of_le hr.2 with rfl | hr1
      · refine intervalIntegral_eq_sub_of_hasDerivAt_except_one hφ_cont (c := (1 - a) / (b - a))
          (fun u hu ↦ hφ_deriv_of u (hasDerivAt_neg_rStar_one fun heq ↦ hu ?_)) hint
        field_simp [hba_ne]; linarith
      · exact intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun u _ ↦ hφ_deriv_of u (hasDerivAt_neg_rStar_sSurrogate _ ⟨hr0, hr1⟩)) hint
  have h1 : φ 1 = dualSurrogate b r := by simp [φ]
  have h0 : φ 0 = dualSurrogate a r + (b - a) * (-rStar a r) := by simp [φ]
  linarith [hFTC, h1, h0]

/-- **Assumption 9 (`ass:strongConvex`, `20-1143.tex:893-898`)** at `(lamStar, lam)` with curvature
parameter `τ > 0`. -/
def DualStrongConvexityFor {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (f : Ω → ι → ℝ) [Fintype ι] (r : Ω → ℝ) (lamStar lam : ι → ℝ) (τ : ℝ) : Prop :=
  0 < τ ∧ ∀ α ∈ Icc (0 : ℝ) 1,
    let barLam : ι → ℝ := α • lam + (1 - α) • lamStar
    τ * ∫ ω, (∑ i : ι, (lam i - lamStar i) * f ω i) ^ 2 ∂P ≤
      ∫ ω, sSurrogate (∑ i : ι, barLam i * f ω i) (r ω) *
        (∑ i : ι, (lam i - lamStar i) * f ω i) ^ 2 ∂P

/-- Generic deterministic $L_2$ error bound for **Lemma 25 (`lem:primalConsistency7`)** via 1D
integral Taylor remainder + Fubini swap + Assumption 9 (`DualStrongConvexityFor`):
$\mathbb{E}[|(\hat{\lambda} - \lambda^*)^T \mathbf{f}|^2] \le
\frac{4}{\tau}(J(\hat{\lambda}) - J(\lambda^*))$. -/
theorem integral_sq_dot_sub_le_of_strongConvex {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] (P : Measure Ω) [IsProbabilityMeasure P] (f : Ω → ι → ℝ)
    (hf_meas : ∀ i, Measurable (fun ω ↦ f ω i)) (hf_bdd : ∃ M, ∀ ω i, |f ω i| ≤ M)
    (r : Ω → ℝ) (hr_meas : Measurable r) (hr_mem : ∀ ω, r ω ∈ Icc 0 1)
    {ε τ : ℝ} (hε : 0 ≤ ε) (lamStar lamHat : ι → ℝ)
    (hmin : ∀ lam : ι → ℝ,
      (∫ ω, dualSurrogate (∑ i : ι, lamStar i * f ω i) (r ω) ∂P + ε * ∑ i : ι, |lamStar i|) ≤
        (∫ ω, dualSurrogate (∑ i : ι, lam i * f ω i) (r ω) ∂P + ε * ∑ i : ι, |lam i|))
    (hSC : DualStrongConvexityFor P f r lamStar lamHat τ) :
    ∫ ω, (∑ i : ι, (lamHat i - lamStar i) * f ω i) ^ 2 ∂P ≤
      (4 / τ) * ((∫ ω, dualSurrogate (∑ i : ι, lamHat i * f ω i) (r ω) ∂P +
          ε * ∑ i : ι, |lamHat i|) -
        (∫ ω, dualSurrogate (∑ i : ι, lamStar i * f ω i) (r ω) ∂P +
          ε * ∑ i : ι, |lamStar i|)) := by
  obtain ⟨M, hM⟩ := hf_bdd
  let lamMid : ι → ℝ := (1 / 2 : ℝ) • lamHat + (1 / 2 : ℝ) • lamStar
  let d : Ω → ℝ := fun ω ↦ ∑ i : ι, (lamHat i - lamStar i) * f ω i
  let a : Ω → ℝ := fun ω ↦ ∑ i : ι, lamMid i * f ω i
  let b₁ : Ω → ℝ := fun ω ↦ ∑ i : ι, lamHat i * f ω i
  let b₂ : Ω → ℝ := fun ω ↦ ∑ i : ι, lamStar i * f ω i
  have hdiff1 : ∀ ω, b₁ ω - a ω = (1 / 2 : ℝ) * d ω := fun ω ↦ by
    dsimp only [b₁, a, d, lamMid, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hdiff2 : ∀ ω, b₂ ω - a ω = -(1 / 2 : ℝ) * d ω := fun ω ↦ by
    dsimp only [b₂, a, d, lamMid, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hdot_meas_bdd : ∀ (lam : ι → ℝ), Measurable (fun ω ↦ ∑ i : ι, lam i * f ω i) ∧
      ∃ C, ∀ ω, |∑ i : ι, lam i * f ω i| ≤ C := fun lam ↦ by
    refine ⟨Finset.measurable_sum Finset.univ fun i _ ↦ (hf_meas i).const_mul _,
      (∑ i : ι, |lam i|) * M, fun ω ↦ ?_⟩
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp_rw [abs_mul]
    exact (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hM ω i) (abs_nonneg _)).trans_eq
      (Finset.sum_mul _ _ _).symm
  have hg_int : ∀ lam : ι → ℝ,
      Integrable (fun ω ↦ dualSurrogate (∑ i : ι, lam i * f ω i) (r ω)) P := fun lam ↦ by
    obtain ⟨hm, C, hC⟩ := hdot_meas_bdd lam
    have hsm : Measurable (fun ω ↦ dualSurrogate (∑ i : ι, lam i * f ω i) (r ω)) :=
      (continuousOn_iff_continuous_domRestrict.mp continuousOn_dualSurrogate).measurable.comp
        ((hm.prodMk hr_meas).subtype_mk (h := fun ω ↦ ⟨trivial, hr_mem ω⟩))
    refine Integrable.of_bound hsm.aestronglyMeasurable (Real.log 2 + C)
      (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    exact (abs_dualSurrogate_le _ (hr_mem ω)).trans (add_le_add le_rfl (hC ω))
  obtain ⟨hd_meas, Cd, hCd⟩ := hdot_meas_bdd (lamHat - lamStar)
  have hpt_id : ∀ ω, (1 / 2 : ℝ) * dualSurrogate (b₁ ω) (r ω) +
        (1 / 2 : ℝ) * dualSurrogate (b₂ ω) (r ω) - dualSurrogate (a ω) (r ω) =
      (∫ u in (0 : ℝ)..1, (1 / 8 : ℝ) * (1 - u) *
        sSurrogate (a ω + u * (b₁ ω - a ω)) (r ω) * d ω ^ 2) +
      (∫ u in (0 : ℝ)..1, (1 / 8 : ℝ) * (1 - u) *
        sSurrogate (a ω + u * (b₂ ω - a ω)) (r ω) * d ω ^ 2) := fun ω ↦ by
    have ht1 := dualSurrogate_second_order_integral_eq (a ω) (b₁ ω) (hr_mem ω)
    have ht2 := dualSurrogate_second_order_integral_eq (a ω) (b₂ ω) (hr_mem ω)
    have heq1 : (∫ u in (0 : ℝ)..1, (1 - u) * (b₁ ω - a ω) ^ 2 *
          sSurrogate (a ω + u * (b₁ ω - a ω)) (r ω)) =
        2 * ∫ u in (0 : ℝ)..1, (1 / 8 : ℝ) * (1 - u) *
          sSurrogate (a ω + u * (b₁ ω - a ω)) (r ω) * d ω ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      rw [hdiff1 ω]; ring
    have heq2 : (∫ u in (0 : ℝ)..1, (1 - u) * (b₂ ω - a ω) ^ 2 *
          sSurrogate (a ω + u * (b₂ ω - a ω)) (r ω)) =
        2 * ∫ u in (0 : ℝ)..1, (1 / 8 : ℝ) * (1 - u) *
          sSurrogate (a ω + u * (b₂ ω - a ω)) (r ω) * d ω ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      rw [hdiff2 ω]; ring
    have hzero : (-rStar (a ω) (r ω)) * (b₁ ω - a ω) + (-rStar (a ω) (r ω)) * (b₂ ω - a ω) = 0 := by
      rw [hdiff1 ω, hdiff2 ω]; ring
    linarith
  let ν : Measure ℝ := (volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)
  have hν_fin : IsFiniteMeasure ν := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioc]
    norm_num⟩
  have hterm_swap : ∀ (cLam : ℝ → ι → ℝ),
      (∀ u ∈ Ioc (0 : ℝ) 1, ∃ α ∈ Icc (0 : ℝ) 1, cLam u = α • lamHat + (1 - α) • lamStar) →
      Continuous (fun u : ℝ ↦ (fun i : ι ↦ cLam u i)) →
      (1 / 16 : ℝ) * τ * ∫ ω, d ω ^ 2 ∂P ≤
        ∫ ω, (∫ u in (0 : ℝ)..1, (1 / 8 : ℝ) * (1 - u) *
          sSurrogate (∑ i : ι, cLam u i * f ω i) (r ω) * d ω ^ 2) ∂P := by
    intro cLam hc_mem hc_cont
    let F : Ω × ℝ → ℝ := fun p ↦ (1 / 8 : ℝ) * (1 - p.2) *
      sSurrogate (∑ i : ι, cLam p.2 i * f p.1 i) (r p.1) * d p.1 ^ 2
    have hF_meas : Measurable F := by
      have hm1 : Measurable (fun p : Ω × ℝ ↦ ∑ i : ι, cLam p.2 i * f p.1 i) :=
        Finset.measurable_sum Finset.univ fun i _ ↦
          (((continuous_apply i).comp hc_cont).measurable.comp measurable_snd).mul
            ((hf_meas i).comp measurable_fst)
      exact ((measurable_const.mul (measurable_const.sub measurable_snd)).mul
        (measurable_sSurrogate.comp (hm1.prodMk (hr_meas.comp measurable_fst)))).mul
        ((hd_meas.comp measurable_fst).pow_const 2)
    have hS_null : (P.prod ν) {p : Ω × ℝ | p.2 ∉ Ioc (0 : ℝ) 1} = 0 := by
      have heq : {p : Ω × ℝ | p.2 ∉ Ioc (0 : ℝ) 1} =
          (Set.univ : Set Ω) ×ˢ (Ioc (0 : ℝ) 1)ᶜ := by
        ext p; simp
      rw [heq, Measure.prod_prod, Measure.restrict_apply measurableSet_Ioc.compl,
        compl_inter_self, measure_empty, mul_zero]
    have hF_int : Integrable F (P.prod ν) := by
      refine Integrable.of_bound hF_meas.aestronglyMeasurable ((1 / 8 : ℝ) * Cd ^ 2) ?_
      filter_upwards [ae_iff.mpr hS_null] with p hp
      have hp_mem : p.2 ∈ Ioc (0 : ℝ) 1 := hp
      have h1u_nn : 0 ≤ 1 - p.2 := sub_nonneg.mpr hp_mem.2
      have h1u_le : 1 - p.2 ≤ 1 := by linarith [hp_mem.1]
      have hs_nn := sSurrogate_nonneg (∑ i : ι, cLam p.2 i * f p.1 i) (hr_mem p.1)
      have hs_le := sSurrogate_le_one (∑ i : ι, cLam p.2 i * f p.1 i) (hr_mem p.1)
      have hcd : d p.1 ^ 2 ≤ Cd ^ 2 := by
        have h : |d p.1| ≤ Cd := by simpa [d] using hCd p.1
        nlinarith [abs_le.mp h]
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc (1 / 8 : ℝ) * (1 - p.2) *
            sSurrogate (∑ i : ι, cLam p.2 i * f p.1 i) (r p.1) * d p.1 ^ 2
          ≤ (1 / 8 : ℝ) * 1 * 1 * Cd ^ 2 := by
            refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h1u_le (by norm_num))
              hs_le hs_nn (by positivity)) hcd (sq_nonneg _) (by positivity)
        _ = (1 / 8 : ℝ) * Cd ^ 2 := by ring
    have hswap := MeasureTheory.integral_integral_swap (f := fun ω u ↦ F (ω, u)) hF_int
    have hinterval : ∀ ω : Ω, (∫ u in (0 : ℝ)..1, (1 / 8 : ℝ) * (1 - u) *
          sSurrogate (∑ i : ι, cLam u i * f ω i) (r ω) * d ω ^ 2) =
        ∫ u in Ioc (0 : ℝ) 1, F (ω, u) ∂volume :=
      fun ω ↦ intervalIntegral.integral_of_le zero_le_one
    simp_rw [hinterval]
    change (1 / 16 : ℝ) * τ * ∫ ω, d ω ^ 2 ∂P ≤ ∫ ω, ∫ u, F (ω, u) ∂ν ∂P
    rw [hswap]
    have hRHS_eq : (1 / 16 : ℝ) * τ * ∫ ω, d ω ^ 2 ∂P =
        ∫ u : ℝ, (1 / 8 : ℝ) * (1 - u) * (τ * ∫ ω, d ω ^ 2 ∂P) ∂ν := by
      have hconst_int : ∫ u : ℝ, (1 - u) ∂ν = 1 / 2 := by
        rw [← intervalIntegral.integral_of_le zero_le_one]
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun u : ℝ ↦ u - u ^ 2 / 2) (f' := fun u : ℝ ↦ 1 - u) (a := (0 : ℝ)) (b := 1)
          (fun u _ ↦ by
            have hd2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) u u := by
              simpa using ((hasDerivAt_pow 2 u).div_const 2).congr_deriv (by ring)
            exact ((hasDerivAt_id' u).sub hd2).congr_deriv (by ring))
          ((continuous_const.sub continuous_id).intervalIntegrable 0 1)
        simpa [one_div] using hftc.trans (by norm_num)
      have hlin : (fun u : ℝ ↦ (1 / 8 : ℝ) * (1 - u) * (τ * ∫ ω, d ω ^ 2 ∂P)) =
          fun u : ℝ ↦ (1 / 8 : ℝ) * (τ * ∫ ω, d ω ^ 2 ∂P) * (1 - u) := by
        ext u; ring
      rw [hlin, integral_const_mul, hconst_int]
      ring
    rw [hRHS_eq]
    have hpt_u : ∀ᵐ u ∂ν, (1 / 8 : ℝ) * (1 - u) * (τ * ∫ ω, d ω ^ 2 ∂P) ≤
        ∫ ω, F (ω, u) ∂P := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      obtain ⟨α, hα, hc_eq⟩ := hc_mem u hu
      have hsc_u := hSC.2 α hα
      rw [← hc_eq] at hsc_u
      have hFu : ∫ ω, F (ω, u) ∂P = (1 / 8 : ℝ) * (1 - u) *
          ∫ ω, sSurrogate (∑ i : ι, cLam u i * f ω i) (r ω) * d ω ^ 2 ∂P := by
        have hF_eq : (fun ω ↦ F (ω, u)) = fun ω ↦ ((1 / 8 : ℝ) * (1 - u)) *
            (sSurrogate (∑ i : ι, cLam u i * f ω i) (r ω) * d ω ^ 2) := by
          ext ω; dsimp [F]; ring
        rw [hF_eq, integral_const_mul]
      rw [hFu]
      exact mul_le_mul_of_nonneg_left hsc_u (mul_nonneg (by norm_num) (sub_nonneg.mpr hu.2))
    have hL_int : Integrable (fun u : ℝ ↦ (1 / 8 : ℝ) * (1 - u) * (τ * ∫ ω, d ω ^ 2 ∂P)) ν := by
      have hlin : Continuous (fun u : ℝ ↦ (1 / 8 : ℝ) * (1 - u) * (τ * ∫ ω, d ω ^ 2 ∂P)) :=
        (continuous_const.mul (continuous_const.sub continuous_id)).mul continuous_const
      exact (hlin.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hR_int : Integrable (fun u : ℝ ↦ ∫ ω, F (ω, u) ∂P) ν := hF_int.integral_prod_right
    exact integral_mono_ae hL_int hR_int hpt_u
  let cLam1 : ℝ → ι → ℝ := fun u ↦ ((1 / 2 + u / 2 : ℝ) • lamHat + (1 / 2 - u / 2 : ℝ) • lamStar)
  let cLam2 : ℝ → ι → ℝ := fun u ↦ ((1 / 2 - u / 2 : ℝ) • lamHat + (1 / 2 + u / 2 : ℝ) • lamStar)
  have hc1_mem : ∀ u ∈ Ioc (0 : ℝ) 1,
      ∃ α ∈ Icc (0 : ℝ) 1, cLam1 u = α • lamHat + (1 - α) • lamStar :=
    fun u hu ↦ ⟨1 / 2 + u / 2, ⟨by linarith [hu.1], by linarith [hu.2]⟩, by
      ext i; simp only [cLam1, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring⟩
  have hc2_mem : ∀ u ∈ Ioc (0 : ℝ) 1,
      ∃ α ∈ Icc (0 : ℝ) 1, cLam2 u = α • lamHat + (1 - α) • lamStar :=
    fun u hu ↦ ⟨1 / 2 - u / 2, ⟨by linarith [hu.2], by linarith [hu.1]⟩, by
      ext i; simp only [cLam2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring⟩
  have hc1_cont : Continuous (fun u : ℝ ↦ (fun i : ι ↦ cLam1 u i)) :=
    continuous_pi fun _ ↦
      ((continuous_const.add (continuous_id.div_const 2)).mul continuous_const).add
        ((continuous_const.sub (continuous_id.div_const 2)).mul continuous_const)
  have hc2_cont : Continuous (fun u : ℝ ↦ (fun i : ι ↦ cLam2 u i)) :=
    continuous_pi fun _ ↦
      ((continuous_const.sub (continuous_id.div_const 2)).mul continuous_const).add
        ((continuous_const.add (continuous_id.div_const 2)).mul continuous_const)
  have hs1 := hterm_swap cLam1 hc1_mem hc1_cont
  have hs2 := hterm_swap cLam2 hc2_mem hc2_cont
  have hmatch1 : ∀ ω u, (∑ i : ι, cLam1 u i * f ω i) = a ω + u * (b₁ ω - a ω) := fun ω u ↦ by
    dsimp only [cLam1, a, b₁, lamMid, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have hmatch2 : ∀ ω u, (∑ i : ι, cLam2 u i * f ω i) = a ω + u * (b₂ ω - a ω) := fun ω u ↦ by
    dsimp only [cLam2, a, b₂, lamMid, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  simp_rw [hmatch1] at hs1
  simp_rw [hmatch2] at hs2
  have hlin_int : ∀ (lam : ι → ℝ),
      (∀ ω, ((∑ i : ι, lam i * f ω i) - a ω) ^ 2 = (1 / 4 : ℝ) * d ω ^ 2) →
      Integrable (fun ω ↦ ∫ u in (0 : ℝ)..1, (1 / 8 : ℝ) * (1 - u) *
        sSurrogate (a ω + u * ((∑ i : ι, lam i * f ω i) - a ω)) (r ω) * d ω ^ 2) P := by
    intro lam hsq
    have heq : (fun ω ↦ ∫ u in (0 : ℝ)..1, (1 / 8 : ℝ) * (1 - u) *
          sSurrogate (a ω + u * ((∑ i : ι, lam i * f ω i) - a ω)) (r ω) * d ω ^ 2) =
        fun ω ↦ (1 / 2 : ℝ) * (dualSurrogate (∑ i : ι, lam i * f ω i) (r ω) -
          dualSurrogate (a ω) (r ω) - (-rStar (a ω) (r ω)) * ((∑ i : ι, lam i * f ω i) - a ω)) := by
      ext ω
      have ht := dualSurrogate_second_order_integral_eq (a ω) (∑ i : ι, lam i * f ω i) (hr_mem ω)
      have heq_in : (∫ u in (0 : ℝ)..1, (1 - u) * ((∑ i : ι, lam i * f ω i) - a ω) ^ 2 *
            sSurrogate (a ω + u * ((∑ i : ι, lam i * f ω i) - a ω)) (r ω)) =
          2 * ∫ u in (0 : ℝ)..1, (1 / 8 : ℝ) * (1 - u) *
            sSurrogate (a ω + u * ((∑ i : ι, lam i * f ω i) - a ω)) (r ω) * d ω ^ 2 := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun u _ ↦ by
          linear_combination (1 - u) * sSurrogate _ (r ω) * hsq ω
      linarith
    rw [heq]
    have hgrad_int : Integrable (fun ω ↦ (-rStar (a ω) (r ω)) *
        ((∑ i : ι, lam i * f ω i) - a ω)) P := by
      obtain ⟨ha_m, Ca, hCa⟩ := hdot_meas_bdd lamMid
      obtain ⟨hb_m, Cb, hCb⟩ := hdot_meas_bdd lam
      have hrs_m : Measurable (fun ω ↦ -rStar (a ω) (r ω)) :=
        (measurable_rStar_comp ha_m hr_meas hr_mem).neg
      refine Integrable.of_bound (hrs_m.mul (hb_m.sub ha_m)).aestronglyMeasurable (Cb + Ca)
        (ae_of_all P fun ω ↦ ?_)
      have hrs := rStar_mem_Icc (a ω) (hr_mem ω)
      have h1 : |-rStar (a ω) (r ω)| ≤ 1 := by
        rw [abs_neg]; exact abs_le.mpr ⟨by linarith [hrs.1], hrs.2⟩
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul h1 ((abs_sub _ _).trans (add_le_add (hCb ω) (hCa ω)))
        (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    exact (((hg_int lam).sub (hg_int lamMid)).sub hgrad_int).const_mul _
  have hlin_int1 := hlin_int lamHat fun ω ↦ by
    change (b₁ ω - a ω) ^ 2 = _; rw [hdiff1 ω]; ring
  have hlin_int2 := hlin_int lamStar fun ω ↦ by
    change (b₂ ω - a ω) ^ 2 = _; rw [hdiff2 ω]; ring
  have hG_lb : (1 / 8 : ℝ) * τ * ∫ ω, d ω ^ 2 ∂P ≤
      (1 / 2 : ℝ) * (∫ ω, dualSurrogate (b₁ ω) (r ω) ∂P) +
        (1 / 2 : ℝ) * (∫ ω, dualSurrogate (b₂ ω) (r ω) ∂P) -
        ∫ ω, dualSurrogate (a ω) (r ω) ∂P := by
    have hadd := add_le_add hs1 hs2
    rw [← integral_add hlin_int1 hlin_int2] at hadd
    have heq_l : (fun ω ↦ (∫ u in (0 : ℝ)..1, (1 / 8 : ℝ) * (1 - u) *
            sSurrogate (a ω + u * (b₁ ω - a ω)) (r ω) * d ω ^ 2) +
          (∫ u in (0 : ℝ)..1, (1 / 8 : ℝ) * (1 - u) *
            sSurrogate (a ω + u * (b₂ ω - a ω)) (r ω) * d ω ^ 2)) =
        fun ω ↦ (1 / 2 : ℝ) * dualSurrogate (b₁ ω) (r ω) +
          (1 / 2 : ℝ) * dualSurrogate (b₂ ω) (r ω) - dualSurrogate (a ω) (r ω) := by
      ext ω; exact (hpt_id ω).symm
    have hb1_int : Integrable (fun ω ↦ (1 / 2 : ℝ) * dualSurrogate (b₁ ω) (r ω)) P :=
      (hg_int lamHat).const_mul _
    have hb2_int : Integrable (fun ω ↦ (1 / 2 : ℝ) * dualSurrogate (b₂ ω) (r ω)) P :=
      (hg_int lamStar).const_mul _
    have ha_int : Integrable (fun ω ↦ dualSurrogate (a ω) (r ω)) P := hg_int lamMid
    have hb12_int : Integrable (fun ω ↦ (1 / 2 : ℝ) * dualSurrogate (b₁ ω) (r ω) +
        (1 / 2 : ℝ) * dualSurrogate (b₂ ω) (r ω)) P := hb1_int.add hb2_int
    rw [heq_l, integral_sub hb12_int ha_int, integral_add hb1_int hb2_int,
      integral_const_mul, integral_const_mul] at hadd
    linarith
  have hl1_conv : ∑ i : ι, |lamMid i| ≤ (1 / 2 : ℝ) * ∑ i : ι, |lamHat i| +
      (1 / 2 : ℝ) * ∑ i : ι, |lamStar i| := by
    rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    dsimp only [lamMid, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc |1 / 2 * lamHat i + 1 / 2 * lamStar i|
        ≤ |1 / 2 * lamHat i| + |1 / 2 * lamStar i| := abs_add_le _ _
      _ = 1 / 2 * (|lamHat i| + |lamStar i|) := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; ring
  have hopt_mid := hmin lamMid
  have hpen_le : ε * ∑ i : ι, |lamMid i| ≤
      (1 / 2 : ℝ) * (ε * ∑ i : ι, |lamHat i|) + (1 / 2 : ℝ) * (ε * ∑ i : ι, |lamStar i|) := by
    linarith [mul_le_mul_of_nonneg_left hl1_conv hε]
  have hJ_lb : (1 / 8 : ℝ) * τ * ∫ ω, d ω ^ 2 ∂P ≤
      (1 / 2 : ℝ) * ((∫ ω, dualSurrogate (b₁ ω) (r ω) ∂P + ε * ∑ i : ι, |lamHat i|) -
        (∫ ω, dualSurrogate (b₂ ω) (r ω) ∂P + ε * ∑ i : ι, |lamStar i|)) := by
    dsimp only [b₁, b₂, a] at hG_lb hopt_mid ⊢
    linarith
  have hdiv := mul_le_mul_of_nonneg_left hJ_lb (div_nonneg (by norm_num : (0 : ℝ) ≤ 8) hSC.1.le)
  have hτ_ne : τ ≠ 0 := hSC.1.ne'
  calc ∫ ω, (∑ i : ι, (lamHat i - lamStar i) * f ω i) ^ 2 ∂P
      = (8 / τ) * ((1 / 8 : ℝ) * τ * ∫ ω, d ω ^ 2 ∂P) := by dsimp [d]; field_simp [hτ_ne]
    _ ≤ (8 / τ) * ((1 / 2 : ℝ) * ((∫ ω, dualSurrogate (b₁ ω) (r ω) ∂P + ε * ∑ i : ι, |lamHat i|) -
          (∫ ω, dualSurrogate (b₂ ω) (r ω) ∂P + ε * ∑ i : ι, |lamStar i|))) := hdiv
    _ = (4 / τ) * ((∫ ω, dualSurrogate (∑ i : ι, lamHat i * f ω i) (r ω) ∂P +
            ε * ∑ i : ι, |lamHat i|) -
          (∫ ω, dualSurrogate (∑ i : ι, lamStar i * f ω i) (r ω) ∂P +
            ε * ∑ i : ι, |lamStar i|)) := by
        dsimp [b₁, b₂]; ring

private lemma integral_abs_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {g : Ω → ℝ} (hg_meas : Measurable g) (hg_bdd : ∃ C, ∀ ω, |g ω| ≤ C) :
    ∫ ω, |g ω| ∂P ≤ √(∫ ω, g ω ^ 2 ∂P) := by
  obtain ⟨C, hC⟩ := hg_bdd
  have h1 : Integrable (fun ω ↦ |g ω|) P :=
    Integrable.of_bound (continuous_abs.measurable.comp hg_meas).aestronglyMeasurable C
      (ae_of_all P fun ω ↦ by rw [Real.norm_eq_abs, abs_abs]; exact hC ω)
  have h2 : Integrable (fun ω ↦ g ω ^ 2) P :=
    Integrable.of_bound (hg_meas.pow_const 2).aestronglyMeasurable (C ^ 2)
      (ae_of_all P fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        nlinarith [abs_le.mp (hC ω)])
  set μ := ∫ ω, |g ω| ∂P
  have hnn : 0 ≤ ∫ ω, (|g ω| - μ) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hsq : (fun ω ↦ (|g ω| - μ) ^ 2) = fun ω ↦ g ω ^ 2 - 2 * μ * |g ω| + μ ^ 2 := by
    ext ω; rw [sub_sq, sq_abs]; ring
  have hsub_int : Integrable (fun ω ↦ g ω ^ 2 - 2 * μ * |g ω|) P :=
    h2.sub (h1.const_mul (2 * μ))
  have hint : ∫ ω, (g ω ^ 2 - 2 * μ * |g ω| + μ ^ 2) ∂P =
      (∫ ω, g ω ^ 2 ∂P) - 2 * μ * μ + μ ^ 2 := by
    rw [integral_add hsub_int (integrable_const (μ ^ 2)),
      integral_sub h2 (h1.const_mul (2 * μ)), integral_const_mul, integral_const, probReal_univ,
      smul_eq_mul, one_mul]
  rw [hsq, hint] at hnn
  exact Real.le_sqrt_of_sq_le (by linarith)

/-- **Lemma 25 (`lem:primalConsistency7`, `20-1143.tex:2255-2319`)** for MSP: under Assumptions 4,
5, 6, `0 < ε`, and Assumption 9 (`DualStrongConvexityFor`) on `l1ClosedBall (Real.log 2 / ε + 1)`,
$\mathbb{E}[|(\hat{\lambda} - \lambda^*)^T \mathbf{f}(A)|] \overset{p}{\to} 0$. -/
theorem lem_primalConsistency7_msp {Ω Ω_r 𝒳 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω_r]
    [MeasurableSpace 𝒳] [Fintype 𝒜] [DecidableEq 𝒜] [MeasurableSpace 𝒜]
    [MeasurableSingletonClass 𝒜] (P : Measure Ω) [IsProbabilityMeasure P]
    (P_r : Measure Ω_r) [IsProbabilityMeasure P_r]
    {X : Ω → 𝒳} (hX : Measurable X) {A : Ω → 𝒜} (hA : Measurable A)
    {attr : 𝒳 → 𝒜} (hattr : Measurable attr) (hA_eq : (fun ω ↦ attr (X ω)) =ᵐ[P] A)
    {r : 𝒳 → ℝ} (hr_meas : Measurable r) (hr_mem : ∀ x, r x ∈ Icc 0 1)
    {rHat : ℕ → Ω_r → 𝒳 → ℝ} (hrHat_meas : ∀ n, Measurable (Function.uncurry (rHat n)))
    (hrHat_mem : ∀ n ω_r x, rHat n ω_r x ∈ Icc 0 1)
    {ε δ τ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    {pHatA : ℕ → Ω_r × (ℕ → Ω) → 𝒜 → ℝ} (hpHatA_mem : ∀ n p a, pHatA n p a ∈ Icc δ 1)
    (hA_ge : ∀ a : 𝒜, δ ≤ P.real {ω | A ω = a})
    (hpHatA_tendsto : ∀ a : 𝒜, TendstoInMeasure (P_r.prod (Measure.infinitePi fun _ : ℕ ↦ P))
      (fun n p ↦ pHatA n p a) atTop (fun _ ↦ P.real {ω | A ω = a}))
    (hrHat_tv : TendstoInMeasure P_r (fun n ω_r ↦
      MeasureTheory.tvDist (P.map (fun ω ↦ (A ω, rHat n ω_r (X ω))))
        (P.map (fun ω ↦ (A ω, r (X ω))))) atTop (fun _ ↦ 0))
    {lamHat : ℕ → Ω_r × (ℕ → Ω) → 𝒜 → ℝ}
    (hlamHat : ∀ n p, IsMinOn (empiricalDualObj (fun i : Fin n ↦ rHat n p.1 (X (p.2 i)))
      (fun i a ↦ mspEmpiricalFeatureKnownA (pHatA n p) (A (p.2 i)) a) ε) Set.univ (lamHat n p))
    {lamStar : 𝒜 → ℝ} (hlamStar : IsMinOn (mspDualObj P X A r ε) Set.univ lamStar)
    (hSC : ∀ lam ∈ l1ClosedBall (Real.log 2 / ε + 1), DualStrongConvexityFor P
      (fun ω a ↦ mspEmpiricalFeatureKnownA (fun a' ↦ P.real {ω' | A ω' = a'}) (A ω) a)
      (fun ω ↦ r (X ω)) lamStar lam τ) :
    TendstoInMeasure (P_r.prod (Measure.infinitePi fun _ : ℕ ↦ P))
      (fun n p ↦ ∫ ω, |∑ a : 𝒜, (lamHat n p a - lamStar a) *
        mspEmpiricalFeatureKnownA (fun a' ↦ P.real {ω' | A ω' = a'}) (A ω) a| ∂P)
      atTop (fun _ ↦ 0) := by
  let μ := P_r.prod (Measure.infinitePi fun _ : ℕ ↦ P)
  let pA : 𝒜 → ℝ := fun a' ↦ P.real {ω' | A ω' = a'}
  let f : Ω → 𝒜 → ℝ := fun ω a ↦ mspEmpiricalFeatureKnownA pA (A ω) a
  have hA_pos : ∀ a, 0 < pA a := fun a ↦ hδ.trans_le (hA_ge a)
  have hpA_mem : ∀ a, pA a ∈ Icc δ 1 := fun a ↦
    ⟨hA_ge a, (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩
  obtain ⟨ω₀, _⟩ := nonempty_univ_of_isProbabilityMeasure P
  have hδ1 : δ ≤ 1 :=
    (hA_ge (A ω₀)).trans ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
  have hf_meas : ∀ a, Measurable (fun ω ↦ f ω a) := fun a ↦ by
    have heq : (fun ω ↦ f ω a) = fun ω ↦ ∑ a₀ : 𝒜, if A ω = a₀ then
        mspEmpiricalFeatureKnownA pA a₀ a else 0 := by
      ext ω; simp [f]
    rw [heq]
    exact Finset.measurable_sum Finset.univ fun a₀ _ ↦
      Measurable.ite (hA (measurableSet_singleton a₀)) measurable_const measurable_const
  have hf_bdd : ∃ M, ∀ ω a, |f ω a| ≤ M :=
    ⟨1 / δ, fun ω a ↦ abs_mspEmpiricalFeatureKnownA_le_inv hδ hδ1 hpA_mem (A ω) a⟩
  have hball := tendstoInMeasure_mspBall_event P P_r hX hA hattr hA_eq hr_meas hr_mem hrHat_meas
    hrHat_mem hε hδ hpHatA_mem hA_ge hpHatA_tendsto hrHat_tv hlamHat hlamStar
  have hdual := thm_mspDual_consistency P P_r hX hA hattr hA_eq hr_meas hr_mem hrHat_meas hrHat_mem
    hε hδ hpHatA_mem hA_ge hpHatA_tendsto hrHat_tv hlamHat hlamStar
  have hJ_eq : ∀ lam : 𝒜 → ℝ, mspDualObj P X A r ε lam =
      (∫ ω, dualSurrogate (∑ a : 𝒜, lam a * f ω a) (r (X ω)) ∂P) + ε * ∑ a : 𝒜, |lam a| := by
    intro lam
    rw [mspDualObj_def]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [mspMu_eq_mspMuKnownA_ae P hX hA hA_pos hattr hA_eq lam, hA_eq] with ω hμ hae
    rw [hμ, mspMuKnownA_def, sum_mul_mspEmpiricalFeatureKnownA _ (fun a ↦ (hA_pos a).ne'), hae]
  have hmin : ∀ lam : 𝒜 → ℝ,
      (∫ ω, dualSurrogate (∑ a : 𝒜, lamStar a * f ω a) (r (X ω)) ∂P + ε * ∑ a : 𝒜, |lamStar a|) ≤
        (∫ ω, dualSurrogate (∑ a : 𝒜, lam a * f ω a) (r (X ω)) ∂P + ε * ∑ a : 𝒜, |lam a|) := by
    intro lam
    rw [← hJ_eq lamStar, ← hJ_eq lam]
    exact hlamStar trivial
  rcases isEmpty_or_nonempty 𝒜 with hA_empty | _
  · rw [tendstoInMeasure_iff_norm]
    intro η hη
    simp [Finset.univ_eq_empty, hη.not_ge]
  have hSC0 := hSC 0 (zero_mem_l1ClosedBall (by positivity))
  have hτ_pos : 0 < τ := hSC0.1
  have hsqrt : TendstoInMeasure μ
      (fun n p ↦ √((4 / τ) * |mspDualObj P X A r ε (lamHat n p) - mspDualObj P X A r ε lamStar|))
      atTop (fun _ ↦ 0) := by
    rw [tendstoInMeasure_iff_norm] at hdual ⊢
    intro η hη
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hdual (τ * η ^ 2 / 4) (by positivity)) (fun _ ↦ zero_le) fun n ↦ measure_mono fun p hp ↦ ?_
    simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs] at hp ⊢
    rw [abs_of_nonneg (Real.sqrt_nonneg _)] at hp
    by_contra! hlt
    have hsq : √((4 / τ) * |mspDualObj P X A r ε (lamHat n p) - mspDualObj P X A r ε lamStar|) <
        η :=
      (Real.sqrt_lt' hη).mpr (by
        calc (4 / τ) * |mspDualObj P X A r ε (lamHat n p) - mspDualObj P X A r ε lamStar|
            < (4 / τ) * (τ * η ^ 2 / 4) := mul_lt_mul_of_pos_left hlt (by positivity)
          _ = η ^ 2 := by field_simp [hτ_pos.ne'])
    linarith
  refine tendstoInMeasure_zero_of_ball_event μ hball (fun n p hp ↦ ?_) hsqrt
  have hL2 := integral_sq_dot_sub_le_of_strongConvex P f hf_meas hf_bdd (fun ω ↦ r (X ω))
    (hr_meas.comp hX) (fun ω ↦ hr_mem (X ω)) hε.le lamStar (lamHat n p) hmin (hSC (lamHat n p) hp)
  have hd_meas : Measurable (fun ω ↦ ∑ a : 𝒜, (lamHat n p a - lamStar a) * f ω a) :=
    Finset.measurable_sum Finset.univ fun a _ ↦ (hf_meas a).const_mul _
  have hd_bdd : ∃ C, ∀ ω, |∑ a : 𝒜, (lamHat n p a - lamStar a) * f ω a| ≤ C := by
    refine ⟨(∑ a : 𝒜, |lamHat n p a - lamStar a|) * (1 / δ), fun ω ↦ ?_⟩
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp_rw [abs_mul]
    exact (Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
      (abs_mspEmpiricalFeatureKnownA_le_inv hδ hδ1 hpA_mem (A ω) a) (abs_nonneg _)).trans_eq
      (Finset.sum_mul _ _ _).symm
  have hL1 := integral_abs_le_sqrt_integral_sq P hd_meas hd_bdd
  have hdiff_nn : 0 ≤ mspDualObj P X A r ε (lamHat n p) - mspDualObj P X A r ε lamStar :=
    sub_nonneg.mpr (hlamStar trivial)
  rw [← hJ_eq (lamHat n p), ← hJ_eq lamStar] at hL2
  have hnn_int : 0 ≤ ∫ ω, |∑ a : 𝒜, (lamHat n p a - lamStar a) * f ω a| ∂P :=
    integral_nonneg fun _ ↦ abs_nonneg _
  rw [abs_of_nonneg hnn_int]
  refine hL1.trans (Real.sqrt_le_sqrt (hL2.trans ?_))
  rw [abs_of_nonneg hdiff_nn]

/-- **Lemma 25 (`lem:primalConsistency7`, `20-1143.tex:2255-2319`)** for GEO: under Assumptions 4,
5, 6, `0 < ε`, and Assumption 9 (`DualStrongConvexityFor`) on `l1ClosedBall (Real.log 2 / ε + 1)`,
$\mathbb{E}[|(\hat{\lambda} - \lambda^*)^T \mathbf{f}(A, r(X))|] \overset{p}{\to} 0$. -/
theorem lem_primalConsistency7_geo {Ω Ω_r 𝒳 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω_r]
    [MeasurableSpace 𝒳] [Fintype 𝒜] [DecidableEq 𝒜] [MeasurableSpace 𝒜]
    [MeasurableSingletonClass 𝒜] (P : Measure Ω) [IsProbabilityMeasure P]
    (P_r : Measure Ω_r) [IsProbabilityMeasure P_r]
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → Fin 2} (hY : Measurable Y)
    {A : Ω → 𝒜} (hA : Measurable A)
    {attr : 𝒳 → 𝒜} (hattr : Measurable attr) (hA_eq : (fun ω ↦ attr (X ω)) =ᵐ[P] A)
    {rHat : ℕ → Ω_r → 𝒳 → ℝ} (hrHat_meas : ∀ n, Measurable (Function.uncurry (rHat n)))
    (hrHat_mem : ∀ n ω_r x, rHat n ω_r x ∈ Icc 0 1)
    {ε δ τ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    {pHatAY : ℕ → Ω_r × (ℕ → Ω) → 𝒜 → Fin 2 → ℝ}
    (hpHatAY_mem : ∀ n p a y, pHatAY n p a y ∈ Icc δ 1)
    (hAY_ge : ∀ (a : 𝒜) (y : Fin 2), δ ≤ P.real {ω | A ω = a ∧ Y ω = y})
    (hpHatAY_tendsto : ∀ (a : 𝒜) (y : Fin 2),
      TendstoInMeasure (P_r.prod (Measure.infinitePi fun _ : ℕ ↦ P))
        (fun n p ↦ pHatAY n p a y) atTop (fun _ ↦ P.real {ω | A ω = a ∧ Y ω = y}))
    (hrHat_tv : TendstoInMeasure P_r (fun n ω_r ↦
      MeasureTheory.tvDist (P.map (fun ω ↦ (A ω, rHat n ω_r (X ω))))
        (P.map (fun ω ↦ (A ω, origScore P X Y (X ω))))) atTop (fun _ ↦ 0))
    {lamHat : ℕ → Ω_r × (ℕ → Ω) → 𝒜 × Fin 2 → ℝ}
    (hlamHat : ∀ n p, IsMinOn (empiricalDualObj (fun i : Fin n ↦ rHat n p.1 (X (p.2 i)))
      (fun i ay ↦ geoEmpiricalFeatureKnownA (fun y ↦ ∑ a : 𝒜, pHatAY n p a y)
        (fun a y ↦ pHatAY n p a y / ∑ a' : 𝒜, pHatAY n p a' y)
        (A (p.2 i)) (rHat n p.1 (X (p.2 i))) ay) ε) Set.univ (lamHat n p))
    {lamStar : 𝒜 × Fin 2 → ℝ}
    (hlamStar : IsMinOn (geoDualObj P X Y A (origScore P X Y) ε) Set.univ lamStar)
    (hSC : ∀ lam ∈ l1ClosedBall (Real.log 2 / ε + 1), DualStrongConvexityFor P
      (fun ω ay ↦ geoEmpiricalFeatureKnownA
        (fun y ↦ ∑ a : 𝒜, P.real {ω' | A ω' = a ∧ Y ω' = y})
        (fun a y ↦ P.real {ω' | A ω' = a ∧ Y ω' = y} /
          ∑ a' : 𝒜, P.real {ω' | A ω' = a' ∧ Y ω' = y})
        (A ω) (origScore P X Y (X ω)) ay)
      (fun ω ↦ origScore P X Y (X ω)) lamStar lam τ) :
    TendstoInMeasure (P_r.prod (Measure.infinitePi fun _ : ℕ ↦ P))
      (fun n p ↦ ∫ ω, |∑ ay : 𝒜 × Fin 2, (lamHat n p ay - lamStar ay) *
        geoEmpiricalFeatureKnownA
          (fun y ↦ ∑ a : 𝒜, P.real {ω' | A ω' = a ∧ Y ω' = y})
          (fun a y ↦ P.real {ω' | A ω' = a ∧ Y ω' = y} /
            ∑ a' : 𝒜, P.real {ω' | A ω' = a' ∧ Y ω' = y})
          (A ω) (origScore P X Y (X ω)) ay| ∂P)
      atTop (fun _ ↦ 0) := by
  let μ := P_r.prod (Measure.infinitePi fun _ : ℕ ↦ P)
  let r : 𝒳 → ℝ := origScore P X Y
  let pAY : 𝒜 → Fin 2 → ℝ := fun a y ↦ P.real {ω' | A ω' = a ∧ Y ω' = y}
  let pY : Fin 2 → ℝ := fun y ↦ ∑ a : 𝒜, pAY a y
  let pAGivenY : 𝒜 → Fin 2 → ℝ := fun a y ↦ pAY a y / pY y
  let f : Ω → 𝒜 × Fin 2 → ℝ := fun ω ay ↦ geoEmpiricalFeatureKnownA pY pAGivenY (A ω) (r (X ω)) ay
  have hr_meas : Measurable r := origScore_measurable P X Y
  have hr_mem : ∀ x, r x ∈ Icc 0 1 := origScore_mem_Icc P X Y
  have hAY_pos : ∀ a y, 0 < pAY a y := fun a y ↦ hδ.trans_le (hAY_ge a y)
  have hpAY_mem : ∀ a y, pAY a y ∈ Icc δ 1 := fun a y ↦
    ⟨hAY_ge a y, (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩
  obtain ⟨ω₀, _⟩ := nonempty_univ_of_isProbabilityMeasure P
  have hpY_ne : ∀ y, pY y ≠ 0 := fun y ↦
    (Finset.sum_pos' (fun a _ ↦ (hAY_pos a y).le)
      ⟨A ω₀, Finset.mem_univ _, hAY_pos (A ω₀) y⟩).ne'
  have hpAGY_ne : ∀ a y, pAGivenY a y ≠ 0 := fun a y ↦
    div_ne_zero (hAY_pos a y).ne' (hpY_ne y)
  have hf_meas : ∀ ay, Measurable (fun ω ↦ f ω ay) := fun ay ↦ by
    have heq : (fun ω ↦ f ω ay) = fun ω ↦ ∑ ay' : 𝒜 × Fin 2,
        (if ay' = ay then (1 : ℝ) else 0) *
          geoEmpiricalFeatureKnownA pY pAGivenY (A ω) (r (X ω)) ay' := by
      ext ω; simp [f]
    rw [heq]
    exact measurable_sum_mul_geoKnownA hX hA (fun ay' ↦ if ay' = ay then (1 : ℝ) else 0)
      pY pAGivenY hpY_ne hpAGY_ne hr_meas
  have hf_bdd : ∃ M, ∀ ω ay, |f ω ay| ≤ M :=
    ⟨1 / δ, fun ω ay ↦ abs_geoEmpiricalFeatureKnownA_le_inv hδ hpAY_mem (A ω) (hr_mem (X ω)) ay⟩
  have hball := tendstoInMeasure_geoBall_event P P_r hX hY hA hattr hA_eq hrHat_meas hrHat_mem
    hε hδ hpHatAY_mem hAY_ge hpHatAY_tendsto hrHat_tv hlamHat hlamStar
  have hdual := thm_geoDual_consistency P P_r hX hY hA hattr hA_eq hrHat_meas hrHat_mem hε hδ
    hpHatAY_mem hAY_ge hpHatAY_tendsto hrHat_tv hlamHat hlamStar
  have hpY_eq : (fun y : Fin 2 ↦ P.real {ω | Y ω = y}) = pY :=
    prob_Y_eq_sum_AY P hA hY
  have hY_pos : ∀ y : Fin 2, 0 < P.real {ω | Y ω = y} := fun y ↦ by
    change 0 < (fun y' : Fin 2 ↦ P.real {ω | Y ω = y'}) y
    rw [hpY_eq]
    exact (hAY_pos (A ω₀) y).trans_le
      (Finset.single_le_sum (fun a _ ↦ (hAY_pos a y).le) (Finset.mem_univ (A ω₀)))
  have hAGY_pos : ∀ a y, 0 < condProbAGivenY P Y A a y := fun a y ↦ by
    rw [condProbAGivenY_def]
    exact div_pos (hAY_pos a y) (hY_pos y)
  have hJ_eq : ∀ lam : 𝒜 × Fin 2 → ℝ, geoDualObj P X Y A r ε lam =
      (∫ ω, dualSurrogate (∑ ay : 𝒜 × Fin 2, lam ay * f ω ay) (r (X ω)) ∂P) +
        ε * ∑ ay : 𝒜 × Fin 2, |lam ay| := by
    intro lam
    rw [geoDualObj_def]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [geoMu_eq_geoMuKnownA_ae P hX hY hA hAY_pos hattr hA_eq lam, hA_eq]
      with ω hμ hae
    rw [hμ, geoMuKnownA_def]
    have hcond : ∀ y : Fin 2, condProbY (origScore P X Y) y (X ω) =
        if y = 1 then r (X ω) else 1 - r (X ω) := fun y ↦ by
      fin_cases y
      · exact condProbY_zero _ _
      · exact condProbY_one _ _
    dsimp only [r]; simp_rw [hcond]
    have hpY_at : ∀ y : Fin 2, P.real {ω | Y ω = y} = pY y := congrFun hpY_eq
    have hpAGY_at : ∀ a y, condProbAGivenY P Y A a y = pAGivenY a y := fun a y ↦ by
      rw [condProbAGivenY_def, hpY_at]
    simp_rw [hpY_at, hpAGY_at]
    rw [← sum_mul_geoEmpiricalFeatureKnownA pY pAGivenY hpY_ne hpAGY_ne, hae]
  have hmin : ∀ lam : 𝒜 × Fin 2 → ℝ,
      (∫ ω, dualSurrogate (∑ ay : 𝒜 × Fin 2, lamStar ay * f ω ay) (r (X ω)) ∂P +
          ε * ∑ ay : 𝒜 × Fin 2, |lamStar ay|) ≤
        (∫ ω, dualSurrogate (∑ ay : 𝒜 × Fin 2, lam ay * f ω ay) (r (X ω)) ∂P +
          ε * ∑ ay : 𝒜 × Fin 2, |lam ay|) := by
    intro lam
    rw [← hJ_eq lamStar, ← hJ_eq lam]
    exact hlamStar trivial
  rcases isEmpty_or_nonempty 𝒜 with hA_empty | _
  · rw [tendstoInMeasure_iff_norm]
    intro η hη
    simp [Finset.univ_eq_empty, hη.not_ge]
  have hSC0 := hSC 0 (zero_mem_l1ClosedBall (by positivity))
  have hτ_pos : 0 < τ := hSC0.1
  have hsqrt : TendstoInMeasure μ (fun n p ↦ √((4 / τ) *
      |geoDualObj P X Y A r ε (lamHat n p) - geoDualObj P X Y A r ε lamStar|))
      atTop (fun _ ↦ 0) := by
    rw [tendstoInMeasure_iff_norm] at hdual ⊢
    intro η hη
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hdual (τ * η ^ 2 / 4) (by positivity)) (fun _ ↦ zero_le) fun n ↦ measure_mono fun p hp ↦ ?_
    simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs] at hp ⊢
    rw [abs_of_nonneg (Real.sqrt_nonneg _)] at hp
    by_contra! hlt
    have hsq : √((4 / τ) *
        |geoDualObj P X Y A r ε (lamHat n p) - geoDualObj P X Y A r ε lamStar|) < η :=
      (Real.sqrt_lt' hη).mpr (by
        calc (4 / τ) * |geoDualObj P X Y A r ε (lamHat n p) - geoDualObj P X Y A r ε lamStar|
            < (4 / τ) * (τ * η ^ 2 / 4) := mul_lt_mul_of_pos_left hlt (by positivity)
          _ = η ^ 2 := by field_simp [hτ_pos.ne'])
    linarith
  refine tendstoInMeasure_zero_of_ball_event μ hball (fun n p hp ↦ ?_) hsqrt
  have hL2 := integral_sq_dot_sub_le_of_strongConvex P f hf_meas hf_bdd (fun ω ↦ r (X ω))
    (hr_meas.comp hX) (fun ω ↦ hr_mem (X ω)) hε.le lamStar (lamHat n p) hmin (hSC (lamHat n p) hp)
  have hd_meas : Measurable (fun ω ↦ ∑ ay : 𝒜 × Fin 2, (lamHat n p ay - lamStar ay) * f ω ay) :=
    Finset.measurable_sum Finset.univ fun ay _ ↦ (hf_meas ay).const_mul _
  have hd_bdd : ∃ C, ∀ ω, |∑ ay : 𝒜 × Fin 2, (lamHat n p ay - lamStar ay) * f ω ay| ≤ C := by
    refine ⟨(∑ ay : 𝒜 × Fin 2, |lamHat n p ay - lamStar ay|) * (1 / δ), fun ω ↦ ?_⟩
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp_rw [abs_mul]
    exact (Finset.sum_le_sum fun ay _ ↦ mul_le_mul_of_nonneg_left
      (abs_geoEmpiricalFeatureKnownA_le_inv hδ hpAY_mem (A ω) (hr_mem (X ω)) ay)
      (abs_nonneg _)).trans_eq (Finset.sum_mul _ _ _).symm
  have hL1 := integral_abs_le_sqrt_integral_sq P hd_meas hd_bdd
  have hdiff_nn : 0 ≤ geoDualObj P X Y A r ε (lamHat n p) - geoDualObj P X Y A r ε lamStar :=
    sub_nonneg.mpr (hlamStar trivial)
  rw [← hJ_eq (lamHat n p), ← hJ_eq lamStar] at hL2
  have hnn_int : 0 ≤ ∫ ω, |∑ ay : 𝒜 × Fin 2, (lamHat n p ay - lamStar ay) * f ω ay| ∂P :=
    integral_nonneg fun _ ↦ abs_nonneg _
  rw [abs_of_nonneg hnn_int]
  refine hL1.trans (Real.sqrt_le_sqrt (hL2.trans ?_))
  rw [abs_of_nonneg hdiff_nn]

end Assumption9_and_Lemma25

/-! ### Lemma 18 (`lem:primalConsistency6`, `20-1143.tex:884-889, 2239-2253`) -/
section Lemma18_PrimalConsistency6

/-- **Lemma 18 (`lem:primalConsistency6`)** for MSP: replacing $\hat{\lambda}$ by $\lambda^*$
vanishes in probability. -/
theorem lem_primalConsistency6_msp {Ω Ω_r 𝒳 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω_r]
    [MeasurableSpace 𝒳] [Fintype 𝒜] [DecidableEq 𝒜] [MeasurableSpace 𝒜]
    [MeasurableSingletonClass 𝒜] (P : Measure Ω) [IsProbabilityMeasure P]
    (P_r : Measure Ω_r) [IsProbabilityMeasure P_r]
    {X : Ω → 𝒳} (hX : Measurable X) {A : Ω → 𝒜} (hA : Measurable A)
    {attr : 𝒳 → 𝒜} (hattr : Measurable attr) (hA_eq : (fun ω ↦ attr (X ω)) =ᵐ[P] A)
    {r : 𝒳 → ℝ} (hr_meas : Measurable r) (hr_mem : ∀ x, r x ∈ Icc 0 1)
    {rHat : ℕ → Ω_r → 𝒳 → ℝ} (hrHat_meas : ∀ n, Measurable (Function.uncurry (rHat n)))
    (hrHat_mem : ∀ n ω_r x, rHat n ω_r x ∈ Icc 0 1)
    {ε δ τ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    {pHatA : ℕ → Ω_r × (ℕ → Ω) → 𝒜 → ℝ} (hpHatA_mem : ∀ n p a, pHatA n p a ∈ Icc δ 1)
    (hA_ge : ∀ a : 𝒜, δ ≤ P.real {ω | A ω = a})
    (hpHatA_tendsto : ∀ a : 𝒜, TendstoInMeasure (P_r.prod (Measure.infinitePi fun _ : ℕ ↦ P))
      (fun n p ↦ pHatA n p a) atTop (fun _ ↦ P.real {ω | A ω = a}))
    (hrHat_tv : TendstoInMeasure P_r (fun n ω_r ↦
      MeasureTheory.tvDist (P.map (fun ω ↦ (A ω, rHat n ω_r (X ω))))
        (P.map (fun ω ↦ (A ω, r (X ω))))) atTop (fun _ ↦ 0))
    {lamHat : ℕ → Ω_r × (ℕ → Ω) → 𝒜 → ℝ}
    (hlamHat : ∀ n p, IsMinOn (empiricalDualObj (fun i : Fin n ↦ rHat n p.1 (X (p.2 i)))
      (fun i a ↦ mspEmpiricalFeatureKnownA (pHatA n p) (A (p.2 i)) a) ε) Set.univ (lamHat n p))
    {lamStar : 𝒜 → ℝ} (hlamStar : IsMinOn (mspDualObj P X A r ε) Set.univ lamStar)
    (hSC : ∀ lam ∈ l1ClosedBall (Real.log 2 / ε + 1), DualStrongConvexityFor P
      (fun ω a ↦ mspEmpiricalFeatureKnownA (fun a' ↦ P.real {ω' | A ω' = a'}) (A ω) a)
      (fun ω ↦ r (X ω)) lamStar lam τ) :
    TendstoInMeasure (P_r.prod (Measure.infinitePi fun _ : ℕ ↦ P))
      (fun n p ↦
        (∫ ω, binaryCrossEntropy (r (X ω)) (rStar (∑ a : 𝒜, lamHat n p a *
            mspEmpiricalFeatureKnownA (fun a' ↦ P.real {ω' | A ω' = a'}) (A ω) a)
            (r (X ω))) ∂P) -
          (∫ ω, binaryCrossEntropy (r (X ω)) (rStar (∑ a : 𝒜, lamStar a *
            mspEmpiricalFeatureKnownA (fun a' ↦ P.real {ω' | A ω' = a'}) (A ω) a)
            (r (X ω))) ∂P))
      atTop (fun _ ↦ 0) := by
  let pA : 𝒜 → ℝ := fun a' ↦ P.real {ω' | A ω' = a'}
  have hpA_mem : ∀ a, pA a ∈ Icc δ 1 := fun a ↦
    ⟨hA_ge a, (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩
  have hA_pos : ∀ a, 0 < pA a := fun a ↦ hδ.trans_le (hA_ge a)
  obtain ⟨ω₀, _⟩ := nonempty_univ_of_isProbabilityMeasure P
  have hδ1 : δ ≤ 1 :=
    (hA_ge (A ω₀)).trans ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
  set R₁ : ℝ := Real.log 2 / ε + 1
  have hR₁_nn : 0 ≤ R₁ := by
    have : 0 ≤ Real.log 2 / ε := div_nonneg (Real.log_nonneg one_le_two) hε.le
    linarith
  have hStar_mem : lamStar ∈ l1ClosedBall R₁ := by
    have h0 := isMinOn_mspDualObj_mem_l1ClosedBall P hX hA hA_pos hr_meas hr_mem hε hlamStar
    exact (mem_l1ClosedBall_iff R₁ lamStar).mpr
      (((mem_l1ClosedBall_iff _ lamStar).mp h0).trans (by linarith))
  have hball := tendstoInMeasure_mspBall_event P P_r hX hA hattr hA_eq hr_meas hr_mem hrHat_meas
    hrHat_mem hε hδ hpHatA_mem hA_ge hpHatA_tendsto hrHat_tv hlamHat hlamStar
  have hl7 := lem_primalConsistency7_msp P P_r hX hA hattr hA_eq hr_meas hr_mem hrHat_meas hrHat_mem
    hε hδ hpHatA_mem hA_ge hpHatA_tendsto hrHat_tv hlamHat hlamStar hSC
  refine tendstoInMeasure_zero_of_ball_event _ hball (fun n p hp ↦ ?_)
    (tendstoInMeasure_zero_const_mul _ (div_nonneg hR₁_nn hδ.le) hl7)
  have h1 := integrable_binaryCrossEntropy_rStar_true P hX hr_meas hr_mem
    (measurable_sum_mul_mspKnownA hA (lamHat n p) pA)
    ⟨R₁ / δ, fun ω ↦ abs_sum_mul_mspKnownA_le_ball hδ hδ1 hpA_mem hp (A ω)⟩
  have h2 := integrable_binaryCrossEntropy_rStar_true P hX hr_meas hr_mem
    (measurable_sum_mul_mspKnownA hA lamStar pA)
    ⟨R₁ / δ, fun ω ↦ abs_sum_mul_mspKnownA_le_ball hδ hδ1 hpA_mem hStar_mem (A ω)⟩
  have habs_meas : Measurable
      (fun ω ↦ |∑ a : 𝒜, (lamHat n p a - lamStar a) * mspEmpiricalFeatureKnownA pA (A ω) a|) := by
    have heq_abs : (fun ω ↦ |∑ a : 𝒜, (lamHat n p a - lamStar a) *
        mspEmpiricalFeatureKnownA pA (A ω) a|) =
        fun ω ↦ |∑ a : 𝒜, (lamHat n p - lamStar) a * mspEmpiricalFeatureKnownA pA (A ω) a| := rfl
    exact heq_abs ▸ continuous_abs.measurable.comp
      (measurable_sum_mul_mspKnownA hA (lamHat n p - lamStar) pA)
  have habs_int : Integrable
      (fun ω ↦ |∑ a : 𝒜, (lamHat n p a - lamStar a) * mspEmpiricalFeatureKnownA pA (A ω) a|) P :=
    Integrable.of_bound habs_meas.aestronglyMeasurable
      ((∑ a : 𝒜, |lamHat n p a - lamStar a|) * (1 / δ))
      (ae_of_all P fun ω ↦ by
        rw [Real.norm_eq_abs, abs_abs]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        simp_rw [abs_mul]
        exact (Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
          (abs_mspEmpiricalFeatureKnownA_le_inv hδ hδ1 hpA_mem (A ω) a) (abs_nonneg _)).trans_eq
          (Finset.sum_mul _ _ _).symm)
  rw [← integral_sub h1 h2]
  refine abs_integral_le_integral_abs.trans ?_
  rw [← integral_const_mul]
  refine integral_mono (h1.sub h2).abs (habs_int.const_mul _) fun ω ↦ ?_
  have hce := abs_binaryCrossEntropy_rStar_sub_le (hr_mem (X ω))
    (abs_sum_mul_mspKnownA_le_ball hδ hδ1 hpA_mem hp (A ω))
    (abs_sum_mul_mspKnownA_le_ball hδ hδ1 hpA_mem hStar_mem (A ω))
  refine hce.trans_eq ?_
  congr 1
  rw [← Finset.sum_sub_distrib]
  refine congrArg abs (Finset.sum_congr rfl fun a _ ↦ by ring)

/-- **Lemma 18 (`lem:primalConsistency6`)** for GEO: replacing $\hat{\lambda}$ by $\lambda^*$
vanishes in probability. -/
theorem lem_primalConsistency6_geo {Ω Ω_r 𝒳 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω_r]
    [MeasurableSpace 𝒳] [Fintype 𝒜] [DecidableEq 𝒜] [MeasurableSpace 𝒜]
    [MeasurableSingletonClass 𝒜] (P : Measure Ω) [IsProbabilityMeasure P]
    (P_r : Measure Ω_r) [IsProbabilityMeasure P_r]
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → Fin 2} (hY : Measurable Y)
    {A : Ω → 𝒜} (hA : Measurable A)
    {attr : 𝒳 → 𝒜} (hattr : Measurable attr) (hA_eq : (fun ω ↦ attr (X ω)) =ᵐ[P] A)
    {rHat : ℕ → Ω_r → 𝒳 → ℝ} (hrHat_meas : ∀ n, Measurable (Function.uncurry (rHat n)))
    (hrHat_mem : ∀ n ω_r x, rHat n ω_r x ∈ Icc 0 1)
    {ε δ τ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    {pHatAY : ℕ → Ω_r × (ℕ → Ω) → 𝒜 → Fin 2 → ℝ}
    (hpHatAY_mem : ∀ n p a y, pHatAY n p a y ∈ Icc δ 1)
    (hAY_ge : ∀ (a : 𝒜) (y : Fin 2), δ ≤ P.real {ω | A ω = a ∧ Y ω = y})
    (hpHatAY_tendsto : ∀ (a : 𝒜) (y : Fin 2),
      TendstoInMeasure (P_r.prod (Measure.infinitePi fun _ : ℕ ↦ P))
        (fun n p ↦ pHatAY n p a y) atTop (fun _ ↦ P.real {ω | A ω = a ∧ Y ω = y}))
    (hrHat_tv : TendstoInMeasure P_r (fun n ω_r ↦
      MeasureTheory.tvDist (P.map (fun ω ↦ (A ω, rHat n ω_r (X ω))))
        (P.map (fun ω ↦ (A ω, origScore P X Y (X ω))))) atTop (fun _ ↦ 0))
    {lamHat : ℕ → Ω_r × (ℕ → Ω) → 𝒜 × Fin 2 → ℝ}
    (hlamHat : ∀ n p, IsMinOn (empiricalDualObj (fun i : Fin n ↦ rHat n p.1 (X (p.2 i)))
      (fun i ay ↦ geoEmpiricalFeatureKnownA (fun y ↦ ∑ a : 𝒜, pHatAY n p a y)
        (fun a y ↦ pHatAY n p a y / ∑ a' : 𝒜, pHatAY n p a' y)
        (A (p.2 i)) (rHat n p.1 (X (p.2 i))) ay) ε) Set.univ (lamHat n p))
    {lamStar : 𝒜 × Fin 2 → ℝ}
    (hlamStar : IsMinOn (geoDualObj P X Y A (origScore P X Y) ε) Set.univ lamStar)
    (hSC : ∀ lam ∈ l1ClosedBall (Real.log 2 / ε + 1), DualStrongConvexityFor P
      (fun ω ay ↦ geoEmpiricalFeatureKnownA
        (fun y ↦ ∑ a : 𝒜, P.real {ω' | A ω' = a ∧ Y ω' = y})
        (fun a y ↦ P.real {ω' | A ω' = a ∧ Y ω' = y} /
          ∑ a' : 𝒜, P.real {ω' | A ω' = a' ∧ Y ω' = y})
        (A ω) (origScore P X Y (X ω)) ay)
      (fun ω ↦ origScore P X Y (X ω)) lamStar lam τ) :
    TendstoInMeasure (P_r.prod (Measure.infinitePi fun _ : ℕ ↦ P))
      (fun n p ↦
        (∫ ω, binaryCrossEntropy (origScore P X Y (X ω)) (rStar (∑ ay : 𝒜 × Fin 2, lamHat n p ay *
            geoEmpiricalFeatureKnownA
              (fun y ↦ ∑ a : 𝒜, P.real {ω' | A ω' = a ∧ Y ω' = y})
              (fun a y ↦ P.real {ω' | A ω' = a ∧ Y ω' = y} /
                ∑ a' : 𝒜, P.real {ω' | A ω' = a' ∧ Y ω' = y})
              (A ω) (origScore P X Y (X ω)) ay) (origScore P X Y (X ω))) ∂P) -
          (∫ ω, binaryCrossEntropy (origScore P X Y (X ω)) (rStar (∑ ay : 𝒜 × Fin 2, lamStar ay *
            geoEmpiricalFeatureKnownA
              (fun y ↦ ∑ a : 𝒜, P.real {ω' | A ω' = a ∧ Y ω' = y})
              (fun a y ↦ P.real {ω' | A ω' = a ∧ Y ω' = y} /
                ∑ a' : 𝒜, P.real {ω' | A ω' = a' ∧ Y ω' = y})
              (A ω) (origScore P X Y (X ω)) ay) (origScore P X Y (X ω))) ∂P))
      atTop (fun _ ↦ 0) := by
  let r : 𝒳 → ℝ := origScore P X Y
  let pAY : 𝒜 → Fin 2 → ℝ := fun a y ↦ P.real {ω' | A ω' = a ∧ Y ω' = y}
  let pY : Fin 2 → ℝ := fun y ↦ ∑ a : 𝒜, pAY a y
  let pAGivenY : 𝒜 → Fin 2 → ℝ := fun a y ↦ pAY a y / pY y
  have hr_meas : Measurable r := origScore_measurable P X Y
  have hr_mem : ∀ x, r x ∈ Icc 0 1 := origScore_mem_Icc P X Y
  have hpAY_mem : ∀ a y, pAY a y ∈ Icc δ 1 := fun a y ↦
    ⟨hAY_ge a y, (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩
  have hAY_pos : ∀ a y, 0 < pAY a y := fun a y ↦ hδ.trans_le (hAY_ge a y)
  set R₁ : ℝ := Real.log 2 / ε + 1
  have hR₁_nn : 0 ≤ R₁ := by
    have : 0 ≤ Real.log 2 / ε := div_nonneg (Real.log_nonneg one_le_two) hε.le
    linarith
  have hStar_mem : lamStar ∈ l1ClosedBall R₁ := by
    have h0 := isMinOn_geoDualObj_mem_l1ClosedBall P hX hY hA hAY_pos hr_meas hr_mem hε hlamStar
    exact (mem_l1ClosedBall_iff R₁ lamStar).mpr
      (((mem_l1ClosedBall_iff _ lamStar).mp h0).trans (by linarith))
  have hball := tendstoInMeasure_geoBall_event P P_r hX hY hA hattr hA_eq hrHat_meas hrHat_mem
    hε hδ hpHatAY_mem hAY_ge hpHatAY_tendsto hrHat_tv hlamHat hlamStar
  have hl7 := lem_primalConsistency7_geo P P_r hX hY hA hattr hA_eq hrHat_meas hrHat_mem hε hδ
    hpHatAY_mem hAY_ge hpHatAY_tendsto hrHat_tv hlamHat hlamStar hSC
  refine tendstoInMeasure_zero_of_ball_event _ hball (fun n p hp ↦ ?_)
    (tendstoInMeasure_zero_const_mul _ (div_nonneg hR₁_nn hδ.le) hl7)
  obtain ⟨ω₀, _⟩ := nonempty_univ_of_isProbabilityMeasure P
  have hpY_ne : ∀ y, pY y ≠ 0 := fun y ↦
    (Finset.sum_pos' (fun a _ ↦ (hAY_pos a y).le)
      ⟨A ω₀, Finset.mem_univ _, hAY_pos (A ω₀) y⟩).ne'
  have hpAGY_ne : ∀ a y, pAGivenY a y ≠ 0 := fun a y ↦
    div_ne_zero (hAY_pos a y).ne' (hpY_ne y)
  have h1 := integrable_binaryCrossEntropy_rStar_true P hX hr_meas hr_mem
    (measurable_sum_mul_geoKnownA hX hA (lamHat n p) pY pAGivenY hpY_ne hpAGY_ne hr_meas)
    ⟨R₁ / δ, fun ω ↦ abs_sum_mul_geoKnownA_le_ball hδ hpAY_mem hp (A ω) (hr_mem (X ω))⟩
  have h2 := integrable_binaryCrossEntropy_rStar_true P hX hr_meas hr_mem
    (measurable_sum_mul_geoKnownA hX hA lamStar pY pAGivenY hpY_ne hpAGY_ne hr_meas)
    ⟨R₁ / δ, fun ω ↦ abs_sum_mul_geoKnownA_le_ball hδ hpAY_mem hStar_mem (A ω) (hr_mem (X ω))⟩
  have habs_int : Integrable (fun ω ↦ |∑ ay : 𝒜 × Fin 2, (lamHat n p ay - lamStar ay) *
      geoEmpiricalFeatureKnownA pY pAGivenY (A ω) (r (X ω)) ay|) P := by
    have hm_sub := measurable_sum_mul_geoKnownA hX hA (lamHat n p - lamStar) pY pAGivenY
      hpY_ne hpAGY_ne hr_meas
    have heq_sub : (fun ω ↦ ∑ ay : 𝒜 × Fin 2, (lamHat n p ay - lamStar ay) *
        geoEmpiricalFeatureKnownA pY pAGivenY (A ω) (r (X ω)) ay) =
        fun ω ↦ ∑ ay : 𝒜 × Fin 2, (lamHat n p - lamStar) ay *
          geoEmpiricalFeatureKnownA pY pAGivenY (A ω) (r (X ω)) ay := rfl
    have hm_abs : Measurable (fun ω ↦ |∑ ay : 𝒜 × Fin 2, (lamHat n p ay - lamStar ay) *
        geoEmpiricalFeatureKnownA pY pAGivenY (A ω) (r (X ω)) ay|) :=
      continuous_abs.measurable.comp (by simpa only [heq_sub] using hm_sub)
    refine Integrable.of_bound hm_abs.aestronglyMeasurable
      ((∑ ay : 𝒜 × Fin 2, |lamHat n p ay - lamStar ay|) * (1 / δ)) (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp_rw [abs_mul]
    exact (Finset.sum_le_sum fun ay _ ↦ mul_le_mul_of_nonneg_left
      (abs_geoEmpiricalFeatureKnownA_le_inv hδ hpAY_mem (A ω) (hr_mem (X ω)) ay)
      (abs_nonneg _)).trans_eq (Finset.sum_mul _ _ _).symm
  rw [← integral_sub h1 h2]
  refine abs_integral_le_integral_abs.trans ?_
  rw [← integral_const_mul]
  refine integral_mono (h1.sub h2).abs (habs_int.const_mul _) fun ω ↦ ?_
  have hce := abs_binaryCrossEntropy_rStar_sub_le (hr_mem (X ω))
    (abs_sum_mul_geoKnownA_le_ball hδ hpAY_mem hp (A ω) (hr_mem (X ω)))
    (abs_sum_mul_geoKnownA_le_ball hδ hpAY_mem hStar_mem (A ω) (hr_mem (X ω)))
  refine hce.trans_eq ?_
  congr 1
  rw [← Finset.sum_sub_distrib]
  refine congrArg abs (Finset.sum_congr rfl fun ay _ ↦ by ring)

end Lemma18_PrimalConsistency6

/-! ### Theorem 5 (`thm:primalOpt`, `20-1143.tex:638-644`) & Non-Vacuity Witness -/
section Theorem5_PrimalOptimality

private lemma tendstoInMeasure_zero_neg {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f : ℕ → α → ℝ} (hf : TendstoInMeasure μ f atTop (fun _ ↦ 0)) :
    TendstoInMeasure μ (fun n x ↦ -f n x) atTop (fun _ ↦ 0) :=
  tendstoInMeasure_iff_norm.mpr fun η hη ↦ by
    simpa only [sub_zero, norm_neg] using (tendstoInMeasure_iff_norm.mp hf) η hη

/-- **Theorem 5 (`thm:primalOpt`, `20-1143.tex:638-644`)** for MSP: under Assumptions 4
(`ass:Atrue`), 5 (`ass:pAY`), 6 (`ass:rhatTV`), 7 (`ass:rhatKL`), `0 < ε` (`ass:epsilon`), and 9
(`ass:strongConvex`),
`-\E[H_b(r(X), r*(\hat{\lambda}^T \hat{\mathbf{f}}(A); \hat{r}(X)))]
  + \E[H_b(r(X), r*(\lambda^{*T} \mathbf{f}(A); r(X)))] \overset{p}{\to} 0`. -/
theorem thm_primalOpt_msp {Ω Ω_r 𝒳 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω_r]
    [MeasurableSpace 𝒳] [Fintype 𝒜] [DecidableEq 𝒜] [MeasurableSpace 𝒜]
    [MeasurableSingletonClass 𝒜] (P : Measure Ω) [IsProbabilityMeasure P]
    (P_r : Measure Ω_r) [IsProbabilityMeasure P_r]
    {X : Ω → 𝒳} (hX : Measurable X) {A : Ω → 𝒜} (hA : Measurable A)
    {attr : 𝒳 → 𝒜} (hattr : Measurable attr) (hA_eq : (fun ω ↦ attr (X ω)) =ᵐ[P] A)
    {r : 𝒳 → ℝ} (hr_meas : Measurable r) (hr_mem : ∀ x, r x ∈ Icc 0 1)
    {rHat : ℕ → Ω_r → 𝒳 → ℝ} (hrHat_meas : ∀ n, Measurable (Function.uncurry (rHat n)))
    (hrHat_mem : ∀ n ω_r x, rHat n ω_r x ∈ Icc 0 1)
    (h_ac : ∀ n ω_r x, (rHat n ω_r x = 0 → r x = 0) ∧ (rHat n ω_r x = 1 → r x = 1))
    (hkl_int : ∀ n ω_r,
      Integrable (fun ω ↦ InformationTheory.binaryKLDiv (r (X ω)) (rHat n ω_r (X ω))) P)
    (hkl_tendsto : TendstoInMeasure P_r
      (fun n ω_r ↦ ∫ ω, InformationTheory.binaryKLDiv (r (X ω)) (rHat n ω_r (X ω)) ∂P)
      atTop (fun _ ↦ 0))
    {ε δ τ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    {pHatA : ℕ → Ω_r × (ℕ → Ω) → 𝒜 → ℝ} (hpHatA_mem : ∀ n p a, pHatA n p a ∈ Icc δ 1)
    (hA_ge : ∀ a : 𝒜, δ ≤ P.real {ω | A ω = a})
    (hpHatA_tendsto : ∀ a : 𝒜, TendstoInMeasure (P_r.prod (Measure.infinitePi fun _ : ℕ ↦ P))
      (fun n p ↦ pHatA n p a) atTop (fun _ ↦ P.real {ω | A ω = a}))
    (hrHat_tv : TendstoInMeasure P_r (fun n ω_r ↦
      MeasureTheory.tvDist (P.map (fun ω ↦ (A ω, rHat n ω_r (X ω))))
        (P.map (fun ω ↦ (A ω, r (X ω))))) atTop (fun _ ↦ 0))
    {lamHat : ℕ → Ω_r × (ℕ → Ω) → 𝒜 → ℝ}
    (hlamHat : ∀ n p, IsMinOn (empiricalDualObj (fun i : Fin n ↦ rHat n p.1 (X (p.2 i)))
      (fun i a ↦ mspEmpiricalFeatureKnownA (pHatA n p) (A (p.2 i)) a) ε) Set.univ (lamHat n p))
    {lamStar : 𝒜 → ℝ} (hlamStar : IsMinOn (mspDualObj P X A r ε) Set.univ lamStar)
    (hSC : ∀ lam ∈ l1ClosedBall (Real.log 2 / ε + 1), DualStrongConvexityFor P
      (fun ω a ↦ mspEmpiricalFeatureKnownA (fun a' ↦ P.real {ω' | A ω' = a'}) (A ω) a)
      (fun ω ↦ r (X ω)) lamStar lam τ) :
    TendstoInMeasure (P_r.prod (Measure.infinitePi fun _ : ℕ ↦ P))
      (fun n p ↦
        -(∫ ω, binaryCrossEntropy (r (X ω)) (rStar (∑ a : 𝒜, lamHat n p a *
            mspEmpiricalFeatureKnownA (pHatA n p) (A ω) a) (rHat n p.1 (X ω))) ∂P) +
          (∫ ω, binaryCrossEntropy (r (X ω))
            (rStar (mspMu P X A lamStar (X ω)) (r (X ω))) ∂P))
      atTop (fun _ ↦ 0) := by
  let μ := P_r.prod (Measure.infinitePi fun _ : ℕ ↦ P)
  let pA : 𝒜 → ℝ := fun a' ↦ P.real {ω' | A ω' = a'}
  have hA_pos : ∀ a, 0 < pA a := fun a ↦ hδ.trans_le (hA_ge a)
  have htrue_star : ∫ ω, binaryCrossEntropy (r (X ω))
        (rStar (mspMu P X A lamStar (X ω)) (r (X ω))) ∂P =
      ∫ ω, binaryCrossEntropy (r (X ω)) (rStar (∑ a : 𝒜, lamStar a *
        mspEmpiricalFeatureKnownA pA (A ω) a) (r (X ω))) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [mspMu_eq_mspMuKnownA_ae P hX hA hA_pos hattr hA_eq lamStar, hA_eq]
      with ω hμ hae
    rw [hμ, mspMuKnownA_def, sum_mul_mspEmpiricalFeatureKnownA _ (fun a ↦ (hA_pos a).ne'), hae]
  have hrHat_meas1 : ∀ n ω_r, Measurable (rHat n ω_r) := fun n ω_r ↦
    (hrHat_meas n).comp measurable_prodMk_left
  let μEst : ℕ → Ω_r × (ℕ → Ω) → Ω → ℝ := fun n p ω ↦
    ∑ a : 𝒜, lamHat n p a * mspEmpiricalFeatureKnownA (pHatA n p) (A ω) a
  have hμ_meas : ∀ n p, Measurable (μEst n p) := fun n p ↦
    measurable_sum_mul_mspKnownA hA (lamHat n p) (pHatA n p)
  have hμ_bdd : ∀ n p, ∃ M, ∀ ω, |μEst n p ω| ≤ M := fun n p ↦ by
    refine ⟨(∑ a : 𝒜, |lamHat n p a|) * (1 / δ), fun ω ↦ ?_⟩
    obtain ⟨ω₀, _⟩ := nonempty_univ_of_isProbabilityMeasure P
    have hδ1 : δ ≤ 1 :=
      (hA_ge (A ω₀)).trans ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp_rw [abs_mul]
    exact (Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
      (abs_mspEmpiricalFeatureKnownA_le_inv hδ hδ1 (hpHatA_mem n p) (A ω) a)
      (abs_nonneg _)).trans_eq (Finset.sum_mul _ _ _).symm
  have hl16 := lem_primalConsistency1 P P_r hX hr_meas hr_mem hrHat_meas1 hrHat_mem h_ac hkl_int
    hkl_tendsto μEst hμ_meas hμ_bdd
  have hball := tendstoInMeasure_mspBall_event P P_r hX hA hattr hA_eq hr_meas hr_mem hrHat_meas
    hrHat_mem hε hδ hpHatA_mem hA_ge hpHatA_tendsto hrHat_tv hlamHat hlamStar
  have hl17 := lem_primalConsistency2_msp P P_r hX hA hr_meas hr_mem
    (by have : 0 ≤ Real.log 2 / ε := div_nonneg (Real.log_nonneg one_le_two) hε.le; linarith)
    hδ hpHatA_mem hA_ge hpHatA_tendsto hball
  have hl18 := lem_primalConsistency6_msp P P_r hX hA hattr hA_eq hr_meas hr_mem hrHat_meas
    hrHat_mem hε hδ hpHatA_mem hA_ge hpHatA_tendsto hrHat_tv hlamHat hlamStar hSC
  have hsum := tendstoInMeasure_zero_add μ (tendstoInMeasure_zero_add μ hl16 hl17) hl18
  refine (tendstoInMeasure_zero_neg μ hsum).congr (fun _ ↦ Eventually.of_forall fun p ↦ ?_)
    (Eventually.of_forall fun _ ↦ rfl)
  dsimp [μEst, pA]; rw [htrue_star]; ring

/-- **Theorem 5 (`thm:primalOpt`, `20-1143.tex:638-644`)** for GEO: under Assumptions 4
(`ass:Atrue`), 5 (`ass:pAY`), 6 (`ass:rhatTV`), 7 (`ass:rhatKL`), `0 < ε` (`ass:epsilon`), and 9
(`ass:strongConvex`),
`-\E[H_b(r(X), r*(\hat{\lambda}^T \hat{\mathbf{f}}(A, \hat{r}(X)); \hat{r}(X)))]
  + \E[H_b(r(X), r*(\lambda^{*T} \mathbf{f}(A, r(X)); r(X)))] \overset{p}{\to} 0`. -/
theorem thm_primalOpt_geo {Ω Ω_r 𝒳 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω_r]
    [MeasurableSpace 𝒳] [Fintype 𝒜] [DecidableEq 𝒜] [MeasurableSpace 𝒜]
    [MeasurableSingletonClass 𝒜] (P : Measure Ω) [IsProbabilityMeasure P]
    (P_r : Measure Ω_r) [IsProbabilityMeasure P_r]
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → Fin 2} (hY : Measurable Y)
    {A : Ω → 𝒜} (hA : Measurable A)
    {attr : 𝒳 → 𝒜} (hattr : Measurable attr) (hA_eq : (fun ω ↦ attr (X ω)) =ᵐ[P] A)
    {rHat : ℕ → Ω_r → 𝒳 → ℝ} (hrHat_meas : ∀ n, Measurable (Function.uncurry (rHat n)))
    (hrHat_mem : ∀ n ω_r x, rHat n ω_r x ∈ Icc 0 1)
    (h_ac : ∀ n ω_r x, (rHat n ω_r x = 0 → origScore P X Y x = 0) ∧
      (rHat n ω_r x = 1 → origScore P X Y x = 1))
    (hkl_int : ∀ n ω_r, Integrable (fun ω ↦
      InformationTheory.binaryKLDiv (origScore P X Y (X ω)) (rHat n ω_r (X ω))) P)
    (hkl_tendsto : TendstoInMeasure P_r (fun n ω_r ↦ ∫ ω,
      InformationTheory.binaryKLDiv (origScore P X Y (X ω)) (rHat n ω_r (X ω)) ∂P)
      atTop (fun _ ↦ 0))
    {ε δ τ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    {pHatAY : ℕ → Ω_r × (ℕ → Ω) → 𝒜 → Fin 2 → ℝ}
    (hpHatAY_mem : ∀ n p a y, pHatAY n p a y ∈ Icc δ 1)
    (hAY_ge : ∀ (a : 𝒜) (y : Fin 2), δ ≤ P.real {ω | A ω = a ∧ Y ω = y})
    (hpHatAY_tendsto : ∀ (a : 𝒜) (y : Fin 2),
      TendstoInMeasure (P_r.prod (Measure.infinitePi fun _ : ℕ ↦ P))
        (fun n p ↦ pHatAY n p a y) atTop (fun _ ↦ P.real {ω | A ω = a ∧ Y ω = y}))
    (hrHat_tv : TendstoInMeasure P_r (fun n ω_r ↦
      MeasureTheory.tvDist (P.map (fun ω ↦ (A ω, rHat n ω_r (X ω))))
        (P.map (fun ω ↦ (A ω, origScore P X Y (X ω))))) atTop (fun _ ↦ 0))
    {lamHat : ℕ → Ω_r × (ℕ → Ω) → 𝒜 × Fin 2 → ℝ}
    (hlamHat : ∀ n p, IsMinOn (empiricalDualObj (fun i : Fin n ↦ rHat n p.1 (X (p.2 i)))
      (fun i ay ↦ geoEmpiricalFeatureKnownA (fun y ↦ ∑ a : 𝒜, pHatAY n p a y)
        (fun a y ↦ pHatAY n p a y / ∑ a' : 𝒜, pHatAY n p a' y)
        (A (p.2 i)) (rHat n p.1 (X (p.2 i))) ay) ε) Set.univ (lamHat n p))
    {lamStar : 𝒜 × Fin 2 → ℝ}
    (hlamStar : IsMinOn (geoDualObj P X Y A (origScore P X Y) ε) Set.univ lamStar)
    (hSC : ∀ lam ∈ l1ClosedBall (Real.log 2 / ε + 1), DualStrongConvexityFor P
      (fun ω ay ↦ geoEmpiricalFeatureKnownA
        (fun y ↦ ∑ a : 𝒜, P.real {ω' | A ω' = a ∧ Y ω' = y})
        (fun a y ↦ P.real {ω' | A ω' = a ∧ Y ω' = y} /
          ∑ a' : 𝒜, P.real {ω' | A ω' = a' ∧ Y ω' = y})
        (A ω) (origScore P X Y (X ω)) ay)
      (fun ω ↦ origScore P X Y (X ω)) lamStar lam τ) :
    TendstoInMeasure (P_r.prod (Measure.infinitePi fun _ : ℕ ↦ P))
      (fun n p ↦
        -(∫ ω, binaryCrossEntropy (origScore P X Y (X ω)) (rStar (∑ ay : 𝒜 × Fin 2, lamHat n p ay *
            geoEmpiricalFeatureKnownA (fun y ↦ ∑ a : 𝒜, pHatAY n p a y)
              (fun a y ↦ pHatAY n p a y / ∑ a' : 𝒜, pHatAY n p a' y)
              (A ω) (rHat n p.1 (X ω)) ay) (rHat n p.1 (X ω))) ∂P) +
          (∫ ω, binaryCrossEntropy (origScore P X Y (X ω))
            (rStar (geoMu P X Y A lamStar (X ω)) (origScore P X Y (X ω))) ∂P))
      atTop (fun _ ↦ 0) := by
  let μ := P_r.prod (Measure.infinitePi fun _ : ℕ ↦ P)
  let r : 𝒳 → ℝ := origScore P X Y
  let pAY : 𝒜 → Fin 2 → ℝ := fun a y ↦ P.real {ω' | A ω' = a ∧ Y ω' = y}
  let pY : Fin 2 → ℝ := fun y ↦ ∑ a : 𝒜, pAY a y
  let pAGivenY : 𝒜 → Fin 2 → ℝ := fun a y ↦ pAY a y / pY y
  have hr_meas : Measurable r := origScore_measurable P X Y
  have hr_mem : ∀ x, r x ∈ Icc 0 1 := origScore_mem_Icc P X Y
  have hAY_pos : ∀ a y, 0 < pAY a y := fun a y ↦ hδ.trans_le (hAY_ge a y)
  have hpY_eq : (fun y : Fin 2 ↦ P.real {ω | Y ω = y}) = pY := prob_Y_eq_sum_AY P hA hY
  obtain ⟨ω₀, _⟩ := nonempty_univ_of_isProbabilityMeasure P
  have hY_pos : ∀ y : Fin 2, 0 < P.real {ω | Y ω = y} := fun y ↦ by
    change 0 < (fun y' : Fin 2 ↦ P.real {ω | Y ω = y'}) y
    rw [hpY_eq]
    exact (hAY_pos (A ω₀) y).trans_le
      (Finset.single_le_sum (fun a _ ↦ (hAY_pos a y).le) (Finset.mem_univ (A ω₀)))
  have hAGY_pos : ∀ a y, 0 < condProbAGivenY P Y A a y := fun a y ↦ by
    rw [condProbAGivenY_def]
    exact div_pos (hAY_pos a y) (hY_pos y)
  have htrue_star : ∫ ω, binaryCrossEntropy (r (X ω))
        (rStar (geoMu P X Y A lamStar (X ω)) (r (X ω))) ∂P =
      ∫ ω, binaryCrossEntropy (r (X ω)) (rStar (∑ ay : 𝒜 × Fin 2, lamStar ay *
        geoEmpiricalFeatureKnownA pY pAGivenY (A ω) (r (X ω)) ay) (r (X ω))) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [geoMu_eq_geoMuKnownA_ae P hX hY hA hAY_pos hattr hA_eq lamStar, hA_eq]
      with ω hμ hae
    rw [hμ, geoMuKnownA_def]
    have hcond : ∀ y : Fin 2, condProbY (origScore P X Y) y (X ω) =
        if y = 1 then r (X ω) else 1 - r (X ω) := fun y ↦ by
      fin_cases y <;> [exact condProbY_zero _ _; exact condProbY_one _ _]
    dsimp only [r]; simp_rw [hcond]
    have hpY_at : ∀ y : Fin 2, P.real {ω | Y ω = y} = pY y := congrFun hpY_eq
    have hpAGY_at : ∀ a y, condProbAGivenY P Y A a y = pAGivenY a y :=
      fun a y ↦ by rw [condProbAGivenY_def, hpY_at]
    simp_rw [hpY_at, hpAGY_at]
    rw [← sum_mul_geoEmpiricalFeatureKnownA pY pAGivenY (fun y ↦ (hpY_at y ▸ hY_pos y).ne')
      (fun a y ↦ (hpAGY_at a y ▸ hAGY_pos a y).ne'), hae]
  have hrHat_meas1 : ∀ n ω_r, Measurable (rHat n ω_r) := fun n ω_r ↦
    (hrHat_meas n).comp measurable_prodMk_left
  let μEst : ℕ → Ω_r × (ℕ → Ω) → Ω → ℝ := fun n p ω ↦
    ∑ ay : 𝒜 × Fin 2, lamHat n p ay * geoEmpiricalFeatureKnownA
      (fun y ↦ ∑ a : 𝒜, pHatAY n p a y)
      (fun a y ↦ pHatAY n p a y / ∑ a' : 𝒜, pHatAY n p a' y) (A ω) (rHat n p.1 (X ω)) ay
  have hμ_meas : ∀ n p, Measurable (μEst n p) := fun n p ↦
    measurable_sum_mul_geoKnownA hX hA (lamHat n p) (fun y ↦ ∑ a : 𝒜, pHatAY n p a y)
      (fun a y ↦ pHatAY n p a y / ∑ a' : 𝒜, pHatAY n p a' y)
      (fun y ↦ (Finset.sum_pos' (fun a _ ↦ (hδ.trans_le (hpHatAY_mem n p a y).1).le)
        ⟨A ω₀, Finset.mem_univ _, hδ.trans_le (hpHatAY_mem n p (A ω₀) y).1⟩).ne')
      (fun a y ↦ div_ne_zero (hδ.trans_le (hpHatAY_mem n p a y).1).ne'
        (Finset.sum_pos' (fun a' _ ↦ (hδ.trans_le (hpHatAY_mem n p a' y).1).le)
          ⟨A ω₀, Finset.mem_univ _, hδ.trans_le (hpHatAY_mem n p (A ω₀) y).1⟩).ne')
      (hrHat_meas1 n p.1)
  have hμ_bdd : ∀ n p, ∃ M, ∀ ω, |μEst n p ω| ≤ M := fun n p ↦ by
    refine ⟨(∑ ay : 𝒜 × Fin 2, |lamHat n p ay|) * (1 / δ), fun ω ↦ ?_⟩
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp_rw [abs_mul]
    exact (Finset.sum_le_sum fun ay _ ↦ mul_le_mul_of_nonneg_left
      (abs_geoEmpiricalFeatureKnownA_le_inv hδ (hpHatAY_mem n p) (A ω)
        (hrHat_mem n p.1 (X ω)) ay) (abs_nonneg _)).trans_eq (Finset.sum_mul _ _ _).symm
  have hl16 := lem_primalConsistency1 P P_r hX hr_meas hr_mem hrHat_meas1 hrHat_mem h_ac hkl_int
    hkl_tendsto μEst hμ_meas hμ_bdd
  have hball := tendstoInMeasure_geoBall_event P P_r hX hY hA hattr hA_eq hrHat_meas hrHat_mem
    hε hδ hpHatAY_mem hAY_ge hpHatAY_tendsto hrHat_tv hlamHat hlamStar
  have hrHat_L1 := lem_KL_L1_rhatL1ConvProb P P_r hX hr_meas hr_mem hrHat_meas1 hrHat_mem h_ac
    hkl_int hkl_tendsto
  have hl17 := lem_primalConsistency2_geo P P_r hX hY hA hrHat_meas1 hrHat_mem
    (by have : 0 ≤ Real.log 2 / ε := div_nonneg (Real.log_nonneg one_le_two) hε.le; linarith)
    hδ hpHatAY_mem hAY_ge hpHatAY_tendsto hrHat_L1 hball
  have hl18 := lem_primalConsistency6_geo P P_r hX hY hA hattr hA_eq hrHat_meas hrHat_mem hε hδ
    hpHatAY_mem hAY_ge hpHatAY_tendsto hrHat_tv hlamHat hlamStar hSC
  have hsum := tendstoInMeasure_zero_add μ (tendstoInMeasure_zero_add μ hl16 hl17) hl18
  refine (tendstoInMeasure_zero_neg μ hsum).congr (fun _ ↦ Eventually.of_forall fun p ↦ ?_)
    (Eventually.of_forall fun _ ↦ rfl)
  dsimp [μEst, r, pAY, pY, pAGivenY]; rw [htrue_star]; ring

private lemma sSurrogate_ge_of_quarter_or_three_quarter {μ r M : ℝ}
    (hr : r = 1 / 4 ∨ r = 3 / 4) (hμ : |μ| ≤ M) (hM : 0 ≤ M) :
    (3 / 16 : ℝ) / ((1 + M) ^ 2 + 4 * M) ≤ sSurrogate μ r := by
  have hr_eq : r * (1 - r) = 3 / 16 := by rcases hr with rfl | rfl <;> norm_num
  have hr0 : r ≠ 0 := by rcases hr with rfl | rfl <;> norm_num
  have hr1 : r ≠ 1 := by rcases hr with rfl | rfl <;> norm_num
  have hden_ge1 : 1 ≤ (1 + M) ^ 2 + 4 * M := by nlinarith
  have hden_pos : 0 < (1 + M) ^ 2 + 4 * M := by positivity
  by_cases hμ0 : μ = 0
  · simp only [hμ0, sSurrogate_def, hr0, hr1, ↓reduceIte, hr_eq]
    exact div_le_self (by norm_num) hden_ge1
  · simp only [sSurrogate_def, hr0, hr1, hμ0, ↓reduceIte]
    set D : ℝ := √((1 + μ) ^ 2 - 4 * r * μ)
    set N : ℝ := 1 + (1 - 2 * r) * μ
    have hD2_eq : D ^ 2 = (1 + μ) ^ 2 - 4 * r * μ := by
      dsimp [D]
      exact Real.sq_sqrt (rStar_discriminant_nonneg μ
        (by rcases hr with rfl | rfl <;> constructor <;> norm_num))
    have hdiff : D ^ 2 - N ^ 2 = (3 / 4 : ℝ) * μ ^ 2 := by
      dsimp [N]
      rw [hD2_eq]
      nlinarith [hr_eq]
    have hD2_pos : 0 < D ^ 2 := by nlinarith [sq_nonneg N, sq_pos_of_ne_zero hμ0]
    have hD_pos : 0 < D := Real.sqrt_pos.mpr (by rw [← hD2_eq]; exact hD2_pos)
    have hN_lt_D : |N| < D := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _)
        (by rw [hD2_eq] at *; linarith [sq_pos_of_ne_zero hμ0])
    have hDN_pos : 0 < D + N := by linarith [neg_le_abs N]
    have hDN_le : D + N ≤ 2 * D := by linarith [le_abs_self N]
    have hD2_ub : D ^ 2 ≤ (1 + M) ^ 2 + 4 * M := by
      rw [hD2_eq]
      have hab : |μ| ≤ M := hμ
      have h1 : (1 + μ) ^ 2 ≤ (1 + M) ^ 2 := by nlinarith [abs_le.mp hab]
      have h4 : -4 * r * μ ≤ 4 * M := by
        rcases hr with rfl | rfl <;> nlinarith [abs_le.mp hab]
      linarith
    have hrat : (1 - N / D) / (2 * μ ^ 2) = (3 / 4 : ℝ) / (2 * D * (D + N)) := by
      have hμ2_ne : 2 * μ ^ 2 ≠ 0 := by positivity
      have hd_ne : 2 * D * (D + N) ≠ 0 := by positivity
      rw [div_eq_div_iff hμ2_ne hd_ne]
      field_simp [hD_pos.ne']
      linarith [hdiff]
    rw [hrat]
    have hprod_le : 2 * D * (D + N) ≤ 4 * ((1 + M) ^ 2 + 4 * M) := by
      calc 2 * D * (D + N) ≤ 2 * D * (2 * D) := mul_le_mul_of_nonneg_left hDN_le (by positivity)
        _ = 4 * D ^ 2 := by ring
        _ ≤ 4 * ((1 + M) ^ 2 + 4 * M) := mul_le_mul_of_nonneg_left hD2_ub (by norm_num)
    calc (3 / 16 : ℝ) / ((1 + M) ^ 2 + 4 * M)
        = (3 / 4 : ℝ) / (4 * ((1 + M) ^ 2 + 4 * M)) := by field_simp; ring
      _ ≤ (3 / 4 : ℝ) / (2 * D * (D + N)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hprod_le

private lemma tendstoInMeasure_Icc01_of_vanish_ge {f : ℕ → ℝ → ℝ}
    (hf : ∀ (n : ℕ) (ω_r : ℝ), 1 / ((n : ℝ) + 2) ≤ ω_r → f n ω_r = 0) :
    TendstoInMeasure ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) f atTop (fun _ ↦ 0) := by
  rw [tendstoInMeasure_iff_norm]
  intro η hη
  have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / (n + 2 : ℝ))) atTop (𝓝 0) := by
    have hreal : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
    fun n ↦ ?_
  have hsub : {ω_r : ℝ | η ≤ ‖f n ω_r - 0‖} ⊆ Iio (1 / (n + 2 : ℝ)) := by
    intro ω_r hω
    simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs, Set.mem_Iio] at hω ⊢
    by_contra! hge
    rw [hf n ω_r hge, abs_zero] at hω
    linarith
  calc ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) {ω_r | η ≤ ‖f n ω_r - 0‖}
      ≤ ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) (Iio (1 / (n + 2 : ℝ))) :=
        measure_mono hsub
    _ = volume (Iio (1 / (n + 2 : ℝ)) ∩ Icc (0 : ℝ) 1) := Measure.restrict_apply measurableSet_Iio
    _ ≤ volume (Ico (0 : ℝ) (1 / (n + 2 : ℝ))) := measure_mono fun x hx ↦ ⟨hx.2.1, hx.1⟩
    _ = ENNReal.ofReal (1 / (n + 2 : ℝ)) := by rw [Real.volume_Ico, sub_zero]

private local instance : IsProbabilityMeasure witnessMeasure := isProbabilityMeasure_witnessMeasure

/-- Concrete non-vacuity witness for **Theorem 5 (`thm:primalOpt`)** on `witnessMeasure`
(`Fin 2 × Fin 2`), verifying Assumption 7 (`ass:rhatKL`), Assumption 9 (`ass:strongConvex`), and
simultaneous MSP and GEO asymptotic primal optimality. -/
theorem witnessMeasure_joint_msp_and_geo_primalOpt :
    let P_r : Measure ℝ := (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)
    let r : Fin 2 → ℝ := origScore witnessMeasure Prod.fst Prod.snd
    let rHat : ℕ → ℝ → Fin 2 → ℝ := fun n ω_r x ↦
      if ω_r < 1 / (n + 2 : ℝ) then 1 / 2 else r x
    let pHatA : ℕ → ℝ × (ℕ → Fin 2 × Fin 2) → Fin 2 → ℝ := fun n p a ↦
      max (1 / 8) (min 1 (ProbabilityTheory.empiricalExpectation (fun i : Fin n ↦ p.2 i)
        ({ω : Fin 2 × Fin 2 | ω.1 = a}.indicator fun _ ↦ (1 : ℝ))))
    let pHatAY : ℕ → ℝ × (ℕ → Fin 2 × Fin 2) → Fin 2 → Fin 2 → ℝ := fun n p a y ↦
      max (1 / 8) (min 1 (ProbabilityTheory.empiricalExpectation (fun i : Fin n ↦ p.2 i)
        ({ω : Fin 2 × Fin 2 | ω.1 = a ∧ ω.2 = y}.indicator fun _ ↦ (1 : ℝ))))
    ∃ (lamStarMSP : Fin 2 → ℝ) (lamHatMSP : ℕ → ℝ × (ℕ → Fin 2 × Fin 2) → Fin 2 → ℝ)
      (lamStarGEO : Fin 2 × Fin 2 → ℝ)
      (lamHatGEO : ℕ → ℝ × (ℕ → Fin 2 × Fin 2) → Fin 2 × Fin 2 → ℝ),
      IsMinOn (mspDualObj witnessMeasure Prod.fst Prod.fst r (1 / 10)) Set.univ lamStarMSP ∧
      (∀ n p, IsMinOn (empiricalDualObj (fun i : Fin n ↦ rHat n p.1 (p.2 i).1)
        (fun i a ↦ mspEmpiricalFeatureKnownA (pHatA n p) (p.2 i).1 a) (1 / 10))
        Set.univ (lamHatMSP n p)) ∧
      IsMinOn (geoDualObj witnessMeasure Prod.fst Prod.snd Prod.fst r (1 / 10))
        Set.univ lamStarGEO ∧
      (∀ n p, IsMinOn (empiricalDualObj (fun i : Fin n ↦ rHat n p.1 (p.2 i).1)
        (fun i ay ↦ geoEmpiricalFeatureKnownA (fun y ↦ ∑ a : Fin 2, pHatAY n p a y)
          (fun a y ↦ pHatAY n p a y / ∑ a' : Fin 2, pHatAY n p a' y)
          (p.2 i).1 (rHat n p.1 (p.2 i).1) ay) (1 / 10)) Set.univ (lamHatGEO n p)) ∧
      TendstoInMeasure (P_r.prod (Measure.infinitePi fun _ : ℕ ↦ witnessMeasure))
        (fun n p ↦
          -(∫ ω, binaryCrossEntropy (r ω.1) (rStar (∑ a : Fin 2, lamHatMSP n p a *
              mspEmpiricalFeatureKnownA (pHatA n p) ω.1 a) (rHat n p.1 ω.1)) ∂witnessMeasure) +
            (∫ ω, binaryCrossEntropy (r ω.1)
              (rStar (mspMu witnessMeasure Prod.fst Prod.fst lamStarMSP ω.1) (r ω.1))
              ∂witnessMeasure))
        atTop (fun _ ↦ 0) ∧
      TendstoInMeasure (P_r.prod (Measure.infinitePi fun _ : ℕ ↦ witnessMeasure))
        (fun n p ↦
          -(∫ ω, binaryCrossEntropy (r ω.1) (rStar (∑ ay : Fin 2 × Fin 2, lamHatGEO n p ay *
              geoEmpiricalFeatureKnownA (fun y ↦ ∑ a : Fin 2, pHatAY n p a y)
                (fun a y ↦ pHatAY n p a y / ∑ a' : Fin 2, pHatAY n p a' y)
                ω.1 (rHat n p.1 ω.1) ay) (rHat n p.1 ω.1)) ∂witnessMeasure) +
            (∫ ω, binaryCrossEntropy (r ω.1)
              (rStar (geoMu witnessMeasure Prod.fst Prod.snd Prod.fst lamStarGEO ω.1) (r ω.1))
              ∂witnessMeasure))
        atTop (fun _ ↦ 0) := by
  let P_r : Measure ℝ := (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)
  have hPr_prob : IsProbabilityMeasure P_r := isProbabilityMeasure_volume_restrict_Icc01
  let r : Fin 2 → ℝ := origScore witnessMeasure Prod.fst Prod.snd
  let rHat : ℕ → ℝ → Fin 2 → ℝ := fun n ω_r x ↦
    if ω_r < 1 / (n + 2 : ℝ) then 1 / 2 else r x
  let pHatA : ℕ → ℝ × (ℕ → Fin 2 × Fin 2) → Fin 2 → ℝ := fun n p a ↦
    max (1 / 8) (min 1 (ProbabilityTheory.empiricalExpectation (fun i : Fin n ↦ p.2 i)
      ({ω : Fin 2 × Fin 2 | ω.1 = a}.indicator fun _ ↦ (1 : ℝ))))
  let pHatAY : ℕ → ℝ × (ℕ → Fin 2 × Fin 2) → Fin 2 → Fin 2 → ℝ := fun n p a y ↦
    max (1 / 8) (min 1 (ProbabilityTheory.empiricalExpectation (fun i : Fin n ↦ p.2 i)
      ({ω : Fin 2 × Fin 2 | ω.1 = a ∧ ω.2 = y}.indicator fun _ ↦ (1 : ℝ))))
  have hr_meas : Measurable r := origScore_measurable witnessMeasure Prod.fst Prod.snd
  have hr_mem : ∀ x, r x ∈ Icc 0 1 := origScore_mem_Icc witnessMeasure Prod.fst Prod.snd
  have hr_vals : ∀ x : Fin 2, r x = 1 / 4 ∨ r x = 3 / 4 := fun x ↦ by
    fin_cases x <;> [left; right] <;> simp [r, witnessMeasure_origScore]
  have hrHat_meas : ∀ n, Measurable (Function.uncurry (rHat n)) := fun n ↦
    Measurable.ite (measurableSet_lt measurable_fst measurable_const) measurable_const
      (hr_meas.comp measurable_snd)
  have hrHat_mem : ∀ n ω_r x, rHat n ω_r x ∈ Icc 0 1 := fun n ω_r x ↦ by
    dsimp [rHat]; split_ifs
    · constructor <;> norm_num
    · exact hr_mem x
  have h_ac : ∀ n ω_r x, (rHat n ω_r x = 0 → r x = 0) ∧ (rHat n ω_r x = 1 → r x = 1) := by
    intro n ω_r x
    have hrH : rHat n ω_r x = 1 / 2 ∨ rHat n ω_r x = 1 / 4 ∨ rHat n ω_r x = 3 / 4 := by
      dsimp [rHat]; split_ifs
      · left; rfl
      · right; exact hr_vals x
    constructor <;> intro h <;> rcases hrH with h1 | h1 | h1 <;> linarith
  have hkl_int : ∀ n ω_r,
      Integrable (fun ω ↦ InformationTheory.binaryKLDiv (r ω.1) (rHat n ω_r ω.1))
        witnessMeasure := fun _ _ ↦ .of_finite
  have hkl_tendsto : TendstoInMeasure P_r (fun n ω_r ↦
      ∫ ω, InformationTheory.binaryKLDiv (r ω.1) (rHat n ω_r ω.1) ∂witnessMeasure)
      atTop (fun _ ↦ 0) :=
    tendstoInMeasure_Icc01_of_vanish_ge fun n ω_r hge ↦ by
      have hfn : rHat n ω_r = r := funext fun x ↦ by
        dsimp [rHat]; split_ifs with hlt <;> [exact absurd hlt (not_lt.mpr hge); rfl]
      simp [hfn, InformationTheory.binaryKLDiv_self]
  have hrHat_tv : TendstoInMeasure P_r (fun n ω_r ↦
      MeasureTheory.tvDist (witnessMeasure.map (fun ω ↦ (ω.1, rHat n ω_r ω.1)))
        (witnessMeasure.map (fun ω ↦ (ω.1, r ω.1)))) atTop (fun _ ↦ 0) :=
    tendstoInMeasure_Icc01_of_vanish_ge fun n ω_r hge ↦ by
      have hfn : rHat n ω_r = r := funext fun x ↦ by
        dsimp [rHat]; split_ifs with hlt <;> [exact absurd hlt (not_lt.mpr hge); rfl]
      rw [hfn, MeasureTheory.tvDist_self]
  obtain ⟨_, _, _, _, _, _, ⟨lamStarMSP, lamHatMSP, hlamStarMSP, hlamHatMSP, _⟩,
      ⟨lamStarGEO, lamHatGEO, hlamStarGEO, hlamHatGEO, _⟩⟩ :=
    witnessMeasure_joint_msp_and_geo_consistency
  have hA_ge : ∀ a : Fin 2, (1 / 8 : ℝ) ≤ witnessMeasure.real {ω | ω.1 = a} := by
    intro a
    have hsub : {ω : Fin 2 × Fin 2 | ω.1 = a ∧ ω.2 = 0} ⊆ {ω : Fin 2 × Fin 2 | ω.1 = a} :=
      fun _ h ↦ h.1
    refine le_trans ?_ (measureReal_mono hsub)
    have hs : {ω : Fin 2 × Fin 2 | ω.1 = a ∧ ω.2 = 0} = {(a, 0)} := by ext ⟨x, y⟩; simp
    rw [hs, Measure.real, witnessMeasure_def]
    fin_cases a <;> simp [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3 / 8)]; norm_num
  have hAY_ge : ∀ a y : Fin 2, (1 / 8 : ℝ) ≤ witnessMeasure.real {ω | ω.1 = a ∧ ω.2 = y} := by
    intro a y
    have hs : {ω : Fin 2 × Fin 2 | ω.1 = a ∧ ω.2 = y} = {(a, y)} := by ext ⟨x, z⟩; simp
    rw [hs, Measure.real, witnessMeasure_def]
    fin_cases a <;> fin_cases y <;>
      simp [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3 / 8)] <;> norm_num
  have hpHatA_mem : ∀ n p a, pHatA n p a ∈ Icc (1 / 8 : ℝ) 1 := fun _ _ _ ↦
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hpHatAY_mem : ∀ n p a y, pHatAY n p a y ∈ Icc (1 / 8 : ℝ) 1 := fun _ _ _ _ ↦
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hpHatA_tendsto : ∀ a : Fin 2,
      TendstoInMeasure (P_r.prod (Measure.infinitePi fun _ : ℕ ↦ witnessMeasure))
        (fun n p ↦ pHatA n p a) atTop (fun _ ↦ witnessMeasure.real {ω | ω.1 = a}) := fun a ↦
    tendstoInMeasure_clampedEmpiricalEventFreq witnessMeasure P_r MeasurableSet.of_discrete
      (hA_ge a)
  have hpHatAY_tendsto : ∀ a y : Fin 2,
      TendstoInMeasure (P_r.prod (Measure.infinitePi fun _ : ℕ ↦ witnessMeasure))
        (fun n p ↦ pHatAY n p a y) atTop
        (fun _ ↦ witnessMeasure.real {ω | ω.1 = a ∧ ω.2 = y}) := fun a y ↦
    tendstoInMeasure_clampedEmpiricalEventFreq witnessMeasure P_r MeasurableSet.of_discrete
      (hAY_ge a y)
  set R₁ : ℝ := Real.log 2 / (1 / 10 : ℝ) + 1
  have hR₁_nn : 0 ≤ R₁ := by positivity
  set M_ub : ℝ := 8 * R₁
  have hM_nn : 0 ≤ M_ub := by positivity
  set τ : ℝ := (3 / 16 : ℝ) / ((1 + M_ub) ^ 2 + 4 * M_ub)
  have hτ_pos : 0 < τ := by positivity
  have hconv_ball : ∀ {ι : Type} [Fintype ι] {u v : ι → ℝ},
      u ∈ l1ClosedBall R₁ → v ∈ l1ClosedBall R₁ → ∀ α ∈ Icc (0 : ℝ) 1,
      (α • u + (1 - α) • v) ∈ l1ClosedBall R₁ := fun {ι} _ {u v} hu hv α hα ↦ by
    rw [mem_l1ClosedBall_iff] at hu hv ⊢
    have htri : ∑ i, |(α • u + (1 - α) • v) i| ≤ α * ∑ i, |u i| + (1 - α) * ∑ i, |v i| := by
      calc ∑ i, |α * u i + (1 - α) * v i|
          ≤ ∑ i, (|α * u i| + |(1 - α) * v i|) := Finset.sum_le_sum fun i _ ↦ abs_add_le _ _
        _ = (∑ i, α * |u i|) + ∑ i, (1 - α) * |v i| := by
            rw [Finset.sum_add_distrib]
            congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
            · rw [abs_mul, abs_of_nonneg hα.1]
            · rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hα.2)]
        _ = α * ∑ i, |u i| + (1 - α) * ∑ i, |v i| := by rw [Finset.mul_sum, Finset.mul_sum]
    nlinarith [hα.1, sub_nonneg.mpr hα.2]
  have hpA_mem : ∀ a : Fin 2, witnessMeasure.real {ω | ω.1 = a} ∈ Icc (1 / 8 : ℝ) 1 := fun a ↦
    ⟨hA_ge a, (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩
  have hA_pos : ∀ a : Fin 2, 0 < witnessMeasure.real {ω | ω.1 = a} := fun a ↦
    lt_of_lt_of_le (by norm_num) (hA_ge a)
  have hStarMSP_mem : lamStarMSP ∈ l1ClosedBall R₁ := by
    have h0 := isMinOn_mspDualObj_mem_l1ClosedBall witnessMeasure measurable_fst measurable_fst
      hA_pos hr_meas hr_mem (by norm_num : (0 : ℝ) < 1 / 10) hlamStarMSP
    exact (mem_l1ClosedBall_iff R₁ lamStarMSP).mpr
      (((mem_l1ClosedBall_iff _ lamStarMSP).mp h0).trans (by dsimp [R₁]; linarith))
  have hpAY_mem : ∀ a y : Fin 2,
      witnessMeasure.real {ω | ω.1 = a ∧ ω.2 = y} ∈ Icc (1 / 8 : ℝ) 1 := fun a y ↦
    ⟨hAY_ge a y, (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩
  have hAY_pos : ∀ a y : Fin 2, 0 < witnessMeasure.real {ω | ω.1 = a ∧ ω.2 = y} := fun a y ↦
    lt_of_lt_of_le (by norm_num) (hAY_ge a y)
  have hStarGEO_mem : lamStarGEO ∈ l1ClosedBall R₁ := by
    have h0 := isMinOn_geoDualObj_mem_l1ClosedBall witnessMeasure measurable_fst measurable_snd
      measurable_fst hAY_pos hr_meas hr_mem (by norm_num : (0 : ℝ) < 1 / 10) hlamStarGEO
    exact (mem_l1ClosedBall_iff R₁ lamStarGEO).mpr
      (((mem_l1ClosedBall_iff _ lamStarGEO).mp h0).trans (by dsimp [R₁]; linarith))
  have hSC_msp : ∀ lam ∈ l1ClosedBall R₁, DualStrongConvexityFor witnessMeasure
      (fun ω a ↦ mspEmpiricalFeatureKnownA (fun a' ↦ witnessMeasure.real {ω' | ω'.1 = a'}) ω.1 a)
      (fun ω ↦ r ω.1) lamStarMSP lam τ := fun lam hlam ↦ by
    refine ⟨hτ_pos, fun α hα ↦ ?_⟩
    have hbar_mem := hconv_ball hlam hStarMSP_mem α hα
    rw [← integral_const_mul]
    refine integral_mono .of_finite .of_finite fun ω ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hbd : |∑ a : Fin 2, (α • lam + (1 - α) • lamStarMSP) a * mspEmpiricalFeatureKnownA
        (fun a' ↦ witnessMeasure.real {ω' | ω'.1 = a'}) ω.1 a| ≤ M_ub :=
      (abs_sum_mul_mspKnownA_le_ball (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num)
        hpA_mem hbar_mem ω.1).trans_eq (by dsimp [M_ub]; ring)
    exact sSurrogate_ge_of_quarter_or_three_quarter (hr_vals ω.1) hbd hM_nn
  have hSC_geo : ∀ lam ∈ l1ClosedBall R₁, DualStrongConvexityFor witnessMeasure
      (fun ω ay ↦ geoEmpiricalFeatureKnownA
        (fun y ↦ ∑ a : Fin 2, witnessMeasure.real {ω' | ω'.1 = a ∧ ω'.2 = y})
        (fun a y ↦ witnessMeasure.real {ω' | ω'.1 = a ∧ ω'.2 = y} /
          ∑ a' : Fin 2, witnessMeasure.real {ω' | ω'.1 = a' ∧ ω'.2 = y})
        ω.1 (r ω.1) ay)
      (fun ω ↦ r ω.1) lamStarGEO lam τ := fun lam hlam ↦ by
    refine ⟨hτ_pos, fun α hα ↦ ?_⟩
    have hbar_mem := hconv_ball hlam hStarGEO_mem α hα
    rw [← integral_const_mul]
    refine integral_mono .of_finite .of_finite fun ω ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hbd : |∑ ay : Fin 2 × Fin 2, (α • lam + (1 - α) • lamStarGEO) ay *
        geoEmpiricalFeatureKnownA
          (fun y ↦ ∑ a : Fin 2, witnessMeasure.real {ω' | ω'.1 = a ∧ ω'.2 = y})
          (fun a y ↦ witnessMeasure.real {ω' | ω'.1 = a ∧ ω'.2 = y} /
            ∑ a' : Fin 2, witnessMeasure.real {ω' | ω'.1 = a' ∧ ω'.2 = y})
          ω.1 (r ω.1) ay| ≤ M_ub :=
      (abs_sum_mul_geoKnownA_le_ball (by norm_num : (0 : ℝ) < 1 / 8)
        hpAY_mem hbar_mem ω.1 (hr_mem ω.1)).trans_eq (by dsimp [M_ub]; ring)
    exact sSurrogate_ge_of_quarter_or_three_quarter (hr_vals ω.1) hbd hM_nn
  refine ⟨lamStarMSP, lamHatMSP, lamStarGEO, lamHatGEO, hlamStarMSP, hlamHatMSP,
    hlamStarGEO, hlamHatGEO, ?_, ?_⟩
  · exact thm_primalOpt_msp witnessMeasure P_r measurable_fst measurable_fst
      (attr := id) measurable_id EventuallyEq.rfl hr_meas hr_mem hrHat_meas hrHat_mem
      h_ac hkl_int hkl_tendsto (by norm_num) (by norm_num) hpHatA_mem hA_ge
      hpHatA_tendsto hrHat_tv hlamHatMSP hlamStarMSP hSC_msp
  · exact thm_primalOpt_geo witnessMeasure P_r measurable_fst measurable_snd measurable_fst
      (attr := id) measurable_id EventuallyEq.rfl hrHat_meas hrHat_mem h_ac hkl_int hkl_tendsto
      (by norm_num) (by norm_num) hpHatAY_mem hAY_ge hpHatAY_tendsto hrHat_tv
      hlamHatGEO hlamStarGEO hSC_geo

end Theorem5_PrimalOptimality

end Papers.arxiv_1906_00066

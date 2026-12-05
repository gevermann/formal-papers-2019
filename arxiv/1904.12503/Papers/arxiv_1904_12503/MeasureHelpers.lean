module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Bläsius, Philipp Fischbeck, Tobias
   Friedrich, Maximilian Katzmann, "Solving Vertex Cover in Polynomial Time on Hyperbolic Random
   Graphs", arXiv:1904.12503, https://arxiv.org/abs/1904.12503. Original paper copyright (c)
   2019 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1904_12503.GraphWidth
public import Papers.arxiv_1904_12503.HyperbolicMeasure

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import Papers.arxiv_1904_12503.MultiplicativeChernoff

/-!
# High-Probability Vertex Dominance Near the Center of Hyperbolic Random Graphs

This module proves the high-probability dominance results of
Bläsius–Fischbeck–Friedrich–Katzmann (`arXiv:1904.12503`, Section 3.1), along with reusable
product-measure Chernoff conditioning lemmas for `hrgMeasure`:

1. **Lemma `lem:whp-domination-near-center` (`hyperbolic_vertex_cover_arxiv.tex:571-600`)**:
   `strict_domination_near_center_failure_le` and `whp_domination_near_center`.
2. **Corollary `col:dominance-removes-inner-disk` (`hyperbolic_vertex_cover_arxiv.tex:602-607`)**:
   `whp_dominance_removes_inner_disk`, `whp_dominance_removes_inner_disk_of_gt_eight_div`, and
   `dominance_removes_inner_disk_tendsto_of_gt_four_div`, together with the threshold sharpness
   witness `counterexample_union_threshold_four_div`.
-/

public section

namespace Papers.arxiv_1904_12503

open MeasureTheory ProbabilityTheory Filter Real
open scoped MeasureTheory ENNReal

/-! ### Inner-Disk Cutoff Radius and Product-Measure Helpers -/

/-- The inner-disk cutoff radius `ρ = R - 2 log log (n^c)` from Sections 3.1–3.2
(`hyperbolic_vertex_cover_arxiv.tex:575, 605, 804`). -/
@[expose]
noncomputable def innerDiskCutoff (kbar c : ℝ) (n : ℕ) : ℝ :=
  hrgRadius kbar n - 2 * Real.log (Real.log ((n : ℝ) ^ c))

lemma innerDiskCutoff_eq_sub (kbar c : ℝ) (n : ℕ) : innerDiskCutoff kbar c n =
    hrgRadius kbar n - 2 * Real.log (Real.log ((n : ℝ) ^ c)) := rfl

lemma tendsto_hrgRadius_atTop {kbar : ℝ} (hκ : 0 < kbar) :
    Tendsto (hrgRadius kbar) atTop atTop := by
  rw [show hrgRadius kbar = _ from funext (hrgRadius_eq_two_mul_log kbar)]
  refine Tendsto.const_mul_atTop (by norm_num) (Real.tendsto_log_atTop.comp ?_)
  have heq : (fun n : ℕ => 8 * (n : ℝ) / (Real.pi * kbar)) =
      fun n : ℕ => (8 / (Real.pi * kbar)) * (n : ℝ) := by ext n; ring
  rw [heq]
  exact Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop

lemma exp_neg_hrgRadius_div_two {kbar : ℝ} (hκ : 0 < kbar) {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (-hrgRadius kbar n / 2) = Real.pi * kbar / (8 * (n : ℝ)) := by
  have hpos : 0 < 8 * (n : ℝ) / (Real.pi * kbar) := by positivity
  simp_rw [hrgRadius_eq_two_mul_log]
  rw [show -(2 * Real.log (8 * (n : ℝ) / (Real.pi * kbar))) / 2 =
      -Real.log (8 * (n : ℝ) / (Real.pi * kbar)) by ring, Real.exp_neg, Real.exp_log hpos, inv_div]

lemma measurableSet_inDisk (R : ℝ) : MeasurableSet {p : PolarPoint | InDisk R p} :=
  (measurableSet_Ici.preimage measurable_polarPoint_r).inter
    ((measurableSet_Iic.preimage measurable_polarPoint_r).inter
      ((measurableSet_Ici.preimage measurable_polarPoint_φ).inter
        (measurableSet_Iic.preimage measurable_polarPoint_φ)))

lemma measurable_hypDist {X : Type*} [MeasurableSpace X] {f g : X → PolarPoint}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => hypDist (f x) (g x) := by
  simp_rw [hypDist_eq_arcosh]
  have hfr : Measurable fun x => (f x).r := measurable_polarPoint_r.comp hf
  have hgr : Measurable fun x => (g x).r := measurable_polarPoint_r.comp hg
  have hfφ : Measurable fun x => (f x).φ := measurable_polarPoint_φ.comp hf
  have hgφ : Measurable fun x => (g x).φ := measurable_polarPoint_φ.comp hg
  have hcos : Measurable fun x => Real.cos (angularDist (f x).φ (g x).φ) :=
    Real.continuous_cos.measurable.comp (measurable_angularDist hfφ hgφ)
  have harg : Measurable fun x =>
      Real.cosh (f x).r * Real.cosh (g x).r -
        Real.sinh (f x).r * Real.sinh (g x).r * Real.cos (angularDist (f x).φ (g x).φ) :=
    ((Real.continuous_cosh.measurable.comp hfr).mul
      (Real.continuous_cosh.measurable.comp hgr)).sub
      (((Real.continuous_sinh.measurable.comp hfr).mul
        (Real.continuous_sinh.measurable.comp hgr)).mul hcos)
  have harcosh : Measurable Real.arcosh := by unfold Real.arcosh; fun_prop
  exact harcosh.comp harg

lemma measurable_maxAngle_right (R : ℝ) : Measurable fun z : ℝ × ℝ => maxAngle R z.1 z.2 := by
  simp_rw [maxAngle_eq_ite]
  refine Measurable.ite (measurableSet_le (measurable_fst.add measurable_snd) measurable_const)
    measurable_const ?_
  have hnum : Measurable fun z : ℝ × ℝ => cosh z.1 * cosh z.2 - cosh R := by fun_prop
  have hden : Measurable fun z : ℝ × ℝ => sinh z.1 * sinh z.2 := by fun_prop
  exact Real.continuous_arccos.measurable.comp (hnum.div hden)

lemma hrgPointMeasure_inDisk_compl_eq_zero {R α : ℝ} (hR : 0 < R) (hα : 0 < α) :
    hrgPointMeasure R α ({p | InDisk R p}ᶜ) = 0 := by
  have := isProbabilityMeasure_hrgPointMeasure hR hα
  have hreal : (hrgPointMeasure R α).real {p | InDisk R p} = 1 := by
    have hd := hrgPointMeasure_real_disk hR hα hR.le le_rfl
    have hset : {p | InDisk R p ∧ p.r ≤ R} = {p | InDisk R p} := by
      ext p; exact ⟨fun h => h.1, fun h => ⟨h, h.2.1⟩⟩
    have hden : cosh (α * R) - 1 ≠ 0 := by linarith [Real.one_lt_cosh.mpr (mul_pos hα hR).ne']
    rw [hset, div_self hden] at hd
    exact hd
  have hc : (hrgPointMeasure R α).real ({p | InDisk R p}ᶜ) = 0 := by
    rw [probReal_compl_eq_one_sub (measurableSet_inDisk R), hreal, sub_self]
  exact (measureReal_eq_zero_iff (μ := hrgPointMeasure R α)).mp hc

lemma hrgMeasure_not_forall_inDisk_eq_zero {R α : ℝ} (hR : 0 < R) (hα : 0 < α) (n : ℕ) :
    (Measure.pi fun _ : Fin n => hrgPointMeasure R α) {ω | ¬ ∀ i : Fin n, InDisk R (ω i)} = 0 := by
  have := isProbabilityMeasure_hrgPointMeasure hR hα
  have hsub : {ω : Fin n → PolarPoint | ¬ ∀ i : Fin n, InDisk R (ω i)} ⊆
      ⋃ i : Fin n, Function.eval i ⁻¹' ({p | InDisk R p}ᶜ) := by
    intro ω hω
    push Not at hω
    obtain ⟨i, hi⟩ := hω
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  refine measure_mono_null hsub (measure_iUnion_null fun i => ?_)
  rw [(measurePreserving_eval (fun _ : Fin n => hrgPointMeasure R α) i).measure_preimage
    (measurableSet_inDisk R).compl.nullMeasurableSet]
  exact hrgPointMeasure_inDisk_compl_eq_zero hR hα

/-- Product-measure probability of missing a measurable region `A` across `m` i.i.d. points. -/
lemma measureReal_pi_forall_notMem_le_exp {μ : Measure PolarPoint} [IsProbabilityMeasure μ]
    (m : ℕ) {A : Set PolarPoint} (hA : MeasurableSet A) :
    (Measure.pi fun _ : Fin m => μ).real {ω | ∀ j : Fin m, ω j ∉ A} ≤
      Real.exp (-(m : ℝ) * μ.real A) := by
  have hset : {ω : Fin m → PolarPoint | ∀ j : Fin m, ω j ∉ A} =
      Set.univ.pi fun _ : Fin m => Aᶜ := by ext ω; simp
  rw [Measure.real, hset, Measure.pi_pi, ENNReal.toReal_prod]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  change (μ.real Aᶜ) ^ m ≤ Real.exp (-(m : ℝ) * μ.real A)
  rw [probReal_compl_eq_one_sub hA]
  have h1 : 1 - μ.real A ≤ Real.exp (-μ.real A) := by linarith [Real.add_one_le_exp (-μ.real A)]
  have h0 : 0 ≤ 1 - μ.real A := sub_nonneg.mpr measureReal_le_one
  calc (1 - μ.real A) ^ m ≤ Real.exp (-μ.real A) ^ m := pow_le_pow_left₀ h0 h1 m
    _ = Real.exp (-(m : ℝ) * μ.real A) := by rw [← Real.exp_nat_mul]; congr 1; ring

/-- Conditioning on one coordinate `i : Fin (m + 1)` in an i.i.d. `hrgPointMeasure R α` product. -/
lemma measureReal_pi_cond_one_le {R α : ℝ} (hR : 0 < R) (hα : 0 < α) {m : ℕ}
    (i : Fin (m + 1)) {F : PolarPoint → (Fin m → PolarPoint) → Prop}
    (hF : MeasurableSet {z : PolarPoint × (Fin m → PolarPoint) | F z.1 z.2})
    {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ u : PolarPoint, InDisk R u →
      (Measure.pi fun _ : Fin m => hrgPointMeasure R α).real {ω' | F u ω'} ≤ B) :
    (Measure.pi fun _ : Fin (m + 1) => hrgPointMeasure R α).real
      {ω | F (ω i) (fun j => ω (i.succAbove j))} ≤ B := by
  let μ := hrgPointMeasure R α
  have := isProbabilityMeasure_hrgPointMeasure hR hα
  let μm : Measure (Fin m → PolarPoint) := Measure.pi fun _ => μ
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => PolarPoint) i
  have hpre : {ω : Fin (m + 1) → PolarPoint | F (ω i) (fun j => ω (i.succAbove j))} =
      e ⁻¹' {z | F z.1 z.2} := by
    ext ω; rfl
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ) i
  have hmeas_eq : (Measure.pi fun _ : Fin (m + 1) => μ) (e ⁻¹' {z | F z.1 z.2}) =
      (μ.prod μm) {z | F z.1 z.2} :=
    hmp.measure_preimage hF.nullMeasurableSet
  have hae : ∀ᵐ u ∂μ, μm {ω' | F u ω'} ≤ ENNReal.ofReal B := by
    have hdisk : ∀ᵐ u ∂μ, InDisk R u :=
      ae_iff.mpr (hrgPointMeasure_inDisk_compl_eq_zero hR hα)
    filter_upwards [hdisk] with u hu
    have hreal := hbound u hu
    rw [← ENNReal.ofReal_toReal (measure_ne_top μm _)]
    exact ENNReal.ofReal_le_ofReal hreal
  have hle : (μ.prod μm) {z | F z.1 z.2} ≤ ENNReal.ofReal B := by
    rw [Measure.prod_apply hF]
    calc ∫⁻ u, μm (Prod.mk u ⁻¹' {z | F z.1 z.2}) ∂μ
        ≤ ∫⁻ _, ENNReal.ofReal B ∂μ := lintegral_mono_ae hae
      _ = ENNReal.ofReal B := by simp
  rw [Measure.real, hpre, hmeas_eq]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hB)

/-- Convert `{j : Fin m | ω j ∈ A}.card` to an indicator sum. -/
lemma card_filter_eq_sum_indicator {m : ℕ} (A : Set PolarPoint) (ω : Fin m → PolarPoint)
    [DecidablePred (· ∈ A)] :
    ((Finset.univ.filter fun j : Fin m => ω j ∈ A).card : ℝ) =
      ∑ j : Fin m, A.indicator (fun _ => (1 : ℝ)) (ω j) := by
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : ω j ∈ A <;> simp [h]

lemma iIndepFun_indicator_pi {μ : Measure PolarPoint} [IsProbabilityMeasure μ]
    (m : ℕ) {A : Set PolarPoint} (hA : MeasurableSet A) :
    iIndepFun (fun (j : Fin m) (ω : Fin m → PolarPoint) => A.indicator (fun _ => (1 : ℝ)) (ω j))
      (Measure.pi fun _ : Fin m => μ) :=
  ProbabilityTheory.iIndepFun_pi fun _ => (measurable_const.indicator hA).aemeasurable

lemma sum_integral_indicator_pi {μ : Measure PolarPoint} [IsProbabilityMeasure μ]
    (m : ℕ) {A : Set PolarPoint} (hA : MeasurableSet A) :
    ∑ j : Fin m, ∫ ω, A.indicator (fun _ => (1 : ℝ)) (ω j) ∂(Measure.pi fun _ : Fin m => μ) =
      (m : ℝ) * μ.real A := by
  have heach : ∀ j : Fin m,
      ∫ ω, A.indicator (fun _ => (1 : ℝ)) (ω j) ∂(Measure.pi fun _ : Fin m => μ) = μ.real A := by
    intro j
    have hmp := measurePreserving_eval (fun _ : Fin m => μ) j
    have hcomp : (fun ω : Fin m → PolarPoint => A.indicator (fun _ => (1 : ℝ)) (ω j)) =
        (Function.eval j ⁻¹' A).indicator fun _ => (1 : ℝ) := rfl
    rw [hcomp, integral_indicator_const _ (hA.preimage (measurable_pi_apply j)),
      smul_eq_mul, mul_one, Measure.real, hmp.measure_preimage hA.nullMeasurableSet,
      ← Measure.real]
  simp [heach]

private lemma aemeasurable_indicator_pi (μ : Measure PolarPoint) (m : ℕ)
    {A : Set PolarPoint} (hA : MeasurableSet A) (j : Fin m) :
    AEMeasurable (fun ω : Fin m → PolarPoint => A.indicator (fun _ => (1 : ℝ)) (ω j))
      (Measure.pi fun _ : Fin m => μ) :=
  ((measurable_const.indicator hA).comp (measurable_pi_apply j)).aemeasurable

private lemma ae_mem_Icc_indicator_pi (μ : Measure PolarPoint) (m : ℕ) (A : Set PolarPoint)
    (j : Fin m) (_ : j ∈ (Finset.univ : Finset (Fin m))) :
    ∀ᵐ ω ∂(Measure.pi fun _ : Fin m => μ),
      A.indicator (fun _ => (1 : ℝ)) (ω j) ∈ Set.Icc (0 : ℝ) 1 :=
  Filter.Eventually.of_forall fun ω => by by_cases h : ω j ∈ A <;> simp [h]

/-- Multiplicative Chernoff `(1 + δ)` upper tail for i.i.d. hit counts (`0 ≤ δ ≤ 1`). -/
lemma measureReal_pi_card_ge_one_add_le_exp {μ : Measure PolarPoint}
    [IsProbabilityMeasure μ] (m : ℕ) {A : Set PolarPoint} (hA : MeasurableSet A)
    [DecidablePred (· ∈ A)] {M δ : ℝ} (hM : (m : ℝ) * μ.real A ≤ M) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (Measure.pi fun _ : Fin m => μ).real
      {ω | (1 + δ) * M ≤ ((Finset.univ.filter fun j : Fin m => ω j ∈ A).card : ℝ)} ≤
      Real.exp (-(δ ^ 2 * M / 3)) := by
  simp_rw [card_filter_eq_sum_indicator A]
  refine measureReal_sum_ge_one_add_mul_le_exp_of_le_one
    (s := Finset.univ) (iIndepFun_indicator_pi m hA)
    (aemeasurable_indicator_pi μ m hA) (ae_mem_Icc_indicator_pi μ m A)
    ?_ hδ hδ1
  rwa [sum_integral_indicator_pi m hA]

/-- Linear multiplicative Chernoff `c' * M` upper tail for i.i.d. hit counts. -/
lemma measureReal_pi_card_ge_mul_le_exp {μ : Measure PolarPoint}
    [IsProbabilityMeasure μ] (m : ℕ) {A : Set PolarPoint} (hA : MeasurableSet A)
    [DecidablePred (· ∈ A)] {M c' : ℝ} (hM : (m : ℝ) * μ.real A ≤ M) :
    (Measure.pi fun _ : Fin m => μ).real
      {ω | c' * M ≤ ((Finset.univ.filter fun j : Fin m => ω j ∈ A).card : ℝ)} ≤
      Real.exp (-((c' - (Real.exp 1 - 1)) * M)) := by
  simp_rw [card_filter_eq_sum_indicator A]
  refine measureReal_sum_ge_mul_le_exp
    (s := Finset.univ) (iIndepFun_indicator_pi m hA)
    (aemeasurable_indicator_pi μ m hA) (ae_mem_Icc_indicator_pi μ m A)
    ?_
  rwa [sum_integral_indicator_pi m hA]

/-- Exponential Chernoff lower tail for i.i.d. hit counts with parameter `t > 0`:
`P(count ≤ a) ≤ exp (t * a - (1 - e^{-t}) * M)` when `M ≤ m * μ(A)`. -/
lemma measureReal_pi_card_le_exp_tilt {μ : Measure PolarPoint}
    [IsProbabilityMeasure μ] (m : ℕ) {A : Set PolarPoint} (hA : MeasurableSet A)
    [DecidablePred (· ∈ A)] {M t a : ℝ} (hM : M ≤ (m : ℝ) * μ.real A) (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin m => μ).real
      {ω | ((Finset.univ.filter fun j : Fin m => ω j ∈ A).card : ℝ) ≤ a} ≤
      Real.exp (t * a - (1 - Real.exp (-t)) * M) := by
  simp_rw [card_filter_eq_sum_indicator A]
  refine (measureReal_sum_le_le_exp
    (s := Finset.univ) (iIndepFun_indicator_pi m hA)
    (aemeasurable_indicator_pi μ m hA) (ae_mem_Icc_indicator_pi μ m A)
    (neg_nonpos.mpr ht) a).trans (Real.exp_le_exp.mpr ?_)
  rw [sum_integral_indicator_pi m hA]
  have hneg : Real.exp (-t) - 1 ≤ 0 := sub_nonpos.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have hmul := mul_le_mul_of_nonpos_right hM hneg
  linarith

/-- Multiplicative Chernoff `(1 - δ)` lower tail for i.i.d. hit counts. -/
lemma measureReal_pi_card_le_one_sub_le_exp {μ : Measure PolarPoint}
    [IsProbabilityMeasure μ] (m : ℕ) {A : Set PolarPoint} (hA : MeasurableSet A)
    [DecidablePred (· ∈ A)] {M δ : ℝ} (hM : M ≤ (m : ℝ) * μ.real A) (hδ : 0 ≤ δ) :
    (Measure.pi fun _ : Fin m => μ).real
      {ω | ((Finset.univ.filter fun j : Fin m => ω j ∈ A).card : ℝ) ≤ (1 - δ) * M} ≤
      Real.exp (-(δ ^ 2 * M / 2)) := by
  simp_rw [card_filter_eq_sum_indicator A]
  refine measureReal_sum_le_one_sub_mul_le_exp
    (s := Finset.univ) (iIndepFun_indicator_pi m hA)
    (aemeasurable_indicator_pi μ m hA) (ae_mem_Icc_indicator_pi μ m A)
    ?_ hδ
  rwa [sum_integral_indicator_pi m hA]

/-- Measurability of the fiber count `(u, ω') ↦ |{j | (u, ω' j) ∈ Q}|`. -/
lemma measurable_pair_count {m : ℕ} {Q : Set (PolarPoint × PolarPoint)}
    (hQ : MeasurableSet Q) [DecidablePred (· ∈ Q)] :
    Measurable fun z : PolarPoint × (Fin m → PolarPoint) =>
      ((Finset.univ.filter fun j : Fin m => (z.1, z.2 j) ∈ Q).card : ℝ) := by
  have heq : (fun z : PolarPoint × (Fin m → PolarPoint) =>
      ((Finset.univ.filter fun j : Fin m => (z.1, z.2 j) ∈ Q).card : ℝ)) =
      fun z => ∑ j : Fin m, Q.indicator (fun _ => (1 : ℝ)) (z.1, z.2 j) := by
    ext z
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : (z.1, z.2 j) ∈ Q <;> simp [h]
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun j _ =>
    (measurable_const.indicator hQ).comp
      (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))

/-- Degree of vertex `i` in `hrgGraph R ω` equals the count of `j : Fin m` with
`hypDist (ω i) (ω (i.succAbove j)) ≤ R`. -/
lemma hrgGraph_degree_eq_succAbove_count (R : ℝ) {m : ℕ}
    (ω : Fin (m + 1) → PolarPoint) (i : Fin (m + 1))
    [DecidableRel (hrgGraph R ω).Adj] [∀ j, Decidable (hypDist (ω i) (ω (i.succAbove j)) ≤ R)] :
    (hrgGraph R ω).degree i =
      (Finset.univ.filter fun j : Fin m => hypDist (ω i) (ω (i.succAbove j)) ≤ R).card := by
  rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
  refine Finset.card_bij (fun v hv =>
      ((Fin.exists_succAbove_eq (Finset.mem_filter.mp hv).2.1.symm).choose)) ?_ ?_ ?_
  · intro v hv
    have hadj := (Finset.mem_filter.mp hv).2
    have hspec := (Fin.exists_succAbove_eq hadj.1.symm).choose_spec
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hspec]; exact hadj.2⟩
  · intro v₁ hv₁ v₂ hv₂ heq
    have h1 := (Fin.exists_succAbove_eq (Finset.mem_filter.mp hv₁).2.1.symm).choose_spec
    have h2 := (Fin.exists_succAbove_eq (Finset.mem_filter.mp hv₂).2.1.symm).choose_spec
    rw [← h1, ← h2, heq]
  · intro j hj
    have hdist := (Finset.mem_filter.mp hj).2
    refine ⟨i.succAbove j, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Fin.succAbove_ne i j).symm, hdist⟩, ?_⟩
    exact Fin.succAbove_right_injective
      (Fin.exists_succAbove_eq (Fin.succAbove_ne i j)).choose_spec

/-- Union-bound helper for `Measure.real` over `Fin n`. -/
lemma measureReal_exists_fin_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {E : Fin n → Ω → Prop} {b : ℝ}
    (hb : ∀ i : Fin n, P.real {ω | E i ω} ≤ b) :
    P.real {ω | ∃ i : Fin n, E i ω} ≤ (n : ℝ) * b := by
  have hset : {ω | ∃ i : Fin n, E i ω} = ⋃ i : Fin n, {ω | E i ω} := by ext ω; simp
  rw [hset]
  calc P.real (⋃ i : Fin n, {ω | E i ω})
      ≤ ∑ i : Fin n, P.real {ω | E i ω} := measureReal_iUnion_fintype_le fun i => {ω | E i ω}
    _ ≤ ∑ _ : Fin n, b := Finset.sum_le_sum fun i _ => hb i
    _ = (n : ℝ) * b := by simp

/-! ### Section 3.1: High-Probability Domination Near the Center -/

/-- Any two points of radius at most `R / 2` have hyperbolic distance at most `R`. -/
lemma hypDist_le_of_radius_le_half {R : ℝ} (hR : 0 < R) {u p : PolarPoint}
    (hu0 : 0 ≤ u.r) (hu : u.r ≤ R / 2) (hp0 : 0 ≤ p.r) (hp : p.r ≤ R / 2) :
    hypDist u p ≤ R := by
  rw [hypDist_le_iff_angularDist_le_maxAngle hR ⟨hu0, by linarith⟩ ⟨hp0, by linarith⟩]
  have hsum : u.r + p.r ≤ R := by linarith
  rw [maxAngle_of_add_le hsum]
  exact angularDist_le_pi _ _

/-- Upper bound on the shallow part `D(u) ∩ {p | p.r ≤ r₁}` of `domArea R u`
for `R / 2 ≤ u.r ≤ r₁ ≤ R`. -/
lemma domArea_shallow_measure_le {R α r₁ : ℝ} (hR8 : 8 ≤ R) (hα_lo : 1 / 2 < α)
    {u : PolarPoint} (hu : InDisk R u) (hur : R / 2 ≤ u.r) (hr₁_lo : u.r ≤ r₁) (hr₁_hi : r₁ ≤ R) :
    (hrgPointMeasure R α).real (domArea R u ∩ {p | p.r ≤ r₁}) ≤
      (8 / Real.pi) * Real.exp (-u.r / 2) * Real.exp (-α * (R - r₁)) := by
  have hR_pos : 0 < R := by linarith
  have hα_pos : 0 < α := by linarith
  have hu_pos : 0 < u.r := by linarith
  have := isProbabilityMeasure_hrgPointMeasure hR_pos hα_pos
  have hmax_le : maxAngle R u.r R ≤ 4 * Real.exp (-u.r / 2) := by
    have hbd := maxAngle_boundary_asymptotic (by linarith) (by linarith) hu.2.1
    have h3 : Real.exp (-3 * u.r / 2) ≤ (1 / 3 : ℝ) * Real.exp (-u.r / 2) := by
      have : Real.exp (-3 * u.r / 2) = Real.exp (-u.r) * Real.exp (-u.r / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [this]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      calc Real.exp (-u.r) ≤ Real.exp (-4) := Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp 4)⁻¹ := Real.exp_neg 4
        _ ≤ 1 / 3 := (inv_le_comm₀ (Real.exp_pos 4) (by norm_num)).mpr
            (by norm_num; linarith [Real.add_one_le_exp (4 : ℝ)])
    have := (abs_le.mp hbd).2
    linarith
  let g : ℝ → ℝ := fun r => if r ≤ r₁ then min Real.pi (4 * Real.exp (-u.r / 2)) else 0
  have hg_meas : Measurable g :=
    Measurable.ite measurableSet_Iic measurable_const measurable_const
  have hg_bounds : ∀ r ∈ Set.Icc u.r R, 0 ≤ g r ∧ g r ≤ Real.pi := by
    intro r _
    dsimp only [g]
    split_ifs
    · exact ⟨le_min Real.pi_pos.le (by positivity), min_le_left _ _⟩
    · exact ⟨le_rfl, Real.pi_pos.le⟩
  have hsub : domArea R u ∩ {p | p.r ≤ r₁} ⊆
      {p | InDisk R p ∧ u.r ≤ p.r ∧ angularDist u.φ p.φ ≤ g p.r} := by
    intro p ⟨hpD, hpr₁⟩
    have hp : InDisk R p := hpD.1
    obtain ⟨hle, hang⟩ := (mem_domArea_iff hR_pos hu hu_pos hp).mp hpD
    refine ⟨hp, hle, ?_⟩
    change angularDist u.φ p.φ ≤ if p.r ≤ r₁ then min Real.pi (4 * Real.exp (-u.r / 2)) else 0
    rw [ite_eq_left (show p.r ≤ r₁ from hpr₁)]
    have hnn_p : 0 ≤ maxAngle R p.r R := maxAngle_nonneg R p.r R
    exact le_min (angularDist_le_pi _ _) (by linarith)
  refine (measureReal_mono hsub).trans ?_
  rw [hrgPointMeasure_real_radial_angle hR_pos hα_pos hu.1 hu.2.1 u.φ hg_meas hg_bounds]
  have he_aR_le : Real.exp (-α * R) ≤ 1 / 4 := by
    have : Real.exp (-α * R) ≤ Real.exp (-4) := Real.exp_le_exp.mpr (by nlinarith)
    rw [Real.exp_neg] at this
    exact this.trans (by
      rw [inv_le_comm₀ (Real.exp_pos 4) (by norm_num)]
      norm_num; linarith [Real.add_one_le_exp (4 : ℝ)])
  have hinv_le2 : 1 / (1 - Real.exp (-α * R)) ^ 2 ≤ 2 := by
    have hpos : 0 < (1 - Real.exp (-α * R)) ^ 2 := sq_pos_of_pos (by linarith)
    rw [div_le_iff₀ hpos]
    nlinarith [sq_nonneg (Real.exp (-α * R)), Real.exp_pos (-α * R)]
  let H : ℝ → ℝ := Set.indicator (Set.Icc u.r r₁)
    fun r => 4 * Real.exp (-u.r / 2) * ((α / Real.pi) * Real.exp (-α * (R - r)))
  have hcont_f : Continuous (hrgDensity R α) := continuous_hrgDensity R α
  have hint_lhs : IntegrableOn (fun r => g r * hrgDensity R α r) (Set.Icc u.r R) volume := by
    refine Integrable.mono' (g := fun r => Real.pi * hrgDensity R α r)
      ((continuous_const.mul hcont_f).continuousOn.integrableOn_Icc)
      ((hg_meas.mul hcont_f.measurable).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    have hfn : 0 ≤ hrgDensity R α r := by
      rw [hrgDensity_eq_div]
      have hden : 0 < cosh (α * R) - 1 := by
        linarith [Real.one_lt_cosh.mpr (mul_pos hα_pos hR_pos).ne']
      exact mul_nonneg (by positivity)
        (div_nonneg (mul_nonneg hα_pos.le (sinh_nonneg_iff.mpr (by nlinarith [hr.1]))) hden.le)
    rw [Real.norm_of_nonneg (mul_nonneg (hg_bounds r hr).1 hfn)]
    exact mul_le_mul_of_nonneg_right (hg_bounds r hr).2 hfn
  have hcont_H0 : Continuous fun r =>
      4 * Real.exp (-u.r / 2) * ((α / Real.pi) * Real.exp (-α * (R - r))) := by fun_prop
  have hint_H : IntegrableOn H (Set.Icc u.r R) volume :=
    (hcont_H0.continuousOn.integrableOn_Icc (a := u.r) (b := R)).indicator measurableSet_Icc
  have hpt : ∀ r ∈ Set.Icc u.r R, g r * hrgDensity R α r ≤ H r := by
    intro r hr
    have hfn : 0 ≤ hrgDensity R α r := by
      rw [hrgDensity_eq_div]
      have hden : 0 < cosh (α * R) - 1 := by
        linarith [Real.one_lt_cosh.mpr (mul_pos hα_pos hR_pos).ne']
      exact mul_nonneg (by positivity)
        (div_nonneg (mul_nonneg hα_pos.le (sinh_nonneg_iff.mpr (by nlinarith [hr.1]))) hden.le)
    by_cases hle : r ≤ r₁
    · have hmem : r ∈ Set.Icc u.r r₁ := ⟨hr.1, hle⟩
      simp only [g, H, hle, ↓reduceIte, Set.indicator_of_mem hmem]
      have hf_le : hrgDensity R α r ≤ (α / Real.pi) * Real.exp (-α * (R - r)) := by
        have hd := hrgDensity_le hR_pos hα_pos (r := r)
        have hstep := mul_le_mul_of_nonneg_left hinv_le2
          (show 0 ≤ (α / (2 * Real.pi)) * Real.exp (-α * (R - r)) by positivity)
        refine hd.trans ?_
        calc (α / (2 * Real.pi)) * Real.exp (-α * (R - r)) / (1 - Real.exp (-α * R)) ^ 2
            = (α / (2 * Real.pi)) * Real.exp (-α * (R - r)) *
                (1 / (1 - Real.exp (-α * R)) ^ 2) := by ring
          _ ≤ (α / (2 * Real.pi)) * Real.exp (-α * (R - r)) * 2 := hstep
          _ = (α / Real.pi) * Real.exp (-α * (R - r)) := by ring
      exact mul_le_mul (min_le_right _ _) hf_le hfn (by positivity)
    · have hnot : r ∉ Set.Icc u.r r₁ := fun h => hle h.2
      simp only [g, H, hle, ↓reduceIte, zero_mul, Set.indicator_of_notMem hnot, le_refl]
  refine (mul_le_mul_of_nonneg_left
    (setIntegral_mono_on hint_lhs hint_H measurableSet_Icc hpt) (by norm_num)).trans ?_
  have hrestrict : ∫ r in Set.Icc u.r R, H r =
      ∫ r in Set.Icc u.r r₁,
        4 * Real.exp (-u.r / 2) * ((α / Real.pi) * Real.exp (-α * (R - r))) := by
    dsimp only [H]
    rw [integral_indicator measurableSet_Icc,
      Measure.restrict_restrict measurableSet_Icc,
      Set.inter_eq_left.mpr (Set.Icc_subset_Icc_right hr₁_hi)]
  rw [hrestrict, integral_const_mul, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hr₁_lo]
  have hd : ∀ t ∈ Set.uIcc u.r r₁,
      HasDerivAt (fun s => (1 / Real.pi) * Real.exp (-α * (R - s)))
        ((α / Real.pi) * Real.exp (-α * (R - t))) t := by
    intro t _
    have h1 : HasDerivAt (fun s => Real.exp (-α * (R - s))) (α * Real.exp (-α * (R - t))) t := by
      convert (Real.hasDerivAt_exp _).comp t
        (((hasDerivAt_id t).const_sub R).const_mul (-α)) using 1
      · rfl
      · dsimp only [id]; ring
    convert h1.const_mul (1 / Real.pi) using 1; ring
  have hc : Continuous fun s => (α / Real.pi) * Real.exp (-α * (R - s)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  have hnn : 0 ≤ (1 / Real.pi) * Real.exp (-α * (R - u.r)) := by positivity
  have hsub_le : (1 / Real.pi) * Real.exp (-α * (R - r₁)) -
      (1 / Real.pi) * Real.exp (-α * (R - u.r)) ≤
      (1 / Real.pi) * Real.exp (-α * (R - r₁)) := by linarith
  have hmul := mul_le_mul_of_nonneg_left hsub_le
    (show 0 ≤ 2 * (4 * Real.exp (-u.r / 2)) by positivity)
  have hrew : 2 * (4 * Real.exp (-u.r / 2)) * ((1 / Real.pi) * Real.exp (-α * (R - r₁))) =
      (8 / Real.pi) * Real.exp (-u.r / 2) * Real.exp (-α * (R - r₁)) := by ring
  linarith

/-- Asymptotic growth helper: `(log n)^a / n^b → 0` for `b > 0` (applied to compare `log log n`
and `log n` with `R = hrgRadius kbar n`). -/
lemma eventually_innerDiskCutoff_bounds {α kbar c : ℝ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (hκ : 0 < kbar) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop,
      let R := hrgRadius kbar n
      let ρ := innerDiskCutoff kbar c n
      let r₁ := R - Real.log (Real.log ((n : ℝ) ^ c))
      2 ≤ n ∧ 8 ≤ R ∧ 1 < Real.log ((n : ℝ) ^ c) ∧
        R / 2 ≤ ρ ∧ ρ ≤ r₁ ∧ r₁ ≤ R ∧
        Real.exp (-ρ / 2) = (Real.pi * kbar / (8 * (n : ℝ))) * (c * Real.log (n : ℝ)) ∧
        Real.exp (-r₁ / 2) = (Real.pi * kbar / (8 * (n : ℝ))) * √(c * Real.log (n : ℝ)) := by
  have hR_tend := tendsto_hrgRadius_atTop hκ
  have hlog_tend : Tendsto (fun n : ℕ => c * Real.log (n : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop hc (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hll_tend : Tendsto (fun n : ℕ => Real.log (c * Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_tend
  -- `2 * log (c * log n) ≤ R / 2` eventually since `c * log n ≤ √(8 n / (π kbar))` eventually.
  have hsub_small : ∀ᶠ n : ℕ in atTop,
      2 * Real.log (c * Real.log (n : ℝ)) ≤ hrgRadius kbar n / 2 := by
    have hlo := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)
    have hlim : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ)) atTop (nhds 0) :=
      hlo.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    have hbound : 0 < √(8 / (Real.pi * kbar)) / c := by positivity
    filter_upwards [hlim.eventually (gt_mem_nhds hbound), hlog_tend.eventually_gt_atTop 1,
      eventually_ge_atTop 2] with n hlt hgt1 hn2
    have hn_pos : (0 : ℝ) < n := by positivity
    have hsq : c * Real.log (n : ℝ) ≤ √(8 * (n : ℝ) / (Real.pi * kbar)) := by
      rw [div_lt_iff₀ (Real.rpow_pos_of_pos hn_pos _)] at hlt
      have h1 : c * Real.log (n : ℝ) ≤ √(8 / (Real.pi * kbar)) * (n : ℝ) ^ (1 / 2 : ℝ) := by
        have hm := mul_lt_mul_of_pos_left hlt hc
        have hcc : c * (√(8 / (Real.pi * kbar)) / c * (n : ℝ) ^ (1 / 2 : ℝ)) =
            √(8 / (Real.pi * kbar)) * (n : ℝ) ^ (1 / 2 : ℝ) := by field_simp [hc.ne']
        linarith
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by positivity)] at h1
      convert h1 using 2; ring
    have hlog_le := Real.log_le_log (by linarith) hsq
    rw [Real.log_sqrt (by positivity)] at hlog_le
    simp_rw [hrgRadius_eq_two_mul_log]
    linarith
  filter_upwards [eventually_ge_atTop 2, hR_tend.eventually_ge_atTop 8,
    hlog_tend.eventually_gt_atTop (Real.exp 1), hsub_small] with n hn2 hR8 hgt_e hsub
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_pow : Real.log ((n : ℝ) ^ c) = c * Real.log (n : ℝ) := Real.log_rpow hn_pos c
  have h1_lt_ll : 1 < Real.log ((n : ℝ) ^ c) := by
    rw [hlog_pow]; linarith [Real.add_one_le_exp (1 : ℝ)]
  have hll_pos : 0 < Real.log (Real.log ((n : ℝ) ^ c)) := Real.log_pos h1_lt_ll
  intro R ρ r₁
  refine ⟨hn2, hR8, h1_lt_ll, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [ρ, innerDiskCutoff]; rw [hlog_pow]; linarith
  · dsimp only [ρ, innerDiskCutoff, r₁]; linarith
  · dsimp only [r₁]; linarith
  · dsimp only [ρ, innerDiskCutoff]
    rw [show -(R - 2 * Real.log (Real.log ((n : ℝ) ^ c))) / 2 =
        -R / 2 + Real.log (Real.log ((n : ℝ) ^ c)) by ring,
      Real.exp_add, exp_neg_hrgRadius_div_two hκ (by omega),
      Real.exp_log (by linarith), hlog_pow]
  · dsimp only [r₁]
    have hclog_pos : 0 < c * Real.log (n : ℝ) := by rw [← hlog_pow]; linarith
    rw [show -(R - Real.log (Real.log ((n : ℝ) ^ c))) / 2 =
        -R / 2 + Real.log (√(c * Real.log (n : ℝ))) by
          rw [hlog_pow, Real.log_sqrt hclog_pos.le]; ring,
      Real.exp_add, exp_neg_hrgRadius_div_two hκ (by omega),
      Real.exp_log (Real.sqrt_pos.mpr hclog_pos)]

end Papers.arxiv_1904_12503

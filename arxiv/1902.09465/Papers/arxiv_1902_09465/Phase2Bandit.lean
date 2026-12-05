module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel LeJeune, Richard G. Baraniuk,
   Reinhard Heckel, "Adaptive Estimation for Approximate k-Nearest-Neighbor Computations",
   arXiv:1902.09465, https://arxiv.org/abs/1902.09465. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1902_09465.BanditKL
public import Papers.arxiv_1902_09465.BinaryKLBounds
public import Papers.arxiv_1902_09465.LowerBound

import Mathlib.Data.Nat.Log
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Independence.InfinitePi

/-!
# Infinite-Product Hoeffding/Chernoff Tools and Universal Doubling-Batch Bandit Algorithm

This module provides infinite-product concentration inequalities, sorting measurability, and a
universal deterministic doubling-batch Hoeffding bandit algorithm (`phase2HoeffdingAlg`) used both
to inhabit `IsValidBinaryHalfApproxKNNAlg` non-vacuously and as the universal fallback phase of the
Theorem 2 counterexample in `Papers.arxiv_1902_09465.Counterexample`.

All results are proved under standard Lean axioms.

## Main definitions

* `Papers.arxiv_1902_09465.phase2HoeffdingAlg`: generic doubling-batch Hoeffding bandit
  algorithm achieving `(h, δ)`-correctness across all finite-dimensional `{-1/2, 1/2}^m` datasets
  with unique `k`-nearest neighbors.

## Main results

* `Papers.arxiv_1902_09465.block_mean_ge_le`, `Papers.arxiv_1902_09465.block_mean_le_le`:
  Hoeffding tail bounds for fixed blocks of Bernoulli arm pulls on an infinite product tape.
* `Papers.arxiv_1902_09465.chernoff_disjoint_block_indicators`: exponential Chernoff tail bound
  for independent `{0, 1}` indicators of pairwise disjoint coordinate blocks.
* `Papers.arxiv_1902_09465.phase2HoeffdingAlg_valid`: universal `(h, δ)`-correctness of
  `phase2HoeffdingAlg`.
-/

public section

namespace Papers.arxiv_1902_09465

open Finset MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal NNReal

/-! ### 1. Infinite-Product Block Hoeffding, Disjoint-Block Chernoff, and Sorting Measurability -/

/-- Elementary integer-division characterization from bracket bounds. -/
theorem nat_div_eq_of_bounds {a b q : ℕ} (hb : 0 < b) (hlo : q * b ≤ a)
    (hhi : a < (q + 1) * b) : a / b = q :=
  le_antisymm (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hb).mpr hhi))
    ((Nat.le_div_iff_mul_le hb).mpr hlo)

/-- `bernoulliMeasure p` is supported on `[0, 1]` for every `p : ℝ`. -/
private theorem bernoulliMeasure_ae_mem_Icc (p : ℝ) :
    ∀ᵐ y ∂(bernoulliMeasure p), y ∈ Set.Icc (0 : ℝ) 1 := by
  rw [ae_iff]
  change bernoulliMeasure p (Set.Icc (0 : ℝ) 1)ᶜ = 0
  rw [bernoulliMeasure_apply p measurableSet_Icc.compl]
  simp

/-- Centered coordinate `ω t - d (sched t)` is `(1 / 4)`-subgaussian under the infinite product
measure of Bernoulli arm distributions. -/
private theorem hasSubgaussianMGF_eval_bernoulli {n : ℕ} (sched : ℕ → Fin n)
    {d : Fin n → ℝ} (hd : ∀ i, d i ∈ Set.Icc (0 : ℝ) 1) (t : ℕ) :
    let ν := fun i ↦ bernoulliMeasure (d i)
    let _ : ∀ i, IsProbabilityMeasure (ν i) := fun i ↦ isProbabilityMeasure_bernoulliMeasure (hd i)
    HasSubgaussianMGF (fun ω : ℕ → ℝ ↦ ω t - d (sched t)) ((1 : ℝ≥0) / 4)
      (Measure.infinitePi fun s : ℕ ↦ ν (sched s)) := by
  intro ν hprob
  set μ := Measure.infinitePi fun s : ℕ ↦ ν (sched s)
  have hmap : μ.map (fun ω : ℕ → ℝ ↦ ω t) = bernoulliMeasure (d (sched t)) :=
    Measure.infinitePi_map_eval (μ := fun s : ℕ ↦ ν (sched s)) t
  have hae : ∀ᵐ ω ∂μ, ω t ∈ Set.Icc (0 : ℝ) 1 :=
    (ae_map_iff (measurable_pi_apply t).aemeasurable measurableSet_Icc).mp
      (hmap.symm ▸ bernoulliMeasure_ae_mem_Icc (d (sched t)))
  have hint : ∫ ω, ω t ∂μ = d (sched t) := by
    have h := bernoulliMeasure_integral_id (hd (sched t))
    rw [← hmap] at h
    exact (integral_map (φ := fun ω : ℕ → ℝ ↦ ω t) (f := fun y : ℝ ↦ y)
      (measurable_pi_apply t).aemeasurable aestronglyMeasurable_id).symm.trans h
  have hsg := hasSubgaussianMGF_of_mem_Icc (μ := μ) (X := fun ω : ℕ → ℝ ↦ ω t)
    (measurable_pi_apply t).aemeasurable hae
  have hc : ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) = (1 : ℝ≥0) / 4 := by
    ext; norm_num
  rw [hint, hc] at hsg
  exact hsg

/-- Upper Hoeffding tail bound on a block `I` of independent pulls of arm `i`. -/
theorem block_mean_ge_le {n : ℕ} (sched : ℕ → Fin n)
    {d : Fin n → ℝ} (hd : ∀ j, d j ∈ Set.Icc (0 : ℝ) 1)
    {I : Finset ℕ} (hI_pos : 0 < I.card) {i : Fin n} (hsched : ∀ t ∈ I, sched t = i)
    {ε : ℝ} (hε : 0 ≤ ε) :
    let ν := fun j ↦ bernoulliMeasure (d j)
    let _ : ∀ j, IsProbabilityMeasure (ν j) := fun j ↦ isProbabilityMeasure_bernoulliMeasure (hd j)
    (Measure.infinitePi fun s : ℕ ↦ ν (sched s))
      {ω : ℕ → ℝ | d i + ε ≤ (∑ t ∈ I, ω t) / (I.card : ℝ)} ≤
      ENNReal.ofReal (Real.exp (-2 * (I.card : ℝ) * ε ^ 2)) := by
  intro ν hprob
  set μ := Measure.infinitePi fun s : ℕ ↦ ν (sched s)
  have hI_R : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr hI_pos
  have hind : iIndepFun (fun (t : ℕ) (ω : ℕ → ℝ) ↦ ω t - d (sched t)) μ :=
    (TauCeti.Probability.iIndepFun_eval_infinitePi (fun s : ℕ ↦ ν (sched s))).comp
      (fun t x ↦ x - d (sched t)) (fun _ ↦ measurable_id.sub measurable_const)
  have hsub : ∀ t ∈ I, HasSubgaussianMGF (fun ω : ℕ → ℝ ↦ ω t - d (sched t)) ((1 : ℝ≥0) / 4) μ :=
    fun t _ ↦ hasSubgaussianMGF_eval_bernoulli sched hd t
  have htail := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind hsub
    (mul_nonneg hI_R.le hε)
  have hset : {ω : ℕ → ℝ | d i + ε ≤ (∑ t ∈ I, ω t) / (I.card : ℝ)} =
      {ω : ℕ → ℝ | (I.card : ℝ) * ε ≤ ∑ t ∈ I, (ω t - d (sched t))} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    have hsum : ∑ t ∈ I, (ω t - d (sched t)) = (∑ t ∈ I, ω t) - (I.card : ℝ) * d i := by
      calc ∑ t ∈ I, (ω t - d (sched t))
          = ∑ t ∈ I, (ω t - d i) := Finset.sum_congr rfl fun t ht ↦ by rw [hsched t ht]
        _ = (∑ t ∈ I, ω t) - ∑ _t ∈ I, d i := Finset.sum_sub_distrib _ _
        _ = (∑ t ∈ I, ω t) - (I.card : ℝ) * d i := by simp
    rw [hsum, le_div_iff₀ hI_R]
    constructor <;> intro h <;> linarith
  have hexp : -(((I.card : ℝ) * ε) ^ 2) / (2 * (∑ _t ∈ I, ((1 : ℝ≥0) / 4) : ℝ≥0)) =
      -2 * (I.card : ℝ) * ε ^ 2 := by
    simp only [Finset.sum_const, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast,
      NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    field_simp [hI_R.ne']
    ring
  rw [hset, ← ENNReal.ofReal_toReal (measure_ne_top μ _)]
  refine ENNReal.ofReal_le_ofReal ?_
  change μ.real {ω : ℕ → ℝ | (I.card : ℝ) * ε ≤ ∑ t ∈ I, (ω t - d (sched t))} ≤ _
  rw [← hexp]
  exact htail

/-- Lower Hoeffding tail bound on a block `I` of independent pulls of arm `i`. -/
theorem block_mean_le_le {n : ℕ} (sched : ℕ → Fin n)
    {d : Fin n → ℝ} (hd : ∀ j, d j ∈ Set.Icc (0 : ℝ) 1)
    {I : Finset ℕ} (hI_pos : 0 < I.card) {i : Fin n} (hsched : ∀ t ∈ I, sched t = i)
    {ε : ℝ} (hε : 0 ≤ ε) :
    let ν := fun j ↦ bernoulliMeasure (d j)
    let _ : ∀ j, IsProbabilityMeasure (ν j) := fun j ↦ isProbabilityMeasure_bernoulliMeasure (hd j)
    (Measure.infinitePi fun s : ℕ ↦ ν (sched s))
      {ω : ℕ → ℝ | (∑ t ∈ I, ω t) / (I.card : ℝ) ≤ d i - ε} ≤
      ENNReal.ofReal (Real.exp (-2 * (I.card : ℝ) * ε ^ 2)) := by
  intro ν hprob
  set μ := Measure.infinitePi fun s : ℕ ↦ ν (sched s)
  have hI_R : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr hI_pos
  have hind : iIndepFun (fun (t : ℕ) (ω : ℕ → ℝ) ↦ d (sched t) - ω t) μ :=
    (TauCeti.Probability.iIndepFun_eval_infinitePi (fun s : ℕ ↦ ν (sched s))).comp
      (fun t x ↦ d (sched t) - x) (fun _ ↦ measurable_const.sub measurable_id)
  have hsub : ∀ t ∈ I, HasSubgaussianMGF (fun ω : ℕ → ℝ ↦ d (sched t) - ω t) ((1 : ℝ≥0) / 4) μ := by
    intro t _
    have h := (hasSubgaussianMGF_eval_bernoulli sched hd t).neg
    convert h using 1
    ext ω; dsimp only [Pi.neg_apply]; ring
  have htail := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind hsub
    (mul_nonneg hI_R.le hε)
  have hset : {ω : ℕ → ℝ | (∑ t ∈ I, ω t) / (I.card : ℝ) ≤ d i - ε} =
      {ω : ℕ → ℝ | (I.card : ℝ) * ε ≤ ∑ t ∈ I, (d (sched t) - ω t)} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    have hsum : ∑ t ∈ I, (d (sched t) - ω t) = (I.card : ℝ) * d i - ∑ t ∈ I, ω t := by
      calc ∑ t ∈ I, (d (sched t) - ω t)
          = ∑ t ∈ I, (d i - ω t) := Finset.sum_congr rfl fun t ht ↦ by rw [hsched t ht]
        _ = (∑ _t ∈ I, d i) - ∑ t ∈ I, ω t := Finset.sum_sub_distrib _ _
        _ = (I.card : ℝ) * d i - ∑ t ∈ I, ω t := by simp
    rw [hsum, div_le_iff₀ hI_R]
    constructor <;> intro h <;> linarith
  have hexp : -(((I.card : ℝ) * ε) ^ 2) / (2 * (∑ _t ∈ I, ((1 : ℝ≥0) / 4) : ℝ≥0)) =
      -2 * (I.card : ℝ) * ε ^ 2 := by
    simp only [Finset.sum_const, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast,
      NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    field_simp [hI_R.ne']
    ring
  rw [hset, ← ENNReal.ofReal_toReal (measure_ne_top μ _)]
  refine ENNReal.ofReal_le_ofReal ?_
  change μ.real {ω : ℕ → ℝ | (I.card : ℝ) * ε ≤ ∑ t ∈ I, (d (sched t) - ω t)} ≤ _
  rw [← hexp]
  exact htail

/-- Expectation of a product of bounded measurable functions depending on pairwise disjoint
coordinate sets under `Measure.infinitePi` equals the product of their expectations. -/
private theorem integral_prod_disjoint_blocks {ι : Type*}
    {P : ℕ → Measure ℝ} [∀ s, IsProbabilityMeasure (P s)]
    {S : ι → Set ℕ} (hdisj : Pairwise fun a b ↦ Disjoint (S a) (S b))
    {g : (i : ι) → (S i → ℝ) → ℝ} (hg_meas : ∀ i, Measurable (g i))
    {C : ℝ} (hg_bd : ∀ i x, |g i x| ≤ C) (B : Finset ι) :
    ∫ ω, (∏ i ∈ B, g i ((S i).domRestrict ω)) ∂(Measure.infinitePi P) =
      ∏ i ∈ B, ∫ ω, g i ((S i).domRestrict ω) ∂(Measure.infinitePi P) := by
  classical
  set μ := Measure.infinitePi P
  induction B using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    let T : Set ℕ := ⋃ i ∈ s, S i
    have hST : Disjoint (S a) T := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      exact hdisj (fun h ↦ ha (h ▸ hi))
    let h_prod' : (T → ℝ) → ℝ := fun y ↦
      ∏ i ∈ s, if hi : i ∈ s then
        g i (fun j : S i ↦ y ⟨j.1, Set.subset_biUnion_of_mem hi j.2⟩) else 1
    have hh_eq : (fun ω : ℕ → ℝ ↦ ∏ i ∈ s, g i ((S i).domRestrict ω)) =
        h_prod' ∘ T.domRestrict := by
      funext ω
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [dite_eq_left hi]
      rfl
    have hh_meas : Measurable h_prod' := by
      refine Finset.measurable_prod s fun i hi ↦ ?_
      simp_rw [dite_eq_left hi]
      exact (hg_meas i).comp (Measurable.of_eval fun j : S i ↦
        measurable_pi_apply (⟨j.1, Set.subset_biUnion_of_mem hi j.2⟩ : T))
    have hT_meas : Measurable (T.domRestrict : (ℕ → ℝ) → (T → ℝ)) :=
      Measurable.of_eval fun j : T ↦ measurable_pi_apply j.1
    have hSa_meas : Measurable ((S a).domRestrict : (ℕ → ℝ) → (S a → ℝ)) :=
      Measurable.of_eval fun j : S a ↦ measurable_pi_apply j.1
    have hindep_dom := TauCeti.Probability.indepFun_domRestrict_infinitePi P hST
    have hindep : IndepFun (fun ω ↦ g a ((S a).domRestrict ω))
        (fun ω ↦ ∏ i ∈ s, g i ((S i).domRestrict ω)) μ := by
      rw [hh_eq]
      exact hindep_dom.comp (hg_meas a) hh_meas
    have ha_int : Integrable (fun ω ↦ g a ((S a).domRestrict ω)) μ :=
      Integrable.of_bound ((hg_meas a).comp hSa_meas).aestronglyMeasurable C
        (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hg_bd a _)
    have hs_meas : Measurable (fun ω : ℕ → ℝ ↦ ∏ i ∈ s, g i ((S i).domRestrict ω)) := by
      rw [hh_eq]; exact hh_meas.comp hT_meas
    have hs_int : Integrable (fun ω : ℕ → ℝ ↦ ∏ i ∈ s, g i ((S i).domRestrict ω)) μ := by
      refine Integrable.of_bound hs_meas.aestronglyMeasurable (C ^ s.card) (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, Finset.abs_prod]
      calc ∏ i ∈ s, |g i ((S i).domRestrict ω)|
          ≤ ∏ _i ∈ s, C := Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun i _ ↦ hg_bd i _)
        _ = C ^ s.card := by simp
    rw [hindep.integral_fun_mul_eq_mul_integral ha_int.aestronglyMeasurable
      hs_int.aestronglyMeasurable, ih]

/-- Exponential Chernoff tail bound for a sum of `{0, 1}` indicators of independent events on
pairwise disjoint coordinate blocks under `Measure.infinitePi`. -/
theorem chernoff_disjoint_block_indicators {ι : Type*}
    {P : ℕ → Measure ℝ} [∀ s, IsProbabilityMeasure (P s)]
    {S : ι → Set ℕ} (hdisj : Pairwise fun a b ↦ Disjoint (S a) (S b))
    {A : (i : ι) → Set (S i → ℝ)} (hA : ∀ i, MeasurableSet (A i))
    {t : ℝ} (ht : 0 < t) (B : Finset ι)
    (hp : ∀ i ∈ B,
      Measure.infinitePi P ((S i).domRestrict ⁻¹' A i) ≤ ENNReal.ofReal (Real.exp (-t)))
    {M : ℝ} :
    Measure.infinitePi P
      {ω : ℕ → ℝ | M ≤ ∑ i ∈ B, ((S i).domRestrict ⁻¹' A i).indicator (1 : (ℕ → ℝ) → ℝ) ω} ≤
      ENNReal.ofReal (Real.exp (-t * M) * (2 : ℝ) ^ B.card) := by
  classical
  set μ := Measure.infinitePi P
  let E : ι → Set (ℕ → ℝ) := fun i ↦ (S i).domRestrict ⁻¹' A i
  have hE_meas : ∀ i, MeasurableSet (E i) := fun i ↦
    (Measurable.of_eval fun j : S i ↦ measurable_pi_apply j.1) (hA i)
  let g : (i : ι) → (S i → ℝ) → ℝ := fun i x ↦ Real.exp (t * (A i).indicator 1 x)
  have hg_meas : ∀ i, Measurable (g i) := fun i ↦
    Real.measurable_exp.comp (measurable_const.mul (measurable_const.indicator (hA i)))
  have hg_bd : ∀ i x, |g i x| ≤ Real.exp t := fun i x ↦ by
    dsimp only [g]
    rw [abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr ?_
    by_cases hx : x ∈ A i
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx, ht.le]
  let F : (ℕ → ℝ) → ℝ := fun ω ↦ ∏ i ∈ B, g i ((S i).domRestrict ω)
  have hF_eq : ∀ ω, F ω = Real.exp (t * ∑ i ∈ B, (E i).indicator (1 : (ℕ → ℝ) → ℝ) ω) :=
    fun ω ↦ by
      dsimp only [F, g, E]
      rw [Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases h : (S i).domRestrict ω ∈ A i
      · simp [Set.indicator_of_mem h,
          Set.indicator_of_mem (show ω ∈ (S i).domRestrict ⁻¹' A i from h)]
      · simp [Set.indicator_of_notMem h,
          Set.indicator_of_notMem (show ω ∉ (S i).domRestrict ⁻¹' A i from h)]
  have hF_nonneg : 0 ≤ F := fun ω ↦ by rw [hF_eq]; exact (Real.exp_pos _).le
  have hF_int : Integrable F μ := by
    have hF_m : Measurable F := Finset.measurable_prod B fun i _ ↦
      (hg_meas i).comp (Measurable.of_eval fun j : S i ↦ measurable_pi_apply j.1)
    refine Integrable.of_bound hF_m.aestronglyMeasurable ((Real.exp t) ^ B.card)
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, Finset.abs_prod]
    calc ∏ i ∈ B, |g i ((S i).domRestrict ω)|
        ≤ ∏ _i ∈ B, Real.exp t :=
          Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun i _ ↦ hg_bd i _)
      _ = (Real.exp t) ^ B.card := by simp
  have hmarkov : Real.exp (t * M) * μ.real {ω | Real.exp (t * M) ≤ F ω} ≤ ∫ ω, F ω ∂μ :=
    mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hF_nonneg) hF_int (Real.exp (t * M))
  have hsub : {ω : ℕ → ℝ | M ≤ ∑ i ∈ B, (E i).indicator (1 : (ℕ → ℝ) → ℝ) ω} ⊆
      {ω : ℕ → ℝ | Real.exp (t * M) ≤ F ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [hF_eq]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω ht.le)
  have hsingle : ∀ i ∈ B, ∫ ω, g i ((S i).domRestrict ω) ∂μ ≤ 2 := by
    intro i hi
    have hrew : (fun ω ↦ g i ((S i).domRestrict ω)) =
        fun ω ↦ (1 : ℝ) + (E i).indicator (fun _ ↦ Real.exp t - 1) ω := by
      funext ω
      dsimp only [g, E]
      by_cases h : (S i).domRestrict ω ∈ A i
      · simp [Set.indicator_of_mem h,
          Set.indicator_of_mem (show ω ∈ (S i).domRestrict ⁻¹' A i from h)]
      · simp [Set.indicator_of_notMem h,
          Set.indicator_of_notMem (show ω ∉ (S i).domRestrict ⁻¹' A i from h)]
    rw [hrew, integral_add (integrable_const _) ((integrable_const _).indicator (hE_meas i)),
      integral_const, smul_eq_mul, integral_indicator_const _ (hE_meas i), smul_eq_mul]
    have hprob1 : μ.real Set.univ = 1 := by simp [measureReal_def]
    have hpR : μ.real (E i) ≤ Real.exp (-t) :=
      ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le (hp i hi)
    have hexp_ge1 : 0 ≤ Real.exp t - 1 := by linarith [Real.one_le_exp ht.le]
    rw [hprob1, mul_one]
    have hmul : μ.real (E i) * (Real.exp t - 1) ≤ Real.exp (-t) * Real.exp t := by
      calc μ.real (E i) * (Real.exp t - 1)
          ≤ Real.exp (-t) * (Real.exp t - 1) := mul_le_mul_of_nonneg_right hpR hexp_ge1
        _ ≤ Real.exp (-t) * Real.exp t :=
            mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
    linarith
  have hint_le : ∫ ω, F ω ∂μ ≤ (2 : ℝ) ^ B.card := by
    rw [integral_prod_disjoint_blocks hdisj hg_meas hg_bd B]
    calc ∏ i ∈ B, ∫ ω, g i ((S i).domRestrict ω) ∂μ
        ≤ ∏ _i ∈ B, (2 : ℝ) :=
          Finset.prod_le_prod₀ (fun i _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le) hsingle
      _ = (2 : ℝ) ^ B.card := by simp
  have hreal_le : μ.real {ω | M ≤ ∑ i ∈ B, (E i).indicator (1 : (ℕ → ℝ) → ℝ) ω} ≤
      Real.exp (-t * M) * (2 : ℝ) ^ B.card := by
    have h1 : Real.exp (t * M) * μ.real {ω | M ≤ ∑ i ∈ B, (E i).indicator 1 ω} ≤
        (2 : ℝ) ^ B.card := by
      calc Real.exp (t * M) * μ.real {ω | M ≤ ∑ i ∈ B, (E i).indicator 1 ω}
          ≤ Real.exp (t * M) * μ.real {ω | Real.exp (t * M) ≤ F ω} :=
            mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le
        _ ≤ ∫ ω, F ω ∂μ := hmarkov
        _ ≤ (2 : ℝ) ^ B.card := hint_le
    have hpos := Real.exp_pos (t * M)
    rw [show -t * M = -(t * M) by ring, Real.exp_neg, inv_mul_eq_div, le_div_iff₀' hpos]
    exact h1
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
  exact ENNReal.ofReal_le_ofReal hreal_le

/-- Each fiber `{v : Fin n → ℝ | Tuple.sort v = σ}` is measurable. -/
theorem measurableSet_tupleSort_eq (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    MeasurableSet {v : Fin n → ℝ | Tuple.sort v = σ} := by
  classical
  have heq : {v : Fin n → ℝ | Tuple.sort v = σ} =
      (⋂ a : Fin n, ⋂ b : Fin n,
        if a ≤ b then {v : Fin n → ℝ | v (σ a) ≤ v (σ b)} else Set.univ) ∩
      (⋂ i : Fin n, ⋂ j : Fin n,
        if (i ≤ j ↔ σ⁻¹ i ≤ σ⁻¹ j) then Set.univ
        else {v : Fin n → ℝ | v i ≠ v j}) := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    rw [eq_comm, Tuple.eq_sort_iff, Tuple.isStable_iff]
    constructor
    · rintro ⟨hmono, hstab⟩
      refine ⟨fun a b ↦ ?_, fun i j ↦ ?_⟩
      · split_ifs with hab
        · exact hmono hab
        · trivial
      · split_ifs with hij
        · trivial
        · intro heq; exact hij (hstab heq)
    · rintro ⟨h1, h2⟩
      refine ⟨fun a b hab ↦ ?_, fun i j heq ↦ ?_⟩
      · have := h1 a b; rwa [ite_eq_left hab] at this
      · by_contra hne
        have := h2 i j; rw [ite_eq_right hne] at this
        exact this heq
  rw [heq]
  refine MeasurableSet.inter ?_ ?_
  · refine MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦ ?_
    split_ifs
    · exact measurableSet_le (measurable_pi_apply (σ a)) (measurable_pi_apply (σ b))
    · exact MeasurableSet.univ
  · refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
    split_ifs
    · exact MeasurableSet.univ
    · exact (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).compl

/-- `sortedDist v a` is measurable in `v : Fin n → ℝ`. -/
theorem measurable_sortedDist_apply {n : ℕ} (a : Fin n) :
    Measurable (fun v : Fin n → ℝ ↦ sortedDist v a) := by
  classical
  have hsum : (fun v : Fin n → ℝ ↦ sortedDist v a) =
      fun v ↦ ∑ σ : Equiv.Perm (Fin n),
        ({w : Fin n → ℝ | Tuple.sort w = σ}.indicator (fun w ↦ w (σ a)) v) := by
    funext v
    rw [Finset.sum_eq_single (Tuple.sort v)]
    · rw [Set.indicator_of_mem rfl, sortedDist_apply]
    · intro σ _ hne
      exact Set.indicator_of_notMem (fun h ↦ hne (Eq.symm h)) _
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum]
  refine Finset.measurable_sum Finset.univ fun σ _ ↦ ?_
  exact (measurable_pi_apply (σ a)).indicator (measurableSet_tupleSort_eq n σ)

/-- `finsetToMask (canonicalKNNSet v m)` is measurable in `v : Fin n → ℝ`. -/
theorem measurable_canonicalKNNMask {n : ℕ} (m : ℕ) :
    Measurable (fun v : Fin n → ℝ ↦ finsetToMask (canonicalKNNSet v m)) := by
  classical
  let g : Equiv.Perm (Fin n) → SubsetMask n := fun σ i ↦ decide ((σ.symm i).1 < m)
  have hfg : ∀ v : Fin n → ℝ, finsetToMask (canonicalKNNSet v m) = g (Tuple.sort v) := fun v ↦ by
    funext i
    dsimp only [g]
    rw [Bool.eq_iff_iff, ← mem_maskToFinset_iff, maskToFinset_finsetToMask,
      mem_canonicalKNNSet_iff, decide_eq_true_eq]
  intro S _
  have hunion : (fun v : Fin n → ℝ ↦ finsetToMask (canonicalKNNSet v m)) ⁻¹' S =
      ⋃ σ : Equiv.Perm (Fin n), if g σ ∈ S then {v : Fin n → ℝ | Tuple.sort v = σ} else ∅ := by
    ext v
    simp only [Set.mem_preimage, Set.mem_iUnion, hfg v]
    constructor
    · intro hv
      refine ⟨Tuple.sort v, ?_⟩
      rw [ite_eq_left hv]; rfl
    · rintro ⟨σ, hσ⟩
      split_ifs at hσ with hgS
      · rwa [show Tuple.sort v = σ from hσ]
      · exact False.elim hσ
  rw [hunion]
  refine MeasurableSet.iUnion fun σ ↦ ?_
  split_ifs
  · exact measurableSet_tupleSort_eq n σ
  · exact MeasurableSet.empty

/-- Elementary Basel-series upper bound: `∑' s : ℕ, ENNReal.ofReal (1 / (s + 1)^2) ≤ 2`. -/
theorem tsum_inv_sq_le_two :
    ∑' s : ℕ, ENNReal.ofReal ((1 : ℝ) / ((s + 1 : ℕ) : ℝ) ^ 2) ≤ 2 := by
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun F ↦ ?_
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ s ∈ F, s < N :=
    ⟨F.sup id + 1, fun s hs ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hs)⟩
  have hsub : F ⊆ Finset.range N := fun s hs ↦ Finset.mem_range.mpr (hN s hs)
  refine (Finset.sum_le_sum_of_subset hsub).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
  have hreal : ∑ s ∈ Finset.range N, (1 : ℝ) / ((s + 1 : ℕ) : ℝ) ^ 2 ≤ 2 := by
    cases N with
    | zero => norm_num
    | succ M =>
      have htele : ∀ m : ℕ, ∑ s ∈ Finset.range (m + 1), (1 : ℝ) / ((s + 1 : ℕ) : ℝ) ^ 2 ≤
          2 - 1 / ((m + 1 : ℕ) : ℝ) := by
        intro m
        induction m with
        | zero => norm_num
        | succ r ih =>
          rw [Finset.sum_range_succ]
          have hr1 : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
          have hr2 : (0 : ℝ) < ((r + 2 : ℕ) : ℝ) := by positivity
          have hstep : (1 : ℝ) / ((r + 2 : ℕ) : ℝ) ^ 2 ≤
              1 / ((r + 1 : ℕ) : ℝ) - 1 / ((r + 2 : ℕ) : ℝ) := by
            have hdiff : 1 / ((r + 1 : ℕ) : ℝ) - 1 / ((r + 2 : ℕ) : ℝ) =
                1 / (((r + 1 : ℕ) : ℝ) * ((r + 2 : ℕ) : ℝ)) := by
              push_cast; field_simp [hr1.ne', hr2.ne']; ring
            rw [hdiff, sq]
            refine one_div_le_one_div_of_le (mul_pos hr1 hr2) ?_
            have hle : ((r + 1 : ℕ) : ℝ) ≤ ((r + 2 : ℕ) : ℝ) := by
              exact_mod_cast Nat.le_succ (r + 1)
            exact mul_le_mul_of_nonneg_right hle hr2.le
          linarith
      have h := htele M
      have hpos : (0 : ℝ) ≤ 1 / ((M + 1 : ℕ) : ℝ) := by positivity
      linarith
  exact (ENNReal.ofReal_le_ofReal hreal).trans (by norm_num)

/-! ### 2. Generic Doubling-Batch Hoeffding Phase-2 Machinery -/

/-- Round-`s` starting index after a Phase-1 prefix of length `N1` across `n` arms. -/
def roundStart (n N1 s : ℕ) : ℕ :=
  N1 + n * (2 ^ s - 1)

/-- Round-`s` ending index (exclusive) after a Phase-1 prefix of length `N1`. -/
def roundEnd (n N1 s : ℕ) : ℕ :=
  N1 + n * (2 ^ (s + 1) - 1)

theorem roundStart_eq (n N1 s : ℕ) : roundStart n N1 s = N1 + n * (2 ^ s - 1) := by
  rw [roundStart]

theorem roundEnd_eq (n N1 s : ℕ) : roundEnd n N1 s = N1 + n * (2 ^ (s + 1) - 1) := by
  rw [roundEnd]

theorem roundEnd_eq_roundStart_succ (n N1 s : ℕ) :
    roundEnd n N1 s = roundStart n N1 (s + 1) := by
  rw [roundEnd, roundStart]

theorem roundEnd_eq_add (n N1 s : ℕ) :
    roundEnd n N1 s = roundStart n N1 s + n * 2 ^ s := by
  rw [roundEnd, roundStart]
  have h1 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
  have h2 : 2 ^ (s + 1) - 1 = (2 ^ s - 1) + 2 ^ s := by
    rw [pow_succ]; omega
  rw [h2, mul_add, add_assoc]

/-- Index block of length `2^s` assigned to arm `i` during Phase-2 round `s`. -/
def roundBlock (n N1 s : ℕ) (i : Fin n) : Finset ℕ :=
  Finset.Ico (roundStart n N1 s + i.1 * 2 ^ s) (roundStart n N1 s + (i.1 + 1) * 2 ^ s)

theorem roundBlock_card (n N1 s : ℕ) (i : Fin n) :
    (roundBlock n N1 s i).card = 2 ^ s := by
  rw [roundBlock, Nat.card_Ico, add_mul, one_mul, ← add_assoc, Nat.add_sub_cancel_left]

theorem roundBlock_lt_roundEnd {n N1 s : ℕ} {i : Fin n} {t : ℕ}
    (ht : t ∈ roundBlock n N1 s i) : t < roundEnd n N1 s := by
  rw [roundBlock, Finset.mem_Ico] at ht
  rw [roundEnd_eq_add]
  have hi : (i.1 + 1) * 2 ^ s ≤ n * 2 ^ s := Nat.mul_le_mul_right _ i.2
  omega

/-- Generic fixed arm schedule after a prefix of length `N1`: during round `s`, pulls each arm `i`
for `2^s` consecutive steps. -/
def phase2Sched (n N1 : ℕ) (hn : 0 < n) (prefixSched : ℕ → Fin n) (t : ℕ) : Fin n :=
  if t < N1 then prefixSched t
  else
    let u := (t - N1) / n
    let s := Nat.log 2 (u + 1)
    ⟨((t - roundStart n N1 s) / 2 ^ s) % n, Nat.mod_lt _ hn⟩

theorem phase2Sched_of_lt {n N1 : ℕ} (hn : 0 < n) (prefixSched : ℕ → Fin n) {t : ℕ}
    (ht : t < N1) : phase2Sched n N1 hn prefixSched t = prefixSched t := by
  rw [phase2Sched, ite_eq_left ht]

theorem phase2Sched_eq_of_mem_roundBlock {n N1 s : ℕ} (hn : 0 < n)
    (prefixSched : ℕ → Fin n) {i : Fin n} {t : ℕ} (ht : t ∈ roundBlock n N1 s i) :
    phase2Sched n N1 hn prefixSched t = i := by
  rw [roundBlock, Finset.mem_Ico] at ht
  have hge : N1 ≤ t := by rw [roundStart] at ht; omega
  have hnotlt : ¬ t < N1 := by omega
  rw [phase2Sched, ite_eq_right hnotlt]
  have hpow_pos : 0 < 2 ^ s := Nat.two_pow_pos s
  have hsub1 : t - N1 = n * (2 ^ s - 1) + (t - roundStart n N1 s) := by
    rw [roundStart] at ht ⊢; omega
  have hrem_lt : t - roundStart n N1 s < n * 2 ^ s := by
    have hi : (i.1 + 1) * 2 ^ s ≤ n * 2 ^ s := Nat.mul_le_mul_right _ i.2
    omega
  have hu_ge : 2 ^ s - 1 ≤ (t - N1) / n := by
    rw [hsub1, Nat.mul_add_div hn]
    exact Nat.le_add_right _ _
  have hu_lt : (t - N1) / n < 2 ^ (s + 1) - 1 := by
    have hdiv_lt : (t - roundStart n N1 s) / n < 2 ^ s := by
      rw [Nat.div_lt_iff_lt_mul hn]; rwa [mul_comm]
    rw [hsub1, Nat.mul_add_div hn, pow_succ]
    have : 1 ≤ 2 ^ s := Nat.one_le_two_pow
    omega
  have hlog : Nat.log 2 ((t - N1) / n + 1) = s := by
    rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, Nat.succ_ne_zero _⟩)]
    have : 1 ≤ 2 ^ s := Nat.one_le_two_pow
    have : 1 ≤ 2 ^ (s + 1) := Nat.one_le_two_pow
    omega
  ext
  dsimp only
  rw [hlog]
  have hq : (t - roundStart n N1 s) / 2 ^ s = i.1 :=
    nat_div_eq_of_bounds hpow_pos (by omega) (by omega)
  rw [hq, Nat.mod_eq_of_lt i.2]

/-- Extract unique round index `s` when `t = roundEnd n N1 s`. -/
def roundIdxOfEnd (n N1 t : ℕ) : ℕ :=
  Nat.log 2 ((t - N1) / n + 1) - 1

theorem roundIdxOfEnd_roundEnd {n N1 : ℕ} (hn : 0 < n) (s : ℕ) :
    roundIdxOfEnd n N1 (roundEnd n N1 s) = s := by
  rw [roundIdxOfEnd, roundEnd, Nat.add_sub_cancel_left, Nat.mul_div_right _ hn]
  have h1 : 1 ≤ 2 ^ (s + 1) := Nat.one_le_two_pow
  rw [Nat.sub_add_cancel h1, Nat.log_pow (by norm_num)]
  omega

/-- Round-`s` empirical mean for arm `i` computed from a finite reward history `r : Fin t → ℝ`
when `roundEnd n N1 s ≤ t`. -/
noncomputable def phase2MeanFin {n N1 : ℕ} (s : ℕ) {t : ℕ} (r : Fin t → ℝ) (i : Fin n) : ℝ :=
  (∑ u ∈ roundBlock n N1 s i, if hu : u < t then r ⟨u, hu⟩ else 0) / ((2 ^ s : ℕ) : ℝ)

/-- Round-`s` empirical mean for arm `i` evaluated on an infinite reward tape `ω : ℕ → ℝ`. -/
noncomputable def phase2MeanTape (n N1 s : ℕ) (ω : ℕ → ℝ) (i : Fin n) : ℝ :=
  (∑ u ∈ roundBlock n N1 s i, ω u) / ((2 ^ s : ℕ) : ℝ)

theorem phase2MeanFin_eq_tape {n N1 s t : ℕ} (ht : roundEnd n N1 s ≤ t)
    (ω : ℕ → ℝ) (i : Fin n) :
    phase2MeanFin (n := n) (N1 := N1) s (fun j : Fin t ↦ ω j.1) i =
      phase2MeanTape n N1 s ω i := by
  rw [phase2MeanFin, phase2MeanTape]
  refine congrArg (· / ((2 ^ s : ℕ) : ℝ)) (Finset.sum_congr rfl fun u hu ↦ ?_)
  have hult : u < t := lt_of_lt_of_le (roundBlock_lt_roundEnd hu) ht
  rw [dite_eq_left hult]

theorem measurable_phase2MeanFin {n N1 s t : ℕ} :
    Measurable (fun r : Fin t → ℝ ↦ phase2MeanFin (n := n) (N1 := N1) s r) := by
  refine Measurable.of_eval fun i ↦ ?_
  change Measurable (fun r : Fin t → ℝ ↦
    (∑ u ∈ roundBlock n N1 s i, if hu : u < t then r ⟨u, hu⟩ else 0) / ((2 ^ s : ℕ) : ℝ))
  refine (Finset.measurable_sum (roundBlock n N1 s i) fun u _ ↦ ?_).div_const _
  by_cases hu : u < t
  · simp_rw [dite_eq_left hu]; exact measurable_pi_apply (⟨u, hu⟩ : Fin t)
  · simp_rw [dite_eq_right hu]; exact measurable_const

/-- Phase-2 Hoeffding confidence radius for round `s`:
`ε(s) = √(log(8 n (s + 1)^2 / δ) / (2 * 2^s))`. -/
noncomputable def phase2Eps (n : ℕ) (δ : ℝ) (s : ℕ) : ℝ :=
  Real.sqrt (Real.log (8 * (n : ℝ) * ((s + 1 : ℕ) : ℝ) ^ 2 / δ) / (2 * ((2 ^ s : ℕ) : ℝ)))

theorem phase2Eps_eq (n : ℕ) (δ : ℝ) (s : ℕ) :
    phase2Eps n δ s =
      Real.sqrt (Real.log (8 * (n : ℝ) * ((s + 1 : ℕ) : ℝ) ^ 2 / δ) / (2 * ((2 ^ s : ℕ) : ℝ))) := by
  rw [phase2Eps]

theorem phase2Eps_pos {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (s : ℕ) : 0 < phase2Eps n δ s := by
  rw [phase2Eps]
  refine Real.sqrt_pos.mpr (div_pos (Real.log_pos ?_) (by positivity))
  rw [one_lt_div hδ0]
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsR : (1 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos s
  have hsq : (1 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
  nlinarith

/-- If every arm's round-`s` empirical mean is within `< ε` of `d` and the empirical `k`-NN gap
exceeds `2 ε`, then `canonicalKNNSet μhat (k + h)` contains `canonicalKNNSet d k` (in fact
`canonicalKNNSet μhat k` is a valid `k`-NN set of `d`). -/
theorem phase2_stop_correct {n k h : ℕ} (hk : 1 ≤ k) (hkhn : k + h < n)
    {d μhat : Fin n → ℝ} {ε : ℝ}
    (hgood : ∀ i : Fin n, |μhat i - d i| < ε)
    (hgap : 2 * ε < sortedDist μhat ⟨k, by omega⟩ - sortedDist μhat ⟨k - 1, by omega⟩) :
    (canonicalKNNSet μhat (k + h)).card = k + h ∧
      ∃ Sstar, IsKNearestNeighbors d k Sstar ∧ Sstar ⊆ canonicalKNNSet μhat (k + h) := by
  refine ⟨canonicalKNNSet_card μhat (by omega), canonicalKNNSet μhat k, ?_, ?_⟩
  · rw [isKNearestNeighbors_iff]
    refine ⟨canonicalKNNSet_card μhat (by omega), fun i hi j hj ↦ ?_⟩
    have hi_lt : ((Tuple.sort μhat).symm i).1 < k := mem_canonicalKNNSet_iff.mp hi
    have hj_ge : k ≤ ((Tuple.sort μhat).symm j).1 := by
      by_contra hlt; push Not at hlt; exact hj (mem_canonicalKNNSet_iff.mpr hlt)
    have hmi := monotone_sortedDist μhat (Fin.le_def.mpr (by dsimp; omega) :
      (Tuple.sort μhat).symm i ≤ ⟨k - 1, by omega⟩)
    have hmj := monotone_sortedDist μhat (Fin.le_def.mpr (by dsimp; omega) :
      (⟨k, by omega⟩ : Fin n) ≤ (Tuple.sort μhat).symm j)
    rw [sortedDist_apply (a := (Tuple.sort μhat).symm i), Equiv.apply_symm_apply] at hmi
    rw [sortedDist_apply (a := (Tuple.sort μhat).symm j), Equiv.apply_symm_apply] at hmj
    have hbi := abs_lt.mp (hgood i)
    have hbj := abs_lt.mp (hgood j)
    linarith
  · intro i hi
    exact mem_canonicalKNNSet_iff.mpr (lt_of_lt_of_le (mem_canonicalKNNSet_iff.mp hi) (by omega))

/-- Under `HasUniqueKNN d k` with gap `Δ = d_{(k)} - d_{(k-1)}`, if every arm satisfies
`|μhat i - d i| < ε` with `4 ε < Δ`, then the empirical gap exceeds `2 ε`. -/
theorem phase2_must_stop_of_good {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    {d μhat : Fin n → ℝ} {ε : ℝ}
    (hgood : ∀ i : Fin n, |μhat i - d i| < ε)
    (h4 : 4 * ε < sortedDist d ⟨k, hkn⟩ - sortedDist d ⟨k - 1, by omega⟩) :
    2 * ε < sortedDist μhat ⟨k, hkn⟩ - sortedDist μhat ⟨k - 1, by omega⟩ := by
  set dk1 := sortedDist d ⟨k - 1, by omega⟩
  set dk := sortedDist d ⟨k, hkn⟩
  have hlo_le : sortedDist μhat ⟨k - 1, by omega⟩ < dk1 + ε := by
    let S := canonicalKNNSet d k
    have hScard : S.card = k := canonicalKNNSet_card d hkn.le
    by_contra hge; push Not at hge
    have hsub : S ⊆ Finset.univ.filter fun i : Fin n ↦ ((Tuple.sort μhat).symm i).1 < k - 1 := by
      intro i hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
      by_contra hrank; push Not at hrank
      have hm1 := monotone_sortedDist d (Fin.le_def.mpr (by
        have := mem_canonicalKNNSet_iff.mp hi; dsimp; omega) :
        (Tuple.sort d).symm i ≤ ⟨k - 1, by omega⟩)
      rw [sortedDist_apply (a := (Tuple.sort d).symm i), Equiv.apply_symm_apply] at hm1
      have hm2 := monotone_sortedDist μhat (Fin.le_def.mpr (by dsimp; omega) :
        (⟨k - 1, by omega⟩ : Fin n) ≤ (Tuple.sort μhat).symm i)
      rw [sortedDist_apply (a := (Tuple.sort μhat).symm i), Equiv.apply_symm_apply] at hm2
      have hb := abs_lt.mp (hgood i)
      linarith
    have hle := Finset.card_le_card hsub
    have hrc : (Finset.univ.filter fun i : Fin n ↦ ((Tuple.sort μhat).symm i).1 < k - 1).card =
        k - 1 := by
      have heq : (Finset.univ.filter fun i : Fin n ↦ ((Tuple.sort μhat).symm i).1 < k - 1) =
          canonicalKNNSet μhat (k - 1) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_canonicalKNNSet_iff]
      rw [heq, canonicalKNNSet_card μhat (by omega)]
    omega
  have hhi_gt : dk - ε < sortedDist μhat ⟨k, hkn⟩ := by
    let T := Finset.univ.filter fun i : Fin n ↦ k ≤ ((Tuple.sort d).symm i).1
    have hTcard : T.card = n - k := by
      have hcomp : T = Finset.univ \ canonicalKNNSet d k := by
        ext i; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
          mem_canonicalKNNSet_iff]; omega
      rw [hcomp, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
        canonicalKNNSet_card d hkn.le]
    by_contra hle; push Not at hle
    have hsub : T ⊆ Finset.univ.filter fun i : Fin n ↦ k < ((Tuple.sort μhat).symm i).1 := by
      intro i hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
      by_contra hrank; push Not at hrank
      have hm1 := monotone_sortedDist d (Fin.le_def.mpr (by
        have := (Finset.mem_filter.mp hi).2; dsimp; omega) :
        (⟨k, hkn⟩ : Fin n) ≤ (Tuple.sort d).symm i)
      rw [sortedDist_apply (a := (Tuple.sort d).symm i), Equiv.apply_symm_apply] at hm1
      have hm2 := monotone_sortedDist μhat (Fin.le_def.mpr (by dsimp; omega) :
        (Tuple.sort μhat).symm i ≤ ⟨k, hkn⟩)
      rw [sortedDist_apply (a := (Tuple.sort μhat).symm i), Equiv.apply_symm_apply] at hm2
      have hb := abs_lt.mp (hgood i)
      linarith
    have hle_c := Finset.card_le_card hsub
    have hrc : (Finset.univ.filter fun i : Fin n ↦ k < ((Tuple.sort μhat).symm i).1).card =
        n - (k + 1) := by
      have hcomp : (Finset.univ.filter fun i : Fin n ↦ k < ((Tuple.sort μhat).symm i).1) =
          Finset.univ \ canonicalKNNSet μhat (k + 1) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
          mem_canonicalKNNSet_iff]; omega
      rw [hcomp, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
        canonicalKNNSet_card μhat (by omega)]
    omega
  linarith

/-- Two-sided Hoeffding tail bound for the round-`s` empirical mean `phase2MeanTape` of arm `i`
under any schedule agreeing with `phase2Sched` from step `N1` onward. -/
theorem phase2MeanTape_tail_le {n N1 : ℕ} (hn : 1 ≤ n)
    (prefixSched : ℕ → Fin n) {d : Fin n → ℝ} (hd : ∀ i, d i ∈ Set.Icc (0 : ℝ) 1)
    {ε : ℝ} (hε : 0 ≤ ε) (s : ℕ) (i : Fin n) :
    let ν := fun j ↦ bernoulliMeasure (d j)
    let _ : ∀ j, IsProbabilityMeasure (ν j) := fun j ↦ isProbabilityMeasure_bernoulliMeasure (hd j)
    (Measure.infinitePi fun t : ℕ ↦ ν (phase2Sched n N1 (by omega) prefixSched t))
      ({ω | d i + ε ≤ phase2MeanTape n N1 s ω i} ∪
       {ω | phase2MeanTape n N1 s ω i ≤ d i - ε}) ≤
      ENNReal.ofReal (2 * Real.exp (-2 * ((2 ^ s : ℕ) : ℝ) * ε ^ 2)) := by
  intro ν hprob
  set sched := phase2Sched n N1 (by omega) prefixSched
  set μ := Measure.infinitePi fun t : ℕ ↦ ν (sched t)
  refine (measure_union_le _ _).trans ?_
  have hcard : (roundBlock n N1 s i).card = 2 ^ s := roundBlock_card n N1 s i
  have hpos : 0 < (roundBlock n N1 s i).card := by rw [hcard]; exact Nat.two_pow_pos s
  have hsc : ∀ t ∈ roundBlock n N1 s i, sched t = i :=
    fun t ht ↦ phase2Sched_eq_of_mem_roundBlock (by omega) prefixSched ht
  have hup := block_mean_ge_le sched hd hpos hsc hε
  have hlo := block_mean_le_le sched hd hpos hsc hε
  simp only [hcard] at hup hlo
  change μ {ω | d i + ε ≤ (∑ t ∈ roundBlock n N1 s i, ω t) / ((2 ^ s : ℕ) : ℝ)} +
    μ {ω | (∑ t ∈ roundBlock n N1 s i, ω t) / ((2 ^ s : ℕ) : ℝ) ≤ d i - ε} ≤ _
  refine (add_le_add hup hlo).trans ?_
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Per-round failure probability of the Phase-2 Hoeffding good event across all `n` arms. -/
theorem phase2_round_bad_prob_le {n N1 : ℕ} (hn : 1 ≤ n)
    (prefixSched : ℕ → Fin n) {d : Fin n → ℝ} (hd : ∀ i, d i ∈ Set.Icc (0 : ℝ) 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (s : ℕ) :
    let ν := fun i ↦ bernoulliMeasure (d i)
    let _ : ∀ i, IsProbabilityMeasure (ν i) := fun i ↦ isProbabilityMeasure_bernoulliMeasure (hd i)
    (Measure.infinitePi fun t : ℕ ↦ ν (phase2Sched n N1 (by omega) prefixSched t))
      {ω : ℕ → ℝ | ¬ ∀ i : Fin n, |phase2MeanTape n N1 s ω i - d i| < phase2Eps n δ s} ≤
      ENNReal.ofReal (δ / (4 * ((s + 1 : ℕ) : ℝ) ^ 2)) := by
  intro ν hprob
  set sched := phase2Sched n N1 (by omega) prefixSched
  set μ := Measure.infinitePi fun t : ℕ ↦ ν (sched t)
  set ε := phase2Eps n δ s
  have hε_pos : 0 < ε := phase2Eps_pos hn hδ0 hδ1 s
  have hsub : {ω : ℕ → ℝ | ¬ ∀ i : Fin n, |phase2MeanTape n N1 s ω i - d i| < ε} ⊆
      ⋃ i : Fin n,
        ({ω | d i + ε ≤ phase2MeanTape n N1 s ω i} ∪
         {ω | phase2MeanTape n N1 s ω i ≤ d i - ε}) := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, not_forall, not_lt] at hω
    obtain ⟨i, hi⟩ := hω
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    rcases le_abs.mp hi with h1 | h2
    · exact Set.mem_union_left _ (by simp only [Set.mem_ofPred_eq]; linarith)
    · exact Set.mem_union_right _ (by simp only [Set.mem_ofPred_eq]; linarith)
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le μ _).trans ?_)
  have hterm : ∀ i : Fin n,
      μ ({ω | d i + ε ≤ phase2MeanTape n N1 s ω i} ∪
         {ω | phase2MeanTape n N1 s ω i ≤ d i - ε}) ≤
        ENNReal.ofReal (δ / (4 * (n : ℝ) * ((s + 1 : ℕ) : ℝ) ^ 2)) := by
    intro i
    refine (measure_union_le _ _).trans ?_
    have hcard : (roundBlock n N1 s i).card = 2 ^ s := roundBlock_card n N1 s i
    have hpos : 0 < (roundBlock n N1 s i).card := by rw [hcard]; exact Nat.two_pow_pos s
    have hsc : ∀ t ∈ roundBlock n N1 s i, sched t = i :=
      fun t ht ↦ phase2Sched_eq_of_mem_roundBlock (by omega) prefixSched ht
    have hup := block_mean_ge_le sched hd hpos hsc hε_pos.le
    have hlo := block_mean_le_le sched hd hpos hsc hε_pos.le
    simp only [hcard] at hup hlo
    have heval : Real.exp (-2 * ((2 ^ s : ℕ) : ℝ) * ε ^ 2) =
        δ / (8 * (n : ℝ) * ((s + 1 : ℕ) : ℝ) ^ 2) := by
      have harg_nn : 0 ≤ Real.log (8 * (n : ℝ) * ((s + 1 : ℕ) : ℝ) ^ 2 / δ) /
          (2 * ((2 ^ s : ℕ) : ℝ)) := by
        refine div_nonneg (Real.log_nonneg ?_) (by positivity)
        rw [one_le_div hδ0]
        have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hsR : (1 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos s
        have hsq : (1 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
        nlinarith
      have hsq : ε ^ 2 = Real.log (8 * (n : ℝ) * ((s + 1 : ℕ) : ℝ) ^ 2 / δ) /
          (2 * ((2 ^ s : ℕ) : ℝ)) := Real.sq_sqrt harg_nn
      have h2s : ((2 ^ s : ℕ) : ℝ) ≠ 0 := by positivity
      rw [hsq]
      have hmul : -2 * ((2 ^ s : ℕ) : ℝ) *
          (Real.log (8 * (n : ℝ) * ((s + 1 : ℕ) : ℝ) ^ 2 / δ) / (2 * ((2 ^ s : ℕ) : ℝ))) =
          -Real.log (8 * (n : ℝ) * ((s + 1 : ℕ) : ℝ) ^ 2 / δ) := by
        field_simp [h2s]
      rw [hmul, Real.exp_neg, Real.exp_log (by positivity), inv_div]
    change μ {ω | d i + ε ≤ (∑ t ∈ roundBlock n N1 s i, ω t) / ((2 ^ s : ℕ) : ℝ)} +
        μ {ω | (∑ t ∈ roundBlock n N1 s i, ω t) / ((2 ^ s : ℕ) : ℝ) ≤ d i - ε} ≤ _
    refine (add_le_add hup hlo).trans ?_
    rw [heval, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hsR : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) ^ 2 := by positivity
    field_simp [hnR.ne', hsR.ne']
    ring_nf; rfl
  refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsR : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) ^ 2 := by positivity
  field_simp [hnR.ne', hsR.ne']
  rfl

/-- `phase2Eps n δ s` eventually drops below any positive threshold `η`. -/
theorem exists_phase2Eps_lt {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ0 : 0 < δ)
    {η : ℝ} (hη : 0 < η) :
    ∃ s₀ : ℕ, ∀ s ≥ s₀, phase2Eps n δ s < η := by
  have hC_pos : 0 < 8 * (n : ℝ) / δ := by positivity
  set L : ℝ := max 0 (Real.log (8 * (n : ℝ) / δ))
  have hL_nn : 0 ≤ L := le_max_left _ _
  have hlog_le_L : Real.log (8 * (n : ℝ) / δ) ≤ L := le_max_right _ _
  obtain ⟨s₀, hs₀⟩ := exists_nat_gt (L / η ^ 2 + 4 / η ^ 2 + 2)
  refine ⟨s₀, fun s hs ↦ ?_⟩
  rw [phase2Eps, Real.sqrt_lt' hη, div_lt_iff₀ (by positivity)]
  have hlog_split : Real.log (8 * (n : ℝ) * ((s + 1 : ℕ) : ℝ) ^ 2 / δ) =
      Real.log (8 * (n : ℝ) / δ) + 2 * Real.log ((s + 1 : ℕ) : ℝ) := by
    rw [show 8 * (n : ℝ) * ((s + 1 : ℕ) : ℝ) ^ 2 / δ =
      (8 * (n : ℝ) / δ) * ((s + 1 : ℕ) : ℝ) ^ 2 by ring,
      Real.log_mul hC_pos.ne' (by positivity), Real.log_pow]
    ring
  have hlog_le : Real.log ((s + 1 : ℕ) : ℝ) ≤ (s : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((s + 1 : ℕ) : ℝ))
    rw [Nat.cast_add, Nat.cast_one] at h1 ⊢
    linarith
  have h2pow_ge : ((s : ℝ) * (s : ℝ)) ≤ 2 * ((2 ^ s : ℕ) : ℝ) := by
    have hnat : s * s ≤ 2 * 2 ^ s := by
      clear hs₀ hs hC_pos hη hδ0 hn δ n η s₀ hlog_split hlog_le L hL_nn hlog_le_L
      induction s with
      | zero => norm_num
      | succ m ih =>
        match m with
        | 0 => norm_num
        | 1 => norm_num
        | 2 => norm_num
        | r + 3 =>
          have hpow : 2 * (r + 3) + 1 ≤ (r + 3) * (r + 3) := by nlinarith
          have : (r + 4) * (r + 4) ≤ 2 * ((r + 3) * (r + 3)) := by nlinarith
          calc (r + 4) * (r + 4) ≤ 2 * ((r + 3) * (r + 3)) := this
            _ ≤ 2 * (2 * 2 ^ (r + 3)) := Nat.mul_le_mul_left 2 ih
            _ = 2 * 2 ^ (r + 4) := by rw [pow_succ]; ring
    exact_mod_cast hnat
  have hs_gt : L / η ^ 2 + 4 / η ^ 2 + 2 < (s : ℝ) :=
    lt_of_lt_of_le hs₀ (by exact_mod_cast hs)
  have hη2 : 0 < η ^ 2 := sq_pos_of_pos hη
  have hs_ge2 : (2 : ℝ) < (s : ℝ) := by
    have : 0 ≤ L / η ^ 2 := div_nonneg hL_nn hη2.le
    have : 0 < 4 / η ^ 2 := by positivity
    linarith
  have h1 : L < (s : ℝ) * η ^ 2 := by
    have : L / η ^ 2 < (s : ℝ) := by
      have : 0 < 4 / η ^ 2 := by positivity
      linarith
    exact (div_lt_iff₀ hη2).mp this
  have h2 : 4 < (s : ℝ) * η ^ 2 := by
    have : 4 / η ^ 2 < (s : ℝ) := by
      have : 0 ≤ L / η ^ 2 := div_nonneg hL_nn hη2.le
      linarith
    exact (div_lt_iff₀ hη2).mp this
  have h3 : (s : ℝ) * η ^ 2 + 2 * (s : ℝ) < η ^ 2 * ((s : ℝ) * (s : ℝ)) := by
    have : (s : ℝ) * 4 < (s : ℝ) * ((s : ℝ) * η ^ 2) :=
      mul_lt_mul_of_pos_left h2 (by linarith)
    nlinarith
  nlinarith

/-- Generic pure Phase-2 doubling-batch Hoeffding bandit algorithm (`N1 = 0`).
Used to inhabit `IsValidBinaryHalfApproxKNNAlg` for arbitrary `(n, k, h, δ)` non-vacuously. -/
noncomputable def phase2HoeffdingAlg (n k h : ℕ) (hk : 1 ≤ k) (hkhn : k + h < n)
    (δ : ℝ) : BanditAlgorithm n :=
  detBanditAlg
    (phase2Sched n 0 (by omega) (fun _ ↦ ⟨0, by omega⟩))
    (fun t r ↦
      if _ht : 0 < t ∧ t = roundEnd n 0 (roundIdxOfEnd n 0 t) then
        let s := roundIdxOfEnd n 0 t
        let μhat := phase2MeanFin (n := n) (N1 := 0) s r
        decide (2 * phase2Eps n δ s <
          sortedDist μhat ⟨k, by omega⟩ - sortedDist μhat ⟨k - 1, by omega⟩)
      else false)
    (fun t r ↦
      if _ht : 0 < t ∧ t = roundEnd n 0 (roundIdxOfEnd n 0 t) then
        let s := roundIdxOfEnd n 0 t
        finsetToMask (canonicalKNNSet (phase2MeanFin (n := n) (N1 := 0) s r) (k + h))
      else fun _ ↦ false)
    (fun t ↦ by
      by_cases ht : 0 < t ∧ t = roundEnd n 0 (roundIdxOfEnd n 0 t)
      · simp_rw [dite_eq_left ht]
        set s := roundIdxOfEnd n 0 t
        have hgap_m : Measurable (fun r : Fin t → ℝ ↦
            sortedDist (phase2MeanFin (n := n) (N1 := 0) s r) ⟨k, by omega⟩ -
            sortedDist (phase2MeanFin (n := n) (N1 := 0) s r) ⟨k - 1, by omega⟩) :=
          ((measurable_sortedDist_apply ⟨k, by omega⟩).comp measurable_phase2MeanFin).sub
            ((measurable_sortedDist_apply ⟨k - 1, by omega⟩).comp measurable_phase2MeanFin)
        have hset_m : MeasurableSet {r : Fin t → ℝ | 2 * phase2Eps n δ s <
            sortedDist (phase2MeanFin (n := n) (N1 := 0) s r) ⟨k, by omega⟩ -
            sortedDist (phase2MeanFin (n := n) (N1 := 0) s r) ⟨k - 1, by omega⟩} :=
          measurableSet_lt measurable_const hgap_m
        have heq : (fun r : Fin t → ℝ ↦
            decide (2 * phase2Eps n δ s <
              sortedDist (phase2MeanFin (n := n) (N1 := 0) s r) ⟨k, by omega⟩ -
              sortedDist (phase2MeanFin (n := n) (N1 := 0) s r) ⟨k - 1, by omega⟩)) =
            fun r ↦ if r ∈ {r : Fin t → ℝ | 2 * phase2Eps n δ s <
              sortedDist (phase2MeanFin (n := n) (N1 := 0) s r) ⟨k, by omega⟩ -
              sortedDist (phase2MeanFin (n := n) (N1 := 0) s r) ⟨k - 1, by omega⟩}
              then true else false := by
          funext r
          by_cases h : 2 * phase2Eps n δ s <
              sortedDist (phase2MeanFin (n := n) (N1 := 0) s r) ⟨k, by omega⟩ -
              sortedDist (phase2MeanFin (n := n) (N1 := 0) s r) ⟨k - 1, by omega⟩ <;>
            simp [h]
        rw [heq]
        exact measurable_const.ite hset_m measurable_const
      · simp_rw [dite_eq_right ht]; exact measurable_const)
    (fun t ↦ by
      by_cases ht : 0 < t ∧ t = roundEnd n 0 (roundIdxOfEnd n 0 t)
      · simp_rw [dite_eq_left ht]
        exact (measurable_canonicalKNNMask (k + h)).comp measurable_phase2MeanFin
      · simp_rw [dite_eq_right ht]; exact measurable_const)

/-- `phase2HoeffdingAlg` is universally `(h, δ)`-correct across all binary-half datasets with
unique `k`-NNs whenever `δ ∈ (0, 1]`. -/
theorem phase2HoeffdingAlg_valid {n k h : ℕ} (hk : 1 ≤ k) (hkhn : k + h < n)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    IsValidBinaryHalfApproxKNNAlg (phase2HoeffdingAlg n k h hk hkhn δ) k h hk (by omega) δ := by
  classical
  rw [isValidBinaryHalfApproxKNNAlg_iff]
  intro m hm x X hx hX huniq
  set d := datasetDist x X
  have hd : ∀ i, d i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
    dsimp only [d]; rw [datasetDist_apply]
    exact normalizedSqDist_mem_Icc hm (isHalfBounded_of_isBinaryHalf hx)
      (isHalfBounded_of_isBinaryHalf (hX i))
  have hν_eq : datasetBandit hm x X = fun i ↦ bernoulliMeasure (d i) :=
    funext fun i ↦ datasetBandit_eq_bernoulliMeasure hm hx hX i
  rw [BanditAlgorithm.isApproxKNNCorrect_iff, hν_eq]
  let ν : Fin n → Measure ℝ := fun i ↦ bernoulliMeasure (d i)
  have : ∀ i, IsProbabilityMeasure (ν i) := fun i ↦ isProbabilityMeasure_bernoulliMeasure (hd i)
  set sched := phase2Sched n 0 (by omega) (fun _ ↦ ⟨0, by omega⟩)
  set μ := Measure.infinitePi fun t : ℕ ↦ ν (sched t)
  let badRound : ℕ → Set (ℕ → ℝ) := fun s ↦
    {ω : ℕ → ℝ | ¬ ∀ i : Fin n, |phase2MeanTape n 0 s ω i - d i| < phase2Eps n δ s}
  have hbad_le : ∀ s : ℕ, μ (badRound s) ≤ ENNReal.ofReal (δ / (4 * ((s + 1 : ℕ) : ℝ) ^ 2)) :=
    fun s ↦ phase2_round_bad_prob_le (by omega) _ hd hδ0 hδ1 s
  have hbad_union : μ (⋃ s : ℕ, badRound s) ≤ ENNReal.ofReal (δ / 2) := by
    refine (measure_iUnion_le _).trans ((tsum_le_tsum hbad_le).trans ?_)
    have hfac : ∀ s : ℕ, ENNReal.ofReal (δ / (4 * ((s + 1 : ℕ) : ℝ) ^ 2)) =
        ENNReal.ofReal (δ / 4) * ENNReal.ofReal ((1 : ℝ) / ((s + 1 : ℕ) : ℝ) ^ 2) := fun s ↦ by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    simp_rw [hfac, ENNReal.tsum_mul_left]
    calc ENNReal.ofReal (δ / 4) * ∑' s : ℕ, ENNReal.ofReal (1 / ((s + 1 : ℕ) : ℝ) ^ 2)
        ≤ ENNReal.ofReal (δ / 4) * 2 := mul_le_mul_of_nonneg_left tsum_inv_sq_le_two zero_le
      _ = ENNReal.ofReal (δ / 2) := by
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  have hΔ_pos : 0 < sortedDist d ⟨k, by omega⟩ - sortedDist d ⟨k - 1, by omega⟩ := by
    rw [hasUniqueKNN_iff] at huniq; linarith
  obtain ⟨s₀, hs₀⟩ := exists_phase2Eps_lt (n := n) (by omega) hδ0
    (div_pos hΔ_pos (by norm_num : (0 : ℝ) < 4))
  have hterm : (phase2HoeffdingAlg n k h hk hkhn δ).TerminatesAS ν := by
    rw [phase2HoeffdingAlg, detBanditAlg_terminatesAS_iff]
    set S_stop := {ω : ℕ → ℝ | ∃ t : ℕ,
      (if _ht : 0 < t ∧ t = roundEnd n 0 (roundIdxOfEnd n 0 t) then
        decide (2 * phase2Eps n δ (roundIdxOfEnd n 0 t) <
          sortedDist (phase2MeanFin (n := n) (N1 := 0) (roundIdxOfEnd n 0 t)
            (fun j : Fin t ↦ ω j.1)) ⟨k, by omega⟩ -
          sortedDist (phase2MeanFin (n := n) (N1 := 0) (roundIdxOfEnd n 0 t)
            (fun j : Fin t ↦ ω j.1)) ⟨k - 1, by omega⟩)
      else false) = true}
    have hcomp_zero : μ S_stopᶜ = 0 := by
      refine le_antisymm ?_ zero_le
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      have hsub_bad : ∀ s ≥ s₀, S_stopᶜ ⊆ badRound s := by
        intro s hs ω hω
        by_contra hgood
        simp only [badRound, Set.mem_ofPred_eq, not_not] at hgood
        apply hω
        refine ⟨roundEnd n 0 s, ?_⟩
        have ht_pos : 0 < roundEnd n 0 s := by
          rw [roundEnd]
          have : 1 ≤ 2 ^ (s + 1) - 1 := by
            have : 2 ≤ 2 ^ (s + 1) := by
              rw [pow_succ]; have := Nat.one_le_two_pow (n := s); omega
            omega
          have : 1 ≤ n * (2 ^ (s + 1) - 1) := Nat.mul_pos (by omega) this
          omega
        have hidx : roundIdxOfEnd n 0 (roundEnd n 0 s) = s := roundIdxOfEnd_roundEnd (by omega) s
        have hcond : 0 < roundEnd n 0 s ∧
            roundEnd n 0 s = roundEnd n 0 (roundIdxOfEnd n 0 (roundEnd n 0 s)) :=
          ⟨ht_pos, by rw [hidx]⟩
        rw [dite_eq_left hcond]
        simp only [hidx, decide_eq_true_eq]
        have hmf : phase2MeanFin (n := n) (N1 := 0) s (fun j : Fin (roundEnd n 0 s) ↦ ω j.1) =
            phase2MeanTape n 0 s ω := funext fun i ↦ phase2MeanFin_eq_tape le_rfl ω i
        rw [hmf]
        exact phase2_must_stop_of_good hk (by omega) hgood (by linarith [hs₀ s hs])
      by_cases hεtop : ε = ∞
      · rw [hεtop]; exact le_top
      · obtain ⟨M, hM⟩ := exists_nat_gt (δ / (4 * ε.toReal))
        set s := max s₀ M
        refine (measure_mono (hsub_bad s (le_max_left _ _))).trans ((hbad_le s).trans ?_)
        rw [← ENNReal.ofReal_toReal hεtop]
        refine ENNReal.ofReal_le_ofReal ?_
        have hεR : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεtop
        have hs1 : (1 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos s
        have hsM : δ / (4 * ε.toReal) < ((s + 1 : ℕ) : ℝ) := by
          have : (M : ℝ) ≤ ((s + 1 : ℕ) : ℝ) :=
            by exact_mod_cast (le_max_right s₀ M).trans (Nat.le_succ s)
          linarith
        have hsq : ((s + 1 : ℕ) : ℝ) ≤ ((s + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
        rw [div_le_iff₀ (by positivity)]
        have h1 : δ < 4 * ε.toReal * ((s + 1 : ℕ) : ℝ) := by
          have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * ε.toReal)).mp hsM
          linarith
        nlinarith
    have hmeas_stop : MeasurableSet S_stop := by
      have hS_eq : S_stop = ⋃ t : ℕ, {ω : ℕ → ℝ |
          (if _ht : 0 < t ∧ t = roundEnd n 0 (roundIdxOfEnd n 0 t) then
            decide (2 * phase2Eps n δ (roundIdxOfEnd n 0 t) <
              sortedDist (phase2MeanFin (n := n) (N1 := 0) (roundIdxOfEnd n 0 t)
                (fun j : Fin t ↦ ω j.1)) ⟨k, by omega⟩ -
              sortedDist (phase2MeanFin (n := n) (N1 := 0) (roundIdxOfEnd n 0 t)
                (fun j : Fin t ↦ ω j.1)) ⟨k - 1, by omega⟩)
          else false) = true} := by ext ω; simp [S_stop]
      rw [hS_eq]
      refine MeasurableSet.iUnion fun t ↦ ?_
      by_cases ht : 0 < t ∧ t = roundEnd n 0 (roundIdxOfEnd n 0 t)
      · simp_rw [dite_eq_left ht]
        set s := roundIdxOfEnd n 0 t
        have hgap_m : Measurable (fun ω : ℕ → ℝ ↦
            sortedDist (phase2MeanFin (n := n) (N1 := 0) s (fun j : Fin t ↦ ω j.1)) ⟨k, by omega⟩ -
            sortedDist (phase2MeanFin (n := n) (N1 := 0) s (fun j : Fin t ↦ ω j.1))
              ⟨k - 1, by omega⟩) :=
          (((measurable_sortedDist_apply ⟨k, by omega⟩).comp measurable_phase2MeanFin).comp
            (Measurable.of_eval fun j : Fin t ↦ measurable_pi_apply j.1)).sub
            (((measurable_sortedDist_apply ⟨k - 1, by omega⟩).comp measurable_phase2MeanFin).comp
              (Measurable.of_eval fun j : Fin t ↦ measurable_pi_apply j.1))
        simpa [decide_eq_true_eq] using measurableSet_lt measurable_const hgap_m
      · simp_rw [dite_eq_right ht]; simp
    have huniv : μ S_stop + μ S_stopᶜ = 1 := by
      rw [measure_add_measure_compl hmeas_stop, measure_univ]
    rw [hcomp_zero, add_zero] at huniv
    exact huniv
  refine ⟨hterm, ?_⟩
  rw [phase2HoeffdingAlg, detBanditAlg_outputProb]
  set E_ok : Set (Finset (Fin n)) :=
    {S | S.card = k + h ∧ ∃ Sstar, IsKNearestNeighbors d k Sstar ∧ Sstar ⊆ S}
  have hcov : {ω : ℕ → ℝ | ∃ t : ℕ,
      (if _ht : 0 < t ∧ t = roundEnd n 0 (roundIdxOfEnd n 0 t) then
        decide (2 * phase2Eps n δ (roundIdxOfEnd n 0 t) <
          sortedDist (phase2MeanFin (n := n) (N1 := 0) (roundIdxOfEnd n 0 t)
            (fun j : Fin t ↦ ω j.1)) ⟨k, by omega⟩ -
          sortedDist (phase2MeanFin (n := n) (N1 := 0) (roundIdxOfEnd n 0 t)
            (fun j : Fin t ↦ ω j.1)) ⟨k - 1, by omega⟩)
      else false) = true} ⊆
      {ω : ℕ → ℝ | ∃ t : ℕ,
        (∀ r < t, (if _ht : 0 < r ∧ r = roundEnd n 0 (roundIdxOfEnd n 0 r) then
          decide (2 * phase2Eps n δ (roundIdxOfEnd n 0 r) <
            sortedDist (phase2MeanFin (n := n) (N1 := 0) (roundIdxOfEnd n 0 r)
              (fun j : Fin r ↦ ω j.1)) ⟨k, by omega⟩ -
            sortedDist (phase2MeanFin (n := n) (N1 := 0) (roundIdxOfEnd n 0 r)
              (fun j : Fin r ↦ ω j.1)) ⟨k - 1, by omega⟩)
        else false) = false) ∧
        (if _ht : 0 < t ∧ t = roundEnd n 0 (roundIdxOfEnd n 0 t) then
          decide (2 * phase2Eps n δ (roundIdxOfEnd n 0 t) <
            sortedDist (phase2MeanFin (n := n) (N1 := 0) (roundIdxOfEnd n 0 t)
              (fun j : Fin t ↦ ω j.1)) ⟨k, by omega⟩ -
            sortedDist (phase2MeanFin (n := n) (N1 := 0) (roundIdxOfEnd n 0 t)
              (fun j : Fin t ↦ ω j.1)) ⟨k - 1, by omega⟩)
        else false) = true ∧
        maskToFinset (if _ht : 0 < t ∧ t = roundEnd n 0 (roundIdxOfEnd n 0 t) then
          finsetToMask (canonicalKNNSet (phase2MeanFin (n := n) (N1 := 0) (roundIdxOfEnd n 0 t)
            (fun j : Fin t ↦ ω j.1)) (k + h))
        else fun _ ↦ false) ∈ E_ok} ∪ (⋃ s : ℕ, badRound s) := by
    intro ω hω
    by_cases hbad : ω ∈ ⋃ s : ℕ, badRound s
    · exact Or.inr hbad
    · refine Or.inl ?_
      simp only [Set.mem_iUnion, badRound, Set.mem_ofPred_eq, not_exists, not_not] at hbad
      let t := Nat.find hω
      have ht_spec := Nat.find_spec hω
      refine ⟨t, fun r hr ↦ Bool.eq_false_iff.mpr (Nat.find_min hω hr), ht_spec, ?_⟩
      by_cases hcond : 0 < t ∧ t = roundEnd n 0 (roundIdxOfEnd n 0 t)
      · rw [dite_eq_left hcond] at ht_spec ⊢
        rw [decide_eq_true_eq] at ht_spec
        rw [maskToFinset_finsetToMask]
        set s := roundIdxOfEnd n 0 t
        have hmf : phase2MeanFin (n := n) (N1 := 0) s (fun j : Fin t ↦ ω j.1) =
            phase2MeanTape n 0 s ω := funext fun i ↦ phase2MeanFin_eq_tape hcond.2.ge ω i
        rw [hmf] at ht_spec ⊢
        exact phase2_stop_correct hk hkhn (hbad s) ht_spec
      · rw [dite_eq_right hcond] at ht_spec; exact absurd ht_spec Bool.false_ne_true
  have h1_le : (1 : ℝ≥0∞) ≤
      μ {ω : ℕ → ℝ | ∃ t : ℕ,
        (∀ r < t, (if _ht : 0 < r ∧ r = roundEnd n 0 (roundIdxOfEnd n 0 r) then
          decide (2 * phase2Eps n δ (roundIdxOfEnd n 0 r) <
            sortedDist (phase2MeanFin (n := n) (N1 := 0) (roundIdxOfEnd n 0 r)
              (fun j : Fin r ↦ ω j.1)) ⟨k, by omega⟩ -
            sortedDist (phase2MeanFin (n := n) (N1 := 0) (roundIdxOfEnd n 0 r)
              (fun j : Fin r ↦ ω j.1)) ⟨k - 1, by omega⟩)
        else false) = false) ∧
        (if _ht : 0 < t ∧ t = roundEnd n 0 (roundIdxOfEnd n 0 t) then
          decide (2 * phase2Eps n δ (roundIdxOfEnd n 0 t) <
            sortedDist (phase2MeanFin (n := n) (N1 := 0) (roundIdxOfEnd n 0 t)
              (fun j : Fin t ↦ ω j.1)) ⟨k, by omega⟩ -
            sortedDist (phase2MeanFin (n := n) (N1 := 0) (roundIdxOfEnd n 0 t)
              (fun j : Fin t ↦ ω j.1)) ⟨k - 1, by omega⟩)
        else false) = true ∧
        maskToFinset (if _ht : 0 < t ∧ t = roundEnd n 0 (roundIdxOfEnd n 0 t) then
          finsetToMask (canonicalKNNSet (phase2MeanFin (n := n) (N1 := 0) (roundIdxOfEnd n 0 t)
            (fun j : Fin t ↦ ω j.1)) (k + h))
        else fun _ ↦ false) ∈ E_ok} + ENNReal.ofReal (δ / 2) := by
    have ht1 : μ {ω : ℕ → ℝ | ∃ t : ℕ,
        (if _ht : 0 < t ∧ t = roundEnd n 0 (roundIdxOfEnd n 0 t) then
          decide (2 * phase2Eps n δ (roundIdxOfEnd n 0 t) <
            sortedDist (phase2MeanFin (n := n) (N1 := 0) (roundIdxOfEnd n 0 t)
              (fun j : Fin t ↦ ω j.1)) ⟨k, by omega⟩ -
            sortedDist (phase2MeanFin (n := n) (N1 := 0) (roundIdxOfEnd n 0 t)
              (fun j : Fin t ↦ ω j.1)) ⟨k - 1, by omega⟩)
        else false) = true} = 1 := by
      rwa [phase2HoeffdingAlg, detBanditAlg_terminatesAS_iff] at hterm
    rw [← ht1]
    exact (measure_mono hcov).trans ((measure_union_le _ _).trans (add_le_add le_rfl hbad_union))
  have hsub1 : ENNReal.ofReal (1 - δ) ≤ 1 - ENNReal.ofReal (δ / 2) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  exact hsub1.trans (tsub_le_iff_right.mpr h1_le)

end Papers.arxiv_1902_09465

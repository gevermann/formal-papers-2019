/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caio Alves, Rodrigo Ribeiro, Rémy Sanchis,
   "Agglomeration in a preferential attachment random graph with edge-steps",
   arXiv:1901.02486 (v1), https://arxiv.org/abs/1901.02486. Original paper copyright (c) 2019
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1901_02486.Transition

import PaperLib.Probability.Concentration.Bennett
import Mathlib.Probability.Independence.InfinitePi

/-!
# Vertex Arrival Time Invariants, Measurability, and Concentration

This module characterizes the vertex arrival times `arrivalTime p n` in the preferential attachment
process with edge-steps (`arXiv:1901.02486v1`, `clus_arxiv.tex:269, 698–701`), establishes
`paFiltration t₀`-measurability of the event `{ω | arrivalTime p i ω = t₀}`, and proves
exponential Bennett/Bernstein concentration around `n / p` together with the inverse
`(p / 2)`-moment bound `∑_{s=1}^t ℙ(T_n = s) / s^{p/2} ≤ C n^{-p/2}` (`\label{eq:exptaub}`).

## Main declarations

* `paNumVertices_mono`, `arrivalTime_eq_iff`, `measurableSet_arrivalTime_eq`,
  `arrivalTime_spec_of_degree_pos`: structural properties and filtration measurability of
  `arrivalTime p i`.
* `arrivalTime_tail_bound`: exponential upper and lower tail bounds for `arrivalTime p n` around
  `n / p` (`clus_arxiv.tex:269, 698`).
* `arrivalTime_inv_pow_sum_le`: inverse `(p / 2)`-moment bound `\label{eq:exptaub}`
  (`clus_arxiv.tex:699–701`).

## Source correspondence

Compiled source `clus_arxiv.tex`:
* Section 2.2 & Section 4 (`eq:exptaub`, lines 269, 698–701): `arrivalTime_tail_bound`,
  `arrivalTime_inv_pow_sum_le`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Graph Function

namespace Papers.arxiv_1901_02486

/-! ### Arrival Time Invariants and Filtration Measurability -/

/-- Vertex counts `paNumVertices p t ω` are non-decreasing in `t ≥ 1`. -/
lemma paNumVertices_mono {p : ℝ} {s t : ℕ} (hs : 1 ≤ s) (hst : s ≤ t) (ω : PAOmega) :
    paNumVertices p s ω ≤ paNumVertices p t ω := by
  induction hst with
  | refl => exact le_rfl
  | @step m hm ih =>
    rw [Nat.succ_eq_add_one, paNumVertices_succ p (hs.trans hm) ω]
    exact ih.trans (Nat.le_add_right _ _)

/-- For `t ≥ 1`, `paNumVertices p t ω = 1 + ∑_{s=1}^{t-1} 𝟏_{ω(s, 0) ≤ p}`. -/
lemma paNumVertices_eq_one_add_sum (p : ℝ) {t : ℕ} (ht : 1 ≤ t) (ω : PAOmega) :
    paNumVertices p t ω =
      1 + ∑ s ∈ Finset.Ico 1 t, if ω (s, 0) ≤ p then (1 : ℕ) else 0 := by
  induction ht with
  | refl => simp
  | @step m hm ih =>
    rw [Nat.succ_eq_add_one, paNumVertices_succ p hm ω, ih, Finset.sum_Ico_succ_top hm]
    omega

/-- The first vertex is present at step `1`, so `arrivalTime p 1 ω = 1`. -/
lemma arrivalTime_one (p : ℝ) (ω : PAOmega) : arrivalTime p 1 ω = 1 := by
  rw [arrivalTime_def]
  have h1 : 1 ∈ {t : ℕ | 1 ≤ t ∧ 1 ≤ paNumVertices p t ω} := by simp
  exact le_antisymm (Nat.sInf_le h1) (le_csInf ⟨1, h1⟩ fun _ ht ↦ ht.1)

/-- Characterization of `arrivalTime p i ω = t₀` for `1 ≤ i` and `1 ≤ t₀`. -/
lemma arrivalTime_eq_iff (p : ℝ) {i t₀ : ℕ} (hi : 1 ≤ i) (ht₀ : 1 ≤ t₀) (ω : PAOmega) :
    arrivalTime p i ω = t₀ ↔
      i ≤ t₀ ∧ paNumVertices p t₀ ω = i ∧ (2 ≤ t₀ → paNumVertices p (t₀ - 1) ω = i - 1) := by
  rw [arrivalTime_def]
  let S : Set ℕ := {t : ℕ | 1 ≤ t ∧ i ≤ paNumVertices p t ω}
  change sInf S = t₀ ↔ _
  constructor
  · intro heq
    have ht₀_ne : sInf S ≠ 0 := heq.symm ▸ (by omega)
    have hne : S.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      simp [hempty] at ht₀_ne
    have ht₀_mem : t₀ ∈ S := heq ▸ Nat.sInf_mem hne
    have hit₀ : i ≤ t₀ := ht₀_mem.2.trans (paNumVertices_le p ht₀ ω)
    by_cases ht₀_2 : 2 ≤ t₀
    · have hr1 : 1 ≤ t₀ - 1 := by omega
      have hnot_mem : t₀ - 1 ∉ S := Nat.notMem_of_lt_sInf (heq ▸ (by omega : t₀ - 1 < t₀))
      have hlt_i : paNumVertices p (t₀ - 1) ω < i := by
        by_contra hge
        exact hnot_mem ⟨hr1, not_lt.mp hge⟩
      have hsucc := paNumVertices_succ p hr1 ω
      rw [Nat.sub_add_cancel ht₀] at hsucc
      have hstep_le : paNumVertices p t₀ ω ≤ paNumVertices p (t₀ - 1) ω + 1 := by
        rw [hsucc]; split_ifs <;> omega
      have hvi : paNumVertices p t₀ ω = i := by have := ht₀_mem.2; omega
      exact ⟨hit₀, hvi, fun _ ↦ by omega⟩
    · have ht₀_1 : t₀ = 1 := by omega
      subst ht₀_1
      have hvi : paNumVertices p 1 ω = i := by have := ht₀_mem.2; simp at this ⊢; omega
      exact ⟨hit₀, hvi, fun h2 ↦ by omega⟩
  · rintro ⟨hit₀, hvi, hprev⟩
    have ht₀_mem : t₀ ∈ S := ⟨ht₀, hvi.ge⟩
    refine le_antisymm (Nat.sInf_le ht₀_mem) (le_csInf ⟨t₀, ht₀_mem⟩ fun r hr ↦ ?_)
    by_cases ht₀_2 : 2 ≤ t₀
    · have hpr := hprev ht₀_2
      by_contra hlt
      push Not at hlt
      have hmono := paNumVertices_mono (p := p) hr.1 (by omega : r ≤ t₀ - 1) ω
      have := hr.2
      omega
    · have := hr.1; omega

/-- Helper: `{ω | paNumVertices p t ω = k}` is `paFiltration t`-measurable. -/
private lemma measurableSet_paNumVertices_eq (p : ℝ) (t k : ℕ) :
    MeasurableSet[paFiltration t] {ω | paNumVertices p t ω = k} := by
  have heq_fn : (fun ω : PAOmega ↦ (paNumVertices p t ω : ℝ)) =
      fun ω ↦ ((paState p t ω).2 : ℝ) := by ext ω; simp [paNumVertices_def]
  have hfin : FinAdapted (paFiltration t) (fun ω : PAOmega ↦ (paNumVertices p t ω : ℝ)) := by
    rw [heq_fn]; exact (paState_finAdapted p t).comp fun st ↦ (st.2 : ℝ)
  have hset : {ω : PAOmega | paNumVertices p t ω = k} =
      (fun ω ↦ (paNumVertices p t ω : ℝ)) ⁻¹' {(k : ℝ)} := by
    ext ω; simp [Nat.cast_inj]
  rw [hset]
  exact hfin.stronglyMeasurable.measurable (measurableSet_singleton _)

/-- For `1 ≤ i` and `1 ≤ t₀`, `{ω | arrivalTime p i ω = t₀}` is `paFiltration t₀`-measurable. -/
lemma measurableSet_arrivalTime_eq (p : ℝ) {i t₀ : ℕ} (hi : 1 ≤ i) (ht₀ : 1 ≤ t₀) :
    MeasurableSet[paFiltration t₀] {ω | arrivalTime p i ω = t₀} := by
  by_cases hit₀ : i ≤ t₀
  · by_cases ht₀_2 : 2 ≤ t₀
    · have heq : {ω | arrivalTime p i ω = t₀} =
          {ω | paNumVertices p t₀ ω = i} ∩ {ω | paNumVertices p (t₀ - 1) ω = i - 1} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, arrivalTime_eq_iff p hi ht₀ ω, hit₀,
          ht₀_2, forall_true_left, true_and]
      rw [heq]
      exact (measurableSet_paNumVertices_eq p t₀ i).inter
        (paFiltration.mono (Nat.sub_le t₀ 1) _ (measurableSet_paNumVertices_eq p (t₀ - 1) (i - 1)))
    · have heq : {ω | arrivalTime p i ω = t₀} = {ω | paNumVertices p t₀ ω = i} := by
        ext ω
        simp only [Set.mem_ofPred_eq, arrivalTime_eq_iff p hi ht₀ ω, hit₀, ht₀_2,
          IsEmpty.forall_iff, and_true, true_and]
      rw [heq]
      exact measurableSet_paNumVertices_eq p t₀ i
  · have heq : {ω | arrivalTime p i ω = t₀} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, arrivalTime_eq_iff p hi ht₀ ω, hit₀, false_and,
        Set.mem_empty_iff_false]
    rw [heq]
    exact @MeasurableSet.empty PAOmega (paFiltration t₀)

/-- If `(paGraph p s ω).degree i > 0` for `1 ≤ i` and `1 ≤ s`, then `i ≤ arrivalTime p i ω ≤ s`
and `(paGraph p (arrivalTime p i ω) ω).degree i ≤ 2`. -/
lemma arrivalTime_spec_of_degree_pos (p : ℝ) {i s : ℕ} (hi : 1 ≤ i) (hs : 1 ≤ s)
    {ω : PAOmega} (hdeg : 0 < (paGraph p s ω).degree i) :
    i ≤ arrivalTime p i ω ∧ arrivalTime p i ω ≤ s ∧
      (paGraph p (arrivalTime p i ω) ω).degree i ≤ 2 := by
  let S : Set ℕ := {t : ℕ | 1 ≤ t ∧ i ≤ paNumVertices p t ω}
  have hs_mem : s ∈ S := by
    refine ⟨hs, ?_⟩
    by_contra hlt
    push Not at hlt
    have h0 := paGraph_degree_eq_zero_of_notMem p hs ω
      (by simp only [Set.mem_Icc, not_and_or]; exact Or.inr (not_le.mpr hlt))
    omega
  set t₀ := arrivalTime p i ω with ht₀_def
  have ht₀_eq_sInf : t₀ = sInf S := ht₀_def.trans (arrivalTime_def p i ω)
  have ht₀_mem : t₀ ∈ S := ht₀_eq_sInf ▸ Nat.sInf_mem ⟨s, hs_mem⟩
  obtain ⟨hit₀, _, hprev⟩ := (arrivalTime_eq_iff p hi ht₀_mem.1 ω).mp ht₀_def.symm
  refine ⟨hit₀, ht₀_eq_sInf ▸ Nat.sInf_le hs_mem, ?_⟩
  by_cases ht₀_2 : 2 ≤ t₀
  · have hr1 : 1 ≤ t₀ - 1 := by omega
    have hpr := hprev ht₀_2
    have hdeg0 : (paGraph p (t₀ - 1) ω).degree i = 0 :=
      paGraph_degree_eq_zero_of_notMem p hr1 ω
        (by simp only [Set.mem_Icc, not_and_or]; exact Or.inr (by omega))
    have hsucc := paGraph_degree_succ p hr1 i ω
    dsimp only at hsucc
    rw [Nat.sub_add_cancel ht₀_mem.1] at hsucc
    rw [hsucc, hdeg0]
    split_ifs <;> omega
  · have ht₀_1 : t₀ = 1 := by omega
    have hi_1 : i = 1 := by omega
    subst hi_1
    rw [ht₀_1, paGraph_one, Graph.degree_bouquet 1 (Set.finite_singleton 1), Set.ncard_singleton]

/-! ### Arrival Time Concentration (`clus_arxiv.tex:269, 698–701`) -/

/-- Centered Bernoulli step indicators `ω (s, 0) ≤ p` are mutually independent under `paMeasure`. -/
private lemma iIndepFun_bernoulliStep (p : ℝ) :
    iIndepFun (fun (s : ℕ) (ω : PAOmega) ↦ (if ω (s, 0) ≤ p then (1 : ℝ) else 0) - p)
      paMeasure := by
  have hind_coord : iIndepFun (fun (q : ℕ × Fin 4) (ω : PAOmega) ↦ ω q) paMeasure := by
    rw [paMeasure_def]
    exact iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) (by fun_prop)
  have hind_s0 : iIndepFun (fun (s : ℕ) (ω : PAOmega) ↦ ω (s, 0)) paMeasure :=
    hind_coord.precomp fun _ _ h ↦ by simpa using h
  refine hind_s0.comp (fun _ (x : ℝ) ↦ (if x ≤ p then (1 : ℝ) else 0) - p) fun _ ↦ ?_
  exact (Measurable.ite measurableSet_Iic measurable_const measurable_const).sub measurable_const

/-- Bernstein/Bennett tail bound for the sum of `m ≥ 1` Bernoulli(`p`) vertex-step indicators. -/
private lemma bernoulli_sum_bernstein {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {m : ℕ} (hm : 1 ≤ m)
    {ε : ℝ} (hε : 0 ≤ ε) :
    paMeasure.real {ω | ε ≤ ∑ s ∈ Finset.Ico 1 (m + 1),
      ((if ω (s, 0) ≤ p then (1 : ℝ) else 0) - p)} ≤
      Real.exp (-ε ^ 2 / (2 * ((m : ℝ) * p * (1 - p) + ε / 3))) ∧
    paMeasure.real {ω | ε ≤ ∑ s ∈ Finset.Ico 1 (m + 1),
      (p - (if ω (s, 0) ≤ p then (1 : ℝ) else 0))} ≤
      Real.exp (-ε ^ 2 / (2 * ((m : ℝ) * p * (1 - p) + ε / 3))) := by
  let X : ℕ → PAOmega → ℝ := fun s ω ↦ (if ω (s, 0) ≤ p then (1 : ℝ) else 0) - p
  have hindX := iIndepFun_bernoulliStep p
  have hindY : iIndepFun (-X) paMeasure :=
    hindX.comp (fun _ (x : ℝ) ↦ -x) fun _ ↦ measurable_neg
  have hX_meas : ∀ s : ℕ, Measurable (X s) := fun s ↦
    (Measurable.ite ((measurable_pi_apply (s, 0)) measurableSet_Iic)
      measurable_const measurable_const).sub measurable_const
  have hX_memLp : ∀ s : ℕ, MemLp (X s) 2 paMeasure := fun s ↦
    MemLp.of_bound (hX_meas s).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_le]; dsimp [X]; split_ifs <;> constructor <;> linarith)
  have hprob : ∀ s : ℕ, paMeasure.real {ω : PAOmega | ω (s, 0) ≤ p} = p := fun s ↦ by
    have hmap : paMeasure ((fun ω : PAOmega ↦ ω (s, 0)) ⁻¹' Set.Iic p) =
        unitUniform (Set.Iic p) := by
      rw [paMeasure_def, ← Measure.map_apply (measurable_pi_apply (s, 0)) measurableSet_Iic,
        Measure.infinitePi_map_eval]
    change paMeasure.real ((fun ω : PAOmega ↦ ω (s, 0)) ⁻¹' Set.Iic p) = p
    rw [Measure.real, hmap]; exact unitUniform_le_p hp0.le hp1.le
  have hmeanX : ∀ s : ℕ, paMeasure[X s] = 0 := fun s ↦ by
    have hind_eq : (fun ω : PAOmega ↦ if ω (s, 0) ≤ p then (1 : ℝ) else 0) =
        {ω : PAOmega | ω (s, 0) ≤ p}.indicator (fun _ ↦ (1 : ℝ)) := by ext ω; simp [Set.indicator]
    have hm_set : MeasurableSet {ω : PAOmega | ω (s, 0) ≤ p} :=
      (measurable_pi_apply (s, 0)) measurableSet_Iic
    dsimp [X]
    have hint_int : Integrable (fun ω : PAOmega ↦ if ω (s, 0) ≤ p then (1 : ℝ) else 0) paMeasure :=
      (integrable_const (1 : ℝ)).indicator hm_set |> fun h ↦ by rwa [← hind_eq] at h
    rw [integral_sub hint_int (integrable_const p), hind_eq, integral_indicator hm_set,
      setIntegral_const, smul_eq_mul, integral_const, probReal_univ, smul_eq_mul, hprob s]
    ring
  have hmeanY : ∀ s : ℕ, paMeasure[(-X) s] = 0 := fun s ↦ by
    change ∫ ω, -(X s ω) ∂paMeasure = 0
    rw [integral_neg, show ∫ ω, X s ω ∂paMeasure = paMeasure[X s] from rfl, hmeanX s, neg_zero]
  have hsq_eq : ∀ s : ℕ, ∫ ω, X s ω ^ 2 ∂paMeasure = p * (1 - p) := fun s ↦ by
    have hpt : (fun ω : PAOmega ↦ X s ω ^ 2) =
        fun ω ↦ (1 - 2 * p) * (if ω (s, 0) ≤ p then (1 : ℝ) else 0) + p ^ 2 := by
      ext ω; dsimp [X]; split_ifs <;> ring
    have hind_eq : (fun ω : PAOmega ↦ if ω (s, 0) ≤ p then (1 : ℝ) else 0) =
        {ω : PAOmega | ω (s, 0) ≤ p}.indicator (fun _ ↦ (1 : ℝ)) := by ext ω; simp [Set.indicator]
    have hm_set : MeasurableSet {ω : PAOmega | ω (s, 0) ≤ p} :=
      (measurable_pi_apply (s, 0)) measurableSet_Iic
    have hint1 : Integrable (fun ω : PAOmega ↦ if ω (s, 0) ≤ p then (1 : ℝ) else 0) paMeasure := by
      rw [hind_eq]; exact (integrable_const (1 : ℝ)).indicator hm_set
    rw [hpt, integral_add (hint1.const_mul _) (integrable_const _), integral_const_mul,
      hind_eq, integral_indicator hm_set, setIntegral_const, smul_eq_mul,
      integral_const, probReal_univ, smul_eq_mul, hprob s]
    ring
  let I := Finset.Ico 1 (m + 1)
  have hvX : ∑ s ∈ I, ∫ ω, X s ω ^ 2 ∂paMeasure = (m : ℝ) * p * (1 - p) := by
    simp_rw [hsq_eq]; rw [Finset.sum_const, nsmul_eq_mul, show (I.card : ℝ) = m by simp [I]]; ring
  have hvY : ∑ s ∈ I, ∫ ω, (-X) s ω ^ 2 ∂paMeasure = (m : ℝ) * p * (1 - p) := by
    simp only [Pi.neg_apply, neg_sq]; exact hvX
  have hv_pos : 0 < (m : ℝ) * p * (1 - p) := by
    have : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    linarith [mul_pos this (mul_pos hp0 (sub_pos.mpr hp1))]
  have h1 := (hindX.measureReal_sum_ge_le_exp_bennettRate (s := I) (b := (1 : ℝ)) (ε := ε)
    (fun s _ ↦ hX_memLp s) (fun s _ ↦ hmeanX s)
    (fun s _ ↦ ae_of_all _ fun ω ↦ by split_ifs <;> linarith)
    zero_lt_one (hvX ▸ hv_pos) hε).trans
    (exp_neg_bennettRate_le_exp_neg_bernstein zero_lt_one (hvX ▸ hv_pos) hε)
  have h2 := (hindY.measureReal_sum_ge_le_exp_bennettRate (s := I) (b := (1 : ℝ)) (ε := ε)
    (fun s _ ↦ (hX_memLp s).neg) (fun s _ ↦ hmeanY s)
    (fun s _ ↦ ae_of_all _ fun ω ↦ by simp only [Pi.neg_apply]; dsimp [X]; split_ifs <;> linarith)
    zero_lt_one (hvY ▸ hv_pos) hε).trans
    (exp_neg_bennettRate_le_exp_neg_bernstein zero_lt_one (hvY ▸ hv_pos) hε)
  rw [hvX, one_mul] at h1
  rw [hvY, one_mul] at h2
  have hY_sum : ∀ ω : PAOmega, ∑ s ∈ I, (-X) s ω =
      ∑ s ∈ I, (p - (if ω (s, 0) ≤ p then (1 : ℝ) else 0)) := fun ω ↦
    Finset.sum_congr rfl fun s _ ↦ by simp [X]
  simp_rw [hY_sum] at h2
  exact ⟨h1, h2⟩

/-- Helper: for any `r ≥ 2`,
`paMeasure.real {ω | paNumVertices p ⌊2 r / p⌋ ω < r} ≤ exp(-3 r / 14)`. -/
private lemma paNumVertices_floor_lt_tail {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {r : ℕ} (hr2 : 2 ≤ r) :
    paMeasure.real {ω | paNumVertices p (Nat.floor ((2 * (r : ℝ)) / p)) ω < r} ≤
      Real.exp (-(3 / 14 : ℝ) * (r : ℝ)) := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  let T : ℕ := Nat.floor ((2 * (r : ℝ)) / p)
  have hT_gt : (2 * (r : ℝ)) / p - 1 < (T : ℝ) := Nat.sub_one_lt_floor _
  have hT_le : (T : ℝ) ≤ (2 * (r : ℝ)) / p := Nat.floor_le (by positivity)
  have hT4 : 4 ≤ T := by
    have h3 : (3 : ℝ) < (T : ℝ) := by
      have : (4 : ℝ) ≤ (2 * (r : ℝ)) / p := by
        rw [le_div_iff₀ hp0]; nlinarith [show (2 : ℝ) ≤ r from Nat.cast_le.mpr hr2]
      linarith
    have h3_nat : 3 < T := Nat.cast_lt.mp h3
    omega
  let m : ℕ := T - 1
  have hm1 : 1 ≤ m := by omega
  have hm_real : (m : ℝ) = (T : ℝ) - 1 := by
    dsimp [m]; rw [Nat.cast_sub (by omega : 1 ≤ T)]; simp
  have hm_succ : m + 1 = T := Nat.sub_add_cancel (by omega)
  have hsub : {ω | paNumVertices p T ω < r} ⊆
      {ω | (r : ℝ) ≤ ∑ s ∈ Finset.Ico 1 (m + 1),
        (p - (if ω (s, 0) ≤ p then (1 : ℝ) else 0))} := by
    intro ω hω
    change paNumVertices p T ω < r at hω
    change (r : ℝ) ≤ ∑ s ∈ Finset.Ico 1 (m + 1), (p - if ω (s, 0) ≤ p then (1 : ℝ) else 0)
    have hsum_eq := paNumVertices_eq_one_add_sum p (by omega : 1 ≤ T) ω
    rw [hm_succ]
    have hsum_le : (∑ s ∈ Finset.Ico 1 T, if ω (s, 0) ≤ p then (1 : ℝ) else 0) ≤ (r : ℝ) - 2 := by
      have hnat : ∑ s ∈ Finset.Ico 1 T, (if ω (s, 0) ≤ p then (1 : ℕ) else 0) ≤ r - 2 := by omega
      have hcast : ((∑ s ∈ Finset.Ico 1 T, if ω (s, 0) ≤ p then (1 : ℕ) else 0 : ℕ) : ℝ) ≤
          ((r - 2 : ℕ) : ℝ) := Nat.cast_le.mpr hnat
      rw [Nat.cast_sum, Nat.cast_sub hr2] at hcast
      convert hcast using 2 with s _
      split_ifs <;> simp
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      show ((Finset.Ico 1 T).card : ℝ) = m by simp [m, hm_real]]
    have hmp : 2 * (r : ℝ) - 2 * p < (m : ℝ) * p := by
      have h1 : (2 * (r : ℝ)) / p - 2 < (m : ℝ) := by linarith
      have h2 := mul_lt_mul_of_pos_right h1 hp0
      have h3 : ((2 * (r : ℝ)) / p - 2) * p = 2 * (r : ℝ) - 2 * p := by field_simp [hp0.ne']
      linarith
    linarith
  have hbern := (bernoulli_sum_bernstein hp0 hp1 hm1 hr_pos.le).2
  have hv_le : (m : ℝ) * p * (1 - p) ≤ 2 * (r : ℝ) := by
    have h1 : (m : ℝ) * p ≤ 2 * (r : ℝ) := (le_div_iff₀ hp0).mp (by linarith)
    nlinarith [show 0 < 1 - p by linarith]
  have hexp_le : -(r : ℝ) ^ 2 / (2 * ((m : ℝ) * p * (1 - p) + (r : ℝ) / 3)) ≤
      -(3 / 14 : ℝ) * (r : ℝ) := by
    have hden_pos : 0 < 2 * ((m : ℝ) * p * (1 - p) + (r : ℝ) / 3) := by positivity
    rw [neg_div, neg_mul, neg_le_neg_iff]
    calc (3 / 14 : ℝ) * (r : ℝ) = (r : ℝ) ^ 2 / ((14 / 3) * (r : ℝ)) := by
          field_simp [hr_pos.ne']
      _ ≤ (r : ℝ) ^ 2 / (2 * ((m : ℝ) * p * (1 - p) + (r : ℝ) / 3)) :=
          div_le_div_of_nonneg_left (sq_nonneg _) hden_pos (by linarith)
  exact (measureReal_mono hsub).trans (hbern.trans (Real.exp_le_exp.mpr hexp_le))

/-- Exponential upper and lower tail bounds for the arrival time `arrivalTime p n` around `n / p`
(`clus_arxiv.tex:269, 698`). -/
theorem arrivalTime_tail_bound {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ c : ℝ, 0 < c ∧
      (∀ n : ℕ, 1 ≤ n →
        paMeasure.real {ω | (2 * (n : ℝ)) / p < (arrivalTime p n ω : ℝ)} ≤
          Real.exp (-c * (n : ℝ))) ∧
      (∀ n : ℕ, 2 ≤ n →
        paMeasure.real {ω | (arrivalTime p n ω : ℝ) < (n : ℝ) / (2 * p)} ≤
          Real.exp (-c * (n : ℝ))) := by
  let c : ℝ := min (3 / 14) (3 * p ^ 2 / 16)
  have hc : 0 < c := lt_min (by norm_num) (by positivity)
  have hupper : ∀ n : ℕ, 1 ≤ n →
      paMeasure.real {ω | (2 * (n : ℝ)) / p < (arrivalTime p n ω : ℝ)} ≤
        Real.exp (-c * (n : ℝ)) := by
    intro n hn
    by_cases hn1 : n = 1
    · subst hn1
      have hempty : {ω | (2 * ((1 : ℕ) : ℝ)) / p < (arrivalTime p 1 ω : ℝ)} = ∅ := by
        ext ω
        simp only [arrivalTime_one, Nat.cast_one, mul_one, Set.mem_ofPred_eq,
          Set.mem_empty_iff_false, iff_false, not_lt]
        rw [le_div_iff₀ hp0]; linarith
      rw [hempty, measureReal_empty]; exact (Real.exp_pos _).le
    have hn2 : 2 ≤ n := by omega
    let T := Nat.floor ((2 * (n : ℝ)) / p)
    have hT_le : (T : ℝ) ≤ (2 * (n : ℝ)) / p := Nat.floor_le (by positivity)
    have hsub : {ω | (2 * (n : ℝ)) / p < (arrivalTime p n ω : ℝ)} ⊆
        {ω | paNumVertices p T ω < n} := by
      intro ω hω
      have hT_lt : T < arrivalTime p n ω := Nat.cast_lt.mp (hT_le.trans_lt hω)
      rw [arrivalTime_def] at hT_lt
      let S : Set ℕ := {t : ℕ | 1 ≤ t ∧ n ≤ paNumVertices p t ω}
      change T < sInf S at hT_lt
      have hT_not : T ∉ S := Nat.notMem_of_lt_sInf hT_lt
      have hT1 : 1 ≤ T := by
        have h1 : (1 : ℝ) ≤ (2 * (n : ℝ)) / p := by
          rw [le_div_iff₀ hp0]; nlinarith [show (2 : ℝ) ≤ n from Nat.cast_le.mpr hn2]
        exact Nat.le_floor (by exact_mod_cast h1)
      by_contra hge; exact hT_not ⟨hT1, not_lt.mp hge⟩
    have hc_le : c ≤ 3 / 14 := min_le_left _ _
    exact (measureReal_mono hsub).trans ((paNumVertices_floor_lt_tail hp0 hp1 hn2).trans
      (Real.exp_le_exp.mpr (by nlinarith [show (0 : ℝ) < n from Nat.cast_pos.mpr hn])))
  refine ⟨c, hc, hupper, ?_⟩
  intro n hn2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let NeverReached : Set PAOmega := {ω | ∀ t : ℕ, 1 ≤ t → paNumVertices p t ω < n}
  have hnever_zero : paMeasure.real NeverReached = 0 := by
    refine le_antisymm ?_ measureReal_nonneg
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    rw [zero_add]
    obtain ⟨k, hk⟩ := exists_nat_gt (-Real.log δ / ((3 / 14 : ℝ) * (n : ℝ)))
    let K := max 1 k
    have hK1 : 1 ≤ K := le_max_left 1 k
    have hKn2 : 2 ≤ n * K := by nlinarith
    let TK := Nat.floor ((2 * ((n * K : ℕ) : ℝ)) / p)
    have hTK1 : 1 ≤ TK := by
      have h1 : (1 : ℝ) ≤ (2 * ((n * K : ℕ) : ℝ)) / p := by
        rw [le_div_iff₀ hp0]; nlinarith [show (2 : ℝ) ≤ (n * K : ℕ) from Nat.cast_le.mpr hKn2]
      exact Nat.le_floor (by exact_mod_cast h1)
    have hsubK : NeverReached ⊆ {ω | paNumVertices p TK ω < n * K} := fun ω hω ↦
      (hω TK hTK1).trans_le (Nat.le_mul_of_pos_right n hK1)
    have hexp_delta : Real.exp (-(3 / 14 : ℝ) * ((n * K : ℕ) : ℝ)) ≤ δ := by
      rw [← Real.exp_log hδ, Real.exp_le_exp]
      have h1 : -Real.log δ < (3 / 14 : ℝ) * (n : ℝ) * (k : ℝ) := by
        have := (div_lt_iff₀ (by positivity : 0 < (3 / 14 : ℝ) * (n : ℝ))).mp hk; linarith
      have hk_le : (k : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (le_max_right 1 k)
      rw [Nat.cast_mul]; nlinarith
    exact (measureReal_mono hsubK).trans
      ((paNumVertices_floor_lt_tail hp0 hp1 hKn2).trans hexp_delta)
  let T : ℕ := Nat.floor ((n : ℝ) / (2 * p))
  have hT_le : (T : ℝ) ≤ (n : ℝ) / (2 * p) := Nat.floor_le (by positivity)
  by_cases hT2 : 2 ≤ T
  · let m : ℕ := T - 1
    have hm1 : 1 ≤ m := by omega
    have hm_real : (m : ℝ) = (T : ℝ) - 1 := by
      dsimp [m]; rw [Nat.cast_sub (by omega : 1 ≤ T)]; simp
    have hm_succ : m + 1 = T := Nat.sub_add_cancel (by omega)
    let ε : ℝ := (p / 2) * (n : ℝ)
    have hε : 0 ≤ ε := by positivity
    have hsub : {ω | (arrivalTime p n ω : ℝ) < (n : ℝ) / (2 * p)} ⊆
        NeverReached ∪ {ω | ε ≤ ∑ s ∈ Finset.Ico 1 (m + 1),
          ((if ω (s, 0) ≤ p then (1 : ℝ) else 0) - p)} := by
      intro ω hω
      by_cases hnever : ω ∈ NeverReached
      · exact Or.inl hnever
      right
      change ε ≤ ∑ s ∈ Finset.Ico 1 (m + 1), ((if ω (s, 0) ≤ p then (1 : ℝ) else 0) - p)
      simp only [NeverReached, Set.mem_ofPred_eq, not_forall, not_lt] at hnever
      obtain ⟨r, hr1, hrn⟩ := hnever
      have ht₀_mem : arrivalTime p n ω ∈ {t : ℕ | 1 ≤ t ∧ n ≤ paNumVertices p t ω} :=
        (arrivalTime_def p n ω).symm ▸ Nat.sInf_mem ⟨r, hr1, hrn⟩
      have hnum_ge : n ≤ paNumVertices p T ω :=
        ht₀_mem.2.trans (paNumVertices_mono (p := p) ht₀_mem.1 (Nat.le_floor hω.le) ω)
      have hsum_eq := paNumVertices_eq_one_add_sum p (by omega : 1 ≤ T) ω
      have hsum_ge : (n : ℝ) - 1 ≤ ∑ s ∈ Finset.Ico 1 T, if ω (s, 0) ≤ p then (1 : ℝ) else 0 := by
        have hnat : n - 1 ≤ ∑ s ∈ Finset.Ico 1 T, (if ω (s, 0) ≤ p then (1 : ℕ) else 0) := by omega
        have hcast : ((n - 1 : ℕ) : ℝ) ≤
            ((∑ s ∈ Finset.Ico 1 T, if ω (s, 0) ≤ p then (1 : ℕ) else 0 : ℕ) : ℝ) :=
          Nat.cast_le.mpr hnat
        rw [Nat.cast_sum, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hcast
        convert hcast using 2 with s _
        split_ifs <;> simp
      rw [hm_succ, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        show ((Finset.Ico 1 T).card : ℝ) = m by simp [m, hm_real]]
      have hmp : (m : ℝ) * p ≤ (n : ℝ) / 2 - p := by
        have h1 : (m : ℝ) ≤ (n : ℝ) / (2 * p) - 1 := by linarith
        have h2 := mul_le_mul_of_nonneg_right h1 hp0.le
        have h3 : ((n : ℝ) / (2 * p) - 1) * p = (n : ℝ) / 2 - p := by field_simp [hp0.ne']
        linarith
      have hn2_real : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn2
      dsimp [ε]; nlinarith
    have hbern := (bernoulli_sum_bernstein hp0 hp1 hm1 hε).1
    have hmp : (m : ℝ) * p ≤ (n : ℝ) / 2 := by
      have := mul_le_mul_of_nonneg_right (by linarith : (m : ℝ) ≤ (n : ℝ) / (2 * p)) hp0.le
      have h2 : ((n : ℝ) / (2 * p)) * p = (n : ℝ) / 2 := by field_simp [hp0.ne']
      linarith
    have hv_le : (m : ℝ) * p * (1 - p) ≤ (n : ℝ) / 2 := by nlinarith [show 0 < 1 - p by linarith]
    have hexp_le : -ε ^ 2 / (2 * ((m : ℝ) * p * (1 - p) + ε / 3)) ≤ -c * (n : ℝ) := by
      have hden_pos : 0 < 2 * ((m : ℝ) * p * (1 - p) + ε / 3) := by positivity
      have hc_bound : c * (n : ℝ) ≤ (3 * p ^ 2 / 16) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hn_pos.le
      rw [neg_div, neg_mul, neg_le_neg_iff]
      refine hc_bound.trans ?_
      calc (3 * p ^ 2 / 16) * (n : ℝ) = ε ^ 2 / ((4 / 3) * (n : ℝ)) := by
            dsimp [ε]; field_simp [hn_pos.ne']; ring
        _ ≤ ε ^ 2 / (2 * ((m : ℝ) * p * (1 - p) + ε / 3)) :=
            div_le_div_of_nonneg_left (sq_nonneg _) hden_pos (by dsimp [ε]; nlinarith)
    calc paMeasure.real {ω | (arrivalTime p n ω : ℝ) < (n : ℝ) / (2 * p)}
        ≤ paMeasure.real NeverReached +
            paMeasure.real {ω | ε ≤ ∑ s ∈ Finset.Ico 1 (m + 1),
              ((if ω (s, 0) ≤ p then (1 : ℝ) else 0) - p)} :=
          (measureReal_mono hsub).trans (measureReal_union_le _ _)
      _ ≤ 0 + Real.exp (-c * (n : ℝ)) := by
          rw [hnever_zero]; linarith [hbern.trans (Real.exp_le_exp.mpr hexp_le)]
      _ = Real.exp (-c * (n : ℝ)) := zero_add _
  · have hsub : {ω | (arrivalTime p n ω : ℝ) < (n : ℝ) / (2 * p)} ⊆ NeverReached := by
      intro ω hω r hr1
      by_contra hlt
      push Not at hlt
      have ht₀_mem : arrivalTime p n ω ∈ {t : ℕ | 1 ≤ t ∧ n ≤ paNumVertices p t ω} :=
        (arrivalTime_def p n ω).symm ▸ Nat.sInf_mem ⟨r, hr1, hlt⟩
      have ht₀_ge2 : 2 ≤ arrivalTime p n ω :=
        hn2.trans (ht₀_mem.2.trans (paNumVertices_le p ht₀_mem.1 ω))
      have ht₀_le : arrivalTime p n ω ≤ T := Nat.le_floor hω.le
      omega
    rw [le_antisymm ((measureReal_mono hsub).trans hnever_zero.le) measureReal_nonneg]
    exact (Real.exp_pos _).le

/-- Inverse `(p / 2)`-moment bound `∑_{s=1}^t ℙ(T_n = s) / s^{p/2} ≤ C n^{-p/2}`
(`\label{eq:exptaub}`, `clus_arxiv.tex:699–701`). -/
theorem arrivalTime_inv_pow_sum_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ n t : ℕ, 1 ≤ n →
      ∑ s ∈ Finset.Icc 1 t,
        paMeasure.real {ω | arrivalTime p n ω = s} / (s : ℝ) ^ (p / 2) ≤
        C * (n : ℝ) ^ (-p / 2) := by
  obtain ⟨c, hc, _, hlower⟩ := arrivalTime_tail_bound hp0 hp1
  let C : ℝ := 1 + 1 / c + (2 * p) ^ (p / 2)
  refine ⟨C, by positivity, ?_⟩
  intro n t hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hp2_pos : 0 < p / 2 := by linarith
  have hprob_le : ∀ E : Set PAOmega, paMeasure.real E ≤ 1 := fun E ↦
    (measureReal_mono (Set.subset_univ E)).trans_eq probReal_univ
  let I_lo : Finset ℕ := (Finset.Icc 1 t).filter fun s : ℕ ↦ (s : ℝ) < (n : ℝ) / (2 * p)
  let I_hi : Finset ℕ := (Finset.Icc 1 t).filter fun s : ℕ ↦ ¬ (s : ℝ) < (n : ℝ) / (2 * p)
  have hsplit : ∑ s ∈ Finset.Icc 1 t,
        paMeasure.real {ω | arrivalTime p n ω = s} / (s : ℝ) ^ (p / 2) =
      (∑ s ∈ I_lo, paMeasure.real {ω | arrivalTime p n ω = s} / (s : ℝ) ^ (p / 2)) +
      (∑ s ∈ I_hi, paMeasure.real {ω | arrivalTime p n ω = s} / (s : ℝ) ^ (p / 2)) :=
    (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 t)
      (fun s : ℕ ↦ (s : ℝ) < (n : ℝ) / (2 * p)) _).symm
  rw [hsplit]
  have hdisj : (Finset.Icc 1 t : Set ℕ).PairwiseDisjoint
      (fun s ↦ {ω | arrivalTime p n ω = s}) := by
    intro s₁ _ s₂ _ hne
    rw [Function.onFun, Set.disjoint_left]; intro ω h1 h2; exact hne (h1.symm.trans h2)
  have hmeas : ∀ s ∈ Finset.Icc 1 t, MeasurableSet {ω | arrivalTime p n ω = s} := fun s hs ↦
    paFiltration.le s _ (measurableSet_arrivalTime_eq p hn (Finset.mem_Icc.mp hs).1)
  have hlo_bound : ∑ s ∈ I_lo,
      paMeasure.real {ω | arrivalTime p n ω = s} / (s : ℝ) ^ (p / 2) ≤
      (1 + 1 / c) * (n : ℝ) ^ (-p / 2) := by
    have hterm : ∀ s ∈ I_lo,
        paMeasure.real {ω | arrivalTime p n ω = s} / (s : ℝ) ^ (p / 2) ≤
          paMeasure.real {ω | arrivalTime p n ω = s} := fun s hs ↦
      div_le_self measureReal_nonneg (Real.one_le_rpow
        (Nat.one_le_cast.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1) hp2_pos.le)
    have hunion_sub : (⋃ s ∈ I_lo, {ω | arrivalTime p n ω = s}) ⊆
        {ω | (arrivalTime p n ω : ℝ) < (n : ℝ) / (2 * p)} := by
      intro ω hωs
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hωs
      rcases hωs with ⟨s, hs_mem, rfl⟩
      exact (Finset.mem_filter.mp hs_mem).2
    have htail : paMeasure.real {ω | (arrivalTime p n ω : ℝ) < (n : ℝ) / (2 * p)} ≤
        (1 + 1 / c) * (n : ℝ) ^ (-p / 2) := by
      by_cases hn1 : n = 1
      · subst hn1
        have h1_le : (1 : ℝ) ≤ 1 + 1 / c := by linarith [show 0 < 1 / c by positivity]
        calc paMeasure.real {ω | (arrivalTime p 1 ω : ℝ) < ((1 : ℕ) : ℝ) / (2 * p)}
            ≤ 1 := hprob_le _
          _ ≤ (1 + 1 / c) * ((1 : ℕ) : ℝ) ^ (-p / 2) := by
              simp only [Nat.cast_one, Real.one_rpow, mul_one]; exact h1_le
      · have hn2 : 2 ≤ n := by omega
        have hexp_np : Real.exp (-c * (n : ℝ)) ≤ (1 / c) * (n : ℝ) ^ (-p / 2) := by
          have hnp_le : (n : ℝ) ^ (p / 2) ≤ (n : ℝ) :=
            (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn) (by linarith)).trans_eq
              (Real.rpow_one _)
          have hexp_c : c * (n : ℝ) ≤ Real.exp (c * (n : ℝ)) :=
            (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
          rw [show (-p / 2 : ℝ) = -(p / 2) by ring, Real.rpow_neg hn_pos.le, one_div,
            inv_mul_eq_div, le_div_iff₀ hc]
          calc Real.exp (-c * (n : ℝ)) * c
              = c * Real.exp (-c * (n : ℝ)) := mul_comm _ _
            _ ≤ ((n : ℝ) ^ (p / 2))⁻¹ := by
                rw [le_inv_comm₀ (by positivity) (Real.rpow_pos_of_pos hn_pos _)]
                calc (n : ℝ) ^ (p / 2) ≤ (n : ℝ) := hnp_le
                  _ ≤ (c * (n : ℝ)) * c⁻¹ := by field_simp [hc.ne']; exact le_rfl
                  _ ≤ Real.exp (c * (n : ℝ)) * c⁻¹ :=
                      mul_le_mul_of_nonneg_right hexp_c (by positivity)
                  _ = (c * Real.exp (-c * (n : ℝ)))⁻¹ := by
                      rw [mul_inv, ← Real.exp_neg, neg_mul, mul_comm]; ring
        exact (hlower n hn2).trans (hexp_np.trans (mul_le_mul_of_nonneg_right
          (by linarith) (Real.rpow_nonneg hn_pos.le _)))
    calc ∑ s ∈ I_lo, paMeasure.real {ω | arrivalTime p n ω = s} / (s : ℝ) ^ (p / 2)
        ≤ ∑ s ∈ I_lo, paMeasure.real {ω | arrivalTime p n ω = s} := Finset.sum_le_sum hterm
      _ = paMeasure.real (⋃ s ∈ I_lo, {ω | arrivalTime p n ω = s}) :=
          (measureReal_biUnion_finset (hdisj.subset (Finset.filter_subset _ _))
            (fun s hs ↦ hmeas s (Finset.filter_subset _ _ hs))).symm
      _ ≤ paMeasure.real {ω | (arrivalTime p n ω : ℝ) < (n : ℝ) / (2 * p)} :=
          measureReal_mono hunion_sub
      _ ≤ (1 + 1 / c) * (n : ℝ) ^ (-p / 2) := htail
  have hhi_bound : ∑ s ∈ I_hi,
      paMeasure.real {ω | arrivalTime p n ω = s} / (s : ℝ) ^ (p / 2) ≤
      (2 * p) ^ (p / 2) * (n : ℝ) ^ (-p / 2) := by
    have hterm : ∀ s ∈ I_hi,
        paMeasure.real {ω | arrivalTime p n ω = s} / (s : ℝ) ^ (p / 2) ≤
          paMeasure.real {ω | arrivalTime p n ω = s} *
            ((2 * p) ^ (p / 2) * (n : ℝ) ^ (-p / 2)) := by
      intro s hs
      have hs_pos : (0 : ℝ) < s :=
        Nat.cast_pos.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1
      have hpow_ge : ((n : ℝ) / (2 * p)) ^ (p / 2) ≤ (s : ℝ) ^ (p / 2) :=
        Real.rpow_le_rpow (by positivity) (not_lt.mp (Finset.mem_filter.mp hs).2) hp2_pos.le
      rw [Real.div_rpow hn_pos.le (by positivity)] at hpow_ge
      rw [div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
      rw [show (-p / 2 : ℝ) = -(p / 2) by ring, Real.rpow_neg hn_pos.le,
        ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hn_pos _), mul_comm,
        ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hs_pos _)]
      exact ((div_le_iff₀ (Real.rpow_pos_of_pos (by positivity) _)).mp hpow_ge).trans_eq
        (mul_comm _ _)
    calc ∑ s ∈ I_hi, paMeasure.real {ω | arrivalTime p n ω = s} / (s : ℝ) ^ (p / 2)
        ≤ ∑ s ∈ I_hi, paMeasure.real {ω | arrivalTime p n ω = s} *
            ((2 * p) ^ (p / 2) * (n : ℝ) ^ (-p / 2)) := Finset.sum_le_sum hterm
      _ = (∑ s ∈ I_hi, paMeasure.real {ω | arrivalTime p n ω = s}) *
            ((2 * p) ^ (p / 2) * (n : ℝ) ^ (-p / 2)) := by rw [← Finset.sum_mul]
      _ ≤ 1 * ((2 * p) ^ (p / 2) * (n : ℝ) ^ (-p / 2)) := by
          rw [← measureReal_biUnion_finset (hdisj.subset (Finset.filter_subset _ _))
            (fun s hs ↦ hmeas s (Finset.filter_subset _ _ hs))]
          exact mul_le_mul_of_nonneg_right (hprob_le _) (by positivity)
      _ = (2 * p) ^ (p / 2) * (n : ℝ) ^ (-p / 2) := one_mul _
  dsimp [C]
  linarith [show (1 + 1 / c + (2 * p) ^ (p / 2)) * (n : ℝ) ^ (-p / 2) =
    (1 + 1 / c) * (n : ℝ) ^ (-p / 2) + (2 * p) ^ (p / 2) * (n : ℝ) ^ (-p / 2) by ring]

end Papers.arxiv_1901_02486

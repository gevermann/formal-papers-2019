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

public import Papers.arxiv_1901_02486.TriangleMoments

/-!
# Single- and Double-Arrival Inverse `(p / 2)`-Moment Bounds

This module proves the single- and double-arrival inverse `(p / 2)`-moment bounds
(`sum_inv_pow_numVertices_add_le`, `sum_inv_pow_two_numVertices_le`, `\label{eq:exptaub}`) for
Section 4 (`clus_arxiv.tex:698–772`) of Alves–Ribeiro–Sanchis (`arXiv:1901.02486v1`).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Graph Function BigOperators

namespace Papers.arxiv_1901_02486

/-- Helper: `paMeasure.real {ω | paNumVertices p s ω = m} ≤
(1 / p) * paMeasure.real {ω | arrivalTime p (m + 1) ω = s + 1}` for `1 ≤ s`, `1 ≤ m`,
`0 < p < 1`. -/
private lemma measureReal_numVertices_eq_le_arrivalTime {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {s m : ℕ} (hs : 1 ≤ s) (hm : 1 ≤ m) :
    paMeasure.real {ω | paNumVertices p s ω = m} ≤
      (1 / p) * paMeasure.real {ω | arrivalTime p (m + 1) ω = s + 1} := by
  let E : Set PAOmega := {ω | paNumVertices p s ω = m}
  have hE_meas : MeasurableSet[paFiltration s] E := by
    have hfin : SimpleAdapted (paFiltration s) (fun ω : PAOmega ↦ (paNumVertices p s ω : ℝ)) := by
      have heq : (fun ω : PAOmega ↦ (paNumVertices p s ω : ℝ)) =
          fun ω ↦ ((paState p s ω).2 : ℝ) := by ext ω; rw [paNumVertices_def]
      rw [heq]; exact (paState_simpleAdapted p s).comp fun st ↦ (st.2 : ℝ)
    have heq : E = (fun ω ↦ (paNumVertices p s ω : ℝ)) ⁻¹' {(m : ℝ)} := by
      ext ω; simp [E, Nat.cast_inj]
    rw [heq]; exact hfin.stronglyMeasurable.measurable (measurableSet_singleton _)
  have hfac := paMeasure_inter_step4_future s hE_meas (measurableSet_Iic (a := p))
    MeasurableSet.univ MeasurableSet.univ MeasurableSet.univ
    (@MeasurableSet.univ PAOmega (futureSigma (s + 1)))
  have hiic : unitUniform.real (Set.Iic p) = p := unitUniform_le_p hp0.le hp1.le
  simp only [Set.mem_univ, Set.ofPred_true, Set.inter_univ, probReal_univ, mul_one, hiic] at hfac
  have hsub : E ∩ {ω | ω (s, 0) ≤ p} ⊆ {ω | arrivalTime p (m + 1) ω = s + 1} := by
    rintro ω ⟨hEω, hcω⟩
    simp only [E, Set.mem_ofPred_eq] at hEω hcω ⊢
    rw [arrivalTime_eq_iff p (by omega : 1 ≤ m + 1) (by omega : 1 ≤ s + 1) ω]
    have hsucc : paNumVertices p (s + 1) ω = m + 1 := by
      rw [paNumVertices_succ p hs ω, ite_eq_left hcω, hEω]
    refine ⟨?_, hsucc, fun _ ↦ by simpa using hEω⟩
    exact hsucc ▸ paNumVertices_le p (by omega : 1 ≤ s + 1) ω
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hp0, ← hfac]
  exact measureReal_mono hsub

/-- Single-arrival inverse `(p / 2)`-moment bound over `s ∈ Finset.Ico 1 t`
(`\label{eq:exptaub}`). -/
theorem sum_inv_pow_numVertices_add_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t d v : ℕ), 2 ≤ t → d ≤ 5 → 1 ≤ v →
      ∑ s ∈ Finset.Ico 1 t,
        (s : ℝ) ^ (-p / 2) * paMeasure.real {ω | paNumVertices p s ω + d = v + 2} ≤
        C * (v : ℝ) ^ (-p / 2) := by
  obtain ⟨C₀, hC₀, h_arr⟩ := arrivalTime_inv_pow_sum_le hp0 hp1
  refine ⟨(12 ^ (p / 2) / p) * C₀, by positivity, ?_⟩
  intro t d v ht hd hv
  by_cases hdv : v + 2 ≤ d
  · have hemp : ∀ s ∈ Finset.Ico 1 t,
        paMeasure.real {ω | paNumVertices p s ω + d = v + 2} = 0 := by
      intro s hs
      have hs1 : 1 ≤ s := (Finset.mem_Ico.mp hs).1
      have hset : {ω : PAOmega | paNumVertices p s ω + d = v + 2} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        have := paNumVertices_pos p hs1 ω
        omega
      rw [hset]; simp
    calc ∑ s ∈ Finset.Ico 1 t,
          (s : ℝ) ^ (-p / 2) * paMeasure.real {ω | paNumVertices p s ω + d = v + 2}
        = 0 := Finset.sum_eq_zero fun s hs ↦ by rw [hemp s hs, mul_zero]
      _ ≤ ((12 ^ (p / 2) / p) * C₀) * (v : ℝ) ^ (-p / 2) := by positivity
  · have hdv_lt : d < v + 2 := Nat.lt_of_not_le hdv
    let m : ℕ := v + 2 - d
    have hm1 : 1 ≤ m := by dsimp [m]; omega
    have hshift : ∑ s ∈ Finset.Ico 1 t,
          (s : ℝ) ^ (-p / 2) * paMeasure.real {ω | paNumVertices p s ω + d = v + 2} ≤
        (2 ^ (p / 2) / p) *
          ∑ r ∈ Finset.Icc 1 t,
            paMeasure.real {ω | arrivalTime p (m + 1) ω = r} / (r : ℝ) ^ (p / 2) := by
      have hterm : ∀ s ∈ Finset.Ico 1 t,
          (s : ℝ) ^ (-p / 2) * paMeasure.real {ω | paNumVertices p s ω + d = v + 2} ≤
            (2 ^ (p / 2) / p) *
              (paMeasure.real {ω | arrivalTime p (m + 1) ω = s + 1} /
                ((s + 1 : ℕ) : ℝ) ^ (p / 2)) := by
        intro s hs
        have hs1 : 1 ≤ s := (Finset.mem_Ico.mp hs).1
        have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
        have heq_set : {ω | paNumVertices p s ω + d = v + 2} =
            {ω | paNumVertices p s ω = m} := by
          ext ω; simp only [Set.mem_ofPred_eq]; dsimp [m]; omega
        rw [heq_set]
        have hprob := measureReal_numVertices_eq_le_arrivalTime hp0 hp1 hs1 hm1
        have hs1_le : ((s + 1 : ℕ) : ℝ) ^ (p / 2) ≤ 2 ^ (p / 2) * (s : ℝ) ^ (p / 2) := by
          have h2s : ((s + 1 : ℕ) : ℝ) ≤ 2 * (s : ℝ) := by
            push_cast; linarith [show (1 : ℝ) ≤ s by exact_mod_cast hs1]
          calc ((s + 1 : ℕ) : ℝ) ^ (p / 2) ≤ (2 * (s : ℝ)) ^ (p / 2) :=
                Real.rpow_le_rpow (by positivity) h2s (by linarith)
            _ = 2 ^ (p / 2) * (s : ℝ) ^ (p / 2) := Real.mul_rpow zero_le_two hs_pos.le
        have hpow : (s : ℝ) ^ (-p / 2) ≤ 2 ^ (p / 2) / ((s + 1 : ℕ) : ℝ) ^ (p / 2) := by
          rw [show (-p / 2 : ℝ) = -(p / 2) by ring, Real.rpow_neg hs_pos.le,
            le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) _)]
          calc ((s : ℝ) ^ (p / 2))⁻¹ * ((s + 1 : ℕ) : ℝ) ^ (p / 2)
              ≤ ((s : ℝ) ^ (p / 2))⁻¹ * (2 ^ (p / 2) * (s : ℝ) ^ (p / 2)) :=
                mul_le_mul_of_nonneg_left hs1_le (by positivity)
            _ = 2 ^ (p / 2) := by
                field_simp [(Real.rpow_pos_of_pos hs_pos (p / 2)).ne']
        calc (s : ℝ) ^ (-p / 2) * paMeasure.real {ω | paNumVertices p s ω = m}
            ≤ (2 ^ (p / 2) / ((s + 1 : ℕ) : ℝ) ^ (p / 2)) *
                ((1 / p) * paMeasure.real {ω | arrivalTime p (m + 1) ω = s + 1}) :=
              mul_le_mul hpow hprob measureReal_nonneg (by positivity)
          _ = (2 ^ (p / 2) / p) *
                (paMeasure.real {ω | arrivalTime p (m + 1) ω = s + 1} /
                  ((s + 1 : ℕ) : ℝ) ^ (p / 2)) := by ring
      have hreidx : ∑ s ∈ Finset.Ico 1 t,
            paMeasure.real {ω | arrivalTime p (m + 1) ω = s + 1} /
              ((s + 1 : ℕ) : ℝ) ^ (p / 2) ≤
          ∑ r ∈ Finset.Icc 1 t,
            paMeasure.real {ω | arrivalTime p (m + 1) ω = r} / (r : ℝ) ^ (p / 2) := by
        let f : ℕ → ℝ := fun r ↦
          paMeasure.real {ω | arrivalTime p (m + 1) ω = r} / (r : ℝ) ^ (p / 2)
        have hico_eq : Finset.Ico (1 + 1) (t + 1) = Finset.Icc 2 t := by
          ext r; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
        have hmap : ∑ s ∈ Finset.Ico 1 t, f (s + 1) = ∑ r ∈ Finset.Icc 2 t, f r := by
          rw [Finset.sum_Ico_add' f 1 t 1, hico_eq]
        rw [hmap]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun r hr ↦ Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hr).1; omega,
            (Finset.mem_Icc.mp hr).2⟩)
          (fun _ _ _ ↦ by dsimp [f]; positivity)
      calc ∑ s ∈ Finset.Ico 1 t,
            (s : ℝ) ^ (-p / 2) * paMeasure.real {ω | paNumVertices p s ω + d = v + 2}
          ≤ ∑ s ∈ Finset.Ico 1 t, (2 ^ (p / 2) / p) *
              (paMeasure.real {ω | arrivalTime p (m + 1) ω = s + 1} /
                ((s + 1 : ℕ) : ℝ) ^ (p / 2)) := Finset.sum_le_sum hterm
        _ = (2 ^ (p / 2) / p) * ∑ s ∈ Finset.Ico 1 t,
              paMeasure.real {ω | arrivalTime p (m + 1) ω = s + 1} /
                ((s + 1 : ℕ) : ℝ) ^ (p / 2) := (Finset.mul_sum _ _ _).symm
        _ ≤ (2 ^ (p / 2) / p) * ∑ r ∈ Finset.Icc 1 t,
              paMeasure.real {ω | arrivalTime p (m + 1) ω = r} / (r : ℝ) ^ (p / 2) :=
            mul_le_mul_of_nonneg_left hreidx (by positivity)
    have hv_le_m : (v : ℝ) ≤ 6 * ((m + 1 : ℕ) : ℝ) := by
      have : v ≤ 6 * (m + 1) := by dsimp [m]; omega
      exact_mod_cast this
    have hm_pow : ((m + 1 : ℕ) : ℝ) ^ (-p / 2) ≤ 6 ^ (p / 2) * (v : ℝ) ^ (-p / 2) := by
      have h1 : (6 * ((m + 1 : ℕ) : ℝ)) ^ (-p / 2) ≤ (v : ℝ) ^ (-p / 2) :=
        Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hv) hv_le_m (by linarith)
      rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg _),
        show (-p / 2 : ℝ) = -(p / 2) by ring, Real.rpow_neg (by norm_num),
        inv_mul_eq_div,
        div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 6) (p / 2))] at h1
      rw [show (-p / 2 : ℝ) = -(p / 2) by ring]
      exact h1.trans_eq (mul_comm _ _)
    have h12 : (2 : ℝ) ^ (p / 2) * (6 : ℝ) ^ (p / 2) = (12 : ℝ) ^ (p / 2) := by
      rw [← Real.mul_rpow zero_le_two (by norm_num)]; norm_num
    calc ∑ s ∈ Finset.Ico 1 t,
          (s : ℝ) ^ (-p / 2) * paMeasure.real {ω | paNumVertices p s ω + d = v + 2}
        ≤ (2 ^ (p / 2) / p) * (C₀ * ((m + 1 : ℕ) : ℝ) ^ (-p / 2)) :=
          hshift.trans (mul_le_mul_of_nonneg_left (h_arr (m + 1) t (by omega)) (by positivity))
      _ ≤ (2 ^ (p / 2) / p) * (C₀ * (6 ^ (p / 2) * (v : ℝ) ^ (-p / 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm_pow hC₀.le) (by positivity)
      _ = ((12 ^ (p / 2) / p) * C₀) * (v : ℝ) ^ (-p / 2) := by
          calc (2 ^ (p / 2) / p) * (C₀ * (6 ^ (p / 2) * (v : ℝ) ^ (-p / 2)))
              = ((2 ^ (p / 2) * 6 ^ (p / 2)) / p) * C₀ * (v : ℝ) ^ (-p / 2) := by ring
            _ = ((12 ^ (p / 2) / p) * C₀) * (v : ℝ) ^ (-p / 2) := by rw [h12]

/-- Double-arrival inverse `(p / 2)`-moment bound over `(s₁, s₂) ∈ (Finset.Ico 1 t)^2` for
`1 ≤ j < k` and `d₁, d₂ ≤ 5` (`\label{eq:exptaub}`, `clus_arxiv.tex:756–767`). -/
theorem sum_inv_pow_two_numVertices_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t d₁ d₂ j k : ℕ), 2 ≤ t → d₁ ≤ 5 → d₂ ≤ 5 → 1 ≤ j → j < k →
      ∑ s₁ ∈ Finset.Ico 1 t, ∑ s₂ ∈ Finset.Ico 1 t,
        (s₁ : ℝ) ^ (-p / 2) * (s₂ : ℝ) ^ (-p / 2) *
          paMeasure.real ({ω | paNumVertices p s₁ ω + d₁ = j + 2} ∩
            {ω | paNumVertices p s₂ ω + d₂ = k + 2}) ≤
        C * (j : ℝ) ^ (-p / 2) * (k : ℝ) ^ (-p / 2) := by
  obtain ⟨C₁, hC₁, h_single⟩ := sum_inv_pow_numVertices_add_le hp0 hp1
  obtain ⟨c, hc, _, htail⟩ := arrivalTime_tail_bound hp0 hp1
  let K : ℝ := (6 ^ (p / 2) * (2 ^ (p / 2) * (2 * p) ^ (p / 2) / p)) * C₁ +
    (6 ^ (p / 2) * (6 ^ (p / 2) / p)) * ((1 / (2 * p)) * (2 / c ^ 2) + 1 / c)
  refine ⟨2 * (K + 6 ^ p / p), by positivity, ?_⟩
  intro t d₁ d₂ j k ht hd₁ hd₂ hj hjk
  have hmeas_nv : ∀ (r m : ℕ), MeasurableSet[paFiltration r] {ω | paNumVertices p r ω = m} := by
    intro r m
    have hfin : SimpleAdapted (paFiltration r) (fun ω : PAOmega ↦ (paNumVertices p r ω : ℝ)) := by
      have heq : (fun ω : PAOmega ↦ (paNumVertices p r ω : ℝ)) =
          fun ω ↦ ((paState p r ω).2 : ℝ) := by ext ω; rw [paNumVertices_def]
      rw [heq]; exact (paState_simpleAdapted p r).comp fun st ↦ (st.2 : ℝ)
    have heq : {ω : PAOmega | paNumVertices p r ω = m} =
        (fun ω ↦ (paNumVertices p r ω : ℝ)) ⁻¹' {(m : ℝ)} := by ext ω; simp [Nat.cast_inj]
    rw [heq]; exact hfin.stronglyMeasurable.measurable (measurableSet_singleton _)
  have h_one_side : ∀ (a b u v : ℕ), a ≤ 5 → b ≤ 5 → 1 ≤ u → 1 ≤ v →
      ∑ s₁ ∈ Finset.Ico 1 t, ∑ s₂ ∈ (Finset.Ico 1 t).filter (fun s₂ ↦ s₁ ≤ s₂),
        (s₁ : ℝ) ^ (-p / 2) * (s₂ : ℝ) ^ (-p / 2) *
          paMeasure.real ({ω | paNumVertices p s₁ ω + a = u + 2} ∩
            {ω | paNumVertices p s₂ ω + b = v + 2}) ≤
        (K + 6 ^ p / p) * (u : ℝ) ^ (-p / 2) * (v : ℝ) ^ (-p / 2) := by
    intro a b u v ha hb hu hv
    have hu_pos : (0 : ℝ) < u := Nat.cast_pos.mpr hu
    have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr hv
    by_cases h_emp : u + 2 ≤ a ∨ v + 2 ≤ b
    · have hzero : ∀ s₁ ∈ Finset.Ico 1 t, ∀ s₂ ∈ Finset.Ico 1 t,
          paMeasure.real ({ω | paNumVertices p s₁ ω + a = u + 2} ∩
            {ω | paNumVertices p s₂ ω + b = v + 2}) = 0 := by
        intro s₁ hs₁ s₂ hs₂
        have hs₁1 : 1 ≤ s₁ := (Finset.mem_Ico.mp hs₁).1
        have hs₂1 : 1 ≤ s₂ := (Finset.mem_Ico.mp hs₂).1
        have hset : ({ω : PAOmega | paNumVertices p s₁ ω + a = u + 2} ∩
            {ω | paNumVertices p s₂ ω + b = v + 2}) = ∅ := by
          ext ω
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          have := paNumVertices_pos p hs₁1 ω
          have := paNumVertices_pos p hs₂1 ω
          omega
        rw [hset]; simp
      calc ∑ s₁ ∈ Finset.Ico 1 t, ∑ s₂ ∈ (Finset.Ico 1 t).filter (fun s₂ ↦ s₁ ≤ s₂),
            (s₁ : ℝ) ^ (-p / 2) * (s₂ : ℝ) ^ (-p / 2) *
              paMeasure.real ({ω | paNumVertices p s₁ ω + a = u + 2} ∩
                {ω | paNumVertices p s₂ ω + b = v + 2})
          = 0 := Finset.sum_eq_zero fun s₁ hs₁ ↦ Finset.sum_eq_zero fun s₂ hs₂ ↦ by
              rw [hzero s₁ hs₁ s₂ (Finset.mem_filter.mp hs₂).1, mul_zero]
        _ ≤ (K + 6 ^ p / p) * (u : ℝ) ^ (-p / 2) * (v : ℝ) ^ (-p / 2) := by positivity
    push Not at h_emp
    rcases h_emp with ⟨ha_lt, hb_lt⟩
    let m₁ : ℕ := u + 2 - a
    let m₂ : ℕ := v + 2 - b
    have hm₁1 : 1 ≤ m₁ := by dsimp [m₁]; omega
    have hm₂1 : 1 ≤ m₂ := by dsimp [m₂]; omega
    have hm₁_pow_u : (m₁ : ℝ) ^ (-p / 2) ≤ 6 ^ (p / 2) * (u : ℝ) ^ (-p / 2) := by
      have hm₁_pos : (0 : ℝ) < m₁ := Nat.cast_pos.mpr hm₁1
      have hu_le : (u : ℝ) ≤ 6 * (m₁ : ℝ) := by
        have : u ≤ 6 * m₁ := by dsimp [m₁]; omega
        exact_mod_cast this
      have h1 : (6 * (m₁ : ℝ)) ^ (-p / 2) ≤ (u : ℝ) ^ (-p / 2) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hu_le (by linarith)
      rw [Real.mul_rpow (by norm_num) hm₁_pos.le,
        show (-p / 2 : ℝ) = -(p / 2) by ring, Real.rpow_neg (by norm_num),
        inv_mul_eq_div,
        div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 6) (p / 2))] at h1
      rw [show (-p / 2 : ℝ) = -(p / 2) by ring]
      exact h1.trans_eq (mul_comm _ _)
    have hm₂_pow_v : (m₂ : ℝ) ^ (-p / 2) ≤ 6 ^ (p / 2) * (v : ℝ) ^ (-p / 2) := by
      have hm₂_pos : (0 : ℝ) < m₂ := Nat.cast_pos.mpr hm₂1
      have hv_le : (v : ℝ) ≤ 6 * (m₂ : ℝ) := by
        have : v ≤ 6 * m₂ := by dsimp [m₂]; omega
        exact_mod_cast this
      have h1 : (6 * (m₂ : ℝ)) ^ (-p / 2) ≤ (v : ℝ) ^ (-p / 2) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hv_le (by linarith)
      rw [Real.mul_rpow (by norm_num) hm₂_pos.le,
        show (-p / 2 : ℝ) = -(p / 2) by ring, Real.rpow_neg (by norm_num),
        inv_mul_eq_div,
        div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 6) (p / 2))] at h1
      rw [show (-p / 2 : ℝ) = -(p / 2) by ring]
      exact h1.trans_eq (mul_comm _ _)
    have h_split_s₂ : ∀ s₁ ∈ Finset.Ico 1 t,
        (∑ s₂ ∈ (Finset.Ico 1 t).filter (fun s₂ ↦ s₁ ≤ s₂),
          (s₁ : ℝ) ^ (-p / 2) * (s₂ : ℝ) ^ (-p / 2) *
            paMeasure.real ({ω | paNumVertices p s₁ ω + a = u + 2} ∩
              {ω | paNumVertices p s₂ ω + b = v + 2})) =
        (s₁ : ℝ) ^ (-p / 2) * (s₁ : ℝ) ^ (-p / 2) *
          paMeasure.real ({ω | paNumVertices p s₁ ω + a = u + 2} ∩
            {ω | paNumVertices p s₁ ω + b = v + 2}) +
        ∑ s₂ ∈ (Finset.Ico 1 t).filter (fun s₂ ↦ s₁ < s₂),
          (s₁ : ℝ) ^ (-p / 2) * (s₂ : ℝ) ^ (-p / 2) *
            paMeasure.real ({ω | paNumVertices p s₁ ω + a = u + 2} ∩
              {ω | paNumVertices p s₂ ω + b = v + 2}) := by
      intro s₁ hs₁
      have hs₁_ico := Finset.mem_Ico.mp hs₁
      have hfil : (Finset.Ico 1 t).filter (fun s₂ ↦ s₁ ≤ s₂) =
          insert s₁ ((Finset.Ico 1 t).filter (fun s₂ ↦ s₁ < s₂)) := by
        ext s₂; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hfil, Finset.sum_insert (by simp)]
    have h_diag : ∑ s₁ ∈ Finset.Ico 1 t,
          (s₁ : ℝ) ^ (-p / 2) * (s₁ : ℝ) ^ (-p / 2) *
            paMeasure.real ({ω | paNumVertices p s₁ ω + a = u + 2} ∩
              {ω | paNumVertices p s₁ ω + b = v + 2}) ≤
        (6 ^ p / p) * (u : ℝ) ^ (-p / 2) * (v : ℝ) ^ (-p / 2) := by
      by_cases hm_eq : m₁ = m₂
      · have hdisj_arr : (Finset.Ico 1 t : Set ℕ).PairwiseDisjoint
            (fun s₁ ↦ {ω | arrivalTime p (m₁ + 1) ω = s₁ + 1}) := by
          intro x₁ _ x₂ _ hne; rw [Function.onFun, Set.disjoint_left]
          intro ω h1 h2; exact hne (by have := h1.symm.trans h2; omega)
        have hmeas_arr : ∀ s₁ ∈ Finset.Ico 1 t,
            MeasurableSet {ω | arrivalTime p (m₁ + 1) ω = s₁ + 1} := fun s₁ hs₁ ↦
          paFiltration.le (s₁ + 1) _
            (measurableSet_arrivalTime_eq p (by omega)
              (by have := (Finset.mem_Ico.mp hs₁).1; omega))
        have hterm : ∀ s₁ ∈ Finset.Ico 1 t,
            (s₁ : ℝ) ^ (-p / 2) * (s₁ : ℝ) ^ (-p / 2) *
              paMeasure.real ({ω | paNumVertices p s₁ ω + a = u + 2} ∩
                {ω | paNumVertices p s₁ ω + b = v + 2}) ≤
            ((6 ^ p / p) * (u : ℝ) ^ (-p / 2) * (v : ℝ) ^ (-p / 2)) *
              paMeasure.real {ω | arrivalTime p (m₁ + 1) ω = s₁ + 1} := by
          intro s₁ hs₁
          have hs₁1 : 1 ≤ s₁ := (Finset.mem_Ico.mp hs₁).1
          by_cases hsm : s₁ < m₁
          · have hemp : ({ω : PAOmega | paNumVertices p s₁ ω + a = u + 2} ∩
                {ω | paNumVertices p s₁ ω + b = v + 2}) = ∅ := by
              ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
                iff_false]
              have := paNumVertices_le p hs₁1 ω
              dsimp [m₁] at hsm; omega
            rw [hemp]; simp only [measureReal_empty, mul_zero]; positivity
          · have hm₁_le_s₁ : (m₁ : ℝ) ≤ s₁ := Nat.cast_le.mpr (by omega)
            have hpow_u : (s₁ : ℝ) ^ (-p / 2) ≤ 6 ^ (p / 2) * (u : ℝ) ^ (-p / 2) :=
              (Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hm₁1) hm₁_le_s₁ (by linarith)).trans
                hm₁_pow_u
            have hpow_v : (s₁ : ℝ) ^ (-p / 2) ≤ 6 ^ (p / 2) * (v : ℝ) ^ (-p / 2) := by
              rw [hm_eq] at hm₁_le_s₁
              exact (Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hm₂1) hm₁_le_s₁
                (by linarith)).trans hm₂_pow_v
            have hprob : paMeasure.real ({ω | paNumVertices p s₁ ω + a = u + 2} ∩
                {ω | paNumVertices p s₁ ω + b = v + 2}) ≤
                (1 / p) * paMeasure.real {ω | arrivalTime p (m₁ + 1) ω = s₁ + 1} := by
              have hsub : ({ω : PAOmega | paNumVertices p s₁ ω + a = u + 2} ∩
                  {ω | paNumVertices p s₁ ω + b = v + 2}) ⊆
                  {ω | paNumVertices p s₁ ω = m₁} := by
                rintro ω ⟨h1, _⟩; simp only [Set.mem_ofPred_eq] at h1 ⊢; dsimp [m₁]; omega
              exact (measureReal_mono hsub).trans
                (measureReal_numVertices_eq_le_arrivalTime hp0 hp1 hs₁1 hm₁1)
            have h6 : (6 : ℝ) ^ (p / 2) * (6 : ℝ) ^ (p / 2) = (6 : ℝ) ^ p := by
              rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 6)]; congr 1; ring
            calc (s₁ : ℝ) ^ (-p / 2) * (s₁ : ℝ) ^ (-p / 2) *
                  paMeasure.real ({ω | paNumVertices p s₁ ω + a = u + 2} ∩
                    {ω | paNumVertices p s₁ ω + b = v + 2})
                ≤ (6 ^ (p / 2) * (u : ℝ) ^ (-p / 2)) * (6 ^ (p / 2) * (v : ℝ) ^ (-p / 2)) *
                    ((1 / p) * paMeasure.real {ω | arrivalTime p (m₁ + 1) ω = s₁ + 1}) :=
                  mul_le_mul (mul_le_mul hpow_u hpow_v (by positivity) (by positivity))
                    hprob measureReal_nonneg (by positivity)
              _ = ((6 ^ p / p) * (u : ℝ) ^ (-p / 2) * (v : ℝ) ^ (-p / 2)) *
                    paMeasure.real {ω | arrivalTime p (m₁ + 1) ω = s₁ + 1} := by
                  calc (6 ^ (p / 2) * (u : ℝ) ^ (-p / 2)) * (6 ^ (p / 2) * (v : ℝ) ^ (-p / 2)) *
                        ((1 / p) * paMeasure.real {ω | arrivalTime p (m₁ + 1) ω = s₁ + 1})
                      = ((6 ^ (p / 2) * 6 ^ (p / 2)) / p) *
                          (u : ℝ) ^ (-p / 2) * (v : ℝ) ^ (-p / 2) *
                          paMeasure.real {ω | arrivalTime p (m₁ + 1) ω = s₁ + 1} := by ring
                    _ = _ := by rw [h6]
        calc ∑ s₁ ∈ Finset.Ico 1 t,
              (s₁ : ℝ) ^ (-p / 2) * (s₁ : ℝ) ^ (-p / 2) *
                paMeasure.real ({ω | paNumVertices p s₁ ω + a = u + 2} ∩
                  {ω | paNumVertices p s₁ ω + b = v + 2})
            ≤ ∑ s₁ ∈ Finset.Ico 1 t,
                ((6 ^ p / p) * (u : ℝ) ^ (-p / 2) * (v : ℝ) ^ (-p / 2)) *
                  paMeasure.real {ω | arrivalTime p (m₁ + 1) ω = s₁ + 1} :=
              Finset.sum_le_sum hterm
          _ = ((6 ^ p / p) * (u : ℝ) ^ (-p / 2) * (v : ℝ) ^ (-p / 2)) *
                ∑ s₁ ∈ Finset.Ico 1 t,
                  paMeasure.real {ω | arrivalTime p (m₁ + 1) ω = s₁ + 1} :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ ((6 ^ p / p) * (u : ℝ) ^ (-p / 2) * (v : ℝ) ^ (-p / 2)) * 1 := by
              rw [← measureReal_biUnion_finset hdisj_arr hmeas_arr]
              exact mul_le_mul_of_nonneg_left
                ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ) (by positivity)
          _ = (6 ^ p / p) * (u : ℝ) ^ (-p / 2) * (v : ℝ) ^ (-p / 2) := mul_one _
      · have hzero : ∀ s₁ ∈ Finset.Ico 1 t,
            paMeasure.real ({ω | paNumVertices p s₁ ω + a = u + 2} ∩
              {ω | paNumVertices p s₁ ω + b = v + 2}) = 0 := by
          intro s₁ _
          have hset : ({ω : PAOmega | paNumVertices p s₁ ω + a = u + 2} ∩
              {ω | paNumVertices p s₁ ω + b = v + 2}) = ∅ := by
            ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
              iff_false]
            dsimp [m₁, m₂] at hm_eq; omega
          rw [hset]; simp
        calc ∑ s₁ ∈ Finset.Ico 1 t,
              (s₁ : ℝ) ^ (-p / 2) * (s₁ : ℝ) ^ (-p / 2) *
                paMeasure.real ({ω | paNumVertices p s₁ ω + a = u + 2} ∩
                  {ω | paNumVertices p s₁ ω + b = v + 2})
            = 0 := Finset.sum_eq_zero fun s₁ hs₁ ↦ by rw [hzero s₁ hs₁, mul_zero]
          _ ≤ (6 ^ p / p) * (u : ℝ) ^ (-p / 2) * (v : ℝ) ^ (-p / 2) := by positivity
    have h_off : ∑ s₁ ∈ Finset.Ico 1 t,
          ∑ s₂ ∈ (Finset.Ico 1 t).filter (fun s₂ ↦ s₁ < s₂),
            (s₁ : ℝ) ^ (-p / 2) * (s₂ : ℝ) ^ (-p / 2) *
              paMeasure.real ({ω | paNumVertices p s₁ ω + a = u + 2} ∩
                {ω | paNumVertices p s₂ ω + b = v + 2}) ≤
        K * (u : ℝ) ^ (-p / 2) * (v : ℝ) ^ (-p / 2) := by
      have hprob_off : ∀ s₁ ∈ Finset.Ico 1 t,
          ∀ s₂ ∈ (Finset.Ico 1 t).filter (fun s₂ ↦ s₁ < s₂),
          paMeasure.real ({ω | paNumVertices p s₁ ω + a = u + 2} ∩
            {ω | paNumVertices p s₂ ω + b = v + 2}) ≤
          (1 / p) * paMeasure.real ({ω | paNumVertices p s₁ ω = m₁} ∩
            {ω | arrivalTime p (m₂ + 1) ω = s₂ + 1}) := by
        intro s₁ _ s₂ hs₂
        have hs₂_mem := (Finset.mem_filter.mp hs₂).1
        have hs₁₂ : s₁ < s₂ := (Finset.mem_filter.mp hs₂).2
        have hs₂1 : 1 ≤ s₂ := (Finset.mem_Ico.mp hs₂_mem).1
        let E₁₂ : Set PAOmega := {ω | paNumVertices p s₁ ω = m₁} ∩ {ω | paNumVertices p s₂ ω = m₂}
        have hE₁₂_eq : ({ω : PAOmega | paNumVertices p s₁ ω + a = u + 2} ∩
            {ω | paNumVertices p s₂ ω + b = v + 2}) = E₁₂ := by
          ext ω; simp only [E₁₂, Set.mem_inter_iff, Set.mem_ofPred_eq]; dsimp [m₁, m₂]; omega
        rw [hE₁₂_eq]
        have hE₁₂_meas : MeasurableSet[paFiltration s₂] E₁₂ :=
          (paFiltration.mono (by omega : s₁ ≤ s₂) _ (hmeas_nv s₁ m₁)).inter (hmeas_nv s₂ m₂)
        have hfac := paMeasure_inter_step4_future s₂ hE₁₂_meas (measurableSet_Iic (a := p))
          MeasurableSet.univ MeasurableSet.univ MeasurableSet.univ
          (@MeasurableSet.univ PAOmega (futureSigma (s₂ + 1)))
        have hiic : unitUniform.real (Set.Iic p) = p := unitUniform_le_p hp0.le hp1.le
        simp only [Set.mem_univ, Set.ofPred_true, Set.inter_univ, probReal_univ, mul_one,
          hiic] at hfac
        have hsub : E₁₂ ∩ {ω | ω (s₂, 0) ≤ p} ⊆
            {ω | paNumVertices p s₁ ω = m₁} ∩ {ω | arrivalTime p (m₂ + 1) ω = s₂ + 1} := by
          rintro ω ⟨⟨h1, h2⟩, hcω⟩
          change ω (s₂, 0) ≤ p at hcω
          change paNumVertices p s₁ ω = m₁ ∧ arrivalTime p (m₂ + 1) ω = s₂ + 1
          refine ⟨h1, ?_⟩
          rw [arrivalTime_eq_iff p (by omega : 1 ≤ m₂ + 1) (by omega : 1 ≤ s₂ + 1) ω]
          have hsucc : paNumVertices p (s₂ + 1) ω = m₂ + 1 := by
            rw [paNumVertices_succ p hs₂1 ω, ite_eq_left hcω, h2]
          refine ⟨?_, hsucc, fun _ ↦ by simpa using h2⟩
          exact hsucc ▸ paNumVertices_le p (by omega : 1 ≤ s₂ + 1) ω
        rw [one_div, inv_mul_eq_div, le_div_iff₀ hp0, ← hfac]
        exact measureReal_mono hsub
      let thresh : ℝ := ((m₂ + 1 : ℕ) : ℝ) / (2 * p)
      let S_hi : ℕ → Finset ℕ := fun s₁ ↦
        ((Finset.Ico 1 t).filter (fun s₂ ↦ s₁ < s₂)).filter
          (fun s₂ ↦ thresh ≤ ((s₂ + 1 : ℕ) : ℝ))
      let S_lo : ℕ → Finset ℕ := fun s₁ ↦
        ((Finset.Ico 1 t).filter (fun s₂ ↦ s₁ < s₂)).filter
          (fun s₂ ↦ ¬ thresh ≤ ((s₂ + 1 : ℕ) : ℝ))
      have h_hi_sum : ∑ s₁ ∈ Finset.Ico 1 t, ∑ s₂ ∈ S_hi s₁,
            (s₁ : ℝ) ^ (-p / 2) * (s₂ : ℝ) ^ (-p / 2) *
              paMeasure.real ({ω | paNumVertices p s₁ ω + a = u + 2} ∩
                {ω | paNumVertices p s₂ ω + b = v + 2}) ≤
          ((6 ^ (p / 2) * (2 ^ (p / 2) * (2 * p) ^ (p / 2) / p)) * C₁) *
            (u : ℝ) ^ (-p / 2) * (v : ℝ) ^ (-p / 2) := by
        have hinner_hi : ∀ s₁ ∈ Finset.Ico 1 t,
            ∑ s₂ ∈ S_hi s₁,
              (s₁ : ℝ) ^ (-p / 2) * (s₂ : ℝ) ^ (-p / 2) *
                paMeasure.real ({ω | paNumVertices p s₁ ω + a = u + 2} ∩
                  {ω | paNumVertices p s₂ ω + b = v + 2}) ≤
            ((6 ^ (p / 2) * (2 ^ (p / 2) * (2 * p) ^ (p / 2) / p)) * (v : ℝ) ^ (-p / 2)) *
              ((s₁ : ℝ) ^ (-p / 2) * paMeasure.real {ω | paNumVertices p s₁ ω + a = u + 2}) := by
          intro s₁ hs₁
          have hdisj : (S_hi s₁ : Set ℕ).PairwiseDisjoint
              (fun s₂ ↦ {ω | paNumVertices p s₁ ω = m₁} ∩
                {ω | arrivalTime p (m₂ + 1) ω = s₂ + 1}) := by
            intro x₁ _ x₂ _ hne; rw [Function.onFun, Set.disjoint_left]
            rintro ω ⟨_, h1⟩ ⟨_, h2⟩; exact hne (by have := h1.symm.trans h2; omega)
          have hmeas : ∀ s₂ ∈ S_hi s₁,
              MeasurableSet ({ω | paNumVertices p s₁ ω = m₁} ∩
                {ω | arrivalTime p (m₂ + 1) ω = s₂ + 1}) := by
            intro s₂ hs₂
            have hs₂1 : 1 ≤ s₂ := (Finset.mem_Ico.mp (Finset.mem_filter.mp
              (Finset.mem_filter.mp hs₂).1).1).1
            exact (paFiltration.le s₁ _ (hmeas_nv s₁ m₁)).inter
              (paFiltration.le (s₂ + 1) _ (measurableSet_arrivalTime_eq p (by omega) (by omega)))
          have hterm : ∀ s₂ ∈ S_hi s₁,
              (s₁ : ℝ) ^ (-p / 2) * (s₂ : ℝ) ^ (-p / 2) *
                paMeasure.real ({ω | paNumVertices p s₁ ω + a = u + 2} ∩
                  {ω | paNumVertices p s₂ ω + b = v + 2}) ≤
              ((6 ^ (p / 2) * (2 ^ (p / 2) * (2 * p) ^ (p / 2) / p)) * (v : ℝ) ^ (-p / 2) *
                (s₁ : ℝ) ^ (-p / 2)) *
                paMeasure.real ({ω | paNumVertices p s₁ ω = m₁} ∩
                  {ω | arrivalTime p (m₂ + 1) ω = s₂ + 1}) := by
            intro s₂ hs₂
            have hs₂_fil := (Finset.mem_filter.mp hs₂).1
            have hs₂1 : 1 ≤ s₂ := (Finset.mem_Ico.mp (Finset.mem_filter.mp hs₂_fil).1).1
            have hs₂_pos : (0 : ℝ) < s₂ := Nat.cast_pos.mpr hs₂1
            have hthr : thresh ≤ ((s₂ + 1 : ℕ) : ℝ) := (Finset.mem_filter.mp hs₂).2
            have hs₂_ge : ((m₂ + 1 : ℕ) : ℝ) / (2 * p) ≤ 2 * (s₂ : ℝ) := by
              have : ((s₂ + 1 : ℕ) : ℝ) ≤ 2 * (s₂ : ℝ) := by
                push_cast; linarith [show (1 : ℝ) ≤ s₂ by exact_mod_cast hs₂1]
              exact hthr.trans this
            have hv_le_m₂ : (v : ℝ) ≤ 6 * ((m₂ + 1 : ℕ) : ℝ) := by
              have : v ≤ 6 * (m₂ + 1) := by dsimp [m₂]; omega
              exact_mod_cast this
            have hpow_s₂ : (s₂ : ℝ) ^ (-p / 2) ≤
                6 ^ (p / 2) * (2 ^ (p / 2) * (2 * p) ^ (p / 2)) * (v : ℝ) ^ (-p / 2) := by
              have h1 : (2 * (s₂ : ℝ)) ^ (-p / 2) ≤ (((m₂ + 1 : ℕ) : ℝ) / (2 * p)) ^ (-p / 2) :=
                Real.rpow_le_rpow_of_nonpos (by positivity) hs₂_ge (by linarith)
              rw [Real.mul_rpow zero_le_two hs₂_pos.le,
                Real.div_rpow (by positivity) (by positivity)] at h1
              have h2 : (((m₂ + 1 : ℕ) : ℝ) ^ (-p / 2)) / ((2 * p) ^ (-p / 2)) =
                  (2 * p) ^ (p / 2) * ((m₂ + 1 : ℕ) : ℝ) ^ (-(p / 2)) := by
                rw [show (-p / 2 : ℝ) = -(p / 2) by ring, Real.rpow_neg (by positivity),
                  Real.rpow_neg (by positivity), div_eq_mul_inv, inv_inv, mul_comm]
              rw [h2, show (-p / 2 : ℝ) = -(p / 2) by ring, Real.rpow_neg zero_le_two] at h1
              have h3 : (s₂ : ℝ) ^ (-(p / 2)) ≤
                  2 ^ (p / 2) * (2 * p) ^ (p / 2) * ((m₂ + 1 : ℕ) : ℝ) ^ (-(p / 2)) := by
                have h2pos : 0 < (2 : ℝ) ^ (p / 2) := Real.rpow_pos_of_pos zero_lt_two _
                rw [← div_eq_inv_mul, div_le_iff₀ h2pos] at h1
                linarith [show (2 * p) ^ (p / 2) * ((m₂ + 1 : ℕ) : ℝ) ^ (-(p / 2)) *
                  (2 : ℝ) ^ (p / 2) = 2 ^ (p / 2) * (2 * p) ^ (p / 2) *
                  ((m₂ + 1 : ℕ) : ℝ) ^ (-(p / 2)) by ring]
              have hm_v : ((m₂ + 1 : ℕ) : ℝ) ^ (-(p / 2)) ≤ 6 ^ (p / 2) * (v : ℝ) ^ (-(p / 2)) := by
                have h1' : (6 * ((m₂ + 1 : ℕ) : ℝ)) ^ (-(p / 2)) ≤ (v : ℝ) ^ (-(p / 2)) :=
                  Real.rpow_le_rpow_of_nonpos hv_pos hv_le_m₂ (by linarith)
                rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg _),
                  Real.rpow_neg (by norm_num), inv_mul_eq_div,
                  div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 6) (p / 2))] at h1'
                exact h1'.trans_eq (mul_comm _ _)
              rw [show (-p / 2 : ℝ) = -(p / 2) by ring]
              calc (s₂ : ℝ) ^ (-(p / 2))
                  ≤ 2 ^ (p / 2) * (2 * p) ^ (p / 2) * ((m₂ + 1 : ℕ) : ℝ) ^ (-(p / 2)) := h3
                _ ≤ 2 ^ (p / 2) * (2 * p) ^ (p / 2) *
                      (6 ^ (p / 2) * (v : ℝ) ^ (-(p / 2))) :=
                    mul_le_mul_of_nonneg_left hm_v (by positivity)
                _ = 6 ^ (p / 2) * (2 ^ (p / 2) * (2 * p) ^ (p / 2)) *
                      (v : ℝ) ^ (-(p / 2)) := by ring
            have hprob := hprob_off s₁ hs₁ s₂ hs₂_fil
            calc (s₁ : ℝ) ^ (-p / 2) * (s₂ : ℝ) ^ (-p / 2) *
                  paMeasure.real ({ω | paNumVertices p s₁ ω + a = u + 2} ∩
                    {ω | paNumVertices p s₂ ω + b = v + 2})
                ≤ ((s₁ : ℝ) ^ (-p / 2) *
                    (6 ^ (p / 2) * (2 ^ (p / 2) * (2 * p) ^ (p / 2)) * (v : ℝ) ^ (-p / 2))) *
                    ((1 / p) * paMeasure.real ({ω | paNumVertices p s₁ ω = m₁} ∩
                      {ω | arrivalTime p (m₂ + 1) ω = s₂ + 1})) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hpow_s₂ (by positivity))
                    hprob measureReal_nonneg (by positivity)
              _ = ((6 ^ (p / 2) * (2 ^ (p / 2) * (2 * p) ^ (p / 2) / p)) * (v : ℝ) ^ (-p / 2) *
                    (s₁ : ℝ) ^ (-p / 2)) *
                    paMeasure.real ({ω | paNumVertices p s₁ ω = m₁} ∩
                      {ω | arrivalTime p (m₂ + 1) ω = s₂ + 1}) := by ring
          have hunion_sub : (⋃ s₂ ∈ S_hi s₁,
              ({ω | paNumVertices p s₁ ω = m₁} ∩ {ω | arrivalTime p (m₂ + 1) ω = s₂ + 1})) ⊆
              {ω | paNumVertices p s₁ ω + a = u + 2} := by
            rintro ω hω
            simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, exists_prop] at hω ⊢
            rcases hω with ⟨_, _, h1, _⟩; dsimp [m₁] at h1; omega
          calc ∑ s₂ ∈ S_hi s₁,
                (s₁ : ℝ) ^ (-p / 2) * (s₂ : ℝ) ^ (-p / 2) *
                  paMeasure.real ({ω | paNumVertices p s₁ ω + a = u + 2} ∩
                    {ω | paNumVertices p s₂ ω + b = v + 2})
              ≤ ∑ s₂ ∈ S_hi s₁,
                  ((6 ^ (p / 2) * (2 ^ (p / 2) * (2 * p) ^ (p / 2) / p)) * (v : ℝ) ^ (-p / 2) *
                    (s₁ : ℝ) ^ (-p / 2)) *
                    paMeasure.real ({ω | paNumVertices p s₁ ω = m₁} ∩
                      {ω | arrivalTime p (m₂ + 1) ω = s₂ + 1}) :=
                Finset.sum_le_sum hterm
            _ = ((6 ^ (p / 2) * (2 ^ (p / 2) * (2 * p) ^ (p / 2) / p)) * (v : ℝ) ^ (-p / 2) *
                  (s₁ : ℝ) ^ (-p / 2)) *
                  ∑ s₂ ∈ S_hi s₁,
                    paMeasure.real ({ω | paNumVertices p s₁ ω = m₁} ∩
                      {ω | arrivalTime p (m₂ + 1) ω = s₂ + 1}) :=
                (Finset.mul_sum _ _ _).symm
            _ ≤ ((6 ^ (p / 2) * (2 ^ (p / 2) * (2 * p) ^ (p / 2) / p)) * (v : ℝ) ^ (-p / 2) *
                  (s₁ : ℝ) ^ (-p / 2)) *
                  paMeasure.real {ω | paNumVertices p s₁ ω + a = u + 2} := by
                rw [← measureReal_biUnion_finset hdisj hmeas]
                exact mul_le_mul_of_nonneg_left (measureReal_mono hunion_sub) (by positivity)
            _ = ((6 ^ (p / 2) * (2 ^ (p / 2) * (2 * p) ^ (p / 2) / p)) * (v : ℝ) ^ (-p / 2)) *
                  ((s₁ : ℝ) ^ (-p / 2) *
                    paMeasure.real {ω | paNumVertices p s₁ ω + a = u + 2}) := by ring
        calc ∑ s₁ ∈ Finset.Ico 1 t, ∑ s₂ ∈ S_hi s₁,
              (s₁ : ℝ) ^ (-p / 2) * (s₂ : ℝ) ^ (-p / 2) *
                paMeasure.real ({ω | paNumVertices p s₁ ω + a = u + 2} ∩
                  {ω | paNumVertices p s₂ ω + b = v + 2})
            ≤ ∑ s₁ ∈ Finset.Ico 1 t,
                ((6 ^ (p / 2) * (2 ^ (p / 2) * (2 * p) ^ (p / 2) / p)) * (v : ℝ) ^ (-p / 2)) *
                  ((s₁ : ℝ) ^ (-p / 2) *
                    paMeasure.real {ω | paNumVertices p s₁ ω + a = u + 2}) :=
              Finset.sum_le_sum hinner_hi
          _ = ((6 ^ (p / 2) * (2 ^ (p / 2) * (2 * p) ^ (p / 2) / p)) * (v : ℝ) ^ (-p / 2)) *
                ∑ s₁ ∈ Finset.Ico 1 t,
                  (s₁ : ℝ) ^ (-p / 2) * paMeasure.real {ω | paNumVertices p s₁ ω + a = u + 2} :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ ((6 ^ (p / 2) * (2 ^ (p / 2) * (2 * p) ^ (p / 2) / p)) * (v : ℝ) ^ (-p / 2)) *
                (C₁ * (u : ℝ) ^ (-p / 2)) :=
              mul_le_mul_of_nonneg_left (h_single t a u ht ha hu) (by positivity)
          _ = ((6 ^ (p / 2) * (2 ^ (p / 2) * (2 * p) ^ (p / 2) / p)) * C₁) *
                (u : ℝ) ^ (-p / 2) * (v : ℝ) ^ (-p / 2) := by ring
      have h_lo_sum : ∑ s₁ ∈ Finset.Ico 1 t, ∑ s₂ ∈ S_lo s₁,
            (s₁ : ℝ) ^ (-p / 2) * (s₂ : ℝ) ^ (-p / 2) *
              paMeasure.real ({ω | paNumVertices p s₁ ω + a = u + 2} ∩
                {ω | paNumVertices p s₂ ω + b = v + 2}) ≤
          ((6 ^ (p / 2) * (6 ^ (p / 2) / p)) * ((1 / (2 * p)) * (2 / c ^ 2) + 1 / c)) *
            (u : ℝ) ^ (-p / 2) * (v : ℝ) ^ (-p / 2) := by
        let M : ℕ := Nat.ceil thresh + 1
        have hinner_lo : ∀ s₁ ∈ Finset.Ico 1 t,
            ∑ s₂ ∈ S_lo s₁,
              (s₁ : ℝ) ^ (-p / 2) * (s₂ : ℝ) ^ (-p / 2) *
                paMeasure.real ({ω | paNumVertices p s₁ ω + a = u + 2} ∩
                  {ω | paNumVertices p s₂ ω + b = v + 2}) ≤
            if s₁ ∈ Finset.Ico 1 M then
              ((6 ^ (p / 2) / p) * (u : ℝ) ^ (-p / 2)) *
                Real.exp (-c * ((m₂ + 1 : ℕ) : ℝ))
            else 0 := by
          intro s₁ hs₁
          have hs₁1 : 1 ≤ s₁ := (Finset.mem_Ico.mp hs₁).1
          by_cases hs₁_lt : s₁ < M
          · rw [ite_eq_left (Finset.mem_Ico.mpr ⟨hs₁1, hs₁_lt⟩)]
            by_cases hsm : s₁ < m₁
            · have hzero : ∀ s₂ ∈ S_lo s₁,
                  paMeasure.real ({ω | paNumVertices p s₁ ω + a = u + 2} ∩
                    {ω | paNumVertices p s₂ ω + b = v + 2}) = 0 := by
                intro s₂ _
                have hset : ({ω : PAOmega | paNumVertices p s₁ ω + a = u + 2} ∩
                    {ω | paNumVertices p s₂ ω + b = v + 2}) = ∅ := by
                  ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
                    iff_false]
                  have := paNumVertices_le p hs₁1 ω
                  dsimp [m₁] at hsm; omega
                rw [hset]; simp
              calc ∑ s₂ ∈ S_lo s₁,
                    (s₁ : ℝ) ^ (-p / 2) * (s₂ : ℝ) ^ (-p / 2) *
                      paMeasure.real ({ω | paNumVertices p s₁ ω + a = u + 2} ∩
                        {ω | paNumVertices p s₂ ω + b = v + 2})
                  = 0 := Finset.sum_eq_zero fun s₂ hs₂ ↦ by rw [hzero s₂ hs₂, mul_zero]
                _ ≤ _ := by positivity
            · have hpow_s₁ : (s₁ : ℝ) ^ (-p / 2) ≤ 6 ^ (p / 2) * (u : ℝ) ^ (-p / 2) :=
                (Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hm₁1)
                  (Nat.cast_le.mpr (by omega)) (by linarith)).trans hm₁_pow_u
              have hdisj : (S_lo s₁ : Set ℕ).PairwiseDisjoint
                  (fun s₂ ↦ {ω | paNumVertices p s₁ ω = m₁} ∩
                    {ω | arrivalTime p (m₂ + 1) ω = s₂ + 1}) := by
                intro x₁ _ x₂ _ hne; rw [Function.onFun, Set.disjoint_left]
                rintro ω ⟨_, h1⟩ ⟨_, h2⟩; exact hne (by have := h1.symm.trans h2; omega)
              have hmeas : ∀ s₂ ∈ S_lo s₁,
                  MeasurableSet ({ω | paNumVertices p s₁ ω = m₁} ∩
                    {ω | arrivalTime p (m₂ + 1) ω = s₂ + 1}) := by
                intro s₂ hs₂
                have hs₂1 : 1 ≤ s₂ := (Finset.mem_Ico.mp (Finset.mem_filter.mp
                  (Finset.mem_filter.mp hs₂).1).1).1
                exact (paFiltration.le s₁ _ (hmeas_nv s₁ m₁)).inter
                  (paFiltration.le (s₂ + 1) _
                    (measurableSet_arrivalTime_eq p (by omega) (by omega)))
              have hunion_sub : (⋃ s₂ ∈ S_lo s₁,
                  ({ω | paNumVertices p s₁ ω = m₁} ∩ {ω | arrivalTime p (m₂ + 1) ω = s₂ + 1})) ⊆
                  {ω | (arrivalTime p (m₂ + 1) ω : ℝ) < thresh} := by
                rintro ω hω
                simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq,
                  exists_prop] at hω ⊢
                rcases hω with ⟨s₂, hs₂, _, harr⟩
                have hnot : ¬ thresh ≤ ((s₂ + 1 : ℕ) : ℝ) := (Finset.mem_filter.mp hs₂).2
                rw [harr]; exact not_le.mp hnot
              have hterm : ∀ s₂ ∈ S_lo s₁,
                  (s₁ : ℝ) ^ (-p / 2) * (s₂ : ℝ) ^ (-p / 2) *
                    paMeasure.real ({ω | paNumVertices p s₁ ω + a = u + 2} ∩
                      {ω | paNumVertices p s₂ ω + b = v + 2}) ≤
                  ((6 ^ (p / 2) / p) * (u : ℝ) ^ (-p / 2)) *
                    paMeasure.real ({ω | paNumVertices p s₁ ω = m₁} ∩
                      {ω | arrivalTime p (m₂ + 1) ω = s₂ + 1}) := by
                intro s₂ hs₂
                have hs₂_fil := (Finset.mem_filter.mp hs₂).1
                have hs₂1 : 1 ≤ s₂ := (Finset.mem_Ico.mp (Finset.mem_filter.mp hs₂_fil).1).1
                have hs₂_le1 : (s₂ : ℝ) ^ (-p / 2) ≤ 1 :=
                  Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hs₂1) (by linarith)
                have hprob := hprob_off s₁ hs₁ s₂ hs₂_fil
                calc (s₁ : ℝ) ^ (-p / 2) * (s₂ : ℝ) ^ (-p / 2) *
                      paMeasure.real ({ω | paNumVertices p s₁ ω + a = u + 2} ∩
                        {ω | paNumVertices p s₂ ω + b = v + 2})
                    ≤ ((6 ^ (p / 2) * (u : ℝ) ^ (-p / 2)) * 1) *
                        ((1 / p) * paMeasure.real ({ω | paNumVertices p s₁ ω = m₁} ∩
                          {ω | arrivalTime p (m₂ + 1) ω = s₂ + 1})) :=
                      mul_le_mul (mul_le_mul hpow_s₁ hs₂_le1 (by positivity) (by positivity))
                        hprob measureReal_nonneg (by positivity)
                  _ = ((6 ^ (p / 2) / p) * (u : ℝ) ^ (-p / 2)) *
                        paMeasure.real ({ω | paNumVertices p s₁ ω = m₁} ∩
                          {ω | arrivalTime p (m₂ + 1) ω = s₂ + 1}) := by ring
              calc ∑ s₂ ∈ S_lo s₁,
                    (s₁ : ℝ) ^ (-p / 2) * (s₂ : ℝ) ^ (-p / 2) *
                      paMeasure.real ({ω | paNumVertices p s₁ ω + a = u + 2} ∩
                        {ω | paNumVertices p s₂ ω + b = v + 2})
                  ≤ ∑ s₂ ∈ S_lo s₁,
                      ((6 ^ (p / 2) / p) * (u : ℝ) ^ (-p / 2)) *
                        paMeasure.real ({ω | paNumVertices p s₁ ω = m₁} ∩
                          {ω | arrivalTime p (m₂ + 1) ω = s₂ + 1}) :=
                    Finset.sum_le_sum hterm
                _ = ((6 ^ (p / 2) / p) * (u : ℝ) ^ (-p / 2)) *
                      ∑ s₂ ∈ S_lo s₁,
                        paMeasure.real ({ω | paNumVertices p s₁ ω = m₁} ∩
                          {ω | arrivalTime p (m₂ + 1) ω = s₂ + 1}) :=
                    (Finset.mul_sum _ _ _).symm
                _ ≤ ((6 ^ (p / 2) / p) * (u : ℝ) ^ (-p / 2)) *
                      Real.exp (-c * ((m₂ + 1 : ℕ) : ℝ)) := by
                    rw [← measureReal_biUnion_finset hdisj hmeas]
                    exact mul_le_mul_of_nonneg_left
                      ((measureReal_mono hunion_sub).trans (htail (m₂ + 1) (by omega)))
                      (by positivity)
          · rw [ite_eq_right (fun hmem ↦ hs₁_lt (Finset.mem_Ico.mp hmem).2)]
            have hemp_lo : S_lo s₁ = ∅ := by
              ext s₂
              simp only [S_lo, Finset.mem_filter, Finset.mem_Ico, Finset.notMem_empty, iff_false,
                not_and, not_not]
              rintro ⟨⟨_, _⟩, hs₁₂⟩
              have hM_le : (M : ℝ) ≤ ((s₂ + 1 : ℕ) : ℝ) :=
                by exact_mod_cast (by omega : M ≤ s₂ + 1)
              have hceil : thresh ≤ (Nat.ceil thresh : ℝ) := Nat.le_ceil thresh
              have hM_eq : (M : ℝ) = (Nat.ceil thresh : ℝ) + 1 := by dsimp [M]; push_cast; ring
              linarith
            rw [hemp_lo, Finset.sum_empty]
        let x : ℝ := ((m₂ + 1 : ℕ) : ℝ)
        have hx1 : (1 : ℝ) ≤ x := by dsimp [x]; exact_mod_cast (by omega : 1 ≤ m₂ + 1)
        have hx_pos : 0 < x := by linarith
        have hM_card : ((Finset.Ico 1 M).card : ℝ) ≤ x / (2 * p) + 1 := by
          have hc_le : ((Finset.Ico 1 M).card : ℝ) ≤ (M : ℝ) - 1 := by
            simp only [Nat.card_Ico]
            rw [Nat.cast_sub (by dsimp [M]; omega)]
            push_cast; linarith
          have hceil_lt : (Nat.ceil thresh : ℝ) < thresh + 1 :=
            Nat.ceil_lt_add_one (by positivity)
          have hM_eq : (M : ℝ) = (Nat.ceil thresh : ℝ) + 1 := by dsimp [M]; push_cast; ring
          dsimp [thresh, x] at hceil_lt ⊢
          linarith
        have hexp_sum : ∑ i ∈ Finset.range 3, (c * x) ^ i / (i.factorial : ℝ) ≤ Real.exp (c * x) :=
          Real.sum_le_exp_of_nonneg (by positivity) 3
        have hexp_ge2 : (c * x) ^ 2 / 2 ≤ Real.exp (c * x) := by
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
            Nat.factorial] at hexp_sum
          linarith [show 0 ≤ (c * x) ^ 0 / 1 + (c * x) ^ 1 / 1 by positivity]
        have hexp_ge1 : c * x ≤ Real.exp (c * x) := by
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
            Nat.factorial] at hexp_sum
          simp only [pow_zero, Nat.cast_one, div_one, pow_one, zero_add] at hexp_sum
          linarith [show 0 ≤ (c * x) ^ 2 / 2 by positivity]
        have hx_inv_le : x⁻¹ ≤ 6 ^ (p / 2) * (v : ℝ) ^ (-p / 2) := by
          have hv_le_x : (v : ℝ) ≤ 6 * x := by
            dsimp [x]; exact_mod_cast (by dsimp [m₂]; omega : v ≤ 6 * (m₂ + 1))
          have hx_pow : x ^ (-p / 2) ≤ 6 ^ (p / 2) * (v : ℝ) ^ (-p / 2) := by
            have h1' : (6 * x) ^ (-p / 2) ≤ (v : ℝ) ^ (-p / 2) :=
              Real.rpow_le_rpow_of_nonpos hv_pos hv_le_x (by linarith)
            rw [Real.mul_rpow (by norm_num) hx_pos.le,
              show (-p / 2 : ℝ) = -(p / 2) by ring, Real.rpow_neg (by norm_num),
              inv_mul_eq_div,
              div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 6) (p / 2))] at h1'
            rw [show (-p / 2 : ℝ) = -(p / 2) by ring]
            exact h1'.trans_eq (mul_comm _ _)
          have hx_neg1 : x⁻¹ ≤ x ^ (-p / 2) := by
            rw [← Real.rpow_neg_one]
            exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
          exact hx_neg1.trans hx_pow
        have h_exp_bound : (x / (2 * p) + 1) * Real.exp (-c * x) ≤
            (6 ^ (p / 2) * ((1 / (2 * p)) * (2 / c ^ 2) + 1 / c)) * (v : ℝ) ^ (-p / 2) := by
          have he_neg : Real.exp (-c * x) = (Real.exp (c * x))⁻¹ := by
            rw [← Real.exp_neg]; congr 1; ring
          have h1 : (x / (2 * p)) * Real.exp (-c * x) ≤ (1 / (2 * p)) * (2 / c ^ 2) * x⁻¹ := by
            rw [he_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
            calc x / (2 * p)
                = (1 / (2 * p)) * (2 / c ^ 2) * x⁻¹ * ((c * x) ^ 2 / 2) := by
                    field_simp [hc.ne', hx_pos.ne', hp0.ne']
              _ ≤ (1 / (2 * p)) * (2 / c ^ 2) * x⁻¹ * Real.exp (c * x) :=
                  mul_le_mul_of_nonneg_left hexp_ge2 (by positivity)
          have h2 : 1 * Real.exp (-c * x) ≤ (1 / c) * x⁻¹ := by
            rw [one_mul, he_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
            calc ((1 / c) * x⁻¹)⁻¹ = c * x := by field_simp [hc.ne', hx_pos.ne']
              _ ≤ Real.exp (c * x) := hexp_ge1
          calc (x / (2 * p) + 1) * Real.exp (-c * x)
              = (x / (2 * p)) * Real.exp (-c * x) + 1 * Real.exp (-c * x) := by ring
            _ ≤ ((1 / (2 * p)) * (2 / c ^ 2) + 1 / c) * x⁻¹ := by linarith
            _ ≤ ((1 / (2 * p)) * (2 / c ^ 2) + 1 / c) *
                  (6 ^ (p / 2) * (v : ℝ) ^ (-p / 2)) :=
                mul_le_mul_of_nonneg_left hx_inv_le (by positivity)
            _ = (6 ^ (p / 2) * ((1 / (2 * p)) * (2 / c ^ 2) + 1 / c)) *
                  (v : ℝ) ^ (-p / 2) := by ring
        calc ∑ s₁ ∈ Finset.Ico 1 t, ∑ s₂ ∈ S_lo s₁,
              (s₁ : ℝ) ^ (-p / 2) * (s₂ : ℝ) ^ (-p / 2) *
                paMeasure.real ({ω | paNumVertices p s₁ ω + a = u + 2} ∩
                  {ω | paNumVertices p s₂ ω + b = v + 2})
            ≤ ∑ s₁ ∈ Finset.Ico 1 t,
                if s₁ ∈ Finset.Ico 1 M then
                  ((6 ^ (p / 2) / p) * (u : ℝ) ^ (-p / 2)) * Real.exp (-c * x)
                else 0 := Finset.sum_le_sum hinner_lo
          _ ≤ ∑ _s₁ ∈ Finset.Ico 1 M,
                ((6 ^ (p / 2) / p) * (u : ℝ) ^ (-p / 2)) * Real.exp (-c * x) := by
              rw [← Finset.sum_filter]
              refine Finset.sum_le_sum_of_subset_of_nonneg
                (fun s₁ hs₁ ↦ (Finset.mem_filter.mp hs₁).2) (fun _ _ _ ↦ by positivity)
          _ = ((Finset.Ico 1 M).card : ℝ) *
                (((6 ^ (p / 2) / p) * (u : ℝ) ^ (-p / 2)) * Real.exp (-c * x)) := by
              simp only [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (x / (2 * p) + 1) *
                (((6 ^ (p / 2) / p) * (u : ℝ) ^ (-p / 2)) * Real.exp (-c * x)) :=
              mul_le_mul_of_nonneg_right hM_card (by positivity)
          _ = ((6 ^ (p / 2) / p) * (u : ℝ) ^ (-p / 2)) *
                ((x / (2 * p) + 1) * Real.exp (-c * x)) := by ring
          _ ≤ ((6 ^ (p / 2) / p) * (u : ℝ) ^ (-p / 2)) *
                ((6 ^ (p / 2) * ((1 / (2 * p)) * (2 / c ^ 2) + 1 / c)) *
                  (v : ℝ) ^ (-p / 2)) :=
              mul_le_mul_of_nonneg_left h_exp_bound (by positivity)
          _ = ((6 ^ (p / 2) * (6 ^ (p / 2) / p)) * ((1 / (2 * p)) * (2 / c ^ 2) + 1 / c)) *
                (u : ℝ) ^ (-p / 2) * (v : ℝ) ^ (-p / 2) := by ring
      have h_off_part : ∀ s₁ ∈ Finset.Ico 1 t,
          (∑ s₂ ∈ (Finset.Ico 1 t).filter (fun s₂ ↦ s₁ < s₂),
            (s₁ : ℝ) ^ (-p / 2) * (s₂ : ℝ) ^ (-p / 2) *
              paMeasure.real ({ω | paNumVertices p s₁ ω + a = u + 2} ∩
                {ω | paNumVertices p s₂ ω + b = v + 2})) =
          (∑ s₂ ∈ S_hi s₁,
            (s₁ : ℝ) ^ (-p / 2) * (s₂ : ℝ) ^ (-p / 2) *
              paMeasure.real ({ω | paNumVertices p s₁ ω + a = u + 2} ∩
                {ω | paNumVertices p s₂ ω + b = v + 2})) +
          (∑ s₂ ∈ S_lo s₁,
            (s₁ : ℝ) ^ (-p / 2) * (s₂ : ℝ) ^ (-p / 2) *
              paMeasure.real ({ω | paNumVertices p s₁ ω + a = u + 2} ∩
                {ω | paNumVertices p s₂ ω + b = v + 2})) := fun s₁ _ ↦
        (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      calc ∑ s₁ ∈ Finset.Ico 1 t,
            ∑ s₂ ∈ (Finset.Ico 1 t).filter (fun s₂ ↦ s₁ < s₂),
              (s₁ : ℝ) ^ (-p / 2) * (s₂ : ℝ) ^ (-p / 2) *
                paMeasure.real ({ω | paNumVertices p s₁ ω + a = u + 2} ∩
                  {ω | paNumVertices p s₂ ω + b = v + 2})
          = (∑ s₁ ∈ Finset.Ico 1 t, ∑ s₂ ∈ S_hi s₁,
              (s₁ : ℝ) ^ (-p / 2) * (s₂ : ℝ) ^ (-p / 2) *
                paMeasure.real ({ω | paNumVertices p s₁ ω + a = u + 2} ∩
                  {ω | paNumVertices p s₂ ω + b = v + 2})) +
            (∑ s₁ ∈ Finset.Ico 1 t, ∑ s₂ ∈ S_lo s₁,
              (s₁ : ℝ) ^ (-p / 2) * (s₂ : ℝ) ^ (-p / 2) *
                paMeasure.real ({ω | paNumVertices p s₁ ω + a = u + 2} ∩
                  {ω | paNumVertices p s₂ ω + b = v + 2})) := by
            rw [Finset.sum_congr rfl h_off_part]; exact Finset.sum_add_distrib
        _ ≤ ((6 ^ (p / 2) * (2 ^ (p / 2) * (2 * p) ^ (p / 2) / p)) * C₁) *
              (u : ℝ) ^ (-p / 2) * (v : ℝ) ^ (-p / 2) +
            ((6 ^ (p / 2) * (6 ^ (p / 2) / p)) * ((1 / (2 * p)) * (2 / c ^ 2) + 1 / c)) *
              (u : ℝ) ^ (-p / 2) * (v : ℝ) ^ (-p / 2) := add_le_add h_hi_sum h_lo_sum
        _ = K * (u : ℝ) ^ (-p / 2) * (v : ℝ) ^ (-p / 2) := by dsimp [K]; ring
    calc ∑ s₁ ∈ Finset.Ico 1 t, ∑ s₂ ∈ (Finset.Ico 1 t).filter (fun s₂ ↦ s₁ ≤ s₂),
          (s₁ : ℝ) ^ (-p / 2) * (s₂ : ℝ) ^ (-p / 2) *
            paMeasure.real ({ω | paNumVertices p s₁ ω + a = u + 2} ∩
              {ω | paNumVertices p s₂ ω + b = v + 2})
        = (∑ s₁ ∈ Finset.Ico 1 t,
            (s₁ : ℝ) ^ (-p / 2) * (s₁ : ℝ) ^ (-p / 2) *
              paMeasure.real ({ω | paNumVertices p s₁ ω + a = u + 2} ∩
                {ω | paNumVertices p s₁ ω + b = v + 2})) +
          (∑ s₁ ∈ Finset.Ico 1 t,
            ∑ s₂ ∈ (Finset.Ico 1 t).filter (fun s₂ ↦ s₁ < s₂),
              (s₁ : ℝ) ^ (-p / 2) * (s₂ : ℝ) ^ (-p / 2) *
                paMeasure.real ({ω | paNumVertices p s₁ ω + a = u + 2} ∩
                  {ω | paNumVertices p s₂ ω + b = v + 2})) := by
          rw [Finset.sum_congr rfl h_split_s₂]; exact Finset.sum_add_distrib
      _ ≤ (6 ^ p / p) * (u : ℝ) ^ (-p / 2) * (v : ℝ) ^ (-p / 2) +
          K * (u : ℝ) ^ (-p / 2) * (v : ℝ) ^ (-p / 2) := add_le_add h_diag h_off
      _ = (K + 6 ^ p / p) * (u : ℝ) ^ (-p / 2) * (v : ℝ) ^ (-p / 2) := by ring
  have h_part : ∑ s₁ ∈ Finset.Ico 1 t, ∑ s₂ ∈ Finset.Ico 1 t,
        (s₁ : ℝ) ^ (-p / 2) * (s₂ : ℝ) ^ (-p / 2) *
          paMeasure.real ({ω | paNumVertices p s₁ ω + d₁ = j + 2} ∩
            {ω | paNumVertices p s₂ ω + d₂ = k + 2}) ≤
      (∑ s₁ ∈ Finset.Ico 1 t, ∑ s₂ ∈ (Finset.Ico 1 t).filter (fun s₂ ↦ s₁ ≤ s₂),
        (s₁ : ℝ) ^ (-p / 2) * (s₂ : ℝ) ^ (-p / 2) *
          paMeasure.real ({ω | paNumVertices p s₁ ω + d₁ = j + 2} ∩
            {ω | paNumVertices p s₂ ω + d₂ = k + 2})) +
      (∑ s₂ ∈ Finset.Ico 1 t, ∑ s₁ ∈ (Finset.Ico 1 t).filter (fun s₁ ↦ s₂ ≤ s₁),
        (s₂ : ℝ) ^ (-p / 2) * (s₁ : ℝ) ^ (-p / 2) *
          paMeasure.real ({ω | paNumVertices p s₂ ω + d₂ = k + 2} ∩
            {ω | paNumVertices p s₁ ω + d₁ = j + 2})) := by
    have hsplit : ∀ s₁ ∈ Finset.Ico 1 t,
        (∑ s₂ ∈ Finset.Ico 1 t,
          (s₁ : ℝ) ^ (-p / 2) * (s₂ : ℝ) ^ (-p / 2) *
            paMeasure.real ({ω | paNumVertices p s₁ ω + d₁ = j + 2} ∩
              {ω | paNumVertices p s₂ ω + d₂ = k + 2})) =
        (∑ s₂ ∈ (Finset.Ico 1 t).filter (fun s₂ ↦ s₁ ≤ s₂),
          (s₁ : ℝ) ^ (-p / 2) * (s₂ : ℝ) ^ (-p / 2) *
            paMeasure.real ({ω | paNumVertices p s₁ ω + d₁ = j + 2} ∩
              {ω | paNumVertices p s₂ ω + d₂ = k + 2})) +
        (∑ s₂ ∈ (Finset.Ico 1 t).filter (fun s₂ ↦ ¬ s₁ ≤ s₂),
          (s₁ : ℝ) ^ (-p / 2) * (s₂ : ℝ) ^ (-p / 2) *
            paMeasure.real ({ω | paNumVertices p s₁ ω + d₁ = j + 2} ∩
              {ω | paNumVertices p s₂ ω + d₂ = k + 2})) := fun s₁ _ ↦
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    refine add_le_add le_rfl ?_
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_filter]
    refine Finset.sum_le_sum fun s₂ _ ↦ ?_
    have hcomm_term :
        (∑ s₁ ∈ (Finset.Ico 1 t).filter (fun x ↦ ¬x ≤ s₂),
          (s₁ : ℝ) ^ (-p / 2) * (s₂ : ℝ) ^ (-p / 2) *
            paMeasure.real ({ω | paNumVertices p s₁ ω + d₁ = j + 2} ∩
              {ω | paNumVertices p s₂ ω + d₂ = k + 2})) =
        ∑ s₁ ∈ (Finset.Ico 1 t).filter (fun x ↦ ¬x ≤ s₂),
          (s₂ : ℝ) ^ (-p / 2) * (s₁ : ℝ) ^ (-p / 2) *
            paMeasure.real ({ω | paNumVertices p s₂ ω + d₂ = k + 2} ∩
              {ω | paNumVertices p s₁ ω + d₁ = j + 2}) := by
      refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
      rw [Set.inter_comm]; ring
    rw [hcomm_term]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun s₁ hs₁ ↦
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs₁).1,
          by have := (Finset.mem_filter.mp hs₁).2; omega⟩)
      (fun _ _ _ ↦ by positivity)
  have h1 := h_one_side d₁ d₂ j k hd₁ hd₂ hj (by omega)
  have h2 := h_one_side d₂ d₁ k j hd₂ hd₁ (by omega) hj
  calc ∑ s₁ ∈ Finset.Ico 1 t, ∑ s₂ ∈ Finset.Ico 1 t,
        (s₁ : ℝ) ^ (-p / 2) * (s₂ : ℝ) ^ (-p / 2) *
          paMeasure.real ({ω | paNumVertices p s₁ ω + d₁ = j + 2} ∩
            {ω | paNumVertices p s₂ ω + d₂ = k + 2})
      ≤ (K + 6 ^ p / p) * (j : ℝ) ^ (-p / 2) * (k : ℝ) ^ (-p / 2) +
          (K + 6 ^ p / p) * (k : ℝ) ^ (-p / 2) * (j : ℝ) ^ (-p / 2) :=
        h_part.trans (add_le_add h1 h2)
    _ = 2 * (K + 6 ^ p / p) * (j : ℝ) ^ (-p / 2) * (k : ℝ) ^ (-p / 2) := by ring

end Papers.arxiv_1901_02486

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

public import Papers.arxiv_1904_12503.MeasureHelpers

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Papers.arxiv_1904_12503.MultiplicativeChernoff

/-!
# High-Probability Vertex Dominance Near the Center of Hyperbolic Random Graphs

This module proves Lemma `lem:whp-domination-near-center` (`whp_domination_near_center`) and
Corollary `col:dominance-removes-inner-disk` (`whp_dominance_removes_inner_disk`,
`whp_dominance_removes_inner_disk_of_gt_eight_div`,
`dominance_removes_inner_disk_tendsto_of_gt_four_div`), together with the union-bound threshold
sharpness witness `counterexample_union_threshold_four_div`, from Section 3.1 of
Bläsius–Fischbeck–Friedrich–Katzmann (`arXiv:1904.12503`).
-/

public section

namespace Papers.arxiv_1904_12503

open MeasureTheory ProbabilityTheory Filter Real
open scoped MeasureTheory ENNReal

private lemma small_degree_prob_le {R α ρ γ' t ε₀ : ℝ} {m : ℕ}
    (hR_pos : 0 < R) (hα_pos : 0 < α) (ht_nn : 0 ≤ t)
    (htilt : 2 ≤ (1 - Real.exp (-t)) * γ' - t * ε₀)
    (hmean : ∀ u : PolarPoint, InDisk R u → u.r ≤ ρ →
      γ' * Real.log ((m + 1 : ℕ) : ℝ) ≤
        (m : ℝ) * (hrgPointMeasure R α).real (hypBall u R ∩ {p | InDisk R p})) :
    (Measure.pi fun _ : Fin (m + 1) => hrgPointMeasure R α).real
      {ω | ∃ i : Fin (m + 1), (ω i).r ≤ ρ ∧
        ((hrgGraph R ω).degree i : ℝ) ≤ ε₀ * Real.log ((m + 1 : ℕ) : ℝ)} ≤
      ((m + 1 : ℕ) : ℝ) ^ (1 - (2 : ℝ)) := by
  classical
  have := isProbabilityMeasure_hrgPointMeasure hR_pos hα_pos
  have hn_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  refine (measureReal_exists_fin_le
    (b := ((m + 1 : ℕ) : ℝ) ^ (-(2 : ℝ))) fun i => ?_).trans_eq
    (by rw [← Real.rpow_one_add' hn_pos.le (by norm_num), ← sub_eq_add_neg])
  let Q : Set (PolarPoint × PolarPoint) := {q | hypDist q.1 q.2 ≤ R ∧ InDisk R q.2}
  have hQ : MeasurableSet Q :=
    (measurableSet_le (measurable_hypDist measurable_fst measurable_snd) measurable_const).inter
      ((measurableSet_inDisk R).preimage measurable_snd)
  have hsub_i : {ω : Fin (m + 1) → PolarPoint | (ω i).r ≤ ρ ∧
      ((hrgGraph R ω).degree i : ℝ) ≤ ε₀ * Real.log ((m + 1 : ℕ) : ℝ)} ⊆
      {ω | (ω i).r ≤ ρ ∧ ((Finset.univ.filter fun j : Fin m =>
        (ω i, ω (i.succAbove j)) ∈ Q).card : ℝ) ≤ ε₀ * Real.log ((m + 1 : ℕ) : ℝ)} :=
    fun ω ⟨hur, hdeg⟩ => ⟨hur, le_trans (by
      rw [hrgGraph_degree_eq_succAbove_count]
      exact_mod_cast Finset.card_le_card fun j hj =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hj).2 : _ ∈ Q).1⟩) hdeg⟩
  refine (measureReal_mono hsub_i).trans ?_
  let F₂ : PolarPoint → (Fin m → PolarPoint) → Prop := fun u ω' =>
    u.r ≤ ρ ∧ ((Finset.univ.filter fun j : Fin m => (u, ω' j) ∈ Q).card : ℝ) ≤
      ε₀ * Real.log ((m + 1 : ℕ) : ℝ)
  have hFm : MeasurableSet {z : PolarPoint × (Fin m → PolarPoint) | F₂ z.1 z.2} :=
    (measurableSet_le (measurable_polarPoint_r.comp measurable_fst) measurable_const).inter
      (measurableSet_le (measurable_pair_count hQ) measurable_const)
  refine measureReal_pi_cond_one_le (F := F₂) hR_pos hα_pos i hFm (by positivity) fun u hu => ?_
  dsimp only [F₂]
  by_cases hur : u.r ≤ ρ
  · have hAu : MeasurableSet (hypBall u R ∩ {p | InDisk R p}) :=
      hQ.preimage (measurable_const.prodMk measurable_id)
    have hset : {ω' : Fin m → PolarPoint | u.r ≤ ρ ∧
        ((Finset.univ.filter fun j : Fin m => (u, ω' j) ∈ Q).card : ℝ) ≤
          ε₀ * Real.log ((m + 1 : ℕ) : ℝ)} =
        {ω' | ((Finset.univ.filter fun j : Fin m =>
          ω' j ∈ hypBall u R ∩ {p | InDisk R p}).card : ℝ) ≤
          ε₀ * Real.log ((m + 1 : ℕ) : ℝ)} := by ext ω'; simp [hur, Q, mem_hypBall_iff]
    rw [hset]
    refine (measureReal_pi_card_le_exp_tilt m hAu (hmean u hu hur) ht_nn).trans ?_
    rw [Real.rpow_def_of_pos hn_pos]
    refine Real.exp_le_exp.mpr ?_
    have hlog_nn : 0 ≤ Real.log ((m + 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.succ_pos m)
    linarith [mul_le_mul_of_nonneg_right htilt hlog_nn]
  · have hem : {ω' : Fin m → PolarPoint | u.r ≤ ρ ∧
        ((Finset.univ.filter fun j : Fin m => (u, ω' j) ∈ Q).card : ℝ) ≤
          ε₀ * Real.log ((m + 1 : ℕ) : ℝ)} = ∅ := by simp [hur]
    rw [hem, measureReal_empty]; positivity

private lemma large_degree_prob_le {R α r₁ τ s_hi ε₀ : ℝ} {m : ℕ}
    (hR_pos : 0 < R) (hα_pos : 0 < α) (hε₀_pos : 0 < ε₀) (hτ : τ = ε₀ * Real.log ((m + 1 : ℕ) : ℝ))
    (hs_hi : s_hi = Real.exp (-(4 / ε₀ + 2)))
    (hmean : ∀ v : PolarPoint, InDisk R v → r₁ < v.r →
      (m : ℝ) * (hrgPointMeasure R α).real (hypBall v R ∩ {p | InDisk R p}) ≤ s_hi * τ) :
    (Measure.pi fun _ : Fin (m + 1) => hrgPointMeasure R α).real
      {ω | ∃ i : Fin (m + 1), r₁ < (ω i).r ∧
        τ ≤ ((hrgGraph R ω).degree i : ℝ)} ≤
      ((m + 1 : ℕ) : ℝ) ^ (1 - (2 : ℝ)) := by
  classical
  have := isProbabilityMeasure_hrgPointMeasure hR_pos hα_pos
  have hn_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  have hs_pos : 0 < s_hi := hs_hi ▸ Real.exp_pos _
  have hlog_nn : 0 ≤ Real.log ((m + 1 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.succ_pos m)
  let Q : Set (PolarPoint × PolarPoint) := {q | hypDist q.1 q.2 ≤ R ∧ InDisk R q.2}
  have hQ : MeasurableSet Q :=
    (measurableSet_le (measurable_hypDist measurable_fst measurable_snd) measurable_const).inter
      ((measurableSet_inDisk R).preimage measurable_snd)
  let B₀ : Set (Fin (m + 1) → PolarPoint) := {ω | ¬ ∀ k, InDisk R (ω k)}
  let B' : Set (Fin (m + 1) → PolarPoint) := {ω | ∃ i : Fin (m + 1), r₁ < (ω i).r ∧
    τ ≤ ((Finset.univ.filter fun j : Fin m => (ω i, ω (i.succAbove j)) ∈ Q).card : ℝ)}
  have h0 : (Measure.pi fun _ : Fin (m + 1) => hrgPointMeasure R α).real B₀ = 0 := by
    rw [Measure.real, hrgMeasure_not_forall_inDisk_eq_zero hR_pos hα_pos, ENNReal.toReal_zero]
  have hsub3 : {ω : Fin (m + 1) → PolarPoint | ∃ i, r₁ < (ω i).r ∧
      τ ≤ ((hrgGraph R ω).degree i : ℝ)} ⊆ B₀ ∪ B' := fun ω ⟨i, hr, hd⟩ => by
    by_cases hb : ω ∈ B₀
    · exact Or.inl hb
    · exact Or.inr ⟨i, hr, hd.trans (by
        rw [hrgGraph_degree_eq_succAbove_count]
        have hle : (Finset.univ.filter fun j : Fin m =>
            hypDist (ω i) (ω (i.succAbove j)) ≤ R).card ≤
            (Finset.univ.filter fun j : Fin m => (ω i, ω (i.succAbove j)) ∈ Q).card :=
          Finset.card_le_card fun j hj => by
            have hj' : hypDist (ω i) (ω (i.succAbove j)) ≤ R := (Finset.mem_filter.mp hj).2
            have hin : InDisk R (ω (i.succAbove j)) := not_not.mp hb _
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj', hin⟩
        exact_mod_cast hle)⟩
  have hred : (Measure.pi fun _ : Fin (m + 1) => hrgPointMeasure R α).real
      {ω | ∃ i, r₁ < (ω i).r ∧ τ ≤ ((hrgGraph R ω).degree i : ℝ)} ≤
      (Measure.pi fun _ : Fin (m + 1) => hrgPointMeasure R α).real B' :=
    (measureReal_mono hsub3).trans ((measureReal_union_le B₀ B').trans (by rw [h0, zero_add]))
  refine hred.trans ((measureReal_exists_fin_le (b := ((m + 1 : ℕ) : ℝ) ^ (-(2 : ℝ)))
    fun i => ?_).trans_eq (by rw [← Real.rpow_one_add' hn_pos.le (by norm_num), ← sub_eq_add_neg]))
  let F₃ : PolarPoint → (Fin m → PolarPoint) → Prop := fun v ω' =>
    r₁ < v.r ∧ τ ≤ ((Finset.univ.filter fun j : Fin m => (v, ω' j) ∈ Q).card : ℝ)
  have hFm : MeasurableSet {z : PolarPoint × (Fin m → PolarPoint) | F₃ z.1 z.2} :=
    (measurableSet_lt measurable_const (measurable_polarPoint_r.comp measurable_fst)).inter
      (measurableSet_le measurable_const (measurable_pair_count hQ))
  refine measureReal_pi_cond_one_le (F := F₃) hR_pos hα_pos i hFm (by positivity) fun v hv => ?_
  dsimp only [F₃]
  by_cases hvr : r₁ < v.r
  · have hAv : MeasurableSet (hypBall v R ∩ {p | InDisk R p}) :=
      hQ.preimage (measurable_const.prodMk measurable_id)
    have hcanc : (1 + (s_hi⁻¹ - 1)) * (s_hi * τ) = τ := by field_simp [hs_pos.ne']; ring
    have hset : {ω' : Fin m → PolarPoint | F₃ v ω'} = {ω' | (1 + (s_hi⁻¹ - 1)) * (s_hi * τ) ≤
        ∑ j : Fin m, (hypBall v R ∩ {p | InDisk R p}).indicator (fun _ => (1 : ℝ)) (ω' j)} := by
      ext ω'; simp only [Set.mem_ofPred_eq, ← card_filter_eq_sum_indicator, hcanc]
      simp [F₃, hvr, Q, mem_hypBall_iff]
    change (Measure.pi fun _ : Fin m => hrgPointMeasure R α).real {ω' | F₃ v ω'} ≤ _; rw [hset]
    have hδ : 0 ≤ s_hi⁻¹ - 1 := by
      rw [hs_hi, ← Real.exp_neg, neg_neg]
      linarith [Real.one_le_exp (show 0 ≤ 4 / ε₀ + 2 by positivity)]
    refine (measureReal_sum_ge_one_add_mul_le_exp_log
      (s := Finset.univ) (iIndepFun_indicator_pi m hAv)
      (fun j => ((measurable_const.indicator hAv).comp (measurable_pi_apply j)).aemeasurable)
      (fun j _ => .of_forall fun ω' => by
        by_cases h : ω' j ∈ hypBall v R ∩ {p | InDisk R p} <;> simp [h])
      (by rw [sum_integral_indicator_pi m hAv]; exact hmean v hv hvr) hδ).trans ?_
    rw [Real.rpow_def_of_pos hn_pos]; refine Real.exp_le_exp.mpr ?_
    have h1δ : 1 + (s_hi⁻¹ - 1) = Real.exp (4 / ε₀ + 2) := by
      rw [hs_hi, ← Real.exp_neg, neg_neg]; ring
    have hps : s_hi * Real.exp (4 / ε₀ + 2) = 1 := by rw [hs_hi, ← Real.exp_add]; simp
    have hsi : s_hi * s_hi⁻¹ = 1 := mul_inv_cancel₀ hs_pos.ne'
    have hcalc : s_hi * τ * (s_hi⁻¹ - 1 - (1 + (s_hi⁻¹ - 1)) * Real.log (1 + (s_hi⁻¹ - 1))) =
        τ * (1 - s_hi - (4 / ε₀ + 2)) := by
      rw [h1δ, Real.log_exp]
      calc s_hi * τ * (s_hi⁻¹ - 1 - Real.exp (4 / ε₀ + 2) * (4 / ε₀ + 2))
          = τ * (s_hi * s_hi⁻¹ - s_hi - (s_hi * Real.exp (4 / ε₀ + 2)) * (4 / ε₀ + 2)) := by ring
        _ = _ := by rw [hsi, hps, one_mul]
    rw [hcalc]
    have hτ_nn : 0 ≤ τ := hτ ▸ mul_nonneg hε₀_pos.le hlog_nn
    have hm := mul_le_mul_of_nonneg_left (show 1 - s_hi - (4 / ε₀ + 2) ≤ -(4 / ε₀) by linarith)
      hτ_nn
    have hτc : τ * -(4 / ε₀) = -4 * Real.log ((m + 1 : ℕ) : ℝ) := by
      rw [hτ]; field_simp [hε₀_pos.ne']
    linarith
  · have hem : {ω' : Fin m → PolarPoint | r₁ < v.r ∧
        τ ≤ ((Finset.univ.filter fun j : Fin m => (v, ω' j) ∈ Q).card : ℝ)} = ∅ := by simp [hvr]
    rw [hem, measureReal_empty]; positivity

private lemma no_dominator_prob_le {R α ρ r₁ β : ℝ} {m : ℕ}
    (hR_pos : 0 < R) (hα_pos : 0 < α) (hβ : 1 < β)
    (hρ_lo : R / 2 ≤ ρ) (hρ_r₁ : ρ ≤ r₁) (hr₁_R : r₁ ≤ R)
    (hmean : ∀ φ ∈ Set.Icc 0 (2 * Real.pi),
      β * Real.log ((m + 1 : ℕ) : ℝ) ≤ (m : ℝ) *
        ((hrgPointMeasure R α).real (domArea R ⟨ρ, φ⟩) -
          (hrgPointMeasure R α).real (domArea R ⟨ρ, φ⟩ ∩ {p | p.r ≤ r₁}))) :
    (Measure.pi fun _ : Fin (m + 1) => hrgPointMeasure R α).real
      {ω | ∃ i : Fin (m + 1), InDisk R (ω i) ∧ (ω i).r ≤ ρ ∧
        ∀ j : Fin m, ¬ (ω (i.succAbove j) ∈ domArea R (ω i) ∧ r₁ < (ω (i.succAbove j)).r)} ≤
      ((m + 1 : ℕ) : ℝ) ^ (1 - β) := by
  have := isProbabilityMeasure_hrgPointMeasure hR_pos hα_pos
  have hn_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  refine (measureReal_exists_fin_le (b := ((m + 1 : ℕ) : ℝ) ^ (-β)) fun i => ?_).trans_eq
    (by rw [← Real.rpow_one_add' hn_pos.le (by linarith), ← sub_eq_add_neg])
  let Dρ (u : PolarPoint) : Set PolarPoint :=
    {p | InDisk R p ∧ r₁ < p.r ∧ angularDist u.φ p.φ ≤ maxAngle R ρ R - maxAngle R p.r R}
  have hsub : {ω : Fin (m + 1) → PolarPoint | InDisk R (ω i) ∧ (ω i).r ≤ ρ ∧
      ∀ j : Fin m, ¬ (ω (i.succAbove j) ∈ domArea R (ω i) ∧ r₁ < (ω (i.succAbove j)).r)} ⊆
      {ω | (ω i).r ≤ ρ ∧ ∀ j : Fin m, ω (i.succAbove j) ∉ Dρ (ω i)} := fun ω ⟨hui, hur, hm'⟩ => by
    have huρ : InDisk R ⟨ρ, (ω i).φ⟩ := ⟨by linarith, hρ_r₁.trans hr₁_R, hui.2.2⟩
    refine ⟨hur, fun j hj => hm' j ⟨?_, hj.2.1⟩⟩
    have hdomρ : ω (i.succAbove j) ∈ domArea R ⟨ρ, (ω i).φ⟩ :=
      domination_angle_sufficient hR_pos huρ hj.1 (hρ_r₁.trans hj.2.1.le) hj.2.2
    exact domArea_subset_of_radius_le hR_pos hui huρ hur rfl hdomρ
  have hQm : MeasurableSet {q : PolarPoint × PolarPoint | q.2 ∈ Dρ q.1} :=
    ((measurableSet_inDisk R).preimage measurable_snd).inter
      ((measurableSet_Ioi.preimage (measurable_polarPoint_r.comp measurable_snd)).inter
        (measurableSet_le (measurable_angularDist (measurable_polarPoint_φ.comp measurable_fst)
            (measurable_polarPoint_φ.comp measurable_snd))
          (measurable_const.sub (measurable_maxAngle_right R |>.comp
            ((measurable_polarPoint_r.comp measurable_snd).prodMk measurable_const)))))
  let F₁ (u : PolarPoint) (ω' : Fin m → PolarPoint) : Prop := u.r ≤ ρ ∧ ∀ j, ω' j ∉ Dρ u
  have hFm : MeasurableSet {z : PolarPoint × (Fin m → PolarPoint) | F₁ z.1 z.2} := by
    have h2 : {z : PolarPoint × (Fin m → PolarPoint) | ∀ j, z.2 j ∉ Dρ z.1} =
        ⋂ j : Fin m, {z | (z.1, z.2 j) ∉ {q | q.2 ∈ Dρ q.1}} := by ext z; simp
    exact (measurableSet_le (measurable_polarPoint_r.comp measurable_fst) measurable_const).inter
      (h2 ▸ MeasurableSet.iInter fun j =>
        (hQm.preimage (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))).compl)
  refine (measureReal_mono hsub).trans
    (measureReal_pi_cond_one_le (F := F₁) hR_pos hα_pos i hFm (by positivity) fun u hu => ?_)
  dsimp only [F₁]
  by_cases hur : u.r ≤ ρ
  · have hDm : MeasurableSet (Dρ u) := hQm.preimage (measurable_const.prodMk measurable_id)
    have hu0 : InDisk R ⟨ρ, u.φ⟩ := ⟨by linarith, hρ_r₁.trans hr₁_R, hu.2.2⟩
    have hD0_eq : Dρ u = domArea R ⟨ρ, u.φ⟩ \ (domArea R ⟨ρ, u.φ⟩ ∩ {p | p.r ≤ r₁}) := by
      ext p; simp only [Dρ, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_ofPred_eq, not_and, not_le]
      exact ⟨fun ⟨hp, hg, ha⟩ =>
        ⟨domination_angle_sufficient hR_pos hu0 hp (hρ_r₁.trans hg.le) ha, fun _ => hg⟩,
        fun ⟨hd, hg⟩ => ⟨hd.1, hg hd,
          (mem_domArea_iff hR_pos hu0 (by dsimp; linarith) hd.1).mp hd |>.2⟩⟩
    have hshm : MeasurableSet (domArea R ⟨ρ, u.φ⟩ ∩ {p | p.r ≤ r₁}) := by
      have hd : domArea R ⟨ρ, u.φ⟩ = {p | InDisk R p ∧ ρ ≤ p.r ∧
          angularDist u.φ p.φ ≤ maxAngle R ρ R - maxAngle R p.r R} := by
        ext p; by_cases hp : InDisk R p
        · simp only [Set.mem_ofPred_eq, hp, true_and]
          exact mem_domArea_iff hR_pos hu0 (by dsimp; linarith) hp
        · simp [mem_domArea_iff_forall, hp]
      rw [hd]
      exact ((measurableSet_inDisk R).inter ((measurableSet_Ici.preimage
        measurable_polarPoint_r).inter (measurableSet_le
          (measurable_angularDist measurable_const measurable_polarPoint_φ)
          (measurable_const.sub (measurable_maxAngle_right R |>.comp
            (measurable_polarPoint_r.prodMk measurable_const)))))).inter
        (measurableSet_Iic.preimage measurable_polarPoint_r)
    have hge : β * Real.log ((m + 1 : ℕ) : ℝ) ≤ (m : ℝ) * (hrgPointMeasure R α).real (Dρ u) := by
      rw [hD0_eq, measureReal_sdiff Set.inter_subset_left hshm]
      exact hmean u.φ hu.2.2
    have hs : {ω' : Fin m → PolarPoint | u.r ≤ ρ ∧ ∀ j, ω' j ∉ Dρ u} =
        {ω' | ∀ j, ω' j ∉ Dρ u} := by simp [hur]
    rw [hs]
    exact (measureReal_pi_forall_notMem_le_exp m hDm).trans
      (by rw [Real.rpow_def_of_pos hn_pos]; exact Real.exp_le_exp.mpr (by linarith))
  · have hem : {ω' : Fin m → PolarPoint | u.r ≤ ρ ∧ ∀ j, ω' j ∉ Dρ u} = ∅ := by simp [hur]
    rw [hem, measureReal_empty]; positivity

/-- Quantitative strict-domination failure probability for every `c > 4 / kbar`. -/
theorem strict_domination_near_center_failure_le {α kbar c η : ℝ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (hκ : 0 < kbar) (hc : 4 / kbar < c)
    (hη_pos : 0 < η) (hη_lt : 1 < c * kbar / 4 - η) :
    ∀ᶠ n : ℕ in atTop,
      let R := hrgRadius kbar n
      let ρ := innerDiskCutoff kbar c n
      (hrgMeasure kbar α n).real
        {ω | ¬ ∀ u : Fin n, (ω u).r ≤ ρ →
          ∃ v : Fin n, Dominates (hrgGraph R ω) u v ∧
            (hrgGraph R ω).degree v < (hrgGraph R ω).degree u} ≤
        3 * (n : ℝ) ^ (1 - min (c * kbar / 4 - η) 2) := by
  classical
  have hc_pos : 0 < c := lt_trans (by positivity) hc
  have hα_pos : 0 < α := by linarith
  have hαh : 0 < α - 1 / 2 := by linarith
  obtain ⟨Cd, hCd, hdom_asymp⟩ := domination_probability_asymptotic hα_lo hα_hi hκ
  obtain ⟨Cn, hCn, hnbhd⟩ := neighborhood_measure_bounds hα_lo hα_hi hκ
  have hcut := eventually_innerDiskCutoff_bounds hα_lo hα_hi hκ hc_pos
  have hlog_tend : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  -- Eventual smallness conditions for `E_dom`, `E_lo`, and `E_hi`:
  -- Note `α / (4 * (α - 1/2)) * (c * kbar) > 2 * 4 = 8` since `α / (α - 1/2) > 2` and `c * kbar >
  -- 4`!
  have hck_gt4 : 4 < c * kbar := (div_lt_iff₀ hκ).mp hc
  have hratio_gt2 : 2 < α / (α - 1 / 2) := by rw [lt_div_iff₀ hαh]; linarith
  -- In `E_lo`, for `r(u) ≤ ρ`, `(n - 1) * μ(B_u(R)) ≥ M_lo := (7 / 4) * (c * kbar / 4) * log n`.
  -- Wait: `(n - 1) * (α / ((α - 1/2) π)) * (π kbar / (8 n)) * (c log n) = ((n-1)/n) * (α /
  -- (2(α-1/2))) * (c kbar / 4) * log n`.
  -- Wait: `neighborhood_measure_lower_all_radii` had factor `α / ((α - 1/2) π)`, which is HALF the
  -- main term `2 α / ((α - 1/2) π)`! Let's use `(3 / 2) * α / ((α - 1/2) π)`? Even with `1 * α`:
  -- `(α / (2(α - 1/2))) * (c kbar / 4) > 1 * (c kbar / 4)`!
  -- Even better: from `neighborhood_measure_bounds` directly, the main term is `2 α / ((α - 1/2)
  -- π)`,
  -- so `(n - 1) * μ(B_u(R)) ≥ (7 / 8) * (2 α / ((α - 1/2) π)) * (π kbar / 8) * c log n = (7 / 4) *
  -- (α / (2(α-1/2))) * (c kbar / 4) * log n > (7 / 4) * (c kbar / 4) * log n`!
  -- Wait: for `c * kbar / 4 > 1`, we want `exp(t * a - (1 - e^{-t}) * M) ≤ n^{-2}`!
  -- Choose `t = 4`: `1 - e^{-4} ≥ 4/5`! And `M ≥ (15 / 8) * (2 α / ((α-1/2)π)) * (π kbar / 8) * c
  -- log n`?
  -- Wait: `(2 α / ((α - 1/2) π)) * (π kbar / 8) * c = (α / (α - 1/2)) * (c * kbar / 4) > 2 * 1 =
  -- 2`!
  -- YES!! Let `γ := (α / (α - 1 / 2)) * (c * kbar / 4)`. Since `α / (α - 1/2) > 2` and
  -- `c * kbar / 4 > 1`, we have `γ > 2` STRICTLY!!
  obtain ⟨γ, hγ_def⟩ : ∃ γ : ℝ, γ = (α / (α - 1 / 2)) * (c * kbar / 4) := ⟨_, rfl⟩
  have hγ_gt2 : 2 < γ := by
    rw [hγ_def]
    have h1 : 1 < c * kbar / 4 := by linarith
    nlinarith
  obtain ⟨γ', hγ'_def⟩ : ∃ γ' : ℝ, γ' = (γ + 2) / 2 := ⟨_, rfl⟩
  have hγ'_gt2 : 2 < γ' := by rw [hγ'_def]; linarith
  have hγ'_lt : γ' < γ := by rw [hγ'_def]; linarith
  obtain ⟨t, ht_def⟩ : ∃ t : ℝ, t = max 1 (-Real.log ((γ' - 2) / (2 * γ'))) := ⟨_, rfl⟩
  have ht_pos : 0 < t := ht_def ▸ lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have het_le : Real.exp (-t) ≤ (γ' - 2) / (2 * γ') := by
    have hpos : 0 < (γ' - 2) / (2 * γ') := by positivity
    calc Real.exp (-t) ≤ Real.exp (Real.log ((γ' - 2) / (2 * γ'))) :=
          Real.exp_le_exp.mpr (by
            rw [ht_def]; linarith [le_max_right 1 (-Real.log ((γ' - 2) / (2 * γ')))])
      _ = (γ' - 2) / (2 * γ') := Real.exp_log hpos
  obtain ⟨ε₀, hε₀_def⟩ : ∃ ε₀ : ℝ, ε₀ = (γ' - 2) / (4 * t) := ⟨_, rfl⟩
  have hε₀_pos : 0 < ε₀ := by rw [hε₀_def]; positivity
  have htilt_ge2 : 2 ≤ (1 - Real.exp (-t)) * γ' - t * ε₀ := by
    have h1 : t * ε₀ = (γ' - 2) / 4 := by rw [hε₀_def]; field_simp [ht_pos.ne']
    have h2 : Real.exp (-t) * γ' ≤ (γ' - 2) / 2 := by
      have hm := mul_le_mul_of_nonneg_right het_le (show 0 ≤ γ' by linarith)
      have hc2 : (γ' - 2) / (2 * γ') * γ' = (γ' - 2) / 2 := by
        field_simp [(show γ' ≠ 0 by linarith)]
      linarith
    linarith
  -- Eventual bounds on `n`:
  -- 1. `D(u_ρ) \ {p.r ≤ r₁}` has `(n - 1) * μ ≥ (c * kbar / 4 - η) * log n`.
  have hn1_tend : Tendsto (fun n : ℕ => ((n : ℝ) - 1) / (n : ℝ)) atTop (nhds 1) := by
    have heq : ∀ᶠ n : ℕ in atTop, ((n : ℝ) - 1) / (n : ℝ) = 1 - 1 / (n : ℝ) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hne : (n : ℝ) ≠ 0 := by positivity
      field_simp [hne]
    refine Tendsto.congr' (heq.mono fun _ h => h.symm) ?_
    have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  have hev_dom : ∀ᶠ n : ℕ in atTop,
      (c * kbar / 4 - η) * Real.log (n : ℝ) ≤
        (((n : ℝ) - 1) / (n : ℝ)) * (c * kbar / 4) * Real.log (n : ℝ) *
          (1 - Real.exp (-α * 2 * Real.log (c * Real.log (n : ℝ))) -
            4 * Real.exp (-α * Real.log (c * Real.log (n : ℝ)))) - Cd := by
    have ht1 : Tendsto (fun n : ℕ =>
        (((n : ℝ) - 1) / (n : ℝ)) *
          (1 - Real.exp (-α * 2 * Real.log (c * Real.log (n : ℝ))) -
            4 * Real.exp (-α * Real.log (c * Real.log (n : ℝ))))) atTop (nhds 1) := by
      have hll : Tendsto (fun n : ℕ => Real.log (c * Real.log (n : ℝ))) atTop atTop :=
        Real.tendsto_log_atTop.comp (Tendsto.const_mul_atTop hc_pos hlog_tend)
      have he1 : Tendsto (fun n : ℕ => Real.exp (-α * 2 * Real.log (c * Real.log (n : ℝ))))
          atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp
          (tendsto_const_nhds.neg_mul_atTop (show -α * 2 < 0 by linarith) hll)
      have he2 : Tendsto (fun n : ℕ => 4 * Real.exp (-α * Real.log (c * Real.log (n : ℝ))))
          atTop (nhds 0) := by
        simpa using (Real.tendsto_exp_atBot.comp
          (tendsto_const_nhds.neg_mul_atTop (show -α < 0 by linarith) hll)).const_mul 4
      have hmid : Tendsto (fun n : ℕ =>
          1 - Real.exp (-α * 2 * Real.log (c * Real.log (n : ℝ))) -
            4 * Real.exp (-α * Real.log (c * Real.log (n : ℝ)))) atTop (nhds 1) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub he1).sub he2
      simpa using hn1_tend.mul hmid
    have hfrac : 1 - η / (2 * (c * kbar / 4)) < 1 := by
      have : 0 < η / (2 * (c * kbar / 4)) := by positivity
      linarith
    filter_upwards [ht1.eventually (lt_mem_nhds hfrac),
      hlog_tend.eventually_ge_atTop (2 * Cd / η)] with n ht hlg
    have hlog_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le (by positivity) hlg
    have hck_pos : 0 < c * kbar / 4 := by linarith
    have hm := mul_le_mul_of_nonneg_left ht.le (mul_pos hck_pos hlog_pos).le
    have hsimp : c * kbar / 4 * Real.log (n : ℝ) * (1 - η / (2 * (c * kbar / 4))) =
        (c * kbar / 4 - η / 2) * Real.log (n : ℝ) := by
      field_simp [hck_pos.ne']
    have hcd_le : Cd ≤ (η / 2) * Real.log (n : ℝ) := by
      have := (div_le_iff₀ hη_pos).mp hlg
      linarith
    linarith
  -- 2. For `r(u) ≤ ρ`, `(n - 1) * μ(B_u(R)) ≥ γ' * log n` (both `r(u) ≥ R/2` and `r(u) < R/2`).
  have hev_lo1 : ∀ᶠ n : ℕ in atTop,
      γ' ≤ (((n : ℝ) - 1) / (n : ℝ)) *
        (γ - Cn * (Real.pi * kbar * c / 8) * Real.exp (-(α - 1 / 2) * hrgRadius kbar n / 4)) := by
    have hdec : Tendsto (fun n : ℕ =>
        Cn * (Real.pi * kbar * c / 8) * Real.exp (-(α - 1 / 2) * hrgRadius kbar n / 4))
        atTop (nhds 0) := by
      rw [show (0 : ℝ) = Cn * (Real.pi * kbar * c / 8) * 0 by ring]
      refine Tendsto.const_mul _ (Real.tendsto_exp_atBot.comp ?_)
      have heq : (fun n => -(α - 1 / 2) * hrgRadius kbar n / 4) =
          fun n => (-((α - 1 / 2) / 4)) * hrgRadius kbar n := by ext n; ring
      rw [heq]
      exact tendsto_const_nhds.neg_mul_atTop (by linarith) (tendsto_hrgRadius_atTop hκ)
    have hprod : Tendsto (fun n : ℕ => (((n : ℝ) - 1) / (n : ℝ)) *
        (γ - Cn * (Real.pi * kbar * c / 8) * Real.exp (-(α - 1 / 2) * hrgRadius kbar n / 4)))
        atTop (nhds γ) := by
      simpa using hn1_tend.mul ((tendsto_const_nhds (x := γ)).sub hdec)
    exact (hprod.eventually (lt_mem_nhds hγ'_lt)).mono fun _ h => h.le
  have hev_lo2 : ∀ᶠ n : ℕ in atTop,
      γ' * Real.log (n : ℝ) ≤
        ((n : ℝ) - 1) * ((1 / 4 : ℝ) * Real.exp (-α * hrgRadius kbar n / 2)) := by
    have h1α : 0 < 1 - α := by linarith
    have hlim := (isLittleO_log_rpow_atTop h1α).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
    let K : ℝ := (1 / 8 : ℝ) * (Real.pi * kbar / 8) ^ α
    have hK : 0 < K := by positivity
    filter_upwards [hlim.eventually (gt_mem_nhds (show 0 < K / γ' by positivity)),
      eventually_ge_atTop 2] with n hlt hn2
    have hn_pos : (0 : ℝ) < n := by positivity
    have he_eq : Real.exp (-α * hrgRadius kbar n / 2) =
        (Real.pi * kbar / 8) ^ α * (n : ℝ) ^ (-α) := by
      rw [show -α * hrgRadius kbar n / 2 = (-hrgRadius kbar n / 2) * α by ring,
        Real.exp_mul, exp_neg_hrgRadius_div_two hκ (by omega),
        show Real.pi * kbar / (8 * (n : ℝ)) = (Real.pi * kbar / 8) * ((n : ℝ))⁻¹ by ring,
        Real.mul_rpow (by positivity) (by positivity),
        Real.inv_rpow hn_pos.le, Real.rpow_neg hn_pos.le]
    rw [he_eq]
    have hn_half : (n : ℝ) / 2 ≤ (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      linarith
    have hrpow : (n : ℝ) * (n : ℝ) ^ (-α) = (n : ℝ) ^ (1 - α) := by
      rw [← Real.rpow_one_add' hn_pos.le (by linarith), sub_eq_add_neg]
    have hle1 : γ' * Real.log (n : ℝ) ≤ K * (n : ℝ) ^ (1 - α) := by
      dsimp only [Function.comp_def] at hlt
      rw [div_lt_iff₀ (Real.rpow_pos_of_pos hn_pos _)] at hlt
      have hm := mul_lt_mul_of_pos_left hlt (show 0 < γ' by linarith)
      have hc2 : γ' * (K / γ' * (n : ℝ) ^ (1 - α)) = K * (n : ℝ) ^ (1 - α) := by
        field_simp [(show γ' ≠ 0 by linarith)]
      linarith
    calc γ' * Real.log (n : ℝ) ≤ K * (n : ℝ) ^ (1 - α) := hle1
      _ = ((n : ℝ) / 2) * ((1 / 4 : ℝ) * ((Real.pi * kbar / 8) ^ α * (n : ℝ) ^ (-α))) := by
          dsimp only [K]; rw [← hrpow]; ring
      _ ≤ ((n : ℝ) - 1) * ((1 / 4 : ℝ) * ((Real.pi * kbar / 8) ^ α * (n : ℝ) ^ (-α))) :=
          mul_le_mul_of_nonneg_right hn_half (by positivity)
  -- 3. For `r(v) ≥ r₁`, `n * μ(B_v(R)) = O(√(log n)) ≤ (ε₀ / (e + 2)) * log n` (so `c' = e + 2`
  --    has `(c' - (e - 1)) * (ε₀ / (e + 2)) = (3 / (e + 2)) * ε₀`, wait: pick `M_hi = ε₀ / c₁ * log
  -- n`
  --    so `c₁ * M_hi = ε₀ * log n` and `(c₁ - (e - 1)) * M_hi = (1 - (e - 1)/c₁) * ε₀ * log n` —
  --    even better! Pick `M_hi = (2 / (c₁ - (e - 1))) * log n`? Just pick `c₁ = 3 / ε₀ + Real.exp
  -- 1`!
  --    Then `M_hi = (ε₀ / c₁) * log n` has `c₁ * M_hi = ε₀ * log n` AND `(c₁ - (e - 1)) * M_hi ≥ 2
  -- * log n`?
  --    Wait: `(3/ε₀ + 1) * (ε₀ / (3/ε₀ + e)) = (3 + ε₀) / (3/ε₀ + e)` — NO! In
  -- `measureReal_sum_ge_mul_le_exp`
  --    we have `t = 1`, so `c₁ * M_hi = ε₀ * log n` gives `exp(-(ε₀ - (e-1)*M_hi/log n) * log n)`
  -- which is only
  --    `n^{-ε₀}`! Instead use `measureReal_sum_ge_one_add_mul_le_exp_log`:
  --    at `M_hi = ε₀ * Real.exp (-4 / ε₀ - 2) * log n` and `1 + δ = ε₀ * log n / M_hi = exp(4/ε₀ +
  -- 2)`,
  --    `M_hi * (δ - (1 + δ) * log(1 + δ)) = ε₀ * log n * (1 - M_hi/(ε₀ log n) - (4/ε₀ + 2)) ≤ -3 *
  -- log n`!!).
  obtain ⟨s_hi, hs_hi_def⟩ : ∃ s_hi : ℝ, s_hi = Real.exp (-(4 / ε₀ + 2)) := ⟨_, rfl⟩
  have hs_hi_pos : 0 < s_hi := hs_hi_def ▸ Real.exp_pos _
  have hev_hi : ∀ᶠ n : ℕ in atTop,
      ((2 * α / ((α - 1 / 2) * Real.pi)) + Cn) * (Real.pi * kbar / 8) * √(c * Real.log (n : ℝ)) ≤
        ε₀ * s_hi * Real.log (n : ℝ) := by
    let A_hi : ℝ := ((2 * α / ((α - 1 / 2) * Real.pi)) + Cn) * (Real.pi * kbar / 8) * √c
    have hA_pos : 0 < A_hi := by positivity
    filter_upwards [hlog_tend.eventually_ge_atTop (max 1 ((A_hi / (ε₀ * s_hi)) ^ 2))] with n hlg
    have hlog_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hlg)
    have hsq_le : A_hi / (ε₀ * s_hi) ≤ √(Real.log (n : ℝ)) := by
      have h2 := (le_max_right _ _).trans hlg
      simpa only [Real.sqrt_sq (show 0 ≤
        A_hi / (ε₀ * s_hi) by positivity)] using Real.sqrt_le_sqrt h2
    have hm := mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mp hsq_le)
      (Real.sqrt_nonneg (Real.log (n : ℝ)))
    calc ((2 * α / ((α - 1 / 2) * Real.pi)) + Cn) * (Real.pi * kbar / 8) * √(c * Real.log (n : ℝ))
        = A_hi * √(Real.log (n : ℝ)) := by
          dsimp only [A_hi]; rw [Real.sqrt_mul hc_pos.le]; ring
      _ ≤ √(Real.log (n : ℝ)) * (ε₀ * s_hi) * √(Real.log (n : ℝ)) := hm
      _ = ε₀ * s_hi * (√(Real.log (n : ℝ)) * √(Real.log (n : ℝ))) := by ring
      _ = ε₀ * s_hi * Real.log (n : ℝ) := by rw [Real.mul_self_sqrt hlog_pos.le]
  have hnbhd_dec1 : ∀ᶠ n : ℕ in atTop,
      Real.exp (-(α - 1 / 2) * hrgRadius kbar n / 4) ≤ 1 := by
    filter_upwards [(tendsto_hrgRadius_atTop hκ).eventually_ge_atTop 1] with n hR1
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  filter_upwards [hdom_asymp, hnbhd, hcut, hev_dom, hev_lo1, hev_lo2, hev_hi, hnbhd_dec1]
    with n hda hnb hc_bd hdom_n hlo1_n hlo2_n hhi_n hdec1
  clear hdom_asymp hnbhd hcut hlog_tend hn1_tend hev_dom hev_lo1 hev_lo2 hev_hi hnbhd_dec1
  obtain ⟨hn2, hR8, h1_lt_ll, hρ_lo, hρ_le_r₁, hr₁_le_R, he_ρ, he_r₁⟩ := hc_bd
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  obtain ⟨R, hR_def⟩ : ∃ R, R = hrgRadius kbar (m + 1) := ⟨_, rfl⟩
  obtain ⟨ρ, hρ_def⟩ : ∃ ρ, ρ = innerDiskCutoff kbar c (m + 1) := ⟨_, rfl⟩
  dsimp only at hda hnb ⊢
  rw [← hR_def, ← hρ_def]
  rw [← hR_def] at hda hnb hR8 hρ_lo hρ_le_r₁ hr₁_le_R he_r₁ hlo1_n hlo2_n hdec1
  rw [← hρ_def] at hρ_lo hρ_le_r₁ he_ρ
  obtain ⟨r₁, hr₁_def⟩ :
      ∃ r₁, r₁ = R - Real.log (Real.log (((m + 1 : ℕ) : ℝ) ^ c)) := ⟨_, rfl⟩
  rw [← hr₁_def] at hρ_le_r₁ hr₁_le_R he_r₁
  obtain ⟨τ, hτ_def⟩ : ∃ τ, τ = ε₀ * Real.log ((m + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hR_pos : 0 < R := by linarith
  have := isProbabilityMeasure_hrgPointMeasure hR_pos hα_pos
  have := isProbabilityMeasure_hrgMeasure (kbar := kbar) (α := α) (n := m + 1)
    (hR_def ▸ hR_pos) hα_pos
  have hn_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  have hlog_pos : 0 < Real.log ((m + 1 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < m + 1 by omega))
  have hlog_pow : Real.log (((m + 1 : ℕ) : ℝ) ^ c) = c * Real.log ((m + 1 : ℕ) : ℝ) :=
    Real.log_rpow hn_pos c
  have hτ_nn : 0 ≤ τ := by rw [hτ_def]; positivity
  -- Define the 3 bad events `Bad₁` (no deep dominator), `Bad₂` (small degree for `r(u) ≤ ρ`),
  -- `Bad₃` (large degree for `r(v) ≥ r₁`), plus null event `Bad₀` (not all in disk).
  let Bad₀ : Set (Fin (m + 1) → PolarPoint) := {ω | ¬ ∀ i, InDisk R (ω i)}
  let Bad₁ : Set (Fin (m + 1) → PolarPoint) :=
    {ω | ∃ i : Fin (m + 1), InDisk R (ω i) ∧ (ω i).r ≤ ρ ∧
      ∀ j : Fin m, ¬ (ω (i.succAbove j) ∈ domArea R (ω i) ∧ r₁ < (ω (i.succAbove j)).r)}
  let Bad₂ : Set (Fin (m + 1) → PolarPoint) :=
    {ω | ∃ i : Fin (m + 1), (ω i).r ≤ ρ ∧ ((hrgGraph R ω).degree i : ℝ) ≤ τ}
  let Bad₃ : Set (Fin (m + 1) → PolarPoint) :=
    {ω | ∃ i : Fin (m + 1), r₁ < (ω i).r ∧ τ ≤ ((hrgGraph R ω).degree i : ℝ)}
  have hcover : {ω : Fin (m + 1) → PolarPoint | ¬ ∀ u : Fin (m + 1), (ω u).r ≤ ρ →
      ∃ v : Fin (m + 1), Dominates (hrgGraph R ω) u v ∧
        (hrgGraph R ω).degree v < (hrgGraph R ω).degree u} ⊆
      Bad₀ ∪ (Bad₁ ∪ (Bad₂ ∪ Bad₃)) := by
    intro ω hnot
    by_cases h0 : ω ∈ Bad₀
    · exact Or.inl h0
    · by_cases h1 : ω ∈ Bad₁
      · exact Or.inr (Or.inl h1)
      · by_cases h2 : ω ∈ Bad₂
        · exact Or.inr (Or.inr (Or.inl h2))
        · right; right; right
          have hall : ∀ i, InDisk R (ω i) := not_not.mp h0
          have h1' : ∀ i : Fin (m + 1), InDisk R (ω i) → (ω i).r ≤ ρ →
              ∃ j : Fin m, ω (i.succAbove j) ∈ domArea R (ω i) ∧ r₁ < (ω (i.succAbove j)).r := by
            intro i hui hur
            by_contra hno
            exact h1 ⟨i, hui, hur, fun j hj => hno ⟨j, hj⟩⟩
          have h2' : ∀ i : Fin (m + 1), (ω i).r ≤ ρ → τ < ((hrgGraph R ω).degree i : ℝ) := by
            intro i hur
            exact lt_of_not_ge fun hle => h2 ⟨i, hur, hle⟩
          push Not at hnot
          obtain ⟨u, hur, hfail⟩ := hnot
          obtain ⟨j, hjD, hjr₁⟩ := h1' u (hall u) hur
          let v := u.succAbove j
          have hvu : v ≠ u := Fin.succAbove_ne u j
          have hdom_uv : Dominates (hrgGraph R ω) u v := by
            refine ⟨⟨hvu.symm, hjD.2 (ω v) (hall v) (by
              have hch : cosh (ω v).r * cosh (ω v).r - sinh (ω v).r * sinh (ω v).r = 1 := by
                rw [← sq, ← sq, Real.cosh_sq_sub_sinh_sq]
              have hself : hypDist (ω v) (ω v) = 0 := hypDist_self (ω v)
              exact hself.le.trans hR_pos.le)⟩, ?_⟩
            intro w ⟨_, hvw⟩ hwu
            exact ⟨hwu.symm, hjD.2 (ω w) (hall w) hvw⟩
          have hdu : τ < ((hrgGraph R ω).degree u : ℝ) := h2' u hur
          have hdv_ge : (hrgGraph R ω).degree u ≤ (hrgGraph R ω).degree v := hfail v hdom_uv
          exact ⟨v, hjr₁, hdu.le.trans (Nat.cast_le.mpr hdv_ge)⟩
  have h0_zero : (hrgMeasure kbar α (m + 1)).real Bad₀ = 0 := by
    rw [Measure.real, hrgMeasure_eq_pi, ← hR_def,
      hrgMeasure_not_forall_inDisk_eq_zero hR_pos hα_pos, ENNReal.toReal_zero]
  -- Bound `P(Bad₁) ≤ (m + 1) ^ (1 - (c * kbar / 4 - η))`:
  have h1_le : (hrgMeasure kbar α (m + 1)).real Bad₁ ≤
      ((m + 1 : ℕ) : ℝ) ^ (1 - (c * kbar / 4 - η)) := by
    dsimp only [Bad₁]; rw [hrgMeasure_eq_pi, ← hR_def]
    refine no_dominator_prob_le hR_pos hα_pos hη_lt hρ_lo hρ_le_r₁ hr₁_le_R fun φ hφ => ?_
    have hu0 : InDisk R ⟨ρ, φ⟩ := ⟨by linarith, by linarith, hφ⟩
    have hD_lo := (abs_le.mp (hda ⟨ρ, φ⟩ hu0 hρ_lo)).1
    have hshal := domArea_shallow_measure_le hR8 hα_lo hu0 hρ_lo hρ_le_r₁ hr₁_le_R
    have hmain : (2 / Real.pi) * Real.exp (-ρ / 2) =
        (c * kbar / (4 * ((m + 1 : ℕ) : ℝ))) * Real.log ((m + 1 : ℕ) : ℝ) := by
      rw [he_ρ]; field_simp [Real.pi_pos.ne']; ring
    have hRr : R - ρ = 2 * Real.log (c * Real.log ((m + 1 : ℕ) : ℝ)) := by
      rw [hρ_def, innerDiskCutoff_eq_sub, ← hR_def, hlog_pow]; ring
    have hRr1 : R - r₁ = Real.log (c * Real.log ((m + 1 : ℕ) : ℝ)) := by
      rw [hr₁_def, hlog_pow]; ring
    dsimp only at hD_lo hshal
    rw [hRr, show -α * (2 * Real.log (c * Real.log ((m + 1 : ℕ) : ℝ))) =
        -α * 2 * Real.log (c * Real.log ((m + 1 : ℕ) : ℝ)) by ring, hmain] at hD_lo
    rw [hRr1, show (8 / Real.pi) * Real.exp (-ρ / 2) = 4 * ((2 / Real.pi) * Real.exp (-ρ / 2))
        by ring, hmain] at hshal
    have hpe : 0 ≤ (c * kbar / (4 * ((m + 1 : ℕ) : ℝ))) * Real.log ((m + 1 : ℕ) : ℝ) *
        Real.exp (-α * Real.log (c * Real.log ((m + 1 : ℕ) : ℝ))) := by positivity
    have hlow1 : (c * kbar / (4 * ((m + 1 : ℕ) : ℝ))) * Real.log ((m + 1 : ℕ) : ℝ) *
        (1 - Real.exp (-α * 2 * Real.log (c * Real.log ((m + 1 : ℕ) : ℝ))) -
          4 * Real.exp (-α * Real.log (c * Real.log ((m + 1 : ℕ) : ℝ)))) -
        Cd / ((m + 1 : ℕ) : ℝ) ≤ (hrgPointMeasure R α).real (domArea R ⟨ρ, φ⟩) -
          (hrgPointMeasure R α).real (domArea R ⟨ρ, φ⟩ ∩ {p | p.r ≤ r₁}) := by linarith
    have hm_cast : (m : ℝ) = ((m + 1 : ℕ) : ℝ) - 1 := by push_cast; ring
    have hmul := mul_le_mul_of_nonneg_left hlow1 (Nat.cast_nonneg m)
    have hcd_m : (m : ℝ) * (Cd / ((m + 1 : ℕ) : ℝ)) ≤ Cd := by
      rw [← mul_div_assoc]; exact (div_le_iff₀ hn_pos).mpr (by rw [hm_cast]; linarith)
    have halg : (m : ℝ) * ((c * kbar / (4 * ((m + 1 : ℕ) : ℝ))) * Real.log ((m + 1 : ℕ) : ℝ) *
        (1 - Real.exp (-α * 2 * Real.log (c * Real.log ((m + 1 : ℕ) : ℝ))) -
          4 * Real.exp (-α * Real.log (c * Real.log ((m + 1 : ℕ) : ℝ))))) =
        ((((m + 1 : ℕ) : ℝ) - 1) / ((m + 1 : ℕ) : ℝ)) * (c * kbar / 4) *
          Real.log ((m + 1 : ℕ) : ℝ) *
          (1 - Real.exp (-α * 2 * Real.log (c * Real.log ((m + 1 : ℕ) : ℝ))) -
            4 * Real.exp (-α * Real.log (c * Real.log ((m + 1 : ℕ) : ℝ)))) := by
      rw [hm_cast]; ring
    linarith
  -- Bound `P(Bad₂) ≤ (m + 1)⁻¹`:
  have h2_le : (hrgMeasure kbar α (m + 1)).real Bad₂ ≤ ((m + 1 : ℕ) : ℝ) ^ (1 - (2 : ℝ)) := by
    dsimp only [Bad₂]; rw [hrgMeasure_eq_pi, ← hR_def, hτ_def]
    refine small_degree_prob_le hR_pos hα_pos ht_pos.le htilt_ge2 fun u hu hur => ?_
    have hm_cast : (m : ℝ) = ((m + 1 : ℕ) : ℝ) - 1 := by push_cast; ring
    rcases le_or_gt (R / 2) u.r with hge | hlt
    · have hb := (abs_le.mp (hnb u hu hge)).1
      have hexp : Real.exp (-ρ / 2) ≤ Real.exp (-u.r / 2) := Real.exp_le_exp.mpr (by linarith)
      have hcoef_nn : 0 ≤ (2 * α / ((α - 1 / 2) * Real.pi)) -
          Cn * Real.exp (-(α - 1 / 2) * R / 4) := by
        have hm1_pos : 0 < (((m + 1 : ℕ) : ℝ) - 1) := by
          rw [← hm_cast]; exact Nat.cast_pos.mpr (by omega)
        have hpos_r : 0 < γ - Cn * (Real.pi * kbar * c / 8) *
            Real.exp (-(α - 1 / 2) * R / 4) := by
          by_contra hle
          linarith [mul_nonpos_of_nonneg_of_nonpos (div_nonneg hm1_pos.le hn_pos.le)
            (not_lt.mp hle)]
        have heq_r : γ - Cn * (Real.pi * kbar * c / 8) * Real.exp (-(α - 1 / 2) * R / 4) =
            (Real.pi * kbar * c / 8) * ((2 * α / ((α - 1 / 2) * Real.pi)) -
              Cn * Real.exp (-(α - 1 / 2) * R / 4)) := by
          rw [hγ_def]
          have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
          have hah : α - 1 / 2 ≠ 0 := hαh.ne'
          calc α / (α - 1 / 2) * (c * kbar / 4) -
                Cn * (Real.pi * kbar * c / 8) * Real.exp (-(α - 1 / 2) * R / 4)
              = (Real.pi * kbar * c / 8) *
                  ((2 * α * (α - 1 / 2)⁻¹ * Real.pi⁻¹) -
                    Cn * Real.exp (-(α - 1 / 2) * R / 4)) := by
                  have : (Real.pi * kbar * c / 8) * (2 * α * (α - 1 / 2)⁻¹ * Real.pi⁻¹) =
                      α / (α - 1 / 2) * (c * kbar / 4) := by
                    calc (Real.pi * kbar * c / 8) * (2 * α * (α - 1 / 2)⁻¹ * Real.pi⁻¹)
                        = (Real.pi * Real.pi⁻¹) * (α * (α - 1 / 2)⁻¹) * (c * kbar / 4) := by ring
                      _ = α / (α - 1 / 2) * (c * kbar / 4) := by
                        rw [mul_inv_cancel₀ hpi, one_mul, ← div_eq_mul_inv]
                  linarith
            _ = _ := by
                have : 2 * α / ((α - 1 / 2) * Real.pi) = 2 * α * (α - 1 / 2)⁻¹ * Real.pi⁻¹ := by
                  rw [div_eq_mul_inv, mul_inv, ← mul_assoc]
                rw [this]
        rw [heq_r] at hpos_r
        exact (pos_of_mul_pos_right hpos_r (by positivity)).le
      have h1 : ((2 * α / ((α - 1 / 2) * Real.pi)) - Cn * Real.exp (-(α - 1 / 2) * R / 4)) *
          Real.exp (-ρ / 2) ≤
          (hrgPointMeasure R α).real (hypBall u R ∩ {p | InDisk R p}) := by
        linarith [mul_le_mul_of_nonneg_left hexp hcoef_nn]
      have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg m)
      have hrew : (m : ℝ) * (((2 * α / ((α - 1 / 2) * Real.pi)) -
            Cn * Real.exp (-(α - 1 / 2) * R / 4)) * Real.exp (-ρ / 2)) =
          ((((m + 1 : ℕ) : ℝ) - 1) / ((m + 1 : ℕ) : ℝ)) *
            (γ - Cn * (Real.pi * kbar * c / 8) * Real.exp (-(α - 1 / 2) * R / 4)) *
            Real.log ((m + 1 : ℕ) : ℝ) := by
        rw [he_ρ, hm_cast, hγ_def]
        have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
        have h1' : (2 * α / ((α - 1 / 2) * Real.pi)) * (Real.pi * kbar / (8 * ((m + 1 : ℕ) : ℝ))) =
            (α / (α - 1 / 2)) * (kbar / (4 * ((m + 1 : ℕ) : ℝ))) := by
          field_simp [hpi]; ring
        calc (((m + 1 : ℕ) : ℝ) - 1) * (((2 * α / ((α - 1 / 2) * Real.pi)) -
              Cn * Real.exp (-(α - 1 / 2) * R / 4)) *
              (Real.pi * kbar / (8 * ((m + 1 : ℕ) : ℝ)) * (c * Real.log ↑(m + 1))))
            = (((m + 1 : ℕ) : ℝ) - 1) *
                (((2 * α / ((α - 1 / 2) * Real.pi)) * (Real.pi * kbar / (8 * ((m + 1 : ℕ) : ℝ)))) *
                  c - Cn * Real.exp (-(α - 1 / 2) * R / 4) *
                  (Real.pi * kbar / (8 * ((m + 1 : ℕ) : ℝ)) * c)) *
                Real.log ↑(m + 1) := by ring
          _ = _ := by rw [h1']; ring
      linarith [mul_le_mul_of_nonneg_right hlo1_n hlog_pos.le]
    · have hsub : {p : PolarPoint | InDisk R p ∧ p.r ≤ R / 2} ⊆
          hypBall u R ∩ {p | InDisk R p} := fun p ⟨hp, hpr⟩ =>
        ⟨hypDist_le_of_radius_le_half hR_pos hu.1 hlt.le hp.1 hpr, hp⟩
      have hαR_ge4 : 4 ≤ α * R :=
        (show (4 : ℝ) ≤ (1 / 2) * 8 by norm_num).trans
          (mul_le_mul hα_lo.le hR8 (by norm_num) hα_pos.le)
      have hdisk : (1 / 4 : ℝ) * Real.exp (-α * R / 2) ≤
          (hrgPointMeasure R α).real {p | InDisk R p ∧ p.r ≤ R / 2} := by
        rw [hrgPointMeasure_real_disk hR_pos hα_pos (by linarith) (by linarith)]
        have hden_pos : 0 < cosh (α * R) - 1 := by
          linarith [Real.one_lt_cosh.mpr (mul_pos hα_pos hR_pos).ne']
        have hden_le : cosh (α * R) - 1 ≤ Real.exp (α * R) := by
          rw [cosh_eq]; linarith [Real.exp_le_exp.mpr (show -(α * R) ≤ α * R by linarith)]
        have hnum_ge : (1 / 4 : ℝ) * Real.exp (α * (R / 2)) ≤ cosh (α * (R / 2)) - 1 := by
          rw [cosh_eq]
          have h3 : (4 : ℝ) ≤ Real.exp 2 := by
            have h1 := Real.add_one_le_exp (1 : ℝ)
            have hsq : (2 : ℝ) * 2 ≤ Real.exp 1 * Real.exp 1 :=
              mul_le_mul (by linarith) (by linarith) (by norm_num) (Real.exp_pos 1).le
            rw [← Real.exp_add] at hsq; norm_num at hsq ⊢; exact hsq
          have h4 : (4 : ℝ) ≤ Real.exp (α * (R / 2)) :=
            h3.trans (Real.exp_le_exp.mpr (by linarith))
          linarith [Real.exp_pos (-(α * (R / 2)))]
        rw [le_div_iff₀ hden_pos]
        have hprod : (1 / 4 : ℝ) * Real.exp (-α * R / 2) * Real.exp (α * R) =
            (1 / 4 : ℝ) * Real.exp (α * (R / 2)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        linarith [mul_le_mul_of_nonneg_left hden_le
          (show 0 ≤ (1 / 4 : ℝ) * Real.exp (-α * R / 2) by positivity)]
      have hm1 := mul_le_mul_of_nonneg_left (hdisk.trans (measureReal_mono hsub))
        (Nat.cast_nonneg m)
      calc γ' * Real.log ((m + 1 : ℕ) : ℝ)
          ≤ (((m + 1 : ℕ) : ℝ) - 1) * (1 / 4 * Real.exp (-α * R / 2)) := hlo2_n
        _ = (m : ℝ) * (1 / 4 * Real.exp (-α * R / 2)) := by rw [hm_cast]
        _ ≤ (m : ℝ) * (hrgPointMeasure R α).real (hypBall u R ∩ {p | InDisk R p}) := hm1
  -- Bound `P(Bad₃) ≤ (m + 1)⁻¹`:
  have h3_le : (hrgMeasure kbar α (m + 1)).real Bad₃ ≤ ((m + 1 : ℕ) : ℝ) ^ (1 - (2 : ℝ)) := by
    dsimp only [Bad₃]; rw [hrgMeasure_eq_pi, ← hR_def]
    refine large_degree_prob_le hR_pos hα_pos hε₀_pos hτ_def hs_hi_def fun v hv hvr => ?_
    have hb := (abs_le.mp (hnb v hv (by linarith))).2
    have hexp : Real.exp (-v.r / 2) ≤ Real.exp (-r₁ / 2) := Real.exp_le_exp.mpr (by linarith)
    have hd1 := mul_le_mul_of_nonneg_left hdec1 (mul_nonneg hCn.le (Real.exp_pos (-v.r / 2)).le)
    have hd2 := mul_le_mul_of_nonneg_left hexp
      (show 0 ≤ (2 * α / ((α - 1 / 2) * Real.pi)) + Cn by positivity)
    have h1 : (hrgPointMeasure R α).real (hypBall v R ∩ {p | InDisk R p}) ≤
        ((2 * α / ((α - 1 / 2) * Real.pi)) + Cn) * Real.exp (-r₁ / 2) := by linarith
    have hm1 := mul_le_mul (Nat.cast_le.mpr (Nat.le_succ m)) h1 (by positivity) (by positivity)
    have hc1 : ((m + 1 : ℕ) : ℝ) * (((2 * α / ((α - 1 / 2) * Real.pi)) + Cn) *
        Real.exp (-r₁ / 2)) = ((2 * α / ((α - 1 / 2) * Real.pi)) + Cn) * (Real.pi * kbar / 8) *
        √(c * Real.log ((m + 1 : ℕ) : ℝ)) := by
      rw [he_r₁]; field_simp [hn_pos.ne']
    rw [hτ_def]; linarith
  -- Combine `Bad₀ ∪ (Bad₁ ∪ (Bad₂ ∪ Bad₃))`!
  have hn_ge1 : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast (show 1 ≤ m + 1 by omega)
  have hr1 : ((m + 1 : ℕ) : ℝ) ^ (1 - (c * kbar / 4 - η)) ≤
      ((m + 1 : ℕ) : ℝ) ^ (1 - min (c * kbar / 4 - η) 2) :=
    Real.rpow_le_rpow_of_exponent_le hn_ge1 (sub_le_sub_left (min_le_left _ _) 1)
  have hr2 : ((m + 1 : ℕ) : ℝ) ^ (1 - (2 : ℝ)) ≤
      ((m + 1 : ℕ) : ℝ) ^ (1 - min (c * kbar / 4 - η) 2) :=
    Real.rpow_le_rpow_of_exponent_le hn_ge1 (sub_le_sub_left (min_le_right _ _) 1)
  have hu_le : (hrgMeasure kbar α (m + 1)).real (Bad₀ ∪ (Bad₁ ∪ (Bad₂ ∪ Bad₃))) ≤
      (hrgMeasure kbar α (m + 1)).real Bad₀ + ((hrgMeasure kbar α (m + 1)).real Bad₁ +
        ((hrgMeasure kbar α (m + 1)).real Bad₂ + (hrgMeasure kbar α (m + 1)).real Bad₃)) :=
    (measureReal_union_le Bad₀ _).trans (add_le_add_right
      ((measureReal_union_le Bad₁ _).trans (add_le_add_right (measureReal_union_le Bad₂ Bad₃) _)) _)
  refine (measureReal_mono hcover).trans (hu_le.trans ?_)
  set E := ((m + 1 : ℕ) : ℝ) ^ (1 - min (c * kbar / 4 - η) 2)
  calc (hrgMeasure kbar α (m + 1)).real Bad₀ + ((hrgMeasure kbar α (m + 1)).real Bad₁ +
        ((hrgMeasure kbar α (m + 1)).real Bad₂ + (hrgMeasure kbar α (m + 1)).real Bad₃))
      ≤ 0 + (E + (E + E)) := add_le_add h0_zero.le
          (add_le_add (h1_le.trans hr1) (add_le_add (h2_le.trans hr2) (h3_le.trans hr2)))
    _ = 3 * E := by ring

/-- **Corollary `col:dominance-removes-inner-disk` (sharp `1 - O(n⁻¹)` threshold `c > 8 / κ̄`,
`hyperbolic_vertex_cover_arxiv.tex:602-607`)**: for every `c > 8 / kbar`, with probability
`1 - O(n⁻¹)`, every vertex `u` of radius at most `ρ = R - 2 log log (n^c)` is simultaneously
removed by `orderedDominantSet`. -/
theorem whp_dominance_removes_inner_disk_of_gt_eight_div {α kbar c : ℝ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (hκ : 0 < kbar) (hc : 8 / kbar < c) :
    HoldsWhp kbar α fun n ω =>
      ∀ u : Fin n, (ω u).r ≤ innerDiskCutoff kbar c n →
        u ∈ @orderedDominantSet (Fin n) _ _ (hrgGraph (hrgRadius kbar n) ω)
          (Classical.decRel _) := by
  have hck : 2 < c * kbar / 4 := by
    have : 8 < c * kbar := (div_lt_iff₀ hκ).mp hc
    linarith
  let η : ℝ := c * kbar / 4 - 2
  have hev := strict_domination_near_center_failure_le hα_lo hα_hi hκ
    (lt_trans (div_lt_div_of_pos_right (by norm_num) hκ) hc)
    (show 0 < η by dsimp only [η]; linarith) (show 1 < c * kbar / 4 - η by dsimp only [η]; norm_num)
  refine ⟨3, ?_⟩
  filter_upwards [hev, (tendsto_hrgRadius_atTop hκ).eventually_gt_atTop 0,
    eventually_ge_atTop 1] with n hn hR_pos hn1
  have := isProbabilityMeasure_hrgMeasure hR_pos (by linarith : 0 < α)
  have hmin : min (c * kbar / 4 - η) 2 = 2 := by dsimp only [η]; norm_num
  have hpow : (3 : ℝ) * (n : ℝ) ^ (1 - min (c * kbar / 4 - η) 2) = 3 / (n : ℝ) := by
    rw [hmin, show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one, div_eq_mul_inv]
  rw [← hpow]
  have hsub : {ω : Fin n → PolarPoint |
      ¬ ∀ u : Fin n, (ω u).r ≤ innerDiskCutoff kbar c n →
        u ∈ @orderedDominantSet (Fin n) _ _ (hrgGraph (hrgRadius kbar n) ω)
          (Classical.decRel _)} ⊆
      {ω | ¬ ∀ u : Fin n, (ω u).r ≤ innerDiskCutoff kbar c n →
        ∃ v : Fin n, Dominates (hrgGraph (hrgRadius kbar n) ω) u v ∧
          (hrgGraph (hrgRadius kbar n) ω).degree v <
            (hrgGraph (hrgRadius kbar n) ω).degree u} := by
    intro ω hnot hall
    apply hnot; intro u hur
    obtain ⟨v, hdom, hdeg⟩ := hall u hur
    rw [mem_orderedDominantSet_iff]
    exact ⟨v, hdom.1, hdom.2, Or.inl (by convert hdeg)⟩
  exact (measureReal_mono hsub).trans hn

/-- **Lemma `lem:whp-domination-near-center` (`hyperbolic_vertex_cover_arxiv.tex:571-600`)**:
for any hyperbolic random graph with `α ∈ (1/2, 1)` and average degree parameter `kbar > 0`,
there exists a constant `c > 4 / kbar` such that with high probability (`1 - O(n⁻¹)`), every
vertex `u` with `r(u) ≤ ρ = R - 2 log log (n^c)` is dominant. -/
theorem whp_domination_near_center {α kbar : ℝ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (hκ : 0 < kbar) :
    ∃ c : ℝ, 4 / kbar < c ∧
      HoldsWhp kbar α fun n ω =>
        ∀ u : Fin n, (ω u).r ≤ innerDiskCutoff kbar c n →
          IsDominant (hrgGraph (hrgRadius kbar n) ω) u := by
  let c : ℝ := 9 / kbar
  have hc4 : 4 / kbar < c := div_lt_div_of_pos_right (by norm_num) hκ
  have hc8 : 8 / kbar < c := div_lt_div_of_pos_right (by norm_num) hκ
  obtain ⟨C, hC⟩ := whp_dominance_removes_inner_disk_of_gt_eight_div hα_lo hα_hi hκ hc8
  refine ⟨c, hc4, C, ?_⟩
  filter_upwards [hC, (tendsto_hrgRadius_atTop hκ).eventually_gt_atTop 0] with n hn hR_pos
  have := isProbabilityMeasure_hrgMeasure hR_pos (by linarith : 0 < α)
  have hsub : {ω : Fin n → PolarPoint |
      ¬ ∀ u : Fin n, (ω u).r ≤ innerDiskCutoff kbar c n →
        IsDominant (hrgGraph (hrgRadius kbar n) ω) u} ⊆
      {ω | ¬ ∀ u : Fin n, (ω u).r ≤ innerDiskCutoff kbar c n →
        u ∈ @orderedDominantSet (Fin n) _ _ (hrgGraph (hrgRadius kbar n) ω)
          (Classical.decRel _)} := by
    intro ω hnot hall
    apply hnot; intro u hur
    have hmem := hall u hur
    rw [mem_orderedDominantSet_iff] at hmem
    obtain ⟨v, hadj, hdom, _⟩ := hmem
    exact ⟨v, hadj, hdom⟩
  exact (measureReal_mono hsub).trans hn

/-- **Corollary `col:dominance-removes-inner-disk` (`1 - O(n⁻¹)` version,
`hyperbolic_vertex_cover_arxiv.tex:602-607`)**: there exists `c > 4 / kbar` such that with
probability `1 - O(n⁻¹)`, every vertex of radius at most `ρ = R - 2 log log (n^c)` lies in
`orderedDominantSet`. -/
theorem whp_dominance_removes_inner_disk {α kbar : ℝ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (hκ : 0 < kbar) :
    ∃ c : ℝ, 4 / kbar < c ∧
      HoldsWhp kbar α fun n ω =>
        ∀ u : Fin n, (ω u).r ≤ innerDiskCutoff kbar c n →
          u ∈ @orderedDominantSet (Fin n) _ _ (hrgGraph (hrgRadius kbar n) ω)
            (Classical.decRel _) :=
  ⟨9 / kbar, div_lt_div_of_pos_right (by norm_num) hκ,
    whp_dominance_removes_inner_disk_of_gt_eight_div hα_lo hα_hi hκ
      (div_lt_div_of_pos_right (by norm_num) hκ)⟩

/-- **Corollary `col:dominance-removes-inner-disk` (arbitrary `c > 4 / κ̄` asymptotic `1 - o(1)`
version, `hyperbolic_vertex_cover_arxiv.tex:602-607`)**: for every `c > 4 / kbar`, the failure
probability that some vertex of radius at most `ρ = R - 2 log log (n^c)` is not removed by
`orderedDominantSet` tends to `0` (`O(n^{1 - c κ̄ / 4 + ε})`). -/
theorem dominance_removes_inner_disk_tendsto_of_gt_four_div {α kbar c : ℝ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (hκ : 0 < kbar) (hc : 4 / kbar < c) :
    Tendsto (fun n : ℕ => (hrgMeasure kbar α n).real
      {ω | ¬ ∀ u : Fin n, (ω u).r ≤ innerDiskCutoff kbar c n →
        u ∈ @orderedDominantSet (Fin n) _ _ (hrgGraph (hrgRadius kbar n) ω)
          (Classical.decRel _)}) atTop (nhds 0) := by
  have hck : 1 < c * kbar / 4 := by
    have : 4 < c * kbar := (div_lt_iff₀ hκ).mp hc
    linarith
  let η : ℝ := (c * kbar / 4 - 1) / 2
  have hev := strict_domination_near_center_failure_le hα_lo hα_hi hκ hc
    (show 0 < η by dsimp only [η]; linarith) (show 1 < c * kbar / 4 - η by dsimp only [η]; linarith)
  have hexp_neg : 1 - min (c * kbar / 4 - η) 2 < 0 := by
    have : 1 < min (c * kbar / 4 - η) 2 := lt_min (by dsimp only [η]; linarith) (by norm_num)
    linarith
  have hrhs : Tendsto (fun n : ℕ => 3 * (n : ℝ) ^ (1 - min (c * kbar / 4 - η) 2))
      atTop (nhds 0) := by
    simpa using ((tendsto_rpow_neg_atTop (neg_pos.mpr hexp_neg)).comp
      tendsto_natCast_atTop_atTop).const_mul 3
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hrhs
  filter_upwards [hev, (tendsto_hrgRadius_atTop hκ).eventually_gt_atTop 0] with n hn hR_pos
  have := isProbabilityMeasure_hrgMeasure hR_pos (by linarith : 0 < α)
  have hsub : {ω : Fin n → PolarPoint |
      ¬ ∀ u : Fin n, (ω u).r ≤ innerDiskCutoff kbar c n →
        u ∈ @orderedDominantSet (Fin n) _ _ (hrgGraph (hrgRadius kbar n) ω)
          (Classical.decRel _)} ⊆
      {ω | ¬ ∀ u : Fin n, (ω u).r ≤ innerDiskCutoff kbar c n →
        ∃ v : Fin n, Dominates (hrgGraph (hrgRadius kbar n) ω) u v ∧
          (hrgGraph (hrgRadius kbar n) ω).degree v <
            (hrgGraph (hrgRadius kbar n) ω).degree u} := by
    intro ω hnot hall
    apply hnot; intro u hur
    obtain ⟨v, hdom, hdeg⟩ := hall u hur
    rw [mem_orderedDominantSet_iff]
    exact ⟨v, hdom.1, hdom.2, Or.inl (by convert hdeg)⟩
  exact (measureReal_mono hsub).trans hn

/-- **Threshold sharpness witness for `col:dominance-removes-inner-disk` (`c ∈ (4 / κ̄, 8 / κ̄)`)**:
for any `kbar > 0` and `c` with `4 / kbar < c < 8 / kbar`, the union of `n` independent events
each of failure probability `q_n = (1 - (kbar / (4 n)) * c * log n)^n` (the exact single-vertex
non-domination probability at `r(u) = ρ`) fails with probability strictly exceeding `C / n` for
every constant `C > 0` and all sufficiently large `n` (i.e., `1 - o(1)` but NOT `1 - O(n⁻¹)`). -/
theorem counterexample_union_threshold_four_div {kbar c : ℝ} (hκ : 0 < kbar)
    (hc_lo : 4 / kbar < c) (hc_hi : c < 8 / kbar) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      let p := (kbar / (4 * (n : ℝ))) * (c * Real.log (n : ℝ))
      let q := (1 - p) ^ n
      C / (n : ℝ) < 1 - (1 - q) ^ n := by
  have hck_lo : 1 < c * kbar / 4 := by have := (div_lt_iff₀ hκ).mp hc_lo; linarith
  have hck_hi : c * kbar / 4 < 2 := by have := (lt_div_iff₀ hκ).mp hc_hi; linarith
  set β := (c * kbar / 4 + 2) / 2
  have hβ_gt : c * kbar / 4 < β := by dsimp only [β]; linarith
  have hβ_lt2 : β < 2 := by dsimp only [β]; linarith
  have hone_sub_ge : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 2 → Real.exp (-(x + 2 * x ^ 2)) ≤ 1 - x := by
    intro x hx0 hx12
    rw [Real.exp_neg]
    refine (inv_le_iff_one_le_mul₀' (Real.exp_pos _)).mpr ?_
    have h1 := Real.add_one_le_exp (x + 2 * x ^ 2)
    have h2 : 1 ≤ (x + 2 * x ^ 2 + 1) * (1 - x) := by
      have : (x + 2 * x ^ 2 + 1) * (1 - x) = 1 + x ^ 2 * (1 - 2 * x) := by ring
      rw [this]
      nlinarith [sq_nonneg x]
    exact h2.trans (mul_le_mul_of_nonneg_right h1 (by linarith))
  -- And `1 - (1 - q)^n ≥ n * q / 2` whenever `0 ≤ q` and `n * q ≤ 1`!
  have hbern : ∀ (m : ℕ) (q : ℝ), 0 ≤ q → q ≤ 1 →
    (1 - q) ^ m ≤ 1 - (m : ℝ) * q + ((m : ℝ) * q) ^ 2 := by
    intro m q hq0 hq1
    have h1 : (1 - q) ^ m ≤ Real.exp (-(m : ℝ) * q) := by
      calc (1 - q) ^ m ≤ Real.exp (-q) ^ m :=
            pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-q)]) m
        _ = Real.exp (-(m : ℝ) * q) := by rw [← Real.exp_nat_mul]; congr 1; ring
    refine h1.trans ?_
    -- `exp (-y) ≤ 1 - y + y^2` for all `y ≥ 0`!
    set y := (m : ℝ) * q
    have hy : 0 ≤ y := by positivity
    -- Check `1 ≤ exp y * (1 - y + y^2)`: for `y ≥ 1`, `1 - y + y^2 ≥ 1` and `exp y ≥ 1`;
    -- for `0 ≤ y ≤ 1`, `exp y ≥ 1 + y` so `(1 + y)(1 - y + y^2) = 1 + y^3 ≥ 1`!
    have hmul : 1 ≤ Real.exp y * (1 - y + y ^ 2) := by
      rcases le_or_gt y 1 with hle | hgt
      · have he : 1 + y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
        have hnn : 0 ≤ 1 - y + y ^ 2 := by nlinarith
        calc (1 : ℝ) ≤ 1 + y ^ 3 := le_add_of_nonneg_right (by positivity)
          _ = (1 + y) * (1 - y + y ^ 2) := by ring
          _ ≤ Real.exp y * (1 - y + y ^ 2) := mul_le_mul_of_nonneg_right he hnn
      · have he : 1 ≤ Real.exp y := Real.one_le_exp hy
        have h1y : 1 ≤ 1 - y + y ^ 2 := by nlinarith
        nlinarith
    have heq : Real.exp (-(m : ℝ) * q) = (Real.exp y)⁻¹ := by
      rw [← Real.exp_neg]; congr 1; dsimp only [y]; ring
    rw [heq]
    exact (inv_le_iff_one_le_mul₀' (Real.exp_pos y)).mpr hmul
  have hp_tend : Tendsto (fun n : ℕ => (kbar / (4 * (n : ℝ))) * (c * Real.log (n : ℝ)))
      atTop (nhds 0) := by
    have hlim := (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
    have heq : ∀ n : ℕ, (kbar / (4 * (n : ℝ))) * (c * Real.log (n : ℝ)) =
        (c * kbar / 4) * (Real.log (n : ℝ) / (n : ℝ) ^ (1 : ℝ)) := fun n => by
      rw [Real.rpow_one]; ring
    simp_rw [heq]
    simpa using hlim.const_mul (c * kbar / 4)
  have hnq_zero : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - c * kbar / 4)) atTop (nhds 0) := by
    rw [show (1 : ℝ) - c * kbar / 4 = -(c * kbar / 4 - 1) by ring]
    exact (tendsto_rpow_neg_atTop (show 0 < c * kbar / 4 - 1 by linarith)).comp
      tendsto_natCast_atTop_atTop
  have hgrow : Tendsto (fun n : ℕ => (1 / 2 : ℝ) * (n : ℝ) ^ (2 - β)) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num)
      ((tendsto_rpow_atTop (show 0 < 2 - β by linarith)).comp tendsto_natCast_atTop_atTop)
  filter_upwards [hp_tend.eventually (gt_mem_nhds
      (show 0 < min (1 / 2) ((β - c * kbar / 4) / (2 * (c * kbar / 4))) by positivity)),
    hnq_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
    hgrow.eventually_gt_atTop C, eventually_ge_atTop 2] with n hp_lt hnq_lt hC_lt hn2
  intro p q
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hc_pos : 0 < c := lt_trans (by positivity) hc_lo
  have hp_pos : 0 < p := by dsimp only [p]; positivity
  have hp_half : p ≤ 1 / 2 := (hp_lt.trans_le (min_le_left _ _)).le
  have hp_beta : p ≤ (β - c * kbar / 4) / (2 * (c * kbar / 4)) :=
    (hp_lt.trans_le (min_le_right _ _)).le
  have hq_lo : (n : ℝ) ^ (-β) ≤ q := by
    have h1 := pow_le_pow_left₀ (Real.exp_pos _).le (hone_sub_ge p hp_pos.le hp_half) n
    rw [← Real.exp_nat_mul] at h1
    refine le_trans ?_ h1
    rw [Real.rpow_def_of_pos hn_pos]
    refine Real.exp_le_exp.mpr ?_
    have hnp : (n : ℝ) * p = (c * kbar / 4) * Real.log (n : ℝ) := by
      dsimp only [p]; field_simp [hn_pos.ne']
    have hnp2 : (n : ℝ) * (p + 2 * p ^ 2) = (n : ℝ) * p * (1 + 2 * p) := by ring
    have h1p : (c * kbar / 4) * (1 + 2 * p) ≤ β := by
      have hm := mul_le_mul_of_nonneg_left hp_beta (show 0 ≤ 2 * (c * kbar / 4) by linarith)
      have hc2 : 2 * (c * kbar / 4) * ((β - c * kbar / 4) / (2 * (c * kbar / 4))) =
          β - c * kbar / 4 := by
        field_simp [(show c * kbar / 4 ≠ 0 by linarith)]
      linarith
    have hm2 := mul_le_mul_of_nonneg_right h1p hlog_pos.le
    calc Real.log (n : ℝ) * -β
        ≤ -((c * kbar / 4) * (1 + 2 * p) * Real.log (n : ℝ)) := by linarith
      _ = ↑n * -(p + 2 * p ^ 2) := by
          rw [show (↑n : ℝ) * -(p + 2 * p ^ 2) = -((n : ℝ) * (p + 2 * p ^ 2)) by ring, hnp2, hnp]
          ring
  have hq_hi : (n : ℝ) * q ≤ 1 / 2 := by
    have h1 : q ≤ (n : ℝ) ^ (-(c * kbar / 4)) := by
      calc q ≤ Real.exp (-p) ^ n :=
            pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-p)]) n
        _ = Real.exp (-(n : ℝ) * p) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ = (n : ℝ) ^ (-(c * kbar / 4)) := by
            rw [Real.rpow_def_of_pos hn_pos]; congr 1
            dsimp only [p]; field_simp [hn_pos.ne']
    have hm := mul_le_mul_of_nonneg_left h1 hn_pos.le
    have hrp : (n : ℝ) * (n : ℝ) ^ (-(c * kbar / 4)) = (n : ℝ) ^ (1 - c * kbar / 4) := by
      rw [← Real.rpow_one_add' hn_pos.le (by linarith), sub_eq_add_neg]
    linarith
  have hq0 : 0 ≤ q := pow_nonneg (by linarith) n
  have hq1 : q ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hb := hbern n q hq0 hq1
  have hhalf : (1 / 2 : ℝ) * ((n : ℝ) * q) ≤ 1 - (1 - q) ^ n := by
    have hnq0 : 0 ≤ (n : ℝ) * q := mul_nonneg hn_pos.le hq0
    have hsq : ((n : ℝ) * q) ^ 2 ≤ (1 / 2 : ℝ) * ((n : ℝ) * q) := by nlinarith
    linarith
  have hnq_lo : (n : ℝ) ^ (1 - β) ≤ (n : ℝ) * q := by
    calc (n : ℝ) ^ (1 - β) = (n : ℝ) * (n : ℝ) ^ (-β) := by
          rw [← Real.rpow_one_add' hn_pos.le (by linarith), sub_eq_add_neg]
      _ ≤ (n : ℝ) * q := mul_le_mul_of_nonneg_left hq_lo hn_pos.le
  have hdiv : C / (n : ℝ) < (1 / 2 : ℝ) * (n : ℝ) ^ (1 - β) := by
    rw [div_lt_iff₀ hn_pos]
    calc C < (1 / 2 : ℝ) * (n : ℝ) ^ (2 - β) := hC_lt
      _ = (1 / 2 : ℝ) * (n : ℝ) ^ (1 - β) * (n : ℝ) := by
          rw [mul_assoc, mul_comm ((n : ℝ) ^ (1 - β)), ← Real.rpow_one_add' hn_pos.le (by linarith)]
          congr 2; ring
  linarith

end Papers.arxiv_1904_12503

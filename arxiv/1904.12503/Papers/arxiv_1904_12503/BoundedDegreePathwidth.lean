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

public import Papers.arxiv_1904_12503.ProbabilisticBounds

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pathwidth of Bounded-Degree Induced Subgraphs of Hyperbolic Random Graphs

This module proves the concluding Section 4 corollary of Bläsius, Fischbeck, Friedrich, and
Katzmann (`arXiv:1904.12503`, `hyperbolic_vertex_cover_arxiv.tex:843-891`): for any hyperbolic
random graph with `α ∈ (1/2, 1)` and `kbar > 0`, the induced subgraph `G_{≤ d}` on vertices of
degree at most `d ≤ √n` has pathwidth `O(d ^ (2 - 2 * α) + log n)` with probability `1 - O(n⁻¹)`,
both uniformly across all `d ∈ [0, √n]` (`whp_pathwidth_degLeSubgraph_uniform`) and for any
sequence `d : ℕ → ℝ` (`whp_pathwidth_degLeSubgraph`).
-/

public section

namespace Papers.arxiv_1904_12503

open MeasureTheory ProbabilityTheory Filter SimpleGraph Real
open scoped ENNReal Topology

/-- Tail bound on the number of HRG points in the inner half-disk `B_O(R / 2)`. -/
private lemma midDisk_card_prob_le {α kbar : ℝ} {m : ℕ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (hκ : 0 < kbar) (hn8 : 8 ≤ m + 1)
    (hR8 : 8 ≤ hrgRadius kbar (m + 1))
    (hmid_n : 9 * Real.log ((m + 1 : ℕ) : ℝ) ≤
      2 * (Real.pi * kbar / 8) ^ α * ((m + 1 : ℕ) : ℝ) ^ (1 - α)) :
    (hrgMeasure kbar α (m + 1)).real
      {ω | 2 * (2 * (Real.pi * kbar / 8) ^ α * ((m + 1 : ℕ) : ℝ) ^ (1 - α)) ≤
        ((Finset.univ.filter fun i : Fin (m + 1) =>
          InDisk (hrgRadius kbar (m + 1)) (ω i) ∧
            (ω i).r ≤ hrgRadius kbar (m + 1) / 2).card : ℝ)} ≤
      1 / ((m + 1 : ℕ) : ℝ) := by
  classical
  set R := hrgRadius kbar (m + 1)
  set M_mid : ℝ := 2 * (Real.pi * kbar / 8) ^ α * ((m + 1 : ℕ) : ℝ) ^ (1 - α)
  have hR_pos : 0 < R := by linarith
  have hα_pos : 0 < α := by linarith
  have hn_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  have := isProbabilityMeasure_hrgPointMeasure hR_pos hα_pos
  let Amid : Set PolarPoint := {p | InDisk R p ∧ p.r ≤ R / 2}
  have hAmid_meas : MeasurableSet Amid :=
    (measurableSet_inDisk R).inter (measurableSet_Iic.preimage measurable_polarPoint_r)
  have hAmid_le : ((m + 1 : ℕ) : ℝ) * (hrgPointMeasure R α).real Amid ≤ M_mid := by
    rw [hrgPointMeasure_real_disk hR_pos hα_pos (by linarith) (by linarith)]
    have hαR4 : 4 ≤ α * R := by
      calc (4 : ℝ) = (1 / 2) * 8 := by norm_num
        _ ≤ α * R := mul_le_mul hα_lo.le hR8 (by norm_num) hα_pos.le
    have he_aR : Real.exp (-α * R) ≤ 1 / 4 :=
      (Real.exp_le_exp.mpr (show -α * R ≤ -4 by linarith)).trans (by
        rw [Real.exp_neg]
        exact (inv_le_iff_one_le_mul₀ (Real.exp_pos 4)).mpr
          (by linarith [Real.add_one_le_exp (4 : ℝ)]))
    have hden_ge : (1 / 4 : ℝ) * Real.exp (α * R) ≤ cosh (α * R) - 1 := by
      have hsq : (1 / 2 : ℝ) ≤ (1 - Real.exp (-α * R)) ^ 2 := by
        have h34 : (3 / 4 : ℝ) ≤ 1 - Real.exp (-α * R) := by linarith
        calc (1 / 2 : ℝ) ≤ (3 / 4) * (3 / 4) := by norm_num
          _ ≤ (1 - Real.exp (-α * R)) * (1 - Real.exp (-α * R)) :=
              mul_le_mul h34 h34 (by norm_num) (by linarith)
          _ = (1 - Real.exp (-α * R)) ^ 2 := (sq _).symm
      have hden_eq : cosh (α * R) - 1 =
          (1 / 2 : ℝ) * Real.exp (α * R) * (1 - Real.exp (-α * R)) ^ 2 := by
        rw [cosh_eq]
        have h1 : Real.exp (-(α * R)) = Real.exp (α * R) * Real.exp (-α * R) ^ 2 := by
          rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
        have h2 : (1 : ℝ) = Real.exp (α * R) * Real.exp (-α * R) := by
          rw [← Real.exp_add, show α * R + -α * R = 0 by ring, Real.exp_zero]
        linarith
      rw [hden_eq]
      calc (1 / 4 : ℝ) * Real.exp (α * R)
          = (1 / 2 : ℝ) * Real.exp (α * R) * (1 / 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hsq (by positivity)
    have hnum_le : cosh (α * (R / 2)) - 1 ≤ (1 / 2 : ℝ) * Real.exp (α * (R / 2)) := by
      rw [cosh_eq]
      have : Real.exp (-(α * (R / 2))) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    have hdiv_le : (cosh (α * (R / 2)) - 1) / (cosh (α * R) - 1) ≤
        2 * Real.exp (-α * R / 2) := by
      rw [div_le_iff₀ (by linarith [Real.exp_pos (α * R)])]
      have he : Real.exp (-α * R / 2) * Real.exp (α * R) = Real.exp (α * (R / 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hprod : 2 * Real.exp (-α * R / 2) * ((1 / 4 : ℝ) * Real.exp (α * R)) =
          (1 / 2 : ℝ) * Real.exp (α * (R / 2)) := by
        calc 2 * Real.exp (-α * R / 2) * ((1 / 4 : ℝ) * Real.exp (α * R))
            = (1 / 2 : ℝ) * (Real.exp (-α * R / 2) * Real.exp (α * R)) := by ring
          _ = _ := by rw [he]
      exact hnum_le.trans (hprod.symm.trans_le
        (mul_le_mul_of_nonneg_left hden_ge (by positivity)))
    have heq_M : ((m + 1 : ℕ) : ℝ) * (2 * Real.exp (-α * R / 2)) = M_mid := by
      have he1 : Real.exp (-α * R / 2) =
          (Real.pi * kbar / 8) ^ α * ((m + 1 : ℕ) : ℝ) ^ (-α) := by
        rw [show -α * R / 2 = (-R / 2) * α by ring, Real.exp_mul,
          exp_neg_hrgRadius_div_two hκ (by omega),
          show Real.pi * kbar / (8 * ((m + 1 : ℕ) : ℝ)) =
            (Real.pi * kbar / 8) * (((m + 1 : ℕ) : ℝ))⁻¹ by ring,
          Real.mul_rpow (by positivity) (by positivity),
          Real.inv_rpow hn_pos.le, ← Real.rpow_neg hn_pos.le]
      have hrp : ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (-α) =
          ((m + 1 : ℕ) : ℝ) ^ (1 - α) := by
        have ha := Real.rpow_add hn_pos 1 (-α)
        rw [Real.rpow_one, ← sub_eq_add_neg] at ha
        exact ha.symm
      rw [he1]; dsimp only [M_mid]
      calc ((m + 1 : ℕ) : ℝ) * (2 * ((Real.pi * kbar / 8) ^ α * ((m + 1 : ℕ) : ℝ) ^ (-α)))
          = 2 * (Real.pi * kbar / 8) ^ α *
              (((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (-α)) := by ring
        _ = 2 * (Real.pi * kbar / 8) ^ α * ((m + 1 : ℕ) : ℝ) ^ (1 - α) := by rw [hrp]
    exact (mul_le_mul_of_nonneg_left hdiv_le hn_pos.le).trans_eq heq_M
  have hset : {ω : Fin (m + 1) → PolarPoint | 2 * M_mid ≤
      ((Finset.univ.filter fun i : Fin (m + 1) => InDisk R (ω i) ∧ (ω i).r ≤ R / 2).card : ℝ)} =
      {ω | (1 + 1) * M_mid ≤
        ((Finset.univ.filter fun i : Fin (m + 1) => ω i ∈ Amid).card : ℝ)} := by
    ext ω; simp [Amid, show (1 + 1 : ℝ) = 2 by norm_num]
  rw [hrgMeasure_eq_pi]
  change (Measure.pi fun _ => hrgPointMeasure R α).real
      {ω | 2 * M_mid ≤
        ((Finset.univ.filter fun i : Fin (m + 1) => InDisk R (ω i) ∧ (ω i).r ≤ R / 2).card : ℝ)} ≤
    1 / ((m + 1 : ℕ) : ℝ)
  rw [hset]
  refine (measureReal_pi_card_ge_one_add_le_exp (m + 1) hAmid_meas hAmid_le zero_le_one
    le_rfl).trans ?_
  have h1 : 1 / ((m + 1 : ℕ) : ℝ) = Real.exp (-Real.log ((m + 1 : ℕ) : ℝ)) := by
    rw [one_div, Real.exp_neg, Real.exp_log hn_pos]
  rw [h1]
  have hlog_nn : 0 ≤ Real.log ((m + 1 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ m + 1 by omega))
  exact Real.exp_le_exp.mpr (by rw [one_pow]; linarith)

/-- Chernoff lower-tail bound on the probability that some vertex inside radius
`rj = max (R - 2 log (ε_d · (2 dj))) (R / 2)` (when `rj > R / 2`) has degree at most `2 dj`. -/
private lemma lowDeg_at_radius_prob_le {α kbar dj : ℝ} {m : ℕ}
    (hα_lo : 1 / 2 < α) (hκ : 0 < kbar) (hn8 : 8 ≤ m + 1)
    (hR_pos : 0 < hrgRadius kbar (m + 1))
    (hdj_ge : Real.log ((m + 1 : ℕ) : ℝ) ≤ dj)
    (hnb_lb : ∀ u, InDisk (hrgRadius kbar (m + 1)) u → hrgRadius kbar (m + 1) / 2 ≤ u.r →
      (α / ((α - 1 / 2) * Real.pi)) * Real.exp (-u.r / 2) ≤
        (hrgPointMeasure (hrgRadius kbar (m + 1)) α).real
          (hypBall u (hrgRadius kbar (m + 1)) ∩ {p | InDisk (hrgRadius kbar (m + 1)) p})) :
    let R := hrgRadius kbar (m + 1)
    let ε_d := 128 * (α - 1 / 2) / (α * kbar)
    let rj := max (R - 2 * Real.log (ε_d * (2 * dj))) (R / 2)
    (hrgMeasure kbar α (m + 1)).real
      {ω : Fin (m + 1) → PolarPoint | R / 2 < rj ∧
        ∃ i : Fin (m + 1), (ω i).r ≤ rj ∧ ((hrgGraph R ω).degree i : ℝ) ≤ 2 * dj} ≤
      1 / ((m + 1 : ℕ) : ℝ) ^ 2 := by
  classical
  dsimp only
  set R := hrgRadius kbar (m + 1)
  set ε_d := 128 * (α - 1 / 2) / (α * kbar)
  set rj := max (R - 2 * Real.log (ε_d * (2 * dj))) (R / 2)
  have hα_pos : 0 < α := by linarith
  have hαh : 0 < α - 1 / 2 := by linarith
  have hn_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  have : IsProbabilityMeasure (hrgPointMeasure R α) :=
    isProbabilityMeasure_hrgPointMeasure hR_pos hα_pos
  have : IsProbabilityMeasure (hrgMeasure kbar α (m + 1)) :=
    isProbabilityMeasure_hrgMeasure hR_pos hα_pos
  have hdj_pos : 0 < dj :=
    lt_of_lt_of_le (Real.log_pos (by exact_mod_cast (show 1 < m + 1 by omega))) hdj_ge
  by_cases hgt : R / 2 < rj
  · have hrj_eq : rj = R - 2 * Real.log (ε_d * (2 * dj)) :=
      max_eq_left_of_lt (by
        dsimp only [rj] at hgt
        by_contra hle; exact hgt.ne' (max_eq_right (not_lt.mp hle)))
    have hset : {ω : Fin (m + 1) → PolarPoint | R / 2 < rj ∧
        ∃ i : Fin (m + 1), (ω i).r ≤ rj ∧ ((hrgGraph R ω).degree i : ℝ) ≤ 2 * dj} =
        {ω | ∃ i : Fin (m + 1), (ω i).r ≤ rj ∧
          ((hrgGraph R ω).degree i : ℝ) ≤ 2 * dj} := by simp [hgt]
    rw [hset]
    refine (measureReal_exists_fin_le (P := hrgMeasure kbar α (m + 1))
      (b := 1 / ((m + 1 : ℕ) : ℝ) ^ 3) fun i => ?_).trans_eq (by field_simp [hn_pos.ne'])
    let Q : Set (PolarPoint × PolarPoint) := {q | hypDist q.1 q.2 ≤ R ∧ InDisk R q.2}
    have hQ_meas : MeasurableSet Q :=
      (measurableSet_le (measurable_hypDist measurable_fst measurable_snd)
        measurable_const).inter ((measurableSet_inDisk R).preimage measurable_snd)
    have hsub_i : {ω : Fin (m + 1) → PolarPoint |
        (ω i).r ≤ rj ∧ ((hrgGraph R ω).degree i : ℝ) ≤ 2 * dj} ⊆
        {ω | (ω i).r ≤ rj ∧
          ((Finset.univ.filter fun l : Fin m =>
            (ω i, ω (i.succAbove l)) ∈ Q).card : ℝ) ≤ 2 * dj} := by
      intro ω ⟨hr, hdeg⟩
      refine ⟨hr, le_trans ?_ hdeg⟩
      rw [hrgGraph_degree_eq_succAbove_count]
      exact_mod_cast Finset.card_le_card fun l hl => by
        have hlQ : (ω i, ω (i.succAbove l)) ∈ Q := (Finset.mem_filter.mp hl).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlQ.1⟩
    refine (measureReal_mono hsub_i).trans ?_
    let F_deg : PolarPoint → (Fin m → PolarPoint) → Prop := fun u ω' =>
      u.r ≤ rj ∧ ((Finset.univ.filter fun l : Fin m => (u, ω' l) ∈ Q).card : ℝ) ≤ 2 * dj
    have hF_meas : MeasurableSet {z : PolarPoint × (Fin m → PolarPoint) | F_deg z.1 z.2} :=
      MeasurableSet.inter
        (measurableSet_le (measurable_polarPoint_r.comp measurable_fst) measurable_const)
        (measurableSet_le (measurable_pair_count hQ_meas) measurable_const)
    refine measureReal_pi_cond_one_le (F := F_deg) hR_pos hα_pos i hF_meas
      (by positivity) fun u hu => ?_
    dsimp only [F_deg]
    by_cases hur : u.r ≤ rj
    · have hAu_meas : MeasurableSet (hypBall u R ∩ {p | InDisk R p}) :=
        hQ_meas.preimage (measurable_const.prodMk measurable_id)
      have hM_ge : 8 * (2 * dj) ≤
          (m : ℝ) * (hrgPointMeasure R α).real (hypBall u R ∩ {p | InDisk R p}) := by
        have hμ_ge : (α / ((α - 1 / 2) * Real.pi)) * Real.exp (-rj / 2) ≤
            (hrgPointMeasure R α).real (hypBall u R ∩ {p | InDisk R p}) := by
          rcases le_or_gt (R / 2) u.r with hge | hlt
          · exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
              (by positivity)).trans (hnb_lb u hu hge)
          · have hu' : InDisk R ⟨R / 2, u.φ⟩ := ⟨by linarith, by linarith, hu.2.2⟩
            have hsub_u' : hypBall ⟨R / 2, u.φ⟩ R ∩ {p | InDisk R p} ⊆
                hypBall u R ∩ {p | InDisk R p} := by
              intro p ⟨hdist, hp⟩
              refine ⟨?_, hp⟩
              rcases le_or_gt p.r (R / 2) with hple | _
              · exact hypDist_le_of_radius_le_half hR_pos hu.1 hlt.le hp.1 hple
              · exact (domArea_subset_of_radius_le hR_pos hu hu' hlt.le rfl
                  ⟨hu', fun _ _ h => h⟩).2 p hp hdist
            exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
              (by positivity)).trans ((hnb_lb ⟨R / 2, u.φ⟩ hu' le_rfl).trans
                (measureReal_mono hsub_u'))
        have hm_half : ((m + 1 : ℕ) : ℝ) / 2 ≤ (m : ℝ) := by
          have : (2 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast (show 2 ≤ m + 1 by omega)
          have hmc : (m : ℝ) = ((m + 1 : ℕ) : ℝ) - 1 := by push_cast; ring
          linarith
        have he_rj : Real.exp (-rj / 2) =
            (Real.pi * kbar / (8 * ((m + 1 : ℕ) : ℝ))) * (ε_d * (2 * dj)) := by
          rw [hrj_eq, show -(R - 2 * Real.log (ε_d * (2 * dj))) / 2 =
              -R / 2 + Real.log (ε_d * (2 * dj)) by ring,
            Real.exp_add, exp_neg_hrgRadius_div_two hκ (by omega),
            Real.exp_log (by positivity)]
        calc 8 * (2 * dj)
            = (((m + 1 : ℕ) : ℝ) / 2) *
                ((α / ((α - 1 / 2) * Real.pi)) * Real.exp (-rj / 2)) := by
              rw [he_rj]; dsimp only [ε_d]
              have h2α : 2 * α - 1 ≠ 0 := by linarith
              field_simp [Real.pi_pos.ne', hαh.ne', h2α, hα_pos.ne', hκ.ne', hn_pos.ne']; ring
          _ ≤ (m : ℝ) * (hrgPointMeasure R α).real (hypBall u R ∩ {p | InDisk R p}) :=
              mul_le_mul hm_half hμ_ge (by positivity) (Nat.cast_nonneg m)
      have hset_u : {ω' : Fin m → PolarPoint | u.r ≤ rj ∧
          ((Finset.univ.filter fun l : Fin m => (u, ω' l) ∈ Q).card : ℝ) ≤ 2 * dj} ⊆
          {ω' | ((Finset.univ.filter fun l : Fin m =>
            ω' l ∈ hypBall u R ∩ {p | InDisk R p}).card : ℝ) ≤
            (1 - 3 / 4) * (8 * (2 * dj))} := by
        intro ω' ⟨_, hle⟩
        change ((Finset.univ.filter fun l : Fin m => (u, ω' l) ∈ Q).card : ℝ) ≤ _
        linarith
      refine (measureReal_mono hset_u).trans
        ((measureReal_pi_card_le_one_sub_le_exp m hAu_meas hM_ge (by norm_num)).trans ?_)
      have hpow : 1 / ((m + 1 : ℕ) : ℝ) ^ 3 =
          Real.exp (-3 * Real.log ((m + 1 : ℕ) : ℝ)) := by
        rw [one_div, show (((m + 1 : ℕ) : ℝ) ^ 3)⁻¹ = ((m + 1 : ℕ) : ℝ) ^ (-(3 : ℝ)) by
          rw [Real.rpow_neg hn_pos.le]; norm_cast, Real.rpow_def_of_pos hn_pos, mul_comm]
      rw [hpow]
      exact Real.exp_le_exp.mpr (by linarith)
    · have : {ω' : Fin m → PolarPoint | u.r ≤ rj ∧
          ((Finset.univ.filter fun l : Fin m => (u, ω' l) ∈ Q).card : ℝ) ≤ 2 * dj} = ∅ := by
        simp [hur]
      rw [this, measureReal_empty]; positivity
  · have : {ω : Fin (m + 1) → PolarPoint | R / 2 < rj ∧
        ∃ i : Fin (m + 1), (ω i).r ≤ rj ∧ ((hrgGraph R ω).degree i : ℝ) ≤ 2 * dj} = ∅ := by
      simp [hgt]
    rw [this, measureReal_empty]; positivity

private lemma rpow_card_le_of_radius_le_half {α kbar ε_d d : ℝ} {m : ℕ}
    (h1α : 0 < 1 - α) (hκ : 0 < kbar) (hε : 0 < ε_d) (hd : 0 < d)
    (hr_le : hrgRadius kbar (m + 1) - 2 * Real.log (ε_d * (2 * d)) ≤ hrgRadius kbar (m + 1) / 2) :
    ((m + 1 : ℕ) : ℝ) ^ (1 - α) ≤
      ((2 * ε_d) ^ 2 * (Real.pi * kbar / 8)) ^ (1 - α) * d ^ (2 - 2 * α) := by
  have hn_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  have h2 := Real.exp_le_exp.mpr
    (show hrgRadius kbar (m + 1) / 2 ≤ 2 * Real.log (2 * ε_d * d) by
      rw [show 2 * ε_d * d = ε_d * (2 * d) by ring]; linarith)
  have heR : Real.exp (hrgRadius kbar (m + 1) / 2) =
      8 * ((m + 1 : ℕ) : ℝ) / (Real.pi * kbar) := by
    rw [hrgRadius_eq_two_mul_log, show 2 * Real.log (8 * ((m + 1 : ℕ) : ℝ) / (Real.pi * kbar)) / 2 =
        Real.log (8 * ((m + 1 : ℕ) : ℝ) / (Real.pi * kbar)) by ring, Real.exp_log (by positivity)]
  have he2 : Real.exp (2 * Real.log (2 * ε_d * d)) = (2 * ε_d * d) ^ 2 := by
    rw [show (2 : ℝ) * Real.log (2 * ε_d * d) = Real.log ((2 * ε_d * d) ^ 2) by
      rw [Real.log_pow]; push_cast; ring, Real.exp_log (by positivity)]
  rw [heR, he2] at h2
  have hn_le : ((m + 1 : ℕ) : ℝ) ≤ ((2 * ε_d) ^ 2 * (Real.pi * kbar / 8)) * d ^ 2 := by
    have := (div_le_iff₀ (show 0 < Real.pi * kbar by positivity)).mp h2
    linarith [show (2 * ε_d * d) ^ 2 * (Real.pi * kbar) =
      8 * (((2 * ε_d) ^ 2 * (Real.pi * kbar / 8)) * d ^ 2) by ring]
  calc ((m + 1 : ℕ) : ℝ) ^ (1 - α)
      ≤ (((2 * ε_d) ^ 2 * (Real.pi * kbar / 8)) * d ^ 2) ^ (1 - α) :=
        Real.rpow_le_rpow hn_pos.le hn_le h1α.le
    _ = ((2 * ε_d) ^ 2 * (Real.pi * kbar / 8)) ^ (1 - α) * d ^ (2 - 2 * α) := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast d 2, ← Real.rpow_mul hd.le]
        congr 2; push_cast; ring

/-- **Bounded-Degree Pathwidth Corollary (uniform in `d ∈ [0, √n]`,
`hyperbolic_vertex_cover_arxiv.tex:843-891`)**:
for any hyperbolic random graph with `α ∈ (1/2, 1)` and `kbar > 0`, there exists a constant
`C > 0` such that with probability `1 - O(n⁻¹)`, simultaneously for EVERY `0 ≤ d ≤ √n`,
`pw(G_{≤ d}) ≤ C * (d ^ (2 - 2 α) + log n)`. -/
theorem whp_pathwidth_degLeSubgraph_uniform {α kbar : ℝ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (hκ : 0 < kbar) :
    ∃ C : ℝ, 0 < C ∧
      HoldsWhp kbar α fun n ω =>
        ∀ d : ℝ, 0 ≤ d → d ≤ √(n : ℝ) →
          (pathwidth (@degLeSubgraph (Fin n) _ (hrgGraph (hrgRadius kbar n) ω)
            (Classical.decRel _) d) : ℝ) ≤ C * (d ^ (2 - 2 * α) + Real.log (n : ℝ)) := by
  classical
  have hα_pos : 0 < α := by linarith
  have hαh : 0 < α - 1 / 2 := by linarith
  have h1α : 0 < 1 - α := by linarith
  have h2α : 0 < 2 - 2 * α := by linarith
  -- Choose `ε_d > 0` so `(1 / 2) * (α * kbar / (4 * (α - 1/2))) * ε_d = 16`!
  let ε_d : ℝ := 128 * (α - 1 / 2) / (α * kbar)
  have hε_pos : 0 < ε_d := by positivity
  obtain ⟨c_iw, hc_iw, C_iw, hC_iw, hev_iw⟩ :=
    intervalWidth_outerBandSupergraph_failure_le hα_lo hα_hi hκ zero_lt_one
  obtain ⟨Cn, hCn, hnbhd⟩ := neighborhood_measure_bounds hα_lo hα_hi hκ
  -- Constant `C` covering Case (i) (`r_j > R/2`) and Case (ii) (`r_j = R/2`):
  let C_arc : ℝ := 2 * (4 * α / ((1 - α) * Real.pi)) * (Real.pi * kbar / 8) *
    (2 * ε_d) ^ (2 - 2 * α) * 16
  let C_mid : ℝ := (4 * (Real.pi * kbar / 8) ^ α +
    2 * (4 * α / ((1 - α) * Real.pi)) * (Real.pi * kbar / 8) ^ α * 16) *
    ((2 * ε_d) ^ 2 * (Real.pi * kbar / 8)) ^ (1 - α)
  let C₀ : ℝ := C_iw + C_arc + C_mid
  let C : ℝ := 2 * C₀ + 16
  refine ⟨C, by positivity, 4, ?_⟩
  have hR_tend := tendsto_hrgRadius_atTop hκ
  have hlog_tend : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hdec_small : ∀ᶠ n : ℕ in atTop,
      Cn * Real.exp (-(α - 1 / 2) * hrgRadius kbar n / 4) ≤ α / ((α - 1 / 2) * Real.pi) := by
    have ht : Tendsto (fun n => Cn * Real.exp (-(α - 1 / 2) * hrgRadius kbar n / 4))
        atTop (nhds 0) := by
      rw [show (0 : ℝ) = Cn * 0 by ring]
      refine Tendsto.const_mul Cn (Real.tendsto_exp_atBot.comp ?_)
      have heq : (fun n => -(α - 1 / 2) * hrgRadius kbar n / 4) =
          fun n => (-((α - 1 / 2) / 4)) * hrgRadius kbar n := by ext n; ring
      rw [heq]; exact tendsto_const_nhds.neg_mul_atTop (by linarith) hR_tend
    exact ht.eventually (ge_mem_nhds (by positivity))
  have hmid_big : ∀ᶠ n : ℕ in atTop,
      9 * Real.log (n : ℝ) ≤ 2 * (Real.pi * kbar / 8) ^ α * (n : ℝ) ^ (1 - α) := by
    have hlim := (isLittleO_log_rpow_atTop h1α).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
    let K : ℝ := 2 * (Real.pi * kbar / 8) ^ α / 9
    filter_upwards [hlim.eventually (gt_mem_nhds (show 0 < K by positivity)),
      eventually_ge_atTop 2] with n hlt _
    have hn_pos : (0 : ℝ) < n := by positivity
    dsimp only [Function.comp_apply] at hlt
    rw [div_lt_iff₀ (Real.rpow_pos_of_pos hn_pos _)] at hlt
    have hm := mul_lt_mul_of_pos_left hlt (by norm_num : (0 : ℝ) < 9)
    have : 9 * (K * (n : ℝ) ^ (1 - α)) = 2 * (Real.pi * kbar / 8) ^ α * (n : ℝ) ^ (1 - α) := by
      dsimp only [K]; ring
    linarith
  have hlog2_small : ∀ᶠ n : ℕ in atTop, (Nat.log 2 n + 2 : ℝ) ≤ (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 8] with n hn8
    have hlt : Nat.log 2 n < n := Nat.log_lt_self 2 (by omega)
    have h2 : Nat.log 2 n + 2 ≤ n := by
      rcases le_or_gt (Nat.log 2 n) 3 with h3 | h3
      · omega
      · have hpow : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
        have hgrow : ∀ k, 4 ≤ k → k + 2 ≤ 2 ^ k := by
          intro k hk
          induction k, hk using Nat.le_induction with
          | base => norm_num
          | succ k hk ih => rw [Nat.pow_succ]; omega
        exact (hgrow _ h3).trans hpow
    exact_mod_cast h2
  filter_upwards [hev_iw, hnbhd, hdec_small, hmid_big, hlog2_small,
    hR_tend.eventually_ge_atTop 8,
    hlog_tend.eventually_ge_atTop (max 2 (1 / (2 * ε_d))),
    eventually_ge_atTop 8]
    with n hiw hnb hdec hmid_n hK_le hR8 hlog_ge hn8
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  let R := hrgRadius kbar (m + 1)
  have hR_pos : 0 < R := by linarith
  have hn_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  have hlog2 : 2 ≤ Real.log ((m + 1 : ℕ) : ℝ) := (le_max_left _ _).trans hlog_ge
  have hlog_pos : 0 < Real.log ((m + 1 : ℕ) : ℝ) := by linarith
  have := isProbabilityMeasure_hrgPointMeasure hR_pos hα_pos
  have := isProbabilityMeasure_hrgMeasure (kbar := kbar) (α := α) (n := m + 1) hR_pos hα_pos
  -- Dyadic levels `j ∈ Finset.range K` with `K = Nat.log 2 (m + 1) + 2`:
  let K : ℕ := Nat.log 2 (m + 1) + 2
  let d₀ : ℝ := Real.log ((m + 1 : ℕ) : ℝ) ^ (1 / (2 - 2 * α))
  have hd₀_ge_log : Real.log ((m + 1 : ℕ) : ℝ) ≤ d₀ := by
    dsimp only [d₀]
    conv_lhs => rw [← Real.rpow_one (Real.log ((m + 1 : ℕ) : ℝ))]
    refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
    rw [one_le_div h2α]; linarith
  have hd₀_pow : d₀ ^ (2 - 2 * α) = Real.log ((m + 1 : ℕ) : ℝ) := by
    dsimp only [d₀]
    rw [← Real.rpow_mul hlog_pos.le, one_div_mul_cancel h2α.ne', Real.rpow_one]
  let dj : ℕ → ℝ := fun j => d₀ * (2 : ℝ) ^ j
  let rj : ℕ → ℝ := fun j => max (R - 2 * Real.log (ε_d * (2 * dj j))) (R / 2)
  have hrj_bounds : ∀ j, R / 2 ≤ rj j ∧ rj j ≤ R := by
    intro j
    refine ⟨le_max_right _ _, max_le ?_ (by linarith)⟩
    have h1 : 1 ≤ ε_d * (2 * dj j) := by
      have hd_ge : Real.log ((m + 1 : ℕ) : ℝ) ≤ dj j := by
        calc Real.log ((m + 1 : ℕ) : ℝ) ≤ d₀ * 1 := by linarith
          _ ≤ d₀ * (2 : ℝ) ^ j :=
            mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num)) (by linarith)
      have h2 := (div_le_iff₀ (by positivity)).mp ((le_max_right _ _).trans hlog_ge)
      have h3 : 2 * ε_d * Real.log ((m + 1 : ℕ) : ℝ) ≤ ε_d * (2 * dj j) := by
        have := mul_le_mul_of_nonneg_left hd_ge (show 0 ≤ 2 * ε_d by positivity); linarith
      linarith
    linarith [Real.log_nonneg h1]
  let r_cut := R - (1 / (1 - α)) * Real.log (Real.log (((m + 1 : ℕ) : ℝ) ^ c_iw))
  let GoodIW : ℝ → (Fin (m + 1) → PolarPoint) → Prop := fun r ω =>
    if r_cut ≤ r then
      (intervalWidth (outerBandSupergraph R r ω) : ℝ) ≤ C_iw * Real.log ((m + 1 : ℕ) : ℝ)
    else
      (intervalWidth (outerBandSupergraph R r ω) : ℝ) ≤
        (1 + 1) * (4 * α / ((1 - α) * Real.pi)) * ((m + 1 : ℕ) : ℝ) *
          Real.exp (-((α - 1 / 2) * R) - (1 - α) * r) *
          (1 - Real.exp (-(1 - α) * (R - r)) + 2 * Real.exp (-(2 * r - R)) +
            12 * Real.exp (-α * R))
  -- Four bad events:
  let Bad₀ : Set (Fin (m + 1) → PolarPoint) := {ω | ¬ ∀ i, InDisk R (ω i)}
  let BadIW_mid : Set (Fin (m + 1) → PolarPoint) := {ω | ¬ GoodIW (R / 2) ω}
  let M_mid : ℝ := 2 * (Real.pi * kbar / 8) ^ α * ((m + 1 : ℕ) : ℝ) ^ (1 - α)
  let BadCard_mid : Set (Fin (m + 1) → PolarPoint) :=
    {ω | 2 * M_mid ≤ ((Finset.univ.filter fun i : Fin (m + 1) =>
      InDisk R (ω i) ∧ (ω i).r ≤ R / 2).card : ℝ)}
  let BadIW_grid : Set (Fin (m + 1) → PolarPoint) :=
    ⋃ j ∈ Finset.range K, {ω | ¬ GoodIW (rj j) ω}
  let BadDeg_grid : Set (Fin (m + 1) → PolarPoint) :=
    ⋃ j ∈ Finset.range K,
      {ω | R / 2 < rj j ∧ ∃ i : Fin (m + 1), (ω i).r ≤ rj j ∧
        ((hrgGraph R ω).degree i : ℝ) ≤ 2 * dj j}
  -- First show that outside `Bad₀ ∪ BadIW_mid ∪ BadCard_mid ∪ BadIW_grid ∪ BadDeg_grid`,
  -- the pathwidth bound holds for ALL `0 ≤ d ≤ √(m + 1)`!
  have hdet : {ω : Fin (m + 1) → PolarPoint |
      ¬ ∀ d : ℝ, 0 ≤ d → d ≤ √((m + 1 : ℕ) : ℝ) →
        (pathwidth (@degLeSubgraph (Fin (m + 1)) _ (hrgGraph R ω)
          (Classical.decRel _) d) : ℝ) ≤
          C * (d ^ (2 - 2 * α) + Real.log ((m + 1 : ℕ) : ℝ))} ⊆
      Bad₀ ∪ (BadIW_mid ∪ (BadCard_mid ∪ (BadIW_grid ∪ BadDeg_grid))) := by
    intro ω hfail
    by_cases h0 : ω ∈ Bad₀; · exact Or.inl h0
    by_cases h1 : ω ∈ BadIW_mid; · exact Or.inr (Or.inl h1)
    by_cases h2 : ω ∈ BadCard_mid; · exact Or.inr (Or.inr (Or.inl h2))
    by_cases h3 : ω ∈ BadIW_grid; · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
    by_cases h4 : ω ∈ BadDeg_grid; · exact Or.inr (Or.inr (Or.inr (Or.inr h4)))
    exfalso; apply hfail
    have hall : ∀ i, InDisk R (ω i) := not_not.mp h0
    have hgiw_mid : GoodIW (R / 2) ω := not_not.mp h1
    have hcard_mid : ((Finset.univ.filter fun i : Fin (m + 1) =>
        InDisk R (ω i) ∧ (ω i).r ≤ R / 2).card : ℝ) < 2 * M_mid := not_le.mp h2
    have hgiw_j : ∀ j < K, GoodIW (rj j) ω := fun j hj =>
      not_not.mp fun hn => h3 (Set.mem_biUnion (Finset.mem_range.mpr hj) hn)
    have hdeg_j : ∀ j < K, R / 2 < rj j → ∀ i : Fin (m + 1), (ω i).r ≤ rj j →
        2 * dj j < ((hrgGraph R ω).degree i : ℝ) := by
      intro j hj hgt i hir
      by_contra hle
      exact h4 (Set.mem_biUnion (Finset.mem_range.mpr hj) ⟨hgt, i, hir, not_lt.mp hle⟩)
    let _ : DecidableRel (hrgGraph R ω).Adj := Classical.decRel _
    have hpw_le_iw : ∀ r, (pathwidth (outerBandGraph R r ω) : ℝ) ≤
        (intervalWidth (outerBandSupergraph R r ω) : ℝ) := fun r =>
      Nat.cast_le.mpr ((pathwidth_mono (outerBandGraph_le_outerBandSupergraph hR_pos hall)).trans
        ((pathwidth_le_intervalWidth_sub_one _).trans (Nat.sub_le _ _)))
    -- Helper proving `pw(G_{≤ 2 * dj j}) ≤ (C_iw + C_arc + C_mid) * ((dj j)^(2-2α) + log(m+1))`:
    have hlevel : ∀ j < K,
        (pathwidth (degLeSubgraph (hrgGraph R ω) (2 * dj j)) : ℝ) ≤
          C₀ * ((dj j) ^ (2 - 2 * α) + Real.log ((m + 1 : ℕ) : ℝ)) := by
      intro j hj
      have hdj_pos : 0 < dj j := mul_pos (by linarith) (by positivity)
      rcases lt_or_eq_of_le (hrj_bounds j).1 with hgt | heq
      · -- Case (i): `rj j > R / 2`, so `rj j = R - 2 log (ε_d * 2 * dj j)` and
        -- `G_{≤ 2 dj j} ⊆ G_{rj j}`.
        have hrj_eq : rj j = R - 2 * Real.log (ε_d * (2 * dj j)) :=
          max_eq_left_of_lt (by
            dsimp only [rj] at hgt
            by_contra hle
            exact hgt.ne' (max_eq_right (not_lt.mp hle)))
        have hsub_V : {v : Fin (m + 1) | ((hrgGraph R ω).degree v : ℝ) ≤ 2 * dj j} ⊆
            {v : Fin (m + 1) | rj j ≤ (ω v).r} := fun v hv =>
          le_of_not_gt fun hlt => not_lt_of_ge hv (hdeg_j j hj hgt v hlt.le)
        have hpw1 : (pathwidth (degLeSubgraph (hrgGraph R ω) (2 * dj j)) : ℝ) ≤
            (intervalWidth (outerBandSupergraph R (rj j) ω) : ℝ) :=
          (Nat.cast_le.mpr (pathwidth_le_of_induce_subset (hrgGraph R ω) hsub_V)).trans
            (hpw_le_iw (rj j))
        have hg := hgiw_j j hj
        dsimp only [GoodIW] at hg
        split_ifs at hg with hrc
        · refine hpw1.trans (hg.trans ?_)
          have hnn : 0 ≤ (C_arc + C_mid) * (dj j) ^ (2 - 2 * α) := by positivity
          have hnn2 : 0 ≤ (C_arc + C_mid) * Real.log ((m + 1 : ℕ) : ℝ) := by positivity
          have hnn3 : 0 ≤ C_iw * (dj j) ^ (2 - 2 * α) := by positivity
          dsimp only [C₀]; linarith
        · rw [show (1 + 1 : ℝ) = 2 by norm_num] at hg
          refine hpw1.trans (hg.trans ?_)
          have hexp_rj : ((m + 1 : ℕ) : ℝ) * Real.exp (-((α - 1 / 2) * R) - (1 - α) * rj j) =
              (Real.pi * kbar / 8) * (2 * ε_d) ^ (2 - 2 * α) * (dj j) ^ (2 - 2 * α) := by
            rw [hrj_eq, show -((α - 1 / 2) * R) - (1 - α) * (R - 2 * Real.log (ε_d * (2 * dj j))) =
                -R / 2 + Real.log (2 * ε_d * dj j) * (2 - 2 * α) by
                  rw [show ε_d * (2 * dj j) = 2 * ε_d * dj j by ring]; ring,
              Real.exp_add, exp_neg_hrgRadius_div_two hκ (by omega),
              ← Real.rpow_def_of_pos (by positivity),
              Real.mul_rpow (by positivity) hdj_pos.le]
            field_simp [hn_pos.ne']
          have hbr_le16 : 1 - Real.exp (-(1 - α) * (R - rj j)) + 2 * Real.exp (-(2 * rj j - R)) +
              12 * Real.exp (-α * R) ≤ 16 := by
            have h1 : Real.exp (-(2 * rj j - R)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
            have h2 : Real.exp (-α * R) ≤ 1 := Real.exp_le_one_iff.mpr
              (by linarith [mul_nonneg hα_pos.le hR_pos.le])
            linarith [Real.exp_pos (-(1 - α) * (R - rj j))]
          have hval : 2 * (4 * α / ((1 - α) * Real.pi)) * ((m + 1 : ℕ) : ℝ) *
              Real.exp (-((α - 1 / 2) * R) - (1 - α) * rj j) *
              (1 - Real.exp (-(1 - α) * (R - rj j)) + 2 * Real.exp (-(2 * rj j - R)) +
                12 * Real.exp (-α * R)) ≤ C_arc * (dj j) ^ (2 - 2 * α) := by
            rw [mul_assoc (2 * _), hexp_rj]
            have hm := mul_le_mul_of_nonneg_left hbr_le16
              (show 0 ≤ 2 * (4 * α / ((1 - α) * Real.pi)) *
                ((Real.pi * kbar / 8) * (2 * ε_d) ^ (2 - 2 * α) * (dj j) ^ (2 - 2 * α))
                by positivity)
            dsimp only [C_arc]; linarith
          refine hval.trans ?_
          have hnn1 : 0 ≤ (C_iw + C_mid) * (dj j) ^ (2 - 2 * α) := by positivity
          have hnn2 : 0 ≤ (C_iw + C_arc + C_mid) * Real.log ((m + 1 : ℕ) : ℝ) := by positivity
          dsimp only [C₀]; linarith
      · -- Case (ii): `rj j = R / 2`, so `R - 2 log(2 ε_d dj j) ≤ R / 2`, hence
        -- `(2 ε_d dj j)^2 ≥ exp(R/2) = 8(m+1)/(π kbar)`, so `(m+1)^{1-α} ≤ ((2 ε_d)^2 π kbar /
        -- 8)^{1-α} (dj j)^{2-2α}`!
        have hr_le : R - 2 * Real.log (ε_d * (2 * dj j)) ≤ R / 2 := by
          have : max (R - 2 * Real.log (ε_d * (2 * dj j))) (R / 2) = R / 2 := heq.symm
          exact (le_max_left _ _).trans_eq this
        have hn_le_dj : ((m + 1 : ℕ) : ℝ) ^ (1 - α) ≤
            ((2 * ε_d) ^ 2 * (Real.pi * kbar / 8)) ^ (1 - α) * (dj j) ^ (2 - 2 * α) :=
          rpow_card_le_of_radius_le_half h1α hκ hε_pos hdj_pos hr_le
        -- Bound `pw(G_{≤ 2 dj j}) ≤ pw(G) ≤ pw(G_{R/2}) + |V ∩ B_O(R/2)|`!
        let S_in := Finset.univ.filter fun i : Fin (m + 1) => (ω i).r < R / 2
        have hcard_in : (S_in.card : ℝ) ≤ 2 * M_mid := by
          refine (Nat.cast_le.mpr (Finset.card_le_card fun i hi => ?_)).trans hcard_mid.le
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hall i, (Finset.mem_filter.mp hi).2.le⟩
        have hcompl_eq : ((S_in : Set (Fin (m + 1)))ᶜ) = {i : Fin (m + 1) | R / 2 ≤ (ω i).r} := by
          ext i; simp [S_in]
        have hpw_all : (pathwidth (degLeSubgraph (hrgGraph R ω) (2 * dj j)) : ℝ) ≤
            (pathwidth (outerBandGraph R (R / 2) ω) : ℝ) + (S_in.card : ℝ) := by
          have h1 : pathwidth (degLeSubgraph (hrgGraph R ω) (2 * dj j)) ≤
              pathwidth (hrgGraph R ω) := pathwidth_induce_le _ _
          have h2 := pathwidth_le_induce_compl_add_card (hrgGraph R ω) S_in
          rw [hcompl_eq] at h2
          exact_mod_cast h1.trans h2
        have hpw_mid : (pathwidth (outerBandGraph R (R / 2) ω) : ℝ) ≤
            C_iw * Real.log ((m + 1 : ℕ) : ℝ) +
              (2 * (4 * α / ((1 - α) * Real.pi)) * (Real.pi * kbar / 8) ^ α * 16) *
                ((m + 1 : ℕ) : ℝ) ^ (1 - α) := by
          refine (hpw_le_iw (R / 2)).trans ?_
          dsimp only [GoodIW] at hgiw_mid
          split_ifs at hgiw_mid with hrc
          · linarith [show 0 ≤ (2 * (4 * α / ((1 - α) * Real.pi)) *
                (Real.pi * kbar / 8) ^ α * 16) * ((m + 1 : ℕ) : ℝ) ^ (1 - α) by positivity]
          · have hexp_mid : ((m + 1 : ℕ) : ℝ) * Real.exp (-((α - 1 / 2) * R) - (1 - α) * (R / 2)) =
                (Real.pi * kbar / 8) ^ α * ((m + 1 : ℕ) : ℝ) ^ (1 - α) := by
              rw [show -((α - 1 / 2) * R) - (1 - α) * (R / 2) = (-R / 2) * α by ring,
                Real.exp_mul, exp_neg_hrgRadius_div_two hκ (by omega),
                show Real.pi * kbar / (8 * ((m + 1 : ℕ) : ℝ)) =
                  (Real.pi * kbar / 8) * (((m + 1 : ℕ) : ℝ))⁻¹ by ring,
                Real.mul_rpow (by positivity) (by positivity),
                Real.inv_rpow hn_pos.le, ← Real.rpow_neg hn_pos.le,
                ← mul_assoc, mul_comm (((m + 1 : ℕ) : ℝ)) ((Real.pi * kbar / 8) ^ α), mul_assoc]
              have hrp : ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (-α) =
                  ((m + 1 : ℕ) : ℝ) ^ (1 - α) := by
                have ha := Real.rpow_add hn_pos 1 (-α)
                rw [Real.rpow_one, ← sub_eq_add_neg] at ha
                exact ha.symm
              exact congrArg ((Real.pi * kbar / 8) ^ α * ·) hrp
            have hbr16 : 1 - Real.exp (-(1 - α) * (R - R / 2)) + 2 * Real.exp (-(2 * (R / 2) - R)) +
                12 * Real.exp (-α * R) ≤ 16 := by
              have : Real.exp (-α * R) ≤ 1 := Real.exp_le_one_iff.mpr
                (by linarith [mul_nonneg hα_pos.le hR_pos.le])
              rw [show -(2 * (R / 2) - R) = 0 by ring, Real.exp_zero]
              linarith [Real.exp_pos (-(1 - α) * (R - R / 2))]
            have hstep : 2 * (4 * α / ((1 - α) * Real.pi)) * ((m + 1 : ℕ) : ℝ) *
                Real.exp (-((α - 1 / 2) * R) - (1 - α) * (R / 2)) *
                (1 - Real.exp (-(1 - α) * (R - R / 2)) + 2 * Real.exp (-(2 * (R / 2) - R)) +
                  12 * Real.exp (-α * R)) ≤
                (2 * (4 * α / ((1 - α) * Real.pi)) * (Real.pi * kbar / 8) ^ α * 16) *
                  ((m + 1 : ℕ) : ℝ) ^ (1 - α) := by
              rw [mul_assoc (2 * _), hexp_mid]
              have := mul_le_mul_of_nonneg_left hbr16
                (show 0 ≤ 2 * (4 * α / ((1 - α) * Real.pi)) *
                  ((Real.pi * kbar / 8) ^ α * ((m + 1 : ℕ) : ℝ) ^ (1 - α)) by positivity)
              linarith
            rw [show (1 + 1 : ℝ) = 2 by norm_num] at hgiw_mid
            linarith [show 0 ≤ C_iw * Real.log ((m + 1 : ℕ) : ℝ) by positivity]
        have htot_mid : (pathwidth (outerBandGraph R (R / 2) ω) : ℝ) + 2 * M_mid ≤
            C_iw * Real.log ((m + 1 : ℕ) : ℝ) + C_mid * (dj j) ^ (2 - 2 * α) := by
          have hcoef_sum : (pathwidth (outerBandGraph R (R / 2) ω) : ℝ) + 2 * M_mid ≤
              C_iw * Real.log ((m + 1 : ℕ) : ℝ) +
                (4 * (Real.pi * kbar / 8) ^ α +
                  2 * (4 * α / ((1 - α) * Real.pi)) * (Real.pi * kbar / 8) ^ α * 16) *
                  ((m + 1 : ℕ) : ℝ) ^ (1 - α) := by
            dsimp only [M_mid]; linarith
          have hm := mul_le_mul_of_nonneg_left hn_le_dj
            (show 0 ≤ 4 * (Real.pi * kbar / 8) ^ α +
              2 * (4 * α / ((1 - α) * Real.pi)) * (Real.pi * kbar / 8) ^ α * 16 by positivity)
          dsimp only [C_mid]; linarith
        refine hpw_all.trans ((add_le_add_right hcard_in _).trans (htot_mid.trans ?_))
        have hnn1 : 0 ≤ (C_iw + C_arc) * (dj j) ^ (2 - 2 * α) := by positivity
        have hnn2 : 0 ≤ (C_arc + C_mid) * Real.log ((m + 1 : ℕ) : ℝ) := by positivity
        dsimp only [C₀]; linarith
    intro d hd0 hdsqrt
    rcases le_or_gt d (2 * d₀) with hsmall | hlarge
    · have h0K : 0 < K := by dsimp only [K]; omega
      have hsub : {v : Fin (m + 1) | ((hrgGraph R ω).degree v : ℝ) ≤ d} ⊆
          {v : Fin (m + 1) | ((hrgGraph R ω).degree v : ℝ) ≤ 2 * dj 0} := by
        intro v hv
        have hd0_eq : 2 * dj 0 = 2 * d₀ := by dsimp only [dj]; ring
        exact hv.trans (hsmall.trans_eq hd0_eq.symm)
      have hlev0 := hlevel 0 h0K
      have hdj0 : (dj 0) ^ (2 - 2 * α) = Real.log ((m + 1 : ℕ) : ℝ) := by
        dsimp only [dj]; rw [pow_zero, mul_one, hd₀_pow]
      rw [hdj0] at hlev0
      refine (Nat.cast_le.mpr (pathwidth_le_of_induce_subset _ hsub)).trans (hlev0.trans ?_)
      have hnn1 : 0 ≤ C * d ^ (2 - 2 * α) := mul_nonneg (by dsimp [C]; positivity)
        (Real.rpow_nonneg hd0 _)
      have hnn2 : 0 ≤ 16 * Real.log ((m + 1 : ℕ) : ℝ) := by positivity
      dsimp only [C] at hnn1 ⊢; linarith
    · -- Find the smallest `j < K` with `d ≤ 2 * dj j` (so `dj j ≤ d ≤ 2 * dj j`)!
      have hex : ∃ j < K, d ≤ 2 * dj j := by
        refine ⟨Nat.log 2 (m + 1) + 1, by dsimp only [K]; omega, ?_⟩
        have hpow : m + 1 < 2 ^ (Nat.log 2 (m + 1) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
        have hpow_r : ((m + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 (m + 1) + 1) := by
          exact_mod_cast hpow.le
        have hsqrt_le : √((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
          have h1 : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast (show 1 ≤ m + 1 by omega)
          calc √((m + 1 : ℕ) : ℝ) ≤ √(((m + 1 : ℕ) : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
            _ = ((m + 1 : ℕ) : ℝ) := Real.sqrt_sq hn_pos.le
        have hd₀_ge1 : 1 ≤ d₀ := by linarith
        dsimp only [dj]
        calc d ≤ ((m + 1 : ℕ) : ℝ) := hdsqrt.trans hsqrt_le
          _ ≤ (2 : ℝ) ^ (Nat.log 2 (m + 1) + 1) := hpow_r
          _ ≤ 2 * (d₀ * (2 : ℝ) ^ (Nat.log 2 (m + 1) + 1)) := by
              nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) (Nat.log 2 (m + 1) + 1)]
      let j := Nat.find hex
      obtain ⟨hjK, hd_le⟩ := Nat.find_spec hex
      have hj_pos : 0 < j := by
        by_contra h0
        have hj0 : j = 0 := by omega
        change Nat.find hex = 0 at hj0
        simp only [hj0, dj, pow_zero, mul_one] at hd_le; linarith
      have hprev : 2 * dj (j - 1) < d := by
        by_contra hge
        exact Nat.find_min hex (show j - 1 < j by omega) ⟨by omega, not_lt.mp hge⟩
      have hdj_le_d : dj j ≤ d := by
        have : 2 * dj (j - 1) = dj j := by
          dsimp only [dj]
          conv_rhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
          ring
        linarith
      have hsub : {v : Fin (m + 1) | ((hrgGraph R ω).degree v : ℝ) ≤ d} ⊆
          {v : Fin (m + 1) | ((hrgGraph R ω).degree v : ℝ) ≤ 2 * dj j} :=
        fun v hv => hv.trans hd_le
      have hdpow : (dj j) ^ (2 - 2 * α) ≤ d ^ (2 - 2 * α) :=
        Real.rpow_le_rpow (by dsimp only [dj]; positivity) hdj_le_d h2α.le
      refine (Nat.cast_le.mpr (pathwidth_le_of_induce_subset _ hsub)).trans
        ((hlevel j hjK).trans ?_)
      have hC₀_le : C₀ ≤ C := by dsimp only [C]; linarith [show 0 < C₀ by positivity]
      exact mul_le_mul hC₀_le (add_le_add_left hdpow _) (by positivity) (by positivity)
  -- Bound the probabilities of the 5 bad sets and sum to `≤ 4 / (m + 1)`!
  have hP0 : (hrgMeasure kbar α (m + 1)).real Bad₀ = 0 := by
    rw [Measure.real, hrgMeasure_eq_pi, hrgMeasure_not_forall_inDisk_eq_zero hR_pos hα_pos,
      ENNReal.toReal_zero]
  have hP1 : (hrgMeasure kbar α (m + 1)).real BadIW_mid ≤ 1 / ((m + 1 : ℕ) : ℝ) := by
    refine (hiw (R / 2) le_rfl (by linarith)).trans ?_
    refine one_div_le_one_div_of_le hn_pos ?_
    have hm1' : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast (show 1 ≤ m + 1 by omega)
    rw [sq]
    exact le_mul_of_one_le_left hn_pos.le hm1'
  have hP2 : (hrgMeasure kbar α (m + 1)).real BadCard_mid ≤ 1 / ((m + 1 : ℕ) : ℝ) := by
    convert midDisk_card_prob_le hα_lo hα_hi hκ hn8 hR8 hmid_n
  have hP3 : (hrgMeasure kbar α (m + 1)).real BadIW_grid ≤ 1 / ((m + 1 : ℕ) : ℝ) := by
    calc (hrgMeasure kbar α (m + 1)).real BadIW_grid
        ≤ ∑ j ∈ Finset.range K, (hrgMeasure kbar α (m + 1)).real {ω | ¬ GoodIW (rj j) ω} :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _ ∈ Finset.range K, (1 / ((m + 1 : ℕ) : ℝ) ^ 2) :=
          Finset.sum_le_sum fun j _ => hiw (rj j) (hrj_bounds j).1 (hrj_bounds j).2
      _ = (K : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 := by simp [div_eq_mul_inv]
      _ ≤ ((m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right (by dsimp only [K]; exact_mod_cast hK_le) (by positivity)
      _ = 1 / ((m + 1 : ℕ) : ℝ) := by field_simp [hn_pos.ne']
  have hP4 : (hrgMeasure kbar α (m + 1)).real BadDeg_grid ≤ 1 / ((m + 1 : ℕ) : ℝ) := by
    have hnb_lb : ∀ u, InDisk R u → R / 2 ≤ u.r →
        (α / ((α - 1 / 2) * Real.pi)) * Real.exp (-u.r / 2) ≤
          (hrgPointMeasure R α).real (hypBall u R ∩ {p | InDisk R p}) := by
      intro u hu hge
      have hb := (abs_le.mp (hnb u hu hge)).1
      have hm' := mul_le_mul_of_nonneg_right hdec (Real.exp_pos (-u.r / 2)).le
      have h2a : 2 * α / ((α - 1 / 2) * Real.pi) * Real.exp (-u.r / 2) -
          α / ((α - 1 / 2) * Real.pi) * Real.exp (-u.r / 2) =
          α / ((α - 1 / 2) * Real.pi) * Real.exp (-u.r / 2) := by ring
      linarith
    have heach_j : ∀ j ∈ Finset.range K,
        (hrgMeasure kbar α (m + 1)).real
          {ω | R / 2 < rj j ∧ ∃ i : Fin (m + 1), (ω i).r ≤ rj j ∧
            ((hrgGraph R ω).degree i : ℝ) ≤ 2 * dj j} ≤ 1 / ((m + 1 : ℕ) : ℝ) ^ 2 := by
      intro j _
      have hdj_ge : Real.log ((m + 1 : ℕ) : ℝ) ≤ dj j :=
        calc Real.log ((m + 1 : ℕ) : ℝ) ≤ d₀ * 1 := by linarith
          _ ≤ d₀ * (2 : ℝ) ^ j :=
            mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num)) (by linarith)
      exact lowDeg_at_radius_prob_le hα_lo hκ hn8 hR_pos hdj_ge hnb_lb
    calc (hrgMeasure kbar α (m + 1)).real BadDeg_grid
        ≤ ∑ j ∈ Finset.range K, (1 / ((m + 1 : ℕ) : ℝ) ^ 2) :=
          (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum heach_j)
      _ = (K : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 := by simp [div_eq_mul_inv]
      _ ≤ ((m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right (by dsimp only [K]; exact_mod_cast hK_le) (by positivity)
      _ = 1 / ((m + 1 : ℕ) : ℝ) := by field_simp [hn_pos.ne']
  calc (hrgMeasure kbar α (m + 1)).real _
      ≤ (hrgMeasure kbar α (m + 1)).real
          (Bad₀ ∪ (BadIW_mid ∪ (BadCard_mid ∪ (BadIW_grid ∪ BadDeg_grid)))) :=
        measureReal_mono hdet
    _ ≤ (hrgMeasure kbar α (m + 1)).real Bad₀ +
          ((hrgMeasure kbar α (m + 1)).real BadIW_mid +
            ((hrgMeasure kbar α (m + 1)).real BadCard_mid +
              ((hrgMeasure kbar α (m + 1)).real BadIW_grid +
                (hrgMeasure kbar α (m + 1)).real BadDeg_grid))) :=
        (measureReal_union_le _ _).trans (add_le_add_right
          ((measureReal_union_le _ _).trans (add_le_add_right
            ((measureReal_union_le _ _).trans (add_le_add_right
              (measureReal_union_le _ _) _)) _)) _)
    _ ≤ 0 + (1 / ((m + 1 : ℕ) : ℝ) + (1 / ((m + 1 : ℕ) : ℝ) +
          (1 / ((m + 1 : ℕ) : ℝ) + 1 / ((m + 1 : ℕ) : ℝ)))) := by
        linarith
    _ = 4 / ((m + 1 : ℕ) : ℝ) := by ring

/-- **Bounded-Degree Pathwidth Corollary (`hyperbolic_vertex_cover_arxiv.tex:843-891`)**:
for any hyperbolic random graph with `α ∈ (1/2, 1)` and `kbar > 0`, and any degree threshold
`d : ℕ → ℝ` with `0 ≤ d n ≤ √n` eventually, `pw(G_{≤ d n}) = O((d n)^{2 - 2 α} + log n)` with
high probability (`1 - O(n⁻¹)`). -/
theorem whp_pathwidth_degLeSubgraph {α kbar : ℝ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (hκ : 0 < kbar)
    (d : ℕ → ℝ) (hd : ∀ᶠ n : ℕ in atTop, 0 ≤ d n ∧ d n ≤ √(n : ℝ)) :
    ∃ C : ℝ, 0 < C ∧
      HoldsWhp kbar α fun n ω =>
        (pathwidth (@degLeSubgraph (Fin n) _ (hrgGraph (hrgRadius kbar n) ω)
          (Classical.decRel _) (d n)) : ℝ) ≤ C * ((d n) ^ (2 - 2 * α) + Real.log (n : ℝ)) := by
  obtain ⟨C, hC, C_p, hunif⟩ := whp_pathwidth_degLeSubgraph_uniform hα_lo hα_hi hκ
  refine ⟨C, hC, C_p, ?_⟩
  filter_upwards [hunif, hd, (tendsto_hrgRadius_atTop hκ).eventually_gt_atTop 0]
    with n hn hdn hR_pos
  have := isProbabilityMeasure_hrgMeasure hR_pos (by linarith : 0 < α)
  have hsub : {ω : Fin n → PolarPoint |
      ¬ (pathwidth (@degLeSubgraph (Fin n) _ (hrgGraph (hrgRadius kbar n) ω)
        (Classical.decRel _) (d n)) : ℝ) ≤ C * ((d n) ^ (2 - 2 * α) + Real.log (n : ℝ))} ⊆
      {ω | ¬ ∀ d' : ℝ, 0 ≤ d' → d' ≤ √(n : ℝ) →
        (pathwidth (@degLeSubgraph (Fin n) _ (hrgGraph (hrgRadius kbar n) ω)
          (Classical.decRel _) d') : ℝ) ≤ C * (d' ^ (2 - 2 * α) + Real.log (n : ℝ))} :=
    fun _ hnot hall => hnot (hall (d n) hdn.1 hdn.2)
  exact (measureReal_mono hsub).trans hn

end Papers.arxiv_1904_12503

end

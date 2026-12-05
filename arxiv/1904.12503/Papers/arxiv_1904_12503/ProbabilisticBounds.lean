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

public import Papers.arxiv_1904_12503.DominanceBounds

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Basic

/-!
# High-Probability Interval-Width and Pathwidth Bounds on Hyperbolic Random Graphs

This module proves the outer-band circular-arc interval-width, outer-band pathwidth, and
bounded-degree pathwidth results of Bläsius–Fischbeck–Friedrich–Katzmann (`arXiv:1904.12503`,
Section 3.2):

1. **Theorem `thm:maximum-clique-number` (`hyperbolic_vertex_cover_arxiv.tex:735-794`)**:
   `intervalWidth_outerBandSupergraph_failure_le` and `whp_intervalWidth_outerBandSupergraph`
   (with sharp `(1 + ε)` Chernoff multiplier), plus the binomial counterexample
   `counterexample_sum_bernoulli_gt_mean`.
2. **Corollary `col:pathwidth` (`hyperbolic_vertex_cover_arxiv.tex:801-806`)**:
   `whp_pathwidth_outerBand` and `whp_pathwidth_after_dominance`.
3. **Bounded-degree pathwidth Corollary (`hyperbolic_vertex_cover_arxiv.tex:843-891`)**:
   `whp_pathwidth_degLeSubgraph_uniform` and `whp_pathwidth_degLeSubgraph`.
-/

public section

namespace Papers.arxiv_1904_12503

open MeasureTheory ProbabilityTheory Filter Real
open scoped MeasureTheory ENNReal

/-! ### Section 3.2: Interval Width and Pathwidth in the Outer Band -/

/-- Rotational invariance of arc-hit probability: for any angle `ψ : ℝ`, the measure of points in
`B_O(R)` with radius `≥ r` whose arc contains `ψ` equals `μ(A_r)`. -/
private lemma hrgPointMeasure_real_vertexArc_eq {R α r : ℝ} (hR : 0 < R) (hα : 0 < α)
    (hr : 0 ≤ r) (hrR : r ≤ R) (ψ : ℝ) :
    (hrgPointMeasure R α).real {p | InDisk R p ∧ r ≤ p.r ∧ ψ ∈ vertexArc R p} =
      (hrgPointMeasure R α).real (intersectingArcsArea R r) := by
  have hg : Measurable fun x => maxAngle R x x :=
    (measurable_maxAngle_right R).comp (measurable_id.prodMk measurable_id)
  have hb : ∀ x ∈ Set.Icc r R, 0 ≤ maxAngle R x x ∧ maxAngle R x x ≤ Real.pi :=
    fun x _ => ⟨maxAngle_nonneg R x x, maxAngle_le_pi R x x⟩
  change (hrgPointMeasure R α).real
      {p | InDisk R p ∧ r ≤ p.r ∧ angularDist ψ p.φ ≤ maxAngle R p.r p.r} =
    (hrgPointMeasure R α).real
      {p | InDisk R p ∧ r ≤ p.r ∧ angularDist 0 p.φ ≤ maxAngle R p.r p.r}
  rw [hrgPointMeasure_real_radial_angle hR hα hr hrR ψ hg hb,
    hrgPointMeasure_real_radial_angle hR hα hr hrR 0 hg hb]

/-- Generic single-radius union and Chernoff tail bound on
`intervalWidth (outerBandSupergraph R r ω)`. -/
private lemma intervalWidth_outerBandSupergraph_le_two_mul_prob {α kbar r M δ : ℝ} {m : ℕ}
    (hm1 : 1 ≤ m) (hR_pos : 0 < hrgRadius kbar (m + 1)) (hα_pos : 0 < α)
    (hr_lo : 0 ≤ r) (hr_hi : r ≤ hrgRadius kbar (m + 1))
    (hM_mean : (m : ℝ) * (hrgPointMeasure (hrgRadius kbar (m + 1)) α).real
      (intersectingArcsArea (hrgRadius kbar (m + 1)) r) ≤ M)
    (hδ_pos : 0 < δ) (hδ_le1 : δ ≤ 1)
    (hchern_ge3 : 3 * Real.log ((m + 1 : ℕ) : ℝ) ≤ δ ^ 2 * M / 3) :
    (hrgMeasure kbar α (m + 1)).real
      {ω | ¬ intervalWidth (outerBandSupergraph (hrgRadius kbar (m + 1)) r ω) ≤
        2 * (Nat.floor ((1 + δ) * M) + 1)} ≤
      1 / ((m + 1 : ℕ) : ℝ) ^ 2 := by
  classical
  let R := hrgRadius kbar (m + 1)
  have hn_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  have := isProbabilityMeasure_hrgPointMeasure hR_pos hα_pos
  have := isProbabilityMeasure_hrgMeasure (kbar := kbar) (α := α) (n := m + 1) hR_pos hα_pos
  let k : ℕ := Nat.floor ((1 + δ) * M) + 1
  let Q : Set (PolarPoint × PolarPoint) :=
    {q | InDisk R q.2 ∧ r ≤ q.2.r ∧
      angularDist (q.1.φ + maxAngle R q.1.r q.1.r) q.2.φ ≤ maxAngle R q.2.r q.2.r}
  have hQ_meas : MeasurableSet Q := by
    have hθ1 : Measurable fun q : PolarPoint × PolarPoint => maxAngle R q.1.r q.1.r :=
      (measurable_maxAngle_right R).comp
        ((measurable_polarPoint_r.comp measurable_fst).prodMk
          (measurable_polarPoint_r.comp measurable_fst))
    have hθ2 : Measurable fun q : PolarPoint × PolarPoint => maxAngle R q.2.r q.2.r :=
      (measurable_maxAngle_right R).comp
        ((measurable_polarPoint_r.comp measurable_snd).prodMk
          (measurable_polarPoint_r.comp measurable_snd))
    exact ((measurableSet_inDisk R).preimage measurable_snd).inter
      ((measurableSet_Ici.preimage (measurable_polarPoint_r.comp measurable_snd)).inter
        (measurableSet_le
          (measurable_angularDist ((measurable_polarPoint_φ.comp measurable_fst).add hθ1)
            (measurable_polarPoint_φ.comp measurable_snd)) hθ2))
  let Bad₀ : Set (Fin (m + 1) → PolarPoint) := {ω | ¬ ∀ i, InDisk R (ω i)}
  let BadArc : Set (Fin (m + 1) → PolarPoint) :=
    {ω | ∃ i : Fin (m + 1),
      (1 + δ) * M ≤
        ((Finset.univ.filter fun j : Fin m => (ω i, ω (i.succAbove j)) ∈ Q).card : ℝ)}
  have hcover : {ω : Fin (m + 1) → PolarPoint |
      ¬ intervalWidth (outerBandSupergraph R r ω) ≤ 2 * k} ⊆ Bad₀ ∪ BadArc := by
    intro ω hnot
    by_cases h0 : ω ∈ Bad₀
    · exact Or.inl h0
    · right
      have hall : ∀ i, InDisk R (ω i) := not_not.mp h0
      by_contra hno
      have hno' : ∀ i : Fin (m + 1),
          ((Finset.univ.filter fun j : Fin m => (ω i, ω (i.succAbove j)) ∈ Q).card : ℝ) <
            (1 + δ) * M :=
        fun i => lt_of_not_ge fun hi => hno ⟨i, hi⟩
      apply hnot
      have hiso : outerBandSupergraph R r ω =
          angularArcGraph (fun v : {v : Fin (m + 1) // r ≤ (ω v).r} => (ω v.1).φ)
            (fun v => maxAngle R (ω v.1).r (ω v.1).r) := by
        ext u v
        simp [outerBandSupergraph_adj, circularArcSupergraph_adj, angularArcGraph_adj,
          mem_vertexArc_iff,
          Set.Nonempty, Subtype.ext_iff]
      have hhas : HasIntervalWidthLe (outerBandSupergraph R r ω) (2 * k) := by
        rw [hiso]
        refine hasIntervalWidthLe_angularArcGraph _ _ (fun v => maxAngle_nonneg _ _ _) fun ψ => ?_
        by_contra hgt
        push Not at hgt
        let S := Finset.univ.filter fun v : {v : Fin (m + 1) // r ≤ (ω v).r} =>
          angularDist ψ (ω v.1).φ ≤ maxAngle R (ω v.1).r (ω v.1).r
        have hScard : k + 1 ≤ S.card := hgt
        have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨v₀, hv₀S, hcov⟩ := exists_right_endpoint_load_ge
          (fun v : {v : Fin (m + 1) // r ≤ (ω v).r} => (ω v.1).φ)
          (fun v => maxAngle R (ω v.1).r (ω v.1).r)
          (fun v => maxAngle_nonneg _ _ _) ψ hSne
          (fun v hv => (Finset.mem_filter.mp hv).2)
        let i := v₀.1
        let g : {v : Fin (m + 1) // r ≤ (ω v).r} → Fin m := fun v =>
          if h : v.1 ≠ i then (Fin.exists_succAbove_eq h).choose else ⟨0, by omega⟩
        have hcard_le : (S.erase v₀).card ≤
            (Finset.univ.filter fun j : Fin m => (ω i, ω (i.succAbove j)) ∈ Q).card := by
          refine Finset.card_le_card_of_injOn g ?_ ?_
          · intro v hv
            have hne : v.1 ≠ i := fun heq => (Finset.mem_erase.mp hv).1 (Subtype.ext heq)
            simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and]
            have hg : g v = (Fin.exists_succAbove_eq hne).choose := dite_eq_left hne
            rw [hg, (Fin.exists_succAbove_eq hne).choose_spec]
            exact ⟨hall v.1, v.2, hcov v (Finset.mem_of_mem_erase hv)⟩
          · intro v₁ hv₁ v₂ hv₂ heq
            have hne₁ : v₁.1 ≠ i := fun h => (Finset.mem_erase.mp hv₁).1 (Subtype.ext h)
            have hne₂ : v₂.1 ≠ i := fun h => (Finset.mem_erase.mp hv₂).1 (Subtype.ext h)
            have hg1 : g v₁ = (Fin.exists_succAbove_eq hne₁).choose := dite_eq_left hne₁
            have hg2 : g v₂ = (Fin.exists_succAbove_eq hne₂).choose := dite_eq_left hne₂
            rw [hg1, hg2] at heq
            have h1 := (Fin.exists_succAbove_eq hne₁).choose_spec
            have h2 := (Fin.exists_succAbove_eq hne₂).choose_spec
            exact Subtype.ext (by rw [← h1, ← h2, heq])
        have herase : k ≤ (S.erase v₀).card := by
          rw [Finset.card_erase_of_mem hv₀S]; omega
        have hk_gt : (1 + δ) * M < (k : ℝ) := by
          dsimp only [k]; push_cast; exact Nat.lt_floor_add_one _
        have hcnt : (k : ℝ) ≤
            ((Finset.univ.filter fun j : Fin m => (ω i, ω (i.succAbove j)) ∈ Q).card : ℝ) := by
          exact_mod_cast herase.trans hcard_le
        linarith [hno' i]
      exact Nat.sInf_le hhas
  have h0_zero : (hrgMeasure kbar α (m + 1)).real Bad₀ = 0 := by
    rw [Measure.real, hrgMeasure_eq_pi, hrgMeasure_not_forall_inDisk_eq_zero hR_pos hα_pos,
      ENNReal.toReal_zero]
  refine (measureReal_mono hcover).trans ((measureReal_union_le _ _).trans ?_)
  rw [h0_zero, zero_add]
  refine (measureReal_exists_fin_le (P := hrgMeasure kbar α (m + 1))
    (b := 1 / ((m + 1 : ℕ) : ℝ) ^ 3) fun i => ?_).trans_eq (by field_simp [hn_pos.ne'])
  let F_arc : PolarPoint → (Fin m → PolarPoint) → Prop := fun u ω' =>
    (1 + δ) * M ≤ ((Finset.univ.filter fun j : Fin m => (u, ω' j) ∈ Q).card : ℝ)
  have hF_meas : MeasurableSet {z : PolarPoint × (Fin m → PolarPoint) | F_arc z.1 z.2} :=
    measurableSet_le measurable_const (measurable_pair_count hQ_meas)
  refine measureReal_pi_cond_one_le (F := F_arc) hR_pos hα_pos i hF_meas
    (by positivity) fun u _ => ?_
  dsimp only [F_arc]
  let Au : Set PolarPoint :=
    {p | InDisk R p ∧ r ≤ p.r ∧ u.φ + maxAngle R u.r u.r ∈ vertexArc R p}
  have hAu_meas : MeasurableSet Au := hQ_meas.preimage (measurable_const.prodMk measurable_id)
  have hAu_mean : (m : ℝ) * (hrgPointMeasure R α).real Au ≤ M := by
    rwa [hrgPointMeasure_real_vertexArc_eq hR_pos hα_pos hr_lo hr_hi]
  refine (measureReal_pi_card_ge_one_add_le_exp m hAu_meas hAu_mean hδ_pos.le hδ_le1).trans ?_
  have hpow : 1 / ((m + 1 : ℕ) : ℝ) ^ 3 = Real.exp (-3 * Real.log ((m + 1 : ℕ) : ℝ)) := by
    rw [one_div, show (((m + 1 : ℕ) : ℝ) ^ 3)⁻¹ = ((m + 1 : ℕ) : ℝ) ^ (-(3 : ℝ)) by
      rw [Real.rpow_neg hn_pos.le]; norm_cast, Real.rpow_def_of_pos hn_pos, mul_comm]
  rw [hpow]
  exact Real.exp_le_exp.mpr (by linarith)

/-- Single-radius interval-width upper tail with `O(n⁻²)` failure probability
(uniform in `r ∈ [R/2, R]`). -/
theorem intervalWidth_outerBandSupergraph_failure_le {α kbar ε : ℝ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (hκ : 0 < kbar) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      let R := hrgRadius kbar n
      let r_cut := R - (1 / (1 - α)) * Real.log (Real.log ((n : ℝ) ^ c))
      ∀ r : ℝ, R / 2 ≤ r → r ≤ R →
        (hrgMeasure kbar α n).real {ω |
          ¬ (if r_cut ≤ r then
              (intervalWidth (outerBandSupergraph R r ω) : ℝ) ≤ C * Real.log (n : ℝ)
            else
              (intervalWidth (outerBandSupergraph R r ω) : ℝ) ≤
                (1 + ε) * (4 * α / ((1 - α) * Real.pi)) * (n : ℝ) *
                  Real.exp (-((α - 1 / 2) * R) - (1 - α) * r) *
                  (1 - Real.exp (-(1 - α) * (R - r)) + 2 * Real.exp (-(2 * r - R)) +
                    12 * Real.exp (-α * R)))} ≤
          1 / (n : ℝ) ^ 2 := by
  classical
  have hα_pos : 0 < α := by linarith
  have h1α : 0 < 1 - α := by linarith
  obtain ⟨δ, hδ_def⟩ : ∃ δ, δ = min (ε / 2) 1 := ⟨_, rfl⟩
  have hδ_pos : 0 < δ := by rw [hδ_def]; positivity
  have hδ_le1 : δ ≤ 1 := hδ_def ▸ min_le_right _ _
  have hδ_le_half : δ ≤ ε / 2 := hδ_def ▸ min_le_left _ _
  obtain ⟨c, hc_def⟩ : ∃ c, c = 72 * (1 - α) / (α * kbar * δ ^ 2) + 1 := ⟨_, rfl⟩
  have hc_pos : 0 < c := by rw [hc_def]; positivity
  have hc_ge : 72 * (1 - α) / (α * kbar * δ ^ 2) ≤ c := by rw [hc_def]; linarith
  obtain ⟨C, hC_def⟩ : ∃ C, C = 24 * (α * kbar * c / (4 * (1 - α))) + 8 := ⟨_, rfl⟩
  have hC_pos : 0 < C := by rw [hC_def]; positivity
  refine ⟨c, hc_pos, C, hC_pos, ?_⟩
  have hR_tend := tendsto_hrgRadius_atTop hκ
  have hlog_tend : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  -- Eventual bounds on `r_cut` and `log n`:
  have hrcut_ge : ∀ᶠ n : ℕ in atTop,
      hrgRadius kbar n / 2 ≤
        hrgRadius kbar n - (1 / (1 - α)) * Real.log (c * Real.log (n : ℝ)) := by
    have hlim := (isLittleO_log_rpow_atTop (show 0 < 1 - α by linarith)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
    let K : ℝ := (8 / (Real.pi * kbar)) ^ (1 - α) / c
    filter_upwards [hlim.eventually (gt_mem_nhds (show 0 < K by positivity)),
      (Tendsto.const_mul_atTop hc_pos hlog_tend).eventually_gt_atTop 1,
      eventually_ge_atTop 2] with n hlt hgt1 hn2
    have hn_pos : (0 : ℝ) < n := by positivity
    dsimp only [Function.comp_apply] at hlt
    rw [div_lt_iff₀ (Real.rpow_pos_of_pos hn_pos _)] at hlt
    have h1 : c * Real.log (n : ℝ) ≤ (8 * (n : ℝ) / (Real.pi * kbar)) ^ (1 - α) := by
      have hm := mul_lt_mul_of_pos_left hlt hc_pos
      have hc2 : c * (K * (n : ℝ) ^ (1 - α)) =
        (8 / (Real.pi * kbar)) ^ (1 - α) * (n : ℝ) ^ (1 - α) := by
        dsimp only [K]; field_simp [hc_pos.ne']
      rw [hc2, ← Real.mul_rpow (by positivity) hn_pos.le,
        show 8 / (Real.pi * kbar) * (n : ℝ) = 8 * (n : ℝ) / (Real.pi * kbar) by ring] at hm
      exact hm.le
    have hlg := Real.log_le_log (by linarith) h1
    rw [Real.log_rpow (by positivity)] at hlg
    have hdiv : (1 / (1 - α)) * Real.log (c * Real.log (n : ℝ)) ≤
        Real.log (8 * (n : ℝ) / (Real.pi * kbar)) := by
      rw [one_div, inv_mul_le_iff₀ h1α]; linarith
    rw [hrgRadius_eq_two_mul_log]; linarith
  filter_upwards [eventually_ge_atTop 2, hR_tend.eventually_ge_atTop 8, hrcut_ge,
    (Tendsto.const_mul_atTop hc_pos hlog_tend).eventually_ge_atTop (max 3 (Real.exp 1)),
    hlog_tend.eventually_ge_atTop (max 1 (16 * (1 - α) / (α * kbar * c * δ)))]
    with n hn2 hR8 hrc_ge hclog_ge hlog_ge
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  intro R r_cut r hr_lo hr_hi
  have hR_pos : 0 < R := by linarith
  have hn_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  have hlog_pos : 0 < Real.log ((m + 1 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < m + 1 by omega))
  have hlog_pow : Real.log (((m + 1 : ℕ) : ℝ) ^ c) = c * Real.log ((m + 1 : ℕ) : ℝ) :=
    Real.log_rpow hn_pos c
  have hclog3 : 3 ≤ c * Real.log ((m + 1 : ℕ) : ℝ) := (le_max_left _ _).trans hclog_ge
  have hrc_lo : R / 2 ≤ r_cut := by dsimp only [r_cut]; rwa [hlog_pow]
  have hrc_hi : r_cut ≤ R := by
    dsimp only [r_cut]
    have : 0 ≤ Real.log (Real.log (((m + 1 : ℕ) : ℝ) ^ c)) :=
      Real.log_nonneg (by rw [hlog_pow]; linarith)
    have : 0 ≤ (1 / (1 - α)) * Real.log (Real.log (((m + 1 : ℕ) : ℝ) ^ c)) := by positivity
    linarith
  have he_aR_le : Real.exp (-α * R) ≤ 1 / 4 := by
    have : Real.exp (-α * R) ≤ Real.exp (-4) := Real.exp_le_exp.mpr (by nlinarith)
    rw [Real.exp_neg] at this
    exact this.trans (by
      rw [inv_le_comm₀ (Real.exp_pos 4) (by norm_num)]
      norm_num; linarith [Real.add_one_le_exp (4 : ℝ)])
  have hinv_den : 1 / (1 - Real.exp (-α * R)) ^ 2 ≤ 1 + 4 * Real.exp (-α * R) := by
    have hpos : 0 < (1 - Real.exp (-α * R)) ^ 2 := sq_pos_of_pos (by linarith)
    rw [div_le_iff₀ hpos]
    nlinarith [sq_nonneg (Real.exp (-α * R)), Real.exp_pos (-α * R)]
  have := isProbabilityMeasure_hrgPointMeasure hR_pos hα_pos
  have := isProbabilityMeasure_hrgMeasure (kbar := kbar) (α := α) (n := m + 1) hR_pos hα_pos
  -- Upper bound function `M(x)` for `n * μ(A_x)`:
  let Mfn : ℝ → ℝ := fun x =>
    (2 * α / ((1 - α) * Real.pi * (1 - Real.exp (-α * R)) ^ 2)) * ((m + 1 : ℕ) : ℝ) *
      Real.exp (-((α - 1 / 2) * R) - (1 - α) * x) *
      (1 - Real.exp (-(1 - α) * (R - x)) + 2 * Real.exp (-(2 * x - R)))
  -- Key identity at `x = r_cut`: `n * exp(-((α-1/2)R) - (1-α)r_cut) = (π kbar / 8) * c * log n`!
  have hbase_rcut : (2 * α / ((1 - α) * Real.pi)) * ((m + 1 : ℕ) : ℝ) *
      Real.exp (-((α - 1 / 2) * R) - (1 - α) * r_cut) =
      (α * kbar * c / (4 * (1 - α))) * Real.log ((m + 1 : ℕ) : ℝ) := by
    have hexp : Real.exp (-((α - 1 / 2) * R) - (1 - α) * r_cut) =
        Real.exp (-R / 2) * (c * Real.log ((m + 1 : ℕ) : ℝ)) := by
      dsimp only [r_cut]
      have h1 : -((α - 1 / 2) * R) - (1 - α) * (R - 1 / (1 - α) *
          Real.log (Real.log (((m + 1 : ℕ) : ℝ) ^ c))) =
          -R / 2 + Real.log (c * Real.log ((m + 1 : ℕ) : ℝ)) := by
        rw [hlog_pow]; field_simp [h1α.ne']; ring
      rw [h1, Real.exp_add, Real.exp_log (by linarith)]
    rw [hexp, exp_neg_hrgRadius_div_two hκ (by omega)]
    field_simp [Real.pi_pos.ne', h1α.ne', hn_pos.ne']; ring
  obtain ⟨M, hM_def⟩ : ∃ M : ℝ, M = if r_cut ≤ r then Mfn r_cut else Mfn r := ⟨_, rfl⟩
  have hM_mean : (m : ℝ) * (hrgPointMeasure R α).real (intersectingArcsArea R r) ≤ M := by
    rw [hM_def]
    have hmono_r : (hrgPointMeasure R α).real (intersectingArcsArea R r) ≤
        (hrgPointMeasure R α).real (intersectingArcsArea R (min r_cut r)) :=
      measureReal_mono fun p ⟨hp, hpr, harc⟩ => ⟨hp, (min_le_right _ _).trans hpr, harc⟩
    by_cases hrc : r_cut ≤ r
    · simp only [hrc, ↓reduceIte]
      rw [min_eq_left hrc] at hmono_r
      have hexp_le := expected_intersecting_arcs_le hR_pos hα_lo hα_hi hrc_lo hrc_hi
      calc (m : ℝ) * (hrgPointMeasure R α).real (intersectingArcsArea R r)
          ≤ ((m + 1 : ℕ) : ℝ) * (hrgPointMeasure R α).real (intersectingArcsArea R r_cut) :=
            mul_le_mul (by exact_mod_cast Nat.le_succ m) hmono_r measureReal_nonneg (by positivity)
        _ ≤ Mfn r_cut := by
            have := mul_le_mul_of_nonneg_left hexp_le hn_pos.le
            dsimp only [Mfn]; linarith
    · simp only [hrc, ↓reduceIte]
      have hexp_le := expected_intersecting_arcs_le hR_pos hα_lo hα_hi hr_lo hr_hi
      calc (m : ℝ) * (hrgPointMeasure R α).real (intersectingArcsArea R r)
          ≤ ((m + 1 : ℕ) : ℝ) * (hrgPointMeasure R α).real (intersectingArcsArea R r) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ m) measureReal_nonneg
        _ ≤ Mfn r := by
            have := mul_le_mul_of_nonneg_left hexp_le hn_pos.le
            dsimp only [Mfn]; linarith
  have hM_lower : (α * kbar * c / (8 * (1 - α))) * Real.log ((m + 1 : ℕ) : ℝ) ≤ M := by
    rw [hM_def]
    have hMfn_lo : ∀ x, R / 2 ≤ x → x ≤ r_cut →
        (α * kbar * c / (8 * (1 - α))) * Real.log ((m + 1 : ℕ) : ℝ) ≤ Mfn x := by
      intro x hx_lo hx_rc
      have hden_ge1 : 1 ≤ 1 / (1 - Real.exp (-α * R)) ^ 2 := by
        have hpos : 0 < 1 - Real.exp (-α * R) := by linarith
        have hle1 : 1 - Real.exp (-α * R) ≤ 1 := by linarith [Real.exp_pos (-α * R)]
        rw [one_le_div (sq_pos_of_pos hpos), sq]
        exact (mul_le_mul hle1 hle1 hpos.le zero_le_one).trans_eq (one_mul 1)
      have hmx : (1 - α) * x ≤ (1 - α) * r_cut := mul_le_mul_of_nonneg_left hx_rc h1α.le
      have hexp_ge : Real.exp (-((α - 1 / 2) * R) - (1 - α) * r_cut) ≤
          Real.exp (-((α - 1 / 2) * R) - (1 - α) * x) :=
        Real.exp_le_exp.mpr (by linarith)
      have hbr_ge : (1 / 2 : ℝ) ≤
          1 - Real.exp (-(1 - α) * (R - x)) + 2 * Real.exp (-(2 * x - R)) := by
        have h1 : Real.exp (-(1 - α) * (R - x)) ≤ Real.exp (-(1 - α) * (R - r_cut)) := by
          refine Real.exp_le_exp.mpr ?_
          have : (1 - α) * (R - r_cut) ≤ (1 - α) * (R - x) :=
            mul_le_mul_of_nonneg_left (by linarith) h1α.le
          linarith
        have h2 : Real.exp (-(1 - α) * (R - r_cut)) = (c * Real.log ((m + 1 : ℕ) : ℝ))⁻¹ := by
          dsimp only [r_cut]
          have : -(1 - α) * (R - (R - 1 / (1 - α) * Real.log (Real.log (((m + 1 : ℕ) : ℝ) ^ c)))) =
              -Real.log (c * Real.log ((m + 1 : ℕ) : ℝ)) := by
            rw [hlog_pow]; field_simp [h1α.ne']; ring
          rw [this, Real.exp_neg, Real.exp_log (by linarith)]
        have h3 : (c * Real.log ((m + 1 : ℕ) : ℝ))⁻¹ ≤ 1 / 2 :=
          (inv_le_iff_one_le_mul₀ (by linarith)).mpr (by linarith)
        linarith [Real.exp_pos (-(2 * x - R))]
      have hfac : Mfn x = (1 / (1 - Real.exp (-α * R)) ^ 2) *
          ((2 * α / ((1 - α) * Real.pi)) * ((m + 1 : ℕ) : ℝ) *
            Real.exp (-((α - 1 / 2) * R) - (1 - α) * x)) *
          (1 - Real.exp (-(1 - α) * (R - x)) + 2 * Real.exp (-(2 * x - R))) := by
        dsimp only [Mfn]
        simp only [div_eq_mul_inv, mul_inv]
        ring
      rw [hfac]
      have hmid : (α * kbar * c / (4 * (1 - α))) * Real.log ((m + 1 : ℕ) : ℝ) ≤
          (2 * α / ((1 - α) * Real.pi)) * ((m + 1 : ℕ) : ℝ) *
            Real.exp (-((α - 1 / 2) * R) - (1 - α) * x) := by
        rw [← hbase_rcut]
        exact mul_le_mul_of_nonneg_left hexp_ge (by positivity)
      calc (α * kbar * c / (8 * (1 - α))) * Real.log ((m + 1 : ℕ) : ℝ)
          = 1 * ((α * kbar * c / (4 * (1 - α))) * Real.log ((m + 1 : ℕ) : ℝ)) * (1 / 2) := by
              rw [show (8 : ℝ) * (1 - α) = 2 * (4 * (1 - α)) by ring, div_mul_eq_div_div]; ring
        _ ≤ (1 / (1 - Real.exp (-α * R)) ^ 2) *
              ((2 * α / ((1 - α) * Real.pi)) * ((m + 1 : ℕ) : ℝ) *
                Real.exp (-((α - 1 / 2) * R) - (1 - α) * x)) *
              (1 - Real.exp (-(1 - α) * (R - x)) + 2 * Real.exp (-(2 * x - R))) :=
            mul_le_mul (mul_le_mul hden_ge1 hmid (by positivity) (by positivity))
              hbr_ge (by norm_num) (by positivity)
    by_cases hrc : r_cut ≤ r
    · simp only [hrc, ↓reduceIte]; exact hMfn_lo r_cut hrc_lo le_rfl
    · simp only [hrc, ↓reduceIte]; exact hMfn_lo r hr_lo (le_of_not_ge hrc)
  have hδM_ge2 : 2 ≤ δ * M := by
    have hlg2 := (le_max_right _ _).trans hlog_ge
    have h1 := (div_le_iff₀ (show 0 < α * kbar * c * δ by positivity)).mp hlg2
    have h2 : 2 ≤ δ * ((α * kbar * c / (8 * (1 - α))) * Real.log ((m + 1 : ℕ) : ℝ)) := by
      have : δ * ((α * kbar * c / (8 * (1 - α))) * Real.log ((m + 1 : ℕ) : ℝ)) =
          Real.log ((m + 1 : ℕ) : ℝ) * (α * kbar * c * δ) / (8 * (1 - α)) := by ring
      rw [this, le_div_iff₀ (by positivity)]; linarith
    exact h2.trans (mul_le_mul_of_nonneg_left hM_lower hδ_pos.le)
  have hchern_ge3 : 3 * Real.log ((m + 1 : ℕ) : ℝ) ≤ δ ^ 2 * M / 3 := by
    have h1 : 3 ≤ δ ^ 2 * (α * kbar * c / (8 * (1 - α))) / 3 := by
      have hm := mul_le_mul_of_nonneg_left hc_ge
        (show 0 ≤ δ ^ 2 * α * kbar / (24 * (1 - α)) by positivity)
      have hc1 : δ ^ 2 * α * kbar / (24 * (1 - α)) * (72 * (1 - α) / (α * kbar * δ ^ 2)) = 3 := by
        field_simp [h1α.ne', hα_pos.ne', hκ.ne', hδ_pos.ne']; norm_num
      have hc2 : δ ^ 2 * α * kbar / (24 * (1 - α)) * c =
          δ ^ 2 * (α * kbar * c / (8 * (1 - α))) / 3 := by
        rw [show (24 : ℝ) * (1 - α) = 3 * (8 * (1 - α)) by ring, div_mul_eq_div_div]; ring
      linarith
    calc 3 * Real.log ((m + 1 : ℕ) : ℝ)
        ≤ (δ ^ 2 * (α * kbar * c / (8 * (1 - α))) / 3) * Real.log ((m + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right h1 hlog_pos.le
      _ = δ ^ 2 * ((α * kbar * c / (8 * (1 - α))) * Real.log ((m + 1 : ℕ) : ℝ)) / 3 := by ring
      _ ≤ δ ^ 2 * M / 3 := by
          have := mul_le_mul_of_nonneg_left hM_lower (sq_nonneg δ); linarith
  -- Choose integer load cap `k = ⌊(1 + δ) * M⌋₊ + 1`!
  -- If every vertex `i` has `< (1 + δ) * M` OTHER vertices in `V_r` covering `φ(i) + θ(r(i),
  -- r(i))`,
  -- then by `exists_right_endpoint_load_ge`, EVERY angle `ψ` is covered by `≤ k` arcs in `V_r`,
  -- so by `hasIntervalWidthLe_angularArcGraph`, `iw(G_r^S) ≤ 2 * k ≤ 2 * ((1 + δ) * M + 1) ≤ 2 * (1
  -- + ε) * M`!
  let k : ℕ := Nat.floor ((1 + δ) * M) + 1
  have h2k_le : (2 * k : ℝ) ≤ 2 * (1 + ε) * M := by
    have hM_nn : 0 ≤ M := le_trans (by positivity) hM_lower
    have hfl : (Nat.floor ((1 + δ) * M) : ℝ) ≤ (1 + δ) * M := Nat.floor_le (by positivity)
    have hk_cast : (k : ℝ) = (Nat.floor ((1 + δ) * M) : ℝ) + 1 := by dsimp only [k]; push_cast; ring
    have h2δ : δ * M ≤ (ε / 2) * M := mul_le_mul_of_nonneg_right hδ_le_half hM_nn
    linarith
  -- Check `2 * (1 + ε) * M` implies the target inequality in both branches!
  have htarget_of_iw : ∀ ω : Fin (m + 1) → PolarPoint,
      intervalWidth (outerBandSupergraph R r ω) ≤ 2 * k →
      (if r_cut ≤ r then
        (intervalWidth (outerBandSupergraph R r ω) : ℝ) ≤ C * Real.log ((m + 1 : ℕ) : ℝ)
      else
        (intervalWidth (outerBandSupergraph R r ω) : ℝ) ≤
          (1 + ε) * (4 * α / ((1 - α) * Real.pi)) * ((m + 1 : ℕ) : ℝ) *
            Real.exp (-((α - 1 / 2) * R) - (1 - α) * r) *
            (1 - Real.exp (-(1 - α) * (R - r)) + 2 * Real.exp (-(2 * r - R)) +
              12 * Real.exp (-α * R))) := by
    intro ω hiw
    have hiw_r : (intervalWidth (outerBandSupergraph R r ω) : ℝ) ≤ (2 * k : ℝ) := by
      exact_mod_cast hiw
    by_cases hrc : r_cut ≤ r
    · simp only [hrc, ↓reduceIte]
      have hM_eq : M = Mfn r_cut := by simp [hM_def, hrc]
      have hfl : (Nat.floor ((1 + δ) * M) : ℝ) ≤ (1 + δ) * M :=
        Nat.floor_le (mul_nonneg (by linarith) (le_trans (by positivity) hM_lower))
      have h2k_c : (2 * k : ℝ) ≤ 4 * Mfn r_cut + 2 := by
        rw [← hM_eq]
        have hk_cast : (k : ℝ) = (Nat.floor ((1 + δ) * M) : ℝ) + 1 := by
          dsimp only [k]; push_cast; ring
        have hM_nn : 0 ≤ M := le_trans (by positivity) hM_lower
        have hm1 : (1 + δ) * M ≤ 2 * M := mul_le_mul_of_nonneg_right (by linarith) hM_nn
        linarith
      have hMrc_le : Mfn r_cut ≤
          6 * (α * kbar * c / (4 * (1 - α))) * Real.log ((m + 1 : ℕ) : ℝ) := by
        have hfac : Mfn r_cut = (1 / (1 - Real.exp (-α * R)) ^ 2) *
            ((2 * α / ((1 - α) * Real.pi)) * ((m + 1 : ℕ) : ℝ) *
              Real.exp (-((α - 1 / 2) * R) - (1 - α) * r_cut)) *
            (1 - Real.exp (-(1 - α) * (R - r_cut)) + 2 * Real.exp (-(2 * r_cut - R))) := by
          dsimp only [Mfn]; simp only [div_eq_mul_inv, mul_inv]; ring
        rw [hfac, hbase_rcut]
        have h1 : 1 / (1 - Real.exp (-α * R)) ^ 2 ≤ 2 := by linarith
        have h2 : 1 - Real.exp (-(1 - α) * (R - r_cut)) + 2 * Real.exp (-(2 * r_cut - R)) ≤ 3 := by
          have : Real.exp (-(2 * r_cut - R)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          linarith [Real.exp_pos (-(1 - α) * (R - r_cut))]
        have h2_nn : 0 ≤ 1 - Real.exp (-(1 - α) * (R - r_cut)) +
            2 * Real.exp (-(2 * r_cut - R)) := by
          have hnn : 0 ≤ (1 - α) * (R - r_cut) := mul_nonneg h1α.le (by linarith)
          have : Real.exp (-(1 - α) * (R - r_cut)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          linarith [Real.exp_pos (-(2 * r_cut - R))]
        set base := (α * kbar * c / (4 * (1 - α))) * Real.log ((m + 1 : ℕ) : ℝ)
        have hbase_nn : 0 ≤ base := by positivity
        calc (1 / (1 - Real.exp (-α * R)) ^ 2) * base *
              (1 - Real.exp (-(1 - α) * (R - r_cut)) + 2 * Real.exp (-(2 * r_cut - R)))
            ≤ (2 * base) * 3 :=
              mul_le_mul (mul_le_mul_of_nonneg_right h1 hbase_nn) h2 h2_nn (by positivity)
          _ = 6 * (α * kbar * c / (4 * (1 - α))) * Real.log ((m + 1 : ℕ) : ℝ) := by
              dsimp only [base]; ring
      have hlog1 : 1 ≤ Real.log ((m + 1 : ℕ) : ℝ) := (le_max_left _ _).trans hlog_ge
      refine hiw_r.trans (h2k_c.trans ?_)
      rw [hC_def, add_mul]
      linarith
    · simp only [hrc, ↓reduceIte]
      have hM_eq : M = Mfn r := by simp [hM_def, hrc]
      refine hiw_r.trans (h2k_le.trans ?_)
      rw [hM_eq]
      have hfac : 2 * (1 + ε) * Mfn r =
          (1 + ε) * (4 * α / ((1 - α) * Real.pi)) * ((m + 1 : ℕ) : ℝ) *
            Real.exp (-((α - 1 / 2) * R) - (1 - α) * r) *
            ((1 / (1 - Real.exp (-α * R)) ^ 2) *
              (1 - Real.exp (-(1 - α) * (R - r)) + 2 * Real.exp (-(2 * r - R)))) := by
        dsimp only [Mfn]; simp only [div_eq_mul_inv, mul_inv]; ring
      rw [hfac]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      set B := 1 - Real.exp (-(1 - α) * (R - r)) + 2 * Real.exp (-(2 * r - R))
      have hB_nn : 0 ≤ B := by
        have hnn : 0 ≤ (1 - α) * (R - r) := mul_nonneg h1α.le (by linarith)
        have : Real.exp (-(1 - α) * (R - r)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        dsimp only [B]; linarith [Real.exp_pos (-(2 * r - R))]
      have hB_le3 : B ≤ 3 := by
        have : Real.exp (-(2 * r - R)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        dsimp only [B]; linarith [Real.exp_pos (-(1 - α) * (R - r))]
      calc (1 / (1 - Real.exp (-α * R)) ^ 2) * B
          ≤ (1 + 4 * Real.exp (-α * R)) * B := mul_le_mul_of_nonneg_right hinv_den hB_nn
        _ = B + 4 * Real.exp (-α * R) * B := by ring
        _ ≤ B + 4 * Real.exp (-α * R) * 3 :=
            add_le_add_right (mul_le_mul_of_nonneg_left hB_le3 (by positivity)) _
        _ = B + 12 * Real.exp (-α * R) := by ring
  have hsub_iw : {ω : Fin (m + 1) → PolarPoint |
      ¬ (if r_cut ≤ r then
        (intervalWidth (outerBandSupergraph R r ω) : ℝ) ≤ C * Real.log ((m + 1 : ℕ) : ℝ)
      else
        (intervalWidth (outerBandSupergraph R r ω) : ℝ) ≤
          (1 + ε) * (4 * α / ((1 - α) * Real.pi)) * ((m + 1 : ℕ) : ℝ) *
            Real.exp (-((α - 1 / 2) * R) - (1 - α) * r) *
            (1 - Real.exp (-(1 - α) * (R - r)) + 2 * Real.exp (-(2 * r - R)) +
              12 * Real.exp (-α * R)))} ⊆
      {ω | ¬ intervalWidth (outerBandSupergraph R r ω) ≤ 2 * k} :=
    fun ω hnot hiw => hnot (htarget_of_iw ω hiw)
  exact (measureReal_mono hsub_iw).trans
    (intervalWidth_outerBandSupergraph_le_two_mul_prob (by omega) hR_pos hα_pos
      (by linarith) hr_hi hM_mean hδ_pos hδ_le1 hchern_ge3)

/-- **Theorem `thm:maximum-clique-number` (`hyperbolic_vertex_cover_arxiv.tex:735-794`)**:
for any hyperbolic random graph with `α ∈ (1/2, 1)` and `kbar > 0`, and every `ε > 0`
(the multiplicative Chernoff slack), there exist constants `c > 0` and `C > 0` such that for any
radius sequence `r : ℕ → ℝ` with `R / 2 ≤ r n ≤ R` eventually, with high probability (`1 - O(n⁻¹)`):
* if `r n ≥ R - (1 / (1 - α)) log log (n^c)`, then `iw(G_{r n}^S) ≤ C log n`;
* otherwise `iw(G_{r n}^S) ≤ (1 + ε) * (4 α / ((1 - α) π)) * n * e^{-(α - 1/2) R - (1 - α) r} *
    (1 - e^{-(1 - α)(R - r)} + 2 e^{-(2 r - R)} + 12 e^{-α R})`. -/
theorem whp_intervalWidth_outerBandSupergraph {α kbar ε : ℝ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (hκ : 0 < kbar) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
      ∀ r : ℕ → ℝ,
        (∀ᶠ n : ℕ in atTop, hrgRadius kbar n / 2 ≤ r n ∧ r n ≤ hrgRadius kbar n) →
        HoldsWhp kbar α fun n ω =>
          let R := hrgRadius kbar n
          if R - (1 / (1 - α)) * Real.log (Real.log ((n : ℝ) ^ c)) ≤ r n then
            (intervalWidth (outerBandSupergraph R (r n) ω) : ℝ) ≤ C * Real.log (n : ℝ)
          else
            (intervalWidth (outerBandSupergraph R (r n) ω) : ℝ) ≤
              (1 + ε) * (4 * α / ((1 - α) * Real.pi)) * (n : ℝ) *
                Real.exp (-((α - 1 / 2) * R) - (1 - α) * r n) *
                (1 - Real.exp (-(1 - α) * (R - r n)) + 2 * Real.exp (-(2 * r n - R)) +
                  12 * Real.exp (-α * R)) := by
  obtain ⟨c, hc, C, hC, hev⟩ :=
    intervalWidth_outerBandSupergraph_failure_le hα_lo hα_hi hκ hε
  refine ⟨c, hc, C, hC, fun r hr => ⟨1, ?_⟩⟩
  filter_upwards [hev, hr, eventually_ge_atTop 1] with n hn hrn hn1
  have h1 : 1 / (n : ℝ) ^ 2 ≤ 1 / (n : ℝ) := by
    have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  exact (hn (r n) hrn.1 hrn.2).trans h1

/-- **Counterexample to dropping the multiplicative Chernoff factor**
(`hyperbolic_vertex_cover_arxiv.tex:790`):
for every `m : ℕ`, the sum of `2 m + 1` i.i.d. fair Bernoulli random variables strictly exceeds its
expectation `(2 m + 1) / 2` with exact probability `1 / 2` (so an i.i.d. indicator sum cannot be
bounded above by its bare expectation with high probability). -/
theorem counterexample_sum_bernoulli_gt_mean (m : ℕ) :
    let μ : Measure Bool :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
    let P : Measure (Fin (2 * m + 1) → Bool) := Measure.pi fun _ => μ
    let X : Fin (2 * m + 1) → (Fin (2 * m + 1) → Bool) → ℝ :=
      fun i ω => if ω i then 1 else 0
    IsProbabilityMeasure P ∧ iIndepFun X P ∧
      (∑ i : Fin (2 * m + 1), ∫ ω, X i ω ∂P = (2 * (m : ℝ) + 1) / 2) ∧
      P.real {ω | (2 * (m : ℝ) + 1) / 2 < ∑ i : Fin (2 * m + 1), X i ω} = 1 / 2 := by
  intro μ P X
  have hhalf : (1 / 2 : ℝ≥0∞) + 1 / 2 = 1 := ENNReal.add_halves 1
  have hμ_prob : IsProbabilityMeasure μ := by
    constructor
    simp [μ, ENNReal.inv_two_add_inv_two]
  have hP_prob : IsProbabilityMeasure P := by dsimp only [P]; infer_instance
  have hindep : iIndepFun X P := by
    dsimp only [X, P]
    have hf : ∀ _ : Fin (2 * m + 1), AEMeasurable (fun b : Bool => if b then (1 : ℝ) else 0) μ :=
      fun _ => (measurable_of_finite _).aemeasurable
    exact ProbabilityTheory.iIndepFun_pi hf
  have hmean : ∑ i : Fin (2 * m + 1), ∫ ω, X i ω ∂P = (2 * (m : ℝ) + 1) / 2 := by
    have heach : ∀ i : Fin (2 * m + 1), ∫ ω, X i ω ∂P = 1 / 2 := by
      intro i
      have hmp := measurePreserving_eval (fun _ : Fin (2 * m + 1) => μ) i
      have hpre : X i = (Function.eval i ⁻¹' ({true} : Set Bool)).indicator fun _ => (1 : ℝ) := by
        ext ω; dsimp only [X]
        by_cases h : ω i = true
        · rw [ite_eq_left h, Set.indicator_of_mem (by simp [h])]
        · rw [ite_eq_right h, Set.indicator_of_notMem (by simp [h])]
      have hts : MeasurableSet ({true} : Set Bool) := measurableSet_singleton true
      rw [hpre, integral_indicator_const _ (hts.preimage (measurable_pi_apply i)),
        smul_eq_mul, mul_one, Measure.real, hmp.measure_preimage hts.nullMeasurableSet]
      simp [μ]
    simp only [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    ring
  let flip : (Fin (2 * m + 1) → Bool) ≃ᵐ (Fin (2 * m + 1) → Bool) :=
    { toFun := fun ω i => !(ω i)
      invFun := fun ω i => !(ω i)
      left_inv := fun ω => by ext i; simp
      right_inv := fun ω => by ext i; simp
      measurable_toFun := Measurable.of_eval fun i =>
        (measurable_of_finite Bool.not).comp (measurable_pi_apply i)
      measurable_invFun := Measurable.of_eval fun i =>
        (measurable_of_finite Bool.not).comp (measurable_pi_apply i) }
  have hμ_not : Measure.map Bool.not μ = μ := by
    have hm : Measurable Bool.not := measurable_of_finite Bool.not
    refine Measure.ext fun s hs => ?_
    rw [Measure.map_apply hm hs]
    simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hs, Measure.dirac_apply' _ (hs.preimage hm), Set.indicator,
      Set.mem_preimage, Bool.not_true, Bool.not_false]
    exact add_comm _ _
  have hflip_mp : MeasurePreserving flip P P := by
    refine ⟨flip.measurable, ?_⟩
    dsimp only [P]
    have hpi : (Measure.pi fun _ : Fin (2 * m + 1) => Measure.map Bool.not μ) =
        Measure.map (Pi.map fun _ => Bool.not) (Measure.pi fun _ => μ) :=
      (Measure.pi_map_pi fun _ => (measurable_of_finite Bool.not).aemeasurable).symm
    have heq_f : (flip : (Fin (2 * m + 1) → Bool) → (Fin (2 * m + 1) → Bool)) =
        Pi.map fun _ => Bool.not := rfl
    rw [heq_f, ← hpi]
    simp_rw [hμ_not]
  let E : Set (Fin (2 * m + 1) → Bool) :=
    {ω | (2 * (m : ℝ) + 1) / 2 < ∑ i : Fin (2 * m + 1), X i ω}
  have hE_compl : flip ⁻¹' E = Eᶜ := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_compl_iff, E, Set.mem_ofPred_eq, flip,
      MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
    have hsum : (∑ i : Fin (2 * m + 1), X i (fun j => !ω j)) +
        (∑ i : Fin (2 * m + 1), X i ω) = 2 * (m : ℝ) + 1 := by
      rw [← Finset.sum_add_distrib]
      have h1 : ∀ i : Fin (2 * m + 1), X i (fun j => !ω j) + X i ω = 1 := by
        intro i; dsimp only [X]; by_cases h : ω i = true <;> simp [h]
      simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, mul_one]
    have hne : ∑ i : Fin (2 * m + 1), X i ω ≠ (2 * (m : ℝ) + 1) / 2 := by
      have hnat : ∑ i : Fin (2 * m + 1), X i ω =
          (((Finset.univ.filter fun i : Fin (2 * m + 1) => ω i = true).card : ℕ) : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [X]; by_cases h : ω i = true <;> simp [h]
      rw [hnat]
      intro heq
      set k := (Finset.univ.filter fun i : Fin (2 * m + 1) => ω i = true).card
      have h2 : (2 * k : ℝ) = (2 * m + 1 : ℝ) := by linarith
      have h2n : 2 * k = 2 * m + 1 := by exact_mod_cast h2
      omega
    constructor
    · intro h hle; linarith
    · intro h
      have hlt : ∑ i : Fin (2 * m + 1), X i ω < (2 * (m : ℝ) + 1) / 2 :=
        lt_of_le_of_ne (not_lt.mp h) hne
      linarith
  have hE_meas : MeasurableSet E :=
    measurableSet_lt measurable_const
      (Finset.measurable_sum Finset.univ fun i _ =>
        (measurable_of_finite (fun b : Bool => if b then (1 : ℝ) else 0)).comp
          (measurable_pi_apply i))
  have hsame : P.real Eᶜ = P.real E := by
    rw [← hE_compl, Measure.real, hflip_mp.measure_preimage hE_meas.nullMeasurableSet,
      ← Measure.real]
  have hcompl := probReal_compl_eq_one_sub (μ := P) hE_meas
  exact ⟨hP_prob, hindep, hmean, by linarith⟩

/-- **Corollary `col:pathwidth` (`hyperbolic_vertex_cover_arxiv.tex:801-806`)**:
for any hyperbolic random graph with `α ∈ (1/2, 1)` and `kbar > 0`, and any constant `c > 0`,
removing all vertices of radius less than `ρ = R - 2 log log (n^c)` leaves an outer-band subgraph
`G_ρ` of pathwidth `O(log n)` with high probability (`1 - O(n⁻¹)`). -/
theorem whp_pathwidth_outerBand {α kbar c : ℝ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (hκ : 0 < kbar) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧
      HoldsWhp kbar α fun n ω =>
        (pathwidth (outerBandGraph (hrgRadius kbar n) (innerDiskCutoff kbar c n) ω) : ℝ) ≤
          C * Real.log (n : ℝ) := by
  obtain ⟨c₀, hc₀, C, hC, hev⟩ :=
    intervalWidth_outerBandSupergraph_failure_le hα_lo hα_hi hκ zero_lt_one
  refine ⟨C, hC, 1, ?_⟩
  have h1α : 0 < 1 - α := by linarith
  have h2_lt : 2 < 1 / (1 - α) := by rw [lt_div_iff₀ h1α]; linarith
  have hcut := eventually_innerDiskCutoff_bounds hα_lo hα_hi hκ hc
  have hlog_tend : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll_tend : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_tend
  -- Since `2 < 1 / (1 - α)`, `2 * log(c * log n) ≤ (1 / (1 - α)) * log(c₀ * log n)` eventually!
  have hcmp : ∀ᶠ n : ℕ in atTop,
      2 * Real.log (c * Real.log (n : ℝ)) ≤ (1 / (1 - α)) * Real.log (c₀ * Real.log (n : ℝ)) := by
    let gap : ℝ := 1 / (1 - α) - 2
    have hgap : 0 < gap := by dsimp only [gap]; linarith
    filter_upwards [hlog_tend.eventually_gt_atTop (max (1 / c) (1 / c₀)),
      hll_tend.eventually_ge_atTop ((2 * |Real.log c| + (1 / (1 - α)) * |Real.log c₀|) / gap)]
      with n hlg hll
    have hlog_pos : 0 < Real.log (n : ℝ) :=
      lt_trans (by positivity) ((le_max_left _ _).trans_lt hlg)
    rw [Real.log_mul hc.ne' hlog_pos.ne', Real.log_mul hc₀.ne' hlog_pos.ne']
    have h1 : Real.log c ≤ |Real.log c| := le_abs_self _
    have h2 : -|Real.log c₀| ≤ Real.log c₀ := neg_abs_le _
    have h3 := (div_le_iff₀ hgap).mp hll
    have h4 : -(1 / (1 - α)) * |Real.log c₀| ≤ (1 / (1 - α)) * Real.log c₀ := by
      have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 / (1 - α) by positivity); linarith
    dsimp only [gap] at h3
    linarith
  filter_upwards [hev, hcut, hcmp] with n hn hc_bd hle_cut
  obtain ⟨hn2, hR8, _, hρ_lo, hρ_r₁, hr₁_R, _, _⟩ := hc_bd
  let R := hrgRadius kbar n
  let ρ := innerDiskCutoff kbar c n
  have hR_pos : 0 < R := by linarith
  have := isProbabilityMeasure_hrgPointMeasure hR_pos (by linarith : 0 < α)
  have := isProbabilityMeasure_hrgMeasure (kbar := kbar) (α := α) (n := n) hR_pos (by linarith)
  have hn_pos : (0 : ℝ) < n := by positivity
  have hrc_le_ρ : R - (1 / (1 - α)) * Real.log (Real.log ((n : ℝ) ^ c₀)) ≤ ρ := by
    simp only [ρ, innerDiskCutoff_eq_sub, R]
    rw [Real.log_rpow hn_pos c, Real.log_rpow hn_pos c₀]
    linarith
  have hprob : (hrgMeasure kbar α n).real
      {ω | ¬ (intervalWidth (outerBandSupergraph R ρ ω) : ℝ) ≤ C * Real.log (n : ℝ)} ≤
      1 / (n : ℝ) ^ 2 := by
    have hraw := hn ρ hρ_lo (hρ_r₁.trans hr₁_R)
    have hset_eq : {ω : Fin n → PolarPoint |
        ¬ (intervalWidth (outerBandSupergraph R ρ ω) : ℝ) ≤ C * Real.log (n : ℝ)} =
        {ω | ¬ (if hrgRadius kbar n - 1 / (1 - α) * Real.log (Real.log ((n : ℝ) ^ c₀)) ≤ ρ then
          (intervalWidth (outerBandSupergraph R ρ ω) : ℝ) ≤ C * Real.log (n : ℝ)
        else
          (intervalWidth (outerBandSupergraph R ρ ω) : ℝ) ≤
            (1 + 1) * (4 * α / ((1 - α) * Real.pi)) * (n : ℝ) *
              Real.exp (-((α - 1 / 2) * R) - (1 - α) * ρ) *
              (1 - Real.exp (-(1 - α) * (R - ρ)) + 2 * Real.exp (-(2 * ρ - R)) +
                12 * Real.exp (-α * R)))} := by
      ext ω; simp only [Set.mem_ofPred_eq]; dsimp only [R] at hrc_le_ρ
      rw [ite_eq_left hrc_le_ρ]
    rw [hset_eq]; exact hraw
  let Bad₀ : Set (Fin n → PolarPoint) := {ω | ¬ ∀ i, InDisk R (ω i)}
  have h0_zero : (hrgMeasure kbar α n).real Bad₀ = 0 := by
    rw [Measure.real, hrgMeasure_eq_pi, hrgMeasure_not_forall_inDisk_eq_zero hR_pos (by linarith),
      ENNReal.toReal_zero]
  have hsub : {ω : Fin n → PolarPoint |
      ¬ (pathwidth (outerBandGraph R ρ ω) : ℝ) ≤ C * Real.log (n : ℝ)} ⊆
      Bad₀ ∪ {ω | ¬ (intervalWidth (outerBandSupergraph R ρ ω) : ℝ) ≤ C * Real.log (n : ℝ)} := by
    intro ω hnot
    by_cases h0 : ω ∈ Bad₀
    · exact Or.inl h0
    · right
      intro hiw
      apply hnot
      have hall : ∀ i, InDisk R (ω i) := not_not.mp h0
      have hsup := outerBandGraph_le_outerBandSupergraph (r := ρ) hR_pos hall
      have hpw_le : pathwidth (outerBandGraph R ρ ω) ≤
          intervalWidth (outerBandSupergraph R ρ ω) :=
        (pathwidth_mono hsup).trans
          ((pathwidth_le_intervalWidth_sub_one _).trans (Nat.sub_le _ _))
      exact (Nat.cast_le.mpr hpw_le).trans hiw
  have hsq : 1 / (n : ℝ) ^ 2 ≤ 1 / (n : ℝ) :=
    one_div_le_one_div_of_le hn_pos (by
      have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      nlinarith)
  exact (measureReal_mono hsub).trans
    ((measureReal_union_le _ _).trans (by rw [h0_zero, zero_add]; exact hprob.trans hsq))

/-- Helper: pathwidth is monotone with respect to inclusion of induced vertex subsets. -/
lemma pathwidth_le_of_induce_subset {V : Type*} [Finite V] (G : SimpleGraph V)
    {S T : Set V} (hST : S ⊆ T) :
    pathwidth (G.induce S) ≤ pathwidth (G.induce T) := by
  have : Finite T := inferInstance
  let U : Set T := {y : T | y.1 ∈ S}
  let e : G.induce S ≃g (G.induce T).induce U :=
    { toFun := fun x => ⟨⟨x.1, hST x.2⟩, x.2⟩
      invFun := fun y => ⟨y.1.1, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  have heq : pathwidth (G.induce S) = pathwidth ((G.induce T).induce U) := by
    rw [pathwidth_eq_sInf]
    congr 1; ext k
    constructor
    · rintro ⟨m, X, hpd, hfin⟩
      refine ⟨m, fun i => e '' X i, ⟨hpd.1, ?_, ?_, ?_⟩, fun i =>
        ⟨(hfin i).1.image e, (Set.ncard_image_of_injective _ e.injective).trans_le (hfin i).2⟩⟩
      · ext y; simp only [Set.mem_iUnion, Set.mem_image, Set.mem_univ, iff_true]
        have hmem : e.symm y ∈ ⋃ i, X i := by rw [hpd.2.1]; trivial
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hmem
        exact ⟨i, e.symm y, hi, e.apply_symm_apply y⟩
      · intro u v huv
        obtain ⟨i, hu, hv⟩ := hpd.2.2.1 (e.symm.map_rel_iff.mpr huv)
        exact ⟨i, ⟨_, hu, e.apply_symm_apply u⟩, ⟨_, hv, e.apply_symm_apply v⟩⟩
      · rintro i j l hij hjl _ ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, heq'⟩⟩
        cases e.injective heq'
        exact ⟨x₁, hpd.2.2.2 hij hjl ⟨hx₁, hx₂⟩, rfl⟩
    · rintro ⟨m, X, hpd, hfin⟩
      refine ⟨m, fun i => e.symm '' X i, ⟨hpd.1, ?_, ?_, ?_⟩, fun i =>
        ⟨(hfin i).1.image e.symm,
          (Set.ncard_image_of_injective _ e.symm.injective).trans_le (hfin i).2⟩⟩
      · ext x; simp only [Set.mem_iUnion, Set.mem_image, Set.mem_univ, iff_true]
        have hmem : e x ∈ ⋃ i, X i := by rw [hpd.2.1]; trivial
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hmem
        exact ⟨i, e x, hi, e.symm_apply_apply x⟩
      · intro u v huv
        obtain ⟨i, hu, hv⟩ := hpd.2.2.1 (e.map_rel_iff.mpr huv)
        exact ⟨i, ⟨_, hu, e.symm_apply_apply u⟩, ⟨_, hv, e.symm_apply_apply v⟩⟩
      · rintro i j l hij hjl _ ⟨⟨y₁, hy₁, rfl⟩, ⟨y₂, hy₂, heq'⟩⟩
        cases e.symm.injective heq'
        exact ⟨y₁, hpd.2.2.2 hij hjl ⟨hy₁, hy₂⟩, rfl⟩
  exact heq.trans_le (pathwidth_induce_le (G.induce T) U)

/-- **Combined dominance + outer-band pathwidth theorem (Section 3, L820–829)**:
for any hyperbolic random graph with `α ∈ (1/2, 1)` and `kbar > 0`, after removing
`orderedDominantSet G`, the remaining induced subgraph has pathwidth (and hence treewidth)
`O(log n)` with probability `1 - O(n⁻¹)`. -/
theorem whp_pathwidth_after_dominance {α kbar : ℝ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (hκ : 0 < kbar) :
    ∃ C : ℝ, 0 < C ∧
      HoldsWhp kbar α fun n ω =>
        let G := hrgGraph (hrgRadius kbar n) ω
        let S := @orderedDominantSet (Fin n) _ _ G (Classical.decRel _)
        (pathwidth (G.induce ((S : Set (Fin n))ᶜ)) : ℝ) ≤ C * Real.log (n : ℝ) := by
  obtain ⟨c, hc, C₁, hdom⟩ := whp_dominance_removes_inner_disk hα_lo hα_hi hκ
  have hc_pos : 0 < c := lt_trans (by positivity) hc
  obtain ⟨C, hC, C₂, hpw⟩ := whp_pathwidth_outerBand hα_lo hα_hi hκ hc_pos
  refine ⟨C, hC, max C₁ 0 + max C₂ 0, ?_⟩
  filter_upwards [hdom, hpw, (tendsto_hrgRadius_atTop hκ).eventually_gt_atTop 0,
    eventually_ge_atTop 1] with n hd hp hR_pos hn1
  have := isProbabilityMeasure_hrgMeasure hR_pos (by linarith : 0 < α)
  have hn_pos : (0 : ℝ) < n := by positivity
  have hsub : {ω : Fin n → PolarPoint |
      ¬ (pathwidth ((hrgGraph (hrgRadius kbar n) ω).induce
          (((@orderedDominantSet (Fin n) _ _ (hrgGraph (hrgRadius kbar n) ω)
            (Classical.decRel _) : Finset (Fin n)) : Set (Fin n))ᶜ)) : ℝ) ≤
          C * Real.log (n : ℝ)} ⊆
      {ω | ¬ ∀ u : Fin n, (ω u).r ≤ innerDiskCutoff kbar c n →
          u ∈ @orderedDominantSet (Fin n) _ _ (hrgGraph (hrgRadius kbar n) ω)
            (Classical.decRel _)} ∪
      {ω | ¬ (pathwidth (outerBandGraph (hrgRadius kbar n) (innerDiskCutoff kbar c n) ω) : ℝ) ≤
          C * Real.log (n : ℝ)} := by
    intro ω hnot
    by_cases h1 : ∀ u : Fin n, (ω u).r ≤ innerDiskCutoff kbar c n →
        u ∈ @orderedDominantSet (Fin n) _ _ (hrgGraph (hrgRadius kbar n) ω) (Classical.decRel _)
    · right
      intro h2
      apply hnot
      have hpw_ind : pathwidth ((hrgGraph (hrgRadius kbar n) ω).induce
          (((@orderedDominantSet (Fin n) _ _ (hrgGraph (hrgRadius kbar n) ω)
            (Classical.decRel _) : Finset (Fin n)) : Set (Fin n))ᶜ)) ≤
          pathwidth (outerBandGraph (hrgRadius kbar n) (innerDiskCutoff kbar c n) ω) :=
        pathwidth_le_of_induce_subset (hrgGraph (hrgRadius kbar n) ω) fun v hv =>
          le_of_not_gt fun hlt => hv (h1 v hlt.le)
      exact (Nat.cast_le.mpr hpw_ind).trans h2
    · exact Or.inl h1
  calc (hrgMeasure kbar α n).real _
      ≤ _ := (measureReal_mono hsub).trans (measureReal_union_le _ _)
    _ ≤ C₁ / (n : ℝ) + C₂ / (n : ℝ) := add_le_add hd hp
    _ ≤ max C₁ 0 / (n : ℝ) + max C₂ 0 / (n : ℝ) :=
        add_le_add (div_le_div_of_nonneg_right (le_max_left _ _) hn_pos.le)
          (div_le_div_of_nonneg_right (le_max_left _ _) hn_pos.le)
    _ = (max C₁ 0 + max C₂ 0) / (n : ℝ) := by ring


end Papers.arxiv_1904_12503

end

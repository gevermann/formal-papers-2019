module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Claudio Arancibia-Ibarra, "The Basins of Attraction in a Modified May-Holling-Tanner Predator-Prey
Model with Allee Effect", arXiv:1901.01118v1 (submitted 2018-12-28, 2019),
https://arxiv.org/abs/1901.01118. Original paper copyright (c) 2019 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_1901_01118.Trapping

import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Global Asymptotic Stability of the Prey-Extinction Equilibrium

Global convergence of all trajectories initiated in the open first quadrant to the prey-extinction
equilibrium `(0, C)` when no positive interior equilibrium points exist (`arXiv:1901.01118v1`,
Subsection 3.1, Lemma 3.1 global part and Lemma 3.7).

## Main declarations

* `Papers.arxiv_1901_01118.nullclinePoly_pos_of_no_positiveEquilibrium`: strict positivity
  `d(u) > 0` for all `u > 0` across all parameter regimes lacking positive interior equilibria.
* `Papers.arxiv_1901_01118.tendsto_eqPredatorOnly_of_no_positiveEquilibrium`: every global
  forward solution `γ` initiated in `openFirstQuad` converges to `(0, C)` as `τ → +∞`.

## Source correspondence

* `MHT1_A_F_preprint.tex` (Subsection 3.1 "The nature of the equilibrium points", Lemma 3.1 and
  Lemma 3.7).
-/

public section

open Filter Set Topology

namespace Papers.arxiv_1901_01118

/-- Nullcline separation `d(u) > 0` for all `u > 0` whenever there are no positive equilibria
in the open first quadrant. -/
theorem nullclinePoly_pos_of_no_positiveEquilibrium {p : Params}
    (hno : (0 < 1 + p.M - p.Q ∧ 0 < p.M + p.C * p.Q ∧ discriminant p < 0) ∨
      (1 + p.M - p.Q ≤ 0 ∧ 0 ≤ p.M + p.C * p.Q))
    {u : ℝ} (hu : 0 < u) : 0 < nullclinePoly p u := by
  rcases hno with ⟨_, _, hΔ⟩ | ⟨hsum, hprod⟩
  · have hmin : nullclinePoly p (midRoot p) ≤ nullclinePoly p u := by
      simp only [nullclinePoly_def, midRoot_def]; nlinarith [sq_nonneg (u - (1 + p.M - p.Q) / 2)]
    rw [nullclinePoly_midRoot] at hmin
    linarith
  · simp only [nullclinePoly_def]
    have h1 : 0 < u ^ 2 := sq_pos_of_pos hu
    have h2 : 0 ≤ -(1 + p.M - p.Q) * u := mul_nonneg (by linarith) hu.le
    linarith

private theorem exists_poly_min_on_Icc {p : Params}
    (hno : (0 < 1 + p.M - p.Q ∧ 0 < p.M + p.C * p.Q ∧ discriminant p < 0) ∨
      (1 + p.M - p.Q ≤ 0 ∧ 0 ≤ p.M + p.C * p.Q))
    {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    ∃ m > 0, ∀ u ∈ Icc a 1, m ≤ nullclinePoly p u := by
  have hcont : ContinuousOn (nullclinePoly p) (Icc a 1) := by
    have hfun : nullclinePoly p = fun u ↦ u ^ 2 - (1 + p.M - p.Q) * u + (p.M + p.C * p.Q) :=
      funext (nullclinePoly_def p)
    rw [hfun]; fun_prop
  obtain ⟨u₀, hu₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨a, le_rfl, ha1⟩ hcont
  refine ⟨nullclinePoly p u₀, nullclinePoly_pos_of_no_positiveEquilibrium hno
    (ha.trans_le hu₀.1), fun u hu ↦ hmin hu⟩

private theorem above_preyNullcline_invariant {p : Params}
    (hno : (0 < 1 + p.M - p.Q ∧ 0 < p.M + p.C * p.Q ∧ discriminant p < 0) ∨
      (1 + p.M - p.Q ≤ 0 ∧ 0 ≤ p.M + p.C * p.Q))
    {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsGlobalForwardODESol (mhtField p) univ (γ 0) γ)
    {T₀ vmin : ℝ} (hT₀_nn : 0 ≤ T₀) (hT₀ : ∀ τ ≥ T₀, γ τ ∈ trappingBox p)
    (hu_pos : ∀ τ ≥ 0, 0 < (γ τ).1)
    (hvmin_pos : 0 < vmin) (hv_ge_vmin : ∀ τ ≥ 0, vmin ≤ (γ τ).2)
    {t₁ : ℝ} (ht₁ : T₀ ≤ t₁) (hlt₁ : preyNullcline p (γ t₁).1 < (γ t₁).2)
    {τ : ℝ} (hτ : t₁ ≤ τ) :
    preyNullcline p (γ τ).1 < (γ τ).2 := by
  have ht₁_nn : 0 ≤ t₁ := hT₀_nn.trans ht₁
  let R : ℝ := τ - t₁ + 1
  have hR : 0 < R := by dsimp [R]; linarith
  have hu_cont_Icc : ContinuousOn (fun s ↦ (γ s).1) (Icc t₁ (t₁ + R)) :=
    (continuous_fst.comp_continuousOn hγ.continuousOn).mono
      (fun s hs ↦ show 0 ≤ s from ht₁_nn.trans hs.1)
  obtain ⟨s₀, hs₀, humin_le⟩ := isCompact_Icc.exists_isMinOn
    ⟨t₁, le_rfl, by linarith⟩ hu_cont_Icc
  let umin : ℝ := (γ s₀).1
  have humin_pos : 0 < umin := hu_pos s₀ (ht₁_nn.trans hs₀.1)
  have humin_le1 : umin ≤ 1 := (hT₀ s₀ (ht₁.trans hs₀.1)).2.1
  obtain ⟨m, hm_pos, hm_le⟩ := exists_poly_min_on_Icc hno humin_pos humin_le1
  let cv : ℝ := (p.S * vmin / (1 + p.C)) * (m / (2 * p.Q))
  have hcv_pos : 0 < cv :=
    mul_pos (div_pos (mul_pos p.S_pos hvmin_pos) (by linarith [p.C_pos]))
      (div_pos hm_pos (by linarith [p.Q_pos]))
  let L : ℝ := 2 + |p.M| + 1
  have hL_pos : 0 < L := by dsimp [L]; linarith [abs_nonneg p.M]
  let η : ℝ := min (m / (2 * p.Q)) (cv / (2 * L))
  have hη_pos : 0 < η := lt_min (div_pos hm_pos (by linarith [p.Q_pos]))
    (div_pos hcv_pos (by linarith [hL_pos]))
  let w : ℝ → ℝ := fun r ↦ preyNullcline p (γ (t₁ + r)).1 - (γ (t₁ + r)).2
  let w' : ℝ → ℝ := fun r ↦
    ((1 + p.M - 2 * (γ (t₁ + r)).1) / p.Q) * (mhtField p (γ (t₁ + r))).1 -
      (mhtField p (γ (t₁ + r))).2
  have hw_deriv : ∀ r ∈ Ico 0 R, HasDerivWithinAt w (w' r) (Ico 0 R) r := fun r hr ↦ by
    have hshift : HasDerivWithinAt (fun s : ℝ ↦ t₁ + s) 1 (Ico 0 R) r := by
      simpa using ((hasDerivAt_id' r).const_add t₁).hasDerivWithinAt
    have hmaps : MapsTo (fun s : ℝ ↦ t₁ + s) (Ico 0 R) (Ici (0 : ℝ)) := by
      intro s hs; change 0 ≤ t₁ + s; linarith [ht₁_nn, hs.1]
    have hdγ := (hγ.hasDerivWithinAt
      (by linarith [ht₁_nn, hr.1])).scomp r hshift hmaps
    have hdu := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt r hdγ
    have hdv := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt r hdγ
    have hdg : HasDerivAt (preyNullcline p)
        ((1 + p.M - 2 * (γ (t₁ + r)).1) / p.Q) (γ (t₁ + r)).1 := by
      have h1 : HasDerivAt (fun x : ℝ ↦ (1 - x) * (x - p.M))
          ((-1) * ((γ (t₁ + r)).1 - p.M) + (1 - (γ (t₁ + r)).1) * 1) (γ (t₁ + r)).1 :=
        ((hasDerivAt_id' _).const_sub 1).mul ((hasDerivAt_id' _).sub_const p.M)
      refine (h1.div_const p.Q).congr_deriv ?_; ring
    refine ((hdg.comp_hasDerivWithinAt r hdu).sub hdv).congr_deriv ?_
    simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', one_smul, w']
  by_contra hnot
  push Not at hnot
  let S : Set ℝ := {r ∈ Icc 0 (τ - t₁) | 0 ≤ w r}
  have hw_cont : ContinuousOn w (Icc 0 (τ - t₁)) := fun r hr ↦
    (hw_deriv r ⟨hr.1, by dsimp [R]; linarith [hr.2]⟩).continuousWithinAt.mono
      (fun s hs ↦ ⟨hs.1, by dsimp [R]; linarith [hs.2]⟩)
  have hS_closed : IsClosed S :=
    hw_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  let rstar : ℝ := sInf S
  have hmem : rstar ∈ S := hS_closed.csInf_mem
    ⟨τ - t₁, ⟨sub_nonneg.mpr hτ, le_rfl⟩, by dsimp [w]; rw [add_sub_cancel]; linarith⟩
    ⟨0, fun _ hs ↦ hs.1.1⟩
  have hrstar_pos : 0 < rstar := lt_of_le_of_ne hmem.1.1 (fun h ↦ by
    have hw0 : w 0 < 0 := by dsimp [w]; rw [add_zero]; linarith
    rw [← h] at hmem; linarith [hmem.2])
  have hw_rstar : w rstar = 0 := by
    refine le_antisymm ?_ hmem.2
    have hlt_before : ∀ s ∈ Ioo 0 rstar, w s ≤ 0 := fun s hs ↦ by
      by_contra hgt
      exact (not_le_of_gt hs.2)
        (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1.le, hs.2.le.trans hmem.1.2⟩, (not_le.mp hgt).le⟩)
    have htend : Tendsto w (𝓝[<] rstar) (𝓝 (w rstar)) :=
      (hw_cont rstar hmem.1).mono_left
        (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT hrstar_pos)
          fun s hs ↦ ⟨hs.1.le, hs.2.le.trans hmem.1.2⟩))
    exact le_of_tendsto htend (mem_of_superset (Ioo_mem_nhdsLT hrstar_pos) hlt_before)
  have hneg_lt : -η < w rstar := by linarith [hw_rstar, hη_pos]
  have hnhds : ∀ᶠ s in 𝓝[Icc 0 (τ - t₁)] rstar, -η < w s :=
    (hw_cont rstar hmem.1).eventually (Ioi_mem_nhds hneg_lt)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hnhds
  obtain ⟨a, ha_pos, ha_ball⟩ := hnhds
  let a' : ℝ := max (rstar / 2) (rstar - a / 2)
  have ha'_pos : 0 < a' := lt_of_lt_of_le (half_pos hrstar_pos) (le_max_left _ _)
  have ha'_lt : a' < rstar := max_lt (half_lt_self hrstar_pos) (by linarith)
  have hwa'_neg : w a' < 0 := by
    by_contra hge
    exact (not_le_of_gt ha'_lt)
      (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨⟨ha'_pos.le, ha'_lt.le.trans hmem.1.2⟩, not_lt.mp hge⟩)
  have hanti : AntitoneOn w (Icc a' rstar) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a' rstar)
      (hw_cont.mono (Icc_subset_Icc ha'_pos.le hmem.1.2))
      (fun s hs ↦ by
        rw [interior_Icc] at hs
        exact (hw_deriv s ⟨ha'_pos.le.trans hs.1.le,
          by dsimp [R]; linarith [hs.2, hmem.1.2]⟩).mono
          (interior_subset.trans (fun x (hx : x ∈ Icc a' rstar) ↦
            ⟨ha'_pos.le.trans hx.1, by dsimp [R]; linarith [hx.2, hmem.1.2]⟩)))
      (fun s hs ↦ ?_)
    rw [interior_Icc] at hs
    have hs_Ioo : s ∈ Ioo a' rstar := hs
    have hs_le0 : w s ≤ 0 := by
      by_contra hgt
      exact (not_le_of_gt hs_Ioo.2)
        (csInf_le ⟨0, fun _ h ↦ h.1.1⟩
          ⟨⟨ha'_pos.le.trans hs_Ioo.1.le, hs_Ioo.2.le.trans hmem.1.2⟩, (not_le.mp hgt).le⟩)
    have hs_gt_neg : -η < w s := by
      refine ha_ball ?_ ⟨ha'_pos.le.trans hs_Ioo.1.le, hs_Ioo.2.le.trans hmem.1.2⟩
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_Ioo.2)]
      have : rstar - a / 2 ≤ a' := le_max_right _ _
      linarith [hs_Ioo.1]
    have hus : umin ≤ (γ (t₁ + s)).1 := humin_le ⟨by linarith [ha'_pos, hs_Ioo.1],
      by dsimp [R]; linarith [hs_Ioo.2, hmem.1.2]⟩
    have hus_le1 : (γ (t₁ + s)).1 ≤ 1 := (hT₀ (t₁ + s) (by linarith [ha'_pos, hs_Ioo.1])).2.1
    have hvs_ge : vmin ≤ (γ (t₁ + s)).2 := hv_ge_vmin (t₁ + s) (by linarith [ha'_pos, hs_Ioo.1])
    have hpoly_ge : m ≤ nullclinePoly p (γ (t₁ + s)).1 :=
      hm_le (γ (t₁ + s)).1 ⟨hus, hus_le1⟩
    have hsep := predatorNullcline_sub_preyNullcline p (γ (t₁ + s)).1
    simp only [predatorNullcline_def] at hsep
    have hnum : m / (2 * p.Q) ≤ (γ (t₁ + s)).1 - (γ (t₁ + s)).2 + p.C := by
      have h1 : m / p.Q ≤ nullclinePoly p (γ (t₁ + s)).1 / p.Q :=
        div_le_div_of_nonneg_right hpoly_ge p.Q_pos.le
      have h2 : η ≤ m / (2 * p.Q) := min_le_left _ _
      have hhalf : m / p.Q = 2 * (m / (2 * p.Q)) := by ring
      dsimp [w] at hs_gt_neg
      linarith
    have hv'_ge : cv ≤ (mhtField p (γ (t₁ + s))).2 := by
      rw [mhtField_def]; dsimp [cv]
      have hden_pos : 0 < (γ (t₁ + s)).1 + p.C := by linarith [humin_pos, p.C_pos]
      have hden_le : (γ (t₁ + s)).1 + p.C ≤ 1 + p.C := by linarith
      have hfrac : p.S * vmin / (1 + p.C) ≤
          p.S * (γ (t₁ + s)).2 / ((γ (t₁ + s)).1 + p.C) := by
        rw [div_le_div_iff₀ (by linarith [p.C_pos]) hden_pos]
        have h2 : vmin * ((γ (t₁ + s)).1 + p.C) ≤ (γ (t₁ + s)).2 * (1 + p.C) := by
          nlinarith [p.C_pos, hvmin_pos, hvs_ge, hden_le]
        calc p.S * vmin * ((γ (t₁ + s)).1 + p.C) =
            p.S * (vmin * ((γ (t₁ + s)).1 + p.C)) := by ring
          _ ≤ p.S * ((γ (t₁ + s)).2 * (1 + p.C)) := mul_le_mul_of_nonneg_left h2 p.S_pos.le
          _ = p.S * (γ (t₁ + s)).2 * (1 + p.C) := by ring
      exact mul_le_mul hfrac hnum (div_nonneg hm_pos.le (by linarith [p.Q_pos]))
        (div_nonneg (mul_nonneg p.S_pos.le (hvmin_pos.trans_le hvs_ge).le)
          (by linarith [p.C_pos]))
    have hu'_abs : |(mhtField p (γ (t₁ + s))).1| ≤ p.Q * η := by
      rw [mhtField_def]; dsimp
      have heq_w : (1 - (γ (t₁ + s)).1) * ((γ (t₁ + s)).1 - p.M) - p.Q * (γ (t₁ + s)).2 =
          p.Q * w s := by
        have hQ : p.Q ≠ 0 := p.Q_pos.ne'
        dsimp [w]; rw [preyNullcline_def]; field_simp [hQ]
      rw [heq_w, abs_mul, abs_mul, abs_of_nonneg (humin_pos.trans_le hus).le,
        abs_of_nonneg p.Q_pos.le]
      have hw_abs : |w s| ≤ η := abs_le.mpr ⟨hs_gt_neg.le, hs_le0.trans hη_pos.le⟩
      nlinarith [p.Q_pos, hus_le1, mul_nonneg p.Q_pos.le (abs_nonneg (w s))]
    have hg'_abs : |(1 + p.M - 2 * (γ (t₁ + s)).1) / p.Q| ≤ L / p.Q := by
      rw [abs_div, abs_of_nonneg p.Q_pos.le]
      refine div_le_div_of_nonneg_right ?_ p.Q_pos.le
      have h1 : |1 + p.M - 2 * (γ (t₁ + s)).1| ≤ |1 - 2 * (γ (t₁ + s)).1| + |p.M| := by
        rw [show 1 + p.M - 2 * (γ (t₁ + s)).1 = (1 - 2 * (γ (t₁ + s)).1) + p.M by ring]
        exact abs_add_le _ _
      have h2 : |1 - 2 * (γ (t₁ + s)).1| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith [humin_pos]⟩
      dsimp [L]; linarith
    have hprod_abs : |((1 + p.M - 2 * (γ (t₁ + s)).1) / p.Q) * (mhtField p (γ (t₁ + s))).1| ≤
        cv / 2 := by
      rw [abs_mul]
      have hmul1 : |(1 + p.M - 2 * (γ (t₁ + s)).1) / p.Q| * |(mhtField p (γ (t₁ + s))).1| ≤
          (L / p.Q) * (p.Q * η) :=
        mul_le_mul hg'_abs hu'_abs (abs_nonneg _) (div_nonneg hL_pos.le p.Q_pos.le)
      have hcancel : (L / p.Q) * (p.Q * η) = L * η := by field_simp [p.Q_pos.ne']
      have hmul2 : L * η ≤ cv / 2 := by
        have := (le_div_iff₀' (by linarith [hL_pos] : 0 < 2 * L)).mp
          ((min_le_right _ _ : η ≤ cv / (2 * L)))
        linarith
      linarith
    dsimp [w']
    linarith [(abs_le.mp hprod_abs).2]
  have hdec := hanti ⟨le_rfl, ha'_lt.le⟩ ⟨ha'_lt.le, le_rfl⟩ ha'_lt.le
  linarith

private theorem eventually_above_preyNullcline {p : Params}
    (hno : (0 < 1 + p.M - p.Q ∧ 0 < p.M + p.C * p.Q ∧ discriminant p < 0) ∨
      (1 + p.M - p.Q ≤ 0 ∧ 0 ≤ p.M + p.C * p.Q))
    {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsGlobalForwardODESol (mhtField p) univ (γ 0) γ)
    {T₀ vmin : ℝ} (hT₀_nn : 0 ≤ T₀) (hT₀ : ∀ τ ≥ T₀, γ τ ∈ trappingBox p)
    (hu_pos : ∀ τ ≥ 0, 0 < (γ τ).1) (hv_pos : ∀ τ ≥ 0, 0 < (γ τ).2)
    (hvmin_pos : 0 < vmin) (hv_ge_vmin : ∀ τ ≥ 0, vmin ≤ (γ τ).2) :
    ∃ T₁ ≥ T₀, ∀ τ ≥ T₁, preyNullcline p (γ τ).1 < (γ τ).2 := by
  by_cases h0 : preyNullcline p (γ T₀).1 < (γ T₀).2
  · exact ⟨T₀, le_rfl, fun τ hτ ↦ above_preyNullcline_invariant hno hγ hT₀_nn hT₀ hu_pos
      hvmin_pos hv_ge_vmin le_rfl h0 hτ⟩
  · push Not at h0
    let u₀ : ℝ := (γ T₀).1
    have hu₀_pos : 0 < u₀ := hu_pos T₀ hT₀_nn
    have hu₀_le1 : u₀ ≤ 1 := (hT₀ T₀ le_rfl).2.1
    obtain ⟨m₀, hm₀_pos, hm₀_le⟩ := exists_poly_min_on_Icc hno hu₀_pos hu₀_le1
    let c₀ : ℝ := (p.S * vmin / (1 + p.C)) * (m₀ / p.Q)
    have hc₀_pos : 0 < c₀ :=
      mul_pos (div_pos (mul_pos p.S_pos hvmin_pos) (by linarith [p.C_pos]))
        (div_pos hm₀_pos p.Q_pos)
    let gmax : ℝ := (1 + |p.M|) / p.Q + 1
    let T₁ : ℝ := T₀ + max 0 ((gmax - (γ T₀).2) / c₀) + 1
    have hT₁_ge : T₀ ≤ T₁ := by
      dsimp [T₁]; linarith [le_max_left (0 : ℝ) ((gmax - (γ T₀).2) / c₀)]
    refine ⟨T₁, hT₁_ge, fun τ hτ ↦ above_preyNullcline_invariant hno hγ hT₀_nn hT₀ hu_pos
      hvmin_pos hv_ge_vmin hT₁_ge ?_ hτ⟩
    by_contra hleT1
    push Not at hleT1
    have hbelow_all : ∀ s ∈ Icc T₀ T₁, (γ s).2 ≤ preyNullcline p (γ s).1 := by
      intro s hs
      by_contra hgt
      push Not at hgt
      exact (not_le_of_gt (above_preyNullcline_invariant hno hγ hT₀_nn hT₀ hu_pos
        hvmin_pos hv_ge_vmin hs.1 hgt hs.2)) hleT1
    have hu_ge_u₀ : ∀ s ∈ Icc T₀ T₁, u₀ ≤ (γ s).1 := by
      intro s hs
      have hmono : MonotoneOn (fun r ↦ (γ r).1) (Icc T₀ T₁) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc T₀ T₁)
          ((continuous_fst.comp_continuousOn hγ.continuousOn).mono
            (fun r (hr : r ∈ Icc T₀ T₁) ↦ show 0 ≤ r from hT₀_nn.trans hr.1))
          (fun r hr ↦ by
            rw [interior_Icc] at hr
            have h := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt r
              (hγ.hasDerivWithinAt (show 0 ≤ r from hT₀_nn.trans hr.1.le))).mono
              (fun x (hx : x ∈ Ioo T₀ T₁) ↦ show 0 ≤ x from hT₀_nn.trans hx.1.le)
            simpa [Function.comp_def] using h)
          (fun r hr ↦ ?_)
        rw [interior_Icc] at hr
        have hbel := hbelow_all r (Ioo_subset_Icc_self hr)
        rw [mhtField_def]; simp only [preyNullcline_def] at hbel
        have hqv : p.Q * (γ r).2 ≤ (1 - (γ r).1) * ((γ r).1 - p.M) := by
          have := (le_div_iff₀ p.Q_pos).mp hbel
          linarith
        exact mul_nonneg (hu_pos r (hT₀_nn.trans hr.1.le)).le (by linarith)
      exact hmono ⟨le_rfl, hT₁_ge⟩ hs hs.1
    have hv_lin : ∀ s ∈ Icc T₀ T₁,
        HasDerivWithinAt (fun r ↦ (γ r).2 - c₀ * r)
          ((mhtField p (γ s)).2 - c₀) (Icc T₀ T₁) s := fun s hs ↦ by
      have hd1 : HasDerivWithinAt (fun r ↦ (γ r).2) (mhtField p (γ s)).2 (Icc T₀ T₁) s := by
        have h := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
          (hγ.hasDerivWithinAt (show 0 ≤ s from hT₀_nn.trans hs.1))).mono
          (fun r (hr : r ∈ Icc T₀ T₁) ↦ show 0 ≤ r from hT₀_nn.trans hr.1)
        simpa [Function.comp_def] using h
      have hd2 : HasDerivWithinAt (fun r : ℝ ↦ c₀ * r) c₀ (Icc T₀ T₁) s := by
        simpa using ((hasDerivAt_id' s).const_mul c₀).hasDerivWithinAt
      exact hd1.sub hd2
    have hv_mono : MonotoneOn (fun r ↦ (γ r).2 - c₀ * r) (Icc T₀ T₁) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc T₀ T₁)
        (fun s hs ↦ (hv_lin s hs).continuousWithinAt)
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          exact (hv_lin s (Ioo_subset_Icc_self hs)).mono interior_subset)
        (fun s hs ↦ ?_)
      rw [interior_Icc] at hs
      have hs_Icc : s ∈ Icc T₀ T₁ := Ioo_subset_Icc_self hs
      have hus_ge : u₀ ≤ (γ s).1 := hu_ge_u₀ s hs_Icc
      have hus_le1 : (γ s).1 ≤ 1 := (hT₀ s hs_Icc.1).2.1
      have hpoly_ge : m₀ ≤ nullclinePoly p (γ s).1 := hm₀_le (γ s).1 ⟨hus_ge, hus_le1⟩
      have hsep := predatorNullcline_sub_preyNullcline p (γ s).1
      simp only [predatorNullcline_def] at hsep
      have hbel := hbelow_all s hs_Icc
      have hnum : m₀ / p.Q ≤ (γ s).1 - (γ s).2 + p.C := by
        have : m₀ / p.Q ≤ nullclinePoly p (γ s).1 / p.Q :=
          div_le_div_of_nonneg_right hpoly_ge p.Q_pos.le
        linarith
      rw [mhtField_def]; dsimp [c₀]
      have hden_pos : 0 < (γ s).1 + p.C := by linarith [hu₀_pos, p.C_pos]
      have hden_le : (γ s).1 + p.C ≤ 1 + p.C := by linarith
      have hvs_nn : 0 ≤ (γ s).2 := (hv_pos s (hT₀_nn.trans hs_Icc.1)).le
      have hfrac : p.S * vmin / (1 + p.C) ≤ p.S * (γ s).2 / ((γ s).1 + p.C) := by
        rw [div_le_div_iff₀ (by linarith [p.C_pos]) hden_pos]
        have h2 : vmin * ((γ s).1 + p.C) ≤ (γ s).2 * (1 + p.C) := by
          nlinarith [p.C_pos, hvmin_pos, hv_ge_vmin s (hT₀_nn.trans hs_Icc.1), hden_le]
        calc p.S * vmin * ((γ s).1 + p.C) =
            p.S * (vmin * ((γ s).1 + p.C)) := by ring
          _ ≤ p.S * ((γ s).2 * (1 + p.C)) := mul_le_mul_of_nonneg_left h2 p.S_pos.le
          _ = p.S * (γ s).2 * (1 + p.C) := by ring
      have hprod := mul_le_mul hfrac hnum (div_nonneg hm₀_pos.le p.Q_pos.le)
        (div_nonneg (mul_nonneg p.S_pos.le hvs_nn) hden_pos.le)
      linarith
    have hinc := hv_mono ⟨le_rfl, hT₁_ge⟩ ⟨hT₁_ge, le_rfl⟩ hT₁_ge
    have hsub_ge : (gmax - (γ T₀).2) / c₀ ≤ T₁ - T₀ := by
      dsimp [T₁]; linarith [le_max_right (0 : ℝ) ((gmax - (γ T₀).2) / c₀)]
    have hmul : gmax - (γ T₀).2 ≤ c₀ * (T₁ - T₀) := (div_le_iff₀' hc₀_pos).mp hsub_ge
    have hg_le_gmax : preyNullcline p (γ T₁).1 < gmax := by
      have hu1 := (hT₀ T₁ hT₁_ge).1
      have hu2 := (hT₀ T₁ hT₁_ge).2.1
      simp only [preyNullcline_def, gmax]
      have h1u : 0 ≤ 1 - (γ T₁).1 := sub_nonneg.mpr hu2
      have h1u_le : 1 - (γ T₁).1 ≤ 1 := by linarith
      have huM_le : (γ T₁).1 - p.M ≤ 1 + |p.M| := by linarith [neg_le_abs p.M]
      have hnum : (1 - (γ T₁).1) * ((γ T₁).1 - p.M) ≤ 1 + |p.M| :=
        (mul_le_mul_of_nonneg_left huM_le h1u).trans
          ((mul_le_mul_of_nonneg_right h1u_le (show 0 ≤ 1 + |p.M| by positivity)).trans_eq
            (one_mul _))
      have hdiv : (1 - (γ T₁).1) * ((γ T₁).1 - p.M) / p.Q ≤ (1 + |p.M|) / p.Q :=
        div_le_div_of_nonneg_right hnum p.Q_pos.le
      linarith
    linarith

private theorem tendsto_fst_zero_of_eventually_above {p : Params}
    (hno : (0 < 1 + p.M - p.Q ∧ 0 < p.M + p.C * p.Q ∧ discriminant p < 0) ∨
      (1 + p.M - p.Q ≤ 0 ∧ 0 ≤ p.M + p.C * p.Q))
    {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsGlobalForwardODESol (mhtField p) univ (γ 0) γ)
    {T₀ T₁ vmin : ℝ} (hT₀_nn : 0 ≤ T₀) (hT₀ : ∀ τ ≥ T₀, γ τ ∈ trappingBox p)
    (hu_pos : ∀ τ ≥ 0, 0 < (γ τ).1) (hv_pos : ∀ τ ≥ 0, 0 < (γ τ).2)
    (hvmin_pos : 0 < vmin) (hv_ge_vmin : ∀ τ ≥ 0, vmin ≤ (γ τ).2)
    (hT₁_ge : T₀ ≤ T₁) (hT₁ : ∀ τ ≥ T₁, preyNullcline p (γ τ).1 < (γ τ).2) :
    Tendsto (fun τ ↦ (γ τ).1) atTop (𝓝 0) := by
  have hu_anti : AntitoneOn (fun τ ↦ (γ τ).1) (Ici T₁) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici T₁)
      ((continuous_fst.comp_continuousOn hγ.continuousOn).mono
        (fun s hs ↦ show 0 ≤ s from (hT₀_nn.trans hT₁_ge).trans hs))
      (fun s hs ↦ by
        rw [interior_Ici] at hs
        have h := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
          (hγ.hasDerivWithinAt (show 0 ≤ s from (hT₀_nn.trans hT₁_ge).trans hs.le))).mono
          (fun r (hr : r ∈ Ioi T₁) ↦ show 0 ≤ r from (hT₀_nn.trans hT₁_ge).trans hr.le)
        simpa [Function.comp_def] using h)
      (fun s hs ↦ ?_)
    rw [interior_Ici] at hs
    have hs_ge : T₁ ≤ s := hs.le
    have hgt := hT₁ s hs_ge
    rw [mhtField_def]; simp only [preyNullcline_def] at hgt ⊢
    have hqv : (1 - (γ s).1) * ((γ s).1 - p.M) < p.Q * (γ s).2 := by
      have := (div_lt_iff₀ p.Q_pos).mp hgt
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos (hu_pos s ((hT₀_nn.trans hT₁_ge).trans hs_ge)).le
      (by linarith)
  have hu_bdd : BddBelow ((fun τ ↦ (γ τ).1) '' Ici T₁) :=
    ⟨0, by rintro _ ⟨s, hs, rfl⟩; exact (hu_pos s ((hT₀_nn.trans hT₁_ge).trans hs)).le⟩
  let uinf : ℝ := sInf ((fun τ ↦ (γ τ).1) '' Ici T₁)
  have hu_tendsto : Tendsto (fun τ ↦ (γ τ).1) atTop (𝓝 uinf) := by
    let u_shift : ℝ → ℝ := fun r ↦ (γ (T₁ + max r 0)).1
    have hu_shift_anti : Antitone u_shift := fun r₁ r₂ hr ↦
      hu_anti (by simp) (by simp) (by linarith [max_le_max_right (0 : ℝ) hr])
    have hu_range : range u_shift = (fun τ ↦ (γ τ).1) '' Ici T₁ := by
      ext x; constructor
      · rintro ⟨r, rfl⟩
        exact ⟨T₁ + max r 0, by simp, rfl⟩
      · rintro ⟨τ, hτ, rfl⟩
        refine ⟨τ - T₁, ?_⟩
        dsimp [u_shift]
        rw [max_eq_left (sub_nonneg.mpr hτ), add_sub_cancel]
    have ht_shift : Tendsto u_shift atTop (𝓝 uinf) :=
      tendsto_atTop_isGLB hu_shift_anti
        (hu_range ▸ isGLB_csInf ⟨(γ T₁).1, ⟨T₁, le_rfl, rfl⟩⟩ hu_bdd)
    have ht_comp := ht_shift.comp (tendsto_atTop_add_const_right atTop (-T₁) tendsto_id)
    refine ht_comp.congr' (Filter.eventuallyEq_of_mem (Ici_mem_atTop T₁) fun τ (hτ : T₁ ≤ τ) ↦ ?_)
    dsimp [u_shift, Function.comp_def]
    rw [max_eq_left (by linarith : 0 ≤ τ + -T₁), add_add_neg_cancel'_right]
  have huinf_nn : 0 ≤ uinf := le_csInf ⟨(γ T₁).1, ⟨T₁, le_rfl, rfl⟩⟩
    (by rintro _ ⟨s, hs, rfl⟩; exact (hu_pos s ((hT₀_nn.trans hT₁_ge).trans hs)).le)
  have huinf_le1 : uinf ≤ 1 := (csInf_le hu_bdd ⟨T₁, le_rfl, rfl⟩).trans (hT₀ T₁ hT₁_ge).2.1
  have huinf_eq_zero : uinf = 0 := by
    by_contra hne
    have huinf_pos : 0 < uinf := lt_of_le_of_ne huinf_nn (Ne.symm hne)
    have hu_ge_uinf : ∀ τ ≥ T₁, uinf ≤ (γ τ).1 := fun τ hτ ↦
      csInf_le hu_bdd ⟨τ, hτ, rfl⟩
    obtain ⟨m₁, hm₁_pos, hm₁_le⟩ := exists_poly_min_on_Icc hno huinf_pos huinf_le1
    let c₁ : ℝ := (p.S * vmin / (1 + p.C)) * (m₁ / (2 * p.Q))
    have hc₁_pos : 0 < c₁ :=
      mul_pos (div_pos (mul_pos p.S_pos hvmin_pos) (by linarith [p.C_pos]))
        (div_pos hm₁_pos (by linarith [p.Q_pos]))
    let L₁ : ℝ := 2 + |p.M| + 1
    have hL₁_pos : 0 < L₁ := by dsimp [L₁]; linarith [abs_nonneg p.M]
    let η₁ : ℝ := min (m₁ / (2 * p.Q)) (c₁ / (2 * L₁))
    have hη₁_pos : 0 < η₁ := lt_min (div_pos hm₁_pos (by linarith [p.Q_pos]))
      (div_pos hc₁_pos (by linarith [hL₁_pos]))
    have hev_margin : ∃ T₂ ≥ T₁, ∀ τ ≥ T₂, preyNullcline p (γ τ).1 + η₁ ≤ (γ τ).2 := by
      let T₂ : ℝ := T₁ + (1 + p.C) / (c₁ / 2) + 1
      have hpos_T₂ : 0 < (1 + p.C) / (c₁ / 2) := div_pos (by linarith [p.C_pos]) (half_pos hc₁_pos)
      refine ⟨T₂, by dsimp [T₂]; linarith, fun τ hτ ↦ ?_⟩
      by_contra hlt_m
      push Not at hlt_m
      let z : ℝ → ℝ := fun r ↦ preyNullcline p (γ (T₁ + r)).1 + η₁ - (γ (T₁ + r)).2
      let z' : ℝ → ℝ := fun r ↦
        ((1 + p.M - 2 * (γ (T₁ + r)).1) / p.Q) * (mhtField p (γ (T₁ + r))).1 -
          (mhtField p (γ (T₁ + r))).2
      have hz_deriv : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt z (z' r) (Ici 0) r := fun r hr ↦ by
        have hr0 : 0 ≤ r := hr
        have hshift : HasDerivWithinAt (fun s : ℝ ↦ T₁ + s) 1 (Ici (0 : ℝ)) r := by
          simpa using ((hasDerivAt_id' r).const_add T₁).hasDerivWithinAt
        have hmaps : MapsTo (fun s : ℝ ↦ T₁ + s) (Ici (0 : ℝ)) (Ici (0 : ℝ)) :=
          fun s (hs : 0 ≤ s) ↦ show 0 ≤ T₁ + s by linarith [hT₀_nn, hT₁_ge]
        have hdγ := (hγ.hasDerivWithinAt
          (show T₁ + r ∈ Ici (0 : ℝ) by change 0 ≤ T₁ + r; linarith [hT₀_nn, hT₁_ge])).scomp
            r hshift hmaps
        have hdu := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt r hdγ
        have hdv := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt r hdγ
        have hdg : HasDerivAt (preyNullcline p)
            ((1 + p.M - 2 * (γ (T₁ + r)).1) / p.Q) (γ (T₁ + r)).1 := by
          have h1 : HasDerivAt (fun x : ℝ ↦ (1 - x) * (x - p.M))
              ((-1) * ((γ (T₁ + r)).1 - p.M) + (1 - (γ (T₁ + r)).1) * 1) (γ (T₁ + r)).1 :=
            ((hasDerivAt_id' _).const_sub 1).mul ((hasDerivAt_id' _).sub_const p.M)
          refine (h1.div_const p.Q).congr_deriv ?_; ring
        refine ((hdg.comp_hasDerivWithinAt r hdu).add_const η₁ |>.sub hdv).congr_deriv ?_
        simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', one_smul, z']
      have hz_neg : ∀ r ∈ Ici (0 : ℝ), 0 ≤ z r → z' r ≤ -(c₁ / 2) := fun r hr hge ↦ by
        have hr0 : 0 ≤ r := hr
        dsimp [z] at hge
        have hus : uinf ≤ (γ (T₁ + r)).1 := hu_ge_uinf (T₁ + r) (by linarith)
        have hus_le1 : (γ (T₁ + r)).1 ≤ 1 := (hT₀ (T₁ + r) (by linarith)).2.1
        have hvs_ge : vmin ≤ (γ (T₁ + r)).2 := hv_ge_vmin (T₁ + r) (by linarith)
        have hpoly_ge : m₁ ≤ nullclinePoly p (γ (T₁ + r)).1 := hm₁_le (γ (T₁ + r)).1 ⟨hus, hus_le1⟩
        have hsep := predatorNullcline_sub_preyNullcline p (γ (T₁ + r)).1
        simp only [predatorNullcline_def] at hsep
        have hnum : m₁ / (2 * p.Q) ≤ (γ (T₁ + r)).1 - (γ (T₁ + r)).2 + p.C := by
          have h1 : m₁ / p.Q ≤ nullclinePoly p (γ (T₁ + r)).1 / p.Q :=
            div_le_div_of_nonneg_right hpoly_ge p.Q_pos.le
          have h2 : η₁ ≤ m₁ / (2 * p.Q) := min_le_left _ _
          have hhalf : m₁ / p.Q = 2 * (m₁ / (2 * p.Q)) := by ring
          linarith
        have hv'_ge : c₁ ≤ (mhtField p (γ (T₁ + r))).2 := by
          rw [mhtField_def]; dsimp [c₁]
          have hden_pos : 0 < (γ (T₁ + r)).1 + p.C := by linarith [huinf_pos, p.C_pos]
          have hden_le : (γ (T₁ + r)).1 + p.C ≤ 1 + p.C := by linarith
          have hvs_nn : 0 ≤ (γ (T₁ + r)).2 := (hv_pos (T₁ + r) (by linarith)).le
          have hfrac : p.S * vmin / (1 + p.C) ≤
              p.S * (γ (T₁ + r)).2 / ((γ (T₁ + r)).1 + p.C) := by
            rw [div_le_div_iff₀ (by linarith [p.C_pos]) hden_pos]
            have h2 : vmin * ((γ (T₁ + r)).1 + p.C) ≤ (γ (T₁ + r)).2 * (1 + p.C) := by
              nlinarith [p.C_pos, hvmin_pos, hvs_ge, hden_le]
            calc p.S * vmin * ((γ (T₁ + r)).1 + p.C) =
                p.S * (vmin * ((γ (T₁ + r)).1 + p.C)) := by ring
              _ ≤ p.S * ((γ (T₁ + r)).2 * (1 + p.C)) := mul_le_mul_of_nonneg_left h2 p.S_pos.le
              _ = p.S * (γ (T₁ + r)).2 * (1 + p.C) := by ring
          exact mul_le_mul hfrac hnum (div_nonneg hm₁_pos.le (by linarith [p.Q_pos]))
            (div_nonneg (mul_nonneg p.S_pos.le hvs_nn) hden_pos.le)
        have hgt_g := hT₁ (T₁ + r) (by linarith)
        have hu'_abs : |(mhtField p (γ (T₁ + r))).1| ≤ p.Q * η₁ := by
          rw [mhtField_def]; dsimp
          have heq_w : (1 - (γ (T₁ + r)).1) * ((γ (T₁ + r)).1 - p.M) - p.Q * (γ (T₁ + r)).2 =
              -p.Q * ((γ (T₁ + r)).2 - preyNullcline p (γ (T₁ + r)).1) := by
            have hQ : p.Q ≠ 0 := p.Q_pos.ne'
            rw [preyNullcline_def]; field_simp [hQ]; ring
          rw [heq_w, abs_mul, abs_mul, abs_neg,
            abs_of_nonneg (huinf_pos.trans_le hus).le, abs_of_nonneg p.Q_pos.le]
          have hdiff_nn : 0 ≤ (γ (T₁ + r)).2 - preyNullcline p (γ (T₁ + r)).1 := by linarith
          rw [abs_of_nonneg hdiff_nn]
          nlinarith [p.Q_pos, hus_le1, mul_nonneg p.Q_pos.le hdiff_nn]
        have hg'_abs : |(1 + p.M - 2 * (γ (T₁ + r)).1) / p.Q| ≤ L₁ / p.Q := by
          rw [abs_div, abs_of_nonneg p.Q_pos.le]
          refine div_le_div_of_nonneg_right ?_ p.Q_pos.le
          have h1 : |1 + p.M - 2 * (γ (T₁ + r)).1| ≤ |1 - 2 * (γ (T₁ + r)).1| + |p.M| := by
            rw [show 1 + p.M - 2 * (γ (T₁ + r)).1 = (1 - 2 * (γ (T₁ + r)).1) + p.M by ring]
            exact abs_add_le _ _
          have h2 : |1 - 2 * (γ (T₁ + r)).1| ≤ 2 :=
            abs_le.mpr ⟨by linarith, by linarith [huinf_pos]⟩
          dsimp [L₁]; linarith
        have hprod_abs : |((1 + p.M - 2 * (γ (T₁ + r)).1) / p.Q) * (mhtField p (γ (T₁ + r))).1| ≤
            c₁ / 2 := by
          rw [abs_mul]
          have hmul1 : |(1 + p.M - 2 * (γ (T₁ + r)).1) / p.Q| * |(mhtField p (γ (T₁ + r))).1| ≤
              (L₁ / p.Q) * (p.Q * η₁) :=
            mul_le_mul hg'_abs hu'_abs (abs_nonneg _) (div_nonneg hL₁_pos.le p.Q_pos.le)
          have hcancel : (L₁ / p.Q) * (p.Q * η₁) = L₁ * η₁ := by field_simp [p.Q_pos.ne']
          have hmul2 : L₁ * η₁ ≤ c₁ / 2 := by
            have := (le_div_iff₀' (by linarith [hL₁_pos] : 0 < 2 * L₁)).mp
              ((min_le_right _ _ : η₁ ≤ c₁ / (2 * L₁)))
            linarith
          linarith
        dsimp [z']
        linarith [(abs_le.mp hprod_abs).2]
      have hz_all_pos : ∀ r ∈ Icc 0 (τ - T₁), 0 < z r := by
        intro r hr
        by_contra hle0
        push Not at hle0
        have hz_cont : ContinuousOn z (Ici (0 : ℝ)) :=
          fun s hs ↦ (hz_deriv s hs).continuousWithinAt
        have hmaps_r : MapsTo (fun x : ℝ ↦ r + x) (Ici (0 : ℝ)) (Ici (0 : ℝ)) :=
          fun x (hx : 0 ≤ x) ↦ show 0 ≤ r + x by linarith [hr.1, hx]
        have hstay_z : ∀ s ∈ Ici (0 : ℝ), z (r + s) ≤ 0 :=
          ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici
            (hz_cont.comp (continuous_const.add continuous_id).continuousOn hmaps_r)
            (fun s (hs : 0 ≤ s) ↦ by
              have hd := hz_deriv (r + s) (show 0 ≤ r + s by linarith [hr.1, hs])
              have hshift : HasDerivWithinAt (fun x : ℝ ↦ r + x) 1 (Ici (0 : ℝ)) s := by
                simpa using ((hasDerivAt_id' s).const_add r).hasDerivWithinAt
              simpa [Function.comp_def] using (hd.scomp s hshift hmaps_r).mono
                (Ici_subset_Ici.mpr hs))
            (by simpa using hle0)
            (fun s (hs : 0 ≤ s) hgt ↦
              (hz_neg (r + s) (show 0 ≤ r + s by linarith [hr.1, hs]) hgt.le).trans
                (by linarith [hc₁_pos]))
        have hτ_eq := hstay_z (τ - T₁ - r) (show 0 ≤ τ - T₁ - r by linarith [hr.2])
        have hsum_eq : r + (τ - T₁ - r) = τ - T₁ := by ring
        rw [hsum_eq] at hτ_eq
        dsimp [z] at hτ_eq
        rw [add_sub_cancel] at hτ_eq
        linarith
      have hlin_z : ∀ r ∈ Icc 0 (τ - T₁),
          HasDerivWithinAt (fun s ↦ z s + (c₁ / 2) * s) (z' r + c₁ / 2) (Icc 0 (τ - T₁)) r := by
        intro r hr
        have hd1 : HasDerivWithinAt z (z' r) (Icc 0 (τ - T₁)) r :=
          (hz_deriv r hr.1).mono Icc_subset_Ici_self
        have hd2 : HasDerivWithinAt (fun s : ℝ ↦ (c₁ / 2) * s) (c₁ / 2) (Icc 0 (τ - T₁)) r := by
          simpa using ((hasDerivAt_id' r).const_mul (c₁ / 2)).hasDerivWithinAt
        exact hd1.add hd2
      have hanti_z : AntitoneOn (fun s ↦ z s + (c₁ / 2) * s) (Icc 0 (τ - T₁)) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 (τ - T₁))
          (fun r hr ↦ (hlin_z r hr).continuousWithinAt)
          (fun r hr ↦ by
            rw [interior_Icc] at hr
            exact (hlin_z r (Ioo_subset_Icc_self hr)).mono interior_subset)
          (fun r hr ↦ ?_)
        rw [interior_Icc] at hr
        have hr_Icc : r ∈ Icc 0 (τ - T₁) := Ioo_subset_Icc_self hr
        have hle := hz_neg r hr_Icc.1 (hz_all_pos r hr_Icc).le
        linarith
      have hdec_z := hanti_z ⟨le_rfl, by dsimp [T₂] at hτ; linarith [hpos_T₂]⟩
        ⟨by dsimp [T₂] at hτ; linarith [hpos_T₂], le_rfl⟩ (by dsimp [T₂] at hτ; linarith [hpos_T₂])
      simp only [mul_zero, add_zero] at hdec_z
      have hz0_le : z 0 ≤ 1 + p.C + η₁ := by
        dsimp [z]; rw [add_zero]
        have hbox := hT₀ T₁ hT₁_ge
        have hgt := hT₁ T₁ le_rfl
        linarith [hbox.1, hbox.2.1, hbox.2.2.1, hbox.2.2.2]
      have hz_end_pos := hz_all_pos (τ - T₁) ⟨by dsimp [T₂] at hτ; linarith [hpos_T₂], le_rfl⟩
      have hsub_ge : (1 + p.C) / (c₁ / 2) ≤ (τ - T₁) - 1 := by
        dsimp [T₂] at hτ; linarith
      have hmul_z : 1 + p.C + c₁ / 2 ≤ (c₁ / 2) * (τ - T₁) := by
        have := (div_le_iff₀' (half_pos hc₁_pos)).mp hsub_ge
        linarith
      have hη₁_le : η₁ ≤ c₁ / 2 := by
        have h1 : η₁ ≤ c₁ / (2 * L₁) := min_le_right _ _
        have h2 : 1 ≤ L₁ := by dsimp [L₁]; linarith [abs_nonneg p.M]
        have h3 := (le_div_iff₀' (by linarith [hL₁_pos] : 0 < 2 * L₁)).mp h1
        nlinarith [hc₁_pos]
      linarith
    obtain ⟨T₂, hT₂_ge, hT₂⟩ := hev_margin
    let rate_u : ℝ := p.Q * uinf * η₁
    have hrate_u : 0 < rate_u := mul_pos (mul_pos p.Q_pos huinf_pos) hη₁_pos
    let T₃ : ℝ := T₂ + 1 / rate_u + 1
    have hT₃_ge : T₂ ≤ T₃ := by
      have : 0 < 1 / rate_u := div_pos one_pos hrate_u
      dsimp [T₃]; linarith
    have hlin_u : ∀ s ∈ Icc T₂ T₃,
        HasDerivWithinAt (fun r ↦ (γ r).1 + rate_u * r)
          ((mhtField p (γ s)).1 + rate_u) (Icc T₂ T₃) s := fun s hs ↦ by
      have hd1 : HasDerivWithinAt (fun r ↦ (γ r).1) (mhtField p (γ s)).1 (Icc T₂ T₃) s := by
        have h := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
          (hγ.hasDerivWithinAt ((hT₀_nn.trans (hT₁_ge.trans hT₂_ge)).trans hs.1))).mono
          (fun r (hr : r ∈ Icc T₂ T₃) ↦
            show 0 ≤ r from (hT₀_nn.trans (hT₁_ge.trans hT₂_ge)).trans hr.1)
        simpa [Function.comp_def] using h
      have hd2 : HasDerivWithinAt (fun r : ℝ ↦ rate_u * r) rate_u (Icc T₂ T₃) s := by
        simpa using ((hasDerivAt_id' s).const_mul rate_u).hasDerivWithinAt
      exact hd1.add hd2
    have hanti_u : AntitoneOn (fun r ↦ (γ r).1 + rate_u * r) (Icc T₂ T₃) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc T₂ T₃)
        (fun s hs ↦ (hlin_u s hs).continuousWithinAt)
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          exact (hlin_u s (Ioo_subset_Icc_self hs)).mono interior_subset)
        (fun s hs ↦ ?_)
      rw [interior_Icc] at hs
      have hs_Icc : s ∈ Icc T₂ T₃ := Ioo_subset_Icc_self hs
      have hm := hT₂ s hs_Icc.1
      have hus := hu_ge_uinf s (hT₂_ge.trans hs_Icc.1)
      rw [mhtField_def]; simp only [preyNullcline_def] at hm; dsimp [rate_u]
      have hqv : (1 - (γ s).1) * ((γ s).1 - p.M) + p.Q * η₁ ≤ p.Q * (γ s).2 := by
        have hmulQ := mul_le_mul_of_nonneg_left hm p.Q_pos.le
        have hcancel : p.Q * ((1 - (γ s).1) * ((γ s).1 - p.M) / p.Q + η₁) =
            (1 - (γ s).1) * ((γ s).1 - p.M) + p.Q * η₁ := by field_simp [p.Q_pos.ne']
        linarith
      have hus_pos : 0 < (γ s).1 := hu_pos s ((hT₀_nn.trans (hT₁_ge.trans hT₂_ge)).trans hs_Icc.1)
      have hprod_le : (γ s).1 * ((1 - (γ s).1) * ((γ s).1 - p.M) - p.Q * (γ s).2) ≤
          (γ s).1 * (-(p.Q * η₁)) :=
        mul_le_mul_of_nonneg_left (by linarith) hus_pos.le
      nlinarith [p.Q_pos, hη₁_pos]
    have hdec_u := hanti_u ⟨le_rfl, hT₃_ge⟩ ⟨hT₃_ge, le_rfl⟩ hT₃_ge
    have huT₂_le1 : (γ T₂).1 ≤ 1 := (hT₀ T₂ (hT₁_ge.trans hT₂_ge)).2.1
    have huT₃_ge : uinf ≤ (γ T₃).1 := hu_ge_uinf T₃ (hT₂_ge.trans hT₃_ge)
    have hmul_u : 1 ≤ rate_u * (T₃ - T₂) := by
      have : 1 / rate_u ≤ T₃ - T₂ := by dsimp [T₃]; linarith
      exact (div_le_iff₀' hrate_u).mp this
    linarith
  rwa [huinf_eq_zero] at hu_tendsto

/-- **Lemma 3.1 (global part) & Lemma 3.7 (`\label{noeq}`)**: when there are no positive
equilibrium points in the open first quadrant, every global forward solution `γ` initiated in
`openFirstQuad` converges to the prey-extinction equilibrium `(0, C)` as `τ → +∞`. -/
theorem tendsto_eqPredatorOnly_of_no_positiveEquilibrium {p : Params}
    (hno : (0 < 1 + p.M - p.Q ∧ 0 < p.M + p.C * p.Q ∧ discriminant p < 0) ∨
      (1 + p.M - p.Q ≤ 0 ∧ 0 ≤ p.M + p.C * p.Q))
    {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsGlobalForwardODESol (mhtField p) univ (γ 0) γ)
    (hγ0 : γ 0 ∈ openFirstQuad) :
    Tendsto γ atTop (𝓝 (eqPredatorOnly p)) := by
  obtain ⟨_, T₀, hT₀_nn, hT₀⟩ := bounded_and_eventually_mem_trappingBox p hγ hγ0
  have hu_pos : ∀ τ ≥ 0, 0 < (γ τ).1 := by
    intro τ hτ
    have hcont : ContinuousOn γ (Ico 0 (τ + 1)) := hγ.continuousOn.mono Ico_subset_Ici_self
    have hu_c : ContinuousOn (fun s ↦ (γ s).1) (Ico 0 (τ + 1)) :=
      continuous_fst.comp_continuousOn hcont
    have hv_c : ContinuousOn (fun s ↦ (γ s).2) (Ico 0 (τ + 1)) :=
      continuous_snd.comp_continuousOn hcont
    exact pos_on_Ico_of_hasDerivWithinAt_mul
      (y := fun s ↦ (γ s).1)
      (g := fun s ↦ (1 - (γ s).1) * ((γ s).1 - p.M) - p.Q * (γ s).2)
      hγ0.1
      (fun s hs ↦ by
        have h : HasDerivWithinAt (⇑(ContinuousLinearMap.fst ℝ ℝ ℝ) ∘ γ)
            ((ContinuousLinearMap.fst ℝ ℝ ℝ) (mhtField p (γ s))) (Ico 0 (τ + 1)) s :=
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
            (hγ.hasDerivWithinAt hs.1)).mono Ico_subset_Ici_self
        simpa [Function.comp_def, mhtField_def] using h)
      (((continuousOn_const.sub hu_c).mul (hu_c.sub continuousOn_const)).sub
        (continuousOn_const.mul hv_c)) τ ⟨hτ, by linarith⟩
  have hv_pos : ∀ τ ≥ 0, 0 < (γ τ).2 := by
    intro τ hτ
    have hcont : ContinuousOn γ (Ico 0 (τ + 1)) := hγ.continuousOn.mono Ico_subset_Ici_self
    have hu_c : ContinuousOn (fun s ↦ (γ s).1) (Ico 0 (τ + 1)) :=
      continuous_fst.comp_continuousOn hcont
    have hv_c : ContinuousOn (fun s ↦ (γ s).2) (Ico 0 (τ + 1)) :=
      continuous_snd.comp_continuousOn hcont
    exact pos_on_Ico_of_hasDerivWithinAt_mul
      (y := fun s ↦ (γ s).2)
      (g := fun s ↦ p.S / ((γ s).1 + p.C) * ((γ s).1 - (γ s).2 + p.C))
      hγ0.2
      (fun s hs ↦ by
        have h : HasDerivWithinAt (⇑(ContinuousLinearMap.snd ℝ ℝ ℝ) ∘ γ)
            ((ContinuousLinearMap.snd ℝ ℝ ℝ) (mhtField p (γ s))) (Ico 0 (τ + 1)) s :=
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
            (hγ.hasDerivWithinAt hs.1)).mono Ico_subset_Ici_self
        have h' : HasDerivWithinAt (fun r ↦ (γ r).2) (mhtField p (γ s)).2 (Ico 0 (τ + 1)) s := by
          simpa [Function.comp_def] using h
        refine h'.congr_deriv ?_
        rw [mhtField_def]; ring)
      ((continuousOn_const.div (hu_c.add continuousOn_const)
        (fun s hs ↦ by
          dsimp
          have hus : 0 < (γ s).1 := hu_pos s hs.1
          linarith [p.C_pos])).mul
        ((hu_c.sub hv_c).add continuousOn_const)) τ ⟨hτ, by linarith⟩
  let vmin : ℝ := min (γ 0).2 (p.C / 2)
  have hvmin_pos : 0 < vmin := lt_min hγ0.2 (half_pos p.C_pos)
  have hv_ge_vmin : ∀ τ ≥ 0, vmin ≤ (γ τ).2 := by
    have hneg_le : ∀ τ ∈ Ici (0 : ℝ), -(γ τ).2 ≤ -vmin :=
      ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici
        (continuous_snd.comp_continuousOn hγ.continuousOn).neg
        (fun s hs ↦ (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
          (hγ.hasDerivWithinAt hs)).neg).mono (Ici_subset_Ici.mpr hs))
        (by dsimp [vmin]; linarith [min_le_left (γ 0).2 (p.C / 2)])
        (fun s hs hgt ↦ by
          simp only [ContinuousLinearMap.coe_snd']
          rw [mhtField_def]
          have hvs_lt : (γ s).2 < p.C / 2 := by
            dsimp [vmin] at hgt; linarith [min_le_right (γ 0).2 (p.C / 2)]
          have hus_nn : 0 ≤ (γ s).1 := (hu_pos s hs).le
          have hvs_nn : 0 ≤ (γ s).2 := (hv_pos s hs).le
          have hpos : 0 ≤ p.S * (γ s).2 / ((γ s).1 + p.C) * ((γ s).1 - (γ s).2 + p.C) :=
            mul_nonneg (div_nonneg (mul_nonneg p.S_pos.le hvs_nn) (by linarith [p.C_pos]))
              (by linarith [p.C_pos])
          linarith)
    intro τ hτ; linarith [hneg_le τ hτ]
  obtain ⟨T₁, hT₁_ge, hT₁⟩ := eventually_above_preyNullcline hno hγ hT₀_nn hT₀ hu_pos
    hv_pos hvmin_pos hv_ge_vmin
  have hu_tendsto := tendsto_fst_zero_of_eventually_above hno hγ hT₀_nn hT₀ hu_pos
    hv_pos hvmin_pos hv_ge_vmin hT₁_ge hT₁
  have hv_tendsto : Tendsto (fun τ ↦ (γ τ).2) atTop (𝓝 p.C) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let ε₀ : ℝ := min (ε / 2) (p.C / 2)
    have hε₀ : 0 < ε₀ := lt_min (half_pos hε) (half_pos p.C_pos)
    obtain ⟨Tu, hTu⟩ := Metric.tendsto_atTop.mp hu_tendsto (ε₀ / 2) (half_pos hε₀)
    let T₄ : ℝ := max T₀ (max Tu 0)
    have hT₄_ge_T₀ : T₀ ≤ T₄ := le_max_left _ _
    have hu_small : ∀ τ ≥ T₄, (γ τ).1 < ε₀ / 2 := fun τ hτ ↦ by
      have hdist := hTu τ ((le_max_left Tu 0).trans ((le_max_right T₀ _).trans hτ))
      rw [Real.dist_eq, sub_zero,
        abs_of_pos (hu_pos τ (hT₀_nn.trans (hT₄_ge_T₀.trans hτ)))] at hdist
      exact hdist
    let rate_v : ℝ := (p.S * vmin / (1 + p.C)) * (ε₀ / 2)
    have hrate_v : 0 < rate_v :=
      mul_pos (div_pos (mul_pos p.S_pos hvmin_pos) (by linarith [p.C_pos])) (half_pos hε₀)
    let T₅ : ℝ := T₄ + (1 + p.C) / rate_v + 1
    refine ⟨T₅, fun τ hτ ↦ ?_⟩
    have hτ_ge_T₄ : T₄ ≤ τ := by
      have hpos : 0 < (1 + p.C) / rate_v := div_pos (by linarith [p.C_pos]) hrate_v
      dsimp [T₅] at hτ; linarith
    rw [Real.dist_eq, abs_lt]
    constructor
    · suffices hle : p.C - ε₀ ≤ (γ τ).2 by
        have : ε₀ ≤ ε / 2 := min_le_left _ _
        linarith
      by_contra hlt_lo
      push Not at hlt_lo
      have hv_below : ∀ s ∈ Icc T₄ τ, (γ s).2 ≤ p.C - ε₀ := by
        intro s hs
        by_contra hgt_lo
        push Not at hgt_lo
        have hmaps : MapsTo (fun x : ℝ ↦ s + x) (Ici (0 : ℝ)) (Ici (0 : ℝ)) :=
          fun x (hx : 0 ≤ x) ↦ show 0 ≤ s + x by linarith [hT₀_nn, hT₄_ge_T₀, hs.1, hx]
        have hstay_lo : ∀ r ∈ Ici (0 : ℝ), -(γ (s + r)).2 ≤ -(p.C - ε₀) :=
          ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici
            ((continuous_snd.comp_continuousOn hγ.continuousOn).comp
              (continuous_const.add continuous_id).continuousOn hmaps).neg
            (fun r (hr : 0 ≤ r) ↦ by
              have hd := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt
                (s + r) (hγ.hasDerivWithinAt
                  (show 0 ≤ s + r by linarith [hT₀_nn, hT₄_ge_T₀, hs.1, hr]))).neg
              have hshift : HasDerivWithinAt (fun x : ℝ ↦ s + x) 1 (Ici (0 : ℝ)) r := by
                simpa using ((hasDerivAt_id' r).const_add s).hasDerivWithinAt
              simpa [Function.comp_def, mhtField_def] using (hd.scomp r hshift hmaps).mono
                (Ici_subset_Ici.mpr hr))
            (by rw [add_zero]; linarith [hgt_lo])
            (fun r (hr : 0 ≤ r) hgt ↦ by
              have hvs_lt : (γ (s + r)).2 < p.C - ε₀ := by linarith
              have hus_nn : 0 ≤ (γ (s + r)).1 :=
                (hu_pos (s + r) (by linarith [hT₀_nn, hT₄_ge_T₀, hs.1, hr])).le
              have hvs_nn : 0 ≤ (γ (s + r)).2 :=
                (hv_pos (s + r) (by linarith [hT₀_nn, hT₄_ge_T₀, hs.1, hr])).le
              have hpos : 0 ≤ p.S * (γ (s + r)).2 / ((γ (s + r)).1 + p.C) *
                  ((γ (s + r)).1 - (γ (s + r)).2 + p.C) :=
                mul_nonneg (div_nonneg (mul_nonneg p.S_pos.le hvs_nn) (by linarith [p.C_pos]))
                  (by linarith [hε₀])
              linarith)
        have hτ_eq := hstay_lo (τ - s) (sub_nonneg.mpr hs.2)
        rw [add_sub_cancel] at hτ_eq
        linarith
      have hlin_lo : ∀ s ∈ Icc T₄ τ,
          HasDerivWithinAt (fun r ↦ (γ r).2 - rate_v * r)
            ((mhtField p (γ s)).2 - rate_v) (Icc T₄ τ) s := fun s hs ↦ by
        have hd1 : HasDerivWithinAt (fun r ↦ (γ r).2) (mhtField p (γ s)).2 (Icc T₄ τ) s := by
          have h := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
            (hγ.hasDerivWithinAt (show 0 ≤ s from (hT₀_nn.trans hT₄_ge_T₀).trans hs.1))).mono
            (fun r (hr : r ∈ Icc T₄ τ) ↦ show 0 ≤ r from (hT₀_nn.trans hT₄_ge_T₀).trans hr.1)
          simpa [Function.comp_def] using h
        have hd2 : HasDerivWithinAt (fun r : ℝ ↦ rate_v * r) rate_v (Icc T₄ τ) s := by
          simpa using ((hasDerivAt_id' s).const_mul rate_v).hasDerivWithinAt
        exact hd1.sub hd2
      have hmono_lo : MonotoneOn (fun r ↦ (γ r).2 - rate_v * r) (Icc T₄ τ) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc T₄ τ)
          (fun s hs ↦ (hlin_lo s hs).continuousWithinAt)
          (fun s hs ↦ by
            rw [interior_Icc] at hs
            exact (hlin_lo s (Ioo_subset_Icc_self hs)).mono interior_subset)
          (fun s hs ↦ ?_)
        rw [interior_Icc] at hs
        have hs_Icc : s ∈ Icc T₄ τ := Ioo_subset_Icc_self hs
        have hbel := hv_below s hs_Icc
        have hus_nn : 0 ≤ (γ s).1 := (hu_pos s ((hT₀_nn.trans hT₄_ge_T₀).trans hs_Icc.1)).le
        have hus_le1 : (γ s).1 ≤ 1 := (hT₀ s (hT₄_ge_T₀.trans hs_Icc.1)).2.1
        have hvs_nn : 0 ≤ (γ s).2 := (hv_pos s ((hT₀_nn.trans hT₄_ge_T₀).trans hs_Icc.1)).le
        have hvs_ge : vmin ≤ (γ s).2 := hv_ge_vmin s ((hT₀_nn.trans hT₄_ge_T₀).trans hs_Icc.1)
        rw [mhtField_def]; dsimp [rate_v]
        have hden_pos : 0 < (γ s).1 + p.C := by linarith [p.C_pos]
        have hden_le : (γ s).1 + p.C ≤ 1 + p.C := by linarith
        have hfrac : p.S * vmin / (1 + p.C) ≤ p.S * (γ s).2 / ((γ s).1 + p.C) := by
          rw [div_le_div_iff₀ (by linarith [p.C_pos]) hden_pos]
          have h2 : vmin * ((γ s).1 + p.C) ≤ (γ s).2 * (1 + p.C) := by
            nlinarith [p.C_pos, hvmin_pos, hvs_ge, hden_le]
          calc p.S * vmin * ((γ s).1 + p.C) = p.S * (vmin * ((γ s).1 + p.C)) := by ring
            _ ≤ p.S * ((γ s).2 * (1 + p.C)) := mul_le_mul_of_nonneg_left h2 p.S_pos.le
            _ = p.S * (γ s).2 * (1 + p.C) := by ring
        have hnum : ε₀ / 2 ≤ (γ s).1 - (γ s).2 + p.C := by linarith
        have hprod := mul_le_mul hfrac hnum (half_pos hε₀).le
          (div_nonneg (mul_nonneg p.S_pos.le hvs_nn) hden_pos.le)
        linarith
      have hinc_lo := hmono_lo ⟨le_rfl, hτ_ge_T₄⟩ ⟨hτ_ge_T₄, le_rfl⟩ hτ_ge_T₄
      have hsub_ge : (1 + p.C) / rate_v ≤ τ - T₄ := by dsimp [T₅] at hτ; linarith
      have hmul_lo : 1 + p.C ≤ rate_v * (τ - T₄) := (div_le_iff₀' hrate_v).mp hsub_ge
      have hvT₄_nn : 0 ≤ (γ T₄).2 := (hv_pos T₄ (hT₀_nn.trans hT₄_ge_T₀)).le
      linarith [min_le_right (ε / 2) (p.C / 2)]
    · suffices hge : (γ τ).2 ≤ p.C + ε₀ by
        have : ε₀ ≤ ε / 2 := min_le_left _ _
        linarith
      by_contra hgt_hi
      push Not at hgt_hi
      have hv_above : ∀ s ∈ Icc T₄ τ, p.C + ε₀ ≤ (γ s).2 := by
        intro s hs
        by_contra hlt_hi
        push Not at hlt_hi
        have hmaps : MapsTo (fun x : ℝ ↦ s + x) (Ici (0 : ℝ)) (Ici (0 : ℝ)) :=
          fun x (hx : 0 ≤ x) ↦ show 0 ≤ s + x by linarith [hT₀_nn, hT₄_ge_T₀, hs.1, hx]
        have hstay_hi : ∀ r ∈ Ici (0 : ℝ), (γ (s + r)).2 ≤ p.C + ε₀ :=
          ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici
            ((continuous_snd.comp_continuousOn hγ.continuousOn).comp
              (continuous_const.add continuous_id).continuousOn hmaps)
            (fun r (hr : 0 ≤ r) ↦ by
              have hd := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt
                (s + r) (hγ.hasDerivWithinAt
                  (show 0 ≤ s + r by linarith [hT₀_nn, hT₄_ge_T₀, hs.1, hr]))
              have hshift : HasDerivWithinAt (fun x : ℝ ↦ s + x) 1 (Ici (0 : ℝ)) r := by
                simpa using ((hasDerivAt_id' r).const_add s).hasDerivWithinAt
              simpa [Function.comp_def, mhtField_def] using (hd.scomp r hshift hmaps).mono
                (Ici_subset_Ici.mpr hr))
            (by simpa using hlt_hi.le)
            (fun r (hr : 0 ≤ r) hgt ↦ by
              have hvs_gt : p.C + ε₀ < (γ (s + r)).2 := by linarith
              have hus_lt := hu_small (s + r) (by linarith [hs.1, hr])
              have hus_nn : 0 ≤ (γ (s + r)).1 :=
                (hu_pos (s + r) (by linarith [hT₀_nn, hT₄_ge_T₀, hs.1, hr])).le
              have hvs_nn : 0 ≤ (γ (s + r)).2 :=
                (hv_pos (s + r) (by linarith [hT₀_nn, hT₄_ge_T₀, hs.1, hr])).le
              have hnum : (γ (s + r)).1 - (γ (s + r)).2 + p.C ≤ 0 := by linarith
              exact mul_nonpos_of_nonneg_of_nonpos
                (div_nonneg (mul_nonneg p.S_pos.le hvs_nn) (by linarith [p.C_pos])) hnum)
        have hτ_eq := hstay_hi (τ - s) (sub_nonneg.mpr hs.2)
        rw [add_sub_cancel] at hτ_eq
        linarith
      have hlin_hi : ∀ s ∈ Icc T₄ τ,
          HasDerivWithinAt (fun r ↦ (γ r).2 + rate_v * r)
            ((mhtField p (γ s)).2 + rate_v) (Icc T₄ τ) s := fun s hs ↦ by
        have hd1 : HasDerivWithinAt (fun r ↦ (γ r).2) (mhtField p (γ s)).2 (Icc T₄ τ) s := by
          have h := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
            (hγ.hasDerivWithinAt (show 0 ≤ s from (hT₀_nn.trans hT₄_ge_T₀).trans hs.1))).mono
            (fun r (hr : r ∈ Icc T₄ τ) ↦ show 0 ≤ r from (hT₀_nn.trans hT₄_ge_T₀).trans hr.1)
          simpa [Function.comp_def] using h
        have hd2 : HasDerivWithinAt (fun r : ℝ ↦ rate_v * r) rate_v (Icc T₄ τ) s := by
          simpa using ((hasDerivAt_id' s).const_mul rate_v).hasDerivWithinAt
        exact hd1.add hd2
      have hanti_hi : AntitoneOn (fun r ↦ (γ r).2 + rate_v * r) (Icc T₄ τ) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc T₄ τ)
          (fun s hs ↦ (hlin_hi s hs).continuousWithinAt)
          (fun s hs ↦ by
            rw [interior_Icc] at hs
            exact (hlin_hi s (Ioo_subset_Icc_self hs)).mono interior_subset)
          (fun s hs ↦ ?_)
        rw [interior_Icc] at hs
        have hs_Icc : s ∈ Icc T₄ τ := Ioo_subset_Icc_self hs
        have hab := hv_above s hs_Icc
        have hus_lt := hu_small s hs_Icc.1
        have hus_nn : 0 ≤ (γ s).1 := (hu_pos s ((hT₀_nn.trans hT₄_ge_T₀).trans hs_Icc.1)).le
        have hus_le1 : (γ s).1 ≤ 1 := (hT₀ s (hT₄_ge_T₀.trans hs_Icc.1)).2.1
        have hvs_nn : 0 ≤ (γ s).2 := (hv_pos s ((hT₀_nn.trans hT₄_ge_T₀).trans hs_Icc.1)).le
        have hvs_ge : vmin ≤ (γ s).2 := hv_ge_vmin s ((hT₀_nn.trans hT₄_ge_T₀).trans hs_Icc.1)
        rw [mhtField_def]; dsimp [rate_v]
        have hden_pos : 0 < (γ s).1 + p.C := by linarith [p.C_pos]
        have hden_le : (γ s).1 + p.C ≤ 1 + p.C := by linarith
        have hfrac : p.S * vmin / (1 + p.C) ≤ p.S * (γ s).2 / ((γ s).1 + p.C) := by
          rw [div_le_div_iff₀ (by linarith [p.C_pos]) hden_pos]
          have h2 : vmin * ((γ s).1 + p.C) ≤ (γ s).2 * (1 + p.C) := by
            nlinarith [p.C_pos, hvmin_pos, hvs_ge, hden_le]
          calc p.S * vmin * ((γ s).1 + p.C) = p.S * (vmin * ((γ s).1 + p.C)) := by ring
            _ ≤ p.S * ((γ s).2 * (1 + p.C)) := mul_le_mul_of_nonneg_left h2 p.S_pos.le
            _ = p.S * (γ s).2 * (1 + p.C) := by ring
        have hnum : (γ s).1 - (γ s).2 + p.C ≤ -(ε₀ / 2) := by linarith
        have hprod1 : p.S * (γ s).2 / ((γ s).1 + p.C) * ((γ s).1 - (γ s).2 + p.C) ≤
            p.S * (γ s).2 / ((γ s).1 + p.C) * (-(ε₀ / 2)) :=
          mul_le_mul_of_nonneg_left hnum
            (div_nonneg (mul_nonneg p.S_pos.le hvs_nn) hden_pos.le)
        have hprod2 : p.S * (γ s).2 / ((γ s).1 + p.C) * (-(ε₀ / 2)) ≤
            p.S * vmin / (1 + p.C) * (-(ε₀ / 2)) := by
          nlinarith [hfrac, hε₀]
        linarith
      have hdec_hi : (γ τ).2 + rate_v * τ ≤ (γ T₄).2 + rate_v * T₄ :=
        hanti_hi ⟨le_rfl, hτ_ge_T₄⟩ ⟨hτ_ge_T₄, le_rfl⟩ hτ_ge_T₄
      have hvT₄_le : (γ T₄).2 ≤ 1 + p.C := (hT₀ T₄ hT₄_ge_T₀).2.2.2
      have hsub_ge : (1 + p.C) / rate_v ≤ τ - T₄ := by dsimp [T₅] at hτ; linarith
      have hmul_hi : 1 + p.C ≤ rate_v * (τ - T₄) := (div_le_iff₀' hrate_v).mp hsub_ge
      dsimp [rate_v] at hdec_hi hmul_hi
      linarith [p.C_pos, hε₀]
  exact hu_tendsto.prodMk_nhds hv_tendsto

end Papers.arxiv_1901_01118

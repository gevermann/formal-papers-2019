module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naghmeh Akhavan and James A. Yorke,
   "Population collapse in Elite-dominated societies: A differential equations model without
   differential equations", arXiv:1908.02870v1 (submitted 2019-08-07),
   https://arxiv.org/abs/1908.02870v1.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_1908_02870.Models

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Population Collapse for the H* Model and Reduction Corollary for H

This module formalizes Lemma 9 (ratio monotonicity) from Section 7 and
Section 8 of Naghmeh Akhavan and James A. Yorke, *Population collapse
in Elite-dominated societies: A differential equations model without differential equations*
(`arXiv:1908.02870v1`, `main.tex`), together with the main H-model
collapse corollary via reduction to H*:

1. **Monotonicity of the Commoner-to-Elite ratio (Lemma 9)**: under `IsTrajectory`
   and `IsH3`, the ratio $V(t) = C(t)/E(t)$ satisfies $V'(t) = (C'/C - E'/E)(t) \cdot V(t) \le 0$
   and is antitone on $[0, \infty)$.
2. **Repaired `H₂**` (`IsH2StarStar`) and Lemma 10**: for a bounded trajectory,
   $|C'(t)/C(t)| \le \delta_2 \implies (C/E)(t+1) < (1 + \varepsilon_2)^{-1} (C/E)(t)$ follows from
   `H₁*`, `H₂*`, and `H₃`. (The literal source condition $|C'(t)| < \delta_2$ fails on bounded
   exponentially decaying trajectories; see `README.md` and `ErrataAndDiscussion.lean`.)
3. **Collapse of H* trajectories (Theorem 3)**: every H* trajectory satisfies
   $C(t) \to 0$ and $E(t) \to 0$ as $t \to \infty$.
4. **Collapse of H trajectories (Theorem 2)**: proved via the reduction
   `IsHTrajectory.isHStarTrajectory` (Proposition 4) and
   `tendsto_zero_of_isHStarTrajectory` (see `HModelBKLCollapse.lean` for the Section 7 BKL proof).

## Main declarations

* `Papers.arxiv_1908_02870.hasDerivWithinAt_ratio_Ici`,
  `Papers.arxiv_1908_02870.ratio_derivWithin_nonpos_of_isH3`,
  `Papers.arxiv_1908_02870.antitoneOn_ratio_of_isH3`.
* `Papers.arxiv_1908_02870.IsH2StarStar`,
  `Papers.arxiv_1908_02870.isH2StarStar_of_isH1Star_isH2Star_isH3`.
* `Papers.arxiv_1908_02870.tendsto_zero_of_isHStarTrajectory`.
* `Papers.arxiv_1908_02870.tendsto_zero_of_isHTrajectory`.

## Source correspondence

* Lemma 9 (`lines 723–732`): `hasDerivWithinAt_ratio_Ici`,
  `ratio_derivWithin_nonpos_of_isH3`, `antitoneOn_ratio_of_isH3`.
* Lemma 10 (`lines 767–793`): `IsH2StarStar`,
  `isH2StarStar_of_isH1Star_isH2Star_isH3`.
* Theorem 3 (`lines 302–305`, `795–816`): `tendsto_zero_of_isHStarTrajectory`.
* Theorem 2 (`lines 266–269`): `tendsto_zero_of_isHTrajectory`.

## Formalization Notes

See `README.md` (`## Formalization Notes`) and `ErrataAndDiscussion.lean` for a compiling
disproof of literal `|C'(t)| < \delta_2` in `H₂**` (`lines 767–777`) and discussion of the
explicit `IsHB` boundedness guard in `IsH2StarStar`.
-/

@[expose] public section

open Filter Metric Set Topology

namespace Papers.arxiv_1908_02870

section HStarCollapse

/-! ### 1. Monotonicity of the Ratio `C / E` and Repaired `H₂**` -/

/-- Quotient derivative identity for the population ratio $\mathbf{V}(t) = C(t)/E(t)$ on
$[0, \infty)$ (Lemma 9): $\mathbf{V}' = (C'/C - E'/E)\cdot(C/E)$. -/
theorem hasDerivWithinAt_ratio_Ici {B C E : ℝ → ℝ} (h : IsTrajectory B C E)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ C s / E s)
      ((derivWithin C (Ici 0) t / C t - derivWithin E (Ici 0) t / E t) * (C t / E t))
      (Ici 0) t := by
  have hCpos := h.C_pos ht
  have hEpos := h.E_pos ht
  have hdiv := (h.hasDerivWithinAt_C ht).fun_div (h.hasDerivWithinAt_E ht) hEpos.ne'
  have heq :
      (derivWithin C (Ici 0) t * E t - C t * derivWithin E (Ici 0) t) / E t ^ 2 =
        (derivWithin C (Ici 0) t / C t - derivWithin E (Ici 0) t / E t) * (C t / E t) := by
    field_simp [hCpos.ne', hEpos.ne']
  exact heq ▸ hdiv

/-- Under `IsTrajectory` and `H₃`, the derivative of $C/E$ on $[0, \infty)$ is nonpositive
(Lemma 9). -/
theorem ratio_derivWithin_nonpos_of_isH3 {B C E : ℝ → ℝ} (h : IsTrajectory B C E)
    (h3 : IsH3 C E) {t : ℝ} (ht : 0 ≤ t) :
    derivWithin (fun s ↦ C s / E s) (Ici 0) t ≤ 0 := by
  rw [(hasDerivWithinAt_ratio_Ici h ht).derivWithin (uniqueDiffOn_Ici 0 t ht)]
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h3 t ht))
    (div_pos (h.C_pos ht) (h.E_pos ht)).le

/-- **Monotonicity of the ratio `C / E`** (Lemma 9): under `IsTrajectory` and `H₃`,
$t \mapsto C(t)/E(t)$ is antitone on $[0, \infty)$. -/
theorem antitoneOn_ratio_of_isH3 {B C E : ℝ → ℝ} (h : IsTrajectory B C E) (h3 : IsH3 C E) :
    AntitoneOn (fun t ↦ C t / E t) (Ici 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (f' := fun t ↦ (derivWithin C (Ici 0) t / C t - derivWithin E (Ici 0) t / E t) *
      (C t / E t)) ?_ ?_ ?_
  · exact h.contDiffOn_C.continuousOn.div h.contDiffOn_E.continuousOn
      fun t ht ↦ (h.E_pos ht).ne'
  · intro t ht
    rw [interior_Ici] at ht ⊢
    exact (hasDerivWithinAt_ratio_Ici h ht.le).mono Ioi_subset_Ici_self
  · intro t ht
    rw [interior_Ici] at ht
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h3 t ht.le))
      (div_pos (h.C_pos ht.le) (h.E_pos ht.le)).le

/-- **Repaired Hypothesis `H₂**`** (`lines 767–772, 808`): for a bounded trajectory, there exist
$\delta_2 > 0$ and $\varepsilon_2 > 0$ such that $|C'(t)/C(t)| \le \delta_2$ implies
$\frac{C}{E}(t + 1) < (1 + \varepsilon_2)^{-1} \frac{C}{E}(t)$ for all $t \ge 0$. -/
def IsH2StarStar (B C E : ℝ → ℝ) : Prop :=
  IsHB B C E →
    ∃ δ₂ > 0, ∃ ε₂ > 0, ∀ t ≥ 0,
      |derivWithin C (Ici 0) t / C t| ≤ δ₂ →
      C (t + 1) / E (t + 1) < (1 + ε₂)⁻¹ * (C t / E t)

/-- Definitional equality for `Papers.arxiv_1908_02870.IsH2StarStar`. -/
lemma isH2StarStar_def (B C E : ℝ → ℝ) :
    IsH2StarStar B C E =
      (IsHB B C E →
        ∃ δ₂ > 0, ∃ ε₂ > 0, ∀ t ≥ 0,
          |derivWithin C (Ici 0) t / C t| ≤ δ₂ →
          C (t + 1) / E (t + 1) < (1 + ε₂)⁻¹ * (C t / E t)) := rfl

/-- **Lemma 10** (repaired): `H₁*`, `H₂*`, and `H₃` imply `H₂**` (guarded by `IsHB`). -/
theorem isH2StarStar_of_isH1Star_isH2Star_isH3 {B C E : ℝ → ℝ}
    (h1 : IsH1Star B C E) (h2 : IsH2Star B C E) (h3 : IsH3 C E) :
    IsH2StarStar B C E := by
  intro hb
  have htraj := h1.isTrajectory
  obtain ⟨ε₂s, hε₂s_pos, δ₂s, hδ₂s_pos, h2s⟩ := h2 hb
  obtain ⟨τ₀, hτ₀_pos, hτ₀⟩ :=
    Metric.uniformContinuousOn_iff.mp (h1.uniformContinuousOn_cRate hb) (δ₂s / 2)
      (half_pos hδ₂s_pos)
  let τ : ℝ := min (τ₀ / 2) 1
  have hτ_pos : 0 < τ := lt_min (half_pos hτ₀_pos) zero_lt_one
  have hτ_le_one : τ ≤ 1 := min_le_right _ _
  have hτ_lt_τ₀ : τ < τ₀ := (min_le_left _ _).trans_lt (half_lt_self hτ₀_pos)
  refine ⟨δ₂s / 2, half_pos hδ₂s_pos, τ * ε₂s, mul_pos hτ_pos hε₂s_pos, fun t ht hCbd ↦ ?_⟩
  let V : ℝ → ℝ := fun s ↦ C s / E s
  let V' : ℝ → ℝ := fun s ↦
    (derivWithin C (Ici 0) s / C s - derivWithin E (Ici 0) s / E s) * V s
  have hV_cont : ContinuousOn V (Icc t (t + τ)) :=
    (htraj.contDiffOn_C.continuousOn.div htraj.contDiffOn_E.continuousOn
      fun s hs ↦ (htraj.E_pos hs).ne').mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht))
  have hV_deriv : ∀ s ∈ Ico t (t + τ), HasDerivWithinAt V (V' s) (Ici s) s := fun s hs ↦
    (hasDerivWithinAt_ratio_Ici htraj (ht.trans hs.1)).mono (Ici_subset_Ici.mpr (ht.trans hs.1))
  have hV_le : ∀ s ∈ Ico t (t + τ), V' s ≤ -ε₂s * V s := fun s hs ↦ by
    have hs0 : 0 ≤ s := ht.trans hs.1
    have hdist : dist s t < τ₀ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
      exact (sub_lt_iff_lt_add'.mpr hs.2).trans hτ_lt_τ₀
    have hc_close :
        |derivWithin C (Ici 0) s / C s - derivWithin C (Ici 0) t / C t| < δ₂s / 2 := by
      simpa only [Real.dist_eq] using hτ₀ s hs0 t ht hdist
    have hc_s : |derivWithin C (Ici 0) s / C s| ≤ δ₂s := by
      have htri : |derivWithin C (Ici 0) s / C s| ≤
          |derivWithin C (Ici 0) s / C s - derivWithin C (Ici 0) t / C t| +
            |derivWithin C (Ici 0) t / C t| := by
        simpa only [sub_add_cancel] using
          abs_add_le (derivWithin C (Ici 0) s / C s - derivWithin C (Ici 0) t / C t)
            (derivWithin C (Ici 0) t / C t)
      linarith
    have hdiff := h2s s hs0 hc_s
    have hV_pos : 0 < V s := div_pos (htraj.C_pos hs0) (htraj.E_pos hs0)
    have hrate : derivWithin C (Ici 0) s / C s - derivWithin E (Ici 0) s / E s ≤ -ε₂s := by
      linarith
    exact mul_le_mul_of_nonneg_right hrate hV_pos.le
  have hbound : V (t + τ) ≤ V t * Real.exp (-(ε₂s * τ)) := by
    have h := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hV_cont hV_deriv hV_le
      ⟨by linarith, le_rfl⟩
    simpa only [add_sub_cancel_left] using h
  have hanti : V (t + 1) ≤ V (t + τ) :=
    antitoneOn_ratio_of_isH3 htraj h3 (show 0 ≤ t + τ by linarith)
      (show 0 ≤ t + 1 by linarith) (show t + τ ≤ t + 1 by linarith)
  have hexp_lt : Real.exp (-(ε₂s * τ)) < (1 + τ * ε₂s)⁻¹ := by
    have h1 : 1 + τ * ε₂s < Real.exp (τ * ε₂s) := by
      linarith [Real.add_one_lt_exp (mul_pos hτ_pos hε₂s_pos).ne']
    have hinv : (Real.exp (τ * ε₂s))⁻¹ < (1 + τ * ε₂s)⁻¹ :=
      inv_strictAnti₀ (by positivity) h1
    simpa only [Real.exp_neg, mul_comm τ ε₂s] using hinv
  have hVt_pos : 0 < V t := div_pos (htraj.C_pos ht) (htraj.E_pos ht)
  calc C (t + 1) / E (t + 1) = V (t + 1) := rfl
    _ ≤ V (t + τ) := hanti
    _ ≤ V t * Real.exp (-(ε₂s * τ)) := hbound
    _ < V t * (1 + τ * ε₂s)⁻¹ := mul_lt_mul_of_pos_left hexp_lt hVt_pos
    _ = (1 + τ * ε₂s)⁻¹ * (C t / E t) := by ring

/-! ### 2. Population Collapse Theorems for H* and H (`mainThmstar` and `mainThm`) -/

private lemma tendsto_zero_of_antitoneOn_subseq {f : ℝ → ℝ} {seq : ℕ → ℝ}
    (hanti : AntitoneOn f (Ici 0)) (hnonneg : ∀ t ≥ 0, 0 ≤ f t)
    (hseq0 : ∀ n, 0 ≤ seq n) (hlim : Tendsto (fun n ↦ f (seq n)) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
  refine ⟨seq N, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := (hseq0 N).trans ht
  have hle : f t ≤ f (seq N) := hanti (hseq0 N) ht0 ht
  have hN0 : f (seq N) < ε := by
    have := hN N le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hnonneg _ (hseq0 N))] at this
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnonneg t ht0)]
  exact hle.trans_lt hN0

/-- **Population collapse for H* trajectories** (Theorem 3): every H* trajectory
$(B, C, E)$ undergoes population collapse, $C(t) \to 0$ and $E(t) \to 0$ as $t \to \infty$. -/
theorem tendsto_zero_of_isHStarTrajectory {B C E : ℝ → ℝ} (h : IsHStarTrajectory B C E) :
    Tendsto C atTop (𝓝 0) ∧ Tendsto E atTop (𝓝 0) := by
  have h1 := h.isH1Star
  have h2 := h.isH2Star
  have h3 := h.isH3
  have hb := h.isHB
  have hz := h.isHZ
  have htraj := h1.isTrajectory
  have hC_tendsto : Tendsto C atTop (𝓝 0) := by
    by_cases hcase : ∃ δ > 0, ∃ T ≥ 0, ∀ t ≥ T, δ < |derivWithin C (Ici 0) t / C t|
    · obtain ⟨δ, hδ_pos, T, hT0, hbd⟩ := hcase
      let r : ℝ → ℝ := fun t ↦ derivWithin C (Ici 0) t / C t
      have hr_cont : ContinuousOn r (Ici 0) :=
        htraj.continuousOn_derivWithin_C.div htraj.contDiffOn_C.continuousOn
          fun t ht ↦ (htraj.C_pos ht).ne'
      have hbdT := hbd T le_rfl
      rcases lt_or_gt_of_ne (abs_pos.mp (hδ_pos.trans hbdT)) with hrT_neg | hrT_pos
      · have hneg_all : ∀ t ≥ T, r t < -δ := fun t htT ↦ by
          by_contra hnot
          have hge : -δ ≤ r t := not_lt.mp hnot
          have hgt : δ < r t := by
            rcases lt_abs.mp (hbd t htT) with hp | hn
            · exact hp
            · dsimp only [r]; linarith
          have hmem0 : (0 : ℝ) ∈ Icc (r T) (r t) := ⟨by linarith, by linarith⟩
          have hivt : (0 : ℝ) ∈ r '' Icc T t :=
            isPreconnected_Icc.intermediate_value (left_mem_Icc.mpr htT) (right_mem_Icc.mpr htT)
              (hr_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hT0))) hmem0
          obtain ⟨s, hs, hrs⟩ := hivt
          have hbad := hbd s hs.1
          dsimp only [r] at hrs
          rw [hrs, abs_zero] at hbad
          linarith
        have hC_decay : ∀ t ≥ T, C t ≤ C T * Real.exp (-δ * (t - T)) := by
          intro t htT
          have hCc : ContinuousOn C (Ici T) :=
            htraj.contDiffOn_C.continuousOn.mono (Ici_subset_Ici.mpr hT0)
          have hCd : ∀ s ∈ Ici T, HasDerivWithinAt C (derivWithin C (Ici 0) s) (Ici s) s :=
            fun s hs ↦ (htraj.hasDerivWithinAt_C (hT0.trans hs)).mono
              (Ici_subset_Ici.mpr (hT0.trans hs))
          have hCle : ∀ s ∈ Ici T, derivWithin C (Ici 0) s ≤ -δ * C s := fun s hs ↦ by
            have hs0 : 0 ≤ s := hT0.trans hs
            have hCpos := htraj.C_pos hs0
            have hrs : derivWithin C (Ici 0) s / C s ≤ -δ := (hneg_all s hs).le
            calc derivWithin C (Ici 0) s = (derivWithin C (Ici 0) s / C s) * C s := by
                  field_simp [hCpos.ne']
              _ ≤ -δ * C s := mul_le_mul_of_nonneg_right hrs hCpos.le
          exact ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hCc hCd hCle htT
        have hup : Tendsto (fun t ↦ C T * Real.exp (-δ * (t - T))) atTop (𝓝 0) := by
          have hsub : Tendsto (fun t : ℝ ↦ t - T) atTop atTop := by
            simpa only [sub_eq_add_neg, id_eq] using
              Filter.tendsto_atTop_add_const_right atTop (-T) tendsto_id
          have hexp : Tendsto (fun t ↦ Real.exp (-δ * (t - T))) atTop (𝓝 0) :=
            Real.tendsto_exp_atBot.comp
              (hsub.const_mul_atTop_of_neg (neg_lt_zero.mpr hδ_pos))
          simpa only [mul_zero] using hexp.const_mul (C T)
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
          (eventually_ge_atTop 0 |>.mono fun t ht ↦ (htraj.C_pos ht).le)
          (eventually_ge_atTop T |>.mono hC_decay)
      · have hpos_all : ∀ t ≥ T, δ < r t := fun t htT ↦ by
          by_contra hnot
          have hle : r t ≤ δ := not_lt.mp hnot
          have hlt : r t < -δ := by
            rcases lt_abs.mp (hbd t htT) with hp | hn
            · dsimp only [r]; linarith
            · dsimp only [r]; linarith
          have hmem0 : (0 : ℝ) ∈ Icc (r t) (r T) := ⟨by linarith, by linarith⟩
          have hivt : (0 : ℝ) ∈ r '' Icc T t :=
            isPreconnected_Icc.intermediate_value (right_mem_Icc.mpr htT) (left_mem_Icc.mpr htT)
              (hr_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hT0))) hmem0
          obtain ⟨s, hs, hrs⟩ := hivt
          have hbad := hbd s hs.1
          dsimp only [r] at hrs
          rw [hrs, abs_zero] at hbad
          linarith
        let invC : ℝ → ℝ := fun s ↦ (C s)⁻¹
        have hinvC_cont : ContinuousOn invC (Ici T) :=
          (htraj.contDiffOn_C.continuousOn.mono (Ici_subset_Ici.mpr hT0)).inv₀
            fun s hs ↦ (htraj.C_pos (hT0.trans hs)).ne'
        have hinvC_deriv : ∀ s ∈ Ici T,
            HasDerivWithinAt invC (-r s * invC s) (Ici s) s := fun s hs ↦ by
          have hs0 : 0 ≤ s := hT0.trans hs
          have hCpos := htraj.C_pos hs0
          have hd := (hasDerivAt_inv hCpos.ne').comp_hasDerivWithinAt s
            ((htraj.hasDerivWithinAt_C hs0).mono (Ici_subset_Ici.mpr hs0))
          have heq : -(C s ^ 2)⁻¹ * derivWithin C (Ici 0) s = -r s * invC s := by
            dsimp [r, invC]
            field_simp [hCpos.ne']
          exact heq ▸ hd
        have hinvC_le : ∀ s ∈ Ici T, -r s * invC s ≤ -δ * invC s := fun s hs ↦ by
          have hCpos := htraj.C_pos (hT0.trans hs)
          have hinv_pos : 0 ≤ invC s := inv_nonneg.mpr hCpos.le
          exact mul_le_mul_of_nonneg_right (neg_le_neg (hpos_all s hs).le) hinv_pos
        have hC_lb : ∀ t ≥ T, C T * Real.exp (δ * (t - T)) ≤ C t := fun t htT ↦ by
          have hinv_bd := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
            hinvC_cont hinvC_deriv hinvC_le htT
          have hCt_pos := htraj.C_pos (hT0.trans htT)
          have hCT_pos := htraj.C_pos hT0
          dsimp [invC] at hinv_bd
          have hmul : (C t)⁻¹ * Real.exp (δ * (t - T)) ≤ (C T)⁻¹ := by
            calc (C t)⁻¹ * Real.exp (δ * (t - T))
                ≤ ((C T)⁻¹ * Real.exp (-δ * (t - T))) * Real.exp (δ * (t - T)) :=
                    mul_le_mul_of_nonneg_right hinv_bd (Real.exp_pos _).le
              _ = (C T)⁻¹ := by
                    rw [mul_assoc, ← Real.exp_add, show -δ * (t - T) + δ * (t - T) = 0 by ring,
                      Real.exp_zero, mul_one]
          have h1 : Real.exp (δ * (t - T)) / C t ≤ 1 / C T := by
            rw [div_eq_mul_inv, one_div, mul_comm]
            exact hmul
          rw [div_le_div_iff₀ hCt_pos hCT_pos, one_mul] at h1
          linarith
        obtain ⟨M, hM⟩ := hb
        have hblow : Tendsto (fun t ↦ C T * Real.exp (δ * (t - T))) atTop atTop := by
          have hsub : Tendsto (fun t : ℝ ↦ t - T) atTop atTop := by
            simpa only [sub_eq_add_neg, id_eq] using
              Filter.tendsto_atTop_add_const_right atTop (-T) tendsto_id
          exact (Real.tendsto_exp_atTop.comp (hsub.const_mul_atTop hδ_pos)).const_mul_atTop
            (htraj.C_pos hT0)
        obtain ⟨a, ha⟩ :=
          eventually_atTop.mp ((hblow.eventually_gt_atTop M).and (eventually_ge_atTop T))
        let t : ℝ := max a T
        have htT : T ≤ t := le_max_right a T
        have hgt : M < C T * Real.exp (δ * (t - T)) := (ha t (le_max_left a T)).1
        have ht0 : 0 ≤ t := hT0.trans htT
        have hCbd := (le_abs_self (C t)).trans (hM t ht0).2.1
        linarith [hC_lb t htT]
    · push Not at hcase
      obtain ⟨δ₂, hδ₂_pos, ε₂, hε₂_pos, h2ss⟩ :=
        isH2StarStar_of_isH1Star_isH2Star_isH3 h1 h2 h3 hb
      let seqSub : ℕ → {t : ℝ // 0 ≤ t ∧ |derivWithin C (Ici 0) t / C t| ≤ δ₂} :=
        Nat.rec
          (let h0 := hcase δ₂ hδ₂_pos 0 le_rfl
          ⟨Classical.choose h0, Classical.choose_spec h0⟩)
          (fun _ prev ↦
            let hn := hcase δ₂ hδ₂_pos (prev.1 + 1) (by linarith [prev.2.1])
            ⟨Classical.choose hn,
              (by linarith [prev.2.1, (Classical.choose_spec hn).1]),
              (Classical.choose_spec hn).2⟩)
      let tSeq : ℕ → ℝ := fun n ↦ (seqSub n).1
      have htSeq0 : ∀ n, 0 ≤ tSeq n := fun n ↦ (seqSub n).2.1
      have htSeq_bd : ∀ n, |derivWithin C (Ici 0) (tSeq n) / C (tSeq n)| ≤ δ₂ :=
        fun n ↦ (seqSub n).2.2
      have htSeq_step : ∀ n, tSeq n + 1 ≤ tSeq (n + 1) := fun n ↦ by
        dsimp [tSeq, seqSub]
        exact (Classical.choose_spec (hcase δ₂ hδ₂_pos ((seqSub n).1 + 1)
          (by linarith [(seqSub n).2.1]))).1
      have hratio_decay : ∀ n : ℕ,
          C (tSeq n) / E (tSeq n) ≤ ((1 + ε₂)⁻¹) ^ n * (C (tSeq 0) / E (tSeq 0)) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
            have hanti := antitoneOn_ratio_of_isH3 htraj h3
              (by linarith [htSeq0 n] : (0 : ℝ) ≤ tSeq n + 1) (htSeq0 (n + 1)) (htSeq_step n)
            have hdrop := h2ss (tSeq n) (htSeq0 n) (htSeq_bd n)
            have hpos_inv : 0 ≤ (1 + ε₂)⁻¹ := by positivity
            calc C (tSeq (n + 1)) / E (tSeq (n + 1))
                ≤ C (tSeq n + 1) / E (tSeq n + 1) := hanti
              _ ≤ (1 + ε₂)⁻¹ * (C (tSeq n) / E (tSeq n)) := hdrop.le
              _ ≤ (1 + ε₂)⁻¹ * (((1 + ε₂)⁻¹) ^ n * (C (tSeq 0) / E (tSeq 0))) :=
                    mul_le_mul_of_nonneg_left ih hpos_inv
              _ = ((1 + ε₂)⁻¹) ^ (n + 1) * (C (tSeq 0) / E (tSeq 0)) := by
                    rw [pow_succ']; ring
      have hgeom : Tendsto (fun n : ℕ ↦ ((1 + ε₂)⁻¹) ^ n * (C (tSeq 0) / E (tSeq 0)))
          atTop (𝓝 0) := by
        have hlt1 : (1 + ε₂)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
        have hpow : Tendsto (fun n : ℕ ↦ ((1 + ε₂)⁻¹) ^ n) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hlt1
        simpa only [zero_mul] using hpow.mul_const (C (tSeq 0) / E (tSeq 0))
      have hsub_lim : Tendsto (fun n : ℕ ↦ C (tSeq n) / E (tSeq n)) atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgeom
          (Eventually.of_forall fun n ↦
            (div_pos (htraj.C_pos (htSeq0 n)) (htraj.E_pos (htSeq0 n))).le)
          (Eventually.of_forall hratio_decay)
      have hratio_lim : Tendsto (fun t ↦ C t / E t) atTop (𝓝 0) :=
        tendsto_zero_of_antitoneOn_subseq (antitoneOn_ratio_of_isH3 htraj h3)
          (fun t ht ↦ (div_pos (htraj.C_pos ht) (htraj.E_pos ht)).le)
          htSeq0 hsub_lim
      obtain ⟨M, hM⟩ := hb
      have hC_ub : ∀ t ≥ 0, C t ≤ (C t / E t) * M := fun t ht ↦ by
        have hEpos := htraj.E_pos ht
        have hEbd : E t ≤ M := (le_abs_self (E t)).trans (hM t ht).2.2
        calc C t = (C t / E t) * E t := by field_simp [hEpos.ne']
          _ ≤ (C t / E t) * M :=
              mul_le_mul_of_nonneg_left hEbd (div_pos (htraj.C_pos ht) hEpos).le
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa only [zero_mul] using hratio_lim.mul_const M)
        (eventually_ge_atTop 0 |>.mono fun t ht ↦ (htraj.C_pos ht).le)
        (eventually_ge_atTop 0 |>.mono hC_ub)
  exact ⟨hC_tendsto, hz hC_tendsto⟩

/-- **Population collapse for H trajectories** (Theorem 2): every H trajectory
$(B, C, E)$ undergoes population collapse, $C(t) \to 0$ and $E(t) \to 0$ as $t \to \infty$,
obtained by reduction to `IsHStarTrajectory` (Proposition 4) and
`tendsto_zero_of_isHStarTrajectory`. -/
theorem tendsto_zero_of_isHTrajectory {R_B R_C R_E : ℝ × ℝ × ℝ → ℝ} {B C E : ℝ → ℝ}
    (h : IsHTrajectory R_B R_C R_E B C E) :
    Tendsto C atTop (𝓝 0) ∧ Tendsto E atTop (𝓝 0) :=
  tendsto_zero_of_isHStarTrajectory h.isHStarTrajectory

end HStarCollapse

end Papers.arxiv_1908_02870

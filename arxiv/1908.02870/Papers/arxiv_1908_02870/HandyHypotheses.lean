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

public import Papers.arxiv_1908_02870.Handy
public import Papers.arxiv_1908_02870.TrappingRegion

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Biomass Decay and Trapping Hypotheses for the HANDY* Model

This module formalizes the intermediate lemmas from Section 5 of Naghmeh
Akhavan and James A. Yorke, *Population collapse in Elite-dominated societies: A differential
equations model without differential equations* (`arXiv:1908.02870v1`, `main.tex`),
needed to verify that HANDY* trajectories satisfy the
equationless `H*` hypotheses:

1. **Three birds with one stone (Lemma 7, `Eqs. (5.10)–(5.11)`)**:
   for $Y(t) := (C(t) + E(t))\frac{\sigma}{\xi_2 - \xi_1} + B_{Stor}(t)$ and
   $\hat\varepsilon := \min(|\xi_1|, \inf \varepsilon) > 0$, every HANDY* trajectory satisfies
   $Y'(t) \le H(t) - \hat\varepsilon Y(t)$, so $H(t) \to 0$ implies $B_{Stor}(t), E(t), C(t) \to 0$.
2. **Truncated Lipschitz criterion (`lipschitz_min_one_of_deriv_le_on_le_one`)**: a $C^1$ function
   whose derivative is bounded by $M$ on $\{f \le 1\}$ renders $t \mapsto \min(1, f(t))$
   $M$-Lipschitz on $[0, \infty)$.
3. **Verification of `H₄` and `H₅` (`handyStar_isH4`, `handyStar_isH5`)**: total food $B = B_{Env}
   + B_{Stor}$ satisfies `IsH4` (using the sharp bound $x(1 - x/\lambda) \le \lambda / 4$ rather
   than the source's misstated $(\lambda / 2)^2$; see `README.md`) and `IsH5`.

## Main declarations

* `Papers.arxiv_1908_02870.handyStar_three_birds`.
* `Papers.arxiv_1908_02870.lipschitz_min_one_of_deriv_le_on_le_one`.
* `Papers.arxiv_1908_02870.handyStar_isH4`, `Papers.arxiv_1908_02870.handyStar_isH5`.

## Source correspondence

* `Eqs. (5.10)–(5.11)`, Lemma 7 (`lines 506–565`):
  `handyStar_three_birds`.
* Proof of Theorem 6, `(HANDY* => H₄)` and `(HANDY* => H₅)` (`lines 589–630`):
  `handyStar_isH4`, `handyStar_isH5`.

## Formalization Notes

See `README.md` (`## Formalization Notes`) and `ErrataAndDiscussion.lean`
(`h4_quadratic_max_counterexample`) for the Section 5 quadratic upper bound
$(\lambda / 2)^2$ vs $\lambda / 4$ (`lines 601–607`).
-/

@[expose] public section

open Filter Metric Set Topology

namespace Papers.arxiv_1908_02870

section HandyHypotheses

private lemma hasDerivWithinAt_of_contDiffOn {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) : HasDerivWithinAt f (derivWithin f (Ici 0) t) (Ici 0) t :=
  ((hf.differentiableOn one_ne_zero) t ht).hasDerivWithinAt

/-- **Lemma 7 ("Three birds with one stone")** (`Eqs. (5.10)–(5.11)`):
for $Y(t) := (C(t) + E(t))\frac{\sigma}{\xi_2 - \xi_1} + B_{Stor}(t)$ and
$\hat\varepsilon := \min(|\xi_1|, \inf \varepsilon)$, every HANDY* trajectory satisfies
$\hat\varepsilon > 0$ and $Y'(t) \le H(t) - \hat\varepsilon Y(t)$ for all $t \ge 0$; hence
$H(t) \to 0$ implies $B_{Stor}(t), E(t), C(t) \to 0$ as $t \to \infty$. -/
theorem handyStar_three_birds {lam gam eps rho nu kap : ℝ → ℝ} {sigma xi1 xi2 : ℝ}
    {BEnv BStor C E : ℝ → ℝ}
    (hp : IsHandyStarParams lam gam eps rho nu kap sigma xi1 xi2)
    (htraj : IsHandyStarTrajectory lam gam eps rho nu kap sigma xi1 xi2 BEnv BStor C E) :
    let Y : ℝ → ℝ := fun t ↦ (C t + E t) * (sigma / (xi2 - xi1)) + BStor t
    let epsHat : ℝ := min (-xi1) (sInf (eps '' Ici 0))
    0 < epsHat ∧
      (∀ t ≥ 0, derivWithin Y (Ici 0) t ≤ nu t * BEnv t * C t - epsHat * Y t) ∧
      (Tendsto (fun t ↦ nu t * BEnv t * C t) atTop (𝓝 0) →
        Tendsto BStor atTop (𝓝 0) ∧ Tendsto E atTop (𝓝 0) ∧ Tendsto C atTop (𝓝 0)) := by
  intro Y epsHat
  have hBStor_cd := htraj.contDiffOn_BStor
  have hC_cd := htraj.contDiffOn_C
  have hE_cd := htraj.contDiffOn_E
  have hnonneg := htraj.nonneg
  have hode := htraj.ode
  have hxi_diff : 0 < xi2 - xi1 := sub_pos.mpr (hp.xi1_neg.trans hp.xi2_pos)
  have hepsHat_pos : 0 < epsHat := lt_min (neg_pos.mpr hp.xi1_neg) hp.inf_eps_pos
  have hY_deriv : ∀ t ≥ 0, HasDerivWithinAt Y
      ((derivWithin C (Ici 0) t + derivWithin E (Ici 0) t) * (sigma / (xi2 - xi1)) +
        derivWithin BStor (Ici 0) t) (Ici 0) t := fun t ht ↦ by
    have hCd := hasDerivWithinAt_of_contDiffOn hC_cd ht
    have hEd := hasDerivWithinAt_of_contDiffOn hE_cd ht
    have hBd := hasDerivWithinAt_of_contDiffOn hBStor_cd ht
    exact ((hCd.add hEd).mul_const (sigma / (xi2 - xi1))).add hBd
  have hineq : ∀ t ≥ 0, derivWithin Y (Ici 0) t ≤ nu t * BEnv t * C t - epsHat * Y t :=
      fun t ht ↦ by
    rw [(hY_deriv t ht).derivWithin (uniqueDiffOn_Ici 0 t ht)]
    have hod := hode t ht
    have hn := hnonneg t ht
    let Zt := handyZ (rho t) (kap t) (BStor t) (C t) (E t)
    have hZ_nn : 0 ≤ Zt := by
      dsimp [Zt]
      rw [handyZ_def]
      exact div_nonneg (div_nonneg hn.2.1 (hp.rho_pos ht).le)
        (add_nonneg hn.2.2.1 (mul_nonneg (zero_le_one.trans (hp.one_lt_kap ht).le) hn.2.2.2))
    have hmin_kap : min 1 (kap t * Zt) ≤ kap t * min 1 Zt := by
      have h1 : min 1 (kap t * Zt) ≤ min (kap t) (kap t * Zt) :=
        min_le_min (hp.one_lt_kap ht).le le_rfl
      have h2 : min (kap t) (kap t * Zt) = kap t * min 1 Zt := by
        rw [mul_min_of_nonneg _ _ (zero_le_one.trans (hp.one_lt_kap ht).le), mul_one]
      exact h1.trans_eq h2
    have hCE_sum : derivWithin C (Ici 0) t + derivWithin E (Ici 0) t ≤
        (C t + E t) * xi1 + (xi2 - xi1) * (min 1 Zt * (C t + kap t * E t)) := by
      rw [hod.2.2.1, hod.2.2.2, handyG_def, handyG_def]
      change (xi1 + (xi2 - xi1) * min 1 Zt) * C t +
          (xi1 + (xi2 - xi1) * min 1 (kap t * Zt)) * E t ≤ _
      have hmul : min 1 (kap t * Zt) * E t ≤ (kap t * min 1 Zt) * E t :=
        mul_le_mul_of_nonneg_right hmin_kap hn.2.2.2
      nlinarith [hxi_diff]
    have hF_bd : (xi2 - xi1) * (min 1 Zt * (C t + kap t * E t)) * (sigma / (xi2 - xi1)) ≤
        handyF sigma (rho t) (kap t) (BStor t) (C t) (E t) := by
      have hsc : (xi2 - xi1) * (min 1 Zt * (C t + kap t * E t)) * (sigma / (xi2 - xi1)) =
          sigma * (C t + kap t * E t) * min 1 Zt := by
        field_simp [hxi_diff.ne']
      rw [hsc]
      rcases (add_nonneg hn.2.2.1 (mul_nonneg (zero_le_one.trans (hp.one_lt_kap ht).le)
          hn.2.2.2)).eq_or_lt with h0 | hden_pos
      · have hkapE_nn : 0 ≤ kap t * E t :=
          mul_nonneg (zero_le_one.trans (hp.one_lt_kap ht).le) hn.2.2.2
        have hC0 : C t = 0 := by linarith [hn.2.2.1, hkapE_nn]
        have hE0 : E t = 0 := by
          have hkE0 : kap t * E t = 0 := by linarith
          exact (mul_eq_zero.mp hkE0).resolve_left (zero_lt_one.trans (hp.one_lt_kap ht)).ne'
        rw [hC0, hE0, handyF_def, mul_zero, add_zero, mul_zero, zero_mul]
        exact mul_nonneg hp.sigma_pos.le (le_min le_rfl (div_nonneg hn.2.1 (hp.rho_pos ht).le))
      · exact (handyF_eq_mul_min_one_handyZ hden_pos).ge
    have hS_le : (derivWithin C (Ici 0) t + derivWithin E (Ici 0) t) * (sigma / (xi2 - xi1)) ≤
        xi1 * ((C t + E t) * (sigma / (xi2 - xi1))) +
          handyF sigma (rho t) (kap t) (BStor t) (C t) (E t) := by
      calc (derivWithin C (Ici 0) t + derivWithin E (Ici 0) t) * (sigma / (xi2 - xi1))
          ≤ ((C t + E t) * xi1 + (xi2 - xi1) * (min 1 Zt * (C t + kap t * E t))) *
              (sigma / (xi2 - xi1)) :=
              mul_le_mul_of_nonneg_right hCE_sum (div_pos hp.sigma_pos hxi_diff).le
        _ = xi1 * ((C t + E t) * (sigma / (xi2 - xi1))) +
              (xi2 - xi1) * (min 1 Zt * (C t + kap t * E t)) * (sigma / (xi2 - xi1)) := by ring
        _ ≤ xi1 * ((C t + E t) * (sigma / (xi2 - xi1))) +
              handyF sigma (rho t) (kap t) (BStor t) (C t) (E t) := by linarith
    have heps_ge : epsHat ≤ eps t := (min_le_right _ _).trans (hp.inf_eps_le ht)
    have hxi_ge : epsHat ≤ -xi1 := min_le_left _ _
    have hS_nn : 0 ≤ (C t + E t) * (sigma / (xi2 - xi1)) :=
      mul_nonneg (add_nonneg hn.2.2.1 hn.2.2.2) (div_pos hp.sigma_pos hxi_diff).le
    have h1 : -eps t * BStor t ≤ -epsHat * BStor t :=
      mul_le_mul_of_nonneg_right (neg_le_neg heps_ge) hn.2.1
    have h2 : xi1 * ((C t + E t) * (sigma / (xi2 - xi1))) ≤
        -epsHat * ((C t + E t) * (sigma / (xi2 - xi1))) :=
      mul_le_mul_of_nonneg_right (by linarith) hS_nn
    rw [hod.2.1]
    dsimp [Y]
    linarith
  refine ⟨hepsHat_pos, hineq, fun hH_lim ↦ ?_⟩
  have hY_cont : ContinuousOn Y (Ici 0) :=
    ((hC_cd.continuousOn.add hE_cd.continuousOn).mul continuousOn_const).add hBStor_cd.continuousOn
  have hY_nn : ∀ t ≥ 0, 0 ≤ Y t := fun t ht ↦
    add_nonneg (mul_nonneg (add_nonneg (hnonneg t ht).2.2.1 (hnonneg t ht).2.2.2)
      (div_pos hp.sigma_pos hxi_diff).le) (hnonneg t ht).2.1
  have hY_lim : Tendsto Y atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨T₀, hT₀⟩ := (Metric.tendsto_atTop.mp hH_lim) (η * epsHat / 2)
      (by positivity)
    let T : ℝ := max T₀ 0
    have hT_nonneg : 0 ≤ T := le_max_right _ _
    have hH_bd : ∀ t ≥ T, nu t * BEnv t * C t ≤ η * epsHat / 2 := fun t ht ↦ by
      have ht0 : T₀ ≤ t := (le_max_left _ _).trans ht
      have hdist := hT₀ t ht0
      rw [Real.dist_eq, sub_zero] at hdist
      exact (le_abs_self _).trans hdist.le
    have hY_le : ∀ t ≥ T, Y t ≤ Y T * Real.exp (-epsHat * (t - T)) + η / 2 := fun t ht ↦ by
      have h1 := ODE.le_affine_exp_of_hasDerivWithinAt_le (c := η * epsHat / 2) hepsHat_pos
        (hY_cont.mono (Ici_subset_Ici.mpr hT_nonneg))
        (fun s hs ↦ (hY_deriv s (hT_nonneg.trans hs)).mono
          (Ici_subset_Ici.mpr (hT_nonneg.trans hs)))
        (fun s hs ↦ by
          have hs0 : 0 ≤ s := hT_nonneg.trans hs
          have hineq_s := hineq s hs0
          rw [(hY_deriv s hs0).derivWithin (uniqueDiffOn_Ici 0 s hs0)] at hineq_s
          calc (derivWithin C (Ici 0) s + derivWithin E (Ici 0) s) * (sigma / (xi2 - xi1)) +
                derivWithin BStor (Ici 0) s
              ≤ nu s * BEnv s * C s - epsHat * Y s := hineq_s
            _ ≤ -epsHat * Y s + η * epsHat / 2 := by linarith [hH_bd s hs])
        ht
      have hcoef : (η * epsHat / 2) / epsHat = η / 2 := by
        field_simp [hepsHat_pos.ne']
      have hexp_pos : 0 < Real.exp (-epsHat * (t - T)) := Real.exp_pos _
      have hone_sub : 1 - Real.exp (-epsHat * (t - T)) ≤ 1 := by linarith
      rw [hcoef] at h1
      nlinarith
    have hexp_lim : Tendsto (fun t ↦ Y T * Real.exp (-epsHat * (t - T))) atTop (𝓝 0) := by
      have hsub : Tendsto (fun t : ℝ ↦ t - T) atTop atTop := by
        simpa only [sub_eq_add_neg, id_eq] using
          Filter.tendsto_atTop_add_const_right atTop (-T) tendsto_id
      have hexp := Real.tendsto_exp_atBot.comp
        (hsub.const_mul_atTop_of_neg (neg_lt_zero.mpr hepsHat_pos))
      simpa only [mul_zero, Function.comp_def] using hexp.const_mul (Y T)
    obtain ⟨T₁, hT₁⟩ := (Metric.tendsto_atTop.mp hexp_lim) (η / 2) (half_pos hη)
    refine ⟨max T T₁, fun t ht ↦ ?_⟩
    have htT : T ≤ t := (le_max_left _ _).trans ht
    have htT1 : T₁ ≤ t := (le_max_right _ _).trans ht
    have hY0 : 0 ≤ Y t := hY_nn t (hT_nonneg.trans htT)
    have hYT_nn : 0 ≤ Y T * Real.exp (-epsHat * (t - T)) :=
      mul_nonneg (hY_nn T hT_nonneg) (Real.exp_pos _).le
    have hdist1 : Y T * Real.exp (-epsHat * (t - T)) < η / 2 := by
      have hd := hT₁ t htT1
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg hYT_nn] at hd
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hY0]
    linarith [hY_le t htT]
  have hBStor_lim : Tendsto BStor atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hY_lim
      (eventually_ge_atTop 0 |>.mono fun t ht ↦ (hnonneg t ht).2.1)
      (eventually_ge_atTop 0 |>.mono fun t ht ↦ by
        have hS_nn : 0 ≤ (C t + E t) * (sigma / (xi2 - xi1)) :=
          mul_nonneg (add_nonneg (hnonneg t ht).2.2.1 (hnonneg t ht).2.2.2)
            (div_pos hp.sigma_pos hxi_diff).le
        dsimp [Y]; linarith)
  let cInv : ℝ := (xi2 - xi1) / sigma
  have hcInv_pos : 0 ≤ cInv := (div_pos hxi_diff hp.sigma_pos).le
  have hScaled_lim : Tendsto (fun t ↦ cInv * Y t) atTop (𝓝 0) := by
    simpa only [mul_zero] using hY_lim.const_mul cInv
  have hE_lim : Tendsto E atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hScaled_lim
      (eventually_ge_atTop 0 |>.mono fun t ht ↦ (hnonneg t ht).2.2.2)
      (eventually_ge_atTop 0 |>.mono fun t ht ↦ by
        have hc : cInv * Y t = C t + E t + cInv * BStor t := by
          dsimp [cInv, Y]; field_simp [hp.sigma_pos.ne', hxi_diff.ne']
        rw [hc]
        linarith [(hnonneg t ht).2.2.1, mul_nonneg hcInv_pos (hnonneg t ht).2.1])
  have hC_lim : Tendsto C atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hScaled_lim
      (eventually_ge_atTop 0 |>.mono fun t ht ↦ (hnonneg t ht).2.2.1)
      (eventually_ge_atTop 0 |>.mono fun t ht ↦ by
        have hc : cInv * Y t = C t + E t + cInv * BStor t := by
          dsimp [cInv, Y]; field_simp [hp.sigma_pos.ne', hxi_diff.ne']
        rw [hc]
        linarith [(hnonneg t ht).2.2.2, mul_nonneg hcInv_pos (hnonneg t ht).2.1])
  exact ⟨hBStor_lim, hE_lim, hC_lim⟩

/-- If $f$ is continuous and differentiable on $[0, \infty)$ with $|f'(t)| \le M$ whenever
$f(t) \le 1$, then $t \mapsto \min(1, f(t))$ is $M$-Lipschitz on $[0, \infty)$. -/
theorem lipschitz_min_one_of_deriv_le_on_le_one {f f' : ℝ → ℝ} {M : ℝ}
    (hf : ContinuousOn f (Ici 0)) (hd : ∀ t ≥ 0, HasDerivWithinAt f (f' t) (Ici 0) t)
    (hM0 : 0 ≤ M) (hbd : ∀ t ≥ 0, f t ≤ 1 → |f' t| ≤ M) :
    ∀ s ≥ 0, ∀ t ≥ 0, |min 1 (f t) - min 1 (f s)| ≤ M * |t - s| := by
  have hfwd : ∀ a b : ℝ, 0 ≤ a → a ≤ b → min 1 (f b) - min 1 (f a) ≤ M * (b - a) := by
    intro a b ha hab
    rcases le_or_gt (min 1 (f b)) (min 1 (f a)) with hle | hlt
    · have : 0 ≤ M * (b - a) := mul_nonneg hM0 (sub_nonneg.mpr hab)
      linarith
    · have hfa_lt : f a < 1 := by
        by_contra hge
        have h1 : min 1 (f a) = 1 := min_eq_left (not_lt.mp hge)
        linarith [min_le_left (1 : ℝ) (f b)]
      have hmin_a : min 1 (f a) = f a := min_eq_right hfa_lt.le
      let S : Set ℝ := {r ∈ Icc a b | 1 ≤ f r}
      by_cases hS : S.Nonempty
      · have hS_closed : IsClosed S :=
          (hf.mono (Icc_subset_Ici_self.trans
            (Ici_subset_Ici.mpr ha))).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
        let u : ℝ := sInf S
        have hu_mem : u ∈ S := hS_closed.csInf_mem hS ⟨a, fun _ hr ↦ hr.1.1⟩
        have ha_lt_u : a < u := lt_of_le_of_ne hu_mem.1.1 (fun h ↦ by linarith [h ▸ hu_mem.2])
        have hfu_eq : f u = 1 := by
          rcases hu_mem.2.eq_or_lt with h1 | hgt
          · exact h1.symm
          · have hivt : (1 : ℝ) ∈ f '' Icc a u :=
              isPreconnected_Icc.intermediate_value (left_mem_Icc.mpr ha_lt_u.le)
                (right_mem_Icc.mpr ha_lt_u.le)
                (hf.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ha))) ⟨hfa_lt.le, hgt.le⟩
            obtain ⟨w, hw, hfw⟩ := hivt
            have hwS : w ∈ S := ⟨⟨hw.1, hw.2.trans hu_mem.1.2⟩, hfw.ge⟩
            have hu_le : u ≤ w := csInf_le ⟨a, fun _ hr ↦ hr.1.1⟩ hwS
            have heq : w = u := le_antisymm hw.2 hu_le
            linarith [heq ▸ hfw]
        have hmvt : f u - f a ≤ M * (u - a) := by
          have hsub : Icc a u ⊆ Ici 0 := Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ha)
          have hnorm : ∀ r ∈ Ico a u, ‖f' r‖ ≤ M := fun r hr ↦ by
            have hr_lt : f r < 1 := by
              by_contra h1
              exact (not_le_of_gt hr.2)
                (csInf_le ⟨a, fun _ hs ↦ hs.1.1⟩ ⟨⟨hr.1, hr.2.le.trans hu_mem.1.2⟩, not_lt.mp h1⟩)
            rw [Real.norm_eq_abs]
            exact hbd r (ha.trans hr.1) hr_lt.le
          have hmv := (convex_Icc a u).norm_image_sub_le_of_norm_hasDerivWithin_le (C := M)
            (fun r hr ↦ (hd r (hsub hr)).mono hsub)
            (fun r hr ↦ by
              rcases hr.2.eq_or_lt with hr_eq | hlt'
              · rw [Real.norm_eq_abs]; exact hbd r (hsub hr) (hr_eq ▸ hfu_eq).le
              · exact hnorm r ⟨hr.1, hlt'⟩)
            (left_mem_Icc.mpr ha_lt_u.le) (right_mem_Icc.mpr ha_lt_u.le)
          simp only [Real.norm_eq_abs] at hmv
          rw [abs_of_pos (sub_pos.mpr ha_lt_u)] at hmv
          exact (le_abs_self (f u - f a)).trans hmv
        calc min 1 (f b) - min 1 (f a) ≤ 1 - f a := by linarith [min_le_left (1 : ℝ) (f b)]
          _ = f u - f a := by rw [hfu_eq]
          _ ≤ M * (u - a) := hmvt
          _ ≤ M * (b - a) := mul_le_mul_of_nonneg_left (by linarith [hu_mem.1.2]) hM0
      · have hle1 : ∀ r ∈ Icc a b, f r ≤ 1 := fun r hr ↦ by
          by_contra hgt
          exact hS ⟨r, hr, (not_le.mp hgt).le⟩
        have hsub : Icc a b ⊆ Ici 0 := Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ha)
        have hmv := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le (C := M)
          (fun r hr ↦ (hd r (hsub hr)).mono hsub)
          (fun r hr ↦ by rw [Real.norm_eq_abs]; exact hbd r (hsub hr) (hle1 r hr))
          (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
        simp only [Real.norm_eq_abs] at hmv
        rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hmv
        have hmvt : f b - f a ≤ M * (b - a) := (le_abs_self (f b - f a)).trans hmv
        calc min 1 (f b) - min 1 (f a) ≤ f b - f a := by linarith [min_le_right (1 : ℝ) (f b)]
          _ ≤ M * (b - a) := hmvt
  have hbwd : ∀ a b : ℝ, 0 ≤ a → a ≤ b → min 1 (f a) - min 1 (f b) ≤ M * (b - a) := by
    intro a b ha hab
    rcases le_or_gt (min 1 (f a)) (min 1 (f b)) with hle | hlt
    · have : 0 ≤ M * (b - a) := mul_nonneg hM0 (sub_nonneg.mpr hab)
      linarith
    · have hfb_lt : f b < 1 := by
        by_contra hge
        have h1 : min 1 (f b) = 1 := min_eq_left (not_lt.mp hge)
        linarith [min_le_left (1 : ℝ) (f a)]
      have hmin_b : min 1 (f b) = f b := min_eq_right hfb_lt.le
      let S : Set ℝ := {r ∈ Icc a b | 1 ≤ f r}
      by_cases hS : S.Nonempty
      · have hS_closed : IsClosed S :=
          (hf.mono (Icc_subset_Ici_self.trans
            (Ici_subset_Ici.mpr ha))).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
        let v : ℝ := sSup S
        have hv_mem : v ∈ S := hS_closed.csSup_mem hS ⟨b, fun _ hr ↦ hr.1.2⟩
        have hv_lt_b : v < b := lt_of_le_of_ne hv_mem.1.2 (fun h ↦ by linarith [h ▸ hv_mem.2])
        have hfv_eq : f v = 1 := by
          rcases hv_mem.2.eq_or_lt with h1 | hgt
          · exact h1.symm
          · have hivt : (1 : ℝ) ∈ f '' Icc v b :=
              isPreconnected_Icc.intermediate_value (right_mem_Icc.mpr hv_lt_b.le)
                (left_mem_Icc.mpr hv_lt_b.le)
                (hf.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (ha.trans hv_mem.1.1))))
                ⟨hfb_lt.le, hgt.le⟩
            obtain ⟨w, hw, hfw⟩ := hivt
            have hwS : w ∈ S := ⟨⟨hv_mem.1.1.trans hw.1, hw.2⟩, hfw.ge⟩
            have hw_le : w ≤ v := le_csSup ⟨b, fun _ hr ↦ hr.1.2⟩ hwS
            have heq : w = v := le_antisymm hw_le hw.1
            linarith [heq ▸ hfw]
        have hmvt : f v - f b ≤ M * (b - v) := by
          have hsub : Icc v b ⊆ Ici 0 :=
            Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (ha.trans hv_mem.1.1))
          have hmv := (convex_Icc v b).norm_image_sub_le_of_norm_hasDerivWithin_le (C := M)
            (fun r hr ↦ (hd r (hsub hr)).mono hsub)
            (fun r hr ↦ by
              rcases hr.1.eq_or_lt with hr_eq | hgt'
              · rw [Real.norm_eq_abs]; exact hbd r (hsub hr) (hr_eq ▸ hfv_eq.symm ▸ le_rfl)
              · have hr_lt : f r < 1 := by
                  by_contra h1
                  exact (not_le_of_gt hgt')
                    (le_csSup ⟨b, fun _ hs ↦ hs.1.2⟩
                      ⟨⟨hv_mem.1.1.trans hr.1, hr.2⟩, not_lt.mp h1⟩)
                rw [Real.norm_eq_abs]; exact hbd r (hsub hr) hr_lt.le)
            (right_mem_Icc.mpr hv_lt_b.le) (left_mem_Icc.mpr hv_lt_b.le)
          have heq : |v - b| = b - v := by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hv_lt_b)]
          simp only [Real.norm_eq_abs, heq] at hmv
          exact (le_abs_self (f v - f b)).trans hmv
        calc min 1 (f a) - min 1 (f b) ≤ 1 - f b := by linarith [min_le_left (1 : ℝ) (f a)]
          _ = f v - f b := by rw [hfv_eq]
          _ ≤ M * (b - v) := hmvt
          _ ≤ M * (b - a) := mul_le_mul_of_nonneg_left (by linarith [hv_mem.1.1]) hM0
      · have hle1 : ∀ r ∈ Icc a b, f r ≤ 1 := fun r hr ↦ by
          by_contra hgt
          exact hS ⟨r, hr, (not_le.mp hgt).le⟩
        have hsub : Icc a b ⊆ Ici 0 := Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ha)
        have hmv := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le (C := M)
          (fun r hr ↦ (hd r (hsub hr)).mono hsub)
          (fun r hr ↦ by rw [Real.norm_eq_abs]; exact hbd r (hsub hr) (hle1 r hr))
          (right_mem_Icc.mpr hab) (left_mem_Icc.mpr hab)
        have heq : |a - b| = b - a := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
        simp only [Real.norm_eq_abs, heq] at hmv
        have hmvt : f a - f b ≤ M * (b - a) := (le_abs_self (f a - f b)).trans hmv
        calc min 1 (f a) - min 1 (f b) ≤ f a - f b := by linarith [min_le_right (1 : ℝ) (f a)]
          _ ≤ M * (b - a) := hmvt
  intro s hs t ht
  rcases le_total s t with hst | hts
  · rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    exact abs_le.mpr ⟨by linarith [hbwd s t hs hst], hfwd s t hs hst⟩
  · rw [abs_sub_comm (min 1 (f t)) (min 1 (f s)), abs_sub_comm t s,
      abs_of_nonneg (sub_nonneg.mpr hts)]
    exact abs_le.mpr ⟨by linarith [hbwd t s ht hts], hfwd t s ht hts⟩

/-- Verification of `H₄` (`lines 592–615`) for total food $B = B_{Env} + B_{Stor}$ along any
HANDY* trajectory. Uses the sharp upper bound $B_{Env}(1 - B_{Env}/\lambda) \le \lambda / 4$
instead of the source's misstated $(\lambda / 2)^2$. -/
theorem handyStar_isH4 {lam gam eps rho nu kap : ℝ → ℝ} {sigma xi1 xi2 : ℝ}
    {BEnv BStor C E : ℝ → ℝ}
    (hp : IsHandyStarParams lam gam eps rho nu kap sigma xi1 xi2)
    (htraj : IsHandyStarTrajectory lam gam eps rho nu kap sigma xi1 xi2 BEnv BStor C E) :
    IsH4 (fun t ↦ BEnv t + BStor t) := by
  rw [isH4_def]
  have hBE_cd := htraj.contDiffOn_BEnv
  have hBS_cd := htraj.contDiffOn_BStor
  have hnonneg := htraj.nonneg
  have hode := htraj.ode
  obtain ⟨M, hM⟩ := hp.bounds
  have hM0 : 0 ≤ M := (abs_nonneg (lam 0)).trans (hM 0 le_rfl).1
  let B₄ : ℝ := max (M * M / sInf (eps '' Ici 0)) (4 * M) + 1
  have hB₄_pos : 0 < B₄ := by
    have h1 : 0 ≤ M * M / sInf (eps '' Ici 0) :=
      div_nonneg (mul_nonneg hM0 hM0) hp.inf_eps_pos.le
    have h2 : 0 ≤ 4 * M := mul_nonneg (by norm_num) hM0
    linarith [le_max_left (M * M / sInf (eps '' Ici 0)) (4 * M)]
  refine ⟨B₄, hB₄_pos, fun t ht hB_ge ↦ ?_⟩
  have hBd : HasDerivWithinAt (fun s ↦ BEnv s + BStor s)
      (derivWithin BEnv (Ici 0) t + derivWithin BStor (Ici 0) t) (Ici 0) t :=
    (hasDerivWithinAt_of_contDiffOn hBE_cd ht).add (hasDerivWithinAt_of_contDiffOn hBS_cd ht)
  rw [hBd.derivWithin (uniqueDiffOn_Ici 0 t ht), (hode t ht).1, (hode t ht).2.1]
  have hn := hnonneg t ht
  have hF_nn : 0 ≤ handyF sigma (rho t) (kap t) (BStor t) (C t) (E t) := by
    rw [handyF_def]
    exact mul_nonneg hp.sigma_pos.le
      (le_min (add_nonneg hn.2.2.1 (mul_nonneg (zero_le_one.trans (hp.one_lt_kap ht).le)
        hn.2.2.2)) (div_nonneg hn.2.1 (hp.rho_pos ht).le))
  have hm := hM t ht
  have hgam_le : gam t ≤ M := (le_abs_self _).trans hm.2.1
  have hlam_le : lam t ≤ M := (le_abs_self _).trans hm.1
  have heps_ge : sInf (eps '' Ici 0) ≤ eps t := hp.inf_eps_le ht
  rcases le_or_gt ((BEnv t + BStor t) / 2) (BStor t) with hcase | hcase
  · have hquad : BEnv t * (1 - BEnv t / lam t) ≤ lam t / 4 := by
      have hlam_pos := hp.lam_pos ht
      have hsq : 0 ≤ (BEnv t - lam t / 2) ^ 2 := sq_nonneg _
      have heq : BEnv t * (1 - BEnv t / lam t) =
          lam t / 4 - (BEnv t - lam t / 2) ^ 2 / lam t := by
        field_simp [hlam_pos.ne']
        ring
      rw [heq]
      linarith [div_nonneg hsq hlam_pos.le]
    have hQ_le : handyQ (gam t) (lam t) (BEnv t) ≤ M * M / 4 := by
      rw [handyQ_def, mul_assoc]
      calc gam t * (BEnv t * (1 - BEnv t / lam t))
          ≤ gam t * (lam t / 4) := mul_le_mul_of_nonneg_left hquad (hp.gam_pos ht).le
        _ ≤ M * (M / 4) :=
            mul_le_mul hgam_le (by linarith) (div_nonneg (hp.lam_pos ht).le (by norm_num)) hM0
        _ = M * M / 4 := by ring
    have hepsB : (sInf (eps '' Ici 0) / 2) * B₄ ≤ eps t * BStor t := by
      have hhalf : B₄ / 2 ≤ BStor t := by linarith
      calc (sInf (eps '' Ici 0) / 2) * B₄ = sInf (eps '' Ici 0) * (B₄ / 2) := by ring
        _ ≤ eps t * BStor t := mul_le_mul heps_ge hhalf (by linarith) (hp.eps_pos ht).le
    have hlt_eps : M * M / 4 < (sInf (eps '' Ici 0) / 2) * B₄ := by
      have hB4_bd : M * M / sInf (eps '' Ici 0) + 1 ≤ B₄ := by
        dsimp [B₄]; linarith [le_max_left (M * M / sInf (eps '' Ici 0)) (4 * M)]
      have h1 : M * M / 2 + sInf (eps '' Ici 0) / 2 ≤ (sInf (eps '' Ici 0) / 2) * B₄ := by
        calc M * M / 2 + sInf (eps '' Ici 0) / 2
            = (sInf (eps '' Ici 0) / 2) * (M * M / sInf (eps '' Ici 0) + 1) := by
                field_simp [hp.inf_eps_pos.ne']
          _ ≤ (sInf (eps '' Ici 0) / 2) * B₄ :=
                mul_le_mul_of_nonneg_left hB4_bd (by linarith [hp.inf_eps_pos])
      have hMM : 0 ≤ M * M := mul_nonneg hM0 hM0
      linarith [hp.inf_eps_pos]
    linarith
  · have h4M_le : 4 * lam t ≤ B₄ := by
      have h4 : 4 * M + 1 ≤ B₄ := by
        dsimp [B₄]; linarith [le_max_right (M * M / sInf (eps '' Ici 0)) (4 * M)]
      linarith
    have hBE_ge : 2 * lam t ≤ BEnv t := by linarith
    have h1_sub : 1 - BEnv t / lam t ≤ -1 := by
      have hdiv : 2 ≤ BEnv t / lam t := (le_div_iff₀ (hp.lam_pos ht)).mpr (by linarith)
      linarith
    have hQ_neg : handyQ (gam t) (lam t) (BEnv t) < 0 := by
      rw [handyQ_def]
      have hBEnv_pos : 0 < BEnv t := lt_of_lt_of_le (mul_pos two_pos (hp.lam_pos ht)) hBE_ge
      have h1 : gam t * BEnv t * (1 - BEnv t / lam t) ≤ -(gam t * BEnv t) := by
        nlinarith [mul_pos (hp.gam_pos ht) hBEnv_pos]
      linarith [mul_pos (hp.gam_pos ht) hBEnv_pos]
    have heps_nn : 0 ≤ eps t * BStor t := mul_nonneg (hp.eps_pos ht).le hn.2.1
    linarith

/-- Verification of `H₅` (`lines 617–630`) along any HANDY* trajectory. -/
theorem handyStar_isH5 {lam gam eps rho nu kap : ℝ → ℝ} {sigma xi1 xi2 : ℝ}
    {BEnv BStor C E : ℝ → ℝ}
    (hp : IsHandyStarParams lam gam eps rho nu kap sigma xi1 xi2)
    (htraj : IsHandyStarTrajectory lam gam eps rho nu kap sigma xi1 xi2 BEnv BStor C E) :
    IsH5 (fun t ↦ BEnv t + BStor t) C E := by
  rw [isH5_def]
  have hnonneg := htraj.nonneg
  have hode := htraj.ode
  obtain ⟨M, hM⟩ := hp.bounds
  have hM0 : 0 ≤ M := (abs_nonneg (kap 0)).trans (hM 0 le_rfl).2.2.2.2.2.1
  have hxi_diff : 0 < xi2 - xi1 := sub_pos.mpr (hp.xi1_neg.trans hp.xi2_pos)
  let zeta : ℝ := -xi1 / (xi2 - xi1)
  have hzeta_pos : 0 < zeta := div_pos (neg_pos.mpr hp.xi1_neg) hxi_diff
  intro B₄ hB₄_pos
  let C₅ : ℝ := M * B₄ / (zeta * sInf (rho '' Ici 0)) + 1
  have hC₅_pos : 0 < C₅ := by
    have hnn : 0 ≤ M * B₄ / (zeta * sInf (rho '' Ici 0)) :=
      div_nonneg (mul_nonneg hM0 hB₄_pos.le) (mul_nonneg hzeta_pos.le hp.inf_rho_pos.le)
    linarith
  refine ⟨C₅, hC₅_pos, fun t ht hB_le hCE_ge ↦ ?_⟩
  have hn := hnonneg t ht
  have hBS_le : BStor t ≤ B₄ := by linarith
  have hden_pos : 0 < C t + kap t * E t := by
    have h1 : C t + E t ≤ C t + kap t * E t := by
      nlinarith [hp.one_lt_kap ht, hn.2.2.2]
    linarith
  have hkap_le : kap t ≤ M := (le_abs_self _).trans (hM t ht).2.2.2.2.2.1
  have hrho_ge : sInf (rho '' Ici 0) ≤ rho t := hp.inf_rho_le ht
  have hkZ_le : kap t * handyZ (rho t) (kap t) (BStor t) (C t) (E t) ≤ zeta := by
    rw [handyZ_def]
    have hnum : kap t * (BStor t / rho t) ≤ M * B₄ / sInf (rho '' Ici 0) := by
      have h1 : BStor t / rho t ≤ B₄ / sInf (rho '' Ici 0) :=
        div_le_div₀ hB₄_pos.le hBS_le hp.inf_rho_pos hrho_ge
      calc kap t * (BStor t / rho t) ≤ M * (B₄ / sInf (rho '' Ici 0)) :=
            mul_le_mul hkap_le h1 (div_nonneg hn.2.1 (hp.rho_pos ht).le) hM0
        _ = M * B₄ / sInf (rho '' Ici 0) := by ring
    have hden_ge : M * B₄ / (zeta * sInf (rho '' Ici 0)) ≤ C t + kap t * E t := by
      have h1 : C₅ ≤ C t + kap t * E t := hCE_ge.trans (by nlinarith [hp.one_lt_kap ht, hn.2.2.2])
      dsimp [C₅] at h1
      linarith
    have hzeta_mul : M * B₄ / sInf (rho '' Ici 0) ≤ zeta * (C t + kap t * E t) := by
      calc M * B₄ / sInf (rho '' Ici 0) =
            zeta * (M * B₄ / (zeta * sInf (rho '' Ici 0))) := by
              field_simp [hzeta_pos.ne', hp.inf_rho_pos.ne']
        _ ≤ zeta * (C t + kap t * E t) := mul_le_mul_of_nonneg_left hden_ge hzeta_pos.le
    calc kap t * (BStor t / rho t / (C t + kap t * E t))
        = (kap t * (BStor t / rho t)) / (C t + kap t * E t) := by ring
      _ ≤ (zeta * (C t + kap t * E t)) / (C t + kap t * E t) :=
            div_le_div_of_nonneg_right hnum hden_pos.le |>.trans
              (div_le_div_of_nonneg_right hzeta_mul hden_pos.le)
      _ = zeta := mul_div_cancel_right₀ _ hden_pos.ne'
  have hZ_le : handyZ (rho t) (kap t) (BStor t) (C t) (E t) ≤ zeta := by
    have hZ_nn : 0 ≤ handyZ (rho t) (kap t) (BStor t) (C t) (E t) := by
      rw [handyZ_def]
      exact div_nonneg (div_nonneg hn.2.1 (hp.rho_pos ht).le) hden_pos.le
    nlinarith [hp.one_lt_kap ht]
  have hG_zeta : xi1 + (xi2 - xi1) * zeta = 0 := by
    dsimp [zeta]; field_simp [hxi_diff.ne']; ring
  have hGC_le : handyG xi1 xi2 (handyZ (rho t) (kap t) (BStor t) (C t) (E t)) ≤ 0 := by
    rw [handyG_def]
    calc xi1 + (xi2 - xi1) * min 1 (handyZ (rho t) (kap t) (BStor t) (C t) (E t))
        ≤ xi1 + (xi2 - xi1) * handyZ (rho t) (kap t) (BStor t) (C t) (E t) := by
            gcongr; exact min_le_right _ _
      _ ≤ xi1 + (xi2 - xi1) * zeta := by gcongr
      _ = 0 := hG_zeta
  have hGE_le : handyG xi1 xi2 (kap t * handyZ (rho t) (kap t) (BStor t) (C t) (E t)) ≤ 0 := by
    rw [handyG_def]
    calc xi1 + (xi2 - xi1) * min 1 (kap t * handyZ (rho t) (kap t) (BStor t) (C t) (E t))
        ≤ xi1 + (xi2 - xi1) * (kap t * handyZ (rho t) (kap t) (BStor t) (C t) (E t)) := by
            gcongr; exact min_le_right _ _
      _ ≤ xi1 + (xi2 - xi1) * zeta := by gcongr
      _ = 0 := hG_zeta
  rw [(hode t ht).2.2.1, (hode t ht).2.2.2]
  exact ⟨mul_nonpos_of_nonpos_of_nonneg hGC_le hn.2.2.1,
    mul_nonpos_of_nonpos_of_nonneg hGE_le hn.2.2.2⟩

end HandyHypotheses

end Papers.arxiv_1908_02870

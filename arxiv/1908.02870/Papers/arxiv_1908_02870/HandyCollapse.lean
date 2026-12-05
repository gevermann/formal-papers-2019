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

public import Papers.arxiv_1908_02870.HStarCollapse
public import Papers.arxiv_1908_02870.HandyHypotheses

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Population Collapse of Elite-Dominated HANDY* Trajectories

This module completes Section 5 (Theorem 6) of Naghmeh Akhavan and James A. Yorke,
*Population collapse in Elite-dominated societies: A differential equations model without
differential equations* (`arXiv:1908.02870v1`, `main.tex`), proving
that every Elite-dominated HANDY* trajectory $(B_{Env}, B_{Stor}, C, E)$ with positive initial
total food $B(0) = B_{Env}(0) + B_{Stor}(0) > 0$ and positive initial human populations
$C(0), E(0) > 0$ satisfies all five equationless hypotheses `H₁*`, `H₂*`, `H₃`, `H_B`, and `H_Z`
and therefore undergoes population collapse: $C(t) \to 0$ and $E(t) \to 0$ as $t \to \infty$.

## Main declarations

* `Papers.arxiv_1908_02870.isHStarTrajectory_of_isHandyStarTrajectory`: Theorem 6.

## Source correspondence

* Theorem 6 (`lines 490–495`, `581–653`):
  `isHStarTrajectory_of_isHandyStarTrajectory`.

## Formalization Notes

See `README.md` (`## Formalization Notes`) and `ErrataAndDiscussion.lean`
(`h4_quadratic_max_counterexample`) for the Section 5 quadratic upper bound
$(\lambda / 2)^2$ vs $\lambda / 4$ (`lines 601–607`).
-/

@[expose] public section

open Filter Metric Set Topology

namespace Papers.arxiv_1908_02870

section HandyCollapse

private lemma hasDerivWithinAt_of_contDiffOn {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) : HasDerivWithinAt f (derivWithin f (Ici 0) t) (Ici 0) t :=
  ((hf.differentiableOn one_ne_zero) t ht).hasDerivWithinAt

/-- **Theorem 6** (`lines 490–495`): every HANDY* trajectory
$(B_{Env}, B_{Stor}, C, E)$ with $B(0) = B_{Env}(0) + B_{Stor}(0) > 0$, $C(0) > 0$, and $E(0) > 0$
produces an H* trajectory $(B, C, E)$ and therefore collapses: $C(t) \to 0$ and $E(t) \to 0$
as $t \to \infty$. -/
theorem isHStarTrajectory_of_isHandyStarTrajectory {lam gam eps rho nu kap : ℝ → ℝ}
    {sigma xi1 xi2 : ℝ} {BEnv BStor C E : ℝ → ℝ}
    (hp : IsHandyStarParams lam gam eps rho nu kap sigma xi1 xi2)
    (htraj : IsHandyStarTrajectory lam gam eps rho nu kap sigma xi1 xi2 BEnv BStor C E)
    (hB0 : 0 < BEnv 0 + BStor 0) (hC0 : 0 < C 0) (hE0 : 0 < E 0) :
    IsHStarTrajectory (fun t ↦ BEnv t + BStor t) C E ∧
      Tendsto C atTop (𝓝 0) ∧ Tendsto E atTop (𝓝 0) := by
  have hpos := handyStar_pos_of_init hp htraj hB0 hC0 hE0
  have hBE_cd := htraj.contDiffOn_BEnv
  have hBS_cd := htraj.contDiffOn_BStor
  have hC_cd := htraj.contDiffOn_C
  have hE_cd := htraj.contDiffOn_E
  have hnonneg := htraj.nonneg
  have hode := htraj.ode
  let B : ℝ → ℝ := fun t ↦ BEnv t + BStor t
  have htraj3 : IsTrajectory B C E :=
    ⟨hpos, hBE_cd.add hBS_cd, hC_cd, hE_cd⟩
  have hxi_diff : 0 < xi2 - xi1 := sub_pos.mpr (hp.xi1_neg.trans hp.xi2_pos)
  let Z : ℝ → ℝ := fun t ↦ handyZ (rho t) (kap t) (BStor t) (C t) (E t)
  have hrateC : ∀ t ≥ 0, derivWithin C (Ici 0) t / C t = handyG xi1 xi2 (Z t) := fun t ht ↦ by
    rw [(hode t ht).2.2.1, mul_div_cancel_right₀ _ (hpos t ht).2.1.ne']
  have hrateE : ∀ t ≥ 0, derivWithin E (Ici 0) t / E t = handyG xi1 xi2 (kap t * Z t) :=
      fun t ht ↦ by
    rw [(hode t ht).2.2.2, mul_div_cancel_right₀ _ (hpos t ht).2.2.ne']
  have h1s : IsH1Star B C E := by
    rw [isH1Star_def]
    refine ⟨htraj3, fun ⟨M_x, hMx⟩ ↦ ?_⟩
    obtain ⟨M_p, hMp⟩ := hp.bounds
    have hMx0 : 0 ≤ M_x := (abs_nonneg (B 0)).trans (hMx 0 le_rfl).1
    have hMp0 : 0 ≤ M_p := (abs_nonneg (lam 0)).trans (hMp 0 le_rfl).1
    have hBE_bd : ∀ t ≥ 0, BEnv t ≤ M_x := fun t ht ↦ by
      have hBbd : B t ≤ M_x := (le_abs_self _).trans (hMx t ht).1
      linarith [(hnonneg t ht).2.1]
    have hBS_bd : ∀ t ≥ 0, BStor t ≤ M_x := fun t ht ↦ by
      have hBbd : B t ≤ M_x := (le_abs_self _).trans (hMx t ht).1
      linarith [(hnonneg t ht).1]
    have hC_bd : ∀ t ≥ 0, C t ≤ M_x := fun t ht ↦ (le_abs_self _).trans (hMx t ht).2.1
    have hE_bd : ∀ t ≥ 0, E t ≤ M_x := fun t ht ↦ (le_abs_self _).trans (hMx t ht).2.2
    have hG_bd : ∀ z : ℝ, 0 ≤ z → |handyG xi1 xi2 z| ≤ max (-xi1) xi2 := fun z hz ↦ by
      rw [handyG_def]
      have hmin0 : 0 ≤ min 1 z := le_min zero_le_one hz
      have hmin1 : min 1 z ≤ 1 := min_le_left 1 z
      have h1 : xi1 ≤ xi1 + (xi2 - xi1) * min 1 z := by linarith [mul_nonneg hxi_diff.le hmin0]
      have h2 : xi1 + (xi2 - xi1) * min 1 z ≤ xi2 := by nlinarith
      exact abs_le.mpr ⟨by linarith [le_max_left (-xi1) xi2], by linarith [le_max_right (-xi1) xi2]⟩
    let MG : ℝ := max (-xi1) xi2
    have hMG0 : 0 ≤ MG := (neg_pos.mpr hp.xi1_neg).le.trans (le_max_left _ _)
    have hZ_nn : ∀ t ≥ 0, 0 ≤ Z t := fun t ht ↦ by
      dsimp [Z]
      rw [handyZ_def]
      exact div_nonneg (div_nonneg (hnonneg t ht).2.1 (hp.rho_pos ht).le)
        (add_pos (hpos t ht).2.1
          (mul_pos (zero_lt_one.trans (hp.one_lt_kap ht)) (hpos t ht).2.2)).le
    have hDeriv_bd : ∃ MD : ℝ, ∀ t ≥ 0,
        |derivWithin B (Ici 0) t| ≤ MD ∧
        |derivWithin C (Ici 0) t| ≤ MD ∧
        |derivWithin E (Ici 0) t| ≤ MD := by
      let rMin := sInf (lam '' Ici 0)
      let MD1 : ℝ := M_p * M_x * (1 + M_x / rMin) + sigma * (M_x + M_p * M_x) + M_p * M_x
      let MD : ℝ := max MD1 (MG * M_x)
      refine ⟨MD, fun t ht ↦ ?_⟩
      have hn := hnonneg t ht
      have hmp := hMp t ht
      have hBd_eq : derivWithin B (Ici 0) t =
          handyQ (gam t) (lam t) (BEnv t) -
            handyF sigma (rho t) (kap t) (BStor t) (C t) (E t) - eps t * BStor t := by
        have hsum := ((hasDerivWithinAt_of_contDiffOn hBE_cd ht).fun_add
          (hasDerivWithinAt_of_contDiffOn hBS_cd ht)).derivWithin (uniqueDiffOn_Ici 0 t ht)
        change derivWithin B (Ici 0) t = _ at hsum
        rw [hsum, (hode t ht).1, (hode t ht).2.1]
        ring
      have hQ_abs : |handyQ (gam t) (lam t) (BEnv t)| ≤ M_p * M_x * (1 + M_x / rMin) := by
        rw [handyQ_def, abs_mul, abs_mul]
        have hgam_a : |gam t| ≤ M_p := hmp.2.1
        have hBE_a : |BEnv t| ≤ M_x := by rw [abs_of_nonneg hn.1]; exact hBE_bd t ht
        have hlam_ge : rMin ≤ lam t := hp.inf_lam_le ht
        have hdiv_le : BEnv t / lam t ≤ M_x / rMin :=
          div_le_div₀ hMx0 (hBE_bd t ht) hp.inf_lam_pos hlam_ge
        have h1_a : |1 - BEnv t / lam t| ≤ 1 + M_x / rMin := by
          have hnn_div : 0 ≤ BEnv t / lam t := div_nonneg hn.1 (hp.lam_pos ht).le
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        exact mul_le_mul (mul_le_mul hgam_a hBE_a (abs_nonneg _) hMp0) h1_a (abs_nonneg _)
          (mul_nonneg hMp0 hMx0)
      have hF_abs : |handyF sigma (rho t) (kap t) (BStor t) (C t) (E t)| ≤
          sigma * (M_x + M_p * M_x) := by
        rw [handyF_def, abs_of_nonneg (mul_nonneg hp.sigma_pos.le (le_min
          (add_nonneg hn.2.2.1 (mul_nonneg (zero_le_one.trans (hp.one_lt_kap ht).le) hn.2.2.2))
          (div_nonneg hn.2.1 (hp.rho_pos ht).le)))]
        have hmin_le : min (C t + kap t * E t) (BStor t / rho t) ≤ M_x + M_p * M_x := by
          refine (min_le_left _ _).trans ?_
          have hkapE : kap t * E t ≤ M_p * M_x :=
            mul_le_mul ((le_abs_self _).trans hmp.2.2.2.2.2.1) (hE_bd t ht) hn.2.2.2 hMp0
          linarith [hC_bd t ht]
        exact mul_le_mul_of_nonneg_left hmin_le hp.sigma_pos.le
      have heps_abs : |eps t * BStor t| ≤ M_p * M_x := by
        rw [abs_mul, abs_of_nonneg hn.2.1]
        exact mul_le_mul hmp.2.2.1 (hBS_bd t ht) hn.2.1 hMp0
      have hB_a : |derivWithin B (Ici 0) t| ≤ MD := by
        rw [hBd_eq]
        calc |handyQ (gam t) (lam t) (BEnv t) -
                handyF sigma (rho t) (kap t) (BStor t) (C t) (E t) - eps t * BStor t|
            ≤ |handyQ (gam t) (lam t) (BEnv t) -
                handyF sigma (rho t) (kap t) (BStor t) (C t) (E t)| + |eps t * BStor t| :=
                abs_sub _ _
          _ ≤ (|handyQ (gam t) (lam t) (BEnv t)| +
                |handyF sigma (rho t) (kap t) (BStor t) (C t) (E t)|) + |eps t * BStor t| :=
                add_le_add (abs_sub _ _) le_rfl
          _ ≤ MD1 := by dsimp [MD1]; linarith [hQ_abs, hF_abs, heps_abs]
          _ ≤ MD := le_max_left _ _
      have hC_a : |derivWithin C (Ici 0) t| ≤ MD := by
        rw [(hode t ht).2.2.1, abs_mul, abs_of_nonneg hn.2.2.1]
        exact (mul_le_mul (hG_bd (Z t) (hZ_nn t ht)) (hC_bd t ht) hn.2.2.1 hMG0).trans
          (le_max_right _ _)
      have hE_a : |derivWithin E (Ici 0) t| ≤ MD := by
        rw [(hode t ht).2.2.2, abs_mul, abs_of_nonneg hn.2.2.2]
        have hkZ_nn : 0 ≤ kap t * Z t :=
          mul_nonneg (zero_le_one.trans (hp.one_lt_kap ht).le) (hZ_nn t ht)
        exact (mul_le_mul (hG_bd (kap t * Z t) hkZ_nn) (hE_bd t ht) hn.2.2.2 hMG0).trans
          (le_max_right _ _)
      exact ⟨hB_a, hC_a, hE_a⟩
    have hD_pos : ∀ t ≥ 0, 0 < C t + kap t * E t := fun t ht ↦
      add_pos (hpos t ht).2.1 (mul_pos (zero_lt_one.trans (hp.one_lt_kap ht)) (hpos t ht).2.2)
    have hZ_cont : ContinuousOn Z (Ici 0) := by
      have hrho_c := hp.contDiffOn_rho.continuousOn
      have hkap_c := hp.contDiffOn_kap.continuousOn
      exact ((hBS_cd.continuousOn.div hrho_c fun t ht ↦ (hp.rho_pos ht).ne').div
        (hC_cd.continuousOn.add (hkap_c.mul hE_cd.continuousOn))
        fun t ht ↦ (hD_pos t ht).ne').congr fun t _ ↦ (handyZ_def _ _ _ _ _).symm
    let W : ℝ → ℝ := fun t ↦ kap t * Z t
    have hW_cont : ContinuousOn W (Ici 0) := hp.contDiffOn_kap.continuousOn.mul hZ_cont
    let MZ : ℝ :=
      ((M_p * M_x + sigma + M_p * M_p) * M_p + M_p * M_p) / (sInf (rho '' Ici 0)) ^ 2 +
        (MG + M_p + M_p * MG)
    have hMZ0 : 0 ≤ MZ := by
      have hrho_pos : 0 < sInf (rho '' Ici 0) := hp.inf_rho_pos
      have hsig0 : 0 ≤ sigma := hp.sigma_pos.le
      dsimp [MZ]
      positivity
    have hZ_deriv : ∀ t ≥ 0, HasDerivWithinAt Z (derivWithin Z (Ici 0) t) (Ici 0) t ∧
        (Z t ≤ 1 → |derivWithin Z (Ici 0) t| ≤ MZ) := by
      intro t ht
      have hn := hnonneg t ht
      have hmp := hMp t ht
      have hBS_d := hasDerivWithinAt_of_contDiffOn hBS_cd ht
      have hrho_d := hasDerivWithinAt_of_contDiffOn hp.contDiffOn_rho ht
      have hkap_d := hasDerivWithinAt_of_contDiffOn hp.contDiffOn_kap ht
      have hC_d := hasDerivWithinAt_of_contDiffOn hC_cd ht
      have hE_d := hasDerivWithinAt_of_contDiffOn hE_cd ht
      have hnum_d := hBS_d.fun_div hrho_d (hp.rho_pos ht).ne'
      have hden_d := hC_d.fun_add (hkap_d.fun_mul hE_d)
      have hZ_d : HasDerivWithinAt Z
          (((derivWithin BStor (Ici 0) t * rho t - BStor t * derivWithin rho (Ici 0) t) /
              rho t ^ 2 * (C t + kap t * E t) -
            (BStor t / rho t) * (derivWithin C (Ici 0) t +
              (derivWithin kap (Ici 0) t * E t + kap t * derivWithin E (Ici 0) t))) /
            (C t + kap t * E t) ^ 2) (Ici 0) t :=
        (hnum_d.fun_div hden_d (hD_pos t ht).ne').congr
          (fun s _ ↦ handyZ_def _ _ _ _ _) (handyZ_def _ _ _ _ _)
      have hZ_d_eq := hZ_d.derivWithin (uniqueDiffOn_Ici 0 t ht)
      refine ⟨hZ_d_eq ▸ hZ_d, fun hZ1 ↦ ?_⟩
      rw [hZ_d_eq]
      set D := C t + kap t * E t
      set num := BStor t / rho t
      set num' := (derivWithin BStor (Ici 0) t * rho t - BStor t * derivWithin rho (Ici 0) t) /
        rho t ^ 2
      set D' := derivWithin C (Ici 0) t +
        (derivWithin kap (Ici 0) t * E t + kap t * derivWithin E (Ici 0) t)
      have hD_pos' : 0 < D := hD_pos t ht
      have hrho_ge : sInf (rho '' Ici 0) ≤ rho t := hp.inf_rho_le ht
      have hBS_le_rhoD : BStor t ≤ rho t * D := by
        have h1 : BStor t / rho t ≤ D := by
          have hz_le : BStor t / rho t / D ≤ 1 := by
            dsimp only [Z] at hZ1
            rwa [handyZ_def] at hZ1
          simpa only [one_mul] using (div_le_iff₀ hD_pos').mp hz_le
        have h2 : BStor t ≤ D * rho t := (div_le_iff₀ (hp.rho_pos ht)).mp h1
        simpa only [mul_comm D (rho t)] using h2
      have hF_le_sigD : handyF sigma (rho t) (kap t) (BStor t) (C t) (E t) ≤ sigma * D := by
        rw [handyF_def]
        exact mul_le_mul_of_nonneg_left (min_le_left _ _) hp.sigma_pos.le
      have hBS'_bd : |derivWithin BStor (Ici 0) t| ≤ (M_p * M_x + sigma + M_p * M_p) * D := by
        rw [(hode t ht).2.1]
        have h1 : |nu t * BEnv t * C t| ≤ M_p * M_x * D := by
          rw [abs_of_nonneg (mul_nonneg (mul_nonneg (hp.nu_pos ht).le hn.1) hn.2.2.1)]
          calc nu t * BEnv t * C t ≤ M_p * M_x * C t :=
                mul_le_mul_of_nonneg_right (mul_le_mul ((le_abs_self _).trans hmp.2.2.2.2.1)
                  (hBE_bd t ht) hn.1 hMp0) hn.2.2.1
            _ ≤ M_p * M_x * D := mul_le_mul_of_nonneg_left
                  (by linarith only [hn.2.2.2,
                    mul_nonneg (zero_le_one.trans (hp.one_lt_kap ht).le) hn.2.2.2])
                  (mul_nonneg hMp0 hMx0)
        have h2 : |handyF sigma (rho t) (kap t) (BStor t) (C t) (E t)| ≤ sigma * D := by
          rw [abs_of_nonneg (by
            rw [handyF_def]
            exact mul_nonneg hp.sigma_pos.le (le_min hD_pos'.le (div_nonneg hn.2.1
              (hp.rho_pos ht).le)))]
          exact hF_le_sigD
        have h3 : |eps t * BStor t| ≤ M_p * (M_p * D) := by
          rw [abs_of_nonneg (mul_nonneg (hp.eps_pos ht).le hn.2.1)]
          have hrho_le : rho t ≤ M_p := (le_abs_self _).trans hmp.2.2.2.1
          calc eps t * BStor t ≤ M_p * (rho t * D) :=
                mul_le_mul ((le_abs_self _).trans hmp.2.2.1) hBS_le_rhoD hn.2.1 hMp0
            _ ≤ M_p * (M_p * D) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrho_le hD_pos'.le) hMp0
        calc |nu t * BEnv t * C t - handyF sigma (rho t) (kap t) (BStor t) (C t) (E t) -
                eps t * BStor t|
            ≤ |nu t * BEnv t * C t - handyF sigma (rho t) (kap t) (BStor t) (C t) (E t)| +
                |eps t * BStor t| := abs_sub _ _
          _ ≤ (|nu t * BEnv t * C t| + |handyF sigma (rho t) (kap t) (BStor t) (C t) (E t)|) +
                |eps t * BStor t| := add_le_add (abs_sub _ _) le_rfl
          _ ≤ M_p * M_x * D + sigma * D + M_p * (M_p * D) := by linarith only [h1, h2, h3]
          _ = (M_p * M_x + sigma + M_p * M_p) * D := by ring
      have hnum'_bd : |num'| / D ≤
          ((M_p * M_x + sigma + M_p * M_p) * M_p + M_p * M_p) / (sInf (rho '' Ici 0)) ^ 2 := by
        have hnum_abs : |derivWithin BStor (Ici 0) t * rho t -
            BStor t * derivWithin rho (Ici 0) t| ≤
            ((M_p * M_x + sigma + M_p * M_p) * M_p + M_p * M_p) * D := by
          have hrho_le : |rho t| ≤ M_p := hmp.2.2.2.1
          have h1 : |derivWithin BStor (Ici 0) t * rho t| ≤
              (M_p * M_x + sigma + M_p * M_p) * D * M_p := by
            rw [abs_mul]
            have hcoeff : 0 ≤ M_p * M_x + sigma + M_p * M_p :=
              add_nonneg (add_nonneg (mul_nonneg hMp0 hMx0) hp.sigma_pos.le) (mul_nonneg hMp0 hMp0)
            exact mul_le_mul hBS'_bd hrho_le (abs_nonneg _) (mul_nonneg hcoeff hD_pos'.le)
          have h2 : |BStor t * derivWithin rho (Ici 0) t| ≤ (M_p * D) * M_p := by
            rw [abs_mul, abs_of_nonneg hn.2.1]
            have hBS_le_MpD : BStor t ≤ M_p * D :=
              hBS_le_rhoD.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hmp.2.2.2.1)
                hD_pos'.le)
            exact mul_le_mul hBS_le_MpD hmp.2.2.2.2.2.2.2.2.2.1 (abs_nonneg _)
              (mul_nonneg hMp0 hD_pos'.le)
          calc |derivWithin BStor (Ici 0) t * rho t - BStor t * derivWithin rho (Ici 0) t|
              ≤ |derivWithin BStor (Ici 0) t * rho t| +
                  |BStor t * derivWithin rho (Ici 0) t| := abs_sub _ _
            _ ≤ ((M_p * M_x + sigma + M_p * M_p) * M_p + M_p * M_p) * D := by
                  linarith only [h1, h2]
        have hrho2_ge : (sInf (rho '' Ici 0)) ^ 2 ≤ rho t ^ 2 :=
          pow_le_pow_left₀ hp.inf_rho_pos.le hrho_ge 2
        have hdiv_r : |num'| ≤
            ((M_p * M_x + sigma + M_p * M_p) * M_p + M_p * M_p) * D /
              (sInf (rho '' Ici 0)) ^ 2 := by
          dsimp [num']
          rw [abs_div, abs_of_pos (sq_pos_of_pos (hp.rho_pos ht))]
          have hnum_nn : 0 ≤ ((M_p * M_x + sigma + M_p * M_p) * M_p + M_p * M_p) * D := by
            have hcoeff : 0 ≤ M_p * M_x + sigma + M_p * M_p :=
              add_nonneg (add_nonneg (mul_nonneg hMp0 hMx0) hp.sigma_pos.le) (mul_nonneg hMp0 hMp0)
            exact mul_nonneg (add_nonneg (mul_nonneg hcoeff hMp0) (mul_nonneg hMp0 hMp0)) hD_pos'.le
          exact div_le_div₀ hnum_nn hnum_abs (sq_pos_of_pos hp.inf_rho_pos) hrho2_ge
        calc |num'| / D ≤
              (((M_p * M_x + sigma + M_p * M_p) * M_p + M_p * M_p) * D /
                (sInf (rho '' Ici 0)) ^ 2) / D :=
              div_le_div_of_nonneg_right hdiv_r hD_pos'.le
          _ = ((M_p * M_x + sigma + M_p * M_p) * M_p + M_p * M_p) /
                (sInf (rho '' Ici 0)) ^ 2 := by
              field_simp [hD_pos'.ne']
      have hD'_bd : |D'| / D ≤ MG + M_p + M_p * MG := by
        have hC_a : |derivWithin C (Ici 0) t| ≤ MG * C t := by
          rw [(hode t ht).2.2.1, abs_mul, abs_of_nonneg hn.2.2.1]
          exact mul_le_mul_of_nonneg_right (hG_bd (Z t) (hZ_nn t ht)) hn.2.2.1
        have hE_a : |derivWithin E (Ici 0) t| ≤ MG * E t := by
          rw [(hode t ht).2.2.2, abs_mul, abs_of_nonneg hn.2.2.2]
          exact mul_le_mul_of_nonneg_right
            (hG_bd (kap t * Z t) (mul_nonneg (zero_le_one.trans (hp.one_lt_kap ht).le)
              (hZ_nn t ht))) hn.2.2.2
        have hkap_nn : 0 ≤ kap t := (zero_le_one.trans (hp.one_lt_kap ht).le)
        have hkap_a : |kap t| ≤ M_p := hmp.2.2.2.2.2.1
        have hkE_a : |kap t * derivWithin E (Ici 0) t| ≤ M_p * (MG * E t) := by
          rw [abs_mul]
          exact mul_le_mul hkap_a hE_a (abs_nonneg _) hMp0
        have hkE'_a : |derivWithin kap (Ici 0) t * E t| ≤ M_p * E t := by
          rw [abs_mul, abs_of_nonneg hn.2.2.2]
          exact mul_le_mul_of_nonneg_right hmp.2.2.2.2.2.2.2.2.2.2.2 hn.2.2.2
        have hD'_a : |D'| ≤ (MG + M_p + M_p * MG) * D := by
          have hkE_ge : E t ≤ kap t * E t :=
            le_mul_of_one_le_left hn.2.2.2 (hp.one_lt_kap ht).le
          have hE_le_D : E t ≤ D := by dsimp [D]; linarith only [hn.2.2.1, hkE_ge]
          have hC_le_D : C t ≤ D := by
            dsimp [D]; linarith only [mul_nonneg hkap_nn hn.2.2.2]
          calc |D'|
              ≤ |derivWithin C (Ici 0) t| +
                  (|derivWithin kap (Ici 0) t * E t| + |kap t * derivWithin E (Ici 0) t|) :=
                  (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
            _ ≤ MG * C t + (M_p * E t + M_p * (MG * E t)) :=
                  add_le_add hC_a (add_le_add hkE'_a hkE_a)
            _ ≤ MG * D + (M_p * D + M_p * (MG * D)) :=
                  add_le_add (mul_le_mul_of_nonneg_left hC_le_D hMG0)
                    (add_le_add (mul_le_mul_of_nonneg_left hE_le_D hMp0)
                      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE_le_D hMG0) hMp0))
            _ = (MG + M_p + M_p * MG) * D := by ring
        exact (div_le_iff₀ hD_pos').mpr (by simpa only [mul_comm D] using hD'_a)
      have hquot : |(num' * D - num * D') / D ^ 2| ≤ |num'| / D + (Z t) * (|D'| / D) := by
        have hZ_nn' : 0 ≤ Z t := hZ_nn t ht
        have heq : (num' * D - num * D') / D ^ 2 = num' / D - (Z t) * (D' / D) := by
          have hz_eq : Z t = num / D := handyZ_def _ _ _ _ _
          rw [hz_eq]; field_simp [hD_pos'.ne']
        rw [heq]
        calc |num' / D - Z t * (D' / D)| ≤ |num' / D| + |Z t * (D' / D)| := abs_sub _ _
          _ = |num'| / D + Z t * (|D'| / D) := by
                rw [abs_div num' D, abs_of_pos hD_pos', abs_mul, abs_of_nonneg hZ_nn',
                  abs_div D' D, abs_of_pos hD_pos']
      have hZ_mul : Z t * (|D'| / D) ≤ 1 * (MG + M_p + M_p * MG) :=
        mul_le_mul hZ1 hD'_bd (div_nonneg (abs_nonneg _) hD_pos'.le) zero_le_one
      dsimp [MZ]
      linarith only [hquot, hnum'_bd, hZ_mul]
    let MW : ℝ := M_p + M_p * MZ
    have hMW0 : 0 ≤ MW := by positivity
    have hW_deriv : ∀ t ≥ 0, HasDerivWithinAt W
        (derivWithin kap (Ici 0) t * Z t + kap t * derivWithin Z (Ici 0) t) (Ici 0) t ∧
        (W t ≤ 1 → |derivWithin kap (Ici 0) t * Z t + kap t * derivWithin Z (Ici 0) t| ≤ MW) := by
      intro t ht
      have hmp := hMp t ht
      have hkap_d := hasDerivWithinAt_of_contDiffOn hp.contDiffOn_kap ht
      obtain ⟨hZ_d, hZ_bd⟩ := hZ_deriv t ht
      refine ⟨hkap_d.fun_mul hZ_d, fun hW1 ↦ ?_⟩
      have hZ1 : Z t ≤ 1 := by
        have hWt : W t = kap t * Z t := rfl
        nlinarith [hp.one_lt_kap ht, hZ_nn t ht]
      have hZ_abs : |Z t| ≤ 1 := by rw [abs_of_nonneg (hZ_nn t ht)]; exact hZ1
      have h1 : |derivWithin kap (Ici 0) t * Z t| ≤ M_p := by
        rw [abs_mul]
        simpa only [mul_one] using mul_le_mul hmp.2.2.2.2.2.2.2.2.2.2.2 hZ_abs (abs_nonneg _) hMp0
      have h2 : |kap t * derivWithin Z (Ici 0) t| ≤ M_p * MZ := by
        rw [abs_mul]
        exact mul_le_mul hmp.2.2.2.2.2.1 (hZ_bd hZ1) (abs_nonneg _) hMp0
      calc |derivWithin kap (Ici 0) t * Z t + kap t * derivWithin Z (Ici 0) t|
          ≤ |derivWithin kap (Ici 0) t * Z t| + |kap t * derivWithin Z (Ici 0) t| :=
              abs_add_le _ _
        _ ≤ M_p + M_p * MZ := add_le_add h1 h2
    have huc_of_lip : ∀ (f : ℝ → ℝ) (L : ℝ), 0 ≤ L →
        (∀ s ≥ 0, ∀ t ≥ 0, |min 1 (f t) - min 1 (f s)| ≤ L * |t - s|) →
        UniformContinuousOn (fun t ↦ handyG xi1 xi2 (f t)) (Ici 0) := by
      intro f L hL0 hlip
      rw [Metric.uniformContinuousOn_iff]
      intro ε hε
      let K : ℝ := max ((xi2 - xi1) * L) 1
      have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      refine ⟨ε / K, div_pos hε hK_pos, fun x hx y hy hxy ↦ ?_⟩
      rw [Real.dist_eq] at hxy ⊢
      have hdiff : handyG xi1 xi2 (f x) - handyG xi1 xi2 (f y) =
          (xi2 - xi1) * (min 1 (f x) - min 1 (f y)) := by
        rw [handyG_def, handyG_def]; ring
      calc |handyG xi1 xi2 (f x) - handyG xi1 xi2 (f y)|
          = (xi2 - xi1) * |min 1 (f x) - min 1 (f y)| := by
              rw [hdiff, abs_mul, abs_of_pos hxi_diff]
        _ ≤ (xi2 - xi1) * (L * |x - y|) :=
              mul_le_mul_of_nonneg_left (hlip y hy x hx) hxi_diff.le
        _ = ((xi2 - xi1) * L) * |x - y| := by ring
        _ ≤ K * |x - y| := mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
        _ < K * (ε / K) := mul_lt_mul_of_pos_left hxy hK_pos
        _ = ε := mul_div_cancel₀ ε hK_pos.ne'
    have hZ_lip := lipschitz_min_one_of_deriv_le_on_le_one hZ_cont
      (fun t ht ↦ (hZ_deriv t ht).1) hMZ0 (fun t ht h1 ↦ (hZ_deriv t ht).2 h1)
    have hW_lip := lipschitz_min_one_of_deriv_le_on_le_one hW_cont
      (fun t ht ↦ (hW_deriv t ht).1) hMW0 (fun t ht h1 ↦ (hW_deriv t ht).2 h1)
    have hC_uc : UniformContinuousOn (fun t ↦ derivWithin C (Ici 0) t / C t) (Ici 0) :=
      (huc_of_lip Z MZ hMZ0 hZ_lip).congr fun t ht ↦ (hrateC t ht).symm
    have hE_uc : UniformContinuousOn (fun t ↦ derivWithin E (Ici 0) t / E t) (Ici 0) :=
      (huc_of_lip W MW hMW0 hW_lip).congr fun t ht ↦ (hrateE t ht).symm
    exact ⟨hDeriv_bd, hC_uc, hE_uc⟩
  have hB : IsHB B C E := by
    obtain ⟨_, _, _, _, _, _, _, _, hB⟩ := exists_trappingBox_invariant_and_isHB h1s
      (handyStar_isH4 hp htraj) (handyStar_isH5 hp htraj)
    exact hB
  have h2s : IsH2Star B C E := by
    rw [isH2Star_def]
    intro _
    let eps2 : ℝ := (1 / 2) * min (xi2 / 2) ((sInf (kap '' Ici 0) - 1) * (-xi1 / 2))
    let del2 : ℝ := min (xi2 / 2) (-xi1 / 2)
    have hkap_inf : 0 < sInf (kap '' Ici 0) - 1 := sub_pos.mpr hp.inf_kap_gt_one
    have hxi1_half : 0 < -xi1 / 2 := half_pos (neg_pos.mpr hp.xi1_neg)
    have hxi2_half : 0 < xi2 / 2 := half_pos hp.xi2_pos
    have hmin_pos : 0 < min (xi2 / 2) ((sInf (kap '' Ici 0) - 1) * (-xi1 / 2)) :=
      lt_min hxi2_half (mul_pos hkap_inf hxi1_half)
    refine ⟨eps2, mul_pos one_half_pos hmin_pos, del2, lt_min hxi2_half hxi1_half,
      fun t ht hbd ↦ ?_⟩
    rw [hrateC t ht, hrateE t ht]
    have hdel_xi2 : del2 ≤ xi2 / 2 := min_le_left _ _
    have hdel_xi1 : del2 ≤ -xi1 / 2 := min_le_right _ _
    have hGZ_abs : |handyG xi1 xi2 (Z t)| ≤ del2 := hrateC t ht ▸ hbd
    have hGZ_le : handyG xi1 xi2 (Z t) ≤ xi2 / 2 := ((le_abs_self _).trans hGZ_abs).trans hdel_xi2
    have hGZ_ge : xi1 / 2 ≤ handyG xi1 xi2 (Z t) := by
      have hneg := neg_le_of_abs_le hGZ_abs
      linarith
    have hZ_lt : Z t < 1 := by
      by_contra hge
      have h1 : handyG xi1 xi2 (Z t) = xi2 := by
        rw [handyG_def, min_eq_left (not_lt.mp hge)]; ring
      linarith
    have hminZ : min 1 (Z t) = Z t := min_eq_right hZ_lt.le
    have hmin_diff :
        min (xi2 / 2) ((sInf (kap '' Ici 0) - 1) * (-xi1 / 2)) ≤
          handyG xi1 xi2 (kap t * Z t) - handyG xi1 xi2 (Z t) := by
      rcases le_or_gt 1 (kap t * Z t) with hkZ_ge | hkZ_lt
      · have hGE : handyG xi1 xi2 (kap t * Z t) = xi2 := by
          rw [handyG_def, min_eq_left hkZ_ge]; ring
        rw [hGE]
        exact (min_le_left _ _).trans (by linarith)
      · have hGE : handyG xi1 xi2 (kap t * Z t) = xi1 + (xi2 - xi1) * (kap t * Z t) := by
          rw [handyG_def, min_eq_right hkZ_lt.le]
        have hGC : handyG xi1 xi2 (Z t) = xi1 + (xi2 - xi1) * Z t := by
          rw [handyG_def, hminZ]
        have hdiff_eq : handyG xi1 xi2 (kap t * Z t) - handyG xi1 xi2 (Z t) =
            (kap t - 1) * ((xi2 - xi1) * Z t) := by
          rw [hGE, hGC]; ring
        have hxiZ_ge : -xi1 / 2 ≤ (xi2 - xi1) * Z t := by linarith
        have hkap_le : sInf (kap '' Ici 0) - 1 ≤ kap t - 1 := by
          have hk := hp.inf_kap_le ht
          linarith
        have hprod : (sInf (kap '' Ici 0) - 1) * (-xi1 / 2) ≤
            (kap t - 1) * ((xi2 - xi1) * Z t) :=
          mul_le_mul hkap_le hxiZ_ge hxi1_half.le (hkap_inf.le.trans hkap_le)
        rw [hdiff_eq]
        exact (min_le_right _ _).trans hprod
    dsimp only [eps2]
    linarith
  have h3 : IsH3 C E := fun t ht ↦ by
    rw [hrateC t ht, hrateE t ht, handyG_def, handyG_def]
    have hZ_nn : 0 ≤ Z t := by
      dsimp [Z]; rw [handyZ_def]
      exact div_nonneg (div_nonneg (hnonneg t ht).2.1 (hp.rho_pos ht).le)
        (add_pos (hpos t ht).2.1 (mul_pos (zero_lt_one.trans (hp.one_lt_kap ht))
          (hpos t ht).2.2)).le
    have hZ_le : Z t ≤ kap t * Z t := by nlinarith [hp.one_lt_kap ht]
    gcongr
  have hZ : IsHZ C E := fun hC_lim ↦ by
    obtain ⟨M_x, hMx⟩ := hB
    obtain ⟨M_p, hMp⟩ := hp.bounds
    have hMx0 : 0 ≤ M_x := (abs_nonneg (B 0)).trans (hMx 0 le_rfl).1
    have hMp0 : 0 ≤ M_p := (abs_nonneg (lam 0)).trans (hMp 0 le_rfl).1
    have hH_ub : ∀ t ≥ 0, nu t * BEnv t * C t ≤ (M_p * M_x) * C t := fun t ht ↦ by
      have hn := hnonneg t ht
      have hnu_le : nu t ≤ M_p := (le_abs_self _).trans (hMp t ht).2.2.2.2.1
      have hBE_le : BEnv t ≤ M_x := by
        have hB_le : B t ≤ M_x := (le_abs_self _).trans (hMx t ht).1
        linarith [hn.2.1]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hnu_le hBE_le hn.1 hMp0) hn.2.2.1
    have hH_lim : Tendsto (fun t ↦ nu t * BEnv t * C t) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa only [mul_zero] using hC_lim.const_mul (M_p * M_x))
        (eventually_ge_atTop 0 |>.mono fun t ht ↦
          mul_nonneg (mul_nonneg (hp.nu_pos ht).le (hnonneg t ht).1) (hnonneg t ht).2.2.1)
        (eventually_ge_atTop 0 |>.mono hH_ub)
    exact (handyStar_three_birds hp htraj).2.2 hH_lim |>.2.1
  have hstar : IsHStarTrajectory B C E := ⟨h1s, h2s, h3, hB, hZ⟩
  exact ⟨hstar, tendsto_zero_of_isHStarTrajectory hstar⟩

end HandyCollapse

end Papers.arxiv_1908_02870

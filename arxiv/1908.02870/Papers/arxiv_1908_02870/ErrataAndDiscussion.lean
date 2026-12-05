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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_1908_02870.DownwardMobility
public import Papers.arxiv_1908_02870.HStarCollapse
public import Papers.arxiv_1908_02870.LyapunovBKL
public import Papers.arxiv_1908_02870.Models

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Papers.arxiv_1908_02870.HModelBKLCollapse
import TauCeti.Analysis.ODE.Gronwall

/-!
# Section 10 Necessity Witnesses and Compiled-Source Statement Discrepancies

This module formalizes Section 10 (`lines 890–898`) of Naghmeh Akhavan and James A. Yorke,
*Population collapse in Elite-dominated societies: A differential equations model without
differential equations* (`arXiv:1908.02870v1`, `main.tex`), together
with formal counterexamples and discussion for statement discrepancies found during formalization:

1. **Section 10 necessity of `H_B` and `H_Z` (`lines 890–898`)**:
   - `omitting_HB_blowup_witness`: omitting `H_B` allows `(B, C, E)(t) = (1, exp t, exp t)` to
     satisfy `H₁`, `H₂`, `H₃`, `H_Z` (hence `H₁*`, `H₂*`, `H₃`, `H_Z`) while
     `C(t), E(t) → ∞`.
   - `omitting_HZ_noCollapse_witness`: omitting `H_Z` allows
     `(B, C, E)(t) = (1, exp (-t), 2 - exp (-t))` to satisfy `H₁*`, `H₂*`, `H₃`, `H_B` while
     `C(t) → 0` and `E(t) → 2 ≠ 0`.
   - `tendsto_C_zero_of_isH1Star_isH2Star_isH3_isHB` and
     `not_tendsto_top_of_bounded_and_tendsto_zero`: `H₁*`, `H₂*`, `H₃`, `H_B` alone already force
     `C(t) → 0` (so `H_Z` is used only for `E(t) → 0`); moreover, the claims on `lines 895` and
     `897` that bounded trajectories satisfy `E(t) → ∞` or `C(t) → ∞` cannot occur when `IsHB`
     holds.
2. **Formal counterexamples for compiled-source statement discrepancies**:
   - `h2StarStar_literal_counterexample`: on a genuine H trajectory satisfying `IsHTrajectory` and
     `IsHStarTrajectory` (`R_B = 0`, `R_C = B - 2`, `R_E = (B - 2) + (B - 1)^2` along
     `(1, exp (-t), exp (-t))`), literal `|C'(t)| < δ₂` (`lines 767–772`) holds for all large `t`
     while `(C/E)(t + 1) = (C/E)(t) = 1`, refuting the literal formulation and justifying `|C'/C|`
     in `IsH2StarStar`.
   - `section7_bkl_domain_counterexample`: on a genuine H system `(0 ≤ B, C, E)` satisfying
     `IsHTrajectory` and `R_C ≤ R_E` everywhere on `Ω` (`R_B = 0`, `R_C = B - 2`,
     `R_E = 2 * B^2 - 3 * B`), `Ω_V' := {B ≥ 0, C ≥ 0, E > 0}` is flow-invariant with
     `V(B, C, E) = C/E` nonincreasing, yet `Y(t) = (0, 0, 1)` is a doubly bounded two-sided
     solution inside `lyapunovZeroSet Ω_V' gradV F` (with `R_C(0, 0, 1) = -2 ≠ 0`), refuting the
     Section 7 Claim on `{E > 0}` unless `Ω_V` excludes `{C = 0}`.
   - `downwardMobility_printedEqs_counterexample`: the concrete positive equilibrium
     `(2, 2, 1, 1)` for `(4, 2, 1/2, 2, 1, 1, 2, -1, 1, 1/3)` (`Z = 1/3 < 1`, `κ Z = 2/3 ≤ 1`)
     refutes printed `Eqs. (9.5)` and `(9.7)–(9.10)` (`lines 851–868`).
   - `h4_quadratic_max_counterexample`: refutes the Section 5 identity
     `\max {x (1 - x / λ)} = (λ / 2)^2` (`lines 601–607`) at `λ = 1/2, x = 1/4` (`1/8 > 1/16`),
     while confirming the true sharp bound `x (1 - x / λ) ≤ λ / 4`.

## Main declarations

* `Papers.arxiv_1908_02870.omitting_HB_blowup_witness`
* `Papers.arxiv_1908_02870.omitting_HZ_noCollapse_witness`
* `Papers.arxiv_1908_02870.tendsto_C_zero_of_isH1Star_isH2Star_isH3_isHB`
* `Papers.arxiv_1908_02870.not_tendsto_top_of_bounded_and_tendsto_zero`
* `Papers.arxiv_1908_02870.h2StarStar_literal_counterexample`
* `Papers.arxiv_1908_02870.section7_bkl_domain_counterexample`
* `Papers.arxiv_1908_02870.downwardMobility_printedEqs_counterexample`
* `Papers.arxiv_1908_02870.h4_quadratic_max_counterexample`

## Source correspondence

* Section 10 (`lines 890–898`): `omitting_HB_blowup_witness`,
  `omitting_HZ_noCollapse_witness`, `tendsto_C_zero_of_isH1Star_isH2Star_isH3_isHB`,
  `not_tendsto_top_of_bounded_and_tendsto_zero`.
* `lines 767–777` (`H₂**` literal formulation): `h2StarStar_literal_counterexample`.
* `lines 720, 735–755` (Section 7 BKL proof domain): `section7_bkl_domain_counterexample`.
* `lines 851–868` (`Eqs. (9.5)`, `(9.7)–(9.10)`):
  `downwardMobility_printedEqs_counterexample`.
* `lines 601–607` (`H₄` quadratic maximum identity): `h4_quadratic_max_counterexample`.

## Formalization Notes

All compiled-source discrepancies verified here are documented in
`README.md` (`## Formalization Notes`).
-/

@[expose] public section

open Filter Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_1908_02870

section NecessityAndErrata

/-! ### 1. Section 10 Necessity Witnesses (`lines 890–898`) -/

/-- **Necessity of `H_B`** (`lines 892–893`): omitting `H_B`, the system
`B' = 0, C' = C, E' = E` with `(B, C, E)(t) = (1, exp t, exp t)` satisfies `H₁`, `H₂`, `H₃`,
`H_Z` (as well as `H₁*`, `H₂*`), while `C(t) → ∞` and `E(t) → ∞`. -/
theorem omitting_HB_blowup_witness :
    let R_B : ℝ × ℝ × ℝ → ℝ := fun _ ↦ 0
    let R_C : ℝ × ℝ × ℝ → ℝ := fun _ ↦ 1
    let R_E : ℝ × ℝ × ℝ → ℝ := fun _ ↦ 1
    let B : ℝ → ℝ := fun _ ↦ 1
    let C : ℝ → ℝ := fun t ↦ Real.exp t
    let E : ℝ → ℝ := fun t ↦ Real.exp t
    IsH1 R_B R_C R_E B C E ∧ IsH2 R_C R_E ∧ IsH3 C E ∧ IsHZ C E ∧
      IsH1Star B C E ∧ IsH2Star B C E ∧
      ¬ IsHB B C E ∧ Tendsto C atTop atTop ∧ Tendsto E atTop atTop := by
  intro R_B R_C R_E B C E
  have hBd : ∀ t ≥ 0, derivWithin B (Ici 0) t = 0 := fun t ht ↦
    (hasDerivAt_const t (1 : ℝ)).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht)
  have hCd : ∀ t ≥ 0, derivWithin C (Ici 0) t = C t := fun t ht ↦
    (Real.hasDerivAt_exp t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht)
  have htraj : IsTrajectory B C E :=
    IsTrajectory.of_hasDerivWithinAt (fun _ _ ↦ ⟨zero_lt_one, Real.exp_pos _, Real.exp_pos _⟩)
      (fun t _ ↦ (hasDerivAt_const t (1 : ℝ)).hasDerivWithinAt) continuousOn_const
      (fun t _ ↦ (Real.hasDerivAt_exp t).hasDerivWithinAt) Real.continuous_exp.continuousOn
      (fun t _ ↦ (Real.hasDerivAt_exp t).hasDerivWithinAt) Real.continuous_exp.continuousOn
  have hsol : SolvesGModel R_B R_C R_E B C E := fun t ht ↦
    ⟨by rw [hBd t ht]; ring, by rw [hCd t ht]; ring, by rw [hCd t ht]; ring⟩
  have h1 : IsH1 R_B R_C R_E B C E :=
    ⟨contDiff_const.contDiffOn, contDiff_const.contDiffOn, contDiff_const.contDiffOn, htraj, hsol⟩
  have h2 : IsH2 R_C R_E := fun _ _ hrc ↦ by simp [R_C] at hrc
  have h3 : IsH3 C E := fun t ht ↦ by
    rw [hCd t ht, div_self (Real.exp_pos t).ne']
  have hZ : IsHZ C E := fun h ↦ h
  have hnotB : ¬ IsHB B C E := by
    rintro ⟨M, hM⟩
    obtain ⟨t, ht⟩ := (Real.tendsto_exp_atTop.eventually_gt_atTop (max M 0)).exists
    have h1 := hM (max t 0) (le_max_right _ _)
    have h2' : Real.exp t ≤ Real.exp (max t 0) := Real.exp_le_exp.mpr (le_max_left _ _)
    have h3' := (le_abs_self (Real.exp (max t 0))).trans h1.2.1
    linarith [le_max_left M 0]
  have h1s : IsH1Star B C E := ⟨htraj, fun hb ↦ absurd hb hnotB⟩
  have h2s : IsH2Star B C E := fun hb ↦ absurd hb hnotB
  exact ⟨h1, h2, h3, hZ, h1s, h2s, hnotB, Real.tendsto_exp_atTop, Real.tendsto_exp_atTop⟩

/-- **Necessity of `H_Z`** (`line 895`): omitting `H_Z`, the trajectory
`(B, C, E)(t) = (1, exp (-t), 2 - exp (-t))` satisfies `H₁*`, `H₂*`, `H₃`, and `H_B`, while
`C(t) → 0` and `E(t) → 2 ≠ 0`. -/
theorem omitting_HZ_noCollapse_witness :
    let B : ℝ → ℝ := fun _ ↦ 1
    let C : ℝ → ℝ := fun t ↦ Real.exp (-t)
    let E : ℝ → ℝ := fun t ↦ 2 - Real.exp (-t)
    IsH1Star B C E ∧ IsH2Star B C E ∧ IsH3 C E ∧ IsHB B C E ∧
      ¬ IsHZ C E ∧ Tendsto C atTop (𝓝 0) ∧ Tendsto E atTop (𝓝 2) := by
  intro B C E
  have hBd : ∀ t ≥ 0, derivWithin B (Ici 0) t = 0 := fun t ht ↦
    (hasDerivAt_const t (1 : ℝ)).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht)
  have hCd_at : ∀ t : ℝ, HasDerivAt C (-Real.exp (-t)) t := fun t ↦ by
    simpa [C] using (hasDerivAt_neg t).exp
  have hEd_at : ∀ t : ℝ, HasDerivAt E (Real.exp (-t)) t := fun t ↦ by
    have h := (hasDerivAt_const t (2 : ℝ)).fun_sub (hasDerivAt_neg t).exp
    have heq : (0 : ℝ) - Real.exp (-t) * (-1) = Real.exp (-t) := by ring
    simpa [E, heq] using h
  have hCd : ∀ t ≥ 0, derivWithin C (Ici 0) t = -Real.exp (-t) := fun t ht ↦
    (hCd_at t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht)
  have hEd : ∀ t ≥ 0, derivWithin E (Ici 0) t = Real.exp (-t) := fun t ht ↦
    (hEd_at t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht)
  have hE_ge1 : ∀ t ≥ 0, 1 ≤ E t := fun t ht ↦ by
    have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
    dsimp [E]; linarith
  have htraj : IsTrajectory B C E := by
    refine IsTrajectory.of_hasDerivWithinAt
      (fun t ht ↦ ⟨zero_lt_one, Real.exp_pos (-t), by linarith [hE_ge1 t ht]⟩)
      (fun t _ ↦ (hasDerivAt_const t (1 : ℝ)).hasDerivWithinAt) continuousOn_const
      (fun t _ ↦ (hCd_at t).hasDerivWithinAt)
      (Real.continuous_exp.comp continuous_neg).continuousOn.neg
      (fun t _ ↦ (hEd_at t).hasDerivWithinAt)
      (Real.continuous_exp.comp continuous_neg).continuousOn
  have hrateC : ∀ t ≥ 0, derivWithin C (Ici 0) t / C t = -1 := fun t ht ↦ by
    rw [hCd t ht]
    dsimp [C]
    rw [neg_div, div_self (Real.exp_pos _).ne']
  have hrateE : ∀ t ≥ 0, derivWithin E (Ici 0) t / E t = Real.exp (-t) / (2 - Real.exp (-t)) :=
    fun t ht ↦ by rw [hEd t ht]
  have hB : IsHB B C E := by
    refine ⟨2, fun t ht ↦ ?_⟩
    have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
    have hEpos : 1 ≤ E t := hE_ge1 t ht
    refine ⟨by norm_num [B], ?_, ?_⟩
    · dsimp [C]; rw [abs_of_pos (Real.exp_pos _)]; linarith [Real.exp_pos (-t)]
    · rw [abs_of_pos (by linarith only [hEpos])]; dsimp [E]; linarith [Real.exp_pos (-t)]
  have h1s : IsH1Star B C E := by
    refine ⟨htraj, fun _ ↦ ⟨⟨1, fun t ht ↦ ?_⟩, ?_, ?_⟩⟩
    · have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
      rw [hBd t ht, hCd t ht, hEd t ht, abs_zero, abs_neg,
        abs_of_pos (Real.exp_pos _)]
      exact ⟨zero_le_one, hexp_le, hexp_le⟩
    · refine Metric.uniformContinuousOn_iff.mpr fun ε hε ↦ ⟨1, zero_lt_one, fun x hx y hy _ ↦ ?_⟩
      rw [hrateC x hx, hrateC y hy, dist_self]
      exact hε
    · refine Metric.uniformContinuousOn_iff.mpr fun ε hε ↦ ⟨ε / 2, half_pos hε, ?_⟩
      intro x hx y hy hxy
      rw [Real.dist_eq] at hxy ⊢
      rw [hrateE x hx, hrateE y hy]
      have hx1 : 1 ≤ 2 - Real.exp (-x) := hE_ge1 x hx
      have hy1 : 1 ≤ 2 - Real.exp (-y) := hE_ge1 y hy
      have hdiff : Real.exp (-x) / (2 - Real.exp (-x)) - Real.exp (-y) / (2 - Real.exp (-y)) =
          2 * (Real.exp (-x) - Real.exp (-y)) /
            ((2 - Real.exp (-x)) * (2 - Real.exp (-y))) := by
        field_simp [(by linarith : 2 - Real.exp (-x) ≠ 0),
          (by linarith : 2 - Real.exp (-y) ≠ 0)]
        ring
      have hexp_lip : |Real.exp (-x) - Real.exp (-y)| ≤ |x - y| := by
        have hbd : ∀ r ∈ Ici (0 : ℝ), ‖-Real.exp (-r)‖ ≤ (1 : ℝ) := fun r hr ↦ by
          rw [Real.norm_eq_abs, abs_neg, abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr)
        have hm := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun r _ ↦ (hCd_at r).hasDerivWithinAt) hbd hy hx
        simpa only [Real.norm_eq_abs, one_mul, C] using hm
      have hden : 1 ≤ (2 - Real.exp (-x)) * (2 - Real.exp (-y)) := by nlinarith only [hx1, hy1]
      have hden_abs : |(2 - Real.exp (-x)) * (2 - Real.exp (-y))| =
          (2 - Real.exp (-x)) * (2 - Real.exp (-y)) := abs_of_pos (by linarith only [hden])
      rw [hdiff, abs_div, abs_mul, abs_of_pos two_pos, hden_abs]
      calc 2 * |Real.exp (-x) - Real.exp (-y)| / ((2 - Real.exp (-x)) * (2 - Real.exp (-y)))
          ≤ 2 * |Real.exp (-x) - Real.exp (-y)| / 1 :=
              div_le_div_of_nonneg_left (by positivity) zero_lt_one hden
        _ = 2 * |Real.exp (-x) - Real.exp (-y)| := div_one _
        _ ≤ 2 * |x - y| := mul_le_mul_of_nonneg_left hexp_lip (by norm_num)
        _ < 2 * (ε / 2) := mul_lt_mul_of_pos_left hxy two_pos
        _ = ε := mul_div_cancel₀ ε two_ne_zero
  have h2s : IsH2Star B C E := fun _ ↦
    ⟨1 / 2, by norm_num, 1 / 2, by norm_num, fun t ht hbd ↦ by
      rw [hrateC t ht] at hbd; norm_num at hbd⟩
  have h3 : IsH3 C E := fun t ht ↦ by
    rw [hrateC t ht, hrateE t ht]
    have hnn : 0 ≤ Real.exp (-t) / (2 - Real.exp (-t)) :=
      div_nonneg (Real.exp_pos _).le (by linarith [hE_ge1 t ht])
    linarith
  have hC_lim : Tendsto C atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hE_lim : Tendsto E atTop (𝓝 2) := by
    simpa only [E, sub_zero] using (tendsto_const_nhds (x := (2 : ℝ))).sub hC_lim
  have hnotZ : ¬ IsHZ C E := fun hz ↦ by
    have h0 := tendsto_nhds_unique (hz hC_lim) hE_lim
    norm_num at h0
  exact ⟨h1s, h2s, h3, hB, hnotZ, hC_lim, hE_lim⟩

/-- **Clarification on Section 10 (`lines 895`, `897`)**: `H₁*`, `H₂*`, `H₃`, and `H_B` alone force
`C(t) → 0` as `t → ∞`. -/
theorem tendsto_C_zero_of_isH1Star_isH2Star_isH3_isHB {B C E : ℝ → ℝ}
    (h1 : IsH1Star B C E) (h2 : IsH2Star B C E) (h3 : IsH3 C E) (hb : IsHB B C E) :
    Tendsto C atTop (𝓝 0) := by
  by_cases hC_lim : Tendsto C atTop (𝓝 0)
  · exact hC_lim
  · exact (tendsto_zero_of_isHStarTrajectory ⟨h1, h2, h3, hb, fun h ↦ absurd h hC_lim⟩).1

/-- No trajectory satisfying `IsHB` can diverge to `+∞` in either `C` or `E`, nor can `C(t) → ∞`
when `C(t) → 0` (correcting the slips `E(t) → ∞` on `line 895` and `C(t) → ∞` for bounded
trajectories on `line 897` when boundedness is in force). -/
theorem not_tendsto_top_of_bounded_and_tendsto_zero {B C E : ℝ → ℝ} (hb : IsHB B C E) :
    ¬ Tendsto C atTop atTop ∧ ¬ Tendsto E atTop atTop := by
  obtain ⟨M, hM⟩ := hb
  refine ⟨fun hC ↦ ?_, fun hE ↦ ?_⟩
  · obtain ⟨t, ht⟩ := (hC.eventually_gt_atTop M).and (eventually_ge_atTop 0) |>.exists
    linarith [(le_abs_self (C t)).trans (hM t ht.2).2.1]
  · obtain ⟨t, ht⟩ := (hE.eventually_gt_atTop M).and (eventually_ge_atTop 0) |>.exists
    linarith [(le_abs_self (E t)).trans (hM t ht.2).2.2]

/-! ### 2. Formal Counterexamples for Compiled-Source Discrepancies -/

/-- **Counterexample to literal `H₂**` condition `|C'(t)| < δ₂`** (`lines 767–772`):
the genuine H trajectory `(B, C, E)(t) = (1, exp (-t), exp (-t))` solving
`B' = 0`, `C' = C · (B - 2)`, `E' = E · ((B - 2) + (B - 1)^2)` satisfies `IsHTrajectory` and
`IsHStarTrajectory` (with non-vacuous `H₂`), yet for every `δ₂ > 0` and `ε₂ > 0` there exist
arbitrarily large `t ≥ 0` with `|C'(t)| < δ₂` while `(C/E)(t + 1) = (1 + ε₂)⁻¹ * (C/E)(t)` fails
because `(C/E)(t) ≡ 1`. -/
theorem h2StarStar_literal_counterexample :
    let R_B : ℝ × ℝ × ℝ → ℝ := fun _ ↦ 0
    let R_C : ℝ × ℝ × ℝ → ℝ := fun p ↦ p.1 - 2
    let R_E : ℝ × ℝ × ℝ → ℝ := fun p ↦ (p.1 - 2) + (p.1 - 1) ^ 2
    let B : ℝ → ℝ := fun _ ↦ 1
    let C : ℝ → ℝ := fun t ↦ Real.exp (-t)
    let E : ℝ → ℝ := fun t ↦ Real.exp (-t)
    IsHTrajectory R_B R_C R_E B C E ∧ IsHStarTrajectory B C E ∧
      R_C (2, 1, 1) = 0 ∧ 0 < R_E (2, 1, 1) ∧
      ∀ δ₂ > 0, ∀ ε₂ > 0, ∃ t ≥ 0,
        |derivWithin C (Ici 0) t| < δ₂ ∧
        ¬ (C (t + 1) / E (t + 1) < (1 + ε₂)⁻¹ * (C t / E t)) := by
  intro R_B R_C R_E B C E
  have hCd_at : ∀ t : ℝ, HasDerivAt C (-Real.exp (-t)) t := fun t ↦ by
    simpa [C] using (hasDerivAt_neg t).exp
  have hBd : ∀ t ≥ 0, derivWithin B (Ici 0) t = 0 := fun t ht ↦
    (hasDerivAt_const t (1 : ℝ)).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht)
  have hCd : ∀ t ≥ 0, derivWithin C (Ici 0) t = -Real.exp (-t) := fun t ht ↦
    (hCd_at t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht)
  have htraj : IsTrajectory B C E :=
    IsTrajectory.of_hasDerivWithinAt
      (fun _ _ ↦ ⟨zero_lt_one, Real.exp_pos _, Real.exp_pos _⟩)
      (fun t _ ↦ (hasDerivAt_const t (1 : ℝ)).hasDerivWithinAt) continuousOn_const
      (fun t _ ↦ (hCd_at t).hasDerivWithinAt)
      (Real.continuous_exp.comp continuous_neg).continuousOn.neg
      (fun t _ ↦ (hCd_at t).hasDerivWithinAt)
      (Real.continuous_exp.comp continuous_neg).continuousOn.neg
  have hsol : SolvesGModel R_B R_C R_E B C E := fun t ht ↦ by
    refine ⟨by rw [hBd t ht]; ring, ?_, ?_⟩
    · rw [hCd t ht]; dsimp [C, R_C, B]; ring
    · rw [hCd t ht]; dsimp [E, R_E, B]; ring
  have h1 : IsH1 R_B R_C R_E B C E :=
    ⟨contDiff_const.contDiffOn, (contDiff_fst.sub contDiff_const).contDiffOn,
      ((contDiff_fst.sub contDiff_const).add ((contDiff_fst.sub contDiff_const).pow 2)).contDiffOn,
      htraj, hsol⟩
  have h2 : IsH2 R_C R_E := fun p _ hrc ↦ by
    have hp1 : p.1 = 2 := sub_eq_zero.mp hrc
    dsimp [R_E]; rw [hp1]; norm_num
  have h3 : IsH3 C E := fun t ht ↦ le_rfl
  have hB : IsHB B C E := ⟨1, fun t ht ↦ by
    have hle : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
    refine ⟨by norm_num [B], ?_, ?_⟩
    · dsimp [C]; rw [abs_of_pos (Real.exp_pos _)]; exact hle
    · dsimp [E]; rw [abs_of_pos (Real.exp_pos _)]; exact hle⟩
  have hZ : IsHZ C E := fun h ↦ h
  have hH : IsHTrajectory R_B R_C R_E B C E := ⟨h1, h2, h3, hB, hZ⟩
  refine ⟨hH, hH.isHStarTrajectory, by norm_num [R_C], by norm_num [R_E], fun δ₂ hδ₂ ε₂ hε₂ ↦ ?_⟩
  let t : ℝ := max 0 (-Real.log (δ₂ / 2))
  refine ⟨t, le_max_left _ _, ?_, ?_⟩
  · rw [hCd t (le_max_left _ _), abs_neg, abs_of_pos (Real.exp_pos _)]
    have hge : -Real.log (δ₂ / 2) ≤ t := le_max_right _ _
    calc Real.exp (-t) ≤ Real.exp (Real.log (δ₂ / 2)) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = δ₂ / 2 := Real.exp_log (half_pos hδ₂)
      _ < δ₂ := half_lt_self hδ₂
  · dsimp [C, E]
    rw [div_self (Real.exp_pos _).ne', div_self (Real.exp_pos _).ne', mul_one]
    have hlt : (1 + ε₂)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    linarith

/-- **Counterexample to the Section 7 BKL domain `Ω_V = {E > 0}`** (`lines 720, 735–755`):
for the genuine H system `(R_B, R_C, R_E)(B, C, E) = (0, B - 2, 2 * B^2 - 3 * B)` on
`Ω = [0, ∞)^3` and positive trajectory `(B, C, E)(t) = (1, exp (-t), exp (-t))` — satisfying full
`IsHTrajectory`, non-vacuous `H₂`, and `R_C ≤ R_E` everywhere on `Ω` (so repaired
`tendsto_zero_of_isHTrajectory_via_bkl` proves `C, E → 0`) — the paper's domain choice
`Ω_V' := {B ≥ 0, C ≥ 0, E > 0}` is flow-invariant with `∇(C/E) · F ≤ 0` everywhere on `Ω_V'`, yet
the constant curve `Y(t) = (0, 0, 1)` is a doubly bounded two-sided solution in
`lyapunovZeroSet Ω_V' gradV F` (with `R_C(0, 0, 1) = -2 ≠ 0`), refuting the Section 7 Claim on
`{E > 0}` unless `Ω_V` restricts to `{C > 0, E > 0}`. -/
theorem section7_bkl_domain_counterexample :
    let E3 := EuclideanSpace ℝ (Fin 3)
    let R_B : ℝ × ℝ × ℝ → ℝ := fun _ ↦ 0
    let R_C : ℝ × ℝ × ℝ → ℝ := fun p ↦ p.1 - 2
    let R_E : ℝ × ℝ × ℝ → ℝ := fun p ↦ 2 * p.1 ^ 2 - 3 * p.1
    let B : ℝ → ℝ := fun _ ↦ 1
    let C : ℝ → ℝ := fun t ↦ Real.exp (-t)
    let E : ℝ → ℝ := fun t ↦ Real.exp (-t)
    let Ω_F : Set E3 := {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2}
    let Ω_V' : Set E3 := {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 < x 2}
    let F : E3 → E3 := fun x ↦
      !₂[x 0 * R_B (x 0, x 1, x 2), x 1 * R_C (x 0, x 1, x 2), x 2 * R_E (x 0, x 1, x 2)]
    let gradV : E3 → E3 := fun x ↦ !₂[0, (x 2)⁻¹, -x 1 / (x 2) ^ 2]
    let Y : ℝ → E3 := fun _ ↦ !₂[0, 0, 1]
    IsHTrajectory R_B R_C R_E B C E ∧ (∀ p ∈ omega3, R_C p ≤ R_E p) ∧
      R_C (2, 1, 1) = 0 ∧ 0 < R_E (2, 1, 1) ∧
      IsFlowInvariant F Ω_F Ω_V' ∧
      (∀ x ∈ Ω_V', HasFDerivWithinAt (fun z : E3 ↦ z 1 / z 2) (innerSL ℝ (gradV x)) Ω_V' x) ∧
      (∀ x ∈ Ω_V', inner ℝ (gradV x) (F x) ≤ 0) ∧
      IsDoublyBounded Y ∧ (∀ t : ℝ, Y t ∈ Ω_F ∧ HasDerivAt Y (F (Y t)) t) ∧
      (∀ t : ℝ, Y t ∈ lyapunovZeroSet Ω_V' gradV F) ∧
      R_C (0, 0, 1) ≠ 0 ∧
      (Tendsto C atTop (𝓝 0) ∧ Tendsto E atTop (𝓝 0)) := by
  intro E3 R_B R_C R_E B C E Ω_F Ω_V' F gradV Y
  have hCd_at : ∀ t : ℝ, HasDerivAt C (-Real.exp (-t)) t := fun t ↦ by
    simpa [C] using (hasDerivAt_neg t).exp
  have hBd : ∀ t ≥ 0, derivWithin B (Ici 0) t = 0 := fun t ht ↦
    (hasDerivAt_const t (1 : ℝ)).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht)
  have hCd : ∀ t ≥ 0, derivWithin C (Ici 0) t = -Real.exp (-t) := fun t ht ↦
    (hCd_at t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht)
  have htraj : IsTrajectory B C E :=
    IsTrajectory.of_hasDerivWithinAt
      (fun _ _ ↦ ⟨zero_lt_one, Real.exp_pos _, Real.exp_pos _⟩)
      (fun t _ ↦ (hasDerivAt_const t (1 : ℝ)).hasDerivWithinAt) continuousOn_const
      (fun t _ ↦ (hCd_at t).hasDerivWithinAt)
      (Real.continuous_exp.comp continuous_neg).continuousOn.neg
      (fun t _ ↦ (hCd_at t).hasDerivWithinAt)
      (Real.continuous_exp.comp continuous_neg).continuousOn.neg
  have hsol : SolvesGModel R_B R_C R_E B C E := fun t ht ↦ by
    refine ⟨by rw [hBd t ht]; ring, ?_, ?_⟩
    · rw [hCd t ht]; dsimp [C, R_C, B]; ring
    · rw [hCd t ht]; dsimp [E, R_E, B]; ring
  have hRE_cd : ContDiff ℝ 1 R_E :=
    ((contDiff_const.mul (contDiff_fst.pow 2)).sub (contDiff_const.mul contDiff_fst))
  have h1 : IsH1 R_B R_C R_E B C E :=
    ⟨contDiff_const.contDiffOn, (contDiff_fst.sub contDiff_const).contDiffOn,
      hRE_cd.contDiffOn, htraj, hsol⟩
  have h2 : IsH2 R_C R_E := fun p _ hrc ↦ by
    have hp1 : p.1 = 2 := sub_eq_zero.mp hrc
    dsimp [R_E]; rw [hp1]; norm_num
  have h3 : IsH3 C E := fun t ht ↦ le_rfl
  have hB : IsHB B C E := ⟨1, fun t ht ↦ by
    have hle : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
    refine ⟨by norm_num [B], ?_, ?_⟩
    · dsimp [C]; rw [abs_of_pos (Real.exp_pos _)]; exact hle
    · dsimp [E]; rw [abs_of_pos (Real.exp_pos _)]; exact hle⟩
  have hZ : IsHZ C E := fun h ↦ h
  have hH : IsHTrajectory R_B R_C R_E B C E := ⟨h1, h2, h3, hB, hZ⟩
  have hR_le : ∀ p ∈ omega3, R_C p ≤ R_E p := fun p _ ↦ by
    dsimp [R_C, R_E]; linarith [sq_nonneg (p.1 - 1)]
  have hinv : IsFlowInvariant F Ω_F Ω_V' := by
    refine ⟨fun _ hx ↦ ⟨hx.1, hx.2.1, hx.2.2.le⟩, fun Z hZ hZ0 t ↦ ?_⟩
    let p0 : E3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
    let p1 : E3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)
    let p2 : E3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)
    let a : ℝ := min 0 t
    let b : ℝ := max 0 t
    have hZ_cont : Continuous Z :=
      continuous_iff_continuousAt.mpr fun s ↦ (hZ s).2.continuousAt
    have hE_deriv : ∀ s : ℝ,
        HasDerivAt (fun r ↦ Z r 2) (Z s 2 * R_E (Z s 0, Z s 1, Z s 2)) s := fun s ↦ by
      have hcomp := p2.hasFDerivAt.comp_hasDerivAt s (hZ s).2
      have hval : p2 (F (Z s)) = Z s 2 * R_E (Z s 0, Z s 1, Z s 2) := by
        change (!₂[Z s 0 * R_B (Z s 0, Z s 1, Z s 2), Z s 1 * R_C (Z s 0, Z s 1, Z s 2),
          Z s 2 * R_E (Z s 0, Z s 1, Z s 2)] : E3) 2 = _
        simp
      exact hcomp.congr_deriv hval
    have hRE_cont : Continuous (fun s ↦ R_E (Z s 0, Z s 1, Z s 2)) :=
      hRE_cd.continuous.comp
        ((p0.continuous.comp hZ_cont).prodMk
          ((p1.continuous.comp hZ_cont).prodMk (p2.continuous.comp hZ_cont)))
    obtain ⟨KE, hKE⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hRE_cont.continuousOn (s := Icc a b))
    refine ⟨(hZ t).1.1, (hZ t).1.2.1, ?_⟩
    rcases (hZ t).1.2.2.eq_or_lt with h0 | hpos
    · have hbd : ∀ x ∈ Icc a b,
          ‖Z x 2 * R_E (Z x 0, Z x 1, Z x 2)‖ ≤ max KE 0 * ‖Z x 2‖ := fun x hx ↦ by
        have hle : |R_E (Z x 0, Z x 1, Z x 2)| ≤ KE := by
          simpa only [Real.norm_eq_abs] using hKE x hx
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hle.trans (le_max_left _ _)) (abs_nonneg _)
      have hall := TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc
        (f := fun r ↦ Z r 2) (f' := fun r ↦ Z r 2 * R_E (Z r 0, Z r 1, Z r 2)) (K := max KE 0)
        (fun x _ ↦ (hE_deriv x).hasDerivWithinAt) hbd ⟨min_le_right 0 t, le_max_right 0 t⟩ h0.symm
      linarith [hZ0.2.2, hall 0 ⟨min_le_left 0 t, le_max_left 0 t⟩]
    · exact hpos
  have hV_grad : ∀ x ∈ Ω_V',
      HasFDerivWithinAt (fun z : E3 ↦ z 1 / z 2) (innerSL ℝ (gradV x)) Ω_V' x := by
    intro x hx
    let p1 : E3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)
    let p2 : E3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)
    have hp1 : p1 = fun z : E3 ↦ z 1 := rfl
    have hp2 : p2 = fun z : E3 ↦ z 2 := rfl
    have hinv : HasFDerivAt (fun z : E3 ↦ (p2 z)⁻¹) (-(x 2 ^ 2)⁻¹ • p2) x :=
      (hasDerivAt_inv hx.2.2.ne').comp_hasFDerivAt x p2.hasFDerivAt
    have hmul := p1.hasFDerivAt.mul hinv
    have hV_eq : (fun z : E3 ↦ z 1 / z 2) = ⇑p1 * fun z : E3 ↦ (p2 z)⁻¹ :=
      funext fun z ↦ div_eq_mul_inv (z 1) (z 2)
    rw [← hV_eq] at hmul
    have heq : x 1 • (-(x 2 ^ 2)⁻¹ • p2) + (x 2)⁻¹ • p1 = innerSL ℝ (gradV x) := by
      ext y
      rw [add_apply, smul_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, innerSL_apply_apply, PiLp.inner_apply (𝕜 := ℝ), Fin.sum_univ_three]
      simp only [gradV, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
        RCLike.inner_apply, conj_trivial, hp1, hp2]
      field_simp [hx.2.2.ne']
      ring
    exact (hmul.congr_fderiv heq).hasFDerivWithinAt
  have hV_dot : ∀ x ∈ Ω_V', inner ℝ (gradV x) (F x) ≤ 0 := fun x hx ↦ by
    have heq : inner ℝ (gradV x) (F x) =
        (R_C (x 0, x 1, x 2) - R_E (x 0, x 1, x 2)) * (x 1 / x 2) := by
      rw [PiLp.inner_apply (𝕜 := ℝ), Fin.sum_univ_three]
      simp only [gradV, F, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
        RCLike.inner_apply, conj_trivial]
      field_simp [hx.2.2.ne']
      ring
    rw [heq]
    exact mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (hR_le (x 0, x 1, x 2) (mem_omega3_iff.mpr ⟨hx.1, hx.2.1, hx.2.2.le⟩)))
      (div_nonneg hx.2.1 hx.2.2.le)
  have hY_bdd : IsDoublyBounded Y := by
    refine ⟨1, zero_lt_one, fun t ↦ ?_⟩
    have hsq : ‖Y t‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [Y, Fin.sum_univ_three]
    nlinarith [norm_nonneg (Y t)]
  have hFY0 : ∀ t : ℝ, F (Y t) = 0 := fun t ↦ by
    ext i
    fin_cases i <;> simp [F, Y, R_B, R_C, R_E]
  have hY_sol : ∀ t : ℝ, Y t ∈ Ω_F ∧ HasDerivAt Y (F (Y t)) t := fun t ↦ by
    refine ⟨⟨by simp [Y], by simp [Y], by simp [Y]⟩, ?_⟩
    rw [hFY0 t]
    exact hasDerivAt_const t (!₂[(0 : ℝ), 0, 1] : E3)
  have hY_D : ∀ t : ℝ, Y t ∈ lyapunovZeroSet Ω_V' gradV F := fun t ↦ by
    rw [mem_lyapunovZeroSet_iff, hFY0 t, inner_zero_right]
    exact ⟨⟨by simp [Y], by simp [Y], by simp [Y]⟩, rfl⟩
  exact ⟨hH, hR_le, by norm_num [R_C], by norm_num [R_E], hinv, hV_grad, hV_dot,
    hY_bdd, hY_sol, hY_D, by norm_num [R_C], tendsto_zero_of_isHTrajectory_via_bkl hH hR_le⟩

/-- **Counterexample to printed `Eqs. (9.5)` and `(9.7)–(9.10)`** (`lines 851–868`):
for the valid Elite-dominated downward-mobility equilibrium `(B_Env, B_Stor, C, E) = (2, 2, 1, 1)`
with parameters `(4, 2, 1/2, 2, 1, 1, 2, -1, 1, 1/3)` (`Z = 1/3 < 1`, `κ Z = 2/3 ≤ 1`),
the printed formula `Eq. (9.5)` (`ξ₁ + (ξ₂ - ξ₁)/ρ * Z`), the printed formula `Eq. (9.10)` for
`E^e` (`(ξ₁ - ξ₂)/ξ₁ * B_Stor - C`), and the printed quadratic formula `Eqs. (9.7)–(9.10)` for
`B_Env^e` all disagree with the true equilibrium values. -/
theorem downwardMobility_printedEqs_counterexample :
    let lam : ℝ := 4; let gam : ℝ := 2; let eps : ℝ := 1 / 2; let rho : ℝ := 2
    let nu : ℝ := 1; let sigma : ℝ := 1; let kap : ℝ := 2; let xi1 : ℝ := -1
    let xi2 : ℝ := 1; let mu : ℝ := 1 / 3
    let BEnv : ℝ := 2; let BStor : ℝ := 2; let C : ℝ := 1; let E : ℝ := 1
    let Z := handyZ rho kap BStor C E
    let L1 := gam * xi1 * (xi2 - xi1) * (kap * sigma + 1) / (sigma + eps * rho)
    let L2 := gam * xi1 * mu / nu
    let disc := (lam * L1) ^ 2 + L2 ^ 2 - 6 * lam * L1 * L2 - 4 * lam * xi1 ^ 2 * L1
    let L3 := Real.sqrt disc / L1
    IsHandyMobilityParams lam gam eps rho nu sigma kap xi1 xi2 mu ∧
      IsDownwardMobilityEq lam gam eps rho nu sigma kap xi1 xi2 mu BEnv BStor C E ∧
      Z < 1 ∧ kap * Z ≤ 1 ∧
      xi1 + (xi2 - xi1) / rho * Z ≠ handyG xi1 xi2 Z ∧
      (xi1 - xi2) / xi1 * BStor - C ≠ E ∧
      0 ≤ disc ∧ (-L3 - (lam * L1 - L2)) / (2 * L1) ≠ BEnv := by
  intro lam gam eps rho nu sigma kap xi1 xi2 mu BEnv BStor C E Z L1 L2 disc L3
  obtain ⟨hp, heq, hZ, hkZ⟩ := exists_downwardMobilityEq_witness
  have hZ' : Z = 1 / 3 := hZ
  have hL1_val : L1 = -6 := by
    dsimp [L1, gam, xi1, xi2, kap, sigma, eps, rho]; norm_num
  have hL2_val : L2 = -2 / 3 := by
    dsimp [L2, gam, xi1, mu, nu]; norm_num
  have hdisc_val : disc = 5188 / 9 := by
    dsimp [disc]
    rw [hL1_val, hL2_val]
    norm_num [lam, xi1]
  refine ⟨hp, heq, by rw [hZ']; norm_num, by rw [hZ']; norm_num, ?_, ?_, ?_, ?_⟩
  · rw [hZ', handyG_def]; norm_num [xi1, xi2, rho]
  · norm_num [xi1, xi2, BStor, C, E]
  · rw [hdisc_val]; norm_num
  · intro hbad
    have hsqrt_pos : 0 < Real.sqrt disc := Real.sqrt_pos.mpr (by rw [hdisc_val]; norm_num)
    have hL3_neg : L3 < 0 := div_neg_of_pos_of_neg hsqrt_pos (by rw [hL1_val]; norm_num)
    have hnum_pos : 0 < -L3 - (lam * L1 - L2) := by
      dsimp [lam]; rw [hL1_val, hL2_val]; linarith
    have hneg : (-L3 - (lam * L1 - L2)) / (2 * L1) < 0 := by
      refine div_neg_of_pos_of_neg hnum_pos ?_
      rw [hL1_val]; norm_num
    dsimp [BEnv] at hbad
    linarith

/-- **Counterexample to Section 5 `H₄` identity `\max {x (1 - x / λ)} = (λ / 2)^2`**
(`lines 601–607`): at `λ = 1/2` and `x = 1/4`, `x * (1 - x / λ) = 1/8 > (λ / 2)^2 = 1/16`,
whereas the actual sharp upper bound is `x * (1 - x / λ) ≤ λ / 4` (proved for all `λ > 0`). -/
theorem h4_quadratic_max_counterexample :
    (∀ lam > 0, ∀ x : ℝ, x * (1 - x / lam) ≤ lam / 4) ∧
      ∃ lam > 0, ∃ x : ℝ, (lam / 2) ^ 2 < x * (1 - x / lam) := by
  refine ⟨fun lam hlam x ↦ ?_, 1 / 2, by norm_num, 1 / 4, by norm_num⟩
  have heq : x * (1 - x / lam) = lam / 4 - (x - lam / 2) ^ 2 / lam := by
    field_simp [hlam.ne']; ring
  rw [heq]
  linarith [div_nonneg (sq_nonneg (x - lam / 2)) hlam.le]

end NecessityAndErrata

end Papers.arxiv_1908_02870

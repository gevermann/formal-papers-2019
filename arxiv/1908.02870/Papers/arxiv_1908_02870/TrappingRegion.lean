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
public import Mathlib.Analysis.Complex.Exponential

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Trapping Regions (`H₄`, `H₅`) and Joint Non-Vacuity Witnesses

This module formalizes Section 4 of Naghmeh Akhavan and James A. Yorke,
*Population collapse in Elite-dominated societies: A differential equations model without
differential equations* (`arXiv:1908.02870v1`, `main.tex`),
constructing a compact forward-invariant trapping box
$\Gamma = [0, B_4] \times [0, C_5] \times [0, C_5]$ that implies boundedness `H_B` from `H₁*`,
`H₄`, and `H₅`, together with concrete non-degenerate intended-domain witnesses.

## Main declarations

* `Papers.arxiv_1908_02870.IsH4`, `Papers.arxiv_1908_02870.IsH5`,
  `Papers.arxiv_1908_02870.trappingBox`, `Papers.arxiv_1908_02870.IsTrappingRegion`.
* `Papers.arxiv_1908_02870.exists_trappingBox_invariant_and_isHB`: trapping region invariance
  and boundedness from `H₁*`, `H₄`, and `H₅`.
* `Papers.arxiv_1908_02870.concreteHTrajectory_witness`,
  `Papers.arxiv_1908_02870.concreteTrapping_witness`: joint non-vacuity witnesses.

## Source correspondence

* Section 4, Proposition 5 (`lines 331–386`): `IsH4`, `IsH5`,
  `trappingBox`, `IsTrappingRegion`, `exists_trappingBox_invariant_and_isHB`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_1908_02870

section TrappingRegion

/-- Hypothesis `H₄`: there exists $B_4 > 0$ such that $B(t) \ge B_4 \implies B'(t) < 0$ for all
$t \ge 0$. -/
def IsH4 (B : ℝ → ℝ) : Prop :=
  ∃ B₄ > 0, ∀ t ≥ 0, B₄ ≤ B t → derivWithin B (Ici 0) t < 0

/-- Definitional equality for `Papers.arxiv_1908_02870.IsH4`. -/
lemma isH4_def (B : ℝ → ℝ) :
    IsH4 B = (∃ B₄ > 0, ∀ t ≥ 0, B₄ ≤ B t → derivWithin B (Ici 0) t < 0) := rfl

/-- Hypothesis `H₅`: for each $B_4 > 0$, there exists $C_5 > 0$ such that
$B(t) \le B_4$ and $C(t) + E(t) \ge C_5$ imply $C'(t) \le 0$ and $E'(t) \le 0$ for all $t \ge 0$. -/
def IsH5 (B C E : ℝ → ℝ) : Prop :=
  ∀ B₄ > 0, ∃ C₅ > 0, ∀ t ≥ 0, B t ≤ B₄ → C₅ ≤ C t + E t →
    derivWithin C (Ici 0) t ≤ 0 ∧ derivWithin E (Ici 0) t ≤ 0

/-- Definitional equality for `Papers.arxiv_1908_02870.IsH5`. -/
lemma isH5_def (B C E : ℝ → ℝ) :
    IsH5 B C E =
      (∀ B₄ > 0, ∃ C₅ > 0, ∀ t ≥ 0, B t ≤ B₄ → C₅ ≤ C t + E t →
        derivWithin C (Ici 0) t ≤ 0 ∧ derivWithin E (Ici 0) t ≤ 0) := rfl

/-- Compact trapping box $\Gamma = [0, B_4] \times [0, C_5] \times [0, C_5]$. -/
def trappingBox (B₄ C₅ : ℝ) : Set (ℝ × ℝ × ℝ) :=
  Icc 0 B₄ ×ˢ Icc 0 C₅ ×ˢ Icc 0 C₅

/-- Definitional equality for `Papers.arxiv_1908_02870.trappingBox`. -/
lemma trappingBox_def (B₄ C₅ : ℝ) :
    trappingBox B₄ C₅ = Icc 0 B₄ ×ˢ Icc 0 C₅ ×ˢ Icc 0 C₅ := rfl

/-- Membership characterization for `Papers.arxiv_1908_02870.trappingBox`. -/
@[simp, grind =]
theorem mem_trappingBox_iff {B₄ C₅ : ℝ} {p : ℝ × ℝ × ℝ} :
    p ∈ trappingBox B₄ C₅ ↔ (0 ≤ p.1 ∧ p.1 ≤ B₄) ∧ (0 ≤ p.2.1 ∧ p.2.1 ≤ C₅) ∧
      (0 ≤ p.2.2 ∧ p.2.2 ≤ C₅) :=
  Iff.rfl

/-- A compact set $\Gamma$ is forward-invariant (a trapping region) along $(B, C, E)$ if
entering $\Gamma$ at any $t_1 \ge 0$ forces $(B(t), C(t), E(t)) \in \Gamma$ for all $t \ge t_1$. -/
def IsTrappingRegion (Γ : Set (ℝ × ℝ × ℝ)) (B C E : ℝ → ℝ) : Prop :=
  IsCompact Γ ∧ ∀ t₁ ≥ 0, (B t₁, C t₁, E t₁) ∈ Γ → ∀ t ≥ t₁, (B t, C t, E t) ∈ Γ

/-- Definitional equality for `Papers.arxiv_1908_02870.IsTrappingRegion`. -/
lemma isTrappingRegion_def (Γ : Set (ℝ × ℝ × ℝ)) (B C E : ℝ → ℝ) :
    IsTrappingRegion Γ B C E =
      (IsCompact Γ ∧ ∀ t₁ ≥ 0, (B t₁, C t₁, E t₁) ∈ Γ → ∀ t ≥ t₁, (B t, C t, E t) ∈ Γ) := rfl

private lemma hasDerivWithinAt_shift_Ici {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Ici 0))
    {t₁ s : ℝ} (ht₁ : 0 ≤ t₁) (hs : 0 ≤ s) :
    HasDerivWithinAt (fun u ↦ f (t₁ + u)) (derivWithin f (Ici 0) (t₁ + s)) (Ici s) s := by
  have hfd : HasDerivWithinAt f (derivWithin f (Ici 0) (t₁ + s)) (Ici 0) (t₁ + s) :=
    ((hf.differentiableOn one_ne_zero) (t₁ + s) (add_nonneg ht₁ hs)).hasDerivWithinAt
  have hshift : HasDerivWithinAt (fun u ↦ t₁ + u) 1 (Ici s) s := by
    simpa using ((hasDerivAt_id s).const_add t₁).hasDerivWithinAt
  have hmaps : MapsTo (fun u ↦ t₁ + u) (Ici s) (Ici 0) := fun u hu ↦ add_nonneg ht₁ (hs.trans hu)
  simpa only [Function.comp_def, one_smul] using hfd.scomp s hshift hmaps

/-- **Trapping region invariance and boundedness** (Proposition 5): assuming `H₁*`, `H₄`,
and `H₅`, there exist $B_4 \ge B(0)$ and $C_5 \ge \max(C(0), E(0))$ such that
$\Gamma = [0, B_4] \times [0, C_5] \times [0, C_5]$ is a compact trapping region containing
$(B(0), C(0), E(0))$ and the trajectory satisfies `H_B`. -/
theorem exists_trappingBox_invariant_and_isHB {B C E : ℝ → ℝ}
    (h1 : IsH1Star B C E) (h4 : IsH4 B) (h5 : IsH5 B C E) :
    ∃ B₄ C₅ : ℝ, 0 < B₄ ∧ 0 < C₅ ∧ B 0 ≤ B₄ ∧ max (C 0) (E 0) ≤ C₅ ∧
      (B 0, C 0, E 0) ∈ trappingBox B₄ C₅ ∧
      IsTrappingRegion (trappingBox B₄ C₅) B C E ∧
      IsHB B C E := by
  have htraj := h1.isTrajectory
  obtain ⟨B₄₀, hB₄₀_pos, hB₄₀⟩ := h4
  let B₄ : ℝ := max B₄₀ (B 0)
  have hB₄_pos : 0 < B₄ := lt_of_lt_of_le hB₄₀_pos (le_max_left _ _)
  have hB₀_le : B 0 ≤ B₄ := le_max_right _ _
  obtain ⟨C₅₀, hC₅₀_pos, hC₅₀⟩ := h5 B₄ hB₄_pos
  let C₅ : ℝ := max C₅₀ (max (C 0) (E 0))
  have hC₅_pos : 0 < C₅ := lt_of_lt_of_le hC₅₀_pos (le_max_left _ _)
  have hCE₀_le : max (C 0) (E 0) ≤ C₅ := le_max_right _ _
  have htrap : IsTrappingRegion (trappingBox B₄ C₅) B C E := by
    refine ⟨isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc), fun t₁ ht₁ hm₁ t ht ↦ ?_⟩
    have hshift_B_cont : ContinuousOn (fun s ↦ B (t₁ + s)) (Ici 0) :=
      htraj.contDiffOn_B.continuousOn.comp (continuous_const.add continuous_id).continuousOn
        fun s hs ↦ add_nonneg ht₁ hs
    have hshift_C_cont : ContinuousOn (fun s ↦ C (t₁ + s)) (Ici 0) :=
      htraj.contDiffOn_C.continuousOn.comp (continuous_const.add continuous_id).continuousOn
        fun s hs ↦ add_nonneg ht₁ hs
    have hshift_E_cont : ContinuousOn (fun s ↦ E (t₁ + s)) (Ici 0) :=
      htraj.contDiffOn_E.continuousOn.comp (continuous_const.add continuous_id).continuousOn
        fun s hs ↦ add_nonneg ht₁ hs
    have hB_le : ∀ s ≥ 0, B (t₁ + s) ≤ B₄ :=
      ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici hshift_B_cont
        (fun s hs ↦ hasDerivWithinAt_shift_Ici htraj.contDiffOn_B ht₁ hs)
        (by simpa using hm₁.1.2)
        (fun s hs hgt ↦ (hB₄₀ (t₁ + s) (add_nonneg ht₁ hs)
          ((le_max_left _ _).trans hgt.le)).le)
    have hC_le : ∀ s ≥ 0, C (t₁ + s) ≤ C₅ :=
      ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici hshift_C_cont
        (fun s hs ↦ hasDerivWithinAt_shift_Ici htraj.contDiffOn_C ht₁ hs)
        (by simpa using hm₁.2.1.2)
        (fun s hs hgt ↦ by
          have hE_pos := htraj.E_pos (add_nonneg ht₁ hs)
          have hsum : C₅₀ ≤ C (t₁ + s) + E (t₁ + s) :=
            (le_max_left _ _).trans (by linarith)
          exact (hC₅₀ (t₁ + s) (add_nonneg ht₁ hs) (hB_le s hs) hsum).1)
    have hE_le : ∀ s ≥ 0, E (t₁ + s) ≤ C₅ :=
      ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici hshift_E_cont
        (fun s hs ↦ hasDerivWithinAt_shift_Ici htraj.contDiffOn_E ht₁ hs)
        (by simpa using hm₁.2.2.2)
        (fun s hs hgt ↦ by
          have hC_pos := htraj.C_pos (add_nonneg ht₁ hs)
          have hsum : C₅₀ ≤ C (t₁ + s) + E (t₁ + s) :=
            (le_max_left _ _).trans (by linarith)
          exact (hC₅₀ (t₁ + s) (add_nonneg ht₁ hs) (hB_le s hs) hsum).2)
    have hpos := htraj.pos (ht₁.trans ht)
    have hsub0 : 0 ≤ t - t₁ := sub_nonneg.mpr ht
    have hadd : t₁ + (t - t₁) = t := add_sub_cancel t₁ t
    refine ⟨⟨hpos.1.le, hadd ▸ hB_le (t - t₁) hsub0⟩,
      ⟨hpos.2.1.le, hadd ▸ hC_le (t - t₁) hsub0⟩,
      ⟨hpos.2.2.le, hadd ▸ hE_le (t - t₁) hsub0⟩⟩
  have hmem0 : (B 0, C 0, E 0) ∈ trappingBox B₄ C₅ := by
    have hpos0 := htraj.pos le_rfl
    exact ⟨⟨hpos0.1.le, hB₀_le⟩,
      ⟨hpos0.2.1.le, (le_max_left _ _).trans hCE₀_le⟩,
      ⟨hpos0.2.2.le, (le_max_right _ _).trans hCE₀_le⟩⟩
  have hB : IsHB B C E := by
    refine ⟨max B₄ C₅, fun t ht ↦ ?_⟩
    have hm := htrap.2 0 le_rfl hmem0 t ht
    have hp := htraj.pos ht
    rw [abs_of_pos hp.1, abs_of_pos hp.2.1, abs_of_pos hp.2.2]
    exact ⟨hm.1.2.trans (le_max_left _ _),
      hm.2.1.2.trans (le_max_right _ _),
      hm.2.2.2.trans (le_max_right _ _)⟩
  exact ⟨B₄, C₅, hB₄_pos, hC₅_pos, hB₀_le, hCE₀_le, hmem0, htrap, hB⟩

/-! ### Joint Non-Vacuity Witnesses -/

section Witnesses

/-- Explicit non-degenerate H trajectory with non-vacuous `H₂`, positive everywhere, bounded,
and satisfying all H and H* hypotheses: `R_B(B, C, E) = -1`, `R_C(B, C, E) = B - 2`,
`R_E(B, C, E) = (B - 2) + (B - 1)^2` along
`B(t) = 2 * exp (-t)`, `C(t) = exp (2 - 2 * exp (-t) - 2 * t)`,
`E(t) = exp (-2 * exp (-2 * t) + 2 * exp (-t) - t)`. -/
theorem concreteHTrajectory_witness :
    let R_B : ℝ × ℝ × ℝ → ℝ := fun _ ↦ -1
    let R_C : ℝ × ℝ × ℝ → ℝ := fun p ↦ p.1 - 2
    let R_E : ℝ × ℝ × ℝ → ℝ := fun p ↦ (p.1 - 2) + (p.1 - 1) ^ 2
    let B : ℝ → ℝ := fun t ↦ 2 * Real.exp (-t)
    let C : ℝ → ℝ := fun t ↦ Real.exp (2 - 2 * Real.exp (-t) - 2 * t)
    let E : ℝ → ℝ := fun t ↦ Real.exp (-2 * Real.exp (-2 * t) + 2 * Real.exp (-t) - t)
    IsHTrajectory R_B R_C R_E B C E ∧ IsHStarTrajectory B C E ∧
      (∀ p ∈ omega3, ¬ (IsEquilibrium3 R_B R_C R_E p ∧ 0 < p.2.1 ∧ 0 < p.2.2)) ∧
      R_C (2, 1, 1) = 0 ∧ 0 < R_E (2, 1, 1) := by
  intro R_B R_C R_E B C E
  have hB_deriv : ∀ t : ℝ, HasDerivAt B (B t * R_B (B t, C t, E t)) t := fun t ↦ by
    have hd : HasDerivAt (fun s : ℝ ↦ 2 * Real.exp (-s)) (2 * (Real.exp (-t) * (-1))) t :=
      (hasDerivAt_neg t).exp.const_mul 2
    exact hd.congr_deriv (by dsimp [B, R_B]; ring)
  have hC_deriv : ∀ t : ℝ, HasDerivAt C (C t * R_C (B t, C t, E t)) t := fun t ↦ by
    have hexp : HasDerivAt (fun s : ℝ ↦ 2 - 2 * Real.exp (-s) - 2 * s)
        (0 - 2 * (Real.exp (-t) * (-1)) - 2 * 1) t :=
      ((hasDerivAt_const t 2).sub ((hasDerivAt_neg t).exp.const_mul 2)).sub
        ((hasDerivAt_id t).const_mul 2)
    exact hexp.exp.congr_deriv (by dsimp [C, B, R_C]; ring)
  have hE_deriv : ∀ t : ℝ, HasDerivAt E (E t * R_E (B t, C t, E t)) t := fun t ↦ by
    have h2 : HasDerivAt (fun s : ℝ ↦ (-2 : ℝ) * s) (-2) t := by
      simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
    have hexp : HasDerivAt (fun s : ℝ ↦ -2 * Real.exp (-2 * s) + 2 * Real.exp (-s) - s)
        (-2 * (Real.exp (-2 * t) * (-2)) + 2 * (Real.exp (-t) * (-1)) - 1) t :=
      ((h2.exp.const_mul (-2)).add ((hasDerivAt_neg t).exp.const_mul 2)).sub (hasDerivAt_id t)
    have hsq : (Real.exp (-t)) ^ 2 = Real.exp (-2 * t) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have heq_alg : E t * (Real.exp (-2 * t) * 4 + Real.exp (-t) * (-2) - 1) =
        E t * R_E (B t, C t, E t) := by
      calc E t * (Real.exp (-2 * t) * 4 + Real.exp (-t) * (-2) - 1)
          = E t * (Real.exp (-t) ^ 2 * 4 + Real.exp (-t) * (-2) - 1) := by rw [hsq]
        _ = E t * R_E (B t, C t, E t) := by dsimp [R_E, B]; ring
    exact hexp.exp.congr_deriv (by
      calc Real.exp (-2 * Real.exp (-2 * t) + 2 * Real.exp (-t) - t) *
            (-2 * (Real.exp (-2 * t) * -2) + 2 * (Real.exp (-t) * -1) - 1)
          = E t * (Real.exp (-2 * t) * 4 + Real.exp (-t) * (-2) - 1) := by dsimp [E]; ring
        _ = E t * R_E (B t, C t, E t) := heq_alg)
  have htraj : IsTrajectory B C E := by
    refine IsTrajectory.of_hasDerivWithinAt
      (fun t _ ↦ ⟨mul_pos two_pos (Real.exp_pos _), Real.exp_pos _, Real.exp_pos _⟩)
      (fun t _ ↦ (hB_deriv t).hasDerivWithinAt) (by dsimp [B, R_B]; fun_prop)
      (fun t _ ↦ (hC_deriv t).hasDerivWithinAt) (by dsimp [C, B, R_C]; fun_prop)
      (fun t _ ↦ (hE_deriv t).hasDerivWithinAt) (by dsimp [E, B, R_E]; fun_prop)
  have hsol : SolvesGModel R_B R_C R_E B C E := fun t ht ↦
    ⟨(hB_deriv t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht),
     (hC_deriv t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht),
     (hE_deriv t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht)⟩
  have h1 : IsH1 R_B R_C R_E B C E := by
    refine ⟨contDiff_const.contDiffOn, (contDiff_fst.sub contDiff_const).contDiffOn,
      ((contDiff_fst.sub contDiff_const).add
        ((contDiff_fst.sub contDiff_const).pow 2)).contDiffOn,
      htraj, hsol⟩
  have h2 : IsH2 R_C R_E := fun p _ hrc ↦ by
    have hp1 : p.1 = 2 := sub_eq_zero.mp hrc
    dsimp [R_E]; rw [hp1]; norm_num
  have h3 : IsH3 C E := fun t ht ↦ by
    rw [(hsol t ht).2.1, mul_div_cancel_left₀ _ (htraj.C_pos ht).ne',
      (hsol t ht).2.2, mul_div_cancel_left₀ _ (htraj.E_pos ht).ne']
    dsimp [R_C, R_E]
    linarith [sq_nonneg (B t - 1)]
  have hB : IsHB B C E := by
    refine ⟨Real.exp 2, fun t ht ↦ ?_⟩
    have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
    have hexp2_le : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h2_le_e2 : (2 : ℝ) ≤ Real.exp 2 := by
      have h1e := Real.add_one_le_exp (2 : ℝ); linarith
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_of_pos (htraj.B_pos ht)]; dsimp [B]; nlinarith
    · rw [abs_of_pos (htraj.C_pos ht)]; dsimp [C]
      exact Real.exp_le_exp.mpr (by linarith [Real.exp_pos (-t)])
    · rw [abs_of_pos (htraj.E_pos ht)]; dsimp [E]
      exact Real.exp_le_exp.mpr (by linarith [Real.exp_pos (-2 * t)])
  have hE_lim : Tendsto E atTop (𝓝 0) := by
    have hle : ∀ t ≥ 0, E t ≤ Real.exp 2 * Real.exp (-t) := fun t ht ↦ by
      dsimp [E]
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr
        (by linarith [Real.exp_pos (-2 * t), Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)])
    have hup : Tendsto (fun t : ℝ ↦ Real.exp 2 * Real.exp (-t)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using
        (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul (Real.exp 2)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (Eventually.of_forall fun t ↦ (Real.exp_pos _).le)
      (eventually_ge_atTop 0 |>.mono hle)
  have hZ : IsHZ C E := fun _ ↦ hE_lim
  have hH : IsHTrajectory R_B R_C R_E B C E := ⟨h1, h2, h3, hB, hZ⟩
  refine ⟨hH, hH.isHStarTrajectory, fun p hp ↦ ?_, by norm_num [R_C], by norm_num [R_E]⟩
  intro hbad
  exact not_exists_equilibrium_pos_of_isH2 h2 ⟨p, hbad⟩

/-- Explicit joint witness for `H₁*`, `H₄`, `H₅`, and the trapping box theorem
(Proposition 5): `B(t) = 2 * exp (-t)`, `C(t) = exp (-t)`, `E(t) = exp (-t)`. -/
theorem concreteTrapping_witness :
    let B : ℝ → ℝ := fun t ↦ 2 * Real.exp (-t)
    let C : ℝ → ℝ := fun t ↦ Real.exp (-t)
    let E : ℝ → ℝ := fun t ↦ Real.exp (-t)
    IsH1Star B C E ∧ IsH4 B ∧ IsH5 B C E ∧
      (∃ B₄ C₅ : ℝ, 0 < B₄ ∧ 0 < C₅ ∧ (B 0, C 0, E 0) ∈ trappingBox B₄ C₅ ∧
        IsTrappingRegion (trappingBox B₄ C₅) B C E ∧ IsHB B C E) := by
  intro B C E
  have hBd : ∀ t : ℝ, HasDerivAt B (-B t) t := fun t ↦ by
    have h := (hasDerivAt_neg t).exp.const_mul 2
    exact h.congr_deriv (by dsimp [B]; ring)
  have hCd : ∀ t : ℝ, HasDerivAt C (-C t) t := fun t ↦ by
    simpa [C] using (hasDerivAt_neg t).exp
  have htraj : IsTrajectory B C E :=
    IsTrajectory.of_hasDerivWithinAt
      (fun _ _ ↦ ⟨mul_pos two_pos (Real.exp_pos _), Real.exp_pos _, Real.exp_pos _⟩)
      (fun t _ ↦ (hBd t).hasDerivWithinAt) (by dsimp [B]; fun_prop)
      (fun t _ ↦ (hCd t).hasDerivWithinAt) (by dsimp [C]; fun_prop)
      (fun t _ ↦ (hCd t).hasDerivWithinAt) (by dsimp [C]; fun_prop)
  have hBd_w : ∀ t ≥ 0, derivWithin B (Ici 0) t = -B t := fun t ht ↦
    (hBd t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht)
  have hCd_w : ∀ t ≥ 0, derivWithin C (Ici 0) t = -C t := fun t ht ↦
    (hCd t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht)
  have hEd_w : ∀ t ≥ 0, derivWithin E (Ici 0) t = -E t := hCd_w
  have h1s : IsH1Star B C E := by
    refine ⟨htraj, fun ⟨M, hM⟩ ↦ ?_⟩
    refine ⟨⟨M, fun t ht ↦ ?_⟩, ?_, ?_⟩
    · rw [hBd_w t ht, hCd_w t ht, abs_neg, abs_neg]
      exact hM t ht
    · refine Metric.uniformContinuousOn_iff.mpr fun ε hε ↦
        ⟨1, zero_lt_one, fun x hx y hy _ ↦ ?_⟩
      rw [hCd_w x hx, hCd_w y hy, neg_div_self (htraj.C_pos hx).ne',
        neg_div_self (htraj.C_pos hy).ne', dist_self]
      exact hε
    · refine Metric.uniformContinuousOn_iff.mpr fun ε hε ↦
        ⟨1, zero_lt_one, fun x hx y hy _ ↦ ?_⟩
      rw [hEd_w x hx, hEd_w y hy, neg_div_self (htraj.E_pos hx).ne',
        neg_div_self (htraj.E_pos hy).ne', dist_self]
      exact hε
  have h4 : IsH4 B := ⟨1, zero_lt_one, fun t ht hge ↦ by rw [hBd_w t ht]; linarith⟩
  have h5 : IsH5 B C E := fun _ _ ↦ ⟨1, zero_lt_one, fun t ht _ _ ↦
    ⟨by rw [hCd_w t ht]; linarith [htraj.C_pos ht],
     by rw [hEd_w t ht]; linarith [htraj.E_pos ht]⟩⟩
  obtain ⟨B₄, C₅, hB₄, hC₅, -, -, hmem0, htrap, hB⟩ :=
    exists_trappingBox_invariant_and_isHB h1s h4 h5
  exact ⟨h1s, h4, h5, B₄, C₅, hB₄, hC₅, hmem0, htrap, hB⟩

end Witnesses

end TrappingRegion

end Papers.arxiv_1908_02870

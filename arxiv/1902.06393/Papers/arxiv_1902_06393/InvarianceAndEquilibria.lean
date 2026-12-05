module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao-Long Peng, Ze-Qiong Zhang, Junyuan
   Yang, Zhen Jin, "An SIS epidemic model with vaccination in a dynamical contact network of
   mobile individuals with heterogeneous spatial constraints", arXiv:1902.06393 (v1),
   https://arxiv.org/abs/1902.06393, DOI: https://doi.org/10.1016/j.cnsns.2019.02.004. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_1902_06393.Defs

import PaperLib.Analysis.ODE.AutonomousFlow
import PaperLib.Analysis.ODE.Compartmental
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Topology.Order.IntermediateValue

/-!
# Positive Invariance, Global Well-Posedness, and Equilibria (`R₀` Threshold)

This module formalizes Lemma 1 and Theorem 1 (Section 3) of
`arXiv:1902.06393v1`:

1. Conservation `s(r_j, t) + i(r_j, t) + v(r_j, t) = 1` and bounds `0 ≤ s, i, v ≤ 1` for all
   `t ≥ 0` along solutions to the full `3m`-dimensional system starting in the
   initial simplex (Lemma 1 / `\label{lem1}`).
2. Positive invariance and compactness of the feasible region `Γ` for the
   reduced `2m`-dimensional system, together with global forward existence and
   uniqueness of solutions starting in `Γ`.
3. Analysis of the endemic self-consistency equation, construction of the
   endemic equilibrium `E*`, and proof that `E₀` always exists while `E*`
   exists and is unique if and only if `R₀ > 1` (Theorem 1, Section 3).

## Source correspondence

* Lemma 1 (`\label{lem1}`, Section 2.2): `lemma1_fullSystem_invariant`.
* Section 3 (`\label{func4b}`, Theorem 1): `isForwardInvariant_feasibleRegion`,
  `existsUnique_reducedSolution_on_Ici`, `eePoint`, and `theorem1_equilibria`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_1902_06393

open Finset Filter Metric Set Topology

public section

namespace ModelParams

variable {m : ℕ} (p : ModelParams m)

/-! ### 1. Lemma 1: Positiveness, Boundedness, and Conservation for the Full System -/

private noncomputable def clampBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : ℝ) (x : E) : E :=
  if ‖x‖ ≤ R then x else (R / ‖x‖) • x

private lemma clampBall_eq_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} {x : E} (hx : ‖x‖ ≤ R) : clampBall R x = x := by
  simp [clampBall, hx]

private lemma norm_clampBall_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 ≤ R) (x : E) : ‖clampBall R x‖ ≤ R := by
  by_cases hx : ‖x‖ ≤ R
  · simp [clampBall, hx]
  · push Not at hx
    have hx_pos : 0 < ‖x‖ := hR.trans_lt hx
    simp only [clampBall, not_le.mpr hx, ↓reduceIte, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hR hx_pos.le)]
    rw [div_mul_cancel₀ R hx_pos.ne']

private lemma lipschitzWith_clampBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 ≤ R) : LipschitzWith 2 (clampBall (E := E) R) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  by_cases hx : ‖x‖ ≤ R <;> by_cases hy : ‖y‖ ≤ R
  · simp only [clampBall, hx, hy, ↓reduceIte]
    calc ‖x - y‖ ≤ 1 * ‖x - y‖ := by rw [one_mul]
      _ ≤ (2 : ℝ) * ‖x - y‖ := by linarith [norm_nonneg (x - y)]
  · push Not at hy
    have hy_pos : 0 < ‖y‖ := hR.trans_lt hy
    have h1 : ‖y - (R / ‖y‖) • y‖ = ‖y‖ - R := by
      have hfactor : y - (R / ‖y‖) • y = (1 - R / ‖y‖) • y := by rw [sub_smul, one_smul]
      rw [hfactor, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr
        ((div_le_one hy_pos).mpr hy.le)), sub_mul, one_mul, div_mul_cancel₀ R hy_pos.ne']
    have h2 : ‖y‖ - R ≤ ‖x - y‖ := by
      have := norm_sub_norm_le y x
      rw [norm_sub_rev] at this
      linarith
    simp only [clampBall, hx, not_le.mpr hy, ↓reduceIte]
    calc ‖x - (R / ‖y‖) • y‖ = ‖(x - y) + (y - (R / ‖y‖) • y)‖ := by congr 1; abel
      _ ≤ ‖x - y‖ + ‖y - (R / ‖y‖) • y‖ := norm_add_le _ _
      _ ≤ ‖x - y‖ + ‖x - y‖ := by linarith
      _ = (2 : ℝ) * ‖x - y‖ := by ring
  · push Not at hx
    have hx_pos : 0 < ‖x‖ := hR.trans_lt hx
    have h1 : ‖(R / ‖x‖) • x - x‖ = ‖x‖ - R := by
      have hfactor : (R / ‖x‖) • x - x = -(1 - R / ‖x‖) • x := by
        rw [neg_smul, sub_smul, one_smul]; abel
      rw [hfactor, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (sub_nonneg.mpr
        ((div_le_one hx_pos).mpr hx.le)), sub_mul, one_mul, div_mul_cancel₀ R hx_pos.ne']
    have h2 : ‖x‖ - R ≤ ‖x - y‖ := by linarith [norm_sub_norm_le x y]
    simp only [clampBall, not_le.mpr hx, hy, ↓reduceIte]
    calc ‖(R / ‖x‖) • x - y‖ = ‖((R / ‖x‖) • x - x) + (x - y)‖ := by congr 1; abel
      _ ≤ ‖(R / ‖x‖) • x - x‖ + ‖x - y‖ := norm_add_le _ _
      _ ≤ ‖x - y‖ + ‖x - y‖ := by linarith
      _ = (2 : ℝ) * ‖x - y‖ := by ring
  · push Not at hx hy
    have hx_pos : 0 < ‖x‖ := hR.trans_lt hx
    have hy_pos : 0 < ‖y‖ := hR.trans_lt hy
    have hcoeff : R / ‖x‖ - R / ‖y‖ = (R * (‖y‖ - ‖x‖)) / (‖x‖ * ‖y‖) := by
      field_simp [hx_pos.ne', hy_pos.ne']
    have hdiff : (R / ‖x‖) • x - (R / ‖y‖) • y =
        (R / ‖x‖) • (x - y) + ((R * (‖y‖ - ‖x‖)) / (‖x‖ * ‖y‖)) • y := by
      rw [← hcoeff, smul_sub, sub_smul]
      abel
    simp only [clampBall, not_le.mpr hx, not_le.mpr hy, ↓reduceIte]
    rw [hdiff]
    have hterm1 : ‖(R / ‖x‖) • (x - y)‖ ≤ ‖x - y‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hR hx_pos.le)]
      exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hx_pos).mpr hx.le)
    have hterm2 : ‖((R * (‖y‖ - ‖x‖)) / (‖x‖ * ‖y‖)) • y‖ ≤ ‖x - y‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg hR,
        abs_of_pos (mul_pos hx_pos hy_pos), div_mul_eq_mul_div,
        mul_div_mul_right _ _ hy_pos.ne']
      have hratio : R / ‖x‖ ≤ 1 := (div_le_one hx_pos).mpr hx.le
      have habs : |‖y‖ - ‖x‖| ≤ ‖x - y‖ := by
        rw [abs_sub_comm]
        exact abs_norm_sub_norm_le x y
      calc R * |‖y‖ - ‖x‖| / ‖x‖ = (R / ‖x‖) * |‖y‖ - ‖x‖| := by ring
        _ ≤ 1 * ‖x - y‖ := mul_le_mul hratio habs (abs_nonneg _) zero_le_one
        _ = ‖x - y‖ := one_mul _
    calc ‖(R / ‖x‖) • (x - y) + ((R * (‖y‖ - ‖x‖)) / (‖x‖ * ‖y‖)) • y‖
      _ ≤ ‖(R / ‖x‖) • (x - y)‖ + ‖((R * (‖y‖ - ‖x‖)) / (‖x‖ * ‖y‖)) • y‖ := norm_add_le _ _
      _ ≤ ‖x - y‖ + ‖x - y‖ := add_le_add hterm1 hterm2
      _ = (2 : ℝ) * ‖x - y‖ := by ring

private lemma norm_le_card_mul_of_coord_le {ι : Type*} [Fintype ι] (w : EuclideanSpace ℝ ι)
    {B : ℝ} (hB : 0 ≤ B) (hcoord : ∀ idx, |w idx| ≤ B) :
    ‖w‖ ≤ (Fintype.card ι : ℝ) * B := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hcard : (1 : ℝ) ≤ (Fintype.card ι : ℝ) ∨ Fintype.card ι = 0 := by
    by_cases h0 : Fintype.card ι = 0
    · exact Or.inr h0
    · left
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
  have hsum : ∑ idx : ι, ‖w idx‖ ^ 2 ≤ (Fintype.card ι : ℝ) * B ^ 2 := by
    calc ∑ idx : ι, ‖w idx‖ ^ 2
      _ ≤ ∑ _idx : ι, B ^ 2 := Finset.sum_le_sum fun idx _ ↦ by
          rw [Real.norm_eq_abs, sq_abs]
          exact sq_le_sq.mpr (by rw [abs_of_nonneg hB]; exact hcoord idx)
      _ = (Fintype.card ι : ℝ) * B ^ 2 := by simp
  rcases hcard with h1 | h0
  · calc ∑ idx : ι, ‖w idx‖ ^ 2
      _ ≤ (Fintype.card ι : ℝ) * B ^ 2 := hsum
      _ ≤ ((Fintype.card ι : ℝ) ^ 2) * B ^ 2 := by
          have : (Fintype.card ι : ℝ) ≤ (Fintype.card ι : ℝ) ^ 2 := by nlinarith
          exact mul_le_mul_of_nonneg_right this (sq_nonneg B)
      _ = ((Fintype.card ι : ℝ) * B) ^ 2 := by ring
  · simp only [h0, Nat.cast_zero, zero_mul, zero_pow two_ne_zero] at hsum ⊢
    exact hsum

private lemma exists_lipschitz_fullSystemField_on_ball {R : ℝ} (hR : 0 ≤ R) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ y z : FullState m, ‖y‖ ≤ R → ‖z‖ ≤ R →
      ‖p.fullSystemField y - p.fullSystemField z‖ ≤ L * ‖y - z‖ := by
  let cMax : ℝ := ∑ j : Fin m, p.β * p.ρ * Real.pi * (p.r j) ^ 2
  let L₁ : ℝ := p.lam + p.φ + 1 + cMax * (R + R * ∑ k, p.P k)
  let L : ℝ := (Fintype.card (Fin m ⊕ Fin m ⊕ Fin m) : ℝ) * L₁
  have hcMax_nonneg : 0 ≤ cMax := Finset.sum_nonneg fun j _ ↦ by
    have hr := p.r_pos j; have hβ := p.β_pos; have hρ := p.ρ_pos; have hpi := Real.pi_pos
    positivity
  have hPsum_nonneg : 0 ≤ ∑ k, p.P k := Finset.sum_nonneg fun k _ ↦ (p.P_pos k).le
  have hL₁_nonneg : 0 ≤ L₁ := by
    have : 0 ≤ p.lam := p.lam_pos.le
    have : 0 ≤ p.φ := p.φ_pos.le
    positivity
  refine ⟨L, by positivity, fun y z hy hz ↦ ?_⟩
  have hcoord_le (idx : Fin m ⊕ Fin m ⊕ Fin m) : |y idx - z idx| ≤ ‖y - z‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - z) idx
  have hy_coord (idx : Fin m ⊕ Fin m ⊕ Fin m) : |y idx| ≤ R :=
    (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y idx : |y idx| ≤ ‖y‖).trans hy
  have hz_coord (idx : Fin m ⊕ Fin m ⊕ Fin m) : |z idx| ≤ R :=
    (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z idx : |z idx| ≤ ‖z‖).trans hz
  have hIdiff : |p.fullTotalInfected y - p.fullTotalInfected z| ≤ (∑ k, p.P k) * ‖y - z‖ := by
    rw [fullTotalInfected_def, fullTotalInfected_def, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [← mul_sub, abs_mul, abs_of_pos (p.P_pos k)]
    exact mul_le_mul_of_nonneg_left (hcoord_le (Sum.inr (Sum.inl k))) (p.P_pos k).le
  have hIbound : |p.fullTotalInfected z| ≤ R * ∑ k, p.P k := by
    rw [fullTotalInfected_def, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [abs_mul, abs_of_pos (p.P_pos k), mul_comm (p.P k)]
    exact mul_le_mul_of_nonneg_right (hz_coord (Sum.inr (Sum.inl k))) (p.P_pos k).le
  have hquad (j : Fin m) :
      |sComp y j * p.fullTotalInfected y - sComp z j * p.fullTotalInfected z| ≤
        (R + R * ∑ k, p.P k) * ‖y - z‖ := by
    have hsplit : sComp y j * p.fullTotalInfected y - sComp z j * p.fullTotalInfected z =
        sComp y j * (p.fullTotalInfected y - p.fullTotalInfected z) +
          (sComp y j - sComp z j) * p.fullTotalInfected z := by ring
    rw [hsplit]
    calc |sComp y j * (p.fullTotalInfected y - p.fullTotalInfected z) +
            (sComp y j - sComp z j) * p.fullTotalInfected z|
      _ ≤ |sComp y j * (p.fullTotalInfected y - p.fullTotalInfected z)| +
            |(sComp y j - sComp z j) * p.fullTotalInfected z| := abs_add_le _ _
      _ = |sComp y j| * |p.fullTotalInfected y - p.fullTotalInfected z| +
            |sComp y j - sComp z j| * |p.fullTotalInfected z| := by rw [abs_mul, abs_mul]
      _ ≤ R * ((∑ k, p.P k) * ‖y - z‖) + ‖y - z‖ * (R * ∑ k, p.P k) := by
          gcongr
          · exact hy_coord (Sum.inl j)
          · exact hcoord_le (Sum.inl j)
      _ = (2 * (R * ∑ k, p.P k)) * ‖y - z‖ := by ring
      _ ≤ (R + R * ∑ k, p.P k) * ‖y - z‖ := by
          by_cases hm : m = 0
          · subst hm; exact Fin.elim0 j
          · have : NeZero m := ⟨hm⟩
            have hP1 : ∑ k, p.P k = 1 := p.P_sum
            rw [hP1]
            nlinarith [norm_nonneg (y - z)]
  have hcomp_bound (idx : Fin m ⊕ Fin m ⊕ Fin m) :
      |(p.fullSystemField y - p.fullSystemField z) idx| ≤ L₁ * ‖y - z‖ := by
    rcases idx with j | j | j
    · change |sComp (p.fullSystemField y) j - sComp (p.fullSystemField z) j| ≤ L₁ * ‖y - z‖
      simp only [fullSystemField_sComp]
      have hc_le : p.β * p.ρ * Real.pi * (p.r j) ^ 2 ≤ cMax :=
        Finset.single_le_sum (f := fun k ↦ p.β * p.ρ * Real.pi * (p.r k) ^ 2)
          (fun k _ ↦ by
            have hr := p.r_pos k; have hβ := p.β_pos; have hρ := p.ρ_pos; have hpi := Real.pi_pos
            positivity)
          (Finset.mem_univ j)
      have hc_nonneg : 0 ≤ p.β * p.ρ * Real.pi * (p.r j) ^ 2 := by
        have hr := p.r_pos j; have hβ := p.β_pos; have hρ := p.ρ_pos; have hpi := Real.pi_pos
        positivity
      have hθ_le : p.vaccRate j ≤ 1 := by
        have : NeZero m := ⟨fun hm ↦ by subst hm; exact Fin.elim0 j⟩
        exact (p.vaccRate_lt_one j).le
      have hθ_nonneg : 0 ≤ p.vaccRate j := by
        have : NeZero m := ⟨fun hm ↦ by subst hm; exact Fin.elim0 j⟩
        exact (p.vaccRate_pos j).le
      have hsplit : (p.lam * iComp y j -
            sComp y j * p.β * p.ρ * Real.pi * (p.r j) ^ 2 * p.fullTotalInfected y +
            p.φ * vComp y j - sComp y j * p.vaccRate j) -
          (p.lam * iComp z j -
            sComp z j * p.β * p.ρ * Real.pi * (p.r j) ^ 2 * p.fullTotalInfected z +
            p.φ * vComp z j - sComp z j * p.vaccRate j) =
          p.lam * (iComp y j - iComp z j) + p.φ * (vComp y j - vComp z j) -
            p.vaccRate j * (sComp y j - sComp z j) -
            (p.β * p.ρ * Real.pi * (p.r j) ^ 2) *
              (sComp y j * p.fullTotalInfected y - sComp z j * p.fullTotalInfected z) := by ring
      rw [hsplit]
      calc |p.lam * (iComp y j - iComp z j) + p.φ * (vComp y j - vComp z j) -
              p.vaccRate j * (sComp y j - sComp z j) -
              (p.β * p.ρ * Real.pi * (p.r j) ^ 2) *
                (sComp y j * p.fullTotalInfected y - sComp z j * p.fullTotalInfected z)|
        _ ≤ |p.lam * (iComp y j - iComp z j) + p.φ * (vComp y j - vComp z j) -
              p.vaccRate j * (sComp y j - sComp z j)| +
              |(p.β * p.ρ * Real.pi * (p.r j) ^ 2) *
                (sComp y j * p.fullTotalInfected y - sComp z j * p.fullTotalInfected z)| :=
            abs_sub _ _
        _ ≤ (|p.lam * (iComp y j - iComp z j) + p.φ * (vComp y j - vComp z j)| +
              |p.vaccRate j * (sComp y j - sComp z j)|) +
              |(p.β * p.ρ * Real.pi * (p.r j) ^ 2) *
                (sComp y j * p.fullTotalInfected y - sComp z j * p.fullTotalInfected z)| := by
            gcongr; exact abs_sub _ _
        _ ≤ ((|p.lam * (iComp y j - iComp z j)| + |p.φ * (vComp y j - vComp z j)|) +
              |p.vaccRate j * (sComp y j - sComp z j)|) +
              |(p.β * p.ρ * Real.pi * (p.r j) ^ 2) *
                (sComp y j * p.fullTotalInfected y - sComp z j * p.fullTotalInfected z)| := by
            gcongr; exact abs_add_le _ _
        _ ≤ (p.lam * ‖y - z‖ + p.φ * ‖y - z‖ + 1 * ‖y - z‖) +
              cMax * ((R + R * ∑ k, p.P k) * ‖y - z‖) := by
            rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos p.lam_pos, abs_of_pos p.φ_pos,
              abs_of_nonneg hθ_nonneg, abs_of_nonneg hc_nonneg]
            have h1 : p.lam * |iComp y j - iComp z j| ≤ p.lam * ‖y - z‖ :=
              mul_le_mul_of_nonneg_left (hcoord_le (Sum.inr (Sum.inl j))) p.lam_pos.le
            have h2 : p.φ * |vComp y j - vComp z j| ≤ p.φ * ‖y - z‖ :=
              mul_le_mul_of_nonneg_left (hcoord_le (Sum.inr (Sum.inr j))) p.φ_pos.le
            have h3 : p.vaccRate j * |sComp y j - sComp z j| ≤ 1 * ‖y - z‖ :=
              mul_le_mul hθ_le (hcoord_le (Sum.inl j)) (abs_nonneg _) zero_le_one
            have h4 := mul_le_mul hc_le (hquad j) (abs_nonneg _) hcMax_nonneg
            linarith
        _ = L₁ * ‖y - z‖ := by simp only [L₁]; ring
    · change |iComp (p.fullSystemField y) j - iComp (p.fullSystemField z) j| ≤ L₁ * ‖y - z‖
      simp only [fullSystemField_iComp]
      have hc_le : p.β * p.ρ * Real.pi * (p.r j) ^ 2 ≤ cMax :=
        Finset.single_le_sum (f := fun k ↦ p.β * p.ρ * Real.pi * (p.r k) ^ 2)
          (fun k _ ↦ by
            have hr := p.r_pos k; have hβ := p.β_pos; have hρ := p.ρ_pos; have hpi := Real.pi_pos
            positivity)
          (Finset.mem_univ j)
      have hc_nonneg : 0 ≤ p.β * p.ρ * Real.pi * (p.r j) ^ 2 := by
        have hr := p.r_pos j; have hβ := p.β_pos; have hρ := p.ρ_pos; have hpi := Real.pi_pos
        positivity
      have hsplit : (-p.lam * iComp y j +
            sComp y j * p.β * p.ρ * Real.pi * (p.r j) ^ 2 * p.fullTotalInfected y) -
          (-p.lam * iComp z j +
            sComp z j * p.β * p.ρ * Real.pi * (p.r j) ^ 2 * p.fullTotalInfected z) =
          (p.β * p.ρ * Real.pi * (p.r j) ^ 2) *
            (sComp y j * p.fullTotalInfected y - sComp z j * p.fullTotalInfected z) -
          p.lam * (iComp y j - iComp z j) := by ring
      rw [hsplit]
      calc |(p.β * p.ρ * Real.pi * (p.r j) ^ 2) *
              (sComp y j * p.fullTotalInfected y - sComp z j * p.fullTotalInfected z) -
            p.lam * (iComp y j - iComp z j)|
        _ ≤ |(p.β * p.ρ * Real.pi * (p.r j) ^ 2) *
              (sComp y j * p.fullTotalInfected y - sComp z j * p.fullTotalInfected z)| +
            |p.lam * (iComp y j - iComp z j)| := abs_sub _ _
        _ = (p.β * p.ρ * Real.pi * (p.r j) ^ 2) *
              |sComp y j * p.fullTotalInfected y - sComp z j * p.fullTotalInfected z| +
            p.lam * |iComp y j - iComp z j| := by
            rw [abs_mul (p.β * p.ρ * Real.pi * (p.r j) ^ 2), abs_mul p.lam,
              abs_of_nonneg hc_nonneg, abs_of_pos p.lam_pos]
        _ ≤ cMax * ((R + R * ∑ k, p.P k) * ‖y - z‖) + p.lam * ‖y - z‖ := by
            have h1 := mul_le_mul hc_le (hquad j) (abs_nonneg _) hcMax_nonneg
            have h2 : p.lam * |iComp y j - iComp z j| ≤ p.lam * ‖y - z‖ :=
              mul_le_mul_of_nonneg_left (hcoord_le (Sum.inr (Sum.inl j))) p.lam_pos.le
            linarith
        _ ≤ L₁ * ‖y - z‖ := by
            simp only [L₁]
            have : 0 ≤ p.φ := p.φ_pos.le
            nlinarith [norm_nonneg (y - z)]
    · change |vComp (p.fullSystemField y) j - vComp (p.fullSystemField z) j| ≤ L₁ * ‖y - z‖
      simp only [fullSystemField_vComp]
      have hθ_le : p.vaccRate j ≤ 1 := by
        have : NeZero m := ⟨fun hm ↦ by subst hm; exact Fin.elim0 j⟩
        exact (p.vaccRate_lt_one j).le
      have hθ_nonneg : 0 ≤ p.vaccRate j := by
        have : NeZero m := ⟨fun hm ↦ by subst hm; exact Fin.elim0 j⟩
        exact (p.vaccRate_pos j).le
      have hsplit : (sComp y j * p.vaccRate j - p.φ * vComp y j) -
          (sComp z j * p.vaccRate j - p.φ * vComp z j) =
          p.vaccRate j * (sComp y j - sComp z j) - p.φ * (vComp y j - vComp z j) := by ring
      rw [hsplit]
      calc |p.vaccRate j * (sComp y j - sComp z j) - p.φ * (vComp y j - vComp z j)|
        _ ≤ |p.vaccRate j * (sComp y j - sComp z j)| + |p.φ * (vComp y j - vComp z j)| :=
            abs_sub _ _
        _ = p.vaccRate j * |sComp y j - sComp z j| + p.φ * |vComp y j - vComp z j| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hθ_nonneg, abs_of_pos p.φ_pos]
        _ ≤ 1 * ‖y - z‖ + p.φ * ‖y - z‖ := by
            have h1 : p.vaccRate j * |sComp y j - sComp z j| ≤ 1 * ‖y - z‖ :=
              mul_le_mul hθ_le (hcoord_le (Sum.inl j)) (abs_nonneg _) zero_le_one
            have h2 : p.φ * |vComp y j - vComp z j| ≤ p.φ * ‖y - z‖ :=
              mul_le_mul_of_nonneg_left (hcoord_le (Sum.inr (Sum.inr j))) p.φ_pos.le
            linarith
        _ ≤ L₁ * ‖y - z‖ := by
            have hterm : 0 ≤ cMax * (R + R * ∑ k, p.P k) :=
              mul_nonneg hcMax_nonneg (add_nonneg hR (mul_nonneg hR hPsum_nonneg))
            have h1p : 1 + p.φ ≤ L₁ := by
              simp only [L₁]
              have : 0 ≤ p.lam := p.lam_pos.le
              linarith
            calc 1 * ‖y - z‖ + p.φ * ‖y - z‖ = (1 + p.φ) * ‖y - z‖ := by ring
              _ ≤ L₁ * ‖y - z‖ := mul_le_mul_of_nonneg_right h1p (norm_nonneg _)
  exact (norm_le_card_mul_of_coord_le (p.fullSystemField y - p.fullSystemField z)
    (mul_nonneg hL₁_nonneg (norm_nonneg (y - z))) hcomp_bound).trans_eq (mul_assoc _ _ _).symm

private lemma fullSystemField_inward_nonneg {y : FullState m}
    (hy : y ∈ ODE.nonnegOrthant (Fin m ⊕ Fin m ⊕ Fin m))
    (idx : Fin m ⊕ Fin m ⊕ Fin m) (hidx : y idx = 0) :
    0 ≤ p.fullSystemField y idx := by
  rcases idx with j | j | j
  · have hs0 : sComp y j = 0 := hidx
    change 0 ≤ sComp (p.fullSystemField y) j
    rw [fullSystemField_sComp, hs0]
    have hi : 0 ≤ iComp y j := hy (Sum.inr (Sum.inl j))
    have hv : 0 ≤ vComp y j := hy (Sum.inr (Sum.inr j))
    have hlam : 0 ≤ p.lam := p.lam_pos.le
    have hφ : 0 ≤ p.φ := p.φ_pos.le
    nlinarith
  · have hi0 : iComp y j = 0 := hidx
    change 0 ≤ iComp (p.fullSystemField y) j
    rw [fullSystemField_iComp, hi0]
    have hs : 0 ≤ sComp y j := hy (Sum.inl j)
    have hI : 0 ≤ p.fullTotalInfected y := by
      rw [fullTotalInfected_def]
      exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (p.P_pos k).le (hy (Sum.inr (Sum.inl k)))
    have hβ : 0 ≤ p.β := p.β_pos.le
    have hρ : 0 ≤ p.ρ := p.ρ_pos.le
    have hpi : 0 ≤ Real.pi := Real.pi_pos.le
    simp only [mul_zero, zero_add]
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hs hβ) hρ) hpi) (sq_nonneg _)) hI
  · have hv0 : vComp y j = 0 := hidx
    change 0 ≤ vComp (p.fullSystemField y) j
    rw [fullSystemField_vComp, hv0]
    have hs : 0 ≤ sComp y j := hy (Sum.inl j)
    have hθ : 0 ≤ p.vaccRate j := by
      have : NeZero m := ⟨fun hm ↦ by subst hm; exact Fin.elim0 j⟩
      exact (p.vaccRate_pos j).le
    nlinarith

private lemma euclideanSpace_eq_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : EuclideanSpace ℝ ι) :
    v = ∑ idx : ι, (v idx) • EuclideanSpace.single idx (1 : ℝ) := by
  ext k
  simp [Pi.single_apply, Finset.sum_apply]

/-- Local finite-horizon version of Lemma 1 on `[0, T)` for forward solutions on `[0, ∞)`. -/
theorem lemma1_fullSystem_invariant_on_Ico {T : ℝ} {x : ℝ → FullState m}
    (hx₀ : x 0 ∈ initialSimplex m)
    (hx_sol : ∀ t ∈ Ico 0 T, HasDerivWithinAt x (p.fullSystemField (x t)) (Ici 0) t) :
    ∀ t ∈ Ico 0 T, x t ∈ initialSimplex m := by
  intro T₁ hT₁
  rcases eq_or_lt_of_le hT₁.1 with rfl | hT₁_pos
  · exact hx₀
  · have hsub : Icc 0 T₁ ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt hT₁.2⟩
    have hx_cont : ContinuousOn x (Icc 0 T₁) := fun s hs ↦
      (hx_sol s (hsub hs)).continuousWithinAt.mono Icc_subset_Ici_self
    have hx_deriv : ∀ s ∈ Ioo 0 T₁, HasDerivAt x (p.fullSystemField (x s)) s := fun s hs ↦
      (hx_sol s (hsub (Ioo_subset_Icc_self hs))).hasDerivAt (Ici_mem_nhds hs.1)
    let e3 : (Fin 3 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearEquiv.symm
    have hsum_one : ∀ j : Fin m, ∀ s ∈ Icc 0 T₁,
        sComp (x s) j + iComp (x s) j + vComp (x s) j = 1 := by
      intro j
      let u : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦
        WithLp.toLp 2 ![sComp (x s) j, iComp (x s) j, vComp (x s) j]
      let f : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦
        WithLp.toLp 2 ![sComp (p.fullSystemField (x s)) j,
          iComp (p.fullSystemField (x s)) j, vComp (p.fullSystemField (x s)) j]
      have hu_cont : ContinuousOn u (Icc 0 T₁) :=
        e3.continuous.comp_continuousOn (continuousOn_pi.mpr fun k ↦ by
          fin_cases k
          · exact (EuclideanSpace.proj (Sum.inl j)).continuous.comp_continuousOn hx_cont
          · exact (EuclideanSpace.proj (Sum.inr (Sum.inl j))).continuous.comp_continuousOn hx_cont
          · exact (EuclideanSpace.proj (Sum.inr (Sum.inr j))).continuous.comp_continuousOn hx_cont)
      have hu_deriv : ∀ s ∈ Ioo 0 T₁, HasDerivAt u (f s) s := by
        intro s hs
        have hsum_u : u = fun τ ↦ ∑ k : Fin 3, (u τ k) • EuclideanSpace.single k (1 : ℝ) :=
          funext fun τ ↦ euclideanSpace_eq_sum_single (u τ)
        have hsum_f : f s = ∑ k : Fin 3, (f s k) • EuclideanSpace.single k (1 : ℝ) :=
          euclideanSpace_eq_sum_single (f s)
        rw [hsum_u, hsum_f]
        refine HasDerivAt.fun_sum fun k _ ↦ ?_
        refine HasDerivAt.smul_const ?_ _
        fin_cases k
        · exact (EuclideanSpace.proj (Sum.inl j)).hasFDerivAt.comp_hasDerivAt s (hx_deriv s hs)
        · exact (EuclideanSpace.proj (Sum.inr (Sum.inl j))).hasFDerivAt.comp_hasDerivAt s
            (hx_deriv s hs)
        · exact (EuclideanSpace.proj (Sum.inr (Sum.inr j))).hasFDerivAt.comp_hasDerivAt s
            (hx_deriv s hs)
      have hf_sum : ∀ s ∈ Ioo 0 T₁, ∑ k : Fin 3, f s k = 0 := by
        intro s _
        rw [Fin.sum_univ_three]
        change sComp (p.fullSystemField (x s)) j +
          iComp (p.fullSystemField (x s)) j + vComp (p.fullSystemField (x s)) j = 0
        simp only [fullSystemField_sComp, fullSystemField_iComp, fullSystemField_vComp]
        ring
      intro s hs
      have hcons := ODE.sum_eq_const_of_sum_deriv_eq_zero hu_cont hu_deriv hf_sum s hs
      rw [Fin.sum_univ_three, Fin.sum_univ_three] at hcons
      change sComp (x s) j + iComp (x s) j + vComp (x s) j =
        sComp (x 0) j + iComp (x 0) j + vComp (x 0) j at hcons
      exact hcons.trans (mem_initialSimplex_iff.mp hx₀ j).2.2.2.2.2.2
    obtain ⟨R, hR⟩ := (isCompact_Icc.image_of_continuousOn hx_cont).isBounded.subset_closedBall 0
    let R₀ : ℝ := max R 1
    have hR₀_pos : 0 < R₀ := by positivity
    have hx_bound : ∀ s ∈ Icc 0 T₁, ‖x s‖ ≤ R₀ := fun s hs ↦ by
      have hmem : x s ∈ Metric.closedBall (0 : FullState m) R := hR ⟨s, hs, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hmem
      exact hmem.trans (le_max_left _ _)
    obtain ⟨L, _, hL⟩ := exists_lipschitz_fullSystemField_on_ball p hR₀_pos.le
    let v : ℝ → FullState m → FullState m := fun _ y ↦ p.fullSystemField (clampBall R₀ y)
    have hv_lip : ∀ s ∈ Ioo 0 T₁, ∀ y z, ‖v s y - v s z‖ ≤ (L * 2) * ‖y - z‖ := by
      intro _ _ y z
      have h1 := hL (clampBall R₀ y) (clampBall R₀ z)
        (norm_clampBall_le hR₀_pos.le y) (norm_clampBall_le hR₀_pos.le z)
      have h2 : ‖clampBall R₀ y - clampBall R₀ z‖ ≤ (2 : ℝ) * ‖y - z‖ := by
        simpa [dist_eq_norm] using
          (lipschitzWith_clampBall (E := FullState m) hR₀_pos.le).dist_le_mul y z
      calc ‖p.fullSystemField (clampBall R₀ y) - p.fullSystemField (clampBall R₀ z)‖
        _ ≤ L * ‖clampBall R₀ y - clampBall R₀ z‖ := h1
        _ ≤ L * ((2 : ℝ) * ‖y - z‖) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (L * 2) * ‖y - z‖ := by ring
    have hv_inward : ∀ s ∈ Ioo 0 T₁, ∀ y ∈ ODE.nonnegOrthant (Fin m ⊕ Fin m ⊕ Fin m),
        ∀ idx, y idx = 0 → 0 ≤ v s y idx := by
      intro _ _ y hy idx hidx
      have hyc_nonneg : clampBall R₀ y ∈ ODE.nonnegOrthant (Fin m ⊕ Fin m ⊕ Fin m) := by
        intro k
        by_cases hyn : ‖y‖ ≤ R₀
        · simpa [clampBall, hyn] using hy k
        · push Not at hyn
          have hyn_pos : 0 < ‖y‖ := hR₀_pos.trans hyn
          simp only [clampBall, not_le.mpr hyn, ↓reduceIte, PiLp.smul_apply, smul_eq_mul]
          exact mul_nonneg (div_nonneg hR₀_pos.le hyn_pos.le) (hy k)
      have hyc_zero : clampBall R₀ y idx = 0 := by
        by_cases hyn : ‖y‖ ≤ R₀
        · simp [clampBall, hyn, hidx]
        · push Not at hyn
          simp [clampBall, not_le.mpr hyn, hidx]
      exact p.fullSystemField_inward_nonneg hyc_nonneg idx hyc_zero
    have hx0_nonneg : x 0 ∈ ODE.nonnegOrthant (Fin m ⊕ Fin m ⊕ Fin m) := by
      intro idx
      rcases idx with j | j | j
      · exact (mem_initialSimplex_iff.mp hx₀ j).1
      · exact (mem_initialSimplex_iff.mp hx₀ j).2.2.1
      · exact (mem_initialSimplex_iff.mp hx₀ j).2.2.2.2.1
    have hx_nonneg : ∀ s ∈ Icc 0 T₁, x s ∈ ODE.nonnegOrthant (Fin m ⊕ Fin m ⊕ Fin m) :=
      ODE.mem_nonnegOrthant_of_inward hx_cont
        (fun s hs ↦ by
          have hclamp : clampBall R₀ (x s) = x s :=
            clampBall_eq_self (hx_bound s (Ioo_subset_Icc_self hs))
          simpa [v, hclamp] using hx_deriv s hs)
        hx0_nonneg hv_lip hv_inward
    intro j
    have hs0 : 0 ≤ sComp (x T₁) j := hx_nonneg T₁ ⟨hT₁_pos.le, le_rfl⟩ (Sum.inl j)
    have hi0 : 0 ≤ iComp (x T₁) j := hx_nonneg T₁ ⟨hT₁_pos.le, le_rfl⟩ (Sum.inr (Sum.inl j))
    have hv0 : 0 ≤ vComp (x T₁) j := hx_nonneg T₁ ⟨hT₁_pos.le, le_rfl⟩ (Sum.inr (Sum.inr j))
    have hsum := hsum_one j T₁ ⟨hT₁_pos.le, le_rfl⟩
    exact ⟨hs0, by linarith, hi0, by linarith, hv0, by linarith, hsum⟩

/-- **Lemma 1 (`\label{lem1}`, Section 2.2)**: every solution `(s(r, t), i(r, t), v(r, t))` of
the full `3m`-dimensional system starting in the initial simplex
satisfies `0 ≤ s(r, t), i(r, t), v(r, t) ≤ 1` and `s(r, t) + i(r, t) + v(r, t) = 1` for all
`r = r₁, ..., r_m` and `t ≥ 0`. -/
theorem lemma1_fullSystem_invariant {x : ℝ → FullState m}
    (hx₀ : x 0 ∈ initialSimplex m)
    (hx_sol : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt x (p.fullSystemField (x t)) t) :
    ∀ t ∈ Set.Ici (0 : ℝ), x t ∈ initialSimplex m := by
  intro t ht
  exact p.lemma1_fullSystem_invariant_on_Ico (T := t + 1) hx₀
    (fun s hs ↦ (hx_sol s hs.1).hasDerivWithinAt) t ⟨ht, by linarith⟩

/-! ### 2. Positive Invariance and Global Solutions of the Reduced System in `Γ` -/

/-- Lift a reduced state `(s, i) ∈ ReducedState m` to `(s, i, 1 - s - i) ∈ FullState m`. -/
noncomputable def liftToFull {m : ℕ} (y : ReducedState m) : FullState m :=
  WithLp.toLp 2 fun idx ↦ match idx with
    | Sum.inl j => redS y j
    | Sum.inr (Sum.inl j) => redI y j
    | Sum.inr (Sum.inr j) => 1 - redS y j - redI y j

@[simp]
lemma sComp_liftToFull {m : ℕ} (y : ReducedState m) (j : Fin m) :
    sComp (liftToFull y) j = redS y j := by rfl

@[simp]
lemma iComp_liftToFull {m : ℕ} (y : ReducedState m) (j : Fin m) :
    iComp (liftToFull y) j = redI y j := by rfl

@[simp]
lemma vComp_liftToFull {m : ℕ} (y : ReducedState m) (j : Fin m) :
    vComp (liftToFull y) j = 1 - redS y j - redI y j := by rfl

lemma liftToFull_mem_initialSimplex_iff {m : ℕ} {y : ReducedState m} :
    liftToFull y ∈ initialSimplex m ↔ y ∈ feasibleRegion m := by
  simp only [mem_initialSimplex_iff, mem_feasibleRegion_iff, sComp_liftToFull, iComp_liftToFull,
    vComp_liftToFull]
  refine forall_congr' fun j ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, by linarith [h.2.2.2.2.2.1], by linarith [h.2.2.2.2.1]⟩
  · exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, by linarith [h.2.2.2.2.2], by linarith [h.2.2.2.2.1],
      by ring⟩

lemma fullTotalInfected_liftToFull (y : ReducedState m) :
    p.fullTotalInfected (liftToFull y) = p.totalInfected y := by
  rw [fullTotalInfected_def, totalInfected_def]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [iComp_liftToFull]

lemma contDiff_reducedSystemField : ContDiff ℝ 1 p.reducedSystemField := by
  let e2 : ((Fin m ⊕ Fin m) → ℝ) ≃L[ℝ] ReducedState m :=
    (WithLp.linearEquiv 2 ℝ ((Fin m ⊕ Fin m) → ℝ)).toContinuousLinearEquiv.symm
  refine e2.contDiff.comp (contDiff_pi.mpr fun idx ↦ ?_)
  have hcoord (i : Fin m ⊕ Fin m) : ContDiff ℝ 1 (fun y : ReducedState m ↦ y i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  rcases idx with j | j
  · have heq : (fun y : ReducedState m ↦ p.reducedSystemField y (Sum.inl j)) =
        fun y ↦ p.lam * y (Sum.inr j) -
          y (Sum.inl j) * p.β * p.ρ * Real.pi * (p.r j) ^ 2 * ∑ k, p.P k * y (Sum.inr k) -
          y (Sum.inl j) * p.vaccRate j + p.φ * (1 - y (Sum.inl j) - y (Sum.inr j)) :=
      funext fun y ↦ by
        change redS (p.reducedSystemField y) j = _
        simp only [reducedSystemField_redS, totalInfected_def]
        rfl
    rw [heq]
    fun_prop
  · have heq : (fun y : ReducedState m ↦ p.reducedSystemField y (Sum.inr j)) =
        fun y ↦ -p.lam * y (Sum.inr j) +
          y (Sum.inl j) * p.β * p.ρ * Real.pi * (p.r j) ^ 2 * ∑ k, p.P k * y (Sum.inr k) :=
      funext fun y ↦ by
        change redI (p.reducedSystemField y) j = _
        simp only [reducedSystemField_redI, totalInfected_def]
        rfl
    rw [heq]
    fun_prop

/-- **Positive invariance of `Γ` (`\label{func4b}`, Section 3)** on `[0, T)`. -/
theorem mem_feasibleRegion_on_Ico_of_sol {T : ℝ} {y : ℝ → ReducedState m}
    (hy₀ : y 0 ∈ feasibleRegion m)
    (hy_sol : ∀ t ∈ Ico 0 T, HasDerivWithinAt y (p.reducedSystemField (y t)) (Ici 0) t) :
    ∀ t ∈ Ico 0 T, y t ∈ feasibleRegion m := by
  let x : ℝ → FullState m := fun t ↦ liftToFull (y t)
  have hx₀ : x 0 ∈ initialSimplex m := liftToFull_mem_initialSimplex_iff.mpr hy₀
  have hx_sol : ∀ t ∈ Ico 0 T, HasDerivWithinAt x (p.fullSystemField (x t)) (Ici 0) t := by
    intro t ht
    have hsum_x : x = fun τ ↦ ∑ idx, (x τ idx) • EuclideanSpace.single idx (1 : ℝ) :=
      funext fun τ ↦ euclideanSpace_eq_sum_single (x τ)
    have hsum_f : p.fullSystemField (x t) =
        ∑ idx, (p.fullSystemField (x t) idx) • EuclideanSpace.single idx (1 : ℝ) :=
      euclideanSpace_eq_sum_single (p.fullSystemField (x t))
    rw [show HasDerivWithinAt x (p.fullSystemField (x t)) (Ici 0) t ↔
        HasDerivWithinAt (fun τ ↦ ∑ idx, (x τ idx) • EuclideanSpace.single idx (1 : ℝ))
          (∑ idx, (p.fullSystemField (x t) idx) • EuclideanSpace.single idx (1 : ℝ)) (Ici 0) t by
      rw [← hsum_x, ← hsum_f]]
    refine HasDerivWithinAt.fun_sum fun idx _ ↦ ?_
    refine HasDerivWithinAt.smul_const ?_ _
    rcases idx with j | j | j
    · have h1 := (EuclideanSpace.proj (Sum.inl j)).hasFDerivAt.comp_hasDerivWithinAt t (hy_sol t ht)
      convert h1 using 1
      · rfl
      · change sComp (p.fullSystemField (liftToFull (y t))) j = redS (p.reducedSystemField (y t)) j
        simp [fullTotalInfected_liftToFull]
        ring
    · have h1 := (EuclideanSpace.proj (Sum.inr j)).hasFDerivAt.comp_hasDerivWithinAt t (hy_sol t ht)
      convert h1 using 1
      · rfl
      · change iComp (p.fullSystemField (liftToFull (y t))) j = redI (p.reducedSystemField (y t)) j
        simp [fullTotalInfected_liftToFull]
    · have hs := (EuclideanSpace.proj (Sum.inl j)).hasFDerivAt.comp_hasDerivWithinAt t (hy_sol t ht)
      have hi := (EuclideanSpace.proj (Sum.inr j)).hasFDerivAt.comp_hasDerivWithinAt t (hy_sol t ht)
      have hsub := ((hasDerivWithinAt_const t (Ici (0 : ℝ)) (1 : ℝ)).sub hs).sub hi
      convert hsub using 1
      · rfl
      · change vComp (p.fullSystemField (liftToFull (y t))) j =
          0 - redS (p.reducedSystemField (y t)) j - redI (p.reducedSystemField (y t)) j
        simp only [fullSystemField_vComp, sComp_liftToFull, vComp_liftToFull,
          reducedSystemField_redS, reducedSystemField_redI]
        ring
  intro t ht
  exact liftToFull_mem_initialSimplex_iff.mp (p.lemma1_fullSystem_invariant_on_Ico hx₀ hx_sol t ht)

/-- **Positive invariance of the feasible region `Γ` (`\label{func4b}`, Section 3)** on `[0, ∞)`. -/
theorem isForwardInvariant_feasibleRegion {y : ℝ → ReducedState m}
    (hy₀ : y 0 ∈ feasibleRegion m) (hy_sol : p.IsReducedSolution y) :
    ∀ t ∈ Set.Ici (0 : ℝ), y t ∈ feasibleRegion m := by
  intro t ht
  exact p.mem_feasibleRegion_on_Ico_of_sol (T := t + 1) hy₀
    (fun s hs ↦ (hy_sol s hs.1).hasDerivWithinAt) t ⟨ht, by linarith⟩

theorem isClosed_feasibleRegion (m : ℕ) : IsClosed (feasibleRegion m) := by
  have heq : feasibleRegion m =
      ⋂ j : Fin m, ({x : ReducedState m | 0 ≤ redS x j} ∩ {x | redS x j ≤ 1} ∩
        {x | 0 ≤ redI x j} ∩ {x | redI x j ≤ 1} ∩
        {x | 0 ≤ redS x j + redI x j} ∩ {x | redS x j + redI x j ≤ 1}) := by
    ext x; simp [mem_feasibleRegion_iff, and_assoc]
  rw [heq]
  refine isClosed_iInter fun j ↦ ?_
  have hs : Continuous (fun x : ReducedState m ↦ redS x j) :=
    (EuclideanSpace.proj (Sum.inl j)).continuous
  have hi : Continuous (fun x : ReducedState m ↦ redI x j) :=
    (EuclideanSpace.proj (Sum.inr j)).continuous
  exact (((((isClosed_le continuous_const hs).inter (isClosed_le hs continuous_const)).inter
    (isClosed_le continuous_const hi)).inter (isClosed_le hi continuous_const)).inter
    (isClosed_le continuous_const (hs.add hi))).inter (isClosed_le (hs.add hi) continuous_const)

theorem isCompact_feasibleRegion (m : ℕ) : IsCompact (feasibleRegion m) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_feasibleRegion m) ?_
  rw [isBounded_iff_forall_norm_le]
  refine ⟨Real.sqrt (Fintype.card (Fin m ⊕ Fin m)), fun x hx ↦ ?_⟩
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ idx : Fin m ⊕ Fin m, ‖x idx‖ ^ 2 ≤ Fintype.card (Fin m ⊕ Fin m) := by
    calc ∑ idx : Fin m ⊕ Fin m, ‖x idx‖ ^ 2
      _ ≤ ∑ _idx : Fin m ⊕ Fin m, (1 : ℝ) := by
          refine Finset.sum_le_sum fun idx _ ↦ ?_
          rw [Real.norm_eq_abs, sq_abs]
          rcases idx with j | j
          · have hj := mem_feasibleRegion_iff.mp hx j
            change (redS x j) ^ 2 ≤ 1
            nlinarith [hj.1, hj.2.1]
          · have hj := mem_feasibleRegion_iff.mp hx j
            change (redI x j) ^ 2 ≤ 1
            nlinarith [hj.2.2.1, hj.2.2.2.1]
      _ = Fintype.card (Fin m ⊕ Fin m) := by simp
  exact Real.sqrt_le_sqrt hsum

/-- Global forward existence and uniqueness of solutions to starting in `Γ`. -/
theorem existsUnique_reducedSolution_on_Ici {y₀ : ReducedState m} (hy₀ : y₀ ∈ feasibleRegion m) :
    ∃ y : ℝ → ReducedState m,
      y 0 = y₀ ∧
      (∀ t ∈ Set.Ici (0 : ℝ), y t ∈ feasibleRegion m) ∧
      p.IsReducedSolution y ∧
      ∀ z : ℝ → ReducedState m, z 0 = y₀ → p.IsReducedSolution z →
        EqOn z y (Set.Ici 0) := by
  obtain ⟨y, hy0, hy_all, hy_uniq⟩ := ODE.existsUnique_globalForward_of_compactTrapping
    isOpen_univ p.contDiff_reducedSystemField.contDiffOn (mem_univ y₀)
    (isCompact_feasibleRegion m) (subset_univ _)
    (fun T γ _ hγ0 hγ ↦ p.mem_feasibleRegion_on_Ico_of_sol (hγ0 ▸ hy₀)
      (fun t ht ↦ (hγ t ht).2))
  refine ⟨y, hy0, fun t ht ↦ (hy_all t ht).2.1, fun t ht ↦ (hy_all t ht).2.2,
    fun z hz0 hz ↦ hy_uniq z hz0 fun t ht ↦ ⟨mem_univ _, (hz t ht).hasDerivWithinAt⟩⟩

/-! ### 3. Endemic Self-Consistency Equation and Theorem 1 -/

/-- Right-hand side of the endemic self-consistency equation:
`∑_{j=1}^m P(r_j) (β φ ρ π r_j² I) / (λ(φ + θ(r_j)) + β φ ρ π r_j² I)`. -/
noncomputable def selfConsistencyRHS (I : ℝ) : ℝ :=
  ∑ j, p.P j * ((p.β * p.φ * p.ρ * Real.pi * (p.r j) ^ 2 * I) /
    (p.lam * (p.φ + p.vaccRate j) + p.β * p.φ * p.ρ * Real.pi * (p.r j) ^ 2 * I))

/-- Self-consistency function `F(I*)` from Section 3 (`F(I*) = selfConsistencyRHS(I*) - I*`). -/
noncomputable def selfConsistencyF (I : ℝ) : ℝ :=
  p.selfConsistencyRHS I - I

/-- Normalized kernel `G(I) = ∑_{j=1}^m P(r_j) (β φ ρ π r_j²) / (λ(φ + θ(r_j)) + β φ ρ π r_j² I)`
satisfying `F(I) = I * (G(I) - 1)` and `G(0) = R₀`. -/
noncomputable def eeKernel (I : ℝ) : ℝ :=
  ∑ j, p.P j * ((p.β * p.φ * p.ρ * Real.pi * (p.r j) ^ 2) /
    (p.lam * (p.φ + p.vaccRate j) + p.β * p.φ * p.ρ * Real.pi * (p.r j) ^ 2 * I))

lemma selfConsistencyF_eq_mul_eeKernel_sub_one (I : ℝ) :
    p.selfConsistencyF I = I * (p.eeKernel I - 1) := by
  simp only [selfConsistencyF, selfConsistencyRHS, eeKernel]
  rw [mul_sub, mul_one, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

lemma eeKernel_zero [NeZero m] : p.eeKernel 0 = p.basicReprodNum := by
  simp only [eeKernel, basicReprodNum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hlam : p.lam ≠ 0 := p.lam_pos.ne'
  have hφθ : p.φ + p.vaccRate j ≠ 0 := (p.φ_add_vaccRate_pos j).ne'
  simp only [mul_zero, add_zero]
  field_simp [hlam, hφθ]

private lemma transmissionCoeff_pos (j : Fin m) :
    0 < p.β * p.φ * p.ρ * Real.pi * (p.r j) ^ 2 := by
  have hr : 0 < p.r j := p.r_pos j
  have hβ : 0 < p.β := p.β_pos
  have hφ : 0 < p.φ := p.φ_pos
  have hρ : 0 < p.ρ := p.ρ_pos
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

lemma eeKernel_one_lt_one [NeZero m] : p.eeKernel 1 < 1 := by
  have hterm : ∀ j ∈ Finset.univ,
      p.P j * ((p.β * p.φ * p.ρ * Real.pi * (p.r j) ^ 2) /
        (p.lam * (p.φ + p.vaccRate j) + p.β * p.φ * p.ρ * Real.pi * (p.r j) ^ 2 * 1)) < p.P j := by
    intro j _
    have hnum := p.transmissionCoeff_pos j
    have hden1 : 0 < p.lam * (p.φ + p.vaccRate j) := mul_pos p.lam_pos (p.φ_add_vaccRate_pos j)
    have hfrac : (p.β * p.φ * p.ρ * Real.pi * (p.r j) ^ 2) /
        (p.lam * (p.φ + p.vaccRate j) + p.β * p.φ * p.ρ * Real.pi * (p.r j) ^ 2 * 1) < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    exact mul_lt_of_lt_one_right (p.P_pos j) hfrac
  calc p.eeKernel 1 < ∑ j : Fin m, p.P j :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty hterm
    _ = 1 := p.P_sum

lemma strictAntiOn_eeKernel [NeZero m] : StrictAntiOn p.eeKernel (Set.Ici 0) := by
  intro x hx y hy hxy
  refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ ?_
  have hnum := p.transmissionCoeff_pos j
  have hden1 : 0 < p.lam * (p.φ + p.vaccRate j) := mul_pos p.lam_pos (p.φ_add_vaccRate_pos j)
  have hdx : 0 < p.lam * (p.φ + p.vaccRate j) + p.β * p.φ * p.ρ * Real.pi * (p.r j) ^ 2 * x := by
    have : 0 ≤ x := hx
    nlinarith
  refine mul_lt_mul_of_pos_left ?_ (p.P_pos j)
  exact div_lt_div_of_pos_left hnum hdx (by nlinarith)

lemma continuousOn_eeKernel [NeZero m] : ContinuousOn p.eeKernel (Set.Ici 0) := by
  have hterm (j : Fin m) : ContinuousOn
      (fun x ↦ p.P j * ((p.β * p.φ * p.ρ * Real.pi * (p.r j) ^ 2) /
        (p.lam * (p.φ + p.vaccRate j) + p.β * p.φ * p.ρ * Real.pi * (p.r j) ^ 2 * x)))
      (Set.Ici 0) := by
    refine ContinuousOn.mul continuousOn_const
      (ContinuousOn.div continuousOn_const (by fun_prop) fun x hx ↦ ?_)
    have hden1 : 0 < p.lam * (p.φ + p.vaccRate j) := mul_pos p.lam_pos (p.φ_add_vaccRate_pos j)
    have hnum := (p.transmissionCoeff_pos j).le
    have hx0 : 0 ≤ x := hx
    linarith [mul_nonneg hnum hx0]
  change ContinuousOn (fun x ↦ ∑ j, _) (Set.Ici 0)
  fun_prop (disch := intro _ hx; exact hterm _ _ hx)

/-- Existence and uniqueness of a positive endemic infection density `I* ∈ (0, 1)` solving
`F(I*) = 0` if and only if `R₀ > 1`. -/
theorem existsUnique_pos_selfConsistencyRoot_iff [NeZero m] :
    (∃! I : ℝ, 0 < I ∧ p.selfConsistencyF I = 0) ↔ 1 < p.basicReprodNum := by
  constructor
  · rintro ⟨I, ⟨hI_pos, hF⟩, _⟩
    rw [p.selfConsistencyF_eq_mul_eeKernel_sub_one, mul_eq_zero] at hF
    rcases hF with rfl | hG
    · exact absurd hI_pos (lt_irrefl 0)
    · have hG1 : p.eeKernel I = 1 := sub_eq_zero.mp hG
      calc 1 = p.eeKernel I := hG1.symm
        _ < p.eeKernel 0 := p.strictAntiOn_eeKernel le_rfl hI_pos.le hI_pos
        _ = p.basicReprodNum := p.eeKernel_zero
  · intro hR₀
    have hG0 : 1 < p.eeKernel 0 := p.eeKernel_zero.symm ▸ hR₀
    have hG1 : p.eeKernel 1 < 1 := p.eeKernel_one_lt_one
    have hmem : (1 : ℝ) ∈ Ioo (p.eeKernel 1) (p.eeKernel 0) := ⟨hG1, hG0⟩
    have hivt := intermediate_value_Ioo' (zero_le_one (α := ℝ))
      (p.continuousOn_eeKernel.mono Icc_subset_Ici_self) hmem
    obtain ⟨I, hI_Ioo, hGI⟩ := hivt
    refine ⟨I, ⟨hI_Ioo.1, ?_⟩, fun J ⟨hJ_pos, hFJ⟩ ↦ ?_⟩
    · rw [p.selfConsistencyF_eq_mul_eeKernel_sub_one, hGI, sub_self, mul_zero]
    · rw [p.selfConsistencyF_eq_mul_eeKernel_sub_one, mul_eq_zero] at hFJ
      rcases hFJ with rfl | hGJ
      · exact absurd hJ_pos (lt_irrefl 0)
      · have hGJ1 : p.eeKernel J = 1 := sub_eq_zero.mp hGJ
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · linarith [p.strictAntiOn_eeKernel hJ_pos.le hI_Ioo.1.le hlt]
        · linarith [p.strictAntiOn_eeKernel hI_Ioo.1.le hJ_pos.le hgt]

/-- Unique positive equilibrium infected density `I* ∈ (0, 1)` when `R₀ > 1` (and `0` when
`R₀ ≤ 1`). -/
noncomputable def eeInfectedStar [NeZero m] : ℝ := by
  classical
  exact if h : 1 < p.basicReprodNum then
    Classical.choose ((p.existsUnique_pos_selfConsistencyRoot_iff).mpr h)
  else 0

lemma eeInfectedStar_pos [NeZero m] (hR₀ : 1 < p.basicReprodNum) : 0 < p.eeInfectedStar := by
  classical
  simp only [eeInfectedStar, hR₀, ↓reduceDIte]
  exact (Classical.choose_spec ((p.existsUnique_pos_selfConsistencyRoot_iff).mpr hR₀)).1.1

lemma eeKernel_eeInfectedStar [NeZero m] (hR₀ : 1 < p.basicReprodNum) :
    p.eeKernel p.eeInfectedStar = 1 := by
  classical
  have hspec : p.selfConsistencyF p.eeInfectedStar = 0 := by
    simp only [eeInfectedStar, hR₀, ↓reduceDIte]
    exact (Classical.choose_spec ((p.existsUnique_pos_selfConsistencyRoot_iff).mpr hR₀)).1.2
  rw [p.selfConsistencyF_eq_mul_eeKernel_sub_one, mul_eq_zero] at hspec
  rcases hspec with h0 | h1
  · exact absurd h0 (p.eeInfectedStar_pos hR₀).ne'
  · exact sub_eq_zero.mp h1

lemma eeInfectedStar_lt_one [NeZero m] (hR₀ : 1 < p.basicReprodNum) : p.eeInfectedStar < 1 := by
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with h1 | hgt
  · have := p.eeKernel_eeInfectedStar hR₀
    rw [← h1] at this
    linarith [p.eeKernel_one_lt_one]
  · have := p.strictAntiOn_eeKernel zero_le_one (p.eeInfectedStar_pos hR₀).le hgt
    rw [p.eeKernel_eeInfectedStar hR₀] at this
    linarith [p.eeKernel_one_lt_one]

lemma eeInfectedStar_unique [NeZero m] (hR₀ : 1 < p.basicReprodNum) {I : ℝ}
    (hI : 0 < I) (hF : p.selfConsistencyF I = 0) : I = p.eeInfectedStar := by
  classical
  have hunique := (Classical.choose_spec ((p.existsUnique_pos_selfConsistencyRoot_iff).mpr hR₀)).2
  simpa only [eeInfectedStar, hR₀, ↓reduceDIte] using hunique I ⟨hI, hF⟩

/-- Endemic equilibrium `E* = (s*_{r₁}, i*_{r₁}, ..., s*_{r_m}, i*_{r_m})` (Eq. `\label{func10}`
and `\label{func6}`). -/
noncomputable def eePoint [NeZero m] : ReducedState m :=
  mkReducedState
    (fun j ↦ (p.lam * p.φ) /
      (p.lam * (p.φ + p.vaccRate j) + p.β * p.φ * p.ρ * Real.pi * (p.r j) ^ 2 * p.eeInfectedStar))
    (fun j ↦ (p.β * p.φ * p.ρ * Real.pi * (p.r j) ^ 2 * p.eeInfectedStar) /
      (p.lam * (p.φ + p.vaccRate j) + p.β * p.φ * p.ρ * Real.pi * (p.r j) ^ 2 * p.eeInfectedStar))

lemma redS_eePoint [NeZero m] (j : Fin m) :
    redS p.eePoint j = (p.lam * p.φ) /
      (p.lam * (p.φ + p.vaccRate j) + p.β * p.φ * p.ρ * Real.pi * (p.r j) ^ 2 * p.eeInfectedStar) :=
  by rfl

lemma redI_eePoint [NeZero m] (j : Fin m) :
    redI p.eePoint j = (p.β * p.φ * p.ρ * Real.pi * (p.r j) ^ 2 * p.eeInfectedStar) /
      (p.lam * (p.φ + p.vaccRate j) + p.β * p.φ * p.ρ * Real.pi * (p.r j) ^ 2 * p.eeInfectedStar) :=
  by rfl

lemma totalInfected_eePoint [NeZero m] (hR₀ : 1 < p.basicReprodNum) :
    p.totalInfected p.eePoint = p.eeInfectedStar := by
  rw [totalInfected_def]
  have hsum : ∑ j, p.P j * redI p.eePoint j = p.eeInfectedStar * p.eeKernel p.eeInfectedStar := by
    simp only [redI_eePoint, eeKernel, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsum, p.eeKernel_eeInfectedStar hR₀, mul_one]

lemma eePoint_bounds [NeZero m] (hR₀ : 1 < p.basicReprodNum) (j : Fin m) :
    0 < redS p.eePoint j ∧ redS p.eePoint j < 1 ∧
    0 < redI p.eePoint j ∧ redI p.eePoint j < 1 ∧
    redS p.eePoint j + redI p.eePoint j < 1 := by
  have hI_pos := p.eeInfectedStar_pos hR₀
  have hterm_pos : 0 < p.β * p.φ * p.ρ * Real.pi * (p.r j) ^ 2 * p.eeInfectedStar :=
    mul_pos (p.transmissionCoeff_pos j) hI_pos
  have hlamφ_pos : 0 < p.lam * p.φ := mul_pos p.lam_pos p.φ_pos
  have hlamθ_pos : 0 < p.lam * p.vaccRate j := mul_pos p.lam_pos (p.vaccRate_pos j)
  have hden_pos : 0 < p.lam * (p.φ + p.vaccRate j) +
      p.β * p.φ * p.ρ * Real.pi * (p.r j) ^ 2 * p.eeInfectedStar := by linarith
  rw [redS_eePoint, redI_eePoint]
  have hs_pos : 0 < (p.lam * p.φ) /
      (p.lam * (p.φ + p.vaccRate j) + p.β * p.φ * p.ρ * Real.pi * (p.r j) ^ 2 * p.eeInfectedStar) :=
    div_pos hlamφ_pos hden_pos
  have hi_pos : 0 < (p.β * p.φ * p.ρ * Real.pi * (p.r j) ^ 2 * p.eeInfectedStar) /
      (p.lam * (p.φ + p.vaccRate j) + p.β * p.φ * p.ρ * Real.pi * (p.r j) ^ 2 * p.eeInfectedStar) :=
    div_pos hterm_pos hden_pos
  have hsum_lt : (p.lam * p.φ) /
      (p.lam * (p.φ + p.vaccRate j) + p.β * p.φ * p.ρ * Real.pi * (p.r j) ^ 2 * p.eeInfectedStar) +
      (p.β * p.φ * p.ρ * Real.pi * (p.r j) ^ 2 * p.eeInfectedStar) /
      (p.lam * (p.φ + p.vaccRate j) +
        p.β * p.φ * p.ρ * Real.pi * (p.r j) ^ 2 * p.eeInfectedStar) < 1 := by
    rw [← add_div, div_lt_one hden_pos]
    linarith
  exact ⟨hs_pos, by linarith, hi_pos, by linarith, hsum_lt⟩

lemma dfePoint_mem_feasibleRegion [NeZero m] : p.dfePoint ∈ feasibleRegion m := by
  rw [mem_feasibleRegion_iff]
  intro j
  have hφ : 0 < p.φ := p.φ_pos
  have hθ : 0 < p.vaccRate j := p.vaccRate_pos j
  have hs_pos : 0 < p.φ / (p.φ + p.vaccRate j) := div_pos hφ (add_pos hφ hθ)
  have hs_lt : p.φ / (p.φ + p.vaccRate j) < 1 := by
    rw [div_lt_one (add_pos hφ hθ)]; linarith
  simp only [redS_dfePoint, redI_dfePoint, add_zero]
  exact ⟨hs_pos.le, hs_lt.le, le_rfl, zero_le_one, hs_pos.le, hs_lt.le⟩

lemma isReducedEquilibrium_dfePoint [NeZero m] : p.IsReducedEquilibrium p.dfePoint := by
  rw [isReducedEquilibrium_iff]
  ext idx
  rcases idx with j | j
  · change redS (p.reducedSystemField p.dfePoint) j = 0
    simp only [reducedSystemField_redS, redS_dfePoint, redI_dfePoint, totalInfected_dfePoint]
    have hne : (p.φ + p.vaccRate j) ≠ 0 := (p.φ_add_vaccRate_pos j).ne'
    field_simp [hne]
    ring
  · change redI (p.reducedSystemField p.dfePoint) j = 0
    simp [reducedSystemField_redI, redI_dfePoint, totalInfected_dfePoint]

lemma isReducedEquilibrium_eePoint [NeZero m] (hR₀ : 1 < p.basicReprodNum) :
    p.IsReducedEquilibrium p.eePoint := by
  rw [isReducedEquilibrium_iff]
  ext idx
  rcases idx with j | j
  · change redS (p.reducedSystemField p.eePoint) j = 0
    simp only [reducedSystemField_redS, redS_eePoint, redI_eePoint, p.totalInfected_eePoint hR₀]
    have hterm_pos : 0 < p.β * p.φ * p.ρ * Real.pi * (p.r j) ^ 2 * p.eeInfectedStar :=
      mul_pos (p.transmissionCoeff_pos j) (p.eeInfectedStar_pos hR₀)
    have hden_ne : (p.lam * (p.φ + p.vaccRate j) +
        p.β * p.φ * p.ρ * Real.pi * (p.r j) ^ 2 * p.eeInfectedStar) ≠ 0 := by
      have : 0 < p.lam * (p.φ + p.vaccRate j) := mul_pos p.lam_pos (p.φ_add_vaccRate_pos j)
      linarith
    field_simp [hden_ne]
    ring
  · change redI (p.reducedSystemField p.eePoint) j = 0
    simp only [reducedSystemField_redI, redS_eePoint, redI_eePoint, p.totalInfected_eePoint hR₀]
    have hterm_pos : 0 < p.β * p.φ * p.ρ * Real.pi * (p.r j) ^ 2 * p.eeInfectedStar :=
      mul_pos (p.transmissionCoeff_pos j) (p.eeInfectedStar_pos hR₀)
    have hden_ne : (p.lam * (p.φ + p.vaccRate j) +
        p.β * p.φ * p.ρ * Real.pi * (p.r j) ^ 2 * p.eeInfectedStar) ≠ 0 := by
      have : 0 < p.lam * (p.φ + p.vaccRate j) := mul_pos p.lam_pos (p.φ_add_vaccRate_pos j)
      linarith
    field_simp [hden_ne]
    ring

/-- **Theorem 1 (Section 3)**: For system and `R₀` defined by:
1. The disease-free equilibrium `E₀` always belongs to `Γ` and is the unique
   equilibrium in `Γ` with `I = 0`.
2. An endemic equilibrium `E* ∈ Γ \ {E₀}` exists if and only if `R₀ > 1`, in which case `E*` is
   uniquely given by and satisfies `0 < s*_j < 1`, `0 < i*_j < 1`, and
   `s*_j + i*_j < 1` for every `j`. -/
theorem theorem1_equilibria [NeZero m] :
    (p.dfePoint ∈ feasibleRegion m ∧ p.IsReducedEquilibrium p.dfePoint ∧
      ∀ x ∈ feasibleRegion m, p.IsReducedEquilibrium x → p.totalInfected x = 0 → x = p.dfePoint) ∧
    ((∃ x ∈ feasibleRegion m, p.IsReducedEquilibrium x ∧ x ≠ p.dfePoint) ↔ 1 < p.basicReprodNum) ∧
    (1 < p.basicReprodNum →
      p.eePoint ∈ feasibleRegion m ∧ p.eePoint ≠ p.dfePoint ∧ p.IsReducedEquilibrium p.eePoint ∧
      (∀ j : Fin m, 0 < redS p.eePoint j ∧ redS p.eePoint j < 1 ∧
        0 < redI p.eePoint j ∧ redI p.eePoint j < 1 ∧ redS p.eePoint j + redI p.eePoint j < 1) ∧
      ∀ x ∈ feasibleRegion m, p.IsReducedEquilibrium x → x ≠ p.dfePoint → x = p.eePoint) := by
  have h_eq_form : ∀ x ∈ feasibleRegion m, p.IsReducedEquilibrium x →
      (∀ j : Fin m,
        redS x j = (p.lam * p.φ) /
          (p.lam * (p.φ + p.vaccRate j) +
            p.β * p.φ * p.ρ * Real.pi * (p.r j) ^ 2 * p.totalInfected x) ∧
        redI x j = (p.β * p.φ * p.ρ * Real.pi * (p.r j) ^ 2 * p.totalInfected x) /
          (p.lam * (p.φ + p.vaccRate j) +
            p.β * p.φ * p.ρ * Real.pi * (p.r j) ^ 2 * p.totalInfected x)) := by
    intro x hx heq j
    rw [isReducedEquilibrium_iff] at heq
    have hs_eq : redS (p.reducedSystemField x) j = 0 :=
      congrArg (fun z : ReducedState m ↦ redS z j) heq
    have hi_eq : redI (p.reducedSystemField x) j = 0 :=
      congrArg (fun z : ReducedState m ↦ redI z j) heq
    simp only [reducedSystemField_redS, reducedSystemField_redI] at hs_eq hi_eq
    have hI_nonneg : 0 ≤ p.totalInfected x := by
      rw [totalInfected_def]
      exact Finset.sum_nonneg fun k _ ↦
        mul_nonneg (p.P_pos k).le (mem_feasibleRegion_iff.mp hx k).2.2.1
    have hterm_nonneg : 0 ≤ p.β * p.φ * p.ρ * Real.pi * (p.r j) ^ 2 * p.totalInfected x :=
      mul_nonneg (p.transmissionCoeff_pos j).le hI_nonneg
    have hden_pos : 0 < p.lam * (p.φ + p.vaccRate j) +
        p.β * p.φ * p.ρ * Real.pi * (p.r j) ^ 2 * p.totalInfected x := by
      have : 0 < p.lam * (p.φ + p.vaccRate j) := mul_pos p.lam_pos (p.φ_add_vaccRate_pos j)
      linarith
    have hlam : p.lam ≠ 0 := p.lam_pos.ne'
    have hi_rel : redI x j =
        (redS x j * p.β * p.ρ * Real.pi * (p.r j) ^ 2 * p.totalInfected x) / p.lam := by
      rw [eq_div_iff hlam]; linarith
    have hs_val : redS x j = (p.lam * p.φ) /
        (p.lam * (p.φ + p.vaccRate j) +
          p.β * p.φ * p.ρ * Real.pi * (p.r j) ^ 2 * p.totalInfected x) := by
      rw [eq_div_iff hden_pos.ne']
      rw [hi_rel] at hs_eq
      field_simp [hlam] at hs_eq
      linarith
    have hi_val : redI x j = (p.β * p.φ * p.ρ * Real.pi * (p.r j) ^ 2 * p.totalInfected x) /
        (p.lam * (p.φ + p.vaccRate j) +
          p.β * p.φ * p.ρ * Real.pi * (p.r j) ^ 2 * p.totalInfected x) := by
      rw [hi_rel, hs_val]
      field_simp [hlam, hden_pos.ne']
    exact ⟨hs_val, hi_val⟩
  have h_dfe_unique : ∀ x ∈ feasibleRegion m, p.IsReducedEquilibrium x → p.totalInfected x = 0 →
      x = p.dfePoint := by
    intro x hx heq hI0
    ext idx
    rcases idx with j | j
    · change redS x j = redS p.dfePoint j
      rw [(h_eq_form x hx heq j).1, hI0, redS_dfePoint]
      have hlam : p.lam ≠ 0 := p.lam_pos.ne'
      have hφθ : p.φ + p.vaccRate j ≠ 0 := (p.φ_add_vaccRate_pos j).ne'
      simp only [mul_zero, add_zero]
      field_simp [hlam, hφθ]
    · change redI x j = redI p.dfePoint j
      rw [(h_eq_form x hx heq j).2, hI0, redI_dfePoint]
      simp
  have h_ee_props : 1 < p.basicReprodNum →
      p.eePoint ∈ feasibleRegion m ∧ p.eePoint ≠ p.dfePoint ∧ p.IsReducedEquilibrium p.eePoint ∧
      (∀ j : Fin m, 0 < redS p.eePoint j ∧ redS p.eePoint j < 1 ∧
        0 < redI p.eePoint j ∧ redI p.eePoint j < 1 ∧ redS p.eePoint j + redI p.eePoint j < 1) ∧
      ∀ x ∈ feasibleRegion m, p.IsReducedEquilibrium x → x ≠ p.dfePoint → x = p.eePoint := by
    intro hR₀
    have hb := p.eePoint_bounds hR₀
    have hee_mem : p.eePoint ∈ feasibleRegion m := mem_feasibleRegion_iff.mpr fun j ↦
      ⟨(hb j).1.le, (hb j).2.1.le, (hb j).2.2.1.le, (hb j).2.2.2.1.le,
        by linarith [(hb j).1, (hb j).2.2.1], (hb j).2.2.2.2.le⟩
    have hee_ne : p.eePoint ≠ p.dfePoint := fun h ↦ by
      have hI := congrArg p.totalInfected h
      rw [p.totalInfected_eePoint hR₀, totalInfected_dfePoint] at hI
      exact (p.eeInfectedStar_pos hR₀).ne' hI
    refine ⟨hee_mem, hee_ne, p.isReducedEquilibrium_eePoint hR₀, hb, fun x hx heq hne ↦ ?_⟩
    have hI_nonneg : 0 ≤ p.totalInfected x := by
      rw [totalInfected_def]
      exact Finset.sum_nonneg fun k _ ↦
        mul_nonneg (p.P_pos k).le (mem_feasibleRegion_iff.mp hx k).2.2.1
    have hI_pos : 0 < p.totalInfected x := lt_of_le_of_ne hI_nonneg fun h0 ↦
      hne (h_dfe_unique x hx heq h0.symm)
    have hF0 : p.selfConsistencyF (p.totalInfected x) = 0 := by
      rw [selfConsistencyF, selfConsistencyRHS]
      have hsum : ∑ j, p.P j * ((p.β * p.φ * p.ρ * Real.pi * (p.r j) ^ 2 * p.totalInfected x) /
          (p.lam * (p.φ + p.vaccRate j) +
            p.β * p.φ * p.ρ * Real.pi * (p.r j) ^ 2 * p.totalInfected x)) = p.totalInfected x := by
        rw [totalInfected_def]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [← totalInfected_def, ← (h_eq_form x hx heq j).2]
      linarith
    have hI_eq : p.totalInfected x = p.eeInfectedStar := p.eeInfectedStar_unique hR₀ hI_pos hF0
    ext idx
    rcases idx with j | j
    · change redS x j = redS p.eePoint j
      rw [(h_eq_form x hx heq j).1, hI_eq, redS_eePoint]
    · change redI x j = redI p.eePoint j
      rw [(h_eq_form x hx heq j).2, hI_eq, redI_eePoint]
  refine ⟨⟨p.dfePoint_mem_feasibleRegion, p.isReducedEquilibrium_dfePoint, h_dfe_unique⟩, ?_,
    h_ee_props⟩
  constructor
  · rintro ⟨x, hx, heq, hne⟩
    have hI_nonneg : 0 ≤ p.totalInfected x := by
      rw [totalInfected_def]
      exact Finset.sum_nonneg fun k _ ↦
        mul_nonneg (p.P_pos k).le (mem_feasibleRegion_iff.mp hx k).2.2.1
    have hI_pos : 0 < p.totalInfected x := lt_of_le_of_ne hI_nonneg fun h0 ↦
      hne (h_dfe_unique x hx heq h0.symm)
    have hF0 : p.selfConsistencyF (p.totalInfected x) = 0 := by
      rw [selfConsistencyF, selfConsistencyRHS]
      have hsum : ∑ j, p.P j * ((p.β * p.φ * p.ρ * Real.pi * (p.r j) ^ 2 * p.totalInfected x) /
          (p.lam * (p.φ + p.vaccRate j) +
            p.β * p.φ * p.ρ * Real.pi * (p.r j) ^ 2 * p.totalInfected x)) = p.totalInfected x := by
        rw [totalInfected_def]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [← totalInfected_def, ← (h_eq_form x hx heq j).2]
      linarith
    exact p.existsUnique_pos_selfConsistencyRoot_iff.mp
      ⟨p.totalInfected x, ⟨hI_pos, hF0⟩, fun J ⟨hJ, hFJ⟩ ↦ by
        by_contra hneJ
        rw [p.selfConsistencyF_eq_mul_eeKernel_sub_one, mul_eq_zero] at hFJ
        rw [p.selfConsistencyF_eq_mul_eeKernel_sub_one, mul_eq_zero] at hF0
        have hGJ : p.eeKernel J = 1 := sub_eq_zero.mp (hFJ.resolve_left hJ.ne')
        have hGI : p.eeKernel (p.totalInfected x) = 1 :=
          sub_eq_zero.mp (hF0.resolve_left hI_pos.ne')
        rcases lt_or_gt_of_ne hneJ with hlt | hgt
        · linarith [p.strictAntiOn_eeKernel hJ.le hI_pos.le hlt]
        · linarith [p.strictAntiOn_eeKernel hI_pos.le hJ.le hgt]⟩
  · intro hR₀
    obtain ⟨hee_mem, hee_ne, hee_eq, _⟩ := h_ee_props hR₀
    exact ⟨p.eePoint, hee_mem, hee_eq, hee_ne⟩

end ModelParams

end

end Papers.arxiv_1902_06393

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sahsene Altinkaya, Samaneh G. Hamidi, Jay
   M. Jahangiri, Sibel Yalcin, "Inclusion properties for bi-univalent functions of complex order
   defined by combining of Faber polynomial expansions and Fibonacci numbers", arXiv:1901.07367
   (v1), https://arxiv.org/abs/1901.07367v1. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_1901_07367.Defs
public import Papers.arxiv_1901_07367.Fibonacci

import PaperLib.Analysis.Complex.BiUnivalent.Basic
import PaperLib.Analysis.UnivalentFunctions.BiUnivalent
import PaperLib.Analysis.UnivalentFunctions.SchwarzCoeff
import PaperLib.Analysis.UnivalentFunctions.SchwarzParseval
import Mathlib.Analysis.Complex.TaylorSeries
import Papers.arxiv_1901_07367.TheoremTwoCert
import Papers.arxiv_1901_07367.TheoremTwoRealBounds

/-!
# Coefficient Bounds for the Tremblay Fibonacci Class (Theorem 10)

Formalizes Section 3, Theorem 10 (`main.tex:581-767`), equations `(10)`–`(16)` and `(18)`
(–, ), and Corollaries 11–12 (`main.tex:769-804`) of
`main.tex` (`arXiv:1901.07367v1`).

For the branch `3 * ‖w‖ * |τ| < 4` of the second bound on `|a₃|`, the unproved substitution step
at `main.tex:757` is closed rigorously by combining fourth- and fifth-order subordination
equations with Parseval's inequality on `Complex.IsSchwarzMap` (`SchwarzParseval`) and the
certified rational box tree `theoremTwoTree` (`TheoremTwoRealBounds` / `TheoremTwoCert`).

## Main declarations

- `tremblayFibClass_coeff_equations_two_three`: equations `(10)`–`(16)` and `(18)`.
- `norm_taylorCoeffZero_two_le_of_inTremblayFibClass`,
  `norm_taylorCoeffZero_three_le_of_inTremblayFibClass`: Theorem 10 (`main.tex:581-612`).
- `norm_taylorCoeffZero_two_le_of_inComplexOrderFibClass`,
  `norm_taylorCoeffZero_three_le_of_inComplexOrderFibClass`: Corollary 11 (`main.tex:769-791`).
- `norm_taylorCoeffZero_two_le_of_inBiUnivalentFibClass`,
  `norm_taylorCoeffZero_three_le_of_inBiUnivalentFibClass`: Corollary 12 (`main.tex:793-804`).

## Source correspondence

In `main.tex` (`arXiv:1901.07367v1`):

- Theorem 10 (`main.tex:581-767`, –):
  `tremblayFibClass_coeff_equations_two_three`,
  `norm_taylorCoeffZero_two_le_of_inTremblayFibClass`,
  `norm_taylorCoeffZero_three_le_of_inTremblayFibClass`.
- Corollary 11 (`main.tex:769-791`):
  `norm_taylorCoeffZero_two_le_of_inComplexOrderFibClass`,
  `norm_taylorCoeffZero_three_le_of_inComplexOrderFibClass`.
- Corollary 12 (`main.tex:793-804`):
  `norm_taylorCoeffZero_two_le_of_inBiUnivalentFibClass`,
  `norm_taylorCoeffZero_three_le_of_inBiUnivalentFibClass`.

## Formalization notes

The unproved step at `main.tex:757` is true and proved unconditionally via `TheoremTwoRealBounds`.
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_1901_07367

private lemma tremblay_mul_two {μ ρ : ℝ} (hμ : 0 < μ) (hρ : 0 < ρ) :
    (2 : ℝ) * (ρ / μ) * tremblayCoeff μ ρ 2 = 2 * (μ + 1) / (ρ + 1) := by
  rw [tremblayCoeff_succ hμ hρ le_rfl, tremblayCoeff_one hμ hρ]
  push_cast
  field_simp [hμ.ne', hρ.ne']
  ring

private lemma tremblay_mul_three {μ ρ : ℝ} (hμ : 0 < μ) (hρ : 0 < ρ) :
    (3 : ℝ) * (ρ / μ) * tremblayCoeff μ ρ 3 =
      3 * (μ + 1) * (μ + 2) / ((ρ + 1) * (ρ + 2)) := by
  rw [tremblayCoeff_succ hμ hρ (by omega), tremblayCoeff_succ hμ hρ le_rfl,
    tremblayCoeff_one hμ hρ]
  push_cast
  field_simp [hμ.ne', hρ.ne']
  ring

private lemma tremblay_mul_four {μ ρ : ℝ} (hμ : 0 < μ) (hρ : 0 < ρ) :
    (4 : ℝ) * (ρ / μ) * tremblayCoeff μ ρ 4 =
      4 * (μ + 1) * (μ + 2) * (μ + 3) / ((ρ + 1) * (ρ + 2) * (ρ + 3)) := by
  rw [tremblayCoeff_succ hμ hρ (by omega), tremblayCoeff_succ hμ hρ (by omega),
    tremblayCoeff_succ hμ hρ le_rfl, tremblayCoeff_one hμ hρ]
  push_cast
  field_simp [hμ.ne', hρ.ne']
  ring

private lemma tremblay_mul_five {μ ρ : ℝ} (hμ : 0 < μ) (hρ : 0 < ρ) :
    (5 : ℝ) * (ρ / μ) * tremblayCoeff μ ρ 5 =
      5 * (μ + 1) * (μ + 2) * (μ + 3) * (μ + 4) /
        ((ρ + 1) * (ρ + 2) * (ρ + 3) * (ρ + 4)) := by
  rw [tremblayCoeff_succ hμ hρ (by omega), tremblayCoeff_succ hμ hρ (by omega),
    tremblayCoeff_succ hμ hρ (by omega), tremblayCoeff_succ hμ hρ le_rfl,
    tremblayCoeff_one hμ hρ]
  push_cast
  field_simp [hμ.ne', hρ.ne']
  ring

private lemma schwarz_coeff_two_norm_le {ω : ℂ → ℂ} (hω : Complex.IsSchwarzMap ω) :
    ‖Complex.taylorCoeffZero ω 2‖ ≤ 1 - ‖Complex.taylorCoeffZero ω 1‖ ^ 2 := by
  rw [Complex.taylorCoeffZero_two, Complex.taylorCoeffZero_one]
  exact hω.norm_coeff_two_le

private lemma tremblaySubord_coeff_eq {μ ρ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hρ0 : 0 < ρ)
    (γ : ℂ) {h u : ℂ → ℂ} (hh : DifferentiableOn ℂ h (Metric.ball 0 1))
    (hu : Complex.IsSchwarzMap u)
    (heq : Set.EqOn (tremblaySubordFun μ ρ γ h) (fibGen ∘ u) (Metric.ball 0 1)) :
    (2 * ((μ : ℂ) + 1) / (γ * ((ρ : ℂ) + 1))) * Complex.taylorCoeffZero h 2 =
        (Real.goldenConj : ℂ) * Complex.taylorCoeffZero u 1 ∧
      (3 * ((μ : ℂ) + 1) * ((μ : ℂ) + 2) / (γ * ((ρ : ℂ) + 1) * ((ρ : ℂ) + 2))) *
          Complex.taylorCoeffZero h 3 =
        (Real.goldenConj : ℂ) * Complex.taylorCoeffZero u 2 +
          3 * (Real.goldenConj : ℂ) ^ 2 * Complex.taylorCoeffZero u 1 ^ 2 ∧
      (4 * ((μ : ℂ) + 1) * ((μ : ℂ) + 2) * ((μ : ℂ) + 3) /
          (γ * ((ρ : ℂ) + 1) * ((ρ : ℂ) + 2) * ((ρ : ℂ) + 3))) *
          Complex.taylorCoeffZero h 4 =
        (Real.goldenConj : ℂ) * Complex.taylorCoeffZero u 3 +
          6 * (Real.goldenConj : ℂ) ^ 2 * Complex.taylorCoeffZero u 1 *
            Complex.taylorCoeffZero u 2 +
          4 * (Real.goldenConj : ℂ) ^ 3 * Complex.taylorCoeffZero u 1 ^ 3 ∧
      (5 * ((μ : ℂ) + 1) * ((μ : ℂ) + 2) * ((μ : ℂ) + 3) * ((μ : ℂ) + 4) /
          (γ * ((ρ : ℂ) + 1) * ((ρ : ℂ) + 2) * ((ρ : ℂ) + 3) * ((ρ : ℂ) + 4))) *
          Complex.taylorCoeffZero h 5 =
        (Real.goldenConj : ℂ) * Complex.taylorCoeffZero u 4 +
          3 * (Real.goldenConj : ℂ) ^ 2 *
            (Complex.taylorCoeffZero u 2 ^ 2 +
              2 * Complex.taylorCoeffZero u 1 * Complex.taylorCoeffZero u 3) +
          12 * (Real.goldenConj : ℂ) ^ 3 * Complex.taylorCoeffZero u 1 ^ 2 *
            Complex.taylorCoeffZero u 2 +
          7 * (Real.goldenConj : ℂ) ^ 4 * Complex.taylorCoeffZero u 1 ^ 4 := by
  have hc12 := Complex.taylorCoeffZero_comp_zero_one_two differentiableOn_fibGen hu
  have hc3 := Complex.taylorCoeffZero_comp_three differentiableOn_fibGen hu
  have hc4 := Complex.taylorCoeffZero_comp_four differentiableOn_fibGen hu
  have hL1 := (Complex.taylorCoeffZero_congr_ball heq 1).trans hc12.2.1
  have hL2 := (Complex.taylorCoeffZero_congr_ball heq 2).trans hc12.2.2
  have hL3 := (Complex.taylorCoeffZero_congr_ball heq 3).trans hc3
  have hL4 := (Complex.taylorCoeffZero_congr_ball heq 4).trans hc4
  rw [taylorCoeffZero_tremblaySubordFun_succ hμ0 hμ1 hρ0 γ hh 0] at hL1
  rw [taylorCoeffZero_tremblaySubordFun_succ hμ0 hμ1 hρ0 γ hh 1] at hL2
  rw [taylorCoeffZero_tremblaySubordFun_succ hμ0 hμ1 hρ0 γ hh 2] at hL3
  rw [taylorCoeffZero_tremblaySubordFun_succ hμ0 hμ1 hρ0 γ hh 3] at hL4
  have hm2 : ((2 : ℕ) : ℂ) * ((ρ : ℂ) / (μ : ℂ)) * (tremblayCoeff μ ρ 2 : ℂ) =
      2 * ((μ : ℂ) + 1) / ((ρ : ℂ) + 1) := by
    have h : ((2 : ℝ) * (ρ / μ) * tremblayCoeff μ ρ 2 : ℂ) =
        ((2 * (μ + 1) / (ρ + 1) : ℝ) : ℂ) := by exact_mod_cast tremblay_mul_two hμ0 hρ0
    push_cast at h; exact h
  have hm3 : ((3 : ℕ) : ℂ) * ((ρ : ℂ) / (μ : ℂ)) * (tremblayCoeff μ ρ 3 : ℂ) =
      3 * ((μ : ℂ) + 1) * ((μ : ℂ) + 2) / (((ρ : ℂ) + 1) * ((ρ : ℂ) + 2)) := by
    have h : ((3 : ℝ) * (ρ / μ) * tremblayCoeff μ ρ 3 : ℂ) =
        ((3 * (μ + 1) * (μ + 2) / ((ρ + 1) * (ρ + 2)) : ℝ) : ℂ) := by
      exact_mod_cast tremblay_mul_three hμ0 hρ0
    push_cast at h; exact h
  have hm4 : ((4 : ℕ) : ℂ) * ((ρ : ℂ) / (μ : ℂ)) * (tremblayCoeff μ ρ 4 : ℂ) =
      4 * ((μ : ℂ) + 1) * ((μ : ℂ) + 2) * ((μ : ℂ) + 3) /
        (((ρ : ℂ) + 1) * ((ρ : ℂ) + 2) * ((ρ : ℂ) + 3)) := by
    have h : ((4 : ℝ) * (ρ / μ) * tremblayCoeff μ ρ 4 : ℂ) =
        ((4 * (μ + 1) * (μ + 2) * (μ + 3) / ((ρ + 1) * (ρ + 2) * (ρ + 3)) : ℝ) : ℂ) := by
      exact_mod_cast tremblay_mul_four hμ0 hρ0
    push_cast at h; exact h
  have hm5 : ((5 : ℕ) : ℂ) * ((ρ : ℂ) / (μ : ℂ)) * (tremblayCoeff μ ρ 5 : ℂ) =
      5 * ((μ : ℂ) + 1) * ((μ : ℂ) + 2) * ((μ : ℂ) + 3) * ((μ : ℂ) + 4) /
        (((ρ : ℂ) + 1) * ((ρ : ℂ) + 2) * ((ρ : ℂ) + 3) * ((ρ : ℂ) + 4)) := by
    have h : ((5 : ℝ) * (ρ / μ) * tremblayCoeff μ ρ 5 : ℂ) =
        ((5 * (μ + 1) * (μ + 2) * (μ + 3) * (μ + 4) /
          ((ρ + 1) * (ρ + 2) * (ρ + 3) * (ρ + 4)) : ℝ) : ℂ) := by
      exact_mod_cast tremblay_mul_five hμ0 hρ0
    push_cast at h; exact h
  simp only [Nat.reduceAdd, taylorCoeffZero_fibGen, fibGenCoeff_one, fibGenCoeff_two,
    fibGenCoeff_three, fibGenCoeff_four] at hL1 hL2 hL3 hL4
  push_cast at hL1 hL2 hL3 hL4
  have hτ_eq : (1 - (Real.sqrt 5 : ℂ)) / 2 = (Real.goldenConj : ℂ) := by
    rw [Real.goldenConj]; push_cast; rfl
  simp only [Nat.cast_ofNat] at hm2 hm3 hm4 hm5
  rw [hτ_eq] at hL1 hL2 hL3 hL4
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine Eq.trans ?_ (hL1.trans (by ring))
    rw [hm2]; simp only [div_eq_mul_inv, mul_inv]; ring
  · refine Eq.trans ?_ (hL2.trans (by ring))
    rw [hm3]; simp only [div_eq_mul_inv, mul_inv]; ring
  · refine Eq.trans ?_ (hL3.trans (by ring))
    rw [hm4]; simp only [div_eq_mul_inv, mul_inv]; ring
  · refine Eq.trans ?_ (hL4.trans (by ring))
    rw [hm5]; simp only [div_eq_mul_inv, mul_inv]; ring

private lemma tremblayFibClass_coeff_equations_all {μ ρ : ℝ} {γ : ℂ} {f : ℂ → ℂ}
    (hf : InTremblayFibClass μ ρ γ f) :
    ∃ t_map s_map : ℂ → ℂ,
      Complex.IsSchwarzMap t_map ∧ Complex.IsSchwarzMap s_map ∧
        (2 * ((μ : ℂ) + 1) / (γ * ((ρ : ℂ) + 1))) * Complex.taylorCoeffZero f 2 =
          (Real.goldenConj : ℂ) * Complex.taylorCoeffZero t_map 1 ∧
        (3 * ((μ : ℂ) + 1) * ((μ : ℂ) + 2) / (γ * ((ρ : ℂ) + 1) * ((ρ : ℂ) + 2))) *
            Complex.taylorCoeffZero f 3 =
          (Real.goldenConj : ℂ) * Complex.taylorCoeffZero t_map 2 +
            3 * (Real.goldenConj : ℂ) ^ 2 * Complex.taylorCoeffZero t_map 1 ^ 2 ∧
        -(2 * ((μ : ℂ) + 1) / (γ * ((ρ : ℂ) + 1))) * Complex.taylorCoeffZero f 2 =
          (Real.goldenConj : ℂ) * Complex.taylorCoeffZero s_map 1 ∧
        (3 * ((μ : ℂ) + 1) * ((μ : ℂ) + 2) / (γ * ((ρ : ℂ) + 1) * ((ρ : ℂ) + 2))) *
            (2 * Complex.taylorCoeffZero f 2 ^ 2 - Complex.taylorCoeffZero f 3) =
          (Real.goldenConj : ℂ) * Complex.taylorCoeffZero s_map 2 +
            3 * (Real.goldenConj : ℂ) ^ 2 * Complex.taylorCoeffZero s_map 1 ^ 2 ∧
        Complex.taylorCoeffZero t_map 1 = -Complex.taylorCoeffZero s_map 1 ∧
        (6 * ((μ : ℂ) + 1) * ((μ : ℂ) + 2) / (γ * ((ρ : ℂ) + 1) * ((ρ : ℂ) + 2))) *
            Complex.taylorCoeffZero f 2 ^ 2 =
          (Real.goldenConj : ℂ) *
              (Complex.taylorCoeffZero t_map 2 + Complex.taylorCoeffZero s_map 2) +
            2 * (3 * (Real.goldenConj : ℂ) ^ 2) * Complex.taylorCoeffZero t_map 1 ^ 2 ∧
        ((6 * ((μ : ℂ) + 1) * ((μ : ℂ) + 2) / (γ * ((ρ : ℂ) + 1) * ((ρ : ℂ) + 2))) *
              (Real.goldenConj : ℂ) ^ 2 -
            (8 * ((μ : ℂ) + 1) ^ 2 / (γ ^ 2 * ((ρ : ℂ) + 1) ^ 2)) *
              (3 * (Real.goldenConj : ℂ) ^ 2)) *
            Complex.taylorCoeffZero f 2 ^ 2 =
          (Real.goldenConj : ℂ) ^ 3 *
            (Complex.taylorCoeffZero t_map 2 + Complex.taylorCoeffZero s_map 2) ∧
        (6 * ((μ : ℂ) + 1) * ((μ : ℂ) + 2) / (γ * ((ρ : ℂ) + 1) * ((ρ : ℂ) + 2))) *
            Complex.taylorCoeffZero f 3 =
          (6 * ((μ : ℂ) + 1) * ((μ : ℂ) + 2) / (γ * ((ρ : ℂ) + 1) * ((ρ : ℂ) + 2))) *
              Complex.taylorCoeffZero f 2 ^ 2 +
            (Real.goldenConj : ℂ) *
              (Complex.taylorCoeffZero t_map 2 - Complex.taylorCoeffZero s_map 2) ∧
        (let w : ℂ := γ * ((((ρ + 1) * (μ + 2)) / ((μ + 1) * (ρ + 2)) : ℝ) : ℂ)
        let r₃₂ : ℝ := ((μ + 3) * (ρ + 2)) / ((ρ + 3) * (μ + 2))
        let q : ℝ := (5 / 4) * ((μ + 4) * (ρ + 2)) / ((ρ + 4) * (μ + 2))
        let p : ℝ :=
          (5 / 3) * ((μ + 3) * (μ + 4) * (ρ + 2) ^ 2) / ((μ + 2) ^ 2 * (ρ + 3) * (ρ + 4))
        let τ : ℂ := (Real.goldenConj : ℂ)
        let t₁ := Complex.taylorCoeffZero t_map 1
        let Y := (Complex.taylorCoeffZero t_map 2 - Complex.taylorCoeffZero s_map 2) / 2
        let Z₃d := Complex.taylorCoeffZero t_map 3 - Complex.taylorCoeffZero s_map 3
        Complex.taylorCoeffZero t_map 3 + Complex.taylorCoeffZero s_map 3 =
          (((10 / 3 * r₃₂ : ℝ) : ℂ) * w - 12) * τ * t₁ * Y ∧
        Complex.taylorCoeffZero t_map 4 + Complex.taylorCoeffZero s_map 4 =
          (((p : ℝ) : ℂ) * w - 6) * τ * Y ^ 2 +
            (((3 / 2 * q : ℝ) : ℂ) * w - 6) * τ * t₁ * Z₃d +
            (-((3 / 4 * p : ℝ) : ℂ) * w ^ 3 + ((27 / 2 * q - 27 / 8 : ℝ) : ℂ) * w ^ 2 +
              ((9 - 42 * q : ℝ) : ℂ) * w + 4) * τ ^ 3 * t₁ ^ 4) := by
  have hμ0 := hf.mu_pos
  have hμ1 := hf.mu_le_one
  have hρ0 := hf.rho_pos
  have hγ := hf.gamma_ne_zero
  have hf_bi := hf.isBiUnivalent
  have hg_bi := hf_bi.isBiUnivalent_biUnivalentInv
  obtain ⟨t_map, ht_sch, ht_eq⟩ := Complex.isSubordinate_iff.mp hf.subord_left
  obtain ⟨s_map, hs_sch, hs_eq⟩ := Complex.isSubordinate_iff.mp hf.subord_right
  obtain ⟨h20, h21, hf4, hf5⟩ := tremblaySubord_coeff_eq hμ0 hμ1 hρ0 γ
    hf_bi.isNormalizedAnalytic.differentiableOn ht_sch ht_eq
  obtain ⟨h22_raw, h23_raw, hg4_raw, hg5_raw⟩ := tremblaySubord_coeff_eq hμ0 hμ1 hρ0 γ
    hg_bi.isNormalizedAnalytic.differentiableOn hs_sch hs_eq
  rw [hf_bi.taylorCoeffZero_biUnivalentInv_two] at h22_raw
  rw [hf_bi.taylorCoeffZero_biUnivalentInv_three] at h23_raw
  rw [hf_bi.taylorCoeffZero_biUnivalentInv_four] at hg4_raw
  rw [hf_bi.taylorCoeffZero_biUnivalentInv_five] at hg5_raw
  have h22 : -(2 * ((μ : ℂ) + 1) / (γ * ((ρ : ℂ) + 1))) * Complex.taylorCoeffZero f 2 =
      (Real.goldenConj : ℂ) * Complex.taylorCoeffZero s_map 1 := by
    linear_combination h22_raw
  have hτ_ne : (Real.goldenConj : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.goldenConj_ne_zero
  have h24 : Complex.taylorCoeffZero t_map 1 = -Complex.taylorCoeffZero s_map 1 := by
    have hsum : (Real.goldenConj : ℂ) *
        (Complex.taylorCoeffZero t_map 1 + Complex.taylorCoeffZero s_map 1) = 0 := by
      linear_combination -h20 - h22
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hsum).resolve_left hτ_ne)
  have hs1 : Complex.taylorCoeffZero s_map 1 = -Complex.taylorCoeffZero t_map 1 := by
    linear_combination h24
  have hs1_sq : Complex.taylorCoeffZero s_map 1 ^ 2 = Complex.taylorCoeffZero t_map 1 ^ 2 := by
    rw [hs1, neg_sq]
  have h25 :
      (6 * ((μ : ℂ) + 1) * ((μ : ℂ) + 2) / (γ * ((ρ : ℂ) + 1) * ((ρ : ℂ) + 2))) *
          Complex.taylorCoeffZero f 2 ^ 2 =
        (Real.goldenConj : ℂ) *
            (Complex.taylorCoeffZero t_map 2 + Complex.taylorCoeffZero s_map 2) +
          2 * (3 * (Real.goldenConj : ℂ) ^ 2) * Complex.taylorCoeffZero t_map 1 ^ 2 := by
    have h23_t := h23_raw
    rw [hs1_sq] at h23_t
    linear_combination h21 + h23_t
  have hμ1C : ((μ : ℂ) + 1) ≠ 0 := by exact_mod_cast (by linarith : (0 : ℝ) < μ + 1).ne'
  have hμ2C : ((μ : ℂ) + 2) ≠ 0 := by exact_mod_cast (by linarith : (0 : ℝ) < μ + 2).ne'
  have hρ1C : ((ρ : ℂ) + 1) ≠ 0 := by exact_mod_cast (by linarith : (0 : ℝ) < ρ + 1).ne'
  have hρ2C : ((ρ : ℂ) + 2) ≠ 0 := by exact_mod_cast (by linarith : (0 : ℝ) < ρ + 2).ne'
  have hρ3C : ((ρ : ℂ) + 3) ≠ 0 := by exact_mod_cast (by linarith : (0 : ℝ) < ρ + 3).ne'
  have hρ4C : ((ρ : ℂ) + 4) ≠ 0 := by exact_mod_cast (by linarith : (0 : ℝ) < ρ + 4).ne'
  have h26 :
      ((6 * ((μ : ℂ) + 1) * ((μ : ℂ) + 2) / (γ * ((ρ : ℂ) + 1) * ((ρ : ℂ) + 2))) *
            (Real.goldenConj : ℂ) ^ 2 -
          (8 * ((μ : ℂ) + 1) ^ 2 / (γ ^ 2 * ((ρ : ℂ) + 1) ^ 2)) *
            (3 * (Real.goldenConj : ℂ) ^ 2)) *
          Complex.taylorCoeffZero f 2 ^ 2 =
        (Real.goldenConj : ℂ) ^ 3 *
          (Complex.taylorCoeffZero t_map 2 + Complex.taylorCoeffZero s_map 2) := by
    have ht1_sq : (Real.goldenConj : ℂ) ^ 2 * Complex.taylorCoeffZero t_map 1 ^ 2 =
        (4 * ((μ : ℂ) + 1) ^ 2 / (γ ^ 2 * ((ρ : ℂ) + 1) ^ 2)) *
          Complex.taylorCoeffZero f 2 ^ 2 := by
      have hsq := congrArg (fun z : ℂ ↦ z ^ 2) h20
      calc
        (Real.goldenConj : ℂ) ^ 2 * Complex.taylorCoeffZero t_map 1 ^ 2
            = ((Real.goldenConj : ℂ) * Complex.taylorCoeffZero t_map 1) ^ 2 := by ring
        _ = ((2 * ((μ : ℂ) + 1) / (γ * ((ρ : ℂ) + 1))) *
              Complex.taylorCoeffZero f 2) ^ 2 := hsq.symm
        _ = (4 * ((μ : ℂ) + 1) ^ 2 / (γ ^ 2 * ((ρ : ℂ) + 1) ^ 2)) *
              Complex.taylorCoeffZero f 2 ^ 2 := by
            field_simp [hγ, hμ1C, hρ1C]; ring
    calc
      ((6 * ((μ : ℂ) + 1) * ((μ : ℂ) + 2) / (γ * ((ρ : ℂ) + 1) * ((ρ : ℂ) + 2))) *
            (Real.goldenConj : ℂ) ^ 2 -
          (8 * ((μ : ℂ) + 1) ^ 2 / (γ ^ 2 * ((ρ : ℂ) + 1) ^ 2)) *
            (3 * (Real.goldenConj : ℂ) ^ 2)) *
          Complex.taylorCoeffZero f 2 ^ 2
          = (Real.goldenConj : ℂ) ^ 2 *
              ((6 * ((μ : ℂ) + 1) * ((μ : ℂ) + 2) / (γ * ((ρ : ℂ) + 1) * ((ρ : ℂ) + 2))) *
                Complex.taylorCoeffZero f 2 ^ 2) -
            6 * (Real.goldenConj : ℂ) ^ 2 *
              ((4 * ((μ : ℂ) + 1) ^ 2 / (γ ^ 2 * ((ρ : ℂ) + 1) ^ 2)) *
                Complex.taylorCoeffZero f 2 ^ 2) := by ring
      _ = (Real.goldenConj : ℂ) ^ 2 *
              ((Real.goldenConj : ℂ) *
                  (Complex.taylorCoeffZero t_map 2 + Complex.taylorCoeffZero s_map 2) +
                2 * (3 * (Real.goldenConj : ℂ) ^ 2) * Complex.taylorCoeffZero t_map 1 ^ 2) -
            6 * (Real.goldenConj : ℂ) ^ 2 *
              ((Real.goldenConj : ℂ) ^ 2 * Complex.taylorCoeffZero t_map 1 ^ 2) := by
          rw [h25, ← ht1_sq]
      _ = (Real.goldenConj : ℂ) ^ 3 *
            (Complex.taylorCoeffZero t_map 2 + Complex.taylorCoeffZero s_map 2) := by ring
  have h29 :
      (6 * ((μ : ℂ) + 1) * ((μ : ℂ) + 2) / (γ * ((ρ : ℂ) + 1) * ((ρ : ℂ) + 2))) *
          Complex.taylorCoeffZero f 3 =
        (6 * ((μ : ℂ) + 1) * ((μ : ℂ) + 2) / (γ * ((ρ : ℂ) + 1) * ((ρ : ℂ) + 2))) *
            Complex.taylorCoeffZero f 2 ^ 2 +
          (Real.goldenConj : ℂ) *
            (Complex.taylorCoeffZero t_map 2 - Complex.taylorCoeffZero s_map 2) := by
    have h23_t := h23_raw
    rw [hs1_sq] at h23_t
    linear_combination h21 - h23_t
  refine ⟨t_map, s_map, ht_sch, hs_sch, h20, h21, h22, h23_raw, h24, h25, h26, h29, ?_⟩
  set w : ℂ := γ * ((((ρ + 1) * (μ + 2)) / ((μ + 1) * (ρ + 2)) : ℝ) : ℂ)
  set r₃₂ : ℝ := ((μ + 3) * (ρ + 2)) / ((ρ + 3) * (μ + 2))
  set q : ℝ := (5 / 4) * ((μ + 4) * (ρ + 2)) / ((ρ + 4) * (μ + 2))
  set p : ℝ :=
    (5 / 3) * ((μ + 3) * (μ + 4) * (ρ + 2) ^ 2) / ((μ + 2) ^ 2 * (ρ + 3) * (ρ + 4))
  set τ : ℂ := (Real.goldenConj : ℂ)
  set t₁ := Complex.taylorCoeffZero t_map 1
  set t₂ := Complex.taylorCoeffZero t_map 2
  set s₂ := Complex.taylorCoeffZero s_map 2
  set t₃ := Complex.taylorCoeffZero t_map 3
  set s₃ := Complex.taylorCoeffZero s_map 3
  set t₄ := Complex.taylorCoeffZero t_map 4
  set s₄ := Complex.taylorCoeffZero s_map 4
  set Y := (t₂ - s₂) / 2
  set Z₃d := t₃ - s₃
  set a₂ := Complex.taylorCoeffZero f 2
  set a₃ := Complex.taylorCoeffZero f 3
  set a₄ := Complex.taylorCoeffZero f 4
  set a₅ := Complex.taylorCoeffZero f 5
  set k₂ : ℂ := 2 * ((μ : ℂ) + 1) / (γ * ((ρ : ℂ) + 1))
  set k₃ : ℂ := 3 * ((μ : ℂ) + 1) * ((μ : ℂ) + 2) / (γ * ((ρ : ℂ) + 1) * ((ρ : ℂ) + 2))
  set k₄ : ℂ := 4 * ((μ : ℂ) + 1) * ((μ : ℂ) + 2) * ((μ : ℂ) + 3) /
    (γ * ((ρ : ℂ) + 1) * ((ρ : ℂ) + 2) * ((ρ : ℂ) + 3))
  set k₅ : ℂ := 5 * ((μ : ℂ) + 1) * ((μ : ℂ) + 2) * ((μ : ℂ) + 3) * ((μ : ℂ) + 4) /
    (γ * ((ρ : ℂ) + 1) * ((ρ : ℂ) + 2) * ((ρ : ℂ) + 3) * ((ρ : ℂ) + 4))
  have hk3_k2 : k₃ = ((3 / 4 : ℂ) * w) * k₂ ^ 2 := by
    dsimp only [k₃, k₂, w]; push_cast; field_simp [hγ, hμ1C, hρ1C, hρ2C]; ring
  have hk4_k23 : k₄ = ((2 / 3 * (r₃₂ : ℂ)) * w) * (k₂ * k₃) := by
    dsimp only [k₄, k₃, k₂, r₃₂, w]
    push_cast
    field_simp [hγ, hμ1C, hμ2C, hρ1C, hρ2C, hρ3C]
    ring
  have hk4_k23_pow : k₄ = ((1 / 2 * (r₃₂ : ℂ)) * w ^ 2) * k₂ ^ 3 := by
    rw [hk4_k23, hk3_k2]; ring
  have hk5_k24 : k₅ = ((1 / 2 * (q : ℂ)) * w) * (k₂ * k₄) := by
    dsimp only [k₅, k₄, k₂, q, w]
    push_cast
    field_simp [hγ, hμ1C, hμ2C, hρ1C, hρ2C, hρ3C, hρ4C]
  have hk5_k32 : k₅ = ((1 / 3 * (p : ℂ)) * w) * k₃ ^ 2 := by
    dsimp only [k₅, k₃, p, w]
    push_cast
    field_simp [hγ, hμ1C, hμ2C, hρ1C, hρ2C, hρ3C, hρ4C]
  have hk5_k223 : k₅ = ((1 / 4 * (p : ℂ)) * w ^ 2) * (k₂ ^ 2 * k₃) := by
    rw [hk5_k32, sq k₃]
    nth_rw 1 [hk3_k2]
    ring
  have hk5_k24_pow : k₅ = ((3 / 16 * (p : ℂ)) * w ^ 3) * k₂ ^ 4 := by
    rw [hk5_k32, hk3_k2]; ring
  have hp_rel : (r₃₂ : ℂ) * (q : ℂ) = (3 / 4 : ℂ) * (p : ℂ) := by
    dsimp only [r₃₂, q, p]
    push_cast
    field_simp [hμ2C, hρ2C, hρ3C, hρ4C]
  have ht2ps2 : t₂ + s₂ = ((3 * w - 12) / 2) * τ * t₁ ^ 2 := by
    have hdiv : τ ^ 3 * (t₂ + s₂) = τ ^ 3 * (((3 * w - 12) / 2) * τ * t₁ ^ 2) := by
      have ha2 : a₂ = (γ * ((ρ : ℂ) + 1) / (2 * ((μ : ℂ) + 1))) * τ * t₁ := by
        have h := congrArg (fun z : ℂ ↦ (γ * ((ρ : ℂ) + 1) / (2 * ((μ : ℂ) + 1))) * z) h20
        dsimp only [k₂] at h
        have hid : (γ * ((ρ : ℂ) + 1) / (2 * ((μ : ℂ) + 1))) *
            (2 * ((μ : ℂ) + 1) / (γ * ((ρ : ℂ) + 1)) * a₂) = a₂ := by
          field_simp [hγ, hμ1C, hρ1C]
        calc
          a₂ = (γ * ((ρ : ℂ) + 1) / (2 * ((μ : ℂ) + 1))) *
              (2 * ((μ : ℂ) + 1) / (γ * ((ρ : ℂ) + 1)) * a₂) := hid.symm
          _ = (γ * ((ρ : ℂ) + 1) / (2 * ((μ : ℂ) + 1))) * (τ * t₁) := h
          _ = (γ * ((ρ : ℂ) + 1) / (2 * ((μ : ℂ) + 1))) * τ * t₁ := by ring
      rw [← h26, ha2]
      dsimp only [w]
      push_cast
      field_simp [hγ, hμ1C, hρ1C, hρ2C]
      ring
    exact mul_left_cancel₀ (pow_ne_zero 3 hτ_ne) hdiv
  have ht2_eq : t₂ = ((3 * w - 12) / 4) * τ * t₁ ^ 2 + Y := by
    dsimp only [Y]; linear_combination ht2ps2 / 2
  have hs2_eq : s₂ = ((3 * w - 12) / 4) * τ * t₁ ^ 2 - Y := by
    dsimp only [Y]; linear_combination ht2ps2 / 2
  have hk2_a2 : k₂ * a₂ = τ * t₁ := h20
  have hk3_a3 : k₃ * a₃ = τ * Y + (3 / 4 : ℂ) * w * τ ^ 2 * t₁ ^ 2 := by
    rw [h21, ht2_eq]; ring
  have ht3_sum : t₃ + s₃ = (((10 / 3 * r₃₂ : ℝ) : ℂ) * w - 12) * τ * t₁ * Y := by
    have hsum4_left : k₄ * (a₄ + -(5 * a₂ ^ 3 - 5 * a₂ * a₃ + a₄)) =
        5 * ((2 / 3 * (r₃₂ : ℂ)) * w) * (k₂ * a₂) * (k₃ * a₃) -
          5 * ((1 / 2 * (r₃₂ : ℂ)) * w ^ 2) * (k₂ * a₂) ^ 3 := by
      have h1 : k₄ * (a₂ * a₃) = ((2 / 3 * (r₃₂ : ℂ)) * w) * (k₂ * a₂) * (k₃ * a₃) := by
        rw [hk4_k23]; ring
      have h2 : k₄ * a₂ ^ 3 = ((1 / 2 * (r₃₂ : ℂ)) * w ^ 2) * (k₂ * a₂) ^ 3 := by
        rw [hk4_k23_pow]; ring
      linear_combination 5 * h1 - 5 * h2
    have hsum4_right : k₄ * a₄ + k₄ * -(5 * a₂ ^ 3 - 5 * a₂ * a₃ + a₄) =
        τ * (t₃ + s₃) + 12 * τ ^ 2 * t₁ * Y := by
      rw [hf4, hg4_raw, hs1, ht2_eq, hs2_eq]
      ring
    have hτ_eq : τ * (t₃ + s₃) = τ * ((((10 / 3 * r₃₂ : ℝ) : ℂ) * w - 12) * τ * t₁ * Y) := by
      have hr : k₄ * (a₄ + -(5 * a₂ ^ 3 - 5 * a₂ * a₃ + a₄)) =
          k₄ * a₄ + k₄ * -(5 * a₂ ^ 3 - 5 * a₂ * a₃ + a₄) := by ring
      rw [hsum4_left, hk2_a2, hk3_a3] at hr
      rw [← hr] at hsum4_right
      push_cast
      linear_combination -hsum4_right
    exact mul_left_cancel₀ hτ_ne hτ_eq
  refine ⟨ht3_sum, ?_⟩
  have ht3_eq : t₃ = (((5 / 3 * (r₃₂ : ℂ)) * w - 6) * τ * t₁ * Y) + Z₃d / 2 := by
    dsimp only [Z₃d]
    have h := ht3_sum
    push_cast at h
    linear_combination h / 2
  have hk4_a4 : k₄ * a₄ =
      τ * Z₃d / 2 + (5 / 3 * (r₃₂ : ℂ) * w) * τ ^ 2 * t₁ * Y +
        ((9 / 2 : ℂ) * w - 14) * τ ^ 3 * t₁ ^ 3 := by
    change k₄ * a₄ = _ at hf4
    rw [hf4, ht3_eq, ht2_eq]; ring
  have hsum5_left : k₅ * (a₅ + (14 * a₂ ^ 4 - 21 * a₂ ^ 2 * a₃ + 3 * a₃ ^ 2 + 6 * a₂ * a₄ - a₅)) =
      14 * ((3 / 16 * (p : ℂ)) * w ^ 3) * (k₂ * a₂) ^ 4 -
        21 * ((1 / 4 * (p : ℂ)) * w ^ 2) * (k₂ * a₂) ^ 2 * (k₃ * a₃) +
        3 * ((1 / 3 * (p : ℂ)) * w) * (k₃ * a₃) ^ 2 +
        6 * ((1 / 2 * (q : ℂ)) * w) * (k₂ * a₂) * (k₄ * a₄) := by
    have h1 : k₅ * a₂ ^ 4 = ((3 / 16 * (p : ℂ)) * w ^ 3) * (k₂ * a₂) ^ 4 := by
      rw [hk5_k24_pow]; ring
    have h2 : k₅ * (a₂ ^ 2 * a₃) = ((1 / 4 * (p : ℂ)) * w ^ 2) * (k₂ * a₂) ^ 2 * (k₃ * a₃) := by
      rw [hk5_k223]; ring
    have h3 : k₅ * a₃ ^ 2 = ((1 / 3 * (p : ℂ)) * w) * (k₃ * a₃) ^ 2 := by
      rw [hk5_k32]; ring
    have h4 : k₅ * (a₂ * a₄) = ((1 / 2 * (q : ℂ)) * w) * (k₂ * a₂) * (k₄ * a₄) := by
      rw [hk5_k24]; ring
    linear_combination 14 * h1 - 21 * h2 + 3 * h3 + 6 * h4
  have hsum5_right :
      k₅ * a₅ + k₅ * (14 * a₂ ^ 4 - 21 * a₂ ^ 2 * a₃ + 3 * a₃ ^ 2 + 6 * a₂ * a₄ - a₅) =
        τ * (t₄ + s₄) +
          3 * τ ^ 2 * (t₂ ^ 2 + s₂ ^ 2 + 2 * t₁ * Z₃d) +
          12 * τ ^ 3 * t₁ ^ 2 * (t₂ + s₂) + 14 * τ ^ 4 * t₁ ^ 4 := by
    rw [hf5, hg5_raw, hs1]
    dsimp only [Z₃d]
    ring
  have hτ_eq5 : τ * (t₄ + s₄) = τ * ((((p : ℝ) : ℂ) * w - 6) * τ * Y ^ 2 +
      (((3 / 2 * q : ℝ) : ℂ) * w - 6) * τ * t₁ * Z₃d +
      (-((3 / 4 * p : ℝ) : ℂ) * w ^ 3 + ((27 / 2 * q - 27 / 8 : ℝ) : ℂ) * w ^ 2 +
        ((9 - 42 * q : ℝ) : ℂ) * w + 4) * τ ^ 3 * t₁ ^ 4) := by
    have hsub := hsum5_left.symm.trans (by ring : k₅ * (a₅ + (14 * a₂ ^ 4 - 21 * a₂ ^ 2 * a₃ +
      3 * a₃ ^ 2 + 6 * a₂ * a₄ - a₅)) = k₅ * a₅ + k₅ * (14 * a₂ ^ 4 - 21 * a₂ ^ 2 * a₃ +
      3 * a₃ ^ 2 + 6 * a₂ * a₄ - a₅))
    rw [hsum5_right, hk2_a2, hk3_a3, hk4_a4, ht2ps2, ht2_eq, hs2_eq] at hsub
    push_cast
    linear_combination -hsub + 5 * w ^ 2 * τ ^ 3 * t₁ ^ 2 * Y * hp_rel
  exact mul_left_cancel₀ hτ_ne hτ_eq5

/-- Equations `(10)`–`(16)` and `(18)` (–, ,
`main.tex:618-650, 699-701`) for `f ∈ InTremblayFibClass μ ρ γ`. -/
theorem tremblayFibClass_coeff_equations_two_three {μ ρ : ℝ} {γ : ℂ} {f : ℂ → ℂ}
    (hf : InTremblayFibClass μ ρ γ f) :
    ∃ t_map s_map : ℂ → ℂ,
      Complex.IsSchwarzMap t_map ∧ Complex.IsSchwarzMap s_map ∧
        (2 * ((μ : ℂ) + 1) / (γ * ((ρ : ℂ) + 1))) * Complex.taylorCoeffZero f 2 =
          (Real.goldenConj : ℂ) * Complex.taylorCoeffZero t_map 1 ∧
        (3 * ((μ : ℂ) + 1) * ((μ : ℂ) + 2) / (γ * ((ρ : ℂ) + 1) * ((ρ : ℂ) + 2))) *
            Complex.taylorCoeffZero f 3 =
          (Real.goldenConj : ℂ) * Complex.taylorCoeffZero t_map 2 +
            3 * (Real.goldenConj : ℂ) ^ 2 * Complex.taylorCoeffZero t_map 1 ^ 2 ∧
        -(2 * ((μ : ℂ) + 1) / (γ * ((ρ : ℂ) + 1))) * Complex.taylorCoeffZero f 2 =
          (Real.goldenConj : ℂ) * Complex.taylorCoeffZero s_map 1 ∧
        (3 * ((μ : ℂ) + 1) * ((μ : ℂ) + 2) / (γ * ((ρ : ℂ) + 1) * ((ρ : ℂ) + 2))) *
            (2 * Complex.taylorCoeffZero f 2 ^ 2 - Complex.taylorCoeffZero f 3) =
          (Real.goldenConj : ℂ) * Complex.taylorCoeffZero s_map 2 +
            3 * (Real.goldenConj : ℂ) ^ 2 * Complex.taylorCoeffZero s_map 1 ^ 2 ∧
        Complex.taylorCoeffZero t_map 1 = -Complex.taylorCoeffZero s_map 1 ∧
        (6 * ((μ : ℂ) + 1) * ((μ : ℂ) + 2) / (γ * ((ρ : ℂ) + 1) * ((ρ : ℂ) + 2))) *
            Complex.taylorCoeffZero f 2 ^ 2 =
          (Real.goldenConj : ℂ) *
              (Complex.taylorCoeffZero t_map 2 + Complex.taylorCoeffZero s_map 2) +
            2 * (3 * (Real.goldenConj : ℂ) ^ 2) * Complex.taylorCoeffZero t_map 1 ^ 2 ∧
        ((6 * ((μ : ℂ) + 1) * ((μ : ℂ) + 2) / (γ * ((ρ : ℂ) + 1) * ((ρ : ℂ) + 2))) *
              (Real.goldenConj : ℂ) ^ 2 -
            (8 * ((μ : ℂ) + 1) ^ 2 / (γ ^ 2 * ((ρ : ℂ) + 1) ^ 2)) *
              (3 * (Real.goldenConj : ℂ) ^ 2)) *
            Complex.taylorCoeffZero f 2 ^ 2 =
          (Real.goldenConj : ℂ) ^ 3 *
            (Complex.taylorCoeffZero t_map 2 + Complex.taylorCoeffZero s_map 2) ∧
        (6 * ((μ : ℂ) + 1) * ((μ : ℂ) + 2) / (γ * ((ρ : ℂ) + 1) * ((ρ : ℂ) + 2))) *
            Complex.taylorCoeffZero f 3 =
          (6 * ((μ : ℂ) + 1) * ((μ : ℂ) + 2) / (γ * ((ρ : ℂ) + 1) * ((ρ : ℂ) + 2))) *
              Complex.taylorCoeffZero f 2 ^ 2 +
            (Real.goldenConj : ℂ) *
              (Complex.taylorCoeffZero t_map 2 - Complex.taylorCoeffZero s_map 2) := by
  obtain ⟨t_map, s_map, ht_sch, hs_sch, h20, h21, h22, h23, h24, h25, h26, h29, _⟩ :=
    tremblayFibClass_coeff_equations_all hf
  exact ⟨t_map, s_map, ht_sch, hs_sch, h20, h21, h22, h23, h24, h25, h26, h29⟩

private lemma norm_taylorCoeffZero_two_bound_sq {μ ρ : ℝ} {γ : ℂ} {f : ℂ → ℂ}
    (hf : InTremblayFibClass μ ρ γ f)
    {t_map s_map : ℂ → ℂ} (ht_sch : Complex.IsSchwarzMap t_map)
    (hs_sch : Complex.IsSchwarzMap s_map)
    (h20 : (2 * ((μ : ℂ) + 1) / (γ * ((ρ : ℂ) + 1))) * Complex.taylorCoeffZero f 2 =
      (Real.goldenConj : ℂ) * Complex.taylorCoeffZero t_map 1)
    (h24 : Complex.taylorCoeffZero t_map 1 = -Complex.taylorCoeffZero s_map 1)
    (h26 :
      ((6 * ((μ : ℂ) + 1) * ((μ : ℂ) + 2) / (γ * ((ρ : ℂ) + 1) * ((ρ : ℂ) + 2))) *
            (Real.goldenConj : ℂ) ^ 2 -
          (8 * ((μ : ℂ) + 1) ^ 2 / (γ ^ 2 * ((ρ : ℂ) + 1) ^ 2)) *
            (3 * (Real.goldenConj : ℂ) ^ 2)) *
          Complex.taylorCoeffZero f 2 ^ 2 =
        (Real.goldenConj : ℂ) ^ 3 *
          (Complex.taylorCoeffZero t_map 2 + Complex.taylorCoeffZero s_map 2)) :
    let w : ℂ := γ * ((((ρ + 1) * (μ + 2)) / ((μ + 1) * (ρ + 2)) : ℝ) : ℂ)
    let τ_abs : ℝ := |Real.goldenConj|
    ‖Complex.taylorCoeffZero t_map 1‖ ^ 2 * (‖(3 : ℂ) * w - 12‖ * τ_abs + 4) ≤ 4 ∧
      ‖Complex.taylorCoeffZero f 2‖ ≤
        (‖γ‖ * τ_abs) / Real.sqrt
          (‖3 * γ * ((μ : ℂ) + 1) * ((μ : ℂ) + 2) / (((ρ : ℂ) + 1) * ((ρ : ℂ) + 2)) -
              12 * ((μ : ℂ) + 1) ^ 2 / ((ρ : ℂ) + 1) ^ 2‖ * τ_abs +
            4 * (μ + 1) ^ 2 / (ρ + 1) ^ 2) := by
  have hμ0 := hf.mu_pos
  have hρ0 := hf.rho_pos
  have hγ := hf.gamma_ne_zero
  have hμ1_pos : (0 : ℝ) < μ + 1 := by linarith
  have hρ1_pos : (0 : ℝ) < ρ + 1 := by linarith
  have hμ1C : ((μ : ℂ) + 1) ≠ 0 := by exact_mod_cast hμ1_pos.ne'
  have hρ1C : ((ρ : ℂ) + 1) ≠ 0 := by exact_mod_cast hρ1_pos.ne'
  have hρ2C : ((ρ : ℂ) + 2) ≠ 0 := by exact_mod_cast (by linarith : (0 : ℝ) < ρ + 2).ne'
  have hτ_ne : (Real.goldenConj : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.goldenConj_ne_zero
  set w : ℂ := γ * ((((ρ + 1) * (μ + 2)) / ((μ + 1) * (ρ + 2)) : ℝ) : ℂ)
  set τ_abs : ℝ := |Real.goldenConj|
  set t₁ := Complex.taylorCoeffZero t_map 1
  set t₂ := Complex.taylorCoeffZero t_map 2
  set s₂ := Complex.taylorCoeffZero s_map 2
  have ha2_eq : Complex.taylorCoeffZero f 2 =
      (γ * ((ρ : ℂ) + 1) / (2 * ((μ : ℂ) + 1))) * (Real.goldenConj : ℂ) * t₁ := by
    have h := congrArg (fun z : ℂ ↦ (γ * ((ρ : ℂ) + 1) / (2 * ((μ : ℂ) + 1))) * z) h20
    calc
      Complex.taylorCoeffZero f 2
          = (γ * ((ρ : ℂ) + 1) / (2 * ((μ : ℂ) + 1))) *
              ((2 * ((μ : ℂ) + 1) / (γ * ((ρ : ℂ) + 1))) * Complex.taylorCoeffZero f 2) := by
            field_simp [hγ, hμ1C, hρ1C]
      _ = (γ * ((ρ : ℂ) + 1) / (2 * ((μ : ℂ) + 1))) * ((Real.goldenConj : ℂ) * t₁) := h
      _ = (γ * ((ρ : ℂ) + 1) / (2 * ((μ : ℂ) + 1))) * (Real.goldenConj : ℂ) * t₁ := by ring
  have ht2ps2 : t₂ + s₂ = ((3 * w - 12) / 2) * (Real.goldenConj : ℂ) * t₁ ^ 2 := by
    have hdiv : (Real.goldenConj : ℂ) ^ 3 * (t₂ + s₂) =
        (Real.goldenConj : ℂ) ^ 3 * (((3 * w - 12) / 2) * (Real.goldenConj : ℂ) * t₁ ^ 2) := by
      rw [← h26, ha2_eq]
      dsimp only [w]
      push_cast
      field_simp [hγ, hμ1C, hρ1C, hρ2C]
      ring
    exact mul_left_cancel₀ (pow_ne_zero 3 hτ_ne) hdiv
  have hsum_norm : ‖t₂ + s₂‖ ≤ 2 * (1 - ‖t₁‖ ^ 2) := by
    have ht2 := schwarz_coeff_two_norm_le ht_sch
    have hs2 := schwarz_coeff_two_norm_le hs_sch
    have hs1_norm : ‖Complex.taylorCoeffZero s_map 1‖ = ‖t₁‖ := by
      dsimp only [t₁]
      rw [← norm_neg, ← h24]
    rw [hs1_norm] at hs2
    calc
      ‖t₂ + s₂‖ ≤ ‖t₂‖ + ‖s₂‖ := norm_add_le _ _
      _ ≤ (1 - ‖t₁‖ ^ 2) + (1 - ‖t₁‖ ^ 2) := add_le_add ht2 hs2
      _ = 2 * (1 - ‖t₁‖ ^ 2) := by ring
  have hnorm_lhs : ‖t₂ + s₂‖ = (‖(3 : ℂ) * w - 12‖ / 2) * τ_abs * ‖t₁‖ ^ 2 := by
    rw [ht2ps2, norm_mul, norm_mul, norm_div, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, norm_pow]
  have hx_cap : ‖t₁‖ ^ 2 * (‖(3 : ℂ) * w - 12‖ * τ_abs + 4) ≤ 4 := by
    rw [hnorm_lhs] at hsum_norm
    linarith only [hsum_norm]
  refine ⟨hx_cap, ?_⟩
  set B : ℝ := (μ + 1) / (ρ + 1)
  have hB_pos : 0 < B := by positivity
  have hB_C : ((B : ℝ) : ℂ) = ((μ : ℂ) + 1) / ((ρ : ℂ) + 1) := by dsimp only [B]; push_cast; rfl
  set C : ℂ := 3 * γ * ((μ : ℂ) + 1) * ((μ : ℂ) + 2) / (((ρ : ℂ) + 1) * ((ρ : ℂ) + 2)) -
      12 * ((μ : ℂ) + 1) ^ 2 / ((ρ : ℂ) + 1) ^ 2
  have hC_eq : C = ((B ^ 2 : ℝ) : ℂ) * (3 * w - 12) := by
    dsimp only [C, w]
    push_cast
    rw [hB_C]
    field_simp [hμ1C, hρ1C, hρ2C]
  have hC_norm : ‖C‖ = B ^ 2 * ‖(3 : ℂ) * w - 12‖ := by
    rw [hC_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg B)]
  have ht1_norm : ‖t₁‖ = (2 * B / ‖γ‖) * (‖Complex.taylorCoeffZero f 2‖ / τ_abs) := by
    have h1 : t₁ = ((2 * B : ℝ) : ℂ) / (γ * (Real.goldenConj : ℂ)) *
        Complex.taylorCoeffZero f 2 := by
      rw [show ((2 * B : ℝ) : ℂ) = 2 * ((B : ℝ) : ℂ) by push_cast; rfl, hB_C, ha2_eq]
      field_simp [hγ, hτ_ne, hμ1C, hρ1C]
    rw [h1, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      norm_mul, Complex.norm_real, Real.norm_eq_abs]
    dsimp only [τ_abs]
    ring
  set D : ℝ := ‖C‖ * τ_abs + 4 * (μ + 1) ^ 2 / (ρ + 1) ^ 2
  have hD_eq : D = B ^ 2 * (‖(3 : ℂ) * w - 12‖ * τ_abs + 4) := by
    dsimp only [D]
    rw [hC_norm]
    dsimp only [B]
    field_simp [hρ1_pos.ne']
  have hD_pos : 0 < D := by
    dsimp only [D]
    have h1 : 0 ≤ ‖C‖ * τ_abs := mul_nonneg (norm_nonneg C) (abs_nonneg _)
    have h2 : 0 < 4 * (μ + 1) ^ 2 / (ρ + 1) ^ 2 := by positivity
    linarith
  have hγ_pos : 0 < ‖γ‖ := norm_pos_iff.mpr hγ
  have hτ_pos : 0 < τ_abs := abs_pos.mpr Real.goldenConj_ne_zero
  have ha2_sq_le : ‖Complex.taylorCoeffZero f 2‖ ^ 2 * D ≤ (‖γ‖ * τ_abs) ^ 2 := by
    have hmul : ‖t₁‖ ^ 2 * (‖(3 : ℂ) * w - 12‖ * τ_abs + 4) =
        4 / (‖γ‖ * τ_abs) ^ 2 * (‖Complex.taylorCoeffZero f 2‖ ^ 2 * D) := by
      rw [ht1_norm, hD_eq]
      field_simp [hγ_pos.ne', hτ_pos.ne', hB_pos.ne']
      ring
    rw [hmul] at hx_cap
    have hpos4 : (0 : ℝ) < 4 / (‖γ‖ * τ_abs) ^ 2 := by positivity
    have hdiv : ‖Complex.taylorCoeffZero f 2‖ ^ 2 * D ≤
        4 / (4 / (‖γ‖ * τ_abs) ^ 2) := (le_div_iff₀' hpos4).mpr hx_cap
    refine hdiv.trans_eq ?_
    field_simp [hγ_pos.ne', hτ_pos.ne']
  have ha2_sq_div : ‖Complex.taylorCoeffZero f 2‖ ^ 2 ≤ (‖γ‖ * τ_abs) ^ 2 / D :=
    (le_div_iff₀ hD_pos).mpr ha2_sq_le
  have h_eq_sqrt : (‖γ‖ * τ_abs) ^ 2 / D =
      ((‖γ‖ * τ_abs) / Real.sqrt D) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hD_pos.le]
  rw [h_eq_sqrt] at ha2_sq_div
  exact le_of_sq_le_sq ha2_sq_div (by positivity)

/-- **Theorem 10, first inequality** (`main.tex:581-598`): upper bound on `|a₂|` for
`f ∈ InTremblayFibClass μ ρ γ`. -/
theorem norm_taylorCoeffZero_two_le_of_inTremblayFibClass {μ ρ : ℝ} {γ : ℂ} {f : ℂ → ℂ}
    (hf : InTremblayFibClass μ ρ γ f) :
    ‖Complex.taylorCoeffZero f 2‖ ≤ min
      ((‖γ‖ * |Real.goldenConj|) / Real.sqrt
        (‖3 * γ * ((μ : ℂ) + 1) * ((μ : ℂ) + 2) / (((ρ : ℂ) + 1) * ((ρ : ℂ) + 2)) -
            12 * ((μ : ℂ) + 1) ^ 2 / ((ρ : ℂ) + 1) ^ 2‖ * |Real.goldenConj| +
          4 * (μ + 1) ^ 2 / (ρ + 1) ^ 2))
      (|Real.goldenConj| * Real.sqrt ((‖γ‖ * (ρ + 1) * (ρ + 2)) / ((μ + 1) * (μ + 2)))) := by
  obtain ⟨t_map, s_map, ht_sch, hs_sch, h20, _, _, _, h24, h25, h26, _, _⟩ :=
    tremblayFibClass_coeff_equations_all hf
  have h_first := (norm_taylorCoeffZero_two_bound_sq hf ht_sch hs_sch h20 h24 h26).2
  refine le_min h_first ?_
  have hμ0 := hf.mu_pos
  have hρ0 := hf.rho_pos
  have hγ := hf.gamma_ne_zero
  have hμ1_pos : (0 : ℝ) < μ + 1 := by linarith
  have hμ2_pos : (0 : ℝ) < μ + 2 := by linarith
  have hρ1_pos : (0 : ℝ) < ρ + 1 := by linarith
  have hρ2_pos : (0 : ℝ) < ρ + 2 := by linarith
  have hρ1C : ((ρ : ℂ) + 1) ≠ 0 := by exact_mod_cast hρ1_pos.ne'
  have hρ2C : ((ρ : ℂ) + 2) ≠ 0 := by exact_mod_cast hρ2_pos.ne'
  set A : ℝ := (6 * (μ + 1) * (μ + 2)) / ((ρ + 1) * (ρ + 2))
  have hA_pos : 0 < A := by positivity
  have hγ_pos : 0 < ‖γ‖ := norm_pos_iff.mpr hγ
  have hA_C : 6 * ((μ : ℂ) + 1) * ((μ : ℂ) + 2) / (γ * ((ρ : ℂ) + 1) * ((ρ : ℂ) + 2)) =
      ((A : ℝ) : ℂ) / γ := by
    dsimp only [A]; push_cast; field_simp [hγ, hρ1C, hρ2C]
  have h25_norm := congrArg norm h25
  rw [hA_C, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hA_pos.le, norm_pow]
    at h25_norm
  have ht2 := schwarz_coeff_two_norm_le ht_sch
  have hs2 := schwarz_coeff_two_norm_le hs_sch
  have hs1_norm : ‖Complex.taylorCoeffZero s_map 1‖ = ‖Complex.taylorCoeffZero t_map 1‖ := by
    rw [← norm_neg, ← h24]
  rw [hs1_norm] at hs2
  have hp2_gt : |fibGenCoeff 1| < |fibGenCoeff 2| := abs_fibGenCoeff_two_gt_one
  rw [fibGenCoeff_one, fibGenCoeff_two, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_pow] at hp2_gt
  have ht1_le : ‖Complex.taylorCoeffZero t_map 1‖ ^ 2 ≤ 1 := by
    have ht1 := ht_sch.norm_taylorCoeffZero_le_one 1
    nlinarith [norm_nonneg (Complex.taylorCoeffZero t_map 1)]
  have hrhs_le :
      ‖(Real.goldenConj : ℂ) *
          (Complex.taylorCoeffZero t_map 2 + Complex.taylorCoeffZero s_map 2) +
        2 * (3 * (Real.goldenConj : ℂ) ^ 2) * Complex.taylorCoeffZero t_map 1 ^ 2‖ ≤
        6 * |Real.goldenConj| ^ 2 := by
    have htri :
        ‖(Real.goldenConj : ℂ) *
            (Complex.taylorCoeffZero t_map 2 + Complex.taylorCoeffZero s_map 2) +
          2 * (3 * (Real.goldenConj : ℂ) ^ 2) * Complex.taylorCoeffZero t_map 1 ^ 2‖ ≤
          |Real.goldenConj| * (2 * (1 - ‖Complex.taylorCoeffZero t_map 1‖ ^ 2)) +
            2 * (3 * |Real.goldenConj| ^ 2) * ‖Complex.taylorCoeffZero t_map 1‖ ^ 2 := by
      calc
        ‖(Real.goldenConj : ℂ) *
              (Complex.taylorCoeffZero t_map 2 + Complex.taylorCoeffZero s_map 2) +
            2 * (3 * (Real.goldenConj : ℂ) ^ 2) * Complex.taylorCoeffZero t_map 1 ^ 2‖
            ≤ ‖(Real.goldenConj : ℂ) *
                  (Complex.taylorCoeffZero t_map 2 + Complex.taylorCoeffZero s_map 2)‖ +
                ‖2 * (3 * (Real.goldenConj : ℂ) ^ 2) *
                  Complex.taylorCoeffZero t_map 1 ^ 2‖ := norm_add_le _ _
        _ ≤ |Real.goldenConj| * (‖Complex.taylorCoeffZero t_map 2‖ +
                ‖Complex.taylorCoeffZero s_map 2‖) +
              2 * (3 * |Real.goldenConj| ^ 2) * ‖Complex.taylorCoeffZero t_map 1‖ ^ 2 := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_mul,
              Complex.norm_ofNat, norm_mul, Complex.norm_ofNat, norm_pow, Complex.norm_real,
              Real.norm_eq_abs, norm_pow]
            gcongr
            exact norm_add_le _ _
        _ ≤ |Real.goldenConj| * ((1 - ‖Complex.taylorCoeffZero t_map 1‖ ^ 2) +
                (1 - ‖Complex.taylorCoeffZero t_map 1‖ ^ 2)) +
              2 * (3 * |Real.goldenConj| ^ 2) * ‖Complex.taylorCoeffZero t_map 1‖ ^ 2 := by
            gcongr
        _ = _ := by ring
    have hmono : |Real.goldenConj| * (2 * (1 - ‖Complex.taylorCoeffZero t_map 1‖ ^ 2)) +
        2 * (3 * |Real.goldenConj| ^ 2) * ‖Complex.taylorCoeffZero t_map 1‖ ^ 2 ≤
        6 * |Real.goldenConj| ^ 2 := by
      nlinarith [ht1_le, hp2_gt]
    exact htri.trans hmono
  have ha2_sq_le : ‖Complex.taylorCoeffZero f 2‖ ^ 2 ≤
      (|Real.goldenConj| * Real.sqrt ((‖γ‖ * (ρ + 1) * (ρ + 2)) / ((μ + 1) * (μ + 2)))) ^ 2 := by
    have hmul : A / ‖γ‖ * ‖Complex.taylorCoeffZero f 2‖ ^ 2 ≤ 6 * |Real.goldenConj| ^ 2 := by
      rw [h25_norm]; exact hrhs_le
    have hdiv : ‖Complex.taylorCoeffZero f 2‖ ^ 2 ≤ (6 * |Real.goldenConj| ^ 2) / (A / ‖γ‖) :=
      (le_div_iff₀' (by positivity)).mpr hmul
    refine hdiv.trans_eq ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    dsimp only [A]
    field_simp [hμ1_pos.ne', hμ2_pos.ne', hρ1_pos.ne', hρ2_pos.ne', hγ_pos.ne']
  exact le_of_sq_le_sq ha2_sq_le (by positivity)

private lemma r32_bounds {μ ρ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    let r₃₂ : ℝ := ((μ + 3) * (ρ + 2)) / ((ρ + 3) * (μ + 2))
    (8 / 9 : ℝ) ≤ r₃₂ ∧ r₃₂ ≤ 9 / 8 := by
  dsimp only
  have hden : 0 < (ρ + 3) * (μ + 2) := by positivity
  constructor
  · rw [le_div_iff₀ hden]
    have h1 : 4 * (μ + 2) ≤ 3 * (μ + 3) := by linarith
    have h2 : 2 * (ρ + 3) ≤ 3 * (ρ + 2) := by linarith
    nlinarith
  · rw [div_le_iff₀ hden]
    have h1 : 2 * (μ + 3) ≤ 3 * (μ + 2) := by linarith
    have h2 : 4 * (ρ + 2) ≤ 3 * (ρ + 3) := by linarith
    nlinarith

private lemma q_bounds {μ ρ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    let q : ℝ := (5 / 4) * ((μ + 4) * (ρ + 2)) / ((ρ + 4) * (μ + 2))
    (25 / 24 : ℝ) ≤ q ∧ q ≤ 3 / 2 := by
  dsimp only
  have hden : 0 < (ρ + 4) * (μ + 2) := by positivity
  constructor
  · rw [le_div_iff₀ hden]
    have h1 : 5 * (μ + 2) ≤ 3 * (μ + 4) := by linarith
    have h2 : ρ + 4 ≤ 2 * (ρ + 2) := by linarith
    nlinarith
  · rw [div_le_iff₀ hden]
    have h1 : μ + 4 ≤ 2 * (μ + 2) := by linarith
    have h2 : 5 * (ρ + 2) ≤ 3 * (ρ + 4) := by linarith
    nlinarith

private lemma p_bounds {μ ρ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    let p : ℝ :=
      (5 / 3) * ((μ + 3) * (μ + 4) * (ρ + 2) ^ 2) / ((μ + 2) ^ 2 * (ρ + 3) * (ρ + 4))
    (100 / 81 : ℝ) ≤ p ∧ p ≤ 9 / 4 := by
  dsimp only
  obtain ⟨hr_lo, hr_hi⟩ := r32_bounds hμ0 hμ1 hρ0 hρ1
  obtain ⟨hq_lo, hq_hi⟩ := q_bounds hμ0 hμ1 hρ0 hρ1
  have h_eq : (5 / 3 : ℝ) * ((μ + 3) * (μ + 4) * (ρ + 2) ^ 2) /
      ((μ + 2) ^ 2 * (ρ + 3) * (ρ + 4)) =
      (4 / 3) * (((μ + 3) * (ρ + 2)) / ((ρ + 3) * (μ + 2))) *
        ((5 / 4) * ((μ + 4) * (ρ + 2)) / ((ρ + 4) * (μ + 2))) := by
    field_simp [(by positivity : μ + 2 ≠ 0), (by positivity : ρ + 3 ≠ 0),
      (by positivity : ρ + 4 ≠ 0)]
  rw [h_eq]
  constructor <;> nlinarith

private lemma complex_parallelogram_sq (a b : ℂ) :
    ‖a‖ ^ 2 + ‖b‖ ^ 2 = ‖a + b‖ ^ 2 / 2 + ‖a - b‖ ^ 2 / 2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im]
  ring

private lemma schwarz_parseval_four_le {ω : ℂ → ℂ} (hω : Complex.IsSchwarzMap ω) :
    ‖Complex.taylorCoeffZero ω 1‖ ^ 2 + ‖Complex.taylorCoeffZero ω 2‖ ^ 2 +
      ‖Complex.taylorCoeffZero ω 3‖ ^ 2 + ‖Complex.taylorCoeffZero ω 4‖ ^ 2 ≤ 1 := by
  have h := hω.sum_Ico_norm_taylorCoeffZero_sq_le_one 5
  have hs : ∑ k ∈ Finset.Ico 1 5, ‖Complex.taylorCoeffZero ω k‖ ^ 2 =
      ‖Complex.taylorCoeffZero ω 1‖ ^ 2 + ‖Complex.taylorCoeffZero ω 2‖ ^ 2 +
        ‖Complex.taylorCoeffZero ω 3‖ ^ 2 + ‖Complex.taylorCoeffZero ω 4‖ ^ 2 := by
    rw [show Finset.Ico 1 5 = ({1, 2, 3, 4} : Finset ℕ) by decide]
    simp [Finset.sum_insert, Finset.sum_singleton]
    ring
  linarith only [h, hs]

/-- **Theorem 10, second inequality** (`main.tex:581-612`): upper bound on `|a₃|` for
`f ∈ InTremblayFibClass μ ρ γ`. -/
theorem norm_taylorCoeffZero_three_le_of_inTremblayFibClass {μ ρ : ℝ} {γ : ℂ} {f : ℂ → ℂ}
    (hf : InTremblayFibClass μ ρ γ f) :
    ‖Complex.taylorCoeffZero f 3‖ ≤ min
      ((‖γ‖ * Real.goldenConj ^ 2 * (ρ + 1) * (ρ + 2)) / ((μ + 1) * (μ + 2)))
      ((|Real.goldenConj| /
          ((3 * (μ + 1) * (μ + 2)) / (‖γ‖ * (ρ + 1) * (ρ + 2)))) *
        (1 + (3 * (μ + 1) * (μ + 2) * ‖γ‖ * |Real.goldenConj| / ((ρ + 1) * (ρ + 2)) -
            4 * (μ + 1) ^ 2 / (ρ + 1) ^ 2) /
          (‖3 * γ * ((μ : ℂ) + 1) * ((μ : ℂ) + 2) / (((ρ : ℂ) + 1) * ((ρ : ℂ) + 2)) -
              12 * ((μ : ℂ) + 1) ^ 2 / ((ρ : ℂ) + 1) ^ 2‖ * |Real.goldenConj| +
            4 * (μ + 1) ^ 2 / (ρ + 1) ^ 2))) := by
  obtain ⟨t_map, s_map, ht_sch, hs_sch, h20, h21, _, _, h24, _, h26, h29, ht3s3, ht4s4⟩ :=
    tremblayFibClass_coeff_equations_all hf
  have hμ0 := hf.mu_pos
  have hμ1 := hf.mu_le_one
  have hρ0 := hf.rho_pos
  have hρ1 := hf.rho_le_one
  have hγ := hf.gamma_ne_zero
  have hγ_pos : 0 < ‖γ‖ := norm_pos_iff.mpr hγ
  have hμ1_pos : (0 : ℝ) < μ + 1 := by linarith
  have hμ2_pos : (0 : ℝ) < μ + 2 := by linarith
  have hρ1_pos : (0 : ℝ) < ρ + 1 := by linarith
  have hρ2_pos : (0 : ℝ) < ρ + 2 := by linarith
  have hμ1C : ((μ : ℂ) + 1) ≠ 0 := by exact_mod_cast hμ1_pos.ne'
  have hμ2C : ((μ : ℂ) + 2) ≠ 0 := by exact_mod_cast hμ2_pos.ne'
  have hρ1C : ((ρ : ℂ) + 1) ≠ 0 := by exact_mod_cast hρ1_pos.ne'
  have hρ2C : ((ρ : ℂ) + 2) ≠ 0 := by exact_mod_cast hρ2_pos.ne'
  have hτ_ne : (Real.goldenConj : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.goldenConj_ne_zero
  set τ_abs : ℝ := |Real.goldenConj|
  have hτ_pos : 0 < τ_abs := abs_pos.mpr Real.goldenConj_ne_zero
  set c₃ : ℝ := 3 * (μ + 1) * (μ + 2) / ((ρ + 1) * (ρ + 2))
  have hc₃_pos : 0 < c₃ := by positivity
  have hc₃_C : 3 * ((μ : ℂ) + 1) * ((μ : ℂ) + 2) / (γ * ((ρ : ℂ) + 1) * ((ρ : ℂ) + 2)) =
      ((c₃ : ℝ) : ℂ) / γ := by
    dsimp only [c₃]; push_cast; field_simp [hγ, hρ1C, hρ2C]
  have h2c₃_C : 6 * ((μ : ℂ) + 1) * ((μ : ℂ) + 2) / (γ * ((ρ : ℂ) + 1) * ((ρ : ℂ) + 2)) =
      2 * (((c₃ : ℝ) : ℂ) / γ) := by
    dsimp only [c₃]; push_cast; field_simp [hγ, hρ1C, hρ2C]; norm_num
  refine le_min ?_ ?_
  · have h21_norm := congrArg norm h21
    rw [hc₃_C, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hc₃_pos.le] at h21_norm
    have ht2 := schwarz_coeff_two_norm_le ht_sch
    have ht1_le : ‖Complex.taylorCoeffZero t_map 1‖ ^ 2 ≤ 1 := by
      have ht1 := ht_sch.norm_taylorCoeffZero_le_one 1
      nlinarith [norm_nonneg (Complex.taylorCoeffZero t_map 1)]
    have hp2_gt : |fibGenCoeff 1| < |fibGenCoeff 2| := abs_fibGenCoeff_two_gt_one
    rw [fibGenCoeff_one, fibGenCoeff_two, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_pow] at hp2_gt
    have hrhs : ‖(Real.goldenConj : ℂ) * Complex.taylorCoeffZero t_map 2 +
        3 * (Real.goldenConj : ℂ) ^ 2 * Complex.taylorCoeffZero t_map 1 ^ 2‖ ≤
        3 * |Real.goldenConj| ^ 2 := by
      have htri : ‖(Real.goldenConj : ℂ) * Complex.taylorCoeffZero t_map 2 +
          3 * (Real.goldenConj : ℂ) ^ 2 * Complex.taylorCoeffZero t_map 1 ^ 2‖ ≤
          τ_abs * (1 - ‖Complex.taylorCoeffZero t_map 1‖ ^ 2) +
            3 * τ_abs ^ 2 * ‖Complex.taylorCoeffZero t_map 1‖ ^ 2 := by
        calc
          ‖(Real.goldenConj : ℂ) * Complex.taylorCoeffZero t_map 2 +
              3 * (Real.goldenConj : ℂ) ^ 2 * Complex.taylorCoeffZero t_map 1 ^ 2‖
              ≤ ‖(Real.goldenConj : ℂ) * Complex.taylorCoeffZero t_map 2‖ +
                  ‖3 * (Real.goldenConj : ℂ) ^ 2 * Complex.taylorCoeffZero t_map 1 ^ 2‖ :=
                norm_add_le _ _
          _ ≤ τ_abs * ‖Complex.taylorCoeffZero t_map 2‖ +
                3 * τ_abs ^ 2 * ‖Complex.taylorCoeffZero t_map 1‖ ^ 2 := by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_mul,
                Complex.norm_ofNat, norm_pow, Complex.norm_real, Real.norm_eq_abs, norm_pow]
          _ ≤ τ_abs * (1 - ‖Complex.taylorCoeffZero t_map 1‖ ^ 2) +
                3 * τ_abs ^ 2 * ‖Complex.taylorCoeffZero t_map 1‖ ^ 2 := by gcongr
      have hmono : τ_abs * (1 - ‖Complex.taylorCoeffZero t_map 1‖ ^ 2) +
          3 * τ_abs ^ 2 * ‖Complex.taylorCoeffZero t_map 1‖ ^ 2 ≤ 3 * τ_abs ^ 2 := by
        nlinarith [ht1_le, hp2_gt]
      exact htri.trans hmono
    have hc3_le : (c₃ / ‖γ‖) * ‖Complex.taylorCoeffZero f 3‖ ≤ 3 * Real.goldenConj ^ 2 := by
      rw [h21_norm]
      exact hrhs.trans_eq (by rw [sq_abs])
    have hdiv : ‖Complex.taylorCoeffZero f 3‖ ≤ (3 * Real.goldenConj ^ 2) / (c₃ / ‖γ‖) :=
      (le_div_iff₀' (by positivity)).mpr hc3_le
    refine hdiv.trans_eq ?_
    dsimp only [c₃]
    field_simp [hμ1_pos.ne', hμ2_pos.ne', hρ1_pos.ne', hρ2_pos.ne', hγ_pos.ne']
  · set w : ℂ := γ * ((((ρ + 1) * (μ + 2)) / ((μ + 1) * (ρ + 2)) : ℝ) : ℂ)
    set B : ℝ := (μ + 1) / (ρ + 1)
    have hB_pos : 0 < B := by positivity
    set t₁ := Complex.taylorCoeffZero t_map 1
    set t₂ := Complex.taylorCoeffZero t_map 2
    set s₂ := Complex.taylorCoeffZero s_map 2
    set Y_c : ℂ := (t₂ - s₂) / 2
    set y : ℝ := ‖Y_c‖
    have hx_cap : ‖t₁‖ ^ 2 * (‖(3 : ℂ) * w - 12‖ * τ_abs + 4) ≤ 4 :=
      (norm_taylorCoeffZero_two_bound_sq hf ht_sch hs_sch h20 h24 h26).1
    have ha2_eq : Complex.taylorCoeffZero f 2 =
        (γ * ((ρ : ℂ) + 1) / (2 * ((μ : ℂ) + 1))) * (Real.goldenConj : ℂ) * t₁ := by
      have h := congrArg (fun z : ℂ ↦ (γ * ((ρ : ℂ) + 1) / (2 * ((μ : ℂ) + 1))) * z) h20
      calc
        Complex.taylorCoeffZero f 2
            = (γ * ((ρ : ℂ) + 1) / (2 * ((μ : ℂ) + 1))) *
                ((2 * ((μ : ℂ) + 1) / (γ * ((ρ : ℂ) + 1))) * Complex.taylorCoeffZero f 2) := by
              field_simp [hγ, hμ1C, hρ1C]
        _ = (γ * ((ρ : ℂ) + 1) / (2 * ((μ : ℂ) + 1))) * ((Real.goldenConj : ℂ) * t₁) := h
        _ = (γ * ((ρ : ℂ) + 1) / (2 * ((μ : ℂ) + 1))) * (Real.goldenConj : ℂ) * t₁ := by ring
    have ha3_norm_eq :
        ((c₃ : ℂ) / (γ * (Real.goldenConj : ℂ))) * Complex.taylorCoeffZero f 3 =
          (3 / 4 : ℂ) * w * (Real.goldenConj : ℂ) * t₁ ^ 2 + Y_c := by
      have hdiv := congrArg (fun z : ℂ ↦ z / (2 * (Real.goldenConj : ℂ))) h29
      have hc2_id : (2 * (((c₃ : ℝ) : ℂ) / γ)) * Complex.taylorCoeffZero f 2 ^ 2 /
          (2 * (Real.goldenConj : ℂ)) =
          (3 / 4 : ℂ) * w * (Real.goldenConj : ℂ) * t₁ ^ 2 := by
        rw [ha2_eq]
        dsimp only [c₃, w]
        push_cast
        field_simp [hγ, hτ_ne, hμ1C, hμ2C, hρ1C, hρ2C]
        ring
      calc
        ((c₃ : ℂ) / (γ * (Real.goldenConj : ℂ))) * Complex.taylorCoeffZero f 3
            = (6 * ((μ : ℂ) + 1) * ((μ : ℂ) + 2) / (γ * ((ρ : ℂ) + 1) * ((ρ : ℂ) + 2))) *
                Complex.taylorCoeffZero f 3 / (2 * (Real.goldenConj : ℂ)) := by
              rw [h2c₃_C]; field_simp [hγ, hτ_ne]
        _ = ((6 * ((μ : ℂ) + 1) * ((μ : ℂ) + 2) / (γ * ((ρ : ℂ) + 1) * ((ρ : ℂ) + 2))) *
                Complex.taylorCoeffZero f 2 ^ 2 +
              (Real.goldenConj : ℂ) * (t₂ - s₂)) / (2 * (Real.goldenConj : ℂ)) := hdiv
        _ = (2 * (((c₃ : ℝ) : ℂ) / γ)) * Complex.taylorCoeffZero f 2 ^ 2 /
                (2 * (Real.goldenConj : ℂ)) + Y_c := by
              rw [h2c₃_C]; dsimp only [Y_c]; field_simp [hτ_ne]
        _ = (3 / 4 : ℂ) * w * (Real.goldenConj : ℂ) * t₁ ^ 2 + Y_c := by rw [hc2_id]
    have ha3_tri : (c₃ / (‖γ‖ * τ_abs)) * ‖Complex.taylorCoeffZero f 3‖ ≤
        (3 / 4 : ℝ) * τ_abs * ‖w‖ * ‖t₁‖ ^ 2 + y := by
      have hnorm := congrArg norm ha3_norm_eq
      have hLHS : ‖((c₃ : ℂ) / (γ * (Real.goldenConj : ℂ))) * Complex.taylorCoeffZero f 3‖ =
          (c₃ / (‖γ‖ * τ_abs)) * ‖Complex.taylorCoeffZero f 3‖ := by
        rw [norm_mul, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc₃_pos.le,
          Complex.norm_real, Real.norm_eq_abs]
      have hRHS : ‖(3 / 4 : ℂ) * w * (Real.goldenConj : ℂ) * t₁ ^ 2 + Y_c‖ ≤
          (3 / 4 : ℝ) * τ_abs * ‖w‖ * ‖t₁‖ ^ 2 + y := by
        calc
          ‖(3 / 4 : ℂ) * w * (Real.goldenConj : ℂ) * t₁ ^ 2 + Y_c‖
              ≤ ‖(3 / 4 : ℂ) * w * (Real.goldenConj : ℂ) * t₁ ^ 2‖ + ‖Y_c‖ := norm_add_le _ _
          _ = (3 / 4 : ℝ) * τ_abs * ‖w‖ * ‖t₁‖ ^ 2 + y := by
              rw [norm_mul, norm_mul, norm_mul, norm_div, Complex.norm_ofNat, Complex.norm_ofNat,
                Complex.norm_real, Real.norm_eq_abs, norm_pow]
              dsimp only [y, τ_abs]; ring
      rw [← hLHS, hnorm]; exact hRHS
    have hRHS_eq :
        (τ_abs / (c₃ / ‖γ‖)) *
            (1 + (3 * (μ + 1) * (μ + 2) * ‖γ‖ * τ_abs / ((ρ + 1) * (ρ + 2)) -
                4 * (μ + 1) ^ 2 / (ρ + 1) ^ 2) /
              (‖3 * γ * ((μ : ℂ) + 1) * ((μ : ℂ) + 2) / (((ρ : ℂ) + 1) * ((ρ : ℂ) + 2)) -
                  12 * ((μ : ℂ) + 1) ^ 2 / ((ρ : ℂ) + 1) ^ 2‖ * τ_abs +
                4 * (μ + 1) ^ 2 / (ρ + 1) ^ 2)) =
          (‖γ‖ * τ_abs / c₃) *
            (1 + (3 * ‖w‖ * τ_abs - 4) / (‖(3 : ℂ) * w - 12‖ * τ_abs + 4)) := by
      have hC_norm :
          ‖3 * γ * ((μ : ℂ) + 1) * ((μ : ℂ) + 2) / (((ρ : ℂ) + 1) * ((ρ : ℂ) + 2)) -
              12 * ((μ : ℂ) + 1) ^ 2 / ((ρ : ℂ) + 1) ^ 2‖ =
            B ^ 2 * ‖(3 : ℂ) * w - 12‖ := by
        have hC_eq :
            3 * γ * ((μ : ℂ) + 1) * ((μ : ℂ) + 2) / (((ρ : ℂ) + 1) * ((ρ : ℂ) + 2)) -
                12 * ((μ : ℂ) + 1) ^ 2 / ((ρ : ℂ) + 1) ^ 2 =
              ((B ^ 2 : ℝ) : ℂ) * ((3 : ℂ) * w - 12) := by
          dsimp only [B, w]; push_cast; field_simp [hμ1C, hρ1C, hρ2C]
        rw [hC_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg B)]
      have hnum : 3 * (μ + 1) * (μ + 2) * ‖γ‖ * τ_abs / ((ρ + 1) * (ρ + 2)) -
          4 * (μ + 1) ^ 2 / (ρ + 1) ^ 2 = B ^ 2 * (3 * ‖w‖ * τ_abs - 4) := by
        have hw_norm : ‖w‖ = ‖γ‖ * (((ρ + 1) * (μ + 2)) / ((μ + 1) * (ρ + 2))) := by
          dsimp only [w]
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        rw [hw_norm]
        dsimp only [B]
        field_simp [hμ1_pos.ne', hρ1_pos.ne', hρ2_pos.ne']
      have hden_eq : B ^ 2 * ‖(3 : ℂ) * w - 12‖ * τ_abs + 4 * (μ + 1) ^ 2 / (ρ + 1) ^ 2 =
          B ^ 2 * (‖(3 : ℂ) * w - 12‖ * τ_abs + 4) := by
        dsimp only [B]; field_simp [hρ1_pos.ne']
      rw [hC_norm, hnum, hden_eq]
      have hden_pos : 0 < ‖(3 : ℂ) * w - 12‖ * τ_abs + 4 := by positivity
      field_simp [hγ_pos.ne', hc₃_pos.ne', hB_pos.ne', hden_pos.ne']
    have hc3_div : (3 * (μ + 1) * (μ + 2)) / (‖γ‖ * (ρ + 1) * (ρ + 2)) = c₃ / ‖γ‖ := by
      dsimp only [c₃]; field_simp [hγ_pos.ne', hρ1_pos.ne', hρ2_pos.ne']
    rw [hc3_div, hRHS_eq]
    have hden_pos : 0 < ‖(3 : ℂ) * w - 12‖ * τ_abs + 4 := by positivity
    rw [← div_le_iff₀' (by positivity : 0 < ‖γ‖ * τ_abs / c₃),
      div_div_eq_mul_div, show ‖Complex.taylorCoeffZero f 3‖ * c₃ / (‖γ‖ * τ_abs) =
        (c₃ / (‖γ‖ * τ_abs)) * ‖Complex.taylorCoeffZero f 3‖ by ring]
    by_cases hcase : 4 ≤ 3 * ‖w‖ * τ_abs
    · have hy_le : y ≤ 1 - ‖t₁‖ ^ 2 := by
        have ht2 := schwarz_coeff_two_norm_le ht_sch
        have hs2 := schwarz_coeff_two_norm_le hs_sch
        have hs1_norm : ‖Complex.taylorCoeffZero s_map 1‖ = ‖t₁‖ := by
          dsimp only [t₁]; rw [← norm_neg, ← h24]
        rw [hs1_norm] at hs2
        calc
          y = ‖(t₂ - s₂) / 2‖ := rfl
          _ = ‖t₂ - s₂‖ / 2 := by rw [norm_div, Complex.norm_ofNat]
          _ ≤ (‖t₂‖ + ‖s₂‖) / 2 := by gcongr; exact norm_sub_le _ _
          _ ≤ ((1 - ‖t₁‖ ^ 2) + (1 - ‖t₁‖ ^ 2)) / 2 := by gcongr
          _ = 1 - ‖t₁‖ ^ 2 := by ring
      have hnonneg : 0 ≤ (3 / 4 : ℝ) * τ_abs * ‖w‖ - 1 := by linarith only [hcase]
      have hx_le : ‖t₁‖ ^ 2 ≤ 4 / (‖(3 : ℂ) * w - 12‖ * τ_abs + 4) :=
        (le_div_iff₀ hden_pos).mpr hx_cap
      calc
        (c₃ / (‖γ‖ * τ_abs)) * ‖Complex.taylorCoeffZero f 3‖
            ≤ (3 / 4 : ℝ) * τ_abs * ‖w‖ * ‖t₁‖ ^ 2 + (1 - ‖t₁‖ ^ 2) := by
              linarith only [ha3_tri, hy_le]
        _ = 1 + ((3 / 4 : ℝ) * τ_abs * ‖w‖ - 1) * ‖t₁‖ ^ 2 := by ring
        _ ≤ 1 + ((3 / 4 : ℝ) * τ_abs * ‖w‖ - 1) *
              (4 / (‖(3 : ℂ) * w - 12‖ * τ_abs + 4)) := by gcongr
        _ = 1 + (3 * ‖w‖ * τ_abs - 4) / (‖(3 : ℂ) * w - 12‖ * τ_abs + 4) := by
            field_simp [hden_pos.ne']
    · push Not at hcase
      by_contra! hgt_a3
      have h_gt : 1 + (3 * ‖w‖ * τ_abs - 4) / (‖(3 : ℂ) * w - 12‖ * τ_abs + 4) <
          (3 / 4 : ℝ) * τ_abs * ‖w‖ * ‖t₁‖ ^ 2 + y := lt_of_lt_of_le hgt_a3 ha3_tri
      have hτ_lo : (61803 / 100000 : ℝ) ≤ τ_abs := abs_goldenConj_gt.le
      have hτ_hi : τ_abs ≤ (61804 / 100000 : ℝ) := abs_goldenConj_lt.le
      have h_u : (0 : ℝ) ≤ ‖w‖ ∧ ‖w‖ ≤ (54 / 25 : ℝ) := by
        refine ⟨norm_nonneg w, ?_⟩
        have h3 : 3 * (61803 / 100000 : ℝ) * ‖w‖ < 4 := by
          have hmul : 3 * (61803 / 100000 : ℝ) * ‖w‖ ≤ 3 * τ_abs * ‖w‖ := by
            nlinarith only [norm_nonneg w, hτ_lo]
          linarith only [hmul, hcase]
        linarith only [h3]
      obtain ⟨c, hc_eq, hc_bnd⟩ : ∃ c : ℝ, w.re = ‖w‖ * c ∧ (-1 : ℝ) ≤ c ∧ c ≤ 1 := by
        by_cases hw0 : w = 0
        · exact ⟨0, by simp [hw0], by norm_num, by norm_num⟩
        · have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
          have hsq : w.re ^ 2 ≤ ‖w‖ ^ 2 := by
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
            nlinarith only [sq_nonneg w.im]
          have hre_abs : -‖w‖ ≤ w.re ∧ w.re ≤ ‖w‖ := abs_le_of_sq_le_sq' hsq (norm_nonneg w)
          refine ⟨w.re / ‖w‖, ?_, ?_, ?_⟩
          · field_simp [hwn.ne']
          · rw [le_div_iff₀ hwn]; linarith only [hre_abs.1]
          · rw [div_le_iff₀ hwn]; linarith only [hre_abs.2]
      have h_x : (0 : ℝ) ≤ ‖t₁‖ ^ 2 ∧ ‖t₁‖ ^ 2 ≤ 1 := by
        have ht1 : ‖t₁‖ ≤ 1 := ht_sch.norm_taylorCoeffZero_le_one 1
        exact ⟨sq_nonneg _, by nlinarith only [ht1, norm_nonneg t₁]⟩
      set r₃₂ : ℝ := ((μ + 3) * (ρ + 2)) / ((ρ + 3) * (μ + 2))
      set q : ℝ := (5 / 4) * ((μ + 4) * (ρ + 2)) / ((ρ + 4) * (μ + 2))
      set p : ℝ :=
        (5 / 3) * ((μ + 3) * (μ + 4) * (ρ + 2) ^ 2) / ((μ + 2) ^ 2 * (ρ + 3) * (ρ + 4))
      set t₃ := Complex.taylorCoeffZero t_map 3
      set s₃ := Complex.taylorCoeffZero s_map 3
      set t₄ := Complex.taylorCoeffZero t_map 4
      set s₄ := Complex.taylorCoeffZero s_map 4
      set Z₃ : ℝ := ‖t₃ - s₃‖
      set Z₄ : ℝ := ‖t₄ + s₄‖
      have h_pars :
          2 * y ^ 2 + (1 / 2) * ‖((10 / 3 * r₃₂ : ℝ) : ℂ) * w - 12‖ ^ 2 * τ_abs ^ 2 *
              (‖t₁‖ ^ 2) * y ^ 2 + (Z₃ ^ 2 + Z₄ ^ 2) / 2 ≤
            2 - 2 * ‖t₁‖ ^ 2 - 2 * (‖(3 : ℂ) * w - 12‖ ^ 2 / 16) * τ_abs ^ 2 *
              (‖t₁‖ ^ 2) ^ 2 := by
        have hp_t := schwarz_parseval_four_le ht_sch
        have hp_s := schwarz_parseval_four_le hs_sch
        have hs1_norm : ‖Complex.taylorCoeffZero s_map 1‖ ^ 2 = ‖t₁‖ ^ 2 := by
          dsimp only [t₁]; rw [← norm_neg, ← h24]
        have hp2 := complex_parallelogram_sq t₂ s₂
        have hp3 := complex_parallelogram_sq t₃ s₃
        have hp4 := complex_parallelogram_sq t₄ s₄
        have hy2_norm : ‖t₂ - s₂‖ ^ 2 / 2 = 2 * y ^ 2 := by
          have h2y : ‖t₂ - s₂‖ = 2 * y := by
            calc
              ‖t₂ - s₂‖ = ‖(2 : ℂ) * Y_c‖ := by congr 1; dsimp only [Y_c]; ring
              _ = 2 * y := by rw [norm_mul, Complex.norm_ofNat]
          rw [h2y]; ring
        have ht2ps2_norm : ‖t₂ + s₂‖ ^ 2 / 2 =
            2 * (‖(3 : ℂ) * w - 12‖ ^ 2 / 16) * τ_abs ^ 2 * (‖t₁‖ ^ 2) ^ 2 := by
          have ht2ps2 : t₂ + s₂ = ((3 * w - 12) / 2) * (Real.goldenConj : ℂ) * t₁ ^ 2 := by
            have hdiv : (Real.goldenConj : ℂ) ^ 3 * (t₂ + s₂) =
                (Real.goldenConj : ℂ) ^ 3 *
                  (((3 * w - 12) / 2) * (Real.goldenConj : ℂ) * t₁ ^ 2) := by
              have hw_C : w =
                  γ * ((((ρ : ℂ) + 1) * ((μ : ℂ) + 2)) / (((μ : ℂ) + 1) * ((ρ : ℂ) + 2))) := by
                dsimp only [w]; push_cast; rfl
              rw [← h26, ha2_eq, hw_C]
              field_simp [hγ, hμ1C, hρ1C, hρ2C]
              ring
            exact mul_left_cancel₀ (pow_ne_zero 3 hτ_ne) hdiv
          rw [ht2ps2, norm_mul, norm_mul, norm_div, Complex.norm_ofNat, Complex.norm_real,
            Real.norm_eq_abs, norm_pow]
          dsimp only [τ_abs]; ring
        have ht3ps3_norm : ‖t₃ + s₃‖ ^ 2 / 2 =
            (1 / 2) * ‖((10 / 3 * r₃₂ : ℝ) : ℂ) * w - 12‖ ^ 2 * τ_abs ^ 2 * (‖t₁‖ ^ 2) *
              y ^ 2 := by
          change t₃ + s₃ = (((10 / 3 * r₃₂ : ℝ) : ℂ) * w - 12) * (Real.goldenConj : ℂ) * t₁ *
            Y_c at ht3s3
          rw [ht3s3, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          dsimp only [τ_abs, y]; ring
        have ht4ms4_nn : 0 ≤ ‖t₄ - s₄‖ ^ 2 / 2 := by positivity
        change ‖t₁‖ ^ 2 + ‖t₂‖ ^ 2 + ‖t₃‖ ^ 2 + ‖t₄‖ ^ 2 ≤ 1 at hp_t
        change ‖Complex.taylorCoeffZero s_map 1‖ ^ 2 + ‖s₂‖ ^ 2 + ‖s₃‖ ^ 2 + ‖s₄‖ ^ 2 ≤ 1 at hp_s
        linarith only [hp_t, hp_s, hs1_norm, hp2, hp3, hp4, hy2_norm, ht2ps2_norm,
          ht3ps3_norm, ht4ms4_nn]
      have h_deg5 :
          ‖((p : ℝ) : ℂ) * w - 6‖ * τ_abs * y ^ 2 ≤
            Z₄ + ‖((3 / 2 * q : ℝ) : ℂ) * w - 6‖ * τ_abs * ‖t₁‖ * Z₃ +
              ‖-((3 / 4 * p : ℝ) : ℂ) * w ^ 3 + ((27 / 2 * q - 27 / 8 : ℝ) : ℂ) * w ^ 2 +
                  ((9 - 42 * q : ℝ) : ℂ) * w + 4‖ * τ_abs ^ 3 * (‖t₁‖ ^ 2) ^ 2 := by
        set P_w : ℂ := -((3 / 4 * p : ℝ) : ℂ) * w ^ 3 +
          ((27 / 2 * q - 27 / 8 : ℝ) : ℂ) * w ^ 2 + ((9 - 42 * q : ℝ) : ℂ) * w + 4
        have hid : (((p : ℝ) : ℂ) * w - 6) * (Real.goldenConj : ℂ) * Y_c ^ 2 =
            (t₄ + s₄) - (((3 / 2 * q : ℝ) : ℂ) * w - 6) * (Real.goldenConj : ℂ) * t₁ *
              (t₃ - s₃) - P_w * (Real.goldenConj : ℂ) ^ 3 * t₁ ^ 4 := by
          change t₄ + s₄ = (((p : ℝ) : ℂ) * w - 6) * (Real.goldenConj : ℂ) * Y_c ^ 2 +
            (((3 / 2 * q : ℝ) : ℂ) * w - 6) * (Real.goldenConj : ℂ) * t₁ * (t₃ - s₃) +
            P_w * (Real.goldenConj : ℂ) ^ 3 * t₁ ^ 4 at ht4s4
          linear_combination -ht4s4
        have hLHS_norm : ‖(((p : ℝ) : ℂ) * w - 6) * (Real.goldenConj : ℂ) * Y_c ^ 2‖ =
            ‖((p : ℝ) : ℂ) * w - 6‖ * τ_abs * y ^ 2 := by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
        have htri : ‖(t₄ + s₄) -
              (((3 / 2 * q : ℝ) : ℂ) * w - 6) * (Real.goldenConj : ℂ) * t₁ * (t₃ - s₃) -
              P_w * (Real.goldenConj : ℂ) ^ 3 * t₁ ^ 4‖ ≤
            Z₄ + ‖((3 / 2 * q : ℝ) : ℂ) * w - 6‖ * τ_abs * ‖t₁‖ * Z₃ +
              ‖P_w‖ * τ_abs ^ 3 * (‖t₁‖ ^ 2) ^ 2 := by
          calc
            ‖(t₄ + s₄) - (((3 / 2 * q : ℝ) : ℂ) * w - 6) * (Real.goldenConj : ℂ) * t₁ *
                  (t₃ - s₃) - P_w * (Real.goldenConj : ℂ) ^ 3 * t₁ ^ 4‖
                ≤ ‖(t₄ + s₄) - (((3 / 2 * q : ℝ) : ℂ) * w - 6) * (Real.goldenConj : ℂ) *
                      t₁ * (t₃ - s₃)‖ +
                    ‖P_w * (Real.goldenConj : ℂ) ^ 3 * t₁ ^ 4‖ := norm_sub_le _ _
            _ ≤ (‖t₄ + s₄‖ + ‖(((3 / 2 * q : ℝ) : ℂ) * w - 6) * (Real.goldenConj : ℂ) * t₁ *
                      (t₃ - s₃)‖) +
                    ‖P_w * (Real.goldenConj : ℂ) ^ 3 * t₁ ^ 4‖ := by
                  gcongr; exact norm_sub_le _ _
            _ = Z₄ + ‖((3 / 2 * q : ℝ) : ℂ) * w - 6‖ * τ_abs * ‖t₁‖ * Z₃ +
                  ‖P_w‖ * τ_abs ^ 3 * (‖t₁‖ ^ 2) ^ 2 := by
                rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real,
                  Real.norm_eq_abs, norm_pow, Complex.norm_real, Real.norm_eq_abs, norm_pow]
                dsimp only [Z₄, Z₃, τ_abs]; ring
        rw [← hLHS_norm, hid]
        exact htri
      exact checkTree_sound theoremTwoTree 0 (54 / 25) (-1) 1 0 1 checkTree_theoremTwoTree
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hτ_lo hτ_hi hcase (by push_cast; exact h_u) hc_eq (by push_cast; exact hc_bnd)
        (by push_cast; exact h_x) hx_cap
        (r32_bounds hμ0 hμ1 hρ0 hρ1) (q_bounds hμ0 hμ1 hρ0 hρ1) (p_bounds hμ0 hμ1 hρ0 hρ1)
        h_pars h_deg5 h_gt

/-- **Corollary 11, first inequality** (`main.tex:769-782`): upper bound on `|a₂|` for
`f ∈ InComplexOrderFibClass γ`. -/
theorem norm_taylorCoeffZero_two_le_of_inComplexOrderFibClass {γ : ℂ} {f : ℂ → ℂ}
    (hf : InComplexOrderFibClass γ f) :
    ‖Complex.taylorCoeffZero f 2‖ ≤ min
      ((‖γ‖ * |Real.goldenConj|) / Real.sqrt (3 * ‖γ - 4‖ * |Real.goldenConj| + 4))
      (|Real.goldenConj| * Real.sqrt ‖γ‖) := by
  have h := norm_taylorCoeffZero_two_le_of_inTremblayFibClass
    (inComplexOrderFibClass_iff_inTremblayFibClass.mp hf)
  have hc : ‖3 * γ * ((1 : ℂ) + 1) * ((1 : ℂ) + 2) / (((1 : ℂ) + 1) * ((1 : ℂ) + 2)) -
      12 * ((1 : ℂ) + 1) ^ 2 / ((1 : ℂ) + 1) ^ 2‖ = 3 * ‖γ - 4‖ := by
    have heq : 3 * γ * ((1 : ℂ) + 1) * ((1 : ℂ) + 2) / (((1 : ℂ) + 1) * ((1 : ℂ) + 2)) -
        12 * ((1 : ℂ) + 1) ^ 2 / ((1 : ℂ) + 1) ^ 2 = (3 : ℂ) * (γ - 4) := by ring
    rw [heq, norm_mul, Complex.norm_ofNat]
  push_cast at h
  rw [hc] at h
  refine h.trans_eq ?_
  have h1 : 4 * ((1 : ℝ) + 1) ^ 2 / (1 + 1) ^ 2 = 4 := by norm_num
  have h2 : ‖γ‖ * ((1 : ℝ) + 1) * (1 + 2) / ((1 + 1) * (1 + 2)) = ‖γ‖ := by ring
  rw [h1, h2]

/-- **Corollary 11, second inequality** (`main.tex:769-791`): upper bound on `|a₃|` for
`f ∈ InComplexOrderFibClass γ`. -/
theorem norm_taylorCoeffZero_three_le_of_inComplexOrderFibClass {γ : ℂ} {f : ℂ → ℂ}
    (hf : InComplexOrderFibClass γ f) :
    ‖Complex.taylorCoeffZero f 3‖ ≤ min
      (‖γ‖ * |Real.goldenConj| ^ 2)
      (((‖γ - 4‖ + ‖γ‖) * |Real.goldenConj| ^ 2 * ‖γ‖) /
        (3 * ‖γ - 4‖ * |Real.goldenConj| + 4)) := by
  have h := norm_taylorCoeffZero_three_le_of_inTremblayFibClass
    (inComplexOrderFibClass_iff_inTremblayFibClass.mp hf)
  have hc : ‖3 * γ * ((1 : ℂ) + 1) * ((1 : ℂ) + 2) / (((1 : ℂ) + 1) * ((1 : ℂ) + 2)) -
      12 * ((1 : ℂ) + 1) ^ 2 / ((1 : ℂ) + 1) ^ 2‖ = 3 * ‖γ - 4‖ := by
    have heq : 3 * γ * ((1 : ℂ) + 1) * ((1 : ℂ) + 2) / (((1 : ℂ) + 1) * ((1 : ℂ) + 2)) -
        12 * ((1 : ℂ) + 1) ^ 2 / ((1 : ℂ) + 1) ^ 2 = (3 : ℂ) * (γ - 4) := by ring
    rw [heq, norm_mul, Complex.norm_ofNat]
  push_cast at h
  rw [hc] at h
  have h4 : 4 * ((1 : ℝ) + 1) ^ 2 / (1 + 1) ^ 2 = 4 := by norm_num
  rw [h4] at h
  have hden_pos : 0 < 3 * ‖γ - 4‖ * |Real.goldenConj| + 4 := by positivity
  have hγ_pos : 0 < ‖γ‖ := norm_pos_iff.mpr (inComplexOrderFibClass_iff.mp hf).1
  refine h.trans_eq ?_
  congr 1
  · rw [sq_abs]; ring
  · field_simp [hden_pos.ne', hγ_pos.ne']
    ring

/-- **Corollary 12, first inequality** (`main.tex:793-798`): upper bound on `|a₂|` for
`f ∈ InBiUnivalentFibClass`. -/
theorem norm_taylorCoeffZero_two_le_of_inBiUnivalentFibClass {f : ℂ → ℂ}
    (hf : InBiUnivalentFibClass f) :
    ‖Complex.taylorCoeffZero f 2‖ ≤
      |Real.goldenConj| / Real.sqrt (9 * |Real.goldenConj| + 4) := by
  have h := norm_taylorCoeffZero_two_le_of_inComplexOrderFibClass
    (inBiUnivalentFibClass_iff_inComplexOrderFibClass.mp hf)
  have hnorm : ‖(1 : ℂ) - 4‖ = 3 := by
    rw [show (1 : ℂ) - 4 = ((-3 : ℝ) : ℂ) by norm_num, Complex.norm_real]
    norm_num
  simp only [norm_one, one_mul, hnorm, Real.sqrt_one, mul_one] at h
  have hmin : min (|Real.goldenConj| / Real.sqrt (3 * 3 * |Real.goldenConj| + 4))
      |Real.goldenConj| = |Real.goldenConj| / Real.sqrt (9 * |Real.goldenConj| + 4) := by
    have hsqrt_gt : 1 ≤ Real.sqrt (9 * |Real.goldenConj| + 4) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith [abs_nonneg Real.goldenConj])
    have hle : |Real.goldenConj| / Real.sqrt (9 * |Real.goldenConj| + 4) ≤ |Real.goldenConj| :=
      div_le_self (abs_nonneg _) hsqrt_gt
    rw [show 3 * 3 * |Real.goldenConj| + 4 = 9 * |Real.goldenConj| + 4 by ring]
    exact min_eq_left hle
  exact h.trans_eq hmin

/-- **Corollary 12, second inequality** (`main.tex:793-804`): upper bound on `|a₃|` for
`f ∈ InBiUnivalentFibClass`. -/
theorem norm_taylorCoeffZero_three_le_of_inBiUnivalentFibClass {f : ℂ → ℂ}
    (hf : InBiUnivalentFibClass f) :
    ‖Complex.taylorCoeffZero f 3‖ ≤
      (4 * |Real.goldenConj| ^ 2) / (9 * |Real.goldenConj| + 4) := by
  have h := norm_taylorCoeffZero_three_le_of_inComplexOrderFibClass
    (inBiUnivalentFibClass_iff_inComplexOrderFibClass.mp hf)
  have hnorm : ‖(1 : ℂ) - 4‖ = 3 := by
    rw [show (1 : ℂ) - 4 = ((-3 : ℝ) : ℂ) by norm_num, Complex.norm_real]
    norm_num
  simp only [norm_one, one_mul, mul_one, hnorm] at h
  have hmin : min (|Real.goldenConj| ^ 2)
      (((3 + 1) * |Real.goldenConj| ^ 2) / (3 * 3 * |Real.goldenConj| + 4)) =
      (4 * |Real.goldenConj| ^ 2) / (9 * |Real.goldenConj| + 4) := by
    have hden : 0 < 9 * |Real.goldenConj| + 4 := by positivity
    have hle : (4 * |Real.goldenConj| ^ 2) / (9 * |Real.goldenConj| + 4) ≤
        |Real.goldenConj| ^ 2 := by
      rw [div_le_iff₀ hden]
      nlinarith [abs_nonneg Real.goldenConj, sq_nonneg Real.goldenConj]
    rw [show (3 + 1) * |Real.goldenConj| ^ 2 = 4 * |Real.goldenConj| ^ 2 by ring,
      show 3 * 3 * |Real.goldenConj| + 4 = 9 * |Real.goldenConj| + 4 by ring]
    exact min_eq_right hle
  exact h.trans_eq hmin

end Papers.arxiv_1901_07367


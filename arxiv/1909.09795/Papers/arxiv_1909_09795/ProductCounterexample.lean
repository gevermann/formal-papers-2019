module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nguyen Quang Huy, Bui Trong Kien, Gue Myung Lee,
and Nguyen Van Tuyen, "Second-order optimality conditions for multiobjective optimization problems
with constraints", arXiv:1909.09795 (v1), https://arxiv.org/abs/1909.09795. Original paper
copyright (c) 2019 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_1909_09795.SecondOrderSubdiff

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Product Counterexample for Joint Second-Order Weak Directional Derivatives (`arXiv:1909.09795v1`)

Genuine-carrier counterexample verifying the second statement discrepancy documented in `README.md`
(`## Formalization Notes`): on `X = Y = Z = ℝ`, two strictly Fréchet differentiable functions
`H_osc`, `G_osc` satisfy `(2, 2) ∈ H_osc''(0; 1) ×ˢ G_osc''(0; 1)` while
`(2, 2) ∉ (p ↦ (H_osc p.1, G_osc p.1 - p.2))''((0, 0); (1, 0))`.

## Source correspondence
- `main.tex` (`arXiv:1909.09795v1`), Theorem 3.3 (`lines 611–634, 765–777`).
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_1909_09795

section ProductSublimitCounterexample

/-- Oscillatory scalar map `x ↦ x^2 sin(log |x|)` (with `0 ↦ 0`), strictly differentiable at `0`. -/
noncomputable def H_osc (x : ℝ) : ℝ :=
  if x = 0 then 0 else x ^ 2 * Real.sin (Real.log (|x|))

/-- Oscillatory scalar map `x ↦ x^2 cos(log |x|)` (with `0 ↦ 0`), strictly differentiable at `0`. -/
noncomputable def G_osc (x : ℝ) : ℝ :=
  if x = 0 then 0 else x ^ 2 * Real.cos (Real.log (|x|))

/-- Counterexample showing that for two nonsmooth functions `H_osc, G_osc : ℝ → ℝ`, the product
`H_osc''(0; 1) ×ˢ G_osc''(0; 1)` can strictly contain the joint second-order weak directional
derivative `(p ↦ (H_osc p.1, G_osc p.1 - p.2))''((0, 0); (1, 0))` (specifically `(2, 2)` lies in
the former since `H_osc''(0; 1) = G_osc''(0; 1) = [-2, 2]`, while
`(2 sin θ)^2 + (2 cos θ)^2 = 4 ≠ 8` for every `ε > 0`). -/
theorem prod_secondOrderWeakDirDeriv_strict_subset :
    ((2 : ℝ), (2 : ℝ)) ∈
      secondOrderWeakDirDeriv H_osc 0 1 ×ˢ secondOrderWeakDirDeriv G_osc 0 1 ∧
      ((2 : ℝ), (2 : ℝ)) ∉
        secondOrderWeakDirDeriv (fun p : ℝ × ℝ ↦ (H_osc p.1, G_osc p.1 - p.2)) (0, 0) (1, 0) := by
  have hH_has : HasFDerivAt H_osc (0 : ℝ →L[ℝ] ℝ) 0 := by
    rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    rw [Metric.eventually_nhds_iff]
    refine ⟨c, hc, fun x hx ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at hx
    by_cases hx0 : x = 0
    · simp [H_osc, hx0]
    · simp only [H_osc, hx0, ↓reduceIte, zero_apply, sub_zero, Real.norm_eq_abs, abs_mul]
      calc |x ^ 2| * |Real.sin (Real.log (|x|))| ≤ |x ^ 2| * 1 := by
            gcongr; exact Real.abs_sin_le_one _
        _ = |x| * |x| := by rw [mul_one, abs_sq, ← sq_abs, sq]
        _ ≤ c * |x| := mul_le_mul_of_nonneg_right hx.le (abs_nonneg x)
  have hG_has : HasFDerivAt G_osc (0 : ℝ →L[ℝ] ℝ) 0 := by
    rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    rw [Metric.eventually_nhds_iff]
    refine ⟨c, hc, fun x hx ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at hx
    by_cases hx0 : x = 0
    · simp [G_osc, hx0]
    · simp only [G_osc, hx0, ↓reduceIte, zero_apply, sub_zero, Real.norm_eq_abs, abs_mul]
      calc |x ^ 2| * |Real.cos (Real.log (|x|))| ≤ |x ^ 2| * 1 := by
            gcongr; exact Real.abs_cos_le_one _
        _ = |x| * |x| := by rw [mul_one, abs_sq, ← sq_abs, sq]
        _ ≤ c * |x| := mul_le_mul_of_nonneg_right hx.le (abs_nonneg x)
  have hH_fderiv : fderiv ℝ H_osc 0 = 0 := hH_has.fderiv
  have hG_fderiv : fderiv ℝ G_osc 0 = 0 := hG_has.fderiv
  have hH1 : HasFDerivAt (fun p : ℝ × ℝ ↦ H_osc p.1) (0 : (ℝ × ℝ) →L[ℝ] ℝ) (0, 0) := by
    have hcomp := hH_has.comp (0, 0) (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    simpa [Function.comp_def, ContinuousLinearMap.zero_comp] using hcomp
  have hG1 : HasFDerivAt (fun p : ℝ × ℝ ↦ G_osc p.1) (0 : (ℝ × ℝ) →L[ℝ] ℝ) (0, 0) := by
    have hcomp := hG_has.comp (0, 0) (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    simpa [Function.comp_def, ContinuousLinearMap.zero_comp] using hcomp
  have hsub : HasFDerivAt (fun p : ℝ × ℝ ↦ (H_osc p.1, G_osc p.1 - p.2))
      ((0 : (ℝ × ℝ) →L[ℝ] ℝ).prod ((0 : (ℝ × ℝ) →L[ℝ] ℝ) - ContinuousLinearMap.snd ℝ ℝ ℝ))
      (0, 0) := hH1.prodMk (hG1.sub (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt)
  have hpair_fderiv_dir :
      fderiv ℝ (fun p : ℝ × ℝ ↦ (H_osc p.1, G_osc p.1 - p.2)) (0, 0) (1, 0) = (0, 0) := by
    rw [hsub.fderiv]
    simp
  have hH0 : H_osc 0 = 0 := by simp [H_osc]
  have hG0 : G_osc 0 = 0 := by simp [G_osc]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine mem_secondOrderWeakDirDeriv_iff_exists_seq.mpr ?_
    let ε₁ : ℕ → ℝ := fun n ↦ Real.exp (-(2 * (n : ℝ) * Real.pi + (Real.pi + Real.pi / 2)))
    have hε₁_pos : ∀ n, 0 < ε₁ n := fun n ↦ Real.exp_pos _
    have hε₁_tend : Tendsto ε₁ atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      refine Filter.tendsto_neg_atTop_atBot.comp ?_
      have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (2 * Real.pi)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        h1.atTop_add (tendsto_const_nhds (x := Real.pi + Real.pi / 2))
    refine ⟨ε₁, hε₁_pos, hε₁_tend, tendsto_const_nhds.congr fun n ↦ ?_⟩
    have hne : ε₁ n ≠ 0 := (hε₁_pos n).ne'
    have habs : |ε₁ n| = ε₁ n := abs_of_pos (hε₁_pos n)
    have hsin : Real.sin (Real.log (|ε₁ n|)) = 1 := by
      rw [habs, Real.log_exp, Real.sin_neg, ← add_assoc,
        show 2 * (n : ℝ) * Real.pi + Real.pi + Real.pi / 2 =
          (Real.pi / 2 + Real.pi) + (n : ℕ) * (2 * Real.pi) by ring,
        Real.sin_add_nat_mul_two_pi, Real.sin_add_pi, Real.sin_pi_div_two]
      ring
    simp only [smul_eq_mul, mul_one, zero_add, hH0, sub_zero, hH_fderiv, zero_apply]
    simp only [H_osc, hne, ↓reduceIte, hsin]
    rw [mul_zero, sub_zero]
    field_simp [hne]
  · refine mem_secondOrderWeakDirDeriv_iff_exists_seq.mpr ?_
    let ε₂ : ℕ → ℝ := fun n ↦ Real.exp (-(2 * (n : ℝ) * Real.pi))
    have hε₂_pos : ∀ n, 0 < ε₂ n := fun n ↦ Real.exp_pos _
    have hε₂_tend : Tendsto ε₂ atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      refine Filter.tendsto_neg_atTop_atBot.comp ?_
      have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (2 * Real.pi)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
      simpa [mul_comm, mul_left_comm, mul_assoc] using h1
    refine ⟨ε₂, hε₂_pos, hε₂_tend, tendsto_const_nhds.congr fun n ↦ ?_⟩
    have hne : ε₂ n ≠ 0 := (hε₂_pos n).ne'
    have habs : |ε₂ n| = ε₂ n := abs_of_pos (hε₂_pos n)
    have hcos : Real.cos (Real.log (|ε₂ n|)) = 1 := by
      rw [habs, Real.log_exp, Real.cos_neg,
        show 2 * (n : ℝ) * Real.pi = 0 + (n : ℕ) * (2 * Real.pi) by ring,
        Real.cos_add_nat_mul_two_pi, Real.cos_zero]
    simp only [smul_eq_mul, mul_one, zero_add, hG0, sub_zero, hG_fderiv, zero_apply]
    simp only [G_osc, hne, ↓reduceIte, hcos]
    rw [mul_zero, sub_zero]
    field_simp [hne]
  · intro hmem
    obtain ⟨ε, hε_pos, _, htend⟩ := mem_secondOrderWeakDirDeriv_iff_exists_seq.mp hmem
    have htend1 : Tendsto (fun n ↦ 2 * Real.sin (Real.log (ε n))) atTop (𝓝 2) := by
      refine (continuous_fst.tendsto (2, 2) |>.comp htend).congr fun n ↦ ?_
      have hne : ε n ≠ 0 := (hε_pos n).ne'
      have habs : |ε n| = ε n := abs_of_pos (hε_pos n)
      have hH_val : H_osc (ε n) = (ε n) ^ 2 * Real.sin (Real.log (ε n)) := by
        simp [H_osc, hne, habs]
      change ((2 / (ε n) ^ 2) •
        ((H_osc (0 + ε n * 1), G_osc (0 + ε n * 1) - (0 + ε n * 0)) -
          (H_osc 0, G_osc 0 - 0) -
          ε n • fderiv ℝ (fun p : ℝ × ℝ ↦ (H_osc p.1, G_osc p.1 - p.2)) (0, 0) (1, 0))).1 =
        2 * Real.sin (Real.log (ε n))
      rw [hpair_fderiv_dir]
      simp only [mul_one, mul_zero, zero_add, sub_zero, hH0, hH_val, Prod.mk_sub_mk,
        Prod.smul_mk, smul_eq_mul]
      field_simp [hne]
    have htend2 : Tendsto (fun n ↦ 2 * Real.cos (Real.log (ε n))) atTop (𝓝 2) := by
      refine (continuous_snd.tendsto (2, 2) |>.comp htend).congr fun n ↦ ?_
      have hne : ε n ≠ 0 := (hε_pos n).ne'
      have habs : |ε n| = ε n := abs_of_pos (hε_pos n)
      have hG_val : G_osc (ε n) = (ε n) ^ 2 * Real.cos (Real.log (ε n)) := by
        simp [G_osc, hne, habs]
      change ((2 / (ε n) ^ 2) •
        ((H_osc (0 + ε n * 1), G_osc (0 + ε n * 1) - (0 + ε n * 0)) -
          (H_osc 0, G_osc 0 - 0) -
          ε n • fderiv ℝ (fun p : ℝ × ℝ ↦ (H_osc p.1, G_osc p.1 - p.2)) (0, 0) (1, 0))).2 =
        2 * Real.cos (Real.log (ε n))
      rw [hpair_fderiv_dir]
      simp only [mul_one, mul_zero, zero_add, sub_zero, hG0, hG_val, Prod.mk_sub_mk,
        Prod.smul_mk, smul_eq_mul]
      field_simp [hne]
    have hsum_tend : Tendsto (fun n ↦ (2 * Real.sin (Real.log (ε n))) ^ 2 +
        (2 * Real.cos (Real.log (ε n))) ^ 2) atTop (𝓝 (2 ^ 2 + 2 ^ 2)) :=
      (htend1.pow 2).add (htend2.pow 2)
    have hsum_const : (fun n ↦ (2 * Real.sin (Real.log (ε n))) ^ 2 +
        (2 * Real.cos (Real.log (ε n))) ^ 2) = fun _ ↦ (4 : ℝ) := by
      ext n
      calc (2 * Real.sin (Real.log (ε n))) ^ 2 + (2 * Real.cos (Real.log (ε n))) ^ 2
          = 4 * (Real.sin (Real.log (ε n)) ^ 2 + Real.cos (Real.log (ε n)) ^ 2) := by ring
        _ = 4 * 1 := by rw [Real.sin_sq_add_cos_sq]
        _ = 4 := mul_one 4
    rw [hsum_const] at hsum_tend
    have h48 : (4 : ℝ) = 2 ^ 2 + 2 ^ 2 := tendsto_nhds_unique tendsto_const_nhds hsum_tend
    norm_num at h48

end ProductSublimitCounterexample

end Papers.arxiv_1909_09795

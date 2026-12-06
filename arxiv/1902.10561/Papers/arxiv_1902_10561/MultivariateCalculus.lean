module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Priyanka Roy, Geetanjali Panda, "Expansion
   of Generalized Hukuhara Differentiable Interval Valued Function", arXiv:1902.10561,
   https://arxiv.org/abs/1902.10561. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1902_10561.Preliminaries
public import PaperLib.Analysis.IntervalCalculus.Multivariate

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Partial gH-Derivatives, Theorem 3.1, and Definition 5

This module formalizes Theorem 3.1 and Definition 5 from Section 3 (`main.tex`, lines 266–401)
of Priyanka Roy and Geetanjali Panda,
*"Expansion of Generalized Hukuhara Differentiable Interval Valued Function"*, `arXiv:1902.10561`.
Composite differentiation (Theorem 3.2, Corollary 3.3, Note 2) lives in `CompositeChainRule.lean`,
and second-order partial gH-derivatives and Example 1 live in `SecondOrderHessian.lean`.

## Main declarations

* `thm3_1_part1`, `thm3_1_part1_eq`, `thm3_1_part2a_counterexample`, `thm3_1_part2a_repaired`,
  `thm3_1_part2b_increasing`, `thm3_1_part2b_decreasing`: endpoint characterizations of partial
  gH-derivatives under non-$\mu$-monotonicity and local $\mu$-monotonicity (Theorem 3.1).
* `IsOsunaGHDiffAt`, `HasGHErrorFunctionAt`, `hasGHErrorFunctionAt_iff_hasMarkovFDerivAt`,
  `IsEndpointC1On.isOsunaGHDiffAt`, `osunaGHDiffAt_not_implies_hasGHErrorFunctionAt`:
  Osuna-G\'omez et al.\ $C^1$-partial gH-differentiability versus error-function
  gH-differentiability (Definition 5, Eqs. (7)–(8)).

## Source correspondence

* `main.tex` (`arXiv:1902.10561`):
  * Theorem 3.1 (`main.tex:266-286`) -> `thm3_1_part1`, `thm3_1_part2a_counterexample`,
    `thm3_1_part2a_repaired`, `thm3_1_part2b_increasing`, `thm3_1_part2b_decreasing`
  * Definition 5 (`main.tex:391-401`, Eqs. (7)–(8)) -> `IsOsunaGHDiffAt`, `HasGHErrorFunctionAt`,
    `hasGHErrorFunctionAt_iff_hasMarkovFDerivAt`, `osunaGHDiffAt_not_implies_hasGHErrorFunctionAt`

## Formalization Notes

* Theorem 3.1(2)(a) (`main.tex`, line 273) prints
  $(\partial \overline{f}/\partial x_i)_- = (\partial \overline{f}/\partial x_i)_+$ instead of
  the cross-endpoint identity
  $(\partial \underline{f}/\partial x_i)_- = (\partial \overline{f}/\partial x_i)_+$ and
  $(\partial \overline{f}/\partial x_i)_- = (\partial \underline{f}/\partial x_i)_+$; see
  `thm3_1_part2a_counterexample` and `thm3_1_part2a_repaired`.
* Definition 5 (`main.tex`, lines 394–401) asserts that continuity of all partial gH-derivatives
  (`IsOsunaGHDiffAt`) implies the error-function remainder representation (7)–(8)
  (`HasGHErrorFunctionAt`); see `osunaGHDiffAt_not_implies_hasGHErrorFunctionAt`.
-/

public section

open Filter Set Topology NonemptyInterval
open scoped IntervalCalculus

namespace Papers.arxiv_1902_10561

private lemma tendsto_coordShift_quotient {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ} {g : NonemptyInterval ℝ}
    {i : Fin n} {x : EuclideanSpace ℝ (Fin n)} (hg : HasIntervalPartialDerivAt F g i x) :
    Tendsto (fun t : ℝ ↦ t⁻¹ • markovSub (F (coordShift x i t)) (F x)) (𝓝[≠] 0) (𝓝 g) := by
  rw [hasIntervalPartialDerivAt_def, hasMarkovLineDerivAt_def,
    hasMarkovDerivAt_iff_tendsto_add_zero] at hg
  refine hg.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t _
  simp [coordShift_def]

private lemma smul_markovSub_quotient_eq_unordered {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : t ≠ 0) :
    t⁻¹ • markovSub (F (coordShift x i t)) (F x) =
      unordered (slope (fun s : ℝ ↦ (F (coordShift x i s)).fst) 0 t)
        (slope (fun s : ℝ ↦ (F (coordShift x i s)).snd) 0 t) := by
  have h0 : coordShift x i 0 = x := coordShift_zero x i
  simp only [slope_def_field, sub_zero, h0, div_eq_inv_mul, markovSub_def]
  rcases lt_or_gt_of_ne ht with hneg | hpos
  · rw [smul_of_nonpos (inv_nonpos.mpr hneg.le)]
    ext
    · simp only [fst_unordered, snd_unordered]
      rcases le_total ((F (coordShift x i t)).fst - (F x).fst)
          ((F (coordShift x i t)).snd - (F x).snd) with h | h
      · rw [max_eq_right h, min_eq_right (mul_le_mul_of_nonpos_left h (inv_nonpos.mpr hneg.le))]
      · rw [max_eq_left h, min_eq_left (mul_le_mul_of_nonpos_left h (inv_nonpos.mpr hneg.le))]
    · simp only [fst_unordered, snd_unordered]
      rcases le_total ((F (coordShift x i t)).fst - (F x).fst)
          ((F (coordShift x i t)).snd - (F x).snd) with h | h
      · rw [min_eq_left h, max_eq_left (mul_le_mul_of_nonpos_left h (inv_nonpos.mpr hneg.le))]
      · rw [min_eq_right h, max_eq_right (mul_le_mul_of_nonpos_left h (inv_nonpos.mpr hneg.le))]
  · rw [smul_of_nonneg (inv_nonneg.mpr hpos.le)]
    ext
    · simp only [fst_unordered]
      rcases le_total ((F (coordShift x i t)).fst - (F x).fst)
          ((F (coordShift x i t)).snd - (F x).snd) with h | h
      · rw [min_eq_left h, min_eq_left (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hpos.le))]
      · rw [min_eq_right h, min_eq_right (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hpos.le))]
    · simp only [snd_unordered]
      rcases le_total ((F (coordShift x i t)).fst - (F x).fst)
          ((F (coordShift x i t)).snd - (F x).snd) with h | h
      · rw [max_eq_right h, max_eq_right (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hpos.le))]
      · rw [max_eq_left h, max_eq_left (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hpos.le))]

/-! ### Theorem 3.1: Partial gH-derivatives and $\mu$-monotonicity -/

/-- **Theorem 3.1(1) (`main.tex`, lines 269–270)**: if both endpoint functions
$\underline{f}$ and $\overline{f}$ admit partial derivatives with respect to $x_i$ at $x$, then
$\frac{\partial \hat{f}(x)}{\partial x_i}$ exists and equals
$\left[\frac{\partial \underline{f}(x)}{\partial x_i} \vee
\frac{\partial \overline{f}(x)}{\partial x_i}\right]$. -/
theorem thm3_1_part1 {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {i : Fin n} {x : EuclideanSpace ℝ (Fin n)} {d₁ d₂ : ℝ}
    (hfst : HasDerivAt (fun t : ℝ ↦ (F (coordShift x i t)).fst) d₁ 0)
    (hsnd : HasDerivAt (fun t : ℝ ↦ (F (coordShift x i t)).snd) d₂ 0) :
    HasIntervalPartialDerivAt F (unordered d₁ d₂) i x :=
  HasMarkovDerivAt.of_endpoints hfst hsnd

/-- Value form of **Theorem 3.1(1)**: `intervalPartialDeriv F i x = unordered d₁ d₂`. -/
theorem thm3_1_part1_eq {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {i : Fin n} {x : EuclideanSpace ℝ (Fin n)} {d₁ d₂ : ℝ}
    (hfst : HasDerivAt (fun t : ℝ ↦ (F (coordShift x i t)).fst) d₁ 0)
    (hsnd : HasDerivAt (fun t : ℝ ↦ (F (coordShift x i t)).snd) d₂ 0) :
    intervalPartialDeriv F i x = unordered d₁ d₂ :=
  (thm3_1_part1 hfst hsnd).intervalPartialDeriv

/-- **Counterexample to Theorem 3.1(2)(a) (`main.tex`, line 273)**: for
$\hat{f}(x) = x_0 \cdot [0, 1]$ on $\mathbb{R}^1$ at $x = 0$, $\hat{f}$ is non-$\mu$-monotonic
at $0$ (with spread $|x_0|$), $\frac{\partial \hat{f}(0)}{\partial x_0} = [0, 1]$ exists, and all
four lateral endpoint derivatives exist with $(\partial \underline{f}/\partial x_0)_- = 1$,
$(\partial \underline{f}/\partial x_0)_+ = 0$, $(\partial \overline{f}/\partial x_0)_- = 0$, and
$(\partial \overline{f}/\partial x_0)_+ = 1$. Thus the paper's stated equality
$(\partial \overline{f}/\partial x_i)_- = (\partial \overline{f}/\partial x_i)_+$
fails ($0 \ne 1$). -/
theorem thm3_1_part2a_counterexample :
    ∃ (F : EuclideanSpace ℝ (Fin 1) → NonemptyInterval ℝ) (g : NonemptyInterval ℝ)
      (x : EuclideanSpace ℝ (Fin 1)) (d_fst_minus d_fst_plus d_snd_minus d_snd_plus : ℝ),
      HasIntervalPartialDerivAt F g 0 x ∧
      IsNonMuMonotonicAt F 0 x ∧
      (∃ Ω ∈ 𝓝 x,
        (IsCompMuIncreasingOn F 0 {y ∈ Ω | y 0 ≤ x 0} ∧
          IsCompMuDecreasingOn F 0 {y ∈ Ω | x 0 ≤ y 0}) ∨
        (IsCompMuDecreasingOn F 0 {y ∈ Ω | y 0 ≤ x 0} ∧
          IsCompMuIncreasingOn F 0 {y ∈ Ω | x 0 ≤ y 0})) ∧
      HasDerivWithinAt (fun t : ℝ ↦ (F (coordShift x 0 t)).fst) d_fst_minus (Iio 0) 0 ∧
      HasDerivWithinAt (fun t : ℝ ↦ (F (coordShift x 0 t)).fst) d_fst_plus (Ioi 0) 0 ∧
      HasDerivWithinAt (fun t : ℝ ↦ (F (coordShift x 0 t)).snd) d_snd_minus (Iio 0) 0 ∧
      HasDerivWithinAt (fun t : ℝ ↦ (F (coordShift x 0 t)).snd) d_snd_plus (Ioi 0) 0 ∧
      d_snd_minus ≠ d_snd_plus := by
  let a : NonemptyInterval ℝ := ⟨(0, 1), zero_le_one⟩
  let F : EuclideanSpace ℝ (Fin 1) → NonemptyInterval ℝ := fun y ↦ (y 0) • a
  let x : EuclideanSpace ℝ (Fin 1) := 0
  have hline : ∀ t : ℝ, F (coordShift x 0 t) = t • a := fun t ↦ by simp [F, x, coordShift_def]
  have hpart : HasIntervalPartialDerivAt F a 0 x := by
    rw [hasIntervalPartialDerivAt_def, hasMarkovLineDerivAt_def,
      hasMarkovDerivAt_iff_tendsto_add_zero]
    refine (tendsto_const_nhds (x := a)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    have hshift : x + (0 + t) • EuclideanSpace.single 0 1 = coordShift x 0 t := by
      simp [x, coordShift_def]
    have h0 : x + (0 : ℝ) • EuclideanSpace.single 0 1 = x := by simp
    have hFx : F x = 0 := by simp [F, x]
    rw [hshift, hline t, h0, hFx, markovSub_zero, ← mul_smul_real, inv_mul_cancel₀ ht, one_smul]
  have hnonmon : IsNonMuMonotonicAt F 0 x := by
    rw [isNonMuMonotonicAt_iff]
    right
    have ha_sp : intervalSpread a = 1 := by norm_num [intervalSpread_def, a]
    have hFx : intervalSpread (F x) = 0 := by simp [F, x]
    refine ⟨?_, ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with h hh
      have hhlt : h < 0 := hh
      rw [hline h, hFx, intervalSpread_smul, ha_sp]; positivity
    · filter_upwards [self_mem_nhdsWithin] with h hh
      have hhgt : 0 < h := hh
      rw [hline h, hFx, intervalSpread_smul, ha_sp]; positivity
  have hhalf : ∃ Ω ∈ 𝓝 x,
      (IsCompMuIncreasingOn F 0 {y ∈ Ω | y 0 ≤ x 0} ∧
        IsCompMuDecreasingOn F 0 {y ∈ Ω | x 0 ≤ y 0}) ∨
      (IsCompMuDecreasingOn F 0 {y ∈ Ω | y 0 ≤ x 0} ∧
        IsCompMuIncreasingOn F 0 {y ∈ Ω | x 0 ≤ y 0}) := by
    have ha_sp : intervalSpread a = 1 := by norm_num [intervalSpread_def, a]
    refine ⟨univ, univ_mem, Or.inr ⟨?_, ?_⟩⟩
    · rw [isCompMuDecreasingOn_iff]
      intro y h hy hyh hh
      have hy0 : y 0 ≤ 0 := by simpa [x] using hy.2
      have hyh0 : y 0 + h ≤ 0 := by simpa [x, coordShift_apply_same] using hyh.2
      simp only [F, intervalSpread_smul, ha_sp, mul_one, coordShift_apply_same]
      rw [abs_of_nonpos hyh0, abs_of_nonpos hy0]
      linarith
    · rw [isCompMuIncreasingOn_iff]
      intro y h hy hyh hh
      have hy0 : 0 ≤ y 0 := by simpa [x] using hy.2
      have hyh0 : 0 ≤ y 0 + h := by linarith
      simp only [F, intervalSpread_smul, ha_sp, mul_one, coordShift_apply_same]
      rw [abs_of_nonneg hy0, abs_of_nonneg hyh0]
      linarith
  have hfst_m : HasDerivWithinAt (fun t : ℝ ↦ (F (coordShift x 0 t)).fst) 1 (Iio 0) 0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    refine (tendsto_const_nhds (x := (1 : ℝ))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    replace ht : t < 0 := ht.1
    rw [slope_def_field, coordShift_zero, show (F x).fst = 0 by simp [F, x], sub_zero, sub_zero,
      hline t, smul_of_nonpos ht.le]
    dsimp [a]; rw [mul_one, div_self ht.ne]
  have hfst_p : HasDerivWithinAt (fun t : ℝ ↦ (F (coordShift x 0 t)).fst) 0 (Ioi 0) 0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    replace ht : 0 < t := ht.1
    rw [slope_def_field, coordShift_zero, show (F x).fst = 0 by simp [F, x], sub_zero, sub_zero,
      hline t, smul_of_nonneg ht.le]
    dsimp [a]; simp
  have hsnd_m : HasDerivWithinAt (fun t : ℝ ↦ (F (coordShift x 0 t)).snd) 0 (Iio 0) 0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    replace ht : t < 0 := ht.1
    rw [slope_def_field, coordShift_zero, show (F x).snd = 0 by simp [F, x], sub_zero, sub_zero,
      hline t, smul_of_nonpos ht.le]
    dsimp [a]; simp
  have hsnd_p : HasDerivWithinAt (fun t : ℝ ↦ (F (coordShift x 0 t)).snd) 1 (Ioi 0) 0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    refine (tendsto_const_nhds (x := (1 : ℝ))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    replace ht : 0 < t := ht.1
    rw [slope_def_field, coordShift_zero, show (F x).snd = 0 by simp [F, x], sub_zero, sub_zero,
      hline t, smul_of_nonneg ht.le]
    dsimp [a]; rw [mul_one, div_self ht.ne']
  exact ⟨F, a, x, 1, 0, 0, 1, hpart, hnonmon, hhalf, hfst_m, hfst_p, hsnd_m, hsnd_p, zero_ne_one⟩

/-- **Repaired Theorem 3.1(2)(a)**: if $\frac{\partial \hat{f}(x)}{\partial x_i} = \hat{g}$
exists, $\hat{f}$ is non-$\mu$-monotonic at $x$ with respect to $x_i$, and all four lateral
endpoint derivatives exist, then the lateral derivatives satisfy the cross-matching identities
$(\partial \underline{f}/\partial x_i)_- = (\partial \overline{f}/\partial x_i)_+$ and
$(\partial \overline{f}/\partial x_i)_- = (\partial \underline{f}/\partial x_i)_+$, and
$\hat{g} = [(\partial \underline{f}/\partial x_i)_- \vee (\partial \overline{f}/\partial x_i)_-]
= [(\partial \underline{f}/\partial x_i)_+ \vee (\partial \overline{f}/\partial x_i)_+]$. -/
theorem thm3_1_part2a_repaired {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {g : NonemptyInterval ℝ} {i : Fin n} {x : EuclideanSpace ℝ (Fin n)}
    {d_fst_minus d_fst_plus d_snd_minus d_snd_plus : ℝ}
    (hg : HasIntervalPartialDerivAt F g i x)
    (hnonmon : IsNonMuMonotonicAt F i x)
    (hfst_m : HasDerivWithinAt (fun t : ℝ ↦ (F (coordShift x i t)).fst) d_fst_minus (Iio 0) 0)
    (hfst_p : HasDerivWithinAt (fun t : ℝ ↦ (F (coordShift x i t)).fst) d_fst_plus (Ioi 0) 0)
    (hsnd_m : HasDerivWithinAt (fun t : ℝ ↦ (F (coordShift x i t)).snd) d_snd_minus (Iio 0) 0)
    (hsnd_p : HasDerivWithinAt (fun t : ℝ ↦ (F (coordShift x i t)).snd) d_snd_plus (Ioi 0) 0) :
    d_fst_minus = d_snd_plus ∧ d_snd_minus = d_fst_plus ∧
      g = unordered d_fst_minus d_snd_minus ∧ g = unordered d_fst_plus d_snd_plus := by
  have hlim := tendsto_coordShift_quotient hg
  have hIio : (Iio (0 : ℝ) \ {0}) = Iio 0 := sdiff_singleton_eq_self (lt_irrefl 0)
  have hIoi : (Ioi (0 : ℝ) \ {0}) = Ioi 0 := sdiff_singleton_eq_self (lt_irrefl 0)
  have hm_lim : Tendsto
      (fun t : ℝ ↦ unordered (slope (fun s ↦ (F (coordShift x i s)).fst) 0 t)
        (slope (fun s ↦ (F (coordShift x i s)).snd) 0 t)) (𝓝[<] 0) (𝓝 g) :=
    (hlim.mono_left (nhdsLT_le_nhdsNE 0)).congr'
      (Eventually.mono self_mem_nhdsWithin fun t ht ↦
        smul_markovSub_quotient_eq_unordered F i x (ne_of_lt ht))
  have hp_lim : Tendsto
      (fun t : ℝ ↦ unordered (slope (fun s ↦ (F (coordShift x i s)).fst) 0 t)
        (slope (fun s ↦ (F (coordShift x i s)).snd) 0 t)) (𝓝[>] 0) (𝓝 g) :=
    (hlim.mono_left (nhdsGT_le_nhdsNE 0)).congr'
      (Eventually.mono self_mem_nhdsWithin fun t ht ↦
        smul_markovSub_quotient_eq_unordered F i x (ne_of_gt ht))
  have hfm_tend : Tendsto (slope (fun s ↦ (F (coordShift x i s)).fst) 0) (𝓝[<] 0)
      (𝓝 d_fst_minus) := by
    simpa only [hIio] using hasDerivWithinAt_iff_tendsto_slope.mp hfst_m
  have hsm_tend : Tendsto (slope (fun s ↦ (F (coordShift x i s)).snd) 0) (𝓝[<] 0)
      (𝓝 d_snd_minus) := by
    simpa only [hIio] using hasDerivWithinAt_iff_tendsto_slope.mp hsnd_m
  have hfp_tend : Tendsto (slope (fun s ↦ (F (coordShift x i s)).fst) 0) (𝓝[>] 0)
      (𝓝 d_fst_plus) := by
    simpa only [hIoi] using hasDerivWithinAt_iff_tendsto_slope.mp hfst_p
  have hsp_tend : Tendsto (slope (fun s ↦ (F (coordShift x i s)).snd) 0) (𝓝[>] 0)
      (𝓝 d_snd_plus) := by
    simpa only [hIoi] using hasDerivWithinAt_iff_tendsto_slope.mp hsnd_p
  have hm_slope : Tendsto
      (fun t : ℝ ↦ unordered (slope (fun s ↦ (F (coordShift x i s)).fst) 0 t)
        (slope (fun s ↦ (F (coordShift x i s)).snd) 0 t))
      (𝓝[<] 0) (𝓝 (unordered d_fst_minus d_snd_minus)) :=
    (continuous_unordered.tendsto _).comp (hfm_tend.prodMk_nhds hsm_tend)
  have hp_slope : Tendsto
      (fun t : ℝ ↦ unordered (slope (fun s ↦ (F (coordShift x i s)).fst) 0 t)
        (slope (fun s ↦ (F (coordShift x i s)).snd) 0 t))
      (𝓝[>] 0) (𝓝 (unordered d_fst_plus d_snd_plus)) :=
    (continuous_unordered.tendsto _).comp (hfp_tend.prodMk_nhds hsp_tend)
  have hgm : g = unordered d_fst_minus d_snd_minus := tendsto_nhds_unique hm_lim hm_slope
  have hgp : g = unordered d_fst_plus d_snd_plus := tendsto_nhds_unique hp_lim hp_slope
  rw [isNonMuMonotonicAt_iff] at hnonmon
  rcases hnonmon with ⟨hdec_m, hdec_p⟩ | ⟨hinc_m, hinc_p⟩
  · have hle_m : d_fst_minus ≤ d_snd_minus := by
      refine le_of_tendsto_of_tendsto hfm_tend hsm_tend ?_
      filter_upwards [hdec_m, self_mem_nhdsWithin] with t hsp ht
      replace ht : t < 0 := ht
      simp only [slope_def_field, coordShift_zero, sub_zero, intervalSpread_def] at hsp ⊢
      exact div_le_div_of_nonpos_of_le ht.le (by linarith)
    have hle_p : d_snd_plus ≤ d_fst_plus := by
      refine le_of_tendsto_of_tendsto hsp_tend hfp_tend ?_
      filter_upwards [hdec_p, self_mem_nhdsWithin] with t hsp ht
      replace ht : 0 < t := ht
      simp only [slope_def_field, coordShift_zero, sub_zero, intervalSpread_def] at hsp ⊢
      exact div_le_div_of_nonneg_right (by linarith) ht.le
    have heq := (hgm.trans (unordered_of_le hle_m)).symm.trans (hgp.trans (unordered_of_ge hle_p))
    exact ⟨congrArg (fun a : NonemptyInterval ℝ ↦ a.fst) heq,
      congrArg (fun a : NonemptyInterval ℝ ↦ a.snd) heq, hgm, hgp⟩
  · have hle_m : d_snd_minus ≤ d_fst_minus := by
      refine le_of_tendsto_of_tendsto hsm_tend hfm_tend ?_
      filter_upwards [hinc_m, self_mem_nhdsWithin] with t hsp ht
      replace ht : t < 0 := ht
      simp only [slope_def_field, coordShift_zero, sub_zero, intervalSpread_def] at hsp ⊢
      exact div_le_div_of_nonpos_of_le ht.le (by linarith)
    have hle_p : d_fst_plus ≤ d_snd_plus := by
      refine le_of_tendsto_of_tendsto hfp_tend hsp_tend ?_
      filter_upwards [hinc_p, self_mem_nhdsWithin] with t hsp ht
      replace ht : 0 < t := ht
      simp only [slope_def_field, coordShift_zero, sub_zero, intervalSpread_def] at hsp ⊢
      exact div_le_div_of_nonneg_right (by linarith) ht.le
    have heq := (hgm.trans (unordered_of_ge hle_m)).symm.trans (hgp.trans (unordered_of_le hle_p))
    exact ⟨congrArg (fun a : NonemptyInterval ℝ ↦ a.snd) heq,
      congrArg (fun a : NonemptyInterval ℝ ↦ a.fst) heq, hgm, hgp⟩

/-- **Theorem 3.1(2)(b) ($\mu$-increasing case, lines 280–284)**: if
$\frac{\partial \hat{f}(x)}{\partial x_i} = \hat{g}$ exists and $\hat{f}$ is componentwise
$\mu$-increasing with respect to $x_i$ on a neighborhood $\Omega \in \mathcal{N} x$, then both
endpoint functions $\underline{f}$ and $\overline{f}$ admit partial derivatives at $x$ with
$\frac{\partial \underline{f}(x)}{\partial x_i} = \underline{g}$ and
$\frac{\partial \overline{f}(x)}{\partial x_i} = \overline{g}$. -/
theorem thm3_1_part2b_increasing {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {g : NonemptyInterval ℝ} {i : Fin n} {x : EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : Ω ∈ 𝓝 x)
    (hg : HasIntervalPartialDerivAt F g i x)
    (hinc : IsCompMuIncreasingOn F i Ω) :
    HasDerivAt (fun t : ℝ ↦ (F (coordShift x i t)).fst) g.fst 0 ∧
      HasDerivAt (fun t : ℝ ↦ (F (coordShift x i t)).snd) g.snd 0 := by
  rw [isCompMuIncreasingOn_iff] at hinc
  have hx : x ∈ Ω := mem_of_mem_nhds hΩ
  have hcont : Continuous (fun t : ℝ ↦ coordShift x i t) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hev_mem : ∀ᶠ t : ℝ in 𝓝 0, coordShift x i t ∈ Ω :=
    (hcont.tendsto' 0 x (coordShift_zero x i)) hΩ
  have hlim := tendsto_coordShift_quotient hg
  have hev_quot : ∀ᶠ t : ℝ in 𝓝[≠] 0,
      slope (fun s : ℝ ↦ (F (coordShift x i s)).fst) 0 t =
        (t⁻¹ • markovSub (F (coordShift x i t)) (F x)).fst ∧
      slope (fun s : ℝ ↦ (F (coordShift x i s)).snd) 0 t =
        (t⁻¹ • markovSub (F (coordShift x i t)) (F x)).snd := by
    filter_upwards [nhdsWithin_le_nhds hev_mem, self_mem_nhdsWithin] with t ht (ht0 : t ≠ 0)
    rw [smul_markovSub_quotient_eq_unordered F i x ht0]
    have hle : slope (fun s : ℝ ↦ (F (coordShift x i s)).fst) 0 t ≤
        slope (fun s : ℝ ↦ (F (coordShift x i s)).snd) 0 t := by
      simp only [slope_def_field, coordShift_zero, sub_zero]
      rcases lt_or_gt_of_ne ht0 with hneg | hpos
      · have hshift_back : coordShift (coordShift x i t) i (-t) = x := by
          simp [coordShift_def, _root_.neg_smul]
        have hmem_back : coordShift (coordShift x i t) i (-t) ∈ Ω := by rwa [hshift_back]
        have hsp := hinc ht hmem_back (neg_pos.mpr hneg)
        rw [hshift_back, intervalSpread_def, intervalSpread_def] at hsp
        exact div_le_div_of_nonpos_of_le hneg.le (by linarith)
      · have hsp := hinc hx ht hpos
        rw [intervalSpread_def, intervalSpread_def] at hsp
        exact div_le_div_of_nonneg_right (by linarith) hpos.le
    rw [unordered_of_le hle]; exact ⟨rfl, rfl⟩
  rw [hasDerivAt_iff_tendsto_slope, hasDerivAt_iff_tendsto_slope]
  refine ⟨((continuous_fst.tendsto g).comp hlim).congr' (hev_quot.mono fun _ h ↦ h.1.symm),
    ((continuous_snd.tendsto g).comp hlim).congr' (hev_quot.mono fun _ h ↦ h.2.symm)⟩

/-- **Theorem 3.1(2)(b) ($\mu$-decreasing case, lines 280–284)**: if
$\frac{\partial \hat{f}(x)}{\partial x_i} = \hat{g}$ exists and $\hat{f}$ is componentwise
$\mu$-decreasing with respect to $x_i$ on a neighborhood $\Omega \in \mathcal{N} x$, then both
endpoint functions $\underline{f}$ and $\overline{f}$ admit partial derivatives at $x$ with
$\frac{\partial \underline{f}(x)}{\partial x_i} = \overline{g}$ and
$\frac{\partial \overline{f}(x)}{\partial x_i} = \underline{g}$. -/
theorem thm3_1_part2b_decreasing {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {g : NonemptyInterval ℝ} {i : Fin n} {x : EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : Ω ∈ 𝓝 x)
    (hg : HasIntervalPartialDerivAt F g i x)
    (hdec : IsCompMuDecreasingOn F i Ω) :
    HasDerivAt (fun t : ℝ ↦ (F (coordShift x i t)).fst) g.snd 0 ∧
      HasDerivAt (fun t : ℝ ↦ (F (coordShift x i t)).snd) g.fst 0 := by
  rw [isCompMuDecreasingOn_iff] at hdec
  have hx : x ∈ Ω := mem_of_mem_nhds hΩ
  have hcont : Continuous (fun t : ℝ ↦ coordShift x i t) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hev_mem : ∀ᶠ t : ℝ in 𝓝 0, coordShift x i t ∈ Ω :=
    (hcont.tendsto' 0 x (coordShift_zero x i)) hΩ
  have hlim := tendsto_coordShift_quotient hg
  have hev_quot : ∀ᶠ t : ℝ in 𝓝[≠] 0,
      slope (fun s : ℝ ↦ (F (coordShift x i s)).fst) 0 t =
        (t⁻¹ • markovSub (F (coordShift x i t)) (F x)).snd ∧
      slope (fun s : ℝ ↦ (F (coordShift x i s)).snd) 0 t =
        (t⁻¹ • markovSub (F (coordShift x i t)) (F x)).fst := by
    filter_upwards [nhdsWithin_le_nhds hev_mem, self_mem_nhdsWithin] with t ht (ht0 : t ≠ 0)
    rw [smul_markovSub_quotient_eq_unordered F i x ht0]
    have hle : slope (fun s : ℝ ↦ (F (coordShift x i s)).snd) 0 t ≤
        slope (fun s : ℝ ↦ (F (coordShift x i s)).fst) 0 t := by
      simp only [slope_def_field, coordShift_zero, sub_zero]
      rcases lt_or_gt_of_ne ht0 with hneg | hpos
      · have hshift_back : coordShift (coordShift x i t) i (-t) = x := by
          simp [coordShift_def, _root_.neg_smul]
        have hmem_back : coordShift (coordShift x i t) i (-t) ∈ Ω := by rwa [hshift_back]
        have hsp := hdec ht hmem_back (neg_pos.mpr hneg)
        rw [hshift_back, intervalSpread_def, intervalSpread_def] at hsp
        exact div_le_div_of_nonpos_of_le hneg.le (by linarith)
      · have hsp := hdec hx ht hpos
        rw [intervalSpread_def, intervalSpread_def] at hsp
        exact div_le_div_of_nonneg_right (by linarith) hpos.le
    rw [unordered_of_ge hle]; exact ⟨rfl, rfl⟩
  rw [hasDerivAt_iff_tendsto_slope, hasDerivAt_iff_tendsto_slope]
  refine ⟨((continuous_snd.tendsto g).comp hlim).congr' (hev_quot.mono fun _ h ↦ h.1.symm),
    ((continuous_fst.tendsto g).comp hlim).congr' (hev_quot.mono fun _ h ↦ h.2.symm)⟩

/-! ### Definition 5: Osuna-G\'omez et al.\ vs.\ error-function gH-differentiability -/

/-- **Osuna-G\'omez et al.\ gH-differentiability (line 392)**: all partial gH-derivatives of
$\hat{f}$ exist and are continuous in a neighborhood of $x \in \mathbb{R}^n$. -/
def IsOsunaGHDiffAt {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ U ∈ 𝓝 x, ∀ i : Fin n,
    (∀ y ∈ U, IntervalPartialDifferentiableAt F i y) ∧
    ContinuousOn (fun y ↦ intervalPartialDeriv F i y) U

/-- Equivalence characterizing `IsOsunaGHDiffAt`. -/
theorem isOsunaGHDiffAt_iff {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    IsOsunaGHDiffAt F x ↔
      ∃ U ∈ 𝓝 x, ∀ i : Fin n,
        (∀ y ∈ U, IntervalPartialDifferentiableAt F i y) ∧
        ContinuousOn (fun y ↦ intervalPartialDeriv F i y) U := Iff.rfl

/-- **Definition 5 (`main.tex`, Eqs. (7)–(8), lines 395–401)**: $\hat{f}$ is
gH-differentiable at $x$ via an interval error function $\hat{E}_x(h) \to \hat{0}$ if all partial
gH-derivatives exist at $x$ and near $h = 0$ either
$\hat{f}(x + h) \ominus_{gH} \hat{f}(x) = \sum_i h_i \frac{\partial \hat{f}(x)}{\partial x_i}
\oplus \|h\| \hat{E}_x(h)$ or
$(\hat{f}(x + h) \ominus_{gH} \hat{f}(x)) \oplus (-1)(\|h\| \hat{E}_x(h)) =
\sum_i h_i \frac{\partial \hat{f}(x)}{\partial x_i}$. -/
def HasGHErrorFunctionAt {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ i : Fin n, IntervalPartialDifferentiableAt F i x) ∧
    ∃ E : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ,
      Tendsto E (𝓝 0) (𝓝 0) ∧
      ∀ᶠ h in 𝓝 (0 : EuclideanSpace ℝ (Fin n)),
        markovSub (F (x + h)) (F x) =
          (∑ i : Fin n, h i • intervalPartialDeriv F i x) + ‖h‖ • E h ∨
        markovSub (F (x + h)) (F x) + (-1 : ℝ) • (‖h‖ • E h) =
          ∑ i : Fin n, h i • intervalPartialDeriv F i x

/-- Equivalence characterizing `HasGHErrorFunctionAt`. -/
theorem hasGHErrorFunctionAt_iff {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasGHErrorFunctionAt F x ↔
      (∀ i : Fin n, IntervalPartialDifferentiableAt F i x) ∧
        ∃ E : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ,
          Tendsto E (𝓝 0) (𝓝 0) ∧
          ∀ᶠ h in 𝓝 (0 : EuclideanSpace ℝ (Fin n)),
            markovSub (F (x + h)) (F x) =
              (∑ i : Fin n, h i • intervalPartialDeriv F i x) + ‖h‖ • E h ∨
            markovSub (F (x + h)) (F x) + (-1 : ℝ) • (‖h‖ • E h) =
              ∑ i : Fin n, h i • intervalPartialDeriv F i x := Iff.rfl

/-- **Equivalence with metric Markov--Fr\'echet differentiability**: `HasGHErrorFunctionAt F x`
is equivalent to `HasMarkovFDerivAt F (intervalGrad F x) x`. -/
theorem hasGHErrorFunctionAt_iff_hasMarkovFDerivAt {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    HasGHErrorFunctionAt F x ↔ HasMarkovFDerivAt F (intervalGrad F x) x := by
  constructor
  · rintro ⟨hpart, E, hE, hev⟩
    refine ⟨fun i ↦ (hpart i).hasIntervalPartialDerivAt, ?_⟩
    have hnorm : Tendsto (fun h : EuclideanSpace ℝ (Fin n) ↦ ‖E h‖) (𝓝 0) (𝓝 0) := by
      have hcont : Continuous (fun a : NonemptyInterval ℝ ↦ ‖a‖) := by
        rw [show (fun a : NonemptyInterval ℝ ↦ ‖a‖) = fun a ↦ dist a 0 from
          funext norm_eq_dist_zero]
        exact continuous_id.dist continuous_const
      simpa only [Function.comp_def, norm_zero] using (hcont.tendsto 0).comp hE
    refine (hnorm.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with h hh (hh0 : h ≠ 0)
    have hsub := (markovSub_eq_iff _ _ _).mpr hh
    rw [← norm_markovSub]
    simp only [intervalGrad_apply]
    rw [hsub, NonemptyInterval.norm_smul, abs_norm, ← mul_assoc,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hh0), one_mul]
  · intro hg
    refine ⟨fun i ↦ ⟨intervalGrad F x i, hg.1 i⟩,
      fun h ↦ ‖h‖⁻¹ • markovSub (markovSub (F (x + h)) (F x))
        (∑ i : Fin n, h i • intervalPartialDeriv F i x), ?_, ?_⟩
    · rw [Metric.tendsto_nhds]
      intro ε hε
      have hev := Metric.tendsto_nhds.mp hg.2 ε hε
      rw [eventually_nhdsWithin_iff] at hev
      filter_upwards [hev] with h hh
      by_cases hh0 : h = 0
      · subst hh0; simpa using hε
      · have hlt := hh hh0
        have hnonneg : 0 ≤ ‖h‖⁻¹ *
            dist (markovSub (F (x + h)) (F x)) (∑ i : Fin n, h i • intervalGrad F x i) :=
          mul_nonneg (inv_nonneg.mpr (norm_nonneg h)) dist_nonneg
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at hlt
        rw [← norm_eq_dist_zero, NonemptyInterval.norm_smul, abs_inv, abs_norm, norm_markovSub]
        simpa only [intervalGrad_apply] using hlt
    · filter_upwards with h
      rw [← markovSub_eq_iff]
      by_cases hh0 : h = 0
      · subst hh0; simp
      · rw [← mul_smul_real, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hh0), one_smul]

/-- Any globally endpoint-$C^1$ interval function satisfies `IsOsunaGHDiffAt` everywhere. -/
theorem IsEndpointC1On.isOsunaGHDiffAt {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ} (hC1 : IsEndpointC1On F univ)
    (x : EuclideanSpace ℝ (Fin n)) :
    IsOsunaGHDiffAt F x :=
  ⟨univ, univ_mem, fun i ↦
    ⟨fun y _ ↦ ⟨_, (hC1.1 y (mem_univ y)).hasIntervalPartialDerivAt i⟩,
      hC1.continuousOn_intervalPartialDeriv i⟩⟩

/-- **Counterexample to Definition 5 transition (`main.tex`, lines 394–401)**:
$\hat{f}(x_1, x_2) = [0, (x_1 - x_2)^2 + 1]$ has globally continuous partial gH-derivatives
(`IsOsunaGHDiffAt F x₀` at $x_0 = (1, 0)$), yet fails `HasGHErrorFunctionAt F x₀`. -/
theorem osunaGHDiffAt_not_implies_hasGHErrorFunctionAt :
    ∃ (F : EuclideanSpace ℝ (Fin 2) → NonemptyInterval ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)),
      IsOsunaGHDiffAt F x₀ ∧ ¬ HasGHErrorFunctionAt F x₀ := by
  obtain ⟨F, x₀, _, hC1, _, _, hno_fderiv⟩ := not_hasMarkovFDerivAt_quadraticGap
  refine ⟨F, x₀, IsEndpointC1On.isOsunaGHDiffAt hC1 x₀, fun herr ↦ ?_⟩
  exact hno_fderiv ⟨intervalGrad F x₀, (hasGHErrorFunctionAt_iff_hasMarkovFDerivAt F x₀).mp herr⟩

end Papers.arxiv_1902_10561

module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
József Balogh, Wojciech Samotij, "An efficient container lemma", arXiv:1910.09208 (v2),
https://arxiv.org/abs/1910.09208. Original paper copyright (c) 2019 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_1910_09208.OneRoundAlgorithm

import Mathlib.Tactic
import Papers.arxiv_1910_09208.GeometricLemma

/-!
# The Key Single-Round Container Lemma

This module formalizes the main squared-norm drift estimate, the algorithm dichotomy analysis, and
the key single-round container lemma from Balogh and Samotij, *An efficient container lemma*
(`arXiv:1910.09208v2`):

1. **Main squared-norm estimate (Lemma 4.15)**: inductive bound
   `‖σ_α(Gstar^(j))‖² ≤ (1 + ε) σ² + a * (3 * Del_α(G')) / e(Gstar^(j))` along all steps `j ≤ J`
   of the one-round algorithm, combining the complete-hypergraph seed bound with the hypergraph
   convex-geometry step (`prop_geometry_hypergraph_mul`) and a two-regime quadratic analysis.
2. **Algorithm dichotomy analysis (Lemma 4.10)**: either the stopping iteration
   satisfies `J ≥ ε² / ((r + 1)² ‖σ_G‖²)` or the output `r`-uniform multi-hypergraph `Gstar` is
   nonempty and satisfies `‖σ_α(Gstar)‖ ≤ ‖σ_{alphaStar ε p α}(G)‖` (and squared form
   `lemma_analysis_sq`).
3. **The key lemma (Lemma 4.1)**: single-round container dichotomy producing disjoint
   fingerprint families `S'`, `S''` of subsets of size at most `⌈(2p/ε)|V|⌉`, fingerprint map `S`,
   container map `C`, and `r`-uniform hypergraph map `F` with mutual subset consistency.

## Main declarations

- `Papers.arxiv_1910_09208.lemma_main_estimate`: inductive squared-norm bound along the
  algorithm (Lemma 4.15).
- `Papers.arxiv_1910_09208.lemma_analysis_sq`,
  `Papers.arxiv_1910_09208.lemma_analysis`: single-round dichotomy (Lemma 4.10).
- `Papers.arxiv_1910_09208.lemma_key`: key single-round container lemma (Lemma 4.1).

## Implementation notes

As documented in `OneRoundAlgorithm.lean`, `algSigma` uses the unrelaxed pruning product
`σ := ((1 - ε)(1 - 2ε))⁻¹ ‖σ_α(G')‖`. Combining this with `lemma_many_edges_left_tight`
(`e(Gstar) ≥ 2(1 - 2ε) p e(G')`, whence `e(Gstar^(0)) ≤ (9/14) ε e(Gstar)` for `ε < 1/9`) yields
`(1 + (9/14)ε)² (1 + ε) / ((1 - ε)(1 - 2ε))² ≤ (1 + ε)^10` and
`(1 + (9/14)ε)² * 3 / (2(1 - 2ε)) ≤ 4` for all `ε ∈ (0, 1/9)`, proving Lemma 4.10 and
Lemma 4.1 verbatim across the entire range `ε ∈ (0, 1/(9r))` (and for all `p > 0`,
generalizing `p ∈ (0, 1)`).

## Source correspondence

- Lemma 4.15 / eq. (17) → `lemma_main_estimate`
- Lemma 4.10 → `lemma_analysis`, `lemma_analysis_sq`
- Lemma 4.1 → `lemma_key`

-/

public section

namespace Papers.arxiv_1910_09208

open Finset

/-! ### 1. Main Squared-Norm Estimate (Lemma 4.15) -/

section MainEstimate

private lemma hr_of_eps_lt {r : ℕ} {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1 / (9 * (r : ℝ))) :
    1 ≤ r := by
  by_contra h0
  have hr0 : r = 0 := by omega
  simp [hr0] at hε_lt
  linarith

private lemma eps_lt_one_ninth {r : ℕ} {ε : ℝ} (hε_pos : 0 < ε)
    (hε_lt : ε < 1 / (9 * (r : ℝ))) : ε < 1 / 9 := by
  have hr : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_of_eps_lt hε_pos hε_lt
  have hdiv : 1 / (9 * (r : ℝ)) ≤ 1 / 9 :=
    (one_div_le_one_div (by positivity) (by norm_num)).mpr (by linarith)
  linarith

private lemma case1_quad_bound {ε y σ : ℝ} (hε_pos : 0 < ε) (hε9 : ε < 1 / 9) (hy : 0 ≤ y) :
    let a := 25 / ε ^ 2
    (3 / a) * y ^ 2 - (σ - y) ^ 2 ≤ ε * σ ^ 2 := by
  intro a
  have ha_pos : 0 < a := by positivity
  have ha12 : 12 < a := by
    rw [show a = 25 / ε ^ 2 by rfl, lt_div_iff₀ (sq_pos_of_pos hε_pos)]
    nlinarith
  by_cases hy2 : y ≤ 2 * σ
  · have h1 : (3 / a) * y ^ 2 ≤ (12 / a) * σ ^ 2 := by
      have hy_sq : y ^ 2 ≤ 4 * σ ^ 2 := by
        calc y ^ 2 ≤ (2 * σ) ^ 2 := pow_le_pow_left₀ hy hy2 2
          _ = 4 * σ ^ 2 := by ring
      have h3a : 0 ≤ 3 / a := by positivity
      calc (3 / a) * y ^ 2 ≤ (3 / a) * (4 * σ ^ 2) := mul_le_mul_of_nonneg_left hy_sq h3a
        _ = (12 / a) * σ ^ 2 := by ring
    have h12 : 12 / a ≤ ε := by
      rw [div_le_iff₀ ha_pos, show a = 25 / ε ^ 2 by rfl]
      have heq : ε * (25 / ε ^ 2) = 25 / ε := by field_simp [ne_of_gt hε_pos]
      rw [heq, le_div_iff₀ hε_pos]
      nlinarith
    have h12_sq : (12 / a) * σ ^ 2 ≤ ε * σ ^ 2 := mul_le_mul_of_nonneg_right h12 (sq_nonneg σ)
    linarith [sq_nonneg (σ - y)]
  · push Not at hy2
    have hneg : (3 / a) * y ^ 2 - (σ - y) ^ 2 ≤ 0 := by
      have h34 : 3 / a ≤ 1 / 4 := by rw [div_le_div_iff₀ ha_pos (by norm_num)]; linarith
      have h14 : (3 / a) * y ^ 2 ≤ (1 / 4) * y ^ 2 :=
        mul_le_mul_of_nonneg_right h34 (sq_nonneg y)
      have hfac : 0 < (y / 2 - σ) * (3 * y / 2 - σ) :=
        mul_pos (by linarith) (by linarith)
      have hid : (σ - y) ^ 2 - (1 / 4) * y ^ 2 = (y / 2 - σ) * (3 * y / 2 - σ) := by ring
      linarith
    exact hneg.trans (mul_nonneg (le_of_lt hε_pos) (sq_nonneg σ))

private lemma case2_quad_bound {ε y σ : ℝ} (hε_pos : 0 < ε) (hε9 : ε < 1 / 9)
    (hy : 0 ≤ y) (hlow : (1 + ε) * σ ^ 2 ≤ y ^ 2) :
    let a := 25 / ε ^ 2
    (5 / a) * y ^ 2 ≤ (σ - y) ^ 2 := by
  intro a
  set s : ℝ := Real.sqrt (1 + ε)
  have hs_sq : s ^ 2 = 1 + ε := Real.sq_sqrt (by linarith)
  have hs_gt1 : 1 < s := by
    have hlt : 1 < 1 + ε := by linarith
    simpa using Real.sqrt_lt_sqrt zero_le_one hlt
  have hs_lt : s < 19 / 18 := by
    rw [show s = Real.sqrt (1 + ε) by rfl, Real.sqrt_lt' (by norm_num)]
    linarith
  have hsσ_le : s * σ ≤ y := by
    have hsq1 : (s * σ) ^ 2 ≤ y ^ 2 := by rw [mul_pow, hs_sq]; exact hlow
    have habs := Real.sqrt_le_sqrt hsq1
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq hy] at habs
    exact (le_abs_self _).trans habs
  have hdiff : (s - 1) * y ≤ s * (y - σ) := by nlinarith
  have hsq : ((s - 1) * y) ^ 2 ≤ (s * (y - σ)) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (by linarith) hy) hdiff 2
  have hpoly : (s + 1) ^ 2 * (1 + ε) ≤ 5 := by nlinarith
  have hmul : (s + 1) ^ 2 * (1 + ε) * ((s - 1) * y) ^ 2 ≤ 5 * (s * (y - σ)) ^ 2 := by
    calc (s + 1) ^ 2 * (1 + ε) * ((s - 1) * y) ^ 2
        ≤ 5 * ((s - 1) * y) ^ 2 := mul_le_mul_of_nonneg_right hpoly (sq_nonneg _)
      _ ≤ 5 * (s * (y - σ)) ^ 2 := mul_le_mul_of_nonneg_left hsq (by norm_num)
  have hlhs : (s + 1) ^ 2 * (1 + ε) * ((s - 1) * y) ^ 2 = (1 + ε) * ε ^ 2 * y ^ 2 := by
    calc (s + 1) ^ 2 * (1 + ε) * ((s - 1) * y) ^ 2
        = (s ^ 2 - 1) ^ 2 * (1 + ε) * y ^ 2 := by ring
      _ = (1 + ε) * ε ^ 2 * y ^ 2 := by rw [hs_sq]; ring
  have hrhs : 5 * (s * (y - σ)) ^ 2 = 5 * (1 + ε) * (σ - y) ^ 2 := by
    calc 5 * (s * (y - σ)) ^ 2 = 5 * s ^ 2 * (σ - y) ^ 2 := by ring
      _ = 5 * (1 + ε) * (σ - y) ^ 2 := by rw [hs_sq]
  have h5 : (5 / a) * y ^ 2 = ε ^ 2 / 5 * y ^ 2 := by
    rw [show a = 25 / ε ^ 2 by rfl]
    field_simp [ne_of_gt hε_pos]
    ring
  rw [h5]
  have hpos1 : (0 : ℝ) < 5 * (1 + ε) := by linarith
  have hle : (1 + ε) * ε ^ 2 * y ^ 2 ≤ 5 * (1 + ε) * (σ - y) ^ 2 := by linarith
  have hdiv : ε ^ 2 / 5 * y ^ 2 * (5 * (1 + ε)) ≤ (σ - y) ^ 2 * (5 * (1 + ε)) := by linarith
  exact le_of_mul_le_mul_right hdiv hpos1

private lemma main_estimate_step_algebra {ε Gj_e deg_v y σ Del normGvSq : ℝ}
    (hε_pos : 0 < ε) (hε9 : ε < 1 / 9) (hGj_pos : 0 < Gj_e) (hdeg_nn : 0 ≤ deg_v)
    (hdeg_le : deg_v ≤ ((25 / ε ^ 2) / 2) * Gj_e) (hy_nn : 0 ≤ y) (hDel_nn : 0 ≤ Del)
    (hih : y ^ 2 ≤ (1 + ε) * σ ^ 2 + (25 / ε ^ 2) * Del / Gj_e)
    (hgeom : (Gj_e + deg_v) * (normGvSq - σ ^ 2) ≤
      Gj_e * (y ^ 2 - σ ^ 2) +
        deg_v * ((3 / (25 / ε ^ 2)) * y ^ 2 - (σ - y) ^ 2 + Del / Gj_e)) :
    (Gj_e + deg_v) * (normGvSq - (1 + ε) * σ ^ 2) ≤ (25 / ε ^ 2) * Del := by
  set a : ℝ := 25 / ε ^ 2
  have ha_pos : 0 < a := by positivity
  by_cases hcase : y ^ 2 ≤ (1 + ε) * σ ^ 2 + (a / 2) * Del / Gj_e
  · have hq1 : (3 / a) * y ^ 2 - (σ - y) ^ 2 ≤ ε * σ ^ 2 :=
      case1_quad_bound hε_pos hε9 hy_nn
    have hterm1 : Gj_e * (y ^ 2 - σ ^ 2) ≤ Gj_e * (ε * σ ^ 2) + (a / 2) * Del := by
      have h1 := mul_le_mul_of_nonneg_left
        (show y ^ 2 - σ ^ 2 ≤ ε * σ ^ 2 + (a / 2) * Del / Gj_e by linarith) (le_of_lt hGj_pos)
      have heq : Gj_e * (ε * σ ^ 2 + (a / 2) * Del / Gj_e) =
          Gj_e * (ε * σ ^ 2) + (a / 2) * Del := by
        field_simp [ne_of_gt hGj_pos]
      rwa [heq] at h1
    have hterm2 : deg_v * ((3 / a) * y ^ 2 - (σ - y) ^ 2 + Del / Gj_e) ≤
        deg_v * (ε * σ ^ 2) + (a / 2) * Del := by
      have h1 : deg_v * ((3 / a) * y ^ 2 - (σ - y) ^ 2 + Del / Gj_e) ≤
          deg_v * (ε * σ ^ 2 + Del / Gj_e) :=
        mul_le_mul_of_nonneg_left (by linarith) hdeg_nn
      have h2 : deg_v * (Del / Gj_e) ≤ (a / 2) * Del := by
        have hmul := mul_le_mul_of_nonneg_right hdeg_le (div_nonneg hDel_nn (le_of_lt hGj_pos))
        have heq : (a / 2) * Gj_e * (Del / Gj_e) = (a / 2) * Del := by
          field_simp [ne_of_gt hGj_pos]
        linarith
      linarith
    linarith [hgeom.trans (add_le_add hterm1 hterm2)]
  · push Not at hcase
    have hlow : (1 + ε) * σ ^ 2 ≤ y ^ 2 := by
      have hnn : 0 ≤ (a / 2) * Del / Gj_e := by positivity
      linarith
    have hdel_lt : Del / Gj_e < (2 / a) * y ^ 2 := by
      have h1 : (a / 2) * (Del / Gj_e) < y ^ 2 := by
        have hnn : 0 ≤ (1 + ε) * σ ^ 2 := mul_nonneg (by linarith) (sq_nonneg σ)
        linarith [show (a / 2) * Del / Gj_e = (a / 2) * (Del / Gj_e) by ring]
      calc Del / Gj_e
          = (2 / a) * ((a / 2) * (Del / Gj_e)) := by field_simp [ne_of_gt ha_pos]
        _ < (2 / a) * y ^ 2 := mul_lt_mul_of_pos_left h1 (div_pos two_pos ha_pos)
    have hq2 : (5 / a) * y ^ 2 ≤ (σ - y) ^ 2 := case2_quad_bound hε_pos hε9 hy_nn hlow
    have hv_nonpos : deg_v * ((3 / a) * y ^ 2 - (σ - y) ^ 2 + Del / Gj_e) ≤ 0 := by
      refine mul_nonpos_of_nonneg_of_nonpos hdeg_nn ?_
      linarith [show (3 / a) * y ^ 2 + (2 / a) * y ^ 2 = (5 / a) * y ^ 2 by ring]
    have hih_mul : Gj_e * (y ^ 2 - σ ^ 2) ≤ Gj_e * (ε * σ ^ 2) + a * Del := by
      have h1 := mul_le_mul_of_nonneg_left
        (show y ^ 2 - σ ^ 2 ≤ ε * σ ^ 2 + a * Del / Gj_e by linarith) (le_of_lt hGj_pos)
      have heq : Gj_e * (ε * σ ^ 2 + a * Del / Gj_e) = Gj_e * (ε * σ ^ 2) + a * Del := by
        field_simp [ne_of_gt hGj_pos]
      rwa [heq] at h1
    have hdeg_sig : 0 ≤ deg_v * (ε * σ ^ 2) :=
      mul_nonneg hdeg_nn (mul_nonneg (le_of_lt hε_pos) (sq_nonneg σ))
    linarith

variable {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

private lemma main_estimate_base {G : UniformMultiHypergraph (r + 1) V} (hG : G.IsNonempty)
    {ε : ℝ} (hε_pos : 0 < ε) (α : Fin r → ℝ) (hα : ∀ t, 0 ≤ α t) :
    let G0 := algInitGstar hG hε_pos
    let a := 25 / ε ^ 2
    G0.weightedDegMeasureNormSq α ≤ (2 * a / (G0.numEdges : ℝ)) *
      (algScaledGraph hG hε_pos).hatDeltaWeighted α := by
  intro G0 a
  have hG'_ne := algScaledGraph_isNonempty hG hε_pos
  have hG0_ne := algInitGstar_isNonempty hG hε_pos
  have hG0_pos : (0 : ℝ) < (G0.numEdges : ℝ) := G0.numEdges_cast_pos hG0_ne
  have ha_pos : 0 < a := by positivity
  have hm_bound : (G0.numEdges : ℝ) / (2 * a) ≤ (algScaledGraph hG hε_pos).hatDelta 1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [algInitGstar_numEdges_le hG hε_pos]
  have hcoord : ∀ t : Fin r,
      (algScaledGraph hG hε_pos).hatDelta 1 * G0.degMeasureNormSq (t.1 + 1) ≤
        (algScaledGraph hG hε_pos).hatDelta (t.1 + 2) := by
    intro t
    have ht1 : t.1 + 1 ≤ r := Nat.succ_le_of_lt t.2
    have hG0_norm : G0.degMeasureNormSq (t.1 + 1) =
        ((Fintype.card V).choose (t.1 + 1) : ℝ)⁻¹ :=
      algInitGstar_degMeasureNormSq hG hε_pos ht1
    have hlink_le : ∀ v : V,
        ((algScaledGraph hG hε_pos).degMeasure1 v) ^ 2 * G0.degMeasureNormSq (t.1 + 1) ≤
          ((algScaledGraph hG hε_pos).degMeasure1 v) ^ 2 *
            ((algScaledGraph hG hε_pos).link v).degMeasureNormSq (t.1 + 1) := by
      intro v
      by_cases hv : (algScaledGraph hG hε_pos).vdeg v = 0
      · have hzero : (algScaledGraph hG hε_pos).degMeasure1 v = 0 := by
          rw [UniformMultiHypergraph.degMeasure1_eq, hv]; simp
        simp [hzero]
      · have hlv : ((algScaledGraph hG hε_pos).link v).IsNonempty := by
          rw [UniformMultiHypergraph.isNonempty_iff, UniformMultiHypergraph.numEdges_link]
          exact Nat.pos_of_ne_zero hv
        have hlow := (fact_codegree_measure_norm_bounds hlv ht1).1
        have hle : G0.degMeasureNormSq (t.1 + 1) ≤
            ((algScaledGraph hG hε_pos).link v).degMeasureNormSq (t.1 + 1) := by
          rw [hG0_norm, ← one_div]
          exact le_trans (le_max_left _ _) hlow
        exact mul_le_mul_of_nonneg_left hle (sq_nonneg _)
    have hsum_le : (algScaledGraph hG hε_pos).degMeasureNormSq 1 * G0.degMeasureNormSq (t.1 + 1) ≤
        (algScaledGraph hG hε_pos).degMeasureNormSq (t.1 + 2) / ((t.1 + 2 : ℕ) : ℝ) := by
      rw [UniformMultiHypergraph.degMeasureNormSq_one_eq_sum_univ, Finset.sum_mul,
        ← fact_codegree_measure_norm_square hG'_ne ht1]
      exact Finset.sum_le_sum fun v _ ↦ hlink_le v
    rw [UniformMultiHypergraph.hatDelta_def, UniformMultiHypergraph.hatDelta_def]
    simp only [Nat.cast_one, div_one]
    have hcoef_nn : 0 ≤ ((r + 1 : ℕ) : ℝ) * ((algScaledGraph hG hε_pos).numEdges : ℝ) := by
      positivity
    calc ((r + 1 : ℕ) : ℝ) * ((algScaledGraph hG hε_pos).numEdges : ℝ) *
          (algScaledGraph hG hε_pos).degMeasureNormSq 1 * G0.degMeasureNormSq (t.1 + 1)
        = ((r + 1 : ℕ) : ℝ) * ((algScaledGraph hG hε_pos).numEdges : ℝ) *
            ((algScaledGraph hG hε_pos).degMeasureNormSq 1 * G0.degMeasureNormSq (t.1 + 1)) := by
          ring
      _ ≤ ((r + 1 : ℕ) : ℝ) * ((algScaledGraph hG hε_pos).numEdges : ℝ) *
            ((algScaledGraph hG hε_pos).degMeasureNormSq (t.1 + 2) / ((t.1 + 2 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_le hcoef_nn
      _ = ((r + 1 : ℕ) : ℝ) / ((t.1 + 2 : ℕ) : ℝ) * ((algScaledGraph hG hε_pos).numEdges : ℝ) *
            (algScaledGraph hG hε_pos).degMeasureNormSq (t.1 + 2) := by ring
  rw [UniformMultiHypergraph.weightedDegMeasureNormSq_def,
    UniformMultiHypergraph.hatDeltaWeighted_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  have h1 : (G0.numEdges : ℝ) / (2 * a) * G0.degMeasureNormSq (t.1 + 1) ≤
      (algScaledGraph hG hε_pos).hatDelta (t.1 + 2) :=
    (mul_le_mul_of_nonneg_right hm_bound (G0.degMeasureNormSq_nonneg (t.1 + 1))).trans (hcoord t)
  have h2 : G0.degMeasureNormSq (t.1 + 1) ≤
      (2 * a / (G0.numEdges : ℝ)) * (algScaledGraph hG hε_pos).hatDelta (t.1 + 2) := by
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * a / (G0.numEdges : ℝ))
    have heq : 2 * a / (G0.numEdges : ℝ) * ((G0.numEdges : ℝ) / (2 * a) *
        G0.degMeasureNormSq (t.1 + 1)) = G0.degMeasureNormSq (t.1 + 1) := by
      field_simp [ne_of_gt hG0_pos, ne_of_gt ha_pos]
    rwa [heq] at hmul
  have h3 := mul_le_mul_of_nonneg_left h2 (hα t)
  linarith [show (2 * a / (G0.numEdges : ℝ)) *
      (α t * (algScaledGraph hG hε_pos).hatDelta (t.1 + 2)) =
      α t * ((2 * a / (G0.numEdges : ℝ)) * (algScaledGraph hG hε_pos).hatDelta (t.1 + 2)) by ring]

/-- Main squared-norm estimate (Lemma 4.15): for every `j ≤ J`,
`‖σ_α(Gstar^(j))‖² ≤ (1 + ε) σ² + a * (3 * Del_α(G')) / e(Gstar^(j))`. -/
theorem lemma_main_estimate {G : UniformMultiHypergraph (r + 1) V} (hG : G.IsNonempty)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1 / (9 * (r : ℝ))) (p : ℝ) (α : Fin r → ℝ)
    (hα : ∀ t, 0 ≤ α t) (I : Finset V) :
    let a := 25 / ε ^ 2
    let σ := algSigma hG hε_pos α
    let Del := 3 * (algScaledGraph hG hε_pos).hatDeltaWeighted α
    ∀ j ≤ algStopStep hG hε_pos hε_lt p α I,
      (algGstarSeq hG hε_pos hε_lt p α I j).weightedDegMeasureNormSq α ≤
        (1 + ε) * σ ^ 2 +
          a * Del / ((algGstarSeq hG hε_pos hε_lt p α I j).numEdges : ℝ) := by
  intro a σ Del j
  induction j with
  | zero =>
    intro _
    rw [algGstarSeq_zero]
    have hbase := main_estimate_base hG hε_pos α hα
    have h0_pos : (0 : ℝ) < ((algInitGstar hG hε_pos).numEdges : ℝ) :=
      (algInitGstar hG hε_pos).numEdges_cast_pos (algInitGstar_isNonempty hG hε_pos)
    have ha_pos : 0 < a := by positivity
    have hdel_nn : 0 ≤ (algScaledGraph hG hε_pos).hatDeltaWeighted α :=
      (algScaledGraph hG hε_pos).hatDeltaWeighted_nonneg hα
    have h23 : (2 * a / ((algInitGstar hG hε_pos).numEdges : ℝ)) *
          (algScaledGraph hG hε_pos).hatDeltaWeighted α ≤
        a * Del / ((algInitGstar hG hε_pos).numEdges : ℝ) := by
      rw [show a * Del / ((algInitGstar hG hε_pos).numEdges : ℝ) =
        (3 * a / ((algInitGstar hG hε_pos).numEdges : ℝ)) *
          (algScaledGraph hG hε_pos).hatDeltaWeighted α by dsimp only [Del]; ring]
      refine mul_le_mul_of_nonneg_right ?_ hdel_nn
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt h0_pos)
    have hσ_nn : 0 ≤ (1 + ε) * σ ^ 2 := mul_nonneg (by linarith) (sq_nonneg σ)
    exact hbase.trans (h23.trans (le_add_of_nonneg_left hσ_nn))
  | succ j ih =>
    intro hj
    have hlt := Nat.lt_of_succ_le hj
    have ihj := ih (le_of_lt hlt)
    rw [algGstarSeq_succ_of_lt hG hε_pos hε_lt p α I hlt]
    split_ifs with hmem
    · set Gj := algGstarSeq hG hε_pos hε_lt p α I j
      set Ahat := algAhat hG hε_pos hε_lt p α I j
      set vj := algQuery hG hε_pos hε_lt p α I j
      set G' := algScaledGraph hG hε_pos
      have hε9 := eps_lt_one_ninth hε_pos hε_lt
      have hr := hr_of_eps_lt hε_pos hε_lt
      have hGj_ne : Gj.IsNonempty := algGstarSeq_isNonempty hG hε_pos hε_lt p α I j
      have hAhat_ne : Ahat.IsNonempty := algAhat_isNonempty_of_lt hG hε_pos hε_lt p α I hlt
      have hGj_pos : (0 : ℝ) < (Gj.numEdges : ℝ) := Gj.numEdges_cast_pos hGj_ne
      have hAhat_pos : (0 : ℝ) < (Ahat.numEdges : ℝ) := Ahat.numEdges_cast_pos hAhat_ne
      have hGnext_pos : (0 : ℝ) < ((Gj + Ahat.link vj).numEdges : ℝ) :=
        (Gj + Ahat.link vj).numEdges_cast_pos (UniformMultiHypergraph.isNonempty_add_left hGj_ne)
      rcases prop_geometry_hypergraph_mul hAhat_ne hGj_ne hα with ⟨v, hv_deg, hgeom⟩
      have hv_min : algObj Ahat Gj ε σ α vj ≤ algObj Ahat Gj ε σ α v :=
        algQuery_obj_le_of_lt hG hε_pos hε_lt p α I hlt hv_deg
      set Gv := Gj + Ahat.link v
      have hGv_pos : (0 : ℝ) < (Gv.numEdges : ℝ) :=
        Gv.numEdges_cast_pos (UniformMultiHypergraph.isNonempty_add_left hGj_ne)
      suffices hsuff : (Gv.numEdges : ℝ) * (Gv.weightedDegMeasureNormSq α - (1 + ε) * σ ^ 2) ≤
          a * Del by
        have hnext : ((Gj + Ahat.link vj).numEdges : ℝ) *
            ((Gj + Ahat.link vj).weightedDegMeasureNormSq α - (1 + ε) * σ ^ 2) ≤ a * Del := by
          rw [algObj_def, algObj_def] at hv_min
          exact hv_min.trans hsuff
        have hdiv : (Gj + Ahat.link vj).weightedDegMeasureNormSq α - (1 + ε) * σ ^ 2 ≤
            a * Del / ((Gj + Ahat.link vj).numEdges : ℝ) :=
          (le_div_iff₀' hGnext_pos).mpr hnext
        linarith
      have h1e_pos : 0 < (1 - ε) * (1 - 2 * ε) := by nlinarith
      have hAhat_ge : (1 - ε) * (1 - 2 * ε) * (G'.numEdges : ℝ) ≤ (Ahat.numEdges : ℝ) :=
        algAhat_numEdges_ge_of_lt hG hε_pos hε_lt p α I hlt
      have hratio_le : (G'.numEdges : ℝ) / (Ahat.numEdges : ℝ) ≤ ((1 - ε) * (1 - 2 * ε))⁻¹ := by
        rw [div_le_iff₀ hAhat_pos, inv_mul_eq_div, le_div_iff₀ h1e_pos]
        linarith
      have hinv3 : ((1 - ε) * (1 - 2 * ε))⁻¹ ≤ 3 := by
        rw [inv_le_iff_one_le_mul₀ h1e_pos]
        nlinarith
      have hAhat_le_G' : Ahat ≤ G' := algAhat_le_scaled_of_lt hG hε_pos hε_lt p α I hlt
      have hnorm_Ahat : Ahat.weightedDegMeasureNorm α ≤ σ := by
        have hsub := weightedDegMeasureNorm_le_of_le hAhat_le_G' hAhat_ne hα
        rw [show σ = ((1 - ε) * (1 - 2 * ε))⁻¹ * G'.weightedDegMeasureNorm α from
          algSigma_def hG hε_pos α]
        exact hsub.trans (mul_le_mul_of_nonneg_right hratio_le (G'.weightedDegMeasureNorm_nonneg α))
      have hhatDelta_le : ∀ t : ℕ, Ahat.hatDelta t ≤ 3 * G'.hatDelta t := by
        intro t
        rw [UniformMultiHypergraph.hatDelta_def, UniformMultiHypergraph.hatDelta_def]
        have hsq := degMeasureNormSq_le_of_le hAhat_le_G' hAhat_ne t
        have hcoef : 0 ≤ ((r + 1 : ℕ) : ℝ) / (t : ℝ) * (Ahat.numEdges : ℝ) := by positivity
        have h1 := mul_le_mul_of_nonneg_left hsq hcoef
        have heq : ((r + 1 : ℕ) : ℝ) / (t : ℝ) * (Ahat.numEdges : ℝ) *
            (((G'.numEdges : ℝ) / (Ahat.numEdges : ℝ)) ^ 2 * G'.degMeasureNormSq t) =
            ((G'.numEdges : ℝ) / (Ahat.numEdges : ℝ)) *
              (((r + 1 : ℕ) : ℝ) / (t : ℝ) * (G'.numEdges : ℝ) * G'.degMeasureNormSq t) := by
          field_simp [ne_of_gt hAhat_pos]
        rw [heq] at h1
        have hnn : 0 ≤ ((r + 1 : ℕ) : ℝ) / (t : ℝ) * (G'.numEdges : ℝ) * G'.degMeasureNormSq t :=
          mul_nonneg (by positivity) (G'.degMeasureNormSq_nonneg t)
        exact h1.trans (mul_le_mul_of_nonneg_right (hratio_le.trans hinv3) hnn)
      have hDel_le : Ahat.hatDeltaWeighted α ≤ Del := by
        dsimp only [Del]
        rw [UniformMultiHypergraph.hatDeltaWeighted_def,
          UniformMultiHypergraph.hatDeltaWeighted_def, Finset.mul_sum]
        refine Finset.sum_le_sum fun t _ ↦ ?_
        linarith [mul_le_mul_of_nonneg_left (hhatDelta_le (t.1 + 2)) (hα t)]
      have hG'_hat1_le : G'.hatDelta 1 ≤ (Gj.numEdges : ℝ) / a := by
        have hGj_ge : ((algInitGstar hG hε_pos).numEdges : ℝ) ≤ (Gj.numEdges : ℝ) := by
          exact_mod_cast UniformMultiHypergraph.numEdges_mono
            (algInitGstar_le_algGstarSeq hG hε_pos hε_lt p α I j)
        exact (algScaledGraph_hatDelta_one_le hG hε_pos).trans
          (div_le_div_of_nonneg_right hGj_ge (by positivity))
      have hDel1_ratio : Ahat.hatDelta 1 / (Gj.numEdges : ℝ) ≤ 3 / a := by
        rw [div_le_iff₀ hGj_pos]
        have h3 := (hhatDelta_le 1).trans (mul_le_mul_of_nonneg_left hG'_hat1_le (by norm_num))
        linarith [show 3 * ((Gj.numEdges : ℝ) / a) = (3 / a) * (Gj.numEdges : ℝ) by ring]
      have hvdeg_le : (Ahat.vdeg v : ℝ) ≤ (a / 2) * (Gj.numEdges : ℝ) := by
        have hv2 := algAhat_vdeg_le_of_lt hG hε_pos hε_lt p α I hlt v
        have hv3 := hv2.trans (mul_le_mul_of_nonneg_left hG'_hat1_le (by positivity))
        have hcoef : ((r : ℝ) + 1) / (ε * a) ≤ a / 2 := by
          have hr_real : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
          have hre : 9 * (r : ℝ) * ε < 1 := by
            have hlt' := (lt_div_iff₀ (by positivity : (0 : ℝ) < 9 * (r : ℝ))).mp hε_lt
            linarith
          have hbound : 2 * ((r : ℝ) + 1) ≤ ε * a ^ 2 := by
            rw [show a = 25 / ε ^ 2 by rfl]
            have heq : ε * (25 / ε ^ 2) ^ 2 = 625 / ε ^ 3 := by
              field_simp [ne_of_gt hε_pos]; ring
            rw [heq, le_div_iff₀ (pow_pos hε_pos 3)]
            nlinarith [sq_nonneg ε]
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        calc (Ahat.vdeg v : ℝ)
            ≤ ((r : ℝ) + 1) / ε * ((Gj.numEdges : ℝ) / a) := hv3
          _ = (((r : ℝ) + 1) / (ε * a)) * (Gj.numEdges : ℝ) := by ring
          _ ≤ (a / 2) * (Gj.numEdges : ℝ) := mul_le_mul_of_nonneg_right hcoef (le_of_lt hGj_pos)
      have hGv_num : (Gv.numEdges : ℝ) = (Gj.numEdges : ℝ) + (Ahat.vdeg v : ℝ) := by
        rw [UniformMultiHypergraph.numEdges_add, UniformMultiHypergraph.numEdges_link, Nat.cast_add]
      set y := Gj.weightedDegMeasureNorm α
      have hy_nn : 0 ≤ y := Gj.weightedDegMeasureNorm_nonneg α
      have hy_sq : y ^ 2 = Gj.weightedDegMeasureNormSq α := Gj.weightedDegMeasureNorm_sq hα
      have hgeom_mul : ((Gj.numEdges : ℝ) + (Ahat.vdeg v : ℝ)) *
            (Gv.weightedDegMeasureNormSq α - σ ^ 2) ≤
          (Gj.numEdges : ℝ) * (y ^ 2 - σ ^ 2) +
            (Ahat.vdeg v : ℝ) * ((3 / a) * y ^ 2 - (σ - y) ^ 2 + Del / (Gj.numEdges : ℝ)) := by
        have hgeom' := mul_le_mul_of_nonneg_left hgeom (le_of_lt hGv_pos)
        have hcoef : (Gv.numEdges : ℝ) * ((Ahat.vdeg v : ℝ) / (Gv.numEdges : ℝ)) =
            (Ahat.vdeg v : ℝ) := mul_div_cancel₀ _ (ne_of_gt hGv_pos)
        rw [mul_add, ← mul_assoc, hcoef] at hgeom'
        have hcross : Ahat.weightedDegMeasureNorm α * y ≤ σ * y :=
          mul_le_mul_of_nonneg_right hnorm_Ahat hy_nn
        have hdel_term : Ahat.hatDeltaWeighted α / (Gj.numEdges : ℝ) ≤ Del / (Gj.numEdges : ℝ) :=
          div_le_div_of_nonneg_right hDel_le (le_of_lt hGj_pos)
        have hdel1_term : (Ahat.hatDelta 1 / (Gj.numEdges : ℝ)) * y ^ 2 ≤ (3 / a) * y ^ 2 :=
          mul_le_mul_of_nonneg_right hDel1_ratio (sq_nonneg y)
        change (Gv.numEdges : ℝ) * Gv.weightedDegMeasureNormSq α ≤
          (Gv.numEdges : ℝ) * Gj.weightedDegMeasureNormSq α +
            (Ahat.vdeg v : ℝ) *
              (2 * (Ahat.weightedDegMeasureNorm α * y - Gj.weightedDegMeasureNormSq α) +
                (Ahat.hatDelta 1 / (Gj.numEdges : ℝ)) * Gj.weightedDegMeasureNormSq α +
                Ahat.hatDeltaWeighted α / (Gj.numEdges : ℝ)) at hgeom'
        rw [← hy_sq] at hgeom'
        have hv_nn : (0 : ℝ) ≤ (Ahat.vdeg v : ℝ) := Nat.cast_nonneg _
        have hbracket : 2 * (Ahat.weightedDegMeasureNorm α * y - y ^ 2) +
              (Ahat.hatDelta 1 / (Gj.numEdges : ℝ)) * y ^ 2 +
              Ahat.hatDeltaWeighted α / (Gj.numEdges : ℝ) ≤
            2 * (σ * y - y ^ 2) + (3 / a) * y ^ 2 + Del / (Gj.numEdges : ℝ) := by linarith
        have hstep := hgeom'.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hbracket hv_nn))
        rw [hGv_num] at hstep
        linarith [show ((Gj.numEdges : ℝ) + (Ahat.vdeg v : ℝ)) * y ^ 2 +
              (Ahat.vdeg v : ℝ) *
                (2 * (σ * y - y ^ 2) + (3 / a) * y ^ 2 + Del / (Gj.numEdges : ℝ)) -
              ((Gj.numEdges : ℝ) + (Ahat.vdeg v : ℝ)) * σ ^ 2 =
            (Gj.numEdges : ℝ) * (y ^ 2 - σ ^ 2) +
              (Ahat.vdeg v : ℝ) * ((3 / a) * y ^ 2 - (σ - y) ^ 2 + Del / (Gj.numEdges : ℝ)) by
          ring]
      rw [hGv_num]
      exact main_estimate_step_algebra hε_pos hε9 hGj_pos (Nat.cast_nonneg _) hvdeg_le hy_nn
        (mul_nonneg (by norm_num) (G'.hatDeltaWeighted_nonneg hα)) (by rwa [hy_sq]) hgeom_mul
    · exact ihj

end MainEstimate

/-! ### 2. Algorithm Dichotomy Analysis (Lemma 4.10) -/

section Analysis

private lemma analysis_coeff_one_bound {ε : ℝ} (hε_pos : 0 < ε) (hε9 : ε < 1 / 9) :
    (1 + (9 / 14) * ε) ^ 2 * (1 + ε) ≤ (1 + ε) ^ 10 * ((1 - ε) * (1 - 2 * ε)) ^ 2 := by
  have hε2 : ε ^ 2 < 1 / 81 := by nlinarith
  have h1 : 1 - (1 / 2) * ε ≤ (1 - ε ^ 2) * (1 - 3 * ε ^ 2 - 2 * ε ^ 3) := by
    have hpos_high : 0 < 3 * ε ^ 3 + 2 * ε ^ 4 := by positivity
    have hinner : 0 < 1 / 2 - 4 * ε - 2 * ε ^ 2 + 3 * ε ^ 3 + 2 * ε ^ 4 := by linarith
    have hmul : 0 < ε * (1 / 2 - 4 * ε - 2 * ε ^ 2 + 3 * ε ^ 3 + 2 * ε ^ 4) :=
      mul_pos hε_pos hinner
    linarith [show (1 - ε ^ 2) * (1 - 3 * ε ^ 2 - 2 * ε ^ 3) - (1 - (1 / 2) * ε) =
      ε * (1 / 2 - 4 * ε - 2 * ε ^ 2 + 3 * ε ^ 3 + 2 * ε ^ 4) by ring]
  have h2 : 1 + 2 * ε ≤ (1 + ε) ^ 2 := by nlinarith [sq_nonneg ε]
  have hprod : (1 - (1 / 2) * ε) * (1 + 2 * ε) ≤ (1 + ε) ^ 5 * ((1 - ε) * (1 - 2 * ε)) := by
    calc (1 - (1 / 2) * ε) * (1 + 2 * ε)
        ≤ ((1 - ε ^ 2) * (1 - 3 * ε ^ 2 - 2 * ε ^ 3)) * (1 + ε) ^ 2 :=
          mul_le_mul h1 h2 (by linarith) ((by linarith : 0 ≤ 1 - (1 / 2) * ε).trans h1)
      _ = (1 + ε) ^ 5 * ((1 - ε) * (1 - 2 * ε)) := by ring
  have hsq : ((1 - (1 / 2) * ε) * (1 + 2 * ε)) ^ 2 ≤
      (1 + ε) ^ 10 * ((1 - ε) * (1 - 2 * ε)) ^ 2 := by
    calc ((1 - (1 / 2) * ε) * (1 + 2 * ε)) ^ 2
        ≤ ((1 + ε) ^ 5 * ((1 - ε) * (1 - 2 * ε))) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith)) hprod 2
      _ = (1 + ε) ^ 10 * ((1 - ε) * (1 - 2 * ε)) ^ 2 := by ring
  have hlow : (1 + (9 / 14) * ε) ^ 2 * (1 + ε) ≤ ((1 - (1 / 2) * ε) * (1 + 2 * ε)) ^ 2 := by
    have hε3 : 0 < ε ^ 3 := by positivity
    have hinner : 0 < 5 / 7 - (71 / 49) * ε - (669 / 196) * ε ^ 2 + ε ^ 3 := by linarith
    have hmul : 0 < ε * (5 / 7 - (71 / 49) * ε - (669 / 196) * ε ^ 2 + ε ^ 3) :=
      mul_pos hε_pos hinner
    linarith [show ((1 - (1 / 2) * ε) * (1 + 2 * ε)) ^ 2 - (1 + (9 / 14) * ε) ^ 2 * (1 + ε) =
      ε * (5 / 7 - (71 / 49) * ε - (669 / 196) * ε ^ 2 + ε ^ 3) by ring]
  exact hlow.trans hsq

private lemma analysis_coeff_two_bound {ε : ℝ} (hε_pos : 0 < ε) (hε9 : ε < 1 / 9) :
    (1 + (9 / 14) * ε) ^ 2 * (3 / (2 * (1 - 2 * ε))) ≤ 4 := by
  rw [mul_div_assoc', div_le_iff₀ (by linarith : 0 < 2 * (1 - 2 * ε))]
  nlinarith

variable {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- Squared-norm form of the single-round dichotomy analysis (Lemma 4.10): either
`J ≥ ε² / ((r + 1)² ‖σ_G‖²)` or `Gstar` is nonempty with
`‖σ_α(Gstar)‖² ≤ ‖σ_{alphaStar ε p α}(G)‖²`. -/
theorem lemma_analysis_sq {G : UniformMultiHypergraph (r + 1) V} (hG : G.IsNonempty)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1 / (9 * (r : ℝ)))
    {p : ℝ} (hp_pos : 0 < p)
    (hsigma : G.degMeasureNormSq 1 ≤ ε ^ 3 * p / (50 * ((r : ℝ) + 1)))
    (α : Fin r → ℝ) (hα : ∀ t, 0 ≤ α t) (I : Finset V) :
    ε ^ 2 / (((r : ℝ) + 1) ^ 2 * G.degMeasureNormSq 1) ≤
        (algStopStep hG hε_pos hε_lt p α I : ℝ) ∨
      ((algOutGstar hG hε_pos hε_lt p α I).IsNonempty ∧
        (algOutGstar hG hε_pos hε_lt p α I).weightedDegMeasureNormSq α ≤
          G.weightedDegMeasureNormSq (alphaStar ε p α)) := by
  set G' := algScaledGraph hG hε_pos
  set Aout := algOutA hG hε_pos hε_lt p α I
  by_cases hfew : (Aout.numEdges : ℝ) < (1 - 2 * ε) * (G'.numEdges : ℝ)
  · left
    have hJ := lemma_few_edges_left hG hε_pos hε_lt p α hfew
    rw [algScaledGraph_degMeasureNormSq] at hJ
    rwa [div_mul_eq_div_div, div_eq_mul_inv]
  · right
    rw [not_lt] at hfew
    have hε9 := eps_lt_one_ninth hε_pos hε_lt
    set J := algStopStep hG hε_pos hε_lt p α I
    set Gstar := algOutGstar hG hε_pos hε_lt p α I
    set GJ := algGstarSeq hG hε_pos hε_lt p α I J
    set G0 := algInitGstar hG hε_pos
    set a : ℝ := 25 / ε ^ 2
    have hG'_pos : (0 : ℝ) < (G'.numEdges : ℝ) :=
      G'.numEdges_cast_pos (algScaledGraph_isNonempty hG hε_pos)
    have h12_pos : 0 < 1 - 2 * ε := by linarith
    have hmany : 2 * (1 - 2 * ε) * p * (G'.numEdges : ℝ) ≤ (Gstar.numEdges : ℝ) :=
      lemma_many_edges_left_tight hG hε_pos hε_lt p α hfew
    have hGstar_pos : (0 : ℝ) < (Gstar.numEdges : ℝ) :=
      lt_of_lt_of_le (by positivity) hmany
    have hGstar_ne : Gstar.IsNonempty := by exact_mod_cast hGstar_pos
    refine ⟨hGstar_ne, ?_⟩
    have hG0_le : (G0.numEdges : ℝ) ≤ (9 / 14) * ε * (Gstar.numEdges : ℝ) := by
      have h1 : (G0.numEdges : ℝ) ≤ 2 * a * G'.hatDelta 1 := algInitGstar_numEdges_le hG hε_pos
      have hhat : G'.hatDelta 1 = ((r : ℝ) + 1) * (G'.numEdges : ℝ) * G.degMeasureNormSq 1 := by
        rw [UniformMultiHypergraph.hatDelta_def, algScaledGraph_degMeasureNormSq]
        push_cast; ring
      have h2 : 2 * a * G'.hatDelta 1 ≤ ε * p * (G'.numEdges : ℝ) := by
        rw [hhat]
        have hcoef : 2 * a * ((r : ℝ) + 1) * G.degMeasureNormSq 1 ≤ ε * p := by
          have hmul := mul_le_mul_of_nonneg_left hsigma
            (by positivity : 0 ≤ 2 * a * ((r : ℝ) + 1))
          have hr1_ne : (r : ℝ) + 1 ≠ 0 := by positivity
          have hrhs : 2 * a * ((r : ℝ) + 1) * (ε ^ 3 * p / (50 * ((r : ℝ) + 1))) = ε * p := by
            dsimp only [a]
            field_simp [ne_of_gt hε_pos, hr1_ne]
            ring
          rwa [hrhs] at hmul
        calc 2 * a * (((r : ℝ) + 1) * (G'.numEdges : ℝ) * G.degMeasureNormSq 1)
            = (2 * a * ((r : ℝ) + 1) * G.degMeasureNormSq 1) * (G'.numEdges : ℝ) := by ring
          _ ≤ (ε * p) * (G'.numEdges : ℝ) := mul_le_mul_of_nonneg_right hcoef (le_of_lt hG'_pos)
          _ = ε * p * (G'.numEdges : ℝ) := by ring
      have h14 : (14 / 9) * (p * (G'.numEdges : ℝ)) ≤ (Gstar.numEdges : ℝ) := by
        have h14_le : (14 / 9 : ℝ) ≤ 2 * (1 - 2 * ε) := by linarith
        have hnn : 0 ≤ p * (G'.numEdges : ℝ) := by positivity
        calc (14 / 9) * (p * (G'.numEdges : ℝ))
            ≤ (2 * (1 - 2 * ε)) * (p * (G'.numEdges : ℝ)) := mul_le_mul_of_nonneg_right h14_le hnn
          _ = 2 * (1 - 2 * ε) * p * (G'.numEdges : ℝ) := by ring
          _ ≤ (Gstar.numEdges : ℝ) := hmany
      have hpG' : p * (G'.numEdges : ℝ) ≤ (9 / 14) * (Gstar.numEdges : ℝ) := by linarith
      have h3 := mul_le_mul_of_nonneg_left hpG' (le_of_lt hε_pos)
      linarith [h1.trans h2]
    have hGJ_ratio : (GJ.numEdges : ℝ) / (Gstar.numEdges : ℝ) ≤ 1 + (9 / 14) * ε := by
      rw [div_le_iff₀ hGstar_pos, algGstarSeq_stop_numEdges]
      linarith
    have hsub_sq : Gstar.weightedDegMeasureNormSq α ≤
        (1 + (9 / 14) * ε) ^ 2 * GJ.weightedDegMeasureNormSq α := by
      have h1 := weightedDegMeasureNormSq_le_of_le (algOutGstar_le_stop hG hε_pos hε_lt p α I)
        hGstar_ne hα
      have hpow : ((GJ.numEdges : ℝ) / (Gstar.numEdges : ℝ)) ^ 2 ≤ (1 + (9 / 14) * ε) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hGJ_ratio 2
      exact h1.trans (mul_le_mul_of_nonneg_right hpow (GJ.weightedDegMeasureNormSq_nonneg hα))
    have hmain := lemma_main_estimate hG hε_pos hε_lt p α hα I J le_rfl
    have hGJ_ge : 2 * (1 - 2 * ε) * p * (G'.numEdges : ℝ) ≤ (GJ.numEdges : ℝ) := by
      have hnum_nn : (0 : ℝ) ≤ (G0.numEdges : ℝ) := Nat.cast_nonneg _
      have hsum := algGstarSeq_stop_numEdges hG hε_pos hε_lt p α I
      linarith
    have hsigma_sq : (algSigma hG hε_pos α) ^ 2 =
        G.weightedDegMeasureNormSq α / ((1 - ε) * (1 - 2 * ε)) ^ 2 := by
      rw [algSigma_def, algScaledGraph_weightedDegMeasureNorm, mul_pow,
        G.weightedDegMeasureNorm_sq hα, inv_pow, inv_mul_eq_div]
    have hdel_div : a * (3 * G'.hatDeltaWeighted α) / (GJ.numEdges : ℝ) ≤
        (3 / (2 * (1 - 2 * ε))) * ((a / (p * (G.numEdges : ℝ))) * G.hatDeltaWeighted α) := by
      have hden_pos : 0 < 2 * (1 - 2 * ε) * p * (G'.numEdges : ℝ) := by positivity
      have hnum_nn : 0 ≤ a * (3 * G'.hatDeltaWeighted α) :=
        mul_nonneg (by positivity) (mul_nonneg (by norm_num) (G'.hatDeltaWeighted_nonneg hα))
      have h1 : a * (3 * G'.hatDeltaWeighted α) / (GJ.numEdges : ℝ) ≤
          a * (3 * G'.hatDeltaWeighted α) / (2 * (1 - 2 * ε) * p * (G'.numEdges : ℝ)) :=
        div_le_div_of_nonneg_left hnum_nn hden_pos hGJ_ge
      have h2 : a * (3 * G'.hatDeltaWeighted α) / (2 * (1 - 2 * ε) * p * (G'.numEdges : ℝ)) =
          (3 / (2 * (1 - 2 * ε))) * (a / p) * (G'.hatDeltaWeighted α / (G'.numEdges : ℝ)) := by
        field_simp [ne_of_gt h12_pos, ne_of_gt hp_pos, ne_of_gt hG'_pos]
      rw [h2, algScaledGraph_hatDeltaWeighted_div_numEdges] at h1
      have heG : (G.numEdges : ℝ) ≠ 0 := ne_of_gt (G.numEdges_cast_pos hG)
      exact h1.trans_eq (by field_simp [ne_of_gt h12_pos, ne_of_gt hp_pos, heG])
    have hGJ_bound : GJ.weightedDegMeasureNormSq α ≤
        (1 + ε) / ((1 - ε) * (1 - 2 * ε)) ^ 2 * G.weightedDegMeasureNormSq α +
          (3 / (2 * (1 - 2 * ε))) * ((a / (p * (G.numEdges : ℝ))) * G.hatDeltaWeighted α) := by
      have hm := hmain
      rw [hsigma_sq] at hm
      linarith [hdel_div, show (1 + ε) *
          (G.weightedDegMeasureNormSq α / ((1 - ε) * (1 - 2 * ε)) ^ 2) =
        (1 + ε) / ((1 - ε) * (1 - 2 * ε)) ^ 2 * G.weightedDegMeasureNormSq α by ring]
    have hc1 : (1 + (9 / 14) * ε) ^ 2 * ((1 + ε) / ((1 - ε) * (1 - 2 * ε)) ^ 2) ≤
        (1 + ε) ^ 10 := by
      have hden_pos : 0 < ((1 - ε) * (1 - 2 * ε)) ^ 2 := sq_pos_of_pos (by nlinarith)
      rw [mul_div_assoc', div_le_iff₀ hden_pos]
      exact analysis_coeff_one_bound hε_pos hε9
    have hc2 : (1 + (9 / 14) * ε) ^ 2 * (3 / (2 * (1 - 2 * ε))) ≤ 4 :=
      analysis_coeff_two_bound hε_pos hε9
    have hprod_bound : (1 + (9 / 14) * ε) ^ 2 * GJ.weightedDegMeasureNormSq α ≤
        (1 + ε) ^ 10 * G.weightedDegMeasureNormSq α +
          (4 * a / (p * (G.numEdges : ℝ))) * G.hatDeltaWeighted α := by
      have hm1 := mul_le_mul_of_nonneg_left hGJ_bound (sq_nonneg (1 + (9 / 14) * ε))
      have ht1 := mul_le_mul_of_nonneg_right hc1 (G.weightedDegMeasureNormSq_nonneg hα)
      have htail_nn : 0 ≤ (a / (p * (G.numEdges : ℝ))) * G.hatDeltaWeighted α :=
        mul_nonneg (div_nonneg (by positivity) (mul_nonneg (le_of_lt hp_pos) (Nat.cast_nonneg _)))
          (G.hatDeltaWeighted_nonneg hα)
      have ht2 := mul_le_mul_of_nonneg_right hc2 htail_nn
      linarith [show 4 * ((a / (p * (G.numEdges : ℝ))) * G.hatDeltaWeighted α) =
        (4 * a / (p * (G.numEdges : ℝ))) * G.hatDeltaWeighted α by ring]
    exact (hsub_sq.trans hprod_bound).trans
      (weightedDegMeasureNormSq_alphaStar_ge hG hε_pos hp_pos hα)

/-- Dichotomy analysis of the single-round algorithm (Lemma 4.10): either the
stopping iteration satisfies `J ≥ ε² / ((r + 1)² ‖σ_G‖²)`, or the output hypergraph `Gstar` is
nonempty and satisfies `‖σ_α(Gstar)‖ ≤ ‖σ_{alphaStar ε p α}(G)‖`. -/
theorem lemma_analysis {G : UniformMultiHypergraph (r + 1) V} (hG : G.IsNonempty)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1 / (9 * (r : ℝ)))
    {p : ℝ} (hp_pos : 0 < p)
    (hsigma : G.degMeasureNormSq 1 ≤ ε ^ 3 * p / (50 * ((r : ℝ) + 1)))
    (α : Fin r → ℝ) (hα : ∀ t, 0 ≤ α t) (I : Finset V) :
    ε ^ 2 / (((r : ℝ) + 1) ^ 2 * G.degMeasureNormSq 1) ≤
        (algStopStep hG hε_pos hε_lt p α I : ℝ) ∨
      ((algOutGstar hG hε_pos hε_lt p α I).IsNonempty ∧
        (algOutGstar hG hε_pos hε_lt p α I).weightedDegMeasureNorm α ≤
          G.weightedDegMeasureNorm (alphaStar ε p α)) := by
  rcases lemma_analysis_sq hG hε_pos hε_lt hp_pos hsigma α hα I with h1 | ⟨hne, hsq⟩
  · exact Or.inl h1
  · refine Or.inr ⟨hne, ?_⟩
    rw [UniformMultiHypergraph.weightedDegMeasureNorm_def,
      UniformMultiHypergraph.weightedDegMeasureNorm_def]
    exact Real.sqrt_le_sqrt hsq

end Analysis

/-! ### 3. The Key Single-Round Container Lemma (Lemma 4.1) -/

section KeyLemma

/-- The key single-round container lemma (Lemma 4.1). Given a nonempty `(r + 1)`-uniform
multi-hypergraph `G` on `V`, parameters `0 < ε < 1 / (9r)` and `0 < p` satisfying
`‖σ_G‖² ≤ ε³ p / (50(r + 1))`, and nonnegative weights `α : Fin r → ℝ`, there exist disjoint
families `S' S''` of vertex subsets of cardinality at most `b = ⌈(2p/ε)|V|⌉` and maps `S`, `C`,
`F` assigning to every independent set `I` of `G` a fingerprint `S I ⊆ I` in `S' ∪ S''` such that:
(1) if `S I ∈ S'`, then `I \ S I ⊆ C (S I)` and `|V| - |C (S I)| ≥ ε² / ((r + 1)² ‖σ_G‖²)`;
(2) if `S I ∈ S''`, then `F (S I)` is nonempty, `I` is independent in `F (S I)`, and
`‖σ_α(F (S I))‖ ≤ ‖σ_{alphaStar ε p α}(G)‖`; and mutual subset inclusion `S I ⊆ I'`, `S I' ⊆ I`
implies `S I = S I'`. -/
theorem lemma_key {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformMultiHypergraph (r + 1) V} (hG : G.IsNonempty)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1 / (9 * (r : ℝ)))
    {p : ℝ} (hp_pos : 0 < p)
    (hsigma : G.degMeasureNormSq 1 ≤ ε ^ 3 * p / (50 * ((r : ℝ) + 1)))
    (α : Fin r → ℝ) (hα : ∀ t, 0 ≤ α t) :
    let b := Nat.ceil (2 * p / ε * (Fintype.card V : ℝ))
    ∃ (S' S'' : Finset (Finset V)) (S C : Finset V → Finset V)
      (F : Finset V → UniformMultiHypergraph r V),
      Disjoint S' S'' ∧
      (∀ T ∈ S' ∪ S'', T.card ≤ b) ∧
      (∀ I : Finset V, G.IsIndep I →
        (S I ∈ S' ∪ S'' ∧ S I ⊆ I) ∧
        (S I ∈ S' →
          I \ S I ⊆ C (S I) ∧
          ε ^ 2 / (((r : ℝ) + 1) ^ 2 * G.degMeasureNormSq 1) ≤
            (Fintype.card V : ℝ) - ((C (S I)).card : ℝ)) ∧
        (S I ∈ S'' →
          (F (S I)).IsNonempty ∧
          (F (S I)).IsIndep I ∧
          (F (S I)).weightedDegMeasureNorm α ≤
            G.weightedDegMeasureNorm (alphaStar ε p α))) ∧
      (∀ I I' : Finset V, G.IsIndep I → G.IsIndep I' →
        S I ⊆ I' → S I' ⊆ I → S I = S I') := by
  classical
  intro b
  let S : Finset V → Finset V := algFingerprint hG hε_pos hε_lt p α
  let allS : Finset (Finset V) := (Finset.univ : Finset V).powerset.image S
  let rep : Finset V → Finset V := fun T ↦
    if hT : T ∈ allS then Classical.choose (Finset.mem_image.mp hT) else ∅
  have hS_mem : ∀ I : Finset V, S I ∈ allS := fun I ↦
    Finset.mem_image_of_mem S (Finset.mem_powerset.mpr (Finset.subset_univ I))
  have hrep_eq : ∀ I : Finset V, S (rep (S I)) = S I := by
    intro I
    have hmem : S I ∈ allS := hS_mem I
    dsimp only [rep]
    simp only [hmem, ↓reduceDIte]
    exact (Classical.choose_spec (Finset.mem_image.mp hmem)).2
  have hrep_cons : ∀ I : Finset V,
      algStopStep hG hε_pos hε_lt p α (rep (S I)) = algStopStep hG hε_pos hε_lt p α I ∧
      algOutGstar hG hε_pos hε_lt p α (rep (S I)) = algOutGstar hG hε_pos hε_lt p α I ∧
      algQuery hG hε_pos hε_lt p α (rep (S I)) = algQuery hG hε_pos hε_lt p α I := by
    intro I
    have h1 : S (rep (S I)) ⊆ I :=
      calc S (rep (S I)) = S I := hrep_eq I
        _ ⊆ I := algFingerprint_subset hG hε_pos hε_lt p α I
    have h2 : S I ⊆ rep (S I) :=
      calc S I = S (rep (S I)) := (hrep_eq I).symm
        _ ⊆ rep (S I) := algFingerprint_subset hG hε_pos hε_lt p α (rep (S I))
    have hc := algFingerprint_consistency hG hε_pos hε_lt p α h1 h2
    exact ⟨hc.2.1, hc.2.2.1, hc.2.2.2.2⟩
  let cond1 : Finset V → Prop := fun T ↦
    ε ^ 2 / (((r : ℝ) + 1) ^ 2 * G.degMeasureNormSq 1) ≤
      (algStopStep hG hε_pos hε_lt p α (rep T) : ℝ)
  let S' : Finset (Finset V) := allS.filter cond1
  let S'' : Finset (Finset V) := allS.filter (fun T ↦ ¬ cond1 T)
  let C : Finset V → Finset V := fun T ↦
    Finset.univ \
      (Finset.range (algStopStep hG hε_pos hε_lt p α (rep T))).image
        (algQuery hG hε_pos hε_lt p α (rep T))
  let F : Finset V → UniformMultiHypergraph r V := fun T ↦
    algOutGstar hG hε_pos hε_lt p α (rep T)
  have hunion : S' ∪ S'' = allS := Finset.filter_union_filter_not_eq cond1 allS
  have hdisj : Disjoint S' S'' := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  refine ⟨S', S'', S, C, F, hdisj, ?_, ?_, ?_⟩
  · intro T hT
    rw [hunion, Finset.mem_image] at hT
    rcases hT with ⟨I, _, rfl⟩
    rw [show b = algB V ε p from (algB_def V ε p).symm]
    exact algFingerprint_card_le hG hε_pos hε_lt p α I
  · intro I hI
    have hbasic := obs_algorithm_basic_properties hG hε_pos hε_lt p α hI
    rcases hrep_cons I with ⟨hJ_eq, hGstar_eq, hq_eq⟩
    refine ⟨⟨by rw [hunion]; exact hS_mem I, algFingerprint_subset hG hε_pos hε_lt p α I⟩,
      ?_, ?_⟩
    · intro hmem'
      have hcond : cond1 (S I) := (Finset.mem_filter.mp hmem').2
      dsimp only [cond1] at hcond
      rw [hJ_eq] at hcond
      have hCSI : C (S I) = Finset.univ \
          (Finset.range (algStopStep hG hε_pos hε_lt p α I)).image
            (algQuery hG hε_pos hε_lt p α I) := by
        dsimp only [C]; rw [hJ_eq, hq_eq]
      refine ⟨?_, ?_⟩
      · intro u hu
        rw [Finset.mem_sdiff] at hu
        rw [hCSI, Finset.mem_sdiff]
        refine ⟨Finset.mem_univ u, fun hq ↦ hu.2 ?_⟩
        rw [Finset.mem_image] at hq
        rcases hq with ⟨j, hj, rfl⟩
        dsimp only [S]
        rw [algFingerprint_def, hbasic.2.2.2.1]
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hj, hu.1⟩)
      · set Q := (Finset.range (algStopStep hG hε_pos hε_lt p α I)).image
          (algQuery hG hε_pos hε_lt p α I)
        have hinj : Set.InjOn (algQuery hG hε_pos hε_lt p α I)
            (Finset.range (algStopStep hG hε_pos hε_lt p α I) : Set ℕ) := by
          intro i hi j hj heq
          rw [Finset.mem_coe, Finset.mem_range] at hi hj
          exact hbasic.2.1 i j hi hj heq
        have hQ_card : Q.card = algStopStep hG hε_pos hε_lt p α I := by
          rw [Finset.card_image_of_injOn hinj, Finset.card_range]
        have hC_card : (C (S I)).card = Fintype.card V - algStopStep hG hε_pos hε_lt p α I := by
          rw [hCSI, Finset.card_sdiff_of_subset (Finset.subset_univ Q), Finset.card_univ, hQ_card]
        rw [hC_card, Nat.cast_sub hbasic.1]
        linarith
    · intro hmem''
      have hncond : ¬ cond1 (S I) := (Finset.mem_filter.mp hmem'').2
      dsimp only [cond1] at hncond
      rw [hJ_eq] at hncond
      have hFSI : F (S I) = algOutGstar hG hε_pos hε_lt p α I := hGstar_eq
      rw [hFSI]
      rcases lemma_analysis hG hε_pos hε_lt hp_pos hsigma α hα I with h1 | ⟨hne, hnorm⟩
      · exact absurd h1 hncond
      · exact ⟨hne, hbasic.2.2.1, hnorm⟩
  · intro I I' _ _ hsub1 hsub2
    exact (algFingerprint_consistency hG hε_pos hε_lt p α hsub1 hsub2).1

end KeyLemma

end Papers.arxiv_1910_09208

end

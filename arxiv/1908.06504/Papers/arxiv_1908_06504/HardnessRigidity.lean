module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oswin Aichholzer, Matias Korman, Yoshio
   Okamoto, Irene Parada, Daniel Perz, André van Renssen, Birgit Vogtenhuber, "Graphs with large
   total angular resolution", arXiv:1908.06504, https://arxiv.org/abs/1908.06504. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1908_06504.HardnessConstruction

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Analysis.Real.Sqrt

/-!
# Equilateral Rigidity and Frame Rigidity for Theorem 2 (`thm:hard`)

Proves equilateral-triangle rigidity (`equilateral_third_vertex`, `equilateral_opposite_third`),
degree-`6` exact `60°`-spacing (`degree_six_unit_rays`), frame and gadget rigidity for
`tarGraphCore φ`, and the reverse direction of the NP-hardness reduction (`tarGraphCore_sound`):
if `tarGraphCore φ ∈ HasTARGeSixty` for a valid nonempty `EUThreeSAT` formula `φ`, then `φ` is
satisfiable.

## Main definitions

- `omega6`: primitive sixth root of unity `1/2 + (√3/2) * I = exp(π/3 * I)`.
- `lineCoord1`, `lineCoord2`: the linear coordinates `x - y / √3` and `x + y / √3` constant along
  `+60°` (`ℓ₁`) and `-60°` (`ℓ₂`) lines respectively.

## Main results

- `equilateral_third_vertex`, `equilateral_opposite_third`: unique placement of edge-sharing
  equilateral triangles in any `TAR ≥ 60°` drawing.
- `degree_six_unit_rays`: six incident edges at a vertex with `TAR ≥ 60°` occupy all six `60°`
  directions `u₀ * ω^r` (`r : Fin 6`).
- `bot_strip_coords`, `clause_stack_coords`, `top_strip_coords`: unique frame placement.
-/

public section

namespace Papers.arxiv_1908_06504

open Complex Function Set
open Cslib.Complexity Cslib.Logic.PL
open scoped Real

section EquilateralGeometry

/-- Primitive sixth root of unity `ω = 1/2 + (√3/2) * I = exp(π / 3 * I)`. -/
@[expose] noncomputable def omega6 : ℂ := ⟨1 / 2, Real.sqrt 3 / 2⟩

/-- Real part of `omega6`. -/
@[simp] theorem omega6_re : omega6.re = 1 / 2 := rfl

/-- Imaginary part of `omega6`. -/
@[simp] theorem omega6_im : omega6.im = Real.sqrt 3 / 2 := rfl

/-- Linear coordinate `L₁(z) = z.re - z.im / √3`, constant along `+60°` lines `ℓ₁`. -/
@[expose] noncomputable def lineCoord1 (z : ℂ) : ℝ := z.re - z.im / Real.sqrt 3

/-- Coordinate formula for `lineCoord1`. -/
theorem lineCoord1_eq_re_im (z : ℂ) : lineCoord1 z = z.re - z.im / Real.sqrt 3 := rfl

/-- Linear coordinate `L₂(z) = z.re + z.im / √3`, constant along `-60°` lines `ℓ₂`. -/
@[expose] noncomputable def lineCoord2 (z : ℂ) : ℝ := z.re + z.im / Real.sqrt 3

/-- Coordinate formula for `lineCoord2`. -/
theorem lineCoord2_eq_re_im (z : ℂ) : lineCoord2 z = z.re + z.im / Real.sqrt 3 := rfl

theorem omega6_sq : omega6 ^ 2 = omega6 - 1 := by
  apply Complex.ext <;> simp [omega6, sq, Complex.mul_re, Complex.mul_im] <;> nlinarith [
    Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

theorem omega6_conj : starRingEnd ℂ omega6 = 1 - omega6 := by
  apply Complex.ext <;> simp [omega6]; ring

theorem omega6_mul_conj : omega6 * starRingEnd ℂ omega6 = 1 := by
  apply Complex.ext <;> simp [omega6, Complex.mul_re, Complex.mul_im] <;> nlinarith [
    Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

theorem omega6_sub_conj : omega6 - starRingEnd ℂ omega6 = (Real.sqrt 3 : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [omega6]

theorem omega6_add_sq : omega6 + (omega6 - 1) = (Real.sqrt 3 : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [omega6]; ring

theorem omega6_norm : ‖omega6‖ = 1 := by
  rw [Complex.norm_def, Complex.normSq_apply]
  have h : (omega6.re * omega6.re + omega6.im * omega6.im) = 1 := by
    simp [omega6]; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  rw [h, Real.sqrt_one]

theorem omega6_ne_zero : omega6 ≠ 0 := by
  intro h; have := congrArg Complex.re h; simp [omega6] at this

theorem omega6_ne_conj : omega6 ≠ starRingEnd ℂ omega6 := by
  intro h
  have him := congrArg Complex.im h
  simp only [omega6, Complex.conj_im] at him
  have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  linarith

theorem omega6_eq_exp : omega6 = Complex.exp ((Real.pi / 3 : ℝ) * Complex.I) := by
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_three]; simp [omega6]
  · rw [Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_three]; simp [omega6]

theorem lineCoord1_add (z w : ℂ) : lineCoord1 (z + w) = lineCoord1 z + lineCoord1 w := by
  simp only [lineCoord1, Complex.add_re, Complex.add_im]; ring

theorem lineCoord2_add (z w : ℂ) : lineCoord2 (z + w) = lineCoord2 z + lineCoord2 w := by
  simp only [lineCoord2, Complex.add_re, Complex.add_im]; ring

theorem lineCoord1_sub (z w : ℂ) : lineCoord1 (z - w) = lineCoord1 z - lineCoord1 w := by
  simp only [lineCoord1, Complex.sub_re, Complex.sub_im]; ring

theorem lineCoord2_sub (z w : ℂ) : lineCoord2 (z - w) = lineCoord2 z - lineCoord2 w := by
  simp only [lineCoord2, Complex.sub_re, Complex.sub_im]; ring

theorem lineCoord1_ofReal (x : ℝ) : lineCoord1 (x : ℂ) = x := by
  simp [lineCoord1]

theorem lineCoord2_ofReal (x : ℝ) : lineCoord2 (x : ℂ) = x := by
  simp [lineCoord2]

theorem lineCoord1_omega6 : lineCoord1 omega6 = 0 := by
  simp only [lineCoord1, omega6]
  have h : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [h]; ring

theorem lineCoord2_omega6 : lineCoord2 omega6 = 1 := by
  simp only [lineCoord2, omega6]
  have h : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [h]; ring

/-- Key `L₁ / L₂` forward bound at `M₁`: if `angle (-1) u ≥ π / 3` (`u ≠ 0`), then
`0 ≤ lineCoord1 u ∨ 0 ≤ lineCoord2 u`. -/
theorem zero_le_lineCoord_of_angle_neg_one {u : ℂ} (hu : u ≠ 0)
    (hang : Real.pi / 3 ≤ InnerProductGeometry.angle (-1 : ℂ) u) :
    0 ≤ lineCoord1 u ∨ 0 ≤ lineCoord2 u := by
  have hcos : Real.cos (InnerProductGeometry.angle (-1 : ℂ) u) ≤ 1 / 2 := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos])
      (InnerProductGeometry.angle_le_pi _ _) hang
  have hinner : @inner ℝ ℂ _ (-1 : ℂ) u = -u.re := by
    simp [Complex.inner]
  rw [InnerProductGeometry.cos_angle, hinner, norm_neg, norm_one, one_mul] at hcos
  have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hre : -u.re ≤ ‖u‖ / 2 := by
    rw [div_le_iff₀ hnu] at hcos; linarith
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  by_cases hpos : 0 ≤ u.re
  · by_cases him : 0 ≤ u.im
    · right; unfold lineCoord2; have : 0 ≤ u.im / Real.sqrt 3 := div_nonneg him hs3.le; linarith
    · left; unfold lineCoord1
      have : u.im / Real.sqrt 3 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hs3.le
      linarith
  · have hsq : (-2 * u.re) ^ 2 ≤ ‖u‖ ^ 2 := by
      have h0 : 0 ≤ -2 * u.re := by linarith
      have h1 : -2 * u.re ≤ ‖u‖ := by linarith
      nlinarith
    rw [Complex.sq_norm, Complex.normSq_apply] at hsq
    have h3 : 3 * u.re ^ 2 ≤ u.im ^ 2 := by nlinarith
    have hsq3 : (Real.sqrt 3 * (-u.re)) ^ 2 ≤ u.im ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; linarith
    have habs : Real.sqrt 3 * (-u.re) ≤ |u.im| := by
      have h0 : 0 ≤ Real.sqrt 3 * (-u.re) := mul_nonneg hs3.le (by linarith)
      nlinarith [sq_abs u.im, abs_nonneg u.im]
    rcases le_or_gt 0 u.im with him | him
    · right; unfold lineCoord2
      rw [abs_of_nonneg him] at habs
      have : -u.re ≤ u.im / Real.sqrt 3 := (le_div_iff₀ hs3).mpr (by linarith)
      linarith
    · left; unfold lineCoord1
      rw [abs_of_neg him] at habs
      have : -u.re ≤ (-u.im) / Real.sqrt 3 := (le_div_iff₀ hs3).mpr (by linarith)
      rw [neg_div] at this; linarith

/-- Key `L₁ / L₂` backward bound at a left literal vertex: if `v ≠ 0` makes angle `≥ π / 3` with
all three rays `1, omega6, starRingEnd ℂ omega6`, then BOTH `lineCoord1 v ≤ 0` and
`lineCoord2 v ≤ 0`. -/
theorem lineCoords_le_zero_of_left_literal {v : ℂ} (hv : v ≠ 0)
    (h1 : Real.pi / 3 ≤ InnerProductGeometry.angle (1 : ℂ) v)
    (h2 : Real.pi / 3 ≤ InnerProductGeometry.angle omega6 v)
    (h3 : Real.pi / 3 ≤ InnerProductGeometry.angle (starRingEnd ℂ omega6) v) :
    lineCoord1 v ≤ 0 ∧ lineCoord2 v ≤ 0 := by
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hcos_le : ∀ {w : ℂ}, ‖w‖ = 1 → Real.pi / 3 ≤ InnerProductGeometry.angle w v →
      w.re * v.re + w.im * v.im ≤ ‖v‖ / 2 := by
    intro w hw hang
    have hcos : Real.cos (InnerProductGeometry.angle w v) ≤ 1 / 2 := by
      rw [← Real.cos_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos])
        (InnerProductGeometry.angle_le_pi _ _) hang
    rw [InnerProductGeometry.cos_angle, hw, one_mul, div_le_iff₀ hnv] at hcos
    have hin : @inner ℝ ℂ _ w v = w.re * v.re + w.im * v.im := by
      simp [Complex.inner]; ring
    linarith
  have hc1 := hcos_le (by simp) h1
  have hc2 := hcos_le omega6_norm h2
  have hc3 := hcos_le (by rw [Complex.norm_conj, omega6_norm]) h3
  simp only [Complex.one_re, Complex.one_im, one_mul, zero_mul, add_zero] at hc1
  simp only [omega6, Complex.conj_re, Complex.conj_im] at hc2 hc3
  -- From `hc2` and `hc3`: `v.re / 2 + (√3 / 2) * |v.im| ≤ ‖v‖ / 2`, i.e., `v.re + √3 |v.im| ≤ ‖v‖`.
  have habs_le : v.re + Real.sqrt 3 * |v.im| ≤ ‖v‖ := by
    rcases le_or_gt 0 v.im with h | h
    · rw [abs_of_nonneg h]; linarith
    · rw [abs_of_neg h]; linarith
  -- Notice `v.re ≤ 0`: if `v.re > 0`, squaring gives `v.re^2 + 2√3 v.re |v.im| + 3 v.im^2
  -- ≤ v.re^2 + v.im^2`, impossible unless `v.im = 0`, contradicting `hc1 : v.re ≤ ‖v‖ / 2`.
  have hre_le : v.re ≤ 0 := by
    by_contra hpos; push Not at hpos
    have h0 : 0 ≤ v.re + Real.sqrt 3 * |v.im| := by positivity
    have hsq : (v.re + Real.sqrt 3 * |v.im|) ^ 2 ≤ ‖v‖ ^ 2 := by nlinarith
    rw [Complex.sq_norm, Complex.normSq_apply] at hsq
    have hsq3 : (Real.sqrt 3 * |v.im|) ^ 2 = 3 * v.im ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), sq_abs]
    have him0 : v.im = 0 := by
      have hnonneg : 0 ≤ 2 * v.re * (Real.sqrt 3 * |v.im|) := by positivity
      nlinarith
    have hnorm : ‖v‖ = v.re := by
      rw [Complex.norm_def, Complex.normSq_apply, him0]; simp [Real.sqrt_mul_self hpos.le]
    linarith
  -- Now prove `|v.im| / √3 ≤ -v.re`, i.e., `|v.im| ≤ √3 * (-v.re)`.
  -- From `hc2` & `hc3`: `√3 * |v.im| ≤ ‖v‖ - v.re` (note `‖v‖ - v.re ≥ 0`).
  -- Square: `3 v.im^2 ≤ (‖v‖ - v.re)^2 = v.re^2 + v.im^2 - 2 v.re ‖v‖ + v.re^2`, wait:
  -- Better! `v.re + √3 * |v.im| ≤ ‖v‖` does NOT alone force `|v.im| ≤ √3 (-v.re)` when `v.re < 0`!
  -- Wait: CHECK `v = (0, 1)` (90°)!
  -- `angle (1, 0) (0, 1) = 90° ≥ 60°`, `angle (ω) (0, 1) = 30° < 60°`!
  -- Note `hc2` says `(1/2) v.re + (√3/2) v.im ≤ ‖v‖ / 2`, so `v.re + √3 |v.im| ≤ ‖v‖`.
  -- When `v.re + √3 |v.im| ≥ 0`, squaring yields `2 v.im^2 ≤ 2 √3 (-v.re) |v.im|`, i.e.,
  -- `|v.im| ≤ √3 (-v.re)`. When `v.re + √3 |v.im| < 0`, `√3 |v.im| < -v.re ≤ 3 (-v.re)`.
  have hcone : |v.im| ≤ Real.sqrt 3 * (-v.re) := by
    by_cases hsum : 0 ≤ v.re + Real.sqrt 3 * |v.im|
    · have hsq : (v.re + Real.sqrt 3 * |v.im|) ^ 2 ≤ ‖v‖ ^ 2 := by nlinarith
      rw [Complex.sq_norm, Complex.normSq_apply] at hsq
      have hsq3 : (Real.sqrt 3 * |v.im|) ^ 2 = 3 * v.im ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num), sq_abs]
      have h2 : |v.im| ^ 2 ≤ Real.sqrt 3 * (-v.re) * |v.im| := by
        rw [sq_abs]; nlinarith
      rcases eq_or_lt_of_le (abs_nonneg v.im) with h0 | hpos
      · rw [← h0]; exact mul_nonneg hs3.le (by linarith)
      · nlinarith
    · have hlt : Real.sqrt 3 * |v.im| < -v.re := by linarith
      have hs3_ge1 : 1 ≤ Real.sqrt 3 := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      nlinarith [abs_nonneg v.im]
  have hdiv : |v.im| / Real.sqrt 3 ≤ -v.re := (div_le_iff₀ hs3).mpr (by linarith)
  constructor
  · unfold lineCoord1
    have : -v.im / Real.sqrt 3 ≤ |v.im| / Real.sqrt 3 :=
      div_le_div_of_nonneg_right (neg_le_abs v.im) hs3.le
    rw [neg_div] at this; linarith
  · unfold lineCoord2
    have : v.im / Real.sqrt 3 ≤ |v.im| / Real.sqrt 3 :=
      div_le_div_of_nonneg_right (le_abs_self v.im) hs3.le
    linarith

/-- In any straight-line drawing with `TAR ≥ 60°`, any triangle `(u, v, w)` places `ν w` at one of
the two equilateral positions `ν u + omega6 * (ν v - ν u)` or `ν u + conj(omega6) * (ν v - ν u)`. -/
theorem equilateral_third_vertex {V : Type*} {G : SimpleGraph V} {ν : V → ℂ}
    (hD : IsStraightLineDrawing G ν) (ht : Real.pi / 3 ≤ totalAngularResolution G ν)
    {u v w : V} (huv : G.Adj u v) (hvw : G.Adj v w) (huw : G.Adj u w) :
    ν w = ν u + omega6 * (ν v - ν u) ∨ ν w = ν u + starRingEnd ℂ omega6 * (ν v - ν u) := by
  have heq := equilateral_of_pi_div_three_le_tar hD ht huv huw hvw
  have hne : ν v - ν u ≠ 0 := sub_ne_zero.mpr (hD.1.ne huv.ne.symm)
  set q := (ν w - ν u) / (ν v - ν u)
  have hq_norm : ‖q‖ = 1 := by
    rw [norm_div, heq.2.1.symm, div_self (norm_ne_zero_iff.mpr hne)]
  have hang : InnerProductGeometry.angle (ν v - ν u) (ν w - ν u) = Real.pi / 3 := heq.1
  have hq_re : q.re = 1 / 2 := by
    have hcos := congrArg Real.cos hang
    rw [Real.cos_pi_div_three, InnerProductGeometry.cos_angle, heq.2.1.symm] at hcos
    have hin : @inner ℝ ℂ _ (ν v - ν u) (ν w - ν u) =
        ((ν w - ν u) * starRingEnd ℂ (ν v - ν u)).re := by
      simp [Complex.inner, Complex.mul_re]
    have hdiv_re : q.re = ((ν w - ν u) * starRingEnd ℂ (ν v - ν u)).re / ‖ν v - ν u‖ ^ 2 := by
      have hq_eq : q = (ν w - ν u) * starRingEnd ℂ (ν v - ν u) / ((‖ν v - ν u‖ ^ 2 : ℝ) : ℂ) := by
        dsimp only [q]
        rw [div_eq_mul_inv, Complex.inv_def, Complex.normSq_eq_norm_sq]
        push_cast; ring
      rw [hq_eq, Complex.div_ofReal_re]
    rw [hdiv_re, ← hin, sq]
    exact hcos
  have hq_im_sq : q.im ^ 2 = 3 / 4 := by
    have hn2 : ‖q‖ ^ 2 = 1 := by rw [hq_norm, one_pow]
    rw [Complex.sq_norm, Complex.normSq_apply, hq_re] at hn2
    linarith
  have hq_im : q.im = Real.sqrt 3 / 2 ∨ q.im = -(Real.sqrt 3 / 2) := by
    have h : q.im ^ 2 = (Real.sqrt 3 / 2) ^ 2 := by
      rw [hq_im_sq, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    exact sq_eq_sq_iff_eq_or_eq_neg.mp h
  have hw_eq : ν w = ν u + q * (ν v - ν u) := by
    dsimp only [q]; rw [div_mul_cancel₀ _ hne]; ring
  rcases hq_im with him | him
  · left; rw [hw_eq]; congr 2; apply Complex.ext <;> simp [omega6, hq_re, him]
  · right; rw [hw_eq]; congr 2; apply Complex.ext <;> simp [omega6, hq_re, him]

/-- Two distinct vertices `w₁ ≠ w₂` forming triangles on a shared edge `u - v` in a `TAR ≥ 60°`
drawing must lie on opposite equilateral sides of `u - v`. -/
theorem equilateral_opposite_third {V : Type*} {G : SimpleGraph V} {ν : V → ℂ}
    (hD : IsStraightLineDrawing G ν) (ht : Real.pi / 3 ≤ totalAngularResolution G ν)
    {u v w₁ w₂ : V} (huv : G.Adj u v)
    (hvw₂ : G.Adj v w₂) (huw₂ : G.Adj u w₂) (hne : w₁ ≠ w₂) :
    (ν w₁ = ν u + omega6 * (ν v - ν u) → ν w₂ = ν u + starRingEnd ℂ omega6 * (ν v - ν u)) ∧
    (ν w₁ = ν u + starRingEnd ℂ omega6 * (ν v - ν u) → ν w₂ = ν u + omega6 * (ν v - ν u)) := by
  have h2 := equilateral_third_vertex hD ht huv hvw₂ huw₂
  refine ⟨fun h1 ↦ ?_, fun h1 ↦ ?_⟩
  · rcases h2 with h | h
    · exact (hne (hD.1 (h1.trans h.symm))).elim
    · exact h
  · rcases h2 with h | h
    · exact h
    · exact (hne (hD.1 (h1.trans h.symm))).elim

/-- **Exact `60°` spacing at a degree-`6` vertex**: if six nonzero vectors `z : Fin 6 → ℂ` have
pairwise angles at least `π / 3`, then every `z k / ‖z k‖` equals `(z 0 / ‖z 0‖) * omega6 ^ r`
for a unique `r : Fin 6` (and conversely every `r : Fin 6` is attained by a unique `k : Fin 6`). -/
theorem degree_six_unit_rays {z : Fin 6 → ℂ} (hz : ∀ k : Fin 6, z k ≠ 0)
    (hang : ∀ a b : Fin 6, a ≠ b → Real.pi / 3 ≤ InnerProductGeometry.angle (z a) (z b)) :
    ∀ r : Fin 6, ∃ k : Fin 6, z k / (‖z k‖ : ℂ) = (z 0 / (‖z 0‖ : ℂ)) * omega6 ^ r.1 := by
  -- Lift `(z k / z 0).arg` to `t k ∈ [0, 2π)` via `toIcoMod`, sort them as `0 = s 0 < ... < s 5`,
  -- and deduce every adjacent gap equals `π / 3`!
  let u : Fin 6 → ℂ := fun k ↦ (z k / z 0) / (‖z k / z 0‖ : ℂ)
  have hu_norm : ∀ k : Fin 6, ‖u k‖ = 1 := fun k ↦ by
    have hne : z k / z 0 ≠ 0 := div_ne_zero (hz k) (hz 0)
    dsimp only [u]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hne)]
  have hu_ne : ∀ k : Fin 6, u k ≠ 0 := fun k h ↦ by
    have := hu_norm k; rw [h, norm_zero] at this; norm_num at this
  have hu0 : u 0 = 1 := by
    dsimp only [u]; rw [div_self (hz 0), norm_one, Complex.ofReal_one, div_one]
  let t : Fin 6 → ℝ := fun k ↦
    if 0 ≤ (u k).arg then (u k).arg else (u k).arg + 2 * Real.pi
  have ht_mem : ∀ k : Fin 6, 0 ≤ t k ∧ t k < 2 * Real.pi := fun k ↦ by
    dsimp only [t]
    split_ifs with h
    · exact ⟨h, lt_of_le_of_lt (Complex.arg_le_pi _) (by linarith [Real.pi_pos])⟩
    · have := Complex.neg_pi_lt_arg (u k); exact ⟨by linarith, by linarith⟩
  have ht0 : t 0 = 0 := by simp [t, hu0]
  have hu_eq_exp : ∀ k : Fin 6, u k = Complex.exp ((t k : ℂ) * Complex.I) := fun k ↦ by
    have h1 := Complex.norm_mul_exp_arg_mul_I (u k)
    rw [hu_norm k, Complex.ofReal_one, one_mul] at h1
    dsimp only [t]; split_ifs with h
    · exact h1.symm
    · rw [Complex.ofReal_add, add_mul, Complex.exp_add]
      have h2pi : Complex.exp ((2 * Real.pi : ℝ) * Complex.I) = 1 := by
        simpa [mul_comm] using Complex.exp_two_pi_mul_I
      rw [show ((2 * Real.pi : ℝ) : ℂ) * Complex.I = (2 * Real.pi : ℝ) * Complex.I by
        push_cast; rfl, h2pi, mul_one]
      exact h1.symm
  have hgap_abs : ∀ a b : Fin 6, a ≠ b →
      Real.pi / 3 ≤ |t a - t b| ∧ |t a - t b| ≤ 5 * Real.pi / 3 := by
    intro a b hab
    have h_ang : InnerProductGeometry.angle (z a) (z b) =
        InnerProductGeometry.angle (u a) (u b) := by
      have ha : z a ≠ 0 := hz a; have hb : z b ≠ 0 := hz b; have h0 : z 0 ≠ 0 := hz 0
      rw [angle_eq_abs_arg_div ha hb, angle_eq_abs_arg_div (hu_ne a) (hu_ne b)]
      have hratio : u b / u a = (‖z a / z 0‖ / ‖z b / z 0‖ : ℝ) * (z b / z a) := by
        dsimp only [u]
        have hna : (‖z a / z 0‖ : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (div_ne_zero ha h0))
        have hnb : (‖z b / z 0‖ : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (div_ne_zero hb h0))
        push_cast; field_simp [ha, hb, h0, hna, hnb]
      have hpos : 0 < ‖z a / z 0‖ / ‖z b / z 0‖ :=
        div_pos (norm_pos_iff.mpr (div_ne_zero ha h0)) (norm_pos_iff.mpr (div_ne_zero hb h0))
      rw [hratio, Complex.arg_real_mul _ hpos]
    have hge : Real.pi / 3 ≤ InnerProductGeometry.angle (u a) (u b) := h_ang ▸ hang a b hab
    have hcos_le : Real.cos (t a - t b) ≤ 1 / 2 := by
      have hcos_ang : Real.cos (InnerProductGeometry.angle (u a) (u b)) ≤ 1 / 2 := by
        rw [← Real.cos_pi_div_three]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos])
          (InnerProductGeometry.angle_le_pi _ _) hge
      rw [InnerProductGeometry.cos_angle, hu_norm a, hu_norm b, mul_one, div_one] at hcos_ang
      have hin : @inner ℝ ℂ _ (u a) (u b) = Real.cos (t a - t b) := by
        rw [hu_eq_exp a, hu_eq_exp b]
        simp only [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im,
          Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
        rw [Real.cos_sub]; ring
      linarith
    have hlt2pi : |t a - t b| < 2 * Real.pi := by
      have ha := ht_mem a; have hb := ht_mem b
      rw [abs_lt]; constructor <;> linarith
    constructor
    · by_contra hlt; push Not at hlt
      have hcos_gt : 1 / 2 < Real.cos (t a - t b) := by
        rw [← Real.cos_abs (t a - t b), ← Real.cos_pi_div_three]
        exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hlt
      linarith
    · by_contra hgt; push Not at hgt
      have hsub_lt : 2 * Real.pi - |t a - t b| < Real.pi / 3 := by linarith
      have hsub_pos : 0 ≤ 2 * Real.pi - |t a - t b| := by linarith
      have hcos_gt : 1 / 2 < Real.cos (t a - t b) := by
        rw [← Real.cos_abs (t a - t b),
          show Real.cos |t a - t b| = Real.cos (2 * Real.pi - |t a - t b|) by
            rw [← Real.cos_neg (2 * Real.pi - |t a - t b|),
              show -(2 * Real.pi - |t a - t b|) = |t a - t b| - 2 * Real.pi by ring,
              Real.cos_sub_two_pi],
          ← Real.cos_pi_div_three]
        exact Real.cos_lt_cos_of_nonneg_of_le_pi hsub_pos (by linarith [Real.pi_pos]) hsub_lt
      linarith
  have ht_inj : Injective t := fun a b hab ↦ by
    by_contra hne
    have h := (hgap_abs a b hne).1
    rw [hab, sub_self, abs_zero] at h
    linarith [Real.pi_pos]
  -- Sort the 6 values `t k` via `Finset.orderEmbOfFin`!
  let S : Finset ℝ := Finset.univ.image t
  have hS_card : S.card = 6 := by
    rw [Finset.card_image_of_injective _ ht_inj, Finset.card_univ, Fintype.card_fin]
  let e : Fin 6 ↪o ℝ := S.orderEmbOfFin hS_card
  have he_mem : ∀ r : Fin 6, ∃ k : Fin 6, t k = e r := fun r ↦ by
    have hm : e r ∈ S := Finset.orderEmbOfFin_mem S hS_card r
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hm
    exact ⟨k, hk⟩
  have he_gap : ∀ r : Fin 5, Real.pi / 3 ≤ e r.succ - e r.castSucc := fun r ↦ by
    obtain ⟨a, ha⟩ := he_mem r.succ
    obtain ⟨b, hb⟩ := he_mem r.castSucc
    have hlt : e r.castSucc < e r.succ := e.strictMono r.castSucc_lt_succ
    have hne : a ≠ b := fun h ↦ hlt.ne (hb.symm.trans (h ▸ ha))
    have h1 := (hgap_abs a b hne).1
    rw [ha, hb, abs_of_pos (sub_pos.mpr hlt)] at h1
    exact h1
  have he0 : e 0 = 0 := by
    have h0mem : (0 : ℝ) ∈ S := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, ht0⟩
    obtain ⟨k, hk⟩ := he_mem 0
    have hge0 : 0 ≤ e 0 := hk ▸ (ht_mem k).1
    have hle0 : e 0 ≤ 0 := by
      have : ∃ r : Fin 6, e r = 0 := by
        have hrange := Finset.range_orderEmbOfFin S hS_card
        have hm : (0 : ℝ) ∈ Set.range e := hrange.symm ▸ Finset.mem_coe.mpr h0mem
        exact hm
      obtain ⟨r, hr⟩ := this
      exact (e.monotone (Fin.zero_le r)).trans hr.le
    linarith
  have he5_le : e 5 ≤ 5 * Real.pi / 3 := by
    obtain ⟨a, ha⟩ := he_mem 5
    have hne : a ≠ 0 := fun h ↦ by
      have h05 : e 0 < e 5 := e.strictMono (by decide)
      rw [he0, ← ha, h, ht0] at h05; exact lt_irrefl 0 h05
    have h2 := (hgap_abs a 0 hne).2
    rw [ha, ht0, sub_zero, abs_of_nonneg (ha ▸ (ht_mem a).1)] at h2
    exact h2
  have he_eq : ∀ r : Fin 6, e r = (r.1 : ℝ) * (Real.pi / 3) := by
    have h01 : Real.pi / 3 ≤ e 1 - e 0 := he_gap 0
    have h12 : Real.pi / 3 ≤ e 2 - e 1 := he_gap 1
    have h23 : Real.pi / 3 ≤ e 3 - e 2 := he_gap 2
    have h34 : Real.pi / 3 ≤ e 4 - e 3 := he_gap 3
    have h45 : Real.pi / 3 ≤ e 5 - e 4 := he_gap 4
    intro r; fin_cases r <;> dsimp <;> linarith
  -- Finally, match each `r : Fin 6` to `k` with `t k = r * (π / 3)`!
  intro r
  obtain ⟨k, hk⟩ := he_mem r
  refine ⟨k, ?_⟩
  have huk : u k = omega6 ^ r.1 := by
    rw [hu_eq_exp k, hk, he_eq r, omega6_eq_exp, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have hzk : z k / (‖z k‖ : ℂ) = (z 0 / (‖z 0‖ : ℂ)) * u k := by
    dsimp only [u]
    have ha : z k ≠ 0 := hz k; have h0 : z 0 ≠ 0 := hz 0
    have hna : (‖z k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha)
    have hn0 : (‖z 0‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
    rw [norm_div, Complex.ofReal_div]
    field_simp [ha, h0, hna, hn0]
  rw [hzk, huk]

end EquilateralGeometry

section FrameAndGadgetRigidity

/-- Normalize a drawing `ν` of `(tarGraphCore φ).induced` with `TAR ≥ π / 3` by similarity +
optional conjugation so that `botLo 0 ↦ 0`, `botLo 1 ↦ 1`, `botHi 0 ↦ omega6`. -/
theorem exists_normalized_tarGraphCore_drawing {φ : CNF ℕ}
    (hmem : tarGraphCore φ ∈ HasTARGeSixty) :
    ∃ ν : {v // v ∈ (tarGraphCore φ).vertices} → ℂ,
      IsStraightLineDrawing (tarGraphCore φ).induced ν ∧
      Real.pi / 3 ≤ totalAngularResolution (tarGraphCore φ).induced ν ∧
      ν ⟨botLo 0, mem_botLo (by simp [frameSpan])⟩ = 0 ∧
      ν ⟨botLo 1, mem_botLo (by simp [frameSpan])⟩ = 1 ∧
      ν ⟨botHi 0, mem_botHi (by simp [frameSpan])⟩ = omega6 := by
  obtain ⟨ν₀, hD₀, ht₀⟩ := hmem
  let n := φ.vars.length
  let m := φ.length
  let K := frameSpan n m
  have hK1 : 1 ≤ frameSpan n m := by rw [frameSpan_eq_add]; omega
  let v0 : {v // v ∈ (tarGraphCore φ).vertices} := ⟨botLo 0, mem_botLo (Nat.zero_le _)⟩
  let v1 : {v // v ∈ (tarGraphCore φ).vertices} := ⟨botLo 1, mem_botLo hK1⟩
  let vh : {v // v ∈ (tarGraphCore φ).vertices} := ⟨botHi 0, mem_botHi (Nat.zero_le _)⟩
  have hne01 : v0 ≠ v1 := fun h ↦ by
    have := congrArg (fun x : {v // v ∈ (tarGraphCore φ).vertices} ↦ x.1.unpair) h
    simp [v0, v1] at this
  have hscale : (ν₀ v1 - ν₀ v0)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.mpr (hD₀.1.ne hne01.symm))
  let a := (ν₀ v1 - ν₀ v0)⁻¹
  let b := -a * ν₀ v0
  let ν₁ : {v // v ∈ (tarGraphCore φ).vertices} → ℂ := fun v ↦ a * ν₀ v + b
  have hD₁ : IsStraightLineDrawing (tarGraphCore φ).induced ν₁ := by
    refine ⟨fun x y h ↦ hD₀.1 (mul_left_cancel₀ hscale (add_right_cancel h)),
      fun {u v} huv w hw ↦ ?_⟩
    refine hD₀.2 huv w ?_
    rcases hw with ⟨s, t, hs, ht, hst, hcomb⟩
    refine ⟨s, t, hs, ht, hst, mul_left_cancel₀ hscale ?_⟩
    have h1 : a * (s • ν₀ u + t • ν₀ v) + b = s • (a * ν₀ u + b) + t • (a * ν₀ v + b) := by
      simp only [Complex.real_smul]
      calc a * (↑s * ν₀ u + ↑t * ν₀ v) + b
          = a * (↑s * ν₀ u + ↑t * ν₀ v) + (↑(s + t)) * b := by rw [hst]; simp
        _ = ↑s * (a * ν₀ u + b) + ↑t * (a * ν₀ v + b) := by push_cast; ring
    exact add_right_cancel (h1.trans hcomb)
  have ht₁ : Real.pi / 3 ≤ totalAngularResolution (tarGraphCore φ).induced ν₁ := by
    rwa [totalAngularResolution_comp_similarity ν₀ hscale b]
  have hv0_1 : ν₁ v0 = 0 := by dsimp only [ν₁, b]; ring
  have hv1_1 : ν₁ v1 = 1 := by
    dsimp only [ν₁, a, b]
    rw [show (ν₀ v1 - ν₀ v0)⁻¹ * ν₀ v1 + -(ν₀ v1 - ν₀ v0)⁻¹ * ν₀ v0 =
      (ν₀ v1 - ν₀ v0)⁻¹ * (ν₀ v1 - ν₀ v0) by ring]
    exact inv_mul_cancel₀ (sub_ne_zero.mpr (hD₀.1.ne hne01.symm))
  have hadj01 : (tarGraphCore φ).induced.Adj v0 v1 := by
    rw [Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.toSimpleGraph_adj]
    refine ⟨fun h ↦ hne01 (Subtype.ext h), Or.inl ?_⟩
    rw [tarGraphCore_edges_eq, List.mem_append, List.mem_append]
    exact Or.inl (Or.inl (mem_tarFrameEdges_iff.mpr
      (Or.inl ⟨0, by rw [frameSpan_eq_add]; omega, Or.inl rfl⟩)))
  have hadj1h : (tarGraphCore φ).induced.Adj v1 vh := by
    rw [Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.toSimpleGraph_adj]
    refine ⟨ne_of_unpair_ne (by simp [v1, vh]), Or.inr ?_⟩
    rw [tarGraphCore_edges_eq, List.mem_append, List.mem_append]
    exact Or.inl (Or.inl (mem_tarFrameEdges_iff.mpr
      (Or.inl ⟨0, by rw [frameSpan_eq_add]; omega, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩)))
  have hadj0h : (tarGraphCore φ).induced.Adj v0 vh := by
    rw [Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.toSimpleGraph_adj]
    refine ⟨ne_of_unpair_ne (by simp [v0, vh]), Or.inl ?_⟩
    rw [tarGraphCore_edges_eq, List.mem_append, List.mem_append]
    exact Or.inl (Or.inl (mem_tarFrameEdges_iff.mpr
      (Or.inl ⟨0, by rw [frameSpan_eq_add]; omega, Or.inr (Or.inr (Or.inl rfl))⟩)))
  rcases equilateral_third_vertex hD₁ ht₁ hadj01 hadj1h hadj0h with hh | hh
  · refine ⟨ν₁, hD₁, ht₁, hv0_1, hv1_1, ?_⟩
    simpa [hv0_1, hv1_1] using hh
  · -- Conjugate `ν₁`!
    let ν₂ : {v // v ∈ (tarGraphCore φ).vertices} → ℂ := fun v ↦ starRingEnd ℂ (ν₁ v)
    have hD₂ : IsStraightLineDrawing (tarGraphCore φ).induced ν₂ := by
      refine ⟨fun x y h ↦ hD₁.1 (starRingEnd ℂ |>.injective h), fun {u v} huv w hw ↦ ?_⟩
      refine hD₁.2 huv w ?_
      rcases hw with ⟨s, t, hs, ht, hst, hcomb⟩
      refine ⟨s, t, hs, ht, hst, starRingEnd ℂ |>.injective ?_⟩
      simpa only [map_add, map_mul, Complex.real_smul, Complex.conj_ofReal] using hcomb
    have ht₂ : Real.pi / 3 ≤ totalAngularResolution (tarGraphCore φ).induced ν₂ := by
      rwa [totalAngularResolution_comp_conj ν₁]
    refine ⟨ν₂, hD₂, ht₂, ?_, ?_, ?_⟩
    · dsimp only [ν₂]; rw [hv0_1]; simp
    · dsimp only [ν₂]; rw [hv1_1]; simp
    · dsimp only [ν₂]; rw [hh, hv0_1, hv1_1]; simp

/-! ### Auxiliary algebraic and adjacency lemmas for `tarGraphCore φ` -/

theorem omega6_mul_one_sub : omega6 * (1 - omega6) = 1 := by
  rw [← omega6_conj]; exact omega6_mul_conj

theorem omega6_pow_three : omega6 ^ 3 = -1 := by
  calc omega6 ^ 3 = omega6 * omega6 ^ 2 := by ring
    _ = omega6 * (omega6 - 1) := by rw [omega6_sq]
    _ = omega6 ^ 2 - omega6 := by ring
    _ = -1 := by rw [omega6_sq]; ring

theorem two_mul_omega6_sub_one : 2 * omega6 - 1 = (Real.sqrt 3 : ℂ) * Complex.I := by
  rw [← omega6_add_sq]; ring

theorem eq_third_omega {V : Type*} {G : SimpleGraph V} {ν : V → ℂ}
    (hD : IsStraightLineDrawing G ν) (ht : Real.pi / 3 ≤ totalAngularResolution G ν)
    {u v w₂ : V} (w₁ : V) (huv : G.Adj u v) (hvw₂ : G.Adj v w₂) (huw₂ : G.Adj u w₂)
    (hne : w₁ ≠ w₂) (h1 : ν w₁ = ν u + (1 - omega6) * (ν v - ν u)) :
    ν w₂ = ν u + omega6 * (ν v - ν u) :=
  (equilateral_opposite_third hD ht huv hvw₂ huw₂ hne).2 (by rwa [omega6_conj])

theorem eq_third_one_sub_omega {V : Type*} {G : SimpleGraph V} {ν : V → ℂ}
    (hD : IsStraightLineDrawing G ν) (ht : Real.pi / 3 ≤ totalAngularResolution G ν)
    {u v w₂ : V} (w₁ : V) (huv : G.Adj u v) (hvw₂ : G.Adj v w₂) (huw₂ : G.Adj u w₂)
    (hne : w₁ ≠ w₂) (h1 : ν w₁ = ν u + omega6 * (ν v - ν u)) :
    ν w₂ = ν u + (1 - omega6) * (ν v - ν u) := by
  rw [← omega6_conj]
  exact (equilateral_opposite_third hD ht huv hvw₂ huw₂ hne).1 h1

theorem adj_of_frame_mem {φ : CNF ℕ}
    {u v : {x // x ∈ (tarGraphCore φ).vertices}}
    (hne : u.1 ≠ v.1) (hmem : (u.1, v.1) ∈ tarFrameEdges φ.vars.length φ.length) :
    (tarGraphCore φ).induced.Adj u v := by
  rw [Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.toSimpleGraph_adj]
  refine ⟨hne, Or.inl ?_⟩
  rw [tarGraphCore_edges_eq, List.mem_append, List.mem_append]
  exact Or.inl (Or.inl hmem)

theorem adj_of_var_mem {φ : CNF ℕ}
    {u v : {x // x ∈ (tarGraphCore φ).vertices}}
    (hne : u.1 ≠ v.1) (hmem : (u.1, v.1) ∈ tarVarEdges φ.vars.length φ.length) :
    (tarGraphCore φ).induced.Adj u v := by
  rw [Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.toSimpleGraph_adj]
  refine ⟨hne, Or.inl ?_⟩
  rw [tarGraphCore_edges_eq, List.mem_append, List.mem_append]
  exact Or.inl (Or.inr hmem)

theorem adj_of_path_mem {φ : CNF ℕ}
    {u v : {x // x ∈ (tarGraphCore φ).vertices}}
    (hne : u.1 ≠ v.1) (hmem : (u.1, v.1) ∈ tarPathEdges (clauseLitLinks φ)) :
    (tarGraphCore φ).induced.Adj u v := by
  rw [Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.toSimpleGraph_adj]
  refine ⟨hne, Or.inl ?_⟩
  rw [tarGraphCore_edges_eq, List.mem_append]
  exact Or.inr hmem

theorem frame_strip_edge {n m r : ℕ} (hr : r < frameSpan n m) {e : ℕ × ℕ}
    (he : e ∈ [(botLo r, botLo (r + 1)), (botHi r, botHi (r + 1)),
      (botLo r, botHi r), (botHi r, botLo (r + 1)),
      (topLo r, topLo (r + 1)), (topHi r, topHi (r + 1)),
      (topLo r, topHi (r + 1)), (topHi (r + 1), topLo (r + 1)),
      (topHi r, topLo r)]) :
    e ∈ tarFrameEdges n m :=
  mem_tarFrameEdges_iff.mpr (Or.inl ⟨r, hr, by
    simpa only [List.mem_cons, List.not_mem_nil, or_false, or_assoc] using he⟩)

theorem frame_clause_edge {n m j : ℕ} (hj : j < m) {e : ℕ × ℕ}
    (he : e ∈ [(clCenter j, clRungL (frameSpan n m) m j),
      (clCenter j, clRungR (frameSpan n m) m j),
      (clCenter j, clVert j),
      (clCenter j, clRungR (frameSpan n m) m (j + 1)),
      (clCenter j, clRungL (frameSpan n m) m (j + 1)),
      (clRungL (frameSpan n m) m j, clRungR (frameSpan n m) m j),
      (clRungR (frameSpan n m) m j, clVert j),
      (clVert j, clRungR (frameSpan n m) m (j + 1)),
      (clRungR (frameSpan n m) m (j + 1), clRungL (frameSpan n m) m (j + 1))]) :
    e ∈ tarFrameEdges n m :=
  mem_tarFrameEdges_iff.mpr (Or.inr (Or.inr ⟨j, hj, by
    simpa only [List.mem_cons, List.not_mem_nil, or_false, or_assoc] using he⟩))

theorem var_outer_edge {n m i : ℕ} (hi : i < n) {e : ℕ × ℕ}
    (he : e ∈ [(botHi (i + 1), varL i 0), (botHi (i + 1), varR i 0), (varL i 0, varR i 0),
      (varApex i, varL i (m + 2)), (varApex i, varR i (m + 2)),
      (topLo (i + 1), connL i), (topLo (i + 1), connR i), (connL i, connR i),
      (varApex i, connL i), (varApex i, connR i)]) :
    e ∈ tarVarEdges n m :=
  mem_tarVarEdges_iff.mpr ⟨i, hi, Or.inl (by
    simpa only [List.mem_cons, List.not_mem_nil, or_false, or_assoc] using he)⟩

theorem var_hex_edge {n m i h : ℕ} (hi : i < n) (hh : h < m + 2) {e : ℕ × ℕ}
    (he : e ∈ [(varMid i h, varL i h), (varMid i h, varR i h),
      (varMid i h, varPos i h), (varMid i h, varR i (h + 1)),
      (varMid i h, varL i (h + 1)), (varMid i h, varNeg i h),
      (varL i h, varR i h), (varR i h, varPos i h),
      (varPos i h, varR i (h + 1)), (varR i (h + 1), varL i (h + 1)),
      (varL i (h + 1), varNeg i h), (varNeg i h, varL i h)]) :
    e ∈ tarVarEdges n m :=
  mem_tarVarEdges_iff.mpr ⟨i, hi, Or.inr ⟨h, hh, by
    simpa only [List.mem_cons, List.not_mem_nil, or_false, or_assoc] using he⟩⟩

/-- Rigidity of the bottom strip: `botLo r ↦ r` and `botHi r ↦ r + omega6` for all `r ≤ K`. -/
theorem bot_strip_coords {φ : CNF ℕ}
    {ν : {v // v ∈ (tarGraphCore φ).vertices} → ℂ}
    (hD : IsStraightLineDrawing (tarGraphCore φ).induced ν)
    (ht : Real.pi / 3 ≤ totalAngularResolution (tarGraphCore φ).induced ν)
    (h0 : ν ⟨botLo 0, mem_botLo (Nat.zero_le _)⟩ = 0)
    (h1 : ν ⟨botLo 1, mem_botLo (by rw [frameSpan_eq_add]; omega)⟩ = 1)
    (hh0 : ν ⟨botHi 0, mem_botHi (Nat.zero_le _)⟩ = omega6) :
    ∀ r (hr : r ≤ frameSpan φ.vars.length φ.length),
      ν ⟨botLo r, mem_botLo hr⟩ = (r : ℂ) ∧
      ν ⟨botHi r, mem_botHi hr⟩ = (r : ℂ) + omega6 := by
  set n := φ.vars.length; set m := φ.length; set K := frameSpan n m
  have hinv : ∀ r, (hr : r ≤ K) →
      ν ⟨botLo r, mem_botLo hr⟩ = (r : ℂ) ∧
      ν ⟨botHi r, mem_botHi hr⟩ = (r : ℂ) + omega6 ∧
      (∀ hr1 : r + 1 ≤ K, ν ⟨botLo (r + 1), mem_botLo hr1⟩ = ((r + 1 : ℕ) : ℂ)) := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨by simpa using h0, by simpa using hh0, fun _ ↦ by simpa using h1⟩
    | succ r ih =>
      intro hr
      have hr0 : r ≤ K := by omega
      have hrl : r < K := by omega
      obtain ⟨hlo_r, hhi_r, hlo_r1_fn⟩ := ih hr0
      have hlo_r1 : ν ⟨botLo (r + 1), mem_botLo hr⟩ = ((r + 1 : ℕ) : ℂ) := hlo_r1_fn hr
      have he_hr_lr1 : (tarGraphCore φ).induced.Adj
          ⟨botHi r, mem_botHi hr0⟩ ⟨botLo (r + 1), mem_botLo hr⟩ :=
        adj_of_frame_mem (ne_of_unpair_ne (by simp))
          (frame_strip_edge hrl (by simp))
      have he_lr1_hr1 : (tarGraphCore φ).induced.Adj
          ⟨botLo (r + 1), mem_botLo hr⟩ ⟨botHi (r + 1), mem_botHi hr⟩ := by
        by_cases hlt : r + 1 < K
        · exact adj_of_frame_mem (ne_of_unpair_ne (by simp))
            (frame_strip_edge hlt (by simp))
        · have heq : r + 1 = K := by omega
          refine adj_of_frame_mem (ne_of_unpair_ne (by simp)) ?_
          exact mem_tarFrameEdges_iff.mpr (Or.inr (Or.inl (by simp [K, n, m, heq])))
      have he_hr_hr1 : (tarGraphCore φ).induced.Adj
          ⟨botHi r, mem_botHi hr0⟩ ⟨botHi (r + 1), mem_botHi hr⟩ :=
        adj_of_frame_mem (ne_of_unpair_ne (by simp))
          (frame_strip_edge hrl (by simp))
      have hhi_r1 : ν ⟨botHi (r + 1), mem_botHi hr⟩ = ((r + 1 : ℕ) : ℂ) + omega6 := by
        have hstep := eq_third_omega hD ht ⟨botLo r, mem_botLo hr0⟩
          he_hr_lr1 he_lr1_hr1 he_hr_hr1
          (fun h ↦ ne_of_unpair_ne (by simp) (congrArg Subtype.val h))
          (by rw [hlo_r, hhi_r, hlo_r1]; push_cast; linear_combination -omega6_sq)
        rw [hstep, hhi_r, hlo_r1]; push_cast; linear_combination -omega6_sq
      refine ⟨hlo_r1, hhi_r1, fun hr2 ↦ ?_⟩
      have hlt : r + 1 < K := by omega
      have he_hr1_lr2 : (tarGraphCore φ).induced.Adj
          ⟨botHi (r + 1), mem_botHi hr⟩ ⟨botLo (r + 2), mem_botLo hr2⟩ :=
        adj_of_frame_mem (ne_of_unpair_ne (by simp))
          (frame_strip_edge hlt (by simp))
      have he_lr1_lr2 : (tarGraphCore φ).induced.Adj
          ⟨botLo (r + 1), mem_botLo hr⟩ ⟨botLo (r + 2), mem_botLo hr2⟩ :=
        adj_of_frame_mem (ne_of_unpair_ne (by simp))
          (frame_strip_edge hlt (by simp))
      have hstep := eq_third_one_sub_omega hD ht ⟨botHi r, mem_botHi hr0⟩
        he_lr1_hr1 he_hr1_lr2 he_lr1_lr2
        (fun h ↦ ne_of_unpair_ne (by simp) (congrArg Subtype.val h))
        (by rw [hhi_r, hlo_r1, hhi_r1]; push_cast; linear_combination -omega6_sq)
      rw [hstep, hlo_r1, hhi_r1]; push_cast; linear_combination -omega6_sq
  exact fun r hr ↦ ⟨(hinv r hr).1, (hinv r hr).2.1⟩

/-- Rigidity of the right-hand vertical clause stack: every clause rung, center, and clause vertex
is uniquely positioned along the vertical column at `Re = K + 1/2` / `K + 1`. -/
theorem clause_stack_coords {φ : CNF ℕ}
    {ν : {v // v ∈ (tarGraphCore φ).vertices} → ℂ}
    (hD : IsStraightLineDrawing (tarGraphCore φ).induced ν)
    (ht : Real.pi / 3 ≤ totalAngularResolution (tarGraphCore φ).induced ν)
    (hbot : ∀ r (hr : r ≤ frameSpan φ.vars.length φ.length),
      ν ⟨botLo r, mem_botLo hr⟩ = (r : ℂ) ∧
      ν ⟨botHi r, mem_botHi hr⟩ = (r : ℂ) + omega6) :
    (∀ j (hj : j ≤ φ.length),
      ν ⟨clRungL (frameSpan φ.vars.length φ.length) φ.length j, mem_clRungL hj⟩ =
        ((frameSpan φ.vars.length φ.length - 1 : ℕ) : ℂ) + omega6 + (j : ℂ) * (2 * omega6 - 1) ∧
      ν ⟨clRungR (frameSpan φ.vars.length φ.length) φ.length j, mem_clRungR hj⟩ =
        (frameSpan φ.vars.length φ.length : ℂ) + omega6 + (j : ℂ) * (2 * omega6 - 1)) ∧
    (∀ j (hj : j < φ.length),
      ν ⟨clCenter j, mem_clCenter hj⟩ =
        ((frameSpan φ.vars.length φ.length - 1 : ℕ) : ℂ) + 2 * omega6 +
          (j : ℂ) * (2 * omega6 - 1) ∧
      ν ⟨clVert j, mem_clVert hj⟩ =
        (frameSpan φ.vars.length φ.length : ℂ) + 2 * omega6 + (j : ℂ) * (2 * omega6 - 1)) := by
  let n := φ.vars.length; let m := φ.length; let K := frameSpan n m
  have hK2 : 2 ≤ K := by dsimp only [K]; rw [frameSpan_eq_add]; omega
  have hKm1_le : K - 1 ≤ frameSpan φ.vars.length φ.length := by dsimp only [K, n, m]; omega
  have hKcast : ((K - 1 : ℕ) : ℂ) + 1 = (K : ℂ) := by
    exact_mod_cast (show K - 1 + 1 = K by omega)
  have hinv : ∀ j (hj : j ≤ m),
      ν ⟨clRungL K m j, mem_clRungL hj⟩ =
        ((K - 1 : ℕ) : ℂ) + omega6 + (j : ℂ) * (2 * omega6 - 1) ∧
      ν ⟨clRungR K m j, mem_clRungR hj⟩ =
        (K : ℂ) + omega6 + (j : ℂ) * (2 * omega6 - 1) ∧
      (∀ hj' : j < m,
        ν ⟨clCenter j, mem_clCenter hj'⟩ =
          ((K - 1 : ℕ) : ℂ) + 2 * omega6 + (j : ℂ) * (2 * omega6 - 1) ∧
        ν ⟨clVert j, mem_clVert hj'⟩ =
          (K : ℂ) + 2 * omega6 + (j : ℂ) * (2 * omega6 - 1)) := by
    intro j
    induction j with
    | zero =>
      intro _
      have hL0 : clRungL K m 0 = botHi (K - 1) := clRungL_zero K m
      have hR0 : clRungR K m 0 = botHi K := clRungR_zero K m
      have hvL0 : ν ⟨clRungL K m 0, mem_clRungL (Nat.zero_le _)⟩ =
          ((K - 1 : ℕ) : ℂ) + omega6 + ((0 : ℕ) : ℂ) * (2 * omega6 - 1) := by
        have h := (hbot (K - 1) hKm1_le).2
        have heq : (⟨clRungL K m 0, mem_clRungL (Nat.zero_le _)⟩ :
            {v // v ∈ (tarGraphCore φ).vertices}) = ⟨botHi (K - 1), mem_botHi hKm1_le⟩ :=
          Subtype.ext hL0
        rw [heq, h]; simp
      have hvR0 : ν ⟨clRungR K m 0, mem_clRungR (Nat.zero_le _)⟩ =
          (K : ℂ) + omega6 + ((0 : ℕ) : ℂ) * (2 * omega6 - 1) := by
        have h := (hbot K le_rfl).2
        have heq : (⟨clRungR K m 0, mem_clRungR (Nat.zero_le _)⟩ :
            {v // v ∈ (tarGraphCore φ).vertices}) = ⟨botHi K, mem_botHi le_rfl⟩ :=
          Subtype.ext hR0
        rw [heq, h]; simp
      have hb0_val : ν ⟨botLo K, mem_botLo le_rfl⟩ =
          ((K - 1 : ℕ) : ℂ) + 1 + ((0 : ℕ) : ℂ) * (2 * omega6 - 1) := by
        rw [(hbot K le_rfl).1, ← hKcast]; simp
      refine ⟨hvL0, hvR0, fun hm0 ↦ ?_⟩
      have hneLR : clRungL K m 0 ≠ clRungR K m 0 := by
        rw [hL0, hR0]; exact ne_of_unpair_ne (by simp; omega)
      have hLR : (tarGraphCore φ).induced.Adj
          ⟨clRungL K m 0, mem_clRungL (Nat.zero_le _)⟩
          ⟨clRungR K m 0, mem_clRungR (Nat.zero_le _)⟩ :=
        adj_of_frame_mem hneLR (frame_clause_edge hm0 (by dsimp only [K, n, m]; simp))
      have hRC : (tarGraphCore φ).induced.Adj
          ⟨clRungR K m 0, mem_clRungR (Nat.zero_le _)⟩ ⟨clCenter 0, mem_clCenter hm0⟩ :=
        (adj_of_frame_mem (by
          change clCenter 0 ≠ clRungR K m 0; rw [hR0]; exact ne_of_unpair_ne (by simp))
          (frame_clause_edge hm0 (by dsimp only [K, n, m]; simp))).symm
      have hLC : (tarGraphCore φ).induced.Adj
          ⟨clRungL K m 0, mem_clRungL (Nat.zero_le _)⟩ ⟨clCenter 0, mem_clCenter hm0⟩ :=
        (adj_of_frame_mem (by
          change clCenter 0 ≠ clRungL K m 0; rw [hL0]; exact ne_of_unpair_ne (by simp))
          (frame_clause_edge hm0 (by dsimp only [K, n, m]; simp))).symm
      have hvC0 : ν ⟨clCenter 0, mem_clCenter hm0⟩ =
          ((K - 1 : ℕ) : ℂ) + 2 * omega6 + ((0 : ℕ) : ℂ) * (2 * omega6 - 1) := by
        have hstep := eq_third_omega hD ht ⟨botLo K, mem_botLo le_rfl⟩ hLR hRC hLC
          (fun h ↦ ne_of_unpair_ne (by simp) (congrArg Subtype.val h))
          (by rw [hb0_val, hvL0, hvR0, ← hKcast]; ring)
        rw [hstep, hvL0, hvR0, ← hKcast]; ring
      have hCV : (tarGraphCore φ).induced.Adj
          ⟨clCenter 0, mem_clCenter hm0⟩ ⟨clVert 0, mem_clVert hm0⟩ :=
        adj_of_frame_mem (ne_of_unpair_ne (by simp))
          (frame_clause_edge hm0 (by simp))
      have hRV : (tarGraphCore φ).induced.Adj
          ⟨clRungR K m 0, mem_clRungR (Nat.zero_le _)⟩ ⟨clVert 0, mem_clVert hm0⟩ :=
        adj_of_frame_mem (by
          change clRungR K m 0 ≠ clVert 0; rw [hR0]; exact ne_of_unpair_ne (by simp))
          (frame_clause_edge hm0 (by dsimp only [K, n, m]; simp))
      have hvV0 : ν ⟨clVert 0, mem_clVert hm0⟩ =
          (K : ℂ) + 2 * omega6 + ((0 : ℕ) : ℂ) * (2 * omega6 - 1) := by
        have hne_L0V0 : clRungL K m 0 ≠ clVert 0 := by
          rw [hL0]; exact ne_of_unpair_ne (by simp)
        have hstep := eq_third_omega hD ht ⟨clRungL K m 0, mem_clRungL (Nat.zero_le _)⟩
          hRC.symm hRV hCV
          (fun h ↦ hne_L0V0 (congrArg Subtype.val h))
          (by rw [hvL0, hvC0, hvR0, ← hKcast]; linear_combination -omega6_sq)
        rw [hstep, hvC0, hvR0, ← hKcast]; linear_combination -omega6_sq
      exact ⟨hvC0, hvV0⟩
    | succ j ih =>
      intro hj1
      have hj : j < m := by omega
      obtain ⟨hvLj, hvRj, hCVj⟩ := ih (by omega)
      obtain ⟨hvCj, hvVj⟩ := hCVj hj
      have hne_CV : clCenter j ≠ clVert j := ne_of_unpair_ne (by simp)
      have hne_CR1 : clCenter j ≠ clRungR K m (j + 1) := by
        rw [clRungR_eq_ite]; split_ifs <;> exact ne_of_unpair_ne (by simp)
      have hne_VR1 : clVert j ≠ clRungR K m (j + 1) := by
        rw [clRungR_eq_ite]; split_ifs <;> exact ne_of_unpair_ne (by simp)
      have hne_CL1 : clCenter j ≠ clRungL K m (j + 1) := by
        rw [clRungL_eq_ite]; split_ifs <;> exact ne_of_unpair_ne (by simp)
      have hne_R1L1 : clRungR K m (j + 1) ≠ clRungL K m (j + 1) := by
        rw [clRungR_eq_ite, clRungL_eq_ite]
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        split_ifs
        · exact ne_of_unpair_ne (by simp; omega)
        · exact ne_of_unpair_ne (by simp)
      have hCV : (tarGraphCore φ).induced.Adj ⟨clCenter j, mem_clCenter hj⟩
          ⟨clVert j, mem_clVert hj⟩ :=
        adj_of_frame_mem hne_CV (frame_clause_edge hj (by simp))
      have hVR1 : (tarGraphCore φ).induced.Adj ⟨clVert j, mem_clVert hj⟩
          ⟨clRungR K m (j + 1), mem_clRungR hj1⟩ :=
        adj_of_frame_mem hne_VR1 (frame_clause_edge hj (by dsimp only [K, n, m]; simp))
      have hCR1 : (tarGraphCore φ).induced.Adj ⟨clCenter j, mem_clCenter hj⟩
          ⟨clRungR K m (j + 1), mem_clRungR hj1⟩ :=
        adj_of_frame_mem hne_CR1 (frame_clause_edge hj (by dsimp only [K, n, m]; simp))
      have hR1L1 : (tarGraphCore φ).induced.Adj ⟨clRungR K m (j + 1), mem_clRungR hj1⟩
          ⟨clRungL K m (j + 1), mem_clRungL hj1⟩ :=
        adj_of_frame_mem hne_R1L1 (frame_clause_edge hj (by dsimp only [K, n, m]; simp))
      have hCL1 : (tarGraphCore φ).induced.Adj ⟨clCenter j, mem_clCenter hj⟩
          ⟨clRungL K m (j + 1), mem_clRungL hj1⟩ :=
        adj_of_frame_mem hne_CL1 (frame_clause_edge hj (by dsimp only [K, n, m]; simp))
      have hne_Rj_R1 : clRungR K m j ≠ clRungR K m (j + 1) := by
        rw [clRungR_eq_ite, clRungR_eq_ite]
        simp only [Nat.succ_ne_zero, hj.ne, ↓reduceIte]
        split_ifs <;> exact ne_of_unpair_ne (by simp)
      have hvR1 : ν ⟨clRungR K m (j + 1), mem_clRungR hj1⟩ =
          (K : ℂ) + omega6 + ((j + 1 : ℕ) : ℂ) * (2 * omega6 - 1) := by
        have hstep := eq_third_omega hD ht ⟨clRungR K m j, mem_clRungR hj.le⟩ hCV hVR1 hCR1
          (fun h ↦ hne_Rj_R1 (congrArg Subtype.val h))
          (by rw [hvRj, hvCj, hvVj, ← hKcast]; ring)
        rw [hstep, hvCj, hvVj, ← hKcast]; push_cast; ring
      have hvL1 : ν ⟨clRungL K m (j + 1), mem_clRungL hj1⟩ =
          ((K - 1 : ℕ) : ℂ) + omega6 + ((j + 1 : ℕ) : ℂ) * (2 * omega6 - 1) := by
        have hne_V_L1 : clVert j ≠ clRungL K m (j + 1) := by
          rw [clRungL_eq_ite]; split_ifs <;> exact ne_of_unpair_ne (by simp)
        have hstep := eq_third_omega hD ht ⟨clVert j, mem_clVert hj⟩ hCR1 hR1L1 hCL1
          (fun h ↦ hne_V_L1 (congrArg Subtype.val h))
          (by rw [hvVj, hvCj, hvR1, ← hKcast]; push_cast; linear_combination omega6_sq)
        rw [hstep, hvCj, hvR1, ← hKcast]; push_cast; linear_combination omega6_sq
      have hb_val : ν ⟨clCenter j, mem_clCenter hj⟩ =
          ((K - 1 : ℕ) : ℂ) + 1 + ((j + 1 : ℕ) : ℂ) * (2 * omega6 - 1) := by
        rw [hvCj]; push_cast; ring
      refine ⟨hvL1, hvR1, fun hj1_lt ↦ ?_⟩
      have hne_C1L1 : clCenter (j + 1) ≠ clRungL K m (j + 1) := by
        rw [clRungL_eq_ite]; split_ifs <;> exact ne_of_unpair_ne (by simp)
      have hne_C1R1 : clCenter (j + 1) ≠ clRungR K m (j + 1) := by
        rw [clRungR_eq_ite]; split_ifs <;> exact ne_of_unpair_ne (by simp)
      have hL1R1 : (tarGraphCore φ).induced.Adj ⟨clRungL K m (j + 1), mem_clRungL hj1⟩
          ⟨clRungR K m (j + 1), mem_clRungR hj1⟩ := hR1L1.symm
      have hR1C1 : (tarGraphCore φ).induced.Adj ⟨clRungR K m (j + 1), mem_clRungR hj1⟩
          ⟨clCenter (j + 1), mem_clCenter hj1_lt⟩ :=
        (adj_of_frame_mem hne_C1R1
          (frame_clause_edge hj1_lt (by dsimp only [K, n, m]; simp))).symm
      have hL1C1 : (tarGraphCore φ).induced.Adj ⟨clRungL K m (j + 1), mem_clRungL hj1⟩
          ⟨clCenter (j + 1), mem_clCenter hj1_lt⟩ :=
        (adj_of_frame_mem hne_C1L1
          (frame_clause_edge hj1_lt (by dsimp only [K, n, m]; simp))).symm
      have hvC1 : ν ⟨clCenter (j + 1), mem_clCenter hj1_lt⟩ =
          ((K - 1 : ℕ) : ℂ) + 2 * omega6 + ((j + 1 : ℕ) : ℂ) * (2 * omega6 - 1) := by
        have hstep := eq_third_omega hD ht ⟨clCenter j, mem_clCenter hj⟩ hL1R1 hR1C1 hL1C1
          (fun h ↦ ne_of_unpair_ne (by simp) (congrArg Subtype.val h))
          (by rw [hb_val, hvL1, hvR1, ← hKcast]; ring)
        rw [hstep, hvL1, hvR1, ← hKcast]; ring
      have hC1V1 : (tarGraphCore φ).induced.Adj ⟨clCenter (j + 1), mem_clCenter hj1_lt⟩
          ⟨clVert (j + 1), mem_clVert hj1_lt⟩ :=
        adj_of_frame_mem (ne_of_unpair_ne (by simp))
          (frame_clause_edge hj1_lt (by simp))
      have hne_R1V1 : clRungR K m (j + 1) ≠ clVert (j + 1) := by
        rw [clRungR_eq_ite]; split_ifs <;> exact ne_of_unpair_ne (by simp)
      have hR1V1 : (tarGraphCore φ).induced.Adj ⟨clRungR K m (j + 1), mem_clRungR hj1⟩
          ⟨clVert (j + 1), mem_clVert hj1_lt⟩ :=
        adj_of_frame_mem hne_R1V1 (frame_clause_edge hj1_lt (by dsimp only [K, n, m]; simp))
      have hvV1 : ν ⟨clVert (j + 1), mem_clVert hj1_lt⟩ =
          (K : ℂ) + 2 * omega6 + ((j + 1 : ℕ) : ℂ) * (2 * omega6 - 1) := by
        have hne_L1V1 : clRungL K m (j + 1) ≠ clVert (j + 1) := by
          rw [clRungL_eq_ite]; split_ifs <;> exact ne_of_unpair_ne (by simp)
        have hstep := eq_third_omega hD ht ⟨clRungL K m (j + 1), mem_clRungL hj1⟩
          hR1C1.symm hR1V1 hC1V1
          (fun h ↦ hne_L1V1 (congrArg Subtype.val h))
          (by rw [hvL1, hvC1, hvR1, ← hKcast]; linear_combination -omega6_sq)
        rw [hstep, hvC1, hvR1, ← hKcast]; linear_combination -omega6_sq
      exact ⟨hvC1, hvV1⟩
  exact ⟨fun j hj ↦ ⟨(hinv j hj).1, (hinv j hj).2.1⟩, fun j hj ↦ (hinv j hj.le).2.2 hj⟩

/-- Rigidity of the top strip: `topLo r ↦ r + ω + m(2ω - 1)` and
`topHi r ↦ (r - 1) + 2ω + m(2ω - 1)` for all `r ≤ K`. -/
theorem top_strip_coords {φ : CNF ℕ} (hne : φ ≠ [])
    {ν : {v // v ∈ (tarGraphCore φ).vertices} → ℂ}
    (hD : IsStraightLineDrawing (tarGraphCore φ).induced ν)
    (ht : Real.pi / 3 ≤ totalAngularResolution (tarGraphCore φ).induced ν)
    (hclause : (∀ j (hj : j ≤ φ.length),
      ν ⟨clRungL (frameSpan φ.vars.length φ.length) φ.length j, mem_clRungL hj⟩ =
        ((frameSpan φ.vars.length φ.length - 1 : ℕ) : ℂ) + omega6 + (j : ℂ) * (2 * omega6 - 1) ∧
      ν ⟨clRungR (frameSpan φ.vars.length φ.length) φ.length j, mem_clRungR hj⟩ =
        (frameSpan φ.vars.length φ.length : ℂ) + omega6 + (j : ℂ) * (2 * omega6 - 1)) ∧
      (∀ j (hj : j < φ.length),
        ν ⟨clCenter j, mem_clCenter hj⟩ =
          ((frameSpan φ.vars.length φ.length - 1 : ℕ) : ℂ) + 2 * omega6 +
            (j : ℂ) * (2 * omega6 - 1) ∧
        ν ⟨clVert j, mem_clVert hj⟩ =
          (frameSpan φ.vars.length φ.length : ℂ) + 2 * omega6 + (j : ℂ) * (2 * omega6 - 1))) :
    ∀ r (hr : r ≤ frameSpan φ.vars.length φ.length),
      ν ⟨topLo r, mem_topLo hr⟩ =
        (r : ℂ) + omega6 + (φ.length : ℂ) * (2 * omega6 - 1) ∧
      ν ⟨topHi r, mem_topHi hr⟩ =
        ((r : ℂ) - 1) + 2 * omega6 + (φ.length : ℂ) * (2 * omega6 - 1) := by
  let n := φ.vars.length; let m := φ.length; let K := frameSpan n m
  have hm_pos : 0 < m := List.length_pos_of_ne_nil hne
  have hK2 : 2 ≤ K := by dsimp only [K]; rw [frameSpan_eq_add]; omega
  have hKm1_le : K - 1 ≤ frameSpan φ.vars.length φ.length := by dsimp only [K, n, m]; omega
  have hKcast : ((K - 1 : ℕ) : ℂ) + 1 = (K : ℂ) := by
    exact_mod_cast (show K - 1 + 1 = K by omega)
  have htLoKm1 : ν ⟨topLo (K - 1), mem_topLo hKm1_le⟩ =
      ((K - 1 : ℕ) : ℂ) + omega6 + (m : ℂ) * (2 * omega6 - 1) := by
    have h := (hclause.1 m le_rfl).1
    have heq : (⟨clRungL K m m, mem_clRungL le_rfl⟩ :
        {v // v ∈ (tarGraphCore φ).vertices}) = ⟨topLo (K - 1), mem_topLo hKm1_le⟩ :=
      Subtype.ext (clRungL_top hm_pos.ne')
    rwa [heq] at h
  have htLoK : ν ⟨topLo K, mem_topLo le_rfl⟩ =
      (K : ℂ) + omega6 + (m : ℂ) * (2 * omega6 - 1) := by
    have h := (hclause.1 m le_rfl).2
    have heq : (⟨clRungR K m m, mem_clRungR le_rfl⟩ :
        {v // v ∈ (tarGraphCore φ).vertices}) = ⟨topLo K, mem_topLo le_rfl⟩ :=
      Subtype.ext (clRungR_top hm_pos.ne')
    rwa [heq] at h
  have hCm1 : ν ⟨clCenter (m - 1), mem_clCenter (by omega)⟩ =
      ((K - 1 : ℕ) : ℂ) + 2 * omega6 + ((m - 1 : ℕ) : ℂ) * (2 * omega6 - 1) :=
    (hclause.2 (m - 1) (by omega)).1
  have hmcast : ((m - 1 : ℕ) : ℂ) + 1 = (m : ℂ) := by
    exact_mod_cast (show m - 1 + 1 = m by omega)
  have hKm1_succ : K - 1 + 1 = K := by omega
  have hKm1_lt : K - 1 < K := by omega
  have he_tLoKm1_tLoK : (tarGraphCore φ).induced.Adj
      ⟨topLo (K - 1), mem_topLo hKm1_le⟩ ⟨topLo K, mem_topLo le_rfl⟩ := by
    refine adj_of_frame_mem (ne_of_unpair_ne (by simp; omega)) ?_
    have h := frame_strip_edge (n := n) (m := m) (r := K - 1) hKm1_lt
      (e := (topLo (K - 1), topLo (K - 1 + 1))) (by simp)
    rwa [hKm1_succ] at h
  have he_tLoK_tHiK : (tarGraphCore φ).induced.Adj
      ⟨topLo K, mem_topLo le_rfl⟩ ⟨topHi K, mem_topHi le_rfl⟩ := by
    refine (adj_of_frame_mem (ne_of_unpair_ne (by simp)) ?_).symm
    have h := frame_strip_edge (n := n) (m := m) (r := K - 1) hKm1_lt
      (e := (topHi (K - 1 + 1), topLo (K - 1 + 1))) (by simp)
    rwa [hKm1_succ] at h
  have he_tLoKm1_tHiK : (tarGraphCore φ).induced.Adj
      ⟨topLo (K - 1), mem_topLo hKm1_le⟩ ⟨topHi K, mem_topHi le_rfl⟩ := by
    refine adj_of_frame_mem (ne_of_unpair_ne (by simp)) ?_
    have h := frame_strip_edge (n := n) (m := m) (r := K - 1) hKm1_lt
      (e := (topLo (K - 1), topHi (K - 1 + 1))) (by simp)
    rwa [hKm1_succ] at h
  have htHiK : ν ⟨topHi K, mem_topHi le_rfl⟩ =
      ((K : ℂ) - 1) + 2 * omega6 + (m : ℂ) * (2 * omega6 - 1) := by
    have hstep := eq_third_omega hD ht ⟨clCenter (m - 1), mem_clCenter (by omega)⟩
      he_tLoKm1_tLoK he_tLoK_tHiK he_tLoKm1_tHiK
      (fun h ↦ ne_of_unpair_ne (by simp) (congrArg Subtype.val h))
      (by rw [hCm1, htLoKm1, htLoK, ← hKcast, ← hmcast]; ring)
    rw [hstep, htLoKm1, htLoK, ← hKcast]; ring
  have he_tHiKm1_tHiK : (tarGraphCore φ).induced.Adj
      ⟨topHi K, mem_topHi le_rfl⟩ ⟨topHi (K - 1), mem_topHi hKm1_le⟩ := by
    refine (adj_of_frame_mem (ne_of_unpair_ne (by simp; omega)) ?_).symm
    have h := frame_strip_edge (n := n) (m := m) (r := K - 1) hKm1_lt
      (e := (topHi (K - 1), topHi (K - 1 + 1))) (by simp)
    rwa [hKm1_succ] at h
  have he_tLoKm1_tHiKm1 : (tarGraphCore φ).induced.Adj
      ⟨topLo (K - 1), mem_topLo hKm1_le⟩ ⟨topHi (K - 1), mem_topHi hKm1_le⟩ :=
    (adj_of_frame_mem (ne_of_unpair_ne (by simp))
      (frame_strip_edge (n := n) (m := m) (r := K - 1) hKm1_lt (by simp))).symm
  have htHiKm1 : ν ⟨topHi (K - 1), mem_topHi hKm1_le⟩ =
      (((K - 1 : ℕ) : ℂ) - 1) + 2 * omega6 + (m : ℂ) * (2 * omega6 - 1) := by
    have hstep := eq_third_omega hD ht ⟨topLo K, mem_topLo le_rfl⟩
      he_tLoKm1_tHiK he_tHiKm1_tHiK he_tLoKm1_tHiKm1
      (fun h ↦ ne_of_unpair_ne (by simp) (congrArg Subtype.val h))
      (by rw [htLoK, htLoKm1, htHiK, ← hKcast]; linear_combination omega6_sq)
    rw [hstep, htLoKm1, htHiK, ← hKcast]; linear_combination omega6_sq
  have hdown : ∀ d, d ≤ K → ∀ r (hr : r ≤ K), K - d ≤ r →
      ν ⟨topLo r, mem_topLo hr⟩ =
        (r : ℂ) + omega6 + (m : ℂ) * (2 * omega6 - 1) ∧
      ν ⟨topHi r, mem_topHi hr⟩ =
        ((r : ℂ) - 1) + 2 * omega6 + (m : ℂ) * (2 * omega6 - 1) := by
    intro d
    induction d with
    | zero =>
      intro _ r hr hge
      have hrK : r = K := by omega
      subst hrK; exact ⟨htLoK, htHiK⟩
    | succ d ih =>
      intro hd1 r hr hge
      by_cases hgt : K - d ≤ r
      · exact ih (by omega) r hr hgt
      · by_cases hd0 : d = 0
        · have hrKm1 : r = K - 1 := by omega
          subst hrKm1; exact ⟨htLoKm1, htHiKm1⟩
        · have hr1_le : r + 1 ≤ K := by omega
          have hr2_le : r + 2 ≤ K := by omega
          have hr_lt : r < K := by omega
          obtain ⟨hLo1, hHi1⟩ := ih (by omega) (r + 1) hr1_le (by omega)
          obtain ⟨_, hHi2⟩ := ih (by omega) (r + 2) hr2_le (by omega)
          have he_Lo1_Hi1 : (tarGraphCore φ).induced.Adj
              ⟨topLo (r + 1), mem_topLo hr1_le⟩ ⟨topHi (r + 1), mem_topHi hr1_le⟩ :=
            (adj_of_frame_mem (ne_of_unpair_ne (by simp))
              (frame_strip_edge hr_lt (by simp))).symm
          have he_Hi1_Lo : (tarGraphCore φ).induced.Adj
              ⟨topHi (r + 1), mem_topHi hr1_le⟩ ⟨topLo r, mem_topLo hr⟩ :=
            (adj_of_frame_mem (ne_of_unpair_ne (by simp))
              (frame_strip_edge hr_lt (by simp))).symm
          have he_Lo1_Lo : (tarGraphCore φ).induced.Adj
              ⟨topLo (r + 1), mem_topLo hr1_le⟩ ⟨topLo r, mem_topLo hr⟩ :=
            (adj_of_frame_mem (ne_of_unpair_ne (by simp))
              (frame_strip_edge hr_lt (by simp))).symm
          have hLo_r : ν ⟨topLo r, mem_topLo hr⟩ =
              (r : ℂ) + omega6 + (m : ℂ) * (2 * omega6 - 1) := by
            have hstep := eq_third_omega hD ht ⟨topHi (r + 2), mem_topHi hr2_le⟩
              he_Lo1_Hi1 he_Hi1_Lo he_Lo1_Lo
              (fun h ↦ ne_of_unpair_ne (by simp) (congrArg Subtype.val h))
              (by rw [hHi2, hLo1, hHi1]; push_cast; linear_combination omega6_sq)
            rw [hstep, hLo1, hHi1]; push_cast; linear_combination omega6_sq
          have he_Hi1_Hi : (tarGraphCore φ).induced.Adj
              ⟨topHi (r + 1), mem_topHi hr1_le⟩ ⟨topHi r, mem_topHi hr⟩ :=
            (adj_of_frame_mem (ne_of_unpair_ne (by simp))
              (frame_strip_edge hr_lt (by simp))).symm
          have he_Lo_Hi : (tarGraphCore φ).induced.Adj
              ⟨topLo r, mem_topLo hr⟩ ⟨topHi r, mem_topHi hr⟩ :=
            (adj_of_frame_mem (ne_of_unpair_ne (by simp))
              (frame_strip_edge hr_lt (by simp))).symm
          have hHi_r : ν ⟨topHi r, mem_topHi hr⟩ =
              ((r : ℂ) - 1) + 2 * omega6 + (m : ℂ) * (2 * omega6 - 1) := by
            have hstep := eq_third_omega hD ht ⟨topLo (r + 1), mem_topLo hr1_le⟩
              he_Hi1_Lo.symm he_Hi1_Hi he_Lo_Hi
              (fun h ↦ ne_of_unpair_ne (by simp) (congrArg Subtype.val h))
              (by rw [hLo1, hLo_r, hHi1]; push_cast; linear_combination omega6_sq)
            rw [hstep, hLo_r, hHi1]; push_cast; linear_combination omega6_sq
          exact ⟨hLo_r, hHi_r⟩
  exact fun r hr ↦ hdown K le_rfl r hr (by omega)

/-- Helper: given six pairwise distinct neighbors `u : Fin 6 → V` of a center vertex `c` in a
`TAR ≥ 60°` drawing, the six normalized edge vectors cover all six directions `(u 0) * ω ^ r`. -/
theorem degree_six_neighbors_cover {V : Type*} {G : SimpleGraph V} {ν : V → ℂ}
    (hD : IsStraightLineDrawing G ν) (ht : Real.pi / 3 ≤ totalAngularResolution G ν)
    {c : V} {u : Fin 6 → V} (hu_adj : ∀ k : Fin 6, G.Adj c (u k)) (hu_inj : Injective u) :
    ∀ r : Fin 6, ∃ k : Fin 6,
      (ν (u k) - ν c) / (‖ν (u k) - ν c‖ : ℂ) =
        ((ν (u 0) - ν c) / (‖ν (u 0) - ν c‖ : ℂ)) * omega6 ^ r.1 := by
  refine degree_six_unit_rays (fun k ↦ sub_ne_zero.mpr (hD.1.ne (hu_adj k).ne.symm)) ?_
  intro a b hab
  exact ht.trans (totalAngularResolution_le_incidentAngle (hu_adj a) (hu_adj b) (hu_inj.ne hab))


end FrameAndGadgetRigidity

end Papers.arxiv_1908_06504

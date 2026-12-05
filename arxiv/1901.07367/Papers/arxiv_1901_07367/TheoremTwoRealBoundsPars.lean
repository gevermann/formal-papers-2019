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

public import Mathlib.Analysis.Complex.Norm
public import Papers.arxiv_1901_07367.TheoremTwoBoxTree

import Papers.arxiv_1901_07367.TheoremTwoRealBoundsSq

/-!
# Parseval Budget Lemma for Theorem 10

Proves `pars_used_lt_two` bounding the remaining Parseval budget `(Z₃ ^ 2 + Z₄ ^ 2) / 2` on a
box of `theoremTwoTree` by `2 - usedQ u0 u1 c1 x0 x1 d x1Cap`.

## Main declarations

- `pars_used_lt_two`: strict Parseval-budget upper bound on a box.

## Source correspondence

Supports Theorem 10 (`main.tex:581-767`) in `main.tex`
(`arXiv:1901.07367v1`).
-/

public section

namespace Papers.arxiv_1901_07367

private lemma pars_2x2y2_lt {x0 x1Eff rhsLo aHi : ℚ} {t₁_norm y : ℝ}
    (hx0_nn_r : 0 ≤ (x0 : ℝ))
    (h_x1 : (x0 : ℝ) ≤ t₁_norm ^ 2) (hx_eff : t₁_norm ^ 2 ≤ (x1Eff : ℝ))
    (hdiff_nn : 0 ≤ (rhsLo : ℝ) - (aHi : ℝ) * t₁_norm ^ 2)
    (hy_gt : (rhsLo : ℝ) - (aHi : ℝ) * t₁_norm ^ 2 < y) :
    ((2 * rhsLo ^ 2 + (if 0 ≤ 2 - 4 * rhsLo * aHi then (2 - 4 * rhsLo * aHi) * x0
        else (2 - 4 * rhsLo * aHi) * x1Eff) + 2 * aHi ^ 2 * x0 ^ 2 : ℚ) : ℝ) <
      2 * t₁_norm ^ 2 + 2 * y ^ 2 := by
  have hsq : ((rhsLo : ℝ) - (aHi : ℝ) * t₁_norm ^ 2) ^ 2 < y ^ 2 := by
    nlinarith only [hdiff_nn, hy_gt]
  have hlin :
      ((if 0 ≤ (2 - 4 * rhsLo * aHi : ℚ) then (2 - 4 * rhsLo * aHi) * x0
        else (2 - 4 * rhsLo * aHi) * x1Eff : ℚ) : ℝ) ≤
        (2 - 4 * (rhsLo : ℝ) * (aHi : ℝ)) * t₁_norm ^ 2 := by
    split_ifs with hlin_nn
    · have h1 : 0 ≤ 2 - 4 * (rhsLo : ℝ) * (aHi : ℝ) := by exact_mod_cast hlin_nn
      push_cast
      exact mul_le_mul_of_nonneg_left h_x1 h1
    · have h1 : 2 - 4 * (rhsLo : ℝ) * (aHi : ℝ) ≤ 0 := by
        exact_mod_cast (not_le.mp hlin_nn).le
      push_cast
      exact mul_le_mul_of_nonpos_left hx_eff h1
  have hsq_x : (x0 : ℝ) ^ 2 ≤ (t₁_norm ^ 2) ^ 2 := by
    nlinarith only [hx0_nn_r, h_x1]
  have ha_sq : 2 * (aHi : ℝ) ^ 2 * (x0 : ℝ) ^ 2 ≤ 2 * (aHi : ℝ) ^ 2 * (t₁_norm ^ 2) ^ 2 :=
    mul_le_mul_of_nonneg_left hsq_x (by positivity)
  have hid : 2 * (rhsLo : ℝ) ^ 2 + (2 - 4 * (rhsLo : ℝ) * (aHi : ℝ)) * t₁_norm ^ 2 +
      2 * (aHi : ℝ) ^ 2 * (t₁_norm ^ 2) ^ 2 =
      2 * t₁_norm ^ 2 + 2 * ((rhsLo : ℝ) - (aHi : ℝ) * t₁_norm ^ 2) ^ 2 := by ring
  push_cast
  linarith only [hsq, hlin, ha_sq, hid]

private lemma pars_xy2_le {x0 x1Eff rhsLo aHi : ℚ} {t₁_norm y : ℝ}
    (hx0_nn_r : 0 ≤ (x0 : ℝ)) (ha_nn : 0 ≤ (aHi : ℝ))
    (h_x1 : (x0 : ℝ) ≤ t₁_norm ^ 2) (hx_eff : t₁_norm ^ 2 ≤ (x1Eff : ℝ))
    (hyt_sub_nn : 0 ≤ (rhsLo : ℝ) - (aHi : ℝ) * (x1Eff : ℝ))
    (hdiff_nn : 0 ≤ (rhsLo : ℝ) - (aHi : ℝ) * t₁_norm ^ 2)
    (hy_gt : (rhsLo : ℝ) - (aHi : ℝ) * t₁_norm ^ 2 < y) :
    ((if 3 * aHi * x1Eff ≤ rhsLo then x0 * (rhsLo - aHi * x0) ^ 2
      else x0 * (rhsLo - aHi * x1Eff) ^ 2 : ℚ) : ℝ) ≤ t₁_norm ^ 2 * y ^ 2 := by
  have hsq_diff : ((rhsLo : ℝ) - (aHi : ℝ) * t₁_norm ^ 2) ^ 2 ≤ y ^ 2 := by
    nlinarith only [hdiff_nn, hy_gt]
  have hmul1 : t₁_norm ^ 2 * ((rhsLo : ℝ) - (aHi : ℝ) * t₁_norm ^ 2) ^ 2 ≤
      t₁_norm ^ 2 * y ^ 2 := mul_le_mul_of_nonneg_left hsq_diff (sq_nonneg _)
  refine le_trans ?_ hmul1
  split_ifs with h3
  · have h3_r : 3 * (aHi : ℝ) * (x1Eff : ℝ) ≤ (rhsLo : ℝ) := by exact_mod_cast h3
    push_cast
    have hpoly :
        t₁_norm ^ 2 * ((rhsLo : ℝ) - (aHi : ℝ) * t₁_norm ^ 2) ^ 2 -
          (x0 : ℝ) * ((rhsLo : ℝ) - (aHi : ℝ) * (x0 : ℝ)) ^ 2 =
        (t₁_norm ^ 2 - (x0 : ℝ)) *
          (((rhsLo : ℝ) - (aHi : ℝ) * (t₁_norm ^ 2 + (x0 : ℝ))) ^ 2 -
            (aHi : ℝ) ^ 2 * t₁_norm ^ 2 * (x0 : ℝ)) := by ring
    have hx01' : (x0 : ℝ) ≤ (x1Eff : ℝ) := h_x1.trans hx_eff
    have hax : (aHi : ℝ) * t₁_norm ^ 2 ≤ (aHi : ℝ) * (x1Eff : ℝ) :=
      mul_le_mul_of_nonneg_left hx_eff ha_nn
    have hax0 : (aHi : ℝ) * (x0 : ℝ) ≤ (aHi : ℝ) * (x1Eff : ℝ) :=
      mul_le_mul_of_nonneg_left hx01' ha_nn
    have hA : (aHi : ℝ) * (x1Eff : ℝ) ≤ (rhsLo : ℝ) - (aHi : ℝ) * (t₁_norm ^ 2 + (x0 : ℝ)) := by
      linarith only [h3_r, hax, hax0]
    have hB : 0 ≤ (aHi : ℝ) * (x1Eff : ℝ) :=
      mul_nonneg ha_nn (hx0_nn_r.trans hx01')
    have hC : ((aHi : ℝ) * (x1Eff : ℝ)) ^ 2 ≤
        ((rhsLo : ℝ) - (aHi : ℝ) * (t₁_norm ^ 2 + (x0 : ℝ))) ^ 2 := by
      nlinarith only [hA, hB]
    have htx_prod : t₁_norm ^ 2 * (x0 : ℝ) ≤ (x1Eff : ℝ) * (x1Eff : ℝ) :=
      mul_le_mul hx_eff hx01' hx0_nn_r (hx0_nn_r.trans hx01')
    have hD : (aHi : ℝ) ^ 2 * t₁_norm ^ 2 * (x0 : ℝ) ≤ ((aHi : ℝ) * (x1Eff : ℝ)) ^ 2 := by
      have h := mul_le_mul_of_nonneg_left htx_prod (sq_nonneg (aHi : ℝ))
      linarith only [h]
    have hE : 0 ≤ t₁_norm ^ 2 - (x0 : ℝ) := sub_nonneg.mpr h_x1
    have hprod : 0 ≤ (t₁_norm ^ 2 - (x0 : ℝ)) *
        (((rhsLo : ℝ) - (aHi : ℝ) * (t₁_norm ^ 2 + (x0 : ℝ))) ^ 2 -
          (aHi : ℝ) ^ 2 * t₁_norm ^ 2 * (x0 : ℝ)) :=
      mul_nonneg hE (by linarith only [hC, hD])
    linarith only [hpoly, hprod]
  · push_cast
    have h_le : (rhsLo : ℝ) - (aHi : ℝ) * (x1Eff : ℝ) ≤
        (rhsLo : ℝ) - (aHi : ℝ) * t₁_norm ^ 2 := by
      have := mul_le_mul_of_nonneg_left hx_eff ha_nn
      linarith only [this]
    have hsq_yt : ((rhsLo : ℝ) - (aHi : ℝ) * (x1Eff : ℝ)) ^ 2 ≤
        ((rhsLo : ℝ) - (aHi : ℝ) * t₁_norm ^ 2) ^ 2 := by
      nlinarith only [hyt_sub_nn, h_le, hdiff_nn]
    exact mul_le_mul h_x1 hsq_yt (sq_nonneg _) (sq_nonneg _)

/-- Lower bound on the Parseval budget used on a box. -/
theorem pars_used_lt_two {u0 u1 c0 c1 x0 x1 d x1Cap : ℚ}
    (hu01 : u0 ≤ u1) (hc01 : c0 ≤ c1) (hu0_nn : 0 ≤ u0) (hc0_ge : -1 ≤ c0) (hc1_le : c1 ≤ 1)
    (hx0_nn : 0 ≤ x0)
    {w : ℂ} {τ_abs t₁_norm y r₃₂ Z₃ Z₄ : ℝ}
    (hτ_lo : (61803 / 100000 : ℝ) ≤ τ_abs)
    (h_u : (u0 : ℝ) ≤ ‖w‖ ∧ ‖w‖ ≤ (u1 : ℝ))
    {c : ℝ} (h_c_eq : w.re = ‖w‖ * c) (hc : c ≤ (c1 : ℝ))
    (h_x1 : (x0 : ℝ) ≤ t₁_norm ^ 2) (hr32 : (8 / 9 : ℝ) ≤ r₃₂ ∧ r₃₂ ≤ 9 / 8)
    (h_pars :
      2 * y ^ 2 + (1 / 2) * ‖((10 / 3 * r₃₂ : ℝ) : ℂ) * w - 12‖ ^ 2 * τ_abs ^ 2 *
          (t₁_norm ^ 2) * y ^ 2 + (Z₃ ^ 2 + Z₄ ^ 2) / 2 ≤
        2 - 2 * t₁_norm ^ 2 - 2 * (‖(3 : ℂ) * w - 12‖ ^ 2 / 16) * τ_abs ^ 2 * (t₁_norm ^ 2) ^ 2)
    (hx_eff : t₁_norm ^ 2 ≤ ((min x1 x1Cap : ℚ) : ℝ))
    (hyt_nn : 0 ≤ rhsLoQ u0 d - aHiQ u1 * min x1 x1Cap)
    (hy_gt : (rhsLoQ u0 d : ℝ) - (aHiQ u1 : ℝ) * t₁_norm ^ 2 < y) :
    (Z₃ ^ 2 + Z₄ ^ 2) / 2 < 2 - (usedQ u0 u1 c1 x0 x1 d x1Cap : ℝ) := by
  set x1Eff : ℚ := min x1 x1Cap
  set rhsLo : ℚ := rhsLoQ u0 d
  set aHi : ℚ := aHiQ u1
  have hu1_r : 0 ≤ (u1 : ℝ) := ratCast_nonneg (hu0_nn.trans hu01)
  have ha_nn : 0 ≤ (aHi : ℝ) := by
    have ha_q : aHiQ u1 = (3 / 4) * (61804 / 100000) * u1 := rfl
    have ha_r := congrArg ((↑) : ℚ → ℝ) ha_q
    push_cast at ha_r
    dsimp only [aHi]; rw [ha_r]; positivity
  have hyt_nn_r : (0 : ℝ) ≤ (rhsLo - aHi * x1Eff : ℚ) := ratCast_nonneg hyt_nn
  have hyt_sub_nn : 0 ≤ (rhsLo : ℝ) - (aHi : ℝ) * (x1Eff : ℝ) := by
    push_cast at hyt_nn_r; exact hyt_nn_r
  have hx0_nn_r : 0 ≤ (x0 : ℝ) := ratCast_nonneg hx0_nn
  have hdiff_nn : 0 ≤ (rhsLo : ℝ) - (aHi : ℝ) * t₁_norm ^ 2 := by
    have h1 : (rhsLo : ℝ) - (aHi : ℝ) * (x1Eff : ℝ) ≤ (rhsLo : ℝ) - (aHi : ℝ) * t₁_norm ^ 2 := by
      have := mul_le_mul_of_nonneg_left hx_eff ha_nn
      linarith only [this]
    exact hyt_sub_nn.trans h1
  have h2x2y2 := pars_2x2y2_lt hx0_nn_r h_x1 hx_eff hdiff_nn hy_gt
  push_cast at h2x2y2
  have hxy2 := pars_xy2_le hx0_nn_r ha_nn h_x1 hx_eff hyt_sub_nn hdiff_nn hy_gt
  have hd312_lb : (d312SqLoQ u0 u1 c1 : ℝ) ≤ ‖(3 : ℂ) * w - 12‖ ^ 2 := by
    have h : (d312SqLoQ u0 u1 c1 : ℝ) ≤ ‖((3 : ℝ) : ℂ) * w - ((12 : ℝ) : ℂ)‖ ^ 2 :=
      minSqDiffQ_real_le (3 * u0) (3 * u1) 12 c1 3 h_c_eq (by norm_num) (by norm_num)
        (by push_cast; linarith only [h_u.1]) (by push_cast; linarith only [h_u.2]) hc
    simpa only [Complex.ofReal_ofNat] using h
  have hr32Lo_r : (r32LoQ : ℝ) = 8 / 9 := by
    have hq : r32LoQ = 8 / 9 := rfl
    have h := congrArg ((↑) : ℚ → ℝ) hq; norm_num at h; exact h
  have hr32Hi_r : (r32HiQ : ℝ) = 9 / 8 := by
    have hq : r32HiQ = 9 / 8 := rfl
    have h := congrArg ((↑) : ℚ → ℝ) hq; norm_num at h; exact h
  have ha3_lb : (a3SqLoQ u0 u1 c1 : ℝ) ≤ ‖((10 / 3 * r₃₂ : ℝ) : ℂ) * w - 12‖ ^ 2 := by
    have hu0_r : 0 ≤ (u0 : ℝ) := ratCast_nonneg hu0_nn
    have hklo : ((10 / 3 * r32LoQ * u0 : ℚ) : ℝ) ≤ (10 / 3 * r₃₂) * ‖w‖ := by
      push_cast; rw [hr32Lo_r]; nlinarith only [hu0_r, h_u.1, hr32.1]
    have hkhi : (10 / 3 * r₃₂) * ‖w‖ ≤ ((10 / 3 * r32HiQ * u1 : ℚ) : ℝ) := by
      push_cast; rw [hr32Hi_r]; nlinarith only [h_u.2, hr32.2, norm_nonneg w]
    have h : (a3SqLoQ u0 u1 c1 : ℝ) ≤ ‖((10 / 3 * r₃₂ : ℝ) : ℂ) * w - ((12 : ℝ) : ℂ)‖ ^ 2 :=
      minSqDiffQ_real_le (10 / 3 * r32LoQ * u0) (10 / 3 * r32HiQ * u1) 12 c1
        (10 / 3 * r₃₂) h_c_eq (by linarith only [hr32.1]) (by norm_num) hklo hkhi hc
    simpa only [Complex.ofReal_ofNat] using h
  have hc1_sq : c1 ^ 2 ≤ 1 := by nlinarith only [hc0_ge, hc01, hc1_le]
  have hd_nn' : 0 ≤ (d312SqLoQ u0 u1 c1 : ℝ) :=
    ratCast_nonneg (minSqDiffQ_nonneg (3 * u0) (3 * u1) 12 c1 hc1_sq)
  have ha3_nn' : 0 ≤ (a3SqLoQ u0 u1 c1 : ℝ) :=
    ratCast_nonneg (minSqDiffQ_nonneg (10 / 3 * r32LoQ * u0) (10 / 3 * r32HiQ * u1) 12 c1 hc1_sq)
  have htauSqLo_r : (tauSqLoQ : ℝ) = (61803 / 100000 : ℝ) ^ 2 := by
    have hq : tauSqLoQ = (61803 / 100000) * (61803 / 100000) := rfl
    have h := congrArg ((↑) : ℚ → ℝ) hq; push_cast at h; exact h.trans (by ring)
  have htau_sq_le : (tauSqLoQ : ℝ) ≤ τ_abs ^ 2 := by
    rw [htauSqLo_r]; nlinarith only [hτ_lo]
  have hx0_sq : (x0 : ℝ) ^ 2 ≤ (t₁_norm ^ 2) ^ 2 := by nlinarith only [hx0_nn_r, h_x1]
  have hts_nn : 0 ≤ (tauSqLoQ : ℝ) := by rw [htauSqLo_r]; positivity
  have hx0_sq_nn : 0 ≤ (x0 : ℝ) ^ 2 := sq_nonneg _
  have hd32_term : 2 * ((d312SqLoQ u0 u1 c1 : ℝ) / 16) * (tauSqLoQ : ℝ) * (x0 : ℝ) ^ 2 ≤
      2 * (‖(3 : ℂ) * w - 12‖ ^ 2 / 16) * τ_abs ^ 2 * (t₁_norm ^ 2) ^ 2 := by
    gcongr
  have hxy_nn : 0 ≤ ((if 3 * aHi * x1Eff ≤ rhsLo then x0 * (rhsLo - aHi * x0) ^ 2
      else x0 * (rhsLo - aHi * x1Eff) ^ 2 : ℚ) : ℝ) := by split_ifs <;> positivity
  have ha3_term : (1 / 2 : ℝ) * (a3SqLoQ u0 u1 c1 : ℝ) * (tauSqLoQ : ℝ) *
      ((if 3 * aHi * x1Eff ≤ rhsLo then x0 * (rhsLo - aHi * x0) ^ 2
        else x0 * (rhsLo - aHi * x1Eff) ^ 2 : ℚ) : ℝ) ≤
      (1 / 2) * ‖((10 / 3 * r₃₂ : ℝ) : ℂ) * w - 12‖ ^ 2 * τ_abs ^ 2 * (t₁_norm ^ 2) * y ^ 2 := by
    have hmul1 : (1 / 2 : ℝ) * (a3SqLoQ u0 u1 c1 : ℝ) * (tauSqLoQ : ℝ) *
        ((if 3 * aHi * x1Eff ≤ rhsLo then x0 * (rhsLo - aHi * x0) ^ 2
          else x0 * (rhsLo - aHi * x1Eff) ^ 2 : ℚ) : ℝ) ≤
        (1 / 2) * ‖((10 / 3 * r₃₂ : ℝ) : ℂ) * w - 12‖ ^ 2 * τ_abs ^ 2 *
          (t₁_norm ^ 2 * y ^ 2) := by gcongr
    exact hmul1.trans_eq (by ring)
  have h_used_q : usedQ u0 u1 c1 x0 x1 d x1Cap =
      (2 * rhsLo ^ 2 + (if 0 ≤ 2 - 4 * rhsLo * aHi then (2 - 4 * rhsLo * aHi) * x0
          else (2 - 4 * rhsLo * aHi) * x1Eff) + 2 * aHi ^ 2 * x0 ^ 2) +
        2 * (d312SqLoQ u0 u1 c1 / 16) * tauSqLoQ * x0 ^ 2 +
        (1 / 2) * a3SqLoQ u0 u1 c1 * tauSqLoQ *
          (if 3 * aHi * x1Eff ≤ rhsLo then x0 * (rhsLo - aHi * x0) ^ 2
            else x0 * (rhsLo - aHi * x1Eff) ^ 2) := rfl
  have h_used_cast := congrArg ((↑) : ℚ → ℝ) h_used_q
  push_cast at h_used_cast
  rw [h_used_cast]
  linarith only [h_pars, h2x2y2, hd32_term, ha3_term]

end Papers.arxiv_1901_07367

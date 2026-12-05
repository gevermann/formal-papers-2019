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

import Papers.arxiv_1901_07367.TheoremTwoRealBoundsPars
import Papers.arxiv_1901_07367.TheoremTwoRealBoundsPoly
import Papers.arxiv_1901_07367.TheoremTwoRealBoundsSq

/-!
# Fifth-Order Leaf Soundness for Theorem 10

Proves `checkLeaf_deg5_sound` closing `.deg5` leaves of `theoremTwoTree` by combining
`x_cap_rhs_bridge`, `pars_used_lt_two`, Cauchy–Schwarz on `(Z₃, Z₄)`, and `norm_P_le`.

## Main declarations

- `checkLeaf_deg5_sound`: soundness of `.deg5` leaves in `checkLeaf`.

## Source correspondence

Supports Theorem 10 (`main.tex:581-767`) in `main.tex`
(`arXiv:1901.07367v1`).
-/

public section

namespace Papers.arxiv_1901_07367

/-- Soundness of a `.deg5` witness leaf in `checkLeaf`. -/
theorem checkLeaf_deg5_sound {u0 u1 c0 c1 x0 x1 d x1Cap c6 cw rad : ℚ}
    (ht : checkLeaf u0 u1 c0 c1 x0 x1 (.deg5 d x1Cap c6 cw rad) = true)
    (hu01 : u0 ≤ u1) (hc01 : c0 ≤ c1)
    (hu0_nn : 0 ≤ u0) (hu1_le : u1 ≤ 54 / 25)
    (hc0_ge : -1 ≤ c0) (hc1_le : c1 ≤ 1) (hx0_nn : 0 ≤ x0)
    {w : ℂ} {τ_abs t₁_norm y r₃₂ q p Z₃ Z₄ : ℝ}
    (hτ_lo : (61803 / 100000 : ℝ) ≤ τ_abs)
    (hτ_hi : τ_abs ≤ (61804 / 100000 : ℝ))
    (hτ_ult : 3 * ‖w‖ * τ_abs < 4)
    (h_u : (u0 : ℝ) ≤ ‖w‖ ∧ ‖w‖ ≤ (u1 : ℝ))
    {c : ℝ} (h_c_eq : w.re = ‖w‖ * c) (h_c : (c0 : ℝ) ≤ c ∧ c ≤ (c1 : ℝ))
    (h_x : (x0 : ℝ) ≤ t₁_norm ^ 2 ∧ t₁_norm ^ 2 ≤ (x1 : ℝ))
    (hx_cap : t₁_norm ^ 2 * (‖(3 : ℂ) * w - 12‖ * τ_abs + 4) ≤ 4)
    (hr32 : (8 / 9 : ℝ) ≤ r₃₂ ∧ r₃₂ ≤ 9 / 8)
    (hq : (25 / 24 : ℝ) ≤ q ∧ q ≤ 3 / 2)
    (hp : (100 / 81 : ℝ) ≤ p ∧ p ≤ 9 / 4)
    (h_pars :
      2 * y ^ 2 + (1 / 2) * ‖((10 / 3 * r₃₂ : ℝ) : ℂ) * w - 12‖ ^ 2 * τ_abs ^ 2 *
          (t₁_norm ^ 2) * y ^ 2 + (Z₃ ^ 2 + Z₄ ^ 2) / 2 ≤
        2 - 2 * t₁_norm ^ 2 - 2 * (‖(3 : ℂ) * w - 12‖ ^ 2 / 16) * τ_abs ^ 2 * (t₁_norm ^ 2) ^ 2)
    (h_deg5 :
      ‖((p : ℝ) : ℂ) * w - 6‖ * τ_abs * y ^ 2 ≤
        Z₄ + ‖((3 / 2 * q : ℝ) : ℂ) * w - 6‖ * τ_abs * t₁_norm * Z₃ +
          ‖-((3 / 4 * p : ℝ) : ℂ) * w ^ 3 + ((27 / 2 * q - 27 / 8 : ℝ) : ℂ) * w ^ 2 +
              ((9 - 42 * q : ℝ) : ℂ) * w + 4‖ * τ_abs ^ 3 * (t₁_norm ^ 2) ^ 2)
    (h_gt :
      1 + (3 * ‖w‖ * τ_abs - 4) / (‖(3 : ℂ) * w - 12‖ * τ_abs + 4) <
        (3 / 4) * τ_abs * ‖w‖ * t₁_norm ^ 2 + y) :
    False := by
  rcases checkLeaf_deg5_mp ht with ⟨hd_nn, hd_sq, hcap, hyt_nn, hc6_nn, hc6_sq,
    hcw_nn, hcw_sq, hrad_nn, hrad_sq, h5⟩
  obtain ⟨hx_eff, hy_gt⟩ := x_cap_rhs_bridge hu0_nn hτ_lo hτ_hi hτ_ult h_u h_c_eq
    h_c.2 h_x.2 hx_cap h_gt hd_nn hd_sq hcap
  have hrem := pars_used_lt_two (x0 := x0) (x1 := x1) (d := d) (x1Cap := x1Cap)
    hu01 hc01 hu0_nn hc0_ge hc1_le hx0_nn hτ_lo h_u h_c_eq h_c.2 h_x.1 hr32 h_pars
    hx_eff hyt_nn hy_gt
  set x1Eff : ℚ := min x1 x1Cap
  set yt : ℚ := rhsLoQ u0 d - aHiQ u1 * x1Eff
  have hu0_r : 0 ≤ (u0 : ℝ) := ratCast_nonneg hu0_nn
  have ha_nn : 0 ≤ (aHiQ u1 : ℝ) := by
    have hq0 : aHiQ u1 = (3 / 4) * (61804 / 100000) * u1 := rfl
    have hr0 := congrArg ((↑) : ℚ → ℝ) hq0; push_cast at hr0
    have : 0 ≤ (u1 : ℝ) := ratCast_nonneg (hu0_nn.trans hu01)
    rw [hr0]; positivity
  have hyt_nn_r : 0 ≤ (yt : ℝ) := ratCast_nonneg hyt_nn
  have hyt_lt_y : (yt : ℝ) < y := by
    have hle : (yt : ℝ) ≤ (rhsLoQ u0 d : ℝ) - (aHiQ u1 : ℝ) * t₁_norm ^ 2 := by
      dsimp only [yt]; push_cast
      have := mul_le_mul_of_nonneg_left hx_eff ha_nn
      linarith only [this]
    exact hle.trans_lt hy_gt
  have hqLo_r : (qLoQ : ℝ) = 25 / 24 := by
    have hq0 : qLoQ = 25 / 24 := rfl
    have hr0 := congrArg ((↑) : ℚ → ℝ) hq0; norm_num at hr0; exact hr0
  have hqHi_r : (qHiQ : ℝ) = 3 / 2 := by
    have hq0 : qHiQ = 3 / 2 := rfl
    have hr0 := congrArg ((↑) : ℚ → ℝ) hq0; norm_num at hr0; exact hr0
  have ha5_ub : ‖((3 / 2 * q : ℝ) : ℂ) * w - 6‖ ^ 2 ≤ (a5SqHiQ u0 u1 c0 : ℝ) := by
    have hklo : ((3 / 2 * qLoQ * u0 : ℚ) : ℝ) ≤ (3 / 2 * q) * ‖w‖ := by
      push_cast; rw [hqLo_r]; nlinarith only [hu0_r, h_u.1, hq.1]
    have hkhi : (3 / 2 * q) * ‖w‖ ≤ ((3 / 2 * qHiQ * u1 : ℚ) : ℝ) := by
      push_cast; rw [hqHi_r]; nlinarith only [h_u.2, hq.2, norm_nonneg w]
    have h := norm_mul_sub_sq_le (3 / 2 * qLoQ * u0) (3 / 2 * qHiQ * u1) 6 c0
      (3 / 2 * q) h_c_eq (by linarith only [hq.1]) (by norm_num) hklo hkhi h_c.1
    have hq0 : a5SqHiQ u0 u1 c0 = max ((3 / 2 * qLoQ * u0 - 6 * c0) ^ 2 + 36 * (1 - c0 ^ 2))
        ((3 / 2 * qHiQ * u1 - 6 * c0) ^ 2 + 36 * (1 - c0 ^ 2)) := rfl
    have hr0 := congrArg ((↑) : ℚ → ℝ) hq0; push_cast at hr0
    rw [hr0]; push_cast at h ⊢
    simpa only [Complex.ofReal_ofNat, show (6 : ℝ) ^ 2 = 36 by norm_num] using h
  have hpLo_r : (pLoQ : ℝ) = 100 / 81 := by
    have hq0 : pLoQ = 100 / 81 := rfl
    have hr0 := congrArg ((↑) : ℚ → ℝ) hq0; norm_num at hr0; exact hr0
  have hpHi_r : (pHiQ : ℝ) = 9 / 4 := by
    have hq0 : pHiQ = 9 / 4 := rfl
    have hr0 := congrArg ((↑) : ℚ → ℝ) hq0; norm_num at hr0; exact hr0
  have hc6_lb : (c6SqLoQ u0 u1 c1 : ℝ) ≤ ‖((p : ℝ) : ℂ) * w - 6‖ ^ 2 := by
    have hklo : ((pLoQ * u0 : ℚ) : ℝ) ≤ p * ‖w‖ := by
      push_cast; rw [hpLo_r]; nlinarith only [hu0_r, h_u.1, hp.1]
    have hkhi : p * ‖w‖ ≤ ((pHiQ * u1 : ℚ) : ℝ) := by
      push_cast; rw [hpHi_r]; nlinarith only [h_u.2, hp.2, norm_nonneg w]
    have h : (c6SqLoQ u0 u1 c1 : ℝ) ≤ ‖((p : ℝ) : ℂ) * w - ((6 : ℝ) : ℂ)‖ ^ 2 :=
      minSqDiffQ_real_le (pLoQ * u0) (pHiQ * u1) 6 c1 p h_c_eq
        (by linarith only [hp.1]) (by norm_num) hklo hkhi h_c.2
    simpa only [Complex.ofReal_ofNat] using h
  have hrad_nn_r : 0 ≤ (rad : ℝ) := ratCast_nonneg hrad_nn
  have hrad_sq_r :
      ((2 + 2 * a5SqHiQ u0 u1 c0 * tauSqHiQ * x1Eff : ℚ) : ℝ) *
        (2 - (usedQ u0 u1 c1 x0 x1 d x1Cap : ℝ)) ≤ (rad : ℝ) ^ 2 := by
    have h' : (((2 + 2 * a5SqHiQ u0 u1 c0 * tauSqHiQ * x1Eff) *
        (2 - usedQ u0 u1 c1 x0 x1 d x1Cap) : ℚ) : ℝ) ≤ ((rad ^ 2 : ℚ) : ℝ) := by
      exact_mod_cast hrad_sq
    simpa only [Rat.cast_mul, Rat.cast_sub, Rat.cast_ofNat, Rat.cast_pow] using h'
  have htauSqHi_r : (tauSqHiQ : ℝ) = (61804 / 100000 : ℝ) ^ 2 := by
    have hq0 : tauSqHiQ = (61804 / 100000) * (61804 / 100000) := rfl
    have hr0 := congrArg ((↑) : ℚ → ℝ) hq0; push_cast at hr0; exact hr0.trans (by ring)
  have hcs : Z₄ + ‖((3 / 2 * q : ℝ) : ℂ) * w - 6‖ * τ_abs * t₁_norm * Z₃ ≤ (rad : ℝ) := by
    set B : ℝ := ‖((3 / 2 * q : ℝ) : ℂ) * w - 6‖ * τ_abs * t₁_norm
    have ha5_nn : 0 ≤ (a5SqHiQ u0 u1 c0 : ℝ) := (sq_nonneg _).trans ha5_ub
    have htauSq_nn : 0 ≤ (tauSqHiQ : ℝ) := by rw [htauSqHi_r]; positivity
    have hx1Eff_nn : 0 ≤ (x1Eff : ℝ) := (sq_nonneg t₁_norm).trans hx_eff
    have hB_sq : B ^ 2 ≤ (a5SqHiQ u0 u1 c0 : ℝ) * (tauSqHiQ : ℝ) * (x1Eff : ℝ) := by
      have hτ_nn : 0 ≤ τ_abs := by linarith only [hτ_lo]
      have hts : τ_abs ^ 2 ≤ (tauSqHiQ : ℝ) := by
        rw [htauSqHi_r]; nlinarith only [hτ_nn, hτ_hi]
      have hB' : B ^ 2 = ‖((3 / 2 * q : ℝ) : ℂ) * w - 6‖ ^ 2 * τ_abs ^ 2 * t₁_norm ^ 2 := by
        dsimp only [B]; ring
      rw [hB']
      have hτsq_nn : 0 ≤ τ_abs ^ 2 := sq_nonneg _
      have ha5tau_nn : 0 ≤ (a5SqHiQ u0 u1 c0 : ℝ) * (tauSqHiQ : ℝ) :=
        mul_nonneg ha5_nn htauSq_nn
      gcongr
    have hcs1 : (Z₄ + B * Z₃) ^ 2 ≤ (2 + 2 * B ^ 2) * ((Z₃ ^ 2 + Z₄ ^ 2) / 2) := by
      nlinarith only [sq_nonneg (B * Z₄ - Z₃)]
    have hrem_nn : 0 ≤ (Z₃ ^ 2 + Z₄ ^ 2) / 2 := by positivity
    have hsrad_nn : 0 ≤ 2 + 2 * (a5SqHiQ u0 u1 c0 : ℝ) * (tauSqHiQ : ℝ) * (x1Eff : ℝ) := by
      have hprod_nn : 0 ≤ 2 * (a5SqHiQ u0 u1 c0 : ℝ) * (tauSqHiQ : ℝ) * (x1Eff : ℝ) := by
        positivity
      linarith only [hprod_nn]
    have hcs2 : (2 + 2 * B ^ 2) * ((Z₃ ^ 2 + Z₄ ^ 2) / 2) ≤
        ((2 + 2 * a5SqHiQ u0 u1 c0 * tauSqHiQ * x1Eff : ℚ) : ℝ) *
          (2 - (usedQ u0 u1 c1 x0 x1 d x1Cap : ℝ)) := by
      push_cast
      have h1 : 2 + 2 * B ^ 2 ≤
          2 + 2 * (a5SqHiQ u0 u1 c0 : ℝ) * (tauSqHiQ : ℝ) * (x1Eff : ℝ) := by
        linarith only [hB_sq]
      exact mul_le_mul h1 hrem.le hrem_nn hsrad_nn
    exact le_of_sq_le_of_nonneg hrad_nn_r ((hcs1.trans hcs2).trans hrad_sq_r)
  have hP_le := norm_P_le hu01 hu0_nn hu1_le hc1_le h_u h_c_eq h_c hq hp hcw_nn hcw_sq
  have hc6_nn_r : 0 ≤ (c6 : ℝ) := ratCast_nonneg hc6_nn
  have hc6_sq_r : (c6 : ℝ) ^ 2 ≤ (c6SqLoQ u0 u1 c1 : ℝ) := by exact_mod_cast hc6_sq
  have hc6_le : (c6 : ℝ) ≤ ‖((p : ℝ) : ℂ) * w - 6‖ :=
    le_of_sq_le_of_nonneg (norm_nonneg _) (hc6_sq_r.trans hc6_lb)
  have htauLo_r : (tauLoQ : ℝ) = 61803 / 100000 := by
    have hq0 : tauLoQ = 61803 / 100000 := rfl
    have hr0 := congrArg ((↑) : ℚ → ℝ) hq0; norm_num at hr0; exact hr0
  have hLHS_le :
      (c6 : ℝ) * (tauLoQ : ℝ) * (yt : ℝ) ^ 2 ≤ ‖((p : ℝ) : ℂ) * w - 6‖ * τ_abs * y ^ 2 := by
    have hτ_le' : (tauLoQ : ℝ) ≤ τ_abs := by rw [htauLo_r]; exact hτ_lo
    have hyt_sq : (yt : ℝ) ^ 2 ≤ y ^ 2 := by nlinarith only [hyt_nn_r, hyt_lt_y]
    have hτ_nn : 0 ≤ (tauLoQ : ℝ) := by rw [htauLo_r]; positivity
    have hc6t : (c6 : ℝ) * (tauLoQ : ℝ) ≤ ‖((p : ℝ) : ℂ) * w - 6‖ * τ_abs := by gcongr
    have hc6t_nn : 0 ≤ (c6 : ℝ) * (tauLoQ : ℝ) := mul_nonneg hc6_nn_r hτ_nn
    gcongr
  have htauCuHi_r : (tauCuHiQ : ℝ) = (61804 / 100000 : ℝ) ^ 3 := by
    have hq0 : tauCuHiQ = ((61804 / 100000) * (61804 / 100000)) * (61804 / 100000) := rfl
    have hr0 := congrArg ((↑) : ℚ → ℝ) hq0; push_cast at hr0; exact hr0.trans (by ring)
  have hP_term :
      ‖-((3 / 4 * p : ℝ) : ℂ) * w ^ 3 + ((27 / 2 * q - 27 / 8 : ℝ) : ℂ) * w ^ 2 +
          ((9 - 42 * q : ℝ) : ℂ) * w + 4‖ * τ_abs ^ 3 * (t₁_norm ^ 2) ^ 2 ≤
        (pAbsQ u0 u1 cw : ℝ) * (tauCuHiQ : ℝ) * (x1Eff : ℝ) ^ 2 := by
    have hτ_nn : 0 ≤ τ_abs := by linarith only [hτ_lo]
    have hτ3 : τ_abs ^ 3 ≤ (tauCuHiQ : ℝ) := by
      rw [htauCuHi_r]; exact pow_le_pow_left₀ hτ_nn hτ_hi 3
    have hx_sq : (t₁_norm ^ 2) ^ 2 ≤ (x1Eff : ℝ) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) hx_eff 2
    have hP_nn : 0 ≤ (pAbsQ u0 u1 cw : ℝ) := (norm_nonneg _).trans hP_le
    have ht3_nn : 0 ≤ τ_abs ^ 3 := by positivity
    have htc_nn : 0 ≤ (tauCuHiQ : ℝ) := by rw [htauCuHi_r]; positivity
    have hmul1 :
        ‖-((3 / 4 * p : ℝ) : ℂ) * w ^ 3 + ((27 / 2 * q - 27 / 8 : ℝ) : ℂ) * w ^ 2 +
            ((9 - 42 * q : ℝ) : ℂ) * w + 4‖ * τ_abs ^ 3 ≤
          (pAbsQ u0 u1 cw : ℝ) * (tauCuHiQ : ℝ) :=
      mul_le_mul hP_le hτ3 ht3_nn hP_nn
    exact mul_le_mul hmul1 hx_sq (sq_nonneg _) (mul_nonneg hP_nn htc_nn)
  have h5_r : (rad : ℝ) + (pAbsQ u0 u1 cw : ℝ) * (tauCuHiQ : ℝ) * (x1Eff : ℝ) ^ 2 <
      (c6 : ℝ) * (tauLoQ : ℝ) * (yt : ℝ) ^ 2 := by
    have h' : ((rad + pAbsQ u0 u1 cw * tauCuHiQ * x1Eff ^ 2 : ℚ) : ℝ) <
        ((c6 * tauLoQ * yt ^ 2 : ℚ) : ℝ) := by exact_mod_cast h5
    push_cast at h'
    exact h'
  linarith only [h5_r, hLHS_le, h_deg5, hcs, hP_term]

end Papers.arxiv_1901_07367

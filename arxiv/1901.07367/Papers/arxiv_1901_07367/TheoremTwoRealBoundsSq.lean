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

/-!
# Linear Box-Bound Lemmas for Theorem 10

Proves the real/complex linear-box and `x_cap_rhs_bridge` interval-arithmetic lemmas used in
`TheoremTwoRealBoundsPars`, `TheoremTwoRealBoundsPoly`, `TheoremTwoRealBoundsDeg5`, and
`TheoremTwoRealBounds`.

## Main declarations

- `ratCast_nonneg`, `le_of_sq_le_of_nonneg`: real/rational inequality helpers.
- `minSqDiffQ_real_le`, `minSqDiffQ_nonneg`, `norm_mul_sub_sq_le`: complex linear-box bounds.
- `x_cap_rhs_bridge`: effective upper bound on `t₁_norm ^ 2` and lower bound on `y`.

## Source correspondence

Supports Theorem 10 (`main.tex:581-767`) in `main.tex`
(`arXiv:1901.07367v1`).
-/

public section

namespace Papers.arxiv_1901_07367

/-- Nonnegativity cast from `ℚ` to `ℝ`. -/
theorem ratCast_nonneg {a : ℚ} (h : 0 ≤ a) : (0 : ℝ) ≤ (a : ℝ) := Rat.cast_nonneg.mpr h

private lemma norm_mul_sub_sq_eq {w : ℂ} {k a c : ℝ} (hc : w.re = ‖w‖ * c) :
    ‖((k : ℝ) : ℂ) * w - (a : ℂ)‖ ^ 2 =
      k ^ 2 * ‖w‖ ^ 2 - 2 * a * k * ‖w‖ * c + a ^ 2 := by
  have hre : (((k : ℝ) : ℂ) * w - (a : ℂ)).re = k * ‖w‖ * c - a := by
    simp [hc]; ring
  have him : (((k : ℝ) : ℂ) * w - (a : ℂ)).im = k * w.im := by simp
  have hnorm_sq : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him, hnorm_sq, hc]
  ring

/-- Soundness of the rational lower bound `minSqDiffQ`. -/
theorem minSqDiffQ_real_le (klo khi a c1 : ℚ) {w : ℂ} (k : ℝ) {c : ℝ}
    (hc : w.re = ‖w‖ * c) (hk : 0 ≤ k) (ha : 0 ≤ (a : ℝ))
    (hklo : (klo : ℝ) ≤ k * ‖w‖) (hkhi : k * ‖w‖ ≤ (khi : ℝ)) (hc1 : c ≤ (c1 : ℝ)) :
    (minSqDiffQ klo khi a c1 : ℝ) ≤ ‖((k : ℝ) : ℂ) * w - ((a : ℝ) : ℂ)‖ ^ 2 := by
  rw [norm_mul_sub_sq_eq hc]
  have hkw : 0 ≤ k * ‖w‖ := mul_nonneg hk (norm_nonneg w)
  have hmul_c : (a : ℝ) * (k * ‖w‖) * c ≤ (a : ℝ) * (k * ‖w‖) * (c1 : ℝ) :=
    mul_le_mul_of_nonneg_left hc1 (mul_nonneg ha hkw)
  have h1 : k ^ 2 * ‖w‖ ^ 2 - 2 * (a : ℝ) * k * ‖w‖ * (c1 : ℝ) + (a : ℝ) ^ 2 ≤
      k ^ 2 * ‖w‖ ^ 2 - 2 * (a : ℝ) * k * ‖w‖ * c + (a : ℝ) ^ 2 := by
    linarith only [hmul_c]
  have h2 : k ^ 2 * ‖w‖ ^ 2 - 2 * (a : ℝ) * k * ‖w‖ * (c1 : ℝ) + (a : ℝ) ^ 2 =
      (k * ‖w‖ - (a : ℝ) * (c1 : ℝ)) ^ 2 + (a : ℝ) ^ 2 * (1 - (c1 : ℝ) ^ 2) := by ring
  rw [h2] at h1
  refine le_trans ?_ h1
  by_cases hA : a * c1 ≤ klo
  · rw [minSqDiffQ_of_le_left hA]
    push_cast
    have hA' : (a : ℝ) * (c1 : ℝ) ≤ (klo : ℝ) := by exact_mod_cast hA
    have hsq : ((klo : ℝ) - (a : ℝ) * (c1 : ℝ)) ^ 2 ≤ (k * ‖w‖ - (a : ℝ) * (c1 : ℝ)) ^ 2 := by
      nlinarith only [hA', hklo]
    linarith only [hsq]
  · by_cases hB : khi ≤ a * c1
    · rw [minSqDiffQ_of_ge_right hA hB]
      push_cast
      have hB' : (khi : ℝ) ≤ (a : ℝ) * (c1 : ℝ) := by exact_mod_cast hB
      have hsq : ((khi : ℝ) - (a : ℝ) * (c1 : ℝ)) ^ 2 ≤ (k * ‖w‖ - (a : ℝ) * (c1 : ℝ)) ^ 2 := by
        nlinarith only [hB', hkhi]
      linarith only [hsq]
    · rw [minSqDiffQ_of_mid hA hB]
      push_cast
      have hsq : 0 ≤ (k * ‖w‖ - (a : ℝ) * (c1 : ℝ)) ^ 2 := sq_nonneg _
      linarith only [hsq]

/-- Box upper bound on `‖k * w - a‖ ^ 2`. -/
theorem norm_mul_sub_sq_le (klo khi a c0 : ℚ) {w : ℂ} (k : ℝ) {c : ℝ}
    (hc : w.re = ‖w‖ * c) (hk : 0 ≤ k) (ha : 0 ≤ (a : ℝ))
    (hklo : (klo : ℝ) ≤ k * ‖w‖) (hkhi : k * ‖w‖ ≤ (khi : ℝ)) (hc0 : (c0 : ℝ) ≤ c) :
    ‖((k : ℝ) : ℂ) * w - ((a : ℝ) : ℂ)‖ ^ 2 ≤
      max (((klo : ℝ) - (a : ℝ) * (c0 : ℝ)) ^ 2 + (a : ℝ) ^ 2 * (1 - (c0 : ℝ) ^ 2))
        (((khi : ℝ) - (a : ℝ) * (c0 : ℝ)) ^ 2 + (a : ℝ) ^ 2 * (1 - (c0 : ℝ) ^ 2)) := by
  rw [norm_mul_sub_sq_eq hc]
  have hkw : 0 ≤ k * ‖w‖ := mul_nonneg hk (norm_nonneg w)
  have hmul_c : (a : ℝ) * (k * ‖w‖) * (c0 : ℝ) ≤ (a : ℝ) * (k * ‖w‖) * c :=
    mul_le_mul_of_nonneg_left hc0 (mul_nonneg ha hkw)
  have hid : k ^ 2 * ‖w‖ ^ 2 - 2 * (a : ℝ) * k * ‖w‖ * (c0 : ℝ) + (a : ℝ) ^ 2 =
      (k * ‖w‖ - (a : ℝ) * (c0 : ℝ)) ^ 2 + (a : ℝ) ^ 2 * (1 - (c0 : ℝ) ^ 2) := by ring
  have h1 : k ^ 2 * ‖w‖ ^ 2 - 2 * (a : ℝ) * k * ‖w‖ * c + (a : ℝ) ^ 2 ≤
      (k * ‖w‖ - (a : ℝ) * (c0 : ℝ)) ^ 2 + (a : ℝ) ^ 2 * (1 - (c0 : ℝ) ^ 2) := by
    linarith only [hmul_c, hid]
  refine h1.trans ?_
  rcases le_total (k * ‖w‖) ((a : ℝ) * (c0 : ℝ)) with hle | hge
  · refine le_max_of_le_left ?_
    nlinarith only [hklo, hle]
  · refine le_max_of_le_right ?_
    nlinarith only [hkhi, hge]

/-- Monotonicity of square root comparison for nonnegative targets. -/
theorem le_of_sq_le_of_nonneg {x y : ℝ} (hy : 0 ≤ y) (hsq : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  nlinarith only [hy, hsq]

/-- Nonnegativity of `minSqDiffQ` when `c1 ^ 2 ≤ 1`. -/
theorem minSqDiffQ_nonneg (klo khi a c1 : ℚ) (hc1 : c1 ^ 2 ≤ 1) :
    0 ≤ minSqDiffQ klo khi a c1 := by
  have h1 : 0 ≤ a ^ 2 * (1 - c1 ^ 2) := mul_nonneg (sq_nonneg a) (sub_nonneg.mpr hc1)
  by_cases hA : a * c1 ≤ klo
  · rw [minSqDiffQ_of_le_left hA]
    exact add_nonneg (sq_nonneg _) h1
  · by_cases hB : khi ≤ a * c1
    · rw [minSqDiffQ_of_ge_right hA hB]
      exact add_nonneg (sq_nonneg _) h1
    · rw [minSqDiffQ_of_mid hA hB]
      exact h1

/-- Effective upper bound on `t₁_norm ^ 2` and lower bound on `y`. -/
theorem x_cap_rhs_bridge {u0 u1 c1 x1 d x1Cap : ℚ}
    (hu0_nn : 0 ≤ u0)
    {w : ℂ} {τ_abs t₁_norm y : ℝ}
    (hτ_lo : (61803 / 100000 : ℝ) ≤ τ_abs) (hτ_hi : τ_abs ≤ (61804 / 100000 : ℝ))
    (hτ_ult : 3 * ‖w‖ * τ_abs < 4)
    (h_u : (u0 : ℝ) ≤ ‖w‖ ∧ ‖w‖ ≤ (u1 : ℝ))
    {c : ℝ} (h_c_eq : w.re = ‖w‖ * c) (hc : c ≤ (c1 : ℝ))
    (h_x2 : t₁_norm ^ 2 ≤ (x1 : ℝ))
    (hx_cap : t₁_norm ^ 2 * (‖(3 : ℂ) * w - 12‖ * τ_abs + 4) ≤ 4)
    (h_gt : 1 + (3 * ‖w‖ * τ_abs - 4) / (‖(3 : ℂ) * w - 12‖ * τ_abs + 4) <
      (3 / 4) * τ_abs * ‖w‖ * t₁_norm ^ 2 + y)
    (hd_nn : 0 ≤ d) (hd_sq : d ^ 2 ≤ d312SqLoQ u0 u1 c1)
    (hcap : 4 ≤ (d * tauLoQ + 4) * x1Cap) :
    t₁_norm ^ 2 ≤ ((min x1 x1Cap : ℚ) : ℝ) ∧
      (rhsLoQ u0 d : ℝ) - (aHiQ u1 : ℝ) * t₁_norm ^ 2 < y := by
  have hd312_lb : (d312SqLoQ u0 u1 c1 : ℝ) ≤ ‖(3 : ℂ) * w - 12‖ ^ 2 := by
    have h : (d312SqLoQ u0 u1 c1 : ℝ) ≤ ‖((3 : ℝ) : ℂ) * w - ((12 : ℝ) : ℂ)‖ ^ 2 :=
      minSqDiffQ_real_le (3 * u0) (3 * u1) 12 c1 3 h_c_eq (by norm_num) (by norm_num)
        (by push_cast; linarith only [h_u.1]) (by push_cast; linarith only [h_u.2]) hc
    simpa only [Complex.ofReal_ofNat] using h
  have hd_sq_r : (d : ℝ) ^ 2 ≤ (d312SqLoQ u0 u1 c1 : ℝ) := by exact_mod_cast hd_sq
  have hd_le : (d : ℝ) ≤ ‖(3 : ℂ) * w - 12‖ :=
    le_of_sq_le_of_nonneg (norm_nonneg _) (hd_sq_r.trans hd312_lb)
  have hd_nn_r : 0 ≤ (d : ℝ) := ratCast_nonneg hd_nn
  have hden_pos : 0 < (d : ℝ) * (61803 / 100000 : ℝ) + 4 := by nlinarith only [hd_nn_r]
  have hden_le : (d : ℝ) * (61803 / 100000 : ℝ) + 4 ≤ ‖(3 : ℂ) * w - 12‖ * τ_abs + 4 := by
    nlinarith only [hd_nn_r, hd_le, hτ_lo]
  have htauLo_q : tauLoQ = 61803 / 100000 := rfl
  have hcap_r : (4 : ℝ) ≤ ((d : ℝ) * (61803 / 100000) + 4) * (x1Cap : ℝ) := by
    have hq : (4 : ℚ) ≤ (d * (61803 / 100000) + 4) * x1Cap := htauLo_q ▸ hcap
    have h : (4 : ℝ) ≤ (((d * (61803 / 100000) + 4) * x1Cap : ℚ) : ℝ) := by exact_mod_cast hq
    push_cast at h
    exact h
  have hx_le_cap : t₁_norm ^ 2 ≤ (x1Cap : ℝ) := by
    have ht_sq_nn : 0 ≤ t₁_norm ^ 2 := sq_nonneg _
    have h2 : t₁_norm ^ 2 * ((d : ℝ) * (61803 / 100000) + 4) ≤
        t₁_norm ^ 2 * (‖(3 : ℂ) * w - 12‖ * τ_abs + 4) := by gcongr
    have h1 : t₁_norm ^ 2 * ((d : ℝ) * (61803 / 100000) + 4) ≤
        (x1Cap : ℝ) * ((d : ℝ) * (61803 / 100000) + 4) := by
      linarith only [h2, hx_cap, hcap_r]
    exact le_of_mul_le_mul_right h1 hden_pos
  have hx_le_eff : t₁_norm ^ 2 ≤ ((min x1 x1Cap : ℚ) : ℝ) := by
    rw [Rat.cast_min]; exact le_min h_x2 hx_le_cap
  have hrhs_le : (rhsLoQ u0 d : ℝ) ≤
      1 + (3 * ‖w‖ * τ_abs - 4) / (‖(3 : ℂ) * w - 12‖ * τ_abs + 4) := by
    have hrhs_q : rhsLoQ u0 d = 1 + (3 * u0 * (61803 / 100000) - 4) / (d * (61803 / 100000) + 4) :=
      rfl
    have hrhs_r := congrArg ((↑) : ℚ → ℝ) hrhs_q
    push_cast at hrhs_r
    rw [hrhs_r]
    have hu0_r : 0 ≤ (u0 : ℝ) := ratCast_nonneg hu0_nn
    have hnum_le : 3 * (u0 : ℝ) * (61803 / 100000) - 4 ≤ 3 * ‖w‖ * τ_abs - 4 := by
      nlinarith only [hu0_r, h_u.1, hτ_lo]
    have hden_pos2 : 0 < ‖(3 : ℂ) * w - 12‖ * τ_abs + 4 := by linarith only [hden_pos, hden_le]
    have hdiv : (3 * (u0 : ℝ) * (61803 / 100000) - 4) / ((d : ℝ) * (61803 / 100000) + 4) ≤
        (3 * ‖w‖ * τ_abs - 4) / (‖(3 : ℂ) * w - 12‖ * τ_abs + 4) := by
      rw [div_le_div_iff₀ hden_pos hden_pos2]
      nlinarith only [hnum_le, hden_le, hden_pos, hτ_ult]
    linarith only [hdiv]
  have ha_le : (3 / 4 : ℝ) * τ_abs * ‖w‖ ≤ (aHiQ u1 : ℝ) := by
    have haHi_q : aHiQ u1 = (3 / 4) * (61804 / 100000) * u1 := rfl
    have haHi_r := congrArg ((↑) : ℚ → ℝ) haHi_q
    push_cast at haHi_r
    rw [haHi_r]
    nlinarith only [h_u.2, hτ_hi, norm_nonneg w]
  refine ⟨hx_le_eff, ?_⟩
  have hmul : (3 / 4 : ℝ) * τ_abs * ‖w‖ * t₁_norm ^ 2 ≤ (aHiQ u1 : ℝ) * t₁_norm ^ 2 :=
    mul_le_mul_of_nonneg_right ha_le (sq_nonneg _)
  linarith only [hrhs_le, h_gt, hmul]

end Papers.arxiv_1901_07367

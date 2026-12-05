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
# Fifth-Order Complex Polynomial Bound for Theorem 10

Proves `norm_P_le`, establishing the rational box upper bound `pAbsQ u0 u1 cw` on the cubic
complex polynomial `P(w)` occurring in the fifth-order elimination of Theorem 10.

## Main declarations

- `norm_P_le`: upper bound `pAbsQ` for `‖P(w)‖` on a box.

## Source correspondence

Supports Theorem 10 (`main.tex:581-767`) in `main.tex`
(`arXiv:1901.07367v1`).
-/

public section

namespace Papers.arxiv_1901_07367

/-- Upper bound `pAbsQ` for the complex fifth-order polynomial `‖P(w)‖`. -/
theorem norm_P_le {u0 u1 c0 c1 cw : ℚ}
    (hu01 : u0 ≤ u1) (hu0_nn : 0 ≤ u0) (hu1_le : u1 ≤ 54 / 25) (hc1_le : c1 ≤ 1)
    {w : ℂ} {q p : ℝ} (h_u : (u0 : ℝ) ≤ ‖w‖ ∧ ‖w‖ ≤ (u1 : ℝ))
    {c : ℝ} (h_c_eq : w.re = ‖w‖ * c) (h_c : (c0 : ℝ) ≤ c ∧ c ≤ (c1 : ℝ))
    (hq : (25 / 24 : ℝ) ≤ q ∧ q ≤ 3 / 2) (hp : (100 / 81 : ℝ) ≤ p ∧ p ≤ 9 / 4)
    (hcw_nn : 0 ≤ cw) (hcw_sq : 2 * (1 - c0) ≤ cw ^ 2) :
    ‖-((3 / 4 * p : ℝ) : ℂ) * w ^ 3 + ((27 / 2 * q - 27 / 8 : ℝ) : ℂ) * w ^ 2 +
        ((9 - 42 * q : ℝ) : ℂ) * w + 4‖ ≤ (pAbsQ u0 u1 cw : ℝ) := by
  set u : ℝ := ‖w‖
  have hu_nn : 0 ≤ u := norm_nonneg w
  have hu0_r : 0 ≤ (u0 : ℝ) := Rat.cast_nonneg.mpr hu0_nn
  have hu1_r : 0 ≤ (u1 : ℝ) := Rat.cast_nonneg.mpr (hu0_nn.trans hu01)
  have hu1_le_r : (u1 : ℝ) ≤ 54 / 25 := by
    have h' : (u1 : ℝ) ≤ ((54 / 25 : ℚ) : ℝ) := Rat.cast_le.mpr hu1_le
    push_cast at h'
    exact h'
  have hc1_le_r : (c1 : ℝ) ≤ 1 := by exact_mod_cast hc1_le
  let PuR : ℝ := -(3 / 4) * p * u ^ 3 + (27 / 2 * q - 27 / 8) * u ^ 2 + (9 - 42 * q) * u + 4
  let Pw : ℂ := -((3 / 4 * p : ℝ) : ℂ) * w ^ 3 +
    ((27 / 2 * q - 27 / 8 : ℝ) : ℂ) * w ^ 2 + ((9 - 42 * q : ℝ) : ℂ) * w + 4
  let Fw : ℂ := -((3 / 4 * p : ℝ) : ℂ) * (w ^ 2 + w * (u : ℂ) + (u : ℂ) ^ 2) +
    ((27 / 2 * q - 27 / 8 : ℝ) : ℂ) * (w + (u : ℂ)) + ((9 - 42 * q : ℝ) : ℂ)
  have hsplit : Pw = (PuR : ℂ) + (w - (u : ℂ)) * Fw := by
    dsimp only [Pw, PuR, Fw]; push_cast; ring
  have htri : ‖Pw‖ ≤ |PuR| + ‖w - (u : ℂ)‖ * ‖Fw‖ := by
    rw [hsplit]
    calc
      ‖(PuR : ℂ) + (w - (u : ℂ)) * Fw‖ ≤ ‖(PuR : ℂ)‖ + ‖(w - (u : ℂ)) * Fw‖ :=
        norm_add_le _ _
      _ = |PuR| + ‖w - (u : ℂ)‖ * ‖Fw‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs, Complex.norm_mul]
  have hu_le_54 : u ≤ 54 / 25 := h_u.2.trans hu1_le_r
  have hq_quad_np : 27 / 2 * u ^ 2 - 42 * u ≤ 0 := by
    have : 27 / 2 * u - 42 ≤ 0 := by linarith only [hu_le_54]
    nlinarith only [hu_nn, this]
  have hpHi_r : (pHiQ : ℝ) = 9 / 4 := by
    have hq0 : pHiQ = 9 / 4 := rfl
    have h := congrArg ((↑) : ℚ → ℝ) hq0; norm_num at h; exact h
  have hqHi_r : (qHiQ : ℝ) = 3 / 2 := by
    have hq0 : qHiQ = 3 / 2 := rfl
    have h := congrArg ((↑) : ℚ → ℝ) hq0; norm_num at h; exact h
  have hpLo_r : (pLoQ : ℝ) = 100 / 81 := by
    have hq0 : pLoQ = 100 / 81 := rfl
    have h := congrArg ((↑) : ℚ → ℝ) hq0; norm_num at h; exact h
  have hqLo_r : (qLoQ : ℝ) = 25 / 24 := by
    have hq0 : qLoQ = 25 / 24 := rfl
    have h := congrArg ((↑) : ℚ → ℝ) hq0; norm_num at h; exact h
  have hPu_lo :
      ((-(3 / 4) * pHiQ * u1 ^ 3 + (27 / 2 * qHiQ - 27 / 8) * u0 ^ 2 +
        (9 - 42 * qHiQ) * u1 + 4 : ℚ) : ℝ) ≤ PuR := by
    dsimp only [PuR]; push_cast; rw [hpHi_r, hqHi_r]
    have hu_p : u ^ 3 ≤ (u1 : ℝ) ^ 3 := pow_le_pow_left₀ hu_nn h_u.2 3
    have hpu : p * u ^ 3 ≤ (9 / 4 : ℝ) * (u1 : ℝ) ^ 3 :=
      mul_le_mul hp.2 hu_p (pow_nonneg hu_nn 3) (by norm_num)
    have h1 : -(3 / 4 : ℝ) * (9 / 4) * (u1 : ℝ) ^ 3 ≤ -(3 / 4 : ℝ) * p * u ^ 3 := by
      linarith only [hpu]
    have h2 : (3 / 2 : ℝ) * (27 / 2 * u ^ 2 - 42 * u) ≤ q * (27 / 2 * u ^ 2 - 42 * u) :=
      mul_le_mul_of_nonpos_right hq.2 hq_quad_np
    have hu_sq : (u0 : ℝ) ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hu0_r h_u.1 2
    have h3 : (27 / 2 * (3 / 2 : ℝ) - 27 / 8) * (u0 : ℝ) ^ 2 +
        (9 - 42 * (3 / 2 : ℝ)) * (u1 : ℝ) + 4 ≤
        (27 / 2 * (3 / 2 : ℝ) - 27 / 8) * u ^ 2 + (9 - 42 * (3 / 2 : ℝ)) * u + 4 := by
      linarith only [hu_sq, h_u.2]
    linarith only [h1, h2, h3]
  have hPu_hi :
      PuR ≤ ((-(3 / 4) * pLoQ * u0 ^ 3 + (27 / 2 * qLoQ - 27 / 8) * u1 ^ 2 +
        (9 - 42 * qLoQ) * u0 + 4 : ℚ) : ℝ) := by
    dsimp only [PuR]; push_cast; rw [hpLo_r, hqLo_r]
    have hu_p : (u0 : ℝ) ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ hu0_r h_u.1 3
    have hpu : (100 / 81 : ℝ) * (u0 : ℝ) ^ 3 ≤ p * u ^ 3 :=
      mul_le_mul hp.1 hu_p (pow_nonneg hu0_r 3) (by linarith only [hp.1])
    have h1 : -(3 / 4 : ℝ) * p * u ^ 3 ≤ -(3 / 4 : ℝ) * (100 / 81) * (u0 : ℝ) ^ 3 := by
      linarith only [hpu]
    have h2 : q * (27 / 2 * u ^ 2 - 42 * u) ≤ (25 / 24 : ℝ) * (27 / 2 * u ^ 2 - 42 * u) :=
      mul_le_mul_of_nonpos_right hq.1 hq_quad_np
    have hu_sq : u ^ 2 ≤ (u1 : ℝ) ^ 2 := pow_le_pow_left₀ hu_nn h_u.2 2
    have h3 : (27 / 2 * (25 / 24 : ℝ) - 27 / 8) * u ^ 2 + (9 - 42 * (25 / 24 : ℝ)) * u + 4 ≤
        (27 / 2 * (25 / 24 : ℝ) - 27 / 8) * (u1 : ℝ) ^ 2 +
          (9 - 42 * (25 / 24 : ℝ)) * (u0 : ℝ) + 4 := by
      linarith only [hu_sq, h_u.1]
    linarith only [h1, h2, h3]
  have hPu_abs : |PuR| ≤ (puAbsQ u0 u1 : ℝ) := by
    have hlo_r : -((-(3 / 4) * pHiQ * u1 ^ 3 + (27 / 2 * qHiQ - 27 / 8) * u0 ^ 2 +
        (9 - 42 * qHiQ) * u1 + 4 : ℚ) : ℝ) ≤ (puAbsQ u0 u1 : ℝ) := by
      exact_mod_cast neg_puLo_le_puAbsQ u0 u1
    have hhi_r : ((-(3 / 4) * pLoQ * u0 ^ 3 + (27 / 2 * qLoQ - 27 / 8) * u1 ^ 2 +
        (9 - 42 * qLoQ) * u0 + 4 : ℚ) : ℝ) ≤ (puAbsQ u0 u1 : ℝ) := by
      exact_mod_cast puHi_le_puAbsQ u0 u1
    exact abs_le.mpr ⟨neg_le.mpr ((neg_le_neg hPu_lo).trans hlo_r), hPu_hi.trans hhi_r⟩
  have hcw_nn_r : 0 ≤ (cw : ℝ) := Rat.cast_nonneg.mpr hcw_nn
  have hcw_sq_r : (2 : ℝ) * (1 - (c0 : ℝ)) ≤ (cw : ℝ) ^ 2 := by exact_mod_cast hcw_sq
  have hdw_le : ‖w - (u : ℂ)‖ ≤ (cw : ℝ) * (u1 : ℝ) := by
    have hsq : ‖w - (u : ℂ)‖ ^ 2 ≤ ((cw : ℝ) * (u1 : ℝ)) ^ 2 := by
      have hre : (w - (u : ℂ)).re = u * c - u := by simp [h_c_eq]
      have him : (w - (u : ℂ)).im = w.im := by simp
      have hnorm_sq : u ^ 2 = (u * c) ^ 2 + w.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, h_c_eq]; ring
      have hwu : ‖w - (u : ℂ)‖ ^ 2 = 2 * u ^ 2 * (1 - c) := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
        have hid : (u * c - u) * (u * c - u) + w.im * w.im =
            ((u * c) ^ 2 + w.im ^ 2) + (u ^ 2 - 2 * u ^ 2 * c) := by ring
        rw [hid, ← hnorm_sq]
        ring
      rw [hwu]
      have h1c_nn : 0 ≤ 1 - c := by linarith only [h_c.2, hc1_le_r]
      have hu_sq : u ^ 2 ≤ (u1 : ℝ) ^ 2 := pow_le_pow_left₀ hu_nn h_u.2 2
      have h21c : 2 * u ^ 2 * (1 - c) ≤ 2 * (u1 : ℝ) ^ 2 * (1 - (c0 : ℝ)) :=
        mul_le_mul (by linarith only [hu_sq]) (by linarith only [h_c.1]) h1c_nn (by positivity)
      have hcw_u1 : 2 * (1 - (c0 : ℝ)) * (u1 : ℝ) ^ 2 ≤ (cw : ℝ) ^ 2 * (u1 : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hcw_sq_r (sq_nonneg _)
      linarith only [h21c, hcw_u1]
    nlinarith only [mul_nonneg hcw_nn_r hu1_r, hsq]
  have hFw_le : ‖Fw‖ ≤ (dfQ u1 : ℝ) := by
    have ht1 : ‖-((3 / 4 * p : ℝ) : ℂ) * (w ^ 2 + w * (u : ℂ) + (u : ℂ) ^ 2)‖ ≤
        (3 / 4 : ℝ) * (9 / 4 : ℝ) * (3 * (u1 : ℝ) ^ 2) := by
      rw [Complex.norm_mul, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (by linarith only [hp.1])]
      have hsum : ‖w ^ 2 + w * (u : ℂ) + (u : ℂ) ^ 2‖ ≤ 3 * (u1 : ℝ) ^ 2 := by
        calc
          ‖w ^ 2 + w * (u : ℂ) + (u : ℂ) ^ 2‖
              ≤ ‖w ^ 2 + w * (u : ℂ)‖ + ‖(u : ℂ) ^ 2‖ := norm_add_le _ _
          _ ≤ ‖w ^ 2‖ + ‖w * (u : ℂ)‖ + ‖(u : ℂ) ^ 2‖ := by gcongr; exact norm_add_le _ _
          _ = 3 * u ^ 2 := by
              rw [Complex.norm_pow, Complex.norm_mul, Complex.norm_pow, Complex.norm_real,
                Real.norm_of_nonneg hu_nn]
              change u ^ 2 + u * u + u ^ 2 = 3 * u ^ 2
              ring
          _ ≤ 3 * (u1 : ℝ) ^ 2 := by
              have hu_sq : u ^ 2 ≤ (u1 : ℝ) ^ 2 := pow_le_pow_left₀ hu_nn h_u.2 2
              linarith only [hu_sq]
      have h94 : (3 / 4 : ℝ) * p ≤ (3 / 4 : ℝ) * (9 / 4 : ℝ) := by linarith only [hp.2]
      exact mul_le_mul h94 hsum (norm_nonneg _) (by norm_num)
    have ht2 : ‖((27 / 2 * q - 27 / 8 : ℝ) : ℂ) * (w + (u : ℂ))‖ ≤
        (27 / 2 * (3 / 2 : ℝ) - 27 / 8) * (2 * (u1 : ℝ)) := by
      rw [Complex.norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith only [hq.1])]
      have hsum : ‖w + (u : ℂ)‖ ≤ 2 * (u1 : ℝ) := by
        calc
          ‖w + (u : ℂ)‖ ≤ ‖w‖ + ‖(u : ℂ)‖ := norm_add_le _ _
          _ = 2 * u := by
              rw [Complex.norm_real, Real.norm_of_nonneg hu_nn]
              change u + u = 2 * u
              ring
          _ ≤ 2 * (u1 : ℝ) := by linarith only [h_u.2]
      have hq_le : 27 / 2 * q - 27 / 8 ≤ 27 / 2 * (3 / 2 : ℝ) - 27 / 8 := by linarith only [hq.2]
      exact mul_le_mul hq_le hsum (norm_nonneg _) (by norm_num)
    have ht3 : ‖((9 - 42 * q : ℝ) : ℂ)‖ ≤ 42 * (3 / 2 : ℝ) - 9 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith only [hq.1])]
      linarith only [hq.2]
    have hFw_tri : ‖Fw‖ ≤
        (3 / 4 : ℝ) * (9 / 4 : ℝ) * (3 * (u1 : ℝ) ^ 2) +
          (27 / 2 * (3 / 2 : ℝ) - 27 / 8) * (2 * (u1 : ℝ)) +
          (42 * (3 / 2 : ℝ) - 9) := by
      calc
        ‖Fw‖ ≤ ‖-((3 / 4 * p : ℝ) : ℂ) * (w ^ 2 + w * (u : ℂ) + (u : ℂ) ^ 2) +
              ((27 / 2 * q - 27 / 8 : ℝ) : ℂ) * (w + (u : ℂ))‖ +
            ‖((9 - 42 * q : ℝ) : ℂ)‖ := norm_add_le _ _
        _ ≤ ‖-((3 / 4 * p : ℝ) : ℂ) * (w ^ 2 + w * (u : ℂ) + (u : ℂ) ^ 2)‖ +
              ‖((27 / 2 * q - 27 / 8 : ℝ) : ℂ) * (w + (u : ℂ))‖ +
              ‖((9 - 42 * q : ℝ) : ℂ)‖ := by gcongr; exact norm_add_le _ _
        _ ≤ _ := by linarith only [ht1, ht2, ht3]
    have hdf_q : dfQ u1 = (3 / 4) * (9 / 4) * (3 * u1 ^ 2) +
        (27 / 2 * (3 / 2) - 27 / 8) * (2 * u1) + (42 * (3 / 2) - 9) := rfl
    have hdf_r := congrArg ((↑) : ℚ → ℝ) hdf_q
    push_cast at hdf_r
    exact hFw_tri.trans_eq hdf_r.symm
  have hFw_nonneg : 0 ≤ (dfQ u1 : ℝ) := (norm_nonneg Fw).trans hFw_le
  have hpAbs_q : pAbsQ u0 u1 cw = puAbsQ u0 u1 + cw * u1 * dfQ u1 := rfl
  have hpAbs_r := congrArg ((↑) : ℚ → ℝ) hpAbs_q
  push_cast at hpAbs_r
  calc
    ‖Pw‖ ≤ |PuR| + ‖w - (u : ℂ)‖ * ‖Fw‖ := htri
    _ ≤ (puAbsQ u0 u1 : ℝ) + ((cw : ℝ) * (u1 : ℝ)) * (dfQ u1 : ℝ) := by gcongr
    _ = (pAbsQ u0 u1 cw : ℝ) := hpAbs_r.symm

end Papers.arxiv_1901_07367

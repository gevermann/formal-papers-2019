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

import Papers.arxiv_1901_07367.TheoremTwoRealBoundsDeg5
import Papers.arxiv_1901_07367.TheoremTwoRealBoundsPars
import Papers.arxiv_1901_07367.TheoremTwoRealBoundsSq

/-!
# Soundness of the Rational Box-Tree Verifier for Theorem 10

Proves real and complex soundness (`checkTree_sound`) of the computable rational certificate
verifier (`BoxTree`, `ProofWitness`, `checkLeaf`, `checkTree` from `TheoremTwoBoxTree`) for the
fifth-order Parseval/Cauchy–Schwarz elimination in Theorem 10
(`main.tex`, `main.tex:581-767`) when $3 |w| |\tau| < 4$ (replacing
the unproved step at `main.tex:757` while proving the exact statement of Theorem 10), building on
`TheoremTwoRealBoundsSq`, `TheoremTwoRealBoundsPars`, `TheoremTwoRealBoundsPoly`, and
`TheoremTwoRealBoundsDeg5`.

## Main declarations

- `checkTree_sound`: soundness of `checkTree` over `ℝ` and `ℂ`.

## Source correspondence

Supports Theorem 10 (`main.tex:581-767`) in `main.tex`
(`arXiv:1901.07367v1`).
-/

public section

namespace Papers.arxiv_1901_07367

private lemma checkLeaf_sound {u0 u1 c0 c1 x0 x1 : ℚ} {wit : ProofWitness}
    (ht : checkLeaf u0 u1 c0 c1 x0 x1 wit = true)
    (hu01 : u0 ≤ u1) (hc01 : c0 ≤ c1)
    (hu0_nn : 0 ≤ u0) (hu1_le : u1 ≤ 54 / 25)
    (hc0_ge : -1 ≤ c0) (hc1_le : c1 ≤ 1)
    (hx0_nn : 0 ≤ x0)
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
  have hd312_lb : (d312SqLoQ u0 u1 c1 : ℝ) ≤ ‖(3 : ℂ) * w - 12‖ ^ 2 := by
    have h : (d312SqLoQ u0 u1 c1 : ℝ) ≤ ‖((3 : ℝ) : ℂ) * w - ((12 : ℝ) : ℂ)‖ ^ 2 :=
      minSqDiffQ_real_le (3 * u0) (3 * u1) 12 c1 3 h_c_eq (by norm_num) (by norm_num)
        (by push_cast; linarith only [h_u.1]) (by push_cast; linarith only [h_u.2]) h_c.2
    simpa only [Complex.ofReal_ofNat] using h
  have htauLo_r : (tauLoQ : ℝ) = 61803 / 100000 := by
    have hq0 : tauLoQ = 61803 / 100000 := rfl
    have hr0 := congrArg ((↑) : ℚ → ℝ) hq0; norm_num at hr0; exact hr0
  cases wit with
  | uExcl =>
      have ht0 := checkLeaf_uExcl_mp ht
      have ht' : (4 : ℝ) ≤ 3 * (u0 : ℝ) * (61803 / 100000) := by
        have h : (4 : ℝ) ≤ 3 * (u0 : ℝ) * (tauLoQ : ℝ) := by exact_mod_cast ht0
        rw [htauLo_r] at h; exact h
      nlinarith only [ht', h_u.1, hτ_lo, norm_nonneg w, hτ_ult]
  | xExcl d =>
      rcases checkLeaf_xExcl_mp ht with ⟨hd_nn, hd_sq, hgt4⟩
      have hd_nn_r : 0 ≤ (d : ℝ) := ratCast_nonneg hd_nn
      have hd_sq_r : (d : ℝ) ^ 2 ≤ (d312SqLoQ u0 u1 c1 : ℝ) := by exact_mod_cast hd_sq
      have hgt4_r : (4 : ℝ) < ((d : ℝ) * (61803 / 100000) + 4) * (x0 : ℝ) := by
        have h : (4 : ℝ) < ((d : ℝ) * (tauLoQ : ℝ) + 4) * (x0 : ℝ) := by exact_mod_cast hgt4
        rw [htauLo_r] at h; exact h
      have hd_le : (d : ℝ) ≤ ‖(3 : ℂ) * w - 12‖ :=
        le_of_sq_le_of_nonneg (norm_nonneg _) (hd_sq_r.trans hd312_lb)
      have hden_le : (d : ℝ) * (61803 / 100000) + 4 ≤ ‖(3 : ℂ) * w - 12‖ * τ_abs + 4 := by
        nlinarith only [hd_nn_r, hd_le, hτ_lo]
      have hx0_nn_r : 0 ≤ (x0 : ℝ) := ratCast_nonneg hx0_nn
      have hden_pos : 0 ≤ (d : ℝ) * (61803 / 100000) + 4 := by linarith only [hd_nn_r]
      have h1 : ((d : ℝ) * (61803 / 100000) + 4) * (x0 : ℝ) ≤
          (‖(3 : ℂ) * w - 12‖ * τ_abs + 4) * t₁_norm ^ 2 :=
        mul_le_mul hden_le h_x.1 hx0_nn_r (by linarith only [hden_pos, hden_le])
      linarith only [hgt4_r, h1, hx_cap]
  | rNeg d x1Cap =>
      rcases checkLeaf_rNeg_mp ht with ⟨hd_nn, hd_sq, hcap, hyt_nn, hused⟩
      obtain ⟨hx_eff, hy_gt⟩ := x_cap_rhs_bridge hu0_nn hτ_lo hτ_hi hτ_ult h_u h_c_eq
        h_c.2 h_x.2 hx_cap h_gt hd_nn hd_sq hcap
      have hrem := pars_used_lt_two (x0 := x0) (x1 := x1) (d := d) (x1Cap := x1Cap)
        hu01 hc01 hu0_nn hc0_ge hc1_le hx0_nn hτ_lo h_u h_c_eq h_c.2 h_x.1 hr32 h_pars
        hx_eff hyt_nn hy_gt
      have hused_r : (2 : ℝ) ≤ (usedQ u0 u1 c1 x0 x1 d x1Cap : ℝ) := by exact_mod_cast hused
      have hz_nn : 0 ≤ (Z₃ ^ 2 + Z₄ ^ 2) / 2 := by positivity
      linarith only [hrem, hused_r, hz_nn]
  | deg5 d x1Cap c6 cw rad =>
      exact checkLeaf_deg5_sound ht hu01 hc01 hu0_nn hu1_le hc0_ge hc1_le hx0_nn hτ_lo hτ_hi
        hτ_ult h_u h_c_eq h_c h_x hx_cap hr32 hq hp h_pars h_deg5 h_gt

private lemma mid_ge_left {a b : ℚ} (h : a ≤ b) : a ≤ (a + b) / 2 := by linarith

private lemma mid_le_right {a b : ℚ} (h : a ≤ b) : (a + b) / 2 ≤ b := by linarith

/-- Soundness of `checkTree` for arbitrary `BoxTree` certificates over `ℝ` and `ℂ`. -/
theorem checkTree_sound (t : BoxTree) :
    ∀ (u0 u1 c0 c1 x0 x1 : ℚ),
      checkTree u0 u1 c0 c1 x0 x1 t = true →
      u0 ≤ u1 → c0 ≤ c1 → x0 ≤ x1 →
      0 ≤ u0 → u1 ≤ 54 / 25 →
      -1 ≤ c0 → c1 ≤ 1 →
      0 ≤ x0 → x1 ≤ 1 →
      ∀ {w : ℂ} {τ_abs t₁_norm y r₃₂ q p Z₃ Z₄ : ℝ},
        (61803 / 100000 : ℝ) ≤ τ_abs →
        τ_abs ≤ (61804 / 100000 : ℝ) →
        3 * ‖w‖ * τ_abs < 4 →
        (u0 : ℝ) ≤ ‖w‖ ∧ ‖w‖ ≤ (u1 : ℝ) →
        ∀ {c : ℝ}, w.re = ‖w‖ * c → (c0 : ℝ) ≤ c ∧ c ≤ (c1 : ℝ) →
        (x0 : ℝ) ≤ t₁_norm ^ 2 ∧ t₁_norm ^ 2 ≤ (x1 : ℝ) →
        t₁_norm ^ 2 * (‖(3 : ℂ) * w - 12‖ * τ_abs + 4) ≤ 4 →
        (8 / 9 : ℝ) ≤ r₃₂ ∧ r₃₂ ≤ 9 / 8 →
        (25 / 24 : ℝ) ≤ q ∧ q ≤ 3 / 2 →
        (100 / 81 : ℝ) ≤ p ∧ p ≤ 9 / 4 →
        (2 * y ^ 2 + (1 / 2) * ‖((10 / 3 * r₃₂ : ℝ) : ℂ) * w - 12‖ ^ 2 * τ_abs ^ 2 *
            (t₁_norm ^ 2) * y ^ 2 + (Z₃ ^ 2 + Z₄ ^ 2) / 2 ≤
          2 - 2 * t₁_norm ^ 2 - 2 * (‖(3 : ℂ) * w - 12‖ ^ 2 / 16) * τ_abs ^ 2 *
            (t₁_norm ^ 2) ^ 2) →
        (‖((p : ℝ) : ℂ) * w - 6‖ * τ_abs * y ^ 2 ≤
          Z₄ + ‖((3 / 2 * q : ℝ) : ℂ) * w - 6‖ * τ_abs * t₁_norm * Z₃ +
            ‖-((3 / 4 * p : ℝ) : ℂ) * w ^ 3 + ((27 / 2 * q - 27 / 8 : ℝ) : ℂ) * w ^ 2 +
                ((9 - 42 * q : ℝ) : ℂ) * w + 4‖ * τ_abs ^ 3 * (t₁_norm ^ 2) ^ 2) →
        (1 + (3 * ‖w‖ * τ_abs - 4) / (‖(3 : ℂ) * w - 12‖ * τ_abs + 4) <
          (3 / 4) * τ_abs * ‖w‖ * t₁_norm ^ 2 + y) →
        False := by
  induction t with
  | leaf wit =>
      intro u0 u1 c0 c1 x0 x1 ht hu01 hc01 _ hu0_nn hu1_le hc0_ge hc1_le hx0_nn _
        w τ_abs t₁_norm y r₃₂ q p Z₃ Z₄ hτ_lo hτ_hi hτ_ult h_u c hc h_c h_x hx_cap
        hr32 hq hp h_pars h_deg5 h_gt
      exact checkLeaf_sound ht hu01 hc01 hu0_nn hu1_le hc0_ge hc1_le hx0_nn
        hτ_lo hτ_hi hτ_ult h_u hc h_c h_x hx_cap hr32 hq hp h_pars h_deg5 h_gt
  | splitU lo hi ih_lo ih_hi =>
      intro u0 u1 c0 c1 x0 x1 ht hu01 hc01 hx01 hu0_nn hu1_le hc0_ge hc1_le hx0_nn hx1_le
        w τ_abs t₁_norm y r₃₂ q p Z₃ Z₄ hτ_lo hτ_hi hτ_ult h_u c hc h_c h_x hx_cap
        hr32 hq hp h_pars h_deg5 h_gt
      rcases checkTree_splitU_mp ht with ⟨h1, h2⟩
      rcases le_total ‖w‖ (((u0 + u1) / 2 : ℚ) : ℝ) with hle | hge
      · exact ih_lo u0 ((u0 + u1) / 2) c0 c1 x0 x1 h1 (mid_ge_left hu01) hc01 hx01 hu0_nn
          ((mid_le_right hu01).trans hu1_le) hc0_ge hc1_le hx0_nn hx1_le hτ_lo hτ_hi hτ_ult
          ⟨h_u.1, hle⟩ hc h_c h_x hx_cap hr32 hq hp h_pars h_deg5 h_gt
      · exact ih_hi ((u0 + u1) / 2) u1 c0 c1 x0 x1 h2 (mid_le_right hu01) hc01 hx01
          (hu0_nn.trans (mid_ge_left hu01)) hu1_le hc0_ge hc1_le hx0_nn hx1_le hτ_lo hτ_hi hτ_ult
          ⟨hge, h_u.2⟩ hc h_c h_x hx_cap hr32 hq hp h_pars h_deg5 h_gt
  | splitC lo hi ih_lo ih_hi =>
      intro u0 u1 c0 c1 x0 x1 ht hu01 hc01 hx01 hu0_nn hu1_le hc0_ge hc1_le hx0_nn hx1_le
        w τ_abs t₁_norm y r₃₂ q p Z₃ Z₄ hτ_lo hτ_hi hτ_ult h_u c hc h_c h_x hx_cap
        hr32 hq hp h_pars h_deg5 h_gt
      rcases checkTree_splitC_mp ht with ⟨h1, h2⟩
      rcases le_total c (((c0 + c1) / 2 : ℚ) : ℝ) with hle | hge
      · exact ih_lo u0 u1 c0 ((c0 + c1) / 2) x0 x1 h1 hu01 (mid_ge_left hc01) hx01 hu0_nn
          hu1_le hc0_ge ((mid_le_right hc01).trans hc1_le) hx0_nn hx1_le hτ_lo hτ_hi hτ_ult h_u hc
          ⟨h_c.1, hle⟩ h_x hx_cap hr32 hq hp h_pars h_deg5 h_gt
      · exact ih_hi u0 u1 ((c0 + c1) / 2) c1 x0 x1 h2 hu01 (mid_le_right hc01) hx01 hu0_nn
          hu1_le (hc0_ge.trans (mid_ge_left hc01)) hc1_le hx0_nn hx1_le hτ_lo hτ_hi hτ_ult h_u hc
          ⟨hge, h_c.2⟩ h_x hx_cap hr32 hq hp h_pars h_deg5 h_gt
  | splitX lo hi ih_lo ih_hi =>
      intro u0 u1 c0 c1 x0 x1 ht hu01 hc01 hx01 hu0_nn hu1_le hc0_ge hc1_le hx0_nn hx1_le
        w τ_abs t₁_norm y r₃₂ q p Z₃ Z₄ hτ_lo hτ_hi hτ_ult h_u c hc h_c h_x hx_cap
        hr32 hq hp h_pars h_deg5 h_gt
      rcases checkTree_splitX_mp ht with ⟨h1, h2⟩
      rcases le_total (t₁_norm ^ 2) (((x0 + x1) / 2 : ℚ) : ℝ) with hle | hge
      · exact ih_lo u0 u1 c0 c1 x0 ((x0 + x1) / 2) h1 hu01 hc01 (mid_ge_left hx01) hu0_nn
          hu1_le hc0_ge hc1_le hx0_nn ((mid_le_right hx01).trans hx1_le) hτ_lo hτ_hi hτ_ult h_u hc
          h_c ⟨h_x.1, hle⟩ hx_cap hr32 hq hp h_pars h_deg5 h_gt
      · exact ih_hi u0 u1 c0 c1 ((x0 + x1) / 2) x1 h2 hu01 hc01 (mid_le_right hx01) hu0_nn
          hu1_le hc0_ge hc1_le (hx0_nn.trans (mid_ge_left hx01)) hx1_le hτ_lo hτ_hi hτ_ult h_u hc
          h_c ⟨hge, h_x.2⟩ hx_cap hr32 hq hp h_pars h_deg5 h_gt

end Papers.arxiv_1901_07367
